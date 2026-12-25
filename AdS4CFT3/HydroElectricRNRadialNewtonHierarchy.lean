import AdS4CFT3.HydroElectricRNRadialWKB

/-!
# A horizon-regular hierarchy beyond the electric fifth-order jet

The RN radial Riccati defect can be improved without dividing by the
blackening polynomial, the Fourier–Laplace frequency or the radial field.
The construction takes place in polynomials in radius with coefficients
polynomial in inverse frequency. A single exact identity replaces a list
of individually posited WKB coefficients. No infinite-series convergence
or absence of Stokes data is asserted.
-/
noncomputable section
set_option maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false
open Polynomial Complex Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Radial.Hierarchy

abbrev B := Polynomial (Polynomial ℂ)

def lift (p : P) : B := p.map (Polynomial.C : ℂ→+*P)
def τ : B := Polynomial.C (Polynomial.X : P)
def h : B := Polynomial.C (Polynomial.C (1/2:ℂ))

theorem two_half : 2*h=1 := by
  change (Polynomial.C (Polynomial.C (2:ℂ)) : B)*Polynomial.C (Polynomial.C (1/2:ℂ))=1
  rw [←Polynomial.C_mul,←Polynomial.C_mul]; norm_num

/-- `G` is the quotient after its first power of t has been extracted;
`R` is the remaining forcing after the guaranteed power tⁿ. -/
def pair (F V : B) : ℕ→B×B
  | 0 => (0,V)
  | n+1 => let q:=pair F V n; let G:=q.1; let H:=q.2
           (G-h*τ^n*H,2*h*F*τ*G*H+h*(F*H).derivative-τ^(n+1)*F*h^2*H^2)

/-- Raising the order by one preserves the exact undivided identity. -/
theorem exact_defect (F V : B) (n : ℕ) :
    let G:=(pair F V n).1; let R:=(pair F V n).2
    2*G-F*(τ*G)^2+V-τ*(F*G).derivative=τ^n*R := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    let G:=(pair F V n).1; let R:=(pair F V n).2
    change 2*G-F*(τ*G)^2+V-τ*(F*G).derivative=τ^n*R at ih
    change 2*(G-h*τ^n*R)-F*(τ*(G-h*τ^n*R))^2+V-τ*(F*(G-h*τ^n*R)).derivative=_
    have d:(F*(G-h*τ^n*R)).derivative=(F*G).derivative-h*τ^n*(F*R).derivative := by
      rw [show F*(G-h*τ^n*R)=F*G-(h*τ^n)*(F*R) by ring,map_sub]
      unfold h τ; rw [←Polynomial.C_pow,←Polynomial.C_mul,Polynomial.derivative_C_mul]
    rw [d]; change _=τ^(n+1)*(2*h*F*τ*G*R+h*(F*R).derivative-τ^(n+1)*F*h^2*R^2)
    rw [pow_succ]; linear_combination (norm:=ring) ih-(τ^n*R)*two_half

def slice (p : B) (t : ℂ) : P := p.map (Polynomial.evalRingHom t)
def read (p : B) (t : ℂ) (x : ℝ) := Radial.val (slice p t) x

theorem evaluation_on_coefficients (t : ℂ) :
    (Polynomial.evalRingHom t).comp (Polynomial.C : ℂ→+*P)=RingHom.id ℂ := by
  ext z; exact Polynomial.eval_C

@[simp] theorem read_lift (p : P) (t : ℂ) (x : ℝ) : read (lift p) t x=Radial.val p x := by
  unfold read slice lift; rw [Polynomial.map_map,evaluation_on_coefficients,Polynomial.map_id]

@[simp] theorem read_tau (t : ℂ) (x : ℝ) : read τ t x=t := by simp [read,slice,τ,Radial.val]

/-- Joint regularity permits the same estimate along tangential causal
rays and through the closed radial endpoints. -/
theorem read_continuous (p : B) : Continuous (fun z:ℂ×ℝ=>read p z.1 z.2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [read,slice,Radial.val,Pi.add_def] using hp.add hq
  | monomial n a => simp only [read,slice,Radial.val,Polynomial.map_monomial,Polynomial.eval_monomial,
      Polynomial.coe_evalRingHom]; fun_prop

theorem read_derivative (p : B) (t : ℂ) (x : ℝ) : HasDerivAt (read p t) (read p.derivative t x) x := by
  unfold read slice; rw [←Polynomial.derivative_map]; exact Radial.valDeriv _ x

theorem evaluated (F V : P) (n : ℕ) (t : ℂ) (x : ℝ) :
    let G:=(pair (lift F) (lift V) n).1; let R:=(pair (lift F) (lift V) n).2
    2*read G t x-Radial.val F x*(t*read G t x)^2+Radial.val V x-t*read ((lift F)*G).derivative t x=
      t^n*read R t x := by
  have e:=congrArg (fun p:B=>read p t x) (exact_defect (lift F) (lift V) n)
  simpa [read,slice,Radial.val,lift,τ,Polynomial.map_map,evaluation_on_coefficients,Polynomial.map_id] using e

theorem uniform (F V : P) (n : ℕ) : ∃M≥0,∀t:ℂ,‖t‖≤1 → ∀x∈Icc (0:ℝ) 1,
    let q:=pair (lift F) (lift V) n
    ‖t*read q.1 t x‖≤M*‖t‖ ∧ ‖read q.2 t x‖≤M := by
  let q:=pair (lift F) (lift V) n
  let K:=Metric.closedBall (0:ℂ) 1 ×ˢ Icc (0:ℝ) 1
  have kc:IsCompact K := (isCompact_closedBall ..).prod isCompact_Icc
  obtain ⟨A,a⟩:=kc.exists_bound_of_continuousOn (read_continuous q.1).continuousOn
  obtain ⟨B,b⟩:=kc.exists_bound_of_continuousOn (read_continuous q.2).continuousOn
  refine ⟨max 0 (max A B),le_max_left ..,?_⟩; intro t ht x hx
  have z:(t,x)∈K := ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using ht,hx⟩
  constructor
  · rw [norm_mul,mul_comm]; exact mul_le_mul_of_nonneg_right ((a _ z).trans ((le_max_left ..).trans (le_max_right ..))) (norm_nonneg _)
  · exact (b _ z).trans ((le_max_right ..).trans (le_max_right ..))

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Radial.Hierarchy
