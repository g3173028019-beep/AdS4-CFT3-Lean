import AdS4CFT3.ThermalHairPolarFluxConservation

/-!
# The vacuum longitudinal gravitational master on the massless hyperbolic saddle

Set the AdS radius and the horizon to one: f=r²−1, D=1, φ=0. The two
mixed Einstein equations and the diagonal Einstein constraint, *not* an
assumed gravitational wave potential, give Ψ=r C−fJ/(2z) and
P=fΨ′=(1+λ/2)C−λΨ/(2r). Their first-order equations have potential
f λ/r² in the tortoise coordinate. This is the scalar-type gravitational
polarization on the compact hyperbolic surface, not the independent KG
scalar. The nonconstant scalar harmonic has λ>0; z=0 is a separate chart.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald
open Set Filter Complex
open scoped Topology

def f (r : ℂ) := r^2-1
def speed (r : ℝ) : ℂ := f r
def potential (lam r : ℂ) := lam*f r/r^2

def master (r z : ℂ) (w : Cell) := r*w 2-f r*w 1/(2*z)
def impulse (r lam z : ℂ) (w : Cell) :=
  (1+lam/2)*w 2-lam*master r z w/(2*r)

theorem speed_nonzero {r : ℝ} (hr : 1<r) : f (r:ℂ)≠0 := by
  have h:r^2-1≠0:=by nlinarith [sq_nonneg (r-1)]
  unfold f;exact_mod_cast h

theorem nonzero_radius {r : ℝ} (hr : 1<r) : (r:ℂ)≠0 :=
  Complex.ofReal_ne_zero.mpr (by linarith)

theorem shift_constraint {r z : ℂ} (fr : f r≠0) (γ lam M : ℂ) (w : Cell) :
    2*r*w 1+f r*velocity r 1 (f r) (2*r) 0 0 M γ lam z w 1=z*(w 0+2*w 2) := by
  dsimp [velocity,pack];field_simp [fr];ring

/-- Identity in the Einstein mixed row before imposing the diagonal row. -/
theorem first_master_row {r z : ℂ} (rn : r≠0) (fr : f r≠0) (zn : z≠0) (γ lam M : ℂ) (w : Cell) :
    w 2+r*velocity r 1 (f r) (2*r) 0 0 M γ lam z w 2-
      (2*r*w 1+f r*velocity r 1 (f r) (2*r) 0 0 M γ lam z w 1)/(2*z)=
      impulse r lam z w/f r := by
  rw [shift_constraint fr]
  dsimp [impulse,master,velocity,offSlope,pack]
  field_simp [rn,fr,zn] <;> dsimp [f] <;> ring

/-- The unreduced off-shell residual is r/2 times the original Hamiltonian
constraint; setting it to zero is justified for an Einstein solution. -/
theorem second_master_residual {r z : ℂ} (rn : r≠0) (fr : f r≠0) (zn : z≠0) (γ lam M : ℂ) (w : Cell) :
    (1+lam/2)*velocity r 1 (f r) (2*r) 0 0 M γ lam z w 2-
     (lam/2)*((impulse r lam z w/f r*r-master r z w)/r^2)-
     (z^2/f r+lam/r^2)*master r z w =
     r/2*diagonal r 1 (f r) (2*r) 0 0 γ lam z w := by
  dsimp [impulse,master,velocity,offSlope,pack,diagonal,hamiltonLoad]
  field_simp [rn,fr,zn] <;> dsimp [f] <;> ring

def wave (z : ℂ) (w : ℝ→Cell) (r : ℝ) := master r z (w r)
def push (lam z : ℂ) (w : ℝ→Cell) (r : ℝ) := impulse r lam z (w r)

structure Propagates (lam z : ℂ) (ψ p : ℝ→ℂ) : Prop where
  field : ∀r : ℝ,1<r → HasDerivAt ψ (p r/f r) r
  normal : ∀r : ℝ,1<r → HasDerivAt p ((z^2/f r+lam/(r:ℂ)^2)*ψ r) r

/-- D=1, Z=2r; φ and its first potential derivative both vanish. The
second derivative of the scalar potential may be arbitrary: the metric
projection is independent of the probe scalar mass on this saddle. -/
abbrev Einstein (M : ℝ→ℂ) (γ lam z : ℂ) (w : ℝ→Cell) :=
  OnShell 1 (fun _=>1) speed (fun r=>2*(r:ℂ)) (fun _=>0) (fun _=>0) M γ lam z w

theorem true_master {M : ℝ→ℂ} {γ lam z : ℂ} {w : ℝ→Cell} (E : Einstein M γ lam z w) (zn : z≠0) :
    Propagates lam z (wave z w) (push lam z w) := by
  have idj (r : ℝ) : HasDerivAt (fun a : ℝ=>(a:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have fj (r : ℝ) : HasDerivAt speed (2*(r:ℂ)) r:=by
    apply (((idj r).fun_pow 2).sub_const 1).congr_deriv;ring
  have wp (r : ℝ) (er : 1<r) : HasDerivAt (wave z w) (push lam z w r/f r) r:=by
    have A:=(idj r).fun_mul (E.wave r er 2)
    have B:=((fj r).fun_mul (E.wave r er 1)).div_const (2*z)
    apply (A.fun_sub B).congr_deriv
    simpa only [speed,push,one_mul] using first_master_row (nonzero_radius er) (speed_nonzero er) zn γ lam (M r) (w r)
  refine ⟨wp,?_⟩
  intro r er
  have rn:=nonzero_radius er
  have R:=second_master_residual rn (speed_nonzero er) zn γ lam (M r) (w r)
  have h:=E.hamiltonian r er
  change diagonal r 1 (f r) (2*(r:ℂ)) 0 0 γ lam z (w r)=0 at h
  rw [h,mul_zero,sub_eq_zero] at R
  have A:=(E.wave r er 2).const_mul (1+lam/2)
  have B:=((wp r er).fun_div (idj r) rn).const_mul (lam/2)
  have K:=A.fun_sub B
  convert K using 1
  · funext t;dsimp [push,impulse,wave,master];ring
  · simpa only [wave,push,speed,mul_one] using R.symm

theorem zero_metric_of_zero_master {r z lam : ℂ} (rn : r≠0) (fr : f r≠0) (zn : z≠0)
    (lp : 1+lam/2≠0) (γ : ℂ) (w : Cell) (constraint : diagonal r 1 (f r) (2*r) 0 0 γ lam z w=0)
    (u : master r z w=0) (p : impulse r lam z w=0) : w 0=0 ∧ w 1=0 ∧ w 2=0 := by
  unfold impulse at p;rw [u] at p
  have c : w 2=0:=(mul_eq_zero.mp (by simpa using p :(1+lam/2)*w 2=0)).resolve_left lp
  have j:w 1=0:=by
    unfold master at u;rw [c] at u
    have e:f r*w 1=0:=by field_simp [zn] at u;linear_combination -u
    exact (mul_eq_zero.mp e).resolve_left fr
  refine ⟨?_,j,c⟩
  have e : ((1+lam/2)/r^2)*w 0=diagonal r 1 (f r) (2*r) 0 0 γ lam z w:=by
    dsimp [diagonal,offSlope,hamiltonLoad];rw [j,c]
    field_simp [rn,fr,zn] <;> dsimp [f] <;> ring
  exact (mul_eq_zero.mp (e.trans constraint)).resolve_left (div_ne_zero lp (pow_ne_zero _ rn))

#print axioms true_master
#print axioms zero_metric_of_zero_master
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald
