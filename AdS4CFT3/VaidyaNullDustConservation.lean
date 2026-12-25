import AdS4CFT3.VaidyaEinsteinCurvature

/-!
# Null energy, conservation and boundary energy influx in the planar collapse

In the EF chart, raising the first index of the Einstein source leaves
only Sʳᵥ=m'(v)/r². Its covariant divergence vanishes even for varying
injection rate: the only nonzero transport derivative is radial, and
it is canceled by the logarithmic derivative of the planar area.
These are local classical tensor identities for smooth Vaidya, not a
distributional matching assumption at an impulsive shell.
-/
noncomputable section
open Real
namespace AdS4CFT3.VaidyaGeometry
open Axis

def pair (g : Axis→Axis→ℝ) (a b : Axis→ℝ) := contract (fun i=>contract (fun j=>a i*g i j*b j))
def raiseOne (gi t : Axis→Axis→ℝ) (i j : Axis) := contract (fun k=>gi i k*t k j)
def raisedSource (d r : ℝ) (i j : Axis) := if i=radial ∧ j=time then d/r^2 else 0

theorem source_pair (d r : ℝ) (a b : Axis→ℝ) :
    pair (nullSource d r) a b=d/r^2*a time*b time := by simp [pair,contract,nullSource,mul_comm,mul_left_comm,mul_assoc]

theorem source_null_energy {d : ℝ} (D : 0≤d) (r : ℝ) (a : Axis→ℝ) :
    0≤pair (nullSource d r) a a := by
  rw [source_pair,show d/r^2*a time*a time=(d/r^2)*(a time)^2 by ring]
  exact mul_nonneg (div_nonneg D (sq_nonneg r)) (sq_nonneg _)

theorem exact_raised_source (F d r : ℝ) (i j : Axis) :
    raiseOne (inverse F r) (nullSource d r) i j=raisedSource d r i j := by
  cases i <;> cases j <;> simp [raiseOne,contract,inverse,nullSource,raisedSource]

def sourceDivergence (m d : ℝ→ℝ) (v r : ℝ) (j : Axis) :=
  contract (fun i=>coordD (fun w ρ=>raisedSource (d w) ρ i j) v r i+
    contract (fun k=>connection m d v r i i k*raisedSource (d v) r k j-
      connection m d v r k i j*raisedSource (d v) r i k))

theorem null_dust_covariantly_conserved (m d : ℝ→ℝ) (v : ℝ) {r : ℝ} (H : r≠0) (j : Axis) :
    sourceDivergence m d v r j=0 := by
  have der : deriv (fun ρ:ℝ=>d v/ρ^2) r= -2*d v/r^3 := by
    apply HasDerivAt.deriv
    apply ((hasDerivAt_const r (d v)).fun_div ((hasDerivAt_id' r).pow 2) (pow_ne_zero 2 H)).congr_deriv
    dsimp only [Pi.pow_apply]; field_simp [H]; ring
  cases j <;> simp [sourceDivergence,contract,coordD,raisedSource,connection,coefficient,der] <;> field_simp [H] <;> ring

/-- The time component of the Einstein source per unit transverse area,
normalized by 8πG and the physical AdS area radius Lr. -/
def incomingPower (L G : ℝ) (d r : ℝ) := (L*r)^2*raisedSource d r radial time/(8*π*G)
def cftDensity (L G m : ℝ) := L^2*m/(8*π*G)

theorem conserved_radial_power (L G d : ℝ) {r : ℝ} (H : r≠0) :
    incomingPower L G d r=cftDensity L G d := by
  unfold incomingPower cftDensity; simp only [raisedSource,ite_true,and_self]; field_simp [H,pi_ne_zero] <;> ring

theorem boundary_energy_balance (L G : ℝ) {m : ℝ→ℝ} {v d r : ℝ} (D : HasDerivAt m d v) (H : r≠0) :
    HasDerivAt (fun s=>cftDensity L G (m s)) (incomingPower L G d r) v := by
  rw [conserved_radial_power L G d H]; exact ((D.const_mul (L^2)).div_const (8*π*G))

theorem smooth_influx_between_cuts (L G : ℝ) {m d : ℝ→ℝ} {v₁ v₂ r : ℝ} (H : r≠0)
    (D : ∀v∈Set.uIcc v₁ v₂,HasDerivAt m (d v) v)
    (I : IntervalIntegrable (fun v=>incomingPower L G (d v) r) MeasureTheory.volume v₁ v₂) :
    (∫v in v₁..v₂,incomingPower L G (d v) r)=cftDensity L G (m v₂)-cftDensity L G (m v₁) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v V=>boundary_energy_balance L G (D v V) H) I

#print axioms null_dust_covariantly_conserved
#print axioms boundary_energy_balance
end AdS4CFT3.VaidyaGeometry
