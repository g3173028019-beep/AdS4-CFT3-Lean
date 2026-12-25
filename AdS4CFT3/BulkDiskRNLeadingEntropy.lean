import AdS4CFT3.BulkDiskMaxwellModularEnergy
import AdS4CFT3.BulkDiskRNCoordinates
import AdS4CFT3.BulkDiskLeadingRelativeEntropy

/-!
# The electric contribution to CFT₃ disk relative entropy from charged RT

On a static isotropic electric state, RN has spatial FG tangent
m z³/3−q z⁴/4 and Brown–York energy from its z³ coefficient alone.
We integrate the vacuum-subtracted area of the true tangent family.
The obtained angularly integrated disk charge term agrees with an
independent Maxwell stress integral, with no assumed equality.
This is linear in the metric perturbation, quadratic in electric
amplitude; it does not include the separate neutral O(m²) term.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular.RN

def modeProfile (m q R t : ℝ) := m*R^3*t/3-q*R^4*t^2/4
def entropyTangent (L G m q R η : ℝ) := (2*π*L^2/(4*G))*responseArea (modeProfile m q R) η
def electricQ (L G g2 e : ℝ) := 4*π*G*e^2/(g2*L^2)
def staticMode (e : ℝ) : Maxwell.Mode := ⟨e,0,0⟩
def modularDeficit (L G m q R η : ℝ) := η*boundaryModular R (CFTDensity L G (m/3))-entropyTangent L G m q R η

theorem embedding_profile (m q R t : ℝ) :
    t^2*modeProfile m q R t=spatialJet m q (R*t) := by unfold modeProfile spatialJet; ring

theorem charged_moment (m q R : ℝ) : responseValue (modeProfile m q R)=m*R^3/8-q*R^4/15 := by
  let A:=m*R^3/6
  let B:=q*R^4/8
  have I : IntervalIntegrable (fun t:ℝ=>(1+t^2)*t) volume 0 1 := by apply Continuous.intervalIntegrable; fun_prop
  have J : IntervalIntegrable (fun t:ℝ=>(1+t^2)*t^2) volume 0 1 := by apply Continuous.intervalIntegrable; fun_prop
  have F:=disk_moment (p:=1) (by norm_num)
  have H:=disk_moment (p:=2) (by norm_num)
  rw [show (fun t:ℝ=>(1+t^2)*t^(1:ℝ))=(fun t=>(1+t^2)*t) by simp] at F
  rw [show (fun t:ℝ=>(1+t^2)*t^(2:ℝ))=(fun t=>(1+t^2)*t^2) by simp] at H
  calc
    _ = ∫t in (0:ℝ)..1,A*((1+t^2)*t)-B*((1+t^2)*t^2) := by
      apply intervalIntegral.integral_congr; intro t _; dsimp [modeProfile,A,B]; ring
    _ = _ := by rw [intervalIntegral.integral_sub (I.const_mul A) (J.const_mul B),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,F,H]; dsimp [A,B]; ring

theorem true_entropy_tangent (L G m q R : ℝ) :
    HasDerivAt (entropyTangent L G m q R) ((2*π*L^2/(4*G))*(m*R^3/8-q*R^4/15)) 0 := by
  have C : Continuous (modeProfile m q R) := by unfold modeProfile; fun_prop
  apply ((actual_response C).const_mul (2*π*L^2/(4*G))).congr_deriv
  rw [charged_moment]

theorem mass_cancels {R G : ℝ} (rp : 0<R) (gp : 0<G) (L m q : ℝ) :
    HasDerivAt (modularDeficit L G m q R) (π*L^2*q*R^4/(30*G)) 0 := by
  apply (((hasDerivAt_id' (0:ℝ)).mul_const (boundaryModular R (CFTDensity L G (m/3)))).fun_sub
    (true_entropy_tangent L G m q R)).congr_deriv
  rw [boundary_value rp]; unfold CFTDensity
  field_simp [pi_ne_zero,gp.ne'] <;> ring

theorem actual_electric_disk {L G g2 R : ℝ} (lp : 0<L) (gp : 0<G) (g : 0<g2) (r : 0<R) (m e : ℝ) :
    HasDerivAt (modularDeficit L G m (electricQ L G g2 e) R)
      (Maxwell.boostEnergy L g2 R (staticMode e)) 0 := by
  apply (mass_cancels r gp L m (electricQ L G g2 e)).congr_deriv
  rw [Maxwell.integrated_energy lp g r]
  unfold electricQ Maxwell.response Maxwell.energySquare staticMode; dsimp
  field_simp [lp.ne',gp.ne',g.ne'] <;> ring

theorem fixed_current_coefficient {L G g2 R : ℝ} (lp : 0<L) (gp : 0<G) (g : 0<g2) (r : 0<R) (m ρ : ℝ) :
    HasDerivAt (modularDeficit L G m (electricQ L G g2 (g2*ρ)) R)
      (2*π^2*g2*ρ^2*R^4/15) 0 := by
  apply (actual_electric_disk lp gp g r m (g2*ρ)).congr_deriv
  rw [Maxwell.integrated_energy lp g r]; unfold Maxwell.response Maxwell.energySquare staticMode; dsimp
  field_simp [g.ne'] <;> ring

#print axioms charged_moment
#print axioms actual_electric_disk
#print axioms fixed_current_coefficient
end AdS4CFT3.BulkDiskModular.RN
