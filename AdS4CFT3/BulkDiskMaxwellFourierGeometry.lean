import AdS4CFT3.BulkDiskRadialMetricReconstruction
import AdS4CFT3.BulkDiskMaxwellFourierLowMomentum

/-!
# Exact finite-wavelength AdS disk backreaction in the paired sector

Two independent electrostatic Maxwell channels in phase quadrature
have a homogeneous total T_nn. Equivalently use the quadratic
phase-averaged single-species stress with its factor of one half.
The spatial Hamiltonian constraint then has an actual constructed
normalizable solution at every finite wave number. Its physical disk
area and the separately integrated Maxwell energy agree.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular.Maxwell.Fourier
open Reconstruction

def reducedStress (L g2 a k z : ℝ) := a^2/(2*g2*L^4)*cosh (2*k*z)
def spatialProfile (L G g2 a k b : ℝ) := profile (Reconstruction.charge L G b (reducedStress L g2 a k))
def deficit (L G g2 a k b R η : ℝ) := η*boundaryModular R (CFTDensity L G b)-
  entropicArea L G R (spatialProfile L G g2 a k b) η

theorem reduced_stress_cont (L g2 a k : ℝ) : Continuous (reducedStress L g2 a k) := by unfold reducedStress; fun_prop

theorem actual_normal_pair {L g2 z : ℝ} (LP : 0<L) (g : 0<g2) (Z : 0<z) (a k θ x y : ℝ) :
    stress L g2 a k θ (v4 0 x y z) (futureNormal L z) (futureNormal L z)+
      stress L g2 a k (θ+π/2) (v4 0 x y z) (futureNormal L z) (futureNormal L z)=
      z^4*reducedStress L g2 a k z := by
  unfold futureNormal; rw [stress_time LP Z,stress_time LP Z,←mul_add,paired_square]
  unfold reducedStress; field_simp [LP.ne',g.ne'] <;> ring

theorem exact_gauss {L G g2 : ℝ} (LP : 0<L) (GP : 0<G) (a k b : ℝ) :
    fgMatter L G (spatialProfile L G g2 a k b)=reducedStress L g2 a k :=
  reproduced_source LP GP (reduced_stress_cont L g2 a k) b

theorem independent_boost {L g2 R : ℝ} (LP : 0<L) (g : 0<g2) (rp : 0<R) (a k θ x y : ℝ) :
    modularRaw L R (reducedStress L g2 a k)=pairEnergy L g2 R a k θ x y := by
  rw [raw_energy L rp,pair_integral LP g rp]
  unfold modularFromSource energyPref ballTransform
  have I : (∫z in (0:ℝ)..R,(R^2-z^2)^2*reducedStress L g2 a k z)=
      (a^2/(2*g2*L^4))*(∫z in (0:ℝ)..R,(R^2-z^2)^2*cosh (2*k*z)) := by
    rw [←intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr; intro z _; unfold reducedStress; ring
  rw [I]
  let J:=∫z in (0:ℝ)..R,(R^2-z^2)^2*cosh (2*k*z)
  change π^2*L^4/(2*R)*(a^2/(2*g2*L^4)*J)=π^2*a^2/(4*g2*R)*J
  field_simp [LP.ne',g.ne',rp.ne'] <;> ring

theorem physical_entropy {L G g2 R : ℝ} (LP : 0<L) (GP : 0<G) (g : 0<g2) (rp : 0<R)
    (a k b θ x y : ℝ) :
    HasDerivAt (deficit L G g2 a k b R) (pairEnergy L g2 R a k θ x y) 0 := by
  have D:=canonical_solution LP GP rp (reduced_stress_cont L g2 a k) b
  apply (((hasDerivAt_id' (0:ℝ)).mul_const (boundaryModular R (CFTDensity L G b))).fun_sub D).congr_deriv
  rw [independent_boost LP g rp a k θ x y]; ring

theorem finite_wave_exact_coefficient {L G g2 R : ℝ} (LP : 0<L) (GP : 0<G) (g : 0<g2) (rp : 0<R)
    (a b : ℝ) {k : ℝ} (K : k≠0) :
    HasDerivAt (deficit L G g2 a k b R) (2*π^2*a^2*R^4/g2*normalized (2*k*R)) 0 := by
  have D:=physical_entropy LP GP g rp a k b 0 0 0
  rwa [normalized_value LP g rp a 0 0 0 K] at D

theorem strict_gradient_enhancement {L G g2 R : ℝ} (LP : 0<L) (GP : 0<G) (g : 0<g2) (rp : 0<R)
    {a k : ℝ} (A : a≠0) (K : k≠0) (b : ℝ) :
    deriv (deficit L G g2 a 0 b R) 0<deriv (deficit L G g2 a k b R) 0 := by
  rw [(physical_entropy LP GP g rp a 0 b 0 0 0).deriv,(physical_entropy LP GP g rp a k b 0 0 0).deriv,
      pair_integral LP g rp,pair_integral LP g rp]
  let F:=π^2*a^2/(4*g2*R)
  have P : 0<F:=by unfold F; positivity
  have T:=mul_lt_mul_of_pos_left (strict_finite_wave rp K) P
  unfold moment polynomial F at T
  simpa only [mul_zero,zero_mul,cosh_zero,mul_one] using T

#print axioms exact_gauss
#print axioms physical_entropy
#print axioms finite_wave_exact_coefficient
end AdS4CFT3.BulkDiskModular.Maxwell.Fourier
