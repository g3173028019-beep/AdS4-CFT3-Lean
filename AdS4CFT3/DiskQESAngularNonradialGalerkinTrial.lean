import AdS4CFT3.DiskQESAngularExactGalerkinPhysicalRay
import AdS4CFT3.DiskQESNonradialHarmonicCrossEntropy
import AdS4CFT3.DiskQESAngularWeakFourierWeightedBounds

/-!
# A genuine nonradial finite-energy dipole Galerkin trial
The literal graph h=t³(1−t²)cos φ has cubic vacuum-rim
trace, actual regular axial vanishing, actual classical
interior jets and finite true quadratic energy. Its actual
weighted derivative pair is bounded by 65 in squared
norm and its actual scaled derivative pair by the same
constant. Its physically measured height norm squared
is 8π/693, so the nonradial trial is nonzero. Thus the
conditional exact finite-dimensional Galerkin theorem
has a concrete nonradial admissible trial ray.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

def nonradialGalerkinTrial (t φ : ℝ):ℝ :=t^3*(1-t^2)*cos φ

theorem nonradial_galerkin_trial_radial (t φ : ℝ):
    graphRadial nonradialGalerkinTrial t φ=(3*t^2-5*t^4)*cos φ := by
  have D:=((hasDerivAt_pow 3 t).mul ((hasDerivAt_pow 2 t).const_sub 1)).mul_const (cos φ)
  apply D.deriv.trans
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one] <;> ring

theorem nonradial_galerkin_trial_angular (t φ : ℝ):
    graphAngular nonradialGalerkinTrial t φ= -(t^3*(1-t^2)*sin φ) := by
  have D:HasDerivAt (nonradialGalerkinTrial t) (-(t^3*(1-t^2)*sin φ)) φ:=by
    unfold nonradialGalerkinTrial
    apply ((hasDerivAt_cos φ).const_mul (t^3*(1-t^2))).congr_deriv
    ring
  exact D.deriv

theorem nonradial_galerkin_trial_jets : InteriorGraphJets nonradialGalerkinTrial := by
  constructor <;> intro t T φ
  · unfold nonradialGalerkinTrial
    fun_prop
  · unfold nonradialGalerkinTrial
    fun_prop
  · simp only [nonradial_galerkin_trial_radial]
    fun_prop
  · simp only [nonradial_galerkin_trial_angular]
    fun_prop
  · have E:graphRadial nonradialGalerkinTrial t=fun x=>(3*t^2-5*t^4)*cos x:=funext (nonradial_galerkin_trial_radial t)
    rw [E];fun_prop
  · have E:graphAngular nonradialGalerkinTrial t=fun x=> -(t^3*(1-t^2)*sin x):=funext (nonradial_galerkin_trial_angular t)
    rw [E];fun_prop

theorem nonradial_galerkin_trial_energy_bound {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    radialWeight x.1*(measuredGraphR nonradialGalerkinTrial x)^2+
      angularWeight x.1*(measuredGraphA nonradialGalerkinTrial x)^2≤65 := by
  let t:=x.1
  have T:0<t:=X.1
  have T1:t<1:=X.2
  have A:0<ang t:=ang_pos X
  have A1:ang t≤1:=by unfold ang;linarith only [sq_nonneg t]
  have D:t^2≤1:=pow_le_one₀ T.le T1.le
  have E0:|3-5*t^2|≤8:=abs_le.mpr ⟨by nlinarith only [D,sq_nonneg t],by nlinarith only [D,sq_nonneg t]⟩
  have E1:(3-5*t^2)^2≤64:=by
    have H:=(sq_le_sq₀ (abs_nonneg _) (by norm_num : 0≤(8:ℝ))).mpr E0
    norm_num only [sq_abs] at H
    norm_num at H
    exact H
  have C0:(cos x.2)^2≤1:=by nlinarith only [sin_sq_add_cos_sq x.2,sq_nonneg (sin x.2)]
  have S0:(sin x.2)^2≤1:=by nlinarith only [sin_sq_add_cos_sq x.2,sq_nonneg (cos x.2)]
  have R:radialWeight t*((3*t^2-5*t^4)*cos x.2)^2=
     ang t*t^2*(3-5*t^2)^2*(cos x.2)^2:=by
    unfold radialWeight
    field_simp [T.ne'] <;>ring
  have S:angularWeight t*(-(t^3*(1-t^2)*sin x.2))^2=
     t^4*ang t*(sin x.2)^2:=by
    unfold angularWeight ang
    field_simp [T.ne',(show 0<1-t^2 from A).ne'] <;>ring
  have U:ang t*t^2*(3-5*t^2)^2*(cos x.2)^2≤64:=by
    have B0:=mul_le_one₀ A1 (sq_nonneg t) D
    have B1:=mul_le_mul B0 E1 (sq_nonneg _) (by norm_num : 0≤(1:ℝ))
    have B2:=mul_le_mul B1 C0 (sq_nonneg _) (by norm_num : 0≤(1:ℝ)*64)
    norm_num at B2
    exact B2
  have V:t^4*ang t*(sin x.2)^2≤1:=by
    apply mul_le_one₀ (mul_le_one₀ (pow_le_one₀ T.le T1.le) A.le A1) (sq_nonneg _) S0
  unfold measuredGraphR measuredGraphA
  rw [nonradial_galerkin_trial_radial,nonradial_galerkin_trial_angular,R,S]
  linarith only [U,V]

theorem nonradial_galerkin_trial_admissible : PhysicalFiniteGraph nonradialGalerkinTrial := by
  refine ⟨nonradial_galerkin_trial_jets,?_,?_,?_,?_,?_⟩
  · unfold measuredGraphHeight nonradialGalerkinTrial
    fun_prop
  · have E:measuredGraphR nonradialGalerkinTrial=fun x:ℝ×ℝ=>(3*x.1^2-5*x.1^4)*cos x.2:=
      funext (fun x=>nonradial_galerkin_trial_radial x.1 x.2)
    rw [E]
    exact (by fun_prop : Measurable (fun x:ℝ×ℝ=>(3*x.1^2-5*x.1^4)*cos x.2)).aemeasurable
  · have E:measuredGraphA nonradialGalerkinTrial=fun x:ℝ×ℝ=> -(x.1^3*(1-x.1^2)*sin x.2):=
      funext (fun x=>nonradial_galerkin_trial_angular x.1 x.2)
    rw [E]
    exact (by fun_prop : Measurable (fun x:ℝ×ℝ=> -(x.1^3*(1-x.1^2)*sin x.2))).aemeasurable
  · apply (integrable_const (65/2:ℝ)).mono'
    · have R:measuredGraphR nonradialGalerkinTrial=fun x:ℝ×ℝ=>(3*x.1^2-5*x.1^4)*cos x.2:=
        funext (fun x=>nonradial_galerkin_trial_radial x.1 x.2)
      have A:measuredGraphA nonradialGalerkinTrial=fun x:ℝ×ℝ=> -(x.1^3*(1-x.1^2)*sin x.2):=
        funext (fun x=>nonradial_galerkin_trial_angular x.1 x.2)
      unfold fullQuad quadratic
      rw [R,A]
      unfold radialWeight angularWeight ang
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    · filter_upwards [ae_actual_depth] with x X
      unfold fullQuad
      rw [Real.norm_eq_abs,abs_of_nonneg (quadratic_nonneg (Ioo_subset_Icc_self X) _ _)]
      have A:=nonradial_galerkin_trial_energy_bound X
      unfold quadratic
      linarith only [A]
  · refine ⟨1,by norm_num,?_⟩
    intro t T φ
    have C:0≤1-t^2:=by nlinarith only [pow_le_one₀ T.1 T.2 (n:=2)]
    have E:1-t^2≤1:=by linarith only [sq_nonneg t]
    unfold nonradialGalerkinTrial
    rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg T.1 _),abs_of_nonneg C,one_mul]
    have L:t^3*(1-t^2)≤t^3:=mul_le_of_le_one_right (pow_nonneg T.1 _) E
    exact (mul_le_mul L (abs_cos_le_one _) (abs_nonneg _) (pow_nonneg T.1 _)).trans_eq (by ring)

theorem nonradial_galerkin_trial_periodic : CirclePeriodicGraph nonradialGalerkinTrial := by
  intro t φ
  unfold nonradialGalerkinTrial
  rw [cos_add_two_pi]

theorem nonradial_galerkin_trial_scaled_gradient_bound :
    let u:=diskEnergyVector nonradial_galerkin_trial_admissible
    ∀ᵐx ∂diskMeasure,x.1^2*((u 0 x)^2+(u 1 x)^2)≤65 := by
  dsimp only
  let H:=nonradial_galerkin_trial_admissible
  let u:=diskEnergyVector H
  have R:((u 0):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedR nonradialGalerkinTrial:=(physical_weighted_R_memLp H).coeFn_toLp
  have A:((u 1):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA nonradialGalerkinTrial:=(physical_weighted_A_memLp H).coeFn_toLp
  filter_upwards [R,A,ae_actual_depth] with x R0 A0 X
  change x.1^2*((u 0 x)^2+(u 1 x)^2)≤65
  rw [R0,A0]
  unfold physicalWeightedR physicalWeightedA
  rw [mul_pow,mul_pow,sq_sqrt (show 0≤radialWeight x.1 from (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le),
    sq_sqrt (show 0≤angularWeight x.1 from (one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le)]
  exact (mul_le_mul_of_nonneg_left (nonradial_galerkin_trial_energy_bound X) (sq_nonneg _)).trans
    (by nlinarith only [pow_le_one₀ X.1.le X.2.le (n:=2)])

#print axioms nonradial_galerkin_trial_admissible
#print axioms nonradial_galerkin_trial_scaled_gradient_bound
end AdS4CFT3.DiskQES.Angular
