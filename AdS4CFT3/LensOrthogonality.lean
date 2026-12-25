import AdS4CFT3.SphereHilbertCasimir
import AdS4CFT3.LensHilbert

/-! Distinct degrees of the counted lens-space tower are orthogonal in the
actual physical angular measure. The argument transfers the rotation result
from real eight-space to ℂ⁴ with its explicit (Re,Im) orthonormal identification,
then uses precisely the project’s normalized quotient pushforward. -/
noncomputable section
namespace AdS4CFT3.LensOrthogonality
open MvPolynomial MeasureTheory Gravity ABJM SphereInvariance EuclideanRotations UniformRotation
open SphereHilbertCasimir SpherePolynomialDensity LensFischer LensHilbert LensReynolds
open scoped ENNReal
attribute [local instance] LensHilbert.lens_borel
local instance : IsFiniteMeasure sphereAngular := inferInstanceAs (IsFiniteMeasure (volume : Measure Transverse).toSphere)

def pack (x : V RealEight) : Transverse := WithLp.toLp 2 (fun j => (⟨x (false,j),x (true,j)⟩:ℂ))
def unpack (x : Transverse) : V RealEight := WithLp.toLp 2 (fun j => if j.1 then (x j.2).im else (x j.2).re)

def coordinateIso : V RealEight ≃ₗᵢ[ℝ] Transverse where
  toLinearEquiv := {
    toFun := pack
    invFun := unpack
    left_inv := fun x => PiLp.ext (by rintro ⟨b,i⟩;cases b <;> rfl)
    right_inv := fun x => PiLp.ext (fun _ => rfl)
    map_add' := fun x y => PiLp.ext (fun i => by apply Complex.ext <;> rfl)
    map_smul' := fun t x => PiLp.ext (fun i => by apply Complex.ext <;> simp [pack,Complex.real_smul]) }
  norm_map' := by
    intro x;apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,Fintype.sum_bool]
    simp [pack,Complex.sq_norm,Complex.normSq_apply,←pow_two,Finset.sum_add_distrib,add_comm]

theorem same_real_model (p : MixedPolynomial) (s : S (V RealEight)) :
    realPoly (mixedLift p) s = spherePoly p (onSphere coordinateIso s) := by
  let E := ContinuousMap.evalAlgHom ℂ ℂ s
  rw [spherePoly_apply,←eval_mixedLift_realCoords]
  change E (aeval xCoord (mixedLift p)) = MvPolynomial.aeval _ (mixedLift p)
  rw [comp_aeval_apply]
  apply congrArg (fun g : RealEight → ℂ => aeval g (mixedLift p))
  funext ⟨b,i⟩;cases b <;> rfl

theorem same_sphere_pair (p q : MixedPolynomial) :
    cPair sphereAngular (spherePoly p) (spherePoly q) = pair (mixedLift p) (mixedLift q) := by
  change _ = cPair (angular RealEight) (realPoly (mixedLift p)) (realPoly (mixedLift q))
  rw [cPair_integral,cPair_integral]
  simp_rw [same_real_model]
  exact ((angular_preserving coordinateIso).integral_comp (onSphere coordinateIso).measurableEmbedding
    (fun x => inner ℂ (spherePoly p x) (spherePoly q x))).symm

theorem downstairs_pair (k : ℕ) [NeZero k] (f g : C(Lens k,ℂ)) : cPair (lensMeasure k) f g =
    (k:ℝ)⁻¹ • cPair sphereAngular (pullback k f) (pullback k g) := by
  rw [cPair_integral,cPair_integral,lensMeasure,integral_smul_measure,integral_map measurable_quotient_mk''.aemeasurable]
  · simp only [ENNReal.toReal_inv,ENNReal.toReal_natCast];rfl
  · exact (f.continuous.inner g.continuous).aestronglyMeasurable

theorem pull_mode (k d : ℕ) [NeZero k] (p : totalModes k d) : pullback k (mode k d p) = spherePoly p.val := by
  apply ContinuousMap.ext;intro s;exact (spherePoly_apply _ _).symm

theorem mode_casimir (k d : ℕ) (p : totalModes k d) :
    AngularCasimir.sphereCasimir (mixedLift p.val) = (angularEigenvalue d : ℂ) • (mixedLift p.val) := by
  have hh := (mem_totalModes p.val).mp p.property
  have ht : flatLaplacian (mixedLift p.val)=0 := by rw [mixed_laplacian_intertwines,hh.2.1,map_zero,mul_zero]
  have hc := sphereCasimir_harmonic_homogeneous d _ ht (mixedLift_total_homogeneous hh.1)
  change sphereCasimir (mixedLift p.val) = _
  rw [hc,smul_eq_C_mul];congr 1;simp [angularEigenvalue];left;exact (map_ofNat (MvPolynomial.C : ℂ →+* AmbientPolynomial) 6).symm

theorem eigenvalue_strictMono : StrictMono angularEigenvalue := by
  intro a b hab
  have hab' : (a:ℝ)<b := by exact_mod_cast hab
  simp only [angularEigenvalue]
  nlinarith [sq_nonneg (b:ℝ),mul_lt_mul_of_pos_right hab' (show 0<(b:ℝ)+6 by positivity),
    mul_le_mul_of_nonneg_left hab'.le (Nat.cast_nonneg (α:=ℝ) a)]

theorem different_degrees_orthogonal (k a b : ℕ) [NeZero k] (hab : a≠b) (p : totalModes k a) (q : totalModes k b) :
    cPair (lensMeasure k) (mode k a p) (mode k b q) = 0 := by
  rw [downstairs_pair,pull_mode,pull_mode,same_sphere_pair,eigen_orthogonal _ _ (angularEigenvalue a) (angularEigenvalue b)
    (eigenvalue_strictMono.injective.ne hab) (mode_casimir k a p) (mode_casimir k b q),smul_zero]

end AdS4CFT3.LensOrthogonality
#print axioms AdS4CFT3.LensOrthogonality.different_degrees_orthogonal
