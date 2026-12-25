import AdS4CFT3.D4FluxActualQuadrupoleNormalMonogenicCoupling

/-! # Exact physical norm of the quadrupole-normal inter-branch compression

For a real symmetric traceless Cartesian matrix A, act on
the genuine normal Killing polarization Γ_iη. Its compressed
linear output lies entirely in the actual negative ordinary
monogenic angular layer. The true Fock real-vector norm
identity gives Σ_i ||Σ_j A_ij Γ_jη||²=||A||_F²||η||².
With the already verified Haar coordinate and quadratic
norms, the actual projected squared angular norm is
exactly one fifth of the actual Q_A normal-polarized field
norm. The denominator is not assumed: pointwise true
normal isometry identifies it with the scalar-polarized
Q_A norm. This is an angular coupling fraction only.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualQuadrupoleNormalCouplingNorm
open D4FluxActualQuadrupoleNormalMonogenicCoupling (exact_normal_to_mono)
open D4FluxActualMonoQuadraticProjectionCore (gammaInsert compressedMonogenic)
open D4FluxActualMonoQuadraticHaarProjection (insertedField)
open D4FluxActualSpinQuadraticLinearOverlap (SpinLinear act compress array_smul_right)
open D4FluxActualQuadraticLinearOverlap (Mat symmetric tracefree quad)
open D4FluxActualQuadraticLinearHarmonics (quadPoly eval_quad)
open D4FluxActualQuadraticHaarNorm (exact_quad_norm)
open D4FluxActualCoordinateSpinHaarNorm (physicalPair physicalField exact_physical_pair)
open D4FluxActualRaritaProjectionHermitian (spinPair arrayPair spin_smul_left)
open D4FluxActualFockRealCliffordCombination (comboM normSquared real_combo_M_norm)
open D4FluxActualRealScalarSpinGradientNorm (fieldPair normalLift constantPolarized normal_isometry scalar_pair_fact)
open D4FluxActualRaritaHaarProjectionNorm (linearField)
open D4FluxEightCliffordChiralRealization (S Ket G gamma)
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxRealSphereRotationalGreen (pair)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

abbrev RealMat:=Axis→Axis→ℝ
def realMat (A:RealMat):Mat:=fun i j=>(A i j:ℂ)
def frobSq (A:RealMat):ℂ:=∑i:Axis,∑j:Axis,(A i j:ℂ)^2

theorem act_normal_row (c:Bool) (A:RealMat) (η:S) (i:Axis):
    act (realMat A) (gammaInsert c η) i=comboM c (A i) η:=by
  cases c <;>rfl

theorem act_normal_norm (c:Bool) (A:RealMat) (η:S):
    arrayPair (act (realMat A) (gammaInsert c η)) (act (realMat A) (gammaInsert c η))=
      frobSq A*spinPair η η:=by
  unfold arrayPair frobSq
  simp only [act_normal_row,real_combo_M_norm,normSquared,Finset.sum_mul]

theorem array_smul_left {I:Type*} [Fintype I] (r:ℂ) (u v:I→S):
    arrayPair (r • u) v=star r*arrayPair u v:=by
  simp only [arrayPair,Pi.smul_apply,spin_smul_left,Finset.mul_sum]

theorem projected_normal_norm (c:Bool) (A:RealMat)
    (hs:symmetric (realMat A)) (ht:tracefree (realMat A)) (η:S):
    physicalPair (compressedMonogenic c (realMat A) (gammaInsert c η))
      (compressedMonogenic c (realMat A) (gammaInsert c η))=
      area/200*frobSq A*spinPair η η:=by
  rw [exact_normal_to_mono c _ hs ht,exact_physical_pair,compress,array_smul_left,array_smul_right,
    act_normal_norm]
  norm_num
  ring

theorem real_quad_norm (A:RealMat) (hs:symmetric (realMat A)) (ht:tracefree (realMat A)):
    pair (quad (realMat A)) (quad (realMat A))=area/40*frobSq A:=by
  rw [exact_quad_norm _ hs ht]
  unfold frobSq
  congr 1
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [←Complex.ofReal_pow]
  congr 1
  simp [realMat,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem normal_weighted_field (c:Bool) (A:Mat) (η:S):
    normalLift c (constantPolarized η (quadPoly A))=insertedField A (gammaInsert c η):=by
  funext s
  ext n
  simp only [normalLift,constantPolarized,insertedField,physicalField,linearField,gammaInsert,
    eval_quad,ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [G,LinearMap.coe_mk,AddHom.coe_mk]
  ring

theorem input_normal_norm (c:Bool) (A:Mat) (η:S):
    fieldPair (insertedField A (gammaInsert c η)) (insertedField A (gammaInsert c η))=
      pair (quad A) (quad A)*spinPair η η:=by
  rw [←normal_weighted_field,normal_isometry,scalar_pair_fact,eval_quad]

theorem actual_norm_fraction (c:Bool) (A:RealMat)
    (hs:symmetric (realMat A)) (ht:tracefree (realMat A)) (η:S):
    physicalPair (compressedMonogenic c (realMat A) (gammaInsert c η))
      (compressedMonogenic c (realMat A) (gammaInsert c η))=
      (1/5:ℂ)*fieldPair (insertedField (realMat A) (gammaInsert c η))
        (insertedField (realMat A) (gammaInsert c η)):=by
  rw [projected_normal_norm c A hs ht,input_normal_norm,real_quad_norm A hs ht]
  ring

end D4FluxActualQuadrupoleNormalCouplingNorm
#print axioms AdS4CFT3.D4FluxActualQuadrupoleNormalCouplingNorm.actual_norm_fraction
