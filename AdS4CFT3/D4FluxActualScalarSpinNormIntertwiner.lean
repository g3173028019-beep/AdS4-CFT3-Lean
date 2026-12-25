import AdS4CFT3.D4FluxActualRealScalarSpinFischerNorm
import AdS4CFT3.D4FluxActualScalarSpinHarmonicCoupling

/-! # Identify the actual norm fractions with the true polynomial Fischer fields

The continuous scalar-polarized, Dirac-gradient and
normal-gradient fields used in the actual Haar norm
proof are precisely the evaluations of the earlier
actual Cartesian Fock polynomial field, its actual
Dirac derivative, and the actual normal slash of that
derivative. The proof is component evaluation of true
constant Clifford matrices and polynomial derivatives,
not a second assumed representation of the state.

Therefore the actual physical upper/normal-monogenic
Fischer components constructed from each real scalar
harmonic with real gradient have precisely the
independently computed physical Haar norm fractions.
This joins actual finite polynomial constraints and
actual continuous Hilbert pairing without importing
the old complete spectral closure.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualScalarSpinNormIntertwiner
open D4FluxActualRealScalarSpinFischerNorm (upperField actual_split_fractions)
open D4FluxActualRealScalarSpinOverlap (realScalar)
open D4FluxActualTensorPolynomialTT (scalarHarmonic)
open D4FluxActualRealScalarSpinGradientNorm
open D4FluxActualScalarSpinHarmonicCoupling (Spin polarize polarize_apply)
open D4FluxActualDiracLaplacianFischer (lower upper)
open D4FluxRaritaActualPolynomialOps (P F actual dp gp x dp_apply value value_sum value_x value_gp value_smul value_add)
open D4FluxRaritaWeylCliffordAlgebra (D slash D_apply slash_apply Axis)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxRealSpherePolynomialDensity (evalPoly eval_apply coord)
open D4FluxEightCliffordChiralRealization (S Ket G gamma roots phase flip)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

def chiralPolar (c:Bool) (η:S):Spin:=fun b s=>if b=c then η s else 0
def evaluated (c:Bool) (f:F):Field:=fun s=>evalPoly (f c s)
theorem evaluated_point (c:Bool) (f:F) (s:Ket) (n:Sphere):
    evaluated c f s n=value (complexify n.1) f c s:=eval_apply _ _

theorem scalar_agrees (c:Bool) (η:S) (f:P):
    evaluated c (polarize (chiralPolar c η) f)=constantPolarized η f:=by
  funext s
  unfold evaluated constantPolarized
  rw [polarize_apply,show chiralPolar c η c s=η s by simp [chiralPolar],←MvPolynomial.smul_eq_C_mul,map_smul]

theorem derivative_agrees (c:Bool) (η:S) (f:P) (i:Axis):
    actual.deriv i (polarize (chiralPolar c η) f)=polarize (chiralPolar c η) (pderiv i f):=by
  rw [show actual.deriv i=dp i by rfl]
  funext b s
  rw [dp_apply,polarize_apply,polarize_apply,pderiv_C_mul]

theorem gradient_agrees (c:Bool) (η:S) (f:P):
    evaluated (!c) (D actual (polarize (chiralPolar c η) f))=gradient c η f:=by
  funext s
  ext n
  rw [evaluated_point,D_apply,value_sum]
  have G0 (i:Axis):actual.Γ i=gp i:=rfl
  simp only [Finset.sum_apply,derivative_agrees,G0,value_gp,D4FluxActualRealScalarSpinGradientNorm.gradient,
    ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold value
  rw [polarize_apply,Bool.not_not,map_mul,eval_C]
  simp [chiralPolar,gamma,G,eval_apply] <;>ring

theorem normal_gradient_agrees (c:Bool) (η:S) (f:P):
    evaluated c (slash actual (D actual (polarize (chiralPolar c η) f)))=
      normalLift c (gradient c η f):=by
  funext s
  ext n
  rw [evaluated_point,slash_apply,value_sum]
  have G0 (i:Axis):actual.Γ i=gp i:=rfl
  have X0 (i:Axis):actual.X i=x i:=rfl
  simp only [Finset.sum_apply,G0,X0,value_x,value_gp,
    normalLift,ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  have E:=congrArg (fun w:Field=>w (flip i s) n) (gradient_agrees c η f)
  rw [evaluated_point] at E
  rw [E]
  change complexify n.1 i*(roots (phase c i s)*gradient c η f (flip i s) n)=
    roots (phase c i s)*(complexify n.1 i*gradient c η f (flip i s) n)
  ring

theorem partner_agrees (c:Bool) (n:ℕ) (η:S) (f:P):
    evaluated c (slash actual (lower actual (n:ℂ) (polarize (chiralPolar c η) f)))=
      partner c (n+1) η f:=by
  unfold lower
  rw [map_smul]
  have E (a:ℂ) (w:F):evaluated c (a • w)=fun s=>a • evaluated c w s:=by
    funext s
    change evalPoly (a • w c s)=a • evalPoly (w c s)
    exact map_smul evalPoly a (w c s)
  rw [E,normal_gradient_agrees]
  unfold partner
  have H:(8+2*(n:ℂ))⁻¹=(2*((n+1:ℕ):ℂ)+6)⁻¹:=by
    congr 1
    push_cast
    ring
  rw [H]

theorem upper_agrees (c:Bool) (n:ℕ) (η:S) (f:P):
    evaluated c (upper actual (n:ℂ) (polarize (chiralPolar c η) f))=
      upperField c (n+1) η f:=by
  unfold upper
  have E (u v:F):evaluated c (u-v)=evaluated c u-evaluated c v:=by
    funext s
    exact map_sub evalPoly _ _
  rw [E,scalar_agrees,partner_agrees] <;>rfl

theorem actual_polynomial_norm_split {n:ℕ} {f:P} (hf:scalarHarmonic (n+1) f)
    (h:realScalar f) (hG:realGradient f) (c:Bool) (η:S):
    let w:=evaluated c (polarize (chiralPolar c η) f)
    let u:=evaluated c (upper actual (n:ℂ) (polarize (chiralPolar c η) f))
    let v:=evaluated c (slash actual (lower actual (n:ℂ) (polarize (chiralPolar c η) f)))
    fieldPair u u=((((n+1:ℕ):ℂ)+6)/(2*((n+1:ℕ):ℂ)+6))*fieldPair w w∧
    fieldPair v v=(((n+1:ℕ):ℂ)/(2*((n+1:ℕ):ℂ)+6))*fieldPair w w∧
    fieldPair u v=0:=by
  dsimp only
  rw [scalar_agrees,upper_agrees,partner_agrees]
  exact actual_split_fractions hf (by omega) h hG c η

end D4FluxActualScalarSpinNormIntertwiner
#print axioms AdS4CFT3.D4FluxActualScalarSpinNormIntertwiner.partner_agrees
#print axioms AdS4CFT3.D4FluxActualScalarSpinNormIntertwiner.actual_polynomial_norm_split
