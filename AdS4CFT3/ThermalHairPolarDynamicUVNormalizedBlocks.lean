import AdS4CFT3.ThermalHairPolarDynamicUVCompletePotential
import AdS4CFT3.ThermalHairPolarDynamicUVWeightedBound
import AdS4CFT3.ThermalHairPolarDynamicSymmetricEnergyShift

/-!
# Full S-shift and physical spectral normalization for the coupled system

The compactified coefficients represent the full symmetric
frequency-independent potential, not a projected 1×1 sector.
The non-diagonal shift retains all Riccati terms. Conjugating by
Y=r W and weighting by the original optical speed s=r²F
gives the exact real two-component quadratic used for the
global pure-real growth comparison.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Complex ComplexConjugate

def compactReference (q:Data) (r:ℝ):RealBlocks:=
  ⟨K11 q/r^2,K12 q/r^4,K22 q/r^4,
    drift11 q/r^3,drift12 q/r,drift21 q/r^3,drift22 q/r,
    baseV11normalized q/r^2,baseV12 q,r^2*baseV22scaled q⟩

def pointShift (q:Data) (r:ℝ):SymShift:=
  ⟨aHat q/r,r*cHat q,r^3*correctedBhat q⟩
def pointShiftJet (q:Data) (r:ℝ):SymShift:=
  ⟨(aHatDot q-aHat q)/r^2,cHatDot q+cHat q,r^2*(correctedBhatDot q+3*correctedBhat q)⟩

def correctedReference (q:Data) (r:ℝ):RealBlocks:=
  fullShiftBlocks (compactReference q r) (pointShift q r) (pointShiftJet q r)

theorem normalized_shifted_entries (q:Data) (r:ℝ) (rn:r≠0) (h:q.rho=(r⁻¹)^2):
    (correctedReference q r).v11=deformedV11normalized q/r^2 ∧
    (correctedReference q r).v12=correctedV12 q ∧
    (correctedReference q r).v22=r^2*correctedV22scaled q:=by
  dsimp [correctedReference,fullShiftBlocks,compactReference,pointShift,pointShiftJet,
    deformedV11normalized,correctedV12,deformedV12,correctedV22scaled,deformedV22scaled,
    correctedBhat,correctedBhatDot]
  rw [h]
  refine ⟨?_,?_,?_⟩ <;> field_simp [rn] <;> ring

def normalizedGrav (q:Data):ℝ:=q.F*deformedV11normalized q
def normalizedMixed (q:Data) (r:ℝ):ℝ:=r*q.F*correctedV12 q
def normalizedScalar (q:Data) (r:ℝ):ℝ:=q.F*r^2*correctedV22scaled q

theorem normalized_quadratic_exact (q:Data) (r:ℝ) (rn:r≠0) (h:q.rho=(r⁻¹)^2)
    (X W:ℂ):
    (r^2*q.F)*quadratic (correctedReference q r).v11 (correctedReference q r).v12
      (correctedReference q r).v22 X W=
      twoPotential (normalizedGrav q) (normalizedMixed q r) (normalizedScalar q r)
        X ((r:ℂ)*W):=by
  obtain ⟨a,b,c⟩:=normalized_shifted_entries q r rn h
  rw [a,b,c]
  unfold quadratic twoPotential normalizedGrav normalizedMixed normalizedScalar
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,
    zero_mul,mul_zero,sub_zero,add_zero]
  field_simp [rn] <;> ring

def gramLeading (q:Data):ℝ:=2*q.d^2*q.lam*(q.lam+2)/q.L^2
def gramMix (q:Data) (r:ℝ):ℝ:=q.d*q.lam*q.P/(r*q.L)

def physicalWeight11 (q:Data) (r:ℝ):ℝ:=
  2*q.d^2*q.lam*(q.gamma*q.lam*q.P^2*q.rho+q.lam+2)/(r^2*q.F*q.L^2)
def physicalWeight12 (q:Data) (r:ℝ):ℝ:=
  2*q.d*q.gamma*q.lam*q.P/(r^2*q.F*q.L)
def physicalWeight22 (q:Data):ℝ:=2*q.gamma/q.F

theorem normalized_spectral_weight_exact (q:Data) (r:ℝ) (rn:r≠0)
    (f:q.F≠0) (l:q.L≠0) (h:q.rho=(r⁻¹)^2) (X W:ℂ):
    (r^2*q.F)*quadratic (physicalWeight11 q r) (physicalWeight12 q r)
      (physicalWeight22 q) X W=
      gramLeading q*normSq X+2*q.gamma*normSq ((r:ℂ)*W+(gramMix q r:ℂ)*X):=by
  unfold physicalWeight11 physicalWeight12 physicalWeight22 gramLeading gramMix quadratic
  rw [h]
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,
    zero_mul,mul_zero,sub_zero,add_zero]
  field_simp [rn,f,l] <;> ring

theorem gramLeading_pos (q:Data) (d:q.d≠0) (l:q.L≠0) (p:0<q.lam):
    0<gramLeading q:=by
  unfold gramLeading
  positivity

theorem original_spectral_comparison_from_normalized (q:Data) (r C:ℝ) (rp:0<r)
    (fp:0<q.F) (ln:q.L≠0) (h:q.rho=(r⁻¹)^2)
    (B:∀X Y:ℂ,-C*(gramLeading q*normSq X+2*q.gamma*normSq (Y+(gramMix q r:ℂ)*X))≤
      twoPotential (normalizedGrav q) (normalizedMixed q r) (normalizedScalar q r) X Y):
    ∀X W:ℂ,-C*quadratic (physicalWeight11 q r) (physicalWeight12 q r) (physicalWeight22 q) X W≤
      quadratic (correctedReference q r).v11 (correctedReference q r).v12 (correctedReference q r).v22 X W:=by
  intro X W
  have j:=B X ((r:ℂ)*W)
  rw [←normalized_quadratic_exact q r rp.ne' h X W,
    ←normalized_spectral_weight_exact q r rp.ne' fp.ne' ln h X W] at j
  apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos rp) fp)
  nlinarith

#print axioms normalized_shifted_entries
#print axioms normalized_spectral_weight_exact
#print axioms original_spectral_comparison_from_normalized
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
