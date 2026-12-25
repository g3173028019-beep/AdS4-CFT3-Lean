import AdS4CFT3.D4FluxActualTensorHaarHarmonicLayers
import AdS4CFT3.D4FluxAmbientHarmonicFormWeakTests

/-! # Exact harmonic top and lower parts of scalar coordinate multiplication

For the actual eight-variable polynomial coefficient scalar
Laplace operator, a harmonic degree-n f has derivative of
degree n−1 and the trace-subtracted coordinate multiple
X_i f−r²∂_i f/[2(n+3)] is harmonic of degree n+1.
These are identities in actual polynomials. Their restrictions
supply the two scalar angular layers in the weak transverse
normal tests for rank-two tensor harmonics. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualScalarHarmonicTop
open D4FluxAmbientFormOscillator (Axis End degree euler lap)
open D4FluxAmbientDualRadialOscillator (radiusSquare lap_radiusSquare euler_radiusSquare)
open D4FluxActualAmbientExteriorForms (P Form actual left_tmul xP_apply)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorHaarHarmonicLayers (scalarRep scalar_harmonic_embed)
open D4FluxRaritaActualEulerHomogeneity (scalarEuler)
open D4FluxActualHaarFormHilbertRestriction (restrict_radius)
open MvPolynomial
open scoped TensorProduct

def r2:P:=∑a:Axis,X a*X a
theorem scalarEmbed_r2 (f:P):radiusSquare actual (scalarEmbed f)=scalarEmbed (r2*f):=by
  simp only [radiusSquare,D4FluxAmbientFormOscillator.compose_apply,scalarEmbed_X,r2,Finset.sum_mul,
    map_sum,mul_assoc]
theorem scalarRep_r2 (f:P):scalarRep (r2*f)=scalarRep f:=by
  change D4FluxActualHaarFormHilbertRestriction.restrict 0 (scalarEmbed (r2*f))=_
  rw [←scalarEmbed_r2,restrict_radius]
  rfl
theorem ambient_partial {n:ℕ} {f:P} (hf:scalarHarmonic n f) (a:Axis):
    euler actual (actual.p a (scalarEmbed f))=((n:ℂ)-1) • actual.p a (scalarEmbed f)∧
      lap actual (actual.p a (scalarEmbed f))=0:=by
  have E:=((D4FluxAmbientHarmonicFormSpaces.harmonic_mem actual _ _ _).mp
    ((scalar_harmonic_embed _ _).mp hf))
  constructor
  · rw [D4FluxAmbientFormGradeShift.euler_p,E.1.1,map_smul]
    module
  · rw [D4FluxAmbientFormOscillator.lap_p,E.2,map_zero]
theorem scalar_harmonic_derivative {n:ℕ} {f:P} (hf:scalarHarmonic n f) (hn:0 < n) (a:Axis):
    scalarHarmonic (n-1) (pderiv a f):=by
  have E:=ambient_partial hf a
  refine ⟨?_,scalarEmbed_inj ?_⟩
  · rw [scalarEuler_hom_derivative hf.1,Nat.cast_sub (by omega:1≤n)]
    norm_num
  · rw [←scalarEmbed_lap,map_zero,←scalarEmbed_derivative,E.2]
theorem scalar_derivative_or_zero {n:ℕ} {f:P} (hf:scalarHarmonic n f) (a:Axis):
    scalarHarmonic (n-1) (pderiv a f):=by
  by_cases hn:n=0
  · subst n
    rw [degree_zero_derivative (by simpa using hf.1)]
    simp [scalarHarmonic,scalarEuler]
  · exact scalar_harmonic_derivative hf (Nat.pos_of_ne_zero hn) a

def coeffTop (n:ℕ):ℂ:=1/(2*((n:ℂ)+3))
def top (n:ℕ) (a:Axis) (f:P):P:=X a*f-coeffTop n • (r2*pderiv a f)
theorem top_lap {n:ℕ} {f:P} (hf:scalarHarmonic n f) (a:Axis):scalarLap (top n a f)=0:=by
  apply scalarEmbed_inj
  rw [←scalarEmbed_lap,map_zero]
  have H:=((D4FluxAmbientHarmonicFormSpaces.harmonic_mem actual _ _ _).mp
    ((scalar_harmonic_embed _ _).mp hf))
  have D:=ambient_partial hf a
  simp only [top,map_sub,map_smul,←scalarEmbed_X,←scalarEmbed_r2,←scalarEmbed_derivative]
  rw [D4FluxAmbientFormOscillator.lap_x, H.2,map_zero,zero_add,
    lap_radiusSquare,D.2,map_zero,zero_add,D.1,smul_smul,←add_smul,smul_smul]
  have E:coeffTop n*(4*((n:ℂ)-1)+16)=2:=by
    unfold coeffTop
    have N:(n:ℂ)+3≠0:=by exact_mod_cast (show n+3≠0 by omega)
    field_simp [N];ring
  rw [E,sub_self]
theorem top_euler {n:ℕ} {f:P} (hf:scalarHarmonic n f) (a:Axis):
    scalarEuler (top n a f)=((n+1:ℕ):ℂ) • top n a f:=by
  apply scalarEmbed_inj
  rw [←scalarEmbed_euler,map_smul]
  have H:=((D4FluxAmbientHarmonicFormSpaces.harmonic_mem actual _ _ _).mp
    ((scalar_harmonic_embed _ _).mp hf))
  have D:=ambient_partial hf a
  simp only [top,map_sub,map_smul,←scalarEmbed_X,←scalarEmbed_r2,←scalarEmbed_derivative,
    D4FluxAmbientFormGradeShift.euler_x,H.1.1,euler_radiusSquare,D.1,Nat.cast_add]
  module
theorem top_harmonic {n:ℕ} {f:P} (hf:scalarHarmonic n f) (a:Axis):scalarHarmonic (n+1) (top n a f):=
  ⟨top_euler hf a,top_lap hf a⟩
theorem coordinate_actual_split (n:ℕ) (a:Axis) (f:P):
    scalarRep (X a*f)=scalarRep (top n a f)+coeffTop n • scalarRep (pderiv a f):=by
  rw [top,map_sub,map_smul,scalarRep_r2,sub_add_cancel]
end D4FluxActualScalarHarmonicTop
#print axioms AdS4CFT3.D4FluxActualScalarHarmonicTop.top_harmonic
