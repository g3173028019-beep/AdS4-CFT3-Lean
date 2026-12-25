import AdS4CFT3.D4FluxActualHolomorphicHaarGram

/-! # Exact genuine probability-Haar holomorphic extremal fusion

The actual four-plane monomial product is again the literal
monomial with added occupation. Independent plane rotations
enforce the exact four-component selection in the actual
Haar pairing with an output. The closed angular moment and its
strict positivity give the normalized extremal multiplication
coefficient. This is a probability-Haar angular overlap, not
a full bulk interacting vertex or quantum SCFT structure
constant. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHolomorphicHaarFusion
open MvPolynomial
open scoped ComplexConjugate
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open D4FluxActualComplexPlaneRadialEuler (Ex)
open D4FluxActualIndependentComplexPhaseWeights (mode mode_add)
open D4FluxActualHolomorphicHaarGram (moment moment_pos actual_probability_pair)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxActualHaarAmbientGradientEnergy (pairing_smul_left pairing_smul_right)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRealSphereRotationalGreen (pair)
def amplitude (e:Ex):ℝ:=Real.sqrt (moment e)
def factor (e:Ex):ℂ:=((amplitude e)⁻¹:ℝ)
def normalMode (e:Ex):P:=factor e • mode true e
theorem amplitude_pos (e:Ex):0 < amplitude e:=Real.sqrt_pos_of_pos (moment_pos e)
theorem amplitude_sq (e:Ex):amplitude e^2=moment e:=Real.sq_sqrt (moment_pos e).le
theorem factor_real (e:Ex):star (factor e)=factor e:=Complex.conj_ofReal _
theorem scaled_probability_pair (a b:ℂ) (f g:P):
    pair (evalPoly (a • f)) (evalPoly (b • g))/area=
      star a*b*(pair (evalPoly f) (evalPoly g)/area):=by
  rw [map_smul,map_smul,pairing_smul_left,pairing_smul_right]
  ring
theorem normalized_probability_pair (e f:Ex):
    pair (evalPoly (normalMode e)) (evalPoly (normalMode f))/area=if e=f then 1 else 0:=by
  rw [normalMode,normalMode,scaled_probability_pair,factor_real,actual_probability_pair]
  by_cases H:e=f
  · subst f
    unfold factor
    have E:((amplitude e:ℂ)^2)=(moment e:ℂ):=by exact_mod_cast amplitude_sq e
    have P:(amplitude e:ℂ)≠0:=by exact_mod_cast (amplitude_pos e).ne'
    rw [←E]
    push_cast
    field_simp [P] <;> simp
  · simp [H]
theorem exact_probability_cubic (e f h:Ex):
    pair (evalPoly (mode true h)) (evalPoly (mode true e*mode true f))/area=
      if h=e+f then (moment h:ℂ) else 0:=by
  rw [←mode_add,actual_probability_pair]
theorem normal_product (e f:Ex):
    normalMode e*normalMode f=(factor e*factor f) • mode true (e+f):=by
  simp only [normalMode,mode_add,smul_eq_C_mul,map_mul]
  ring
theorem normalized_probability_cubic (e f h:Ex):
    pair (evalPoly (normalMode h)) (evalPoly (normalMode e*normalMode f))/area=
      if h=e+f then
        ((amplitude h/(amplitude e*amplitude f):ℝ):ℂ) else 0:=by
  rw [normal_product,normalMode,scaled_probability_pair,factor_real,actual_probability_pair]
  by_cases H:h=e+f
  · simp only [if_pos H]
    unfold factor
    have E:=amplitude_sq h
    norm_cast
    field_simp [(amplitude_pos e).ne',(amplitude_pos f).ne',(amplitude_pos h).ne']
    nlinarith
  · simp [H]
end AdS4CFT3.D4FluxActualHolomorphicHaarFusion
#print axioms AdS4CFT3.D4FluxActualHolomorphicHaarFusion.normalized_probability_cubic
