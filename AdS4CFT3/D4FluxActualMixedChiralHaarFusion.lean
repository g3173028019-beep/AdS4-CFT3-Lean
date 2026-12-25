import AdS4CFT3.D4FluxActualHolomorphicHaarFusion
import AdS4CFT3.D4FluxActualABJMChiralMixedHaarGram

/-! # Exact unit-probability angular fusion in the actual signed chiral complex structure

The four genuine mixed A,B plane coordinates have opposite
physical Hopf charges on B, but the true probability Haar Gram
of their occupation monomials is factorial and diagonal. Use
this original mixed Gram and literal mixed polynomial product
to compute the exact normalized angular multiplication.
This is the signed chiral compact angular letter model,
including neutral meson and negative-charge letters; it is
not an interacting boundary OPE or CFT normalization.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualMixedChiralHaarFusion
open MvPolynomial
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxActualComplexPlaneRadialEuler (Ex)
open D4FluxActualABJMChiralMixedComplexStructure (mixedMode mixed_mode_add)
open D4FluxActualABJMChiralMixedHaarGram (true_mixed_probability_pair)
open D4FluxActualHolomorphicHaarFusion (amplitude amplitude_pos amplitude_sq factor factor_real scaled_probability_pair)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxActualHolomorphicHaarGram (moment)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRealSphereRotationalGreen (pair)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

def normalMixed (e:Ex):P:=factor e • mixedMode e

theorem normalized_probability_pair (e f:Ex):
    pair (evalPoly (normalMixed e)) (evalPoly (normalMixed f))/area=
      if e=f then 1 else 0:=by
  rw [normalMixed,normalMixed,scaled_probability_pair,factor_real,true_mixed_probability_pair]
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
    pair (evalPoly (mixedMode h)) (evalPoly (mixedMode e*mixedMode f))/area=
      if h=e+f then (moment h:ℂ) else 0:=by
  rw [←mixed_mode_add,true_mixed_probability_pair]

theorem normalized_product (e f:Ex):
    normalMixed e*normalMixed f=(factor e*factor f) • mixedMode (e+f):=by
  simp only [normalMixed,mixed_mode_add,smul_eq_C_mul,map_mul]
  ring

theorem normalized_probability_cubic (e f h:Ex):
    pair (evalPoly (normalMixed h)) (evalPoly (normalMixed e*normalMixed f))/area=
      if h=e+f then ((amplitude h/(amplitude e*amplitude f):ℝ):ℂ) else 0:=by
  rw [normalized_product,normalMixed,scaled_probability_pair,factor_real,true_mixed_probability_pair]
  by_cases H:h=e+f
  · simp only [if_pos H]
    unfold factor
    have E:=amplitude_sq h
    norm_cast
    field_simp [(amplitude_pos e).ne',(amplitude_pos f).ne',(amplitude_pos h).ne']
    nlinarith
  · simp [H]

theorem normalized_cubic_nonzero_iff (e f h:Ex):
    pair (evalPoly (normalMixed h)) (evalPoly (normalMixed e*normalMixed f))/area≠0↔h=e+f:=by
  rw [normalized_probability_cubic]
  by_cases H:h=e+f
  · rw [if_pos H]
    have P:0<amplitude h/(amplitude e*amplitude f):=div_pos (amplitude_pos h) (mul_pos (amplitude_pos e) (amplitude_pos f))
    have N:((amplitude h/(amplitude e*amplitude f):ℝ):ℂ)≠0:=by exact_mod_cast P.ne'
    exact ⟨fun _=>H,fun _=>N⟩
  · simp [H]

end D4FluxActualMixedChiralHaarFusion
#print axioms AdS4CFT3.D4FluxActualMixedChiralHaarFusion.normalized_probability_cubic
#print axioms AdS4CFT3.D4FluxActualMixedChiralHaarFusion.normalized_cubic_nonzero_iff
