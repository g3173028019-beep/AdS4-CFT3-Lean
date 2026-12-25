import AdS4CFT3.TwistedABJMRankOneExteriorPoleDivergence
/-! # Exterior Wilson divergence on a unit-topological physical arc

The explicit true principal fixture with k=7, r₀=-i
has an exterior Wilson pole even along unit modulus
topological fugacities, not just a complex radial path.
Use the real Cayley arc r(t)=-i(1+it)/(1-it), t real.
It has unit norm, equals -i only at t=0, and τ(r(t))
also has unit norm. Therefore the true complete signed
inserted index norm diverges at this actual physical
point along the real punctured source arc, with the
same positive central angles and exact genus/flux. -/
noncomputable section
open scoped Classical Topology ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset

def endpointPhysicalRatioArc(t:ℝ):ℂ:=(-I)*(1+I*(t:ℂ))/(1-I*(t:ℂ))

theorem endpoint_physical_ratio_arc_denom_nonzero(t:ℝ):1-I*(t:ℂ)≠0:=by
  intro E
  have A:=congrArg Complex.re E
  simp [mul_re] at A

theorem endpoint_physical_ratio_arc_numer_nonzero(t:ℝ):1+I*(t:ℂ)≠0:=by
  intro E
  have A:=congrArg Complex.re E
  simp [mul_re] at A

theorem endpoint_physical_ratio_arc_norm(t:ℝ):‖endpointPhysicalRatioArc t‖=1:=by
  unfold endpointPhysicalRatioArc
  rw [norm_div,norm_mul,norm_neg,norm_I,one_mul]
  have E:conj (1+I*(t:ℂ))=1-I*(t:ℂ):=by simp [sub_eq_add_neg]
  rw [←E,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr (endpoint_physical_ratio_arc_numer_nonzero t))]

theorem endpoint_physical_tau_arc_norm(t:ℝ):‖rankOneRatioTopologicalParam 7 (endpointPhysicalRatioArc t)‖=1:=by
  unfold rankOneRatioTopologicalParam
  rw [norm_inv,norm_pow,endpoint_physical_ratio_arc_norm,one_pow,inv_one]

theorem endpoint_physical_ratio_arc_at_zero:endpointPhysicalRatioArc 0=-I:=by
  simp [endpointPhysicalRatioArc]

theorem endpoint_physical_ratio_arc_not_center {t:ℝ}(nt:t≠0):endpointPhysicalRatioArc t≠ -I:=by
  intro E
  unfold endpointPhysicalRatioArc at E
  have A:= (div_eq_iff (endpoint_physical_ratio_arc_denom_nonzero t)).mp E
  have T:=mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) A
  have B:2*I*(t:ℂ)=0:=by linear_combination T
  exact nt (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp B).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)))

theorem endpoint_physical_ratio_arc_punctured_tendsto:
    Tendsto endpointPhysicalRatioArc (𝓝[≠](0:ℝ)) (𝓝[≠](-I)):=by
  have C:ContinuousAt endpointPhysicalRatioArc 0:=by
    unfold endpointPhysicalRatioArc
    have F:ContinuousAt (fun t:ℝ=>I*(t:ℂ)) 0:=continuousAt_const.mul Complex.continuous_ofReal.continuousAt
    have A:ContinuousAt (fun t:ℝ=>1+I*(t:ℂ)) 0:=continuousAt_const.add F
    have B:ContinuousAt (fun t:ℝ=>1-I*(t:ℂ)) 0:=continuousAt_const.sub F
    exact (continuousAt_const.mul A).div B (endpoint_physical_ratio_arc_denom_nonzero 0)
  have T:Tendsto endpointPhysicalRatioArc (𝓝[≠](0:ℝ)) (𝓝 (-I)):=by
    simpa only [endpoint_physical_ratio_arc_at_zero] using C.tendsto.mono_left (show 𝓝[≠](0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨T,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t H
  exact endpoint_physical_ratio_arc_not_center H

theorem endpoint_principal_exterior_unit_physical_divergence {q:ℕ}(hq:0<q):
    Tendsto (fun t:ℝ=>‖actualAllGenusInsertedIndex (N:=1) (2*1+1) (rankOneUniversalOddFlux 1) (rank_one_universal_odd_flux_balanced 1)
      (phaseFugacity_nonzero rankOneNeutralEndpointPrincipalAngles) (phaseFugacity_balanced rank_one_neutral_endpoint_principal)
      (principalHalfFugacity rankOneNeutralEndpointPrincipalAngles)
      (actualOrbitalMultiTrace (k:=7) (τ:=rankOneRatioTopologicalParam 7 (endpointPhysicalRatioArc t))
        endpointPrincipalWilsonUpper (endpointPrincipalExteriorWilsonWinding q))‖)
      (𝓝[≠](0:ℝ)) atTop:=
  (endpoint_principal_exterior_full_signed_divergence hq).comp endpoint_physical_ratio_arc_punctured_tendsto

#print axioms endpoint_principal_exterior_unit_physical_divergence
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
