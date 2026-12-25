import AdS4CFT3.ThermalFluxTraces

/-! Absorption equals imaginary boundary response for the genuine finite-T
wave. Positivity for positive frequency follows from inward horizon flux. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

def inAmplitude (s xi ω:ℝ):ℂ:=Complex.betaIntegral (aMode s xi (ω:ℂ)+(s:ℂ)) (bMode s xi (ω:ℂ))
def sourceAmplitude (s xi ω:ℝ):ℂ:=sourceDatum (aMode s xi (ω:ℂ)) (bMode s xi (ω:ℂ)) s

theorem real_parameters {s:ℝ}(xi ω:ℝ)(hS:s<1):0<(aMode s xi (ω:ℂ)).re ∧ 0<(bMode s xi (ω:ℂ)).re:=by
  obtain ⟨A,B⟩:=upper_real_parts s xi (ω:ℂ);rw[A,B];simp;linarith

lemma area_division (A B:ℂ)(hA:A≠0):symArea A B=Complex.normSq A*(B/A).im:=by
  have K(G:ℂ):symArea A (A*G)=Complex.normSq A*G.im:=by simp [symArea,Complex.normSq_apply,Complex.mul_re,Complex.mul_im];ring
  have E:A*(B/A)=B:=by field_simp
  rw[←K,E]

/-- Matching the *same* conserved flux at both noncompact ends. The convention
here is inward positive; with e^(−iωt), B/A has positive imaginary part at
positive frequency. A generating-functional sign may be chosen separately. -/
theorem absorption_identity {s:ℝ}(xi ω:ℝ)(hs:0<s)(hS:s<1):
    2*s*Complex.normSq (sourceAmplitude s xi ω)*(green s xi (ω:ℂ)).im=ω*Complex.normSq (inAmplitude s xi ω):=by
  let a:=aMode s xi (ω:ℂ);let b:=bMode s xi (ω:ℂ);let p:=horizonExp (ω:ℂ)
  let F:=thermalField s xi (ω:ℂ)
  obtain ⟨ha,hb⟩:=real_parameters xi ω hS
  obtain ⟨hR,hKG⟩:=real_axis_field xi ω hs hS
  obtain ⟨J,hJ⟩:=conserved_on ω (thermalMass s) (angularSpec xi) hR hKG
  have J0:Tendsto (inwardFlux F) (𝓝[>]0) (𝓝 J):=by
    apply tendsto_const_nhds.congr';filter_upwards[self_mem_nhdsWithin,nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (Iio_mem_nhds zero_lt_one)] with u hu hU;exact (hJ u ⟨hu,hU⟩).symm
  have J1:Tendsto (inwardFlux F) (𝓝[<]1) (𝓝 J):=by
    apply tendsto_const_nhds.congr';filter_upwards[self_mem_nhdsWithin,nhdsWithin_le_nhds (s:=Iio (1:ℝ)) (Ioi_mem_nhds zero_lt_one)] with u hU hu;exact (hJ u ⟨hu,hU⟩).symm
  have H0:Tendsto (inwardFlux F) (𝓝[>]0) (𝓝 (2*s*symArea (sourceDatum a b s) (responseDatum a b s))):=boundary_current p ha.le hb hs hS
  have H1:Tendsto (inwardFlux F) (𝓝[<]1) (𝓝 (ω*Complex.normSq (inAmplitude s xi ω))):=horizon_current (betaMinus s) ω ha.le hb hs
  have L:=(tendsto_nhds_unique H0 J0).trans (tendsto_nhds_unique J1 H1)
  rw[area_division _ _ (sourceDatum_ne hb hs),beta_quotient ha hb hs hS] at L
  change 2*s*Complex.normSq (sourceDatum a b s)*((Complex.Gamma (-(s:ℂ))/Complex.Gamma (s:ℂ)*(Complex.Gamma (a+(s:ℂ))*Complex.Gamma (b+(s:ℂ)))/(Complex.Gamma a*Complex.Gamma b)).im)=_
  linarith only [L]

/-- Strict positive absorption at every positive frequency, at all real ξ. -/
theorem spectral_positive {s ω:ℝ}(xi:ℝ)(hs:0<s)(hS:s<1)(hw:0<ω):0<(green s xi (ω:ℂ)).im:=by
  obtain ⟨ha,hb⟩:=real_parameters xi ω hS
  have Z:inAmplitude s xi ω≠0:=(incoming_horizon ha.le hb hs (horizonExp (ω:ℂ)) (betaMinus s)).2
  have L:=absorption_identity xi ω hs hS
  have H:0<ω*Complex.normSq (inAmplitude s xi ω):=mul_pos hw (Complex.normSq_pos.mpr Z)
  rw[←L] at H;exact pos_of_mul_pos_right H (mul_nonneg (by positivity) (Complex.normSq_nonneg _))

theorem normalized_absorption {s:ℝ}(xi ω:ℝ)(hs:0<s)(hS:s<1):2*s*(green s xi (ω:ℂ)).im=ω*Complex.normSq (inAmplitude s xi ω/sourceAmplitude s xi ω):=by
  have hA:sourceAmplitude s xi ω≠0:=sourceDatum_ne (real_parameters xi ω hS).2 hs
  have hN:Complex.normSq (sourceAmplitude s xi ω)≠0:=(Complex.normSq_pos.mpr hA).ne'
  rw[Complex.normSq_div];field_simp [hN];linear_combination absorption_identity xi ω hs hS

/-- Independent beta amplitudes give the transmission coefficient through the
future horizon, with a boundary source normalized to one. -/
theorem transmission_gamma {s:ℝ}(xi ω:ℝ)(hs:0<s)(hS:s<1):
  inAmplitude s xi ω/sourceAmplitude s xi ω=
  (Complex.Gamma (aMode s xi (ω:ℂ)+(s:ℂ))*Complex.Gamma (bMode s xi (ω:ℂ)+(s:ℂ)))/(Complex.Gamma (1-I*(ω:ℂ))*Complex.Gamma (s:ℂ)):=by
  obtain ⟨ha,hb⟩:=real_parameters xi ω hS
  let a:=aMode s xi (ω:ℂ);let b:=bMode s xi (ω:ℂ)
  have ha':0<(a+(s:ℂ)).re:=by change 0<(aMode s xi (ω:ℂ)).re+s;linarith
  have E:a+(s:ℂ)+b=1-I*(ω:ℂ):=by unfold a b aMode bMode gaussA gaussB horizonExp betaMinus;push_cast;ring
  unfold inAmplitude sourceAmplitude sourceDatum;change Complex.betaIntegral (a+(s:ℂ)) b/Complex.betaIntegral (s:ℂ) b=_
  rw[Complex.betaIntegral_eq_Gamma_mul_div _ _ ha' hb,Complex.betaIntegral_eq_Gamma_mul_div _ _ (show 0<(s:ℂ).re from hs) hb,E,add_comm (s:ℂ) b]
  have G:Complex.Gamma (1-I*(ω:ℂ))≠0:=Complex.Gamma_ne_zero_of_re_pos (by simp[Complex.mul_re])
  have S:Complex.Gamma (s:ℂ)≠0:=Complex.Gamma_ne_zero_of_re_pos hs
  have B:Complex.Gamma b≠0:=Complex.Gamma_ne_zero_of_re_pos hb
  have T:Complex.Gamma (b+(s:ℂ))≠0:=Complex.Gamma_ne_zero_of_re_pos (by change 0<(bMode s xi (ω:ℂ)).re+s;linarith)
  change _=(Complex.Gamma (a+(s:ℂ))*Complex.Gamma (b+(s:ℂ)))/(Complex.Gamma (1-I*(ω:ℂ))*Complex.Gamma (s:ℂ));field_simp[G,S,B,T,Complex.Gamma_ne_zero_of_re_pos hb]

#print axioms absorption_identity
#print axioms spectral_positive
#print axioms transmission_gamma
end
end AdS4CFT3.Scalar.Thermal
