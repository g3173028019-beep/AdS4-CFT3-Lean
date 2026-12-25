import AdS4CFT3.ThermalQuotientThermalEnergy
import AdS4CFT3.ThermalQuotientThermalExterior
/-! Free-energy and horizon-entropy differences at the same prescribed
physical temperature and mixed boundary condition. No integration of a
Landau equation of state is assumed. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section
lemma qTherm_limit_identity (g:ℝ){γ:ℝ}(Y:0<γ):
    (-(qTemperatureCoeff γ)/4)^2/γ+(γ*(qFixBase g γ*qShapeOverlap+qBareFourth g γ/4))/γ+(qFixBase g γ/2)/2= -(qCanonicalQuartic g γ)/4:=by
  rw[shape_temperature_reciprocity,qFixBase];field_simp[Y.ne',qShapeFactor_positive.ne'];unfold qShapeFactor qCanonicalQuartic qBareFourth;ring
lemma qFixed_limits (g γ:ℝ):
    Tendsto (qFixedR g γ) (𝓝[≠]0) (𝓝 1) ∧ Tendsto (qFixedB g γ) (𝓝[≠]0) (𝓝 1) ∧ Tendsto (qFixedTau g γ) (𝓝[≠]0) (𝓝 2) ∧ Tendsto (qFixedP g γ) (𝓝[≠]0) (𝓝 (qFixBase g γ/2)):=by
  obtain ⟨_,D⟩:=qFixedP_strict g γ
  refine ⟨?_,?_,?_,?_⟩
  · simpa only[qFixedR_zero] using ((qFixedR_strict g γ).hasDerivAt.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ:Set ℝ))))
  · simpa only[qFixedB_zero] using ((qFixedB_jet g γ).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ:Set ℝ))))
  · simpa only[qFixedTau_zero] using ((fixed_thermal_tangent g γ).hasDerivAt.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ:Set ℝ))))
  · simpa only[qFixedP_zero] using (D.hasDerivAt.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ:Set ℝ))))
theorem thermal_on_shell_quartic (g:ℝ){γ:ℝ}(Y:0<γ):
    Tendsto (fun s:ℝ=>qThermFree g γ s/s^2) (𝓝[≠]0) (𝓝 (-(qCanonicalQuartic g γ)/4)):=by
  obtain ⟨R,B,T,P⟩:=qFixed_limits g γ;have N:=(qFixedN_limit g γ).mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ:Set ℝ)))
  have J:=((R.add (B.const_mul 2)).div_const 2).sub (T.div_const 4)
  have A:=((((qHorizon_gap_ratio g γ).pow 2).mul J).div_const γ).add ((R.pow 3).mul ((N.div_const γ).add (P.div_const 2)))
  have K:(-(qTemperatureCoeff γ)/4)^2*((1+2*1)/2-2/4)/γ+(1:ℝ)^3*(γ*(qFixBase g γ*qShapeOverlap+qBareFourth g γ/4)/γ+qFixBase g γ/2/2)= -(qCanonicalQuartic g γ)/4:=by convert qTherm_limit_identity g Y using 1 <;> ring_nf
  rw[←K];apply A.congr';filter_upwards[self_mem_nhdsWithin] with s U;have H:s≠0:=U
  change ((qFixedR g γ s-qFixedB g γ s)/s)^2*((qFixedR g γ s+2*qFixedB g γ s)/2-qFixedTau g γ s/4)/γ+(qFixedR g γ s)^3*(qFixedN g γ s/γ+qFixedP g γ s/2)=_
  unfold qThermFree;dsimp only;rw[qVacTherm_factor,show Real.log (qFixedR g γ s)=s*qFixedP g γ s from Real.log_exp _]
  unfold qFixedB;field_simp[Y.ne',H] <;> ring
lemma qThermCond_to_pos {g γ:ℝ}(G:0≤g)(Y:0<γ):Tendsto (qThermCondS G Y) (𝓝[>]0) (𝓝[>]0):=by
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · have H:=(qThermCond_jet G Y).hasDerivAt.continuousAt.tendsto;rw[qThermCond_zero] at H;exact H.mono_left nhdsWithin_le_nhds
  · filter_upwards[(qThermCond_sign G Y).filter_mono (nhdsGT_le_nhdsNE 0),self_mem_nhdsWithin] with d D P using D.1.mpr P
def qThermDrop (g γ:ℝ):ℝ:=qShapeFactor^2/(64*qCanonicalQuartic g γ)
theorem thermal_free_energy_law {g γ:ℝ}(G:0≤g)(Y:0<γ):
    Tendsto (fun d:ℝ=>qThermFree g γ ((qThermAmplitude G Y d)^2)/d^2) (𝓝[>]0) (𝓝 (-(qThermDrop g γ))):=by
  have T:=qThermCond_to_pos G Y;have E:=(thermal_on_shell_quartic g Y).comp (T.mono_right (nhdsGT_le_nhdsNE 0))
  have R:=((qThermCond_ratio G Y).mono_left (nhdsGT_le_nhdsNE 0)).pow 2
  have K:(-(qCanonicalQuartic g γ)/4)*((qThermalSteep g γ)⁻¹)^2= -(qThermDrop g γ):=by
    unfold qThermalSteep qThermDrop;field_simp[(qCanonicalQuartic_pos G Y).ne',qShapeFactor_positive.ne'] <;> ring
  rw[←K];apply (E.mul R).congr'
  filter_upwards[qThermAmplitude_square G Y,T.eventually self_mem_nhdsWithin,self_mem_nhdsWithin] with d S P U
  have N:(qThermCondS G Y d)≠0:=(show 0<qThermCondS G Y d from P).ne';have D:d≠0:=(show 0<d from U).ne'
  rw[S];change qThermFree g γ (qThermCondS G Y d)/(qThermCondS G Y d)^2*((qThermCondS G Y d)/d)^2=_;field_simp[N,D]
theorem thermal_hair_favored {g γ:ℝ}(G:0≤g)(Y:0<γ):∀ᶠ d:ℝ in 𝓝[>]0,qThermFree g γ ((qThermAmplitude G Y d)^2)<0:=by
  have P:0<qThermDrop g γ:=div_pos (sq_pos_of_pos qShapeFactor_positive) (mul_pos (by norm_num) (qCanonicalQuartic_pos G Y))
  filter_upwards[(thermal_free_energy_law G Y).eventually (Iio_mem_nhds (neg_neg_of_pos P)),self_mem_nhdsWithin] with d D U
  simpa using (div_lt_iff₀ (sq_pos_of_pos (show 0<d from U))).mp (show _/d^2<0 from D)
def qDeltaEntropy (g γ s:ℝ):ℝ:=Real.pi*((qFixedR g γ s)^2-(qFixedB g γ s)^2)/γ
theorem thermal_entropy_law {g γ:ℝ}(G:0≤g)(Y:0<γ):
    Tendsto (fun d:ℝ=>qDeltaEntropy g γ ((qThermAmplitude G Y d)^2)/d) (𝓝[>]0) (𝓝 (-8*Real.pi*qThermDrop g γ)):=by
  have T:=qThermCond_to_pos G Y;have W:=T.mono_right (nhdsGT_le_nhdsNE 0)
  obtain ⟨R,B,_,_⟩:=qFixed_limits g γ
  have E:=(((qHorizon_gap_ratio g γ).mul (R.add B)).const_mul Real.pi).div_const γ
  have S:=(qThermCond_ratio G Y).mono_left (nhdsGT_le_nhdsNE 0)
  have K:(Real.pi*((-(qTemperatureCoeff γ)/4)*(1+1))/γ)*(qThermalSteep g γ)⁻¹= -8*Real.pi*qThermDrop g γ:=by
    rw[shape_temperature_reciprocity];unfold qThermalSteep qThermDrop qShapeFactor;field_simp[Y.ne',(qCanonicalQuartic_pos G Y).ne'] <;> ring
  rw[←K];apply ((E.comp W).mul S).congr'
  filter_upwards[qThermAmplitude_square G Y,T.eventually self_mem_nhdsWithin,self_mem_nhdsWithin] with d Z P U
  let s:=qThermCondS G Y d;have N:s≠0:=(show 0<s from P).ne';have D:d≠0:=(show 0<d from U).ne'
  rw[Z];change (Real.pi*(((qFixedR g γ s-qFixedB g γ s)/s)*(qFixedR g γ s+qFixedB g γ s))/γ)*(s/d)=qDeltaEntropy g γ s/d
  unfold qDeltaEntropy;field_simp[N,Y.ne',D] <;> ring
#print axioms thermal_free_energy_law
#print axioms thermal_entropy_law
end
end AdS4CFT3.Scalar.Thermal
