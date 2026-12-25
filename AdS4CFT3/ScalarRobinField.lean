import AdS4CFT3.ScalarDoubleTrace

/-! A Robin source specified in position space through any integrable real
Fourier packet is realized by the same physical position-space KG kernel.
A positive coupling removes the extra infrared L¹ condition of pure
Neumann reconstruction. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

private theorem packet_congr {g h:E3→ℝ}(hs:g=ᵐ[volume] h)(θ:E3→ℝ):fourierPacket g θ=fourierPacket h θ := by
  funext x;unfold fourierPacket;apply integral_congr_ae;filter_upwards [hs] with ξ hξ;rw[hξ]

theorem robinMap_integrable {s f:ℝ}(hs:0<s)(ht:s<1)(hf:0<f){P:E3→ℝ}(hP:Measurable P)(hi:Integrable P):
    Integrable (robinMap s f P) := by
  apply (hi.norm.div_const f).mono' (robinMap_meas _ _ hP).aestronglyMeasurable
  filter_upwards with ξ;change |P ξ/robinWeight s f ξ|≤|P ξ|/f
  rw[abs_div,abs_of_pos (robinWeight_pos hs ht hf ξ)];apply div_le_div_of_nonneg_left (abs_nonneg _) hf
  unfold robinWeight;linarith [spectralWeight_nonneg hs ht ξ]

/-- For just P∈L¹, the actual bulk kernel simultaneously attains the
correct trace and mixed outward canonical source P, at every x. -/
theorem robin_position_boundary {s f:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(x:E3){P θ:E3→ℝ}
    (hP:Measurable P)(hi:Integrable P)(hθ:Measurable θ):
    let d:=3/2+s
    let J:=robinMap s f P
    let Φ:=sourcedField d (fourierPacket J θ) x
    Tendsto (fun z:ℝ=>z^(d-3)*Φ z) (𝓝[>]0) (𝓝 (fourierPacket J θ x)) ∧
    Tendsto (fun z:ℝ=> -subtractedRadialResponse d Φ z+f*(z^(d-3)*Φ z))
      (𝓝[>]0) (𝓝 (fourierPacket P θ x)) := by
  let J:=robinMap s f P;let Q:=forwardBoundaryMap s J
  have hJm:=robinMap_meas s f hP;have hJi:=robinMap_integrable hs ht hf hP hi
  have hQm:Measurable Q:=forwardBoundaryMap_meas s hJm
  have hQi:Integrable Q:=by
    apply (hi.sub (hJi.const_mul f)).congr
    filter_upwards with ξ
    change P ξ-f*J ξ=Q ξ
    have h:Q ξ+f*J ξ=P ξ:=robin_source_equation hs ht hf P ξ;linarith
  have hInv:inverseBoundaryMap s Q=ᵐ[volume] J:=inverse_map_ae hs ht J
  have H:=alternate_trace_and_flux hs ht x hQm hQi (hJi.congr hInv.symm) hθ
  rw[packet_congr hInv θ] at H
  have he:fourierPacket Q θ x+f*fourierPacket J θ x=fourierPacket P θ x := by
    have hA:Integrable (fun ξ:E3=>Q ξ*phasedCos θ x ξ):=amplitude_integrable hQi hθ x
    have hB:Integrable (fun ξ:E3=>f*(J ξ*phasedCos θ x ξ)):=(amplitude_integrable hJi hθ x).const_mul f
    unfold fourierPacket
    rw[←integral_const_mul,←integral_add hA hB];apply integral_congr_ae
    filter_upwards with ξ
    have h:Q ξ+f*J ξ=P ξ:=robin_source_equation hs ht hf P ξ
    linear_combination (phasedCos θ x ξ)*h
  exact ⟨H.1,he ▸ H.2.add (H.1.const_mul f)⟩

#print axioms robin_position_boundary
end
end AdS4CFT3.Scalar
