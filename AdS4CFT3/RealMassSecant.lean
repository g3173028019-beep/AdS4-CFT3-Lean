import AdS4CFT3.TiltedResponse
/-! # Gradients of limits from support in a nonlinear source coordinate
The finite functions need not be convex in the original physical mass. -/
noncomputable section
namespace AdS4CFT3.MassGas.Condensate
open Real Filter Set
open scoped Topology

theorem support_gradient_limit {S:Set ℝ} (hS:IsOpen S) {x b c:ℝ} (hx:x∈S) (hc:0<c)
    {Q F:ℝ→ℝ} {f:ℕ→ℝ→ℝ} {D:ℕ→ℝ} (hq:HasDerivAt Q c x) (hQ:StrictMonoOn Q S)
    (hF:HasDerivAt F b x) (ht:∀y∈S,Tendsto (fun n=>f n y) atTop (𝓝 (F y)))
    (hs:∀n y,y∈S→f n y-f n x≤D n*(Q y-Q x)) :
    Tendsto D atTop (𝓝 (b/c)) := by
  let R(G:ℝ→ℝ) (y:ℝ):=(G y-G x)/(Q y-Q x)
  have hr(y:ℝ) (hy:y≠x) : slope F x y/slope Q x y=R F y := by
    unfold R;rw [slope_def_field,slope_def_field];field_simp [sub_ne_zero.mpr hy]
  obtain ⟨hfl,hfr⟩:=hasDerivAt_iff_tendsto_slope_left_right.mp hF
  obtain ⟨hql,hqr⟩:=hasDerivAt_iff_tendsto_slope_left_right.mp hq
  have hl := hfl.div hql hc.ne'
  have hr':= hfr.div hqr hc.ne'
  have hNearL : ∀ᶠ y in 𝓝[<] x,y<x := self_mem_nhdsWithin
  have hNearR : ∀ᶠ y in 𝓝[>] x,x<y := self_mem_nhdsWithin
  have hleft:Tendsto (R F) (𝓝[<] x) (𝓝 (b/c)) := hl.congr' (hNearL.mono fun y hy=>hr y (ne_of_lt hy))
  have hright:Tendsto (R F) (𝓝[>] x) (𝓝 (b/c)) := hr'.congr' (hNearR.mono fun y hy=>hr y (ne_of_gt hy))
  have hN(y:ℝ) (hy:y∈S) : Tendsto (fun n=>R (f n) y) atTop (𝓝 (R F y)) := ((ht y hy).sub (ht x hx)).div_const _
  apply tendsto_order.mpr;constructor
  · intro v hv
    have h1:∀ᶠ y in 𝓝[>] x,x<y := self_mem_nhdsWithin
    have h2:∀ᶠ y in 𝓝[>] x,y∈S := nhdsWithin_le_nhds (hS.mem_nhds hx)
    obtain ⟨y,hxy,hy,hyv⟩:=(h1.and (h2.and (hright.eventually (Ioi_mem_nhds hv)))).exists
    filter_upwards [(hN y hy).eventually (Ioi_mem_nhds hyv)] with n hn
    exact lt_of_lt_of_le hn ((div_le_iff₀ (sub_pos.mpr (hQ hx hy hxy))).mpr (hs n y hy))
  · intro v hv
    have h1:∀ᶠ y in 𝓝[<] x,y<x := self_mem_nhdsWithin
    have h2:∀ᶠ y in 𝓝[<] x,y∈S := nhdsWithin_le_nhds (hS.mem_nhds hx)
    obtain ⟨y,hyx,hy,hyv⟩:=(h1.and (h2.and (hleft.eventually (Iio_mem_nhds hv)))).exists
    filter_upwards [(hN y hy).eventually (Iio_mem_nhds hyv)] with n hn
    exact lt_of_le_of_lt ((le_div_iff_of_neg (sub_neg.mpr (hQ hy hx hyx))).mpr (hs n y hy)) hn
end AdS4CFT3.MassGas.Condensate
