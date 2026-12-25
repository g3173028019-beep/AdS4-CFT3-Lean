import AdS4CFT3.ThermalPacketPhysical

/-! The sharp logarithmic growth rate of a single finite-norm packet is
the unstable spectral edge γ(0), although no L² mode occupies k=0. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

lemma window_shrink {s κ a b d:ℝ}(W:Win s κ a b)(D:0<d)(E:d≤b):Win s κ a d:=⟨W.1,D,fun k K=>W.2.2 k ⟨K.1,K.2.trans_le E⟩⟩
lemma packet_subband_le {s κ a b d t:ℝ}(S:0<s)(U:s<1)(W:Win s κ a b)(D:d≤b)(T:0≤t):packSq s κ d t≤packSq s κ b t:=by
  apply setIntegral_mono_set (packWeight_int S U W T) (ae_restrict_mem measurableSet_Ioo |>.mono fun _ K=>(packWeight_pos S U W t K).le)
  exact Eventually.of_forall fun x H=>⟨H.1,H.2.trans_le D⟩
lemma exp_slope_limit (a c:ℝ)(C:0<c):Tendsto (fun t:ℝ=>Real.log (Real.exp (a*t)*c)/t) atTop (𝓝 a):=by
  have V:=tendsto_const_nhds.add (tendsto_id.const_div_atTop (Real.log c)) (a:=a)
  simp only[add_zero] at V;apply V.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t T;rw[Real.log_mul (Real.exp_pos _).ne' C.ne',Real.log_exp,add_div,mul_div_cancel_right₀ _ T.ne',id_eq]

/-- The exact rate is proved for a fixed beam, rather than selecting a
new beam for every time or assigning mass to the spectral endpoint. -/
theorem packet_sharp_exponent {s κ a b:ℝ}(S:0<s)(U:s<1)(K:κ<criticalRobin s)(W:Win s κ a b):
    Tendsto (fun t:ℝ=>Real.log (packSq s κ b t)/t) atTop (𝓝 (2*bandRate s κ 0)):=by
  let g:=bandRate s κ 0;have G:0<g:=edge_positive S U K
  have P:0<packSq s κ b 0:=packSq_pos S U W (le_refl 0)
  apply tendsto_order.mpr;constructor
  · intro m M;let c:=(max m 0+2*g)/4
    have C:0<c:=by unfold c;positivity
    have V:max m 0<2*g:=max_lt (by change m<2*bandRate s κ 0;exact M) (by positivity)
    have H:c<bandRate s κ 0:=by change c<g;unfold c;linarith
    have R:m<2*c:=by unfold c;linarith [le_max_left m 0]
    obtain ⟨d,D⟩:=packet_window S U K C H
    let q:=min d b;have Q:Win s κ c q:=window_shrink D (lt_min D.2.1 W.2.1) (min_le_left _ _)
    have J:= (exp_slope_limit (2*c) (packSq s κ q 0) (packSq_pos S U Q (le_refl 0))).eventually_const_lt R
    filter_upwards [J,eventually_gt_atTop (0:ℝ)] with t A T
    have L:Real.exp (2*c*t)*packSq s κ q 0≤packSq s κ b t:=((packSq_growth S U Q T.le).1).trans (packet_subband_le S U W (min_le_right _ _) T.le)
    exact A.trans_le (div_le_div_of_nonneg_right (Real.log_le_log (mul_pos (Real.exp_pos _) (packSq_pos S U Q (le_refl 0))) L) T.le)
  · intro m M;have J:=(exp_slope_limit (2*g) (packSq s κ b 0) P).eventually_lt_const M
    filter_upwards [J,eventually_gt_atTop (0:ℝ)] with t A T
    exact (div_le_div_of_nonneg_right (Real.log_le_log (packSq_pos S U W T.le) (packSq_growth S U W T.le).2) T.le).trans_lt A
theorem physical_sharp_exponent {s κ a b:ℝ}(P:H2RadialPlancherel)(S:0<s)(U:s<1)(K:κ<criticalRobin s)(W:Win s κ a b):
    Tendsto (fun t:ℝ=>Real.log (positionNormSq s κ b t)/t) atTop (𝓝 (2*bandRate s κ 0)):=by
  apply (packet_sharp_exponent S U K W).congr';filter_upwards [eventually_ge_atTop (0:ℝ)] with t T
  rw[(physical_parseval P S U W T).2]

#print axioms physical_sharp_exponent
end
end AdS4CFT3.Scalar.Thermal
