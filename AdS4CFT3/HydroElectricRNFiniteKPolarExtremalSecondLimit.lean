import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalSecondFinalBounds
/-!
# Exact second derivative at the double-zero extremal horizon

The second oscillatory residual is O(|w| x^5). Since p²≥x^4,
it forces the true differentiated equation's second derivative
to its finite indicial value. In particular no assumption of
radial Taylor analyticity at the extremal horizon is made.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

lemma ext_ZSource_tip {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (extZSource K c s Y) (𝓝[>](0:ℝ)) (𝓝 0):=by
  obtain ⟨C,C0,Cb⟩:=ext_ZSource_strong K0 rt S s0 A
  apply squeeze_zero_norm' (a:=fun x=>C*x^3)
  · exact Filter.mem_of_superset (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) (fun x X=>Cb x X)
  · have t:Tendsto (fun x:ℝ=>x) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_pow (by decide:3≠0),mul_zero] using (t.pow 3).const_mul C

lemma ext_ZResidual2_tip {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (extZResidual2 K c s Y) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have L:=ext_ZSource_tip K0 rt S s0 A
  have T:Tendsto (fun x=>extP x*extZSource K c s Y x) (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [mul_zero] using ext_P_tip.mul L
  have W:=ext_weight_mul_zero S T
  have R:=ext_ZResidual_tip K0 rt S s0 A
  unfold extZResidual2
  simpa only [mul_zero,sub_zero] using W.sub (R.const_mul (2*s))

lemma ext_ZSource_div_tip {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (fun x=>extZSource K c s Y x/extP x) (𝓝[>](0:ℝ)) (𝓝 0):=by
  obtain ⟨C,C0,Cb⟩:=ext_ZSource_strong K0 rt S s0 A
  apply squeeze_zero_norm' (a:=fun x=>C*x)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
    have p:=extP_norm_bounds X
    have p0:0<‖extP x‖:=(sq_pos_of_pos X.1).trans_le p.1
    rw [norm_div]
    apply (div_le_iff₀ p0).mpr
    exact (Cb x X).trans (by
      calc C*x^3=(C*x)*x^2:=by ring
           _≤_:=mul_le_mul_of_nonneg_left p.1 (mul_nonneg C0 X.1.le))
  · have t:Tendsto (fun x:ℝ=>x) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using t.const_mul C

lemma ext_ZResidual2_scaled_tip {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (fun x=>extZSource K c s Y x/extP x-
      2*s*(extZF K c s Y x-2*s*extZ K c s Y x)) (𝓝[>](0:ℝ)) (𝓝 0):=by
  obtain ⟨C,C0,Cb⟩:=ext_ZSource2_strong K0 rt S s0 A
  apply squeeze_zero_norm' (a:=fun x=>C*x)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
    have p0:extP x≠0:=ext_p_nonzero ⟨X.1,X.2.le⟩
    have W:=weighted_primitive_bound (s:=w 3 s) (F:=extZResidual2 K c s Y)
      (G:=extZSource2 K c s Y) (n:=4) X C0
      ((ext_weight_order S).mono Ioo_subset_Ioc_self)
      (fun y U=>ext_ZResidual2D K0 rt S s0 A U) Cb (ext_ZResidual2_tip K0 rt S s0 A)
    have eq:extZResidual2 K c s Y x=
      w 3 s x*(extP x)^2*(extZSource K c s Y x/extP x-
        2*s*(extZF K c s Y x-2*s*extZ K c s Y x)):=by
      unfold extZResidual2 extZResidual extZWeighted
      field_simp [p0] <;>ring
    rw [eq,norm_mul,norm_mul,norm_pow] at W
    have p:=pow_le_pow_left₀ (sq_nonneg x) (extP_norm_bounds X).1 2
    have w0:0<‖w 3 s x‖:=norm_pos_iff.mpr (w_nonzero 3 s x)
    have b:x^4*‖extZSource K c s Y x/extP x-2*s*(extZF K c s Y x-2*s*extZ K c s Y x)‖≤C*x^5:=by
      apply le_of_mul_le_mul_left ?_ w0
      calc
        _=(‖w 3 s x‖*(x^2)^2)*‖extZSource K c s Y x/extP x-2*s*(extZF K c s Y x-2*s*extZ K c s Y x)‖:=by ring
        _≤_:= (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p w0.le) (norm_nonneg _)).trans (W.trans_eq (by ring))
    apply le_of_mul_le_mul_left ?_ (pow_pos X.1 4)
    exact b.trans_eq (by ring)
  · have t:Tendsto (fun x:ℝ=>x) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using t.const_mul C

def extSecondValue (K c:ℝ) (s H:ℂ):ℂ:=
  (extVD K c 0*H+(loadP 3 K c 0-extPDD 0)*(loadP 3 K c 0*H/(2*s)))/(2*s)

/-- Actual finite second light derivative along every physical
extremal incoming field at a nonzero closed-causal frequency. -/
theorem ext_second_limit {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (extZ K c s Y) (𝓝[>](0:ℝ)) (𝓝 (extSecondValue K c s H)):=by
  have R:=ext_ZResidual2_scaled_tip K0 rt S s0 A
  have L:=ext_ZSource_div_tip K0 rt S s0 A
  have W:=((L.sub R).div_const (2*s))
  have F:Tendsto (fun x=>extZF K c s Y x-2*s*extZ K c s Y x) (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [sub_zero,zero_div] using W.congr' (Eventually.of_forall (fun x=>by field_simp [s0] <;>ring))
  have G:=ext_ZF_tip K0 rt S s0 A
  have T:=((G.sub F).div_const (2*s))
  unfold extSecondValue
  simpa only [sub_zero] using T.congr' (Eventually.of_forall (fun x=>by field_simp [s0] <;>ring))

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
