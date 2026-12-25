import AdS4CFT3.ScalarRobinContour

/-! Control of the remote vertical sides of the dispersion contour.
Limits are uniform in the spectral angle; no unproved subtraction at
infinity is inserted. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

private theorem small_exp {ι:Type*}{L:Filter ι}{Z:ι→ℂ}{a:ℝ}(h:Tendsto (fun i=>a*(Z i).re) L atBot):
    Tendsto (fun i=>weightedExp a (Z i)) L (𝓝 0) := by
  rw[tendsto_zero_iff_norm_tendsto_zero]
  simpa only [weightedExp,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Function.comp_def] using tendsto_exp_atBot.comp h

private theorem exp_ne_one_re {z:ℂ}(hz:z.re≠0):Complex.exp z≠1 := by
  intro he;have h:=congrArg (fun w:ℂ=>‖w‖) he
  rw[Complex.norm_exp,norm_one] at h;exact hz (exp_injective (h.trans Real.exp_zero.symm))

private theorem negExp_inv (s:ℝ)(z:ℂ):weightedExp (-s) z=(weightedExp s z)⁻¹ :=by
  unfold weightedExp;rw[Complex.ofReal_neg,neg_mul,Complex.exp_neg]

private theorem right_rational {s f a:ℝ}(hf:0<f)(ha:0<a){z:ℂ}(hz:Complex.exp z≠1)(hD:(f:ℂ)+(a:ℂ)*weightedExp s z≠0):
    stripKernel s f a z=
      (weightedExp (-s) z/((f:ℂ)*weightedExp (-s) z+a)-((f:ℂ)+a)⁻¹)/(1-weightedExp (-1) z) := by
  rw[stripKernel_formula hf ha hz hD,negExp_inv,negExp_inv]
  have how:weightedExp 1 z=Complex.exp z:=by simp[weightedExp]
  rw[how];let W:=weightedExp s z;let E:=Complex.exp z
  have hw:W≠0:=Complex.exp_ne_zero _;have he:E≠0:=Complex.exp_ne_zero _
  have hd':(f:ℂ)*W⁻¹+a≠0 := by
    intro H;apply hD
    change (f:ℂ)+(a:ℂ)*W=0
    calc _=((f:ℂ)*W⁻¹+a)*W:=by field_simp[hw]
         _=0:=by rw[H,zero_mul]
  have h0:1-E⁻¹≠0:=by
    intro H;have h: E⁻¹=1:=(sub_eq_zero.mp H).symm;exact hz (inv_eq_one.mp h)
  have hfz:stripResolvent s f a z=W⁻¹/((f:ℂ)*W⁻¹+a):=by
    change ((f:ℂ)+(a:ℂ)*W)⁻¹=_
    field_simp[hD,hd',hw]
  have hRatio(g:ℂ):g*E/(E-1)=g/(1-E⁻¹):=by field_simp[he,sub_ne_zero.mpr hz,h0]
  rw[hfz];exact hRatio _

private theorem right_limit {ι:Type*}{L:Filter ι}{Z:ι→ℂ}{s f a:ℝ}
    (hs:0<s)(ht:s<1)(hf:0<f)(ha:0<a)(hre:Tendsto (fun i=>(Z i).re) L atTop)
    (him:∀ᶠi in L,(Z i).im∈Icc (-π) π):
    Tendsto (fun i=>stripKernel s f a (Z i)) L (𝓝 (-((f:ℂ)+a)⁻¹)) := by
  have hS:=small_exp (hre.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))
  have h1:=small_exp (hre.const_mul_atTop_of_neg (show (-1:ℝ)<0 by norm_num))
  have hA:(a:ℂ)≠0:=by exact_mod_cast ha.ne'
  have hd:Tendsto (fun i=>(f:ℂ)*weightedExp (-s) (Z i)+a) L (𝓝 (a:ℂ)):=by simpa only[mul_zero,zero_add] using (hS.const_mul (f:ℂ)).add_const (a:ℂ)
  have he:Tendsto (fun i=>1-weightedExp (-1) (Z i)) L (𝓝 1):=by simpa only[sub_zero] using h1.const_sub (1:ℂ)
  have H:=(((hS.div hd hA).sub_const (((f:ℂ)+a)⁻¹)).div he one_ne_zero)
  simp only[zero_div,zero_sub,div_one] at H
  apply H.congr';filter_upwards [him,hre.eventually (eventually_gt_atTop (0:ℝ))] with i hb hz
  exact (right_rational hf ha (exp_ne_one_re hz.ne') (exp_den_ne hs ht hf ha hb.1 hb.2)).symm

private theorem left_limit {ι:Type*}{L:Filter ι}{Z:ι→ℂ}{s f a:ℝ}
    (hs:0<s)(ht:s<1)(hf:0<f)(ha:0<a)(hre:Tendsto (fun i=>(Z i).re) L atBot)
    (him:∀ᶠi in L,(Z i).im∈Icc (-π) π):Tendsto (fun i=>stripKernel s f a (Z i)) L (𝓝 0) := by
  have hS:=small_exp (hre.const_mul_atBot hs)
  have hE:Tendsto (fun i=>Complex.exp (Z i)) L (𝓝 0):=by
    have H:=small_exp (hre.const_mul_atBot zero_lt_one);simpa only[weightedExp,Complex.ofReal_one,one_mul] using H
  have hF:(f:ℂ)≠0:=by exact_mod_cast hf.ne'
  have hd:Tendsto (fun i=>(f:ℂ)+(a:ℂ)*weightedExp s (Z i)) L (𝓝 (f:ℂ)):=by simpa only[mul_zero,add_zero] using (hS.const_mul (a:ℂ)).const_add (f:ℂ)
  have hh:Tendsto (fun i=>stripResolvent s f a (Z i)) L (𝓝 (f:ℂ)⁻¹):=hd.inv₀ hF
  have hden:Tendsto (fun i=>Complex.exp (Z i)-1) L (𝓝 (-1)):=by simpa only[zero_sub] using hE.sub_const (1:ℂ)
  have H:=((hh.sub_const (((f:ℂ)+a)⁻¹)).mul hE).div hden (by norm_num)
  simp only[mul_zero,zero_div] at H
  apply H.congr';filter_upwards [him,hre.eventually (eventually_lt_atBot (0:ℝ))] with i hb hz
  exact (stripKernel_formula hf ha (exp_ne_one_re hz.ne) (exp_den_ne hs ht hf ha hb.1 hb.2)).symm

private theorem vertical_limit {L:Filter ℝ}[IsCountablyGenerated L]{F:ℝ→ℝ→ℂ}{c:ℂ}
    (hm:∀r,ContinuousOn (F r) (Icc (-π) π))
    (h:Tendsto (fun p:ℝ×ℝ=>F p.1 p.2) (L ×ˢ 𝓟 (Icc (-π) π)) (𝓝 c)):
    Tendsto (fun r=>∫y in -π..π,F r y) L (𝓝 ((2*(π:ℂ))*c)) := by
  let S:=Ioc (-π) π;let μ:=volume.restrict S
  have hC:Integrable (fun _y:ℝ=>‖c‖+1) μ:=integrableOn_const (by exact measure_Ioc_lt_top.ne)
  have H:=tendsto_integral_filter_of_dominated_convergence (μ:=μ) (l:=L) (F:=F) (f:=fun _=>c) (fun _=>‖c‖+1)
    (Eventually.of_forall fun r=>(hm r).mono Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc) (by
      have hb:=eventually_prod_principal_iff.mp (h.norm.eventually (gt_mem_nhds (show ‖c‖<‖c‖+1 by linarith)))
      filter_upwards [hb] with r hr
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:= -π) (b:=π))] with y hy using (hr y (Ioc_subset_Icc_self hy)).le) hC (by
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:= -π) (b:=π))] with y hy
        have hc:Tendsto (fun _:ℝ=>y) L (𝓟 (Icc (-π) π)):=tendsto_principal.mpr (Eventually.of_forall (fun _=>Ioc_subset_Icc_self hy))
        exact h.comp (tendsto_id.prodMk hc))
  have hle:-π≤π:=by linarith[pi_pos]
  have he:(∫y in S,c)=2*(π:ℂ)*c:=by
    change (∫y in Ioc (-π) π,c)=_;rw[←intervalIntegral.integral_of_le hle,intervalIntegral.integral_const,Complex.real_smul]
    push_cast;ring
  change Tendsto (fun r=>∫y in S,F r y) L (𝓝 (∫y in S,c)) at H
  rw[he] at H
  simpa only[S,intervalIntegral.integral_of_le hle] using H

theorem contour_edges {s f a:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(ha:0<a):
    Tendsto (fun r:ℝ=>∫y in -π..π,stripKernel s f a (stripEdge r y)) atTop (𝓝 (2*(π:ℂ)*(-((f:ℂ)+a)⁻¹))) ∧
    Tendsto (fun r:ℝ=>∫y in -π..π,stripKernel s f a (stripEdge r y)) atBot (𝓝 0) := by
  let S:=Icc (-π) π;let F:=fun r y=>stripKernel s f a (stripEdge r y)
  have hm(r:ℝ):ContinuousOn (F r) S := by
    intro y hy
    have H:ContinuousAt (stripKernel s f a) (stripEdge r y):=(stripKernel_diff hs ht hf ha (by simpa using hy.1) (by simpa using hy.2)).continuousAt
    have hcomp:ContinuousAt (stripEdge r) y:=by unfold stripEdge;fun_prop
    exact (H.comp hcomp).continuousWithinAt
  have hI(L:Filter ℝ):∀ᶠp:ℝ×ℝ in L ×ˢ 𝓟 S,(stripEdge p.1 p.2).im∈Icc (-π) π:=
    eventually_prod_principal_iff.mpr (Eventually.of_forall (fun r y hy=>by rw[stripEdge_im];exact hy))
  have hR(L:Filter ℝ):Tendsto (fun p:ℝ×ℝ=>(stripEdge p.1 p.2).re) (L ×ˢ 𝓟 S) L:=by simpa only [stripEdge_re] using (tendsto_fst : Tendsto Prod.fst (L ×ˢ 𝓟 S) L)
  constructor
  · exact vertical_limit hm (right_limit hs ht hf ha (hR atTop) (hI atTop))
  · simpa only[mul_zero] using vertical_limit hm (left_limit hs ht hf ha (hR atBot) (hI atBot))

#print axioms contour_edges
end
end AdS4CFT3.Scalar.RobinSpectral
