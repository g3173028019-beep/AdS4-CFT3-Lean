import AdS4CFT3.ScalarRobinEdges

/-! The positive spectral density obtained from the logarithmic cut
really reconstructs the Euclidean two-point function. This is the
complete Stieltjes/Källén–Lehmann representation at all 0<s<1. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

private theorem edgeDensity_cont {s a:ℝ}(hs:0<s)(ht:s<1)(ha:0<a)(f:ℝ):Continuous (edgeDensity s f a) := by
  let Y:=fun t:ℝ=>cutImag s a (exp t);let X:=fun t:ℝ=>cutReal s f a (exp t)
  have hp(t:ℝ):0<Y t:=cutImag_pos hs ht ha (exp_pos t)
  have hR:Continuous (fun t:ℝ=>(exp t)^s):=(continuous_rpow_const hs.le).comp continuous_exp
  have hY:Continuous Y:=((continuous_const.mul hR).mul_const (sin (π*s)))
  have hX:Continuous X:=continuous_const.add ((continuous_const.mul hR).mul_const (cos (π*s)))
  have hD:Continuous (fun t:ℝ=>Y t/(π*((X t)^2+(Y t)^2))):=
    hY.div (continuous_const.mul ((hX.pow 2).add (hY.pow 2))) (fun t=> (mul_pos pi_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hp t)))).ne')
  exact hD.mul (continuous_exp.div (continuous_const.add continuous_exp) (fun t=>(show (0:ℝ)<1+exp t by positivity).ne'))

private theorem edgeDensity_positive {s a:ℝ}(hs:0<s)(ht:s<1)(ha:0<a)(f t:ℝ):0<edgeDensity s f a t :=
  mul_pos (density_pos hs ht ha (exp_pos t) f) (div_pos (exp_pos _) (by positivity))

private def vertical (s f a r:ℝ):ℂ:=∫y in -π..π,stripKernel s f a (stripEdge r y)

private theorem finite_dispersion {s f a:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(ha:0<a)(l r:ℝ):
    ((∫t in l..r,edgeDensity s f a t):ℝ)=(vertical s f a l-vertical s f a r)/(2*(π:ℂ)) := by
  have hC(y:ℝ)(hy:y∈Icc (-π) π):Continuous (fun t:ℝ=>stripKernel s f a (stripEdge t y)) := by
    apply continuous_iff_continuousAt.mpr;intro t
    have hedge : Continuous (fun t:ℝ=>stripEdge t y) := Complex.continuous_ofReal.add_const _
    have hLo : -π ≤ (stripEdge t y).im := (stripEdge_im t y).symm ▸ hy.1
    have hHi : (stripEdge t y).im ≤ π := (stripEdge_im t y).symm ▸ hy.2
    have hK := (stripKernel_diff hs ht hf ha hLo hHi).continuousAt
    exact hK.tendsto.comp (hedge.tendsto t)
  have hlo:=hC (-π) ⟨le_rfl,by linarith[pi_pos]⟩
  have hhi:=hC π ⟨by linarith[pi_pos],le_rfl⟩
  have hDiff:(∫t in l..r,stripKernel s f a (stripEdge t (-π)))-(∫t in l..r,stripKernel s f a (stripEdge t π))=
      (2*(π:ℂ)*Complex.I)*((∫t in l..r,edgeDensity s f a t):ℝ) := by
    rw[←intervalIntegral.integral_sub (hlo.intervalIntegrable l r) (hhi.intervalIntegrable l r)]
    calc
      _ = ∫t in l..r,(2*(π:ℂ)*Complex.I)*(edgeDensity s f a t:ℂ):=intervalIntegral.integral_congr (fun t _=>contour_jump hs ht hf ha t)
      _ = _ := by rw[intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]
  have H:=contour_rectangle hs ht hf ha l r
  rw[hDiff] at H
  let T:ℂ:=((∫t in l..r,edgeDensity s f a t):ℝ)
  change 2*(π:ℂ)*Complex.I*T+Complex.I*vertical s f a r-Complex.I*vertical s f a l=0 at H
  have H':Complex.I*(T*(2*(π:ℂ))+vertical s f a r-vertical s f a l)=0:=by linear_combination H
  have HH:=(mul_eq_zero.mp H').resolve_left Complex.I_ne_zero
  apply (eq_div_iff (mul_ne_zero (by norm_num) (show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero))).mpr
  change T*(2*(π:ℂ))=_;linear_combination HH

private theorem log_spectral_integral {s f a:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(ha:0<a):
    Integrable (edgeDensity s f a) ∧ (∫t:ℝ,edgeDensity s f a t)=1/(f+a) := by
  let W:=edgeDensity s f a;let S:=fun r:ℝ=>∫t in -r..r,W t
  obtain ⟨hRight,hLeft⟩:=contour_edges hs ht hf ha
  have hl:Tendsto (fun r:ℝ=>vertical s f a (-r)) atTop (𝓝 0):=hLeft.comp tendsto_neg_atTop_atBot
  have hr:Tendsto (vertical s f a) atTop (𝓝 (2*(π:ℂ)*(-((f:ℂ)+a)⁻¹))):=hRight
  have H:=(hl.sub hr).div_const (2*(π:ℂ))
  have he:(0-2*(π:ℂ)*(-((f:ℂ)+a)⁻¹))/(2*(π:ℂ))=((f:ℂ)+a)⁻¹ := by
    have hn:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
    field_simp[hn];ring
  rw[he] at H
  have hS:Tendsto (fun r:ℝ=>(S r:ℂ)) atTop (𝓝 (((f:ℂ)+a)⁻¹)):=H.congr (fun r=>(finite_dispersion hs ht hf ha (-r) r).symm)
  have hSr:Tendsto S atTop (𝓝 (1/(f+a))):=by
    have Hre:=(Complex.continuous_re.tendsto _).comp hS
    rw[←Complex.ofReal_add,←Complex.ofReal_inv,Complex.ofReal_re] at Hre
    simpa only[Function.comp_def,Complex.ofReal_re,one_div] using Hre
  have hSnorm:Tendsto (fun r:ℝ=>∫t in -r..r,‖W t‖) atTop (𝓝 (1/(f+a))):=hSr.congr (fun r=>intervalIntegral.integral_congr (fun t _=>(Real.norm_of_nonneg (edgeDensity_positive hs ht ha f t).le).symm))
  have hC:=edgeDensity_cont hs ht ha f
  have hi:Integrable W:=integrable_of_intervalIntegral_norm_tendsto (1/(f+a))
    (fun r:ℝ=>hC.integrableOn_Icc.mono_set Ioc_subset_Icc_self) tendsto_neg_atTop_atBot tendsto_id hSnorm
  exact ⟨hi,tendsto_nhds_unique (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id) hSr⟩

private theorem density_dilate {s x t:ℝ}(hx:0<x)(ht:0<t)(f c:ℝ):
    density s f c (x*t)=density s f (c*x^s) t := by
  unfold density cutImag cutReal;rw[Real.mul_rpow hx.le ht.le];ring

/-- The actual dispersive reconstruction at all positive squared momenta;
existence of the integral, branch-jump normalization, and its positivity
are separate theorems. No subtractions are required for this spectral measure. -/
theorem Stieltjes_representation {s f c x:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hx:0<x):
    IntegrableOn (fun t:ℝ=>density s f c t/(x+t)) (Ioi 0) ∧
    (∫t in Ioi (0:ℝ),density s f c t/(x+t))=1/(f+c*x^s) := by
  let a:=c*x^s;let g:=fun y:ℝ=>density s f c y/(x+y)
  have ha:0<a:=mul_pos hc (rpow_pos_of_pos hx _)
  have hspec:= (log_spectral_integral hs ht hf ha).2
  have he1(t:ℝ):exp t*(x*g (x*exp t))=edgeDensity s f a t := by
    unfold g edgeDensity edgeWeight;rw[density_dilate hx (exp_pos t)];change _=density s f a (exp t)*(exp t/(1+exp t))
    have q1:x+x*exp t≠0:=by positivity
    have q2:1+exp t≠0:=by positivity
    field_simp[q1,q2];ring
  have he:(∫t in Ioi (0:ℝ),g t)=1/(f+a) := by
    calc
      _ = x*(∫y in Ioi (0:ℝ),g (x*y)):=by simpa only[smul_eq_mul,mul_zero] using (integral_comp_mul_left_Ioi' g 0 hx).symm
      _ = ∫y in Ioi (0:ℝ),x*g (x*y):=(integral_const_mul _ _).symm
      _ = ∫t:ℝ,exp t*(x*g (x*exp t)):=by simpa only[smul_eq_mul] using (integral_comp_exp (fun y:ℝ=>x*g (x*y))).symm
      _ = _ := (integral_congr_ae (Eventually.of_forall he1)).trans hspec
  have hpos:0<1/(f+a):=one_div_pos.mpr (add_pos hf ha)
  exact ⟨Integrable.of_integral_ne_zero (he.trans_ne hpos.ne'),he⟩

/-- The normalization is exactly the one of the finite-coupling physical
AdS scalar boundary two-point response, not a proportionality up to scale. -/
theorem physical_Stieltjes {s f:ℝ}(hs:0<s)(ht:s<1)(hf:0<f){ξ:AdS4CFT3.CFT.E3}(hξ:ξ≠0):
    (∫t in Ioi (0:ℝ),density s f (scalarC s) t/(physicalFrequencySq ξ+t))=1/robinWeight s f ξ := by
  rw[(Stieltjes_representation hs ht hf (scalarC_pos hs ht) (frequency_pos hξ)).2]
  unfold robinWeight spectralWeight dtnWeight scalarC;rw[add_comm]

#print axioms Stieltjes_representation
#print axioms physical_Stieltjes
end
end AdS4CFT3.Scalar.RobinSpectral
