import AdS4CFT3.TwistedResidualCorrection
/-! # Vanishing unscaled residual on an interior row after the π shift -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Complex Filter Set
open scoped Topology
theorem interior_bin {t:ℝ}(ht:t∈Ioo 0 1):∀ᶠ N in atTop,0 < bin N t ∧ bin N t<N:=by
  have hi:t∈Ico 0 1:=⟨ht.1.le,ht.2⟩
  filter_upwards [(origin_limit hi).eventually (Ioi_mem_nhds ht.1),eventually_gt_atTop (0:ℕ)] with N hp hN
  refine ⟨Nat.pos_of_ne_zero (fun e=>by simpa [origin,e] using hp),(bin_bounds hN hi).1⟩
private theorem cartan_cancel (side:Bool)(q:ℝ):
    cartanPhase side q+gaugeSign side*(0-0-2*(Real.pi/2)*(-symSpacing*symX q/2)/symSpacing^2)=0:=by
  cases side <;>simp [cartanPhase,gaugeSign,symU,symV,symX,symSpacing] <;>
    field_simp [Real.pi_ne_zero,show Real.sqrt 2≠0 from (Real.sqrt_pos.2 (by norm_num)).ne'] <;>ring
theorem shifted_residual {t:ℝ}(ht:t∈Ioo 0 1)(side:Bool):
    Tendsto (fun N=>shiftedLogged side N (bin N t)) atTop (𝓝 0):=by
  let q:=fun N=>origin N (bin N t)
  let D:=symSpacing;let K:=Real.pi/2
  have hD:0<D:=by dsimp [D,symSpacing];positivity
  have hq:=origin_limit (show t∈Ico 0 1 from ⟨ht.1.le,ht.2⟩)
  have hs:=(tendsto_nhdsWithin_iff.1 scaleN_limit).1
  have hx:Tendsto (fun N=>symX (q N)) atTop (𝓝 (symX t)):=(show Continuous symX by unfold symX;fun_prop).continuousAt.tendsto.comp hq
  have hcp:Continuous (cartanPhase side):=by cases side <;>unfold cartanPhase symU symV <;>simp <;>fun_prop
  have hv:Tendsto (fun N=>cartanPhase side (q N)) atTop (𝓝 (cartanPhase side t)):=hcp.continuousAt.tendsto.comp hq
  have hd:Tendsto (fun N=>denom D (K*scaleN N)) atTop (𝓝 (D^2)):=by
    simpa only [denom,mul_zero,zero_pow (by decide:2≠0),add_zero] using (tendsto_const_nhds (x:=D^2)).add ((hs.const_mul K).pow 2)
  have hz:Tendsto (fun N=>(residue (center N (bin N t))).re) atTop (𝓝 (-D*symX t/2)):=by
    exact ((hx.const_mul (-D)).div_const 2).congr' ((interior_bin ht).mono fun N HI=>(residue_profile HI.2).symm)
  have hre':=hv.add ((((arm_corrected ht false true).sub (arm_corrected ht false false)).sub
    ((hz.const_mul (2*K)).div hd (pow_ne_zero _ hD.ne'))).const_mul (gaugeSign side))
  rw [cartan_cancel side t] at hre'
  have hre:Tendsto (fun N=>(shiftedLogged side N (bin N t)).re) atTop (𝓝 0):=
    hre'.congr' ((interior_bin ht).mono fun N HI=>(residual_formula side HI.2 HI.1).1.symm)
  have him':=((arm_corrected ht true true).add (arm_corrected ht true false)).add
    (((hx.mul_const (K^2)).mul hs).div hd (pow_ne_zero _ hD.ne'))
  simp only [zero_add,mul_zero,zero_div] at him'
  have him:Tendsto (fun N=>(shiftedLogged side N (bin N t)).im) atTop (𝓝 0):=
    him'.congr' ((interior_bin ht).mono fun N HI=>(residual_formula side HI.2 HI.1).2.symm)
  have z:=((Complex.continuous_ofReal.tendsto 0).comp hre).add (((Complex.continuous_ofReal.tendsto 0).comp him).mul_const Complex.I)
  simp only [Complex.ofReal_zero,zero_mul,add_zero,Function.comp_def] at z
  exact z.congr (fun N=>Complex.re_add_im (shiftedLogged side N (bin N t)))
theorem unshifted_residual {t:ℝ}(ht:t∈Ioo 0 1)(side:Bool):
    Tendsto (fun N=>loggedBAE side N (bin N t)) atTop (𝓝 (-(Real.pi:ℂ))):=by
  simpa only [shiftedLogged,add_sub_cancel_right,zero_sub] using (shifted_residual ht side).sub_const (Real.pi:ℂ)
#print axioms shifted_residual
#print axioms unshifted_residual
end AdS4CFT3.Twisted.RadialBethe
