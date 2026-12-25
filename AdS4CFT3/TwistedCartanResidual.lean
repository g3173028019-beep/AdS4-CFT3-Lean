import AdS4CFT3.TwistedForceContinuum
/-! # Actual complex finite Bethe force on the symmetric trial sequence
Benini--Hristov--Zaffaroni (2.32), k=1, y_a=i. The two gauge groups'
logarithmic equations use the full principal complex logarithm at every
pair and the ordered Bethe integers. For every limiting interior quantile,
the residual is o(√N). No claim of o(1), root existence nearby, or dominance
of this trial sequence in the Bethe sum is made. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Filter Set Finset Complex
open scoped Topology
def matterLog (s T:ℝ):ℂ:=2*(-Complex.log (node s T)+Complex.log (node (s+Real.pi) T))
private theorem matter_re (s T:ℝ):(matterLog s T).re=Rforce s T:=by
  unfold matterLog Rforce twoSpecies realLog
  simp only [Complex.mul_re,Complex.add_re,Complex.neg_re,Complex.log_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero];ring
private theorem matter_im (s T:ℝ):(matterLog s T).im=Iforce s T:=by
  unfold matterLog Iforce twoSpecies logSlope
  simp only [Complex.mul_im,Complex.add_im,Complex.neg_im,Complex.log_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,add_zero];ring
def cartanPhase (side:Bool):ℝ→ℝ:=if side then symU else symV
def branchCount (side:Bool)(N i:ℕ):ℕ:=if side then i else neighbours N i
def loggedBAE (side:Bool)(N i:ℕ):ℂ:=
  holonomy N symX (cartanPhase side) (origin N i)+
  I*∑j∈range N,matterLog (pairAngle N i j) (if side then signedRadius N i j else -signedRadius N i j)+
  (↑(2*Real.pi*(branchCount side N i:ℝ)):ℂ)
def scaledBAE (side:Bool)(N i:ℕ):ℂ:=(scaleN N:ℂ)*loggedBAE side N i
theorem components (side:Bool){N:ℕ}(hN:0<N)(i:ℕ):
    (scaledBAE side N i).re=scaleN N*cartanPhase side (origin N i)-logRow Iforce side N i+
      scaleN N*2*Real.pi*(branchCount side N i:ℝ) ∧
    (scaledBAE side N i).im=symX (origin N i)+logRow Rforce side N i:=by
  have hs:0<Real.sqrt N:=by positivity
  have hh:scaleN N*Real.sqrt N=1:=by unfold scaleN;exact inv_mul_cancel₀ hs.ne'
  unfold scaledBAE loggedBAE logRow
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_im,Complex.I_re,zero_mul,one_mul,add_zero,sub_zero,zero_sub,Complex.im_sum,Complex.re_sum,matter_im,matter_re,
    holonomy]
  constructor
  · ring
  · linear_combination symX (origin N i)*hh
theorem finite_components (side:Bool){N i:ℕ}(hi:i<N)(hi0:0 < i):
    (scaledBAE side N i).re=scaleN N*(cartanPhase side (origin N i)-Real.pi)+
      (if side then (arm Iforce true N i-arm Iforce false N i) else (arm Iforce false N i-arm Iforce true N i)) ∧
    (scaledBAE side N i).im=symX (origin N i)+arm Rforce true N i+arm Rforce false N i+
      scaleN N*Rforce (center N i) 0:=by
  obtain ⟨hR,hI⟩:=components side (Nat.zero_lt_of_lt hi) i
  have hs: center N i∈Set.Ioo 0 Real.pi:=by
    have e:=angle_open hi hi hi0
    rw [show pairAngle N i i=center N i by unfold pairAngle center;ring] at e;exact e
  cases side with
  | true=>
    rw [hR,hI,fold_left Iforce (fun _ h t=>oddI h t) hi hi0,fold_left Rforce (fun _ h t=>evenR h t) hi hi0,diagI hs]
    simp only [branchCount,↓reduceIte];constructor <;>ring
  | false=>
    rw [hR,hI,fold_right Iforce (fun _ h t=>oddI h t) hi hi0,fold_right Rforce (fun _ h t=>evenR h t) hi hi0,diagI hs]
    simp only [branchCount,Bool.false_eq_true,↓reduceIte];constructor <;>ring
theorem complex_residual {t:ℝ}(ht:t∈Set.Ioo 0 1)(side:Bool):
    Tendsto (fun N=>scaledBAE side N (bin N t)) atTop (𝓝 0):=by
  have hq:=origin_limit (show t∈Set.Ico 0 1 from ⟨ht.1.le,ht.2⟩)
  have hscale:=(tendsto_nhdsWithin_iff.1 scaleN_limit).1
  have hbin:∀ᶠ N in atTop,0 < bin N t ∧ bin N t<N:=by
    filter_upwards [hq.eventually (Ioi_mem_nhds ht.1),eventually_gt_atTop (0:ℕ)] with N hN hp
    refine ⟨Nat.pos_of_ne_zero ?_,(bin_bounds hp ⟨ht.1.le,ht.2⟩).1⟩
    intro h;simpa [origin,h] using hN
  have hcp:Continuous (cartanPhase side):=by cases side <;>unfold cartanPhase symU symV <;>simp <;>fun_prop
  have phase0:Tendsto (fun N=>scaleN N*(cartanPhase side (origin N (bin N t))-Real.pi)) atTop (𝓝 0):=by
    simpa only [zero_mul,Function.comp_def] using hscale.mul ((hcp.continuousAt.tendsto.comp hq).sub_const Real.pi)
  have lr:=im_arm ht true;have rr:=im_arm ht false
  have dd:Tendsto (fun N=>if side then arm Iforce true N (bin N t)-arm Iforce false N (bin N t)
        else arm Iforce false N (bin N t)-arm Iforce true N (bin N t)) atTop (𝓝 0):=by
    cases side
    · simpa using rr.sub lr
    · simpa using lr.sub rr
  have hre:Tendsto (fun N=>(scaledBAE side N (bin N t)).re) atTop (𝓝 0):=by
    have e:=phase0.add dd;rw [add_zero] at e
    exact e.congr' (hbin.mono fun N ⟨hi0,hi⟩=>(finite_components side hi hi0).1.symm)
  have hcenter:=(center_limit (show t∈Set.Ico 0 1 from ⟨ht.1.le,ht.2⟩))
  have hs:Real.pi*t∈Set.Ioo 0 Real.pi:=⟨mul_pos Real.pi_pos ht.1,by simpa using mul_lt_mul_of_pos_left ht.2 Real.pi_pos⟩
  have hdiag:Tendsto (fun N=>scaleN N*Rforce (center N (bin N t)) 0) atTop (𝓝 0):=by
    simpa only [zero_mul,Function.comp_def] using hscale.mul ((cont_diagR hs).tendsto.comp hcenter)
  have hx:Tendsto (fun N=>symX (origin N (bin N t))) atTop (𝓝 (symX t)):=
    (show Continuous symX by unfold symX;fun_prop).continuousAt.tendsto.comp hq
  have him:Tendsto (fun N=>(scaledBAE side N (bin N t)).im) atTop (𝓝 0):=by
    have e:=((hx.add (real_arm ht true)).add (real_arm ht false)).add hdiag
    rw [show symX t+ -symX t/2+ -symX t/2+0=0 by ring] at e
    exact e.congr' (hbin.mono fun N ⟨hi0,hi⟩=>(finite_components side hi hi0).2.symm)
  have z:=((Complex.continuous_ofReal.tendsto 0).comp hre).add (((Complex.continuous_ofReal.tendsto 0).comp him).mul_const Complex.I)
  simp only [Complex.ofReal_zero,zero_mul,add_zero,Function.comp_def] at z
  exact z.congr (fun N=>Complex.re_add_im (scaledBAE side N (bin N t)))
#print axioms finite_components
#print axioms complex_residual
end AdS4CFT3.Twisted.RadialBethe

