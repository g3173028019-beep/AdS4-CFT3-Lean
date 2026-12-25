import AdS4CFT3.TwistedForceFold
/-! # Interior limits of both radial force components
The two + and two − bifundamental multiplets are combined before limiting.
The left/right imaginary-log arms have the same (generally nonpolynomial)
Clausen value. They cancel in the force. The real-log arms add and give a
nonzero explicit slope that cancels the imaginary Cartan holonomy. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Filter Set Finset MeasureTheory
open scoped Topology
def twoSpecies (F:ℝ→ℝ→ℝ)(s T:ℝ):ℝ:=2*(F s T-F (s+Real.pi) T)
def Rforce:=twoSpecies realLog
def Iforce:=twoSpecies logSlope
theorem evenR {s:ℝ}(hs:s∈Set.Ioo 0 Real.pi)(T:ℝ):Rforce s T=0+1*Rforce s (-T):=by
  have h1:=nSlit_public (show s∈Set.Ioo 0 (2*Real.pi) from ⟨hs.1,by linarith [hs.2,Real.pi_pos]⟩) (-T)
  have h2:=nSlit_public (show s+Real.pi∈Set.Ioo 0 (2*Real.pi) from ⟨by linarith [hs.1,Real.pi_pos],by linarith [hs.2]⟩) (-T)
  unfold Rforce twoSpecies
  rw [real_log_reflection (Complex.slitPlane_ne_zero h1),real_log_reflection (Complex.slitPlane_ne_zero h2)];ring
theorem oddI {s:ℝ}(hs:s∈Set.Ioo 0 Real.pi)(T:ℝ):Iforce s T=2*Real.pi+(-1)*Iforce s (-T):=by
  have h1:=log_slope_reflection hs.1 (by linarith [hs.2,Real.pi_pos]:s<2*Real.pi) T
  have h2:=log_slope_reflection (by linarith [hs.1,Real.pi_pos]:0<s+Real.pi) (by linarith [hs.2]:s+Real.pi<2*Real.pi) T
  unfold Iforce twoSpecies;linarith
theorem diagI {s:ℝ}(hs:s∈Set.Ioo 0 Real.pi):Iforce s 0=Real.pi:=by
  have h:=oddI hs 0;rw [neg_zero] at h;linarith
theorem cont_diagR {s:ℝ}(hs:s∈Set.Ioo 0 Real.pi):ContinuousAt (fun x=>Rforce x 0) s:=by
  have h1:=cont_real_log (Complex.slitPlane_ne_zero (nSlit_public (show s∈Set.Ioo 0 (2*Real.pi) from ⟨hs.1,by linarith [hs.2,Real.pi_pos]⟩) 0))
  have h2:=cont_real_log (Complex.slitPlane_ne_zero (nSlit_public (show s+Real.pi∈Set.Ioo 0 (2*Real.pi) from ⟨by linarith [hs.1,Real.pi_pos],by linarith [hs.2]⟩) 0))
  have h3:ContinuousAt (fun x=>realLog (x+Real.pi) 0) s:=h2.comp (f:=fun x=>x+Real.pi) (continuousAt_id.add_const _)
  exact (h1.sub h3).const_mul 2
theorem nleft_width {t:ℝ}(ht:t∈Set.Ioo 0 1):
    Tendsto (fun N=>scaleN N*(bin N t:ℝ)) atTop atTop:=by
  have h:= (origin_limit ⟨ht.1.le,ht.2⟩).pos_mul_atTop ht.1 (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply h.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  change (bin N t:ℝ)/N*Real.sqrt N=(Real.sqrt N)⁻¹*(bin N t:ℝ)
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  have hs:0<Real.sqrt N:=by positivity
  field_simp;rw [Real.sq_sqrt hn.le]
theorem arm_width {t:ℝ}(ht:t∈Set.Ioo 0 1)(left:Bool):
    Tendsto (fun N=>scaleN N*((if left then bin N t else neighbours N (bin N t)):ℕ)) atTop atTop:=by
  cases left
  · exact window_limit ⟨ht.1.le,ht.2⟩
  · exact nleft_width ht
theorem center_limit {t:ℝ}(ht:t∈Set.Ico 0 1):Tendsto (fun N=>center N (bin N t)) atTop (𝓝 (Real.pi*t)):=
  (origin_limit ht).const_mul Real.pi
theorem arm_two (F:ℝ→ℝ→ℝ)(left:Bool)(N i:ℕ):
    arm (twoSpecies F) left N i=2*(shiftedArm F left 0 N i-shiftedArm F left Real.pi N i):=by
  unfold arm shiftedArm twoSpecies phaseRow;simp only [add_zero]
  have e (t a b:ℝ):t+a+b=t+b+a:=by ring
  simp_rw [e (center N i) _ Real.pi];rw [←Finset.mul_sum,Finset.sum_sub_distrib];ring
def clausen (s:ℝ):ℝ:=∑'n:ℕ,Real.sin (n*s)/(n:ℝ)^2
def imLocal (q:ℝ):ℝ:=2*((1/symSpacing)*clausen (Real.pi*q)-(1/symSpacing)*clausen (Real.pi*q+Real.pi))
theorem shifted_real_arm {t a:ℝ}(ht:t∈Set.Ioo 0 1)(ha:Real.pi*t+a∈Set.Icc 0 (2*Real.pi))(left:Bool):
    Tendsto (fun N=>shiftedArm realLog left a N (bin N t)) atTop
      (𝓝 (gp 1 Real.pi (Real.pi*t+a)/(2*symSpacing))):=by
  apply real_row_limit (by unfold symSpacing;positivity) ha ((center_limit ⟨ht.1.le,ht.2⟩).add_const a) scaleN_limit (arm_width ht left)
theorem shifted_im_arm {t:ℝ}(a:ℝ)(ht:t∈Set.Ioo 0 1)(left:Bool):
    Tendsto (fun N=>shiftedArm logSlope left a N (bin N t)) atTop
      (𝓝 ((1/symSpacing)*clausen (Real.pi*t+a))):=by
  apply im_row_limit (by unfold symSpacing;positivity) ((center_limit ⟨ht.1.le,ht.2⟩).add_const a) scaleN_limit (arm_width ht left)
theorem real_arm {t:ℝ}(ht:t∈Set.Ioo 0 1)(left:Bool):
    Tendsto (fun N=>arm Rforce left N (bin N t)) atTop (𝓝 (-symX t/2)):=by
  have hp:0<Real.pi*t:=mul_pos Real.pi_pos ht.1
  have hp':Real.pi*t<Real.pi:=by simpa using mul_lt_mul_of_pos_left ht.2 Real.pi_pos
  have h0:=shifted_real_arm (a:=0) ht (by rw [add_zero];exact ⟨hp.le,by linarith⟩) left
  have hπ:=shifted_real_arm (a:=Real.pi) ht ⟨by linarith [Real.pi_pos],by linarith⟩ left
  have hh:=(h0.sub hπ).const_mul 2
  have eq:2*(gp 1 Real.pi (Real.pi*t+0)/(2*symSpacing)-gp 1 Real.pi (Real.pi*t+Real.pi)/(2*symSpacing))= -symX t/2:=by
    unfold gp symX symSpacing;field_simp [Real.pi_ne_zero,show Real.sqrt 2 ≠0 by positivity];ring_nf;norm_num [Real.sq_sqrt] <;>ring
  rw [eq] at hh;exact hh.congr (fun N=>(arm_two _ _ _ _).symm)
theorem im_arm {t:ℝ}(ht:t∈Set.Ioo 0 1)(left:Bool):
    Tendsto (fun N=>arm Iforce left N (bin N t)) atTop (𝓝 (imLocal t)):=by
  have hh:=((shifted_im_arm 0 ht left).sub (shifted_im_arm Real.pi ht left)).const_mul 2
  rw [add_zero] at hh;exact hh.congr (fun N=>(arm_two _ _ _ _).symm)
#print axioms real_arm
#print axioms im_arm
end AdS4CFT3.Twisted.RadialBethe

