import AdS4CFT3.TwistedFlavorClearance
import AdS4CFT3.TwistedFlavorOpen
/-! # Existence through the entire physical angular flavor segment
For any fixed 0 ≤ m < π/2, the finite-rank continuation is open and cannot
lose mass radially or touch a translated logarithmic cut. This yields an
actual regular logarithmic solution at every stage without assuming a small
flavor, a trial saddle, or an a priori Bethe root. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip
open Complex Finset Set Filter Chamber Chamber.Homotopy
open scoped Topology
theorem highParts {N:ℕ}{m t:ℝ}{w:Point N}(S:mState m t w)(i:Fin N):
    (w (high i)).re=rpart w i ∧ (w (high i)).im=Real.pi-apart w i:=by
  rw [stateHigh S i];constructor <;>simp [bar,period,rpart,apart,Complex.mul_re,Complex.mul_im] <;>ring
theorem physicalChartState {N:ℕ}{m t:ℝ}(hp:0≤m){w:Point N}(S:mState m t w):physicalChart w:=by
  have hmax:height m≤Real.pi/4:=by unfold height;linarith
  intro u;cases u with
  | inl i=>
    have H:=stateAngles hp S i;unfold apart at H
    change 0<(w (low i)).im ∧ (w (low i)).im<2*Real.pi
    constructor <;>linarith [H.1,H.2,Real.pi_pos]
  | inr i=>
    have H:=stateAngles hp S i;change 0<(w (high i)).im ∧ (w (high i)).im<2*Real.pi
    rw [(highParts S i).2];constructor <;>linarith [H.1,H.2,Real.pi_pos]
private theorem normCap {N:ℕ}{m t R:ℝ}(hp:0≤m){w:Point N}(S:mState m t w)(b:0≤R)(rad:∀i,|rpart w i|≤R):
    ‖w‖≤R+2*Real.pi:=by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro u;have chart:=physicalChartState hp S u
  apply (Complex.norm_le_abs_re_add_abs_im _).trans;apply add_le_add _ ((abs_of_pos chart.1).le.trans chart.2.le)
  cases u with
  | inl i=>exact rad i
  | inr i=>change |(w (high i)).re|≤R;rw [(highParts S i).1];exact rad i
theorem limitInside {N:ℕ}{m:ℝ}(hp:0≤m)(hm:m<Real.pi/2)(ts:ℕ→TwistedContinuation.Interval)(s:TwistedContinuation.Interval)(w:ℕ→Point N)
    (hs:0<(s:ℝ))(ht:Tendsto ts atTop (𝓝 s))(H:∀n,mState m (ts n) (w n)):
    ∃v:Point N,space m v ∧ ∃φ:ℕ→ℕ,StrictMono φ ∧ Tendsto (w∘φ) atTop (𝓝 v):=by
  obtain ⟨R,hR,bnd⟩:=radialBound N hp hm
  have mem(n:ℕ):w n∈Metric.closedBall (0:Point N) (R+2*Real.pi):=by
    rw [Metric.mem_closedBall,dist_zero_right];exact normCap hp (H n) hR (bnd (ts n).2 (H n))
  obtain ⟨v,_,φ,mon,conv⟩:=(isCompact_closedBall _ _).tendsto_subseq mem
  obtain ⟨b,_,bp,cl⟩:=angularClearance N hp hm (show 0<(s:ℝ)/2 by linarith)
  have tsV:Tendsto (fun n=>((ts (φ n):TwistedContinuation.Interval):ℝ)) atTop (𝓝 (s:ℝ)):=
    continuous_subtypeVal.continuousAt.tendsto.comp (ht.comp mon.tendsto_atTop)
  have large:=tsV.eventually (lt_mem_nhds (show (s:ℝ)/2<(s:ℝ) by linarith))
  refine ⟨v,?_,φ,mon,conv⟩
  intro i j
  have cont:Continuous (fun v:Point N=>|(dif v i j).im|):=by unfold dif;fun_prop
  have h:|(dif v i j).im|≤2*b:=by
    apply le_of_tendsto (cont.continuousAt.tendsto.comp conv)
    filter_upwards [large] with n hn
    have bd:=cl ⟨hn.le,(ts (φ n)).2.2⟩ (H (φ n))
    change |(dif (w (φ n)) i j).im|≤2*b
    rw [stateDif (H (φ n))];simp only [sa,Complex.sub_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,zero_mul,add_zero,mul_one,zero_sub,abs_neg]
    linarith [abs_add_le (apart (w (φ n)) i) (apart (w (φ n)) j),bd i,bd j]
  exact (win_bound hp _).mpr (by linarith)
theorem everyStage (N:ℕ){m:ℝ}(hp:0≤m)(hm:m<Real.pi/2):∀t:TwistedContinuation.Interval,∃w:Point N,mState m t w:=by
  apply TwistedContinuation.propagate_from_zero (fun t w=>mState (N:=N) m (t:ℝ) w)
    ⟨_,initialState N hp hm⟩ (openState (m:=m))
  intro ts s w hs ht H
  obtain ⟨v,hv,φ,mon,conv⟩:=limitInside hp hm ts s w hs ht H
  have tv:Tendsto (fun n=>((ts (φ n):TwistedContinuation.Interval):ℝ)) atTop (𝓝 (s:ℝ)):=
    continuous_subtypeVal.continuousAt.tendsto.comp (ht.comp mon.tendsto_atTop)
  have p:Tendsto (fun n=>(((ts (φ n):TwistedContinuation.Interval):ℝ),w (φ n))) atTop (𝓝 ((s:ℝ),v)):=tv.prodMk_nhds conv
  have E:Tendsto (fun n=>mResidual m (((ts (φ n):TwistedContinuation.Interval):ℝ),w (φ n))) atTop (𝓝 (mResidual m ((s:ℝ),v))):=
    (smoothResidual m _ hv).continuousAt.tendsto.comp p
  have eq:(fun n=>mResidual m (((ts (φ n):TwistedContinuation.Interval):ℝ),w (φ n)))=fun _=>(0:Point N):=funext (fun n=>sub_eq_zero.mpr (H (φ n)).2)
  rw [eq] at E
  exact ⟨v,hv,sub_eq_zero.mp (tendsto_nhds_unique E tendsto_const_nhds)⟩
theorem uniqueStage (N:ℕ){m:ℝ}(hp:0≤m)(hm:m<Real.pi/2)(t:TwistedContinuation.Interval):∃!w:Point N,mState m t w:=by
  obtain ⟨w,S⟩:=everyStage N hp hm t;exact ⟨w,S,fun v T=>fieldInj m (t:ℝ) T.1 S.1 (T.2.trans S.2.symm)⟩
#print axioms everyStage
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip

