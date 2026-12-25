import AdS4CFT3.TwistedIndependentClearance
import AdS4CFT3.TwistedIndependentOpen
/-! # Global existence on the full two-parameter physical chamber
Uniform radial compactness and the two independent sine gaps prevent
a limiting physical root from disappearing onto either chiral wall. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
open Complex Finset Set Filter Chamber Chamber.Homotopy
open scoped Topology
theorem highParts {N:ℕ}{p:Region}{t:ℝ}{w:Point N}(S:mState p t w)(i:Fin N):
    (w (high i)).re=rpart w i ∧ (w (high i)).im=Real.pi-apart w i:=by
  rw [stateHigh S i];constructor <;>simp [bar,period,rpart,apart,Complex.mul_re,Complex.mul_im] <;>ring
theorem physicalChartState {N:ℕ}{p:Region}{t:ℝ}{w:Point N}(S:mState p t w):physicalChart w:=by
  have hmin: -(Real.pi/4)≤lower p/2:=by unfold lower;linarith [p.α0]
  have hmax:upper p/2≤Real.pi/4:=by unfold upper;linarith [p.β0]
  intro u;cases u with
  | inl i=>
    have H:=stateAngles S i;unfold apart at H
    change 0<(w (low i)).im ∧ (w (low i)).im<2*Real.pi
    constructor <;>linarith [H.1,H.2,Real.pi_pos]
  | inr i=>
    have H:=stateAngles S i;change 0<(w (high i)).im ∧ (w (high i)).im<2*Real.pi
    rw [(highParts S i).2];constructor <;>linarith [H.1,H.2,Real.pi_pos]
private theorem normCap {N:ℕ}{p:Region}{t R:ℝ}{w:Point N}(S:mState p t w)(b:0≤R)(rad:∀i,|rpart w i|≤R):
    ‖w‖≤R+2*Real.pi:=by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro u;have chart:=physicalChartState S u
  apply (Complex.norm_le_abs_re_add_abs_im _).trans;apply add_le_add _ ((abs_of_pos chart.1).le.trans chart.2.le)
  cases u with
  | inl i=>exact rad i
  | inr i=>change |(w (high i)).re|≤R;rw [(highParts S i).1];exact rad i
theorem limitInside {N:ℕ}(p:Split)(ts:ℕ→TwistedContinuation.Interval)(s:TwistedContinuation.Interval)(w:ℕ→Point N)
    (hs:0<(s:ℝ))(ht:Tendsto ts atTop (𝓝 s))(H:∀n,mState p (ts n) (w n)):
    ∃v:Point N,space p v ∧ ∃φ:ℕ→ℕ,StrictMono φ ∧ Tendsto (w∘φ) atTop (𝓝 v):=by
  obtain ⟨R,hR,bnd⟩:=radialBound N p
  have mem(n:ℕ):w n∈Metric.closedBall (0:Point N) (R+2*Real.pi):=by
    rw [Metric.mem_closedBall,dist_zero_right];exact normCap (H n) hR (bnd (ts n).2 (H n))
  obtain ⟨v,_,φ,mon,conv⟩:=(isCompact_closedBall _ _).tendsto_subseq mem
  obtain ⟨l,u,lp,up,cl⟩:=angularClearance N p (show 0<(s:ℝ)/2 by linarith)
  have tsV:Tendsto (fun n=>((ts (φ n):TwistedContinuation.Interval):ℝ)) atTop (𝓝 (s:ℝ)):=
    continuous_subtypeVal.continuousAt.tendsto.comp (ht.comp mon.tendsto_atTop)
  have large:=tsV.eventually (lt_mem_nhds (show (s:ℝ)/2<(s:ℝ) by linarith))
  refine ⟨v,?_,φ,mon,conv⟩
  intro i j
  have cont:Continuous (fun v:Point N=> -(dif v i j).im):=by unfold dif;fun_prop
  have ev:∀ᶠ n in atTop,2*l≤ -(dif (w (φ n)) i j).im ∧ -(dif (w (φ n)) i j).im≤2*u:=by
    filter_upwards [large] with n hn
    have bd:=cl ⟨hn.le,(ts (φ n)).2.2⟩ (H (φ n))
    rw [stateDif (H (φ n)),sa_im,neg_neg];constructor <;>linarith [(bd i).1,(bd i).2,(bd j).1,(bd j).2]
  have C:=cont.continuousAt.tendsto.comp conv
  have L:2*l≤ -(dif v i j).im:=ge_of_tendsto C (ev.mono (fun _ h=>h.1))
  have U: -(dif v i j).im≤2*u:=le_of_tendsto C (ev.mono (fun _ h=>h.2))
  exact ⟨by linarith,by linarith⟩
theorem everyStage (N:ℕ)(p:Split):∀t:TwistedContinuation.Interval,∃w:Point N,mState p t w:=by
  apply TwistedContinuation.propagate_from_zero (fun t w=>mState (N:=N) p (t:ℝ) w)
    ⟨_,initialState N p⟩ (openState (p:=p))
  intro ts s w hs ht H
  obtain ⟨v,hv,φ,mon,conv⟩:=limitInside p ts s w hs ht H
  have tv:Tendsto (fun n=>((ts (φ n):TwistedContinuation.Interval):ℝ)) atTop (𝓝 (s:ℝ)):=
    continuous_subtypeVal.continuousAt.tendsto.comp (ht.comp mon.tendsto_atTop)
  have both:Tendsto (fun n=>(((ts (φ n):TwistedContinuation.Interval):ℝ),w (φ n))) atTop (𝓝 ((s:ℝ),v)):=tv.prodMk_nhds conv
  have E:Tendsto (fun n=>mResidual p (((ts (φ n):TwistedContinuation.Interval):ℝ),w (φ n))) atTop (𝓝 (mResidual p ((s:ℝ),v))):=
    (smoothResidual p _ hv).continuousAt.tendsto.comp both
  have eq:(fun n=>mResidual p (((ts (φ n):TwistedContinuation.Interval):ℝ),w (φ n)))=fun _=>(0:Point N):=funext (fun n=>sub_eq_zero.mpr (H (φ n)).2)
  rw [eq] at E
  exact ⟨v,hv,sub_eq_zero.mp (tendsto_nhds_unique E tendsto_const_nhds)⟩
theorem uniqueStage (N:ℕ)(p:Split)(t:TwistedContinuation.Interval):∃!w:Point N,mState p t w:=by
  obtain ⟨w,S⟩:=everyStage N p t;exact ⟨w,S,fun v T=>fieldInj p (t:ℝ) T.1 S.1 (T.2.trans S.2.symm)⟩
#print axioms everyStage
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
