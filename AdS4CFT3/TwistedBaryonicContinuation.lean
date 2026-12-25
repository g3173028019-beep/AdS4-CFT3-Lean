import AdS4CFT3.TwistedBaryonicEscape
import AdS4CFT3.TwistedBaryonicOpen
import AdS4CFT3.TwistedIndependentClearance
/-! # Nonperturbative continuation of the baryonic chemical potential at fixed level
Starting from the genuine two-flavor solution, the moving-target family
cannot hit either angular wall or escape radially, even at the ends of
the deformation segment. All finite positive levels are covered. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic
open Complex Finset Filter Set Chamber Chamber.Homotopy Independent
open scoped Topology
theorem chart {N:ℕ}{p:Region}{w:Point N}{t δ:ℝ}(S:State p t δ w):physicalChart w:=by
  have L: -(Real.pi/4)≤lower p/2:=by unfold lower;linarith [p.α0]
  have U:upper p/2≤Real.pi/4:=by unfold upper;linarith [p.β0]
  intro u;cases u with
  | inl i=>have a:=angles S i;unfold apart at a;change 0<(w (low i)).im ∧ (w (low i)).im<2*Real.pi;constructor <;>linarith [a.1,a.2,Real.pi_pos]
  | inr i=>
    have a:=angles S i;unfold apart at a;change 0<(w (high i)).im ∧ (w (high i)).im<2*Real.pi
    rw [highEq S i];simp [bar,period,Complex.mul_im];constructor <;>linarith [a.1,a.2,Real.pi_pos]
private theorem boundNorm {N:ℕ}{p:Region}{w:Point N}{t δ R:ℝ}(S:State p t δ w)(R0:0≤R)(H:∀i,|rpart w i|≤R):
    ‖w‖≤R+2*Real.pi:=by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2;intro u;have C:=chart S u
  apply (Complex.norm_le_abs_re_add_abs_im _).trans;apply add_le_add _ ((abs_of_pos C.1).le.trans C.2.le)
  cases u with
  | inl i=>exact H i
  | inr i=>change |(w (high i)).re|≤R;rw [highEq S i];simpa [rpart,bar,period,Complex.mul_re] using H i
theorem compactLimits {N:ℕ}(p:Split){t η:ℝ}(tp:0<t)(t1:t≤1)(hη:allowed p η)
    (ss:ℕ→TwistedContinuation.Interval)(w:ℕ→Point N)(E:∀n,State p t (ss n*η) (w n)):
    ∃v:Point N,space p v ∧ ∃φ:ℕ→ℕ,StrictMono φ ∧ Tendsto (w∘φ) atTop (𝓝 v):=by
  obtain ⟨R,R0,C⟩:=Baryonic.radialBound N p hη
  have rad(n:ℕ):∀i,|rpart (w n) i|≤R:=C ⟨tp.le,t1⟩ (segment (ss n).2 η) (E n)
  have M(n:ℕ):w n∈Metric.closedBall (0:Point N) (R+2*Real.pi):=by rw [Metric.mem_closedBall,dist_zero_right];exact boundNorm (E n) R0 (rad n)
  obtain ⟨v,_,φ,mon,cv⟩:=(isCompact_closedBall _ _).tendsto_subseq M
  obtain ⟨l,u,lb,ub,cl⟩:=wallIntervals p (R/t+(N:ℝ)*Independent.cap p+Independent.cap p)
  have W(n:ℕ)(i:Fin N):l≤apart (w n) i ∧ apart (w n) i≤u:=
    cl _ (by simpa only [two_mul] using halfOk (E n) i i) (diagEstimate tp le_rfl R0 (angles (E n)) (radialEq (E n)) (rad n) i)
  refine ⟨v,?_,φ,mon,cv⟩;intro i j
  have cc:Continuous (fun v:Point N=> -(dif v i j).im):=by unfold dif;fun_prop
  have B(n:ℕ):2*l≤ -(dif (w (φ n)) i j).im ∧ -(dif (w (φ n)) i j).im≤2*u:=by
    rw [pairedDif (E (φ n)),sa_im,neg_neg];constructor <;>linarith [(W (φ n) i).1,(W (φ n) i).2,(W (φ n) j).1,(W (φ n) j).2]
  have G:=cc.continuousAt.tendsto.comp cv
  have lo:2*l≤ -(dif v i j).im:=ge_of_tendsto G (Eventually.of_forall (fun n=>(B n).1))
  have hi: -(dif v i j).im≤2*u:=le_of_tendsto G (Eventually.of_forall (fun n=>(B n).2))
  exact ⟨by linarith,by linarith⟩
/-- At t=0 the two gauge nodes already have the correct relative mass shift.
The zero-mass configuration need not belong to the physical angle interval. -/
theorem shiftedInitial (N:ℕ)(p:Region){η:ℝ}(h:allowed p η):State p 0 η (fun u:Cartan N=>Homotopy.center+twist η u):=by
  constructor
  · intro i j
    change allowed p (-((Homotopy.center+ -Strip.imShift (η/2))-(Homotopy.center+Strip.imShift (η/2))).im)
    convert h using 1;unfold Strip.imShift;simp [Complex.mul_im]
  · funext u;simp [mResidual,mField,goal]
theorem fixedAngularBound (N:ℕ)(p:Region){η τ R:ℝ}(hη:allowed p η)(tp:0<τ)(Rp:0≤R):
    ∃l u:ℝ,lower p/2<l ∧ u<upper p/2 ∧ ∀{t:ℝ}{w:Point N},τ≤t→State p t η w→(∀j,|rpart w j|≤R)→∀i,l≤apart w i ∧ apart w i≤u:=by
  obtain ⟨C,C0,up,lo⟩:=bandCaps hη.1 hη.2 (le_rfl:η≤η)
  have B:=margin_on hη.1 hη.2
  obtain ⟨l,u,lb,ub,wall⟩:=wallIntervals p (R/τ+(N:ℝ)*C+C)
  refine ⟨l,u,lb,ub,?_⟩;intro t w ht S rad i
  apply wall _ (by simpa only [two_mul] using halfOk S i i)
  apply diagEstimateCentered tp ht Rp (η/2) C C0 _ _ (radialEq S) rad i
  · intro i j hi;apply lo (halfOk S i j) _ _;linarith [(angles S j).1,B.2.2,B.1]
  · intro i j hi;apply up (halfOk S i j) _ _;linarith [(angles S j).2,B.2.1,B.1]
theorem fixedBandLimit (N:ℕ)(p:Region){η:ℝ}(hη:allowed p η)
    (ts:ℕ→TwistedContinuation.Interval)(s:TwistedContinuation.Interval)(w:ℕ→Point N)
    (hs:0<(s:ℝ))(ht:Tendsto ts atTop (𝓝 s))(E:∀n,State p (ts n) η (w n)):∃z:Point N,State p s η z:=by
  obtain ⟨R,R0,bnd⟩:=radialBoundOn N p hη.1 hη.2 (le_rfl:η≤η)
  have rad(n:ℕ):∀i,|rpart (w n) i|≤R:=bnd (ts n).2 ⟨le_rfl,le_rfl⟩ (E n)
  have mem(n:ℕ):w n∈Metric.closedBall (0:Point N) (R+2*Real.pi):=by rw [Metric.mem_closedBall,dist_zero_right];exact boundNorm (E n) R0 (rad n)
  obtain ⟨v,_,φ,mon,cv⟩:=(isCompact_closedBall _ _).tendsto_subseq mem
  have tv:Tendsto (fun n=>((ts (φ n):TwistedContinuation.Interval):ℝ)) atTop (𝓝 (s:ℝ)):=continuous_subtypeVal.continuousAt.tendsto.comp (ht.comp mon.tendsto_atTop)
  have large:=tv.eventually (lt_mem_nhds (show (s:ℝ)/2<(s:ℝ) by linarith))
  obtain ⟨l,u,lb,ub,both⟩:=fixedAngularBound N p hη (show 0<(s:ℝ)/2 by linarith) R0
  have W:space p v:=by
    intro i j;have cc:Continuous (fun v:Point N=> -(dif v i j).im):=by unfold dif;fun_prop
    have B:∀ᶠ n in atTop,2*l≤ -(dif (w (φ n)) i j).im ∧ -(dif (w (φ n)) i j).im≤2*u:=by
      filter_upwards [large] with n hn;have bd:=both hn.le (E (φ n)) (rad _)
      rw [pairedDif (E (φ n)),sa_im,neg_neg];constructor <;>linarith [(bd i).1,(bd i).2,(bd j).1,(bd j).2]
    have G:=cc.continuousAt.tendsto.comp cv
    have lo:=ge_of_tendsto G (B.mono (fun _ h=>h.1));have hi:=le_of_tendsto G (B.mono (fun _ h=>h.2))
    exact ⟨by linarith,by linarith⟩
  refine ⟨v,W,?_⟩
  have both:Tendsto (fun n=>(((ts (φ n):TwistedContinuation.Interval):ℝ),w (φ n))) atTop (𝓝 ((s:ℝ),v)):=tv.prodMk_nhds cv
  have T: Tendsto (fun n=>mResidual p (((ts (φ n):TwistedContinuation.Interval):ℝ),w (φ n))) atTop (𝓝 (mResidual p ((s:ℝ),v))):=(smoothResidual p (s:ℝ) W).continuousAt.tendsto.comp both
  have Z:(fun n=>mResidual p (((ts (φ n):TwistedContinuation.Interval):ℝ),w (φ n)))=fun _=>twist (N:=N) η:=funext fun n=>(E (φ n)).2
  rw [Z] at T;exact tendsto_nhds_unique T tendsto_const_nhds
theorem everyFlavorTime (N:ℕ)(p:Region){η:ℝ}(hη:allowed p η):∀t:TwistedContinuation.Interval,∃w:Point N,State p t η w:=by
  apply TwistedContinuation.propagate_from_zero (fun t w=>State (N:=N) p (t:ℝ) η w) ⟨_,shiftedInitial N p hη⟩
  · intro t w E;exact openLevelSet _ t w E.1 E.2
  · intro ts s w hs ht E;exact fixedBandLimit N p hη ts s w hs ht E
theorem threeFlavorState (N:ℕ)(p:Region){t:TwistedContinuation.Interval}(_tp:0<(t:ℝ)){η:ℝ}(hη:allowed p η):
    ∃!w:Point N,State p t η w:=by
  obtain ⟨w,S⟩:=everyFlavorTime N p hη t
  refine ⟨w,S,?_⟩;intro v Q;apply fieldInj p t Q.1 S.1;funext u;rw [eqField Q,eqField S]
#print axioms threeFlavorState
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic

