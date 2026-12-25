import AdS4CFT3.TwistedHomotopyClearance
import AdS4CFT3.TwistedContinuation
/-! # Sequential compactness of the actual finite-rank regular Bethe homotopy
The uniform radial estimate bounds the complex Cartan vector. At a positive
limiting time, uniform angular clearance places every subsequential limit
strictly inside the same open principal logarithm chamber. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Finset Set Filter
open scoped Topology
theorem high_components {N:ℕ}{t:ℝ}{w:Point N}(S:State t w)(i:Fin N):
    (w (high i)).re=rpart w i ∧ (w (high i)).im=Real.pi-apart w i:=by
  rw [high_im S i];constructor <;>simp [bar,period,rpart,apart,Complex.mul_re,Complex.mul_im] <;>ring
theorem state_chart {N:ℕ}{t:ℝ}{w:Point N}(S:State t w):physicalChart w:=by
  intro u;cases u with
  | inl i=>
    have H:=angles S i;unfold apart at H
    change 0<(w (low i)).im ∧ (w (low i)).im<2*Real.pi
    constructor <;>linarith [H.1,H.2,Real.pi_pos]
  | inr i=>
    have H:=angles S i;change 0<(w (high i)).im ∧ (w (high i)).im<2*Real.pi
    rw [(high_components S i).2];constructor <;>linarith [H.1,H.2,Real.pi_pos]
private theorem norm_cap {N:ℕ}{t R:ℝ}{w:Point N}(S:State t w)(b:0≤R)(rad:∀i,|rpart w i|≤R):
    ‖w‖≤R+2*Real.pi:=by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro u;have chart:=state_chart S u
  apply (Complex.norm_le_abs_re_add_abs_im _).trans;apply add_le_add _ ((abs_of_pos chart.1).le.trans chart.2.le)
  cases u with
  | inl i=>exact rad i
  | inr i=>change |(w (high i)).re|≤R;rw [(high_components S i).1];exact rad i
theorem limit_inside {N:ℕ}(ts:ℕ→TwistedContinuation.Interval)(s:TwistedContinuation.Interval)(w:ℕ→Point N)
    (hs:0<(s:ℝ))(ht:Tendsto ts atTop (𝓝 s))(H:∀n,State (ts n) (w n)):
    ∃v:Point N,chamber v ∧ ∃φ:ℕ→ℕ,StrictMono φ ∧ Tendsto (w∘φ) atTop (𝓝 v):=by
  obtain ⟨R,hR,bnd⟩:=finite_radial_bound N
  have mem(n:ℕ):w n∈Metric.closedBall (0:Point N) (R+2*Real.pi):=by
    rw [Metric.mem_closedBall,dist_zero_right];exact norm_cap (H n) hR (bnd (ts n).2 (H n))
  obtain ⟨v,_,φ,m,conv⟩:=(isCompact_closedBall _ _).tendsto_subseq mem
  obtain ⟨b,_,bp,cl⟩:=uniform_angular_clearance N (show 0<(s:ℝ)/2 by linarith)
  have tsV:Tendsto (fun n=>((ts (φ n):TwistedContinuation.Interval):ℝ)) atTop (𝓝 (s:ℝ)):=
    continuous_subtypeVal.continuousAt.tendsto.comp (ht.comp m.tendsto_atTop)
  have large:=tsV.eventually (lt_mem_nhds (show (s:ℝ)/2<(s:ℝ) by linarith))
  refine ⟨v,?_,φ,m,conv⟩
  intro i j
  have cont:Continuous (fun v:Point N=>|(dif v i j).im|):=by unfold dif;fun_prop
  have h:|(dif v i j).im|≤2*b:=by
    apply le_of_tendsto (cont.continuousAt.tendsto.comp conv)
    filter_upwards [large] with n hn
    have bd:=cl ⟨hn.le,(ts (φ n)).2.2⟩ (H (φ n))
    change |(dif (w (φ n)) i j).im|≤2*b
    rw [paired_dif (H (φ n))];simp only [sa,Complex.sub_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,zero_mul,add_zero,mul_one,zero_sub,abs_neg]
    linarith [abs_add_le (apart (w (φ n)) i) (apart (w (φ n)) j),bd i,bd j]
  constructor <;>linarith [(abs_le.mp h).1,(abs_le.mp h).2]
#print axioms limit_inside
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

