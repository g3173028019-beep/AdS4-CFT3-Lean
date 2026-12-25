import AdS4CFT3.MixedLDPTilt
/-! # Lower large-deviation bound for every open charge window
The exposed source, a typical event under that source and the inverse
finite-rank likelihood ratio give a lower bound in the original law. -/
noncomputable section
namespace AdS4CFT3.MassGas.LDP
open AdS4CFT3.MassGas Oscillatory MeasureTheory Real Set Filter
open scoped Topology
theorem open_lower {k:ℕ} (hk:0<k) (m:ℝ) {G:Set ℝ} (hG:IsOpen G)
    {x:ℝ} (hx:x∈G) {ε:ℝ} (hε:0<ε):
    ∀ᶠ n:ℕ in atTop,exp (-(I (amp k m) x+ε)*Tilt.size n)≤P k n m 0 G:=by
  let r:=amp k m
  have hr:=amp_pos hk m
  let w:=η r x
  have hw:|w|<1:=strip_eta hr x
  have hf:flux r w=x:=(exposed hr x).1
  have hex:w*x-(B r w-B r 0)=I r x:=(exposed hr x).2
  obtain ⟨b,hb,hG'⟩:=Metric.isOpen_iff.mp hG x hx
  let d:=min b (ε/4)
  have hd:0<d:=lt_min hb (by positivity)
  let E:=Ioo (x-d) (x+d)
  have hdB:d≤b:=min_le_left ..;have hdε:d≤ε/4:=min_le_right ..
  have hin:E⊆G:=by
    intro y hy;apply hG'
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith only [hy.1,hdB],by linarith only [hy.2,hdB]⟩
  have hlocal (y:ℝ) (hy:y∈E): -w*x-d≤(0-w)*y:=by
    have hA:|y-x|≤d:= (abs_lt.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩).le
    have hB:w*(y-x)≤d:=calc
      w*(y-x)≤|w*(y-x)|:=le_abs_self _
      _ ≤ 1*d:=by rw [abs_mul];exact mul_le_mul hw.le hA (abs_nonneg _) zero_le_one
      _=d:=one_mul _
    linarith
  have h0:|(0:ℝ)|<1:=by norm_num
  have hcomp:=eventual_compare hk m hw h0 (E:=E) measurableSet_Ioo hlocal
    (z:=I r x+ε/2) (by change B r 0-B r w-(-w*x-d)<_;linarith)
  have htyp:=typical hk m hw hd
  change Tendsto (fun n=>P k n m w (Ioo (flux r w-d) (flux r w+d))) atTop (𝓝 1) at htyp
  rw [hf] at htyp
  have hsmall:Tendsto (fun n=>exp ((-ε/2)*Tilt.size n)) atTop (𝓝 0):=
    tendsto_exp_atBot.comp (size_inf.const_mul_atTop_of_neg (by linarith))
  filter_upwards [hcomp,htyp.eventually (Ioi_mem_nhds (show (1/2:ℝ)<1 by norm_num)),
    hsmall.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with n hn hhalf hsmall
  change 1/2<P k n m w E at hhalf
  change exp ((-ε/2)*Tilt.size n)<1/2 at hsmall
  apply le_trans _ (P_mono hk n m h0 hin)
  apply le_of_mul_le_mul_left (a:=exp ((I r x+ε/2)*Tilt.size n)) _ (exp_pos _)
  rw [←exp_add,show (I r x+ε/2)*Tilt.size n+ -(I r x+ε)*Tilt.size n=(-ε/2)*Tilt.size n by ring]
  exact hsmall.le.trans (hhalf.le.trans hn)
end AdS4CFT3.MassGas.LDP
