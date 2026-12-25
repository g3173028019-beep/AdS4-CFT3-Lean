import AdS4CFT3.ScalarDoubleTrace

/-! Stability of the complete quadratic double-trace functional. A
negative coupling produces normalizable finite-energy trial fields of
arbitrarily negative energy, rather than a single nonnormalizable pole. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem spectralWeight_continuous {s:ℝ}(hs:0≤s):Continuous (spectralWeight s) := by
  unfold spectralWeight dtnWeight physicalFrequencySq
  exact continuous_const.mul ((continuous_rpow_const hs).comp (continuous_const.mul (continuous_norm.pow 2)))
@[simp] theorem spectralWeight_zero {s:ℝ}(hs:0<s):spectralWeight s 0=0:=by simp[spectralWeight,dtnWeight,physicalFrequencySq,zero_rpow hs.ne']
private theorem negative_band {s f:ℝ}(hs:0<s)(hf:f<0):
    ∃r:ℝ,0<r ∧ ∀ξ∈Metric.ball (0:E3) r,spectralWeight s ξ < -f/2 := by
  have h0:spectralWeight s 0 < -f/2:=by rw[spectralWeight_zero hs];linarith
  exact Metric.mem_nhds_iff.mp ((spectralWeight_continuous hs.le).continuousAt.eventually_lt continuousAt_const h0)

private theorem band_source {s f r:ℝ}(hs:0<s)(ht:s<1)(hf:f<0)(hr:0<r)
    (hband:∀ξ∈Metric.ball (0:E3) r,spectralWeight s ξ < -f/2)(c:ℝ):
    ∃u:FourierEnergyField,RobinBulkAdmissible s u ∧
      u.trace=ᵐ[volume] (Metric.ball (0:E3) r).indicator (fun _=>c) ∧
      robinBulkAction s f u≤f/4*c^2*volume.real (Metric.ball (0:E3) r) := by
  classical
  let S:=Metric.ball (0:E3) r;let J:=S.indicator (fun _=>c)
  have hS:MeasurableSet S:=Metric.isOpen_ball.measurableSet
  have hm:Measurable J:=measurable_const.indicator hS
  have hSq:(fun ξ:E3=>(J ξ)^2)=S.indicator (fun _=>c^2):= by
    funext ξ;by_cases hx:ξ∈S <;> simp[J,hx]
  have hQ:Integrable (fun ξ:E3=>(J ξ)^2):=by rw[hSq,integrable_indicator_iff hS];exact integrableOn_const (by exact measure_ball_lt_top.ne)
  have hmass:(∫ξ:E3,(J ξ)^2)=volume.real S*c^2:=by rw[hSq,integral_indicator_const _ hS];rfl
  have hbound(ξ:E3):spectralWeight s ξ*(J ξ)^2≤(-f/2)*(J ξ)^2:=by
    by_cases hx:ξ∈S
    · exact mul_le_mul_of_nonneg_right (hband ξ hx).le (sq_nonneg _)
    · simp[J,hx]
  have hi:DirichletFormDomain s J:=by
    apply (hQ.const_mul (-f/2)).mono' (show Measurable (fun ξ:E3=>spectralWeight s ξ*(J ξ)^2) by fun_prop).aestronglyMeasurable
    filter_upwards with ξ;rw[Real.norm_of_nonneg (mul_nonneg (spectralWeight_nonneg hs ht ξ) (sq_nonneg _))];exact hbound ξ
  have hE:=integral_mono hi (hQ.const_mul (-f/2)) hbound
  rw[integral_const_mul] at hE
  let U:=regularFourierExtension hs ht J hm
  have hU:=regularFourierExtension_energy hs ht J hm hi
  have hT:U.trace=ᵐ[volume] J:=regularFourierExtension_trace hs ht J hm
  have hT2:(fun ξ:E3=>(U.trace ξ)^2)=ᵐ[volume] fun ξ=>(J ξ)^2:=hT.mono (fun ξ hx=>congrArg (fun y:ℝ=>y^2) hx)
  refine ⟨U,⟨hU.1,hQ.congr hT2.symm⟩,hT,?_⟩
  unfold robinBulkAction;rw[hU.2,integral_congr_ae hT2,hmass];unfold DirichletFormAction
  rw[hmass] at hE;nlinarith only [hE]

/-- A whole low-momentum ball, not a delta mode, destabilizes the theory.
Its radius may be fixed before lowering the energy without bound. -/
theorem negative_doubleTrace_unbounded {s f:ℝ}(hs:0<s)(ht:s<1)(hf:f<0):
    ∃r:ℝ, 0<r ∧ ∀M:ℝ,∃c:ℝ,∃u:FourierEnergyField,RobinBulkAdmissible s u ∧
      u.trace=ᵐ[volume] (Metric.ball (0:E3) r).indicator (fun _=>c) ∧ robinBulkAction s f u<M := by
  obtain ⟨r,hr,hband⟩:=negative_band hs hf
  refine ⟨r,hr,?_⟩;intro M
  have hp:0<volume.real (Metric.ball (0:E3) r):=ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
  let k:= -f/4*volume.real (Metric.ball (0:E3) r);have hk:0<k:=mul_pos (by linarith) hp
  let c:ℝ:=1+(|M|+1)/k
  have hc:1≤c:=by dsimp[c];have H:=div_nonneg (show 0≤|M|+1 by positivity) hk.le;linarith
  have hkc:k*c=k+(|M|+1):=by dsimp[c];field_simp[hk.ne']
  have hcs:c≤c^2:=by nlinarith
  have hkcs:=mul_le_mul_of_nonneg_left hcs hk.le
  obtain ⟨u,hu,hU,hE⟩:=band_source hs ht hf hr hband c
  refine ⟨c,u,hu,hU,hE.trans_lt ?_⟩
  change f/4*c^2*volume.real (Metric.ball (0:E3) r)<M
  have he0:f/4*c^2*volume.real (Metric.ball (0:E3) r)= -(k*c^2):=by dsimp[k];ring
  rw[he0];linarith[neg_abs_le M]

/-- The sign threshold is necessary as well as sufficient for the quadratic
full off-shell energy to have any finite lower bound. -/
theorem doubleTrace_bounded_below_iff {s f:ℝ}(hs:0<s)(ht:s<1):
    (∃B:ℝ,∀u:FourierEnergyField,RobinBulkAdmissible s u→B≤robinBulkAction s f u) ↔ 0≤f := by
  constructor
  · rintro ⟨B,hB⟩;by_contra! hn
    obtain ⟨r,_,h⟩:=negative_doubleTrace_unbounded hs ht hn
    obtain ⟨_,u,hu,_,hneg⟩:=h B;exact (hB u hu).not_gt hneg
  · intro hf;refine ⟨0,?_⟩;intro u hu
    have hD:0≤DirichletFormAction s u.trace:=by
      unfold DirichletFormAction;exact div_nonneg (integral_nonneg (fun ξ=>mul_nonneg (spectralWeight_nonneg hs ht ξ) (sq_nonneg _))) (by norm_num)
    have hI:0≤∫ξ:E3,(u.trace ξ)^2:=integral_nonneg (fun ξ=>sq_nonneg _)
    exact add_nonneg (hD.trans (offShell_bulk_principle hs ht hu.1).1) (mul_nonneg (by positivity) hI)

#print axioms negative_doubleTrace_unbounded
#print axioms doubleTrace_bounded_below_iff
end
end AdS4CFT3.Scalar
