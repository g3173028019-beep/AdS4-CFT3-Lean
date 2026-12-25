import AdS4CFT3.TwistedVacuumLower
/-! # Sharp Yang–Yang asymptotic of the genuine all-rank ABJM Bethe vacuum
This matches upper and lower on the actual isolated k=1 chamber vacuum,
not on an inserted curve. The finite Fourier/dilogarithmic forces are not
replaced by a local density in either inequality. It is the half-normalized
real Bethe potential; the handle eigenvalue is a different observable. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
theorem width_small {ε:ℝ}(ep:0<ε):∃M:ℕ,0<M ∧ binWidth M*(Real.pi/4)<ε:=by
  have h:Tendsto (fun M:ℕ=>binWidth M*(Real.pi/4)) atTop (𝓝 0):=by
    simpa [binWidth] using ((tendsto_const_nhds (x:=2*AdS4CFT3.TwistedContinuumCertificate.L)).div_atTop tendsto_natCast_atTop_atTop).mul_const (Real.pi/4)
  exact ((eventually_gt_atTop (0:ℕ)).and (h.eventually_lt_const ep)).exists
theorem true_mesh_eventually {M:ℕ}(hM:0<M){ε:ℝ}(ep:0<ε):
    ∀ᶠ N:ℕ in atTop,∀w:Point N,State 1 w→ optimalValue+sampledLoss hM w+exteriorLoss w≤vacValue w+binWidth M*(Real.pi/4)+ε:=by
  have hp:0<ε/2:=by positivity
  have kt:Tendsto (fun T:ℝ=>(M:ℝ)*(tailErr T/(2*binWidth M))) atTop (𝓝 0):=by
    simpa using (tailErr_limit.div_const (2*binWidth M)).const_mul (M:ℝ)
  obtain ⟨T,tp,tb⟩:=((eventually_gt_atTop (0:ℝ)).and (kt.eventually_lt_const hp)).exists
  have hn:Tendsto (fun N:ℕ=>(T/Real.sqrt N)*chartCost M) atTop (𝓝 0):=by
    simpa [scaleN,div_eq_mul_inv] using (((tendsto_nhdsWithin_iff.1 scaleN_limit).1.const_mul T).mul_const (chartCost M))
  filter_upwards [eventually_gt_atTop (0:ℕ),hn.eventually_lt_const hp] with N np sz
  intro w S;have f:=sharp_finite_lower S np hM tp;change (T/Real.sqrt N)*chartCost M<ε/2 at sz
  change (M:ℝ)*(tailErr T/(2*binWidth M))<ε/2 at tb;linarith
theorem sharp_lower_eventually {ε:ℝ}(ep:0<ε):∀ᶠ N:ℕ in atTop,∀w:Point N,State 1 w→ optimalValue-ε≤vacValue w:=by
  have hp:0<ε/2:=by positivity
  obtain ⟨M,mp,mb⟩:=width_small hp
  filter_upwards [true_mesh_eventually mp hp] with N yy
  intro w S;linarith [yy w S,sampledLoss_nonneg mp w,exteriorLoss_nonneg w]
theorem actual_value_limit (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N)):
    Tendsto (fun N=>vacValue (w N)) atTop (𝓝 optimalValue):=by
  rw [Metric.tendsto_nhds];intro ε ep;have hp:0<ε/2:=by positivity
  filter_upwards [sharp_lower_eventually hp,sharp_upper_eventually hp] with N lo hi
  rw [Real.dist_eq,abs_lt];constructor <;>linarith [lo (w N) (S N),hi (w N) (S N)]
theorem actual_exterior_loss_limit (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N)):
    Tendsto (fun N=>exteriorLoss (w N)) atTop (𝓝 0):=by
  rw [Metric.tendsto_nhds];intro ε ep;have hp:0<ε/3:=by positivity
  obtain ⟨M,mp,mb⟩:=width_small hp
  filter_upwards [true_mesh_eventually mp hp,sharp_upper_eventually hp] with N cmp hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (exteriorLoss_nonneg _)];linarith [cmp (w N) (S N),hi (w N) (S N),sampledLoss_nonneg mp (w N)]
def genuineVacuum (N:ℕ):Point N:=Classical.choose (every_stage N ⟨1,zero_le_one,le_rfl⟩)
theorem genuineVacuum_state (N:ℕ):State 1 (genuineVacuum N):=Classical.choose_spec (every_stage N ⟨1,zero_le_one,le_rfl⟩)
theorem genuine_yang_yang_limit:Tendsto (fun N=>yangYang (rpart (genuineVacuum N)) (apart (genuineVacuum N))/((N:ℝ)*Real.sqrt N)) atTop (𝓝 (Real.pi^2/(6*Real.sqrt 2))):=actual_value_limit genuineVacuum genuineVacuum_state
#print axioms genuine_yang_yang_limit
#print axioms actual_exterior_loss_limit
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

