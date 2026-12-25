import AdS4CFT3.DiskQESCovariantTemporalSpacelikeScaleGain

/-! # Actual nonlinear scale work at a strictly spacelike temporal gradient

Moving the temporal gradient toward zero, the exact relative
loss decrease divided by the scale variation has the genuine
positive limit α Q(v)/(t²√D). This is the temporal conjugate
momentum pairing with its own gradient, including the full
nonlinear denominator. It is not globally bounded as the
spacelike gap closes, and its integrated finiteness must
come from actual optimality rather than assuming uniform gap.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

theorem temporal_scale_loss_quotient_rationalized {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b : ℝ) (D : 0<determinant t h p q a b) {s : ℝ} (S0 : 0<s) (S1 : s≤1):
    (temporalPhysicalLoss t h p q a b-temporalPhysicalLoss t h p q ((1-s)*a) ((1-s)*b))/s=
      redshift h*(2-s)*temporalQuadratic t p q a b/
       (t^2*(sqrt (determinant t h p q ((1-s)*a) ((1-s)*b))+sqrt (determinant t h p q a b))) := by
  let x:=determinant t h p q a b
  let y:=determinant t h p q ((1-s)*a) ((1-s)*b)
  have X:0<x:=D
  have Y:0<y:=X.trans_le (temporal_scaled_determinant_increases T h p q a b S0.le S1)
  have E:y=x+redshift h*(2*s-s^2)*temporalQuadratic t p q a b:=temporal_scaled_determinant t h p q a b s
  have N:0<sqrt y+sqrt x:=add_pos (sqrt_pos.mpr Y) (sqrt_pos.mpr X)
  unfold temporalPhysicalLoss
  rw [←sub_div]
  change ((sqrt (spatialGramFactor t p q)-sqrt x)-(sqrt (spatialGramFactor t p q)-sqrt y))/t^2/s=
    redshift h*(2-s)*temporalQuadratic t p q a b/(t^2*(sqrt y+sqrt x))
  field_simp [T.1.ne',S0.ne',N.ne']
  nlinarith only [sq_sqrt X.le,sq_sqrt Y.le,E]

set_option maxHeartbeats 500000 in
theorem temporal_scale_loss_quotient_limit {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b : ℝ) (D : 0<determinant t h p q a b):
    Tendsto (fun s=>(temporalPhysicalLoss t h p q a b-temporalPhysicalLoss t h p q ((1-s)*a) ((1-s)*b))/s)
      (𝓝[>] (0:ℝ)) (𝓝 (redshift h*temporalQuadratic t p q a b/(t^2*sqrt (determinant t h p q a b)))) := by
  let f:=fun s:ℝ=>redshift h*(2-s)*temporalQuadratic t p q a b/
    (t^2*(sqrt (determinant t h p q ((1-s)*a) ((1-s)*b))+sqrt (determinant t h p q a b)))
  have E:0<sqrt (determinant t h p q a b):=sqrt_pos.mpr D
  have N: t^2*(sqrt (determinant t h p q ((1-0)*a) ((1-0)*b))+sqrt (determinant t h p q a b))≠0:=by
    simp only [sub_zero,one_mul]
    exact (mul_pos (sq_pos_of_pos T.1) (add_pos E E)).ne'
  have Z:Continuous (fun s:ℝ=>determinant t h p q ((1-s)*a) ((1-s)*b)):=by
    simp_rw [temporal_scaled_determinant]
    fun_prop
  have J:Continuous (fun s:ℝ=>t^2*(sqrt (determinant t h p q ((1-s)*a) ((1-s)*b))+sqrt (determinant t h p q a b))):=
    continuous_const.mul ((continuous_sqrt.comp Z).add continuous_const)
  have I:Continuous (fun s:ℝ=>redshift h*(2-s)*temporalQuadratic t p q a b):=by fun_prop
  have C:ContinuousAt f 0:=I.continuousAt.div J.continuousAt N
  have A:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)):=C.tendsto.mono_left nhdsWithin_le_nhds
  have B:f 0=redshift h*temporalQuadratic t p q a b/(t^2*sqrt (determinant t h p q a b)):=by
    unfold f
    simp only [sub_zero,one_mul]
    field_simp [T.1.ne',E.ne'] <;> ring
  rw [B] at A
  apply A.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s S
  exact (temporal_scale_loss_quotient_rationalized T h p q a b D S.1 S.2.le).symm

#print axioms temporal_scale_loss_quotient_limit
end AdS4CFT3.DiskQES.Covariant
