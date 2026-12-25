import AdS4CFT3.DiskQESCovariantTemporalDualNormIntegrable

/-! # True one-sided temporal variational derivative towards any feasible normal

A strictly spacelike temporal jet can move along the straight
segment to any other causal temporal jet. The exact square-root
loss has the finite one-sided quotient limit given by the
physical temporal momentum paired with the difference jet.
Every such difference quotient lies below the endpoint loss
difference, by actual convexity. This common integrable upper
bound is key to passing to the variational inequality without
a uniform pointwise causal gap.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

theorem temporal_direction_determinant_exact (t h p q a b c d s : ℝ):
    determinant t h p q ((1-s)*a+s*c) ((1-s)*b+s*d)=
      determinant t h p q a b-redshift h*(2*s*temporalBilinear t p q a b (c-a) (d-b)+
        s^2*temporalQuadratic t p q (c-a) (d-b)) := by
  unfold determinant temporalBilinear temporalQuadratic K minor
  ring

def temporalDirectionalMomentum (t h p q a b c d : ℝ):ℝ:=
  redshift h*temporalBilinear t p q a b (c-a) (d-b)/(t^2*sqrt (determinant t h p q a b))

theorem temporal_direction_loss_quotient_exact {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b c d : ℝ) (A : 0<determinant t h p q a b) (B : 0≤determinant t h p q c d)
    {s : ℝ} (S0 : 0<s) (S1 : s≤1):
    (temporalPhysicalLoss t h p q ((1-s)*a+s*c) ((1-s)*b+s*d)-temporalPhysicalLoss t h p q a b)/s=
      redshift h*(2*temporalBilinear t p q a b (c-a) (d-b)+s*temporalQuadratic t p q (c-a) (d-b))/
        (t^2*(sqrt (determinant t h p q a b)+sqrt (determinant t h p q ((1-s)*a+s*c) ((1-s)*b+s*d)))) := by
  let x:=determinant t h p q a b
  let y:=determinant t h p q ((1-s)*a+s*c) ((1-s)*b+s*d)
  have X:0<x:=A
  have Y:0≤y:=temporal_spacelike_segment T h p q S0.le S1 A.le B
  have E:y=x-redshift h*(2*s*temporalBilinear t p q a b (c-a) (d-b)+
        s^2*temporalQuadratic t p q (c-a) (d-b)):=temporal_direction_determinant_exact t h p q a b c d s
  have N:0<sqrt x+sqrt y:=add_pos_of_pos_of_nonneg (sqrt_pos.mpr X) (sqrt_nonneg _)
  unfold temporalPhysicalLoss
  rw [←sub_div]
  change ((sqrt (spatialGramFactor t p q)-sqrt y)-(sqrt (spatialGramFactor t p q)-sqrt x))/t^2/s=
    redshift h*(2*temporalBilinear t p q a b (c-a) (d-b)+s*temporalQuadratic t p q (c-a) (d-b))/(t^2*(sqrt x+sqrt y))
  field_simp [T.1.ne',S0.ne',N.ne']
  nlinarith only [sq_sqrt X.le,sq_sqrt Y,E]

set_option maxHeartbeats 500000 in
theorem temporal_direction_loss_quotient_limit {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b c d : ℝ) (A : 0<determinant t h p q a b) (B : 0≤determinant t h p q c d):
    Tendsto (fun s=>(temporalPhysicalLoss t h p q ((1-s)*a+s*c) ((1-s)*b+s*d)-temporalPhysicalLoss t h p q a b)/s)
      (𝓝[>] (0:ℝ)) (𝓝 (temporalDirectionalMomentum t h p q a b c d)) := by
  let x:=determinant t h p q a b
  let y:=fun s:ℝ=>determinant t h p q ((1-s)*a+s*c) ((1-s)*b+s*d)
  let f:=fun s:ℝ=>redshift h*(2*temporalBilinear t p q a b (c-a) (d-b)+s*temporalQuadratic t p q (c-a) (d-b))/
    (t^2*(sqrt x+sqrt (y s)))
  have Z:Continuous y:=by
    unfold y
    simp_rw [temporal_direction_determinant_exact]
    fun_prop
  have J:Continuous (fun s:ℝ=>t^2*(sqrt x+sqrt (y s))):=
    continuous_const.mul (continuous_const.add (continuous_sqrt.comp Z))
  have I:Continuous (fun s:ℝ=>redshift h*(2*temporalBilinear t p q a b (c-a) (d-b)+s*temporalQuadratic t p q (c-a) (d-b))):=by fun_prop
  have E:0<sqrt x:=sqrt_pos.mpr A
  have N:t^2*(sqrt x+sqrt (y 0))≠0:=by
    unfold y
    simp only [sub_zero,one_mul,zero_mul,add_zero]
    exact (mul_pos (sq_pos_of_pos T.1) (add_pos E E)).ne'
  have C:ContinuousAt f 0:=I.continuousAt.div J.continuousAt N
  have L:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)):=C.tendsto.mono_left nhdsWithin_le_nhds
  have B0:f 0=temporalDirectionalMomentum t h p q a b c d:=by
    unfold f y temporalDirectionalMomentum
    simp only [sub_zero,one_mul,zero_mul,add_zero]
    change redshift h*(2*temporalBilinear t p q a b (c-a) (d-b))/(t^2*(sqrt x+sqrt x))=_
    field_simp [T.1.ne',E.ne'] <;> ring
  rw [B0] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s S
  exact (temporal_direction_loss_quotient_exact T h p q a b c d A B S.1 S.2.le).symm

theorem temporal_direction_loss_quotient_upper {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b c d : ℝ) (A : 0≤determinant t h p q a b) (B : 0≤determinant t h p q c d)
    {s : ℝ} (S0 : 0<s) (S1 : s≤1):
    (temporalPhysicalLoss t h p q ((1-s)*a+s*c) ((1-s)*b+s*d)-temporalPhysicalLoss t h p q a b)/s≤
      temporalPhysicalLoss t h p q c d-temporalPhysicalLoss t h p q a b := by
  have D:(1-s)*determinant t h p q a b+s*determinant t h p q c d≤
      determinant t h p q ((1-s)*a+s*c) ((1-s)*b+s*d):=by
    rw [temporal_determinant_segment_identity]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (temporal_redshift_positive h).le
      (mul_nonneg S0.le (sub_nonneg.mpr S1))) (temporal_quadratic_nonneg T _ _ _ _))
  have L:=(sqrt_temporal_segment_jensen A B S0.le S1).trans (sqrt_le_sqrt D)
  have C:=div_le_div_of_nonneg_right L (sq_nonneg t)
  apply (div_le_iff₀ S0).mpr
  unfold temporalPhysicalLoss
  rw [add_div,mul_div_assoc,mul_div_assoc] at C
  simp only [sub_div]
  nlinarith only [C]

#print axioms temporal_direction_loss_quotient_limit
#print axioms temporal_direction_loss_quotient_upper
end AdS4CFT3.DiskQES.Covariant
