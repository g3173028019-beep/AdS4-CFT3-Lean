import AdS4CFT3.HydroElectricRNShearUVPhysicalDirichlet
import AdS4CFT3.HydroElectricRNShearUVSoftMinimum
/-!
# Physical RN Dirichlet action at every strictly positive Euclidean k

The previous smooth-tip proof only requires the high-frequency range
of the UV expansion. Here the remaining soft horizon range is covered
without extending a divergent derivative across the tip: continuous
ingoing amplitudes and canonical momenta vanish, and closing a soft
profile costs arbitrarily little action.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

theorem soft_tip {a k:ℝ} (hot:a<3) (kp:0<k):
    Tendsto (compactField hot k) (𝓝[<](1:ℝ)) (𝓝 0) ∧
    Tendsto (compactP hot k) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have D:=factor_limit hot kp
  have A:Tendsto (realEF hot k) (𝓝[>](1:ℝ)) (𝓝 1):=by
    change Tendsto (fun r=>(actualEF hot k r).re) _ _
    simpa only [Function.comp_def,Complex.one_re] using Complex.continuous_re.continuousAt.tendsto.comp (normalized_ingoing hot kp).1
  have H:=D.mul A;rw [zero_mul] at H
  have P:=(momentum_ratio_limit hot kp).mul D;rw [mul_zero] at P
  have Z:Tendsto (waveP hot k) (𝓝[>](1:ℝ)) (𝓝 0):=P.congr'
    (.of_forall (fun r=>div_mul_cancel₀ _ (show dampingFactor a k r≠0 from (Real.exp_pos _).ne')))
  constructor
  · apply (H.comp inverse_horizon).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    change dampingFactor a k (1/x)*realEF hot k (1/x)=cap (wave hot k) x
    rw [inside_cap hx,actual_amplitude]
  · have L:=Z.neg.comp inverse_horizon;rw [neg_zero] at L
    apply L.congr';filter_upwards [self_mem_nhdsWithin] with x hx
    change -(waveP hot k (1/x))=cap (fun r=> -waveP hot k r) x
    rw [inside_cap hx]

def softNormalized {a k δ:ℝ} (hot:a<3) (kp:0<k) (dp:0<δ) (dh:δ<1):InteriorStationary a k δ:=by
  let S:=compactField hot k δ
  have ok:S≠0:=by change cap _ δ≠0;rw [inside_cap dh];exact (no_nodes hot kp (inverse_domain dp dh)).2.1
  have Y:ContinuousOn (compactField hot k) (Ico δ 1):=
    fun x h=>(compact_system hot kp (dp.trans_le h.1) h.2).1.continuousAt.continuousWithinAt
  have P:ContinuousOn (compactP hot k) (Ico δ 1):=
    fun x h=>(compact_system hot kp (dp.trans_le h.1) h.2).2.1.continuousAt.continuousWithinAt
  have F:ContinuousOn (Tensor.black a) (Ico δ 1):=(native_continuity a k).1.continuousOn
  have X:ContinuousOn (fun x:ℝ=>x^2) (Ico δ 1):=continuousOn_id.pow 2
  have fp (x:ℝ) (h:x∈Ico δ 1):0<Tensor.black a x:=Tensor.black_positive hot ⟨(dp.trans_le h.1).le,h.2⟩
  have D:ContinuousOn (compactD hot k) (Ico δ 1):=by
    apply ((P.mul X).div F (fun x h=>(fp x h).ne')).congr
    intro x h;change compactD hot k x=compactP hot k x*x^2/Tensor.black a x
    rw [(compact_system hot kp (dp.trans_le h.1) h.2).2.2.1];field_simp [(dp.trans_le h.1).ne',(fp x h).ne']
  have Q:ContinuousOn (compactQ hot k) (Ico δ 1):=by
    apply ((continuousOn_const.mul Y).div (F.mul X) (fun x h=>mul_ne_zero (fp x h).ne' (pow_ne_zero 2 (dp.trans_le h.1).ne'))).congr
    exact fun x h=>(compact_system hot kp (dp.trans_le h.1) h.2).2.2.2
  have A:=soft_tip hot kp
  refine ⟨fun z=>compactField hot k z/S,fun z=>compactD hot k z/S,
    fun z=>compactP hot k z/S,fun z=>compactQ hot k z/S,
    Y.div_const S,D.div_const S,P.div_const S,Q.div_const S,?_,?_,?_,?_,div_self ok,?_,?_⟩
  · intro x h;exact (compact_system hot kp (dp.trans h.1) h.2).1.div_const S
  · intro x h;exact (compact_system hot kp (dp.trans h.1) h.2).2.1.div_const S
  · intro x h;rw [(compact_system hot kp (dp.trans_le h.1) h.2).2.2.1];ring
  · intro x h;rw [(compact_system hot kp (dp.trans_le h.1) h.2).2.2.2];ring
  · simpa only [zero_div] using A.1.div_const S
  · simpa only [zero_div] using A.2.div_const S

theorem every_positive_cutoff {a k δ:ℝ} (an:0≤a) (hot:a<3) (kp:0<k) (dp:0<δ) (db:δ≤b):
    action a k δ 1=dirichletToNeumann hot k δ:=by
  have dh:δ<1:=db.trans_lt (by norm_num [b]:b<1)
  have H:=soft_classical_dirichlet an hot kp dp db (softNormalized hot kp dp dh)
  change action a k δ 1= -(compactP hot k δ/compactField hot k δ) at H
  rw [H];unfold compactP compactField dirichletToNeumann;rw [inside_cap dh,inside_cap dh];ring

theorem physical_continuum {a k:ℝ} (an:0≤a) (hot:a<3) (kp:0<k):
    Tendsto (physicalSubtracted hot k) (𝓝[>](0:ℝ)) (𝓝 (boundaryValue a k)):=by
  apply (unit_source_limit an hot kp).congr'
  filter_upwards [Ioo_mem_nhdsGT (show 0<b by norm_num [b])] with δ h
  unfold unitSubtraction physicalSubtracted;rw [every_positive_cutoff an hot kp h.1 h.2.le]

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
