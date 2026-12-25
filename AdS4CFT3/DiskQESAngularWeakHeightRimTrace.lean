import AdS4CFT3.DiskQESAngularWeakHeightRimAnchoring

/-!
# Explicit vanishing averaged UV height trace in the weak correction space

The actual L² mass of the complete weak physical height on
its physical rim strip is bounded by δ[−log(1−δ)] times
its finite weighted gradient norm squared. Dividing by
strip width and taking δ→0 therefore gives a true vanishing
averaged squared boundary trace. This is a weaker physical
anchor than pointwise cubic UV falloff; neither smooth
regularity nor the latter is assumed here.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular

def weakPhysicalHeightRimMean (w : DiskGradientL2) (δ : ℝ) :=
  if D:δ≤1 then ‖restrictPhysicalHeightToRim D w‖^2/δ else 0

theorem reconstructed_height_averaged_trace_zero {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    {u : DiskEnergyHilbert} (U : u∈physicalGradientClosure):
    Tendsto (weakPhysicalHeightRimMean (physicalClosureHeight H U)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have A:ContinuousAt (fun δ:ℝ=> -log (1-δ)) 0:=by
    have P:ContinuousAt (fun δ:ℝ=>1-δ) 0:=by fun_prop
    exact (P.log (by norm_num)).neg
  have B:Tendsto (fun δ:ℝ=> -log (1-δ)*‖u‖^2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have L0:Tendsto (fun δ:ℝ=> -log (1-δ)) (𝓝[>] (0:ℝ)) (𝓝 (-log (1-0))):=A.tendsto.mono_left nhdsWithin_le_nhds
    have L:=L0.mul_const (‖u‖^2)
    simpa only [sub_zero,log_one,neg_zero,zero_mul] using L
  apply squeeze_zero' _ _ B
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with δ D
    unfold weakPhysicalHeightRimMean;rw [dif_pos D.2.le];exact div_nonneg (sq_nonneg _) D.1.le
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with δ D
    unfold weakPhysicalHeightRimMean;rw [dif_pos D.2.le]
    apply (div_le_iff₀ D.1).mpr
    exact (reconstructed_height_averaged_rim_bound H U D.1 D.2).trans_eq (by ring)

#print axioms reconstructed_height_averaged_trace_zero
end AdS4CFT3.DiskQES.Angular
