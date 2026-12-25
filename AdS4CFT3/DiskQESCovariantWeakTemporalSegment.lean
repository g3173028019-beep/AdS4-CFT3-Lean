import AdS4CFT3.DiskQESCovariantTemporalDirectionalDerivative

/-! # Weak temporal physical gradient segments and one-sided tangent gain

The measured weak representatives of the full feasible periodic
gradient space combine linearly on genuine straight segments.
This proves the real feasible-domain convexity directly, as well
as the physical excess of endpoint loss difference over segment
quotient. That excess is a nonnegative measured function.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem weak_temporal_unweighted_segment (s : ℝ) (u v : DiskEnergyHilbert):
    weakUnweightedR ((1-s) • u+s • v)=ᵐ[diskMeasure]
      (fun x=>(1-s)*weakUnweightedR u x+s*weakUnweightedR v x) ∧
    weakUnweightedA ((1-s) • u+s • v)=ᵐ[diskMeasure]
      fun x=>(1-s)*weakUnweightedA u x+s*weakUnweightedA v x := by
  constructor
  · filter_upwards [Lp.coeFn_add ((1-s) • u 0) (s • v 0),Lp.coeFn_smul (1-s) (u 0),Lp.coeFn_smul s (v 0)] with x C X Y
    unfold weakUnweightedR
    change (((1-s) • u 0+s • v 0:DiskGradientL2) x)/sqrt (radialWeight x.1)=_
    rw [C,Pi.add_apply,X,Y,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  · filter_upwards [Lp.coeFn_add ((1-s) • u 1) (s • v 1),Lp.coeFn_smul (1-s) (u 1),Lp.coeFn_smul s (v 1)] with x C X Y
    unfold weakUnweightedA
    change (((1-s) • u 1+s • v 1:DiskGradientL2) x)/sqrt (angularWeight x.1)=_
    rw [C,Pi.add_apply,X,Y,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring

theorem weak_temporal_spacelike_segment {h : ℝ→ℝ→ℝ} {u v : DiskEnergyHilbert}
    (U : u∈weakTemporalSpacelikeDomain h) (V : v∈weakTemporalSpacelikeDomain h)
    {s : ℝ} (S0 : 0≤s) (S1 : s≤1):
    (1-s) • u+s • v∈weakTemporalSpacelikeDomain h := by
  obtain ⟨R,A⟩:=weak_temporal_unweighted_segment s u v
  change ∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h u x at U
  change ∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h v x at V
  change ∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h ((1-s) • u+s • v) x
  filter_upwards [U,V,R,A,ae_actual_depth] with x X Y Z W T
  unfold weakTemporalDeterminant at X Y ⊢
  rw [Z,W]
  exact temporal_spacelike_segment T _ _ _ S0 S1 X Y

def weakTemporalDirectionalMomentum (h : ℝ→ℝ→ℝ) (u v : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ:=
  temporalDirectionalMomentum x.1 (measuredGraphHeight h x) (measuredGraphR h x) (measuredGraphA h x)
    (weakUnweightedR u x) (weakUnweightedA u x) (weakUnweightedR v x) (weakUnweightedA v x)

def weakTemporalSegmentExcess (h : ℝ→ℝ→ℝ) (u v : DiskEnergyHilbert) (s : ℝ) (x : ℝ×ℝ):ℝ:=
  (weakTemporalLossDensity h v x-weakTemporalLossDensity h u x)-
    (weakTemporalLossDensity h ((1-s) • u+s • v) x-weakTemporalLossDensity h u x)/s

theorem weak_temporal_segment_excess_nonnegative {h : ℝ→ℝ→ℝ} {u v : DiskEnergyHilbert}
    (U : u∈weakTemporalSpacelikeDomain h) (V : v∈weakTemporalSpacelikeDomain h)
    {s : ℝ} (S0 : 0<s) (S1 : s≤1):
    0≤ᵐ[diskMeasure] weakTemporalSegmentExcess h u v s := by
  obtain ⟨R,A⟩:=weak_temporal_unweighted_segment s u v
  change ∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h u x at U
  change ∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h v x at V
  filter_upwards [U,V,R,A,ae_actual_depth] with x X Y Z W T
  unfold weakTemporalSegmentExcess weakTemporalLossDensity
  rw [Z,W]
  exact sub_nonneg.mpr (temporal_direction_loss_quotient_upper T _ _ _ _ _ _ _ X Y S0 S1)

theorem weak_temporal_directional_momentum_aemeasurable {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (u v : DiskEnergyHilbert):
    AEMeasurable (weakTemporalDirectionalMomentum h u v) diskMeasure := by
  have B:Measurable (fun x:ℝ×ℝ=>ang x.1):=by unfold ang;fun_prop
  have Z:Measurable (fun s:ℝ=>redshift s):=by unfold redshift;fun_prop
  have R:=H.measuredR
  have A:=H.measuredA
  have U:=weak_unweighted_radial_measurable u
  have V:=weak_unweighted_angular_measurable u
  have C: AEMeasurable (fun x=>weakUnweightedR v x-weakUnweightedR u x) diskMeasure:=
    (weak_unweighted_radial_measurable v).sub U
  have D: AEMeasurable (fun x=>weakUnweightedA v x-weakUnweightedA u x) diskMeasure:=
    (weak_unweighted_angular_measurable v).sub V
  have J:AEMeasurable (fun x=>minor (measuredGraphR h x) (measuredGraphA h x) (weakUnweightedR u x) (weakUnweightedA u x)) diskMeasure:=(R.mul V).sub (A.mul U)
  have K0:AEMeasurable (fun x=>minor (measuredGraphR h x) (measuredGraphA h x) (weakUnweightedR v x-weakUnweightedR u x)
      (weakUnweightedA v x-weakUnweightedA u x)) diskMeasure:=(R.mul D).sub (A.mul C)
  have E:AEMeasurable (fun x=>temporalBilinear x.1 (measuredGraphR h x) (measuredGraphA h x)
      (weakUnweightedR u x) (weakUnweightedA u x) (weakUnweightedR v x-weakUnweightedR u x) (weakUnweightedA v x-weakUnweightedA u x)) diskMeasure:=
    (((B.aemeasurable.mul U).mul C).add ((V.mul D).div B.aemeasurable)).add (J.mul K0)
  have α:AEMeasurable (fun x:ℝ×ℝ=>redshift (measuredGraphHeight h x)) diskMeasure:=Z.comp_aemeasurable H.measuredHeight.aemeasurable
  unfold weakTemporalDirectionalMomentum temporalDirectionalMomentum
  exact (α.mul E).div ((measurable_fst.aemeasurable.pow_const (2:ℕ)).mul
    (continuous_sqrt.measurable.comp_aemeasurable (weak_temporal_determinant_aemeasurable H u)))

#print axioms weak_temporal_spacelike_segment
#print axioms weak_temporal_segment_excess_nonnegative
end AdS4CFT3.DiskQES.Covariant
