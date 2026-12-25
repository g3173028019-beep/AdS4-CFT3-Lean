import AdS4CFT3.DiskQESAngularCompatibleCompactSlopes
import AdS4CFT3.DiskQESAngularFinitePhysicalGraph

/-!
# Actual finite physical graph reconstructed from compatible compact inverse slopes
For compact compatible radial/angular slopes, the
constructed original graph has its true measured first
derivatives. A solution-specific scaled-slope bound
on those slopes gives finite weighted physical energy
because their support stays away from the two degenerate
physical endpoints. The actual graph is zero near the
vacuum rim, finite and angular-independent at the axis,
and has the required actual cubic conformal trace.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

theorem compact_compatible_graph_measured_R {a b : ℝ} {R A : ℝ→ℝ→ℝ}
    (S : CompatibleCompactPhysicalSlopes a b R A):
    measuredGraphR (compactCompatibleSlopeGraph a R)=fun x=>R x.1 x.2 :=
  funext fun x=>(compact_compatible_graph_radial_derivative S x.1 x.2).deriv

theorem compact_compatible_graph_measured_A {a b : ℝ} {R A : ℝ→ℝ→ℝ}
    (S : CompatibleCompactPhysicalSlopes a b R A):
    measuredGraphA (compactCompatibleSlopeGraph a R)=fun x=>A x.1 x.2 :=
  funext fun x=>(compact_compatible_graph_angular_derivative S x.1 x.2).deriv

theorem compact_compatible_graph_uniform_cubic {a b : ℝ} {R A : ℝ→ℝ→ℝ}
    (S : CompatibleCompactPhysicalSlopes a b R A):
    ∃C≥0,∀t∈Icc (0:ℝ) 1,∀φ,|compactCompatibleSlopeGraph a R t φ|≤C*t^3 := by
  obtain ⟨C,C0,B⟩:=S.radialBound
  have A0:0<a^3:=pow_pos S.rimPos _
  refine ⟨C/a^3,div_nonneg C0 A0.le,?_⟩
  intro t T φ
  by_cases U:t≤a
  · rw [compact_compatible_graph_below_rim S U φ,abs_zero]
    exact mul_nonneg (div_nonneg C0 A0.le) (pow_nonneg T.1 _)
  · have U0:a≤t:=(lt_of_not_ge U).le
    have J:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=t) (C:=C)
      (f:=fun s=>R s φ) (fun s _=>B s φ)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr U0)] at J
    have E:t-a≤1:=by linarith only [T.2,S.rimPos]
    have L:=J.trans ((mul_le_mul_of_nonneg_left E C0).trans_eq (mul_one _))
    calc
      |compactCompatibleSlopeGraph a R t φ|≤C:=L
      _=(C/a^3)*a^3:=by field_simp [A0.ne',S.rimPos.ne']
      _≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ S.rimPos.le U0 3) (div_nonneg C0 A0.le)

theorem compact_compatible_graph_weighted_energy_pointwise {a b : ℝ} {R A : ℝ→ℝ→ℝ}
    (S : CompatibleCompactPhysicalSlopes a b R A)
    (B : ∀t∈Ioo (0:ℝ) 1,∀φ,t^2*(radialWeight t*(R t φ)^2+angularWeight t*(A t φ)^2)≤1)
    {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    fullQuad (measuredGraphR (compactCompatibleSlopeGraph a R)) (measuredGraphA (compactCompatibleSlopeGraph a R)) x≤
      1/(2*a^2) := by
  unfold fullQuad quadratic
  rw [compact_compatible_graph_measured_R S,compact_compatible_graph_measured_A S]
  change (radialWeight x.1*(R x.1 x.2)^2+angularWeight x.1*(A x.1 x.2)^2)/2≤1/(2*a^2)
  by_cases U:x.1∈Ioo a b
  · have Q:0<a^2:=sq_pos_of_pos S.rimPos
    have N:0≤radialWeight x.1*(R x.1 x.2)^2+angularWeight x.1*(A x.1 x.2)^2:=
      add_nonneg (mul_nonneg ((div_pos (ang_pos X) (sq_pos_of_pos X.1)).le) (sq_nonneg _))
        (mul_nonneg (one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le (sq_nonneg _))
    have D:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ S.rimPos.le U.1.le 2) N
    apply (le_div_iff₀ (mul_pos (by norm_num) Q)).mpr
    nlinarith only [D,B x.1 X x.2]
  · rw [S.radialSupport x.1 U x.2,S.angularSupport x.1 U x.2]
    norm_num
    positivity

theorem compact_compatible_graph_physical {a b : ℝ} {R A : ℝ→ℝ→ℝ}
    (S : CompatibleCompactPhysicalSlopes a b R A)
    (B : ∀t∈Ioo (0:ℝ) 1,∀φ,t^2*(radialWeight t*(R t φ)^2+angularWeight t*(A t φ)^2)≤1):
    PhysicalFiniteGraph (compactCompatibleSlopeGraph a R) := by
  have MR:Measurable (measuredGraphR (compactCompatibleSlopeGraph a R)):=by
    rw [compact_compatible_graph_measured_R S]
    exact S.radialContinuous.measurable
  have MA:Measurable (measuredGraphA (compactCompatibleSlopeGraph a R)):=by
    rw [compact_compatible_graph_measured_A S]
    exact S.angularContinuous.measurable
  refine ⟨compact_compatible_graph_jets S,(compact_compatible_graph_continuous S).measurable,MR.aemeasurable,MA.aemeasurable,?_,
    compact_compatible_graph_uniform_cubic S⟩
  apply (integrable_const (1/(2*a^2):ℝ)).mono'
  · have R0:Measurable (fun x:ℝ×ℝ=>radialWeight x.1):=by unfold radialWeight ang;fun_prop
    have A0:Measurable (fun x:ℝ×ℝ=>angularWeight x.1):=by unfold angularWeight ang;fun_prop
    exact (((R0.mul (MR.pow_const 2)).add (A0.mul (MA.pow_const 2))).div_const 2).aestronglyMeasurable
  · filter_upwards [ae_actual_depth] with x X
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤fullQuad (measuredGraphR _) (measuredGraphA _) x from
      quadratic_nonneg (Ioo_subset_Icc_self X) _ _)]
    exact compact_compatible_graph_weighted_energy_pointwise S B X

#print axioms compact_compatible_graph_physical
end AdS4CFT3.DiskQES.Angular
