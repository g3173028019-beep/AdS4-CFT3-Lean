import AdS4CFT3.AnnularHRTRegulatedTemplates
import AdS4CFT3.AnnularRTMutualInformation

/-!
# Static AdS₄ graph-maximin and the two-disk CFT observable

A non-rotational competitor class may be added to the explicit physical
templates whenever its actual projected sheets have the measured
regular polar covering. Equality of its entire projected mass set with
some precomputed spectrum is *not* a hypothesis. The regulator-matched
templates supply the upper inequality, the coarea construction the
lower, and the static graph attains the supremum. This yields the vacuum
CFT₃ mutual information including the nonanalytic topology transition.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.AnnularHRT
open AdS4CFT3.AnnularRT

def PolarExtension (r R δ : ℝ) (C : Set ChartedSheet) : Prop :=
  circularTemplates r R δ⊆C ∧ ∀S∈C,PolarCovers (circularRim r δ) (circularRim R δ) S.spatialArea

theorem circular_family_extension (r R δ : ℝ) : PolarExtension r R δ (circularTemplates r R δ) :=
  ⟨Subset.rfl,fun _ H=>template_has_geometric_certificate H⟩

theorem graph_value_trapped {r R δ : ℝ} {C : Set ChartedSheet} (E : PolarExtension r R δ C)
    {S : ChartedSheet} (V : S∈circularTemplates r R δ) (τ : ℝ) :
    regulatedInfimum r R δ≤graphMaximin C (cutoffRims r R δ) τ ∧
      graphMaximin C (cutoffRims r R δ) τ≤S.spatialArea := by
  have mem := E.1 V
  rw [covariant_graph_maximin (show C.Nonempty from ⟨S,mem⟩)]
  constructor
  · apply le_csInf (show (spatialValues C).Nonempty from ⟨S.spatialArea,S,mem,rfl⟩)
    rintro _ ⟨X,H,rfl⟩; exact csInf_le (actual_infimum_bdd r R δ) (E.2 X H)
  · apply csInf_le (show BddBelow (spatialValues C) from ⟨0,fun _ ⟨X,_,e⟩=>e ▸ X.spatial_nonneg⟩)
    exact ⟨S,mem,rfl⟩

theorem physical_graph_maximin_limit {r R : ℝ} (rp : 0<r) (sep : r<R) (C : ℝ→Set ChartedSheet) (τ : ℝ)
    (E : ∀ᶠ δ in 𝓝[>] (0:ℝ),PolarExtension r R δ (C δ)) :
    Tendsto (fun δ=>graphMaximin (C δ) (cutoffRims r R δ) τ/(2*π)-(r+R)/δ)
      (𝓝[>] (0:ℝ)) (𝓝 (2*optimizedHalf (boundaryWidth r R))) := by
  obtain ⟨f,upper,lim⟩ := optimal_template_family rp sep
  have J : ∀ᶠ δ in 𝓝[>] (0:ℝ),regulatedInfimum r R δ≤graphMaximin (C δ) (cutoffRims r R δ) τ ∧
      graphMaximin (C δ) (cutoffRims r R δ) τ≤2*π*f δ := by
    filter_upwards [upper,E] with δ ⟨S,Q,A⟩ X
    simpa only [←A] using graph_value_trapped X Q τ
  have den : (0:ℝ)<2*π := by positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (sharp_regulated_infimum_limit rp sep) lim
  · filter_upwards [J] with δ h; exact sub_le_sub_right (div_le_div_of_nonneg_right h.1 den.le) _
  · filter_upwards [J] with δ h
    apply sub_le_sub_right; apply (div_le_iff₀ den).mpr; simpa only [mul_comm (f δ)] using h.2

theorem concrete_template_maximin {r R : ℝ} (rp : 0<r) (sep : r<R) (τ : ℝ) :
    Tendsto (fun δ=>graphMaximin (circularTemplates r R δ) (cutoffRims r R δ) τ/(2*π)-(r+R)/δ)
      (𝓝[>] (0:ℝ)) (𝓝 (2*optimizedHalf (boundaryWidth r R))) :=
  physical_graph_maximin_limit rp sep _ _ (Eventually.of_forall (fun _=>circular_family_extension _ _ _))

def regulatedGraphMutual (C : ℝ→Set ChartedSheet) (L G r R τ δ : ℝ) :=
  L^2/(4*G)*(2*π*fixedDisconnected r R δ-graphMaximin (C δ) (cutoffRims r R δ) τ)

theorem graph_mutual_converges {r R : ℝ} (rp : 0<r) (sep : r<R) (C : ℝ→Set ChartedSheet) (L G τ : ℝ)
    (E : ∀ᶠ δ in 𝓝[>] (0:ℝ),PolarExtension r R δ (C δ)) :
    Tendsto (regulatedGraphMutual C L G r R τ) (𝓝[>] (0:ℝ)) (𝓝 (diskMutual L G (boundaryWidth r R))) := by
  have cap := two_cap_fixed_round_limit rp (rp.trans sep)
  have J := ((cap.sub (physical_graph_maximin_limit rp sep C τ E)).const_mul (2*π*L^2/(4*G)))
  have M : 2*π*L^2/(4*G)*(-2-2*optimizedHalf (boundaryWidth r R))=diskMutual L G (boundaryWidth r R) := by
    unfold diskMutual rtScale; ring
  rw [M] at J; apply J.congr; intro δ
  change 2*π*L^2/(4*G)*(fixedDisconnected r R δ-(r+R)/δ-(graphMaximin (C δ) (cutoffRims r R δ) τ/(2*π)-(r+R)/δ))=_
  unfold regulatedGraphMutual
  field_simp [pi_ne_zero]; ring

#print axioms physical_graph_maximin_limit
#print axioms graph_mutual_converges
end AdS4CFT3.AnnularHRT
