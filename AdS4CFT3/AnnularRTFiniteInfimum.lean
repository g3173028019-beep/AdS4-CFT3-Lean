import AdS4CFT3.AnnularRTActualPlateauValue

/-!
# Taking the infimum *before* removing the fixed circular regulator

The least finite part over already convergent families does not itself
give the limit of the finite-cutoff infima. Compactness of minimizing
surfaces is not needed: a moving-width lower bound applies at each δ;
one explicit regulator-matched upper family has the very same limit.
Thus minimizing sequences whose shape changes arbitrarily with δ cannot
lower the renormalized value by a nonuniform escape.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def fixedRawAreas (r R δ : ℝ) : Set ℝ := {v | PolarCovers (circularRim r δ) (circularRim R δ) v}
def regulatedInfimum (r R δ : ℝ) := sInf (fixedRawAreas r R δ)

theorem polar_cover_nonnegative {p q : FiberEnd} {v : ℝ} (H : PolarCovers p q v) : 0≤v := by
  rcases H with ⟨_,m,rfl⟩|⟨m,rfl⟩
  · exact add_nonneg (Finset.sum_nonneg (fun i _=>(m.chart i).original_nonneg)) m.critical_nonneg
  · exact add_nonneg (tsum_nonneg (fun i=>(m.chart i).original_nonneg)) m.critical_nonneg

theorem actual_infimum_bdd (r R δ : ℝ) : BddBelow (fixedRawAreas r R δ) :=
  ⟨0,fun _ H=>polar_cover_nonnegative H⟩

theorem fixed_raw_nonempty {r R δ : ℝ} (rp : 0<r) (Rp : 0<R) (D : 0<δ) : (fixedRawAreas r R δ).Nonempty := by
  obtain ⟨m,e⟩ := disconnected_has_fixed_atlas rp Rp D
  exact ⟨_,Or.inl ⟨2,m,e⟩⟩

theorem finite_cut_infimum_lower {r R δ : ℝ} (rp : 0<r) (sep : r<R) (D : 0<δ) :
    2*optimizedHalf (cutoffWidth r R δ)+1/(circularRim r δ).height+1/(circularRim R δ).height≤regulatedInfimum r R δ/(2*π) := by
  have hπ : 0<2*π := by positivity
  apply (le_div_iff₀ hπ).mpr
  apply le_csInf (fixed_raw_nonempty rp (rp.trans sep) D)
  intro v V
  have H : ∃S:SlicedPlateau (circularRim r δ) (circularRim R δ),S.area=v := by
    rcases V with ⟨_,m,e⟩|⟨m,e⟩
    · exact ⟨m.toSliced,m.physical_eq_sliced.symm.trans e⟩
    · exact ⟨m.toSliced,m.physical_area.symm.trans e⟩
  obtain ⟨S,e⟩ := H
  have lo := unpaired_total_bound S (circular_rim_height rp D) (circular_rim_height (rp.trans sep) D)
    (cutoff_modulus_positive rp sep) (show (circularRim R δ).scale-(circularRim r δ).scale=2*cutoffWidth r R δ by unfold cutoffWidth; ring)
  rw [e] at lo
  apply (le_div_iff₀ hπ).mp; linarith only [lo]

theorem finite_cut_infimum_upper {r R : ℝ} (rp : 0<r) (sep : r<R) :
    ∃f:ℝ→ℝ,(∀ᶠ δ in 𝓝[>] (0:ℝ),regulatedInfimum r R δ/(2*π)≤f δ) ∧
      Tendsto (fun δ=>f δ-(r+R)/δ) (𝓝[>] 0) (𝓝 (2*optimizedHalf (boundaryWidth r R))) := by
  obtain ⟨f,G,lim⟩ := exact_fixed_trial_bound rp sep
  refine ⟨f,?_,lim⟩
  have mem : ∀ᶠ δ in 𝓝[>] (0:ℝ),2*π*f δ∈fixedRawAreas r R δ := by
    rcases G with disc|⟨a,A,_,conn⟩
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with δ D
      obtain ⟨m,e⟩ := disconnected_has_fixed_atlas rp (rp.trans sep) D
      exact Or.inl ⟨2,m,disc ▸ e⟩
    · filter_upwards [connected_has_fixed_atlas A rp sep] with δ ⟨m,e⟩
      exact Or.inl ⟨1,m,conn ▸ e⟩
  filter_upwards [mem] with δ M
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2*π)).mpr
  rw [mul_comm (f δ)]; exact csInf_le (actual_infimum_bdd r R δ) M

theorem sharp_regulated_infimum_limit {r R : ℝ} (rp : 0<r) (sep : r<R) :
    Tendsto (fun δ=>regulatedInfimum r R δ/(2*π)-(r+R)/δ) (𝓝[>] (0:ℝ)) (𝓝 (2*optimizedHalf (boundaryWidth r R))) := by
  have wp := boundary_modulus_positive rp sep
  have F := ((optimizer_concave.continuousOn isOpen_Ioi).continuousAt (isOpen_Ioi.mem_nhds wp)).tendsto.comp (cutoff_width_tends rp sep)
  have lower := ((F.const_mul 2).add (counter_excess_tends rp)).add (counter_excess_tends (rp.trans sep))
  simp only [add_zero,Function.comp_def] at lower
  obtain ⟨f,high,upper⟩ := finite_cut_infimum_upper rp sep
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper _ (high.mono (fun _ h=>sub_le_sub_right h _))
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with δ D
  have h := finite_cut_infimum_lower rp sep D
  rw [add_div]; linarith only [h]

#print axioms sharp_regulated_infimum_limit
end AdS4CFT3.AnnularRT
