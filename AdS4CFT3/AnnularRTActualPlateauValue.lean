import AdS4CFT3.AnnularRTWitnessMembership

/-!
# Sharp physical Plateau variational value for the charted class

A real number is in the spectrum precisely when a family of actual raw
spatial chart areas, at the fixed circular rims in z=δ, has this finite
part after common-perimeter subtraction. No existence of a minimizer,
choice of topology or compactness of a sequence of surfaces appears in
the definition. The realized connected and disconnected trial families
make the sharp lower bound an actual least element, not just an infimum.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def PolarCovers (p q : FiberEnd) (area : ℝ) : Prop :=
  (∃(n : ℕ) (m : FinitePolarAtlas p q n),m.area=area) ∨ (∃m:CountablePolarAtlas p q,m.area=area)

def fixedRoundSpectrum (r R : ℝ) : Set ℝ := {v | ∃raw:ℝ→ℝ,
  (∀ᶠ δ in 𝓝[>] (0:ℝ),PolarCovers (circularRim r δ) (circularRim R δ) (raw δ)) ∧
  Tendsto (fun δ=>raw δ/(2*π)-(r+R)/δ) (𝓝[>] 0) (𝓝 v)}

theorem charted_lower_bound {r R v : ℝ} (rp : 0<r) (sep : r<R) (V : v∈fixedRoundSpectrum r R) :
    2*optimizedHalf (boundaryWidth r R)≤v := by
  obtain ⟨raw,G,lim⟩ := V
  apply unpaired_fixed_round_limit rp sep raw _ lim
  filter_upwards [G] with δ H
  rcases H with ⟨_,m,e⟩|⟨m,e⟩
  · exact ⟨m.toSliced,m.physical_eq_sliced.symm.trans e⟩
  · exact ⟨m.toSliced,m.physical_area.symm.trans e⟩

theorem genuinely_admissible_optimum {r R : ℝ} (rp : 0<r) (sep : r<R) :
    2*optimizedHalf (boundaryWidth r R)∈fixedRoundSpectrum r R := by
  obtain ⟨raw,forms,lim⟩ := exact_fixed_trial_bound rp sep
  refine ⟨fun δ=>2*π*raw δ,?_,lim.congr (fun _=>by field_simp [pi_ne_zero])⟩
  rcases forms with disc|⟨a,A,_,conn⟩
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with δ D
    obtain ⟨m,e⟩ := disconnected_has_fixed_atlas rp (rp.trans sep) D
    exact Or.inl ⟨2,m,disc ▸ e⟩
  · filter_upwards [connected_has_fixed_atlas A rp sep] with δ ⟨m,e⟩
    exact Or.inl ⟨1,m,conn ▸ e⟩

theorem exact_fixed_plateau_minimum {r R : ℝ} (rp : 0<r) (sep : r<R) :
    IsLeast (fixedRoundSpectrum r R) (2*optimizedHalf (boundaryWidth r R)) :=
  ⟨genuinely_admissible_optimum rp sep,fun _ H=>charted_lower_bound rp sep H⟩

theorem charted_infimum {r R : ℝ} (rp : 0<r) (sep : r<R) :
    sInf (fixedRoundSpectrum r R)=2*optimizedHalf (boundaryWidth r R) := (exact_fixed_plateau_minimum rp sep).csInf_eq

/-- When the width is critical there are *two* regulator-matched families
of genuine atlases with the same physical finite part. -/
theorem fixed_coexistence {r R : ℝ} (rp : 0<r) (sep : r<R) (W : boundaryWidth r R=criticalModulus) :
    ∃a∈Ioo (0:ℝ) 1,halfWidth a=boundaryWidth r R ∧
      Tendsto (fun δ=>fixedConnected a r R δ-(r+R)/δ) (𝓝[>] (0:ℝ)) (𝓝 (-2)) ∧
      Tendsto (fun δ=>fixedDisconnected r R δ-(r+R)/δ) (𝓝[>] (0:ℝ)) (𝓝 (-2)) := by
  obtain ⟨a,M,gap⟩ := critical_saddle_coexists
  have f := M.2.1.trans W.symm
  refine ⟨a,M.1,f,?_,two_cap_fixed_round_limit rp (rp.trans sep)⟩
  rw [←gap]; exact connected_fixed_round_limit M.1 rp sep f

#print axioms exact_fixed_plateau_minimum
#print axioms fixed_coexistence
end AdS4CFT3.AnnularRT
