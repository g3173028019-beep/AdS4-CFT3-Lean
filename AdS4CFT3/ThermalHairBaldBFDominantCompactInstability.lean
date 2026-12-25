import AdS4CFT3.ThermalHairBaldBFCompactFiniteUnstableSpectrum

/-!
# The first positive compact harmonic dominates real Robin growth

For an actual lowest positive Laplace eigenvalue (supplied as the
minimum of a positive harmonic enumeration), the presence of any
growing scalar harmonic forces the lowest one to grow. Its exponent
dominates that of every positive harmonic, strictly for distinct
larger eigenvalues. Repeated eigenvalues may share the same rate.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

theorem lowest_harmonic_dominates {μ κ : ℝ} (mp : 0<μ) (eigen : ℕ→ℝ)
    (positive : ∀n,0<eigen n) (lowest : ∀n,eigen 0≤eigen n)
    (unstable : ∃n : ℕ,∃z>0,Nonempty (RegularPhysicalMode (eigen n) z μ κ)):
    ∃t>0,Nonempty (RegularPhysicalMode (eigen 0) t μ κ) ∧
      (∀n : ℕ,∀z>0,Nonempty (RegularPhysicalMode (eigen n) z μ κ) → z≤t) ∧
      (∀n : ℕ, eigen 0<eigen n → ∀z>0,Nonempty (RegularPhysicalMode (eigen n) z μ κ) → z<t):=by
  obtain ⟨n,z,zp,M⟩:=unstable
  have R:κ<couplingRatio (eigen n) μ 0:=
    (physical_real_robin_mode_classification (positive n) zp mp M.some.KG M.some.regularField
      M.some.regularNormal M.some.horizonField M.some.horizonNormal M.some.BF M.some.nontrivial M.some.robin).2
  have mono : AntitoneOn (fun l=>couplingRatio l μ 0) (Ioi 0):=(static_threshold_angular_order mp).antitoneOn
  obtain ⟨t,⟨tp,T⟩,_⟩:=(exact_positive_physical_spectrum (positive 0) mp).mpr
    (R.trans_le (mono (positive 0) (positive n) (lowest n)))
  refine ⟨t,tp,T,?_,?_⟩
  · intro k w wp W
    rcases eq_or_lt_of_le (lowest k) with e|e
    · have W':Nonempty (RegularPhysicalMode (eigen 0) w μ κ):=by rwa [e]
      have a:couplingRatio (eigen 0) μ w=κ:=(regular_physical_mode_iff_root (positive 0) wp mp).mp W'
      have b:couplingRatio (eigen 0) μ t=κ:=(regular_physical_mode_iff_root (positive 0) tp mp).mp T
      have j:StrictAntiOn (couplingRatio (eigen 0) μ) (Ici 0):=ratio_strictly_descending (positive 0) mp
      exact (j.injOn wp.le tp.le (a.trans b.symm)).le
    · exact (physical_higher_harmonic_cannot_grow_faster (positive 0) e mp tp wp T.some W.some).le
  · intro k h w wp W
    exact physical_higher_harmonic_cannot_grow_faster (positive 0) h mp tp wp T.some W.some

#print axioms lowest_harmonic_dominates
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
