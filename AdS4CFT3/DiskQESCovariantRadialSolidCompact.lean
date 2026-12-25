import AdS4CFT3.DiskQESCovariantRadialSolidBoundary

/-! # Compactness of a finite true radial solid

The closed concrete homology-region witness lies in an
explicit compact Cartesian box: the true radius is bounded
on its compact physical depth interval and bounds both actual
transverse coordinates. This prevents a hidden noncompact
additional boundary or an exterior infinite-volume component.
-/
noncomputable section
open Real Set
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant

theorem radial_solid_compact {Z : ℝ} {R : ℝ→ℝ} (C : Continuous R):
    IsCompact (radialSolid Z R) := by
  obtain ⟨M,HM⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=Z)).exists_bound_of_continuousOn C.continuousOn
  let m:=max 0 M
  have m0:0≤m:=le_max_left _ _
  have B:radialSolid Z R⊆Icc (-m) m×ˢ(Icc (-m) m×ˢIcc (0:ℝ) Z):=by
    intro p P
    have T:solidDepth p∈Icc (0:ℝ) Z:=P.1
    have E:|R (solidDepth p)|≤m:=(HM _ T).trans (le_max_right _ _)
    have E0:(R (solidDepth p))^2≤m^2:=by
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) E 2
    have P0:solidRadiusSq p≤m^2:=P.2.trans E0
    unfold solidRadiusSq at P0
    have X:p.1^2≤m^2:=by nlinarith only [P0,sq_nonneg p.2.1]
    have Y:p.2.1^2≤m^2:=by nlinarith only [P0,sq_nonneg p.1]
    have X0:|p.1|≤m:=by
      apply (sq_le_sq₀ (abs_nonneg _) m0).mp
      rwa [sq_abs]
    have Y0:|p.2.1|≤m:=by
      apply (sq_le_sq₀ (abs_nonneg _) m0).mp
      rwa [sq_abs]
    exact ⟨abs_le.mp X0,abs_le.mp Y0,T⟩
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset (radial_solid_closed C) B

#print axioms radial_solid_compact
end AdS4CFT3.DiskQES.Covariant
