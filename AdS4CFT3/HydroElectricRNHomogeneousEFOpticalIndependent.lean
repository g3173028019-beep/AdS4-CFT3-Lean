import AdS4CFT3.HydroElectricRNHomogeneousEFOpticalSolution
/-!
# Hot homogeneous actual physical vector with all independent rows

For arbitrary electric and metric source the same true radial
solution has first and second metric and gauge derivatives and
satisfies both independent original EF vector Einstein rows
and every direct Maxwell divergence row. This endpoint does
not depend on a lengthy repeated coordinate-reflection expansion.
-/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous

theorem actual_homogeneous_vector_independent {a:ℝ} {s:ℂ}
    (apos:0<a) (hot:a<3) (S:0≤s.re) (B0 L0:ℂ):
    ∃L Ld:ℝ→ℂ,
      RegularEF a 0 0 s L Ld∧L 0=L0∧vectorB L B0 0=B0∧
      (∀u∈Ioo (0:ℝ) 1,
        HasDerivAt (vectorB L B0) (vectorBd L u) u ∧
        HasDerivAt (vectorBd L) (vectorBdd L Ld u) u ∧
        HasDerivAt L (Ld u) u ∧
        HasDerivAt Ld (opticalSecond a s L Ld u) u ∧
        residual (homogeneousBackground a u) s (vectorField L B0 u) (vectorSlope L Ld u)
          (vectorSecond a s L Ld u) 1 2=0∧
        residual (homogeneousBackground a u) s (vectorField L B0 u) (vectorSlope L Ld u)
          (vectorSecond a s L Ld u) 0 2=0)∧
      (∀u∈Ioo (0:ℝ) 1,∀j:Fin 4,∃Jd:ℂ,
        HasDerivAt (fun x=>vectorDensity a s L Ld B0 x 1 j) Jd u∧
        s*vectorDensity a s L Ld B0 u 0 j+Jd=0):=by
  obtain ⟨L,Ld,A,Lsrc,_⟩:=HomogeneousOptical.actual_homogeneous_optical apos.le hot S L0
  refine ⟨L,Ld,A,Lsrc,vectorB_uv L B0,?_,?_⟩
  · intro u U
    obtain ⟨_,P,_,_⟩:=A.equation u U
    exact ⟨vectorB_deriv B0 A.fieldC U P,vectorBd_deriv P,P,optical_second_actual apos.le hot A U,
      vector_residual_uz apos U s B0 L Ld,vector_residual_vz apos U s B0 L Ld⟩
  · intro u U j
    exact vector_maxwell_actual B0 apos.le hot A U j

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous
