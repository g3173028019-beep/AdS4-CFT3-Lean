import AdS4CFT3.TwistedABJMMirrorInverseStarBranch
import AdS4CFT3.TwistedABJMInverseMirrorHandle
import AdS4CFT3.TwistedABJMCompactSingularSectorSum
/-! # Genuine inverse singular sector survives with the same exact weights
The original handle mirror transfers the nonzero finite V boundary
coefficient without re-solving the desingularized Jacobian. On the
unitary reciprocal slice every one of the k² reflected inverse-V orbits
is a genuine regular vacuum, the Wilson moments are distinct, and the
selected sector sum has the same positive limit. This does not infer
coherence or dominance of the full complex sum. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter
open CollisionData

theorem mirror_WilsonPair (s:ℂ)(L U:Fin 2→ℂ):
    WilsonPair (mirrorLow s U) (mirrorHigh s L)=(s*(WilsonPair L U).2,s*(WilsonPair L U).1):=by
  unfold WilsonPair mirrorLow mirrorHigh
  simp only [←Finset.mul_sum]

theorem mirror_WilsonPair_injective {K:Type*}{s:ℂ}(ns:s≠0)(L U:K→Fin 2→ℂ)
    (H:Function.Injective (fun p=>WilsonPair (L p) (U p))):
    Function.Injective (fun p=>WilsonPair (mirrorLow s (U p)) (mirrorHigh s (L p))):=by
  intro p q E
  dsimp only at E
  rw [mirror_WilsonPair,mirror_WilsonPair] at E
  apply H
  exact Prod.ext (mul_left_cancel₀ ns (congrArg Prod.snd E)) (mul_left_cancel₀ ns (congrArg Prod.fst E))

namespace CollisionData
variable {k:ℕ}(D:CollisionData k){ω:ℂ}

theorem mirrored_original_star_handle_limit {s:ℂ}(ns:s≠0)(P:s^k=D.τ)
    {G:ℂ→NormalSpace}(H:D.PhysicalResolvedGerm G):
    Tendsto (fun t=>handleElement k D.τ⁻¹ (pairedMass D.a⁻¹ D.b⁻¹ (-t))
      (mirrorLow s (D.physicalHigh (t,G t))) (mirrorHigh s (D.physicalLow (t,G t))))
      (𝓝[≠](0:ℂ)) (𝓝 (D.extendedHandle (0,0))) :=by
  apply (D.actual_orbital_handle_limit H).congr'
  filter_upwards [H.2.2] with t R
  have E:=complete_original_handle_mirror (pairedMass D.a D.b t)
    (paired_mass_entries_nonzero D.na D.nb t) (paired_mass_product_one D.na D.nb t)
    D.nt ns k P _ _ R.1 R.2.1
  rw [inverse_paired_mass] at E
  exact E.symm

theorem actual_mirrored_star_nonzero_handle {s:ℂ}(ns:s≠0)(P:s^k=D.τ):
    ∃G:ℂ→NormalSpace,D.PhysicalResolvedGerm G ∧ D.extendedHandle (0,0)≠0 ∧
      Tendsto (fun t=>handleElement k D.τ⁻¹ (pairedMass D.a⁻¹ D.b⁻¹ (-t))
        (mirrorLow s (D.physicalHigh (t,G t))) (mirrorHigh s (D.physicalLow (t,G t))))
        (𝓝[≠](0:ℂ)) (𝓝 (D.extendedHandle (0,0))):=by
  obtain ⟨G,H⟩:=D.actual_resolved_physical_germ_exists
  exact ⟨G,H,D.exact_nonzero_handle_boundary_coefficient,D.mirrored_original_star_handle_limit ns P H⟩

theorem mirrored_rotated_compact_sector_positive (w:IsPrimitiveRoot ω k)(nz:D.a+D.b≠0)
    (aU:‖D.a‖=1)(bU:‖D.b‖=1)(τU:‖D.τ‖=1)
    (A:D.τ*D.b^k≠1)(B:D.τ*D.a^k≠1)
    (C:D.τ^2*(D.a*D.b)^k≠1)(X:D.τ^2*D.a^(2*k)≠1)(Y:D.τ^2*D.b^(2*k)≠1)
    {s:ℂ}(ns:s≠0)(P:s^k=D.τ):
    ∃(L U:(Fin k × Fin k)→ℂ→Fin 2→ℂ)(coefficient:ℝ),
      0<coefficient ∧
      (∀ᶠt:ℂ in 𝓝[≠] (0:ℂ),
        Function.Injective (fun Q=>WilsonPair (L Q t) (U Q t)) ∧
        ∀Q,solutions k D.τ⁻¹ (pairedMass D.a⁻¹ D.b⁻¹ (-t)) (L Q t) (U Q t) ∧
        configurationRegular (pairedMass D.a⁻¹ D.b⁻¹ (-t)) (L Q t) (U Q t) ∧
          Function.Injective (L Q t) ∧ Function.Injective (U Q t)) ∧
      Tendsto (fun t=>∑Q:Fin k × Fin k,handleElement k D.τ⁻¹ (pairedMass D.a⁻¹ D.b⁻¹ (-t)) (L Q t) (U Q t))
        (𝓝[≠](0:ℂ)) (𝓝 (coefficient:ℂ)):=by
  obtain ⟨L,U,c,cp,legal,lim⟩:=D.compact_rotated_singular_sector_survives w nz aU bU τU A B C X Y
  let LM q t:=mirrorLow s (U q t)
  let UM q t:=mirrorHigh s (L q t)
  have T:∀ᶠt:ℂ in 𝓝[≠](0:ℂ), Function.Injective (fun Q=>WilsonPair (LM Q t) (UM Q t)) ∧
      ∀Q,solutions k D.τ⁻¹ (pairedMass D.a⁻¹ D.b⁻¹ (-t)) (LM Q t) (UM Q t) ∧
      configurationRegular (pairedMass D.a⁻¹ D.b⁻¹ (-t)) (LM Q t) (UM Q t) ∧
        Function.Injective (LM Q t) ∧ Function.Injective (UM Q t):=by
    filter_upwards [legal] with t H
    refine ⟨mirror_WilsonPair_injective ns (fun q=>L q t) (fun q=>U q t) H.1,?_⟩
    intro q
    have R:=H.2 q
    have V:=mirror_original_rows (pairedMass D.a D.b t) (paired_mass_entries_nonzero D.na D.nb t)
      (paired_mass_product_one D.na D.nb t) D.nt ns k P _ _ R.1 R.2.1
    have Z:=mirror_original_regularity (pairedMass D.a D.b t) (paired_mass_entries_nonzero D.na D.nb t)
      ns _ _ R.2.1
    rw [inverse_paired_mass] at V Z
    exact ⟨V,Z,mirror_weyl_distinct ns _ _ R.2.2.1 R.2.2.2⟩
  refine ⟨LM,UM,c,cp,T,?_⟩
  apply lim.congr'
  filter_upwards [legal] with t H
  apply sum_congr rfl;intro q _
  have R:=H.2 q
  have E:=complete_original_handle_mirror (pairedMass D.a D.b t)
    (paired_mass_entries_nonzero D.na D.nb t) (paired_mass_product_one D.na D.nb t)
    D.nt ns k P _ _ R.1 R.2.1
  rw [inverse_paired_mass] at E
  exact E.symm

#print axioms actual_mirrored_star_nonzero_handle
#print axioms mirrored_rotated_compact_sector_positive
end CollisionData
end AdS4CFT3.Twisted.CyclicSector.Star

