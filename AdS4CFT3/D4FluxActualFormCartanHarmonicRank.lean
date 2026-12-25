import AdS4CFT3.D4FluxActualFormCartanShellRank
import AdS4CFT3.D4FluxActualFormLaplacianSurjectivity
import AdS4CFT3.D4FluxActualFormHarmonicRank

/-! # Exact full-Cartan harmonic form rank from genuine Laplace surjectivity

For every degree and exterior grade, project an actual
unrestricted real Laplace preimage by the original full
four-Cartan projector. All original homogeneity conditions
are preserved and the target is unchanged. Thus the
actual fixed-weight real Laplacian remains surjective;
its kernel is the exact original harmonic form sector.
Rank-nullity with the independently counted full-weight
monomial/exterior shells gives its exact finite rank.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanHarmonicRank
open D4FluxActualFormCartanShellRank (formCartanShell exact_form_cartan_shell_rank formShellMultiplicity)
open D4FluxActualFormCartanProjection (formCartanProject true_Cartan_project_mem true_Cartan_project_fixed project_plane_euler project_plane_degree project_plane_lap)
open D4FluxActualFormCartanGenerator (formCartan true_form_cartan_map plane_lap)
open D4FluxActualFormLaplacianSurjectivity (lapMap lap_surjective lap_lower)
open D4FluxActualFormHarmonicRank (small_harmonic_eq)
open D4FluxAmbientTangentialHarmonicFormLift (homogeneous homogeneous_mem)
open D4FluxAmbientHarmonicFormSpaces (harmonic harmonic_mem)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientFormOscillator (lap euler degree)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def formCartanHarm (n p:ℕ) (q:Fin 4→ℤ):Submodule ℂ Form:=harmonic actual (n:ℂ) (p:ℂ)⊓formCartan q

theorem true_form_project_hom {n p:ℂ} {T:Form} (H:T∈homogeneous actual n p) (q:Fin 4→ℤ):
    formCartanProject q T∈homogeneous actual n p:=by
  have E:=(homogeneous_mem actual _ _ _).mp H
  apply (homogeneous_mem actual _ _ _).mpr
  exact ⟨by rw [←project_plane_euler,E.1,map_smul],by rw [←project_plane_degree,E.2,map_smul]⟩

def formCartanLap (n p:ℕ) (q:Fin 4→ℤ):formCartanShell (n+2) p q→ₗ[ℂ]formCartanShell n p q where
  toFun T:=⟨lap actual T.val,⟨by
    have E:=lap_lower T.2.1
    push_cast at E
    simpa using E,true_form_cartan_map plane_lap T.2.2⟩⟩
  map_add' T U:=Subtype.ext (map_add _ _ _)
  map_smul' a T:=Subtype.ext (map_smul _ _ _)

theorem actual_form_cartan_lap_surj (n p:ℕ) (q:Fin 4→ℤ):Function.Surjective (formCartanLap n p q):=by
  intro T
  obtain ⟨U,E⟩:=lap_surjective n p ⟨T.val,T.2.1⟩
  have H:U.val∈homogeneous actual ((n+2:ℕ):ℂ) (p:ℂ):=by push_cast;exact U.2
  refine ⟨⟨formCartanProject q U.val,true_form_project_hom H q,true_Cartan_project_mem q _⟩,?_⟩
  apply Subtype.ext
  change lap actual (formCartanProject q U.val)=T.val
  rw [←project_plane_lap,show lap actual U.val=T.val from congrArg Subtype.val E,true_Cartan_project_fixed T.2.2]

def actual_form_cartan_harmonic_ker (n p:ℕ) (q:Fin 4→ℤ):
    LinearMap.ker (formCartanLap n p q)≃ₗ[ℂ]formCartanHarm (n+2) p q where
  toFun T:=⟨T.val.val,⟨(harmonic_mem actual _ _ _).mpr
    ⟨(homogeneous_mem actual _ _ _).mp T.val.2.1,congrArg Subtype.val T.2⟩,T.val.2.2⟩⟩
  invFun T:=⟨⟨T.val,⟨(homogeneous_mem actual _ _ _).mpr ((harmonic_mem actual _ _ _).mp T.2.1).1,T.2.2⟩⟩,
    Subtype.ext ((harmonic_mem actual _ _ _).mp T.2.1).2⟩
  left_inv T:=Subtype.ext (Subtype.ext rfl)
  right_inv T:=Subtype.ext rfl
  map_add' T U:=Subtype.ext rfl
  map_smul' a T:=Subtype.ext rfl

theorem true_form_cartan_harm_rank_add (n p:ℕ) (q:Fin 4→ℤ):
    Module.finrank ℂ (formCartanHarm (n+2) p q)+formShellMultiplicity n p q=formShellMultiplicity (n+2) p q:=by
  have E:=(formCartanLap n p q).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (actual_form_cartan_lap_surj n p q),finrank_top,
    (actual_form_cartan_harmonic_ker n p q).finrank_eq,exact_form_cartan_shell_rank,exact_form_cartan_shell_rank] at E
  omega

theorem true_form_cartan_harm_rank_small (n p:ℕ) (q:Fin 4→ℤ) (H:n<2):
    formCartanHarm n p q=formCartanShell n p q:=by
  unfold formCartanHarm formCartanShell
  rw [small_harmonic_eq n p H]

def formHarmMultiplicity (n p:ℕ) (q:Fin 4→ℤ):ℕ:=
  formShellMultiplicity n p q-if n<2 then 0 else formShellMultiplicity (n-2) p q

theorem exact_form_cartan_harmonic_rank (n p:ℕ) (q:Fin 4→ℤ):
    Module.finrank ℂ (formCartanHarm n p q)=formHarmMultiplicity n p q:=by
  by_cases H:n<2
  · rw [formHarmMultiplicity,if_pos H,Nat.sub_zero,true_form_cartan_harm_rank_small n p q H,exact_form_cartan_shell_rank]
  · rw [formHarmMultiplicity,if_neg H]
    have E:=true_form_cartan_harm_rank_add (n-2) p q
    rw [Nat.sub_add_cancel (by omega:2≤n)] at E
    omega

end D4FluxActualFormCartanHarmonicRank
#print axioms AdS4CFT3.D4FluxActualFormCartanHarmonicRank.exact_form_cartan_harmonic_rank
