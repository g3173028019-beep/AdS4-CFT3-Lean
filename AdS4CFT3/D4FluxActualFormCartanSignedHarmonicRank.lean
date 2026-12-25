import AdS4CFT3.D4FluxActualFormCartanSignedShellRank
import AdS4CFT3.D4FluxActualMiddleHodgeFischerParity

/-! # True signed harmonic middle-form ranks at every four Cartan weights

By genuine fixed-character Laplace surjectivity choose an
original full-Cartan preimage. The actual Hodge half-projection
commutes with the real Laplacian in middle grade, preserving
the same four-character. It therefore projects that preimage
into the selected true Hodge sign while leaving the target
unchanged. Rank-nullity gives the exact signed harmonic
dimension as a difference of the actual finite signed
homogeneous shell ranks (including their Hodge trace).
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanSignedHarmonicRank
open D4FluxActualFormCartanSignedShellRank (SignedCartanShell signedCartanSub signCartanEquiv signedCartanHalf signedCartanHalf_apply signedCartanHalf_mem signedCartanHalf_fixed)
open D4FluxActualFormCartanHarmonicRank (formCartanHarm formCartanLap actual_form_cartan_lap_surj true_form_cartan_harm_rank_small)
open D4FluxActualFormCartanShellRank (formCartanShell)
open D4FluxActualFormCartanHodgeTrace (cartanShellStar)
open D4FluxActualClosedMiddleFormSplit (eps)
open D4FluxActualSignedChargedFischer (eigen eigen_mem)
open D4FluxActualMiddleHodgeFischerParity (star_lap)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualAmbientHodgeStar (hodge)
open D4FluxAmbientFormOscillator (lap)
open D4FluxAmbientHarmonicFormSpaces (harmonic_mem)
open D4FluxAmbientTangentialHarmonicFormLift (homogeneous_mem)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

abbrev SignedCartanHarm (n:ℕ) (h:Bool) (q:Fin 4→ℤ):=eigen (formCartanHarm n 4 q) h

def signedCartanLap (n:ℕ) (h:Bool) (q:Fin 4→ℤ):SignedCartanShell (n+2) h q→ₗ[ℂ]SignedCartanShell n h q where
  toFun T:=⟨lap actual T.val,(eigen_mem _ _ _).mpr
    ⟨(formCartanLap n 4 q ⟨T.val,T.2.1⟩).2,by
      rw [star_lap,((eigen_mem _ _ _).mp T.2).2,map_smul]⟩⟩
  map_add' T U:=Subtype.ext (map_add _ _ _)
  map_smul' a T:=Subtype.ext (map_smul _ _ _)

theorem actual_signed_cartan_lap_project (n:ℕ) (h:Bool) (q:Fin 4→ℤ) (T:formCartanShell (n+2) 4 q):
    formCartanLap n 4 q (signedCartanHalf (n+2) h q T)=signedCartanHalf n h q (formCartanLap n 4 q T):=by
  apply Subtype.ext
  change lap actual ((1/2:ℂ) • (T.val+eps h • hodge T.val))=
    (1/2:ℂ) • (lap actual T.val+eps h • hodge (lap actual T.val))
  rw [map_smul,map_add,map_smul,star_lap]

theorem true_signed_cartan_lap_surj (n:ℕ) (h:Bool) (q:Fin 4→ℤ):Function.Surjective (signedCartanLap n h q):=by
  intro T
  obtain ⟨U,E⟩:=actual_form_cartan_lap_surj n 4 q ⟨T.val,T.2.1⟩
  let Z:=signedCartanHalf (n+2) h q U
  have H:Z∈signedCartanSub (n+2) h q:=signedCartanHalf_mem _ _ _ _
  refine ⟨signCartanEquiv (n+2) h q ⟨Z,H⟩,?_⟩
  apply Subtype.ext
  let W:formCartanShell n 4 q:=⟨T.val,T.2.1⟩
  have HW:W∈signedCartanSub n h q:=by
    change cartanShellStar n q W=eps h • W
    apply Subtype.ext
    exact ((eigen_mem _ _ _).mp T.2).2
  have J:=actual_signed_cartan_lap_project n h q U
  rw [show formCartanLap n 4 q U=W from E,signedCartanHalf_fixed n h q HW] at J
  exact congrArg (fun x:formCartanShell n 4 q=>x.val) J

def true_signed_cartan_harm_ker (n:ℕ) (h:Bool) (q:Fin 4→ℤ):
    LinearMap.ker (signedCartanLap n h q)≃ₗ[ℂ]SignedCartanHarm (n+2) h q where
  toFun T:=⟨T.val.val,⟨⟨(harmonic_mem actual _ _ _).mpr
    ⟨(homogeneous_mem actual _ _ _).mp T.val.2.1.1,congrArg (fun z:SignedCartanShell n h q=>z.val) T.2⟩,
    T.val.2.1.2⟩,T.val.2.2⟩⟩
  invFun T:=⟨⟨T.val,⟨⟨(homogeneous_mem actual _ _ _).mpr
    ((harmonic_mem actual _ _ _).mp T.2.1.1).1,T.2.1.2⟩,T.2.2⟩⟩,
    Subtype.ext ((harmonic_mem actual _ _ _).mp T.2.1.1).2⟩
  left_inv T:=Subtype.ext (Subtype.ext rfl)
  right_inv T:=Subtype.ext rfl
  map_add' T U:=Subtype.ext rfl
  map_smul' a T:=Subtype.ext rfl

instance signedCartanShell_finite (n:ℕ) (h:Bool) (q:Fin 4→ℤ):Module.Finite ℂ (SignedCartanShell n h q):=
  Submodule.finiteDimensional_of_le inf_le_left

theorem true_signed_cartan_harmonic_rank_add (n:ℕ) (h:Bool) (q:Fin 4→ℤ):
    Module.finrank ℂ (SignedCartanHarm (n+2) h q)+Module.finrank ℂ (SignedCartanShell n h q)=
      Module.finrank ℂ (SignedCartanShell (n+2) h q):=by
  have E:=(signedCartanLap n h q).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (true_signed_cartan_lap_surj n h q),finrank_top,
    (true_signed_cartan_harm_ker n h q).finrank_eq] at E
  omega

theorem true_signed_cartan_small (n:ℕ) (h:Bool) (q:Fin 4→ℤ) (H:n<2):
    SignedCartanHarm n h q=SignedCartanShell n h q:=by
  unfold SignedCartanHarm SignedCartanShell
  rw [true_form_cartan_harm_rank_small n 4 q H]

theorem exact_signed_cartan_harm_rank (n:ℕ) (h:Bool) (q:Fin 4→ℤ):
    Module.finrank ℂ (SignedCartanHarm n h q)=Module.finrank ℂ (SignedCartanShell n h q)-
      if n<2 then 0 else Module.finrank ℂ (SignedCartanShell (n-2) h q):=by
  by_cases H:n<2
  · rw [if_pos H,Nat.sub_zero,true_signed_cartan_small n h q H]
  · rw [if_neg H]
    have E:=true_signed_cartan_harmonic_rank_add (n-2) h q
    rw [Nat.sub_add_cancel (by omega:2≤n)] at E
    omega

end D4FluxActualFormCartanSignedHarmonicRank
#print axioms AdS4CFT3.D4FluxActualFormCartanSignedHarmonicRank.true_signed_cartan_lap_surj
#print axioms AdS4CFT3.D4FluxActualFormCartanSignedHarmonicRank.exact_signed_cartan_harm_rank
