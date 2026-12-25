import AdS4CFT3.M2ActualProtectedSymmetricQuotient
import AdS4CFT3.D4FluxActualSingleFlavorFixedSector

/-! # Exact finite-N measured protected Schur basis and rank

The actual symmetric diagonal image has a direct polynomial
embedding into the already verified level-one single-flavor
classical sector: substitute the selected genuine Cartesian
coordinate for each eigenvalue variable. Its inverse uses
the checked monomial support and unique coefficient
recovery. Homogeneity and Weyl symmetry are transported
exactly. The previous finite-N Schur basis therefore transfers
to the actual measured localized quotient by linear
equivalences, with the exact partition count. This is an
algebraic basis/degree identification, not a claim that the
Schur basis has any prescribed interacting or Haar norm.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2ActualProtectedSchurRank
open MvPolynomial
open M2AllRankTraceGram (RealizedProtected)
open M2ActualProtectedDiagonalTraceSpace (DiagPoly symmetricLayer)
open M2ActualProtectedSymmetricQuotient (measuredSymmetricEquiv)
open D4FluxActualSchurQuotient (dress)
open D4FluxActualDressedAlternantPieri (w Polys)
open D4FluxActualSingleFlavorDressingImage (dress_in_lattice dress_injective symmetry_of_dressed exact_image)
open D4FluxActualSingleFlavorFixedSector (Sector Labels fixedBasis undressed_degree actual_rank)
variable {N n:ℕ}

theorem level_one_dress_homogeneous (a:Fin 4) {p:DiagPoly N} (P:p.IsHomogeneous n):
    (dress 1 a p).IsHomogeneous n:=by
  have H:=P.eval₂ C (w 1 a) (fun r=>isHomogeneous_C _ _) (n:=1) (fun i=>by
    simp only [w,pow_one]
    exact isHomogeneous_X _ _)
  simpa [dress,aeval_def] using H

def symmetricFlavor (N n:ℕ) (a:Fin 4):symmetricLayer N n→ₗ[ℂ] Sector N 1 n a where
  toFun p:=⟨dress 1 a p.val,by
    refine ⟨?_,dress_in_lattice 1 a p.val,(symmetry_of_dressed 1 a p.val).mp p.property.2⟩
    simpa using level_one_dress_homogeneous a p.property.1⟩
  map_add' p q:=Subtype.ext (map_add (dress 1 a) p.val q.val)
  map_smul' c p:=Subtype.ext (map_smul (dress 1 a) c p.val)

theorem symmetricFlavor_injective (N n:ℕ) (a:Fin 4):Function.Injective (symmetricFlavor N n a):=by
  intro p q H
  apply Subtype.ext
  apply dress_injective 1 a
  exact congrArg Subtype.val H

theorem symmetricFlavor_surjective (N n:ℕ) (a:Fin 4):Function.Surjective (symmetricFlavor N n a):=by
  intro p
  obtain ⟨q,E,_⟩:=(exact_image 1 a p.val).mp p.property.2.1
  have D:(dress 1 a q).IsHomogeneous (1*n):=E.symm ▸ p.property.1
  let Q:symmetricLayer N n:=⟨q,undressed_degree a q D,
    (symmetry_of_dressed 1 a q).mpr (fun π=>by rw [E];exact p.property.2.2 π)⟩
  exact ⟨Q,Subtype.ext E⟩

def symmetricFlavorEquiv (N n:ℕ) (a:Fin 4):symmetricLayer N n≃ₗ[ℂ]Sector N 1 n a:=
  LinearEquiv.ofBijective (symmetricFlavor N n a)
    ⟨symmetricFlavor_injective N n a,symmetricFlavor_surjective N n a⟩

def measuredFlavorEquiv (N n:ℕ) (a:Fin 4):RealizedProtected N n≃ₗ[ℂ] Sector N 1 n a:=
  (measuredSymmetricEquiv N n).trans (symmetricFlavorEquiv N n a)

def actual_measured_Schur_basis (N n:ℕ) (a:Fin 4):Module.Basis (Labels N n) ℂ (RealizedProtected N n):=
  (fixedBasis (N:=N) (k:=1) (J:=n) a).map (measuredFlavorEquiv N n a).symm

theorem actual_measured_trace_rank (N n:ℕ) (a:Fin 4):
    Module.finrank ℂ (RealizedProtected N n)=Fintype.card (Labels N n):=
  Module.finrank_eq_card_basis (actual_measured_Schur_basis N n a)

end M2ActualProtectedSchurRank
#print axioms AdS4CFT3.M2ActualProtectedSchurRank.actual_measured_trace_rank
