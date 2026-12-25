import AdS4CFT3.D4FluxOccupiedLineCharacter
import AdS4CFT3.D4FluxBilocalWilsonDressing

/-! # Finite-N CS electric dressing including a neutral stretched-string pair

Standard physical input: a bare monopole of flux (M,0,…; M,0,…)
and levels (k,−k) transforms in the opposite (kM)-th power of the
occupied relative color line. This file does not posit a gauge-invariant
bare operator. Under the COMPLETE residual stabilizer including spectator
mixing, a nonzero highest-weight diagonal dressing of degree d is invariant
exactly when d=kM. A pair of opposite quiver arrows, nonlocally Wilson
transported if the endpoints are separated, does not change that charge.
Invariance of this explicit color contraction is not a claim that all
gauge-invariant operators or all possible dressings have this shape. -/
noncomputable section
namespace AdS4CFT3.D4FluxDiagonalMonopoleDressing
open Matrix Complex
open ABJM (UN ColorMatrix bifundamental)
open D4FluxOccupiedLineCharacter (Keeps phase)
open D4VacuumSpectralColorTags (projector)
open D4FluxSingleStringColor (contraction)
def bare (c:ℂ) (K:ℕ) (T:ℂ):ℂ:=c^(-(K:ℤ))*T
def operator {n:ℕ} (d:ℕ) (T:ℂ) (h j:Fin n) (Y:ColorMatrix n) (pair:ℂ):ℂ:=
  T*(Y h j)^d*pair
theorem covariance {n:ℕ} {U V:UN n} {h j:Fin n} (u:Keeps U h) (v:Keeps V j)
    (d K:ℕ) (T:ℂ) (Y:ColorMatrix n) (pair:ℂ) :
    operator d (bare (phase U V h j) K T) h j (bifundamental (U,V) Y) pair=
    (phase U V h j)^((d:ℤ)-K)*operator d T h j Y pair := by
  unfold operator bare;rw [D4FluxOccupiedLineCharacter.parallel_letter u v,mul_pow,
    zpow_sub₀ (D4FluxOccupiedLineCharacter.phase_nz u v),_root_.zpow_neg,zpow_natCast,zpow_natCast]
  ring
theorem residual {n:ℕ} {U V:UN n} {h j:Fin n} (u:Keeps U h) (v:Keeps V j)
    (k M:ℕ) (T:ℂ) (Y A B:ColorMatrix n) :
    operator (k*M) (bare (phase U V h j) (k*M) T) h j (bifundamental (U,V) Y)
      (contraction (projector h) (projector j) (bifundamental (U,V) A) (bifundamental (V,U) B))=
    operator (k*M) T h j Y (contraction (projector h) (projector j) A B) := by
  rw [D4FluxSingleStringColor.residual u v,covariance u v];simp
theorem degree_iff {n:ℕ} (h j:Fin n) (d k M:ℕ) (T:ℂ) (Y:ColorMatrix n) (pair:ℂ)
    (nonzero:operator d T h j Y pair≠0) :
    (∀U V:UN n,Keeps U h→Keeps V j→
      operator d (bare (phase U V h j) (k*M) T) h j (bifundamental (U,V) Y) pair=
        operator d T h j Y pair) ↔ d=k*M := by
  constructor
  · intro E
    have charge:∀U V:UN n,Keeps U h→Keeps V j→phase U V h j^((d:ℤ)-(k*M:ℕ))=1:=by
      intro U V u v
      have e:=E U V u v;rw [covariance u v] at e
      exact (mul_right_cancel₀ nonzero (e.trans (one_mul _).symm))
    have z:=(D4FluxOccupiedLineCharacter.faithful h j ..).mp charge
    exact_mod_cast sub_eq_zero.mp z
  · rintro rfl U V u v;rw [covariance u v];simp

/-- Application to an honest bilocal with independent frames at the second
    point. Only the first point carries the extra bare-monopole factor. -/
theorem bilocal {n:ℕ} {UNd VNd:UN n} {h j:Fin n} (u:Keeps UNd h) (v:Keeps VNd j)
    (US VS:UN n) (k M:ℕ) (T:ℂ) (Y A R B L:ColorMatrix n) :
    operator (k*M) (bare (phase UNd VNd h j) (k*M) T) h j (bifundamental (UNd,VNd) Y)
      (D4FluxBilocalWilsonDressing.observable (projector h) (projector j)
        (bifundamental (UNd,VNd) A) (bifundamental (VNd,VS) R) (bifundamental (VS,US) B)
        (bifundamental (US,UNd) L))=
    operator (k*M) T h j Y (D4FluxBilocalWilsonDressing.observable (projector h) (projector j) A R B L) := by
  have e:=D4FluxBilocalWilsonDressing.local_invariance UNd VNd US VS (projector h) (projector j) A R B L
  rw [show D4VacuumSpectralColorTags.hadj UNd (projector h)=projector h from u,
    show D4VacuumSpectralColorTags.hadj VNd (projector j)=projector j from v] at e
  rw [e,covariance u v];simp
end AdS4CFT3.D4FluxDiagonalMonopoleDressing
#print axioms AdS4CFT3.D4FluxDiagonalMonopoleDressing.degree_iff
#print axioms AdS4CFT3.D4FluxDiagonalMonopoleDressing.bilocal
