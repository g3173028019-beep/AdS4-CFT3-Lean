import AdS4CFT3.MellinOddKKSeventhSparseSourceContract
/-!
# Complete one physical seventh-shell slice without refitting or replaying ancestors

The first three cells reuse their own separately measured out-of-band
spin transfers. Only the five inward primary weights are supplied as
independent finite numbers; the original six-shell spectrum is a
typed prior input and the four-leg residual is retested at each new
cell. No finite number here is used as its own radial ancestor.
-/
namespace AdS4CFT3.MellinOddKKSeventhLocalCompletion
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSixthTriangle (table)
open MellinOddKKSeventhSpinCandidates (candidate)
open MellinOddKKHigherRowCertificate (trial trial_exact)
open MellinOddKKTriangularReplay (cell)

def patch (p:ℕ) (inward:Fin 5→ℚ) (q l:ℕ):ℚ :=
  if h:q+l=7 ∧ 3≤q then inward ⟨q-3,by omega⟩ else candidate p q l

theorem older (p:ℕ) (x:Fin 5→ℚ) {q l:ℕ} (d:q+l≤6):patch p x q l=table p q l :=by
  rw [patch,dif_neg (by omega),MellinOddKKSeventhSpinCandidates.inherited _ d]

theorem outer (p:ℕ) (x:Fin 5→ℚ) {q l:ℕ} (r:q≤2):patch p x q l=candidate p q l :=by
  rw [patch,dif_neg (by omega)]

def Test (p:ℕ) (x:Fin 5→ℚ) (q l:ℕ):Prop:=
  MellinOddKKPackedSixthReplay.read (patch p x) p q l=patch p x q l
instance (p:ℕ) (x:Fin 5→ℚ) (q l:ℕ):Decidable (Test p x q l) :=
  inferInstanceAs (Decidable (_=_))

theorem residue {p:ℕ} {x:Fin 5→ℚ} {q l:ℕ} (h:Test p x q l) :
    cell p (patch p x) q l=patch p x q l :=by
  change MellinOddKKPackedSixthReplay.read _ _ _ _=_ at h
  rwa [MellinOddKKPackedSixthReplay.read_eq,trial_exact] at h

theorem close {p:ℕ} {x:Fin 5→ℚ} (below:∀i j,i+j≤6→spectrum p i j=table p i j)
    (measured:∀i j,i+j≤7→i≤2→spectrum p i j=candidate p i j)
    (localSource:∀ (i j:ℕ), (i+j=7) → (3 ≤ i) → Test p x i j):∀q l,q+l≤7→spectrum p q l=patch p x q l := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih=>
    intro l bound
    by_cases small:q+l≤6
    · rw [older _ _ small];exact below q l small
    by_cases hi:q≤2
    · rw [outer _ _ hi];exact measured q l bound hi
    have e:q+l=7:=by omega
    apply MellinOddKKSparsePhysicalFrontier.insert (D:=6) e
    · intro i j low;rw [older _ _ low];exact below i j low
    · intro i j d r;exact ih i r j (by omega)
    · exact residue (localSource q l e (by omega))

theorem five {p:ℕ} {x:Fin 5→ℚ}
    (a:Test p x 3 4) (b:Test p x 4 3) (c:Test p x 5 2) (d:Test p x 6 1) (e:Test p x 7 0):
    ∀ (i j:ℕ), (i+j=7) → (3 ≤ i) → Test p x i j := by
  intro i j s r
  have lim:i≤7:=by omega
  interval_cases i
  · obtain rfl:j=4:=by omega
    exact a
  · obtain rfl:j=3:=by omega
    exact b
  · obtain rfl:j=2:=by omega
    exact c
  · obtain rfl:j=1:=by omega
    exact d
  · obtain rfl:j=0:=by omega
    exact e
#print axioms close
end AdS4CFT3.MellinOddKKSeventhLocalCompletion
