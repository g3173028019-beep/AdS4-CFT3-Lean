import AdS4CFT3.D4CollectiveTwoLensTrace
import Mathlib.Algebra.Polynomial.Roots

/-! # A single joint characteristic polynomial separates all finite ranks

Trace moments of order up to two suffice for two classical branes.
At arbitrary rank use the characteristic polynomial of the linear
combination of all sixteen degree-k commuting probes, with formal
independent flavor coefficients. Its polynomial roots remember
each whole single-brane orbit, including its multiplicity; sorting
coordinates independently would lose this information. The input
is the standard symmetric product of individual finite-phase
orbits. No assertion about non-diagonal fields is made. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveManyLensSpectrum
open D4CollectiveTwoLensTrace (Slot probe equivalent_probe)
open D4CollectiveCSDiagonalVacua (V)
open D4CollectiveHopfGap (sameOrbifold)
abbrev T := MvPolynomial Slot ℂ
def tag (d : ℕ) (a : V) : T := ∑ p,MvPolynomial.C (probe d a p)*MvPolynomial.X p

theorem recover (d : ℕ) (a : V) (s : Slot) :
    MvPolynomial.eval (Pi.single s (1:ℂ)) (tag d a)=probe d a s := by
  classical
  simp [tag,Pi.single_apply,mul_ite]

theorem tag_eq (d : ℕ) (a b : V) : tag d a=tag d b ↔ sameOrbifold (d+1) a b := by
  rw [← equivalent_probe];constructor
  · intro h;funext s;rw [← recover d a s,← recover d b s,h]
  · intro h;unfold tag;rw [h]

def orbifold (d : ℕ) : Setoid V where
  r:=sameOrbifold (d+1)
  iseqv:=⟨fun a=>(tag_eq d a a).mp rfl,
    fun {a b} h=>(tag_eq d b a).mp ((tag_eq d a b).mpr h).symm,
    fun {a b c} h j=>(tag_eq d a c).mp (((tag_eq d a b).mpr h).trans ((tag_eq d b c).mpr j))⟩
abbrev Point (d : ℕ) := Quotient (orbifold d)

def readPoint (d : ℕ) : Point d→T :=
  Quotient.lift (tag d) fun a b h=>(tag_eq d a b).mpr h

theorem read_injective (d : ℕ) : Function.Injective (readPoint d) := by
  intro p q;induction p using Quotient.inductionOn
  case _ a=>induction q using Quotient.inductionOn
            case _ b=>intro h;exact Quotient.sound ((tag_eq d a b).mp h)

def characteristic (d : ℕ) (configuration : Multiset (Point d)) : Polynomial T :=
  ((configuration.map (readPoint d)).map fun r=>Polynomial.X-Polynomial.C r).prod

theorem recovered_spectrum (d : ℕ) (m : Multiset (Point d)) :
    (characteristic d m).roots=m.map (readPoint d) :=
  Polynomial.roots_multiset_prod_X_sub_C _

theorem complete (d : ℕ) : Function.Injective (characteristic d) := by
  intro a b h
  have s:=congrArg Polynomial.roots h
  rw [recovered_spectrum,recovered_spectrum] at s
  exact Multiset.map_injective (read_injective d) s

/-- Independent of any prior knowledge of the number of coincident
branes: the multiset of roots recovers the rank, with multiplicity. -/
theorem total_rank (d : ℕ) (m : Multiset (Point d)) : (characteristic d m).roots.card=m.card := by
  rw [recovered_spectrum,Multiset.card_map]

theorem diagonal_determinant {n : ℕ} (d : ℕ) (a : Fin n→Point d) :
    (Matrix.diagonal fun i=>Polynomial.X-Polynomial.C (readPoint d (a i))).det=
      characteristic d (Finset.univ.val.map a) := by
  rw [Matrix.det_diagonal];simp only [characteristic,Multiset.map_map,Function.comp_def];rfl

end AdS4CFT3.D4CollectiveManyLensSpectrum
#print axioms AdS4CFT3.D4CollectiveManyLensSpectrum.complete
#print axioms AdS4CFT3.D4CollectiveManyLensSpectrum.diagonal_determinant
