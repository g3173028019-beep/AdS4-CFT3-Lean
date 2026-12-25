import AdS4CFT3.MellinOddKKPackedSixthReplay
/-! # Reuse of the two separately measured physical charges in the sixth row
The p=3 reference and p=47 held-out physical source were already
checked through all 28 cells. New interpolation batches carry *only*
the other charges as fresh computational obligations. The interface
can be kernel-checked independently of past interpolation arithmetic. -/
namespace AdS4CFT3.MellinOddKKSixthFreshInputs
open MellinOddKKSixthTriangle (table)
open MellinOddKKPackedSixthReplay (Test point)
open MellinOddKKCertifiedRowPrefix (interval meshPoint)
def Fresh (q l s n:ℕ) : Prop :=
  ∀ i:Fin n, s+i.val ≠ 1 → s+i.val ≠ 45 → Test q l (s+i.val)
instance (q l s n:ℕ) : Decidable (Fresh q l s n) :=
  inferInstanceAs (Decidable (∀ i:Fin n, s+i.val ≠ 1 → s+i.val ≠ 45 → Test q l (s+i.val)))
theorem complete {q l s n:ℕ} (fresh:Fresh q l s n)
    (p3:meshPoint table q l 1) (p47:meshPoint table q l 45) :
    interval table q l s n := by
  intro i
  by_cases a:s+i.val=1
  · simpa only [a] using p3
  by_cases b:s+i.val=45
  · simpa only [b] using p47
  exact point (fresh i a b)
end AdS4CFT3.MellinOddKKSixthFreshInputs
