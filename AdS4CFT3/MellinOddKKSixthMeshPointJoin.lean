import AdS4CFT3.MellinOddKKSixthFreshInputs
/-! Single original-integer and cached-frame equations may be folded into
the same interval; the identity is independent of the evaluator used. -/
namespace AdS4CFT3.MellinOddKKSixthMeshPointJoin
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint)
theorem singleton {q l k:ℕ} (h:meshPoint table q l k) : interval table q l k 1 := by
  intro i
  have E:i.val=0:=by omega
  simpa only [E,Nat.add_zero] using h
end AdS4CFT3.MellinOddKKSixthMeshPointJoin
