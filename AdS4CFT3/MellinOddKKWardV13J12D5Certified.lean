import AdS4CFT3.MellinOddKKWardV13J12D5M0
import AdS4CFT3.MellinOddKKWardV13J12D5M4
import AdS4CFT3.MellinOddKKWardV13J12D5M8
import AdS4CFT3.MellinOddKKWardV13J12D5M10
import AdS4CFT3.MellinOddKKWardV13J12D5M12
/-! Reuse every checked sample at any moment order and any external labels yielding V=13. -/
namespace AdS4CFT3.MellinOddKKWardV13J12D5Certified
theorem values (m:ℕ) (hm:m≤12):MellinOddKKIntegerReplay.node 13 12 5 m=MellinOddKKWardV13J12D5Samples.atM m:=by
  interval_cases m
  · exact MellinOddKKWardV13J12D5M0.checked ⟨0,by decide⟩
  · exact MellinOddKKWardV13J12D5M0.checked ⟨1,by decide⟩
  · exact MellinOddKKWardV13J12D5M0.checked ⟨2,by decide⟩
  · exact MellinOddKKWardV13J12D5M0.checked ⟨3,by decide⟩
  · exact MellinOddKKWardV13J12D5M4.checked ⟨0,by decide⟩
  · exact MellinOddKKWardV13J12D5M4.checked ⟨1,by decide⟩
  · exact MellinOddKKWardV13J12D5M4.checked ⟨2,by decide⟩
  · exact MellinOddKKWardV13J12D5M4.checked ⟨3,by decide⟩
  · exact MellinOddKKWardV13J12D5M8.checked ⟨0,by decide⟩
  · exact MellinOddKKWardV13J12D5M8.checked ⟨1,by decide⟩
  · exact MellinOddKKWardV13J12D5M10.checked ⟨0,by decide⟩
  · exact MellinOddKKWardV13J12D5M10.checked ⟨1,by decide⟩
  · exact MellinOddKKWardV13J12D5M12.checked ⟨0,by decide⟩
theorem use (p i n:ℕ) (hV:(p:ℤ)+4+2*i=13):MellinOddKKIntegerReplay.block p i 12 5 n=MellinOddKKBoundedNodeBank.sampled p i 12 5 n MellinOddKKWardV13J12D5Samples.atM:=MellinOddKKBoundedNodeBank.original n _ hV values
end AdS4CFT3.MellinOddKKWardV13J12D5Certified
