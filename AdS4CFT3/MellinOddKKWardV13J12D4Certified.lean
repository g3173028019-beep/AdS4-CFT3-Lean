import AdS4CFT3.MellinOddKKWardV13J12D4M0
import AdS4CFT3.MellinOddKKWardV13J12D4M4
import AdS4CFT3.MellinOddKKWardV13J12D4M8
import AdS4CFT3.MellinOddKKWardV13J12D4M10
import AdS4CFT3.MellinOddKKWardV13J12D4M12
/-! Reuse every checked sample at any moment order and any external labels yielding V=13. -/
namespace AdS4CFT3.MellinOddKKWardV13J12D4Certified
theorem values (m:ℕ) (hm:m≤12):MellinOddKKIntegerReplay.node 13 12 4 m=MellinOddKKWardV13J12D4Samples.atM m:=by
  interval_cases m
  · exact MellinOddKKWardV13J12D4M0.checked ⟨0,by decide⟩
  · exact MellinOddKKWardV13J12D4M0.checked ⟨1,by decide⟩
  · exact MellinOddKKWardV13J12D4M0.checked ⟨2,by decide⟩
  · exact MellinOddKKWardV13J12D4M0.checked ⟨3,by decide⟩
  · exact MellinOddKKWardV13J12D4M4.checked ⟨0,by decide⟩
  · exact MellinOddKKWardV13J12D4M4.checked ⟨1,by decide⟩
  · exact MellinOddKKWardV13J12D4M4.checked ⟨2,by decide⟩
  · exact MellinOddKKWardV13J12D4M4.checked ⟨3,by decide⟩
  · exact MellinOddKKWardV13J12D4M8.checked ⟨0,by decide⟩
  · exact MellinOddKKWardV13J12D4M8.checked ⟨1,by decide⟩
  · exact MellinOddKKWardV13J12D4M10.checked ⟨0,by decide⟩
  · exact MellinOddKKWardV13J12D4M10.checked ⟨1,by decide⟩
  · exact MellinOddKKWardV13J12D4M12.checked ⟨0,by decide⟩
theorem use (p i n:ℕ) (hV:(p:ℤ)+4+2*i=13):MellinOddKKIntegerReplay.block p i 12 4 n=MellinOddKKBoundedNodeBank.sampled p i 12 4 n MellinOddKKWardV13J12D4Samples.atM:=MellinOddKKBoundedNodeBank.original n _ hV values
end AdS4CFT3.MellinOddKKWardV13J12D4Certified
