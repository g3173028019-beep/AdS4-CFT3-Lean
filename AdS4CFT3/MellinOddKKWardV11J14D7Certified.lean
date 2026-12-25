import AdS4CFT3.MellinOddKKWardV11J14D7M0
import AdS4CFT3.MellinOddKKWardV11J14D7M4
import AdS4CFT3.MellinOddKKWardV11J14D7M8
import AdS4CFT3.MellinOddKKWardV11J14D7M10
import AdS4CFT3.MellinOddKKWardV11J14D7M12
import AdS4CFT3.MellinOddKKWardV11J14D7M14
/-! Reuse every checked sample at any moment order and any external labels yielding V=11. -/
namespace AdS4CFT3.MellinOddKKWardV11J14D7Certified
theorem values (m:ℕ) (hm:m≤14):MellinOddKKIntegerReplay.node 11 14 7 m=MellinOddKKWardV11J14D7Samples.atM m:=by
  interval_cases m
  · exact MellinOddKKWardV11J14D7M0.checked ⟨0,by decide⟩
  · exact MellinOddKKWardV11J14D7M0.checked ⟨1,by decide⟩
  · exact MellinOddKKWardV11J14D7M0.checked ⟨2,by decide⟩
  · exact MellinOddKKWardV11J14D7M0.checked ⟨3,by decide⟩
  · exact MellinOddKKWardV11J14D7M4.checked ⟨0,by decide⟩
  · exact MellinOddKKWardV11J14D7M4.checked ⟨1,by decide⟩
  · exact MellinOddKKWardV11J14D7M4.checked ⟨2,by decide⟩
  · exact MellinOddKKWardV11J14D7M4.checked ⟨3,by decide⟩
  · exact MellinOddKKWardV11J14D7M8.checked ⟨0,by decide⟩
  · exact MellinOddKKWardV11J14D7M8.checked ⟨1,by decide⟩
  · exact MellinOddKKWardV11J14D7M10.checked ⟨0,by decide⟩
  · exact MellinOddKKWardV11J14D7M10.checked ⟨1,by decide⟩
  · exact MellinOddKKWardV11J14D7M12.checked ⟨0,by decide⟩
  · exact MellinOddKKWardV11J14D7M12.checked ⟨1,by decide⟩
  · exact MellinOddKKWardV11J14D7M14.checked ⟨0,by decide⟩
theorem use (p i n:ℕ) (hV:(p:ℤ)+4+2*i=11):MellinOddKKIntegerReplay.block p i 14 7 n=MellinOddKKBoundedNodeBank.sampled p i 14 7 n MellinOddKKWardV11J14D7Samples.atM:=MellinOddKKBoundedNodeBank.original n _ hV values
end AdS4CFT3.MellinOddKKWardV11J14D7Certified
