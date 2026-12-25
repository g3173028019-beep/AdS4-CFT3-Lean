import AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion0
import AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion3
import AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion6
import AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion9
import AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion12
/-! Exact full bounded candidate-conversion attachment from disjoint new arithmetic blocks. -/
namespace AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedCandidateBridge (normalizeCandidate)
theorem conversion (q l:ℕ) (h:q+l≤12) : normalizeCandidate next5 5 q l=grid q l:=by
  by_cases Q0:q<3
  · have H:=MellinOddKKTwist29NormalizedP5GridConversion0.exact ⟨q,by omega⟩ ⟨l,by omega⟩ (by simpa using h)
    simpa only [Nat.add_zero] using H
  by_cases Q1:q<6
  · have E:q-3+3=q:=Nat.sub_add_cancel (by omega)
    have H:=MellinOddKKTwist29NormalizedP5GridConversion3.exact ⟨q-3,by omega⟩ ⟨l,by omega⟩ (by change q-3+3+l≤12;omega)
    simpa only [E] using H
  by_cases Q2:q<9
  · have E:q-6+6=q:=Nat.sub_add_cancel (by omega)
    have H:=MellinOddKKTwist29NormalizedP5GridConversion6.exact ⟨q-6,by omega⟩ ⟨l,by omega⟩ (by change q-6+6+l≤12;omega)
    simpa only [E] using H
  by_cases Q3:q<12
  · have E:q-9+9=q:=Nat.sub_add_cancel (by omega)
    have H:=MellinOddKKTwist29NormalizedP5GridConversion9.exact ⟨q-9,by omega⟩ ⟨l,by omega⟩ (by change q-9+9+l≤12;omega)
    simpa only [E] using H
  have E:q-12+12=q:=Nat.sub_add_cancel (by omega)
  have H:=MellinOddKKTwist29NormalizedP5GridConversion12.exact ⟨q-12,by omega⟩ ⟨l,by omega⟩ (by change q-12+12+l≤12;omega)
  simpa only [E] using H
#print axioms conversion
end AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion
