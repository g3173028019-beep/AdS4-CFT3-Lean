import AdS4CFT3.MellinOddKKTwist29NormalizedP7GridConversion0
import AdS4CFT3.MellinOddKKTwist29NormalizedP7GridConversion3
import AdS4CFT3.MellinOddKKTwist29NormalizedP7GridConversion6
import AdS4CFT3.MellinOddKKTwist29NormalizedP7GridConversion9
/-! Exact full bounded candidate-conversion attachment from disjoint new arithmetic blocks. -/
namespace AdS4CFT3.MellinOddKKTwist29NormalizedP7GridConversion
open MellinOddKKTwist29SourceGrid (next7)
open MellinOddKKTwist29NormalizedP7Grid (grid)
open MellinOddKKNormalizedCandidateBridge (normalizeCandidate)
theorem conversion (q l:ℕ) (h:q+l≤11) : normalizeCandidate next7 7 q l=grid q l:=by
  by_cases Q0:q<3
  · have H:=MellinOddKKTwist29NormalizedP7GridConversion0.exact ⟨q,by omega⟩ ⟨l,by omega⟩ (by simpa using h)
    simpa only [Nat.add_zero] using H
  by_cases Q1:q<6
  · have E:q-3+3=q:=Nat.sub_add_cancel (by omega)
    have H:=MellinOddKKTwist29NormalizedP7GridConversion3.exact ⟨q-3,by omega⟩ ⟨l,by omega⟩ (by change q-3+3+l≤11;omega)
    simpa only [E] using H
  by_cases Q2:q<9
  · have E:q-6+6=q:=Nat.sub_add_cancel (by omega)
    have H:=MellinOddKKTwist29NormalizedP7GridConversion6.exact ⟨q-6,by omega⟩ ⟨l,by omega⟩ (by change q-6+6+l≤11;omega)
    simpa only [E] using H
  have E:q-9+9=q:=Nat.sub_add_cancel (by omega)
  have H:=MellinOddKKTwist29NormalizedP7GridConversion9.exact ⟨q-9,by omega⟩ ⟨l,by omega⟩ (by change q-9+9+l≤11;omega)
  simpa only [E] using H
#print axioms conversion
end AdS4CFT3.MellinOddKKTwist29NormalizedP7GridConversion
