import AdS4CFT3.TrialityTable

namespace AdS4CFT3.TrialityTable
/-- Integer kernel of the contracted two-bivector operator. -/
def kernel (i j k r : I8) : ℤ := ∑ p : Plane, dual (comp i)*sqphase p*entry p (comp i) j*entry p r k

def expected (i j k r : I8) : ℤ :=
  4*((if r=i ∧ k=comp j then dual (comp j) else 0) -
     (if r=j ∧ k=comp i then dual (comp i) else 0))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem block0 : ∀ (j k r : I8), kernel 0 j k r=expected 0 j k r := by decide

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem block1 : ∀ (j k r : I8), kernel 1 j k r=expected 1 j k r := by decide

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem block2 : ∀ (j k r : I8), kernel 2 j k r=expected 2 j k r := by decide

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem block3 : ∀ (j k r : I8), kernel 3 j k r=expected 3 j k r := by decide

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem block4 : ∀ (j k r : I8), kernel 4 j k r=expected 4 j k r := by decide

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem block5 : ∀ (j k r : I8), kernel 5 j k r=expected 5 j k r := by decide

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem block6 : ∀ (j k r : I8), kernel 6 j k r=expected 6 j k r := by decide

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private theorem block7 : ∀ (j k r : I8), kernel 7 j k r=expected 7 j k r := by decide

theorem kernel_eq (i j k r : I8) : kernel i j k r=expected i j k r := by
  fin_cases i
  · exact block0 j k r
  · exact block1 j k r
  · exact block2 j k r
  · exact block3 j k r
  · exact block4 j k r
  · exact block5 j k r
  · exact block6 j k r
  · exact block7 j k r
end AdS4CFT3.TrialityTable
#print axioms AdS4CFT3.TrialityTable.kernel_eq
