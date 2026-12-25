import AdS4CFT3.TwistedABJMActualTripledComplementaryAngles

/-! # In the ordered complementary locus each actual pair approaches only one wall
For the physical source a<c and 0<a,c<π, the original centered strip is
(-A,A) with A=(π-(c-a))/2. Pair 0 has phase π-A+avg (can approach π),
pair 1 has phase A+avg (can approach 0). At a chosen right-color angle
δ_j≥0, pair 1 is uniformly safe; when δ_j<0, pair 0 is uniformly safe.
The margin min(A/2,c-a) is strictly positive and independent of rank. -/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set
variable {N:ℕ}

def complementaryHalfStrip(a c:ℝ):ℝ:=(Real.pi-(c-a))/2
def complementarySafeMargin(a c:ℝ):ℝ:=min (complementaryHalfStrip a c/2) (c-a)

theorem complementary_half_strip_pos(a c:ℝ)(A:0<a)(C':c<Real.pi)(AC:a<c):
    0<complementaryHalfStrip a c∧complementaryHalfStrip a c<Real.pi/2:=by
  unfold complementaryHalfStrip
  constructor <;>linarith

theorem complementary_safe_margin_pos(a c:ℝ)(A:0<a)(C':c<Real.pi)(AC:a<c):
    0<complementarySafeMargin a c∧complementarySafeMargin a c<Real.pi/2:=by
  have P:=complementary_half_strip_pos a c A C' AC
  unfold complementarySafeMargin
  exact ⟨lt_min (by linarith [P.1]) (by linarith),(min_le_left _ _).trans_lt (by linarith [P.2,Real.pi_pos])⟩

theorem actual_complementary_centered_strip(a c:ℝ)(AC:a<c):
    actualSplitLowerAngle (actualComplementaryAngles a c)=complementaryHalfStrip a c∧
    actualSplitUpperAngle (actualComplementaryAngles a c)=complementaryHalfStrip a c:=by
  constructor
  · change min (a-(a+c-Real.pi)/2) (c-(a+c-Real.pi)/2)=_
    rw [min_eq_left (by linarith)]
    unfold complementaryHalfStrip
    ring
  · change min (Real.pi-a+(a+c-Real.pi)/2) (Real.pi-c+(a+c-Real.pi)/2)=_
    rw [min_eq_right (by linarith)]
    unfold complementaryHalfStrip
    ring

theorem complementary_strip_pair_safe_right(a c:ℝ)(A:0<a)(C':c<Real.pi)(AC:a<c)
    (δ:ActualPairedRealPoint N)
    (OK:δ∈actualSplitPairedAllowed N (actualSplitLowerAngle (actualComplementaryAngles a c))
      (actualSplitUpperAngle (actualComplementaryAngles a c)))(i j:Fin N):
    let H:=complementaryHalfStrip a c
    let M:=complementarySafeMargin a c
    let s:=actualPairedAngleAvg δ i j
    (0≤δ j→ M≤H+s∧H+s≤Real.pi-M)∧
      (δ j<0→M≤Real.pi-H+s∧Real.pi-H+s≤Real.pi-M):=by
  have T:=actual_complementary_centered_strip a c AC
  have Q(i:Fin N):-complementaryHalfStrip a c<δ i∧δ i<complementaryHalfStrip a c:=by
    have W:=OK i
    rw [T.1,T.2] at W
    exact W
  have H:=complementary_half_strip_pos a c A C' AC
  have M0:complementarySafeMargin a c≤complementaryHalfStrip a c/2:=min_le_left _ _
  have M1:complementarySafeMargin a c≤c-a:=min_le_right _ _
  have D:2*complementaryHalfStrip a c=Real.pi-(c-a):=by unfold complementaryHalfStrip;ring
  dsimp [actualPairedAngleAvg]
  constructor
  · intro P
    constructor <;>linarith [(Q i).1,(Q i).2,(Q j).1,(Q j).2]
  · intro P
    constructor <;>linarith [(Q i).1,(Q i).2,(Q j).1,(Q j).2]

theorem sin_ge_margin_sin {m α:ℝ}(M:0<m)(M':m<Real.pi/2)(L:m≤α)(R:α≤Real.pi-m):
    Real.sin m≤Real.sin α:=by
  by_cases H:α≤Real.pi/2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) H L
  · rw [←Real.sin_pi_sub α]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.complementary_strip_pair_safe_right
