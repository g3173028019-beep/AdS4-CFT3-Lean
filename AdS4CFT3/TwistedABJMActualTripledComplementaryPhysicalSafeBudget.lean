import AdS4CFT3.TwistedABJMActualTripledComplementaryPhysicalSlopes
import AdS4CFT3.TwistedABJMActualTripledComplementarySafeSlope
import AdS4CFT3.TwistedABJMActualTripledComplementaryWallChoice
import AdS4CFT3.TwistedABJMActualTripledComplementaryGaugeError

/-! # Fixed-rank-independent physical safe pair budget on the true paired Cartan branch
The safe slope bound now follows from exact original quotient holonomy,
the actual natural paired relative log, and the physical complementary
chemical source relation. It bounds only the nonaligned pair, not the
near-wall dominant physical slope. This is why its constant is uniform
in radial distance and rank without a global wall-clearance hypothesis. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set Finset
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
variable {N κ:ℕ}

def complementaryPairPhase(a c:ℝ)(δ:ActualPairedRealPoint N)(i j:Fin N)(s:Fin 2):ℝ:=
    (if s=0 then Real.pi-complementaryHalfStrip a c else complementaryHalfStrip a c)+actualPairedAngleAvg δ i j

theorem actual_complementary_pair_quotient_exp(a c:ℝ)(x δ:ActualPairedRealPoint N)(u v:Fin N→ℂ)
    (X:quotientPoint 3 u=lowerTuple (actualExpCartanLogPoint
      (actualSplitPairedCartan κ (actualSplitAngleCenter (actualComplementaryAngles a c)) x δ)))
    (Y:quotientPoint 3 v=upperTuple (actualExpCartanLogPoint
      (actualSplitPairedCartan κ (actualSplitAngleCenter (actualComplementaryAngles a c)) x δ)))
    (i j:Fin N)(s:Fin 2):
    (actualComplementaryB a c s*(v j/u i))^3=
      Complex.exp ((actualPairedRadialDiff x i j:ℂ)+I*(complementaryPairPhase a c δ i j s:ℂ)):=by
  let θ:=actualComplementaryAngles a c
  let w:=actualSplitPairedCartan κ (actualSplitAngleCenter θ) x δ
  have E:u i^3=Complex.exp (w (.inl i)):=congrFun X i
  have F:v j^3=Complex.exp (w (.inr j)):=congrFun Y j
  rw [mul_pow,div_pow,actual_complementary_B_cube,E,F,←Complex.exp_sub,←Complex.exp_add]
  congr 1
  have S:=actual_split_paired_cartan_shifted_pair κ θ x δ i j
  change w (.inr j)-w (.inl i)-I*(actualSplitAngleCenter θ:ℂ)=_ at S
  rw [show w (.inr j)-w (.inl i)=actualFixedAngleLogPoint (actualPairedAngleAvg δ i j) (actualPairedRadialDiff x i j)+I*(actualSplitAngleCenter θ:ℂ) by rw [←S]; ring]
  unfold actualFixedAngleLogPoint
  fin_cases s
  · change I*(Real.pi-a:ℝ)+(_+(_ :ℂ)*I+I*((a+c-Real.pi)/2:ℝ))=_
    simp [complementaryPairPhase,complementaryHalfStrip]
    push_cast
    ring
  · change I*(Real.pi-c:ℝ)+(_+(_ :ℂ)*I+I*((a+c-Real.pi)/2:ℝ))=_
    simp [complementaryPairPhase,complementaryHalfStrip]
    push_cast
    ring

def actualComplementarySafeSlopeConstant(a c:ℝ):ℝ:=3/Real.sin (complementarySafeMargin a c)

theorem actual_complementary_safe_constant_pos(a c:ℝ)(A:0<a)(C':c<Real.pi)(AC:a<c):
    0<actualComplementarySafeSlopeConstant a c:=by
  have M:=complementary_safe_margin_pos a c A C' AC
  exact div_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi M.1 (by linarith [M.2,Real.pi_pos]))

theorem actual_complementary_physical_safe_budget(a c:ℝ)(A:0<a)(A':a<Real.pi)(C:0<c)(C':c<Real.pi)(AC:a<c)
    (x δ:ActualPairedRealPoint N)
    (OK:δ∈actualSplitPairedAllowed N (actualSplitLowerAngle (actualComplementaryAngles a c))
      (actualSplitUpperAngle (actualComplementaryAngles a c)))
    (u v:Fin N→ℂ)
    (X:quotientPoint 3 u=lowerTuple (actualExpCartanLogPoint
      (actualSplitPairedCartan κ (actualSplitAngleCenter (actualComplementaryAngles a c)) x δ)))
    (Y:quotientPoint 3 v=upperTuple (actualExpCartanLogPoint
      (actualSplitPairedCartan κ (actualSplitAngleCenter (actualComplementaryAngles a c)) x δ))):
    safePairBudget (actualPairSlopes (actualComplementaryB a c) u v) δ (actualComplementarySafeSlopeConstant a c):=by
  let w:=actualSplitPairedCartan κ (actualSplitAngleCenter (actualComplementaryAngles a c)) x δ
  let b:=actualComplementaryB a c
  let M:=complementarySafeMargin a c
  have S:=actual_split_paired_cartan_in_strip κ (actualComplementaryAngles a c) x δ OK
  have R:=actual_complementary_physical_regular a c A A' C C' w S u v X Y
  have MP:=complementary_safe_margin_pos a c A C' AC
  have F(i j:Fin N)(t:Fin 2)(L:M≤complementaryPairPhase a c δ i j t)(U:complementaryPairPhase a c δ i j t≤Real.pi-M):
      ‖actualPairSlopes b u v t i j‖≤actualComplementarySafeSlopeConstant a c:=by
    let α:=complementaryPairPhase a c δ i j t
    have α0:0<α:=MP.1.trans_le L
    have α1:α<Real.pi:=by dsimp [α];linarith [MP.1]
    have H:=actual_complementary_pair_safe_norm b (actual_complementary_B_ne_zero a c) (v j/u i) (R i j) t
      (actualPairedRadialDiff x i j) α (actual_complementary_pair_quotient_exp a c x δ u v X Y i j t) α0 α1
    apply H.trans
    exact div_le_div_of_nonneg_left (by norm_num) (Real.sin_pos_of_pos_of_lt_pi MP.1 (by linarith [MP.2,Real.pi_pos]))
      (sin_ge_margin_sin MP.1 MP.2 L U)
  intro i j
  have P:=complementary_strip_pair_safe_right a c A C' AC δ OK i j
  constructor
  · intro S0
    obtain ⟨L,U⟩:=P.1 S0
    apply F i j 1 <;>simpa [complementaryPairPhase] using ‹_›
  · intro S0
    obtain ⟨L,U⟩:=P.2 S0
    apply F i j 0 <;>simpa [complementaryPairPhase] using ‹_›

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_complementary_physical_safe_budget
