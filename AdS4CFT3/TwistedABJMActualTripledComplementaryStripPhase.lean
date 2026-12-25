import AdS4CFT3.TwistedABJMActualTripledComplementaryAngles

/-! # Every original relative exponential is upper-half-plane after either complementary twist
The actual natural split strip bounds the uncentered relative log Im shift.
For the complementary base φ=(a,c,π-a,π-c), adding the corresponding
upper angle gives a phase strictly between 0 and π in each pair separately.
The cubed relative coordinate of the actual three-sheet lift therefore
lies in the upper half-plane for both physical twisted pairs. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N:ℕ}

theorem actual_complementary_strip_phase(a c:ℝ)(w:CoeffPoint N)
    (S:actualSplitCartanStrip (actualComplementaryAngles a c) w)(i j:Fin N)(t:Fin 2):
    0<(w (.inr j)-w (.inl i)).im+complementaryUpperAngle a c t∧
      (w (.inr j)-w (.inl i)).im+complementaryUpperAngle a c t<Real.pi:=by
  let θ:=actualComplementaryAngles a c
  let δ:=actualSplitAngleCenter θ
  have H:=S i j
  change -actualSplitUpperAngle θ < (w (.inr j)-w (.inl i)-I*(δ:ℂ)).im∧
    (w (.inr j)-w (.inl i)-I*(δ:ℂ)).im < actualSplitLowerAngle θ at H
  have C:(w (.inr j)-w (.inl i)-I*(δ:ℂ)).im=(w (.inr j)-w (.inl i)).im-δ:=by
    simp [Complex.mul_im]
  rw [C] at H
  fin_cases t
  · have U:actualSplitUpperAngle θ≤Real.pi-a+δ:=by
      change min (Real.pi-a+δ) (Real.pi-c+δ)≤_
      exact min_le_left _ _
    have L:actualSplitLowerAngle θ≤a-δ:=by
      change min (a-δ) (c-δ)≤_
      exact min_le_left _ _
    change 0<(w (.inr j)-w (.inl i)).im+(Real.pi-a)∧
      (w (.inr j)-w (.inl i)).im+(Real.pi-a)<Real.pi
    constructor <;>linarith [H.1,H.2]
  · have U:actualSplitUpperAngle θ≤Real.pi-c+δ:=by
      change min (Real.pi-a+δ) (Real.pi-c+δ)≤_
      exact min_le_right _ _
    have L:actualSplitLowerAngle θ≤c-δ:=by
      change min (a-δ) (c-δ)≤_
      exact min_le_right _ _
    change 0<(w (.inr j)-w (.inl i)).im+(Real.pi-c)∧
      (w (.inr j)-w (.inl i)).im+(Real.pi-c)<Real.pi
    constructor <;>linarith [H.1,H.2]

theorem actual_complementary_quotient_upper_half_plane(a c:ℝ)(w:CoeffPoint N)
    (S:actualSplitCartanStrip (actualComplementaryAngles a c) w)(u v:Fin N→ℂ)
    (X:quotientPoint 3 u=lowerTuple (actualExpCartanLogPoint w))
    (Y:quotientPoint 3 v=upperTuple (actualExpCartanLogPoint w))
    (i j:Fin N)(t:Fin 2):0<((actualComplementaryB a c t*(v j/u i))^3).im:=by
  have E:u i^3=Complex.exp (w (.inl i)):=congrFun X i
  have F:v j^3=Complex.exp (w (.inr j)):=congrFun Y j
  have H:=actual_complementary_strip_phase a c w S i j t
  rw [mul_pow,div_pow,actual_complementary_B_cube,E,F,←Complex.exp_sub,←Complex.exp_add,Complex.exp_im]
  apply mul_pos (Real.exp_pos _)
  apply Real.sin_pos_of_pos_of_lt_pi
  · simpa [Complex.add_im,Complex.mul_im,add_comm] using H.1
  · simpa [Complex.add_im,Complex.mul_im,add_comm] using H.2

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_complementary_quotient_upper_half_plane
