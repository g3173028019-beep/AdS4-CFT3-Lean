import AdS4CFT3.TwistedABJMActualTripledGenericShiftedEdge
import AdS4CFT3.TwistedABJMActualTripledGenericPhysicalMean

/-! # An actual positive balanced physical locus with a nonsingular lower angular wall
Take two distinct lower angles a<c and equal upper angles π-(a+c)/2.
The original natural centered lower/upper bounds are A and π/2 with
A=(π-(c-a))/2. On the lower wall at radial modulus two the real original
cubed normalized upper letter values are both 2; lower values are
complex conjugate with strictly nonzero imaginary parts. The wall edge
is regular (modulus 2), so continuity can be used into the true strict
natural strip. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
set_option backward.isDefEq.respectTransparency false

def actualUpperEqualSplit(a c:ℝ):Fin 4→ℝ:=![a,c,Real.pi-(a+c)/2,Real.pi-(a+c)/2]

def actualUpperEqualA(a c:ℝ):ℝ:=(Real.pi-(c-a))/2

def actualLowerWallEdge:ℂ:=(Real.log 2:ℂ)+I*(-(Real.pi/2:ℝ):ℂ)

theorem actual_upper_equal_physical(a c:ℝ)(A:0<a)(A':a<Real.pi)(C:0<c)(C':c<Real.pi):
    (∀i,0<actualUpperEqualSplit a c i∧actualUpperEqualSplit a c i<Real.pi)∧
    ∑i:Fin 4,actualUpperEqualSplit a c i=2*Real.pi:=by
  constructor
  · intro i
    fin_cases i
    · exact ⟨A,A'⟩
    · exact ⟨C,C'⟩
    · change 0<Real.pi-(a+c)/2∧Real.pi-(a+c)/2<Real.pi
      constructor <;>linarith
    · change 0<Real.pi-(a+c)/2∧Real.pi-(a+c)/2<Real.pi
      constructor <;>linarith
  · rw [Fin.sum_univ_four]
    simp [actualUpperEqualSplit]
    ring

theorem actual_upper_equal_strip(a c:ℝ)(AC:a<c):
    actualSplitLowerAngle (actualUpperEqualSplit a c)=actualUpperEqualA a c∧
      actualSplitUpperAngle (actualUpperEqualSplit a c)=Real.pi/2:=by
  constructor
  · change min (a-(a+c-Real.pi)/2) (c-(a+c-Real.pi)/2)=_
    rw [min_eq_left (by linarith)]
    unfold actualUpperEqualA
    ring
  · change min (Real.pi-(a+c)/2+(a+c-Real.pi)/2) (Real.pi-(a+c)/2+(a+c-Real.pi)/2)=_
    rw [min_self]
    ring

theorem upper_equal_A_bounds(a c:ℝ)(A:0<a)(C':c<Real.pi)(AC:a<c):
    0<actualUpperEqualA a c∧actualUpperEqualA a c<Real.pi/2:=by
  unfold actualUpperEqualA
  constructor <;>linarith

theorem actual_upper_equal_centered_angles(a c:ℝ):
    actualGenericCenteredAngle (actualUpperEqualSplit a c) 0= -actualUpperEqualA a c∧
    actualGenericCenteredAngle (actualUpperEqualSplit a c) 1= -(Real.pi-actualUpperEqualA a c)∧
    actualGenericCenteredAngle (actualUpperEqualSplit a c) 2=Real.pi/2∧
    actualGenericCenteredAngle (actualUpperEqualSplit a c) 3=Real.pi/2:=by
  constructor
  · change (a+c-Real.pi)/2-a= -actualUpperEqualA a c
    unfold actualUpperEqualA;ring
  constructor
  · change (a+c-Real.pi)/2-c= -(Real.pi-actualUpperEqualA a c)
    unfold actualUpperEqualA;ring
  constructor <;>change (a+c-Real.pi)/2+(Real.pi-(a+c)/2)=Real.pi/2 <;>ring

theorem actual_wall_upper_q(a c:ℝ):
    actualGenericShiftedQ (actualUpperEqualSplit a c) actualLowerWallEdge 2=2∧
    actualGenericShiftedQ (actualUpperEqualSplit a c) actualLowerWallEdge 3=2:=by
  have T:=actual_upper_equal_centered_angles a c
  constructor <;> unfold actualGenericShiftedQ actualLowerWallEdge
  · rw [T.2.2.1,show (Real.log 2:ℂ)+I*(-(Real.pi/2:ℝ):ℂ)+I*((Real.pi/2:ℝ):ℂ)=(Real.log 2:ℂ) by push_cast;ring,←Complex.ofReal_exp,Real.exp_log (by norm_num)]
    norm_num
  · rw [T.2.2.2,show (Real.log 2:ℂ)+I*(-(Real.pi/2:ℝ):ℂ)+I*((Real.pi/2:ℝ):ℂ)=(Real.log 2:ℂ) by push_cast;ring,←Complex.ofReal_exp,Real.exp_log (by norm_num)]
    norm_num

theorem actual_wall_lower_q_conj(a c:ℝ):
    actualGenericShiftedQ (actualUpperEqualSplit a c) actualLowerWallEdge 1=
      conj (actualGenericShiftedQ (actualUpperEqualSplit a c) actualLowerWallEdge 0):=by
  have E:=actual_upper_equal_centered_angles a c
  unfold actualGenericShiftedQ actualLowerWallEdge
  rw [E.1,E.2.1,←Complex.exp_conj]
  have T:(Real.log 2:ℂ)+I*(-(Real.pi/2:ℝ):ℂ)+I*((-(Real.pi-actualUpperEqualA a c):ℝ):ℂ)=
    conj ((Real.log 2:ℂ)+I*(-(Real.pi/2:ℝ):ℂ)+I*((-actualUpperEqualA a c:ℝ):ℂ))-(2:ℂ)*(Real.pi:ℂ)*I:=by
    simp only [map_add,map_mul,map_neg,map_div₀,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring
  rw [T,sub_eq_add_neg,Complex.exp_add,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one,mul_one]

theorem actual_wall_lower_q_im_neg(a c:ℝ)(A:0<a)(C':c<Real.pi)(AC:a<c):
    (actualGenericShiftedQ (actualUpperEqualSplit a c) actualLowerWallEdge 0).im<0:=by
  have B:=upper_equal_A_bounds a c A C' AC
  rw [actualGenericShiftedQ,actualLowerWallEdge,(actual_upper_equal_centered_angles a c).1,Complex.exp_im]
  simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,Complex.ofReal_re,Complex.neg_re,zero_mul,one_mul,zero_add]
  apply mul_neg_of_pos_of_neg (Real.exp_pos _)
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [B.1,Real.pi_pos]) (by linarith [B.2])

theorem actual_wall_q_not_one(a c:ℝ)(A:0<a)(C':c<Real.pi)(AC:a<c)(s:Fin 4):
    actualGenericShiftedQ (actualUpperEqualSplit a c) actualLowerWallEdge s≠1:=by
  have H:=actual_wall_lower_q_im_neg a c A C' AC
  fin_cases s
  · change actualGenericShiftedQ (actualUpperEqualSplit a c) actualLowerWallEdge 0≠1
    intro E;rw [E,Complex.one_im] at H;linarith
  · change actualGenericShiftedQ (actualUpperEqualSplit a c) actualLowerWallEdge 1≠1
    rw [actual_wall_lower_q_conj];intro E
    have P:=congrArg Complex.im E
    rw [Complex.conj_im,Complex.one_im] at P
    linarith
  · change actualGenericShiftedQ (actualUpperEqualSplit a c) actualLowerWallEdge 2≠1
    rw [(actual_wall_upper_q a c).1];norm_num
  · change actualGenericShiftedQ (actualUpperEqualSplit a c) actualLowerWallEdge 3≠1
    rw [(actual_wall_upper_q a c).2];norm_num

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_wall_lower_q_im_neg
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_wall_q_not_one
