import AdS4CFT3.TwistedABJMActualSplitWallSlopeSelfBound
/-!
# Local exponentially weighted true paired split dissipation

For every allowed paired angle, the fixed-interior slope floor
has an explicit coefficient. The actual self logarithm bounds
the paired-average sine gaps and hence its cosine and numerator
margin. Thus the true dissipative edges dominate c p_i p_j,
p_i=exp(-|x_i|-4|R_ii|), with c fixed by the physical chemical
split alone. No uniform angular or radial spacing premise.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set
variable {N:ℕ}

lemma actual_split_slope_weight_even(a b α t:ℝ):
    actualSplitPhysicalSlopeWeight a b α (-t)=actualSplitPhysicalSlopeWeight a b α t:=by
  unfold actualSplitPhysicalSlopeWeight
  rw [show actualFixedAngleLogPoint α (-t)= -conj (actualFixedAngleLogPoint α t) by
    unfold actualFixedAngleLogPoint
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
    ring,actual_split_natural_slope_reflection,Complex.neg_im,Complex.conj_im,neg_neg]

lemma actual_split_interior_slope_abs_floor(a b α t:ℝ)(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b):
    actualSplitInteriorSlopeFloor b α*Real.exp (-|t|)≤
      actualSplitPhysicalSlopeWeight a b α t:=by
  by_cases H:0≤t
  · simpa only [abs_of_nonneg H] using actual_split_interior_slope_exp_floor P A H
  · rw [abs_of_nonpos (le_of_not_ge H),←actual_split_slope_weight_even a b α t]
    exact actual_split_interior_slope_exp_floor P A (by linarith)

def actualSplitGapFloor(A B:ℝ):ℝ:=(Real.sin A+Real.sin B)^2/(8*Real.pi^2)

def actualSplitDissFloor(A B:ℝ):ℝ:=
  actualSplitGapFloor A B*min (Real.sin B) (actualSplitGapFloor A B)/4

lemma actual_split_gap_floor_pos(A B:ℝ)(P:actualSplitNaturalParameters A B):
    0<actualSplitGapFloor A B:=by
  have X:0<Real.sin A:=Real.sin_pos_of_pos_of_lt_pi P.1 (by linarith [P.2.1,Real.pi_pos])
  have Y:0<Real.sin B:=Real.sin_pos_of_pos_of_lt_pi P.2.2.1 (by linarith [P.2.2.2,Real.pi_pos])
  unfold actualSplitGapFloor
  positivity

lemma actual_split_diss_floor_pos(A B:ℝ)(P:actualSplitNaturalParameters A B):
    0<actualSplitDissFloor A B:=by
  have X:=actual_split_gap_floor_pos A B P
  have Y:0<Real.sin B:=Real.sin_pos_of_pos_of_lt_pi P.2.2.1 (by linarith [P.2.2.2,Real.pi_pos])
  unfold actualSplitDissFloor
  exact div_pos (mul_pos X (lt_min Y X)) (by norm_num)

lemma actual_split_cos_min_gap(A B α:ℝ)(P:actualSplitNaturalParameters A B)
    (Q:α∈actualSplitAllowedAngles A B):
    min (Real.sin A-Real.sin α) (Real.sin B+Real.sin α)≤Real.cos α:=by
  have H:α∈Ioo (-(Real.pi/2)) (Real.pi/2):=⟨by linarith [Q.1,P.2.2.2],by linarith [Q.2,P.2.1]⟩
  have C:=Real.cos_pos_of_mem_Ioo H
  by_cases Z:0≤α
  · have S:=Real.sin_nonneg_of_nonneg_of_le_pi Z (by linarith [H.2,Real.pi_pos])
    have S1:=Real.sin_le_one α
    have E:1-Real.sin α≤Real.cos α:=by
      nlinarith [Real.sin_sq_add_cos_sq α,mul_nonneg S (sub_nonneg.mpr S1)]
    exact (min_le_left _ _).trans ((by linarith [Real.sin_le_one A]:Real.sin A-Real.sin α≤1-Real.sin α).trans E)
  · have S:Real.sin α≤0:=by
      rw [←neg_nonneg,←Real.sin_neg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [H.1,Real.pi_pos])
    have S1:=Real.neg_one_le_sin α
    have E:1+Real.sin α≤Real.cos α:=by
      nlinarith [Real.sin_sq_add_cos_sq α,mul_nonneg (neg_nonneg.mpr S) (show 0≤1+Real.sin α by linarith)]
    exact (min_le_right _ _).trans ((by linarith [Real.sin_le_one B]:Real.sin B+Real.sin α≤1+Real.sin α).trans E)

theorem actual_split_avg_gap_floor(A B:ℝ)(P:actualSplitNaturalParameters A B)
    (δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B)(i j:Fin N):
    let α:=actualPairedAngleAvg δ i j
    let R:=actualSplitSelfForce A B δ i
    actualSplitGapFloor A B*Real.exp (-2*|R|)≤Real.sin A-Real.sin α ∧
      actualSplitGapFloor A B*Real.exp (-2*|R|)≤Real.sin B+Real.sin α:=by
  dsimp only
  let α:=actualPairedAngleAvg δ i j
  let U:=Real.sin A-Real.sin (δ i)
  let L:=Real.sin B+Real.sin (δ i)
  let Q:=Real.sin A+Real.sin B
  let R:=actualSplitSelfForce A B δ i
  have T:=actual_split_natural_trig A B P (actualFixedAngleLogPoint (δ i) 0)
    ((actual_split_allowed_angle_strip A B 0 (δ i)).mpr (OK i))
  have I:(actualFixedAngleLogPoint (δ i) 0).im=δ i:=by simp [actualFixedAngleLogPoint,Complex.mul_im]
  rw [I] at T
  have UI:0<U:=by dsimp [U];linarith [T.2.2]
  have LI:0<L:=by dsimp [L];linarith [T.2.1]
  have QQ:0<Q:=by
    have E:U+L=Q:=by dsimp [U,L,Q];ring
    rw [←E]; positivity
  have H:=actual_split_self_inverse_gaps A B (δ i) P (OK i)
  change (1/U≤2/Q*Real.exp |R|)∧(1/L≤2/Q*Real.exp |R|) at H
  have UU:Q/2*Real.exp (-|R|)≤U:=by
    have E:0<2/Q*Real.exp |R|:=by positivity
    have F:1/(2/Q*Real.exp |R|)≤U:=by
      have J:1≤(2/Q*Real.exp |R|)*U:=(div_le_iff₀ UI).mp H.1
      exact (div_le_iff₀ E).mpr (by simpa [mul_comm] using J)
    rw [Real.exp_neg]
    convert F using 1 <;>field_simp <;>ring
  have LL:Q/2*Real.exp (-|R|)≤L:=by
    have E:0<2/Q*Real.exp |R|:=by positivity
    have F:1/(2/Q*Real.exp |R|)≤L:=by
      have J:1≤(2/Q*Real.exp |R|)*L:=(div_le_iff₀ LI).mp H.2
      exact (div_le_iff₀ E).mpr (by linarith [mul_comm L (2/Q*Real.exp |R|)])
    rw [Real.exp_neg]
    convert F using 1 <;>field_simp <;>ring
  have U2:actualSplitGapFloor A B*Real.exp (-2*|R|)≤U^2/(2*Real.pi^2):=by
    have E:=div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) UU 2)
      (show 0≤2*Real.pi^2 by positivity)
    change Q^2/(8*Real.pi^2)*Real.exp (-2*|R|)≤_
    rw [show -2*|R|= -|R|+ -|R| by ring,Real.exp_add]
    convert E using 1 <;>ring
  have L2:actualSplitGapFloor A B*Real.exp (-2*|R|)≤L^2/(2*Real.pi^2):=by
    have E:=div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) LL 2)
      (show 0≤2*Real.pi^2 by positivity)
    change Q^2/(8*Real.pi^2)*Real.exp (-2*|R|)≤_
    rw [show -2*|R|= -|R|+ -|R| by ring,Real.exp_add]
    convert E using 1 <;>ring
  constructor
  · apply U2.trans
    unfold U actualPairedAngleAvg
    exact actual_avg_wall_gap_sq (by linarith [P.1,Real.pi_pos]) P.2.1
      (by linarith [(OK i).1,P.2.2.2]) (OK i).2.le
      (by linarith [(OK j).1,P.2.2.2]) (OK j).2.le
  · apply L2.trans
    have H:=actual_avg_wall_gap_sq (a:=B) (x:= -(δ i)) (y:= -(δ j))
      (by linarith [P.2.2.1,Real.pi_pos]) P.2.2.2
      (by linarith [(OK i).2,P.2.1]) (by linarith [(OK i).1])
      (by linarith [(OK j).2,P.2.1]) (by linarith [(OK j).1])
    rw [show (-(δ i)+ -(δ j))/2= -α by unfold α actualPairedAngleAvg;ring,
      Real.sin_neg,Real.sin_neg,sub_neg_eq_add,sub_neg_eq_add] at H
    exact H

theorem actual_split_paired_weighted_D_row(A B:ℝ)(P:actualSplitNaturalParameters A B)
    (x δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B)(i j:Fin N):
    actualSplitDissFloor A B*Real.exp (-4*|actualSplitSelfForce A B δ i|)*
      Real.exp (-|x j-x i|)≤pairedEdgeD (actualSplitPairedSlope A B x δ) i j:=by
  let α:=actualPairedAngleAvg δ i j
  let R:=actualSplitSelfForce A B δ i
  let Q:=actualSplitGapFloor A B
  let e:=Real.exp (-2*|R|)
  have Q0:=actual_split_gap_floor_pos A B P
  have e0:0<e:=Real.exp_pos _
  have e1:e≤1:=by
    change Real.exp (-2*|R|)≤1
    rw [←Real.exp_zero]
    apply Real.exp_le_exp.mpr
    linarith [abs_nonneg R]
  have AA:α∈actualSplitAllowedAngles A B:=actual_split_paired_angle_allowed_avg A B δ OK i j
  have H:=actual_split_avg_gap_floor A B P δ OK i j
  change Q*e≤Real.sin A-Real.sin α ∧ Q*e≤Real.sin B+Real.sin α at H
  have K:Q*e≤Real.cos α:=(le_min H.1 H.2).trans (actual_split_cos_min_gap A B α P AA)
  have M:min (Real.sin B) Q*e≤min (Real.sin B) (Real.sin B+Real.sin α):=by
    apply le_min
    · calc
        _≤(Real.sin B)*e:=mul_le_mul_of_nonneg_right (min_le_left _ _) e0.le
        _≤_:=by
          have P0:0≤Real.sin B:=(Real.sin_pos_of_pos_of_lt_pi P.2.2.1 (by linarith [P.2.2.2,Real.pi_pos])).le
          simpa using mul_le_mul_of_nonneg_left e1 P0
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) e0.le).trans H.2
  have M0:0≤min (Real.sin B) Q:=le_of_lt (lt_min
    (Real.sin_pos_of_pos_of_lt_pi P.2.2.1 (by linarith [P.2.2.2,Real.pi_pos])) Q0)
  have F:=mul_le_mul K M (mul_nonneg M0 e0.le) ((mul_nonneg Q0.le e0.le).trans K)
  have E:=actual_split_interior_slope_abs_floor A B α (x j-x i) P AA
  unfold actualSplitInteriorSlopeFloor actualSplitPhysicalSlopeWeight at E
  change (Real.cos α*min (Real.sin B) (Real.sin B+Real.sin α)/(8*Real.pi))*Real.exp (-|x j-x i|)≤
    pairedEdgeD (actualSplitPairedSlope A B x δ) i j/(2*Real.pi) at E
  rw [le_div_iff₀ (by positivity:0<2*Real.pi)] at E
  have V:(Q*e)*(min (Real.sin B) Q*e)/4*Real.exp (-|x j-x i|)≤
      Real.cos α*min (Real.sin B) (Real.sin B+Real.sin α)/4*Real.exp (-|x j-x i|):=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right F (by norm_num)) (Real.exp_pos _).le
  change Q*min (Real.sin B) Q/4*Real.exp (-4*|R|)*Real.exp (-|x j-x i|)≤_
  rw [show -4*|R|=(-2*|R|)+(-2*|R|) by ring,Real.exp_add]
  change Q*min (Real.sin B) Q/4*(e*e)*Real.exp (-|x j-x i|)≤_
  calc _=(Q*e)*(min (Real.sin B) Q*e)/4*Real.exp (-|x j-x i|):=by ring
       _≤_:=V.trans (by
         have Z: Real.cos α*min (Real.sin B) (Real.sin B+Real.sin α)/(8*Real.pi)*
             Real.exp (-|x j-x i|)*(2*Real.pi)=
             Real.cos α*min (Real.sin B) (Real.sin B+Real.sin α)/4*Real.exp (-|x j-x i|):=by
           field_simp [Real.pi_ne_zero] <;>ring
         rw [Z] at E
         exact E)

def actualSplitDetWeight(A B:ℝ)(x δ:ActualPairedRealPoint N)(i:Fin N):ℝ:=
  Real.exp (-|x i|-4*|actualSplitSelfForce A B δ i|)

theorem actual_split_paired_weighted_D(A B:ℝ)(P:actualSplitNaturalParameters A B)
    (x δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B)(i j:Fin N):
    actualSplitDissFloor A B*actualSplitDetWeight A B x δ i*actualSplitDetWeight A B x δ j≤
      pairedEdgeD (actualSplitPairedSlope A B x δ) i j:=by
  have F:=actual_split_paired_weighted_D_row A B P x δ OK i j
  unfold actualSplitDetWeight
  have L:Real.exp (-|x i|-4*|actualSplitSelfForce A B δ i|)*
      Real.exp (-|x j|-4*|actualSplitSelfForce A B δ j|)≤
      Real.exp (-4*|actualSplitSelfForce A B δ i|)*Real.exp (-|x j-x i|):=by
    rw [←Real.exp_add,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [abs_sub (x j) (x i),abs_nonneg (actualSplitSelfForce A B δ j)]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left L (actual_split_diss_floor_pos A B P).le).trans (by rw [←mul_assoc];exact F)

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
