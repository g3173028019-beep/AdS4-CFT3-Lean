import AdS4CFT3.TwistedABJMActualSplitDiagonalHandleResidue
import AdS4CFT3.TwistedABJMActualSplitUniformAngleKernel
/-!
# Uniform actual row normalization of the angular Jacobian

The true dissipative slope at any radial t is no larger than
its diagonal value at the same angle, including collapsed
doublets. At an averaged angle its diagonal value is bounded
by a fixed multiple of either endpoint's diagonal value.
This is sharper than a bound by exp(2|Rii|) and removes the
self-wall scale from the entire signless angular Hessian.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Complex
variable {N:ℕ}

theorem actual_split_diss_radial_max(a b t v:ℝ)(P:actualSplitNaturalParameters a b)
    (V:v∈actualSplitAllowedAngles a b):
    -(actualSplitNaturalSlope a b (actualFixedAngleLogPoint v t)).im≤
      actualSplitDiagonalDiss a b v:=by
  let s:=actualFixedAngleLogPoint v t
  let U:=Real.sin a-Real.sin v
  let L:=Real.sin b+Real.sin v
  let c:=Real.cosh t
  let A:=Real.sin a
  let B:=Real.sin b
  let y:=Real.sin v
  have Si:s.im=v:=by simp [s,actualFixedAngleLogPoint,Complex.mul_im]
  have Sr:s.re=t:=by simp [s,actualFixedAngleLogPoint,Complex.mul_re]
  have S:actualSplitNaturalStrip a b s:=(actual_split_allowed_angle_strip a b t v).mpr V
  have T:=actual_split_natural_trig a b P s S
  rw [Si] at T
  have U0:0<U:=by dsimp [U];linarith [T.2.2]
  have L0:0<L:=by dsimp [L];linarith [T.2.1]
  have Ac:0<A:=Real.sin_pos_of_pos_of_lt_pi P.1 (by linarith [P.2.1,Real.pi_pos])
  have Bc:0<B:=Real.sin_pos_of_pos_of_lt_pi P.2.2.1 (by linarith [P.2.2.2,Real.pi_pos])
  have A1:A≤1:=Real.sin_le_one a
  have B1:B≤1:=Real.sin_le_one b
  have y1:y≤1:=Real.sin_le_one v
  have y0:-1≤y:=Real.neg_one_le_sin v
  have c1:1≤c:=Real.one_le_cosh t
  let dn:=Complex.normSq (Complex.sinh s-I*(Real.sin a:ℂ))
  let nm:=Complex.normSq (Complex.sinh s+I*(Real.sin b:ℂ))
  have DN:0<dn:=Complex.normSq_pos.mpr (actual_split_natural_factor_nonzero a b P s S).2
  have NM:0<nm:=Complex.normSq_pos.mpr (actual_split_natural_factor_nonzero a b P s S).1
  have DE:dn=U^2+(c-1)*(c+1-2*A*y):=by
    unfold dn
    rw [actual_split_wall_den_normSq a s,Si,Sr]
  have NE:nm=L^2+(c-1)*(c+1+2*B*y):=by
    unfold nm s
    rw [Complex.normSq_eq_norm_sq,actual_split_sinh_shift_norm_sq t v (Real.sin b)]
    dsimp [s,L,c,B,y]
    ring
  have dlim:((A*c-y)*U)≤dn:=by
    rw [DE]
    have M:0≤c+1-A*y-A^2:=by
      nlinarith [mul_le_mul_of_nonneg_left y1 Ac.le,
        mul_le_mul_of_nonneg_left A1 Ac.le]
    have E:=mul_nonneg (sub_nonneg.mpr c1) M
    dsimp [U,A,y] at E ⊢
    nlinarith
  have nlim:((y+B*c)*L)≤nm:=by
    rw [NE]
    have M:0≤c+1+B*y-B^2:=by
      nlinarith [mul_le_mul_of_nonneg_left y0 Bc.le,
        mul_le_mul_of_nonneg_left B1 Bc.le]
    have E:=mul_nonneg (sub_nonneg.mpr c1) M
    dsimp [L,B,y] at E ⊢
    nlinarith
  have dfrac:(A*c-y)/dn≤1/U:=by
    apply (div_le_div_iff₀ DN U0).mpr
    simpa only [one_mul] using dlim
  have nfrac:(y+B*c)/nm≤1/L:=by
    apply (div_le_div_iff₀ NM L0).mpr
    simpa only [one_mul] using nlim
  rw [actual_split_diagonal_diss_formula a b v P V]
  unfold actualSplitNaturalSlope
  rw [Complex.sub_im,actual_split_natural_slope_numerator_im a b P s S,
    actual_split_natural_slope_denominator_im a b P s S,Si,Sr]
  change -(-Real.cos v*(y+B*c)/nm-Real.cos v*(A*c-y)/dn)≤Real.cos v*(1/U+1/L)
  have E:=mul_le_mul_of_nonneg_left (add_le_add dfrac nfrac) T.1.le
  convert E using 1 <;>ring

lemma actual_split_sin_gap_recip_upper {a v:ℝ}
    (aL:-(Real.pi/2)≤a)(aU:a≤Real.pi/2)(vL:-(Real.pi/2)≤v)(va:v<a):
    Real.cos v/(Real.sin a-Real.sin v)≤Real.pi/(a-v):=by
  let h:ℝ:=(a-v)/2
  let m:ℝ:=(a+v)/2
  have h0:0<h:=by dsimp [h];linarith
  have h1:h≤Real.pi/2:=by dsimp [h];linarith
  have m0:|m|≤Real.pi/2-h:=by
    apply abs_le.mpr
    dsimp [m,h]
    constructor <;>linarith
  have CS:Real.sin h≤Real.cos m:=by
    calc
      _=Real.cos (Real.pi/2-h):=(Real.cos_pi_div_two_sub h).symm
      _≤Real.cos |m|:=Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) m0
      _=Real.cos m:=Real.cos_abs m
  have SH:0<Real.sin h:=Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have CM:0<Real.cos m:=SH.trans_le CS
  have C:Real.cos v≤2*Real.cos m:=by
    rw [show v=m-h by dsimp [m,h];ring,Real.cos_sub]
    have E:=mul_le_mul_of_nonneg_left (Real.cos_le_one h) CM.le
    have F:=mul_le_mul_of_nonneg_right (Real.sin_le_one m) SH.le
    linarith
  have Z:(a-v)/Real.pi≤Real.sin h:=by
    have E:=Real.mul_le_sin h0.le h1
    convert E using 1 <;> dsimp [h] <;> ring
  rw [Real.sin_sub_sin]
  change Real.cos v/(2*Real.sin h*Real.cos m)≤_
  calc
    _≤(2*Real.cos m)/(2*Real.sin h*Real.cos m):=
      div_le_div_of_nonneg_right C (by positivity)
    _=1/Real.sin h:=by field_simp [SH.ne',CM.ne'] <;> ring
    _≤Real.pi/(a-v):=by
      apply (div_le_div_iff₀ SH (sub_pos.mpr va)).mpr
      have E: a-v≤Real.pi*Real.sin h:=by simpa [mul_comm] using (div_le_iff₀ Real.pi_pos).mp Z
      simpa only [one_mul] using E

lemma actual_split_sin_gap_recip_lower {a v:ℝ}
    (v0:0≤v)(aU:a≤Real.pi/2)(va:v<a):
    1/(a-v)≤Real.cos v/(Real.sin a-Real.sin v):=by
  let h:ℝ:=(a-v)/2
  let m:ℝ:=(a+v)/2
  have h0:0<h:=by dsimp [h];linarith
  have m0:0≤m:=by dsimp [m];linarith
  have vm:v≤m:=by dsimp [m];linarith
  have m1:m<Real.pi/2:=by dsimp [m];linarith
  have CM:0<Real.cos m:=Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],m1⟩
  have C:Real.cos m≤Real.cos v:=Real.cos_le_cos_of_nonneg_of_le_pi v0 (by linarith [Real.pi_pos]) vm
  have SH:0<Real.sin h:=Real.sin_pos_of_pos_of_lt_pi h0 (by dsimp [h];linarith [Real.pi_pos])
  have SIN:Real.sin h≤h:=Real.sin_le h0.le
  rw [Real.sin_sub_sin]
  change _≤Real.cos v/(2*Real.sin h*Real.cos m)
  apply (div_le_div_iff₀ (sub_pos.mpr va) (show 0<2*Real.sin h*Real.cos m by positivity)).mpr
  have Z:=mul_le_mul_of_nonneg_right SIN (show 0≤2*Real.cos m by positivity)
  have W:=mul_le_mul_of_nonneg_right C (sub_nonneg.mpr va.le)
  dsimp [h] at Z
  nlinarith only [Z,W]

def actualSplitAngularRowRatio(a b:ℝ):ℝ:=2*Real.pi*(1+max (a/b) (b/a))

theorem actual_split_diss_diagonal_avg_ratio(a b:ℝ)(P:actualSplitNaturalParameters a b)
    (x y:ℝ)(X:x∈actualSplitAllowedAngles a b)(Y:y∈actualSplitAllowedAngles a b):
    actualSplitDiagonalDiss a b ((x+y)/2)≤actualSplitAngularRowRatio a b*
      actualSplitDiagonalDiss a b x:=by
  let v:ℝ:=(x+y)/2
  have V:v∈actualSplitAllowedAngles a b:=⟨by dsimp [v];linarith [X.1,Y.1],
    by dsimp [v];linarith [X.2,Y.2]⟩
  have vL:-(Real.pi/2)≤v:=by linarith [V.1,P.2.2.2]
  have xL:-(Real.pi/2)≤x:=by linarith [X.1,P.2.2.2]
  have T:=actual_split_natural_trig a b P (actualFixedAngleLogPoint x 0)
    ((actual_split_allowed_angle_strip a b 0 x).mpr X)
  have SI:(actualFixedAngleLogPoint x 0).im=x:=by simp [actualFixedAngleLogPoint,Complex.mul_im]
  rw [SI] at T
  have U0:0<Real.sin a-Real.sin x:=by linarith [T.2.2]
  have L0:0<Real.sin b+Real.sin x:=by linarith [T.2.1]
  have A:=actual_split_sin_gap_recip_upper (a:=a) (v:=v) (by linarith [P.1,Real.pi_pos])
    P.2.1 vL V.2
  have B:=actual_split_sin_gap_recip_upper (a:=b) (v:=-v) (by linarith [P.2.2.1,Real.pi_pos])
    P.2.2.2 (by linarith [V.2,P.2.1]) (by linarith [V.1])
  rw [Real.cos_neg,Real.sin_neg,sub_neg_eq_add,sub_neg_eq_add] at B
  have avgCap:actualSplitDiagonalDiss a b v≤
      Real.pi/(a-v)+Real.pi/(b+v):=by
    rw [actual_split_diagonal_diss_formula a b v P V,mul_add,mul_one_div,mul_one_div]
    exact add_le_add A B
  have D0:0<actualSplitDiagonalDiss a b x:=actual_split_natural_slope_strict_dissipation a b P _
    ((actual_split_allowed_angle_strip a b 0 x).mpr X)
  have xCap:1/(a-x)+1/(b+x)≤(1+max (a/b) (b/a))*actualSplitDiagonalDiss a b x:=by
    by_cases H:0≤x
    · have J:1/(a-x)≤actualSplitDiagonalDiss a b x:=by
        rw [actual_split_diagonal_diss_formula a b x P X,mul_add,mul_one_div,mul_one_div]
        exact (actual_split_sin_gap_recip_lower H P.2.1 X.2).trans
          (le_add_of_nonneg_right (div_nonneg T.1.le L0.le))
      have K:1/a≤actualSplitDiagonalDiss a b x:=
        (div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr X.2) (by linarith)).trans J
      have E:1/(b+x)≤(a/b)*actualSplitDiagonalDiss a b x:=by
        calc
          _≤1/b:=div_le_div_of_nonneg_left (by norm_num) P.2.2.1 (by linarith)
          _=(a/b)*(1/a):=by field_simp [P.1.ne',P.2.2.1.ne']
          _≤_:=mul_le_mul_of_nonneg_left K (div_nonneg P.1.le P.2.2.1.le)
      have M:1/(b+x)≤max (a/b) (b/a)*actualSplitDiagonalDiss a b x:=
        E.trans (mul_le_mul_of_nonneg_right (le_max_left ..) D0.le)
      linarith
    · have J:1/(b+x)≤actualSplitDiagonalDiss a b x:=by
        rw [actual_split_diagonal_diss_formula a b x P X,mul_add,mul_one_div,mul_one_div]
        have K:=actual_split_sin_gap_recip_lower (v:=-x) (by linarith) P.2.2.2
          (by linarith [X.1])
        rw [Real.cos_neg,Real.sin_neg,sub_neg_eq_add,sub_neg_eq_add] at K
        exact K.trans (le_add_of_nonneg_left (div_nonneg T.1.le U0.le))
      have K:1/b≤actualSplitDiagonalDiss a b x:=
        (div_le_div_of_nonneg_left (by norm_num) (by linarith [X.1]) (by linarith)).trans J
      have E:1/(a-x)≤(b/a)*actualSplitDiagonalDiss a b x:=by
        calc
          _≤1/a:=div_le_div_of_nonneg_left (by norm_num) P.1 (by linarith)
          _=(b/a)*(1/b):=by field_simp [P.1.ne',P.2.2.1.ne']
          _≤_:=mul_le_mul_of_nonneg_left K (div_nonneg P.2.2.1.le P.1.le)
      have M:1/(a-x)≤max (a/b) (b/a)*actualSplitDiagonalDiss a b x:=
        E.trans (mul_le_mul_of_nonneg_right (le_max_right ..) D0.le)
      linarith
  have H1:Real.pi/(a-v)≤(2*Real.pi)/(a-x):=by
    apply (div_le_div_iff₀ (sub_pos.mpr V.2) (sub_pos.mpr X.2)).mpr
    dsimp [v]
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr Y.2)]
  have H2:Real.pi/(b+v)≤(2*Real.pi)/(b+x):=by
    apply (div_le_div_iff₀ (show 0<b+v by linarith [V.1]) (show 0<b+x by linarith [X.1])).mpr
    dsimp [v]
    nlinarith [mul_pos Real.pi_pos (show 0<b+y by linarith [Y.1])]
  calc
    _≤Real.pi/(a-v)+Real.pi/(b+v):=avgCap
    _≤(2*Real.pi)/(a-x)+(2*Real.pi)/(b+x):=add_le_add H1 H2
    _=2*Real.pi*(1/(a-x)+1/(b+x)):=by ring
    _≤_:=by
      unfold actualSplitAngularRowRatio
      calc
        _≤(2*Real.pi)*((1+max (a/b) (b/a))*actualSplitDiagonalDiss a b x):=
          mul_le_mul_of_nonneg_left xCap (mul_nonneg (by norm_num) Real.pi_pos.le)
        _=_:=by ring

theorem actual_split_dissipation_row_ratio(a b:ℝ)(P:actualSplitNaturalParameters a b)
    (x δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N a b)(i j:Fin N):
    pairedEdgeD (actualSplitPairedSlope a b x δ) i j≤
      actualSplitAngularRowRatio a b*pairedEdgeD (actualSplitPairedSlope a b x δ) i i:=by
  change -(actualSplitNaturalSlope a b (actualFixedAngleLogPoint
    (actualPairedAngleAvg δ i j) (actualPairedRadialDiff x i j))).im≤_
  have E:pairedEdgeD (actualSplitPairedSlope a b x δ) i i=actualSplitDiagonalDiss a b (δ i):=by
    unfold pairedEdgeD actualSplitPairedSlope actualSplitDiagonalDiss
    simp only [Matrix.of_apply]
    rw [show actualPairedAngleAvg δ i i=δ i by unfold actualPairedAngleAvg;ring,
      show actualPairedRadialDiff x i i=0 by simp [actualPairedRadialDiff]]
  rw [E]
  exact (actual_split_diss_radial_max a b _ _ P (actual_split_paired_angle_allowed_avg a b δ OK i j)).trans
    (actual_split_diss_diagonal_avg_ratio a b P _ _ (OK i) (OK j))

#print axioms actual_split_diss_radial_max
#print axioms actual_split_dissipation_row_ratio
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
