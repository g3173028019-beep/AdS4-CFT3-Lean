import AdS4CFT3.ThermalConeQuartic

/-! Exact spectral-parameter Cauchy mass after transverse projection.
Its formula is continuous away from the cone vertex and yields a uniform
bound through the null grazing directions. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

def chordSize (a b:ℝ):ℝ:=Real.sqrt (a^2+b^2)
def nullProfile (a b:ℝ):ℝ:=Real.pi*Real.sqrt ((chordSize a b+a)/2)/chordSize a b
lemma chordSize_sq (a b:ℝ):(chordSize a b)^2=a^2+b^2:=Real.sq_sqrt (by positivity)
lemma size_gt_abs {a b:ℝ}(hb:0<b):|a|<chordSize a b:=by
  apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp;rw[sq_abs,Real.sq_sqrt (by positivity:(0:ℝ)≤a^2+b^2)];linarith[sq_pos_of_pos hb]
lemma cauchyQuartic_norm {a b:ℝ}(hb:0<b):
    (∫x:ℝ,cauchyWindow a b (x^2))=nullProfile a b:=by
  let R:=chordSize a b;let L:=Real.sqrt R;let Q:=Real.sqrt (2-2*a/R)
  have S:=size_gt_abs (a:=a) hb;have A:a<R:=(le_abs_self a).trans_lt S;have P:0<R:=(abs_nonneg a).trans_lt S
  have T:0<2-2*a/R:=by apply sub_pos.mpr;apply (div_lt_iff₀ P).mpr;linarith
  have Qp:0<Q:=Real.sqrt_pos.mpr T
  have Lp:0<L:=Real.sqrt_pos.mpr P
  have LS:L^2=R:=Real.sq_sqrt P.le;have QS:Q^2=2-2*a/R:=Real.sq_sqrt T.le;have RS:R^2=a^2+b^2:=chordSize_sq a b
  have D(u:ℝ):((L*u)^2-a)^2+b^2=R^2*quarticDen Q u:=by
    unfold quarticDen;rw[mul_pow,LS,QS];field_simp[P.ne'];linear_combination -RS
  have F(u:ℝ):cauchyWindow a b ((L*u)^2)=(b/R^2)*quarticWeight Q u:=by unfold cauchyWindow quarticWeight;rw[D];simp only[div_eq_mul_inv,mul_inv];ring
  have E:=Measure.integral_comp_mul_left (fun x:ℝ=>cauchyWindow a b (x^2)) L
  simp only[F,integral_const_mul,quartic_integral Qp,abs_of_pos (inv_pos.mpr Lp),smul_eq_mul] at E
  have H:0≤L*b/(R*Q):=by positivity
  have K:(L*b/(R*Q))^2=(R+a)/2:=by
    rw[div_pow,mul_pow,mul_pow,LS,QS];field_simp[P.ne',show 2*R-2*a≠0 by linarith];nlinarith [RS]
  have Z:Real.sqrt ((R+a)/2)=L*b/(R*Q):=by rw[←K,Real.sqrt_sq H]
  change (∫x:ℝ,cauchyWindow a b (x^2))=Real.pi*Real.sqrt ((R+a)/2)/R
  rw[Z];field_simp[Lp.ne',P.ne',Qp.ne'] at E ⊢;linear_combination -E

lemma nullProfile_nonneg (a b:ℝ):0≤nullProfile a b:=by unfold nullProfile chordSize;positivity
lemma nullProfile_le {a b:ℝ}(hb:0<b):nullProfile a b≤Real.pi*(chordSize a b)^(-(1/2):ℝ):=by
  have S:=size_gt_abs (a:=a) hb;have P:0<chordSize a b:=(abs_nonneg a).trans_lt S
  have R:Real.sqrt ((chordSize a b+a)/2)≤Real.sqrt (chordSize a b):=Real.sqrt_le_sqrt (by linarith [le_abs_self a])
  unfold nullProfile;rw[Real.rpow_neg P.le,←Real.sqrt_eq_rpow]
  have H:Real.pi*Real.sqrt (chordSize a b)/chordSize a b=Real.pi*(Real.sqrt (chordSize a b))⁻¹:=by
    field_simp[P.ne',(Real.sqrt_pos.mpr P).ne'];exact Real.sq_sqrt P.le
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left R Real.pi_pos.le) P.le).trans_eq H

lemma nullProfile_cont {a b:ℝ}(h:chordSize a b≠0):ContinuousAt (fun p:ℝ×ℝ=>nullProfile p.1 p.2) (a,b):=by
  unfold nullProfile chordSize at *;fun_prop
lemma profile_real {a:ℝ}(h:a≠0):nullProfile a 0=if 0<a then Real.pi*a^(-(1/2):ℝ) else 0:=by
  have R:chordSize a 0=|a|:=by simp[chordSize,Real.sqrt_sq_eq_abs]
  unfold nullProfile;rw[R];by_cases P:0<a
  · rw[if_pos P,abs_of_pos P,show (a+a)/2=a by ring,Real.rpow_neg P.le,←Real.sqrt_eq_rpow];field_simp[P.ne',(Real.sqrt_pos.mpr P).ne'];exact Real.sq_sqrt P.le
  · have N:a<0:=lt_of_le_of_ne (le_of_not_gt P) h
    rw[if_neg P,abs_of_neg N,neg_add_cancel,zero_div,Real.sqrt_zero,mul_zero,zero_div]

#print axioms cauchyQuartic_norm
#print axioms nullProfile_le
end
end AdS4CFT3.Scalar.Thermal
