import AdS4CFT3.HydroElectricRNFiniteKExtremalStaticMixedPassivity
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialStaticResponse
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticFullMatrix
import AdS4CFT3.HydroElectricRNFiniteKExtremalDyonicAdmittance
/-!
# True static extremal all-angle source determinant

The actual unit polar Robin response is real and strictly
negative in the decaying static throat class. The physical
density entry is a positive-weight sum of its two
eigenresponses. The actual mixed transverse magnetic
coefficient is likewise real and strictly negative by the
unweighted extremal mixed energy with zero shear source.
Their product is positive, so the static Hodge potential
chart has no zero determinant at any charge angle,
including pure magnetic.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
open Polar Polar.Extremal ExtremalAxial
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium

theorem ext_static_density_entry_negative {K ν:ℝ} (K0:0<K)
    {Y D P X E Q:ℝ→ℂ}
    (A:StaticOuterRegular K (rootP 3 K) Y D P) (ys:P 0+((rootP 3 K/K:ℝ):ℂ)*Y 0=1)
    (B:StaticOuterRegular K (rootM 3 K) X E Q) (xs:Q 0+((rootM 3 K/K:ℝ):ℂ)*X 0=1):
    let R:=Longitudinal.response 3 (K:ℂ) (ν:ℂ) (rootP 3 K:ℂ) (rootM 3 K:ℂ) (Y 0) (X 0)
    R.densityElectric.re<0∧R.densityElectric.im=0:=by
  let c:=rootP 3 K
  let e:=rootM 3 K
  have ha:0≤(3:ℝ):=by norm_num
  obtain ⟨rp,rm⟩:=roots ha K0.le
  obtain ⟨yp,yr⟩:=static_extremal_unit_response_positive K0 rp A ys
  obtain ⟨xp,xr⟩:=static_extremal_unit_response_positive K0 rm B xs
  have c0:0<c:=(show 0<c0 3 by norm_num [c0]).trans_le (roots_order ha K0.le).2.1
  have e0:e<0:=by
    have N:=root_product ha K0.le
    have ep:e≤0:=(roots_order ha K0.le).1
    by_contra n
    have e1:e=0:=le_antisymm ep (le_of_not_gt n)
    change c*e= -4*3*K at N
    rw [e1,mul_zero] at N
    linarith
  have de:0<c-e:=by linarith
  have ce0:(c:ℂ)≠(e:ℂ):=by exact_mod_cast (show c≠e by linarith)
  have ce:(c:ℂ)-(e:ℂ)≠0:=sub_ne_zero.mpr ce0
  let w₁:ℝ:=(-e)/(c-e)
  let w₂:ℝ:=c/(c-e)
  have w1:0<w₁:=div_pos (neg_pos.mpr e0) de
  have w2:0<w₂:=div_pos c0 de
  have H:(Longitudinal.response 3 (K:ℂ) (ν:ℂ) (c:ℂ) (e:ℂ) (Y 0) (X 0)).densityElectric=
      (w₁:ℂ)*Y 0+(w₂:ℂ)*X 0:=by
    unfold Longitudinal.response w₁ w₂
    push_cast
    field_simp [ce] <;>ring
  have y0:(Y 0).re<0:=by simpa using yp
  have x0:(X 0).re<0:=by simpa using xp
  have yi:(Y 0).im=0:=by simpa using yr
  have xi:(X 0).im=0:=by simpa using xr
  change ((Longitudinal.response 3 (K:ℂ) (ν:ℂ) (c:ℂ) (e:ℂ) (Y 0) (X 0)).densityElectric).re<0∧_
  rw [H]
  constructor
  · simp [Complex.mul_re,Complex.add_re]
    exact add_neg (mul_neg_of_pos_of_neg w1 y0) (mul_neg_of_pos_of_neg w2 x0)
  · simp [Complex.mul_im,yi,xi]

theorem ext_static_transverse_entry_negative {K m:ℝ} {p q:ℂ}
    (K0:0<K) (ch:m^2=4*3*K)
    (P:p.im=0) (Q:q.im=0)
    (M:∀Y P A Q:ℝ→ℂ,StaticMixedPair K m Y P A Q→
      P 0=extResponseYY K p q*Y 0+extResponseYA K m p q*A 0∧
      Q 0=extResponseYA K m p q*Y 0+extResponseAA K p q*A 0):
    (extResponseAA K p q).re<0∧(extResponseAA K p q).im=0:=by
  obtain ⟨Y,E,A,D,B,y0,a0,_⟩:=actual_static_mixed_pair K0 ch 0 1
  have H:=actual_ext_static_transverse_strict K0 ch B y0 a0
  have e:D 0=extResponseAA K p q:=by simpa [y0,a0] using (M Y E A D B).2
  rw [e] at H
  refine ⟨H,?_⟩
  unfold extResponseAA
  simp [Complex.div_im,Complex.mul_im,P,Q]

theorem ext_static_labDen_positive {l u:ℂ} (L:l.re<0) (Li:l.im=0)
    (U:u.re<0) (Ui:u.im=0) {c b:ℝ} (angle:c^2+b^2=1):
    0<(labDen l u c b).re∧(labDen l u c b).im=0:=by
  have lu:=mul_pos_of_neg_of_neg L U
  unfold labDen
  constructor
  · simp [pow_two,Complex.mul_re,Complex.add_re,Complex.mul_im,Li,Ui]
    by_cases c0:c=0
    · have b1:b^2=1:=by rw [c0,zero_pow (by norm_num:2≠0),zero_add] at angle;exact angle
      have e:0<b*b:=by nlinarith
      nlinarith only [mul_pos e lu,c0,b1]
    · have e:0<c*c:=mul_self_pos.mpr c0
      nlinarith only [e,mul_nonneg (mul_self_nonneg b) lu.le]
  · simp [pow_two,Complex.add_im,Complex.mul_im,Complex.mul_re,Li,Ui]

theorem ext_static_labDen_nonzero {l u:ℂ} (L:l.re<0) (Li:l.im=0)
    (U:u.re<0) (Ui:u.im=0) {c b:ℝ} (angle:c^2+b^2=1):labDen l u c b≠0:=by
  have H:0<(labDen l u c b).re:=(ext_static_labDen_positive L Li U Ui angle).1
  intro e
  rw [e,Complex.zero_re] at H
  exact lt_irrefl _ H

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
