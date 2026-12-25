import AdS4CFT3.RenyiRiccatiFixed
import AdS4CFT3.RenyiOrdinaryShape
/-! # Construction of the bounded logarithmic slope on the neutral RN exterior
For H=x_q, set t=(r−H)^q and v=r² f y′/y. The exact Riccati equation is
v′=(r⁴−v²)/(r² f); in t it is (t v)′=v+A(r)(r⁴−v²). The two bounding
profiles are H² and r². The moving-slab fixed point supplies such a v. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.Neutral
open Real Filter Set
open scoped Topology
def poly(H r:ℝ):=r^2+r*H+H^2-1
def A(q H r:ℝ):=1/(q*r*poly H r)
def rad(q H t:ℝ):=H+|t|^(1/q)
def kick(q H r v:ℝ):=v+A q H r*(r^4-v^2)
lemma poly_pos {q r:ℝ}(hq:0<q)(hr:Ordinary.root q≤r):0<poly (Ordinary.root q) r:=by
  let H:=Ordinary.root q;have h:0<H:=Ordinary.root_pos hq
  have b:0<3*H^2-1:=pos_of_mul_pos_right (show 0<q*(3*H^2-1) by rw [Ordinary.root_eq hq];positivity) hq.le
  change H≤r at hr;change 0<poly H r
  unfold poly;nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0≤r+2*H by linarith)]
lemma control {q r:ℝ}(hq:0<q)(hr:Ordinary.root q≤r):0≤A q (Ordinary.root q) r ∧
    2*A q (Ordinary.root q) r*r^2≤1:=by
  let H:=Ordinary.root q;have h:0<H:=Ordinary.root_pos hq;change H≤r at hr
  have hp:=h.trans_le hr;have P:0<poly H r:=poly_pos hq hr
  have eq:q*(3*H^2-1)=2*H:=Ordinary.root_eq hq
  have plus:0<3*q*H-2:=pos_of_mul_pos_left (show 0<(3*q*H-2)*H by nlinarith) h.le
  have z:2*r≤q*poly H r:=by unfold poly;nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0≤q*(r+2*H)-2 by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hr)])]
  change 0≤A q H r ∧ 2*A q H r*r^2≤1;unfold A
  constructor
  · positivity
  · field_simp [hq.ne',hp.ne',P.ne'] <;> nlinarith [mul_nonneg hp.le (sub_nonneg.mpr z)]
lemma rad_ge(q H t:ℝ):H≤rad q H t:=by unfold rad;linarith [Real.rpow_nonneg (abs_nonneg t) (1/q)]
lemma radC {q:ℝ}(hq:0<q)(H:ℝ):Continuous (rad q H):=by
  exact continuous_const.add (continuous_abs.rpow_const (fun _=>Or.inr (one_div_pos.mpr hq).le))
lemma radMono {q:ℝ}(hq:0<q)(H:ℝ):MonotoneOn (rad q H) (Ici 0):=by
  intro s hs t ht st;unfold rad;rw [abs_of_nonneg hs,abs_of_nonneg ht]
  linarith [Real.rpow_le_rpow hs st (one_div_pos.mpr hq).le]
lemma kickC {q:ℝ}(hq:0<q):Continuous (fun p:ℝ×ℝ=>kick q (Ordinary.root q) (rad q (Ordinary.root q) p.1) p.2):=by
  let H:=Ordinary.root q;have c:Continuous (fun p:ℝ×ℝ=>rad q H p.1):=(radC hq H).comp continuous_fst
  have d:∀p:ℝ×ℝ,q*rad q H p.1*poly H (rad q H p.1)≠0:=by
    intro p;exact mul_ne_zero (mul_ne_zero hq.ne' ((Ordinary.root_pos hq).trans_le (rad_ge q H _)).ne') (poly_pos hq (rad_ge q H _)).ne'
  change Continuous (fun p:ℝ×ℝ=>kick q H (rad q H p.1) p.2)
  unfold kick A;have B:Continuous (fun p:ℝ×ℝ=>poly H (rad q H p.1)):=by unfold poly;fun_prop
  fun_prop (disch:=exact d _)
def box(q:ℝ)(hq:0<q):Average.Box where
  lo:=(Ordinary.root q)^2
  up:=fun t=>rad q (Ordinary.root q) t^2
  rhs:=fun t=>kick q (Ordinary.root q) (rad q (Ordinary.root q) t)
  upC:=(radC hq _).pow 2
  rhsC:=kickC hq
  upMono:=by intro s hs t ht st;exact pow_le_pow_left₀ ((Ordinary.root_pos hq).le.trans (rad_ge q _ _)) (radMono hq _ hs ht st) _
  zero:=by simp [rad,Real.zero_rpow (inv_ne_zero hq.ne')]
  lower:=by
    intro t _;let H:=Ordinary.root q;let r:=rad q H t
    have b:H≤r:=rad_ge q H t;have h:0<H:=Ordinary.root_pos hq
    have l:H^4≤r^4:=pow_le_pow_left₀ h.le b 4
    change H^2≤kick q H r (H^2);unfold kick
    have h4:0≤r^4-(H^2)^2:=by nlinarith
    linarith [mul_nonneg (control hq b).1 h4]
  upper:=by intro t _;unfold kick;ring_nf;exact le_rfl
  nondec:=by
    intro t _ a ha b hb hab
    let H:=Ordinary.root q;let r:=rad q H t
    have c:=control hq (rad_ge q H t);change 0≤A q H r ∧ 2*A q H r*r^2≤1 at c
    have h:0≤1-A q H r*(a+b):=by
      have za:a≤r^2:=ha.2;have zb:b≤r^2:=hb.2;nlinarith [mul_nonneg c.1 (show 0≤2*r^2-(a+b) by linarith)]
    change kick q H r a≤kick q H r b;unfold kick;nlinarith [mul_nonneg (sub_nonneg.mpr hab) h]
def time(q H r:ℝ):=(r-H)^q
def slope(q:ℝ)(hq:0<q)(r:ℝ):=Average.value (box q hq) (time q (Ordinary.root q) r)
lemma inverse {q H r:ℝ}(hq:0<q)(hr:H<r):rad q H (time q H r)=r:=by
  unfold rad time;have a:=sub_pos.mpr hr
  rw [abs_of_pos (rpow_pos_of_pos a _),←rpow_mul a.le,show q*(1/q)=1 by field_simp [hq.ne'],rpow_one];ring
lemma range {q r:ℝ}(hq:0<q)(hr:Ordinary.root q<r):(Ordinary.root q)^2≤slope q hq r ∧ slope q hq r≤r^2:=by
  have t:0≤time q (Ordinary.root q) r:=(rpow_pos_of_pos (sub_pos.mpr hr) q).le
  have b:=Average.value_bound (box q hq) _ t
  change (Ordinary.root q)^2≤slope q hq r ∧ slope q hq r≤rad q (Ordinary.root q) (time q (Ordinary.root q) r)^2 at b
  rwa [inverse hq hr] at b
theorem slopeD {q r:ℝ}(hq:0<q)(hr:Ordinary.root q<r):HasDerivAt (slope q hq)
    ((r^4-(slope q hq r)^2)/(r^2*f (Ordinary.mass (Ordinary.root q)) 0 r)) r:=by
  let H:=Ordinary.root q
  have a:0<r-H:=sub_pos.mpr hr
  have rp:0<r:=(Ordinary.root_pos hq).trans hr
  have tp:0<time q H r:=rpow_pos_of_pos a _
  have d:=((hasDerivAt_id' r).sub_const H).rpow_const (p:=q) (Or.inl a.ne')
  apply ((Average.valueD (box q hq) tp).comp r d).congr_deriv
  change (kick q H (rad q H (time q H r)) (slope q hq r)-slope q hq r)/time q H r*(1*q*(r-H)^(q-1))=_
  rw [inverse hq hr];unfold kick A time
  have den:f (Ordinary.mass H) 0 r=(r-H)*poly H r/r:=by unfold f Ordinary.mass poly;field_simp [rp.ne'];ring
  rw [rpow_sub a _ _,rpow_one,den]
  field_simp [tp.ne',a.ne',rp.ne',hq.ne',(poly_pos hq hr.le).ne',(rpow_pos_of_pos a q).ne'] <;> ring
end AdS4CFT3.Renyi.Shape.Neutral
