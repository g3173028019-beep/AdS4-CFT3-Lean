import AdS4CFT3.RenyiRNCapacity
/-! # One construction for every simple real Euclidean RN exterior in the comparison domain
Reuses the singular fixed-point theorem. The charge enters through the actual
factorized lapse, not a perturbation about Q=0 or a family of trial profiles. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.RN
open Real Filter Set
open scoped Topology
def kick {H M Q:ℝ}(b:Bolt H M Q)(r v:ℝ):=v+gain b r*(r^4-v^2)
def box {H M Q:ℝ}(b:Bolt H M Q):Average.Box where
  lo:=H^2
  up:=fun t=>Neutral.rad (K b) H t^2
  rhs:=fun t=>kick b (Neutral.rad (K b) H t)
  upC:=(Neutral.radC (Kpos b) H).pow 2
  rhsC:=by
    have c:Continuous (fun p:ℝ×ℝ=>Neutral.rad (K b) H p.1):=(Neutral.radC (Kpos b) H).comp continuous_fst
    have p:Continuous (fun z:ℝ×ℝ=>cubic H M (Neutral.rad (K b) H z.1)):=(cubicC H M).comp c
    have z:∀t:ℝ×ℝ,K b*cubic H M (Neutral.rad (K b) H t.1)≠0:=fun t=>mul_ne_zero (Kpos b).ne' (cubic_pos b (Neutral.rad_ge _ _ _)).ne'
    unfold kick gain;fun_prop (disch:=exact z)
  upMono:=by intro s hs t ht st;exact pow_le_pow_left₀ (b.positive.le.trans (Neutral.rad_ge ..)) (Neutral.radMono (Kpos b) H hs ht st) _
  zero:=by simp [Neutral.rad,zero_rpow (inv_ne_zero (Kpos b).ne')]
  lower:=by
    intro t _;let r:=Neutral.rad (K b) H t;have hr:H≤r:=Neutral.rad_ge ..;have H4:=pow_le_pow_left₀ b.positive.le hr 4
    change H^2≤kick b r (H^2);unfold kick;linarith [mul_nonneg (control b hr).1 (show 0≤r^4-(H^2)^2 by nlinarith)]
  upper:=by intro t _;unfold kick;ring_nf;exact le_rfl
  nondec:=by
    intro t _ x hx y hy xy
    let r:=Neutral.rad (K b) H t;have hr:H≤r:=Neutral.rad_ge ..;have h:=control b hr
    have sx:x≤r^2:=hx.2;have sy:y≤r^2:=hy.2
    have pos:0≤1-gain b r*(x+y):=by nlinarith [mul_nonneg h.1 (show 0≤2*r^2-(x+y) by linarith),h.2]
    change kick b r x≤kick b r y;unfold kick;nlinarith [mul_nonneg (sub_nonneg.mpr xy) pos]
def v {H M Q:ℝ}(b:Bolt H M Q)(r:ℝ):=Average.value (box b) (Neutral.time (K b) H r)
lemma vM {H M Q:ℝ}(b:Bolt H M Q):Measurable (v b):=by
  apply (Average.valueM _).comp;unfold Neutral.time;fun_prop
lemma v_range {H M Q r:ℝ}(b:Bolt H M Q)(hr:H<r):H^2≤v b r ∧ v b r≤r^2:=by
  have t:0≤Neutral.time (K b) H r:=(rpow_pos_of_pos (sub_pos.mpr hr) _).le
  have z:=Average.value_bound (box b) _ t
  change H^2≤v b r ∧ v b r≤Neutral.rad (K b) H (Neutral.time (K b) H r)^2 at z
  rwa [Neutral.inverse (Kpos b) hr] at z
theorem vD {H M Q r:ℝ}(b:Bolt H M Q)(hr:H<r):
    HasDerivAt (v b) ((r^4-(v b r)^2)/(r^2*f M Q r)) r:=by
  have rp:=b.positive.trans hr;have a:=sub_pos.mpr hr
  have t:0<Neutral.time (K b) H r:=rpow_pos_of_pos a _
  have d:=((hasDerivAt_id' r).sub_const H).rpow_const (p:=K b) (Or.inl a.ne')
  apply ((Average.valueD (box b) t).comp r d).congr_deriv
  change (kick b (Neutral.rad (K b) H (Neutral.time (K b) H r)) (v b r)-v b r)/Neutral.time (K b) H r*(1*K b*(r-H)^(K b-1))=_
  rw [Neutral.inverse (Kpos b) hr,factor b rp];unfold kick gain Neutral.time;rw [rpow_sub a _ _,rpow_one]
  field_simp [a.ne',(Kpos b).ne',(cubic_pos b hr.le).ne',(rpow_pos_of_pos a (K b)).ne'] <;> ring
end AdS4CFT3.Renyi.Shape.RN
