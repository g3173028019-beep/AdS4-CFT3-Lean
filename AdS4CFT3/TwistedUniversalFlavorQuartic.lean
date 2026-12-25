import AdS4CFT3.TwistedUniversalFlavorLocus
/-! # Exact quartic release from the universal magnetic stationary branches
In the two independent SU(2) angular splitting plane the continuum
functional has no quadratic response; its entire excess is a positive
factor times (a²-b²)². Both flat lines and the leading transverse
quartic coefficient follow without differentiating a large-N limit. -/
noncomputable section
namespace AdS4CFT3.Twisted.UniversalFlavor
open Charges Real Filter
open scoped Topology
def angular (d a b:ℝ):Charges:=⟨d+a,d-a,d+b,d-b⟩
def entropyShape (D:Charges):ℝ:=Real.sqrt D.prod*weighted D (equalCharges 1)
theorem angular_pos {d a b:ℝ}(ha:|a|<d)(hb:|b|<d):(angular d a b).positive:=by
  rw [abs_lt] at ha hb;change 0<d+a ∧ 0<d-a ∧ 0<d+b ∧ 0<d-b;exact ⟨by linarith [ha.1],by linarith [ha.2],by linarith [hb.1],by linarith [hb.2]⟩
theorem positive_piece {d a:ℝ}(h:|a|<d):0<d^2-a^2:=by
  rw [abs_lt] at h;rw [sq_sub_sq];exact mul_pos (by linarith [h.2]) (by linarith [h.1])
theorem coefficient {D:Charges}(h:D.positive)(hs:D.sum=2*Real.pi)(N:ℕ):
    (-2)*leadingIndex D halves N=((N:ℝ)*Real.sqrt N*Real.sqrt 2/3)*entropyShape D:=by
  have e:weighted D halves=weighted D (equalCharges 1)/2:=by unfold weighted halves equalCharges;ring
  rw [twisted_index h hs (show halves.sum=2 by norm_num [halves,equalCharges,sum]),e,Real.sqrt_mul (by norm_num:(0:ℝ)≤2)];unfold entropyShape;ring
theorem angular_value {d a b:ℝ}(ha:|a|<d)(hb:|b|<d):
    entropyShape (angular d a b)=2*d*(Real.sqrt (d^2-a^2)/Real.sqrt (d^2-b^2)+Real.sqrt (d^2-b^2)/Real.sqrt (d^2-a^2)):=by
  let A:=d^2-a^2;let B:=d^2-b^2
  have hpA:0<A:=positive_piece ha;have hpB:0<B:=positive_piece hb
  have ca:0<Real.sqrt A:=Real.sqrt_pos.mpr hpA;have cb:0<Real.sqrt B:=Real.sqrt_pos.mpr hpB
  have n: (angular d a b).prod=A*B:=by unfold angular prod A B;ring
  have P(x:ℝ)(hx:|x|<d):1/(d+x)+1/(d-x)=2*d/(d^2-x^2):=by
    have p:=positive_piece hx;rw [abs_lt] at hx
    field_simp [show d+x≠0 by linarith [hx.1],show d-x≠0 by linarith [hx.2],p.ne'];ring
  have w:weighted (angular d a b) (equalCharges 1)=2*d/A+2*d/B:=by
    change 1/(d+a)+1/(d-a)+1/(d+b)+1/(d-b)=_;rw [add_assoc (1/(d+a)+1/(d-a)),P a ha,P b hb]
  unfold entropyShape;rw [n,w,Real.sqrt_mul hpA.le]
  change Real.sqrt A*Real.sqrt B*(2*d/A+2*d/B)=2*d*(Real.sqrt A/Real.sqrt B+Real.sqrt B/Real.sqrt A)
  rw [←Real.sq_sqrt hpA.le,←Real.sq_sqrt hpB.le]
  rw [Real.sqrt_sq ca.le,Real.sqrt_sq cb.le];field_simp;ring
theorem quartic_exact {d a b:ℝ}(ha:|a|<d)(hb:|b|<d):
    let u:=Real.sqrt (d^2-a^2);let v:=Real.sqrt (d^2-b^2)
    entropyShape (angular d a b)-4*d=2*d*(a^2-b^2)^2/(u*v*(u+v)^2):=by
  let u:=Real.sqrt (d^2-a^2);let v:=Real.sqrt (d^2-b^2)
  have hu:0<u:=Real.sqrt_pos.mpr (positive_piece ha);have hv:0<v:=Real.sqrt_pos.mpr (positive_piece hb)
  have us:u^2=d^2-a^2:=Real.sq_sqrt (positive_piece ha).le
  have vs:v^2=d^2-b^2:=Real.sq_sqrt (positive_piece hb).le
  rw [angular_value ha hb];change 2*d*(u/v+v/u)-4*d=2*d*(a^2-b^2)^2/(u*v*(u+v)^2)
  rw [show a^2-b^2=(v-u)*(v+u) by nlinarith only [us,vs]];field_simp [hu.ne',hv.ne',(add_pos hu hv).ne',(add_pos hv hu).ne'];ring
theorem flat_angle_iff {d a b:ℝ}(ha:|a|<d)(hb:|b|<d):
    entropyShape (angular d a b)=4*d ↔ a=b ∨ a= -b:=by
  have dp:0<d:=(abs_nonneg a).trans_lt ha
  have u:=Real.sqrt_pos.mpr (positive_piece ha);have v:=Real.sqrt_pos.mpr (positive_piece hb)
  rw [←sub_eq_zero,quartic_exact ha hb]
  have hn:Real.sqrt (d^2-a^2)*Real.sqrt (d^2-b^2)*(Real.sqrt (d^2-a^2)+Real.sqrt (d^2-b^2))^2≠0:=by positivity
  rw [div_eq_zero_iff,or_iff_left hn,mul_eq_zero,or_iff_right (by positivity:2*d≠0),pow_eq_zero_iff (by decide:2≠0),sq_sub_sq,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg];exact or_comm
#print axioms quartic_exact
#print axioms flat_angle_iff
end AdS4CFT3.Twisted.UniversalFlavor
