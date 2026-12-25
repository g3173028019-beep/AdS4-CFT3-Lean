import AdS4CFT3.StripRTCutoff
/-! # Two-strip candidate RT phase transition.
For two parallel non-overlapping strips, comparing the disconnected and
nested connected pairings of the four boundary components. The area of
each constituent strip is the calibrated minimum in the two-graph class.
The same local counterterms cancel between the two pairings.
No claim about arbitrary non-translation-invariant surfaces is used. -/
noncomputable section
namespace AdS4CFT3.StripRT
open Real
def finiteArea (w:ℝ):ℝ := -4*widthConstant^2/w
def disconnected (a b:ℝ):ℝ := finiteArea a+finiteArea b
def connected (a b d:ℝ):ℝ := finiteArea d+finiteArea (a+b+d)
def mutualInfo (a b d:ℝ):ℝ := disconnected a b-min (disconnected a b) (connected a b d)

theorem finiteArea_is_min {w:ℝ}(hw:0<w):
    stripArea (optimalDepth w) turnSlope turnSlope=finiteArea w :=
  (exact_strip_min hw).2.2

theorem candidate_mutualInfo (a b d:ℝ):
    mutualInfo a b d=max 0 (disconnected a b-connected a b d):=by
  unfold mutualInfo
  rcases le_total (disconnected a b) (connected a b d) with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),sub_self]
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]

theorem area_gap_factor {a b d:ℝ}(ha:0<a)(hb:0<b)(hd:0<d):
    disconnected a b-connected a b d =
      4*widthConstant^2*(a*b*(a+b+2*d)-(a+b)*d*(a+b+d))/
        (a*b*d*(a+b+d)) := by
  unfold disconnected connected finiteArea
  field_simp [ha.ne',hb.ne',hd.ne',show a+b+d≠0 by positivity]
  <;> ring

theorem connected_preferred_iff {a b d:ℝ}(ha:0<a)(hb:0<b)(hd:0<d):
    connected a b d<disconnected a b ↔ (a+b)*d*(a+b+d)<a*b*(a+b+2*d) := by
  have h:=area_gap_factor ha hb hd
  have hp:0<4*widthConstant^2:=by have :=widthConstant_pos;positivity
  have hq:0<a*b*d*(a+b+d):=by positivity
  rw [←sub_pos,h,div_pos_iff_of_pos_right hq,mul_pos_iff_of_pos_left hp,sub_pos]

theorem mutual_positive_iff {a b d:ℝ}(ha:0<a)(hb:0<b)(hd:0<d):
    0<mutualInfo a b d ↔ (a+b)*d*(a+b+d)<a*b*(a+b+2*d) := by
  rw [candidate_mutualInfo,lt_max_iff]
  simp only [lt_self_iff_false,false_or,sub_pos]
  exact connected_preferred_iff ha hb hd

def critical : ℝ := (Real.sqrt 5-1)/2
theorem critical_pos : 0<critical :=by
  unfold critical
  have h:1<Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith

theorem equal_strip_transition {w d:ℝ}(hw:0<w)(hd:0<d):
    0<mutualInfo w w d ↔ d/w<critical :=by
  rw [mutual_positive_iff hw hw hd]
  unfold critical
  rw [div_lt_iff₀ hw]
  have E:((w+w)*d*(w+w+d)<w*w*(w+w+2*d)) ↔ d^2+w*d<w^2 :=by
    constructor
    · intro h
      have h':0<2*w*(w^2-w*d-d^2):=by nlinarith
      exact by nlinarith [(mul_pos_iff_of_pos_left (by positivity : 0<2*w)).mp h']
    · intro h
      nlinarith [mul_pos (by positivity : 0<2*w) (show 0<w^2-w*d-d^2 by linarith)]
  rw [E]
  have hS:0<Real.sqrt 5:=by positivity
  have hsq:Real.sqrt 5^2=(5:ℝ):=Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    by_contra! hc
    have hprod:0≤(2*d+w-Real.sqrt 5*w)*(2*d+w+Real.sqrt 5*w):=by
      apply mul_nonneg <;> nlinarith
    nlinarith [congrArg (fun t:ℝ=>t*w^2) hsq]
  · intro h
    have hprod:0<(Real.sqrt 5*w-(2*d+w))*(2*d+w+Real.sqrt 5*w):=by
      apply mul_pos <;> nlinarith
    nlinarith [congrArg (fun t:ℝ=>t*w^2) hsq]

theorem equal_strip_disconnected {w d:ℝ}(hw:0<w)(hd:0<d):
    mutualInfo w w d=0 ↔ critical≤d/w :=by
  have hn:0≤mutualInfo w w d:=by rw [candidate_mutualInfo];exact le_max_left _ _
  rw [←not_lt,←equal_strip_transition hw hd]
  exact ⟨fun h hp=>by linarith,fun h=>le_antisymm (not_lt.mp h) hn⟩

#print axioms connected_preferred_iff
#print axioms equal_strip_transition
#print axioms equal_strip_disconnected
end AdS4CFT3.StripRT
