import AdS4CFT3.STUBallProfile
/-! # Exact cutoff bulk action for the Euclidean STU solution
The on-shell Einstein trace cancels the kinetic density. The resulting radial
action density is integrated on [0,R²], before adding any counterterm.
All actions below are in units πL²/(2G₄). -/
noncomputable section
namespace AdS4CFT3.STU
open Real MeasureTheory Filter Set
open scoped Topology Interval
def bulk (p y:ℝ) := y*warp p y^2/4*(6/sig p y-3)
def prim (y:ℝ) := 4/(1-y)^3-6/(1-y)^2+2
def bulkPrimitive (p y:ℝ) := prim y-prim (-p*y)
def bulkCut (p y:ℝ) := ∫x in (0:ℝ)..y,bulk p x
lemma trace_on_shell {R T V:ℝ} (hR:R=2*T+4*V) : -R/2+T+V= -V := by linarith
lemma bulk_reduced {p y:ℝ} (hp:-1<p) (hn:p≤0) (hy:0≤y) (hy':y<1) :
    bulk p y=12*y/(1-y)^4-12*p^2*y/(d p y)^4 := by
  have ha:0<d p y:=d_pos hp hn hy'.le
  have ht:0<1-y:=sub_pos.mpr hy'
  have hs:0<sig p y:=sig_pos hp hn hy hy'.le
  unfold bulk;rw [warp_factor ha.ne']
  calc _ = 12*y*(1-(p*f p y^2)^2)/(1-y)^4 := by
            have h:1-(p*f p y^2)^2=2*sig p y-(sig p y)^2 := by unfold sig;ring
            rw [h];field_simp <;> ring
       _ = _ := by unfold f;field_simp <;> ring
lemma prim_has {y:ℝ} (hy:1-y≠0) : HasDerivAt prim (12*y/(1-y)^4) y := by
  have h:=(hasDerivAt_id' y).const_sub 1
  have H:=(((hasDerivAt_const y (4:ℝ)).div (h.fun_pow 3) (pow_ne_zero 3 hy)).sub ((hasDerivAt_const y (6:ℝ)).div (h.fun_pow 2) (pow_ne_zero 2 hy))).add_const 2
  apply H.congr_deriv;dsimp;field_simp <;> ring
lemma bulkPrimitive_has {p y:ℝ} (hp:-1<p) (hn:p≤0) (hy:0≤y) (hy':y<1) :
    HasDerivAt (bulkPrimitive p) (bulk p y) y := by
  have ht:1-y≠0:=sub_ne_zero.mpr hy'.ne.symm
  have ha:0<d p y:=d_pos hp hn hy'.le
  have ht':1-(-p*y)≠0:=by simpa [d,neg_mul] using ha.ne'
  have H:=(prim_has ht).sub ((prim_has ht').comp y ((hasDerivAt_id' y).const_mul (-p)))
  apply H.congr_deriv;rw [bulk_reduced hp hn hy hy'];unfold d;simp only [neg_mul,sub_neg_eq_add];ring
lemma bulk_integral {p y:ℝ} (hp:-1<p) (hn:p≤0) (hy:0≤y) (hy':y<1) : bulkCut p y=bulkPrimitive p y := by
  have hC:ContinuousOn (bulk p) (uIcc 0 y) := by
    intro x hx;rw [uIcc_of_le hy] at hx
    have hdy:0<d p x:=d_pos hp hn (hx.2.trans hy'.le)
    have htx:0<1-x:=sub_pos.mpr (hx.2.trans_lt hy')
    have hs:0<sig p x:=sig_pos hp hn hx.1 (hx.2.trans hy'.le)
    unfold bulk warp sig f d at *;fun_prop (disch:=positivity)
  unfold bulkCut;rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>by rw [uIcc_of_le hy] at ht;exact bulkPrimitive_has hp hn ht.1 (ht.2.trans_lt hy')) hC.intervalIntegrable]
  simp [bulkPrimitive,prim]

def sphereSq (p y:ℝ) := y*warp p y
def baseJ (y:ℝ) := (1+y)/(1-y)
def drift (p y:ℝ) := -1+4*p*y/(d p y)^2
lemma sub_square {p y:ℝ} (ha:d p y≠0) (ht:1-y≠0) :
    sphereSq p y-baseJ y^2=drift p y := by unfold sphereSq baseJ drift;rw [warp_factor ha];unfold sig f;field_simp <;> ring
lemma rational_remainder {p y:ℝ} (ha:d p y≠0) (hb:d p (y^2)≠0) (ht:1-y≠0) :
    bulkPrimitive p y-sphereSq p y*slope p y/2+baseJ y=(1-p*y)/d p y := by
  have he:prim (-p*y)=4/(d p y)^3-6/(d p y)^2+2 := by simp [prim,d,neg_mul]
  have JS:slope p y=((1+y)*d p y*d p (y^2)-2*p*y*(1-y)^2)/((1-y)*d p y*d p (y^2)) := by
    unfold slope jcorr;field_simp [ht,ha,hb] <;> ring
  have hW:warp p y=4*(1+p)*d p (y^2)/((1-y)^2*d p y^2):=rfl
  unfold bulkPrimitive sphereSq;rw [he,hW,JS];unfold prim baseJ
  field_simp [ha,hb,ht];unfold d;ring
end AdS4CFT3.STU
