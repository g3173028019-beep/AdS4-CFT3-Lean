import AdS4CFT3.PlanarStatic
import AdS4CFT3.RenyiShapeTensorMetric
/-! # The genuinely Lorentzian planar Einstein–Maxwell background and charge normalization
The target is Rμν+3gμν=½(FμλFν{}λ−¼gμν F²), not the imaginary-charge
Euclidean saddle. The static exterior chart is (r,t,x,y), u=1/r. -/
noncomputable section
namespace AdS4CFT3.Planar.BG
open Renyi.Shape.Tensor Graviton Real
def U(a r:ℝ):=r^2-(1+a)/r+a/r^2
def Up(a r:ℝ):=2*r+(1+a)/r^2-2*a/r^3
def Upp(a r:ℝ):=2-2*(1+a)/r^3+6*a/r^4
lemma change_rad {r:ℝ}(z:r≠0)(a:ℝ):U a r=r^2*f a (1/r):=by unfold U f;field_simp [z] <;> ring
lemma UD {r:ℝ}(z:r≠0)(a:ℝ):HasDerivAt (U a) (Up a r) r:=by
  have x:=hasDerivAt_id' r
  apply (((x.fun_pow 2).fun_sub ((hasDerivAt_const r (1+a)).fun_div x z)).fun_add ((hasDerivAt_const r a).fun_div (x.fun_pow 2) (pow_ne_zero _ z))).congr_deriv
  unfold Up;field_simp [z] <;> ring
lemma UpD {r:ℝ}(z:r≠0)(a:ℝ):HasDerivAt (Up a) (Upp a r) r:=by
  have x:=hasDerivAt_id' r
  apply (((x.const_mul 2).fun_add ((hasDerivAt_const r (1+a)).fun_div (x.fun_pow 2) (pow_ne_zero _ z))).fun_sub ((hasDerivAt_const r (2*a)).fun_div (x.fun_pow 3) (pow_ne_zero _ z))).congr_deriv
  unfold Upp;field_simp [z] <;> ring
lemma exterior {a r:ℝ}(ht:a<3)(hr:1<r):0<U a r:=by
  have p:=zero_lt_one.trans hr
  rw [change_rad p.ne'];exact mul_pos (sq_pos_of_pos p) (positive ht (by positivity) ((div_lt_one p).2 hr))
def jet(R F P B:ℝ)(i:I4):Renyi.Shape.Tensor.J:=if i=0 then radial (1/F) (-P/F^2) (2*P^2/F^3-B/F^2)
  else if i=1 then radial (-F) (-P) (-B) else radial (R^2) (2*R) 2
def fields(a:ℝ)(i:I4)(x:Point):=jet x.r (U a x.r) (Up a x.r) (Upp a x.r) i
lemma coords{a:ℝ}{x:Point}(r:x.r≠0)(s:U a x.r≠0)(i:I4):Coords (fields a i) x:=by
  change Coords (fun t=>jet t.r (U a t.r) (Up a t.r) (Upp a t.r) i) x
  have u:=UD r a;have d:=UpD r a
  by_cases i0:i=0
  · simp only [jet,i0,ite_true];apply Crad (fun t=>1/U a t) (fun t=> -Up a t/(U a t)^2) (fun t=>2*(Up a t)^2/(U a t)^3-Upp a t/(U a t)^2) x
    · simpa using (hasDerivAt_const x.r (1:ℝ)).fun_div u s
    · apply (d.neg.fun_div (u.fun_pow 2) (pow_ne_zero _ s)).congr_deriv;simp only [Pi.neg_apply];field_simp [s] <;> ring
  · by_cases i1:i=1
    · simp only [jet,i0,i1,ite_false,ite_true];apply Crad (fun t=> -U a t) (fun t=> -Up a t) (fun t=> -Upp a t) x <;> simpa only [Pi.neg_def] using (by first | exact u.neg | exact d.neg)
    · simp only [jet,i0,i1,ite_false];apply Crad (fun t=>t^2) (fun t=>2*t) (fun _=>2) x
      · exact ((hasDerivAt_id' x.r).fun_pow 2).congr_deriv (by ring)
      · simpa using (hasDerivAt_id' x.r).const_mul 2
def ricFactor(R F P B:ℝ)(i:I4):=if i=0 ∨ i=1 then -P/R-B/2 else -P/R-F/R^2
set_option maxHeartbeats 1600000 in
lemma curvature{R F:ℝ}(r:R≠0)(s:F≠0)(P B:ℝ)(i j:I4):Ric (jet R F P B) i j=
    if i=j then (jet R F P B i).x*ricFactor R F P B i else 0:=by
  fin_cases i <;> fin_cases j <;> norm_num [Ric,Fin.sum_univ_four,DΓ,Γ,lo,dlo,di,inv,jet,radial,ricFactor] <;> field_simp [r,s] <;> ring
def electric(μ R:ℝ)(i j:I4):ℝ:=if i=0 ∧ j=1 then μ/R^2 else if i=1 ∧ j=0 then -μ/R^2 else 0
def normSq(g:I4→Renyi.Shape.Tensor.J)(μ R:ℝ):=∑i:I4,∑j:I4,(electric μ R i j)^2/((g i).x*(g j).x)
def matter(g:I4→Renyi.Shape.Tensor.J)(μ R:ℝ)(i j:I4):= (∑l:I4,electric μ R i l*electric μ R j l/(g l).x)/2-
  (if i=j then (g i).x else 0)*(3+normSq g μ R/8)
lemma stress{R F:ℝ}(r:R≠0)(s:F≠0)(P B μ:ℝ)(i j:I4):matter (jet R F P B) μ R i j=
    if i=j then (jet R F P B i).x*(-3+(if i=0 ∨ i=1 then -1 else 1)*μ^2/(4*R^4)) else 0:=by
  fin_cases i <;> fin_cases j <;> norm_num [matter,normSq,electric,jet,radial,Fin.sum_univ_four] <;> field_simp [r,s] <;> ring
theorem einstein_maxwell{a μ:ℝ}(q:μ^2=4*a)(ht:a<3){x:Point}(hr:1<x.r)(i j:I4):
    coordinateRic (fields a) x i j=matter (rows (fields a) x) μ x.r i j:=by
  have r:0<x.r:=zero_lt_one.trans hr;have s:=exterior ht hr
  have nz(k:I4):(fields a k x).x≠0:=by fin_cases k <;> simp [fields,jet,radial,r.ne',s.ne']
  rw [realization (coords r.ne' s.ne') nz]
  change Ric (jet _ _ _ _) i j=matter (jet _ _ _ _) μ _ i j
  rw [curvature r.ne' s.ne',stress r.ne' s.ne',q];by_cases h:i=j
  · subst j;simp only [if_pos rfl];congr 1
    unfold ricFactor U Up Upp;split_ifs <;> field_simp [r.ne'] <;> ring
  · simp [h]
/-- The horizon derivative, hence T, is the actual lapse gradient. -/
lemma horizon(a:ℝ):U a 1=0 ∧ deriv (U a) 1=3-a:=by
  rw [(UD one_ne_zero a).deriv];constructor <;> simp [U,Up] <;> ring
end AdS4CFT3.Planar.BG
