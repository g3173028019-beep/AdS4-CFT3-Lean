import AdS4CFT3.TwistedGeneralLevelHighGenus
import AdS4CFT3.RenyiShapeTensorMetric
/-! # Actual Lorentzian universal magnetic AdS4 black-hole exterior

In AdS-radius units, the lapse is (r−1/(2r))² and the unit-curvature
horizontal metric is 2(dv²+dw²)/(v+w)². The metric jets are derived from
their coordinate derivatives, not from an assumed Ricci formula.
The magnetic field uses the Lorentzian Maxwell normalization
Rμν+3gμν=(FμλFν{}λ−gμνF²/4)/2. The massless extremal magnetic charge
is one in these conventions. -/
noncomputable section
namespace AdS4CFT3.Twisted.Romans
open Real Graviton Renyi.Shape.Tensor
open scoped Topology

def lapse (r:ℝ):ℝ:=r^2-1+1/(4*r^2)
def lapseD (r:ℝ):ℝ:=2*r-1/(2*r^3)
def lapseDD (r:ℝ):ℝ:=2+3/(2*r^4)

theorem lapse_exact {r:ℝ}(hr:r≠0):lapse r=romansLapse 1 r^2:=by
  unfold lapse romansLapse;field_simp [hr];ring
theorem lapse_pos {r:ℝ}(hr:1/sqrt 2<r):0<lapse r:=by
  have rp:0<r:=(by positivity : 0<1/sqrt 2).trans hr
  rw [lapse_exact rp.ne'];apply sq_pos_of_pos
  unfold romansLapse;simp only [div_one]
  have h:1/2<r^2:=by
    have h1:((1:ℝ)/sqrt 2)^2=1/2:=by rw [div_pow,Real.sq_sqrt (by norm_num)];norm_num
    rw [←h1];exact (sq_lt_sq₀ (by positivity) rp.le).mpr hr
  apply sub_pos.mpr;apply (div_lt_iff₀ (by positivity : 0<2*r)).mpr;nlinarith

theorem lapse_derivative {r:ℝ}(hr:r≠0):HasDerivAt lapse (lapseD r) r:=by
  have x:=hasDerivAt_id' r
  have d:=((x.fun_pow 2).sub_const 1).fun_add ((hasDerivAt_const r (1:ℝ)).fun_div ((x.fun_pow 2).const_mul 4) (by positivity [sq_pos_of_ne_zero hr]))
  convert d using 1
  · rfl
  · unfold lapseD;field_simp [hr];ring

theorem lapse_second {r:ℝ}(hr:r≠0):HasDerivAt lapseD (lapseDD r) r:=by
  have x:=hasDerivAt_id' r
  have d:HasDerivAt (fun t:ℝ=>2*t-1/(2*t^3)) _ r:=
    (x.const_mul 2).fun_sub ((hasDerivAt_const r (1:ℝ)).fun_div ((x.fun_pow 3).const_mul 2) (mul_ne_zero (by norm_num) (pow_ne_zero _ hr)))
  apply d.congr_deriv
  unfold lapseDD;field_simp [hr] <;>ring

def jet (R F P B ρ:ℝ)(i:I):J:=
  if i=0 then radial (1/F) (-P/F^2) (2*P^2/F^3-B/F^2)
  else if i=1 then radial (-F) (-P) (-B)
  else hor (radial (2*R^2) (4*R) 4) (spread (1/ρ^2) (-2/ρ^3) (6/ρ^4))
def fields (i:I)(x:Point):J:=jet x.r (lapse x.r) (lapseD x.r) (lapseDD x.r) x.ρ i

theorem field_coords {x:Point}(r:x.r≠0)(z:x.ρ≠0)(f0:lapse x.r≠0)(i:I):Coords (fields i) x:=by
  have df:=lapse_derivative r;have dd:=lapse_second r
  change Coords (fun t=>jet t.r (lapse t.r) (lapseD t.r) (lapseDD t.r) t.ρ i) x
  by_cases hi:i=0
  · simp only [jet,hi,ite_true]
    apply Crad (fun t=>1/lapse t) (fun t=> -lapseD t/(lapse t)^2) (fun t=>2*(lapseD t)^2/(lapse t)^3-lapseDD t/(lapse t)^2) x
    · simpa using (hasDerivAt_const x.r (1:ℝ)).fun_div df f0
    · apply (dd.neg.fun_div (df.fun_pow 2) (pow_ne_zero 2 f0)).congr_deriv
      simp only [Pi.neg_apply];field_simp [f0] <;>ring
  · by_cases h1:i=1
    · simp only [jet,hi,h1,if_false,if_true]
      apply Crad (fun t=> -lapse t) (fun t=> -lapseD t) (fun t=> -lapseDD t) x <;>simpa using (by first | exact df.neg | exact dd.neg)
    · simp only [jet,hi,h1,if_false]
      apply Chorm (Crad (fun t=>2*t^2) (fun t=>4*t) (fun _=>4) x (quadratic x.r) (q2 x.r))
      apply Cspace (fun t=>1/t^2) (fun t=> -2/t^3) (fun t=>6/t^4) x
      · apply ((hasDerivAt_const x.ρ (1:ℝ)).fun_div ((hasDerivAt_id' x.ρ).fun_pow 2) (pow_ne_zero 2 z)).congr_deriv
        field_simp [z] <;>ring
      · apply ((hasDerivAt_const x.ρ (-2:ℝ)).fun_div ((hasDerivAt_id' x.ρ).fun_pow 3) (pow_ne_zero 3 z)).congr_deriv
        field_simp [z] <;>ring

def ricFactor(R F P B:ℝ)(i:I):ℝ:=if i=0 ∨ i=1 then -P/R-B/2 else (-1-F-R*P)/R^2
set_option maxHeartbeats 1600000 in
theorem curvature {R F ρ:ℝ}(r:R≠0)(s:F≠0)(z:ρ≠0)(P B:ℝ)(i j:I):
    Ric (jet R F P B ρ) i j=if i=j then (jet R F P B ρ i).x*ricFactor R F P B i else 0:=by
  fin_cases i <;> fin_cases j <;> norm_num [Ric,Fin.sum_univ_four,DΓ,Γ,lo,dlo,di,inv,jet,radial,spread,hor,ricFactor] <;>field_simp [r,s,z] <;>ring

def magneticForm (ρ:ℝ)(i j:I):ℝ:=if i=2 ∧ j=3 then 2/ρ^2 else if i=3 ∧ j=2 then -(2/ρ^2) else 0
def fluxNorm (g:I→J)(ρ:ℝ):ℝ:=∑i:I,∑j:I,(magneticForm ρ i j)^2/((g i).x*(g j).x)
def matter (g:I→J)(ρ:ℝ)(i j:I):ℝ:=
  (∑l:I,magneticForm ρ i l*magneticForm ρ j l/(g l).x)/2-
  (if i=j then (g i).x else 0)*(3+fluxNorm g ρ/8)

theorem stress {R F ρ:ℝ}(r:R≠0)(s:F≠0)(z:ρ≠0)(P B:ℝ)(i j:I):
    matter (jet R F P B ρ) ρ i j=if i=j then (jet R F P B ρ i).x*(-3+(if i=0 ∨ i=1 then -1 else 1)/(4*R^4)) else 0:=by
  fin_cases i <;> fin_cases j <;>norm_num [matter,fluxNorm,magneticForm,jet,radial,spread,hor,Fin.sum_univ_four] <;>field_simp [r,s,z] <;>ring
set_option maxHeartbeats 800000 in
theorem einstein_maxwell {x:Point}(r:1/sqrt 2<x.r)(z:x.ρ≠0)(i j:I):
    coordinateRic fields x i j=matter (rows fields x) x.ρ i j:=by
  have rp:0<x.r:=(by positivity : 0<1/sqrt 2).trans r
  have f0:=lapse_pos r
  have nz(k:I):(fields k x).x≠0:=by fin_cases k <;> simp [fields,jet,radial,spread,hor,rp.ne',f0.ne',z]
  rw [realization (field_coords rp.ne' z f0.ne') nz]
  change Ric (jet _ _ _ _ _) i j=matter (jet _ _ _ _ _) _ i j
  rw [curvature rp.ne' f0.ne' z,stress rp.ne' f0.ne' z]
  by_cases h:i=j
  · subst j;simp only [if_pos rfl];congr 1
    unfold ricFactor lapse lapseD lapseDD;split_ifs <;>field_simp [rp.ne'] <;>ring
  · simp [h]

#print axioms einstein_maxwell
end AdS4CFT3.Twisted.Romans
