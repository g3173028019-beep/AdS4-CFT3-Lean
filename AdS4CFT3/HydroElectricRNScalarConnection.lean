import AdS4CFT3.HydroElectricRNScalarCutoffGeometry
/-!
# Levi--Civita connection of the exact expanding charged brane

These are the actual coordinate Christoffel symbols, not an assumed
warped-product curvature formula. Keeping the spatial time/radius
connections is essential to distinguishing a Weyl expansion from a
Vaidya injection of null matter.
-/
noncomputable section
set_option maxHeartbeats 465000
open Real Matrix
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Scalar.Exact
open AdS4CFT3.Graviton

def planar (i j:I):Bool:=(i=2 ∧ j=2) ∨ (i=3 ∧ j=3)
def pair (i j k l:I):Bool:=(i=k ∧ j=l) ∨ (i=l ∧ j=k)

def symbol (r a w B P T:ℝ) (k i j:I):ℝ:=
  if k=0 then
    if i=1 ∧ j=1 then (B*P-T)/2 else
    if pair i j 0 1 then -P/2 else if planar i j then -a^2*r*(w*r+B) else 0
  else if k=1 then
    if i=1 ∧ j=1 then P/2 else if planar i j then -a^2*r else 0
  else if pair i j 0 k then 1/r else if pair i j 1 k then w else 0

theorem genuine {r a:ℝ} (rp:0<r) (ap:0<a) (w B P T:ℝ) (k i j:I):
    connection B T P (a*r) (w*a*r) a k i j=symbol r a w B P T k i j := by
  fin_cases k <;>fin_cases i <;>fin_cases j <;>
    norm_num [symbol,planar,pair,connection,inverse,firstJet,Fin.sum_univ_four] <;>
    field_simp [ap.ne',rp.ne'] <;>ring

def localG (m n w t r:ℝ) (k i j:I):ℝ:=
  symbol r (scale w t) w (black m n w t r)
    (lapseR (mass m w t) (charge n w t) r-2*w)
    (w*chargeScale (mass m w t) (charge n w t) r) k i j

def traceG (m n w t r:ℝ) (i:I):ℝ:=∑k,localG m n w t r k i k

theorem exact_trace (r a w B P T:ℝ) (i:I):
    (∑k,symbol r a w B P T k i k)=(if i=0 then 2/r else if i=1 then 2*w else 0) := by
  fin_cases i <;>norm_num [symbol,pair,planar,Fin.sum_univ_four] <;>ring

theorem trace_formula (m n w t r:ℝ) (i:I):
    traceG m n w t r i=(if i=0 then 2/r else if i=1 then 2*w else 0) := exact_trace .. 

def Q (m n r:ℝ):ℝ:=2-2*m/r^3+3*n^2/(2*r^4)
def C1 (m n r:ℝ):ℝ:=-3*m/r^2+2*n^2/r^3

theorem second_radial {r:ℝ} (rp:0<r) (m n:ℝ):
    HasDerivAt (lapseR m n) (Q m n r) r := by
  have X:=hasDerivAt_id' r
  have A:=(hasDerivAt_const r m).fun_div (X.fun_pow 2) (pow_ne_zero 2 rp.ne')
  have B:=(hasDerivAt_const r (n^2)).fun_div ((X.fun_pow 3).const_mul 2) (by positivity)
  apply (((X.const_mul 2).fun_add A).fun_sub B).congr_deriv
  unfold Q;field_simp [rp.ne'] <;>ring

theorem rate_radial {r:ℝ} (rp:0<r) (m n:ℝ):
    HasDerivAt (chargeScale m n) (C1 m n r) r:=by
  have X:=hasDerivAt_id' r
  apply (((hasDerivAt_const r (3*m)).fun_div X rp.ne').fun_sub
    ((hasDerivAt_const r (n^2)).fun_div (X.fun_pow 2) (pow_ne_zero 2 rp.ne'))).congr_deriv
  unfold C1;field_simp [rp.ne'] <;>ring

theorem slope_temporal (m n w t r:ℝ) :
    HasDerivAt (fun s=>lapseR (mass m w s) (charge n w s) r-2*w)
      (w*C1 (mass m w t) (charge n w t) r) t:=by
  obtain ⟨M,N,_⟩:=dilution m n 1 w t
  apply (((((M.div_const (r^2)).const_add (2*r)).fun_sub
      ((N.fun_pow 2).div_const (2*r^3)))).sub_const (2*w)).congr_deriv
  unfold C1;ring

/-- Mixed radial/time derivatives of the nonstatic lapse commute here
by the explicit charged solution, without a Schwarz-lemma hypothesis. -/
theorem mixed_lapse {r:ℝ} (rp:0<r) (m n w t:ℝ):
    deriv (fun x=>deriv (fun s=>black m n w s x) t) r=
    deriv (fun s=>deriv (black m n w s) r) t:=by
  have A:=((rate_radial rp (mass m w t) (charge n w t)).const_mul w)
  have B:=slope_temporal m n w t r
  have Z:HasDerivAt (fun x=>deriv (fun s=>black m n w s x) t) (w*C1 (mass m w t) (charge n w t) r) r:=by
    apply A.congr_of_eventuallyEq;filter_upwards [Ioi_mem_nhds rp] with x hx
    exact (lapse_temporal (ne_of_gt hx) m n w t).deriv
  have Y:HasDerivAt (fun s=>deriv (black m n w s) r) (w*C1 (mass m w t) (charge n w t) r) t:=by
    apply B.congr_of_eventuallyEq;filter_upwards with s;exact (black_radial rp.ne' m n w s).deriv
  exact Z.deriv.trans Y.deriv.symm

end AdS4CFT3.Planar.Hydro.FluidGravity.Scalar.Exact
