import AdS4CFT3.M2FIRankTwoPositiveFourier
/-! # The relative-coordinate primitive for an inserted Cartan two-body integral
A half-tanh difference gives the exact derivative kernel as two copies
of the one-particle Boltzmann square. This isolates the intrinsic FI
calculation from the mass-only normalized-probability construction. -/
noncomputable section
namespace AdS4CFT3.M2FIRankTwo
open Oscillatory QuantumGas Real MeasureTheory Filter Set
open scoped Topology
def swing (s t:ℝ):ℝ:=(tanh ((s+t)/2)-tanh ((s-t)/2))/2
def splitDensity (s t:ℝ):ℝ:=thermalSquare (s+t)+thermalSquare (s-t)

theorem swing_fraction (s t:ℝ):swing s t=sinh t/(cosh s+cosh t):=by
  let u:ℝ:=(s+t)/2
  let v:ℝ:=(s-t)/2
  have hsum:u+v=s:=by unfold u v;ring
  have hdiff:u-v=t:=by unfold u v;ring
  have hd:cosh s+cosh t=2*cosh u*cosh v:=by
    rw [←hsum,←hdiff,cosh_add,cosh_sub];ring
  have hn:sinh t=sinh u*cosh v-cosh u*sinh v:=by rw [←hdiff,sinh_sub]
  change (tanh u-tanh v)/2=_
  rw [hd,hn,tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos u).ne',(cosh_pos v).ne'] <;>ring

theorem swing_bound (s t:ℝ):|swing s t|≤1:=by
  rw [swing_fraction,abs_div,abs_of_pos (show 0<cosh s+cosh t by positivity)]
  apply (div_le_one (by positivity)).mpr
  linarith [abs_sinh_lt_cosh (x:=t),cosh_pos s]

theorem thermalSquare_sech (t:ℝ):thermalSquare t=sech (t/2)^2/4:=by
  unfold thermalSquare sech boltz;ring

theorem split_derivative (s t:ℝ):HasDerivAt (swing s) (splitDensity s t) t:=by
  have du:HasDerivAt (fun x:ℝ=>(s+x)/2) (1/2:ℝ) t:=by
    simpa using ((hasDerivAt_id t).const_add s).div_const 2
  have dv:HasDerivAt (fun x:ℝ=>(s-x)/2) (-1/2:ℝ) t:=by
    simpa using ((hasDerivAt_id t).const_sub s).div_const 2
  have d:=(((tanh_gap_deriv _).comp t du).sub ((tanh_gap_deriv _).comp t dv)).div_const 2
  apply d.congr_deriv;unfold splitDensity
  rw [thermalSquare_sech,thermalSquare_sech];ring

theorem thermal_positive (t:ℝ):0<thermalSquare t:=sq_pos_of_pos (boltz_positive t)
theorem thermal_le_one (t:ℝ):thermalSquare t≤1:=
  pow_le_one₀ (boltz_positive t).le (thermal_at_most_one t)
theorem thermal_continuous:Continuous thermalSquare:=boltz_continuous.pow 2

/-- Exact pointwise source: q copies of the differential weight, independently
of the complex FI value or the time ordering of the adjoint contractions. -/
theorem intrinsic_gap_source (m:ℕ)(s t:ℝ):
    ((2*m+1:ℕ):ℝ)*(tanh t^2/(cosh s+cosh t)*sech t^(2*m))=
    -(slope (2*m+1) t*swing s t):=by
  rw [swing_fraction,slope,kernel,pow_succ,tanh_eq_sinh_div_cosh,sech]
  ring

#print axioms split_derivative
#print axioms intrinsic_gap_source
end AdS4CFT3.M2FIRankTwo
