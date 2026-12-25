import AdS4CFT3.TwistedCartanResidual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
/-! # Endpoint-corrected quadrature on an exponentially decaying half-line
A right row of mesh h and arbitrary length m, corrected by half of each endpoint,
has O(h²) error uniformly in m. Only local classical second derivative estimates
are required. This provides the next, non-√N order of the logarithmic forces. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Filter Set Finset MeasureTheory
open scoped Topology Interval
def rightMass (f:ℝ→ℝ)(h:ℝ)(m:ℕ):ℝ:=h*∑j∈range m,f (sample h j)
def endError (f:ℝ→ℝ)(h:ℝ)(m:ℕ):ℝ:=
  rightMass f h m+h/2*(f 0-f ((m:ℝ)*h))-(∫x in (0:ℝ)..((m:ℝ)*h),f x)
private theorem cell {f d dd:ℝ→ℝ}{a b M:ℝ}(hab:a<b)(hM:0≤M)
    (h1:∀x∈Icc a b,HasDerivAt f (d x) x)(h2:∀x∈Icc a b,HasDerivAt d (dd x) x)
    (hb:∀x∈Icc a b,|dd x|≤M):
    |trapezoidal_error f 1 a b|≤(b-a)^3*M/12:=by
  have hu:=uniqueDiffOn_Icc hab
  have he:EqOn (derivWithin f (Icc a b)) d (Icc a b):=fun x hx=>
    (h1 x hx).hasDerivWithinAt.derivWithin (hu _ hx)
  have hD:DifferentiableOn ℝ f [[a,b]]:=by
    rw [uIcc_of_le hab.le];exact fun x hx=>(h1 x hx).differentiableAt.differentiableWithinAt
  have hD':DifferentiableOn ℝ (derivWithin f [[a,b]]) [[a,b]]:=by
    rw [uIcc_of_le hab.le];apply DifferentiableOn.congr _ he
    exact fun x hx=>(h2 x hx).differentiableAt.differentiableWithinAt
  have hee:∀x,|iteratedDerivWithin 2 f [[a,b]] x|≤M:=by
    rw [uIcc_of_le hab.le];intro x
    by_cases hx:x∈Icc a b
    · simp only [iteratedDerivWithin_succ',iteratedDerivWithin_zero]
      rw [derivWithin_congr he (he hx),(h2 x hx).hasDerivWithinAt.derivWithin (hu _ hx)];exact hb x hx
    · rw [iteratedDerivWithin_succ,derivWithin_zero_of_notMem_closure (by simpa only [closure_Icc] using hx),abs_zero];exact hM
  simpa [abs_of_pos (sub_pos.mpr hab)] using trapezoidal_error_le hD hD' hee (by decide:0<1)
private theorem endError_succ (f:ℝ→ℝ){h:ℝ}(hh:0<h)(hc:ContinuousOn f (Ici 0))(m:ℕ):
    endError f h (m+1)=endError f h m+trapezoidal_error f 1 ((m:ℝ)*h) (((m:ℝ)+1)*h):=by
  have hp:0≤(m:ℝ)*h:=by positivity
  have hq:(m:ℝ)*h≤((m:ℝ)+1)*h:=by linarith
  have i1:= (hc.mono (show Icc 0 ((m:ℝ)*h)⊆Ici 0 from fun x hx=>hx.1)).intervalIntegrable_of_Icc hp (μ:=volume)
  have i2:= (hc.mono (show Icc ((m:ℝ)*h) (((m:ℝ)+1)*h)⊆Ici 0 from fun x hx=>hp.trans hx.1)).intervalIntegrable_of_Icc hq (μ:=volume)
  unfold endError rightMass trapezoidal_error
  rw [Nat.cast_add_one,Finset.sum_range_succ,←intervalIntegral.integral_add_adjacent_intervals i1 i2,trapezoidal_integral_one]
  unfold sample;rw [mul_comm h ((m:ℝ)+1)];ring
private theorem sum_decay0 {D h:ℝ}(hD:0<D)(hh:0<h)(h1:h≤1)(m:ℕ):
    h*∑j∈range m,Real.exp (-D*((j:ℝ)*h))≤1+1/D:=by
  have e: h*∑j∈range (m+1),Real.exp (-D*((j:ℝ)*h))=h+meshMass D h m:=by
    rw [Finset.sum_range_succ',mesh_as_exponentials];simp only [Nat.cast_add_one,Nat.cast_zero,zero_mul,mul_zero,Real.exp_zero]
    have e' (j:ℕ):-D*(((j:ℝ)+1)*h)= -D*h*(j+1):=by ring
    simp_rw [e'];ring
  calc
    _≤h*∑j∈range (m+1),Real.exp (-D*((j:ℝ)*h)):=by rw [Finset.sum_range_succ];exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) hh.le
    _=h+meshMass D h m:=e
    _≤_:=add_le_add h1 (mesh_bounds hD hh m).2
theorem exp_trapezoid {f d dd:ℝ→ℝ}{C D h:ℝ}(hD:0<D)(hC:0≤C)(hh:0<h)(hsmall:h≤1)
    (h1:∀x,0≤x→HasDerivAt f (d x) x)(h2:∀x,0≤x→HasDerivAt d (dd x) x)
    (bound:∀x,0≤x→|dd x|≤C*Real.exp (-D*x))(m:ℕ):
    |endError f h m|≤h^2*(C/12*(1+1/D)):=by
  have hc:ContinuousOn f (Ici 0):=fun x hx=>(h1 x hx).continuousAt.continuousWithinAt
  have he: endError f h m=∑j∈range m,trapezoidal_error f 1 ((j:ℝ)*h) (((j:ℝ)+1)*h):=by
    induction m with
    | zero=>simp [endError,rightMass]
    | succ m ih=>rw [endError_succ f hh hc,ih,Finset.sum_range_succ]
  have p (j:ℕ):|trapezoidal_error f 1 ((j:ℝ)*h) (((j:ℝ)+1)*h)|≤h^3*(C/12)*Real.exp (-D*((j:ℝ)*h)):=by
    have hn:0≤(j:ℝ)*h:=by positivity
    have hlt:(j:ℝ)*h<((j:ℝ)+1)*h:=by linarith
    have hM:0≤C*Real.exp (-D*((j:ℝ)*h)):=by positivity
    have v:=cell hlt hM (fun x hx=>h1 x (hn.trans hx.1)) (fun x hx=>h2 x (hn.trans hx.1))
      (fun x hx=>(bound x (hn.trans hx.1)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hx.1 (neg_nonpos.mpr hD.le))) hC))
    rw [show (((j:ℝ)+1)*h)-j*h=h by ring] at v
    exact v.trans_eq (by ring)
  rw [he]
  calc
    _≤∑j∈range m,|trapezoidal_error f 1 ((j:ℝ)*h) (((j:ℝ)+1)*h)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑j∈range m,h^3*(C/12)*Real.exp (-D*((j:ℝ)*h)):=Finset.sum_le_sum fun j _=>p j
    _=h^2*(C/12)*(h*∑j∈range m,Real.exp (-D*((j:ℝ)*h))):=by rw [←Finset.mul_sum];ring
    _≤h^2*(C/12)*(1+1/D):=mul_le_mul_of_nonneg_left (sum_decay0 hD hh hsmall m) (by positivity)
    _=_:=by ring
#print axioms exp_trapezoid
end AdS4CFT3.Twisted.RadialBethe
