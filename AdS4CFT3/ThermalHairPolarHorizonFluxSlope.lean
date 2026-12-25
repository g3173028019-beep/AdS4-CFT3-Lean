import AdS4CFT3.ThermalHairPolarSimpleZeroJet
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Reading a horizon derivative without assuming second-derivative regularity

If the real weight A has a nonzero simple zero and A u→0, an exterior
limit of (A u)′ determines the trace of u. Both complex quadratures
follow from the real one-sided derivative theorem. In particular u
itself only needs a finite limit: a separate assumption A u′→0 is
not needed to derive the regular even indicial equations.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter
open scoped Topology

lemma horizon_real_quotient {R k b f : ℝ} {A A1 v F : ℝ→ℝ} (nk : k≠0)
    (na : ∀ r,R<r → A r≠0)
    (da : ∀ r,R<r → HasDerivAt A (A1 r) r)
    (df : ∀ r,R<r → HasDerivAt (fun t=>A t*v t) (F r) r)
    (zero : Tendsto A (𝓝[>]R) (𝓝 0)) (slope : Tendsto A1 (𝓝[>]R) (𝓝 k))
    (u : Tendsto v (𝓝[>]R) (𝓝 b)) (j : Tendsto F (𝓝[>]R) (𝓝 f)) :
    k*b=f := by
  have d1:∀ᶠ r in 𝓝[>]R,HasDerivAt (fun t=>A t*v t) (F r) r:=by filter_upwards [self_mem_nhdsWithin] with r p using df r p
  have d2:∀ᶠ r in 𝓝[>]R,HasDerivAt A (A1 r) r:=by filter_upwards [self_mem_nhdsWithin] with r p using da r p
  have out:=HasDerivAt.lhopital_zero_nhdsGT d1 d2 (slope.eventually (isOpen_ne.mem_nhds nk))
    (show Tendsto (fun t=>A t*v t) _ (𝓝 0) by simpa using zero.mul u) zero (j.div slope nk)
  have t:Tendsto v (𝓝[>]R) (𝓝 (f/k)):=by
    apply out.congr';filter_upwards [self_mem_nhdsWithin] with r e
    field_simp [na r e]
  have h:=(eq_div_iff nk).mp (tendsto_nhds_unique u t)
  linear_combination h

theorem horizon_flux_trace {R k : ℝ} {b f : ℂ} {A A1 : ℝ→ℝ} {v F : ℝ→ℂ} (nk : k≠0)
    (na : ∀ r,R<r → A r≠0)
    (da : ∀ r,R<r → HasDerivAt A (A1 r) r)
    (df : ∀ r,R<r → HasDerivAt (fun t=>(A t:ℂ)*v t) (F r) r)
    (zero : Tendsto A (𝓝[>]R) (𝓝 0)) (slope : Tendsto A1 (𝓝[>]R) (𝓝 k))
    (u : Tendsto v (𝓝[>]R) (𝓝 b)) (j : Tendsto F (𝓝[>]R) (𝓝 f)) :
    (k:ℂ)*b=f := by
  have vr:=Complex.continuous_re.continuousAt.tendsto.comp u
  have vi:=Complex.continuous_im.continuousAt.tendsto.comp u
  have fr:=Complex.continuous_re.continuousAt.tendsto.comp j
  have fi:=Complex.continuous_im.continuousAt.tendsto.comp j
  have re (r : ℝ) (e : R<r) : HasDerivAt (fun t=>A t*(v t).re) (F r).re r:=by
    simpa [Function.comp_def,Complex.mul_re] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (df r e)
  have im (r : ℝ) (e : R<r) : HasDerivAt (fun t=>A t*(v t).im) (F r).im r:=by
    simpa [Function.comp_def,Complex.mul_im] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (df r e)
  apply Complex.ext
  · simpa [Complex.mul_re] using horizon_real_quotient nk na da re zero slope vr fr
  · simpa [Complex.mul_im] using horizon_real_quotient nk na da im zero slope vi fi

/-- A useful corollary for a regular coefficient whose derivative has
not been assumed bounded: if A Y′ has a finite limit it must be zero. -/
theorem finite_weighted_slope_zero {R k : ℝ} {y b : ℂ} {A A1 : ℝ→ℝ} {Y : ℝ→ℂ}
    (nk : k≠0) (na : ∀ r,R<r → A r≠0) (da : ∀ r,R<r → HasDerivAt A (A1 r) r)
    (dY : ∀ r,R<r → DifferentiableAt ℝ Y r)
    (zero : Tendsto A (𝓝[>]R) (𝓝 0)) (slope : Tendsto A1 (𝓝[>]R) (𝓝 k))
    (v : Tendsto Y (𝓝[>]R) (𝓝 y))
    (w : Tendsto (fun r=>(A r:ℂ)*deriv Y r) (𝓝[>]R) (𝓝 b)) : b=0 := by
  have k':Tendsto (fun r=>(A1 r:ℂ)) (𝓝[>]R) (𝓝 (k:ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.comp slope
  have j:∀ r,R<r → HasDerivAt (fun t=>(A t:ℂ)*Y t) ((A1 r:ℂ)*Y r+(A r:ℂ)*deriv Y r) r:=
    fun r e=>(da r e).ofReal_comp.fun_mul (dY r e).hasDerivAt
  have eq:=horizon_flux_trace nk na da j zero slope v ((k'.mul v).add w)
  linear_combination -eq

#print axioms horizon_flux_trace
end AdS4CFT3.Scalar.Thermal.Polar
