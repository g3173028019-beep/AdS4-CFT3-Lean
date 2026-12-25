import AdS4CFT3.M2AllRankGroupedGaussianLimit
import AdS4CFT3.M2AllRankExtremalUniformBound
import AdS4CFT3.M2AllRankExtremalTraceMeasurements
import AdS4CFT3.M2AllRankProtectedStressGravityBridge
import AdS4CFT3.TypicalPair
/-! # Grouped stress-multiplet generalized-free limit in the microscopic ABJM law
At k=1, zero physical masses/FI, first extract each fixed m from the
true finite-N source determinant. Take its original canonical ensemble
average, then send N to infinity. Every normalized (Tr X²)^m(Tr Y²)^m
tends to m! after division by the m-th power of the **measured**
two-point function. The microscopic positive-law rapid concentration
of the actual two-body profile, already proven separately, supplies the
typical limit, not a factorization assumption for the ensemble.
No statement about simultaneous m,N growth or finite FI is made. -/
noncomputable section
open scoped Classical Topology PowerSeries
namespace AdS4CFT3.M2AllRankOrdered
open Finset PowerSeries Oscillatory MassGas Spectral Filter MeasureTheory Real

theorem thermal_first_typical:Tendsto
    (fun q:Config=>scaledCycle (Tilt.size q.1) q.2 0)
    (typical 1 (by decide)) (𝓝 (4*v 1 0)):=by
  have lim:=((Centered.diagonal_vanishes.comp (rank_tendsto (by decide:0<1))).add
    ((typical_pair (by decide:0<1)).const_mul 2))
  simp only [zero_add] at lim
  convert lim.congr (fun q=>show (q.1:ℝ)/Tilt.size q.1+2*scaledPair 1 q=scaledCycle (Tilt.size q.1) q.2 0 by
      rw [scaledCycle,Nat.zero_add,pow_one,physical_first_cycle,microscopic_pair_observable]
      unfold scaledPair;ring) using 1 <;>ring

theorem canonical_extremal_typical (m:ℕ):Tendsto
    (fun q:Config=>extremalMoment q.2 m/(Tilt.size q.1)^m) (typical 1 (by decide))
      (𝓝 ((m.factorial:ℝ)*(2*v 1 0)^m)):=by
  have h:=full_fixed_m_gaussian_stress (fun q:Config=>q.2) (fun q=>Tilt.size q.1)
    (size_atTop.comp (rank_tendsto (by decide:0<1))) thermal_first_typical m
  simpa only [show 4*v 1 0/2=2*v 1 0 by ring] using h

theorem all_grouped_stress_expectations (m:ℕ):Tendsto
    (fun n=>(groupedReadout n m 0).re/(Tilt.size n)^m) atTop
    (𝓝 ((m.factorial:ℝ)*(2*v 1 0)^m)):=by
  let f(n:ℕ)(x:Vec n):ℝ:=extremalMoment x m/(Tilt.size n)^m
  let c:ℝ:=(m.factorial:ℝ)*(2*v 1 0)^m
  have measurable(n:ℕ):Measurable (f n):=by
    have h:Continuous (fun x:Vec n=>((extremalMoment x m:ℝ):ℂ)):=by
      change Continuous (fun x:Vec n=>(((m.factorial:ℝ)^2*coeff m (∏p:Block n,halfLink (thermalSquare x p)):ℝ):ℂ))
      simp only [Complex.ofReal_mul];exact continuous_const.mul (arbitrary_source_grade_tame univ m).cont
    exact ((Complex.continuous_re.comp h).div_const _).measurable
  have h:=expectation (by decide:0<1) f c measurable (canonical_extremal_typical m)
    (C:=(m.factorial:ℝ)^2*2^m+|c|)(d:=2*m) (by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn x
      have one:1≤(n:ℝ):=by exact_mod_cast hn
      have hb:=extremal_rank_envelope n m hn (Tilt.size n) (one.trans (nat_le_size hn)) x
      apply (abs_sub (f n x) c).trans
      have hc:=mul_le_mul_of_nonneg_left (one_le_pow₀ one (n:=2*m)) (abs_nonneg c)
      dsimp [f] at *;nlinarith only [hb,hc])
  apply h.congr;intro n
  rw [groupedReadout,zero_FI_is_original_ensemble,Complex.ofReal_re]
  unfold f;rw [integral_div]

theorem measured_stress_factorization (m:ℕ):Tendsto
    (fun n=>(groupedReadout n m 0).re/(groupedReadout n 1 0).re^m) atTop (𝓝 (m.factorial:ℝ)):=by
  have val:0<2*v 1 0:=mul_pos (by norm_num) (v0_pos (by decide))
  have low:=(all_grouped_stress_expectations 1)
  simp only [Nat.factorial_one,Nat.cast_one,pow_one,one_mul] at low
  have h:=(all_grouped_stress_expectations m).div (low.pow m) (pow_ne_zero _ val.ne')
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ val.ne')] at h
  apply h.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  dsimp;rw [div_pow,div_div_div_cancel_right₀ (pow_ne_zero _ (size_pos hn).ne')]

theorem stress_grouped_gravity_coefficient (m:ℕ):Tendsto
    (fun n=>(groupedReadout n m 0).re/(Tilt.size n)^m) atTop
    (𝓝 ((m.factorial:ℝ)*(2*sqrt 2/(3*π))^m)):=by
  have h:=all_grouped_stress_expectations m
  have e:2*v 1 0=2*sqrt 2/(3*π):=by rw [Centered.spectral_prefactor (by decide:0<1)];norm_num;ring
  rwa [e] at h

#print axioms all_grouped_stress_expectations
#print axioms measured_stress_factorization
end AdS4CFT3.M2AllRankOrdered
