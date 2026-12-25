import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSeriesAnalytic
/-!
# True termwise first and second radial derivatives
The complex horizon series is analytic in x and its
actual derivatives equal the two explicitly convergent
shifted series. This discharges the differentiability
part of the physical Eddington--Finkelstein equation
rather than asserting formal Taylor differentiation.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set Metric
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

lemma frobTerm_deriv_zero (a K c:ℝ) (s H x:ℂ):
    deriv (fun t=>frobTerm a K c s H t 0) x=0:=by
  simp [frobTerm]

lemma frobTerm_deriv_succ (a K c:ℝ) (s H x:ℂ) (n:ℕ):
    deriv (fun t=>frobTerm a K c s H t (n+1)) x=frobFirstTerm a K c s H x n:=by
  have D:HasDerivAt (fun t:ℂ=>t^(n+1)) (((n+1:ℕ):ℂ)*x^n) x:=by
    simpa only [Nat.add_sub_cancel,mul_one] using (hasDerivAt_id' x).fun_pow (n+1)
  unfold frobTerm frobFirstTerm
  rw [(D.const_mul (frobCoeff a K c s H (n+1))).deriv]
  ring

lemma frobFirstTerm_deriv_zero (a K c:ℝ) (s H x:ℂ):
    deriv (fun t=>frobFirstTerm a K c s H t 0) x=0:=by
  simp [frobFirstTerm]

lemma frobFirstTerm_deriv_succ (a K c:ℝ) (s H x:ℂ) (n:ℕ):
    deriv (fun t=>frobFirstTerm a K c s H t (n+1)) x=frobSecondTerm a K c s H x n:=by
  have D:HasDerivAt (fun t:ℂ=>t^(n+1)) (((n+1:ℕ):ℂ)*x^n) x:=by
    simpa only [Nat.add_sub_cancel,mul_one] using (hasDerivAt_id' x).fun_pow (n+1)
  unfold frobFirstTerm frobSecondTerm
  change deriv (fun t:ℂ=>(((n+2:ℕ):ℂ)*frobCoeff a K c s H (n+2))*t^(n+1)) x=_
  rw [(D.const_mul (((n+2:ℕ):ℂ)*frobCoeff a K c s H (n+2))).deriv]
  ring

theorem frob_field_hasDerivAt {a K c:ℝ} (hot:a<3) {s H x:ℂ}
    (S:s∈frobDisk a) (X:x∈ball (0:ℂ) (frobRadius a K c)):
    HasDerivAt (frobField a K c s H) (frobFirst a K c s H x) x:=by
  let f:=fun n t=>frobTerm a K c s H t n
  have hD:∀n,DifferentiableOn ℂ (f n) (ball (0:ℂ) (frobRadius a K c)):=
    fun n=>(frob_term_radial_holomorphic a K c s H n).differentiableOn
  have T:HasSum (fun n=>deriv (f n) x) (deriv (frobField a K c s H) x):=
    Complex.hasSum_deriv_of_summable_norm (frob_majorant_summable a K c H 0)
      hD isOpen_ball (fun n z Z=>frob_term_bound hot S (frob_radial_ball_norm Z) n) X
  have E:deriv (frobField a K c s H) x=frobFirst a K c s H x:=by
    rw [←T.tsum_eq,T.summable.tsum_eq_zero_add]
    change deriv (f 0) x+(∑'n:ℕ,deriv (f (n+1)) x)=frobFirst a K c s H x
    simp only [f,frobTerm_deriv_zero,zero_add,frobTerm_deriv_succ]
    rfl
  have A:=(frob_field_radial_holomorphic (K:=K) (c:=c) (H:=H) hot S).differentiableAt
    (isOpen_ball.mem_nhds X)
  rw [←E]
  exact A.hasDerivAt

theorem frob_first_hasDerivAt {a K c:ℝ} (hot:a<3) {s H x:ℂ}
    (S:s∈frobDisk a) (X:x∈ball (0:ℂ) (frobRadius a K c)):
    HasDerivAt (frobFirst a K c s H) (frobSecond a K c s H x) x:=by
  let f:=fun n t=>frobFirstTerm a K c s H t n
  have hD:∀n,DifferentiableOn ℂ (f n) (ball (0:ℂ) (frobRadius a K c)):=
    fun n=>(frob_first_term_radial_holomorphic a K c s H n).differentiableOn
  have T:HasSum (fun n=>deriv (f n) x) (deriv (frobFirst a K c s H) x):=
    Complex.hasSum_deriv_of_summable_norm (frob_majorant_summable a K c H 1)
      hD isOpen_ball (fun n z Z=>frob_first_term_bound hot S (frob_radial_ball_norm Z) n) X
  have E:deriv (frobFirst a K c s H) x=frobSecond a K c s H x:=by
    rw [←T.tsum_eq,T.summable.tsum_eq_zero_add]
    change deriv (f 0) x+(∑'n:ℕ,deriv (f (n+1)) x)=frobSecond a K c s H x
    simp only [f,frobFirstTerm_deriv_zero,zero_add,frobFirstTerm_deriv_succ]
    rfl
  have A:=(frob_first_radial_holomorphic (K:=K) (c:=c) (H:=H) hot S).differentiableAt
    (isOpen_ball.mem_nhds X)
  rw [←E]
  exact A.hasDerivAt

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
