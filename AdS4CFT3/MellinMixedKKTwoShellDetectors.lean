import AdS4CFT3.MellinOddKKTwoShellReadout
import AdS4CFT3.MellinMixedKKNormalizedDetectorBound
/-!
# From finite CFT shell measurements to a true optical KK selection

Only the five radial rows on the two shells m and 2m are used as
numerical inputs. No interior CFT histogram is presupposed. After
restoring the physical phase-space weight x⁶√(1−x²), the resulting
five-term estimate differs from any unit-bounded Borel efficiency of
the actual bulk cut by at most 1168/(343035π)+1051/(2475πm²).
The constant term is the independent bulk Taylor truncation, while the
second, vanishing term is the finite-CFT-shell bias. The measured
quantity is again x, not the auxiliary Hausdorff-moment variable.
-/
namespace AdS4CFT3.MellinMixedKKTwoShellDetectors
open Real Finset MeasureTheory Set
open scoped Interval
open MellinMixedKKInwardJets (jet h)
open MellinMixedKKAllEdgeOrders (y)
open MellinMixedKKPhysicalChargeDensity (predicted seriesPart K K_pos y_cont y_bounds physical)
open MellinMixedKKPhysicalDetectors (Response observe)
open MellinMixedKKOpticalBetaRemainder (weight beta fifth)
open MellinOddKKTwoShellReadout (extrap allowance target)
noncomputable section

def data (m k:ℕ):ℝ:=(extrap k (m:ℚ):ℝ)
def basis (k:ℕ) (x:ℝ):ℝ:=K*x^6*y x*(h x)^k
def coefficient (F:Response) (k:ℕ):ℝ:=observe F (basis k) 0 1

theorem basis_cont (k:ℕ):Continuous (basis k) := by
  have H:Continuous h:=by unfold h;fun_prop
  exact ((continuous_const.mul (continuous_id.pow 6)).mul y_cont).mul (H.pow k)

theorem measured (F:Response) (c:ℕ→ℝ) (N:ℕ) :
    observe F (predicted c N) 0 1=∑k∈range N,c k*coefficient F k := by
  have e (x:ℝ):F x*predicted c N x=∑k∈range N,c k*(F x*basis k x) := by
    unfold predicted seriesPart basis;rw [mul_sum,mul_sum]
    apply sum_congr rfl;intro k _;ring
  unfold observe coefficient
  simp only [e]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [observe,intervalIntegral.integral_const_mul]
  · intro k _;exact (F.integrable le_rfl zero_le_one le_rfl ((basis_cont k).intervalIntegrable ..)).const_mul _

theorem basis_cap (F:Response) (k:ℕ):
    0≤coefficient F k ∧ coefficient F k≤K*beta 6 k := by
  have I:=F.integrable le_rfl zero_le_one le_rfl ((basis_cont k).intervalIntegrable ..)
  have W:IntervalIntegrable (fun x=>K*weight 6 k x) volume 0 1:=
    (MellinMixedKKOpticalBetaRemainder.integrable ..).const_mul _
  have H (x:ℝ) (hx:x∈Icc (0:ℝ) 1):0≤F x*basis k x ∧ F x*basis k x≤K*weight 6 k x := by
    have f:=F.range x hx
    have a:0≤h x:=sub_nonneg.mpr hx.2
    have z:0≤K*x^6:=by positivity [hx.1,K_pos]
    have b:basis k x≤K*weight 6 k x:=by
      calc
        _ ≤ K*x^6*(h x)^k:=mul_le_mul_of_nonneg_right (mul_le_of_le_one_right z (y_bounds x).2) (pow_nonneg a _)
        _ = _:=by unfold h weight;ring
    have n:0≤basis k x:=by unfold basis;positivity [z,(y_bounds x).1,a]
    exact ⟨mul_nonneg f.1 n,(mul_le_of_le_one_left n f.2).trans b⟩
  refine ⟨intervalIntegral.integral_nonneg zero_le_one (fun x hx=>(H x hx).1),?_⟩
  have up:=intervalIntegral.integral_mono_on zero_le_one I W (fun x hx=>(H x hx).2)
  rw [intervalIntegral.integral_const_mul] at up;exact up

theorem target_exact {k:ℕ} (ku:k<5):(target k:ℝ)=jet k := by
  obtain ⟨z,a,b,c,d,_⟩:=MellinMixedKKInwardJets.first_six
  rcases k with _|_|_|_|_|k
  all_goals first | omega | norm_num [target,z,a,b,c,d]

theorem errors {m k:ℕ} (hm:4≤m) (hk:k<5):
    |data m k-jet k|≤(allowance k:ℝ)/(m:ℝ)^2 := by
  rw [←target_exact hk]
  unfold data
  exact_mod_cast MellinOddKKTwoShellReadout.bounded (m:=(m:ℚ)) (by exact_mod_cast hm) (k:=k) (by omega)

theorem beta_six (n:ℕ):beta 6 n=720/(((n:ℝ)+1)*(n+2)*(n+3)*(n+4)*(n+5)*(n+6)*(n+7)) := by
  rw [MellinMixedKKOpticalBetaRemainder.recurrence 5,MellinMixedKKOpticalBetaRemainder.fifth_exact]
  unfold fifth
  push_cast;field_simp (disch:=positivity);ring

theorem finite_bias (F:Response) {m:ℕ} (hm:4≤m):
    |observe F (predicted (data m) 5) 0 1-observe F (predicted jet 5) 0 1|≤
      1051/(2475*π*(m:ℝ)^2) := by
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  rw [measured,measured,←sum_sub_distrib]
  calc
    _ ≤ ∑k∈range 5,|data m k*coefficient F k-jet k*coefficient F k|:=Finset.abs_sum_le_sum_abs .. 
    _ ≤ ∑k∈range 5,((allowance k:ℝ)/m^2)*(K*beta 6 k) := by
      apply sum_le_sum;intro k hk
      rw [←sub_mul,abs_mul,abs_of_nonneg (basis_cap F k).1]
      exact mul_le_mul (errors hm (mem_range.mp hk)) (basis_cap F k).2 (basis_cap F k).1
        ((abs_nonneg _).trans (errors hm (mem_range.mp hk)))
    _ = _ := by
      norm_num [sum_range_succ,allowance,beta_six,K]
      field_simp [mp.ne',pi_ne_zero]
      <;> ring

theorem physical_error (F:Response) {m:ℕ} (hm:4≤m):
    |observe F (predicted (data m) 5) 0 1-observe F physical 0 1|≤
      1168/(343035*π)+1051/(2475*π*(m:ℝ)^2) := by
  have T:=MellinMixedKKPhysicalDetectors.weighted_truncation F le_rfl zero_le_one le_rfl 5
  have E:K*jet 5*fifth 5=1168/(343035*π):=by
    rw [MellinMixedKKInwardJets.first_six.2.2.2.2.2];unfold K fifth;norm_num;ring
  rw [E] at T
  have B:=abs_sub_le (observe F (predicted (data m) 5) 0 1) (observe F (predicted jet 5) 0 1)
    (observe F physical 0 1)
  rw [abs_sub_comm (observe F (predicted jet 5) 0 1) _,abs_of_nonneg T.1] at B
  linarith only [B,T.2,finite_bias F hm]

theorem twelve_shells (F:Response) {m:ℕ} (hm:12≤m):
    |observe F (predicted (data m) 5) 0 1-observe F physical 0 1|<1/490 := by
  apply (physical_error F (by omega : 4≤m)).trans_lt
  have m12:12≤(m:ℝ):=by exact_mod_cast hm
  have den:2475*π*12^2≤2475*π*(m:ℝ)^2:=
    mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by norm_num) (by positivity)).2 m12) (by positivity)
  have B:=div_le_div_of_nonneg_left (show (0:ℝ)≤1051 by norm_num) (by positivity) den
  apply (add_le_add_right B _).trans_lt
  field_simp [pi_ne_zero]
  nlinarith [Real.pi_gt_d2]

#print axioms finite_bias
#print axioms physical_error
#print axioms twelve_shells
end
end AdS4CFT3.MellinMixedKKTwoShellDetectors
