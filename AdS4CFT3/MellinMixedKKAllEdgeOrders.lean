import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
/-!
# A convergent all-order edge law from the physical eleven-dimensional cut

The actual two normalized densities contain a common factor x^6. Their quotient
is (7/8) times a logarithmic charge shape. Put q=1−x². The shape has
nonnegative coefficients 1/(2n+1) at *every* order in q. The truncation
error below is rigorous at finite x, not an asymptotic matching ansatz.

The starting expression in `ratio` is exactly the 11D optical cut functional
at a sharp internal charge (CP42 `MellinMixedKKBulkEdge.actual`), including
all flux/volume constants. No finite-charge CFT weight is used. In
particular higher bulk edge derivatives are predictions rather than assumed
values for higher descendant-subtracted CFT finite differences.
-/
namespace AdS4CFT3.MellinMixedKKAllEdgeOrders
open Real Filter Finset Set
open scoped Topology
noncomputable section

def q (x : ℝ) : ℝ := 1-x^2
def y (x : ℝ) : ℝ := sqrt (q x)

/-- Ratio of the true mixed and contact optical charge densities. -/
def ratio (x : ℝ) : ℝ :=
  (224/(5*π)*x^6*(log (1+sqrt (1-x^2))-log x)) /
    ((256/(5*π)) * (x^6*sqrt (1-x^2)))

def weight (t : ℝ) (k : ℕ) : ℝ := t^k/(2*(k:ℝ)+1)
def trunc (N : ℕ) (t : ℝ) : ℝ := ∑k ∈ range N, weight t k

/-- Remainder with the zero of order N divided out. This definition also
has its regular value at t=0, unlike the raw quotient. -/
def tail (N : ℕ) (t : ℝ) : ℝ := ∑'k:ℕ, t^k/(2*((k+N:ℕ):ℝ)+1)

theorem domain {x : ℝ} (hx : 0<x) (hu : x<1) : 0<q x ∧ q x<1 := by
  unfold q; constructor <;> nlinarith

theorem ydomain {x : ℝ} (hx : 0<x) (hu : x<1) :
    0<y x ∧ y x<1 ∧ (y x)^2=q x := by
  have h:=domain hx hu
  unfold y
  exact ⟨sqrt_pos.mpr h.1, (sqrt_lt' (by norm_num)).mpr (by nlinarith [h.2]),
     sq_sqrt h.1.le⟩

theorem exact_shape {x : ℝ} (hx : 0<x) (hu : x<1) :
    ratio x/(7/8)=(log (1+y x)-log (1-y x))/(2*y x) := by
  obtain ⟨hp,hl,eq⟩:=ydomain hx hu
  have a : 1+y x ≠ 0 := by positivity
  have b : 1-y x ≠ 0 := by linarith
  have p : (1+y x)*(1-y x)=x^2 := by unfold q at eq; nlinarith
  have law := congrArg log p
  rw [log_mul a b,log_pow] at law
  change ((224/(5*π)*x^6*(log (1+y x)-log x)) /
    ((256/(5*π))*(x^6*y x)))/(7/8)=_
  field_simp [pi_pos.ne',hx.ne',hp.ne']
  norm_num1 at law
  linear_combination 1792 * law

/-- Exact series of the actual cut, after neither a fitted ansatz nor
a formal Taylor series interchange. -/
theorem series {x : ℝ} (hx : 0<x) (hu : x<1) :
    HasSum (weight (q x)) (ratio x/(7/8)) := by
  obtain ⟨hp,hl,eq⟩:=ydomain hx hu
  have s:=(hasSum_log_sub_log_of_abs_lt_one (by rwa [abs_of_pos hp])).div_const (2*y x)
  rw [exact_shape hx hu]
  apply s.congr_fun
  intro k
  rw [←eq,pow_add,pow_mul]
  unfold weight
  field_simp [hp.ne'] <;> ring

theorem tailSummable (N : ℕ) {t : ℝ} (h0 : 0≤t) (h1 : t<1) :
    Summable (fun k:ℕ => t^k/(2*((k+N:ℕ):ℝ)+1)) := by
  have hs := (hasSum_geometric_of_lt_one h0 h1).summable
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
  apply div_le_self (by positivity)
  have h:0≤((k+N:ℕ):ℝ) := by positivity
  linarith

theorem lower_tail (N : ℕ) {t : ℝ} (h0 : 0≤t) (h1 : t<1) :
    1/(2*(N:ℝ)+1) ≤ tail N t := by
  have z := (tailSummable N h0 h1).le_tsum 0 (fun k _=>by positivity)
  simpa only [tail,pow_zero,zero_add] using z

theorem upper_tail (N : ℕ) {t : ℝ} (h0 : 0≤t) (h1 : t<1) :
    tail N t ≤ (1-t)⁻¹/(2*(N:ℝ)+1) := by
  have g := (hasSum_geometric_of_lt_one h0 h1).div_const (2*(N:ℝ)+1)
  rw [←g.tsum_eq]
  apply (tailSummable N h0 h1).tsum_le_tsum _ g.summable
  intro k
  apply div_le_div_of_nonneg_left (pow_nonneg h0 k) (by positivity)
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) k]

/-- Multiplying `tail` by t^N gives exactly the omitted piece of the
physical optical density quotient. -/
theorem split {x : ℝ} (hx : 0<x) (hu : x<1) (N : ℕ) :
    ratio x/(7/8) = trunc N (q x)+(q x)^N*tail N (q x) := by
  have s := series hx hu
  rw [←s.tsum_eq,←s.summable.sum_add_tsum_nat_add N]
  unfold trunc tail
  congr 1
  rw [←tsum_mul_left]
  apply tsum_congr
  intro k
  unfold weight; rw [pow_add]; ring

/-- For any finite truncation, all three quantities are explicit in x;
the two error estimates agree at leading order. -/
theorem finite_error {x : ℝ} (hx : 0<x) (hu : x<1) (N : ℕ) :
    (q x)^N/(2*(N:ℝ)+1) ≤ ratio x/(7/8)-trunc N (q x) ∧
    ratio x/(7/8)-trunc N (q x) ≤ (q x)^N/((2*(N:ℝ)+1)*(1-q x)) := by
  have h := domain hx hu
  have a := mul_le_mul_of_nonneg_left (lower_tail N h.1.le h.2) (pow_nonneg h.1.le N)
  have b := mul_le_mul_of_nonneg_left (upper_tail N h.1.le h.2) (pow_nonneg h.1.le N)
  rw [split hx hu N,add_sub_cancel_left]
  constructor
  · simpa only [mul_one_div] using a
  · convert b using 1
    simp only [div_eq_mul_inv,mul_inv_rev]

theorem q_zero : Tendsto q (𝓝[<] 1) (𝓝 0) := by
  have c : Continuous q := by unfold q; fun_prop
  have z : q 1=0 := by norm_num [q]
  simpa only [z] using (c.continuousAt (x:=1)).tendsto.mono_left nhdsWithin_le_nhds

/-- Full sequential family of exact edge coefficients in the geometric
coordinate q=1−x². The derivative order N is arbitrary. -/
theorem coefficient (N : ℕ) :
    Tendsto (fun x => (ratio x/(7/8)-trunc N (q x))/(q x)^N)
      (𝓝[<] 1) (𝓝 (1/(2*(N:ℝ)+1))) := by
  have lim : Tendsto (fun x:ℝ=>x) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have good : ∀ᶠ x:ℝ in 𝓝[<] 1, 0<x ∧ x<1 :=
    (lim.eventually_const_lt (by norm_num)).and self_mem_nhdsWithin
  have qinv : Tendsto (fun x => (1-q x)⁻¹/(2*(N:ℝ)+1)) (𝓝[<] 1)
      (𝓝 (1/(2*(N:ℝ)+1))) := by
    simpa using ((((tendsto_const_nhds (x:=(1:ℝ))).sub q_zero).inv₀ (by norm_num)).div_const (2*(N:ℝ)+1))
  have h : Tendsto (fun x=>tail N (q x)) (𝓝[<] 1) (𝓝 (1/(2*(N:ℝ)+1))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds qinv
    · filter_upwards [good] with x hx
      have d:=domain hx.1 hx.2
      exact lower_tail N d.1.le d.2
    · filter_upwards [good] with x hx
      have d:=domain hx.1 hx.2
      exact upper_tail N d.1.le d.2
  apply h.congr'
  filter_upwards [good] with x hx
  rw [split hx.1 hx.2 N,add_sub_cancel_left]
  field_simp [(domain hx.1 hx.2).1.ne']

#print axioms series
#print axioms finite_error
#print axioms coefficient
end
end AdS4CFT3.MellinMixedKKAllEdgeOrders
