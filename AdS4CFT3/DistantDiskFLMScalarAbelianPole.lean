import AdS4CFT3.DistantDiskFLMScalarCoefficientLimit

/-!
# Actual short-distance Gauss pole from a convergent coefficient sequence

For a sequence a_n→A, (1-w)∑a_n w^n→A as w↑1. The finite prefix
has vanishing weight, and the absolutely convergent tail is controlled
by the whole geometric sum. This yields the correct generic AdS₄ pole,
including the BF point and alternate branch.
-/
noncomputable section
open Real Filter Set
open scoped Topology BigOperators
namespace AdS4CFT3.DistantDiskFLM.ScalarGreen

theorem shifted_geometric_hasSum {w : ℝ} (P : 0≤w) (W : w<1) (N : ℕ) :
    HasSum (fun n : ℕ=>w^(n+N)) (w^N/(1-w)) := by
  have H:=(summable_geometric_of_lt_one P W).hasSum.mul_right (w^N)
  rw [tsum_geometric_of_lt_one P W] at H
  convert H using 1
  · funext n;rw [pow_add]
  · ring

theorem abelian_tail_bound {a : ℕ→ℝ} {A δ w : ℝ} (P : 0≤w) (W : w<1)
    (N : ℕ) (E : ∀n≥N,‖a n-A‖≤δ) (D : 0≤δ) :
    (1-w)*‖∑'n:ℕ,(a (n+N)-A)*w^(n+N)‖≤δ := by
  have H:=(shifted_geometric_hasSum P W N).mul_left δ
  have B : ‖∑'n:ℕ,(a (n+N)-A)*w^(n+N)‖≤δ*(w^N/(1-w)) := by
    apply tsum_of_norm_bounded H
    intro n;rw [norm_mul,Real.norm_of_nonneg (pow_nonneg P _)]
    exact mul_le_mul_of_nonneg_right (E _ (Nat.le_add_left N n)) (pow_nonneg P _)
  calc
    _≤(1-w)*(δ*(w^N/(1-w))):=mul_le_mul_of_nonneg_left B (sub_nonneg.mpr W.le)
    _=δ*w^N:=by field_simp [sub_ne_zero.mpr W.ne'] <;>ring
    _≤δ*1:=mul_le_mul_of_nonneg_left (pow_le_one₀ P W.le) D
    _=δ:=mul_one _

theorem prefix_vanishes (a : ℕ→ℝ) (A : ℝ) (N : ℕ) :
    Tendsto (fun w:ℝ=>(1-w)*∑n∈Finset.range N,(a n-A)*w^n)
      (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have C : Continuous (fun w:ℝ=>(1-w)*∑n∈Finset.range N,(a n-A)*w^n):=by fun_prop
  simpa using C.continuousAt.continuousWithinAt.tendsto (x:=(1:ℝ)) (s:=Iio (1:ℝ))

theorem abelian_pole {a : ℕ→ℝ} {A : ℝ} (L : Tendsto a atTop (𝓝 A))
    (S : ∀w:ℝ,0≤w→w<1→Summable (fun n=>a n*w^n)) :
    Tendsto (fun w:ℝ=>(1-w)*∑'n,a n*w^n) (𝓝[<] (1:ℝ)) (𝓝 A) := by
  apply Metric.tendsto_nhds.mpr
  intro ε E
  have H:=Metric.tendsto_nhds.mp L (ε/2) (by positivity)
  obtain ⟨N,HN⟩:=eventually_atTop.mp H
  have pref:=Metric.tendsto_nhds.mp (prefix_vanishes a A N) (ε/2) (by positivity)
  have pos : ∀ᶠ w in 𝓝[<] (1:ℝ),0<w :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
  filter_upwards [pref,pos,self_mem_nhdsWithin] with w F P (W:w<1)
  have Q:Summable (fun n:ℕ=>(a n-A)*w^n) := by
    convert (S w P.le W).sub ((summable_geometric_of_lt_one P.le W).mul_left A) using 1
    funext n;ring
  have eqn : ∑'n:ℕ,(a n-A)*w^n=(∑'n:ℕ,a n*w^n)-A/(1-w) := by
    have C:(fun n:ℕ=>(a n-A)*w^n)=(fun n=>a n*w^n-A*w^n):=by funext n;ring
    rw [C,(S w P.le W).tsum_sub ((summable_geometric_of_lt_one P.le W).mul_left A),
      tsum_mul_left,tsum_geometric_of_lt_one P.le W];ring
  have K : (1-w)*(∑'n:ℕ,(a n-A)*w^n)=(1-w)*(∑'n:ℕ,a n*w^n)-A := by
    rw [eqn];field_simp [sub_ne_zero.mpr W.ne'] <;>ring
  have B:=abelian_tail_bound P.le W N (fun n hn=>(by
    have G:=HN n hn;rw [Real.dist_eq,←Real.norm_eq_abs] at G;exact G.le)) (show 0≤ε/2 by positivity)
  rw [Real.dist_eq,←Real.norm_eq_abs,←K,←Q.sum_add_tsum_nat_add N,mul_add]
  calc
    _≤‖(1-w)*∑n∈Finset.range N,(a n-A)*w^n‖+
      (1-w)*‖∑'n:ℕ,(a (n+N)-A)*w^(n+N)‖:=by
      simpa only [norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr W.le)] using
        norm_add_le ((1-w)*∑n∈Finset.range N,(a n-A)*w^n)
          ((1-w)*∑'n:ℕ,(a (n+N)-A)*w^(n+N))
    _<ε/2+ε/2:=by
      rw [Real.dist_eq,sub_zero,←Real.norm_eq_abs] at F
      exact add_lt_add_of_lt_of_le F B
    _=ε:=by ring

theorem exact_hypergeometric_pole {d : ℝ} (D : 1/2<d) :
    Tendsto (fun w:ℝ=>(1-w)*hyperSeries d 0 w)
      (𝓝[<] (1:ℝ)) (𝓝 (poleAmplitude d)) :=
  abelian_pole (coefficient_limit D) (fun w P W=>series_summable D 0 (by rwa [abs_of_nonneg P]))

#print axioms exact_hypergeometric_pole
end AdS4CFT3.DistantDiskFLM.ScalarGreen
