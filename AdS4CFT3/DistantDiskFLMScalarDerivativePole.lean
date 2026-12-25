import AdS4CFT3.DistantDiskFLMScalarAbelianPole
import AdS4CFT3.DistantDiskFLMScalarConformalChecks

/-!
# Actual leading derivative of the Gauss pole

The derivative series has weights (n+1) w^n; their positive
normalization is (1-w)^(-2). A second Abelian estimate yields
(1-w)²H'(w)→Γ(c)/(Γ(a)Γ(b)), sufficient to evaluate rather
than assume the physical outgoing small-sphere flux.
-/
noncomputable section
open Real Filter Set
open scoped Topology BigOperators
namespace AdS4CFT3.DistantDiskFLM.ScalarGreen

theorem positive_weight_tail_bound {w : ℝ} (P : 0≤w) (W : w<1) (N : ℕ):
    (∑'n:ℕ,(((n+N:ℕ):ℝ)+1)*w^(n+N)) ≤ (1-w)⁻¹^2 := by
  have G:=geometric_weight_sum P W
  have S:=G.summable
  have H:=S.sum_add_tsum_nat_add N
  rw [G.tsum_eq] at H
  rw [←H]
  have B:0≤∑n∈Finset.range N,((n:ℝ)+1)*w^n:=Finset.sum_nonneg (fun i _=>by positivity)
  linarith

theorem weighted_abelian_tail {a : ℕ→ℝ} {A δ w : ℝ} (P : 0≤w) (W : w<1)
    (N : ℕ) (E : ∀n≥N,‖a n-A‖≤δ) (D : 0≤δ) :
    (1-w)^2*‖∑'n:ℕ,(a (n+N)-A)*(((n+N:ℕ):ℝ)+1)*w^(n+N)‖≤δ := by
  let g (n:ℕ):ℝ:=(((n+N:ℕ):ℝ)+1)*w^(n+N)
  have S:Summable g:=(summable_nat_add_iff N).mpr (geometric_weight_sum P W).summable
  have B:‖∑'n:ℕ,(a (n+N)-A)*(((n+N:ℕ):ℝ)+1)*w^(n+N)‖≤δ*(∑'n,g n) := by
    apply tsum_of_norm_bounded (S.hasSum.mul_left δ)
    intro n
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : 0≤((n+N:ℕ):ℝ)+1),
      Real.norm_of_nonneg (pow_nonneg P _)]
    unfold g
    calc
      _=‖a (n+N)-A‖*(((n+N:ℕ):ℝ)+1)*w^(n+N):=rfl
      _≤δ*(((n+N:ℕ):ℝ)+1)*w^(n+N):=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (E _ (Nat.le_add_left N n)) (by positivity)) (pow_nonneg P _)
      _=_:=by ring
  have G : (∑'n,g n)≤(1-w)⁻¹^2 := by
    exact positive_weight_tail_bound P W N
  calc
    _≤(1-w)^2*(δ*(∑'n,g n)):=mul_le_mul_of_nonneg_left B (sq_nonneg _)
    _≤(1-w)^2*(δ*(1-w)⁻¹^2):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left G D) (sq_nonneg _)
    _=δ:=by field_simp [sub_ne_zero.mpr W.ne'] <;>ring

theorem weighted_prefix_vanishes (a : ℕ→ℝ) (A : ℝ) (N : ℕ):
    Tendsto (fun w:ℝ=>(1-w)^2*∑n∈Finset.range N,(a n-A)*((n:ℝ)+1)*w^n)
      (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have C : Continuous (fun w:ℝ=>(1-w)^2*∑n∈Finset.range N,(a n-A)*((n:ℝ)+1)*w^n):=by fun_prop
  simpa using C.continuousAt.continuousWithinAt.tendsto (x:=(1:ℝ)) (s:=Iio (1:ℝ))

theorem weighted_abelian_pole {a : ℕ→ℝ} {A : ℝ} (L : Tendsto a atTop (𝓝 A))
    (S : ∀w:ℝ,0≤w→w<1→Summable (fun n=>a n*((n:ℝ)+1)*w^n)) :
    Tendsto (fun w:ℝ=>(1-w)^2*∑'n,a n*((n:ℝ)+1)*w^n) (𝓝[<] (1:ℝ)) (𝓝 A) := by
  apply Metric.tendsto_nhds.mpr
  intro ε E
  obtain ⟨N,HN⟩:=eventually_atTop.mp (Metric.tendsto_nhds.mp L (ε/2) (by positivity))
  have pref:=Metric.tendsto_nhds.mp (weighted_prefix_vanishes a A N) (ε/2) (by positivity)
  have pos : ∀ᶠ w in 𝓝[<] (1:ℝ),0<w :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
  filter_upwards [pref,pos,self_mem_nhdsWithin] with w F P (W:w<1)
  have G:=geometric_weight_sum P.le W
  have J:Summable (fun n:ℕ=>A*((n:ℝ)+1)*w^n):=by
    convert G.summable.mul_left A using 1;funext n;ring
  have Q:Summable (fun n:ℕ=>(a n-A)*((n:ℝ)+1)*w^n) := by
    convert (S w P.le W).sub J using 1;funext n;ring
  have eqn : ∑'n:ℕ,(a n-A)*((n:ℝ)+1)*w^n=
      (∑'n:ℕ,a n*((n:ℝ)+1)*w^n)-A*(1-w)⁻¹^2 := by
    have C:(fun n:ℕ=>(a n-A)*((n:ℝ)+1)*w^n)=
      (fun n=>a n*((n:ℝ)+1)*w^n-A*((n:ℝ)+1)*w^n):=by funext n;ring
    rw [C,(S w P.le W).tsum_sub J]
    congr 1
    have H:=(G.mul_left A).tsum_eq
    simpa only [mul_assoc] using H
  have K:(1-w)^2*(∑'n:ℕ,(a n-A)*((n:ℝ)+1)*w^n)=
      (1-w)^2*(∑'n:ℕ,a n*((n:ℝ)+1)*w^n)-A:=by
    rw [eqn];field_simp [sub_ne_zero.mpr W.ne'] <;>ring
  have B:=weighted_abelian_tail P.le W N (fun n hn=>(by
    have G:=HN n hn;rw [Real.dist_eq,←Real.norm_eq_abs] at G;exact G.le)) (show 0≤ε/2 by positivity)
  rw [Real.dist_eq,←Real.norm_eq_abs,←K,←Q.sum_add_tsum_nat_add N,mul_add]
  calc
    _≤‖(1-w)^2*∑n∈Finset.range N,(a n-A)*((n:ℝ)+1)*w^n‖+
       (1-w)^2*‖∑'n:ℕ,(a (n+N)-A)*(((n+N:ℕ):ℝ)+1)*w^(n+N)‖:=by
      have Triangle:=norm_add_le ((1-w)^2*∑n∈Finset.range N,(a n-A)*((n:ℝ)+1)*w^n)
          ((1-w)^2*∑'n:ℕ,(a (n+N)-A)*(((n+N:ℕ):ℝ)+1)*w^(n+N))
      have E : ‖(1-w)^2*(∑'n:ℕ,(a (n+N)-A)*(((n+N:ℕ):ℝ)+1)*w^(n+N))‖=
          (1-w)^2*‖∑'n:ℕ,(a (n+N)-A)*(((n+N:ℕ):ℝ)+1)*w^(n+N)‖ := by
        rw [norm_mul,Real.norm_of_nonneg (sq_nonneg (1-w))]
      rwa [E] at Triangle
    _<ε/2+ε/2:=by
      rw [Real.dist_eq,sub_zero,←Real.norm_eq_abs] at F
      exact add_lt_add_of_lt_of_le F B
    _=ε:=by ring

theorem exact_hypergeometric_derivative_pole {d : ℝ} (D : 1/2<d):
    Tendsto (fun w:ℝ=>(1-w)^2*hyperSeries d 1 w)
      (𝓝[<] (1:ℝ)) (𝓝 (poleAmplitude d)) := by
  have L: Tendsto (fun n:ℕ=>coefficient d (n+1)) atTop (𝓝 (poleAmplitude d)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (coefficient_limit D)
  have S (w : ℝ) (P : 0≤w) (W : w<1) :
      Summable (fun n:ℕ=>coefficient d (n+1)*((n:ℝ)+1)*w^n) := by
    convert series_summable D 1 (by rwa [abs_of_nonneg P]) using 1
    funext n; simp only [seriesJet,Nat.cast_add,Nat.cast_one];ring
  apply (weighted_abelian_pole L S).congr
  intro w
  unfold hyperSeries
  congr 1; apply tsum_congr; intro n
  simp only [seriesJet,Nat.cast_add,Nat.cast_one];ring

#print axioms exact_hypergeometric_derivative_pole
end AdS4CFT3.DistantDiskFLM.ScalarGreen
