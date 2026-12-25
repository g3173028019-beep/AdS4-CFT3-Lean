import AdS4CFT3.MellinMixedKKAllEdgeOrders
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
/-!
# All orders in the physical inward charge coordinate

A detector measures the charge fraction `x`, not its square deficit
`q=1−x²`. For `h=1−x`, q=h(2−h); angular moments from the exact log
cut therefore contribute to several inward derivatives. The finite binomial
transform obtained below controls every coefficient and never differentiates
a pointwise asymptotic expansion.

In particular the one-sided third inward derivative inferred by subtracting
the lower bulk jets is 72/35, and the fourth is 664/105. Both normalize the
true ratio by its edge value 7/8.
-/
namespace AdS4CFT3.MellinMixedKKInwardJets
open Real Filter Finset Polynomial
open MellinMixedKKAllEdgeOrders (ratio q weight trunc tail)
open scoped Topology
noncomputable section

/-- Inward distance from the largest allowed internal charge. -/
def h (x : ℝ) : ℝ := 1-x

def term (k : ℕ) : ℝ[X] := C (1/(2*(k:ℝ)+1)) *
  (X*(C 2-X))^k

/-- Finite truncation which contains every monomial through order N. -/
def approx (N : ℕ) : ℝ[X] := ∑k ∈ range (N+1), term k

def jet (n : ℕ) : ℝ := (approx n).coeff n

theorem q_eq (x : ℝ) : q x=h x*(2-h x) := by unfold q h; ring

theorem eval_approx (x : ℝ) (N : ℕ) :
    (approx N).eval (h x)=trunc (N+1) (q x) := by
  simp only [approx,trunc,term,eval_finsetSum,eval_mul,eval_pow,eval_sub,eval_C,
    eval_X,weight,q_eq,div_eq_mul_inv,one_mul]
  apply sum_congr rfl; intro k hk; ring

/-- The lowest inward power of the k-th q term is k. -/
theorem vanishes {n k : ℕ} (hkn : n<k) : (term k).coeff n=0 := by
  simp [term,mul_pow,coeff_X_pow_mul',Nat.not_le.mpr hkn]

theorem stabilized {n N : ℕ} (hn : n≤N) : (approx N).coeff n=jet n := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simp [jet]
  | succ k ih =>
    change (∑i ∈ range (n+(k+1)+1),term i).coeff n=_
    rw [sum_range_succ,coeff_add,vanishes (by omega : n<n+(k+1)),add_zero]
    exact ih (by omega)

/-- Closed finite transform of the q-series, including all signs and
binomial multiplicities. For out-of-range j, the binomial vanishes. -/
theorem term_coeff (k n : ℕ) (hk : k≤n) :
    (term k).coeff n =
      (1/(2*(k:ℝ)+1)) * (-1:ℝ)^k *
      (-2:ℝ)^(k-(n-k))*(k.choose (n-k):ℝ) := by
  have e : (C 2-X:ℝ[X]) = C (-1) * (X+C (-2)) := by simp; ring
  unfold term
  rw [mul_pow,coeff_C_mul,coeff_X_pow_mul',if_pos hk,e,mul_pow,←C_pow,
    coeff_C_mul,coeff_X_add_C_pow]
  ring

theorem formula (n : ℕ) : jet n =
    ∑k ∈ range (n+1), (1/(2*(k:ℝ)+1))*(-1:ℝ)^k*
      (-2:ℝ)^(k-(n-k))*(k.choose (n-k):ℝ) := by
  unfold jet approx; rw [finsetSum_coeff]
  apply sum_congr rfl; intro k hk; exact term_coeff _ _ (by have := mem_range.mp hk; omega)

theorem first_six :
    jet 0=1 ∧ jet 1=2/3 ∧ jet 2=7/15 ∧ jet 3=12/35 ∧
      jet 4=83/315 ∧ jet 5=146/693 := by
  norm_num [formula,sum_range_succ,Nat.choose]

/-- At arbitrary inward distance, keep the finite tail of a polynomial
after the first N powers have been removed. -/
def polyTail (P : ℝ[X]) (N : ℕ) (v : ℝ) : ℝ :=
  ∑j ∈ range (P.natDegree+1), P.coeff (N+j)*v^j

theorem tail_split (P : ℝ[X]) (N : ℕ) (v : ℝ) :
    P.eval v = (∑j ∈ range N,P.coeff j*v^j) + v^N*polyTail P N v := by
  rw [eval_eq_sum_range' (n:=N+(P.natDegree+1)) (by omega),sum_range_add]
  congr 1
  unfold polyTail; rw [mul_sum]
  apply sum_congr rfl; intro j hj
  rw [pow_add]; ring

theorem poly_zero (P : ℝ[X]) (N : ℕ) : polyTail P N 0=P.coeff N := by
  unfold polyTail; rw [sum_eq_single 0]
  · simp
  · intro k hk h; simp [zero_pow h]
  · simp

theorem poly_cont (P : ℝ[X]) (N : ℕ) : Continuous (polyTail P N) := by
  unfold polyTail; fun_prop

theorem h_zero : Tendsto h (𝓝[<] 1) (𝓝 0) := by
  have z : h 1=0 := by norm_num [h]
  have c : Continuous h := by unfold h; fun_prop
  simpa only [z] using (c.continuousAt (x:=1)).tendsto.mono_left nhdsWithin_le_nhds

theorem tail_limit (N : ℕ) :
    Tendsto (fun x=>tail N (q x)) (𝓝[<] 1) (𝓝 (1/(2*(N:ℝ)+1))) := by
  apply (MellinMixedKKAllEdgeOrders.coefficient N).congr'
  have lim : Tendsto (fun x:ℝ=>x) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have G : ∀ᶠ x:ℝ in 𝓝[<] 1,0<x ∧ x<1 :=
    (lim.eventually_const_lt (by norm_num)).and self_mem_nhdsWithin
  filter_upwards [G] with x hh
  obtain ⟨hx,hu⟩:=hh
  rw [MellinMixedKKAllEdgeOrders.split hx hu N,add_sub_cancel_left]
  field_simp [(MellinMixedKKAllEdgeOrders.domain hx hu).1.ne']

/-- Physically normalized difference quotient after removing all lower
inward jets. This is valid for every order, not only the quadratic edge. -/
theorem inward (N : ℕ) :
    Tendsto (fun x => (ratio x/(7/8) - ∑k ∈ range N, jet k*(h x)^k)/(h x)^N)
        (𝓝[<] 1) (𝓝 (jet N)) := by
  have lim : Tendsto (fun x:ℝ=>x) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have G : ∀ᶠ x:ℝ in 𝓝[<] 1, 0<x ∧ x<1 :=
    (lim.eventually_const_lt (by norm_num)).and self_mem_nhdsWithin
  have good : Tendsto (fun x=>polyTail (approx N) N (h x)) (𝓝[<] 1) (𝓝 (jet N)) := by
    simpa only [Function.comp_def,poly_zero,jet] using
      ((poly_cont (approx N) N).continuousAt.tendsto.comp h_zero)
  have e := (h_zero.mul (((tendsto_const_nhds (x:=(2:ℝ))).sub h_zero).pow (N+1))).mul
    (tail_limit (N+1))
  have errzero : Tendsto (fun x=>h x*(2-h x)^(N+1)*tail (N+1) (q x))
        (𝓝[<] 1) (𝓝 0) := by simpa using e
  apply (show Tendsto (fun x=>polyTail (approx N) N (h x)+h x*(2-h x)^(N+1)*tail (N+1) (q x))
      (𝓝[<] 1) (𝓝 (jet N)) by simpa using good.add errzero).congr'
  filter_upwards [G] with x hx
  rw [MellinMixedKKAllEdgeOrders.split hx.1 hx.2 (N+1),←eval_approx,tail_split (approx N) N, q_eq]
  have S : (∑ k ∈ range N,(approx N).coeff k*h x^k) = ∑k ∈ range N,jet k*h x^k := by
    apply sum_congr rfl; intro k hk; rw [stabilized (le_of_lt (mem_range.mp hk))]
  rw [S,mul_pow,pow_succ (h x) N]
  apply (eq_div_iff (pow_ne_zero _ (show h x ≠ 0 by unfold h; linarith [hx.2]))).2
  ring

/-- Predictions for the ordinary third and fourth inward derivatives.
They use 3! and 4!, respectively, rather than Taylor coefficients. -/
theorem third_fourth :
    Tendsto (fun x=>6*(ratio x/(7/8)-(1+(2/3)*h x+(7/15)*(h x)^2))/(h x)^3)
      (𝓝[<] 1) (𝓝 (72/35)) ∧
    Tendsto (fun x=>24*(ratio x/(7/8)-(1+(2/3)*h x+(7/15)*(h x)^2+(12/35)*(h x)^3))/(h x)^4)
      (𝓝[<] 1) (𝓝 (664/105)) := by
  obtain ⟨h0,h1,h2,h3,h4,_⟩:=first_six
  constructor
  · have p := (tendsto_const_nhds (x:=(6:ℝ))).mul (inward 3)
    convert! p using 1
    · ext x; norm_num [sum_range_succ,h0,h1,h2,h3]; ring
    · norm_num [h3]
  · have p := (tendsto_const_nhds (x:=(24:ℝ))).mul (inward 4)
    convert! p using 1
    · ext x; norm_num [sum_range_succ,h0,h1,h2,h3,h4]; ring
    · norm_num [h4]

#print axioms inward
#print axioms third_fourth
end
end AdS4CFT3.MellinMixedKKInwardJets
