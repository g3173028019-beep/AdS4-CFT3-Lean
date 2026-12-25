import AdS4CFT3.MellinBPSFlatEulerSum
import AdS4CFT3.MellinAllBPSHighEnergyRay
/-!
# Endpoint continuation of the actual radial oscillator sum

In many AdS₄ KK channels neither Euler numerator is positive. A
literal beta density at that endpoint would be invalid. The shift of
one numerator is instead a finite telescope of hypergeometric
weights; even its boundary term is exhibited explicitly. The algebra
never divides by b+m, which may vanish at a physical terminating pole.
-/
namespace AdS4CFT3.MellinBPSFlatContiguousWeights
open Finset Filter
open scoped Topology
noncomputable section

def coef (a b c:ℝ):ℕ→ℝ
  | 0=>1
  | m+1=>coef a b c m*((a+m)*(b+m))/(((m:ℝ)+1)*(c+m))

theorem interchange (a b c:ℝ) (m:ℕ):
    ((b+m)*coef a b c m)=b*coef a (b+1) c m:=by
  induction m with
  | zero=>simp [coef]
  | succ m ih=>
    rw [coef,coef];push_cast
    rw [show b+((m:ℝ)+1)=b+1+m by ring]
    linear_combination ((a+m)*(b+1+m)/(((m:ℝ)+1)*(c+m)))*ih

theorem cross (a b c:ℝ) (m:ℕ):coef a b c (m+1)=
    coef a (b+1) c m*((a+m)*b)/(((m:ℝ)+1)*(c+m)):=by
  rw [coef];linear_combination ((a+m)/(((m:ℝ)+1)*(c+m)))*interchange a b c m

def difference (a b c:ℝ) (m:ℕ):ℝ:=
  (c-b-1)*coef a b c m-(c-a-b-1)*coef a (b+1) c m

theorem boundary_step (a b c:ℝ) (C:0<c) (m:ℕ):
    difference a b c (m+1)=(a+((m+1:ℕ):ℝ))*coef a (b+1) c (m+1)-
      (a+m)*coef a (b+1) c m:=by
  unfold difference;rw [cross a b c m,coef]
  push_cast
  field_simp [show (m:ℝ)+1≠0 by positivity,show c+(m:ℝ)≠0 by positivity] <;> ring

theorem telescope (a b c:ℝ) (C:0<c) (n:ℕ):
    ∑m∈range (n+1),difference a b c m=(a+n)*coef a (b+1) c n:=by
  induction n with
  | zero=>simp [difference,coef] <;> ring
  | succ n ih=>rw [sum_range_succ,ih,boundary_step _ _ _ C];ring

/-- This estimate permits the auxiliary stepped parameter b to reach
one, even though the original subextremal BPS bound is b≤1/2. -/
theorem ratio_bound {a b c:ℝ} (A:a≤1/2) (B:b≤1) (C:5/2≤c) (n:ℕ)
    (ha:0≤a+n) (hb:0≤b+n):
    0≤(a+n)*(b+n)/(((n:ℝ)+1)*(c+n)) ∧
      (a+n)*(b+n)/(((n:ℝ)+1)*(c+n))≤(((n:ℝ)+1)/(n+2))^2:=by
  have n0:0≤(n:ℝ):=Nat.cast_nonneg _
  have c0:0<c+n:=by linarith
  constructor
  · exact div_nonneg (mul_nonneg ha hb) (by positivity)
  calc _≤(1/2+(n:ℝ))*(1+n)/((n+1)*(c+n)):=by
         apply div_le_div_of_nonneg_right _ (by positivity)
         exact mul_le_mul (by linarith) (by linarith) hb (by positivity)
       _≤(1/2+(n:ℝ))*(1+n)/((n+1)*(5/2+n)):=by
         apply div_le_div_of_nonneg_left (by positivity) (by positivity)
         exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
       _≤_:=by
         rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)];nlinarith

def State (a b c:ℝ):Prop:=
  ∃K:ℝ,0≤K ∧ ∀ᶠm:ℕ in atTop,|coef a b c m|≤K/((m:ℝ)+1)^2

theorem decay {a b c:ℝ} (A:a≤1/2) (B:b≤1) (C:5/2≤c):State a b c:=by
  obtain ⟨N,hN⟩:=exists_nat_gt (max (-a) (-b))
  let K:=|coef a b c N| *((N:ℝ)+1)^2
  have K0:0≤K:=by unfold K;positivity
  refine ⟨K,K0,?_⟩
  filter_upwards [eventually_ge_atTop N] with m hm
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le hm;clear hm
  induction r with
  | zero=>simp only [Nat.add_zero];unfold K;rw [mul_div_cancel_right₀ _ (by positivity)]
  | succ r ih=>
    have nr:(N:ℝ)≤((N+r:ℕ):ℝ):=by exact_mod_cast (show N≤N+r by omega)
    have h:=ratio_bound A B C (N+r) (by linarith [le_max_left (-a) (-b)])
      (by linarith [le_max_right (-a) (-b)])
    rw [Nat.add_succ,coef,mul_div_assoc,abs_mul,abs_of_nonneg h.1]
    calc _≤K/(((N+r:ℕ):ℝ)+1)^2*((((N+r:ℕ):ℝ)+1)/(((N+r:ℕ):ℝ)+2))^2:=
           mul_le_mul ih h.2 h.1 (by positivity)
         _=_:=by
           rw [Nat.cast_succ];set x:=((N+r:ℕ):ℝ);have hx:0≤x:=by positivity
           field_simp [show x+1≠0 by linarith,show x+2≠0 by linarith,
             show x+1+1≠0 by linarith] <;> ring

theorem sums {a b c:ℝ} (D:State a b c):Summable (fun n=>|coef a b c n|):=by
  obtain ⟨K,K0,H⟩:=D
  have S:Summable (fun n:ℕ=>1/((n:ℝ)+1)^2):=by
    simpa using (summable_nat_add_iff (f:=fun n:ℕ=>1/(n:ℝ)^2) 1).2
      (Real.summable_one_div_nat_pow.2 (by decide:1<2))
  apply Summable.of_norm_bounded_eventually_nat (S.mul_left K)
  simpa only [Real.norm_eq_abs,abs_abs,mul_one_div,Pi.mul_apply] using H

theorem surface {a b c:ℝ} (D:State a b c):
    Tendsto (fun m:ℕ=>(a+m)*coef a b c m) atTop (𝓝 0):=by
  obtain ⟨K,K0,H⟩:=D
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (g:=fun m:ℕ=>(|a|+1)*K*(1/((m:ℝ)+1))) (Eventually.of_forall fun _=>norm_nonneg _)
  · filter_upwards [H] with m hm
    have P:0≤(m:ℝ):=Nat.cast_nonneg _
    have z:|a+(m:ℝ)|≤(|a|+1)*((m:ℝ)+1):=by
      calc _≤|a|+|(m:ℝ)|:=abs_add_le .. 
           _≤_:=by rw [abs_of_nonneg P];nlinarith [mul_nonneg (abs_nonneg a) P]
    rw [Real.norm_eq_abs,abs_mul]
    calc _≤((|a|+1)*((m:ℝ)+1))*(K/((m:ℝ)+1)^2):=
           mul_le_mul z hm (abs_nonneg _) (by positivity)
         _=(|a|+1)*K*(1/((m:ℝ)+1)):=by field_simp [show (m:ℝ)+1≠0 by positivity] <;> ring
  · simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((|a|+1)*K)

#print axioms telescope
#print axioms surface
end
end AdS4CFT3.MellinBPSFlatContiguousWeights
