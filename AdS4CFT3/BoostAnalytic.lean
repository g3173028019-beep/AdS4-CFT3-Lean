import AdS4CFT3.BoostBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Convergent exponential vectors for actual noncompact generators
No bounded-generator assumption is made. We work on the dense PBW core,
where iterates are genuine finite polynomials, then sum in the Hilbert completion. -/
namespace AdS4CFT3.BoostAnalytic
open MvPolynomial CartesianHarmonics BallJacobi JacobiNorm HilbertPackets BoostBounds Filter
open scoped Topology BigOperators
noncomputable section

def gen (d : Dimension) (i : Fin 3) (a c : ℂ) : Module.End ℂ (Boundary d) := a • P d i+c • K d i

def grow (d : Dimension) (k n : ℕ) : ℝ := 2^n*rising (2*d.val+k+1) n

theorem grow_pos (d : Dimension) (k n : ℕ) : 0<grow d k n := by
  have := d.property
  exact mul_pos (pow_pos zero_lt_two n) (rising_pos (by positivity) n)

theorem grow_up (d : Dimension) (k n : ℕ) :
    grow d k (n+1)=2*(2*d.val+k+1)*grow d (k+1) n := by
  simp only [grow,rising_succ_left,pow_succ,Nat.cast_succ];ring_nf

theorem grow_mono (d : Dimension) {j k : ℕ} (h : j≤k) (n : ℕ) : grow d j n≤grow d k n := by
  unfold grow rising
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.prod_le_prod₀
  · intro m hm;have := d.property;positivity
  · intro m hm;exact_mod_cast (show 2*d.val+(j:ℝ)+1+(m:ℝ)≤2*d.val+k+1+m by gcongr)

private theorem shifted (d : Dimension) (i : Fin 3) (a c : ℂ) (n : ℕ) (p : Boundary d) :
    (gen d i a c^(n+1)) p =
      a • ((gen d i a c^n) (P d i p))+c • ((gen d i a c^n) (K d i p)) := by
  rw [pow_succ,Module.End.mul_apply]
  change (gen d i a c^n) (a • (P d i p)+c • (K d i p))=_
  rw [map_add,map_smul,map_smul]

/-- Simultaneous energy control on arbitrary real-form/complexified axis boosts. -/
theorem iter_bound (d : Dimension) (i : Fin 3) {a c : ℂ} (ha : ‖a‖≤1) (hc : ‖c‖≤1)
    (n k : ℕ) (p : Boundary d) (hp : Hom d k p) :
    ‖(gen d i a c^n) p‖≤grow d k n*‖p‖ := by
  induction n generalizing k p with
  | zero => simp [grow,rising]
  | succ n ih =>
    rw [shifted]
    have hP := (energy_estimate d i k p hp).2
    have hK := (energy_estimate d i k p hp).1
    have A : ‖(gen d i a c^n) (P d i p)‖≤grow d (k+1) n*((2*d.val+k+1)*‖p‖) :=
      (ih _ _ (Pdeg d i hp)).trans (mul_le_mul_of_nonneg_left
        (hP.trans (mul_le_mul_of_nonneg_right (b_le d k) (norm_nonneg p))) (grow_pos d _ _).le)
    have B : ‖(gen d i a c^n) (K d i p)‖≤grow d (k+1) n*((2*d.val+k+1)*‖p‖) := by
      cases k with
      | zero =>
        rw [Kdeg0 d i hp,map_zero,_root_.norm_zero]
        exact mul_nonneg (grow_pos d _ _).le (mul_nonneg (by have := d.property;positivity) (norm_nonneg _))
      | succ j =>
        refine (ih _ _ (Kdeg d i hp)).trans (mul_le_mul (grow_mono d (k:=j+1+1) (by omega) n) ?_ (norm_nonneg _) (grow_pos d _ _).le)
        refine hK.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (bmono d _).trans (b_le d _)
    have hao (x : Boundary d) : ‖a • x‖≤‖x‖ := by simpa [norm_smul] using mul_le_mul_of_nonneg_right ha (norm_nonneg x)
    have hco (x : Boundary d) : ‖c • x‖≤‖x‖ := by simpa [norm_smul] using mul_le_mul_of_nonneg_right hc (norm_nonneg x)
    exact (norm_add_le _ _).trans ((add_le_add ((hao _).trans A) ((hco _).trans B)).trans_eq (by rw [grow_up];ring))

def maj (A r : ℝ) (n : ℕ) : ℝ := r^n*rising A n / n.factorial
theorem maj_nn {A r : ℝ} (hA : 0<A) (hr : 0≤r) (n : ℕ) : 0≤maj A r n := by
  exact div_nonneg (mul_nonneg (pow_nonneg hr _) (rising_pos hA _).le) (by positivity)
theorem maj_step (A r : ℝ) (n : ℕ) :
    maj A r (n+1)*((n:ℝ)+1)=r*(A+n)*maj A r n := by
  rw [maj,maj,pow_succ,rising_succ_right,Nat.factorial_succ]
  push_cast
  have H : (n.factorial:ℝ)≠0 := by positivity
  have N : (n:ℝ)+1≠0 := by positivity
  field_simp <;> ring

/-- Uniform nonzero analyticity radius, independent of the starting degree. -/
theorem maj_summable {A r : ℝ} (hA : 0<A) (hr : 0≤r) (hr' : r<1) : Summable (maj A r) := by
  let c := (r+1)/2
  have hc : r<c := by dsimp [c];linarith
  have hc1 : c<1 := by dsimp [c];linarith
  obtain ⟨N,hN⟩ := exists_nat_gt ((r*A-c)/(c-r))
  have hf : r*A-c<(N:ℝ)*(c-r) := (div_lt_iff₀ (sub_pos.mpr hc)).mp hN
  apply summable_of_ratio_norm_eventually_le hc1
  filter_upwards [eventually_ge_atTop N] with n hNn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (maj_nn hA hr _),abs_of_nonneg (maj_nn hA hr _)]
  have hnc : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hNn
  have hcprod := mul_le_mul_of_nonneg_right hnc (sub_nonneg.mpr hc.le)
  have hrat : r*(A+n)≤c*((n:ℝ)+1) := by nlinarith only [hf,hcprod]
  apply le_of_mul_le_mul_right (a:=((n:ℝ)+1)) _ (by positivity)
  rw [maj_step]
  nlinarith only [mul_le_mul_of_nonneg_right hrat (maj_nn hA hr n)]

def term (d : Dimension) (T : Module.End ℂ (Boundary d)) (z : ℂ) (p : Boundary d) (n : ℕ) :
    UniformSpace.Completion (Boundary d) := (z^n/n.factorial) • (↑((T^n) p) : UniformSpace.Completion (Boundary d))

theorem term_norm (d : Dimension) (T : Module.End ℂ (Boundary d)) (z : ℂ) (p : Boundary d) (n : ℕ) :
    ‖term d T z p n‖=(‖z‖^n/(n.factorial:ℝ))*‖(T^n) p‖ := by
  rw [term,norm_smul,norm_div,norm_pow,UniformSpace.Completion.norm_coe];simp

theorem homogeneous_absolute (d : Dimension) (i : Fin 3) {a c : ℂ} (ha : ‖a‖≤1) (hc : ‖c‖≤1)
    {z : ℂ} (hz : 2*‖z‖<1) (k : ℕ) (p : Boundary d) (hp : Hom d k p) :
    Summable (fun n=>‖term d (gen d i a c) z p n‖) := by
  have hA : 0<2*d.val+k+1 := by have := d.property;positivity
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
    (f:=fun n=>maj (2*d.val+k+1) (2*‖z‖) n*‖p‖) _ ((maj_summable hA (by positivity) hz).mul_right _)
  intro n;rw [term_norm]
  apply (mul_le_mul_of_nonneg_left (iter_bound d i ha hc n k p hp) (by positivity : 0≤‖z‖^n/(n.factorial:ℝ))).trans_eq
  unfold grow maj;rw [mul_pow];ring

def piece (d : Dimension) (k : ℕ) (p : Boundary d) : Boundary d := homogeneousComponent k p
theorem piece_sum (d : Dimension) (p : Boundary d) :
    ∑ k∈Finset.range ((p:CPoly).totalDegree+1),piece d k p=p := sum_homogeneousComponent p

theorem term_sum (d : Dimension) (T : Module.End ℂ (Boundary d)) (z : ℂ) (p : Boundary d) (n : ℕ) :
    term d T z p n=∑ k∈Finset.range ((p:CPoly).totalDegree+1),term d T z (piece d k p) n := by
  let S := Finset.range ((p:CPoly).totalDegree+1)
  have hh : (T^n) p=∑ k∈S,(T^n) (piece d k p) := by rw [←map_sum,piece_sum]
  let j : Boundary d →ₗᵢ[ℂ] UniformSpace.Completion (Boundary d) := UniformSpace.Completion.toComplₗᵢ
  change (z^n/n.factorial) • j ((T^n) p)=∑ k∈S,(z^n/n.factorial) • j ((T^n) (piece d k p))
  rw [hh,map_sum,Finset.smul_sum]

/-- Every vector in the dense polynomial core is an analytic vector for
the noncompact generator; the operator exponential series genuinely
converges in the completed single-particle Hilbert space. -/
theorem absolute (d : Dimension) (i : Fin 3) {a c : ℂ} (ha : ‖a‖≤1) (hc : ‖c‖≤1)
    {z : ℂ} (hz : 2*‖z‖<1) (p : Boundary d) : Summable (fun n=>‖term d (gen d i a c) z p n‖) := by
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
    (f:=fun n=>∑ k∈Finset.range ((p:CPoly).totalDegree+1),‖term d (gen d i a c) z (piece d k p) n‖)
  · intro n; rw [term_sum d (gen d i a c) z p n];apply norm_sum_le
  · apply summable_sum
    intro k hk;exact homogeneous_absolute d i ha hc hz k _ (homogeneousComponent_isHomogeneous _ _)

theorem exponential_exists (d : Dimension) (i : Fin 3) {a c : ℂ} (ha : ‖a‖≤1) (hc : ‖c‖≤1)
    {z : ℂ} (hz : 2*‖z‖<1) (p : Boundary d) : ∃ u,HasSum (term d (gen d i a c) z p) u :=
  (absolute d i ha hc hz p).of_norm

#print axioms iter_bound
#print axioms exponential_exists
end
end AdS4CFT3.BoostAnalytic
