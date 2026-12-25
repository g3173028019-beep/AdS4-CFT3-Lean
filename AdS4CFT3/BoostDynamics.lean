import AdS4CFT3.BoostGroup
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Strong continuity and the actual dense infinitesimal boost domain
The global unitaries are C₀, and the norm derivative of their orbit is
precisely the unbounded PBW differential operator on each polynomial. -/
namespace AdS4CFT3.BoostDynamics
open HilbertPackets BoostAnalytic BoostUnitary BoostGroup Filter Set
open scoped Topology BigOperators
noncomputable section

local instance realH (d : Dimension) : NormedSpace ℝ (H d) := NormedSpace.restrictScalars ℝ ℂ (H d)

theorem near_small : ∀ᶠ t:ℝ in 𝓝 0,small t := by
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0<(1/4:ℝ) by norm_num)] with t ht
  have hx : |t|<1/4 := by simpa [Metric.mem_ball,Real.dist_eq] using ht
  unfold small;linarith

theorem dominated (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1)
    (c : ℕ→ℂ) (hc : ∀ n,‖c n‖≤1) (p : Boundary d) :
    Tendsto (fun t:ℝ=>∑' n,c n • v d i a t p n) (𝓝 0) (𝓝 (∑' n,c n • v d i a 0 p n)) := by
  apply tendsto_tsum_of_dominated_convergence (bound:=fun n=>‖v d i a (1/4) p n‖)
  · exact abs_v d i ha (by norm_num [small]) p
  · intro n
    let w : H d := ↑((T d i a^n) p)
    have h : Continuous (fun t:ℝ=>c n • v d i a t p n) := by
      change Continuous (fun t:ℝ=>c n • ((((t:ℂ)^n)/n.factorial) • w))
      have hf : Continuous (fun t:ℝ=>(t:ℂ)^n/(n.factorial:ℂ)) := (Complex.continuous_ofReal.pow n).div_const _
      have hw : Continuous (fun _:ℝ=>w) := continuous_const
      exact (hf.smul hw).const_smul (c n)
    exact h.continuousAt.tendsto
  · filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0<(1/4:ℝ) by norm_num)] with t ht
    have hx : |t|≤1/4 := le_of_lt (by simpa [Metric.mem_ball,Real.dist_eq] using ht)
    intro n
    rw [norm_smul]
    calc
      _ ≤ ‖v d i a t p n‖ := by simpa using mul_le_mul_of_nonneg_right (hc n) (norm_nonneg (v d i a t p n))
      _ ≤ ‖v d i a (1/4) p n‖ := by
        simp only [v,term_norm,Complex.norm_real,Real.norm_eq_abs]
        rw [abs_of_nonneg (by norm_num : 0≤(1/4:ℝ))]
        gcongr

theorem core_limit (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) (p : Boundary d) :
    Tendsto (fun t:ℝ=>boost d i ha t (↑p:H d)) (𝓝 0) (𝓝 (↑p:H d)) := by
  have h := dominated d i ha (fun _=>1) (by simp) p
  simp only [one_smul] at h
  change Tendsto (fun t=>E d i a t p) _ (𝓝 (E d i a 0 p)) at h
  rw [E_zero] at h;apply h.congr'
  filter_upwards [near_small] with t ht
  exact (boost_core d i ha ht p).symm

theorem limit (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) (x : H d) :
    Tendsto (fun t:ℝ=>boost d i ha t x) (𝓝 0) (𝓝 x) := by
  rw [Metric.tendsto_nhds];intro ε hε
  obtain ⟨p,hp⟩ := Metric.denseRange_iff.mp (UniformSpace.Completion.denseRange_coe (α:=Boundary d)) x (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (core_limit d i ha p) (ε/3) (by positivity)] with t ht
  let U := boost d i ha t
  change dist (U x) x<ε
  have h1 := dist_triangle (U x) (U (↑p:H d)) x
  have h2 := dist_triangle (U (↑p:H d)) (↑p:H d) x
  rw [U.isometry.dist_eq] at h1
  rw [dist_comm (↑p:H d) x] at h2
  change dist (U (↑p:H d)) (↑p:H d)<ε/3 at ht;linarith

/-- Strong continuity at all finite rapidities for arbitrary completed states. -/
theorem strong (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) (x : H d) :
    Continuous (fun t:ℝ=>boost d i ha t x) := by
  apply continuous_iff_continuousAt.mpr;intro t
  have hv : Tendsto (fun s:ℝ=>s-t) (𝓝 t) (𝓝 0) := by simpa only [id_eq,sub_self] using (tendsto_id (x:=𝓝 t)).sub_const t
  have h := (limit d i ha (boost d i ha t x)).comp hv
  apply h.congr;intro s;change boost d i ha (s-t) (boost d i ha t x)=boost d i ha s x
  change (boost d i ha (s-t)*boost d i ha t) x=boost d i ha s x
  rw [←boost_add,sub_add_cancel]

def weight (n : ℕ) : ℂ := ((n:ℂ)+1)⁻¹
theorem weight_le (n : ℕ) : ‖weight n‖≤1 := by
  rw [weight,norm_inv,show (n:ℂ)+1=((n:ℝ)+1:ℝ) by push_cast;rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by have := Nat.cast_nonneg (α:=ℝ) n;linarith)

def Q (d : Dimension) (i : Fin 3) (a : ℂ) (t : ℝ) (p : Boundary d) : H d :=
  ∑' n,weight n • v d i a t (T d i a p) n

theorem Q_zero (d : Dimension) (i : Fin 3) (a : ℂ) (p : Boundary d) : Q d i a 0 p=(↑(T d i a p):H d) := by
  unfold Q;rw [tsum_eq_single 0]
  · simp [weight,v,term]
  · intro n hn;simp [v,term,zero_pow hn]

theorem v_succ (d : Dimension) (i : Fin 3) (a : ℂ) (t : ℝ) (p : Boundary d) (n : ℕ) :
    v d i a t p (n+1)=(t:ℂ) • (weight n • v d i a t (T d i a p) n) := by
  simp only [v,term,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,weight,smul_smul,pow_succ,mul_apply_eq_comp]
  congr 1;rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev];ring

theorem Q_identity (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) {t : ℝ} (ht : small t) (p : Boundary d) :
    E d i a t p=(↑p:H d)+(t:ℂ) • Q d i a t p := by
  unfold E Q;rw [(abs_v d i ha ht p).of_norm.tsum_eq_zero_add]
  simp only [v_succ]
  rw [tsum_const_smul'']
  congr 1;simp [v,term]

/-- Norm derivative of the *global* subgroup, not just a formally
postulated unbounded generator or a termwise derivative of a divergent series. -/
theorem generator (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) (p : Boundary d) :
    HasDerivAt (fun t:ℝ=>boost d i ha t (↑p:H d)) (↑(T d i a p):H d) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h : Tendsto (fun t:ℝ=>Q d i a t p) (𝓝 0) (𝓝 (↑(T d i a p):H d)) := by
    rw [←Q_zero d i a p];exact dominated d i ha weight weight_le (T d i a p)
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,near_small.filter_mono nhdsWithin_le_nhds] with t hne ht
  have htne : t≠0 := hne
  rw [slope_def_module,sub_zero,boost_zero,boost_core d i ha ht,Q_identity d i ha ht]
  change Q d i a t p=t⁻¹ • (((↑p:H d)+(t:ℂ) • Q d i a t p)-(↑p:H d))
  rw [add_sub_cancel_left]
  change Q d i a t p=(↑(t⁻¹):ℂ) • ((t:ℂ) • Q d i a t p)
  rw [smul_smul,Complex.ofReal_inv,inv_mul_cancel₀ (by exact_mod_cast htne),one_smul]

#print axioms strong
#print axioms generator
end
end AdS4CFT3.BoostDynamics
