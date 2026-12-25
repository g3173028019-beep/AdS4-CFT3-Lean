import Mathlib.Algebra.QuadraticDiscriminant
import AdS4CFT3.DiskQESAngularNorm
import AdS4CFT3.DiskQESAngularProjection

/-!
# Sharp QES ring response, susceptibility and the Fisher-type evaluation bound

The quadratic comparison is proved *before* taking either endpoint
limit. An anchored finite-energy competitor cannot lower the free
shape score below the Green response. Its regulated energy approaches
that bound even though the response is only piecewise differentiable
at the ring. The angular π comes from the actual geometric Hessian.
The physical generalized-entropy change is this shape term times
4G/L²; independent matter entropy and metric backreaction are separate.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

theorem finite_comparison {n s a b : ℝ} (hn : 1<n) {η g : ℝ→ℝ} (H : Continuous η) (V : Continuous g)
    (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt η (g t) t)
    (I : IntervalIntegrable (modeNormDensity n η g) volume 0 1)
    (a0 : 0<a) (lo : a<s) (hi : s<b) (b1 : b<1) (k : ℝ) :
    0≤(∫t in a..b,modeNormDensity n η g t)-2*k*paired n s η g a b+k^2*cutoffEnergy n s a b := by
  obtain ⟨K,E⟩:=actual_green_norm (n:=n) a0 lo hi b1
  have J:=(cutoff_pair_data n hn H V D a0 lo hi b1).1
  have Ia : a∈uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact ⟨a0.le,(lo.trans (hi.trans b1)).le⟩
  have Ib : b∈uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact ⟨(a0.trans (lo.trans hi)).le,b1.le⟩
  have IT:=I.mono_set (uIcc_subset_uIcc Ia Ib)
  let f:=fun x=>modeNormDensity n η g x-2*k*pairDensity n s η g x+k^2*physicalG n s x
  have Z (x:ℝ) (h:x∈Icc a b) : 0≤f x := by
    have hx : x∈Ioo (0:ℝ) 1 := ⟨a0.trans_le h.1,h.2.trans_lt b1⟩
    have pw : 0<p x := div_pos (gap hx.1.le hx.2) (sq_pos_of_pos hx.1)
    have ww : 0<w x := one_div_pos.mpr (mul_pos (sq_pos_of_pos hx.1) (gap hx.1.le hx.2))
    have S:=add_nonneg (mul_nonneg pw.le (sq_nonneg (g x-k*deriv (green n s) x)))
      (mul_nonneg (mul_nonneg (sq_nonneg n) ww.le) (sq_nonneg (η x-k*green n s x)))
    unfold f physicalG pairDensity modeNormDensity; linarith only [S]
  have P:=intervalIntegral.integral_nonneg (μ:=volume) (lo.trans hi).le Z
  unfold f at P; rw [intervalIntegral.integral_add (IT.sub (J.const_mul _)) (K.const_mul _),
    intervalIntegral.integral_sub IT (J.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,E] at P
  exact P

theorem all_cutoff_comparison {n s : ℝ} (hn : 1<n) (hs : s∈Ioo (0:ℝ) 1) {η g : ℝ→ℝ} (H : Continuous η)
    (V : Continuous g) (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt η (g t) t) (anchor : η 0=0)
    (I : IntervalIntegrable (modeNormDensity n η g) volume 0 1) (k : ℝ) :
    0≤modeNorm n η g+2*k*η s-k^2*green n s s := by
  have J:=((limit_interval_energy I).sub ((weak_ring hn hs H V D anchor).const_mul (2*k))).add ((ring_energy hn hs).const_mul (k^2))
  have P : 0≤(∫t in (0:ℝ)..1,modeNormDensity n η g t)-2*k*(-η s)+k^2*(-green n s s) := by
    apply ge_of_tendsto J
    filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hs.1) (Ioo_mem_nhdsLT hs.2)] with x h
    exact finite_comparison hn H V D I h.1.1 h.1.2 h.2.1 h.2.2 k
  unfold modeNorm; linarith only [P]

theorem sharp_trace_inequality {n s : ℝ} (hn : 1<n) (hs : s∈Ioo (0:ℝ) 1) {η g : ℝ→ℝ} (H : Continuous η)
    (V : Continuous g) (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt η (g t) t) (anchor : η 0=0)
    (I : IntervalIntegrable (modeNormDensity n η g) volume 0 1) :
    (η s)^2≤(-green n s s)*modeNorm n η g := by
  have T (k:ℝ) : 0≤ -green n s s*(k*k)+2*η s*k+modeNorm n η g := by
    linarith only [all_cutoff_comparison hn hs H V D anchor I k]
  have A:=discrim_le_zero T; unfold discrim at A; nlinarith only [A]

def ringScore (n s j : ℝ) (η g : ℝ→ℝ) := π*(modeNorm n η g/2+j*η s)
def normalizedBest (n s j : ℝ) := π*j^2*green n s s/2
def physicalBest (n s j L G : ℝ) := 4*G/L^2*normalizedBest n s j

theorem ring_score_lower {n s : ℝ} (hn : 1<n) (hs : s∈Ioo (0:ℝ) 1) {η g : ℝ→ℝ} (H : Continuous η)
    (V : Continuous g) (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt η (g t) t) (anchor : η 0=0)
    (I : IntervalIntegrable (modeNormDensity n η g) volume 0 1) (j : ℝ) : normalizedBest n s j≤ringScore n s j η g := by
  have T:=all_cutoff_comparison hn hs H V D anchor I j
  unfold normalizedBest ringScore; nlinarith only [mul_nonneg pi_pos.le T]

theorem response_attains {n s : ℝ} (hn : 1<n) (hs : s∈Ioo (0:ℝ) 1) (j : ℝ) :
    Tendsto (fun z:ℝ×ℝ=>π*(j^2*cutoffEnergy n s z.1 z.2/2+j*(j*green n s s)))
      ((𝓝[>] 0) ×ˢ (𝓝[<] 1)) (𝓝 (normalizedBest n s j)) := by
  have T:=((((ring_energy hn hs).const_mul (j^2)).div_const 2).add_const (j*(j*green n s s))).const_mul π
  convert T using 1; unfold normalizedBest; ring

theorem quadrupole_physical (L G j : ℝ) : physicalBest 2 (1/2) j L G= -2*π*G*j^2/(27*L^2) := by
  unfold physicalBest normalizedBest; rw [measured_half_depth]; ring

#print axioms sharp_trace_inequality
#print axioms response_attains
#print axioms quadrupole_physical
end AdS4CFT3.DiskQES.Angular
