import AdS4CFT3.D4FluxLensDoubletNorm
import Mathlib.MeasureTheory.Integral.Pi

/-! # Angular Hilbert metric of a finite set of protected KK particles

Each point carries its own quantized magnetic momentum. The round
lens probability is used in every factor. Integrating the genuine
position-space wavefunctions proves the color-ordered Gram law,
orthogonality whenever even one signed magnetic momentum differs,
and the exact Hermitian form for arbitrary entangled amplitudes.
Weyl-symmetric coefficients may be substituted directly; the
formula integrates ordered positions, i.e. the probability
pushforward convention for indistinguishable points. -/
noncomputable section
namespace AdS4CFT3.D4FluxMultiKKMetric
open MeasureTheory Gravity
open scoped ComplexConjugate
open D4FluxExtremalKKDoublet (Mode level wave)
open D4FluxLensDoubletNorm (size gram charge_orthogonal single_formula allowed)
open HarmonicNorm (Row mon overlap mixedMon mixedMon_measurable lensProbability)
abbrev Choices {n:ℕ} (k:ℕ) (m:Fin n→ℤ):=(i:Fin n)→Mode k (m i)
def volume (k n:ℕ):Measure (Fin n→Lens k):=Measure.pi (fun _=>lensProbability k)
def product {n:ℕ} (k:ℕ) [NeZero k] (m:Fin n→ℤ) (u:Choices k m) (x:Fin n→Lens k):ℂ:=∏i,wave k (m i) (u i) (x i)
def square {n:ℕ} (k:ℕ) (m:Fin n→ℤ) (u:Choices k m):ℂ:=∏i,(size (level k (m i)) (u i):ℂ)
theorem mon_bound (a:Row) (s:SevenSphere):‖mon a s.val‖≤1 := by
  unfold mon;rw [norm_prod]
  apply Finset.prod_le_one₀ (fun _ _=>norm_nonneg _)
  intro i _;rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) ((PiLp.norm_apply_le s.val i).trans (mem_sphere_zero_iff_norm.mp s.property).le)
theorem bound (k:ℕ) [NeZero k] (m:ℤ) (u:Mode k m) (x:Lens k):‖wave k m u x‖≤1 := by
  rw [single_formula];induction x using Quotient.inductionOn with | _ s=>
    rw [HarmonicNorm.mixedMon_mk,overlap,norm_mul,Complex.norm_conj]
    exact mul_le_one₀ (mon_bound _ _) (norm_nonneg _) (mon_bound _ _)
theorem measurable_wave (k:ℕ) [NeZero k] (m:ℤ) (u:Mode k m):Measurable (wave k m u) := by
  rw [single_formula];exact mixedMon_measurable _ _ _
theorem leaf_integrable (k:ℕ) [NeZero k] (m l:ℤ) (u:Mode k m) (v:Mode k l):
    Integrable (fun x=>wave k m u x*conj (wave k l v x)) (lensProbability k) := by
  apply (integrable_const (1:ℝ)).mono'
  · exact ((measurable_wave _ _ _).mul (Complex.continuous_conj.measurable.comp (measurable_wave _ _ _))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun x=>by rw [norm_mul,Complex.norm_conj];exact mul_le_one₀ (bound _ _ _ _) (norm_nonneg _) (bound _ _ _ _))
theorem separated {n:ℕ} (k:ℕ) [NeZero k] (m l:Fin n→ℤ) (u:Choices k m) (v:Choices k l) (x:Fin n→Lens k):
    product k m u x*conj (product k l v x)=∏i,wave k (m i) (u i) (x i)*conj (wave k (l i) (v i) (x i)) := by
  simp only [product,map_prod,Finset.prod_mul_distrib]
theorem integrated {n:ℕ} (k:ℕ) [NeZero k] (m l:Fin n→ℤ) (u:Choices k m) (v:Choices k l):
    (∫x,product k m u x*conj (product k l v x) ∂volume k n)=
      ∏i,∫y,wave k (m i) (u i) y*conj (wave k (l i) (v i) y) ∂lensProbability k := by
  simp only [separated,volume]
  exact integral_fin_nat_prod_eq_prod (E:=fun _:Fin n=>Lens k) (μ:=fun _:Fin n=>lensProbability k)
    (fun i y=>wave k (m i) (u i) y*conj (wave k (l i) (v i) y))
theorem normal {n:ℕ} (k:ℕ) [NeZero k] (m:Fin n→ℤ) (u v:Choices k m):
    (∫x,product k m u x*conj (product k m v x) ∂volume k n)=if u=v then square k m u else 0 := by
  rw [integrated];simp_rw [gram]
  by_cases h:u=v
  · subst v;simp [square]
  · rw [if_neg h];obtain ⟨i,e⟩:=Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg e)
theorem different {n:ℕ} (k:ℕ) [NeZero k] {m l:Fin n→ℤ} (h:m≠l) (u:Choices k m) (v:Choices k l):
    (∫x,product k m u x*conj (product k l v x) ∂volume k n)=0 := by
  rw [integrated];obtain ⟨i,e⟩:=Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (charge_orthogonal k e (u i) (v i))
theorem pair_integrable {n:ℕ} (k:ℕ) [NeZero k] (m l:Fin n→ℤ) (u:Choices k m) (v:Choices k l):
    Integrable (fun x=>product k m u x*conj (product k l v x)) (volume k n) := by
  simp only [separated,volume]
  exact Integrable.fin_nat_prod (E:=fun _:Fin n=>Lens k) (μ:=fun _:Fin n=>lensProbability k)
    (f:=fun i y=>wave k (m i) (u i) y*conj (wave k (l i) (v i) y)) (fun i=>leaf_integrable k (m i) (l i) (u i) (v i))
def packet {n:ℕ} (k:ℕ) [NeZero k] (m:Fin n→ℤ) (c:Choices k m→ℂ) (x:Fin n→Lens k):ℂ:=∑u,c u*product k m u x
theorem distribute {n:ℕ} (k:ℕ) [NeZero k] (m:Fin n→ℤ) (c d:Choices k m→ℂ) (x:Fin n→Lens k):
    packet k m c x*conj (packet k m d x)=∑u,∑v,(c u*conj (d v))*(product k m u x*conj (product k m v x)) := by
  simp only [packet,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro u _;apply Finset.sum_congr rfl;intro v _;ring
theorem metric {n:ℕ} (k:ℕ) [NeZero k] (m:Fin n→ℤ) (c d:Choices k m→ℂ):
    (∫x,packet k m c x*conj (packet k m d x) ∂volume k n)=∑u,(c u*conj (d u))*square k m u := by
  classical
  let P (u v:Choices k m) (x:Fin n→Lens k):=(c u*conj (d v))*(product k m u x*conj (product k m v x))
  have I (u v):Integrable (P u v) (volume k n):=(pair_integrable k m m u v).const_mul _
  simp_rw [distribute]
  change (∫x,∑u,∑v,P u v x ∂volume k n)=_
  rw [integral_finsetSum _ (fun u _=>integrable_finsetSum _ (fun v _=>I u v))]
  apply Finset.sum_congr rfl;intro u _
  rw [integral_finsetSum _ (fun v _=>I u v)]
  simp only [P,integral_const_mul,normal,mul_ite,mul_zero]
  simp
end AdS4CFT3.D4FluxMultiKKMetric
#print axioms AdS4CFT3.D4FluxMultiKKMetric.metric
