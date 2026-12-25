import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-! # Round S³ one-loop products: integer and half-integer modes
Input: the localized vector and R=1/2 chiral fluctuation multiplicities.
Output: the exact root and weight dependent factors, with a real cutoff on
the modes. No supercharge, gauge fixing or completeness of the mode list is inferred.
-/
noncomputable section
namespace AdS4CFT3.OneLoop
open Filter
open scoped Topology
def intMode (u : ℝ) (j : ℕ) : ℝ := 1+u^2/((j:ℝ)+1)^2
def halfMode (u : ℝ) (j : ℕ) : ℝ := 1+u^2/((j:ℝ)+1/2)^2
def intProd (u : ℝ) (N : ℕ) : ℝ := ∏ j ∈ Finset.range N,intMode u j
def halfProd (u : ℝ) (N : ℕ) : ℝ := ∏ j ∈ Finset.range N,halfMode u j
/-- Finite Jafferis conjugate-chiral mode product at Δ=1/2 normalized by
the product at u=0; multiplicity n for the n-th shell is built in. -/
def relativeChiral (u : ℝ) (N : ℕ) : ℝ :=
  ∏ j ∈ Finset.range N,(halfMode u (j+1)/halfMode u j)^(j+1)
theorem halfMode_pos (u : ℝ) (j : ℕ) : 0<halfMode u j := by unfold halfMode;positivity
theorem intMode_pos (u : ℝ) (j : ℕ) : 0 < intMode u j := by unfold intMode;positivity
theorem intProd_pos (u : ℝ) (N : ℕ) : 0 < intProd u N :=
  Finset.prod_pos fun j _ => intMode_pos u j
theorem halfProd_pos (u : ℝ) (N : ℕ) : 0<halfProd u N :=
  Finset.prod_pos fun j _ => halfMode_pos u j

theorem vector_product (u : ℝ) :
    Tendsto (fun N : ℕ => Real.pi*u*intProd u N) atTop (𝓝 (Real.sinh (Real.pi*u))) := by
  have h := (Complex.continuous_im.tendsto _).comp
    (Complex.tendsto_euler_sin_prod ((u:ℂ)*Complex.I))
  have hfactor (j : ℕ) :
      1-((u:ℂ)*Complex.I)^2/((j:ℂ)+1)^2 = (intMode u j:ℂ) := by
    simp [intMode,mul_pow,Complex.I_sq,neg_div]
  have hf (N : ℕ) :
      (∏ j ∈ Finset.range N,(1-((u:ℂ)*Complex.I)^2/((j:ℂ)+1)^2)) = (intProd u N:ℂ) := by
    simp only [hfactor,intProd,Complex.ofReal_prod]
  have harg : (Real.pi:ℂ)*((u:ℂ)*Complex.I) = ((Real.pi*u:ℝ):ℂ)*Complex.I := by push_cast;ring
  rw [harg,Complex.sin_mul_I,←Complex.ofReal_sinh] at h
  change Tendsto (fun n : ℕ => _) _ _ at h
  simpa only [Function.comp_apply,hf,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,zero_add,add_zero,mul_one,Complex.mul_re,sub_zero] using h

private theorem intProd_limit {u : ℝ} (hu : u≠0) :
    Tendsto (intProd u) atTop (𝓝 (Real.sinh (Real.pi*u)/(Real.pi*u))) := by
  have h := (vector_product u).div_const (Real.pi*u)
  simpa [mul_comm (Real.pi*u),mul_div_cancel_right₀ _ (mul_ne_zero Real.pi_ne_zero hu)] using h

theorem split_integer_modes (u : ℝ) (N : ℕ) :
    intProd (2*u) (2*N) = intProd u N*halfProd u N := by
  induction N with
  | zero => simp [intProd,halfProd]
  | succ N ih =>
    have h0 : intMode (2*u) (2*N)=halfMode u N := by
      unfold intMode halfMode;push_cast
      rw [show 2*(N:ℝ)+1=2*((N:ℝ)+1/2) by ring]
      field_simp <;> ring
    have h1 : intMode (2*u) (2*N+1)=intMode u N := by
      unfold intMode;push_cast
      rw [show 2*(N:ℝ)+1+1=2*((N:ℝ)+1) by ring]
      field_simp <;> ring
    unfold intProd halfProd at *
    rw [Nat.mul_succ,show 2*N+2=2*N+1+1 by omega,Finset.prod_range_succ,
      Finset.prod_range_succ,Finset.prod_range_succ,Finset.prod_range_succ,ih,h0,h1]
    ring

theorem halfProd_limit (u : ℝ) : Tendsto (halfProd u) atTop (𝓝 (Real.cosh (Real.pi*u))) := by
  rcases eq_or_ne u 0 with rfl|hn
  · rw [show halfProd 0=(fun _:ℕ => 1) by funext N;simp [halfProd,halfMode]]
    simpa using (tendsto_const_nhds : Tendsto (fun _:ℕ => (1:ℝ)) atTop (𝓝 1))
  have hp : Real.pi*u≠0 := mul_ne_zero Real.pi_ne_zero hn
  have h2 : 2*u≠0 := mul_ne_zero (by norm_num) hn
  have hv : Real.sinh (Real.pi*u)≠0 := Real.sinh_ne_zero.mpr hp
  have hL := ((intProd_limit h2).comp (tendsto_id.const_mul_atTop' (by norm_num : 0<(2:ℕ)))).div
    (intProd_limit hn) (div_ne_zero hv hp)
  have hnorm : Real.sinh (Real.pi*(2*u))/(Real.pi*(2*u))/(Real.sinh (Real.pi*u)/(Real.pi*u)) =
      Real.cosh (Real.pi*u) := by
    rw [show Real.pi*(2*u) = 2*(Real.pi*u) by ring,Real.sinh_two_mul];field_simp
  rw [hnorm] at hL
  apply hL.congr;intro N
  change intProd (2*u) (2*N)/intProd u N=halfProd u N
  rw [split_integer_modes]
  field_simp [(intProd_pos u N).ne']

theorem relative_telescopes (u : ℝ) (N : ℕ) :
    relativeChiral u N = (halfMode u N)^N/halfProd u N := by
  induction N with
  | zero => simp [relativeChiral,halfProd]
  | succ N ih =>
    unfold relativeChiral halfProd at *
    rw [Finset.prod_range_succ,Finset.prod_range_succ,ih]
    have h0 := (halfMode_pos u N).ne'
    have h1 := (halfProd_pos u N).ne'
    unfold halfProd at h1
    rw [div_pow,pow_succ (halfMode u N)]
    field_simp

theorem edge_limit (u : ℝ) : Tendsto (fun N : ℕ => (halfMode u N)^N) atTop (𝓝 1) := by
  have hi : Tendsto (fun N : ℕ => ((N:ℝ)+1/2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hm : Tendsto (fun N : ℕ => (N:ℝ)*(u^2/((N:ℝ)+1/2)^2)) atTop (𝓝 0) := by
    have h := (hi.const_mul (u^2)).sub ((hi.pow 2).const_mul (u^2/2))
    norm_num at h
    apply h.congr;intro N
    have hp : (N:ℝ)+1/2 ≠ 0 := by positivity
    field_simp;ring
  simpa [halfMode] using Real.tendsto_one_add_pow_exp_of_tendsto hm
theorem relative_chiral_limit (u : ℝ) :
    Tendsto (relativeChiral u) atTop (𝓝 ((Real.cosh (Real.pi*u))⁻¹)) := by
  simp_rw [funext (relative_telescopes u)]
  have h := (edge_limit u).div (halfProd_limit u) (Real.cosh_pos _).ne'
  change Tendsto (fun N : ℕ => (halfMode u N)^N/halfProd u N) atTop (𝓝 (1/Real.cosh (Real.pi*u))) at h
  simpa only [one_div] using h
#print axioms relative_chiral_limit
end AdS4CFT3.OneLoop
