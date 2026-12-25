import AdS4CFT3.HydroSpectralGlobalRNEuclideanPositive
import Mathlib.Algebra.Polynomial.Roots

/-!
# Distinct Euclidean filters separate every finite frequency probe

The positive Euclidean Cauchy vertices y/(y²+xᵢ²) are not an arbitrary
factorization: on any collection of distinct positive measuring
frequencies their linear span has exactly the expected dimension.
Clearing denominators on the physical half-line and evaluating the
resulting polynomial at the negative squared measuring frequencies
isolates each coefficient. This will distinguish a true continuum
spectrum from finite-pole fits in the measured Loewner matrix.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000
open Real Complex Set Filter MeasureTheory Polynomial
open scoped Topology BigOperators Polynomial
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def profile (x c : ι → ℝ) (ω : ℝ) := ∑i,c i*lorentzVertex (x i) ω

theorem profile_continuous {x : ι → ℝ} (xp : ∀i,0<x i) (c : ι → ℝ) : Continuous (profile x c) :=
  continuous_finsetSum _ (fun i _=>continuous_const.mul (vertex_continuous (xp i)))

def polePolynomial (x c : ι → ℝ) : ℝ[X] := by
  classical
  exact ∑i,Polynomial.C (c i)*∏j∈Finset.univ.erase i,(Polynomial.X+Polynomial.C ((x j)^2))

theorem polynomial_eval (x c : ι → ℝ) (t : ℝ) :
    (polePolynomial x c).eval t=∑i,c i*∏j∈Finset.univ.erase i,(t+(x j)^2) := by
  classical
  simp only [polePolynomial,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_prod,
    Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_X]

theorem clear_profile {x : ι → ℝ} (xp : ∀i,0<x i) (c : ι → ℝ) (ω : ℝ) :
    (∏j,(ω^2+(x j)^2))*profile x c ω=ω*(polePolynomial x c).eval (ω^2) := by
  classical
  unfold profile; rw [polynomial_eval,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  have D:ω^2+(x i)^2≠0 := (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (xp i))).ne'
  rw [←Finset.mul_prod_erase Finset.univ (fun j=>ω^2+(x j)^2) (Finset.mem_univ i)]
  unfold lorentzVertex; field_simp [D]

theorem pole_readout {x : ι → ℝ} (c : ι → ℝ) (i : ι) :
    (polePolynomial x c).eval (-(x i)^2)=c i*∏j∈Finset.univ.erase i,((x j)^2-(x i)^2) := by
  classical
  rw [polynomial_eval,Finset.sum_eq_single i]
  · congr 1; apply Finset.prod_congr rfl; intro j _; ring
  · intro j _ ji
    rw [show (∏k∈Finset.univ.erase j, (-(x i)^2+(x k)^2))=0 from
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ji.symm,Finset.mem_univ i⟩) (neg_add_cancel _),mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ i))

theorem profile_independent {x c : ι → ℝ} (xp : ∀i,0<x i) (inj : Function.Injective x)
    (h : ∀ω:ℝ, profile x c ω=0) : ∀i, c i=0 := by
  classical
  have P : polePolynomial x c=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.Ioi_infinite (0:ℝ)).mono
    intro t ht
    have e:=clear_profile xp c (Real.sqrt t)
    rw [h,mul_zero,Real.sq_sqrt ht.le] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (Real.sqrt_pos.mpr ht).ne'
  intro i
  have I:=pole_readout c i (x:=x)
  rw [P,Polynomial.eval_zero] at I
  have np : (∏j∈Finset.univ.erase i,((x j)^2-(x i)^2))≠0 := by
    apply Finset.prod_ne_zero_iff.mpr; intro j hj
    have n: j≠i := (Finset.mem_erase.mp hj).1
    intro z
    exact n (inj ((sq_eq_sq₀ (xp j).le (xp i).le).mp (sub_eq_zero.mp z)))
  exact (mul_eq_zero.mp I.symm).resolve_right np

/-- A nontrivial frequency filter is nonzero on a set of positive
Lebesgue measure, not only at some algebraically convenient frequency. -/
theorem profile_not_ae_zero {x c : ι → ℝ} (xp : ∀i,0<x i) (inj : Function.Injective x)
    (nz : ∃i,c i≠0) : ¬profile x c =ᵐ[volume] (0:ℝ→ℝ) := by
  intro E
  have e:profile x c=(0:ℝ→ℝ) := ((profile_continuous xp c).ae_eq_iff_eq (μ:=volume) continuous_const).mp E
  obtain ⟨i,ne⟩:=nz
  exact ne (profile_independent xp inj (fun ω=>congrFun e ω) i)

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
