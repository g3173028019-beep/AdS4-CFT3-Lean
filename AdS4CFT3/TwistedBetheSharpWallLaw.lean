import AdS4CFT3.TwistedBetheWallPolynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecificLimits.Basic
/-!
# Sharp fixed-rank wall order, with its normalized limit

Physical diagonal weights need not be identical or even on a common
ray. If each lies in the lower half-plane, all *reciprocals* lie in
the upper half-plane; the common-cofactor term cannot cancel. This
gives the exact pole order N-1 and a nonzero limit of the original
complex Jacobian after that normalization.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
open Matrix Finset Polynomial Filter Complex
open scoped Matrix Polynomial Topology

def reciprocalSum {N : ℕ} (d : Fin N→ℂ) : ℂ := ∑ i,(d i)⁻¹

theorem complementary_sum {N : ℕ} (d : Fin N→ℂ) (nz : ∀ i,d i≠0) :
    (∑ i, ∏ j ∈ univ.erase i,d j) = (∏ j,d j)*reciprocalSum d := by
  rw [reciprocalSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    ∏ j ∈ univ.erase i,d j = ((∏ j ∈ univ.erase i,d j)*d i)*(d i)⁻¹ := by
      rw [mul_assoc,mul_inv_cancel₀ (nz i),mul_one]
    _ = _ := by rw [Finset.prod_erase_mul _ _ (mem_univ i)]

theorem dissipative_nonzero {z : ℂ} (hz : z.im<0) : z≠0 := by
  rintro rfl
  simpa using hz

theorem reciprocal_im_pos {z : ℂ} (hz : z.im<0) : 0 < z⁻¹.im := by
  rw [Complex.inv_im]
  exact div_pos (neg_pos.mpr hz) (Complex.normSq_pos.mpr (dissipative_nonzero hz))

theorem reciprocal_half_plane {n : ℕ} (d : Fin (n+1)→ℂ) (h : ∀ j,(d j).im<0) :
    0 < (reciprocalSum d).im := by
  rw [reciprocalSum,Complex.im_sum]
  exact sum_pos (fun j _ => reciprocal_im_pos (h j)) univ_nonempty

theorem complementary_nonzero {n : ℕ} (d : Fin (n+1)→ℂ) (h : ∀ j,(d j).im<0) :
    (∑ i, ∏ j ∈ univ.erase i,d j)≠0 := by
  have nz := fun i => dissipative_nonzero (h i)
  rw [complementary_sum d nz]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => nz i) ?_
  intro z
  have p := reciprocal_half_plane d h
  simp [z] at p

theorem sharp_wall_order {n : ℕ} {k : ℝ} (hk : k≠0)
    (g : Fin (n+1) → Fin (n+1) → ℂ) (Y : ∀ i j,i≠j → 0 < -(g i j).im)
    (d : Fin (n+1)→ℂ) (hd : ∀ j,(d j).im<0) :
    let T := wallTransfer (jMatrix (k:ℂ) (removeSelf g))
    let P := polePolynomial T d
    P.natDegree=n ∧ P.leadingCoeff=(∏ j,d j)*reciprocalSum d*principalCap T 0 ∧
      P.leadingCoeff≠0 := by
  dsimp only
  obtain ⟨upper,cap,coef⟩ := physical_wall_coefficients hk g Y d
  have nz := mul_ne_zero (complementary_nonzero d hd) cap
  have e := natDegree_eq_of_le_of_coeff_ne_zero upper (coef ▸ nz)
  rw [Polynomial.leadingCoeff,e,coef]
  exact ⟨rfl,by rw [complementary_sum d fun i => dissipative_nonzero (hd i)],nz⟩

/-- Reciprocal coordinates make the fixed-rank limit regular at the
wall. This algebraic identity also applies to complex scaling rays. -/
theorem reciprocal_chart (P : ℂ[X]) {t : ℂ} (ht : t≠0) :
    P.eval t/t^P.natDegree = P.reverse.eval t⁻¹ := by
  letI : Invertible t := invertibleOfNonzero ht
  apply (div_eq_iff (pow_ne_zero _ ht)).mpr
  simpa [invOf_eq_inv] using (Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) t P).symm

theorem polynomial_wall_limit (P : ℂ[X]) :
    Tendsto (fun t : ℝ => P.eval (t:ℂ)/(t:ℂ)^P.natDegree) atTop (𝓝 P.leadingCoeff) := by
  have invLim : Tendsto (fun t : ℝ => (t:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have main := P.reverse.continuous.continuousAt.tendsto.comp invLim
  have norm : P.reverse.eval 0=P.leadingCoeff := by rw [←coeff_zero_eq_eval_zero, coeff_zero_reverse]
  rw [←norm]
  apply main.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (reciprocal_chart P (by exact_mod_cast ht.ne')).symm

/-- The original Jacobian, not a model determinant. The limit takes t
to infinity at fixed rank and fixed *off-diagonal* interactions. -/
theorem physical_wall_limit {n : ℕ} {k : ℝ} (hk : k≠0)
    (g : Fin (n+1) → Fin (n+1) → ℂ) (Y : ∀ i j,i≠j → 0 < -(g i j).im)
    (d : Fin (n+1)→ℂ) (hd : ∀ j,(d j).im<0) :
    let J := jMatrix (k:ℂ) (removeSelf g)
    let T := wallTransfer J
    Tendsto (fun t : ℝ =>
      (jMatrix (k:ℂ) (withSelf (removeSelf g) ((t:ℂ) • d))).det / (t:ℂ)^n)
      atTop (𝓝 (J.det*((∏ j,d j)*reciprocalSum d*principalCap T 0))) := by
  let J := jMatrix (k:ℂ) (removeSelf g)
  let T := wallTransfer J
  let P := polePolynomial T d
  obtain ⟨deg,lead,_⟩ := sharp_wall_order hk g Y d hd
  have L := polynomial_wall_limit P
  change P.natDegree=n at deg
  change P.leadingCoeff=_ at lead
  rw [deg,lead] at L
  dsimp only
  apply (L.const_mul J.det).congr
  intro t
  rw [exact_wall_path hk g Y d (t:ℂ),mul_div_assoc]

#print axioms sharp_wall_order
#print axioms physical_wall_limit
end AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
