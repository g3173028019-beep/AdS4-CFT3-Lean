import AdS4CFT3.SphericalHarmonics
import AdS4CFT3.AngularCasimir
import AdS4CFT3.PolynomialChain
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases

/-!
# Physical Cartesian solid harmonics in three dimensions
The earlier signed weight harmonics in u,v,w are now embedded into the
complex-valued polynomial functions on actual Cartesian coordinates by
u=x+iy, v=x−iy, w=z. The inverse substitution and Laplacian intertwining
are proved, rather than interpreting formal weight symbols as physical
angles by assumption.
-/
namespace AdS4CFT3.CartesianHarmonics
open MvPolynomial
noncomputable section

abbrev CPoly := MvPolynomial (Fin 3) ℂ

def complexify (p : SphericalHarmonics.P) : CPoly :=
  MvPolynomial.map (algebraMap ℝ ℂ) p

def forwardVar (j : Fin 3) : CPoly :=
  ![X 0+C Complex.I*X 1, X 0-C Complex.I*X 1, X 2] j

def backwardVar (j : Fin 3) : CPoly :=
  ![C (1/2:ℂ)*(X 0+X 1), C (-Complex.I/2)*(X 0-X 1), X 2] j

def forward : CPoly →ₐ[ℂ] CPoly := aeval forwardVar
def backward : CPoly →ₐ[ℂ] CPoly := aeval backwardVar

theorem backward_forward_var (j : Fin 3) : backward (forwardVar j) = X j := by
  have hhalf : (2:CPoly)*C (1/2:ℂ) = 1 := by
    rw [← show C (2:ℂ) = (2:CPoly) from map_ofNat _ _, ← map_mul]
    norm_num
  have hI : C (Complex.I : ℂ)*C (-Complex.I/2:ℂ) = (C (1/2:ℂ):CPoly) := by
    rw [← map_mul]
    congr 1
    rw [← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg]
  rw [one_div] at hhalf hI
  fin_cases j
  · simp [forwardVar,backwardVar,backward,map_mul]
    rw [← mul_assoc,hI]
    linear_combination X 0 * hhalf
  · simp [forwardVar,backwardVar,backward,map_mul]
    rw [← mul_assoc,hI]
    linear_combination X 1 * hhalf
  · simp [forwardVar,backwardVar,backward]

theorem backward_forward (p : CPoly) : backward (forward p) = p := by
  have h : backward.comp forward = AlgHom.id ℂ CPoly := by
    apply MvPolynomial.algHom_ext
    intro j
    change backward (forward (X j)) = X j
    rw [forward, aeval_X, backward_forward_var]
  exact congrArg (fun f : CPoly →ₐ[ℂ] CPoly => f p) h

theorem forward_injective : Function.Injective forward := by
  intro p q h
  rw [← backward_forward p, ← backward_forward q,h]

theorem complexify_injective : Function.Injective complexify := by
  exact MvPolynomial.map_injective (algebraMap ℝ ℂ) (by exact Complex.ofReal_injective)

def uvLap (p : CPoly) : CPoly :=
  4 • pderiv 0 (pderiv 1 p) + pderiv 2 (pderiv 2 p)

theorem complexify_lap (p : SphericalHarmonics.P) :
    uvLap (complexify p) = complexify (SphericalHarmonics.laplace p) := by
  unfold complexify uvLap SphericalHarmonics.laplace
  simp [pderiv_map, map_add, map_nsmul]

theorem homogeneous_complex (m : ℤ) (l : ℕ) (hm : m.natAbs ≤ l) :
    (complexify (SphericalHarmonics.signedHarmonic m l)).IsHomogeneous l := by
  apply IsHomogeneous.map
  intro n hn
  change (Finsupp.weight (fun _ : Fin 3 => (1:ℕ))) n = l
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum, Fin.sum_univ_three]
  exact (SphericalHarmonics.signed_harmonic_weight m l hm n hn).1

theorem forward_homogeneous {p : CPoly} {l : ℕ} (hp : p.IsHomogeneous l) :
    (forward p).IsHomogeneous l := by
  have hv (j : Fin 3) : (forwardVar j).IsHomogeneous 1 := by
    fin_cases j
    · exact (isHomogeneous_X ℂ 0).add ((isHomogeneous_X ℂ 1).C_mul _)
    · exact (isHomogeneous_X ℂ 0).sub ((isHomogeneous_X ℂ 1).C_mul _)
    · exact isHomogeneous_X ℂ 2
  simpa [forward] using hp.aeval forwardVar hv


theorem forward_dx (p : CPoly) :
    pderiv 0 (forward p) = forward (pderiv 0 p + pderiv 1 p) := by
  rw [forward, ABJM.pderiv_aeval_rule, Fin.sum_univ_three]
  simp [forwardVar,forward,pderiv_X,Pi.single_apply]

theorem forward_dy (p : CPoly) :
    pderiv 1 (forward p) = C Complex.I * forward (pderiv 0 p - pderiv 1 p) := by
  rw [forward, ABJM.pderiv_aeval_rule, Fin.sum_univ_three]
  simp [forwardVar,forward,pderiv_X,Pi.single_apply]
  ring

theorem forward_dz (p : CPoly) :
    pderiv 2 (forward p) = forward (pderiv 2 p) := by
  rw [forward, ABJM.pderiv_aeval_rule, Fin.sum_univ_three]
  simp [forwardVar,forward,pderiv_X,Pi.single_apply]

theorem forward_laplace (p : CPoly) :
    AngularCasimir.flatLaplacian (forward p) = forward (uvLap p) := by
  rw [AngularCasimir.flatLaplacian, Fin.sum_univ_three, forward_dx, forward_dx,
    forward_dy, pderiv_C_mul, forward_dy, forward_dz, forward_dz]
  unfold uvLap
  simp only [map_add, map_sub, map_nsmul, ← mul_assoc]
  rw [← map_mul, Complex.I_mul_I]
  simp only [map_neg, map_one]
  rw [pderiv_comm 1 0 p]
  ring

def cartesianHarmonic (m : ℤ) (l : ℕ) : CPoly :=
    forward (complexify (SphericalHarmonics.signedHarmonic m l))

theorem cartesian_harmonic_eigenvalue (m : ℤ) (l : ℕ) (hm : m.natAbs ≤ l) :
    cartesianHarmonic m l ≠ 0 ∧
      AngularCasimir.flatLaplacian (cartesianHarmonic m l) = 0 ∧
      AngularCasimir.sphereCasimir (cartesianHarmonic m l) =
        (l:CPoly)*((l:CPoly)+1)*cartesianHarmonic m l := by
  have h0 : cartesianHarmonic m l ≠ 0 := by
    intro h
    apply SphericalHarmonics.signed_harmonic_nonzero m l
    apply complexify_injective
    apply forward_injective
    simpa [cartesianHarmonic,complexify] using h
  have hL : AngularCasimir.flatLaplacian (cartesianHarmonic m l) = 0 := by
    rw [cartesianHarmonic,forward_laplace,complexify_lap,
      SphericalHarmonics.signed_harmonic_laplace,complexify,map_zero,map_zero]
  have hH : (cartesianHarmonic m l).IsHomogeneous l :=
    forward_homogeneous (homogeneous_complex m l hm)
  refine ⟨h0,hL,?_⟩
  rw [AngularCasimir.sphereCasimir_harmonic_homogeneous l _ hL hH]
  norm_num [Fintype.card_fin]
  left; left; ring


open scoped BigOperators

abbrev TwoSphere := {x : Fin 3 → ℝ // ∑ i, (x i)^2 = 1}

def restrictSphere (p : CPoly) (x : TwoSphere) : ℂ := eval (fun i => (x.val i : ℂ)) p

theorem real_ray (x : Fin 3 → ℝ) : ∃ r : ℝ, ∃ s : TwoSphere, x = r • s.val := by
  let q : ℝ := ∑ i, (x i)^2
  have hq : 0 ≤ q := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  by_cases hz : q = 0
  · have hx : ∀ i, x i = 0 := by
      intro i
      have hle : (x i)^2 ≤ q := Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      nlinarith
    refine ⟨0,⟨![1,0,0], by simp [Fin.sum_univ_three]⟩,?_⟩
    funext i; simp [hx]
  · let r := Real.sqrt q
    have hr : 0 < r := Real.sqrt_pos_of_pos (lt_of_le_of_ne hq (Ne.symm hz))
    have hr2 : r^2 = q := Real.sq_sqrt hq
    refine ⟨r,⟨fun i => x i/r, ?_⟩,?_⟩
    · simp only [div_eq_mul_inv, mul_pow, ← Finset.sum_mul, inv_pow]
      change q * (r^2)⁻¹ = 1
      rw [← hr2]
      exact mul_inv_cancel₀ (pow_ne_zero 2 hr.ne')
    · funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp

/-- A homogeneous complex polynomial is determined by restriction to
the real unit sphere. Uses infinite real coordinate sets in ℂ, not
complex normalization of an arbitrary complex point. -/
theorem restrictSphere_injective_on_homogeneous {l : ℕ} {p q : CPoly}
    (hp : p.IsHomogeneous l) (hq : q.IsHomogeneous l)
    (he : restrictSphere p = restrictSphere q) : p = q := by
  apply MvPolynomial.funext_set (fun _ => Set.range (fun x : ℝ => (x:ℂ)))
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
  intro y hy
  choose x hx using fun i => hy i (Set.mem_univ i)
  have hy' : y = fun i => (x i:ℂ) := by funext i; exact (hx i).symm
  obtain ⟨r,s,hs⟩ := real_ray x
  have hys : y = (r:ℂ) • fun i => (s.val i:ℂ) := by
    rw [hy',hs]; funext i; simp [Pi.smul_apply,smul_eq_mul]
  rw [hys]
  change aeval ((r:ℂ) • fun i => (s.val i:ℂ)) p =
    aeval ((r:ℂ) • fun i => (s.val i:ℂ)) q
  rw [hp.aeval_smul,hq.aeval_smul]
  exact congrArg ((r:ℂ)^l • ·) (congrFun he s)

theorem cartesian_restriction_nonzero (m : ℤ) (l : ℕ) (hm : m.natAbs ≤ l) :
    restrictSphere (cartesianHarmonic m l) ≠ 0 := by
  intro hz
  apply (cartesian_harmonic_eigenvalue m l hm).1
  apply restrictSphere_injective_on_homogeneous
    (forward_homogeneous (homogeneous_complex m l hm))
    (isHomogeneous_zero (Fin 3) ℂ l)
  change restrictSphere (cartesianHarmonic m l) = restrictSphere 0
  have hzero : restrictSphere 0 = 0 := by funext x; simp [restrictSphere]
  rw [hzero]
  exact hz


theorem complexify_coeff (p : SphericalHarmonics.P) (n : Fin 3 →₀ ℕ) :
    (complexify p).coeff n = (p.coeff n : ℂ) := by
  exact MvPolynomial.coeff_map (algebraMap ℝ ℂ) p n

theorem cartesian_multiplet_independent (l : ℕ) :
    LinearIndependent ℂ (fun i : Fin (2*l+1) =>
      cartesianHarmonic (SphericalHarmonics.magneticIndex l i) l) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  let q : CPoly := ∑ j : Fin (2*l+1),
    a j • complexify (SphericalHarmonics.signedHarmonic (SphericalHarmonics.magneticIndex l j) l)
  have hq : q = 0 := by
    apply forward_injective
    dsimp [q]
    rw [map_sum, map_zero]
    simpa only [map_smul, cartesianHarmonic] using ha
  let m := SphericalHarmonics.magneticIndex l i
  let n := SphericalHarmonics.leadExp m l
  have hc := congrArg (fun p : CPoly => p.coeff n) hq
  dsimp [q] at hc
  simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply,
    smul_eq_mul, AddMonoidAlgebra.coeff_zero, zero_apply, complexify_coeff] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa [n,m,SphericalHarmonics.signed_harmonic_leading] using hc
  · intro j _ hj
    have hne : SphericalHarmonics.magneticIndex l j ≠ m :=
      fun h => hj ((SphericalHarmonics.magneticIndex_injective l) h)
    simp [n,SphericalHarmonics.signed_harmonic_cross_leading _ _ _
      (SphericalHarmonics.magneticIndex_bound l j) hne]
  · simp

theorem sphere_multiplet_independent (l : ℕ) :
    LinearIndependent ℂ (fun i : Fin (2*l+1) =>
      restrictSphere (cartesianHarmonic (SphericalHarmonics.magneticIndex l i) l)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  let q : CPoly := ∑ j : Fin (2*l+1),
    a j • cartesianHarmonic (SphericalHarmonics.magneticIndex l j) l
  have hqhom : q.IsHomogeneous l := by
    classical
    apply IsHomogeneous.sum
    intro j _
    rw [smul_eq_C_mul]
    exact (forward_homogeneous (homogeneous_complex _ _ (SphericalHarmonics.magneticIndex_bound l j))).C_mul _
  have hqzero : q = 0 := by
    apply restrictSphere_injective_on_homogeneous hqhom (isHomogeneous_zero (Fin 3) ℂ l)
    funext x
    have h := congrFun ha x
    simp [q,restrictSphere] at h ⊢
    exact h
  exact (Fintype.linearIndependent_iff.mp (cartesian_multiplet_independent l)) a hqzero i

end
end AdS4CFT3.CartesianHarmonics
#print axioms AdS4CFT3.CartesianHarmonics.forward_injective

#print axioms AdS4CFT3.CartesianHarmonics.cartesian_harmonic_eigenvalue

#print axioms AdS4CFT3.CartesianHarmonics.restrictSphere_injective_on_homogeneous

#print axioms AdS4CFT3.CartesianHarmonics.sphere_multiplet_independent
