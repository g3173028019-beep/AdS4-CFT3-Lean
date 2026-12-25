import AdS4CFT3.LensAngularBasis

/-! The exact first positive eigenvalue and its sharp spectral Poincaré
inequality for the complete angular tower. The physical null-mode condition
is the integral of the genuine L² representative against the quotient
measure, not a formal coefficient-vanishing precondition. -/
noncomputable section
namespace AdS4CFT3.LensGap
open MeasureTheory Gravity ABJM LensFischer LensHilbert LensOrthogonality LensAngularBasis
open scoped ENNReal
attribute [local instance] LensHilbert.lens_borel

theorem constant_multiplicity (k : ℕ) : LensAngularBasis.multiplicity k 0=1 := by simp [LensAngularBasis.multiplicity]

theorem linear_multiplicity (k : ℕ) : LensAngularBasis.multiplicity k 1 = if k=1 then 8 else 0 := by
  have h : (k:ℤ) ∣ 1 ↔ k=1 := by exact_mod_cast Nat.dvd_one
  simp [LensAngularBasis.multiplicity,Fin.sum_univ_two,h]
  split <;> norm_num

theorem quadratic_multiplicity (k : ℕ) [NeZero k] : LensAngularBasis.multiplicity k 2 = if k=1 ∨ k=2 then 35 else 15 := by
  rw [←level_dim k 2,level,LinearMap.finrank_range_of_inj (modeVector_injective k 2),
    ←LinearMap.finrank_range_of_inj (totalLensRestriction_injective k 2),quadratic_lens_enhancement]

def firstDegree (k : ℕ) : ℕ := if k=1 then 1 else 2
def gap (k : ℕ) : ℝ := if k=1 then 7 else 16

theorem first_value (k : ℕ) : angularEigenvalue (firstDegree k) = gap k := by
  by_cases hk : k=1 <;> norm_num [firstDegree,gap,hk,angularEigenvalue]

theorem first_exists (k : ℕ) [NeZero k] : 0<LensAngularBasis.multiplicity k (firstDegree k) := by
  by_cases hk : k=1
  · simp [firstDegree,hk,linear_multiplicity]
  · rw [firstDegree,if_neg hk,quadratic_multiplicity];split <;> decide

theorem bound_of_nonconstant (k : ℕ) [NeZero k] (i : Index k) (hd : i.1≠0) : gap k ≤ angularEigenvalue i.1 := by
  rw [←first_value];apply eigenvalue_strictMono.monotone
  by_cases hk : k=1
  · simp [firstDegree,hk];omega
  · rw [firstDegree,if_neg hk]
    have hne : i.1≠1 := by
      intro h;have hi : 0<LensAngularBasis.multiplicity k i.1 := Nat.zero_lt_of_lt i.2.isLt
      rw [h,linear_multiplicity,if_neg hk] at hi;omega
    omega

variable (k : ℕ) [NeZero k]

def energyTerm (u : H k) (i : Index k) := angularEigenvalue i.1 * ‖inner ℂ (harmonicBasis k i) u‖^2
def energy (u : H k) := ∑' i, energyTerm k u i

def constVector (c : ℂ) : H k := ContinuousMap.toLp 2 (lensMeasure k) ℂ (ContinuousMap.const (Lens k) c)

theorem constant_inner (c : ℂ) (u : H k) : inner ℂ (constVector k c) u = star c * ∫ z, u z ∂lensMeasure k := by
  rw [MeasureTheory.L2.inner_def,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (lensMeasure k) (ContinuousMap.const (Lens k) c)] with z hz
  change inner ℂ ((ContinuousMap.toLp _ _ ℂ _) z) (u z) = _
  rw [hz,RCLike.inner_apply'];rfl

theorem degree_zero_constant (p : totalModes k 0) : ∃ c, modeVector k 0 p = constVector k c := by
  have h0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ((MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr
    ((mem_totalModes p.val).mp p.property).1)
  refine ⟨p.val.coeff 0,congrArg (ContinuousMap.toLp 2 (lensMeasure k) ℂ) ?_⟩
  apply ContinuousMap.ext;intro z;induction z using Quotient.inductionOn with
  | _ s => change mixedEval (fun i => s.val i) p.val = _;rw [h0];simp [mixedEval]

theorem constant_zero_of_mean (u : H k) (hu : ∫ z, u z ∂lensMeasure k = 0) (i : Index k) (hi : i.1=0) :
    inner ℂ (harmonicBasis k i) u=0 := by
  obtain ⟨d,i⟩ := i;change d=0 at hi;subst d
  obtain ⟨p,hp⟩ := basis_is_mode k (⟨0,i⟩:Index k)
  obtain ⟨c,hc⟩ := degree_zero_constant k p
  rw [←hp,hc,constant_inner,hu,mul_zero]

/-- Angular energy controls every mean-zero L² function in its form domain,
with the sharp constant 7 (unquotiented) or 16 (all nontrivial quotients). -/
theorem poincare (u : H k) (hu : ∫ z, u z ∂lensMeasure k = 0) (he : Summable (energyTerm k u)) :
    gap k*‖u‖^2 ≤ energy k u := by
  have h := ((harmonicBasis k).hasSum_norm_inner_sq u).mul_left (gap k)
  rw [←h.tsum_eq]
  apply h.summable.tsum_le_tsum _ he
  intro i;unfold energyTerm
  by_cases hd : i.1=0
  · simp [constant_zero_of_mean k u hu i hd]
  · exact mul_le_mul_of_nonneg_right (bound_of_nonconstant k i hd) (sq_nonneg _)

def firstIndex : Index k := ⟨firstDegree k,⟨0,first_exists k⟩⟩

theorem energy_basis (i : Index k) : HasSum (energyTerm k (harmonicBasis k i)) (angularEigenvalue i.1) := by
  classical
  have he : energyTerm k (harmonicBasis k i) i = angularEigenvalue i.1 := by
    simp [energyTerm,(harmonicBasis k).orthonormal.norm_eq_one i]
  rw [←he];apply hasSum_single i;intro j hj
  simp [energyTerm,(harmonicBasis k).orthonormal.2 hj]

def oneMode : totalModes k 0 := ⟨1,(mem_totalModes _).mpr ⟨MvPolynomial.isHomogeneous_one _ _,
  by simp [mixedTrace_apply],fun _ => map_one _⟩⟩

theorem unit_const : modeVector k 0 (oneMode k) = constVector k 1 := by
  apply congrArg (ContinuousMap.toLp 2 (lensMeasure k) ℂ)
  apply ContinuousMap.ext;intro z;induction z using Quotient.inductionOn with
  | _ s => change mixedEval (fun i => s.val i) 1=1; exact map_one _

theorem sharp : ∃ u : H k, ‖u‖=1 ∧ (∫ z, u z ∂lensMeasure k)=0 ∧
    Summable (energyTerm k u) ∧ energy k u = gap k := by
  let i := firstIndex k
  refine ⟨harmonicBasis k i,(harmonicBasis k).orthonormal.1 i,?_,(energy_basis k i).summable,
    (energy_basis k i).tsum_eq.trans (first_value k)⟩
  have hi : 0≠i.1 := by dsimp [i,firstIndex,firstDegree];split <;> decide
  obtain ⟨p,hp⟩ := basis_is_mode k i
  have h := different_degrees_orthogonal k 0 i.1 hi (oneMode k) p
  change inner ℂ (modeVector k 0 (oneMode k)) (modeVector k i.1 p)=0 at h
  rw [unit_const,hp,constant_inner] at h;simpa using h

end AdS4CFT3.LensGap
#print axioms AdS4CFT3.LensGap.poincare
#print axioms AdS4CFT3.LensGap.sharp
