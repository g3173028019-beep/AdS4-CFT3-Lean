import AdS4CFT3.ScalarDictionary
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! # Positive-norm scalar multiplets in three-dimensional radial quantization

The common invariant algebraic domain of the generators is a complex
pre-Hilbert space; we do not require bounded extensions to its completion.
We assume only the listed commutators, adjointness of K to P on that domain,
and the primary conditions. The descendant norms, scalar unitarity inequality
and shortening follow; no representation, CFT existence, or converse
classification is postulated. See Simmons-Duffin, arXiv:1602.07982, §7.3.
-/

namespace AdS4CFT3.CFT.Radial
noncomputable section

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The part of the radial conformal algebra required for the level-two scalar
    test. These are commutators on a common domain, not norm identities. -/
structure Action where
  P : Fin 3 → H →ₗ[ℂ] H
  K : Fin 3 → H →ₗ[ℂ] H
  D : H →ₗ[ℂ] H
  M : Fin 3 → Fin 3 → H →ₗ[ℂ] H
  adj : ∀ i x y, inner ℂ (P i x) y = inner ℂ x (K i y)
  KP : ∀ i j x, K i (P j x) = P j (K i x)
    + (if i=j then (2:ℂ) • D x else 0) - (2:ℂ) • M i j x
  DP : ∀ j x, D (P j x) = P j (D x) + P j x
  MP : ∀ i j k x, M i j (P k x) = P k (M i j x) +
    (if j=k then P i x else 0) - (if i=k then P j x else 0)

variable {H}
variable (A : Action H)

/-- Scalar primary is a K-lowest weight and a rotational singlet. Its norm need
    not be one; non-vanishing is supplied only where cancellation needs it. -/
structure ScalarPrimary (v : H) (dim : ℝ) : Prop where
  K_zero : ∀ i, A.K i v = 0
  M_zero : ∀ i j, A.M i j v = 0
  D_weight : A.D v = (dim:ℂ) • v

def lapDesc (v : H) := A.P 0 (A.P 0 v) + A.P 1 (A.P 1 v) + A.P 2 (A.P 2 v)

variable {A} {v : H} {dim : ℝ} (h : ScalarPrimary A v dim)

include h

theorem k_single (i j : Fin 3) :
    A.K i (A.P j v) = if i=j then (2*(dim:ℂ)) • v else 0 := by
  rw [A.KP,h.K_zero,h.M_zero,h.D_weight]
  simp only [map_zero,smul_zero,sub_zero,zero_add,smul_smul]

theorem first_level_norm (i : Fin 3) : ‖A.P i v‖^2 = 2*dim*‖v‖^2 := by
  have he := A.adj i v (A.P i v)
  rw [k_single h i i,ite_eq_left rfl,inner_smul_right,
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he
  have hr := congrArg Complex.re he
  simpa [pow_two,Complex.mul_re] using hr

theorem k_double (i j : Fin 3) :
    A.K i (A.P j (A.P j v)) =
      if i=j then (4*(dim:ℂ)+2) • (A.P i v) else (-2:ℂ) • (A.P i v) := by
  rw [A.KP,k_single h,A.DP,A.MP,h.M_zero,h.D_weight]
  by_cases hij : i=j
  · subst j; simp
    module
  · simp [hij]

theorem k_lapDesc (i : Fin 3) :
    A.K i (lapDesc A v) = (4*(dim:ℂ)-2) • (A.P i v) := by
  unfold lapDesc
  simp only [map_add,k_double h]
  fin_cases i <;> norm_num <;> module

omit h in
private theorem lap_inner (w : H) :
    inner ℂ (lapDesc A v) w = inner ℂ (A.P 0 v) (A.K 0 w) +
      inner ℂ (A.P 1 v) (A.K 1 w) + inner ℂ (A.P 2 v) (A.K 2 w) := by
  simp only [lapDesc,inner_add_left,A.adj]

/-- Exact positive-domain level-two trace norm. For a unit primary it is
    12 Δ (2Δ−1). Its zero at Δ=1/2 is the scalar shortening condition. -/
theorem trace_level_norm : ‖lapDesc A v‖^2 = (4*dim-2)*(6*dim)*‖v‖^2 := by
  have he := lap_inner (A:=A) (v:=v) (lapDesc A v)
  simp only [k_lapDesc h,inner_smul_right,inner_self_eq_norm_sq_to_K] at he
  have hr := congrArg Complex.re he
  simp [pow_two,Complex.mul_re,Complex.sub_re,Complex.add_re] at hr
  have h1 (i : Fin 3) := first_level_norm h i
  simp only [← sq,h1] at hr
  rw [hr]; ring

theorem scalar_dim_nonneg (hv : v ≠ 0) : 0 ≤ dim := by
  have hh := (first_level_norm h 0) ▸ sq_nonneg ‖A.P 0 v‖
  have hp : 0 < ‖v‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have ht : 0 ≤ 2*dim := (nonneg_of_mul_nonneg_left hh hp)
  linarith

/-- This proves a necessity, not existence or classification of every
    representation above the bound. At dimension zero we do not identify
    the state with the identity without separate vacuum uniqueness. -/
theorem scalar_unitarity_bound (hv : v ≠ 0) : dim=0 ∨ 1/2 ≤ dim := by
  rcases (scalar_dim_nonneg h hv).eq_or_lt with he|hp
  · exact Or.inl he.symm
  right
  have ho : 0 ≤ (4*dim-2)*(6*dim)*‖v‖^2 := by
    rw [← trace_level_norm h]
    positivity
  have hm := nonneg_of_mul_nonneg_left ho (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have hd := nonneg_of_mul_nonneg_left hm (show 0<6*dim by positivity)
  linarith

theorem dimension_zero_translation_trivial (hd : dim=0) (i : Fin 3) : A.P i v = 0 := by
  apply norm_eq_zero.mp
  have h' := first_level_norm h i
  rw [hd] at h'; nlinarith [norm_nonneg (A.P i v)]

/-- At positive weight, the radial trace descendant vanishes iff Δ=1/2.
    This is a state relation, not a claim that a full QFT factorizes. -/
theorem shortening_iff (hv : v ≠ 0) (hd : 0<dim) : lapDesc A v = 0 ↔ dim = 1/2 := by
  have hn : 0 < ‖v‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  constructor
  · intro hz
    have h' := trace_level_norm h
    rw [hz,norm_zero,zero_pow (by decide : 2≠0)] at h'
    have hm := (mul_eq_zero.mp h'.symm).resolve_right hn.ne'
    have hd' := (mul_eq_zero.mp hm).resolve_right (show 6*dim ≠ 0 by positivity)
    linarith
  · intro hd'
    have hh := trace_level_norm h
    rw [hd'] at hh
    norm_num at hh
    exact hh

omit h

/-- If the slower AdS root is a nontrivial positive-weight scalar primary in
    the sense above, positivity forces m²L²≤−5/4 at and above BF.
    The endpoint is allowed by the CFT representation but is excluded from
    *unrenormalized* local radial KG normalizability. -/
theorem slow_unitarity_mass {μ : ℝ} (_hBF : -(9/4:ℝ) ≤ μ)
    (hs : ScalarPrimary A v (AdS4CFT3.Scalar.dimMinus μ))
    (hv : v ≠ 0) (hne : AdS4CFT3.Scalar.dimMinus μ ≠ 0) : μ ≤ -(5/4:ℝ) := by
  have hb := (scalar_unitarity_bound hs hv).resolve_left hne
  unfold AdS4CFT3.Scalar.dimMinus at hb
  have hr : Real.sqrt (9/4+μ) ≤ 1 := by linarith
  have hr' := (Real.sqrt_le_iff.mp hr).2
  linarith

theorem endpoint_shortening_and_nonintegrability {ε : ℝ} (hε : 0<ε)
    (hs : ScalarPrimary A v (AdS4CFT3.Scalar.dimMinus (-(5/4:ℝ)))) (hv : v ≠ 0) :
    lapDesc A v = 0 ∧ ¬AdS4CFT3.Scalar.locallyNormalizable (AdS4CFT3.Scalar.dimMinus (-(5/4:ℝ))) ε := by
  have he : AdS4CFT3.Scalar.dimMinus (-(5/4:ℝ)) = 1/2 := by
    unfold AdS4CFT3.Scalar.dimMinus; norm_num
  constructor
  · exact (shortening_iff hs hv (by rw [he]; norm_num)).mpr he
  · rw [AdS4CFT3.Scalar.locallyNormalizable_iff hε,he]
    norm_num

end
end AdS4CFT3.CFT.Radial
