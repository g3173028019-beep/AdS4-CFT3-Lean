import AdS4CFT3.D4CollectiveFibers
import AdS4CFT3.D4CollectiveTransitionCore

/-! # Finite Berry-flux counts in the extremal-spin components

The extremal external-spin weights of the six-mode Grassmann Fock
space occur in bidegrees (0,0), (1,0), (2,0), (3,0), (3,1), (3,2),
(3,3), ordered by occupation number. The two groups of three are
the two external spin polarizations. For the dominant spin weight
there is just one such bidegree at each occupation. Conjugating the
external orientation gives (0,1), (0,2), (0,3), (1,3) and (2,3)
with the same internal degrees.

We derive the seven effective twists from the moving hyperplane
transition matrix, not from a formal multiplicity of weight vectors.
The basis-independent geometric quantities in the middle occupations
are a tangent vector with O(N−1), a scalar O(N−2), a bivector with
O(N−2), and a tangent vector with O(N−3). Formulae here count the
extremal channel, not the entire mixed-spin state space.
-/

noncomputable section
namespace AdS4CFT3.D4CollectiveFluxCounts
open D4GoldstinoBundle (Four frame skip changeFrame orient bivChange)
open D4CollectiveFibers (coefficients liftBiv liftVec coordinates rechart)
open D4CollectiveAnalytic (BivectorSections TangentSections)
open D4GoldstinoLevels (sections)
open D4CollectiveTransitionCore (cof M V cross volume)

theorem actual_cof (a : M) : cof a = bivChange a := D4CollectiveTransitionCore.cof_adj a

theorem vector_transition (f : Four) (p q : Fin 4) (c : V) :
    coordinates p (liftVec f q c) = (changeFrame f p q).mulVec c := by
  funext a
  simp [coordinates, liftVec, changeFrame, Matrix.mulVec, dotProduct, mul_comm]

theorem bivector_transition (f : Four) (p q : Fin 4) (c : V) :
    rechart f q p c = (cof (changeFrame f p q)).mulVec c := by
  funext i
  change D4GoldstinoKoszul.skew (liftBiv f q c) (skip p (i+1)) (skip p (i+2)) = _
  rw [D4CollectiveFibers.pluecker]
  simp only [D4GoldstinoBundle.wedge, Matrix.mulVec, dotProduct, cof, changeFrame]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem sign_square (p : Fin 4) : orient p * orient p = 1 := by
  fin_cases p <;> norm_num [orient]

theorem sign_power_square (p : Fin 4) (r : ℕ) : orient p ^ r * orient p ^ r = 1 := by
  rw [← mul_pow, sign_square, one_pow]

/-- A constant local change of sign absorbs the oriented trivialization
of det(ker f). No holomorphic dualization of the CP³ parameter is used. -/
theorem absorb_orientation (p q : Fin 4) (r : ℕ) :
    orient p^r * (orient p * orient q)^r = orient q^r := by
  rw [mul_pow, ← mul_assoc, sign_power_square, one_mul]

/-- Scalar multiplying a horizontal tensor after prequantization and r
powers of the actual moving-hyperplane determinant. -/
def fluxWeight (f : Four) (p q : Fin 4) (N r : ℕ) : ℂ :=
  (f q / f p)^N * (changeFrame f p q).det^r

theorem signed_degree (f : Four) (p q : Fin 4) (hp : f p ≠ 0) (hq : f q ≠ 0)
    (N r : ℕ) : fluxWeight f p q N r =
      (orient p * orient q)^r * (f q / f p)^((N:ℤ) - r) := by
  rw [fluxWeight, D4GoldstinoBundle.det_frame f p q hp hq,
    show orient p*orient q*f p/f q = (orient p*orient q)*(f p/f q) by ring, mul_pow,
    zpow_sub₀ (div_ne_zero hq hp), zpow_natCast, zpow_natCast]
  have e : (f p / f q)^r = ((f q / f p)^r)⁻¹ := by rw [← inv_pow, inv_div]
  rw [e, div_eq_mul_inv]
  ring

theorem residual (f : Four) (p q : Fin 4) (hp : f p ≠ 0) (hq : f q ≠ 0)
    (N r : ℕ) : orient p^r * fluxWeight f p q N r =
      orient q^r * (f q / f p)^((N:ℤ) - r) := by
  rw [signed_degree _ _ _ hp hq, ← mul_assoc, absorb_orientation]

theorem fifth_transition (f : Four) (p q : Fin 4) (N : ℕ) (u v w s t : V) :
    let a := changeFrame f p q
    (f q / f p)^N •
      (volume (rechart f q p u) (rechart f q p v) (rechart f q p w) •
        cross (rechart f q p s) (rechart f q p t)) =
      fluxWeight f p q N 3 • a.mulVec (volume u v w • cross s t) := by
  dsimp only
  simp only [bivector_transition, D4CollectiveTransitionCore.occupation_five,
    smul_smul, fluxWeight]

theorem fifth_signed (f : Four) (p q : Fin 4) (hp : f p ≠ 0) (hq : f q ≠ 0)
    (N : ℕ) (u v w s t : V) :
    (orient p^3 * (f q / f p)^N) •
      (volume (rechart f q p u) (rechart f q p v) (rechart f q p w) •
        cross (rechart f q p s) (rechart f q p t)) =
      (orient q^3 * (f q / f p)^((N:ℤ)-3)) •
        (changeFrame f p q).mulVec (volume u v w • cross s t) := by
  rw [← smul_smul, fifth_transition, smul_smul, residual f p q hp hq]
  norm_num

/-- Negative total degree has no holomorphic sections even at the lower
end of the charge range; the nat-truncated formulas do not leave
spurious states. -/
theorem line_rank (N r : ℕ) :
    Module.finrank ℂ (sections ((N:ℤ)-r)) = (N+3-r).choose 3 := by
  by_cases h : r ≤ N
  · rw [show (N:ℤ)-r = ((N-r:ℕ):ℤ) by omega, D4GoldstinoLevels.nat_sections]
    rw [← (DibaryonSections.equivalence _).finrank_eq,
      ABJM.four_variable_homogeneous_rank, show N-r+3=N+3-r by omega]
  · have h' : (N:ℤ)-r = -((r-N:ℕ):ℤ) := by omega
    rw [h', D4GoldstinoLevels.neg_sections _ (by omega), finrank_bot,
      Nat.choose_eq_zero_of_lt (by omega)]

theorem bivector_rank (N r : ℕ) :
    2 * Module.finrank ℂ (BivectorSections ((N:ℤ)-r)) =
      (N-r) * (N-r+1) * (N-r+3) := by
  by_cases h : r ≤ N
  · rw [show (N:ℤ)-r = ((N-r:ℕ):ℤ) by omega]
    exact D4CollectiveAnalytic.bivector_rank _
  · have h' : (N:ℤ)-r = -((r-N:ℕ):ℤ) := by omega
    rw [h', show N-r=0 by omega]
    letI := D4CollectiveAnalytic.bivector_neg (r-N) (by omega)
    simp [Submodule.eq_bot_of_subsingleton]

theorem tangent_rank (N r : ℕ) :
    2 * Module.finrank ℂ (TangentSections ((N:ℤ)-r)) =
      (N-r) * (N-r+2) * (N-r+3) := by
  by_cases h : r ≤ N
  · rw [show (N:ℤ)-r = ((N-r:ℕ):ℤ) by omega]
    exact D4CollectiveAnalytic.tangent_rank _
  · have h' : (N:ℤ)-r = -((r-N:ℕ):ℤ) := by omega
    rw [h', show N-r=0 by omega]
    letI := D4CollectiveAnalytic.tangent_neg (r-N) (by omega)
    simp [Submodule.eq_bot_of_subsingleton]

/-- Extremal-spin multiplicity under the holomorphic polarization. -/
def extremal (N : ℕ) : Fin 7 → ℕ := ![
  Module.finrank ℂ (sections (N:ℤ)),
  Module.finrank ℂ (BivectorSections (N:ℤ)),
  Module.finrank ℂ (TangentSections ((N:ℤ)-1)),
  Module.finrank ℂ (sections ((N:ℤ)-2)),
  Module.finrank ℂ (BivectorSections ((N:ℤ)-2)),
  Module.finrank ℂ (TangentSections ((N:ℤ)-3)),
  Module.finrank ℂ (sections ((N:ℤ)-4))]

theorem spectrum (N : ℕ) :
    (fun j => 2 * extremal N j) =
      ![2*(N+3).choose 3, N*(N+1)*(N+3),
        (N-1)*(N-1+2)*(N-1+3), 2*(N+1).choose 3,
        (N-2)*(N-2+1)*(N-2+3), (N-3)*(N-3+2)*(N-3+3),
        2*(N-1).choose 3] := by
  have h0 : Module.finrank ℂ (sections N) = (N+3).choose 3 := (D4GoldstinoLevels.ranks N).1
  have h3 := line_rank N 2
  have h6 := line_rank N 4
  rw [show N+3-2 = N+1 by omega] at h3
  rw [show N+3-4 = N-1 by omega] at h6
  funext i; fin_cases i
  · exact congrArg (2 * ·) h0
  · exact D4CollectiveAnalytic.bivector_rank N
  · exact tangent_rank N 1
  · exact congrArg (2 * ·) h3
  · exact bivector_rank N 2
  · exact tangent_rank N 3
  · exact congrArg (2 * ·) h6

/-- At N=1 only the bottom and the one-particle highest weight survive;
for N=2 there are genuine equal-spin two- and three-particle sections.
The fifth level first becomes populated at N=4, with multiplicity six
in its highest external weight (twelve for the doublet). -/
theorem low_flux :
    (fun j => 2*extremal 1 j) = ![8,8,0,0,0,0,0] ∧
    (fun j => 2*extremal 2 j) = ![20,30,12,2,0,0,0] ∧
    extremal 4 5 = 6 := by
  constructor
  · rw [spectrum]; decide
  constructor
  · rw [spectrum]; decide
  · have h := congrFun (spectrum 4) 5
    change 2 * extremal 4 5 = 12 at h
    omega

end AdS4CFT3.D4CollectiveFluxCounts
#print axioms AdS4CFT3.D4CollectiveFluxCounts.fifth_signed
#print axioms AdS4CFT3.D4CollectiveFluxCounts.spectrum
