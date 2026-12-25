import AdS4CFT3.ThermalHairJacobiReduction

/-!
# Ground-state transform for the charge-zero Einstein–KG Jacobi operator

A nonvanishing real Jacobi solution fixes the exact boundary term in
the quadratic form.  We factor the radial form into a weighted square
plus an actual radial derivative.  In particular the sign of the bare
potential (negative at the BF bound) does not by itself decide the
sign of the quadratic form.

Unlike a claim about the sign of an abstract self-adjoint operator,
these are identities for actual derivatives and Lebesgue integrals on
the entire class of finite radial slabs. Positivity at the physical UV
boundary additionally requires renormalization and a boundary condition.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def qBFJacobiPrincipal (D F : ℝ → ℝ) (r : ℝ) : ℝ := D r*r^2*F r

def qBFQuadraticDensity (D F U u : ℝ → ℝ) (r : ℝ) : ℝ :=
  qBFJacobiPrincipal D F r*(deriv u r)^2 + U r*(u r)^2

def qBFGroundSquare (D F f u : ℝ → ℝ) (r : ℝ) : ℝ :=
  qBFJacobiPrincipal D F r*(deriv u r-u r*deriv f r/f r)^2

def qBFGroundPrimitive (D F f u : ℝ → ℝ) (r : ℝ) : ℝ :=
  qBFRadialMomentum D F f r*(u r)^2/f r

/-- The local ground-state identity. f may change sign elsewhere: at
the point in question it only needs to be nonzero. No division by the
horizon factor is necessary. -/
theorem bf_picone_jet {R r : ℝ} {D F U f u : ℝ → ℝ}
    (P : R<r) (A : QBFLoadedMode R D F (fun t => U t*f t) f)
    (N : f r≠0) (C : DifferentiableAt ℝ u r) :
    HasDerivAt (qBFGroundPrimitive D F f u)
      (qBFQuadraticDensity D F U u r-qBFGroundSquare D F f u r) r := by
  have H := ((A.equation r P).fun_mul (C.hasDerivAt.fun_pow 2)).fun_div
    (A.scalar r P).hasDerivAt N
  apply H.congr_deriv
  unfold qBFQuadraticDensity qBFGroundSquare qBFJacobiPrincipal qBFRadialMomentum
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp [N]; ring

/-- Equalities in the factorized form have rigid meaning away from
degenerate horizon points: the ratio u/f is locally constant if and
only if its positive-density square vanishes. -/
theorem bf_ground_null_ratio {r : ℝ} {D F f u : ℝ → ℝ}
    (K : qBFJacobiPrincipal D F r≠0) (N : f r≠0)
    (C : DifferentiableAt ℝ f r) (E : DifferentiableAt ℝ u r) :
    qBFGroundSquare D F f u r=0 ↔ deriv (fun t => u t/f t) r=0 := by
  rw [(E.hasDerivAt.fun_div C.hasDerivAt N).deriv]
  unfold qBFGroundSquare
  rw [mul_eq_zero, or_iff_right K,pow_eq_zero_iff (by norm_num)]
  constructor
  · intro H
    apply (div_eq_zero_iff).mpr; left
    field_simp [N] at H
    linear_combination H
  · intro H
    have G := (div_eq_zero_iff.mp H).resolve_right (pow_ne_zero 2 N)
    field_simp [N]; linear_combination G

lemma bf_ground_square_nonnegative {r : ℝ} {D F f u : ℝ → ℝ}
    (K : 0≤qBFJacobiPrincipal D F r) : 0≤qBFGroundSquare D F f u r :=
  mul_nonneg K (sq_nonneg _)

/-- Local null vectors of the weighted quadratic form on the connected
exterior must be scalar multiples of the Jacobi solution; no uniqueness
theorem for singular ODE endpoints is invoked. -/
theorem bf_ground_null_rigidity {R : ℝ} {D F f u : ℝ → ℝ}
    (P : ∀ r, R<r → qBFJacobiPrincipal D F r ≠ 0)
    (N : ∀ r, R<r → f r≠0) (C : ∀ r, R<r → DifferentiableAt ℝ f r)
    (E : ∀ r, R<r → DifferentiableAt ℝ u r)
    (Z : ∀ r, R<r → qBFGroundSquare D F f u r=0) :
    ∃ c : ℝ, ∀ r, R<r → u r=c*f r := by
  obtain ⟨k,h⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (f:=fun t => u t/f t)
    (fun r p => ((E r p).fun_div (C r p) (N r p)).differentiableWithinAt)
    (fun r p => (bf_ground_null_ratio (P r p) (N r p) (C r p) (E r p)).mp (Z r p))
  exact ⟨k,fun r p => (div_eq_iff (N r p)).mp (h r p)⟩

/-- If the squared ground-state load vanishes pointwise on a canonical
test function u=f, the entire regulated quadratic form is a boundary term. -/
lemma qBFGroundSquare_self {D F f : ℝ → ℝ} {r : ℝ} (N : f r≠0) :
    qBFGroundSquare D F f f r=0 := by
  unfold qBFGroundSquare
  rw [mul_div_cancel_left₀ _ N]
  simp

/-- Integration uses no asymptotic integrations by parts. The two
integrability assumptions refer only to a compact exterior slab. -/
theorem bf_picone_slab {R a b : ℝ} {D F U f u : ℝ → ℝ} (P : R<a) (H : a≤b)
    (A : QBFLoadedMode R D F (fun t => U t*f t) f) (N : ∀ t, R<t → f t≠0)
    (E : ∀ t, R<t → DifferentiableAt ℝ u t)
    (Q : IntervalIntegrable (qBFQuadraticDensity D F U u) volume a b)
    (S : IntervalIntegrable (qBFGroundSquare D F f u) volume a b) :
    (∫ r in a..b, qBFQuadraticDensity D F U u r) =
      qBFGroundPrimitive D F f u b-qBFGroundPrimitive D F f u a+
        ∫ r in a..b, qBFGroundSquare D F f u r := by
  have G : (∫ r in a..b, (qBFQuadraticDensity D F U u r-qBFGroundSquare D F f u r)) =
      qBFGroundPrimitive D F f u b-qBFGroundPrimitive D F f u a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (Q.sub S)
    intro t h
    have I := P.trans_le ((uIcc_of_le H) ▸ h : t∈Icc a b).1
    exact bf_picone_jet I A (N t I) (E t I)
  rw [intervalIntegral.integral_sub Q S] at G
  linarith

/-- Positivity of the principal part, not sign-definiteness of the
Jacobi potential, bounds the bulk energy below by a boundary reading. -/
theorem bf_picone_lower_slab {R a b : ℝ} {D F U f u : ℝ → ℝ} (P : R<a) (H : a≤b)
    (A : QBFLoadedMode R D F (fun t => U t*f t) f) (N : ∀ t, R<t → f t≠0)
    (E : ∀ t, R<t → DifferentiableAt ℝ u t) (K : ∀ t, R<t → 0≤qBFJacobiPrincipal D F t)
    (Q : IntervalIntegrable (qBFQuadraticDensity D F U u) volume a b)
    (S : IntervalIntegrable (qBFGroundSquare D F f u) volume a b) :
    qBFGroundPrimitive D F f u b-qBFGroundPrimitive D F f u a ≤
      ∫ r in a..b, qBFQuadraticDensity D F U u r := by
  rw [bf_picone_slab P H A N E Q S]
  apply le_add_of_nonneg_right
  exact intervalIntegral.integral_nonneg H
    (fun _ h => bf_ground_square_nonnegative (K _ (P.trans_le h.1)))

/-- Read the horizon boundary term on approach from the open exterior.
Only nodelessness at the endpoint and bounded one-sided variations are
used; no two-sided smoothness is assumed. -/
theorem bf_ground_regular_horizon {R d fh uh df : ℝ} {D F f u : ℝ → ℝ}
    (N : fh≠0) (H : Tendsto D (𝓝[>] R) (𝓝 d)) (K : Tendsto F (𝓝[>] R) (𝓝 0))
    (C : Tendsto f (𝓝[>] R) (𝓝 fh)) (E : Tendsto u (𝓝[>] R) (𝓝 uh))
    (A : Tendsto (deriv f) (𝓝[>] R) (𝓝 df)) :
    Tendsto (qBFGroundPrimitive D F f u) (𝓝[>] R) (𝓝 0) := by
  have I : Tendsto id (𝓝[>] R) (𝓝 R) := tendsto_id.mono_left nhdsWithin_le_nhds
  change Tendsto (fun r => D r*r^2*F r*deriv f r*(u r)^2/f r) _ _
  simpa only [mul_zero,zero_mul,id_eq,zero_div,Pi.div_def] using
    (((((H.mul (I.pow 2)).mul K).mul A).mul (E.pow 2)).div C N)

#print axioms bf_ground_null_rigidity
#print axioms bf_picone_slab
#print axioms bf_ground_regular_horizon
end
end AdS4CFT3.Scalar.Thermal
