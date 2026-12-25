import AdS4CFT3.ScalarDictionary
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FinCases
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp

/-!
# The free global scalar: an energy- and magnetic-weight-refined dictionary

The algebraic boundary labels are monomials in the three complex weight vectors
of the translation generators acting on a scalar primary **before null relations**.
The model bulk labels are a radial index n, a spherical harmonic angular
momentum l and a shifted magnetic index j = m+l in [0,2l]. We prove
a bijection preserving both integer gradings, not merely an equality of counts.
It is a matching of characters, NOT the change of basis to traceless tensors,
normal-mode completeness, the GKPW formula, or a proof of ABJM duality.
See Terashima, JHEP 02 (2018) 019, Secs. 2.1 and 3.1, arXiv:1710.07298.
-/

namespace AdS4CFT3.Dictionary

/-- A translation PBW monomial with exponents for weights +1, -1, and 0. -/
structure Desc where
  plus : Nat
  minus : Nat
  zero : Nat
  deriving Repr, DecidableEq

/-- A regular global scalar-mode label. The shifted magnetic label is m + l. -/
structure Mode where
  radial : Nat
  spin : Nat
  shifted : Nat
  inRange : shifted ≤ 2 * spin
  deriving Repr, DecidableEq

def Desc.level (d : Desc) : Nat := d.plus + d.minus + d.zero
def Desc.weight (d : Desc) : Int := (d.plus : Int) - (d.minus : Int)
def Mode.level (b : Mode) : Nat := 2 * b.radial + b.spin
def Mode.weight (b : Mode) : Int := (b.shifted : Int) - (b.spin : Int)

/-- Pair opposite weights; unmatched indices and zero weights specify an
angular weight. This is a weight-preserving indexing, not an SO(3) intertwiner. -/
def toBulk (d : Desc) : Mode :=
  let n := min d.plus d.minus
  let p := d.plus - n
  let q := d.minus - n
  ⟨n, p+q+d.zero, 2*p+d.zero, by omega⟩

/-- Resolve a magnetic weight into positive/negative parts. Its distance
from the end of the spin multiplet fixes the zero-weight exponent. -/
def toBoundary (b : Mode) : Desc :=
  let p := b.shifted-b.spin
  let q := b.spin-b.shifted
  ⟨b.radial+p, b.radial+q, b.spin-(p+q)⟩

theorem boundary_roundtrip (d : Desc) : toBoundary (toBulk d) = d := by
  rcases d with ⟨a,b,c⟩
  unfold toBoundary toBulk
  simp only
  congr 1 <;> omega

theorem bulk_roundtrip (b : Mode) : toBulk (toBoundary b) = b := by
  rcases b with ⟨n,l,j,hj⟩
  unfold toBoundary toBulk
  simp only
  congr 1 <;> omega

theorem mode_level_eq (d : Desc) : (toBulk d).level = d.level := by
  rcases d with ⟨a,b,c⟩
  unfold toBulk Mode.level Desc.level
  simp only
  omega

theorem mode_weight_eq (d : Desc) : (toBulk d).weight = d.weight := by
  rcases d with ⟨a,b,c⟩
  unfold toBulk Mode.weight Desc.weight
  simp only
  omega

theorem desc_level_eq (b : Mode) : (toBoundary b).level = b.level := by
  rw [← mode_level_eq (toBoundary b), bulk_roundtrip]

theorem desc_weight_eq (b : Mode) : (toBoundary b).weight = b.weight := by
  rw [← mode_weight_eq (toBoundary b), bulk_roundtrip]

/-- Level and magnetic weight characterize which CFT monomial pairs match.
For fixed level k and weight w, the radial index is a complete third label. -/
theorem pair_unique (x y : Desc)
    (h₁ : x.level = y.level) (h₂ : x.weight = y.weight)
    (h₃ : (toBulk x).radial = (toBulk y).radial) : x = y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨p,q,r⟩
  dsimp [Desc.level] at h₁
  dsimp [Desc.weight] at h₂
  dsimp [toBulk] at h₃
  congr 1 <;> omega

#print axioms boundary_roundtrip
#print axioms bulk_roundtrip
#print axioms mode_level_eq
#print axioms mode_weight_eq
#print axioms pair_unique

/-- Canonical monomial at level k, weight w and radial index n. If the
labels are inadmissible its zero-weight component saturates at zero. -/
def atWeight (k n : Nat) : Int → Desc
  | .ofNat t => ⟨n+t, n, k-(2*n+t)⟩
  | .negSucc t => ⟨n, n+t+1, k-(2*n+(t+1))⟩

/-- Every monomial satisfies the sharp radial bound at its magnetic weight. -/
theorem radial_bound (d : Desc) :
    2 * (toBulk d).radial + d.weight.natAbs ≤ d.level := by
  rcases d with ⟨a,b,c⟩
  dsimp [toBulk, Desc.weight, Desc.level]
  by_cases hab : b ≤ a
  · have h : (a:Int) - b = ((a-b:Nat):Int) := by omega
    rw [h]
    simp only [Int.natAbs_natCast]
    omega
  · have h : (a:Int) - b = -((b-a:Nat):Int) := by omega
    rw [h]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    omega

theorem atWeight_spec (k n : Nat) (w : Int) (h : 2*n + w.natAbs ≤ k) :
    (atWeight k n w).level = k ∧ (atWeight k n w).weight = w ∧
      (toBulk (atWeight k n w)).radial = n := by
  cases w with
  | ofNat t =>
    dsimp [atWeight, Desc.level, Desc.weight, toBulk] at *
    exact ⟨by omega, by omega, by omega⟩
  | negSucc t =>
    dsimp [atWeight, Desc.level, Desc.weight, toBulk] at *
    exact ⟨by omega, by omega, by omega⟩

/-- The same fixed-(energy, magnetic weight) sector is indexed by a *single*
finite interval. Thus its degeneracy is zero for |w|>k, and otherwise
floor((k-|w|)/2)+1. -/
def sectorMultiplicity (k : Nat) (w : Int) : Nat :=
  if w.natAbs ≤ k then (k - w.natAbs)/2+1 else 0

theorem radial_iff_lt_multiplicity (k n : Nat) (w : Int) :
    2*n + w.natAbs ≤ k ↔ n < sectorMultiplicity k w := by
  dsimp [sectorMultiplicity]
  split <;> omega

abbrev BoundarySector (k : Nat) (w : Int) :=
  {d : Desc // d.level = k ∧ d.weight = w}

abbrev BulkSector (k : Nat) (w : Int) :=
  {b : Mode // b.level = k ∧ b.weight = w}

def sectorRank {k : Nat} {w : Int} (d : BoundarySector k w) :
    Fin (sectorMultiplicity k w) := by
  refine ⟨(toBulk d.val).radial, (radial_iff_lt_multiplicity k _ w).mp ?_⟩
  have h := radial_bound d.val
  rw [d.property.1, d.property.2] at h
  exact h

def sectorUnrank {k : Nat} {w : Int} (i : Fin (sectorMultiplicity k w)) :
    BoundarySector k w := by
  have h := atWeight_spec k i.val w ((radial_iff_lt_multiplicity k i.val w).mpr i.isLt)
  exact ⟨atWeight k i.val w, h.1, h.2.1⟩

theorem sectorRank_unrank (k : Nat) (w : Int) (i : Fin (sectorMultiplicity k w)) :
    sectorRank (sectorUnrank i) = i := by
  apply Fin.ext
  exact (atWeight_spec k i.val w ((radial_iff_lt_multiplicity k i.val w).mpr i.isLt)).2.2

theorem sectorUnrank_rank (k : Nat) (w : Int) (d : BoundarySector k w) :
    sectorUnrank (sectorRank d) = d := by
  apply Subtype.ext
  apply pair_unique
  · exact (sectorUnrank (sectorRank d)).property.1.trans d.property.1.symm
  · exact (sectorUnrank (sectorRank d)).property.2.trans d.property.2.symm
  · exact congrArg Fin.val (sectorRank_unrank k w (sectorRank d))

#print axioms radial_bound
#print axioms atWeight_spec
#print axioms radial_iff_lt_multiplicity
#print axioms sectorUnrank_rank
#print axioms sectorRank_unrank

/-- Angular-weight-refined free scalar character equality, in the form of
an actual equivalence at fixed level and weight. -/
def sectorEquiv (k : Nat) (w : Int) : BoundarySector k w ≃ BulkSector k w where
  toFun d := ⟨toBulk d.val,
    (mode_level_eq _).trans d.property.1, (mode_weight_eq _).trans d.property.2⟩
  invFun b := ⟨toBoundary b.val,
    (desc_level_eq _).trans b.property.1, (desc_weight_eq _).trans b.property.2⟩
  left_inv d := Subtype.ext (boundary_roundtrip d.val)
  right_inv b := Subtype.ext (bulk_roundtrip b.val)

def sectorEquivFin (k : Nat) (w : Int) : BoundarySector k w ≃ Fin (sectorMultiplicity k w) where
  toFun := sectorRank
  invFun := sectorUnrank
  left_inv := sectorUnrank_rank k w
  right_inv := sectorRank_unrank k w

theorem boundary_multiplicity (k : Nat) (w : Int) :
    Nat.card (BoundarySector k w) = sectorMultiplicity k w :=
  (Nat.card_congr (sectorEquivFin k w)).trans (Nat.card_fin _)

theorem bulk_multiplicity (k : Nat) (w : Int) :
    Nat.card (BulkSector k w) = sectorMultiplicity k w :=
  (Nat.card_congr (sectorEquiv k w).symm).trans (boundary_multiplicity k w)

#print axioms sectorEquiv
#print axioms boundary_multiplicity
#print axioms bulk_multiplicity

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

/-! ### The on-shell action of one conformally coupled scalar momentum mode
Units L=1. One real Fourier amplitude per unit transverse normalization,
Euclidean signature, m² = -2, standard source u(0) in φ(z)=z u(z).
Use the positive Euclidean action convention, not its negative log weight.
-/

/-- The Euclidean quadratic KG action density in AdS4, evaluated on
φ=z u, φ' = u + z v, boundary momentum magnitude q. -/
def bulkDensity (q z u v : ℝ) : ℝ :=
  ((u + z*v)^2 + q^2*(z*u)^2)/(2*z^2) - (z*u)^2/z^4

private def endTerm (q z u : ℝ) : ℝ := u^2/(2*z) - q*u^2/2
private def endSlope (q z u v : ℝ) : ℝ := u*v/z - u^2/(2*z^2) - q*u*v

private theorem density_split (q z u v : ℝ) (hz : z ≠ 0) :
    bulkDensity q z u v = (v+q*u)^2/2 + endSlope q z u v := by
  unfold bulkDensity endSlope
  field_simp
  ring

private theorem endTerm_hasDerivAt {q z : ℝ} {u : ℝ → ℝ} {v : ℝ}
    (hu : HasDerivAt u v z) (hz : z ≠ 0) :
    HasDerivAt (fun x => endTerm q x (u x)) (endSlope q z (u z) v) z := by
  have hs := hu.fun_pow 2
  have hd := (hasDerivAt_id z).const_mul 2
  have h := (hs.div hd (show (2:ℝ)*id z ≠ 0 by simpa using hz)).sub ((hs.const_mul q).div_const 2)
  apply h.congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq, mul_one, endSlope]
  field_simp

/-- Finite radial action with only the UV counterterm +u(a)^2/(2a).
It deliberately retains the IR endpoint contribution. -/
def renSlab (q a b : ℝ) (u v : ℝ → ℝ) : ℝ :=
  (∫ z in a..b, bulkDensity q z (u z) (v z)) + (u a)^2/(2*a)

/-- Exact off-shell square completion on any positive finite radial slab.
Because the square is nonnegative, this also gives a variational bound. -/
theorem renSlab_complete {q a b : ℝ} {u v : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hu : ∀ z ∈ uIcc a b, HasDerivAt u (v z) z)
    (hv : ContinuousOn v (uIcc a b)) :
    renSlab q a b u v =
      (∫ z in a..b, (v z+q*u z)^2/2) + (u b)^2/(2*b) + q*((u a)^2-(u b)^2)/2 := by
  have hz (z : ℝ) (hz' : z ∈ uIcc a b) : z ≠ 0 := by
    rw [uIcc_of_le hab] at hz'
    exact (ha.trans_le hz'.1).ne'
  have hc : ContinuousOn u (uIcc a b) := fun z hz' => (hu z hz').continuousAt.continuousWithinAt
  have hs : ContinuousOn (fun z => (v z + q*u z)^2/2) (uIcc a b) := by fun_prop
  have he : ContinuousOn (fun z => endSlope q z (u z) (v z)) (uIcc a b) := by
    unfold endSlope
    have hh : ∀ z ∈ uIcc a b, (2:ℝ)*z^2 ≠ 0 := fun z hz' => mul_ne_zero (by norm_num) (pow_ne_zero _ (hz z hz'))
    fun_prop (disch := assumption)
  have hftc : (∫ z in a..b, endSlope q z (u z) (v z)) =
      endTerm q b (u b) - endTerm q a (u a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz' => endTerm_hasDerivAt (hu z hz') (hz z hz')) he.intervalIntegrable
  unfold renSlab
  rw [intervalIntegral.integral_congr (g := fun z => (v z+q*u z)^2/2 + endSlope q z (u z) (v z))
      (fun z hz' => density_split q z (u z) (v z) (hz z hz'))]
  rw [intervalIntegral.integral_add hs.intervalIntegrable he.intervalIntegrable, hftc]
  unfold endTerm
  ring

/-- The regular q>0 solution saturates the square bound. For finite cutoffs,
the displayed term at b must not be dropped. -/
theorem regular_slab (q J : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    let u := fun z => J*Scalar.profile q z
    renSlab q a b u (fun z => -q*u z) =
      (u b)^2/(2*b) + q*((u a)^2-(u b)^2)/2 := by
  dsimp only
  have hp : Continuous (Scalar.profile q) :=
    continuous_iff_continuousAt.mpr fun z => (Scalar.profile_hasDerivAt q z).continuousAt
  rw [renSlab_complete ha hab (fun z _ => ?_) (by fun_prop)]
  · simp [neg_mul]
  · convert (Scalar.profile_hasDerivAt q z).const_mul J using 1; ring

/-- Remove the IR endpoint rigorously. For fixed ε the remaining answer is
q times the square of the rescaled cutoff source, divided by two. -/
theorem regular_ir_limit {q : ℝ} (hq : 0 < q) (J : ℝ) {a : ℝ} (ha : 0 < a) :
    let u := fun z => J*Scalar.profile q z
    Tendsto (fun b => renSlab q a b u (fun z => -q*u z)) atTop (𝓝 (q*(u a)^2/2)) := by
  let u := fun z => J*Scalar.profile q z
  have hd : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (Scalar.profile_decay hq).const_mul J
  have hs : Tendsto (fun b => (u b)^2) atTop (𝓝 0) := by simpa using hd.pow 2
  have hA : Tendsto (fun b : ℝ => (u b)^2/(2*b)) atTop (𝓝 0) :=
    hs.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  have hB : Tendsto (fun b : ℝ => q*((u a)^2-(u b)^2)/2) atTop (𝓝 (q*(u a)^2/2)) := by
    simpa using ((tendsto_const_nhds.sub hs).const_mul q).div_const 2
  apply (show Tendsto (fun b : ℝ => (u b)^2/(2*b) + q*((u a)^2-(u b)^2)/2) atTop
    (𝓝 (q*(u a)^2/2)) by simpa using hA.add hB).congr'
  filter_upwards [eventually_ge_atTop a] with b hb
  exact (regular_slab q J ha hb).symm

/-- Positive Euclidean renormalized action for one real boundary amplitude. -/
def onShell (q J : ℝ) : ℝ := q*J^2/2

/-- Remove the UV cutoff after the IR limit; the limits are *iterated*, not
asserted to be uniform over profiles or momenta. -/
theorem regular_uv_limit (q J : ℝ) :
    Tendsto (fun a : ℝ => q*(J*Scalar.profile q a)^2/2) (𝓝[>] 0) (𝓝 (onShell q J)) := by
  have hp : Continuous (Scalar.profile q) :=
    continuous_iff_continuousAt.mpr fun z => (Scalar.profile_hasDerivAt q z).continuousAt
  have hc : Continuous (fun a : ℝ => q*(J*Scalar.profile q a)^2/2) := by fun_prop
  simpa [onShell, Scalar.profile] using
    (hc.continuousAt (x := (0:ℝ))).continuousWithinAt (s := Ioi 0) |>.tendsto

/-- The real source derivative of the minimally subtracted action. -/
theorem onShell_grad (q J : ℝ) : deriv (onShell q) J = q*J := by
  have h := (((hasDerivAt_id J).fun_pow 2).const_mul q).div_const 2
  exact (h.congr_deriv (by simp; ring)).deriv

/-- The exact Hessian of the positive on-shell action is |p|, not −|p|.
log Z_bulk = −S_on-shell carries the opposite overall sign. -/
theorem onShell_hessian (q J : ℝ) : deriv (deriv (onShell q)) J = q := by
  have h₁ : deriv (onShell q) = fun A => q*A := by
    funext A
    exact onShell_grad q A
  rw [h₁]
  simp

/-- Iterated (IR first, UV second) renormalized value of the *bulk integral*. -/
def RenormalizesTo (q : ℝ) (u : ℝ → ℝ) (value : ℝ) : Prop :=
  ∃ F : ℝ → ℝ, (∀ a : ℝ, 0 < a →
    Tendsto (fun b => renSlab q a b u (deriv u)) atTop (𝓝 (F a))) ∧
      Tendsto F (𝓝[>] 0) (𝓝 value)

theorem renormalized_value_unique {q x y : ℝ} {u : ℝ → ℝ}
    (hx : RenormalizesTo q u x) (hy : RenormalizesTo q u y) : x = y := by
  obtain ⟨F, hF, hFx⟩ := hx
  obtain ⟨G, hG, hGy⟩ := hy
  have heq : F =ᶠ[𝓝[>] (0:ℝ)] G := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact tendsto_nhds_unique (hF a ha) (hG a ha)
  exact tendsto_nhds_unique (hFx.congr' heq) hGy

/-- Sharp finite-cutoff variational lower bound, for every admissible trial
radial profile, not only a chosen on-shell solution. -/
theorem slab_lower_bound {q a b : ℝ} {u v : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hu : ∀ z ∈ uIcc a b, HasDerivAt u (v z) z)
    (hv : ContinuousOn v (uIcc a b)) :
    (u b)^2/(2*b) + q*((u a)^2-(u b)^2)/2 ≤ renSlab q a b u v := by
  rw [renSlab_complete ha hab hu hv]
  have h := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab
    (fun z : ℝ => show 0 ≤ (v z + q*u z)^2/2 by positivity)
  linarith

/-- An end-to-end classical dictionary for the *actual regular solution* of
the AdS4 KG equation. Its integral has a unique minimally subtracted limit,
the first variation equals minus the inward radial response, and the
Hessian is the Euclidean momentum magnitude. No GKPW axiom is asserted. -/
theorem forced_renormalized_action {p : Fin 3 → ℝ} (hp : 0 < Scalar.momentumNorm p)
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hdu : Differentiable ℝ (deriv u))
    (hbulk : ∀ z : ℝ, 0 < z →
      Scalar.radialKG (-2) (Scalar.momentumNorm p) (fun t => t*u t) z = 0)
    (hinf : Tendsto u atTop (𝓝 0)) :
    (∀ x, RenormalizesTo (Scalar.momentumNorm p) u x ↔ x = onShell (Scalar.momentumNorm p) (u 0)) ∧
      deriv (onShell (Scalar.momentumNorm p)) (u 0) = -deriv u 0 ∧
      deriv (deriv (onShell (Scalar.momentumNorm p))) (u 0) = Scalar.momentumNorm p := by
  let q := Scalar.momentumNorm p
  let J := u 0
  let w := fun t => J*Scalar.profile q t
  obtain ⟨hzero,hsol⟩ := Scalar.boundary_response_forced hp hu hdu hbulk hinf
  have hder (t : ℝ) (ht : 0 < t) : deriv u t = -q*w t := by
    have hevent : u =ᶠ[𝓝 t] w := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hsol s hs.le
    rw [hevent.deriv_eq]
    have hw := ((Scalar.profile_hasDerivAt q t).const_mul J).deriv
    change deriv (fun s => J*Scalar.profile q s) t = _
    rw [hw]
    dsimp only [w]
    ring
  have hreg : RenormalizesTo q u (onShell q J) := by
    refine ⟨fun a => q*(w a)^2/2, ?_, regular_uv_limit q J⟩
    intro a ha
    apply (regular_ir_limit hp J ha).congr'
    filter_upwards [eventually_ge_atTop a] with b hb
    unfold renSlab
    rw [hsol a ha.le]
    congr 1
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hb] at hz
    have hpz : 0 < z := ha.trans_le hz.1
    change bulkDensity q z (w z) (-q * w z) = bulkDensity q z (u z) (deriv u z)
    rw [hder z hpz, hsol z hpz.le]
  refine ⟨fun x => ⟨fun hx => renormalized_value_unique hx hreg, fun h => h ▸ hreg⟩, ?_, onShell_hessian _ _⟩
  rw [onShell_grad, hzero]
  ring

#print axioms slab_lower_bound
#print axioms onShell_grad
#print axioms forced_renormalized_action
#print axioms renormalized_value_unique
#print axioms renSlab_complete
#print axioms regular_slab
#print axioms regular_ir_limit
#print axioms regular_uv_limit
#print axioms onShell_hessian

end
end AdS4CFT3.Dictionary

namespace AdS4CFT3.Dictionary
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- A radial slab evaluated on a Fourier amplitude, before either cutoff
is removed. Only a single real Fourier component is represented here. -/
def spectralSlab (q J a b : ℝ) : ℝ :=
  let u := fun z => J*Scalar.profile q z
  renSlab q a b u (fun z => -q*u z)

/-- The regular slab's two endpoint contributions. -/
private def shellEnds (q J a b : ℝ) : ℝ :=
  (J*Scalar.profile q b)^2/(2*b) +
  q*((J*Scalar.profile q a)^2-(J*Scalar.profile q b)^2)/2

private theorem shellEnds_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (q J : ℝ) :
    spectralSlab q J a b = shellEnds q J a b := regular_slab q J ha hab

private theorem amp_sq_le {q z : ℝ} (hq : 0 ≤ q) (hz : 0 ≤ z) (J : ℝ) :
    (J*Scalar.profile q z)^2 ≤ J^2 := by
  have he : 0 ≤ Scalar.profile q z := (Real.exp_pos _).le
  have he1 : Scalar.profile q z ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hq hz])
  have hb : (Scalar.profile q z)^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he1) (show 0 ≤ 1 + Scalar.profile q z by linarith)]
  simpa [mul_pow] using mul_le_mul_of_nonneg_left hb (sq_nonneg J)

private theorem shellEnds_bound {q a b : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 1 ≤ b) (J : ℝ) :
    ‖shellEnds q J a b‖ ≤ J^2 + q*J^2 := by
  have hb0 : 0 ≤ b := by linarith
  have heu := amp_sq_le hq ha J
  have hev := amp_sq_le hq hb0 J
  have heA : (J*Scalar.profile q b)^2/(2*b) ≤ J^2 :=
    (div_le_self (sq_nonneg _) (by linarith)).trans hev
  have he0 : 0 ≤ (J*Scalar.profile q b)^2/(2*b) := by positivity
  have hqa := mul_le_mul_of_nonneg_left heu hq
  have hqb := mul_le_mul_of_nonneg_left hev hq
  have hpa := mul_nonneg hq (sq_nonneg (J*Scalar.profile q a))
  have hpb := mul_nonneg hq (sq_nonneg (J*Scalar.profile q b))
  have hJ := sq_nonneg J
  have hqJ := mul_nonneg hq hJ
  rw [Real.norm_eq_abs, abs_le]
  unfold shellEnds
  constructor <;> linarith only [heA, he0, hqa, hqb, hpa, hpb, hJ, hqJ,
    show q*((J*Scalar.profile q a)^2-(J*Scalar.profile q b)^2) =
      q*(J*Scalar.profile q a)^2-q*(J*Scalar.profile q b)^2 by ring]

private theorem shellEnds_limit {q a : ℝ} (hq : 0 ≤ q) (ha : 0 < a) (J : ℝ) :
    Tendsto (shellEnds q J a) atTop (𝓝 (onShell q (J*Scalar.profile q a))) := by
  rcases hq.eq_or_lt with h|h
  · subst q
    change Tendsto (fun b => shellEnds 0 J a b) atTop (𝓝 (onShell 0 (J*Scalar.profile 0 a)))
    simpa [shellEnds, onShell, Scalar.profile] using
      (show Tendsto (fun b : ℝ => J^2 / (2*b)) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos))
  · apply (regular_ir_limit h J ha).congr'
    filter_upwards [eventually_ge_atTop a] with b hb
    exact shellEnds_eq ha hb _ _

/-- Wave-packet version of the regulated action. The momentum-space mode
labels may form any measure space. L² and the homogeneous half-Sobolev
quadratic form are finite explicitly. The two limit exchanges are proved by
Lebesgue dominated convergence; no formal exchange of limits is postulated. -/
theorem wavepacket_renormalizes {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q J : X → ℝ} (hq : Measurable q) (hJ : Measurable J) (hpos : ∀ ξ, 0 ≤ q ξ)
    (hL2 : Integrable (fun ξ => (J ξ)^2) μ)
    (hH : Integrable (fun ξ => q ξ*(J ξ)^2) μ) :
    (∀ a : ℝ, 0 < a → Tendsto (fun b : ℝ => ∫ ξ, spectralSlab (q ξ) (J ξ) a b ∂μ)
      atTop (𝓝 (∫ ξ, onShell (q ξ) (J ξ*Scalar.profile (q ξ) a) ∂μ))) ∧
    Tendsto (fun a : ℝ => ∫ ξ, onShell (q ξ) (J ξ*Scalar.profile (q ξ) a) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ ξ, onShell (q ξ) (J ξ) ∂μ)) := by
  constructor
  · intro a ha
    have hdc : Tendsto (fun b : ℝ => ∫ ξ, shellEnds (q ξ) (J ξ) a b ∂μ) atTop
        (𝓝 (∫ ξ, onShell (q ξ) (J ξ*Scalar.profile (q ξ) a) ∂μ)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun ξ => (J ξ)^2 + q ξ*(J ξ)^2)
      · exact Eventually.of_forall fun b => (show Measurable (fun ξ => shellEnds (q ξ) (J ξ) a b)
          by unfold shellEnds Scalar.profile; fun_prop).aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
        exact Eventually.of_forall fun ξ => shellEnds_bound (hpos ξ) ha.le hb (J ξ)
      · exact hL2.add hH
      · exact Eventually.of_forall fun ξ => shellEnds_limit (hpos ξ) ha (J ξ)
    apply hdc.congr'
    filter_upwards [eventually_ge_atTop a] with b hb
    exact integral_congr_ae (Eventually.of_forall fun ξ => (shellEnds_eq ha hb (q ξ) (J ξ)).symm)
  · apply tendsto_integral_filter_of_dominated_convergence (fun ξ => q ξ*(J ξ)^2)
    · exact Eventually.of_forall fun a => (show Measurable (fun ξ => onShell (q ξ) (J ξ*Scalar.profile (q ξ) a))
        by unfold onShell Scalar.profile; fun_prop).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact Eventually.of_forall fun ξ => by
        have h := amp_sq_le (hpos ξ) (show 0 ≤ a from (show 0 < a from ha).le) (J ξ)
        have h0 := mul_nonneg (hpos ξ) (sq_nonneg (J ξ*Scalar.profile (q ξ) a))
        rw [onShell, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        linarith only [mul_le_mul_of_nonneg_left h (hpos ξ), h0]
    · exact hH
    · exact Eventually.of_forall fun ξ => regular_uv_limit (q ξ) (J ξ)

/-- Specialization to three-dimensional Fourier space with canonical
Lebesgue measure, not merely a formal sum over finitely many labels. -/
theorem cft3_wavepacket_action {J : (Fin 3 → ℝ) → ℝ} (hJ : Measurable J)
    (hL2 : Integrable (fun p => (J p)^2))
    (hH : Integrable (fun p => Scalar.momentumNorm p*(J p)^2)) :
    (∀ a : ℝ, 0 < a → Tendsto (fun b : ℝ => ∫ p, spectralSlab (Scalar.momentumNorm p) (J p) a b)
      atTop (𝓝 (∫ p, onShell (Scalar.momentumNorm p) (J p*Scalar.profile (Scalar.momentumNorm p) a)))) ∧
    Tendsto (fun a : ℝ => ∫ p, onShell (Scalar.momentumNorm p) (J p*Scalar.profile (Scalar.momentumNorm p) a))
      (𝓝[>] 0) (𝓝 (∫ p, onShell (Scalar.momentumNorm p) (J p))) := by
  apply wavepacket_renormalizes (J := J) _ hJ (fun p => Real.sqrt_nonneg _) hL2 hH
  fun_prop

#print axioms cft3_wavepacket_action

end
end AdS4CFT3.Dictionary


namespace AdS4CFT3.Dictionary
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- Quadratic renormalized action and its real bilinear response, written
in momentum variables with the same overall normalization as the bulk action. -/
def packetAction {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (q J : X → ℝ) : ℝ := ∫ ξ, onShell (q ξ) (J ξ) ∂μ

def packetKernel {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (q H K : X → ℝ) : ℝ := ∫ ξ, q ξ*H ξ*K ξ ∂μ

section Response

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {q J H K : X → ℝ}

private theorem cross_integrable (hq : Measurable q) (hH : Measurable H) (hK : Measurable K)
    (hp : ∀ ξ, 0 ≤ q ξ) (hHd : Integrable (fun ξ => q ξ*(H ξ)^2) μ)
    (hKd : Integrable (fun ξ => q ξ*(K ξ)^2) μ) : Integrable (fun ξ => q ξ*H ξ*K ξ) μ := by
  apply (hHd.add hKd).mono' (show Measurable (fun ξ => q ξ*H ξ*K ξ) by fun_prop).aestronglyMeasurable
  apply Eventually.of_forall
  intro ξ
  change ‖q ξ*H ξ*K ξ‖ ≤ q ξ*(H ξ)^2 + q ξ*(K ξ)^2
  rw [Real.norm_eq_abs, abs_le]
  have h1 := mul_nonneg (hp ξ) (sq_nonneg (H ξ+K ξ))
  have h2 := mul_nonneg (hp ξ) (sq_nonneg (H ξ-K ξ))
  constructor <;> nlinarith only [h1,h2]

private theorem shifted_integrable (hq : Measurable q) (hJ : Measurable J) (hK : Measurable K)
    (hp : ∀ ξ, 0 ≤ q ξ) (hJd : Integrable (fun ξ => q ξ*(J ξ)^2) μ)
    (hKd : Integrable (fun ξ => q ξ*(K ξ)^2) μ) (s : ℝ) :
    Integrable (fun ξ => q ξ*(J ξ+s*K ξ)^2) μ := by
  have hc := cross_integrable hq hJ hK hp hJd hKd
  have hsum := (hJd.add (hc.const_mul (2*s))).add (hKd.const_mul (s^2))
  apply hsum.congr (Eventually.of_forall ?_)
  intro ξ
  dsimp
  ring

/-- The polarization is proved for arbitrary admissible source and variation
profiles; cross-integrability follows from their two diagonal energies. -/
theorem packet_quadratic (hq : Measurable q) (hJ : Measurable J) (hH : Measurable H)
    (hp : ∀ ξ, 0 ≤ q ξ) (hJd : Integrable (fun ξ => q ξ*(J ξ)^2) μ)
    (hHd : Integrable (fun ξ => q ξ*(H ξ)^2) μ) (t : ℝ) :
    packetAction μ q (fun ξ => J ξ+t*H ξ) =
      packetAction μ q J + t*packetKernel μ q J H + t^2*packetAction μ q H := by
  have hi := cross_integrable hq hJ hH hp hJd hHd
  have hji : Integrable (fun ξ => onShell (q ξ) (J ξ)) μ := hJd.div_const 2
  have hhi : Integrable (fun ξ => onShell (q ξ) (H ξ)) μ := hHd.div_const 2
  unfold packetAction packetKernel
  calc
    _ = ∫ ξ, (onShell (q ξ) (J ξ)+t*(q ξ*J ξ*H ξ))+t^2*onShell (q ξ) (H ξ) ∂μ := by
      apply integral_congr_ae (Eventually.of_forall ?_)
      intro ξ
      unfold onShell
      ring
    _ = _ := by
      have hsum : Integrable (fun ξ => onShell (q ξ) (J ξ) + t*(q ξ*J ξ*H ξ)) μ := hji.add (hi.const_mul t)
      rw [integral_add hsum (hhi.const_mul (t^2)), integral_add hji (hi.const_mul t)]
      simp only [integral_const_mul]

/-- First variation of the continuum bulk-induced action, as a genuine
directional derivative on the admissible Fourier-source class. -/
theorem packet_first_variation (hq : Measurable q) (hJ : Measurable J) (hH : Measurable H)
    (hp : ∀ ξ, 0 ≤ q ξ) (hJd : Integrable (fun ξ => q ξ*(J ξ)^2) μ)
    (hHd : Integrable (fun ξ => q ξ*(H ξ)^2) μ) :
    deriv (fun t : ℝ => packetAction μ q (fun ξ => J ξ+t*H ξ)) 0 = packetKernel μ q J H := by
  rw [show (fun t : ℝ => packetAction μ q (fun ξ => J ξ+t*H ξ)) =
    (fun t : ℝ => packetAction μ q J+t*packetKernel μ q J H+t^2*packetAction μ q H)
    from funext (packet_quadratic hq hJ hH hp hJd hHd)]
  have h := ((hasDerivAt_const (0:ℝ) (packetAction μ q J)).add
    ((hasDerivAt_id (0:ℝ)).mul_const (packetKernel μ q J H))).add
    (((hasDerivAt_id (0:ℝ)).fun_pow 2).mul_const (packetAction μ q H))
  simpa only [id_eq, Pi.add_def, zero_add, one_mul, Pi.mul_apply, Nat.reduceSub, pow_one,
    mul_zero, zero_mul, add_zero] using h.deriv

/-- The full mixed (Gateaux) Hessian has multiplier q and is independent
of the background J: both test directions are arbitrary finite-energy sources. -/
theorem packet_mixed_hessian (hq : Measurable q) (hJ : Measurable J)
    (hH : Measurable H) (hK : Measurable K) (hp : ∀ ξ, 0 ≤ q ξ)
    (hJd : Integrable (fun ξ => q ξ*(J ξ)^2) μ)
    (hHd : Integrable (fun ξ => q ξ*(H ξ)^2) μ) (hKd : Integrable (fun ξ => q ξ*(K ξ)^2) μ) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => packetAction μ q (fun ξ => (J ξ+s*K ξ)+t*H ξ)) 0) 0 =
      packetKernel μ q K H := by
  have hjh := cross_integrable hq hJ hH hp hJd hHd
  have hkh := cross_integrable hq hK hH hp hKd hHd
  have hlin (s : ℝ) :
      deriv (fun t : ℝ => packetAction μ q (fun ξ => (J ξ+s*K ξ)+t*H ξ)) 0 =
        packetKernel μ q J H+s*packetKernel μ q K H := by
    rw [packet_first_variation hq (J := fun ξ => J ξ+s*K ξ) (by fun_prop) hH hp
      (shifted_integrable hq hJ hK hp hJd hKd s) hHd]
    unfold packetKernel
    calc
      _ = ∫ ξ, q ξ*J ξ*H ξ+s*(q ξ*K ξ*H ξ) ∂μ := by
        apply integral_congr_ae (Eventually.of_forall ?_)
        intro ξ
        ring
      _ = _ := by rw [integral_add hjh (hkh.const_mul s), integral_const_mul]
  rw [funext hlin]
  simp

/-- If q>0 almost everywhere then the induced positive action has no
nontrivial null direction in the finite-energy source class (modulo a.e.). -/
theorem packet_null_iff (hq : ∀ᵐ ξ ∂μ, 0 < q ξ) (hJd : Integrable (fun ξ => q ξ*(J ξ)^2) μ) :
    packetAction μ q J = 0 ↔ J =ᵐ[μ] 0 := by
  have hi : Integrable (fun ξ => onShell (q ξ) (J ξ)) μ := hJd.div_const 2
  have hpos : 0 ≤ᵐ[μ] (fun ξ => onShell (q ξ) (J ξ)) := by
    filter_upwards [hq] with ξ hξ
    change 0 ≤ q ξ*(J ξ)^2/2
    positivity
  unfold packetAction
  rw [integral_eq_zero_iff_of_nonneg_ae hpos hi]
  constructor
  · intro h
    filter_upwards [h,hq] with ξ hz hqξ
    change q ξ*(J ξ)^2/2 = 0 at hz
    change J ξ = 0
    rcases (mul_eq_zero.mp (by linarith only [hz] : q ξ*(J ξ)^2=0)) with hqz|hJz
    · exact False.elim (hqξ.ne' hqz)
    · simpa using hJz
  · intro h
    filter_upwards [h] with ξ hz
    simp [onShell,hz]

/-- In physical three-momentum space the only potentially exceptional
momentum is 0, a singleton of Lebesgue measure zero. -/
theorem cft3_null_iff {J : (Fin 3 → ℝ) → ℝ}
    (hJd : Integrable (fun ξ => Scalar.momentumNorm ξ*(J ξ)^2)) :
    packetAction volume Scalar.momentumNorm J = 0 ↔ J =ᵐ[volume] 0 := by
  apply packet_null_iff _ hJd
  filter_upwards [volume.ae_ne (0 : Fin 3 → ℝ)] with p hp
  apply Real.sqrt_pos.mpr
  by_contra! h
  apply hp
  funext i
  have h0 : p 0 ^2 = 0 := by nlinarith only [sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 2),h]
  have h1 : p 1 ^2 = 0 := by nlinarith only [sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 2),h]
  have h2 : p 2 ^2 = 0 := by nlinarith only [sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 2),h]
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

#print axioms packet_mixed_hessian
#print axioms cft3_null_iff
end Response
end
end AdS4CFT3.Dictionary


namespace AdS4CFT3.Dictionary
open MeasureTheory Filter Set
open scoped Topology BigOperators
noncomputable section

/-- One local n-field contact vertex evaluated on n external, unit-source
regular scalar wavefunctions φᵢ(z)=z exp(−qᵢz). The factor z⁻⁴ is the
AdS4 volume density at radius L=1. This is only the RADIAL stripped
tree diagram: the coupling, permutations and momentum delta are not included. -/
def contactDensity {n : ℕ} (q : Fin n → ℝ) (z : ℝ) : ℝ :=
  (∏ i, z*Scalar.profile (q i) z)/z^4

def totalEnergy {n : ℕ} (q : Fin n → ℝ) : ℝ := ∑ i, q i

private theorem contact_factor {n : ℕ} (q : Fin n → ℝ) (z : ℝ) :
    contactDensity q z = z^n*Real.exp (-(totalEnergy q*z))/z^4 := by
  unfold contactDensity totalEnergy Scalar.profile
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_sum, ← Finset.sum_mul, Finset.sum_neg_distrib, neg_mul]

/-- All nonresonant contact vertices (n = k+4) in a single formula.
Proof uses the Gamma integral, not a table of separately assumed n-point
answers. K may be any positive total of external magnitudes. -/
theorem contact_nleg {k : ℕ} (q : Fin (k+4) → ℝ) (hq : 0 < totalEnergy q) :
    (∫ z in Ioi (0:ℝ), contactDensity q z) = (k.factorial:ℝ)/(totalEnergy q)^(k+1) := by
  let E := totalEnergy q
  have he : 0 < E := hq
  calc
    _ = ∫ z in Ioi (0:ℝ), z^((k:ℝ)+1-1) * Real.exp (-(E*z)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z hz
      change contactDensity q z = z^((k:ℝ)+1-1)*Real.exp (-(E*z))
      rw [contact_factor, add_sub_cancel_right, Real.rpow_natCast, pow_add]
      dsimp only [E]
      field_simp [show z ≠ 0 from (show 0 < z from hz).ne']
    _ = (1/E)^((k:ℝ)+1) * Real.Gamma ((k:ℝ)+1) :=
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) he
    _ = _ := by
      rw [Real.Gamma_nat_eq_factorial, ← Nat.cast_add_one, Real.rpow_natCast, one_div, inv_pow]
      simp only [E, div_eq_mul_inv, mul_comm]

theorem contact_integrable {k : ℕ} (q : Fin (k+4) → ℝ) (hq : 0 < totalEnergy q) :
    IntegrableOn (contactDensity q) (Ioi 0) := by
  by_contra h
  have hpos : (0:ℝ) < (k.factorial:ℝ)/(totalEnergy q)^(k+1) := by positivity
  exact hpos.ne' ((contact_nleg q hq).symm.trans (integral_undef h))

/-- The dimension-two scalar four-point contact shape is the inverse total
energy in Fourier space. This statement does not include exchange diagrams. -/
theorem quartic_contact (q : Fin 4 → ℝ) (hq : 0 < totalEnergy q) :
    (∫ z in Ioi (0:ℝ), contactDensity q z) = (totalEnergy q)⁻¹ := by
  simpa using (contact_nleg (k := 0) q hq)

private theorem cubic_density (q : Fin 3 → ℝ) (z : ℝ) :
    contactDensity q z = z⁻¹ * Real.exp (-(totalEnergy q*z)) := by
  rw [contact_factor]
  by_cases hz : z=0
  · simp [hz]
  · field_simp

/-- The n=3 resonance cannot be assigned the n≥4 Gamma formula. Instead,
the difference between the radially regulated vertices at two kinematic
points has a *joint* UV/IR limit log(Kref/K). This fixes the nonlocal part
without picking a finite local counterterm. -/
theorem cubic_contact_difference (q r : Fin 3 → ℝ) (hq : 0 < totalEnergy q) (hr : 0 < totalEnergy r) :
    Tendsto (fun e : ℝ × ℝ => ∫ z in e.1..e.2, contactDensity q z-contactDensity r z)
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 (Real.log (totalEnergy r/totalEnergy q))) := by
  let f := fun z : ℝ => Real.exp (-z)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hL : Tendsto f (𝓝[>] 0) (𝓝 (1:ℝ)) := by
    simpa [f] using (hf.continuousAt (x := (0:ℝ))).continuousWithinAt (s := Ioi 0) |>.tendsto
  have hR : Tendsto f atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have hlim := Frullani.tendsto_intervalIntegral (hf.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    hq hr hL hR
  have hp (e : ℝ × ℝ) :
        (∫ z in e.1..e.2, contactDensity q z-contactDensity r z) =
        ∫ z in e.1..e.2, z⁻¹ • (f (totalEnergy q*z)-f (totalEnergy r*z)) := by
    apply intervalIntegral.integral_congr
    intro z _
    change contactDensity q z-contactDensity r z = _
    rw [cubic_density, cubic_density]
    simp only [f, smul_eq_mul, mul_sub]
  exact (show Tendsto _ _ _ from (by simpa using hlim :
    Tendsto (fun e : ℝ × ℝ => ∫ z in e.1..e.2, z⁻¹ • (f (totalEnergy q*z)-f (totalEnergy r*z)))
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 (Real.log (totalEnergy r/totalEnergy q))))).congr (fun e => (hp e).symm)

/-- Under a common positive momentum rescaling, the resonant difference
is −log s. This is the radial logarithmic scale dependence, not a claim
about a full CFT anomaly coefficient including all couplings. -/
theorem cubic_scale_log (q : Fin 3 → ℝ) (hq : 0 < totalEnergy q) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun e : ℝ × ℝ => ∫ z in e.1..e.2, contactDensity (fun i => s*q i) z-contactDensity q z)
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 (-Real.log s)) := by
  have hE : totalEnergy (fun i => s*q i) = s*totalEnergy q := by
    simp only [totalEnergy, Finset.mul_sum]
  have hp : 0 < totalEnergy (fun i => s*q i) := hE ▸ mul_pos hs hq
  have h := cubic_contact_difference (fun i => s*q i) q hp hq
  rw [hE, show totalEnergy q / (s*totalEnergy q) = s⁻¹ by field_simp, Real.log_inv] at h
  exact h

#print axioms contact_nleg
#print axioms cubic_scale_log
end
end AdS4CFT3.Dictionary


namespace AdS4CFT3.Dictionary
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- Dirichlet, IR-regular inhomogeneous radial problem for the conformal
scalar after φ=z u. The source is the product of three external regular
modes of total energy b at a φ⁴ vertex. c is the internal channel momentum. -/
structure IsChannelResponse (c b : ℝ) (u : ℝ → ℝ) : Prop where
  smooth : Differentiable ℝ u
  smoothSlope : Differentiable ℝ (deriv u)
  uv : u 0 = 0
  ir : Tendsto u atTop (𝓝 0)
  sourced : ∀ z : ℝ, 0 < z → -(deriv (deriv u) z) + c^2*u z = Scalar.profile b z

/-- The resonant denominator in the generic solution is removable, but
the resonant solution must be constructed, not obtained by division by zero. -/
def channelProfile (c b z : ℝ) : ℝ :=
  if b = c then z*Scalar.profile c z/(2*c)
  else (Scalar.profile b z-Scalar.profile c z)/(c^2-b^2)

private def channelPrime (c b z : ℝ) : ℝ :=
  if b = c then (Scalar.profile c z+z*(-c*Scalar.profile c z))/(2*c)
  else ((-b)*Scalar.profile b z-(-c)*Scalar.profile c z)/(c^2-b^2)

private def channelSecond (c b z : ℝ) : ℝ :=
  if b = c then ((-c*Scalar.profile c z)+((-c*Scalar.profile c z)+z*((-c)*(-c*Scalar.profile c z))))/(2*c)
  else ((-b)*(-b*Scalar.profile b z)-(-c)*(-c*Scalar.profile c z))/(c^2-b^2)

private theorem channel_diff (c b z : ℝ) :
    HasDerivAt (channelProfile c b) (channelPrime c b z) z := by
  change HasDerivAt (fun t => channelProfile c b t) _ z
  by_cases h : b=c
  · subst b
    simpa [channelProfile,channelPrime,Pi.mul_def, id_eq] using
      (((hasDerivAt_id z).mul (Scalar.profile_hasDerivAt c z)).div_const (2*c))
  · simpa only [channelProfile,channelPrime,ite_eq_right h,Pi.sub_def] using
      (((Scalar.profile_hasDerivAt b z).sub (Scalar.profile_hasDerivAt c z)).div_const (c^2-b^2))

private theorem channel_slope_diff (c b z : ℝ) :
    HasDerivAt (channelPrime c b) (channelSecond c b z) z := by
  change HasDerivAt (fun t => channelPrime c b t) _ z
  by_cases h : b=c
  · subst b
    have hP := Scalar.profile_hasDerivAt c z
    simpa [channelPrime,channelSecond,Pi.mul_def, Pi.add_def, id_eq] using
      ((hP.add ((hasDerivAt_id z).mul (hP.const_mul (-c)))).div_const (2*c))
  · have hb := (Scalar.profile_hasDerivAt b z).const_mul (-b)
    have hc := (Scalar.profile_hasDerivAt c z).const_mul (-c)
    simpa only [channelPrime,channelSecond,ite_eq_right h,Pi.sub_def] using
      ((hb.sub hc).div_const (c^2-b^2))

private theorem channel_den {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (h : b ≠ c) :
    c^2-b^2 ≠ 0 := by
  rw [sq_sub_sq]
  exact mul_ne_zero (by linarith) (sub_ne_zero.mpr h.symm)

theorem channel_exists {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    IsChannelResponse c b (channelProfile c b) := by
  have hpr : deriv (channelProfile c b) = channelPrime c b :=
    funext fun z => (channel_diff c b z).deriv
  refine ⟨(fun z => (channel_diff c b z).differentiableAt), ?_, ?_, ?_, ?_⟩
  · rw [hpr]; exact fun z => (channel_slope_diff c b z).differentiableAt
  · simp [channelProfile, Scalar.profile]
  · change Tendsto (fun t => channelProfile c b t) atTop (𝓝 0)
    by_cases h : b=c
    · subst b
      simpa [channelProfile, Scalar.profile] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).div_const (2*c)
    · simpa [channelProfile,h] using ((Scalar.profile_decay hb).sub (Scalar.profile_decay hc)).div_const (c^2-b^2)
  · intro z _
    rw [hpr,(channel_slope_diff c b z).deriv]
    by_cases h : b=c
    · subst b
      simp only [channelSecond,channelProfile,↓reduceIte]
      field_simp
      ring
    · simp only [channelSecond,channelProfile,ite_eq_right h]
      have hD := channel_den hc hb h
      field_simp
      ring

/-- Any two admissible inverses of the sourced half-line operator agree
throughout the physical region. This supplies uniqueness of the Green
inversion on this source rather than defining the answer by our ansatz. -/
theorem channel_unique {c b : ℝ} (hc : 0 < c) {u v : ℝ → ℝ}
    (hu : IsChannelResponse c b u) (hv : IsChannelResponse c b v) :
    ∀ z : ℝ, 0 ≤ z → u z = v z := by
  let w := fun z => u z-v z
  have hd : deriv w = fun z => deriv u z-deriv v z := funext fun z =>
    ((hu.smooth z).hasDerivAt.sub (hv.smooth z).hasDerivAt).deriv
  have hw : Differentiable ℝ w := hu.smooth.sub hv.smooth
  have hwd : Differentiable ℝ (deriv w) := by rw [hd]; exact hu.smoothSlope.sub hv.smoothSlope
  have hode (z : ℝ) (hz : 0 < z) : deriv (deriv w) z = c^2*w z := by
    rw [hd]
    rw [show deriv (fun t => deriv u t-deriv v t) z = deriv (deriv u) z - deriv (deriv v) z from
      ((hu.smoothSlope z).hasDerivAt.sub (hv.smoothSlope z).hasDerivAt).deriv]
    dsimp [w]
    linarith only [hu.sourced z hz, hv.sourced z hz, mul_sub (c^2) (u z) (v z)]
  have hdec : Tendsto w atTop (𝓝 0) := by simpa [w] using hu.ir.sub hv.ir
  have hsol := (Scalar.regular_response_unique hc hw hwd hode hdec).2
  intro z hz
  have hh := hsol z hz
  simpa [w, hu.uv, hv.uv, sub_eq_zero] using hh

private theorem mul_profiles (a b z : ℝ) :
    Scalar.profile a z*Scalar.profile b z = Scalar.profile (a+b) z := by
  unfold Scalar.profile
  rw [←Real.exp_add]
  congr 1
  ring

private theorem profile_integral {b : ℝ} (hb : 0 < b) :
    (∫ z in Ioi 0, Scalar.profile b z) = 1/b := by
  simpa [Scalar.profile] using integral_exp_mul_Ioi (a := -b) (by linarith) 0

private theorem z_profile_integral {b : ℝ} (hb : 0 < b) :
    (∫ z in Ioi 0, z*Scalar.profile b z) = 1/b^2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := b) (by norm_num) hb
  convert h using 1
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro z _
    norm_num [Scalar.profile, neg_mul]
  · norm_num [one_div,inv_pow]

/-- The overlap with a left 3-leg source of energy a evaluates a *nonlocal*
tree exchange. It is symmetric in a,b, and remains valid for b=c. -/
theorem stripped_channel_exchange {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {u : ℝ → ℝ} (hu : IsChannelResponse c b u) :
    (∫ z in Ioi 0, Scalar.profile a z*u z) = 1/((a+b)*(a+c)*(b+c)) := by
  have hU := channel_unique hc hu (channel_exists hc hb)
  have hS : (∫ z in Ioi 0, Scalar.profile a z*u z) =
      ∫ z in Ioi 0, Scalar.profile a z*channelProfile c b z := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    change Scalar.profile a z*u z = _
    rw [hU z (show 0 < z from hz).le]
  rw [hS]
  by_cases h : b = c
  · subst c
    calc
      _ = ∫ z in Ioi 0, z*Scalar.profile (a+b) z/(2*b) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro z _
        change Scalar.profile a z*channelProfile b b z = z*Scalar.profile (a+b) z/(2*b)
        rw [← mul_profiles]
        simp only [channelProfile,↓reduceIte]
        ring
      _ = _ := by
        rw [integral_div, z_profile_integral (add_pos ha hb)]
        field_simp
        ring
  · have hi1 : IntegrableOn (Scalar.profile (a+b)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (a := -(a+b)) (by linarith) 0
    have hi2 : IntegrableOn (Scalar.profile (a+c)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (a := -(a+c)) (by linarith) 0
    calc
      _ = ∫ z in Ioi 0, (Scalar.profile (a+b) z-Scalar.profile (a+c) z)/(c^2-b^2) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro z _
        change Scalar.profile a z*channelProfile c b z = (Scalar.profile (a+b) z-Scalar.profile (a+c) z)/(c^2-b^2)
        rw [← mul_profiles a b, ← mul_profiles a c]
        simp only [channelProfile,ite_eq_right h]
        ring
      _ = _ := by
        rw [integral_div,integral_sub hi1 hi2,profile_integral (add_pos ha hb), profile_integral (add_pos ha hc)]
        have hD := channel_den hc hb h
        have hab : a+b ≠ 0 := (add_pos ha hb).ne'
        have hac : a+c ≠ 0 := (add_pos ha hc).ne'
        have hbc : b+c ≠ 0 := (add_pos hb hc).ne'
        field_simp
        ring

/-- Total external tangential momentum and energy at a trivalent source
(one side of the two-quartic-vertex tree). -/
def sumMomentum3 (p : Fin 3 → Fin 3 → ℝ) : Fin 3 → ℝ := fun j => p 0 j+p 1 j+p 2 j

def energy3 (p : Fin 3 → Fin 3 → ℝ) : ℝ :=
  Scalar.momentumNorm (p 0)+Scalar.momentumNorm (p 1)+Scalar.momentumNorm (p 2)

def source3 (p : Fin 3 → Fin 3 → ℝ) (z : ℝ) : ℝ :=
  Scalar.profile (Scalar.momentumNorm (p 0)) z*Scalar.profile (Scalar.momentumNorm (p 1)) z*
  Scalar.profile (Scalar.momentumNorm (p 2)) z

private theorem source3_eq (p : Fin 3 → Fin 3 → ℝ) (z : ℝ) : source3 p z = Scalar.profile (energy3 p) z := by
  unfold source3 energy3
  rw [mul_profiles,mul_profiles]

/-- Six external 3-momenta split into two quartic vertices. Momentum
conservation fixes the same channel magnitude on the left and right.
The exhibited regular Dirichlet inverse is sourced by the actual product
of the right three legs, and its overlap with the left legs yields the
stripped exchange. The coupling, sign and diagram multiplicity are stripped;
soft internal momentum c=0 is not included in this theorem. -/
theorem sixpoint_quartic_exchange (l r : Fin 3 → Fin 3 → ℝ)
    (hcons : ∀ i, sumMomentum3 l i+sumMomentum3 r i = 0)
    (hL : 0 < energy3 l) (hR : 0 < energy3 r) (hC : 0 < Scalar.momentumNorm (sumMomentum3 l)) :
    let c := Scalar.momentumNorm (sumMomentum3 l)
    c = Scalar.momentumNorm (sumMomentum3 r) ∧ ∃ u : ℝ → ℝ,
      IsChannelResponse c (energy3 r) u ∧
      (∀ z, 0 < z → -(deriv (deriv u) z)+c^2*u z = source3 r z) ∧
      (∫ z in Ioi 0, source3 l z*u z) =
        1/((energy3 l+energy3 r)*(energy3 l+c)*(energy3 r+c)) := by
  dsimp only
  have hm (i : Fin 3) : sumMomentum3 r i = -sumMomentum3 l i := by linarith only [hcons i]
  refine ⟨?_, channelProfile _ _, channel_exists hC hR, ?_, ?_⟩
  · unfold Scalar.momentumNorm
    simp only [hm, neg_sq]
  · intro z hz
    rw [source3_eq]
    exact (channel_exists hC hR).sourced z hz
  · simp_rw [source3_eq]
    exact stripped_channel_exchange hL hR hC (channel_exists hC hR)

#print axioms sixpoint_quartic_exchange

#print axioms channel_exists
#print axioms stripped_channel_exchange
end
end AdS4CFT3.Dictionary


namespace AdS4CFT3.Dictionary
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- Actual product of the three external physical bulk fields φᵢ=z e^(−qᵢz),
before the AdS volume factor or conformal rescaling is canceled. -/
def bulkLegs3 (p : Fin 3 → Fin 3 → ℝ) (z : ℝ) : ℝ :=
  (z*Scalar.profile (Scalar.momentumNorm (p 0)) z)*(z*Scalar.profile (Scalar.momentumNorm (p 1)) z)*
  (z*Scalar.profile (Scalar.momentumNorm (p 2)) z)

private theorem bulkLegs3_factor (p : Fin 3 → Fin 3 → ℝ) (z : ℝ) :
    bulkLegs3 p z = z^3*source3 p z := by unfold bulkLegs3 source3; ring

/-- At nonzero momentum, the exchange obtained above solves the sourced
*original* AdS4 scalar equation and appears within the original z⁻⁴ bulk
measure. This join checks both powers of z and the source sign. -/
theorem sixpoint_bulk_exchange (l r : Fin 3 → Fin 3 → ℝ)
    (hcons : ∀ i, sumMomentum3 l i+sumMomentum3 r i = 0)
    (hL : 0 < energy3 l) (hR : 0 < energy3 r) (hC : 0 < Scalar.momentumNorm (sumMomentum3 l)) :
    let c := Scalar.momentumNorm (sumMomentum3 l)
    c = Scalar.momentumNorm (sumMomentum3 r) ∧ ∃ u : ℝ → ℝ,
      IsChannelResponse c (energy3 r) u ∧
      (∀ z, 0 < z → Scalar.radialKG (-2) c (fun t => t*u t) z = -(bulkLegs3 r z)) ∧
      (∫ z in Ioi 0, (bulkLegs3 l z)*(z*u z)/z^4) =
        1/((energy3 l+energy3 r)*(energy3 l+c)*(energy3 r+c)) := by
  obtain ⟨hm,u,hu,hs,hval⟩ := sixpoint_quartic_exchange l r hcons hL hR hC
  refine ⟨hm,u,hu,?_,?_⟩
  · intro z hz
    rw [Scalar.conformal_conjugacy _ z hu.smooth (hu.smoothSlope z), bulkLegs3_factor,
      ← hs z hz]
    ring
  · refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi ?_) hval
    intro z hz
    change (bulkLegs3 l z)*(z*u z)/z^4 = source3 l z*u z
    rw [bulkLegs3_factor]
    field_simp [show z ≠ 0 from (show 0 < z from hz).ne']

/-- At zero *exchange* momentum the IR-regularity condition is a finite
limit, not decay to zero; vanishing boundary value is still Dirichlet. -/
structure IsSoftResponse (b : ℝ) (u : ℝ → ℝ) : Prop where
  smooth : Differentiable ℝ u
  smoothSlope : Differentiable ℝ (deriv u)
  uv : u 0 = 0
  ir : ∃ C : ℝ, Tendsto u atTop (𝓝 C)
  sourced : ∀ z : ℝ, 0 < z → -(deriv (deriv u) z) = Scalar.profile b z

def softProfile (b z : ℝ) := (1-Scalar.profile b z)/b^2

private theorem soft_diff {b : ℝ} (hb : 0 < b) (z : ℝ) :
    HasDerivAt (softProfile b) (Scalar.profile b z/b) z := by
  have h := ((Scalar.profile_hasDerivAt b z).const_sub 1).div_const (b^2)
  exact h.congr_deriv (by field_simp)

theorem soft_profile_ir {b : ℝ} (hb : 0 < b) :
    Tendsto (softProfile b) atTop (𝓝 (1/b^2)) := by
  change Tendsto (fun t => (1-Scalar.profile b t)/b^2) _ _
  simpa using ((Scalar.profile_decay hb).const_sub 1).div_const (b^2)

theorem soft_exists {b : ℝ} (hb : 0 < b) : IsSoftResponse b (softProfile b) := by
  have h₁ : deriv (softProfile b) = fun t => Scalar.profile b t/b :=
    funext fun z => (soft_diff hb z).deriv
  refine ⟨fun z => (soft_diff hb z).differentiableAt, ?_, ?_, ⟨1/b^2,soft_profile_ir hb⟩, ?_⟩
  · rw [h₁]
    exact fun z => ((Scalar.profile_hasDerivAt b z).div_const b).differentiableAt
  · simp [softProfile, Scalar.profile]
  · intro z _
    rw [h₁, ((Scalar.profile_hasDerivAt b z).div_const b).deriv]
    field_simp

private theorem constant_on_nonneg {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hd : ∀ t : ℝ, 0 < t → deriv f t = 0) {z : ℝ} (hz : 0 ≤ z) : f z = f 0 := by
  rcases hz.eq_or_lt with hh|hpos
  · rw [hh]
  · have h' (t : ℝ) (ht : t ∈ Ioo 0 z) : HasDerivAt f 0 t := hd t ht.1 ▸ (hf t).hasDerivAt
    obtain ⟨t, _, h⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hpos hf.continuous.continuousOn h'
    have hratio : (f z-f 0)/(z-0) = 0 := h.symm
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hratio).resolve_right (by linarith))

/-- Uniqueness with finite IR behavior: the difference is affine, and no
nonconstant affine function has a finite limit at +∞. -/
theorem soft_unique {b : ℝ} {u v : ℝ → ℝ} (hu : IsSoftResponse b u) (hv : IsSoftResponse b v) :
    ∀ z : ℝ, 0 ≤ z → u z = v z := by
  let w := fun z => u z-v z
  have hd : deriv w = fun z => deriv u z-deriv v z := funext fun z =>
    ((hu.smooth z).hasDerivAt.sub (hv.smooth z).hasDerivAt).deriv
  have hw : Differentiable ℝ w := hu.smooth.sub hv.smooth
  have hwd : Differentiable ℝ (deriv w) := by rw [hd]; exact hu.smoothSlope.sub hv.smoothSlope
  have hzero : w 0 = 0 := by simp [w,hu.uv,hv.uv]
  have hss (z : ℝ) (hz : 0 < z) : deriv (deriv w) z = 0 := by
    rw [hd]
    rw [show deriv (fun t => deriv u t-deriv v t) z = deriv (deriv u) z - deriv (deriv v) z from
      ((hu.smoothSlope z).hasDerivAt.sub (hv.smoothSlope z).hasDerivAt).deriv]
    linarith [hu.sourced z hz, hv.sourced z hz]
  have hlin (z : ℝ) (hz : 0 ≤ z) : w z = z*deriv w 0 := by
    let g := fun t : ℝ => w t-t*deriv w 0
    have hg : Differentiable ℝ g := hw.sub (differentiable_id.mul_const _)
    have hgd (t : ℝ) (ht : 0 < t) : deriv g t = 0 := by
      have h := ((hw t).hasDerivAt.sub ((hasDerivAt_id t).mul_const (deriv w 0))).deriv
      change deriv (fun s => w s-s*deriv w 0) t = 0
      simpa [Pi.sub_def, id_eq, constant_on_nonneg hwd hss ht.le] using h
    have hg0 := constant_on_nonneg hg hgd hz
    dsimp [g] at hg0
    simpa [hzero, sub_eq_zero] using hg0
  obtain ⟨A,hA⟩ := hu.ir
  obtain ⟨B,hB⟩ := hv.ir
  have hquot : Tendsto (fun z : ℝ => w z/z) atTop (𝓝 0) :=
    (hA.sub hB).div_atTop tendsto_id
  have hevent : (fun z : ℝ => w z/z) =ᶠ[atTop] (fun _ => deriv w 0) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    simp [hlin z hz.le, hz.ne']
  have hs : deriv w 0 = 0 := tendsto_nhds_unique tendsto_const_nhds (hquot.congr' hevent)
  intro z hz
  simpa [w, hs, sub_eq_zero] using hlin z hz

/-- The soft inverse really is non-decaying even though every nonzero-c
inverse decays. Imposing decay by continuity in c would destroy existence. -/
theorem soft_ir_forced {b : ℝ} (hb : 0 < b) {u : ℝ → ℝ} (hu : IsSoftResponse b u) :
    Tendsto u atTop (𝓝 (1/b^2)) ∧ ¬Tendsto u atTop (𝓝 0) := by
  have hm := soft_unique hu (soft_exists hb)
  have ht : Tendsto u atTop (𝓝 (1/b^2)) := (soft_profile_ir hb).congr' (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
    exact (hm z hz).symm)
  refine ⟨ht, fun h => ?_⟩
  exact (show (0:ℝ) < 1/b^2 by positivity).ne' (tendsto_nhds_unique ht h)

/-- Evaluation of the same exchange at C=0 using the correct soft Green
problem. The result equals the continuous extension of the nonzero-C answer. -/
theorem soft_exchange {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : ℝ → ℝ} (hu : IsSoftResponse b u) :
    (∫ z in Ioi 0, Scalar.profile a z*u z) = 1/((a+b)*a*b) := by
  have hU := soft_unique hu (soft_exists hb)
  have hi (s : ℝ) (hs : 0 < s) : IntegrableOn (Scalar.profile s) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0
  have hv (s : ℝ) (hs : 0 < s) : (∫ z in Ioi 0, Scalar.profile s z) = 1/s := by
    simpa [Scalar.profile] using integral_exp_mul_Ioi (a := -s) (by linarith) 0
  calc
    _ = ∫ z in Ioi 0, (Scalar.profile a z-Scalar.profile (a+b) z)/b^2 := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z hz
      change Scalar.profile a z*u z = (Scalar.profile a z-Scalar.profile (a+b) z)/b^2
      rw [hU z (show 0 < z from hz).le]
      have hP : Scalar.profile a z*Scalar.profile b z = Scalar.profile (a+b) z := by
        unfold Scalar.profile; rw [←Real.exp_add]; congr 1; ring
      rw [←hP]
      unfold softProfile
      ring
    _ = _ := by
      rw [integral_div,integral_sub (hi a ha) (hi (a+b) (add_pos ha hb)),hv a ha,hv (a+b) (add_pos ha hb)]
      field_simp [ha.ne',hb.ne',(add_pos ha hb).ne']
      ring

/-- At each *fixed radial position*, the positive-momentum response tends
to the soft one as C↓0. Together with soft_ir_forced this exhibits the
noninterchangeability of the C↓0 and z→∞ limits of the response. -/
theorem channel_soft_limit {b : ℝ} (hb : 0 < b) (z : ℝ) :
    Tendsto (fun c => channelProfile c b z) (𝓝[>] 0) (𝓝 (softProfile b z)) := by
  have hcP : Continuous (fun c : ℝ => Scalar.profile c z) := by unfold Scalar.profile; fun_prop
  have hnum : Tendsto (fun c : ℝ => Scalar.profile b z-Scalar.profile c z) (𝓝[>] 0)
      (𝓝 (Scalar.profile b z-1)) := by
    simpa [Scalar.profile] using ((hcP.continuousAt (x := (0:ℝ))).continuousWithinAt (s := Ioi 0)).tendsto.const_sub (Scalar.profile b z)
  have hden : Tendsto (fun c : ℝ => c^2-b^2) (𝓝[>] 0) (𝓝 (-b^2)) := by
    have cc : Continuous (fun c : ℝ => c^2-b^2) := by fun_prop
    simpa using (cc.continuousAt (x := (0:ℝ))).continuousWithinAt (s := Ioi 0) |>.tendsto
  have he : (fun c => (Scalar.profile b z-Scalar.profile c z)/(c^2-b^2)) =ᶠ[𝓝[>] (0:ℝ)]
      fun c => channelProfile c b z := by
    filter_upwards [(show Iio b ∈ 𝓝[>] (0:ℝ) from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb))] with c hc
    simp [channelProfile,(show c < b from hc).ne']
  have hh := (hnum.div hden (neg_ne_zero.mpr (pow_ne_zero _ hb.ne'))).congr' he
  convert hh using 2
  unfold softProfile
  ring

#print axioms sixpoint_bulk_exchange
#print axioms soft_ir_forced
#print axioms soft_exchange
#print axioms channel_soft_limit
end
end AdS4CFT3.Dictionary

