import AdS4CFT3.D4VacuumFlatDirectionOrders
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Tangents to actual curves in the ABJM matrix vacuum variety

At the cone vertex, differentiable vacuum velocities are exactly
the full cubic vacuum variety itself. At a background with vanishing
whole linearization, every differentiable vacuum curve satisfies
the next (quadratic) bracket equation in its velocity. The latter
is not merely a condition on a straight interpolation: the proof
uses the actual difference quotients of an arbitrary curve, so no
choice of acceleration or smoothness beyond a single derivative
can evade it. -/
noncomputable section
namespace AdS4CFT3.D4VacuumTangentCone
open Filter Topology Matrix
open ABJM (normalizedPotential)
open D4VacuumMatterVariation (Field Tensor raw tangent)
open D4VacuumFlatDirectionOrders

/-- Differentiability in every actual complex coordinate of the finite matrix space. -/
def HasVelocity {n : ℕ} (f : ℝ→Field n) (Z : Field n) := ∀ a i j,HasDerivAt (fun t=>f t a i j) (Z a i j) 0

def IsVelocity {n : ℕ} (Y Z : Field n) : Prop :=
  ∃ f : ℝ→Field n,f 0=Y ∧ HasVelocity f Z ∧ ∀ᶠ t in 𝓝[≠] (0:ℝ),normalizedPotential (f t)=0

theorem continuous_raw {n : ℕ} : Continuous (raw (n:=n)) := by
  unfold raw ABJM.threeBracket;fun_prop

theorem continuous_swap {n : ℕ} (Y : Field n) : Continuous (fun Z:Field n=>tangent Z Y) := by
  unfold tangent ABJM.threeBracket;fun_prop

theorem continuous_first {n : ℕ} (Y : Field n) : Continuous (tangent Y) := by
  unfold tangent ABJM.threeBracket;fun_prop

def secant {n : ℕ} (f : ℝ→Field n) (Y : Field n) (t:ℝ) := t⁻¹ • (f t-Y)

theorem secant_limit {n : ℕ} {f : ℝ→Field n} {Y Z : Field n} (a : f 0=Y) (d : HasVelocity f Z) :
    Tendsto (secant f Y) (𝓝[≠] 0) (𝓝 Z) := by
  apply tendsto_pi_nhds.mpr;intro k
  apply tendsto_pi_nhds.mpr;intro i
  apply tendsto_pi_nhds.mpr;intro j
  simpa [secant,a] using (d k i j).tendsto_slope_zero

theorem secant_recovers {n : ℕ} (f : ℝ→Field n) (Y : Field n) {t:ℝ} (h:t≠0) :
    Y+t • secant f Y t=f t := by simp [secant,smul_smul,h]

theorem trivially_vac {n : ℕ} : normalizedPotential (0:Field n)=0 :=
  (D4VacuumMatterVariation.raw_zero _).mpr zero_raw

/-- The intrinsic tangent cone at the origin is not the full
linearized (Zariski) tangent space, even for C¹ velocities. -/
theorem at_origin {n : ℕ} (Z : Field n) : IsVelocity 0 Z ↔ normalizedPotential Z=0 := by
  constructor
  · rintro ⟨f,a,d,v⟩
    have l:Tendsto (fun t=>raw (secant f 0 t)) (𝓝[≠] 0) (𝓝 (raw Z)):=
      continuous_raw.continuousAt.tendsto.comp (secant_limit a d)
    have e:∀ᶠ t in 𝓝[≠] (0:ℝ),raw (secant f 0 t)=0:=by
      filter_upwards [v] with t h
      simp [secant,raw_homogeneous,(D4VacuumMatterVariation.raw_zero _).mp h]
    exact (D4VacuumMatterVariation.raw_zero _).mpr (tendsto_nhds_unique l (tendsto_const_nhds.congr' (e.mono fun t h=>h.symm)))
  · intro v
    refine ⟨fun t:ℝ=>t • Z,by simp,?_,?_⟩
    · intro a i j;simpa using (hasDerivAt_id' (0:ℝ)).smul_const (Z a i j)
    · exact Filter.Eventually.of_forall fun t=>by simp [sextic_homogeneous,v]

theorem flat_reduced {n : ℕ} {Y : Field n} (v : normalizedPotential Y=0) (flat : FlatBackground Y)
    (W : Field n) (t : ℝ) : raw (Y+t • W)=t^2 • (tangent W Y+t • raw W) := by
  rw [D4VacuumMatterVariation.cubic,(D4VacuumMatterVariation.raw_zero _).mp v,flat,smul_zero,zero_add,
    zero_add,smul_add,smul_smul]
  rw [← pow_succ]

/-- Necessary quadratic equation for *all differentiable vacuum
curves* at a completely enhanced stack, not just formal first-order
linearized solutions. -/
theorem at_flat {n : ℕ} {Y Z : Field n} (v : normalizedPotential Y=0) (flat : FlatBackground Y)
    (curve : IsVelocity Y Z) : tangent Z Y=0 := by
  obtain ⟨f,a,d,h⟩:=curve
  let S:=secant f Y
  have s:Tendsto S (𝓝[≠] 0) (𝓝 Z):=secant_limit a d
  have t:Tendsto (fun t:ℝ=>t) (𝓝[≠] 0) (𝓝 0):=nhdsWithin_le_nhds
  have lt:Tendsto (fun t=>tangent (S t) Y) (𝓝[≠] 0) (𝓝 (tangent Z Y)):=
    (continuous_swap Y).continuousAt.tendsto.comp s
  have lr:Tendsto (fun t=>raw (S t)) (𝓝[≠] 0) (𝓝 (raw Z)):=
    continuous_raw.continuousAt.tendsto.comp s
  have e:∀ᶠ t in 𝓝[≠] (0:ℝ),tangent (S t) Y+t • raw (S t)=0:=by
    filter_upwards [h,self_mem_nhdsWithin] with t vac ht
    have ne:t≠0:=ht
    have z:raw (Y+t • S t)=0:=by rw [show Y+t • S t=f t from secant_recovers f Y ne];exact (D4VacuumMatterVariation.raw_zero _).mp vac
    rw [flat_reduced v flat] at z
    exact (smul_eq_zero.mp z).resolve_left (pow_ne_zero _ ne)
  have l:Tendsto (fun t=>tangent (S t) Y+t • raw (S t)) (𝓝[≠] (0:ℝ)) (𝓝 (tangent Z Y)):=by
    simpa using lt.add (t.smul lr)
  exact tendsto_nhds_unique l (tendsto_const_nhds.congr' (e.mono fun t h=>h.symm))

theorem central_obstruction {n : ℕ} (a : D4CollectiveCSDiagonalVacua.V) {Z : Field n}
    (h : IsVelocity (central a) Z) : quartic (central a) Z=0 :=
  (quartic_zero ..).mpr (at_flat (central_vac a) (central_flat a) h)

end AdS4CFT3.D4VacuumTangentCone
#print axioms AdS4CFT3.D4VacuumTangentCone.at_origin
#print axioms AdS4CFT3.D4VacuumTangentCone.at_flat
