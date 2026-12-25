import AdS4CFT3.HydroElectricRNFiniteKThroatUniform
import AdS4CFT3.HydroElectricRNFiniteKActualIRLink
/-!
# Inner matching at both physical RN momenta

The actual near-extreme RN horizon-normalized incoming solution
converges to its own physical generic-dimensional thermal AdS₂
amplitude, for all real K≥0 and complex Re s≥0. Ingoing EF fields
and naturally weighted slopes converge uniformly on every fixed
finite positive R slab including zero. In ordinary Schwarzschild
coordinates the optical factor must still be controlled.
-/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatMatch
open ThroatHypergeom

def chargeRootP (κ K ε:ℝ):ℝ:=rootP (nearCharge ε κ) K
def chargeRootM (κ K ε:ℝ):ℝ:=rootM (nearCharge ε κ) K

lemma roots_continuous (κ K:ℝ):
    Continuous (chargeRootP κ K) ∧ Continuous (chargeRootM κ K):=by
  constructor
  · unfold chargeRootP rootP nearCharge c0;fun_prop
  · unfold chargeRootM rootM nearCharge c0;fun_prop

lemma physical_masses {κ K:ℝ} (hK:0≤K):
    V 3 K (chargeRootP κ K 0) 1=6*localMass (dimP K) ∧
    V 3 K (chargeRootM κ K 0) 1=6*localMass (dimM K):=by
  unfold chargeRootP chargeRootM nearCharge
  simp only [zero_mul,sub_zero]
  unfold localMass
  rw [(dimensions_real hK).2.2.1,(dimensions_real hK).2.2.2]
  unfold massP massM;constructor <;> ring

theorem true_plus_inner_match {κ T K:ℝ} {s:ℂ}
    (H:0<κ) (B:0<T) (S:0≤s.re) (hK:0≤K) {η:ℝ} (η0:0<η):
    ∃δ>0,∀ε (E:0<ε),ε<δ→∀(A:ε*κ≤3),∀R∈Icc 0 T,
      energy R (scaledY ε κ K (chargeRootP κ K ε) s E H A S R-refY κ (dimP K) s R)
        (scaledD ε κ K (chargeRootP κ K ε) s E H A S R-refD κ (dimP K) s R)<η:=
  actual_inner_limit H B S (roots_continuous κ K).1 (physical_masses (κ:=κ) hK).1 η0

theorem true_minus_inner_match {κ T K:ℝ} {s:ℂ}
    (H:0<κ) (B:0<T) (S:0≤s.re) (hK:0≤K) {η:ℝ} (η0:0<η):
    ∃δ>0,∀ε (E:0<ε),ε<δ→∀(A:ε*κ≤3),∀R∈Icc 0 T,
      energy R (scaledY ε κ K (chargeRootM κ K ε) s E H A S R-refY κ (dimM K) s R)
        (scaledD ε κ K (chargeRootM κ K ε) s E H A S R-refD κ (dimM K) s R)<η:=
  actual_inner_limit H B S (roots_continuous κ K).2 (physical_masses (κ:=κ) hK).2 η0

lemma component_control {R η:ℝ} {Y D:ℂ} (H:0≤R) (E:energy R Y D<η):
    normSq Y<η ∧ R*normSq D<η:=by
  unfold energy at E
  constructor <;> linarith [normSq_nonneg Y,mul_nonneg H (normSq_nonneg D)]

lemma away_slope_control {r R η:ℝ} {Y D:ℂ} (r0:0<r) (H:r≤R)
    (E:energy R Y D<η):
    normSq D<η/r:=by
  have L:= (component_control (r0.le.trans H) E).2
  apply (lt_div_iff₀ r0).mpr
  nlinarith only [L,mul_le_mul_of_nonneg_right H (normSq_nonneg D)]

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatMatch
