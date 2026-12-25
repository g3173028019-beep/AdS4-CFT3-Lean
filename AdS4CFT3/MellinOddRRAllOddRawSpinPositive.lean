import AdS4CFT3.MellinOddRRAllOddHigherRawSpin
import AdS4CFT3.MellinOddRRAllOddLowSpinExact
/-!
# Strict positivity of the independently measured RR raw even spin

The original all-r finite reciprocal mixture has strictly
positive weights and a positive physical inverse for every
higher odd pole. The first two poles are the already derived
exact low rows. This proves the sign of the independently
integrated raw source at every odd pole and even spin, without
using the tree optical cut or assuming any ancestor-subtracted
primary identity.
-/
namespace AdS4CFT3.MellinOddRRAllOddRawSpinPositive
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddRRAllOddHigherRawSpin (c mix K projectedPole)
open MellinOddRRAllOddRawSpinParity (rawSpin)
open MellinOddRRAllOddBarnesCrossingKernel (aQ)
open MellinOddRRAllOddReciprocalProjector (B)
open MellinOddRRAllOddBarnesModePolynomial (C pref)
open MellinOddRRAllOddBarnesOuterHigher (T)
open MellinOddRRAllOddAbsoluteNormalization (ddFactor)
noncomputable section

theorem C_pos (u i:ℕ) (I:i∈range 4):0<C (u+2) i:=by
  have h:i≤3:=by have:=mem_range.mp I;omega
  interval_cases i <;> norm_num [C] <;> positivity

theorem T_pos (u i l:ℕ) (I:i∈range 4) (L:l∈range (u+1)):0<T u i l:=by
  have hp:0<(9/2:ℚ)-i:=by
    have J:(i:ℚ)≤3:=by exact_mod_cast (show i≤3 by have:=mem_range.mp I;omega)
    linarith
  have h:l≤u:=by have:=mem_range.mp L;omega
  unfold T
  exact mul_pos (by exact_mod_cast Nat.choose_pos h) (positive hp _)

theorem mix_pos (u i l:ℕ) (I:i∈range 4) (L:l∈range (u+1)):0 < mix u i l:=by
  unfold mix
  exact mul_pos (mul_pos (C_pos u i I) (T_pos u i l I L)) (by positivity)

theorem K_pos (u:ℕ):0<K u:=by
  have H:0<pref (u+2):=by
    unfold pref
    have R:0<2*((u+2:ℕ):ℚ)-1:=by push_cast;linarith [Nat.cast_nonneg (α:=ℚ) u]
    positivity
  have C0:0<MellinOddRRAllOddResultRational.commonQ (u+2) 0:=by
    unfold MellinOddRRAllOddResultRational.commonQ
    rw [show u+2=(u+1)+1 by omega]
    unfold MellinOddRRAllOddResultRational.half
    exact div_pos (mul_pos (positive (by norm_num:0<(1/2:ℚ)) _)
      (sq_pos_of_ne_zero (positive (by norm_num:0<(1/2:ℚ)) _).ne')) (by norm_num)
  unfold K
  exact div_pos (mul_pos C0 H) (by positivity)

theorem pole_pos (u i l J:ℕ) (I:i∈range 4) (L:l∈range (u+1)):0<projectedPole u i l J:=by
  have A:0<aQ (u+2):=by unfold aQ;positivity
  have B0:0<B (aQ (u+2)):=by unfold B aQ;push_cast;linarith [Nat.cast_nonneg (α:=ℚ) u]
  have C0:0<c u i l:=MellinOddRRAllOddHigherRawSpin.c_pos I L
  have D:0<B (aQ (u+2))-c u i l:=by
    unfold B aQ c MellinOddRRAllOddResultRational.b
    push_cast
    linarith [Nat.cast_nonneg (α:=ℚ) i,Nat.cast_nonneg (α:=ℚ) l]
  unfold projectedPole
  exact mul_pos (div_pos (sq_pos_of_ne_zero (positive A _).ne') (positive B0 _))
    (div_pos (positive D _) (positive C0 _))

theorem higher (u J:ℕ):0<rawSpin (u+2) (2*J):=by
  have P:0<ddFactor (u+2):=by
    unfold ddFactor
    exact div_pos (by norm_num) (mul_pos (by positivity) (MellinOddRRAllOddAbsoluteNormalization.p_pos _))
  rw [MellinOddRRAllOddHigherRawSpin.exact]
  apply mul_pos (mul_pos (mul_pos (by norm_num) P) (K_pos u))
  apply sum_pos
  · intro i hi
    apply sum_pos
    · intro l hl
      exact mul_pos (mix_pos u i l hi hl) (pole_pos u i l _ hi hl)
    · exact ⟨0,mem_range.mpr (by omega)⟩
  · exact ⟨0,mem_range.mpr (by decide)⟩

theorem first (l:ℕ):0<rawSpin 0 (2*l):=by
  rw [MellinOddRRAllOddLowSpinExact.raw0]
  unfold MellinOddRROddSevenTreeNormalization.shape
  have P:=positive (by norm_num:0<(7/2:ℚ)) (2*l)
  have Q:=positive (by norm_num:0<(3:ℚ)) (2*l)
  positivity

theorem second (l:ℕ):0<rawSpin 1 (2*l):=by
  rw [MellinOddRRAllOddLowSpinExact.raw1]
  apply mul_pos (first l)
  unfold MellinOddRRAllOddLowSpinExact.ratio MellinOddRRAllOddLowProjectorRatios.polynomial
  positivity

theorem strict (r l:ℕ):0<rawSpin r (2*l):=by
  cases r with
  | zero=>exact first l
  | succ r=>
    cases r with
    | zero=>exact second l
    | succ r=>exact higher r l

#print axioms higher
#print axioms strict
end
end AdS4CFT3.MellinOddRRAllOddRawSpinPositive
