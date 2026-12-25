import AdS4CFT3.MellinOddKKRadialSuccessorWeightRatioClosedProduct
import AdS4CFT3.MellinOddKKPrimaryFourLegFactor
/-!
# Explicit short rational coefficient of the repeated physical radial shift

The finite product was already evaluated exactly. Cancel only the
common positive rising half-spin ladder. This exposes the exact
J-dependent numerator and denominator for each actual weighted
regular shell, with no growing-spin relative-head factor or
numerically fitted coefficient.
-/
namespace AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
noncomputable section

def closedCoefficient (A:ℚ) (J s:ℕ):ℚ:=
    (-1:ℚ)^s*(J.descFactorial (2*s):ℚ)*poch (A-1/2) s*poch (A+J-s+1/2) s/
      ((s.factorial:ℚ)*poch A s*poch ((J:ℚ)-s+1/2) s*poch (A+J-s) s)

theorem coefficient_cancel (u P n X a V b:ℚ)
    (hP:P≠0) (hn:n≠0) (ha:a≠0) (hV:V≠0) (hb:b≠0):
    u*P/n*(X/(a*(P*V)*b))=u*X/(n*a*V*b):=by
  field_simp [hP,hn,ha,hV,hb] <;> ring

theorem iterCoefficient_closed {A:ℚ} (HA:1/2<A) (J s:ℕ)
    (HJ:2*s≤J):iterCoefficient A J s=closedCoefficient A J s:=by
  have J0:2*(s:ℚ)≤J:=by exact_mod_cast HJ
  have AP:0<A:=by linarith
  have BP:0<(J:ℚ)-2*(s:ℚ)+1/2:=by linarith
  have CP:0<(J:ℚ)-s+1/2:=by linarith [Nat.cast_nonneg (α:=ℚ) s]
  have DP:0<A+(J:ℚ)-s:=by linarith [Nat.cast_nonneg (α:=ℚ) s]
  have E:poch ((J:ℚ)-2*(s:ℚ)+1/2) (2*s)=
      poch ((J:ℚ)-2*(s:ℚ)+1/2) s*poch ((J:ℚ)-s+1/2) s:=by
    rw [show 2*s=s+s by omega,append,
      show (J:ℚ)-2*(s:ℚ)+1/2+s=J-s+1/2 by ring]
  unfold iterCoefficient
  rw [successor_product_closed A J s HJ]
  unfold closedProduct closedCoefficient
  rw [E]
  have F:((s.factorial:ℚ))≠0:=by exact_mod_cast Nat.factorial_ne_zero s
  have C:=coefficient_cancel ((-1:ℚ)^s) (poch ((J:ℚ)-2*(s:ℚ)+1/2) s)
    (s.factorial:ℚ)
    ((J.descFactorial (2*s):ℚ)*poch (A-1/2) s*poch (A+J-s+1/2) s)
    (poch A s) (poch ((J:ℚ)-s+1/2) s) (poch (A+J-s) s)
    (positive BP _).ne' F (positive AP _).ne' (positive CP _).ne' (positive DP _).ne'
  exact C.trans (by ring)

theorem weighted_regular_closed {A:ℚ} (HA:1/2<A) (J d s L:ℕ)
    (D:s≤d) (Hreg:2*d≤J):
    weighted A J d s L=
      closedCoefficient A J s*weighted (A+s) (J-2*s) (d-s) 0 L:=by
  rw [weighted_regular_iterate HA J d s L D Hreg,
    iterCoefficient_closed HA J s (by omega)]

-- Direct kernel check of these new short exact identities.
end
end AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
