import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSpecialNormalized
/-!
# Holomorphic unit-horizon polar UV source and value

The same regular polar fields off the algebraically special
point are normalized by their actual horizon value s+b. If that
point belongs to the half-strip, the exact common zero and the
analytic divided difference give the holomorphic scalar readouts
at it. If it lies outside, ordinary division suffices.
-/
noncomputable section
set_option maxHeartbeats 165000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux

def divideSpecial (b:ℂ) (f:ℂ→ℂ) (s:ℂ):ℂ:=
  if s= -b then deriv f s else f s/(s+b)

lemma divide_special_eq_dslope {b:ℂ} {f:ℂ→ℂ} (Z:f (-b)=0):
    divideSpecial b f=dslope f (-b):=by
  funext s
  by_cases E:s= -b
  · subst s
    simp [divideSpecial]
  · rw [divideSpecial,if_neg E,dslope_of_ne _ E,slope_def_module,Z,sub_zero,sub_neg_eq_add]
    change f s/(s+b)=(s+b)⁻¹*f s
    rw [div_eq_mul_inv,mul_comm]

lemma divide_special_analytic {b:ℂ} {f:ℂ→ℂ} {s:ℂ}
    (A:AnalyticAt ℂ f s) (Z:s= -b→f s=0):
    AnalyticAt ℂ (divideSpecial b f) s:=by
  by_cases E:s= -b
  · have G:f (-b)=0:=E ▸ Z E
    rw [divide_special_eq_dslope G]
    exact A.dslope _
  · apply (A.div (analyticAt_id.add analyticAt_const) (by
      intro H;exact E (eq_neg_of_add_eq_zero_left H))).congr
    filter_upwards [isOpen_ne.mem_nhds E] with z H
    simp only [divideSpecial,if_neg H,Pi.div_apply,Pi.add_apply,id_eq]

def normalizedPolarSource (a K c:ℝ) (ha:0≤a) (hot:a<3):ℂ→ℂ:=
  divideSpecial (b K c:ℂ) (incomingGlobalPolarSource a K c ha hot)
def normalizedPolarValue (a K c:ℝ) (ha:0≤a) (hot:a<3):ℂ→ℂ:=
  divideSpecial (b K c:ℂ) (incomingGlobalPolarValue a K c ha hot)
def normalizedPolarResponse (a K c:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  -normalizedPolarValue a K c ha hot s/normalizedPolarSource a K c ha hot s

theorem normalized_polar_analytic {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c):
    AnalyticOnNhd ℂ (normalizedPolarSource a K c ha.le hot) (incomingOpenHalfStrip a)∧
      AnalyticOnNhd ℂ (normalizedPolarValue a K c ha.le hot) (incomingOpenHalfStrip a):=by
  obtain ⟨U,V⟩:=incoming_global_polar_analytic (K:=K) (c:=c) ha.le hot
  constructor
  · intro s S
    apply divide_special_analytic (U s S)
    intro E
    subst s
    exact (incoming_special_cancellation ha hot K0 Rt S).1
  · intro s S
    apply divide_special_analytic (V s S)
    intro E
    subst s
    exact (incoming_special_cancellation ha hot K0 Rt S).2

lemma normalized_polar_offpoint_values {a K c:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ}
    (N:s≠ -(b K c:ℂ)):
    normalizedPolarSource a K c ha hot s=(s+(b K c:ℂ))⁻¹*incomingGlobalPolarSource a K c ha hot s∧
      normalizedPolarValue a K c ha hot s=(s+(b K c:ℂ))⁻¹*incomingGlobalPolarValue a K c ha hot s:=by
  unfold normalizedPolarSource normalizedPolarValue divideSpecial
  rw [if_neg N,if_neg N,div_eq_mul_inv,div_eq_mul_inv]
  exact ⟨mul_comm _ _,mul_comm _ _⟩

theorem normalized_polar_response_offpoint {a K c:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ}
    (N:s≠ -(b K c:ℂ)):
    normalizedPolarResponse a K c ha hot s=incomingGlobalPolarResponse a K c ha hot s:=by
  obtain ⟨U,V⟩:=normalized_polar_offpoint_values (K:=K) (c:=c) ha hot N
  have G:s+(b K c:ℂ)≠0:=by intro E;exact N (eq_neg_of_add_eq_zero_left E)
  unfold normalizedPolarResponse incomingGlobalPolarResponse
  rw [U,V,←mul_neg,mul_div_mul_left _ _ (inv_ne_zero G)]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
