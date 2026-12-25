import AdS4CFT3.HydroElectricRNFiniteKPolarLongitudinalSpectrum
import AdS4CFT3.HydroElectricRNFiniteKPolarAnalyticResponse
/-!
# Actual causal longitudinal CFT density matrix

For both physical polar roots, the true Green function curve
is holomorphic in the retarded domain and continuous on the
undamped boundary. The established invariant energy/electric
trace map is a fixed linear combination of the two true
Robin readouts. Hence its entire two-source CFT density
matrix has actual limiting absorption, not only its poles
or formal mode derivatives.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def plusFamily (a K:ℝ) (ha:0≤a) (hot:a<3) (K0:0<K):Family:=
  ⟨a,K,rootP a K,ha,hot,K0,(roots ha K0.le).1⟩
def minusFamily (a K:ℝ) (ha:0≤a) (hot:a<3) (K0:0<K):Family:=
  ⟨a,K,rootM a K,ha,hot,K0,(roots ha K0.le).2⟩

def densityCurve {a K:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K) (ν:ℝ) (s:ℂ):Readout:=
  Longitudinal.response (a:ℂ) (K:ℂ) (ν:ℂ) (rootP a K:ℂ) (rootM a K:ℂ)
    (-(plusFamily a K ha hot K0).greenCurve s) (-(minusFamily a K ha hot K0).greenCurve s)

theorem actual_density_curve {a K:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K) (ν:ℝ) {s:ℂ}
    (S:s∈closedRight):densityCurve ha hot K0 ν s=densityResponse ha hot K0 S ν:=by
  unfold densityCurve densityResponse
  rw [(plusFamily a K ha hot K0).actual_green S,(minusFamily a K ha hot K0).actual_green S]
  simp only [response,neg_neg]
  rfl

theorem density_entries_hol {a K:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K) (ν:ℝ):
    DifferentiableOn ℂ (fun s=>(densityCurve ha hot K0 ν s).energyMetric) openRight ∧
    DifferentiableOn ℂ (fun s=>(densityCurve ha hot K0 ν s).energyElectric) openRight ∧
    DifferentiableOn ℂ (fun s=>(densityCurve ha hot K0 ν s).densityMetric) openRight ∧
    DifferentiableOn ℂ (fun s=>(densityCurve ha hot K0 ν s).densityElectric) openRight:=by
  have P:= (plusFamily a K ha hot K0).true_green_holomorphic.neg
  have M:= (minusFamily a K ha hot K0).true_green_holomorphic.neg
  unfold densityCurve Longitudinal.response
  exact ⟨((P.const_mul _).sub (M.const_mul _)).const_mul _,
    (P.sub M).const_mul _,
    ((M.sub P).const_mul _).const_add _,
    ((M.const_mul _).sub (P.const_mul _)).div_const _⟩

theorem density_entries_closed {a K:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K) (ν:ℝ):
    ContinuousOn (fun s=>(densityCurve ha hot K0 ν s).energyMetric) closedRight ∧
    ContinuousOn (fun s=>(densityCurve ha hot K0 ν s).energyElectric) closedRight ∧
    ContinuousOn (fun s=>(densityCurve ha hot K0 ν s).densityMetric) closedRight ∧
    ContinuousOn (fun s=>(densityCurve ha hot K0 ν s).densityElectric) closedRight:=by
  have P:= (plusFamily a K ha hot K0).true_green_closed.neg
  have M:= (minusFamily a K ha hot K0).true_green_closed.neg
  unfold densityCurve Longitudinal.response
  exact ⟨((P.const_mul _).sub (M.const_mul _)).const_mul _,
    (P.sub M).const_mul _,
    ((M.sub P).const_mul _).const_add _,
    ((M.const_mul _).sub (P.const_mul _)).div_const _⟩

theorem density_response_hol {a K:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K) (ν:ℝ) (h z:ℂ):
    DifferentiableOn ℂ (fun s=>(densityCurve ha hot K0 ν s).energy h z) openRight ∧
    DifferentiableOn ℂ (fun s=>(densityCurve ha hot K0 ν s).charge h z) openRight:=by
  obtain ⟨a,b,c,d⟩:=density_entries_hol ha hot K0 ν
  exact ⟨(a.mul_const h).add (b.mul_const z),(c.mul_const h).add (d.mul_const z)⟩

theorem density_response_closed {a K:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K) (ν:ℝ) (h z:ℂ):
    ContinuousOn (fun s=>(densityCurve ha hot K0 ν s).energy h z) closedRight ∧
    ContinuousOn (fun s=>(densityCurve ha hot K0 ν s).charge h z) closedRight:=by
  obtain ⟨a,b,c,d⟩:=density_entries_closed ha hot K0 ν
  exact ⟨(a.mul_const h).add (b.mul_const z),(c.mul_const h).add (d.mul_const z)⟩

theorem longitudinal_limiting_absorption {a K:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (ν ω:ℝ) (h z:ℂ):
    Tendsto (fun ε:ℝ=>(densityCurve ha hot K0 ν (realAxis ω+(ε:ℂ))).energy h z)
      (𝓝[>](0:ℝ)) (𝓝 ((densityResponse ha hot K0 (realAxis_mem ω) ν).energy h z)) ∧
    Tendsto (fun ε:ℝ=>(densityCurve ha hot K0 ν (realAxis ω+(ε:ℂ))).charge h z)
      (𝓝[>](0:ℝ)) (𝓝 ((densityResponse ha hot K0 (realAxis_mem ω) ν).charge h z)):=by
  rw [←actual_density_curve ha hot K0 ν (realAxis_mem ω)]
  have E:Tendsto (fun ε:ℝ=>realAxis ω+(ε:ℂ)) (𝓝[>](0:ℝ))
    (𝓝[closedRight](realAxis ω)):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have q:=Complex.continuous_ofReal.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
      simpa only [Complex.ofReal_zero,add_zero] using q.const_add (realAxis ω)
    · filter_upwards [self_mem_nhdsWithin] with ε (E:0<ε)
      show 0≤(realAxis ω+(ε:ℂ)).re
      simpa [realAxis,Complex.mul_re,Complex.add_re] using E.le
  have C:=density_response_closed ha hot K0 ν h z
  exact ⟨(C.1 _ (realAxis_mem ω)).tendsto.comp E,(C.2 _ (realAxis_mem ω)).tendsto.comp E⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
