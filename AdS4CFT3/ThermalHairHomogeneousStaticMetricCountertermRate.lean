import AdS4CFT3.ThermalHairHomogeneousActualEFBoundaryMetric

/-!
# The actual blackening coefficient has the required curvature-rate UV bound

The true compactified finite-hair geometry gives the transverse
bound |S/r²−D|≤C/r² and D→1. Therefore the actual areal
blackening F=S/D obeys |F/r²−1|≤2C/r², including on backgrounds
with nonzero BF logarithmic scalar source. This is the physical
metric input ensuring all finite-radius cross-counterterm
drift terms vanish in the static thermal-charge mass variation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def scaledActualBlackening (P:PhysicalWeylProblem) (r:ℝ):ℝ:=
  P.s r/P.d r/r^2

theorem actual_static_blackening_curvature_rate {P:PhysicalWeylProblem}
    (B:WeylBackground P):
    ∃C a:ℝ,0≤C∧max P.R 1<a∧∀r≥a,‖scaledActualBlackening P r-1‖≤C/r^2:=by
  have D:Tendsto P.d atTop (𝓝 1):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 0
  obtain ⟨C,Cp,E,_⟩:=B.exterior.transverse
  have Q:∀ᶠ r in atTop,|P.s r/r^2-P.d r|≤C*(r⁻¹)^2:=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData] using E
  obtain ⟨a,A⟩:=eventually_atTop.mp ((Q.and (D.eventually
    (Ioi_mem_nhds (by norm_num:(1/2:ℝ)<1)))).and (eventually_gt_atTop (max P.R 1)))
  refine ⟨2*C,a,by linarith,(A a le_rfl).2,?_⟩
  intro r hr
  obtain ⟨⟨q,d⟩,rr⟩:=A r hr
  have rp:=zero_lt_one.trans ((le_max_right P.R 1).trans_lt rr)
  have dp:0<P.d r:=(by norm_num:(0:ℝ)<1/2).trans d
  have Eq:scaledActualBlackening P r-1=(P.s r/r^2-P.d r)/P.d r:=by
    unfold scaledActualBlackening
    field_simp [dp.ne',rp.ne'] <;> ring
  rw [Eq,Real.norm_eq_abs,abs_div,abs_of_pos dp]
  apply (div_le_iff₀ dp).mpr
  calc
    _ ≤ C*(r⁻¹)^2:=q
    _ = C/r^2:=by ring
    _ ≤ 2*C/r^2*P.d r:=by
      have Cp':0≤C/r^2:=by positivity
      calc
        _ = 1*(C/r^2):=by ring
        _ ≤ (2*P.d r)*(C/r^2):=mul_le_mul_of_nonneg_right (by linarith) Cp'
        _ = _:=by ring

#print axioms actual_static_blackening_curvature_rate
end AdS4CFT3.Scalar.Thermal.Homogeneous
