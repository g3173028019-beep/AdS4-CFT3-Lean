import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalScaledUV
import AdS4CFT3.HydroElectricRNFiniteKExtremalDyonicMetricGraph
/-!
# True longitudinal physical laboratory matrix with arbitrary metric source

In the common covariant electric normalization the actual
boundary Maxwell field and density divided by μ give the
lab E_x and J_x. Their true radial limits, and not merely
the algebraic Ward dictionary, agree with the full
longitudinal two-source normal matrix. This fixes the
longitudinal input of the physical Hodge inversion.
-/
noncomputable section
set_option maxHeartbeats 450000
open Set Real Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
open Polar Polar.Extremal ExtremalAxial
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

structure ActualScaledLongitudinal (F:ExtremePhysicalFamily) (s:ℂ) (R:Readout) (h x:ℂ):Prop where
  fields:∃ψ ψd v vd:ℝ→ℂ,
    let M:=metricDrivenSource F h
    let G:=electricDrivenSource F x
    let N:=F.normalFromPair s M G ψ v
    InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd∧
      CoupledUV 3 F.K F.μ s h (-I*((F.μ*F.q:ℝ):ℂ)*x) M N ψ ψd v vd∧
      ExtremeEFDirectOn F s ψ ψd v vd∧
      extremalEnergyReadout M N=longitudinalW (F.μ*F.q) R*x+longitudinalT R*h∧
      Tendsto (actualScaledLongElectric F s ψ ψd v vd) (𝓝[>](0:ℝ)) (𝓝 x)∧
      Tendsto (actualScaledLongCurrent F s ψ ψd v vd) (𝓝[>](0:ℝ))
        (𝓝 (longitudinalL s R*x+longitudinalV (F.μ*F.q) F.μ s R*h))∧
      Tendsto (actualScaledLongDensity F s ψ ψd v vd) (𝓝[>](0:ℝ))
        (𝓝 (-extremalChargeReadout F.K F.μ M N))

theorem actual_scaled_longitudinal_of_matrix (F:ExtremePhysicalFamily) {s:ℂ} {R:Readout}
    (S:0≤s.re) (s0:s≠0)
    (E:∀h z:ℂ,∀M:MetricSources,∀N:NormalCoefficients,∀ψ ψd v vd:ℝ→ℂ,
        InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd→
        CoupledUV 3 F.K F.μ s h z M N ψ ψd v vd→
        extremalEnergyReadout M N=R.energy h z∧
          extremalChargeReadout F.K F.μ M N=R.charge h z-3/(2*(F.μ:ℂ)*(F.K:ℂ))*h)
    (h x:ℂ):ActualScaledLongitudinal F s R h x:=by
  let k:=F.μ*F.q
  let M:=metricDrivenSource F h
  let G:=electricDrivenSource F x
  let z:= -I*(k:ℂ)*x
  have hk:k≠0:=mul_ne_zero F.μ0.ne' F.q0
  have k0:(k:ℂ)≠0:=ofReal_ne_zero.mpr hk
  have K0:(F.K:ℂ)≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  have Kc:(F.K:ℂ)=(k:ℂ)^2:=by change ((k^2:ℝ):ℂ)=(k:ℂ)^2;push_cast <;>rfl
  have ke:F.k=I*(k:ℂ):=by unfold ExtremePhysicalFamily.k k;push_cast;ring
  obtain ⟨ψ,ψd,v,vd,L,B,UV⟩:=F.actual_coupled_extremal S s0 M G
  rw [metric_drive_actual_h,metric_drive_actual_z] at B
  let N:=F.normalFromPair s M G ψ v
  obtain ⟨E1,E2⟩:=E h z M N ψ ψd v vd L B
  obtain ⟨J1,J2⟩:=physical_complex_longitudinal_currents k F.μ hk s R h x
  obtain ⟨X,J,Q⟩:=actual_scaled_longitudinal_UV F S s0 L B
  have X0:F.k*z/(F.K:ℂ)=x:=by
    rw [show z= -F.k*x by rw [ke];unfold z;ring]
    field_simp [K0]
    linear_combination (norm:=ring) -x*F.k_sq
  have J0: -F.k*s/(F.K:ℂ)*extremalChargeReadout F.K F.μ M N=
      longitudinalL s R*x+longitudinalV k F.μ s R*h:=by
    calc
      _ = -I*s/(k:ℂ)*extremalChargeReadout F.K F.μ M N :=by rw [ke,Kc];field_simp [k0]
      _ = -I*s/(k:ℂ)*(R.charge h z-3/(2*(F.μ:ℂ)*(F.K:ℂ))*h):=
        congrArg (fun t:ℂ=> -I*s/(k:ℂ)*t) E2
      _ = _ :=by rw [Kc];exact J2
  rw [X0] at X
  rw [J0] at J
  exact ⟨ψ,ψd,v,vd,L,B,extreme_ef_direct_on F S s0 L,E1.trans J1,X,J,Q⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
