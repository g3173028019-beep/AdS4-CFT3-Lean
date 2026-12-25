import AdS4CFT3.ThermalHairSchwarzStaticRealGeometry
import AdS4CFT3.ThermalHairPolarStaticPhysicalDirichletExclusion
import AdS4CFT3.ThermalHairPolarStaticBFRealScale

/-!
# No actual static Dirichlet polar mode in the warm vacuum sector

The precise high-harmonic/temperature condition 4λ+9R²≥6 makes the
scalar deformed potential strictly positive at every r>R. The
gravitational entry is (λ+2)/2, the coupling is exactly zero, and
regular horizon and physical BF source data imply zero renormalized
flux. This includes z=0, which could not be inferred solely from
the previously certified open growth-half-plane result.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore.Vacuum
open Set Filter Complex
open scoped Topology

theorem static_potential_sector {R γ lam : ℝ} (rp : 0<R) (gp : 0<γ) (lp : 0<lam)
    (warm : 6≤4*lam+9*R^2):
    (∀r>R,0<gravDeformed r (d r) (s R r) (Z R r) (p r) (b r) γ lam) ∧
    (∀r>R,(mixingR r (d r) (Z R r) (p r) (b r) γ)^2/gravDeformed r (d r) (s R r) (Z R r) (p r) (b r) γ lam<
      scalarDeformed r (d r) (s R r) (Z R r) (p r) (M r) γ lam):=by
  constructor
  · intro r h;have E:=(vacuum_static_reduces (rp.trans h).ne' (mass R) γ lam).1
    change 0<gravDeformed r 1 (vacuumSpeed (mass R) r) (vacuumRedshift (mass R) r) 0 0 γ lam
    rw [E];linarith
  · intro r h
    have E:=vacuum_static_reduces (rp.trans h).ne' (mass R) γ lam
    change (mixingR r 1 (vacuumRedshift (mass R) r) 0 0 γ)^2/
      gravDeformed r 1 (vacuumSpeed (mass R) r) (vacuumRedshift (mass R) r) 0 0 γ lam<
      scalarDeformed r 1 (vacuumSpeed (mass R) r) (vacuumRedshift (mass R) r) 0 (-(9/4)) γ lam
    rw [E.1,E.2.1,E.2.2,zero_pow (by decide : (2:ℕ)≠0),zero_div]
    exact mul_pos (by positivity) (by simpa only [BF.RealWeyl.angular,mass,mul_assoc] using BF.RealWeyl.pointwise_angular_positive rp lp h warm)

theorem no_static_vacuum_dirichlet {R γ lam μ : ℝ}
    (rp : 0<R) (hot : 1<3*R^2) (gp : 0<γ) (lp : 0<lam) (mp : 0<μ) (warm : 6≤4*lam+9*R^2)
    {u : ℝ→State} (U : Solution R (lift d) (lift (s R)) (lift (Z R)) (lift p) (lift b) (lift M) γ lam u)
    {C V : ℂ} (T : Tip R u C V) {h β : ℂ}
    (size : Tendsto (fun r=>(u r).area) atTop (𝓝 0))
    (lapse : Tendsto (fun r : ℝ=>(r:ℂ)*(u r).lapse) atTop (𝓝 h))
    (B : BFTrace (actualLog μ) actualWeight (lift (s R)) u 0 β):
    ∀r>R,(u r).lapse=0 ∧ (u r).area=0 ∧ (u r).matter=0 ∧ (u r).normal=0:=by
  have E:=actual_vacuum_energy_geometry rp hot gp
  have G:=actual_falloff R
  have J:=real_dirichlet_metric_trace mp G B size lapse
  have Q:=static_potential_sector rp gp lp warm
  exact no_static_dirichlet_mode_of_positive_deformation E lp (fun _ _=>by simp [d])
    U (actual_tip rp hot) T (actual_scale mp) actual_weight_real G J B Q.1 Q.2

#print axioms no_static_vacuum_dirichlet
end AdS4CFT3.Scalar.Thermal.Polar.StaticCore.Vacuum
