import AdS4CFT3.HydroElectricRNDyonicTensorCausalRigidity
import AdS4CFT3.HydroElectricRNDyonicTensorGraph
/-!
# No Hall mixing in the causal, fully dynamical shear response

Superpose two actual solutions with the same source and the same
counterterm. Their difference has zero UV source and finite bare
momentum, precisely the endpoint class of the EF energy estimate.
Thus a unit solution, if given, determines every two-polarization
source/response pair. In contrast to the general-frequency graph this
statement makes no separate spectral/no-normal-mode assumption.
-/
noncomputable section
open Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear
open Polarizations
namespace TensorEnergy

theorem causal_zero {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b)
    {z F:ℂ} (causal:z.re<0) (trace0:trace h n b z 0 (fun _=>0) F):F=0:=by
  obtain ⟨H,I,S,U,G⟩:=trace0
  have J:Tendsto (flux h n b z H) atTop (𝓝 F):=by simpa only [sub_zero] using G
  exact (no_zero_source_wave hp hot causal S I U J).2

theorem causal_unique {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b)
    {z s F G:ℂ} (causal:z.re<0) {C:ℝ→ℂ} (p:trace h n b z s C F)
    (q:trace h n b z s C G):F=G:=by
  have W:=trace_mix 1 (-1) p q
  have X:(mix 1 (-1) C C)=fun _=>(0:ℂ):=by funext r;simp [mix]
  rw [X] at W
  have g:trace h n b z 0 (fun _=>0) (F-G):=by simpa [sub_eq_add_neg] using W
  exact sub_eq_zero.mp (causal_zero hp hot causal g)

theorem causal_graph {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) {z F:ℂ}
    (causal:z.re<0) {C:ℝ→ℂ} (unit:trace h n b z 1 C F) (a q:ℂ × ℂ):
    twoTrace h n b z C a q ↔ q=(a.1*F,a.2*F):=by
  have p:trace h n b z a.1 (fun r=>a.1*C r) (a.1*F):=by
    simpa only [mul_one] using scaled a.1 unit
  have c:trace h n b z a.2 (fun r=>a.2*C r) (a.2*F):=by
    simpa only [mul_one] using scaled a.2 unit
  constructor
  · rintro ⟨j,k⟩
    exact Prod.ext (causal_unique hp hot causal j p) (causal_unique hp hot causal k c)
  · rintro rfl;exact ⟨p,c⟩

/-- The reference may be the purely electric brane at matched charge norm,
even if the actual state is purely magnetic. Only existence of one scalar
unit solution at the electric representative enters the result. -/
theorem from_reference {h n b m g:ℝ} (hp:0<h) (hot:0<temperature h n b)
    (circle:m^2+g^2=n^2+b^2) {z F:ℂ} (causal:z.re<0) {C:ℝ→ℂ}
    (U:trace h m g z 1 C F) (a q:ℂ × ℂ):
    twoTrace h n b z C a q ↔ q=(a.1*F,a.2*F):=
  causal_graph hp hot causal ((same_observations circle h z 1 F C).mp U) a q

end TensorEnergy
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear
