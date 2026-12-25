import AdS4CFT3.HydroElectricRNDyonicTensorUVFluxLimit
import AdS4CFT3.HydroElectricRNDyonicRealTensorSpectrum
import AdS4CFT3.HydroElectricRNDyonicTensorCausalRigidity
import AdS4CFT3.HydroElectricRNDyonicTensorGraph
/-!
# No homogeneous shear eigenmode anywhere in the closed retarded half-plane

Zero Dirichlet strain alone implies the necessary UV momentum limit
from the radial equation. In the open half-plane use bulk energy;
on the nonzero real-frequency edge use horizon absorption plus singular
tip uniqueness. The static point is handled independently by comparing
with its constant solution. A unit sourced mode, *if it exists*, then
fixes the entire plus/cross response without a spectral assumption.
-/
noncomputable section
open Set Filter Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open Polarizations CompactDC.SpinTwo

lemma static_unique {h n b:ℝ} {H:ℝ→ℂ} (hp:0<h) (hot:0<temperature h n b)
    (S:shell h n b 0 H) (I:ingoing h H) (UV:Tendsto H atTop (𝓝 0)):
    ∀r:ℝ,h<r→H r=0:=by
  let A:=H h
  have c:shell h n b 0 (fun _=>A):=by
    intro r _;simp [ef,differentiableAt_const,deriv_const]
  have reg:ingoing h (fun _=>A):=by
    refine ⟨continuousWithinAt_const,0,hasDerivWithinAt_const _ _ _,?_⟩
    have K:deriv (fun _:ℝ=>A)=fun _=>0:=by funext r;exact deriv_const r A
    rw [K];exact tendsto_const_nhds
  have E:=normalized_unique hp hot (by simp) S c I reg rfl
  have A0:A=0:=by
    have f:∀ᶠr in (atTop:Filter ℝ),A=H r:=by
      filter_upwards [eventually_gt_atTop h] with r hr using (E r hr).1.symm
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' f) UV
  exact fun r hr=>(E r hr).1.trans A0

theorem no_closed_mode {h n b:ℝ} {z:ℂ} (hp:0<h) (hot:0<temperature h n b) (causal:z.re≤0):
    ¬normal h n b z:=by
  rintro ⟨H,I,S,T,r,hr,hz⟩
  obtain ⟨F,_,p,_⟩:=UV.bare_limit hp S T
  rcases lt_or_eq_of_le causal with neg|axis0
  · exact hz (((no_zero_source_wave hp hot neg S I T p).1 r hr).1)
  · have A:z=axis z.im:=by apply Complex.ext <;> simp [axis,Complex.mul_re,Complex.mul_im,axis0]
    by_cases w:z.im=0
    · have z0:z=0:=by apply Complex.ext <;>simp [axis0,w]
      rw [z0] at S;exact hz (static_unique hp hot S I T r hr)
    · rw [A] at S p
      have upper:Tendsto (cut h n b z.im (fun _=>0) H) atTop (𝓝 F):=by
        have K:cut h n b z.im (fun _=>0) H=flux h n b (axis z.im) H:=by funext x;simp [cut]
        rw [K];exact p
      exact hz ((no_real_mode hp hot w S I _ F T upper r hr).1)

theorem retarded_graph {h n b:ℝ} {z F:ℂ} {ct:ℝ→ℂ} (hp:0<h) (T:0<temperature h n b) (causal:z.re≤0)
    (unit:trace h n b z 1 ct F) (source stress:ℂ × ℂ):
    twoTrace h n b z ct source stress ↔ stress=(source.1*F,source.2*F):=
  diagonal_graph (no_closed_mode hp T causal) unit source stress

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
