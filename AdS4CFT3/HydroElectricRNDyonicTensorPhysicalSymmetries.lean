import AdS4CFT3.HydroElectricRNDyonicTensorHolomorphicStress
import AdS4CFT3.HydroElectricRNDyonicTensorScaleGraph
import AdS4CFT3.HydroElectricRNDyonicTensorSchwarzReflection
import AdS4CFT3.HydroElectricRNDyonicTensorPhysicalKubo
/-!
# Exact symmetries of the full analytic dyonic shear Green function

The equal-total-charge transfer holds for the unique physical response,
not just the differential equations. Scaling all boundary energies by
a sends (h,n,B,z) to (ah,a²n,a²B,az), hence stress scales with weight
three, including its finite source conversion. Static response in this
subtracted shear scheme vanishes identically; Euclidean values are real.
-/
noncomputable section
open Set Filter Complex Real
open scoped Topology ComplexConjugate
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open CompactDC.SpinTwo

theorem unit_green {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) {z:ℂ} (side:z.re≤0):
    response h n b z 1 (green hp hot z):=(green_is_response hp hot side 1 _).mpr (one_mul _).symm

theorem charge_orbit {h n b n' b':ℝ} (hp:0<h) (hot:0<temperature h n b) (hot':0<temperature h n' b')
    (circle:n^2+b^2=n'^2+b'^2) {z:ℂ} (side:z.re≤0):
    green hp hot' z=green hp hot z:=by
  have P:=(equivalent_readout hp).mp (unit_green hp hot side)
  have Q:=(same_observations circle h z 1 (green hp hot z-z^3*1) _).mp P
  have out:=(green_is_response hp hot' side 1 (green hp hot z)).mp ((equivalent_readout hp).mpr Q)
  simpa only [one_mul] using out.symm

theorem weight_three {a h n b:ℝ} (ap:0<a) (hp:0<h) (hot:0<temperature h n b)
    {z:ℂ} (side:z.re≤0):
    let P:=mul_pos ap hp
    let T:0<temperature (a*h) (a^2*n) (a^2*b):=(Scale.thermodynamics ap.ne' hp.ne' n b).1.symm ▸ mul_pos ap hot
    green P T ((a:ℂ)*z)=(a:ℂ)^3*green hp hot z:=by
  dsimp only;let W:=(a:ℂ)*z
  have causal:W.re≤0:=by dsimp [W];simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero];exact mul_nonpos_of_nonneg_of_nonpos ap.le side
  have P:=Scale.measured_scale ap hp ((equivalent_readout hp).mp (unit_green hp hot side))
  have C:Scale.ctr a (fun r:ℝ=>z^2*1*r)=(fun r:ℝ=>W^2*1*r):=by
    funext r;unfold Scale.ctr;dsimp only [W];push_cast;field_simp [Complex.ofReal_ne_zero.mpr ap.ne'] <;>ring
  have V:(a:ℂ)^3*(green hp hot z-z^3*1)=(a:ℂ)^3*green hp hot z-W^3*1:=by dsimp [W];ring
  rw [C,V] at P
  have T:0<temperature (a*h) (a^2*n) (a^2*b):=by rw [(Scale.thermodynamics ap.ne' hp.ne' n b).1];exact mul_pos ap hot
  have out:=(green_is_response (mul_pos ap hp) T causal 1 _).mp ((equivalent_readout (mul_pos ap hp)).mpr P)
  simpa only [one_mul] using out.symm

theorem green_static {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b):green hp hot 0=0:=by
  have F:shell h n b 0 (fun _=>1):=by intro r _;simp [ef,differentiableAt_const,deriv_const]
  have I:ingoing h (fun _=>1):=by
    refine ⟨continuousWithinAt_const,0,hasDerivWithinAt_const _ _ _,?_⟩
    have d:deriv (fun _:ℝ=>(1:ℂ))=fun _=>0:=by funext t;exact deriv_const t 1
    rw [d];exact tendsto_const_nhds
  have P:response h n b 0 1 0:=by
    refine ⟨fun _=>1,I,F,tendsto_const_nhds,?_⟩
    have v:intrinsic h n b 0 (fun _=>1)=fun _=>0:=by funext r;simp [intrinsic,flux,deriv_const]
    rw [v];exact tendsto_const_nhds
  simpa only [one_mul] using ((green_is_response hp hot (by simp) 1 0).mp P).symm

theorem named_spectral_weight {h n b ω:ℝ} (hp:0<h) (hot:0<temperature h n b) (w:ω≠0):
    0< -(green hp hot (axis ω)).im/ω ∧
      ∃H:ℝ→ℂ,ingoing h H ∧shell h n b (axis ω) H ∧Tendsto H atTop (𝓝 1) ∧
        Tendsto (intrinsic h n b (axis ω) H) atTop (𝓝 (green hp hot (axis ω))) ∧
        -(green hp hot (axis ω)).im/ω=h^2*Complex.normSq (H h):=by
  obtain ⟨G,g,e,W⟩:=physical_spectral_weight hp hot w
  have id:=((g 1 _).mp (unit_green hp hot (causal_axis ω)))
  rw [one_mul] at id;rw [id];exact ⟨e,W⟩

theorem named_kubo {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b):
    Tendsto (fun w:ℝ=> -(green hp hot (axis w)).im/w) (𝓝[≠]0) (𝓝 (h^2)):=by
  obtain ⟨G,g,L⟩:=stress_kubo hp hot
  apply L.congr'
  exact Eventually.of_forall (fun w=>by
    have id:green hp hot (axis w)=G w:=by simpa only [one_mul] using (g w 1 _).mp (unit_green hp hot (causal_axis w))
    change -(G w).im/w= -(green hp hot (axis w)).im/w
    rw [id])

theorem named_reality {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (w:ℝ):
    green hp hot (axis (-w))=conj (green hp hot (axis w)):=
  physical_reality hp hot (unit_green hp hot (causal_axis w)) (unit_green hp hot (causal_axis (-w)))

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
