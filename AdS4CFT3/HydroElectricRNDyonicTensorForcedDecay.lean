import AdS4CFT3.HydroElectricRNDyonicTensorSourceSubtraction
import AdS4CFT3.HydroElectricRNDyonicTensorUVFluxLimit
/-!
# Dirichlet shear: actual convergence of the subtracted normal momentum

The black-brane forcing has absolutely integrable O(r⁻²) tail.
After subtracting the vacuum carrier, the same weighted bootstrap
as the zero-source problem closes, even when the source is nonzero.
In particular no unknown O(r⁻²) strain term may be left in the
source-subtracted field. This is a statement about a strong solution
with a boundary value, not an assumption about Fefferman–Graham jets.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV
open Flow

lemma Envelope.add_pair {F G:ℝ→ℂ} {e:ℝ} (p:Envelope F e) (q:Envelope G e):
    Envelope (fun r=>F r+G r) e:=by
  obtain ⟨K,k,B⟩:=p;obtain ⟨L,l,C⟩:=q;refine ⟨K+L,add_pos k l,?_⟩
  filter_upwards [B,C] with r b c
  simpa only [add_mul] using (norm_add_le (F r) (G r)).trans (add_le_add b c)

lemma forcing_decay (h n b:ℝ) (z source:ℂ):Envelope (forcing h n b z source) (-2):=by
  obtain ⟨M,m,B⟩:=Envelope.of_limit (scaled_forcing h n b z source)
  refine ⟨M,m,?_⟩
  filter_upwards [B,eventually_gt_atTop (0:ℝ)] with r R hr
  simp only [Real.rpow_zero,mul_one,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at R
  rw [show (-2:ℝ)= -(2:ℝ) by norm_num,Real.rpow_neg hr.le,Real.rpow_two,←div_eq_mul_inv]
  exact (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by simpa only [mul_comm (‖forcing h n b z source r‖)] using R)

theorem driven_limit {h n b:ℝ} {z source:ℂ} {H:ℝ→ℂ} (hp:0<h) (S:shell h n b z H)
    (L:Tendsto H atTop (𝓝 source)):
    let X:=subtracted z source H
    ∃A:ℂ,Tendsto (J h n b z X) atTop (𝓝 A) ∧ Envelope X (-3):=by
  let X:=subtracted z source H
  let G:=fun r:ℝ=>Jprime h n b z X r+forcing h n b z source r
  have zero:Tendsto X atTop (𝓝 0):=subtractedUV L
  have jd:∀ᶠr:ℝ in atTop,HasDerivAt (J h n b z X) (G r) r:=driven_system source hp S
  have hd:∀ᶠr:ℝ in atTop,HasDerivAt X (deriv X r) r:=
    (eventually_gt_atTop h).mono (fun r hr=>(subtractedD source hp S hr).differentiableAt.hasDerivAt)
  obtain ⟨dJ,dH⟩:=geometric_controls h n b z X
  have F:=forcing_decay h n b z source
  have dg:∀e:ℝ,-3≤e→Envelope X e→Envelope G (1+e):=by
    intro e lo B;exact (dJ e B).add_pair (F.weaken (by linarith))
  obtain ⟨_,tail⟩:=bootstrap_pair zero jd hd dg dH
  have cg:∀ᶠr:ℝ in atTop,ContinuousAt G r:=by
    filter_upwards [weightD h n b z,hd,eventually_gt_atTop (0:ℝ)] with r W dx hr
    have U:=(metric_jets hr h n b).2.ofReal_comp.continuousAt
    have c:ContinuousAt (fun r:ℝ=>(r:ℂ)) r:=Complex.continuous_ofReal.continuousAt
    exact (((c.const_mul (2*z)).mul W.continuousAt).mul dx.continuousAt).add
      ((W.continuousAt.const_mul (-(z*source))).mul (U.sub (c.const_mul 2)))
  obtain ⟨A,v⟩:=finite_primitive (by norm_num : -(3/2:ℝ)< -1) tail (jd.and cg)
  have d:Envelope (deriv X) (-4):=by simpa only [add_zero] using dH 0 (Envelope.of_limit v)
  exact ⟨A,v,by convert primitive_decay hd d (by norm_num) zero using 1 <;>norm_num⟩
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV
