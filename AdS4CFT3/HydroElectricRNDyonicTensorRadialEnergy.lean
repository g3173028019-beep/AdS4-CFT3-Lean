import AdS4CFT3.HydroElectricRNDyonicShearIsospectral
/-!
# Direct retarded energy identity in the dyonic tensor channel

Write z=iω and Π=r²(UH′−zH). The full regular EF equation gives
Π′=zr²H′. Taking the real part of the radial derivative of
conj(zH) Π cancels the two complex cross terms:
  [Re(conj(zH) Π)]′ = Re z · r² U |H′|².
There is no tortoise change of coordinates and neither the horizon
lapse nor the boundary source is divided out.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear
open CompactDC CompactDC.SpinTwo Flow
namespace TensorEnergy

def dot (x y:ℂ):ℝ:=x.re*y.re+x.im*y.im
def energy (h n b:ℝ) (z:ℂ) (H:ℝ→ℂ) (r:ℝ):ℝ:=
  dot (z*H r) (flux h n b z H r)

lemma dot_deriv {f g:ℝ→ℂ} {df dg:ℂ} {r:ℝ}
    (F:HasDerivAt f df r) (G:HasDerivAt g dg r):
    HasDerivAt (fun x=>dot (f x) (g x)) (dot df (g r)+dot (f r) dg) r:=by
  have R:HasDerivAt (fun x=>(f x).re) df.re r:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r F
  have I:HasDerivAt (fun x=>(f x).im) df.im r:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt r F
  have T:HasDerivAt (fun x=>(g x).re) dg.re r:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r G
  have J:HasDerivAt (fun x=>(g x).im) dg.im r:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt r G
  apply ((R.fun_mul T).fun_add (I.fun_mul J)).congr_deriv
  unfold dot;ring

theorem flux_deriv {h n b r:ℝ} {z:ℂ} {H:ℝ→ℂ} (hp:0<h) (hr:h<r)
    (wave:shell h n b z H):
    HasDerivAt (flux h n b z H) (z*(r:ℂ)^2*deriv H r) r:=by
  obtain ⟨d,e,s⟩:=wave r hr
  have L:=((metric_jets (hp.trans hr) h n b).1).ofReal_comp
  have D:=((hasDerivAt_id' r).ofReal_comp.fun_pow 2).fun_mul
    ((L.fun_mul e.hasDerivAt).fun_sub (d.hasDerivAt.const_mul z))
  apply D.congr_deriv
  unfold ef at s;push_cast at s ⊢
  linear_combination (norm:=ring) s

theorem horizon_power (h:ℝ) (z H:ℂ):
    dot (z*H) (-(h:ℂ)^2*z*H)= -h^2*Complex.normSq (z*H):=by
  simp [dot,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]
  <;>ring

theorem energy_deriv {h n b r:ℝ} {z:ℂ} {H:ℝ→ℂ} (hp:0<h) (hr:h<r)
    (wave:shell h n b z H):
    HasDerivAt (energy h n b z H)
      (z.re*r^2*black h n b r*Complex.normSq (deriv H r)) r:=by
  have D:=dot_deriv ((wave r hr).1.hasDerivAt.const_mul z) (flux_deriv hp hr wave)
  apply D.congr_deriv
  simp [dot,flux,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]
  <;>ring

theorem lapse_positive {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) (hr:h<r):
    0<black h n b r:=by
  obtain ⟨C,_,_⟩:=Uplift.chart hp hr
  have P:0<CompactDC.f h n b (distance h r):=mul_pos C.1 (ell_pos hp hot ⟨C.1.le,C.2.le⟩)
  exact (actual_lapse hp (hp.trans hr) n b) ▸ mul_pos (sq_pos_of_pos (hp.trans hr)) P

theorem antitone {h n b:ℝ} {z:ℂ} {H:ℝ→ℂ} (hp:0<h) (hot:0<temperature h n b)
    (causal:z.re≤0) (wave:shell h n b z H):AntitoneOn (energy h n b z H) (Ioi h):=by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi h)
  · intro r hr;exact (energy_deriv hp hr wave).continuousAt.continuousWithinAt
  · intro r hr;exact (energy_deriv hp (interior_subset hr) wave).differentiableAt.differentiableWithinAt
  · intro r hr;rw [interior_Ioi] at hr
    rw [(energy_deriv hp hr wave).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg causal (sq_nonneg r)) (lapse_positive hp hot hr).le)
      (Complex.normSq_nonneg _)

end TensorEnergy
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear
