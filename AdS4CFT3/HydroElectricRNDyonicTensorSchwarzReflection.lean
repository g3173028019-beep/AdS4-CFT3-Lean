import AdS4CFT3.HydroElectricRNDyonicTensorCausalExistence
/-!
# Schwarz reality of the measured charged-brane shear correlator

Complex conjugation commutes with both the real radial geometry and the
future-regular EF boundary condition in the z=iω coordinate. It therefore
takes the physical intrinsic response at z to that at conjugate z; no
microscopic time-reversal postulate or hydrodynamic truncation is used.
In particular the real-frequency dissipative part is odd on the actual
spectrum even though an individually dyonic state need not be invariant
under magnetic-field reversal.
-/
noncomputable section
open Set Filter Complex Real
open scoped Topology ComplexConjugate
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open CompactDC.SpinTwo

def reflected (H:ℝ→ℂ) (r:ℝ):ℂ:=conj (H r)
lemma reflectedD {H:ℝ→ℂ} {v:ℂ} {r:ℝ} (d:HasDerivAt H v r):
    HasDerivAt (reflected H) (conj v) r:=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r d

theorem shell_reflection {h n b:ℝ} {z:ℂ} {H:ℝ→ℂ} (S:shell h n b z H):
    shell h n b (conj z) (reflected H):=by
  intro r hr
  obtain ⟨p,q,e⟩:=S r hr
  have d:=reflectedD p.hasDerivAt
  have near:deriv (reflected H)=ᶠ[𝓝 r] reflected (deriv H):=by
    filter_upwards [Ioi_mem_nhds hr] with u x using (reflectedD (S u x).1.hasDerivAt).deriv
  have dd:=(reflectedD q.hasDerivAt).congr_of_eventuallyEq near
  refine ⟨d.differentiableAt,dd.differentiableAt,?_⟩
  rw [d.deriv,dd.deriv];unfold ef at e ⊢
  have eq:=congrArg (fun v:ℂ=>conj v) e
  simpa only [reflected,map_zero,map_add,map_sub,map_mul,map_pow,map_ofNat,Complex.conj_ofReal] using eq

theorem ingoing_reflection {h n b:ℝ} {z:ℂ} {H:ℝ→ℂ} (S:shell h n b z H) (I:ingoing h H):
    ingoing h (reflected H):=by
  obtain ⟨c,v,D,L⟩:=I
  have jet:HasDerivWithinAt (reflected H) (conj v) (Ici h) h:=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt h D
  refine ⟨jet.continuousWithinAt,conj v,jet,?_⟩
  apply (Complex.continuous_conj.continuousAt.tendsto.comp L).congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr:h<r) using (reflectedD (S r hr).1.hasDerivAt).deriv.symm

theorem intrinsic_reflection {h n b r:ℝ} {z:ℂ} {H:ℝ→ℂ} (S:shell h n b z H) (hr:h<r):
    intrinsic h n b (conj z) (reflected H) r=conj (intrinsic h n b z H r):=by
  unfold intrinsic flux;rw [(reflectedD (S r hr).1.hasDerivAt).deriv]
  simp only [reflected,map_sub,map_mul,map_pow,Complex.conj_ofReal]

theorem response_reflection {h n b:ℝ} {z s T:ℂ} (R:response h n b z s T):
    response h n b (conj z) (conj s) (conj T):=by
  obtain ⟨H,I,S,L,J⟩:=R
  refine ⟨reflected H,ingoing_reflection S I,shell_reflection S,?_,?_⟩
  · exact Complex.continuous_conj.continuousAt.tendsto.comp L
  · apply (Complex.continuous_conj.continuousAt.tendsto.comp J).congr'
    exact (eventually_gt_atTop h).mono (fun _ hr=>(intrinsic_reflection S hr).symm)

theorem physical_reality {h n b w:ℝ} {G F:ℂ} (hp:0<h) (hot:0<temperature h n b)
    (positive:response h n b (axis w) 1 G) (negative:response h n b (axis (-w)) 1 F):
    F=conj G:=by
  have eq:conj (axis w)=axis (-w):=by simp [axis]
  have R:=response_reflection positive
  rw [eq,map_one] at R
  obtain ⟨T,t⟩:=causal_solution (z:=axis (-w)) hp hot (by simp [axis,Complex.mul_re])
  exact ((t 1 F).mp negative).trans ((t 1 (conj G)).mp R).symm

theorem euclidean_real {h n b v:ℝ} {G:ℂ} (hp:0<h) (hot:0<temperature h n b)
    (side:v≤0) (P:response h n b (v:ℂ) 1 G):G.im=0:=by
  have R:=response_reflection P
  rw [Complex.conj_ofReal,map_one] at R
  obtain ⟨T,t⟩:=causal_solution (z:=(v:ℂ)) hp hot side
  have eq:=((t 1 G).mp P).trans ((t 1 (conj G)).mp R).symm
  have i:=congrArg Complex.im eq;simp only [Complex.conj_im] at i;linarith

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
