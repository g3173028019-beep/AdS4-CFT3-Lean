import AdS4CFT3.HydroElectricRNDyonicShearIsospectral
/-!
# Linear superposition for the actual dyonic shear boundary graph

We work with twice differentiable exterior waves, a finite C¹ ingoing
limit at the horizon, the actual EF flux and the source-dependent UV
subtraction. Superposition holds as an identity of the boundary graph,
including at a normal mode; functional uniqueness is separate.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear
open CompactDC.SpinTwo
namespace Polarizations

def mix (a b:ℂ) (P Q:ℝ→ℂ) (r:ℝ):ℂ:=a*P r+b*Q r

lemma first {a b:ℂ} {P Q:ℝ→ℂ} {r:ℝ} (p:DifferentiableAt ℝ P r) (q:DifferentiableAt ℝ Q r):
    HasDerivAt (mix a b P Q) (mix a b (deriv P) (deriv Q) r) r:=
  (p.hasDerivAt.const_mul a).fun_add (q.hasDerivAt.const_mul b)

theorem shell_mix {h n b:ℝ} {z a c:ℂ} {P Q:ℝ→ℂ}
    (p:shell h n b z P) (q:shell h n b z Q):shell h n b z (mix a c P Q):=by
  intro r hr
  obtain ⟨p₁,p₂,E⟩:=p r hr
  obtain ⟨q₁,q₂,F⟩:=q r hr
  have D:=first (a:=a) (b:=c) p₁ q₁
  have D₂:HasDerivAt (deriv (mix a c P Q))
      (mix a c (deriv (deriv P)) (deriv (deriv Q)) r) r:=by
    apply (first (a:=a) (b:=c) p₂ q₂).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with y hy
    exact (first (a:=a) (b:=c) (p y hy).1 (q y hy).1).deriv
  refine ⟨D.differentiableAt,D₂.differentiableAt,?_⟩
  rw [D.deriv,D₂.deriv]
  unfold ef at E F ⊢;unfold mix
  linear_combination (norm:=ring) a*E+c*F

theorem regular_mix {h n b:ℝ} {z a c:ℂ} {P Q:ℝ→ℂ}
    (p:shell h n b z P) (q:shell h n b z Q) (ph:ingoing h P) (qh:ingoing h Q):
    ingoing h (mix a c P Q):=by
  obtain ⟨_,u,pu,pl⟩:=ph;obtain ⟨_,v,qv,ql⟩:=qh
  have H:HasDerivWithinAt (mix a c P Q) (a*u+c*v) (Ici h) h:=
    (pu.const_mul a).fun_add (qv.const_mul c)
  refine ⟨H.continuousWithinAt,a*u+c*v,H,?_⟩
  apply ((tendsto_const_nhds.mul pl).add (tendsto_const_nhds.mul ql)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (first (a:=a) (b:=c) (p r hr).1 (q r hr).1).deriv.symm

theorem flux_mix {h n b r:ℝ} {z a c:ℂ} {P Q:ℝ→ℂ}
    (p:shell h n b z P) (q:shell h n b z Q) (hr:h<r):
    flux h n b z (mix a c P Q) r=mix a c (flux h n b z P) (flux h n b z Q) r:=by
  unfold flux;rw [(first (a:=a) (b:=c) (p r hr).1 (q r hr).1).deriv]
  unfold mix;ring

/-- The counterterm is superposed with the sources, not held fixed as an
independent physical strain. This matters at a nonzero frequency. -/
theorem trace_mix {h n b:ℝ} {z S T F G:ℂ} {C E:ℝ→ℂ} (a c:ℂ)
    (p:trace h n b z S C F) (q:trace h n b z T E G):
    trace h n b z (a*S+c*T) (mix a c C E) (a*F+c*G):=by
  obtain ⟨P,ph,ps,pu,pf⟩:=p;obtain ⟨Q,qh,qs,qu,qf⟩:=q
  refine ⟨mix a c P Q,regular_mix ps qs ph qh,shell_mix ps qs,?_,?_⟩
  · exact (tendsto_const_nhds.mul pu).add (tendsto_const_nhds.mul qu)
  · apply ((tendsto_const_nhds.mul pf).add (tendsto_const_nhds.mul qf)).congr'
    filter_upwards [eventually_gt_atTop h] with r hr
    rw [flux_mix ps qs hr];unfold mix;ring

/-- Away from actual normal modes, zero boundary strain and zero counterterm
admit no nonzero stress readout, even when time-reversal is broken. -/
theorem zero_source {h n b:ℝ} {z F:ℂ} (reg:¬normal h n b z)
    (q:trace h n b z 0 (fun _=>0) F):F=0:=by
  obtain ⟨Q,I,D,S,R⟩:=q
  have Z:∀r:ℝ,h<r→Q r=0:=by
    intro r hr;by_contra neq;exact reg ⟨Q,I,D,S,r,hr,neq⟩
  have E:∀ᶠr in (atTop:Filter ℝ),flux h n b z Q r-0=(0:ℂ):=by
    filter_upwards [eventually_gt_atTop h] with r hr
    have d:HasDerivAt Q 0 r:=by
      apply (hasDerivAt_const r (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hr] with y hy using Z y hy
    simp [flux,d.deriv,Z r hr]
  exact tendsto_nhds_unique R (tendsto_const_nhds.congr' (E.mono (fun _ h=>h.symm)))

end Polarizations
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear
