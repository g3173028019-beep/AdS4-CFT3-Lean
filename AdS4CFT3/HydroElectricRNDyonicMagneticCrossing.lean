import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.FunProp
/-!
# Stability of the physical source/energy crossing for a range of nonzero B

At fixed total charge the dyonic metric and the ingoing pure-electric
master traces are independent of duality angle. Away from a purely
magnetic orientation divide numerator and denominator by cos²θ.
On the quotient chart the measured two-divisor map is exactly
    F_b(p)=F_0(p)+b G(p),    b=tan²θ.
The common central zero is stationary. Transversality persists for an
open range of b even when no positivity statement is available for
complex k. This is local only; no conclusion at arbitrary angles.
-/
noncomputable section
open Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
namespace MagneticCrossing
abbrev Plane:=ℂ × ℂ
def deform (f g:Plane→Plane) (b:ℂ) (p:Plane):Plane := f p+b • g p

/-- Complete source/vev normal form, including all limiting slopes and
separate pure-pole and pure-zero curves. All inverses are local. -/
structure Normal (F:Plane→Plane) (p:Plane) where
  inverse : Plane→Plane
  central : F p=0
  base : inverse 0=p
  analytic : AnalyticAt ℂ F p
  inverseAnalytic : AnalyticAt ℂ inverse 0
  leftInv : ∀ᶠi in 𝓝 p, inverse (F i)=i
  rightInv : ∀ᶠy in 𝓝 (0:Plane), F (inverse y)=y

theorem normal_of_equiv {F:Plane→Plane} {p:Plane} {d:Plane≃L[ℂ]Plane}
    (a:AnalyticAt ℂ F p) (z:F p=0) (j:HasStrictFDerivAt F (d:Plane→L[ℂ]Plane) p):
    Nonempty (Normal F p):=by
  let G:=j.localInverse F d p
  let R:=j.toOpenPartialHomeomorph F
  have b:G 0=p:=by rw [←z];exact j.localInverse_apply_image
  have src:p∈R.source:=j.mem_toOpenPartialHomeomorph_source
  have g:=R.analyticAt_symm' src (show AnalyticAt ℂ R p from a) (i:=d)
    (show fderiv ℂ R p=d from j.hasFDerivAt.fderiv)
  have gA:AnalyticAt ℂ G 0:=by rw [←z];exact g
  refine ⟨⟨G,z,b,a,gA,j.eventually_left_inverse,?_⟩⟩
  rw [←z];exact j.eventually_right_inverse

theorem nonzero_field_interval {f g:Plane→Plane} {p:Plane} {d:Plane≃L[ℂ]Plane}
    (a:AnalyticAt ℂ f p) (v:AnalyticAt ℂ g p) (f0:f p=0) (g0:g p=0)
    (j:HasStrictFDerivAt f (d:Plane→L[ℂ]Plane) p):
    ∀ᶠb:ℂ in 𝓝 0, Nonempty (Normal (deform f g b) p):=by
  let B:=fderiv ℂ g p
  have bv:HasStrictFDerivAt g B p:=v.hasStrictFDerivAt
  have cv:Continuous (fun b:ℂ=>(d:Plane→L[ℂ]Plane)+b • B):=by fun_prop
  have zero:(d:Plane→L[ℂ]Plane)+(0:ℂ) • B=d:=by ext y <;> simp
  have lim:Tendsto (fun b:ℂ=>(d:Plane→L[ℂ]Plane)+b • B) (𝓝 0) (𝓝 (d:Plane→L[ℂ]Plane)):=by
    have h: Tendsto (fun b:ℂ=>(d:Plane→L[ℂ]Plane)+b • B) (𝓝 0) (𝓝 ((d:Plane→L[ℂ]Plane)+(0:ℂ) • B)):=cv.continuousAt.tendsto
    rwa [zero] at h
  have o:(d:Plane→L[ℂ]Plane).IsInvertible:=ContinuousLinearMap.isInvertible_equiv
  filter_upwards [lim.eventually o.eventually_nhds] with b ib
  obtain ⟨l,hl⟩:=ib
  apply normal_of_equiv (d:=l)
  · exact a.fun_add (analyticAt_const.fun_smul v)
  · simp [deform,f0,g0]
  · rw [hl];exact j.fun_add (bv.const_smul b)

/-- In any of these fixed-field charts the pole and zero are not a
removable common factor: arbitrary finite ratios are realized by
different actual parameter curves through the same p. -/
theorem readout {F:Plane→Plane} {p:Plane} (G:Normal F p) (s:ℂ):
    let zeroLine:=fun z:ℂ=>G.inverse (0,z)
    let poleLine:=fun z:ℂ=>G.inverse (z,0)
    let ray:=fun z:ℂ=>G.inverse (s*z,z)
    AnalyticAt ℂ zeroLine 0 ∧ AnalyticAt ℂ poleLine 0 ∧ AnalyticAt ℂ ray 0 ∧
    zeroLine 0=p ∧ poleLine 0=p ∧ ray 0=p ∧
    (∀ᶠz in 𝓝 (0:ℂ), F (zeroLine z)=(0,z) ∧ F (poleLine z)=(z,0) ∧ F (ray z)=(s*z,z)):=by
  let zz:=fun z:ℂ=>((0:ℂ),z);let pp:=fun z:ℂ=>(z,(0:ℂ));let rr:=fun z:ℂ=>(s*z,z)
  have za:AnalyticAt ℂ zz 0:=analyticAt_const.prod analyticAt_id
  have pa:AnalyticAt ℂ pp 0:=analyticAt_id.prod analyticAt_const
  have ra:AnalyticAt ℂ rr 0:=(analyticAt_const.fun_mul analyticAt_id).prod analyticAt_id
  have z0:zz 0=0:=rfl;have p0:pp 0=0:=rfl;have r0:rr 0=0:=by simp [rr]
  have zt:=za.continuousAt.tendsto;rw [z0] at zt
  have pt:=pa.continuousAt.tendsto;rw [p0] at pt
  have rt:=ra.continuousAt.tendsto;rw [r0] at rt
  have rrA:AnalyticAt ℂ G.inverse (rr 0):=r0 ▸ G.inverseAnalytic
  refine ⟨G.inverseAnalytic.comp (f:=zz) (x:=0) za,G.inverseAnalytic.comp (f:=pp) (x:=0) pa,
    rrA.comp (f:=rr) (x:=0) ra,G.base,G.base,?_,?_⟩
  · change G.inverse (rr 0)=p;rw [r0,G.base]
  · exact (zt.eventually G.rightInv).and ((pt.eventually G.rightInv).and (rt.eventually G.rightInv))

theorem slopes_distinct {F:Plane→Plane} {p:Plane} (G:Normal F p) (a b:ℂ) (ab:a≠b):
    ∀ᶠz in 𝓝[≠] (0:ℂ),
    (F (G.inverse (a*z,z))).1/(F (G.inverse (a*z,z))).2≠
      (F (G.inverse (b*z,z))).1/(F (G.inverse (b*z,z))).2:=by
  obtain ⟨_,_,_,_,_,_,A⟩:=readout G a;obtain ⟨_,_,_,_,_,_,B⟩:=readout G b
  filter_upwards [A.filter_mono nhdsWithin_le_nhds,B.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z h k nz
  change z≠0 at nz;rw [h.2.2,k.2.2];simpa [nz] using ab

/-- No continuous completion of the response quotient exists at the
central common zero. This assertion concerns the measured ratio, not
only linear independence of its two defining functions. -/
theorem no_completion {F:Plane→Plane} {p:Plane} (G:Normal F p) {v:Plane→ℂ}
    (agree:∀ᶠq in 𝓝 p,(F q).2≠0→v q=(F q).1/(F q).2):
    ¬ContinuousAt v p:=by
  intro cv
  have value (a:ℂ):v p=a:=by
    obtain ⟨_,_,an,_,_,q0,rows⟩:=readout G a
    have tends:Tendsto (fun t:ℂ=>G.inverse (a*t,t)) (𝓝 0) (𝓝 p):=by
      simpa only [q0] using an.continuousAt.tendsto
    have punct:Tendsto (fun t:ℂ=>G.inverse (a*t,t)) (𝓝[≠] (0:ℂ)) (𝓝 p):=
      tends.mono_left nhdsWithin_le_nhds
    have along:=cv.tendsto.comp punct
    have eq:(fun t:ℂ=>v (G.inverse (a*t,t)))=ᶠ[𝓝[≠] (0:ℂ)] fun _=>a:=by
      filter_upwards [punct.eventually agree,rows.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t h r nt
      change t≠0 at nt
      rw [h (by rw [r.2.2];exact nt),r.2.2];simp [nt]
    exact tendsto_nhds_unique along (tendsto_const_nhds.congr' eq.symm)
  exact zero_ne_one ((value 0).symm.trans (value 1))

end MagneticCrossing
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
