import AdS4CFT3.HydroElectricRNDyonicCollisionJacobian
/-!
# Dyonic energy pole-skipping at all nonexceptional charge orientations

This local theorem uses the actual RN trace coordinates, not four
unrelated meromorphic responses. A single complex scalar tests a given
magnetic/electric charge ratio. The dynamical inputs to the implication
are the holomorphic ingoing radial traces, the nonzero antisymmetric
Robin trace and the known pure-electric crossing. The angle is not
required to be small. The exceptional orientation remains undecided.
-/
noncomputable section
open Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
namespace Orientation
open MagneticCrossing Collision

structure Chart where
  η : Plane→ℂ
  A : Plane→ℂ
  B : Plane→ℂ
  D : Plane→ℂ
  F : Plane→ℂ
  K : Plane→ℂ
  UX : Plane→ℂ
  C : ℂ

def Chart.x (g:Chart) (p:Plane):Traces:=⟨g.η p,g.A p,g.B p,g.D p,g.F p⟩

def Chart.base (g:Chart) (p:Plane):Plane:=
  (g.K p/6*(g.C*dif (g.x p)+av (g.x p)), src (g.x p))

def Chart.dyonic (g:Chart) (b m:ℂ) (p:Plane):Plane:=
  (b*(g.base p).1+m*g.UX p*(g.K p/6*normV (g.x p)),
   b*(g.base p).2+m*g.UX p*(av (g.x p)-g.C*dif (g.x p)))

structure Regular (g:Chart) (p:Plane):Prop where
  eta : AnalyticAt ℂ g.η p
  a : AnalyticAt ℂ g.A p
  b : AnalyticAt ℂ g.B p
  d : AnalyticAt ℂ g.D p
  f : AnalyticAt ℂ g.F p
  k : AnalyticAt ℂ g.K p
  admittance : AnalyticAt ℂ g.UX p
  eta0 : g.η p=0
  a0 : g.A p=0
  d0 : g.D p=0
  nonzeroRobinOdd : g.F p≠0
  nonzeroMomentum : g.K p≠0

theorem Regular.analytic {g:Chart} {p:Plane} (h:Regular g p) (b m:ℂ):
    AnalyticAt ℂ (g.dyonic b m) p:=by
  have dd:AnalyticAt ℂ (fun i=>src (g.x i)) p:=(h.d.pow 2).fun_sub (h.eta.fun_mul (h.f.pow 2))
  have avv:AnalyticAt ℂ (fun i=>av (g.x i)) p:=
    (h.a.fun_mul h.d).fun_sub ((h.eta.fun_mul h.b).fun_mul h.f)
  have difv:AnalyticAt ℂ (fun i=>dif (g.x i)) p:=(h.b.fun_mul h.d).fun_sub (h.a.fun_mul h.f)
  have norm:AnalyticAt ℂ (fun i=>normV (g.x i)) p:=(h.a.pow 2).fun_sub (h.eta.fun_mul (h.b.pow 2))
  have k:AnalyticAt ℂ (fun i=>g.K i/6) p:=h.k.fun_div analyticAt_const (by norm_num)
  have nn:=k.fun_mul ((analyticAt_const (v:=g.C)).fun_mul difv |>.fun_add avv)
  have mix:=analyticAt_const (v:=m) |>.fun_mul h.admittance
  exact ((analyticAt_const.fun_mul nn).fun_add (mix.fun_mul (k.fun_mul norm))).prod
    ((analyticAt_const.fun_mul dd).fun_add (mix.fun_mul (avv.fun_sub (analyticAt_const.fun_mul difv))))

theorem Regular.zero {g:Chart} {p:Plane} (h:Regular g p) (b m:ℂ):g.dyonic b m p=0:=by
  apply Prod.ext <;> simp [Chart.dyonic,Chart.base,Chart.x,av,dif,src,normV,h.a0,h.d0,h.eta0]

theorem generic_field {g:Chart} {p:Plane} (h:Regular g p)
    {d:Plane≃L[ℂ]Plane} (base:HasStrictFDerivAt g.base (d:Plane→L[ℂ]Plane) p)
    (b m:ℂ) (ok:b+m*g.UX p*(g.B p/g.F p)≠0):
    Nonempty (Normal (g.dyonic b m) p):=by
  have A:=h.analytic b m
  let M:=matrix b (m*g.UX p) (g.K p) (g.B p/g.F p)
  have M0:M.IsInvertible:=nonsingular h.nonzeroMomentum ok
  obtain ⟨L,l⟩:=M0
  have j:fderiv ℂ (g.dyonic b m) p=M.comp (d:Plane→L[ℂ]Plane):=by
    apply ContinuousLinearMap.ext;intro v
    let ray:=fun z:ℂ=>p+z • v
    have r0:ray 0=p:=by simp [ray]
    have rd:HasDerivAt ray v 0:=by
      apply (((hasDerivAt_id' (0:ℂ)).smul_const v).const_add p).congr_deriv
      simp
    have pull {f:Plane→ℂ} (hf:AnalyticAt ℂ f p):
        HasDerivAt (fun z=>f (ray z)) (fderiv ℂ f p v) 0:=by
      have h':HasFDerivAt f (fderiv ℂ f p) (ray 0):=r0 ▸ hf.differentiableAt.hasFDerivAt
      exact h'.comp_hasDerivAt 0 rd
    have start:HasFDerivAt g.base (d:Plane→L[ℂ]Plane) (ray 0):=r0 ▸ base.hasFDerivAt
    have finish:HasFDerivAt (g.dyonic b m) (fderiv ℂ (g.dyonic b m) p) (ray 0):=
      r0 ▸ A.differentiableAt.hasFDerivAt
    obtain ⟨_,dleft,dright⟩:=physical_jet (pull h.eta) (pull h.a) (pull h.b) (pull h.d)
      (pull h.f) (pull h.k) (pull h.admittance) (by simpa [r0] using h.eta0)
      (by simpa [r0] using h.a0) (by simpa [r0] using h.d0)
      (by simpa [r0] using h.nonzeroMomentum) (by simpa [r0] using h.nonzeroRobinOdd) g.C b m
    have left:=dleft.unique (start.comp_hasDerivAt 0 rd)
    have right:=(finish.comp_hasDerivAt 0 rd).unique dright
    rw [left,r0] at right;exact right
  apply normal_of_equiv (d:=d.trans L) A (h.zero b m)
  have H:=A.hasStrictFDerivAt
  apply H.congr_fderiv
  rw [j,←l] <;> rfl

end Orientation
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
