import AdS4CFT3.HydroElectricRNDyonicChargeTraceAnalyticity
import AdS4CFT3.HydroElectricRNDyonicUniformChargeTransversality
/-!
# Laboratory energy map on the full (charge, momentum, frequency) base

The electric weight b=cos²θ is allowed to be complex only to express
ordinary joint analyticity; physical orientations are b∈[0,1].
Besides the electric Ward row this map uses the transverse photon
admittance. In particular this is not a rescaled pure-electric
source ratio. Both measured homogeneous coordinates vanish at every
hot nonneutral charge's actual ingoing active-root zero.
-/
noncomputable section
open Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
open ChargeVariation Longitudinal.Collision Longitudinal.MagneticCrossing
abbrev Mixed:=AngleTube.Ambient

def laboratory (γ:ℝ) (w:Mixed):Plane:=
  let p:=w.2;let b:=w.1;let m:=1-b
  let x:=metric p;let C:=Fold.c p;let k:=mom p/6
  (b*(k*(C*dif x+av x))+m*UX γ p*(k*normV x),
   b*src x+m*UX γ p*(av x-C*dif x))

theorem joint (γ:ℝ) (b:ℂ):AnalyticAt ℂ (laboratory γ) (b,0):=by
  obtain ⟨a,i,d,f⟩:=metric_hol
  let p0:Mixed:=(b,0)
  have param {F:Parameters→ℂ} (h:AnalyticAt ℂ F 0):
      AnalyticAt ℂ (fun w:Mixed=>F w.2) p0:=
    h.comp (f:=Prod.snd) (x:=p0) analyticAt_snd
  have α:=param ((d.pow 2).fun_sub (etaA.fun_mul (f.pow 2)))
  have β:=param ((a.fun_mul d).fun_sub ((etaA.fun_mul i).fun_mul f))
  have δ:=param ((i.fun_mul d).fun_sub (a.fun_mul f))
  have ν:=param ((a.pow 2).fun_sub (etaA.fun_mul (i.pow 2)))
  have C:AnalyticAt ℂ (fun w:Mixed=>Fold.c w.2) p0:=param centerA
  have k:AnalyticAt ℂ (fun w:Mixed=>mom w.2/6) p0:=param (momA.fun_div analyticAt_const (by norm_num))
  have bA:AnalyticAt ℂ (fun w:Mixed=>w.1) p0:=analyticAt_fst
  have m:AnalyticAt ℂ (fun w:Mixed=>(1-w.1)*UX γ w.2) p0:=
    (analyticAt_const.fun_sub bA).fun_mul (param (admittance_hol γ))
  exact ((bA.fun_mul (k.fun_mul ((C.fun_mul δ).fun_add β))).fun_add (m.fun_mul (k.fun_mul ν))).prod
    ((bA.fun_mul α).fun_add (m.fun_mul (β.fun_sub (C.fun_mul δ))))

theorem moving_zero (γ:ℝ) {v:ℂ} (charged:a0+v≠0) (hot:chi (a0+v)≠0) (b:ℂ):
    laboratory γ (b,chaos v)=0:=by
  let p:=chaos v
  obtain ⟨a,d⟩:=Fold.active v (moments p) charged hot
  obtain ⟨dd,avv,difv,nv⟩:=Fold.all_minors (p:=p) (t:=split (a0+v)) rfl (moments p) a d
  change src (metric p)=0 at dd;change av (metric p)=0 at avv
  change dif (metric p)=0 at difv;change normV (metric p)=0 at nv
  apply Prod.ext
  · change b*(mom p/6*(Fold.c p*dif (metric p)+av (metric p)))+
        (1-b)*UX γ p*(mom p/6*normV (metric p))=0
    rw [difv,avv,nv];ring
  · change b*src (metric p)+(1-b)*UX γ p*(av (metric p)-Fold.c p*dif (metric p))=0
    rw [dd,avv,difv];ring

theorem vanish_family (γ:ℝ):∀ᶠv in 𝓝 (0:ℂ),∀b∈Icc (0:ℝ) 1,laboratory γ (AngleTube.point b v)=0:=by
  have a:ContinuousAt (fun v:ℂ=>a0+v) 0:=continuousAt_const.add continuousAt_id
  have s:ContinuousAt (fun v:ℂ=>chi (a0+v)) 0:=continuousAt_const.sub a
  filter_upwards [a.eventually_ne (show a0+(0:ℂ)≠0 by norm_num [a0]),s.eventually_ne (show chi (a0+(0:ℂ))≠0 by norm_num [chi,a0])] with v v0 hot
  intro b _;exact moving_zero γ v0 hot (b:ℂ)
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
