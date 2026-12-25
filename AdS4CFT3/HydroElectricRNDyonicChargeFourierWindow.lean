import AdS4CFT3.HydroElectricRNDyonicLaboratoryChargeSlice
/-!
# Pole and zero in physical Fourier data, not auxiliary discriminant coordinates

At fixed charge v the analytic chart is affine, with momentum Jacobian
4a. The true center is always k²=−(3−a), −iω=(3−a)/2 at unit
horizon radius, although the discriminant there is generally not zero.
Transporting both inverses gives a bona fide pole/zero normal form in
the physical two-dimensional Fourier plane, uniformly for every
electric/magnetic orientation on the nearby charge band.
-/
noncomputable section
open Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
open ChargeVariation Longitudinal.MagneticCrossing

def toSpectral (v:ℂ) (w:Plane):Plane:=
  (4*(a0+v)*w.1+ChargeVariation.center (a0+v)^2,w.2-chi (a0+v)/2)
def toFourier (v:ℂ) (q:Plane):Plane:=(mom (v,q),freq (v,q))
def critical (v:ℂ):Plane:=(-chi (a0+v),chi (a0+v)/2)
def energyMap (γ b:ℝ) (v:ℂ):Plane→Plane:=AngleTube.fiber (laboratory γ) b v ∘ toSpectral v

lemma coordinates_bijective (v:ℂ) (non:a0+v≠0) (w:Plane):
    toSpectral v (toFourier v w)=w ∧toFourier v (toSpectral v w)=w:=by
  constructor <;>apply Prod.ext <;>
    simp only [toSpectral,toFourier,mom,freq,charge,Prod.fst,Prod.snd] <;>
      field_simp [non] <;>ring

lemma location_true (v:ℂ) (non:a0+v≠0):
    toSpectral v (critical v)=AngleTube.location v ∧toFourier v (AngleTube.location v)=critical v:=by
  have E:toFourier v (AngleTube.location v)=critical v:=by
    obtain ⟨_,k,s,_,_⟩:=chaos_section v non
    exact Prod.ext k s
  rw [←E,(coordinates_bijective v non _).1]
  exact ⟨rfl,rfl⟩

lemma affine_holomorphic (v:ℂ) (w:Plane):
    AnalyticAt ℂ (toSpectral v) w ∧AnalyticAt ℂ (toFourier v) w:=by
  refine ⟨((analyticAt_const.fun_mul analyticAt_fst).fun_add analyticAt_const).prod
    (analyticAt_snd.fun_sub analyticAt_const),?_⟩
  have k:AnalyticAt ℂ (fun q:Plane=>(q.1-ChargeVariation.center (a0+v)^2)/(4*(a0+v))) w:=
    (analyticAt_fst.fun_sub analyticAt_const).div_const
  have t:AnalyticAt ℂ (fun q:Plane=>chi (a0+v)/2+q.2) w:=analyticAt_const.fun_add analyticAt_snd
  exact k.prod t

theorem fourier_window {v:ℂ} (non:a0+v≠0) {f:Plane→Plane} (g:Normal f (AngleTube.location v)):
    Nonempty (Normal (f ∘ toSpectral v) (critical v)):=by
  obtain ⟨T,K⟩:=location_true v non
  obtain ⟨t,_⟩:=affine_holomorphic v (critical v)
  have fh:AnalyticAt ℂ f (toSpectral v (critical v)):=by rw [T];exact g.analytic
  have gh:AnalyticAt ℂ (toFourier v) (g.inverse 0):=(affine_holomorphic v _).2
  have into:Tendsto (toSpectral v) (𝓝 (critical v)) (𝓝 (AngleTube.location v)):=T ▸ t.continuousAt.tendsto
  refine ⟨⟨toFourier v ∘ g.inverse,?_,?_,fh.comp t,gh.comp g.inverseAnalytic,?_,?_⟩⟩
  · change f (toSpectral v (critical v))=0;rw [T,g.central]
  · change toFourier v (g.inverse 0)=_;rw [g.base,K]
  · filter_upwards [into.eventually g.leftInv] with q h
    change toFourier v (g.inverse (f (toSpectral v q)))=q
    rw [h,(coordinates_bijective v non q).2]
  · filter_upwards [g.rightInv] with q h
    change f (toSpectral v (toFourier v (g.inverse q)))=q
    rw [(coordinates_bijective v non _).1,h]

theorem uniform_fourier (γ:ℝ) (pos:0<γ):
    ∀ᶠv in 𝓝 (0:ℂ),∀b∈Icc (0:ℝ) 1,Nonempty (Normal (energyMap γ b v) (critical v)):=by
  have an:ContinuousAt (fun z:ℂ=>a0+z) 0:=continuousAt_const.add continuousAt_id
  filter_upwards [an.eventually_ne (show a0+(0:ℂ)≠0 by norm_num [a0]),all_angles_charge_band γ pos] with v n band
  intro b bound;obtain ⟨g⟩:=band b bound;exact fourier_window n g

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
