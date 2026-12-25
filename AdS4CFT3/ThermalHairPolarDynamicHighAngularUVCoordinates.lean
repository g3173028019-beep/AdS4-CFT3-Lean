import AdS4CFT3.ThermalHairPolarDynamicHighAngularUVFaces
import AdS4CFT3.ThermalHairPolarDynamicHighAngularStrictFace
import AdS4CFT3.ThermalHairPolarDynamicUVFaceBounds

/-!
# Smooth angular UV coefficient coordinates including the tangent Robin log

The background excess E, not ell=lambda*d+E, is the third
coordinate. The inverse-harmonic variable is a separate
factor of this finite-dimensional space. It is unchanged
by the physical BF or rho-face projection.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Set Filter
open scoped Topology

abbrev AngularFaceCoordinates:=(Coordinates×ℝ)×ℝ

def uvBackground (g:ℝ) (x:AngularFaceCoordinates):Background:=
  ⟨x.1.1 0,x.1.1 1,x.1.1 2,x.1.1 3,x.1.1 4,x.1.1 5,g,x.1.1 6⟩
def uvTheta (x:AngularFaceCoordinates):ℝ:=x.1.2
def uvAngle (x:AngularFaceCoordinates):ℝ:=x.2
def angularUVOrigin:AngularFaceCoordinates:=((uvOrigin 0,0),0)
def angularScalar (g:ℝ) (x:AngularFaceCoordinates):ℝ:=
  sBar (uvBackground g x) (uvAngle x) (uvTheta x) (-(uvTheta x)^2)
def angularScalarRemainder (g:ℝ) (x:AngularFaceCoordinates):ℝ:=
  angularScalar g x-2*(uvBackground g x).d*g*(uvBackground g x).rho
def angularMixed (g:ℝ) (x:AngularFaceCoordinates):ℝ:=
  mBar (uvBackground g x) (uvAngle x) (uvTheta x)

def angularBFProjection (x:AngularFaceCoordinates):AngularFaceCoordinates:=
  ((bfProjection x.1.1,x.1.2),x.2)
def angularRhoProjection (x:AngularFaceCoordinates):AngularFaceCoordinates:=
  ((rhoProjection x.1.1,x.1.2),x.2)

theorem angularBF_projection_background (g:ℝ) (x:AngularFaceCoordinates):
    uvBackground g (angularBFProjection x)=atBFFace (uvBackground g x):=by
  unfold uvBackground angularBFProjection atBFFace bfProjection
  rfl

theorem angularRho_projection_background (g:ℝ) (x:AngularFaceCoordinates):
    uvBackground g (angularRhoProjection x)=atUVFace (uvBackground g x):=by
  unfold uvBackground angularRhoProjection atUVFace rhoProjection
  rfl

theorem angularBF_projection_limit {ι:Type*} {l:Filter ι} {x:ι→AngularFaceCoordinates}
    (X:Tendsto x l (𝓝 angularUVOrigin)):
    Tendsto (fun i=>angularBFProjection (x i)) l (𝓝 angularUVOrigin):=by
  rw [angularUVOrigin,nhds_prod_eq,nhds_prod_eq] at X
  have A:Tendsto (fun i=>(x i).1.1) l (𝓝 (uvOrigin 0)):=(X.fst).fst
  have B:Tendsto (fun i=>bfProjection ((x i).1.1)) l (𝓝 (uvOrigin 0)):=by
    rw [tendsto_pi_nhds] at A ⊢
    intro j;fin_cases j
    · simpa [bfProjection,uvOrigin] using A 0
    · simpa [bfProjection,uvOrigin] using A 0
    · simpa [bfProjection,uvOrigin] using A 2
    · simpa [bfProjection,uvOrigin] using A 3
    · simpa [bfProjection,uvOrigin] using A 4
    · simpa [bfProjection,uvOrigin] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=l))
    · simpa [bfProjection,uvOrigin] using (tendsto_const_nhds (x:=(-(9/4):ℝ)) (f:=l))
  exact (B.prodMk_nhds X.fst.snd).prodMk_nhds X.snd

theorem angularRho_projection_limit {ι:Type*} {l:Filter ι} {x:ι→AngularFaceCoordinates}
    (X:Tendsto x l (𝓝 angularUVOrigin)):
    Tendsto (fun i=>angularRhoProjection (x i)) l (𝓝 angularUVOrigin):=by
  rw [angularUVOrigin,nhds_prod_eq,nhds_prod_eq] at X
  have A:Tendsto (fun i=>(x i).1.1) l (𝓝 (uvOrigin 0)):=X.fst.fst
  have B:Tendsto (fun i=>rhoProjection ((x i).1.1)) l (𝓝 (uvOrigin 0)):=by
    rw [tendsto_pi_nhds] at A ⊢
    intro j;fin_cases j
    · simpa [rhoProjection,uvOrigin] using A 0
    · simpa [rhoProjection,uvOrigin] using A 1
    · simpa [rhoProjection,uvOrigin] using A 2
    · simpa [rhoProjection,uvOrigin] using A 3
    · simpa [rhoProjection,uvOrigin] using A 4
    · simpa [rhoProjection,uvOrigin] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=l))
    · simpa [rhoProjection,uvOrigin] using A 6
  exact (B.prodMk_nhds X.fst.snd).prodMk_nhds X.snd

theorem angularBF_projection_distance (x:AngularFaceCoordinates) (C:ℝ) (C1:1≤C)
    (r:0≤x.1.1 5) (f:|x.1.1 1-x.1.1 0|≤C*x.1.1 5)
    (m:|x.1.1 6+9/4|≤C*x.1.1 5):
    ‖x-angularBFProjection x‖≤C*x.1.1 5:=by
  change ‖((x.1.1-bfProjection x.1.1,x.1.2-x.1.2),x.2-x.2)‖≤_
  rw [sub_self,sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),
    Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  exact scalar_face_distance x.1.1 C1 r f m

theorem angularRho_projection_distance (x:AngularFaceCoordinates):
    ‖x-angularRhoProjection x‖=|x.1.1 5|:=by
  change ‖((x.1.1-rhoProjection x.1.1,x.1.2-x.1.2),x.2-x.2)‖=_
  rw [sub_self,sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),
    Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  exact rho_face_distance x.1.1

theorem angular_slice_scalar_remainder_zero (g:ℝ) (u:Coordinates×ℝ) (d:u.1 0≠0):
    angularScalarRemainder g (u,0)=0:=by
  unfold angularScalarRemainder angularScalar uvAngle
  rw [high_angular_scalar_leading (uvBackground g (u,0)) _ _ d]
  change 2*(uvBackground g (u,0)).d*g*(uvBackground g (u,0)).rho-
    2*(uvBackground g (u,0)).d*g*(uvBackground g (u,0)).rho=0
  ring

theorem angular_slice_scalar_remainder_eventually_zero (g:ℝ):
    ∀ᶠ u in 𝓝 ((uvOrigin 0,0):Coordinates×ℝ),angularScalarRemainder g (u,0)=0:=by
  have A:Continuous (fun u:Coordinates×ℝ=>u.1 0):=(continuous_apply 0).comp continuous_fst
  have B:Tendsto (fun u:Coordinates×ℝ=>u.1 0) (𝓝 ((uvOrigin 0,0):Coordinates×ℝ)) (𝓝 1):=
    A.tendsto _
  filter_upwards [B.eventually (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with u h
  exact angular_slice_scalar_remainder_zero g u h.ne'

theorem angular_BF_remainder_exact (g:ℝ) (x:AngularFaceCoordinates)
    (nn:0≤uvAngle x) (d:0<(uvBackground g x).d) (gp:0<g)
    (e:0<ellBar (uvBackground g x) (uvAngle x))
    (t:0<totalBar (atBFFace (uvBackground g x)) (uvAngle x)):
    angularScalarRemainder g (angularBFProjection x)=0:=by
  unfold angularScalarRemainder angularScalar
  rw [angularBF_projection_background]
  change sBar (atBFFace (uvBackground g x)) (uvAngle x) (uvTheta x) (-uvTheta x^2)-
      2*(atBFFace (uvBackground g x)).d*g*(atBFFace (uvBackground g x)).rho=0
  rw [angular_BF_scalar_face (uvBackground g x) (uvAngle x) (uvTheta x) nn d gp e t]
  simp [atBFFace]

#print axioms angular_BF_remainder_exact
#print axioms angular_slice_scalar_remainder_eventually_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
