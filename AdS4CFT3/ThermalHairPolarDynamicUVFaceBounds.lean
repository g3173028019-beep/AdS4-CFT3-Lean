import AdS4CFT3.ThermalHairPolarDynamicUVSmoothCoefficients
import AdS4CFT3.ThermalHairPolarDynamicUVWeightedBound

/-!
# Exact nonlinear BF cancellation controls the true UV scalar scale

For a physical path of compactified coefficients, the correction
face is reached by changing only F,rho,M. A nonzero logarithmic
background can approach the face at the slower BF power rate in
P,Q; no rate in these tangential directions is needed. The
transverse deviations are precisely O(rho) and smoothness of
the exact cancellation controls the scalar scale.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter
open scoped Topology

def bfProjection (x:Coordinates):Coordinates:=![x 0,x 0,x 2,x 3,x 4,0,-(9/4)]
def rhoProjection (x:Coordinates):Coordinates:=![x 0,x 1,x 2,x 3,x 4,0,x 6]

theorem bf_projection_data (g l:ℝ) (x:Coordinates):
    fromCoordinates g l (bfProjection x)=bfBoundaryData (fromCoordinates g l x):=rfl

theorem rho_projection_data (g l:ℝ) (x:Coordinates):
    fromCoordinates g l (rhoProjection x)=atRho (fromCoordinates g l x) 0:=rfl

theorem bf_projection_limit {l:ℝ} {x:ℝ → Coordinates}
    (X:Tendsto x atTop (𝓝 (uvOrigin l))):
    Tendsto (fun r=>bfProjection (x r)) atTop (𝓝 (uvOrigin l)):=by
  rw [tendsto_pi_nhds] at X ⊢
  intro i
  fin_cases i
  · simpa [bfProjection,uvOrigin] using X 0
  · simpa [bfProjection,uvOrigin] using X 0
  · simpa [bfProjection,uvOrigin] using X 2
  · simpa [bfProjection,uvOrigin] using X 3
  · simpa [bfProjection,uvOrigin] using X 4
  · simpa [bfProjection,uvOrigin] using (tendsto_const_nhds (x:=(0:ℝ)) (l:=atTop (α:=ℝ)))
  · simpa [bfProjection,uvOrigin] using (tendsto_const_nhds (x:=(-(9/4):ℝ)) (l:=atTop (α:=ℝ)))

theorem rho_projection_limit {l:ℝ} {x:ℝ → Coordinates}
    (X:Tendsto x atTop (𝓝 (uvOrigin l))):
    Tendsto (fun r=>rhoProjection (x r)) atTop (𝓝 (uvOrigin l)):=by
  rw [tendsto_pi_nhds] at X ⊢
  intro i
  fin_cases i
  · simpa [rhoProjection,uvOrigin] using X 0
  · simpa [rhoProjection,uvOrigin] using X 1
  · simpa [rhoProjection,uvOrigin] using X 2
  · simpa [rhoProjection,uvOrigin] using X 3
  · simpa [rhoProjection,uvOrigin] using X 4
  · simpa [rhoProjection,uvOrigin] using (tendsto_const_nhds (x:=(0:ℝ)) (l:=atTop (α:=ℝ)))
  · simpa [rhoProjection,uvOrigin] using X 6

theorem coordinates_eventually_nondegenerate {g l:ℝ} {x:ℝ → Coordinates}
    (gn:g≠0) (ln:l≠0) (l2:l+2≠0) (X:Tendsto x atTop (𝓝 (uvOrigin l))):
    ∀ᶠ r in atTop,Nondegenerate (fromCoordinates g l (x r)):=by
  have J:=tendsto_pi_nhds.mp X
  have d:Tendsto (fun r=>x r 0) atTop (𝓝 1):=by simpa [uvOrigin] using J 0
  have f:Tendsto (fun r=>x r 1) atTop (𝓝 1):=by simpa [uvOrigin] using J 1
  have e:Tendsto (fun r=>x r 2) atTop (𝓝 (l+2)):=by simpa [uvOrigin] using J 2
  have p:Tendsto (fun r=>x r 3) atTop (𝓝 0):=by simpa [uvOrigin] using J 3
  have tot:Tendsto (fun r=>T (fromCoordinates g l (x r))) atTop (𝓝 (l+2)):=by
    simpa [fromCoordinates,T] using
      e.add ((f.const_mul (2*g)).mul (p.pow 2))
  filter_upwards [d.eventually_ne one_ne_zero,f.eventually_ne one_ne_zero,e.eventually_ne l2,tot.eventually_ne l2]
    with r D F L Tot
  exact ⟨D,F,L,gn,ln,l2,Tot⟩

theorem scalar_face_distance (x:Coordinates) {C:ℝ} (h:1≤C) (p:0≤x 5)
    (kf:|x 1-x 0|≤C*x 5) (km:|x 6+9/4|≤C*x 5):
    ‖x-bfProjection x‖≤C*x 5:=by
  have cp:0≤C*x 5:=mul_nonneg (by linarith) p
  refine (pi_norm_le_iff_of_nonneg cp).mpr ?_
  intro i
  have p':x 5≤C*x 5:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right h p
  fin_cases i <;> simp [bfProjection,Real.norm_eq_abs,Pi.sub_apply,cp,abs_of_nonneg p] <;>
    first | exact kf | exact km | exact p' | linarith

theorem rho_face_distance (x:Coordinates):‖x-rhoProjection x‖=|x 5|:=by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr ?_
    intro i;fin_cases i <;> simp [rhoProjection,Real.norm_eq_abs,Pi.sub_apply]
  · have h:=norm_le_pi_norm (x-rhoProjection x) (5:Fin 7)
    simpa [rhoProjection,Real.norm_eq_abs,Pi.sub_apply] using h

theorem corrected_scalar_UV_bounded {g l C:ℝ} {x:ℝ → Coordinates}
    (gn:g≠0) (ln:l≠0) (l2:l+2≠0)
    (X:Tendsto x atTop (𝓝 (uvOrigin l))) (C1:1≤C)
    (P:∀ᶠ r in atTop,0<x r 5)
    (F:∀ᶠ r in atTop,|x r 1-x r 0|≤C*x r 5)
    (M:∀ᶠ r in atTop,|x r 6+9/4|≤C*x r 5):
    ∃ K:ℝ,0≤K ∧ ∀ᶠ r in atTop,
      ‖correctedV22scaled (fromCoordinates g l (x r))/x r 5‖≤K:=by
  have origin:=uv_origin_nondegenerate g l gn ln l2
  have smooth:ContDiffAt ℝ 1 (fun y=>correctedV22scaled (fromCoordinates g l y))
      (uvOrigin l):=(regular_normalized_potentials g l (uvOrigin l) origin).2.2
  have Y:=bf_projection_limit X
  have H:=coordinates_eventually_nondegenerate gn ln l2 Y
  have zero:∀ᶠ r in atTop,correctedV22scaled (fromCoordinates g l (bfProjection (x r)))=0:=by
    filter_upwards [H] with r J
    rw [bf_projection_data] at J ⊢
    let q:=fromCoordinates g l (x r)
    apply corrected_scalarLeading_zero q J.lapse J.ell J.coupling J.harmonic J.angular
    have t:=J.total
    change q.L+2*q.gamma*q.d*q.P^2≠0 at t
    convert t using 1 <;> ring
  have B:∀ᶠ r in atTop,‖x r-bfProjection (x r)‖≤C*x r 5:=by
    filter_upwards [P,F,M] with r p f m
    exact scalar_face_distance (x r) C1 p.le f m
  exact smooth_face_quotient_bounded (E:=Coordinates)
    (f:=fun y=>correctedV22scaled (fromCoordinates g l y)) smooth X Y zero P B (by linarith)

theorem smooth_rho_remainder_bounded {g l:ℝ} {x:ℝ → Coordinates} {f:Data→ℝ}
    (hf:regularAt g l (uvOrigin l) f)
    (X:Tendsto x atTop (𝓝 (uvOrigin l))) (P:∀ᶠ r in atTop,0<x r 5):
    ∃ K:ℝ,0≤K ∧ ∀ᶠ r in atTop,
      ‖f (fromCoordinates g l (x r))-f (fromCoordinates g l (rhoProjection (x r)))‖≤K*x r 5:=by
  unfold regularAt at hf
  obtain ⟨k,t,ht,hk⟩:=hf.exists_lipschitzOnWith
  have Y:=rho_projection_limit X
  refine ⟨k,k.coe_nonneg,?_⟩
  filter_upwards [X.eventually ht,Y.eventually ht,P] with r r1 r2 p
  have e:=hk.dist_le_mul (x r) r1 (rhoProjection (x r)) r2
  rw [dist_eq_norm,dist_eq_norm,rho_face_distance,abs_of_nonneg p.le] at e
  exact e

#print axioms corrected_scalar_UV_bounded
#print axioms smooth_rho_remainder_bounded
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
