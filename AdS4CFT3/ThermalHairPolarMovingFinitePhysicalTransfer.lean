import AdS4CFT3.ThermalHairPolarJointActualRayContinuity

/-! # Actual moving-to-fixed Cauchy transfer on a common finite physical annulus

The stationary Cauchy columns are naturally sampled at
R(x)+a, whereas the absolute UV ray theorem starts at a
fixed radius. Translate the actual old finite RayGeometry
solution to [a,b] with the true radius still R(x)+t in its
physical matrix. It satisfies the old RadialSolution
without altering any equation. Sup-norm joint continuity
of that exact finite transfer then gives actual joint
Cauchy data at an arbitrary common absolute matching
radius strictly inside the moving annulus.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
open Filter Set Complex Flux Frequency
open scoped Topology

variable {a b R:ℝ}

def shiftedRayPoint (R a b:ℝ) (t:Icc a b):Ici (R+a):=
  ⟨R+t.val,show R+a≤R+t.val from by linarith [t.property.1]⟩

def shiftedRayPath (R a b:ℝ) (f:C(Ici (R+a),ℂ)):C(Icc a b,ℂ):=
  ⟨fun t=>f (shiftedRayPoint R a b t),f.continuous.comp ((continuous_const.add continuous_subtypeVal).subtype_mk _)⟩

def shiftedRayChart (R a b:ℝ) (H:RayGeometry (R+a)):ExteriorChart a b where
  radius:=⟨fun t=>((R+t.val:ℝ):ℂ),Complex.continuous_ofReal.comp (continuous_const.add continuous_subtypeVal)⟩
  lapse:=shiftedRayPath R a b H.lapse
  speed:=shiftedRayPath R a b H.speed
  redshift:=shiftedRayPath R a b H.redshift
  slope:=shiftedRayPath R a b H.slope
  potential:=shiftedRayPath R a b H.potential
  mass:=shiftedRayPath R a b H.mass
  radiusNZ t:=Complex.ofReal_ne_zero.mpr (H.positive.trans_le (shiftedRayPoint R a b t).property).ne'
  speedNZ t:=H.speedNZ (shiftedRayPoint R a b t)
  redshiftNZ t:=H.redshiftNZ (shiftedRayPoint R a b t)

def shiftRayTraj (R:ℝ) (P:Traj (R+a) (R+b)):Traj a b:=
  ⟨fun t=>P ⟨R+t.val,⟨by linarith [t.property.1],by linarith [t.property.2]⟩⟩,
    P.continuous.comp ((continuous_const.add continuous_subtypeVal).subtype_mk _)⟩

theorem actual_shifted_ray_radial_solution (R:ℝ) (ab:a≤b) (H:RayGeometry (R+a)) (γ lam z:ℂ) (v:V):
    let Q:=H.chosen (show R+a≤R+b by linarith) γ lam z v
    RadialSolution ab (actualMatrix (shiftedRayChart R a b H) γ lam z) v (shiftRayTraj R Q):=by
  dsimp only
  let ab':R+a≤R+b:=by linarith
  let Q:=H.chosen ab' γ lam z v
  have law:=H.chosen_row ab' γ lam z v
  have ini:shiftRayTraj R Q ⟨a,⟨le_rfl,ab⟩⟩=v:=law.initial
  refine ⟨ini,?_⟩
  intro t ht
  have e:R+t∈Ioo (R+a) (R+b):=⟨by linarith [ht.1],by linarith [ht.2]⟩
  have J:=law.radial _ e
  have D:HasDerivAt (fun t:ℝ=>R+t) 1 t:=(hasDerivAt_id' t).const_add R
  have C:=J.scomp t D
  have I:HasDerivAt (fun y=>extRad ab' Q (R+y))
      ((actualMatrix (H.box (R+b)) γ lam z) ⟨R+t,Ioo_subset_Icc_self e⟩ (Q ⟨R+t,Ioo_subset_Icc_self e⟩)) t:=by
    simpa only [Function.comp_def,one_smul] using C
  have E:(fun y=>extRad ab' Q (R+y))=ᶠ[𝓝 t] extRad ab (shiftRayTraj R Q):=by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    rw [extRad_at Q (show R+r∈Icc (R+a) (R+b) from ⟨by linarith [hr.1],by linarith [hr.2]⟩),
      extRad_at (shiftRayTraj R Q) (Ioo_subset_Icc_self hr)]
    rfl
  apply (I.congr_of_eventuallyEq E.symm).congr_deriv
  rw [matrix_exterior_actual,matrix_exterior_actual]
  rfl

theorem actual_moving_ray_at_common_absolute_radius
    {X:Type*} [TopologicalSpace X] {x0:X} {a b c:ℝ} (ab:a≤b)
    (R:X→ℝ) (H:∀x,RayGeometry (R x+a)) (RC:ContinuousAt R x0)
    (C:JointExteriorChartContinuity (fun x=>shiftedRayChart (R x) a b (H x)) x0)
    (γ lam z:X→ℂ) (G:ContinuousAt γ x0) (A:ContinuousAt lam x0) (Z:ContinuousAt z x0)
    (v:X→V) (V0:ContinuousAt v x0) (ca:R x0+a<c) (cb:c<R x0+b):
    ContinuousAt (fun x=>(H x).solution (γ x) (lam x) (z x) (v x) c) x0:=by
  let Q:=fun x=>(H x).chosen (show R x+a≤R x+b by linarith) (γ x) (lam x) (z x) (v x)
  let P:=fun x=>shiftRayTraj (R x) (Q x)
  let M:=fun x=>actualMatrix (shiftedRayChart (R x) a b (H x)) (γ x) (lam x) (z x)
  have MC:ContinuousAt M x0:=joint_exterior_physical_matrix_continuity _ C γ lam z G A Z
  have PC:ContinuousAt P x0:=true_joint_finite_family_continuity M v P MC V0
    (Eventually.of_forall fun x=>actual_shifted_ray_radial_solution (R x) ab (H x) (γ x) (lam x) (z x) (v x))
  let t:=fun x=>projIcc a b ab (c-R x)
  have TC:ContinuousAt t x0:=continuous_projIcc.continuousAt.comp (continuousAt_const.sub RC)
  have J:ContinuousAt (fun x=>P x (t x)) x0:=continuous_eval.continuousAt.comp (PC.prodMk TC)
  apply J.congr
  have x0a:a<c-R x0:=by linarith
  have x0b:c-R x0<b:=by linarith
  have C0:ContinuousAt (fun x=>c-R x) x0:=continuousAt_const.sub RC
  filter_upwards [C0.tendsto.eventually (Ioo_mem_nhds x0a x0b)] with x hx
  have m:c-R x∈Icc a b:=Ioo_subset_Icc_self hx
  have ar:R x+a≤c:=by linarith [hx.1]
  have br:c≤R x+b:=by linarith [hx.2]
  have eq:t x=⟨c-R x,m⟩:=projIcc_of_mem _ m
  rw [eq]
  have P0:P x ⟨c-R x,m⟩=Q x ⟨c,⟨ar,br⟩⟩:=by
    change Q x ⟨R x+(c-R x),_⟩=Q x ⟨c,_⟩
    congr 1
    apply Subtype.ext
    dsimp;ring
  rw [P0]
  exact ((H x).box_value (b:=R x+b) (show R x+a≤R x+b by linarith) (γ x) (lam x) (z x) (v x) ⟨c,⟨ar,br⟩⟩).symm

#print axioms actual_shifted_ray_radial_solution
#print axioms actual_moving_ray_at_common_absolute_radius
end AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
