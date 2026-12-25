import AdS4CFT3.ThermalHairPolarDynamicRobinGlobalPotential

/-! # Joint fixed-harmonic UV cancellation of the finite-hair mixed potential

The previously checked fixed-background BF cancellation
was stated for r→∞ on one exterior. Here the radial
variable is a separate real-valued map on an arbitrary
joint parameter/radius filter. Smooth local remainders
are controlled uniformly by the inverse-radius square
while the exact cubic face factors tend to zero. The
true Robin shift correction uses the same cubic rate.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Filter Set
open scoped Topology

theorem joint_coordinate_nondegenerate {X:Type*} {F:Filter X} {g l:ℝ} {x:X → Coordinates}
    (gn:g≠0) (ln:l≠0) (l2:l+2≠0) (X:Tendsto x F (𝓝 (uvOrigin l))):
    ∀ᶠ w in F,Nondegenerate (fromCoordinates g l (x w)):=by
  have J:=tendsto_pi_nhds.mp X
  have d:Tendsto (fun w=>x w 0) F (𝓝 1):=J 0
  have f:Tendsto (fun w=>x w 1) F (𝓝 1):=J 1
  have e:Tendsto (fun w=>x w 2) F (𝓝 (l+2)):=J 2
  have p:Tendsto (fun w=>x w 3) F (𝓝 0):=J 3
  have t:Tendsto (fun w=>T (fromCoordinates g l (x w))) F (𝓝 (l+2)):=by
    simpa [fromCoordinates,T] using e.add ((f.const_mul (2*g)).mul (p.pow 2))
  filter_upwards [d.eventually_ne one_ne_zero,f.eventually_ne one_ne_zero,e.eventually_ne l2,t.eventually_ne l2] with w D F L T
  exact ⟨D,F,L,gn,ln,l2,T⟩

theorem joint_rho_projection_limit {X:Type*} {F:Filter X} {l:ℝ} {x:X → Coordinates}
    (H:Tendsto x F (𝓝 (uvOrigin l))):
    Tendsto (fun w=>rhoProjection (x w)) F (𝓝 (uvOrigin l)):=by
  apply tendsto_pi_nhds.mpr
  have J:=tendsto_pi_nhds.mp H
  intro i;fin_cases i
  · exact J 0
  · exact J 1
  · exact J 2
  · exact J 3
  · exact J 4
  · exact tendsto_const_nhds
  · exact J 6

theorem joint_bf_projection_limit {X:Type*} {F:Filter X} {l:ℝ} {x:X → Coordinates}
    (H:Tendsto x F (𝓝 (uvOrigin l))):
    Tendsto (fun w=>bfProjection (x w)) F (𝓝 (uvOrigin l)):=by
  apply tendsto_pi_nhds.mpr
  have J:=tendsto_pi_nhds.mp H
  intro i;fin_cases i
  · exact J 0
  · exact J 0
  · exact J 2
  · exact J 3
  · exact J 4
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds

theorem joint_corrected_mixed_UV_zero {X:Type*} {F:Filter X} {g l:ℝ}
    {x:X → Coordinates} {r:X→ℝ}
    (gn:g≠0) (ln:l≠0) (l2:l+2≠0)
    (H:Tendsto x F (𝓝 (uvOrigin l))) (R:Tendsto r F atTop)
    (rho:∀ᶠ w in F,x w 5=(r w)⁻¹^2)
    (P3:Tendsto (fun w=>r w*(x w 3)^3) F (𝓝 0))
    (P2Q:Tendsto (fun w=>r w*(x w 3)^2*x w 4) F (𝓝 0)):
    Tendsto (fun w=>r w*correctedV12 (fromCoordinates g l (x w))) F (𝓝 0):=by
  let q:=fun w=>fromCoordinates g l (x w)
  have nd:=joint_coordinate_nondegenerate gn ln l2 H
  obtain ⟨a,b⟩:=mixed_coefficients_smooth g l l2
  have ac:ContinuousAt (fun y=>mixedQCoeff (fromCoordinates g l y)) (uvOrigin l):=a.continuousAt
  have bc:ContinuousAt (fun y=>mixedPCoeff (fromCoordinates g l y)) (uvOrigin l):=b.continuousAt
  have A:=ac.tendsto.comp H
  have B:=bc.tendsto.comp H
  have Face:Tendsto (fun w=>r w*correctedV12 (fromCoordinates g l (rhoProjection (x w)))) F (𝓝 0):=by
    apply (show Tendsto (fun w=>(r w*(x w 3)^2*x w 4)*mixedQCoeff (q w)+
        (r w*(x w 3)^3)*mixedPCoeff (q w)) F (𝓝 0) by simpa [Function.comp_def,q] using (P2Q.mul A).add (P3.mul B)).congr'
    filter_upwards [nd] with w N
    rw [rho_projection_data]
    change _=r w*correctedV12 (atRho (q w) 0)
    rw [corrected_mixed_face_factored (q w) N.lapse N.speed N.ell N.coupling N.harmonic N.angular N.total,mixed_factor_split]
    change _=r w*((x w 3)^2*(mixedQCoeff (q w)*(x w 4)+mixedPCoeff (q w)*(x w 3)))
    ring
  have smooth:= (regular_normalized_potentials g l (uvOrigin l) (uv_origin_nondegenerate g l gn ln l2)).2.1
  unfold regularAt at smooth
  obtain ⟨k,U,UN,LU⟩:=smooth.exists_lipschitzOnWith
  have Y:=joint_rho_projection_limit H
  have Rem:Tendsto (fun w=>r w*(correctedV12 (q w)-correctedV12 (fromCoordinates g l (rhoProjection (x w))))) F (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _
      (show Tendsto (fun w=>(k:ℝ)*(r w)⁻¹) F (𝓝 0) by
        simpa using (tendsto_inv_atTop_zero.comp R).const_mul (k:ℝ))
    filter_upwards [H.eventually UN,Y.eventually UN,rho,R.eventually (eventually_gt_atTop (0:ℝ))] with w h1 h2 re rp
    have e:=LU.dist_le_mul (x w) h1 (rhoProjection (x w)) h2
    rw [dist_eq_norm,dist_eq_norm,rho_face_distance,re,abs_of_nonneg (sq_nonneg _)] at e
    rw [norm_mul,Real.norm_of_nonneg rp.le]
    apply (mul_le_mul_of_nonneg_left e rp.le).trans_eq
    field_simp [rp.ne'] <;> ring
  apply (show Tendsto (fun w=>r w*(correctedV12 (q w)-correctedV12 (fromCoordinates g l (rhoProjection (x w))))+
    r w*correctedV12 (fromCoordinates g l (rhoProjection (x w)))) F (𝓝 0) by simpa using Rem.add Face).congr'
  filter_upwards with w
  ring

theorem joint_robin_mixed_UV_zero {X:Type*} {F:Filter X} {g l:ℝ}
    {x:X → Coordinates} {r theta:X→ℝ}
    (gn:g≠0) (ln:l≠0) (l2:l+2≠0)
    (H:Tendsto x F (𝓝 (uvOrigin l))) (R:Tendsto r F atTop)
    (Th:Tendsto theta F (𝓝 0))
    (rho:∀ᶠ w in F,x w 5=(r w)⁻¹^2)
    (P3:Tendsto (fun w=>r w*(x w 3)^3) F (𝓝 0))
    (P2Q:Tendsto (fun w=>r w*(x w 3)^2*x w 4) F (𝓝 0)):
    Tendsto (fun w=>robinNormalizedMixed (fromCoordinates g l (x w)) (r w) (theta w)) F (𝓝 0):=by
  let q:=fun w=>fromCoordinates g l (x w)
  let q0:=fromCoordinates g l (uvOrigin l)
  have J:=tendsto_pi_nhds.mp H
  have d:Tendsto (fun w=>(q w).d) F (𝓝 q0.d):=J 0
  have f:Tendsto (fun w=>(q w).F) F (𝓝 q0.F):=J 1
  have e:Tendsto (fun w=>(q w).L) F (𝓝 q0.L):=J 2
  have p:Tendsto (fun w=>(q w).P) F (𝓝 q0.P):=J 3
  have rh:Tendsto (fun w=>(q w).rho) F (𝓝 q0.rho):=J 5
  have t:Tendsto (fun w=>T (q w)) F (𝓝 (T q0)):=e.add ((f.const_mul (2*g)).mul (p.pow 2))
  have ex:Tendsto (fun w=>E (q w)) F (𝓝 (E q0)):=e.sub (d.mul_const l)
  have N:=uv_origin_nondegenerate g l gn ln l2
  have A:Tendsto (fun w=>scalarShiftMixCoeff (q w)) F (𝓝 (scalarShiftMixCoeff q0)):=by
    have a:=((f.const_mul 2).add (rh.mul ex)).div (e.mul t) (mul_ne_zero N.ell N.total)
    have b:=(rh.const_mul l).div (e.const_mul (l+2)) (mul_ne_zero N.ell l2)
    convert ((d.const_mul (g*l)).mul (a.add b)) using 1 <;>
      first | rfl | (funext w;dsimp [scalarShiftMixCoeff,q,fromCoordinates,Pi.div_def];ring) |
        (dsimp [scalarShiftMixCoeff,q0,fromCoordinates];ring)
  have B:Tendsto (fun w=>robinBhat (q w) (theta w)) F (𝓝 0):=by
    unfold robinBhat
    simpa only [fromCoordinates,q,mul_zero] using (f.const_mul (-2*g)).mul Th
  have b:=joint_corrected_mixed_UV_zero gn ln l2 H R rho P3 P2Q
  have nd:=joint_coordinate_nondegenerate gn ln l2 H
  have c:Tendsto (fun w=>(r w*(x w 3)^3)*robinBhat (q w) (theta w)*scalarShiftMixCoeff (q w)) F (𝓝 0):=by
    simpa using (P3.mul B).mul A
  apply (show Tendsto (fun w=>(q w).F*(r w*correctedV12 (q w)+(r w*(x w 3)^3)*robinBhat (q w) (theta w)*
    scalarShiftMixCoeff (q w))) F (𝓝 0) by simpa using f.mul (b.add c)).congr'
  filter_upwards [nd] with w N
  unfold robinNormalizedMixed
  rw [robin_mixed_exact_difference (q w) (theta w) N.lapse N.speed N.ell N.coupling N.angular N.total]
  change _=r w*(q w).F*(correctedV12 (q w)+robinBhat (q w) (theta w)*(x w 3)^3*scalarShiftMixCoeff (q w))
  ring

#print axioms joint_robin_mixed_UV_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

