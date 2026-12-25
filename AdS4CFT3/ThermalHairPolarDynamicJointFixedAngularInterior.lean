import AdS4CFT3.ThermalHairPolarDynamicMovingFixedHarmonicEndBounds

/-! # Joint interior continuity of the exact normalized Robin comparison entries

At an ordinary reference radius, the physical chart is
nondegenerate. The normalized graviton, mixed and scalar
potential entries and the completed-square spectral Gram
are continuous under the true joint variation of the
finite-radius background coordinates, actual radius,
and supported Robin cutoff and its derivative.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Filter Set
open scoped Topology

structure JointPotentialInterior {X:Type*} [TopologicalSpace X] (b:X)
    (a m c L η:X→ℝ):Prop where
  grav:ContinuousAt a b
  mixed:ContinuousAt m b
  scalar:ContinuousAt c b
  leading:ContinuousAt L b
  mix:ContinuousAt η b

theorem exact_scalar_robin_scale_jet (q:Data) (theta tau:ℝ):
    robinV22scaleJet q theta tau=robinV22scaled q theta+(-2*q.gamma)*q.F*(tau+theta^2):=by
  unfold robinV22scaleJet robinBhatJet robinBhatDot
  ring

set_option maxHeartbeats 400000 in
theorem joint_normalized_robin_interior_continuity
    {X:Type*} [TopologicalSpace X] {b:X} {x:X → Coordinates} {r theta tau:X→ℝ} {g lam:ℝ}
    (H:ContinuousAt x b) (R:ContinuousAt r b) (Th:ContinuousAt theta b) (Ta:ContinuousAt tau b)
    (N:Nondegenerate (fromCoordinates g lam (x b))) (rn:r b≠0):
    let q:=fun w=>fromCoordinates g lam (x w)
    JointPotentialInterior b (fun w=>normalizedGrav (q w))
      (fun w=>robinNormalizedMixed (q w) (r w) (theta w))
      (fun w=>robinNormalizedScalar (q w) (r w) (theta w) (tau w))
      (fun w=>gramLeading (q w)) (fun w=>gramMix (q w) (r w)):=by
  dsimp only
  let q:=fun w=>fromCoordinates g lam (x w)
  have d:ContinuousAt (fun w=>(q w).d) b:=(continuous_apply 0).continuousAt.comp H
  have f:ContinuousAt (fun w=>(q w).F) b:=(continuous_apply 1).continuousAt.comp H
  have L:ContinuousAt (fun w=>(q w).L) b:=(continuous_apply 2).continuousAt.comp H
  have P:ContinuousAt (fun w=>(q w).P) b:=(continuous_apply 3).continuousAt.comp H
  have rh:ContinuousAt (fun w=>(q w).rho) b:=(continuous_apply 5).continuousAt.comp H
  have ex:ContinuousAt (fun w=>E (q w)) b:=L.sub (d.mul_const lam)
  have T:ContinuousAt (fun w=>T (q w)) b:=L.add ((f.const_mul (2*g)).mul (P.pow 2))
  have nd:∀ᶠ w in 𝓝 b,Nondegenerate (q w):=by
    filter_upwards [d.tendsto.eventually_ne N.lapse,f.tendsto.eventually_ne N.speed,
      L.tendsto.eventually_ne N.ell,T.tendsto.eventually_ne N.total] with w d f L T
    exact ⟨d,f,L,N.coupling,N.harmonic,N.angular,T⟩
  obtain ⟨a,m,c⟩:=regular_normalized_potentials g lam (x b) N
  have A:ContinuousAt (fun w=>deformedV11normalized (q w)) b:=a.continuousAt.comp H
  have B:ContinuousAt (fun w=>correctedV12 (q w)) b:=m.continuousAt.comp H
  have S:ContinuousAt (fun w=>scalarShiftMixCoeff (q w)) b:=by
    have a:=((f.const_mul 2).add (rh.mul ex)).div (L.mul T) (mul_ne_zero N.ell N.total)
    have c:=(rh.const_mul lam).div (L.const_mul (lam+2)) (mul_ne_zero N.angular N.ell)
    convert ((d.const_mul (g*lam)).mul (a.add c)) using 1
    funext w
    dsimp [scalarShiftMixCoeff,q,fromCoordinates,Pi.div_def]
    ring
  have rb:ContinuousAt (fun w=>robinBhat (q w) (theta w)) b:=(f.const_mul (-2*g)).mul Th
  have Mixed:ContinuousAt (fun w=>robinV12 (q w) (theta w)) b:=by
    apply (B.add ((rb.mul (P.pow 3)).mul S)).congr_of_eventuallyEq
    filter_upwards [nd] with w H
    exact robin_mixed_exact_difference (q w) (theta w) H.lapse H.speed H.ell H.coupling H.angular H.total
  have Y:ContinuousAt (fun w=>(x w,theta w)) b:=H.prodMk Th
  have cs:ContinuousAt (fun w=>robinV22scaled (q w) (theta w)) b:=
    ContinuousAt.comp (f:=fun w:X=>(x w,theta w)) (x:=b) (robin_scalar_smooth g lam (x b,theta b) N).continuousAt Y
  have C0:ContinuousAt (fun w=>robinV22scaled (q w) (theta w)+(-2*g)*(q w).F*(tau w+(theta w)^2)) b:=
    cs.add ((f.const_mul (-2*g)).mul (Ta.add (Th.pow 2)))
  have dif:ContinuousAt (fun w=>robinV22scaleJet (q w) (theta w) (tau w)) b:=by
    apply C0.congr
    apply Eventually.of_forall
    intro w
    have ge:(q w).gamma=g:=rfl
    rw [exact_scalar_robin_scale_jet,ge]
  have lead:ContinuousAt (fun w=>gramLeading (q w)) b:=by
    convert (((d.pow 2).const_mul (2*lam*(lam+2))).div (L.pow 2) (pow_ne_zero _ N.ell)) using 1
    funext w
    dsimp [gramLeading,q,fromCoordinates,Pi.div_def]
    ring
  have mix:ContinuousAt (fun w=>gramMix (q w) (r w)) b:=by
    convert (((d.const_mul lam).mul P).div (R.mul L) (mul_ne_zero rn N.ell)) using 1
    funext w
    dsimp [gramMix,q,fromCoordinates,Pi.div_def]
    ring
  exact ⟨f.mul A,(R.mul f).mul Mixed,(f.mul (R.pow 2)).mul dif,lead,mix⟩

#print axioms joint_normalized_robin_interior_continuity
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

