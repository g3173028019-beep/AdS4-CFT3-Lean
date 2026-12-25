import AdS4CFT3.ThermalHairPolarDynamicHighAngularTipJetLimits

/-!
# Uniform joint near-horizon high-harmonic positivity

For a finite positive lapse and coupling, finite positive
inverse square radius and a finite strong KG force quotient,
the exact angular matrix remains positive jointly near
the nonextremal horizon and n=0. The limit permits F=0;
one must retain F>0 on the exterior sequence to identify
the regular extension with the true original matrix.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular.Tip
open Set Filter
open scoped Topology
variable {ι:Type*} {f:Filter ι} {A:ι→TipBackground} {A0:TipBackground} {n:ι→ℝ}

theorem joint_tip_grav_potential (J:JointTip f A A0 n) (d0:A0.d≠0) (g0:A0.g≠0):
    Tendsto (fun i=>gTip (A i) (n i)) f (𝓝 (gTip A0 0)):=by
  let B:=joint_tip_background J d0
  have t0:totalBar (background A0) 0≠0:=by simpa [totalBar,ellBar,background] using d0
  have t:=joint_total B
  obtain ⟨a,ad⟩:=joint_tip_a_shift J d0
  obtain ⟨c,_⟩:=joint_tip_c_shift J d0
  obtain ⟨_,G⟩:=joint_tip_grav J d0
  obtain ⟨_,_,d3,_⟩:=joint_tip_drifts J d0 g0
  obtain ⟨_,k2,k3⟩:=joint_tip_kinetic J d0 g0
  have W:=joint_tip_grav_cancellation J d0
  have base:=((J.d.pow 3).mul (joint_angular_factor B)).div (t.pow 2) (pow_ne_zero _ t0)
  have mix:=(((((J.n0.const_mul 2).mul J.d).mul J.g).mul J.P).div t t0).mul G
  exact ((((((base.add mix).add ad).sub a).add ((c.const_mul 2).mul d3)).sub
    ((((J.rho.const_mul 2).mul k2).mul a).mul c)).sub (((J.n0.mul J.F).mul k3).mul (c.pow 2))).add W

theorem joint_tip_mixed_potential {theta tau:ι→ℝ} {theta0 tau0:ℝ}
    (J:JointTip f A A0 n) (d0:A0.d≠0) (g0:A0.g≠0)
    (T:Tendsto theta f (𝓝 theta0)) (D:Tendsto tau f (𝓝 tau0)):
    Tendsto (fun i=>mTip (A i) (n i) (theta i)) f (𝓝 (mTip A0 0 theta0)):=by
  let B:=joint_tip_background J d0
  obtain ⟨a,_⟩:=joint_tip_a_shift J d0
  obtain ⟨c,cd⟩:=joint_tip_c_shift J d0
  obtain ⟨b,_⟩:=joint_tip_b_shift J d0 T D
  obtain ⟨G,N⟩:=joint_tip_grav J d0
  obtain ⟨d1,d2,d3,d4⟩:=joint_tip_drifts J d0 g0
  obtain ⟨k1,k2,k3⟩:=joint_tip_kinetic J d0 g0
  obtain ⟨_,d,_,_⟩:=joint_tip_forms J d0 g0
  have k:=joint_kform B d0
  have base:=((J.n0.mul k).mul N).sub (d.mul G)
  have F:=J.n0.mul J.F
  have S:=(((J.rho.mul k1).mul a).mul c).add
    ((J.rho.mul k2).mul ((a.mul b).add (F.mul (c.pow 2)))) |>.add (((F.mul k3).mul c).mul b)
  exact (((((base.add (J.n0.mul (cd.add (J.F.mul c)))).add ((J.rho.mul a).mul d2)).add
    ((F.mul c).mul d4)).add ((J.rho.mul d1).mul c)).add (d3.mul b)).sub S

theorem joint_tip_scalar_potential {theta tau:ι→ℝ} {theta0 tau0:ℝ}
    (J:JointTip f A A0 n) (d0:A0.d≠0) (g0:A0.g≠0)
    (T:Tendsto theta f (𝓝 theta0)) (D:Tendsto tau f (𝓝 tau0)):
    Tendsto (fun i=>sTip (A i) (n i) (theta i) (tau i)) f (𝓝 (sTip A0 0 theta0 tau0)):=by
  let B:=joint_tip_background J d0
  obtain ⟨c,cd⟩:=joint_tip_c_shift J d0
  obtain ⟨b,bd⟩:=joint_tip_b_shift J d0 T D
  obtain ⟨_,d,A',N⟩:=joint_tip_forms J d0 g0
  obtain ⟨v,p⟩:=joint_tip_velocity J d0 g0
  obtain ⟨kd,dd⟩:=joint_tip_form_jets J d0
  obtain ⟨_,d2,_,d4⟩:=joint_tip_drifts J d0 g0
  obtain ⟨k1,k2,k3⟩:=joint_tip_kinetic J d0 g0
  have k:=joint_kform B d0
  have F:=J.n0.mul J.F
  have base:=(((((J.n0.pow 2).mul kd).mul (J.F.pow 2)).mul N).add (k.mul p)).sub
    ((((J.n0.pow 2).mul (dd.add ((J.F.const_mul 2).mul d))).mul J.F).mul A') |>.sub (F.mul d |>.mul v)
  have lin:=((J.n0.const_mul 3).mul J.F).mul b
  have drift:=(((J.n0.const_mul 2).mul J.F).mul (((J.rho.mul c).mul d2).add (b.mul d4)))
  have square:=(((J.rho.mul k1).mul (c.pow 2)).add ((((J.rho.const_mul 2).mul k2).mul b).mul c)).add
    (k3.mul (b.pow 2))
  exact (((base.add (J.n0.mul bd)).add lin).add drift).sub (F.mul square)

theorem joint_tip_angular_positive {theta tau:ι→ℝ} {theta0 tau0:ℝ}
    (J:JointTip f A A0 n) (d0:0<A0.d) (g0:0<A0.g) (r0:0<A0.rho)
    (FP:∀ᶠ i in f,0<(A i).F) (N:∀ᶠ i in f,0≤n i)
    (T:Tendsto theta f (𝓝 theta0)) (D:Tendsto tau f (𝓝 tau0)):
    ∀ᶠ i in f,AngularPositive (background (A i)) (n i) (theta i) (tau i):=by
  let B:=joint_tip_background J d0.ne'
  have H:=denominators_eventually_nonzero B d0 g0
  have G:=joint_tip_grav_potential J d0.ne' g0.ne'
  have M:=joint_tip_mixed_potential J d0.ne' g0.ne' T D
  have S:=joint_tip_scalar_potential J d0.ne' g0.ne' T D
  obtain ⟨a,b⟩:=tip_high_angular_leading_positive A0 theta0 tau0 d0 g0 r0
  have det:∀ᶠ i in f,0<gTip (A i) (n i)*sTip (A i) (n i) (theta i) (tau i)-
    (mTip (A i) (n i) (theta i))^2:=((G.mul S).sub (M.pow 2)).eventually (Ioi_mem_nhds b)
  filter_upwards [H,FP,N,J.d.eventually (Ioi_mem_nhds d0),J.g.eventually (Ioi_mem_nhds g0),
    G.eventually (Ioi_mem_nhds a),det] with i h fp nn dp gp gg ds
  obtain ⟨ga,ma,sa⟩:=tip_potential_regular (A i) (n i) (theta i) (tau i)
    dp.ne' fp.ne' gp.ne' (show 1+2*n i≠0 by positivity) h.1.ne' h.2.1.ne'
  exact ⟨h.1,h.2.1,h.2.2,by rw [ga];exact gg,by rw [ga,ma,sa];exact ds⟩

#print axioms joint_tip_angular_positive
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular.Tip
