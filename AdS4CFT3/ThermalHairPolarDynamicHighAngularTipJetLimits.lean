import AdS4CFT3.ThermalHairPolarDynamicHighAngularTipLimits

/-!
# Joint convergence of the horizon-regular physical shift jets

These limits use h=qforce/F, so the potentially singular
background Pdot formula is never evaluated at F=0.
Other radial jets retain their original finite formula.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular.Tip
open Set Filter
open scoped Topology
variable {ι:Type*} {f:Filter ι} {A:ι→TipBackground} {A0:TipBackground} {n:ι→ℝ}

theorem joint_tip_p_dot (J:JointTip f A A0 n):
    Tendsto (fun i=>pDotTip (A i)) f (𝓝 (pDotTip A0)):=
  J.h.neg.add ((J.g.mul (J.P.pow 3)).mul J.rho)

theorem joint_tip_total_dot (J:JointTip f A A0 n) (d0:A0.d≠0):
    Tendsto (fun i=>totalDotTip (A i) (n i)) f (𝓝 (totalDotTip A0 0)):=by
  let B:=joint_tip_background J d0
  have ld:=joint_ell_dot B
  have fd:=joint_f_dot B
  have p:=joint_tip_p_dot J
  exact ld.add (((J.n0.const_mul 2).mul J.g).mul ((fd.mul (J.P.pow 2)).add
    (((J.F.const_mul 2).mul J.P).mul p)))

theorem joint_tip_dload_dot (J:JointTip f A A0 n) (d0:A0.d≠0):
    Tendsto (fun i=>dLoadDotTip (A i) (n i)) f (𝓝 (dLoadDotTip A0 0)):=by
  let B:=joint_tip_background J d0
  have l:=joint_ell B
  have ld:=joint_ell_dot B
  have p:=joint_tip_p_dot J
  have d:=joint_d_dot B
  have fd:=joint_f_dot B
  have e:=joint_e_dot B
  have q:=joint_q_dot B
  have r:=joint_rho_dot B
  have a:=joint_angular_factor B
  have F:= (J.F.const_mul 4).add (J.e.mul J.rho)
  exact ((((p.mul l).mul F).add ((J.P.mul ld).mul F)).add
    ((J.P.mul l).mul (((fd.const_mul 4).add (e.mul J.rho)).add (J.e.mul r)))).sub
    (a.mul ((((d.mul J.P).mul J.F).add ((J.d.mul p).mul J.F)).add ((J.d.mul J.P).mul fd))) |>.sub
    ((((q.mul J.d).mul l).add ((B.Q.mul d).mul l)).add ((B.Q.mul J.d).mul ld))

theorem joint_tip_form_jets (J:JointTip f A A0 n) (d0:A0.d≠0):
    Tendsto (fun i=>kDotTip (A i) (n i)) f (𝓝 (kDotTip A0 0)) ∧
      Tendsto (fun i=>dFormDotTip (A i) (n i)) f (𝓝 (dFormDotTip A0 0)):=by
  let B:=joint_tip_background J d0
  have t0:totalBar (background A0) 0≠0:=by simpa [totalBar,ellBar,background] using d0
  have t:=joint_total B
  have l:=joint_ell B
  have ld:=joint_ell_dot B
  have td:=joint_tip_total_dot J d0
  have d:=joint_dload B
  have dd:=joint_tip_dload_dot J d0
  exact ⟨((J.g.const_mul 2).mul ((ld.mul t).sub (l.mul td))).div (t.pow 2) (pow_ne_zero _ t0),
    ((J.g.const_mul (-2)).mul ((dd.mul t).sub (d.mul td))).div (t.pow 2) (pow_ne_zero _ t0)⟩

theorem joint_tip_a_shift (J:JointTip f A A0 n) (d0:A0.d≠0):
    Tendsto (fun i=>aBar (background (A i)) (n i)) f (𝓝 (aBar (background A0) 0)) ∧
      Tendsto (fun i=>aDotBar (background (A i)) (n i)) f (𝓝 (aDotBar (background A0) 0)):=by
  let B:=joint_tip_background J d0
  have l0:ellBar (background A0) 0≠0:=by simpa [ellBar,background] using d0
  have l:=joint_ell B
  have ld:=joint_ell_dot B
  have d:=joint_d_dot B
  have N:=joint_angular_factor B
  exact ⟨((J.d.pow 3).neg.mul N).div (l.pow 2) (pow_ne_zero _ l0),
    (N.neg.mul (((((J.d.pow 2).const_mul 3).mul d).mul l).sub
      (((J.d.pow 3).const_mul 2).mul ld))).div (l.pow 3) (pow_ne_zero _ l0)⟩

theorem joint_tip_c_shift (J:JointTip f A A0 n) (d0:A0.d≠0):
    Tendsto (fun i=>c1 (A i) (n i)) f (𝓝 (c1 A0 0)) ∧
      Tendsto (fun i=>cDotTip (A i) (n i)) f (𝓝 (cDotTip A0 0)):=by
  let B:=joint_tip_background J d0
  have l0:ellBar (background A0) 0≠0:=by simpa [ellBar,background] using d0
  have l:=joint_ell B
  have ld:=joint_ell_dot B
  have d:=joint_d_dot B
  have fd:=joint_f_dot B
  have p:=joint_tip_p_dot J
  exact ⟨(((J.d.const_mul (-2)).mul J.g).mul J.P).div l l0,
    ((J.g.const_mul (-2)).mul ((((((d.mul J.P).mul J.F).add ((J.d.mul p).mul J.F)).add
      ((J.d.mul J.P).mul fd)).mul l).sub (((J.d.mul J.P).mul J.F).mul ld))).div (l.pow 2) (pow_ne_zero _ l0)⟩

theorem joint_tip_extra_load_dot (J:JointTip f A A0 n) (d0:A0.d≠0):
    Tendsto (fun i=>extraLoadDotTip (A i)) f (𝓝 (extraLoadDotTip A0)):=by
  let B:=joint_tip_background J d0
  have d:=joint_d_dot B
  have fd:=joint_f_dot B
  have p:=joint_tip_p_dot J
  have q:=joint_q_dot B
  exact ((J.g.pow 2).const_mul 4).mul ((((((d.mul J.F).mul J.P).add ((J.d.mul fd).mul J.P)).add
    ((J.d.mul J.F).mul p)).mul (B.Q.sub (J.P.const_mul 3))).add
      (((J.d.mul J.F).mul J.P).mul (q.sub (p.const_mul 3))))

theorem joint_tip_b_shift {theta tau:ι→ℝ} {theta0 tau0:ℝ}
    (J:JointTip f A A0 n) (d0:A0.d≠0) (T:Tendsto theta f (𝓝 theta0)) (D:Tendsto tau f (𝓝 tau0)):
    Tendsto (fun i=>b1 (A i) (n i) (theta i)) f (𝓝 (b1 A0 0 theta0)) ∧
      Tendsto (fun i=>bDotTip (A i) (n i) (theta i) (tau i)) f (𝓝 (bDotTip A0 0 theta0 tau0)):=by
  let B:=joint_tip_background J d0
  have t0:totalBar (background A0) 0≠0:=by simpa [totalBar,ellBar,background] using d0
  have t:=joint_total B
  have td:=joint_tip_total_dot J d0
  have ex:=joint_extra_load B
  have exd:=joint_tip_extra_load_dot J d0
  have fd:=joint_f_dot B
  refine ⟨?_,?_⟩
  · exact ((J.g.const_mul 3).add ((J.n0.mul ((((J.g.pow 2).const_mul 4).mul J.d).mul J.P |>.mul
      (B.Q.sub (J.P.const_mul 3)))).div t t0)).sub ((J.g.const_mul 2).mul T)
  · exact (((((J.g.const_mul 3).mul fd).add
      ((J.n0.mul ((exd.mul t).sub (ex.mul td))).div (t.pow 2) (pow_ne_zero _ t0))).sub
      (((J.g.const_mul 2).mul fd).mul T)).sub (((J.g.const_mul 2).mul J.F).mul D))

theorem joint_tip_grav_cancellation (J:JointTip f A A0 n) (d0:A0.d≠0):
    Tendsto (fun i=>cancelTip (A i) (n i)) f (𝓝 (cancelTip A0 0)):=by
  let B:=joint_tip_background J d0
  have l0:ellBar (background A0) 0≠0:=by simpa [ellBar,background] using d0
  have t0:totalBar (background A0) 0≠0:=by simpa [totalBar,ellBar,background] using d0
  have l:=joint_ell B
  have t:=joint_total B
  have h:=joint_hair B
  have a:=joint_angular_factor B
  have H: Tendsto (fun i=>2*(A i).g*(A i).P^2) f (𝓝 (2*A0.g*A0.P^2)):=
    (J.g.const_mul 2).mul (J.P.pow 2)
  exact ((((J.rho.mul (J.d.pow 3)).mul a).div_const 2).mul
    ((H.div (l.pow 2) (pow_ne_zero _ l0)).add
      ((((J.d.add (J.n0.mul h)).mul H).mul ((l.const_mul 2).add (J.n0.mul h))).div
        ((l.pow 2).mul (t.pow 2)) (mul_ne_zero (pow_ne_zero _ l0) (pow_ne_zero _ t0)))))

#print axioms joint_tip_form_jets
#print axioms joint_tip_b_shift
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular.Tip
