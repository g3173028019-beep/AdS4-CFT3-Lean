import AdS4CFT3.ThermalHairPolarDynamicHighAngularLimits

/-!
# Joint limits of physical radial jets and the nonlinear Robin shift
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Filter Set
open scoped Topology
variable {ι:Type*} {f:Filter ι} {B:ι→Background} {B0:Background} {n:ι→ℝ}

theorem joint_d_dot (J:JointLimit f B B0 n):
    Tendsto (fun t=>dDot0 (B t)) f (𝓝 (dDot0 B0)):=
  ((J.g.mul J.d).mul (J.P.pow 2)).mul J.rho

theorem joint_f_dot (J:JointLimit f B B0 n):
    Tendsto (fun t=>fDot0 (B t)) f (𝓝 (fDot0 B0)):=by
  simp only [fDot0,FDot,excess_exact]
  exact J.rho.mul (J.e.sub ((J.g.mul (J.P.pow 2)).mul J.F))

theorem joint_p_dot (J:JointLimit f B B0 n) (f0:B0.F≠0):
    Tendsto (fun t=>pDot0 (B t)) f (𝓝 (pDot0 B0)):=by
  simp only [pDot0,PDot,excess_exact]
  exact ((((J.d.mul J.Q).div J.F f0).sub (J.P.const_mul 2)).sub
    (((J.e.mul J.P).mul J.rho).div J.F f0)).add ((J.g.mul (J.P.pow 3)).mul J.rho)

theorem joint_q_dot (J:JointLimit f B B0 n):
    Tendsto (fun t=>qDot0 (B t)) f (𝓝 (qDot0 B0)):=
  J.Q.add (J.mass.mul J.P)

theorem joint_rho_dot (J:JointLimit f B B0 n):
    Tendsto (fun t=>rhoDot0 (B t)) f (𝓝 (rhoDot0 B0)):=
  J.rho.const_mul (-2)

theorem joint_e_dot (J:JointLimit f B B0 n):
    Tendsto (fun t=>eDot0 (B t)) f (𝓝 (eDot0 B0)):=
  J.e.neg.add (J.d.const_mul 2)

theorem joint_ell_dot (J:JointLimit f B B0 n):
    Tendsto (fun t=>ellDotBar (B t) (n t)) f (𝓝 (ellDotBar B0 0)):=
  (J.n0.mul (joint_e_dot J)).add (joint_d_dot J)

theorem joint_total_dot (J:JointLimit f B B0 n) (f0:B0.F≠0):
    Tendsto (fun t=>totalDotBar (B t) (n t)) f (𝓝 (totalDotBar B0 0)):=
  (joint_ell_dot J).add (((J.n0.const_mul 2).mul J.g).mul
    (((joint_f_dot J).mul (J.P.pow 2)).add (((J.F.const_mul 2).mul J.P).mul (joint_p_dot J f0))))

theorem joint_d_load_dot (J:JointLimit f B B0 n) (f0:B0.F≠0):
    Tendsto (fun t=>dLoadDotBar (B t) (n t)) f (𝓝 (dLoadDotBar B0 0)):=by
  have d:=joint_d_dot J
  have fd:=joint_f_dot J
  have p:=joint_p_dot J f0
  have q:=joint_q_dot J
  have r:=joint_rho_dot J
  have e:=joint_e_dot J
  have l:=joint_ell J
  have ld:=joint_ell_dot J
  have N:=joint_angular_factor J
  have A: Tendsto (fun t=>4*(B t).F+(B t).e*(B t).rho) f (𝓝 (4*B0.F+B0.e*B0.rho)):=
    (J.F.const_mul 4).add (J.e.mul J.rho)
  exact ((((p.mul l).mul A).add ((J.P.mul ld).mul A)).add
    ((J.P.mul l).mul (((fd.const_mul 4).add (e.mul J.rho)).add (J.e.mul r)))).sub
      (N.mul ((((d.mul J.P).mul J.F).add ((J.d.mul p).mul J.F)).add ((J.d.mul J.P).mul fd))) |>.sub
      ((((q.mul J.d).mul l).add ((J.Q.mul d).mul l)).add ((J.Q.mul J.d).mul ld))

theorem joint_form_jets (J:JointLimit f B B0 n) (d0:B0.d≠0) (f0:B0.F≠0):
    Tendsto (fun t=>kDot (B t) (n t)) f (𝓝 (kDot B0 0)) ∧
      Tendsto (fun t=>dFormDot (B t) (n t)) f (𝓝 (dFormDot B0 0)):=by
  have t0:totalBar B0 0≠0:=by simpa [totalBar,ellBar] using d0
  have l:=joint_ell J
  have t:=joint_total J
  have ld:=joint_ell_dot J
  have td:=joint_total_dot J f0
  have d:=joint_dload J
  have dd:=joint_d_load_dot J f0
  exact ⟨((J.g.const_mul 2).mul ((ld.mul t).sub (l.mul td))).div (t.pow 2) (pow_ne_zero _ t0),
    ((J.g.const_mul (-2)).mul ((dd.mul t).sub (d.mul td))).div (t.pow 2) (pow_ne_zero _ t0)⟩

theorem joint_extra_load (J:JointLimit f B B0 n):
    Tendsto (fun t=>extraBload (data (B t) 0)) f (𝓝 (extraBload (data B0 0))):=
  ((((J.g.pow 2).const_mul 4).mul J.d).mul J.F).mul J.P |>.mul (J.Q.sub (J.P.const_mul 3))

theorem joint_extra_load_dot (J:JointLimit f B B0 n) (f0:B0.F≠0):
    Tendsto (fun t=>extraBloadDot (data (B t) 0)) f (𝓝 (extraBloadDot (data B0 0))):=by
  have d:=joint_d_dot J
  have fd:=joint_f_dot J
  have p:=joint_p_dot J f0
  have q:=joint_q_dot J
  exact ((J.g.pow 2).const_mul 4).mul ((((((d.mul J.F).mul J.P).add ((J.d.mul fd).mul J.P)).add
    ((J.d.mul J.F).mul p)).mul (J.Q.sub (J.P.const_mul 3))).add
      (((J.d.mul J.F).mul J.P).mul (q.sub (p.const_mul 3))))

theorem joint_ac_shifts (J:JointLimit f B B0 n) (d0:B0.d≠0) (f0:B0.F≠0):
    Tendsto (fun t=>aBar (B t) (n t)) f (𝓝 (aBar B0 0)) ∧
      Tendsto (fun t=>aDotBar (B t) (n t)) f (𝓝 (aDotBar B0 0)) ∧
      Tendsto (fun t=>c0 (B t) (n t)) f (𝓝 (c0 B0 0)) ∧
      Tendsto (fun t=>cDot (B t) (n t)) f (𝓝 (cDot B0 0)):=by
  have l0:ellBar B0 0≠0:=by simpa [ellBar] using d0
  have l:=joint_ell J
  have ld:=joint_ell_dot J
  have d:=joint_d_dot J
  have fd:=joint_f_dot J
  have p:=joint_p_dot J f0
  have N:=joint_angular_factor J
  refine ⟨?_,?_,?_,?_⟩
  · exact (((J.d.pow 3).neg).mul N).div (l.pow 2) (pow_ne_zero _ l0)
  · exact (N.neg.mul (((((J.d.pow 2).const_mul 3).mul d).mul l).sub
      (((J.d.pow 3).const_mul 2).mul ld))).div (l.pow 3) (pow_ne_zero _ l0)
  · exact ((((J.d.const_mul (-2)).mul J.g).mul J.P).mul J.F).div l l0
  · exact ((J.g.const_mul (-2)).mul ((((((d.mul J.P).mul J.F).add ((J.d.mul p).mul J.F)).add
      ((J.d.mul J.P).mul fd)).mul l).sub (((J.d.mul J.P).mul J.F).mul ld))).div (l.pow 2) (pow_ne_zero _ l0)

theorem joint_b_shifts {theta tau:ι→ℝ} {theta0 tau0:ℝ}
    (J:JointLimit f B B0 n) (d0:B0.d≠0) (f0:B0.F≠0)
    (T:Tendsto theta f (𝓝 theta0)) (D:Tendsto tau f (𝓝 tau0)):
    Tendsto (fun t=>b0 (B t) (n t) (theta t)) f (𝓝 (b0 B0 0 theta0)) ∧
      Tendsto (fun t=>bDot (B t) (n t) (theta t) (tau t)) f (𝓝 (bDot B0 0 theta0 tau0)):=by
  have t0:totalBar B0 0≠0:=by simpa [totalBar,ellBar] using d0
  have t:=joint_total J
  have td:=joint_total_dot J f0
  have e:=joint_extra_load J
  have ed:=joint_extra_load_dot J f0
  have f':=joint_f_dot J
  refine ⟨?_,?_⟩
  · exact (((J.g.const_mul 3).mul J.F).add ((J.n0.mul e).div t t0)).sub
      (((J.g.const_mul 2).mul J.F).mul T)
  · exact (((((J.g.const_mul 3).mul f').add
      ((J.n0.mul ((ed.mul t).sub (e.mul td))).div (t.pow 2) (pow_ne_zero _ t0))).sub
      (((J.g.const_mul 2).mul f').mul T)).sub (((J.g.const_mul 2).mul J.F).mul D))

#print axioms joint_form_jets
#print axioms joint_ac_shifts
#print axioms joint_b_shifts
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
