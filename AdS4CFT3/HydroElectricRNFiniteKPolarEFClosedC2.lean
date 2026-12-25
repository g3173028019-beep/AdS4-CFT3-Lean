import AdS4CFT3.HydroElectricRNFiniteKPolarQuadratureGaugeUV
import Mathlib.Analysis.Calculus.Deriv.Pow
/-!
# Two genuine radial derivatives through the future horizon

A regular EF radial function is C² in the following concrete
one-sided sense: it has genuine ordinary first and second
derivatives at every interior radius, and both extend continuously
through the future horizon. The same extension gives actual
left derivatives at the closed endpoint, not merely assigned
boundary jets. These functions form an algebra, closed under
division by a denominator everywhere nonzero on (0,1].
This finite calculus interface transfers actual physical
master fourth derivatives to all metric and Maxwell components.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

def RadialC2 (F:ℝ→ℂ):Prop:=
  ∃D E:ℝ→ℂ,
    ContinuousOn F (Ioc 0 1) ∧ ContinuousOn D (Ioc 0 1) ∧ ContinuousOn E (Ioc 0 1) ∧
    (∀u∈Ioo (0:ℝ) 1,HasDerivAt F (D u) u) ∧
    (∀u∈Ioo (0:ℝ) 1,HasDerivAt D (E u) u)

theorem horizon_derivative {F D:ℝ→ℂ}
    (CF:ContinuousOn F (Ioc 0 1)) (CD:ContinuousOn D (Ioc 0 1))
    (E:∀u∈Ioo (0:ℝ) 1,HasDerivAt F (D u) u):
    HasDerivWithinAt F (D 1) (Iic 1) 1:=by
  let h:=fun x:ℝ=>1-x
  have hD:∀x:ℝ,HasDerivAt h (-1) x:=
    fun x=>((hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
  have hc:Continuous h:=continuous_const.sub continuous_id
  have mp:MapsTo h (Ico (0:ℝ) 1) (Ioc 0 1):=by
    intro x X
    exact ⟨sub_pos.mpr X.2,sub_le_self _ X.1⟩
  have F1:ContinuousOn (F∘h) (Ico 0 1):=CF.comp hc.continuousOn mp
  have D1:ContinuousOn (fun x=>-D (h x)) (Ico 0 1):=(CD.comp hc.continuousOn mp).neg
  have P:∀x∈Ioo (0:ℝ) 1,HasDerivAt (F∘h) (-D (h x)) x:=by
    intro x X
    have X':h x∈Ioo (0:ℝ) 1:=⟨sub_pos.mpr X.2,by unfold h;linarith [X.1]⟩
    apply ((E (h x) X').scomp x (hD x)).congr_deriv
    simp
  have H:=boundary_derivative F1 D1 P
  have mp':MapsTo h (Iic (1:ℝ)) (Ici 0):=by
    intro x X
    change 0≤1-x
    exact sub_nonneg.mpr (show x≤1 from X)
  have H2:=H.scomp_of_eq 1 (hD 1).hasDerivWithinAt mp' (show 0=h 1 by simp [h])
  have e:(F∘h)∘h=F:=by
    funext u
    change F (1-(1-u))=F u
    rw [show 1-(1-u)=u by ring]
  rw [e] at H2
  simpa [h] using H2

theorem RadialC2.horizon_jet {F:ℝ→ℂ} (C:RadialC2 F):
    ∃D E:ℝ→ℂ,
      ContinuousOn F (Ioc 0 1) ∧ ContinuousOn D (Ioc 0 1) ∧ ContinuousOn E (Ioc 0 1) ∧
      HasDerivWithinAt F (D 1) (Iic 1) 1 ∧ HasDerivWithinAt D (E 1) (Iic 1) 1 ∧
      (∀x∈Ioo (0:ℝ) 1,HasDerivAt F (D x) x) ∧
      (∀x∈Ioo (0:ℝ) 1,HasDerivAt D (E x) x):=by
  obtain ⟨D,E,Fc,Dc,Ec,Fd,Dd⟩:=C
  exact ⟨D,E,Fc,Dc,Ec,horizon_derivative Fc Dc Fd,horizon_derivative Dc Ec Dd,Fd,Dd⟩

theorem RadialC2.const (c:ℂ):RadialC2 (fun _:ℝ=>c):=
  ⟨fun _=>0,fun _=>0,continuousOn_const,continuousOn_const,continuousOn_const,
    fun u _=>hasDerivAt_const u c,fun u _=>hasDerivAt_const u 0⟩

theorem RadialC2.clock:RadialC2 (fun u:ℝ=>(u:ℂ)):=
  ⟨fun _=>1,fun _=>0,Complex.continuous_ofReal.continuousOn,continuousOn_const,
    continuousOn_const,fun u _=>clockD u,fun u _=>hasDerivAt_const u 1⟩

theorem RadialC2.add {F G:ℝ→ℂ} (f:RadialC2 F) (g:RadialC2 G):RadialC2 (F+G):=by
  obtain ⟨D,E,FC,DC,EC,FD,ED⟩:=f
  obtain ⟨P,Q,GC,PC,QC,GD,PD⟩:=g
  exact ⟨D+P,E+Q,FC.add GC,DC.add PC,EC.add QC,
    fun u U=>(FD u U).add (GD u U),fun u U=>(ED u U).add (PD u U)⟩

theorem RadialC2.neg {F:ℝ→ℂ} (f:RadialC2 F):RadialC2 (-F):=by
  obtain ⟨D,E,FC,DC,EC,FD,ED⟩:=f
  exact ⟨-D,-E,FC.neg,DC.neg,EC.neg,fun u U=>(FD u U).neg,fun u U=>(ED u U).neg⟩

theorem RadialC2.sub {F G:ℝ→ℂ} (f:RadialC2 F) (g:RadialC2 G):RadialC2 (F-G):=by
  obtain ⟨D,E,FC,DC,EC,FD,ED⟩:=f
  obtain ⟨P,Q,GC,PC,QC,GD,PD⟩:=g
  exact ⟨D-P,E-Q,FC.sub GC,DC.sub PC,EC.sub QC,
    fun u U=>(FD u U).sub (GD u U),fun u U=>(ED u U).sub (PD u U)⟩

theorem RadialC2.mul {F G:ℝ→ℂ} (f:RadialC2 F) (g:RadialC2 G):RadialC2 (F*G):=by
  obtain ⟨D,E,FC,DC,EC,FD,ED⟩:=f
  obtain ⟨P,Q,GC,PC,QC,GD,PD⟩:=g
  refine ⟨D*G+F*P,E*G+(fun u=>2*D u*P u)+F*Q,FC.mul GC,
    (DC.mul GC).add (FC.mul PC),
    ((EC.mul GC).add ((DC.const_mul 2).mul PC)).add (FC.mul QC),?_,?_⟩
  · intro u U
    exact (FD u U).mul (GD u U)
  · intro u U
    apply ((((ED u U).mul (GD u U)).add ((FD u U).mul (PD u U)))).congr_deriv
    simp only [Pi.add_apply,Pi.mul_apply]
    ring

theorem RadialC2.const_mul {F:ℝ→ℂ} (f:RadialC2 F) (c:ℂ):RadialC2 (fun u=>c*F u):=
  (RadialC2.const c).mul f
theorem RadialC2.mul_const {F:ℝ→ℂ} (f:RadialC2 F) (c:ℂ):RadialC2 (fun u=>F u*c):=
  f.mul (RadialC2.const c)
theorem RadialC2.const_add {F:ℝ→ℂ} (f:RadialC2 F) (c:ℂ):RadialC2 (fun u=>c+F u):=
  (RadialC2.const c).add f
theorem RadialC2.add_const {F:ℝ→ℂ} (f:RadialC2 F) (c:ℂ):RadialC2 (fun u=>F u+c):=
  f.add (RadialC2.const c)
theorem RadialC2.const_sub {F:ℝ→ℂ} (f:RadialC2 F) (c:ℂ):RadialC2 (fun u=>c-F u):=
  (RadialC2.const c).sub f
theorem RadialC2.div_const {F:ℝ→ℂ} (f:RadialC2 F) (c:ℂ):RadialC2 (fun u=>F u/c):=by
  obtain ⟨D,E,FC,DC,EC,FD,ED⟩:=f
  exact ⟨fun u=>D u/c,fun u=>E u/c,FC.div_const c,DC.div_const c,EC.div_const c,
    fun u U=>(FD u U).div_const c,fun u U=>(ED u U).div_const c⟩

theorem RadialC2.pow {F:ℝ→ℂ} (f:RadialC2 F) (n:ℕ):RadialC2 (F^n):=by
  induction n with
  | zero =>
    rw [pow_zero]
    exact RadialC2.const 1
  | succ n IH =>
    rw [pow_succ]
    exact IH.mul f

/-- Actual derivative and second derivative of the nonzero
radial reciprocal. -/
theorem RadialC2.inv {F:ℝ→ℂ} (f:RadialC2 F)
    (N:∀u∈Ioc (0:ℝ) 1,F u≠0):RadialC2 (fun u=>(F u)⁻¹):=by
  obtain ⟨D,E,FC,DC,EC,FD,ED⟩:=f
  have C1:ContinuousOn (fun u=> -D u/(F u)^2) (Ioc 0 1):=
    DC.neg.div (FC.pow 2) (fun u U=>pow_ne_zero 2 (N u U))
  have C2:ContinuousOn (fun u=>2*(D u)^2/(F u)^3-E u/(F u)^2) (Ioc 0 1):=
    (((DC.pow 2).const_mul 2).div (FC.pow 3) (fun u U=>pow_ne_zero 3 (N u U))).sub
      (EC.div (FC.pow 2) (fun u U=>pow_ne_zero 2 (N u U)))
  refine ⟨fun u=> -D u/(F u)^2,fun u=>2*(D u)^2/(F u)^3-E u/(F u)^2,
    FC.inv₀ N,C1,C2,?_,?_⟩
  · intro u U
    exact (FD u U).inv (N u ⟨U.1,U.2.le⟩)
  · intro u U
    have n:=N u ⟨U.1,U.2.le⟩
    apply (((ED u U).neg).fun_div ((FD u U).fun_pow 2) (pow_ne_zero 2 n)).congr_deriv
    simp only [Pi.neg_apply]
    field_simp [n]
    ring

theorem RadialC2.div {F G:ℝ→ℂ} (f:RadialC2 F) (g:RadialC2 G)
    (N:∀u∈Ioc (0:ℝ) 1,G u≠0):RadialC2 (fun u=>F u/G u):=by
  have e:(fun u=>F u/G u)=F*(fun u=>(G u)⁻¹):=by funext u;exact div_eq_mul_inv _ _
  rw [e]
  exact f.mul (g.inv N)

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
