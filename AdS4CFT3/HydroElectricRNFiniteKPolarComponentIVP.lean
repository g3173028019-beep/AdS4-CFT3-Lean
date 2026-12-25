import AdS4CFT3.HydroElectricRNFiniteKPolarMaxwellReconstruction
import Mathlib.Analysis.ODE.ExistUnique
/-!
# Local component reconstruction solution at every regular radius

The six-component reconstruction is a genuine nonautonomous
affine ODE. A radial clock makes the vector field autonomous
on ℝ×ℂ⁶; at any regular interior point its denominators are
nonzero and smooth. Picard–Lindelöf gives an actual local
trajectory for every initial component vector and C¹ invariant
forcing. This is the local IVP, not yet the singular endpoint
or all-Einstein-equation boundary reconstruction theorem.
-/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

abbrev ComponentVector := ℂ × ℂ × ℂ × ℂ × ℂ × ℂ
abbrev TransportState := ℝ × ComponentVector

def pointVector (v:ComponentVector):ComponentPoint:=
  ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2⟩

def slopeVector (D:ComponentSlope):ComponentVector:=
  (D.S,D.Y,D.T,D.X,D.atField,D.axField)

def transportVector (a K μ q:ℝ) (w:ℂ) (Φ A Ad:ℝ→ℂ) (u:ℝ) (p:ComponentVector):ComponentVector:=
  slopeVector (componentTransport a μ q w u (f a u) (fp a u) (invariantDen a K u)
    (Φ u) (A u) (Ad u) (pointVector p))

def transportFlow (a K μ q:ℝ) (w:ℂ) (Φ A Ad:ℝ→ℂ) (p:TransportState):TransportState:=
  (1,transportVector a K μ q w Φ A Ad p.1 p.2)

lemma complex_c1_div {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g h:E→ℂ} {u:E} (G:ContDiffAt ℝ 1 g u) (H:ContDiffAt ℝ 1 h u) (h0:h u≠0):
    ContDiffAt ℝ 1 (fun x=>g x/h x) u:=by
  simpa only [div_eq_mul_inv,Pi.inv_apply] using G.mul (H.inv h0)

lemma transport_vector_smooth {a K μ q u:ℝ} {w:ℂ} {Φ A Ad:ℝ→ℂ}
    (μ0:μ≠0) (q0:q≠0) (fu:f a u≠0)
    (P:ContDiffAt ℝ 1 Φ u) (V:ContDiffAt ℝ 1 A u) (D:ContDiffAt ℝ 1 Ad u)
    (p:ComponentVector):
    ContDiffAt ℝ 1 (transportFlow a K μ q w Φ A Ad) (u,p):=by
  have μne:(μ:ℂ)≠0:=ofReal_ne_zero.mpr μ0
  have qne:(q:ℂ)≠0:=ofReal_ne_zero.mpr q0
  have fne:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr fu
  have d1:ContDiffAt ℝ 1 (fun x:TransportState=>Φ x.1) (u,p):=P.comp _ contDiffAt_fst
  have d2:ContDiffAt ℝ 1 (fun x:TransportState=>A x.1) (u,p):=V.comp _ contDiffAt_fst
  have d3:ContDiffAt ℝ 1 (fun x:TransportState=>Ad x.1) (u,p):=D.comp _ contDiffAt_fst
  have t:ContDiffAt ℝ 1 (fun x:TransportState=>(x.1:ℂ)) (u,p):=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (u,p) contDiffAt_fst
  have fC:ContDiffAt ℝ 1 (fun x:TransportState=>(f a x.1:ℂ)) (u,p):=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (u,p)
      ((contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_fst.pow 3))).add (contDiffAt_const.mul (contDiffAt_fst.pow 4)))
  have fpC:ContDiffAt ℝ 1 (fun x:TransportState=>(fp a x.1:ℂ)) (u,p):=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (u,p)
      ((contDiffAt_const.mul (contDiffAt_fst.pow 2)).add (contDiffAt_const.mul (contDiffAt_fst.pow 3)))
  have HC:ContDiffAt ℝ 1 (fun x:TransportState=>(invariantDen a K x.1:ℂ)) (u,p):=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (u,p)
      ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)).sub (contDiffAt_const.mul (contDiffAt_fst.pow 2)))
  have s0:ContDiffAt ℝ 1 (fun x:TransportState=>(pointVector x.2).S) (u,p):=by unfold pointVector;fun_prop
  have y0:ContDiffAt ℝ 1 (fun x:TransportState=>(pointVector x.2).Y) (u,p):=by unfold pointVector;fun_prop
  have t0:ContDiffAt ℝ 1 (fun x:TransportState=>(pointVector x.2).T) (u,p):=by unfold pointVector;fun_prop
  have x0:ContDiffAt ℝ 1 (fun x:TransportState=>(pointVector x.2).X) (u,p):=by unfold pointVector;fun_prop
  have at0:ContDiffAt ℝ 1 (fun x:TransportState=>(pointVector x.2).atField) (u,p):=by unfold pointVector;fun_prop
  have ax0:ContDiffAt ℝ 1 (fun x:TransportState=>(pointVector x.2).axField) (u,p):=by unfold pointVector;fun_prop
  have W:ContDiffAt ℝ 1 (fun x:TransportState=>compElectric q w (pointVector x.2)) (u,p):=
    (contDiffAt_const.mul at0).add (contDiffAt_const.mul ax0)
  let Sv:=fun x:TransportState=>sumSlope x.1 (f a x.1) (invariantDen a K x.1) (Φ x.1) (pointVector x.2)
  have S:ContDiffAt ℝ 1 Sv (u,p):=
    (complex_c1_div (t.mul HC) fC fne).mul ((t.mul d1).sub y0)
  let Yv:=fun x:TransportState=>transverseMetricSlope a μ q w (f a x.1) (Sv x) (Ad x.1) (pointVector x.2)
  have Y:ContDiffAt ℝ 1 Yv (u,p):=
    ((d3.div_const _).add (S.div_const 2)).add (complex_c1_div (contDiffAt_const.mul W) fC fne)
  let Xv:=fun x:TransportState=>txSlope q w (f a x.1) (fp a x.1) (Sv x) (pointVector x.2)
  have qf:((q:ℂ)*(f a u:ℂ))≠0:=mul_ne_zero qne fne
  have twof:(2*(f a u:ℂ))≠0:=mul_ne_zero (by norm_num) fne
  have QF:ContDiffAt ℝ 1 (fun x:TransportState=>(q:ℂ)*(f a x.1:ℂ)) (u,p):=contDiffAt_const.mul fC
  have TF:ContDiffAt ℝ 1 (fun x:TransportState=>2*(f a x.1:ℂ)) (u,p):=contDiffAt_const.mul fC
  have X:ContDiffAt ℝ 1 Xv (u,p):=
    ((complex_c1_div fpC fC fne).mul x0).add (contDiffAt_const.mul (((complex_c1_div fpC TF twof).mul s0).sub S))
  let Tv:=fun x:TransportState=>ttSlope a μ q w x.1 (f a x.1) (fp a x.1) (Yv x) (Xv x) (pointVector x.2)
  have T:ContDiffAt ℝ 1 Tv (u,p):=
    ((((complex_c1_div contDiffAt_const QF qf).mul X).sub ((complex_c1_div fpC TF twof).mul t0)).sub
      (complex_c1_div ((contDiffAt_const.mul (t.pow 2)).mul W) QF qf)).sub Y
  have AT:ContDiffAt ℝ 1 (fun x:TransportState=>aTimeSlope μ (A x.1) (pointVector x.2)) (u,p):=
    (d2.neg.add (contDiffAt_const.mul y0)).sub (contDiffAt_const.mul t0)
  have AX:ContDiffAt ℝ 1 (fun x:TransportState=>aLongSlope μ q w (f a x.1) (A x.1) (pointVector x.2)) (u,p):=
    complex_c1_div (((contDiffAt_const.mul d2).add (contDiffAt_const.mul ((s0.div_const 2).sub y0))).add
      (contDiffAt_const.mul x0)) QF qf
  exact contDiffAt_const.prodMk (S.prodMk (Y.prodMk (T.prodMk (X.prodMk (AT.prodMk AX)))))

theorem local_component_ivp {a K μ q u:ℝ} {w:ℂ} {Φ A Ad:ℝ→ℂ}
    (μ0:μ≠0) (q0:q≠0) (fu:f a u≠0)
    (P:ContDiffAt ℝ 1 Φ u) (V:ContDiffAt ℝ 1 A u) (D:ContDiffAt ℝ 1 Ad u)
    (p:ComponentVector):
    ∃g:ℝ→ComponentVector, g u=p ∧ ∃ε>0,
      ∀x∈Ioo (u-ε) (u+ε),
        HasDerivAt g (transportVector a K μ q w Φ A Ad x (g x)) x:=by
  have C:=transport_vector_smooth (K:=K) (w:=w) μ0 q0 fu P V D p
  obtain ⟨G,G0,ε,E,H⟩:=C.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ u
  have g0:(G u).1=u:=congrArg Prod.fst G0
  have gu:u∈Ioo (u-ε) (u+ε):=⟨by linarith,by linarith⟩
  have L:∀x∈Ioo (u-ε) (u+ε),
      HasDerivAt (fun t=>(G t).1) 1 x:=fun x X=>(H x X).fst
  have clk:EqOn (fun x=>(G x).1) id (Ioo (u-ε) (u+ε)):=by
    apply isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
      (fun x X=>(L x X).differentiableAt.differentiableWithinAt)
      differentiable_id.differentiableOn _ gu g0
    intro x X
    rw [(L x X).deriv,deriv_id]
  refine ⟨fun x=>(G x).2,congrArg Prod.snd G0,ε,E,?_⟩
  intro x X
  have h:=(H x X).snd
  change HasDerivAt (fun t=>(G t).2)
    (transportVector a K μ q w Φ A Ad (G x).1 (G x).2) x at h
  have clock:(G x).1=x:=clk X
  rw [clock] at h
  exact h

/-- The local solution can be restricted to the actual RN
exterior and has its unique component transport rows at each
point. This includes zero complex frequency. -/
theorem physical_local_component_ivp {μ q u:ℝ} {w:ℂ} {Φ A Ad:ℝ→ℂ}
    (μ0:0<μ) (hot:μ^2<3) (q0:q≠0) (U:u∈Ioo (0:ℝ) 1)
    (P:ContDiffAt ℝ 1 Φ u) (V:ContDiffAt ℝ 1 A u) (D:ContDiffAt ℝ 1 Ad u)
    (p:ComponentVector):
    let a:=μ^2
    let K:=(μ*q)^2
    ∃g:ℝ→ComponentVector, g u=p ∧ ∃ε>0,
      Ioo (u-ε) (u+ε)⊆Ioo (0:ℝ) 1 ∧
      ∀x∈Ioo (u-ε) (u+ε),
        HasDerivAt g (transportVector a K μ q w Φ A Ad x (g x)) x ∧
        ReconstructionRows a μ q w x (f a x) (fp a x) (invariantDen a K x)
          (Φ x) (A x) (Ad x) (pointVector (g x))
          (componentTransport a μ q w x (f a x) (fp a x) (invariantDen a K x)
            (Φ x) (A x) (Ad x) (pointVector (g x))):=by
  dsimp only
  obtain ⟨g,g0,r,R,H⟩:=local_component_ivp (a:=μ^2) (K:=(μ*q)^2) (w:=w)
    μ0.ne' q0 (exterior_positive (sq_nonneg μ) hot ⟨U.1.le,U.2⟩).ne' P V D p
  let ε:=min r (min u (1-u))
  have E:0<ε:=lt_min R (lt_min U.1 (sub_pos.mpr U.2))
  have rE:ε≤r:=min_le_left _ _
  have e0:ε≤u:=(min_le_right _ _).trans (min_le_left _ _)
  have e1:ε≤1-u:=(min_le_right _ _).trans (min_le_right _ _)
  have Y:Ioo (u-ε) (u+ε)⊆Ioo (0:ℝ) 1:=by
    intro x X
    exact ⟨by linarith [X.1],by linarith [X.2]⟩
  refine ⟨g,g0,ε,E,Y,?_⟩
  intro x X
  have Z:x∈Ioo (u-r) (u+r):=⟨by linarith [X.1],by linarith [X.2]⟩
  have Xp:=Y X
  have ff:=exterior_positive (sq_nonneg μ) hot ⟨Xp.1.le,Xp.2⟩
  have hh:=invariant_den_positive (sq_nonneg μ) hot
    (sq_pos_of_ne_zero (mul_ne_zero μ0.ne' q0)) ⟨Xp.1.le,Xp.2.le⟩
  exact ⟨H x Z,component_transport_spec (ofReal_ne_zero.mpr μ0.ne') (ofReal_ne_zero.mpr q0)
    (ofReal_ne_zero.mpr Xp.1.ne') (ofReal_ne_zero.mpr ff.ne') (ofReal_ne_zero.mpr hh.ne') _⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

