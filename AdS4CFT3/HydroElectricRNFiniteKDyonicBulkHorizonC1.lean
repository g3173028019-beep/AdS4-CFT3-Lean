import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkCombinedMaxwell
/-!
# Genuine closed-horizon C¹ Maxwell pairs under Hodge rotation

The physical metric and original gauge readout are C² at
nonzero frequency. Their lower field and raised density
therefore admit continuous first radial derivatives through
the regular EF tip, without dividing f. Show this directly
for the combined actual electric profile and its magnetic
rotation. The local A_x=0 representative is then C¹ and
has genuine one-sided horizon derivatives.
-/
noncomputable section
set_option maxHeartbeats 400000
open Set Filter Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar Polar.ComponentCompat Polar.Extremal ExtremalAxial

def RadialC1 (F:ℝ→ℂ):Prop:=
  ∃D:ℝ→ℂ,ContinuousOn F (Ioc 0 1)∧ContinuousOn D (Ioc 0 1)∧
    ∀u∈Ioo (0:ℝ) 1,HasDerivAt F (D u) u

lemma RadialC1.horizon {F:ℝ→ℂ} (H:RadialC1 F):
    ∃D:ℝ→ℂ,ContinuousOn F (Ioc 0 1)∧ContinuousOn D (Ioc 0 1)∧
      (∀u∈Ioo (0:ℝ) 1,HasDerivAt F (D u) u)∧HasDerivWithinAt F (D 1) (Iic 1) 1:=by
  obtain ⟨D,C,E,H⟩:=H
  exact ⟨D,C,E,H,horizon_derivative C E H⟩

lemma RadialC1.of_C2 {F:ℝ→ℂ} (H:RadialC2 F):RadialC1 F:=by
  obtain ⟨D,E,C,CD,CE,H,J⟩:=H
  exact ⟨D,C,CD,H⟩

lemma RadialC1.slope_of_C2 {F:ℝ→ℂ} (H:RadialC2 F):
    ∃D:ℝ→ℂ,RadialC1 D∧(∀u∈Ioo (0:ℝ) 1,HasDerivAt F (D u) u):=by
  obtain ⟨D,E,C,CD,CE,H,J⟩:=H
  exact ⟨D,⟨E,CD,CE,J⟩,H⟩

lemma RadialC1.const (a:ℂ):RadialC1 (fun _=>a):=
  ⟨fun _=>0,continuousOn_const,continuousOn_const,fun u U=>hasDerivAt_const u a⟩
lemma RadialC1.add {F G:ℝ→ℂ} (H:RadialC1 F) (J:RadialC1 G):RadialC1 (fun u=>F u+G u):=by
  obtain ⟨D,C,E,A⟩:=H
  obtain ⟨Q,B,I,T⟩:=J
  exact ⟨fun u=>D u+Q u,C.add B,E.add I,fun u U=>(A u U).add (T u U)⟩
lemma RadialC1.neg {F:ℝ→ℂ} (H:RadialC1 F):RadialC1 (fun u=> -F u):=by
  obtain ⟨D,C,E,A⟩:=H
  exact ⟨fun u=> -D u,C.neg,E.neg,fun u U=>(A u U).neg⟩
lemma RadialC1.sub {F G:ℝ→ℂ} (H:RadialC1 F) (J:RadialC1 G):RadialC1 (fun u=>F u-G u):=by
  obtain ⟨D,C,E,A⟩:=H
  obtain ⟨Q,B,I,T⟩:=J
  exact ⟨fun u=>D u-Q u,C.sub B,E.sub I,fun u U=>(A u U).sub (T u U)⟩
lemma RadialC1.mul {F G:ℝ→ℂ} (H:RadialC1 F) (J:RadialC1 G):RadialC1 (fun u=>F u*G u):=by
  obtain ⟨D,C,E,A⟩:=H
  obtain ⟨Q,B,I,T⟩:=J
  exact ⟨fun u=>D u*G u+F u*Q u,C.mul B,(E.mul B).add (C.mul I),
    fun u U=>(A u U).fun_mul (T u U)⟩
lemma RadialC1.const_mul {F:ℝ→ℂ} (H:RadialC1 F) (a:ℂ):RadialC1 (fun u=>a*F u):=
  (RadialC1.const a).mul H
lemma RadialC1.div_const {F:ℝ→ℂ} (H:RadialC1 F) (a:ℂ):RadialC1 (fun u=>F u/a):=by
  obtain ⟨D,C,E,H⟩:=H
  exact ⟨fun u=>D u/a,C.div_const _,E.div_const _,fun u U=>(H u U).div_const _⟩

structure TwoC1 (T:ℝ→Two):Prop where
  vu:RadialC1 (fun u=>(T u).vu)
  vx:RadialC1 (fun u=>(T u).vx)
  vy:RadialC1 (fun u=>(T u).vy)
  xy:RadialC1 (fun u=>(T u).xy)
  yu:RadialC1 (fun u=>(T u).yu)
  ux:RadialC1 (fun u=>(T u).ux)

lemma TwoC1.lin {T U:ℝ→Two} (A:TwoC1 T) (B:TwoC1 U) (c b:ℂ):
    TwoC1 (fun u=>lin c b (T u) (U u)):=
  ⟨(A.vu.const_mul c).add (B.vu.const_mul b),(A.vx.const_mul c).add (B.vx.const_mul b),
    (A.vy.const_mul c).add (B.vy.const_mul b),(A.xy.const_mul c).add (B.xy.const_mul b),
    (A.yu.const_mul c).add (B.yu.const_mul b),(A.ux.const_mul c).add (B.ux.const_mul b)⟩
lemma TwoC1.swap {T:ℝ→Two} (A:TwoC1 T):TwoC1 (fun u=>swap (T u)):=
  ⟨A.xy,A.yu,A.ux,A.vu,A.vx,A.vy⟩

structure PairC1 (P:ℝ→Pair):Prop where
  F:TwoC1 (fun u=>(P u).F)
  J:TwoC1 (fun u=>(P u).J)

theorem PairC1.rotate {P:ℝ→Pair} (A:PairC1 P) (c b:ℂ):
    PairC1 (fun u=>rotate c b (P u)):=
  ⟨A.F.lin A.J.swap c (-b),A.J.lin A.F.swap c b⟩

theorem rotated_potential_horizon_C1 {P:ℝ→Pair} (A:PairC1 P) (c b k:ℂ):
    let Q:=fun u=>potentialOfTwo k (rotate c b (P u)).F
    RadialC1 (fun u=>(Q u).v)∧RadialC1 (fun u=>(Q u).u)∧
    RadialC1 (fun u=>(Q u).x)∧RadialC1 (fun u=>(Q u).y):=by
  have H:=(A.rotate c b).F
  exact ⟨H.vx.neg.div_const k,H.ux.neg.div_const k,RadialC1.const 0,H.xy.div_const k⟩

structure CombinedPairC1Data (f:ℝ→ℂ) (p d:ℝ→EFComponents) (t e:ℝ→AxialEFComponents):Prop where
  fC:RadialC1 f
  vu:RadialC1 (fun u=>(p u).vu)
  uu:RadialC1 (fun u=>(p u).uu)
  vz:RadialC1 (fun u=>(p u).vz)
  gv:RadialC1 (fun u=>(p u).gaugeV)
  gu:RadialC1 (fun u=>(p u).gaugeU)
  gvD:RadialC1 (fun u=>(d u).gaugeV)
  vy:RadialC1 (fun u=>(t u).vy)
  uy:RadialC1 (fun u=>(t u).uy)
  gy:RadialC1 (fun u=>(t u).gaugeY)
  gyD:RadialC1 (fun u=>(e u).gaugeY)

theorem combined_pair_C1 {f:ℝ→ℂ} {p d:ℝ→EFComponents} {t e:ℝ→AxialEFComponents}
    (B:CombinedPairC1Data f p d t e) (a s k:ℂ):
    PairC1 (fun u=>combinedPair a (f u) s k (p u) (d u) (t u) (e u)):=by
  refine ⟨?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact (B.gu.const_mul s).sub B.gvD
    · simpa [combinedPair,combinedPotential,fieldOfModePotential] using B.gv.const_mul (-k)
    · exact B.gy.const_mul s
    · exact B.gy.const_mul k
    · exact B.gyD.neg
    · simpa [combinedPair,combinedPotential,fieldOfModePotential] using B.gu.const_mul (-k)
  · exact ⟨((B.gvD.sub (B.gu.const_mul s)).sub (B.vu.const_mul a)).add
      (((B.fC.const_mul a).mul B.uu).div_const 2),
      B.gu.const_mul k,B.gyD.neg.add (B.uy.const_mul a),B.gy.const_mul k,
      ((B.gy.const_mul s).add (B.vy.const_mul a)).sub (B.fC.mul B.gyD),
      ((B.vz.const_mul (-a)).add (B.gv.const_mul k)).sub ((B.fC.const_mul k).mul B.gu)⟩

theorem actual_combined_pair_horizon_extension (F:ExtremePhysicalFamily) {s:ℂ}
    (S:0≤s.re) (s0:s≠0) {ψ ψd v vd Y DY A:ℝ→ℂ} {D DD:ℝ→EFComponents}
    {E EE:ℝ→AxialEFComponents} {n:ℝ}
    (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd)
    (P:ActualEFComponentJets (extremeEFInput F s ψ ψd v vd) D DD)
    (T:ActualAxialEFCovariant (F.μ*F.q) n s Y DY A)
    (J:ActualAxialEFJets (F.μ*F.q) n s Y DY A E EE) (c b:ℂ):
    let C:=combinedPhysicalPair F s ψ ψd v vd D n Y DY A E
    ∃Q:ℝ→Pair,PairC1 Q∧EqOn Q (fun u=>rotate c b (C u)) (Ioo 0 1)∧
      let G:=fun u=>potentialOfTwo F.k (Q u).F
      RadialC1 (fun u=>(G u).v)∧RadialC1 (fun u=>(G u).u)∧
        RadialC1 (fun u=>(G u).x)∧RadialC1 (fun u=>(G u).y):=by
  let p:=(extremeEFInput F s ψ ψd v vd).output
  let t:=axialPhysicalEF (F.μ*F.q) n s Y DY A
  have C:=extreme_ef_input_c2_ok F S s0 L
  obtain ⟨p1,p2,p3,p4,p5,p6⟩:=all_ef_c2 C
  have q1:RadialC2 (fun u=>(t u).vy):=T.metricC2 0 3
  have q2:RadialC2 (fun u=>(t u).uy):=T.metricC2 1 3
  have q3:RadialC2 (fun u=>(t u).gaugeY):=T.gaugeC2 3
  obtain ⟨D1,Dc,D1D⟩:=RadialC1.slope_of_C2 p5
  obtain ⟨E1,Ec,E1D⟩:=RadialC1.slope_of_C2 q3
  let D':ℝ→EFComponents:=fun u=>{D u with gaugeV:=D1 u}
  let E':ℝ→AxialEFComponents:=fun u=>{E u with gaugeY:=E1 u}
  have R:CombinedPairC1Data (fun u=>(f 3 u:ℂ)) p D' t E':=
    ⟨RadialC1.of_C2 (physical_f_c2 3),RadialC1.of_C2 p2,RadialC1.of_C2 p3,RadialC1.of_C2 p4,
      RadialC1.of_C2 p5,RadialC1.of_C2 p6,Dc,RadialC1.of_C2 q1,RadialC1.of_C2 q2,RadialC1.of_C2 q3,Ec⟩
  let C':=combinedPhysicalPair F s ψ ψd v vd D' n Y DY A E'
  have C1:PairC1 C':=combined_pair_C1 R 3 s F.k
  refine ⟨fun u=>rotate c b (C' u),C1.rotate c b,?_,rotated_potential_horizon_C1 C1 c b F.k⟩
  intro u U
  have e1:D1 u=(D u).gaugeV:=(D1D u U).unique (P.gaugeD u U 0)
  have e2:E1 u=(E u).gaugeY:=(E1D u U).unique (J.gaugeD u U 3)
  have D0:D' u=D u:=by unfold D';rw [e1] <;>cases D u <;>rfl
  have E0:E' u=E u:=by unfold E';rw [e2] <;>cases E u <;>rfl
  unfold C' combinedPhysicalPair
  dsimp only
  rw [D0,E0]

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
