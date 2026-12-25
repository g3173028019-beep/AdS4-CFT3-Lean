import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkHorizonC1
/-!
# Genuine Maxwell/Bianchi equations on the future EF horizon

The C¹ rotated exterior pair admits simultaneous genuine
one-sided derivative values at the closed future tip.
The Maxwell divergence and Bianchi rows depend linearly
on those true continuous field and density jets and have
zero open-exterior value. Thus they vanish at the actual
horizon, rather than only for assigned formal tip data.
-/
noncomputable section
set_option maxHeartbeats 400000
open Set Filter Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar.ComponentCompat

structure TwoContinuous (T:ℝ→Two):Prop where
  vu:ContinuousOn (fun u=>(T u).vu) (Ioc 0 1)
  vx:ContinuousOn (fun u=>(T u).vx) (Ioc 0 1)
  vy:ContinuousOn (fun u=>(T u).vy) (Ioc 0 1)
  xy:ContinuousOn (fun u=>(T u).xy) (Ioc 0 1)
  yu:ContinuousOn (fun u=>(T u).yu) (Ioc 0 1)
  ux:ContinuousOn (fun u=>(T u).ux) (Ioc 0 1)

structure ActualTwoHorizonDerivative (T D:ℝ→Two):Prop where
  vu:HasDerivWithinAt (fun u=>(T u).vu) (D 1).vu (Iic 1) 1
  vx:HasDerivWithinAt (fun u=>(T u).vx) (D 1).vx (Iic 1) 1
  vy:HasDerivWithinAt (fun u=>(T u).vy) (D 1).vy (Iic 1) 1
  xy:HasDerivWithinAt (fun u=>(T u).xy) (D 1).xy (Iic 1) 1
  yu:HasDerivWithinAt (fun u=>(T u).yu) (D 1).yu (Iic 1) 1
  ux:HasDerivWithinAt (fun u=>(T u).ux) (D 1).ux (Iic 1) 1

theorem TwoC1.actual_horizon_jet {T:ℝ→Two} (A:TwoC1 T):
    ∃D:ℝ→Two,TwoContinuous T∧TwoContinuous D∧ActualTwoHorizonDerivative T D∧
      (∀u∈Ioo (0:ℝ) 1,ActualTwoDeriv T D u):=by
  obtain ⟨D1,C1,E1,F1,H1⟩:=A.vu.horizon
  obtain ⟨D2,C2,E2,F2,H2⟩:=A.vx.horizon
  obtain ⟨D3,C3,E3,F3,H3⟩:=A.vy.horizon
  obtain ⟨D4,C4,E4,F4,H4⟩:=A.xy.horizon
  obtain ⟨D5,C5,E5,F5,H5⟩:=A.yu.horizon
  obtain ⟨D6,C6,E6,F6,H6⟩:=A.ux.horizon
  exact ⟨fun u=>⟨D1 u,D2 u,D3 u,D4 u,D5 u,D6 u⟩,
    ⟨C1,C2,C3,C4,C5,C6⟩,⟨E1,E2,E3,E4,E5,E6⟩,⟨H1,H2,H3,H4,H5,H6⟩,
    fun u U=>⟨F1 u U,F2 u U,F3 u U,F4 u U,F5 u U,F6 u U⟩⟩

lemma TwoContinuous.entry {T:ℝ→Two} (A:TwoContinuous T) (i j:Fin 4):
    ContinuousOn (fun u=>entry (T u) i j) (Ioc 0 1):=by
  fin_cases i <;>fin_cases j <;>simp [entry]
  all_goals first | exact A.vu | exact A.vx | exact A.vy | exact A.xy | exact A.yu | exact A.ux |
    exact A.vu.neg | exact A.vx.neg | exact A.vy.neg | exact A.xy.neg | exact A.yu.neg | exact A.ux.neg |
    exact continuousOn_const

lemma TwoContinuous.swap {T:ℝ→Two} (A:TwoContinuous T):TwoContinuous (fun u=>swap (T u)):=
  ⟨A.xy,A.yu,A.ux,A.vu,A.vx,A.vy⟩

lemma div_mode_continuous {T D:ℝ→Two} (A:TwoContinuous T) (B:TwoContinuous D) (s k:ℂ) (i:Fin 4):
    ContinuousOn (fun u=>divMode s k (T u) (D u) i) (Ioc 0 1):=
  (((A.entry 0 i).const_mul s).add (B.entry 1 i)).add ((A.entry 2 i).const_mul k)

lemma horizon_zero_of_interior {F:ℝ→ℂ} (C:ContinuousOn F (Ioc 0 1))
    (H:∀u∈Ioo (0:ℝ) 1,F u=0):F 1=0:=by
  have L:Tendsto F (𝓝[<](1:ℝ)) (𝓝 (F 1)):=by
    apply (C 1 (by norm_num)).tendsto.mono_left
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Ioc_self))
  have Z:Tendsto F (𝓝[<](1:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
    exact (H u U).symm
  exact tendsto_nhds_unique L Z

lemma ActualTwoDeriv.unique_of_eqOn {T U D E:ℝ→Two} {u:ℝ}
    (A:ActualTwoDeriv T D u) (B:ActualTwoDeriv U E u) (X:u∈Ioo (0:ℝ) 1)
    (H:EqOn T U (Ioo 0 1)):D u=E u:=by
  have V:∀i j:Fin 4,entry (D u) i j=entry (E u) i j:=by
    intro i j
    have C:HasDerivAt (fun v=>entry (T v) i j) (entry (E u) i j) u:=by
      apply (B.entryD i j).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds X.1 X.2] with v V
      rw [H V]
    exact (A.entryD i j).unique C
  cases h:D u
  cases h':E u
  simp only [Two.mk.injEq]
  exact ⟨by simpa [h,h',AdS4CFT3.Planar.Dyon.entry] using V 0 1,
    by simpa [h,h',AdS4CFT3.Planar.Dyon.entry] using V 0 2,
    by simpa [h,h',AdS4CFT3.Planar.Dyon.entry] using V 0 3,
    by simpa [h,h',AdS4CFT3.Planar.Dyon.entry] using V 2 3,
    by simpa [h,h',AdS4CFT3.Planar.Dyon.entry] using V 3 1,
    by simpa [h,h',AdS4CFT3.Planar.Dyon.entry] using V 1 2⟩

theorem actual_closed_horizon_maxwell_rows {s k:ℂ} {P PD Q:ℝ→Pair}
    (A:ActualMaxwellBianchiOn s k P PD) (C:PairC1 Q) (E:EqOn Q P (Ioo 0 1)):
    ∃D:ℝ→Pair,ActualTwoHorizonDerivative (fun u=>(Q u).F) (fun u=>(D u).F)∧
      ActualTwoHorizonDerivative (fun u=>(Q u).J) (fun u=>(D u).J)∧
      ActualMaxwellBianchiOn s k Q D∧
      (∀i:Fin 4,divMode s k (Q 1).J (D 1).J i=0)∧
      BianchiMode s k (Q 1).F (D 1).F:=by
  obtain ⟨F,FC,FDC,FH,FD⟩:=C.F.actual_horizon_jet
  obtain ⟨J,JC,JDC,JH,JD⟩:=C.J.actual_horizon_jet
  let D:ℝ→Pair:=fun u=>⟨F u,J u⟩
  have HF:∀u∈Ioo (0:ℝ) 1,F u=(PD u).F:=by
    intro u U
    exact (FD u U).unique_of_eqOn (A.deriv u U).F U (fun v V=>congrArg Pair.F (E V))
  have HJ:∀u∈Ioo (0:ℝ) 1,J u=(PD u).J:=by
    intro u U
    exact (JD u U).unique_of_eqOn (A.deriv u U).J U (fun v V=>congrArg Pair.J (E V))
  have M:∀u∈Ioo (0:ℝ) 1,∀i:Fin 4,divMode s k (Q u).J (D u).J i=0:=by
    intro u U i
    change divMode s k (Q u).J (J u) i=0
    rw [E U,HJ u U]
    exact A.Maxwell u U i
  have B:∀u∈Ioo (0:ℝ) 1,BianchiMode s k (Q u).F (D u).F:=by
    intro u U
    change BianchiMode s k (Q u).F (F u)
    rw [E U,HF u U]
    exact A.Bianchi u U
  refine ⟨D,FH,JH,⟨fun u U=>⟨FD u U,JD u U⟩,M,B⟩,?_,?_⟩
  · intro i
    exact horizon_zero_of_interior (div_mode_continuous JC JDC s k i) (fun u U=>M u U i)
  · apply (bianchi_swap_iff s k _ _).mpr
    intro i
    exact horizon_zero_of_interior (div_mode_continuous FC.swap FDC.swap s k i)
      (fun u U=>(bianchi_swap_iff s k _ _).mp (B u U) i)

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
