import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkActualHorizon
/-!
# Exact closed physical EF jet selection

The true polar/axial C² coordinate readouts have continuous
simultaneous derivative and second derivative extensions.
The previously checked open exterior jets are uniquely
identified with these extensions by ordinary derivative
uniqueness. At the future tip the selected slots are the
actual left derivatives, so no arbitrary jet value is used
to evaluate the Einstein equation.
-/
noncomputable section
set_option maxHeartbeats 400000
open Set Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open Polar Polar.ComponentCompat Polar.Extremal ExtremalAxial

structure ClosedScalarJet (p d dd:ℝ→ℂ):Prop where
  valueC:ContinuousOn p (Ioc 0 1)
  slopeC:ContinuousOn d (Ioc 0 1)
  secondC:ContinuousOn dd (Ioc 0 1)
  slope:∀u∈Ioo (0:ℝ) 1,HasDerivAt p (d u) u
  second:∀u∈Ioo (0:ℝ) 1,HasDerivAt d (dd u) u
lemma ClosedScalarJet.tip {p d dd:ℝ→ℂ} (C:ClosedScalarJet p d dd):
    HasDerivWithinAt p (d 1) (Iic 1) 1∧HasDerivWithinAt d (dd 1) (Iic 1) 1:=
  ⟨horizon_derivative C.valueC C.slopeC C.slope,horizon_derivative C.slopeC C.secondC C.second⟩
lemma ClosedScalarJet.of_C2 {p:ℝ→ℂ} (C:RadialC2 p):∃d dd,ClosedScalarJet p d dd:=by
  obtain ⟨d,dd,A,B,C,D,E⟩:=C
  exact ⟨d,dd,A,B,C,D,E⟩
lemma ClosedScalarJet.unique_exterior {p d dd D DD:ℝ→ℂ} (C:ClosedScalarJet p d dd)
    (A:∀u∈Ioo (0:ℝ) 1,HasDerivAt p (D u) u)
    (B:∀u∈Ioo (0:ℝ) 1,HasDerivAt D (DD u) u):EqOn d D (Ioo 0 1)∧EqOn dd DD (Ioo 0 1):=by
  have E:EqOn d D (Ioo 0 1):=fun u U=>(C.slope u U).unique (A u U)
  refine ⟨E,fun u U=>?_⟩
  have F:HasDerivAt d (DD u) u:=(B u U).congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds U.1 U.2] with v V
    exact E V)
  exact (C.second u U).unique F

def polarSlot (p:EFComponents) (i:Fin 6):ℂ:=![p.vv,p.vu,p.uu,p.vz,p.gaugeV,p.gaugeU] i
def axialSlot (p:AxialEFComponents) (i:Fin 3):ℂ:=![p.vy,p.uy,p.gaugeY] i
def polarOfSlots (p:Fin 6→ℂ):EFComponents:=⟨p 0,p 1,p 2,p 3,p 4,p 5⟩
def axialOfSlots (p:Fin 3→ℂ):AxialEFComponents:=⟨p 0,p 1,p 2⟩
lemma polar_slot_of_slots (p:Fin 6→ℂ) (i:Fin 6):polarSlot (polarOfSlots p) i=p i:=by
  fin_cases i <;>rfl
lemma axial_slot_of_slots (p:Fin 3→ℂ) (i:Fin 3):axialSlot (axialOfSlots p) i=p i:=by
  fin_cases i <;>rfl
lemma polar_slots_injective {p q:EFComponents} (E:∀i,polarSlot p i=polarSlot q i):p=q:=by
  cases p;cases q
  simp only [EFComponents.mk.injEq]
  exact ⟨E 0,E 1,E 2,E 3,E 4,E 5⟩
lemma axial_slots_injective {p q:AxialEFComponents} (E:∀i,axialSlot p i=axialSlot q i):p=q:=by
  cases p;cases q
  simp only [AxialEFComponents.mk.injEq]
  exact ⟨E 0,E 1,E 2⟩

structure ClosedPolarJets (p d dd:ℝ→EFComponents):Prop where
  all:∀i,ClosedScalarJet (fun u=>polarSlot (p u) i) (fun u=>polarSlot (d u) i) (fun u=>polarSlot (dd u) i)
structure ClosedAxialJets (p d dd:ℝ→AxialEFComponents):Prop where
  all:∀i,ClosedScalarJet (fun u=>axialSlot (p u) i) (fun u=>axialSlot (d u) i) (fun u=>axialSlot (dd u) i)

lemma polar_slots_c2 {A:EFReadoutInput} (C:EFReadoutC2OK A) (i:Fin 6):
    RadialC2 (fun u=>polarSlot (A.output u) i):=by
  obtain ⟨a,b,c,d,e,f⟩:=all_ef_c2 C
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
lemma axial_slots_c2 {k n:ℝ} {s:ℂ} {Y DY A:ℝ→ℂ} (T:ActualAxialEFCovariant k n s Y DY A) (i:Fin 3):
    RadialC2 (fun u=>axialSlot (axialPhysicalEF k n s Y DY A u) i):=by
  fin_cases i
  · exact T.metricC2 0 3
  · exact T.metricC2 1 3
  · exact T.gaugeC2 3

lemma actual_polar_slot_D {A:EFReadoutInput} {D DD:ℝ→EFComponents} (J:ActualEFComponentJets A D DD)
    {u:ℝ} (U:u∈Ioo 0 1) (i:Fin 6):HasDerivAt (fun v=>polarSlot (A.output v) i) (polarSlot (D u) i) u:=by
  fin_cases i
  · exact J.metricD u U 0 0
  · exact J.metricD u U 0 1
  · exact J.metricD u U 1 1
  · exact J.metricD u U 0 2
  · exact J.gaugeD u U 0
  · exact J.gaugeD u U 1
lemma actual_polar_slot_DD {A:EFReadoutInput} {D DD:ℝ→EFComponents} (J:ActualEFComponentJets A D DD)
    {u:ℝ} (U:u∈Ioo 0 1) (i:Fin 6):HasDerivAt (fun v=>polarSlot (D v) i) (polarSlot (DD u) i) u:=by
  fin_cases i
  · exact J.metricDD u U 0 0
  · exact J.metricDD u U 0 1
  · exact J.metricDD u U 1 1
  · exact J.metricDD u U 0 2
  · exact J.gaugeDD u U 0
  · exact J.gaugeDD u U 1
lemma actual_axial_slot_D {k n:ℝ} {s:ℂ} {Y DY A:ℝ→ℂ} {D DD:ℝ→AxialEFComponents}
    (J:ActualAxialEFJets k n s Y DY A D DD) {u:ℝ} (U:u∈Ioo 0 1) (i:Fin 3):
    HasDerivAt (fun v=>axialSlot (axialPhysicalEF k n s Y DY A v) i) (axialSlot (D u) i) u:=by
  fin_cases i
  · exact J.metricD u U 0 3
  · exact J.metricD u U 1 3
  · exact J.gaugeD u U 3
lemma actual_axial_slot_DD {k n:ℝ} {s:ℂ} {Y DY A:ℝ→ℂ} {D DD:ℝ→AxialEFComponents}
    (J:ActualAxialEFJets k n s Y DY A D DD) {u:ℝ} (U:u∈Ioo 0 1) (i:Fin 3):
    HasDerivAt (fun v=>axialSlot (D v) i) (axialSlot (DD u) i) u:=by
  fin_cases i
  · exact J.metricDD u U 0 3
  · exact J.metricDD u U 1 3
  · exact J.gaugeDD u U 3

theorem actual_polar_closed_jet_pack {A:EFReadoutInput} (C:EFReadoutC2OK A)
    {D DD:ℝ→EFComponents} (J:ActualEFComponentJets A D DD):
    ∃d dd:ℝ→EFComponents,ClosedPolarJets A.output d dd∧EqOn d D (Ioo 0 1)∧EqOn dd DD (Ioo 0 1):=by
  have C2:∀i,∃d dd:ℝ→ℂ,ClosedScalarJet (fun u=>polarSlot (A.output u) i) d dd:=
    fun i=>ClosedScalarJet.of_C2 (polar_slots_c2 C i)
  choose d dd B using C2
  let p:=fun u=>polarOfSlots (fun i=>d i u)
  let q:=fun u=>polarOfSlots (fun i=>dd i u)
  have E:ClosedPolarJets A.output p q:=⟨fun i=>by simpa [p,q,polar_slot_of_slots] using B i⟩
  have F:=fun i=>(E.all i).unique_exterior (fun u U=>actual_polar_slot_D J U i)
    (fun u U=>actual_polar_slot_DD J U i)
  exact ⟨p,q,E,fun u U=>polar_slots_injective (fun i=>(F i).1 U),
    fun u U=>polar_slots_injective (fun i=>(F i).2 U)⟩

theorem actual_axial_closed_jet_pack {k n:ℝ} {s:ℂ} {Y DY A:ℝ→ℂ} (T:ActualAxialEFCovariant k n s Y DY A)
    {D DD:ℝ→AxialEFComponents} (J:ActualAxialEFJets k n s Y DY A D DD):
    ∃d dd:ℝ→AxialEFComponents,ClosedAxialJets (axialPhysicalEF k n s Y DY A) d dd∧
      EqOn d D (Ioo 0 1)∧EqOn dd DD (Ioo 0 1):=by
  have C2:∀i,∃d dd:ℝ→ℂ,ClosedScalarJet (fun u=>axialSlot (axialPhysicalEF k n s Y DY A u) i) d dd:=
    fun i=>ClosedScalarJet.of_C2 (axial_slots_c2 T i)
  choose d dd B using C2
  let p:=fun u=>axialOfSlots (fun i=>d i u)
  let q:=fun u=>axialOfSlots (fun i=>dd i u)
  have E:ClosedAxialJets (axialPhysicalEF k n s Y DY A) p q:=⟨fun i=>by simpa [p,q,axial_slot_of_slots] using B i⟩
  have F:=fun i=>(E.all i).unique_exterior (fun u U=>actual_axial_slot_D J U i)
    (fun u U=>actual_axial_slot_DD J U i)
  exact ⟨p,q,E,fun u U=>axial_slots_injective (fun i=>(F i).1 U),fun u U=>axial_slots_injective (fun i=>(F i).2 U)⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
