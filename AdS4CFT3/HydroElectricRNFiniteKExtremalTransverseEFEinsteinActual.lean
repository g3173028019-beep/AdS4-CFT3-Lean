import AdS4CFT3.HydroElectricRNFiniteKExtremalTransverseEFEinsteinPhysical
import AdS4CFT3.HydroElectricRNFiniteKExtremalTransverseEFC2
/-!
# Direct odd Einstein rows for the actual extremal physical profile

The true C² metric derivatives are not independent jets:
ordinary derivative uniqueness identifies their first
values with the exact EF shear slopes, and differentiates
the exact shear identity on the whole open exterior.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat

structure ActualAxialEFJets (k n:ℝ) (s:ℂ) (Y DY A:ℝ→ℂ)
    (D DD:ℝ→AxialEFComponents):Prop where
  metricD:∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,
    HasDerivAt (fun v=>axialOddMetric (axialPhysicalEF k n s Y DY A v) i j)
      (axialOddMetric (D u) i j) u
  metricDD:∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,
    HasDerivAt (fun v=>axialOddMetric (D v) i j) (axialOddMetric (DD u) i j) u
  gaugeD:∀u∈Ioo (0:ℝ) 1,∀i:Fin 4,
    HasDerivAt (fun v=>axialOddGauge (axialPhysicalEF k n s Y DY A v) i)
      (axialOddGauge (D u) i) u
  gaugeDD:∀u∈Ioo (0:ℝ) 1,∀i:Fin 4,
    HasDerivAt (fun v=>axialOddGauge (D v) i) (axialOddGauge (DD u) i) u

lemma actual_axial_EF_jets_of_C2 {k n:ℝ} {s:ℂ} {Y DY A:ℝ→ℂ}
    (V:RadialC2 (axialEFVy k s Y DY)) (U:RadialC2 (axialEFUy k Y DY))
    (B:RadialC2 A):∃D DD:ℝ→AxialEFComponents,ActualAxialEFJets k n s Y DY A D DD:=by
  obtain ⟨DV,TV,_,_,_,V1,V2⟩:=V
  obtain ⟨DU,TU,_,_,_,U1,U2⟩:=U
  obtain ⟨DB,TB,_,_,_,B1,B2⟩:=B.const_mul ((n:ℂ)/4)
  let D:ℝ→AxialEFComponents:=fun u=>⟨DV u,DU u,DB u⟩
  let T:ℝ→AxialEFComponents:=fun u=>⟨TV u,TU u,TB u⟩
  refine ⟨D,T,?_,?_,?_,?_⟩
  · intro u U i j
    fin_cases i <;> fin_cases j <;>simp [axialOddMetric,axialPhysicalEF,D] <;>
      first | exact V1 u U | exact U1 u U | exact hasDerivAt_const _ _
  · intro u U i j
    fin_cases i <;> fin_cases j <;>simp [axialOddMetric,D,T] <;>
      first | exact V2 u U | exact U2 u U | exact hasDerivAt_const _ _
  · intro u U i
    fin_cases i <;>simp [axialOddGauge,axialPhysicalEF,D] <;>
      first | exact B1 u U | exact hasDerivAt_const _ _
  · intro u U i
    fin_cases i <;>simp [axialOddGauge,D,T] <;>
      first | exact B2 u U | exact hasDerivAt_const _ _

lemma actual_axial_EF_jet_values {k n:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (B:MixedEF 3 (k^2) (k*n) s Y DY A DA) {D DD:ℝ→AxialEFComponents}
    (J:ActualAxialEFJets k n s Y DY A D DD) {u:ℝ} (U:u∈Ioo 0 1)
    {Z:ℂ} (ZD:HasDerivAt DY Z u):
    D u=axialPhysicalEFSlope k n s (Y u) (DY u) (A u) Z (DA u) u:=by
  obtain ⟨_,_,YD,AD,_,_,_,_⟩:=B.equation u U
  have V:HasDerivAt (axialEFVy k s Y DY) ((D u).vy) u:=by
    simpa [axialOddMetric,axialPhysicalEF] using J.metricD u U 0 3
  have W:HasDerivAt (axialEFUy k Y DY) ((D u).uy) u:=by
    simpa [axialOddMetric,axialPhysicalEF] using J.metricD u U 1 3
  have P:HasDerivAt (fun v=>(n:ℂ)/4*A v) ((D u).gaugeY) u:=by
    simpa [axialOddGauge,axialPhysicalEF] using J.gaugeD u U 3
  cases h:D u with
  | mk v w g =>
    have v1:=V.unique (axial_ef_Vy_slope (k:=k) (s:=s) YD ZD)
    have v2:=W.unique (axial_ef_Uy_slope (k:=k) YD ZD)
    have v3:=P.unique (AD.const_mul ((n:ℂ)/4))
    rw [h] at v1 v2 v3
    simp only [axialPhysicalEFSlope] at v1 v2 v3
    dsimp [axialPhysicalEFSlope]
    rw [v1,v2,v3]

lemma actual_axial_EF_shear_identity {k n:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (hk:k≠0) (B:MixedEF 3 (k^2) (k*n) s Y DY A DA) {D DD:ℝ→AxialEFComponents}
    (J:ActualAxialEFJets k n s Y DY A D DD) {u:ℝ} (U:u∈Ioo 0 1):
    (D u).vy-s*axialEFUy k Y DY u= -(k:ℂ)*(u:ℂ)*Y u+(n:ℂ)*(u:ℂ)^2*A u:=by
  obtain ⟨Z,R,YD,AD,ZD,RD,H,F⟩:=B.equation u U
  rw [actual_axial_EF_jet_values B J U ZD]
  exact axial_ef_shear_identity hk H

theorem actual_axial_EF_three_rows {k n:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (hk:k≠0) (B:MixedEF 3 (k^2) (k*n) s Y DY A DA) {D DD:ℝ→AxialEFComponents}
    (J:ActualAxialEFJets k n s Y DY A D DD) {u:ℝ} (U:u∈Ioo 0 1):
    let b:=axialEFBackground k s u
    let e:=axialPhysicalEF k n s Y DY A u
    axialOddEinstein b s (I*(k:ℂ)) e (D u) (DD u) 0 3=0∧
    axialOddEinstein b s (I*(k:ℂ)) e (D u) (DD u) 1 3=0∧
    axialOddEinstein b s (I*(k:ℂ)) e (D u) (DD u) 2 3=0:=by
  obtain ⟨Z,R,YD,AD,ZD,RD,H,F⟩:=B.equation u U
  have V:HasDerivAt (fun v=>(D v).vy) ((DD u).vy) u:=by
    simpa [axialOddMetric] using J.metricDD u U 0 3
  have L:HasDerivAt (axialEFUy k Y DY) ((D u).uy) u:=by
    simpa [axialOddMetric,axialPhysicalEF] using J.metricD u U 1 3
  have W:=V.fun_sub (L.const_mul s)
  have clock:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 u:=(hasDerivAt_id' u).ofReal_comp
  have C:HasDerivAt (fun v:ℝ=> -(k:ℂ)*(v:ℂ)*Y v+(n:ℂ)*(v:ℂ)^2*A v)
      (-(k:ℂ)*(Y u+(u:ℂ)*DY u)+(n:ℂ)*(2*(u:ℂ)*A u+(u:ℂ)^2*DA u)) u:=by
    have C0:=(((clock.fun_mul YD).const_mul (-(k:ℂ))).fun_add
      (((clock.fun_pow 2).fun_mul AD).const_mul (n:ℂ)))
    apply (C0.congr_of_eventuallyEq ?_).congr_deriv
    · norm_num <;>ring
    · filter_upwards [] with v
      ring
  have E:(fun v=>(D v).vy-s*axialEFUy k Y DY v)=ᶠ[𝓝 u]
      (fun v=> -(k:ℂ)*(v:ℂ)*Y v+(n:ℂ)*(v:ℂ)^2*A v):=by
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact actual_axial_EF_shear_identity hk B J X
  have T:=(W.congr_of_eventuallyEq E.symm).unique C
  have Dval:=actual_axial_EF_jet_values B J U ZD
  rw [Dval] at T ⊢
  exact axial_EF_einstein_three_algebra hk U.1.ne' H (DD u) T

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
