import AdS4CFT3.HydroElectricRNFiniteKExtremalTransverseEFEinsteinActual
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialEFReflect
/-!
# Complete actual extremal transverse covariant Einstein-Maxwell family

The same arbitrary-three-source Schwarzschild physical
profile is rephased and transformed by the actual transverse
gauge derivative. Its regular EF metric/one-form have actual
C² radial jets and solve all sixteen directly contracted
covariant Einstein rows and all four actual Maxwell density
divergence rows. The common scaled photon is B=nA/4.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat

theorem actual_axial_EF_all_Maxwell {k n:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (hk:k≠0) (charge:n^2=12) (M:MixedEF 3 (k^2) (k*n) s Y DY A DA)
    {D DD:ℝ→AxialEFComponents} (J:ActualAxialEFJets k n s Y DY A D DD)
    {u:ℝ} (U:u∈Ioo 0 1) (j:Fin 4):
    ∃Q:ℂ,HasDerivAt (fun v=>axialOddDensity 3 (f 3 v:ℂ) s (I*(k:ℂ))
      (axialPhysicalEF k n s Y DY A v) (D v) 1 j) Q u ∧
      s*axialOddDensity 3 (f 3 u:ℂ) s (I*(k:ℂ)) (axialPhysicalEF k n s Y DY A u) (D u) 0 j+
        Q+I*(k:ℂ)*axialOddDensity 3 (f 3 u:ℂ) s (I*(k:ℂ))
          (axialPhysicalEF k n s Y DY A u) (D u) 2 j=0:=by
  obtain ⟨d,Q,V,B,P,E⟩:=actual_axial_EF_Maxwell hk charge M U
  have dEq:D u=d:=by
    have v:HasDerivAt (axialEFVy k s Y DY) ((D u).vy) u:=by
      simpa [axialOddMetric,axialPhysicalEF] using J.metricD u U 0 3
    have w:HasDerivAt (axialEFUy k Y DY) ((D u).uy) u:=by
      simpa [axialOddMetric,axialPhysicalEF] using J.metricD u U 1 3
    have b:HasDerivAt (fun x=>(n:ℂ)/4*A x) ((D u).gaugeY) u:=by
      simpa [axialOddGauge,axialPhysicalEF] using J.gaugeD u U 3
    have v':HasDerivAt (axialEFVy k s Y DY) d.vy u:=by
      simpa [axialOddMetric,axialPhysicalEF] using V 0 3
    have w':HasDerivAt (axialEFUy k Y DY) d.uy u:=by
      simpa [axialOddMetric,axialPhysicalEF] using V 1 3
    have b':HasDerivAt (fun x=>(n:ℂ)/4*A x) d.gaugeY u:=by
      simpa [axialOddGauge,axialPhysicalEF] using B 3
    have V0:=v.unique v'
    have W0:=w.unique w'
    have P0:=b.unique b'
    cases H:D u <;>cases d
    simp only [H,AxialEFComponents.mk.injEq] at V0 W0 P0 ⊢
    exact ⟨V0,W0,P0⟩
  by_cases H:j=3
  · subst j
    refine ⟨Q,P.congr_of_eventuallyEq ?_,?_⟩
    · filter_upwards [Ioo_mem_nhds U.1 U.2] with v W
      obtain ⟨_,_,_,AD,_,_,_,_⟩:=M.equation v W
      have G:HasDerivAt (fun x=>(n:ℂ)/4*A x) ((D v).gaugeY) v:=by
        simpa [axialOddGauge,axialPhysicalEF] using J.gaugeD v W 3
      have S:=G.unique (AD.const_mul ((n:ℂ)/4))
      rw [axial_odd_density_components]
      simp [axialOddDensityMatrix,axialPhysicalEF,S]
    · rw [dEq]
      exact E
  · refine ⟨0,?_,?_⟩
    · apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [] with v
      rw [axial_odd_density_components]
      simp [axialOddDensityMatrix,H]
    · rw [axial_odd_density_components,axial_odd_density_components]
      simp [axialOddDensityMatrix,H]

theorem actual_axial_EF_all_Einstein {k n:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (hk:k≠0) (M:MixedEF 3 (k^2) (k*n) s Y DY A DA)
    {D DD:ℝ→AxialEFComponents} (J:ActualAxialEFJets k n s Y DY A D DD)
    {u:ℝ} (U:u∈Ioo 0 1):
    ∀i j:Fin 4,axialOddEinstein (axialEFBackground k s u) s (I*(k:ℂ))
      (axialPhysicalEF k n s Y DY A u) (D u) (DD u) i j=0:=by
  obtain ⟨v,w,z⟩:=actual_axial_EF_three_rows hk M J U
  have a0:(axialEFBackground k s u).a≠0:=by change (3:ℂ)≠0;norm_num
  have x0:(axialEFBackground k s u).x≠0:=ofReal_ne_zero.mpr U.1.ne'
  exact axial_odd_all_einstein_zero (axialEFBackground k s u) s (I*(k:ℂ))
    (axialPhysicalEF k n s Y DY A u) (D u) (DD u) a0 x0 v w z

structure ActualAxialEFCovariant (k n:ℝ) (s:ℂ) (Y DY A:ℝ→ℂ):Prop where
  metricC2:∀i j:Fin 4,RadialC2 (fun u=>axialOddMetric (axialPhysicalEF k n s Y DY A u) i j)
  gaugeC2:∀i:Fin 4,RadialC2 (fun u=>axialOddGauge (axialPhysicalEF k n s Y DY A u) i)
  equations:∃D DD:ℝ→AxialEFComponents,ActualAxialEFJets k n s Y DY A D DD∧
    (∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,axialOddEinstein (axialEFBackground k s u) s (I*(k:ℂ))
      (axialPhysicalEF k n s Y DY A u) (D u) (DD u) i j=0)∧
    (∀u∈Ioo (0:ℝ) 1,∀j:Fin 4,∃Q:ℂ,
      HasDerivAt (fun v=>axialOddDensity 3 (f 3 v:ℂ) s (I*(k:ℂ))
        (axialPhysicalEF k n s Y DY A v) (D v) 1 j) Q u ∧
      s*axialOddDensity 3 (f 3 u:ℂ) s (I*(k:ℂ)) (axialPhysicalEF k n s Y DY A u) (D u) 0 j+
        Q+I*(k:ℂ)*axialOddDensity 3 (f 3 u:ℂ) s (I*(k:ℂ))
          (axialPhysicalEF k n s Y DY A u) (D u) 2 j=0)

theorem actual_axial_covariant_on {k n:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (hk:k≠0) (charge:n^2=12) (S:0≤s.re) (s0:s≠0)
    (M:MixedEF 3 (k^2) (k*n) s Y DY A DA):
    ActualAxialEFCovariant k n s Y DY A:=by
  have cm:(k*n)^2=4*3*k^2:=by rw [mul_pow,charge];ring
  obtain ⟨V,U,B⟩:=ext_axial_ef_c2 (k:=k) (sq_pos_of_ne_zero hk) cm S s0 M
  obtain ⟨D,E,J⟩:=actual_axial_EF_jets_of_C2 (n:=n) V U B
  refine ⟨?_,?_,D,E,J,?_,?_⟩
  · intro i j
    exact ext_axial_all_metric_c2 V U i j
  · intro i
    exact ext_axial_all_maxwell_c2 (B.const_mul ((n:ℂ)/4)) i
  · intro u U
    exact actual_axial_EF_all_Einstein hk M J U
  · intro u U j
    exact actual_axial_EF_all_Maxwell hk charge M J U j

theorem actual_extremal_transverse_full_covariant {k n:ℝ} {s:ℂ}
    (hk:k≠0) (charge:n^2=12) (S:0≤s.re) (s0:s≠0) (T0 X0 A0:ℂ):
    ∃Y DY A DA:ℝ→ℂ,MixedEF 3 (k^2) (k*n) s Y DY A DA ∧
      Y 0=(k:ℂ)*T0+ω s*X0∧A 0=A0∧
      let YS:=fieldSch 3 s Y
      let AS:=fieldSch 3 s A
      let P:=momSch 3 s Y DY
      let Q:=momSch 3 s A DA
      let X:=spaceField 3 s X0 YS
      let T:=timeField 3 k s X0 YS P
      AxialMetric 3 k n s T X AS (timeSlope k n YS AS) (spaceSlope 3 s YS) Q∧
      T 0=T0∧X 0=X0∧AS 0=A0∧
      (∀u∈Ioo (0:ℝ) 1,
        HasDerivAt (axialEFGauge k s X) (axialEFGaugeSlope k s X (spaceSlope 3 s YS) u) u ∧
        inversePhase 3 s u*X u+I*(k:ℂ)*axialEFGauge k s X u=0 ∧
        inversePhase 3 s u*T u+s*axialEFGauge k s X u=axialEFVy k s Y DY u ∧
        inversePhase 3 s u*T u/(f 3 u:ℂ)+axialEFGaugeSlope k s X (spaceSlope 3 s YS) u=axialEFUy k Y DY u ∧
        inversePhase 3 s u*AS u=A u)∧ActualAxialEFCovariant k n s Y DY A:=by
  obtain ⟨Y,DY,A,DA,M,hY,hA,P,T,X,G,W,_,_⟩:=ext_actual_axial_EF_C2 hk charge S s0 T0 X0 A0
  exact ⟨Y,DY,A,DA,M,hY,hA,P,T,X,G,W,actual_axial_covariant_on hk charge S s0 M⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
