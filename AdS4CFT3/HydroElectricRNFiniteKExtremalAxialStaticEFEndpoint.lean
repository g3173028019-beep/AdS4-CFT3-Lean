import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialStaticEFCovariant
/-!
# Physical static three-source exterior covariant solution

The residual spatial shear source is removed by the actual
constant transverse gauge generator. Its true derivative is
zero: no time-frequency denominator has entered. The genuine
Schwarzschild class is uniquely source selected and the
corresponding true EF exterior tensor solves all equations.
Nothing here imposes an inadmissible ordinary tip derivative.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat

def staticAxialGauge (k:ℝ) (X0:ℂ) (_:ℝ):ℂ:=I/(k:ℂ)*X0

theorem static_axial_gauge_equivalent {k:ℝ} (hk:k≠0)
    (X0:ℂ) (Y P:ℝ→ℂ) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (staticAxialGauge k X0) 0 u∧
    staticAxialSpace X0 u+I*(k:ℂ)*staticAxialGauge k X0 u=0∧
    staticAxialTime k Y P u=axialEFVy k 0 Y (staticAxialSlope P) u∧
    staticAxialTime k Y P u/(f 3 u:ℂ)=axialEFUy k Y (staticAxialSlope P) u:=by
  have k0:(k:ℂ)≠0:=ofReal_ne_zero.mpr hk
  have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (Polar.Extremal.ext_f_pos ⟨U.1.le,U.2⟩).ne'
  refine ⟨hasDerivAt_const u _,?_,?_,?_⟩
  · unfold staticAxialSpace staticAxialGauge
    field_simp [k0]
    linear_combination (norm:=ring) X0*I_sq
  · unfold staticAxialTime Z axialEFVy staticAxialSlope
    field_simp [k0,f0] <;>ring
  · unfold staticAxialTime Z axialEFUy staticAxialSlope
    field_simp [k0,f0] <;>ring

structure ActualStaticAxialEFCovariant (k n:ℝ) (Y P A Q:ℝ→ℂ):Prop where
  jets:ActualAxialEFJets k n 0 Y (staticAxialSlope P) A
    (staticAxialEFFirst k n Y P A Q) (staticAxialEFSecond k n Y P A Q)
  einstein:∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,
    axialOddEinstein (axialEFBackground k 0 u) 0 (I*(k:ℂ))
      (axialPhysicalEF k n 0 Y (staticAxialSlope P) A u)
      (staticAxialEFFirst k n Y P A Q u) (staticAxialEFSecond k n Y P A Q u) i j=0
  maxwell:∀u∈Ioo (0:ℝ) 1,∀j:Fin 4,
    let e:=axialPhysicalEF k n 0 Y (staticAxialSlope P) A
    let d:=staticAxialEFFirst k n Y P A Q
    ∃D:ℂ,HasDerivAt (fun v=> axialOddDensity 3 (f 3 v:ℂ) 0 (I*(k:ℂ)) (e v) (d v) 1 j) D u∧
      D+I*(k:ℂ)*axialOddDensity 3 (f 3 u:ℂ) 0 (I*(k:ℂ)) (e u) (d u) 2 j=0

theorem actual_extremal_static_axial_EF_exterior {k n:ℝ} (hk:k≠0) (ch:n^2=12)
    (T0 X0 A0:ℂ):
    ∃Y P A Q:ℝ→ℂ,StaticMixedPair (k^2) (k*n) Y P A Q∧
      Y 0=(k:ℂ)*T0∧A 0=A0∧
      HasDerivWithinAt Y (P 0) (Ici 0) 0∧HasDerivWithinAt A (Q 0) (Ici 0) 0∧
      AxialMetric 3 k n 0 (staticAxialTime k Y P) (staticAxialSpace X0)
        A (timeSlope k n Y A) (spaceSlope 3 0 Y) Q∧
      staticAxialTime k Y P 0=T0∧staticAxialSpace X0 0=X0∧
      (∀u∈Ioo (0:ℝ) 1,
        HasDerivAt (staticAxialGauge k X0) 0 u∧
        staticAxialSpace X0 u+I*(k:ℂ)*staticAxialGauge k X0 u=0∧
        staticAxialTime k Y P u=axialEFVy k 0 Y (staticAxialSlope P) u∧
        staticAxialTime k Y P u/(f 3 u:ℂ)=axialEFUy k Y (staticAxialSlope P) u)∧
      ActualStaticAxialEFCovariant k n Y P A Q∧
      (∀X E B J:ℝ→ℂ,StaticMixedPair (k^2) (k*n) X E B J→
        X 0=(k:ℂ)*T0→B 0=A0→EqOn X Y (Ico 0 1)∧EqOn B A (Ico 0 1)):=by
  obtain ⟨Y,P,A,Q,B,y0,a0,M,T,X,_,_,L⟩:=actual_extremal_axial_static_sources hk ch T0 X0 A0
  obtain ⟨DY,DA⟩:=static_axial_actual_UV_slopes B
  exact ⟨Y,P,A,Q,B,y0,a0,DY,DA,M,T,X,
    fun u U=>static_axial_gauge_equivalent hk X0 Y P U,
    ⟨static_axial_EF_jets hk B,fun u U=>static_axial_EF_all_Einstein (n:=n) hk Y P A Q U,
      fun u U j=>static_axial_EF_all_Maxwell hk ch B U j⟩,L⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
