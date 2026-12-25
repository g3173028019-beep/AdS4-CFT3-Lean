import AdS4CFT3.ThermalHairPolarDynamicActualPolynomialRay

/-! # Exact restart of the actual exterior polynomial ray

Two real exterior charts based at different ordinary
radii are built from identical physical functions. The
existing original finite radial uniqueness therefore
makes their overlapping solutions literally equal when
the later ray uses the earlier actual Cauchy data.
This permits a fixed absolute matching radius for a
moving-horizon incoming source without any change of
wave normalization or insertion of arbitrary source data.
The polynomial comparison remains valid at zero
frequency as a statement about the original state.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex FiniteTransfer
open scoped Topology

variable {a c h:ℝ} {d s Z φ p:ℝ→ℝ}

theorem actual_real_exterior_rows_restart
    (H:RealExterior a d s Z φ p h) (K:RealExterior c d s Z φ p h)
    (ac:a≤c) (γ l z:ℂ) (v:Cell) {r:ℝ} (cr:c≤r):
    K.chart.solution γ l z (H.chart.solution γ l z v c) r=H.chart.solution γ l z v r:=by
  let w:=H.chart.solution γ l z v
  have W:ContinuousOn w (Ici c):=(RayGeometry.solution_continuousOn H.chart γ l z v).mono (Ici_subset_Ici.mpr ac)
  let P:Traj c r:=⟨fun t=>w t,(continuousOn_iff_continuous_domRestrict.mp (W.mono Icc_subset_Ici_self))⟩
  have J:RadialSolution cr (actualMatrix (K.chart.box r) γ l z) (w c) P:=by
    refine ⟨rfl,?_⟩
    intro t ht
    have at0:a<t:=ac.trans_lt ht.1
    have C:HasDerivAt w (H.chart.row γ l z ⟨t,at0.le⟩ (w t)) t:=(H.chart.cauchy γ l z v).2 t at0
    obtain ⟨D,S,Z0,P0,B,M⟩:=H.realRows ⟨t,at0.le⟩
    obtain ⟨D',S',Z',P',B',M'⟩:=K.realRows ⟨t,ht.1.le⟩
    have E:H.chart.row γ l z ⟨t,at0.le⟩ (w t)=
        actualMatrix (K.chart.box r) γ l z ⟨t,Ioo_subset_Icc_self ht⟩ (P ⟨t,Ioo_subset_Icc_self ht⟩):=by
      rw [matrix_exterior_actual]
      change H.chart.row γ l z ⟨t,at0.le⟩ (w t)=K.chart.row γ l z ⟨t,ht.1.le⟩ (w t)
      rw [RayGeometry.row,RayGeometry.row,D,S,Z0,P0,B,M,D',S',Z',P',B',M']
    apply (C.congr_deriv E).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact extRad_at P (Ioo_subset_Icc_self hu)
  let x:Icc c r:=⟨r,cr,le_rfl⟩
  exact (K.chart.box_value cr γ l z (w c) x).trans
    (congrArg (fun Q:Traj c r=>Q x) ((K.chart.chosen_row cr γ l z (w c)).unique J))

theorem actual_real_physical_boundary_restart
    (H:RealExterior a d s Z φ p h) (K:RealExterior c d s Z φ p h)
    (ac:a≤c) (γ l z:ℂ) (v:Cell):
    EqOn (fun r=>physicalState r (K.chart.solution γ l z (H.chart.solution γ l z v c) r))
      (fun r=>physicalState r (H.chart.solution γ l z v r)) (Ici c):=by
  intro r hr
  exact congrArg (physicalState r) (actual_real_exterior_rows_restart H K ac γ l z v hr)

#print axioms actual_real_exterior_rows_restart
#print axioms actual_real_physical_boundary_restart
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
