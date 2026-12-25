import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusTwoPhysicalCharts
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusChartPolarFourth
/-! # Arbitrary true source amplitudes and fourth jets on two actual charts
Each actual root is source normalized on its own genuine
frequency chart. The two trace values and actual canonical
fourth derivative graph belong to the same physical matrix.
-/
noncomputable section
set_option maxHeartbeats 165000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem actual_two_chart_source_fourth {a K ν:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (ν0:ν≠0)
    (C:TwoPolarCharts a K ha.le hot) {s:ℂ} (P:s∈C.domain) (h z:ℂ):
    let R:=C.densities ν s
    let c:=rootP a K
    let e:=rootM a K
    ∃Y D X Q:ℝ→ℂ,
      RegularFourth a K c s Y D (filledAccel a K c s Y D)
        (masterThird a K c s Y D) (masterFourth a K c s Y D)∧
      RegularFourth a K e s X Q (filledAccel a K e s X Q)
        (masterThird a K e s X Q) (masterFourth a K e s X Q)∧
      robin K c s Y D=sourcePlus a K ν h z∧
      robin K e s X Q=sourceMinus a K ν h z∧
      Y 0= -(3/4:ℂ)*(c:ℂ)*R.energy h z-(ν:ℂ)*(K:ℂ)*R.charge h z+(a:ℂ)*h/2∧
      X 0= -(3/4:ℂ)*(e:ℂ)*R.energy h z-(ν:ℂ)*(K:ℂ)*R.charge h z+(a:ℂ)*h/2:=by
  dsimp only
  let c:=rootP a K
  let e:=rootM a K
  let p:=sourcePlus a K ν h z/chartPolarSource C.plus K c s
  let q:=sourceMinus a K ν h z/chartPolarSource C.minus K e s
  let Y:=chartPolarY C.plus K c s
  let D:=chartPolarD C.plus K c s
  let X:=chartPolarY C.minus K e s
  let Q:=chartPolarD C.minus K e s
  obtain ⟨_,_,Y0,R0⟩:=actual_chart_polar_partner ha hot K0 (roots ha.le K0.le).1 C.plus P.1
  obtain ⟨_,_,X0,T0⟩:=actual_chart_polar_partner ha hot K0 (roots ha.le K0.le).2 C.minus P.2.1
  have A:=actual_chart_polar_scaled_fourth ha hot K0 (roots ha.le K0.le).1 C.plus P.1 p
  have B:=actual_chart_polar_scaled_fourth ha hot K0 (roots ha.le K0.le).2 C.minus P.2.1 q
  have ce:(rootP a K:ℂ)≠(rootM a K:ℂ):=by exact_mod_cast (roots_order ha.le K0.le).2.2.ne'
  have T:=amplitudes (a:=(a:ℂ)) (A:=chartPolarValue C.plus K c s)
    (B:=chartPolarValue C.minus K e s) (ofReal_ne_zero.mpr K0.ne')
      (ofReal_ne_zero.mpr ν0) ce P.2.2.1 P.2.2.2 h z
  have U:C.densities ν s=
    AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.response
      (a:ℂ) (K:ℂ) (ν:ℂ) (c:ℂ) (e:ℂ)
        (chartPolarValue C.plus K c s/chartPolarSource C.plus K c s)
        (chartPolarValue C.minus K e s/chartPolarSource C.minus K e s):=by
    simp only [TwoPolarCharts.densities,chartPolarResponse,neg_div,neg_neg,c,e]
  refine ⟨fun u=>p*Y u,fun u=>p*D u,fun u=>q*X u,fun u=>q*Q u,A,B,?_,?_,?_,?_⟩
  · rw [robin_scale]
    change p*robin K c s Y D=_
    have E:robin K c s Y D=chartPolarSource C.plus K c s:=R0
    rw [E]
    exact div_mul_cancel₀ _ P.2.2.1
  · rw [robin_scale]
    change q*robin K e s X Q=_
    have E:robin K e s X Q=chartPolarSource C.minus K e s:=T0
    rw [E]
    exact div_mul_cancel₀ _ P.2.2.2
  · dsimp only
    have E:Y 0=chartPolarValue C.plus K c s:=Y0
    rw [E]
    simpa only [p,sourcePlus,U,c,e] using T.1.1
  · dsimp only
    have E:X 0=chartPolarValue C.minus K e s:=X0
    rw [E]
    simpa only [q,sourceMinus,U,c,e] using T.2.1

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
