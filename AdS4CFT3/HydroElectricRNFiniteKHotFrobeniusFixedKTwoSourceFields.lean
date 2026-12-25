import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusFixedKDensity
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusFixedKPolarFourth
/-!
# True arbitrary-source regular fourth jets and both trace rows at fixed K
For each actual point in the simultaneous finite-K analytic
chart with both physical Robin sources nonzero, normalize
the two true analytic tip partners to arbitrary actual
metric/electric invariant sources. Their exact UV trace
values agree with the continued physical density curve.
Both genuine master fourth derivatives are also supplied.
-/
noncomputable section
set_option maxHeartbeats 170000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem actual_fixed_K_two_source_fourth {a K ν:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (ν0:ν≠0)
    {s:ℂ} (P:FixedBothPolarDomain a K ha.le hot s) (h z:ℂ):
    let R:=fixedDensityCurve a K ν ha.le hot s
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
  let p:=sourcePlus a K ν h z/fixedPolarSource a K c ha.le hot s
  let q:=sourceMinus a K ν h z/fixedPolarSource a K e ha.le hot s
  let Y:=fixedPolarY a K c ha.le hot s
  let D:=fixedPolarD a K c ha.le hot s
  let X:=fixedPolarY a K e ha.le hot s
  let Q:=fixedPolarD a K e ha.le hot s
  obtain ⟨_,_,Y0,R0⟩:=actual_fixed_K_polar_partner ha hot K0 (roots ha.le K0.le).1 P.plus
  obtain ⟨_,_,X0,T0⟩:=actual_fixed_K_polar_partner ha hot K0 (roots ha.le K0.le).2 P.minus
  have A:=actual_fixed_polar_scaled_fourth ha hot K0 (roots ha.le K0.le).1 P.plus p
  have B:=actual_fixed_polar_scaled_fourth ha hot K0 (roots ha.le K0.le).2 P.minus q
  have ce:(rootP a K:ℂ)≠(rootM a K:ℂ):=by exact_mod_cast (roots_order ha.le K0.le).2.2.ne'
  have T:=amplitudes (a:=(a:ℂ)) (A:=fixedPolarValue a K c ha.le hot s)
    (B:=fixedPolarValue a K e ha.le hot s) (ofReal_ne_zero.mpr K0.ne')
      (ofReal_ne_zero.mpr ν0) ce P.plusNZ P.minusNZ h z
  have U:fixedDensityCurve a K ν ha.le hot s=
    AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.response
      (a:ℂ) (K:ℂ) (ν:ℂ) (c:ℂ) (e:ℂ)
        (fixedPolarValue a K c ha.le hot s/fixedPolarSource a K c ha.le hot s)
        (fixedPolarValue a K e ha.le hot s/fixedPolarSource a K e ha.le hot s):=by
    simp only [fixedDensityCurve,fixedPolarResponse,neg_div,neg_neg,c,e]
  refine ⟨fun u=>p*Y u,fun u=>p*D u,fun u=>q*X u,fun u=>q*Q u,A,B,?_,?_,?_,?_⟩
  · rw [robin_scale]
    change p*robin K c s Y D=_
    have E:robin K c s Y D=fixedPolarSource a K c ha.le hot s:=R0
    rw [E]
    exact div_mul_cancel₀ _ P.plusNZ
  · rw [robin_scale]
    change q*robin K e s X Q=_
    have E:robin K e s X Q=fixedPolarSource a K e ha.le hot s:=T0
    rw [E]
    exact div_mul_cancel₀ _ P.minusNZ
  · dsimp only
    have E:Y 0=fixedPolarValue a K c ha.le hot s:=Y0
    rw [E]
    simpa only [p,sourcePlus,U,c,e] using T.1.1
  · dsimp only
    have E:X 0=fixedPolarValue a K e ha.le hot s:=X0
    rw [E]
    simpa only [q,sourceMinus,U,c,e] using T.2.1

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
