import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSpecialTipFourth
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusNormalizedMatrix
/-!
# Actual normalized polar source amplitude and fourth-jet reconstruction
Arbitrary amplitudes on the true unit-horizon fields (including
the special normalized branch) retain the exact canonical
fourth jets. The original two trace equations therefore give
the actual physically source-normalized pair with precisely
the global holomorphic/meromorphic density readout.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem normalized_global_scaled_fourth {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) {s:ℂ} (S:s∈incomingOpenHalfStrip a) (g:ℂ):
    let Y:=fun u=>g*normalizedGlobalY a K c ha hot K0 Rt s u
    let D:=fun u=>g*normalizedGlobalD a K c ha hot K0 Rt s u
    RegularFourth a K c s Y D (filledAccel a K c s Y D) (masterThird a K c s Y D)
      (masterFourth a K c s Y D):=by
  by_cases E:s= -(b K c:ℂ)
  · subst s
    let A:=frequencyChart a K c ha.le hot (-(b K c:ℂ))
    obtain ⟨C,H⟩:=actual_special_normalized_tip_extension ha hot K0 Rt S
    have B:=(actual_normalized_global_polar ha hot K0 Rt S).1
    have H0:EqOn (fun u=>g*normalizedGlobalY a K c ha hot K0 Rt (-(b K c:ℂ)) u)
        (fun u=>g*specialPolarTipDerivative a K c (-(b K c:ℂ)) u) (Icc (1-A.r) 1):=
      fun u U=>congrArg (fun z:ℂ=>g*z) (H U)
    exact actual_incoming_polar_fourth_from_analytic_tip ha.le hot K0 Rt (incoming_open_mem S)
      (B.scale g) A.rpos A.rlt (analyticAt_const.mul C) H0
  · let A:=frequencyChart a K c ha.le hot s
    have P:s∈A.incomingDomain K c:=incoming_frequency_chart_center ha.le hot S
    unfold normalizedGlobalY normalizedGlobalD
    simp only [if_neg E]
    simpa only [chartPolarY,chartPolarD,A,incomingGlobalY,incomingGlobalD,mul_assoc] using
      actual_incoming_polar_scaled_fourth ha hot K0 Rt A P (g*(s+(b K c:ℂ))⁻¹)

theorem actual_normalized_two_source_fourth {a K ν:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (ν0:ν≠0)
    {s:ℂ} (P:s∈normalizedMatrixDomain a K ha.le hot) (h z:ℂ):
    let R:=normalizedDensities a K ν ha.le hot s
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
  obtain ⟨rp,rm⟩:=roots ha.le K0.le
  let p:=sourcePlus a K ν h z/normalizedPolarSource a K c ha.le hot s
  let q:=sourceMinus a K ν h z/normalizedPolarSource a K e ha.le hot s
  let Y:=normalizedGlobalY a K c ha hot K0 rp s
  let D:=normalizedGlobalD a K c ha hot K0 rp s
  let X:=normalizedGlobalY a K e ha hot K0 rm s
  let Q:=normalizedGlobalD a K e ha hot K0 rm s
  obtain ⟨_,_,Y0,R0⟩:=actual_normalized_global_polar ha hot K0 rp P.1
  obtain ⟨_,_,X0,T0⟩:=actual_normalized_global_polar ha hot K0 rm P.1
  have A:=normalized_global_scaled_fourth ha hot K0 rp P.1 p
  have B:=normalized_global_scaled_fourth ha hot K0 rm P.1 q
  have ce:(rootP a K:ℂ)≠(rootM a K:ℂ):=by exact_mod_cast (roots_order ha.le K0.le).2.2.ne'
  have T:=amplitudes (a:=(a:ℂ)) (A:=normalizedPolarValue a K c ha.le hot s)
    (B:=normalizedPolarValue a K e ha.le hot s) (ofReal_ne_zero.mpr K0.ne')
      (ofReal_ne_zero.mpr ν0) ce P.2.1 P.2.2 h z
  have U:normalizedDensities a K ν ha.le hot s=
    AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.response
      (a:ℂ) (K:ℂ) (ν:ℂ) (c:ℂ) (e:ℂ)
        (normalizedPolarValue a K c ha.le hot s/normalizedPolarSource a K c ha.le hot s)
        (normalizedPolarValue a K e ha.le hot s/normalizedPolarSource a K e ha.le hot s):=by
    simp only [normalizedDensities,normalizedPolarResponse,neg_div,neg_neg,c,e]
  refine ⟨fun u=>p*Y u,fun u=>p*D u,fun u=>q*X u,fun u=>q*Q u,A,B,?_,?_,?_,?_⟩
  · rw [robin_scale]
    change p*robin K c s Y D=_
    have E:robin K c s Y D=normalizedPolarSource a K c ha.le hot s:=R0
    rw [E]
    exact div_mul_cancel₀ _ P.2.1
  · rw [robin_scale]
    change q*robin K e s X Q=_
    have E:robin K e s X Q=normalizedPolarSource a K e ha.le hot s:=T0
    rw [E]
    exact div_mul_cancel₀ _ P.2.2
  · dsimp only
    have E:Y 0=normalizedPolarValue a K c ha.le hot s:=Y0
    rw [E]
    simpa only [p,sourcePlus,U,c,e] using T.1.1
  · dsimp only
    have E:X 0=normalizedPolarValue a K e ha.le hot s:=X0
    rw [E]
    simpa only [q,sourceMinus,U,c,e] using T.2.1

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
