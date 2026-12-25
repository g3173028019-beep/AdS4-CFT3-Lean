import AdS4CFT3.HydroElectricRNChargedEntropyBudget
/-! # Reservoir entropy per carrier on a finite charged RN shock
With the normalization n=2qr² and s=4πr², s/n=2π/q. The true end
states (not an independently chosen pair) therefore translate the second
law into strict ordering of their dimensionless charge parameters.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

theorem equilibrium_convection {j p v q:ℝ} (pp:0<p) (vp:0<v) (vl:v<1)
    (e:normalizedNumber q=driveUnits j p v) :
    RN.numberDensity q (localRadius p q)*drift v=j := by
  have eq:= (eq_div_iff (rate_positive pp vp vl).2.ne').mp e
  rw [(radius_units pp q).2.2.1]
  change normalizedNumber q*((neutralRadius p)^2*drift v)=j at eq
  linear_combination (norm:=ring) eq

theorem entropy_per_carrier {A B j v q:ℝ} (pp:0<pressureAt A B v) (vp:0<v) (vl:v<1)
    (qp:0<q) (hot:q^2<3) (e:normalizedNumber q=driveUnits j (pressureAt A B v) v) :
    localEntropy A B j v q=2*Real.pi*j/q := by
  let p:=pressureAt A B v;let r:=localRadius p q
  have conv:RN.numberDensity q r*drift v=j:=equilibrium_convection pp vp vl e
  have E:=charged_euler (q:=q) (r:=r) (radius_units pp q).1 hot
  rw [(radius_units pp q).2.1] at E
  change 3*inverseTemperature q r*p*drift v-forceOfQ q*j=2*Real.pi*j/q
  change 3*inverseTemperature q r*p-forceOfQ q*RN.numberDensity q r=4*Real.pi*r^2 at E
  rw [←conv];field_simp [qp.ne'];unfold RN.numberDensity at E ⊢;linear_combination (norm:=ring) q*drift v*E

theorem entropy_orders_reservoirs {A B L R lo hi M j qL qR:ℝ} {v q:ℝ→ℝ}
    (ap:0<A) (rp:0<R) (rl:R<L) (lp:L<1) (rootL:stressAt A B L=0) (loP:0<lo) (hm:hi≤M) (hot:M^2<3)
    (jp:0<j) (qLeft:qL∈Icc lo hi) (qRight:qR∈Icc lo hi) (F:PhysicalFront A B L R lo hi j qL qR v q) :
    qR<qL ∧ (∫x:ℝ,shearHeating A B v q x+electricHeating A B v q x)=2*Real.pi*j*(1/qR-1/qL) := by
  have PP:=Neutral.pressure_positive_closed ap rp rl lp rootL
  have htL:=hot_slab hot (show qL∈Icc 0 M from ⟨loP.le.trans qLeft.1,qLeft.2.trans hm⟩)
  have htR:=hot_slab hot (show qR∈Icc 0 M from ⟨loP.le.trans qRight.1,qRight.2.trans hm⟩)
  have e:=charged_entropy_sum (M:=M) ap rp rl lp rootL loP hm hot qLeft qRight F
  have Lp:=loP.trans_le qLeft.1;have Rp:=loP.trans_le qRight.1
  have leq:=entropy_per_carrier (PP L ⟨rl.le,le_rfl⟩) (rp.trans rl) lp Lp htL F.left_equilibrium
  have req:=entropy_per_carrier (PP R ⟨le_rfl,rl.le⟩) rp (rl.trans lp) Rp htR F.right_equilibrium
  obtain ⟨_,sum,diff⟩:=e;rw [leq,req] at sum diff
  have k:0<2*Real.pi*j:=by positivity
  constructor
  · by_contra! neg
    have bad:=div_le_div_of_nonneg_left k.le Lp neg
    exact (sub_nonpos.mpr bad).not_gt diff
  · rw [sum];ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge
