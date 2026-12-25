import AdS4CFT3.HydroElectricRNChargedGibbsPath
import AdS4CFT3.HydroElectricRNNeutralEntropyBudget

/-!
# The entropy budget of the constructed nonlinear charged RN front

Every derivative in the canonical entropy current is evaluated
along the actual charged laboratory solution. The two positive terms
are separately ordinary integrable functions; their integral equals
the difference between the physical entropy currents of the two RN
reservoirs. Neither an independent convergence premise nor a charged
Gibbs--Duhem assumption is needed.
-/
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

def localEntropy (A B j v q:ℝ) :=
  let p:=pressureAt A B v;let r:=localRadius p q
  3*inverseTemperature q r*p*drift v-forceOfQ q*j

def shearHeating (A B:ℝ) (v q:ℝ→ℝ) (x:ℝ) :=
  let V:=v x;let Q:=q x;let r:=localRadius (pressureAt A B V) Q
  inverseTemperature Q r*(stressAt A B V)^2/r^2

def electricHeating (A B:ℝ) (v q:ℝ→ℝ) (x:ℝ) :=
  let V:=v x;let Q:=q x;heatMobility (pressureAt A B V) V Q*(deriv (forceOfQ ∘ q) x)^2

theorem front_entropy_derivative {A B L R lo hi M j qL qR:ℝ} {v q:ℝ→ℝ}
    (ap:0<A) (rp:0<R) (rl:R<L) (lp:L<1) (rootL:stressAt A B L=0) (loP:0<lo) (hm:hi≤M) (hot:M^2<3)
    (F:PhysicalFront A B L R lo hi j qL qR v q) (x:ℝ) :
    HasDerivAt (fun z=>localEntropy A B j (v z) (q z)) (shearHeating A B v q x+electricHeating A B v q x) x := by
  let p:=pressureAt A B ∘ v;let r:=fun z=>localRadius (p z) (q z)
  let β:=fun z=>inverseTemperature (q z) (r z);let α:=forceOfQ ∘ q
  let n:=RN.numberDensity (q x) (r x);let η:=r x^2;let κ:=heatMobility (p x) (v x) (q x)
  have vh:=F.v_range x;have qp:=F.q_range x
  have vp:0<v x := rp.trans vh.1;have vl:v x<1 := vh.2.trans lp
  have ht:(q x)^2<3 := hot_slab hot ⟨loP.le.trans qp.1,qp.2.trans hm⟩
  have pos (y:ℝ):0<p y := Neutral.pressure_positive_closed ap rp rl lp rootL _ (Ioo_subset_Icc_self (F.v_range y))
  have rr:0<r x := (radius_units (pos x) _).1
  let dv:=restFactor (v x)*stressAt A B (v x)/η;let dq:=deriv q x
  have V:HasDerivAt v dv x := F.v_ode x
  have Q:HasDerivAt q dq x := (F.q_ode x).differentiableAt.hasDerivAt
  have P:HasDerivAt p (-A/(2*(v x)^2)*dv) x := (pressure_slope vp.ne').comp x V
  have Rad:HasDerivAt r (deriv r x) x := (local_radius_differentiable P.differentiableAt Q.differentiableAt (pos x)).hasDerivAt
  have E:=pressure_path Q Rad
  have trueP:(fun z=>RN.pressure (q z) (r z))=p := funext fun z=>(radius_units (pos z) _).2.1
  rw [trueP] at E
  have G:=gibbs_tangent rr ht dq (deriv r x);rw [(radius_units (pos x) _).2.1,E.unique P] at G
  have heat:=inverse_path Q Rad rr ht
  have chem:HasDerivAt α (forceSlope (q x)*dq) x := (force_deriv ht).comp x Q
  have current:n*drift (v x)-j=κ*(forceSlope (q x)*dq) := by
    have h:=F.pointwise_current x;rw [chem.deriv] at h
    change n*drift (v x)-κ*(forceSlope (q x)*dq)=j at h;linarith only [h]
  have D:=entropy_derivative (A:=A) (B:=B) (j:=j) (β:=β) (p:=p) (v:=v) (α:=α) (η:=η) (κ:=κ) (n:=n)
    vp vl (pow_ne_zero 2 rr.ne') heat V chem rfl (F.stress_flux x).1 G rfl current
  apply D.congr_deriv;change _=shearHeating A B v q x+κ*(deriv α x)^2;rw [chem.deriv];rfl

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge
