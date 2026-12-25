import AdS4CFT3.HydroElectricRNDyonicMovingLaboratoryMap
import AdS4CFT3.HydroElectricRNDyonicChargeReferenceSlice
import AdS4CFT3.HydroElectricRNDyonicJointPhysicalTraces
/-!
# Recover the independently solved double collision at the reference charge

Equality holds for the entire spectral fiber, not just at its central
value: the three-parameter core has exactly the old forced inverse,
then the measured seed moments, both polar Robin channels, the odd
EM admittance, and finally the full two-source laboratory map. Thus
its normal derivative in the physical momentum–frequency directions is
the previously computed invertible one at every charge angle.
-/
noncomputable section
open Set Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
open ChargeVariation Longitudinal.Collision Longitudinal.Orientation Longitudinal.MagneticCrossing

lemma pinned_kinematics (q:Param):
    Fold.c (slice q)=RN.Lab.C ∧mom (slice q)=RN.Lab.K q ∧freq (slice q)=RN.Lab.S q:=by
  obtain ⟨a,k,s,_⟩:=slice_data q
  exact ⟨by unfold Fold.c;rw [a];norm_num [ChargeVariation.center,a0,RN.Lab.C,SeedMoment.χ],k,s⟩

lemma pinned_fields (q:Param):even (slice q)=RN.eve q ∧odd (slice q)=RN.odd q ∧
    evenMomentum (slice q)=RN.eveP q ∧oddMomentum (slice q)=RN.oddP q:=by
  have inv:pair (slice q)=RN.actual.sol q:=inverse_agrees q
  have a:even (slice q)=RN.eve q:=by unfold even RN.eve;rw [inv]
  have b:odd (slice q)=RN.odd q:=by unfold odd RN.odd;rw [inv]
  exact ⟨a,b,by unfold evenMomentum RN.eveP;rw [a,inv],by unfold oddMomentum RN.oddP;rw [b,inv]⟩

lemma pinned_moments (q:Param):
    moments (slice q)=⟨RN.Lab.ve q,RN.Lab.vo q,RN.Lab.pe q,RN.Lab.po q,RN.Lab.ie q,RN.Lab.io q⟩:=by
  obtain ⟨a,b,c,d⟩:=pinned_fields q
  unfold moments;rw [a,b,c,d];rfl

lemma pinned_ingredients (q:Param):
    Fold.xo (slice q)=RN.Lab.xo q ∧Fold.xe (slice q)=RN.Lab.xe q ∧
    Fold.le (slice q) (moments (slice q))=RN.Lab.le q ∧Fold.lo (slice q) (moments (slice q))=RN.Lab.lo q ∧
    Fold.me (slice q) (moments (slice q))=RN.Lab.me q ∧Fold.mo (slice q) (moments (slice q))=RN.Lab.mo q:=by
  obtain ⟨c,k,s⟩:=pinned_kinematics q;have g:=pinned_moments q
  have x:Fold.xo (slice q)=RN.Lab.xo q:=by unfold Fold.xo RN.Lab.xo;rw [c,k];rfl
  refine ⟨x,by unfold Fold.xe RN.Lab.xe;rw [x,c,s],?_,?_,?_,?_⟩
  · unfold Fold.le RN.Lab.le;rw [g,k,c];rfl
  · unfold Fold.lo RN.Lab.lo;rw [g,k,c]
  · unfold Fold.me RN.Lab.me;rw [g,k,c];rfl
  · unfold Fold.mo RN.Lab.mo;rw [g,k,c]

lemma pinned_rows (γ:ℝ) (q:Param):
    metric (slice q)=(RN.Lab.chart γ).x q ∧admittance (slice q)=RN.Lab.U q:=by
  obtain ⟨c,k,s⟩:=pinned_kinematics q
  obtain ⟨x,y,l,o,m,n⟩:=pinned_ingredients q
  have η:(slice q).2.1=q.1:=rfl
  have ksum:RN.Lab.K q+RN.Lab.C=5/12*q.1:=by unfold RN.Lab.K;ring
  have a:Fold.A (slice q) (moments (slice q))=RN.Lab.A q:=by
    unfold Fold.A RN.Lab.A;rw [c,k,s,ksum,y,x,l,o,η]
  have b:Fold.B (slice q) (moments (slice q))=RN.Lab.B q:=by
    unfold Fold.B RN.Lab.B;rw [s,y,o,x,l]
  have d:Fold.D (slice q) (moments (slice q))=RN.Lab.sig q:=by
    unfold Fold.D RN.Lab.sig;rw [s,y,m,x,n,a,η]
  have f:Fold.F (slice q) (moments (slice q))=RN.Lab.oddSig q:=by
    unfold Fold.F RN.Lab.oddSig;rw [s,y,n,x,m,b]
  constructor
  · change Longitudinal.Collision.Traces.mk _ _ _ _ _=Longitudinal.Collision.Traces.mk _ _ _ _ _
    rw [a,b,d,f,η];rfl
  · unfold admittance RN.Lab.U photon RN.Lab.axial
    rw [c,s,pinned_moments];rfl

private def view (B K C V:ℂ) (x:Longitudinal.Collision.Traces):Param:=
  (B*(K/6*(C*dif x+av x))+(1-B)*V*(K/6*normV x),
   B*src x+(1-B)*V*(av x-C*dif x))

private lemma new_view (γ:ℝ) (b:ℂ) (p:Parameters):
    laboratory γ (b,p)=view b (mom p) (Fold.c p) (UX γ p) (metric p):=rfl
private lemma old_view (g:Longitudinal.Orientation.Chart) (b:ℂ) (q:Param):
    g.dyonic b (1-b) q=view b (g.K q) g.C (g.UX q) (g.x q):=rfl

set_option maxHeartbeats 420000 in
theorem laboratory_fiber (γ:ℝ) (b:ℝ):
    AngleTube.fiber (laboratory γ) b 0=(RN.Lab.chart γ).dyonic (b:ℂ) (1-(b:ℂ)):=by
  funext q;obtain ⟨c,k,s⟩:=pinned_kinematics q;obtain ⟨m,u⟩:=pinned_rows γ q
  have v:UX γ (slice q)=(RN.Lab.chart γ).UX q:=by
    change admittance (slice q)*(-(γ:ℂ)*freq (slice q))=RN.Lab.U q*(-(γ:ℂ)*RN.Lab.S q);rw [u,s]
  change laboratory γ ((b:ℂ),slice q)=(RN.Lab.chart γ).dyonic (b:ℂ) (1-(b:ℂ)) q
  have ck:Fold.c (slice q)=(RN.Lab.chart γ).C:=c
  have kk:mom (slice q)=(RN.Lab.chart γ).K q:=k
  exact (new_view γ (b:ℂ) (slice q)).trans ((by rw [kk,ck,v,m]:
    view (b:ℂ) (mom (slice q)) (Fold.c (slice q)) (UX γ (slice q)) (metric (slice q))=
      view (b:ℂ) ((RN.Lab.chart γ).K q) (RN.Lab.chart γ).C ((RN.Lab.chart γ).UX q) ((RN.Lab.chart γ).x q)).trans
    (old_view (RN.Lab.chart γ) (b:ℂ) q).symm)

theorem reference_normal (γ:ℝ) (positive:0<γ) {b:ℝ} (bound:b∈Icc 0 1):
    Nonempty (Normal (AngleTube.fiber (laboratory γ) b 0) 0):=by
  let c:=Real.sqrt b;let s:=Real.sqrt (1-b)
  have c2:c^2=b:=Real.sq_sqrt bound.1
  have s2:s^2=1-b:=Real.sq_sqrt (sub_nonneg.mpr bound.2)
  have unit:c^2+s^2=1:=by rw [c2,s2];ring
  have cC:(c:ℂ)^2=b:=by exact_mod_cast c2
  have sC:(s:ℂ)^2=1-(b:ℂ):=by exact_mod_cast s2
  rw [laboratory_fiber,←sC,←cC]
  exact RN.Lab.all_charge_angles γ c s positive unit

/-- One genuine radial band works simultaneously for arbitrarily small
and arbitrarily large magnetic-to-electric charge ratio. Neither a
radius size nor a claim reaching a=0 or a=3 follows from this theorem. -/
theorem all_angles_charge_band (γ:ℝ) (positive:0<γ):
    ∀ᶠv in 𝓝 (0:ℂ),∀b∈Icc (0:ℝ) 1,
      Nonempty (Normal (AngleTube.fiber (laboratory γ) b v) (AngleTube.location v)):=by
  apply AngleTube.uniform_band (zero:=vanish_family γ)
  intro b bound
  have P:AngleTube.point b 0=((b:ℂ),0):=by
    unfold AngleTube.point;rw [AngleTube.locus0];rfl
  exact ⟨P ▸ joint γ (b:ℂ),reference_normal γ positive bound⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
