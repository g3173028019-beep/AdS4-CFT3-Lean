import AdS4CFT3.BulkScalarPacketEinsteinReadout
import AdS4CFT3.BulkScalarPacketCoercivity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Cartesian Einstein source and the positive packet energy coincide

The prior disk Gauss law integrates in Fin 3 Cartesian coordinates.
Here the actual measure-preserving reindexing to ((x,y),z), Fubini, and
one common absolute cutoff identify this integral with the previously
computed radial stress. The required absolute integrability concerns
only the physically weighted energy on the selected cap. No equality
between the gravitational source and a squared-wave norm is assumed.
-/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology Interval
namespace AdS4CFT3.ScalarPacket
open BulkBallGravity

def chartEquiv : Three ≃ᵐ Point := (MeasurableEquiv.piFinSuccAbove (fun _:Fin 3=>ℝ) 2).trans
  (MeasurableEquiv.prodComm.trans ((MeasurableEquiv.piFinTwo (fun _:Fin 2=>ℝ)).prodCongr (MeasurableEquiv.refl ℝ)))

theorem chart_evaluates (x : Three) : chartEquiv x=chartPoint x := rfl

theorem chart_measure : MeasurePreserving chartEquiv volume volume := by
  have A:=volume_preserving_piFinSuccAbove (fun _:Fin 3=>ℝ) 2
  have B:=volume_preserving_piFinTwo (fun _:Fin 2=>ℝ)
  exact (B.prod (MeasurePreserving.id volume)).comp (Measure.measurePreserving_swap.comp A)

theorem equivalent_domains (a b R : ℝ) (X : Three) : X∈capRegion a b R ↔ chartPoint X∈openWedge a b R := by
  change (0<X 2 ∧ (X 0-a)^2+(X 1-b)^2+(X 2)^2<R^2) ↔
    0<X 2 ∧ X 2<sqrt (R^2-(X 0-a)^2-(X 1-b)^2)
  constructor
  · rintro ⟨z,h⟩; exact ⟨z,lt_sqrt_of_sq_lt (by linarith only [h])⟩
  · rintro ⟨z,h⟩; have p:=(Real.lt_sqrt z.le).mp h; exact ⟨z,by linarith only [p]⟩

theorem chart_setIntegral (a b R : ℝ) (F : Point→ℝ) :
    (∫X in capRegion a b R,F (chartPoint X))=∫p in openWedge a b R,F p := by
  let W:=openWedge a b R
  rw [←integral_indicator (capRegion_meas a b R),←integral_indicator (wedge_open a b R).measurableSet]
  have I:=(chart_measure.integral_comp' (W.indicator F))
  apply Eq.trans _ I
  apply integral_congr_ae; apply ae_of_all; intro X
  by_cases m : X∈capRegion a b R
  · simp [W,chart_evaluates,m,(equivalent_domains a b R X).mp m]
  · have n:=mt (equivalent_domains a b R X).mpr m
    simp [W,chart_evaluates,m,n]

def mask (a b R ε : ℝ) (F : Point→ℝ) : Point→ℝ :=
  {p : Point | ε<p.2}.indicator ((openWedge a b R).indicator F)

theorem depth_meas (ε : ℝ) : MeasurableSet {p : Point | ε<p.2} :=
  (isOpen_lt continuous_const continuous_snd).measurableSet

theorem masked_limit (a b R : ℝ) (F : Point→ℝ) (I : IntegrableOn F (openWedge a b R)) :
    Tendsto (fun ε=>∫p,mask a b R ε F p) (𝓝[>] 0) (𝓝 (∫p in openWedge a b R,F p)) := by
  let g:=(openWedge a b R).indicator F
  have G : Integrable g := I.integrable_indicator (wedge_open a b R).measurableSet
  rw [←integral_indicator (wedge_open a b R).measurableSet]
  apply tendsto_integral_filter_of_dominated_convergence (fun p=>‖g p‖)
  · exact Eventually.of_forall (fun ε=>(G.indicator (depth_meas ε)).aestronglyMeasurable)
  · apply Eventually.of_forall; intro ε; apply ae_of_all; intro p
    by_cases D : ε<p.2 <;> simp [mask,g,D]
  · exact G.norm
  · apply ae_of_all; intro p
    by_cases Z : 0<p.2
    · apply tendsto_const_nhds.congr'; filter_upwards [Ioo_mem_nhdsGT Z] with ε e
      simp [mask,e.2]
    · have no : p∉openWedge a b R := fun h=>Z h.1
      apply tendsto_const_nhds.congr'; apply Eventually.of_forall; intro ε
      by_cases h : ε<p.2 <;> simp [mask,no,h]

theorem fiber_mask (a b R : ℝ) (F : Point→ℝ) {ε : ℝ} (ep : 0<ε) (q : Plane) :
    (∫z:ℝ,mask a b R ε F (q,z))=∫z in bottom ε (capHeight a b R q)..capHeight a b R q,F (q,z) := by
  let H:=capHeight a b R q
  have eq (z:ℝ) : mask a b R ε F (q,z)=(Ioo ε H).indicator (fun z=>F (q,z)) z := by
    by_cases E : ε<z
    · by_cases W : z<H
      · have h : (q,z)∈openWedge a b R := ⟨ep.trans E,W⟩
        simp [mask,E,h,Set.indicator_of_mem (show z∈Ioo ε H from ⟨E,W⟩)]
      · have h : (q,z)∉openWedge a b R := fun j=>W j.2
        simp [mask,E,h,W,indicator]
    · simp [mask,E,indicator]
  simp_rw [eq]; rw [integral_indicator measurableSet_Ioo]
  by_cases cap : ε≤H
  · have w : bottom ε H=ε := by simp [bottom,max_eq_left ep.le,min_eq_left cap]
    change _=∫z in bottom ε H..H,_; rw [w,intervalIntegral.integral_of_le cap,integral_Ioc_eq_integral_Ioo]
  · have h:=le_of_not_ge cap
    have w : bottom ε H=H := by simp [bottom,max_eq_left ep.le,min_eq_right h]
    change _=∫z in bottom ε H..H,_; simp [w,Ioo_eq_empty_of_le h]

theorem fubini_cut {a b R ε : ℝ} (rp : 0<R) (ep : 0<ε) (F : Point→ℝ) (I : IntegrableOn F (openWedge a b R)) :
    (∫p,mask a b R ε F p)=∫q in span a b R,∫z in bottom ε (capHeight a b R q)..capHeight a b R q,F (q,z) := by
  have G:=I.integrable_indicator (wedge_open a b R).measurableSet
  have T : Integrable (mask a b R ε F) := G.indicator (depth_meas ε)
  rw [show (volume : Measure Point)=volume.prod volume from rfl,integral_prod _ T]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=span a b R) (fun q hq=>by
    have Z (z:ℝ) : mask a b R ε F (q,z)=0 := by
      have no : (q,z)∉openWedge a b R := fun h=>hq (inside_square rp h)
      simp [mask,no,indicator]
    simp_rw [Z]; simp)]
  apply integral_congr_ae; apply ae_of_all; intro q
  exact fiber_mask a b R F ep q

theorem stress_equals_completed (U : CauchyData) {L R d : ℝ} (lp : 0<L) (rp : 0<R)
    (D : 3/2≤d) (a b : ℝ) (I : IntegrableOn (fun p:Point=>actualCurrent U L R d a b p.1 p.2) (openWedge a b R)) :
    fullStressIntegral U L R d a b=squareEnergy U L R d a b-endpointEnergy U L R d a b := by
  let F:=fun p:Point=>actualCurrent U L R d a b p.1 p.2
  have Q:=masked_limit a b R F I
  have T : Tendsto (regulatedCurrent U L R d a b) (𝓝[>] 0) (𝓝 (∫p in openWedge a b R,F p)) := by
    apply Q.congr'; filter_upwards [self_mem_nhdsWithin] with ε ep
    exact fubini_cut rp ep F I
  have G:=tendsto_nhds_unique T (full_cutoff_limit U lp rp D a b)
  unfold fullStressIntegral
  change (∫X in capRegion a b R,F (chartPoint X))=_
  rwa [chart_setIntegral]

#print axioms stress_equals_completed
end AdS4CFT3.ScalarPacket
