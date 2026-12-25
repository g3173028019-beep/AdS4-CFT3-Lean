import AdS4CFT3.ThermalHairPolarFiniteIdentification
import AdS4CFT3.ThermalHairPolarFinitePhysicalFlow

/-!
# A single exterior spectral family on the entire areal ray

A separate convergence radius for every large radial cutoff would not
give holomorphy of a conformal-boundary limit. Finite solutions of the
actual polynomial velocity are unique and restrict compatibly. This
builds one canonical global trajectory and proves each finite evaluation
is analytic throughout the *same* open set on which the incoming Cauchy
data are analytic. Only the exterior geometry is assumed regular in r.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
open Set Filter Complex Flux
open scoped Topology

variable {a b B : ℝ}

def fromRay {E : Type*} [TopologicalSpace E] (p : C(Ici a,E)) (b : ℝ) : C(Icc a b,E) :=
  ⟨fun x=>p ⟨x.val,x.2.1⟩,p.continuous.comp (continuous_subtypeVal.subtype_mk _)⟩

structure RayGeometry (a : ℝ) where
  lapse : C(Ici a,ℂ)
  speed : C(Ici a,ℂ)
  redshift : C(Ici a,ℂ)
  slope : C(Ici a,ℂ)
  potential : C(Ici a,ℂ)
  mass : C(Ici a,ℂ)
  positive : 0<a
  speedNZ : ∀ x,speed x≠0
  redshiftNZ : ∀x,redshift x≠0

def RayGeometry.box (H : RayGeometry a) (b : ℝ) : ExteriorChart a b where
  radius:=⟨fun x=>(x.val:ℂ),Complex.continuous_ofReal.comp continuous_subtypeVal⟩
  lapse:=fromRay H.lapse b
  speed:=fromRay H.speed b
  redshift:=fromRay H.redshift b
  slope:=fromRay H.slope b
  potential:=fromRay H.potential b
  mass:=fromRay H.mass b
  radiusNZ x:=Complex.ofReal_ne_zero.mpr (H.positive.trans_le x.2.1).ne'
  speedNZ x:=H.speedNZ ⟨x.val,x.2.1⟩
  redshiftNZ x:=H.redshiftNZ ⟨x.val,x.2.1⟩

def RayGeometry.row (H : RayGeometry a) (γ lam z : ℂ) (x : Ici a) (v : V) :=
  polynomialVelocity x (H.lapse x) (H.speed x) (H.redshift x) (H.slope x) (H.potential x) (H.mass x) γ lam z v

def truncate (bb : b≤B) (w : Traj a B) : Traj a b :=
  ⟨fun x=>w ⟨x.val,x.2.1,x.2.2.trans bb⟩,w.continuous.comp (continuous_subtypeVal.subtype_mk _)⟩

theorem RayGeometry.box_exists (H : RayGeometry a) (ab : a≤b) (γ lam z : ℂ) (v : V) :
    ∃w : Traj a b,RadialSolution ab (actualMatrix (H.box b) γ lam z) v w := by
  obtain ⟨P,_,h⟩:=finite_exterior_germ (v:=fun _=>v) ab (actual_action_entire (H.box b) γ lam z) analyticAt_const
  refine ⟨P z,(h.self_of_nhds).1,(h.self_of_nhds).2⟩

def RayGeometry.chosen (H : RayGeometry a) (ab : a≤b) (γ lam z : ℂ) (v : V) :=(H.box_exists ab γ lam z v).choose
theorem RayGeometry.chosen_row (H : RayGeometry a) (ab : a≤b) (γ lam z : ℂ) (v : V) :
    RadialSolution ab (actualMatrix (H.box b) γ lam z) v (H.chosen ab γ lam z v) :=
  (H.box_exists ab γ lam z v).choose_spec

theorem RayGeometry.restrict_row (H : RayGeometry a) (ab : a≤b) (bb : b≤B) {γ lam z : ℂ} {v : V} {W : Traj a B}
    (P : RadialSolution (ab.trans bb) (actualMatrix (H.box B) γ lam z) v W) :
    RadialSolution ab (actualMatrix (H.box b) γ lam z) v (truncate bb W) := by
  refine ⟨P.initial,?_⟩;intro r e
  have h:=P.radial r ⟨e.1,e.2.trans_le bb⟩
  rw [matrix_exterior_actual] at h ⊢
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds e.1 e.2] with t j
  rw [extRad_at (truncate bb W) (Ioo_subset_Icc_self j),extRad_at W (show t∈Icc a B from ⟨j.1.le,j.2.le.trans bb⟩)]
  rfl

theorem RayGeometry.nested (H : RayGeometry a) (ab : a≤b) (bb : b≤B) (γ lam z : ℂ) (v : V) :
    H.chosen ab γ lam z v=truncate bb (H.chosen (ab.trans bb) γ lam z v) :=
  (H.chosen_row ab γ lam z v).unique (H.restrict_row ab bb (H.chosen_row _ γ lam z v))

def RayGeometry.solution (H : RayGeometry a) (γ lam z : ℂ) (v : V) (r : ℝ) : V :=
  if ar : a≤r then H.chosen ar γ lam z v ⟨r,ar,le_rfl⟩ else v

theorem RayGeometry.box_value (H : RayGeometry a) (ab : a≤b) (γ lam z : ℂ) (v : V) (x : Icc a b) :
    H.solution γ lam z v x=H.chosen ab γ lam z v x:=by
  unfold RayGeometry.solution;rw [dif_pos x.2.1,H.nested x.2.1 x.2.2 γ lam z v]
  rfl

theorem RayGeometry.cauchy (H : RayGeometry a) (γ lam z : ℂ) (v : V) :
    H.solution γ lam z v a=v ∧ ∀r : ℝ,∀h : a<r,
      HasDerivAt (H.solution γ lam z v) (H.row γ lam z ⟨r,h.le⟩ (H.solution γ lam z v r)) r := by
  constructor
  · exact (H.box_value (b:=a) le_rfl γ lam z v ⟨a,le_rfl,le_rfl⟩).trans (H.chosen_row _ γ lam z v).initial
  · intro r h
    let b:=r+1
    have e:r∈Ioo a b:=⟨h,lt_add_one _⟩;have ab:=h.le.trans e.2.le
    have j:=(H.chosen_row ab γ lam z v).radial r e
    rw [matrix_exterior_actual] at j
    rw [H.box_value ab γ lam z v ⟨r,Ioo_subset_Icc_self e⟩]
    apply j.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds e.1 e.2] with t h
    exact (H.box_value ab γ lam z v ⟨t,Ioo_subset_Icc_self h⟩).trans (extRad_at (h:=ab) _ (Ioo_subset_Icc_self h)).symm

theorem RayGeometry.finite_analytic (H : RayGeometry a) (γ lam : ℂ) {z₀ : ℂ} {v : ℂ→V}
    (j : AnalyticAt ℂ v z₀) {r : ℝ} (ar : a≤r) :
    AnalyticAt ℂ (fun z=>H.solution γ lam z (v z) r) z₀ := by
  have P:=true_family_analytic (ab:=ar) (actual_action_entire (H.box r) γ lam z₀) j
    (Eventually.of_forall (fun z=>H.chosen_row ar γ lam z (v z)))
  let x : Icc a r:=⟨r,ar,le_rfl⟩
  have E:AnalyticAt ℂ (fun z=>H.chosen ar γ lam z (v z) x) z₀:=
    ((ContinuousMap.evalCLM ℂ x : Traj a r→L[ℂ]V).analyticAt _).comp P
  exact E.congr (Eventually.of_forall (fun z=>(H.box_value ar γ lam z (v z) x).symm))

theorem RayGeometry.common_finite_domain (H : RayGeometry a) (γ lam : ℂ) {Ω : Set ℂ} {v : ℂ→V}
    (j : ∀z∈Ω,AnalyticAt ℂ v z) {r : ℝ} (ar : a≤r) :
    DifferentiableOn ℂ (fun z=>H.solution γ lam z (v z) r) Ω :=
  fun z h=>(H.finite_analytic γ lam (j z h) ar).differentiableAt.differentiableWithinAt

#print axioms RayGeometry.cauchy
#print axioms RayGeometry.common_finite_domain
end AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
