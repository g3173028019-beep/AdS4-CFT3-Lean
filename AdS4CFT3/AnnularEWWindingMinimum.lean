import AdS4CFT3.AnnularEWWindingDisk
import AdS4CFT3.AnnularEWRelativeChain

/-!
# Attained least area in the winding-one chart class

The competing disk is represented in the same oriented chain model
as every lower-bound competitor. Its two radial traces cancel, the
central edge collapses, and the remaining boundary winds exactly once
around the RT waist. Its proper area was integrated independently.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT.Wedge
open AdS4CFT3.AnnularRT

theorem shuffle_four {α : Type*} (a b c d : α) : [a,b,c,d].Perm [a,c,d,b] :=
  List.Perm.cons a ((List.Perm.swap c b [d]).trans (List.Perm.cons c (List.Perm.swap d b [])))

def physicalDiskChain {c b : ℝ} (cp : 0<c) (bp : 0<b) : CutChain c where
  tiles := [(diskChart c).hemisphere bp]
  finite := by
    intro t T; rcases List.mem_singleton.mp T with rfl; exact disk_area_integrable cp.le bp
  seams := [⟨true,(diskChart c).trace .bottom⟩]
  collapsed := [⟨false,0,0⟩]
  exterior := [⟨true,rimArc cp.le⟩]
  glue := by
    simp only [allEdges,seamPairs,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil,
      AreaChart.hemisphere_chart,AreaChart.edges,CollapsedEdge.trace,SignedOutside.trace,SignedTrace.opposite,
      Bool.not_true,disk_radial_edges,disk_point_edge,disk_physical_edge cp.le]
    exact shuffle_four _ _ _ _
  degree := by simp [SignedOutside.turn,sense,OutsideArc.turn,rimArc]

theorem physical_disk_value {c b : ℝ} (cp : 0<c) (bp : 0<b) :
    (physicalDiskChain cp bp).area=2*π*c := by
  simp only [CutChain.area,physicalDiskChain,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    SpatialImmersion.area,disk_true_area cp.le bp]

def windingSpectrum (c : ℝ) : Set ℝ := {v | ∃S:CutChain c,S.area=v}

theorem exact_winding_section {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (u : ℝ) :
    IsLeast (windingSpectrum (1/a-1)) (2*π*(1/a-1)) := by
  let c:=1/a-1
  have cp : 0<c := sub_pos.mpr (one_lt_one_div A.1 A.2)
  refine ⟨⟨physicalDiskChain cp (exp_pos (u+halfWidth a)),physical_disk_value cp _⟩,?_⟩
  rintro v ⟨S,rfl⟩; exact S.winding_lower_bound cp

theorem projected_p {c b : ℝ} (bp : 0<b) (q : ChartPlane) :
    shellP ((diskChart c).body b q)=(diskChart c).p q := by
  change shellP (hemLift b ((diskChart c).X q) ((diskChart c).Y q))=_
  rw [←global_plane_radius (lift_upper bp _ _)]
  have H := projection_inverts_lift bp ((diskChart c).X q) ((diskChart c).Y q)
  change planeX (hemLift b _ _)^2+planeY (hemLift b _ _)^2=_
  rw [H.1,H.2]; rfl

theorem disk_core_interior {a : ℝ} (A : a∈Ioo (0:ℝ) 1) {b : ℝ} (bp : 0<b) {q : ChartPlane}
    (Q : 0≤q.1 ∧ q.1<1) :
    shellP ((diskChart (1/a-1)).body b q)<1/a-1 := by
  let c:=1/a-1
  have cp : 0<c := sub_pos.mpr (one_lt_one_div A.1 A.2)
  rw [projected_p bp]
  change (sqrt c*q.1*cos (2*π*q.2))^2+(sqrt c*q.1*sin (2*π*q.2))^2<c
  calc _ = sqrt c^2*q.1^2 := by linear_combination (norm:=ring_nf) (sqrt c^2*q.1^2)*(sin_sq_add_cos_sq (2*π*q.2))
       _ < c := by rw [sq_sqrt cp.le]; exact mul_lt_of_lt_one_right cp (pow_lt_one₀ Q.1 Q.2 (by norm_num))

theorem waist_plane_scale {a : ℝ} (A : a∈Ioo (0:ℝ) 1) :
    sqrt (2+(1/a-1))*sqrt (1/a-1)/(1+(1/a-1))=sqrt (ang a) := by
  let c:=1/a-1
  have cp : 0<c := sub_pos.mpr (one_lt_one_div A.1 A.2)
  have den : 0<1+c := by positivity
  apply (sq_eq_sq₀ (div_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) den.le) (sqrt_nonneg _)).mp
  change (sqrt (2+c)*sqrt c/(1+c))^2=sqrt (ang a)^2
  rw [div_pow,mul_pow,sq_sqrt (by positivity : 0≤2+c),sq_sqrt cp.le,sq_sqrt (ang_pos A).le]
  unfold c ang; field_simp [A.1.ne']; ring

theorem rim_on_physical_tube {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (u φ : ℝ) :
    hemLift (exp (u+halfWidth a)) (sqrt (1/a-1)*cos φ) (sqrt (1/a-1)*sin φ)=
    polarPoint (zeta a (π/2)) (profile a u (π/2)) φ := by
  let c:=1/a-1
  let b:=exp (u+halfWidth a)
  have cp : 0<c := sub_pos.mpr (one_lt_one_div A.1 A.2)
  have P : planeSq (sqrt c*cos φ) (sqrt c*sin φ)=c := by
    unfold planeSq
    calc _ = sqrt c^2 := by linear_combination (norm:=ring_nf) (sqrt c^2)*(sin_sq_add_cos_sq φ)
         _ = _ := sq_sqrt cp.le
  rw [(boundary_scale_and_waist a u).2]
  simp only [zeta,sin_pi_div_two,mul_one]
  change hemLift b (sqrt c*cos φ) (sqrt c*sin φ)=UpperCoord.mk (b*sqrt (ang a)*cos φ) (b*sqrt (ang a)*sin φ) (b*a)
  have D : 1+c=1/a := by dsimp [c]; ring
  have E : b*sqrt (2+c)/(1+c)*sqrt c=b*sqrt (ang a) := by
    have W:=waist_plane_scale A
    change sqrt (2+c)*sqrt c/(1+c)=_ at W
    rw [←W]; ring
  unfold hemLift; rw [P]
  have same : ∀(P Q:UpperCoord),P.x=Q.x → P.y=Q.y → P.z=Q.z → P=Q := by
    rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ rfl rfl rfl; rfl
  apply same
  · change b*sqrt (2+c)/(1+c)*(sqrt c*cos φ)=b*sqrt (ang a)*cos φ
    linear_combination (norm:=ring_nf) cos φ*E
  · change b*sqrt (2+c)/(1+c)*(sqrt c*sin φ)=b*sqrt (ang a)*sin φ
    linear_combination (norm:=ring_nf) sin φ*E
  · change b/(1+c)=b*a
    rw [D]; field_simp [A.1.ne']

#print axioms exact_winding_section
#print axioms rim_on_physical_tube
end AdS4CFT3.AnnularRT.Wedge
