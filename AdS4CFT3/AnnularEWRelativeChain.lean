import AdS4CFT3.AnnularEWWindingTraces

/-!
# Winding-one cut lower bound without angular slice assumptions

Represent an oriented regular compact cut by finitely many true
spatial rectangles (possibly folded). The edge traces that are not
on the bulk RT boundary occur with opposite orientation. The remaining
traces are polar lifts outside the core, with *total* degree +1.
No assumptions about an angular fiber, monotonicity, or surface genus
enter. Integrating the gated calibrations and passing n→∞ gives the
same area forced earlier by the regular-polar minimum.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT.Wedge

structure SignedOutside (c : ℝ) where
  positive : Bool
  arc : OutsideArc c

def SignedOutside.trace {c : ℝ} (g : SignedOutside c) : SignedTrace := ⟨g.positive,g.arc.trace⟩
def SignedOutside.turn {c : ℝ} (g : SignedOutside c) := sense g.positive g.arc.turn

theorem SignedOutside.physical_integral {c : ℝ} (cp : 0<c) (g : SignedOutside c) (n : ℕ) :
    g.trace.integral n c=c*fluxFraction n*g.turn := by
  unfold SignedTrace.integral trace turn
  rw [g.arc.actual_circulation cp n]; cases g.positive <;> simp [sense]

def SpatialImmersion.area (g : SpatialImmersion) := ∫q in squareDom,g.density q

def allEdges (tiles : List SpatialImmersion) := tiles.flatMap (fun t=>t.chart.edges)
def seamPairs (seams : List SignedTrace) := seams.flatMap (fun e=>[e,e.opposite])

structure CollapsedEdge where
  positive : Bool
  x : ℝ
  y : ℝ

def CollapsedEdge.trace (e : CollapsedEdge) : SignedTrace := ⟨e.positive,fun _=>e.x,fun _=>e.y⟩

theorem collapsed_null (e : CollapsedEdge) (n : ℕ) (c : ℝ) : e.trace.integral n c=0 := by
  cases e with | mk b x y =>
    cases b <;> simp [CollapsedEdge.trace,SignedTrace.integral,sense,PlaneTrace.lineIntegral,PlaneTrace.moment]

theorem collapsed_sum (es : List CollapsedEdge) (n : ℕ) (c : ℝ) :
    ((es.map CollapsedEdge.trace).map (fun e=>e.integral n c)).sum=0 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,List.sum_cons,collapsed_null,ih,add_zero]

structure CutChain (c : ℝ) where
  tiles : List SpatialImmersion
  finite : ∀t∈tiles,IntegrableOn t.density squareDom
  seams : List SignedTrace
  collapsed : List CollapsedEdge
  exterior : List (SignedOutside c)
  /-- This is an equality of oriented boundary *parametrizations* after
  projection, not equality of areas or of flux values. -/
  glue : (allEdges tiles).Perm (seamPairs seams ++ (collapsed.map CollapsedEdge.trace ++ exterior.map SignedOutside.trace))
  degree : (exterior.map SignedOutside.turn).sum=2*π

def CutChain.area {c : ℝ} (S : CutChain c) := (S.tiles.map SpatialImmersion.area).sum

theorem tilewise_stokes (tiles : List SpatialImmersion) (n : ℕ) (c : ℝ) :
    ((allEdges tiles).map (fun e=>e.integral n c)).sum=(tiles.map (fun t=>t.chart.circulation n c)).sum := by
  induction tiles with
  | nil => rfl
  | cons t rest ih =>
    change ((t.chart.edges++allEdges rest).map _).sum=t.chart.circulation n c+_
    rw [List.map_append,List.sum_append,t.chart.edge_circulation,ih,List.sum_eq_foldr]

theorem inner_edges_cancel (seams : List SignedTrace) (n : ℕ) (c : ℝ) :
    ((seamPairs seams).map (fun e=>e.integral n c)).sum=0 := by
  induction seams with
  | nil => rfl
  | cons t rest ih =>
    change t.integral n c+(t.opposite.integral n c+((seamPairs rest).map _).sum)=0
    rw [SignedTrace.opposite_integral,ih]; ring

theorem exposed_edges_circulation {c : ℝ} (cp : 0<c) (arcs : List (SignedOutside c)) (n : ℕ) :
    ((arcs.map SignedOutside.trace).map (fun e=>e.integral n c)).sum=c*fluxFraction n*(arcs.map SignedOutside.turn).sum := by
  induction arcs with
  | nil => simp
  | cons t rest ih =>
    simp only [List.map_cons,List.sum_cons,t.physical_integral cp n,ih,mul_add]

theorem CutChain.total_flux {c : ℝ} (cp : 0<c) (S : CutChain c) (n : ℕ) :
    (S.tiles.map (fun t=>t.chart.circulation n c)).sum=2*π*c*fluxFraction n := by
  rw [←tilewise_stokes]
  have E := (S.glue.map (fun e=>e.integral n c)).sum_eq
  rw [List.map_append,List.sum_append,inner_edges_cancel,zero_add,List.map_append,List.sum_append,collapsed_sum,zero_add,exposed_edges_circulation cp,S.degree] at E
  rw [E]; ring

theorem integrated_tile_bounds {c : ℝ} (cp : 0<c) (tiles : List SpatialImmersion)
    (finite : ∀t∈tiles,IntegrableOn t.density squareDom) (n : ℕ) :
    (tiles.map (fun t=>t.chart.circulation n c)).sum≤(tiles.map SpatialImmersion.area).sum := by
  induction tiles with
  | nil => rfl
  | cons t rest ih =>
    exact add_le_add (t.flux_le_area n cp (finite t List.mem_cons_self))
      (ih (fun v V=>finite v (List.mem_cons_of_mem _ V)))

theorem CutChain.winding_lower_bound {c : ℝ} (cp : 0<c) (S : CutChain c) : 2*π*c≤S.area := by
  have H (n : ℕ) : 2*π*c*fluxFraction n≤S.area := by
    rw [←S.total_flux cp n]; exact integrated_tile_bounds cp S.tiles S.finite n
  have T := flux_fraction_tends_one.const_mul (2*π*c)
  rw [mul_one] at T
  exact le_of_tendsto T (Eventually.of_forall H)

theorem freely_attached_area {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (S : CutChain (1/a-1)) :
    2*π*(1/a-1)≤S.area := S.winding_lower_bound (sub_pos.mpr (one_lt_one_div A.1 A.2))

#print axioms CutChain.total_flux
#print axioms freely_attached_area
end AdS4CFT3.AnnularRT.Wedge
