import AdS4CFT3.AnnularRTGlobalIsometry

/-!
# Poincaré AdS₄ HRT area on an achronal graph

For a spatial surface lifted to time t=T(X), the Lorentzian induced
Gram determinant differs from the spatial one by exactly
‖(dT·a)b−(dT·b)a‖²/z⁴. For a graph of Euclidean slope ≤1 the radicand
is genuinely nonnegative, even at null tangencies. This proves the
one-sided area comparison used by maximin, and its sharp converse
when the projected patch is immersed. Length units set L=1.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.AnnularHRT
open AdS4CFT3.AnnularRT

structure Event where
  time : ℝ
  spatial : UpperCoord

def spatialCross (a b : UpperCoord) : UpperCoord := ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
def slopeDefect (a b : UpperCoord) (A B : ℝ) : UpperCoord :=
  ⟨A*b.x-B*a.x,A*b.y-B*a.y,A*b.z-B*a.z⟩
def spatialGram (a b : UpperCoord) := norm3 a*norm3 b-(dot3 a b)^2
def covariantGram (a b : UpperCoord) (A B : ℝ) := (norm3 a-A^2)*(norm3 b-B^2)-(dot3 a b-A*B)^2
def adsMetric (X A B : Event) := (dot3 A.spatial B.spatial-A.time*B.time)/X.spatial.z^2
def adsArea (X a b : Event) := sqrt (adsMetric X a a*adsMetric X b b-(adsMetric X a b)^2)

theorem norm3_nonnegative (v : UpperCoord) : 0≤norm3 v := by
  unfold norm3 dot3; nlinarith only [sq_nonneg v.x,sq_nonneg v.y,sq_nonneg v.z]

theorem cross_gram (a b : UpperCoord) : spatialGram a b=norm3 (spatialCross a b) := by
  unfold spatialGram norm3 spatialCross dot3; dsimp; ring

theorem time_deficit (a b : UpperCoord) (A B : ℝ) :
    spatialGram a b-covariantGram a b A B=norm3 (slopeDefect a b A B) := by
  unfold spatialGram covariantGram norm3 slopeDefect dot3; dsimp; ring

theorem normal_resolves_null (g a b : UpperCoord) :
    covariantGram a b (dot3 g a) (dot3 g b)=
      (1-norm3 g)*spatialGram a b+(dot3 g (spatialCross a b))^2 := by
  unfold covariantGram spatialGram norm3 dot3 spatialCross; dsimp; ring

theorem achronal_radicand (g a b : UpperCoord) (H : norm3 g≤1) : 0≤covariantGram a b (dot3 g a) (dot3 g b) := by
  rw [normal_resolves_null,cross_gram]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr H) (norm3_nonnegative _)) (sq_nonneg _)

theorem ads_density_eq {X a b : Event} (_Z : 0<X.spatial.z) (Q : 0≤covariantGram a.spatial b.spatial a.time b.time) :
    adsArea X a b=sqrt (covariantGram a.spatial b.spatial a.time b.time)/X.spatial.z^2 := by
  have E : adsMetric X a a*adsMetric X b b-(adsMetric X a b)^2=covariantGram a.spatial b.spatial a.time b.time/(X.spatial.z^2)^2 := by
    unfold adsMetric covariantGram norm3; ring
  rw [adsArea,E,sqrt_div Q,sqrt_sq (sq_nonneg _)]

theorem hyper_density_eq (p a b : UpperCoord) : areaGram p a b=sqrt (spatialGram a b)/p.z^2 := by
  have E : hyperMetric p a a*hyperMetric p b b-hyperMetric p a b^2=spatialGram a b/(p.z^2)^2 := by
    unfold hyperMetric spatialGram norm3; ring
  rw [areaGram,E,sqrt_div (cross_gram a b ▸ norm3_nonnegative _),sqrt_sq (sq_nonneg _)]

structure TimeGraph where
  time : UpperCoord→ℝ
  slope : UpperCoord→UpperCoord
  differential : ∀{f : ℝ→UpperCoord} {v : UpperCoord} {s : ℝ},VelocityAt f v s→0<(f s).z→
    HasDerivAt (fun y=>time (f y)) (dot3 (slope (f s)) v) s
  achronal : ∀p,0<p.z→norm3 (slope p)≤1

def TimeGraph.lift (Γ : TimeGraph) (p : UpperCoord) : Event := ⟨Γ.time p,p⟩
def TimeGraph.push (Γ : TimeGraph) (p a : UpperCoord) : Event := ⟨dot3 (Γ.slope p) a,a⟩
def TimeGraph.density (Γ : TimeGraph) (p a b : UpperCoord) := adsArea (Γ.lift p) (Γ.push p a) (Γ.push p b)

structure EventVelocityAt (f : ℝ→Event) (v : Event) (s : ℝ) : Prop where
  spatial : VelocityAt (fun x=>(f x).spatial) v.spatial s
  temporal : HasDerivAt (fun x=>(f x).time) v.time s

theorem actual_lift_velocity (Γ : TimeGraph) {f : ℝ→UpperCoord} {v : UpperCoord} {s : ℝ} (D : VelocityAt f v s) (Z : 0<(f s).z) :
    EventVelocityAt (fun y=>Γ.lift (f y)) (Γ.push (f s) v) s := ⟨D,Γ.differential D Z⟩

theorem graph_density_formula (Γ : TimeGraph) {p : UpperCoord} (Z : 0<p.z) (a b : UpperCoord) :
    Γ.density p a b=sqrt (covariantGram a b (dot3 (Γ.slope p) a) (dot3 (Γ.slope p) b))/p.z^2 :=
  ads_density_eq (X:=Γ.lift p) (a:=Γ.push p a) (b:=Γ.push p b) Z (achronal_radicand (Γ.slope p) a b (Γ.achronal p Z))

theorem projected_area_upper (Γ : TimeGraph) {p : UpperCoord} (Z : 0<p.z) (a b : UpperCoord) :
    Γ.density p a b≤areaGram p a b := by
  rw [graph_density_formula Γ Z a b,hyper_density_eq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sqrt_le_sqrt
  exact sub_nonneg.mp ((time_deficit a b (dot3 (Γ.slope p) a) (dot3 (Γ.slope p) b)).symm ▸ norm3_nonnegative _)

theorem projected_area_lower (Γ : TimeGraph) {p : UpperCoord} (Z : 0<p.z) (a b : UpperCoord) :
    sqrt (1-norm3 (Γ.slope p))*areaGram p a b≤Γ.density p a b := by
  have K := sub_nonneg.mpr (Γ.achronal p Z)
  rw [graph_density_formula Γ Z a b,hyper_density_eq,←mul_div_assoc,
    ←sqrt_mul K]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sqrt_le_sqrt
  change _≤covariantGram a b (dot3 (Γ.slope p) a) (dot3 (Γ.slope p) b)
  rw [normal_resolves_null]; exact le_add_of_nonneg_right (sq_nonneg _)

def levelTime (t : ℝ) : TimeGraph where
  time := fun _=>t
  slope := fun _=>⟨0,0,0⟩
  differential := by intro f v s _ _; simpa [dot3] using hasDerivAt_const s t
  achronal := by intro p _; norm_num [norm3,dot3]

theorem stationary_graph_area (t : ℝ) {p : UpperCoord} (Z : 0<p.z) (a b : UpperCoord) :
    (levelTime t).density p a b=areaGram p a b := by
  apply le_antisymm (projected_area_upper _ Z _ _)
  simpa [levelTime,norm3,dot3] using projected_area_lower (levelTime t) Z a b

#print axioms projected_area_upper
#print axioms projected_area_lower
end AdS4CFT3.AnnularHRT
