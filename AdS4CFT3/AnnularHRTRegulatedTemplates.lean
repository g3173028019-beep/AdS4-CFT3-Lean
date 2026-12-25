import AdS4CFT3.AnnularHRTRevolutionData
import AdS4CFT3.AnnularHRTGraphMaximin

/-!
# Concrete, regulator-respecting spatial templates for covariant maximin

This class contains annuli and two caps whose actual meridians land on
the specified data and stay entirely at z≥δ. Every one of these
parametrized surfaces has a static coarea certificate; no presumed
value of its area is required at admission. Both minimizing comparison
families from the fixed-rim construction are shown to belong.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularHRT
open AdS4CFT3.AnnularRT

def singleSheet (m : RevolvedStrip) : ChartedSheet :=
  combineSheets (revolvePatch m) emptyPatch (revolve_patch_finite m) empty_patch_finite
def doubleSheet (m n : RevolvedStrip) : ChartedSheet :=
  combineSheets (revolvePatch m) (revolvePatch n) (revolve_patch_finite m) (revolve_patch_finite n)
def retained (m : RevolvedStrip) (δ : ℝ) := ∀s∈Icc m.lo m.hi,δ≤depth (m.c.height s) (m.c.logScale s)

def circularTemplates (r R δ : ℝ) : Set ChartedSheet := {S |
  (∃m:RevolvedStrip,m.start=circularRim r δ ∧ m.stop=circularRim R δ ∧ retained m δ ∧ S=singleSheet m) ∨
  (∃m n:RevolvedStrip,m.start.height=1 ∧ n.start.height=1 ∧ m.stop=circularRim r δ ∧ n.stop=circularRim R δ ∧
    retained m δ ∧ retained n δ ∧ S=doubleSheet m n)}

theorem single_sheet_area (m : RevolvedStrip) : (singleSheet m).spatialArea=2*π*m.mass := by
  unfold singleSheet; rw [combine_static_area,revolve_patch_area,empty_patch_area,add_zero]
theorem double_sheet_area (m n : RevolvedStrip) : (doubleSheet m n).spatialArea=2*π*(m.mass+n.mass) := by
  unfold doubleSheet; rw [combine_static_area,revolve_patch_area,revolve_patch_area]; ring

theorem template_has_geometric_certificate {r R δ : ℝ} {S : ChartedSheet} (H : S∈circularTemplates r R δ) :
    PolarCovers (circularRim r δ) (circularRim R δ) S.spatialArea := by
  rcases H with ⟨m,L,U,_,rfl⟩|⟨m,n,a,b,L,U,_,_,rfl⟩
  · rw [←L,←U,single_sheet_area]; exact Or.inl ⟨1,annulusAtlas m,annulus_atlas_area m⟩
  · rw [←L,←U,double_sheet_area]; exact Or.inl ⟨2,capsAtlas m n a b,caps_atlas_area m n a b⟩

private theorem equal_end {p q : FiberEnd} (h : p.height=q.height) (u : p.scale=q.scale) : p=q := by
  cases p; cases q; simp_all

theorem fixed_connected_template {r R a : ℝ} (rp : 0<r) (sep : r<R) (A : a∈Ioo (0:ℝ) 1) (fit : halfWidth a=boundaryWidth r R) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∃S∈circularTemplates r R δ,S.spatialArea=2*π*fixedConnected a r R δ := by
  have G := (source_gap_tends A rp (rp.trans sep)).eventually_const_lt (mul_pos (by norm_num : (0:ℝ)<2) (halfWidth_positive A))
  filter_upwards [exact_angle_spec rp A.1,exact_angle_spec (rp.trans sep) A.1,G,fixed_family_area_eq A rp (rp.trans sep),
    fitted_depth_retains A rp sep fit] with δ L H gap area bulk
  let m := fittedSheet A r R δ L.1 H.1
  have v : m.start=circularRim r δ := by
    apply equal_end L.2; change fittedLog a r R δ (exactAngle a r δ)=_; simp [fittedLog]
  have w : m.stop=circularRim R δ := by
    apply equal_end
    · change zeta a (π-exactAngle a R δ)=_; simpa only [zeta,sin_pi_sub] using H.2
    · change (circularRim r δ).scale+(2*cutoffWidth r R δ/sourceGap a r R δ)*sourceGap a r R δ=_
      rw [div_mul_cancel₀ _ gap.ne']; unfold cutoffWidth; ring
  refine ⟨singleSheet m,Or.inl ⟨m,v,w,bulk,rfl⟩,?_⟩
  rw [single_sheet_area,area]; rfl

theorem fixed_cap_retained {r δ : ℝ} (rp : 0<r) (D : 0<δ) :
    retained (singleCap (circularRim r δ) (circular_rim_height rp D)) δ := by
  intro s S
  have T : s≤1-(circularRim r δ).height := S.2
  change δ≤exp (circularRim r δ).scale*(1-s)
  calc δ=exp (circularRim r δ).scale*(circularRim r δ).height := (actual_circular_rim rp D).2.symm
       _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [T]) (exp_pos _).le

theorem fixed_disconnected_template {r R δ : ℝ} (rp : 0<r) (Rp : 0<R) (D : 0<δ) :
    ∃S∈circularTemplates r R δ,S.spatialArea=2*π*fixedDisconnected r R δ := by
  let m := singleCap (circularRim r δ) (circular_rim_height rp D)
  let n := singleCap (circularRim R δ) (circular_rim_height Rp D)
  obtain ⟨a,L⟩ := single_cap_end (circularRim r δ) (circular_rim_height rp D)
  obtain ⟨b,H⟩ := single_cap_end (circularRim R δ) (circular_rim_height Rp D)
  refine ⟨doubleSheet m n,Or.inr ⟨m,n,a,b,L,H,fixed_cap_retained rp D,fixed_cap_retained Rp D,rfl⟩,?_⟩
  rw [double_sheet_area]
  have hi (x : ℝ) (p : 0<x) : δ≤sphereRadius x δ :=
    ((lt_sqrt D.le).mpr (by linarith only [sq_pos_of_pos p])).le
  have F := disconnected_finite_exact D (hi r rp) (hi R Rp)
  dsimp only [m,n]; rw [single_cap_mass,single_cap_mass]
  change _*((1/(δ/sphereRadius r δ)-1)+(1/(δ/sphereRadius R δ)-1))=_*disconnectedPhysical _ _ _
  simp only [one_div_div,add_div] at F ⊢; congr 1; linarith only [F]

theorem optimal_template_family {r R : ℝ} (rp : 0<r) (sep : r<R) :
    ∃f:ℝ→ℝ,(∀ᶠ δ in 𝓝[>] (0:ℝ),∃S∈circularTemplates r R δ,S.spatialArea=2*π*f δ) ∧
      Tendsto (fun δ=>f δ-(r+R)/δ) (𝓝[>] 0) (𝓝 (2*optimizedHalf (boundaryWidth r R))) := by
  obtain ⟨f,T,lim⟩ := exact_fixed_trial_bound rp sep
  refine ⟨f,?_,lim⟩
  rcases T with disc|⟨a,A,fit,conn⟩
  · subst f
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with δ D
    exact fixed_disconnected_template rp (rp.trans sep) D
  · subst f; exact fixed_connected_template rp sep A fit

#print axioms optimal_template_family
end AdS4CFT3.AnnularHRT
