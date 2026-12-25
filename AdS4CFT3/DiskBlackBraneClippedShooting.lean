import AdS4CFT3.DiskBlackBraneSquareChart
import AdS4CFT3.DiskBlackBraneLongAxis

/-!
# Shooting on a clipped slab and the scalar escape barrier

Clipping the arguments supplies a complete globally state-Lipschitz
field without modifying the physical vector on its invariant square.
The cap integral is solved first; later barrier estimates show the
result itself never uses the clipped values on the physical slab.
-/
noncomputable section
open Real Set Metric Filter MeasureTheory
open scoped Topology Interval NNReal
namespace AdS4CFT3.DiskThermal.BlackBrane

def unitClip (r : ℝ) : ℝ := (projIcc 0 1 zero_le_one r).1
def slabRay {a : ℝ} (h : a≤1) (x : ℝ) : ℝ := (projIcc a 1 h (1-x)).1
def clipPhase {a : ℝ} (h : a≤1) (s : Phase) : Phase :=
  let t := slabRay h s.1
  (t,unitClip s.2.1,unitClip (t^2*s.2.2))
def clipShoot {a : ℝ} (h : a≤1) (s : Phase) : ℝ×ℝ := squareField (clipPhase h s)

theorem clip_mem (r : ℝ) : unitClip r∈Icc (0:ℝ) 1 := (projIcc 0 1 zero_le_one r).2
theorem clip_fixed {r : ℝ} (h : r∈Icc (0:ℝ) 1) : unitClip r=r := congrArg Subtype.val (projIcc_of_mem zero_le_one h)
theorem clip_low {r : ℝ} (h : r≤0) : unitClip r=0 := congrArg Subtype.val (projIcc_of_le_left zero_le_one h)
theorem clip_high {r : ℝ} (h : 1≤r) : unitClip r=1 := congrArg Subtype.val (projIcc_of_right_le zero_le_one h)
theorem clip_dist (r s : ℝ) : dist (unitClip r) (unitClip s)≤dist r s := by
  change dist (projIcc 0 1 zero_le_one r) (projIcc 0 1 zero_le_one s) ≤ dist r s
  simpa only [NNReal.coe_one,one_mul] using (LipschitzWith.projIcc (zero_le_one : (0:ℝ)≤1)).dist_le_mul r s

theorem slabRay_mem {a : ℝ} (h : a≤1) (x : ℝ) : slabRay h x∈Icc a 1 := (projIcc a 1 h (1-x)).2
theorem slabRay_fixed {a x : ℝ} (h : a≤1) (hx : x∈Icc (0:ℝ) (1-a)) : slabRay h x=1-x :=
  congrArg Subtype.val (projIcc_of_mem h (show 1-x∈Icc a 1 from ⟨by linarith [hx.2],by linarith [hx.1]⟩))

theorem clipPhase_mem {a : ℝ} (h : a≤1) (s : Phase) : clipPhase h s∈shootingSlab a :=
  ⟨slabRay_mem h s.1,clip_mem _,clip_mem _⟩

theorem clipPhase_cont {a : ℝ} (h : a≤1) : Continuous (clipPhase h) := by
  have z : Continuous unitClip := continuous_subtypeVal.comp (continuous_projIcc (h:=zero_le_one))
  have t1 : Continuous (slabRay h) := continuous_subtypeVal.comp ((continuous_projIcc (h:=h)).comp
    (continuous_const.sub continuous_id))
  have t : Continuous (fun s:Phase=>slabRay h s.1) := t1.comp continuous_fst
  have k : Continuous (fun s:Phase=>s.2.1) := by fun_prop
  have y : Continuous (fun s:Phase=>s.2.2) := by fun_prop
  exact t.prodMk ((z.comp k).prodMk (z.comp ((t.pow 2).mul y)))

theorem clipShoot_regular {a : ℝ} (a0 : 0<a) (a1 : a≤1) : ∃ K, StateRegular K (clipShoot a1) := by
  obtain ⟨K,L⟩ := square_slab_lipschitz a0
  refine ⟨K,?_,?_⟩
  · exact ContinuousOn.comp_continuous (f:=clipPhase a1) (g:=squareField) L.continuousOn
      (clipPhase_cont a1) (clipPhase_mem a1)
  · intro x y z
    let t := slabRay a1 x
    have T := slabRay_mem a1 x
    have p := pow_le_one₀ (n:=2) (a0.le.trans T.1) T.2
    have r := L.dist_le_mul _ (clipPhase_mem a1 (x,y)) _ (clipPhase_mem a1 (x,z))
    apply r.trans (mul_le_mul_of_nonneg_left _ K.coe_nonneg)
    change dist (t,unitClip y.1,unitClip (t^2*y.2)) (t,unitClip z.1,unitClip (t^2*z.2))≤_
    rw [dist_prod_same_left,Prod.dist_eq]
    refine max_le ((clip_dist _ _).trans (le_max_left _ _)) ((clip_dist _ _).trans ?_)
    rw [Real.dist_eq,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ 1*|y.2-z.2| := mul_le_mul_of_nonneg_right p (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact le_max_right _ _

/-- An exterior derivative bound at a barrier prevents first escape;
no derivative is assumed at the initial endpoint. -/
theorem ray_lower_barrier {f : ℝ→ℝ} {d : ℝ} (F : ContinuousOn f (Icc 0 d)) (start : 0≤f 0)
    (df : ∀ x∈Ioo (0:ℝ) d, DifferentiableAt ℝ f x)
    (D : ∀ x∈Ioo (0:ℝ) d, f x<0 → 0≤deriv f x) :
    ∀ x∈Icc (0:ℝ) d, 0≤f x := by
  intro x hx
  by_contra h
  have endNeg := lt_of_not_ge h
  let K := Icc (0:ℝ) x ∩ f ⁻¹' Ici 0
  have F' := F.mono (Icc_subset_Icc_right hx.2)
  have comp : IsCompact K := isCompact_Icc.of_isClosed_subset
    (F'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨s,S⟩ := comp.exists_isGreatest ⟨0,⟨⟨le_rfl,hx.1⟩,start⟩⟩
  have M : MonotoneOn f (Icc s x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (F'.mono (Icc_subset_Icc_left S.1.1.1))
    · intro t ht; rw [interior_Icc] at ht
      exact (df t ⟨S.1.1.1.trans_lt ht.1,ht.2.trans_le hx.2⟩).differentiableWithinAt
    intro t ht; rw [interior_Icc] at ht
    apply D t ⟨S.1.1.1.trans_lt ht.1,ht.2.trans_le hx.2⟩
    by_contra n
    have tm : t∈K := ⟨⟨S.1.1.1.trans ht.1.le,ht.2.le⟩,le_of_not_gt n⟩
    exact ht.1.not_ge (S.2 tm)
  have val := M (left_mem_Icc.mpr S.1.1.2) (right_mem_Icc.mpr S.1.1.2) S.1.1.2
  exact endNeg.not_ge (S.1.2.trans val)

#print axioms clipShoot_regular
#print axioms ray_lower_barrier
end AdS4CFT3.DiskThermal.BlackBrane
