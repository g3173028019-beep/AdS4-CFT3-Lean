import AdS4CFT3.DiskBlackBraneAxisFixedPoint

/-!
# Compact charge coordinates for shooting from the planar horizon

With load k and j=−t²P/(1−t²), the physical strip is a fixed unit
square. All apparent inverse powers of (1−k) cancel in the inward
evolution of k and outward-axis source for y=j/t². The regular field
extends *to k=1* on every slab t≥a>0, including its top axis t=1.
The horizon is a comparison solution, not an exterior RT surface.
-/
noncomputable section
open Real Set Metric
namespace AdS4CFT3.DiskThermal.BlackBrane

def squareGap (t k j : ℝ) := taper t k-(1-k)*ang t*j^2
def squareNorm (t k j : ℝ) := sqrt (1/squareGap t k j)
def squareDrive (t k j : ℝ) := 1-t*j*squareNorm t k j
def inwardLoad (t k j : ℝ) := -3*k*(1-k)*squareDrive t k j/(t*taper t k)
def inwardCharge (t k j : ℝ) := 3*k*(squareDrive t k j)^2/(2*t^2*(taper t k)^2*squareNorm t k j)
def squareField (s : Phase) : ℝ×ℝ := (inwardLoad s.1 s.2.1 s.2.2,inwardCharge s.1 s.2.1 s.2.2)
def shootingSlab (a : ℝ) : Set Phase := Icc a 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)

theorem square_gap_bounds {t k j : ℝ} (ht : t∈Icc (0:ℝ) 1) (hk : k∈Icc (0:ℝ) 1)
    (hj : j∈Icc (0:ℝ) 1) : t^2≤squareGap t k j ∧ squareGap t k j≤taper t k ∧ taper t k≤1 := by
  have a0 : 0≤ang t := sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)
  have k0 := sub_nonneg.mpr hk.2
  have B := mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=2) hj.1 hj.2) (mul_nonneg k0 a0)
  unfold squareGap
  constructor
  · rw [taper_alt]; nlinarith
  · exact ⟨sub_le_self _ (mul_nonneg (mul_nonneg k0 a0) (sq_nonneg j)),sub_le_self _ (mul_nonneg a0 hk.1)⟩

theorem square_drive_bounds {t k j : ℝ} (ht : t∈Ioc (0:ℝ) 1) (hk : k∈Icc (0:ℝ) 1)
    (hj : j∈Icc (0:ℝ) 1) : 0≤squareDrive t k j ∧ squareDrive t k j≤1 := by
  have D := (square_gap_bounds (Ioc_subset_Icc_self ht) hk hj).1
  have dp : 0<squareGap t k j := (sq_pos_of_pos ht.1).trans_le D
  have N : 0<squareNorm t k j := sqrt_pos.mpr (one_div_pos.mpr dp)
  have S : (squareNorm t k j)^2=1/squareGap t k j := sq_sqrt (one_div_pos.mpr dp).le
  have Q : (t*squareNorm t k j)^2≤1 := by
    rw [mul_pow,S,mul_one_div,div_le_one dp]; exact D
  have r : t*squareNorm t k j≤1 := by nlinarith [sq_nonneg (t*squareNorm t k j-1)]
  have R := mul_le_mul_of_nonneg_left hj.2 (mul_nonneg ht.1.le N.le)
  unfold squareDrive; constructor
  · nlinarith
  · exact sub_le_self _ (mul_nonneg (mul_nonneg ht.1.le hj.1) N.le)

theorem inward_field_sign {t k j : ℝ} (ht : t∈Ioc (0:ℝ) 1) (hk : k∈Icc (0:ℝ) 1)
    (hj : j∈Icc (0:ℝ) 1) : inwardLoad t k j≤0 ∧ 0 ≤ inwardCharge t k j := by
  have G := square_gap_bounds (Ioc_subset_Icc_self ht) hk hj
  have tp := (sq_pos_of_pos ht.1).trans_le (G.1.trans G.2.1)
  have sg := (square_drive_bounds ht hk hj).1
  unfold inwardLoad inwardCharge
  exact ⟨div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hk.1) (sub_nonneg.mpr hk.2)) sg)
    (mul_nonneg ht.1.le tp.le),div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk.1) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)) (sqrt_nonneg _))⟩

theorem square_fold (k : ℝ) {t : ℝ} (ht : 0<t) :
    squareGap t k 1=t^2 ∧ squareNorm t k 1=1/t ∧ squareDrive t k 1=0 ∧ inwardCharge t k 1=0 := by
  have G : squareGap t k 1=t^2 := by unfold squareGap taper ang; ring
  have N : squareNorm t k 1=1/t := by
    unfold squareNorm; rw [G,Real.sqrt_div (by norm_num : (0:ℝ)≤1),sqrt_one,Real.sqrt_sq ht.le]
  have D : squareDrive t k 1=0 := by unfold squareDrive; rw [N]; field_simp [ht.ne']; ring
  exact ⟨G,N,D,by simp [inwardCharge,D]⟩

theorem horizon_load_static (t j : ℝ) : inwardLoad t 1 j=0 := by simp [inwardLoad]

theorem inward_vacuum (t j : ℝ) : inwardLoad t 0 j=0 ∧ inwardCharge t 0 j=0 := by simp [inwardLoad,inwardCharge]

theorem square_chart_smooth {a : ℝ} (a0 : 0<a) {s : Phase} (hs : s∈shootingSlab a) :
    ContDiffAt ℝ 1 squareField s := by
  have ht : s.1∈Ioc (0:ℝ) 1 := ⟨a0.trans_le hs.1.1,hs.1.2⟩
  have G := square_gap_bounds (Ioc_subset_Icc_self ht) hs.2.1 hs.2.2
  have g0 := (sq_pos_of_pos ht.1).trans_le G.1
  have tp := g0.trans_le G.2.1
  have N := sqrt_pos.mpr (one_div_pos.mpr g0)
  have t : ContDiffAt ℝ 1 (fun q:Phase=>q.1) s := by fun_prop
  have k : ContDiffAt ℝ 1 (fun q:Phase=>q.2.1) s := by fun_prop
  have j : ContDiffAt ℝ 1 (fun q:Phase=>q.2.2) s := by fun_prop
  have o : ContDiffAt ℝ 1 (fun _:Phase=>(1:ℝ)) s := contDiffAt_const
  have three : ContDiffAt ℝ 1 (fun _:Phase=>(3:ℝ)) s := contDiffAt_const
  have two : ContDiffAt ℝ 1 (fun _:Phase=>(2:ℝ)) s := contDiffAt_const
  have ang' := o.sub (t.pow 2)
  have τ := o.sub (ang'.mul k)
  have gap := τ.sub (((o.sub k).mul ang').mul (j.pow 2))
  have n := (o.div gap g0.ne').sqrt (one_div_pos.mpr g0).ne'
  have d := o.sub ((t.mul j).mul n)
  exact ((((three.neg.mul k).mul (o.sub k)).mul d).div (t.mul τ) (mul_pos ht.1 tp).ne').prodMk
    (((three.mul k).mul (d.pow 2)).div (((two.mul (t.pow 2)).mul (τ.pow 2)).mul n)
      (mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos ht.1)) (sq_pos_of_pos tp)) N).ne')

theorem square_slab_lipschitz {a : ℝ} (ha : 0<a) : ∃ L, LipschitzOnWith L squareField (shootingSlab a) := by
  have C : ContDiffOn ℝ 1 squareField (shootingSlab a) := fun _ h=>(square_chart_smooth ha h).contDiffWithinAt
  exact C.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

#print axioms square_slab_lipschitz
end AdS4CFT3.DiskThermal.BlackBrane
