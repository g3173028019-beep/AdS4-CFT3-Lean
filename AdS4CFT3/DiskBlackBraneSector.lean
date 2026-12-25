import AdS4CFT3.DiskBlackBraneUV
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Convexity of the physical slope sector

Although the exact radial Lagrangian is not jointly convex everywhere,
each regular thermal disk is on the positive-incline, nonpositive-momentum
sector. Interpolating log radii and slopes preserves this sector. The key
point is that k/(1−(1−t²)k) is increasing and convex in the load, which
itself is convex in the graph height.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

def mix (x y s : ℝ) : ℝ := (1-s)*x+s*y

def loadRatio (t k : ℝ) : ℝ := k/taper t k

structure DiskSector (m t u p : ℝ) : Prop where
  exterior : load m t u < 1
  incline : 0 < 1+t*p
  decay : p ≤ -t*loadRatio t (load m t u)

theorem extremal_in_sector {m : ℝ} {u p : ℝ→ℝ} (s : Extremal m u p) (hm : 0≤m)
    {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) : DiskSector m t (u t) (p t) := by
  have ex := s.exterior t ⟨ht.1,ht.2.le⟩
  refine ⟨ex,incline_pos s ⟨ht.1,ht.2.le⟩,?_⟩
  unfold loadRatio
  rw [←mul_div_assoc,le_div_iff₀ (taper_pos ht ex),mul_comm (p t)]
  exact slope_times_taper s hm ht

theorem mix_lt {x y z s : ℝ} (hx : x<z) (hy : y<z) (hs : s∈Icc (0:ℝ) 1) :
    mix x y s<z := by
  rcases eq_or_lt_of_le hs.2 with r | r
  · subst s; simpa [mix] using hy
  · have h := mul_lt_mul_of_pos_left hx (sub_pos.mpr r)
    have g := mul_le_mul_of_nonneg_left hy.le hs.1
    unfold mix; linarith [show (1-s)*z+s*z=z by ring]

theorem mix_pos {x y s : ℝ} (hx : 0<x) (hy : 0<y) (hs : s∈Icc (0:ℝ) 1) :
    0<mix x y s := by
  rcases eq_or_lt_of_le hs.2 with r | r
  · subst s; simpa [mix] using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr r) hx) (mul_nonneg hs.1 hy.le)

theorem load_mix_le {m t s : ℝ} (hm : 0≤m) (ht : 0≤t) (hs : s∈Icc (0:ℝ) 1) (u v : ℝ) :
    load m t (mix u v s) ≤ mix (load m t u) (load m t v) s := by
  have E := convexOn_exp.2 (x:=3*u) (y:=3*v) (by trivial) (by trivial)
    (sub_nonneg.mpr hs.2) hs.1 (by ring : 1-s+s=1)
  change exp ((1-s)*(3*u)+s*(3*v))≤(1-s)*exp (3*u)+s*exp (3*v) at E
  have D := mul_le_mul_of_nonneg_right E (mul_nonneg hm (pow_nonneg ht 3))
  have U : 3*mix u v s = (1-s)*(3*u)+s*(3*v) := by unfold mix; ring
  unfold load
  rw [U]
  unfold mix
  linarith [show ((1-s)*exp (3*u)+s*exp (3*v))*(m*t^3) =
    (1-s)*(m*exp (3*u)*t^3)+s*(m*exp (3*v)*t^3) by ring,
    show exp ((1-s)*(3*u)+s*(3*v))*(m*t^3)=m*exp ((1-s)*(3*u)+s*(3*v))*t^3 by ring]

theorem loadRatio_mono {t k l : ℝ} (ht : t∈Ioo (0:ℝ) 1) (h : k≤l) (he : l<1) :
    loadRatio t k ≤ loadRatio t l := by
  apply (div_le_div_iff₀ (taper_pos ht (h.trans_lt he)) (taper_pos ht he)).mpr
  unfold taper
  linarith [show k*(1-ang t*l)-l*(1-ang t*k)=k-l by ring]

theorem loadRatio_chord {t k l s : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hk : k<1) (hl : l<1)
    (hs : s∈Icc (0:ℝ) 1) :
    loadRatio t (mix k l s) ≤ mix (loadRatio t k) (loadRatio t l) s := by
  have a := taper_pos ht hk
  have b := taper_pos ht hl
  have c := taper_pos ht (mix_lt hk hl hs)
  have I : mix (loadRatio t k) (loadRatio t l) s-loadRatio t (mix k l s)=
      (1-s)*s*ang t*(k-l)^2/(taper t k*taper t l*taper t (mix k l s)) := by
    unfold loadRatio
    dsimp only [mix] at c ⊢
    field_simp [a.ne',b.ne',c.ne']
    unfold taper
    ring
  have N := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hs.1)
    (ang_pos ht).le) (sq_nonneg (k-l))) (mul_nonneg (mul_nonneg a.le b.le) c.le)
  linarith

theorem DiskSector.interpolate {m t u p v q s : ℝ} (h : DiskSector m t u p) (g : DiskSector m t v q)
    (hm : 0≤m) (ht : t∈Ioo (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) :
    DiskSector m t (mix u v s) (mix p q s) := by
  have K := load_mix_le hm ht.1.le hs u v
  have X := mix_lt h.exterior g.exterior hs
  refine ⟨K.trans_lt X,?_,?_⟩
  · have I := mix_pos h.incline g.incline hs
    rwa [show mix (1+t*p) (1+t*q) s = 1+t*mix p q s by unfold mix; ring] at I
  · have R := (loadRatio_mono ht K X).trans (loadRatio_chord ht h.exterior g.exterior hs)
    have T := mul_le_mul_of_nonpos_left R (neg_nonpos.mpr ht.1.le)
    have a := mul_le_mul_of_nonneg_left h.decay (sub_nonneg.mpr hs.2)
    have b := mul_le_mul_of_nonneg_left g.decay hs.1
    apply le_trans _ T
    simpa only [mix,mul_add] using
      (show (1-s)*p+s*q ≤ -t*((1-s)*loadRatio t (load m t u)+s*loadRatio t (load m t v))
        from by linarith [show -t*((1-s)*loadRatio t (load m t u)+s*loadRatio t (load m t v)) =
          (1-s)*(-t*loadRatio t (load m t u))+s*(-t*loadRatio t (load m t v)) by ring])

/-- A bound on the physical inclination stronger than merely 0 < 1 + tp. -/
theorem DiskSector.incline_bound {m t u p : ℝ} (h : DiskSector m t u p)
    (ht : t∈Ioo (0:ℝ) 1) :
    (1+t*p)*taper t (load m t u) ≤ 1-load m t u := by
  have D := h.decay
  unfold loadRatio at D
  rw [←mul_div_assoc,le_div_iff₀ (taper_pos ht h.exterior)] at D
  have T := mul_le_mul_of_nonneg_left D ht.1.le
  unfold taper ang at T ⊢
  linarith [show (1+t*p)*(1-(1-t^2)*load m t u) - (1-load m t u)=
    t*(p*(1-(1-t^2)*load m t u)) - t*(-t*load m t u) by ring]

#print axioms DiskSector.interpolate
end AdS4CFT3.DiskThermal.BlackBrane
