import AdS4CFT3.DiskBlackBraneLastContact

/-!
# Actual transverse Euclidean intersections, not just radius inequalities

Choose Cartesian boundary axes along the line between the two centers.
Two circular horizons at fixed holographic depth have a common point
precisely when |b−a|≤d≤a+b. Their intersection chord and half-length are
computed explicitly. The Heron product vanishes exactly at internal or
external tangency, so the last-contact inequalities have their literal
geometric meaning for the AdS₄ thermal surfaces.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

def commonRim (a b d : ℝ) (x y : ℝ) : Prop :=
  x^2+y^2=a^2 ∧ (x-d)^2+y^2=b^2
def chordAbscissa (a b d : ℝ) := (a^2-b^2+d^2)/(2*d)
def chordDiscriminant (a b d : ℝ) := ((a+b)^2-d^2)*(d^2-(b-a)^2)
def chordHeight (a b d : ℝ) := sqrt (chordDiscriminant a b d)/(2*d)

theorem commonRim_abscissa {a b d x y : ℝ} (dp : 0<d) (P : commonRim a b d x y) :
    x=chordAbscissa a b d := by
  unfold chordAbscissa
  exact (eq_div_iff (mul_pos (by norm_num) dp).ne').mpr (by nlinarith only [P.1,P.2])

theorem chord_squared_identity (a b d : ℝ) :
    (a^2-b^2+d^2)^2+chordDiscriminant a b d=(2*d)^2*a^2 := by
  unfold chordDiscriminant; ring

theorem commonRim_heron {a b d x y : ℝ} (P : commonRim a b d x y) :
    (2*d*y)^2=chordDiscriminant a b d := by
  have S : (2*d*x)^2=(a^2-b^2+d^2)^2 := congrArg (·^2) (show 2*d*x=a^2-b^2+d^2 by nlinarith only [P.1,P.2])
  have T := chord_squared_identity a b d
  linear_combination (norm:=ring_nf) (2*d)^2*P.1-S-T

theorem commonRim_range {a b d x y : ℝ} (ap : 0≤a) (ab : a≤b) (dp : 0<d) (P : commonRim a b d x y) :
    b-a≤d ∧ d≤a+b := by
  have B := ap.trans ab
  have G : 0≤chordDiscriminant a b d := (commonRim_heron P) ▸ sq_nonneg (2*d*y)
  have lo : 0≤b-a := sub_nonneg.mpr ab
  have hi : b-a≤a+b := by linarith
  constructor
  · by_contra! h
    have L := pow_lt_pow_left₀ h dp.le (n:=2) (by norm_num)
    have U := pow_lt_pow_left₀ (h.trans_le hi) dp.le (n:=2) (by norm_num)
    exact G.not_gt (mul_neg_of_pos_of_neg (sub_pos.mpr U) (sub_neg.mpr L))
  · by_contra! h
    have L := pow_lt_pow_left₀ (hi.trans_lt h) lo (n:=2) (by norm_num)
    have U := pow_lt_pow_left₀ h (add_nonneg ap B) (n:=2) (by norm_num)
    exact G.not_gt (mul_neg_of_neg_of_pos (sub_neg.mpr U) (sub_pos.mpr L))

theorem chordDiscriminant_nonneg {a b d : ℝ} (ap : 0≤a) (ab : a≤b) (dp : 0≤d) (lo : b-a≤d) (hi : d≤a+b) :
    0≤chordDiscriminant a b d :=
  mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ dp hi 2))
    (sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr ab) lo 2))

theorem chord_construct {a b d : ℝ} (dp : 0<d) (C : 0≤chordDiscriminant a b d) :
    commonRim a b d (chordAbscissa a b d) (chordHeight a b d) := by
  have sq := sq_sqrt C
  have I := chord_squared_identity a b d
  have f : (chordAbscissa a b d)^2+(chordHeight a b d)^2=a^2 := by
    unfold chordAbscissa chordHeight; rw [div_pow,div_pow,sq]
    field_simp [dp.ne']; nlinarith only [I]
  refine ⟨f,?_⟩
  have X : chordAbscissa a b d*(2*d)=a^2-b^2+d^2 := by unfold chordAbscissa; field_simp [dp.ne']
  nlinarith only [X,f]

theorem commonRim_exists_iff {a b d : ℝ} (ap : 0≤a) (ab : a≤b) (dp : 0<d) :
    (∃x y,commonRim a b d x y) ↔ b-a≤d ∧ d≤a+b := by
  constructor
  · rintro ⟨x,y,P⟩; exact commonRim_range ap ab dp P
  · rintro ⟨l,h⟩
    exact ⟨_,_,chord_construct dp (chordDiscriminant_nonneg ap ab dp.le l h)⟩

theorem commonRim_two_points {a b d : ℝ} (ab : a≤b) (dp : 0<d) (lo : b-a<d) (hi : d<a+b) :
    0<chordHeight a b d ∧ commonRim a b d (chordAbscissa a b d) (chordHeight a b d) ∧
      commonRim a b d (chordAbscissa a b d) (-(chordHeight a b d)) ∧
      ∀x y,commonRim a b d x y → x=chordAbscissa a b d ∧ (y=chordHeight a b d ∨ y= -(chordHeight a b d)) := by
  have G : 0<chordDiscriminant a b d := mul_pos (sub_pos.mpr (pow_lt_pow_left₀ hi dp.le (by norm_num)))
    (sub_pos.mpr (pow_lt_pow_left₀ lo (sub_nonneg.mpr ab) (by norm_num)))
  have C := chord_construct dp G.le
  refine ⟨div_pos (sqrt_pos.mpr G) (mul_pos (by norm_num) dp),C,⟨by simpa only [neg_sq] using C.1,by simpa only [neg_sq] using C.2⟩,?_⟩
  intro x y P; have X := commonRim_abscissa dp P
  refine ⟨X,?_⟩
  have F : y^2=(chordHeight a b d)^2 := by rw [X] at P; linarith only [P.1,C.1]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp F

theorem commonRim_tangency {a b d : ℝ} (dp : 0<d) (tangent : d=b-a ∨ d=a+b) :
    commonRim a b d (chordAbscissa a b d) 0 ∧ ∀x y,commonRim a b d x y → x=chordAbscissa a b d ∧ y=0 := by
  have G : chordDiscriminant a b d=0 := by rcases tangent with e|e <;> simp [chordDiscriminant,e]
  have Z : chordHeight a b d=0 := by simp [chordHeight,G]
  have C := chord_construct dp G.ge
  refine ⟨by simpa only [Z] using C,?_⟩
  intro x y P
  have W := commonRim_heron P; rw [G] at W
  have e : 2*d*y=0 := (pow_eq_zero_iff (by norm_num : (2:ℕ)≠0)).mp W
  exact ⟨commonRim_abscissa dp P,(mul_eq_zero.mp e).resolve_left (mul_pos (by norm_num) dp).ne'⟩

#print axioms commonRim_two_points
#print axioms commonRim_tangency
end AdS4CFT3.DiskThermal.BlackBrane
