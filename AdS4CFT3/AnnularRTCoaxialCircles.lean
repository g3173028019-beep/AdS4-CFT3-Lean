import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Two disjoint boundary circles as an explicit annular pair

Take circular entangling contours of radii a,b and center separation
d>a+b in the boundary plane of Poincaré AdS₄. Their coaxial limiting
points u,v are the two real roots of a fixed quadratic. An explicit
inversion about v maps the first disk to the interior of a circle and
the second to the exterior of a concentric circle. This is boundary
geometry independently of any RT surface or purity assumption.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.AnnularRT

def axisSum (a b d : ℝ) := (d^2+a^2-b^2)/d
def axisLo (a b d : ℝ) := (axisSum a b d-sqrt ((axisSum a b d)^2-4*a^2))/2
def axisHi (a b d : ℝ) := (axisSum a b d+sqrt ((axisSum a b d)^2-4*a^2))/2

structure Coaxial (a b d u v : ℝ) : Prop where
  lo : 0<u
  radiusBetween : u<a ∧ a<v
  ordered : u<v
  hi : v<d
  product : u*v=a^2
  shiftedProduct : (d-u)*(d-v)=b^2

theorem limiting_points {a b d : ℝ} (ha : 0<a) (hb : 0<b) (sep : a+b<d) :
    Coaxial a b d (axisLo a b d) (axisHi a b d) := by
  let S := axisSum a b d
  let D := sqrt (S^2-4*a^2)
  let u := axisLo a b d
  let v := axisHi a b d
  have dp : 0<d := (add_pos ha hb).trans sep
  have Sx : S*d=d^2+a^2-b^2 := div_mul_cancel₀ _ dp.ne'
  have sa : 2*a<S := by
    apply (lt_div_iff₀ dp).mpr
    have h := sq_lt_sq' (by linarith only [sep,hb]) (by linarith only [sep] : b<d-a)
    nlinarith only [h]
  have sd : S<2*d := by
    apply (div_lt_iff₀ dp).mpr
    have h := sq_lt_sq' (by linarith only [ha,dp]) (by linarith only [sep,hb] : a<d)
    nlinarith only [h,sq_nonneg b]
  have Sp : 0<S := by linarith
  have de : 0<S^2-4*a^2 := by
    have h:=pow_lt_pow_left₀ sa (by positivity) (n:=2) (by norm_num); nlinarith only [h]
  have Dp : 0<D := sqrt_pos.mpr de
  have D2 : D^2=S^2-4*a^2 := sq_sqrt de.le
  have us : u+v=S := by change (S-D)/2+(S+D)/2=S; ring
  have uv : u*v=a^2 := by change ((S-D)/2)*((S+D)/2)=a^2; nlinarith only [D2]
  have sub : (d-u)*(d-v)=b^2 := by nlinarith only [uv,Sx,congrArg (fun x:ℝ=>x*d) us]
  have order : u<v := by change (S-D)/2<(S+D)/2; linarith
  have vp : 0<v := by change 0<(S+D)/2; positivity
  have up : 0<u := pos_of_mul_pos_left (uv.trans_gt (sq_pos_of_pos ha)) vp.le
  have middle : u<a ∧ a<v := by
    constructor
    · by_contra! w
      have Z := mul_lt_mul_of_pos_left order up
      have Q := pow_le_pow_left₀ ha.le w 2
      nlinarith only [Z,Q,uv]
    · by_contra! w
      have Z := mul_lt_mul_of_pos_right order vp
      have Q := pow_le_pow_left₀ vp.le w 2
      nlinarith only [Z,Q,uv]
  have vd : v<d := by
    by_contra! w
    have L : 0<d-u := by linarith only [sd,us,order]
    have n := mul_nonpos_of_nonneg_of_nonpos L.le (sub_nonpos.mpr w)
    nlinarith only [n,sub,sq_pos_of_pos hb]
  exact ⟨up,middle,order,vd,uv,sub⟩

def circleNumerator (c x y : ℝ) := (x-c)^2+y^2
def inversionRatio (u v x y : ℝ) := circleNumerator u x y/circleNumerator v x y

theorem inner_circle_identity {a b d u v : ℝ} (C : Coaxial a b d u v) (x y : ℝ) :
    v*circleNumerator u x y-u*circleNumerator v x y=(v-u)*(circleNumerator 0 x y-a^2) := by
  unfold circleNumerator; rw [←C.product]; ring

theorem outer_circle_identity {a b d u v : ℝ} (C : Coaxial a b d u v) (x y : ℝ) :
    (d-v)*circleNumerator u x y-(d-u)*circleNumerator v x y=
      -(v-u)*(circleNumerator d x y-b^2) := by
  unfold circleNumerator; rw [←C.shiftedProduct]; ring

theorem mapped_inner_disk {a b d u v x y : ℝ} (C : Coaxial a b d u v) (away : 0<circleNumerator v x y) :
    inversionRatio u v x y≤u/v ↔ circleNumerator 0 x y≤a^2 := by
  rw [inversionRatio,div_le_div_iff₀ away (C.lo.trans C.ordered)]
  have e := inner_circle_identity C x y
  constructor
  · intro h; apply sub_nonpos.mp; apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr C.ordered); linarith only [h,e]
  · intro h; have n := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr C.ordered.le) (sub_nonpos.mpr h); linarith only [e,n]

theorem mapped_outer_disk {a b d u v x y : ℝ} (C : Coaxial a b d u v) (away : 0<circleNumerator v x y) :
    (d-u)/(d-v)≤ inversionRatio u v x y ↔ circleNumerator d x y≤b^2 := by
  rw [inversionRatio,div_le_div_iff₀ (sub_pos.mpr C.hi) away]
  have e := outer_circle_identity C x y
  constructor
  · intro h; apply sub_nonpos.mp; apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr C.ordered); linarith only [h,e]
  · intro h; have n := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr C.ordered.le) (sub_nonpos.mpr h); linarith only [e,n]

#print axioms limiting_points
#print axioms mapped_outer_disk
end AdS4CFT3.AnnularRT
