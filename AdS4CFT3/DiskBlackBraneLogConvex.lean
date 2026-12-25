import AdS4CFT3.DiskBlackBraneShiftSupport

/-!
# Strict convexity of exact disk area in logarithmic radius

At θ=(log m)/3, the finite supporting slope of the physical area
is precisely minus the UV canonical momentum. This proves strict
monotonicity of both area and its supporting slope and yields a
two-sided finite-difference bound between any two positive masses.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def expMass (θ : ℝ) := exp (3*θ)
def logArea (θ : ℝ) := onShellArea (expMass θ)
def logResponse (θ : ℝ) := -boundaryMomentum (expMass θ) (physicalDisk (expMass θ)).1 (physicalDisk (expMass θ)).2

theorem expMass_pos (θ : ℝ) : 0<expMass θ := exp_pos _

theorem expMass_shift (x y : ℝ) : expMass y=expMass x*exp (3*(y-x)) := by
  unfold expMass; rw [←exp_add]; congr 1; ring

theorem logResponse_positive (x : ℝ) : 0<logResponse x :=
  neg_pos.mpr (boundaryMomentum_neg (physical_disk_regular (expMass_pos x).le) (expMass_pos x))

theorem logArea_support {x y : ℝ} (h : x≠y) :
    logArea x+(y-x)*logResponse x<logArea y := by
  have H := translation_support_strict (physical_disk_regular (expMass_pos x).le) (physical_disk_regular (expMass_pos y).le)
    (expMass_pos x) (expMass_shift x y) (sub_ne_zero.mpr h.symm)
  rw [physical_disk_area (expMass_pos x).le,physical_disk_area (expMass_pos y).le] at H
  unfold logArea logResponse
  linarith only [H,show (y-x)* -boundaryMomentum (expMass x) (physicalDisk (expMass x)).1 (physicalDisk (expMass x)).2 =
    -((y-x)*boundaryMomentum (expMass x) (physicalDisk (expMass x)).1 (physicalDisk (expMass x)).2) by ring]

theorem logArea_secant {x y : ℝ} (h : x<y) :
    logResponse x<(logArea y-logArea x)/(y-x) ∧ (logArea y-logArea x)/(y-x)<logResponse y := by
  have xy := logArea_support h.ne
  have yx := logArea_support h.ne'
  constructor
  · apply (lt_div_iff₀ (sub_pos.mpr h)).mpr
    linarith only [xy,mul_comm (y-x) (logResponse x)]
  · apply (div_lt_iff₀ (sub_pos.mpr h)).mpr
    linarith only [yx,show (x-y)*logResponse y= -(logResponse y*(y-x)) by ring]

theorem logResponse_strictMono : StrictMono logResponse := fun _ _ xy=>lt_trans (logArea_secant xy).1 (logArea_secant xy).2

theorem logArea_strictMono : StrictMono logArea := fun x y h=>by
  have H := logArea_support h.ne
  linarith [mul_pos (sub_pos.mpr h) (logResponse_positive x)]

theorem logArea_strictConvex : StrictConvexOn ℝ univ logArea := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ xy a b ap bp ab
  let z := a*x+b*y
  have zx : z≠x := by
    intro hz
    have e : b*(y-x)=0 := by
      calc _ = z-(a+b)*x := by unfold z; ring
           _ = 0 := by rw [ab,one_mul,hz,sub_self]
    exact mul_ne_zero bp.ne' (sub_ne_zero.mpr xy.symm) e
  have zy : z≠y := by
    intro hz
    have e : a*(x-y)=0 := by
      calc _ = z-(a+b)*y := by unfold z; ring
           _ = 0 := by rw [ab,one_mul,hz,sub_self]
    exact mul_ne_zero ap.ne' (sub_ne_zero.mpr xy) e
  have L := add_lt_add (mul_lt_mul_of_pos_left (logArea_support zx) ap) (mul_lt_mul_of_pos_left (logArea_support zy) bp)
  have id : a*(logArea z+(x-z)*logResponse z)+b*(logArea z+(y-z)*logResponse z)=logArea z := by
    calc _ = (a+b)*logArea z+(a*x+b*y-(a+b)*z)*logResponse z := by ring
         _ = _ := by rw [ab,one_mul,one_mul,show a*x+b*y=z from rfl,sub_self,zero_mul,add_zero]
  rw [id] at L
  exact L

theorem secant_between {x y : ℝ} (h : y≠x) :
    min (logResponse x) (logResponse y) ≤ (logArea y-logArea x)/(y-x) ∧
    (logArea y-logArea x)/(y-x) ≤ max (logResponse x) (logResponse y) := by
  rcases lt_or_gt_of_ne h with lt|gt
  · have S := logArea_secant lt
    rw [min_eq_right (logResponse_strictMono lt).le,max_eq_left (logResponse_strictMono lt).le]
    rw [show (logArea y-logArea x)/(y-x)=(logArea x-logArea y)/(x-y) by rw [←neg_sub x y,←neg_sub (logArea x) (logArea y),neg_div_neg_eq]]
    exact ⟨S.1.le,S.2.le⟩
  · rw [min_eq_left (logResponse_strictMono gt).le,max_eq_right (logResponse_strictMono gt).le]
    exact ⟨(logArea_secant gt).1.le,(logArea_secant gt).2.le⟩

#print axioms logArea_strictConvex
#print axioms logArea_secant
end AdS4CFT3.DiskThermal.BlackBrane
