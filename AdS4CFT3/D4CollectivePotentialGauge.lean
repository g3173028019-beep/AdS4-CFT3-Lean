import AdS4CFT3.D4CollectiveDoubleKoszul

/-! # Exact ambiguity of the symmetric potential

The symmetric potential for a constrained double form is not unique.
Adding the product of the defining hyperplane covector with a vector
(in the symmetric slots) gives zero double wedge. Conversely, the
entire kernel is of this form. This is an equality in the polynomial
ring, with no chart denominators: discarding an arbitrary component by
a pointwise gauge choice would not suffice for counting global sections.
-/
noncomputable section
namespace AdS4CFT3.D4CollectivePotentialGauge
open MvPolynomial
open D4CollectiveSymmetricCore (F P H)
open D4CollectiveDoubleKoszul (x Two Four divergence closed1 closed2 doubleWedge)

def shift (v : F → P) (i k : F) : P := x i*v k + x k*v i
def blade (s : Two) (i j k : F) : P := x i*s j k - x j*s i k
def curlDiv (s : Two) (i j : F) : P := divergence (blade s i j)
def b (s : Two) (j : F) : P := divergence fun i => curlDiv s i j
def remainder (d : ℕ) (s : Two) (i k : F) : P :=
  (((d:P)+4)*((d:P)+2))*s i k - x k * b s i
def e (d : ℕ) (s : Two) (k : F) : P := divergence fun i => remainder d s i k
def primitive (d : ℕ) (s : Two) (k : F) : P := e d s k + ((d:P)+3)*b s k

theorem null_shift (v : F → P) (i j k l : F) :
    doubleWedge (shift v) i j k l = 0 := by
  simp only [doubleWedge,shift]; ring

theorem coordinate_nonzero (i : F) : x i ≠ 0 := X_ne_zero i

theorem shift_injective : Function.Injective shift := by
  intro v w h
  funext i
  have q := congrFun (congrFun h i) i
  change x i*v i + x i*v i = x i*w i+x i*w i at q
  have g : (2:P)*x i * (v i - w i)=0 := by linear_combination q
  exact sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left
    (mul_ne_zero (by norm_num) (coordinate_nonzero i)))

theorem double_as_blade (s : Two) (i j k l : F) :
    doubleWedge s i j k l = x k * blade s i j l - x l * blade s i j k := by
  simp only [doubleWedge,blade]; ring

theorem blade_cycle (s : Two) (k : F) : closed2 (fun i j=>blade s i j k) := by
  intro i j l
  simp only [blade]; ring

theorem blade_hom {d : ℕ} {s : Two} (hs : ∀ i j, (s i j).IsHomogeneous d)
    (i j k : F) : (blade s i j k).IsHomogeneous (d+1) := by
  apply (homogeneousSubmodule F ℂ (d+1)).sub_mem
  · rw [mul_comm]
    exact (hs j k).mul (isHomogeneous_X ℂ i)
  · rw [mul_comm]
    exact (hs i k).mul (isHomogeneous_X ℂ j)

theorem curl_hom {d : ℕ} {s : Two} (hs : ∀ i j, (s i j).IsHomogeneous d) (i j : F) :
    (curlDiv s i j).IsHomogeneous d := by
  simpa [curlDiv] using D4CollectiveDoubleKoszul.div_hom (blade_hom hs i j)

theorem first_primitive {d : ℕ} {s : Two} (hs : ∀ i j, (s i j).IsHomogeneous d)
    (h : ∀ i j k l, doubleWedge s i j k l = 0) (i j k : F) :
    ((d:P)+4)*blade s i j k = x k * curlDiv s i j := by
  have c : closed1 (blade s i j) := by
    intro k l; rw [← double_as_blade,h]
  have a := D4CollectiveDoubleKoszul.one_exact (blade_hom hs i j) c k
  push_cast at a
  unfold curlDiv; linear_combination a

theorem curl_alt (s : Two) (i j : F) : curlDiv s i j = -curlDiv s j i := by
  simp only [curlDiv,divergence,blade,map_sub,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro k _; abel

theorem curl_closed {d : ℕ} {s : Two} (hs : ∀ i j, (s i j).IsHomogeneous d)
    (h : ∀ i j k l, doubleWedge s i j k l = 0) : closed2 (curlDiv s) := by
  intro i j k
  have a := first_primitive hs h j k 0
  have b := first_primitive hs h i k 0
  have c := first_primitive hs h i j 0
  have g : x 0 * (x i*curlDiv s j k-x j*curlDiv s i k+x k*curlDiv s i j) = 0 := by
    linear_combination ((d:P)+4) * (blade_cycle s 0 i j k) - x i*a + x j*b - x k*c
  exact (mul_eq_zero.mp g).resolve_left (coordinate_nonzero 0)

theorem second_primitive {d : ℕ} {s : Two} (hs : ∀ i j, (s i j).IsHomogeneous d)
    (h : ∀ i j k l, doubleWedge s i j k l = 0) (i j : F) :
    ((d:P)+2)*curlDiv s i j = x i*b s j - x j*b s i :=
  D4CollectiveDoubleKoszul.two_exact (curl_hom hs) (curl_alt s) (curl_closed hs h) i j

theorem remainder_closed {d : ℕ} {s : Two} (hs : ∀ i j, (s i j).IsHomogeneous d)
    (h : ∀ i j k l, doubleWedge s i j k l = 0) (k : F) :
    closed1 (fun i => remainder d s i k) := by
  intro i j
  have a := first_primitive hs h i j k
  have g := second_primitive hs h i j
  unfold blade at a
  unfold remainder
  linear_combination ((d:P)+2) * a + x k * g

theorem b_hom {n : ℕ} {s : Two} (hs : ∀ i j, (s i j).IsHomogeneous (n+1))
    (i : F) : (b s i).IsHomogeneous n := by
  simpa [b] using D4CollectiveDoubleKoszul.div_hom (fun k=>curl_hom hs k i)

theorem remainder_hom {n : ℕ} {s : Two} (hs : ∀ i j, (s i j).IsHomogeneous (n+1))
    (i k : F) : (remainder (n+1) s i k).IsHomogeneous (n+1) := by
  apply (homogeneousSubmodule F ℂ (n+1)).sub_mem
  · change (_ * s i k).IsHomogeneous (n+1)
    simpa only [map_mul,map_add,map_natCast,map_ofNat] using
      (hs i k).C_mul ((((n+1:ℕ):ℂ)+4)*(((n+1:ℕ):ℂ)+2))
  · rw [mul_comm]
    exact (b_hom hs i).mul (isHomogeneous_X ℂ k)

theorem primitive_hom {n : ℕ} {s : Two} (hs : ∀ i j, (s i j).IsHomogeneous (n+1))
    (k : F) : (primitive (n+1) s k).IsHomogeneous n := by
  apply (homogeneousSubmodule F ℂ n).add_mem
  · change (e (n+1) s k).IsHomogeneous n
    simpa [e] using D4CollectiveDoubleKoszul.div_hom (fun i=>remainder_hom hs i k)
  · change (_ * b s k).IsHomogeneous n
    simpa only [map_add,map_natCast,map_ofNat] using
      (b_hom hs k).C_mul (((n+1:ℕ):ℂ)+3)

theorem remainder_lift {n : ℕ} {s : Two} (hs : ∀ i j, (s i j).IsHomogeneous (n+1))
    (h : ∀ i j k l, doubleWedge s i j k l = 0) (i k : F) :
    (((n+1:ℕ):P)+3)*remainder (n+1) s i k = x i*e (n+1) s k :=
  D4CollectiveDoubleKoszul.one_exact (fun j=>remainder_hom hs j k) (remainder_closed hs h k) i

def factor (d : ℕ) : ℂ := 2*((d:ℂ)+4)*((d:ℂ)+2)*((d:ℂ)+3)

theorem factor_ne (d : ℕ) : factor d ≠ 0 := by
  unfold factor
  have h (n:ℕ) (hn:0<n) : (d:ℂ)+n≠0 := by exact_mod_cast (by omega : d+n≠0)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (h 4 (by omega)))
    (h 2 (by omega))) (h 3 (by omega))

theorem symmetric_kernel {n : ℕ} {s : Two} (hs : ∀ i j, (s i j).IsHomogeneous (n+1))
    (sy : ∀ i j, s i j = s j i) (h : ∀ i j k l, doubleWedge s i j k l = 0)
    (i k : F) : C (factor (n+1)) * s i k = shift (primitive (n+1) s) i k := by
  have a := remainder_lift hs h i k
  have c := remainder_lift hs h k i
  rw [remainder] at a c
  rw [sy k i] at c
  simp only [shift,primitive,factor,map_mul,map_add,map_natCast,map_ofNat]
  linear_combination a + c

/-- At homogeneous degree zero the gauge kernel vanishes rather than
being represented by hypothetical sections in degree −1. -/
theorem constants_kernel {s : Two} (hs : ∀ i j, (s i j).IsHomogeneous 0)
    (h : ∀ i j k l, doubleWedge s i j k l = 0) (j l : F) : s j l = 0 := by
  obtain ⟨i,hi,hi'⟩ : ∃ i : F, i ≠ j ∧ i ≠ l := by
    fin_cases j <;> fin_cases l <;> decide
  let y : F → ℂ := Pi.single i 1
  have yi : y i=1 := by simp [y]
  have yj : y j=0 := by simp [y,Pi.single_apply,hi,Ne.symm hi]
  have yl : y l=0 := by simp [y,Pi.single_apply,hi',Ne.symm hi']
  have L := congrArg (eval y) (h i j i l)
  simp only [doubleWedge,x,map_sub,map_mul,map_zero,eval_X,yi,yj,yl,one_mul,
    zero_mul,sub_zero,mul_zero] at L
  have q := hs j l
  rw [← totalDegree_zero_iff_isHomogeneous,totalDegree_eq_zero_iff_eq_C] at q
  rw [q,eval_C] at L
  rw [q,L,map_zero]

end AdS4CFT3.D4CollectivePotentialGauge
#print axioms AdS4CFT3.D4CollectivePotentialGauge.symmetric_kernel
#print axioms AdS4CFT3.D4CollectivePotentialGauge.constants_kernel
