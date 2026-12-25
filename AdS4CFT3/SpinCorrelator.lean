import AdS4CFT3.CFT
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Euclidean spin-one and spin-two two-point tensors on the separated chart

Cartesian partialD derivatives here are actual one-variable derivatives of
the component functions. The rotation matrix is the differential of sphere
inversion with its scalar dilation removed. We prove transversality and
tracelessness of the standard structures, not existence or normalization of
a current/stress tensor in a particular quantum field theory.
-/
noncomputable section
namespace AdS4CFT3.CFT.Spin

open Real Set Filter

abbrev X := Fin 3 → ℝ
def δ (i j : Fin 3) : ℝ := if i=j then 1 else 0
def dot (x y : X) : ℝ := ∑ i, x i*y i
def sqr (x : X) : ℝ := dot x x
def shift (x : X) (m : Fin 3) (t : ℝ) : X := fun i => x i+t*δ m i
def partialD (m : Fin 3) (F : X→ℝ) (x : X) : ℝ := deriv (fun t => F (shift x m t)) 0
def PartialAt (m : Fin 3) (F : X→ℝ) (x : X) (a : ℝ) : Prop :=
  HasDerivAt (fun t => F (shift x m t)) a 0

@[simp] lemma shift_zero (x : X) (m : Fin 3) : shift x m 0=x := by ext; simp [shift]
lemma delta_symm (i j : Fin 3) : δ i j = δ j i := by simp [δ,eq_comm]
lemma sqr_sum (x : X) : sqr x = ∑ i, x i^2 := by simp [sqr,dot,pow_two]
lemma sqr_pos {x : X} (hx : x≠0) : 0<sqr x := by
  rw [sqr_sum]
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

lemma dot_shift (k x : X) (m : Fin 3) (t : ℝ) : dot k (shift x m t)=dot k x+t*k m := by
  simp only [dot,shift,mul_add,Finset.sum_add_distrib]
  congr 1
  simp [δ,mul_ite,mul_comm]

lemma sqr_shift (x : X) (m : Fin 3) (t : ℝ) :
    sqr (shift x m t) = sqr x + 2*x m*t+t^2 := by
  rw [sqr_sum,sqr_sum]
  simp only [shift,add_sq,Finset.sum_add_distrib,mul_pow]
  simp [δ,mul_ite,apply_ite (·^2)]

lemma coord_has (x : X) (m i : Fin 3) : PartialAt m (fun y => y i) x (δ m i) := by
  change HasDerivAt (fun t : ℝ => x i+t*δ m i) _ _
  apply ((hasDerivAt_const (0:ℝ) (x i)).fun_add ((hasDerivAt_id 0).mul_const (δ m i))).congr_deriv
  simp

lemma sqr_has (x : X) (m : Fin 3) : PartialAt m sqr x (2*x m) := by
  unfold PartialAt
  simp_rw [sqr_shift]
  convert ((hasDerivAt_const (0:ℝ) (sqr x)).fun_add ((hasDerivAt_id 0).const_mul (2*x m))).fun_add
    ((hasDerivAt_id (0:ℝ)).fun_pow 2) using 1 <;> first | rfl | norm_num

/-- Orthogonal reflection carried by centered inversion; the derivative of
    x↦x/|x|² has this as its matrix after removing the factor 1/|x|². -/
def reflection (x : X) (i j : Fin 3) : ℝ := δ i j-2*x i*x j/sqr x

lemma reflection_symm (x : X) (i j : Fin 3) : reflection x i j=reflection x j i := by
  unfold reflection; rw [delta_symm i j]; ring

lemma inversion_differential {x : X} (hx : x≠0) (m i : Fin 3) :
    partialD m (fun y => y i/sqr y) x = reflection x m i/sqr x := by
  have h := (coord_has x m i).fun_div (sqr_has x m) (by simpa using (sqr_pos hx).ne')
  change deriv _ 0 = _
  rw [h.deriv]
  simp only [shift_zero,reflection]
  field_simp [(sqr_pos hx).ne']

def reflectD (x : X) (m i j : Fin 3) : ℝ :=
  -2*(δ m i*x j+x i*δ m j)/sqr x + 4*x i*x j*x m/(sqr x)^2

lemma reflection_has {x : X} (hx : x≠0) (m i j : Fin 3) :
    PartialAt m (fun y => reflection y i j) x (reflectD x m i j) := by
  have h := (hasDerivAt_const (0:ℝ) (δ i j)).sub
    ((((coord_has x m i).const_mul 2).mul (coord_has x m j)).fun_div (sqr_has x m)
      (by simpa using (sqr_pos hx).ne'))
  apply h.congr_deriv
  simp only [Pi.mul_apply,shift_zero,reflectD]
  field_simp [(sqr_pos hx).ne']
  ring

lemma power_has (dim : ℝ) {x : X} (hx : x≠0) (m : Fin 3) :
    PartialAt m (fun y => (sqr y)^(-dim)) x ((sqr x)^(-dim)*(-2*dim*x m/sqr x)) := by
  have hp := sqr_pos hx
  have h := (sqr_has x m).rpow_const (p:=-dim) (Or.inl (show sqr (shift x m 0)≠0 by simpa using hp.ne'))
  apply h.congr_deriv
  simp only [shift_zero,Real.rpow_sub_one hp.ne']
  ring

def vectorTwo (dim : ℝ) (x : X) (i j : Fin 3) := (sqr x)^(-dim)*reflection x i j

lemma vectorTwo_partialD (dim : ℝ) {x : X} (hx : x≠0) (m i j : Fin 3) :
    partialD m (fun y => vectorTwo dim y i j) x =
      (sqr x)^(-dim)*((-2*dim*x m/sqr x)*reflection x i j + reflectD x m i j) := by
  have h := (power_has dim hx m).fun_mul (reflection_has hx m i j)
  change deriv _ 0 = _
  apply HasDerivAt.deriv
  apply h.congr_deriv
  simp only [shift_zero]
  ring

lemma reflect_radial {x : X} (hx : x≠0) (j : Fin 3) :
    (∑ i, x i*reflection x i j) = -x j := by
  unfold reflection
  have he (i : Fin 3) : x i*(δ i j-2*x i*x j/sqr x) =
      x i*δ i j-(x i*x i)*(2*x j/sqr x) := by ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul]
  change _ - sqr x * _ = _
  simp [δ,mul_ite]
  field_simp [(sqr_pos hx).ne']
  ring

lemma reflect_div {x : X} (hx : x≠0) (j : Fin 3) :
    (∑ i, reflectD x i i j) = -4*x j/sqr x := by
  have he (i : Fin 3) : reflectD x i i j =
      -2*x j/sqr x -(x i*δ i j)*(2/sqr x) + (x i*x i)*(4*x j/(sqr x)^2) := by
    unfold reflectD
    rw [show δ i i=1 by simp [δ]]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul]
  change _ - _ + sqr x * _ = _
  simp [δ,mul_ite]
  field_simp [(sqr_pos hx).ne']
  ring

/-- Separated divergence at general Δ: no conservation equation has been imposed. -/
theorem vector_divergence (dim : ℝ) {x : X} (hx : x≠0) (j : Fin 3) :
    (∑ i, partialD i (fun y => vectorTwo dim y i j) x) =
      2*(dim-2)*(sqr x)^(-dim)*x j/sqr x := by
  simp_rw [vectorTwo_partialD dim hx]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,reflect_div hx]
  have h (i : Fin 3) : (-2*dim*x i/sqr x)*reflection x i j =
    (-2*dim/sqr x)*(x i*reflection x i j) := by ring
  simp_rw [h]
  rw [← Finset.mul_sum,reflect_radial hx]
  ring

theorem vector_conserved {x : X} (hx : x≠0) (j : Fin 3) :
    (∑ i, partialD i (fun y => vectorTwo 2 y i j) x) = 0 := by
  rw [vector_divergence 2 hx]; ring


lemma reflection_orthogonal {x : X} (hx : x≠0) (k l : Fin 3) :
    (∑ i, reflection x i k*reflection x i l) = δ k l := by
  have he (i : Fin 3) : reflection x i k*reflection x i l =
    (δ i k)*reflection x i l-(x i*reflection x i l)*(2*x k/sqr x) := by
    rw [show reflection x i k = δ i k-2*x i*x k/sqr x from rfl]; ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,reflect_radial hx]
  have hsum : (∑ i, δ i k*reflection x i l) = reflection x k l := by simp [δ,ite_mul]
  rw [hsum,reflection]; ring

lemma reflection_direction {x : X} (hx : x≠0) (j k l : Fin 3) :
    (∑ i, reflection x i k*reflectD x i j l) =
      -2*(reflection x j k*x l+x j*δ l k)/sqr x := by
  have he (i : Fin 3) : reflection x i k*reflectD x i j l =
    (reflection x i k*δ i j)*(-2*x l/sqr x) +
    (reflection x i k*δ i l)*(-2*x j/sqr x) +
    (x i*reflection x i k)*(4*x j*x l/(sqr x)^2) := by unfold reflectD; ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.sum_mul]
  rw [reflect_radial hx]
  have e (a : Fin 3) : (∑ i, reflection x i k*δ i a)=reflection x a k := by simp [δ,mul_ite]
  rw [e,e,show reflection x l k = δ l k-2*x l*x k/sqr x from rfl]
  field_simp [(sqr_pos hx).ne']
  ring

def shape (x : X) (i j k l : Fin 3) : ℝ :=
  (reflection x i k*reflection x j l+reflection x i l*reflection x j k)/2-δ i j*δ k l/3

def shapeD (x : X) (m i j k l : Fin 3) : ℝ :=
  (reflectD x m i k*reflection x j l+reflection x i k*reflectD x m j l+
   (reflectD x m i l*reflection x j k+reflection x i l*reflectD x m j k))/2

lemma shape_has {x : X} (hx : x≠0) (m i j k l : Fin 3) :
    PartialAt m (fun y => shape y i j k l) x (shapeD x m i j k l) := by
  have h := ((((reflection_has hx m i k).fun_mul (reflection_has hx m j l)).fun_add
    ((reflection_has hx m i l).fun_mul (reflection_has hx m j k))).div_const 2).sub_const (δ i j*δ k l/3)
  simpa only [PartialAt,shape,shapeD,shift_zero] using h

lemma shape_trace {x : X} (hx : x≠0) (k l : Fin 3) : (∑ i, shape x i i k l) = 0 := by
  have he (i : Fin 3) : shape x i i k l = reflection x i k*reflection x i l - δ k l/3 := by
    unfold shape
    rw [show δ i i=1 by simp [δ]]
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,reflection_orthogonal hx]
  simp
  ring

/-- Combination multiplying the nonconservation factor Δ−3. -/
def tensorVector (x : X) (j k l : Fin 3) :=
  x k*reflection x j l+x l*reflection x j k+(2/3)*x j*δ k l

lemma shape_radial {x : X} (hx : x≠0) (j k l : Fin 3) :
    (∑ i, x i*shape x i j k l) = -tensorVector x j k l/2 := by
  have he (i : Fin 3) : x i*shape x i j k l =
    (x i*reflection x i k)*(reflection x j l/2)+(x i*reflection x i l)*(reflection x j k/2)-
    (x i*δ i j)*(δ k l/3) := by unfold shape; ring
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul]
  rw [reflect_radial hx,reflect_radial hx]
  have he' : (∑ i, x i*δ i j)=x j := by simp [δ,mul_ite]
  rw [he',tensorVector]
  ring

lemma shape_div {x : X} (hx : x≠0) (j k l : Fin 3) :
    (∑ i, shapeD x i i j k l) = -3*tensorVector x j k l/sqr x := by
  simp only [shapeD,← Finset.sum_div,Finset.sum_add_distrib,← Finset.sum_mul,
    reflect_div hx,reflection_direction hx]
  rw [delta_symm l k,tensorVector]
  ring

def tensorTwo (dim : ℝ) (x : X) (i j k l : Fin 3) := (sqr x)^(-dim)*shape x i j k l

theorem tensorTwo_traceless (dim : ℝ) {x : X} (hx : x≠0) (k l : Fin 3) :
    (∑ i, tensorTwo dim x i i k l) = 0 := by simp only [tensorTwo,← Finset.mul_sum,shape_trace hx,mul_zero]

lemma tensorTwo_partial (dim : ℝ) {x : X} (hx : x≠0) (m i j k l : Fin 3) :
    partialD m (fun y => tensorTwo dim y i j k l) x =
      (sqr x)^(-dim)*((-2*dim*x m/sqr x)*shape x i j k l+shapeD x m i j k l) := by
  have h := (power_has dim hx m).fun_mul (shape_has hx m i j k l)
  change deriv _ 0 = _
  apply HasDerivAt.deriv
  apply h.congr_deriv
  simp only [shift_zero]
  ring

theorem tensor_divergence (dim : ℝ) {x : X} (hx : x≠0) (j k l : Fin 3) :
    (∑ i, partialD i (fun y => tensorTwo dim y i j k l) x) =
      (dim-3)*(sqr x)^(-dim)*tensorVector x j k l/sqr x := by
  simp_rw [tensorTwo_partial dim hx]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,shape_div hx]
  have he (i : Fin 3) : (-2*dim*x i/sqr x)*shape x i j k l = (-2*dim/sqr x)*(x i*shape x i j k l) := by ring
  simp_rw [he]
  rw [← Finset.mul_sum,shape_radial hx]
  ring

theorem stress_tensor_conserved {x : X} (hx : x≠0) (j k l : Fin 3) :
    (∑ i, partialD i (fun y => tensorTwo 3 y i j k l) x) = 0 := by rw [tensor_divergence 3 hx]; ring

end AdS4CFT3.CFT.Spin
