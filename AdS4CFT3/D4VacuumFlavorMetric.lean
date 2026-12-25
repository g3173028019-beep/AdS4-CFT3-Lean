import AdS4CFT3.D4VacuumPairKernel
import AdS4CFT3.D4CollectiveHiggsGram

/-! # Trace-projection norm identity for the actual ABJM flavor tensor

Use the complex-bilinear polarization before setting the first
argument to the conjugate of the second. The antisymmetric two
flavor indices have not been divided by two. In four flavors the
completed trace insertion has contraction three; its two copies in
2Υ leave the coefficient -2 in the projected squared norm. These
factors matter for the scalar masses of the non-diagonal fields. -/
noncomputable section
namespace AdS4CFT3.D4VacuumFlavorMetric
open D4CollectiveSupercurrentColor (F)
open D4CollectiveCSDiagonalVacua (V)
open D4VacuumPairKernel (Out)
def dot (a b : V) := ∑ i,a i*b i
def tri (A B : Out) := ∑ k,∑ i,∑ j,A k i j*B k i j
def trF (A : Out) : V := fun j=>∑ k,A k k j
def put (v : V) : Out := fun k i j=>if k=i then v j else 0
def turn (A : Out) : Out := fun k i j=>A k j i
def delta (v : V) : Out := put v-turn (put v)
def proj (A : Out) : Out := (2:ℂ) • A-delta (trF A)
def Alt (A : Out) : Prop := ∀ k i j,A k j i= -A k i j

theorem dot_sym (a b : V) : dot a b=dot b a := by simp [dot,mul_comm]
theorem tri_sym (A B : Out) : tri A B=tri B A := by simp [tri,mul_comm]

theorem dot_add (a b c : V) : dot a (b+c)=dot a b+dot a c := by
  simp [dot,mul_add,Finset.sum_add_distrib]
theorem dot_sub (a b c : V) : dot a (b-c)=dot a b-dot a c := by
  simp [dot,mul_sub,Finset.sum_sub_distrib]
theorem dot_scale (r : ℂ) (a b : V) : dot a (r • b)=r*dot a b := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;ring

theorem tri_add (A B C : Out) : tri A (B+C)=tri A B+tri A C := by
  simp [tri,mul_add,Finset.sum_add_distrib]
theorem tri_sub (A B C : Out) : tri A (B-C)=tri A B-tri A C := by
  simp [tri,mul_sub,Finset.sum_sub_distrib]
theorem tri_scale (r : ℂ) (A B : Out) : tri A (r • B)=r*tri A B := by
  simp only [tri,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  repeat' (apply Finset.sum_congr rfl;intro _ _)
  ring

theorem turned (A B : Out) : tri A (turn B)=tri (turn A) B := by
  unfold tri turn;apply Finset.sum_congr rfl;intro k _;rw [Finset.sum_comm]

theorem trace_duality (A : Out) (v : V) : tri A (put v)=dot (trF A) v := by
  calc
    tri A (put v)=∑ k,∑ j,A k k j*v j:=by
      unfold tri;apply Finset.sum_congr rfl;intro k _
      rw [Finset.sum_eq_single k]
      · simp [put]
      · intro i _ ne;simp [put,Ne.symm ne]
      · simp
    _ = _:=by rw [Finset.sum_comm];simp only [dot,trF,Finset.sum_mul]

theorem turn_alt {A : Out} (h : Alt A) : turn A= (-1:ℂ) • A := by
  funext k i j;simpa [turn] using h k i j

theorem delta_alt (v : V) : Alt (delta v) := by
  intro k i j;change put v k j i-put v k i j= -(put v k i j-put v k j i);ring

theorem delta_duality {A : Out} (h : Alt A) (v : V) :
    tri A (delta v)=2*dot (trF A) v := by
  rw [delta,tri_sub,turned,turn_alt h,tri_sym ((-1:ℂ) • A),tri_scale,tri_sym (put v),trace_duality]
  ring

theorem trace_delta (v : V) : trF (delta v)=(3:ℂ) • v := by
  funext j;change (∑ k,((if k=k then v j else 0)-(if k=j then v k else 0)))=3*v j
  simp [Finset.sum_sub_distrib];ring

theorem metric {A B : Out} (a : Alt A) (b : Alt B) :
    tri (proj A) (proj B)=4*tri A B-2*dot (trF A) (trF B) := by
  simp only [proj,tri_sub,tri_scale]
  rw [tri_sym _ B,tri_sub,tri_scale,tri_sym B A,delta_duality b,
    tri_sym _ (delta (trF B)),tri_sub,tri_scale,tri_sym (delta (trF B)) A,delta_duality a,
    delta_duality (delta_alt (trF B)),trace_delta,dot_sym ((3:ℂ) • trF B),dot_scale,
    dot_sym (trF B) (trF A)]
  ring

theorem star_trF (A : Out) : trF (star A)=star (trF A) := by
  funext j;simp [trF]
theorem star_proj (A : Out) : proj (star A)=star (proj A) := by
  funext k i j
  by_cases ki:k=i <;> by_cases kj:k=j <;>
    simp [proj,delta,put,turn,star_trF,ki,kj,smul_eq_mul]

def absSq (A : Out) := ∑ k,∑ i,∑ j,Complex.normSq (A k i j)
theorem size_eq (A : Out) : (absSq A:ℂ)=tri (star A) A := by
  simp only [absSq,tri,Complex.ofReal_sum,D4CollectiveHiggsGram.star_norm,Pi.star_apply]

end AdS4CFT3.D4VacuumFlavorMetric
#print axioms AdS4CFT3.D4VacuumFlavorMetric.metric
