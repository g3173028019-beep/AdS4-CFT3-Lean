import AdS4CFT3.D4CollectiveCurvatureProbe

/-! # Replacing external color curvature by the bosonic ABJM CS source

Up to the common level/Hodge-dual normalization, the bosonic left
and right gauge-field sources are Y(DY)†−(DY)Y† and (DY)†Y−Y†(DY)
summed over the four matter flavors. See arXiv:1106.0907, (3.5).
We retain the actual noncommuting complex 2×2 matrices and complex
conjugation. The traces on the two sides agree; their action in a
bifundamental is the difference of two hermitian ABJM brackets.
Thus the relative-curvature source in the improved spin current is
an explicit quartic operator linear in the marked fermion. This
is the bosonic part of a CS equation, not the fermionic Gauss term,
Dirac Yukawa equation, full interacting Ward identity, or existence
of a global solution realizing a given local jet. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveCSColorSource
open Matrix
open D4CollectiveSupercurrentColor (Color epsilon entries color_response)
open D4CollectiveCurvatureWard (act traceCharge defect)
def left (Y D : Color) := Y*D.conjTranspose-D*Y.conjTranspose
def right (Y D : Color) := D.conjTranspose*Y-Y.conjTranspose*D
def bracket (X Z W : Color) := X*W.conjTranspose*Z-Z*W.conjTranspose*X

theorem left_skew (Y D : Color) : (left Y D).conjTranspose= -left Y D := by
  simp [left]

theorem right_skew (Y D : Color) : (right Y D).conjTranspose= -right Y D := by
  simp [right]

theorem equal_trace (Y D : Color) : (left Y D).trace=(right Y D).trace := by
  simp only [left,right,Matrix.trace_sub]
  rw [Matrix.trace_mul_comm Y,Matrix.trace_mul_comm D]

theorem bracket_response (Y D A : Color) :
    act (left Y D) (right Y D) A=bracket Y A D-bracket D A Y := by
  unfold act left right bracket;noncomm_ring

theorem skew_pair (X Z W : Color) : bracket X Z W= -bracket Z X W := by
  unfold bracket;abel

theorem det_tensor_response (Y D A B : Color) :
    defect (left Y D) (right Y D) A B=2*epsilon (bracket Y A D-bracket D A Y) B := by
  rw [D4CollectiveCurvatureWard.subtract_trace,traceCharge,equal_trace,sub_self,zero_mul,
    sub_zero,bracket_response]

variable {ι : Type*} [Fintype ι]
def leftTotal (Y D : ι→Color) : Color := ∑ i,left (Y i) (D i)
def rightTotal (Y D : ι→Color) : Color := ∑ i,right (Y i) (D i)

theorem equal_total_trace (Y D : ι→Color) : (leftTotal Y D).trace=(rightTotal Y D).trace := by
  simp [leftTotal,rightTotal,Matrix.trace_sum,equal_trace]

theorem skew_total (Y D : ι→Color) :
    (leftTotal Y D).conjTranspose= -leftTotal Y D ∧
    (rightTotal Y D).conjTranspose= -rightTotal Y D := by
  constructor
  · simp [leftTotal,Matrix.conjTranspose_sum,left_skew,Finset.sum_neg_distrib]
  · simp [rightTotal,Matrix.conjTranspose_sum,right_skew,Finset.sum_neg_distrib]

theorem summed_action (Y D : ι→Color) (A : Color) :
    act (leftTotal Y D) (rightTotal Y D) A =
      ∑ i,(bracket (Y i) A (D i)-bracket (D i) A (Y i)) := by
  simp only [← bracket_response,act,leftTotal,rightTotal,Finset.sum_mul,Finset.mul_sum,
    Finset.sum_sub_distrib]

theorem epsilon_sum (f : ι→Color) (B : Color) : epsilon (∑ i,f i) B=∑ i,epsilon (f i) B := by
  simp [entries,Matrix.sum_apply,Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]

/-- Background strengths replaced by matter, with B the external
marked spinor. The source is quartic in (Y,DY,A,B), not a gauge
center anomaly or a nonzero two-fermion kinetic coefficient. -/
def quartic (Y D : ι→Color) (A B : Color) :=
  ∑ i,epsilon (bracket (Y i) A (D i)-bracket (D i) A (Y i)) B

theorem quartic_source (Y D : ι→Color) (A B : Color) :
    defect (leftTotal Y D) (rightTotal Y D) A B=2*quartic Y D A B := by
  rw [D4CollectiveCurvatureWard.subtract_trace,traceCharge,equal_total_trace,sub_self,zero_mul,
    sub_zero,summed_action,epsilon_sum,quartic]

def turn (g h A : Color) := g*A*h.conjTranspose

theorem cancel_right {h : Color} (H : h.conjTranspose*h=1) (g A B : Color) :
    turn g h A*(turn g h B).conjTranspose=g*(A*B.conjTranspose)*g.conjTranspose := by
  simp only [turn,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  calc
    _ = g*A*(h.conjTranspose*h)*B.conjTranspose*g.conjTranspose:=by noncomm_ring
    _ = _ := by rw [H];noncomm_ring

theorem cancel_left {g : Color} (G : g.conjTranspose*g=1) (h A B : Color) :
    (turn g h A).conjTranspose*turn g h B=h*(A.conjTranspose*B)*h.conjTranspose := by
  simp only [turn,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  calc
    _ = h*A.conjTranspose*(g.conjTranspose*g)*B*h.conjTranspose:=by noncomm_ring
    _ = _ := by rw [G];noncomm_ring

theorem covariant_pair {g h : Color} (G : g.conjTranspose*g=1) (H : h.conjTranspose*h=1)
    (Y D : Color) :
    left (turn g h Y) (turn g h D)=g*left Y D*g.conjTranspose ∧
    right (turn g h Y) (turn g h D)=h*right Y D*h.conjTranspose := by
  constructor
  · simp only [left,cancel_right H];noncomm_ring
  · simp only [right,cancel_left G];noncomm_ring

theorem bracket_covariant {g h : Color} (G : g.conjTranspose*g=1)
    (H : h.conjTranspose*h=1) (X Z W : Color) :
    bracket (turn g h X) (turn g h Z) (turn g h W)=turn g h (bracket X Z W) := by
  unfold bracket
  rw [cancel_right H,cancel_right H]
  unfold turn
  calc
    _ = g*(X*W.conjTranspose)*(g.conjTranspose*g)*Z*h.conjTranspose-
      g*(Z*W.conjTranspose)*(g.conjTranspose*g)*X*h.conjTranspose:=by noncomm_ring
    _ = _:=by rw [G];noncomm_ring

/-- Replacing curvature by its bosonic source respects the determinant
character already fixed by the kinetic color/flavor classification. -/
theorem quartic_covariant {g h : Color} (G : g.conjTranspose*g=1) (H : h.conjTranspose*h=1)
    (Y D : ι→Color) (A B : Color) :
    quartic (fun i=>turn g h (Y i)) (fun i=>turn g h (D i)) (turn g h A) (turn g h B)=
      g.det*h.conjTranspose.det*quartic Y D A B := by
  simp only [quartic,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  rw [bracket_covariant G H,bracket_covariant G H]
  unfold turn
  rw [← Matrix.sub_mul,← Matrix.mul_sub,color_response]

/-- Concrete bosonic scalar-plus-derivative source with nonzero
response. It uses no external traceless curvature field. -/
theorem bosonic_witness :
    ∃ Y D A B : Color,(right Y D)=0 ∧ (left Y D).trace=0 ∧
      defect (left Y D) (right Y D) A B=2 := by
  let a : Color:=Matrix.single 0 0 1
  let d : Color:=Matrix.single 1 0 1
  let b : Color:=Matrix.single 0 1 1
  refine ⟨a,d,a,b,?_,?_,?_⟩
  · ext i j;fin_cases i <;> fin_cases j <;>
      norm_num [right,a,d,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.single,Fin.sum_univ_two]
  · norm_num [left,a,d,Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.single,
      Fin.sum_univ_two]
  · rw [det_tensor_response]
    norm_num [bracket,entries,a,d,b,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.single,
      Fin.sum_univ_two]

end AdS4CFT3.D4CollectiveCSColorSource
#print axioms AdS4CFT3.D4CollectiveCSColorSource.quartic_source
#print axioms AdS4CFT3.D4CollectiveCSColorSource.bosonic_witness
