import AdS4CFT3.D4CollectiveCSColorSource

/-! # Exact image of the four-flavor bosonic Gauss source at rank two

The four complex scalar flavors can fill a matrix-unit frame of the
2×2 bifundamental. Keeping these four scalar *values fixed*, their
first derivatives realize simultaneously any two anti-Hermitian
strengths whose traces agree. A linear right inverse is explicit.
Thus the noncentral curvature effects of the kinetic current cannot
be excluded merely by requiring the bosonic Gauss equation rather
than an arbitrary external connection. This is a pointwise algebraic
image; fermionic sources, Bianchi/field evolution, interactions and
global continuation are not solved here. The common factor carrying
the CS level and Hodge dual is suppressed. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveCSFrame
open Matrix
open D4CollectiveSupercurrentColor (F Fields Color)
open D4CollectiveCSColorSource (left right leftTotal rightTotal)
def E (i j : Fin 2) : Color := single i j 1
def frame : Fields := ![E 0 0,E 0 1,E 1 0,E 1 1]

/-- Both completely depolarizing maps are exact on a noncommuting,
not necessarily Hermitian matrix M. -/
theorem twirl_left (M : Color) :
    (∑ i,frame i*M*(frame i).conjTranspose)=M.trace • (1:Color) := by
  ext a b;fin_cases a <;> fin_cases b <;>
    simp [frame,E,Matrix.trace,Fin.sum_univ_four,Fin.sum_univ_two,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.single,smul_eq_mul] <;> ring

theorem twirl_right (M : Color) :
    (∑ i,(frame i).conjTranspose*M*frame i)=M.trace • (1:Color) := by
  ext a b;fin_cases a <;> fin_cases b <;>
    simp [frame,E,Matrix.trace,Fin.sum_univ_four,Fin.sum_univ_two,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.single,smul_eq_mul] <;> ring

theorem complete_left : (∑ i,frame i*(frame i).conjTranspose)=(2:ℂ) • (1:Color) := by
  simpa using twirl_left (1:Color)
theorem complete_right : (∑ i,(frame i).conjTranspose*frame i)=(2:ℂ) • (1:Color) := by
  simpa using twirl_right (1:Color)

def trial (A B : Color) (i : F) := A*frame i+frame i*B
def skew (A : Color) : Prop := A.conjTranspose= -A

theorem trial_left {A B : Color} (a : skew A) (b : skew B) (i : F) :
    left (frame i) (trial A B i)=
      -((frame i*(frame i).conjTranspose)*A+A*(frame i*(frame i).conjTranspose)+
        frame i*B*(frame i).conjTranspose+frame i*B*(frame i).conjTranspose) := by
  change A.conjTranspose= -A at a
  change B.conjTranspose= -B at b
  simp only [left,trial,Matrix.conjTranspose_add,Matrix.conjTranspose_mul,a,b];noncomm_ring

theorem trial_right {A B : Color} (a : skew A) (b : skew B) (i : F) :
    right (frame i) (trial A B i)=
      -(((frame i).conjTranspose*frame i)*B+B*((frame i).conjTranspose*frame i)+
        (frame i).conjTranspose*A*frame i+(frame i).conjTranspose*A*frame i) := by
  change A.conjTranspose= -A at a
  change B.conjTranspose= -B at b
  simp only [right,trial,Matrix.conjTranspose_add,Matrix.conjTranspose_mul,a,b];noncomm_ring

theorem frame_left {A B : Color} (a : skew A) (b : skew B) :
    leftTotal frame (trial A B)= -((4:ℂ) • A+(2*B.trace) • (1:Color)) := by
  simp only [leftTotal,trial_left a b,Finset.sum_neg_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,complete_left,twirl_left,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  ext i j;simp [smul_eq_mul];ring

theorem frame_right {A B : Color} (a : skew A) (b : skew B) :
    rightTotal frame (trial A B)= -((4:ℂ) • B+(2*A.trace) • (1:Color)) := by
  simp only [rightTotal,trial_right a b,Finset.sum_neg_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,complete_right,twirl_right,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  ext i j;simp [smul_eq_mul];ring

def tracelessPart (A : Color) := A-(A.trace/2) • (1:Color)
def small (A : Color) : Color := (-(1/4):ℂ) • A

theorem trace_part (A : Color) : (tracelessPart A).trace=0 := by
  simp [tracelessPart,Matrix.trace_smul,smul_eq_mul]

theorem skew_trace {A : Color} (a : skew A) : star A.trace= -A.trace := by
  rw [← trace_conjTranspose,a,trace_neg]

theorem skew_part {A : Color} (a : skew A) : skew (tracelessPart A) := by
  have h:=skew_trace a
  change A.conjTranspose= -A at a
  unfold skew tracelessPart
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,a]
  simp [h,neg_div,neg_smul];abel

theorem small_skew {A : Color} (a : skew A) : skew (small A) := by
  change A.conjTranspose= -A at a
  unfold skew small
  simp [a,Matrix.conjTranspose_smul]

/-- Closed-form right inverse. The trace is assigned once; the
right traceless part is subtracted before it could be double-counted. -/
def lift (L R : Color) : Fields := trial (small L) (small (tracelessPart R))

theorem right_inverse {L R : Color} (l : skew L) (r : skew R) (t : L.trace=R.trace) :
    leftTotal frame (lift L R)=L ∧ rightTotal frame (lift L R)=R := by
  have a:=small_skew l;have b:=small_skew (skew_part r)
  constructor
  · rw [lift,frame_left a b];simp [small,Matrix.trace_smul,trace_part,smul_smul]
  · rw [lift,frame_right a b]
    ext i j;simp [small,tracelessPart,Matrix.trace_smul,smul_eq_mul,t];ring

theorem exact_image (L R : Color) :
    (∃ D : Fields,leftTotal frame D=L ∧ rightTotal frame D=R) ↔
      skew L ∧ skew R ∧ L.trace=R.trace := by
  constructor
  · rintro ⟨D,rfl,rfl⟩
    have h:=D4CollectiveCSColorSource.skew_total frame D
    exact ⟨h.1,h.2,D4CollectiveCSColorSource.equal_total_trace frame D⟩
  · rintro ⟨l,r,t⟩;exact ⟨lift L R,right_inverse l r t⟩

/-- Each spacetime component of the dualized field strength may be
specified independently at first-jet order, using the *same* four
background scalar values, not a different scalar frame for each. -/
theorem three_components (L R : Fin 3→Color) (l : ∀ a,skew (L a)) (r : ∀ a,skew (R a))
    (t : ∀ a,(L a).trace=(R a).trace) :
    ∃ derivatives : Fin 3→Fields,∀ a,
      leftTotal frame (derivatives a)=L a ∧ rightTotal frame (derivatives a)=R a :=
  ⟨fun a=>lift (L a) (R a),fun a=>right_inverse (l a) (r a) (t a)⟩

/-- Subject only to the bosonic pointwise Gauss source, a fixed
strength pair is invisible to all marked current tests iff *both*
strengths coincide with the same central matrix. -/
theorem invisible_gauss_iff (L R : Color) :
    ((∃ D : Fields,leftTotal frame D=L ∧ rightTotal frame D=R) ∧
      D4CollectiveCurvatureProbe.invisible L R) ↔
      ∃ c : ℂ,star c= -c ∧ L=c • (1:Color) ∧ R=c • (1:Color) := by
  rw [exact_image,D4CollectiveCurvatureProbe.experiments_classify]
  constructor
  · rintro ⟨⟨a,_,t⟩,c,d,rfl,rfl⟩
    have h:c=d:=by
      have e:=t;simp [Matrix.trace_smul,smul_eq_mul] at e
      exact e
    subst d
    refine ⟨c,?_,rfl,rfl⟩
    have q:=congrFun (congrFun a 0) 0
    simpa [Matrix.conjTranspose_smul] using q
  · rintro ⟨c,e,rfl,rfl⟩
    have h:skew (c • (1:Color)):=by simp [skew,Matrix.conjTranspose_smul,e,neg_smul]
    exact ⟨⟨h,h,rfl⟩,c,c,rfl,rfl⟩

end AdS4CFT3.D4CollectiveCSFrame
#print axioms AdS4CFT3.D4CollectiveCSFrame.exact_image
#print axioms AdS4CFT3.D4CollectiveCSFrame.invisible_gauss_iff
