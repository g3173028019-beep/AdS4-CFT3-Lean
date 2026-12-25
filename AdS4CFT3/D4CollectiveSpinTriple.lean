import AdS4CFT3.D4CollectiveTransitionCore

/-! # Exterior spin ladders and the quartet at occupation three

There is one line at either end and a 3×3 matrix at each intermediate
weight. Raising u↑∧v↓∧w↓ gives (u∧v)↑↑⊗w↓−(u∧w)↑↑⊗v↓. In cyclic
internal coordinates this is the matrix map R(t)=tr(t)I−tᵀ, not the
identity. It has eigenvalue two along the determinant line and acts by
minus transpose on the trace-free part. These factors give one
spin-3/2 quartet and one spin-1/2 doublet with a trace-free internal
factor. The splitting commutes with moving frame changes. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveSpinTriple
open D4CollectiveTransitionCore (M V cross volume pure tensorChange cof)

def unit (v : ℂ) : M := v • (1:M)
def reflect (t : M) : M := unit t.trace-t.transpose

theorem trace_unit (v : ℂ) : (unit v).trace=3*v := by
  simp [unit,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,mul_comm]

theorem transpose_unit (v : ℂ) : (unit v).transpose=unit v := by
  simp [unit,Matrix.transpose_smul]

theorem reflect_unit (v : ℂ) : reflect (unit v)=unit (2*v) := by
  rw [reflect,trace_unit,transpose_unit]; unfold unit; module

theorem trace_reflect (t : M) : (reflect t).trace=2*t.trace := by
  rw [reflect,Matrix.trace_sub,trace_unit,Matrix.trace_transpose]; ring

theorem reflect_twice (t : M) : reflect (reflect t)=t+unit t.trace := by
  change unit (reflect t).trace-(reflect t).transpose=t+unit t.trace
  rw [trace_reflect,reflect,Matrix.transpose_sub,transpose_unit,Matrix.transpose_transpose]
  unfold unit; module

theorem reflect_traceless {t : M} (h : t.trace=0) : reflect t= -t.transpose := by
  simp [reflect,h,unit]

/-- Direct component proof of the middle ladder on a decomposable
wedge. It fixes both the transpose and the trace correction. -/
theorem exterior_middle (u v w : V) : reflect (pure u (cross v w))=
    pure (cross u v) w - pure (cross u w) v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflect,unit,D4CollectiveTransitionCore.pure,cross,Matrix.trace,
    Matrix.diag,Fin.sum_univ_three,smul_eq_mul,Matrix.one_apply] <;> ring

theorem exterior_top (u v w : V) : (pure (cross u v) w).trace=volume u v w := by
  simp [D4CollectiveTransitionCore.pure,cross,volume,Matrix.trace,Matrix.diag,Fin.sum_univ_three,dotProduct]
  ring

abbrev Triple := ℂ × M × M × ℂ
def raise (p : Triple) : Triple := (p.2.1.trace,reflect p.2.2.1,unit p.2.2.2,0)
def lower (p : Triple) : Triple := (0,unit p.1,reflect p.2.1,p.2.2.1.trace)
def weight (p : Triple) : Triple := (3*p.1,p.2.1,-p.2.2.1,(-3)*p.2.2.2)

theorem comm_raise_lower (p : Triple) : raise (lower p)-lower (raise p)=weight p := by
  rcases p with ⟨u,b,c,v⟩
  simp [raise,lower,weight,trace_unit,reflect_twice]

theorem raise_bottom (v : ℂ) :
    raise (0,0,0,v)=(0,0,unit v,0) ∧
    raise (raise (0,0,0,v))=(0,unit (2*v),0,0) ∧
    raise (raise (raise (0,0,0,v)))=(6*v,0,0,0) := by
  have u : unit 0=0 := by simp [unit]
  have r : reflect 0=0 := by simp [reflect,u]
  simp [raise,u,r,reflect_unit,trace_unit]
  ring

theorem traceless_doublet {b c : M} (hb : b.trace=0) (hc : c.trace=0) :
    raise (0,b,c,0)=(0,-c.transpose,0,0) ∧
    lower (0,b,c,0)=(0,0,-b.transpose,0) := by
  simp [raise,lower,hb,hc,reflect_traceless,unit]

abbrev Quartet := ℂ × ℂ × ℂ × ℂ
abbrev TFree := {t : M // t.trace=0}
abbrev Doublet := TFree × TFree

def peel (a : M) : TFree := ⟨a-unit (a.trace/3),by rw [Matrix.trace_sub,trace_unit]; ring⟩

def project (p : Triple) : Quartet × Doublet :=
  ((p.1,p.2.1.trace/3,p.2.2.1.trace/3,p.2.2.2),peel p.2.1,peel p.2.2.1)

def assemble (p : Quartet × Doublet) : Triple :=
  (p.1.1,unit p.1.2.1+p.2.1.1,unit p.1.2.2.1+p.2.2.1,p.1.2.2.2)

theorem full (p : Triple) : assemble (project p)=p := by
  rcases p with ⟨u,b,c,v⟩
  simp [assemble,project,peel]

theorem scalar_pick (a : ℂ) (b : TFree) : (unit a+b.1).trace/3=a := by
  rw [Matrix.trace_add,trace_unit,b.2,add_zero]; ring

theorem free_pick (a : ℂ) (b : TFree) : peel (unit a+b.1)=b := by
  apply Subtype.ext
  change unit a+b.1-unit ((unit a+b.1).trace/3)=b.1
  rw [scalar_pick]; abel

theorem independent (p : Quartet × Doublet) : project (assemble p)=p := by
  rcases p with ⟨⟨u,b,c,v⟩,s,t⟩
  simp only [assemble,project,Prod.fst,Prod.snd,scalar_pick,free_pick]

def split : Triple ≃ Quartet × Doublet := ⟨project,assemble,full,independent⟩

theorem transpose_tensor (p q t : M) : (tensorChange p q t).transpose=
    tensorChange q p t.transpose := by
  simp [tensorChange,Matrix.transpose_mul,Matrix.mul_assoc]

theorem trace_change (p q t : M) {μ : ℂ} (h : q.transpose*p=unit μ) :
    (tensorChange p q t).trace=μ*t.trace := by
  rw [tensorChange,Matrix.trace_mul_cycle,h,unit,Matrix.smul_mul]
  simp [Matrix.trace_smul,smul_eq_mul]

theorem unit_change (p q : M) {μ : ℂ} (h : p*q.transpose=unit μ) (s : ℂ) :
    tensorChange p q (unit s)=unit (μ*s) := by
  simp [tensorChange,unit,Matrix.mul_smul,Matrix.smul_mul]
  change s • (p*q.transpose)=(μ*s) • (1:M)
  rw [h,unit,smul_smul,mul_comm]

theorem reflect_change (p q t : M) {μ : ℂ}
    (h : q.transpose*p=unit μ) (h' : q*p.transpose=unit μ) :
    reflect (tensorChange p q t)=tensorChange q p (reflect t) := by
  rw [reflect,trace_change p q t h,transpose_tensor,reflect]
  simp only [tensorChange,Matrix.mul_sub,Matrix.sub_mul]
  change unit (μ*t.trace)-_ = tensorChange q p (unit t.trace)-_
  rw [unit_change q p h']

theorem adj_left (a : M) : (cof a).transpose*a=unit a.det := by
  rw [D4CollectiveTransitionCore.cof_adj,Matrix.transpose_transpose,Matrix.adjugate_mul]; rfl

theorem adj_right (a : M) : a*(cof a).transpose=unit a.det := by
  rw [D4CollectiveTransitionCore.cof_adj,Matrix.transpose_transpose,Matrix.mul_adjugate]; rfl

def change (a : M) (p : Triple) : Triple :=
  (a.det*p.1,tensorChange (cof a) a p.2.1,tensorChange a (cof a) p.2.2.1,a.det*p.2.2.2)

theorem raise_change (a : M) (p : Triple) : raise (change a p)=change a (raise p) := by
  simp only [raise,change,trace_change (cof a) a _ (D4CollectiveTransitionCore.transpose_mul_cof a),
    reflect_change a (cof a) _ (adj_left a) (D4CollectiveTransitionCore.cof_mul_transpose a),
    unit_change a (cof a) (adj_right a),mul_zero]

theorem lower_change (a : M) (p : Triple) : lower (change a p)=change a (lower p) := by
  simp only [lower,change,trace_change a (cof a) _ (adj_left a),
    reflect_change (cof a) a _ (D4CollectiveTransitionCore.transpose_mul_cof a) (adj_right a),
    unit_change (cof a) a (D4CollectiveTransitionCore.cof_mul_transpose a),mul_zero]

theorem d4_quartet_weight (a : M) (p : Triple) :
    (project (change (cof a) p)).1=(a.det^2) • (project p).1 := by
  simp only [project,change,trace_change (cof (cof a)) (cof a) _
    (D4CollectiveTransitionCore.transpose_mul_cof (cof a)),
    trace_change (cof a) (cof (cof a)) _ (adj_left (cof a)),D4CollectiveTransitionCore.cof_det]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · change a.det^2*p.2.1.trace/3=a.det^2*(p.2.1.trace/3); ring
  apply Prod.ext
  · change a.det^2*p.2.2.1.trace/3=a.det^2*(p.2.2.1.trace/3); ring
  · rfl

end AdS4CFT3.D4CollectiveSpinTriple
#print axioms AdS4CFT3.D4CollectiveSpinTriple.exterior_middle
#print axioms AdS4CFT3.D4CollectiveSpinTriple.d4_quartet_weight
