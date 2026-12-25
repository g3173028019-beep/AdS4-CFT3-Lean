import AdS4CFT3.M2ThreeGramProgram
/-! # First nontrivial mixing block of three-brane highest-weight protected states (degree six) -/
namespace AdS4CFT3.M2RankThreeMixing
noncomputable section
open Real Finset MvPolynomial M2MatrixWard M2CubicPrimitive M2FiniteCenter M2RankThreeCubic M2ThreeGramProgram M2RationalJets
open scoped BigOperators
/-- A=(tr R²)³ and B=(tr R³)²; both have protected dimension 3. -/
def A:P 3:=(rel 3 2)^3
def B:P 3:=(rel 3 3)^2
lemma independent (a b:ℝ):a • A+b • B=0 ↔ a=0 ∧ b=0:=by
  constructor
  · intro h
    have he:relative 2 (C a*X (0:Fin 2)^3+C b*X (1:Fin 2)^2)=0:=by
      change (aeval _) (_+_)=_;simp only [map_add,map_mul,map_pow,aeval_X,aeval_C]
      rw [show (0:Fin 2).val+2=2 by decide,show (1:Fin 2).val+2=3 by decide]
      simpa only [A,B,Algebra.smul_def,algebraMap_eq] using h
    have h0:=relative_free 2 (he.trans (map_zero _).symm)
    have h1:=congrArg (aeval (![1,0]:Fin 2→ℝ):M2TraceExclusion.T 2→ₐ[ℝ]ℝ) h0
    have h2:=congrArg (aeval (![0,1]:Fin 2→ℝ):M2TraceExclusion.T 2→ₐ[ℝ]ℝ) h0
    exact ⟨by simpa using h1,by simpa using h2⟩
  · rintro ⟨rfl,rfl⟩;simp
theorem positive_definite (a b:ℝ) (h:¬(a=0 ∧ b=0)):
    0<paired (a • A+b • B) (a • A+b • B):=integrated_positive (fun hz=>h ((independent _ _).mp hz))
lemma source_left (f g h:P 3):paired (f+g) h=paired f h+paired g h:=by
  have he:pairedBC (f+g) h=pairedBC f h+pairedBC g h:=by
    apply BoundedContinuousFunction.ext;intro z
    change ev z (pairedBC (f+g) h)=ev z (pairedBC f h+pairedBC g h)
    rw [map_add,score_eq,score_eq,score_eq,map_add]
  rw [paired,he,map_add];rfl
lemma scalar_left (r:ℝ) (f g:P 3):paired (r • f) g=r*paired f g:=by
  have he:pairedBC (r • f) g=r • pairedBC f g:=by
    apply BoundedContinuousFunction.ext;intro z
    change ev z (pairedBC (r • f) g)=ev z (r • pairedBC f g)
    rw [map_smul,score_eq,score_eq,map_smul]
  rw [paired,he,map_smul,smul_eq_mul];rfl
lemma symmetric (f g:P 3):paired f g=paired g f:=by
  have e(z:Config 3)(p q:P 3)(D:Finset (Index 3))(h:p.support⊆D):
      ev z (pairedBC p q)=∑a∈D,p.coeff a*q.coeff a*mass z a:=by
    rw [fischer];apply sum_subset h;intro i hi hn
    rw [notMem_support_iff.mp hn,zero_mul,zero_mul]
  have h:pairedBC f g=pairedBC g f:=by
    apply BoundedContinuousFunction.ext;intro z;change ev z _=ev z _
    rw [e z f g _ (subset_union_left (s₂:=g.support)),e z g f _ (subset_union_right (s₁:=f.support))]
    apply sum_congr rfl;intro i _;ring
  rw [paired,h];rfl
lemma source_right (f g h:P 3):paired h (f+g)=paired h f+paired h g:=by rw [symmetric,source_left,symmetric f h,symmetric g h]
lemma scalar_right (r:ℝ)(f g:P 3):paired g (r • f)=r*paired g f:=by rw [symmetric,scalar_left,symmetric]
theorem Gram (x y:ℝ):paired (x • A+y • B) (x • A+y • B)=x^2*paired A A+2*x*y*paired A B+y^2*paired B B:=by
  rw [source_left,scalar_left,scalar_left,source_right,source_right,scalar_right,scalar_right,scalar_right,scalar_right,symmetric B A];ring
theorem first_pos:0<paired A A:=by simpa using positive_definite 1 0 (by norm_num)
def orthogonal:P 3:=B+(-(paired A B/paired A A)) • A
theorem prim_orthogonal:paired orthogonal A=0:=by
  rw [orthogonal,source_left,scalar_left,symmetric B A];field_simp [first_pos.ne'];ring
theorem complement_norm:paired orthogonal orthogonal=paired B B-(paired A B)^2/paired A A:=by
  rw [show orthogonal=(-(paired A B/paired A A)) • A+(1:ℝ) • B by rw [one_smul,orthogonal,add_comm],Gram];field_simp [first_pos.ne'] <;>ring
theorem strict_schur:0<paired B B-(paired A B)^2/paired A A:=by
  rw [←complement_norm]
  have hp:=positive_definite (-(paired A B/paired A A)) 1 (by simp)
  simpa [orthogonal,add_comm] using hp
theorem determinant_positive:0<paired A A*paired B B-(paired A B)^2:=by
  have h:=mul_pos first_pos strict_schur
  field_simp [first_pos.ne'] at h; nlinarith [first_pos,strict_schur]
theorem AA:paired A A=realize (tracePair [2,2,2] [2,2,2])/(12*π*(π-3)):=by simpa [A,pow_succ,mul_assoc] using trace_pair_correct [2,2,2] [2,2,2]
theorem AB:paired A B=realize (tracePair [2,2,2] [3,3])/(12*π*(π-3)):=by simpa [A,B,pow_succ,mul_assoc] using trace_pair_correct [2,2,2] [3,3]
theorem BB:paired B B=realize (tracePair [3,3] [3,3])/(12*π*(π-3)):=by simpa [B,pow_succ,mul_assoc] using trace_pair_correct [3,3] [3,3]
#print axioms determinant_positive
#print axioms prim_orthogonal
#print axioms BB

/- Kernel theorems AA/AB/BB above certify the answer in terms of the all-degree
rational evaluator. The following three executable regressions check its concrete
outputs; they are not implemented using native_decide or any new axiom. -/
/-- info: (2350080, -51627456 / 7, 0) -/
#guard_msgs in
#eval tracePair [2,2,2] [2,2,2]
/-- info: (185472, -2910816 / 5, 0) -/
#guard_msgs in
#eval tracePair [2,2,2] [3,3]
/-- info: (162456, -2548368 / 5, 0) -/
#guard_msgs in
#eval tracePair [3,3] [3,3]

end
end AdS4CFT3.M2RankThreeMixing

