import AdS4CFT3.SO8Fields
import AdS4CFT3.ProtectedMesonMatch

/-! # Full 35v stress-bottom three-point function: independent field/bulk comparison
All real SO(8) polarizations participate; the neutral Gaussian calculation
is reused and the opposite-charge triangle is computed by ChargedGaussian.
These are large-N gravity versus free-rank-one correlators *per stress charge*,
not the assertion that finite-N ABJM is free. -/
namespace AdS4CFT3.SO8Protected
open RPolarization RChargeVertex ChargedGaussian SO8Fields MesonGaussian ProtectedThreePoint MeasureTheory Real
open scoped ComplexConjugate Matrix
noncomputable section
variable {ι:Type*} [Fintype ι]

theorem neutral_meson (u:ι→ℂ) (H:M4) (z:Sample ι) : neutralQuad H (Z u z)=meson u Hᵀ z := by
  rw [meson,ABJM.flavorPoly_eval,neutralQuad,Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
  simp only [Matrix.transpose_apply,Complex.star_def,Z];ring

def evenTensor (A B C : M4) := (A*B*C).trace+(A*C*B).trace
def mixTensor (H S T : M4) := (H*(bar T*S)).trace+(H*(bar S*T)).trace

theorem traceT (H K L:M4) : (Hᵀ*Kᵀ*Lᵀ).trace=(H*L*K).trace := by
  rw [←Matrix.transpose_mul,←Matrix.transpose_mul,Matrix.trace_transpose,←Matrix.mul_assoc,Matrix.trace_mul_cycle]

theorem neutral_moment (A B C : Data ι) :
    resp A B C 0 0 0=8*((A.H.val*B.H.val*C.H.val).trace*
    (covariance A.u B.u*covariance B.u C.u*covariance C.u A.u)+(A.H.val*C.H.val*B.H.val).trace*
    (covariance A.u C.u*covariance B.u A.u*covariance C.u B.u)) := by
  change (∫z,(2*neutralQuad A.H.val (Z A.u z))*(2*neutralQuad B.H.val (Z B.u z))*
    (2*neutralQuad C.H.val (Z C.u z)) ∂samples (ι×Idx))=_
  simp_rw [neutral_meson,show ∀a b c:ℂ,2*a*(2*b)*(2*c)=8*(a*b*c) by intros;ring]
  rw [integral_const_mul,three_meson _ _ _ _ _ _ (by simpa using A.H.traceless)
    (by simpa using B.H.traceless) (by simpa using C.H.traceless),traceT,traceT]

theorem oriented (A B C:Data ι) :
    resp A B C 0 1 2=8*(A.H.val*(bar C.S.val*B.S.val)).trace*
      covariance A.u C.u*covariance B.u A.u*covariance B.u C.u := by
  change (∫z,(2*neutralQuad A.H.val (Z A.u z))*plus B.S.val (Z B.u z)*
    conj (plus C.S.val (Z C.u z)) ∂samples (ι×Idx))=_
  simp_rw [show ∀a b c:ℂ,2*a*b*c=2*(a*b*c) by intros;ring]
  rw [integral_const_mul]
  change 2*(∫z,mixed A.u B.u C.u A.H.val B.S.val C.S.val z ∂samples (ι×Idx))=_
  rw [contraction _ _ _ _ _ _ A.H.traceless B.S.symm C.S.symm];ring

theorem perm12 (A B C:Data ι) (i j k:Fin 3) : resp A B C i j k=resp B A C j i k := by
  apply integral_congr_ae;filter_upwards with z;ring
theorem perm23 (A B C:Data ι) (i j k:Fin 3) : resp A B C i j k=resp A C B i k j := by
  apply integral_congr_ae;filter_upwards with z;ring
theorem cycle (A B C:Data ι) (i j k:Fin 3) : resp A B C i j k=resp C A B k i j := by
  apply integral_congr_ae;filter_upwards with z;ring

def color (A B C:Data ι) := evenTensor A.H.val B.H.val C.H.val+mixTensor A.H.val B.S.val C.S.val+
  mixTensor B.H.val A.S.val C.S.val+mixTensor C.H.val A.S.val B.S.val

theorem complete_expectation (A B C:Data ι) {a b c:ℂ} (ab:covariance A.u B.u=a) (ba:covariance B.u A.u=a)
    (bc:covariance B.u C.u=b) (cb:covariance C.u B.u=b) (ca:covariance C.u A.u=c)
    (ac:covariance A.u C.u=c) :
    SO8Fields.full A B C=8*(a*b*c)*color A B C := by
  rw [split,neutral_moment,perm23 A B C 0 2 1,perm12 A B C 1 0 2,perm12 A B C 2 0 1,
    perm23 B A C 0 2 1,cycle A B C 1 2 0,cycle A B C 2 1 0,perm23 C A B 0 2 1]
  simp only [oriented,ab,ba,bc,cb,ca,ac,color,evenTensor,mixTensor];ring

theorem orient_cycle (X Y Z:Mat) : orient X Y Z=orient Y Z X := by
  unfold orient;linarith [Matrix.trace_mul_cycle Y Z X,Matrix.trace_mul_cycle X Z Y,
    Matrix.trace_mul_cycle Z Y X]
theorem orient_swap (X Y Z:Mat) : orient X Y Z=orient X Z Y := by unfold orient;ring
theorem add₁ (X Y Z T:Mat) : orient (X+Y) Z T=orient X Z T+orient Y Z T := by
  simp [orient,add_mul];ring
theorem add₂ (X Y Z T:Mat) : orient X (Y+Z) T=orient X Y T+orient X Z T := by
  simp [orient,mul_add,add_mul];ring
theorem add₃ (X Y Z T:Mat) : orient X Y (Z+T)=orient X Y Z+orient X Y T := by
  simp [orient,mul_add,add_mul];ring

theorem OR₀ (A B C:M4) : orient (embed A) (embed B) (embed C)=2*(evenTensor A B C).re := cubic _ _ _
theorem OR₁ (A B S:M4) : orient (embed A) (embed B) (odd S)=0 := (charges A B S S S).2.2.1
theorem OR₂ (A S T:M4) : orient (embed A) (odd S) (odd T)=2*(mixTensor A S T).re := by
  rw [(charges A A S T T).2.2.2.2];unfold mixTensor;ring
theorem OR₃ (S T U:M4) : orient (odd S) (odd T) (odd U)=0 := (charges S T S T U).2.2.2.1

theorem tensor_reassembles (A B C:Data ι) :
    orient (reassemble A.H.val A.S.val) (reassemble B.H.val B.S.val) (reassemble C.H.val C.S.val)=2*(color A B C).re := by
  have h (H S:M4) : reassemble H S=embed H+odd S:=map_add _ _ _
  simp only [h,add₁,add₂,add₃,OR₀,OR₁,OR₂,OR₃]
  rw [orient_swap (embed A.H.val) (odd B.S.val) (embed C.H.val),OR₁,
    orient_cycle (odd A.S.val) (embed B.H.val) (embed C.H.val),OR₁,
    orient_cycle (odd A.S.val) (embed B.H.val) (odd C.S.val),orient_swap (embed B.H.val) (odd C.S.val) (odd A.S.val),OR₂,
    orient_cycle (odd A.S.val) (odd B.S.val) (embed C.H.val),orient_cycle (odd B.S.val) (embed C.H.val) (odd A.S.val),OR₂]
  simp [color,Complex.add_re];ring

def nH (M:Polar) : Neutral where
  val:=neutralPart (ren.symm M.val)
  herm:=herm_neutral (M.symm.submatrix idx)
  traceless:=traceless_neutral (M.symm.submatrix idx) (by rw [←ren_trace,ren.apply_symm_apply,M.traceless])
def cS (M:Polar) : Charged where
  val:=chargePart (ren.symm M.val)
  symm:=sym_charge (M.symm.submatrix idx)
def ins (u:ι→ℂ) (M:Polar) : Data ι := ⟨u,nH M,cS M⟩
theorem ins_val (u:ι→ℂ) (M:Polar) :
    reassemble (ins u M).H.val (ins u M).S.val=M.val := by
  change ren (block (neutralPart _)+charged (chargePart _))=_
  rw [assemble_parts,ren.apply_symm_apply]

/-- Explicit eight-real-scalar free Gaussian expectation, finite covariance
realization with arbitrary unused self-contractions. -/
def free (p:Triangle) (X Y Z:Polar) := SO8Fields.full (ins u₀ X) (ins (pairData p.toPair) Y) (ins (triData p) Z)

theorem real_full (A B C:Data ι) : ((SO8Fields.full A B C).re:ℂ)=SO8Fields.full A B C := by
  unfold SO8Fields.full
  simp_rw [op_coordinates]
  simp only [←Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re]

/-- Actual bulk finite-boundary-cubic integral equals c_T/16 times an independent
free Gaussian integral for *every* SO(8) polarization and separated triangle.
This verifies the complete N=8 tensor and relative normalization, not an
identity between the full free and interacting theories. -/
theorem match_all {L G:ℝ} (hG:G≠0) (p:Triangle) (X Y Z:Polar) :
    (three L G canonicalC p.x p.y p.z X Y Z:ℂ)=(STUContact.bootstrapCT L G/16:ℝ)*free p X Y Z := by
  let A:=ins u₀ X;let B:=ins (pairData p.toPair) Y;let D:=ins (triData p) Z
  obtain ⟨hab,hba,hbc,hcb,hca,hac⟩:=triangle_gram (green p.x p.y) (green p.y p.z) (green p.z p.x)
  have he := complete_expectation A B D hab hba hbc hcb hca hac
  have ht := tensor_reassembles A B D
  change orient (reassemble (ins _ X).H.val (ins _ X).S.val)
    (reassemble (ins _ Y).H.val (ins _ Y).S.val) (reassemble (ins _ Z).H.val (ins _ Z).S.val)=_ at ht
  rw [ins_val,ins_val,ins_val] at ht
  rw [three_kernel hG canonicalC_ne p.apart p.yz p.zx,(canonical hG).2,ht]
  change _=(STUContact.bootstrapCT L G/16:ℝ)*SO8Fields.full A B D
  rw [←real_full A B D,he]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,show (8:ℂ).re=8 by norm_num,show (8:ℂ).im=0 by norm_num,zero_mul,mul_zero,zero_add,add_zero,sub_zero]
  unfold green StarTriangle.edges
  simp only [←dist_eq_norm]
  push_cast
  field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_pos.ne',show (dist p.x p.y:ℂ)≠0 by exact_mod_cast (dist_pos.mpr p.apart).ne',
    show (dist p.y p.z:ℂ)≠0 by exact_mod_cast (dist_pos.mpr p.yz).ne',
    show (dist p.z p.x:ℂ)≠0 by exact_mod_cast (dist_pos.mpr p.zx).ne'] <;>ring

#print axioms complete_expectation
#print axioms match_all
end
end AdS4CFT3.SO8Protected
