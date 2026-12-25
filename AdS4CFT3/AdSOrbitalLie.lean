import AdS4CFT3.AdSKosmann
import AdS4CFT3.SpinCommutator

/-! The external orbital Lie algebra and its (constructive) spin inverse.
This is at the infinitesimal level; it does not identify the fundamental
groups of the global isometry and spin groups. -/
noncomputable section
namespace AdS4CFT3.AdSOrbitalLie
open Geometry GravitinoClifford AdSSpinConnection AdSSymplectic AdSKillingCurrent
open AdSSpinInfinitesimal SpinCommutator Matrix

theorem slash_injective : Function.Injective slash := by
  intro u v he
  have hB (y : Ambient) : B u y=B v y := by
    have hu:=ambient_Clifford u y;rw [he,ambient_Clifford v y] at hu
    have h:=congrFun (congrFun hu 0) 0
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,if_true,mul_one] at h;linarith
  funext i;have h:=hB (Pi.single i 1)
  fin_cases i <;> simpa [B,Pi.single_apply] using h

def symplectic : Submodule ℝ RMat where
  carrier := {A | IsSymplecticLie A}
  zero_mem' := by simp [IsSymplecticLie]
  add_mem' := by
    intro A B ha hb
    change A.transpose*Ω+Ω*A=0 at ha;change B.transpose*Ω+Ω*B=0 at hb
    change (A+B).transpose*Ω+Ω*(A+B)=0
    rw [Matrix.transpose_add,Matrix.add_mul,Matrix.mul_add];linear_combination (norm := abel) ha+hb
  smul_mem' := by
    intro t A ha;change A.transpose*Ω+Ω*A=0 at ha;change (t • A).transpose*Ω+Ω*(t • A)=0
    rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,←smul_add,ha,smul_zero]

theorem closed_bracket (A B : RMat) (hA : IsSymplecticLie A) (hB : IsSymplecticLie B) : IsSymplecticLie (br A B) := by
  have ht (P Q : RMat) (hp : IsSymplecticLie P) (hq : IsSymplecticLie Q) :
      (P*Q).transpose*Ω=Ω*(Q*P) := by
    have hP:=eq_neg_of_add_eq_zero_left hp
    have hQ:=eq_neg_of_add_eq_zero_left hq
    rw [Matrix.transpose_mul,Matrix.mul_assoc,hP,Matrix.mul_neg,←Matrix.mul_assoc,hQ,Matrix.neg_mul,neg_neg,Matrix.mul_assoc]
  change (A*B-B*A).transpose*Ω+Ω*(A*B-B*A)=0
  rw [Matrix.transpose_sub,Matrix.sub_mul,ht A B hA hB,ht B A hB hA,Matrix.mul_sub];abel

theorem brackets (A B : RMat) (hA : IsSymplecticLie A) (hB : IsSymplecticLie B) :
    generator (br A B)=br (generator A) (generator B) := by
  apply LinearMap.ext;intro x;apply slash_injective
  change slash (generator (br A B) x)=slash (generator A (generator B x)-generator B (generator A x))
  have sub (y z : Ambient) : slash (y-z)=slash y-slash z := by
    simp only [slash,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
  have c (P) (hp : IsSymplecticLie P) z : br P (slash z)=slash (generator P z) := covers P hp z
  rw [sub,←c _ (closed_bracket _ _ hA hB),jacobi,c A hA,c B hB,c A hA,c B hB]

abbrev Map := Ambient→ₗ[ℝ]Ambient
def Skew (A : Map) := ∀ x y,B (A x) y+B x (A y)=0
def unit (i : Fin 5) : Ambient := Pi.single i 1
private theorem Bunit (i : Fin 5) (x : Ambient) : B (unit i) x=(sign5 i:ℝ)*x i := by
  fin_cases i <;> simp [unit,B,Pi.single_apply,sign5]
private theorem square_sign (i : Fin 5) : (sign5 i:ℝ)*(sign5 i:ℝ)=1 := by by_cases h:i<2 <;> simp [sign5,h]
private theorem gamma_unit (i : Fin 5) : slash (unit i)=realMat (G i) := by simp [unit,slash,Pi.single_apply,ite_smul]

/-- Lorentzian spin lift of all skew ambient rotations, not only the
currents chosen inside the supersymmetry algebra. -/
def spin (A : Map) : RMat := (1/4:ℝ) • ∑ i,(sign5 i:ℝ) • (slash (A (unit i))*slash (unit i))

theorem spin_preserves (A : Map) (hA : Skew A) : IsSymplecticLie (spin A) := by
  apply symplectic.smul_mem;apply symplectic.sum_mem;intro i _;apply symplectic.smul_mem
  have hy : B (A (unit i)) (unit i)=0 := by
    have h:=hA (unit i) (unit i);rw [B_symmetric (unit i) (A (unit i))] at h;linarith
  have he:=MajoranaGeometry.external_symmetry (A (unit i)) (unit i) hy
  rw [effective,Matrix.mul_neg,Matrix.transpose_neg,Matrix.transpose_mul,omega_skew,Matrix.mul_neg,neg_neg] at he
  exact eq_neg_iff_add_eq_zero.mp he

private theorem sum_slash (s : Finset (Fin 5)) (f : Fin 5→Ambient) : slash (∑ i∈s,f i)=∑ i∈s,slash (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [slash]
  | insert i s hi h => simp [hi,h,slash_add]

private theorem A_expansion (A : Map) (x : Ambient) : (∑ i,x i • slash (A (unit i)))=slash (A x) := by
  have he : (∑ i,x i • unit i)=x := by funext j;simp [unit,Pi.single_apply,Finset.sum_apply,smul_ite]
  conv_rhs => rw [←he,map_sum,sum_slash]
  simp only [map_smul,slash_smul]

theorem spin_covers (A : Map) (hA : Skew A) (x : Ambient) : br (spin A) (slash x)=slash (A x) := by
  change R (slash x) ((1/4:ℝ) • ∑ i,(sign5 i:ℝ) • (slash (A (unit i))*slash (unit i)))=_
  rw [map_smul,map_sum]
  have cmp (i : Fin 5) : (sign5 i:ℝ) • R (slash x) (slash (A (unit i))*slash (unit i))=
      (2:ℝ) • (x i • slash (A (unit i))+(A x) i • slash (unit i)) := by
    have hs : B (A (unit i)) x= -((sign5 i:ℝ)*(A x) i) := by
      have he:=hA (unit i) x;rw [Bunit] at he;linarith
    change _ • comm _ _=_
    rw [AdSKosmann.gamma_comm,Bunit,hs,smul_sub,smul_smul,smul_smul,smul_add,smul_smul,smul_smul]
    have z:=square_sign i;ext r s;simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
    linear_combination (2*x i*slash (A (unit i)) r s + 2*(A x) i*slash (unit i) r s)*z
  simp only [map_smul,cmp,←Finset.smul_sum,Finset.sum_add_distrib,A_expansion]
  rw [show (∑ i,(A x) i • slash (unit i))=slash (A x) by simp only [gamma_unit];rfl,
    ←two_smul ℝ _,smul_smul,smul_smul];norm_num

theorem vector_inverse (A : Map) (hA : Skew A) : generator (spin A)=A := by
  apply LinearMap.ext;intro x;apply slash_injective
  exact (covers _ (spin_preserves A hA) x).symm.trans (spin_covers A hA x)

theorem spin_inverse (M : RMat) (hM : IsSymplecticLie M) : spin (generator M)=M := by
  unfold spin
  have eqn : (∑ i,(sign5 i:ℝ) • (slash (generator M (unit i))*slash (unit i)))=recover M := by
    change (∑ i,(sign5 i:ℝ) • (slash (generator M (unit i))*slash (unit i)))=
      ∑ i,(sign5 i:ℝ) • (AdSSpinInfinitesimal.comm M (realMat (G i))*realMat (G i))
    apply Finset.sum_congr rfl;intro i _
    rw [←covers M hM (unit i),gamma_unit]
  rw [eqn,inverse_spin M hM,smul_smul];norm_num

theorem active_vector_bracket (A B : Map) (x : Ambient) :
    fderiv ℝ (fun v=>A v) x (B x)-fderiv ℝ (fun v=>B v) x (A x)=br A B x := by
  have hd (T : Map) : fderiv ℝ (fun v=>T v) x=T.toContinuousLinearMap := T.toContinuousLinearMap.hasFDerivAt.fderiv
  rw [hd,hd];rfl
end AdS4CFT3.AdSOrbitalLie
#print axioms AdS4CFT3.AdSOrbitalLie.vector_inverse
#print axioms AdS4CFT3.AdSOrbitalLie.brackets
