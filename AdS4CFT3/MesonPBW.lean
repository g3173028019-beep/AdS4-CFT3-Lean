import AdS4CFT3.MesonShiftTrace
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! # PBW normal form and faithful polynomial shifts for the sl₂ central quotient
This is a presentation theorem for the constructed algebra, independent of any trace.
It does not identify the presentation with a microscopic ABJM operator product. -/
namespace AdS4CFT3.MesonPBW
noncomputable section
open MesonShiftTrace MesonTraceAlgebra Polynomial Letter
open scoped Polynomial BigOperators

universe u
variable {S : Type u} [Ring S] [Algebra ℝ S]

/-- Exactly the three sl₂ commutation rules and the fixed quadratic Casimir. -/
structure Relations (l : ℝ) (x : Letter → S) : Prop where
  hE : x h * x e = x e * (x h + 2)
  hF : x h * x f = x f * (x h - 2)
  eF : x e * x f - x f * x e = x h
  central : x h^2+2*x h+4*(x f*x e)=algebraMap ℝ S (l^2-1)

theorem physical_rel (l : ℝ) : Relations l (physicalGen l) :=
  ⟨(model l).hE,(model l).hF,(model l).eF,(model l).casimir⟩

section Reduce
variable {l : ℝ} {x : Letter → S} (R : Relations l x)

theorem intertwine {u v w : S} (h : u*v=w*u) (p : ℝ[X]) :
    u*aeval v p=aeval w p*u := by
  induction p using Polynomial.induction_on with
  | C a => simp [Algebra.commutes]
  | add p q hp hq => simp [add_mul,mul_add,hp,hq]
  | monomial n a ih =>
    rw [show C a*X^(n+1)=(C a*X^n)*X by ring,map_mul (aeval v) (C a*X^n) X,map_mul (aeval w) (C a*X^n) X,aeval_X,aeval_X,
      ← mul_assoc,ih,mul_assoc,h,← mul_assoc]

include R in
theorem move_e (p : ℝ[X]) :
    x e * aeval (x h) p = aeval (x h) (translate (-1) p) * x e := by
  have comm : x e*x h=(x h-2)*x e := by
    calc x e*x h=x e*(x h+2)-2*x e := by noncomm_ring
         _=(x h-2)*x e := by rw [←R.hE];noncomm_ring
  rw [translate,aeval_comp]
  norm_num only [Int.cast_neg,Int.cast_one,mul_neg,mul_one,map_neg,map_ofNat,map_add,map_sub,
    aeval_X,aeval_C,← sub_eq_add_neg]
  exact intertwine comm p

include R in
theorem move_f (p : ℝ[X]) :
    x f * aeval (x h) p = aeval (x h) (translate 1 p) * x f := by
  have comm : x f*x h=(x h+2)*x f := by
    calc x f*x h=x f*(x h-2)+2*x f := by noncomm_ring
         _=(x h+2)*x f := by rw [←R.hF];noncomm_ring
  rw [translate,aeval_comp]
  norm_num only [Int.cast_one,mul_one,map_ofNat,map_add,aeval_X,aeval_C]
  exact intertwine comm p

include R in
theorem pair_fe : x f*x e=aeval (x h) (quad l) := by
  have hm : aeval (x h) (minus (l^2-1)) = 4*(x f*x e) := by
    simp only [minus,map_sub (aeval (R:=ℝ) (x h)),aeval_C,map_pow,aeval_X,map_mul,map_ofNat,←R.central];noncomm_ring
  have hc : algebraMap ℝ S (1/4)*4=1 := by
    rw [←map_ofNat (algebraMap ℝ S) 4,←map_mul];norm_num
  rw [quad,map_mul,aeval_C,hm,← mul_assoc,hc,one_mul]

include R in
theorem pair_ef : x e*x f=aeval (x h) (translate (-1) (quad l)) := by
  have hp : aeval (x h) (plus (l^2-1)) = 4*(x e*x f) := by
    have c:=eq_add_of_sub_eq R.eF
    simp only [plus,map_sub (aeval (R:=ℝ) (x h)),map_add,aeval_C,map_pow,aeval_X,map_mul,map_ofNat,←R.central,c]
    noncomm_ring
  have hc : algebraMap ℝ S (1/4)*4=1 := by
    rw [←map_ofNat (algebraMap ℝ S) 4,←map_mul];norm_num
  rw [quad_minus,map_mul,aeval_C,hp,← mul_assoc,hc,one_mul]

/-- Positive grade means an F-power, negative grade an E-power. -/
def pw (x : Letter → S) : ℤ→S
  | .ofNat n => (x f)^n
  | .negSucc n => (x e)^(n+1)

def np (x : Letter → S) (d : ℤ) (p : ℝ[X]) : S := aeval (x h) p * pw x d

include R in
/-- One generator on the left of a normal monomial again reduces to a single polynomial
times a pure root-string; no commutative monomial-order assumption is used. -/
theorem step (a : Letter) (d : ℤ) (p : ℝ[X]) :
    ∃ j q, x a*np x d p=np x j q := by
  cases a with
  | h => exact ⟨d,X*p,by simp [np,mul_assoc]⟩
  | e =>
    cases d with
    | ofNat n =>
      cases n with
      | zero => exact ⟨Int.negSucc 0,translate (-1) p,by simpa [np,pw] using (move_e R) p⟩
      | succ n =>
        refine ⟨Int.ofNat n,translate (-1) p*translate (-1) (quad l),?_⟩
        simp only [np,pw,map_mul];rw [pow_succ',←mul_assoc,(move_e R),mul_assoc,←mul_assoc (x e),
          (pair_ef R),←mul_assoc]
    | negSucc n =>
      exact ⟨Int.negSucc (n+1),translate (-1) p,by
        simp only [np,pw];rw [←mul_assoc,(move_e R),mul_assoc,pow_succ' (x e) (n+1)]⟩
  | f =>
    cases d with
    | ofNat n =>
      exact ⟨Int.ofNat (n+1),translate 1 p,by
        simp only [np,pw];rw [←mul_assoc,(move_f R),mul_assoc,pow_succ' (x f) n]⟩
    | negSucc n =>
      cases n with
      | zero =>
        refine ⟨0,translate 1 p*quad l,?_⟩
        simp only [np,pw,pow_zero,mul_one,Nat.zero_add,pow_one,map_mul];rw [←mul_assoc,(move_f R),mul_assoc,(pair_fe R)]
      | succ n =>
        refine ⟨Int.negSucc n,translate 1 p*quad l,?_⟩
        simp only [np,pw,map_mul];rw [pow_succ' (x e) (n+1),←mul_assoc,(move_f R),mul_assoc,
          ←mul_assoc (x f),(pair_fe R),←mul_assoc]

include R in
theorem word_normal (w : List Letter) : ∃ d p, (w.map x).prod=np x d p := by
  induction w with
  | nil => exact ⟨0,1,by simp [np,pw]⟩
  | cons a w ih =>
    obtain ⟨d,p,hw⟩:=ih
    simpa only [List.map_cons,List.prod_cons,hw] using (step R) a d p

end Reduce

/-- Finite polynomial-valued coefficients indexed by signed weight/degree. -/
abbrev Normal := ℤ →₀ ℝ[X]

def render (x : Letter → S) : Normal →ₗ[ℝ] S :=
  Finsupp.lsum ℝ (fun d : ℤ => (LinearMap.mulRight ℝ (pw x d)).comp (aeval (x h)).toLinearMap)

@[simp] theorem render_single (x : Letter → S) (d : ℤ) (p : ℝ[X]) :
    render x (Finsupp.single d p)=np x d p := by
  rw [render,Finsupp.lsum_single];rfl

theorem closure_words (x : Letter → S) {v : S} (hv : v ∈ Submonoid.closure (Set.range x)) :
    ∃ w : List Letter, (w.map x).prod=v := by
  induction hv using Submonoid.closure_induction with
  | mem y hy => obtain ⟨i,rfl⟩:=hy;exact ⟨[i],by simp⟩
  | one => exact ⟨[],rfl⟩
  | mul a b _ _ ha hb => obtain ⟨v,rfl⟩:=ha;obtain ⟨w,rfl⟩:=hb;exact ⟨v++w,by simp⟩

theorem normal_spans {l : ℝ} {x : Letter→ S} (R : Relations l x)
    {s : S} (hs : s ∈ Algebra.adjoin ℝ (Set.range x)) : ∃ b : Normal, render x b=s := by
  change s ∈ (Algebra.adjoin ℝ (Set.range x)).toSubmodule at hs
  rw [Algebra.adjoin_eq_span] at hs
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨w,rfl⟩:=closure_words x hs
    obtain ⟨d,p,hp⟩:=word_normal R w
    exact ⟨Finsupp.single d p,(render_single x d p).trans hp.symm⟩
  | zero => exact ⟨0,map_zero _⟩
  | add s t _ _ hs ht =>
    obtain ⟨b,rfl⟩:=hs;obtain ⟨d,rfl⟩:=ht;exact ⟨b+d,map_add _ _ _⟩
  | smul r s _ hs => obtain ⟨b,rfl⟩:=hs;exact ⟨r • b,map_smul _ _ _⟩

section Natural
variable {T : Type*} [Ring T] [Algebra ℝ T]
theorem map_pw (g : S →ₐ[ℝ] T) (x : Letter→S) (d : ℤ) :
    g (pw x d)=pw (fun i => g (x i)) d := by cases d <;> simp [pw]

theorem map_np (g : S →ₐ[ℝ] T) (x : Letter→S) (d : ℤ) (p : ℝ[X]) :
    g (np x d p)=np (fun i => g (x i)) d p := by
  rw [np,map_mul,← aeval_algHom_apply,map_pw];rfl

theorem map_render (g : S →ₐ[ℝ] T) (x : Letter→S) (b : Normal) :
    g (render x b)=render (fun i => g (x i)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single d p => simp only [render_single,map_np]
end Natural


/-- The diagonal polynomial subalgebra really is the ordinary polynomial ring. -/
def diag : ℝ[X] →ₐ[ℝ] Ops where
  toFun := term 0
  map_zero' := by simp [term]
  map_one' := rfl
  map_add' p q := (term_add 0 p q).symm
  map_mul' p q := by rw [term_mul];simp
  commutes' _ := rfl

theorem eval_diag : aeval H=diag := Polynomial.algHom_ext (by rw [aeval_X];rfl)

def weightNat (l : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => weightNat l n * translate (n:ℤ) (quad l)

theorem quad_nonzero (l : ℝ) : quad l ≠ 0 := by
  have hc : (quad l).coeff 2 = -1/4 := by
    unfold quad minus
    generalize l^2-1=c
    rw [show (2:ℝ[X])=C (2:ℝ) by exact (map_ofNat (C : ℝ→+*ℝ[X]) 2).symm]
    norm_num [coeff_C_mul,coeff_C_mul_X,coeff_X_pow,coeff_C,coeff_X]
  intro hz;rw [hz] at hc;norm_num at hc

theorem translate_nonzero (d : ℤ) {p : ℝ[X]} (h : p≠0) : translate d p≠0 := by
  intro hz;apply h
  calc p=translate (-d+d) p := by simp
       _=translate (-d) (translate d p) := translate_add _ _ _
       _=0 := by rw [hz];exact zero_comp

theorem weightNat_ne (l : ℝ) (n : ℕ) : weightNat l n≠0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih => exact mul_ne_zero ih (translate_nonzero _ (quad_nonzero l))

def weight (l : ℝ) : ℤ → ℝ[X]
  | .ofNat n => weightNat l n | .negSucc _ => 1

theorem weight_ne (l : ℝ) (d : ℤ) : weight l d ≠ 0 := by
  cases d with
  | ofNat n => exact weightNat_ne l n
  | negSucc n => exact one_ne_zero

theorem pow_F (l : ℝ) (n : ℕ) : F l^n=term (n:ℤ) (weightNat l n) := by
  induction n with
  | zero => simp [weightNat,← unit_term]
  | succ n ih =>
    rw [pow_succ,ih,F,term_mul,weightNat,Nat.cast_succ]

theorem pow_E (n : ℕ) : E^n=term (-(n:ℤ)) 1 := by
  induction n with
  | zero => simp [← unit_term]
  | succ n ih =>
    rw [pow_succ,ih,E,term_mul];simp [translate];congr 1;omega

theorem np_in_shifts (l : ℝ) (d : ℤ) (p : ℝ[X]) :
    np (generator l) d p=term d (p*weight l d) := by
  unfold np
  change (aeval H) p * pw (generator l) d=_
  rw [eval_diag]; change term 0 p * _=_
  cases d with
  | ofNat n => change term 0 p*(F l)^n=_;rw [pow_F,term_mul];simp [weight]
  | negSucc n =>
    change term 0 p*E^(n+1)=_;rw [pow_E,term_mul]
    simp [weight,Int.negSucc_eq]

theorem read_term (d j : ℤ) (p : ℝ[X]) :
    (term d p).coeff (liftZ j)=if j=d then p else 0 := by
  simp only [term,SkewMonoidAlgebra.coeff_single_apply]
  rfl

/-- Reading each concrete translation degree recovers its PBW coefficient up to an
explicit nonzero polynomial, so specializing l creates no hidden relation. -/
theorem coeff_render (l : ℝ) (b : Normal) (j : ℤ) :
    (render (generator l) b).coeff (liftZ j)= b j * weight l j := by
  induction b using Finsupp.induction_linear with
  | zero => simp [SkewMonoidAlgebra.coeff_zero]
  | add a b ha hb => simp only [map_add,SkewMonoidAlgebra.coeff_add,Finsupp.add_apply,ha,hb,add_mul]
  | single d p =>
    rw [render_single,np_in_shifts,read_term,Finsupp.single_apply];by_cases hj:j=d <;> simp_all

theorem shifts_injective (l : ℝ) : Function.Injective (render (generator l)) := by
  intro b d h
  apply Finsupp.ext;intro j
  have hh:=congrArg (fun u : Ops => u.coeff (liftZ j)) h
  exact mul_right_cancel₀ (weight_ne l j) ((coeff_render l b j).symm.trans (hh.trans (coeff_render l d j)))

theorem physical_injective (l : ℝ) : Function.Injective (render (physicalGen l)) := by
  intro b d h
  apply shifts_injective l
  have hh : (physical l).val (render (physicalGen l) b)=(physical l).val (render (physicalGen l) d) := congrArg (physical l).val h
  have hg : (fun i => (physical l).val (physicalGen l i))=generator l := rfl
  have ub := map_render (physical l).val (physicalGen l) b
  have ud := map_render (physical l).val (physicalGen l) d
  rw [hg] at ub ud;exact ub.symm.trans (hh.trans ud)


abbrev Free := FreeAlgebra ℝ Letter
def g : Letter→Free := FreeAlgebra.ι ℝ

inductive Rule (l : ℝ) : Free→Free→Prop
  | he : Rule l (g h*g e) (g e*(g h+2))
  | hf : Rule l (g h*g f) (g f*(g h-2))
  | ef : Rule l (g e*g f-g f*g e) (g h)
  | cas : Rule l (g h^2+2*g h+4*(g f*g e)) (algebraMap ℝ Free (l^2-1))

/-- The associative presentation of U(sl₂)/(H²+2H+4FE−(l²−1)).
There is no condition imposed by a choice of representation or by any trace. -/
abbrev Universal (l : ℝ) := RingQuot (Rule l)
def qgen (l : ℝ) (i : Letter) : Universal l := RingQuot.mkAlgHom ℝ (Rule l) (g i)

theorem universal_rel (l : ℝ) : Relations l (qgen l) where
  hE := by simpa only [qgen,map_mul,map_add,map_ofNat] using RingQuot.mkAlgHom_rel ℝ (Rule.he (l:=l))
  hF := by simpa only [qgen,map_mul,map_sub,map_ofNat] using RingQuot.mkAlgHom_rel ℝ (Rule.hf (l:=l))
  eF := by simpa only [qgen,map_mul,map_sub] using RingQuot.mkAlgHom_rel ℝ (Rule.ef (l:=l))
  central := by simpa only [qgen,map_mul,map_pow,map_add,map_ofNat,AlgHom.commutes] using
    RingQuot.mkAlgHom_rel ℝ (Rule.cas (l:=l))

def specialize {l : ℝ} {x : Letter→ S} (R : Relations l x) : Universal l →ₐ[ℝ] S :=
  RingQuot.liftAlgHom ℝ ⟨FreeAlgebra.lift ℝ x,by
    intro a b w;cases w with
    | he => simpa only [g,map_mul,map_add,map_ofNat,FreeAlgebra.lift_ι_apply] using R.hE
    | hf => simpa only [g,map_mul,map_sub,map_ofNat,FreeAlgebra.lift_ι_apply] using R.hF
    | ef => simpa only [g,map_mul,map_sub,FreeAlgebra.lift_ι_apply] using R.eF
    | cas => simpa only [g,map_mul,map_pow,map_add,map_ofNat,FreeAlgebra.lift_ι_apply,AlgHom.commutes]
        using R.central⟩

@[simp] theorem specialize_gen {l : ℝ} {x : Letter→ S} (R : Relations l x) (i : Letter) :
    specialize R (qgen l i)=x i := by simp [specialize,qgen,g]

theorem spec_render {l : ℝ} {x : Letter→ S} (R : Relations l x) (b : Normal) :
    specialize R (render (qgen l) b)=render x b := by
  simpa only [specialize_gen] using map_render (specialize R) (qgen l) b

theorem quotient_generated (l : ℝ) : Algebra.adjoin ℝ (Set.range (qgen l))=⊤ := by
  apply top_unique;intro y hy;clear hy
  obtain ⟨a,rfl⟩:=RingQuot.mkAlgHom_surjective ℝ (Rule l) y
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes];exact Subalgebra.algebraMap_mem _ _
  | grade1 i => exact Algebra.subset_adjoin ⟨i,rfl⟩
  | mul a b ha hb => rw [map_mul];exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb => rw [map_add];exact Subalgebra.add_mem _ ha hb

theorem physical_generated (l : ℝ) : Algebra.adjoin ℝ (Set.range (physicalGen l))=⊤ := by
  let A:=Algebra.adjoin ℝ (Set.range (physicalGen l))
  have inc : physical l ≤ A.map (physical l).val := by
    apply Algebra.adjoin_le;rintro v ⟨i,rfl⟩
    exact ⟨physicalGen l i,Algebra.subset_adjoin ⟨i,rfl⟩,rfl⟩
  apply top_unique;intro z _
  obtain ⟨y,hy,hh⟩:=inc z.property
  exact (Subtype.ext hh : y=z) ▸ hy

theorem quotient_normal_surj (l : ℝ) : Function.Surjective (render (qgen l)) := by
  intro z;apply normal_spans (universal_rel l);rw [quotient_generated];trivial

theorem quotient_normal_inj (l : ℝ) : Function.Injective (render (qgen l)) := by
  intro b d h;apply physical_injective l
  have hh : specialize (physical_rel l) (render (qgen l) b)=
      specialize (physical_rel l) (render (qgen l) d) := congrArg _ h
  exact (spec_render (physical_rel l) b).symm.trans (hh.trans (spec_render (physical_rel l) d))

/-- The signed root strings, polynomial in H, are a genuine unique PBW normal form
in the abstract central quotient, including at exceptional/integral central characters. -/
def normalEquiv (l : ℝ) : Normal ≃ₗ[ℝ] Universal l :=
  LinearEquiv.ofBijective (render (qgen l)) ⟨quotient_normal_inj l,quotient_normal_surj l⟩

theorem realization_bijective (l : ℝ) : Function.Bijective (specialize (physical_rel l)) := by
  constructor
  · intro y z hy
    obtain ⟨a,rfl⟩:=quotient_normal_surj l y;obtain ⟨b,rfl⟩:=quotient_normal_surj l z
    have h := (spec_render (physical_rel l) a).symm.trans (hy.trans (spec_render (physical_rel l) b))
    rw [physical_injective l h]
  · intro z
    obtain ⟨b,hb⟩:=normal_spans (physical_rel l) (s:=z) (by rw [physical_generated];trivial)
    exact ⟨render (qgen l) b,(spec_render (physical_rel l) b).trans hb⟩

/-- The actual concrete subalgebra satisfies exactly, not just at least, the claimed
sl₂ commutators and its central-character equation. -/
def faithfulEquiv (l : ℝ) : Universal l ≃ₐ[ℝ] physical l :=
  AlgEquiv.ofBijective (specialize (physical_rel l)) (realization_bijective l)


theorem transport_unique (l : ℝ) {F G : physical l →ₐ[ℝ] S}
    (h : ∀ i, F (physicalGen l i)=G (physicalGen l i)) : F=G := by
  apply DFunLike.ext;intro u
  have hu : u∈Algebra.adjoin ℝ (Set.range (physicalGen l)) := by rw [physical_generated];trivial
  induction hu using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨i,rfl⟩:=ha;exact h i
  | algebraMap r => rw [AlgHom.commutes,AlgHom.commutes]
  | mul a b _ _ ha hb => rw [map_mul,map_mul,ha,hb]
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]

/-- Initiality is over all real unital associative algebras, with no existence of trace,
positivity, finite-dimensionality, or polynomial representation assumed in the target. -/
theorem universal_property {l : ℝ} {x : Letter→S} (R : Relations l x) :
    ∃! F : physical l →ₐ[ℝ] S, ∀ i, F (physicalGen l i)=x i := by
  let F := (specialize R).comp (faithfulEquiv l).symm.toAlgHom
  have hgen (i : Letter) : (faithfulEquiv l).symm (physicalGen l i)=qgen l i := by
    apply (faithfulEquiv l).injective
    rw [AlgEquiv.apply_symm_apply]
    exact (specialize_gen (physical_rel l) i).symm
  have hF (i : Letter) : F (physicalGen l i)=x i := by
    change specialize R ((faithfulEquiv l).symm (physicalGen l i))=x i
    rw [hgen,specialize_gen]
  exact ⟨F,hF,fun G hG => transport_unique l fun i => (hG i).trans (hF i).symm⟩

end
end AdS4CFT3.MesonPBW
#print axioms AdS4CFT3.MesonPBW.faithfulEquiv
#print axioms AdS4CFT3.MesonPBW.normalEquiv
#print axioms AdS4CFT3.MesonPBW.universal_property

