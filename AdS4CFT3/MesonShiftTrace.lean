import AdS4CFT3.MesonTraceAlgebra
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Concrete shifted-polynomial model and cyclic trace for mixed sl₂ words.
This constructs operators and a normalized trace; no abstract representation-existence
assumption is used. The physical identification with a microscopic ABJM algebra is separate. -/
namespace AdS4CFT3.MesonShiftTrace
noncomputable section
open Polynomial MesonTraceAlgebra
open scoped Polynomial
def Shifts := Multiplicative ℤ
instance : CommGroup Shifts := inferInstanceAs (CommGroup (Multiplicative ℤ))
instance : DecidableEq Shifts := inferInstanceAs (DecidableEq (Multiplicative ℤ))
def liftZ (d : ℤ) : Shifts := Multiplicative.ofAdd d
def degreeZ (g : Shifts) : ℤ := Multiplicative.toAdd g

def translate (d : ℤ) (p : ℝ[X]) : ℝ[X] := p.comp (X+C (2*(d:ℝ)))
@[simp] theorem translate_zero (p : ℝ[X]) : translate 0 p=p := by simp [translate]
theorem translate_add (d e : ℤ) (p : ℝ[X]) : translate (d+e) p=translate d (translate e p) := by
  unfold translate;rw [comp_assoc,add_comp,X_comp,C_comp]
  push_cast;congr 1;simp only [map_mul,map_add,map_ofNat];ring

instance : MulSemiringAction Shifts (ℝ[X]) where
  smul g p := translate (degreeZ g) p
  one_smul p := translate_zero p
  mul_smul g h p := translate_add (degreeZ g) (degreeZ h) p
  smul_zero g := zero_comp (p := X+C (2*((degreeZ g):ℝ)))
  smul_one g := one_comp (p := X+C (2*((degreeZ g):ℝ)))
  smul_add g p q := add_comp (p:=p) (q:=q) (r:=X+C (2*((degreeZ g):ℝ)))
  smul_mul g p q := mul_comp p q _

instance : SMulCommClass Shifts ℝ (ℝ[X]) where
  smul_comm g a p := by change translate _ (a • p)=a • translate _ p;simp [translate,smul_eq_C_mul]

abbrev Ops := SkewMonoidAlgebra ℝ[X] Shifts
def term (d : ℤ) (p : ℝ[X]) : Ops := SkewMonoidAlgebra.single (liftZ d) p

theorem term_mul (d e : ℤ) (p q : ℝ[X]) : term d p * term e q = term (d+e) (p*translate d q) := by
  unfold term;rw [SkewMonoidAlgebra.single_mul_single];rfl
theorem term_add (d : ℤ) (p q : ℝ[X]) : term d p + term d q=term d (p+q) := by
  exact (SkewMonoidAlgebra.singleAddHom (k:=ℝ[X]) (liftZ d)).map_add p q |>.symm
theorem term_sub (d : ℤ) (p q : ℝ[X]) : term d p - term d q=term d (p-q) := by
  exact (SkewMonoidAlgebra.singleAddHom (k:=ℝ[X]) (liftZ d)).map_sub p q |>.symm

theorem unit_term : (1:Ops)=term 0 1 := rfl
theorem scalar_term (a : ℝ) : algebraMap ℝ Ops a=term 0 (C a) := rfl
theorem nat_term (n : ℕ) : (n:Ops)=term 0 (n:ℝ[X]) := by
  change (n:Ops)=SkewMonoidAlgebra.singleOneRingHom (n:ℝ[X])
  rw [map_natCast]

def quad (l : ℝ) : ℝ[X] := C (1/4:ℝ) * minus (l^2-1)
def H : Ops := term 0 X
def E : Ops := term (-1) 1
def F (l : ℝ) : Ops := term 1 (quad l)

theorem quad_minus (l : ℝ) : translate (-1) (quad l)=C (1/4:ℝ)*plus (l^2-1) := by
  simp [translate,quad,minus,plus,map_ofNat];ring

theorem HE : H*E=E*(H+2) := by
  rw [show (2:Ops)=term 0 2 from nat_term 2,H,E,term_add,term_mul,term_mul]
  norm_num [translate,map_ofNat]

theorem HF (l : ℝ) : H*F l=F l*(H-2) := by
  rw [show (2:Ops)=term 0 2 from nat_term 2,H,F,term_sub,term_mul,term_mul]
  norm_num [translate,map_ofNat,mul_comm]

theorem EF (l : ℝ) : E*F l-F l*E=H := by
  rw [E,F,term_mul,term_mul,quad_minus]
  norm_num only [neg_add_cancel,add_neg_cancel,one_mul,translate,one_comp,mul_one]
  rw [term_sub];apply congrArg (term 0)
  unfold quad plus minus
  have hc : (C (1/4:ℝ):ℝ[X])*4=1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg (fun x:ℝ => (C x:ℝ[X])) (by norm_num : (1/4:ℝ)*4=1)
  linear_combination X*hc

theorem central (l : ℝ) : H^2+2*H+4*(F l*E)=algebraMap ℝ Ops (l^2-1) := by
  rw [H,E,F,show (2:Ops)=term 0 2 from nat_term 2,show (4:Ops)=term 0 4 from nat_term 4,
    sq,term_mul,term_mul,term_mul,term_mul,scalar_term]
  simp only [zero_add,add_neg_cancel,translate_zero,show translate (1:ℤ) 1=1 by simp [translate],mul_one]
  rw [term_add,term_add];apply congrArg (term 0)
  have hc : (C (1/4:ℝ):ℝ[X])*4=1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg (fun x:ℝ => (C x:ℝ[X])) (by norm_num : (1/4:ℝ)*4=1)
  unfold quad minus
  linear_combination (C (l^2-1)-X^2-2*X)*hc
/-- Actual linear functional on a concrete skew-shift operator's zero-degree coefficient.
Cyclicity will hold on the sl₂ subalgebra, not on the entire invertible-shift algebra. -/
def coefficient0 : Ops →ₗ[ℝ] ℝ[X] where
  toFun a := a.coeff 1
  map_add' a b := by simp [SkewMonoidAlgebra.coeff_add]
  map_smul' r a := by simp [SkewMonoidAlgebra.coeff_smul]

def obs (l : ℝ) : Ops →ₗ[ℝ] ℝ := (canonical l).comp coefficient0

theorem term_trace (l : ℝ) (d : ℤ) (p : ℝ[X]) :
    obs l (term d p) = if d=0 then canonical l p else 0 := by
  have hh : (1:Shifts)=liftZ d ↔ d=0 := by change (0:ℤ)=d ↔ _;exact eq_comm
  simp only [obs,LinearMap.comp_apply,coefficient0,LinearMap.coe_mk,AddHom.coe_mk,term,
    SkewMonoidAlgebra.coeff_single_apply,hh]
  split_ifs <;> simp

theorem F_slide (l : ℝ) (p : ℝ[X]) :
    canonical l (quad l * translate 1 p) = canonical l (p * translate (-1) (quad l)) := by
  have h := (canonical_ward l).ward p
  rw [quad_minus,quad,translate]
  have hc : C (2*(1:ℝ))=(2:ℝ[X]) := by rw [mul_one,map_ofNat]
  norm_num only [Int.cast_one,mul_one,map_ofNat]
  apply sub_eq_zero.mp;rw [← map_sub]
  rw [show C (1/4:ℝ)*minus (l^2-1)*p.comp (X+2) - p*(C (1/4:ℝ)*plus (l^2-1))=
      C (-1/4:ℝ)*wardPoly (l^2-1) p by
    unfold wardPoly;rw [show C (-1/4:ℝ) = -C (1/4:ℝ) by rw [← map_neg];congr 1;ring];ring,
    lin_C_mul,h,mul_zero]

theorem E_slide (l : ℝ) {p : ℝ[X]} (hp : quad l ∣ p) :
    canonical l (translate (-1) p)=canonical l p := by
  obtain ⟨q,rfl⟩ := hp
  have h:=F_slide l (translate (-1) q)
  rw [← translate_add,add_neg_cancel,translate_zero] at h
  rw [show translate (-1) (quad l * q)=translate (-1) (quad l)*translate (-1) q by simp [translate],mul_comm (translate (-1) (quad l))]
  exact h.symm

inductive Letter | h | e | f deriving DecidableEq

def factor (l : ℝ) : Letter → ℤ × ℝ[X]
  | .h => ⟨0,X⟩ | .e => ⟨-1,1⟩ | .f => ⟨1,quad l⟩
def generator (l : ℝ) (a : Letter) := term (factor l a).1 (factor l a).2

def compose (a b : ℤ × ℝ[X]) : ℤ × ℝ[X] := (a.1+b.1,a.2*translate a.1 b.2)
theorem compose_assoc (a b c : ℤ × ℝ[X]) : compose (compose a b) c = compose a (compose b c) := by
  apply Prod.ext
  · simp [compose,add_assoc]
  · simp only [compose,translate_add]
    simp [translate,mul_assoc]
theorem compose_unit (a : ℤ × ℝ[X]) : compose (0,1) a=a ∧ compose a (0,1)=a := by
  rcases a with ⟨d,p⟩;simp [compose,translate]

def word (l : ℝ) : List Letter → ℤ × ℝ[X]
  | [] => (0,1)
  | a::w => compose (factor l a) (word l w)

theorem word_append (l : ℝ) (u v : List Letter) :
    word l (u++v) = compose (word l u) (word l v) := by
  induction u with
  | nil => exact (compose_unit _).1.symm
  | cons a u ih => simpa only [List.cons_append,word,ih] using (compose_assoc (factor l a) (word l u) (word l v)).symm

theorem word_one (l : ℝ) (a : Letter) : word l [a]=factor l a := (compose_unit _).2

theorem word_op (l : ℝ) (w : List Letter) :
    (w.map (generator l)).prod = term (word l w).1 (word l w).2 := by
  induction w with
  | nil => exact unit_term
  | cons a w ih => simp [List.map_cons,List.prod_cons,ih,generator,term_mul,word,compose]

/-- Crossing degree zero in the positive direction contributes one lowering polynomial.
This is why the trace exists on the generated algebra and fails on arbitrary shifts. -/
theorem positive_dvd (l : ℝ) (w : List Letter) (h : 0 < (word l w).1) : quad l ∣ (word l w).2 := by
  induction w using List.reverseRecOn with
  | nil => simp [word] at h
  | append_singleton w a ih =>
    rw [word_append,word_one] at h ⊢
    let d := (word l w).1
    let p := (word l w).2
    cases a with
    | h =>
      apply dvd_mul_of_dvd_left (ih ?_)
      change 0 < d+0 at h;omega
    | e =>
      apply dvd_mul_of_dvd_left (ih ?_)
      change 0 < d+(-1) at h;change 0<d;omega
    | f =>
      change 0 < d+1 at h
      change quad l ∣ p * translate d (quad l)
      by_cases hd:d=0
      · rw [hd,translate_zero];exact dvd_mul_left _ _
      · exact dvd_mul_of_dvd_left (ih (by change 0<d;omega)) _
theorem pair_cyclic (l : ℝ) (g : Letter) (d : ℤ) (p : ℝ[X]) (hd : 0<d → quad l ∣ p) :
    obs l (generator l g * term d p) = obs l (term d p * generator l g) := by
  cases g with
  | h =>
    change obs l (term 0 X * term d p)=obs l (term d p * term 0 X)
    simp only [term_mul,term_trace,zero_add,add_zero,translate_zero]
    by_cases h:d=0
    · subst d;simp [mul_comm]
    · simp [h]
  | e =>
    change obs l (term (-1) 1 * term d p)=obs l (term d p * term (-1) 1)
    simp only [term_mul,term_trace,one_mul,show translate d 1=1 by simp [translate],mul_one]
    by_cases h:d=1
    · subst d;norm_num only [neg_add_cancel,add_neg_cancel,ite_true];exact E_slide l (hd (by decide))
    · simp [show (-1:ℤ)+d≠0 by omega,show d+(-1:ℤ)≠0 by omega]
  | f =>
    change obs l (term 1 (quad l) * term d p)=obs l (term d p * term 1 (quad l))
    simp only [term_mul,term_trace]
    by_cases h:d= -1
    · subst d;norm_num only [add_neg_cancel,neg_add_cancel,ite_true];exact F_slide l p
    · simp [show (1:ℤ)+d≠0 by omega,show d+1≠0 by omega]

def physical (l : ℝ) : Subalgebra ℝ Ops := Algebra.adjoin ℝ (Set.range (generator l))

theorem words_span (l : ℝ) {u : Ops} (hu : u ∈ Submonoid.closure (Set.range (generator l))) :
    ∃ w : List Letter, (w.map (generator l)).prod = u := by
  induction hu using Submonoid.closure_induction with
  | mem x hx => obtain ⟨a,rfl⟩ := hx;exact ⟨[a],by simp⟩
  | one => exact ⟨[],rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v,rfl⟩ := hx;obtain ⟨w,rfl⟩ := hy;exact ⟨v++w,by simp⟩

theorem gen_cyclic (l : ℝ) (a : Letter) (y : Ops) (hy : y∈physical l) :
    obs l (generator l a*y)=obs l (y*generator l a) := by
  change y ∈ (Algebra.adjoin ℝ (Set.range (generator l))).toSubmodule at hy
  rw [Algebra.adjoin_eq_span] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w,rfl⟩ := words_span l hy
    rw [word_op]
    exact pair_cyclic l a _ _ (positive_dvd l w)
  | zero => simp
  | add x y _ _ hx hy => simp only [mul_add,add_mul,map_add,hx,hy]
  | smul r x _ hx => rw [mul_smul_comm,smul_mul_assoc,map_smul,map_smul,hx]

theorem obs_cyclic (l : ℝ) (x : Ops) (hx : x∈physical l) :
    ∀ y∈physical l, obs l (x*y)=obs l (y*x) := by
  change x ∈ Algebra.adjoin ℝ (Set.range (generator l)) at hx
  induction hx using Algebra.adjoin_induction with
  | mem g hg => obtain ⟨a,rfl⟩ := hg;exact gen_cyclic l a
  | algebraMap r => intro y hy;rw [Algebra.commutes]
  | add x y _ _ hx hy => intro z hz;rw [add_mul,mul_add,map_add,map_add,hx z hz,hy z hz]
  | mul x y hxm hym hx hy =>
    intro z hz
    calc obs l ((x*y)*z)=obs l ((y*z)*x) := by rw [mul_assoc,hx _ ((physical l).mul_mem hym hz)]
         _ = obs l ((z*x)*y) := by rw [mul_assoc,hy _ ((physical l).mul_mem hz hxm)]
         _ = obs l (z*(x*y)) := by rw [mul_assoc]

def physicalGen (l : ℝ) (a : Letter) : physical l := ⟨generator l a,Algebra.subset_adjoin ⟨a,rfl⟩⟩

/-- Concrete noncommuting operators and cyclic trace, instantiated even at nonintegral λ.
No finite-dimensional representation or assumed trace is needed. -/
def model (l : ℝ) : TraceData (physical l) (l^2-1) where
  H := physicalGen l .h
  E := physicalGen l .e
  F := physicalGen l .f
  tr := (obs l).comp (physical l).val.toLinearMap
  unit := by change obs l (1:Ops)=1;rw [unit_term,term_trace,ite_eq_left rfl];exact (canonical_ward l).unit
  cyclic x y := obs_cyclic l x.val x.property y.val y.property
  hE := Subtype.ext HE
  hF := Subtype.ext (HF l)
  eF := Subtype.ext (EF l)
  casimir := Subtype.ext (central l)

theorem mixed_word (l : ℝ) (w : List Letter) :
    (model l).tr ((w.map (physicalGen l)).prod) =
      if (word l w).1=0 then canonical l (word l w).2 else 0 := by
  change obs l (physical l |>.val ((w.map (physicalGen l)).prod)) = _
  rw [map_list_prod,List.map_map]
  change obs l ((w.map (generator l)).prod)=_
  rw [word_op,term_trace]

theorem interacting_concrete (n : ℕ) : iteratedDeriv n MassGas.Two.stripped 0 =
    Real.pi^n * (model 0).tr ((model 0).H^n) := rank_two_cyclic_trace (model 0) n

end
end AdS4CFT3.MesonShiftTrace
#print axioms AdS4CFT3.MesonShiftTrace.mixed_word
#print axioms AdS4CFT3.MesonShiftTrace.interacting_concrete

