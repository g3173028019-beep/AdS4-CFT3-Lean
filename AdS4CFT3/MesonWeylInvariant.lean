import AdS4CFT3.MesonReduction
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer

/-! # Gauge-neutral sector of the complete two-pair Weyl algebra
The normal-ordered scalar commutators lower word length; a separate charge-diagonal
projection proves that the whole number/moment commutant, not just individual charge-zero
words, is exactly the bilinear algebra already Hamiltonian-reduced in MesonReduction. -/
namespace AdS4CFT3.MesonWeylInvariant
noncomputable section
open MesonReduction MesonShiftTrace
open scoped BigOperators

inductive W | q1 | p1 | q2 | p2 deriving DecidableEq
open W

def gen : W→Op Plane | q1=>q₁ | p1=>p₁ | q2=>q₂ | p2=>p₂
def charge : W→ℤ | q1=>1 | q2=>1 | p1=> -1 | p2=> -1
def bracket : W→W→ℝ
  | p1,q1=>1 | p2,q2=>1 | q1,p1=> -1 | q2,p2=> -1 | _,_=>0

def wop (w : List W) := (w.map gen).prod
def wt (w : List W) := (w.map charge).sum
def weyl := Algebra.adjoin ℝ (Set.range gen)

theorem letter_comm (a b : W) :
    gen a*gen b-gen b*gen a=algebraMap ℝ (Op Plane) (bracket a b) := by
  cases a <;> cases b <;> apply LinearMap.ext <;> intro u <;> funext v <;> rcases v with ⟨x,y⟩
  all_goals simp [gen,bracket,MesonReduction.q₁,MesonReduction.q₂,MesonReduction.p₁,
    MesonReduction.p₂,weighted,Module.End.mul_apply,Algebra.algebraMap_eq_smul_one] <;> ring

theorem opposite_of_bracket {a b : W} (h : bracket a b≠0) : charge a+charge b=0 := by
  cases a <;> cases b <;> norm_num [bracket,charge] at *

theorem gen_mem (i : Option Letter) : neutralGen i∈neutral := (nGen i).property

theorem diag_pairs : q₁*p₁∈neutral ∧ q₂*p₂∈neutral := by
  have h1 : q₁*p₁=(1/2:ℝ) • (mu-1+sch Letter.h) := by
    apply LinearMap.ext;intro u;funext v;rcases v with ⟨s,t⟩
    simp [ordered_mu,D_action,H_action,Module.End.mul_apply,MesonReduction.q₁,
      MesonReduction.p₁,weighted];ring
  have h2 : q₂*p₂=(1/2:ℝ) • (mu-1-sch Letter.h) := by
    apply LinearMap.ext;intro u;funext v;rcases v with ⟨s,t⟩
    simp [ordered_mu,D_action,H_action,Module.End.mul_apply,MesonReduction.q₂,
      MesonReduction.p₂,weighted];ring
  rw [h1,h2]
  have hm : mu-1∈neutral := neutral.sub_mem (gen_mem none) neutral.one_mem
  exact ⟨neutral.smul_mem (neutral.add_mem hm (gen_mem (some Letter.h))) _,
    neutral.smul_mem (neutral.sub_mem hm (gen_mem (some Letter.h))) _⟩

theorem neutral_flip {a b : W} (hm : gen a*gen b∈neutral) : gen b*gen a∈neutral := by
  have hs:=eq_add_of_sub_eq (letter_comm b a)
  rw [hs];exact neutral.add_mem (neutral.algebraMap_mem _) hm

theorem neutral_pair {a b : W} (hc : charge a+charge b=0) : gen a*gen b∈neutral := by
  have v1 : gen q1*gen p1∈neutral:=diag_pairs.1
  have v2 : gen q2*gen p2∈neutral:=diag_pairs.2
  have v3 : gen q1*gen p2∈neutral:=gen_mem (some Letter.e)
  have v4 : gen q2*gen p1∈neutral:=gen_mem (some Letter.f)
  cases a <;> cases b <;> norm_num [charge] at hc
  all_goals first | assumption | apply neutral_flip;assumption

@[simp] theorem wop_append (a b : List W) : wop (a++b)=wop a*wop b := by simp [wop]
@[simp] theorem wop_cons (a : W) (b : List W) : wop (a::b)=gen a*wop b := rfl
@[simp] theorem wt_append (a b : List W) : wt (a++b)=wt a+wt b := by simp [wt]
@[simp] theorem wt_cons (a : W) (b : List W) : wt (a::b)=charge a+wt b := rfl
theorem wt_perm {v w : List W} (h : v.Perm w) : wt v=wt w := (h.map charge).sum_eq

theorem central_swap (pre tail : List W) (a b : W) :
    wop (pre++a::b::tail)-wop (pre++b::a::tail)=bracket a b • wop (pre++tail) := by
  simp only [wop_append,wop_cons]
  rw [←mul_sub,←mul_assoc (gen a),←mul_assoc (gen b),←sub_mul,letter_comm,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,mul_smul_comm]

def Shorter (n : ℕ) := ∀ w : List W, w.length<n → wt w=0 → wop w∈neutral

theorem swap_mem {n : ℕ} (ih : Shorter n) (pre tail : List W) (a b : W)
    (hlen : (pre++a::b::tail).length=n) (hwt : wt (pre++a::b::tail)=0) :
    wop (pre++a::b::tail)∈neutral ↔ wop (pre++b::a::tail)∈neutral := by
  have ds : wop (pre++a::b::tail)-wop (pre++b::a::tail)∈neutral := by
    rw [central_swap];by_cases h : bracket a b=0
    · simp [h]
    · have hc:=opposite_of_bracket h
      have hl : (pre++tail).length<n := by simp only [List.length_append,List.length_cons] at *;omega
      have hw : wt (pre++tail)=0 := by simp only [wt_append,wt_cons] at *;omega
      exact neutral.smul_mem (ih _ hl hw) _
  constructor
  · intro hx;simpa only [sub_sub_cancel] using neutral.sub_mem hx ds
  · intro hy;simpa only [sub_add_cancel] using neutral.add_mem ds hy

theorem perm_mem {n : ℕ} (ih : Shorter n) {u v : List W} (hv : u.Perm v) (pre : List W)
    (hlen : (pre++u).length=n) (hwt : wt (pre++u)=0) :
    wop (pre++u)∈neutral ↔ wop (pre++v)∈neutral := by
  induction hv generalizing pre with
  | nil => rfl
  | cons a hab hi =>
    simpa using hi (pre++[a]) (by simpa using hlen) (by simpa [-wt_append] using hwt)
  | swap a b tail => exact swap_mem ih pre tail _ _ hlen hwt
  | trans huv hvw h1 h2 =>
    apply (h1 pre hlen hwt).trans
    exact h2 pre (by simpa only [List.length_append,←huv.length_eq] using hlen)
      (by simpa only [wt_append,←wt_perm huv] using hwt)

theorem opposite_exists {a : W} {w : List W} (hw : wt (a::w)=0) :
    ∃ b∈w,charge b+charge a=0 := by
  by_contra! hn
  have sign (z : W) : charge z=1 ∨ charge z= -1 := by cases z <;> decide
  have hall : ∀b∈w, charge b=charge a := by
    intro b hb;have h:=hn b hb;rcases sign a with h₁|h₁ <;> rcases sign b with h₂|h₂ <;> omega
  have scalar (v : List W) (hv : ∀b∈v,charge b=charge a) :
      wt v=(v.length:ℤ)*charge a := by
    induction v with
    | nil => simp [wt]
    | cons x v ih =>
      rw [wt_cons,hv x (by simp),ih (fun b hb=>hv b (by simp [hb]))]
      simp;ring
  rw [wt_cons,scalar w hall] at hw
  rcases sign a with h|h <;> rw [h] at hw <;> omega

/-- Every neutral Weyl word is generated by Schwinger bilinears, including unsorted words;
permuting letters costs precisely the already-controlled shorter scalar contractions. -/
theorem balanced_mem (w : List W) (hw : wt w=0) : wop w∈neutral := by
  generalize hn : w.length=n
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    cases w with
    | nil => exact neutral.one_mem
    | cons a w =>
      obtain ⟨b,hb,hab⟩:=opposite_exists hw
      have pp := (List.perm_cons_erase hb).cons a
      have ht:=wt_perm pp
      have rem : wt (w.erase b)=0 := by simp only [wt_cons] at ht hw;omega
      have short : Shorter n := fun z hz h0 => ih z.length hz z h0 rfl
      have p := perm_mem short pp [] (by simpa using hn) (by simpa using hw)
      apply (by simpa using p : wop (a::w)∈neutral ↔ wop (a::b::w.erase b)∈neutral).2
      have q := short _ (by have hh:=pp.length_eq;simp only [List.length_cons] at hn hh;omega) rem
      simpa only [wop_cons,mul_assoc] using neutral.mul_mem (neutral_pair (by omega : charge a+charge b=0)) q

def total (v : Plane) : ℝ := v.1+v.2
def advance : W→Plane→Plane
  | q1,(s,t)=>(s-1,t) | p1,(s,t)=>(s+1,t) | q2,(s,t)=>(s,t-1) | p2,(s,t)=>(s,t+1)
def amplitude : W→Plane→ℝ
  | q1,_=>1 | p1,(s,_)=>s+1 | q2,(_,t)=>t | p2,_=>1

theorem letter_action (i : W) (u : Plane→ℝ) (v : Plane) :
    gen i u v=amplitude i v*u (advance i v) := by cases i <;> cases v <;> rfl

def walk : List W→Plane→Plane
  | [],v=>v | a::w,v=>walk w (advance a v)
def amp : List W→Plane→ℝ
  | [],_=>1 | a::w,v=>amplitude a v*amp w (advance a v)

theorem word_action (w : List W) (u : Plane→ℝ) (v : Plane) :
    wop w u v=amp w v*u (walk w v) := by
  induction w generalizing v with
  | nil => change u v=1*u v;rw [one_mul]
  | cons a w ih =>
    rw [wop_cons];change gen a (wop w u) v=_
    rw [letter_action,ih];simp [amp,walk,mul_assoc]

theorem advance_charge (i : W) (v : Plane) :
    total (advance i v)=total v-(charge i:ℝ) := by
  cases i <;> rcases v with ⟨s,t⟩ <;> norm_num [total,advance,charge] <;> ring
theorem walk_charge (w : List W) (v : Plane) :
    total (walk w v)=total v-(wt w:ℝ) := by
  induction w generalizing v with
  | nil => simp [walk,wt]
  | cons a w ih => rw [walk,ih,advance_charge,wt_cons,Int.cast_add];ring

def filterAt (r : ℝ) : Op Plane := weighted (fun v=>if total v=r then 1 else 0) id
def projectOp (A : Op Plane) : Op Plane where
  toFun u v:=A (filterAt (total v) u) v
  map_add' u v:=by funext t;change A (filterAt (total t) (u+v)) t=_;rw [map_add,map_add];rfl
  map_smul' r u:=by funext t;change A (filterAt (total t) (r • u)) t=_;rw [map_smul,map_smul];rfl
def chargeProject : Op Plane →ₗ[ℝ] Op Plane where
  toFun:=projectOp
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

theorem project_word (w : List W) : chargeProject (wop w)=if wt w=0 then wop w else 0 := by
  by_cases hh : wt w=0
  · rw [if_pos hh]
    apply LinearMap.ext;intro u;funext v
    change wop w (filterAt (total v) u) v=wop w u v
    rw [word_action,word_action];simp [filterAt,weighted,walk_charge,hh]
  · rw [if_neg hh]
    apply LinearMap.ext;intro u;funext v
    change wop w (filterAt (total v) u) v=0
    have h' : (wt w:ℝ)≠0 := by exact_mod_cast hh
    rw [word_action];simp [filterAt,weighted,walk_charge,h']

theorem mu_value (f : Plane→ℝ) (v : Plane) : mu f v=(total v+1)*f v := by
  rcases v with ⟨s,t⟩;rw [ordered_mu];simp [D_action,total];ring

/-- No continuity, integral-kernel, or Hilbert-space spectral theorem is assumed: every
function vanishing on the chosen moment slice is pointwise divisible by the moment difference. -/
theorem split_slice (r : ℝ) (f : Plane→ℝ) :
    ∃ g : Plane→ℝ, f=filterAt r f+(mu g-(r+1) • g) := by
  let g : Plane→ℝ := fun v => f v/(total v-r)
  refine ⟨g,?_⟩;funext v
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mu_value]
  change f v=(if total v=r then 1 else 0)*f v+((total v+1)*g v-(r+1)*g v)
  by_cases hv : total v=r
  · simp [hv]
  · rw [if_neg hv,zero_mul,zero_add];dsimp [g];field_simp [sub_ne_zero.mpr hv] <;> ring

theorem project_of_commute {A : Op Plane} (h : Commute mu A) : chargeProject A = A := by
  apply LinearMap.ext;intro f;funext v
  change A (filterAt (total v) f) v=A f v
  obtain ⟨g,hg⟩:=split_slice (total v) f
  have hc : A (mu g)=mu (A g) := (LinearMap.congr_fun h.eq g).symm
  have eq:=congrArg (fun u : Plane→ℝ => A u v) hg
  change A f v=A (filterAt (total v) f+(mu g-(total v+1) • g)) v at eq
  rw [map_add,map_sub,map_smul,hc] at eq
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mu_value,sub_self,add_zero] at eq
  exact eq.symm


theorem closure_as_words {A : Op Plane} (h : A∈Submonoid.closure (Set.range gen)) :
    ∃ w : List W,wop w=A := by
  induction h using Submonoid.closure_induction with
  | mem a ha => obtain ⟨i,rfl⟩:=ha;exact ⟨[i],by simp [wop]⟩
  | one => exact ⟨[],rfl⟩
  | mul a b _ _ ha hb => obtain ⟨v,rfl⟩:=ha;obtain ⟨w,rfl⟩:=hb;exact ⟨v++w,wop_append _ _⟩

theorem projected_neutral {A : Op Plane} (hw : A∈weyl) : chargeProject A∈neutral := by
  change A∈(Algebra.adjoin ℝ (Set.range gen)).toSubmodule at hw
  rw [Algebra.adjoin_eq_span] at hw
  induction hw using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w,rfl⟩:=closure_as_words ha
    rw [project_word];split_ifs with h
    · exact balanced_mem w h
    · exact neutral.zero_mem
  | zero => rw [map_zero];exact neutral.zero_mem
  | add x y _ _ hx hy => rw [map_add];exact neutral.add_mem hx hy
  | smul r x _ hx => rw [map_smul];exact neutral.smul_mem hx r

theorem neutral_in_weyl : neutral≤weyl := by
  have memb (i : W) : gen i∈weyl := Algebra.subset_adjoin ⟨i,rfl⟩
  have n1:=weyl.mul_mem (memb q1) (memb p1)
  have n2:=weyl.mul_mem (memb q2) (memb p2)
  apply Algebra.adjoin_le;rintro o ⟨i,rfl⟩
  cases i with
  | none => change mu∈weyl;rw [ordered_mu];exact weyl.add_mem (weyl.add_mem n1 n2) weyl.one_mem
  | some i => cases i with
    | h => exact weyl.sub_mem n1 n2
    | e => exact weyl.mul_mem (memb q1) (memb p2)
    | f => exact weyl.mul_mem (memb q2) (memb p1)

theorem neutral_commutes {A : Op Plane} (h : A∈neutral) : Commute mu A := by
  induction h using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨i,rfl⟩:=ha;cases i with
    | none => exact Commute.refl _
    | some i => exact gauge_neutral i
  | algebraMap r => exact (Algebra.commutes r mu).symm
  | add a b _ _ ha hb => exact ha.add_right hb
  | mul a b _ _ ha hb => exact ha.mul_right hb

/-- Full gauge invariance inside the Weyl algebra, not an assumption that invariant
bilinears generate. Equivalent to zero charge for the infinitesimal number operator. -/
theorem full_gauge_iff (A : Op Plane) : A∈neutral ↔ A∈weyl ∧ Commute mu A := by
  constructor
  · intro h;exact ⟨neutral_in_weyl h,neutral_commutes h⟩
  · rintro ⟨hw,hc⟩;rw [←project_of_commute hc];exact projected_neutral hw

def invariant := weyl ⊓ Subalgebra.centralizer ℝ ({mu}:Set (Op Plane))

theorem invariant_eq : invariant=neutral := by
  ext x
  change (x∈weyl ∧ x∈Subalgebra.centralizer ℝ ({mu}:Set (Op Plane))) ↔ x∈neutral
  rw [full_gauge_iff,Subalgebra.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff,forall_eq]
  rfl

def neutralIso : neutral ≃ₐ[ℝ] invariant := Subalgebra.equivOfEq _ _ invariant_eq.symm

/-- Impose the symmetrically ordered gauge moment on the *full* invariant algebra. -/
def GaugeRule (l : ℝ) (a b : invariant) : Prop :=
  a.val=mu ∧ b.val=algebraMap ℝ (Op Plane) l

abbrev FullReduction (l : ℝ) := RingQuot (GaugeRule l)
theorem rule_iff (l : ℝ) (a b : neutral) :
    MomentRule l a b ↔ a=nGen none ∧ b=algebraMap ℝ neutral l := by
  constructor
  · intro h;cases h;exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩;exact MomentRule.constraint

theorem transport_rule (l : ℝ) :
    (fun a b : invariant => MomentRule l (neutralIso.symm a) (neutralIso.symm b))=GaugeRule l := by
  funext a b;apply propext;rw [rule_iff]
  constructor
  · rintro ⟨ha,hb⟩;exact ⟨congrArg Subtype.val ha,congrArg Subtype.val hb⟩
  · rintro ⟨ha,hb⟩;exact ⟨Subtype.ext ha,Subtype.ext hb⟩

/-- The literal full invariant Weyl Hamiltonian reduction is the fixed-Casimir algebra,
for arbitrary real moment level. At l=0 the Casimir is −1, matching the interacting
protected sector; the isomorphism is a theorem about the microscopic oscillator algebra. -/
def full_reduction (l : ℝ) : MesonPBW.Universal l ≃ₐ[ℝ] FullReduction l := by
  have eq := (schwingerEquiv l).trans (RingQuot.algEquivQuotAlgEquiv neutralIso (MomentRule l))
  change MesonPBW.Universal l ≃ₐ[ℝ] RingQuot (fun a b : invariant =>
    MomentRule l (neutralIso.symm a) (neutralIso.symm b)) at eq
  rw [transport_rule] at eq;exact eq

end
end AdS4CFT3.MesonWeylInvariant
#print axioms AdS4CFT3.MesonWeylInvariant.balanced_mem
#print axioms AdS4CFT3.MesonWeylInvariant.full_gauge_iff
#print axioms AdS4CFT3.MesonWeylInvariant.full_reduction

