import AdS4CFT3.MellinOddKKFiniteChargeIdentity
/-!
# Pole-multiplicity certificates for the rational charge line

At a fixed angular/radial cell all primitive denominators of the
Barnes source and Mack projections split into rational affine factors.
Tracking a multiset of pole locations allows least common denominators
in sums *before* expanding any polynomial coefficients. Degree and
regularity certificates below have meaning on the whole real-ordered
rational charge ray; no assumption about a fitted numerator is used.
The accumulated maximum pole retains even removable exceptional charges.
-/
namespace AdS4CFT3.MellinChargeFactoredPoles
open Polynomial Multiset
abbrev Roots:=Multiset ℚ

def on (r:Roots) (p:ℚ):ℚ:=(r.map (fun s=>p-s)).prod
noncomputable def factors (r:Roots):ℚ[X]:=(r.map (fun s=>X-C s)).prod

@[simp] theorem on_zero (p:ℚ):on 0 p=1:=rfl
@[simp] theorem on_add (s t:Roots) (p:ℚ):on (s+t) p=on s p*on t p:=by simp [on]
@[simp] theorem on_single (r p:ℚ):on {r} p=p-r:=by simp [on]
@[simp] theorem evaluate (s:Roots) (p:ℚ):(factors s).eval p=on s p:=by
  induction s using Multiset.induction with
  | empty=>simp [factors,on]
  | cons s t ih=>simpa [factors,on] using congrArg (fun x=>(p-s)*x) ih

theorem degree (s:Roots):(factors s).natDegree≤s.card := by
  induction s using Multiset.induction with
  | empty=>simp [factors]
  | cons s t ih=>
    rw [show factors (s::ₘt)=(X-C s)*factors t by simp [factors]]
    rw [Multiset.card_cons]
    exact natDegree_mul_le.trans ((Nat.add_le_add (natDegree_X_sub_C_le s) ih).trans_eq (add_comm ..))

/-- Initial lower endpoint 1 is the physical odd-KK continuation threshold. -/
def last (s:Roots):ℚ:=s.fold max 1

@[simp] theorem last_cons (a:ℚ) (s:Roots):last (a::ₘs)=max a (last s) := Multiset.fold_cons_left max ..

theorem one_le_last (s:Roots):1≤last s:=by
  induction s using Multiset.induction with
  | empty=>exact le_rfl
  | cons t s ih=>rw [last_cons];exact ih.trans (le_max_right ..)

theorem pole_le {z:ℚ} {s:Roots} (hz:z∈s):z≤last s := by
  induction s using Multiset.induction with
  | empty=>simp at hz
  | cons a s ih=>
    rw [last_cons]
    rcases Multiset.mem_cons.mp hz with rfl|h
    · exact le_max_left ..
    · exact (ih h).trans (le_max_right ..)

theorem no_zero {s:Roots} {p:ℚ} (h:last s<p):on s p≠0:=by
  unfold on
  apply Multiset.prod_ne_zero
  intro hz
  obtain ⟨r,hr,e⟩:=Multiset.mem_map.mp hz
  exact (sub_ne_zero.mpr (ne_of_gt ((pole_le hr).trans_lt h))) e

theorem lcm_left (s t:Roots) (p:ℚ):on s p*on (s⊔t-s) p=on (s⊔t) p := by
  rw [←on_add,add_comm,tsub_add_cancel_of_le le_sup_left]

theorem lcm_right (s t:Roots) (p:ℚ):on t p*on (s⊔t-t) p=on (s⊔t) p := by
  rw [←on_add,add_comm,tsub_add_cancel_of_le le_sup_right]

theorem balance (s t:Roots) (p:ℚ):on s p*on (t-s) p=on t p*on (s-t) p := by
  rw [←on_add,←on_add];congr 1
  apply Multiset.ext.mpr;intro r
  simp only [Multiset.count_add,Multiset.count_sub];omega

/-- Represents a numerical unit times products of known linear factors
(or their inverses), without polynomial Euclidean division. -/
structure Mono where
  unit : ℚ
  zeros : Roots
  poles : Roots
deriving Inhabited

def Mono.at (m:Mono) (p:ℚ):ℚ:=m.unit*on m.zeros p/on m.poles p
def Mono.const (c:ℚ):Mono:=⟨c,0,0⟩
def Mono.line (a b:ℚ):Mono:=if a=0 then .const b else ⟨a,{-b/a},0⟩
def Mono.mul (m n:Mono):Mono:=⟨m.unit*n.unit,m.zeros+n.zeros,m.poles+n.poles⟩
def Mono.inv (m:Mono):Mono:=⟨m.unit⁻¹,m.poles,m.zeros⟩
def Mono.pow (m:Mono):ℕ→Mono|0=>.const 1|n+1=>(m.pow n).mul m

@[simp] theorem Mono.const_at (c p:ℚ):(Mono.const c).at p=c:=by simp [Mono.at,Mono.const]
@[simp] theorem Mono.line_at (a b p:ℚ):(Mono.line a b).at p=a*p+b:=by
  unfold Mono.line;split_ifs with h
  · simp [h]
  · simp only [Mono.at,on_single,on_zero,div_one];field_simp [h];ring
@[simp] theorem Mono.mul_at (m n:Mono) (p:ℚ):(m.mul n).at p=m.at p*n.at p:=by
  simp only [Mono.at,Mono.mul,on_add,div_eq_mul_inv,mul_inv_rev];ring
@[simp] theorem Mono.inv_at (m:Mono) (p:ℚ):m.inv.at p=(m.at p)⁻¹:=by
  simp only [Mono.at,Mono.inv,div_eq_mul_inv,mul_inv_rev,inv_inv];ring
@[simp] theorem Mono.pow_at (m:Mono) (k:ℕ) (p:ℚ):(m.pow k).at p=(m.at p)^k:=by
  induction k with
  | zero=>simp [Mono.pow]
  | succ k ih=>simp [Mono.pow,ih,pow_succ]

/-- Generic meromorphic charge value and an existential *proved*
polynomial numerator. Only the pole multiset, cap and threshold are
needed when checking a row by exact interpolation. -/
structure Sheet where
  den : Roots
  cap : ℕ
  threshold : ℚ
  value : ℚ→ℚ
  witness : ∃P:ℚ[X],P.natDegree≤cap ∧ ∀p,threshold<p→P.eval p=value p*on den p

def scalar (c:ℚ):Sheet where
  den:=0
  cap:=0
  threshold:=1
  value:=fun _=>c
  witness:=⟨C c,by simp,by simp⟩

def Sheet.plus (a b:Sheet):Sheet where
  den:=a.den⊔b.den
  cap:=max (a.cap+((a.den⊔b.den)-a.den).card) (b.cap+((a.den⊔b.den)-b.den).card)
  threshold:=max a.threshold b.threshold
  value:=fun x=>a.value x+b.value x
  witness:=by
    obtain ⟨f,hf,ef⟩:=a.witness
    obtain ⟨g,hg,eg⟩:=b.witness
    refine ⟨f*factors ((a.den⊔b.den)-a.den)+g*factors ((a.den⊔b.den)-b.den),?_,?_⟩
    · exact (natDegree_add_le ..).trans (max_le_max
        (natDegree_mul_le.trans (Nat.add_le_add hf (degree _)))
        (natDegree_mul_le.trans (Nat.add_le_add hg (degree _))))
    · intro p hp
      rw [eval_add,eval_mul,eval_mul,evaluate,evaluate,ef p ((le_max_left ..).trans_lt hp),
        eg p ((le_max_right ..).trans_lt hp),mul_assoc,mul_assoc,add_mul]
      rw [lcm_left a.den b.den p,lcm_right a.den b.den p]

/-- Cancel all *known* numerator factors against the old denominator
before assigning the new degree budget. Unknown polynomial cancellations
are not needed for soundness. -/
def Sheet.weight (s:Sheet) (m:Mono):Sheet where
  den:=(s.den+m.poles)-m.zeros
  cap:=s.cap+(m.zeros-(s.den+m.poles)).card
  threshold:=max s.threshold (last m.poles)
  value:=fun p=>s.value p*m.at p
  witness:=by
    obtain ⟨f,hf,ef⟩:=s.witness
    refine ⟨C m.unit*f*factors (m.zeros-(s.den+m.poles)),?_,?_⟩
    · apply natDegree_mul_le.trans
      exact Nat.add_le_add ((natDegree_C_mul_le ..).trans hf) (degree _)
    · intro p hp
      rw [eval_mul,eval_mul,eval_C,evaluate,ef p ((le_max_left ..).trans_lt hp)]
      have n:=no_zero ((le_max_right ..).trans_lt hp)
      have e:=balance (s.den+m.poles) m.zeros p
      rw [on_add] at e
      unfold Mono.at
      field_simp [n]
      linear_combination m.unit*s.value p*e

def pure (m:Mono):Sheet:=(scalar 1).weight m
@[simp] theorem pure_val (m:Mono) (p:ℚ):(pure m).value p=m.at p:=by simp [pure,Sheet.weight,scalar]
@[simp] theorem weight_val (s:Sheet) (m:Mono) (p:ℚ):(s.weight m).value p=s.value p*m.at p:=rfl
@[simp] theorem plus_val (a b:Sheet) (p:ℚ):(a.plus b).value p=a.value p+b.value p:=rfl

end AdS4CFT3.MellinChargeFactoredPoles
