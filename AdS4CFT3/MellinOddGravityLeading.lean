import AdS4CFT3.MellinOddGravityLeadingNorm
/-! # Complete analytic leading-twist Einstein tower at odd KK charge

With p=2b+3, the [0040] spin-J weighted long-primary coefficient is
(-1)^(b+3) 16 2^p p² (J+1/2)_(b+1)/(J+1)_(b+1) for every even J.
Every odd spin vanishes. The absolute projector conclusion follows
directly from the two true nonlocal angular contours; interpreting it as
the OPE uses only the named standard leading collinear block expansion.
For p=3, for example, this is -576(2J+1)/(J+1), not a fitted spin law. -/
namespace AdS4CFT3.MellinOddGravityLeading
open Finset MellinOddGravityLeadingNorm MellinOddGravityJets MellinOddGravityBlock
open MellinOddGravityCollinear (kernel triangle inverse_inner)
open MellinOddGravityThresholdU (anti inv)
open MellinOddGravityJetQ (aQ Q R)
noncomputable section
def project (b l:ℕ):ℝ:=∑n∈range (l+1),(anti (aQ b) l n:ℝ)*(src b 0 n).re
theorem normalized (b l:ℕ):project b l=MellinOddKKThreshold.W b*MellinOddGravityThreshold.G b*(inv (aQ b) (Q b 0) l:ℝ):=by
  unfold project inv;push_cast;rw [mul_sum];apply sum_congr rfl;intro n hn
  rw [MellinOddGravityJetNorm.normalized,Complex.ofReal_re];ring
theorem even (b l:ℕ):project b (2*l)=(head b 0 (2*l):ℝ)*(C b (2*l):ℝ):=by
  have v:=MellinOddGravityCollinear.projected b (2*l)
  have sg:(-1:ℚ)^(2*l)=1:=by rw [pow_mul];norm_num
  rw [sg] at v;norm_num at v
  rw [normalized,v,←zero_head,←absolute]
  have q:=congrArg (fun x:ℚ=>(x:ℝ)) (heads b (2*l));push_cast at q ⊢
  linear_combination -MellinOddGravityThreshold.G b*q
theorem odd (b l:ℕ):project b (2*l+1)=0:=by
  have v:=MellinOddGravityCollinear.projected b (2*l+1)
  rw [pow_succ,pow_mul] at v;norm_num at v;rw [normalized,v];simp
def Collinear (b:ℕ)(g:ℕ→ℝ):Prop:=∀n,(src b 0 n).re=
  ∑i∈range (n+1),((head b 0 i:ℝ)*g i)*(kernel (aQ b) i n:ℝ)
theorem extraction (b:ℕ)(g:ℕ→ℝ)(E:Collinear b g)(l:ℕ):project b l=(head b 0 l:ℝ)*g l:=by
  have h:1≤aQ b:=by unfold aQ;linarith [Nat.cast_nonneg (α:=ℚ) b]
  unfold project;unfold Collinear at E;simp only [E,mul_sum]
  rw [triangle (fun n k=>(anti (aQ b) l n:ℝ)*(((head b 0 k:ℝ)*g k)*(kernel (aQ b) k n:ℝ)))]
  have e (k:ℕ)(hk:k∈range (l+1)):(∑i∈range (l-k+1),(anti (aQ b) l (k+i):ℝ)*
      (((head b 0 k:ℝ)*g k)*(kernel (aQ b) k (k+i):ℝ)))=if k=l then (head b 0 l:ℝ)*g l else 0:=by
    have le:k≤l:=by have :=mem_range.mp hk;omega
    have q:=inverse_inner h k (l-k);rw [Nat.add_sub_of_le le] at q
    have v:(∑i∈range (l-k+1),(anti (aQ b) l (k+i):ℝ)*(kernel (aQ b) k (k+i):ℝ))=if l-k=0 then 1 else 0:=by
      have z:=congrArg (fun x:ℚ=>(x:ℝ)) q
      split_ifs at q z ⊢ <;> push_cast at z <;> exact z
    calc _=((head b 0 k:ℝ)*g k)*∑i∈range (l-k+1),(anti (aQ b) l (k+i):ℝ)*(kernel (aQ b) k (k+i):ℝ):=by
           rw [mul_sum];apply sum_congr rfl;intro i hi;ring
         _=_:=by rw [v];by_cases kl:k=l <;>simp [kl,show l-k=0 ↔ k=l by omega]
  rw [sum_congr rfl e];simp
theorem all_spins (b:ℕ)(g:ℕ→ℝ)(E:Collinear b g)(l:ℕ):
    g (2*l)=(C b (2*l):ℝ) ∧ g (2*l+1)=0:=by
  constructor
  · apply mul_left_cancel₀ (head_pos b 0 (2*l)).ne'
    rw [←extraction b g E,even]
  · have h:=odd b l;rw [extraction b g E] at h
    exact (mul_eq_zero.mp h).resolve_left (head_pos b 0 _).ne'
#print axioms even
#print axioms all_spins
end
end AdS4CFT3.MellinOddGravityLeading
