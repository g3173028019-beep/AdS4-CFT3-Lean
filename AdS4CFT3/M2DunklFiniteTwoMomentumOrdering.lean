import AdS4CFT3.M2DunklFiniteReversalCancellation
/-! # Complete Weyl ordering of two momenta among n coordinates
A placement is the pair of outer gap lengths; the middle gap is
determined. Permuting the two distinguished momenta among n identical
coordinates is the uniform average of these placements. Reversal acts
by swapping the outer gaps, so every ordering-dependent term that
contains a derivative of the test state cancels exactly. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}
def colorPower (N n:ℕ):ColorWave N:=fun i=>(X i)^n
theorem power_covariant (n:ℕ):ColorCovariant (colorPower N n):=by
  intro i j;simp only [colorPower,map_pow,reflected_x]

def placed (c:ℂ)(a b k:ℕ)(P:Wave N):Wave N:=
  orderedSecond c (colorPower N a) (colorPower N b) (colorPower N k) P

theorem placed_reverse (c:ℂ)(a b k n:ℕ)(sum:a+b+k=n)(P:Wave N)(sym:P.IsSymmetric):
    placed c a b k P+placed c k b a P=
      (placed c a b k 1+placed c k b a 1)*P+2*kineticDrift c (colorPower N n) P:=by
  have h:=reversal_all_states c (colorPower N a) (colorPower N b) (colorPower N k)
    (power_covariant a) (power_covariant b) (power_covariant k) P sym
  have eq:∀i:Fin N,colorPower N a i*colorPower N b i*colorPower N k i=colorPower N n i:=by
    intro i;simp only [colorPower,←pow_add,sum]
  rw [kinetic_field_congr c eq P,constant_is_value,constant_is_value] at h;exact h

abbrev Places (n:ℕ):= {p:Fin (n+1)×Fin (n+1) // (p.1:ℕ)+(p.2:ℕ)≤n}
def front {n:ℕ}(p:Places n):ℕ:=p.val.1
def back {n:ℕ}(p:Places n):ℕ:=p.val.2
def middle {n:ℕ}(p:Places n):ℕ:=n-front p-back p

theorem fills_all_gaps {n:ℕ}(p:Places n):front p+middle p+back p=n:=by
  have h:=p.2;unfold middle front back;omega

def reversedPlace (n:ℕ):Equiv.Perm (Places n) where
  toFun p:=⟨(p.val.2,p.val.1),by simpa [Nat.add_comm] using p.2⟩
  invFun p:=⟨(p.val.2,p.val.1),by simpa [Nat.add_comm] using p.2⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem reversed_middle {n:ℕ}(p:Places n):middle ((reversedPlace n) p)=middle p:=by
  change n-back p-front p=n-front p-back p;omega

def sumPlacements (c:ℂ)(n:ℕ)(P:Wave N):Wave N:=∑p:Places n,placed c (front p) (middle p) (back p) P
def trueTwoMomentum (c:ℂ)(n:ℕ)(P:Wave N):Wave N:=
  C (Fintype.card (Places n):ℂ)⁻¹*sumPlacements c n P

theorem reversing_sum (c:ℂ)(n:ℕ)(P:Wave N):
    (∑p:Places n,placed c (back p) (middle p) (front p) P)=sumPlacements c n P:=by
  have h:=Equiv.sum_comp (reversedPlace n) (fun p=>placed c (front p) (middle p) (back p) P)
  simpa only [reversed_middle,show ∀p:Places n,front ((reversedPlace n) p)=back p from fun _=>rfl,
    show ∀p:Places n,back ((reversedPlace n) p)=front p from fun _=>rfl,sumPlacements] using h

theorem sum_all_ordering (c:ℂ)(n:ℕ)(P:Wave N)(s:P.IsSymmetric):
    sumPlacements c n P=sumPlacements c n (1:Wave N)*P+
      (Fintype.card (Places n):Wave N)*kineticDrift c (colorPower N n) P:=by
  have eq:=Finset.sum_congr (s₁:=(@univ (Places n) _)) rfl
    fun p _=>placed_reverse c (front p) (middle p) (back p) n (fills_all_gaps p) P s
  simp only [Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,reversing_sum] at eq
  change sumPlacements c n P+sumPlacements c n P=
    (sumPlacements c n 1+sumPlacements c n 1)*P+
      ((Fintype.card (Places n):Wave N)*2)*kineticDrift c (colorPower N n) P at eq
  have z:(2:Wave N)*(sumPlacements c n P-(sumPlacements c n 1*P+
    (Fintype.card (Places n):Wave N)*kineticDrift c (colorPower N n) P))=0:=by linear_combination eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (by norm_num))

theorem places_card_nonzero (n:ℕ):(Fintype.card (Places n):ℂ)≠0:=by
  have h:Nonempty (Places n):=⟨⟨(0,0),by simp⟩⟩
  exact_mod_cast (show Fintype.card (Places n)≠0 from (Fintype.card_pos_iff.mpr h).ne')

theorem normalized_weyl_order (c:ℂ)(n:ℕ)(P:Wave N)(s:P.IsSymmetric):
    trueTwoMomentum c n P=trueTwoMomentum c n (1:Wave N)*P+kineticDrift c (colorPower N n) P:=by
  rw [trueTwoMomentum,sum_all_ordering c n P s,trueTwoMomentum]
  have unit:C (Fintype.card (Places n):ℂ)⁻¹*(Fintype.card (Places n):Wave N)=1:=by
    rw [←C_eq_natCast,←map_mul,inv_mul_cancel₀ (places_card_nonzero n),map_one]
  linear_combination kineticDrift c (colorPower N n) P*unit

#print axioms normalized_weyl_order
end AdS4CFT3.M2DunklFinite
