import AdS4CFT3.M2DunklFiniteCubicExchange
/-! # Three colored coordinate insertions with two genuine momenta
For arbitrary Weyl-covariant colored polynomials Aᵢ,Bᵢ,Cᵢ, the
ordered operator Σ Aᵢ Dᵢ Bᵢ Dᵢ Cᵢ decomposes on symmetric
polynomials into its vacuum polynomial, second-derivative row and
a reindexed first-derivative row. The vacuum is merely a test
polynomial. No physical expectation-value functional is used. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}
abbrev ColorWave (N:ℕ):=Fin N→Wave N
def ColorCovariant (A:ColorWave N):Prop:=∀i j,exchange i j (A i)=A j
def colorProduct (A B:ColorWave N):ColorWave N:=fun i=>A i*B i

theorem product_covariant {A B:ColorWave N}(a:ColorCovariant A)(b:ColorCovariant B):
    ColorCovariant (colorProduct A B):=fun i j=>by simp only [colorProduct,map_mul,a i j,b i j]

theorem derivative_exchanged_input (i j:Fin N)(P:Wave N):
    delta i j (exchange i j P)= -delta i j P:=by
  by_cases e:i=j
  · subst j;simp [delta,divided]
  · apply mul_left_cancel₀ (separation_ne e)
    change separation i j*divided i j (exchange i j P)=separation i j*(-divided i j P)
    rw [divisible_identity,swap_twice,mul_neg,divisible_identity];ring

theorem transposed_color_derivative {A:ColorWave N}(a:ColorCovariant A)(i j:Fin N):
    delta j i (A j)=delta i j (A i):=by
  rw [delta_neg_on_reverse i j,←a i j,derivative_exchanged_input,neg_neg]

theorem full_multiplication_contact (c:ℂ)(i:Fin N)(H P:Wave N):
    D c i (H*P)=H*D c i P+pderiv i H*P-
      C c*∑j:Fin N,delta i j H*exchange i j P:=by
  simp only [action_at,pderiv_mul,delta_twisted_product,Finset.sum_add_distrib,←Finset.mul_sum];ring

theorem invariant_on_right (c:ℂ)(i:Fin N)(H P:Wave N)(s:P.IsSymmetric):
    D c i (H*P)=H*D c i P+D c i H*P:=by
  rw [mul_comm H P,invariant_multiplier c i P H s,acts_on_invariants c i P s];ring

def orderedSecond (c:ℂ)(A B Cc:ColorWave N)(P:Wave N):Wave N:=
  ∑i:Fin N,A i*D c i (B i*D c i (Cc i*P))
def orderConstant (c:ℂ)(A B Cc:ColorWave N):Wave N:=∑i:Fin N,A i*D c i (B i*D c i (Cc i))
def gradientCoefficient (c:ℂ)(A B K:ColorWave N)(i:Fin N):Wave N:=
  A i*(pderiv i (B i*K i)+B i*D c i (K i))-C c*∑j:Fin N,A j*delta i j (B i*K i)

theorem constant_is_value (c:ℂ)(A B K:ColorWave N):orderConstant c A B K=orderedSecond c A B K 1:=by
  simp [orderConstant,orderedSecond]

theorem original_color_word (c:ℂ)(A B K:ColorWave N)(i:Fin N)(P:Wave N)(s:P.IsSymmetric):
    A i*D c i (B i*D c i (K i*P))=
      (A i*D c i (B i*D c i (K i)))*P+
      (A i*B i*K i)*D c i (D c i P)+
      (A i*(pderiv i (B i*K i)+B i*D c i (K i)))*D c i P-
      C c*A i*(∑j:Fin N,delta i j (B i*K i)*D c j P):=by
  rw [invariant_on_right c i (K i) P s,mul_add,map_add,←mul_assoc (B i),←mul_assoc (B i),
    full_multiplication_contact c i (B i*K i) (D c i P),invariant_on_right c i (B i*D c i (K i)) P s]
  simp only [exchange_on_gradient c _ _ P s];ring

theorem reindex_exchange_current (A J v:ColorWave N)(cov:ColorCovariant J):
    (∑i:Fin N,A i*(∑j:Fin N,delta i j (J i)*v j))=
      ∑i:Fin N,(∑j:Fin N,A j*delta i j (J i))*v i:=by
  simp only [Finset.mul_sum,Finset.sum_mul]
  calc
    _=∑i:Fin N,∑j:Fin N,A j*(delta j i (J j)*v i):=Finset.sum_comm
    _=_:=by
      apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
      rw [transposed_color_derivative cov];ring

theorem full_ordered_action (c:ℂ)(A B K:ColorWave N)(b:ColorCovariant B)(k:ColorCovariant K)
    (P:Wave N)(s:P.IsSymmetric):
    orderedSecond c A B K P=
      orderConstant c A B K*P+(∑i:Fin N,(A i*B i*K i)*D c i (D c i P))+
        ∑i:Fin N,gradientCoefficient c A B K i*D c i P:=by
  have reindex:=reindex_exchange_current A (colorProduct B K) (fun i=>D c i P) (product_covariant b k)
  change (∑i:Fin N,A i*(∑j:Fin N,delta i j (B i*K i)*D c j P))=
    ∑i:Fin N,(∑j:Fin N,A j*delta i j (B i*K i))*D c i P at reindex
  simp only [orderedSecond,original_color_word c A B K _ P s,gradientCoefficient,sub_mul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,mul_assoc (C c),←Finset.sum_mul,←Finset.mul_sum,
    orderConstant]
  rw [reindex];ring

#print axioms full_ordered_action
end AdS4CFT3.M2DunklFinite
