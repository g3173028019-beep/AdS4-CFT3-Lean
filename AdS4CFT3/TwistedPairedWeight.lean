import AdS4CFT3.TwistedPairedJacobian
import AdS4CFT3.TwistedWeightExact
/-! # No phase cancellation of genus-three Bethe weights in the paired sector
A generic, unexpanded genus-three localized weight (equal fugacities i and
fluxes −1) is a square of a real amplitude whenever the second gauge tuple
is the conjugate of the first up to ordering. This imposes no Bethe
equation and does not claim that all finite-rank vacua are paired. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Complex Finset
def matterAt {N:ℕ}(z:Point N)(i j:Fin N):ℂ:=(z (high j)-I*z (low i))*(z (low i)-I*z (high j))
def cartanAt {N:ℕ}(z:Point N):ℂ:=∏i:Fin N,(z (low i)*z (high i))^N
def vectorAt {N:ℕ}(z:Point N)(i j:Fin N):ℂ:=if i=j then 1 else
  (1-z (low j)/z (low i))*(1-z (high j)/z (high i))
def handleAt {N:ℕ}(k:ℕ)(z:Point N):ℂ:=(-1:ℂ)^(N^2)*((ordinaryAt k z).det*
    ((∏i:Fin N,∏j:Fin N,matterAt z i j)/(cartanAt z*(∏i:Fin N,∏j:Fin N,vectorAt z i j))))^2
def pairedSum {N:ℕ}(x:Fin N→ℂ)(i j:Fin N):ℂ:=x i^2+(starRingEnd ℂ (x j))^2
def amplitude {N:ℕ}(k:ℕ)(x:Fin N→ℂ):ℂ:=(ordinaryAt k (paired x)).det*
    ((∏i:Fin N,∏j:Fin N,pairedSum x i j)/(cartanAt (paired x)*(∏i:Fin N,∏j:Fin N,vectorAt (paired x) i j)))
theorem chiral_phase {N:ℕ}(x:Fin N→ℂ):
    (∏i,∏j,matterAt (paired x) i j)=(-I)^(N^2)*(∏i,∏j,pairedSum x i j):=by
  have e (i j):matterAt (paired x) i j= -I*pairedSum x i j:=by
    change (starRingEnd ℂ (x j)-I*x i)*(x i-I*starRingEnd ℂ (x j))= -I*(x i^2+_)
    linear_combination (x i*starRingEnd ℂ (x j))*Complex.I_sq
  simp_rw [e,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul,Nat.pow_two]
theorem paired_handle_square {N:ℕ}(k:ℕ)(x:Fin N→ℂ):handleAt k (paired x)=amplitude k x^2:=by
  have ph(m:ℕ):(-1:ℂ)^m*((-I)^m)^2=1:=by
    rw [←pow_mul,Nat.mul_comm m 2,pow_mul,neg_sq,Complex.I_sq,←mul_pow];norm_num
  unfold handleAt amplitude;rw [chiral_phase]
  rw [show ∀ a b c d:ℂ,a*((b*c)/d)=b*(a*(c/d)) by intros;ring,mul_pow,←mul_assoc,ph,one_mul]
theorem paired_amplitude_real {N:ℕ}(k:ℕ)(x:Fin N→ℂ)(hx:∀i,x i≠0):
    starRingEnd ℂ (amplitude k x)=amplitude k x:=by
  have Hm(i j:Fin N):starRingEnd ℂ (pairedSum x i j)=pairedSum x j i:=by
    simp [pairedSum,map_add,map_pow,add_comm]
  have M:starRingEnd ℂ (∏i,∏j,pairedSum x i j)=∏i,∏j,pairedSum x i j:=by
    simp only [map_prod,Hm];rw [Finset.prod_comm]
  have V(i j:Fin N):starRingEnd ℂ (vectorAt (paired x) i j)=vectorAt (paired x) i j:=by
    by_cases h:i=j
    · simp [vectorAt,h]
    · change starRingEnd ℂ (if i=j then 1 else (1-x j/x i)*(1-starRingEnd ℂ (x j)/starRingEnd ℂ (x i)))=_
      simp [h,vectorAt,paired,low,high,map_mul,map_sub,map_div₀,mul_comm]
  have C:starRingEnd ℂ (cartanAt (paired x))=cartanAt (paired x):=by simp [cartanAt,paired,low,high,map_mul,map_pow,map_prod,mul_comm]
  unfold amplitude;rw [map_mul,map_div₀,map_mul,ordinaryAt_real k x hx,M,C];simp only [map_prod,V]
theorem paired_nonnegative {N:ℕ}(k:ℕ)(x:Fin N→ℂ)(hx:∀i,x i≠0):
    handleAt k (paired x)=(‖amplitude k x‖^2:ℝ):=by
  rw [paired_handle_square,pow_two]
  calc
    _=amplitude k x*starRingEnd ℂ (amplitude k x):=by rw [paired_amplitude_real k x hx]
    _=_:=by rw [Complex.ofReal_pow];exact Complex.mul_conj' _
theorem no_cancellation {α:Type*}{N:ℕ}(k:ℕ)(s:Finset α)(x:α→Fin N→ℂ)(hx:∀a∈s,∀i,x a i≠0):
    ‖∑a∈s,handleAt k (paired (x a))‖=∑a∈s,‖handleAt k (paired (x a))‖:=by
  have ep (a)(ha:a∈s):handleAt k (paired (x a))=(‖amplitude k (x a)‖^2:ℝ):=paired_nonnegative k _ (hx a ha)
  rw [sum_congr rfl ep,←Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg (fun a _=>sq_nonneg _))]
  apply sum_congr rfl;intro a ha;rw [ep a ha,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
#print axioms paired_nonnegative
#print axioms no_cancellation
end AdS4CFT3.Twisted.AlgebraicBethe
