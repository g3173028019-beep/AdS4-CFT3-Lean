import AdS4CFT3.M2DunklFiniteCollectiveHamiltonian
import AdS4CFT3.M2DunklFiniteOrderedRadialStates
/-! # Eliminating true radial derivatives in favor of power traces
A labeled monomial derivative is an exact finite convolution with the
symmetric power sums, including the finite-rank self term. Its color
trace with additional monomial factors has a closed single-trace and double-trace
answer; a spectator power trace also contributes its ordinary gradient.
These are the ingredients of the arbitrary-degree cubic scalar. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}

theorem kernel_is_symmetric (x y:Wave N)(m:ℕ):dividedPowers x y m=dividedPowers y x m:=by
  by_cases e:x=y
  · rw [e]
  · apply mul_left_cancel₀ (sub_ne_zero.mpr e)
    have l:=polarized_factor x y m
    have r:=polarized_factor y x m
    linear_combination l+r

theorem all_color_kernel (i:Fin N)(k:ℕ):
    (∑j:Fin N,dividedPowers (X i) (X j) (k+1))=
      ∑t∈range (k+1),powerSum N t*(X i)^(k-t):=by
  have row(j:Fin N):dividedPowers (X i) (X j) (k+1)=
      ∑t∈range (k+1),(X j)^t*(X i)^(k-t):=by rw [kernel_is_symmetric,polarization_series]
  simp only [row,powerSum,Finset.sum_mul];exact Finset.sum_comm

theorem label_power_trace_split (c:ℂ)(i:Fin N)(k:ℕ):
    D c i ((X i)^(k+1))=C ((1+c)*((k+1:ℕ):ℂ))*(X i)^k-
      C c*(∑t∈range (k+1),powerSum N t*(X i)^(k-t)):=by
  rw [action_at,pderiv_pow,pderiv_X_self,mul_one,Nat.add_sub_cancel]
  simp only [remove_power_pole,one_color_deleted,all_color_kernel,equal_endpoint_series,
    map_mul,map_add,map_one,C_eq_natCast];ring

def driftTrace (N:ℕ)(c:ℂ)(a:ℕ):ℕ→Wave N
  | 0=>0
  | k+1=>C ((1+c)*((k+1:ℕ):ℂ))*powerSum N (a+k)-
          C c*(∑t∈range (k+1),powerSum N t*powerSum N (a+(k-t)))

theorem no_constant_gradient (c:ℂ)(i:Fin N):D c i (1:Wave N)=0:=by
  simpa using constant_is_killed c i (1:ℂ)

theorem traced_labeled_drift (c:ℂ)(a k:ℕ):
    (∑i:Fin N,(X i)^a*D c i ((X i)^k))=driftTrace N c a k:=by
  cases k with
  | zero=>simp [no_constant_gradient,driftTrace]
  | succ k=>
    have row(i:Fin N):(X i)^a*D c i ((X i)^(k+1))=
      C ((1+c)*((k+1:ℕ):ℂ))*(X i)^(a+k)-
        C c*∑t∈range (k+1),powerSum N t*(X i)^(a+(k-t)):=by
      rw [label_power_trace_split,mul_sub]
      congr 1
      · rw [pow_add];ring
      · simp only [Finset.mul_sum,pow_add];apply Finset.sum_congr rfl;intro t _;ring
    simp only [row,driftTrace,Finset.sum_sub_distrib,←Finset.mul_sum]
    congr 1
    apply congrArg (fun p:Wave N=>C c*p)
    calc
      _=∑t∈range (k+1),∑i:Fin N,powerSum N t*(X i)^(a+(k-t)):=Finset.sum_comm
      _=_:=by simp only [←Finset.mul_sum,powerSum]

theorem spectator_trace_drift (c:ℂ)(a k t:ℕ):
    (∑i:Fin N,(X i)^a*D c i (powerSum N t*(X i)^k))=
      powerSum N t*driftTrace N c a k+(t:Wave N)*powerSum N (a+k+t-1):=by
  have kernel(i:Fin N):pderiv i (powerSum N t)*(X i)^k*(X i)^a=
      (t:Wave N)*(X i)^(a+k+t-1):=by
    cases t with
    | zero=>rw [number_of_branes,←C_eq_natCast,pderiv_C];simp
    | succ t=>rw [power_gradient,C_eq_natCast,show a+k+(t+1)-1=a+k+t by omega]
              simp only [pow_add];ring
  have row(i:Fin N):(X i)^a*D c i (powerSum N t*(X i)^k)=
      powerSum N t*((X i)^a*D c i ((X i)^k))+(t:Wave N)*(X i)^(a+k+t-1):=by
    rw [invariant_multiplier c i _ _ (powers_are_invariant _),←kernel];ring
  simp only [row,Finset.sum_add_distrib,←Finset.mul_sum,traced_labeled_drift];rfl

#print axioms label_power_trace_split
#print axioms spectator_trace_drift
end AdS4CFT3.M2DunklFinite
