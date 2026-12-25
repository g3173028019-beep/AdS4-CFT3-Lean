import AdS4CFT3.M2DunklFiniteCutTraceExpansion
import AdS4CFT3.M2DunklFiniteCutPadding
/-! # Finite-shell trace weights of an individual physical cut
Write n=m+2 and q=b+k. All derivative-free output traces have total
coordinate degree m. The same ranges for every cut let the finite
averaging over Weyl words commute with the trace census. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}
def singleWeight (c:ℂ)(q k:ℕ):ℂ:=(1+c)^2*k*((q:ℂ)-1)-c*k*((k:ℂ)-1)/2
def pairWeight (s q k:ℕ):ℂ:=(if s+2≤q then (k:ℂ) else 0)+
    (if s<k then ((q:ℂ)-1-s) else 0)
def tripleWeight (s t q k:ℕ):ℂ:=if s+t+2≤q then (if t<k then 1 else 0) else 0

def paddedPairs (m q k:ℕ)(p:ℕ→Wave N):Wave N:=
  ∑s∈range (m+1),C (pairWeight s q k)*p s

theorem shortened_second_cut (m q k:ℕ)(qm:q≤m+2)(kq:k≤q)(p:ℕ→Wave N):
    (∑s∈range (m+1),if s<k then ((q-1-s:ℕ):Wave N)*p s else 0)=
      ∑s∈range k,((q-1-s:ℕ):Wave N)*p s:=by
  rw [←crop_initial (m+1) (m+3) (by omega) (fun s=>if s<k then ((q-1-s:ℕ):Wave N)*p s else 0),
    ←crop_initial k (m+3) (by omega) (fun s=>((q-1-s:ℕ):Wave N)*p s)]
  apply Finset.sum_congr rfl;intro s _
  by_cases h:s<m+1
  · rw [if_pos h]
  · rw [if_neg h,show q-1-s=0 by omega];simp

theorem measured_pair_window (m q k:ℕ)(qm:q≤m+2)(kq:k≤q)(p:ℕ→Wave N):
    paddedPairs m q k p=
      (k:Wave N)*(∑s∈range (q-1),p s)+(∑s∈range k,((q-1-s:ℕ):Wave N)*p s):=by
  have row(s:ℕ):C (pairWeight s q k)*p s=
    (if s<q-1 then (k:Wave N)*p s else 0)+(if s<k then ((q-1-s:ℕ):Wave N)*p s else 0):=by
    rw [pairWeight,map_add,add_mul];congr 1
    · by_cases h:s+2≤q
      · rw [if_pos h,if_pos (show s<q-1 by omega),C_eq_natCast]
      · simp [h,show ¬s<q-1 by omega]
    · by_cases h:s<k
      · have lt:1≤q:=by omega
        have ss:s≤q-1:=by omega
        have ce:((q-1-s:ℕ):ℂ)=(q:ℂ)-1-s:=by rw [Nat.cast_sub ss,Nat.cast_sub lt];norm_num
        rw [if_pos h,←ce,C_eq_natCast,if_pos h]
      · simp [h]
  simp only [paddedPairs,row,Finset.sum_add_distrib,crop_initial _ _ (show q-1≤m+1 by omega),
    ←Finset.mul_sum,shortened_second_cut m q k qm kq p]

def paddedTriples (m q k:ℕ)(f:ℕ→ℕ→Wave N):Wave N:=
  ∑p:Places m,C (tripleWeight (back p) (front p) q k)*f (front p) (back p)

theorem measured_triple_window (m q k:ℕ)(qm:q≤m+2)(kq:k≤q)(f:ℕ→ℕ→Wave N):
    paddedTriples m q k f=∑t∈range k,∑s∈range (q-1-t),f t s:=by
  rw [←crop_two_cuts m q k qm kq f,paddedTriples];apply Finset.sum_congr rfl;intro p _
  unfold tripleWeight;rw [Nat.add_comm (back p) (front p)]
  split_ifs <;>simp

def cutChannels (N:ℕ)(c:ℂ)(m q k:ℕ):Wave N:=
  C (singleWeight c q k)*powerSum N m-C (c*(1+c))*paddedPairs m q k (pairTrace N m)+
    C (c^2)*paddedTriples m q k (tripleTrace N m)

theorem actual_cut_shell (c:ℂ)(m a b k:ℕ)(total:a+b+k=m+2):
    scalarPlacement N c a b k=cutChannels N c m (b+k) k:=by
  rw [cutChannels,measured_pair_window _ _ _ (by omega) (by omega),
    measured_triple_window _ _ _ (by omega) (by omega)]
  cases k with
  | zero=>simp [scalarPlacement,singleWeight]
  | succ r=>
    rw [scalar_cut_in_three_channels,show a+b+r-1=m by omega,
      show b+(r+1)-1=b+r by omega]
    have coeff:(1+c)^2*((r+1:ℕ):ℂ)*((b+r:ℕ):ℂ)-c*((r:ℂ)*(r+1)/2)=
      singleWeight c (b+(r+1)) (r+1):=by unfold singleWeight;push_cast;ring
    rw [coeff]

#print axioms actual_cut_shell
end AdS4CFT3.M2DunklFinite
