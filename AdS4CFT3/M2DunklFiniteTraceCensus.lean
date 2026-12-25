import AdS4CFT3.M2DunklFinitePolarizedMoments
/-! # Cut-position sums controlling the M2 nonlinear trace hierarchy
The actual two-momentum words are indexed by 0≤k≤q≤n. Elementary
triangular sums and the precise threshold tails are recorded over ℂ,
so they can directly multiply quantum trace coefficients. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite.TraceCensus
open Finset

def cuts (n:ℕ)(f:ℕ→ℕ→ℂ):ℂ:=∑q∈range (n+1),∑k∈range (q+1),f q k

theorem tail_shift {A:Type*}[AddCommMonoid A](a l:ℕ)(f:ℕ→A):
    (∑k∈range (a+l),if a≤k then f k else 0)=∑k∈range l,f (a+k):=by
  rw [Finset.sum_range_add]
  have first:(∑k∈range a,if a≤k then f k else 0)=0:=by
    apply Finset.sum_eq_zero;intro k h;exact if_neg (by have e:=mem_range.mp h;omega)
  rw [first,zero_add];apply Finset.sum_congr rfl;intro i _;rw [if_pos (by omega)]

theorem tail_sub (a l:ℕ)(f:ℕ→ℂ):
    (∑k∈range (a+l),if a≤k then f k else 0)=
      (∑k∈range (a+l),f k)-∑k∈range a,f k:=by
  rw [tail_shift,Finset.sum_range_add];ring

theorem sum_linear (m:ℕ): (∑i∈range (m+1),(i:ℂ))=(m:ℂ)*(m+1)/2:=by
  induction m with
  | zero=>norm_num
  | succ m ih=>rw [Finset.sum_range_succ,ih];push_cast;ring

theorem sum_pairs (m:ℕ):
    (∑i∈range (m+1),(i:ℂ)*(i-1))=(m:ℂ)*(m+1)*(m-1)/3:=by
  induction m with
  | zero=>norm_num
  | succ m ih=>rw [Finset.sum_range_succ,ih];push_cast;ring

theorem cubic_rise (m:ℕ):
    (∑i∈range (m+1),(i:ℂ)*(i+1)/2)=(m:ℂ)*(m+1)*(m+2)/6:=by
  induction m with
  | zero=>norm_num
  | succ m ih=>rw [Finset.sum_range_succ,ih];push_cast;ring

theorem inner_triangle (m:ℕ):cuts m (fun _ k=>(k:ℂ))=(m:ℂ)*(m+1)*(m+2)/6:=by
  simp only [cuts,sum_linear,cubic_rise]

theorem first_single (m:ℕ):
    cuts m (fun q k=>(k:ℂ)*((q:ℂ)-1))=(m:ℂ)*(m-1)*(m+1)*(m+2)/8:=by
  simp only [cuts,←Finset.sum_mul,sum_linear]
  induction m with
  | zero=>norm_num
  | succ m ih=>rw [Finset.sum_range_succ,ih];push_cast;ring

theorem second_single (m:ℕ):
    cuts m (fun _ k=>(k:ℂ)*((k:ℂ)-1)/2)=(m:ℂ)*(m-1)*(m+1)*(m+2)/24:=by
  simp only [cuts,←Finset.sum_div,sum_pairs]
  induction m with
  | zero=>norm_num
  | succ m ih=>rw [Finset.sum_range_succ];push_cast;linear_combination ih

def risingThree (s:ℕ):ℂ:=((s:ℂ)+1)*(s+2)*(s+3)

theorem outer_double_tail (s t:ℕ):
    cuts (s+t+2) (fun q k=>if s+2≤q then (k:ℂ) else 0)=
      (((s+t+2:ℕ):ℂ)*(s+t+3)*(s+t+4)-risingThree s)/6:=by
  have a(q:ℕ):(∑k∈range (q+1),if s+2≤q then (k:ℂ) else 0)=
      if s+2≤q then (q:ℂ)*(q+1)/2 else 0:=by
    by_cases h:s+2≤q <;>simp [h,sum_linear]
  rw [cuts];simp only [a]
  rw [show s+t+2+1=(s+2)+(t+1) by omega,tail_sub,
    show (s+2)+(t+1)=(s+t+2)+1 by omega,cubic_rise,show s+2=(s+1)+1 by omega,cubic_rise]
  unfold risingThree;push_cast;ring

theorem count_above (s q:ℕ)(v:ℂ):
    (∑k∈range (q+1),if s<k then v else 0)=
      if s+1≤q then ((q-s:ℕ):ℂ)*v else 0:=by
  by_cases h:s+1≤q
  · rw [if_pos h,show q+1=(s+1)+(q-s) by omega]
    have e(k:ℕ):s<k ↔ s+1≤k:=by omega
    simp only [e,tail_shift,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  · rw [if_neg h];apply Finset.sum_eq_zero;intro k km
    exact if_neg (by have g:=mem_range.mp km;omega)

theorem inner_double_tail (s t:ℕ):
    cuts (s+t+2) (fun q k=>if s<k then ((q:ℂ)-1-s) else 0)=risingThree t/3:=by
  simp only [cuts,count_above]
  rw [show s+t+2+1=(s+1)+(t+2) by omega,tail_shift]
  have row(i:ℕ):(((s+1+i-s:ℕ):ℂ)*(((s+1+i:ℕ):ℂ)-1-s))=
      ((i+1:ℕ):ℂ)*(((i+1:ℕ):ℂ)-1):=by rw [show s+1+i-s=i+1 by omega];push_cast;ring
  simp only [row]
  have h:=sum_pairs (t+2)
  rw [show t+2+1=(t+2)+1 by rfl,Finset.sum_range_succ' (fun i=>(i:ℂ)*(i-1)) (t+2)] at h
  simp only [Nat.cast_zero,zero_mul,add_zero] at h
  rw [h];unfold risingThree;push_cast;ring

theorem triple_count (s t u:ℕ):
    cuts (s+t+u+2) (fun q k=>if s+t+2≤q then (if t<k then (1:ℂ) else 0) else 0)=
      ((u:ℂ)+1)*((s:ℂ)+2+(u:ℂ)/2):=by
  have a(q:ℕ):(∑k∈range (q+1),if s+t+2≤q then (if t<k then (1:ℂ) else 0) else 0)=
      if s+t+2≤q then ((q-t:ℕ):ℂ) else 0:=by
    by_cases h:s+t+2≤q
    · simp only [if_pos h,count_above,if_pos (show t+1≤q by omega),mul_one]
    · simp [h]
  simp only [cuts,a]
  rw [show s+t+u+2+1=(s+t+2)+(u+1) by omega,tail_shift]
  have e(i:ℕ):(((s+t+2+i-t:ℕ):ℂ))=(s:ℂ)+2+i:=by
    rw [show s+t+2+i-t=s+2+i by omega];push_cast;ring
  simp only [e,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,sum_linear]
  push_cast;ring

#print axioms first_single
#print axioms outer_double_tail
#print axioms triple_count
end AdS4CFT3.M2DunklFinite.TraceCensus
