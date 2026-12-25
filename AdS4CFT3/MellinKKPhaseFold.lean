import AdS4CFT3.MellinKKPhaseBernstein
/-! # Finite KK weights as size-biased Bernstein averages

The map to the unit interval is q=(p+1)/(τ+1). At finite twist it is
essential to keep the central factorial x²(x²−1)(x²−4), rather than
retaining its sixth power in the finite sum. -/
namespace AdS4CFT3.MellinKKPhaseFold
open Finset Real Filter MellinEvenKKConvolution MellinKKPhaseBernstein
open scoped Topology unitInterval
noncomputable section
def N (m:ℕ):ℕ:=2*m+3
def Z (n:ℕ):ℝ:=((n:ℝ)+1)*(n+2)/8
def w (m b:ℕ):ℝ:=(MellinEvenKKConvolution.measure m b:ℝ)
def q (m b:ℕ):ℝ:=(2*(b:ℝ)+3)/(N m:ℝ)
def physical (m:ℕ)(f:C(ℝ,ℝ)):ℝ:=(∑b∈range (m+1),w m b*f (q m b))/(weight m:ℝ)
def obs (r:ℕ)(f:C(ℝ,ℝ)):C(I,ℝ):=⟨fun x=>|2*(x:ℝ)-1|^r*f |2*(x:ℝ)-1|,by fun_prop⟩
def p (x:ℝ):ℝ:=x^2*(x^2-1)*(x^2-4)
def row (n i:ℕ)(f:C(ℝ,ℝ)):ℝ:=let d:ℝ:=(i:ℝ)-(n-i:ℕ);
  (H i:ℝ)*(H (n-i):ℝ)*p d*f (|d|/n)
theorem reflect (n i:ℕ)(hi:i≤n)(f:C(ℝ,ℝ)):row n (n-i) f=row n i f:=by
  unfold row;dsimp only;rw [Nat.sub_sub_self hi,abs_sub_comm]
  unfold p;ring
theorem paired (m:ℕ)(f:C(ℝ,ℝ)):
    (∑i∈range (N m+1),row (N m) i f)=2*(∑b∈range (m+1),w m b*f (q m b)):=by
  have split: (∑i∈range (N m+1),row (N m) i f)=2*(∑i∈range (m+2),row (N m) i f):=by
    rw [show N m+1=(m+2)+(m+2) by unfold N;omega,sum_range_add]
    have r:(∑i∈range (m+2),row (N m) (m+2+i) f)=∑i∈range (m+2),row (N m) i f:=by
      rw [←sum_range_reflect (f:=fun i=>row (N m) i f) (m+2)]
      apply sum_congr rfl;intro i hi;have h:=mem_range.mp hi
      rw [show m+2+i=N m-(m+2-1-i) by unfold N;omega,reflect _ _ (by unfold N;omega)]
    rw [r];ring
  have mid:row (N m) (m+1) f=0:=by
    unfold row;rw [show N m-(m+1)=m+2 by unfold N;omega]
    push_cast;unfold p;ring
  have lo:(∑i∈range (m+1),row (N m) i f)=∑b∈range (m+1),w m b*f (q m b):=by
    rw [←sum_range_reflect (f:=fun i=>row (N m) i f) (m+1)]
    apply sum_congr rfl;intro b hb;have h:b≤m:=by have :=mem_range.mp hb;omega
    have e:N m-(m-b)=m+b+3:=by unfold N;omega
    simp only [Nat.add_sub_cancel,mul_comm (w _ _) _,row,e,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub h]
    rw [show (m:ℝ)-b-(m+b+3)= -(2*(b:ℝ)+3) by ring,abs_neg,abs_of_nonneg (by positivity)]
    unfold w MellinEvenKKConvolution.measure MellinEvenKKConvolution.P q p;push_cast;ring
  rw [split,sum_range_succ,mid,add_zero,lo]
def combo (m:ℕ)(f:C(ℝ,ℝ)):ℝ:=
    discrete (N m) (obs 6 f)-5/(N m:ℝ)^2*discrete (N m) (obs 4 f)+4/(N m:ℝ)^4*discrete (N m) (obs 2 f)
def scale (m:ℕ):ℝ:=Z (N m)*(N m:ℝ)^6
theorem exact_bias (m:ℕ)(f:C(ℝ,ℝ)):
    scale m*combo m f=2*(∑b∈range (m+1),w m b*f (q m b)):=by
  have npos:0<(N m:ℝ):=by unfold N;positivity
  have term (i:Fin (N m+1)):let n:=N m;let d:ℝ:=(i.val:ℝ)-(n-i.val:ℕ);
      scale m*(MellinKKPhaseBernstein.P n i*obs 6 f (bernstein.z i)-
        5/(n:ℝ)^2*(MellinKKPhaseBernstein.P n i*obs 4 f (bernstein.z i))+
        4/(n:ℝ)^4*(MellinKKPhaseBernstein.P n i*obs 2 f (bernstein.z i)))=row n i f:=by
    dsimp only
    let n:=N m
    have hn:0<(n:ℝ):=npos
    have hi:i.val≤n:=i.is_le
    have diff:|2*((bernstein.z i:ℝ))-1|=|(i.val:ℝ)-(n-i.val:ℕ)|/n:=by
      unfold bernstein.z;dsimp only
      rw [←abs_of_pos hn,←abs_div];rw [abs_of_pos hn,Nat.cast_sub hi]
      congr 1;field_simp [hn.ne'];ring
    have pabs (u:ℝ):|u|^6-5*|u|^4+4*|u|^2=p u:=by
      rw [show |u|^6=(|u|^2)^3 by ring,show |u|^4=(|u|^2)^2 by ring,sq_abs];unfold p;ring
    change scale m*(MellinKKPhaseBernstein.P n i*(|2*(bernstein.z i:ℝ)-1|^6*f _)-_+_)=row n i f
    simp only [obs,ContinuousMap.coe_mk,Function.comp_apply,diff,scale,Z,MellinKKPhaseBernstein.P,row]
    change _= _*p _*f _
    rw [←pabs];simp only [←show n=N m by rfl];field_simp [hn.ne',show (n:ℝ)+1≠0 by positivity,show (n:ℝ)+2≠0 by positivity] <;>ring
  rw [←paired,←Fin.sum_univ_eq_sum_range];unfold combo discrete
  rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib,mul_sum]
  apply sum_congr rfl;intro i _;exact term i
def factor (m:ℕ):ℝ:=2*(weight m:ℝ)/scale m
theorem ratio (m:ℕ)(f:C(ℝ,ℝ)):physical m f=combo m f/factor m:=by
  unfold physical factor
  have h:=exact_bias m f
  have k:0<scale m:=by unfold scale Z N;positivity
  have w':0<(weight m:ℝ):=by unfold weight;push_cast;positivity
  field_simp [w'.ne',k.ne'];linear_combination -h
theorem format (m:ℕ):let n:ℝ:=N m;
    factor m=5/64*(1-2/n)*(1-1/n)*(1+3/n)*(1+4/n)*(1+5/n):=by
  dsimp only
  unfold factor scale Z N weight;push_cast
  field_simp [show 2*(m:ℝ)+3≠0 by positivity,show 2*(m:ℝ)+3+1≠0 by positivity,
    show 2*(m:ℝ)+3+2≠0 by positivity] <;>ring
#print axioms ratio
end
end AdS4CFT3.MellinKKPhaseFold
