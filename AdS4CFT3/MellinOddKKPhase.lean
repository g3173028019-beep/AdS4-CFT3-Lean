import AdS4CFT3.MellinOddKKR4
import AdS4CFT3.MellinKKPhaseDictionary
/-! # Unorbifolded odd-charge angular phase space from finite OPE data

At odd twist t=2m+3 the relevant Bernstein shell N=t+1 is even.
Its center and the nearest pair have zero multiplicity, and its first
physical charge is p=3, not p=2. We prove the finite folding and its
limit without interpolation of physical OPE data across the parity gap. -/
namespace AdS4CFT3.MellinOddKKPhase
open Filter Real Finset MellinOddKKR4 MellinKKPhaseFold MellinKKPhaseBernstein
open scoped Topology unitInterval
noncomputable section
def nO (m:ℕ):ℕ:=2*m+4
def xO (m b:ℕ):ℝ:=(2*(b:ℝ)+4)/(nO m:ℝ)
def sumO (m:ℕ)(f:C(ℝ,ℝ)):ℝ:=∑b∈range (m+1),(rate m b:ℝ)*f (xO m b)
def massO (m:ℕ):ℝ:=(MellinEvenKKConvolution.closed 3 (nO m):ℚ)/2
theorem pair (m:ℕ)(f:C(ℝ,ℝ)):
    (∑i∈range (nO m+1),row (nO m) i f)=2*sumO m f:=by
  have center:row (nO m) (m+2) f=0:=by
    unfold row;rw [show nO m-(m+2)=m+2 by unfold nO;omega];simp [p]
  have mid:row (nO m) (m+1) f=0:=by
    unfold row;rw [show nO m-(m+1)=m+3 by unfold nO;omega]
    push_cast;unfold p;ring
  have r:(∑i∈range (m+2),row (nO m) (m+2+1+i) f)=∑i∈range (m+2),row (nO m) i f:=by
    rw [←sum_range_reflect (f:=fun i=>row (nO m) i f) (m+2)]
    apply sum_congr rfl;intro i hi;have h:=mem_range.mp hi
    rw [show m+2+1+i=nO m-(m+2-1-i) by unfold nO;omega,reflect _ _ (by unfold nO;omega)]
  have lo:(∑i∈range (m+1),row (nO m) i f)=sumO m f:=by
    rw [←sum_range_reflect (f:=fun i=>row (nO m) i f) (m+1)]
    apply sum_congr rfl;intro b hb;have h:b≤m:=by have :=mem_range.mp hb;omega
    have e:nO m-(m-b)=m+b+4:=by unfold nO;omega
    simp only [Nat.add_sub_cancel,row,e,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub h]
    rw [show (m:ℝ)-b-(m+b+4)= -(2*(b:ℝ)+4) by ring,abs_neg,abs_of_nonneg (by positivity)]
    unfold rate MellinEvenKKConvolution.P xO p;push_cast;ring
  rw [show nO m+1=(m+2+1)+(m+2) by unfold nO;omega,sum_range_add,sum_range_succ,center,r,
    sum_range_succ,mid,add_zero,add_zero,lo];ring
def combo (n:ℕ)(f:C(ℝ,ℝ)):ℝ:=
    discrete n (obs 6 f)-5/(n:ℝ)^2*discrete n (obs 4 f)+4/(n:ℝ)^4*discrete n (obs 2 f)
theorem size_bias (n:ℕ)(nz:0<n)(f:C(ℝ,ℝ)):
    (Z n*(n:ℝ)^6)*combo n f=∑i∈range (n+1),row n i f:=by
  have term (i:Fin (n+1)):let d:ℝ:=(i.val:ℝ)-(n-i.val:ℕ);
      (Z n*(n:ℝ)^6)*(MellinKKPhaseBernstein.P n i*obs 6 f (bernstein.z i)-
        5/(n:ℝ)^2*(MellinKKPhaseBernstein.P n i*obs 4 f (bernstein.z i))+
        4/(n:ℝ)^4*(MellinKKPhaseBernstein.P n i*obs 2 f (bernstein.z i)))=row n i f:=by
    dsimp only
    have hn:0<(n:ℝ):=by exact_mod_cast nz
    have hi:i.val≤n:=i.is_le
    have diff:|2*((bernstein.z i:ℝ))-1|=|(i.val:ℝ)-(n-i.val:ℕ)|/n:=by
      unfold bernstein.z;dsimp only
      rw [←abs_of_pos hn,←abs_div];rw [abs_of_pos hn,Nat.cast_sub hi]
      congr 1;field_simp [hn.ne'];ring
    have pabs (u:ℝ):|u|^6-5*|u|^4+4*|u|^2=p u:=by
      rw [show |u|^6=(|u|^2)^3 by ring,show |u|^4=(|u|^2)^2 by ring,sq_abs];unfold p;ring
    change (Z n*(n:ℝ)^6)*(MellinKKPhaseBernstein.P n i*(|2*(bernstein.z i:ℝ)-1|^6*f _)-_+_)=row n i f
    simp only [obs,ContinuousMap.coe_mk,Function.comp_apply,diff,Z,MellinKKPhaseBernstein.P,row]
    change _= _*p _*f _
    rw [←pabs];field_simp [hn.ne',show (n:ℝ)+1≠0 by positivity,show (n:ℝ)+2≠0 by positivity] <;>ring
  rw [←Fin.sum_univ_eq_sum_range];unfold combo discrete
  rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib,mul_sum]
  apply sum_congr rfl;intro i _;exact term i

theorem constant (n:ℕ):(∑i∈range (n+1),row n i 1)=(MellinEvenKKConvolution.closed 3 n:ℚ):=by
  have e:=congrArg (fun a:ℚ=>(a:ℝ)) (MellinEvenKKConvolution.exact_sum n 3)
  rw [MellinEvenKKConvolution.M,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
  push_cast at e;rw [←e];apply sum_congr rfl;intro i _
  unfold row p MellinEvenKKConvolution.P;simp only [ContinuousMap.one_apply,mul_one];push_cast;ring
theorem normalized (m:ℕ):sumO m 1=massO m:=by
  have h:=constant (nO m);rw [pair] at h;unfold massO;linarith
theorem positive (m:ℕ):0<massO m:=by
  unfold massO MellinEvenKKConvolution.closed nO;push_cast
  have h:0<2*(m:ℝ)+4-2:=by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have h':0<2*(m:ℝ)+4-1:=by linarith [Nat.cast_nonneg (α:=ℝ) m]
  positivity
theorem limit_combo (f:C(ℝ,ℝ)):Tendsto (fun n=>combo n f) atTop (𝓝 (8/π*integ (obs 6 f))):=by
  have inv:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have a:Tendsto (fun n:ℕ=>5/(n:ℝ)^2) atTop (𝓝 0):=by simpa [div_eq_mul_inv,inv_pow] using (tendsto_const_nhds (x:=(5:ℝ))).mul (inv.pow 2)
  have b:Tendsto (fun n:ℕ=>4/(n:ℝ)^4) atTop (𝓝 0):=by simpa [div_eq_mul_inv,inv_pow] using (tendsto_const_nhds (x:=(4:ℝ))).mul (inv.pow 4)
  simpa only [combo,zero_mul,sub_zero,add_zero] using (((weak (obs 6 f)).sub (a.mul (weak (obs 4 f)))).add (b.mul (weak (obs 2 f))))
theorem average (f:C(ℝ,ℝ)):Tendsto (fun m=>sumO m f/massO m) atTop
    (𝓝 (MellinKKPhaseDictionary.sphere f)):=by
  have grow:Tendsto nO atTop atTop:=by
    refine tendsto_atTop.2 (fun j=>?_);filter_upwards [eventually_ge_atTop j] with m h;unfold nO;omega
  have eq (m:ℕ):sumO m f/massO m=combo (nO m) f/combo (nO m) 1:=by
    have a:=size_bias (nO m) (by unfold nO;omega) f;rw [pair] at a
    have b:=size_bias (nO m) (by unfold nO;omega) 1;rw [pair,normalized] at b
    have z:combo (nO m) 1≠0:=by intro hz;rw [hz,mul_zero] at b;nlinarith [positive m]
    have e:Z (nO m)*(nO m:ℝ)^6≠0:=by unfold Z nO;positivity
    field_simp [z,(positive m).ne']
    apply mul_left_cancel₀ (a:=Z (nO m)*(nO m:ℝ)^6) e
    linear_combination sumO m f*b - massO m*a
  have mass1:MellinKKPhaseDictionary.sphere (1:C(ℝ,ℝ))=1:=by
    unfold MellinKKPhaseDictionary.sphere
    rw [div_eq_iff MellinKKPhaseDictionary.mass_pos.ne',one_mul];unfold MellinKKPhaseSphere.mass;simp
  have e (g:C(ℝ,ℝ)):8/π*integ (obs 6 g)=(5/64)*MellinKKPhaseDictionary.sphere g:=by
    rw [MellinKKPhaseLimit.change_var,MellinKKPhaseDictionary.density_eq];unfold MellinKKPhaseLimit.law;ring
  simp only [eq];have h:=((limit_combo f).comp grow).div ((limit_combo 1).comp grow)
    (by rw [e,mass1];norm_num)
  rw [e,e,mass1,show (5/64:ℝ)*MellinKKPhaseDictionary.sphere f/(5/64*1)=MellinKKPhaseDictionary.sphere f by ring] at h;exact h
#print axioms average
end
end AdS4CFT3.MellinOddKKPhase
