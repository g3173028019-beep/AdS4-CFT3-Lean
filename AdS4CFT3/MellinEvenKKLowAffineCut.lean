import AdS4CFT3.MellinEvenKKGravityFrame
import AdS4CFT3.MellinEvenKKGravityData
import AdS4CFT3.MellinEvenKKFullLowCut
/-! # Finite-radius R|D⁶R⁴ + R⁴|R⁴ singlet highest log, through twist eight

The mixed Einstein *numerators* are independently recovered from the
published position-space correlators; the denominator at internal charge
p is its own positive GFFT norm, not the external p=2 norm. The elastic
D⁶R⁴ vertex and all quartic-square contributions are fixed. The only free
arguments are the actual p≥4 OPE-weighted D⁶R⁴ insertions; no individual
mixing eigenvalue, and no uncomputed curvature vertex, is supplied. The
complete even-charge interpretation applies to the k=2 orbifold. -/
namespace AdS4CFT3.MellinEvenKKLowAffineCut
open Finset Real MellinEvenKKCutFrame MellinEvenKKFullLowCut MellinEvenKKR4Physical
open MellinEvenKKGravityFrame MellinEvenKKOPE
noncomputable section
def cD (k:ℝ):ℝ:=(6:ℝ)^(2/3:ℝ)/(π^(10/3:ℝ)*k^(4/3:ℝ))
def unit (k:ℝ):ℝ:=cD k/π^2
theorem sqrp {x:ℝ}(h:0<x)(y:ℝ):(x^y)^2=x^(2*y):=by
  rw [←Real.rpow_natCast,←Real.rpow_mul h.le];norm_num;ring_nf
theorem relative {k:ℝ}(h:0<k):(C₄ k)^2=unit k/81:=by
  unfold C₄ unit cD
  rw [div_pow,mul_pow,mul_pow,sqrp (by norm_num:0<(2:ℝ)),sqrp (by norm_num:0<(3:ℝ)),
    sqrp pi_pos,sqrp h,show (6:ℝ)=2*3 by norm_num,Real.mul_rpow (by norm_num) (by norm_num)]
  have a:(3:ℝ)^(2*(5/3:ℝ))*(3:ℝ)^(2/3:ℝ)=81:=by
    rw [←Real.rpow_add (by norm_num),show 2*(5/3:ℝ)+2/3=4 by norm_num];norm_num
  have b:π^(2*(8/3:ℝ))=π^(10/3:ℝ)*π^2:=by
    rw [←Real.rpow_natCast,←Real.rpow_add pi_pos];congr 1;norm_num
  rw [b,show 2*(1/3:ℝ)=2/3 by norm_num,show 2*(2/3:ℝ)=4/3 by norm_num]
  field_simp [(Real.rpow_pos_of_pos (show 0<(3:ℝ) by norm_num) (2*(5/3:ℝ))).ne',
    (Real.rpow_pos_of_pos pi_pos (10/3:ℝ)).ne',pi_pos.ne',(Real.rpow_pos_of_pos h (4/3:ℝ)).ne']
  rw [show 2*(5/3:ℝ)=2*5/3 by ring] at a
  first | exact a.symm | exact a | nlinarith only [a]
def quartic (m:ℕ):ℚ:=MellinEvenKKR4Sum.factor m*MellinEvenKKConvolution.weight m/(8*81)
def slope (m b i:ℕ):ℚ:=MellinEvenKKGravityData.data b (m-b) i/(4*norm m b (2*i))
def base (m i:ℕ):ℚ:=shift m (2*i)*MellinEvenKKLowCoefficients.data m i/4+
    if i=0 then quartic m else 0
/-- X uses normalized, but *not* divided-by-GFFT, physical insertions. -/
def affine (m i:ℕ)(X:Sector):ℝ:=(base m i:ℝ)+∑q:Fin m,
    (slope m (q.val+1) i:ℝ)*(X (q.val+1) (m-(q.val+1)) i).re
/-- Inputs use the actual position OPE for mixed gravity and the actual
elastic digamma mean times its norm; there is no table of mixed π-units here. -/
structure Einstein (m i:ℕ)(F:Frame m)(A:Op m) where
  mixed:∀q:Fin m,MellinEvenKKGravityDescendants.Matching (q.val+1)
  free:∀q:Fin (m+1),F.free q=GΓ (ch q.val) (ch m) (2*i)
  elastic:π^2*entry F (A (MellinEvenKKCutFrame.phys F 0)) 0=
    F.free 0*(shiftψ (ch m) ((2*i:ℕ):ℂ)).re
  position:∀q:Fin m,π^2*entry F (A (MellinEvenKKCutFrame.phys F 0)) q.succ=
    ((mixed q).G (m-(q.val+1)) i).re
theorem reduced_eq {m i:ℕ}{X:Sector}{F:Frame m}{A:Op m}
    (P:Einstein m i F A)(hm:m<4)(hi:i<2)(k:ℝ)(hk:0<k)
    (E:Expansion 0 MellinEvenKKElastic.logAt)(he:E.w=MellinEvenKKDescendantKinematics.phys)
    (x0:X 0 m i=E.a m i):
    reduced X F A i k (cD k)=unit k*affine m i X:=by
  have pi2:π^2≠0:=pow_ne_zero _ pi_pos.ne'
  have ef:entry F (A (MellinEvenKKCutFrame.phys F 0)) 0=
      F.free 0*(shift m (2*i):ℝ)/π^2:=by
    have r:=P.elastic;rw [einstein] at r;push_cast at r
    apply (eq_div_iff pi2).2;rw [mul_comm];exact r
  have efq (q:Fin m):entry F (A (MellinEvenKKCutFrame.phys F 0)) q.succ=
      (MellinEvenKKGravityData.data (q.val+1) (m-(q.val+1)) i:ℝ)/π^2:=by
    have r:=P.position q
    rw [MellinEvenKKGravityData.derived _ _ _ (P.mixed q) (by omega) (by omega) (by omega)] at r
    apply (eq_div_iff pi2).2;rw [mul_comm];simpa using r
  have normq (q:Fin m):F.free q.succ=(norm m (q.val+1) (2*i):ℝ):=by
    rw [P.free];change GΓ (ch (q.val+1)) (ch m) _=_
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using gfft m (q.val+1) (2*i) (by omega)
  have el : (X 0 m i).re=(MellinEvenKKLowCoefficients.data m i:ℝ):=by
    rw [x0,MellinEvenKKElasticSpectrum.weighted E he m i hm hi];simp
  let S:ℝ:=∑q:Fin m,(slope m (q.val+1) i:ℝ)*(X (q.val+1) (m-(q.val+1)) i).re
  have zero:entry F (A (MellinEvenKKCutFrame.phys F 0)) 0*
      (cD k*(column X 0 (m-0) i).re)/F.free 0/4=
      unit k*((shift m (2*i)*MellinEvenKKLowCoefficients.data m i/4:ℚ):ℝ):=by
    rw [ef];simp only [column,Nat.sub_zero,el];push_cast;unfold unit
    field_simp [pi2,(F.positive 0).ne'] <;>ring
  have other (q:Fin m):
      entry F (A (MellinEvenKKCutFrame.phys F 0)) q.succ*
        (cD k*(column X q.succ.val (m-q.succ.val) i).re)/F.free q.succ/4=
      unit k*((slope m (q.val+1) i:ℝ)*(X (q.val+1) (m-(q.val+1)) i).re):=by
    rw [efq,normq];unfold slope unit column;push_cast;simp only [Fin.val_succ]
    simp only [div_eq_mul_inv,mul_inv_rev];ring
  have mx:mixed X F A i (cD k)=unit k*((shift m (2*i)*MellinEvenKKLowCoefficients.data m i/4:ℚ):ℝ)+unit k*S:=by
    unfold mixed;rw [Fin.sum_univ_succ,add_div];simp only [Fin.val_zero];rw [zero];congr 1
    rw [sum_div];change _=_*(∑q:Fin m,_);rw [mul_sum]
    apply sum_congr rfl;intro q _;exact other q
  unfold reduced affine base;rw [mx,relative hk];push_cast
  by_cases z:i=0 <;> simp [z,quartic,S] <;> ring
theorem physical {m i:ℕ}{X:Sector}{F:Frame m}{A H V:Op m}
    (P:Einstein m i F A)(hm:m<4)(hi:i<2)
    (T:Physical X F H V i 2 (cD 2))(sa:isSym A)(sh:isSym H)(sv:isSym V)(L:ℝ)
    (E:Expansion 0 MellinEvenKKElastic.logAt)(he:E.w=MellinEvenKKDescendantKinematics.phys)
    (x0:X 0 m i=E.a m i):
    full A H V (MellinEvenKKCutFrame.phys F 0) L=L^2*unit 2*affine m i X:=by
  rw [all T A sa sh sv,reduced_eq P hm hi 2 (by norm_num) E he x0];ring
theorem numbers_0_0: base 0 0= 1394606080/3:=by decide +kernel
theorem numbers_0_1: base 0 1= -237699596288/15:=by decide +kernel
theorem numbers_1_0: base 1 0= 142882824519680/11 ∧ slope 1 1 0= 1568:=by decide +kernel
theorem numbers_1_1: base 1 1= -303405079724032/75 ∧ slope 1 1 1= 1144/5:=by decide +kernel
theorem numbers_2_0: base 2 0= 1671193972875198464/195 ∧ slope 2 1 0= 1694 ∧ slope 2 2 0= -16632/5:=by decide +kernel
theorem numbers_2_1: base 2 1= -3400102269943808/17 ∧ slope 2 1 1= 3146/9 ∧ slope 2 2 1= -1144/5:=by decide +kernel
theorem numbers_3_0: base 3 0= 388556021210382598144/323 ∧ slope 3 1 0= 193336/105 ∧ slope 3 2 0= -48048/25 ∧ slope 3 3 0= 151008/35:=by decide +kernel
theorem numbers_3_1: base 3 1= -1298549620682522624000/302841 ∧ slope 3 1 1= 45968/99 ∧ slope 3 2 1= -7072/33 ∧ slope 3 3 1= 3536/21:=by decide +kernel
#print axioms physical
#print axioms numbers_3_1
end
end AdS4CFT3.MellinEvenKKLowAffineCut
