import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-! # Strict signed work for the paired transverse action with unit phases

The two real physical antipodal chiral pairs contribute
complex slopes g₀,g₁ and unit phases p₀,p₁. After the true
relative-coordinate diagonal rescaling of the lifted
Fourier blocks the cross-node rows use p and conjugate p
in opposite directions. Signed node work is exactly the
sum of the strictly dissipative weighted squares
  Σ (-Im g_a) |p_a w_U-w_L|².
A full kernel must eliminate every such actual edge
difference, and nonzero Chern--Simons level then kills
the remaining components. No lower eigenvalue bound or
large-rank determinant estimate is inferred.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.TwistedEnergy
open Complex Finset
variable {N:ℕ}

abbrev Vec (N:ℕ):Type:=(Fin N⊕Fin N)→ℂ
abbrev PairSlopes (N:ℕ):Type:=Fin 2→Fin N→Fin N→ℂ

def action (k:ℕ)(g:PairSlopes N)(p:Fin 2→ℂ)(w:Vec N):Vec N:=
  Sum.elim
    (fun i=>(k:ℂ)*w (.inl i)+∑j:Fin N,∑a:Fin 2,g a i j*(p a*w (.inr j)-w (.inl i)))
    (fun j=>(k:ℂ)*w (.inr j)+∑i:Fin N,∑a:Fin 2,g a i j*(w (.inr j)-conj (p a)*w (.inl i)))

def energy (g:PairSlopes N)(p:Fin 2→ℂ)(w:Vec N):ℝ:=
  ∑i:Fin N,∑j:Fin N,∑a:Fin 2,(-(g a i j).im)*‖p a*w (.inr j)-w (.inl i)‖^2

theorem unit_pair_work (x y g p:ℂ)(P:‖p‖=1):
    (conj x*(g*(p*y-x))).im-(conj y*(g*(y-conj p*x))).im=
      -g.im*‖p*y-x‖^2:=by
  have W:conj p*p=1:=by
    rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,P,one_pow,Complex.ofReal_one]
  have E:y-conj p*x=conj p*(p*y-x):=by
    rw [mul_sub,←mul_assoc,W,one_mul]
  rw [E]
  have H:conj x*(g*(p*y-x))-conj y*(g*(conj p*(p*y-x)))=
      -g*(Complex.normSq (p*y-x):ℂ):=by
    rw [Complex.normSq_eq_conj_mul_self,map_sub,map_mul]
    ring
  rw [←Complex.sub_im,H,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,
    Complex.neg_im,Complex.normSq_eq_norm_sq]

theorem level_work (k:ℕ)(x:ℂ):(conj x*((k:ℂ)*x)).im=0:=by
  rw [show conj x*((k:ℂ)*x)=((k:ℝ):ℂ)*(conj x*x) by push_cast;ring,
    ←Complex.normSq_eq_conj_mul_self,←Complex.ofReal_mul,Complex.ofReal_im]

theorem actual_twisted_signed_work (k:ℕ)(g:PairSlopes N)(p:Fin 2→ℂ)(w:Vec N)
    (P:∀a,‖p a‖=1):
    energy g p w=
      (∑i:Fin N,(conj (w (.inl i))*action k g p w (.inl i)).im)-
      ∑j:Fin N,(conj (w (.inr j))*action k g p w (.inr j)).im:=by
  simp_rw [energy,←unit_pair_work _ _ _ _ (P _),sum_sub_distrib]
  rw [sum_comm (f:=fun i j=>∑a:Fin 2,
    (conj (w (.inr j))*(g a i j*(w (.inr j)-conj (p a)*w (.inl i)))).im)]
  simp only [action,Sum.elim_inl,Sum.elim_inr,mul_add,Complex.add_im,
    Finset.mul_sum,Complex.im_sum,level_work,zero_add]

theorem actual_twisted_kernel_trivial {k:ℕ}(hk:0<k)(g:PairSlopes N)(p:Fin 2→ℂ)
    (P:∀a,‖p a‖=1)(D:∀i j a,0< -(g a i j).im)(w:Vec N)
    (K:action k g p w=0):w=0:=by
  have E:energy g p w=0:=by rw [actual_twisted_signed_work k g p w P,K];simp
  let G(i j:Fin N)(a:Fin 2):ℝ:=(-(g a i j).im)*‖p a*w (.inr j)-w (.inl i)‖^2
  have P0(i j:Fin N)(a:Fin 2):0≤G i j a:=mul_nonneg (D i j a).le (sq_nonneg _)
  have W(i j:Fin N)(a:Fin 2):p a*w (.inr j)=w (.inl i):=by
    have A:G i j a≤∑b:Fin 2,G i j b:=single_le_sum (fun b _=>P0 i j b) (mem_univ a)
    have B:(∑b:Fin 2,G i j b)≤∑v:Fin N,∑b:Fin 2,G i v b:=
      single_le_sum (fun v _=>sum_nonneg (fun b _=>P0 i v b)) (mem_univ j)
    have C:(∑v:Fin N,∑b:Fin 2,G i v b)≤energy g p w:=
      single_le_sum (fun u _=>sum_nonneg (fun v _=>sum_nonneg (fun b _=>P0 u v b))) (mem_univ i)
    have Z:G i j a=0:=le_antisymm ((A.trans (B.trans C)).trans_eq E) (P0 i j a)
    change (-(g a i j).im)*‖p a*w (.inr j)-w (.inl i)‖^2=0 at Z
    have A:‖p a*w (.inr j)-w (.inl i)‖^2=0:=(mul_eq_zero.mp Z).resolve_left (D i j a).ne'
    rw [pow_two] at A
    exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp A))
  have Q(i j:Fin N)(a:Fin 2):w (.inr j)=conj (p a)*w (.inl i):=by
    rw [←W i j a,←mul_assoc,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,P,one_pow,Complex.ofReal_one,one_mul]
  have kn:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  funext t
  cases t with
  | inl i=>
    have H:=congrFun K (.inl i)
    change (k:ℂ)*w (.inl i)+∑j:Fin N,∑a:Fin 2,g a i j*(p a*w (.inr j)-w (.inl i))=0 at H
    have Z(j:Fin N)(a:Fin 2):p a*w (.inr j)-w (.inl i)=0:=sub_eq_zero.mpr (W i j a)
    simp only [Z,mul_zero,sum_const_zero,add_zero] at H
    exact (mul_eq_zero.mp H).resolve_left kn
  | inr j=>
    have H:=congrFun K (.inr j)
    change (k:ℂ)*w (.inr j)+∑i:Fin N,∑a:Fin 2,g a i j*(w (.inr j)-conj (p a)*w (.inl i))=0 at H
    have Z(i:Fin N)(a:Fin 2):w (.inr j)-conj (p a)*w (.inl i)=0:=sub_eq_zero.mpr (Q i j a)
    simp only [Z,mul_zero,sum_const_zero,add_zero] at H
    exact (mul_eq_zero.mp H).resolve_left kn

end AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.TwistedEnergy
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.TwistedEnergy.actual_twisted_kernel_trivial
