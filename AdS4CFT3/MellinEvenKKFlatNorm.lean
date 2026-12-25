import AdS4CFT3.MellinEvenKKWilsonSum
import AdS4CFT3.MellinD6MixedNormalized
/-! # Cross-external-charge Penedones normalization of the finite-twist sum rule

At fixed homogeneous degree d, the same polarized 11D amplitude must give
the same Gamma-weighted symbol in ACR Eq. (2.27). We compute the exact
even-KK weight relative to p=2 and compare measurable finite differences
at consecutive external charges. This fixes only the highest symbol. -/
namespace AdS4CFT3.MellinEvenKKFlatNorm
open Real Finset MellinD6MixedNormalized MellinD6MixedWard MellinEvenKKTomography
open MellinEvenKKAllShell MellinEvenKKAllBarnes MellinEvenKKWilsonSum
noncomputable section
theorem positive (d p:ℕ)(hp:2≤p):0<pref d p:=by
  have P:(2:ℝ)≤p:=by exact_mod_cast hp
  unfold pref
  exact div_pos (Gamma_pos_of_pos (by linarith)) (mul_pos (by positivity)
    (Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α:=ℝ) d])))
theorem pref_step (d p:ℕ)(hp:2≤p):
    2*(2*(d:ℝ)+p-1)*pref d (p+2)=(p:ℝ)*(p-1)*pref d p:=by
  have P:(2:ℝ)≤p:=by exact_mod_cast hp
  have D:0≤(d:ℝ):=Nat.cast_nonneg d
  let z:ℝ:=(2*(d:ℝ)+p-1)/2
  have hz:0<z:=by unfold z;linarith
  have ga:Gamma ((p:ℝ)+1)=(p:ℝ)*(p-1)*Gamma ((p:ℝ)-1):=by
    rw [Gamma_add_one (by linarith:(p:ℝ)≠0)]
    have e:=Gamma_add_one (by linarith:(p:ℝ)-1≠0)
    rw [show (p:ℝ)-1+1=p by ring] at e
    rw [e];ring
  have pow:(2:ℝ)^(d+(p+2)+3)=2^(d+p+3)*4:=by
    rw [show d+(p+2)+3=(d+p+3)+2 by omega,pow_add];norm_num
  unfold pref
  rw [pow,Nat.cast_add,Nat.cast_ofNat,show (p:ℝ)+2-1=p+1 by ring,ga,
    show (2*(d:ℝ)+((p:ℝ)+2)-1)/2=z+1 by unfold z;ring,Gamma_add_one hz.ne']
  change 2*(2*(d:ℝ)+p-1)*(_/(_*(z*Gamma z)))=(p:ℝ)*(p-1)*(_/(_*Gamma z))
  have t:(2*(d:ℝ)+p-1)=2*z:=by unfold z;ring
  rw [t];field_simp [hz.ne',(Gamma_pos_of_pos hz).ne'] <;>ring
theorem adjacent (d p:ℕ)(hp:2≤p)(x y:ℂ)
    (same:(pref d (p+2):ℂ)*y=(pref d p:ℂ)*x):(p:ℂ)*(p-1)*y=2*(2*(d:ℂ)+p-1)*x:=by
  have w:=congrArg (fun u:ℝ=>(u:ℂ)) (pref_step d p hp)
  push_cast at w
  have q:(pref d p:ℂ)*((p:ℂ)*(p-1)*y-2*(2*(d:ℂ)+p-1)*x)=0:=by
    linear_combination -y*w+2*(2*(d:ℂ)+p-1)*same
  exact sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left (by exact_mod_cast (positive d p hp).ne'))
def ratio (d k:ℕ):ℝ:=4^k*(∏i∈range k,((d:ℝ)+1/2+i))/((2*k).factorial:ℝ)
theorem rbase (d:ℕ):ratio d 0=1:=by simp [ratio]
theorem rstep (d k:ℕ):
    ((2*(k:ℝ)+2)*(2*k+1))*ratio d (k+1)=2*(2*(d:ℝ)+2*k+1)*ratio d k:=by
  unfold ratio
  rw [Finset.prod_range_succ,pow_succ,show 2*(k+1)=(2*k+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ (2*k)]
  push_cast;field_simp <;>ring
theorem closed (d:ℕ)(G:ℕ→ℂ)
    (flat:∀k,(pref d (2*k+2):ℂ)*G k=(pref d 2:ℂ)*G 0)(k:ℕ):G k=(ratio d k:ℂ)*G 0:=by
  induction k with
  | zero=>simp [rbase]
  | succ k ih=>
    have r:2*(k+1)+2=(2*k+2)+2:=by omega
    have z: (pref d ((2*k+2)+2):ℂ)*G (k+1)=(pref d (2*k+2):ℂ)*G k:=by rw [←r,flat,flat]
    have e:=adjacent d (2*k+2) (by omega) (G k) (G (k+1)) z
    push_cast at e;rw [ih] at e
    have b:=congrArg (fun x:ℝ=>(x:ℂ)) (rstep d k);push_cast at b
    have m: ((2*(k:ℂ)+2)*(2*k+1))*(G (k+1)-(ratio d (k+1):ℂ)*G 0)=0:=by
      linear_combination e-G 0*b
    have a:2*(k:ℂ)+2≠0:=by exact_mod_cast (show 2*k+2≠0 by omega)
    have a':2*(k:ℂ)+1≠0:=by exact_mod_cast (show 2*k+1≠0 by omega)
    exact sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_left (mul_ne_zero a a'))
theorem cross_charge {k:ℕ}{M N:Amp}(F:FlatLocal k M)(G:FlatLocal (k+1) N)(C:Contact k M)(E:Contact (k+1) N)
    (same:(pref 7 ((2*k+4)+2):ℂ)*G.g=(pref 7 (2*k+4):ℂ)*F.g)(m l:ℕ):
    (2*(k:ℂ)+4)*(2*k+3)*D₃ (fun i=>rec₄ (k+1) i N) l=
      2*(2*k+17)*D₃ (fun i=>rec₄ k i M) m:=by
  rw [third G E,third F C]
  have w:=adjacent 7 (2*k+4) (by omega) F.g G.g same
  push_cast at w;linear_combination -1024*w
#print axioms closed
#print axioms cross_charge
end
end AdS4CFT3.MellinEvenKKFlatNorm
