import AdS4CFT3.MellinBPSAllRadialGauss
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
/-!
# Integrated half-BPS flat residues reduce to the two true vertex factorials

The sum of infinite AdS radial poles is taken *first*. Legendre
duplication then cancels the four quarter-integer Gamma pairs against
the cubic endpoint factors, leaving a common charge-dependent
normalization and an elementary factorial at each coupled vertex.
The positivity statement is for this radial/cubic factor only.
-/
namespace AdS4CFT3.MellinBPSFlatFactorialResidue
open Real
open MellinAllBPSExchangeSupport (Weights transmits low high gap gate)
open MellinAllBPSExchangeResidue (radial ends total)
open MellinAllBPSPhysicalTower (shift centre)
open MellinAllBPSHighEnergyRay (mass)
open MellinBPSRadialGaussMass (gauss)
noncomputable section

def leg (S p:ℝ):ℝ:=
  Gamma ((S-p)/4)*Gamma ((S-p+2)/4)*
    (Gamma ((S+p+2)/4)*Gamma ((S+p+4)/4))

theorem duplicate {S p:ℝ} (left:0<S-p) (right:0<S+p+2):
    leg S p=2^(1-S)*π*Gamma ((S-p)/2)*Gamma ((S+p+2)/2):=by
  have d (v:ℝ) (hv:0<v):
      Gamma (v/4)*Gamma ((v+2)/4)=Gamma (v/2)*2^(1-v/2)*sqrt π:=by
    rw [show (v+2)/4=v/4+1/2 by ring,Gamma_mul_Gamma_add_half_of_pos (by linarith:0<v/4),
      show 2*(v/4)=v/2 by ring]
  unfold leg;rw [d _ left,show S+p+4=(S+p+2)+2 by ring,d _ right]
  have E:(2:ℝ)^(1-(S-p)/2)*(2:ℝ)^(1-(S+p+2)/2)=2^(1-S):=by
    rw [←rpow_add (by norm_num:0<(2:ℝ))];congr 1;ring
  calc
    _ = ((2:ℝ)^(1-(S-p)/2)*2^(1-(S+p+2)/2))*(sqrt π)^2*
        (Gamma ((S-p)/2)*Gamma ((S+p+2)/2)) := by ring
    _ = _ := by rw [E,sq_sqrt pi_pos.le];ring

def common (sumW:ℕ):ℝ:=
  (2:ℝ)^((sumW:ℝ)-2)*Gamma (((sumW:ℝ)-2)/4)/π^2

def vertex (S p:ℕ):ℕ:=((S-p)/2-1).factorial*((S+p)/2).factorial

theorem even_channels {k:Weights} {p:ℕ} (hp:transmits k p) (charge:(total k)%2=0):
    (k.a+k.b-p)%2=0 ∧ (k.c+k.d-p)%2=0:=by
  rcases k with ⟨a,b,c,d⟩
  simp only [transmits,low,high,Nat.dist,Nat.max_def,Nat.min_def] at hp
  simp only [total] at charge;dsimp
  split_ifs at hp <;> omega

theorem vertex_dup {S p:ℕ} (gap':p+2≤S) (ev:(S-p)%2=0):
    leg S p=2^(1-(S:ℝ))*π*(vertex S p:ℝ):=by
  have h:0<(S:ℝ)-p:=by exact sub_pos.mpr (by exact_mod_cast (show p<S by omega))
  rw [duplicate h (by positivity)]
  have D:((S-p)/2-1)+1=(S-p)/2:=by omega
  have H:2*((S-p)/2)=S-p:=by omega
  have T:2*((S+p)/2)=S+p:=by omega
  have Gh:Gamma (((S:ℝ)-p)/2)=(((S-p)/2-1).factorial:ℝ):=by
    rw [show ((S:ℝ)-p)/2=↑(((S-p)/2-1)+1) by
      push_cast;rw [Nat.cast_sub (by omega:1≤(S-p)/2)]
      have Q:=congrArg (fun j:ℕ=>(j:ℝ)) H;push_cast at Q;rw [Nat.cast_sub (by omega)] at Q;linarith,
      Nat.cast_add_one,Gamma_nat_eq_factorial]
  have Gt:Gamma (((S:ℝ)+p+2)/2)=(((S+p)/2).factorial:ℝ):=by
    rw [show ((S:ℝ)+p+2)/2=↑((S+p)/2+1) by
      have Q:=congrArg (fun j:ℕ=>(j:ℝ)) T;push_cast at Q ⊢;linarith,Nat.cast_add_one,Gamma_nat_eq_factorial]
  rw [Gh,Gt];unfold vertex;push_cast;ring

theorem quartet {k:Weights} {p:ℕ} (hp:transmits k p):
    mass k p/ends k p=Gamma (((total k:ℝ)-2)/4)/
      (leg ((k.a:ℝ)+k.b) p*leg ((k.c:ℝ)+k.d) p):=by
  let S:ℝ:=(k.a:ℝ)+k.b;let T:ℝ:=(k.c:ℝ)+k.d
  have P:0<centre p:=by unfold centre;positivity
  have h:=hp.2.1;unfold high at h
  have e (x:ℕ) (hx:p+2≤x):0<((x:ℝ)-p)/4:=by
    have L:(p:ℝ)+2≤x:=by exact_mod_cast hx
    linarith
  have I:0<(S-p)/4:=by simpa only [S,Nat.cast_add] using e (k.a+k.b) (by omega)
  have J:0<(T-p)/4:=by simpa only [T,Nat.cast_add] using e (k.c+k.d) (by omega)
  rw [MellinBPSAllRadialGauss.physical hp]
  unfold gauss radial gate ends gap shift
  simp only [Nat.cast_zero,sub_zero,Nat.factorial_zero,Nat.cast_one,one_mul,add_zero]
  rw [show (k.a:ℝ)+k.b=S from rfl,show (k.c:ℝ)+k.d=T from rfl]
  have B:centre p-(1-(S-p)/4)-(1-(T-p)/4)=((total k:ℝ)-2)/4:=by
    unfold centre S T total;push_cast;ring
  rw [B,show centre p-(1-(S-p)/4)=(S+p+2)/4 by unfold centre;ring,
    show centre p-(1-(T-p)/4)=(T+p+2)/4 by unfold centre;ring]
  unfold leg
  rw [show ((p:ℝ)+3)/2=centre p from rfl]
  simp only [div_eq_mul_inv,mul_inv_rev]
  have G:Gamma (centre p)≠0:=(Gamma_pos_of_pos P).ne'
  field_simp [G] <;> ring

theorem integrated {k:Weights} {p:ℕ} (hp:transmits k p) (even:(total k)%2=0):
    mass k p/ends k p=common (total k)/((vertex (k.a+k.b) p:ℝ)*vertex (k.c+k.d) p):=by
  obtain ⟨L,R⟩:=even_channels hp even
  have h:=hp.2.1;unfold high at h
  rw [quartet hp,←Nat.cast_add,←Nat.cast_add,vertex_dup (by omega) L,vertex_dup (by omega) R]
  have D:(2:ℝ)^(1-((k.a+k.b:ℕ):ℝ))*(2:ℝ)^(1-((k.c+k.d:ℕ):ℝ))*
      2^((total k:ℝ)-2)=1:=by
    rw [←rpow_add (by norm_num:0<(2:ℝ)),←rpow_add (by norm_num:0<(2:ℝ))]
    unfold total;push_cast
    rw [show 1-((k.a:ℝ)+k.b)+(1-((k.c:ℝ)+k.d))+
      ((k.a+k.b+k.c+k.d:ℝ)-2)=0 by ring,rpow_zero]
  unfold common
  field_simp (disch:=positivity)
  linear_combination -Gamma (((total k:ℝ)-2)/4)*(vertex (k.a+k.b) p:ℝ)⁻¹*(vertex (k.c+k.d) p:ℝ)⁻¹*D

#print axioms vertex_dup
#print axioms integrated
end
end AdS4CFT3.MellinBPSFlatFactorialResidue
