import AdS4CFT3.MellinAllBPSChannelKinematics
/-!
# The published eleven-dimensional flat superamplitude to be matched

Alday–Zhou, arXiv:2006.12505v3 §5: the residual polarization polynomial
has six factorials, including the three pair imbalance factorials.
This file defines that *independent* flat target in homogeneous
coordinates, proves its crossing and Ward zeros, and identifies its
normalization at 2345 and 3333. It does not assume that the entire
bulk pole sum has the stated high-energy limit.
-/
namespace AdS4CFT3.MellinBPSPublishedFlatPolar
open Finset
open MellinAllBPSExchangeSupport (Weights Chan pair E allowed four_distinct triple)
open MellinAllBPSExchangeResidue (ks kt ku)
open MellinAllBPSChannelKinematics (degree degree_physical)
noncomputable section

abbrev Ind (n:ℕ):=Fin (n+1)×Fin (n+1)×Fin (n+1)

def trace (n:ℕ) (f:ℕ→ℕ→ℕ→ℂ):ℂ:=
  ∑v:Ind n,if v.1.val+v.2.1.val+v.2.2.val=n then f v.1.val v.2.1.val v.2.2.val else 0

def turn (n:ℕ):Ind n≃Ind n where
  toFun v:=(v.2.2,v.1,v.2.1)
  invFun v:=(v.2.1,v.2.2,v.1)
  left_inv _:=rfl
  right_inv _:=rfl

def swap (n:ℕ):Ind n≃Ind n where
  toFun v:=(v.2.1,v.1,v.2.2)
  invFun v:=(v.2.1,v.1,v.2.2)
  left_inv _:=rfl
  right_inv _:=rfl

theorem cycle (n:ℕ) (f:ℕ→ℕ→ℕ→ℂ):trace n f=trace n (fun x y z=>f y z x):=by
  unfold trace;apply Fintype.sum_equiv (turn n)
  intro v;rcases v with ⟨x,y,z⟩
  change (if x.val+y.val+z.val=n then f x y z else 0)=(if z.val+x.val+y.val=n then f x y z else 0)
  by_cases h:x.val+y.val+z.val=n
  · have e:z.val+x.val+y.val=n:=by omega
    simp only [if_pos h,if_pos e]
  · have e:¬z.val+x.val+y.val=n:=by omega
    simp only [if_neg h,if_neg e]

theorem exchange (n:ℕ) (f:ℕ→ℕ→ℕ→ℂ):trace n f=trace n (fun x y z=>f y x z):=by
  unfold trace;apply Fintype.sum_equiv (swap n)
  intro v;rcases v with ⟨x,y,z⟩
  change (if x.val+y.val+z.val=n then f x y z else 0)=(if y.val+x.val+z.val=n then f x y z else 0)
  by_cases h:x.val+y.val+z.val=n
  · have e:y.val+x.val+z.val=n:=by omega
    simp only [if_pos h,if_pos e]
  · have e:¬y.val+x.val+z.val=n:=by omega
    simp only [if_neg h,if_neg e]

def weight (k:Weights) (n x y z:ℕ):ℚ:=(n.factorial:ℚ)/
  ((x.factorial:ℚ)*y.factorial*z.factorial*(x+ks k/2).factorial*
    (y+ku k/2).factorial*(z+kt k/2).factorial)

def reduced (k:Weights) (n:ℕ) (X Y Z:ℂ):ℂ:=
  trace n fun x y z=>(weight k n x y z:ℂ)*X^x*Y^y*Z^z

theorem positive (k:Weights) (n x y z:ℕ):0<weight k n x y z:=by unfold weight;positivity

theorem charged (k:Weights):
    ks (pair k .t)=kt k ∧ ku (pair k .t)=ks k ∧ kt (pair k .t)=ku k ∧
    ks (pair k .u)=ku k ∧ ku (pair k .u)=ks k ∧ kt (pair k .u)=kt k:=by
  rcases k with ⟨a,b,c,d⟩
  simp only [pair,ks,kt,ku,Nat.dist]
  exact ⟨trivial,by omega,by omega,by omega,by omega,by omega⟩

theorem cross_t (k:Weights) (n:ℕ) (X Y Z:ℂ):
    reduced (pair k .t) n Z X Y=reduced k n X Y Z:=by
  unfold reduced;rw [cycle n (fun x y z=>(weight k n x y z:ℂ)*X^x*Y^y*Z^z)]
  congr 1;funext x y z
  obtain ⟨A,B,C,_⟩:=charged k
  have e:weight (pair k .t) n x y z=weight k n y z x:=by unfold weight;rw [A,B,C];ring
  rw [e];ring

theorem cross_u (k:Weights) (n:ℕ) (X Y Z:ℂ):
    reduced (pair k .u) n Y X Z=reduced k n X Y Z:=by
  unfold reduced;rw [exchange n (fun x y z=>(weight k n x y z:ℂ)*X^x*Y^y*Z^z)]
  congr 1;funext x y z
  obtain ⟨_,_,_,A,B,C⟩:=charged k
  have e:weight (pair k .u) n x y z=weight k n y x z:=by unfold weight;rw [A,B,C];ring
  rw [e];ring

def theta (s t u X Y Z:ℂ):ℂ:=(t*u*X+t*s*Y+s*u*Z)^2

def numerator (k:Weights) (s t u X Y Z:ℂ):ℂ:=
  if degree k<2 then 0 else theta s t u X Y Z*reduced k (degree k-2) X Y Z

theorem factorized {s t u a b:ℂ} (h:s+t+u=0):
    theta s t u 1 (a*b) ((1-a)*(1-b))=(s+t-s*a)^2*(s+t-s*b)^2:=by
  rw [show u= -s-t by linear_combination h];unfold theta;ring

/-- Polynomial (and hence meaningful even at s=0) form of both flat
superconformal Ward zeros. The R-polarization variables need not be
complex conjugates in analytic Mellin kinematics. -/
theorem ward {s t u a b:ℂ} (h:s+t+u=0) (root:s*a=s+t ∨ s*b=s+t) (k:Weights):
    numerator k s t u 1 (a*b) ((1-a)*(1-b))=0:=by
  unfold numerator;split_ifs
  · rfl
  · rw [factorized h];rcases root with A|B <;> simp [*]

theorem trace_zero (f:ℕ→ℕ→ℕ→ℂ):trace 0 f=f 0 0 0:=by
  simp [trace,Fintype.sum_prod_type]

theorem trace_one (f:ℕ→ℕ→ℕ→ℂ):trace 1 f=f 1 0 0+f 0 1 0+f 0 0 1:=by
  simp [trace,Fintype.sum_prod_type,Fin.sum_univ_two];ring

theorem four_and_three (X Y Z:ℂ):
    reduced four_distinct 0 X Y Z=1/2 ∧ reduced triple 1 X Y Z=X+Y+Z:=by
  constructor
  · rw [reduced,trace_zero];norm_num [weight,ks,kt,ku,four_distinct,Nat.dist]
  · rw [reduced,trace_one];norm_num [weight,ks,kt,ku,triple,Nat.dist] <;> ring

#print axioms cross_t
#print axioms ward
#print axioms four_and_three
end
end AdS4CFT3.MellinBPSPublishedFlatPolar
