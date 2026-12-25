import AdS4CFT3.MellinAllBPSExchangeSupport
/-!
# Full AdS₄×S⁷ tree-level half-BPS exchange residues at arbitrary external weights

Primary source: Alday–Zhou 2006.12505v3, eqs. (52),(53),(60)–(62).
Here N is the positive large M2-brane charge in their normalization.
R-symmetry monomial (i,j) denotes σ^i τ^j. The universal quadratic
kinematics, angular Gamma factor, and entire radial tower are kept
separate. This defines the pole data, not an unproved summation of
three infinite channel functions or a nonperturbative ABJM statement.
-/
namespace AdS4CFT3.MellinAllBPSExchangeResidue
open Real
open MellinAllBPSExchangeSupport (Weights E low high transmits gap gate)
noncomputable section

def total (k:Weights):ℕ:=k.a+k.b+k.c+k.d
def ks (k:Weights):ℕ:=Nat.dist (k.a+k.b) (k.c+k.d)
def kt (k:Weights):ℕ:=Nat.dist (k.a+k.d) (k.b+k.c)
def ku (k:Weights):ℕ:=Nat.dist (k.b+k.d) (k.a+k.c)

theorem harmonic_sign (k:Weights):kt k+ku k=2*low k:=by
  rcases k with ⟨a,b,c,d⟩
  simp only [kt,ku,low,Nat.dist,Nat.max_def]
  split_ifs <;> omega

def tm (k:Weights) (t:ℝ):=t-(kt k:ℝ)/4-(total k:ℝ)/4
def tp (k:Weights) (t:ℝ):=t+(kt k:ℝ)/4-(total k:ℝ)/4
def um (k:Weights) (u:ℝ):=u-(ku k:ℝ)/4-(total k:ℝ)/4
def up (k:Weights) (u:ℝ):=u+(ku k:ℝ)/4-(total k:ℝ)/4

def quadratic (p i j Tm Tp Um Up κt κu:ℝ):ℝ:=
  2*i*(2*i+κu)*Tm*Tp+2*j*(2*j+κt)*Um*Up-
  2*j*(2+κu)*Tp*Um-2*i*(2+κt)*Up*Tm+
  (2*p-κt-κu)*(4+2*p+κt+κu)*(Um*Tm+i*j)/4+
  (κu+κt-2*p)*(κu+κt+2*p+4)*(i*Tm+j*Um)/4+
  2*i*j*(Tp*(2+κu)+Up*(2+κt))-8*i*j*Tp*Up

theorem quadratic_cross (p i j a b c d h k:ℝ):
    quadratic p i j a b c d h k=quadratic p j i c d a b k h:=by
  unfold quadratic;ring

def K (k:Weights) (p i j:ℕ) (t u:ℝ):ℝ:=
  quadratic p i j (tm k t) (tp k t) (um k u) (up k u) (kt k) (ku k)

/-- Reciprocal Gamma values are entire. Lean's totalized value at a
pole is zero, exactly implementing the selection rule in the inverse. -/
def radial (k:Weights) (p m:ℕ):ℝ:=gate k p m/
  ((m.factorial:ℝ)*Gamma (((p:ℝ)+3)/2+m))

def angular (k:Weights) (p i j:ℕ):ℝ:=
  let l:ℝ:=(E k:ℝ)-i-j
  (1+(p:ℝ))*Gamma ((2*((p:ℝ)+2)+total k-ks k-4*l)/4)/
    (Gamma (((ku k:ℝ)+2+2*i)/2)*
     Gamma ((2*((p:ℝ)+2)-total k+ks k+4*l)/4)*
     Gamma (((kt k:ℝ)+2+2*j)/2))

def ends (k:Weights) (p:ℕ):ℝ:=
  Gamma (((k.a:ℝ)+k.b-p+2)/4)*Gamma (((k.c:ℝ)+k.d-p+2)/4)*
    Gamma (((k.a:ℝ)+k.b+p+4)/4)*Gamma (((k.c:ℝ)+k.d+p+4)/4)

def scale (N:ℝ) (k:Weights):ℝ:=
  sqrt π*sqrt ((k.a+1).factorial)*sqrt ((k.b+1).factorial)*
    sqrt ((k.c+1).factorial)*sqrt ((k.d+1).factorial)*
    (2:ℝ)^(-((11+(total k:ℝ))/2))/(N^(3/2:ℝ))

def residue (N:ℝ) (k:Weights) (p m i j:ℕ) (t u:ℝ):ℝ:=
  K k p i j t u*scale N k*angular k p i j*
    ((-1:ℝ)^(i+j+(p-low k)/2)/((i.factorial:ℝ)*j.factorial*ends k p))*radial k p m

theorem inverse_step (x:ℝ):(Gamma (x-1))⁻¹=(x-1)*(Gamma x)⁻¹:=by
  by_cases z:x-1=0
  · rw [z,Gamma_zero,inv_zero,zero_mul]
  have G:=Gamma_add_one z
  rw [show x-1+1=x by ring] at G
  by_cases g:Gamma (x-1)=0
  · rw [G,g,mul_zero,inv_zero,mul_zero]
  rw [G,mul_inv_rev];field_simp [z,g]

theorem open_gate (k:Weights) (p m:ℕ):gate k p (m+1)=
    (gap k.a k.b p m-1)*(gap k.c k.d p m-1)*gate k p m:=by
  have S (a b:ℕ):gap a b p (m+1)=gap a b p m-1:=by unfold gap;push_cast;ring
  unfold gate
  simp only [S,div_eq_mul_inv,one_mul,inverse_step]
  ring

/-- The undivided recurrence remains true at every terminating node;
computing successive *ratios* would create an unnecessary condition
that the physical residue stay nonzero. -/
theorem propagate (k:Weights) (p m:ℕ):radial k p (m+1)=
    radial k p m*((gap k.a k.b p m-1)*(gap k.c k.d p m-1))/
      (((m:ℝ)+1)*(((p:ℝ)+3)/2+m)):=by
  have P:0<((p:ℝ)+3)/2+m:=by positivity
  unfold radial
  rw [open_gate,Nat.factorial_succ]
  push_cast
  rw [show ((p:ℝ)+3)/2+(m+1)=((p:ℝ)+3)/2+m+1 by ring,Gamma_add_one P.ne']
  simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem next_pole (N:ℝ) (k:Weights) (p m i j:ℕ) (t u:ℝ):
    residue N k p (m+1) i j t u=
    residue N k p m i j t u*((gap k.a k.b p m-1)*(gap k.c k.d p m-1))/
      (((m:ℝ)+1)*(((p:ℝ)+3)/2+m)):=by
  unfold residue;rw [propagate];ring

theorem radial_iff {k:Weights} {p:ℕ} (hp:transmits k p) (m:ℕ):
    radial k p m=0 ↔ MellinAllBPSExchangeSupport.dead k.a k.b p m ∨
      MellinAllBPSExchangeSupport.dead k.c k.d p m:=by
  have h:0<(m.factorial:ℝ)*Gamma (((p:ℝ)+3)/2+m):=
    mul_pos (by exact_mod_cast Nat.factorial_pos m) (Gamma_pos_of_pos (by positivity))
  simp [radial,div_eq_zero_iff,h.ne',MellinAllBPSExchangeSupport.exact_gate hp m]

theorem early_zero (N:ℝ) {k:Weights} {p m:ℕ} (hp:transmits k p)
    (stop:MellinAllBPSExchangeSupport.dead k.a k.b p m ∨
      MellinAllBPSExchangeSupport.dead k.c k.d p m) (i j:ℕ) (t u:ℝ):
    residue N k p m i j t u=0:=by
  unfold residue;rw [(radial_iff hp m).mpr stop,mul_zero]

theorem low_odd_power {k:Weights} {p:ℕ} (hp:transmits k p):
    2*p=kt k+ku k+4*((p-low k)/2):=by
  have e:=harmonic_sign k
  have f:=hp.1;have g:=hp.2.2
  omega

#print axioms harmonic_sign
#print axioms next_pole
#print axioms radial_iff
end
end AdS4CFT3.MellinAllBPSExchangeResidue
