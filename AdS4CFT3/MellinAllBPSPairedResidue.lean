import AdS4CFT3.MellinAllBPSExchangeResidue
/-!
# The entire angular matrix for arbitrary aabb BPS tree correlators

Known input: the d=3 supergravity residue (60)–(62) of Alday and
Zhou. External KK levels a,b need not equal 2. For a≤b the central
Gamma quotient becomes an integer factorial ratio and cuts off every
monomial with i+j>h in an exchanged level p=2h. Unlike radial
truncation, this angular cutoff occurs for *every* such multiplet.
-/
namespace AdS4CFT3.MellinAllBPSPairedResidue
open Real
open MellinAllBPSExchangeSupport (Weights E low)
open MellinAllBPSExchangeResidue (kt ku ks total quadratic K angular radial scale ends residue)
noncomputable section

def paired (a b:ℕ):Weights:=⟨a,a,b,b⟩
theorem indices (a b:ℕ) (h:a≤b):
    E (paired a b)=a ∧ low (paired a b)=0 ∧ kt (paired a b)=0 ∧
    ku (paired a b)=0 ∧ ks (paired a b)=2*(b-a) ∧ total (paired a b)=2*a+2*b:=by
  simp only [paired,E,low,kt,ku,ks,total,Nat.dist,Nat.min_def,Nat.max_def]
  split_ifs <;> omega

def shifted (a b:ℕ) (t:ℝ):ℝ:=t-((a:ℝ)+b)/2

def boson (h i j:ℕ) (T U:ℝ):ℝ:=
  let P:ℝ:=4*(h:ℝ)*(h+1)
  4*(i:ℝ)^2*T^2+4*(j:ℝ)^2*U^2+
    (P-4*((i:ℝ)+j)-8*i*j)*T*U+(4*i*j-P*i)*T+(4*i*j-P*j)*U+P*i*j

theorem bose (h i j:ℕ) (T U:ℝ):boson h i j T U=boson h j i U T:=by
  unfold boson;ring

theorem reducedK {a b:ℕ} (ab:a≤b) (h i j:ℕ) (t u:ℝ):
    K (paired a b) (2*h) i j t u=boson h i j (shifted a b t) (shifted a b u):=by
  obtain ⟨_,_,Kt,Ku,_,S⟩:=indices a b ab
  unfold K MellinAllBPSExchangeResidue.tm MellinAllBPSExchangeResidue.tp
    MellinAllBPSExchangeResidue.um MellinAllBPSExchangeResidue.up
  rw [Kt,Ku,S];unfold quadratic boson shifted;push_cast;ring

theorem reducedA {a b:ℕ} (ab:a≤b) (h i j:ℕ):
    angular (paired a b) (2*h) i j=
      (1+2*(h:ℝ))*Gamma ((h:ℝ)+i+j+1)/
        ((i.factorial:ℝ)*Gamma ((h:ℝ)-i-j+1)*j.factorial):=by
  obtain ⟨e,_,kt,ku,ks,S⟩:=indices a b ab
  unfold angular
  rw [e,kt,ku,ks,S]
  push_cast [Nat.cast_sub ab]
  rw [show (2*(2*(h:ℝ)+2)+(2*(a:ℝ)+2*b)-2*(b-a)-4*(a-i-j))/4=h+i+j+1 by ring,
    show (2*(2*(h:ℝ)+2)-(2*(a:ℝ)+2*b)+2*(b-a)+4*(a-i-j))/4=h-i-j+1 by ring,
    show ((0:ℝ)+2+2*i)/2=(i:ℝ)+1 by ring,show ((0:ℝ)+2+2*j)/2=(j:ℝ)+1 by ring,
    Gamma_nat_eq_factorial,Gamma_nat_eq_factorial]

theorem angular_zero {a b h i j:ℕ} (ab:a≤b) (hi : h < (i+j)):
    angular (paired a b) (2*h) i j=0:=by
  rw [reducedA ab]
  have A:(h:ℝ)-i-j+1= -((i+j-h-1:ℕ):ℝ):=by
    have H:i+j-h-1+h+1=i+j:=by omega
    have X:((i+j-h-1:ℕ):ℝ)+h+1=(i:ℝ)+j:=by exact_mod_cast H
    linarith
  rw [A,Gamma_neg_nat_eq_zero];simp

def multiplier (h i j:ℕ):ℝ:=
  if i+j≤h then (-1:ℝ)^(i+j)*((h+i+j).factorial:ℝ)/
    (((h-i-j).factorial:ℝ)*(i.factorial:ℝ)^2*(j.factorial:ℝ)^2) else 0

def common (N:ℝ) (a b h m:ℕ):ℝ:=
  scale N (paired a b)*(1+2*(h:ℝ))*(-1:ℝ)^h/
    ends (paired a b) (2*h)*radial (paired a b) (2*h) m

/-- Equality at every radial level, for all polarization monomials,
not an extrapolation from one identical-charge moment. -/
theorem factor (N:ℝ) {a b:ℕ} (ab:a≤b) (h m i j:ℕ) (t u:ℝ):
    residue N (paired a b) (2*h) m i j t u=
      common N a b h m*multiplier h i j*boson h i j (shifted a b t) (shifted a b u):=by
  unfold residue
  rw [reducedK ab]
  by_cases ij:i+j≤h
  · have l:low (paired a b)=0:=(indices a b ab).2.1
    rw [reducedA ab,l,show (2*h-0)/2=h by omega]
    rw [show (h:ℝ)+i+j+1=((h+i+j:ℕ):ℝ)+1 by push_cast;rfl,
      show (h:ℝ)-i-j+1=((h-i-j:ℕ):ℝ)+1 by
        rw [Nat.cast_sub (by omega: j≤h-i),Nat.cast_sub (by omega:i≤h)],
      Gamma_nat_eq_factorial,Gamma_nat_eq_factorial]
    unfold common multiplier
    rw [if_pos ij,pow_add ((-1):ℝ) (i+j) h]
    simp only [div_eq_mul_inv,mul_inv_rev,pow_two]
    ring
  · rw [angular_zero ab (Nat.lt_of_not_ge ij)]
    simp [multiplier,ij]

theorem mrv_stress (a b:ℕ) (t u:ℝ):
    boson 1 0 0 (shifted a b t) (shifted a b u)-
      2*boson 1 0 1 (shifted a b t) (shifted a b u)=
      -8*(u-((a:ℝ)+b)/2)*(u-((a:ℝ)+b)/2-2):=by
  unfold boson shifted;push_cast;ring

theorem mrv_first_massive (a b:ℕ) (t u:ℝ):
    boson 2 0 0 (shifted a b t) (shifted a b u)-
      6*boson 2 0 1 (shifted a b t) (shifted a b u)+
      6*boson 2 0 2 (shifted a b t) (shifted a b u)=
      72*(u-((a:ℝ)+b)/2)*(u-((a:ℝ)+b)/2-2):=by
  unfold boson shifted;push_cast;ring

#print axioms reducedA
#print axioms factor
end
end AdS4CFT3.MellinAllBPSPairedResidue
