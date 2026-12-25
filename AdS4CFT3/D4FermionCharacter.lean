import AdS4CFT3.D4FermionModes
import AdS4CFT3.D4KappaRank
import AdS4CFT3.D4BosonicTrace
/-! Positive-frequency degeneracies for the flux-cancelled wrapped D4.
Ordinary global AdS energy, *not* the protected superconformal index:
the fermions run over positive half-integers, the bosons over integers. -/
noncomputable section
namespace AdS4CFT3.D4FermionCharacter
open CP2FormBand (H)
def dim (a b:ℕ):ℕ:=Module.finrank ℂ (H a b)
/-- m labels E=m+1/2. The prefactor 2 is the actual external spin
multiplicity left by the rank-16 D4 kappa projection. -/
def count : ℕ→ℕ
| 0=>2*dim 0 1
| 1=>2*(dim 1 2+dim 2 0)
| m+2=>2*(dim (m+2) (m+3)+dim (m+3) (m+1)+dim (m+1) m+dim m (m+2))
theorem shell (m:ℕ):count m=(2*m+1)*((2*m+1)^2+5):=by
 rcases m with _|m
 · have h:=CP2ChargedBand.harmonic 0 1;change 2*dim 0 1=6;exact h
 rcases m with _|m
 · have h:=CP2ChargedBand.harmonic 1 2;have g:=CP2ChargedBand.harmonic 2 0
   change 2*(dim 1 2+dim 2 0)=42;unfold dim;omega
 · have A:=CP2ChargedBand.harmonic (m+2) (m+3);have B:=CP2ChargedBand.harmonic (m+3) (m+1)
   have C:=CP2ChargedBand.harmonic (m+1) m;have D:=CP2ChargedBand.harmonic m (m+2)
   change 2*(dim (m+2) (m+3)+dim (m+3) (m+1)+dim (m+1) m+dim m (m+2))=_
   unfold dim;nlinarith only [A,B,C,D]
theorem boson_fermion_shells (m:ℕ):D4BosonicCharacter.positive (m+1)=(m+1)*(8*(m+1)^2+10) ∧
  (count m:ℚ)=8*((m:ℚ)+1/2)^3+10*((m:ℚ)+1/2):=by
 refine ⟨D4BosonicCharacter.bosons m,?_⟩;rw [shell];push_cast;ring
theorem descending (m:ℕ):count m=8*m.descFactorial 3+36*m.descFactorial 2+36*m.descFactorial 1+6:=by
 rw [shell];rcases m with _|m
 · decide
 rcases m with _|m
 · decide
 rcases m with _|m
 · decide
 simp [Nat.descFactorial];ring
theorem character {x:ℂ} (hx:‖x‖<1):
 HasSum (fun m:ℕ=>(count m:ℂ)*x^m) (6*(1+x)^3/(1-x)^4):=by
 have H (j:ℕ):HasSum (fun m:ℕ=>(m.descFactorial j:ℂ)*x^m) ((j.factorial:ℂ)*x^j/(1-x)^(j+1)):=
  hasSum_descFactorial_mul_geometric_of_norm_lt_one j hx
 have d:1-x≠0:=by
  intro e;have q:x=1:=by linear_combination -e
  subst x;simpa using hx
 convert (((((H 3).mul_left 8).add ((H 2).mul_left 36)).add ((H 1).mul_left 36)).add ((H 0).mul_left 6)) using 1
 · funext m;rw [descending];push_cast
   change _=8*(_*x^m)+36*(_*x^m)+36*(_*x^m)+6*((1:ℂ)*x^m);ring
 · norm_num [Nat.factorial];field_simp [d];ring
def graded (q:ℂ):ℂ:= -6*q*(1+q+q^2)/(1+q)^4
/-- q grades twice the global energy. No R-charge twist is inserted. -/
theorem positive_graded {q:ℂ} (hq:‖q‖<1) :
 HasSum (fun n:ℕ=>(D4BosonicCharacter.positive n:ℂ)*(q^2)^n-
                (count n:ℂ)*q*(q^2)^n) (graded q):=by
 have h2:‖q^2‖<1:=by rw [norm_pow];nlinarith [norm_nonneg q]
 have a:=D4BosonicCharacter.character h2;have b:=(character h2).mul_left q
 have l:1-q≠0:=by
  intro e;have q1:q=1:=by linear_combination -e
  subst q;simpa using hq
 have r:1+q≠0:=by
  intro e;have q1:q= -1:=by linear_combination e
  subst q;simpa using hq
 have h:1-q^2=(1-q)*(1+q):=by ring
 convert a.sub b using 1
 · funext n;change _=_-q*(_*_);ring
 · unfold graded;rw [h];field_simp [l,r];ring
theorem reciprocal {q:ℂ} (hq:q≠0):graded q⁻¹=graded q:=by
 by_cases h:q= -1
 · subst q;norm_num [graded]
 · have r:1+q≠0:=by intro k;apply h;linear_combination k
   have ri:1+q⁻¹≠0:=by intro k;apply r;field_simp [hq] at k;linear_combination k
   have e:1+q⁻¹=(1+q)/q:=by field_simp [hq];ring
   unfold graded;rw [e,div_pow,div_div_eq_mul_div]
   apply congrArg (fun t:ℂ=>t/(1+q)^4);field_simp [hq];ring
/-- The *ordinary energy-graded*, positive-oscillator supertrace extends
smoothly to q=1 with zero logarithmic slope: the Abel finite relative
boson-minus-fermion zero-point energy is zero. This does not compute a
collective-coordinate measure or establish a finite-N quantum BPS mass. -/
theorem abel_slope : HasDerivAt graded 0 1 := by
 unfold graded
 convert ((((hasDerivAt_id (1:ℂ)).const_mul (-6)).mul
    (((hasDerivAt_const (1:ℂ) (1:ℂ)).add (hasDerivAt_id 1)).add ((hasDerivAt_id 1).pow 2))).div
    (((hasDerivAt_id (1:ℂ)).const_add 1).pow 4) (by norm_num)) using 1 <;> norm_num
 funext q;change -(6*q*(1+q+q^2))/(1+q)^4=-(6*q)*(1+q+q^2)/(1+q)^4;ring
end AdS4CFT3.D4FermionCharacter
#print axioms AdS4CFT3.D4FermionCharacter.positive_graded
#print axioms AdS4CFT3.D4FermionCharacter.abel_slope
