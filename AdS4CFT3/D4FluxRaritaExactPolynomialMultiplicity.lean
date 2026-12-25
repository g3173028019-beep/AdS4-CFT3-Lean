import AdS4CFT3.D4FluxRaritaChiralKernelRank

/-! # The all-level physical polynomial rank and signed Freund–Rubin masses

Substitute the independently known ordinary chiral monogenic counts
into the actual transverse tangency rank equality. This recovers the
standard round vector-spinor multiplicity from a different, explicit
constructive argument. Here the ordinary spinor polynomial dimension
is a stated input; no claim of a globally complete smooth eigenbasis
is hidden in this substitution. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaExactPolynomialMultiplicity
open D4FluxRaritaWeylCliffordAlgebra D4FluxRaritaTangencyPreimages
open D4FluxRaritaPolynomialChirality D4FluxRaritaChiralKernelRank
variable {V:Type*} [AddCommGroup V] [Module ℂ V] {A:Ops V}
def spinorRank (p:ℚ):ℚ:=(p+1)*(p+2)*(p+3)*(p+4)*(p+5)*(p+6)/90
def transverseRank (p:ℚ):ℚ:=p*(p+2)*(p+3)*(p+4)*(p+5)*(p+7)/18
theorem fischer_arithmetic (p:ℚ):
    8*spinorRank p-spinorRank (p+1)-spinorRank p-spinorRank (p-1)=transverseRank p:=by
  unfold spinorRank transverseRank;ring
theorem rank_from_ordinary (g:Grading A) (b:Bool) (p:ℕ)
    [FiniteDimensional ℂ (CM g b (p:ℂ))]
    [FiniteDimensional ℂ (CM g b ((p:ℂ)+1))]
    [FiniteDimensional ℂ (CM g (!b) (p:ℂ))]
    [FiniteDimensional ℂ (CM g b ((p:ℂ)-1))]
    (h0:(Module.finrank ℂ (CM g b (p:ℂ)):ℚ)=spinorRank p)
    (h1:(Module.finrank ℂ (CM g b ((p:ℂ)+1)):ℚ)=spinorRank ((p:ℚ)+1))
    (hB:(Module.finrank ℂ (CM g (!b) (p:ℂ)):ℚ)=spinorRank p)
    (h2:(Module.finrank ℂ (CM g b ((p:ℂ)-1)):ℚ)=spinorRank ((p:ℚ)-1)):
    (Module.finrank ℂ (LinearMap.ker (chiralTangent g b (p:ℂ))):ℚ)=transverseRank p:=by
  have N:a (p:ℂ)≠0:=by unfold a;exact_mod_cast (by omega:6+2*p≠0)
  have N8:(8:ℂ)+2*(p:ℂ)≠0:=by exact_mod_cast (by omega:8+2*p≠0)
  have N1:(p:ℂ)+1≠0:=by exact_mod_cast (by omega:p+1≠0)
  have N6:(p:ℂ)+6≠0:=by exact_mod_cast (by omega:p+6≠0)
  have h:=chiral_dimension g b (p:ℂ) N N8 N1 N6
  have e:=congrArg (fun n:ℕ=>(n:ℚ)) h
  push_cast at e
  rw [h0,h1,hB,h2] at e
  have H:=fischer_arithmetic (p:ℚ)
  linarith
theorem fixtures:transverseRank 1=160 ∧transverseRank 2=840 ∧transverseRank 3=2800:=by
  norm_num [transverseRank]
/-- Radius L=R/2 and 2μL=3/2−R D_RS supply the 4d internal-vector
spinor equation for each actual TT harmonic. -/
def signedMass (p:ℚ) (positiveEigen:Bool):ℚ:=
  (3/2-(if positiveEigen then p+7/2 else -(p+7/2)))/2
def energy (p:ℚ) (positiveEigen:Bool):ℚ:=3/2+|signedMass p positiveEigen|
theorem signed_branches (p:ℚ):
    signedMass p true= -(p+2)/2 ∧signedMass p false=(p+5)/2:=by
  unfold signedMass;constructor <;>simp <;>ring
theorem energies (p:ℚ) (hp:0≤p):
    energy p true=(p+5)/2 ∧energy p false=(p+8)/2:=by
  have h:=signed_branches p
  unfold energy
  rw [h.1,h.2,abs_of_nonpos (by linarith),abs_of_nonneg (by linarith)]
  constructor <;>ring
end AdS4CFT3.D4FluxRaritaExactPolynomialMultiplicity
#print axioms AdS4CFT3.D4FluxRaritaExactPolynomialMultiplicity.rank_from_ordinary
