import AdS4CFT3.M2CherednikSphericalStar
import AdS4CFT3.M2CherednikPolarizedSource
import AdS4CFT3.M2CherednikFiniteProtectedOPE
/-! # Exact OPEs of the finite family of actual localized trace generators
This Pascal recurrence assembles the full lower as well as upper
symbol of [t^b] Σᵢ(xᵢ+t Dᵢ)^(a+b)e without enumerating all placements.
The physical elementary coefficient is divided by binomial(a+b,b).
Star multiplying these explicit normal-coordinate arrays computes every
finite-source word and their physical linear span is exactly eHe.
No choice of a PBW inverse or spurious one-parameter commutative
shuffle is hidden inside the recurrence. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset GeometricTrace M2ProtectedSourceShuffles
open M2DunklFinite (D averaged)
variable {N:ℕ}

def averageArray (N:ℕ):Coefficients N:=(Fintype.card (Group N):ℂ)⁻¹ • uniform (1:Phase N)

theorem average_array_action (c:ℂ):normalAction N c (averageArray N)=averaged N:=by
  rw [averageArray,map_smul];exact normalized_unit c

def contactTable (c:ℂ)(i:Fin N):ℕ→ℕ→Coefficients N
  | 0,0=>averageArray N
  | 0,_+1=>0
  | n+1,0=>positioned (MvPolynomial.X i) (contactTable c i n 0)
  | n+1,b+1=>positioned (MvPolynomial.X i) (contactTable c i n (b+1))+
    differentiated c i (contactTable c i n b)

theorem one_brane_source (c:ℂ)(i:Fin N)(n b:ℕ):
    normalAction N c (contactTable c i n b)=
      ((pencil (posOp (MvPolynomial.X i)) (D c i))^n).coeff b*averaged N:=by
  induction n generalizing b with
  | zero=>cases b <;>simp [contactTable,average_array_action,Polynomial.coeff_one]
  | succ n ih=>
    rw [pow_succ']
    cases b with
    | zero=>rw [zero_contact,contactTable,positioned_readout,ih,mul_assoc]
    | succ b=>rw [contact,contactTable,map_add,positioned_readout,differentiated_readout,ih,ih,add_mul]
              simp only [mul_assoc]

def actualSourceArray (N:ℕ)(c:ℂ)(a b:ℕ):Coefficients N:=
  ((a+b).choose b:ℂ)⁻¹ • ∑i:Fin N,contactTable c i (a+b) b

theorem source_array_action (c:ℂ)(a b:ℕ):
    normalAction N c (actualSourceArray N c a b)=sourceCurrent N c a b:=by
  unfold actualSourceArray sourceCurrent protectedSource
  rw [map_smul,map_sum,Polynomial.finsetSum_coeff,sum_mul]
  simp only [one_brane_source]

def sourcePhase (N:ℕ)(c:ℂ)(a b:ℕ):Phase N:=
  (Fintype.card (Group N):ℂ) • phaseData (actualSourceArray N c a b)

theorem read_array_symmetry (c:ℂ)(a b:ℕ):
    saturated (actualSourceArray N c a b)∧simultaneous (actualSourceArray N c a b):=by
  apply (physical_pbw_criterion c _).mp;rw [source_array_action]
  exact ((carrier_iff c _).mp (protected_source_is_spherical c a b)).2

theorem source_phase_invariant (c:ℂ)(a b:ℕ):phaseInvariant (sourcePhase N c a b):=
  scale_invariant _ _ (read_array_symmetry c a b).2

theorem source_phase_literal (c:ℂ)(a b:ℕ):
    normalizedMap N c (sourcePhase N c a b)=sourceCurrent N c a b:=by
  rw [sourcePhase,map_smul,undo_normalization,phaseQuantize,
    recover_saturated _ (read_array_symmetry c a b).1,source_array_action]

theorem two_source_ope (c:ℂ)(a b d e:ℕ):
    normalizedMap N c (sphereStar c (sourcePhase N c a b) (sourcePhase N c d e))=
      sourceCurrent N c a b*sourceCurrent N c d e:=by
  rw [actual_spherical_star _ _ _ (source_phase_invariant _ _ _) (source_phase_invariant _ _ _),
    source_phase_literal,source_phase_literal]

def finiteSourceSymbols (N:ℕ)(c:ℂ):List (FiniteWeight N)→Phase N
  | []=>1
  | w::l=>sphereStar c (sourcePhase N c w.val.1 w.val.2) (finiteSourceSymbols N c l)

theorem words_preserve_symmetry (c:ℂ)(l:List (FiniteWeight N)):
    phaseInvariant (finiteSourceSymbols N c l):=by
  induction l with
  | nil=>exact invariant_one
  | cons w l ih=>exact star_is_invariant c _ _ (source_phase_invariant c _ _) ih

theorem each_source_multitrace (c:ℂ)(l:List (FiniteWeight N)):
    normalizedMap N c (finiteSourceSymbols N c l)=protectedProduct N c l:=by
  induction l with
  | nil=>exact normalized_unit c
  | cons w l ih=>rw [finiteSourceSymbols,actual_spherical_star c _ _ (source_phase_invariant _ _ _)
      (words_preserve_symmetry c l),source_phase_literal,←current_is_normalized_source,ih];rfl

/-- Constructive all-degree product readout with the genuine finite
generating currents. The labels are overcomplete. -/
theorem finite_symbol_words_exhaust (c:ℂ):
    (Submodule.span ℂ (Set.range (finiteSourceSymbols N c))).map (normalizedMap N c)=physicalCarrier N c:=by
  rw [Submodule.map_span,←named_finite_source_generation]
  unfold finiteCurrentSpan
  congr 1;ext T;constructor
  · rintro ⟨_,⟨l,rfl⟩,rfl⟩;exact ⟨l,(each_source_multitrace c l).symm⟩
  · rintro ⟨l,rfl⟩;exact ⟨_,⟨l,rfl⟩,each_source_multitrace c l⟩

#print axioms source_phase_literal
#print axioms two_source_ope
#print axioms finite_symbol_words_exhaust
end AdS4CFT3.M2CherednikPBW
