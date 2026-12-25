import AdS4CFT3.DibaryonWordLift
import AdS4CFT3.DibaryonDeterminantJet
import AdS4CFT3.DibaryonSpacetimeModes
/-! Concrete single-open-word insertions in a finite color determinant.
The test on unrestricted commuting diagonal matrix fields proves the
whole normal harmonic block remains faithful as *classical operator
functions*. This does not establish absence of quantum mixing, lifting,
or the independent gauge/monopole dressing required for U(N)². -/
noncomputable section
namespace AdS4CFT3.DibaryonExcitedMatch
open DibaryonWordLift DibaryonOpenWords DibaryonDeterminantJet ProjectiveBiform ProjectiveBochner ProjectiveRealForm ProjectiveSectionBasis Complex
open ABJM (ColorMatrix UN bifundamental)
open scoped BigOperators ComplexConjugate
abbrev Data (N:ℕ):=ColorMatrix N × Y N
abbrev Harm (j:ℕ):=harmonicBiforms 2 (j+1) j
def boundary (N j:ℕ):Harm j→ₗ[ℂ](Data N→ℂ) where
  toFun P:=fun z=>evaluation z.1 (liftWord j z.2 P.val.val)
  map_add' a b:=by ext z;change evaluation z.1 (liftWord j z.2 (a.val.val+b.val.val))=_;rw [map_add,map_add];rfl
  map_smul' s a:=by ext z;change evaluation z.1 (liftWord j z.2 (s • a.val.val))=_;rw [map_smul,map_smul];rfl
def sample (N:ℕ) (x:Flavor→ℂ):Data N:=(1,fun i=>DibaryonOpenWords.scalar (x i))
theorem restriction (N j:ℕ) (P:Harm j) (x:Flavor→ℂ):
    boundary N j P (sample N x)=N*mixedEval 2 x P.val.val:=by
  change insertion (1:ColorMatrix N) (liftWord j (fun i=>DibaryonOpenWords.scalar (x i)) P.val.val)=_
  rw [scalar_restriction N j x P.val.property];exact DibaryonDeterminantJet.scalar N _
theorem faithful {N:ℕ} (hN:0<N) (j:ℕ):Function.Injective (boundary N j):=by
  intro P Q h;apply Subtype.ext;apply Subtype.ext;apply mixedEval_injective 2;funext x
  have E:=congrFun h (sample N x);rw [restriction,restriction] at E
  exact mul_left_cancel₀ (show (N:ℂ)≠0 by exact_mod_cast hN.ne') E
def gaugeField {N:ℕ} (u:UN N×UN N) (z:Data N):Data N:=(gauge u z.1,fun i=>gauge u (z.2 i))
theorem gauge_character (N j:ℕ) (u:UN N×UN N) (P:Harm j) (z:Data N):
    boundary N j P (gaugeField u z)=u.1.val.det*conj u.2.val.det*boundary N j P z:=by
  change insertion (gauge u z.1) (liftWord j (fun i=>gauge u (z.2 i)) P.val.val)=_
  rw [gauge_covariant];exact charge _ _ _
def dilate {N:ℕ} (c:ℂ) (z:Data N):Data N:=(c • z.1,fun i=>c • z.2 i)
theorem weight {N:ℕ} (hN:0<N) (j:ℕ) (P:Harm j) (z:Data N) (c:ℂ):
    boundary N j P (dilate c z)=(c^(N+j)*conj c^j)*boundary N j P z:=by
  change insertion (c • z.1) (liftWord j (fun i=>c • z.2 i) P.val.val)=_
  rw [DibaryonWordLift.weight,degree]
  change c^(N-1)*evaluation z.1 (_ • _)=_
  rw [map_smul];change c^(N-1)*((c^(j+1)*conj c^j)*boundary N j P z)=_
  rw [←show N-1+(j+1)=N+j by omega,pow_add];ring
theorem real_scaling {N:ℕ} (hN:0<N) (j:ℕ) (P:Harm j) (z:Data N) (r:ℝ):
    boundary N j P (dilate r z)=(r:ℂ)^(N+2*j)*boundary N j P z:=by
  rw [weight hN,Complex.conj_ofReal,←pow_add];congr 2;omega
theorem charge_preserved {N:ℕ} (hN:0<N) (j:ℕ) (P:Harm j) (z:Data N) (g:Circle):
    boundary N j P (dilate g z)=(g:ℂ)^N*boundary N j P z:=by
  rw [weight hN,pow_add,←Circle.coe_inv_eq_conj,Circle.coe_inv,inv_pow];field_simp [Circle.coe_ne_zero g]
def sector (N j:ℕ):Submodule ℂ (Data N→ℂ):=LinearMap.range (boundary N j)
theorem dimension {N:ℕ} (hN:0<N) (j:ℕ):
    2*Module.finrank ℂ (sector N j)=(j+1)*(j+2)*(2*j+3):=by
  rw [sector,LinearMap.finrank_range_of_inj (faithful hN j)];exact DibaryonNormalDynamics.dimension j
def gradeEquiv (j:ℕ):harmonicBiforms 2 (1+j) j≃ₗ[ℂ]Harm j:=by
  rw [Nat.add_comm 1 j]
/-- The common wavefunctions are recovered on scalar frames, rather than
identified by a basis chosen from matching multiplicities. -/
def dictionary {N:ℕ} (hN:0<N) (j:ℕ):level 2 1 j≃ₗ[ℂ]sector N j:=
  ((LinearEquiv.ofInjective (mapBlock 2 1 j) (mapBlock_inj 2 1 j)).symm.trans (gradeEquiv j)).trans
    (LinearEquiv.ofInjective (boundary N j) (faithful hN j))
/-- With the ABJM scalar assigned classical dimension one half, the
dibaryon-relative word weight matches the lower D4 branch precisely. -/
theorem matched_weight (N j:ℕ):(N+2*(j:ℝ))/2=(N:ℝ)/2+j:=by ring
end AdS4CFT3.DibaryonExcitedMatch
#print axioms AdS4CFT3.DibaryonExcitedMatch.faithful
#print axioms AdS4CFT3.DibaryonExcitedMatch.real_scaling
#print axioms AdS4CFT3.DibaryonExcitedMatch.dictionary
