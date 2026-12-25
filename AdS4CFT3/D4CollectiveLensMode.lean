import AdS4CFT3.D4CollectiveLensSeparators
import AdS4CFT3.AngularCasimir

/-! # Actual round-sphere harmonics resolving the finite Hopf fiber

Realify all four complex coordinates as xⱼ+i yⱼ. The Euclidean
eight-variable Laplacian annihilates every holomorphic polynomial:
each derivative in y contributes a factor i, not just a formal
assignment of holomorphic charge. The sixteen separating probes
of lowest admissible charge k are therefore homogeneous round-S⁷
harmonics with the actual rotation Casimir k(k+6), invariant under
Z_k, and distinguish all classical cone orbits. The scalar probe's
standard AdS root Δ₊=3+k/2 (R₇=2 L) is not the dimension of an
ABJM chiral primary; they are not the same supergravity field. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveLensMode
open MvPolynomial
open D4CollectiveSupercurrentColor (F)
open D4CollectiveCSDiagonalVacua (V)
open D4CollectiveLensSeparators (mode table)
abbrev J := F×Fin 2
abbrev RP := MvPolynomial J ℂ
abbrev CP := MvPolynomial F ℂ
def z (i : F) : RP := X (i,0)+C Complex.I*X (i,1)
def lift : CP→ₐ[ℂ]RP := aeval z
def direction (t : Fin 2) : ℂ := if t=0 then 1 else Complex.I

theorem generator (i j : F) (t : Fin 2) :
    pderiv (i,t) (lift (X j))=C (direction t)*lift (pderiv i (X j)) := by
  by_cases e:j=i
  · subst j;fin_cases t <;> simp [lift,z,direction,pderiv_X,Pi.single_apply]
  · fin_cases t <;> simp [lift,z,direction,pderiv_X,Pi.single_apply,e,Ne.symm e]

theorem gradient (i : F) (t : Fin 2) (p : CP) :
    pderiv (i,t) (lift p)=C (direction t)*lift (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [lift]
  | add p q hp hq=>simp only [map_add,hp,hq];ring
  | mul_X p j hp=>
    simp only [map_mul,pderiv_mul,map_add,hp,generator]
    ring

theorem second (i : F) (t : Fin 2) (p : CP) :
    pderiv (i,t) (pderiv (i,t) (lift p))=(C (direction t))^2*lift (pderiv i (pderiv i p)) := by
  rw [gradient,pderiv_mul,gradient]
  simp;ring

theorem harmonic (p : CP) : AngularCasimir.flatLaplacian (lift p)=0 := by
  simp only [AngularCasimir.flatLaplacian,Fintype.sum_prod_type,Fin.sum_univ_two,second]
  apply Finset.sum_eq_zero;intro i _
  have ii:(C (Complex.I):RP)^2= -1:=by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  simp [direction,ii]

theorem z_degree (i : F) : (z i).IsHomogeneous 1 :=
  (isHomogeneous_X _ _).add (isHomogeneous_C_mul_X _ _)

theorem degree (d : ℕ) (i j : F) : (lift (mode d i j)).IsHomogeneous (d+1) := by
  simpa [lift,mode,Nat.add_comm] using (z_degree i).mul ((z_degree j).pow d)

theorem kk (d : ℕ) (i j : F) :
    AngularCasimir.sphereCasimir (lift (mode d i j))=
      ((d:RP)+1)*((d:RP)+7)*lift (mode d i j) := by
  rw [AngularCasimir.sphereCasimir_harmonic_homogeneous (d+1) _ (harmonic _) (degree d i j)]
  have h:Fintype.card J=8:=by decide
  rw [h];push_cast;ring

/-- The concrete coordinate order (x₀,y₀,x₁,y₁,...) expected by
the eight-real-variable ambient and stereographic KK interfaces. -/
def order : J ≃ Fin 8 := finProdFinEquiv
def eight (p : CP) : MvPolynomial (Fin 8) ℂ := rename order (lift p)

theorem flat_rename (p : RP) :
    AngularCasimir.flatLaplacian (rename order p)=rename order (AngularCasimir.flatLaplacian p) := by
  unfold AngularCasimir.flatLaplacian
  rw [← order.sum_comp (fun j=>pderiv j (pderiv j (rename order p)))]
  simp only [pderiv_rename order.injective,map_sum]

theorem geometric_inputs (d : ℕ) (i j : F) :
    AngularCasimir.flatLaplacian (eight (mode d i j))=0 ∧
      (eight (mode d i j)).IsHomogeneous (d+1) := by
  refine ⟨?_,?_⟩
  · rw [eight,flat_rename,harmonic,map_zero]
  · exact (IsHomogeneous.rename_isHomogeneous_iff order.injective).mpr (degree d i j)

/-- Actual evaluation before applying the common deck transform. -/
def split (a : V) : J→ℂ := fun it=>if it.2=0 then (a it.1).re else (a it.1).im

theorem reassemble (a : V) (i : F) : eval (split a) (z i)=a i := by
  simpa [z,split,mul_comm Complex.I] using Complex.re_add_im (a i)

theorem lift_evaluates (a : V) (p : CP) : eval (split a) (lift p)=eval a p := by
  induction p using MvPolynomial.induction_on with
  | C c=>simp [lift]
  | add p q hp hq=>simp [hp,hq]
  | mul_X p i hp=>
    simp only [map_mul,hp]
    rw [show lift (X i)=z i from aeval_X _ _,reassemble,eval_X]

def harmonicTable (d : ℕ) (a : V) (i j : F) := eval (split a) (lift (mode d i j))

theorem exact_lens_harmonic_separation (d : ℕ) (a b : V) :
    harmonicTable d a=harmonicTable d b ↔ D4CollectiveHopfGap.sameOrbifold (d+1) a b := by
  change (fun i j=>eval (split a) (lift (mode d i j)))=
    (fun i j=>eval (split b) (lift (mode d i j))) ↔ _
  simp only [lift_evaluates]
  exact D4CollectiveLensSeparators.separates d a b

theorem probe_root (k : ℕ) {L : ℝ} (live : 0<L) :
    let mass:ℝ:=(k:ℝ)*(k+6)/(2*L)^2
    (3+(k:ℝ)/2)*((3+(k:ℝ)/2)-3)=L^2*mass := by
  dsimp;field_simp [live.ne'];ring

end AdS4CFT3.D4CollectiveLensMode
#print axioms AdS4CFT3.D4CollectiveLensMode.geometric_inputs
#print axioms AdS4CFT3.D4CollectiveLensMode.exact_lens_harmonic_separation
