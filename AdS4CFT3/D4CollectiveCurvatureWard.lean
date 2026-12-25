import AdS4CFT3.D4CollectiveCurrentJets
import AdS4CFT3.D4CollectiveSupercurrentColor

/-! # Symmetric covariant wave equation and the color-curvature Ward defect

For a charged scalar in three dimensions the wave operator contracts
the symmetric product of the two spin derivatives, not one ordered
representative. The distinction is exactly one commutator. With this
physical choice the improved two-body current detects only the
*difference* of the curvature acting in the two slots. The central
U(1) curvatures cancel from the relative action. General SU(2)
curvatures remain, even for the actual determinant contraction.

This is a local classical covariant-jet statement. Field strength
is specified as an input through the bifundamental commutator.
There is no assumption that interacting ABJM fields obey free
matter equations or that a monopole insertion is parallel. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveCurvatureWard
open D4CollectiveCurrentJets
open D4CollectiveSupercurrentColor (Color epsilon entries)

section Symbols
variable {R : Type*} [CommRing R]

/-- Twice the symmetric covariant scalar wave operator. No division
is needed and the local identities work over a commutative ring. -/
def symWave (f : Jet R) := 2*wave f+curvature f 2 0

theorem wave_operators (f : Jet R) :
    symWave f=f.second 0 2+f.second 2 0-2*f.second 1 1 := by
  unfold symWave wave curvature;ring

structure SymShell (f u v : Jet R) : Prop where
  scalar : symWave f=0
  spinor₀ : dirac₀ u v=0
  spinor₁ : dirac₁ u v=0
  tangent₀ : ∀ a,prolong₀ u v a=0
  tangent₁ : ∀ a,prolong₁ u v a=0

def relative (a b : Dir) (f g : Jet R) :=
  curvature f a b*g.value-f.value*curvature g a b

theorem reverse_curvature (g : Jet R) (a b : Dir) :
    curvature g a b= -curvature g b a := by unfold curvature;ring

theorem ordered_to_symmetric₀ (f u v : Jet R) :
    divergence f u v 0 =
      6*symWave f*u.value+
      8*f.gradient 1*dirac₀ u v-8*f.gradient 0*dirac₁ u v-
      4*f.value*(prolong₀ u v 1-prolong₁ u v 0)+
      3*relative 2 0 f u+6*relative 0 1 f v := by
  rw [divergence₀,matter₀,spin_wave₀ u v];unfold commutator₀ symWave relative;ring

theorem ordered_to_symmetric₁ (f u v : Jet R) :
    divergence f u v 1 =
      6*symWave f*v.value+
      8*f.gradient 2*dirac₀ u v-8*f.gradient 1*dirac₁ u v-
      4*f.value*(prolong₀ u v 2-prolong₁ u v 1)-
      3*relative 2 0 f v+6*relative 2 1 f u := by
  rw [divergence₁,matter₁,spin_wave₁ u v];unfold commutator₁ symWave relative
  rw [reverse_curvature v 0 2];ring

theorem symmetric_residue {f u v : Jet R} (e : SymShell f u v) :
    divergence f u v 0=3*relative 2 0 f u+6*relative 0 1 f v ∧
    divergence f u v 1= -(3*relative 2 0 f v)+6*relative 2 1 f u := by
  rw [ordered_to_symmetric₀,ordered_to_symmetric₁]
  simp [e.scalar,e.spinor₀,e.spinor₁,e.tangent₀,e.tangent₁]
end Symbols

/-- Separate ordered jets for the four independent entries of a
bifundamental. Covariance relates their commutators only below. -/
abbrev ColorJet := Fin 2→Fin 2→Jet ℂ
def value (f : ColorJet) : Color := fun i j=>(f i j).value
def flux (a b : Dir) (f : ColorJet) : Color := fun i j=>curvature (f i j) a b

/-- Left field strength minus right field strength, the curvature
representation appropriate to Y ↦ g Y h⁻¹. -/
def act (l r A : Color) := l*A-A*r
def traceCharge (l r : Color) : ℂ := l.trace-r.trace

theorem infinitesimal_character (l r A B : Color) :
    epsilon (act l r A) B+epsilon A (act l r B)=
      traceCharge l r*epsilon A B := by
  simp [entries,act,traceCharge,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two];ring

/-- The oriented difference of the two curvature insertions. -/
def defect (l r A B : Color) := epsilon (act l r A) B-epsilon A (act l r B)

theorem subtract_trace (l r A B : Color) :
    defect l r A B=2*epsilon (act l r A) B-traceCharge l r*epsilon A B := by
  unfold defect;linear_combination -(infinitesimal_character l r A B)

theorem epsilon_comm (A B : Color) : epsilon A B=epsilon B A := by
  simp only [entries];ring

theorem skew_slots (l r A B : Color) : defect l r B A= -defect l r A B := by
  unfold defect
  rw [epsilon_comm (act l r B) A,epsilon_comm B (act l r A)];ring

/-- The vanishing is separate for the two gauge centers, without
imposing the abelian Chern–Simons equations. -/
theorem independent_centers (l r A B : Color) (s t : ℂ) :
    defect (l+s • (1:Color)) (r+t • (1:Color)) A B=defect l r A B := by
  simp [defect,entries,act,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply];ring

theorem abelian (s t : ℂ) (A B : Color) :
    defect (s • (1:Color)) (t • (1:Color)) A B=0 := by
  simpa [defect,act,entries] using independent_centers 0 0 A B s t

/-- Color-polarized divergence obtained from the four signed color
components of the rank-two determinant tensor. -/
def polarized (f u v : ColorJet) (i : Fin 2) :=
  divergence (f 0 0) (u 1 1) (v 1 1) i+divergence (f 1 1) (u 0 0) (v 0 0) i-
    divergence (f 0 1) (u 1 0) (v 1 0) i-divergence (f 1 0) (u 0 1) (v 0 1) i

def pairedRelative (a b : Dir) (f g : ColorJet) :=
  epsilon (flux a b f) (value g)-epsilon (value f) (flux a b g)

theorem expand_relative (a b : Dir) (f g : ColorJet) :
    pairedRelative a b f g=relative a b (f 0 0) (g 1 1)+relative a b (f 1 1) (g 0 0)-
      relative a b (f 0 1) (g 1 0)-relative a b (f 1 0) (g 0 1) := by
  simp only [pairedRelative,relative,entries,flux,value];ring

/-- Pointwise matter equations, for each separately polarized pair
of field entries. This does not put any flatness condition on them. -/
def Matter (f u v : ColorJet) :=
  ∀ i j k m,SymShell (f i j) (u k m) (v k m)

theorem polarized_residue {f u v : ColorJet} (e : Matter f u v) :
    polarized f u v 0=3*pairedRelative 2 0 f u+6*pairedRelative 0 1 f v ∧
    polarized f u v 1= -(3*pairedRelative 2 0 f v)+6*pairedRelative 2 1 f u := by
  constructor
  · simp only [polarized,(symmetric_residue (e _ _ _ _)).1,expand_relative];ring
  · simp only [polarized,(symmetric_residue (e _ _ _ _)).2,expand_relative];ring

abbrev Strength := Dir→Dir→Color
def Bifundamental (l r : Strength) (f : ColorJet) :=
  ∀ a b,flux a b f=act (l a b) (r a b) (value f)

theorem curvature_action {l r : Strength} {f g : ColorJet}
    (F : Bifundamental l r f) (G : Bifundamental l r g) (a b : Dir) :
    pairedRelative a b f g=defect (l a b) (r a b) (value f) (value g) := by
  rw [pairedRelative,F,G,defect]

theorem covariant_residue {l r : Strength} {f u v : ColorJet}
    (e : Matter f u v) (F : Bifundamental l r f) (U : Bifundamental l r u)
    (V : Bifundamental l r v) :
    polarized f u v 0=3*defect (l 2 0) (r 2 0) (value f) (value u)+
      6*defect (l 0 1) (r 0 1) (value f) (value v) ∧
    polarized f u v 1= -(3*defect (l 2 0) (r 2 0) (value f) (value v))+
      6*defect (l 2 1) (r 2 1) (value f) (value u) := by
  simpa only [curvature_action F U,curvature_action F V] using polarized_residue e

theorem central_conserved {l r : Dir→Dir→ℂ} {f u v : ColorJet}
    (e : Matter f u v)
    (F : Bifundamental (fun a b=>l a b • (1:Color)) (fun a b=>r a b • (1:Color)) f)
    (U : Bifundamental (fun a b=>l a b • (1:Color)) (fun a b=>r a b • (1:Color)) u)
    (V : Bifundamental (fun a b=>l a b • (1:Color)) (fun a b=>r a b • (1:Color)) v) :
    ∀ i,polarized f u v i=0 := by
  have h:=covariant_residue e F U V
  simp only [abelian,mul_zero,neg_zero,add_zero] at h
  intro i;fin_cases i;exact h.1;exact h.2

/-- True traceless color field strength already gives a nonzero
relative insertion, in contrast to the two central U(1) factors. -/
theorem traceless_witness :
    ∃ l A B : Color,l.trace=0 ∧ defect l 0 A B=2 := by
  refine ⟨!![1,0;0,-1],Matrix.single 0 0 1,Matrix.single 1 1 1,?_,?_⟩
  · norm_num [Matrix.trace,Fin.sum_univ_two]
  · norm_num [defect,entries,act,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single,Matrix.vecHead,Matrix.vecTail]

end AdS4CFT3.D4CollectiveCurvatureWard
#print axioms AdS4CFT3.D4CollectiveCurvatureWard.covariant_residue
#print axioms AdS4CFT3.D4CollectiveCurvatureWard.central_conserved
