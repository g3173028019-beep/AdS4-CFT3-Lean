import Mathlib.Tactic

/-! # Local differential identity for the improved quartet current

Plane-wave checks do not establish conservation on arbitrary field
jets. Here the scalar and two spinor components carry unrestricted
ordered two-jets over a commutative ring. Our normalization of the
three symmetric spin derivatives is ∂₊,∂₀,∂₋ with momentum quadratic
p₊s²+2p₀st+p₋t². The exact local divergence splits into the scalar
wave equation, two fermion Dirac components, their first derivatives,
and explicit commutator/curvature terms. In particular free on-shell
conservation follows for arbitrary flat jets; the uncancelled source
and curvature expressions remain visible when those inputs are not
satisfied. Fermionic signs do not enter this linear-in-fermion
coefficient, where an independent Grassmann source is understood. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveCurrentJets
abbrev Dir:=Fin 3
structure Jet (R : Type*) where
  value : R
  gradient : Dir→R
  second : Dir→Dir→R

variable {R : Type*} [CommRing R]
/-- Ordered second derivative: second a b = ∂ₐ∂ᵦφ. -/
def curvature (f : Jet R) (a b : Dir) := f.second a b-f.second b a
def wave (f : Jet R) := f.second 0 2-f.second 1 1
def dirac₀ (u v : Jet R) := v.gradient 0-u.gradient 1
def dirac₁ (u v : Jet R) := v.gradient 1-u.gradient 2
def prolong₀ (u v : Jet R) (a : Dir) := v.second a 0-u.second a 1
def prolong₁ (u v : Jet R) (a : Dir) := v.second a 1-u.second a 2
def flat (f : Jet R) := ∀ a b,curvature f a b=0

structure OnShell (f u v : Jet R) : Prop where
  scalar : wave f=0
  spinor₀ : dirac₀ u v=0
  spinor₁ : dirac₁ u v=0
  tangent₀ : ∀ a,prolong₀ u v a=0
  tangent₁ : ∀ a,prolong₁ u v a=0

theorem spin_wave₀ (u v : Jet R) :
    wave u=prolong₀ u v 1-prolong₁ u v 0+curvature v 0 1 := by
  unfold wave prolong₀ prolong₁ curvature;ring

theorem spin_wave₁ (u v : Jet R) :
    wave v=prolong₀ u v 2-prolong₁ u v 1+curvature v 0 2+curvature u 2 1 := by
  unfold wave prolong₀ prolong₁ curvature;ring

/-- One ordered kinetic term: the first coefficient differentiates
the boson, the second the fermion. These are pointwise products with
no plane-wave factorization of the inputs. -/
def entry (f u : Jet R) (a : Dir) := 3*f.gradient a*u.value-f.value*u.gradient a

def entryD (f u : Jet R) (a b : Dir) :=
  3*f.second b a*u.value+3*f.gradient a*u.gradient b-
    f.gradient b*u.gradient a-f.value*u.second b a

def current (f u v : Jet R) : Fin 4→R :=
  ![entry f u 0,entry f v 0+2*entry f u 1,2*entry f v 1+entry f u 2,entry f v 2]

def translate (f u v : Jet R) (b : Dir) : Fin 4→R :=
  ![entryD f u 0 b,entryD f v 0 b+2*entryD f u 1 b,
    2*entryD f v 1 b+entryD f u 2 b,entryD f v 2 b]

/-- Contract the derivative symmetric spinor with two indices of
the cubic current. The harmless overall factor 2 is suppressed. -/
def divergence (f u v : Jet R) : Fin 2→R :=
  ![translate f u v 0 2-2*translate f u v 1 1+3*translate f u v 2 0,
    3*translate f u v 0 3-2*translate f u v 1 2+translate f u v 2 1]

def matter₀ (f u v : Jet R) :=
  12*wave f*u.value+8*f.gradient 1*dirac₀ u v-8*f.gradient 0*dirac₁ u v-
    4*f.value*wave u

def matter₁ (f u v : Jet R) :=
  12*wave f*v.value+8*f.gradient 2*dirac₀ u v-8*f.gradient 1*dirac₁ u v-
    4*f.value*wave v

def commutator₀ (f u v : Jet R) :=
  9*curvature f 2 0*u.value+6*curvature f 0 1*v.value-
    f.value*(2*curvature v 0 1+3*curvature u 2 0)

def commutator₁ (f u v : Jet R) :=
  3*curvature f 2 0*v.value+6*curvature f 2 1*u.value-
    f.value*(curvature v 2 0+2*curvature u 2 1)

/-- Off-shell two-jet identities, including curvature that would
be missed by treating all covariant derivatives as commuting. -/
theorem divergence₀ (f u v : Jet R) :
    divergence f u v 0=matter₀ f u v+commutator₀ f u v := by
  simp [divergence,translate,entryD,matter₀,commutator₀,dirac₀,dirac₁,wave,curvature];ring

theorem divergence₁ (f u v : Jet R) :
    divergence f u v 1=matter₁ f u v+commutator₁ f u v := by
  simp [divergence,translate,entryD,matter₁,commutator₁,dirac₀,dirac₁,wave,curvature];ring

/-- Even when first-order dynamics vanish, their differentiated
fermion equations must be used; conservation of an undifferentiated
test spinor alone would not suffice. -/
theorem free_conserved {f u v : Jet R} (F : flat f) (U : flat u) (V : flat v)
    (e : OnShell f u v) : divergence f u v=0 := by
  have wu:wave u=0 := by rw [spin_wave₀ u v,e.tangent₀,e.tangent₁,V];ring
  have wv:wave v=0 := by rw [spin_wave₁ u v,e.tangent₀,e.tangent₁,V,U];ring
  funext i;fin_cases i
  · change divergence f u v 0=0
    rw [divergence₀];simp [matter₀,commutator₀,e.scalar,e.spinor₀,e.spinor₁,wu,
      F 2 0,F 0 1,V 0 1,U 2 0]
  · change divergence f u v 1=0
    rw [divergence₁];simp [matter₁,commutator₁,e.scalar,e.spinor₀,e.spinor₁,wv,
      F 2 0,F 2 1,V 2 0,U 2 1]

theorem curvature_residue {f u v : Jet R} (e : OnShell f u v) :
    divergence f u v 0=commutator₀ f u v-4*f.value*curvature v 0 1 ∧
    divergence f u v 1=commutator₁ f u v-4*f.value*(curvature v 0 2+curvature u 2 1) := by
  rw [divergence₀,divergence₁,matter₀,matter₁,spin_wave₀ u v,spin_wave₁ u v]
  simp only [e.scalar,e.spinor₀,e.spinor₁,e.tangent₀,e.tangent₁];constructor <;> ring

/-- A scalar can satisfy its wave equation with an antisymmetric
ordered derivative jet. The naive covariantization then has a real
curvature obstruction, not merely a missing proof. -/
def curvedScalar : Jet ℚ := ⟨0,0,fun i j=>if i=2 ∧ j=0 then 1 else 0⟩
def constantSpinor : Jet ℚ := ⟨1,0,0⟩
def zeroSpinor : Jet ℚ := ⟨0,0,0⟩

theorem curved_witness : OnShell curvedScalar constantSpinor zeroSpinor ∧
    divergence curvedScalar constantSpinor zeroSpinor 0=9 := by
  constructor
  · refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [curvedScalar,constantSpinor,zeroSpinor,wave,
      dirac₀,dirac₁,prolong₀,prolong₁]
  · norm_num [divergence,translate,entryD,curvedScalar,constantSpinor,zeroSpinor]

end AdS4CFT3.D4CollectiveCurrentJets
#print axioms AdS4CFT3.D4CollectiveCurrentJets.free_conserved
#print axioms AdS4CFT3.D4CollectiveCurrentJets.curvature_residue
