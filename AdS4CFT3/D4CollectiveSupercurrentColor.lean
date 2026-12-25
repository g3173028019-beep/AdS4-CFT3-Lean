import AdS4CFT3.D4CollectiveSupercurrentSymbol
import AdS4CFT3.D4CollectiveColorOrder

/-! # Color and flavor realization of the rank-two quartet candidate

Contract a scalar flavor in the fundamental with a fermion flavor in
the dual, and the two bifundamental colors with the polarized 2×2
determinant. This independent construction is an SL(4) singlet with
the single dibaryon determinant charge. At free plane-wave order its
binary cubic is the conserved improved spin-3/2 symbol. Four independent
nonzero spin polarizations are measured on explicit color fields.
Neither monopole dynamics nor nonlinear supersymmetry is assumed. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveSupercurrentColor
open Matrix MvPolynomial
open D4CollectiveSupercurrentSymbol (S P current conservation fromCoefficients)
abbrev Color := Matrix (Fin 2) (Fin 2) ℂ
abbrev F := Fin 4
abbrev Fl := Matrix F F ℂ
abbrev Fields := F→Color

def epsilon (A B : Color) : ℂ := (A+B).det-A.det-B.det

theorem entries (A B : Color) :
    epsilon A B=A 0 0*B 1 1+A 1 1*B 0 0-A 0 1*B 1 0-A 1 0*B 0 1 := by
  simp [epsilon,Matrix.det_fin_two]; ring

theorem color_response (l r A B : Color) :
    epsilon (l*A*r) (l*B*r)=l.det*r.det*epsilon A B := by
  unfold epsilon
  rw [← Matrix.add_mul,← Matrix.mul_add]
  simp only [Matrix.det_mul];ring

def flavorPair (Y Ψ : Fields) : ℂ := ∑ i,epsilon (Y i) (Ψ i)
def component (A : Fields) (a b : Fin 2) : F→ℂ := fun i=>A i a b
def mix (g : Fl) (A : Fields) : Fields := fun i=>∑ k,g i k • A k

theorem entry_mix (g : Fl) (A : Fields) (a b : Fin 2) :
    component (mix g A) a b=g*ᵥcomponent A a b := by
  funext i; simp [component,mix,Matrix.sum_apply,Matrix.mulVec,dotProduct,smul_eq_mul]

theorem scalar_pair (Y Ψ : Fields) : flavorPair Y Ψ =
    component Y 0 0 ⬝ᵥ component Ψ 1 1 + component Y 1 1 ⬝ᵥ component Ψ 0 0 -
      component Y 0 1 ⬝ᵥ component Ψ 1 0 - component Y 1 0 ⬝ᵥ component Ψ 0 1 := by
  simp only [flavorPair,entries,dotProduct,component,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem dual_pair {g h : Fl} (e:h*g=1) (u v : F→ℂ) :
    (g*ᵥu) ⬝ᵥ (h.transpose*ᵥv)=u ⬝ᵥ v := by
  rw [Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,e,Matrix.one_mulVec,dotProduct_comm]

theorem singlet {g h : Fl} (e:h*g=1) (Y Ψ : Fields) :
    flavorPair (mix g Y) (mix h.transpose Ψ)=flavorPair Y Ψ := by
  rw [scalar_pair,scalar_pair]; simp only [entry_mix,dual_pair e]

def colors (l r : Color) (A : Fields) : Fields := fun i=>l*A i*r

theorem charged (l r : Color) (Y Ψ : Fields) :
    flavorPair (colors l r Y) (colors l r Ψ)=l.det*r.det*flavorPair Y Ψ := by
  simp [flavorPair,colors,color_response,Finset.mul_sum]

def scalarSample : Fields := fun i=>if i=0 then Matrix.single 0 0 1 else 0
def fermionSample : Fields := fun i=>if i=0 then Matrix.single 1 1 1 else 0

theorem nonzero_color : flavorPair scalarSample fermionSample=1 := by
  norm_num [flavorPair,scalarSample,fermionSample,entries,Matrix.single,Fin.sum_univ_four]

def candidate (Y Ψ : Fields) (u v : S) := C (flavorPair Y Ψ)*current u v

theorem candidate_color (l r : Color) (Y Ψ : Fields) (u v : S) :
    candidate (colors l r Y) (colors l r Ψ) u v=C (l.det*r.det)*candidate Y Ψ u v := by
  simp only [candidate,charged,map_mul,mul_assoc]

theorem candidate_flavor {g h : Fl} (e:h*g=1) (Y Ψ : Fields) (u v : S) :
    candidate (mix g Y) (mix h.transpose Ψ) u v=candidate Y Ψ u v := by rw [candidate,singlet e]; rfl

theorem principal_conservation (Y Ψ : Fields) (u v : S) :
    conservation u v (candidate Y Ψ u v)=0 := by
  simp only [candidate,conservation,D4CollectiveSupercurrentSymbol.d_scalar,← mul_add]
  rw [show D4CollectiveSupercurrentSymbol.D u (D4CollectiveSupercurrentSymbol.D u (current u v))+
    D4CollectiveSupercurrentSymbol.D v (D4CollectiveSupercurrentSymbol.D v (current u v))=0 from
    D4CollectiveSupercurrentSymbol.conserved u v,mul_zero]

theorem sample (u v : S) : candidate scalarSample fermionSample u v=current u v := by
  rw [candidate,nonzero_color,map_one,one_mul]

theorem exhaust (a : Fin 4→ℂ) :
    ∃ (c : Fin 4→ℂ) (u : Fin 4→S),fromCoefficients a=
      ∑ i,C (c i)*candidate scalarSample fermionSample (u i) (u i) := by
  obtain ⟨c,h⟩:=D4CollectiveSupercurrentSymbol.all_polarizations a
  refine ⟨c,![D4CollectiveSupercurrentSymbol.up,D4CollectiveSupercurrentSymbol.down,![1,1],![1,-1]],?_⟩
  simpa [Fin.sum_univ_four,sample,add_assoc] using h

/-- The kinetic two-body derivative term and the q=3 local pure
source response are genuinely different tests on rank-two fields.
In the same model the latter is always zero while the former is not. -/
theorem distinct_from_pure :
    (∀ (Z : Color) (U : Fin 3→Color),D4CollectiveColorOrder.mixed Z U=0) ∧
    ∃ (Y Ψ : Fields) (u v z : S),eval z (candidate Y Ψ u v)≠0 := by
  refine ⟨fun Z U=>D4CollectiveColorOrder.order_obstruction (by decide) Z U,?_⟩
  refine ⟨scalarSample,fermionSample,D4CollectiveSupercurrentSymbol.up,
    D4CollectiveSupercurrentSymbol.up,D4CollectiveSupercurrentSymbol.up,?_⟩
  norm_num [sample,D4CollectiveSupercurrentSymbol.collinear,D4CollectiveSupercurrentSymbol.up,
    D4CollectiveSupercurrentSymbol.lin]

end AdS4CFT3.D4CollectiveSupercurrentColor
#print axioms AdS4CFT3.D4CollectiveSupercurrentColor.principal_conservation
#print axioms AdS4CFT3.D4CollectiveSupercurrentColor.distinct_from_pure
