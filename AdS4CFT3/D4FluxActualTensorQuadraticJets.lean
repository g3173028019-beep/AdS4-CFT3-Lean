import AdS4CFT3.D4FluxActualTensorPolynomialTT
import Mathlib.Data.Finsupp.Weight

/-! # True constant second jets and Young symmetry for quadratic TT modes

Every actual degree-two tensor polynomial is determined by its
constant second derivatives. Twice differentiating the true
normal constraint gives the cyclic Young identity on these
jets. Along with the symmetry of tensor indices and commuting
polynomial derivatives, this implies interchange of the two
symmetric pairs. The resulting jet algebra is the exact
finite-dimensional bridge to ambient algebraic Weyl tensors. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorQuadraticJets
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT
open D4FluxRaritaActualEulerHomogeneity (scalarEuler eigen_coeff)
open MvPolynomial

def second (f:P) (a b:Axis):P:=pderiv b (pderiv a f)
def jet (T:Field) (i j a b:Axis):ℂ:=constantCoeff (second (T (i,j)) a b)
theorem Euler_zero_constant {f:P} (h:scalarEuler f=0):f=C (constantCoeff f):=by
  ext m
  by_cases H:m=0
  · subst m;simp [constantCoeff_eq]
  · have E:f.coeff m=0:=by
      by_contra N
      have K:=eigen_coeff f 0 (by simpa using h) m N
      apply H
      rw [←Finsupp.degree_eq_zero_iff]
      exact_mod_cast K
    simp [coeff_C,H,E]
theorem second_constant {f:P} (h:scalarEuler f=(2:ℂ) • f) (a b:Axis):
    second f a b=C (constantCoeff (second f a b)):=by
  apply Euler_zero_constant
  have E:=scalarEuler_hom_derivative (n:=2) (by simpa using h) a
  norm_num at E
  have F:=scalarEuler_hom_derivative (n:=1) (by simpa using E) b
  simpa [second] using F
theorem jet_rep {T:Field} (h:tensorHarmonic 2 T) (i j a b:Axis):
    second (T (i,j)) a b=C (jet T i j a b):=second_constant (h (i,j)).1 a b
theorem jet_slots₁ {T:Field} (h:symmetric T) (i j a b:Axis):jet T i j a b=jet T j i a b:=by
  simp only [jet,h i j]
theorem jet_slots₂ (T:Field) (i j a b:Axis):jet T i j a b=jet T i j b a:=by
  unfold jet second
  rw [pderiv_comm b a]

theorem second_zero_injective {f g:P} (hf:scalarEuler f=(2:ℂ) • f) (hg:scalarEuler g=(2:ℂ) • g)
    (H:∀a b:Axis,second f a b=second g a b):f=g:=by
  have C:∀a:Axis,pderiv a f=pderiv a g:=by
    intro a
    have E:=scalarEuler_hom_derivative (n:=2) (by simpa using hf) a
    have F:=scalarEuler_hom_derivative (n:=2) (by simpa using hg) a
    norm_num at E F
    rw [←E,←F]
    unfold scalarEuler
    exact Finset.sum_congr rfl (fun b _=>by rw [show pderiv b (pderiv a f)=pderiv b (pderiv a g) from H a b])
  have E:scalarEuler f=scalarEuler g:=by simp only [scalarEuler,C]
  rw [hf,hg] at E
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [smul_sub,E,sub_self] :
      (2:ℂ) • (f-g)=0)).resolve_left (by norm_num))
theorem jet_injective {T U:Field} (hT:tensorHarmonic 2 T) (hU:tensorHarmonic 2 U)
    (E:∀i j a b:Axis,jet T i j a b=jet U i j a b):T=U:=by
  funext ij
  rcases ij with ⟨i,j⟩
  apply second_zero_injective (hT (i,j)).1 (hU (i,j)).1
  intro a b
  rw [jet_rep hT,jet_rep hU,E]
theorem quadratic_third {f:P} (h:scalarEuler f=(2:ℂ) • f) (a b c:Axis):
    pderiv c (second f a b)=0:=by rw [second_constant h,pderiv_C]

theorem normal_second_cyclic {T:Field} (h:tensorTT 2 T) (i j a b:Axis):
    second (T (i,j)) a b+second (T (a,j)) i b+second (T (b,j)) i a=0:=by
  have N:=normal_derivative T i j
  rw [h.2.2.2 j,map_zero] at N
  have H (c:Axis):pderiv a (X c)=if c=a then (1:P) else 0:=by
    rw [pderiv_X,Pi.single_apply]
  have I (c:Axis):pderiv b (X c)=if c=b then (1:P) else 0:=by
    rw [pderiv_X,Pi.single_apply]
  -- Expand the two differentiated products explicitly. Third derivatives vanish.
  have E' (c:Axis):pderiv b (pderiv a (X c*pderiv i (T (c,j))))=
      (if c=a then second (T (a,j)) i b else 0)+(if c=b then second (T (b,j)) i a else 0):=by
    rw [pderiv_mul,map_add,pderiv_mul,pderiv_mul,H,I,
      show pderiv b (if c=a then (1:P) else 0)=0 by split_ifs <;>simp,
      show pderiv b (pderiv a (pderiv i (T (c,j))))=0 from quadratic_third (h.1 (c,j)).1 i a b]
    simp only [mul_zero,zero_mul,zero_add,add_zero]
    split_ifs <;>subst_vars <;>simp only [second,one_mul,zero_mul,zero_add,add_zero]
  have Z:=congrArg (fun g:P=>pderiv b (pderiv a g)) N
  simp only [map_zero,map_add,map_sum,E',Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at Z
  simpa [second,add_assoc] using Z.symm
theorem jet_cyclic {T:Field} (h:tensorTT 2 T) (i j a b:Axis):
    jet T i j a b+jet T a j i b+jet T b j i a=0:=by
  have E:=congrArg constantCoeff (normal_second_cyclic h i j a b)
  simpa [jet,map_add] using E
theorem jet_pair_exchange {T:Field} (h:tensorTT 2 T) (i j a b:Axis):
    jet T i j a b=jet T a b i j:=by
  have Q₁:jet T i j a b+jet T j a i b+jet T j b i a=0:=by
    have E:=jet_cyclic h i j a b
    rwa [jet_slots₁ h.2.1 a j,jet_slots₁ h.2.1 b j] at E
  have Q₂:jet T i j a b+jet T i a j b+jet T i b j a=0:=by
    have E:=jet_cyclic h j i a b
    rwa [jet_slots₁ h.2.1 j i,jet_slots₁ h.2.1 a i,jet_slots₁ h.2.1 b i] at E
  have Q₃:jet T i a j b+jet T j a i b+jet T a b i j=0:=by
    have E:=jet_cyclic h i a j b
    rwa [jet_slots₁ h.2.1 b a] at E
  have Q₄:jet T i b j a+jet T j b i a+jet T a b i j=0:=by
    exact jet_cyclic h i b j a
  linear_combination (Q₁+Q₂-Q₃-Q₄)/2
theorem jet_cross_exchange {T:Field} (h:tensorTT 2 T) (i j a b:Axis):
    jet T i b j a=jet T a j i b:=by
  have E:=jet_cyclic h j i a b
  rw [jet_slots₁ h.2.1 j i,jet_slots₁ h.2.1 a i,jet_slots₁ h.2.1 b i] at E
  have F:=jet_cyclic h i a j b
  rw [jet_slots₁ h.2.1 b a,←jet_pair_exchange h i j a b,jet_slots₁ h.2.1 j a] at F
  linear_combination E-F
end D4FluxActualTensorQuadraticJets
#print axioms AdS4CFT3.D4FluxActualTensorQuadraticJets.jet_pair_exchange
