import AdS4CFT3.D4FluxUnitaryFundamentalPieri
import Mathlib.Data.Fin.Rev

/-! # Determinant charge in a residual unitary block selects complementary diagrams

A common magnetic eigenvalue gives a determinant-character twist
of the residual compact U(l) Haar integral. If the two scalar
species are decomposed in dominant Schur waves, a rectangular
charge p selects precisely dual diagrams, λᵢ+μ_{l+1−i}=p, with
multiplicity one after the Weyl divisor. The statement uses the
alternating-polynomial identity defining each Schur wave instead
of dividing by a Vandermonde, so it includes coincident holonomies.
It is a compact character selection rule, not by itself a claim
that a physical interacting trace admits a Cauchy decomposition. -/
noncomputable section
namespace AdS4CFT3.D4FluxRectangularColorPairing
open MeasureTheory
open scoped ComplexConjugate
open D4FluxIndexHaarProjection (character char_add char_zero probability)
open D4FluxResidualWeylAlternant (Cartan Charge Perm alt real_sign sgn staircase permute subtract regular orthogonality)
open D4FluxUnitaryBlockDenominator (block fourier)
def determinant {n:ℕ} (a:ℤ) (x:Cartan n):ℂ:=character (fun _=>a) x
def affine {n:ℕ} (p:ℤ) (w:Charge n):Charge n:=fun i=>p-w i.rev
def shifted {n:ℕ} (w:Charge n):Charge n:=staircase n+w
def Schur {n:ℕ} (w:Charge n) (S:Cartan n→ℂ):Prop:=∀x,S x*alt (staircase n) x=alt (shifted w) x
theorem add_charge {n:ℕ} (a b:ℤ) (x:Cartan n):determinant (a+b) x=determinant a x*determinant b x:=
  char_add (fun _=>a) (fun _=>b) x
theorem negative {n:ℕ} (a:ℤ) (x:Cartan n):conj (determinant a x)=determinant (-a) x := by
  simp [determinant,character,AddCircle.fourier_neg]
theorem twist {n:ℕ} (a:ℤ) (c:Charge n) (x:Cartan n):
    alt (fun i=>a-c i) x=determinant a x*conj (alt c x) := by
  simp only [alt,map_sum,map_mul,real_sign,Finset.mul_sum];apply Finset.sum_congr rfl;intro π _
  have E:permute (fun i=>a-c i) π=(fun _=>a)-permute c π:=rfl
  rw [E,subtract];unfold determinant;ring
theorem permutation {n:ℕ} (π:Perm n) (c:Charge n) (x:Cartan n):
    alt (c ∘ π) x=sgn π*alt c x := by
  rw [D4FluxResidualWeylAlternant.matrix,D4FluxResidualWeylAlternant.matrix]
  exact Matrix.det_permute π (Matrix.of (fun i j:Fin n=>RankOneBF.ch (c i) (x j)))
theorem reflect {n:ℕ} (a:ℤ) (c:Charge n) (x:Cartan n):
    alt (affine a c) x=sgn (Fin.revPerm (n:=n))*determinant a x*conj (alt c x) := by
  calc
    _=alt ((fun i=>a-c i) ∘ Fin.revPerm) x:=rfl
    _=_:=by rw [permutation,twist,mul_assoc]
theorem double {n:ℕ} (p:ℤ) (c:Charge n):affine p (affine p c)=c := by funext i;simp [affine]
theorem shifted_affine {n:ℕ} (p:ℤ) (c:Charge n):
    shifted (affine p c)=affine (p+((n:ℤ)-1)) (shifted c) := by
  funext i;change (i.val:ℤ)+(p-c i.rev)=p+((n:ℤ)-1)-((i.rev.val:ℤ)+c i.rev)
  change (i.val:ℤ)+(p-c i.rev)=p+((n:ℤ)-1)-(((n-(i.val+1):ℕ):ℤ)+c i.rev)
  rw [Nat.cast_sub (by omega:i.val+1≤n)];push_cast;ring
theorem vacuum_affine (n:ℕ):affine ((n:ℤ)-1) (staircase n)=staircase n := by
  funext i;change (n:ℤ)-1-(((n-(i.val+1):ℕ):ℤ))=(i.val:ℤ)
  rw [Nat.cast_sub (by omega:i.val+1≤n)];push_cast;ring
theorem reverse_vacuum {n:ℕ} (x:Cartan n):
    conj (alt (staircase n) x)=sgn (Fin.revPerm (n:=n))*determinant (-((n:ℤ)-1)) x*alt (staircase n) x := by
  have E:=congrArg (fun z:ℂ=>conj z) (reflect ((n:ℤ)-1) (staircase n) x)
  simpa only [vacuum_affine,map_mul,real_sign,negative,starRingEnd_self_apply] using E
theorem reflect_schur {n:ℕ} (p:ℤ) (c:Charge n) (S:Cartan n→ℂ) (H:Schur c S) (x:Cartan n):
    conj (alt (shifted (affine p c)) x)=determinant (-p) x*S x*conj (alt (staircase n) x) := by
  rw [shifted_affine,reflect,map_mul,map_mul,real_sign,negative,starRingEnd_self_apply,neg_add,add_charge,←H x,reverse_vacuum];ring
theorem affine_order {n:ℕ} (p:ℤ) (c:Charge n) (M:Monotone c):Monotone (affine p c) := by
  intro i j h;unfold affine;apply sub_le_sub_left;apply M;exact Fin.rev_le_rev.mpr h
theorem shifted_regular {n:ℕ} (c:Charge n) (M:Monotone c):StrictMono (shifted c) := by
  intro i j h;exact add_lt_add_of_lt_of_le (regular n h) (M h.le)
theorem criterion {n:ℕ} (p:ℤ) (a b:Charge n):shifted b=shifted (affine p a) ↔∀i,b i+a i.rev=p := by
  constructor
  · intro E i;have h:=congrFun E i;change staircase n i+b i=staircase n i+(p-a i.rev) at h;omega
  · intro H;funext i;change staircase n i+b i=staircase n i+(p-a i.rev);have e:=H i;omega
theorem pair {n:ℕ} (p:ℤ) (a b:Charge n) (A:Monotone a) (B:Monotone b) (S T:Cartan n→ℂ)
    (HS:Schur a S) (HT:Schur b T):
    (∫x,determinant (-p) x*block x*S x*T x ∂probability (Fin n))=
      if ∀i,b i+a i.rev=p then (n.factorial:ℂ) else 0 := by
  classical
  have E (x:Cartan n):determinant (-p) x*block x*S x*T x=
      alt (shifted b) x*conj (alt (shifted (affine p a)) x):=by
    rw [D4FluxUnitaryBlockDenominator.fourier,←HT x,reflect_schur p a S HS];ring
  simp_rw [E];rw [orthogonality _ _ (shifted_regular b B) (shifted_regular _ (affine_order p a A))]
  simp only [criterion]
end AdS4CFT3.D4FluxRectangularColorPairing
#print axioms AdS4CFT3.D4FluxRectangularColorPairing.pair
