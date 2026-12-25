import AdS4CFT3.D4FluxCriticalGNOOscillators
import AdS4CFT3.D4FluxIndexWeylRelabel
import AdS4CFT3.D4FluxRankTwoGroundCharacter

/-! # Both active scalar polarization factors of a positive unit monopole

The two active k-threshold bosons both carry the same color
holonomy. Each has its own independent nonnegative occupancy, with
the flavor weights r and r⁻¹. Taking coefficient k of their finite
geometric factors yields the complete SU(2) character χₖ times the
k-fold bifundamental holonomy, including the r=1 limit and without
division by the SU(2) Weyl denominator. -/
noncomputable section
namespace AdS4CFT3.D4FluxUnitChargeScalarPair
open Polynomial (C X)
open D4FluxNonabelianOrdinaryIndexShell (Flux Modes entry cost maxOcc letter)
open D4FluxAnyRankResidualWeylIntegral (Color)
open D4FluxIndexHaarProjection (Holonomy edge character at_edge)
open D4FluxSaturatedMagneticDeterminant (slack)
open D4FluxCriticalGNOOscillators (classification positive_matter)
open D4FluxFirstMagneticIndexWindow (up)
open D4FluxAbelianAllOrderFock (Local cap deg includeAtom fermion flav charge1)
open D4FluxRankTwoGroundCharacter (chi hom)
def boson (d:ℕ) (u:ℂ):Polynomial ℂ:=∑j∈Finset.range (d+1),C (u^j)*X^j
def h {n:ℕ} (x:Holonomy (Color (n+1))):ℂ:=character (edge (true,0) (false,0) 1) x
def cell (n d:ℕ) (f:Bool):Fin (n+1)×Fin (n+1)×Local d:=(0,0,true,false,f,0)
theorem distinct (n d:ℕ):cell n d false≠cell n d true:=by simp [cell]
theorem degree (d:ℕ) (u:ℂ) (i:ℕ):(boson d u).coeff i=if i≤d then u^i else 0 := by
  rw [boson,Polynomial.finsetSum_coeff];simp only [Polynomial.coeff_C_mul_X_pow];simp [Nat.lt_succ_iff]
theorem pair (k:ℕ) (r x:ℂ):((boson k (r*x))*(boson k (r⁻¹*x))).coeff k=chi k r*x^k := by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>(boson k (r*x)).coeff i*(boson k (r⁻¹*x)).coeff j)]
  simp only [chi,hom,Finset.sum_mul];apply Finset.sum_congr rfl;intro i hi
  have I:i≤k:=by simpa using hi
  rw [degree,degree,if_pos I,if_pos (Nat.sub_le _ _),mul_pow,mul_pow]
  calc
    _=(r^i*(r⁻¹)^(k-i))*x^(i+(k-i)):=by rw [pow_add];ring
    _=_:=by rw [Nat.add_sub_of_le I]
theorem active_cell {n d:ℕ} (a:Fin (n+1)×Fin (n+1)×Local d):
    slack (up n) (up n) (.inl a)=0 ↔ ∃b:Bool,a=cell n d b := by
  rcases a with ⟨i,j,o,f,b,u⟩;rw [classification,positive_matter];constructor
  · rintro ⟨rfl,rfl,rfl,rfl,U⟩;have e:u=0:=Fin.ext U;subst u;exact ⟨b,rfl⟩
  · rintro ⟨w,e⟩;simp [cell] at e;rcases e with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩;simp
theorem factor {n:ℕ} (d:ℕ) (r s:ℂ) (x:Holonomy (Color (n+1))) (b:Bool):
    (∑j,entry (up n) (up n) r s x (.inl (cell n d b)) j)=boson d ((if b then r else r⁻¹)*h x) := by
  rw [D4FluxIndexWeylRelabel.factor]
  simp [D4FluxIndexWeylRelabel.ordinaryFactor,boson,cell,h,entry,maxOcc,cost,letter,D4FluxNonabelianOrdinaryIndexShell.gauge,
    cap,deg,includeAtom,fermion,flav,charge1,D4FluxAbelianIndexOneLoop.kind]
open Classical in
theorem product (n d:ℕ) (r s:ℂ) (x:Holonomy (Color (n+1))):
    (∏a:Fin (n+1)×Fin (n+1)×Local d,if slack (up n) (up n) (.inl a)=0 then ∑j,entry (up n) (up n) r s x (.inl a) j else 1)=
       boson d (r*h x)*boson d (r⁻¹*h x) := by
  classical
  let S:Finset (Fin (n+1)×Fin (n+1)×Local d):={cell n d true,cell n d false}
  have A (b:Bool):slack (up n) (up n) (.inl (cell n d b))=0:=(active_cell _).2 ⟨b,rfl⟩
  rw [←Finset.prod_subset (Finset.subset_univ S)]
  · simp [S,A,factor,distinct,Ne.symm (distinct n d)]
  · intro a _ ne
    have H:slack (up n) (up n) (.inl a)≠0:=by
      intro z;obtain ⟨b,rfl⟩:=(active_cell _).1 z;cases b <;>simp [S] at ne
    rw [if_neg H]
end AdS4CFT3.D4FluxUnitChargeScalarPair
#print axioms AdS4CFT3.D4FluxUnitChargeScalarPair.product
#print axioms AdS4CFT3.D4FluxUnitChargeScalarPair.pair
