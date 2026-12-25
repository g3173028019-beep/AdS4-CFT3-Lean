import AdS4CFT3.DibaryonExcitedMatch
import AdS4CFT3.MonopoleWeakCharge
/-! Genuine full-Cartan test of determinant dressings. Inputs: the product
U(N)_k × U(N)_{−k} global form, integer magnetic cocharacters, standard
classical CS electric weight ±k m, no other charged insertions. This is
not a no-go statement for Wilson endpoints, a quotient gauge group or
additional matter dressing. -/
noncomputable section
namespace AdS4CFT3.DibaryonCartanDressing
open ABJM Complex Matrix
open scoped BigOperators ComplexConjugate
abbrev Flux (N:ℕ):=Fin N→ℤ
abbrev Torus (N:ℕ):=Fin N→Circle
def χ {N:ℕ} (w:Flux N) (g:Torus N):ℂ:=∏i,(g i:ℂ)^(w i)
theorem add {N:ℕ} (p q:Flux N) (g:Torus N):
    χ (fun i=>p i+q i) g=χ p g*χ q g:=by simp [χ,zpow_add₀ (Circle.coe_ne_zero _),Finset.prod_mul_distrib]
theorem trivial_iff {N:ℕ} (w:Flux N):(∀g:Torus N,χ w g=1)↔∀i,w i=0:=by
  constructor
  · intro h i;by_contra hn
    obtain ⟨g,hg⟩:=MonopoleWeakCharge.separate hn
    let e:Torus N:=fun b=>if b=i then g else 1
    have C:χ w e=(g:ℂ)^(w i):=by
      calc
        χ w e=(e i:ℂ)^(w i):=Finset.prod_eq_single i (fun b _ hb=>by simp only [e,if_neg hb,Circle.coe_one,_root_.one_zpow]) (by simp)
        _=(g:ℂ)^(w i):=by simp [e]
    exact hg (C.symm.trans (h e))
  · intro h g;simp [χ,h]
theorem one {N:ℕ} (w:Flux N):χ w (fun _=>1)=1:=by simp [χ]
def detChar {N:ℕ} (g h:Torus N):ℂ:=(phaseUnitary g).val.det*conj (phaseUnitary h).val.det
theorem actual_determinants {N:ℕ} (g h:Torus N):
    detChar g h=(∏i,(g i:ℂ))*(∏i,(h i:ℂ)⁻¹):=by
  simp only [detChar,phaseUnitary,Matrix.det_diagonal,map_prod];congr 1
  exact Finset.prod_congr rfl fun i _=> (Circle.coe_inv_eq_conj (h i)).symm.trans (Circle.coe_inv (h i))
def monopole {N:ℕ} (k:ℕ) (l r:Flux N) (g h:Torus N):ℂ:=
  χ (fun i=>(k:ℤ)*l i) g*χ (fun i=> -((k:ℤ)*r i)) h
def residual {N:ℕ} (k q:ℕ) (l r:Flux N) (g h:Torus N):ℂ:=(detChar g h)^q*monopole k l r g h
theorem weights {N:ℕ} (k q:ℕ) (l r:Flux N) (g h:Torus N):
    residual k q l r g h=χ (fun i=>(q:ℤ)+k*l i) g*χ (fun i=> -(q:ℤ)+ -((k:ℤ)*r i)) h:=by
  have E:(∏i,(h i:ℂ)⁻¹)^q=∏i,(h i:ℂ)^(-(q:ℤ)):=by rw [←Finset.prod_pow];simp only [_root_.zpow_neg,zpow_natCast,inv_pow]
  rw [residual,actual_determinants,monopole,add,add,mul_pow];simp only [χ,zpow_natCast,Finset.prod_pow];rw [←E];ring
def Cancels {N:ℕ} (k q:ℕ) (l r:Flux N):Prop:=∀g h,residual k q l r g h=1
theorem pointwise {N:ℕ} (k q:ℕ) (l r:Flux N):
    Cancels k q l r↔∀i,(k:ℤ)*l i= -(q:ℤ) ∧ (k:ℤ)*r i= -(q:ℤ):=by
  constructor
  · intro H
    have L:∀g,χ (fun i=>(q:ℤ)+k*l i) g=1:=by intro g;simpa only [weights,one,mul_one] using H g (fun _=>1)
    have R:∀h,χ (fun i=> -(q:ℤ)+ -((k:ℤ)*r i)) h=1:=by intro h;simpa only [weights,one,one_mul] using H (fun _=>1) h
    intro i;have a:=(trivial_iff _).mp L i;have b:=(trivial_iff _).mp R i;constructor <;> omega
  · intro H g h
    have A:= (trivial_iff (fun i=>(q:ℤ)+k*l i)).mpr (fun i=>show _ from by rw [(H i).1];ring)
    have B:=(trivial_iff (fun i=> -(q:ℤ)+ -((k:ℤ)*r i))).mpr (fun i=>show _ from by rw [(H i).2];ring)
    rw [weights,A g,B h,one_mul]
theorem exists_iff {N:ℕ} (hN:0<N) (k q:ℕ):
    (∃l r:Flux N,Cancels k q l r)↔k∣q:=by
  constructor
  · rintro ⟨l,r,H⟩
    have X:=((pointwise k q _ _).mp H ⟨0,hN⟩).1
    apply Int.natCast_dvd_natCast.mp;refine ⟨-l ⟨0,hN⟩,?_⟩;rw [mul_neg,X,neg_neg]
  · rintro ⟨d,hd⟩;refine ⟨fun _=> -(d:ℤ),fun _=> -(d:ℤ),(pointwise k q _ _).mpr ?_⟩
    intro i;subst q;push_cast;constructor <;> ring
theorem one_only {N:ℕ} (hN:0<N) (k:ℕ):
    (∃l r:Flux N,Cancels k 1 l r)↔k=1:=by rw [exists_iff hN];exact Nat.dvd_one
theorem multiple {N:ℕ} (k:ℕ):Cancels k k (fun _:Fin N=> -1) (fun _=> -1):=by rw [pointwise];intro i;simp
/-- The test on total U(1) charge alone misses an obstruction. -/
theorem center_is_weaker:(2:ℕ)∣2*1 ∧ ¬∃l r:Flux 2,Cancels 2 1 l r:=by
  constructor;· decide
  rw [one_only (by decide)];decide
end AdS4CFT3.DibaryonCartanDressing
#print axioms AdS4CFT3.DibaryonCartanDressing.actual_determinants
#print axioms AdS4CFT3.DibaryonCartanDressing.pointwise
#print axioms AdS4CFT3.DibaryonCartanDressing.exists_iff
