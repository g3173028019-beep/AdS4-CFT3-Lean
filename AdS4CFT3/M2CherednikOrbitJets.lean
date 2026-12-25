import AdS4CFT3.M2CherednikOrbitSeparation
/-! # Complete first-jet interpolation on Weyl orbits, including collisions
A squared orbit separator kills both the value and the gradient on the
other orbit points. Group averaging then fits the prescribed cotangent
data exactly when momenta are constant on coincident color clusters.
Averaging over the actual stabilizer, not N!, is the normalization. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
variable {N:ℕ}
def localLinear (x y:Position N):State N:=∑i:Fin N,C (y i)*(X i-C (x i))
def anchoredJet (x y:Position N):State N:=localLinear x y*(orbitWindow x x)^2
def preserving (x:Position N):Finset (Group N):=univ.filter (fun g=>x∘g=x)
def averagedJet (x y:Position N):State N:=∑g:Group N,MvPolynomial.rename g (anchoredJet x y)
def calibratedJet (x y:Position N):State N:=C ((preserving x).card:ℂ)⁻¹*averagedJet x y
def clusterCompatible (x y:Position N):Prop:=∀i j,x i=x j→y i=y j

theorem derivative_linear (x y:Position N)(j:Fin N):pderiv j (localLinear x y)=C (y j):=by
  rw [localLinear,map_sum,Finset.sum_eq_single j]
  · simp [pderiv_C_mul]
  · intro i _ ne;simp [pderiv_C_mul,pderiv_X_of_ne ne]
  · simp

theorem linear_at_anchor (x y:Position N):MvPolynomial.eval x (localLinear x y)=0:=by
  simp [localLinear]

theorem anchored_on_orbit (x y:Position N)(g:Group N):
    MvPolynomial.eval (x∘g) (anchoredJet x y)=0:=by
  rw [anchoredJet,map_mul,map_pow,select_orbit x (x∘g) x (fun i=>belongs_to_levels x (g i))]
  by_cases same:x∘g=x
  · rw [same,linear_at_anchor,zero_mul]
  · rw [if_neg same];ring

theorem anchored_gradient (x y:Position N)(g:Group N)(j:Fin N):
    MvPolynomial.eval (x∘g) (pderiv j (anchoredJet x y))=if x∘g=x then y j else 0:=by
  rw [anchoredJet,pderiv_mul,pderiv_pow,derivative_linear]
  simp only [map_add,map_mul,map_pow,MvPolynomial.eval_C,
    select_orbit x (x∘g) x (fun i=>belongs_to_levels x (g i))]
  by_cases same:x∘g=x
  · simp [same,linear_at_anchor]
  · simp [same]

theorem relabeled_derivative (u:Position N)(g:Group N)(Q:State N)(i:Fin N):
    MvPolynomial.eval u (pderiv i (MvPolynomial.rename g Q))=
      MvPolynomial.eval (u∘g) (pderiv (g.symm i) Q):=by
  have h:=MvPolynomial.pderiv_rename g.injective (g.symm i) Q
  rw [g.apply_symm_apply] at h
  rw [h,MvPolynomial.eval_rename]

theorem averaged_invariant (x y:Position N):(averagedJet x y).IsSymmetric:=by
  intro h;rw [averagedJet,map_sum]
  simp only [MvPolynomial.rename_rename]
  exact Equiv.sum_comp (Equiv.mulLeft h) (fun g:Group N=>MvPolynomial.rename g (anchoredJet x y))

theorem calibrated_symmetric (x y:Position N):(calibratedJet x y).IsSymmetric:=by
  intro g;rw [calibratedJet,map_mul,MvPolynomial.rename_C,averaged_invariant x y g]

theorem anchor_is_zero (x y:Position N):MvPolynomial.eval x (calibratedJet x y)=0:=by
  simp only [calibratedJet,averagedJet,map_mul,map_sum,MvPolynomial.eval_rename,anchored_on_orbit,
    Finset.sum_const_zero,mul_zero]

theorem stabilizer_nonempty (x:Position N):(preserving x).Nonempty:=
  ⟨1,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem calibrated_gradient (x y:Position N)(compat:clusterCompatible x y)(i:Fin N):
    MvPolynomial.eval x (pderiv i (calibratedJet x y))=y i:=by
  rw [calibratedJet,pderiv_C_mul,map_mul,MvPolynomial.eval_C,averagedJet,map_sum,map_sum]
  simp only [relabeled_derivative,anchored_gradient]
  have correct(g:Group N)(e:x∘g=x):y (g.symm i)=y i:=by
    apply compat
    have z:=congrFun e (g.symm i);simpa only [Function.comp_apply,g.apply_symm_apply] using z.symm
  have sumEq:(∑g:Group N,if x∘g=x then y (g.symm i) else 0)=
      ((preserving x).card:ℂ)*y i:=by
    rw [←Finset.sum_filter]
    change (∑g∈preserving x,y (g.symm i))=_
    calc
      _ = ∑_g∈preserving x, y i := Finset.sum_congr rfl (fun g hg=>correct g (mem_filter.mp hg).2)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  rw [sumEq,←mul_assoc,inv_mul_cancel₀,one_mul]
  exact_mod_cast (card_pos.mpr (stabilizer_nonempty x)).ne'

theorem necessary_cluster_constraint {S:State N}(s:S.IsSymmetric)(x:Position N):
    clusterCompatible x (fun i=>MvPolynomial.eval x (pderiv i S)):=by
  intro i j same
  let g:Group N:=Equiv.swap i j
  have fix:x∘g=x:=by
    funext k;by_cases p:k=i
    · subst k;simpa [g] using same.symm
    · by_cases q:k=j
      · subst k;simpa [g] using same
      · simp [g,Equiv.swap_apply_of_ne_of_ne p q]
  have h:=relabeled_derivative x g S j
  rw [s g,fix] at h
  simpa [g] using h.symm

theorem complete_cluster_jet (x y:Position N):
    (∃S:State N,S.IsSymmetric ∧ MvPolynomial.eval x S=0 ∧
      ∀i,MvPolynomial.eval x (pderiv i S)=y i) ↔ clusterCompatible x y:=by
  constructor
  · rintro ⟨S,s,_,h⟩
    simpa only [h] using necessary_cluster_constraint s x
  · intro h;exact ⟨_,calibrated_symmetric x y,anchor_is_zero x y,calibrated_gradient x y h⟩

#print axioms complete_cluster_jet
end AdS4CFT3.M2CherednikPBW
