import AdS4CFT3.TwistedABJMAllCyclicSheets
/-! # CS determinant conservation for any bipartite collision cluster
Multiplying the actual microscopic Bethe equations of a selected
subset of each node, the same internal matter factors occur once
on each side. They cancel for true regular vacua, *even if their
limits vanish or diverge*. The external factors survive. This
identity is applied prior to taking a singular mass or radial limit. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {J:Type*}[Fintype J][DecidableEq J]

def innerLower (Y:Flavors)(x y:J→ℂ)(L U:Finset J):ℂ:=
  ∏i∈L,∏j∈U,matter Y (y j/x i)
def outsideLower (Y:Flavors)(x y:J→ℂ)(L U:Finset J):ℂ:=
  ∏i∈L,∏j∈univ\U,matter Y (y j/x i)
def outsideUpper (Y:Flavors)(x y:J→ℂ)(L U:Finset J):ℂ:=
  ∏j∈U,∏i∈univ\L,matter Y (y j/x i)

theorem all_cross_factors_nonzero {k:ℕ}{τ:ℂ}{Y:Flavors}{x y:J→ℂ}(S:solutions k τ Y x y):
    ∀i j,matter Y (y j/x i)≠0:=by
  intro i j eq
  have H:=S.1 i
  unfold lowRow at H
  have z:(∏l:J,matter Y (y l/x i))=0:=Finset.prod_eq_zero (Finset.mem_univ j) eq
  rw [z,mul_zero] at H;exact zero_ne_one H

theorem lower_cluster_product {k:ℕ}{τ:ℂ}{Y:Flavors}{x y:J→ℂ}(S:solutions k τ Y x y)(L U:Finset J):
    (∏i∈L,x i^k)*(innerLower Y x y L U*outsideLower Y x y L U)=1:=by
  have cut(i:J):(∏j∈U,matter Y (y j/x i))*(∏j∈univ\U,matter Y (y j/x i))=
      ∏j:J,matter Y (y j/x i):=by rw [mul_comm,Finset.prod_sdiff (subset_univ U)]
  calc
    _=∏i∈L,x i^k*((∏j∈U,matter Y (y j/x i))*(∏j∈univ\U,matter Y (y j/x i))):=by
      simp only [innerLower,outsideLower,prod_mul_distrib]
    _=1:=by
      simp only [cut]
      change (∏i∈L,lowRow k Y x y i)=1
      simp only [S.1,prod_const_one]

theorem upper_cluster_product {k:ℕ}{τ:ℂ}{Y:Flavors}{x y:J→ℂ}(S:solutions k τ Y x y)(L U:Finset J):
    τ^U.card*(∏j∈U,y j^k)*(innerLower Y x y L U*outsideUpper Y x y L U)=1:=by
  have cut(j:J):(∏i∈L,matter Y (y j/x i))*(∏i∈univ\L,matter Y (y j/x i))=
      ∏i:J,matter Y (y j/x i):=by rw [mul_comm,Finset.prod_sdiff (subset_univ L)]
  have flip:innerLower Y x y L U=∏j∈U,∏i∈L,matter Y (y j/x i):=Finset.prod_comm
  calc
    _=∏j∈U,τ*(y j^k*((∏i∈L,matter Y (y j/x i))*(∏i∈univ\L,matter Y (y j/x i)))):=by
      simp only [flip,outsideUpper,prod_mul_distrib,prod_const];ring
    _=1:=by
      simp only [cut]
      change (∏j∈U,highRow k τ Y x y j)=1
      simp only [S.2,prod_const_one]

theorem physical_cluster_det_conservation {k:ℕ}{τ:ℂ}{Y:Flavors}{x y:J→ℂ}
    (S:solutions k τ Y x y)(L U:Finset J):
    (∏i∈L,x i^k)*outsideLower Y x y L U=
      τ^U.card*(∏j∈U,y j^k)*outsideUpper Y x y L U:=by
  have I:innerLower Y x y L U≠0:=
    prod_ne_zero_iff.mpr (fun i _=>prod_ne_zero_iff.mpr (fun j _=>all_cross_factors_nonzero S i j))
  apply mul_right_cancel₀ I
  linear_combination lower_cluster_product S L U - upper_cluster_product S L U

theorem cluster_exact_common_scale {k:ℕ}{τ:ℂ}{Y:Flavors}{x y X Y₀:J→ℂ}{s:ℂ}
    (S:solutions k τ Y x y)(L U:Finset J)
    (NX:∀i∈L,x i=s*X i)(NY:∀j∈U,y j=s*Y₀ j):
    s^(k*L.card)*((∏i∈L,X i^k)*outsideLower Y x y L U)=
      s^(k*U.card)*(τ^U.card*(∏j∈U,Y₀ j^k)*outsideUpper Y x y L U):=by
  have replaceL:(∏i∈L,x i^k)=s^(k*L.card)*∏i∈L,X i^k:=by
    rw [show (∏i∈L,x i^k)=∏i∈L,(s*X i)^k from prod_congr rfl (fun i hi=>congrArg (·^k) (NX i hi))]
    simp [mul_pow,prod_mul_distrib,←pow_mul]
  have replaceU:(∏j∈U,y j^k)=s^(k*U.card)*∏j∈U,Y₀ j^k:=by
    rw [show (∏j∈U,y j^k)=∏j∈U,(s*Y₀ j)^k from prod_congr rfl (fun j hj=>congrArg (·^k) (NY j hj))]
    simp [mul_pow,prod_mul_distrib,←pow_mul]
  have h:=physical_cluster_det_conservation S L U
  rw [replaceL,replaceU] at h
  linear_combination h

#print axioms physical_cluster_det_conservation
#print axioms cluster_exact_common_scale
end AdS4CFT3.Twisted.CyclicSector

