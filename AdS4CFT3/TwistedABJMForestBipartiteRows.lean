import AdS4CFT3.TwistedABJMAllCyclicSheets
import AdS4CFT3.TwistedABJMForestLayout
/-! # Actual ABJM rows on separately labeled balanced forest nodes
The local path decomposition naturally gives different dependent
finite color types to each gauge node. This is not a change of
microscopic equations: transporting each node independently to
Fin N gives exactly the original all-pair ABJM row product and
all-pair numerator/denominator regularity. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset Complex

variable {L U:Type*}[Fintype L][Fintype U]

def lowForestRow(k:ℕ)(Y:Flavors)(x:L→ℂ)(y:U→ℂ)(i:L):ℂ:=
  x i^k*∏j:U,matter Y (y j/x i)
def highForestRow(k:ℕ)(τ:ℂ)(Y:Flavors)(x:L→ℂ)(y:U→ℂ)(j:U):ℂ:=
  τ*(y j^k*∏i:L,matter Y (y j/x i))
def forestSolutions(k:ℕ)(τ:ℂ)(Y:Flavors)(x:L→ℂ)(y:U→ℂ):Prop:=
  (∀i,lowForestRow k Y x y i=1)∧∀j,highForestRow k τ Y x y j=1
def forestRegular(Y:Flavors)(x:L→ℂ)(y:U→ℂ):Prop:=
  (∀i,x i≠0)∧(∀j,y j≠0)∧∀i j,regular Y (y j/x i)

theorem lower_original_relabel {J:Type*}[Fintype J](e:J≃L)(f:J≃U)
    (k:ℕ)(Y:Flavors)(x:L→ℂ)(y:U→ℂ)(i:J):
    lowRow k Y (x∘e) (y∘f) i=lowForestRow k Y x y (e i):=by
  unfold lowForestRow lowRow
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp f (fun j=>matter Y (y j/x (e i)))]

theorem upper_original_relabel {J:Type*}[Fintype J](e:J≃L)(f:J≃U)
    (k:ℕ)(τ:ℂ)(Y:Flavors)(x:L→ℂ)(y:U→ℂ)(j:J):
    highRow k τ Y (x∘e) (y∘f) j=highForestRow k τ Y x y (f j):=by
  unfold highForestRow highRow
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp e (fun i=>matter Y (y (f j)/x i))]

theorem original_solutions_iff_forest {J:Type*}[Fintype J](e:J≃L)(f:J≃U)
    (k:ℕ)(τ:ℂ)(Y:Flavors)(x:L→ℂ)(y:U→ℂ):
    solutions k τ Y (x∘e) (y∘f)↔forestSolutions k τ Y x y:=by
  constructor
  · intro H;constructor
    · intro i
      have E:=H.1 (e.symm i)
      rw [lower_original_relabel,Equiv.apply_symm_apply] at E
      exact E
    · intro j
      have E:=H.2 (f.symm j)
      rw [upper_original_relabel,Equiv.apply_symm_apply] at E
      exact E
  · intro H;constructor
    · intro i;rw [lower_original_relabel];exact H.1 _
    · intro j;rw [upper_original_relabel];exact H.2 _

theorem original_regular_iff_forest {J:Type*}[Fintype J](e:J≃L)(f:J≃U)
    (Y:Flavors)(x:L→ℂ)(y:U→ℂ):
    configurationRegular Y (x∘e) (y∘f)↔forestRegular Y x y:=by
  constructor
  · intro H
    refine ⟨fun i=>?_,fun j=>?_,fun i j=>?_⟩
    · simpa only [Function.comp_apply,Equiv.apply_symm_apply] using H.1 (e.symm i)
    · simpa only [Function.comp_apply,Equiv.apply_symm_apply] using H.2.1 (f.symm j)
    · simpa only [Function.comp_apply,Equiv.apply_symm_apply] using H.2.2 (e.symm i) (f.symm j)
  · intro H
    exact ⟨fun i=>H.1 (e i),fun j=>H.2.1 (f j),fun i j=>H.2.2 (e i) (f j)⟩

namespace Shape
variable {C:Type*}[Fintype C](S:Shape C){N:ℕ}
def lowerColorEquiv (H:S.totalLower=N):Fin N≃S.LowerVertices:=
  (Fintype.equivFinOfCardEq (S.lower_vertex_card.trans H)).symm
def upperColorEquiv (H:S.totalUpper=N):Fin N≃S.UpperVertices:=
  (Fintype.equivFinOfCardEq (S.upper_vertex_card.trans H)).symm

theorem actual_balanced_forest_is_original (H:S.totalLower=N)(K:S.totalUpper=N)
    (k:ℕ)(τ:ℂ)(Y:Flavors)(x:S.LowerVertices→ℂ)(y:S.UpperVertices→ℂ):
    (solutions k τ Y (x∘S.lowerColorEquiv H) (y∘S.upperColorEquiv K)∧
      configurationRegular Y (x∘S.lowerColorEquiv H) (y∘S.upperColorEquiv K))↔
      forestSolutions k τ Y x y∧forestRegular Y x y:=by
  rw [original_solutions_iff_forest,original_regular_iff_forest]

end Shape
#print axioms original_solutions_iff_forest
#print axioms original_regular_iff_forest
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

