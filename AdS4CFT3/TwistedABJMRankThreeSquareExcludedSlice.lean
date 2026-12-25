import AdS4CFT3.TwistedABJMRankThreeIsolatedSquareLimit
import AdS4CFT3.TwistedABJMQuotientRootRealization
/-! # A genuine principal slice excludes the isolated rank-three square
At k=1, τ=1, the actual global determinant at an isolated
rank-three square fixes the exterior mutual ratio to
(Y₀Y₁)⁻¹. If Y₂=Y₀Y₁ (equivalently θ₂=θ₀+θ₁ on the
positive principal chamber), this ratio is a true numerator
divisor. But the two exterior rows were proved entirely
matter-regular. Thus an isolated four-flavor square cannot
arise on this physical principal slice. Other non-isolated
collisions are not excluded. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset
variable {ι:Type*}{F:Filter ι}[NeBot F]

theorem principal_level_one_exterior_ratio_singular
    {θ:Angles}(E:θ 2=θ 0+θ 1){r:ℂ}
    (P:1^3*(phaseFugacity θ 0*phaseFugacity θ 1)^1*r^1=1):
    ¬regular (phaseFugacity θ) r:=by
  let Y:=phaseFugacity θ
  have eq:Y 2=Y 0*Y 1:=by
    unfold Y phaseFugacity
    rw [E,Complex.ofReal_add,mul_add,Complex.exp_add]
  have C:(Y 0*Y 1)*r=1:=by simpa using P
  intro R
  apply R.1
  change (1-Y 2*r)*(1-Y 3*r)=0
  rw [eq,C,sub_self,zero_mul]

theorem no_actual_isolated_rank_three_square_on_slice
    (L:AlternatingSquareLabels 3)(Y:ι→Flavors)(x y:ι→Fin 3→ℂ)
    {θ:Angles}(P:principalAngles θ)(E:θ 2=θ 0+θ 1)
    (ξ η:Fin 3→ℂ)(H:L.IsolatedBoundary (phaseFugacity θ) ξ η)
    (HY:Tendsto Y F (𝓝 (phaseFugacity θ)))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    (S:∀ᶠt in F,solutions 1 1 (Y t) (x t) (y t)):False:=by
  obtain ⟨e,f,_,_,A,_,_,_,T,_,_⟩:=actual_rank_three_isolated_square_exterior L 1 1 one_ne_zero
    Y x y P ξ η H HY NX NZ B R S
  exact principal_level_one_exterior_ratio_singular E T
    (homogeneous_edge_implies_ratio_regular (H.nx e) (A f))

def exemplarSquareExcludedAngles:Angles:=![1/12,1/6,1/4,1/2]

theorem exemplar_square_excluded_angles_principal:principalAngles exemplarSquareExcludedAngles:=by
  constructor
  · intro a;fin_cases a <;>norm_num [exemplarSquareExcludedAngles]
  · rw [Fin.sum_univ_four];norm_num [exemplarSquareExcludedAngles]

theorem exemplar_square_excluded_angles_slice:
    exemplarSquareExcludedAngles 2=exemplarSquareExcludedAngles 0+exemplarSquareExcludedAngles 1:=by
  norm_num [exemplarSquareExcludedAngles]

#print axioms no_actual_isolated_rank_three_square_on_slice
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
