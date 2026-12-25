import AdS4CFT3.TwistedABJMGeneralComponentDegree
import AdS4CFT3.TwistedABJMFiniteCollisionRows
/-! # Exact external determinant equation for each finite chiral component

Use the original regular Bethe rows to cancel every internal
matter link before taking the limit. This remains valid however
singular the links become and for unbalanced components.
In the finite nonzero limit all exterior links stay regular by
the actual four-divisor component definition. Therefore each
individual component obeys a finite CS determinant identity,
retaining both exterior products and the difference between
lower and upper cardinalities. This is the arbitrary-chemical
generalization of the paired finite collision component
balance, not the radial escape equal-rank constraint. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {J:Type*}[Fintype J][DecidableEq J]
variable {ι:Type*}{F:Filter ι}[NeBot F]

def finiteHomogeneousLower(Y:Flavors)(ξ η:J→ℂ)(L U:Finset J):ℂ:=
  ∏i∈L,∏j∈univ\U,homogeneousLink Y (ξ i) (η j)
def finiteHomogeneousUpper(Y:Flavors)(ξ η:J→ℂ)(L U:Finset J):ℂ:=
  ∏j∈U,∏i∈univ\L,homogeneousLink Y (ξ i) (η j)

theorem finite_exterior_products_converge
    {Y₀:Flavors}(Y:ι→Flavors)(HY:Tendsto Y F (𝓝 Y₀))
    (x y:ι→J→ℂ)(ξ η:J→ℂ)
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (nx:∀i,ξ i≠0)(L U:Finset J)
    (EL:∀i∈L,∀j∈univ\U,regularEdge Y₀ (ξ i) (η j))
    (EU:∀j∈U,∀i∈univ\L,regularEdge Y₀ (ξ i) (η j)):
    Tendsto (fun t=>outsideLower (Y t) (x t) (y t) L U) F
      (𝓝 (finiteHomogeneousLower Y₀ ξ η L U))∧
    Tendsto (fun t=>outsideUpper (Y t) (x t) (y t) L U) F
      (𝓝 (finiteHomogeneousUpper Y₀ ξ η L U)):=by
  have pair(i j:J)(R:regularEdge Y₀ (ξ i) (η j)):
      Tendsto (fun t=>matter (Y t) (y t j/x t i)) F (𝓝 (homogeneousLink Y₀ (ξ i) (η j))):=by
    apply (link_limit HY (NX i) (NZ j) R).congr'
    have E:∀ᶠt in F,x t i≠0:=(NX i).eventually_ne (nx i)
    filter_upwards [E] with t T
    exact homogeneousLink_is_actual _ T
  exact ⟨tendsto_finsetProd L (fun i hi=>tendsto_finsetProd _ (fun j hj=>pair i j (EL i hi j hj))),
    tendsto_finsetProd U (fun j hj=>tendsto_finsetProd _ (fun i hi=>pair i j (EU j hj i hi)))⟩

theorem true_finite_general_cluster_det
    {Y₀:Flavors}{k:ℕ}{τ:ℂ}(Y:ι→Flavors)(HY:Tendsto Y F (𝓝 Y₀))
    (x y:ι→J→ℂ)(ξ η:J→ℂ)
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (nx:∀i,ξ i≠0)(L U:Finset J)
    (EL:∀i∈L,∀j∈univ\U,regularEdge Y₀ (ξ i) (η j))
    (EU:∀j∈U,∀i∈univ\L,regularEdge Y₀ (ξ i) (η j)):
    (∏i∈L,(ξ i)^k)*finiteHomogeneousLower Y₀ ξ η L U=
      τ^U.card*(∏j∈U,(η j)^k)*finiteHomogeneousUpper Y₀ ξ η L U:=by
  obtain ⟨LC,UC⟩:=finite_exterior_products_converge Y HY x y ξ η NX NZ nx L U EL EU
  have P:=tendsto_finsetProd L (fun i _=>(NX i).pow k)
  have Q:=tendsto_finsetProd U (fun j _=>(NZ j).pow k)
  have A:=P.mul LC
  have B: Tendsto (fun t=>τ^U.card*(∏j∈U,(y t j)^k)*outsideUpper (Y t) (x t) (y t) L U) F
      (𝓝 (τ^U.card*(∏j∈U,(η j)^k)*finiteHomogeneousUpper Y₀ ξ η L U)):=
    (tendsto_const_nhds.mul Q).mul UC
  exact tendsto_nhds_unique A (B.congr' (S.mono (fun t h=>(physical_cluster_det_conservation h L U).symm)))

theorem actual_general_finite_component_det
    {Y₀:Flavors}(ny:∀a,Y₀ a≠0){k:ℕ}{τ:ℂ}(Y:ι→Flavors)(HY:Tendsto Y F (𝓝 Y₀))
    (x y:ι→J→ℂ)(ξ η:J→ℂ)
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (nx:∀i,ξ i≠0)(c:Component Y₀ ξ η):
    let L:=lowerComponent Y₀ ξ η c
    let U:=upperComponent Y₀ ξ η c
    (∏i∈L,(ξ i)^k)*finiteHomogeneousLower Y₀ ξ η L U=
      τ^U.card*(∏j∈U,(η j)^k)*finiteHomogeneousUpper Y₀ ξ η L U:=by
  dsimp only
  exact true_finite_general_cluster_det Y HY x y ξ η NX NZ S nx _ _
    (fun i hi j hj=>component_lower_exterior ny ξ η c hi hj)
    (fun j hj i hi=>component_upper_exterior ny ξ η c hj hi)

theorem actual_component_exterior_factors_nonzero
    {Y:Flavors}(ny:∀a,Y a≠0)(ξ η:J→ℂ)(c:Component Y ξ η):
    let L:=lowerComponent Y ξ η c
    let U:=upperComponent Y ξ η c
    finiteHomogeneousLower Y ξ η L U≠0∧finiteHomogeneousUpper Y ξ η L U≠0:=by
  dsimp only
  constructor
  · exact prod_ne_zero_iff.mpr (fun i hi=>prod_ne_zero_iff.mpr (fun j hj=>
      regular_link_nonzero ny (component_lower_exterior ny ξ η c hi hj)))
  · exact prod_ne_zero_iff.mpr (fun j hj=>prod_ne_zero_iff.mpr (fun i hi=>
      regular_link_nonzero ny (component_upper_exterior ny ξ η c hj hi)))

#print axioms actual_general_finite_component_det
#print axioms actual_component_exterior_factors_nonzero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
