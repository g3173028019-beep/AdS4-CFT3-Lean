import AdS4CFT3.TwistedABJMSimpleChiralRepeatedRowsGeneral
import AdS4CFT3.TwistedABJMTwoNodeChiralOrientationRigid
import AdS4CFT3.TwistedABJMRankThreeFiveActiveExclusion
/-! # Generic principal repeated simple chiral phases in every orientation

The actual two same-chirality doublets can be interchanged
without changing regular moving Bethe solutions or any
genuine matter link. The true finite-limit derivative
criterion therefore applies separately in every orientation.
Any actual simple zero and pole pair can thus be
oriented to flavor 2 zero and flavor 1 pole. The arbitrary-rank
true repeated-root row coefficient theorem yields the real
phase condition in the original chemistry, because the CS
power and twist are unaffected by the reorientation. -/
noncomputable section
open scoped Classical ComplexConjugate Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial Filter
variable {J:Type*}[Fintype J][DecidableEq J]

theorem orientDoublets_zero_flavor_two(Y:Flavors)(a b:Bool):
    orientDoublets Y (!a) b 2=Y (if b then 3 else 2):=by
  cases a<;>cases b<;>rfl

theorem orientDoublets_pole_flavor_one(Y:Flavors)(a b:Bool):
    orientDoublets Y (!a) b 1=Y (if a then 1 else 0):=by
  cases a<;>cases b<;>rfl

theorem generic_repeated_lower_simple_common_radius_phase
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {k:ℕ}{η:J→ℂ}{z:ℂ}(nz:z≠0)(ρ:∀j,‖η j‖=‖z‖)
    {u v:J}(ne:u≠v)
    (N:edgeNum (phaseFugacity θ) z (η u)=0)
    (D:edgeDen (phaseFugacity θ) z (η v)=0)
    (H:∀j∈(univ\{u,v}:Finset J),regularEdge (phaseFugacity θ) z (η j))
    (S:∀l u:Bool,(lowerRowPolynomial k (orientDoublets (phaseFugacity θ) l u) η).derivative.eval z=0):
    conj (z^k)=z^k:=by
  let Y:=phaseFugacity θ
  obtain ⟨b,B⟩:=edgeNum_zero_as_bool N
  obtain ⟨a,C⟩:=edgeDen_zero_as_bool D
  let V:=orientDoublets Y (!a) b
  have B':z=V 2*η u:=by dsimp only [V];rw [orientDoublets_zero_flavor_two];exact B
  have C':V 1*z=η v:=by dsimp only [V];rw [orientDoublets_pole_flavor_one];exact C.symm
  have R:=generic_oriented_square_flavors_regular P A (!a) b
  have U0:∀f:Fin 4,‖phaseFugacity θ f‖=1:=fun f=>by
    simp [phaseFugacity,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have U:∀f:Fin 4,‖V f‖=1:=chemical_unit_orient U0 (!a) b
  have Q:∀j∈(univ\{u,v}:Finset J),regularEdge V z (η j):=by
    intro j hj
    simpa only [V,orientDoublets_edge_regular] using H j hj
  have S':(lowerRowPolynomial k V η).derivative.eval z=0:=S (!a) b
  exact repeated_lower_simple_pair_common_radius_phase R U nz ρ ne B' C' Q S'

theorem generic_repeated_upper_simple_common_radius_phase
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {k:ℕ}{τ:ℂ}{ξ:J→ℂ}{z:ℂ}(nz:z≠0)(nx:∀i,ξ i≠0)(ρ:∀i,‖ξ i‖=‖z‖)
    {u v:J}(ne:u≠v)
    (N:edgeNum (phaseFugacity θ) (ξ u) z=0)
    (D:edgeDen (phaseFugacity θ) (ξ v) z=0)
    (H:∀i∈(univ\{u,v}:Finset J),regularEdge (phaseFugacity θ) (ξ i) z)
    (S:∀l u:Bool,(upperRowPolynomial k τ (orientDoublets (phaseFugacity θ) l u) ξ).derivative.eval z=0):
    conj (τ*z^k)=τ*z^k:=by
  let Y:=phaseFugacity θ
  obtain ⟨b,B⟩:=edgeNum_zero_as_bool N
  obtain ⟨a,C⟩:=edgeDen_zero_as_bool D
  let V:=orientDoublets Y (!a) b
  have B':ξ u=V 2*z:=by dsimp only [V];rw [orientDoublets_zero_flavor_two];exact B
  have C':V 1*ξ v=z:=by dsimp only [V];rw [orientDoublets_pole_flavor_one];exact C.symm
  have R:=generic_oriented_square_flavors_regular P A (!a) b
  have U0:∀f:Fin 4,‖phaseFugacity θ f‖=1:=fun f=>by
    simp [phaseFugacity,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have U:∀f:Fin 4,‖V f‖=1:=chemical_unit_orient U0 (!a) b
  have Q:∀i∈(univ\{u,v}:Finset J),regularEdge V (ξ i) z:=by
    intro i hi
    simpa only [V,orientDoublets_edge_regular] using H i hi
  have S':(upperRowPolynomial k τ V ξ).derivative.eval z=0:=S (!a) b
  exact repeated_upper_simple_pair_common_radius_phase R U nz nx ρ ne B' C' Q S'

variable {ι:Type*}{F:Filter ι}[NeBot F] {N:ℕ}
theorem actual_finite_repeated_derivatives_every_orientation (k:ℕ)(τ:ℂ)
    {Y₀:Flavors}(ny:∀a,Y₀ a≠0)(B₀:balanced Y₀)
    (Y:ι→Flavors)(x y:ι→Fin N→ℂ)(ξ η:Fin N→ℂ)
    (HY:Tendsto Y F (𝓝 Y₀))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (W:∀ᶠt in F,Function.Injective (x t)∧Function.Injective (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t)):
    (∀i j:Fin N,i≠j→ξ i=ξ j→∀l u:Bool,(lowerRowPolynomial k (orientDoublets Y₀ l u) η).derivative.eval (ξ i)=0)∧
    (∀i j:Fin N,i≠j→η i=η j→∀l u:Bool,(upperRowPolynomial k τ (orientDoublets Y₀ l u) ξ).derivative.eval (η i)=0):=by
  have G(l u:Bool):=(actual_finite_limit_repeated_derivative_zero k τ (fun t=>orientDoublets (Y t) l u) x y
    (orientDoublets Y₀ l u) ξ η (orientDoublets_nonzero ny l u) (orientDoublets_balanced B₀ l u)
    ((orientDoublets_continuous l u).continuousAt.tendsto.comp HY) NX NZ
    (B.mono (fun t h=>⟨orientDoublets_balanced h.1 l u,orientDoublets_nonzero h.2 l u⟩)) W
    (R.mono (fun t h=>(orientDoublets_original_regular (Y t) l u (x t) (y t)).mpr h))
    (S.mono (fun t h=>(orientDoublets_original_solutions k τ (Y t) l u (x t) (y t)).mpr h)))
  exact ⟨fun i j ne E l u=>(G l u).1 i j ne E,fun i j ne E l u=>(G l u).2 i j ne E⟩

#print axioms actual_finite_repeated_derivatives_every_orientation
#print axioms generic_repeated_lower_simple_common_radius_phase
#print axioms generic_repeated_upper_simple_common_radius_phase
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
