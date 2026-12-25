import AdS4CFT3.TwistedABJMRankTwoNoChiralBoundary
import AdS4CFT3.TwistedABJMBoundedEscapeResonance
/-! # Rank-two finite chiral collisions force a small *bounded* resonance
The two opposite singular numerator edges cover the entire rank-two
Cartan spectrum. Their two actual flavor labels give an explicit
degree-two exponent vector with each coordinate between zero and
two. This sharpens the earlier generic rational-independence
obstruction to the same finite resonance criterion as radial
escape; it applies on an open physical angle set. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

private theorem pair_product (f:Fin 2→ℂ){a b:Fin 2}(H:b≠a):
    (∏i:Fin 2,f i)=f a*f b:=by
  rw [Fin.prod_univ_two]
  fin_cases a <;>fin_cases b <;>simp_all [mul_comm]

theorem rank_two_collision_bounded_resonance {Y:Flavors}{ξ η:Fin 2→ℂ}{k:ℕ}{τ:ℂ}
    (H:LimitRows (Y:=Y) ξ η k τ)(ny:∀a,Y a≠0)(nt:τ≠0)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (sep:∀i j,¬(edgeNum Y (ξ i) (η j)=0∧edgeDen Y (ξ i) (η j)=0))
    (det:(∏i:Fin 2,ξ i)^k=τ^2*(∏j:Fin 2,η j)^k)
    (singular:∃i j,¬regularEdge Y (ξ i) (η j)):
    boundedDegreeResonance Y τ k 2:=by
  obtain ⟨i,j,R⟩:=singular
  have existsZero:∃j,edgeNum Y (ξ i) (η j)=0:=by
    simp only [regularEdge,not_and_or,not_ne_iff] at R
    rcases R with R|R
    · exact ⟨j,R⟩
    · exact ((finite_row_has_chiral_zero_iff_pole H ny nt nx nz).1 i).mpr ⟨j,R⟩
  obtain ⟨j,N⟩:=existsZero
  obtain ⟨i',j',I',J',N',_,_⟩:=rank_two_zero_checkerboard H ny nt nx nz sep N
  obtain ⟨a,E⟩:=(all_actual_divisors Y ny (ξ i) (η j)).mp (fun R=>R.1 N)
  obtain ⟨b,G⟩:=(all_actual_divisors Y ny (ξ i') (η j')).mp (fun R=>R.1 N')
  let e:=elementaryExponent a+elementaryExponent b
  have D:exponentDegree e=2:=by unfold e;rw [exponentDegree_add,elementary_degree,elementary_degree];norm_num
  have C:(∏j:Fin 2,η j)=(∏i:Fin 2,ξ i)*exponentValue Y e:=by
    unfold e
    rw [pair_product η J',pair_product ξ I',E,G,exponentValue_add ny,elementary_value,elementary_value]
    ring
  rw [C,mul_pow] at det
  have A:(∏i:Fin 2,ξ i)^k≠0:=pow_ne_zero _ (prod_ne_zero_iff.mpr (fun i _=>nx i))
  refine ⟨2,by decide,le_rfl,e,D,?_,?_⟩
  · intro d
    unfold e elementaryExponent
    simp only [Pi.add_apply]
    split_ifs <;>norm_num
  · apply mul_left_cancel₀ A
    calc
      _=τ^2*((∏i:Fin 2,ξ i)^k*exponentValue Y e^k):=by ring
      _=(∏i:Fin 2,ξ i)^k:=det.symm
      _=_:=by rw [mul_one]

theorem finite_box_principal_rank_two_limit_chirals_regular
    {ι:Type*}{F:Filter ι}[NeBot F]
    {θ:Angles}(P:principalAngles θ){k:ℕ}{τ:ℂ}(nt:τ≠0)
    (NR:¬boundedDegreeResonance (phaseFugacity θ) τ k 2)
    (Y:ι→Flavors)(HY:Tendsto Y F (𝓝 (phaseFugacity θ)))
    (x y:ι→Fin 2→ℂ)(ξ η:Fin 2→ℂ)
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t)):
    ∀i j,regularEdge (phaseFugacity θ) (ξ i) (η j):=by
  have H:=true_finite_limit_rows k τ Y HY x y ξ η NX NZ S R
  have det:=true_finite_limit_cartan_det k τ Y x y ξ η NX NZ S
  rw [Fintype.card_fin] at det
  intro i j
  by_contra Z
  exact NR (rank_two_collision_bounded_resonance H (phaseFugacity_nonzero θ) nt nx nz
    (fun i j=>principal_zero_pole_separation P (nx i)) det ⟨i,j,Z⟩)

#print axioms finite_box_principal_rank_two_limit_chirals_regular
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
