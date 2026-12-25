import AdS4CFT3.TwistedABJMFiniteCollisionRows
import AdS4CFT3.TwistedABJMPrincipalDivisorSeparation
/-! # Exclusion of generic principal-chamber chiral collision limits at rank two
At a finite nonzero limiting configuration each logarithmic row
with a zero divisor must also meet a pole divisor and conversely.
In rank two, when the two divisor types never coincide, the
exceptional 2×2 pattern is necessarily checkerboard. Its two
opposite numerator edges cover both complete Cartan spectra,
forcing a degree-two resonance via the original determinant.
Thus at generic principal angles and unit topological fugacity
no rank-two sequence can accumulate on any matter divisor.
Weyl collisions, in contrast, remain a separate issue. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

private theorem finTwo_other_unique {a b c:Fin 2}(H:b≠a)(G:c≠a):b=c:=by
  omega
private theorem finTwo_pair_product(f:Fin 2→ℂ){a b:Fin 2}(H:b≠a):
    (∏i:Fin 2,f i)=f a*f b:=by
  rw [Fin.prod_univ_two]
  fin_cases a <;>fin_cases b <;>simp_all [mul_comm]

theorem rank_two_zero_checkerboard {Y:Flavors}{ξ η:Fin 2→ℂ}{k:ℕ}{τ:ℂ}
    (H:LimitRows (Y:=Y) ξ η k τ)(ny:∀a,Y a≠0)(nt:τ≠0)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (sep:∀i j,¬(edgeNum Y (ξ i) (η j)=0∧edgeDen Y (ξ i) (η j)=0))
    {i j:Fin 2}(N:edgeNum Y (ξ i) (η j)=0):
    ∃i' j':Fin 2,i'≠i∧j'≠j∧edgeNum Y (ξ i') (η j')=0∧
      edgeDen Y (ξ i') (η j)=0∧edgeDen Y (ξ i) (η j')=0:=by
  obtain ⟨L,U⟩:=finite_row_has_chiral_zero_iff_pole H ny nt nx nz
  obtain ⟨j',P⟩:=(L i).mp ⟨j,N⟩
  obtain ⟨i',Q⟩:=(U j).mp ⟨i,N⟩
  have J':j'≠j:=by intro E;subst j';exact sep i j ⟨N,P⟩
  have I':i'≠i:=by intro E;subst i';exact sep i j ⟨N,Q⟩
  obtain ⟨j'',N'⟩:=(L i').mpr ⟨j,Q⟩
  have JJ:j''≠j:=by intro E;subst j'';exact sep i' j ⟨N',Q⟩
  rw [finTwo_other_unique JJ J'] at N'
  exact ⟨i',j',I',J',N',Q,P⟩

theorem rank_two_collision_forces_degree_two {Y:Flavors}{ξ η:Fin 2→ℂ}{k:ℕ}{τ:ℂ}
    (H:LimitRows (Y:=Y) ξ η k τ)(ny:∀a,Y a≠0)(nt:τ≠0)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (sep:∀i j,¬(edgeNum Y (ξ i) (η j)=0∧edgeDen Y (ξ i) (η j)=0))
    (det:(∏i:Fin 2,ξ i)^k=τ^2*(∏j:Fin 2,η j)^k)
    (singular:∃i j,¬regularEdge Y (ξ i) (η j)):
    ∃e:Fin 4→ℤ,exponentDegree e=2∧τ^2*(exponentValue Y e)^k=1:=by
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
    rw [finTwo_pair_product η J',finTwo_pair_product ξ I',E,G,exponentValue_add ny,elementary_value,elementary_value]
    ring
  rw [C,mul_pow] at det
  have A:(∏i:Fin 2,ξ i)^k≠0:=pow_ne_zero _ (prod_ne_zero_iff.mpr (fun i _=>nx i))
  refine ⟨e,D,?_⟩
  apply mul_left_cancel₀ A
  calc
    _=τ^2*((∏i:Fin 2,ξ i)^k*exponentValue Y e^k):=by ring
    _=(∏i:Fin 2,ξ i)^k:=det.symm
    _=_:=by rw [mul_one]

theorem generic_principal_rank_two_limit_chirals_regular
    {ι:Type*}{F:Filter ι}[NeBot F]
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ){k:ℕ}(hk:0<k)
    (Y:ι→Flavors)(HY:Tendsto Y F (𝓝 (phaseFugacity θ)))
    (x y:ι→Fin 2→ℂ)(ξ η:Fin 2→ℂ)
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (S:∀ᶠt in F,solutions k 1 (Y t) (x t) (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t)):
    ∀i j,regularEdge (phaseFugacity θ) (ξ i) (η j):=by
  have H:=true_finite_limit_rows k 1 Y HY x y ξ η NX NZ S R
  have det:=true_finite_limit_cartan_det k 1 Y x y ξ η NX NZ S
  rw [Fintype.card_fin] at det
  intro i j
  by_contra Z
  obtain ⟨e,D,E⟩:=rank_two_collision_forces_degree_two H (phaseFugacity_nonzero θ) one_ne_zero nx nz
    (fun i j=>principal_zero_pole_separation P (nx i)) det ⟨i,j,Z⟩
  exact generic_principal_angle_nonresonance P A hk 2 ⟨2,by decide,le_rfl,e,by exact_mod_cast D,E⟩

#print axioms generic_principal_rank_two_limit_chirals_regular
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
