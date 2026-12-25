import AdS4CFT3.TwistedFaedoArchiveNormalization
/-! # Same Bethe roots, different genera: zero on the sphere but 384 at genus three
The conversion is proved for the archive's *original* fourHandle.
It holds in this special symmetric rank-two fixture and is not assumed
at general fugacities, flux or rank. In particular both original
genus-three residues are positive and equal, unlike the opposite
genus-zero residues on exactly the same two Weyl orbits.
-/
noncomputable section
namespace AdS4CFT3.Twisted.FaedoSphere
open Complex Finset
open AdS4CFT3.Twisted.AlgebraicBethe AdS4CFT3.Twisted.AlgebraicBethe.Flavor
open AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical

theorem archive_matter_expanded (x X t T:ℂ) :
    (∏i:Fin 2,∏j:Fin 2,fourMatter fourI (pack x X t T) i j)=
    (matterPol t T x X*matterPol x X t T)^2 := by
  simp only [Fin.prod_univ_two]
  change ((t-I*x)*(t-I*x)*(x-I*t)*(x-I*t)*((T-I*x)*(T-I*x)*(x-I*T)*(x-I*T)))*
    ((t-I*X)*(t-I*X)*(X-I*t)*(X-I*t)*((T-I*X)*(T-I*X)*(X-I*T)*(X-I*T)))=_
  unfold matterPol
  generalize t-I*x=a;generalize T-I*x=b;generalize t-I*X=c;generalize T-I*X=d
  generalize x-I*t=e;generalize X-I*t=f;generalize x-I*T=g;generalize X-I*T=h
  ring

theorem archive_denominator_expanded {x X t T:ℂ} (ux:x*X=1) (ut:t*T=1):
    denominator (pack x X t T)=vand x X*vand t T := by
  calc denominator (pack x X t T)=((x*X)*(t*T))^2*(vand x X*vand t T):=by
         simp [denominator,cartanAt,vectorAt,Fin.prod_univ_two,pack,low,high,vand];ring
       _=_:=by rw [ux,ut];ring

theorem original_genus_conversion {x X t T:ℂ} (A:Raw x X t T) (n:ℤ):
    fourHandle 1 1 fourI (pack x X t T)=(originalSphereTerm n x X t T)⁻¹^2 := by
  obtain ⟨ux,ut,_,_,_⟩:=raw_chambers A
  have eq:=compressed_index_term (n:=n) A;dsimp only at eq
  rw [fourHandle,archive_ordinary_determinant A,archive_matter_expanded,archive_denominator_expanded ux ut,
    physical_matter_pol ux ut,physical_matter_pol ut ux,physical_vand ux,physical_vand ut,eq,physical_sphere_jacobian A]
  generalize (x+X)^2=p;generalize (t+T)^2=q
  rw [show 4-q-p= -(p+q-4) by ring,show 4-p-q= -(p+q-4) by ring]
  generalize (1+64/(p+q-4))=j;generalize (p+q-4)=h;generalize ((4-p)*(4-q))=v
  norm_num [inv_div,div_pow];ring

theorem original_rank_two_genus_three_weight {x X t T:ℂ} (A:Raw x X t T):
    fourHandle 1 1 fourI (pack x X t T)=192 := by
  let r:ℂ:=(Real.sqrt 3:ℝ)
  have sr:r^2=3:=by dsimp [r];exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  obtain ⟨_,_,px,pt,h⟩:=raw_chambers A
  rw [original_genus_conversion A (0:ℤ)]
  rcases branch_values h with z|z
  · change x+X+I= -2+r at z
    have E:=sphere_branch_value sr A (by linear_combination z) (by linear_combination pt+z) (0:ℤ)
    rw [E,inv_div,div_pow,neg_sq,sr];norm_num
  · change x+X+I= -2-r at z
    have E:=sphere_branch_value (s:= -r) (by rw [neg_sq,sr]) A (by linear_combination z)
      (by linear_combination pt+z) (0:ℤ)
    rw [E,neg_neg,inv_div,div_pow,sr];norm_num

/-- Two regular original on-shell summands exhaust the Weyl orbits at
this N,k,chemical potential. Unlike the genus-zero index, their rank-two
genus-three sum is nonzero, but the second saddle is no smaller. -/
theorem opposite_genera_same_two_roots (n:ℤ) :
    ∃x X t T y Y u U:ℂ,Raw x X t T ∧ Raw y Y u U ∧ x+X≠y+Y ∧
      (∀v,fourRows 1 1 fourI (pack x X t T) v=1 ∧ fourRows 1 1 fourI (pack y Y u U) v=1) ∧
      originalSphereTerm n x X t T+originalSphereTerm n y Y u U=0 ∧
      fourHandle 1 1 fourI (pack x X t T)=192 ∧ fourHandle 1 1 fourI (pack y Y u U)=192 ∧
      fourHandle 1 1 fourI (pack x X t T)+fourHandle 1 1 fourI (pack y Y u U)=384 := by
  obtain ⟨x,X,t,T,y,Y,u,U,A,B,other,_,_,sum,_⟩:=full_two_vacuum_cancellation n
  have ha:=original_rank_two_genus_three_weight A;have hb:=original_rank_two_genus_three_weight B
  exact ⟨x,X,t,T,y,Y,u,U,A,B,other,fun v=>⟨original_rows_from_fixture A v,original_rows_from_fixture B v⟩,
    sum,ha,hb,by rw [ha,hb];norm_num⟩

#print axioms original_genus_conversion
#print axioms opposite_genera_same_two_roots
end AdS4CFT3.Twisted.FaedoSphere
