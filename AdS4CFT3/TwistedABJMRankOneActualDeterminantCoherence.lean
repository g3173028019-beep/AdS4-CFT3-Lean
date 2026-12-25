import AdS4CFT3.TwistedABJMActualRelativeDeterminantKTwo
import AdS4CFT3.TwistedABJMRankOneActualFullIndexFibres
/-! # Rank-one exact determinant-sector coherence and nonzero odd moment

This is the finite-rank physical check of the general determinant
sector mechanism. At N=1 a normalized determinant label fixes
the original ratio r=y/x, and all genuine common-center lifts of
that fixed ratio have identical physical signed weights. Thus
each sector's signed modulus equals its absolute orbital budget;
there is no intra-sector cancellation at rank one. Combining the
previous populated physical paired locus at k=2, even genus and
paired flux with the level-two Fourier result shows the uninserted
index is zero while the single actual determinant moment is
strictly nonzero and its modulus equals the whole original
positive absolute budget. No extension of rank-one coherence
to nonabelian sectors is inferred. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {k:ℕ}{τ a:ℂ}{Y H:Flavors}

theorem rank_one_actual_relative_det_eq_ratio(z:CoeffPoint 1):
    actualRelativeCartanDet z=upperTuple z 0/lowerTuple z 0:=by
  unfold actualRelativeCartanDet
  rw [Fin.prod_univ_one,Fin.prod_univ_one]

theorem rank_one_actual_det_root_weight(hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(H:Flavors)
    (z:ActiveOriginalPoint 1 k τ Y):
    rootRepresentativeWeight g n k τ Y H z.val=rankOneRatioOrbitalWeight g n k H (actualRelativeCartanDet z.val):=by
  let q:=rankOneLabelOfActiveRoot hk nt ny z
  have E:rankOneRootOfLabel q=z.val:=by
    funext u
    cases u with
    | inl i=>
      rw [show i=0 from Subsingleton.elim _ _]
      rfl
    | inr j=>
      rw [show j=0 from Subsingleton.elim _ _]
      change lowerTuple z.val 0*(upperTuple z.val 0/lowerTuple z.val 0)=upperTuple z.val 0
      field_simp [z.property.1.2.2.1.1 0]
  have R:q.1.val=actualRelativeCartanDet z.val:=by rw [rank_one_actual_relative_det_eq_ratio];rfl
  rw [←E]
  convert rank_one_label_weight_is_ratio hk nt ny g n Bn H q using 1
  rw [E,R]

theorem rank_one_same_determinant_orbit_weight(hk:0<k)(nt:τ≠0)(na:a≠0)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (o p:Quotient (activeWeylSetoid 1 k τ Y))(E:actualNormalizedRelativeDet a o=actualNormalizedRelativeDet a p):
    physicalWeylOrbitalWeight g n Bn ny B H o=physicalWeylOrbitalWeight g n Bn ny B H p:=by
  revert E
  induction o using Quotient.inductionOn with
  | _ z=>
    induction p using Quotient.inductionOn with
    | _ w=>
      intro E
      change a^1*actualRelativeCartanDet z.val=a^1*actualRelativeCartanDet w.val at E
      simp only [pow_one] at E
      have D:=mul_left_cancel₀ na E
      change rootRepresentativeWeight g n k τ Y H z.val=rootRepresentativeWeight g n k τ Y H w.val
      rw [rank_one_actual_det_root_weight hk nt ny g n Bn H z,rank_one_actual_det_root_weight hk nt ny g n Bn H w,D]

theorem rank_one_actual_determinant_sector_no_internal_loss(hk:0<k)(nt:τ≠0)(na:a≠0)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(ρ:ℂ):
    ‖actualDeterminantSectorIndex (N:=1) (k:=k) (τ:=τ) g n Bn ny B H a ρ‖=
      actualDeterminantSectorAbsoluteBudget (N:=1) (k:=k) (τ:=τ) g n Bn ny B H a ρ:=by
  let X:=Quotient (activeWeylSetoid 1 k τ Y)
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum 1 k τ ny B)
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let D:X→ℂ:=actualNormalizedRelativeDet a
  let S:=univ.filter (fun o:X=>D o=ρ)
  unfold actualDeterminantSectorIndex actualAllGenusInsertedIndex actualDeterminantSectorAbsoluteBudget
  change ‖∑o:X,(if D o=ρ then (1:ℂ) else 0)*w o‖=∑o:X,if D o=ρ then ‖w o‖ else 0
  have F:(∑o:X,(if D o=ρ then (1:ℂ) else 0)*w o)=∑o∈S,w o:=by
    rw [sum_filter]
    apply sum_congr rfl
    intro o _
    split_ifs <;>simp
  rw [F,←sum_filter]
  change ‖∑o∈S,w o‖=∑o∈S,‖w o‖
  by_cases h:S.Nonempty
  · obtain ⟨p,hp⟩:=h
    have hp':D p=ρ:=(mem_filter.mp hp).2
    have W(o:X)(ho:o∈S):w o=w p:=
      rank_one_same_determinant_orbit_weight hk nt na ny B g n Bn o p ((mem_filter.mp ho).2.trans hp'.symm)
    rw [sum_congr rfl W,sum_congr rfl (fun o ho=>congrArg norm (W o ho))]
    simp only [sum_const,nsmul_eq_mul,norm_mul,Complex.norm_natCast]
  · have E:S=∅:=not_nonempty_iff_eq_empty.mp h
    rw [E,sum_empty,sum_empty,norm_zero]

theorem rank_one_actual_determinant_budget_eq_full_absolute(hk:0<k)(nt:τ≠0)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    actualDeterminantSignedSectorBudget (N:=1) (k:=k) (τ:=τ) hk g n Bn ny B H a=
      actualAllGenusAbsoluteSum g n Bn 1 k τ ny B H:=by
  have na:a≠0:=fun E=>nt (by rw [←A,E,zero_pow hk.ne'])
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  unfold actualDeterminantSignedSectorBudget
  calc
    _=∑ρ:rootsOfUnity k ℂ,actualDeterminantSectorAbsoluteBudget (N:=1) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val:=by
      apply sum_congr rfl
      intro ρ _
      exact rank_one_actual_determinant_sector_no_internal_loss hk nt na ny B g n Bn ρ.val
    _=_:=actual_determinant_sector_absolute_partition hk A ny B g n Bn

theorem rank_one_paired_principal_k_two_actual_det_moment_nonzero {α β:ℝ}
    (A:0<α)(A':α<1/2)(B:0<β)(B':β<1/2)(g:ℕ)(Eg:Even g)
    (n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1):
    let θ:=halfTurnPrincipalAngles α β
    let P:=half_turn_principal_angles A A' B B'
    let ny:=phaseFugacity_nonzero θ
    let Bal:=phaseFugacity_balanced P
    let H:=principalHalfFugacity θ
    originalActiveAllGenusIndex g n Bn 1 2 1 ny Bal H=0∧
      ‖actualDeterminantMoment (N:=1) (k:=2) (τ:=1) g n Bn ny Bal H 1 1‖=
        actualAllGenusAbsoluteSum g n Bn 1 2 1 ny Bal H∧
      actualDeterminantMoment (N:=1) (k:=2) (τ:=1) g n Bn ny Bal H 1 1≠0:=by
  dsimp only
  let θ:=halfTurnPrincipalAngles α β
  let P:=half_turn_principal_angles A A' B B'
  let ny:=phaseFugacity_nonzero θ
  let Bal:=phaseFugacity_balanced P
  let H:=principalHalfFugacity θ
  have Z:=principal_paired_flux_even_level_even_genus_index_zero A A' B B' (τ:=1)
    one_ne_zero (by decide:0<2) (by decide:Even 2) g Eg n Bn E2 E3
  have E:=actual_paired_principal_k_two_odd_rank_det_recovers_budget (N:=1) (τ:=1) (a:=1)
    A A' B B' one_ne_zero (by norm_num: (1:ℂ)^2=1) (by decide:Odd 1) g Eg n Bn E2 E3
  have F:=rank_one_actual_determinant_budget_eq_full_absolute (H:=H) (by decide:0<2)
    (τ:=1) one_ne_zero (a:=1) (by norm_num:(1:ℂ)^2=1) ny Bal g n Bn
  have G:‖actualDeterminantMoment (N:=1) (k:=2) (τ:=1) g n Bn ny Bal H 1 1‖=
      actualAllGenusAbsoluteSum g n Bn 1 2 1 ny Bal H:=E.symm.trans F
  have Q:0<actualAllGenusAbsoluteSum g n Bn 1 2 1 ny Bal H:=
    half_turn_principal_absolute_budget_positive A A' B B' (by decide:0<2) g n Bn
  exact ⟨Z,G,norm_pos_iff.mp (G.symm ▸ Q)⟩

#print axioms rank_one_actual_determinant_budget_eq_full_absolute
#print axioms rank_one_paired_principal_k_two_actual_det_moment_nonzero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
