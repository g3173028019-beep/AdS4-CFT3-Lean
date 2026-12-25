import AdS4CFT3.TwistedABJMActualOffRingRow
/-! All distinct actual lower (or upper) holonomies on one exact radius
are roots of one nonzero degree 2k+4m polynomial, where m counts only
opposite-node holonomies NOT on that radius. Thus a whole ring cannot
carry almost all colors in both nodes at fixed level, even in mixed
angle sectors. This exact-ring result does not bound nearby bands. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex Polynomial
variable {J:Type*}[Fintype J][DecidableEq J]

theorem actual_off_ring_polynomial_root (lo:Bool)(Y:Flavors)(U:∀i,‖Y i‖=1)(B:balanced Y)
    (a:ℂ)(w:J→ℂ)(na:a≠0)(nw:∀j,w j≠0){ρ:ℝ}(Ra:‖a‖=ρ)
    (k:ℕ)(σ:ℂ)(ns:σ≠0)(P:∀j,regular Y (actualRingRatio lo a (w j)))
    (E:σ*(a^k*∏j:J,actualRingMatter lo Y a (w j))=1):
    (actualOffRingPolynomial lo Y ρ w k ((conj σ)/σ*(ρ:ℂ)^(2*k))).eval a=0:=by
  let s:=actualOffRing w ρ
  let n(j:J):ℂ:=(actualRingNumerator lo Y (w j)).eval a
  let d(j:J):ℂ:=(actualRingDenominator lo Y (w j)).eval a
  let n'(j:J):ℂ:=(actualRingNumerator lo Y (actualRingReflectedPartner ρ (w j))).eval a
  let d'(j:J):ℂ:=(actualRingDenominator lo Y (actualRingReflectedPartner ρ (w j))).eval a
  have ny:=unit_chemical_ne_zero U
  have hρ:ρ≠0:=Ra ▸ norm_ne_zero_iff.mpr na
  have np(j:J):actualRingReflectedPartner ρ (w j)≠0:=actual_ring_partner_nonzero _ hρ (nw j)
  have pn(j:J):regular Y (actualRingRatio lo a (actualRingReflectedPartner ρ (w j))):=
    (actual_ring_link_reflection lo Y U B a (w j) na (nw j) Ra (P j)).2
  have L(j:J):actualRingMatter lo Y a (w j)=n j/d j:=(actual_ring_matter_eval lo Y ny B a (w j) na (nw j)).symm
  have R(j:J):actualRingMatter lo Y a (actualRingReflectedPartner ρ (w j))=n' j/d' j:=
    (actual_ring_matter_eval lo Y ny B a _ na (np j)).symm
  have nd:(∏j∈s,d j)≠0:=prod_ne_zero_iff.mpr fun j _=>actual_ring_matter_den_nonzero lo Y ny B a (w j) na (nw j) (P j)
  have nd':(∏j∈s,d' j)≠0:=prod_ne_zero_iff.mpr fun j _=>actual_ring_matter_den_nonzero lo Y ny B a _ na (np j) (pn j)
  have Q:=actual_off_ring_row_power lo Y U B a w na nw Ra k σ ns P E
  change a^(2*k)*(∏j∈s,actualRingMatter lo Y a (w j))=((conj σ)/σ)*(ρ:ℂ)^(2*k)*(∏j∈s,actualRingMatter lo Y a (actualRingReflectedPartner ρ (w j))) at Q
  simp_rw [L,R] at Q
  rw [prod_div_distrib,prod_div_distrib] at Q
  let A:=∏j∈s,n j;let D:=∏j∈s,d j
  let A':=∏j∈s,n' j;let D':=∏j∈s,d' j
  change a^(2*k)*(A/D)=((conj σ)/σ)*(ρ:ℂ)^(2*k)*(A'/D') at Q
  field_simp [show D≠0 from nd,show D'≠0 from nd'] at Q
  simp only [actualOffRingPolynomial,actualOffRingA,actualOffRingB,eval_sub,eval_mul,eval_C,eval_X,eval_pow,eval_prod,prod_mul_distrib]
  change a^(2*k)*(A*D')-(conj σ/σ*(ρ:ℂ)^(2*k))*(A'*D)=0
  field_simp [ns]
  linear_combination Q

theorem actual_off_ring_occupation_card (lo:Bool)(Y:Flavors)(U:∀i,‖Y i‖=1)(B:balanced Y)
    (a w:J→ℂ)(na:∀i,a i≠0)(nw:∀j,w j≠0)(I:Function.Injective a)(ρ:ℝ)
    {k:ℕ}(hk:0<k)(σ:ℂ)(ns:σ≠0)(P:∀i j,regular Y (actualRingRatio lo (a i) (w j)))
    (E:∀i,σ*((a i)^k*∏j:J,actualRingMatter lo Y (a i) (w j))=1):
    (univ.filter fun i:J=>‖a i‖=ρ).card≤2*k+4*(actualOffRing w ρ).card:=by
  let p:=actualOffRingPolynomial lo Y ρ w k ((conj σ)/σ*(ρ:ℂ)^(2*k))
  have D:p.natDegree=2*k+4*(actualOffRing w ρ).card:=actual_off_ring_polynomial_degree lo Y ρ w hk _
  have nz:p≠0:=actual_off_ring_polynomial_nonzero lo Y ρ w hk _
  let Z:Finset ℂ:=(univ.filter fun i:J=>‖a i‖=ρ).image a
  have C:Z.card=(univ.filter fun i:J=>‖a i‖=ρ).card:=card_image_of_injective _ I
  have H:Z.val⊆p.roots:=by
    intro b hb
    obtain ⟨i,hi,rfl⟩:=mem_image.mp (show b∈Z from hb)
    apply (mem_roots nz).mpr
    exact actual_off_ring_polynomial_root lo Y U B (a i) w (na i) nw (mem_filter.mp hi).2 k σ ns (P i) (E i)
  have R:=card_le_degree_of_subset_roots H
  rwa [C,D] at R

theorem actual_lower_off_ring_occupation_bound {Y:Flavors}(U:∀i,‖Y i‖=1)(B:balanced Y)
    {x y:J→ℂ}{k:ℕ}(hk:0<k){τ:ℂ}(R:configurationRegular Y x y)(S:solutions k τ Y x y)
    (I:Function.Injective x)(ρ:ℝ):
    (univ.filter fun i:J=>‖x i‖=ρ).card≤2*k+4*(actualOffRing y ρ).card:=by
  apply actual_off_ring_occupation_card true Y U B x y R.1 R.2.1 I ρ hk 1 one_ne_zero R.2.2
  intro i
  simpa only [actualRingMatter,actualRingRatio,if_true,one_mul,lowRow] using S.1 i

theorem actual_upper_off_ring_occupation_bound {Y:Flavors}(U:∀i,‖Y i‖=1)(B:balanced Y)
    {x y:J→ℂ}{k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0)(R:configurationRegular Y x y)(S:solutions k τ Y x y)
    (I:Function.Injective y)(ρ:ℝ):
    (univ.filter fun j:J=>‖y j‖=ρ).card≤2*k+4*(actualOffRing x ρ).card:=by
  apply actual_off_ring_occupation_card false Y U B y x R.2.1 R.1 I ρ hk τ nt (fun j i=>R.2.2 i j)
  intro j
  simpa only [actualRingMatter,actualRingRatio,Bool.false_eq_true,if_false,highRow] using S.2 j

theorem actual_joint_single_ring_occupation_bound {Y:Flavors}(U:∀i,‖Y i‖=1)(B:balanced Y)
    {x y:J→ℂ}{k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0)(R:configurationRegular Y x y)(S:solutions k τ Y x y)
    (I:Function.Injective x)(K:Function.Injective y)(ρ:ℝ):
    5*((univ.filter fun i:J=>‖x i‖=ρ).card+(univ.filter fun j:J=>‖y j‖=ρ).card)≤8*Fintype.card J+4*k:=by
  have L:=actual_lower_off_ring_occupation_bound U B hk R S I ρ
  have H:=actual_upper_off_ring_occupation_bound U B hk nt R S K ρ
  have P(w:J→ℂ):(univ.filter fun i:J=>‖w i‖=ρ).card+(actualOffRing w ρ).card=Fintype.card J:=by
    simpa only [actualOffRing,card_univ] using (card_filter_add_card_filter_not (s:=univ) (fun i:J=>‖w i‖=ρ))
  have A:=P x;have C:=P y
  omega

#print axioms actual_joint_single_ring_occupation_bound
#print axioms actual_lower_off_ring_occupation_bound
#print axioms actual_upper_off_ring_occupation_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
