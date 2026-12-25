import AdS4CFT3.TwistedABJMActualOffRingMatter
/-! Compare one literal row with its conjugate. The entire same-circle
part cancels exactly because the radial reflection fixes those colors.
Only actual off-ring matter factors remain, without requiring a common
radius for the complete spectrum. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {J:Type*}[Fintype J][DecidableEq J]

theorem actual_off_ring_row_power (lo:Bool)(Y:Flavors)(U:∀i,‖Y i‖=1)(B:balanced Y)
    (a:ℂ)(w:J→ℂ)(na:a≠0)(nw:∀j,w j≠0){ρ:ℝ}(Ra:‖a‖=ρ)
    (k:ℕ)(σ:ℂ)(ns:σ≠0)(P:∀j,regular Y (actualRingRatio lo a (w j)))
    (E:σ*(a^k*∏j:J,actualRingMatter lo Y a (w j))=1):
    a^(2*k)*(∏j∈actualOffRing w ρ,actualRingMatter lo Y a (w j))=
      ((conj σ)/σ)*(ρ:ℂ)^(2*k)*(∏j∈actualOffRing w ρ,actualRingMatter lo Y a (actualRingReflectedPartner ρ (w j))):=by
  let s:=actualOffRing w ρ
  let t:=univ.filter (fun j:J=>¬‖w j‖≠ρ)
  let M(j:J):ℂ:=actualRingMatter lo Y a (w j)
  let Q(j:J):ℂ:=actualRingMatter lo Y a (actualRingReflectedPartner ρ (w j))
  have Hconj (j:J):Q j=conj (M j):=(actual_ring_link_reflection lo Y U B a (w j) na (nw j) Ra (P j)).1
  have E0:σ*(a^k*∏j:J,M j)=1:=E
  have E1:=congrArg conj E0
  simp only [map_mul,map_pow,map_prod,map_one,←Hconj] at E1
  have part(f:J→ℂ):(∏j∈s,f j)*(∏j∈t,f j)=∏j:J,f j:=
    Finset.prod_filter_mul_prod_filter_not univ (fun j=>‖w j‖≠ρ) f
  have same:(∏j∈t,Q j)=∏j∈t,M j:=by
    apply prod_congr rfl
    intro j hj
    have H:‖w j‖=ρ:=not_not.mp (mem_filter.mp hj).2
    unfold Q M
    rw [actual_ring_partner_fixed _ (nw j) H]
  have nz:(∏j∈t,M j)≠0:=prod_ne_zero_iff.mpr fun j _=>torus_matter_nz Y _ (P j) (unit_chemical_ne_zero U)
  have A:σ*a^k*(∏j∈s,M j)=conj σ*(conj a)^k*(∏j∈s,Q j):=by
    apply mul_right_cancel₀ nz
    calc _=σ*(a^k*∏j:J,M j):=by rw [←part M];ring
         _=1:=E0
         _=conj σ*((conj a)^k*∏j:J,Q j):=E1.symm
         _=_:=by rw [←part Q,same];ring
  rw [actual_ring_conj_radius a na Ra,div_pow] at A
  change a^(2*k)*(∏j∈s,M j)=(conj σ/σ)*(ρ:ℂ)^(2*k)*(∏j∈s,Q j)
  rw [show a^(2*k)=a^k*a^k by rw [two_mul,pow_add],show (ρ:ℂ)^(2*k)=((ρ:ℂ)^2)^k by rw [pow_mul]]
  field_simp [na] at A
  field_simp [ns]
  linear_combination A

#print axioms actual_off_ring_row_power
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
