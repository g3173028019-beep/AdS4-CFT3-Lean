import AdS4CFT3.TwistedABJMPrincipalCommonRadiusRankBound
/-! # Common-radius occupation inside one node of the actual regular spectrum

If every upper holonomy lies on radius ρ, each lower holonomy
on that same radius has the real lower CS power, hence
belongs to the fixed degree-2k polynomial. Independent Weyl
distinctness bounds the number of such lower labels by 2k,
even if other lower labels have arbitrary radii. The
upper analogue holds for nonzero topological fugacity, with
the corresponding shifted phase polynomial. At N>2k this
requires out-of-radius labels on the other node whenever
one complete node remains on a single ring. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {J:Type*}[Fintype J][DecidableEq J]

theorem common_radius_upper_CS_power_real
    {Y:Flavors}(U:∀a,‖Y a‖=1)(B:balanced Y)
    {x y:J→ℂ}{k:ℕ}{τ:ℂ}(R:configurationRegular Y x y)(S:solutions k τ Y x y)
    {j:J}(ρ:∀i,‖x i‖=‖y j‖):
    conj (τ*y j^k)=τ*y j^k:=by
  have M:∀i:J,conj (matter Y (y j/x i))=matter Y (y j/x i):=by
    intro i
    apply actual_unit_matter_conj U B _ (R.2.2 i j)
    rw [norm_div,ρ i,div_self (norm_ne_zero_iff.mpr (R.2.1 j))]
  have Q:conj (∏i:J,matter Y (y j/x i))=∏i:J,matter Y (y j/x i):=by
    rw [map_prod];exact prod_congr rfl (fun i _=>M i)
  have N:(∏i:J,matter Y (y j/x i))≠0:=prod_ne_zero_iff.mpr
    (fun i _=>torus_matter_nz _ _ (R.2.2 i j) (unit_chemical_ne_zero U))
  have E:τ*y j^k*(∏i:J,matter Y (y j/x i))=1:=by simpa only [highRow,mul_assoc] using S.2 j
  have C:=congrArg conj E
  rw [map_mul,Q,map_one] at C
  exact mul_right_cancel₀ N (C.trans E.symm)

theorem common_radius_upper_row_CS_even_power
    {Y:Flavors}(U:∀a,‖Y a‖=1)(B:balanced Y)
    {x y:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)(R:configurationRegular Y x y)(S:solutions k τ Y x y)
    {ρ:ℝ}{j:J}(X:∀i,‖x i‖=ρ)(Z:‖y j‖=ρ):
    y j^(2*k)=((‖τ‖:ℂ)/τ)^2*(ρ:ℂ)^(2*k):=by
  have C:=common_radius_upper_CS_power_real U B R S (fun i=>(X i).trans Z.symm)
  have E:=Complex.mul_conj' (τ*y j^k)
  rw [C,norm_mul,norm_pow,Z] at E
  rw [div_pow,Nat.mul_comm 2 k,pow_mul,pow_mul]
  -- Move the complex τ-power factor before the norm-square.
  rw [show (‖τ‖:ℂ)^2/τ^2*((ρ:ℂ)^k)^2=((‖τ‖:ℂ)^2*((ρ:ℂ)^k)^2)/τ^2 by ring]
  apply (eq_div_iff (pow_ne_zero 2 nt)).mpr
  push_cast at E
  linear_combination E

theorem lower_single_radius_occupation_card
    {Y:Flavors}(U:∀a,‖Y a‖=1)(B:balanced Y)
    {x y:J→ℂ}{k:ℕ}(hk:0<k){τ:ℂ}(R:configurationRegular Y x y)(S:solutions k τ Y x y)
    (I:Function.Injective x){ρ:ℝ}(Z:∀j,‖y j‖=ρ):
    (univ.filter (fun i:J=>‖x i‖=ρ)).card≤2*k:=by
  let L:Finset J:=univ.filter (fun i=>‖x i‖=ρ)
  have IX:Function.Injective (fun i:L=>x i.val):=fun _ _ E=>Subtype.ext (I E)
  have H:∀i:L,x i.val^(2*k)=(ρ:ℂ)^(2*k):=by
    intro i
    exact common_radius_lower_row_CS_even_power U B R S (mem_filter.mp i.property).2 Z
  have T:=injective_common_even_power_card_bound IX hk H
  rw [Fintype.card_coe] at T
  exact T

theorem upper_single_radius_occupation_card
    {Y:Flavors}(U:∀a,‖Y a‖=1)(B:balanced Y)
    {x y:J→ℂ}{k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0)(R:configurationRegular Y x y)(S:solutions k τ Y x y)
    (I:Function.Injective y){ρ:ℝ}(X:∀i,‖x i‖=ρ):
    (univ.filter (fun j:J=>‖y j‖=ρ)).card≤2*k:=by
  let L:Finset J:=univ.filter (fun j=>‖y j‖=ρ)
  have IZ:Function.Injective (fun j:L=>y j.val):=fun _ _ E=>Subtype.ext (I E)
  have H:∀j:L,y j.val^(2*k)=((‖τ‖:ℂ)/τ)^2*(ρ:ℂ)^(2*k):=by
    intro j
    exact common_radius_upper_row_CS_even_power U B nt R S X (mem_filter.mp j.property).2
  have T:=injective_common_even_power_card_bound IZ hk H
  rw [Fintype.card_coe] at T
  exact T

#print axioms lower_single_radius_occupation_card
#print axioms upper_single_radius_occupation_card
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
