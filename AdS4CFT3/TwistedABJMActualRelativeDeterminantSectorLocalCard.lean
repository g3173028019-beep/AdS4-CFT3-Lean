import AdS4CFT3.TwistedABJMActualRelativeDeterminantLocalCharge
/-! # Actual determinant-sector cardinality is locally constant

A genuine exhaustive regular local enumeration, with continuous
normalized topological root, identifies every actual sector
with exactly the same subset of base branch labels. Hence its
finite cardinality is locally constant. The statement requires
the entire original active spectrum to be enumerated, not just
continuation of selected vacua. It separates possible changes in
active sector population at singular boundaries from smooth
source-dependence of the weights themselves. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset
variable {N k:ℕ}

abbrev ActualRelativeDeterminantSector(N k:ℕ)(τ:ℂ)(Y:Flavors)(a ρ:ℂ):Type:=
  {o:Quotient (activeWeylSetoid N k τ Y)//actualNormalizedRelativeDet a o=ρ}

instance actual_relative_determinant_sector_finite {τ:ℂ}{Y:Flavors}{a ρ:ℂ}
    [Finite (Quotient (activeWeylSetoid N k τ Y))]:
    Finite (ActualRelativeDeterminantSector N k τ Y a ρ):=
  Finite.of_injective Subtype.val Subtype.val_injective

theorem actual_relative_determinant_sector_card_germ_constant
    {I J:Type*}[Fintype I][TopologicalSpace J]{t₀:J}
    {Yt:J→Flavors}{τt αt:J→ℂ}(hk:0<k)(zt:I→J→CoeffPoint N)(ZC:∀i:I,ContinuousAt (zt i) t₀)
    (AC:ContinuousAt αt t₀)(AQ:∀ᶠt in 𝓝 t₀,(αt t)^k=τt t)
    (Enum:∀ᶠt in 𝓝 t₀,∃A:∀i:I,ActiveOriginalVacuum k (τt t) (Yt t) (zt i t),
      Function.Bijective (fun i:I=>(Quotient.mk (activeWeylSetoid N k (τt t) (Yt t))
        (⟨zt i t,A i⟩:ActiveOriginalPoint N k (τt t) (Yt t)))))
    (ρ:ℂ):
    ∀ᶠt in 𝓝 t₀,Nat.card (ActualRelativeDeterminantSector N k (τt t) (Yt t) (αt t) ρ)=
      Nat.card (ActualRelativeDeterminantSector N k (τt t₀) (Yt t₀) (αt t₀) ρ):=by
  obtain ⟨A₀,bij₀⟩:=Enum.self_of_nhds
  let e₀:I≃Quotient (activeWeylSetoid N k (τt t₀) (Yt t₀)):=Equiv.ofBijective _ bij₀
  let P:=fun i:I=>actualRootNormalizedDet (αt t₀) (zt i t₀)=ρ
  let E₀:{i:I//P i}≃ActualRelativeDeterminantSector N k (τt t₀) (Yt t₀) (αt t₀) ρ:=
    e₀.subtypeEquiv (fun i=>Iff.rfl)
  have Charge(i:I):∀ᶠt in 𝓝 t₀,
    actualRootNormalizedDet (αt t) (zt i t)=actualRootNormalizedDet (αt t₀) (zt i t₀):=by
    have R:∀ᶠt in 𝓝 t₀,
      configurationRegular (Yt t) (lowerTuple (zt i t)) (upperTuple (zt i t))∧
      solutions k (τt t) (Yt t) (lowerTuple (zt i t)) (upperTuple (zt i t)):=by
      filter_upwards [Enum] with t E
      obtain ⟨A,_⟩:=E
      exact (A i).1.2.2
    exact actual_root_normalized_det_branch_constant hk AC (ZC i) (A₀ i).1.2.2.1 AQ R
  have AllCharge:∀ᶠt in 𝓝 t₀,∀i:I,
    actualRootNormalizedDet (αt t) (zt i t)=actualRootNormalizedDet (αt t₀) (zt i t₀):=eventually_all.mpr Charge
  filter_upwards [Enum,AllCharge] with t E Charge
  obtain ⟨A,bij⟩:=E
  let e:I≃Quotient (activeWeylSetoid N k (τt t) (Yt t)):=Equiv.ofBijective _ bij
  let Et:{i:I//P i}≃ActualRelativeDeterminantSector N k (τt t) (Yt t) (αt t) ρ:=
    e.subtypeEquiv (fun i=>by
      change (actualRootNormalizedDet (αt t₀) (zt i t₀)=ρ)↔(actualRootNormalizedDet (αt t) (zt i t)=ρ)
      rw [Charge i])
  exact Nat.card_congr (Et.symm.trans E₀)

#print axioms actual_relative_determinant_sector_card_germ_constant
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
