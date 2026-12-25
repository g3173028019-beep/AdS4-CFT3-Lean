import AdS4CFT3.D4FluxActualExteriorBasisCreation

/-! # Oriented complement signs and true Hodge creation/contraction

Moving one absent index into an oriented exterior subset modifies
the Hodge inversion count by removing its higher-index crossings
and adding its lower-complement crossings. This exact integer
identity proves the true signed Hodge/wedge and Hodge/contraction
relations in arbitrary form grade on the eight-dimensional coframe.
No enumeration of the 256 possible exterior subsets is required. -/
noncomputable section
namespace AdS4CFT3.D4FluxAmbientHodgeBasisSigns
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (A wA cA)
open D4FluxActualAmbientHodgeStar (S exbasis hodgeA complement mem_complement crossing sign hodge_basis)
open D4FluxActualExteriorBasisCreation (lower creation_in creation_out contraction_absent contraction_present)

def upper (i:Axis) (s:S):ℕ:=(s.filter fun j=>i < j).card
theorem lower_sum (i:Axis) (s:S):
    lower i s=∑j∈s,if j < i then (1:ℕ) else 0:=by symm;exact Finset.sum_boole _ _
theorem upper_sum (i:Axis) (s:S):
    upper i s=∑j∈s,if i < j then (1:ℕ) else 0:=by symm;exact Finset.sum_boole _ _
theorem lower_upper {i:Axis} {s:S} (hi:i∉s):lower i s+upper i s=s.card:=by
  have H:s.filter (fun j=>¬j < i)=s.filter (fun j=>i < j):=by
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hj,h⟩
      exact ⟨hj,lt_of_le_of_ne (le_of_not_gt h) (fun E=>hi (E ▸ hj))⟩
    · rintro ⟨hj,h⟩
      exact ⟨hj,not_lt_of_ge h.le⟩
  unfold lower upper
  rw [←H]
  exact Finset.card_filter_add_card_filter_not _
theorem complement_insert (i:Axis) (s:S):complement (insert i s)=(complement s).erase i:=by
  unfold complement
  exact Finset.sdiff_insert _ _ _
theorem complement_add_back {i:Axis} {s:S} (hi:i∉s):
    complement s=insert i (complement (insert i s)):=by
  rw [complement_insert,Finset.insert_erase ((mem_complement _ _).mpr hi)]
theorem lower_insert_same (i:Axis) (s:S):lower i (insert i s)=lower i s:=by
  simp [lower,Finset.filter_insert]
theorem lower_comp_insert (i:Axis) (s:S):lower i (complement (insert i s))=lower i (complement s):=by
  rw [complement_insert]
  unfold lower
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_erase]
  exact ⟨fun h=>⟨h.1.2,h.2⟩,fun h=>⟨⟨ne_of_lt h.2,h.1⟩,h.2⟩⟩

theorem crossing_insert_balance {i:Axis} {s:S} (hi:i∉s):
    crossing (insert i s)+upper i s=crossing s+lower i (complement s):=by
  let crossSum:=∑a∈s,∑b∈complement (insert i s),if b < a then (1:ℕ) else 0
  have hc:i∉complement (insert i s):=by simp [mem_complement]
  have H:crossing s=crossSum+upper i s:=by
    unfold crossing
    simp_rw [complement_add_back hi,Finset.sum_insert hc,Finset.sum_add_distrib]
    rw [upper_sum]
    exact add_comm _ _
  have J:crossing (insert i s)=lower i (complement s)+crossSum:=by
    unfold crossing
    rw [Finset.sum_insert hi,←lower_sum,lower_comp_insert]
  omega

theorem creation_sign {i:Axis} {s:S} (hi:i∉s):
    (-1:ℂ)^(lower i s+crossing (insert i s))=
      (-1:ℂ)^(s.card+crossing s+lower i (complement s)):=by
  have E:lower i s+crossing (insert i s)+2*upper i s=
      s.card+crossing s+lower i (complement s):=by
    have H:=crossing_insert_balance hi
    have J:=lower_upper hi
    omega
  have H:=congrArg (fun n:ℕ=>(-1:ℂ)^n) E
  rw [pow_add,pow_mul] at H
  norm_num at H
  exact H
theorem contraction_sign {i:Axis} {s:S} (hi:i∈s):
    (-1:ℂ)^(lower i s+crossing (s.erase i))=
      (-1:ℂ)^(s.card+1+crossing s+lower i (complement s)):=by
  have E:lower i s+crossing (s.erase i)+2*(1+lower i (complement s))=
      s.card+1+crossing s+lower i (complement s):=by
    have hn:i∉s.erase i:=Finset.notMem_erase _ _
    have H:=crossing_insert_balance hn
    have J:=lower_upper hn
    have C:s.card=(s.erase i).card+1:=by
      have HP:0 < s.card:=Finset.card_pos.mpr ⟨i,hi⟩
      rw [Finset.card_erase_of_mem hi]
      omega
    rw [Finset.insert_erase hi] at H
    have A:lower i (s.erase i)=lower i s:=by
      rw [←lower_insert_same i (s.erase i),Finset.insert_erase hi]
    have B:lower i (complement (s.erase i))=lower i (complement s):=by
      rw [←lower_comp_insert i (s.erase i),Finset.insert_erase hi]
    rw [B] at H
    rw [A] at J
    omega
  have H:=congrArg (fun n:ℕ=>(-1:ℂ)^n) E
  rw [pow_add,pow_mul] at H
  norm_num at H
  exact H
theorem hodge_wedge_basis (i:Axis) (s:S):
    hodgeA (wA i (exbasis s))=(-1:ℂ)^s.card • cA i (hodgeA (exbasis s)):=by
  by_cases H:i∈s
  · rw [creation_in i s H,map_zero,hodge_basis,map_smul,
      contraction_absent i (complement s) (fun hi=>(mem_complement _ _).mp hi H),smul_zero,smul_zero]
  · have hc:i∈complement s:=(mem_complement _ _).mpr H
    rw [creation_out i s H,map_smul,hodge_basis,hodge_basis,map_smul,
      contraction_present i (complement s) hc,complement_insert,smul_smul,smul_smul,smul_smul]
    simp only [sign,←pow_add]
    rw [creation_sign H]
theorem hodge_contract_basis (i:Axis) (s:S):
    hodgeA (cA i (exbasis s))=(-1:ℂ)^(s.card+1) • wA i (hodgeA (exbasis s)):=by
  by_cases H:i∈s
  · have hc:i∉complement s:=fun h=>(mem_complement _ _).mp h H
    have E:complement (s.erase i)=insert i (complement s):=by
      have Q:=complement_add_back (Finset.notMem_erase (a:=i) (s:=s))
      rw [Finset.insert_erase H] at Q
      exact Q
    rw [contraction_present i s H,map_smul,hodge_basis,hodge_basis,map_smul,
      creation_out i (complement s) hc,E,smul_smul,smul_smul,smul_smul]
    simp only [sign,←pow_add]
    rw [contraction_sign H]
  · rw [contraction_absent i s H,map_zero,hodge_basis,map_smul,
      creation_in i (complement s) ((mem_complement _ _).mpr H),smul_zero,smul_zero]
end AdS4CFT3.D4FluxAmbientHodgeBasisSigns
#print axioms AdS4CFT3.D4FluxAmbientHodgeBasisSigns.hodge_wedge_basis
#print axioms AdS4CFT3.D4FluxAmbientHodgeBasisSigns.hodge_contract_basis
