import AdS4CFT3.ThermalHairHomogeneousFiniteBandPartition
import Mathlib.Data.Fintype.Card

/-!
# Finite real one-root-per-following-band cardinality

A pure finite-set theorem: for two disjoint finite real
spectra D,R, exactly one R frequency in the interval
immediately following each d in D (including the final
unbounded interval) gives |R above min D|=|D|. This is a
reusable real ordering lemma, separating the spectral
counting combinatorics from the actual Einstein-KG BF
boundary-value and Weyl-pole analysis.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set

theorem finite_following_interlacing_cardinality (D R:Finset ℝ)
    (disj:Disjoint D R) (hne:D.Nonempty)
    (unique:∀d∈D,∃!r:ℝ,r∈R∧followingHomogeneousBand D d r):
    (R.filter (fun r=>D.min' hne<r)).card=D.card:=by
  classical
  let d₀:=D.min' hne
  let F:=R.filter (fun r=>d₀<r)
  have rootEx(d:↥D):∃r:ℝ,r∈R∧followingHomogeneousBand D d r:=(unique d d.property).exists
  let next:↥D→↥F:=fun d=>⟨(rootEx d).choose,Finset.mem_filter.mpr
    ⟨(rootEx d).choose_spec.1,(Finset.min'_le D d d.property).trans_lt (rootEx d).choose_spec.2.1⟩⟩
  have predEx(r:↥F):∃d:↥D,followingHomogeneousBand D d r:=by
    obtain ⟨rR,dr⟩:=Finset.mem_filter.mp r.property
    let A:=D.filter (fun d:ℝ=>d<r)
    have ne:A.Nonempty:=⟨d₀,Finset.mem_filter.mpr ⟨Finset.min'_mem D hne,dr⟩⟩
    let d:=A.max' ne
    have dm:d∈A:=Finset.max'_mem A ne
    obtain ⟨hd,dr'⟩:=Finset.mem_filter.mp dm
    refine ⟨⟨d,hd⟩,dr',?_⟩
    intro e he de
    by_contra! ere
    have ne:r.val≠e:=fun h=>Finset.disjoint_left.mp disj he (by rwa [←h])
    have er:e<r:=lt_of_le_of_ne ere ne.symm
    have em:e∈A:=Finset.mem_filter.mpr ⟨he,er⟩
    exact de.not_ge (Finset.le_max' A e em)
  have inj:Function.Injective next:=by
    intro d e h
    apply Subtype.ext
    have h':((next d):ℝ)=(next e:ℝ):=congrArg Subtype.val h
    have A:followingHomogeneousBand D d (next d:ℝ):=(rootEx d).choose_spec.2
    have B:followingHomogeneousBand D e (next d:ℝ):=by
      rw [h']
      exact (rootEx e).choose_spec.2
    exact following_homogeneous_bands_disjoint d.property e.property A B
  have surj:Function.Surjective next:=by
    intro r
    obtain ⟨d,dr⟩:=predEx r
    obtain ⟨rR,_⟩:=Finset.mem_filter.mp r.property
    obtain ⟨x,hx,uniq⟩:=unique d d.property
    have e₁:((next d):ℝ)=x:=uniq (next d) (rootEx d).choose_spec
    have e₂:(r:ℝ)=x:=uniq r ⟨rR,dr⟩
    exact ⟨d,Subtype.ext (e₁.trans e₂.symm)⟩
  have card:=Fintype.card_congr (Equiv.ofBijective next ⟨inj,surj⟩)
  simpa only [F,Fintype.card_coe] using card.symm

#print axioms finite_following_interlacing_cardinality
end AdS4CFT3.Scalar.Thermal.Homogeneous
