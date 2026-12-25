import AdS4CFT3.TwistedABJMActualPrincipalRadialQuantileRows
import AdS4CFT3.TwistedABJMActualPrincipalOrderedLabelBand
import Mathlib.Data.Fintype.Fin
/-! # Uniform actual opposite-node radial distribution comparison

The Weyl-sorted lower Bethe integers lie within k+2 of i−N,
and their exact phase rows determine how many opposite-node
physical roots lie above each actual real logarithmic radius.
Consequently the opposite-node radial CDF at the i-th lower
integer-sorted root differs from i by at most
  2B/(1−exp(−1)) + 2k+3,
with B the actual cross-node shell population. This does NOT
assume the integer sorting already sorts radial positions.
A deterministic monotone counting argument then bounds the
two entire empirical CDFs uniformly, at every real threshold.
With fixed k and B=O(√N), their normalized CDF difference tends
to zero even without a uniform angular margin. 
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex
variable {N k:ℕ}

def actualRadialCDFCount(x:Fin N→ℝ)(t:ℝ):ℕ:=
  (univ.filter fun i=>x i≤t).card

theorem actual_radial_cdf_monotone(x:Fin N→ℝ):Monotone (actualRadialCDFCount x):=by
  intro a b H
  exact Finset.card_le_card (fun i I=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp I).2.trans H⟩)

theorem actual_radial_cdf_le_rank(x:Fin N→ℝ)(t:ℝ):actualRadialCDFCount x t≤N:=by
  unfold actualRadialCDFCount
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem actual_radial_cdf_permutation(x:Fin N→ℝ)(σ:Equiv.Perm (Fin N))(t:ℝ):
    actualRadialCDFCount (x∘σ) t=actualRadialCDFCount x t:=by
  unfold actualRadialCDFCount
  simp only [Finset.card_filter]
  exact Equiv.sum_comp σ (fun i=>if x i≤t then (1:ℕ) else 0)

theorem actual_lower_opposite_cdf_complement(w:CoeffPoint N)(i:Fin N):
    actualLowerOppositeAbove w i+actualRadialCDFCount (fun j:Fin N=>(w (.inr j)).re) (w (.inl i)).re=N:=by
  unfold actualLowerOppositeAbove actualRadialCDFCount
  have E: (univ.filter fun j:Fin N=>(w (.inl i)).re<(w (.inr j)).re).card+
      (univ.filter fun j:Fin N=>¬ (w (.inl i)).re<(w (.inr j)).re).card=(univ:Finset (Fin N)).card:=
    Finset.card_filter_add_card_filter_not _
  simpa only [not_lt,Finset.card_univ,Fintype.card_fin] using E

def actualPrincipalCDFQuantileBudget(k:ℕ)(B:ℝ):ℝ:=actualPrincipalQuantileError B+2*(k:ℝ)+3

theorem actual_principal_lower_ordered_radial_quantile(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(i0:Fin N)
    (w:CoeffPoint N)(P:∀a,0<θ a∧θ a<Real.pi)(Bal:(∑a:Fin 4,θ a)=2*Real.pi)
    (T: -Real.pi≤η.im∧η.im≤Real.pi)(W:w∈actualPrincipalCanonicalVacua k η θ i0)
    (R:actualLogChartDistinct w)(n:CoeffIndex N→ℤ)(L:actualPrincipalIntegerLabel k η θ w n)
    {B:ℝ}(B0:0≤B)(H:actualRadialRowShellPopulationBound w B)(i:Fin N):
    |(actualRadialCDFCount (fun j:Fin N=>(w (.inr j)).re)
      (w (.inl (Tuple.sort (fun i:Fin N=>n (.inl i)) i))).re:ℝ)-(i.val:ℝ)|≤actualPrincipalCDFQuantileBudget k B:=by
  let σ:=Tuple.sort (fun i:Fin N=>n (.inl i))
  let v:=σ i
  let d:ℝ:=(n (.inl v):ℝ)-((i.val:ℝ)-(N:ℝ))
  let β:ℝ:=(k:ℝ)*(w (.inl v)).im/(2*Real.pi)
  let A:ℝ:=actualLowerOppositeAbove w v
  let C:ℝ:=actualRadialCDFCount (fun j:Fin N=>(w (.inr j)).re) (w (.inl v)).re
  have Comp:A+C=N:=by unfold A C;exact_mod_cast actual_lower_opposite_cdf_complement w v
  have D:=actual_principal_ordered_label_band hk η θ i0 w P Bal T W R n L
  have D':-(k:ℤ)≤n (.inl v)-((i.val:ℤ)-(N:ℤ))∧n (.inl v)-((i.val:ℤ)-(N:ℤ))≤(k:ℤ)+2:=D.2.2.2.2.1 i
  have DL:-(k:ℝ)≤d:=by unfold d;exact_mod_cast D'.1
  have DU:d≤(k:ℝ)+2:=by unfold d;exact_mod_cast D'.2
  have K0:0<(k:ℝ):=by exact_mod_cast hk
  have p:0<2*Real.pi:=by positivity
  obtain ⟨A1,A2⟩:=actual_principal_gauge_fixed_angles hk θ w i0 P W.1 W.2.2
  have Ψ:|β|≤(k:ℝ)+1:=by
    unfold β
    rw [abs_div,abs_of_pos p,abs_mul,abs_of_pos K0]
    apply (div_le_iff₀ p).mpr
    have E:|(w (.inl v)).im|≤2*Real.pi+2*Real.pi/(k:ℝ):=abs_le.mpr
      ⟨by linarith [(A1 v).1,div_nonneg p.le K0.le],(A1 v).2.le⟩
    have F:=(mul_le_mul_of_nonneg_left E K0.le)
    have Z:(k:ℝ)*(2*Real.pi/(k:ℝ))=2*Real.pi:=by field_simp
    rw [mul_add,Z] at F
    linarith
  have Q:=actual_principal_lower_bethe_quantile_row k η θ w n L Bal W.1 B0 H v
  change |(n (.inl v):ℝ)+A-β|≤actualPrincipalQuantileError B at Q
  have Z:C-(i.val:ℝ)=d-β-((n (.inl v):ℝ)+A-β):=by unfold d;linarith
  change |C-(i.val:ℝ)|≤_
  rw [Z]
  have DD:|d|≤(k:ℝ)+2:=abs_le.mpr ⟨by linarith,DU⟩
  calc
    _≤|d-β|+|(n (.inl v):ℝ)+A-β|:=abs_sub _ _
    _≤|d|+|β|+|(n (.inl v):ℝ)+A-β|:=by linarith [abs_sub d β]
    _≤actualPrincipalCDFQuantileBudget k B:=by unfold actualPrincipalCDFQuantileBudget;linarith

theorem actual_quantile_control_uniform_cdf(x y:Fin N→ℝ)(σ:Equiv.Perm (Fin N))(C:ℕ)
    (H:∀i:Fin N,|(actualRadialCDFCount y (x (σ i)):ℝ)-(i.val:ℝ)|≤(C:ℝ))(t:ℝ):
    |(actualRadialCDFCount x t:ℝ)-(actualRadialCDFCount y t:ℝ)|≤(C:ℝ)+1:=by
  let q:=actualRadialCDFCount y t
  let m:=actualRadialCDFCount (x∘σ) t
  have qN:q≤N:=actual_radial_cdf_le_rank y t
  have A: m≤q+C+1:=by
    have Sub:(univ.filter fun i:Fin N=>x (σ i)≤t)⊆univ.filter (fun i:Fin N=>i.val<q+C+1):=by
      intro i I
      have J: x (σ i)≤t:=(Finset.mem_filter.mp I).2
      have Q:=actual_radial_cdf_monotone y J
      have U: (i.val:ℝ)≤(actualRadialCDFCount y (x (σ i)):ℝ)+(C:ℝ):=by linarith [(abs_le.mp (H i)).1]
      have U':i.val≤actualRadialCDFCount y (x (σ i))+C:=by exact_mod_cast U
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp [q];omega⟩
    have E:=Finset.card_le_card Sub
    change m≤_ at E
    rw [Fin.card_filter_val_lt] at E
    exact E.trans (Nat.min_le_right _ _)
  have D:q≤m+C:=by
    have Sub:(univ.filter fun i:Fin N=>i.val<q-C)⊆univ.filter (fun i:Fin N=>x (σ i)≤t):=by
      intro i I
      have J:i.val<q-C:=(Finset.mem_filter.mp I).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      by_contra! K
      have Q:=actual_radial_cdf_monotone y K.le
      have U: (actualRadialCDFCount y (x (σ i)):ℝ)≤(i.val:ℝ)+(C:ℝ):=by linarith [(abs_le.mp (H i)).2]
      have U':actualRadialCDFCount y (x (σ i)) ≤ i.val+C:=by exact_mod_cast U
      dsimp [q] at J
      omega
    have E:=Finset.card_le_card Sub
    change _≤m at E
    rw [Fin.card_filter_val_lt,Nat.min_eq_right (by omega:q-C≤N)] at E
    omega
  have A':(m:ℝ)≤(q:ℝ)+(C:ℝ)+1:=by exact_mod_cast A
  have D':(q:ℝ)≤(m:ℝ)+(C:ℝ):=by exact_mod_cast D
  have E:m=actualRadialCDFCount x t:=actual_radial_cdf_permutation x σ t
  rw [←E]
  change |(m:ℝ)-(q:ℝ)|≤_
  exact abs_le.mpr ⟨by linarith,by linarith⟩

set_option maxHeartbeats 700000 in
theorem actual_principal_opposite_node_radial_cdf_uniform(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(i0:Fin N)(w:CoeffPoint N)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:(∑a:Fin 4,θ a)=2*Real.pi)
    (T:-Real.pi≤η.im∧η.im≤Real.pi)(W:w∈actualPrincipalCanonicalVacua k η θ i0)
    (R:actualLogChartDistinct w){B:ℝ}(B0:0≤B)(H:actualRadialRowShellPopulationBound w B)
    (C:ℕ)(CB:actualPrincipalCDFQuantileBudget k B≤(C:ℝ))(t:ℝ):
    |(actualRadialCDFCount (fun i:Fin N=>(w (.inl i)).re) t:ℝ)-
      (actualRadialCDFCount (fun j:Fin N=>(w (.inr j)).re) t:ℝ)|≤(C:ℝ)+1:=by
  obtain ⟨n,L⟩:=(actual_principal_vacuum_iff_labels k η θ w W.1).mp W.2.1
  let σ:=Tuple.sort (fun i:Fin N=>n (.inl i))
  let x:Fin N→ℝ:=fun i=>(w (.inl i)).re
  let y:Fin N→ℝ:=fun j=>(w (.inr j)).re
  have V(i:Fin N):|(actualRadialCDFCount y (x (σ i)):ℝ)-(i.val:ℝ)|≤(C:ℝ):=
    (actual_principal_lower_ordered_radial_quantile hk η θ i0 w P Bal T W R n L B0 H i).trans CB
  exact actual_quantile_control_uniform_cdf x y σ C V t

#print axioms actual_principal_lower_ordered_radial_quantile
#print axioms actual_principal_opposite_node_radial_cdf_uniform
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
