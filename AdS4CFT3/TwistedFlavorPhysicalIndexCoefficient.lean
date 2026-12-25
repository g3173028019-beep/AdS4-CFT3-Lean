import AdS4CFT3.TwistedFlavorGenuineHandleCoefficient
/-! # The microscopic index theorem in the four original flavor labels
The input chemical potentials need not be ordered and need not individually
be smaller than pi. Only positivity, the sum constraint, and the two
within-doublet non-degeneracies are used. The Bethe equations below are
in the original, not the sorted, fugacities.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate Baryonic Physical RadialBethe
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

theorem sorted_original_pairing (F:Fin 4→ℝ) (pos:∀i,0<F i) (tot:∑i,F i=2*Real.pi) :
    realPairs (sortedD (physicalRegion F pos tot) (physicalMean F)) (fromFour F):=by
  obtain ⟨L,R⟩:=Delta_relabel F pos tot
  constructor
  · rcases L with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inr ⟨b,a⟩
    · exact Or.inl ⟨b,a⟩
  · rcases R with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inr ⟨b,a⟩
    · exact Or.inl ⟨b,a⟩

theorem coefficient_original_labels (k:ℕ) (F:Fin 4→ℝ) (pos:∀i,0<F i) (tot:∑i,F i=2*Real.pi) :
    predictedHandleCoefficient (sortedD (physicalRegion F pos tot) (physicalMean F)) k=
       Real.sqrt (2*(k:ℝ)*(∏i,F i))/3*(∑i,1/F i) := by
  let D:=sortedD (physicalRegion F pos tot) (physicalMean F)
  have rel:=sorted_original_pairing F pos tot
  have eq:D.prod=∏i,F i:=by rw [prod_relabel rel];simp only [Fin.prod_univ_four,fromFour,Charges.prod]
  have inv:inverseChargeSum D=∑i,1/F i:=by
    simp only [Fin.sum_univ_four]
    rcases rel.1 with ⟨a,b⟩|⟨a,b⟩ <;>rcases rel.2 with ⟨c,d⟩|⟨c,d⟩ <;>
      change 1/D.a+1/D.b+1/D.c+1/D.d=_ <;>
      simp only [D,a,b,c,d,fromFour] <;>ring
  change Real.sqrt k*Real.sqrt (2*D.prod)/3*inverseChargeSum D=_
  rw [eq,inv,←Real.sqrt_mul (Nat.cast_nonneg _)]
  congr 3 <;>ring

theorem full_simplex_selected_index (k:ℕ) (hk:0<k) (F:Fin 4→ℝ)
    (pos:∀i,0<F i) (tot:∑i,F i=2*Real.pi) (splitA:F 0≠F 1) (splitB:F 2≠F 3) :
    let p:=physicalRegion F pos tot;let η:=physicalMean F
    ∃ z:∀N,Point N,(∀N,fullActive k p η (z N) ∧
      (∀u,fourRows k 1 (physicalY F) (hol (z N)) u=1) ∧
      regularFour (physicalY F) (hol (z N)) ∧ separated (hol (z N)) ∧
      (ordinaryFour k 1 (physicalY F) (hol (z N))).det≠0 ∧
      IsolatedAt (fourSolutions N k 1 (physicalY F)) (hol (z N)) ∧
      ∃r:ℝ,0<r ∧ fourHandle k 1 (physicalY F) (hol (z N))=(r:ℂ)) ∧
      Tendsto (fun N=>Real.log ‖fourHandle k 1 (physicalY F) (hol (z N))‖/sizeScale N) atTop
        (𝓝 (Real.sqrt (2*(k:ℝ)*(∏i,F i))/3*(∑i,1/F i))) := by
  intro p η
  obtain ⟨h,pe⟩:=Baryonic.physical_relabel F pos tot
  have a:0<p.α:=div_pos (abs_pos.mpr (sub_ne_zero.mpr splitA)) (by norm_num)
  have b:0<p.β:=div_pos (abs_pos.mpr (sub_ne_zero.mpr splitB)) (by norm_num)
  obtain ⟨z,base,_⟩:=on_physical_chamber hk p (η:=η) h
  let w:=fun N=>chosen N hk p η
  have S(N:ℕ):State p (levelTime k hk) η (w N):=chosen_state N hk h
  have eq(N:ℕ):z N=physicalPoint k η (w N):=fullInj p (by exact_mod_cast hk.ne':(k:ℝ)≠0) η
    (base N).1 (physical_window k (S N)) (funext fun u=>((base N).2.1 u).trans (logPhysical hk (S N) u).symm)
  have rows(N:ℕ)(u):fourRows k 1 (physicalY F) (hol (z N)) u=1:=by rw [←permRows pe];exact (base N).2.2.1 u
  have handle(N:ℕ):fourHandle k 1 (physicalY F) (hol (z N))=physicalHandle k p η (w N):=by rw [←permHandle pe,eq];rfl
  refine ⟨z,?_,?_⟩
  · intro N;obtain ⟨_,_,_,_,_,_,_,r,rp,er⟩:=base N
    have H':fourHandle k 1 (physicalY F) (hol (z N))=(r:ℂ):=by rw [←permHandle pe];exact er
    have nz:fourHandle k 1 (physicalY F) (hol (z N))≠0:=H' ▸ (Complex.ofReal_ne_zero.mpr rp.ne')
    obtain ⟨reg,sep,det,isol⟩:=activeConsequences (fun i=>Strip.phase_nz _) (fun _=>Complex.exp_ne_zero _) nz (rows N)
    exact ⟨base N,rows N,reg,sep,det,isol,r,rp,H'⟩
  · simp_rw [handle];rw [←coefficient_original_labels k F pos tot]
    exact exact_original_selected_handle hk a b h w S

#print axioms full_simplex_selected_index
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
