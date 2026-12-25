import AdS4CFT3.D4FluxMagneticLaplacian
import AdS4CFT3.D4FluxYukawaFlavor

/-! # Actual charged cylinder Dirac fields with ABJM Yukawa mass

The differential part is the archived Hopf-horizontal spinor Dirac operator;
mass is chirality-odd in the Hamiltonian. This derives the paired branches
and the unpaired spectral asymmetry before any claim about a quantum index.
The two flavor lines have equal |m| and opposite signs, as obtained from
the actual condensate coupling in D4FluxYukawaFlavor. We exhibit smooth
eigenfunctions and their independent spectator multiplicities; no general
operator-domain theorem is needed for these constructed modes. -/
noncomputable section
namespace AdS4CFT3.D4FluxMassiveMonopoleDirac
open OneLoop.Frame OneLoop.MatrixModes MonopoleHorizontal MonopoleHopf Complex
open D4FluxMagneticLaplacian (magnetic)
abbrev S:=(H→ℂ)×(H→ℂ)
def ham (m:ℝ) (v:S):S:=
  (fun q=> (dirac 1 v).1 q+(m:ℂ)*v.1 q,fun q=>(dirac 1 v).2 q-(m:ℂ)*v.2 q)
def energy (r s:ℕ):ℝ:=((r:ℝ)+s+2)/2
def angularSpin (r s:ℕ):ℝ:=((r:ℝ)+s+1)/2
theorem matrix {N:ℕ} (w:Fin N→ℂ) (r s:ℕ) (m:ℝ) (a b:ℂ) :
    ham m (doublet w r s a b)=doublet w r s
      ((m:ℂ)*a+((r:ℂ)+1)*b) (((s:ℂ)+1)*a-(m:ℂ)*b) := by
  rw [ham,MonopoleHorizontal.matrix];apply Prod.ext <;>funext q <;>simp [doublet] <;> ring
theorem paired {N:ℕ} (w:Fin N→ℂ) (r s:ℕ) (m e:ℝ)
    (he:e^2=m^2+((r:ℝ)+1)*((s:ℝ)+1)) :
    ham m (doublet w r s ((r:ℂ)+1) ((e:ℂ)-m))=
      (e:ℂ) • doublet w r s ((r:ℂ)+1) ((e:ℂ)-m) := by
  have E:(e:ℂ)^2=(m:ℂ)^2+((r:ℂ)+1)*((s:ℂ)+1):=by exact_mod_cast he
  rw [matrix];apply Prod.ext <;> funext q
  · change ((m:ℂ)*((r:ℂ)+1)+((r:ℂ)+1)*((e:ℂ)-m))*_= _;simp [doublet];ring
  · change (((s:ℂ)+1)*((r:ℂ)+1)-(m:ℂ)*((e:ℂ)-m))*poly w (r+1) s q=
      (e:ℂ)*(((e:ℂ)-m)*poly w (r+1) s q)
    linear_combination -(poly w (r+1) s q)*E
theorem dispersion (r s:ℕ) : energy r s^2=magnetic ((r:ℤ)-s)^2+((r:ℝ)+1)*((s:ℝ)+1) := by
  unfold energy magnetic;push_cast;ring
theorem signs {N:ℕ} (w:Fin N→ℂ) (r s:ℕ) {m e:ℝ}
    (hm:m=magnetic ((r:ℤ)-s) ∨ m= -magnetic ((r:ℤ)-s))
    (he:e=energy r s ∨ e= -energy r s) :
    ham m (doublet w r s ((r:ℂ)+1) ((e:ℂ)-m))=
      (e:ℂ) • doublet w r s ((r:ℂ)+1) ((e:ℂ)-m) := by
  apply paired;rcases he with rfl|rfl <;> rcases hm with rfl|rfl <;> simpa using dispersion r s
theorem charges {N:ℕ} (w:Fin N→ℂ) (r s:ℕ) (m e:ℝ) :
    let v:=doublet w r s ((r:ℂ)+1) ((e:ℂ)-m)
    Charged (((r:ℤ)-s)-1) v.1 ∧ Charged (((r:ℤ)-s)+1) v.2 :=
  doublet_charge .. 
theorem spins (r s:ℕ):energy r s=angularSpin r s+1/2:=by unfold energy angularSpin;ring
theorem tower (p:ℤ) (n:ℕ):angularSpin (D4FluxMagneticLaplacian.up p n) (D4FluxMagneticLaplacian.down p n)=
    (p.natAbs:ℝ)/2+n+1/2 := by
  have e:=D4FluxMagneticLaplacian.spin_of p n
  unfold angularSpin D4FluxMagneticLaplacian.spin D4FluxMagneticLaplacian.jmag at *;linarith

theorem unpaired {N:ℕ} (w:Fin N→ℂ) (t:ℕ) (m:ℝ) :
    ham m (poly w t 0,0)=(m:ℂ) • (poly w t 0,(0:H→ℂ)) ∧
    ham m (0,poly w 0 t)=(-(m:ℂ)) • ((0:H→ℂ),poly w 0 t) := by
  obtain ⟨u,v⟩:=edges w t 1
  constructor
  · rw [ham,u];apply Prod.ext <;>funext q <;>simp
  · rw [ham,v];apply Prod.ext <;>funext q <;>simp

/-- The upper zero mode has p=t+1, the lower p=−(t+1). For mass m=p/2
    their signed frequencies are BOTH +|p|/2; reversing just the Yukawa
    flavor line reverses both frequencies. This is why knowing m² alone
    is insufficient for a monopole letter count. -/
theorem positive_flux_edge {N:ℕ} (w:Fin N→ℂ) (t:ℕ) (ε:ℝ) :
    let p:ℤ:=(t:ℤ)+1
    Charged (p-1) (poly w t 0) ∧
      ham (ε*magnetic p) (poly w t 0,0)=
        ((ε*((t:ℝ)+1)/2:ℝ):ℂ) • (poly w t 0,(0:H→ℂ)) := by
  dsimp only
  constructor
  · simpa using poly_char w t 0
  · rw [(unpaired ..).1];congr 2;unfold magnetic;push_cast;ring
theorem negative_flux_edge {N:ℕ} (w:Fin N→ℂ) (t:ℕ) (ε:ℝ) :
    let p:ℤ:= -((t:ℤ)+1)
    Charged (p+1) (poly w 0 t) ∧
      ham (ε*magnetic p) (0,poly w 0 t)=
        ((ε*((t:ℝ)+1)/2:ℝ):ℂ) • ((0:H→ℂ),poly w 0 t) := by
  dsimp only
  constructor
  · convert poly_char w 0 t using 1 <;> push_cast <;> omega
  · rw [(unpaired ..).2];congr 1;unfold magnetic;push_cast;ring

theorem edge_degeneracy (t:ℕ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (fun m:Fin (t+1)=>Y t (⟨t,by omega⟩,m))))=t+1 ∧
    Module.finrank ℂ (Submodule.span ℂ (Set.range (fun m:Fin (t+1)=>Y t (0,m))))=t+1 :=
  ⟨spectator_rank ..,spectator_rank ..⟩
end AdS4CFT3.D4FluxMassiveMonopoleDirac
#print axioms AdS4CFT3.D4FluxMassiveMonopoleDirac.signs
#print axioms AdS4CFT3.D4FluxMassiveMonopoleDirac.negative_flux_edge
