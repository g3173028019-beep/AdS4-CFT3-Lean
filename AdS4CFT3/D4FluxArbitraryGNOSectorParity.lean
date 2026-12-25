import AdS4CFT3.D4FluxEntireMonopoleIndexTrace

/-! # Fractional index grading at unequal GNO multisets

Even when the two color spectra do not match, each matter energy in
twice-index units is odd and its first-node center charge is ±1;
every root energy is even and has zero center charge. The local
gauge projection makes d≡kΣmᵢ (mod 2) necessary. The integer
Casimir contribution 2ε₀ does not alter this parity. -/
noncomputable section
namespace AdS4CFT3.D4FluxArbitraryGNOSectorParity
open D4FluxNonabelianOrdinaryIndexShell
open D4FluxNonabelianHolonomyShell (gaugeWeight projected division coefficient_gauss)
open D4FluxAnyRankResidualWeylIntegral (Color root)
open D4FluxIndexHaarProjection (Weight edge atom)
def left {n:ℕ} (q:Weight (Color n)):ℤ:=∑i,q (false,i)
theorem letter {n d:ℕ} (m t:Flux n) (a:Modes n d): (2:ℤ)∣(cost m t a:ℤ)+left (gauge a) := by
  rcases a with ⟨i,j,o,f,c,h⟩|⟨⟨b,i,j⟩,ne⟩
  · cases o <;>cases f <;>simp [cost,D4FluxNonabelianOrdinaryIndexShell.gauge,left,edge,atom,Pi.single_apply,Finset.sum_add_distrib,
      D4FluxAbelianAllOrderFock.includeAtom,D4FluxAbelianAllOrderFock.charge1,D4FluxAbelianAllOrderFock.deg,D4FluxAbelianAllOrderFock.fermion] <;>omega
  · cases b <;>simp [cost,D4FluxNonabelianOrdinaryIndexShell.gauge,root,left,edge,atom,Pi.single_apply,Finset.sum_add_distrib]
theorem all {n d:ℕ} (m t:Flux n) (v:Fock n d):(2:ℤ)∣(totalCost m t v:ℤ)+left (colorCharge v) := by
  have T:left (colorCharge v)=∑a:Modes n d,((v a).val:ℤ)*left (gauge a):=by
    unfold left colorCharge;simp only [Finset.sum_apply,Pi.smul_apply,nsmul_eq_mul]
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro a _
    change (∑i,((v a).val:ℤ)*gauge a (false,i))=_;rw [←Finset.mul_sum]
  rw [T];unfold totalCost;push_cast;rw [←Finset.sum_add_distrib]
  apply Finset.dvd_sum;intro a _;rw [←mul_add];exact dvd_mul_of_dvd_right (letter m t a) _
theorem survives {n d:ℕ} (m t:Flux n) (k:ℕ) (v:Fock n d) (G:gaugeWeight k m t v=0):
    (2:ℤ)∣(totalCost m t v:ℤ)-(k:ℤ)*∑i,m i := by
  have eq:=congrArg left G
  change (∑i,(singletPhase k m t (false,i)+colorCharge v (false,i)))=(∑_:Fin n,(0:ℤ)) at eq
  simp only [singletPhase,Bool.false_eq_true,ite_false,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const_zero] at eq
  have L:left (colorCharge v)= -((k:ℤ)*∑i,m i):=by unfold left;omega
  simpa only [L,sub_eq_add_neg] using all m t v
theorem vanishes {n:ℕ} (m t:Flux n) (d k:ℕ) (r s:ℂ) (H:¬(2:ℤ)∣(d:ℤ)-(k:ℤ)*∑i,m i):
    projected d k m t r s=0 := by
  rw [coefficient_gauss];suffices E:(∑v∈shell d m t,if gaugeWeight k m t v=0 then amplitude r s v else 0)=0 by rw [E,mul_zero]
  apply Finset.sum_eq_zero;intro v hv
  have deg:totalCost m t v=d:=(Finset.mem_filter.mp hv).2
  have ne:gaugeWeight k m t v≠0:=fun g=>H (by simpa only [deg] using survives m t k v g)
  simp [ne]
end AdS4CFT3.D4FluxArbitraryGNOSectorParity
#print axioms AdS4CFT3.D4FluxArbitraryGNOSectorParity.vanishes
