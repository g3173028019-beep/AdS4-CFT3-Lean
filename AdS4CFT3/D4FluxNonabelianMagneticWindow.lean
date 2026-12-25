import AdS4CFT3.D4FluxNonabelianHolonomyShell
import AdS4CFT3.D4FluxAllRankIndexLetterBound
import AdS4CFT3.D4FluxBareCasimirChargeGap

/-! # Bounding the infinite GNO sum at each ordinary-index order

Use a different signed color potential for *each* of the independent
left and right cocharacters. Gauge-charge calibration on every
oscillator converts its total degree bound into a bound on the
absolute size of both magnetic spectra. A degree-zero vector has
equal magnetic endpoints and zero calibrated charge, even when the
equal-flux block is highly degenerate. This supplies a rigorous
finite window for the full sector sum without assuming matched
GNO multisets, positive charges, or taking N large. -/
noncomputable section
namespace AdS4CFT3.D4FluxNonabelianMagneticWindow
open D4FluxNonabelianOrdinaryIndexShell
open D4FluxNonabelianHolonomyShell (gaugeWeight projected division coefficient_gauss)
open D4FluxAllRankIndexLetterBound (sign bounds calibrated)
open D4FluxIndexHaarProjection (Weight edge atom)
open D4FluxAnyRankResidualWeylIntegral (Color root)
open D4FluxAbelianAllOrderFock (charge1 positive)
def potential {n:ℕ} (m t:Flux n) (c:Color n):ℤ:=if c.1 then sign (t c.2) else -(sign (m c.2))
def calibration {n:ℕ} (m t:Flux n) (q:Weight (Color n)):ℤ:=∑c,potential m t c*q c
def size {n:ℕ} (m:Flux n):ℤ:=∑i,|m i|
theorem potential_bounds {n:ℕ} (m t:Flux n) (c:Color n):-1≤potential m t c ∧ potential m t c≤1 := by
  rcases c with ⟨b,i⟩;cases b <;>simp only [potential,Bool.false_eq_true,ite_false,ite_true] <;>have H:=bounds (m i) <;>have K:=bounds (t i) <;>omega
theorem additive {n:ℕ} (m t:Flux n) (p q:Weight (Color n)):
    calibration m t (p+q)=calibration m t p+calibration m t q := by simp [calibration,mul_add,Finset.sum_add_distrib]
theorem site {n:ℕ} (m t:Flux n) (c:Color n) (z:ℤ):calibration m t (atom c z)=potential m t c*z := by
  classical
  simp [calibration,atom,Pi.single_apply,mul_ite]
theorem edge_score {n:ℕ} (m t:Flux n) (c b:Color n) (z:ℤ):
    calibration m t (edge c b z)=(potential m t c-potential m t b)*z := by
  rw [edge,additive,site,site];ring
theorem localBound {n d:ℕ} (m t:Flux n) (a:Modes n d):
    calibration m t (D4FluxNonabelianOrdinaryIndexShell.gauge a)≤2*(cost m t a:ℤ) := by
  rcases a with ⟨i,j,u⟩|⟨⟨b,i,j⟩,distinct⟩
  · rw [D4FluxNonabelianOrdinaryIndexShell.gauge,edge_score]
    have l:=potential_bounds m t (false,i);have r:=potential_bounds m t (true,j)
    have h:=positive (D4FluxAbelianAllOrderFock.includeAtom u)
    have ab:=abs_nonneg (m i-t j)
    unfold cost charge1;split <;>push_cast <;>omega
  · rw [D4FluxNonabelianOrdinaryIndexShell.gauge,root,edge_score,mul_one]
    let x:=(if b then t else m) i;let y:=(if b then t else m) j
    change potential m t (b,i)-potential m t (b,j)≤2*((2*(x-y).natAbs:ℕ):ℤ)
    by_cases E:x=y
    · have U:potential m t (b,i)=potential m t (b,j):=by
        cases b <;>simp only [potential,Bool.false_eq_true,ite_false,ite_true] <;>simp_all [x,y]
      rw [U,sub_self];positivity
    · have z:0<(x-y).natAbs:=Int.natAbs_pos.mpr (sub_ne_zero.mpr E)
      have L:=potential_bounds m t (b,i);have R:=potential_bounds m t (b,j);omega
theorem weighted {n d:ℕ} (m t:Flux n) (v:Fock n d):
    calibration m t (colorCharge v)=
      ∑a:Modes n d,((v a).val:ℤ)*calibration m t (D4FluxNonabelianOrdinaryIndexShell.gauge a) := by
  simp only [calibration,colorCharge,Finset.sum_apply,Pi.smul_apply,nsmul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro a _;apply Finset.sum_congr rfl;intro c _
  change potential m t c*(((v a).val:ℤ)*D4FluxNonabelianOrdinaryIndexShell.gauge a c)=_;ring
theorem bare {n:ℕ} (k:ℕ) (m t:Flux n):calibration m t (singletPhase k m t)= -(k:ℤ)*(size m+size t) := by
  simp only [calibration,Fintype.sum_prod_type,Fintype.sum_bool,potential,singletPhase,Bool.false_eq_true,ite_false,ite_true]
  have L (a:ℤ): -(sign a)*((k:ℤ)*a)= -(k:ℤ)*|a|:=by rw [←calibrated a];ring
  have R (a:ℤ):sign a*(-(k:ℤ)*a)= -(k:ℤ)*|a|:=by rw [←calibrated a];ring
  simp only [L,R,←Finset.mul_sum,size];ring
theorem bound {n d:ℕ} (k:ℕ) (m t:Flux n) (v:Fock n d) (G:gaugeWeight k m t v=0):
    (k:ℤ)*(size m+size t)≤2*(totalCost m t v:ℤ) := by
  have C:=congrArg (calibration m t) G
  change calibration m t (singletPhase k m t+colorCharge v)=calibration m t 0 at C
  rw [additive,bare,weighted] at C
  have Z:calibration m t 0=0:=by simp [calibration]
  rw [Z] at C
  calc
    _=∑a:Modes n d,((v a).val:ℤ)*calibration m t (D4FluxNonabelianOrdinaryIndexShell.gauge a):=by linarith
    _≤∑a:Modes n d,((v a).val:ℤ)*(2*(cost m t a:ℤ)):=Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (localBound m t a) (by positivity))
    _=_:=by unfold totalCost;push_cast;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro a _;ring
theorem occupied {n:ℕ} (d k:ℕ) (m t:Flux n) (r s:ℂ) (H:projected d k m t r s≠0):
    ∃v∈shell d m t,gaugeWeight k m t v=0 := by
  classical
  by_contra! e;apply H
  rw [coefficient_gauss];suffices z:(∑v∈shell d m t,if gaugeWeight k m t v=0 then amplitude r s v else 0)=0 by rw [z,mul_zero]
  exact Finset.sum_eq_zero (fun v hv=>if_neg (e v hv))
theorem sector {n:ℕ} (d k:ℕ) (m t:Flux n) (r s:ℂ) (H:projected d k m t r s≠0):
    (k:ℤ)*(size m+size t)≤2*d := by
  obtain ⟨v,h,g⟩:=occupied d k m t r s H;have e:totalCost m t v=d:=(Finset.mem_filter.mp h).2
  simpa only [e] using bound k m t v g
theorem absolute {n:ℕ} (d k:ℕ) (m t:Flux n) (r s:ℂ) (H:projected d k m t r s≠0):
    (k:ℤ)*(size m+size t)+4*D4FluxBareCasimirCuts.epsilon m t≤2*exponent2 m t d := by
  have e:=sector d k m t r s H;unfold exponent2;linarith
theorem coordinate {n:ℕ} (d k:ℕ) [NeZero k] (m t:Flux n) (r s:ℂ) (H:projected d k m t r s≠0) (i:Fin n):
    |m i|≤2*d ∧ |t i|≤2*d := by
  have pm:0≤size m:=Finset.sum_nonneg (fun _ _=>abs_nonneg _);have pt:0≤size t:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have hm:|m i|≤size m:=Finset.single_le_sum (fun j _=>abs_nonneg (m j)) (Finset.mem_univ i)
  have ht:|t i|≤size t:=Finset.single_le_sum (fun j _=>abs_nonneg (t j)) (Finset.mem_univ i)
  have K:(1:ℤ)≤k:=by exact_mod_cast NeZero.pos k
  have a:=sector d k m t r s H
  have b:=mul_le_mul_of_nonneg_right K (add_nonneg pm pt);omega
end AdS4CFT3.D4FluxNonabelianMagneticWindow
#print axioms AdS4CFT3.D4FluxNonabelianMagneticWindow.absolute
