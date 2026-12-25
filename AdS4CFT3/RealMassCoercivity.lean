import AdS4CFT3.RealMassTent
import AdS4CFT3.RealMassModel
/-! # Nonlinear mirror interaction: finite-configuration coercivity
Completing the exact square gives the full extra leading mass 4ka².
Only the first absolute moment of the feature enters the O(N) error. -/
noncomputable section
namespace AdS4CFT3.MassGas.RealMass
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Filter Set
open scoped Topology

theorem corr_support {a k A v:ℝ} (ha:0≤a) (hk:0<k) (hA:0<A) (hv:0≤v) {n:ℕ} (x:Vec n) :
    v*extra k a/2*(∑i,tent A (x i))-v^2*A^3/12*extra k a-(n:ℝ)*v*k^2*a*moment a≤delta a k x := by
  let u:=v*k*a
  have hu:0≤u:=mul_nonneg (mul_nonneg hv hk.le) ha
  let f (i:Fin n) (t:ℝ):=feat a (t-x i/k)
  let G(t:ℝ):=∑i,f i t
  let ψ:=probe k A
  have hg (t:ℝ):G t^2=∑i,∑j,f i t*f j t := by
    simp only [G,sq,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
  have hI (i j:Fin n):Integrable (fun t=>f i t*f j t) := (gram_parts ha _ _).1
  have hK (i j:Fin n):(∫t,f i t*f j t)=corr a ((x i-x j)/k) := by rw [sub_div];exact (gram_parts ha _ _).2
  have hG:Integrable (fun t=>G t^2) := by simp_rw [hg];exact integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>hI i j
  have hD:(∫t,G t^2)=2*delta a k x := by
    simp_rw [hg]
    rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hI i j))]
    simp_rw [integral_finsetSum _ (fun j _=>hI _ j),hK]
    have hS (i j:Fin n):corr a ((x i-x j)/k)=corr a ((x j-x i)/k) := by rw [show (x i-x j)/k= -((x j-x i)/k) by ring,corr_even]
    rw [diagonal_pair_decomposition _ hS]
    simp only [sub_self,zero_div,corr_diag,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,delta];ring
  have hFP(i:Fin n): Integrable (fun t=>f i t*ψ t) := feat_probe_int ha hA.le _ _
  have hGP:Integrable (fun t=>G t*ψ t) := by simp only [G,Finset.sum_mul];exact integrable_finsetSum _ (fun i _=>hFP i)
  have hGPV:2*a*(∑i,tent A (x i))-(n:ℝ)*(k*moment a)≤∫t,G t*ψ t := by
    simp only [G,Finset.sum_mul,Finset.mul_sum,integral_finsetSum _ (fun i _=>hFP i)]
    have H:=Finset.sum_le_sum (s:=Finset.univ) fun (i:Fin n) _=>tent_reproduction ha hk hA.le (x i)
    simpa only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using H
  have hP:=probe_square hA hk
  have h0 : 0≤∫t,(G t^2-(2*u)*(G t*ψ t))+u^2*ψ t^2 := by
    apply integral_nonneg;intro t
    calc 0≤(G t-u*ψ t)^2 := sq_nonneg _
         _ = _ := by ring
  have hI1:Integrable (fun t=>G t^2-2*u*(G t*ψ t)) := hG.sub (hGP.const_mul _)
  have hI2:Integrable (fun t=>u^2*ψ t^2) := hP.1.const_mul _
  rw [integral_add hI1 hI2,integral_sub hG (hGP.const_mul (2*u)),integral_const_mul,integral_const_mul,hD] at h0
  change 0≤2*delta a k x-2*u*(∫t,G t*ψ t)+u^2*(∫t,probe k A t^2) at h0
  rw [hP.2] at h0
  have hcost:u^2*(2*A^3/(3*k))=2*(v^2*A^3/12*extra k a) := by unfold u extra;field_simp;ring
  rw [hcost] at h0
  have H:=mul_le_mul_of_nonneg_left hGPV hu
  dsimp only [u] at H h0
  unfold extra at h0 ⊢;nlinarith only [H,h0]

def cutMass (k a:ℝ) (m:ℕ) := partialMass k m+extra k a
def full (k a:ℝ) := π^2*k+extra k a
lemma partial_pos {k:ℝ} (hk:0<k) (a:ℝ) {m:ℕ} (hm:0<m) : 0<cutMass k a m := add_pos_of_pos_of_nonneg (partialMass_pos hk hm) (by unfold extra;positivity)
lemma full_pos {k:ℝ} (hk:0<k) (a:ℝ) : 0<full k a := by unfold full extra;positivity
def cert (k a:ℝ) (m n:ℕ) (s A:ℝ) :=
  s*(n:ℝ)*A/2-(s/cutMass k a m)^2*A/2*boundaryCost k m-
    (s/cutMass k a m)^2*A^3/12*cutMass k a m-(n:ℝ)/2*selfCost m-
    (n:ℝ)*(s/cutMass k a m)*k^2*a*moment a
theorem energy_bound {a k A:ℝ} (ha:0≤a) (hk:0<k) (hA:0<A) {n m:ℕ}
    (hm:0<m) (x:Vec n) (hx:Function.Injective x) (s:ℝ) (hs:0≤s) :
    cert k a m n s A≤s/2*(∑i,|x i|)+pairSum (fun i j=>interaction k (x i-x j))+delta a k x := by
  let v:=s/cutMass k a m
  have hp:=partial_pos hk a hm
  have hv:0≤v:=div_nonneg hs hp.le
  have H:=add_le_add (interaction_tent_bound hk hA.le x hx v m) (corr_support ha hk hA hv x)
  have hp':v*partialMass k m+v*extra k a=s := by rw [←mul_add];exact div_mul_cancel₀ _ hp.ne'
  have ht:(n:ℝ)*A≤(∑i,|x i|)+∑i,tent A (x i) := by
    rw [←Finset.sum_add_distrib]
    calc (n:ℝ)*A=∑_i:Fin n,A := by simp
         _ ≤ _ := Finset.sum_le_sum fun i _=>by unfold tent;linarith only [le_max_left (A-|x i|) 0]
  change s*_ *A/2-v^2*A/2*boundaryCost k m-v^2*A^3/12*(partialMass k m+extra k a)-_/2*selfCost m-_*v*k^2*a*moment a≤_
  nlinarith only [H,mul_le_mul_of_nonneg_left ht hs,congrArg (fun r:ℝ=>r*(∑i,tent A (x i))) hp']
end AdS4CFT3.MassGas.RealMass
