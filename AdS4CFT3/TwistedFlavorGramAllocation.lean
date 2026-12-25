import AdS4CFT3.TwistedFlavorActualGramLaw
/-! # Assigning the actual two-color Gram mass to physical cells
For each individual cell the squared occupation is a positive lower
reference. Summing the nonnegative defects charges all cross-cell and
exterior two-color mass to the same already-quantified variational slack.
The resulting comparison may be tested with any bounded smooth external
weight, without assuming independence of nearby colors.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def gramPair {N:ℕ} (w:Point N) (R:ℝ) (i j:Fin N) := probe R |rpart w i-rpart w j|/sizeScale N
def siteGram {N:ℕ} (w:Point N) (R:ℝ) (b:Fin N→ℝ) :=
  ∑i,∑j,b i*gramPair w R i j

theorem gramPair_nn {N:ℕ} (w:Point N) {R:ℝ} (rp:0≤R) (i j:Fin N) :
    0≤gramPair w R i j := div_nonneg (probe_nonneg rp (abs_nonneg _))
    (by unfold sizeScale;positivity)

theorem gramPairs_total {N:ℕ} (w:Point N) (R:ℝ) :
    (∑i,∑j,gramPair w R i j)=fullGram w R := by simp only [gramPair,←sum_div];rfl

theorem block_gram_ref {N M:ℕ} (hn:0<N) (w:Point N) (q:Fin N→Option (Fin M))
    (u:Fin M→ℝ) {δ T R:ℝ} (dp:0<δ) (rp:0<R) (rt:R≤T)
    (cell:∀j,∀i∈binFiber q (some j),position w i∈Set.Icc (u j) (u j+δ)) (j:Fin M) :
    binMass q j^2/(δ+T/sqrt N)*probeMoment R≤
      ∑i∈binFiber q (some j),∑l∈binFiber q (some j),gramPair w R i l := by
  let J:=binFiber q (some j);let x:=fun i:Fin N=> -rpart w i
  have n:0<(N:ℝ):=by exact_mod_cast hn
  have d:=sqrt_pos.mpr n
  have den:0<sqrt N*δ+T:=by linarith [mul_pos d dp]
  have e:0<δ+T/sqrt N:=by positivity [rp.trans_le rt]
  have c(i:Fin N)(hi:i∈J):x i∈Set.Icc (sqrt N*u j) (sqrt N*u j+sqrt N*δ):=by
    dsimp [x];rw [←physical_scale hn w i]
    obtain ⟨lo,hi'⟩:=cell j i hi
    exact ⟨mul_le_mul_of_nonneg_left lo d.le,by simpa only [mul_add] using mul_le_mul_of_nonneg_left hi' d.le⟩
  have b:=probe_ref J x (mul_nonneg d.le dp.le) rp rt c
  have id:binMass q j^2/(δ+T/sqrt N)*probeMoment R=
      cellRef J (sqrt N*δ) T*probeMoment R/sizeScale N:=by
    unfold cellRef binMass sizeScale;change ((J.card:ℝ)/(N:ℝ))^2/_*_=_
    have norm {n d m x:ℝ} (hd:0<d) (sq:d^2=n) (A:0<d*δ+T) (E:0<δ+T/d) :
        (m/n)^2/(δ+T/d)*x=m^2/(d*δ+T)*x/(n*d):=by
      rw [←sq];field_simp [hd.ne',A.ne',E.ne'] <;>ring
    exact norm d (sq_sqrt n.le) den e
  rw [id]
  apply (div_le_div_of_nonneg_right b (scale_pos hn).le).trans_eq
  unfold probeSum gramPair;simp_rw [sum_div]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro l _
  dsimp [x];rw [neg_sub_neg,abs_sub_comm]

private theorem priced_block_lower {N M:ℕ} (q:Fin N→Option (Fin M))
    (G:Fin N→Fin N→ℝ) (c:Fin M→ℝ) (b:Fin N→ℝ) (z:Fin M→ℝ) {e:ℝ} (ep:0≤e)
    (nn:∀i j,0≤G i j) (b0:∀i,0≤b i) (z0:∀j,0≤z j)
    (each:∀j,c j≤∑i∈binFiber q (some j),∑l∈binFiber q (some j),G i l)
    (near:∀j,∀i∈binFiber q (some j),z j≤b i+e) :
    (∑j,z j*c j)≤(∑i,∑j,b i*G i j)+e*(∑i,∑j,G i j) := by
  let F:=fun i j=>(b i+e)*G i j
  have non(i j):0≤F i j:=mul_nonneg (add_nonneg (b0 i) ep) (nn i j)
  have one(j:Fin M):z j*c j≤∑i∈binFiber q (some j),∑l∈binFiber q (some j),F i l:=by
    apply (mul_le_mul_of_nonneg_left (each j) (z0 j)).trans
    rw [mul_sum];apply sum_le_sum;intro i hi
    rw [mul_sum];exact sum_le_sum (fun l _=>mul_le_mul_of_nonneg_right (near j i hi) (nn i l))
  have a:=(sum_le_sum (s:=univ) (fun j _=>one j)).trans (drop_cross_bins q F non)
  simpa only [F,add_mul,sum_add_distrib,←mul_sum] using a

theorem weighted_gram_sandwich {N M:ℕ} (q:Fin N→Option (Fin M))
    (G:Fin N→Fin N→ℝ) (c:Fin M→ℝ) (b:Fin N→ℝ) (z:Fin M→ℝ) {e B:ℝ} (ep:0≤e) (bp:0≤B)
    (nn:∀i j,0≤G i j) (bnd:∀i,b i∈Set.Icc 0 B) (zb:∀j,z j∈Set.Icc 0 B)
    (each:∀j,c j≤∑i∈binFiber q (some j),∑l∈binFiber q (some j),G i l)
    (near:∀j,∀i∈binFiber q (some j),|b i-z j|≤e) :
    let total:=∑i,∑j,G i j; let reference:=∑j,c j
    |(∑i,∑j,b i*G i j)-(∑j,z j*c j)|≤B*(total-reference)+e*total := by
  intro total reference
  have l:=priced_block_lower q G c b z ep nn (fun i=>(bnd i).1) (fun j=>(zb j).1) each
    (fun j i hi=>by linarith only [(abs_le.mp (near j i hi)).1])
  have u:=priced_block_lower q G c (fun i=>B-b i) (fun j=>B-z j) ep nn
    (fun i=>sub_nonneg.mpr (bnd i).2) (fun j=>sub_nonneg.mpr (zb j).2) each
    (fun j i hi=>by linarith only [(abs_le.mp (near j i hi)).2])
  simp only [sub_mul,sum_sub_distrib,←mul_sum] at u
  have unused:reference≤total:=(sum_le_sum (s:=univ) (fun j _=>each j)).trans (drop_cross_bins q G nn)
  have add:=mul_nonneg bp (sub_nonneg.mpr unused)
  simp only [←mul_sum] at l ⊢
  apply abs_le.mpr;constructor <;>dsimp [total,reference] at * <;>linarith only [l,u,add]

#print axioms block_gram_ref
#print axioms weighted_gram_sandwich
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
