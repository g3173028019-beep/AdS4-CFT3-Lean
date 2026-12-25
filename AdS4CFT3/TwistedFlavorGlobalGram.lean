import AdS4CFT3.TwistedFlavorGramExcess
import AdS4CFT3.TwistedFlavorBinnedLower
import AdS4CFT3.TwistedFlavorExpCloud
/-! # The complete microscopic probe and the genuine four-root saddle
Unlike a tagged in-cell statistic, this observable sees every ordered
pair, even a pair across cell boundaries or outside the nominal saddle
support. Degenerate radial spacings are allowed by the finite inequalities.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open scoped Topology

def fullGram {N : ℕ} (w : Point N) (R : ℝ) : ℝ :=
  (∑i,∑j,probe R |rpart w i-rpart w j|)/((N:ℝ)*sqrt N)

def histSquare {N M : ℕ} (tag : Fin N→Option (Fin M)) (δ T : ℝ) : ℝ :=
  ∑j,binMass tag j^2/(δ+T/sqrt N)

private theorem raw_normal {n d δ T m x : ℝ} (hn : 0<n) (hd : 0<d)
    (sq : d^2=n) (hp : 0<δ) (ht : 0<T) :
    (m^2/(d*δ+T)*x)/(n*d)=(m/n)^2/(δ+T/d)*x := by
  have a : 0<d*δ+T := by positivity
  have b : 0<δ+T/d := by positivity
  rw [←sq]; field_simp [hd.ne',a.ne',b.ne'] <;> ring

private theorem raw_cell {N M : ℕ} (hn : 0<N) (w : Point N)
    (tag : Fin N→Option (Fin M)) (u : Fin M→ℝ) {δ : ℝ}
    (cell : ∀j,∀i∈binFiber tag (some j),position w i∈Icc (u j) (u j+δ))
    (j : Fin M) (i : Fin N) (hi : i∈binFiber tag (some j)) :
    -rpart w i∈Icc (sqrt N*u j) (sqrt N*u j+sqrt N*δ) := by
  rw [←physical_scale hn w i]
  rcases cell j i hi with ⟨l,r⟩
  refine ⟨mul_le_mul_of_nonneg_left l (sqrt_nonneg _),?_⟩
  simpa only [mul_add] using mul_le_mul_of_nonneg_left r (sqrt_nonneg _)

theorem hist_probe_ref {N M : ℕ} (hn : 0<N) (w : Point N)
    (tag : Fin N→Option (Fin M)) (u : Fin M→ℝ) {δ T R : ℝ}
    (hd : 0<δ) (rp : 0<R) (rt : R≤T)
    (cell : ∀j,∀i∈binFiber tag (some j),position w i∈Icc (u j) (u j+δ)) :
    histSquare tag δ T * probeMoment R ≤ fullGram w R := by
  let x := fun i:Fin N=> -rpart w i
  let C := fun j=>cellRef (binFiber tag (some j)) (sqrt N*δ) T
  have n : 0<(N:ℝ) := by exact_mod_cast hn
  have d := sqrt_pos.mpr n
  have one (j:Fin M) := probe_ref (binFiber tag (some j)) x
    (mul_nonneg d.le hd.le) rp rt (raw_cell hn w tag u cell j)
  have drop := drop_cross_bins tag (fun i j => probe R |x i-x j|)
    (fun i j=>probe_nonneg rp.le (abs_nonneg _))
  have z := (sum_le_sum (s:=univ) (fun j _=>one j)).trans drop
  have norm (j:Fin M) : (C j*probeMoment R)/((N:ℝ)*sqrt N)=
      binMass tag j^2/(δ+T/sqrt N)*probeMoment R :=
    raw_normal n d (sq_sqrt n.le) hd (rp.trans_le rt)
  unfold histSquare
  rw [sum_mul]; simp_rw [←norm,←sum_div]
  unfold fullGram
  apply (div_le_div_of_nonneg_right z (mul_nonneg n.le d.le)).trans_eq
  congr 1
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  dsimp [x]; rw [neg_sub_neg,abs_sub_comm]

/-- At fixed angular marks, the entire untagged Gram excess is paid by
the original potential, while the density reference keeps its sharp mass. -/
theorem physical_binned_gram {N M k : ℕ} {p:Region} {η:ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hk : 0<k) (hn : 0<N)
    {w : Point N} (S : Baryonic.State p (levelTime k hk) η w)
    (tag : Fin N→Option (Fin M)) (u z : Fin M→ℝ) (v : Fin N→ℝ)
    {δ T R : ℝ} (hd : 0<δ) (ht : 1≤T) (rp : 0<R) (rt : R≤T)
    (hv : ∀i,volt (sortedD p η) (v i)) (hz : ∀j,volt (sortedD p η) (z j))
    (cell : ∀j,∀i∈binFiber tag (some j),position w i∈Icc (u j) (u j+δ))
    (freeze : ∀j,∀i∈binFiber tag (some j),v i=z j) :
    (k:ℝ)*(∑i,position w i*v i)/(N:ℝ)+
      (∑j,binMass tag j^2/(δ+T/sqrt N)*(P (sortedD p η) (z j)-err T))+
      gramRate p R*(fullGram w R-histSquare tag δ T*probeMoment R) ≤
      vacuumValue k p η w := by
  let n:ℝ := N; let d := sqrt N; let c := gramRate p R; let D := sortedD p η
  let x := fun i : Fin N => -rpart w i
  let B := fun i j => probe R |rpart w i-rpart w j|
  let K := fun i j => V p |rpart w i-rpart w j| (η-(v i+v j)/2)
  let F := fun i j => K i j-c*B i j
  let A := fun j => cellRef (binFiber tag (some j)) (d*δ) T
  let G := fun j => A j*(P D (z j)-err T-c*probeMoment R)
  have nn : 0<n := by change 0<(N:ℝ); exact_mod_cast hn
  have dp : 0<d := sqrt_pos.mpr nn
  have dn : 0<n*d := mul_pos nn dp
  have non (i j:Fin N) : 0≤F i j := by
    have ai := (sorted_volt p η _).1 (hv i)
    have aj := (sorted_volt p η _).1 (hv j)
    exact sub_nonneg.mpr (closed_probe_dominated ha hb
      (show η-(v i+v j)/2∈Icc (lower p) (upper p) from
        ⟨by linarith [ai.1,aj.1],by linarith [ai.2,aj.2]⟩) rp.le (abs_nonneg _))
  have per (j:Fin M) : G j ≤ ∑i∈binFiber tag (some j),∑l∈binFiber tag (some j),F i l := by
    let J := binFiber tag (some j)
    let a := η-z j
    have old := closed_residual_cell ha hb J x (mul_nonneg dp.le hd.le) rp rt ht
      ((sorted_volt p η _).1 (hz j)) (raw_cell hn w tag u cell j)
    rw [mass_physical] at old
    have sub : (∑i∈J,∑l∈J,F i l)=(∑i∈J,∑l∈J,V p |x i-x l| a)-c*probeSum J x R := by
      unfold probeSum
      rw [mul_sum,←sum_sub_distrib]
      apply sum_congr rfl; intro i hi
      rw [mul_sum,←sum_sub_distrib]
      apply sum_congr rfl; intro l hl
      dsimp [F,K,B,x,a]
      rw [freeze j i hi,freeze j l hl,neg_sub_neg,abs_sub_comm (rpart w l),
        show (z j+z j)/2=z j by ring]
    change _≤∑i∈J,∑l∈J,F i l; rw [sub]
    change A j*(P D (z j)-err T)+c*(probeSum J x R-A j*probeMoment R)≤_ at old
    dsimp [G]
    linarith only [old]
  have total := (sum_le_sum (s:=univ) (fun j _=>per j)).trans (drop_cross_bins tag F non)
  have scaled := div_le_div_of_nonneg_right total dn.le
  have norm (j:Fin M) : G j/(n*d)=binMass tag j^2/(δ+T/d)*(P D (z j)-err T-c*probeMoment R) :=
    raw_normal nn dp (sq_sqrt nn.le) hd (rp.trans_le rt)
  rw [sum_div] at scaled
  simp_rw [norm] at scaled
  simp only [F,sum_sub_distrib,←mul_sum] at scaled
  have expand (j:Fin M) : binMass tag j^2/(δ+T/d)*(P D (z j)-err T-c*probeMoment R)=
      binMass tag j^2/(δ+T/d)*(P D (z j)-err T)-c*(binMass tag j^2/(δ+T/d))*probeMoment R := by ring
  simp_rw [expand] at scaled
  simp only [sum_sub_distrib,←sum_mul,←mul_sum,sub_div,mul_div_assoc] at scaled
  have test := true_test hk hn S v hv
  change (k:ℝ)*(∑i,position w i*v i)/n + (∑i,∑j,K i j)/(n*d)≤_ at test
  change _+_+c*((∑i,∑j,B i j)/(n*d)-(∑j,binMass tag j^2/(δ+T/d))*probeMoment R)≤_
  dsimp only [D,n,d] at *; linarith only [scaled,test]

/-- Large-scale bin occupancies have a uniform squared-density budget.
The proof uses the same genuine zero-voltage trial, at radius three,
not an assumption about the true microscopic collision distribution. -/
theorem unconditional_hist_budget {N M k : ℕ} {p:Region} {η:ℝ}
    (hk : 0<k) (hn : 0<N) (h : Independent.allowed p η)
    {w : Point N} (S : Baryonic.State p (levelTime k hk) η w)
    (tag : Fin N→Option (Fin M)) (u : Fin M→ℝ) {δ T : ℝ}
    (hd : 0<δ) (ht : 3≤T)
    (cell : ∀j,∀i∈binFiber tag (some j),position w i∈Icc (u j) (u j+δ)) :
    histSquare tag δ T ≤ vacuumValue k p η w / (2*V p 3 η) := by
  have hist := hist_probe_ref hn w tag u hd (R:=(3:ℝ)) (by norm_num) ht cell
  have z0 := true_test hk hn S (fun _=>0) (fun _=>by
    obtain ⟨a,_,c,_⟩:=sorted_pos h; exact ⟨neg_nonpos.mpr c.le,a.le⟩)
  simp only [mul_zero,sum_const_zero,zero_div,zero_add,add_zero,sub_zero] at z0
  have C : 0≤9/(2*V p 3 η) := by have v:=V_positive h 3; positivity
  have bound := sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>
    compact_probe h (abs_nonneg (rpart w i-rpart w j))))
  simp only [←mul_sum] at bound
  have scaled := div_le_div_of_nonneg_right bound
    (show 0≤(N:ℝ)*sqrt N by positivity)
  rw [mul_div_assoc] at scaled
  have pay := scaled.trans (mul_le_mul_of_nonneg_left z0 C)
  change histSquare tag δ T * ((3:ℝ)^3/3) ≤ _ at hist
  unfold fullGram at hist
  change _ ≤ 9/(2*V p 3 η)*vacuumValue k p η w at pay
  have fact : 9/(2*V p 3 η)*vacuumValue k p η w = 9*(vacuumValue k p η w/(2*V p 3 η)) := by ring
  rw [fact] at pay
  linarith only [hist,pay]
#print axioms physical_binned_gram
#print axioms unconditional_hist_budget
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
