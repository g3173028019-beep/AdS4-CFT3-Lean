import AdS4CFT3.TwistedFlavorGlobalGram
/-! # The small-pair census from the true sorted four-channel saddle

A single finite-rank inequality is uniform in the microscopic distance
being resolved. The mesh and the stencil cutoff are arbitrary controls;
there is no lower bound on pair distances, no radial-spacing ansatz
and no local-density convergence hypothesis.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open scoped Topology

def gramSlack {N : ℕ} (k : ℕ) (p : Region) (η : ℝ) (w : Point N) (M : ℕ) (T : ℝ) : ℝ :=
  let D := sortedD p η; let δ := step D k M
  vacuumValue k p η w-2*μk D k/3+(k:ℝ)*δ*max D.c D.a+
    (T/sqrt N)/δ*(μk D k/3)+(M:ℝ)*(err T/δ)

def crowdMass {N : ℕ} (w : Point N) (r : ℝ) : ℝ :=
  (∑i,∑j,if |rpart w i-rpart w j|≤r then (1:ℝ) else 0)/((N:ℝ)*sqrt N)

/-- One bound holds *simultaneously* for all microscopic radii at each
physical state. The reference-density cap is rank independent when the
genuine on-shell potential is bounded. -/
theorem physical_gram_budget {N M k:ℕ} {p:Region} {η T R:ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hk : 0<k) (hm : 0<M) (hn : 0<N)
    (h : Independent.allowed p η) {w:Point N} (S : Baryonic.State p (levelTime k hk) η w)
    (ht : 3≤T) (rp : 0<R) (r1 : R≤1) :
    gramRate p 1*(fullGram w R-(vacuumValue k p η w/(2*V p 3 η))*probeMoment R)≤
      gramSlack k p η w M T := by
  let D:=sortedD p η; let δ:=step D k M; let a:=start D k
  have H:D.positive := sorted_pos h
  have ord := sorted_order p η
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have dp : 0<δ := step_pos H ord kp hm
  let x:=position w
  let u:=base (M:=M) a δ
  let q:=fun i=>index (M:=M) a dp (x i)
  obtain ⟨c,C,G⟩:=dual_tags H ord kp dp u (FlavorCertificate.separated a dp)
  let v:=frozen D k x q c; let z:=fun j=>phaseLevel D k (c j)
  have cell (j:Fin M) (i:Fin N) (hi:i∈binFiber q (some j)) : x i∈Ico (u j) (u j+δ) :=
    idx_inside dp ((mem_filter.mp hi).2)
  have closed (j:Fin M) (i:Fin N) (hi:i∈binFiber q (some j)) : x i∈Icc (u j) (u j+δ) :=
    ⟨(cell j i hi).1,(cell j i hi).2.le⟩
  have near (j:Fin M) (i:Fin N) (hi:i∈binFiber q (some j)) : |c j-x i|≤δ := by
    apply abs_le.mpr; constructor <;> linarith [(cell j i hi).1,(cell j i hi).2,(C j).1,(C j).2]
  have outside (i:Fin N) (hi:i∈binFiber q none) : rhoLevel D k (x i)=0 := by
    apply outside_zero H ord kp
    have e:=idx_outside (M:=M) (a:=a) (t:=x i) dp ((mem_filter.mp hi).2)
    change x i<start D k ∨ start D k+(M:ℝ)*step D k M≤x i at e
    simpa only [step_end hm] using e
  have tp : 0≤T := by linarith
  have er : 0≤err T := by unfold err; positivity [Vbound_nonneg]
  have sc := div_nonneg tp (sqrt_nonneg (N:ℝ))
  have A := sampled_lower H ord kp hn dp (le_add_of_nonneg_right sc) er x q c near outside G
  have B := physical_binned_gram (T:=T) ha hb hk hn S q u z v dp (by linarith) rp (by linarith)
    (frozen_volt H kp x q c) (fun j=>(level_point H kp _).angle) closed
    (fun j _ hi=>frozen_in D k x q c hi)
  have P0 := hist_probe_ref (T:=T) hn w q u dp rp (r1.trans (by linarith)) closed
  have K := unconditional_hist_budget hk hn h S q u dp ht closed
  have C0 := (gramRate_pos ha hb 1).le
  have rate : gramRate p 1 ≤ gramRate p R :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg r1)) (edge_floor_pos p ha hb).le
  have xfer := mul_le_mul_of_nonneg_right rate (sub_nonneg.mpr P0)
  have pm : 0≤probeMoment R := by unfold probeMoment; positivity
  have shift := mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_right K pm) (fullGram w R)) C0
  have id : (δ+T/sqrt N)/δ*(μk D k/3)=μk D k/3+(T/sqrt N)/δ*(μk D k/3) := by
    rw [add_div,div_self dp.ne'];ring
  rw [id] at A
  change μk D k-(k:ℝ)*δ*max D.c D.a-_-_≤(k:ℝ)*(∑i,x i*v i)/(N:ℝ)+
    ∑j,binMass q j^2/(δ+T/sqrt N)*(P D (z j)-err T) at A
  change _ ≤ vacuumValue k p η w-2*μk D k/3+(k:ℝ)*δ*max D.c D.a+_+_
  change _+_+gramRate p R*(fullGram w R-histSquare q δ T*probeMoment R)≤_ at B
  dsimp only [x] at A
  linarith only [shift,xfer,A,B]

theorem small_pair_probe {N : ℕ} (w : Point N) {r R : ℝ} (rp : 0<R) (rR : 2*r≤R) :
    R^2*crowdMass w r≤8*fullGram w R := by
  have b (s : ℝ) (hs : 0≤s) : R^2*(if s≤r then (1:ℝ) else 0)≤8*probe R s := by
    rw [probe_eval rp.le hs]
    split_ifs with h
    · rw [max_eq_left (by linarith : 0≤R-s)]
      have lo : 0≤R-2*s := by linarith
      nlinarith only [mul_nonneg lo (show 0≤3*R-2*s by linarith)]
    · simp; positivity
  have H := sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ)
    (fun j _=>b |rpart w i-rpart w j| (abs_nonneg _)))
  simp only [←mul_sum] at H
  have h := div_le_div_of_nonneg_right H (show 0≤(N:ℝ)*sqrt N by positivity)
  simpa only [mul_div_assoc,fullGram,crowdMass] using h

theorem physical_small_pair_budget {N M k : ℕ} {p:Region} {η T r : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hk : 0<k) (hm : 0<M) (hn : 0<N)
    (h : Independent.allowed p η) {w:Point N} (S : Baryonic.State p (levelTime k hk) η w)
    (ht : 3≤T) (rp : 0<r) (r1 : 2*r≤1) :
    crowdMass w r ≤ (16/3:ℝ)*(vacuumValue k p η w/(2*V p 3 η))*r+
      2*gramSlack k p η w M T/(gramRate p 1*r^2) := by
  have rr : 0<2*r := by linarith
  have a := physical_gram_budget ha hb hk hm hn h S ht rr r1
  have b := small_pair_probe w rr (le_refl (2*r))
  have f := gramRate_pos ha hb 1
  have d : 0<gramRate p 1*r^2 := mul_pos f (sq_pos_of_pos rp)
  unfold probeMoment at a
  have m := mul_le_mul_of_nonneg_left b f.le
  rw [←sub_le_iff_le_add',(le_div_iff₀ d)]
  nlinarith only [a,m]
#print axioms physical_gram_budget
#print axioms physical_small_pair_budget
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
