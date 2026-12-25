import AdS4CFT3.TwistedFlavorTaggedDual
/-! # Macroscopic partition with gain-safe trial tags -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Set Filter MeasureTheory
def base {M:ℕ}(a d:ℝ)(i:Fin M):ℝ:=a+(i:ℝ)*d
def index {M:ℕ}(a:ℝ){d:ℝ}(hd:0<d)(t:ℝ):Option (Fin M):=
  if h:t∈Ico a (a+(M:ℝ)*d) then
    some ⟨⌊(t-a)/d⌋₊,(Nat.floor_lt (div_nonneg (sub_nonneg.mpr h.1) hd.le)).mpr ((div_lt_iff₀ hd).mpr (by linarith [h.2]))⟩
  else none
theorem idx_inside {M:ℕ}{a d t:ℝ}{i:Fin M}(hd:0<d)(h:index a hd t=some i):t∈Ico (base a d i) (base a d i+d):=by
  unfold index at h;split at h
  · rename_i ht;cases h
    have p:0≤(t-a)/d:=div_nonneg (sub_nonneg.mpr ht.1) hd.le
    have l:=(le_div_iff₀ hd).mp (Nat.floor_le p)
    have r:=(div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((t-a)/d))
    unfold base;dsimp;constructor <;>linarith
  · contradiction
theorem idx_outside {M:ℕ}{a d t:ℝ}(hd:0<d)(h:index (M:=M) a hd t=none):t<a ∨ a+(M:ℝ)*d≤t:=by
  unfold index at h;split at h
  · contradiction
  · rename_i z;by_cases b:t<a;exact Or.inl b;exact Or.inr (le_of_not_gt (fun r=>z ⟨le_of_not_gt b,r⟩))
theorem separated {M:ℕ}(a:ℝ){d:ℝ}(hd:0<d):Pairwise (fun i j:Fin M=>Disjoint (Ico (base a d i) (base a d i+d)) (Ico (base a d j) (base a d j+d))):=by
  have dis(i j:Fin M)(lt:i<j):Disjoint (Ico (base a d i) (base a d i+d)) (Ico (base a d j) (base a d j+d)):=by
    have ij:(i:ℝ)+1≤(j:ℝ):=by exact_mod_cast (Nat.succ_le_of_lt (show i.val<j.val from lt))
    apply disjoint_left.mpr;intro x hx hy;have h:=mul_le_mul_of_nonneg_right ij hd.le
    have l:=hx.2;have r:=hy.1;unfold base at l r;linarith
  intro i j ne;rcases lt_or_gt_of_ne ne with h|h
  · exact dis i j h
  · exact (dis j i h).symm
def start (D:Charges)(k:ℝ):ℝ:=tA D (price D)/Real.sqrt k-1
def stop (D:Charges)(k:ℝ):ℝ:=tD D (price D)/Real.sqrt k+1
def step (D:Charges)(k:ℝ)(M:ℕ):ℝ:=(stop D k-start D k)/(M:ℝ)
theorem start_lt_stop {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k):start D k<stop D k:=by
  obtain ⟨ab,bc,cd⟩:=chamber_order H ho (price_pos H)
  unfold start stop;linarith [div_le_div_of_nonneg_right ((ab.trans bc.le).trans cd) (Real.sqrt_nonneg k)]
theorem step_pos {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k){M:ℕ}(hm:0<M):0<step D k M:=
  div_pos (sub_pos.mpr (start_lt_stop H ho hk)) (by exact_mod_cast hm)
theorem step_end {D:Charges}{k:ℝ}{M:ℕ}(hm:0<M):start D k+(M:ℝ)*step D k M=stop D k:=by
  have m:(M:ℝ)≠0:=by exact_mod_cast hm.ne'
  unfold step;field_simp;ring
theorem step_zero (D:Charges)(k:ℝ):Tendsto (step D k) atTop (nhds 0):=by
  change Tendsto (fun n:ℕ=>(stop D k-start D k)/(n:ℝ)) atTop (nhds 0)
  exact tendsto_const_div_atTop_nhds_zero_nat _
theorem outside_zero {D:Charges}(H:D.positive)(ho:D.ordered){k t:ℝ}(hk:0<k)(z:t<start D k ∨ stop D k≤t):rhoLevel D k t=0:=by
  let d:=Real.sqrt k;let μ:=price D;have hd:0<d:=Real.sqrt_pos.mpr hk
  obtain ⟨ab,bc,cd⟩:=chamber_order H ho (price_pos H)
  change tA D μ≤tB D μ at ab
  change tB D μ<tC D μ at bc
  change tC D μ≤tD D μ at cd
  rcases z with z|z
  · have t':t<tA D μ/d:=by unfold start at z;change t<tA D μ/d-1 at z;linarith
    have j:d*t<tA D μ:=by simpa only [mul_comm] using (lt_div_iff₀ hd).mp t'
    change d*(site D μ (d*t)).r=0;simp [site,j]
  · have t':tD D μ/d≤t:=by unfold stop at z;change tD D μ/d+1≤t at z;linarith
    have j:tD D μ≤d*t:=by simpa only [mul_comm] using (div_le_iff₀ hd).mp t'
    change d*(site D μ (d*t)).r=0
    simp [site,not_lt.mpr (((ab.trans bc.le).trans cd).trans j),not_lt.mpr ((bc.le.trans cd).trans j),not_lt.mpr (cd.trans j),not_lt.mpr j]
#print axioms idx_inside
#print axioms outside_zero
end AdS4CFT3.Twisted.FlavorCertificate
