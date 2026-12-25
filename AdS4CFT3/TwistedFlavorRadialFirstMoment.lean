import AdS4CFT3.TwistedFlavorClippedDualVoltage
/-!
# Unconditional first-moment convergence of the physical radial colors

Use a clipped dual probe while retaining the true positions in the
finite Chern--Simons action. The extra signed linear work on every
exterior eigenvalue dominates an absolute distance to a fixed
macroscopic box. Since the genuine vacuum attains the sharp dual
value in the limit, the total exterior first-moment defect vanishes.
This upgrades the existing weak law to all globally Lipschitz tests.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set Finset Filter MeasureTheory FlavorCertificate Independent Baryonic Chamber Chamber.Homotopy
open AdS4CFT3.Twisted
open scoped Topology

theorem finite_exterior_work {n M k:ℕ} (hk:0<k) (hm:0<M) (hn:0<n) {p:Region} {η:ℝ}
    (h:Independent.allowed p η) {w:Point n} (S:State p (levelTime k hk) η w) {T:ℝ} (ht:1≤T) :
    let D:=sortedD p η;let δ:=step D k M
    2*μk D k/3+(k:ℝ)*min D.a D.c*overshoot D k (position w)≤vacuumValue k p η w+
      (k:ℝ)*δ*max D.c D.a+(T/Real.sqrt n)/δ*(μk D k/3)+(M:ℝ)*(err T/δ) := by
  intro D δ
  have H:D.positive:=sorted_pos h;have ord:D.ordered:=sorted_order p η
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  have dp:0<δ:=step_pos H ord kp hm
  let x:=position w;let a:=start D k;let R:=chartRadius D k
  let y:=fun i=>chartClamp R (x i);let u:=base (M:=M) a δ
  let q:=fun i:Fin n=>index (M:=M) a dp (x i)
  obtain ⟨c,C,Bg⟩:=dual_tags H ord kp dp u (FlavorCertificate.separated a dp)
  let v:=frozen D k y q c;let z:=fun j=>phaseLevel D k (c j)
  have cell(j:Fin M)(i:Fin n)(hi:i∈binFiber q (some j)):x i∈Ico (u j) (u j+δ):=
    idx_inside dp ((mem_filter.mp hi).2)
  have inside(j:Fin M)(i:Fin n)(hi:i∈binFiber q (some j)):x i∈Icc (-R) R:=by
    have eq:index (M:=M) a dp (x i)=some j:=(mem_filter.mp hi).2
    have mem:x i∈Ico a (a+M*δ):=by
      unfold index at eq;split at eq <;>first | assumption | contradiction
    change x i∈Ico (start D k) (start D k+(M:ℝ)*step D k M) at mem
    rw [step_end hm] at mem
    obtain ⟨l,r⟩:=clipping_extremes D (k:ℝ)
    exact ⟨l.le.trans mem.1,mem.2.le.trans r.le⟩
  have near(j:Fin M)(i:Fin n)(hi:i∈binFiber q (some j)):|c j-y i|≤δ:=by
    rw [show y i=x i from chart_clamp_id (inside j i hi)]
    apply abs_le.mpr;constructor <;>linarith [(cell j i hi).1,(cell j i hi).2,(C j).1,(C j).2]
  have out(i:Fin n)(hi:i∈binFiber q none):rhoLevel D k (y i)=0:=by
    apply clip_outside_support H ord kp
    have e:=idx_outside (M:=M) (a:=a) (t:=x i) dp ((mem_filter.mp hi).2)
    change x i<start D k ∨ start D k+(M:ℝ)*step D k M≤x i at e
    simpa only [step_end hm] using e
  have de:δ≤δ+T/Real.sqrt n:=le_add_of_nonneg_right (div_nonneg (by linarith) (Real.sqrt_nonneg _))
  have er:0≤err T:=by unfold err;positivity [Vbound_nonneg]
  let cs:=fun z':Fin n→ℝ=>(k:ℝ)*(∑i,z' i*v i)/(n:ℝ)
  let Q:=∑j,binMass q j^2/(δ+T/Real.sqrt n)*(P D (z j)-err T)
  have dual:=sampled_lower H ord kp hn dp de er y q c near out Bg
  change μk D k-(k:ℝ)*δ*max D.c D.a-(δ+T/Real.sqrt n)/δ*(μk D k/3)-
       (M:ℝ)*(err T/δ)≤cs y+Q at dual
  have phys:=binned_test hk hn S q u z v dp ht (frozen_volt H kp y q c)
    (fun j=>(level_point H kp _).angle) (fun j i hi=>⟨(cell j i hi).1,(cell j i hi).2.le⟩)
    (fun j _ hi=>frozen_in D k y q c hi)
  change cs x+Q≤vacuumValue k p η w at phys
  have gain: (k:ℝ)*min D.a D.c*overshoot D k x+cs y≤cs x:=
    frozen_clipping_gain H ord kp x q c inside
  have split:(δ+T/Real.sqrt n)/δ*(μk D k/3)=μk D k/3+(T/Real.sqrt n)/δ*(μk D k/3):=by
    rw [add_div,div_self dp.ne'];ring
  rw [split] at dual
  change 2*μk D k/3+(k:ℝ)*min D.a D.c*overshoot D k x≤_
  linarith only [dual,phys,gain]

/-- The scale here is N; coordinates were already divided by √N.
No first moment, spacing, minimum angular split, or regularity of the
test on the far tails is assumed. -/
theorem genuine_overshoot_vanish {k:ℕ} (hk:0<k) {p:Region} {η:ℝ} (h:Independent.allowed p η)
    (w:∀n,Point n) (S:∀n,State p (levelTime k hk) η (w n)) :
    Tendsto (fun n=>overshoot (sortedD p η) k (position (w n))) atTop (𝓝 0) := by
  let D:=sortedD p η;let U:=fun n=>overshoot D k (position (w n))
  let coeff:ℝ:=(k:ℝ)*min D.a D.c
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  have H:D.positive:=sorted_pos h;have cp:0<coeff:=mul_pos kp (lt_min H.1 H.2.2.1)
  have un(n:ℕ):0≤U n:=div_nonneg (sum_nonneg (fun i _=>abs_nonneg _)) (Nat.cast_nonneg _)
  apply Metric.tendsto_nhds.mpr;intro ε ep
  let e:=coeff*ε/5;have hp:0<e:=by dsimp [e];positivity
  have ml:Tendsto (fun M:ℕ=>(k:ℝ)*step D k M*max D.c D.a) atTop (𝓝 0):=by
    simpa using ((step_zero D k).const_mul (k:ℝ)).mul_const (max D.c D.a)
  obtain ⟨M,mp,ma⟩:=((eventually_gt_atTop (0:ℕ)).and (ml.eventually_lt_const hp)).exists
  let δ:=step D k M
  have tl:Tendsto (fun T:ℝ=>(M:ℝ)*(err T/δ)) atTop (𝓝 0):=by
    simpa using (err_tends.div_const δ).const_mul (M:ℝ)
  obtain ⟨T,tp,ta⟩:=((eventually_ge_atTop (1:ℝ)).and (tl.eventually_lt_const hp)).exists
  have sn:Tendsto (fun n:ℕ=>Real.sqrt n) atTop atTop:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have nl:Tendsto (fun n:ℕ=>(T/Real.sqrt n)/δ*(μk D k/3)) atTop (𝓝 0):=by
    simpa using (((tendsto_const_nhds (x:=T)).div_atTop sn).div_const δ).mul_const (μk D k/3)
  filter_upwards [eventually_gt_atTop (0:ℕ),nl.eventually_lt_const hp,genuine_limsup hk h hp] with n hn ns cap
  have B:=finite_exterior_work hk mp hn h (S n) tp
  change 2*μk D k/3+coeff*U n≤vacuumValue k p η (w n)+(k:ℝ)*δ*max D.c D.a+
      (T/Real.sqrt n)/δ*(μk D k/3)+(M:ℝ)*(err T/δ) at B
  have cap':vacuumValue k p η (w n)≤2*μk D k/3+e:=cap (w n) (S n)
  change (k:ℝ)*δ*max D.c D.a<e at ma
  have gap: coeff*U n < coeff*ε :=by calc
    _ < 5*e:=by linarith only [B,cap',ma,ns,ta,hp]
    _ = _:=by unfold e;ring
  change dist (U n) 0<ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (un n)]
  exact (mul_lt_mul_iff_right₀ cp).mp gap

#print axioms genuine_overshoot_vanish
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
