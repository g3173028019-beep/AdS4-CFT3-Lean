import AdS4CFT3.TwistedFlavorHandleResidualPressure
/-!
# Radial transport work plus a strict chemical pressure lower bound

The signed off-diagonal interaction can be spent on the CS work of
each true color. A quantitative two-doublet harmonic margin remains
after this payment. Accordingly the lower bound is a *sum*, not the
maximum of a force and a cloud estimate that used the same pair twice.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set Finset Filter MeasureTheory FlavorCertificate Independent Baryonic RadialBethe Chamber Chamber.Homotopy
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

theorem charge_work_row {n k:ℕ} (hk:0<k) {p:Region} {η:ℝ} {w:Point n}
    (S:State p (levelTime k hk) η w) (i:Fin n) :
    (k:ℝ)*|rpart w i|+residualPressure p*(∑j∈univ.erase i,Real.exp (-|rpart w j-rpart w i|))≤
      |diagForce p (2*apart w i)|+diskPressureRow p w i := by
  let g:=fun j=>signedDisk p (apart w i+apart w j) |rpart w i-rpart w j|
  let e:=fun j=>Real.exp (-|rpart w j-rpart w i|)
  have cap:=sum_le_sum (s:=univ.erase i) (fun j hj=>original_strict_force_pressure hk S (ne_of_mem_erase hj).symm)
  change (∑j∈univ.erase i,(|g j|+residualPressure p*e j))≤diskPressureRow p w i at cap
  rw [sum_add_distrib,←mul_sum] at cap
  have val:(k:ℝ)*rpart w i=diagForce p (2*apart w i)+diskForceRow p w i:=by rw [original_self_row hk S i];ring
  have tri: (k:ℝ)*|rpart w i|≤|diagForce p (2*apart w i)|+|diskForceRow p w i|:=by
    calc _=|(k:ℝ)*rpart w i|:=by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg k (α:=ℝ))]
         _≤_:=by rw [val];exact abs_add_le ..
  have ag:|diskForceRow p w i|≤∑j∈univ.erase i,|g j|:=abs_sum_le_sum_abs _ _
  change (k:ℝ)*|rpart w i|+residualPressure p*(∑j∈univ.erase i,e j)≤_
  linarith only [cap,tri,ag]

theorem charge_work_and_cloud {n k:ℕ} (hk:0<k) {p:Region} {η:ℝ} {w:Point n}
    (S:State p (levelTime k hk) η w) :
    (k:ℝ)*(∑i,|rpart w i|)+residualPressure p*(pairCloud (rpart w)-(n:ℝ))≤
      absoluteSelfForce p w+diskPairSum p w := by
  let e:=fun i j:Fin n=>Real.exp (-|rpart w j-rpart w i|)
  have off(i:Fin n):(∑j∈univ.erase i,e i j)+1=∑j,e i j:=by
    have a:=sum_erase_add univ (e i) (mem_univ i);simpa [e] using a
  have z:=congrArg (fun f:Fin n→ℝ=>∑i,f i) (funext off)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at z
  have e':pairCloud (rpart w)-(n:ℝ)=∑i,∑j∈univ.erase i,e i j:=by
    change (∑i,∑j,e i j)-n=_
    linarith only [z]
  rw [e'];have P:=sum_le_sum (s:=univ) (fun i _=>charge_work_row hk S i)
  simpa only [sum_add_distrib,←mul_sum,diskPressureRow,absoluteSelfForce,diskPairSum,e] using P

theorem bare_window_cloud {n:ℕ} (hn:0<n) (w:Point n) {R:ℝ} (rp:0≤R) :
    ((((insideChart w R).card:ℝ)/n)^2/(2*R+1/Real.sqrt n)-1/Real.sqrt n)≤
      (pairCloud (rpart w)-(n:ℝ))/sizeScale n := by
  let a:=Real.sqrt n
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have ap:0<a:=Real.sqrt_pos.mpr np
  have cap:=occupied_cloud (insideChart w R) (rpart w) (show 0≤2*R*a by positivity)
    (fun i hi=>inside_physical hn w R hi)
  have norm:=div_le_div_of_nonneg_right (sub_le_sub_right cap (n:ℝ)) (scale_pos hn).le
  apply le_trans (le_of_eq _) norm
  have sq:a^2=(n:ℝ):=Real.sq_sqrt np.le
  change (((insideChart w R).card:ℝ)/n)^2/(2*R+1/a)-1/a=
    (((insideChart w R).card:ℝ)^2/(2*R*a+1)-(n:ℝ))/((n:ℝ)*a)
  rw [←sq];simpa only [one_mul] using rescale_window (P:=1) (J:=((insideChart w R).card:ℝ)) rp ap

theorem radius_scale_work {n k:ℕ} (hn:0<n) (w:Point n) :
    (k:ℝ)*(∑i,|position w i|)/(n:ℝ)=(k:ℝ)*(∑i,|rpart w i|)/sizeScale n := by
  have e(i:Fin n):|position w i|=|rpart w i|/Real.sqrt n:=by
    unfold position;rw [abs_div,abs_neg,abs_of_nonneg (Real.sqrt_nonneg _)]
  simp only [e,←sum_div,sizeScale];ring

def workRate (p:Region) (η:ℝ) (k:ℕ) : ℝ :=
  (k:ℝ)*(∫t:ℝ,|t| * rhoLevel (sortedD p η) k t)+residualPressure p/(2*supportRadius p η k)

theorem genuine_work_pressure_lower {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) (w:∀n,Point n)
    (S:∀n,State p (levelTime k hk) η (w n)) {c:ℝ} (hc:c<workRate p η k) :
    ∀ᶠ n:ℕ in atTop,c<Real.log ‖physicalHandle k p η (w n)‖/sizeScale n := by
  let R:=supportRadius p η k;let C:=residualPressure p
  let X:=fun n:ℕ=>(∑i,|position (w n) i|)/(n:ℝ)
  let I:=fun n:ℕ=>((insideChart (w n) R).card:ℝ)/(n:ℝ)
  let G:=fun n:ℕ=>C*((I n)^2/(2*R+1/Real.sqrt n)-1/Real.sqrt n)
  let E:=fun n:ℕ=>(Real.log ‖physicalHandle k p η (w n)‖-
    (absoluteSelfForce p (w n)+diskPairSum p (w n)))/sizeScale n
  have rp:0<R:=chart_pos _ _;have cp:0<C:=residual_pressure_pos ha hb
  have xlim:Tendsto X atTop (𝓝 (∫t:ℝ,|t| * rhoLevel (sortedD p η) k t)):=genuine_absolute_first_moment hk h w S
  have ilim:Tendsto I atTop (𝓝 1):=in_fraction hk h w S
  have z:=const_root_decay 1
  have dl:=(tendsto_const_nhds (x:=2*R)).add z
  rw [add_zero] at dl
  have glim:Tendsto G atTop (𝓝 (C/(2*R))):=by
    have nz:(2*R:ℝ)≠0:=by positivity
    simpa [G,div_eq_mul_inv] using (((ilim.pow 2).div dl nz).sub z).const_mul C
  have elim:Tendsto E atTop (𝓝 0):=genuine_short_handle_law hk ha hb h w S
  have lim:=((xlim.const_mul (k:ℝ)).add glim).add elim
  rw [add_zero] at lim
  filter_upwards [lim.eventually_const_lt hc,eventually_gt_atTop (0:ℕ)] with n lo hn
  have F:=div_le_div_of_nonneg_right (charge_work_and_cloud hk (S n)) (scale_pos hn).le
  have W:=mul_le_mul_of_nonneg_left (bare_window_cloud hn (w n) rp.le) cp.le
  change G n≤C*((pairCloud (rpart (w n))-(n:ℝ))/sizeScale n) at W
  have unit:(k:ℝ)*X n=(k:ℝ)*(∑i,|rpart (w n) i|)/sizeScale n:=by dsimp only [X];rw [←mul_div_assoc];exact radius_scale_work hn _
  change (k:ℝ)*X n+G n+E n>c at lo
  rw [unit] at lo
  dsimp only [E] at lo
  change ((k:ℝ)*(∑i,|rpart (w n) i|)+C*(pairCloud (rpart (w n))-n))/sizeScale n≤_ at F
  rw [add_div,mul_div_assoc C] at F
  rw [sub_div] at lo
  linarith only [F,W,lo]

#print axioms genuine_work_pressure_lower
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
