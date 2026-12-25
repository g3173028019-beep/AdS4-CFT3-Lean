import AdS4CFT3.TwistedABJMActualSplitPhysicalProfileGridUpper
import AdS4CFT3.TwistedABJMActualSplitPhysicalCoarseMeshExistence
import AdS4CFT3.TwistedABJMPhysicalRecoveryCellCounts
/-! # True original all-rank split saddle recovery upper limit

This is a direct microscopic-to-continuum upper limit, on the
actual unrestricted shifted active split saddle. Target probabilities
are the actual exact uncentered continuum profile cell masses;
integer counts and ordered guard meshes are constructed at each N.
The variable-mark periodic bound and true cubic kernel mass hold
for all saddle angular marks, and the original continuum profile
coarse upper comparison is uniform in those marks. Rounding,
diagonal and guard errors vanish at fixed cell discretization.
Then width and guard fraction vanish, giving the exact continuum
value as an upper asymptotic bound for the actual physical energy.
No matching lower conclusion or signed Bethe sum is presumed.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset MeasureTheory Filter
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges

def actualSplitPhysicalNormalizedEnergy{N k:ℕ}{A B d:ℝ}
    (hN:0<N)(S:ActualSplitControlledSaddle N k A B d):ℝ:=
  actualSplitPhysicalRenorm k A B d (actualSplitPhysicalRadialPoint hN S) S.δ/((N:ℝ)*Real.sqrt (N:ℝ))

theorem actual_split_physical_recovery_fixed_grid(k:ℕ)(hk:0<k)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi)
    {M:ℕ}(hm:0<M){γ:ℝ}(γ0:0<γ)(γ1:γ<1):
    let D:=actualSplitOrderedCharges θ
    let w:=actualSplitRawGridStep D (k:ℝ) M
    ∃C:ℝ,0≤C∧∀N:ℕ,(hN:0<N)→M≤N→
      ∀S:ActualSplitControlledSaddle N k (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) (actualSplitAngleCenter θ),
      actualSplitPhysicalNormalizedEnergy hN S≤
        Real.sqrt (2*(k:ℝ)*D.prod)/(3*Real.pi)+(k:ℝ)*w+
        (γ/(1-γ))*16*(∫t:ℝ,(actualSplitUncenteredRho D (k:ℝ) t)^2)+
        C/(N:ℝ)+8/Real.sqrt (N:ℝ)+8*Real.sqrt (N:ℝ)*Real.exp (-(γ*w)*Real.sqrt (N:ℝ)):=by
  dsimp only
  let D:=actualSplitOrderedCharges θ
  let w:=actualSplitRawGridStep D (k:ℝ) M
  let l:=actualSplitRawGridLeft D (k:ℝ)
  let u(c:Fin M):ℝ:=actualSplitRawGridBase D (k:ℝ) c
  let p(c:Fin M):ℝ:=actualSplitRawGridMass D (k:ℝ) c
  let len:ℝ:=(1-γ)*w
  let A:=actualSplitLowerAngle θ
  let B:=actualSplitUpperAngle θ
  let d:=actualSplitAngleCenter θ
  let c0:Fin M:=⟨0,hm⟩
  let C:ℝ:=∑c:Fin M,(32/len+(k:ℝ)*|u c|/2)*((M:ℝ)+1)
  have k0:0<(k:ℝ):=by exact_mod_cast hk
  obtain ⟨H,O,Sum⟩:=actual_split_ordered_charges θ P Bal
  have Par:=actual_split_centered_parameters θ P Bal
  have w0:0<w:=actual_split_raw_grid_step_pos H O k0 hm
  have len0:0<len:=mul_pos (sub_pos.mpr γ1) w0
  have p0(c:Fin M):0≤p c:=actual_split_raw_grid_mass_nonneg H k0 c
  have pMass:∑c:Fin M,p c=1:=actual_split_raw_grid_mass_total H O k0 hm
  have p1(c:Fin M):p c≤1:=by rw [←pMass];exact Finset.single_le_sum (fun i _=>p0 i) (mem_univ c)
  refine ⟨C,Finset.sum_nonneg fun c _=>by positivity,?_⟩
  intro N hN HN S
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  let m(c:Fin M):ℕ:=physicalRecoveryCount p c0 N c
  have m0(c:Fin M):0<m c:=physical_recovery_count_positive p c0 N c
  have mSum:∑c:Fin M,m c=N:=physical_recovery_count_sum p p0 pMass c0 (by simpa using HN)
  obtain ⟨e,x,Ord,Mesh,Sep,Near⟩:=actual_split_physical_coarse_mesh_exists hN m m0 mSum l w γ w0 γ0 γ1
  let α(c:Fin M):ℝ:=actualSplitMarkedMean (fun i=>S.δ (e ⟨c,i⟩))
  let pN(c:Fin M):ℝ:=(m c:ℝ)/(N:ℝ)
  have OK(c:Fin M):α c∈actualSplitAllowedAngles A B:=
    actual_split_marked_mean_allowed (m0 c) (fun i=>S.δ (e ⟨c,i⟩)) (fun i=>actual_split_saddle_allowed S (e ⟨c,i⟩))
  have pNerr(c:Fin M):|pN c-p c|≤((M:ℝ)+1)/(N:ℝ):=by
    have E:pN c-p c=((m c:ℝ)-(N:ℝ)*p c)/(N:ℝ):=by unfold pN;field_simp [n0.ne']
    rw [E,abs_div,abs_of_pos n0]
    have J:=physical_recovery_count_error p p0 pMass c0 (N:=N) (show Fintype.card (Fin M)≤N by simpa using HN) c
    exact div_le_div_of_nonneg_right (by simpa only [Fintype.card_fin,m] using J) n0.le
  have pN0(c:Fin M):0≤pN c:=by unfold pN;positivity
  have pN1(c:Fin M):pN c≤1:=by
    have E:m c≤N:=mSum ▸ Finset.single_le_sum (s:=(univ:Finset (Fin M))) (fun j _=>Nat.zero_le (m j)) (mem_univ c)
    unfold pN
    rw [div_le_one n0]
    exact_mod_cast E
  have Upper:=actual_split_physical_coarse_recovery_upper hN hk m m0 e Par.1 Par.2 S x Ord
    (fun c=>Real.sqrt (N:ℝ)*u c) (fun _=>len) u (fun _=>len0) (G:=Real.sqrt (N:ℝ)*(γ*w))
      (η:=w) w0.le Mesh Sep Near
  change actualSplitPhysicalNormalizedEnergy hN S≤
    (∑c:Fin M,actualSplitPhysicalCoarseCellValue k A B d len (pN c) (u c) (α c))+
      8/Real.sqrt (N:ℝ)+8*Real.sqrt (N:ℝ)*Real.exp (-(Real.sqrt (N:ℝ)*(γ*w)))+(k:ℝ)*w/2 at Upper
  have R(c:Fin M):actualSplitPhysicalCoarseCellValue k A B d len (pN c) (u c) (α c)≤
      actualSplitPhysicalCoarseCellValue k A B d len (p c) (u c) (α c)+
        (32/len+(k:ℝ)*|u c|/2)*(((M:ℝ)+1)/(N:ℝ)):=
    (actual_split_physical_coarse_mark_mass_error k Par.1 Par.2 (OK c) len0
      (p0 c) (p1 c) (pN0 c) (pN1 c)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pNerr c) (by positivity)))
  have Q:=Finset.sum_le_sum (s:=(univ:Finset (Fin M))) (fun c _=>R c)
  have ErrSum:(∑c:Fin M,(32/len+(k:ℝ)*|u c|/2)*(((M:ℝ)+1)/(N:ℝ)))=C/(N:ℝ):=by
    unfold C
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [Finset.sum_add_distrib,ErrSum] at Q
  have Profile:=actual_split_physical_profile_grid_upper k hk θ P Bal hm α OK γ0.le γ1
  change _≤Real.sqrt (2*(k:ℝ)*D.prod)/(3*Real.pi)+(k:ℝ)*w/2+
    γ/(1-γ)*16*(∫t:ℝ,(actualSplitUncenteredRho D (k:ℝ) t)^2) at Profile
  change _≤Real.sqrt (2*(k:ℝ)*D.prod)/(3*Real.pi)+(k:ℝ)*w+
    γ/(1-γ)*16*(∫t:ℝ,(actualSplitUncenteredRho D (k:ℝ) t)^2)+
    C/(N:ℝ)+8/Real.sqrt (N:ℝ)+8*Real.sqrt (N:ℝ)*Real.exp (-(γ*w)*Real.sqrt (N:ℝ))
  rw [show -(γ*w)*Real.sqrt (N:ℝ)= -(Real.sqrt (N:ℝ)*(γ*w)) by ring]
  linarith

theorem actual_split_physical_original_energy_limsup(k:ℕ)(hk:0<k)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi):
    ∀q:ℝ,Real.sqrt (2*(k:ℝ)*(actualSplitOrderedCharges θ).prod)/(3*Real.pi)<q→
      ∀ᶠ n:ℕ in atTop,
        ∀S:ActualSplitControlledSaddle (n+1) k (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) (actualSplitAngleCenter θ),
        actualSplitPhysicalNormalizedEnergy (Nat.succ_pos n) S≤q:=by
  intro q Q
  let D:=actualSplitOrderedCharges θ
  let V:=Real.sqrt (2*(k:ℝ)*D.prod)/(3*Real.pi)
  let ε:=q-V
  let I:=∫t:ℝ,(actualSplitUncenteredRho D (k:ℝ) t)^2
  have e0:0<ε:=sub_pos.mpr Q
  have I0:0≤I:=integral_nonneg fun _=>sq_nonneg _
  have k0:0<(k:ℝ):=by exact_mod_cast hk
  have T:Tendsto (fun M:ℕ=>(k:ℝ)*actualSplitRawGridStep D (k:ℝ) M) atTop (𝓝 0):=by
    simpa using (actual_split_raw_grid_step_zero D (k:ℝ)).const_mul (k:ℝ)
  obtain ⟨M,M0,Mlt⟩:=((eventually_gt_atTop (0:ℕ)).and (T.eventually (Iio_mem_nhds (show 0<ε/4 by positivity)))).exists
  let γ:=ε/(ε+64*(I+1))
  have den0:0<ε+64*(I+1):=by positivity
  have γ0:0<γ:=div_pos e0 den0
  have γ1:γ<1:=(div_lt_one den0).mpr (by linarith)
  have Guard:γ/(1-γ)*16*I≤ε/4:=by
    have J:γ/(1-γ)=ε/(64*(I+1)):=by
      unfold γ
      field_simp [den0.ne',ne_of_gt (show 0<I+1 by linarith)] <;>ring
    rw [J]
    have H:0<I+1:=by linarith
    have F:I/(I+1)≤1:=(div_le_one H).mpr (by linarith)
    have W:=mul_le_mul_of_nonneg_left F (show 0≤ε/4 by positivity)
    convert W using 1 <;>field_simp [H.ne'] <;>ring
  obtain ⟨C,C0,Bound⟩:=actual_split_physical_recovery_fixed_grid k hk θ P Bal M0 γ0 γ1
  let w:=actualSplitRawGridStep D (k:ℝ) M
  have w0:0<w:=actual_split_raw_grid_step_pos (actual_split_ordered_charges θ P Bal).1
    (actual_split_ordered_charges θ P Bal).2.1 k0 M0
  have E1:Tendsto (fun n:ℕ=>C/((n+1:ℕ):ℝ)) atTop (𝓝 0):=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
  have E2:Tendsto (fun n:ℕ=>8/Real.sqrt ((n+1:ℕ):ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have E3:Tendsto (fun n:ℕ=>8*Real.sqrt ((n+1:ℕ):ℝ)*Real.exp (-(γ*w)*Real.sqrt ((n+1:ℕ):ℝ))) atTop (𝓝 0):=
    (actual_split_physical_recovery_guard_decay (mul_pos γ0 w0)).comp (tendsto_add_atTop_nat 1)
  have E4:Tendsto (fun n:ℕ=>C/((n+1:ℕ):ℝ)+8/Real.sqrt ((n+1:ℕ):ℝ)+
      8*Real.sqrt ((n+1:ℕ):ℝ)*Real.exp (-(γ*w)*Real.sqrt ((n+1:ℕ):ℝ))) atTop (𝓝 0):=by
    simpa using (E1.add E2).add E3
  filter_upwards [eventually_ge_atTop M,E4.eventually (Iio_mem_nhds (show 0<ε/2 by positivity))] with n nM E
  intro S
  have G:=Bound (n+1) (Nat.succ_pos n) (by omega) S
  change _≤V+(k:ℝ)*w+γ/(1-γ)*16*I+C/((n+1:ℕ):ℝ)+8/Real.sqrt ((n+1:ℕ):ℝ)+
      8*Real.sqrt ((n+1:ℕ):ℝ)*Real.exp (-(γ*w)*Real.sqrt ((n+1:ℕ):ℝ)) at G
  change (k:ℝ)*w<ε/4 at Mlt
  unfold ε at Mlt Guard E
  linarith

#print axioms actual_split_physical_original_energy_limsup
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
