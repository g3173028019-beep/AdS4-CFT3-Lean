import AdS4CFT3.TwistedGenusPowerTrace
/-! # High-odd-genus noncancellation for the whole Bethe sum
The exact spectral filter bounds the distance between nearby unsuppressed
full sums at fixed rank. Combined with the genuine k=1 black-hole saddle,
it proves an unconditional lower entropy density for suitable odd genera
at every sufficiently large rank. Genus may depend on rank, and this is
not the fixed-genus large-rank limit or an upper bound for other vacua. -/
noncomputable section
namespace AdS4CFT3.TwistedPowerTrace
open Complex Finset Filter
open scoped Topology
theorem block_log_rate {A:Type*}[Fintype A](w:A→ℂ)(s:A)(ws:w s≠0){a:ℝ}(ha:a<Real.log ‖w s‖):
    ∀ᶠ m:ℕ in atTop,∃j:ℕ,j≤Fintype.card A ∧ trace w (m+j)≠0 ∧ a<Real.log ‖trace w (m+j)‖/(m+j:ℕ):=by
  obtain ⟨c,cp,H⟩:=block_noncancellation w s ws
  have npos:=norm_pos_iff.mpr ws
  have ct:Tendsto (fun m:ℕ=>Real.log c/(m:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩:=eventually_atTop.mp (ct.eventually (eventually_gt_nhds (show a-Real.log ‖w s‖<0 by linarith)))
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop (0:ℕ)] with m hm mp
  obtain ⟨j,jd,lb⟩:=H m
  let q:=m+j
  have qp:0<(q:ℝ):=by exact_mod_cast (show 0<q by dsimp [q];omega)
  have hp:0<‖trace w q‖:=(mul_pos cp (pow_pos npos q)).trans_le lb
  have ll:=Real.log_le_log (mul_pos cp (pow_pos npos q)) lb
  rw [Real.log_mul cp.ne' (pow_ne_zero q npos.ne'),Real.log_pow] at ll
  have small:=hM q (hm.trans (Nat.le_add_right _ _))
  have hq:(a-Real.log ‖w s‖)*(q:ℝ)<Real.log c:=(lt_div_iff₀ qp).mp small
  refine ⟨j,jd,norm_pos_iff.mp hp,(lt_div_iff₀ qp).mpr ?_⟩
  change a*(q:ℝ)<Real.log ‖trace w q‖;linarith
end AdS4CFT3.TwistedPowerTrace
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Complex Finset Filter
open scoped Topology
def oddBethe (N k:ℕ)(hk:0<k)(m:ℕ):ℂ:=by
  letI:Fintype (ActiveOrbit N k):=@Fintype.ofFinite _ (active_finite hk)
  exact TwistedPowerTrace.trace (fun O:ActiveOrbit N k=>handleAt k (chosen O)) m
theorem oddBethe_one (N k:ℕ)(hk:0<k):oddBethe N k hk 1=orbitTotal N k hk:=by
  letI:Fintype (ActiveOrbit N k):=@Fintype.ofFinite _ (active_finite hk)
  simp [oddBethe,TwistedPowerTrace.trace,orbitTotal]
theorem oddBethe_real (N k:ℕ)(hk:0<k)(m:ℕ):starRingEnd ℂ (oddBethe N k hk m)=oddBethe N k hk m:=by
  letI:Fintype (ActiveOrbit N k):=@Fintype.ofFinite _ (active_finite hk)
  let p:ActiveOrbit N k≃ActiveOrbit N k:=Function.Involutive.toPerm _ (conjOrbit_involutive hk)
  unfold oddBethe TwistedPowerTrace.trace;rw [map_sum];simp_rw [map_pow,←conjOrbit_weight hk]
  exact Equiv.sum_comp p (fun q=>handleAt k (chosen q)^m)
theorem oddBethe_blocks {N k:ℕ}(hk:0<k){z:Point N}(h:z∈solutionSet N k)(w:handleAt k z≠0){a:ℝ}(ha:a<Real.log ‖handleAt k z‖):
    ∀ᶠ m:ℕ in atTop,∃j:ℕ,j≤Nat.card (ActiveOrbit N k) ∧ oddBethe N k hk (m+j)≠0 ∧
      a<Real.log ‖oddBethe N k hk (m+j)‖/(m+j:ℕ):=by
  letI:Fintype (ActiveOrbit N k):=@Fintype.ofFinite _ (active_finite hk)
  let s:=mkOrbit z h w
  have e:handleAt k (chosen s)=handleAt k z:=orbit_weight_mk z h w
  have T:=TwistedPowerTrace.block_log_rate (fun q=>handleAt k (chosen q)) s (e.symm ▸ w) (a:=a) (by simpa only [e] using ha)
  simpa only [Nat.card_eq_fintype_card,oddBethe] using T
namespace Chamber.Homotopy
open Real AdS4CFT3.TwistedContinuumCertificate
theorem full_high_genus_gravity (a:ℝ)(ha:a<4*Real.pi^2*rho0/3):
    ∀ᶠ N:ℕ in atTop,∀ᶠ m:ℕ in atTop,∃j:ℕ,j≤Nat.card (ActiveOrbit N 1) ∧ oddBethe N 1 (by decide) (m+j)≠0 ∧
      a<(Real.log ‖oddBethe N 1 (by decide) (m+j)‖/(m+j:ℕ))/scaleV N:=by
  filter_upwards [(genuine_handle_limit genuineVacuum genuineVacuum_state).eventually (eventually_gt_nhds ha),eventually_gt_atTop (0:ℕ)] with N ent hn
  have sc:0<scaleV N:=by
    unfold scaleV;have n:0<(N:ℝ):=by exact_mod_cast hn
    exact mul_pos n (Real.sqrt_pos.mpr n)
  have P:=hol_positive (genuineVacuum_state N)
  have w:handleAt 1 (hol (genuineVacuum N))≠0:=by intro e;rw [e] at P;simpa using P
  have h:=oddBethe_blocks (k:=1) (by decide) (endpoint_solution (genuineVacuum_state N)) w ((lt_div_iff₀ sc).mp ent)
  filter_upwards [h] with m ⟨j,hj,ne,hi⟩;exact ⟨j,hj,ne,(lt_div_iff₀ sc).mpr hi⟩
end Chamber.Homotopy
#print axioms oddBethe_blocks
#print axioms Chamber.Homotopy.full_high_genus_gravity
end AdS4CFT3.Twisted.AlgebraicBethe
