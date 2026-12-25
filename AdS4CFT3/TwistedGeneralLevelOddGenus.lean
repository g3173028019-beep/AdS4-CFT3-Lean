import AdS4CFT3.TwistedGeneralLevelHandleLimit
import AdS4CFT3.TwistedHighGenusEntropy
import AdS4CFT3.TwistedUniversal
import AdS4CFT3.MagneticMatching
/-! # Odd-genus center sector and independent classical black-hole area
The k center copies of the selected solution are genuinely inequivalent
regular Bethe orbits. Their exact partial sum is positive, and its
logarithm approaches the classical universal-twist entropy at every fixed
odd genus. Other orbits may still alter the full sum. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter Finset AdS4CFT3.TwistedContinuumCertificate
open scoped Topology

def levelHolonomy (K:ℕ)(kp:0<K)(N:ℕ):Point N:=
  hol (shiftPoint (levelShift K) (genuineLevelVacuum K kp N))
def levelCenterHolonomy (K:ℕ)(kp:0<K)(N:ℕ)(ζ:rootsOfUnity K ℂ):Point N:=
  centerRotate (ζ.val:ℂ) (levelHolonomy K kp N)

theorem levelCenter_solution (K:ℕ)(kp:0<K)(N:ℕ)(ζ:rootsOfUnity K ℂ):
    levelCenterHolonomy K kp N ζ∈solutionSet N K:=
  rotate_solution (level_solution kp (genuineLevelVacuum_state K kp N)) (Units.ne_zero ζ.val)
    (congrArg (fun u:ℂˣ=>(u:ℂ)) ζ.property)

theorem levelCenter_weight (K:ℕ)(kp:0<K)(N:ℕ)(ζ:rootsOfUnity K ℂ):
    handleAt K (levelCenterHolonomy K kp N ζ)=handleAt K (levelHolonomy K kp N):=by
  have pow:(ζ.val:ℂ)^K=1:=congrArg (fun u:ℂˣ=>(u:ℂ)) ζ.property
  exact handle_rotate _ (Units.ne_zero ζ.val) (by rw [Nat.mul_comm 2 K,pow_mul,pow,one_pow])

theorem levelCenter_distinct (K:ℕ)(kp:0<K)(N:ℕ)(np:0<N)(a b:rootsOfUnity K ℂ)(g q:Weyl N)
    (eq:act g (levelCenterHolonomy K kp N a)=act q (levelCenterHolonomy K kp N b)):a=b:=by
  apply Subtype.ext;apply Units.ext
  exact distinct_rotations (level_shift_sum_nonzero np (genuineLevelVacuum_state K kp N)) eq

theorem levelHolonomy_positive (K:ℕ)(kp:0<K)(N:ℕ):0<(handleAt K (levelHolonomy K kp N)).re:=
  level_positive kp (genuineLevelVacuum_state K kp N)

def centerOddGenus (K:ℕ)(kp:0<K)(N m:ℕ):ℂ:=by
  letI:NeZero K:=⟨kp.ne'⟩
  letI:Fintype (rootsOfUnity K ℂ):=Fintype.ofFinite _
  exact ∑ζ:rootsOfUnity K ℂ,handleAt K (levelCenterHolonomy K kp N ζ)^m

theorem centerOddGenus_exact (K:ℕ)(kp:0<K)(N m:ℕ):
    centerOddGenus K kp N m=(K:ℂ)*handleAt K (levelHolonomy K kp N)^m:=by
  letI:NeZero K:=⟨kp.ne'⟩
  letI:Fintype (rootsOfUnity K ℂ):=Fintype.ofFinite _
  unfold centerOddGenus
  simp_rw [levelCenter_weight K kp N]
  rw [sum_const,nsmul_eq_mul,Finset.card_univ,←Nat.card_eq_fintype_card,Complex.card_rootsOfUnity]

theorem centerOddGenus_round (K:ℕ)(kp:0<K)(m:ℕ):
    Tendsto (fun N:ℕ=>Real.log ‖centerOddGenus K kp N m‖/
      (-Real.log (QuantumGas.reducedPartition K N))) atTop (𝓝 (2*(m:ℝ))) := by
  have kr:0<(K:ℝ):=by exact_mod_cast kp
  have r:=genuine_level_handle_round_ratio K kp
  have F:Tendsto (fun N:ℕ=> -Real.log (QuantumGas.reducedPartition K N)/((N:ℝ)*Real.sqrt N)) atTop (𝓝 (Real.pi/3*Real.sqrt (2*(K:ℝ)))):=by simpa using QuantumGas.reduced_partition_large_N (k:=K) kp
  have d:Tendsto (fun N:ℕ=>Real.log K/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have z:=d.div F (by positivity)
  simp only [zero_div] at z
  have z0:Tendsto (fun N:ℕ=>Real.log K/(-Real.log (QuantumGas.reducedPartition K N))) atTop (𝓝 0):=by
    apply z.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
    exact div_div_div_cancel_right₀ (by positivity : (N:ℝ)*Real.sqrt N≠0) _ _
  have h:=z0.add (r.const_mul (m:ℝ));rw [zero_add,mul_comm (m:ℝ)] at h
  apply h.congr;intro N
  have nz:handleAt K (levelHolonomy K kp N)≠0:=by
    intro e;have p:=levelHolonomy_positive K kp N;rw [e] at p;simpa using p
  rw [centerOddGenus_exact,norm_mul,Complex.norm_natCast,norm_pow,Real.log_mul kr.ne' (pow_ne_zero m (norm_ne_zero_iff.mpr nz)),Real.log_pow]
  simp only [←mul_div_assoc,←add_div]
  rfl


open AdS4CFT3.Gravity

def bulkOddArea (m:ℕ)(ell R:ℝ)(K:ℕ):ℝ:=
  (4*Real.pi*((2*m+1:ℕ):ℝ)-4*Real.pi)*((R/2)/Real.sqrt 2)^2/(4*reducedNewton ell R K)

theorem bulkOddArea_flux {K N m:ℕ}(kp:0<K){R ell:ℝ}(rp:0<R)(ep:0<ell)
    (flux:(6/R)*(R^7*unitLensVolume K)=(2*Real.pi*ell)^6*N):
    bulkOddArea m ell R K=2*(m:ℝ)*(Real.pi/3*Real.sqrt (2*(K:ℝ)))*((N:ℝ)*Real.sqrt N):=by
  have h:=m2_classical_coefficient kp rp ep flux
  have hs:Real.sqrt (2*(K:ℝ)*(N:ℝ)^3)=Real.sqrt (2*(K:ℝ))*(N:ℝ)*Real.sqrt N:=by
    rw [Real.sqrt_mul (by positivity : 0≤2*(K:ℝ)),show (N:ℝ)^3=(N:ℝ)^2*N by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
    ring
  change Real.pi*(R/2)^2/(2*reducedNewton ell R K)=(Real.pi/3)*Real.sqrt (2*(K:ℝ)*(N:ℝ)^3) at h
  rw [hs] at h
  unfold bulkOddArea
  have f:=AdS4CFT3.Twisted.universal_horizon_entropy (2*m+1) (R/2) (reducedNewton ell R K)
  have eq:bulkOddArea m ell R K=(((2*m+1:ℕ):ℝ)-1)*(Real.pi*(R/2)^2/(2*reducedNewton ell R K)):=by
    unfold bulkOddArea;convert f using 1 <;>ring
  change _=_
  rw [← show bulkOddArea m ell R K=(4*Real.pi*((2*m+1:ℕ):ℝ)-4*Real.pi)*((R/2)/Real.sqrt 2)^2/(4*reducedNewton ell R K) by rfl,eq,h]
  push_cast;ring

theorem centerOddGenus_bulk_ratio (K:ℕ)(kp:0<K)(m:ℕ)(mp:0<m)
    (ell R:ℕ→ℝ)(phys:∀N,0<N→0<R N ∧ 0<ell N ∧
      (6/R N)*(R N^7*unitLensVolume K)=(2*Real.pi*ell N)^6*N):
    Tendsto (fun N:ℕ=>Real.log ‖centerOddGenus K kp N m‖/bulkOddArea m (ell N) (R N) K)
      atTop (𝓝 1):=by
  let c:=Real.pi/3*Real.sqrt (2*(K:ℝ))
  have cp:0<c:=by dsimp [c];positivity
  have mpos:0<(m:ℝ):=by exact_mod_cast mp
  have F:Tendsto (fun N:ℕ=> -Real.log (QuantumGas.reducedPartition K N)/((N:ℝ)*Real.sqrt N)) atTop (𝓝 c):=by simpa [c] using QuantumGas.reduced_partition_large_N (k:=K) kp
  have h:=(centerOddGenus_round K kp m).mul F
  have need:Tendsto (fun N:ℕ=>Real.log ‖centerOddGenus K kp N m‖/((N:ℝ)*Real.sqrt N)) atTop (𝓝 (2*(m:ℝ)*c)):=by
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ),F.eventually (eventually_gt_nhds cp)] with N np fp
    have pn:0<(N:ℝ)*Real.sqrt N:=by positivity
    have fn:-Real.log (QuantumGas.reducedPartition K N)≠0:=(div_pos_iff.1 fp).resolve_right (fun h=>not_lt_of_ge pn.le h.2) |>.1.ne'
    field_simp [neg_ne_zero.mp fn]
  have t:=need.div_const (2*(m:ℝ)*c)
  rw [div_self (by positivity)] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N np
  obtain ⟨rp,ep,flux⟩:=phys N np
  rw [bulkOddArea_flux kp rp ep flux];dsimp [c];ring

#print axioms centerOddGenus_exact
#print axioms centerOddGenus_round
#print axioms centerOddGenus_bulk_ratio
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
