import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHalfStripSpecialSeries
/-!
# Exact global spurious Darboux zero for both physical roots

The true special polynomial from the actual Frobenius recurrence
propagates uniquely as the globally linear axial solution. Both
original polar Robin source and value vanish because the actual
partner field is identically zero. Hence this is not evidence
of a physical gapped mode; one must divide the common frequency
factor or separately construct the normalized polar branch.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux

theorem incoming_special_series_values {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) (S:-(b K c:ℂ)∈incomingHalfStrip a) (x:ℂ):
    let s:=-(b K c:ℂ)
    frobField a K c s 1 x=1+specialTipSlope K c*x∧
      frobFirst a K c s 1 x=specialTipSlope K c:=by
  obtain ⟨Z,O,E⟩:=incoming_special_coefficients ha hot K0 Rt S
  dsimp only
  constructor
  · unfold frobField
    rw [tsum_eq_sum (s:=Finset.range 2)]
    · simp [Finset.sum_range_succ,frobTerm,Z,O]
    · intro n N
      have L:2≤n:=by simpa only [Finset.mem_range,not_lt] using N
      simp [frobTerm,E n L]
  · unfold frobFirst
    rw [tsum_eq_single 0]
    · simp [frobFirstTerm,O]
    · intro n N
      have L:2≤n+1:=by omega
      simp [frobFirstTerm,E (n+1) L]

def specialGlobalY (K c:ℝ) (u:ℝ):ℂ:=((K:ℂ)+(c:ℂ)*(u:ℂ))/((K:ℂ)+(c:ℂ))
def specialGlobalD (K c:ℝ) (_:ℝ):ℂ:=(c:ℂ)/((K:ℂ)+(c:ℂ))

lemma special_global_regular {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c):
    RegularEF a K c (-(b K c:ℂ)) (specialGlobalY K c) (specialGlobalD K c):=by
  have dn:((K:ℂ)+(c:ℂ))≠0:=by exact_mod_cast (denom_gap ha.le hot.le K0 Rt).ne'
  have Y:∀u:ℝ,HasDerivAt (specialGlobalY K c) (specialGlobalD K c u) u:=by
    intro u
    have X:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
    change HasDerivAt (fun x:ℝ=>((K:ℂ)+(c:ℂ)*(x:ℂ))/((K:ℂ)+(c:ℂ)))
      ((c:ℂ)/((K:ℂ)+(c:ℂ))) u
    simpa only [mul_one] using
      (((X.const_mul (c:ℂ)).const_add (K:ℂ)).div_const ((K:ℂ)+(c:ℂ)))
  refine ⟨fun u _=>(Y u).continuousAt.continuousWithinAt,continuousOn_const,?_⟩
  intro u U
  have D:=denom_positive ha.le hot.le K0 Rt ⟨U.1.le,U.2.le⟩
  have E:(V a K c u:ℂ)*(denom K c u:ℂ)=(K:ℂ)^2+(c:ℂ)*(fp a u:ℂ):=by
    exact_mod_cast ((eq_div_iff (D.1.trans_le D.2).ne').mp (axial_identity Rt (D.1.trans_le D.2).ne'))
  have B:(2:ℂ)*(c:ℂ)*(b K c:ℂ)=(K:ℂ)^2:=by exact_mod_cast b_identity (K:=K) (root_nonzero ha K0 Rt)
  refine ⟨0,Y u,hasDerivAt_const u _,?_⟩
  unfold specialGlobalY specialGlobalD
  unfold denom at E
  push_cast at E
  field_simp [dn]
  linear_combination (norm:=ring) -E+B

theorem incoming_global_special_exact {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) (S:-(b K c:ℂ)∈incomingOpenHalfStrip a):
    let s:=-(b K c:ℂ)
    EqOn (incomingGlobalY a K c ha.le hot s) (specialGlobalY K c) (Icc 0 1) ∧
      EqOn (incomingGlobalD a K c ha.le hot s) (specialGlobalD K c) (Icc 0 1):=by
  let s:=-(b K c:ℂ)
  let A:=frequencyChart a K c ha.le hot s
  let t:=1-A.r/2
  have T:t∈Ioo (0:ℝ) 1:=by dsimp [t];exact ⟨by linarith [A.rlt],by linarith [A.rpos]⟩
  have P:1-t≤A.r:=by dsimp [t];linarith [A.rpos]
  obtain ⟨F,G⟩:=incoming_special_series_values ha hot K0 Rt (incoming_open_mem S) ((1-t:ℝ):ℂ)
  have dn:((K:ℂ)+(c:ℂ))≠0:=by exact_mod_cast (denom_gap ha.le hot.le K0 Rt).ne'
  have Y:incomingGlobalY a K c ha.le hot s t=specialGlobalY K c t:=by
    change A.Y (K,c,s) t=_
    rw [A.Y_local _ P,F]
    unfold specialTipSlope specialGlobalY
    push_cast
    field_simp [dn]
    ring
  have D:incomingGlobalD a K c ha.le hot s t=specialGlobalD K c t:=by
    unfold incomingGlobalD CrossingChart.D reverseSlope gluedHorizonSlope
    rw [joinRadial_eq_left P]
    change -frobFirst a K c s 1 ((1-t:ℝ):ℂ)=_
    rw [G]
    unfold specialTipSlope specialGlobalD
    ring
  have R:=(incoming_global_regular ha.le hot (K:=K) (c:=c) S).1
  have B:=special_global_regular ha hot K0 Rt
  have E:=incoming_regular_IVP_unique ha.le hot R B T Y D
  exact ⟨incoming_closed_eq R.fieldC B.fieldC (fun u U=>(E u U).1),
    incoming_closed_eq R.slopeC B.slopeC (fun u U=>(E u U).2)⟩

theorem incoming_special_cancellation {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) (S:-(b K c:ℂ)∈incomingOpenHalfStrip a):
    incomingGlobalPolarSource a K c ha.le hot (-(b K c:ℂ))=0 ∧
      incomingGlobalPolarValue a K c ha.le hot (-(b K c:ℂ))=0:=by
  let s:=-(b K c:ℂ)
  obtain ⟨Y,D⟩:=incoming_global_special_exact ha hot K0 Rt S
  have U:incomingGlobalU a K c ha.le hot s=(K:ℂ)/((K:ℂ)+(c:ℂ)):=by
    rw [←(incoming_global_regular ha.le hot (K:=K) (c:=c) S).2.2.1,Y (by norm_num)]
    simp [specialGlobalY]
  have C:incomingGlobalC a K c ha.le hot s=(c:ℂ)/((K:ℂ)+(c:ℂ))-s*((K:ℂ)/((K:ℂ)+(c:ℂ))):=by
    rw [←(incoming_global_regular ha.le hot (K:=K) (c:=c) S).2.2.2]
    unfold canonical
    rw [Y (by norm_num),D (by norm_num)]
    simp [specialGlobalY,specialGlobalD,s]
  have dn:((K:ℂ)+(c:ℂ))≠0:=by exact_mod_cast (denom_gap ha.le hot.le K0 Rt).ne'
  have kn:(K:ℂ)≠0:=ofReal_ne_zero.mpr K0.ne'
  have B:(2:ℂ)*(c:ℂ)*(b K c:ℂ)=(K:ℂ)^2:=by exact_mod_cast b_identity (K:=K) (root_nonzero ha K0 Rt)
  change incomingGlobalPolarSource a K c ha.le hot s=0∧incomingGlobalPolarValue a K c ha.le hot s=0
  unfold incomingGlobalPolarSource incomingGlobalPolarValue
  rw [U,C]
  dsimp [s]
  push_cast
  constructor
  · field_simp [dn]
    linear_combination B
  · field_simp [kn,dn]
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
