import AdS4CFT3.TwistedABJMActualSplitPhysicalFullEnergyLimit
/-! # Actual baryonic chemical source and exact finite envelope inequality

Vary the original physical complementary doublets at fixed natural
split widths. The open natural angular test set and the genuine
short-distance kernel are exactly unchanged; only the original CS
row changes. The unconstrained physical saddle therefore yields a
finite supergradient inequality for the actual normalized on-shell
energy. Its supergradient is exactly the sum of original real
matter rows after the common real shift, not a proposed continuum
source observable.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset Filter
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges

def actualSplitBaryonicDomain(a b:ℝ):Set ℝ:=Ioo (-min a b) (min a b)
def actualSplitBaryonicAngles(a b d:ℝ):Fin 4→ℝ:=![a+d,Real.pi-a+d,b-d,Real.pi-b-d]
def actualSplitBaryonicProd(a b d:ℝ):ℝ:=(a+d)*(Real.pi-a+d)*(b-d)*(Real.pi-b-d)
def actualSplitBaryonicContinuumValue(k:ℕ)(a b d:ℝ):ℝ:=
  Real.sqrt (2*(k:ℝ)*actualSplitBaryonicProd a b d)/(3*Real.pi)

theorem actual_split_baryonic_parameters{a b d:ℝ}(P:actualSplitNaturalParameters a b)
    (D:d∈actualSplitBaryonicDomain a b):
    (∀i,0<actualSplitBaryonicAngles a b d i∧actualSplitBaryonicAngles a b d i<Real.pi)∧
    (∑i:Fin 4,actualSplitBaryonicAngles a b d i=2*Real.pi)∧
    actualSplitLowerAngle (actualSplitBaryonicAngles a b d)=a∧
    actualSplitUpperAngle (actualSplitBaryonicAngles a b d)=b∧
    actualSplitAngleCenter (actualSplitBaryonicAngles a b d)=d∧
    (actualSplitOrderedCharges (actualSplitBaryonicAngles a b d)).prod=actualSplitBaryonicProd a b d:=by
  have da:-a<d:=by linarith [D.1,min_le_left a b]
  have db:-b<d:=by linarith [D.1,min_le_right a b]
  have ad:d<a:=D.2.trans_le (min_le_left _ _)
  have bd:d<b:=D.2.trans_le (min_le_right _ _)
  have ac:a≤Real.pi/2:=P.2.1
  have bc:b≤Real.pi/2:=P.2.2.2
  have H:∀i,0<actualSplitBaryonicAngles a b d i∧actualSplitBaryonicAngles a b d i<Real.pi:=by
    intro i
    fin_cases i
    · change 0<a+d∧a+d<Real.pi;constructor <;>linarith
    · change 0<Real.pi-a+d∧Real.pi-a+d<Real.pi;constructor <;>linarith
    · change 0<b-d∧b-d<Real.pi;constructor <;>linarith
    · change 0<Real.pi-b-d∧Real.pi-b-d<Real.pi;constructor <;>linarith
  have Bal:(∑i:Fin 4,actualSplitBaryonicAngles a b d i)=2*Real.pi:=by
    rw [Fin.sum_univ_four]
    simp [actualSplitBaryonicAngles]
    ring
  have Cen:actualSplitAngleCenter (actualSplitBaryonicAngles a b d)=d:=by
    unfold actualSplitAngleCenter
    simp [actualSplitBaryonicAngles]
    ring
  refine ⟨H,Bal,?_,?_,Cen,?_⟩
  · unfold actualSplitLowerAngle
    rw [Cen]
    simp [actualSplitBaryonicAngles,min_eq_left (show a≤Real.pi-a by linarith)]
  · unfold actualSplitUpperAngle
    rw [Cen]
    simp [actualSplitBaryonicAngles,min_eq_left (show b≤Real.pi-b by linarith)]
  · unfold actualSplitOrderedCharges Charges.prod actualSplitBaryonicProd
    simp [actualSplitBaryonicAngles,min_eq_left (show a+d≤Real.pi-a+d by linarith),
      max_eq_right (show a+d≤Real.pi-a+d by linarith),
      min_eq_left (show b-d≤Real.pi-b-d by linarith),
      max_eq_right (show b-d≤Real.pi-b-d by linarith)]

theorem actual_split_baryonic_center_allowed{a b d:ℝ}(D:d∈actualSplitBaryonicDomain a b):
    -d∈actualSplitAllowedAngles a b:=by
  exact ⟨by linarith [D.2,min_le_right a b],by linarith [D.1,min_le_left a b]⟩

theorem actual_split_baryonic_energy_shift{N:ℕ}(k:ℕ)(a b d e:ℝ)
    (x δ:ActualPairedRealPoint N):
    actualSplitPhysicalRenorm k a b e x δ=
      actualSplitPhysicalRenorm k a b d x δ-(k:ℝ)/(2*Real.pi)*(e-d)*(∑i:Fin N,x i):=by
  unfold actualSplitPhysicalRenorm actualSplitPairedEnergy
  have H(i:Fin N):actualPairedSplitLinear k e δ i*x i=
      actualPairedSplitLinear k d δ i*x i-(k:ℝ)/(2*Real.pi)*(e-d)*x i:=by
    unfold actualPairedSplitLinear
    ring
  simp_rw [H,Finset.sum_sub_distrib,←Finset.mul_sum]
  ring

def actualSplitBaryonicSource{k N:ℕ}{a b d:ℝ}(hN:0<N)
    (S:ActualSplitControlledSaddle N k a b d):ℝ:=
  -(k:ℝ)/(2*Real.pi)*(∑i:Fin N,actualSplitPhysicalRadialPoint hN S i)/
    ((N:ℝ)*Real.sqrt (N:ℝ))

theorem actual_split_baryonic_original_source_exact{k N:ℕ}{a b d:ℝ}
    (hN:0<N)(hk:0<k)(P:actualSplitNaturalParameters a b)
    (D:-d∈actualSplitAllowedAngles a b)(S:ActualSplitControlledSaddle N k a b d):
    actualSplitBaryonicSource hN S=
      (∑i:Fin N,∑j:Fin N,actualSplitPairedR a b (actualSplitPhysicalRadialPoint hN S) S.δ i j)/
        (2*Real.pi*((N:ℝ)*Real.sqrt (N:ℝ))):=by
  have H:∀i:Fin N,actualSplitPairedRealRow k a b (actualSplitPhysicalRadialPoint hN S) S.δ i=0:=
    (actual_split_physical_radial_exact_rows hN hk P D S).2
  have I'(i:Fin N):(∑j:Fin N,actualSplitPairedR a b (actualSplitPhysicalRadialPoint hN S) S.δ i j)=
      -(k:ℝ)*actualSplitPhysicalRadialPoint hN S i:=by
    have Z:=H i
    unfold actualSplitPairedRealRow at Z
    linarith
  unfold actualSplitBaryonicSource
  simp_rw [I',←Finset.mul_sum]
  ring

theorem actual_split_baryonic_finite_supergradient{k N:ℕ}{a b d e:ℝ}
    (hN:0<N)(hk:0<k)(P:actualSplitNaturalParameters a b)
    (D:-d∈actualSplitAllowedAngles a b)(E:-e∈actualSplitAllowedAngles a b)
    (S:ActualSplitControlledSaddle N k a b d)(T:ActualSplitControlledSaddle N k a b e):
    actualSplitPhysicalNormalizedEnergy hN T≤
      actualSplitPhysicalNormalizedEnergy hN S+(e-d)*actualSplitBaryonicSource hN S:=by
  let x:=actualSplitPhysicalRadialPoint hN S
  let y:=actualSplitPhysicalRadialPoint hN T
  have H:actualSplitPhysicalRenorm k a b e y T.δ≤actualSplitPhysicalRenorm k a b e x T.δ:=
    (actual_split_physical_original_global_saddle hN hk P E T).1 x
  rw [actual_split_baryonic_energy_shift k a b d e x T.δ] at H
  have L:actualSplitPhysicalRenorm k a b d x T.δ≤actualSplitPhysicalRenorm k a b d x S.δ:=
    (actual_split_physical_original_global_saddle hN hk P D S).2 T.δ (actual_split_saddle_allowed T)
  have J:actualSplitPhysicalRenorm k a b e y T.δ≤
      actualSplitPhysicalRenorm k a b d x S.δ-(k:ℝ)/(2*Real.pi)*(e-d)*(∑i:Fin N,x i):=by linarith
  unfold actualSplitPhysicalNormalizedEnergy actualSplitBaryonicSource
  change actualSplitPhysicalRenorm k a b e y T.δ/((N:ℝ)*Real.sqrt N)≤
    actualSplitPhysicalRenorm k a b d x S.δ/((N:ℝ)*Real.sqrt N)+
      (e-d)*(-(k:ℝ)/(2*Real.pi)*(∑i:Fin N,x i)/((N:ℝ)*Real.sqrt N))
  convert div_le_div_of_nonneg_right J (by positivity:0≤(N:ℝ)*Real.sqrt N) using 1 <;>ring

theorem actual_split_physical_energy_parameter_transport{N k:ℕ}{a b d a' b' d':ℝ}
    (A:a'=a)(B:b'=b)(C:d'=d)(hN:0<N)(S:ActualSplitControlledSaddle N k a b d):
    actualSplitPhysicalNormalizedEnergy hN (show ActualSplitControlledSaddle N k a' b' d' from by rw [A,B,C];exact S)=
      actualSplitPhysicalNormalizedEnergy hN S:=by
  subst_vars
  rfl

theorem actual_split_baryonic_actual_energy_limit{k:ℕ}(hk:0<k){a b d:ℝ}
    (P:actualSplitNaturalParameters a b)(D:d∈actualSplitBaryonicDomain a b)
    (S:∀n:ℕ,ActualSplitControlledSaddle (n+1) k a b d):
    Tendsto (fun n=>actualSplitPhysicalNormalizedEnergy (Nat.succ_pos n) (S n)) atTop
      (𝓝 (actualSplitBaryonicContinuumValue k a b d)):=by
  let θ:=actualSplitBaryonicAngles a b d
  obtain ⟨H,Bal,A,B,C,M⟩:=actual_split_baryonic_parameters P D
  change actualSplitLowerAngle θ=a at A
  change actualSplitUpperAngle θ=b at B
  change actualSplitAngleCenter θ=d at C
  let T:∀n:ℕ,ActualSplitControlledSaddle (n+1) k (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (actualSplitAngleCenter θ):=fun n=>by rw [A,B,C];exact S n
  have L:=actual_split_physical_original_energy_limit k hk θ H Bal T
  rw [M] at L
  unfold actualSplitBaryonicContinuumValue
  apply L.congr
  intro n
  exact actual_split_physical_energy_parameter_transport A B C (Nat.succ_pos n) (S n)

#print axioms actual_split_baryonic_parameters
#print axioms actual_split_baryonic_original_source_exact
#print axioms actual_split_baryonic_finite_supergradient
#print axioms actual_split_baryonic_actual_energy_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
