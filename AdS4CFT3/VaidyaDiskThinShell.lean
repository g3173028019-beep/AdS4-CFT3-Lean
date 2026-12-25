import AdS4CFT3.VaidyaDiskRetardedResponse

/-!
# Thin homogeneous Vaidya shell: analytical CFT₃ disk response

At first order in the shell energy, the response stops changing after
one boundary radius. Its entire time profile, the quadratic early
growth and the equilibrium modular energy normalization follow from
the retarded integrated EF area kernel. No expansion in t/R is used
for the crossover profile. G is the four-dimensional Newton constant.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.VaidyaDisk

def shell (v : ℝ) := if 0≤v then (1:ℝ) else 0
def depth (R t : ℝ) := min R (max t 0)
def primitiveWeight (R z : ℝ) := (R^2*z^2/2-z^4/4)/(2*R)
def entropyFactor (L G : ℝ) := 2*π*L^2/(4*G)
def boundaryEnergy (L G M : ℝ) := L^2*M/(8*π*G)
def shellEntropy (L G M R t : ℝ) := entropyFactor L G*M*retardedResponse R t shell
def shellEquilibrium (L G M R : ℝ) := π^2*boundaryEnergy L G M*R^3/2
def profile (x : ℝ) := 2*x^2-x^4

theorem measurable_shell : Measurable shell := by
  unfold shell; exact Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem shell_unit_bound (v : ℝ) : |shell v|≤1 := by unfold shell; split <;> norm_num

theorem weight_continuous (R : ℝ) : Continuous (weight R) := by unfold weight; fun_prop

theorem primitive_derivative (R z : ℝ) : HasDerivAt (primitiveWeight R) (weight R z) z := by
  apply (((((hasDerivAt_id' z).pow 2).const_mul (R^2)).div_const 2).fun_sub (((hasDerivAt_id' z).pow 4).div_const 4) |>.div_const (2*R)).congr_deriv
  unfold weight; ring

theorem integrate_weight (R h : ℝ) : (∫z in 0..h,weight R z)=primitiveWeight R h := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _=>primitive_derivative R z)
    ((weight_continuous R).intervalIntegrable _ _)]
  simp [primitiveWeight]

theorem causal_depth {R : ℝ} (P : 0≤R) (t : ℝ) : depth R t∈Icc (0:ℝ) R :=
  ⟨le_min P (le_max_right _ _),min_le_left _ _⟩

theorem retarded_shell_exact {R : ℝ} (P : 0<R) (t : ℝ) :
    retardedResponse R t shell=primitiveWeight R (depth R t) := by
  have H := causal_depth P.le t
  unfold retardedResponse
  rw [←integrate_weight,←intervalIntegral.integral_indicator (μ:=volume) (f:=weight R) H]
  apply intervalIntegral.integral_congr; intro z Z; rw [uIcc_of_le P.le] at Z
  dsimp only
  by_cases zero : z=0
  · subst z; simp [weight,Set.indicator]
  · have pos : 0<z := lt_of_le_of_ne Z.1 (Ne.symm zero)
    have e : z≤depth R t ↔ 0≤t-z := by
      unfold depth; rw [le_min_iff,le_max_iff]; constructor
      · rintro ⟨_,a|b⟩ <;> linarith
      · intro a; exact ⟨Z.2,Or.inl (by linarith)⟩
    by_cases h : 0≤t-z
    · rw [indicator_of_mem (s:={x:ℝ | x≤depth R t}) (e.mpr h)]
      simp [shell,h]
    · rw [indicator_of_notMem (s:={x:ℝ | x≤depth R t}) (fun J=>h (e.mp J))]
      simp [shell,h]

theorem shell_area_has_derivative {R : ℝ} (P : 0<R) (t : ℝ) :
    HasDerivAt (signedDiskArea R t shell) (primitiveWeight R (depth R t)) 0 := by
  rw [←retarded_shell_exact P t]
  exact integrated_vacuum_response P t measurable_shell (fun v _=>shell_unit_bound v)

theorem shell_entropy_profile {R : ℝ} (P : 0<R) (L G M t : ℝ) :
    shellEntropy L G M R t=shellEquilibrium L G M R*profile (depth R t/R) := by
  rw [shellEntropy,retarded_shell_exact P]; unfold primitiveWeight entropyFactor shellEquilibrium boundaryEnergy profile
  field_simp [P.ne',pi_ne_zero]; ring

theorem no_response_before {R t : ℝ} (P : 0<R) (T : t≤0) (L G M : ℝ) :
    shellEntropy L G M R t=0 := by rw [shell_entropy_profile P]; simp [profile,depth,max_eq_right T,min_eq_right P.le]

theorem causal_saturation {R t : ℝ} (P : 0<R) (T : R≤t) (L G M : ℝ) :
    shellEntropy L G M R t=shellEquilibrium L G M R := by
  rw [shell_entropy_profile P]; simp [profile,depth,max_eq_left (P.le.trans T),min_eq_left T,P.ne'] <;> ring

theorem pre_saturation_gap {R t : ℝ} (P : 0<R) (T : t∈Icc (0:ℝ) R) (L G M : ℝ) :
    shellEquilibrium L G M R-shellEntropy L G M R t=shellEquilibrium L G M R*(1-(t/R)^2)^2 := by
  rw [shell_entropy_profile P]; simp only [depth,max_eq_left T.1,min_eq_right T.2,profile]; ring

theorem early_entanglement_growth {R : ℝ} (P : 0<R) (L G M : ℝ) :
    Tendsto (fun t=>shellEntropy L G M R t/t^2) (𝓝[>] (0:ℝ)) (𝓝 (π^2*R*boundaryEnergy L G M)) := by
  have C : Continuous (fun t:ℝ=>shellEquilibrium L G M R*(2/R^2-t^2/R^4)) := by fun_prop
  have J := (C.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have val : shellEquilibrium L G M R*(2/R^2-(0:ℝ)^2/R^4)=π^2*R*boundaryEnergy L G M := by
    unfold shellEquilibrium; field_simp [P.ne']; ring
  rw [val] at J; apply J.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds P)] with t h l
  have p : 0<t := h; have u : t<R := l
  rw [shell_entropy_profile P]
  simp only [depth,max_eq_left p.le,min_eq_right u.le,profile]
  field_simp [p.ne',P.ne'] <;> ring

#print axioms shell_area_has_derivative
#print axioms shell_entropy_profile
#print axioms early_entanglement_growth
end AdS4CFT3.VaidyaDisk
