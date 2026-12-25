import AdS4CFT3.TwistedABJMActualSplitPhysicalMultiCellUpper
/-! # Explicit normalized true recovery energy with cellwise continuum functional

Set each trial lattice spacing to sqrt(N)*length_c/m_c and
write the exact finite mass p_c=m_c/N, angular mark mean, and
macroscopic reference point per cell. The pure short-range
cell term equals p_c²/length_c times the true original cubic
mass. The true physical CS moment differs from its cell-mark
mass evaluation by at most k/2 times the max macroscopic
within-cell displacement. Diagonal and guard costs after
N^(3/2) normalization are respectively 8/sqrt N and
8 sqrt N exp(-G). The latter tends to zero for positive
macroscopic guard width.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset Filter
open AdS4CFT3.Twisted
variable {N k:ℕ} {A B d:ℝ}

def actualSplitPhysicalCoarseCellValue(k:ℕ)(A B d len p center α:ℝ):ℝ:=
  p^2/len*(bethePoly (actualSplitCenteredCharges A B) α/(2*Real.pi))-
    (k:ℝ)/(2*Real.pi)*center*p*(d+α)

theorem actual_split_physical_cell_CS_error{C:Type*}[Fintype C]
    (hN:0<N)(m:C→ℕ)(hm:∀c,0<m c)(e:(Σc:C,Fin (m c))≃Fin N)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B)
    (x δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B)
    (center:C→ℝ){η:ℝ}(η0:0≤η)
    (Near:∀c i,|x (e ⟨c,i⟩)-Real.sqrt (N:ℝ)*center c|≤Real.sqrt (N:ℝ)*η):
    |(∑i:Fin N,(d+δ i)*x i)-
      ∑c:C,(m c:ℝ)*(d+actualSplitMarkedMean (fun i=>δ (e ⟨c,i⟩)))*(Real.sqrt (N:ℝ)*center c)|≤
      Real.pi*(N:ℝ)*Real.sqrt (N:ℝ)*η:=by
  let I:=Σc:C,Fin (m c)
  have E:(∑i:Fin N,(d+δ i)*x i)=∑q:I,(d+δ (e q))*x (e q):=(Equiv.sum_comp e _).symm
  have Z(c:C):(∑i:Fin (m c),(d+δ (e ⟨c,i⟩)))=(m c:ℝ)*(d+actualSplitMarkedMean (fun i=>δ (e ⟨c,i⟩))):=by
    have m0:(m c:ℝ)≠0:=by exact_mod_cast (hm c).ne'
    simp only [actualSplitMarkedMean,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [m0] <;>ring
  have W:(∑c:C,(m c:ℝ)*(d+actualSplitMarkedMean (fun i=>δ (e ⟨c,i⟩)))*(Real.sqrt (N:ℝ)*center c))=
      ∑q:I,(d+δ (e q))*(Real.sqrt (N:ℝ)*center q.1):=by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    change _=(∑i:Fin (m c),(d+δ (e ⟨c,i⟩))*(Real.sqrt (N:ℝ)*center c))
    rw [←Finset.sum_mul,Z]
  rw [E,W,←Finset.sum_sub_distrib]
  have T(q:I):|(d+δ (e q))*x (e q)-(d+δ (e q))*(Real.sqrt (N:ℝ)*center q.1)|≤
      Real.pi*(Real.sqrt (N:ℝ)*η):=by
    rw [←mul_sub,abs_mul]
    have H:=actual_split_physical_phase_abs P D (OK (e q))
    exact mul_le_mul H (Near q.1 q.2) (abs_nonneg _) Real.pi_pos.le
  calc
    _≤∑q:I,|(d+δ (e q))*x (e q)-(d+δ (e q))*(Real.sqrt (N:ℝ)*center q.1)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑q:I,Real.pi*(Real.sqrt (N:ℝ)*η):=Finset.sum_le_sum fun q _=>T q
    _=_:=by
      have C0:=Fintype.card_congr e
      rw [Fintype.card_fin] at C0
      change Fintype.card I=N at C0
      simp [nsmul_eq_mul,C0];ring

theorem actual_split_physical_cell_self_guard_scaled{C:Type*}[Fintype C]
    (hN:0<N)(m:C→ℕ)(hm:∀c,0<m c)(e:(Σc:C,Fin (m c))≃Fin N)
    (P:actualSplitNaturalParameters A B)(δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B)
    (G:ℝ):
    ((∑c:C,(m c:ℝ)*actualSplitPhysicalKernel A B (actualSplitMarkedMean (fun i=>δ (e ⟨c,i⟩))) 0)
      +8*(N:ℝ)^2*Real.exp (-G))/((N:ℝ)*Real.sqrt (N:ℝ))≤
      8/Real.sqrt (N:ℝ)+8*Real.sqrt (N:ℝ)*Real.exp (-G):=by
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have s0:=Real.sqrt_pos.mpr n0
  have s2:=Real.sq_sqrt n0.le
  have H(c:C):actualSplitPhysicalKernel A B (actualSplitMarkedMean (fun i=>δ (e ⟨c,i⟩))) 0≤8:=by
    have J:=(actual_split_physical_kernel_bounds P
      (actual_split_marked_mean_allowed (hm c) (fun i=>δ (e ⟨c,i⟩)) (fun i=>OK (e ⟨c,i⟩))) 0).2
    simpa using J
  have M:(∑c:C,m c)=N:=by
    have Q:=Fintype.card_congr e
    simpa [Fintype.card_sigma] using Q
  have Mreal:(∑c:C,(m c:ℝ))=(N:ℝ):=by exact_mod_cast M
  have B:(∑c:C,(m c:ℝ)*actualSplitPhysicalKernel A B
      (actualSplitMarkedMean (fun i=>δ (e ⟨c,i⟩))) 0)≤8*(N:ℝ):=calc
    _≤∑c:C,(m c:ℝ)*8:=sum_le_sum fun c _=>mul_le_mul_of_nonneg_left (H c) (by positivity)
    _=_:=by rw [←Finset.sum_mul,Mreal];ring
  have D:=div_le_div_of_nonneg_right (add_le_add B (show 8*(N:ℝ)^2*Real.exp (-G)≤_ from le_rfl))
    (by positivity:0≤(N:ℝ)*Real.sqrt (N:ℝ))
  convert D using 1
  field_simp [n0.ne',s0.ne']
  ring_nf
  rw [s2]
  <;>ring

theorem actual_split_physical_recovery_guard_decay{g:ℝ}(g0:0<g):
    Tendsto (fun N:ℕ=>8*Real.sqrt (N:ℝ)*Real.exp (-g*Real.sqrt (N:ℝ))) atTop (𝓝 0):=by
  have H:Tendsto (fun N:ℕ=>g*Real.sqrt (N:ℝ)) atTop atTop:=
    (tendsto_const_mul_atTop_of_pos g0).mpr (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have E:=((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp H).const_mul (8/g)
  convert E using 1
  · funext N;dsimp [Function.comp_def];rw [pow_one];field_simp [g0.ne'] <;>ring
  · simp

#print axioms actual_split_physical_cell_CS_error
#print axioms actual_split_physical_cell_self_guard_scaled
#print axioms actual_split_physical_recovery_guard_decay
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
