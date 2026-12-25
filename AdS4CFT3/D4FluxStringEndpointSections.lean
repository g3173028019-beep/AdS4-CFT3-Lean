import AdS4CFT3.D4FluxMagneticLaplacian
import AdS4CFT3.MonopoleFibration

/-! # Actual oppositely localized lowest Landau sections of the string pair

The two extremal sections are explicit powers of entries of the fundamental
unit quaternion. They have opposite *right* monopole charge but the same
left angular weight, not opposite angular momenta. Their norm densities
are exactly ((1±cos θ)/2)^M on the physical Hopf base. This is the geometric
content of the north/south endpoint picture, without identifying the two
particles with a classical string at finite magnetic charge. -/
noncomputable section
namespace AdS4CFT3.D4FluxStringEndpointSections
open OneLoop.Frame OneLoop.MatrixModes MonopoleHopf MonopoleHorizontal MonopoleFibration Complex
open D4FluxMagneticLaplacian (angular lower_scale raise_scale)
open scoped Quaternion
def south (M:ℕ):H→ℂ:=mode 0 1 M 0
def north (M:ℕ):H→ℂ:=mode 0 1 0 M
def zcoord (q:S3):ℝ:=(projection q).val.imK

theorem colA (q:H) : aCL 0 1 q= -I*q.imI+q.imJ := by
  change (0:ℂ)*_+1*(-I*q.imI+q.imJ)=_;ring
theorem colB (q:H) : bCL 0 1 q=(q.re:ℂ)+I*q.imK := by
  change (0:ℂ)*_+1*((q.re:ℂ)+I*q.imK)=_;ring
theorem left_action (g:Circle) (q:H) :
    aCL 0 1 (fiber g*q)=(g:ℂ)*aCL 0 1 q ∧ bCL 0 1 (fiber g*q)=(g:ℂ)*bCL 0 1 q := by
  rw [colA,colA,colB,colB]
  have G:(g:ℂ)=((g:ℂ).re:ℂ)+(g:ℂ).im*I:=(Complex.re_add_im _).symm
  simp only [fiber,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.re_mul,Quaternion.imK_mul,
    zero_mul,add_zero,zero_add,sub_zero,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul]
  constructor <;> (conv_rhs => rw [G]) <;> ring_nf <;> simp [Complex.I_sq] <;> ring
theorem common_spin (M:ℕ) (g:Circle) (q:H) :
    south M (fiber g*q)=(g:ℂ)^M*south M q ∧ north M (fiber g*q)=(g:ℂ)^M*north M q := by
  simp only [south,north,mode,pow_zero,mul_one,one_mul,(left_action g q).1,(left_action g q).2,mul_pow,
    and_self]
theorem opposite_charge (M:ℕ) : Charged (M:ℤ) (south M) ∧ Charged (-(M:ℤ)) (north M) := by
  constructor
  · simpa [south] using mode_char 0 1 M 0
  · simpa [north] using mode_char 0 1 0 M

theorem zformula (q:S3):zcoord q=q.val.re^2-q.val.imI^2-q.val.imJ^2+q.val.imK^2 := by
  change (q.val*axis 2*star q.val).imK=_
  simp [axis,Quaternion.imK_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.re_mul];ring
theorem unit_sum (q:S3):q.val.re^2+q.val.imI^2+q.val.imJ^2+q.val.imK^2=1 := by
  have e:=Quaternion.normSq_eq_norm_mul_self q.val
  rw [unit q,mul_one,Quaternion.normSq_def'] at e
  simpa only [pow_two] using e
theorem coordinate_norms (q:S3):normSq (aCL 0 1 q.val)=(1-zcoord q)/2 ∧
    normSq (bCL 0 1 q.val)=(1+zcoord q)/2 := by
  have e:=unit_sum q
  rw [colA,colB,zformula]
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im];constructor <;> nlinarith
theorem densities (M:ℕ) (q:S3) :
    normSq (south M q.val)=((1-zcoord q)/2)^M ∧ normSq (north M q.val)=((1+zcoord q)/2)^M := by
  simp only [south,north,mode,pow_zero,mul_one,one_mul,map_pow,(coordinate_norms q).1,(coordinate_norms q).2,and_self]
theorem zrange (q:S3): -1≤zcoord q ∧ zcoord q≤1 := by
  have a:=Complex.normSq_nonneg (aCL 0 1 q.val);have b:=Complex.normSq_nonneg (bCL 0 1 q.val)
  rw [(coordinate_norms q).1] at a;rw [(coordinate_norms q).2] at b
  constructor <;>linarith
theorem opposite_poles (M:ℕ) (h:0<M) {q:S3} :
    (zcoord q=1 → normSq (north M q.val)=1 ∧ normSq (south M q.val)=0) ∧
    (zcoord q= -1 → normSq (south M q.val)=1 ∧ normSq (north M q.val)=0) := by
  obtain ⟨s,n⟩:=densities M q
  constructor <;> intro z <;> rw [s,n,z] <;> norm_num [zero_pow h.ne']

theorem laplace_low (M:ℕ) (q:H) :
    angular (south M) q=((M:ℂ)/2)*south M q ∧ angular (north M) q=((M:ℂ)/2)*north M q := by
  have d (r s:ℕ):DifferentiableAt ℝ (mode 0 1 r s) q:=mode_diff ..
  have U (r s:ℕ):raise (mode 0 1 r s)=fun z=>(s:ℂ)*mode 0 1 (r+1) (s-1) z:=
    funext fun z=>(basic 0 1 r s z).1
  have L (r s:ℕ):lower (mode 0 1 r s)=fun z=>(r:ℂ)*mode 0 1 (r-1) (s+1) z:=
    funext fun z=>(basic 0 1 r s z).2
  constructor
  · unfold south angular;rw [U,L,lower_scale _ (d ..),raise_scale _ (d ..),(basic ..).2,(basic ..).1]
    cases M <;> simp <;> ring
  · unfold north angular;rw [U,L,lower_scale _ (d ..),raise_scale _ (d ..),(basic ..).2,(basic ..).1]
    cases M <;> simp <;> ring

theorem neutral_section (M:ℕ) :
    Charged 0 (fun q=>south M q*north M q) ∧ ∀g q,
    south M (fiber g*q)*north M (fiber g*q)=(g:ℂ)^(2*M)*(south M q*north M q) := by
  constructor
  · intro q g
    change south M (q*fiber g)*north M (q*fiber g)=(g:ℂ)^(-(0:ℤ))*(south M q*north M q)
    rw [(opposite_charge M).1 q g,(opposite_charge M).2 q g]
    simp only [neg_zero,zpow_zero,one_mul,neg_neg,zpow_neg,zpow_natCast]
    field_simp [Circle.coe_ne_zero g]
  · intro g q;rw [(common_spin M g q).1,(common_spin M g q).2,show 2*M=M+M by omega,pow_add];ring
end AdS4CFT3.D4FluxStringEndpointSections
#print axioms AdS4CFT3.D4FluxStringEndpointSections.densities
#print axioms AdS4CFT3.D4FluxStringEndpointSections.laplace_low
#print axioms AdS4CFT3.D4FluxStringEndpointSections.neutral_section
