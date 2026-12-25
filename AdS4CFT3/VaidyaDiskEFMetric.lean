import AdS4CFT3.AnnularHRTTiltedCaps

/-!
# Dynamical disk HRT in AdS₄–Vaidya: true EF geometry

In ingoing Poincaré coordinates v=t−z the planar metric is
L²/z²[−(1−λm(v)z³)dv²−2dv dz+dx²+dy²]. This module computes the
induced Lorentzian Gram determinant on the vacuum extremal disk, not
an entropy kernel assumed as an input. The signed, vacuum-subtracted
density is rationalized so its continuous UV extension has no
perimeter pole even for a time-dependent bounded source.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.VaidyaDisk
open AdS4CFT3.AnnularRT AdS4CFT3.AnnularHRT

def efBlackening (m : ℝ→ℝ) (η v z : ℝ) := 1-η*m v*z^3
def efInner (m : ℝ→ℝ) (η : ℝ) (X a b : Event) :=
  (a.spatial.x*b.spatial.x+a.spatial.y*b.spatial.y-efBlackening m η X.time X.spatial.z*a.time*b.time
    -a.time*b.spatial.z-a.spatial.z*b.time)/X.spatial.z^2
def efArea (m : ℝ→ℝ) (η : ℝ) (X a b : Event) := sqrt (efInner m η X a a*efInner m η X b b-(efInner m η X a b)^2)
def efFromStatic (X : Event) : Event := ⟨X.time-X.spatial.z,X.spatial⟩

theorem vacuum_coordinates (m : ℝ→ℝ) (X a b : Event) :
    efInner m 0 (efFromStatic X) (efFromStatic a) (efFromStatic b)=adsMetric X a b := by
  unfold efInner efBlackening efFromStatic adsMetric dot3; dsimp; ring

theorem ef_perturbation_rank_one (m : ℝ→ℝ) (η : ℝ) (X a b : Event) :
    efInner m η X a b-efInner m 0 X a b=
      η*m X.time*X.spatial.z^3*a.time*b.time/X.spatial.z^2 := by
  unfold efInner efBlackening; ring

def diskEvent (R t z φ : ℝ) : Event := ⟨t-z,capPoint R z φ⟩
def diskInfall (R z φ : ℝ) : Event := ⟨-1,capVert R z φ⟩
def diskAngular (R z φ : ℝ) : Event := ⟨0,capLong R z φ⟩
def diskRoot (R z m η : ℝ) := R^2+η*m*z^3*(R^2-z^2)
def diskDensity (R z m η : ℝ) := sqrt (diskRoot R z m η)/z^2
def localDifference (R z m η : ℝ) := η*m*z*(R^2-z^2)/(sqrt (diskRoot R z m η)+R)
def weight (R z : ℝ) := z*(R^2-z^2)/(2*R)

theorem true_disk_event_jets {R z : ℝ} (Z : z∈Ioo (0:ℝ) R) (t φ : ℝ) :
    EventVelocityAt (fun w=>diskEvent R t w φ) (diskInfall R z φ) z ∧
      EventVelocityAt (diskEvent R t z) (diskAngular R z φ) φ := by
  obtain ⟨a,b⟩ := exact_cap_jets Z φ
  exact ⟨⟨a,(hasDerivAt_id' z).const_sub t⟩,⟨b,hasDerivAt_const φ _⟩⟩

theorem disk_gram_numerator {R z : ℝ} (Z : z∈Ioo (0:ℝ) R) (m : ℝ→ℝ) (η t φ : ℝ) :
    efInner m η (diskEvent R t z φ) (diskInfall R z φ) (diskInfall R z φ)*
      efInner m η (diskEvent R t z φ) (diskAngular R z φ) (diskAngular R z φ)-
      efInner m η (diskEvent R t z φ) (diskInfall R z φ) (diskAngular R z φ)^2=
      diskRoot R z (m (t-z)) η/(z^2)^2 := by
  let r := hemisphereR R z
  have rp : 0<r := sqrt_pos.mpr (hemi_pos Z)
  have rr : r^2=R^2-z^2 := sq_sqrt (hemi_pos Z).le
  have radial : efInner m η (diskEvent R t z φ) (diskInfall R z φ) (diskInfall R z φ)=
      ((-z/r)^2+1+η*m (t-z)*z^3)/z^2 := by
    unfold efInner diskEvent diskInfall capPoint capVert cylindricalPoint spinTangent efBlackening; dsimp
    change _=((-z/hemisphereR R z)^2+1+η*m (t-z)*z^3)/z^2
    linear_combination (norm:=ring_nf) ((-z/hemisphereR R z)^2/z^2)*(sin_sq_add_cos_sq φ)
  have angular : efInner m η (diskEvent R t z φ) (diskAngular R z φ) (diskAngular R z φ)=r^2/z^2 := by
    unfold efInner diskEvent diskAngular capPoint capLong cylindricalPoint spinTangent; dsimp; unfold r
    linear_combination (norm:=ring_nf) (hemisphereR R z^2/z^2)*(sin_sq_add_cos_sq φ)
  have mixed : efInner m η (diskEvent R t z φ) (diskInfall R z φ) (diskAngular R z φ)=0 := by
    unfold efInner diskEvent diskAngular diskInfall capPoint capVert capLong cylindricalPoint spinTangent; dsimp; ring
  rw [radial,angular,mixed]; unfold diskRoot
  field_simp [rp.ne',Z.1.ne']
  linear_combination (norm:=ring_nf) (1+η*m (t-z)*z^3)*rr

theorem physical_disk_density {R z : ℝ} (Z : z∈Ioo (0:ℝ) R) (m : ℝ→ℝ) (η t φ : ℝ)
    (H : 0≤diskRoot R z (m (t-z)) η) :
    efArea m η (diskEvent R t z φ) (diskInfall R z φ) (diskAngular R z φ)=diskDensity R z (m (t-z)) η := by
  rw [efArea,disk_gram_numerator Z,sqrt_div H,sqrt_sq (sq_nonneg _)]; rfl

theorem rationalized_area {R z m η : ℝ} (rp : 0<R) (nz : z≠0) (H : 0≤diskRoot R z m η) :
    diskDensity R z m η-R/z^2=localDifference R z m η := by
  let S := sqrt (diskRoot R z m η)
  have K : S^2=diskRoot R z m η := sq_sqrt H
  have D : 0<S+R := add_pos_of_nonneg_of_pos (sqrt_nonneg _) rp
  change S/z^2-R/z^2=η*m*z*(R^2-z^2)/(S+R)
  field_simp [nz,D.ne']; unfold diskRoot at K; linear_combination (norm:=ring_nf) K

theorem zero_difference (R z m : ℝ) : localDifference R z m 0=0 := by simp [localDifference]

theorem vacuum_linear_density {R : ℝ} (rp : 0<R) (z m : ℝ) :
    HasDerivAt (localDifference R z m) (m*weight R z) 0 := by
  have f : HasDerivAt (fun η:ℝ=>diskRoot R z m η) (m*z^3*(R^2-z^2)) 0 := by
    simpa only [diskRoot,one_mul] using (((((hasDerivAt_id' (0:ℝ)).mul_const m).mul_const (z^3)).mul_const (R^2-z^2)).const_add (R^2))
  have p : 0<diskRoot R z m 0 := by simp [diskRoot,sq_pos_of_pos rp]
  have d : 0<sqrt (diskRoot R z m 0)+R := add_pos_of_nonneg_of_pos (sqrt_nonneg _) rp
  apply (((((hasDerivAt_id' (0:ℝ)).mul_const m).mul_const z).mul_const (R^2-z^2)).fun_div ((f.sqrt p.ne').add_const R) d.ne').congr_deriv
  unfold weight; simp only [diskRoot,zero_mul,zero_add,add_zero,sqrt_sq rp.le,zero_div,zero_sub,sub_zero]
  field_simp [rp.ne']; ring

#print axioms physical_disk_density
#print axioms vacuum_linear_density
end AdS4CFT3.VaidyaDisk
