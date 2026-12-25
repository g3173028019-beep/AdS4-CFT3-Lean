import AdS4CFT3.DiskQESCovariantNullModes
import AdS4CFT3.DiskQESAngularGreen

/-!
# Positive physical UV regulator for a finite quadrupolar null-cone HRT surface

A constant hemisphere chart angle is not a constant Poincaré cutoff
for a nonround null region. With boundary inverse radius b+ω(φ), the
quadrupole makes the true z=ε crossing a genuine quadratic in t.
We solve it on the positive branch, prove uniqueness, and determine
which side of the root actually survives the cutoff. R and ε are
lengths, whereas b, ω and t are dimensionless.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant.Cutoff
open Renyi.Disk Harmonic Angular

def quadInv (b ω t : ℝ) := b+ω-2*ω*t^2/(1+t)
def depth (R b ω t : ℝ) := R*t/quadInv b ω t
def A (R ε ω : ℝ) := R+2*ε*ω
def B (R ε b ω : ℝ) := R-ε*(b+ω)
def C (ε b ω : ℝ) := ε*(b+ω)
def root (A B C : ℝ) := 2*C/(B+sqrt (B^2+4*A*C))
def edge (R ε b ω : ℝ) := root (A R ε ω) (B R ε b ω) (C ε b ω)

theorem actual_quadrupole (b c s φ : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) :
    modeCut 2 b c s t φ=quadInv b (wave 2 c s φ) t := by
  unfold modeCut quadInv; rw [quadrupole_regular T]
  field_simp [(by linarith only [T.1] : 1+t≠0)] <;> ring

theorem root_equation {a b c : ℝ} (H : 0<a) (K : 0<b) (P : 0<c) :
    0<root a b c ∧ a*(root a b c)^2+b*root a b c=c := by
  have S : 0≤b^2+4*a*c := by positivity
  have F : 0<b+sqrt (b^2+4*a*c) := add_pos_of_pos_of_nonneg K (sqrt_nonneg _)
  unfold root
  refine ⟨div_pos (mul_pos two_pos P) F,?_⟩
  have X:=sq_sqrt S
  generalize E : sqrt (b^2+4*a*c)=d at F X ⊢
  field_simp [F.ne']; first | linear_combination -X | linear_combination -c*X

theorem root_order {a b c : ℝ} (H : 0<a) (K : 0<b) (P : 0<c) {t : ℝ} (T : 0≤t) :
    (root a b c≤t ↔ c≤a*t^2+b*t) := by
  obtain ⟨rpos,rid⟩:=root_equation H K P
  have I : a*t^2+b*t-c=(t-root a b c)*(a*(t+root a b c)+b) := by linear_combination rid
  have M : 0<a*(t+root a b c)+b := add_pos_of_nonneg_of_pos (mul_nonneg H.le (add_nonneg T rpos.le)) K
  constructor
  · intro h; have J:=mul_nonneg (sub_nonneg.mpr h) M.le; linarith only [I,J]
  · intro h; have J : 0≤(t-root a b c)*(a*(t+root a b c)+b) := by linarith only [I,h]
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right M).mp J)

structure Small (R ε b ω : ℝ) : Prop where
  eps_pos : 0<ε
  R_pos : 0<R
  bound : |ω|<b
  minor_pos : 0<A R ε ω
  linear_pos : 0<B R ε b ω
  axis_above : ε*b<R

theorem inv_radius_bounds {b ω t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    b-|ω|≤quadInv b ω t ∧ quadInv b ω t≤b+|ω| := by
  have q : 0≤(1-t)*(1+2*t)/(1+t) := by
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr T.2) (by linarith only [T.1])) (by linarith only [T.1])
  have q1 : (1-t)*(1+2*t)/(1+t)≤1 := by
    rw [div_le_iff₀ (by linarith only [T.1])]; nlinarith only [sq_nonneg t]
  have X : quadInv b ω t=b+ω*((1-t)*(1+2*t)/(1+t)) := by
    unfold quadInv; field_simp [(by linarith only [T.1] : 1+t≠0)] <;> ring
  have U : |ω*((1-t)*(1+2*t)/(1+t))|≤|ω| := by
    rw [abs_mul,abs_of_nonneg q]; exact mul_le_of_le_one_right (abs_nonneg _) q1
  rw [X]; constructor <;> linarith only [U,neg_abs_le (ω*((1-t)*(1+2*t)/(1+t))),le_abs_self (ω*((1-t)*(1+2*t)/(1+t)))]

theorem polynomial_identity {t : ℝ} (T : 0≤t) (R ε b ω : ℝ) :
    A R ε ω*t^2+B R ε b ω*t-C ε b ω=(1+t)*(R*t-ε*quadInv b ω t) := by
  unfold A B C quadInv; field_simp [(by linarith only [T] : 1+t≠0)] <;> ring

theorem physical_region {R ε b ω t : ℝ} (S : Small R ε b ω) (T : t∈Icc (0:ℝ) 1) :
    edge R ε b ω≤t ↔ ε≤depth R b ω t := by
  have p : 0<C ε b ω := mul_pos S.eps_pos (by linarith only [S.bound,neg_abs_le ω])
  have q : 0<quadInv b ω t := (sub_pos.mpr S.bound).trans_le (inv_radius_bounds T).1
  rw [edge,root_order S.minor_pos S.linear_pos p T.1,depth,le_div_iff₀ q]
  have P:=polynomial_identity T.1 R ε b ω; have L : 0<1+t := by linarith only [T.1]
  constructor
  · intro h
    have X : 0≤(1+t)*(R*t-ε*quadInv b ω t) := by linarith only [P,h]
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left L).mp X)
  · intro h; have X:=mul_nonneg L.le (sub_nonneg.mpr h); linarith only [P,X]

theorem edge_is_physical {R ε b ω : ℝ} (S : Small R ε b ω) :
    edge R ε b ω∈Ioo (0:ℝ) 1 ∧ depth R b ω (edge R ε b ω)=ε := by
  have p : 0<C ε b ω := mul_pos S.eps_pos (by linarith only [S.bound,neg_abs_le ω])
  obtain ⟨L,E⟩:=root_equation S.minor_pos S.linear_pos p
  change 0<edge R ε b ω at L
  change A R ε ω*(edge R ε b ω)^2+B R ε b ω*edge R ε b ω=C ε b ω at E
  have Z : quadInv b ω 1=b := by unfold quadInv; ring
  have P:=polynomial_identity (t:=1) zero_le_one R ε b ω
  rw [Z] at P
  have K : C ε b ω<A R ε ω+B R ε b ω := by linarith only [P,S.axis_above]
  have U : edge R ε b ω<1 := by
    by_contra! Q
    have J:=mul_le_mul_of_nonneg_left (show (1:ℝ)≤(edge R ε b ω)^2 by nlinarith only [Q,sq_nonneg (edge R ε b ω-1)]) S.minor_pos.le
    have F:=mul_le_mul_of_nonneg_left Q S.linear_pos.le; linarith only [J,F,E,K]
  have I:=polynomial_identity L.le R ε b ω
  have E0 : (1+edge R ε b ω)*(R*edge R ε b ω-ε*quadInv b ω (edge R ε b ω))=0 := by linarith only [E,I]
  have Q : 0<quadInv b ω (edge R ε b ω) := (sub_pos.mpr S.bound).trans_le (inv_radius_bounds ⟨L.le,U.le⟩).1
  refine ⟨⟨L,U⟩,?_⟩
  unfold depth; apply (div_eq_iff Q.ne').mpr
  exact sub_eq_zero.mp ((mul_eq_zero.mp E0).resolve_left (by linarith only [L]))

#print axioms physical_region
#print axioms edge_is_physical
end AdS4CFT3.DiskQES.Covariant.Cutoff
