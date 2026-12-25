import AdS4CFT3.BulkDiskMaxwellAnisotropicArea

/-!
# A finite, double-integrated first variation for a sheared disk

An arbitrary constant symmetric B,C give a spatial FG perturbation
t³B+t⁴C. Both matrices may break rotational symmetry. The exact
subtracted Gram area is rationalized before differentiating, on a
single metric neighborhood uniform over the entire closed parameter
rectangle (including the UV and the pole).
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular.Maxwell.DiskShear

def profile (B C : Plane) (t : ℝ) : Plane := ⟨t*B.xx+t^2*C.xx,t*B.xy+t^2*C.xy,t*B.yy+t^2*C.yy⟩
def determinant (B C : Plane) (η t θ : ℝ) := gram (profile B C t) t θ (η*t^2)
def raw (B C : Plane) (η t θ : ℝ) := (sqrt (determinant B C η t θ)-1)/t^2
def regular (B C : Plane) (η t θ : ℝ) :=
  let A:=profile B C t
  (t^2*rr A θ+pp A θ+η*t^4*(rr A θ*pp A θ-(rp A θ)^2))/(1+sqrt (determinant B C η t θ))
def total (B C : Plane) (η : ℝ) := ∫t in (0:ℝ)..1,∫θ in (0:ℝ)..2*π,raw B C η t θ
def rectangle := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (2*π)

theorem components {X : Type*} [TopologicalSpace X] (B C : Plane) (t θ : X→ℝ) (T : Continuous t) (H : Continuous θ) :
    Continuous (fun x=>rr (profile B C (t x)) (θ x)) ∧ Continuous (fun x=>pp (profile B C (t x)) (θ x)) ∧
    Continuous (fun x=>rp (profile B C (t x)) (θ x)) := by
  have X1 : Continuous (fun x=>t x*B.xx+(t x)^2*C.xx):=(T.mul_const _).add ((T.pow 2).mul_const _)
  have XY : Continuous (fun x=>t x*B.xy+(t x)^2*C.xy):=(T.mul_const _).add ((T.pow 2).mul_const _)
  have Y2 : Continuous (fun x=>t x*B.yy+(t x)^2*C.yy):=(T.mul_const _).add ((T.pow 2).mul_const _)
  have G (u v U V : X→ℝ) (uC : Continuous u) (vC : Continuous v) (UC : Continuous U) (VC : Continuous V) :
      Continuous (fun x=>form (profile B C (t x)) (u x) (v x) (U x) (V x)) :=
    (((X1.mul uC).mul UC).add (XY.mul ((uC.mul VC).add (vC.mul UC)))).add ((Y2.mul vC).mul VC)
  exact ⟨G _ _ _ _ (Real.continuous_cos.comp H) (Real.continuous_sin.comp H) (Real.continuous_cos.comp H) (Real.continuous_sin.comp H),G _ _ _ _ (Real.continuous_sin.comp H).neg (Real.continuous_cos.comp H) (Real.continuous_sin.comp H).neg (Real.continuous_cos.comp H),
    G _ _ _ _ (Real.continuous_cos.comp H) (Real.continuous_sin.comp H) (Real.continuous_sin.comp H).neg (Real.continuous_cos.comp H)⟩

theorem determinant_joint {X : Type*} [TopologicalSpace X] (B C : Plane) {η t θ : X→ℝ}
    (E : Continuous η) (T : Continuous t) (H : Continuous θ) :
    Continuous (fun x=>determinant B C (η x) (t x) (θ x)) := by
  obtain ⟨r,p,w⟩:=components B C t θ T H
  have J:=E.mul (T.pow 2)
  exact ((continuous_const.add ((J.mul (T.pow 2)).mul r)).mul (continuous_const.add (J.mul p))).sub
    (((J.mul T).mul w).pow 2)

theorem compact_positive {X : Type*} [TopologicalSpace X] {K : Set X} (compact : IsCompact K)
    {F : ℝ×X→ℝ} (C : Continuous F) (f0 : ∀y:X,y∈K→0<F (0,y)) :
    ∀ᶠ e:ℝ in 𝓝 0,∀y:X,y∈K→0<F (e,y) := by
  let U : Set (ℝ×X):={w:ℝ×X|0<F w}
  have V : IsOpen U:=isOpen_lt continuous_const C
  have S : ({0}:Set ℝ)×ˢ K ⊆ U := by
    intro w hw; obtain ⟨e,y⟩:=w; obtain rfl : e=0:=hw.1; exact f0 y hw.2
  obtain ⟨a,b,A,_,p,q,h⟩:=generalized_tube_lemma (s:=({0}:Set ℝ)) (t:=K) (n:=U) isCompact_singleton compact V S
  filter_upwards [A.mem_nhds (p (mem_singleton (0:ℝ)))] with e E
  intro y Y; exact h (show (e,y)∈a×ˢb from ⟨E,q Y⟩)

theorem uniform_spacelike (B C : Plane) :
    ∀ᶠ η:ℝ in 𝓝 0,∀x:ℝ×ℝ,x∈rectangle→0<determinant B C η x.1 x.2 := by
  let d:=fun w:ℝ×(ℝ×ℝ)=>determinant B C w.1 w.2.1 w.2.2
  have e : Continuous (fun x:ℝ×(ℝ×ℝ)=>x.1):=continuous_fst
  have t : Continuous (fun x:ℝ×(ℝ×ℝ)=>x.2.1):=continuous_fst.comp continuous_snd
  have h : Continuous (fun x:ℝ×(ℝ×ℝ)=>x.2.2):=continuous_snd.comp continuous_snd
  have detC : Continuous d:=determinant_joint B C e t h
  have K : IsCompact rectangle := isCompact_Icc.prod isCompact_Icc
  exact compact_positive (F:=d) K detC (fun x _=>by simp [d,determinant,gram])

theorem rational (B C : Plane) {η t θ : ℝ} (T : 0<t) (H : 0≤determinant B C η t θ) :
    raw B C η t θ=η*regular B C η t θ := by
  let v:=sqrt (determinant B C η t θ)
  have s : v^2=determinant B C η t θ:=sq_sqrt H
  have h : 0<1+v:=by dsimp [v]; positivity
  let A:=profile B C t
  change (v-1)/t^2=η*((t^2*rr A θ+pp A θ+η*t^4*(rr A θ*pp A θ-(rp A θ)^2))/(1+v))
  have D : (v-1)*(1+v)=(1+η*t^2*t^2*rr A θ)*(1+η*t^2*pp A θ)-(η*t^2*t*rp A θ)^2-1 := by
    calc _ = v^2-1 := by ring
         _ = _ := by rw [s]; rfl
  field_simp [T.ne',h.ne']; linear_combination (norm:=ring_nf) D

theorem regular_joint (B C : Plane) : Continuous (fun p:(ℝ×ℝ)×ℝ=>regular B C p.1.1 p.1.2 p.2) := by
  let η:=fun p:(ℝ×ℝ)×ℝ=>p.1.1
  let t:=fun p:(ℝ×ℝ)×ℝ=>p.1.2
  let θ:=fun p:(ℝ×ℝ)×ℝ=>p.2
  have E : Continuous η:=continuous_fst.comp continuous_fst
  have T : Continuous t:=continuous_snd.comp continuous_fst
  have H : Continuous θ:=continuous_snd
  obtain ⟨r,p,w⟩:=components B C t θ T H
  have D:=determinant_joint B C E T H
  have l:=((T.pow 2).mul r).add p
  have q:=(E.mul (T.pow 4)).mul ((r.mul p).sub (w.pow 2))
  exact (l.add q).div (continuous_const.add D.sqrt) (fun _=>ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _)))

#print axioms uniform_spacelike
#print axioms rational
end AdS4CFT3.BulkDiskModular.Maxwell.DiskShear
