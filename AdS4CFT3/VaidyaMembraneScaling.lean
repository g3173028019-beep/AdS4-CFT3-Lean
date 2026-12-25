import AdS4CFT3.VaidyaDiskEFMetric

/-!
# Leading membrane density from a macroscopic AdS₄ HRT graph

In the final planar Schwarzschild region, dilate boundary time and both
planar coordinates by Λ but keep the EF bulk depth z=b ζ finite. The
quadratic correction in ζ_y and both order-1/Λ corrections are retained
in the exact Lorentzian Gram. Their disappearance is proved by a limit,
not by dropping radial derivatives in the area functional.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.VaidyaMembrane
open AdS4CFT3.AnnularRT AdS4CFT3.AnnularHRT AdS4CFT3.VaidyaDisk

def vector (dv dx dy dz : ℝ) : Event := ⟨dv,⟨dx,dy,dz⟩⟩
def slabPoint (K b : ℝ) (X Z : ℝ→ℝ→ℝ) (t y : ℝ) := vector (K*t) (K*X t y) (K*y) (b*Z t y)
def slabT (K b u A : ℝ) := vector K (K*u) 0 (b*A)
def slabY (K b p B : ℝ) := vector 0 (K*p) K (b*B)

theorem physical_slab_jets {X Z : ℝ→ℝ→ℝ} {t y u p A B : ℝ} (K b : ℝ)
    (XT : HasDerivAt (fun τ=>X τ y) u t) (XY : HasDerivAt (X t) p y)
    (ZT : HasDerivAt (fun τ=>Z τ y) A t) (ZY : HasDerivAt (Z t) B y) :
    EventVelocityAt (fun τ=>slabPoint K b X Z τ y) (slabT K b u A) t ∧
      EventVelocityAt (slabPoint K b X Z t) (slabY K b p B) y := by
  exact ⟨⟨⟨XT.const_mul K,hasDerivAt_const t _,ZT.const_mul b⟩,by change HasDerivAt (fun x:ℝ=>K*x) K t; simpa using (hasDerivAt_id' t).const_mul K⟩,
    ⟨⟨XY.const_mul K,by change HasDerivAt (fun x:ℝ=>K*x) K y; simpa using (hasDerivAt_id' y).const_mul K,ZY.const_mul b⟩,hasDerivAt_const y _⟩⟩

def leadingSquare (ζ u p : ℝ) := u^2-(1-ζ^3)*(1+p^2)
def correctedSquare (e ζ u p A B : ℝ) :=
  leadingSquare ζ u p+2*e*(u*p*B-A*(1+p^2))-e^2*B^2
def slabArea (K b ζ u p A B : ℝ) :=
  efArea (fun _=>1/b^3) 1 (vector 0 0 0 (b*ζ)) (slabT K b u A) (slabY K b p B)
def localRate (ζ v : ℝ) := sqrt (ζ^3-1+v^2)/ζ^2
def normalSpeed (u p : ℝ) := u/sqrt (1+p^2)

theorem slab_gram (X : Event) {K b ζ : ℝ} (Z : X.spatial.z=b*ζ) (K0 : K≠0) (b0 : b≠0) (u p A B : ℝ) :
    let g := efInner (fun _=>1/b^3) 1 X
    g (slabT K b u A) (slabT K b u A)*g (slabY K b p B) (slabY K b p B)-
    g (slabT K b u A) (slabY K b p B)^2=
      K^4*correctedSquare (b/K) ζ u p A B/((b*ζ)^2)^2 := by
  unfold efInner slabT slabY vector efBlackening correctedSquare leadingSquare; dsimp; rw [Z]
  by_cases z0 : ζ=0
  · simp [z0]
  · field_simp [K0,b0,z0]; ring

theorem slab_density_exact {K b ζ : ℝ} (K0 : K≠0) (b0 : b≠0) (u p A B : ℝ) :
    slabArea K b ζ u p A B=K^2*sqrt (correctedSquare (b/K) ζ u p A B)/(b*ζ)^2 := by
  unfold slabArea efArea; rw [slab_gram _ rfl K0 b0]
  rw [show K^4*correctedSquare (b/K) ζ u p A B/((b*ζ)^2)^2=
      (K^2/(b*ζ)^2)^2*correctedSquare (b/K) ζ u p A B by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq (div_nonneg (sq_nonneg _) (sq_nonneg _))]; ring

theorem rate_geometry {ζ : ℝ} (u p : ℝ) :
    sqrt (leadingSquare ζ u p)=sqrt (1+p^2)*sqrt (ζ^3-1+(normalSpeed u p)^2) := by
  have d : 0<1+p^2 := by positivity
  rw [←sqrt_mul d.le]
  congr 1; unfold leadingSquare normalSpeed
  rw [div_pow,sq_sqrt d.le]
  field_simp [d.ne']; ring

theorem macroscopic_slab_density {b ζ : ℝ} (b0 : 0<b) (u p A B : ℝ) :
    Tendsto (fun K=>slabArea K b ζ u p A B/K^2) atTop
      (𝓝 (sqrt (1+p^2)*localRate ζ (normalSpeed u p)/b^2)) := by
  have e : Tendsto (fun K:ℝ=>b/K) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul b
  have C : Continuous (fun e:ℝ=>sqrt (correctedSquare e ζ u p A B)/(b*ζ)^2) := by
    unfold correctedSquare; fun_prop
  have L := ((C.continuousAt (x:=0)).tendsto.comp e)
  have V : sqrt (correctedSquare 0 ζ u p A B)/(b*ζ)^2=sqrt (1+p^2)*localRate ζ (normalSpeed u p)/b^2 := by
    have h : correctedSquare 0 ζ u p A B=leadingSquare ζ u p := by simp [correctedSquare]
    rw [h,rate_geometry]; unfold localRate; ring
  rw [V] at L; apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with K K0
  rw [slab_density_exact K0.ne' b0.ne']; dsimp only [Function.comp_apply]
  field_simp [K0.ne'] <;> ring

theorem spacelike_eventually {b ζ u p : ℝ} (Q : 0<leadingSquare ζ u p) (A B : ℝ) :
    ∀ᶠ K:ℝ in atTop,0<correctedSquare (b/K) ζ u p A B := by
  have e : Tendsto (fun K:ℝ=>b/K) atTop (𝓝 0) := by simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul b
  have C : Continuous (fun e:ℝ=>correctedSquare e ζ u p A B) := by unfold correctedSquare; fun_prop
  have L := ((C.continuousAt (x:=0)).tendsto.comp e)
  have z : correctedSquare 0 ζ u p A B=leadingSquare ζ u p := by simp [correctedSquare]
  exact L.eventually (Ioi_mem_nhds (z.symm ▸ Q))

#print axioms macroscopic_slab_density
end AdS4CFT3.VaidyaMembrane
