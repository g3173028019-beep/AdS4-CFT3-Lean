import AdS4CFT3.TwistedFlavorShortHandleMass
/-!
# No destructive sign between short-range vector and matter weights

For any two physical angular marks x,y, *all four* charged phases are
at least as far from the singular direction as the same-node vector
phase |x−y|. The comparison holds pointwise at each radial separation,
not merely after integrating or averaging. The independent integrated
mass has an explicit sharp positive lower bound attained by opposite
endpoint marks.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Complex Finset Set Filter MeasureTheory Chamber Chamber.Homotopy Independent Baryonic Physical RadialBethe
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def endpointMass (p:Region) : ℝ := (Real.pi*(p.α+p.β)-(p.α-p.β)^2)/2

theorem marks_window {p:Region} {x y:ℝ}
    (hx:x∈Icc (lower p/2) (upper p/2)) (hy:y∈Icc (lower p/2) (upper p/2)) :
    x+y∈Icc (lower p) (upper p) ∧ |y-x|≤Real.pi/2 ∧
      |y-x|≤upper p-(x+y) ∧ |y-x|≤x+y-lower p := by
  obtain ⟨lx,ux⟩:=hx;obtain ⟨ly,uy⟩:=hy
  have lo : -(Real.pi/2)≤lower p := by unfold lower;linarith [p.α0]
  have hi : upper p≤Real.pi/2 := by unfold upper;linarith [p.β0]
  constructor
  · exact ⟨by linarith,by linarith⟩
  constructor
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  constructor <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem physical_phase_interlacing {p:Region} {x y:ℝ}
    (hx:x∈Icc (lower p/2) (upper p/2)) (hy:y∈Icc (lower p/2) (upper p/2)) :
    let q:=x+y
    let I:=Icc |y-x| (2*Real.pi-|y-x|)
    aMinus p q∈I ∧ aPlus p q∈I ∧ cPlus p q∈I ∧ cMinus p q∈I := by
  obtain ⟨_,_,u,l⟩:=marks_window hx hy
  dsimp only
  unfold upper at u;unfold lower at l
  simp only [aMinus,aPlus,cPlus,cMinus,Set.mem_Icc]
  constructor
  · constructor <;> linarith only [u,l,p.α0,p.β0,p.total]
  constructor
  · constructor <;> linarith only [u,l,p.α0,p.β0,p.total]
  constructor <;> constructor <;> linarith only [u,l,p.α0,p.β0,p.total]

theorem cosine_chord_order {d θ:ℝ} (D:0≤d) (T:θ∈Icc d (2*Real.pi-d)) :
    Real.cos θ≤Real.cos d := by
  by_cases side : θ≤Real.pi
  · exact Real.strictAntiOn_cos.antitoneOn ⟨D,T.1.trans side⟩ ⟨D.trans T.1,side⟩ T.1
  · have h : 2*Real.pi-θ∈Icc 0 Real.pi := ⟨by linarith [T.2],by linarith⟩
    have b : d≤2*Real.pi-θ := by linarith [T.2]
    have e := Real.strictAntiOn_cos.antitoneOn ⟨D,b.trans h.2⟩ h b
    simpa only [Real.cos_two_pi_sub] using e

theorem disk_node_order {θ d:ℝ} (T:θ∈Icc |d| (2*Real.pi-|d|)) (s:ℝ) :
    ‖node d (-s)‖≤‖node θ (-s)‖ := by
  have c := cosine_chord_order (abs_nonneg d) T
  rw [Real.cos_abs] at c
  have sqform (x:ℝ) : ‖node x (-s)‖^2=1+(Real.exp (-s))^2-2*Real.exp (-s)*Real.cos x := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,node_re,node_im]
    nlinarith only [congrArg (fun a:ℝ=>(Real.exp (-s))^2*a) (Real.sin_sq_add_cos_sq x)]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sqform,sqform]
  nlinarith only [mul_le_mul_of_nonneg_left c (Real.exp_pos (-s)).le]

theorem physical_pair_kernel_nonneg {p:Region} {x y s:ℝ}
    (hx:x∈Icc (lower p/2) (upper p/2)) (hy:y∈Icc (lower p/2) (upper p/2))
    (hz:node (y-x) (-s)≠0) : 0≤pairDiskKernel p (x+y) (y-x) s := by
  obtain ⟨a,b,c,d⟩:=physical_phase_interlacing hx hy
  have L {θ:ℝ} (T:θ∈Icc |y-x| (2*Real.pi-|y-x|)) :=
    Real.log_le_log (norm_pos_iff.mpr hz) (disk_node_order T s)
  unfold pairDiskKernel chiralLog
  linarith only [L a,L b,L c,L d]

theorem genuine_disk_pair_nonneg {N k:ℕ} {p:Region} {w:Point N} {η:ℝ}
    (hk:0<k) (S:State p (levelTime k hk) η w) {i j:Fin N} (ij:i≠j) :
    0≤genuineDiskPair p w i j :=
  physical_pair_kernel_nonneg ⟨(Baryonic.angles S i).1.le,(Baryonic.angles S i).2.le⟩
    ⟨(Baryonic.angles S j).1.le,(Baryonic.angles S j).2.le⟩ (short_vector_nz hk S ij)

theorem ordered_mass_min {p:Region} {x y:ℝ}
    (hx:x∈Icc (lower p/2) (upper p/2)) (hy:y∈Icc (lower p/2) (upper p/2)) (xy:x≤y) :
    endpointMass p≤handleMass p (x+y) (y-x) := by
  have d := sub_nonneg.mpr xy
  have A:0≤2*Real.pi-4*y := by have h := hy.2;unfold upper at h;linarith [p.β0,Real.pi_pos]
  have B:0≤2*Real.pi+4*(lower p/2) := by unfold lower;linarith [p.α0,Real.pi_pos]
  have h := add_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) A) (mul_nonneg (sub_nonneg.mpr hy.2) B)
  unfold endpointMass handleMass
  rw [abs_of_nonneg d]
  unfold lower upper at h
  linarith only [h]

theorem physical_mass_min {p:Region} {x y:ℝ}
    (hx:x∈Icc (lower p/2) (upper p/2)) (hy:y∈Icc (lower p/2) (upper p/2)) :
    endpointMass p≤handleMass p (x+y) (y-x) := by
  rcases le_total x y with h|h
  · exact ordered_mass_min hx hy h
  · have H:=ordered_mass_min hy hx h
    simpa only [handleMass,add_comm y x,abs_sub_comm x y,sub_sq_comm x y] using H

theorem endpoint_positive {p:Region} (h:0<p.α+p.β) : 0<endpointMass p := by
  have a := mul_nonneg p.α0 p.β0
  have t := mul_pos h (sub_pos.mpr p.total)
  unfold endpointMass;nlinarith only [a,t]

theorem mark_chord_penalty (p:Region) (q d:ℝ) :
    handleMass p q d=handleMass p q 0 - |d| *(2*Real.pi-|d|) := by
  simp only [handleMass,abs_zero,zero_pow,zero_mul,mul_zero,sub_zero,add_zero]
  nlinarith only [sq_abs d]

theorem actual_slope_kernel_integrable {p:Region} {x y:ℝ}
    (hp:0<p.α+p.β) (hx:x∈Icc (lower p/2) (upper p/2)) (hy:y∈Icc (lower p/2) (upper p/2)) :
    IntegrableOn (pairDiskKernel p (x+y) (y-x)) (Ioi 0) := by
  have M:=marks_window hx hy
  have e:=physical_kernel_mass M.1 (M.2.1.trans (by linarith [Real.pi_pos]))
  by_contra no
  rw [integral_undef no] at e
  linarith only [e,endpoint_positive hp,physical_mass_min hx hy]

#print axioms genuine_disk_pair_nonneg
#print axioms actual_slope_kernel_integrable
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
