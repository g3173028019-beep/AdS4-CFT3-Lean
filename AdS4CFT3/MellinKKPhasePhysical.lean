import AdS4CFT3.MellinKKPhaseLimit
/-! # The Gamma-normalized holographic cut converges to the 11D angular law -/
namespace AdS4CFT3.MellinKKPhasePhysical
open Real Finset Filter MellinEvenKKR4Physical MellinEvenKKR4Sum MellinEvenKKConvolution
open scoped Topology
noncomputable section
def cut (k:ℝ)(m:ℕ)(f:C(ℝ,ℝ)):ℝ:=(∑b∈range (m+1),
    treeΓ b (ch b) (ch m) k^2/(8*freeΓ (ch b) (ch m))*f (MellinKKPhaseFold.q m b))/coefficient k m
theorem reduction (k:ℝ)(hk:0<k)(m:ℕ)(f:C(ℝ,ℝ)):cut k m f=MellinKKPhaseFold.physical m f:=by
  let c:ℝ:=(C₄ k)^2/8*(factor m:ℝ)
  have eq (b:ℕ)(h:b≤m):treeΓ b (ch b) (ch m) k^2/(8*freeΓ (ch b) (ch m))=
      c*MellinKKPhaseFold.w m b:=by
    rw [tree_real _ _ h,free_real _ _ h]
    have e:=congrArg (fun v:ℚ=>(v:ℝ)) (each m b);push_cast at e
    unfold c MellinKKPhaseFold.w
    rw [show (C₄ k*(four m b:ℝ))^2/(8*(free m b:ℝ))=(C₄ k)^2/8*((four m b:ℝ)^2/(free m b:ℝ)) by ring,e];ring
  have y:coefficient k m=c*(weight m:ℝ):=by rw [physical];unfold c;push_cast;ring
  have nz:c≠0:=by intro z;have h:=positive k hk m;rw [y,z,zero_mul] at h;exact lt_irrefl _ h
  have z:(∑b∈range (m+1),treeΓ b (ch b) (ch m) k^2/(8*freeΓ (ch b) (ch m))*f (MellinKKPhaseFold.q m b))=
      c*∑b∈range (m+1),MellinKKPhaseFold.w m b*f (MellinKKPhaseFold.q m b):=by
    rw [mul_sum];apply sum_congr rfl;intro b hb
    rw [eq b (by have :=mem_range.mp hb;omega)];ring
  unfold cut MellinKKPhaseFold.physical;rw [z,y,mul_div_mul_left _ _ nz]
theorem normalized_k2 (f:C(ℝ,ℝ)):Tendsto (fun m=>cut 2 m f) atTop (𝓝 (MellinKKPhaseLimit.law f)):=by
  simp_rw [reduction 2 (by norm_num)];exact MellinKKPhaseLimit.phase_space f
#print axioms normalized_k2
end
end AdS4CFT3.MellinKKPhasePhysical
