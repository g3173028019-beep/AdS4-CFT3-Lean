import AdS4CFT3.D4FluxM2TorusFirstIntegral

/-! # The two sheets of an actual closed giant-torus meridian

Fix positive w and a first-integral level C. Below the critical level
there is no interior polar angle; at the critical point only the single
equatorial radius; above it exactly two equatorial radii enclose a compact
interval. Inside it the upper and lower arcs θ=asin(A) and π−asin(A)
are distinct and meet at both endpoints. The level is regular, including
the latitude turning point. These statements describe the actual meridian
set, without assuming differentiability of a globally single-valued r(θ). -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusMeridian
open Real Set
open D4FluxM2TorusFirstIntegral
theorem strict_min {w:ℝ} (h:0<w) {x:ℝ} (n:x≠pivot w) : shape w (pivot w)<shape w x := by
  obtain ⟨d,a⟩:=branches h
  rcases lt_or_gt_of_ne n with l|r
  · exact d l.le self_mem_Iic l
  · exact a self_mem_Ici r.le r
theorem disks {w C:ℝ} (h:0<w) (p:shape w (pivot w)<C) :
    ∃l u:ℝ,l<pivot w ∧ pivot w<u ∧ shape w l=C ∧ shape w u=C ∧
       (∀x,shape w x=C ↔ x=l ∨ x=u) ∧ (∀x,shape w x<C ↔ l<x ∧ x<u) := by
  let a:=min (pivot w-1) (-C-1)
  let b:=max (pivot w+1) (2*w*(C+1))
  have al:a<pivot w:=lt_of_le_of_lt (min_le_left ..) (by linarith)
  have ub:pivot w<b:=lt_of_lt_of_le (by linarith : pivot w<pivot w+1) (le_max_left ..)
  have la:C<shape w a:=by have l:=min_le_right (pivot w-1) (-C-1);have z: a≤ -C-1:=l;linarith [(tails h a).1]
  have rb:C<shape w b:=by
    have z:2*w*(C+1)≤b:=le_max_right ..
    have wpos:0<2*w:=by positivity
    have v:C+1≤b/(2*w):=(le_div_iff₀ wpos).mpr (by linarith only [z])
    linarith [(tails h b).2]
  obtain ⟨l,lr,leq⟩:=intermediate_value_Icc' al.le (shape_continuous w).continuousOn (show C∈Icc _ _ from ⟨p.le,la.le⟩)
  obtain ⟨u,ur,ueq⟩:=intermediate_value_Icc ub.le (shape_continuous w).continuousOn (show C∈Icc _ _ from ⟨p.le,rb.le⟩)
  have left:l<pivot w:=lt_of_le_of_ne lr.2 (fun eq=>by rw [eq] at leq;linarith)
  have right:pivot w<u:=lt_of_le_of_ne ur.1 (fun eq=>by rw [←eq] at ueq;linarith)
  obtain ⟨down,up⟩:=branches h
  refine ⟨l,u,left,right,leq,ueq,?_,?_⟩
  · intro x;constructor
    · intro eq
      rcases le_total x (pivot w) with low|hi
      · exact Or.inl (down.injOn low left.le (eq.trans leq.symm))
      · exact Or.inr (up.injOn hi right.le (eq.trans ueq.symm))
    · rintro (rfl|rfl) <;>assumption
  · intro x;constructor
    · intro lo
      constructor
      · by_contra! v;have z:=down.antitoneOn (v.trans left.le) left.le v;linarith
      · by_contra! v;have z:=up.monotoneOn right.le (right.le.trans v) v;linarith
    · rintro ⟨lx,xu⟩
      rcases le_total x (pivot w) with low|hi
      · exact (down left.le low lx).trans_eq leq
      · exact (up hi right.le xu).trans_eq ueq

def lies (w C x θ:ℝ):Prop:=0<θ ∧ θ<π ∧ sin θ=amplitude w C x
def northAngle (w C x:ℝ):ℝ:=arcsin (amplitude w C x)
def southAngle (w C x:ℝ):ℝ:=π-northAngle w C x
theorem amplitude_le (w C x:ℝ):amplitude w C x≤1 ↔ shape w x≤C := by
  rw [amplitude,Real.exp_le_one_iff,sub_nonpos]
theorem amplitude_eq (w C x:ℝ):amplitude w C x=1 ↔ shape w x=C := by
  rw [amplitude,Real.exp_eq_one_iff,sub_eq_zero]
theorem exists_latitude (w C x:ℝ): (∃θ:ℝ,lies w C x θ) ↔ shape w x≤C := by
  constructor
  · rintro ⟨θ,_,_,H⟩;apply (amplitude_le ..).mp;rw [←H];exact sin_le_one _
  · intro H
    have pos:0<amplitude w C x:=exp_pos _
    have le:amplitude w C x≤1:=(amplitude_le ..).mpr H
    refine ⟨northAngle w C x,Real.arcsin_pos.mpr pos,?_,Real.sin_arcsin (by linarith) le⟩
    exact (arcsin_le_pi_div_two _).trans_lt (by linarith [Real.pi_pos])
theorem no_meridian {w C:ℝ} (h:0<w) (bad:C<shape w (pivot w)) : ¬∃x θ,lies w C x θ := by
  rintro ⟨x,θ,p⟩;have q:=(exists_latitude ..).mp ⟨θ,p⟩;linarith [lower h x]
theorem critical {w x θ:ℝ} (h:0<w) (p:lies w (shape w (pivot w)) x θ) :
    x=pivot w ∧ θ=π/2 := by
  have e:=(exists_latitude ..).mp ⟨θ,p⟩
  have eq:x=pivot w:=by by_contra z;linarith [strict_min h z]
  refine ⟨eq,?_⟩
  have sn:sin θ=1:=p.2.2.trans ((amplitude_eq ..).mpr (by rw [eq]))
  rcases le_total θ (π/2) with lo|hi
  · rw [←Real.arcsin_sin (by linarith [p.1,Real.pi_pos]) lo,sn,arcsin_one]
  · have z:=Real.arcsin_sin (x:=π-θ) (by linarith [p.2.1,Real.pi_pos]) (by linarith)
    rw [sin_pi_sub,sn,arcsin_one] at z;linarith
theorem arcs {w C x:ℝ} (e:shape w x≤C) : lies w C x (northAngle w C x) ∧ lies w C x (southAngle w C x) := by
  have pos:0<amplitude w C x:=exp_pos _
  have n0:0<northAngle w C x:=arcsin_pos.mpr pos
  have n1:northAngle w C x≤π/2:=arcsin_le_pi_div_two _
  have p:=Real.pi_pos
  have sn:sin (northAngle w C x)=amplitude w C x:=sin_arcsin (by linarith) ((amplitude_le ..).mpr e)
  refine ⟨⟨n0,by linarith,sn⟩,?_⟩
  unfold southAngle;exact ⟨by linarith,by linarith,by rw [sin_pi_sub,sn]⟩
theorem all_points {w C x θ:ℝ} (p:lies w C x θ) :
    θ=northAngle w C x ∨ θ=southAngle w C x := by
  rcases le_total θ (π/2) with lo|hi
  · left;unfold northAngle;rw [←p.2.2,arcsin_sin (by linarith [p.1,Real.pi_pos]) lo]
  · right
    have z:=arcsin_sin (x:=π-θ) (by linarith [p.2.1,Real.pi_pos]) (by linarith)
    rw [sin_pi_sub,p.2.2] at z;unfold southAngle northAngle;linarith
theorem meeting {w C x:ℝ} (H:shape w x≤C) :
    northAngle w C x=southAngle w C x ↔ shape w x=C := by
  constructor
  · intro eq
    have e:northAngle w C x=π/2:=by unfold southAngle at eq;linarith
    have sn:=(arcs H).1.2.2;rw [e,sin_pi_div_two] at sn
    exact (amplitude_eq ..).mp sn.symm
  · intro eq;have a:=(amplitude_eq ..).mpr eq
    simp [northAngle,southAngle,a];ring
theorem regular {w C x θ:ℝ} (h:0<w) (H:shape w (pivot w)<C) (p:lies w C x θ) :
    slope w x≠0 ∨ cos θ≠0 := by
  by_contra! ne
  have x0:=(slope_zero h).mp ne.1
  have sq:=Real.sin_sq_add_cos_sq θ;rw [ne.2] at sq
  have sp:=sin_pos_of_pos_of_lt_pi p.1 p.2.1
  have sn:sin θ=1:=by nlinarith
  have eq:=(amplitude_eq ..).mp (p.2.2.symm.trans sn)
  rw [x0] at eq;linarith
end AdS4CFT3.D4FluxM2TorusMeridian
#print axioms AdS4CFT3.D4FluxM2TorusMeridian.disks
#print axioms AdS4CFT3.D4FluxM2TorusMeridian.regular
