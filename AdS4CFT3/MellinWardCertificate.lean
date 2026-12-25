import AdS4CFT3.MellinWardAlgebra
namespace AdS4CFT3.MellinWardCertificate
open MellinWard MellinWardAlgebra
noncomputable section
/-- Nonzero denominators on the generic Mellin sheet. -/
structure Chart (s t u:ℂ) : Prop where
  eqn : s+t+u=4
  sm4 : s-4≠0
  sm2 : s-2≠0
  sp0 : s≠0
  sp2 : s+2≠0
  tm4 : t-4≠0
  tm2 : t-2≠0
  tp0 : t≠0
  tp2 : t+2≠0
  up0 : u≠0
  up1 : u+1≠0
  up2 : u+2≠0
  up3 : u+3≠0
  up4 : u+4≠0
  up6 : u+6≠0
theorem chart {s t u:ℂ} (h:s+t+u=4) (gs:good s) (gt:good t) (gu:good u) : Chart s t u:=by
  constructor
  · exact h
  · simpa [sub_eq_add_neg] using gne gs (-4)
  · simpa [sub_eq_add_neg] using gne gs (-2)
  · simpa [sub_eq_add_neg] using gne gs (0)
  · simpa [sub_eq_add_neg] using gne gs (2)
  · simpa [sub_eq_add_neg] using gne gt (-4)
  · simpa [sub_eq_add_neg] using gne gt (-2)
  · simpa [sub_eq_add_neg] using gne gt (0)
  · simpa [sub_eq_add_neg] using gne gt (2)
  · simpa [sub_eq_add_neg] using gne gu (0)
  · simpa [sub_eq_add_neg] using gne gu (1)
  · simpa [sub_eq_add_neg] using gne gu (2)
  · simpa [sub_eq_add_neg] using gne gu (3)
  · simpa [sub_eq_add_neg] using gne gu (4)
  · simpa [sub_eq_add_neg] using gne gu (6)

macro "ward_expand0" : tactic => `(tactic|
  norm_num [alg₀,shifted,tensor,a00,a10,a11,a20,down,up,r10,r11,r20,g,v])
macro "ward_expand1" : tactic => `(tactic|
  norm_num [alg₁,shifted,tensor,b00,b01,b02,a10,a11,a20,down,up,r10,r11,r20,g,v])

set_option maxRecDepth 16384 in
set_option maxHeartbeats 25000000 in
theorem branch0 (s t u b X Y Z e:ℂ) (C:Chart s t u) : alg₀ s t u b X Y Z e=0 :=by
  obtain ⟨h,hs4,hs2,hs0,hsp2,ht4,ht2,ht0,htp2,hu0,hu1,hu2,hu3,hu4,hu6⟩:=C
  ward_expand0
  simp only [show s-2+2=s by ring,show s-4+2=s-2 by ring,show t-2+2=t by ring,show t-4+2=t-2 by ring, show u+2+2=u+4 by ring,show u+4+2=u+6 by ring]
  field_simp
  have ht:t=4-s-u:=by linear_combination h
  rw [ht];ring
#print axioms branch0
end
end AdS4CFT3.MellinWardCertificate
