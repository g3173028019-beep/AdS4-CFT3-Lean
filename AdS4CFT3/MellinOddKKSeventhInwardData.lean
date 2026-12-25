import AdS4CFT3.MellinOddKKSeventhLocalCompletion
/-!
# Independent numeric proposals and the memory-bounded check used for each

The proposals were computed by the packed integer ladder. Validation
uses the separately proved equivalent original integer Mack trial, so
the kernel need not keep the large random-access ladder frame alive.
-/
namespace AdS4CFT3.MellinOddKKSeventhInwardData
open MellinOddKKSeventhLocalCompletion (patch Test)
theorem certify {p q l:ℕ} {x:Fin 5→ℚ}
    (h:MellinOddKKHigherRowCertificate.trial (patch p x) p q l=patch p x q l):
    Test p x q l:=(MellinOddKKPackedSixthReplay.read_eq ..).trans h
def row3:Fin 5→ℚ:=![817309/31339,1582919/37851,747414819/12806255,220684747925/3296330037,12608026259/356745675]
def row47:Fin 5→ℚ:=![1059201241605431449/12914868359250,515476679320159921/558303273000,3045975017154150627/379094815000,9590981931194028920716/182960635089375,3742284603609337996/24596017875]
end AdS4CFT3.MellinOddKKSeventhInwardData
