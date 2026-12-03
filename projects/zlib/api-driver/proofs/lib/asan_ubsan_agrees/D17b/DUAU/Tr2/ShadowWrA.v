(*                        (api r2         , ASAN+UBSAN pin                     , lps         ):                          ,                
   11-15 ASan+UBSan text D17b/Both/DUA/ShadowWrA.v (            unreplayed edition, md5                                 ) by                    e1: module paths
   only (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpFrame, USpInv -> DU/Tr2/PSpFrame, PSpInv). Image values: see
   the RETARGET notes below this header (none yet = the 11-15 values). *)
(*           (ASan statement layer,           ): WRITE permission on shadow bytes. ShadowA's shz / shz0 are read facts
   (u8ro); every ASan prologue and epilogue also STORES shadow bytes (its frame's redzone pattern, f8 / 00 for a local
   leaving / entering scope, f5 on a fake frame's release), and Part D's store tactic needs the bytes writable
   (Lib.Mem.wr_at). [shw m a n]: the shadow bytes covering [a, a + n) are writable. [stk_shw]: the same for the stack a
   callee may use (StackA's window). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
Local Open Scope Z_scope.

Section WithSegs.
Variable segs : list Segment.

Definition shw (m : word -> option byte) (a n : Z) : Prop :=
  wr_at segs m (shadow_of a) (Z.of_nat (nshz a n)).

Definition stk_shw (m : word -> option byte) (sp STK : Z) : Prop :=
  shw m (sp - STK) STK.

End WithSegs.
