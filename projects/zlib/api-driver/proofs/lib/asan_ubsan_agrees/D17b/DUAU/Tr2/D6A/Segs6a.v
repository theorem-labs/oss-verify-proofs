(*                        (api r2         , ASAN+UBSAN pin                     , lps         ):                           ,                
   11-15 ASan+UBSan text D17b/Both/D6A/Segs6a.v (            unreplayed edition, md5                                 ) by                    e1: module paths
   only (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpFrame, USpInv -> DU/Tr2/PSpFrame, PSpInv). Image values: see
   the RETARGET notes below this header (none yet = the 11-15 values). *)
(*           (ASan line, statement layer part 1,           ): the ASan twin of             Every ASan zlib walk (the
   D6U / J6U / I6U twins on the dsl ASan image) reads the image through [s6a_segs], with addresses from DUA/AddrAU. *)
From Stdlib Require Import NArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType RiscvSemantics.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Definition s6a_segs : list Segment := DAUImg.psegs.
Definition s6a_rom : word -> option byte := seg_rom s6a_segs.
End FXG.
Global Strategy 200 [s6a_segs s6a_rom].
