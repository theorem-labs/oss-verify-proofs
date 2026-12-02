(*                             (          for           ): D17b/DUA/Tr2/D6A/Segs6a.v = 11-15 D17b/D6A/Segs6a.v (md5         ) for the r2 ASan pin         , from           's relabel e3; hand reads in its log (                           ). *)
(*           (ASan line, statement layer part 1,           ): the ASan twin of             Every ASan zlib walk (the
   D6U / J6U / I6U twins on the dsl ASan image) reads the image through [s6a_segs], with addresses from DUA/AddrA. *)
From Stdlib Require Import NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType RiscvSemantics.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Definition s6a_segs : list Segment := DAImg.psegs.
Definition s6a_rom : word -> option byte := seg_rom s6a_segs.
End FXG.
Global Strategy 200 [s6a_segs s6a_rom].
