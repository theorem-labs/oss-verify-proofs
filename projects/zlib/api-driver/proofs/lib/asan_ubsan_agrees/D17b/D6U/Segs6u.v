(*              (Part D, B3 stage 0,           ): example_flush's D6U representation (DS6u ...) re-bound to the dsl
   image. [s6u_segs] was the old ubsan image's loaded segments; it is now DUImg.psegs, the build the bundle
   picks (builds/{issued,b021314}), so every D6U statement reads the dsl image with no text change. *)
From Stdlib Require Import NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType RiscvSemantics.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Definition s6u_segs : list Segment := DUImg.psegs.
Definition s6u_rom : word -> option byte := seg_rom s6u_segs.
End FXG.
Global Strategy 200 [s6u_segs s6u_rom].
