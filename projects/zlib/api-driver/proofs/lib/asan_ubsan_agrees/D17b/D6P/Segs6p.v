(*                    (P deflate kit (0)): the P twin of           on the dsl plain image. D6P names the segment
   list DPImg.psegs directly (as mmap-port's DP/Zd/DS6p does, so DS6p's facts apply with no conversion); only the rom
   view gets a name here. NEW. *)
From Stdlib Require Import NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType RiscvSemantics.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Definition s6p_rom : word -> option byte := seg_rom DPImg.psegs.
End FXG.
Global Strategy 200 [s6p_rom].
