(*         2026-10-30 (P deflate kit (0)): the P twin of D6S/Segs6 on the dsl plain image. D6P names the segment
   list DPImg.psegs directly (as mmap-port's DP/Zd/DS6p does, so DS6p's facts apply with no conversion); only the rom
   view gets a name here. NEW. *)
From Stdlib Require Import NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType RiscvSemantics.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.
Definition s6p_rom : word -> option byte := seg_rom DPImg.psegs.
End FXG.
Global Strategy 200 [s6p_rom].
