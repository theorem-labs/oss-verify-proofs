(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU GzipReadFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLookHeadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
Local Notation image:=psegsAUS.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLoopSetupAU.
Module Loop:=GzipFetchLoopSetupAU.
Definition link:=wz (AddrAUS.f_gz_fetch+444).
Theorem enter p sp R m previous gp tp t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
    a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  Loop.registers p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ->
  gz_blkA m p -> gz_fpA R p -> rw_cells image m (p+72) [C4 (wz 0)] ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  evtF image R (fun ms=>ms=MS (mkR link sp gp tp t0 t1 t2 (wz p) c1 (wz p) a1 a2 a3 a4 a5 a6 a7
    c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6) fr (wz AddrAUS.f_gz_look) fc None m (seg_rom image))
    (MS (mkR previous sp gp tp t0 t1 t2 (wz p) c1 a0 a1 a2 a3 a4 a5 a6 a7 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6)
      fr (wz (AddrAUS.f_gz_fetch+324)) fc None m (seg_rom image)).
Proof.
  intros regs (AL & SZ & RV) (FPB & FPS) how RIMG.
  unfold Loop.registers in regs;repeat match type of regs with _ /\ _ => let eq:=fresh "cached" in destruct regs as [eq regs] end;subst.
  unfold HIGHMEM_LO,shadow_of in *;GzipFetchLookHeadAU.shadow_address p AL SZ RV FPS.
  GzipReadFrameA.shz_rd SZ 9. do 2 zstep. if_false. zstep. rewrite (sx32_small 0) by lia.
  zstep. if_true. do 2 zstep. apply evtF_done;reflexivity.
Qed.
