(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU GzipReadFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadFrameAU GzipFetchLookHeadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWKitAU GzipReadFieldsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
Import ListNotations. Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module F:=GzipBulkReadFrameAU.
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).

Local Notation pc n := (wz (AddrAUS.f_gz_read+n)).
Local Notation regs := F.registers.

Lemma clear p dest got remain count top lo R m ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr fc :
  let q:=top-240 in 0<=count<2^31 -> p+248<=lo -> gz_blkA m p -> gz_fpA R p ->
  nrl_geoA 240 top lo -> nrl_fpA R 240 top -> rw_cells image m p [C4 (wz count)] ->
  mem_inv image m -> stk image m lo q ->
  evtF image R (fun ms=>exists mf,
    ms=MS (regs ra (wz q) gp tp t0 t1 t2 p got remain a0 (wz count) a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6)
      fr (pc 844) fc None mf (seg_rom image) /\ rw_cells image mf p [C4 (wz 0)] /\
    munch [(p,p+4)] m mf /\ wmono image m mf /\ mem_inv image mf /\ stk image mf lo q)
    (MS (regs ra (wz q) gp tp t0 t1 t2 p got remain a0 a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6)
      fr (pc 828) fc None m (seg_rom image)).
Proof.
  intros q width floor (AL & SZ & RV) (FPB & FPS) (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) have MI ST.
  pose proof (munch_refl [(p,p+4)] m) as MU. pose proof (wmono_refl image m) as WM.
  unfold q,HIGHMEM_LO,regs in *. GzipReadFieldsAU.gr_sv p AL SZ RV FPS. GzipReadFieldsAU.first_shadow SZ SV.
  do 2 zstep. if_false. zstep. rewrite (sx32_small count) by lia. zstep.
  unfold id in ESV;subst SV. apply evtF_done;eexists;split;[reflexivity|].
  exact (conj have (conj MU (conj WM (conj MI ST)))).
Qed.

Lemma spill p dest got remain count old top lo R m ra gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr fc :
  let q:=top-240 in 0<=count<2^31 -> nrl_geoA 240 top lo -> nrl_fpA R 240 top ->
  rw_cells image m (q+132) [C4 old] -> mem_inv image m -> stk image m lo q ->
  evtF image R (fun ms=>exists mf,
    ms=MS (regs ra (wz q) gp tp t0 t1 t2 p got remain a0 (wz count) a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6)
      fr (pc 544) fc None mf (seg_rom image) /\ rw_cells image mf (q+132) [C4 (wz count)] /\
    munch [(q+132,q+136)] m mf /\ wmono image m mf /\ mem_inv image mf /\ stk image mf lo q)
    (MS (regs ra (wz q) gp tp t0 t1 t2 p got remain a0 (wz count) a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6)
      fr (pc 844) fc None m (seg_rom image)).
Proof.
  intros q width (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) amount MI ST.
  pose proof (munch_refl [(q+132,q+136)] m) as MU. pose proof (wmono_refl image m) as WM.
  unfold q,HIGHMEM_LO,regs in *. do 2 zstep.
  apply evtF_done;eexists;split;[reflexivity|]. exact (conj amount (conj MU (conj WM (conj MI ST)))).
Qed.
