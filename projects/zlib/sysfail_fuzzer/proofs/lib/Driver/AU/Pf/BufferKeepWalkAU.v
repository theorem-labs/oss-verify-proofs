(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Open Scope Z_scope.
Local Notation wz:=(Z_to_bv 64).

Definition entry (file:bool):Z := if file then AddrAUS.f_keep_cap else AddrAUS.f_keep.
Definition limit (file:bool):Z := if file then 16384 else 8192.
Definition allocated file := entry file + if file then 0x40 else 0x48.
Definition copied file := entry file + 0x5c.
Definition save (file:bool) (m:word->option byte) sp (ra s0 s1 s2 s3 s4:word) :=
 exists head, (if file then exists bs,head=CB 8 bs else head=C8 s4) /\ rw_cells psegsAUS m (sp + -48) [head;C8 s3;C8 s2;C8 s1;C8 s0;C8 ra].
Definition input2 (file:bool) p n := if file then wz n else wz p.
Definition input3 (file:bool) n (r:word) := if file then r else wz n.
Definition saved3 (file:bool) p (r:word) := if file then r else wz p.
Definition dst3 (file:bool) p q := if file then wz q else wz p.
Definition dst4 (file:bool) q (r:word) := if file then r else wz q.

Section Keep.
 Context {rc:runConstT}.
 Variable file:bool. Variables (R:footprint) (m:word->option byte) (sp lo v kind p n:Z).
 Variables (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word).
 Variables (fr:bvmap 5 word) (fc:bv 32) (Q:machine_state->Prop).
 Local Notation len := (Z.min n (limit file)).
 Local Notation stack := (sp + -48).
 Let start rx sy r0 r1 b0 b1 b2 b3 p2 p3 p4 :=
    mkR rx sy gp tp t0 t1 t2 r0 r1 b0 b1 b2 b3 a4 a5 a6 a7 p2 p3 p4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
 Let work (rs:bvmap 5 word) (pc:word) mx := MS rs fr pc fc None mx (seg_rom psegsAUS).
 Lemma enter : 0<=n<2^64 -> lo+48<=sp -> sp<=2^64 -> rng R lo (sp-lo) -> stk psegsAUS m lo sp -> mem_inv psegsAUS m ->
  (n=0 -> forall mx,munch [(sp-48,sp)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx -> stk psegsAUS mx lo sp ->
   Q (work (start ra (wz sp) s0 s1 (wz v) (wz kind) (input2 file p n) (input3 file n a3) s2 s3 s4) (ret_pc ra) mx)) ->
  (n<>0 -> forall mx,munch [(sp-48,sp)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx -> stk psegsAUS mx lo stack ->
   save file mx sp ra s0 s1 s2 s3 s4 ->
   evtF psegsAUS R Q (work (start (wz (allocated file)) (wz stack) (wz len) (wz kind) (wz v) (wz len) (input2 file p n) (input3 file n a3)
     (wz v) (saved3 file p s3) s4) (wz AddrAUS.f_dsl_zalloc) mx)) ->
  evtF psegsAUS R Q (work (start ra (wz sp) s0 s1 (wz v) (wz kind) (input2 file p n) (input3 file n a3) s2 s3 s4) (wz (entry file)) m).
 Proof.
  intros N LO HI FP ST MI K0 K1. pose proof (munch_refl [(sp-48,sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  pose proof ST as (L0 & _). 
  destruct file;unfold work,start,save,entry,allocated,limit,input2,input3,saved3 in *;cbn iota in *.
  - zstep. carve_frame 48%nat ST. do 6 zstep. destruct (Z.eq_dec n 0) as [E|E].
    + brF_t Br. clear Br. do 6 zstep. release_frame FR ST sp. zstep. apply evtF_done. apply (K0 E);assumption.
    + brF_f Br. clear Br. do 5 zstep. destruct (Z_lt_dec n 16384) as [lt|ge].
      * brF_t Br. clear Br. do 3 zstep. rewrite Z.min_l in K1 by lia. eapply (K1 E);try assumption. eexists;split;[eexists;reflexivity|exact FR].
      * brF_f Br. clear Br. do 4 zstep. rewrite Z.min_r in K1 by lia. eapply (K1 E);try assumption. eexists;split;[eexists;reflexivity|exact FR].
  - zstep. carve_frame 48%nat ST. do 7 zstep. destruct (Z.eq_dec n 0) as [E|E].
    + brF_t Br. clear Br. do 7 zstep. release_frame FR ST sp. zstep. apply evtF_done. apply (K0 E);assumption.
    + brF_f Br. clear Br. do 6 zstep. destruct (Z_lt_dec n 8192) as [lt|ge].
      * brF_t Br. clear Br. do 3 zstep. rewrite Z.min_l in K1 by lia. eapply (K1 E);try assumption. eexists;split;[reflexivity|exact FR].
      * brF_f Br. clear Br. do 4 zstep. rewrite Z.min_r in K1 by lia. eapply (K1 E);try assumption. eexists;split;[reflexivity|exact FR].
 Qed.
End Keep.
