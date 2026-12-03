(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Tac Image ZBridge Walk Arr Bytes AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA RTlsA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A58_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
Import ListNotations. Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require Import CloseModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CloseTailWalkAU.
Definition dispatch := 0x8d000.
Definition skip := 0x8c59c.
Definition before_forget := 0x8f68c.
Definition after_forget := 0x8f69c.
Definition target k : Z := match k with Generic=>AddrAUS.f_gzclose | Reader=>AddrAUS.f_gzclose_r | Writer=>AddrAUS.f_gzclose_w end.
Definition resume k : Z := match k with Generic=>0x8f66c | Reader=>0x8f680 | Writer=>0x8d020 end.
Definition save8 k tag (w:word) := match k with Generic=>w | Reader=>wz tag | Writer=>wz 2 end.
Definition save9 k tag (w:word) := match k with Writer=>wz tag | _=>w end.
Local Ltac constant_branch :=
 lazymatch goal with |- evtF ?sg ?r ?q (MS ?rs ?fr (if ?c then ?t else ?f) ?fc ?z ?m ?ro) =>
 first [replace c with true by (vm_compute;reflexivity);change (evtF sg r q (MS rs fr t fc z m ro))|
        replace c with false by (vm_compute;reflexivity);change (evtF sg r q (MS rs fr f fc z m ro))] end.
Local Ltac go K := do 18 (tryif zat_pcA K then idtac else first [constant_branch|zstep]);exact K.
Section Branch.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state->Prop) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32) (H:Z).
  Variables (ra sp gp tp t0 t1 t2 s0 s2 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6:word).
  Let regs r pc x21 x22 x23 x24 x25 a0 a1 a2 a3 a4 a5 a6 a7 :=
   evtF psegsAUS R Q (MS (mkR r sp gp tp t0 t1 t2 s0 (wz H) a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 x21 x22 x23 x24 x25 s10 s11 t3 t4 t5 t6) FR (wz pc) fc None m (seg_rom psegsAUS)).
  Lemma enter k tag pv a0 a1 a2 a3 a4 a5 a6 a7 :
   0<=H -> H+120<=2^64 -> rw_cells psegsAUS m (H+112) [C8(wz tag)] -> rng R (H+112) 8 ->
   regs (wz (resume k)) (target k) (wz (Z.of_N (number k))) (wz pv) s7 (save8 k tag s8) (save9 k tag s9)
      (wz pv) a1 a2 a3 a4 a5 a6 a7 ->
   regs ra dispatch (wz (Z.of_N (number k))) (wz pv) s7 s8 s9 a0 a1 a2 a3 a4 a5 a6 a7.
  Proof.
   intros LOW HI CELL FP K. destruct k;unfold regs,dispatch,resume,target,number,save8,save9 in *;go K.
  Qed.
  Lemma returned k tag pv r a1 a2 a3 a4 a5 a6 a7 : (tag=1 \/ tag=2) ->
   (forall b1,regs ra (if closes k tag then before_forget else CloseTailWalkAU.count)
      (wz (Z.of_N (number k))) (wz (if closes k tag then pv else 0)) (wz r) (save8 k tag s8) (save9 k tag s9)
      (wz r) b1 a2 a3 a4 a5 a6 a7) ->
   regs ra (resume k) (wz (Z.of_N (number k))) (wz pv) s7 (save8 k tag s8) (save9 k tag s9) (wz r) a1 a2 a3 a4 a5 a6 a7.
  Proof.
   intros [TAG|TAG] K;subst tag;destruct k;unfold regs,resume,number,save8,save9,closes in *;
     first [let K1:=fresh in pose proof (K a1) as K1;go K1|
            let K1:=fresh in pose proof (K (wz 1)) as K1;go K1].
  Qed.
  Lemma forgotten x21 pv a0 a1 a2 a3 a4 a5 a6 a7 :
   regs ra CloseTailWalkAU.count x21 (wz 1) s7 s8 s9 a0 a1 a2 a3 a4 a5 a6 a7 ->
   regs ra after_forget x21 (wz pv) s7 s8 s9 a0 a1 a2 a3 a4 a5 a6 a7.
  Proof. intro K;unfold regs,after_forget in *;go K. Qed.
  Lemma skipped x21 x22 a0 a1 a2 a3 a4 a5 a6 a7 :
   regs ra SAU_DEPI (wz 2) x22 s7 s8 s9 a0 a1 a2 a3 a4 a5 a6 a7 ->
   regs ra skip x21 x22 s7 s8 s9 a0 a1 a2 a3 a4 a5 a6 a7.
  Proof. intro K;unfold regs,skip in *;go K. Qed.
  Lemma setup pv x21 a0 a1 a2 a3 a4 a5 a6 a7 :
   regs (wz after_forget) AddrAUS.f_slot_forget x21 (wz pv) s7 s8 s9 s11 (wz 5) (wz pv) a3 a4 a5 a6 a7 ->
   regs ra before_forget x21 (wz pv) s7 s8 s9 a0 a1 a2 a3 a4 a5 a6 a7.
  Proof. intro K;unfold regs,before_forget in *;go K. Qed.
End Branch.
