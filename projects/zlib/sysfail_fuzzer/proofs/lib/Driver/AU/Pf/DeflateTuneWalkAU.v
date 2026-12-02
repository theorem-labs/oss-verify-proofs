(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require SAUSpFrame.
Definition p_entry : Z := addr! (AddrAUS.f_dsl_step + 0x1b38).
Definition p_wd : Z := addr! (AddrAUS.f_dsl_step + 0x1b44).
Definition p_good : Z := addr! (AddrAUS.f_dsl_step + 0x1b54).
Definition p_lazy : Z := addr! (AddrAUS.f_dsl_step + 0x1b64).
Definition p_nice : Z := addr! (AddrAUS.f_dsl_step + 0x1b74).
Definition p_byte : Z := addr! (AddrAUS.f_dsl_step + 0x1b80).
Definition p_tuned : Z := addr! (AddrAUS.f_dsl_step + 0x1bc8).
Definition p_noted : Z := addr! (AddrAUS.f_dsl_step + 0x1bf0).
Lemma entry {rc:runConstT} (Q:machine_state -> Prop) (RNG:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS RNG Q (MS (mkR (wz (p_wd)) x2 x3 x4 x5 x6 x7 x8 x9
           x27 (wz (0)) x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_want_def) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
           x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz p_entry) fc None m (seg_rom psegsAUS)).
Proof.
  intros K. unfold p_entry, p_wd, p_good, p_lazy, p_nice, p_byte, p_tuned, p_noted, SAUSpFrame.SAU_DEPI in *.
  do 3 zstep.  exact K.
Qed.
Lemma first {rc:runConstT} (Q:machine_state -> Prop) (RNG:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS RNG Q (MS (mkR (wz (p_good)) x2 x3 x4 x5 x6 x7 x8 x9
           x27 (wz (258)) x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_bounded) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
           x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz p_wd) fc None m (seg_rom psegsAUS)).
Proof.
  intros K. unfold p_entry, p_wd, p_good, p_lazy, p_nice, p_byte, p_tuned, p_noted, SAUSpFrame.SAU_DEPI in *.
  do 4 zstep.  exact K.
Qed.
Lemma second {rc:runConstT} (Q:machine_state -> Prop) (RNG:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS RNG Q (MS (mkR (wz (p_lazy)) x2 x3 x4 x5 x6 x7 x8 x9
           x27 (wz (258)) x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x10 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_bounded) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
           x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz p_good) fc None m (seg_rom psegsAUS)).
Proof.
  intros K. unfold p_entry, p_wd, p_good, p_lazy, p_nice, p_byte, p_tuned, p_noted, SAUSpFrame.SAU_DEPI in *.
  do 4 zstep.  exact K.
Qed.
Lemma third {rc:runConstT} (Q:machine_state -> Prop) (RNG:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS RNG Q (MS (mkR (wz (p_nice)) x2 x3 x4 x5 x6 x7 x8 x9
           x27 (wz (258)) x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 x10 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_bounded) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
           x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz p_lazy) fc None m (seg_rom psegsAUS)).
Proof.
  intros K. unfold p_entry, p_wd, p_good, p_lazy, p_nice, p_byte, p_tuned, p_noted, SAUSpFrame.SAU_DEPI in *.
  do 4 zstep.  exact K.
Qed.
Lemma choice {rc:runConstT} (Q:machine_state -> Prop) (RNG:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS RNG Q (MS (mkR (wz (p_byte)) x2 x3 x4 x5 x6 x7 x8 x9
           x27 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 x24 x10 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
           x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz p_nice) fc None m (seg_rom psegsAUS)).
Proof.
  intros K. unfold p_entry, p_wd, p_good, p_lazy, p_nice, p_byte, p_tuned, p_noted, SAUSpFrame.SAU_DEPI in *.
  do 3 zstep.  exact K.
Qed.
Lemma empty {rc:runConstT} (Q:machine_state -> Prop) (RNG:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
           x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 (wz (0)) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SAUSpFrame.SAU_DEPI) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
           x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 (wz (0)) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz p_byte) fc None m (seg_rom psegsAUS)).
Proof.
  intros K. unfold p_entry, p_wd, p_good, p_lazy, p_nice, p_byte, p_tuned, p_noted, SAUSpFrame.SAU_DEPI in *.
  zstep. brF_f B0. zstep.  exact K.
Qed.
Lemma tune {rc:runConstT} (Q:machine_state -> Prop) (RNG:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (b pv:Z) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  0<pv<2^64 -> 0<=b<256 ->
  evtF psegsAUS RNG Q (MS (mkR (wz (p_tuned)) x2 x3 x4 x5 x6 x7 x8 x9
           (wz (pv)) x22 x24 x25 (wz (b mod 128+1)) x15 x16 x17 x18 x19
           x20 (wz (b mod 128+1)) x22 (wz (pv)) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_deflateTune) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
           (wz (b)) x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 (wz (pv)) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz p_byte) fc None m (seg_rom psegsAUS)).
Proof.
  intros H0 H1 K. unfold p_entry, p_wd, p_good, p_lazy, p_nice, p_byte, p_tuned, p_noted, SAUSpFrame.SAU_DEPI in *.
  zstep. brF_t B0. do 16 zstep. multimatch goal with |- context [Z_to_bv 64 ?e] => lazymatch e with context [b] => idtac end; let f := eval pattern b in e in lazymatch f with ?g _ => pose proof (byte_cases (fun x => Z.eqb (g x) (x mod 128+1)) ltac:(vm_compute;reflexivity) b H1) as chain;cbv beta in chain;apply Z.eqb_eq in chain;rewrite !chain end end. exact K.
Qed.
Lemma note {rc:runConstT} (Q:machine_state -> Prop) (RNG:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS RNG Q (MS (mkR (wz (p_noted)) x2 x3 x4 x5 x6 x7 x8 x9
           x27 (wz (AddrAUS.d___str__47)) x22 x24 x25 x21 x10 x17 x18 x19
           x20 x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
           x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz p_tuned) fc None m (seg_rom psegsAUS)).
Proof.
  intros K. unfold p_entry, p_wd, p_good, p_lazy, p_nice, p_byte, p_tuned, p_noted, SAUSpFrame.SAU_DEPI in *.
  do 10 zstep.  exact K.
Qed.
Lemma finish {rc:runConstT} (Q:machine_state -> Prop) (RNG:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (rv:Z) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  -2^31<=rv<2^31 ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
           x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 (wz (if rv =? 0 then 0 else 1)) x22 (wz (rv)) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SAUSpFrame.SAU_DEPI) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
           x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 (wz (rv)) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz p_noted) fc None m (seg_rom psegsAUS)).
Proof.
  intros H0 K. unfold p_entry, p_wd, p_good, p_lazy, p_nice, p_byte, p_tuned, p_noted, SAUSpFrame.SAU_DEPI in *.
  do 3 zstep. first [rewrite (SA_A37_walk.snez_rc37A rv H0)|rewrite (SA_A37_walk.snez_rc37B rv H0)]. exact K.
Qed.

Lemma entry_address : SAUSpFrame.SAU_ARM_ENTRY 5=p_entry. Proof. reflexivity. Qed.
