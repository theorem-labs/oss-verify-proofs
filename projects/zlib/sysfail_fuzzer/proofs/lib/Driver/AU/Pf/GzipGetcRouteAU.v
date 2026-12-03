(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).

Section Driver.
Context {rc:runConstT}.
Variables (R:footprint) (Q:machine_state->Prop) (fr:bvmap 5 word) (fc:bv 32) (m:word->option byte)
  (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word).
Local Notation regs r x0 x1 x2 x5 x7 x9 :=
  (mkR r sp gp tp t0 t1 t2 s0 s1 x0 x1 x2 a3 a4 a5 a6 a7 s2 s3 s4 x5 s6 x7 s8 x9 s10 s11 t3 t4 t5 t6).
Local Notation rs r x0 x1 x2 := (regs r x0 x1 x2 s5 s7 s9).
Local Notation ev ip r := (evtF image R Q (MS r fr ip fc None m (seg_rom image))).
Local Notation start off r := (ev (pc off) r).

Lemma lookup :
  ev (wz AddrAUS.f_dsl_hget) (rs (pc 0x17b8) s11 (wz 5) (wz 0)) ->
  start 0x17a8 (rs ra a0 a1 a2).
Proof. intros next;do 4 zstep;exact next. Qed.

Lemma choose tag :
  0<=tag<256 ->
  let bit:=tag mod 2 in
  let chosen:=regs ra (wz tag) a1 a2 (wz bit) s7 s9 in
  (bit=0 -> start 0x17d8 chosen) ->
  (bit=1 -> start 0x314c chosen) ->
  start 0x17cc (rs ra (wz tag) a1 a2).
Proof.
  intros byte_ok bit chosen macro direct. zstep.
  replace (Z.land tag 1) with bit by (unfold bit;change 1 with (Z.ones 1);rewrite Z.land_ones by lia;reflexivity).
  pose proof (Z.mod_pos_bound tag 2 ltac:(lia)) as range. fold bit in range. unfold chosen in *.
  destruct (Z.eq_dec bit 0) as [zero|one].
  - rewrite zero in *. zstep. if_true. apply macro;reflexivity.
  - assert (one':bit=1) by lia. rewrite one' in *. zstep. if_false. zstep. apply direct;reflexivity.
Qed.

Lemma public_call :
  ev (wz AddrAUS.f_gzgetc) (rs (pc 0x3154) s6 a1 a2) ->
  start 0x314c (rs ra a0 a1 a2).
Proof. intros next;do 2 zstep;exact next. Qed.

Lemma empty_call :
  ev (wz AddrAUS.f_gzgetc) (regs (pc 0x3950) s6 a1 a2 s5 s7 s11) ->
  start 0x3944 (rs ra a0 a1 a2).
Proof. intros next; do 3 zstep. exact next. Qed.

Lemma public_return :
  start 0x3954 (regs ra a0 a1 a2 s5 a0 s11) ->
  start 0x3154 (rs ra a0 a1 a2).
Proof. intros next;do 3 zstep;exact next. Qed.

Lemma empty_return :
  start 0x3954 (regs ra a0 a1 a2 s5 a0 s9) ->
  start 0x3950 (rs ra a0 a1 a2).
Proof. intros next; zstep. exact next. Qed.
End Driver.
