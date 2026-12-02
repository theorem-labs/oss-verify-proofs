(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation pc off := (wz (addr! (AddrAUS.f_dsl_step + off))).

Section Cursor.
Context {rc : runConstT} (R : footprint) (Q : machine_state -> Prop) (m : word -> option byte)
        (fr : bvmap 5 word) (fc : bv 32).
Variables (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word).
Let regs ra arg saved :=
  mkR ra x2 x3 x4 x5 x6 x7 x8 x9 arg x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 saved x25 x26 x27 x28 x29 x30 x31.
Local Notation ev address reg := (evtF psegsAUS R Q (MS reg fr address fc None m (seg_rom psegsAUS))).

Lemma read_byte :
  ev (wz AddrAUS.f_dsl_u8) (regs (pc 0x13a4) x27 x24) -> ev (pc 0x139c) (regs x1 x10 x24).
Proof. intros next. unfold regs in *. do 2 zstep. exact next. Qed.

Lemma read_flag :
  ev (wz AddrAUS.f_dsl_flag) (regs (pc 0x13b0) x27 x10) -> ev (pc 0x13a4) (regs x1 x10 x24).
Proof. intros next. unfold regs in *. do 3 zstep. exact next. Qed.
End Cursor.
