(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzPutcWalkP.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require SeqExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipByteStore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).


Section Result.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (sp lo : Z)
    (m : mem) (F : bvmap 5 word) (fc : bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Local Notation ev M pc regs := (evtF psegsAS R Q (MS regs F pc fc None M (seg_rom psegsAS))).
  Local Notation pc ofs := (wz (addr! (AddrAS.f_gzputc + ofs))).


  Lemma after_write (c r:Z) : -2^31<=c<2^31 -> (r=0 \/ r=1) ->
    rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
    ev m (pc 0x300) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (if r=?1 then c mod 256 else -1)) (wz (c mod 256)) x12 x13 x14
      x15 x16 x17 x18 (wz c) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) -> ev m (pc 0x2ec) (mkR x1 x2 x3 x4 x5 x6
      x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 (wz c) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros C [E|E] RI K;subst r;do 5 zstep.
    all: change 255 with (Z.ones 8);rewrite Z.land_ones by lia;try rewrite Z.mod_mod_divide by (exists (2^56);reflexivity).
    - replace ((Z.b2z (18446744073709551615 <? 1) + -1) mod 18446744073709551616) with 18446744073709551615 by reflexivity.
      rewrite GzPutcWalkP.lor_ones64 by (pose proof (Z.mod_pos_bound c 256 ltac:(lia)); change (0<=c mod 256<2^64);lia).
      replace (wz 18446744073709551615) with (wz (-1)) by (apply bv_eq;vm_compute;reflexivity). exact K.
    - replace ((Z.b2z (0 <? 1) + -1) mod 18446744073709551616) with 0 by reflexivity. rewrite Z.lor_0_l. exact K.
  Qed.

  Lemma advance (cell shadow pos c:Z):
    0<=cell<2^47 -> cell mod 8=0 -> 0<=shadow<2^47 -> -2^63<=pos<2^63-1 -> -2^31<=c<2^31 ->
    mem_inv psegsAS m -> rw_cells psegsAS m cell [C8 (wz pos)] -> rng R cell 8 ->

    rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
    (forall m',rw_cells psegsAS m' cell [C8 (wz (pos+1))] -> munch [(cell,cell+8)] m m' ->
      wmono psegsAS m m' -> mem_inv psegsAS m' -> ev m' (pc 0x290) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (c mod 256)) (wz
        (pos+1)) x12 x13 x14 x15 x16 x17 x18 (wz c) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0x280) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz cell) x11 x12 x13 x14 x15 x16 x17 x18 (wz c) x20 x21 x22 x23 x24
      x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros C AL SH POS V MI CELL RF  RI K.
    pose proof (munch_refl [(cell,cell+8)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    do 4 zstep.
    change 255 with (Z.ones 8);rewrite Z.land_ones by lia. try rewrite Z.mod_mod_divide by (exists (2^56);reflexivity).
    eapply K; eassumption.
  Qed.
  Lemma slow_write (fb p c:Z) (old:byte) :
    0<=fb -> fb+64<=2^47 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (fb+32) [C1 old] -> rng R (fb+32) 1 ->
    rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
    (forall m', rw_cells psegsAS m' (fb+32) [C1 (Z_to_bv 8 c)] ->
       munch [(fb+32,fb+33)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       ev m' (wz AddrAS.f_gz_write) (mkR (pc 0x2ec) x2 x3 x4 x5 x6 x7 x8 x9 (wz p) (wz (fb+32)) (wz 1)
      x13 x14 x15 x16 x17 x18 (wz c) (wz p) (wz fb) x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0x2d8) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 (wz c) (wz p) (wz fb) x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros FL FH MI C FR RI K.
    pose proof (GzipByteStore.store psegsAS m (fb+32) c old MI C) as (BYTE & MU & WM & IM).
    replace (fb+32+1) with (fb+33) in MU by lia. do 5 zstep. eapply K;eassumption.
  Qed.
End Result.
