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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).


Section Guard.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (sp lo : Z)
    (m : mem) (F : bvmap 5 word) (fc : bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Local Notation ev M pc regs := (evtF psegsAS R Q (MS regs F pc fc None M (seg_rom psegsAS))).
  Local Notation pc ofs := (wz (addr! (AddrAS.f_gzputc + ofs))).


  Lemma mode_guard (p mode:Z) :
    mem_inv psegsAS m -> 0<p -> gz_blkA m p -> gz_fpA R p ->
    0<=mode<2^31 -> rw_cells psegsAS m (p+24) [C4 (wz mode)] ->
    rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
    (mode=31153 -> ev m (pc 0x124) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) (wz mode) (wz 31153)
      x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    (mode<>31153 -> ev m (pc 0x290) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) (wz mode) (wz 31153)
      x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0xf8) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros MI P0 BLK FP MOD CELL RI OK NG.
    destruct BLK as (AL & SZ & RV). destruct FP as (FP & FPS).
    gz_blk_open p P0 AL SZ RV FPS.
    set (SV:=Z.shiftr p 3 + SHB) in *. assert (ESV:id (SV=Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    zstep. zstep. brF_f B0. clear B0. do 3 zstep. vsh p 24 SV ESV.
    shz_rd SZ 3. zstep. zstep. if_false. zstep. rewrite (sx32_small mode) by lia.
    do 3 zstep. destruct (Z.eq_dec mode 31153) as [E|NE].
    - brF_f B. exact (OK E).
    - brF_t B. exact (NG NE).
  Qed.
  Lemma error_guard (p er ag:Z) (we:word) :
    mem_inv psegsAS m -> 0<p -> gz_blkA m p -> gz_fpA R p ->
    rw_cells psegsAS m (p+120) [C4 we] -> sx32 we=wz er -> -(2^31)<=er<2^31 ->
    rw_cells psegsAS m (p+76) [C4 (wz ag)] -> 0<=ag<2^31 ->
    rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
    (er=0 \/ ag<>0 -> ev m (wz AddrAS.f_gz_error) (mkR (pc 0x16c) x2 x3 x4 x5 x6 x7 x8 x9 (wz p) (wz 0) (wz 0)
      x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    (er<>0 -> ag=0 -> forall y11 y12, ev m (pc 0x290) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) y11 y12
      x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0x124) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12
      x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros MI P0 (AL & SZ & RV) (FP & FPS) ER HE EH AGAIN AG RI YES NO.
    gz_blk_open p P0 AL SZ RV FPS.
    set (SV:=Z.shiftr p 3 + SHB) in *. assert (ESV:id (SV=Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    do 3 zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false. zstep. rewrite HE. zstep.
    destruct (Z.eq_dec er 0) as [E|E].
    - brF_t B. do 4 zstep. apply YES. now left.
    - brF_f B. clear B. do 3 zstep. vsh p 76 SV ESV. shz_rd SZ 9. zstep. zstep. if_false.
      zstep. rewrite (sx32_small ag) by lia. zstep. destruct (Z.eq_dec ag 0) as [AG0|NE].
      + brF_t B. eapply NO;eassumption.
      + brF_f B. do 4 zstep. apply YES. now right.
  Qed.
  Lemma seek_pending (p skip:Z) :
    mem_inv psegsAS m -> 0<p -> gz_blkA m p -> gz_fpA R p -> 0<=skip<2^63 ->
    rw_cells psegsAS m (p+112) [C8 (wz skip)] -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
    (skip=0 -> ev m (pc 0x19c) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz skip) (wz 0) x12
      x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    (skip<>0 -> ev m (wz AddrAS.f_gz_zero) (mkR (pc 0x190) x2 x3 x4 x5 x6 x7 x8 x9 (wz p) (wz 0) x12
      x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0x16c) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros MI P0 (AL & SZ & RV) (FP & FPS) SK S RI ZERO PEND.
    gz_blk_open p P0 AL SZ RV FPS.
    set (SV:=Z.shiftr p 3 + SHB) in *. assert (ESV:id (SV=Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    do 3 zstep. vsh p 112 SV ESV. shz_rd SZ 14. zstep. zstep. if_false. zstep. zstep.
    destruct (Z.eq_dec skip 0) as [E|E].
    - brF_t B. exact (ZERO E).
    - brF_f B. do 2 zstep. exact (PEND E).
  Qed.

  Lemma zero_result (r:Z) : (r=0 \/ r= -1) -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
    (r=0 -> ev m (pc 0x19c) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) (wz r) x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31)) ->
    (r= -1 -> ev m (pc 0x290) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) (wz r) x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0x190) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros RR RI OK BAD. do 3 zstep. destruct RR as [->| ->].
    - if_false. apply OK. reflexivity.
    - if_true. apply BAD. reflexivity.
  Qed.
End Guard.
