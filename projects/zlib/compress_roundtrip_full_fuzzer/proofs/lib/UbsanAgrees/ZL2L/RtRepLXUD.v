(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2L.RtRepLXUD — the deflate half of the UBSan twin of              (       ,           ): RtM3UInstStkM's
      DSR_K at the UBSan round-trip image (RtImageU.rtu_psegs), at        's ZL2W/RtM0DRepGU [dsrG] / [dsownG]
      (       ;                s2: the rep the U deflate arms state).  NEW.
    Plain RtRepLX.dsr_k_lx's proof word for word, over the U twins of its modules: W5U/U Z_dview ([agree_on]),
    W5V/U Z_drep / Z_drepG ([blk_ok], [DSTG], [stg_lay], [ag_blocksG], [DREPqG_agree]), ZL2W/RtM0DRepU ([dblk5],
    [dblk_at]) and RtM0DRepGU.  The ISR_K half is RtRepLXU (          ). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtEnvLXU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.ZL2L.RtRepLXU.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageU.rtu_psegs.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5V.U.Z_drep
  ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtM0DRepU Ubsan.ZL2W.RtM0DRepGU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Deflate.

(** a kept interval agrees, byte for byte, inside the address space *)
Lemma agree_of_keepsU : forall V (m m' : mem) lo hi, keeps psegs V m m' -> 0 <= lo -> hi <= 2 ^ 64 ->
  In (lo, hi) V -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Z_dview.agree_on lo hi m
    m'.
Proof.
  intros V m m' lo hi HK H0 H1 Hin a Ha. destruct (HK (wa a)) as [E W].
  - rewrite wa_unsigned by lia. intros Ho. exact
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2L.RtRepLXU.outside_in_notU V lo hi a Ho Hin
    Ha).
  - split; [exact E| exact W].
Qed.

Section DsrK.
Context {CE__ : Ceiling}.

(** RtM3UInstStkM's DSR_K at the instance's deflate rep *)
Lemma dsr_k_lxU : forall (ds : option
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtM0DRepU.dblk5
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) *
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.DSt) (m m' : mem) (S : Z),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtM0DRepGU.dsrG
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ds m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtM0DRepGU.dsownG
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr ds)) m m' ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtM0DRepGU.dsrG
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ds m' S.
Proof.
  intros [ob t] m m' S (b & L & sa & Eb & BA & ES & DR & CE & DSZ & DW) HK.
  cbn [fst snd] in Eb, CE, DSZ, DW. subst ob.
  destruct b as [[[[b0 b1] b2] b3] b4].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtM0DRepU.dblk_at in BA. cbv beta iota zeta
    in BA. destruct BA as (BA0 & BA1 & BA2 & BA3 & BA4).
  destruct DSZ as (DW1 & DH1 & DL1).
  pose proof DR as (DZ & DST). unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_drepG.DSTG in DST.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_drepG.stg_lay _ _ _ _ DST) as
    LAY.
  destruct LAY as [LS LW LP LH LB LSS].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_drep.blk_ok in LS, LW, LP, LH, LB.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtM0DRepGU.dsownG in HK. cbn [fst snd fp_of
    map] in HK.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr in *. cbn [fst snd] in *.
  assert (AS : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Z_dview.agree_on
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_drep.dl_S L + 48)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_drep.dl_S L + 112) m m').
  { apply (agree_of_keepsU _ m m' _ _ HK); [lia| lia| left; f_equal; lia]. }
  assert (AB : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_drepG.ag_blocksG m m' L sa).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_drepG.ag_blocksG. split;
    [|split; [|split; [|split]]].
    - apply (agree_of_keepsU _ m m' _ _ HK); [lia| lia|]. right; left. f_equal; lia.
    - apply (agree_of_keepsU _ m m' _ _ HK); [lia| lia|]. right; right; left. f_equal; lia.
    - apply (agree_of_keepsU _ m m' _ _ HK); [lia| lia|]. right; right; right; left. f_equal; lia.
    - apply (agree_of_keepsU _ m m' _ _ HK); [lia| lia|]. right; right; right; right; left. f_equal; lia.
    - apply (agree_of_keepsU _ m m' _ _ HK); [lia| lia|]. right; right; right; right; right; left. f_equal; lia. }
  exists (b0, b1, b2, b3, b4), L, sa. cbn [fst snd].
  split; [reflexivity|]. split; [unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtM0DRepU.dblk_at; cbv beta iota zeta; unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr; cbn [fst snd]; lia|].
  split; [exact ES|]. split; [exact
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_drepG.DREPqG_agree m m' L sa _ DR AB
    AS)|].
  split; [exact CE|]. split; [exact (conj DW1 (conj DH1 DL1))| exact DW].
Qed.

End DsrK.
