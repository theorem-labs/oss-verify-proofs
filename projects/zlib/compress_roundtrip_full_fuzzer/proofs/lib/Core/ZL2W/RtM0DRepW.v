(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            (          s1): dsr carries M0J/DRebaseStmt.dm0w (ZL2W/RtM0DRep, the output-total change); RT's reset is related by dm0_init then DRebaseTz.dm0_dm0w_proved (                  ). *)
(** * ZL2W.RtM0DRepW — M0 deflate: deflateInit2's [dsr] at every wrapper (              ,           , r0, NEW;
    unit-d        ask for Z4, deflateInit2_ at raw -15 and gzip 31).

    [dsr_initW]: ZL2W.RtM0DRep's [dsr_init] at wrap [w] in 0..2 (r3's [dsr_init] is its w = 1 case).  The S5 state
    is MEntryG's [dinitG G w 15 8 lv st] (W5R's [dinitGW_of w G lv st] is the same term, by conversion) with its own
    stream scalars; RT's side is the reset at the same wrap ([dm0_init] covers 0..2 at 15 / 8 with no premise).
    No dependency on W5R's wrap-general model: unit-d states the tail's post with [dinitGW_of] and converts.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MEntryG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Z_zrd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DM0Pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DRebaseTz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM0DRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkit_tac.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_dkit_tac.slia_W5R_P_Z_dkit. (* slia pin (
  applier): winner W5R/P/Z_dkit.v *)
Local Open Scope Z_scope.


Local Notation mem := (word -> option byte).

Section M0DW.
Context {CE__ : Ceiling}.
Variable gptr : Type.
Variable gaddr : gptr -> Z.

Theorem dsr_initW : forall (G : N -> Z -> Z) (w lv st : Z) (b :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM0DRep.dblk5 gptr) S As Aw Ap Ah Ab (m : mem),
  0 <= w <= 2 -> 0 <= lv <= 9 -> 0 <= st <= 4 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM0DRep.dblk_at gptr gaddr b
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.mkDL S As Aw Ap Ah Ab 0 0) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.DREPq m
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.mkDL S As Aw Ap Ah Ab 0 0)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryG.dinitG G w 15 8 lv st)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.zstrm_of_cs
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.ds_strm
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryG.dinitG G w 15 8 lv st))) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_zrd.dlay_ceil
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.mkDL S As Aw Ap Ah Ab 0 0) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM0DRep.dsr gptr gaddr (Some b,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.deflate_reset (cf_geom_g w lv 15
    8 st) w) m S.
Proof.
  intros G w lv st b S As Aw Ap Ah Ab m Hw Hl Hs Hb Hr Hc.
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM0DRep.dsr_intro gptr gaddr b
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.mkDL S As Aw Ap Ah Ab 0 0)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryG.dinitG G w 15 8 lv st));
    [exact Hb | exact Hr | exact Hc|].
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DRebaseTz.dm0_dm0w_proved. apply
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DM0Pure.dm0_init; lia.
Qed.

End M0DW.
