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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.DMatch Require Import DMatchDefs DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.DMatch Require MEntryG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_zrd.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DM0Pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseTz.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRep.
Local Open Scope Z_scope.

Module ZD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.
Module ZR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_zrd.
Module M0P := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DM0Pure.
Module RDR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRep.
Module DSt5 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Module RDf := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel.Deflate.
Module MEGg := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.DMatch.MEntryG.

Local Notation mem := (word -> option byte).

Section M0DW.
Context {CE__ : Ceiling}.
Variable gptr : Type.
Variable gaddr : gptr -> Z.

Theorem dsr_initW : forall (G : N -> Z -> Z) (w lv st : Z) (b : RDR.dblk5 gptr) S As Aw Ap Ah Ab (m : mem),
  0 <= w <= 2 -> 0 <= lv <= 9 -> 0 <= st <= 4 ->
  RDR.dblk_at gptr gaddr b (ZD.mkDL S As Aw Ap Ah Ab 0 0) ->
  ZD.DREPq m (ZD.mkDL S As Aw Ap Ah Ab 0 0) (MEGg.dinitG G w 15 8 lv st)
    (DSt5.zstrm_of_cs (DSt5.ds_strm (MEGg.dinitG G w 15 8 lv st))) ->
  ZR.dlay_ceil (ZD.mkDL S As Aw Ap Ah Ab 0 0) ->
  RDR.dsr gptr gaddr (Some b, RDf.deflate_reset (cf_geom_g w lv 15 8 st) w) m S.
Proof.
  intros G w lv st b S As Aw Ap Ah Ab m Hw Hl Hs Hb Hr Hc.
  apply (RDR.dsr_intro gptr gaddr b (ZD.mkDL S As Aw Ap Ah Ab 0 0) (MEGg.dinitG G w 15 8 lv st));
    [exact Hb | exact Hr | exact Hc|].
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseTz.dm0_dm0w_proved. apply M0P.dm0_init; lia.
Qed.

End M0DW.
