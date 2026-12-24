From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
(* VNULL's image for the dry runs (computation only): VNULL's plain segments, and a code table whose entries for
   LLVMFuzzerTestOneInput (1209 instructions at 0x7e510, the one function realdiff finds changed) are read from
   VNULL's segments, the rest from ANULL's table (same addresses, same bytes per realdiff).  zimg's regions are
   address ranges with CImg chunks, read through the segments the step is given. *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP0l YP02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
Definition vsegs : list Segment := Plain.M.loaded_segments.
Definition vharn : ctable := Eval vm_compute in build_table vsegs AX_LLVMFuzzerTestOneInput%Z 1209%nat TEmpty.
Definition vtbl : ctable := tunion vharn ztbl.
(* how many of the harness's instruction words differ from ANULL's *)
Definition ndiff : nat := Eval vm_compute in
  List.length (List.filter (fun i => negb (match clookup vharn (AX_LLVMFuzzerTestOneInput + 4 * Z.of_nat i), clookup ztbl (AX_LLVMFuzzerTestOneInput + 4 * Z.of_nat i) with
     | Some a, Some b => Z.eqb a b | None, None => true | _, _ => false end)) (List.seq 0 1209)).
Print ndiff.

End NativeWorldImage.
