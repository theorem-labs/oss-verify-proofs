(* Relro image bytes provided by the existing read-global contract.
   The old untrusted minimal-read scan used decimal addresses from the previous
   ELF. Use the contract's checked relro coverage for the new image; concrete
   entry composition must still supply every byte. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
Import ListNotations.
Open Scope Z_scope.
Definition l_relro_rd : list (Z * Z) :=
  List.filter (fun q => snd q <=? AX_page_data) HX_hr.
