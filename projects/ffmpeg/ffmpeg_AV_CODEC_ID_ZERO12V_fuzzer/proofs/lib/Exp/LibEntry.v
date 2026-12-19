(* Decoder-neutral: entry addresses of library functions (byte-identical across the Targa-derived roots,
   rebound per image by retarget_decoder.py).  Split out of Y216Ent (runs/split-neutral/split.py). *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
Open Scope Z_scope.

Definition AV_LOG : Z := CA_z12_av_log.
Definition FF_GET_BUFFER : Z := CA_ff_get_buffer.
