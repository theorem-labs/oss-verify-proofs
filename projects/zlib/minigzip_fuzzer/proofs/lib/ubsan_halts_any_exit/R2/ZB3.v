(** * R2.ZB3 — B3: RT's gzip decode is the zmodel's one call at gz_look's handle, for every junk (pc-inflate,
      2026-11-03; R2's B3 = my b3_zero +        's zdec31_junk)

    [b3]: under b3_zero's premises, [zdec31 j p F x] for every junk [j]: b3_zero gives it at all-zero junk, and
           's ZJunkW.zdec31_junk (gzio's SEQ relation) moves it to any junk, with UI of the zero-junk handle
    (ZD0.UI0_ok). *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState InflateInvCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require ZRepro.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.R2 Require Import ZRun.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.R2 Require ZD0 ZB3Top ZJunkW.
Import ListNotations.
Local Open Scope Z_scope.

Theorem b3 : forall F x s' z',
  Forall (fun b => 0 <= b < 256) F -> zlength F < 2 ^ 32 -> 0 <= zlength x < 2 ^ 31 ->
  nth 2 F 0 = 8 -> nth 3 F 0 = 0 ->
  ZRepro.zr_inf_call 0 ZB3Top.rt_st31 ZB3Top.rt_z31 F (zlength x)
    = Some (Base.Z_STREAM_END, zlength F, s', z', x) ->
  forall (ptr : Type) (j : list Z) (p : ptr), zdec31 j p F x.
Proof.
  intros F x s' z' Hb HF Hx H2 H3 E ptr j p.
  exact (ZJunkW.zdec31_junk j p F x (ZD0.UI0_ok ptr [] p) (ZB3Top.b3_zero F x s' z' Hb HF Hx H2 H3 E ptr p)).
Qed.
