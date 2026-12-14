(* [14] pc-inflate            (          s2        (a),        s1; unit-d          ): DH64 at zo2 is now
   M0J/DOut64.dh64_rt14, since Z2Inst.zo2 is DhRt14.zo14RT at 1.4 (DOut64.dh64_rt, at zoRT, is cut). *)
(** * ZL2.Z2Glue64 — RtGlueFileRun's rt_glue64 at ZL2/Z2Inst.zo2 (pc-inflate,           ;           s2). NEW.

    The model-level round trip at the instance: DH64 from               's M0J/DOut64 dh64_rt (zo2 is DhRt.zoRT at
    one inflate half by definition;                      ,       ZzDh64Zo2), IH64 / IHL from ZL2/Z2IH64. Every
    allowed file system and every input below 2^32 bytes gives a fuel and a trace with rtl_entry = ROk. *)

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_P_Z_dkit.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface asan_ubsan_agrees.ZL2.Z2Inst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.ZL2.RtGlueFileRun asan_ubsan_agrees.ZL2.Z2IH17 asan_ubsan_agrees.ZL2.Z2IH64.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DOut64.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_P_Z_dkit.slia_P_Z_dkit. (* slia pin (        applier): winner P/Z_dkit.v *)
Local Open Scope Z_scope.

Theorem dh64_zo2 : forall (ptr : Type) (p : ptr) junk grant ie cu, DH64 (zo2 p junk grant ie cu).
Proof. intros. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DOut64.dh64_rt14 _ _ _ _ _ _ _). Qed.   (* [14] *)

Theorem rt_glue64_zo2 : forall (ptr : Type) (p : ptr) junk grant (ie : istate ptr -> Z), Z2IH17.IE_OK ie ->
  forall fs : rt_fs, FS_LEN fs ->
  forall inp, bytes inp -> rlen inp < 2 ^ 32 ->
  exists fuel tr, rtl_entry (zo2 p junk grant ie OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec) fs fuel inp = ROk tr.
Proof.
  intros ptr p junk grant ie HE fs HF inp HB HL.
  apply (RtGlueFileRun.rt_glue64 _ (dh64_zo2 ptr p junk grant ie _) (Z2IH64.ih64_zo2 ptr p junk grant ie HE)
           (Z2IH64.ihl_zo2 ptr p junk grant ie _) fs HF inp HB HL).
Qed.

Theorem rt_glue64_zo2_ok : forall (ptr : Type) (p : ptr) junk grant,
  forall fs : rt_fs, FS_LEN fs ->
  forall inp, bytes inp -> rlen inp < 2 ^ 32 ->
  exists fuel tr, rtl_entry (zo2 p junk grant (fun _ => RZ_OK) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec) fs fuel inp = ROk tr.
Proof. intros ptr p junk grant. apply rt_glue64_zo2. apply Z2IH17.ie_ok_const. Qed.
