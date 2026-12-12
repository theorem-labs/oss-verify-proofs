(** * M0J.DOut64 -- RtGlueIface r9's DH64 at zlib 1.4's RT zops.

    r14 (unit-d,           ;           s2, the model choice (a)): a 1.4 world states DH64 over the 1.4 model only.
    [dh64_rt] (DH64 at zlib 1.3.1's zoRT, from DOutLen.dh_ob_len) is CUT with DOutLen's zoRT instance; its one
    reader, ZL2/Z2Glue64, reads [dh64_rt14] at Z2Inst.zo2 = zo14RT (pc-inflate's half of (a)).

    OWNER:                (          ). NEW. Asked by the r9 lock receipt (                     ): a NEW file proving
    DH64 zoRT and DH64 zo14RT, Print Assumptions Closed or primitive axioms only.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    The reach is DOutLen's dh_reach_ob (DhRt's reach plus the OBud potential); DH_INIT, DH_STEP, DH_CNT and DH_LEN
    hold at it (DOutLen.dh_ob_len, DOutLen14.dh_ob_len14). DH_END and DH5 come from DhTop's closed DH. DOutLen's
    DH_LEN_P is RtGlueIface r9's DH_LEN word for word, so the last conjunct is the same proposition. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface asan_agrees.ZL2.DhRt asan_agrees.ZL2.DhRt14 asan_agrees.ZL2.DhTop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLen14.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module OL14 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLen14 expanded *)

Section Zo.
Variable IS : Type.
Variable ii : Z -> Z * IS.
Variable ic : IS -> list Z -> Z -> Z -> Z * IS * Z * list Z.
Variable ie iti ito : IS -> Z.
Variable cu : list Z -> Z -> Z * list Z * Z.



(** DH64 at zlib 1.4's model *)
Theorem dh64_rt14 : DH64 (zo14RT IS ii ic ie iti ito cu).
Proof.
  destruct (dh14_rt IS ii ic ie iti ito cu) as [_ [HE H5]].
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLen14.dh_ob_len14 IS ii ic ie iti ito cu) as [r [HI [HS [HC HL]]]].
  split; [exists r; split; [exact HI|]; split; [exact HS|]; split; [exact HC | exact HL] |].
  split; [exact HE | exact H5].
Qed.

End Zo.
