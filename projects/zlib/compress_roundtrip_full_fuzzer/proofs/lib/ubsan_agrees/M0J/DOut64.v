(** * M0J.DOut64 -- RtGlueIface r9's DH64 at zlib 1.3.1's and 1.4's RT zops.

    OWNER:                (          ). NEW. Asked by the r9 lock receipt (                     ): a NEW file proving
    DH64 zoRT and DH64 zo14RT, Print Assumptions Closed or primitive axioms only.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    The reach is DOutLen's dh_reach_ob (DhRt's reach plus the OBud potential); DH_INIT, DH_STEP, DH_CNT and DH_LEN
    hold at it (DOutLen.dh_ob_len, DOutLen14.dh_ob_len14). DH_END and DH5 come from DhTop's closed DH. DOutLen's
    DH_LEN_P is RtGlueIface r9's DH_LEN word for word, so the last conjunct is the same proposition.
    [14] unit-d            (RT_MODEL14, the rt14 tree): the 1.4 twin IN PLACE. In the rt14 tree DOutLen IS the 1.4
    text (its call and step are D4d14's, its zops DhRt14.zo14RT), so dh64_rt14 reads OL.dh_ob_len directly, and
    DH_END / DH5 are DhRt14b.dh14_end / dh14_5. The 1.3.1 theorem dh64_rt and DOutLen14 (a transfer from 1.3.1's
    RT calls, which the rt14 tree's DOutLoop no longer states) are not in this twin. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface ubsan_agrees.ZL2.DhRt ubsan_agrees.ZL2.DhRt14 ubsan_agrees.ZL2.DhTop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2 Require DhRt14b.   (* [14] *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DOutLen.
Local Open Scope Z_scope.

Module OL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DOutLen.

Section Zo.
Variable IS : Type.
Variable ii : Z -> Z * IS.
Variable ic : IS -> list Z -> Z -> Z -> Z * IS * Z * list Z.
Variable ie iti ito : IS -> Z.
Variable cu : list Z -> Z -> Z * list Z * Z.

(** DH64 at zlib 1.4's model *)
Theorem dh64_rt14 : DH64 (zo14RT IS ii ic ie iti ito cu).
Proof.
  pose proof (DhRt14b.dh14_end IS ii ic ie iti ito cu) as HE.   (* [14] *)
  pose proof (DhRt14b.dh14_5 IS ii ic ie iti ito cu) as H5.     (* [14] *)
  destruct (OL.dh_ob_len IS ii ic ie iti ito cu) as [r [HI [HS [HC HL]]]].   (* [14] *)
  split; [exists r; split; [exact HI|]; split; [exact HS|]; split; [exact HC | exact HL] |].
  split; [exact HE | exact H5].
Qed.

End Zo.
