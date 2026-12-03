(** * ZL2W.RtCuSpecEqU — the UBSan twin of               's                 (       ,           ; the BOUND /
      COMPRESS2 / UNCOMPRESS2 fit, split               ).  NEW.
           's RtU2ArmU equalities at the instance's [cu_spec] / [u2win_spec] (ZL2W.RtCuSpec, image-free): [u2win_eq],
    [u2win_eq0] and [cu_eq0] by the definitions; [cu_eq] by the definitions plus [U2_BYTES].  Plain RtCuSpecEq's proofs
    word for word, with RtU2Arm -> RtU2ArmU and W5P/P Zc_iface -> W5U/U Zc_ifaceR (where the U u2_slen_out / u2_rc0
    live; RtU2ArmU differs from RtU2Arm only in those imports). *)
(* zlib 1.4 (                  , DEV draft r0,           s5): plain 1.4 RtCuSpecEq's two equalities (       's [14] edit
   over unit-d's RtU2Arm at 1.4) at U, by hand over the U 1.3.1 text (its 6 diff3 conflicts were all this change):
   [u2win_eq] by the definition; [cu_eq] by the definition plus [U2_BYTES], its code ZcIU.u2_rcm (W5U/U/Zc_ifaceR at
   1.4). At 1.4 both hold for every 0 <= n: there is no destLen = 0 arm, so u2win_eq0 / cu_eq0 / s_u2_loop0 /
   s_u2_rc0 go, and cu_u2win_spec_eqsU gives the pair RtCalleeClosedU at 1.4 names (UW, CU). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import ZApi ZApiC ZHarnessC ZInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2 Require Import RtLoop.
(* u2_slen_out / u2_rcm at UBSan live in W5U/U/Zc_ifaceR (the R forms), which RtU2ArmU imports *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zc_ifaceR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtU2ArmU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require Import RtCuSpec.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module ZcIU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zc_ifaceR expanded *)
(* kitfix4 alias stage: Module U2AU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtU2ArmU expanded *)

(** the copies are their U originals *)
Lemma s_u2_asks_eqU : forall dlen src, s_u2_asks dlen src = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtU2ArmU.u2_asks dlen src.
Proof. intros. reflexivity. Qed.

Lemma s_u2_slen_out_eqU : forall slen0 x, s_u2_slen_out slen0 x = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zc_ifaceR.u2_slen_out slen0 x.
Proof. intros. reflexivity. Qed.

Lemma s_u2_rcm_eqU : forall x err, s_u2_rcm x err = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zc_ifaceR.u2_rcm x err.
Proof. intros. reflexivity. Qed.

(** ** the two equalities *)
Theorem u2win_spec_eqU : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtU2ArmU.u2win_eq u2win_spec.
Proof. intros cb n _ _ _. unfold u2win_spec. apply s_u2_asks_eqU. Qed.

Theorem cu_spec_eqU : U2_BYTES -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtU2ArmU.cu_eq cu_spec.
Proof.
  intros UB cb n x err HN HC HB E. split.
  - unfold cu_spec. rewrite E. rewrite s_u2_rcm_eqU, s_u2_slen_out_eqU. reflexivity.
  - intros _. exact (UB cb n x err HN HC HB E).
Qed.

(** both, in the order RtCalleeClosedU's premises name them at 1.4 (UW, CU) *)
Theorem cu_u2win_spec_eqsU : U2_BYTES -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtU2ArmU.u2win_eq u2win_spec /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtU2ArmU.cu_eq cu_spec.
Proof. intros UB. split; [exact u2win_spec_eqU | exact (cu_spec_eqU UB)]. Qed.
