(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z1fFmtDefs — the format invariant that replaces the gzip-only GZ (pc-inflate,           ;       , Z1 at zlib /
      raw / auto handles, step 2). NEW.

    R2W/ZS2Defs.GZ says a state is gzip-only: wrap <> 0, no dictionary modes, flags <> 0 past the header. The S2 chain
    reads three things from it: the dictionary modes are excluded (now covered: ZL2/Z1fRestart, ZL2/Z1fHist), CHECK has
    a trailer (now covered: raw CHECK in ZL2/Z1fHist), and flags <> 0 at CHECK, so the check composes by crc32. At zlib
    (flags 0) the check composes by adler32 only from a canonical value (ZL2/Z1fHist.iadler32_upd_app). [FMT] keeps
    exactly that, at every format:
    - (1) flags 0, outside DICT (the dictionary id sits in the check), BAD, MEM (the exit sets MEM over any mode) and
      the gzip header modes FLAGS .. HCRC: the check is canonical;
    - (2) in the gzip header modes past FLAGS (TIME .. HCRC): flags <> 0 (FLAGS checked its low byte is 8).
    A session starts at HEAD with flags -1 (inflateResetKeep); the zlib header sets flags 0 and check 1; every update of
    a canonical value is canonical ([iadler32_upd_canon_any], any list). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateArms
  ubsan_halts.ZlibSpec.zmodel.ZChecksum ubsan_halts.ZlibSpec.zmodel.ZChkAdl ubsan_halts.ZlibSpec.zmodel.AdlerModel.
Import ListNotations.
Local Open Scope Z_scope.

Local Transparent iadler32_upd UPDATE_CHECK_bytes.

Definition FMTs (s : inflate_state) : Prop :=
  (is_flags s = 0 -> is_mode s <> DICT -> is_mode s <> BAD -> is_mode s <> FLAGS -> is_mode s <> TIME ->
   is_mode s <> OS -> is_mode s <> EXLEN -> is_mode s <> EXTRA -> is_mode s <> NAME -> is_mode s <> COMMENT ->
   is_mode s <> HCRC -> is_mode s <> MEM -> adler_canon (is_check s))
  /\ (is_mode s = TIME \/ is_mode s = OS \/ is_mode s = EXLEN \/ is_mode s = EXTRA \/ is_mode s = NAME
      \/ is_mode s = COMMENT \/ is_mode s = HCRC -> is_flags s <> 0).

Definition FMT (w : iw) : Prop := FMTs (w_s w).

Lemma FMT_state : forall V W, w_s W = w_s V -> FMT V -> FMT W.
Proof. intros V W E H. unfold FMT in *. rewrite E. exact H. Qed.

(** ** adler32: every update of a canonical value is canonical *)

Lemma lor_pack : forall a b, 0 <= a < 2 ^ 16 -> 0 <= b -> Z.lor (b * 2 ^ 16) a = a + b * 2 ^ 16.
Proof.
  intros a b Ha Hb. rewrite <- Z.shiftl_mul_pow2 by lia. rewrite combine_lor by (change (2 ^ 16) with 65536 in Ha; lia).
  rewrite <- Z.add_nocarry_lxor.
  - rewrite Z.shiftl_mul_pow2 by lia. lia.
  - rewrite Z.land_comm. apply land_shiftl_disj; [change (2 ^ 16) with 65536 in *; lia | lia | lia].
Qed.

Lemma canon_pack : forall a b, 0 <= a < ABASE -> 0 <= b < ABASE -> adler_canon (a + b * 2 ^ 16).
Proof.
  intros a b Ha Hb. unfold adler_canon, lo16, hi16. unfold ABASE in *.
  split; [lia|]. split.
  - rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
  - rewrite (Z.mod_small (a + b * 2 ^ 16)) by lia. rewrite Z.div_add by lia. rewrite Z.div_small by lia. lia.
Qed.

Lemma iadler32_upd_canon_any : forall c A, adler_canon c -> adler_canon (iadler32_upd c A).
Proof.
  intros c A (Hc & Hlo & Hhi). unfold lo16, hi16 in Hlo, Hhi. unfold iadler32_upd.
  pose proof (Z.mod_pos_bound c (2 ^ 16) ltac:(lia)) as M1.
  assert (M2 : 0 <= (c mod 2 ^ 32) / 2 ^ 16) by (apply Z.div_pos; [apply Z.mod_pos_bound; lia | lia]).
  assert (MB : forall z, 0 <= z mod ABASE < ABASE) by (intros z; apply Z.mod_pos_bound; unfold ABASE; lia).
  destruct A as [|x [|y A]].
  - cbn [adl_raw]. pose proof (MB (c mod 2 ^ 16)) as B1. pose proof (MB ((c mod 2 ^ 32) / 2 ^ 16)) as B2.
    rewrite lor_pack by (unfold ABASE in *; lia). apply canon_pack; assumption.
  - cbv zeta. pose proof (Z.mod_pos_bound x (2 ^ 8) ltac:(lia)) as Hx.
    destruct (Z.ltb_spec 65520 (c mod 2 ^ 16 + x mod 2 ^ 8)) as [A1|A1];
      [ destruct (Z.ltb_spec 65520 (c mod 2 ^ 16 + x mod 2 ^ 8 - 65521 + (c mod 2 ^ 32) / 2 ^ 16))
      | destruct (Z.ltb_spec 65520 (c mod 2 ^ 16 + x mod 2 ^ 8 + (c mod 2 ^ 32) / 2 ^ 16)) ];
      cbv beta iota; rewrite lor_pack by (unfold ABASE in *; lia); apply canon_pack; unfold ABASE in *; lia.
  - destruct (adl_raw (x :: y :: A) (c mod 2 ^ 16) ((c mod 2 ^ 32) / 2 ^ 16)) as [u v].
    pose proof (MB u) as B1. pose proof (MB v) as B2.
    rewrite lor_pack by (unfold ABASE in *; lia). apply canon_pack; assumption.
Qed.

Lemma upd_canon : forall s c bs, is_flags s = 0 -> adler_canon c -> adler_canon (UPDATE_CHECK_bytes s c bs).
Proof.
  intros s c bs F Hc. unfold UPDATE_CHECK_bytes. rewrite F. cbn [Z.eqb negb]. apply iadler32_upd_canon_any. exact Hc.
Qed.

Lemma canon_init : adler_canon iadler32_init.
Proof. exact adler_canon_1. Qed.
