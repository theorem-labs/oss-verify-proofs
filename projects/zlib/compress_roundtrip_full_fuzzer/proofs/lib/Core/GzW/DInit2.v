(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 4033031eea16deb08fba33ef67fe66c0 *)
                                                  
(** * GzW.DInit2: deflateInit2_(strm, level, Z_DEFLATED, 31, 8, strategy, version, 112) on gzio_fuzzer's image
(* reloc_lits: moved to the unpatched link (inv3) *)

    gz_init's call (gzwrite.c): windowBits MAX_WBITS + 16 (the gzip wrapper), memLevel DEF_MEM_LEVEL, zalloc /
    zfree / opaque NULL, any level and strategy (an invalid one gives Z_STREAM_ERROR).

    [dinit2_prefix]: from the entry (       ) to either the Z_STREAM_ERROR return or the first allocation, the
    call of strm->zalloc = zcalloc (at        ) for the state (1 x 5968 bytes).  On the way the stream gets
    msg = NULL, zalloc = zcalloc, zfree = zcfree, opaque = NULL (also on the error path: zlib sets them before
    it checks the parameters).

    1.4 (       ,           ): the prologue also saves s8 at 0(sp), so the frame's bottom slot is [C8 s8] and the
    success continuation no longer takes the 1.3.1 junk bytes of that slot (callers drop that binder);
    zcalloc / zcfree are formed pc-relative (auipc + add), so the prefix reads no GOT slot; the state is 5968
    bytes. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr ubsan_halts.Lib.Cells.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit
  Core.P.Z_dview Core.P.Z_drep Core.P.Z_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_DINIT2 : Z := 0x18a2c.

(** the GOT entry deflateInit2_'s error path reads (       ): z_errmsg. 1.4: zcalloc / zcfree are file-static and
    taken pc-relative, so they have no GOT slot. *)

(** the level after Z_DEFAULT_COMPRESSION (-1) *)
Definition dinit_lv (level : Z) : Z := if level =? -1 then 6 else level.

(** the parameters deflateInit2_ accepts, at windowBits 31 and memLevel 8 *)
Definition dinit_ok (level strategy : Z) : bool :=
  (0 <=? dinit_lv level) && (dinit_lv level <=? 9) && (0 <=? strategy) && (strategy <=? 4).

Lemma dinit_lv_range : forall level, - 2 ^ 31 <= level < 2 ^ 31 -> - 2 ^ 31 <= dinit_lv level < 2 ^ 31.
Proof. intros level H. unfold dinit_lv. destruct (Z.eqb_spec level (-1)); lia. Qed.

(** a C int read as a 64-bit unsigned is at most [k] (small) only if it is in [0, k] *)
Lemma int_ule_small : forall v k, - 2 ^ 31 <= v < 2 ^ 31 -> 0 <= k < 2 ^ 31 -> v mod 18446744073709551616 <= k -> 0 <= v <= k.
Proof.
  intros v k Hv Hk H. destruct (Z_lt_le_dec v 0) as [Hn|Hp].
  - replace (v mod 18446744073709551616) with (v + 18446744073709551616) in H by (apply Z.mod_unique with (-1); lia). lia.
  - rewrite Z.mod_small in H by lia. lia.
Qed.

Lemma dinit_ok_bad_sg : forall level strategy, - 2 ^ 31 <= strategy < 2 ^ 31 -> 4 < strategy mod 18446744073709551616 ->
  dinit_ok level strategy = false.
Proof.
  intros level strategy R K. destruct (dinit_ok level strategy) eqn:E; [|reflexivity]. exfalso.
  unfold dinit_ok in E. rewrite !andb_true_iff in E. destruct E as [[[_ _] E3] E4]. apply Z.leb_le in E3, E4.
  rewrite Z.mod_small in K by lia. lia.
Qed.

Lemma dinit_ok_bad_lv : forall level strategy, - 2 ^ 31 <= level < 2 ^ 31 -> 9 < dinit_lv level mod 18446744073709551616 ->
  dinit_ok level strategy = false.
Proof.
  intros level strategy R K. destruct (dinit_ok level strategy) eqn:E; [|reflexivity]. exfalso.
  unfold dinit_ok in E. rewrite !andb_true_iff in E. destruct E as [[[E1 E2] _] _]. apply Z.leb_le in E1, E2.
  rewrite Z.mod_small in K by lia. lia.
Qed.

Lemma dinit_ok_good : forall level strategy, - 2 ^ 31 <= level < 2 ^ 31 -> - 2 ^ 31 <= strategy < 2 ^ 31 ->
  strategy mod 18446744073709551616 <= 4 -> dinit_lv level mod 18446744073709551616 <= 9 ->
  dinit_ok level strategy = true /\ 0 <= strategy <= 4 /\ 0 <= dinit_lv level <= 9.
Proof.
  intros level strategy RL RS KS KL.
  pose proof (int_ule_small strategy 4 RS ltac:(lia) KS) as HS.
  pose proof (int_ule_small (dinit_lv level) 9 (dinit_lv_range level RL) ltac:(lia) KL) as HL.
  split; [|split; assumption]. unfold dinit_ok. rewrite !andb_true_iff, !Z.leb_le. lia.
Qed.

(** the stream's private cells from msg (offset 48) to opaque, after the prefix *)
Definition dinit_priv (jstate : word) : list cell :=
  [C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)].

