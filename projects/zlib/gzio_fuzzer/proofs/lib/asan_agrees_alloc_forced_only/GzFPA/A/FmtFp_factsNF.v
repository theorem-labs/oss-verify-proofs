(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/cjson/cjson_read_fuzzer/proofs/lib/A/F_printf_iface.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 51 of its 55 lines of code are new or changed and 436 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/GzFP/P/FmtFp_factsNF.v of this fuzz target, with its module paths changed; 3 of its 57 lines of code are new or changed and 1 line of the source is left out. *)
From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp FmtFpDig FmtFpF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.P Require Import FmtFp_split.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import FmtFp_facts FmtFp_facts2 FmtFp_factsF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Lib Require Import ImageA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Definition D_PINF : Z := 0x7ff0000000000000.
Definition D_NINF : Z := 0xfff0000000000000.
Definition D_QNAN : Z := 0x7ff8000000000000.
Definition dnonfin (d : Z) : Prop := d = D_PINF \/ d = D_NINF \/ d = D_QNAN.

Theorem fmt_fp_f_total_nonfin : forall d, dnonfin d ->
  exists txt ret, fmt_fp [] (f128_of_d d) 0 (-1) 0 CHR_f = Some (txt, ret) /\ zlength txt <= 62 /\ 0 <= ret <= 2100.
Proof.
  intros d [-> | [-> | ->]]; eexists; eexists; (split; [vm_compute; reflexivity|]); vm_compute; repeat split; congruence.
Qed.

Local Ltac run_prefix S1 S2 S3 :=
  rewrite ffp_sign_fst in S1; vm_compute in S1; subst;
  vm_compute in S2; injection S2 as <- <-;
  cbv zeta in S3; vm_compute in S3; destruct S3 as [-> ->].
Local Ltac dig_none S4 := vm_compute in S4; discriminate S4.

Lemma facts_closed : forall y,
  (forall y1 fr e0, fst (fst (ffp_sign y 0)) = y1 -> frexpl FREXPL_FUEL y1 0 = Some (fr, e0) ->
     (let y2 := f128_mul fr (f128_of_i32 2) in let ynz := negb (f128_le y2 F128_ZERO =? 0) in let e2 := if ynz then e0 - 1 - 28 else e0 in -1102 <= e2 <= 1024)
     /\ forall yy e2, (let y2 := f128_mul fr (f128_of_i32 2) in let ynz := negb (f128_le y2 F128_ZERO =? 0) in
                       yy = (if ynz then f128_mul y2 (f128_of_d D_0x1p28) else y2) /\ e2 = (if ynz then e0 - 1 - 28 else e0)) ->
                      fmt_fp_dig DIG_FUEL (zrepeat 0 128, (if e2 <? 0 then 0 else 122), yy) = None) ->
  yn_fact y -> yn_fact (Z.lxor y F128_SIGNBIT) ->
  yn_fact y /\ yn_fact (Z.lxor y F128_SIGNBIT)
  /\ dig_words_fact y 0 /\ e2_range_fact y 0 /\ dn_phase_fact y 0 (-1) CHR_f
  /\ words_all_fact y 0 (-1) CHR_f /\ carry_fact y 0 (-1) CHR_f /\ azr_fact y 0 (-1) CHR_f
  /\ below_a_fact y 0 (-1) CHR_f.
Proof.
  intros y K Y0 Y1.
  assert (RUN : forall p1 r0 big a z, run_to_dn y 0 (-1) CHR_f p1 r0 big a z -> False).
  { intros p1 r0 big a z (y1 & fr & e0 & yy & e2 & b' & z' & yf & s & e2f & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8).
    destruct (K _ _ _ S1 S2) as [_ N]. subst r0. rewrite (N _ _ S3) in S6. discriminate S6. }
  split; [exact Y0|]. split; [exact Y1|].
  split. { intros y1 fr e0 yy e2 b' z' y'' S1 S2 S3 S4. destruct (K _ _ _ S1 S2) as [_ N]. rewrite (N _ _ S3) in S4. discriminate S4. }
  split. { intros y1 fr e0 S1 S2. destruct (K _ _ _ S1 S2) as [R _]. exact R. }
  split. { intros y1 fr e0 yy e2 b' z' y'' s S1 S2 S3 S4 S5. destruct (K _ _ _ S1 S2) as [_ N]. rewrite (N _ _ S3) in S4. discriminate S4. }
  split. { intros p1 r0 big a z R. destruct (RUN _ _ _ _ _ R). }
  split. { intros p1 r0 big a z R. destruct (RUN _ _ _ _ _ R). }
  split. { intros p1 r0 big a z R. destruct (RUN _ _ _ _ _ R). }
  intros p1 r0 big a z R. destruct (RUN _ _ _ _ _ R).
Qed.

Local Ltac closed_run :=
  intros y1 fr e0 S1 S2; rewrite ffp_sign_fst in S1; vm_compute in S1; subst y1; vm_compute in S2; injection S2 as <- <-;
  split; [vm_compute; split; congruence|];
  intros yy e2 S3; cbv zeta in S3; vm_compute in S3; destruct S3 as [-> ->]; vm_compute; reflexivity.

Theorem fmt_f_facts_nonfin : forall d, dnonfin d -> fmt_f_facts d.
Proof.
  intros d [-> | [-> | ->]]; unfold fmt_f_facts; cbv zeta; apply facts_closed;
    first [ closed_run | (left; vm_compute; congruence) ].
Qed.
