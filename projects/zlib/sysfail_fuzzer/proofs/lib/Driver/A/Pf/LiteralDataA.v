(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Image Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg PenvA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA CalleeSnp6a CalleeF6a AsanMemset6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
Import ListNotations.
Open Scope Z_scope.

Definition literal_check (a : Z) (s : list Z) : bool :=
  let n := zlength s + 1 in
  spine_row_static_ok (a, s) && spine_row_ro_ok (a, s)
  && existsb (fun g => (fst g =? a) && (snd g =? n)) GlobShzA.ASAN_GLOBALS_A
  && (a <? AddrAS.d_switch__table__dsl_op_name)
  && (0 <=? a) && (a + n <=? 2^60)
  && (shadow_of AddrAS.img_lo <=? shad (64 * (a / 64)))
  && (shad (64 * ((a + n + 63) / 64)) <=? shadow_of AddrAS.img_hi) && (a + zlength s + 8 <=? CalleeSnp6a.A6A_RO_HI).

Lemma literal_checked {rc : runConstT} RNG m a s :
  literal_check a s = true ->
  mem_inv psegsAS m -> GlobShzA.glob_shz_tabA m ->
  ExecF.rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo) ->
  CalleeSnp6a.astr_ok RNG m a s.
Proof.
  intros HC MI G IR. unfold literal_check in HC. apply andb_true_iff in HC as (HC & END). apply Z.leb_le in END. repeat rewrite Bool.andb_true_iff in HC.
  destruct HC as (((((((HS & HR) & HG) & HL) & HA) & HT) & RL) & RH).
  unfold spine_row_static_ok in HS. unfold spine_row_ro_ok in HR. cbn [fst snd] in *.
  repeat rewrite Bool.andb_true_iff in HS, HR. destruct HS as ((B & L) & U). destruct HR as ((R & L') & U').
  repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H end.
  apply Z.ltb_lt in HL.
  assert (GIN : In (a, zlength s + 1) GlobShzA.ASAN_GLOBALS_A) by (apply existsb_exists in HG as ([b n] & I & E); apply andb_true_iff in E as (Brow & Nrow); apply Z.eqb_eq in Brow,Nrow; cbn in Brow,Nrow; subst; exact I).
  destruct (GlobShzA.glob_okA m a (zlength s + 1) G GIN ltac:(unfold GlobShzA.relro_globA; lia)) as (SH & AW).
  unfold CalleeSnp6a.astr_ok. split.
  - eapply ro_bytes_at; [exact MI |exact L'|exact U'|]. apply ro_bytes_b_sound. exact R.
  - split.
    + apply Forall_forall. intros ch I. pose proof (proj1 (forallb_forall _ _) B ch I) as PB.
      apply andb_true_iff in PB as (L1 & L2). apply Z.ltb_lt in L1, L2. lia.
    + split; [exact L|]. split; [exact END|]. split.
      * replace (a + zlength s + 1) with (a + (zlength s + 1)) by lia.
        apply AsanMemset6a.am_unpoisoned_of_shz; try assumption. unfold zlength; lia.
      * split; [exact AW|]. unfold CalleeF6a.win_shad_rng. eapply ExecF.rng_sub; [exact IR|lia|lia].
Qed.
