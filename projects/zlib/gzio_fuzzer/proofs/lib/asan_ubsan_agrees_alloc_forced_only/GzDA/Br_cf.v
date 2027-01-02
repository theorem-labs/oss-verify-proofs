(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/Zg_defl_pathi.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 167 of its 210 lines of code are new or changed and 710 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDA/Br_cf.v of this fuzz target, with its module paths changed. *)
(** * GzDA.Br_cf: the block functions gzio adds keep the config fields, and block_done means a flush other than 0
    and Z_FINISH

    The source's [Br_cf_s5] has these for deflate_stored ([CF_stored], [sto_bstate]) and deflate_fast
    ([CF_fast], [fast_bstate]), and deflate_slow only at flush 0/4/5 ([slow_frames5]).  Here: deflate_slow at any
    flush ([slow_frames_any]), deflate_huff ([CF_huff], [huff_bstate]) and deflate_rle ([CF_rle], [rle_bstate]),
    over the kit's loop bodies [hf_body] / [rl_body] and its safety predicates [huff_ok] / [rle_ok]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateRel RefDeflSafeG RefDeflSafeT RefDeflSafeFB RefDeflSafeLF RefDeflSafeF RefDeflSafeL0 RefDeflSafeL2 RefDeflSafeL5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI3 RefDeflSafeI4 RefDeflSafeI6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel FlushBlockModel RefDeflFastM RefDeflFast1 RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BoundFw BoundSlow BoundPat.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_cf_s5.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** ** deflate_slow at any flush (the source's [slow_frames5] without its flush restriction) *)

Theorem slow_frames_any : forall c0 s flush, FB_CALL -> BFPRE c0 s flush -> dmode s = 4 ->
  let r := deflate_slow s flush in
  CF (fst r) = CF s /\ (snd r = block_done -> flush <> Z_NO_FLUSH /\ flush <> Z_FINISH).
Proof.
  intros c0 s flush HFB (HC0 & HDC & Hp & Hst & Hfl) Hm.
  assert (HF : STI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  pose proof HDC as [[D X] V].
  assert (Hmz : 0 <= lz_meas s) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
  destruct (sloop c0 s flush HC0 HFB (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as [_ HR].
  pose proof (loop_noflush_some c0 s flush HC0 HFB (lz_fuel s) s) as NS.
  pose proof (cfloop c0 s flush HC0 HFB (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as CL.
  cbv zeta. rewrite deflate_slow_eq.
  set (lp := deflate_slow_loop (lz_fuel s) s flush) in *. clearbody lp. destruct lp as [s1 o]. cbn [fst snd] in *.
  destruct o as [bs|].
  - cbn [fst snd]. destruct HR as (_ & _ & _ & ->). split; [exact CL| intros HH; discriminate HH].
  - assert (CU' : CF (if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) = CF s)
      by (destruct (negb _); [rewrite CF_break1|]; exact CL).
    cbv zeta.
    set (u := if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) in *. clearbody u.
    split; [rewrite CF_deflate_tail, CF_tail_st; exact CU'|].
    intros BD. split.
    + intros F0. exact (NS F0 HF (lz_fuel_meas s Hmz) eq_refl).
    + exact (deflate_tail_bstate _ _ BD).
Qed.

(** ** deflate_huff, over the kit's [hf_body] *)

Lemma CF_set_ml : forall s v, CF (set_match_length s v) = CF s. Proof. reflexivity. Qed.

Lemma CF_hf_fill : forall s flush, CF (fst (hf_fill s flush)) = CF s.
Proof.
  intros s flush. unfold hf_fill. destruct (ds_lookahead s =? 0); [|reflexivity]. cbv zeta.
  destruct (ds_lookahead (fill_window s) =? 0); [destruct (flush =? Z_NO_FLUSH)|]; cbn [fst]; apply CF_fill_window.
Qed.

(** stated over a variable, then rewritten: a [change] here, under [st_bflush0], sent the kernel's Qed past a
    minute *)
Lemma hf_tally_st : forall s1, hf_tally s1 = st_lit (set_match_length s1 0).
Proof. intros s1. reflexivity. Qed.

Lemma CF_hf_body : forall s flush, CF (fst (hf_body s flush)) = CF s.
Proof.
  intros s flush. unfold hf_body. pose proof (CF_hf_fill s flush) as E1.
  destruct (hf_fill s flush) as [s1 [o|]]; cbn [fst snd] in E1 |- *; [exact E1|].
  rewrite (hf_tally_st s1).
  pose proof (CF_st_lit (set_match_length s1 0)) as E2. rewrite CF_set_ml in E2.
  destruct (st_lit (set_match_length s1 0)) as [s3 b]. cbn [fst snd] in E2 |- *.
  change (st_bflush0 s3 b) with (st_bflush s3 b). rewrite CF_st_bflush, E2. exact E1.
Qed.

Lemma CF_hloop : forall fuel s flush, CF (fst (deflate_huff_loop fuel s flush)) = CF s.
Proof.
  induction fuel as [|f IH]; intros s flush; [reflexivity|].
  rewrite hloop_step. pose proof (CF_hf_body s flush) as E.
  destruct (snd (hf_body s flush)); cbn [fst]; [rewrite IH; exact E | exact E | exact E].
Qed.

Theorem CF_huff : forall s flush, CF (fst (deflate_huff s flush)) = CF s.
Proof.
  intros s flush. unfold deflate_huff. pose proof (CF_hloop (lz_fuel s) s flush) as EL.
  destruct (deflate_huff_loop (lz_fuel s) s flush) as [s1 [bs|]]; cbn [fst] in EL |- *; [exact EL|].
  cbv zeta. rewrite CF_deflate_tail, CF_set_insert. exact EL.
Qed.

Lemma hf_fill_ret : forall s flush bs, snd (hf_fill s flush) = Some (LRet bs) -> bs = need_more.
Proof.
  intros s flush bs. unfold hf_fill. destruct (ds_lookahead s =? 0); [|cbn [snd]; intros E; discriminate E]. cbv zeta.
  destruct (ds_lookahead (fill_window s) =? 0); [destruct (flush =? Z_NO_FLUSH)|]; cbn [snd]; intros E;
    [injection E as E; symmetry; exact E | discriminate E | discriminate E].
Qed.

Lemma hf_fill_nobreak0 : forall s, snd (hf_fill s Z_NO_FLUSH) <> Some LBreak.
Proof.
  intros s. unfold hf_fill. destruct (ds_lookahead s =? 0); [|cbn [snd]; intros E; discriminate E]. cbv zeta.
  change (Z_NO_FLUSH =? Z_NO_FLUSH) with true.
  destruct (ds_lookahead (fill_window s) =? 0); cbn [snd]; intros E; discriminate E.
Qed.

Lemma hf_body_ret : forall s flush bs, snd (hf_body s flush) = LRet bs -> bs = need_more.
Proof.
  intros s flush bs. unfold hf_body. pose proof (hf_fill_ret s flush) as R.
  destruct (hf_fill s flush) as [s1 [o|]]; cbn [fst snd] in R |- *; [intros E; subst o; exact (R bs eq_refl)|].
  destruct (hf_tally s1) as [s3 b]. change (st_bflush0 s3 b) with (st_bflush s3 b). apply st_bflush_ret.
Qed.

Lemma hf_body_nobreak0 : forall s, snd (hf_body s Z_NO_FLUSH) <> LBreak.
Proof.
  intros s. unfold hf_body. pose proof (hf_fill_nobreak0 s) as NB.
  destruct (hf_fill s Z_NO_FLUSH) as [s1 [o|]]; cbn [fst snd] in NB |- *; [intros E; subst o; exact (NB eq_refl)|].
  destruct (hf_tally s1) as [s3 b]. change (st_bflush0 s3 b) with (st_bflush s3 b). apply st_bflush_nobreak.
Qed.

Lemma hloop_ret : forall fuel s flush bs, snd (deflate_huff_loop fuel s flush) = Some bs -> bs = need_more.
Proof.
  induction fuel as [|f IH]; intros s flush bs; [cbn; intros E; discriminate E|]. rewrite hloop_step.
  pose proof (hf_body_ret s flush) as R.
  destruct (snd (hf_body s flush)) as [| |bs']; cbn [snd]; [apply IH | intros E; discriminate E |].
  intros E. injection E as E. subst bs'. exact (R bs eq_refl).
Qed.

Lemma hloop_noflush : forall (FB : deflate_state -> option Z -> Z -> Z -> Prop) fuel s,
  hf_loop_ok FB fuel s Z_NO_FLUSH -> snd (deflate_huff_loop fuel s Z_NO_FLUSH) <> None.
Proof.
  intros FB. induction fuel as [|f IH]; intros s HL; [exact (False_ind _ HL)|].
  destruct HL as [_ HL]. rewrite hloop_step.
  pose proof (hf_body_nobreak0 s) as NB.
  destruct (snd (hf_body s Z_NO_FLUSH)); [exact (IH _ HL) | exfalso; exact (NB eq_refl) | cbn [snd]; intros HH; discriminate HH].
Qed.

Theorem huff_bstate : forall FB s flush, huff_ok FB s flush -> snd (deflate_huff s flush) = block_done ->
  flush <> Z_NO_FLUSH /\ flush <> Z_FINISH.
Proof.
  intros FB s flush (HL & _). unfold deflate_huff.
  pose proof (hloop_ret (lz_fuel s) s flush) as R.
  assert (NB : flush = Z_NO_FLUSH -> snd (deflate_huff_loop (lz_fuel s) s flush) <> None)
    by (intros F; rewrite F in HL |- *; exact (hloop_noflush FB _ _ HL)).
  destruct (deflate_huff_loop (lz_fuel s) s flush) as [s1 [bs|]]; cbn [fst snd] in R, NB |- *.
  - intros E. exfalso. rewrite (R bs eq_refl) in E. discriminate E.
  - cbv zeta. intros E. split; [intros F; exact (NB F eq_refl) | exact (deflate_tail_bstate _ _ E)].
Qed.

(** ** deflate_rle, over the kit's [rl_body] *)

Lemma CF_rl_fill : forall s flush, CF (fst (rl_fill s flush)) = CF s.
Proof.
  intros s flush. unfold rl_fill. destruct (ds_lookahead s <=? MAX_MATCH); [|reflexivity]. cbv zeta.
  destruct ((ds_lookahead (fill_window s) <=? MAX_MATCH) && (flush =? Z_NO_FLUSH)); [cbn [fst]; apply CF_fill_window|].
  destruct (ds_lookahead (fill_window s) =? 0); cbn [fst]; apply CF_fill_window.
Qed.

Lemma CF_rl_run : forall s, CF (rl_run s) = CF s.
Proof.
  intros s. unfold rl_run. cbv zeta.
  destruct ((MIN_MATCH <=? ds_lookahead (set_match_length s 0)) && (0 <? ds_strstart (set_match_length s 0))); [|reflexivity].
  destruct (rle_cmpk 3 (ds_window (set_match_length s 0)) _ _) as [scan ok].
  destruct ok; [|reflexivity]. destruct (_ <? _); reflexivity.
Qed.

Lemma CF_rl_tally : forall s, CF (fst (rl_tally s)) = CF s.
Proof.
  intros s. unfold rl_tally. destruct (MIN_MATCH <=? ds_match_length s).
  - pose proof (tally_dist_facts s 1 (ds_match_length s - MIN_MATCH)) as (TK & _). cbv zeta in TK.
    pose proof (CF_tally_keep _ _ TK) as E. destruct (tr_tally_dist s 1 _) as [t b]. cbv zeta. cbn [fst] in E |- *.
    rewrite <- E. reflexivity.
  - pose proof (tally_lit_facts s (arr_get (ds_window s) (ds_strstart s))) as (TK & _). cbv zeta in TK.
    pose proof (CF_tally_keep _ _ TK) as E. destruct (tr_tally_lit s _) as [t b]. cbv zeta. cbn [fst] in E |- *.
    rewrite <- E. reflexivity.
Qed.

Lemma CF_rl_body : forall s flush, CF (fst (rl_body s flush)) = CF s.
Proof.
  intros s flush. unfold rl_body. pose proof (CF_rl_fill s flush) as E1.
  destruct (rl_fill s flush) as [s1 [o|]]; cbn [fst snd] in E1 |- *; [exact E1|].
  pose proof (CF_rl_tally (rl_run s1)) as E2. rewrite CF_rl_run in E2.
  destruct (rl_tally (rl_run s1)) as [s3 b]. cbn [fst snd] in E2 |- *.
  change (st_bflush0 s3 b) with (st_bflush s3 b). rewrite CF_st_bflush, E2. exact E1.
Qed.

Lemma CF_rloop : forall fuel s flush, CF (fst (deflate_rle_loop fuel s flush)) = CF s.
Proof.
  induction fuel as [|f IH]; intros s flush; [reflexivity|].
  rewrite rloop_step. pose proof (CF_rl_body s flush) as E.
  destruct (snd (rl_body s flush)); cbn [fst]; [rewrite IH; exact E | exact E | exact E].
Qed.

Theorem CF_rle : forall s flush, CF (fst (deflate_rle s flush)) = CF s.
Proof.
  intros s flush. unfold deflate_rle. pose proof (CF_rloop (lz_fuel s) s flush) as EL.
  destruct (deflate_rle_loop (lz_fuel s) s flush) as [s1 [bs|]]; cbn [fst] in EL |- *; [exact EL|].
  cbv zeta. rewrite CF_deflate_tail, CF_set_insert. exact EL.
Qed.

Lemma rl_fill_ret : forall s flush bs, snd (rl_fill s flush) = Some (LRet bs) -> bs = need_more.
Proof.
  intros s flush bs. unfold rl_fill. destruct (ds_lookahead s <=? MAX_MATCH); [|cbn [snd]; intros E; discriminate E]. cbv zeta.
  destruct ((ds_lookahead (fill_window s) <=? MAX_MATCH) && (flush =? Z_NO_FLUSH));
    [cbn [snd]; intros E; injection E as E; symmetry; exact E|].
  destruct (ds_lookahead (fill_window s) =? 0); cbn [snd]; intros E; discriminate E.
Qed.

Lemma rl_fill_nobreak0 : forall s, snd (rl_fill s Z_NO_FLUSH) <> Some LBreak.
Proof.
  intros s. unfold rl_fill. destruct (ds_lookahead s <=? MAX_MATCH); [|cbn [snd]; intros E; discriminate E]. cbv zeta.
  change (Z_NO_FLUSH =? Z_NO_FLUSH) with true. rewrite andb_true_r.
  destruct (Z.leb_spec (ds_lookahead (fill_window s)) MAX_MATCH) as [L|L]; cbn [snd]; [intros E; discriminate E|].
  destruct (Z.eqb_spec (ds_lookahead (fill_window s)) 0) as [E0|E0]; cbn [snd]; [| intros E; discriminate E].
  exfalso. rewrite E0 in L. unfold MAX_MATCH in L. lia.
Qed.

Lemma rl_body_ret : forall s flush bs, snd (rl_body s flush) = LRet bs -> bs = need_more.
Proof.
  intros s flush bs. unfold rl_body. pose proof (rl_fill_ret s flush) as R.
  destruct (rl_fill s flush) as [s1 [o|]]; cbn [fst snd] in R |- *; [intros E; subst o; exact (R bs eq_refl)|].
  destruct (rl_tally (rl_run s1)) as [s3 b]. change (st_bflush0 s3 b) with (st_bflush s3 b). apply st_bflush_ret.
Qed.

Lemma rl_body_nobreak0 : forall s, snd (rl_body s Z_NO_FLUSH) <> LBreak.
Proof.
  intros s. unfold rl_body. pose proof (rl_fill_nobreak0 s) as NB.
  destruct (rl_fill s Z_NO_FLUSH) as [s1 [o|]]; cbn [fst snd] in NB |- *; [intros E; subst o; exact (NB eq_refl)|].
  destruct (rl_tally (rl_run s1)) as [s3 b]. change (st_bflush0 s3 b) with (st_bflush s3 b). apply st_bflush_nobreak.
Qed.

Lemma rloop_ret : forall fuel s flush bs, snd (deflate_rle_loop fuel s flush) = Some bs -> bs = need_more.
Proof.
  induction fuel as [|f IH]; intros s flush bs; [cbn; intros E; discriminate E|]. rewrite rloop_step.
  pose proof (rl_body_ret s flush) as R.
  destruct (snd (rl_body s flush)) as [| |bs']; cbn [snd]; [apply IH | intros E; discriminate E |].
  intros E. injection E as E. subst bs'. exact (R bs eq_refl).
Qed.

Lemma rloop_noflush : forall (FB : deflate_state -> option Z -> Z -> Z -> Prop) fuel s,
  rl_loop_ok FB fuel s Z_NO_FLUSH -> snd (deflate_rle_loop fuel s Z_NO_FLUSH) <> None.
Proof.
  intros FB. induction fuel as [|f IH]; intros s HL; [exact (False_ind _ HL)|].
  destruct HL as [_ HL]. rewrite rloop_step.
  pose proof (rl_body_nobreak0 s) as NB.
  destruct (snd (rl_body s Z_NO_FLUSH)); [exact (IH _ HL) | exfalso; exact (NB eq_refl) | cbn [snd]; intros HH; discriminate HH].
Qed.

Theorem rle_bstate : forall FB s flush, rle_ok FB s flush -> snd (deflate_rle s flush) = block_done ->
  flush <> Z_NO_FLUSH /\ flush <> Z_FINISH.
Proof.
  intros FB s flush (HL & _). unfold deflate_rle.
  pose proof (rloop_ret (lz_fuel s) s flush) as R.
  assert (NB : flush = Z_NO_FLUSH -> snd (deflate_rle_loop (lz_fuel s) s flush) <> None)
    by (intros F; rewrite F in HL |- *; exact (rloop_noflush FB _ _ HL)).
  destruct (deflate_rle_loop (lz_fuel s) s flush) as [s1 [bs|]]; cbn [fst snd] in R, NB |- *.
  - intros E. exfalso. rewrite (R bs eq_refl) in E. discriminate E.
  - cbv zeta. intros E. split; [intros F; exact (NB F eq_refl) | exact (deflate_tail_bstate _ _ E)].
Qed.
