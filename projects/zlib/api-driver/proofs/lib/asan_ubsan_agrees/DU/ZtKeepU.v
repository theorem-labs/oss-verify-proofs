(* unit-d (Part D, LibRepU revision 3,           ): the zmodel calls keep a stream's header pointer — a deflate state's
   [ds_gzhead], an inflate state's [is_head] — or set it to 0 (inflateResetKeep's head = Z_NULL; deflateInit's s_setup).
   These are the per-call facts a re-file / create site needs for LibRepU.zt_slot_ok (            's                proved
   at MODEL level, the call statements unchanged). The [*_ikp]-style shape of DslSpec/ZArmsInf1-2 is followed: an equation
   on the call's result in, the field fact out. The setter chains are reduced by [cbn] on a VARIABLE state (never a
   destructed record: conversion through 80-field records is the cost DslSpec/ZDefKeepG warns about). *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState InflateState Trees DeflateLz Deflate DeflateApi2
  Inflate InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog InflateSync.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14.   (* zlib 1.4 (      ): the 1.4 rows; its closure sets no flag *)
Import ListNotations.
Local Open Scope Z_scope.

Ltac ifs := repeat (match goal with |- context [if ?c then _ else _] => destruct c end).
(* ===================================================================== *)
(** ** inflate *)
(* ===================================================================== *)
Lemma iprime_head : forall s bits value s' rc, inflatePrime_m s bits value = (s', rc) -> is_head s' = is_head s.
Proof.
  intros s bits value s' rc E. unfold inflatePrime_m in E.
  destruct (inflateStateCheck s); [injection E as <- _; reflexivity|].
  destruct (bits =? 0); [injection E as <- _; reflexivity|].
  destruct (bits <? 0); [injection E as <- _; cbn; reflexivity|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- _; cbn; reflexivity.
Qed.
Lemma ivalidate_head : forall s c s' rc, inflateValidate_m s c = (s', rc) -> is_head s' = is_head s.
Proof.
  intros s c s' rc E. unfold inflateValidate_m in E.
  destruct (inflateStateCheck s); [injection E as <- _; reflexivity|]. match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- _; cbn; reflexivity.
Qed.
(* zlib 1.4 (      ,           ): arm 21's row is Api14.inflateValidate14_m (it also updates reqwrap) *)
Lemma ivalidate14_head : forall s c s' rc,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.inflateValidate14_m s c = (s', rc) -> is_head s' = is_head s.
Proof.
  intros s c s' rc E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.inflateValidate14_m in E.
  destruct (inflateStateCheck s); [injection E as <- _; reflexivity|].
  cbv zeta in E. destruct (negb (c =? 0) && negb (is_wrap s =? 0)); destruct (_ && _) in E; injection E as <- _; reflexivity.
Qed.
Lemma iundermine_head : forall s c s' rc, inflateUndermine_m s c = (s', rc) -> is_head s' = is_head s.
Proof.
  intros s c s' rc E. unfold inflateUndermine_m in E. destruct (inflateStateCheck s); injection E as <- _; cbn; reflexivity.
Qed.
(** inflateResetKeep clears the header pointer (state->head = Z_NULL); a failed check keeps the state *)
Lemma iresetkeep_head : forall iv s z s' z' rc, inflateResetKeep iv s z = (s', z', rc) -> is_head s' = is_head s \/ is_head s' = 0.
Proof.
  intros iv s z s' z' rc E. unfold inflateResetKeep, auxp in E.
  destruct (inflateStateCheck s); [injection E as <- _ _; left; reflexivity|].
  right. destruct (iv_aux iv); injection E as <- _ _; cbn; reflexivity.
Qed.
Lemma ireset_head : forall iv s z s' z' rc, inflateReset iv s z = (s', z', rc) -> is_head s' = is_head s \/ is_head s' = 0.
Proof.
  intros iv s z s' z' rc E. unfold inflateReset in E.
  destruct (inflateStateCheck s); [injection E as <- _ _; left; reflexivity|].
  destruct (iresetkeep_head _ _ _ _ _ _ E) as [H|H]; [left; rewrite H; cbn; reflexivity| right; exact H].
Qed.
(** inflateGetHeader points the state at the new header (or fails and keeps it), and keeps the struct's strings *)
Lemma igetheader_head : forall s hid h s' rc h', inflateGetHeader_m s hid h = (s', rc, h') -> is_head s' = hid \/ is_head s' = is_head s.
Proof.
  intros s hid h s' rc h' E. unfold inflateGetHeader_m in E.
  destruct (inflateStateCheck s); [injection E as <- _ _; right; reflexivity|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- _ _; [right; reflexivity| left; cbn; reflexivity].
Qed.
Lemma igetheader_strs : forall s hid h s' rc h', inflateGetHeader_m s hid h = (s', rc, h') ->
  gzh_name h' = gzh_name h /\ gzh_comment h' = gzh_comment h.
Proof.
  intros s hid h s' rc h' E. unfold inflateGetHeader_m in E.
  destruct (inflateStateCheck s); [injection E as _ _ <-; split; reflexivity|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as _ _ <-; split; reflexivity.
Qed.
(** inflateSync: sync_drain touches hold / bits; the rest are setters and inflateReset (DslSpec/ZArmsInf4.isync_facts's walk) *)
Lemma ih_sync_drain : forall f s acc, is_head (fst (InflateSync.sync_drain f s acc)) = is_head s.
Proof.
  induction f as [|f IH]; intros s acc; cbn [InflateSync.sync_drain]; [reflexivity|].
  destruct (Z.leb 8 (is_bits s)); [| reflexivity]. rewrite IH. cbn. reflexivity.
Qed.
Lemma isync_head : forall iv st zc st' zr, InflateSync.inflateSync_m iv st zc = (st', zr) -> is_head st' = is_head st \/ is_head st' = 0.
Proof.
  intros iv st zc st' zr E. revert E. unfold InflateSync.inflateSync_m.
  destruct (inflateStateCheck st); [intros E; injection E as <- _; left; reflexivity|].
  lazymatch goal with |- (if ?c then _ else _) = _ -> _ => destruct c end; [intros E; injection E as <- _; left; reflexivity|].
  lazymatch goal with |- context [InflateSync.syncsearch (is_have (if ?c then ?A else st)) (zc_input zc)] =>
    assert (H1 : is_head (if c then A else st) = is_head st);
    [| generalize H1; generalize (if c then A else st); intros s1 K1 E]
  end.
  { destruct (negb (Z.eqb (is_mode st) SYNC)); [| reflexivity].
    lazymatch goal with |- context [InflateSync.sync_drain ?f ?s2 []] =>
      pose proof (ih_sync_drain f s2 []) as KD; destruct (InflateSync.sync_drain f s2 []) as [s3 buf]; cbn [fst] in KD end.
    cbv beta iota. destruct (InflateSync.syncsearch _ _) as [got x]. cbn. rewrite KD. cbn. reflexivity. }
  destruct (InflateSync.syncsearch (is_have s1) (zc_input zc)) as [got len].
  destruct (negb (Z.eqb (is_have (iset_have s1 got)) 4)).
  { injection E as <- _. left. cbn. exact K1. }
  match type of E with context [inflateReset iv ?s3 ?z3] =>
    assert (K3 : is_head s3 = is_head s1) by (destruct (Z.eqb _ (-1)); cbn; reflexivity);
    destruct (inflateReset iv s3 z3) as [[s4 z4] r4] eqn:E4
  end.
  injection E as <- _.
  destruct (ireset_head iv _ _ _ _ _ E4) as [H|H]; [left|right]; destruct (iv_16 iv); try destruct (Z.eqb (is_wbits _) 0);
    cbn; first [rewrite H, K3; exact K1 | exact H].
Qed.
(** inflateReset2 (an SM computation: it may free the window first): a result it RETURNS (the leaf U_zleaf.zliftD_leaf
    hands back) has the header id cleared or kept *)
Lemma mbind_ret_inv : forall {A B} (m : Prog.M A) (f : A -> Prog.M B) b, Prog.mbind m f = Prog.MRet b ->
  exists a, m = Prog.MRet a /\ f a = Prog.MRet b.
Proof.
  intros A B m f b H. destruct m as [a|bs k|c|k]; cbn in H; [exists a; split; [reflexivity| exact H]| discriminate H| discriminate H| discriminate H].
Qed.
Lemma ireset2_head : forall iv St (hooks : zhooks St) s z wb g s' z' rc g',
  inflateReset2 iv hooks s z wb g = Prog.MRet ((s', z', rc), g') -> is_head s' = is_head s \/ is_head s' = 0.
Proof.
  intros iv St hooks s z wb g s' z' rc g' E. unfold inflateReset2 in E.
  destruct (inflateStateCheck s); [unfold sret in E; injection E as <- _ _ _; left; reflexivity|].
  match type of E with context [match ?t with _ => _ end] => destruct t as [[bad wrap] wb'] end.
  destruct bad; [unfold sret in E; injection E as <- _ _ _; left; reflexivity|].
  match type of E with context [if ?c then _ else _] => destruct c end; [unfold sret in E; injection E as <- _ _ _; left; reflexivity|].
  unfold sbind in E. apply mbind_ret_inv in E. destruct E as ([s1 g1] & E1 & E2). cbv beta zeta in E2. cbn [fst snd] in E2.
  unfold sret in E2. injection E2 as E2 _.
  assert (H1 : is_head s1 = is_head s).
  { destruct (is_window_blk s) as [b|].
    - match type of E1 with context [if ?c then _ else _] => destruct c end.
      + unfold sbind in E1. apply mbind_ret_inv in E1. destruct E1 as (u & _ & E1). cbv beta in E1. unfold sret in E1.
        injection E1 as <- _. cbn. reflexivity.
      + unfold sret in E1. injection E1 as <- _. reflexivity.
    - unfold sret in E1. injection E1 as <- _. reflexivity. }
  (* zlib 1.4 (      ): inflateReset2 also sets reqwrap / reqbits, so the state it resets is left to unification *)
  destruct (ireset_head iv _ z s' z' rc E2) as [H|H]; [left; rewrite H; cbn; exact H1| right; exact H].
Qed.
(** ... and a reset that SUCCEEDS always clears it; so a stream inflateInit2 returns has no header (the post fact ZiStmtDU's
    inflateInit2 statement states, through U_zleaf.zliftD_leaf) *)
Lemma iresetkeep_ok0 : forall iv s z s' z' rc, inflateResetKeep iv s z = (s', z', rc) -> rc = Z_OK -> is_head s' = 0.
Proof.
  intros iv s z s' z' rc E Hrc. unfold inflateResetKeep, auxp in E.
  destruct (inflateStateCheck s); [injection E as _ _ <-; cbv in Hrc; discriminate Hrc|].
  destruct (iv_aux iv); injection E as <- _ _; cbn; reflexivity.
Qed.
Lemma ireset_ok0 : forall iv s z s' z' rc, inflateReset iv s z = (s', z', rc) -> rc = Z_OK -> is_head s' = 0.
Proof.
  intros iv s z s' z' rc E Hrc. unfold inflateReset in E.
  destruct (inflateStateCheck s); [injection E as _ _ <-; cbv in Hrc; discriminate Hrc|].
  exact (iresetkeep_ok0 _ _ _ _ _ _ E Hrc).
Qed.
Lemma ireset2_ok0 : forall iv St (hooks : zhooks St) s z wb g s' z' rc g',
  inflateReset2 iv hooks s z wb g = Prog.MRet ((s', z', rc), g') -> rc = Z_OK -> is_head s' = 0.
Proof.
  intros iv St hooks s z wb g s' z' rc g' E Hrc. unfold inflateReset2 in E.
  destruct (inflateStateCheck s); [unfold sret in E; injection E as _ _ <- _; cbv in Hrc; discriminate Hrc|].
  match type of E with context [match ?t with _ => _ end] => destruct t as [[bad wrap] wb'] end.
  destruct bad; [unfold sret in E; injection E as _ _ <- _; cbv in Hrc; discriminate Hrc|].
  match type of E with context [if ?c then _ else _] => destruct c end;
    [unfold sret in E; injection E as _ _ <- _; cbv in Hrc; discriminate Hrc|].
  unfold sbind in E. apply mbind_ret_inv in E. destruct E as ([s1 g1] & _ & E2). cbv beta zeta in E2. cbn [fst snd] in E2.
  unfold sret in E2. injection E2 as E2 _.
  exact (ireset_ok0 _ _ _ _ _ _ E2 Hrc).
Qed.
Lemma iinit2_head : forall iv St (hooks : zhooks St) zc wb g st zr g',
  inflateInit2_m iv hooks zc wb g = Prog.MRet ((Some st, zr), g') -> is_head st = 0.
Proof.
  intros iv St hooks zc wb g st zr g' E. unfold inflateInit2_m, sbind in E. apply mbind_ret_inv in E.
  destruct E as ([r g1] & _ & E). cbv beta in E. cbn [fst snd] in E.
  destruct r as [[b gr]|]; [| unfold sret in E; congruence].
  cbv zeta in E. apply mbind_ret_inv in E. destruct E as ([[[s2 z2] ret] g2] & E1 & E). cbv beta iota in E. cbn [fst snd] in E.
  destruct (negb (ret =? Z_OK)) eqn:Hr;
    [apply mbind_ret_inv in E; destruct E as (u & _ & E); cbv beta in E; unfold sret in E; congruence|].
  unfold sret in E. injection E as <- _ _.
  apply (ireset2_ok0 _ _ _ _ _ _ _ _ _ _ _ E1). apply Bool.negb_false_iff in Hr. apply Z.eqb_eq. exact Hr.
Qed.
Lemma ireset2_m_head : forall St (hooks : zhooks St) s z wb g s' z' rc g',
  inflateReset2_m hooks s z wb g = Prog.MRet ((s', z', rc), g') -> is_head s' = is_head s \/ is_head s' = 0.
Proof. intros St hooks s z wb g s' z' rc g' E. exact (ireset2_head _ _ _ _ _ _ _ _ _ _ _ E). Qed.
Lemma iresetkeep_m_head : forall s z s' z' rc, inflateResetKeep_m s z = (s', z', rc) -> is_head s' = is_head s \/ is_head s' = 0.
Proof. intros s z s' z' rc E. exact (iresetkeep_head _ _ _ _ _ _ E). Qed.
Lemma ireset_m_head : forall s z s' z' rc, inflateReset_m s z = (s', z', rc) -> is_head s' = is_head s \/ is_head s' = 0.
Proof. intros s z s' z' rc E. exact (ireset_head _ _ _ _ _ _ E). Qed.

(* ===================================================================== *)
(** ** deflate *)
(* ===================================================================== *)
Lemma dtune_gzhead : forall s g l n c s' rc, deflateTune_m s g l n c = (s', rc) -> ds_gzhead s' = ds_gzhead s.
Proof.
  intros s g l n c s' rc E. unfold deflateTune_m in E. destruct (deflateStateCheck s); injection E as <- _; cbn; reflexivity.
Qed.
Lemma gz_bi_flush : forall s, ds_gzhead (bi_flush s) = ds_gzhead s.
Proof. intros s. unfold bi_flush. ifs; cbn; reflexivity. Qed.
Lemma gz_tr_flush_bits : forall s, ds_gzhead (tr_flush_bits s) = ds_gzhead s.
Proof. intros s. exact (gz_bi_flush s). Qed.
Lemma gz_deflatePrime_loop : forall fuel s bits value, ds_gzhead (deflatePrime_loop fuel s bits value) = ds_gzhead s.
Proof.
  induction fuel as [|f IH]; intros s bits value; cbn [deflatePrime_loop]; [reflexivity|]. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end; [| rewrite IH]; rewrite gz_tr_flush_bits; cbn; reflexivity.
Qed.
(* the fst form, then the equation form by [rewrite] (taking the state out of a pair EQUATION whose left side holds
   deflatePrime_loop 20 costs the kernel minutes at Qed, whatever tactic produced it) *)
Lemma dprime_fst : forall s bits value, ds_gzhead (fst (deflatePrime_m s bits value)) = ds_gzhead s.
Proof.
  intros s bits value. unfold deflatePrime_m. destruct (deflateStateCheck s); [reflexivity|].
  destruct (_ || _ || _); cbn [fst]; [reflexivity| apply gz_deflatePrime_loop].
Qed.
Lemma dprime_gzhead : forall s bits value s' rc, deflatePrime_m s bits value = (s', rc) -> ds_gzhead s' = ds_gzhead s.
Proof. intros s bits value s' rc E. pose proof (dprime_fst s bits value) as G. rewrite E in G. exact G. Qed.
(* the two init chains end in array fills (arr_fill over L_CODES / hash_size): unfold ONLY the setters, never the arrays *)
Lemma gz_tr_init : forall s, ds_gzhead (tr_init s) = ds_gzhead s.
Proof.
  intros s. cbn [ds_gzhead tr_init init_block set_dyn_ltree_fc set_dyn_dtree_fc set_bl_tree_fc set_Freq set_opt_len set_static_len
                 set_sym_next set_matches set_bi_buf set_bi_valid]. reflexivity.
Qed.
Lemma gz_lm_init : forall s, ds_gzhead (lm_init s) = ds_gzhead s.
Proof.
  intros s. unfold lm_init. cbv zeta. destruct (configuration_table _) as [[[g l] n] c].
  cbn [ds_gzhead clear_hash set_window_size set_head set_max_lazy_match set_good_match set_nice_match set_max_chain_length
       set_strstart set_block_start set_lookahead set_insert set_prev_length set_match_length set_match_available set_ins_h].
  reflexivity.
Qed.
Lemma gz_deflateResetKeep : forall s, ds_gzhead (fst (deflateResetKeep s)) = ds_gzhead s.
Proof.
  intros s. unfold deflateResetKeep. destruct (deflateStateCheck s); [reflexivity|]. cbv zeta. cbn [fst]. rewrite gz_tr_init.
  ifs; cbn; reflexivity.
Qed.
Lemma gz_deflateReset : forall s, ds_gzhead (fst (deflateReset s)) = ds_gzhead s.
Proof.
  intros s. unfold deflateReset. pose proof (gz_deflateResetKeep s) as G.
  destruct (deflateResetKeep s) as [s1 r1]. cbn [fst] in G. destruct (r1 =? Z_OK); cbn [fst]; [rewrite gz_lm_init|]; exact G.
Qed.
(** deflateInit2 (an SM computation: five grants, then deflateReset): a stream it RETURNS has gzhead 0 (s_setup sets it,
    every later step keeps it) — the post fact ZdStmtDU r7 states, through U_zleaf.zliftD_leaf *)
Lemma gz_s_setup : forall g0 b0 cs wrap wbits ml, ds_gzhead (s_setup g0 b0 cs wrap wbits ml) = 0.
Proof. intros. unfold s_setup. cbn. reflexivity. Qed.
Lemma gz_s_win : forall s rw, ds_gzhead (s_win s rw) = ds_gzhead s.
Proof. intros s [[b g]|]; cbn; reflexivity. Qed.
Lemma gz_s_prv : forall s rp, ds_gzhead (s_prv s rp) = ds_gzhead s.
Proof. intros s [[b g]|]; cbn; reflexivity. Qed.
Lemma gz_s_hd : forall s rh, ds_gzhead (s_hd s rh) = ds_gzhead s.
Proof. intros s [[b g]|]; cbn; reflexivity. Qed.
Lemma gz_s_lbs : forall s ml, ds_gzhead (s_lbs s ml) = ds_gzhead s.
Proof. intros. cbn. reflexivity. Qed.
Lemma gz_s_pb : forall s rb, ds_gzhead (s_pb s rb) = ds_gzhead s.
Proof. intros s [[b g]|]; cbn; reflexivity. Qed.
Lemma gz_s_fin : forall s l st m, ds_gzhead (s_fin s l st m) = ds_gzhead s.
Proof. intros. cbn. reflexivity. Qed.
Lemma dinit2_gzhead : forall St (hooks : zhooks St) zc lvl method wb ml strat g ds zr g',
  deflateInit2_m hooks zc lvl method wb ml strat g = Prog.MRet ((Some ds, zr), g') -> ds_gzhead ds = 0.
Proof.
  intros St hooks zc lvl method wb ml strat g ds zr g' E. unfold deflateInit2_m in E.
  destruct (di_bad _ _ _ _ _); [unfold sret in E; congruence|].
  unfold dinit_body, sbind in E. apply mbind_ret_inv in E. destruct E as ([r0 g1] & _ & E). cbv beta in E. cbn [fst snd] in E.
  destruct r0 as [[b0 g0]|]; [| unfold sret in E; congruence].
  unfold dinit_k1, sbind in E. apply mbind_ret_inv in E. destruct E as ([rw g2] & _ & E). cbv beta in E. cbn [fst snd] in E.
  unfold dinit_k2, sbind in E. apply mbind_ret_inv in E. destruct E as ([rp g3] & _ & E). cbv beta in E. cbn [fst snd] in E.
  unfold dinit_k3, sbind in E. apply mbind_ret_inv in E. destruct E as ([rh g4] & _ & E). cbv beta in E. cbn [fst snd] in E.
  unfold dinit_k4, sbind in E. apply mbind_ret_inv in E. destruct E as ([rb g5] & _ & E). cbv beta in E. cbn [fst snd] in E.
  set (S5 := s_pb (s_lbs (s_hd (s_prv (s_win (s_setup g0 b0 (cs_init zc) (di_wrap wb) (di_wb9 wb) ml) rw) rp) rh) ml) rb) in E.
  assert (G5 : ds_gzhead S5 = 0) by (unfold S5; rewrite gz_s_pb, gz_s_lbs, gz_s_hd, gz_s_prv, gz_s_win; apply gz_s_setup).
  clearbody S5. unfold dinit_k5 in E.
  destruct (ds_window_blk S5), (ds_prev_blk S5), (ds_head_blk S5), (ds_pending_buf_blk S5);
    try (cbv zeta in E; unfold sbind in E; apply mbind_ret_inv in E; destruct E as (u & _ & E); cbv beta in E; unfold sret in E;
         congruence).
  pose proof (gz_deflateReset (s_fin S5 (di_level lvl) strat method)) as G.
  destruct (deflateReset (s_fin S5 (di_level lvl) strat method)) as [s rc]. cbn [fst] in G.
  unfold sret in E. injection E as Es _ _. subst ds. rewrite G, gz_s_fin. exact G5.
Qed.
Lemma dresetkeep_fst : forall s zc, ds_gzhead (fst (deflateResetKeep_m s zc)) = ds_gzhead s.
Proof.
  intros s zc. unfold deflateResetKeep_m. pose proof (gz_deflateResetKeep (set_strm s (cstrm_of_call zc))) as G.
  destruct (deflateResetKeep (set_strm s (cstrm_of_call zc))) as [s1 r1]. cbn [fst] in G |- *. rewrite G. cbn. reflexivity.
Qed.
Lemma dresetkeep_gzhead : forall s zc s' zr, deflateResetKeep_m s zc = (s', zr) -> ds_gzhead s' = ds_gzhead s.
Proof. intros s zc s' zr E. pose proof (dresetkeep_fst s zc) as G. rewrite E in G. exact G. Qed.
Lemma dreset_fst : forall s zc, ds_gzhead (fst (deflateReset_m s zc)) = ds_gzhead s.
Proof.
  intros s zc. unfold deflateReset_m. pose proof (gz_deflateReset (set_strm s (cstrm_of_call zc))) as G.
  destruct (deflateReset (set_strm s (cstrm_of_call zc))) as [s1 r1]. cbn [fst] in G |- *. rewrite G. cbn. reflexivity.
Qed.
Lemma dreset_gzhead : forall s zc s' zr, deflateReset_m s zc = (s', zr) -> ds_gzhead s' = ds_gzhead s.
Proof. intros s zc s' zr E. pose proof (dreset_fst s zc) as G. rewrite E in G. exact G. Qed.
(** arm 13's choice of the two *)
Lemma dreset_any_gzhead : forall (full : bool) s zc s' zr,
  (if full then deflateReset_m s zc else deflateResetKeep_m s zc) = (s', zr) -> ds_gzhead s' = ds_gzhead s.
Proof. intros [|] s zc s' zr E; [exact (dreset_gzhead _ _ _ _ E)| exact (dresetkeep_gzhead _ _ _ _ E)]. Qed.
