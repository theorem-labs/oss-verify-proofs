(* SPDX-License-Identifier: MIT *)
(** * GzDA.AI_Sg: no block function writes ds_strategy

    [rcf_ds_strategy], generated from [GzDA.AI_Gen]'s status walk (its [ss_*] lemmas) with ds_strategy in place of
    ds_status: fill_window keeps [fw_rest], flush_pending and flush_block_only keep [PF], tr_stored_block keeps it by
    the kit's [keeps] record, the rest are record updates.  For K3's arms ([GzDA.QZ_Arm]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateSafe FillWinModel FlushBlockModel RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow6 RefDeflSafeF
  RefDeflSafeL2 RefDeflSafeLF RefDeflSafeI1 RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import AI_Gen.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AI_Sg () := KReplay.lz_vm "##DyI99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbK!t#?1I!t#<bool!te/!sF$5Logic2eq00C!v:};ds_strategy!t5~?set_block_start!ve=leb!tV~9ds_w_size!t3~:set_insert!t4~<set_str!vn%!uD~set_window!zF~;set_matches!|U@2!sD=8positive!sKI3!uEq6ZIface7arr_upd!{'~!{'$!wWv!u8&9arr_slic!|2~e8cs_inpu!zx~e7!#52$m!#3s<su!#3s~:cs_next_in!#7h~!#7h$!~e~!~e$>!z3+!#6=$!#7g<t!vr~e:ds!#3,&!{cx8arr_bli!#:@=ad!~;~!~;$!#92v:!t3&Blk3MIN!v[x6wrap3!#6{,!#@W11!tDq>RefDeflStored67st_wupd".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** ** ds_strategy: the primitives *)

Lemma keeps_ds_strategy : keeps ds_strategy true true.
Proof.
  constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end;
    match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.

Lemma sg_fill_window : forall s, ds_strategy (fill_window s) = ds_strategy s.
Proof. intros s. destruct (fw_rest_fields _ _ (fw_rest_fill_window s)) as (_ & (_ & _ & _ & E & _) & _). exact E. Qed.

Lemma sg_insert_string : forall s x, ds_strategy (fst (insert_string s x)) = ds_strategy s.
Proof. intros s x. unfold insert_string. cbn [fst]. dsred. reflexivity. Qed.

Lemma sg_longest_match : forall s c, ds_strategy (fst (longest_match s c)) = ds_strategy s.
Proof. intros s c. destruct (longest_match_ms s c) as [ms E]. rewrite E. dsred. reflexivity. Qed.

Lemma sg_tally_lit : forall s c, ds_strategy (fst (tr_tally_lit s c)) = ds_strategy s.
Proof. intros s c. unfold tr_tally_lit, set_Freq, sym_buf_set. cbn [fst set_tree_fc]. dsred. reflexivity. Qed.

Lemma sg_tally_dist : forall s d l, ds_strategy (fst (tr_tally_dist s d l)) = ds_strategy s.
Proof. intros s d l. unfold tr_tally_dist, set_Freq, sym_buf_set. cbn [fst set_tree_fc]. dsred. reflexivity. Qed.

Lemma sg_flush_pending : forall s, ds_strategy (flush_pending s) = ds_strategy s.
Proof. intros s. destruct (PF_fields _ _ (PF_flush_pending s)) as ((_ & _ & _ & _ & _ & E) & _). exact E. Qed.

Lemma sg_flush_block_only : forall s last, ds_strategy (flush_block_only s last) = ds_strategy s.
Proof.
  intros s last. rewrite flush_block_only_eq', sg_flush_pending.
  match goal with |- context [tr_flush_block ?a ?b ?c ?d] =>
    destruct (PF_fields _ _ (PF_tfb a b c d)) as ((_ & _ & _ & _ & _ & E) & _); rewrite <- E; generalize (tr_flush_block a b c d) end.
  intros X. dsred. reflexivity.
Qed.

Lemma sg_flush_block : forall s last, ds_strategy (fst (flush_block s last)) = ds_strategy s.
Proof. intros s last. rewrite flush_block_eq'. cbn [fst]. apply sg_flush_block_only. Qed.

Lemma sg_tr_stored_block : forall s b l t, ds_strategy (tr_stored_block s b l t) = ds_strategy s.
Proof. intros s b l t. exact (k_tr_stored_block ds_strategy true true keeps_ds_strategy eq_refl s b l t). Qed.

Lemma sg_read_buf : forall s d n, ds_strategy (fst (read_buf s d n)) = ds_strategy s.
Proof. intros s d n. unfold read_buf. cbv zeta. destruct (_ =? 0); [reflexivity|]. destruct d; cbn [fst]; dsred; reflexivity. Qed.

Lemma sg_tail : forall s flush, ds_strategy (fst (deflate_tail s flush)) = ds_strategy s.
Proof.
  intros s flush. unfold deflate_tail. destruct (flush =? Z_FINISH).
  - rewrite flush_block_eq'. destruct (_ =? 0); cbn [fst]; apply sg_flush_block_only.
  - destruct (negb _); [| reflexivity].
    rewrite flush_block_eq'. destruct (_ =? 0); cbn [fst]; apply sg_flush_block_only.
Qed.

(** ** deflate_fast *)

Lemma sg_st_fill : forall s flush, ds_strategy (fst (st_fill s flush)) = ds_strategy s.
Proof.
  intros s flush. unfold st_fill. destruct (_ <? MIN_LOOKAHEAD); [| reflexivity]. cbv zeta.
  destruct (_ && _); [| destruct (_ =? 0)]; cbn [fst]; apply sg_fill_window.
Qed.

Lemma sg_st_hash : forall s, ds_strategy (fst (st_hash s)) = ds_strategy s.
Proof. intros s. unfold st_hash. destruct (_ <=? _); [apply sg_insert_string | reflexivity]. Qed.

Lemma sg_st_match : forall s hh, ds_strategy (st_match s hh) = ds_strategy s.
Proof.
  intros s hh. unfold st_match. destruct (lm_cond s hh); [| reflexivity].
  pose proof (sg_longest_match s hh) as E. destruct (longest_match s hh) as [s' ml]. cbn [fst] in E. dsred. exact E.
Qed.

Lemma sg_fast_insert : forall n s, ds_strategy (deflate_fast_insert n s) = ds_strategy s.
Proof.
  induction n as [|n IH]; intros s; [reflexivity|]. cbn [deflate_fast_insert].
  match goal with |- context [insert_string ?a ?b] => pose proof (sg_insert_string a b) as E; destruct (insert_string a b) as [s1 x] end.
  cbn [fst] in E. dsred. dsred in E.
  destruct (negb _); [rewrite IH|]; dsred; exact E.
Qed.

Lemma sg_st_tally : forall s, ds_strategy (fst (st_tally s)) = ds_strategy s.
Proof.
  intros s. unfold st_tally, st_dist, st_lit. destruct (_ <=? _).
  - match goal with |- context [tr_tally_dist ?a ?b ?c] => pose proof (sg_tally_dist a b c) as E; destruct (tr_tally_dist a b c) as [s1 b1] end.
    cbn [fst] in E |- *. destruct (ins_cond _); unfold st_ins, st_noins; dsred; rewrite ?sg_fast_insert; dsred; exact E.
  - match goal with |- context [tr_tally_lit ?a ?b] => pose proof (sg_tally_lit a b) as E; destruct (tr_tally_lit a b) as [s1 b1] end.
    cbn [fst] in E |- *. dsred. exact E.
Qed.

Lemma sg_st_bflush : forall s b, ds_strategy (fst (st_bflush s b)) = ds_strategy s.
Proof.
  intros s b. unfold st_bflush. destruct b; [| reflexivity].
  pose proof (sg_flush_block s 0) as E. destruct (flush_block s 0) as [s1 [bs|]]; exact E.
Qed.

Lemma sg_st_body : forall s flush, ds_strategy (fst (st_body s flush)) = ds_strategy s.
Proof.
  intros s flush. rewrite st_body_eq2. destruct (snd (st_fill s flush)) as [o|]; cbn [fst]; [apply sg_st_fill|].
  unfold st_rest. rewrite sg_st_bflush, sg_st_tally, sg_st_match, sg_st_hash. apply sg_st_fill.
Qed.

Lemma sg_fast_loop : forall n s flush, ds_strategy (fst (deflate_fast_loop n s flush)) = ds_strategy s.
Proof.
  induction n as [|n IH]; intros s flush; [reflexivity|]. rewrite loop_step.
  destruct (snd (st_body s flush)); cbn [fst]; rewrite ?IH; apply sg_st_body.
Qed.

Lemma sg_fast : forall s flush, ds_strategy (fst (deflate_fast s flush)) = ds_strategy s.
Proof.
  intros s flush. rewrite deflate_fast_eq. destruct (snd (deflate_fast_loop (lz_fuel s) s flush)) as [bs|]; cbn [fst].
  - apply sg_fast_loop.
  - rewrite sg_tail. unfold tail_st. dsred. apply sg_fast_loop.
Qed.

(** ** deflate_slow *)

Lemma sg_st_lm : forall s hh, ds_strategy (st_lm s hh) = ds_strategy s.
Proof.
  intros s hh. unfold st_lm. destruct (sl_lm_cond s hh); [| reflexivity]. cbv zeta.
  destruct (sl_filter _); dsred; apply sg_longest_match.
Qed.

Lemma sg_slow_insert : forall n s mi, ds_strategy (deflate_slow_insert n s mi) = ds_strategy s.
Proof.
  induction n as [|n IH]; intros s mi; [reflexivity|]. cbn [deflate_slow_insert].
  destruct (_ <=? mi).
  - match goal with |- context [insert_string ?a ?b] => pose proof (sg_insert_string a b) as E end.
    dsred. dsred in E. destruct (negb _); [rewrite IH|]; dsred; exact E.
  - dsred. destruct (negb _); [rewrite IH|]; dsred; reflexivity.
Qed.

Lemma sg_st_sdist : forall s, ds_strategy (fst (st_sdist s)) = ds_strategy s.
Proof.
  intros s. unfold st_sdist. cbv zeta.
  match goal with |- context [tr_tally_dist ?a ?b ?c] => pose proof (sg_tally_dist a b c) as E; destruct (tr_tally_dist a b c) as [s1 b1] end.
  cbn [fst] in E |- *. dsred. rewrite sg_slow_insert. dsred. exact E.
Qed.

Lemma sg_st_decide : forall s, ds_strategy (fst (st_decide s)) = ds_strategy s.
Proof.
  intros s. unfold st_decide. destruct (dist_cond s); [rewrite sg_st_bflush; apply sg_st_sdist|].
  destruct (negb _).
  - unfold st_slit.
    match goal with |- context [tr_tally_lit ?a ?b] => pose proof (sg_tally_lit a b) as E; destruct (tr_tally_lit a b) as [s1 b1] end.
    cbn [fst] in E |- *. dsred. destruct b1; [rewrite sg_flush_block_only|]; exact E.
  - unfold st_avail. cbn [fst]. dsred. reflexivity.
Qed.

Lemma sg_st_sbody : forall s flush, ds_strategy (fst (st_sbody s flush)) = ds_strategy s.
Proof.
  intros s flush. unfold st_sbody. destruct (snd (st_fill s flush)) as [o|]; cbn [fst]; [apply sg_st_fill|].
  unfold st_srest. rewrite sg_st_decide, sg_st_lm. unfold prev_st. dsred. rewrite sg_st_hash. apply sg_st_fill.
Qed.

Lemma sg_slow_loop : forall n s flush, ds_strategy (fst (deflate_slow_loop n s flush)) = ds_strategy s.
Proof.
  induction n as [|n IH]; intros s flush; [reflexivity|]. rewrite sloop_step'.
  destruct (snd (st_sbody s flush)); cbn [fst]; rewrite ?IH; apply sg_st_sbody.
Qed.

Lemma sg_slow : forall s flush, ds_strategy (fst (deflate_slow s flush)) = ds_strategy s.
Proof.
  intros s flush. rewrite deflate_slow_eq. destruct (snd (deflate_slow_loop (lz_fuel s) s flush)) as [bs|]; cbn [fst].
  - apply sg_slow_loop.
  - cbv zeta. rewrite sg_tail. unfold tail_st. dsred.
    destruct (negb _); [unfold break1_st, slit1; cbv zeta; dsred|]; apply sg_slow_loop.
Qed.

(** ** deflate_huff and deflate_rle *)

Lemma sg_st_bflush0 : forall s b, ds_strategy (fst (st_bflush0 s b)) = ds_strategy s.
Proof.
  intros s b. unfold st_bflush0. destruct b; [| reflexivity].
  pose proof (sg_flush_block s 0) as E. destruct (flush_block s 0) as [s1 [bs|]]; exact E.
Qed.



Lemma sg_hf_fill : forall s flush, ds_strategy (fst (hf_fill s flush)) = ds_strategy s.
Proof.
  intros s flush. unfold hf_fill. destruct (_ =? 0); [| reflexivity]. cbv zeta.
  destruct (ds_lookahead (fill_window s) =? 0); [destruct (flush =? Z_NO_FLUSH)|]; cbn [fst]; apply sg_fill_window.
Qed.

Lemma sg_hf_tally : forall s, ds_strategy (fst (hf_tally s)) = ds_strategy s.
Proof.
  intros s. unfold hf_tally. cbv zeta.
  match goal with |- context [tr_tally_lit ?a ?b] => pose proof (sg_tally_lit a b) as E; destruct (tr_tally_lit a b) as [s1 b1] end.
  cbn [fst] in E |- *. dsred. dsred in E. exact E.
Qed.

Lemma sg_hf_body : forall s flush, ds_strategy (fst (hf_body s flush)) = ds_strategy s.
Proof.
  intros s flush. rewrite hf_body_eq3. destruct (snd (hf_fill s flush)) as [o|]; cbn [fst]; [apply sg_hf_fill|].
  rewrite sg_st_bflush0, sg_hf_tally. apply sg_hf_fill.
Qed.

Lemma sg_huff_loop : forall n s flush, ds_strategy (fst (deflate_huff_loop n s flush)) = ds_strategy s.
Proof.
  induction n as [|n IH]; intros s flush; [reflexivity|]. rewrite hloop_step.
  destruct (snd (hf_body s flush)); cbn [fst]; rewrite ?IH; apply sg_hf_body.
Qed.

Lemma sg_huff : forall s flush, ds_strategy (fst (deflate_huff s flush)) = ds_strategy s.
Proof.
  intros s flush. unfold deflate_huff. pose proof (sg_huff_loop (lz_fuel s) s flush) as E.
  destruct (deflate_huff_loop (lz_fuel s) s flush) as [s1 [bs|]]; cbn [fst] in E |- *; [exact E|].
  rewrite sg_tail. dsred. exact E.
Qed.

Lemma sg_rl_fill : forall s flush, ds_strategy (fst (rl_fill s flush)) = ds_strategy s.
Proof.
  intros s flush. unfold rl_fill. destruct (_ <=? MAX_MATCH); [| reflexivity]. cbv zeta.
  destruct (_ && _); [| destruct (_ =? 0)]; cbn [fst]; apply sg_fill_window.
Qed.

Lemma sg_rl_run : forall s, ds_strategy (rl_run s) = ds_strategy s.
Proof.
  intros s. unfold rl_run. cbv zeta. destruct (_ && _); [| dsred; reflexivity].
  destruct (rle_cmpk _ _ _ _) as [sc ok]. destruct ok; [| dsred; reflexivity].
  destruct (_ <? _); dsred; reflexivity.
Qed.

Lemma sg_rl_tally : forall s, ds_strategy (fst (rl_tally s)) = ds_strategy s.
Proof.
  intros s. unfold rl_tally. destruct (_ <=? _).
  - match goal with |- context [tr_tally_dist ?a ?b ?c] => pose proof (sg_tally_dist a b c) as E; destruct (tr_tally_dist a b c) as [s1 b1] end.
    cbn [fst] in E |- *. dsred. exact E.
  - match goal with |- context [tr_tally_lit ?a ?b] => pose proof (sg_tally_lit a b) as E; destruct (tr_tally_lit a b) as [s1 b1] end.
    cbn [fst] in E |- *. dsred. exact E.
Qed.

Lemma sg_rl_body : forall s flush, ds_strategy (fst (rl_body s flush)) = ds_strategy s.
Proof.
  intros s flush. rewrite rl_body_eq3. destruct (snd (rl_fill s flush)) as [o|]; cbn [fst]; [apply sg_rl_fill|].
  rewrite sg_st_bflush0, sg_rl_tally, sg_rl_run. apply sg_rl_fill.
Qed.

Lemma sg_rle_loop : forall n s flush, ds_strategy (fst (deflate_rle_loop n s flush)) = ds_strategy s.
Proof.
  induction n as [|n IH]; intros s flush; [reflexivity|]. rewrite rloop_step.
  destruct (snd (rl_body s flush)); cbn [fst]; rewrite ?IH; apply sg_rl_body.
Qed.

Lemma sg_rle : forall s flush, ds_strategy (fst (deflate_rle s flush)) = ds_strategy s.
Proof.
  intros s flush. unfold deflate_rle. pose proof (sg_rle_loop (lz_fuel s) s flush) as E.
  destruct (deflate_rle_loop (lz_fuel s) s flush) as [s1 [bs|]]; cbn [fst] in E |- *; [exact E|].
  rewrite sg_tail. dsred. exact E.
Qed.

(** ** deflate_stored *)

(** Each step on a variable state, so the kernel never unfolds a composite one. *)
Lemma sg_st_emit1 : forall s flush, ds_strategy (st_emit1 s flush) = ds_strategy s.
Proof.
  intros s flush. unfold st_emit1. rewrite sg_flush_pending, <- (sg_tr_stored_block s None 0 (sb_lastv s flush)).
  generalize (tr_stored_block s None 0 (sb_lastv s flush)). intros X. unfold sb_patch. cbv zeta. dsred. reflexivity.
Qed.

Lemma sg_st_lcopy : forall X l, ds_strategy (st_lcopy X l) = ds_strategy X.
Proof. intros X l. unfold st_lcopy. dsred. reflexivity. Qed.

Lemma sg_st_copy : forall X l len, ds_strategy (fst (st_copy X l len)) = ds_strategy X.
Proof. intros X l len. unfold st_copy. destruct (negb _); [apply sg_st_lcopy | reflexivity]. Qed.

Lemma sg_st_rdo : forall X n, ds_strategy (st_rdo X n) = ds_strategy X.
Proof.
  intros X n. unfold st_rdo. destruct (negb _); [| reflexivity].
  pose proof (sg_read_buf X RB_next_out n) as E. destruct (read_buf X RB_next_out n) as [s1 m].
  cbn [fst] in E. dsred. exact E.
Qed.

Lemma sg_st_trip : forall s flush, ds_strategy (st_trip s flush) = ds_strategy s.
Proof. intros s flush. unfold st_trip. rewrite sg_st_rdo, sg_st_copy. apply sg_st_emit1. Qed.

Lemma sg_stored_loop : forall n s flush mb, ds_strategy (fst (deflate_stored_loop n s flush mb)) = ds_strategy s.
Proof.
  induction n as [|n IH]; intros s flush mb; [reflexivity|]. rewrite sloop_S'.
  destruct (sb_broke s flush mb); [reflexivity|].
  destruct (sb_lastv s flush =? 0); [rewrite IH|]; cbn [fst]; apply sg_st_trip.
Qed.

Lemma sg_st_wupd : forall s u, ds_strategy (st_wupd s u) = ds_strategy s.
Proof.
  ltac2:(KReplay.run1z (kr_t_AI_Sg ()) [] "##[gp%1p%2p'2g0000S10g001[S11g0029g002Wf0g0034S12O2O1S13g003RS14Q14g0042S15Q!sW$4LS16Q14Q10!s[$63S17!s6%g007^S18g008;S19f3O1f2O2g009`S1:g00;FS1;g00<nS1<g00>TS1=f3g00@;S1>g00@Yg00A>S1?O1O1S1@O2S1Ag00AcS1B!tR%C@S1CQ1AO1Q12g00DeS1D!sA%FDS1Eg00GhS1F!sI$S1GO1g00IKS1Hg00IhS1IQ1GO1Q19!sH&JO2Q1JO4O4O2S1K!s?$KO1O2S1Lg00KNS1MQ1L!s8%NQ1:Q1;Q1<!um%Q18Q!t$$M5S1Of3O1Q1Mf3O1O2f2O2S1P!v=+N_S1QQ1M!s_'Qg00O<S1R!ss$;f3Q1H!sc&Q!v^%O!sh$Sg00PbS1TQ11Q1CQ1SO1S1UQ12Q1U!t|$S!tD$!s-$O6O2S1VO1S1WQ1@O2Q1=Q1Vg00R@S1XQ1WQ1>Q!v~$2O2Q1Vn010!s#$20101S1YO1S1Zg00R]S1[Q1YO1O2!uk$YQ1ZO2Q1Y!sY1f3!s600S1\Q!wr$!tz$\!ti&!s-$D!s<$EQ1F!s7$S1]O1!uk$IQ1]!yE%f2!wO'^Q1X!sa$^!s@%O2S1_!s:$[Q1_O1S1`g00TBS1af2g00U_S1b!st$9!sF$Q1`O2!u]%O2!u\3c!t$$c!wm$!u62O1Q16!wD$3f!xM%9f2O1f!u}$4!s%$5!u>$6Q!{b'f0!y+-=f4!w?$S1d!u~-d!zm$!uy1dO1S1e!uy,e!zT&!s>$fO2Q1f!v''g!s?$g!zB%h!u3$h!w_+!zL3Q1Of4!zG%4!uX%!u1&0Q!z?1Q!z:+4!z:&!s]$9!s]%O2S1iQ!z5,iO1S1j!u<$j!t]$i!xJ&i!z5'kO1S1l!z5,k!wu$l!z01k!wR3mO1S1n!xE$m!uW%o!uM$mQ1nO2Q1m!z-24!z-3p!w--p!tb&p!z-3pO1S1q!w3,qO1f3!v:$!w%&r!z-'r!s@%O2S1s!z-'sO1S1tQ1af3Q!y|,sO1Q1t!y|=u!sv$u!sE$!yl$4!yl%g00W;S1v!y]%!~H%!yl1N!s`$N!s`,!zN$eQ!#3U%!zB2!xr0f0!xZB5!xZ&5!xZ%5!xZ'w!xZ-wO1S1x!xZ$x!ua$w!vv&w!xZ'yO1S1z!{P&{!x]$y!vL$z!x]1y!v33|O1S1}!vt$|!{%+|Q1}O2Q1|!xZ25!xZ3~!xZ-~!tb&~!xZ3~O1S20!xZ+20O1f4O2f4!xZ&21!xZ&21!s@%O2S22!xZ&22O1S23Q1af4!xZ,22O1Q23!xZ,S24!sh$4!wj,5!#3:&o!wkH:!wb66!wb&6!wb%6!wb&25!wb,25O1S26Q12Q26!ti$!x7$M!s-$!wb$27O1S28!}>+27Q1XQ28!w_/S29Q27!wb22:!sn$:!w]$2:!sD3;!wB,2;!tB&;!wB22;O1S2<!wB,<O1f5O2f5!wB'=!wB'=!s@%O2S2>!wB'>O1S2?Q1af5!wB->O1Q2?!wB/@!sh$@!wB,6!wB'{!wB@:!wE,=!w9&7!w9&7!w9%7!v>'A!w9-AO1S2B!w9$B!t`$A!uu&A!w9'C!u8$RQ2CO1!{g02C!ve3D!s`$DO1S2EO2S2F!vu-F!s~&F!vu3FO1S2G!vu,GO1f6O2f6!vu'H!vu'H!s@%O2S2I!vu'IO1S2JQ1af6!vu-IO1Q2J!vu/K!sh$K!vu,7!vu'!#4Z&!zP$S2L!v~<29!sj$9O1S2MO2S2N!uU-N!uU&N!uU3NO1S2O!uU,O!yL3P!uU'P!yL,Q!uU'QO1S2R!yL3QO1Q2R!uU/S!sh$S!yL2eQ!uE?7!sZ$!|`$TO2S2U!uE-U!uE&U!uE3UO1S2V!uE,V!uE3W!uE'W!uE,X!uE'XO1S2Y!uE3XO1Q2Y!uE/Z!sh$Z!uE3i201bn0112001!z3%pB212!|'C2D!uQ-DO1Q2E!uL1!zq$[!uL,[!zB3\!uL'\!zB,]!uL']O1S2^!zB3]O1Q2^!uL/_!sh$_!zB5!wl;29!u--9O1Q2M!u-1!zJ$`!u-,`!wT3a!u-'a!wT,b!u-'bO1S2c!wT3bO1Q2c!u-/d!sh$d!ysL27!u,-7O1Q2T!u,1!z2$!#DM+2e!u,3f!u,'f!u,,g!u,'gO1S2h!u,3gO1Q2h!u,/i!sh$i!u,3!yV7!yj9!~x'4O!#@T3!ua&f4!u`+!#En,!uc/!sc$!#By'!s5&!#B}/2j!uc'j!#B}'2k!uc'kO1S2l!#B}12kO1Q2l!uc/m!sh$m!uc,4!ucZ2!uc0f!st&2!st50!s`'!v6+!#>2$3!#J['!#K%%1O1f0!#IG/=f1!#B=$2n!y@-nO!#Jg32nO1S2o!y@,!s1$9!s>&pO2Q2p!ve'q!s?$q!#7l$r!v,$rO!#Jg>!w^$Mf1O1O2!to%!#E3?!tR%!sV$!uL&!w@%s!#<<,sO1S2tQ12Q2t!t]$s!t2$!s-$!#<<$uO1S2v!#@O+uQ1XQ2v!#<G0u!#<G2wO1S2x!y#$w!uJ'2wQ2xO2Q2w!#E011!#E012y!w'-y!t_&y!ze1!s7$S2z!w0,z!w|%f0!v~'{!ze'{!s@%O2S2|!ze'|O1S2}Q1af0!ze-|O1Q2}O!#Jd:2~!sv$~!wG$1!#Qb61!#J:%!yy&g00WUf!tL%!sF-i211upB0121i221s!s1$2o").
Qed.

Lemma sg_hw_st : forall s, ds_strategy (hw_st s) = ds_strategy s.
Proof. intros s. unfold hw_st. destruct (_ <? _); dsred; reflexivity. Qed.

Lemma sg_st_slide3 : forall s h, ds_strategy (fst (st_slide3 s h)) = ds_strategy s.
Proof.
  intros s h. unfold st_slide3. destruct (_ && _); [| reflexivity]. cbv zeta. cbn [fst].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; dsred; reflexivity.
Qed.

Lemma sg_st_fillw : forall s h, ds_strategy (st_fillw s h) = ds_strategy s.
Proof.
  intros s h. unfold st_fillw. destruct (negb _); [| reflexivity].
  match goal with |- context [read_buf ?a ?b ?c] => pose proof (sg_read_buf a b c) as E; destruct (read_buf a b c) as [s1 n1] end.
  cbn [fst] in E. dsred. exact E.
Qed.

Lemma sg_st_final : forall s flush, ds_strategy (fst (st_final s flush)) = ds_strategy s.
Proof.
  intros s flush. unfold st_final. cbv zeta. destruct (_ || _); [| reflexivity]. cbn [fst].
  rewrite sg_flush_pending.
  match goal with |- context [tr_stored_block ?a ?b ?c ?d] => rewrite <- (sg_tr_stored_block a b c d); generalize (tr_stored_block a b c d) end.
  intros X. dsred. reflexivity.
Qed.

Lemma sg_stored : forall s flush, ds_strategy (fst (deflate_stored s flush)) = ds_strategy s.
Proof.
  intros s flush. rewrite deflate_stored_eq. cbv zeta.
  assert (E2 : forall u, ds_strategy (hw_st (st_wupd (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush
                     (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))) u)) = ds_strategy s).
  { intros u. rewrite sg_hw_st, sg_st_wupd. apply sg_stored_loop. }
  destruct (negb _); [cbn [fst]; apply E2|]. destruct (_ && _); [cbn [fst]; apply E2|].
  rewrite sg_st_final, sg_hw_st, sg_st_fillw, sg_st_slide3. apply E2.
Qed.

(** ** The dispatch *)

Theorem rcf_ds_strategy : forall s flush, ds_strategy (fst (run_compress_func s flush)) = ds_strategy s.
Proof.
  intros s flush. rewrite run_compress_func_dmode. pose proof (dmode_range s) as R.
  assert (C : dmode s = 0 \/ dmode s = 1 \/ dmode s = 2 \/ dmode s = 3 \/ dmode s = 4) by lia.
  destruct C as [C|[C|[C|[C|C]]]]; rewrite C; [apply sg_stored | apply sg_huff | apply sg_rle | apply sg_fast | apply sg_slow].
Qed.
