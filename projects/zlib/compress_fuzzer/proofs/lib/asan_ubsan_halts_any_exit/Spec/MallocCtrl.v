(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Spec/MallocCtrl.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import STree Malloc.
From Ltac2 Require Ltac2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_MallocCtrl () := "C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc4aptrI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc6mstate00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc4optrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc1MC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrl4KRELC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrl4BRELI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc5stripC47Corelib4Init5Logic8eq_ind_rI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec5STree5strel00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc2ev00I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrl4prunC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc8am_carveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrl3CPS<am_take_ctrlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc7am_takeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc7upd_ctxI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc4mctx00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc>set_avail_metaK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc4aaddC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc8AREA_HDRC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6MallocDset_avail_meta_countC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc6NSLOTSC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc9set_areasC35stdpp4base6insertI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc4area00I35stdpp4gmap4gmap00C35stdpp9decidable;prod_eq_decI47Corelib7Numbers7BinNums1N00C45stdpp7numbers1N6eq_decC45stdpp7numbers1Z6eq_decC35stdpp9countable>prod_countableC35stdpp9countable;N_countableC35stdpp9countable;Z_countableC35stdpp8fin_maps:map_insertC35stdpp4gmapBgmap_partial_alterK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc4area01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc8c_secretC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc3ctxC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6MallocBset_meta_area_tailI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc@c_meta_area_tailC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6MallocDset_avail_meta_areasK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6MallocIset_avail_meta_area_countC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6MallocGc_avail_meta_area_countC35stdpp4base6lookupC35stdpp4gmap;gmap_lookupC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc7s_areasC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc7a_checkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc8a_nslotsK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6MallocBset_meta_area_headC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc6a_nextC35stdpp6option;from_optionC47Corelib4Init9Datatypes2idK47Corelib4Init9Datatypes6option02K47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrl=strip_upd_ctxC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrl9ctx_stripC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrl?strip_set_areasC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrl=s_areas_stripI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec5STree5stree00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc;alloc_groupC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc8full_layC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc8lay_noneC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrl3CPS<ag_tail_ctrlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc7ag_tailC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrl3CPS>free_meta_ctrlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrl5KREL0C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc9free_metaC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrl3CPS?alloc_meta_ctrlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc:alloc_metaI47Corelib4Init9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z3divC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc4PGSZC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc4UNITC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc:size_classC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3eqbK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc>small_cnt_pickC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc5usageC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc9halve_bigK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc:halve_evenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc7med_cntC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z3lebC47Corelib4Init9Datatypes4negbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc;is_bouncingC56Stdlib6ZArith6BinInt1Z4evenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc8step_seqC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc>account_bounceC47Corelib4Init9Datatypes3orbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc;round_up_pgC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc2IBK47Corelib4Init9Datatypes4prod01K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec5STree5stree02K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc2ev02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc7PROT_RWC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc;MAP_PRIVATEC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc8MAP_ANONC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc>mmap_answer_okC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc;live_rangesK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc2ev06K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc<undef_reason04C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc6is_errC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc:new_regionK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc5rkind03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc@set_mmap_counterC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc3u32C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc>c_mmap_counterC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc8upd_metaC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc<m_set_maplenC56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc=size_to_classC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc6activeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc;nest_layoutC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc7slot_ofK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc<undef_reason03I47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes4bool01K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec5STree5strel02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec5STree5erunsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrl4pselC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndK47Corelib4Init9Datatypes4bool02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrl>strip_upd_metaC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrl@strip_new_regionC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrlAstrip_nest_layoutC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrl=slot_of_stripC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrl<active_stripC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrlAlive_ranges_stripC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrl;usage_stripC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrl>strip_step_seqC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrlDstrip_account_bounceC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec:MallocCtrlAis_bouncing_stripC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc7lh_nest".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Open Scope Z_scope.
Local Open Scope stree_scope.

Section ORACLE.
Context {O : Type}.
Variable pans : O -> aptr -> Z -> Z -> Z.
Variable pupd : O -> ev -> Z -> O.

Definition psel (o : O) (e : ev) : option Z :=
  match e with EPeek p c h => Some (pans o p c h) | _ => None end.
Definition prun {R} (o : O) (t : M R) : M (O * R) := eruns psel pupd o t.

Definition KREL {X R1 R2} (RR : O * R1 -> R2 -> Prop)
  (k1 : mstate -> X -> M R1) (k2 : mstate -> X -> M R2) : Prop :=
  forall o st cst x, cst = strip st -> strel RR (prun o (k1 st x)) (k2 cst x).
Definition KREL0 {R1 R2} (RR : O * R1 -> R2 -> Prop)
  (k1 : mstate -> M R1) (k2 : mstate -> M R2) : Prop :=
  forall o st cst, cst = strip st -> strel RR (prun o (k1 st)) (k2 cst).
Definition BREL {R1 R2} (RR : O * R1 -> R2 -> Prop) (b1 : M R1) (b2 : M R2) : Prop :=
  forall o, strel RR (prun o b1) b2.
End ORACLE.
Arguments psel {O} pans o e.
Arguments prun {O} pans pupd {R} o t.
Arguments KREL {O} pans pupd {X R1 R2} RR k1 k2.
Arguments KREL0 {O} pans pupd {R1 R2} RR k1 k2.
Arguments BREL {O} pans pupd {R1 R2} RR b1 b2.

Lemma strip_strip st : strip (strip st) = strip st.
Proof. reflexivity. Qed.

Lemma strip_wr8 p v st : strip (wr8 p v st) = strip st.
Proof. reflexivity. Qed.
Lemma strip_wr16 p v st : strip (wr16 p v st) = strip st.
Proof. reflexivity. Qed.
Lemma strip_wr32 p v st : strip (wr32 p v st) = strip st.
Proof. reflexivity. Qed.
Lemma strip_havoc p n st : strip (havoc p n st) = strip st.
Proof. unfold havoc. destruct (n <=? 0); reflexivity. Qed.
Lemma strip_set_tick t st : strip (set_tick t st) = strip st.
Proof. reflexivity. Qed.
Lemma strip_zero_hdrs p size i cnt st : strip (zero_hdrs p size i cnt st) = strip st.
Proof. revert i st; induction cnt; intros; simpl; auto. rewrite IHcnt. reflexivity. Qed.
Lemma strip_set_size p e n b st : strip (set_size p e n b st) = strip st.
Proof. unfold set_size. destruct (5 <=? _); destruct (negb _); reflexivity. Qed.
Lemma strip_enframe_at st g idx n off :
  strip (fst (enframe_at st g idx n off)) = strip st.
Proof.
  unfold enframe_at. destruct (negb (off =? 0)); cbn -[set_size wr8 wr16 strip]; rewrite strip_set_size; reflexivity.
Qed.
Lemma strip_hdr_havoc b st : strip (hdr_havoc b st) = strip st.
Proof. reflexivity. Qed.
Lemma strip_nest_layout st g idx j size cnt : strip (nest_layout st g idx j size cnt) = strip st.
Proof.
  unfold nest_layout. destruct (enframe_at st g idx _ 0) as [st1 p] eqn:E.
  rewrite strip_zero_hdrs, strip_wr8. pose proof (strip_enframe_at st g idx (UNIT * size_class j - IB) 0) as H.
  rewrite E in H. exact H.
Qed.

Lemma ctx_strip st : ctx (strip st) = ctx st. Proof. reflexivity. Qed.
Lemma s_ctx_strip st : s_ctx (strip st) = s_ctx st. Proof. reflexivity. Qed.
Lemma s_regions_strip st : s_regions (strip st) = s_regions st. Proof. reflexivity. Qed.
Lemma s_metas_strip st : s_metas (strip st) = s_metas st. Proof. reflexivity. Qed.
Lemma s_areas_strip st : s_areas (strip st) = s_areas st. Proof. reflexivity. Qed.
Lemma s_groups_strip st : s_groups (strip st) = s_groups st. Proof. reflexivity. Qed.
Lemma s_slots_strip st : s_slots (strip st) = s_slots st. Proof. reflexivity. Qed.
Lemma s_next_rid_strip st : s_next_rid (strip st) = s_next_rid st. Proof. reflexivity. Qed.
Lemma s_secret_strip st : s_secret (strip st) = s_secret st. Proof. reflexivity. Qed.
Lemma s_reserved_strip st : s_reserved (strip st) = s_reserved st. Proof. reflexivity. Qed.
Lemma active_strip st sc : active (strip st) sc = active st sc. Proof. reflexivity. Qed.
Lemma usage_strip st sc : usage (strip st) sc = usage st sc. Proof. reflexivity. Qed.
Lemma unmap_seq_strip st i : unmap_seq (strip st) i = unmap_seq st i. Proof. reflexivity. Qed.
Lemma bounces_strip st i : bounces (strip st) i = bounces st i. Proof. reflexivity. Qed.
Lemma get_meta_rec_strip st m : get_meta_rec (strip st) m = get_meta_rec st m. Proof. reflexivity. Qed.
Lemma get_group_strip st g : get_group (strip st) g = get_group st g. Proof. reflexivity. Qed.
Lemma group_active_idx_strip st g : group_active_idx (strip st) g = group_active_idx st g. Proof. reflexivity. Qed.
Lemma get_region_strip st r : get_region (strip st) r = get_region st r. Proof. reflexivity. Qed.
Lemma conc_strip st p : conc (strip st) p = conc st p. Proof. reflexivity. Qed.
Lemma live_ranges_strip st : live_ranges (strip st) = live_ranges st. Proof. reflexivity. Qed.
Lemma brk_pages_ok_strip st lo len : brk_pages_ok (strip st) lo len = brk_pages_ok st lo len. Proof. reflexivity. Qed.
Lemma get_head_strip st h : get_head (strip st) h = get_head st h. Proof. destruct h; reflexivity. Qed.
Lemma is_bouncing_strip sc st : is_bouncing sc (strip st) = is_bouncing sc st. Proof. reflexivity. Qed.
Lemma okay_to_free_strip st g : okay_to_free (strip st) g = okay_to_free st g. Proof. reflexivity. Qed.
Lemma slot_of_strip st g i : slot_of (strip st) g i = slot_of st g i. Proof. reflexivity. Qed.

Lemma strip_upd_ctx f st : upd_ctx f (strip st) = strip (upd_ctx f st). Proof. reflexivity. Qed.
Lemma strip_upd_meta m f st : upd_meta m f (strip st) = strip (upd_meta m f st). Proof. reflexivity. Qed.
Lemma strip_put_meta m r st : put_meta m r (strip st) = strip (put_meta m r st). Proof. reflexivity. Qed.
Lemma strip_set_active sc v st : set_active sc v (strip st) = strip (set_active sc v st). Proof. reflexivity. Qed.
Lemma strip_set_head h v st : set_head h v (strip st) = strip (set_head h v st). Proof. destruct h; reflexivity. Qed.
Lemma strip_set_usage sc v st : set_usage sc v (strip st) = strip (set_usage sc v st). Proof. reflexivity. Qed.
Lemma strip_set_bounce i v st : set_bounce i v (strip st) = strip (set_bounce i v st). Proof. reflexivity. Qed.
Lemma strip_set_areas a st : set_areas a (strip st) = strip (set_areas a st). Proof. reflexivity. Qed.
Lemma strip_put_group g m ai st : put_group g m ai (strip st) = strip (put_group g m ai st). Proof. reflexivity. Qed.
Lemma strip_set_group_active_idx g ai st : set_group_active_idx g ai (strip st) = strip (set_group_active_idx g ai st).
Proof. unfold set_group_active_idx. rewrite get_group_strip. destruct (get_group st g); reflexivity. Qed.
Lemma strip_del_group g st : del_group g (strip st) = strip (del_group g st). Proof. reflexivity. Qed.
Lemma strip_add_slots m p s c st : add_slots m p s c (strip st) = strip (add_slots m p s c st). Proof. reflexivity. Qed.
Lemma strip_del_slots p s c st : del_slots p s c (strip st) = strip (del_slots p s c st). Proof. reflexivity. Qed.
Lemma strip_drop_region rid st : drop_region rid (strip st) = strip (drop_region rid st).
Proof. unfold drop_region, strip; cbn. rewrite delete_empty. reflexivity. Qed.
Lemma strip_new_region k b l st :
  new_region k b l (strip st) = (strip (fst (new_region k b l st)), snd (new_region k b l st)).
Proof. reflexivity. Qed.
Lemma strip_upd_region rid f st : upd_region rid f (strip st) = strip (upd_region rid f st).
Proof. unfold upd_region. rewrite get_region_strip. destruct (get_region st rid); reflexivity. Qed.
Lemma strip_step_seq st : step_seq (strip st) = strip (step_seq st).
Proof. unfold step_seq. rewrite ctx_strip. destruct (c_seq (ctx st) =? 255); reflexivity. Qed.
Lemma strip_record_seq sc st : record_seq sc (strip st) = strip (record_seq sc st).
Proof. unfold record_seq. destruct (sc_in_seq_range sc); reflexivity. Qed.
Lemma strip_account_bounce sc st : account_bounce sc (strip st) = strip (account_bounce sc st).
Proof. unfold account_bounce. rewrite !unmap_seq_strip, !bounces_strip, !ctx_strip.
  destruct (sc_in_seq_range sc); [|reflexivity]. destruct (negb _ && _); [|reflexivity]. destruct (_ <? 100); reflexivity. Qed.
Lemma strip_decay_bounces sc st : decay_bounces sc (strip st) = strip (decay_bounces sc st).
Proof. unfold decay_bounces. rewrite !bounces_strip. destruct (_ && _); reflexivity. Qed.
Lemma strip_dequeue h m st : dequeue h m (strip st) = strip (dequeue h m st).
Proof.
  unfold dequeue. rewrite !get_meta_rec_strip.
  destruct (negb _); [|rewrite strip_set_head; reflexivity].
  destruct (m_prev _); destruct (m_next _); rewrite ?strip_upd_meta, ?get_head_strip;
  destruct (optr_eqb _ _); rewrite ?strip_set_head, ?strip_upd_meta; reflexivity.
Qed.

Hint Rewrite ctx_strip s_ctx_strip s_regions_strip s_metas_strip s_areas_strip s_groups_strip s_slots_strip
  s_next_rid_strip s_secret_strip s_reserved_strip active_strip usage_strip unmap_seq_strip bounces_strip
  get_meta_rec_strip get_group_strip group_active_idx_strip get_region_strip conc_strip live_ranges_strip brk_pages_ok_strip
  get_head_strip is_bouncing_strip okay_to_free_strip slot_of_strip
  strip_upd_ctx strip_upd_meta strip_put_meta strip_set_active strip_set_head strip_set_usage strip_set_bounce
  strip_set_areas strip_put_group strip_set_group_active_idx strip_del_group strip_add_slots strip_del_slots
  strip_drop_region strip_new_region strip_upd_region strip_step_seq strip_record_seq strip_account_bounce
  strip_decay_bounces strip_dequeue
  strip_strip strip_wr8 strip_wr16 strip_wr32 strip_havoc strip_set_tick strip_zero_hdrs strip_set_size strip_nest_layout strip_hdr_havoc
  : strip_rw.

Hint Rewrite <- strip_upd_ctx strip_upd_meta strip_put_meta strip_set_active strip_set_head strip_set_usage strip_set_bounce
  strip_set_areas strip_put_group strip_set_group_active_idx strip_del_group strip_add_slots strip_del_slots
  strip_drop_region strip_upd_region strip_step_seq strip_record_seq strip_account_bounce
  strip_decay_bounces strip_dequeue : strip_in.
Hint Rewrite strip_strip strip_wr8 strip_wr16 strip_wr32 strip_havoc strip_set_tick strip_zero_hdrs strip_set_size
  strip_nest_layout strip_enframe_at strip_hdr_havoc : strip_in.

Ltac csimp := cbn -[strip
     ctx active usage unmap_seq bounces get_meta_rec get_group group_active_idx get_region conc oconc
                   live_ranges brk_pages_ok get_head is_bouncing okay_to_free slot_of get_shadow
                   s_ctx s_regions s_shadow s_metas s_areas s_groups s_slots s_next_rid s_tick s_secret s_reserved
       upd_ctx set_active set_head set_usage set_bounce put_meta upd_meta put_group set_group_active_idx
                   set_areas set_metas set_groups set_slots set_regions set_shadow set_next_rid set_tick
                   new_region drop_region del_group add_slots del_slots upd_region upd_shadow wr8 wr16 wr32 havoc hdr_havoc
                   step_seq record_seq account_bounce decay_bounces dequeue nest_layout enframe_at set_size zero_hdrs
     am_take am_carve am_finish am_after_brk alloc_meta ta_fin try_avail ag_tail alloc_group alloc_slot
                   malloc_small_ctrl malloc_core
                   nontrivial_free free_group free_tail free_hdr queue free_meta activate_group
                   enframe_read_off enframe_full get_meta get_nominal_size rd8 rd16 rd32
                   size_to_class size_class small_cnt_pick small_cnt halve_even halve_big med_cnt span_loop
                   mask_upto lowbit ctz32 bit u32 round_up_pg fold_off get_stride area_of
                   mmap_answer_ok brk0_answer_ok brk_answer_ok mmap_fixed_answer_ok munmap_answer_ok
                   mprotect_answer_ok peek_answer_ok is_err size_overflows
                   Z.add Z.sub Z.mul Z.div Z.modulo Z.eqb Z.leb Z.ltb Z.land Z.lor Z.ldiff Z.lxor Z.shiftl Z.shiftr
                   Z.pow Z.even Z.testbit Z.to_nat Z.iter N.succ N.eqb lookup insert delete empty map_to_list fmap].

Global Set Keyed Unification.
Ltac srw := autorewrite with strip_rw.

Ltac strip_in1 :=
  first
  [ rewrite strip_nest_layout | rewrite strip_hdr_havoc | rewrite strip_enframe_at | rewrite strip_zero_hdrs | rewrite strip_set_size
  | rewrite strip_havoc | rewrite strip_wr32 | rewrite strip_wr16 | rewrite strip_wr8 | rewrite strip_set_tick
  | rewrite strip_strip
  | rewrite <- strip_dequeue | rewrite <- strip_step_seq | rewrite <- strip_record_seq
  | rewrite <- strip_account_bounce | rewrite <- strip_decay_bounces | rewrite <- strip_drop_region
  | rewrite <- strip_del_slots | rewrite <- strip_add_slots | rewrite <- strip_del_group
  | rewrite <- strip_set_group_active_idx | rewrite <- strip_put_group | rewrite <- strip_upd_region
  | rewrite <- strip_set_head | rewrite <- strip_set_active | rewrite <- strip_set_usage | rewrite <- strip_set_bounce
  | rewrite <- strip_upd_meta | rewrite <- strip_put_meta | rewrite <- strip_set_areas | rewrite <- strip_upd_ctx ].
Ltac solve_eq := repeat strip_in1; reflexivity.

Ltac use_hyp :=
  match goal with
  | H : _ |- strel _ _ _ =>
      with_strategy opaque [am_take am_carve am_finish am_after_brk alloc_meta ta_fin try_avail ag_tail
                            alloc_group alloc_slot malloc_small_ctrl malloc_core
                            nontrivial_free free_group free_tail free_hdr queue free_meta activate_group
                            enframe_read_off enframe_full]
        (eapply H); (try assumption); (try solve_eq)
  end.

Ltac not_numeric T :=
  lazymatch T with Z => fail | bool => fail | N => fail | nat => fail | (Z * Z)%type => fail | _ => idtac end.
Ltac scrut x :=
  match x with
  | context [if ?c then ?a else _] => let T := type of a in not_numeric T; scrut c
  | context [match ?y with _ => _ end] => let T := type of y in (lazymatch T with bool => fail | _ => idtac end); scrut y
  | _ => destruct x eqn:?
  end.
Ltac sync1 :=
  first
  [ lazymatch goal with
    | |- strel _ _ _ => fail
    | |- _ = _ => solve_eq
    | |- _ => progress (hnf; intros);
              try match goal with H : ?c = strip _ |- _ => is_var c; subst c end
    end
  | lazymatch goal with
    | |- strel _ (SRet _) (SRet _) => constructor
    | |- strel _ (SVis _ _) (SVis _ _) => constructor; intros ?
    | |- strel _ (eruns _ _ _ (if ?c then _ else _)) _ => scrut c
    | |- strel _ (eruns _ _ _ (match ?x with _ => _ end)) _ => scrut x
    | |- strel _ (prun _ _ _ (if ?c then _ else _)) _ => scrut c
    | |- strel _ (prun _ _ _ (match ?x with _ => _ end)) _ => scrut x
    | |- strel _ _ _ => use_hyp
    end
  | match goal with |- ?g => scrut g end ].
Ltac sync := csimp; srw; repeat (sync1; csimp; srw).

#[local] Hint Rewrite get_meta_rec_strip strip_decay_bounces strip_upd_meta strip_upd_ctx strip_set_active active_strip ctx_strip group_active_idx_strip strip_strip usage_strip strip_set_group_active_idx strip_del_slots strip_del_group strip_new_region strip_step_seq strip_dequeue conc_strip brk_pages_ok_strip strip_set_areas s_areas_strip live_ranges_strip strip_upd_region strip_set_usage strip_record_seq strip_put_group strip_drop_region strip_add_slots strip_set_head strip_account_bounce slot_of_strip s_slots_strip s_secret_strip okay_to_free_strip is_bouncing_strip get_head_strip : strip_rw5.

Module SRWCHK.
  Import Ltac2.

  Ltac2 table () : (constr * (unit -> unit)) list := [
    (constr:(@get_meta_rec), (fun () => ltac1:(rewrite get_meta_rec_strip)));
    (constr:(@decay_bounces), (fun () => ltac1:(rewrite strip_decay_bounces)));
    (constr:(@upd_meta), (fun () => ltac1:(rewrite strip_upd_meta)));
    (constr:(@upd_ctx), (fun () => ltac1:(rewrite strip_upd_ctx)));
    (constr:(@set_active), (fun () => ltac1:(rewrite strip_set_active)));
    (constr:(@active), (fun () => ltac1:(rewrite active_strip)));
    (constr:(@ctx), (fun () => ltac1:(rewrite ctx_strip)));
    (constr:(@group_active_idx), (fun () => ltac1:(rewrite group_active_idx_strip)));
    (constr:(@strip), (fun () => ltac1:(rewrite strip_strip)));
    (constr:(@usage), (fun () => ltac1:(rewrite usage_strip)));
    (constr:(@set_group_active_idx), (fun () => ltac1:(rewrite strip_set_group_active_idx)));
    (constr:(@del_slots), (fun () => ltac1:(rewrite strip_del_slots)));
    (constr:(@del_group), (fun () => ltac1:(rewrite strip_del_group)));
    (constr:(@new_region), (fun () => ltac1:(rewrite strip_new_region)));
    (constr:(@step_seq), (fun () => ltac1:(rewrite strip_step_seq)));
    (constr:(@dequeue), (fun () => ltac1:(rewrite strip_dequeue)));
    (constr:(@conc), (fun () => ltac1:(rewrite conc_strip)));
    (constr:(@brk_pages_ok), (fun () => ltac1:(rewrite brk_pages_ok_strip)));
    (constr:(@set_areas), (fun () => ltac1:(rewrite strip_set_areas)));
    (constr:(@s_areas), (fun () => ltac1:(rewrite s_areas_strip)));
    (constr:(@live_ranges), (fun () => ltac1:(rewrite live_ranges_strip)));
    (constr:(@upd_region), (fun () => ltac1:(rewrite strip_upd_region)));
    (constr:(@set_usage), (fun () => ltac1:(rewrite strip_set_usage)));
    (constr:(@record_seq), (fun () => ltac1:(rewrite strip_record_seq)));
    (constr:(@put_group), (fun () => ltac1:(rewrite strip_put_group)));
    (constr:(@drop_region), (fun () => ltac1:(rewrite strip_drop_region)));
    (constr:(@add_slots), (fun () => ltac1:(rewrite strip_add_slots)));
    (constr:(@set_head), (fun () => ltac1:(rewrite strip_set_head)));
    (constr:(@account_bounce), (fun () => ltac1:(rewrite strip_account_bounce)));
    (constr:(@slot_of), (fun () => ltac1:(rewrite slot_of_strip)));
    (constr:(@s_slots), (fun () => ltac1:(rewrite s_slots_strip)));
    (constr:(@s_secret), (fun () => ltac1:(rewrite s_secret_strip)));
    (constr:(@okay_to_free), (fun () => ltac1:(rewrite okay_to_free_strip)));
    (constr:(@is_bouncing), (fun () => ltac1:(rewrite is_bouncing_strip)));
    (constr:(@get_head), (fun () => ltac1:(rewrite get_head_strip))) ].
  Ltac2 heads () : constr list := List.map (fun p => match p with (h, _) => h end) (table ()).
  Ltac2 is_strip_app (sc : constr) (a : constr) : bool :=
    match Constr.Unsafe.kind a with
    | Constr.Unsafe.App g _ => Constr.equal g sc
    | _ => false
    end.
  Ltac2 rec first_in (f : constr -> constr option) (args : constr array) (k : int) : constr option :=
    if Int.ge k (Array.length args) then None
    else match f (Array.get args k) with Some h => Some h | None => first_in f args (Int.add k 1) end.

  Ltac2 rec first_head (hs : constr list) (sc : constr) (c : constr) : constr option :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.App f args =>
        if (if Array.exist (is_strip_app sc) args
            then (if List.exist (fun h => Constr.equal f h) hs then Constr.Unsafe.is_closed c else false)
            else false)
        then Some f
        else (match first_head hs sc f with Some h => Some h | None => first_in (first_head hs sc) args 0 end)
    | Constr.Unsafe.Lambda _ body => first_head hs sc body
    | Constr.Unsafe.Prod b body =>
        (match first_head hs sc (Constr.Binder.type b) with Some h => Some h | None => first_head hs sc body end)
    | Constr.Unsafe.LetIn _ v body => (match first_head hs sc v with Some h => Some h | None => first_head hs sc body end)
    | Constr.Unsafe.Case _ _ _ scrut brs =>
        (match first_head hs sc scrut with Some h => Some h | None => first_in (first_head hs sc) brs 0 end)
    | Constr.Unsafe.Cast c' _ _ => first_head hs sc c'
    | _ => None
    end.
  Ltac2 check (b : constr) : unit :=
    match first_head (heads ()) constr:(@strip) b with Some _ => () | None => Control.zero (Tactic_failure None) end.

  Ltac2 ctrl_side () : constr :=
    match Constr.Unsafe.kind (Control.goal ()) with
    | Constr.Unsafe.App _ args => Array.get args (Int.sub (Array.length args) 1)
    | _ => Control.zero (Tactic_failure None)
    end.
  Ltac2 rec loop (n : int) : unit :=
    if Int.le n 0 then Control.zero (Tactic_failure None) else
    let tbl := table () in
    match first_head (heads ()) constr:(@strip) (ctrl_side ()) with
    | None => ()
    | Some h =>
        let t := List.find (fun p => match p with (h', _) => Constr.equal h' h end) tbl in
        (match t with (_, run) => run () end); loop (Int.sub n 1)
    end.
End SRWCHK.
Local Ltac srw_redex b := let f := ltac2:(x |- SRWCHK.check (Option.get (Ltac1.to_constr x))) in f b.

Local Ltac srw_tgt := ltac2:(SRWCHK.loop 200).
Local Ltac srw ::= lazymatch goal with
  | |- strel ?RR ?A ?B =>
      tryif srw_redex B then (let a := fresh "FULL__" in set (a := A); first [ srw_tgt | autorewrite with strip_rw5 ]; unfold a; clear a) else idtac
  | |- _ => autorewrite with strip_rw5
  end.

Local Ltac solve_eq ::= first [ solve [ reflexivity ] | repeat strip_in1; reflexivity ].
Local Ltac use_cand T :=
  lazymatch T with
  | forall _, _ => idtac
  | @KREL _ _ _ _ _ _ _ _ _ => idtac
  | @KREL0 _ _ _ _ _ _ _ _ => idtac
  | @BREL _ _ _ _ _ _ _ _ => idtac
  | _ => fail
  end.
Local Ltac use_hyp ::=
  match goal with
  | H : ?T |- strel _ _ _ =>
      use_cand T;
      with_strategy opaque [am_take am_carve am_finish am_after_brk alloc_meta ta_fin try_avail ag_tail
                            alloc_group alloc_slot malloc_small_ctrl malloc_core
                            nontrivial_free free_group free_tail free_hdr queue free_meta activate_group
                            enframe_read_off enframe_full]
        (eapply H); (try assumption); (try solve_eq)
  end.

Section CPS.
Context {O : Type} (pans : O -> aptr -> Z -> Z -> Z) (pupd : O -> ev -> Z -> O).
Context {R1 R2 : Type} (RR : O * R1 -> R2 -> Prop).
Local Notation KREL := (KREL pans pupd).
Local Notation KREL0 := (KREL0 pans pupd).
Local Notation BREL := (BREL pans pupd).
Local Notation prun := (prun pans pupd).

Lemma queue_ctrl h m k1 k2 b1 b2 :
  KREL0 RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (queue h m st k1 b1)) (queue h m cst k2 b2).
Proof. intros HK HB o st cst ->. unfold queue, guard. sync. Qed.

Lemma free_meta_ctrl m k1 k2 b1 b2 :
  KREL0 RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (free_meta m st k1 b1)) (free_meta m cst k2 b2).
Proof. intros HK HB o st cst ->. unfold free_meta. eapply queue_ctrl; eauto. Qed.

Lemma activate_group_ctrl m k1 k2 b1 b2 :
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (activate_group m st k1 b1)) (activate_group m cst k2 b2).
Proof. intros HK HB o st cst ->. unfold activate_group, guard. sync. Qed.

Lemma am_take_ctrl k1 k2 b1 b2 :
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (am_take st k1 b1)) (am_take cst k2 b2).
Proof. intros HK HB o st cst ->. unfold am_take. sync. Qed.

Lemma am_carve_ctrl p k1 k2 b1 b2 :
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (am_carve st p k1 b1)) (am_carve cst p k2 b2).
Proof. ltac2:(KReplay.run1 (kr_t_MallocCtrl ()) [] "p%1p%2p%3p'2g0000S10g001GS11g002bS12g0049S13p,2R1O1pB1000pB1000Q11Q12Q13p,2R2O1pB1000pB1000Q13p,2R1O1Q13p,2R2O1g005Mp,1Op,4pansp,4pupdQ12p,2R1p,2R2p,2RRf3f2O9g006hp,1Op,4pansp,4pupdp,2R1p,2R2p,2RRf2f1O8p,1OQ11Q11g008CS14Q11f0g008]S15f1O1O3S16g00:5S17Q11Q15f2O1Q11g00:SS18g00;lS19g00=CS1:g00=ap,1Op,2R1O2S1;p,2R2p,2RRg00>AS1<p,1Op,4pansp,4pupdp,2R1f4g00?\S1=p,2R1f3f;f:f8O5O6S1>Q1=p,2R2f0f;f9f7O5O7i203cstpB0120g00A7f9f8f7f6f5f4O6p,1OQ11Q11Q16Q18Q19Q1:Q1;p,2R2p,2RRQ1<p,1Op,4pansp,4pupdp,2R1f3g00B^S1?p,2R1f2f=f;O4O6Q1?p,2R2f1f<f:O4O7pB1000pB1120i212stpB1121i221opB1122Q1<p,1Op,4pansp,4pupdp,2R1f4Q1?p,2R1g00D8S1@g00ERS1Ag00FkS1Bg00HLS1CQ10g00HnS1Df<g00JES1EO2O2g00K`g00MGS1Ff0O2S1GO2i231cpB0123S1Hg00N`S1Ig00P<S1JQ10g00PPS1Kg00QiQ10g00R=g00R[S1Lg00S9S1MQ1:g00SRS1NO4S1Og00SkQ1LQ1Mg00TLQ1:Q1Ng00TjO6S1PQ1KO4S1Qg00UHQ10Q1KQ1Qg00UdQ10Q1OQ1PQ1KO4O4S1Rf;g00VDS1Sg00W]S1Tg00Y8S1UQ1@g00ZNS1VQ1CQ10f;O2S1WO1S1Xg00\3S1YQ10Q11g00\US1ZQ1UQ1@Q1Ag00^8S1[Q1CQ10Q1Df<g00__S1\g00`=S1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]g00`bS1^O1O1O1O1O1O1O1O1O1O1O1O1O1S1_O2O2g00aGg00c3g00cPf0O1Q1\Q1^O1O2f0O2S1`O2pB0123S1af3O2S1bO1O1Q1IQ1JQ10Q1KQ1QQ1Rf0Q1YQ1KQ1Kg00e:S1cQ10Q1KQ1Qg00eNQ10Q1OQ1PQ1KO4S1df0g00egS1eQ1@Q1AQ1[Q1CQ10Q1Df=Q1_O2O2Q1`O2pB0123S1ff4O2S1gO1S1hO6Q1Sg00gAS1if0O1Q1CQ10f=O2S1jg00h[S1kf0O1O3S1lQ1Sg00j6S1mQ1CQ10f<O2S1nQ1mO3S1oi241xi251an10112400021012500Q1hO7Q1gO2Q1@g00jTS1pQ1WO1S1qQ1bO2i262tln10112400021112600O2S1rO1O1g00l9S1sg00mRS1tQ1KQ1Kg00mmS1uQ1KO1Q1SQ1mg00nIS1vQ10O1Q1mO3S1wQ1cQ10Q1KQ1QQ1df;Q1eQ1rO1S1xO6O5O1Q1FO3Q1xO7Q1rO2O2f:f8O4O6S1yQ13Q1;O1Q17Q11Q15Q1gO1S1zQ11Q18Q19Q1:Q1;p,2R2p,2RRf1Q1?p,2R2Q1@Q1AQ1BQ1CQ10Q1Df>Q1EO2O2Q1GO2pB0123S1{Q1IQ1JQ10Q1KQ1QQ1Rf=Q1SQ1TQ1UQ1@Q1VQ1jO1S1|Q1YQ10Q11Q1ZQ1Uf0O1O1Q1IQ1JQ10Q1KQ1QQ1Rf0Q1YQ1KQ1KQ1cQ10Q1KQ1QQ1df0Q1ef1O1O6Q1SQ1if0O1Q1CQ10f?O2S1}Q1kf0O1O3S1~Q1SQ1mQ1CQ10f>O2S20Q1mO3S21n10112400021012500Q1ef1O1O7f1O2Q1@Q1pQ1jO1S22f0O2n10112400021112600O2S23O1O1Q1sQ1tQ1KQ1KQ1uQ1KO1Q1wQ1cQ10Q1KQ1QQ1df=Q1eQ23O1S24O6O5O1Q1FO3Q24O7Q23O2O2f;f9O4O7i271mpB0127Q17Q1AQ1UQ1gO1S25Q1AQ18Q19Q1:Q1;p,2R2p,2RRf1Q1?p,2R2Q1@Q1{Q1IQ1JQ10Q1KQ1QQ1Rf=Q1SQ1TQ1UQ1@Q1|Q1YQ10Q11Q1Zf0O1Q1IQ1JQ10Q1KQ1QQ1Rf0Q1YQ1KQ1KQ1cQ10Q1KQ1QQ1df0Q1eQ15Q1@Q1AQ1[Q1CQ10Q1Df?Q1_O2O2Q1`O2pB0123f6O2S26O1S27O1S28O6Q1~Q21n10112400021012500Q28O7Q27O2Q1@Q22Q15Q1@Q1AQ1[Q1CQ10Q1Df>Q1_O2O2Q1`O2pB0123f5O2S29O1S2:O2S2;n10112400021112600O2S2<O1O1Q1sQ1tQ1KQ1KQ1uQ1KO1Q1wQ1cQ10Q1KQ1QQ1df=Q1eQ2<O1S2=O6O5O1Q1FO3Q2=O7Q2<O2O2f;f9O4O7pB0127Q17Q1QQ1hQ1QQ18Q19Q1:Q1;p,2R2p,2RRf1Q1?p,2R2Q1@Q1{Q1IQ1JQ10Q1KQ1QQ1Rf=Q1SQ1TQ1UQ1@Q1|Q1YQ10Q11Q1ZQ1UQ29O1O1S2>Q1IQ1JQ10Q1KQ1QQ1Rf0Q1YQ1KQ1KQ1cQ10Q1KQ1QQ1df0f1O6Q1~Q21n10112400021012500f1O7Q27O2Q2;n10112400021112600O2S2?O1O1Q1sQ1tQ1KQ1KQ1uQ1KO1Q1wQ1cQ10Q1KQ1QQ1df=Q1eQ2?O1S2@O6O5O1Q1FO3Q2@O7Q2?O2O2f;f9O4O7i281gpB0128Q17Q11Q15Q1@Q1pQ1nO1S2AQ1gO2S2BO1S2CQ11Q18Q19Q1:Q1;p,2R2p,2RRf1Q1?p,2R2Q1@Q1{Q1IQ1JQ10Q1KQ1QQ1Rf=Q1SQ1TQ1UQ1@Q1|Q1YQ10Q11Q2>Q1IQ1JQ10Q1KQ1QQ1Rf0Q1YQ1KQ1KQ1cQ10Q1KQ1QQ1df0Q1eQ26O1S2DO6Q1~Q21n10112400021012500Q2DO7Q27O2f0n10112400021112600O2S2EO1O1Q1sQ1tQ1KQ1KQ1uQ1KO1Q1wQ1cQ10Q1KQ1QQ1df=Q1eQ2EO1S2FO6O5O1Q1FO3Q2FO7Q2EO2O2f;f9O4O7pB0127f1f5Q1@Q1AQ1BQ1CQ10Q1Df=Q1EO2O2Q1GO2pB0123S2GQ1IQ1JQ10Q1KQ1QQ1Rf<Q1SQ1TQ1UQ1@Q1VQ1nO1S2HQ1YQ10Q11Q1ZQ25O1S2IQ1IQ1JQ10Q1KQ1QQ1Rf0Q1YQ1KQ1KQ1cQ10Q1KQ1QQ1df0Q1eQ29O1S2JO6Q1SQ1if0O1Q20Q1kf0O1O3Q1SQ1mQ1jQ1mO3n10112400021012500Q2JO7S2KQ29O2Q2Bn10112400021112600O2S2LO1O1Q1sQ1tQ1KQ1KQ1uQ1KO1Q1wQ1cQ10Q1KQ1QQ1df<Q1eQ2LO1S2MO6O5O1Q1FO3Q2MO7Q2LO2O2S2NQ1@Q2GQ1IQ1JQ10Q1KQ1QQ1Rf<Q1SQ1TQ1UQ1@Q2HQ1YQ10Q11Q2IQ1IQ2KQ2:O2Q2Cn10112400021112600O2S2OO1O1Q1sQ1tQ1KQ1KQ1uQ1KO1Q1wQ1cQ10Q1KQ1QQ1df<Q1eQ2OO1S2PO6O5O1Q1FO3Q2PO7Q2OO2O2S2QQ2IQ12g00nkS2RQ12f0O2Q14Q12Q2>f0O3Q1YQ10Q14Q12Q1ZQ1UQ1@Q1AQ1[Q1CQ10Q1Df@Q1_O2O2Q1`O2pB0123f7O2S2SO1O1f0O3Q14Q11Q1@Q1AQ1BQ1CQ10Q1DfAQ1EO2O2Q1GO2pB0123S2TQ1IQ1JQ10Q1KQ1QQ1Rf@Q1SQ1TQ1UQ1@Q1VQ1CQ10f@O2S2UO1S2VQ1YQ10Q11f1Q1IQ1JQ10Q1KQ1QQ1Rf0Q1YQ1KQ1KQ1cQ10Q1KQ1QQ1df0Q1eQ1@Q1AQ1[Q1CQ10Q1DfBQ1_O2O2Q1`O2pB0123f9O2S2WO1S2XO6Q1SQ1if0O1Q1CQ10fBO2S2YQ1kf0O1O3S2ZQ1SQ1mQ1CQ10fAO2S2[Q1mO3S2\n10112400021012500Q2XO7S2]Q15Q2WO1S2^O2Q15Q1@Q1pQ2UO1Q1@Q1AQ1[Q1CQ10Q1DfAQ1_O2O2Q1`O2pB0123f8O2S2_O2S2`O1n10112400021112600O2S2aO1O1Q1sQ1tQ1KQ1KQ1uQ1KO1Q1wQ1cQ10Q1KQ1QQ1df@Q1eQ2aO1S2bO6O5O1Q1FO3Q2bO7Q2aO2O2Q15Q1@Q2TQ1IQ1JQ10Q1KQ1QQ1Rf@Q1SQ1TQ1UQ1@Q2VQ1YQ10Q11f1Q1IQ2]Q2WO2Q2`n10112400021112600O2S2cO1O1Q1sQ1tQ1KQ1KQ1uQ1KO1Q1wQ1cQ10Q1KQ1QQ1df@Q1eQ2cO1S2dO6O5O1Q1FO3Q2dO7Q2cO2O2O1O3i295Heqo0pB1129f1Q10Q14Q12Q1ZQ1UQ2_O1O1Q1CQ10f0O2O3Q17Q11Q15Q1IQ1JQ10Q1KQ1QQ1Rf1Q1YQ1KQ1KQ1cQ10Q1KQ1QQ1df1Q2XO6Q2ZQ2\n10112400021012500Q2XO7S2eQ2WO2S2fO1S2gQ11Q14Q11Q1@Q1AQ1BQ1CQ10Q1DfCQ1EO2O2Q1GO2pB0123S2hQ1IQ1JQ10Q1KQ1QQ1RfBQ1SQ1TQ1UQ1@Q1VQ2YO1S2if0O2S2jO1O1Q1sQ1tQ1KQ1KQ1uQ1KO1Q1wQ1cQ10Q1KQ1QQ1dfBQ1eQ2jO1S2kO6O5O1Q1FO3Q2kO7Q2jO2O2Q15Q1@Q2hQ1IQ1JQ10Q1KQ1QQ1RfBQ1SQ1TQ1UQ1@Q2iQ1IQ1JQ10Q1KQ1QQ1Rf2Q1YQ1KQ1KQ1cQ10Q1KQ1QQ1df2Q1eQ1@Q1AQ1[Q1CQ10Q1DfCQ1_O2O2Q1`O2pB0123f:O2S2lO1S2mO6Q1SQ1if0O1Q1CQ10fCO2Q1kf0O1O3Q1SQ1mQ2YQ1mO3n10112400021012500Q2mO7Q2lO2O2S2nO1O1Q1sQ1tQ1KQ1KQ1uQ1KO1Q1wQ1cQ10Q1KQ1QQ1dfBQ1eQ2nO1S2oO6O5O1S2pQ1FO3Q2oO7Q2nO2O2O1S2qO3pB0127Q17Q11Q15Q1@Q1VQ2[O1S2rQ2fO2S2sO1S2tQ11Q14Q11Q1@Q2hQ1IQ1JQ10Q1KQ1QQ1RfBQ1SQ1TQ1Uf0O1O1S2uQ1sQ1tQ1KQ1KQ1uQ1KO1Q1wQ1cQ10Q1KQ1QQ1dfBQ1ef0O1O6O5O1Q1FO3Q1ef0O1O7f0O2O2Q2qO3pB0127Q17Q1QQ1eQ2sO1S2vQ1QQ14Q11Q1@Q2hQ1IQ1JQ10Q1KQ1QQ1RfBQ1SQ1TQ1UQ15Q2nO1S2wO1O1Q1sQ1tQ1KQ1KQ1uQ1KO1Q1wQ1cQ10Q1KQ1QQ1dfBf0O6O5O1Q1FO3f0O7Q2wO2O2Q2qO3pB0128Q17Q11Q15Q1IQ1JQ10Q1KQ1QQ1RfAQ1SQ1TQ1UQ2tO1S2xO1Q1sQ1tQ1KQ1KQ1uQ1KO1Q1wQ1cQ10Q1KQ1QQ1dfAQ2vO6O5O1S2yQ1FO3Q2vO7S2zQ2sO2O1Q11Q14Q11Q1@Q2hf0O2Q2qO3pB0127Q17Q1AQ1UQ2sO1S2{Q1AQ14Q11Q1@Q2hQ15Q1IQ1JQ10Q1KQ1QQ1RfBQ1SQ1Tf0O1Q2pQ1FO3Q2oO7Q2nO2O1O2Q2qO3pB0127Q17Q11Q15Q1@Q1AQ1BQ1CQ10Q1DfBQ1EO2O2Q1GO2pB0123S2|Q1IQ1JQ10Q1KQ1QQ1RfAQ1SQ1TQ2{O1Q2yQ1FO3Q2vO7Q2sO2S2}O2O1S2~Q11Q14Q11f0Q2qO3pB0127Q2RQ11Q2~O2Q1@Q2|Q15Q2}O1O2g00oES30Q2|Q2}O2O6Q2xg010iS31Q2sO1O6Q1IQ2zQ2tO2g012IS32Q2zQ2sO2O6Q1eQ2tO1g013oS33Q2sO1O6Q1@Q2rQ2gO2Q30Q2rQ2fO2O6Q1IQ2eQ2^O2S34Q32Q2eQ2WO2O6Q14Q11Q1@Q2|Q1IQ1JQ10Q1KQ1QQ1RfAQ1SQ1TQ1UQ1@Q2rQ34O2S35O1O1Q1sQ1tQ1KQ1KQ1uQ1KO1Q1wQ1cQ10Q1KQ1QQ1dfAQ1eQ35O1S36O6O5O1Q1FO3Q36O7Q35O2O2Q2~O3epB0129pB0125f0O1Q14Q12Q1ZQ1UQ26O1O1Q1vQ10O1O3Q17Q11Q15Q1@Q1VQ1}O1S37Q1@Q1pQ1}O1Q2SO2S38O2S39O1S3:Q11Q14Q11Q1@Q2TQ1IQ1JQ10Q1KQ1QQ1Rf@Q1SQ2uQ1sQ1tQ1KQ1KQ1uQ1KO1Q1wQ1cQ10Q1KQ1QQ1df@Q1ef0O1O6O5O1Q1FO3Q1ef0O1O7f0O2O2Q15Q1@Q2TQ1IQ1JQ10Q1KQ1QQ1Rf@Q1SQ1TQ1UQ1@Q2VQ2`O2S3;O1O1Q1sQ1tQ1KQ1KQ1uQ1KO1Q1wQ1cQ10Q1KQ1QQ1df@Q1eQ3;O1S3<O6O5O1S3=Q1FO3Q3<O7Q3;O2O2O1S3>O3pB0127Q17Q1QQ1eQ39O1S3?Q1QQ14Q11Q1@Q2TQ1IQ1JQ10Q1KQ1QQ1Rf@Q1SQ1TQ1UQ15Q3;O1S3@O1O1Q1sQ1tQ1KQ1KQ1uQ1KO1Q1wQ1cQ10Q1KQ1QQ1df@f0O6O5O1Q1FO3f0O7Q3@O2O2Q3>O3pB0128Q17Q11Q15Q1IQ1JQ10Q1KQ1QQ1Rf?Q1SQ1TQ1UQ3:O1S3AO1Q1sQ1tQ1KQ1KQ1uQ1KO1Q1wQ1cQ10Q1KQ1QQ1df?Q3?O6O5O1S3BQ1FO3Q3?O7S3CQ39O2O1Q11Q14Q11Q1@Q2Tf0O2Q3>O3pB0127Q17Q1AQ1UQ39O1S3DQ1AQ14Q11Q1@Q2TQ15Q1IQ1JQ10Q1KQ1QQ1Rf@Q1SQ1Tf0O1Q3=Q1FO3Q3<O7Q3;O2O1O2Q3>O3pB0127Q17Q11Q15Q1@Q1AQ1BQ1CQ10Q1Df@Q1EO2O2Q1GO2pB0123S3EQ1IQ1JQ10Q1KQ1QQ1Rf?Q1SQ1TQ3DO1Q3BQ1FO3Q3?O7Q39O2S3FO2O1S3GQ11Q14Q11f0Q3>O3pB0127Q2RQ11Q3GO2Q1@Q3EQ15Q3FO1O2Q30Q3EQ3FO2O6Q3AQ31Q39O1O6Q1IQ3CQ3:O2Q32Q3CQ39O2O6Q1eQ3:O1Q33Q39O1O6Q1@Q37Q15Q38O1O2S3HQ30Q37Q38O2O6Q14Q11Q1@Q3EQ1IQ1JQ10Q1KQ1QQ1Rf?Q1SQ1TQ1UQ3HO1O1Q1sQ1tQ1KQ1KQ1uQ1KO1Q1wQ1cQ10Q1KQ1QQ1df?Q1eQ3HO1S3IO6O5O1Q1FO3Q3IO7Q3HO2O2Q3GO3epB0129n10112201021112501f0O1pB2129i2:2o0pB212:Q14Q11Q2QQ15Q2NO1O3eO4Q18Q19Q1:Q1;p,2R2p,2RRf0Q1?p,2R2Q2Qf:f8O4O7eQ1@Q2AQ1zO2Q30Q2AQ1gO2O6Q1eQ1zO1Q33Q1gO1O6Q1UQ1zO1Q31Q1gO1O6Q1@Q1fQ15f4O1O2S3JQ30Q1ff4O2O6i2;6FULL__pB212;Q18Q19Q1:Q1;p,2R2p,2RRQ1yQ1?p,2R2Q1@Q1HQ1IQ1JQ10Q1KQ1QQ1Rf;Q1SQ1TQ1UQ1@Q1XQ1YQ10Q11Q1ZQ1UQ1@Q1aQ15f3O1O2S3KO1O1Q1IQ1JQ10Q1KQ1QQ1Rf0Q1YQ1KQ1KQ1cQ10Q1KQ1QQ1df0Q1eQ3JO1S3LO6Q1lQ1on10112400021012500Q3LO7Q3JO2Q1@Q1qQ3KO2n10112400021112600O2S3MO1O1Q1sQ1tQ1KQ1KQ1uQ1KO1Q1wQ1cQ10Q1KQ1QQ1df;Q1eQ3MO1S3NO6O5O1Q1FO3Q3NO7Q3MO2O2f9f7O4O7eQ18Q19Q1:Q1;p,2R2p,2RRQ1>Q1=p,2R2Q15f3O1f;f9f7O5O7ei2<2HTpB212<f1f0O6i2=1HpB012=pB0120pB0121pB0122i2>2HBpB012>i2?2HKpB012?i2@2b2pB012@i2A2b1pB012Ai2B2k2pB012Bi2C2k1pB012Ci2D1ppB012Do").
Qed.

Lemma am_finish_ctrl nu k1 k2 b1 b2 :
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (am_finish st nu k1 b1)) (am_finish cst nu k2 b2).
Proof. intros HK HB o st cst ->. pose proof (am_carve_ctrl) as HC. unfold am_finish, bad_answer. sync. Qed.

Lemma am_after_brk_ctrl nu k1 k2 b1 b2 :
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (am_after_brk st nu k1 b1)) (am_after_brk cst nu k2 b2).
Proof. intros HK HB o st cst ->. pose proof (am_finish_ctrl) as HF. unfold am_after_brk, bad_answer. sync. Qed.

Lemma alloc_meta_ctrl k1 k2 b1 b2 :
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (alloc_meta st k1 b1)) (alloc_meta cst k2 b2).
Proof.
  intros HK HB o st cst ->. pose proof (am_after_brk_ctrl) as HA. pose proof (am_take_ctrl k1 k2 b1 b2 HK HB) as HT.
  unfold alloc_meta, bad_answer. sync.
Qed.

Lemma ta_fin_ctrl m mask k1 k2 :
  KREL RR k1 k2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (ta_fin st m mask k1)) (ta_fin cst m mask k2).
Proof. intros HK o st cst ->. unfold ta_fin. sync. Qed.

Lemma try_avail_ctrl sc k1 k2 b1 b2 :
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (try_avail sc st k1 b1)) (try_avail sc cst k2 b2).
Proof.
  intros HK HB o st cst ->. pose proof (ta_fin_ctrl) as HF. pose proof (activate_group_ctrl) as HA.
  unfold try_avail, guard. sync.
Qed.

Lemma ag_tail_ctrl sc m p cnt ai k1 k2 :
  KREL RR k1 k2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (ag_tail full_lay st sc m p cnt ai k1)) (ag_tail lay_none cst sc m p cnt ai k2).
Proof. intros HK o st cst ->. unfold ag_tail. cbn [lh_hdr full_lay lay_none]. rewrite <- (strip_hdr_havoc p st). sync.
Qed.

Lemma alloc_group_ctrl rec1 rec2 sc req k1 k2 b1 b2 :
  (forall sc' req' k1' k2' b1' b2', KREL RR k1' k2' -> BREL RR b1' b2' ->
     forall o st cst, cst = strip st -> strel RR (prun o (rec1 st sc' req' k1' b1')) (rec2 cst sc' req' k2' b2')) ->
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st ->
  strel RR (prun o (alloc_group R1 full_lay rec1 st sc req k1 b1)) (alloc_group R2 lay_none rec2 cst sc req k2 b2).
Proof.
  ltac2:(KReplay.run1 (kr_t_MallocCtrl ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g001GS10g00=CS11Q11Q10Q11g0049S12p,2R1O1pB1000pB1000S13Q12p,2R1O1Q12p,2R1O1i202x3pB1120i212x2pB1121i222x1pB1122i232x0pB1123i241xpB1124Q10Q11Q11Q10Q11Q12p,2R2O1pB1000pB1000S14Q12p,2R2O1g015SS15g00;lS16Q11p,2R2O3S17pB1120pB1121pB1122pB1123pB1124Q11Q11Q10g002bS18Q12p,2R1O1pB1000pB1000S19Q10Q18Q12p,2R2O1pB1000pB1000S1:Q12p,2R1O1Q12p,2R2O1Q11Q11Q13Q14Q12p,2R1O1Q12p,2R2O1g005MS1;p,1Op,4pansp,4pupdQ11p,2R1p,2R2p,2RRf3f2O9g006hS1<p,1Op,4pansp,4pupdp,2R1p,2R2p,2RRf2f1O8S1=p,1OQ10Q10g008CS1>Q10f0g008]S1?f1O1O3S1@g00:SS1AQ16Q11g00=aS1Bp,1Op,2R1O2S1Cp,2R2p,2RRg00>AS1Dp,1Op,4pansp,4pupdp,2R1f3fCf2f;f:f9f7O5O6fBf1f;f:f8f6O5O7pB1000i253cstpB1125i262stpB1126i271opB1127pB1000pB1000i283b2'pB1128i293b1'pB1129i2:3k2'pB112:i2;3k1'pB112;i2<4req'pB112<i2=3sc'pB112=Q1;p,1Op,4pansp,4pupdQ18p,2R1p,2R2p,2RRf4f3O9Q1<p,1Op,4pansp,4pupdp,2R1p,2R2p,2RRf3f2O8p,1OQ10Q10Q1@g00:5S1EQ10Q1?f2O1Q10Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f4g016lS1Fp,2R1g018JS1Gf?f3f=f<f;f9O8O6Q1Fp,2R2g019eS1Hf>f0f=f<f:f8O8O7pB0125g01;@Q11g0000S1IQ1IQ11Q11Q19Q1:Q1;p,1Op,4pansp,4pupdQ18p,2R1p,2R2p,2RRf1f0O9p,1OQ10Q10Q1@Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f3g01<gS1Jp,2R1Q1Gf2f;f:f9f8f7f6O9O6Q1Jp,2R2Q1Hf1f;f:f9f8f7f5O9O7pB1000pB1125pB1126pB1127pB1000i2>2k2pB112>i2?2k1pB112?i2@2aipB112@i2A3cntpB112Ai2B1ppB112Bi2C1mpB112Ci2D2scpB112Dg01>AQ1IQ10Q12p,2R1O1pB1000Q10Q12p,2R2O1pB1000Q12p,2R1O1Q12p,2R2O1g01?jS1Kp,1Op,4pansp,4pupdp,2R1p,2R2p,2RRf3f2O8Q1=p,1OQ10Q10Q1@Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f3g01AFS1Lp,2R1f:f2f9f7O5O6Q1Lp,2R2f:f1f8f6O5O7pB1000pB1125pB1126pB1127pB1000pB1000i2E2b2pB112Ei2F2b1pB112FpB112>pB112?pB112Cg01BbQ19Q1:Q12p,2R1O1Q12p,2R2O1Q1;p,1Op,4pansp,4pupdQ18p,2R1p,2R2p,2RRf3f2O9Q1=p,1OQ10Q10Q1@Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f3g01DLS1Mp,2R1f2f9f7O4O6Q1Mp,2R2f1f8f6O4O7pB1000pB1125pB1126pB1127pB1000pB1000pB112EpB112FpB112>pB112?f0Q10Q18g00\3S1NQ1IQ12p,2R1O1f0g01EiS1OQ12p,2R1O1g01FIS1Pg01FfS1Qg01GCS1Rg00__S1Sg00`=S1Tg00`bS1UO1O1S1VO2S1Wg01HZS1Xg01I7S1YQ1Yg01ITS1Zg01JkS1[fBO1O2S1\Q1OQ11g01LHS1]g01LfS1^Q1OQ11Q1PfBQ1Sg01MCS1_Q1TQ1TQ1UO1O1S1`O1O1S1aO2g01MhS1bfBg01OIS1cf2fBO2S1dO2g01PaS1eg01R=S1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fg01R\O1O1O1O1O1O1O1O1S1gg01S;S1hQ1gg01TXS1ig01V2S1jfBQ1SQ1_Q1UO1O1S1kO2S1lO1Q1dO3Q1\O3n0100000020000S1mQ1SQ1UO1O2g01VPS1nQ1XQ1YQ1\Q1mO2Q1ZO2Q1WO2O2Q1VQ1mn0100000020001S1oO2S1pQ1ZO2O2S1qQ1BQ11Q11Q12p,2R1O1Q1OQ1BQ11Q11O2S1rQ1]g01VmS1sg01WKS1tfBf2O2O1S1uQ1nQ1OQ11Q1]Q1PQ1OQ11Q1]g01XiS1vfBO1Q1PfBQ1SQ1TQ1TQ1TQ1`O1S1wO1O1S1xO1S1yO2O2Q1XQ1dQ1cg01YGS1zg01ZbS1{fBf2O2O1Q1XfBQ1SQ1UO1O2O2O2Q1dn0100000020000S1|Q1YQ1SQ1`O1S1}Q1oO2O2Q1uO2Q1OQ11Q1]Q1^Q1lQ1SQ1UO1O2Q1PQ1YQ1SQ1wO1Q1RO2S1~Q1pO2S20O2Q1VQ1OQ11Q1]Q1^Q1lQ1VO2Q1PQ1YQ1}Q1RO2S21Q1pO2O2Q1kQ1OQ11Q1]Q1^Q1lg00j6S22O2S23Q20O2Q1kQ1OQ11Q1]Q23Q1PQ1YQ1VQ1RO2S24Q1pO2O2Q1SQ1_Q1TQ1UO1O1O1S25Q1on0100000020001n0100000020001n0100000020001n0100000020001Q1on0100000020101S26Q1SQ1_Q1_Q1UO1O1O1S27O2O2Q1OQ1rg01\CS28Q1Pg01\`S29Q1XQ1XfAg01^>S2:O2Q1ZO2O1S2;Q1XQ1\Q1ZO2O2Q1]Q1nQ21Q2;O2Q1PQ1|Q1YQ1VQ26O2O2O2O2g01_SS2<Q11Q11Q1SQ1UO1Q2;O4Q2<Q11Q11Q26Q29Q1XQ1YQ1\Q26O2Q1ZO2O1O4S2=n0100000020001Q2=n0100000020101S2>g01`3S2?Q16Q11p,2R1g01aLS2@Q22f0g01bcS2AQ1Xg01d=g01e[O2S2BO4S2CQ11Q1OQ15Q16Q11p,2R1O3S2DQ1sg01g6S2Eg01hWS2FQ1zQ1{fEf5O2O1S2GO1f1f0O3O1S2HQ2?Q16Q11p,2R1g01j5S2Ig01kLS2JO1Q11fBpB0000O5Q1OQ2Dg01lmS2Kf0O1Q1Lp,2R1f3Q2GQ10fDf0g00nIS2LQ1IO1O2i2G3st2pB012GfAO5Q1BQ10g00R[S2MQ2Dg01nFS2Ng01ocS2Of0f1Q2GO4S2PQ1Jp,2R1Q1Gg00D8S2Qg00ERg021=g022`Q1Xg0246f0O1Q1SQ1UO1O2O1f0O2i2H1cpB012HS2Rg025WS2Sf5g0272S2Tg028QS2Uf3Q1SQ1TQ1TQ1_Q1UO1O1O1O1S2VO2O1S2Wf1O3O2S2XfGf5Q2<Q2MQ11f0Q22O4S2Yf4Q1OQ11Q1PQ1OQ11Q1Pg00c3S2Zf4Q1SQ1UO1O2S2[Q2ZQ1QQ2ZQ1SQ1TQ1TQ1TQ1TQ1TQ1TQ1TQ1xO1O1O1O1O1O1O1O1Q1ZO2S2\Q1YQ1ZQ1[fGO1O2S2]O2Q1SQ1UO1O2S2^O2Q2[Q2^n0100000020000S2_Q22O2Q22Q2_n0100000020001S2`fEO9i2I3ridn200112400012112G12In0100000020001n0100000020001i2J1rpB012JO5i2K6neededn200112400012112A12KS2afDf2g0291S2bQ2ZQ1XQ1ZQ1YQ1oQ1\O2O2Q2:O2S2cO1S2dQ2cQ10Q11Q1OQ12p,2R1O1Q1Pf0Q22O2S2eQ1Lp,2R1f2f1Q10fCf0Q2LQ1IO1O2pB012GS2ff@O5S2gQ1NQ1IQ12p,2R1O1g02:QS2hf1Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q1PfDQ1aO2Q1bfDQ1cf4fDO2S2iO2Q1eQ1gQ1hQ1gQ1iQ1jfDQ1kO2O1Q2iO3Q1YQ1ZQ1[fDO1O2S2jO3n0100000020000S2kQ1SQ1UO1O2Q1nQ1XQ1YQ2jQ2kO2Q1ZO2Q1WO2O2Q1VQ2kn0100000020001Q2jO2O2Q2:O2O1O2S2lQ1Jp,2R1Q1GQ2Sf3Q2TQ22O1g02;jS2mf2f0f1Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q1PfEQ1aO2S2nQ1bfEQ1cf5fEO2S2oO2Q1eQ1gQ1hQ1gQ1iQ1jfEQ1kO2S2pO1S2qQ2oO3Q1YQ1ZQ1[fEO1O2S2rO3n0100000020000S2sQ1SQ1UO1O2Q1nQ1XQ1YQ2rQ2sO2Q1ZO2Q1WO2O2Q1VQ2sn0100000020001S2tQ2rO2O2Q2:O2O1S2uQ2rQ2tO6O3fEf3g02=HS2vf2f0f1O3S2wQ2tQ2ZQ2tQ1SQ1UO1O2S2xfCO9Q2?Q16Q11p,2R1Q2Ig02>bS2yO1Q11fApB0000O5S2zi2L1gn10112400021112L00n0100000020001i2M3idxpB012Mi2N3st1pB012Nf>O5n0100000020101f?f1Q2LQ1IO1O2S2{i2O2mon10112O00021112C00pB012OpB0126S2|Q10Q18Q1NQ1IQ12p,2R2O1f0Q1OQ12p,2R2O1Q1qQ1BQ11Q11Q12p,2R2O1Q2>Q2?Q16Q11p,2R2Q2CQ11Q1OQ17Q2HQ2?Q16Q11p,2R2Q2IQ2JO1Q11fApB0000O5Q1OQ17Q2Kf0O1Q1Lp,2R2f3Q2GQ2ff@O5Q1BQ10Q2MQ17Q2PQ1Jp,2R2Q1HQ2XfGf5Q2Yf4Q2`fDO9n200112400012112G12In0100000020001n0100000020001pB012JO5n200112400012112A12KS2}fCf2Q2dQ2cQ10Q11Q1OQ12p,2R2O1Q2eQ1Lp,2R2f2f1Q10fBf0Q2LQ1IO1O2S2~pB012Gf?O5S30Q1NQ1IQ12p,2R2O1Q2lQ1Jp,2R2Q1HQ2Sf3Q2TQ22O1f2O3S31fEf3Q2wQ2tQ2xfBO9Q2?Q16Q11p,2R2Q2IQ2yO1Q11f@pB0000O5S32n10112400021112L00n0100000020001pB012MpB012Nf=O5n0100000020101f>f1Q2LQ1IO1O2S33n10112O00021112C00pB012OpB0126S34f;f:p,1OQ10Q10Q18Q1>Q10f1Q1?f2O1O3S35Q1EQ10Q1?f3O1Q10Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f5Q1NQ1IQ12p,2R1O1f2Q1OQ12p,2R1O1Q1PQ1WQ1XQ1YQ1YQ1ZQ1[fFO1O2S36Q1OQ11Q1]Q1^Q1OQ11Q1PfFQ1aO2S37Q1bfFQ1cf5fFO2S38O2Q1eQ1gQ1hQ1gQ1iQ1jfFQ1kO2S39O1S3:Q38O3Q36O3n0100000020000S3;Q1SQ1UO1O2Q1nQ1XQ1YQ36Q3;O2Q1ZO2Q1WO2O2Q1VQ3;n0100000020001S3<O2S3=Q1ZO2O2S3>Q1BQ11Q11Q12p,2R1O1Q1OQ1rQ1]Q1sQ1tfFf5O2O1S3?Q1nQ1OQ11Q1]Q1PQ1OQ11Q1]Q1vfFO1Q1PfFQ1yO2O2S3@Q1XQ38Q1cQ1zQ1{fFf5O2O1Q1XfFQ1SQ1UO1O2S3AO2O2Q38n0100000020000S3BQ1YQ1}Q3<O2O2Q3?O2Q1OQ11Q1]Q1^Q39Q1SQ1UO1O2S3CQ1PQ1~Q3=O2S3DO2Q1VQ1OQ11Q1]Q1^Q39Q1VO2S3EQ1PQ21Q3=O2O2Q1kQ1OQ11Q1]Q1^Q39Q22O2S3FQ3DO2Q1kQ1OQ11Q1]Q3FQ1PQ24Q3=O2O2Q25Q3<n0100000020001n0100000020001n0100000020001n0100000020001Q3<n0100000020101S3GQ27O2O2Q1OQ1rQ28Q1PQ29Q1XQ1XfEQ2:O2Q1ZO2O1S3HQ1XQ36Q1ZO2O2S3IQ1]Q1nQ21Q3HO2S3JQ1PQ3BQ1YQ1VQ3GO2O2O2O2Q2<Q11Q11Q1SQ1UO1Q3HO4S3KQ2<Q11Q11Q3GQ29Q1XQ1YQ36Q3GO2Q1ZO2O1O4S3Ln0100000020001Q3Ln0100000020101S3MQ2?Q16Q11p,2R1Q2CQ11Q1OQ2DQ1sQ2EQ2FQ1zQ1{fIf8O2O1S3NO1f1f0O3O1S3OQ2?Q16Q11p,2R1Q2IQ2JO1Q11fFpB0000O5Q1OQ2DQ2Kf0O1Q1Lp,2R1f3Q3NQ10fHf0Q2LQ1IO1O2pB012GS3PfEO5Q1BQ10Q2MQ2DQ2NQ2Of0f1Q3NO4Q1Jp,2R1Q1GQ2XfKf5Q2Yf4Q1OQ11Q1PQ1OQ11Q1PQ2[Q2ZQ1QQ2\Q1YQ1ZQ1[fKO1O2S3QO2Q1SQ1UO1O2S3RO2Q2[Q3Rn0100000020000S3SQ22O2Q22Q3Sn0100000020001S3TfIO9n200112400012112G12In0100000020001n0100000020001pB012JO5n200112400012112A12KfHf5Q2bQ2ZQ1XQ1ZQ1YQ3<Q36O2O2Q2:O2S3UO1S3VQ3UQ10Q11Q1OQ12p,2R1O1Q2eQ1Lp,2R1f2f1Q10fGf0Q2LQ1IO1O2pB012GS3WfDO5Q1NQ1IQ12p,2R1O1Q2hf1Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q1PfHQ1aO2S3XQ1bfHQ1cf7fHO2S3YO2Q1eQ1gQ1hQ1gQ1iQ1jfHQ1kO2O1S3ZQ3YO3Q1YQ1ZQ1[fHO1O2S3[O3n0100000020000S3\Q1SQ1UO1O2Q1nQ1XQ1YQ3[Q3\O2Q1ZO2Q1WO2O2Q1VQ3\n0100000020001S3]Q3[O2O2Q2:O2O1S3^O2S3_Q1Jp,2R1Q1GQ2Sf3Q2TQ22O1Q2mf2f0f1Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q1PfIQ1aO2S3`Q1bfIQ1cf8fIO2S3aO2Q1eQ1gQ1hQ1gQ1iQ1jfIQ1kO2O1S3bQ3aO3Q1YQ1ZQ1[fIO1O2S3cO3n0100000020000S3dQ1SQ1UO1O2Q1nQ1XQ1YQ3cQ3dO2Q1ZO2Q1WO2O2Q1VQ3dn0100000020001S3eQ3cO2O2Q2:O2O1S3fQ3cQ3eO6O3fIf3Q2wQ3eQ2ZQ3eQ1SQ1UO1O2S3gfGO9Q2?Q16Q11p,2R1Q2IQ2yO1Q11fEpB0000O5n10112400021112L00n0100000020001pB012MpB012NfBO5n0100000020101fCf4Q2LQ1IO1O2n10112O00021112C00O6Q1NQ1IQ12p,2R2O1f2Q1OQ12p,2R2O1Q1PQ1WQ1XQ1YQ36Q1OQ11Q1]Q1^Q1OQ11Q37Q1bfFQ1cf1fFO2S3hO2Q1eQ1gQ1hQ1gQ3:Q3hO3Q36O3n0100000020000S3iQ1SQ1UO1O2Q1nQ1XQ1YQ36Q3iO2Q1ZO2Q1WO2O2Q1VQ3in0100000020001S3jO2S3kQ1ZO2O2Q1BQ11Q11Q12p,2R2O1Q1OQ1rQ1]Q1sQ1tfFf1O2O1S3lQ1nQ1OQ11Q1]Q1PQ1OQ11Q3@Q1XQ3hQ1cQ1zQ1{fFf1O2O1Q3AO2O2Q3hn0100000020000S3mQ1YQ1}Q3jO2O2Q3lO2Q1OQ11Q1]Q3CQ1PQ1~Q3kO2S3nO2Q1VQ1OQ11Q1]Q3EQ1PQ21Q3kO2O2Q1kQ1OQ11Q1]Q3FQ3nO2Q1kQ1OQ11Q1]Q3FQ1PQ24Q3kO2O2Q25Q3jn0100000020001n0100000020001n0100000020001n0100000020001Q3jn0100000020101S3oQ27O2O2Q1OQ1rQ28Q3IQ1]Q3JQ1PQ3mQ1YQ1VQ3oO2O2O2O2Q3KQ2<Q11Q11Q3oQ29Q1XQ1YQ36Q3oO2Q1ZO2O1O4S3pn0100000020001Q3pn0100000020101Q2?Q16Q11p,2R2Q2CQ11Q1OQ17Q1sQ2EQ2FQ1zQ1{fIf4O2O1S3qO1f1f0O3O1Q2?Q16Q11p,2R2Q2IQ2JO1Q11fEpB0000O5S3rQ1OQ17Q2Kf0O1Q1Lp,2R2f3Q3qQ3WfDO5Q1BQ10Q2MQ17Q2NQ2Of0f1Q3qO4Q1Jp,2R2Q1HQ2XfKf5Q2Yf4Q3TfHO9S3sn200112400012112G12In0100000020001n0100000020001pB012JO5n200112400012112A12KfGf1Q2bQ2ZQ1XQ1ZQ1YQ3jQ36O2O2Q2:O2S3tO1Q3tQ10Q11Q1OQ12p,2R2O1Q2eQ1Lp,2R2f2f1Q10fFf0Q2LQ1IO1O2pB012GS3ufCO5S3vQ1NQ1IQ12p,2R2O1Q2hf1Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q3XQ1bfHQ1cf3fHO2S3wO2Q1eQ1gQ1hQ1gQ3ZQ3wO3Q3[O3n0100000020000S3xQ1SQ1UO1O2Q1nQ1XQ1YQ3[Q3xO2Q1ZO2Q1WO2O2Q1VQ3xn0100000020001Q3[O2O2Q2:O2O1O2Q1Jp,2R2Q1HQ31fIf3Q2wQ1OQ11Q1]Q1^Q1OQ11Q3`Q1bfIQ1cf4fIO2S3yO2Q1eQ1gQ1hQ1gQ3bQ3yO3Q3cO3n0100000020000S3zQ1SQ1UO1O2Q1nQ1XQ1YQ3cQ3zO2Q1ZO2Q1WO2O2Q1VQ3zn0100000020001S3{Q2ZQ3{Q1SQ1UO1O2fFO9Q2?Q16Q11p,2R2Q2IQ2yO1Q11fDpB0000O5S3|n10112400021112L00n0100000020001pB012MpB012NfAO5n0100000020101Q2~n10112O00021112C00O7pB0125Q1Dp,1Op,4pansp,4pupdp,2R1f4Q1NQ1IQ12p,2R1O1f1Q1OQ12p,2R1O1Q1PQ1WQ1XQ1YQ2rQ1OQ11Q1]Q1^Q1OQ11Q2nQ1bfEQ1cf4fEO2S3}O2Q1eQ1gQ1hQ1gQ2qQ3}O3Q2rO3n0100000020000S3~Q1SQ1UO1O2Q1nQ1XQ1YQ2rQ3~O2Q1ZO2Q1WO2O2Q1VQ3~n0100000020001S40O2S41Q1ZO2O2Q1BQ11Q11Q12p,2R1O1Q1OQ1rQ1]Q1sQ1tfEf4O2S42O1S43Q1nQ1OQ11Q1]Q1PQ1OQ11Q1]Q1vfEO1Q1PfEQ1yO2O2S44Q1XQ3}Q1cQ1zQ1{fEf4O2S45O1S46Q1XfEQ1SQ1UO1O2S47O2S48O2Q3}n0100000020000S49Q1YQ1}Q40O2O2Q43O2Q1OQ11Q1]Q1^Q2pQ1SQ1UO1O2S4:Q1PQ1~Q41O2S4;O2Q1VQ1OQ11Q1]Q1^Q2pQ1VO2S4<Q1PQ21Q41O2O2Q1kQ1OQ11Q1]Q1^Q2pQ22O2S4=Q4;O2Q1kQ1OQ11Q1]Q4=Q1PQ24Q41O2O2Q25Q40n0100000020001n0100000020001n0100000020001n0100000020001Q40n0100000020101S4>Q27O2O2Q1OQ1rQ28Q1PQ29Q1XQ1XfDQ2:O2Q1ZO2O1S4?Q1XQ2rQ1ZO2O2S4@Q1]Q1nQ21Q4?O2S4AQ1PQ49Q1YQ1VQ4>O2O2O2O2Q2<Q11Q11Q1SQ1UO1Q4?O4S4BQ2<Q11Q11Q4>Q29Q1XQ1YQ2rQ4>O2Q1ZO2O1O4S4Cn0100000020001Q4Cn0100000020101Q2?Q16Q11p,2R1Q2CQ11Q1OQ2DQ1sQ2EQ2FQ1zQ1{fHf7O2O1S4DO1f1f0O3O1Q2?Q16Q11p,2R1Q2IQ2JO1Q11fEpB0000O5Q1OQ2DQ2Kf0O1Q1Lp,2R1f3Q4DQ3WfDO5Q1BQ10Q2MQ2DQ2NQ2Of0f1Q4DO4Q1Jp,2R1Q1GQ2XfJf5Q2Yf4Q1OQ11Q1PQ1OQ11Q1PQ2[Q2ZQ1QQ2\Q1YQ1ZQ1[fJO1O2S4EO2Q1SQ1UO1O2S4FO2Q2[Q4Fn0100000020000S4GQ22O2Q22Q4Gn0100000020001S4HfHO9n200112400012112G12In0100000020001n0100000020001pB012JO5n200112400012112A12KfGf4Q2bQ2ZQ1XQ1ZQ1YQ40Q2rO2O2Q2:O2S4IO1Q4IQ10Q11Q1OQ12p,2R1O1Q2eQ1Lp,2R1f2f1Q3ufCO5Q1NQ1IQ12p,2R1O1Q2hf1Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q1PfGQ1aO2S4JQ1bfGQ1cf6fGO2S4KO2Q1eQ1gQ1hQ1gQ1iQ1jfGQ1kO2S4LO1S4MQ4KO3Q2]O3n0100000020000S4NQ1SQ1UO1O2Q1nQ1XQ1YQ2]Q4NO2Q1ZO2Q1WO2O2Q1VQ4Nn0100000020001S4OQ2]O2O2Q2:O2S4PO1S4QO2Q1Jp,2R1Q1GQ2Sf3Q2TQ22O1Q2mf2f0f1Q3^Q3[Q3]O6O3fHf3Q2wQ3]Q2ZQ3]Q1SQ1UO1O2fFO9Q2?Q16Q11p,2R1Q2IQ2yO1Q11fDpB0000O5n10112400021112L00n0100000020001pB012MpB012NfAO5n0100000020101fBf3Q2LQ1IO1O2n10112O00021112C00O6S4RQ12Q1CO1S4SQ1EQ11Q3}Q11Q1AQ16Q11Q1Cp,2R2p,2RRf1Q1NQ1IQ12p,2R2O1f3Q1OQ12p,2R2O1Q1PQ1WQ1XQ1YQ2]Q1OQ11Q1]Q1^Q1OQ11Q4JQ1bfGf1O2Q1eQ1gQ1hQ1gQ4Mf1O3Q2]O3n0100000020000S4TQ1SQ1UO1O2Q1nQ1XQ1YQ2]Q4TO2Q1ZO2Q1WO2O2Q1VQ4Tn0100000020001S4UO2S4VQ1ZO2O2Q1BQ11Q11Q12p,2R2O1Q1OQ1rQ1]Q1sQ1tfGQ1?f6O1O2O1S4WQ1nQ1OQ11Q1]Q1PQ1OQ11Q1]Q1vfGO1Q1PfGQ1yO2O2S4XQ1Xf1Q1cQ1zQ1{fGQ1?f6O1O2O1Q1XfGQ1SQ1UO1O2S4YO2S4ZO2f1n0100000020000S4[Q1YQ1}Q4UO2O2Q4WO2Q1OQ11Q1]Q1^Q4LQ1SQ1UO1O2S4\Q1PQ1~Q4VO2S4]O2Q1VQ1OQ11Q1]Q1^Q4LQ1VO2S4^Q1PQ21Q4VO2O2Q1kQ1OQ11Q1]Q1^Q4LQ22O2S4_Q4]O2Q1kQ1OQ11Q1]Q4_Q1PQ24Q4VO2O2Q25Q4Un0100000020001n0100000020001n0100000020001n0100000020001Q4Un0100000020101S4`Q27O2O2Q1OQ1rQ28Q1PQ29Q1XQ1XfFQ2:O2Q1ZO2O1S4aQ1XQ2]Q1ZO2O2S4bQ1]Q1nQ21Q4aO2S4cQ1PQ4[Q1YQ1VQ4`O2O2O2O2Q2<Q11Q11Q1SQ1UO1Q4aO4S4dQ2<Q11Q11Q4`Q29Q1XQ1YQ2]Q4`O2Q1ZO2O1O4S4en0100000020001Q4en0100000020101Q2?Q16Q11p,2R2Q2CQ11Q1OQ17Q1sQ2EQ2FQ1zQ1{fJQ1?f9O1O2O1S4fO1f1f0O3O1Q2?Q16Q11p,2R2Q2IQ2JO1Q11fFpB0000O5S4gQ1OQ17Q2Kf0O1Q1Lp,2R2f3Q4fQ3PfEO5Q1BQ10Q2MQ17Q2NQ2Of0f1Q4fO4Q1Jp,2R2Q1HQ2XfLf5Q2Yf4Q1OQ11Q1PQ1OQ11Q1PQ2[Q2ZQ1QQ2\Q1YQ1ZQ1[fLO1O2S4hO2Q1SQ1UO1O2S4iO2Q2[Q4in0100000020000S4jQ22O2Q22Q4jn0100000020001fIO9S4kn200112400012112G12In0100000020001n0100000020001pB012JO5S4ln200112400012112A12KfHQ1?f6O1Q2bQ2ZQ1XQ1ZQ1YQ4UQ2]O2O2Q2:O2S4mO1Q4mQ10Q11Q1OQ12p,2R2O1Q2eQ1Lp,2R2f2f1Q3WfDO5S4nQ1NQ1IQ12p,2R2O1Q2hf1Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q3`Q1bfIf3O2Q1eQ1gQ1hQ1gQ3bf3O3Q3cO3n0100000020000S4oQ1SQ1UO1O2Q1nQ1XQ1YQ3cQ4oO2Q1ZO2Q1WO2O2Q1VQ4on0100000020001Q3cO2O2Q2:O2O1O2Q1Jp,2R2Q1HQ31fJf3Q2wQ1OQ11Q1]Q1^Q1OQ11Q1PfJQ1aO2S4pQ1bfJf4O2Q1eQ1gQ1hQ1gQ1iQ1jfJQ1kO2S4qO1S4rf4O3Q4EO3n0100000020000S4sQ1SQ1UO1O2Q1nQ1XQ1YQ4EQ4sO2Q1ZO2Q1WO2O2Q1VQ4sn0100000020001S4tQ2ZQ4tQ1SQ1UO1O2fGO9Q2?Q16Q11p,2R2Q2IQ2yO1Q11fEpB0000O5S4un10112400021112L00n0100000020001pB012MpB012NfBO5n0100000020101fCQ1?f5O1Q2LQ1IO1O2S4vn10112O00021112C00O7i2P1zpB012PQ1EQ1OQ42Q1OQ1AQ16Q11Q1Cp,2R2p,2RRf1Q1NQ1IQ12p,2R2O1f3Q1OQ12p,2R2O1Q1PQ1WQ1XQ1YQ2]Q4OO2S4wQ1ZO2O2S4xQ1BQ11Q11Q12p,2R2O1Q1OQ1rQ1]Q1sf1O1Q1nQ1OQ11Q1]Q1PQ1OQ11Q4XQ1XQ4KQ4ZO2Q4Kn0100000020000S4yQ1YQ1}Q4OO2S4zO2Q1sf1O1O2Q1OQ11Q1]Q4\Q1PQ1~Q4wO2S4{O2Q1VQ1OQ11Q1]Q4^Q1PQ21Q4wO2O2Q1kQ1OQ11Q1]Q4_Q4{O2Q1kQ1OQ11Q1]Q4_Q1PQ24Q4wO2O2Q25Q4On0100000020001n0100000020001n0100000020001n0100000020001S4|Q4On0100000020101S4}Q27O2O2Q1OQ1rQ28Q4bQ1]Q4cQ1PQ4yQ1YQ1VQ4}O2O2O2O2Q4dQ2<Q11Q11Q4}Q29Q1XQ1YQ2]Q4}O2Q1ZO2O1O4S4~n0100000020001Q4~n0100000020101Q4ln200112400012112A12KfHQ1?f6O1Q4QQ4PQ10Q11Q1OQ12p,2R2O1Q2eQ4nQ1NQ1IQ12p,2R2O1Q2hf1Q3fO2Q1Jp,2R2Q1HQ31fJf3Q2wQ1OQ11Q1]Q1^Q1OQ11Q4pQ1bfJQ1cf9fJO2S50O2Q1eQ1gQ1hQ1gQ4rQ50O3Q4EO3n0100000020000S51Q1SQ1UO1O2Q1nQ1XQ1YQ4EQ51O2Q1ZO2Q1WO2O2Q1VQ51n0100000020001S52Q2ZQ52Q1SQ1UO1O2fGO9Q4un10112400021112L00n0100000020001pB012MpB012NfBO5S53n0100000020101Q4vn10112O00021112C00O7i2Q1bpB012QQ1EQ10Q1?Q45O1S54Q10Q1AQ16Q11Q1Cp,2R2p,2RRf1Q1NQ1IQ12p,2R2O1f3Q1OQ12p,2R2O1Q4xQ1BQ11Q11Q12p,2R2O1Q1OQ1rQ1]Q1sQ1tfGf6O2O1S55Q1nQ1OQ11Q1]Q1PQ1OQ11Q4XQ1XQ4KQ1cQ1zf1O1Q4YO2O2Q4Kn0100000020000S56Q4zO2Q55O2Q4|Q4On0100000020101S57Q27O2O2Q1OQ1rQ28Q4bQ1]Q4cQ1PQ56Q1YQ1VQ57O2O2O2O2Q4dQ2<Q11Q11Q57Q29Q1XQ1YQ2]Q57O2Q1ZO2O1O4S58n0100000020001Q58n0100000020101Q2?Q16Q11p,2R2Q2CQ11Q1OQ17Q1sQ2EQ2FQ1zf4O1O1f1f0O3O1Q4gQ1OQ17Q2Kf0O1Q1Lp,2R2f3Q1zf4O1Q3PfEO5Q1BQ10Q2MQ17Q2NQ2Of0f1Q1zf4O1O4Q4kn200112400012112G12In0100000020001n0100000020001pB012JO5n200112400012112A12KQ53n0100000020101Q4vn10112O00021112C00O7pB012CQ1EQ10Q1?Q46O1S59Q10Q1AQ16Q11Q1Cp,2R2p,2RRf1Q1NQ1IQ12p,2R2O1f3Q1OQ12p,2R2O1Q4xQ1BQ11Q11Q12p,2R2O1Q1OQ1rQ1]Q55Q1nQ1OQ11Q1]Q1PQ1OQ11Q4XQ1XQ4KQ1cf1Q4YO2O2Q4Kn0100000020000S5:Q4zO2Q55O2Q4|Q4On0100000020101S5;Q27O2O2Q1OQ1rQ28Q4bQ1]Q4cQ1PQ5:Q1YQ1VQ5;O2O2O2O2Q4dQ2<Q11Q11Q5;Q29Q1XQ1YQ2]Q5;O2Q1ZO2O1O4S5<n0100000020001Q5<n0100000020101Q2?Q16Q11p,2R2Q2CQ11Q1OQ17Q1sQ2EQ2Ff4O1f1f0O3O1Q4gQ1OQ17Q2Kf0O1Q1Lp,2R2f3f4Q3PfEO5Q1BQ10Q2MQ17Q2NQ2Of0f1f4O4Q4kn200112400012112G12In0100000020001n0100000020001pB012JO5n200112400012112A12KQ53n0100000020101Q4vn10112O00021112C00O7pB012CQ1EQ11Q48Q11Q1AQ16Q11Q1Cp,2R2p,2RRf1Q1NQ1IQ12p,2R2O1f3Q1OQ12p,2R2O1Q4xQ1BQ11Q11Q12p,2R2O1Q1OQ1rQ1]Q55Q1nQ1OQ11Q1]Q1PQ1OQ11Q4XQ1XQ4Kf1O2Q4Kn0100000020000S5=Q4zO2Q55O2Q4|Q4On0100000020101S5>Q27O2O2Q1OQ1rQ28Q4bQ1]Q4cQ1PQ5=Q1YQ1VQ5>O2O2O2O2Q4dQ2<Q11Q11Q5>Q29Q1XQ1YQ2]Q5>O2Q1ZO2O1O4S5?n0100000020001Q5?n0100000020101Q2?Q16Q11p,2R2Q2CQ11Q1OQ17Q1sQ2EQ2FQ1?Q1zQ1{fJf9O2O1S5@O1S5AO1f1f0O3O1Q4gQ1OQ17Q2Kf0O1Q1Lp,2R2f3Q5AQ3PfEO5Q1BQ10Q2MQ17Q2NQ2Of0f1Q5AO4Q4kn200112400012112G12In0100000020001S5Bn0100000020001pB012JO5n200112400012112A12KQ53n0100000020101Q4vn10112O00021112C00O7pB012PQ1Eg02@CQ1rO1S5CQ2FQ46O1Q5CQ1AQ16Q11Q1Cp,2R2p,2RRf1Q1NQ1IQ12p,2R2O1f3Q1OQ12p,2R2O1Q4xQ1BQ11Q11Q12p,2R2O1Q1OQ1rQ1]Q55Q1nQ1OQ11Q1]Q1PQ1OQ11Q4XQ1XQ4KQ1cQ1zQ1{fGf6O2O1Q4YO2O2Q4Kn0100000020000S5DQ4zO2Q55O2Q4|Q4On0100000020101S5EQ27O2O2Q1OQ1rQ28Q4bQ1]Q4cQ1PQ5DQ1YQ1VQ5EO2O2O2O2Q4dQ2<Q11Q11Q5EQ29Q1XQ1YQ2]Q5EO2Q1ZO2O1O4S5Fn0100000020001Q5Fn0100000020101Q2?Q16Q11p,2R2Q2CQ11Q1OQ17Q1sQ2Ef4f1f0O3O1Q4gQ5Bn0100000020001pB012JO5n200112400012112A12KQ53n0100000020101Q4vn10112O00021112C00O7i2R1lpB012Rf2Q18g00nkS5GQ18f0O2S5HQ1>Q18f3f0O3Q1NQ1IQ1>Q18f5f0O3Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f9Q1NQ1IQ12p,2R1O1f1Q1OQ12p,2R1O1Q1PQ1WQ1XQ1YQ4EQ52O2S5IQ1ZO2O2S5JQ1BQ11Q11Q12p,2R1O1Q1OQ1rQ1]Q1sQ1tfJf9O2O1S5KQ1nQ1OQ11Q1]Q1PQ1OQ11Q1]Q1vfJO1Q1PfJQ1yO2O2Q1XQ50Q1cQ5@Q1XfJQ1SQ1UO1O2O2O2Q50n0100000020000S5LQ1YQ1}Q52O2O2Q5KO2Q1OQ11Q1]Q1^Q4qQ1SQ1UO1O2Q1PQ1~Q5IO2S5MO2Q1VQ1OQ11Q1]Q1^Q4qQ1VO2Q1PQ21Q5IO2O2Q1kQ1OQ11Q1]Q1^Q4qQ22O2S5NQ5MO2Q1kQ1OQ11Q1]Q5NQ1PQ24Q5IO2O2Q25Q52n0100000020001n0100000020001n0100000020001n0100000020001Q52n0100000020101S5OQ27O2O2Q1OQ1rQ28Q1PQ29Q1XQ1XfIQ2:O2Q1ZO2O1S5PQ1XQ4EQ1ZO2O2Q1]Q1nQ21Q5PO2Q1PQ5LQ1YQ1VQ5OO2O2O2O2Q2<Q11Q11Q1SQ1UO1Q5PO4Q2<Q11Q11Q5OQ29Q1XQ1YQ4EQ5OO2Q1ZO2O1O4S5Qn0100000020001Q5Qn0100000020101S5RQ2?Q16Q11p,2R1Q2CQ11Q1OQ2DQ1sQ2EQ2FQ1zQ1{fMf<O2O1S5SO1f1f0O3O1S5TQ2?Q16Q11p,2R1Q2IQ2JO1Q11fJpB0000O5S5UQ1OQ2DQ2Kf0O1Q1Lp,2R1f3Q5SQ10fLf0Q2LQ1IO1O2pB012GS5VfIO5Q1BQ10Q2MQ2DQ2NQ2Of0f1Q5SO4S5WQ1Jp,2R1Q1GQ2XfOf5Q2Yf4Q1OQ11Q1PQ1OQ11Q1PQ2[Q2ZQ1QQ2\Q1YQ1ZQ1[fOO1O2S5XO2Q1SQ1UO1O2S5YO2Q2[Q5Yn0100000020000S5ZQ22O2Q22Q5Zn0100000020001S5[fMO9n200112400012112G12In0100000020001n0100000020001pB012JO5n200112400012112A12KfLf9Q2bQ2ZQ1XQ1ZQ1YQ52Q4EO2O2Q2:O2S5\O1S5]Q5\Q10Q11Q1OQ12p,2R1O1Q2eQ1Lp,2R1f2f1Q10fKf0Q2LQ1IO1O2pB012GS5^fHO5Q1NQ1IQ12p,2R1O1Q2hf1Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q1PfLQ1aO2Q1bfLQ1cf;fLO2S5_O2Q1eQ1gQ1hQ1gQ1iQ1jfLQ1kO2O1Q5_O3Q4hO3n0100000020000S5`Q1SQ1UO1O2Q1nQ1XQ1YQ4hQ5`O2Q1ZO2Q1WO2O2Q1VQ5`n0100000020001S5aQ4hO2O2Q2:O2O1O2S5bQ1Jp,2R1Q1GQ2Sf3Q2TQ22O1Q2mf2f0f1Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q1PfMQ1aO2Q1bfMQ1cf<fMO2S5cO2Q1eQ1gQ1hQ1gQ1iQ1jfMQ1kO2S5dO1Q5cO3Q1YQ1ZQ1[fMO1O2S5eO3n0100000020000S5fQ1SQ1UO1O2Q1nQ1XQ1YQ5eQ5fO2Q1ZO2Q1WO2O2Q1VQ5fn0100000020001S5gQ5eO2O2Q2:O2S5hO1S5iQ5eQ5gO6S5jO3fMf3Q2wQ5gQ2ZQ5gQ1SQ1UO1O2S5kfKO9Q2?Q16Q11p,2R1Q2IQ2yO1Q11fIpB0000O5S5ln10112400021112L00n0100000020001pB012MpB012NfFO5n0100000020101fGf8Q2LQ1IO1O2n10112O00021112C00O6Q1NQ1IQ12p,2R2O1f1Q1OQ12p,2R2O1Q5JQ1BQ11Q11Q12p,2R2O1Q5RQ2?Q16Q11p,2R2Q2CQ11Q1OQ17Q5TQ2?Q16Q11p,2R2Q2IQ2JO1Q11fIpB0000O5S5mQ1OQ17Q2Kf0O1Q1Lp,2R2f3Q1?Q5SO1S5nQ5^fHO5Q1BQ10Q2MQ17Q2NQ2Of0f1Q5nO4S5oQ1Jp,2R2Q1HQ2XfOf5Q2Yf4Q5[fLO9n200112400012112G12In0100000020001n0100000020001pB012JO5n200112400012112A12KfKQ1?f9O1Q5]Q5\Q10Q11Q1OQ12p,2R2O1Q2eQ1Lp,2R2f2f1Q10fJf0Q2LQ1IO1O2pB012GS5pfGO5Q1NQ1IQ12p,2R2O1Q5bQ1Jp,2R2Q1HQ31fMf3Q2wQ5gQ5kfJO9Q2?Q16Q11p,2R2Q2IQ2yO1Q11fHpB0000O5S5qn10112400021112L00n0100000020001pB012MpB012NfEO5n0100000020101fFQ1?f8O1Q2LQ1IO1O2n10112O00021112C00O7i2S5Heqo1pB112Sf1Q1IQ1>Q18f6g00HLQ1If0O2S5rO3Q5JQ1OQ5GQ1Of0O2S5sQ1>Q1OQ1PQ1WQ1XQ1YQ3QQ1OQ11Q1]Q1^Q1OQ11Q1PfKQ1aO2Q1bfKQ1cf:fKO2S5tO2Q1eQ1gQ1hQ1gQ1iQ1jfKQ1kO2O1Q5tO3Q3QO3n0100000020000S5uQ1SQ1UO1O2Q1nQ1XQ1YQ3QQ5uO2Q1ZO2Q1WO2O2Q1VQ5un0100000020001O2Q1ZO2O2f0O3Q1OQ1>Q1OQ1PQ1WQ1XQ1YQ5eQ5gO2S5vQ1ZO2O2f0O3Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f>Q1OQ12p,2R1O1f1Q1BQ11Q11Q12p,2R1O1Q1OQ1rQ1]Q1sQ1tfNf=O2O1S5wQ1nQ1OQ11Q1]Q1PQ1OQ11Q1]Q1vfNO1Q1PfNQ1yO2O2Q1XQ1cf=fNO2S5xQ1cQ1zQ1{fNf=O2O1Q1XfNQ1SQ1UO1O2O2O2Q5xn0100000020000S5yQ1YQ1}Q1OQ11Q1]Q1^Q1OQ11Q1PfNQ1aO2Q1bfNQ5xO2Q1eQ1gQ1hQ1gQ1iQ1jfNQ1kO2S5zO1Q5xO3Q1YQ1ZQ1[fNO1O2S5{O3n0100000020000S5|Q1SQ1UO1O2Q1nQ1XQ1YQ5{Q5|O2Q1ZO2Q1WO2O2Q1VQ5|n0100000020001S5}O2O2Q5wO2Q1OQ11Q1]Q1^Q5zQ1SQ1UO1O2Q1PQ1~Q1YQ5{Q5}O2S5~O2S60O2Q1VQ1OQ11Q1]Q1^Q5zQ1VO2Q1PQ21Q5~O2O2Q1kQ1OQ11Q1]Q1^Q5zQ22O2S61Q60O2Q1kQ1OQ11Q1]Q61Q1PQ24Q5~O2O2Q25Q5}n0100000020001n0100000020001n0100000020001n0100000020001Q5}n0100000020101S62Q27O2O2Q1OQ1rQ28Q1PQ29Q1XQ1XfMQ2:O2Q1ZO2O1S63Q1XQ5{Q1ZO2O2Q1]Q1nQ21Q63O2Q1PQ5yQ1YQ1VQ62O2O2O2O2Q2<Q11Q11Q1SQ1UO1Q63O4Q2<Q11Q11Q62Q29Q1XQ1YQ5{Q62O2Q1ZO2O1O4S64n0100000020001Q64n0100000020101S65Q2?Q16Q11p,2R1Q2CQ11Q1OQ2DQ1sQ2EQ2FQ1zQ1{fQf@O2O1S66O1f1f0O3O1S67Q2?Q16Q11p,2R1Q2IQ2JO1Q11fNpB0000O5Q1OQ2DQ2Kf0O1Q1Lp,2R1f8Q66Q10fPf0Q2LQ1IO1O2pB012GS68fMO5Q1BQ10Q2MQ2DQ2NQ2Of0f1Q66O4Q1Jp,2R1Q1GQ2QQ2RQ2Sf:Q2Wf1O3O2S69fSf:Q2Yf4Q1OQ11Q1PQ1OQ11Q1PQ2[Q2ZQ1QQ2\Q1YQ1ZQ1[fSO1O2S6:O2Q1SQ1UO1O2S6;O2Q2[Q6;n0100000020000S6<Q22O2Q22Q6<n0100000020001S6=fQO9n200112400012112G12In0100000020001n0100000020001pB012JO5n200112400012112A12KfPf=Q2bQ2ZQ1XQ1ZQ1YQ5}Q5{O2O2Q2:O2S6>O1S6?Q6>Q10Q11Q1OQ12p,2R1O1Q2eQ1Lp,2R1f7f1Q10fOf0Q2LQ1IO1O2pB012GS6@fLO5Q1NQ1IQ12p,2R1O1Q2hf1Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q1PfPQ1aO2Q1bfPQ1cf?fPO2S6AO2Q1eQ1gQ1hQ1gQ1iQ1jfPQ1kO2S6BO1Q6AO3Q1YQ1ZQ1[fPO1O2S6CO3n0100000020000S6DQ1SQ1UO1O2Q1nQ1XQ1YQ6CQ6DO2Q1ZO2Q1WO2O2Q1VQ6Dn0100000020001S6EQ6CO2O2Q2:O2O1S6FO2S6GQ1Jp,2R1Q1GQ2Sf8Q2TQ22O1Q2mf2f0f1Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q1PfQQ1aO2Q1bfQQ1cf@fQO2S6HO2Q1eQ1gQ1hQ1gQ1iQ1jfQQ1kO2O1Q6HO3Q1YQ1ZQ1[fQO1O2S6IO3n0100000020000S6JQ1SQ1UO1O2Q1nQ1XQ1YQ6IQ6JO2Q1ZO2Q1WO2O2Q1VQ6Jn0100000020001S6KQ6IO2O2Q2:O2O1Q6IQ6KO6O3fQf8Q2wQ6KQ2ZQ6KQ1SQ1UO1O2S6LfOO9Q2?Q16Q11p,2R1Q2IQ2yO1Q11fMpB0000O5n10112400021112L00n0100000020001pB012MpB012NfJO5n0100000020101O6Q1OQ12p,2R2O1f1Q1BQ11Q11Q12p,2R2O1Q65Q2?Q16Q11p,2R2Q2CQ11Q1OQ17Q67Q2?Q16Q11p,2R2Q2IQ2JO1Q11fMpB0000O5Q1OQ17Q2Kf0O1Q1Lp,2R2f8Q1?Q66O1S6MQ6@fLO5Q1BQ10Q2MQ17Q2NQ2Of0f1Q6MO4Q1Jp,2R2Q1HQ69fSf:Q2Yf4Q6=fPO9n200112400012112G12In0100000020001n0100000020001pB012JO5n200112400012112A12KfOQ1?f=O1Q6?Q6>Q10Q11Q1OQ12p,2R2O1Q2eQ1Lp,2R2f7f1Q10fNf0Q2LQ1IO1O2pB012GS6NfKO5Q1NQ1IQ12p,2R2O1Q6GQ1Jp,2R2Q1HQ2Sf8Q2TQ22O1f2O3fQf8Q2wQ6KQ6LfNO9Q2?Q16Q11p,2R2Q2IQ2yO1Q11fLpB0000O5n10112400021112L00n0100000020001pB012MpB012NfIO5n0100000020101O7i2T4HeqbpB112Tf1Q1>Q1OQ1PQ1WQ1XQ1YQ4hQ5aO2Q1ZO2O2S6Og02@cS6PO3Q1OQ1rQ1]Q1sQ1tfMf<O2O1S6QQ1nQ1OQ11Q1]Q1PQ1OQ11Q1]Q1vfMO1Q1PfMQ1yO2O2Q1XQ5cQ1cQ5SQ1XfMQ1SQ1UO1O2O2O2Q5cn0100000020000S6RQ1YQ1}Q5gO2O2Q6QO2Q1OQ11Q1]Q1^Q5dQ1SQ1UO1O2Q1PQ1~Q5vO2S6SO2Q1VQ1OQ11Q1]Q1^Q5dQ1VO2Q1PQ21Q5vO2O2Q1kQ1OQ11Q1]Q1^Q5dQ22O2S6TQ6SO2Q1kQ1OQ11Q1]Q6TQ1PQ24Q5vO2O2Q25Q5gn0100000020001n0100000020001n0100000020001n0100000020001Q5gn0100000020101S6UQ27O2O2Q1OQ1rQ28Q1PQ29Q1XQ1XfLQ2:O2Q1ZO2O1S6VQ1XQ5eQ1ZO2O2Q1]Q1nQ21Q6VO2Q1PQ6RQ1YQ1VQ6UO2O2O2O2Q2<Q11Q11Q1SQ1UO1Q6VO4Q2<Q11Q11Q6UQ29Q1XQ1YQ5eQ6UO2Q1ZO2O1O4S6Wn0100000020001Q6Wn0100000020101S6XQ1rQ5GQ1rf0O2Q1>Q1rQ65f0O3Q1BQ11Q11Q1>Q1rQ1OQ1rQ1]Q1sQ1tfPf?O2O1S6YQ1nQ1OQ11Q1]Q1PQ1OQ11Q1]Q1vfPO1Q1PfPQ1yO2O2Q1XQ6AQ1cQ1zQ1{fPf?O2O1S6ZQ1XfPQ1SQ1UO1O2O2O2Q6An0100000020000S6[Q1YQ1}Q6EO2O2Q6YO2Q1OQ11Q1]Q1^Q6BQ1SQ1UO1O2Q1PQ1~Q1YQ6CQ6EO2S6\O2S6]O2Q1VQ1OQ11Q1]Q1^Q6BQ1VO2Q1PQ21Q6\O2O2Q1kQ1OQ11Q1]Q1^Q6BQ22O2S6^Q6]O2Q1kQ1OQ11Q1]Q6^Q1PQ24Q6\O2O2Q25Q6En0100000020001n0100000020001n0100000020001n0100000020001Q6En0100000020101S6_Q27O2O2Q1OQ1rQ28Q1PQ29Q1XQ1XfOQ2:O2Q1ZO2O1S6`Q1XQ6CQ1ZO2O2Q1]Q1nQ21Q6`O2Q1PQ6[Q1YQ1VQ6_O2O2O2O2Q2<Q11Q11Q1SQ1UO1Q6`O4Q2<Q11Q11Q6_Q29Q1XQ1YQ6CQ6_O2Q1ZO2O1O4S6an0100000020001Q6an0100000020101f0O3Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1fAQ1BQ11Q11Q12p,2R1O1f1Q2?Q16Q11p,2R1Q2CQ11Q1OQ2DQ1sQ2EQ2FQ1zQ1{fTfCO2O1S6bO1f1f0O3O1S6cQ2?Q16Q11p,2R1Q2IQ2JO1Q11fQpB0000O5Q1OQ2DQ2Kf0O1Q1Lp,2R1f;Q6bQ10fSf0Q2LQ1IO1O2pB012GS6dfPO5Q1BQ10Q2MQ2DQ2NQ2Of0f1Q6bO4Q1Jp,2R1Q1GQ2QQ2RQ2Sf=Q2Wf1O3O2S6efVf=Q2Yf4Q1OQ11Q1PQ1OQ11Q1PQ2[Q2ZQ1QQ2\Q1YQ1ZQ1[fVO1O2S6fO2Q1SQ1UO1O2S6gO2Q2[Q6gn0100000020000S6hQ22O2Q22Q6hn0100000020001S6ifTO9n200112400012112G12In0100000020001n0100000020001pB012JO5n200112400012112A12KO6Q1BQ11Q11Q12p,2R2O1f1Q2?Q16Q11p,2R2Q2CQ11Q1OQ17Q6cQ2?Q16Q11p,2R2Q2IQ2JO1Q11fPpB0000O5Q1OQ17Q2Kf0O1Q1Lp,2R2f;Q1?Q6bO1S6jQ10fRf0Q2LQ1IO1O2pB012GS6kfOO5Q1BQ10Q2MQ17Q2NQ2Of0f1Q6jO4Q1Jp,2R2Q1HQ6efVf=Q2Yf4Q6ifSO9n200112400012112G12In0100000020001n0100000020001pB012JO5n200112400012112A12KO7i2U4HeqppB112Uf1Q11Q11Q1>Q1rQ1OQ1rQ1]Q1sQ1tfSfBO2O1S6lQ1nQ1OQ11Q1]Q1PQ1OQ11Q1]Q1vfSO1Q1PfSQ1yO2O2Q1XQ1cfBfSO2S6mQ1cQ1zQ1{fSfBO2O1Q1XfSQ1SQ1UO1O2O2O2Q6mn0100000020000S6nQ1YQ1}Q1OQ11Q1]Q1^Q1OQ11Q1PfSQ1aO2Q1bfSQ6mO2Q1eQ1gQ1hQ1gQ1iQ1jfSQ1kO2S6oO1Q6mO3Q6:O3n0100000020000S6pQ1SQ1UO1O2Q1nQ1XQ1YQ6:Q6pO2Q1ZO2Q1WO2O2Q1VQ6pn0100000020001S6qO2O2Q6lO2Q1OQ11Q1]Q1^Q6oQ1SQ1UO1O2Q1PQ1~Q1YQ6:Q6qO2S6rO2S6sO2Q1VQ1OQ11Q1]Q1^Q6oQ1VO2Q1PQ21Q6rO2O2Q1kQ1OQ11Q1]Q1^Q6oQ22O2S6tQ6sO2Q1kQ1OQ11Q1]Q6tQ1PQ24Q6rO2O2Q25Q6qn0100000020001n0100000020001n0100000020001n0100000020001Q6qn0100000020101S6uQ27O2O2Q1OQ1rQ28Q1PQ29Q1XQ1XfRQ2:O2Q1ZO2O1S6vQ1XQ6:Q1ZO2O2Q1]Q1nQ21Q6vO2Q1PQ6nQ1YQ1VQ6uO2O2O2O2Q2<Q11Q11Q1SQ1UO1Q6vO4Q2<Q11Q11Q6uQ29Q1XQ1YQ6:Q6uO2Q1ZO2O1O4S6wn0100000020001Q6wn0100000020101Q2<Q11Q11f1f0O4O3g02ACS6xQ16Q11Q1Cp,2R2p,2RRQ2@Q22f1Q2AQ2BO4S6yQ11g02B\S6zQ16Q11p,1Og02D3p,1Op,4pansO2S6{p,4pupdp,2R1p,4pupdfEQ2@Q22f2Q2AQ2BO4f0O3Q1OQ2DQ1sQ2EQ2FQ1zQ1{fUfDO2O1S6|O1f2f0O3O1S6}Q2?Q16Q11p,2R1Q2IQ2JO1Q11fRpB0000O5Q1OQ2DQ2Kf0O1Q1Lp,2R1f<Q6|Q10fTf0Q2LQ1IO1O2pB012GS6~fQO5Q1BQ10Q2MQ2DQ2NQ2Of0f2Q6|O4Q1Jp,2R1Q1GQ2QQ2RQ2Sf>Q2TQ2Uf4Q2VO2O1f1O3O2S70fWf>Q2Yf5Q1OQ11Q1PQ1OQ11Q1PQ2Zf5Q1SQ1UO1O2S71Q2ZQ1QQ2\Q1YQ1ZQ1[fWO1O2S72O2Q1SQ1UO1O2S73O2Q71Q73n0100000020000S74Q22O2Q22Q74n0100000020001S75fUO9n200112400012112G12In0100000020001n0100000020001S76O8S77i2V1apB012VQ11Q1OQ17Q6}Q2?Q16Q11p,2R2Q2IQ2JO1Q11fQpB0000O5Q1OQ17Q2Kf0O1Q1Lp,2R2f<Q1?Q6|O1S78Q6dfPO5Q1BQ10Q2MQ17Q2NQ2Of0f2Q78O4Q1Jp,2R2Q1HQ70fWf>Q2Yf5Q75fTO9n200112400012112G12In0100000020001n0100000020001S79pB012JS7:Q11Q77Q15Q16Q11Q1CO3Q1EQ1BQ10Q2MO2S7;Q2<Q10Q2MQ1?g02ENS7<Q10Q2MQ2NQ2Of1f3Q1zQ1{fVfEO2O1S7=O4S7>O3S7?O1S7@g02EkS7AQ10Q2MQ7>O3S7BO4Q7;Q1AQ16Q11Q1Cp,2R2p,2RRf1Q1OQ17Q1sQ2EQ2FQ1zQ1{fWfFO2O1S7CO1f4f2O3O1S7DQ2?Q16Q11p,2R2Q2IQ2JO1Q11fSpB0000O5S7EQ1OQ17Q2Kf2O1Q1Lp,2R2f>Q1?Q7CO1Q10fUf0Q2LQ1IO1O2pB012GS7FfRO5S7GQ1BQ10Q2MQ17f0Q1Jp,2R2Q1HQ2QQ2RQ2Sf@Q2TQ2Uf6Q2VO2O1S7Hf1O3O2fYf@Q2Yf7Q1OQ11Q1PQ1OQ11Q1PQ2Zf7Q1SQ1UO1O2S7IQ2ZQ1QQ2\Q1YQ1ZQ1[fYO1O2S7JO2Q1SQ1UO1O2S7KO2Q7IQ7Kn0100000020000S7LQ22O2Q22Q7Ln0100000020001S7MfVO9n200112400012112G12In0100000020001n0100000020001O7pB012BQ1EQ10Q1?Q2Sf=Q2WQ7?O3S7NO1S7OQ10Q1AQ16Q11Q1Cp,2R2p,2RRf1Q1OQ17Q7DQ7EQ1OQ17Q2Kf2O1Q7GQ1Jp,2R2Q1HQ2QQ2Rf0O2fWf>Q2<Q2MQ11Q7AQ10Q2MQ2NQ2Of2f4Q7CO4O3Q22O4S7Pf5Q75fTO9n0100000020001n0100000020001O7pB012CQ1EQ10Q1?Q2QQ2RQ7NO2O1S7QQ10Q1AQ16Q11Q1Cp,2R2p,2RRf1Q1OQ17Q7DQ7EQ1OQ17Q2Kf2O1Q7GQ1Jp,2R2Q1Hf0fWf>Q7Pf5Q75fTO9n0100000020001n0100000020001O7pB012CQ1sQ2EQ2FQ7=O1f3f1O3O1S7RQ1OQ5sQ1>Q1OQ7Df0O3Q1OQ1>Q1OQ1sQ2EQ2FQ1zQ1{fYfHO2O1S7SO1f6f4O3O1f0O3Q1AQ16Q11Q1Cp,2R2p,2RRQ6zQ16Q11p,1OQ6{p,4pupdp,2R1p,4pupdfJQ2@Q22f7Q2AQ2BO4f5O3S7TQ1OQ2Df1Q2?Q16Q11p,2R1Q2IQ2JO1Q11fWpB0000O5Q1OQ2DQ2Kf5O1Q1Lp,2R1fAQ1zQ1{fZfIO2O1S7UQ10fYf0Q2LQ1IO1O2pB012GfVO5Q1BQ10Q2MQ2DQ2NQ2Of5f7Q7UO4S7VQ1Jp,2R1Q1GQ2QQ2RQ2SfCQ2TQ2Uf9Q2VO2O1S7Wf1O3O2f\fCQ2Yf:Q1OQ11Q1PQ1OQ11Q1PQ2Zf:Q1SQ1UO1O2S7XQ2ZQ1QQ2\Q1YQ1ZQ1[f\O1O2S7YO2Q1SQ1UO1O2S7ZO2Q7XQ7Zn0100000020000S7[Q22O2Q22Q7[n0100000020001S7\fZO9n200112400012112G12In0100000020001n0100000020001O8Q1OQ17f1Q2?Q16Q11p,2R2Q2IQ2JO1Q11fVpB0000O5Q1OQ17Q2Kf5O1Q1Lp,2R2fAQ1?Q7UO1Q10fXf0Q2LQ1IO1O2S7]pB012GS7^fUO5Q1Jp,2R2Q1HQ1?Q2QQ2RQ2SfAQ2TQ2Uf7Q2VO2O1Q7<Q10Q2MQ7VO3O3O2O1fZfAQ2<Q2MQ11Q7AQ10Q2MQ7VO3Q22O4f8Q1OQ11Q1PQ1OQ11Q1PQ2Zf8Q1SQ1UO1O2S7_Q2ZQ1QQ2\Q1YQ1ZQ1[fZO1O2S7`O2Q1SQ1UO1O2S7aO2Q7_Q7an0100000020000S7bQ22O2Q22Q7bn0100000020001fWO9n0100000020001n0100000020001O7i2W5Heqb0pB112Wf1Q1>Q1OQ1sQ2EQ2FQ1zQ1{fXfGO2O1O1f5f3O3O1S7cQ6PO3Q6xQ16Q11Q1Cp,2R2p,2RRQ2IQ2JO1Q11Q6zQ16Q11p,1OQ6{p,4pupdp,2R1p,4pupdQ7TQ2IQ2JO1f0O3S7dfVO8S7epB012VQ11fUpB0000Q11fRQ7dO1Q1AQ16Q11Q1Cp,2R2p,2RRQ7efUO7ei2X2a1pB012XO9Q1AQ16Q11Q1Cp,2R2p,2RRQ6zQ16Q11p,1OQ6{p,4pupdp,2R1p,4pupdfIQ2@Q22f6Q2AQ2BO4f4O3S7fQ2?Q16Q11p,2R1Q2IQ2JO1Q11fVpB0000O5O8Q2?Q16Q11p,2R2Q2IQ2JO1Q11fUpB0000O5O7epB012WQ1>Q1OQ7cg02FHS7gO3Q2Kf4O1Q1OQ5sQ1>Q1OQ2Kf5O1f0O3Q1OQ1>Q1OQ2Kf7O1f0O3Q1AQ16Q11Q1Cp,2R2p,2RRQ6zQ16Q11p,1OQ6{p,4pupdp,2R1p,4pupdfMQ2@Q22f:Q2AQ2BO4f8O3Q1OQ2Df1Q1Lp,2R1fDQ1zQ1{f]fLO2O1S7hQ10f\f0Q2LQ1IO1O2pB012GfYO5Q1BQ10Q2MQ2DQ2NQ2Of8f:Q7hO4S7iQ1Jp,2R1Q1GQ2QQ2RQ2SfFQ2TQ2Uf<Q2VO2O1f1O3O2f_fFQ2Yf=Q1OQ11Q1PQ1OQ11Q1PQ2Zf=Q1SQ1UO1O2S7jQ2ZQ1QQ2\Q1YQ1ZQ1[f_O1O2O2Q1SQ1UO1O2S7kO2Q7jQ7kn0100000020000S7lQ22O2Q22Q7ln0100000020001f]O9n200112400012112G12In0100000020001O8Q1OQ17f1Q1Lp,2R2fDQ1?Q7hO1Q10f[f0Q2LQ1IO1O2pB012GS7mfXO5Q1Jp,2R2Q1HQ1?Q2QQ2RQ2SfDQ2TQ2Uf:Q2VO2O1Q7<Q10Q2MQ7iO3O3O2O1f]fDQ2<Q2MQ11Q7AQ10Q2MQ7iO3Q22O4f;Q1OQ11Q1PQ1OQ11Q1PQ2Zf;Q1SQ1UO1O2S7nQ2ZQ1QQ2\Q1YQ1ZQ1[f]O1O2S7oO2Q1SQ1UO1O2S7pO2Q7nQ7pn0100000020000S7qQ22O2Q22Q7qn0100000020001fZO9n0100000020001O7i2Y5Heqb1pB112Yf1Q1>Q1OQ2Kf6O1Q6PO3fNfCQ7mQ10fZf0Q2LQ1IO1O2pB012GS7rfXfWp,1OQ10Q10Q1@Q1EQ10Q1?f2O1Q10Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f4f_f3Q2LQ1IO1O2O6f^f0Q2LQ1IO1O2O7pB0125fYf3f2Q1?f2O1Q2LQ1IO1Q5GQ10Q1?f2O1O2S7sO5Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f3f^f2Q2LQ1IO1O2O6f]Q1?f2O1Q2LQ1IO1O2O7ef1f0O6pB0000pB0125pB0126pB0127Q1Kp,1Op,4pansp,4pupdp,2R1p,2R2p,2RRQ7mQ7rO8S7teQ7tefTp,4pupdfLQ2@Q22f9Q2AQ2BO4f7O3S7uQ1zQ1{f\fKO2O1S7vQ1?Q7vO1S7wQ5GQ10Q7wO2O;Q1AQ16Q11Q1Cp,2R2p,2RRQ6zQ16Q11p,1OQ6{p,4pupdp,2R1Q7uQ1Lp,2R1fCQ7vQ7mfXO5O8Q1Lp,2R2fCQ7wQ7rfWO5O7epB012YQ1>Q1OQ2Kf6O1Q7gO3Q2NQ2Of7f9Q7vO4S7xQ7;Q5GQ7;f0O2Q1>Q7;Q7if0O3Q1BQ10Q2MQ1>Q7;Q2NQ2Of:f<Q1zQ1{f_fNO2O1O4f0O3Q1AQ16Q11Q1Cp,2R2p,2RRQ6zQ16Q11p,1OQ6{p,4pupdp,2R1p,4pupdfPQ2@Q22f=Q2AQ2BO4f;O3Q1BQ10Q2MQ2Df1Q1Jp,2R1Q1GQ2QQ2RQ2SfIQ2TQ2Uf?Q2VO2O1f1O3O2fbfIQ2Yf@Q1OQ11Q1PQ1OQ11Q1PQ2Zf@Q1SQ1UO1O2S7yQ2ZQ1QQ2\Q1YQ1ZQ1[fbO1O2O2Q1SQ1UO1O2S7zO2Q7yQ7zn0100000020000S7{Q22O2Q22Q7{n0100000020001f`O9n200112400012112G12IO8Q1Jp,2R2Q1HQ1?Q2QQ2RQ2SfGQ2TQ2Uf=Q2VO2O1Q7<Q10Q2Mf1O3O3O2O1f`fGQ2<Q2MQ11Q7AQ10Q2Mf1O3Q22O4f>Q1OQ11Q1PQ1OQ11Q1PQ2Zf>Q1SQ1UO1O2S7|Q2ZQ1QQ2\Q1YQ1ZQ1[f`O1O2O2Q1SQ1UO1O2S7}O2Q7|Q7}n0100000020000S7~Q22O2Q22Q7~n0100000020001f]O9O7i2Z5Heqp0pB112Zf1Q10Q2MQ1>Q7;Q2NQ2Of=f?Q1zQ1{fbfQO2O1O4Q2<Q10Q2Mf1f0O4O3fVfcfJQ2<Q2MQ11f1Q22O4S80fAQ1OQ11Q1PQ1OQ11Q1PQ2ZfAQ1SQ1UO1O2S81Q2ZQ1QQ2\Q1YQ1ZQ1[fcO1O2O2Q1SQ1UO1O2S82O2Q81Q82n0100000020000S83Q22O2Q22Q83n0100000020001S84faf`f\p,4pupdfSQ2@Q22f@Q2AQ2BO4f>O3S85Q2QQ2RQ2SfJQ2TQ2Uf@Q2VO2O1S86f2O3O2S87Q1?Q87O1S88Q5GQ10Q88O2O<Q1AQ16Q11Q1Cp,2R2p,2RRQ6zQ16Q11p,1OQ6{p,4pupdp,2R1Q85Q1Jp,2R1Q1GQ87fcfJQ80fAQ84faO9O8Q1Jp,2R2Q1HQ1?Q2QQ2RQ2SfJQ86Q7<Q10Q2MQ2<Q10Q2Mf2f1O4S89O3O3O2O1fcfJQ2<Q2MQ11Q7AQ10Q2MQ89O3Q22O4fAQ84f`O9O7epB012Zi2[1npB012[pB012Cf1f0O2n200112B01012112C12[f0O1pB212ZpB212BQ1AQ16Q11Q1Cp,2R2p,2RRQ6zQ16Q11p,1OQ6{p,4pupdp,2R1Q7uQ1BQ10Q2MQ2DQ7xQ1Jp,2R1Q1GQ2QQ2RQ2SfEQ2TQ2Uf;Q2VO2O1f1O3O2f^fEQ2Yf<Q1OQ11Q1PQ1OQ11Q1PQ2Zf<Q1SQ1UO1O2S8:Q2ZQ1QQ2\Q1YQ1ZQ1[f^O1O2O2Q1SQ1UO1O2S8;O2Q8:Q8;n0100000020000S8<Q22O2Q22Q8<n0100000020001f\O9n200112400012112G12IO8Q1Jp,2R2Q1HQ1?Q2QQ2RQ2SfCQ7WQ7<Q10Q2MQ7xO3O3O2O1f\fCQ2<Q2MQ11Q7AQ10Q2MQ7xO3Q22O4f:Q7\fYO9O7epB012Yn0112Q01020101f0O1pB212YpB212QQ1AQ16Q11Q1Cp,2R2p,2RRQ6zQ16Q11p,1OQ6{p,4pupdp,2R1Q7fQ1OQ2DQ2Kf4O1Q1Lp,2R1f@Q7SQ7^fUO5Q1BQ10Q2MQ2DQ2NQ2Of4f6Q7SO4S8=Q1Jp,2R1Q1GQ2QQ2RQ2SfBQ2TQ2Uf8Q2VO2O1f1O3O2f[fBQ2Yf9Q1OQ11Q1PQ1OQ11Q1PQ2Zf9Q1SQ1UO1O2S8>Q2ZQ1QQ2\Q1YQ1ZQ1[f[O1O2S8?O2Q1SQ1UO1O2S8@O2Q8>Q8@n0100000020000S8AQ22O2Q22Q8An0100000020001fYO9n200112400012112G12In0100000020001O8Q1OQ17Q2Kf4O1Q1Lp,2R2f@Q1?Q7SO1Q10fWf0Q2LQ1IO1O2pB012GfTO5Q1Jp,2R2Q1HQ1?Q2QQ2RQ2Sf@Q7HQ7<Q10Q2MQ8=O3O3O2O1fYf@Q2<Q2MQ11Q7AQ10Q2MQ8=O3Q22O4f7Q7MfVO9n0100000020001O7epB012Wn0112Q01020101f0O1pB212WpB212QQ1AQ16Q11Q1Cp,2R2p,2RRf0Q1OQ17Q7RQ2?Q16Q11p,2R2Q2IQ2JO1Q11fRpB0000O5Q1OQ17Q2Kf1O1Q1Lp,2R2f=Q1?Q7=O1S8BQ6~fQO5Q1Jp,2R2Q1HQ7QfVf=Q2<Q2MQ11Q7BQ22O4f4Q6ifSO9n0100000020001n0100000020001O7eQ2QQ2RQ7OO2g00oEQ2RQ7NO2O6Q2Sf=Q2WQ7@O3g02FhS8Cf=Q2WQ7?O3O6Q2NQ2Of1f3Q8BO4g02HMQ2Of1f3Q7=O4O6i2\6FULL__pB212\Q1AQ16Q11Q1Cp,2R2p,2RRQ77Q79O7ei2]2a0pB012]O9Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1fDQ2?Q16Q11p,2R1Q6yQ11Q76pB012JO5O6Q2?Q16Q11p,2R2Q6yQ7:O5O7epB012Ui2^2z0pB012^pB012Pf1f0O2n200112B01012112P12Pf0O1pB212UpB212BQ1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f=Q1BQ11Q11Q12p,2R1O1Q6XQ2?Q16Q11p,2R1Q2CQ11Q1OQ2DQ1sQ2EQ2FQ6ZO1f1f0O3O1S8DQ2?Q16Q11p,2R1Q2IQ2JO1Q11fMpB0000O5Q1OQ2DQ2Kf0O1Q1Lp,2R1f7Q6ZQ6@fLO5Q1BQ10Q2MQ2DQ2NQ2Of0f1Q6ZO4Q1Jp,2R1Q1GQ2QQ2RQ2Sf9Q2Wf1O3O2S8EfRf9Q2Yf4Q1OQ11Q1PQ1OQ11Q1PQ2[Q2ZQ1QQ2\Q1YQ1ZQ1[fRO1O2S8FO2Q1SQ1UO1O2S8GO2Q2[Q8Gn0100000020000S8HQ22O2Q22Q8Hn0100000020001S8IfPO9n200112400012112G12In0100000020001n0100000020001pB012JO5n200112400012112A12KO6Q1BQ11Q11Q12p,2R2O1Q6XQ2?Q16Q11p,2R2Q2CQ11Q1OQ17Q8DQ2?Q16Q11p,2R2Q2IQ2JO1Q11fLpB0000O5Q1OQ17Q2Kf0O1Q1Lp,2R2f7Q1?Q6ZO1S8JQ6NfKO5Q1BQ10Q2MQ17Q2NQ2Of0f1Q8JO4Q1Jp,2R2Q1HQ8EfRf9Q2Yf4Q8IfOO9n200112400012112G12In0100000020001n0100000020001pB012JO5n200112400012112A12KO7epB012TQ1>Q1OQ6OQ7gO3fGQ5iQ5hQ10Q11Q1OQ12p,2R1O1Q2eQ1Lp,2R1f6f1Q6NfKO5Q1NQ1IQ12p,2R1O1Q2hf1Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q1PfOQ1aO2Q1bfOQ1cf>fOO2S8KO2Q1eQ1gQ1hQ1gQ1iQ1jfOQ1kO2O1Q8KO3Q5XO3n0100000020000S8LQ1SQ1UO1O2Q1nQ1XQ1YQ5XQ8LO2Q1ZO2Q1WO2O2Q1VQ8Ln0100000020001Q5XO2O2Q2:O2O1O2S8MQ1Jp,2R1Q1GQ2Sf7Q2TQ22O1Q2mf2f0f1Q6FQ6CQ6EO6O3fPf7Q2wQ6EQ2ZQ6EQ1SQ1UO1O2S8NfNO9Q2?Q16Q11p,2R1Q2IQ2yO1Q11fLpB0000O5n10112400021112L00n0100000020001pB012MpB012NS8OQ10Q11Q1OQ12p,2R2O1Q2eQ1Lp,2R2f6f1Q10fMf0Q2LQ1IO1O2pB012GfJO5Q1NQ1IQ12p,2R2O1Q8MQ1Jp,2R2Q1HQ2Sf7Q2TQ22O1f2O3fPf7Q2wQ6EQ8NfMO9Q2?Q16Q11p,2R2Q2IQ2yO1Q11fKpB0000O5n10112400021112L00n0100000020001pB012MpB012NS8PfIfHp,1OQ10Q10Q11Q35Q1EQ10Q1?f3O1Q10Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f5Q1OQ12p,2R1O1Q1Pf2Q22O2S8QQ1Lp,2R1f:f4Q6kfOO5Q1NQ1IQ12p,2R1O1Q2hf4Q2bQ2ZQ1XQ1ZQ1YQ6qQ6:O2O2Q2:O2O1S8RO2S8SQ1Jp,2R1Q1GQ2Sf;Q2TQ22O1Q2mf5f0f3Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q1PfTQ1aO2Q1bfTQ1cfCfTO2S8TO2Q1eQ1gQ1hQ1gQ1iQ1jfTQ1kO2O1Q8TO3Q1YQ1ZQ1[fTO1O2S8UO3n0100000020000S8VQ1SQ1UO1O2Q1nQ1XQ1YQ8UQ8VO2Q1ZO2Q1WO2O2Q1VQ8Vn0100000020001S8WQ8UO2O2Q2:O2O1S8XQ8UQ8WO6O3fTf;Q2vf5f0f3O3Q8WQ2ZQ8WQ1SQ1UO1O2S8YfRO9Q2?Q16Q11p,2R1Q2IQ2yO1Q11fPpB0000O5n10112400021112L00n0100000020001O6Q1OQ12p,2R2O1Q8QQ1Lp,2R2f:f0Q10fQf0Q2LQ1IO1O2pB012GS8ZfNO5Q1NQ1IQ12p,2R2O1Q2hf0Q8RO2Q1Jp,2R2Q1HQ2Sf;Q2TQ22O1f1O3fTf;Q2vf1f0f3O3Q8WQ8YfQO9Q2?Q16Q11p,2R2Q2IQ2yO1Q11fOpB0000O5S8[n10112400021112L00n0100000020001O7pB0125Q1Dp,1Op,4pansp,4pupdp,2R1f4Q1OQ12p,2R1O1Q1Pf1Q22O2S8\Q1Lp,2R1f9f3Q8ZfNO5Q1NQ1IQ12p,2R1O1Q2hf3Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q1PfRQ1aO2Q1bfRQ1cfAfRO2S8]O2Q1eQ1gQ1hQ1gQ1iQ1jfRQ1kO2O1Q8]O3Q8FO3n0100000020000S8^Q1SQ1UO1O2Q1nQ1XQ1YQ8FQ8^O2Q1ZO2Q1WO2O2Q1VQ8^n0100000020001Q8FO2O2Q2:O2O1S8_O2Q1Jp,2R1Q1GQ2Sf:Q2TQ22O1Q2mf4f0f2Q8RQ6:Q6qO6O3fSf:Q2vf4f0f2O3Q6qQ2ZQ6qQ1SQ1UO1O2S8`fQO9Q2?Q16Q11p,2R1Q2IQ2yO1Q11fOpB0000O5n10112400021112L00n0100000020001O6S8aQ4SQ1EQ18Q8SQ18Q1AQ16Q11Q1Cp,2R2p,2RRf1Q1OQ12p,2R2O1Q1Pf3Q22O2S8bQ1Lp,2R2f;Q1?f5O1Q6kfOO5S8cQ1NQ1IQ12p,2R2O1f0Q1Jp,2R2Q1HQ2Sf<Q2TQ22O1Q1?f6O1O3fUf<Q2vQ1?f6O1f0f4O3S8dQ1OQ11Q1]Q1^Q1OQ11Q1PfUQ1aO2Q1bfUQ1cfDfUO2S8eO2Q1eQ1gQ1hQ1gQ1iQ1jfUQ1kO2O1Q8eO3Q1YQ1ZQ1[fUO1O2S8fO3n0100000020000S8gQ1SQ1UO1O2Q1nQ1XQ1YQ8fQ8gO2Q1ZO2Q1WO2O2Q1VQ8gn0100000020001S8hQ2ZQ8hQ1SQ1UO1O2S8ifRO9Q2?Q16Q11p,2R2Q2IQ2yO1Q11fPpB0000O5S8jn10112400021112L00n0100000020001O7pB0127Q1EQ10Q1?Q2Sf:Q2TQ22O1f4O3O1Q10Q1AQ16Q11Q1Cp,2R2p,2RRf1Q1OQ12p,2R2O1Q8bQ8cQ1NQ1IQ12p,2R2O1Q2hf5Q8XO2Q1Jp,2R2Q1Hf1fUf<Q8dQ8hQ8ifRO9Q8jn10112400021112L00n0100000020001O7pB012CQ8QQ1OQ5sQ1>Q1OQ8bf0O3Q1OQ1>Q1OQ1Pf5Q22O2f0O3Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f9Q1OQ12p,2R1O1f1Q1Lp,2R1f>f8Q10fVf0Q2LQ1IO1O2pB012GfSO5Q1NQ1IQ12p,2R1O1Q2hf8Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q1PfWQ1aO2Q1bfWQ1cfFfWO2S8kO2Q1eQ1gQ1hQ1gQ1iQ1jfWQ1kO2O1Q8kO3Q72O3n0100000020000S8lQ1SQ1UO1O2Q1nQ1XQ1YQ72Q8lO2Q1ZO2Q1WO2O2Q1VQ8ln0100000020001S8mQ72O2O2Q2:O2O1S8nO2S8oQ1Jp,2R1Q1GQ2Sf?Q2TQ22O1Q2mf9f0f7Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q1PfXQ1aO2Q1bfXQ1cfGfXO2S8pO2Q1eQ1gQ1hQ1gQ1iQ1jfXQ1kO2O1Q8pO3Q1YQ1ZQ1[fXO1O2S8qO3n0100000020000S8rQ1SQ1UO1O2Q1nQ1XQ1YQ8qQ8rO2Q1ZO2Q1WO2O2Q1VQ8rn0100000020001S8sQ8qO2O2Q2:O2O1S8tQ8qQ8sO6O3fXf?Q2vf9f0f7O3Q8sQ2ZQ8sQ1SQ1UO1O2S8ufVO9Q2?Q16Q11p,2R1Q2IQ2yO1Q11fTpB0000O5n10112400021112L00n0100000020001O6Q1OQ12p,2R2O1f1Q1Lp,2R2f>Q1?f8O1Q7FfRO5Q1NQ1IQ12p,2R2O1Q8oQ1Jp,2R2Q1HQ1?Q2Sf?Q2TQ22O1f9O3O1fXf?Q2vQ1?f9O1f0f7O3Q8sQ8ufUO9Q2?Q16Q11p,2R2Q2IQ2yO1Q11fSpB0000O5n10112400021112L00n0100000020001O7pB112Wf1Q1>Q1OQ1Pf4Q22O2S8vQ6PO3fHf=Q7FQ6~fRfQp,1OQ10Q10Q1@Q1EQ10Q1?f2O1Q10Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f4fYf3Q2LQ1IO1O2O6Q7]O7pB0125fSf3f2Q1?f2O1Q2LQ1IO1Q7sO5Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f3fXf2Q2LQ1IO1O2O6fWQ1?f2O1Q2LQ1IO1O2O7ef1f0O6pB0000pB0125pB0126pB0127Q1Kp,1Op,4pansp,4pupdp,2R1p,2R2p,2RRQ7FQ6~O8S8weQ8wefNf8f7Q1?f7O1Q5GQ10Q1?f7O1O2S8xO;Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f8Q1Lp,2R1f=f7Q7FfRO5O6Q1Lp,2R2f=Q1?f7O1Q6~fQO5O7epB012WQ1>Q1OQ8vQ7gO3Q2hf7Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q1PfVQ1aO2Q1bfVQ1cfEfVO2S8yO2Q1eQ1gQ1hQ1gQ1iQ1jfVQ1kO2O1Q8yO3Q6fO3n0100000020000S8zQ1SQ1UO1O2Q1nQ1XQ1YQ6fQ8zO2Q1ZO2Q1WO2O2Q1VQ8zn0100000020001Q6fO2O2Q2:O2O1O2S8{Q18Q5HQ1>Q18Q8of0O3Q1NQ1IQ1>Q18Q2hf:Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q1PfYQ1aO2Q1bfYQ1cfHfYO2S8|O2Q1eQ1gQ1hQ1gQ1iQ1jfYQ1kO2O1Q8|O3Q7JO3n0100000020000S8}Q1SQ1UO1O2Q1nQ1XQ1YQ7JQ8}O2Q1ZO2Q1WO2O2Q1VQ8}n0100000020001Q7JO2O2Q2:O2O1O2f0O3Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f<Q1NQ1IQ12p,2R1O1f1Q1Jp,2R1Q1GQ2SfBQ2TQ22O1Q2mf<f0f:Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q1Pf[Q1aO2Q1bf[Q1cfJf[O2S8~O2Q1eQ1gQ1hQ1gQ1iQ1jf[Q1kO2O1Q8~O3Q8?O3n0100000020000S90Q1SQ1UO1O2Q1nQ1XQ1YQ8?Q90O2Q1ZO2Q1WO2O2Q1VQ90n0100000020001S91Q8?O2O2Q2:O2O1S92Q8?Q91O6O3f[fBQ2vf<f0f:O3Q91Q2ZQ91Q1SQ1UO1O2S93fYO9Q2?Q16Q11p,2R1Q2IQ2yO1Q11fWpB0000O5n10112400021112L00O6Q1NQ1IQ12p,2R2O1f1Q1Jp,2R2Q1HQ1?Q2SfBQ2TQ22O1f<O3O1S94f[fBQ2vQ1?f<O1f0f:O3Q91Q93fXO9Q2?Q16Q11p,2R2Q2IQ2yO1Q11fVpB0000O5n10112400021112L00O7i2_5Heqo2pB112_f1Q1IQ1>Q18Q2hf;Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q1PfZQ1aO2Q1bfZQ1cfIfZO2S95O2Q1eQ1gQ1hQ1gQ1iQ1jfZQ1kO2O1Q95O3Q7`O3n0100000020000S96Q1SQ1UO1O2Q1nQ1XQ1YQ7`Q96O2Q1ZO2Q1WO2O2Q1VQ96n0100000020001Q7`O2O2Q2:O2O1O2Q5rO3Q1Dp,1Op,4pansp,4pupdp,2R1f=Q1Jp,2R1Q1GQ2SfBQ2TQ22O1Q2mf<f1f:Q92Q8?Q91O6O3f[fBQ2vf<f1f:O3Q91Q93fYO9O6S97Q4SQ1EQ1IQ2vf=f2f;O3S98Q1IQ1AQ16Q11Q1Cp,2R2p,2RRf1Q1Jp,2R2Q1HQ1?Q2SfDQ2TQ22O1f>O3O1f]fDf0Q1OQ11Q1]Q1^Q1OQ11Q1Pf]Q1aO2Q1bf]Q1cfLf]O2S99O2Q1eQ1gQ1hQ1gQ1iQ1jf]Q1kO2O1Q99O3Q7oO3n0100000020000S9:Q1SQ1UO1O2Q1nQ1XQ1YQ7oQ9:O2Q1ZO2Q1WO2O2Q1VQ9:n0100000020001S9;Q2ZQ9;Q1SQ1UO1O2fZO9O7pB012VfOf\fCQ98Q1OQ11Q1]Q1^Q1OQ11Q1Pf\Q1aO2Q1bf\Q1cfKf\O2S9<O2Q1eQ1gQ1hQ1gQ1iQ1jf\Q1kO2O1Q9<O3Q7YO3n0100000020000S9=Q1SQ1UO1O2Q1nQ1XQ1YQ7YQ9=O2Q1ZO2Q1WO2O2Q1VQ9=n0100000020001S9>Q2ZQ9>Q1SQ1UO1O2S9?fZfYfUf>Q2SfCQ2TQ22O1Q2mf=f2f;Q2bQ2ZQ1XQ1ZQ1YQ9>Q7YO2O2Q2:O2O1S9@Q7YQ9>O6S9AO3S9BQ1?Q2SfCQ2TQ22O1f=O3O1S9Cg02J4S9DQ10Q2SfCQ2TQ22O1Q1?f=O1O3S9EQ10Q1>Q10f0Q1?Q2SfDQ2TQ22O1Q2mf>f3f<Q2bQ2ZQ1XQ1ZQ1YQ9;Q7oO2O2Q2:O2O1Q7oQ9;O6O3O1O3pB012CQ9DQ10Q2SfCQ2TQ22O1Q1?Q9AO1S9FO3Q10Q1>Q10Q2SfDQ2TQ22O1Q1?f>O1O3S9Gf0O3pB012CQ1EQ10Q1?f=O1Q10Q1>Q10Q9GQ2SfDQ2TQ22O1f0O3O3pB012CQ5GQ10Q9EO2Q9Fg02JPf=f2f;Q9@Q7YQ9>O6O6Q1?Q9BO1Q8CfCQ2TQ22O1Q9AO3O6Q9CQ8CfCQ2TQ22O1f=O3O6O<Q1AQ16Q11Q1Cp,2R2p,2RRf0Q1Jp,2R2Q1HQ9Cf\fCQ98Q9>Q9?fYO9O7eQ2vQ1?f=O1f2f;O3g02L8f=f2f;O3O6pB212\Q1AQ16Q11Q1Cp,2R2p,2RRQ97Q1Jp,2R2Q1HQ94f[fBQ2vQ1?f<O1f1f:O3Q91Q93fXO9O7epB012_pB012]f0O1Q1>Q18Q2hf9Q8tO2Q2LQ1IO1O3Q6xQ16Q11Q1Cp,2R2p,2RRQ2IQ2yO1Q11Q6zQ16Q11p,1OQ6{p,4pupdp,2R1p,4pupdf<Q2IQ2yO1f0O3S9HfVO8S9IpB012VQ11fUpB0000Q11fRQ9HO1Q1AQ16Q11Q1Cp,2R2p,2RRQ9IfUO7epB012]O9Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f;Q2?Q16Q11p,2R1Q2IQ2yO1Q11fVpB0000O5O6Q2?Q16Q11p,2R2Q2IQ2yO1Q11fUpB0000O5O7epB012_n10112701021112V01f0O1pB212_i2`2o2pB212`Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f8Q1NQ1IQ12p,2R1O1Q8{Q1Jp,2R1Q1GQ2Sf>Q2TQ22O1Q2mf8f0f6Q8nQ72Q8mO6O3fWf>Q2vf8f0f6O3Q8mQ2ZQ8mQ1SQ1UO1O2S9JfUO9Q2?Q16Q11p,2R1Q2IQ2yO1Q11fSpB0000O5n10112400021112L00O6Q1NQ1IQ12p,2R2O1Q8{Q1Jp,2R2Q1HQ1?Q2Sf>Q2TQ22O1f8O3O1fWf>Q2vQ1?f8O1f0f6O3Q8mQ9JfTO9Q2?Q16Q11p,2R2Q2IQ2yO1Q11fRpB0000O5n10112400021112L00O7epB012Wn0112Q01020101f0O1pB212WpB212QQ1AQ16Q11Q1Cp,2R2p,2RRf0Q1OQ12p,2R2O1Q8QQ1Lp,2R2f:Q1?f4O1Q8ZfNO5Q1NQ1IQ12p,2R2O1Q8SQ1Jp,2R2Q1HQ1?Q2Sf;Q2TQ22O1f5O3O1fTf;Q2vQ1?f5O1f0f3O3Q8WQ8YfQO9Q8[n10112400021112L00n0100000020001O7eQ2Sf:Q2TQ22O1Q1?f4O1O3S9KQ8Cf:Q2TQ22O1f4O3O6Q2hQ1?f4O1Q8RO2g02M\f4Q8RO2O6pB212\Q1AQ16Q11Q1Cp,2R2p,2RRQ8aQ1OQ12p,2R2O1Q8\Q1Lp,2R2f9Q1?f3O1Q68fMO5Q1NQ1IQ12p,2R2O1Q2hQ1?f3O1Q8_O2Q1Jp,2R2Q1HQ9KfSf:Q2vQ1?f4O1f0f2O3Q6qQ8`fPO9Q2?Q16Q11p,2R2Q2IQ2yO1Q11fNpB0000O5n10112400021112L00n0100000020001O7ef2f0O6pB0000pB0124pB0125pB0126pB0127Q1;p,1Op,4pansp,4pupdQ11p,2R1p,2R2p,2RRQ8OQ8PO9S9LeQ9LefEf=f<Q1?f<O1Q5GQ10Q1?f<O1O2O<Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f=fOf<Q5iQ5hQ8OfIO5O6fNQ1?f<O1Q5iQ5hQ8PfHO5O7epB012Tn0112Q01020101f0O1pB212TpB212QQ1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f:Q1OQ12p,2R1O1Q5JQ1BQ11Q11Q12p,2R1O1Q5RQ2?Q16Q11p,2R1Q2CQ11Q1OQ2DQ5TQ5UQ1OQ2DQ2Kf0O1Q1Lp,2R1f4Q5SQ5VfIO5Q1BQ10Q2MQ2DQ5WQ1Jp,2R1Q1GQ2QQ2RQ2Sf6Q2Wf1O3O2S9MfOf6Q2Yf4Q5[fMO9n200112400012112G12In0100000020001n0100000020001pB012JO5n200112400012112A12KfLf9Q5]Q5\Q10Q11Q1OQ12p,2R1O1Q2eQ1Lp,2R1f3f1Q5^fHO5Q1NQ1IQ12p,2R1O1Q5bQ1Jp,2R1Q1GQ2Sf4Q2TQ22O1Q5jO3fMf4Q2wQ5gQ5kfKO9Q5ln10112400021112L00n0100000020001pB012MpB012NfFO5n0100000020101O6Q1OQ12p,2R2O1Q5JQ1BQ11Q11Q12p,2R2O1Q5RQ2?Q16Q11p,2R2Q2CQ11Q1OQ17Q5TQ5mQ1OQ17Q2Kf0O1Q1Lp,2R2f4Q5nQ5^fHO5Q1BQ10Q2MQ17Q5oQ1Jp,2R2Q1HQ9MfOf6Q2Yf4Q5[fLO9n200112400012112G12In0100000020001n0100000020001pB012JO5n200112400012112A12KfKQ1?f9O1Q5]Q5\Q10Q11Q1OQ12p,2R2O1Q2eQ1Lp,2R2f3f1Q5pfGO5Q1NQ1IQ12p,2R2O1Q5bQ1Jp,2R2Q1HQ2Sf4Q2TQ22O1f2O3fMf4Q2wQ5gQ5kfJO9Q5qn10112400021112L00n0100000020001pB012MpB012NfEO5n0100000020101O7epB012SpB012Vf0O1Q1>Q18f4Q2LQ1IO1O3fAf8f7Q1?f7O1Q2LQ1IO1Q8xO5Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f8fFf7Q2LQ1IO1O2O6fEQ1?f7O1Q2LQ1IO1O2O7epB012Sn10112701021112V00f0O1pB212Si2a2o1pB212aQ1AQ16Q11Q1Cp,2R2p,2RRf0Q1NQ1IQ12p,2R2O1f2Q1OQ12p,2R2O1Q3>Q1BQ11Q11Q12p,2R2O1Q3MQ2?Q16Q11p,2R2Q2CQ11Q1OQ17Q3OQ3rQ1OQ17Q2Kf0O1Q1Lp,2R2f3Q1?Q3NO1S9NQ3WfDO5Q1BQ10Q2MQ17Q2NQ2Of0f1Q9NO4Q3sn200112400012112G12In0100000020001n0100000020001pB012JO5n200112400012112A12KfGQ1?f5O1Q3VQ3UQ10Q11Q1OQ12p,2R2O1Q2eQ3vQ1NQ1IQ12p,2R2O1Q3_Q1Jp,2R2Q1HQ31fIf3Q2wQ3eQ3gfFO9Q3|n10112400021112L00n0100000020001pB012MpB012NfAO5n0100000020101fBQ1?f4O1Q2LQ1IO1O2n10112O00021112C00O7eQ2FQ59O1g02O?Q46O1O6Q1cQ59Q47O2g02PgS9OQ46Q47O2O6Q1zQ54O1g02RIQ45O1O6Q1{fEQ1?f4O1O2S9Pg02SnfEf4O2O6Q1tfEQ1?f4O1O2S9Qg02UYfEf4O2O6Q1cQ1?f4O1fEO2S9RQ9Of4fEO2O6pB212\Q1AQ16Q11Q1Cp,2R2p,2RRQ4RQ1NQ1IQ12p,2R2O1f1Q1OQ12p,2R2O1Q1PQ1WQ1XQ1YQ2rQ1OQ11Q1]Q1^Q1OQ11Q2nQ1bfEQ9RO2Q1eQ1gQ1hQ1gQ2qQ9RO3Q2rO3n0100000020000S9SQ1SQ1UO1O2Q1nQ1XQ1YQ2rQ9SO2Q1ZO2Q1WO2O2Q1VQ9Sn0100000020001S9TO2S9UQ1ZO2O2Q1BQ11Q11Q12p,2R2O1Q1OQ1rQ1]Q1sQ9QO1S9VQ1nQ1OQ11Q1]Q1PQ1OQ11Q44Q1XQ9RQ1cQ1zQ9PO1Q47O2O2Q9Rn0100000020000S9WQ1YQ1}Q9TO2O2Q9VO2Q1OQ11Q1]Q4:Q1PQ1~Q9UO2S9XO2Q1VQ1OQ11Q1]Q4<Q1PQ21Q9UO2O2Q1kQ1OQ11Q1]Q4=Q9XO2Q1kQ1OQ11Q1]Q4=Q1PQ24Q9UO2O2Q25Q9Tn0100000020001n0100000020001n0100000020001n0100000020001Q9Tn0100000020101S9YQ27O2O2Q1OQ1rQ28Q4@Q1]Q4AQ1PQ9WQ1YQ1VQ9YO2O2O2O2Q4BQ2<Q11Q11Q9YQ29Q1XQ1YQ2rQ9YO2Q1ZO2O1O4S9Zn0100000020001Q9Zn0100000020101Q2?Q16Q11p,2R2Q2CQ11Q1OQ17Q1sQ2EQ2FQ1zQ1{fHQ1?f7O1O2O1S9[O1f1f0O3O1Q2?Q16Q11p,2R2Q2IQ2JO1Q11fDpB0000O5Q1OQ17Q2Kf0O1Q1Lp,2R2f3Q9[Q3ufCO5Q1BQ10Q2MQ17Q2NQ2Of0f1Q9[O4Q1Jp,2R2Q1HQ2XfJf5Q2Yf4Q4HfGO9n200112400012112G12In0100000020001n0100000020001pB012JO5n200112400012112A12KfFQ1?f4O1Q2bQ2ZQ1XQ1ZQ1YQ9TQ2rO2O2Q2:O2S9\O1Q9\Q10Q11Q1OQ12p,2R2O1Q2eQ1Lp,2R2f2f1Q10fEf0Q2LQ1IO1O2pB012GfBO5Q1NQ1IQ12p,2R2O1Q2hf1Q2bQ2ZQ1XQ1ZQ1YQ1OQ11Q1]Q1^Q1OQ11Q4JQ1bfGQ1cQ1?f6O1fGO2S9]O2Q1eQ1gQ1hQ1gQ4MQ9]O3Q2]O3n0100000020000S9^Q1SQ1UO1O2Q1nQ1XQ1YQ2]Q9^O2Q1ZO2Q1WO2O2Q1VQ9^n0100000020001Q2]O2O2Q2:O2O1O2Q1Jp,2R2Q1HQ31fHf3Q2wQ1OQ11Q1]Q1^Q1OQ11Q3XQ1bfHQ1cQ1?f7O1fHO2S9_O2Q1eQ1gQ1hQ1gQ3ZQ9_O3Q3[O3n0100000020000S9`Q1SQ1UO1O2Q1nQ1XQ1YQ3[Q9`O2Q1ZO2Q1WO2O2Q1VQ9`n0100000020001S9aQ2ZQ9aQ1SQ1UO1O2fEO9Q2?Q16Q11p,2R2Q2IQ2yO1Q11fCpB0000O5n10112400021112L00n0100000020001pB012MpB012Nf@O5n0100000020101fAQ1?f3O1Q2LQ1IO1O2n10112O00021112C00O7ef2f0O6pB0000pB0124pB0125pB0126pB0127Q1;p,1Op,4pansp,4pupdQ18p,2R1p,2R2p,2RRQ2|Q34O9S9beQ9bef7f6f5Q1?f5O1Q5GQ10Q1?f5O1O2O:Q1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f6Q1Mp,2R1f5Q2|f;O4O6Q1Mp,2R2Q1?f5O1Q34f:O4O7eQ1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f6Q1Mp,2R1f5Q10Q18Q1NQ1IQ12p,2R1O1f0Q1OQ12p,2R1O1Q1qQ2afDf2Q2dQ2cQ10Q11Q1OQ12p,2R1O1Q2eQ2gQ1NQ1IQ12p,2R1O1Q2lQ1Jp,2R1Q1GQ2Sf3Q2TQ22O1g02WAS9cQ1Gf2f0f1Q2uQ2rQ2tO7O3fEf3Q2wQ2tQ2xfCO9Q2zn10112400021112L00n0100000020001pB012MpB012Nf>O5n0100000020101Q2{n10112O00021112C00pB012OpB0126f;O4O6Q1Mp,2R2Q1?f5O1Q10Q18Q1NQ1IQ12p,2R2O1f0Q1OQ12p,2R2O1Q1qQ2}fCf2Q2dQ2cQ10Q11Q1OQ12p,2R2O1Q2eQ30Q1NQ1IQ12p,2R2O1Q2lQ1Jp,2R2Q1HQ2Sf3Q2TQ22O1Q9cQ1Hf2f0f1Q2uQ2rQ2tO7O3fEf3Q2wQ2tQ2xfBO9Q32n10112400021112L00n0100000020001pB012MpB012Nf=O5n0100000020101Q33n10112O00021112C00pB012OpB0126f:O4O7eQ1AQ16Q11Q1Cp,2R2p,2RRQ1Dp,1Op,4pansp,4pupdp,2R1f6Q1Fp,2R1Q1GfAf5f?f>f=f;O8O6Q1Fp,2R2Q1Hf@Q1?f5O1f?f>f<f:O8O7ei2b2HApB212bi2c2HFpB212ci2d2HTpB212df1f0O6i2e1HpB012epB0125pB0126pB0127i2f2HBpB012fi2g2HKpB012gi2h2HRpB012hpB012EpB012FpB012>pB012?i2i3reqpB012ipB012Di2j4rec2pB012ji2k4rec1pB012ko").
Qed.

Lemma alloc_slot_ctrl fuel : forall sc req k1 k2 b1 b2,
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st ->
  strel RR (prun o (alloc_slot full_lay fuel st sc req k1 b1)) (alloc_slot lay_none fuel cst sc req k2 b2).
Proof.
  induction fuel as [|f IH]; intros sc req k1 k2 b1 b2 HK HB o st cst ->.
  { cbn [alloc_slot]. sync. }
  pose proof (try_avail_ctrl) as HTA. pose proof (queue_ctrl) as HQ.
  pose proof (alloc_group_ctrl (alloc_slot full_lay f) (alloc_slot lay_none f)) as HG.
  cbn [alloc_slot]. sync.
Qed.

Definition DREL {X1 X2} (XX : O * X1 -> X2 -> Prop) (dec1 : decoder X1) (dec2 : decoder X2) : Prop :=
  forall p k1 k2 b1 b2,
    (forall o m idx, strel XX (prun o (k1 m idx)) (k2 m idx)) ->
    BREL XX b1 b2 ->
    forall o st cst, cst = strip st -> strel XX (prun o (dec1 st p k1 b1)) (dec2 cst p k2 b2).

Lemma dec_slots_drel : DREL RR (@dec_slots R1) (@dec_slots R2).
Proof.
  intros p k1 k2 b1 b2 HK HB o st cst ->. unfold dec_slots. srw.
  destruct (s_slots st !! p) as [[m idx]|]; [apply HK | sync].
Qed.

Lemma free_group_ctrl (dec1 : decoder R1) (dec2 : decoder R2) rec1 rec2 g k1 k2 b1 b2 :
  DREL RR dec1 dec2 ->
  (forall g' i' k1' k2' b1' b2', KREL RR k1' k2' -> BREL RR b1' b2' ->
     forall o st cst, cst = strip st -> strel RR (prun o (rec1 st g' i' k1' b1')) (rec2 cst g' i' k2' b2')) ->
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st ->
  strel RR (prun o (free_group R1 dec1 rec1 st g k1 b1)) (free_group R2 dec2 rec2 cst g k2 b2).
Proof.
  intros HD HR HK HB o st cst ->. pose proof (free_meta_ctrl) as HF.
  unfold free_group. sync.

  all: try (eapply HD; [ intros ? ? ? | assumption | solve_eq ]; sync).
Qed.

Lemma nontrivial_free_ctrl (dec1 : decoder R1) (dec2 : decoder R2) (HD : DREL RR dec1 dec2) fuel :
  forall g i k1 k2 b1 b2,
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st ->
  strel RR (prun o (nontrivial_free dec1 fuel st g i k1 b1)) (nontrivial_free dec2 fuel cst g i k2 b2).
Proof.
  induction fuel as [|f IH]; intros g i k1 k2 b1 b2 HK HB o st cst ->.
  { cbn [nontrivial_free]. sync. }
  pose proof (free_group_ctrl dec1 dec2 (nontrivial_free dec1 f) (nontrivial_free dec2 f) g) as HG.
  pose proof (activate_group_ctrl) as HA. pose proof (queue_ctrl) as HQ.
  cbn [nontrivial_free]. unfold guard. sync.
Qed.

End CPS.

Section TOP.
Context {O : Type} (pans : O -> aptr -> Z -> Z -> Z) (pupd : O -> ev -> Z -> O).
Local Notation KREL := (KREL pans pupd).
Local Notation BREL := (BREL pans pupd).

Definition CREL (x : O * (mstate * option (aptr * Z))) (y : mstate * option (aptr * Z)) : Prop :=
  strip (fst (snd x)) = fst y /\ snd (snd x) = snd y.

Lemma malloc_small_ctrl_ctrl {R1 R2} (RR : O * R1 -> R2 -> Prop) n k1 k2 b1 b2 :
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st ->
  strel RR ((prun pans pupd) o (malloc_small_ctrl full_lay st n k1 b1)) (malloc_small_ctrl lay_none cst n k2 b2).
Proof.
  intros HK HB o st cst ->. pose proof (alloc_slot_ctrl pans pupd RR FUEL) as HS.
  unfold malloc_small_ctrl. sync.
Qed.

Lemma malloc_core_ctrl n : forall o st cst, cst = strip st ->
  strel CREL ((prun pans pupd) o (malloc_core full_lay st n)) (malloc_core lay_none cst n).
Proof.
  intros o st cst ->.
  pose proof (@malloc_small_ctrl_ctrl _ _ CREL) as HS. pose proof (@alloc_meta_ctrl O pans pupd _ _ CREL) as HA.
  unfold malloc_core, bad_answer, ret. sync.
  all: try (split; [ solve_eq | reflexivity ]).
Qed.

Hypothesis Hpans : forall o p c h, 0 <= pans o p c h < 256.

Lemma rd8_prun {R} st p (k : Z -> M R) o :
  exists o' v, (prun pans pupd) o (rd8 st p k) = (prun pans pupd) o' (k v).
Proof.
  unfold rd8. destruct (cell_read _ _) as [v|hint].
  - exists o, v; reflexivity.
  - unfold prun. cbn [eruns psel].
    destruct (peek_answer_ok (pans o p (conc st p) hint)) eqn:E.
    + eexists _, _; reflexivity.
    + exfalso. unfold peek_answer_ok in E. pose proof (Hpans o p (conc st p) hint).
      apply Bool.andb_false_iff in E. destruct E as [E|E]; [apply Z.leb_gt in E|apply Z.ltb_ge in E]; lia.
Qed.

Lemma rd16_prun {R} st p (k : Z -> M R) o :
  exists o' v, (prun pans pupd) o (rd16 st p k) = (prun pans pupd) o' (k v).
Proof.
  unfold rd16. destruct (rd8_prun st p (fun b0 => rd8 st (aadd p 1) (fun b1 => k (b0 + 256 * b1))) o) as (o1 & v1 & ->).
  destruct (rd8_prun st (aadd p 1) (fun b1 => k (v1 + 256 * b1)) o1) as (o2 & v2 & ->). eauto.
Qed.

Lemma enframe_read_off_prun {R} st g idx n ctr (k : Z -> M R) o :
  exists o' off, (prun pans pupd) o (enframe_read_off st g idx n ctr k) = (prun pans pupd) o' (k off).
Proof.
  unfold enframe_read_off.
  match goal with |- exists o' off, (prun pans pupd) o (rd8 ?s ?q ?kk) = _ => destruct (rd8_prun s q kk o) as (o1 & b3 & ->) end.
  destruct (negb (b3 =? 0)).
  - match goal with |- exists o' off, (prun pans pupd) o1 (rd16 ?s ?q ?kk) = _ => destruct (rd16_prun s q kk o1) as (o2 & v & ->) end. eauto.
  - eauto.
Qed.

Lemma enframe_at_ptr st g idx n off :
  snd (enframe_at st g idx n off) = slot_of st g idx \/ snd (enframe_at st g idx n off) = aadd (slot_of st g idx) (UNIT * off).
Proof.
  unfold enframe_at, slot_of, slot_start'. destruct (negb (off =? 0)); cbn -[Z.add Z.mul Z.sub get_stride]; auto.
Qed.

Definition MREL (x : O * (mstate * optr)) (y : mstate * option cptr) : Prop :=
  strip (fst (snd x)) = fst y /\
  match snd (snd x), snd y with
  | None, None => True
  | Some p, Some c => fst p = fst c /\ exists off, snd p = snd c + UNIT * off
  | _, _ => False
  end.

Lemma strel_smap_r {E A R1 R2 R3} (RR : R1 -> R2 -> Prop) (SS : R1 -> R3 -> Prop) (f : R2 -> R3)
  (t1 : stree E A R1) (t2 : stree E A R2) :
  strel RR t1 t2 -> (forall a b, RR a b -> SS a (f b)) -> strel SS t1 (smap f t2).
Proof. induction 1; intros; cbn; constructor; auto. Qed.

Lemma strel_steq_l {E A R1 R2} (RR : R1 -> R2 -> Prop) (t1 t1' : stree E A R1) (t2 : stree E A R2) :
  steq t1 t1' -> strel RR t1' t2 -> strel RR t1 t2.
Proof.
  intros H; revert t2; induction H; intros t2 Ht; inversion Ht; subst; constructor; eauto.
Qed.

Theorem malloc_control st n o :
  strel MREL ((prun pans pupd) o (malloc st n)) (cmalloc (strip st) n).
Proof.
  unfold malloc, cmalloc.
  eapply strel_steq_l. { unfold prun. apply eruns_sbind. }
  eapply strel_sbind.
  { apply (malloc_core_ctrl n o (set_tick (N.succ (s_tick st)) st)). reflexivity. }
  intros [o1 [S r]] [S' r'] [HS Hr]; cbn in HS, Hr; subst r' S'.
  destruct r as [[g idx]|].
  - destruct (enframe_read_off_prun S g idx n (c_mmap_counter (ctx S))
               (fun off => let '(st1, p) := enframe_at S g idx n off in ret (havoc p n st1, Some p)) o1) as (o2 & off & E).
    unfold enframe_full. cbn [fst snd]. unfold prun in E |- *. rewrite E.
    destruct (enframe_at S g idx n off) as [st1 p] eqn:Ea. unfold prun, ret; cbn [eruns psel]. constructor.
    split; cbn.
    + rewrite strip_havoc, strip_strip. pose proof (strip_enframe_at S g idx n off) as H1. rewrite Ea in H1. exact H1.
    + rewrite ?get_meta_rec_strip. pose proof (enframe_at_ptr S g idx n off) as Hp. rewrite Ea in Hp.
      unfold slot_of, slot_start', aadd in Hp. cbn [fst snd] in Hp.
      destruct Hp as [-> | ->]; cbn [fst snd]; [split; [reflexivity| exists 0; lia] | split; [reflexivity | exists off; lia]].
  - unfold prun, ret; cbn [eruns psel]. constructor. split; cbn; [rewrite strip_strip; reflexivity | exact I].
Qed.

Definition FREL (x : O * mstate) (y : mstate) : Prop := strip (snd x) = y.

Theorem free_tail_control (dec1 dec2 : decoder mstate) :
  DREL pans pupd (fun x y => strip (snd x) = strip y) dec1 dec2 ->
  forall st g idx o cst, cst = strip st ->
  strel (fun x y => strip (snd x) = strip y) ((prun pans pupd) o (free_tail dec1 st g idx)) (free_tail dec2 cst g idx).
Proof.
  intros HD st g idx o cst ->.
  pose proof (nontrivial_free_ctrl pans pupd (fun x y => strip (snd x) = strip y) dec1 dec2 HD FUEL) as HN.
  unfold free_tail, guard, bad_answer, ret. sync.
  all: cbn; rewrite ?strip_strip; try reflexivity; try solve_eq.
Qed.

Definition hdr_ok (st : mstate) (p : aptr) (c : cptr) : Prop :=
  exists st1 g idx,
    (forall o, (prun pans pupd) o (free_hdr st p) = SRet (o, Some (st1, g, idx)))
    /\ strip st1 = strip st
    /\ (s_slots st) !! c = Some (g, idx)
    /\ (forall o, strel (fun x y => strip (snd x) = strip y)
                        ((prun pans pupd) o (free_tail dec_hdr st1 g idx))
                        (free_tail dec_slots (strip st) g idx)).

Theorem free_control st p c o :
  hdr_ok st p c ->
  strel FREL ((prun pans pupd) o (free st (Some p))) (cfree (strip st) (Some c)).
Proof.
  intros (st1 & g & idx & Hh & Hs & Hc & Ht).
  unfold free, cfree. rewrite s_slots_strip, Hc.
  eapply strel_steq_l. { unfold prun. apply eruns_sbind. }
  unfold prun in Hh, Ht |- *. rewrite Hh. cbn [sbind fst snd].
  change (x__ <-- free_tail dec_slots (strip st) g idx;; ret (strip x__))
    with (smap strip (free_tail dec_slots (strip st) g idx)).
  apply (strel_smap_r _ _ _ _ _ (Ht o)). intros [o1 S] S' HS. exact HS.
Qed.

Lemma free_tail_slots_control st g idx o :
  strel (fun x y => strip (snd x) = strip y)
        ((prun pans pupd) o (free_tail dec_slots st g idx)) (free_tail dec_slots (strip st) g idx).
Proof. apply free_tail_control; [apply dec_slots_drel | reflexivity]. Qed.

Fixpoint follow {R} (t : M R) (ans : list Z) : option R :=
  match t, ans with
  | SRet r, _ => Some r
  | SVis (EUndef _) _, _ => None
  | SVis _ k, a :: ans' => follow (k a) ans'
  | SVis _ _, [] => None
  end.

Inductive reach : mstate -> list aptr -> list cptr -> Prop :=
| reach_init secret res : reach (minit secret res) [] []
| reach_malloc st L C n o ans o' st' p cst c :
    reach st L C ->
    follow ((prun pans pupd) o (malloc st n)) ans = Some (o', (st', Some p)) ->
    follow (cmalloc (strip st) n) ans = Some (cst, Some c) ->
    reach st' (p :: L) (c :: C)
| reach_malloc_null st L C n o ans o' st' cst :
    reach st L C ->
    follow ((prun pans pupd) o (malloc st n)) ans = Some (o', (st', None)) ->
    follow (cmalloc (strip st) n) ans = Some (cst, None) ->
    reach st' L C
| reach_free st L C i p c o ans o' st' :
    reach st L C ->
    nth_error L i = Some p -> nth_error C i = Some c ->
    follow ((prun pans pupd) o (free st (Some p))) ans = Some (o', st') ->
    reach st' (delete i L) (delete i C)
| reach_free_null st L C o ans o' st' :
    reach st L C ->
    follow ((prun pans pupd) o (free st None)) ans = Some (o', st') ->
    reach st' L C.

End TOP.

