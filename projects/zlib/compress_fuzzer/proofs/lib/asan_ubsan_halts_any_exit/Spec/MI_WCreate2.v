(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Spec/MI_WCreate2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import STree Malloc KInv MI_Inv MI_Kit MI_Arith MI_Geom MI_List MI_Ext MI_Shadow
  MI_Pres1 MI_Pres2 MI_Pres3 MI_Pres4 MI_Read MI_WFree2 MI_WGroup MI_WCreate MI_Cnt MI_TF2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_MI_WCreate2 () := "C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6MI_Cnt=nest_ok_soundC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc4UNITC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc:size_classI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc2IBC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc=size_to_classI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6moduloI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc4meta00K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc4meta01K47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc4aptrK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc9mask_uptoC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc:get_strideC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8MI_Arith@size_class_boundC47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z4landK47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z8sub_diagC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec;MI_WCreate29land63_idC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec;MI_WCreate29land31_idK46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc6m_prevC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc5meta0C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc6m_nextC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc5m_memC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc7m_freedC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc:m_last_idxC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc:m_freeableC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc;m_sizeclassC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc8m_maplenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc7m_availC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6MI_Cnt=size_class_leK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init5Logic3and01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega:ZMicromega;ZArithProof03C46Stdlib6ZArith4Zdiv:Z_mod_multC56Stdlib6ZArith6BinInt1Z8mul_commC47Corelib4Init5Logic6eq_symC56Stdlib6ZArith6BinInt1Z3eqbK47Corelib4Init9Datatypes4bool02C47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqK46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00C47Corelib4Init5Logic6eq_indC47Corelib4Init9Datatypes4andbC47Corelib4Init9Datatypes4negb".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma land31_id x : 0 <= x <= 31 -> Z.land x 31 = x.
Proof. intros. change 31 with (Z.ones 5). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma land63_id x : 0 <= x <= 63 -> Z.land x 63 = x.
Proof. intros. change 63 with (Z.ones 6). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma land52_id x : 0 <= x < 2 ^ 52 -> Z.land x (2 ^ 52 - 1) = x.
Proof. intros. change (2 ^ 52 - 1) with (Z.ones 52). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma one5_A (A B E : Prop) : A -> ~ B -> ~ E -> one5 A B False False E.
Proof. intros. unfold one5. tauto. Qed.
Lemma one5_B (A B E : Prop) : ~ A -> B -> ~ E -> one5 A B False False E.
Proof. intros. unfold one5. tauto. Qed.
Lemma one5_E (A B E : Prop) : ~ A -> ~ B -> E -> one5 A B False False E.
Proof. intros. unfold one5. tauto. Qed.

Lemma cell_read_shadow0 o : cell_read shadow0 o = Known 0.
Proof. unfold cell_read. cbn. rewrite !lookup_empty. reflexivity. Qed.

Lemma known_noshadow st rid o : s_shadow st !! rid = None -> known st (rid, o) 0.
Proof. intros H. unfold known, SHd, get_shadow. cbn. rewrite H. cbn. apply cell_read_shadow0. Qed.

Definition agG (sc : Z) (p : aptr) (cnt ai : Z) (r : meta) : meta :=
  m_set_sizeclass sc (m_set_freeable 1 (m_set_last_idx (cnt - 1)
    (m_set_mem (Some p) (m_set_freed (mask_upto (cnt - 1) - mask_upto ai) (m_set_avail (mask_upto ai) r))))).

Definition agt (st : mstate) (sc : Z) (m p : aptr) (cnt ai : Z) : mstate :=
  let st0 := hdr_havoc p st in
  let st1 := set_usage sc (usage st0 sc + cnt) st0 in
  let st2 := upd_meta m (agG sc p cnt ai) st1 in
  let st3 := put_group p (Some m) ai st2 in
  add_slots m p (get_stride (get_meta_rec st3 m)) cnt st3.

Lemma ag_tail_eq {T} st sc m p cnt ai (k : mstate -> optr -> M T) :
  ag_tail full_lay st sc m p cnt ai k = k (agt st sc m p cnt ai) (Some m).
Proof. reflexivity. Qed.

Section AGT.
Variables (st : mstate) (sc : Z) (m p : aptr) (cnt ai : Z).
Let st' := agt st sc m p cnt ai.
Let mr' := agG sc p cnt ai (MR st m).

Lemma agt_metas : s_metas st' = <[m := mr']> (s_metas st).
Proof. reflexivity. Qed.
Lemma agt_MR_m : MR st' m = mr'.
Proof. unfold MR, get_meta_rec. rewrite agt_metas, lookup_insert_eq. reflexivity. Qed.
Lemma agt_MR_other x : x <> m -> MR st' x = MR st x.
Proof. intros NE. unfold MR, get_meta_rec. rewrite agt_metas, lookup_insert_ne by congruence. reflexivity. Qed.
Lemma agt_groups : s_groups st' = <[p := mkGhdr (Some m) (Z.land ai 31)]> (s_groups st).
Proof. reflexivity. Qed.
Lemma agt_rec3 :
  get_meta_rec (put_group p (Some m) ai (upd_meta m (agG sc p cnt ai) (set_usage sc (usage (hdr_havoc p st) sc + cnt) (hdr_havoc p st)))) m = mr'.
Proof. unfold get_meta_rec. cbn -[agG get_meta_rec]. rewrite lookup_insert_eq. reflexivity. Qed.
Lemma agt_slots s : 0 <= cnt -> 0 < get_stride mr' ->
  s_slots st' !! s =
  if (fst s =? fst p)%N && (0 <=? snd s - snd p - UNIT) && ((snd s - snd p - UNIT) mod get_stride mr' =? 0) && ((snd s - snd p - UNIT) / get_stride mr' <? cnt)
  then Some (m, (snd s - snd p - UNIT) / get_stride mr') else s_slots st !! s.
Proof. intros Hc Hs. unfold st', agt. cbn zeta. rewrite agt_rec3. rewrite lookup_add_slots by assumption. reflexivity. Qed.
Lemma agt_shadow : s_shadow st' = s_shadow (hdr_havoc p st). Proof. reflexivity. Qed.
Lemma agt_regions : s_regions st' = s_regions st. Proof. reflexivity. Qed.
Lemma agt_areas : s_areas st' = s_areas st. Proof. reflexivity. Qed.
Lemma agt_next_rid : s_next_rid st' = s_next_rid st. Proof. reflexivity. Qed.
Lemma agt_tick : s_tick st' = s_tick st. Proof. reflexivity. Qed.
Lemma agt_secret : s_secret st' = s_secret st. Proof. reflexivity. Qed.
Lemma agt_reserved : s_reserved st' = s_reserved st. Proof. reflexivity. Qed.
Lemma agt_ctx : s_ctx st' = set_usage_map (<[sc := usage st sc + cnt]> (c_usage (s_ctx st))) (s_ctx st). Proof. reflexivity. Qed.
Lemma agt_usage sc0 : usage st' sc0 = usage st sc0 + (if sc0 =? sc then cnt else 0).
Proof.
  unfold usage at 1. unfold ctx. rewrite agt_ctx. cbn -[usage]. destruct (Z.eqb_spec sc0 sc) as [->|NE].
  - rewrite lookup_insert_eq. reflexivity.
  - rewrite lookup_insert_ne by congruence. unfold usage, ctx. lia.
Qed.
Lemma agt_active sc0 : active st' sc0 = active st sc0. Proof. reflexivity. Qed.
Lemma agt_get_head h : get_head st' h = get_head st h. Proof. destruct h; reflexivity. Qed.

Lemma agt_TF0 : TF0 st -> TF0 st'.
Proof. intros H. apply (TF0_ctrl (hdr_havoc p st)); [reflexivity| reflexivity|]. apply TF0_hdr_havoc. exact H. Qed.
Lemma agt_TW P : TW st P -> TW st' P.
Proof. intros H. apply (TW_ctrl (hdr_havoc p st)); [reflexivity| reflexivity|]. apply TW_hdr_havoc. exact H. Qed.
End AGT.

Section AG_TOP.
Variables (idle0 : list aptr) (st2 : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Variables (m : aptr) (rid : N) (r : region) (sc cnt needed ai : Z).
Let X := mkX (m :: idle0) [] None (Some rid) None.
Let X' := mkX idle0 [] None None (Some m).
Hypothesis INV : INVL X st2 L BL LS.
Hypothesis Hr : s_regions st2 !! rid = Some r.
Hypothesis Kr : r_kind r = RKGroup.
Hypothesis Lr : r_len r = needed.
Hypothesis NS : s_shadow st2 !! rid = None.
Hypothesis GRP : grp_ok sc cnt needed = true.
Hypothesis Hsc : 0 <= sc < 48.
Hypothesis Hai : 0 <= ai <= cnt - 1.
Hypothesis Hai0 : sc = 0 -> ai = cnt - 1.
Hypothesis EMP : LS (LActive sc) = [].
Hypothesis TF : TF0 st2.
Hypothesis NIm : ~ In m idle0.
Let p : aptr := (rid, 0).
Let ml := Z.shiftr needed 12.
Let MC := fun c => set_mmap_counter (u32 (c_mmap_counter c + 1)) c.
Let st3 := upd_ctx MC st2.
Let st4 := upd_meta m (m_set_maplen ml) st3.
Let st' := agt st4 sc m p cnt ai.
Let mr' := agG sc p cnt ai (m_set_maplen ml meta0).

Let IM := proj1 (proj2 (proj2 INV)).
Lemma top_MRm : MR st2 m = meta0.
Proof. unfold MR, get_meta_rec. rewrite (proj1 (im_idle _ _ _ IM m ltac:(left; reflexivity))). reflexivity. Qed.

Lemma top_INV3 : INVL X st3 L BL LS.
Proof. exact (INVL_mmap_counter X st2 L BL LS INV). Qed.

Lemma top_MR4 : MR st4 m = m_set_maplen ml meta0.
Proof. unfold st4, MR. rewrite get_meta_rec_upd_same. f_equal. exact top_MRm. Qed.

Lemma top_facts :
  let size := UNIT * size_class sc in
  let stride := get_stride mr' in
  1 <= cnt <= 32 /\ ml = needed / 4096 /\ 1 <= ml <= 256 /\ UNIT + stride * cnt <= ml * 4096
  /\ (stride <= size \/ 28 <= sc) /\ (cnt - 1 = 0 -> 27 <= sc) /\ stride * cnt < 2 ^ 20 /\ 16 <= stride /\ stride mod 16 = 0
  /\ ml * 4096 = round_up_pg needed /\ 0 < needed
  /\ mr' = mkMeta None None (Some p) (mask_upto ai) (mask_upto (cnt - 1) - mask_upto ai) (cnt - 1) 1 sc ml.
Proof.
  unfold ml in *. pose proof (grp_ok_sound sc cnt needed GRP) as G. cbn zeta in G.
  destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11).
  assert (Emr : mr' = mkMeta None None (Some p) (mask_upto ai) (mask_upto (cnt - 1) - mask_upto ai) (cnt - 1) 1 sc ml).
  {
    transitivity (mkMeta None None (Some p) (mask_upto ai) (mask_upto (cnt - 1) - mask_upto ai) (Z.land (cnt - 1) 31) 1 (Z.land sc 63)
                          (Z.land (Z.shiftr needed 12) (2 ^ 52 - 1))); [reflexivity|].
    rewrite land31_id by lia. rewrite land63_id by lia. rewrite land52_id by lia. reflexivity. }
  assert (Es : get_stride mr' = (if (cnt - 1 =? 0) && negb (ml =? 0) then ml * 4096 - UNIT else UNIT * size_class sc)).
  { rewrite Emr. reflexivity. }
  cbn zeta. unfold ml in *.
  assert (RU : needed / 4096 * 4096 = round_up_pg needed).
  { destruct (round_up_pg_spec needed) as [A B]. pose proof (Z.div_mod needed 4096 ltac:(lia)). rewrite G2 in H.
    pose proof (Z.div_mod (round_up_pg needed) 4096 ltac:(lia)). rewrite B in H0. nia. }
  rewrite Es. repeat split; try assumption; try lia.
Qed.

Theorem ag_top_ok :
  INVL X' st' L BL LS /\ TF0 st' /\ MR st' m = mr'
  /\ s_groups st' !! p = Some (mkGhdr (Some m) ai)
  /\ (forall sc0, active st' sc0 = active st2 sc0) /\ (forall h, get_head st' h = get_head st2 h)
  /\ s_tick st' = s_tick st2.
Proof.
  pose proof top_facts as TFX. cbn zeta in TFX. destruct TFX as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & Emr).
  pose proof top_INV3 as INV3. pose proof INV3 as (IR & IA & IM3 & IL & IG & IS & ISH).
  assert (MR'm : MR st' m = mr') by (unfold st'; rewrite agt_MR_m; unfold mr'; rewrite top_MR4; reflexivity).
  pose proof (created_masks ai (cnt - 1) Hai ltac:(lia)) as CM. cbn zeta in CM. destruct CM as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & _).
  assert (Sp : get_stride mr' > 0) by lia.
  assert (INV' : INVL X' st' L BL LS).
  { apply (INVL_create X X' st3 st' L BL LS m p ai mr' INV3 ltac:(left; reflexivity)).
    all: try (rewrite Emr; cbn [m_prev m_next m_mem m_freeable m_maplen m_last_idx m_sizeclass m_avail m_freed]).
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - lia.
    - lia.
    - lia.
    - exact Hai0.
    - left. lia.
    - unfold tbit. repeat split; try lia; assumption.
    - intros _. rewrite <- Emr. repeat split; lia.
    - rewrite <- Emr. lia.
    - cbn. unfold UNIT. split; [lia| reflexivity].
    - left. reflexivity.
    - reflexivity.
    - intros x Hx. cbn in Hx |- *. split; [right; exact Hx|]. intros ->. exact (NIm Hx).
    - reflexivity.
    - reflexivity.
    - intros i Hi. unfold tbit. cbn [x_pend X'].
      destruct (Z.le_gt_cases i ai).
      + apply one5_A; [apply M7; lia| intros Hf; exact (M5 i ltac:(lia) (M7 i ltac:(lia)) Hf)| discriminate].
      + apply one5_B; [intros Ha; pose proof (M3 i ltac:(lia) Ha); lia| apply M6; lia| discriminate].
    - intros s Hs. discriminate.
    - intros _. exact EMP.
    - left. rewrite <- Emr. cbn [snd fst x_orph x_pend X X' p]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      exists r. split; [exact Hr|]. split; [exact Kr|]. rewrite Lr. replace (m_maplen mr') with ml by (rewrite Emr; reflexivity).
      split; [exact F10|]. unfold cnt_of. replace (m_last_idx mr') with (cnt - 1) by (rewrite Emr; reflexivity). lia.
    - intros i Hi. apply known_noshadow. exact NS.
    - intros o v tk Ho Hc. exfalso. unfold get_shadow in Hc. cbn in Hc. rewrite NS in Hc. cbn in Hc. rewrite lookup_empty in Hc. discriminate.
    - unfold st'. rewrite agt_metas. unfold st4. rewrite s_metas_upd_meta. apply map_eq. intros kk. destruct (decide (kk = m)) as [->|NE].
      + rewrite !lookup_insert_eq. f_equal. fold st4. first [rewrite top_MR4; exact Emr| unfold mr'; f_equal; exact top_MR4].
      + rewrite !lookup_insert_ne by congruence. reflexivity.
    - unfold st'. rewrite agt_groups. rewrite land31_id by lia. reflexivity.
    - intros s. unfold st'. rewrite (agt_slots st4 sc m p cnt ai s); [| lia| rewrite top_MR4; fold mr'; lia].
      rewrite top_MR4. fold mr'. rewrite Emr. replace (cnt - 1 + 1) with cnt by lia. reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - cbn. repeat split; reflexivity.
    - pose proof (ia_ctx _ IA) as (C & _). exact C.
    - intros sc0 Hsc0. unfold st'. rewrite agt_usage. replace (cnt - 1 + 1) with cnt by lia. reflexivity.
    - intros sc0 v Hv. unfold st' in Hv. rewrite agt_ctx in Hv. cbn in Hv.
      destruct (Z.eq_dec sc0 sc) as [->|NE]; [lia|]. rewrite lookup_insert_ne in Hv by congruence. exact (ia_usage_keys _ IA sc0 v Hv). }
  split; [exact INV'|]. split.
  { unfold st'. apply agt_TF0. apply (TF0_ctrl st2); [reflexivity| reflexivity| exact TF]. }
  split; [exact MR'm|]. split; [unfold st'; rewrite agt_groups, lookup_insert_eq, land31_id by lia; reflexivity|].
  split; [intros; reflexivity|]. split; [intros h; destruct h; reflexivity| reflexivity].
Qed.
End AG_TOP.

Lemma set_metas_id st v : v = s_metas st -> Malloc.set_metas v st = st.
Proof. destruct st; cbn; intros ->; reflexivity. Qed.

Definition hdr3_f (i : Z) : bool := (Z.land (Z.lor (Z.land i 31) 192) 255 =? i + 192) && (Z.land (i + 192) 31 =? i).
Lemma hdr3_all : forallb hdr3_f (zrange 0 32) = true. Proof. vm_compute. reflexivity. Qed.
Lemma hdr3_facts i : 0 <= i <= 31 -> Z.land (Z.lor (Z.land i 31) 192) 255 = i + 192 /\ Z.land (i + 192) 31 = i.
Proof.
  intros Hi. pose proof (forallb_zrange hdr3_f 0 32 i hdr3_all ltac:(lia) ltac:(lia)) as H. unfold hdr3_f in H.
  apply andb_true_iff in H as [H1 H2]. apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. auto.
Qed.

Section AG_NESTED.
Variables (idle0 : list aptr) (st1 : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Variables (m g bg : aptr) (aig idx sc cnt : Z).
Let size := UNIT * size_class sc.
Let j := size_to_class (UNIT + cnt * size - IB).
Let p : aptr := (fst bg, sstart (MR st1 g) idx).
Let X := mkX (m :: idle0) [] (Some p) None None.
Let X' := mkX idle0 [] None None (Some m).
Hypothesis INV : INVL X st1 L BL LS.
Hypothesis Hg : s_groups st1 !! bg = Some (mkGhdr (Some g) aig).
Hypothesis Hidx : 0 <= idx <= m_last_idx (MR st1 g).
Hypothesis SCg : m_sizeclass (MR st1 g) = j.
Hypothesis STR : get_stride (MR st1 g) = UNIT * size_class j.
Hypothesis NEST : nest_ok sc cnt = true.
Hypothesis Hsc : 0 <= sc < 48.
Hypothesis EMP : LS (LActive sc) = [].
Hypothesis TF : TF2 st1.
Hypothesis NIm : ~ In m idle0.
Let st2 := nest_layout st1 g idx j size cnt.
Let st3 := upd_meta m (m_set_maplen 0) st2.
Let st' := agt st3 sc m p cnt (cnt - 1).
Let mr' := agG sc p cnt (cnt - 1) meta0.

Let IM := proj1 (proj2 (proj2 INV)).
Let IG := proj1 (proj2 (proj2 (proj2 (proj2 INV)))).
Let IS := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).

Lemma nst_MRm : MR st1 m = meta0.
Proof. unfold MR, get_meta_rec. rewrite (proj1 (im_idle _ _ _ IM m ltac:(left; reflexivity))). reflexivity. Qed.
Lemma nst_hosts : hosts st1 bg g. Proof. exists aig. exact Hg. Qed.

Lemma nst_facts :
  2 <= cnt <= 32 /\ sc < j <= 23 /\ UNIT + cnt * size <= UNIT * size_class j /\ size * cnt < 2 ^ 20
  /\ 16 <= size /\ size mod 16 = 0 /\ size_class j <= 127
  /\ mr' = mkMeta None None (Some p) (mask_upto (cnt - 1)) 0 (cnt - 1) 1 sc 0
  /\ get_stride mr' = size.
Proof.
  ltac2:(KReplay.run1 (kr_t_MI_WCreate2 ()) [] "p%1p%2p%3p'2g0000p,2scp,3cntp,4NESTO3g001PS10g001mS11g003DS12p,2scO1O2S13g004aS14g005?S15g005\S16Q11Q10p,3cntf0O2O2g0069S17O2Q14g007NS18f0O1Q14g008nS19Q19g009IS1:g009eS1;g00:CS1<g00:hS1=O1O1S1>p,3cntO2S1?Q1:p,3cntQ1;Q1<Q1<Q1<Q1<Q1<Q1=O1O1S1@O1S1AO1S1BO1S1CO1S1DO2S1EO2S1FQ19Q19g00;MS1Gp,2scf0O2Q1:f0Q1;g00;iS1HQ1HQ1HQ1<Q1=O1O1S1IO1O1O1S1JO2S1KO2Q19Q1:Q16Q11Q10p,3cntf2O2O2Q10Q11Q12f0O1O2O2Q19Q1GQ10f2p,3cntO2g00<NQ1>Q1;Q1<Q1<Q1IO1O1S1LO1S1MO2S1NO2Q19Q1:g00<kS1Of1O2S1PQ1:Q16f1Q17O2Q1;Q1<Q1<Q1<Q1<Q1<Q1<Q1CO1O1O1O1O1O1S1QO1S1RO2O2O2O2O2O2i201jpB2120i212n'pB2121i224sizepB2122Q19Q1FQ19Q19Q1Gp,2scp,1jO2S1SQ1:p,1jQ1JO2S1TO2S1UQ19Q1:Q16Q11Q10p,3cntp,4sizeO2O2S1VQ10Q11Q12p,1jO1O2O2S1WQ19Q1GQ10p,4sizep,3cntO2Q1NO2S1XQ19Q1:Q1OQ15Q1VQ17O2S1YO2S1ZQ1:Q16Q1YQ17O2Q1RO2S1[O2S1\O2S1]O2S1^O2S1_Q19Q1FQ19Q1UQ19Q1WQ19Q1XQ19Q1:Q1;Q1BO1S1`p,4sizeO2S1aQ19g00=IS1bQ14g00=cS1cp,4sizeQ1`O2Q1OO3S1dQ19Q1:Q12p,1jO1Q1;Q1HQ1HQ1HQ1HQ1HQ1HQ1=O1O1O1O1S1eO1S1fO1S1gO1S1hO2S1iQ19Q1bg00>CS1jp,3mr'g00?\S1kg00A5S1lg00AWS1mO1Q1lQ1mO1g00BnQ1mp,1pO2S1ng00CPQ15p,3cntQ1;Q1=O1O2S1oO1S1pQ1OQ1oQ1;Q1=O1p,2scQ1OO9S1qO3S1rQ1bQ14g00DlS1sp,3mr'O1p,4sizeO3S1tO2S1uO2S1vO2S1wO2S1xO2S1yO2S1zO2S1{O2S1|f0Q1FQ1_Q19Q1UQ1^Q1|f0Q1UQ1^Q19Q1WQ1]Q1|f0Q1WQ1]Q19Q1XQ1\Q1|f0Q1XQ1\Q19Q1ZQ1[Q1|f0Q1ZQ1[g00FIp,2scp,3HscO2Q19Q1:Q1;Q1=O1Q12p,2scO1O2Q1:Q12p,2scO1Q1;Q1HQ1HQ1HQ1HQ1HQ1HQ1gO1O1O1O1O1O1O1O2S1}O2g00GnS1~Q14Q1oQ14Q1bQ1jQ1kQ1lQ1mO1Q1lQ1mO1Q1nQ1pQ15Q1pQ1pO2S20f0g00HLS21Q1;Q1=O1Q1;Q1=O1O2S22Q21p,2scQ1;Q1fO1S23O2S24Q1OO9Q1qO3i231zpB0123Q1~Q14p,2scQ14Q1bQ1jQ1kQ1lQ1mO1Q1lQ1mO1Q1nQ1pQ20Q1oQ22f0Q1OO9Q1qO3pB0123Q1~Q14Q1OQ14Q1bQ1jQ1kQ1lQ1mO1Q1lQ1mO1Q1nQ1pf0Q1oQ22p,2scQ1OO9Q1qO3pB0123g00HjS25Q1jQ1qO2Q20g00IDQ1pO1O6Q24g00Ifp,2scQ25Q14Q18Q1YO1S26O2Q1bQ14p,1jQ26O3S27eS28Q27Q25Q14Q13O2Q1bQ14p,4sizeQ13O3S29eS2:Q29g00KGQ1>Q1MO2S2;Q1GQ1OQ1>O2Q1:Q1OQ1MO2Q1GQ1OQ1NO2pB1000pB1000S2<Q1:Q1OQ1>O2S2=g00KoS2>g00LKQ1>Q1Mf1O3pB0000i242HapB0124S2?Q2=Q2>Q1:Q1OQ1NO2pB1000pB1124S2@Q14g00LoS2Ag00MOS2BO1g00N;S2CQ2BO1g00N[S2DQ14f1O2S2Eg00O9S2FQ14O1g00OWS2Gg00P;S2HQ14O1g00PfS2Ig00QES2JQ2Jg00QeS2Kg00RES2LQ2HQ14O1Q2IQ2JQ2JQ2Kg00RiS2MQ2HQ14O1Q2IQ2JQ2JQ2Kg00SMS2NQ14g00T8S2OQ14Q1OO2S2Pg00T[S2Qg00UBS2RQ14Q1=O2S2SO4g00UeS2TO7S2UQ2MQ2HQ14O1Q2IQ2JQ2JQ2KQ2NQ14Q2Sg00VES2VQ2OQ14Q1;Q1<Q1<Q1<Q1<Q1HQ1=O1O1O1O1O1O1S2WO2S2XO4Q2TO7O7S2YQ1lQ2JO1Q2LQ2HQ14O1Q2IQ2JQ2JQ2KQ2UQ2MQ2HQ14O1Q2IQ2JQ2JQ2KQ2NQ14Q2SQ2QQ2OQ14Q23O2O4Q2TO7O7O8g00VlQ2HQ14O1Q2KO2S2Zg00WNf0f2Q25g00X@S2[g00X`S2\O2Q1bQ2[g00Y@f0f2O2Q2\O3dg00YlQ14Q1Of1O3O4S2]i254__ffpB2125i268__varmappB2126i275__witpB2127i284__x1pB0128Q14Q19Q1:Q1Of0O2Q1Gf0Q2WO2O2Q19Q1PQ1:f1Q23O2O2pB1000pB1128f0p,2scp,3HscO2i297__arithpB2129i2:6__sat7pB212:i2;6__sat8pB212;i2<8heq_sizepB212<i2=5heq_jpB212=O2O6Q21Q1oQ1;Q1eO1S2^O2S2_g00ZKQ1oQ28Q27Q2:Q29Q2;Q2<Q2?Q2@Q14Q2AQ2BO1Q2CQ2BO1Q2EQ2FQ14O1Q2GQ2HQ14O1Q2IQ2JQ2JQ2KQ2LQ2HQ14O1Q2IQ2JQ2JQ2KQ2MQ2HQ14O1Q2IQ2JQ2JQ2KQ2NQ14Q2OQ14Q1>O2S2`Q2QQ2SO4Q2TO7S2aQ2MQ2HQ14O1Q2IQ2JQ2JQ2KQ2NQ14Q2SQ2QQ2OQ14Q1DO2O4Q2TO7S2bO7Q1lQ2JO1Q2LQ2HQ14O1Q2IQ2JQ2JQ2KQ2MQ2HQ14O1Q2IQ2JQ2JQ2KQ2NQ14Q2PQ2Qg00[lQ14Q2SQ2OQ14Q1;Q1=O1O2S2cO3S2dO4Q2TO7Q2MQ2HQ14O1Q2IQ2JQ2JQ2KQ2NQ14Q2dQ2QQ2OQ14Q2^O2O4Q2TO7O7O8Q2ZQ2]pB2125pB2126pB2127pB0128Q14Q19Q1:Q1>f0O2S2eQ1:f0Q1DO2S2fO2Q19Q1:Q1OQ15f1Q1;Q1=O1O2S2gO2Q1:Q2gQ2^O2O2pB1000pB1128f0p,3cntfGO2pB2129pB212:pB212;pB212<pB212=O2O6Q1bQ1jQ1kg00\OS2hQ1kQ2hQ1kQ2hQ1kQ2hQ1kQ2hQ1kQ2hg00]hS2iO1g00_@S2jQ2iO1g00`YS2kQ2iO1Q1pg00b1S2lQ2iO1g00cKS2mQ2iO1g00dhS2nQ2iO1g00fES2oQ2iO1g00gcS2pQ2iO1O9S2qO1Q2jQ2qO1Q2kQ2qO1g00i>S2rQ2qO1Q20Q2mQ2qO1Q2nQ2qO1Q2oQ2qO1Q2pQ2qO1O9S2sO1Q2jQ2sO1Q1nQ2rQ2sO1Q2lQ2sO1Q2mQ2sO1Q2nQ2sO1Q2oQ2sO1Q2pQ2sO1O9S2tO1Q2jQ2tO1Q2kQ2tO1Q2rQ2tO1Q2lQ2tO1Q2_Q2nQ2tO1Q2oQ2tO1Q2pQ2tO1O9S2uO1Q2jQ2uO1Q2kQ2uO1Q2rQ2uO1Q2lQ2uO1Q2mQ2uO1Q22Q2oQ2uO1Q2pQ2uO1O9S2vO1Q2jQ2vO1Q2kQ2vO1Q2rQ2vO1Q2lQ2vO1Q2mQ2vO1Q2nQ2vO1Q24Q2pQ2vO1O9Q1qO3eQ1reQ1rg00jXp,1jQ1JQ28Q27Q2:Q29Q2;Q2<Q2?Q2@p-0Q14Q14g00l8S2wQ2Bg00lXS2xg00mDS2yQ14g00mmS2zQ14g00nVS2{Q2{Q2{g00o5S2|O1O1S2}O1O2Q2yQ14Q2zQ14Q2{Q2|O1O2Q2zQ14Q2|O2S2~O3O3g00oTS30O2Q2AQ2BO1O3Q2CQ2BO1g010@S31Q14Q31Q14Q31Q14Q2DQ14f2O2S32f2g010^S33Q14O1O4f2Q33Q14O1O4f1Q33Q14O1O4Q2FQ14O1Q2GQ2HQ14O1Q2IQ2JQ2JQ2KQ2LQ2HQ14O1Q2IQ2JQ2JQ2KQ2MQ2HQ14O1Q2IQ2JQ2JQ2KQ2NQ14Q2RQ14Q1AO2S34Q2VQ2SO4Q2TO7Q2MQ2HQ14O1Q2IQ2JQ2JQ2KQ2NQ14Q2SQ2QQ2OQ14Q1JO2S35O4Q2TO7S36O7Q1lQ2JO1Q2GQ2HQ14O1Q2IQ2JQ2JQ2KQ2LQ2HQ14O1Q2IQ2JQ2JQ2KQ2MQ2HQ14O1Q2IQ2JQ2JQ2KQ2NQ14Q2PQ2QQ34O4Q2TO7g011<S37Q2HQ14O1Q2IQ2JQ2JQ2Kf4O6S38O7Q1lQ2JO1Q2YO8O8Q2ZQ2]pB2125pB2126pB2127pB0128i2>4__x2pB012>i2?4__p1pB012?p-0Q14Q14Q19Q1Gf1f0O2Q1KO2Q19Q1:Q1Of2O2S39f3O2Q19Q39Q1Gf2Q2WO2O2pB1000pB1000pB1128pB112>pB112?f0Q1Gp,2scQ2WO2p,2scp,1jfDp,3HscO5pB2129pB212:pB212;pB212<pB212=Q28Q27Q2:Q29Q2;Q2<Q2?Q2@Q2AQ2BO1Q2CQ2BO1Q33Q14O1Q2FQ14O1Q2LQ2HQ14O1Q2IQ2JQ2JQ2KQ2MQ2HQ14O1Q2IQ2JQ2JQ2KQ2NQ14Q2PQ2QQ35O4Q2TO7Q2MQ2HQ14O1Q2IQ2JQ2JQ2KQ2NQ14Q35Q2VQ2XO4Q2TO7O7Q2ZQ2]pB2125pB2126pB2127Q19Q1:Q1OQ1JO2Q1GQ1JQ2WO2O2f0pB2129pB212:pB212;pB212<pB212=Q28Q27Q2:Q29Q2;Q2<Q2?Q2@p-0Q14Q2AQ2BO1Q2CQ2BO1Q2EQ2FQ14O1Q2GQ2HQ14O1Q2IQ2JQ2JQ2KQ2LQ2HQ14O1Q2IQ2JQ2JQ2KQ37Q2HQ14O1Q2IQ2JQ2JQ2Kf3O6S3:Q36O7Q1lQ2JO1Q36O8Q2ZQ2]pB2125pB2126pB2127pB0128pB012?S3;p-0Q14Q19f1Q1KO2Q1:f1Q1JO2pB1000pB1128pB112?S3<f0Q1Sp,1jfDO3pB2129pB212:pB212;pB212<pB212=O5Q1ig011`S3=Q1FQ1{Q3=Q1?Q1EQ28Q27Q2:Q29Q2;Q2<Q2?Q2@p-0Q14Q2AQ2BO1Q2CQ2BO1Q2EQ2FQ14O1Q2GQ2HQ14O1Q2IQ2JQ2JQ2KQ2LQ2HQ14O1Q2IQ2JQ2JQ2KQ2aQ3:O7S3>Q1lQ2JO1Q2aO8Q2ZQ2]pB2125pB2126pB2127pB0128pB012?p-0Q14Q19Q2ef1O2S3?Q1:Q1>f1O2pB1000pB1128pB112?f0Q1Ep,3cntfIO3pB2129pB212:pB212;pB212<pB212=Q28Q27Q2:Q29Q2;Q2<Q2?Q2@p-0Q14Q2AQ2BO1Q2CQ2BO1Q2EQ2FQ14O1Q2GQ2HQ14O1Q2IQ2JQ2JQ2KQ2LQ2HQ14O1Q2IQ2JQ2JQ2KQ3:Q2bO7Q1lQ2JO1Q2bO8Q2ZQ2]pB2125pB2126pB2127pB0128pB012?p-0Q14Q19f1Q2fO2Q1:f1Q1DO2pB1000pB1128pB112?f0Q1?p,3cntfIO3pB2129pB212:pB212;pB212<pB212=O4Q3=Q1UQ1zQ3=Q1SQ1TQ28Q27Q2:Q29Q2;Q2<Q2?Q2@p-0Q14Q14Q2AQ2BO1Q2CQ2BO1Q31Q14Q32f1Q33Q14O1O4S3@Q2FQ14O1Q2GQ2HQ14O1Q2IQ2JQ2JQ2KQ2LQ2HQ14O1Q2IQ2JQ2JQ2KQ2MQ2HQ14O1Q2IQ2JQ2JQ2KQ2NQ14Q2SQ2VQ2RQ14Q1<Q1=O1O2S3AO4Q2TO7S3BQ38O7Q1lQ2JO1Q3BO8Q2ZQ2]pB2125pB2126pB2127pB0128pB012>pB012?p-0Q14Q14Q19Q1Gf0f1O2f2O2Q1Gf1f2O2pB1000pB1128pB112>pB112?f0Q1Tp,1jp,2scfEO4pB2129pB212:pB212;pB212<pB212=Q28Q27Q2:Q29Q2;Q2<Q2?Q2@Q3;Q3<f0Q1Sp,1jfEO3pB2129pB212:pB212;pB212<pB212=O4Q3=Q1WQ1yQ28Q27Q2:Q29Q2;Q2<Q2?Q2@Q14Q14Q14Q14Q2AQ2BO1Q2CQ2BO1Q31Q14Q31Q14Q2DQ14f4O2f2Q33Q14O1O4f1Q2DQ14f3O2O4Q2FQ14O1Q2GQ2HQ14O1Q2IQ2JQ2JQ2KQ2MQ2HQ14O1Q2IQ2JQ2JQ2KQ2NQ14g012;Q14Q2Sg012^S3CQ14Q3AQ2RQ14Q1HQ1=O1O2O3O3Q2QQ3CQ14Q2SQ2RQ14Q1@O2O3O4Q2TO7S3DQ1lQ2JO1Q3DO8Q2ZQ2]pB2125pB2126pB2127pB0128pB012>i2@4__x3pB012@i2A4__x4pB012AQ14Q14Q14Q14Q1:Q16f0Q10f1f2O2S3EO2Q10f0f3O2O2Q1:Q16f1Q10f2f3O2O2Q10f1f4O2O2pB1000pB1128pB112>pB112@pB112Af0Q12p,1jO1p,4sizep,3cntQ11fAO5pB2129pB212:pB212;pB212<pB212=Q3=Q1XQ1xQ28Q27Q2:Q29Q2;Q2<Q2?Q2@Q14Q14Q2AQ2BO1Q2CQ2BO1Q3@Q2FQ14O1Q2GQ2HQ14O1Q2IQ2JQ2JQ2KQ2MQ2HQ14O1Q2IQ2JQ2JQ2KQ2NQ14Q3CQ14Q2SQ3AO3Q2Vg013AQ14Q2`g013dQ1LO1O3O4Q2TO7S3FQ1lQ2JO1Q3FO8Q2ZQ2]pB2125pB2126pB2127pB0128pB012>Q14Q14Q1GQ10f0f1O2Q1NO2Q1GQ3EQ1NO2pB1000pB1128pB112>f0p,3cntp,4sizef=O3pB2129pB212:pB212;pB212<pB212=Q3=Q1aQ1wQ28Q27Q2:Q29Q2;Q2<Q2?Q2@p-0Q14Q2wQ2Bg014BQ2~Q2xQ2yQ14Q2~Q2zQ14Q2}O2O3Q30O2O2Q2AQ2BO1O3Q2CQ2BO1Q2EQ2FQ14O1Q2GQ2HQ14O1Q2IQ2JQ2JQ2KQ2LQ2HQ14O1Q2IQ2JQ2JQ2KQ2MQ2HQ14O1Q2IQ2JQ2JQ2KQ2NQ14Q2cQ2QQ2SO4Q2TO7Q3:O7Q1lQ2JO1Q2MQ2HQ14O1Q2IQ2JQ2JQ2KQ2NQ14Q2OQ14Q1`O2S3GQ2QQ3CQ14Q3GQ2SO3O4Q2TO7O8Q2ZQ2]pB2125pB2126pB2127pB0128pB012?p-0Q14Q19Q1:Q1;Q1=O1f0O2f1O2Q1:Q1`Q10Q1`f1O2O2pB1000pB1128pB112?f0Q1}Q12p,2scO1f7O3pB2129pB212:pB212;pB212<pB212=Q1aeQ3=Q1dQ1vQ1~Q14Q10Q12p,2scO1Q1`O2Q14Q1bQ14Q1cf0Q1`O2Q1OO3pB0123g014nQ12p,2scO1Q1`O2Q10Q1`Q12p,2scO1O2g015NQ1`Q12p,2scO1O2O6Q1deQ3=Q1iQ1uQ28Q27Q2:Q29Q2;Q2<Q2?Q2@Q14Q2AQ2BO1Q2CQ2BO1Q2EQ2FQ14O1Q2GQ2HQ14O1Q2IQ2JQ2JQ2KQ2MQ2HQ14O1Q2IQ2JQ2JQ2KQ2NQ14Q2SQ2QQ2OQ14Q1hO2O4Q2TO7S3HQ1lQ2JO1Q3HO8Q2ZQ2]pB2125pB2126pB2127pB0128Q14Q1:f0Q1hO2Q1:f1Q1hO2pB1000pB1128f0Q12p,1jO1f5O2pB2129pB212:pB212;pB212<pB212=Q3=Q1rQ1tf1Q1~Q1jQ1qQ1jQ1bQ14Q1sf0O1p,4sizeO3i2B3mr'pB012Bg0160Q2[g016LS3IQ1oQ1OO2S3Jg016iS3KQ14Q14Q19Q1bQ2[Q3If1f0O2Q3KO3g017IS3LQ1bQ14f2f1O3O1S3MpB1000Q3LQ1bQ14f1f0O3O1Q1bQ2[Q3If2f1O2Q3KO3pB1000S3NQ3MQ1bQ2[Q3If3f2O2Q3KO3pB1000g017bf1f0O2f0n2001000000120000000i2C1ypB012Ci2D1xpB012DQ14Q14Q3NpB112CpB112Df0Q1oQ1OQ28Q27Q2:Q29Q2;Q2<Q2?Q2@p-0Q14Q2AQ2BO1Q2CQ2BO1Q2EQ2FQ14O1Q2GQ2HQ14O1Q2IQ2JQ2JQ2KQ3>Q1lQ2JO1g018CQ2HQ14O1Q2IQ2JQ2JQ2KQ2MQ2HQ14O1Q2IQ2JQ2JQ2KQ2NQ14Q2dg018gQ2PO4Q2TO7O6O8Q2ZQ2]pB2125pB2126pB2127pB0128pB012?p-0Q14Q3?Q1bQ14Q2gQ1OO3g019NpB1000pB1000pB1128pB112?f0Q1Ep,3cntfJO3pB2129pB212:pB212;pB212<pB212=O3i2E1HpB212EO4Q1bQ2[Q3KQ3JO3g019kQ2[Q3KQ2[Q1bQ14Q2[Q14g01:GS3Of0g01:eS3PQ3IQ1OQ1OO2O1O2Q15Q10Q1OQ1;Q1<Q1QO1O1S3QO2Q11O2Q13n0100000020000p,4sizeO3i2F1bpB012FQ25Q14p,4sizeO2Q3Jf0O6pB212EQ1bQ14Q2[Q14Q3OQ3IQ2mQ1qO1Q1OO2Q3PQ3IQ2pQ1qO1S3RQ1OO2O1O2Q15Q10Q3RQ3QO2Q11O2Q10Q11Q12Q2oQ1qO1O1O2n0100000020100p,4sizeO3eQ1bQ14Q1sQ1qO1p,4sizeO3ep,3mr'f1O6O4O4O4O4O4O4O4O4i2G2SJpB212Gi2H3EmrpB212Hi2I2SBpB212Ii2J2N6pB012Ji2K2N5pB012Kf1f0O2n2001000010121000000pB012Ei2L2N4pB012Lf1f0O2n2001000010121000000pB012Ei2M2N3pB012Mf1f0O2n2011000010121000000pB012Ei2N2N2pB012Nf1f0O2n2011000010121000000pB012Ei2O2N1pB012Of1f0O2n2011000010121000000i2P2N0pB212Po").
Qed.

Lemma nst_layout :
  INVL X st2 L BL LS /\ ctrl_eq st1 st2 /\ s_tick st2 = s_tick st1
  /\ known st2 (aadd p (-3)) (Z.land (Z.lor (Z.land idx 31) 192) 255)
  /\ known st2 (aadd p (-2)) (Z.land ((snd p - (snd bg + UNIT)) / UNIT) 255)
  /\ known st2 (aadd (aadd p (-2)) 1) (Z.land (Z.shiftr ((snd p - (snd bg + UNIT)) / UNIT) 8) 255)
  /\ (forall k, 0 <= k <= cnt -> known st2 (aadd p (UNIT + k * size - 4)) 0)
  /\ st2 = wrs (nl_list st1 g bg idx size cnt) st1.
Proof.
  pose proof nst_facts as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & _ & _).
  pose proof (nest_layout_ok X st1 L BL LS g bg aig idx j size cnt INV Hg Hidx eq_refl STR N6 N5 ltac:(lia) ltac:(rewrite STR; exact N3)
                (TF2_TF X st1 L BL LS INV TF)) as (A & _ & C & D & E & F & G & H & _).
  refine (conj A (conj C (conj D (conj E (conj F (conj G (conj H _))))))). apply (nl_eq X st1 L BL LS g bg aig idx j size cnt INV Hg STR).
Qed.

Lemma nst_st3 : st3 = st2.
Proof.
  pose proof nst_layout as (INV2 & CE & _).
  unfold st3, upd_meta, put_meta. apply set_metas_id.
  assert (E : get_meta_rec st2 m = meta0) by (rewrite (get_meta_rec_ext st1 st2 m (ce_metas _ _ CE)); exact nst_MRm).
  rewrite E. change (m_set_maplen 0 meta0) with meta0. apply insert_id. rewrite (ce_metas _ _ CE). exact (proj1 (im_idle _ _ _ IM m ltac:(left; reflexivity))).
Qed.

Theorem ag_nested_ok :
  INVL X' st' L BL LS /\ TF2 st' /\ MR st' m = mr'
  /\ s_groups st' !! p = Some (mkGhdr (Some m) (cnt - 1))
  /\ (forall sc0, active st' sc0 = active st1 sc0) /\ (forall h, get_head st' h = get_head st1 h)
  /\ s_tick st' = s_tick st1.
Proof.
  pose proof nst_facts as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & Emr & Es).
  pose proof nst_layout as (INV2 & CE & TK2 & K3 & K2 & K1 & KZ & Ewrs).
  pose proof INV as (IR1 & IA1 & IM1 & IL1 & IG1 & IS1 & ISH1).
  pose proof INV2 as (IR & IA & IM2 & IL & IG2 & IS2 & ISH).
  pose proof nst_st3 as E3.
  assert (MR2 : forall x, MR st2 x = MR st1 x) by (intros x; apply MR_ext; exact (ce_metas _ _ CE)).
  assert (MR'm : MR st' m = mr') by (unfold st'; rewrite agt_MR_m; unfold mr'; rewrite E3, MR2, nst_MRm; reflexivity).
  pose proof (created_masks (cnt - 1) (cnt - 1) ltac:(lia) ltac:(lia)) as CM. cbn zeta in CM. destruct CM as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & _).
  rewrite Z.sub_diag in *.
  pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG1 _ _ _ Hg)) as LI31.
  pose proof (hdr3_facts idx ltac:(lia)) as [H3a H3b].
  pose proof (sstart_res X st1 L BL LS INV bg g idx nst_hosts) as PR. fold p in PR.
  assert (P16 : snd p mod 16 = 0).
  { unfold p. cbn [snd]. unfold IB in PR. pose proof (Z.div_mod (sstart (MR st1 g) idx - 4) 16 ltac:(lia)). pose proof (Z.div_mod (sstart (MR st1 g) idx) 16 ltac:(lia)).
    pose proof (Z.mod_pos_bound (sstart (MR st1 g) idx) 16 ltac:(lia)). lia. }
  pose proof (hosts_gbase _ _ _ IM1 _ _ nst_hosts) as GB.
  assert (S0 : sstart (MR st1 g) idx = snd bg + UNIT + get_stride (MR st1 g) * idx) by (unfold sstart; rewrite GB; reflexivity).
  assert (Q : (snd p - snd bg - UNIT) / UNIT = size_class j * idx).
  { unfold p. cbn [snd]. rewrite S0, STR. unfold UNIT. replace (snd bg + 16 + 16 * size_class j * idx - snd bg - 16) with ((size_class j * idx) * 16) by lia. apply Z.div_mul. lia. }
  assert (Qr : 0 <= size_class j * idx < 2 ^ 16).
  { pose proof (size_class_bound j ltac:(clear - N2 Hsc; lia)) as SB.
    destruct (g_stride _ _ _ _ _ _ (ig_ok _ _ _ IG1 _ _ _ Hg) ltac:(rewrite SCg; clear - N2; lia)) as (_ & _ & LT).
    rewrite STR in LT. unfold cnt_of in LT. clear - SB LT Hidx. unfold UNIT in LT. nia. }
  assert (NH : s_groups st1 !! p = None).
  { pose proof (is_part _ _ _ IS1 _ _ _ idx Hg Hidx) as P5. cbn zeta in P5. rewrite (slot_start'_eq _ _ _ IM1 _ _ _ nst_hosts) in P5. fold p in P5.
    destruct (s_groups st1 !! p) eqn:E; [| reflexivity]. exfalso. destruct P5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & nDE). apply nDE. split; [congruence| reflexivity]. }
  assert (INV' : INVL X' st' L BL LS).
  { apply (INVL_create X X' st2 st' L BL LS m p (cnt - 1) mr' INV2 ltac:(left; reflexivity)).
    all: try (rewrite Emr; cbn [m_prev m_next m_mem m_freeable m_maplen m_last_idx m_sizeclass m_avail m_freed]).
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - lia.
    - lia.
    - lia.
    - intros _. reflexivity.
    - left. lia.
    - unfold tbit. repeat split; try lia; try assumption; try (intros i Hi Hb; rewrite Z.bits_0 in Hb; discriminate).
    - intros _. rewrite <- Emr, Es. unfold size. clear - N1 N4. repeat split; lia.
    - rewrite <- Emr, Es. lia.
    - unfold UNIT. split; [| exact P16]. unfold p. cbn [snd]. pose proof (sstart0 _ _ _ IM1 _ _ nst_hosts). pose proof (sstart_mono _ _ _ IG1 _ _ 0 idx nst_hosts ltac:(lia)).
      destruct (hosts_ok _ _ _ IG1 _ _ nst_hosts) as (a0 & _ & GO). pose proof (g_align _ _ _ _ _ _ GO). unfold UNIT in *. lia.
    - left. reflexivity.
    - reflexivity.
    - intros x Hx. cbn [x_idle X X'] in Hx |- *. split; [right; exact Hx|]. intros ->. exact (NIm Hx).
    - reflexivity.
    - reflexivity.
    - intros i Hi. unfold tbit. cbn [x_pend X']. apply one5_A; [apply M7; lia| rewrite Z.bits_0; discriminate| discriminate].
    - intros s Hs. discriminate.
    - intros _. exact EMP.
    - right. rewrite <- Emr. cbn [x_pend x_orph X X']. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      exists g, idx, bg. rewrite !MR2.
      split; [rewrite (ce_slots _ _ CE); unfold p; rewrite <- (slot_start'_eq _ _ _ IM1 _ _ idx nst_hosts); exact (is_total _ _ _ IS1 _ _ _ nst_hosts Hidx)|].
      split; [apply (proj2 (hosts_ext st1 st2 (ce_groups _ _ CE) bg g)); exact nst_hosts|].
      split; [reflexivity|]. split; [exact Hidx|]. split; [reflexivity|].
      split; [rewrite Es; unfold p; cbn [snd]; rewrite STR; unfold cnt_of; replace (m_last_idx mr') with (cnt - 1) by (rewrite Emr; reflexivity); unfold size in N3 |- *; lia|].
      split; [rewrite SCg; replace (m_sizeclass mr') with sc by (rewrite Emr; reflexivity); lia|].
      split; [rewrite STR, SCg; reflexivity|].
      split; [exists (idx + 192); split; [| split; [exact H3b| clear - Hidx LI31; lia]]; rewrite <- H3a; exact K3|].
      rewrite Q. unfold byte_of. rewrite Z.mul_0_r, Z.shiftr_0_r, Z.mul_1_r. rewrite <- Q.
      replace (snd p - snd bg - UNIT) with (snd p - (snd bg + UNIT)) by lia.
      split; [exact K2|]. split; [replace (fst p, snd p - 1) with (aadd (aadd p (-2)) 1) by (unfold aadd; cbn [fst snd]; f_equal; lia); exact K1|].
      replace ((snd p - (snd bg + UNIT)) / UNIT) with (size_class j * idx) by (rewrite <- Q; f_equal; lia). exact Qr.
    - rewrite <- Emr. intros i Hi. rewrite Es. replace (fst p, snd p + UNIT + size * i - IB) with (aadd p (UNIT + i * size - 4)) by (unfold aadd, IB; f_equal; lia).
      apply KZ. unfold cnt_of in Hi. rewrite ?Emr in Hi. cbn [m_last_idx] in Hi. lia.
    - intros o v tk Ho Hc. rewrite Ewrs in Hc. rewrite wrs_cells_other in Hc.
      + rewrite TK2. exact (TF2_ghdr_old X st1 L BL LS INV p TF P16 o v tk Ho Hc).
      + unfold nl_list. rewrite map_app. intros Hin. apply in_app_iff in Hin. unfold p in Ho. cbn [snd] in Ho. destruct Hin as [Hin|Hin].
        * cbn [map fst In] in Hin. destruct Hin as [E|[E|[E|[E|[E|[]]]]]]; apply (f_equal snd) in E; unfold aadd in E; cbn [fst snd] in E; clear - E Ho N1 N5; lia.
        * apply in_zlist in Hin as (k & Hk & E). apply (f_equal snd) in E. unfold aadd in E. cbn [fst snd] in E. unfold UNIT in E.
          assert (0 <= k * size) by (apply Z.mul_nonneg_nonneg; clear - Hk N5; lia). clear - E Ho H Hk N5. lia.
    - unfold st'. rewrite agt_metas. rewrite E3. apply map_eq. intros kk. destruct (decide (kk = m)) as [->|NE].
      + rewrite !lookup_insert_eq. f_equal. rewrite MR2, nst_MRm. first [exact Emr| reflexivity].
      + rewrite !lookup_insert_ne by congruence. reflexivity.
    - unfold st'. rewrite agt_groups, E3. rewrite land31_id by lia. reflexivity.
    - intros s. unfold st'. rewrite (agt_slots st3 sc m p cnt (cnt - 1) s); [| lia| rewrite E3, MR2, nst_MRm; fold mr'; rewrite Es; lia].
      rewrite E3, MR2, nst_MRm. fold mr'. rewrite Emr. replace (cnt - 1 + 1) with cnt by lia. reflexivity.
    - unfold st'. rewrite agt_shadow, E3. reflexivity.
    - unfold st'. rewrite agt_regions, E3. reflexivity.
    - unfold st'. rewrite agt_areas, E3. reflexivity.
    - unfold st'. rewrite agt_next_rid, E3. reflexivity.
    - unfold st'. rewrite agt_tick, E3. reflexivity.
    - unfold st'. rewrite agt_secret, E3. reflexivity.
    - unfold st'. rewrite agt_reserved, E3. reflexivity.
    - unfold st'. rewrite agt_ctx, E3. repeat split; reflexivity.
    - unfold st'. rewrite agt_ctx, E3. cbn [c_mmap_counter set_usage_map]. rewrite (ce_ctx _ _ CE). pose proof (ia_ctx _ IA1) as (C & _). exact C.
    - intros sc0 Hsc0. unfold st'. rewrite agt_usage, E3. replace (cnt - 1 + 1) with cnt by lia. reflexivity.
    - intros sc0 v Hv. unfold st' in Hv. rewrite agt_ctx, E3 in Hv. cbn [c_usage set_usage_map] in Hv.
      destruct (Z.eq_dec sc0 sc) as [->|NE]; [lia|]. rewrite lookup_insert_ne in Hv by congruence. rewrite (ce_ctx _ _ CE) in Hv. exact (ia_usage_keys _ IA1 sc0 v Hv). }
  split; [exact INV'|]. split.
  {
    unfold TF2. unfold st'. rewrite E3.
    apply (TW_mono _ (fun q => PS st1 q \/ In q (map fst (nl_list st1 g bg idx size cnt)))).
    2:{ apply agt_TW. rewrite Ewrs. apply TW_wrs; [| intros q Hq; right; exact Hq]. apply (TW_mono _ (PS st1)); [intros q Hq; left; exact Hq| exact TF]. }
    intros q [Hq|Hq].
    - apply (PS_mono st1); [| exact Hq]. apply geom_kept_of.
      + intros b h Hb. rewrite <- E3. fold st'. unfold st'. rewrite agt_groups, E3, (ce_groups _ _ CE).
        rewrite lookup_insert_ne; [exact Hb|]. intros ->. rewrite NH in Hb. discriminate.
      + intros b x Hx. rewrite <- E3. fold st'. rewrite (agt_MR_other st3 sc m p cnt (cnt - 1) x), E3, MR2; [reflexivity|].
        intros ->. exact (idle_not_live _ _ _ _ _ INV m ltac:(left; reflexivity) (ex_intro _ b Hx)).
    - assert (Hm' : hosts (agt st2 sc m p cnt (cnt - 1)) p m) by (exists (Z.land (cnt - 1) 31); rewrite agt_groups, lookup_insert_eq; reflexivity).
      assert (R' : MR (agt st2 sc m p cnt (cnt - 1)) m = mr') by (rewrite <- E3; exact MR'm).
      exists p, m. split; [exact Hm'|]. rewrite R'.
      unfold nl_list in Hq. rewrite map_app in Hq. apply in_app_iff in Hq. destruct Hq as [Hq|Hq].
      + cbn [map fst In app] in Hq. assert (E : fst q = fst p /\ snd p - 3 <= snd q <= snd p - 1).
        { destruct Hq as [E|[E|[E|[E|[E|[]]]]]]; subst q; unfold aadd, p; cbn [fst snd]; split; first [reflexivity| lia]. }
        destruct E as [E1 E2]. split; [symmetry; exact E1|]. right. split; [rewrite Emr; reflexivity| exact E2].
      + apply in_zlist in Hq as (k & Hk & ->). unfold aadd. cbn [fst snd]. split; [reflexivity|]. left. exists k.
        split; [unfold cnt_of; rewrite Emr; cbn [m_last_idx]; clear - Hk; lia|].
        unfold sstart. replace (gbase mr') with p by (rewrite Emr; reflexivity). rewrite Es. unfold p. cbn [snd]. unfold sstart, UNIT, IB. lia. }
  split; [exact MR'm|].
  split; [unfold st'; rewrite agt_groups, E3, lookup_insert_eq, land31_id by lia; reflexivity|].
  split; [intros sc0; unfold st'; rewrite agt_active, E3; unfold active, ctx; rewrite (ce_ctx _ _ CE); reflexivity|].
  split; [intros h; unfold st'; rewrite agt_get_head, E3; unfold get_head, active, ctx; rewrite (ce_ctx _ _ CE); reflexivity|].
  unfold st'. rewrite agt_tick, E3. exact TK2.
Qed.
End AG_NESTED.

Lemma round_up_pg_div x : 0 < x -> (x + 4095) / 4096 * 4096 = round_up_pg x.
Proof.
  intros Hx. destruct (round_up_pg_spec x) as [A B].
  pose proof (Z.div_mod (x + 4095) 4096 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (x + 4095) 4096 ltac:(lia)) as M1.
  pose proof (Z.div_mod (round_up_pg x) 4096 ltac:(lia)) as D2. rewrite B in D2. nia.
Qed.

Definition F63 (rid : N) (ml : Z) (mr : meta) : meta :=
  m_set_freed 0 (m_set_avail 0 (m_set_maplen ml (m_set_sizeclass 63 (m_set_freeable 1 (m_set_last_idx 0 (m_set_mem (Some (rid, 0)) mr)))))).

Section CREATE63.
Variables (st3 : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Variables (g : aptr) (rid : N) (r : region) (needed : Z).
Let X := mkX [g] [] None (Some rid) None.
Let p : aptr := (rid, 0).
Let X' := mkX [] [] (Some (rid, 16)) None None.
Hypothesis INV : INVL X st3 L BL LS.
Hypothesis Hr : s_regions st3 !! rid = Some r.
Hypothesis Kr : r_kind r = RKGroup.
Hypothesis Lr : r_len r = needed.
Hypothesis NS : s_shadow st3 !! rid = None.
Hypothesis Hn : 0 < needed < 2 ^ 63.
Hypothesis TF : TF0 st3.
Let ml := (needed + 4095) / 4096.
Let st4 := upd_meta g (F63 rid ml) st3.
Let st5 := put_group p (Some g) (group_active_idx st4 p) (hdr_havoc p st4).
Let st6 := add_slots g p (get_stride (get_meta_rec st5 g)) 1 st5.
Let mr' := mkMeta None None (Some p) 0 0 0 1 63 ml.

Let IR := proj1 INV.
Let IM := proj1 (proj2 (proj2 INV)).

Lemma c63_MRg : MR st3 g = meta0.
Proof. unfold MR, get_meta_rec. rewrite (proj1 (im_idle _ _ _ IM g ltac:(left; reflexivity))). reflexivity. Qed.

Lemma c63_ml : 1 <= ml < 2 ^ 52 /\ ml * 4096 = round_up_pg needed.
Proof.
  unfold ml. split; [| apply round_up_pg_div; lia].
  split; [apply Z.div_le_lower_bound; lia| apply Z.div_lt_upper_bound; lia].
Qed.

Lemma c63_F : F63 rid ml meta0 = mr'.
Proof.
  pose proof c63_ml as [M _].

  transitivity (mkMeta None None (Some (rid, 0)) 0 0 0 1 63 (Z.land ml (2^52 - 1))); [reflexivity|].
  rewrite land52_id by lia. reflexivity.
Qed.

Lemma c63_stride : get_stride mr' = ml * 4096 - UNIT.
Proof. pose proof c63_ml as [M _]. unfold get_stride, mr'. cbn -[Z.mul Z.sub Z.eqb]. replace (ml =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. Qed.

Lemma c63_nogroup : s_groups st3 !! p = None.
Proof. destruct (ir_orph _ _ _ IR rid eq_refl) as (r0 & _ & _ & NG). apply NG. reflexivity. Qed.

Lemma c63_rec5 : get_meta_rec st5 g = mr'.
Proof. unfold get_meta_rec. cbn -[F63 get_meta_rec]. rewrite lookup_insert_eq. fold (MR st3 g). rewrite c63_MRg. exact c63_F. Qed.

Theorem create63_ok :
  INVL X' st6 L BL LS /\ TF0 st6 /\ MR st6 g = mr' /\ s_groups st6 !! p = Some (mkGhdr (Some g) 0)
  /\ s_ctx st6 = s_ctx st3 /\ s_tick st6 = s_tick st3 /\ s_regions st6 = s_regions st3
  /\ get_stride mr' = ml * 4096 - UNIT /\ ml * 4096 = round_up_pg needed.
Proof.
  pose proof c63_ml as [M RU]. pose proof c63_stride as Es.
  pose proof INV as (IR0 & IA & IM0 & IL & IG & IS & ISH).
  assert (Emetas : s_metas st6 = <[g := mr']> (s_metas st3)).
  { change (s_metas st6) with (s_metas st4). unfold st4. rewrite s_metas_upd_meta. fold (MR st3 g). rewrite c63_MRg, c63_F. reflexivity. }
  assert (MR'g : MR st6 g = mr') by (unfold MR, get_meta_rec; rewrite Emetas, lookup_insert_eq; reflexivity).
  assert (GAI : group_active_idx st4 p = 0).
  { unfold group_active_idx, get_group. change (s_groups st4) with (s_groups st3). rewrite c63_nogroup. reflexivity. }
  assert (Egroups : s_groups st6 = <[p := mkGhdr (Some g) 0]> (s_groups st3)).
  { change (s_groups st6) with (s_groups st5). unfold st5. rewrite GAI. reflexivity. }
  assert (INV' : INVL X' st6 L BL LS).
  { apply (INVL_create X X' st3 st6 L BL LS g p 0 mr' INV ltac:(left; reflexivity)).
    all: cbn [m_prev m_next m_mem m_freeable m_maplen m_last_idx m_sizeclass m_avail m_freed mr'].
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - lia.
    - lia.
    - lia.
    - intros _. reflexivity.
    - right. lia.
    - unfold tbit. repeat split; try lia; intros i Hi Hb; rewrite Z.testbit_0_l in Hb; discriminate.
    - lia.
    - fold mr'. rewrite Es. unfold UNIT. split; [lia|]. replace (ml * 4096 - 16) with ((ml * 256 - 1) * 16) by lia. apply Z_mod_mult.
    - cbn. unfold UNIT. split; [lia| reflexivity].
    - right. split; reflexivity.
    - reflexivity.
    - intros x Hx. destruct Hx.
    - reflexivity.
    - reflexivity.
    - intros i Hi. unfold tbit. cbn [x_pend X' fst snd p]. apply one5_E; [rewrite Z.testbit_0_l; discriminate| rewrite Z.testbit_0_l; discriminate|].
      assert (i = 0) by lia. subst i. rewrite Z.mul_0_r. reflexivity.
    - intros s Hs. cbn [x_pend X'] in Hs. inversion Hs. subst s. exists 0. split; [lia|]. cbn [fst snd p]. rewrite Z.mul_0_r. reflexivity.
    - intros H. lia.
    - left. cbn [x_orph x_pend X X' fst snd p]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      exists r. split; [exact Hr|]. split; [exact Kr|]. rewrite Lr. split; [exact RU|]. fold mr'. rewrite Es. unfold UNIT. lia.
    - intros i Hi. apply known_noshadow. exact NS.
    - intros o v tk Ho Hc. exfalso. unfold get_shadow in Hc. cbn [fst p] in Hc. rewrite NS in Hc. cbn in Hc. rewrite lookup_empty in Hc. discriminate.
    - exact Emetas.
    - exact Egroups.
    - intros s. unfold st6. rewrite c63_rec5. rewrite lookup_add_slots; [| lia| rewrite Es; unfold UNIT; lia]. fold mr'. reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - repeat split; reflexivity.
    - pose proof (ia_ctx _ IA) as (C & _). exact C.
    - intros sc0 Hsc0. replace (sc0 =? 63) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Z.add_0_r. reflexivity.
    - intros sc0 v Hv. exact (ia_usage_keys _ IA sc0 v Hv). }
  split; [exact INV'|]. split.
  { apply (TF0_ctrl (hdr_havoc p st4)); [reflexivity| reflexivity|]. apply TF0_hdr_havoc. apply (TF0_ctrl st3); [reflexivity| reflexivity| exact TF]. }
  split; [exact MR'g|]. split; [rewrite Egroups, lookup_insert_eq; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Es| exact RU].
Qed.
End CREATE63.
