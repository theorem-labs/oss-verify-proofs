(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeI5.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 438 lines of code is new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import RefDeflateDictM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import RefDeflSafeG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import RefDeflSafeW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import RefDeflSafeL1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import RefDeflSafeFBT.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import RefDeflSafeLW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import RefDeflSafeLW0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflSafeI5 () := KReplay.lz_vm "#$S%C99OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit1Z=RefDeflSafeI12DDI47Corelib4Init5Logic3and00I!t9iateRel3dwf!syl!u4'X00C!u619Datatypes3fst!t=b<!u5&State=d!s3%_state!uAd6ZIface4ZRet00!xDb?!w1,DictM6sd_finC!x/o7df_wrapC56Stdlib6ZArith6BinInt1Z2leK!wS+7Numbers7BinNums1Z03!sD=8positive02!sKG3C!xFn7ds!uN$!u2@2C!|578eq_ind_rI!sb?!xKc<FillWinModel6wf_wsr!uwo9ds_w_size!s|o<ds_hash!t#g!{E33SDK!syr5sdput!uwo8set!|?%!s{sstrm!s{oCset_match_availabl!xyp@!t-,length!t'o?set_prev!t&v=set_lookahead!t$o:set_insert!v'tblock_sta!t&q<!z9&!t#%!#8S:3ad!vGp;ds!tC,!#4Mq!xH+!#8I?1!ub=sub!#7/oMIN_MATCH!z%pc!z&%!#55q<!s}$next_!#?Oc!}'1!t#$avail!t$r7!yb%!#6:o;cs!tzx:cs!v{w8cs!xy%!#Im72eq00I!#Gw:4bool!#@\c7!t]&Ad!te-CheckK!tGA!#Ba83not!u$<6option!u&d5ZProg3blk!{Opds_window_bl!ut=!u;'2!#6Urprev_!uJr;ds_head!s~sBds_pending_buf!vO1!#JG<1!#7Eods_w_bits!#8`<pow!tAumas!vkp>!z7,size!uD=mul!#9%o!#J1&!vb$!t#w!vHs=!#L3'hif!#A'=div!wgslit_buf!#NUrC!|W2!t-s:ds_sym_en!#D5b!#Xo%7arr_len!|et!{g$!s|o7!#6R%!szs!#KBr>!xq1!t%b9TreeModel9tree_lens!wrsgz!uzs9ds_metho!zdj:Z_DEFLATED!tuo8ds_leve!#7,o!#Mi%ategy!}ZjZ_FIXED!#aQ=t!x+s!#SCt>ds!#WL%!#P|s8!u#%_!#WDpds_high_water!#6lmge!#J=9or!#cSd!x63status!v6slast_flush!#68zo!#SUp:!t%,!~Jsbi_vali!#6>sbi_buf!#pqb!#iS-5fw_wf!yzq;cs_total!#SPuadlerK!s{a!#u|51K!{tp!s3%!#te%1!zssgzindex!|us!#cKy?!#82'!#gTu!#SZ&!t/$!t$oB!u++!#kfw>!u/'!v2uC!u0$x_chain!t-vA!t-&lazy!w>u=ds_good!t$ynice!t$u?ds_dyn_ltree_fc!t&}dl!t&wd!u-~d!u-v=ds_bl_!u+v!t$/!u&ul!}N%ode!t$sd!t$x!#8c$!t%x;!t%%coun!#9co!#Tk%p!tzsheap!#Xar!s~+ma!#=bo8ds_dep!#8Dp;!#\S%nex!#HSsopt!vzs=!#LU%ic!t$s:!#>W&es!v~telf_blk!#U&;>pow_pos_nonneg!#P@74True00!sj<:pow!sf&C4!sJ&9micromega9SatDivModCZ_div!sP&!s,&!#s5<list02I!sw5:ZM!s1';!tX%!vG$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K5!sOK7!v+N1!wLB1I!sFA!w@76VarMap1t03!sD@1!sD@!xn7!sD,!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|35!sJF3!sJF4K!ulL!te77EnvRing5PExpr!|<F3Op2!tg8!sp2!z$>!vb$!t[F!t4F5!t~I5!spE7!$2s=N02!yG<8B!v}&!sH6!}<-CZ!sT$Checker_soundK!#`C7eq!vZ?bool01!t:A=!t:0!sR6!|f&4fi!tS4!t9-prod!#V~qzret_of_c!#;Eb!$Md'_OK".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma setdict_inner_S' : forall k t str m,
  setdict_inner (S k) t str m =
  (if negb (m - 1 =? 0) then setdict_inner k (fst (insert_string t str)) (str + 1) (m - 1)
   else (fst (insert_string t str), str + 1)).
Proof. intros. reflexivity. Qed.

Definition sd_fuel (f : nat) (t : deflate_state) : Prop :=
  cs_avail_in (ds_strm t) + 1 + (if MIN_MATCH <=? ds_lookahead t then 1 else 0) <= Z.of_nat f.

Section Loops.
  Variables ws hs wk : Z.
  Hypothesis Hwk : 0 <= wk /\ ws = 2 ^ wk.

  Lemma insert1_facts : forall (c : bool) u str,
    fw_wf ws hs u -> 0 <= str < 2 ^ 16 ->
    (c = true -> CHAIN u (str - 1) (str - 1)) ->
    let u' := fst (insert_string u str) in
    fw_wf ws hs u' /\ 0 <= ds_ins_h u' < 65536 /\ (c = true -> CHAIN u' str str)
    /\ ds_strm u' = ds_strm u /\ ds_lookahead u' = ds_lookahead u /\ ds_strstart u' = ds_strstart u
    /\ ds_insert u' = ds_insert u /\ ds_high_water u' = ds_high_water u /\ ds_window_size u' = ds_window_size u.
  Proof.
    intros c u str HW Hstr Hc u'. subst u'.
    pose proof (wf_hmask _ _ _ HW) as Vhm. pose proof (wf_hsr _ _ _ HW) as Lhs. pose proof (wf_hs _ _ _ HW) as Vhs.
    pose proof (wf_ws _ _ _ HW) as Vws. pose proof (wf_wmask _ _ _ HW) as Vwm. pose proof (wf_pl _ _ _ HW) as Vpl.
    pose proof (wf_hl _ _ _ HW) as Vhl. pose proof (wf_wsr _ _ _ HW) as Lws.
    assert (Hh : 0 <= update_hash u (ds_ins_h u) (arr_get (ds_window u) (str + (MIN_MATCH - 1))) <= ds_hash_mask u).
    { apply update_hash_range. rewrite Vhm. lia. }
    assert (HC : c = true -> CHAIN (fst (insert_string u str)) str str).
    { intros Ec. destruct (CHAIN_insert_string u str (str - 1) (str - 1) wk (Hc Ec)
                  ltac:(rewrite Vws; lia) ltac:(lia) ltac:(rewrite Vwm, Vws; reflexivity) ltac:(rewrite Vpl, Vws; reflexivity)
                  ltac:(rewrite Vhl, Vhs; reflexivity) ltac:(rewrite Vhm; lia) ltac:(rewrite Vhm, Vhs; reflexivity) ltac:(lia)) as [H _].
      replace (Z.max (str - 1) str) with str in H by lia. replace (Z.max (str - 1) (str - 1)) with (str - 1) in H by lia.
      apply (CHAIN_mono _ str (str - 1)); [lia | lia | exact H]. }
    revert HC. rewrite insert_string_fst. cbv zeta. intros HC.
    split.
    { destruct HW; constructor; dsred; try assumption; try lia.
      - rewrite arr_len_set. assumption.
      - rewrite arr_len_set. assumption.
      - intros i Hi. rewrite arr_get_set. destruct (_ && _); [apply wf_hb; rewrite Vhm in Hh; lia | apply wf_pb; exact Hi].
      - intros i Hi. rewrite arr_get_set. destruct (_ && _); [apply wrap16_range | apply wf_hb; exact Hi]. }
    split; [dsred; rewrite Vhm in Hh; lia|].
    split; [exact HC|].
    dsred. repeat split; reflexivity.
  Qed.

  Lemma inner_facts : forall (c : bool) k u str m,
    k = Z.to_nat m -> 1 <= m -> 0 <= str -> str + m <= 2 ^ 16 ->
    fw_wf ws hs u -> 0 <= ds_ins_h u < 65536 ->
    (c = true -> CHAIN u (str - 1) (str - 1)) ->
    let r := setdict_inner k u str m in
    fw_wf ws hs (fst r) /\ 0 <= ds_ins_h (fst r) < 65536 /\ (c = true -> CHAIN (fst r) (str + m - 1) (str + m - 1))
    /\ snd r = str + m
    /\ ds_strm (fst r) = ds_strm u /\ ds_lookahead (fst r) = ds_lookahead u /\ ds_strstart (fst r) = ds_strstart u
    /\ ds_insert (fst r) = ds_insert u /\ ds_high_water (fst r) = ds_high_water u /\ ds_window_size (fst r) = ds_window_size u.
  Proof.
    intros c k. induction k as [|k IH]; intros u str m Hk Hm Hstr Hsm HW Hih Hc r; subst r; [lia|].
    rewrite setdict_inner_S'.
    pose proof (insert1_facts c u str HW ltac:(lia) Hc) as F. cbv zeta in F.
    destruct F as (W1 & I1 & C1 & E1 & E2 & E3 & E4 & E5 & E6).
    set (u1 := fst (insert_string u str)) in *.
    destruct (Z.eqb_spec (m - 1) 0) as [M|M]; cbn [negb].
    - cbn [fst snd]. replace (str + m - 1) with str by lia. replace (str + m) with (str + 1) by lia.
      split; [exact W1|]. split; [exact I1|]. split; [exact C1|]. split; [reflexivity|].
      split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|]. split; [exact E5 | exact E6].
    - pose proof (IH u1 (str + 1) (m - 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) W1 I1
                    ltac:(intros Ec; replace (str + 1 - 1) with str by lia; exact (C1 Ec))) as R. cbv zeta in R.
      destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10).
      replace (str + 1 + (m - 1) - 1) with (str + m - 1) in R3 by lia. replace (str + 1 + (m - 1)) with (str + m) in R4 by lia.
      rewrite E1 in R5. rewrite E2 in R6. rewrite E3 in R7. rewrite E4 in R8. rewrite E5 in R9. rewrite E6 in R10.
      split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
      split; [exact R5|]. split; [exact R6|]. split; [exact R7|]. split; [exact R8|]. split; [exact R9 | exact R10].
  Qed.

  Definition sd_trip (t : deflate_state) : deflate_state :=
    let n := ds_lookahead t - (MIN_MATCH - 1) in
    let r := setdict_inner (Z.to_nat n) t (ds_strstart t) n in
    set_lookahead (set_strstart (fst r) (snd r)) (MIN_MATCH - 1).

  Lemma sd_trip_facts : forall (c : bool) t,
    fw_wf ws hs t -> 0 <= ds_ins_h t < 65536 -> MIN_MATCH <= ds_lookahead t ->
    (c = true -> CHAIN t (ds_strstart t - 1) (ds_strstart t - 1)) ->
    let t1 := sd_trip t in
    fw_wf ws hs t1 /\ 0 <= ds_ins_h t1 < 65536 /\ (c = true -> CHAIN t1 (ds_strstart t1 - 1) (ds_strstart t1 - 1))
    /\ ds_strm t1 = ds_strm t /\ ds_lookahead t1 = MIN_MATCH - 1
    /\ ds_insert t1 = ds_insert t /\ ds_high_water t1 = ds_high_water t /\ ds_window_size t1 = ds_window_size t.
  Proof.
    intros c t HW Hih Hl Hc t1. subst t1. unfold sd_trip. cbv zeta.
    pose proof (wf_ins _ _ _ HW) as Vins. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_wsr _ _ _ HW) as Lws.
    unfold MIN_MATCH in *.
    pose proof (inner_facts c (Z.to_nat (ds_lookahead t - (3 - 1))) t (ds_strstart t) (ds_lookahead t - (3 - 1))
                  eq_refl ltac:(lia) ltac:(lia) ltac:(lia) HW Hih Hc) as R. cbv zeta in R.
    destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10).
    set (u := fst (setdict_inner _ _ _ _)) in *. rewrite R4.
    split.
    { destruct R1; constructor; dsred; try assumption; try lia. }
    split; [dsred; exact R2|].
    split; [intros Ec; dsred; replace (ds_strstart t + (ds_lookahead t - (3 - 1)) - 1) with (ds_strstart t + (ds_lookahead t - (3 - 1)) - 1) by lia;
            apply (CHAIN_same u); dsred; try reflexivity; exact (R3 Ec)|].
    dsred. rewrite R5, R8, R9, R10. repeat split; reflexivity.
  Qed.

  Lemma setdict_outer_S' : forall f t,
    setdict_outer (S f) t = (if MIN_MATCH <=? ds_lookahead t then setdict_outer f (fill_window (sd_trip t)) else t).
  Proof. intros f t. rewrite setdict_outer_S. reflexivity. Qed.

  Section Outer.
    Variable P : deflate_state -> Prop.
    Hypothesis HPtrip : forall t, fw_wf ws hs t -> P t -> MIN_MATCH <= ds_lookahead t -> fw_wf ws hs (sd_trip t) /\ P (sd_trip t).
    Hypothesis HPfw : forall t, fw_wf ws hs t -> P t -> ds_lookahead t < MIN_LOOKAHEAD -> P (fill_window t).

    Lemma setdict_outer_P : forall f t, fw_wf ws hs t -> P t -> sd_fuel f t ->
      let t' := setdict_outer f t in fw_wf ws hs t' /\ P t' /\ ds_lookahead t' < MIN_MATCH.
    Proof.
      induction f as [|f IH]; intros t HW HP Hf t'; subst t'.
      - exfalso. unfold sd_fuel in Hf. pose proof (wf_ai _ _ _ HW). destruct (_ <=? _); cbn in Hf; lia.
      - rewrite setdict_outer_S'. unfold sd_fuel in Hf.
        destruct (Z.leb_spec MIN_MATCH (ds_lookahead t)) as [GE|LT]; [| split; [exact HW | split; [exact HP | exact LT]]].
        destruct (HPtrip t HW HP GE) as [HW1 HP1].
        assert (L1 : ds_lookahead (sd_trip t) = MIN_MATCH - 1 /\ ds_strm (sd_trip t) = ds_strm t).
        { unfold sd_trip. cbv zeta. dsred.
          pose proof (proj1 (setdict_inner_eq (Z.to_nat (ds_lookahead t - (MIN_MATCH - 1))) t (ds_strstart t) (ds_lookahead t - (MIN_MATCH - 1)))) as E.
          rewrite E. unfold sdput3. dsred. split; reflexivity. }
        destruct L1 as [L1 S1].
        pose proof (fill_window_facts ws hs (sd_trip t) HW1 ltac:(rewrite L1; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia)) as F.
        cbv zeta in F. destruct F as (HW2 & _ & _ & HL2 & HA2 & _).
        pose proof (HPfw (sd_trip t) HW1 HP1 ltac:(rewrite L1; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia)) as HP2.
        apply (IH _ HW2 HP2). unfold sd_fuel. rewrite HA2, S1. rewrite L1 in HL2 |- *.
        replace (if MIN_MATCH <=? ds_lookahead t then 1 else 0) with 1 in Hf by (symmetry; destruct (Z.leb_spec MIN_MATCH (ds_lookahead t)); [reflexivity | lia]).
        destruct (Z.leb_spec MIN_MATCH (ds_lookahead (fill_window (sd_trip t)))); unfold MIN_MATCH in *; lia.
    Qed.
  End Outer.

  Lemma sd_trip_FWX : forall t, fw_wf ws hs t -> FWX t -> MIN_MATCH <= ds_lookahead t -> fw_wf ws hs (sd_trip t) /\ FWX (sd_trip t).
  Proof.
    intros t HW X Hl.
    pose proof (sd_trip_facts true t HW (fx_insh _ X) Hl (fun _ => fx_chain _ X)) as R. cbv zeta in R.
    destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8).
    split; [exact R1|]. constructor.
    - exact (R3 eq_refl).
    - exact R2.
    - rewrite R6, (wf_ws _ _ _ R1). rewrite <- (wf_ws _ _ _ HW). exact (fx_ins _ X).
    - rewrite R7, R8. exact (fx_hw _ X).
    - rewrite R4. exact (fx_ad _ X).
  Qed.

  Lemma setdict_outer_FWX : forall f t, fw_wf ws hs t -> FWX t -> sd_fuel f t ->
    let t' := setdict_outer f t in fw_wf ws hs t' /\ FWX t' /\ ds_lookahead t' < MIN_MATCH.
  Proof.
    apply (setdict_outer_P FWX sd_trip_FWX).
    intros t HW X Hl. exact (proj1 (fill_window_FWX ws hs wk Hwk t HW X Hl)).
  Qed.

  Lemma sd_trip_FWX0 : forall t, fw_wf ws hs t -> FWX0 t -> MIN_MATCH <= ds_lookahead t -> fw_wf ws hs (sd_trip t) /\ FWX0 (sd_trip t).
  Proof.
    intros t HW X Hl.
    pose proof (sd_trip_facts false t HW (fx0_insh _ X) Hl ltac:(intros E; discriminate E)) as R. cbv zeta in R.
    destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8).
    split; [exact R1|]. constructor.
    - exact R2.
    - rewrite R7, R8. exact (fx0_hw _ X).
  Qed.

  Lemma setdict_outer_FWX0 : forall f t, fw_wf ws hs t -> FWX0 t -> sd_fuel f t ->
    let t' := setdict_outer f t in fw_wf ws hs t' /\ FWX0 t' /\ ds_lookahead t' < MIN_MATCH.
  Proof.
    apply (setdict_outer_P FWX0 sd_trip_FWX0).
    intros t HW X Hl. exact (fill_window_FWX0 ws hs t HW X Hl).
  Qed.
End Loops.

Lemma bytes_okP_zskipn : forall k l, bytes_okP l -> bytes_okP (zskipn k l).
Proof.
  intros k l H. unfold zskipn, bytes_okP in *. rewrite Forall_forall in H |- *. intros x Hx. apply H.
  rewrite <- (firstn_skipn (Z.to_nat k) l). apply in_app_iff. right. exact Hx.
Qed.

Lemma zlength_zskipn' : forall (l : list Z) k, 0 <= k <= zlength l -> zlength (zskipn k l) = zlength l - k.
Proof. intros l k Hk. unfold zskipn, zlength in *. rewrite length_skipn. lia. Qed.

Lemma head_cleared : forall s h, arr_len (ds_head s) = ds_hash_size s -> 0 <= h < ds_hash_size s ->
  arr_get (arr_fill (arr_set (ds_head s) (ds_hash_size s - 1) NIL) 0 (ds_hash_size s - 1) 0) h = 0.
Proof.
  intros s h Hhl Hh. rewrite arr_get_fill. unfold arr_inb. rewrite arr_len_set, Hhl.
  destruct (Z_lt_le_dec h (ds_hash_size s - 1)).
  - replace ((0 <=? h) && (h <? 0 + Z.max 0 (ds_hash_size s - 1)) && ((0 <=? h) && (h <? ds_hash_size s))) with true
      by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia). reflexivity.
  - replace ((0 <=? h) && (h <? 0 + Z.max 0 (ds_hash_size s - 1)) && ((0 <=? h) && (h <? ds_hash_size s))) with false
      by (symmetry; apply andb_false_iff; left; apply andb_false_iff; right; apply Z.ltb_ge; lia).
    replace h with (ds_hash_size s - 1) by lia. rewrite arr_get_set_same by (rewrite Hhl; lia). reflexivity.
Qed.

Lemma sd_split_cases : forall w s2 dict s3 dict',
  sd_split w s2 dict = (s3, dict') ->
  s3 = (if (ds_w_size s2 <=? zlength dict) && (w =? 0) then sd_clear s2 else s2)
  /\ (dict' = dict \/ (ds_w_size s2 <= zlength dict /\ dict' = zskipn (zlength dict - ds_w_size s2) dict)).
Proof.
  intros w s2 dict s3 dict' E. unfold sd_split in E.
  destruct (Z.leb_spec (ds_w_size s2) (zlength dict)) as [Le|Gt]; cbn [andb] in *.
  - destruct (w =? 0); apply pair_equal_spec in E; destruct E as [E1 E2]; subst s3 dict'.
    + split; [reflexivity | right; split; [exact Le | reflexivity]].
    + split; [reflexivity | right; split; [exact Le | reflexivity]].
  - apply pair_equal_spec in E; destruct E as [E1 E2]; subst s3 dict'. split; [reflexivity | left; reflexivity].
Qed.

Lemma sd_s2_facts : forall s zc dict, DD s -> zstrm_okP (zc_strm zc) -> bytes_okP dict ->
  let s2 := sd_s2 (set_strm s (cstrm_of_call zc)) dict in
  dwf s2 /\ SDK s s2 /\ ds_wrap s2 = 0 /\ ds_lookahead s2 = ds_lookahead s /\ ds_ins_h s2 = ds_ins_h s /\ ds_high_water s2 = ds_high_water s
  /\ ds_window_size s2 = ds_window_size s /\ ds_insert s2 = ds_insert s
  /\ ds_head s2 = ds_head s /\ ds_prev s2 = ds_prev s /\ ds_strstart s2 = ds_strstart s /\ ds_hash_size s2 = ds_hash_size s
  /\ ds_w_size s2 = ds_w_size s /\ ds_w_mask s2 = ds_w_mask s
  /\ 0 <= cs_adler (ds_strm s2) < 2 ^ 64 /\ 0 <= cs_total_in (ds_strm s2) < 2 ^ 64.
Proof.
  intros s zc dict [D X] (Ht1 & Ht2 & Had & Hdt) Hb s2. subst s2.
  assert (Hadl : 0 <= adler32_upd (zs_adler (zc_strm zc)) dict < 2 ^ 64).
  { apply adler32_upd_range. intros b Hin. unfold bytes_okP in Hb. rewrite Forall_forall in Hb. exact (Hb b Hin). }
  unfold sd_s2, set_strm. cbn [ds_wrap ds_strm]. destruct (ds_wrap s =? 1); dsred; unfold cstrm_of_call; cbn [cs_adler cs_total_in].
  all: split; [destruct D; constructor; dsred; try assumption; lia|].
  all: split; [unfold SDK, sdput; dsred; destruct s; reflexivity|].
  all: repeat (split; [reflexivity|]).
  all: split; [first [exact Hadl | exact Had] | exact Ht1].
Qed.

Lemma sd_clear_facts : forall t, dwf t -> ds_lookahead t = 0 ->
  let t' := sd_clear t in
  dwf t' /\ SDK t t' /\ ds_wrap t' = ds_wrap t /\ ds_lookahead t' = 0 /\ ds_ins_h t' = ds_ins_h t /\ ds_high_water t' = ds_high_water t
  /\ ds_window_size t' = ds_window_size t /\ ds_insert t' = 0 /\ ds_strstart t' = 0 /\ ds_strm t' = ds_strm t
  /\ (forall BH BP, CHAIN t' BH BP).
Proof.
  intros t D Hl t'. subst t'. pose proof (df_hl _ D) as Hhl. pose proof (dwf_sizes t D) as (Sw & Sh & _).
  unfold sd_clear, clear_hash. dsred.
  split. { destruct D; constructor; dsred; try assumption; try lia.
           - rewrite arr_len_fill, arr_len_set. assumption.
           - intros i Hi. rewrite (head_cleared t i Hhl Hi). lia. }
  split; [unfold SDK, sdput; dsred; destruct t; reflexivity|].
  repeat (split; [first [reflexivity | exact Hl]|]).
  intros BH BP. apply CHAIN_heads0. dsred. intros h Hh. apply head_cleared; [exact Hhl | exact Hh].
Qed.

Section SetDict.
  Variable s : deflate_state.
Variable zc : ZCall.
Variable dict : list Z.
  Hypothesis HDD : DD s.
  Hypothesis Hz : zstrm_okP (zc_strm zc).
  Hypothesis Hb : bytes_okP dict.
  Hypothesis Hlen : 0 < zlength dict < 2 ^ 32.

  Let s0 : deflate_state := set_strm s (cstrm_of_call zc).

  Lemma sd3_facts : forall s3 dict', sd_bad s0 = false ->
    sd_split (ds_wrap s0) (sd_s2 s0 dict) dict = (s3, dict') ->
    dwf s3 /\ SDK s s3 /\ ds_wrap s3 = 0 /\ ds_lookahead s3 = 0
    /\ ds_ins_h s3 = ds_ins_h s /\ ds_high_water s3 = ds_high_water s /\ ds_window_size s3 = ds_window_size s
    /\ ds_insert s3 <= ds_w_size s
    /\ (dmode s <> 0 -> CHAIN s3 (ds_strstart s3 - 1) (ds_strstart s3 - 1))
    /\ 0 <= cs_adler (ds_strm s3) < 2 ^ 64 /\ 0 <= cs_total_in (ds_strm s3) < 2 ^ 64
    /\ bytes_okP dict' /\ 0 <= zlength dict' <= zlength dict
    /\ (ds_wrap s = 1 -> ds_status s = INIT_STATE).
  Proof.
    intros s3 dict' Hbad E. pose proof HDD as [D X]. pose proof (dwf_sizes s D) as (Sw & Sh & _).
    unfold sd_bad in Hbad. change (ds_wrap s0) with (ds_wrap s) in Hbad. change (ds_status s0) with (ds_status s) in Hbad.
    change (ds_lookahead s0) with (ds_lookahead s) in Hbad.
    apply Bool.orb_false_iff in Hbad as [Hbad Hl0]. apply Bool.orb_false_iff in Hbad as [Hw2 Hw1].
    apply Bool.negb_false_iff in Hl0. apply Z.eqb_eq in Hl0. apply Z.eqb_neq in Hw2.
    assert (Hw1' : ds_wrap s = 1 -> ds_status s = INIT_STATE).
    { intros W1. rewrite W1 in Hw1. cbn [Z.eqb Pos.eqb andb] in Hw1. apply Bool.negb_false_iff in Hw1. apply Z.eqb_eq in Hw1. exact Hw1. }
    change (ds_wrap s0) with (ds_wrap s) in E.
    apply sd_split_cases in E. destruct E as [E1 Ed].
    pose proof (sd_s2_facts s zc dict HDD Hz Hb) as F2. cbv zeta in F2. fold s0 in F2.
    set (s2 := sd_s2 s0 dict) in *.
    destruct F2 as (D2 & K2 & W2 & L2 & I2 & H2 & Z2 & N2 & Ehd & Epv & Ess & Ehs & Ews & Ewm & A2 & Ti2).
    rewrite Hl0 in L2.
    assert (Hd' : bytes_okP dict' /\ 0 <= zlength dict' <= zlength dict).
    { rewrite Ews in Ed. destruct Ed as [-> | [Le ->]]; [split; [exact Hb | lia]|].
      split; [apply bytes_okP_zskipn; exact Hb | rewrite zlength_zskipn' by lia; lia]. }
    destruct ((ds_w_size s2 <=? zlength dict) && (ds_wrap s =? 0)); subst s3.
    - pose proof (sd_clear_facts s2 D2 L2) as F3. cbv zeta in F3.
      destruct F3 as (D3 & K3 & W3 & L3 & I3 & H3 & Z3 & N3 & S3 & T3 & C3).
      split; [exact D3|]. split; [exact (SDK_trans _ _ _ K2 K3)|]. split; [rewrite W3; exact W2|]. split; [exact L3|].
      split; [rewrite I3; exact I2|]. split; [rewrite H3; exact H2|]. split; [rewrite Z3; exact Z2|].
      split; [rewrite N3; lia|].
      split; [intros _; apply C3|].
      rewrite T3. split; [exact A2|]. split; [exact Ti2|]. split; [exact (proj1 Hd')|]. split; [exact (proj2 Hd') | exact Hw1'].
    - split; [exact D2|]. split; [exact K2|]. split; [exact W2|]. split; [exact L2|]. split; [exact I2|]. split; [exact H2|]. split; [exact Z2|].
      split; [rewrite N2; exact (dx_ins _ X)|].
      split; [intros Hm; rewrite Ess; apply (CHAIN_same s); try assumption; exact (dx_chain _ X Hm)|].
      split; [exact A2|]. split; [exact Ti2|]. split; [exact (proj1 Hd')|]. split; [exact (proj2 Hd') | exact Hw1'].
  Qed.
End SetDict.

Section Fin.
  Variable s : deflate_state.
Variable T : deflate_state.
Variable wrap : Z.
Variable saved : cstrm.
  Hypothesis HDD : DD s.
  Hypothesis Hk : SDK s T.
  Hypothesis HW : fw_wf (ds_w_size s) (ds_hash_size s) T.
  Hypothesis HX0 : FWX0 T.
  Hypothesis HCT : dmode s <> 0 -> CHAIN T (ds_strstart T - 1) (ds_strstart T - 1).
  Hypothesis HLT : ds_lookahead T < MIN_MATCH.
  Hypothesis Hwrap : wrap = ds_wrap s.

  Lemma fin_dwf : dwf (fst (sd_fin wrap saved T)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_RefDeflSafeI5 ()) [] "#%0pp%1p%2p%3p%4p%5p'2p'3p,3HDDg0000p,1sO1g001@S10g001[S11!s<+2nS12!s4%Q11g004@S13g004]S14g0069S15g007Fp,4wrapp,5savedp,1TO3O3O1S16f0Q!s{'Q!sv'g008\p,1sf1O2Q!tJ$:1S17g00:Mg00:kS18g00;PS19O1O1S1:g00<5S1;!sh%O2Q17Q!s4'g00=IS1<Q18Q!sW'=O2O2S1>g00=gS1?g00>ES1@!s[+Q1@Q10!sm$:f0!sw$f0Q!s^%i201zpB0120f0!uT,HwrapO6!s]+!s@&!sb$!s2&!sg&g00>cg00@6S1A!ts+ALS1B!s4%p,1Tp,2HWO4!su'!u5%!s%;!uM&C!s,%DO1S1EO1S1F!s7%GO1S1HO1Q!t='O2S1I!s~$!s7&!t/:HO1!s$,S1JO1S1K!vZ%Lp,2Hkg00Bep,1s!xE$2Q1?Q!xm$D8!s;,S1MQ14!y=%EMS1Ng00FbS1Og00H7S1Pg00IWS1Qg00K4S1Rg00LPS1Sg00MjS1Tg00OAS1Ug00P]S1Vf0g00R6S1Wg00RSS1Xf0!va$SkS1Yf0O1!tq%ZQ1XQ1Z!ue%[Q1YQ1[O1!wF$UDS1\!s0%bS1]g00V?S1^!u}$9!sW%_O2Q!s'%\O2S1`g00WUS1ag00XlS1bg00ZES1cg00[_S1dQ1`!tS$]3S1e!{T'!t=&^KS1f!s:2_bS1g!s:/O2!yI+O1i211T!y{$1!|1&Q11Q1NQ1OQ1PQ1QQ1RQ1SQ1TQ1UQ1VQ1MQ1W!ug$MO1!ub$M!u~'h!s=$h!uM%i!sB$i!|4%\!uZ+!u_,jQ1aQ1bQ1cQ1dQ1jO1Q!uF1Q!uA1Q!u<<S1kO1S1lf5g00a7S1mg00aQS1ng00b1S1o!{c+cJS1pO3g00cjS1qQ!sQ$dCS1rg00deS!sM&enS1t!s[+gHS1uQ!{6$3O1Q!s]$Q1rQ!sE'jS1v!{E'!sN>iBS1w!sNFjZS1x!sN7!}X&g00l9S1yQ!}>'zg00l^S1{!#4E/{!}$-y!s%'!}w&|O1S1}O1S1~O2S20O2!tQ$@Q!#3-,n4S21Q1=!sp+O2S22O3!sP%g00nQS23!t3']!~A1!{B%24!sU-ogS25!t+'11BS26!t+$!#31+27O3!#463!u'+28!s,%9g011_S2:!ud/!s4'!s_$DO1S2;O2S2<!uO,!#5I%Q!uJ%!sd,S2=!ts,138S2>!uJ-B!uJ5?!sU-4QS2@!uJ+5kS2A!s]$W!t_-^O2!se/B!s8$S2C!sm-6HS2D!tn01]!uI1!sc&EO2S2F!s`-7cS2G!s`'6Q!sl+1<!y4$S2HO2S2I!sX-9CS2J!sX,1]!s[1!t7$!yJ'!w?&KO!xe-1:ZS2L!s1%;hS2M!wM+!x,%!w4$!sG'=>S2N!wn,!xY'!sM3>RS2O!sM,B!sM:?fS2P!t=,IO3g01AAS2Q!u7'!tq&BTS2R!s:'\!u2-CjS2S!wv+E@S2T!z1,\g01FQS2U!tX,7Q!s4'Q1zO2O2!sR/GfS2V!sR0V!t%+I>S2W!sW%>!sZ+Q1X!sU'g01JLS2X!s9+!xf'<Q1EO1S2YO2S2Z!tA3JhS2[!tA0!s4&!t%-!~]&\Q1Y!sP/1W!t:,!s@-27!t01L>S2\!sD,XQ!s4'Q!t\5MYS2]!sR0]!sR<NnS2^!sR0^!uo4FO1S2_O2S2`!se%!#AR'\f0O2S2aQ2Xf0!u&$O2S2b!t//PHS2c!yD$!zP&f1O3S2d!t<&d!t0$GO1S2eO2O2pB1000i221ipB112!t<'!t2'!#4E+O2S2f!x2,!t3&N!t3/g!t3&g!#4f&J!|G%h!t8,!t39B!t3/i!t34O!t3/j!t3&jQ!s~D2I!wE0!su'P!su/k!su&kQ!v//!su%g01QVS2l!|F+R0S2m!yS'<!#7>&!s++!#3-%nO1S2o!#CK%2pO3Q!si'Q!sd0y!#8&&|!sP%q!s,%r!sWA!sM%O1S2s!~x,!tc;!sX%!tZ&!s$'S2tO3O2!v:/:g01SFS2u!zY+17Q!s4'Q1<Q!uK%v!{53T`S2w!sZ,!s?,V;S2x!ss/1WQ!sP'Q!s@-!wi%!sb&!se,WRS2y!tZ0!s4&Q2;!tR3XjS2z!sw,XQ!s4'!#;&&;O2S2{!t6%p,2HWg01Z@S2|!#=B,!#J$,O3Q!sA;Q1lf0!#<8&A!sS$1!#7u/L!#7Q-!}9%T!#3f&!ws+5!s_&!#8w2!|\%!sV%!#8r43!s\'!#?3'!ti%T!tr-O!#>v-9!s?/!wJ%!#>;'!|H$!tJ1O!tJ,!#9o3>!tJ'?!#8u,Q2@!uU,X!s4+Q2Y!}+2[!t$,7!s4+!#7+$!s=$O!#7P/!s9$S2}!yK&!sM'!sC0~!#7V0!#7C$!tX,!s4&!#6}2!#7>$!sM,]!sM;^!sM0!s4&Q!#74&!ty%fQ1!#Sb$1O1S30!sf/1e!sB0!sn&3!t7,!uO$30Q!sA%!wE$1g!sZ02O2S33!{N1[T!sI04!s}&4!tg+!tN+;!vH+35!s:$!s7&!#Rn%!yT'!s<+!#@~%!#>@/\l!t<06!t<&6!t<&S37!#6$$!ss4=O3Q!sC,@Q!#:=,Q!#:8,T!#7#%38!t$&8!#7#5!sT$!#9k8!sf+9!sf&9!#8^9!#9F9!sf+:!sf&:!#9FD33O!#9F532!so%;!so&;!#9@8^AQ1kp+01R!vQ$nQ1o!#Pn=g01_T!#7~+!#:R&Q!#Fd+!#6K2!wI,!#Cz&g01a!#\G%Q!#Cu&!#7{,!#57'!#M8&!#L4'!wg'Q!#Ko&!w9+!vZ+!|L,!#3[+!#Hw&!#JX'!#J2,bG!sU%g01cb!s1+e>!sG+f!~F+!s/'!}}+!~X'g01h7!s1+i!u\,k!#^Y&!#E|'!#EY,lP!s1+mj!s1+o!#Ic%g020`!s1+2<!s1+3X!s1+54!s1+6N!s1+7h!s1+9B!s1+:\!s1+<7!s1+=O!s1+>c!s1+@!#^p'2A!we+!tf,B!t/&Q!#Kn&g02D!vp+2EW!s1+G!#`b&!#6['!#;I+!#;~'!#4u%g02HH!s:&!#U2&Q!#Tf+!#TG'!yl+!~c'rS3<!#XA%3<!w\$!s-$!~k%=!s=$=!#3z$>!sB$>!#8@$!#XA53?!#XA/3?O!#XA\3@O1Q1pO3e!|d-k!s:'p+01Q!#VW0Q1tQ!s[%!#VQ+e!sI5!sj%!sI-p+01P!sN3v!sqEv!sq9O!sN3w!sqEw!sq9N!sN3x!sqEx!sq9M!#52&zQ1{!sl$S3A!#:P$3AQ1~O2O2e!sJ01kO1S3B!sJ&B!sJ'p+0!#AB'1A!sp&C!#Bo%3AO2!ww'!sE$!sk%D!sE'B!sE$p+01K!#?g&3!uI&]Q3C!#TN+!sk,23!uG&]Q3D!sG0p+01J!sL'5!sm%!#Yh$3CO2S3E!sk-5!sk%!sE&DO2S3F!si&I!ul&29Q2:!uF&G!ul&G!#Ek%e!sJ0!uK%H!sJ&H!sJ'p+01H!uq'B!sp&I!uq'G!v80B!sk&J!sE'H!uI+G!u&'>!v8,I!v88>!v8,J!v84F!sL'@!v8&!#ZV&3G!#ZP1!s5$!s}-@!vJ&!sW+H!sW:p+01E!s\'D!ug&K!#Z~+3G!td-!t0/D!ut&L!sR-H!sR2p+01D!sW'G!xL+3KQ2HO2S3M!sv-G!xL+3L!sE&N!si&C!sJ'J!y7,]Q3K!uD-!#[D$!ss+J!yA,]Q3L!sO5fI!sQ'!#J%%!up&OO2Q!z30!sE'!uc%PO2Q!z3$fG!sG1N!sf&QO2Q3C!sf4N!sf&RO2Q3DO3efC!sG1O!sf&SO2Q3I!sf4O!sf&TO2Q3JO3ef~!sG1P!sf&UO2Q!vu0!sE'!sf%VO2Q!vu$f}Q2Q!sZ$eQ2Q!sD$ef|!s['R!zt&\!so-R!zg&\O3ef{!s<'S!wX&T!sP-S!wC&TO3efz!#Bn,U!ts&W!}+&W!#]E%e!sJ0!tx%X!sJ&X!sJ'fy!sL-V!sp&Y!sL&YQ!#]^$!sp/V!sp&Z!sJ&Z!sJ'p+02!#^,':Q1;!ss&[!sO&[!#HW%e!sJ0!ss%\!sJ&\!sJ'g02I`S3]Q1=Q2EO2S3^Q2XQ1!sG%S3_!t]'E!#EV$1\Q2F!#ET,000S3`!sK&!sY%ag02JHS3bg02JdS3c!t&%f1O3pB0000i232HapB0123S3dQ3aQ3b!t6'!t'/!sF$eg02KHQ!#fQ&3f!sP'!#8e%1\!~y&!s<%C!tk3gQ!uT&!#h[+3hQ!uO,!#iX+!uU&=!sh3i!tp&!u@&!sW&!uF,!u@'j!u@1=!u@3k!tX'YO2S3l!tR-Y!tL,Z!tL3m!tL1Y!tF5n!tF1Z!tF3o!tF&!#my,3p!tL,!#o8,!tR&2!tR3q!tR0!sW'!tX5r!tX12!tX3s!ux'_O2S3t!ux-_!tL,`!tL3u!ux1_!tF5v!tF1`!tF3w!tF';O2S3x!tF-;!tF,{!tF3y!tF1;!tF5z!tF1{!tF3{p-0!s%+Q1@!s%5g02L9S3|g02LYS3}g02MES3~g02N1S40!sI%NZS41!s1%OCS42Q!s%4g02ObS43!#_j%44O1S45O1S46O1S47!xM$!su'PA!s-&j!tS$=O2Q!t,$Q44O2S48O3!s6'3O2S49O3O3g02QSS4:O2Q3|Q3}Q3~!sv%!sQ'7!t/'!s7'6!s735O2S4;Q!sv%O3Q4:O2g02R?S4<Q3}O1!t6&R_S4=!s7$g02S?S4>!se$!s+,g02S]S4?Q1@O1f7!sA/Q!s<+g02T;S4@Q1@f6O2S4AO4!sR,!sb,!sG$7O2O4O4O4f2!s8&!up$BO4f1!sY5!s6%!sM$!uJ$Cf4!sE'!sl%g02TYS4D!s9$g02U7S4Eg02U[S4F!s;'VFS4Gg02VeS4HQ4Hg02WES4Ig02WeS4JQ!sQ&Q4GQ!sG$Q!sB$XIS4K!sB7f9O6S4Lg02XmS4M!se:YQS4N!vb%Z<S4O!xp$!#gO$}!yS$2g02Z_S4Pg02[FS4QQ!y:&S4R!uP$[iS4SO7S4TO7Q1uQ4HO1Q4E!t>7Q!tU9Q!tP'\IS4U!vk$!tV%9O2S4VQ!td,!#w8$4WO3S4XQ!tb$\lS4Y!sZ$R!sO'|O2S4ZO3O4Q4S!tcaQ!uf&\O2S4[Q4PQ4W!s}KJ!t<V!t1%!wL/yQ!#|r$!up%\!tK&S4]!spB\!sp$V!sV&!t}]!yr9:O6S4^!tQBZ!tQ$!v_%KO2!tYd!wnE29O2!v`-yQ2nO1!tH+S4_!uF;;O6!tf~Q1z!tf/28!ta-`!ta;<!ta1!yd]X!zo'!sSAXg02]Og02^6!s6$Rg02^YQ1EO1!|Y+O7O8!s$/g02_7!s{,IO2S4ag02_Yf0f2g02`KQ1ng02`eS4bO!#g3$ng02aEf0f2O2Q4bO3dg02b!$<D$\f!t;$S4ci244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x3!s4$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__x6!s4$<i2=4__x7!s4$=i2>4__p!t0%>i2?4__p!t0%?i2@4__p!t0%@i2A4__p!t0%A!#>2CQ10f7Q17f6!#jQ'7Q1Wf1f2O2S4d!#Uy$f4!sA+\f!#ks-f8!s=$f8f!#gW&f<Q17f7!}'%!sO'29f9O2f>!s`,zf8O2f@!sq-Q1Wf7f8O2S4e!#A?$4e!#m^%!#AA-!s+D127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q20Q2<Q1IQ35!#h9,!#bO'!$0t'!#g}3!#f=&!#fX'fDfLfMfNfXp+01Wp+01[OBi2B7__arith!yV$Bi2C6__sat5!s6$Ci2D!s6%6!s6$Di2E!s6%7!s6$Ei2F!s6%8!s6$Fi2G!s6%9!s6$Gi2H7!s6$10!s7$Hi2I!s7&1!s7$Ii2J!s7&2!s7$Ji2K!s7&3!s7$Ki2L!s7&4!s7$Li2M!s7&!tt%Mi2N!s7&!tu%Ni2O!s7&!tv%O!#PP,~!xA%2~!xA&!#Pl,1X!#PC$4f!xe&f!sJ81kO1S4!$&W%4g!sJ+3^Q3`Q3dQ3eQ3fQ3gQ3hQ3iQ3jQ3kQ3lQ3mQ3nQ3oQ3pQ3qQ3rQ3sQ3tQ3uQ3vQ3wQ3xQ3yQ3zQ!#GJ,!|86!#EA2;!s/'8!#Du%Q4:O2Q!#Dn'Q!#Dg%Q!#Db3!#CF'6!s<;CO4!sC,!s=,A!#DG+!#D=66!#D=/4O2f6!#D:0Q!#D5%!#<vh8O6Q!#BWb!#8v&!#>j&S4h!#;PZ!#?{HW!#>Hc_Q4L!sd]`Q4^!#<IEh!uCBV!uC$!#F-$WQ4V!#;l7Q4aQ4c!}B$!}{%!}p%!#9X$!#9P$8!#:6$!#:-$!#9~$!#9v$!#9`$!#9X$!#9P$!#9??0f6Q17f5!#9<-\!$S-%!s3&6!#8y$6f3!#8h06O2f:!#8h-6O2f<!s`/5!s`%5Q1Wf6f5O2!#8cG!#8WH!#8Q/!#8K'!#8HA!#8?'!$'92fDfMfN!#8;,>!w8$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$OQ10Q!$+e%!#9h&2~!#`B2[!#6T%i!wT%4iQ4f!sJ5!#6T$j!sJ&jQ4g!#6Tu!#5j&!#5h+!#4C$!#4=+!#3$E[!#Dx'!{;9!#8x&\O2S4kf!#;@$!w?s4ke!t6'Y!v~&l!vq$!s:'!vn%m!vau!|y+!vj4!#8A,2O2f1Q4B!#88E!#H]@!w8$!#R81y!#p_'S4n!#Q>3!sv@U!s|'[O3!t%$!sf'!#4RN!#3t,7Q1Wf0f1O2!#Ev%2!#F9+Q4d!#|z$!s@%3!#32/!~r2!$C=,!#CC5LO!t`%!}tt!$=z$~!tu&7!yW'WQ4fQ4l!#pE$!s:,gQ4m!#p:$2ef=!}t-\!z@&o!#AJ%o!#An42\!zP&p!sJ&p!sJ'f<!sL-]!sp&q!sL&q!sp6]!sp&r!sJ&r!sp+;!sL-^!sp&s!sL&s!$5\%!sp/^!sp&t!sJ&t!sJ'f3!#9B$!$3M+EO!$3M6Of1O3S4u!sf&u!$3M5e!sp3F!sp8P!sp%v!sp&v!sp7f!$533C!sr8Q!sr%w!sr&w!$5|5!td4D!sp8R!sp%x!sp&x!sp7f1!sr3!$I973S!sr%y!sr&y!tdGJ!sp8T!sp%z!sp&z!td8m!sr3M!sr8U!sr%{!sr&{!x0GN!sp8V!sp%|!sp&|!x08l!$JE-!z`&}Q!$K704}Q!$Jo04}Q!$JW,4}Q!$J'+e!sv0!{4%~!sv3~!sv3~!sv0~!sv/fk!uO':Q2u!tp%5!$lL$Q50Q!$Jm$e!sJ0!tD$51!sJ&1!sJ'fj!vA-!$09$S5!vW1!$/\$S53!#61'52Q!s4$!wt%!}d1!$0Z$S54!sj2!s<%5!sj,4Q!s4$!wn%O2ef!$?5$!sY+y!tE&!#D6$Q56!$Kh2Q2z!sI&7!x<%57Q!$KT&e!sr3!tM%!#V}$Q58!sr7!sI%!$A+%59!sr,OZi2P5wf_ibpB012Pi2Q5wf_h!s5%Qi2R5wf_p!s5%Ri2S5wf_w!s5%Si2T6wf_ad!#Yv$Ti2U!s6%!#Z<$Ui2V7wf_wrap!s7$Vi2W5wf_ti!s5$Wi2X8wf_inlen!s8$Xi2Y5wf_a!sG%Yi2Z5wf_n!s5%Zi2[!tk$w!s5$[i2\!u1$h!s5$\i2]5wf_ms!s5$]i2^5wf_sl!s5$^i2_7wf_look!s7$_i2`6!tK$!sV%`i2a9wf_hshift!s9$ai2b8wf_hmas!s[%bi2c!tP$!s{%ci2d6!sZ$r!s6$di2e!sE$!sy%ei2f8wf_w!sf+fi2g!vn$!sf%gi2h6wf_ws!$tZ$hi2i!v~$!sE%ii2j!sE%!t,%ji2k!sE$!t,%kfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OLn300010!s'$1L112k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q!y_$l1!#al$li2m5df_b!x4%mi2n7df_pend!s7$ni2o5df_lf!s5$oi2p6df_st!#`H$pi2q!se$!z3%qi2r5d!z`+ri2s5d!z`+si2t5d!z`+ti2u!sS$!yH%ui2v5d!yH+vi2w5d!yH+wi2x5d!yH+xi2y7d!yH-yi2z6d!yH,zi2{;!tw$rstar!yJ%{i2|7d!{Z-|i2}!sL&ategy!s;$}i2~8df_leve!t<%~i309df_metho!v6$30i319df_gzhea!s9%1i325df_t!s[$32i33!v9$!s5%3i34!ud$!s5%4i35!v9$!s5%5i36!v9$!s5%6i379df_sym!wO&37i386!vj$!uW$38i396df_l!s6&9i3:9d!|1/3:i3;8d!|1-3;i3<!s8$size!s8$<i3=!s8$bit!so%=i3>6d!{^+3>i3?8d!|7-3?i3@!s8$!sl+@i3A!s8$!sl+Ai3B7!ut$k!x\$3Bi3C!s7&!xO$3Ci3D!s7&!wS$3Di3E!s7&!y$$3Ei3F!u|$tatu!s}%FfXfWfVfUfTfSfRfQfPfOfNfMfL!}#\Yn1!|}+Y113F13E13D13C13B13A13@13?13>13=13<13;13:13913813713613513413313213113012~12}12|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12mp,1Tf0O6i3G3Hk'pB213GQ11Q13Q14Q15g02bP!s1%!$Px=p,1TQ2~O2S5:Q1XQ5:O1O2S5;Q1YQ5;O!$I<:5<!$I</5<O!$I<\5=g02c0!sn$=O1g02dGO2O4O3O1S5>eQ5>eQ16ei3H3Lws!ua$Hi3I2Hw!s2$I!s+%i3J1X!xg$Ji3K1D!s1$K!w|$2n2!#5|%0012!s/&i3L1H!sa$Lo").
Qed.

  Lemma fin_DX : DX (fst (sd_fin wrap saved T)).
  Proof.
    pose proof HDD as [D X]. pose proof (dwf_sizes s D) as (Sw & Sh & Sl & _).
    pose proof (wf_ins _ _ _ HW) as Vins. pose proof (wf_look _ _ _ HW) as Vlook. unfold MIN_MATCH in HLT.
    pose proof Hk as Hk'. unfold SDK in Hk'.
    assert (EwszT : ds_window_size T = ds_window_size s) by (rewrite Hk' at 1; reflexivity).
    assert (EwsT : ds_w_size T = ds_w_size s) by (rewrite Hk' at 1; reflexivity).
    assert (EhsT : ds_hash_size T = ds_hash_size s) by (rewrite Hk' at 1; reflexivity).
    assert (EwmT : ds_w_mask T = ds_w_mask s) by (rewrite Hk' at 1; reflexivity).
    unfold sd_fin. cbv zeta. cbn [fst]. rewrite Hk'. unfold sdput. dsred.
    match goal with |- DX ?f => set (F := f) end.
    assert (Em : dmode F = dmode s) by reflexivity.
    assert (En : nsym F = nsym s) by reflexivity.
    constructor; rewrite ?Em, ?En.
    - exact (dx_cfg _ X).
    - subst F; dsred. exact (fx0_insh _ HX0).
    - subst F; dsred. lia.
    - subst F; dsred. unfold MIN_MATCH, MAX_MATCH. lia.
    - subst F; dsred. unfold MIN_MATCH, MAX_MATCH. lia.
    - subst F; dsred. left; reflexivity.
    - exact (dx_pm _ X).
    - exact (dx_matches _ X).
    - subst F; dsred. rewrite <- EwszT. exact (fx0_hw _ HX0).
    - intros _. subst F; dsred. unfold MIN_MATCH. split; lia.
    - intros _. subst F; dsred. reflexivity.
    - intros _. subst F; dsred. unfold MIN_MATCH. split; [lia|]. split; [intros H; discriminate H | intros H; exfalso; lia].
    - intros Hm0. subst F; dsred. destruct (dx_st0 _ X Hm0) as (A & B & C & D'). split; [reflexivity|]. split; [lia|]. split; [exact C | exact D'].
    - subst F; dsred. rewrite Hwrap. exact (dx_wrapneg _ X).
    - intros _. subst F; dsred. reflexivity.
    - exact (dx_sn _ X).
    - exact (dx_nsym _ X).
    - exact (dx_syms _ X).
    - exact (dx_hist _ X).
    - exact (dx_opt _ X).
    - exact (dx_stat _ X).
    - intros _. subst F; dsred. pose proof (dx_nsym _ X). lia.
    - exact (dx_tfc _ X).
    - exact (dx_tdl _ X).
    - exact (dx_depth _ X).
    - exact (dx_blc _ X).
    - intros Hm. apply (CHAIN_mono _ (ds_strstart T - 1) (ds_strstart T - 1)); [subst F; dsred; lia | subst F; dsred; lia |].
      apply (CHAIN_same T); [subst F; dsred; reflexivity | subst F; dsred; reflexivity
                            | subst F; dsred; symmetry; exact EhsT | subst F; dsred; symmetry; exact EwsT
                            | subst F; dsred; symmetry; exact EwmT | exact (HCT Hm)].
    - exact (dx_pout0 _ X).
    - exact (dx_biv _ X).
  Qed.

  Lemma fin_DD : DD (fst (sd_fin wrap saved T)).
  Proof. split; [exact fin_dwf | exact fin_DX]. Qed.
End Fin.

Section SetDictMain.
  Variable s : deflate_state.
Variable zc : ZCall.
Variable dict : list Z.
  Hypothesis HDD : DD s.
  Hypothesis Hz : zstrm_okP (zc_strm zc).
  Hypothesis Hb : bytes_okP dict.
  Hypothesis Hlen : 0 < zlength dict < 2 ^ 32.

  Theorem setdict_DD : DD (fst (deflateSetDictionary_m s zc dict)).
  Proof.
    pose proof HDD as [D X]. pose proof (dwf_sizes s D) as (Sw & Sh & _).
    assert (Hwk : 0 <= ds_w_bits s /\ ds_w_size s = 2 ^ ds_w_bits s) by (pose proof (df_wbits _ D); split; [lia | exact (df_wsize _ D)]).
    rewrite sdm_unfold. cbv zeta. set (s0 := set_strm s (cstrm_of_call zc)).
    destruct (deflateStateCheck s0) eqn:Hchk; [cbn [fst]; apply DD_set_strm; exact HDD|].
    destruct (sd_bad s0) eqn:Hbad; [cbn [fst]; apply DD_set_strm; exact HDD|].
    destruct (sd_split (ds_wrap s0) (sd_s2 s0 dict) dict) as [s3 dict'] eqn:E.
    pose proof (sd3_facts s zc dict HDD Hz Hb Hlen s3 dict' Hbad E) as F3. cbv zeta in F3.
    destruct F3 as (D3 & K3 & W3 & L3 & I3 & H3 & Z3 & N3 & C3 & A3 & Ti3 & Bd & Ld & Hw1).
    unfold sd_tail. set (s4 := sd_s4 s3 dict').
    pose proof K3 as K3'. unfold SDK in K3'.
    assert (Ews3 : ds_w_size s3 = ds_w_size s) by (rewrite K3' at 1; reflexivity).
    assert (Ehs3 : ds_hash_size s3 = ds_hash_size s) by (rewrite K3' at 1; reflexivity).
    assert (K4 : SDK s s4) by (eapply SDK_trans; [exact K3 | apply SDK_strm]).
    assert (HW4 : fw_wf (ds_w_size s) (ds_hash_size s) s4).
    { rewrite <- Ews3, <- Ehs3. change (ds_w_size s3) with (ds_w_size s4). change (ds_hash_size s3) with (ds_hash_size s4).
      apply dwf_fw_wf; subst s4; unfold sd_s4; dsred.
      - apply dwf_set_strm. exact D3.
      - rewrite W3. lia.
      - lia.
      - lia.
      - rewrite arr_len_of_list. lia.
      - exact Ti3.
      - exact A3.
      - intros i Hi. rewrite arr_len_of_list in Hi. apply bytes_okP_get; [exact Bd | exact Hi]. }
    assert (X04 : FWX0 s4).
    { constructor; subst s4; unfold sd_s4; dsred.
      - rewrite I3. exact (dx_insh _ X).
      - rewrite H3, Z3. exact (dx_hw _ X). }
    assert (X4 : dmode s <> 0 -> FWX s4).
    { intros Hm. constructor; subst s4; unfold sd_s4; dsred.
      - apply (CHAIN_same s3); try reflexivity. exact (C3 Hm).
      - rewrite I3. exact (dx_insh _ X).
      - rewrite Ews3. exact N3.
      - rewrite H3, Z3. exact (dx_hw _ X).
      - exact A3. }
    assert (L4 : ds_lookahead s4 = 0) by (subst s4; unfold sd_s4; dsred; exact L3).
    assert (Ai4 : cs_avail_in (ds_strm s4) = zlength dict') by (subst s4; unfold sd_s4; dsred; reflexivity).
    assert (L4' : ds_lookahead s4 < MIN_LOOKAHEAD) by (rewrite L4; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia).
    pose proof (fill_window_facts (ds_w_size s) (ds_hash_size s) s4 HW4 L4') as F5. cbv zeta in F5.
    destruct F5 as (HW5 & _ & _ & HL5 & HA5 & _).
    pose proof (fill_window_FWX0 (ds_w_size s) (ds_hash_size s) s4 HW4 X04 L4') as X05.
    assert (X5 : dmode s <> 0 -> FWX (fill_window s4)) by (intros Hm; exact (proj1 (fill_window_FWX (ds_w_size s) (ds_hash_size s) (ds_w_bits s) Hwk s4 HW4 (X4 Hm) L4'))).
    pose proof (fill_window_SDK s4) as K5.
    set (t5 := fill_window s4) in *.
    assert (Hf : sd_fuel (Z.to_nat (zlength dict' + 2)) t5).
    { unfold sd_fuel. rewrite HA5, Ai4, L4. rewrite Z2Nat.id by lia. rewrite L4 in HL5.
      destruct (MIN_MATCH <=? ds_lookahead t5); lia. }
    pose proof (setdict_outer_FWX0 (ds_w_size s) (ds_hash_size s) (ds_w_bits s) Hwk (Z.to_nat (zlength dict' + 2)) t5 HW5 X05 Hf) as R. cbv zeta in R.
    destruct R as (HWT & X0T & HLT).
    assert (HCT : dmode s <> 0 -> CHAIN (setdict_outer (Z.to_nat (zlength dict' + 2)) t5)
                                        (ds_strstart (setdict_outer (Z.to_nat (zlength dict' + 2)) t5) - 1)
                                        (ds_strstart (setdict_outer (Z.to_nat (zlength dict' + 2)) t5) - 1)).
    { intros Hm. pose proof (setdict_outer_FWX (ds_w_size s) (ds_hash_size s) (ds_w_bits s) Hwk (Z.to_nat (zlength dict' + 2)) t5 HW5 (X5 Hm) Hf) as R.
      cbv zeta in R. exact (fx_chain _ (proj1 (proj2 R))). }
    pose proof (setdict_outer_SDK (Z.to_nat (zlength dict' + 2)) t5) as K6.
    set (T := setdict_outer (Z.to_nat (zlength dict' + 2)) t5) in *.
    apply (fin_DD s T (ds_wrap s0) (ds_strm s3) HDD).
    - eapply SDK_trans; [exact K4|]. eapply SDK_trans; [exact K5 | exact K6].
    - exact HWT.
    - exact X0T.
    - exact HCT.
    - exact HLT.
    - reflexivity.
  Qed.
End SetDictMain.
