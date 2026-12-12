(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Malloc/ASlot_M5P.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Malloc Require Import MallocRep F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocHINV MallocKit_A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Malloc Require Import MallocKit_AB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Malloc Require Import Malloc_fp MallocKit_A2 F_malloc_big.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Malloc Require Import MallocKit_A3 ASlot_W9 ASlot_W13 ASlot_W14 ASlot_M4P.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ASlot_M5P () := KReplay.lz_vm "#$SQC99OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit6Malloc7CeilWinAceil_window_holds!t+o;!t+-C;!s~e9ASlot_M5P<WithCeiling04NEST9slot_geomI47Corelib4Init5Logic3and00!sA82eq00!um`4Spec!tr&4optr!stl5m_mem!sul<get_meta_recK!v'19Datatypes6option01!v3maptrI!t>C0I!t>k6reg!sx$C35stdpp4base6lookup!tV,7Numbers7BinNums1N00I!sX'gma!s'%00C4!s:%7n!sV%1N6eq_dec!t,'9countable;N_!s2+C!sq/;gmap_!tP%C!v$;3fst!tm>Z!zfn9s_!vC%s!w<l5rkind!trn6r_kindK!tor3C56Stdlib6ZArith6BinInt1Z2leK!wE?1!x$=snd!s}<6modulo!t%@2!sD=8positive!sKI!uU=3add!wcl;round_up_pg!#5Flr_len!u7=mul!#3M;4prod!#3Km4ghdr!#3I+9decid!~B$prod_!~`&!~y3Z!~y<>!s]$!~|4!#3B,Z!sD-!u<k8s_groups!#;B8or00!ykG1!wZ=sub!#>sf9!s,%Rep9meta_slot!#>s~NEST6nt_stT!yImmeta00K!svq1!#=@C2!#5$=t!yal7r_cells!swl:get_shadowK!~4A!z=-N!uW+Nat1N!uWo6s_tick!z4~!z4$8ntT_proj!z6marea!#<gm7s_area!xXns_next_rid!#7f<list!u;n:s_reserved!~?nctx!trn5s_ctx!w~oslotsK!#8:63and!#IJa!t5&<!s,%Kit_ABD!#7T'_same!yO&!tO78eq_ind_r!tm82eq01!y326Specif7sumbool00!s~83not!#I_0decide!s:0:!s:%_rel!sk89False_ind!~]~!~]$7ntT_rec!#MtlUNIT!|Enize_clas!~]m2IB!#9'qtrideC4!#8c%9micromega;ZifyClasses7rew_iff!#;c;4of_N!skB5mk!yI;7iff_sym!t-34Znat3N2Z7inj!tO7!sG+9is_nonneg!tT69SatDivModCZ_mod!sP&!s,&K!#6E@2I!sw5:ZM!uX,!tW$!wN$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!sr76VarMap1t03!sD@!w67!sD,!w$75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKin!#<Q=uni!t\?4kind!u~8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wI8!sp25!sIE!yh=!v=%!t~F3!wG<8B!um&C!zV@CZ!sT$Checker_sou!w|?!#;B$K!sFA1!t@A=!t@0C!zl<4f!#;I~!#;I&X_mod16!|a@1!#Qh75False!#fI3!~u20!#Z&<to_nat!xRE4!{lF3!#8f76!#@v$!sfF6!w/~!w/$?ntT!#Ns$_other!#kL~!#kL$zc_range!t8~!t8$:nt_written!#lD9x!xt>7div_mo!#`A<3div!sC<=mod_pos_b!}n@:comparison!}t>!sL/2!#G@74True!#I0a3Lib9LiaTuning9zify_done!#6wH!#8`F!#6x6!#<x:3!tED!#>[%4!}^>3Pol!#=j-!#e'5!t6L5!sOK3!t_C2!sGC!tbL7!wbI5I!#O8e!#_c%_fp7slot_ok00!}x~!}x$<nt_tail_hyps!#35~!#35%F!#JT&9!t9m4P@mask_upto!#5N$'!#LWk9!t$+!#4T<pow!uEq8smg_proj!s}nW148st_model!#x1l!#an$!#Z&m8s!#bj%!x0mhdr_havoc!#WE0inser!#WY'8fin_maps:map_!sB14gmapBgmap_partial_alter!#h0lghdr!#lL=4lan!#^}l8brkstate!#_%nc_brk!sul3!#_vn>c_mmap!#r5$e!$+El@c_free!$'Q$hea!#{i`!#8R<1!#3cp6sm_rec!#8:~!#8:'rec_m!#m1l:m_last_idx!|:<>pow_po!#Zq&I!#CR<!#Eo<:pow!#[Y&!#F;;!#D`$e!#BsE7!#LVD7!#Ax=N!#[6L!#Q5+!#]{'div:!#]P$mult!uE<8mul_comm!z'q>smg!#{A%_inv!#hB8or!#[\3!s@,!#vT<Dmul_le_mono!#_}&!#:yl7cellval!$1dncell_r!#30b!tt81!~-~!~-$B!#Q{&!u7$_zero!tA~!tA$CntF!tA-!#SB$!{G:div!{GA2gt!#IAH6!~Q=add_0_l!sG=mul_0_r!|Rq9smg_slot!#q/85proj!#8rq=smg_!$+/+!zllm_avail!swofreed!#9Xnfree!$1spm_maplen!sxl;m_size!#r}d!xg'!s,%_fp7az!xf$!#4Ot2!}p3:!s,%_dec;Z_lt_le_d!#w7a!uF4;grp_hdr_cov!#4]~!#4]%T!#4]3!tB~NESTA!tB1hd!#4&q?!#=V$!vb,!#fP;!$<8&!#6a3!#v@/div!#v@0!#6kBr!#at@pos".
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma cells_wr8_other st q v o : o <> snd q ->
  (r_cells (get_shadow (wr8 q v st) (fst q))) !! o = (r_cells (get_shadow st (fst q))) !! o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros NE. rewrite get_shadow_wr8_same. cbn [r_cells]. rewrite lookup_insert_ne by congruence. reflexivity. Qed.

Lemma hav_wr8 st q v : r_hav (get_shadow (wr8 q v st) (fst q)) = r_hav (get_shadow st (fst q))
  /\ r_havp (get_shadow (wr8 q v st) (fst q)) = r_havp (get_shadow st (fst q)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). rewrite get_shadow_wr8_same. split; reflexivity. Qed.

Lemma cells_wr8_other' st rid off v o : o <> off ->
  (r_cells (get_shadow (wr8 (rid, off) v st) rid)) !! o = (r_cells (get_shadow st rid)) !! o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros NE. exact (cells_wr8_other st (rid, off) v o NE). Qed.

Lemma hav_wr8_any st q v rid : r_hav (get_shadow (wr8 q v st) rid) = r_hav (get_shadow st rid).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). destruct (N.eq_dec rid (fst q)) as [->|NE]; [apply (proj1 (hav_wr8 st q v))| rewrite get_shadow_wr8_other by exact NE; reflexivity]. Qed.

Lemma havp_wr8_any st q v rid : r_havp (get_shadow (wr8 q v st) rid) = r_havp (get_shadow st rid).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). destruct (N.eq_dec rid (fst q)) as [->|NE]; [apply (proj2 (hav_wr8 st q v))| rewrite get_shadow_wr8_other by exact NE; reflexivity]. Qed.

Lemma shadow_put_meta st m r rid : get_shadow (put_meta m r st) rid = get_shadow st rid.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.

Lemma cell_read_wr8_other' st rid off v o : o <> off ->
  cell_read (get_shadow (wr8 (rid, off) v st) rid) o = cell_read (get_shadow st rid) o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros NE. exact (cell_read_wr8_other st (rid, off) v o NE). Qed.

Lemma cell_read_wr8_same' st rid off v : ticks_ok st -> 0 <= v < 256 ->
  cell_read (get_shadow (wr8 (rid, off) v st) rid) off = Known v.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros TK Hv. exact (cell_read_wr8_same st (rid, off) v TK Hv). Qed.

Lemma cell_read_wr8_same_land st rid off v : ticks_ok st ->
  cell_read (get_shadow (wr8 (rid, off) v st) rid) off = Known (Z.land v 255).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros TK. replace (wr8 (rid, off) v st) with (wr8 (rid, off) (Z.land v 255) st).
  - apply cell_read_wr8_same'; [exact TK|]. pose proof (Z.land_nonneg v 255). split; [lia|].
    change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
  - unfold wr8. cbn [fst snd]. rewrite <- Z.land_assoc. change (Z.land 255 255) with 255. reflexivity.
Qed.

Lemma ticks_ok_same2 st st1 : s_shadow st1 = s_shadow st -> s_tick st1 = s_tick st -> ticks_ok st -> ticks_ok st1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros HS HT [T1 T2]. split; rewrite HS, HT; assumption. Qed.

Section ZH.
Variables (p : aptr) (s : Z).

Lemma zh_proj : forall k i st,
  let st' := zero_hdrs p s i k st in
  s_regions st' = s_regions st /\ s_groups st' = s_groups st /\ s_areas st' = s_areas st
  /\ s_tick st' = s_tick st /\ s_next_rid st' = s_next_rid st /\ s_reserved st' = s_reserved st
  /\ s_ctx st' = s_ctx st /\ s_slots st' = s_slots st /\ s_metas st' = s_metas st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  induction k as [|k IH]; intros i st; cbn [zero_hdrs]; [repeat split; reflexivity|].
  destruct (IH (i + 1) (wr8 (aadd p (UNIT + i * s - 4)) 0 st)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
  rewrite A1, A2, A3, A4, A5, A6, A7, A8, A9. repeat split; reflexivity.
Qed.

Lemma zh_shadow_other q : q <> fst p -> forall k i st, get_shadow (zero_hdrs p s i k st) q = get_shadow st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NE. induction k as [|k IH]; intros i st; cbn [zero_hdrs]; [reflexivity|].
  rewrite IH. apply get_shadow_wr8_other. exact NE.
Qed.

Lemma zh_hav : forall k i st,
  r_hav (get_shadow (zero_hdrs p s i k st) (fst p)) = r_hav (get_shadow st (fst p))
  /\ r_havp (get_shadow (zero_hdrs p s i k st) (fst p)) = r_havp (get_shadow st (fst p)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  induction k as [|k IH]; intros i st; cbn [zero_hdrs]; [split; reflexivity|].
  destruct (IH (i + 1) (wr8 (aadd p (UNIT + i * s - 4)) 0 st)) as [A B]. rewrite A, B.
  pose proof (hav_wr8 st (aadd p (UNIT + i * s - 4)) 0) as [C D]. cbn [fst aadd] in C, D. rewrite C, D. split; reflexivity.
Qed.

Lemma zh_cells_other o : forall k i st,
  (forall j, i <= j < i + Z.of_nat k -> o <> snd p + UNIT + j * s - 4) ->
  (r_cells (get_shadow (zero_hdrs p s i k st) (fst p))) !! o = (r_cells (get_shadow st (fst p))) !! o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  induction k as [|k IH]; intros i st Ho; cbn [zero_hdrs]; [reflexivity|].
  rewrite IH by (intros j Hj; apply Ho; lia).
  pose proof (cells_wr8_other st (aadd p (UNIT + i * s - 4)) 0 o) as C. cbn [fst snd aadd] in C. apply C. specialize (Ho i ltac:(lia)). lia.
Qed.

Lemma zh_cell_read_other o : forall k i st,
  (forall j, i <= j < i + Z.of_nat k -> o <> snd p + UNIT + j * s - 4) ->
  cell_read (get_shadow (zero_hdrs p s i k st) (fst p)) o = cell_read (get_shadow st (fst p)) o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros k i st Ho. unfold cell_read. rewrite (zh_cells_other o k i st Ho).
  destruct (zh_hav k i st) as [A B]. rewrite A, B. reflexivity.
Qed.

Lemma zh_cell_read_at : 0 < s -> forall k i st j, ticks_ok st -> i <= j < i + Z.of_nat k ->
  cell_read (get_shadow (zero_hdrs p s i k st) (fst p)) (snd p + UNIT + j * s - 4) = Known 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros HS. induction k as [|k IH]; intros i st j TK Hj; cbn [zero_hdrs]; [lia|].
  destruct (Z.eq_dec j i) as [->|NE].
  - rewrite zh_cell_read_other by (intros j' Hj'; nia).
    pose proof (cell_read_wr8_same st (aadd p (UNIT + i * s - 4)) 0 TK ltac:(lia)) as C. cbn [fst snd aadd] in C.
    replace (snd p + UNIT + i * s - 4) with (snd p + (UNIT + i * s - 4)) by lia. exact C.
  - apply IH; [apply ticks_ok_wr8; exact TK| lia].
Qed.
End ZH.

Lemma existsb_filter_gt12 (l : list (Z * N)) (f : Z * N -> bool) :
  (forall ch, f ch = true -> 12 < fst ch) ->
  existsb f (filter (fun ch : Z * N => Is_true (12 <? fst ch)) l) = existsb f l.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hf. induction l as [|ch l IH]; [reflexivity|].
  rewrite filter_cons. destruct (decide _) as [D|D]; cbn [existsb]; rewrite IH; [reflexivity|].
  destruct (f ch) eqn:E; [|reflexivity]. exfalso. apply D. apply Is_true_true_2. apply Z.ltb_lt. exact (Hf ch E).
Qed.

Lemma stale_hav_add_ge hl bb T t : 12 <= bb -> stale (hav_add 12 T hl) bb t = stale hl bb t.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hb. unfold hav_add, stale. cbn [existsb fst snd].
  replace (bb <? 12) with false by (symmetry; apply Z.ltb_ge; lia). cbn [andb orb].
  apply existsb_filter_gt12. intros [cov t'] H. cbn in H |- *. apply andb_prop in H. destruct H as [H _]. apply Z.ltb_lt in H. lia.
Qed.

Lemma cell_read_hdr_havoc_other st b o :
  snd b mod 16 = 0 -> ~ (snd b <= o < snd b + 12) ->
  cell_read (get_shadow (hdr_havoc b st) (fst b)) o = cell_read (get_shadow st (fst b)) o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros B16 Ho. unfold hdr_havoc, upd_shadow. unfold get_shadow at 1. cbn [s_shadow set_shadow].
  rewrite lookup_insert_eq. cbn [default from_option id].
  unfold cell_read. cbn [r_cells r_hav r_havp].
  destruct (Z.eq_dec (o / 16) (snd b / 16)) as [E|NE].
  - rewrite E, lookup_insert_eq. cbn [default from_option id].
    assert (HM : 12 <= o mod 16) by (Z.div_mod_to_equations; lia).
    fold (get_shadow st (fst b)).
    destruct (r_cells (get_shadow st (fst b)) !! o) as [[v t]|]; rewrite stale_hav_add_ge by exact HM; reflexivity.
  - rewrite lookup_insert_ne by congruence. reflexivity.
Qed.

Lemma hav_hdr_havoc_other st b u : u <> snd b / 16 ->
  (r_hav (get_shadow (hdr_havoc b st) (fst b))) !! u = (r_hav (get_shadow st (fst b))) !! u.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NE. unfold hdr_havoc, upd_shadow. unfold get_shadow at 1. cbn [s_shadow set_shadow].
  rewrite lookup_insert_eq. cbn [default from_option id r_hav]. rewrite lookup_insert_ne by congruence. reflexivity.
Qed.

Lemma cells_hdr_havoc st b : r_cells (get_shadow (hdr_havoc b st) (fst b)) = r_cells (get_shadow st (fst b))
  /\ r_havp (get_shadow (hdr_havoc b st) (fst b)) = r_havp (get_shadow st (fst b)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold hdr_havoc, upd_shadow. split; rewrite (get_shadow_unfold (set_shadow _ _)); cbn [s_shadow set_shadow]; rewrite lookup_insert_eq; reflexivity.
Qed.

Section NEST.
Variables (st3 : mstate) (g b : aptr) (r : region) (idx jn sc cnt : Z) (mm : aptr).
Let strideg := get_stride (get_meta_rec st3 g).
Let szc := size_class sc.
Let X := snd b + (16 + strideg * idx).
Let p : aptr := (fst b, X).
Let N := UNIT * size_class jn - IB.

Definition nt_stW : mstate :=
  wr8 (fst b, snd b + (16 + strideg * idx) + -3) (Z.lor (Z.land idx 31) 192)
      (put_meta mm (m_set_maplen 0 (get_meta_rec st3 mm)) (enf0_st st3 g b idx)).
Definition nt_stT : mstate := zero_hdrs p (16 * szc) 0 (Z.to_nat (cnt + 1)) nt_stW.

Hypothesis SC : 0 <= sc < 48.
Hypothesis J : 0 <= jn < 48.
Hypothesis CNT : 1 <= cnt <= 32.
Hypothesis SO : slot_ok st3 g b r idx N.
Hypothesis STR : strideg = UNIT * size_class jn.
Hypothesis FITN : 16 * szc * cnt + 16 <= UNIT * size_class jn.
Hypothesis G0 : get_meta_rec st3 mm = meta0.
Hypothesis MSmm : meta_slot st3 mm.
Hypothesis TK3 : ticks_ok st3.
Hypothesis FRESH3 : forall o v t, X <= o < X + strideg - 4 ->
  (r_cells (get_shadow st3 (fst b))) !! o = Some (v, t) -> (t < s_tick st3)%N.

Lemma szc_range : 1 <= szc <= 8191.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold szc. apply size_class_range. exact SC. Qed.

Lemma nest_model_eq :
  upd_meta mm (m_set_maplen 0) (nest_layout st3 g idx jn (UNIT * size_class sc) cnt) = nt_stT.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold nest_layout. destruct (enf0_st_eq st3 g b r idx jn STR SO) as [E1 E2].
  rewrite (surjective_pairing (enframe_at st3 g idx (UNIT * size_class jn - IB) 0)), E1, E2.
  unfold upd_meta. rewrite rec_zero_hdrs.
  change (get_meta_rec (wr8 _ _ (enf0_st st3 g b idx)) mm) with (get_meta_rec st3 mm).
  rewrite put_meta_zero_hdrs_comm, put_meta_wr8_comm.
  unfold nt_stT, nt_stW, p, X, strideg, szc, aadd, UNIT. cbn [fst snd]. reflexivity.
Qed.

Lemma ntW_proj :
  s_regions nt_stW = s_regions st3 /\ s_groups nt_stW = s_groups st3 /\ s_areas nt_stW = s_areas st3
  /\ s_tick nt_stW = s_tick st3 /\ s_next_rid nt_stW = s_next_rid st3 /\ s_reserved nt_stW = s_reserved st3
  /\ s_ctx nt_stW = s_ctx st3 /\ s_slots nt_stW = s_slots st3.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). repeat split; reflexivity. Qed.

Lemma ntT_proj :
  s_regions nt_stT = s_regions st3 /\ s_groups nt_stT = s_groups st3 /\ s_areas nt_stT = s_areas st3
  /\ s_tick nt_stT = s_tick st3 /\ s_next_rid nt_stT = s_next_rid st3 /\ s_reserved nt_stT = s_reserved st3
  /\ s_ctx nt_stT = s_ctx st3 /\ s_slots nt_stT = s_slots st3.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold nt_stT. destruct (zh_proj p (16 * szc) (Z.to_nat (cnt + 1)) 0 nt_stW) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & _).
  rewrite A1, A2, A3, A4, A5, A6, A7, A8. exact ntW_proj.
Qed.

Lemma ntT_rec q : get_meta_rec nt_stT q = if decide (q = mm) then mkMeta None None None 0 0 0 0 0 0 else get_meta_rec st3 q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold nt_stT. rewrite rec_zero_hdrs. unfold nt_stW.
  change (get_meta_rec (wr8 _ _ (put_meta mm (m_set_maplen 0 (get_meta_rec st3 mm)) (enf0_st st3 g b idx))) q)
    with (get_meta_rec (put_meta mm (m_set_maplen 0 (get_meta_rec st3 mm)) (enf0_st st3 g b idx)) q).
  destruct (decide (q = mm)) as [->|NE].
  - rewrite get_meta_rec_put_same, G0. reflexivity.
  - rewrite get_meta_rec_put_other by exact NE. reflexivity.
Qed.

Lemma ntT_active c : active nt_stT c = active st3 c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold active, ctx. rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ntT_proj))))))). reflexivity. Qed.

Lemma ntT_usage i : usage nt_stT i = usage st3 i.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold usage, ctx. rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ntT_proj))))))). reflexivity. Qed.

Lemma ntT_ctx : ctx nt_stT = ctx st3.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold ctx. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ntT_proj))))))). Qed.

Lemma ntT_conc q : conc nt_stT q = conc st3 q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold conc, get_region. rewrite (proj1 ntT_proj). reflexivity. Qed.

Lemma ntT_shadow_other q : q <> fst b -> get_shadow nt_stT q = get_shadow st3 q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NE. unfold nt_stT. rewrite (zh_shadow_other p (16 * szc) q NE). unfold nt_stW.
  rewrite get_shadow_wr8_other by exact NE.
  change (get_shadow (put_meta mm (m_set_maplen 0 (get_meta_rec st3 mm)) (enf0_st st3 g b idx)) q) with (get_shadow (enf0_st st3 g b idx) q).
  unfold enf0_st, wr16. rewrite !get_shadow_wr8_other by exact NE. reflexivity.
Qed.

Lemma ntW_hav :
  r_hav (get_shadow nt_stW (fst b)) = r_hav (get_shadow st3 (fst b)) /\ r_havp (get_shadow nt_stW (fst b)) = r_havp (get_shadow st3 (fst b)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold nt_stW, enf0_st, wr16.
  split; repeat first [rewrite hav_wr8_any | rewrite havp_wr8_any | rewrite shadow_put_meta]; reflexivity.
Qed.

Lemma ntT_hav :
  r_hav (get_shadow nt_stT (fst b)) = r_hav (get_shadow st3 (fst b)) /\ r_havp (get_shadow nt_stT (fst b)) = r_havp (get_shadow st3 (fst b)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold nt_stT. destruct (zh_hav p (16 * szc) (Z.to_nat (cnt + 1)) 0 nt_stW) as [A B]. unfold p in A, B. cbn [fst] in A, B.
  rewrite A, B. exact ntW_hav.
Qed.

Definition nt_written (o : Z) : Prop :=
  o = X - 3 \/ o = X - 2 \/ o = X - 1 \/ exists j, 0 <= j <= cnt /\ o = X + 12 + j * (16 * szc).

Lemma ntW_cells_other o : o <> X - 3 -> o <> X - 2 -> o <> X - 1 ->
  (r_cells (get_shadow nt_stW (fst b))) !! o = (r_cells (get_shadow st3 (fst b))) !! o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros N3 N2 N1. unfold X in *. unfold nt_stW, enf0_st, wr16, aadd. cbn [fst snd]. fold strideg.
  rewrite cells_wr8_other' by lia. rewrite shadow_put_meta.
  rewrite !cells_wr8_other' by lia. reflexivity.
Qed.

Lemma ntW_cell_read_other o : o <> X - 3 -> o <> X - 2 -> o <> X - 1 ->
  cell_read (get_shadow nt_stW (fst b)) o = cell_read (get_shadow st3 (fst b)) o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros N3 N2 N1. unfold cell_read. rewrite (ntW_cells_other o N3 N2 N1). destruct ntW_hav as [A B]. rewrite A, B. reflexivity.
Qed.

Lemma ntT_cells_other o : ~ nt_written o ->
  (r_cells (get_shadow nt_stT (fst b))) !! o = (r_cells (get_shadow st3 (fst b))) !! o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NW. unfold nt_stT. change (fst b) with (fst p) at 1.
  rewrite zh_cells_other.
  2:{ intros j Hj E. apply NW. right; right; right. exists j. split; [lia|]. unfold p, UNIT in E. cbn [snd] in E. lia. }
  unfold p. cbn [fst]. apply ntW_cells_other; intros E; apply NW; [left| right; left| right; right; left]; exact E.
Qed.

Lemma ntT_cell_read_other o : ~ nt_written o ->
  cell_read (get_shadow nt_stT (fst b)) o = cell_read (get_shadow st3 (fst b)) o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NW. unfold cell_read. rewrite (ntT_cells_other o NW). destruct ntT_hav as [A B]. rewrite A, B. reflexivity.
Qed.

Lemma ntW_ticks_ok : ticks_ok nt_stW.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold nt_stW. apply ticks_ok_wr8.
  assert (TE : ticks_ok (enf0_st st3 g b idx)) by (unfold enf0_st, wr16; repeat apply ticks_ok_wr8; exact TK3).
  eapply ticks_ok_same2; [| | exact TE]; reflexivity.
Qed.

Lemma ntT_cell_read_zero j : 0 <= j <= cnt ->
  cell_read (get_shadow nt_stT (fst b)) (X + 12 + j * (16 * szc)) = Known 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hj. pose proof szc_range as SZR. unfold nt_stT. change (fst b) with (fst p).
  replace (X + 12 + j * (16 * szc)) with (snd p + UNIT + j * (16 * szc) - 4) by (unfold p, UNIT; cbn; lia).
  apply zh_cell_read_at; [lia| exact ntW_ticks_ok| lia].
Qed.

Lemma ntT_cell_read_hdr k : 1 <= k <= 3 -> exists v, cell_read (get_shadow nt_stT (fst b)) (X - k) = Known v.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hk. pose proof szc_range as SZR. unfold nt_stT. change (fst b) with (fst p).
  rewrite zh_cell_read_other by (intros j Hj; unfold p, UNIT; cbn; nia).
  unfold p. cbn [fst]. unfold X in *. unfold nt_stW, enf0_st, wr16, aadd. cbn [fst snd]. fold strideg.
  assert (T1 : ticks_ok (wr8 (fst b, snd b + (16 + strideg * idx) + -2) ((snd b + (16 + strideg * idx) - (snd b + 16)) / 16) st3)) by (apply ticks_ok_wr8; exact TK3).
  assert (T2 : ticks_ok (wr8 (fst b, snd b + (16 + strideg * idx) + -2 + 1) (Z.shiftr ((snd b + (16 + strideg * idx) - (snd b + 16)) / 16) 8)
                          (wr8 (fst b, snd b + (16 + strideg * idx) + -2) ((snd b + (16 + strideg * idx) - (snd b + 16)) / 16) st3))) by (apply ticks_ok_wr8; exact T1).
  assert (T3 : ticks_ok (wr8 (fst b, snd b + (16 + strideg * idx) + -3) idx
             (wr8 (fst b, snd b + (16 + strideg * idx) + -2 + 1) (Z.shiftr ((snd b + (16 + strideg * idx) - (snd b + 16)) / 16) 8)
             (wr8 (fst b, snd b + (16 + strideg * idx) + -2) ((snd b + (16 + strideg * idx) - (snd b + 16)) / 16) st3)))) by (apply ticks_ok_wr8; exact T2).
  assert (T4 : ticks_ok (wr8 (fst b, snd b + (16 + strideg * idx) + -3) (Z.land idx 31 + Z.shiftl 0 5)
             (wr8 (fst b, snd b + (16 + strideg * idx) + -3) idx
             (wr8 (fst b, snd b + (16 + strideg * idx) + -2 + 1) (Z.shiftr ((snd b + (16 + strideg * idx) - (snd b + 16)) / 16) 8)
             (wr8 (fst b, snd b + (16 + strideg * idx) + -2) ((snd b + (16 + strideg * idx) - (snd b + 16)) / 16) st3))))) by (apply ticks_ok_wr8; exact T3).
  assert (T5 : ticks_ok (put_meta mm (m_set_maplen 0 (get_meta_rec st3 mm)) (wr8 (fst b, snd b + (16 + strideg * idx) + -3) (Z.land idx 31 + Z.shiftl 0 5)
             (wr8 (fst b, snd b + (16 + strideg * idx) + -3) idx
             (wr8 (fst b, snd b + (16 + strideg * idx) + -2 + 1) (Z.shiftr ((snd b + (16 + strideg * idx) - (snd b + 16)) / 16) 8)
             (wr8 (fst b, snd b + (16 + strideg * idx) + -2) ((snd b + (16 + strideg * idx) - (snd b + 16)) / 16) st3)))))) by (eapply ticks_ok_same2; [| | exact T4]; reflexivity).
  destruct (Z.eq_dec k 3) as [->|N3].
  { eexists. replace (snd b + (16 + strideg * idx) - 3) with (snd b + (16 + strideg * idx) + -3) by lia. apply cell_read_wr8_same_land. exact T5. }
  rewrite cell_read_wr8_other' by lia. rewrite shadow_put_meta.
  rewrite 2 cell_read_wr8_other' by lia.
  destruct (Z.eq_dec k 1) as [->|N1].
  { eexists. replace (snd b + (16 + strideg * idx) - 1) with (snd b + (16 + strideg * idx) + -2 + 1) by lia. apply cell_read_wr8_same_land. exact T1. }
  assert (k = 2) by lia. subst k.
  rewrite cell_read_wr8_other' by lia.
  eexists. replace (snd b + (16 + strideg * idx) - 2) with (snd b + (16 + strideg * idx) + -2) by lia. apply cell_read_wr8_same_land. exact TK3.
Qed.

Lemma slot_geom :
  m_mem (get_meta_rec st3 g) = Some b /\ (s_regions st3) !! (fst b) = Some r /\ r_kind r = RKGroup
  /\ 0 <= snd b /\ snd b mod 16 = 0 /\ 0 <= idx /\ 16 <= strideg /\ strideg mod 16 = 0
  /\ X + strideg <= round_up_pg (r_len r) /\ 0 <= strideg * idx
  /\ (forall b' gh, (s_groups st3) !! b' = Some gh -> fst b' = fst b -> snd b' + 9 <= X - 4 \/ X + strideg - 4 <= snd b').
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  destruct SO as [Smem Sreg Skind Sb0 Sb16 Sidx Sli Sspan Ss16 Ssmod _ _ _ Snogrp _ _ _ _ _ _ _ _ _].
  fold strideg in Sspan, Ss16, Ssmod, Snogrp.
  assert (SK : 0 <= strideg * idx) by (apply Z.mul_nonneg_nonneg; lia).
  assert (SPAN1 : snd b + 16 + strideg * (idx + 1) <= round_up_pg (r_len r)).
  { eapply Z.le_trans; [|exact Sspan]. apply Z.add_le_mono_l. apply Z.mul_le_mono_nonneg_l; lia. }
  rewrite Z.mul_add_distr_l, Z.mul_1_r in SPAN1.
  repeat (split; [first [assumption | unfold X; lia] |]).
  intros b' gh Hb' Hf. unfold X. destruct (Snogrp b' gh Hb' Hf); lia.
Qed.

Lemma X_mod16 : X mod 16 = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  destruct slot_geom as (_ & _ & _ & B0 & B16 & IDX & S16 & SMOD & _).
  unfold X. rewrite Z.add_assoc, <- Z.add_mod_idemp_l, <- (Z.add_mod_idemp_l (snd b)), B16 by lia. cbn [Z.add].
  rewrite <- Z.mul_mod_idemp_l, SMOD by lia. reflexivity.
Qed.

Lemma nt_tail_hyps :
  meta_slot nt_stT mm
  /\ get_meta_rec nt_stT mm = mkMeta None None None 0 0 0 0 0 0
  /\ (s_regions nt_stT) !! (fst p) = Some r
  /\ 0 <= snd p /\ snd p mod 16 = 0 /\ snd p + 16 <= round_up_pg (r_len r)
  /\ (s_groups nt_stT) !! p = None
  /\ (forall b' gh, (s_groups nt_stT) !! b' = Some gh -> fst b' = fst p -> snd b' + 9 <= snd p \/ snd p + 9 <= snd b')
  /\ (forall o v t, snd p <= o < snd p + 12 -> (r_cells (get_shadow nt_stT (fst p))) !! o = Some (v, t) -> (t < s_tick nt_stT)%N)
  /\ s_tick nt_stT = s_tick st3.
Proof. ltac2:(KReplay.run1z (kr_t_ASlot_M5P ()) [] "#%T5p%1p%2p%3p%4p%5p'2g0000p,4CE__O1g001N!s4/2fg004PS10g004kS11g005Eg006Sg007bS12p,3st3p,1gO2S13!s^$98S14g009ZS15p,1bO2O3S16Q10Q!sj$:hS17g00;JS18!sY$<\S19g00=0S1:Q18g00=NS1;Q1:g00=bS1<g00>;S1=Q18O4S1>g00>YS1?Q1:Q1<Q!s?+@g00?2S1A!sb%?OS1B!tS$3S1Cg00?mS1D!u,%O1O6Q14Q18p,1rO2S1EO3S1F!tw+A@g00BQ!sD$1g00CaO3S1GQ!v0$E2S1Hg00ENS1Ig00ElS1J!t\$!t>+KO2S1L!su%Q1Bg00FIS1MQ1Kg00FiS1Ng00GGS1OQ!s%'g00GlS1PO1O1S1QO1S1R!s2%SO2S1TQ1IO3S1U!s{$HQ1Ip,3idxO2S1V!s:'Sp,7stride!w\$W!tO+Q1M!sA,Q!sx%X!sx&Y!sd%g00HQS1Zp,1X!sm1[g00Hng00JC!v/%O1S1\O2S1]!t[+g00KRS1^!s`,!tm,_O2S1`g00KoS1a!vG%O2S1bg00LOS1c!tr$7Q1cO1Q19Q1bQ1cQ1;Q15g00M_!xW'Bg00N=S1dO4S1eg00NV!xr-BQ1dg00O7S1fO6S1gQ1cO4S1hQ1?Q15Q1eQ!s:+if1g00OUS1j!y#2cf0O2S1kO3!tc$:Q!ye$Q1Bf!{1$lQ1CO3g00PgS1m!uq$ZQ!xk'f3O3S1nQ!xK$QAS1oQ!x6%pO1S1qO2S1rg00QfS1sp,1XQ1N!sG&tO2S1uO2!sw$sQ1[Q!s9%vQ1nO2O2pB1000!s+%i202ghpB1120i212b'!s2$1S1wO2S1!w8$yO2S1zO2S1{O2S1|O2S1}O2S1~O2S20O2S21O2!x'$6Q21!{=%RCg00S[S22p,2mmO2S23!{w+UBS24Q12Q!sD-5g00VRg00WbS26Q15O1Q!s-31I!s%2O9S27O3S28!z['7Q18!xg&:Q18Q1>Q1@!w>+p,1pO3S29Q1DQ22!wo%EO3S2:!z;+Q!}5-!sS$;O2S2<!{d/Q2;!{]$!{Z%2=!sb'Z!s?,\O2S2>!td-!zM'5!zM$hQ1ip,1pQ1j!tV'26!sK$O3S2?!s^$!zw%!{37hQ1if1!sb-1kO3S2@!y|'lQ29O3S2AQ!ym&rQ2;!y#&!tr%qO2S2B!y#6!xy%!xs&2C!tW$B!s%$!v@'2;f2O2g00XDS2Df2!sy'N!#4'&oQ!#3~%2EO1S2FO1S2GO2O2O2S2H!uH'a!s{%O2S2IO1S2J!uV$BQ2I!}c$BQ1dQ1fQ2IO4S2K!},$!s:1Lf3g00X`S2Mg00Z1S2NQ22Q29O!v2&4Q2Ig00[ES2O!t;%f2f1O4O2O3S2Pg00[eS2Qf2g00\AS2R!vl%!|-221t!v+$2i231v!s1$3i241o!s1$4S2S!w<&!sf&Q2R!~d+3S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2!yF$]f!|R,Q1FQ20Q!s:%!s1$10Q1GQ1~!s:&!s1$10Q1LQ1}!s:&!s1$10Q1UQ1|!s:&!s1$10Q1VQ1{!s:&!s1$10Q1WQ1z!s:&!s1$10Q1YQ1y!s:&!s1$10Q1]Q1x!s:&!s1$10Q1`Q1w!s:&`Q1wg00]Q!{W'>!|o'Q!#;l,3S2^!sG'h!z|'Q!#64,3S2_!sG';!#6e'g00_:O4S2`g00`JS2a!w/&a!s_/bQ10Q2T!se':g00a[S2c!sR&c!sR,!sI%g00boS2d!zH'BO2O1g00cOS2e!s[&e!s[6dcg00f3S2f!sK&f!sK/!u/0!t%$5!t%%4g00gBS2g!s\&g!s\,!|%'hO2S2iO2S2jO2S2k!#6R$2^Q2k!w,%!s1%10Q2_Q2j!s:&!s1$10Q2bQ2i!s:&!s1$!v,%2h!s:&TQ2hg00hSS2lQ23Q2\g00hn!#C0%!t\%!#76&g00jTS2mQ2`!w+-Q2`Q11Q2`f0!wB0i251gpB0125g00k2S2n!s_1O2Q!wz&f5O6p,4MSmmO6Q2lQ28Q2[Q2mQ24g00kLS2o!vc$5!tV$!#8k$3S2pg00klS2qQ2pO1S2r!sV%lEQ!sA$lY!w-$5!sa%O1Q1e!sf-6O2S2sQ27Q!#E?+!#9k%tn20010!s#$2!s-$!s'$Q24!u`$4f0Q27O3i261m!uX$6Q2sQ2oQ2pQ2rO2!s1+!sU%!s5,!sa&Q!t0=7O3f0!sT$n!s`$7O2i271e!t5$7f0O1!sn$n!v&'O2!ub%m1S2u!t='t!sn%1f0O1O2i283HeqpB2128i291n!ss$9f0O1i2:1s!tZ$12:!tZ%12710129!sV$:Q!x+$mP!t;%1!we&:Q2ZQ2m!~/%!xw+1>Q!#<Z<!t>$!#<E$!y'%fb!~k'f=!s}&<Q2Y!uR$BQ1sQ1^g00o8S2vg010FS2wp,2jnO1O2g011ZS2xO2S2yO2!tE$Bp,1NQ2yO3S2zeS2{Q2z!ss'ZQ1K!s+$SQ1_!|e%|!s]-XQ2|O3S2}eS2~Q2}!s]&!t?$sc!zh$!sQ&3szc!s>-3S30eS31Q30!sZ%g012fQ13O1S32!s],!#G<'32O3S33eS34Q33g014:S35Q2T!sP%g014aS36!#9+&O1S37Q!s6$!|D+1S38O3S39g015?S3:!#?}$!#55$O1Q36!sr%O!#>3$:g015d!s9%Q36f1!sI$!y0$!#EU%!y>$3g016A!s1$2O3i2;1y!wm$;i2<1x!s1$<S3;!#:m'37!vC&37O2!tm-Q38!s?'8O2O<S3<f5O4S3=Q!u$$6bS3>!uE2?!#B@%38O2S3@Q!sG$!uv+A!sD'7O2S3Bg017ES3C!x@$SfaO3S3D!#C%&SO2S3E!s4'TO2S3F!#=H$S3GQ3C!#Kf23H!#LU&!#KR+Q!sg,XO2S3I!#>7-S3Jp,2S!#A7$!s`%2scO2S3KQ2D!s3$!#A%+2FO1!u:%LO2S3MO2S3NQ10Q3KQ3M!t3&2|O2S3Of!s<&p,1J!t'/jnO2S3P!t'%jnQ!sq%QO2S3R!sq$PQ3QQ!sf%!s1$!#Bu%Bg0186S3Sg018VS3Tg019BS3Ug019nS3V!sI%:WS3W!s1%;@S3XQ!s%$g01;_S3Y!u3%ZO1S3[O2S3\Q!s^$Q!sY$!sQ$YO1O2S3]!s9'YO2S3^O3S3_!yi$<>S3`!}f$<jS3aQ3T!z6$2d!s0$g01=JS3b!tO%=hS3c!#Lt$2S3df1Q!s5%3O2S3eO4S3fg01>FS3g!{E$g01>dS3hg01?HS3i!s;'@3S3jg01@RS3kQ3kg01A2S3lg01ARS3mQ!sQ&Q3jQ!sG$Q!sB$B6S3!}y&BaS3o!ve$IO2S3pg01CDS3qg01CkS3r!sL%DNS3s!sL$O!#FY$2S3tQ!s9&o!s9+uO3S3vO4g01E1S3wO7Q26Q3kO1Q3h!tZ7Q!tq9Q!tl$Q!tg&!z|$xQ3qQ3tO4Q3wO7S3y!t$ap!su$!u6%PO2S3z!t$&!s},!sfDg01EQS3{!s7$zQ!s/&xQ3vO3O3!sv&O8O8O8g01F4!sv,lO2S3|g01FVf0f2Q2ng01GHS3}g01GhS3~!#6N$!s6$HHf0f2O2Q3~O3dg01I4!wv%f1O3O4S40i2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x1pB012@i2A4__x2!s4$Ai2B4__x!#:V$B!|p+!#3+&^f1f2O2!#M_%Sf!s0'I!s0,Q1Zf3!#9w&^f4f5!#Cd$!#M{3!#N%&@!s+$A!s+$Bf0!#X6$!#4l-KfVfbfnO6i2C7__arith!u@$Ci2D2H!u0%Di2E2H!uJ%E!#8&$!#?^,1!#?_$00i2F1a!sc$Fi2G2H0!sW$Gi2H1H!s1$H!sb=!s]'I7__sat17!s7$Ii2J!s7&8!s7$Ji2K5cstr!sW%Ki2L4cstr!s4$Li2M3PT!sA%Mi2N;heq_!#[%&B212Ni2O7!s;$zc!s7$Oi2P5heq_X!s5$Pi2Q!s5$N!s5$Q!w<'!#Ta%Q2O!#;k&CQ2|O4O3O2eQ2<eQ2lQ2=Q2Xg01IS!s4$>Q2WQ!#>|%~Q2}Q!#=u$34Q33Q3=Q39Q3?Q3@Q3AQ3BQ3DQ3GQ3HQ!#8h&!#812Z!#Y}$!#UU'41!#8:/!#7m-!sA%!#7m/Q3SQ3TQ3U!#6y0ZO2Q3_O3Q3`O2Q!#6W'S42!#6Z&Q3b!sP$!s+%ef2g01K;S43!|}$O4f1Q!s2+S44Q!#6S%!#3@X!~M+!#3C$QO2S45O3!#4M/!#4J`xQ3qQ45!#5A&46!#4BI!th+x!t]2O8O8Q3|Q4!z5%=!~t%!~k%!~c%!~[%!~S7Z!#4'$f1!~R+3O2S47!sC&2!x\$f3!#Y95!~64!~0,\p,1XfZfbO5!~#%!}y%!}sC!}7%!}h%!}cI!}X%!}M%!}D%!}<%!}5%!|~%!|s%!|j%!|a-Z!|a8p,1XO4O3S48!{N,eQ2>!|m%?Q2VQ2m!#U3$!#JK+h!#JK&!#^A8f0!#^;-!uP$5!#^h8!#Dy'6S49!sx+2n!s1'f0!#HW%!s@&49f0O3S4:!s8%Q4:!sD-f1!tC,i2R1E!wq$Rf1!#_\149Q1kO3Q!#N3$!u=+4Q1c!y,$!sk+fF!uD$1f!#J@$:!#\x$4!#_i%2BQ1uO2S4;!v~$vQ2;O2S4<O2Q1mQ4;Q4<g01KYS4=f0Q4;!#M4-Q2vg01L6S4>!#?w$LUS4?!#M:%Q1NQ1PO1Q!sC$f0!#El&!#_i$4@!s>0!#`%'4A!s>,t!sI3!sd,B!s~12E!t62o!sy/C!sC2R!s6/q!tn24BO1S4D!sI-2G!t%24CO1S4E!uQ5pO1S4F!s>44DO1!tn42FO1S4G!s>44EO1S4H!sk5!sV$I!tC5o!t-&S4J!s[5G!tH64HO1S4K!sS5I!sS4OQ4J!s;61o!t$&S4L!t,5KO1S4M!s[8!t0$S4N!sC8!t8$S4O!tR5LO1S4P!t85MO1S4Q!sV5NO1S4R!s>5O!v+7PO1S4S!s>5QO1S4T!sk5RO1S4U!u88!t-$S4V!s[5SO1S4W!t35TO1S4X!s>5U!wQ7V!u57W!s;7XO1S4Y!tr5!tu%RO!#O{$4Z!u<8!t5$S4[!se;S!se'\!tG5YO1S4]!u15Z!uF7[!s;7\!uF7]!t?%^!s>,IQ1In0112900020010126!s7R1!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7:S4_!s:4O2Q2xO2S4`!#cK/4`O3S4aeS4bQ4aQ!#br-!}9$Q4?!#b`%!}Y$PO1Q!t'6S4c!#c?14cO3S4deS4eQ4d!#LA&5Q2TQ39Q3<f=O4S4f!#LQ3!#_S&iO3S4g!#L^=4=!#LJ<=!#LJ&p-0Q1B!#K{&!#Kv7!#K`%f!s<+cQ1Bf1O2S4h!#L#-!#L50!#L2fs!tM$DO2S4i!#Yb&qO2S4jO3!#X,$M5S4k!sL$!sG+tO2S4l!#X,'!#Ka&g01MXS4!tD8f3O6!#KGBi2S4__p!#Tn$S!vU&!#KF%!td&nQ1sf0!tP$O2f2!#K03Sf0Q4=p,1XfDO3!#Jv$i2T2H!#Gx$T!#K&$!#J|GE!#K&$!#J|y4=eQ4=!#oM$Hf0O1Q4<Q!{e/!zq/!za5!zTl!zWSdf2!zM02!zMj!yy%!zS%4iQ3tO3Q4l!#Qz$4i!#SYJ!#aG+!zD:4O6S4o!#RjO!zG+!zJ%sQ1Z!y&%!zD$!#Rr,1O2f4!#R`?!z\,!#Rg+fDfj!#R`/!zb~!zbc!#wk/1000!s'$!sT$4O!#_i$R!s+$0!{8$!#PM0!#P0'!#Qa,!s;+!sc&n101124!t-%1250!so$!t/$R!t5%!$%f&f9!#vB%CQ2U!$2/%2@Q2Ag01N<S4p!$&:/!#T&3!$2_,4!#wN$4Q1cf3O2!#wU'!$&q-f=O6!si>3Q!$:R52O2O3fFf4f3f0f1!#Ra'!$:;-4O3S4q!#52%rQ!$9e'vQ4q!#e8$!sY45O3S4s!sY$!sV0s!sT86O3S4t!t/&up,1X!sX&!#`4%!s>$vQ4!#6N$0Q1HQ4u!s~%!#aI;!$#F$!$<t,;O3S4wQ1C!#v`%BQ36Q4wO1S4xQ36Q1CO1S4yO3S4zQ!#wf>3;Q4wQ4x!#>:&xO2Q1CQ4y!s7'yO2O<f8O4S4{Q4z!#=b/>O4S4|!s3$>!tj,=O3S4}O1S4~!un$I!tj$}O1O2S50!#>50>!tx%51!sP&4yO2S52!#>N+lO3S53!#d->!wG4EO3S54!w/$!wD,4vQ54O2O2S55!#7Q;!sr5JO3S56!sr66!sr%7!#8&Kd!#?,rzQ4jO3S58Q3q!#7r&tQ!#>b8NXS59!t8U!t&%!#e5+4oO7!#7m[!#?/$1!#?/%!w2+f1!v|$f2!#cU1!#7m4!w@%!wa+NO3S5:!w^%Q5:fGO4!tV$!#7y~!#7y'i2U5cstr2!s5$Ui2V!s5$!#66$V!s+$!#8?/i2W3Hf!so%W!s+$!#8L5!#8D+!#3h&t!~s>!}E%!}5%4~Q!|h251Q52Q!|H@!{o>!{>71BQ!#li,4!#?bl3tQ45!#?b,!#xb5!t09!#kh,!{D:!#?y95O6S5;!|tHtQ!#He%!te,!#lGR!{r4!#@d/2!#@d&0O2Q47Q1mf5!|$&3!|$+!#lUB!|2/1ZQ5:!#4`,!$QA-!|8&fmO6!t|$!#A5~!#A50U!s+$!|$6!s+$!{yF!#A?>!#3S%4rQ48!#<[&Q48!#=H$!#=m$e!sJ,!$Jo&2B!sB'i2X3Hb'!ss$Xi2Y2Hf!tG$Y!s+$X!s+$!#zP$1Q2lQ2SQ2T!x8':Q2HQ2PQ2m!s2$!$3l+1:Q2Qf3f0!#BH%9Q4pQ!$JK-2KQ2Lf4Q2MQ!$Iw$1C!$Iw%2JQ11Q2Jf0!$J&$Q!$I}'4f3!$I}$!sy$4f0!su:!$AL%!sx'S5<g01O<f4g01Pl!$1t&!#U/$!#Th$!v2$!#Ts&^O2O2g01RVS5=f5O1!v\$1Q1Bf6Q!$Td%4AO2S5>O3!sB7@O2S5?!sB8!tD&O2S5@O3g01TAS5A!vm'0!$3`'!#If$Hf0p,3cnt!#<^$!#@R$Bf7Q1Z!#B0&2GO2S5CQ1^f0Q1^Q1S!uH'S5D!s]%EO3O2i2Z1j!vV$Z!$%O$!#NY$!sw'!uA$!#6k;|!#WX;!~}$!#6c%g01T[S5F!$7k25GQ2q!#C/%1SQ1IO3O1S5H!#Y1&!sT,Z!u8%g01U<S5I!so2O2Q1X!xm%1000S5Jg01UYS5K!sO0!$-W$V@g01VfO2Q2D!$9q&eS5LO3S5MQ10Q3I!s@$!#~x$O2S5Ng01WLS5Og01WhS5P!u>4QeS5RQ5QQ5F!uu%O2S5SQ!u@'!$@R&^Q1SQ5I!sI'O2Q1T!u,/TQ5K!sC%Q!t^%U!t^$F!t^$T!t^+VQ5OQ5P!t8,WeS5XQ5W!#T/\!#T2H!#T802Q3dO4f2!s='h!#T?<S5Y!#Cb`s!~+$FO2S5Zg01Y=S5[Q!#[S14AO2!#Cl3!t=:g01YdS5\!#=9UiQ3qQ5Z!$%F&5]Q4o!t>-5;O8S5^!#D>Ni2[4__p!#5f$[!wT0!}<%1!#\Z$!uW%!~h%!#;i$f3O2f5!yU'_!#DT:!s+$[f0Q4=Q2DfRQ5CO2fRp,1XfJfO!#;<&i2\2H9!tT$\i2]2H8!s2$]!$3JD^2H7!sR$^i2_2H6!s2$_!s^CQ4=ei2`2H!#Vs$`i2a2H!#F+$!$5'$T!s+$D!s+$E!s+$G!s+$!#V?S!t^$R!#Dq$m!#51+!#70/7Q5@O3Q!#6r-!#6V'8Q!#6&$!#5}/!s`+8!sp28!sp>9!sp4!#6m-9!sp%!#RO=!#Ps'@O4!#6z2!#FU,Q5GQ5JQ5MQ5NQ!#4I%SQ5TQ5UQ5VQ!#34{!~Fb5ZQ!~66@!~67!|qQ!|iD!t2$Q!|QLT!|Q%T!|Q&Q!#Dg/\!|EI!|?%!|9M!s0$`!s+$!|,~!|,'9!{'>:!{'5!s^+:!s^>;!s^2!{a/;!s^%!{aGB!{a5!#?]'nO!{k~!{k~!{kC!#DM,`!{s~!{s$!t:+!{xOV!{x%V!{x&S!{x~!{x~!{x6!{08<!{03!sL8=!sL0!{T&!sI1?!sI&Q!#IY-!#l8$f1!#IY+!sT&@Q1ZQ!#IJ$1Q!#I<$O3!s~&!sc'!ss$Hf3!sc4C!sc,4!sc,!}#GJ!}#>v!}#~!}#1!w#'!s%'3SQ3Tg01ZHS5aQ!$Xf&[4!s-&]S5!$WE%\>!{6&!$XM,XQ3[O1O1S5cO2S5dO3Q3]O3Q!sp'!sQ,5c!},%eQ3\O3!$IF'g01\\S5f!s1%]E!s-&!$={$Qg01^OQ1BQ!tR$!|`,Q1P!s9'IO2!$L=$S5g!tJ%!tG%!sy$Q5gQ3^!s:3eQ5e!s:1g01_!v7$!#Pi$h!sP'd!sx$O3!s6'!s?/^O3!s$,Q3`!#@]%!$[&3!#Iq=5!#~V%4O2O4!#w9+ef5!#Ix/5!#JV:!sc$5!sc$!sX0!#66e!#]7%!#we'oQ1B!#Rj%iO3S5jQ3rQ!#Jq'1oQ2E!y1%!s<%x!$#o&BO2S5k!vE&!#__H!#JmV5`Q3qQ5k!t1'!sSAkQ3q!#AL&^O2!#_`'!thZ5]!vpCg01_YS5lQ5j!t;L!#{BD7O6!$\7$!#afNi2b4__x4!s4$bi2c4__x5!s4$c!#:v%!#3&4!#5P$!$Z_$Zf2!xw$!#5W$1^!#{p%!#5^%!#[B/!$[F%f2!#[:%!sD%!$[D$Q2Df5Q1Zf4Q!%%<&Q47f9!#bi1!#buBb!s+$c!#<:$f0Q4=fOf^!#}$$3szc!#}-,JfYf[f}O:!v9$!#<@~!#<@~B012Ri2d2H!#\\$d!t^?!$Rr'Z!sL712<!sL+!#d3>!sF-1!sF[Q2qQ!#`{$O1!v=%HO2!#|r$2JQ5<!#bi23f2!#bi%,6FRESH3f5f4f!#<WH;!#<W=gO!#x>?0Q1Hp,1Xf@!za%@Q1vO!#|9$!#w|9!sX+E!sX%E!sX-P!$]`/!$]2-f!#7JB!#5\V3z!$j-05m!sVBtQ5l!#x@+5i!$ho+!$]Df3u!#H/3!#6?9!tvH!#r4/zQ3u!#r4%O!#pGX!#54,0Q1Hf0!$W]$Df1!$9V$!#4D,!sH&2f3!sH%3!#pn%2f4O!#pn$O2!$^&NfI!yG$Ffh!$^%~!$^%\f0O5i2e2H!$h:$e!$z+&f6O!#]&$ei2f2Ho!s2$!#o3$!#Hk$!#mO&1O4!s$3i2g2_!$jl$gi2h2P!#rv$h!u8+!#3A$1!#4m1Hi2i2P!wy%i!sREj2P!v8%j!sREk2P!$4K$k!sR?!#`$$l3NO!t#%li2m2SK!s2$m!t3En4SPAN!s4$n!sTEo4SMO!xu%o!sTEp3S1!wV%p!sSEq3ID!#sr$q!sSEr3B!t$&r!sSEs2B!s2%s!sREt5Skind!s5$t!sUEu4Sre!%5Z$u!sTEv4Sme!%3V$v!xAEw<CEIL_RANGE__!s<$wo").
Qed.

Let stF := st_model nt_stT sc cnt (cnt - 1) mm p.

Lemma ntF_rec_mt : get_meta_rec stF mm = sm_rec sc cnt (cnt - 1) 0 mm p.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  apply smg_rec_mt; [exact SC| exact CNT| apply (proj1 (proj2 nt_tail_hyps))| apply (proj1 (proj2 (proj2 (proj2 nt_tail_hyps))))].
Qed.

Lemma ntF_stride : get_stride (get_meta_rec stF mm) = 16 * szc.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). rewrite ntF_rec_mt, smg_stride by (exact SC || exact CNT). rewrite andb_false_r. reflexivity. Qed.

Lemma ntF_shadow_eq : s_shadow stF = s_shadow (hdr_havoc p nt_stT).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). exact (proj1 (proj2 (smg_proj nt_stT sc cnt (cnt - 1) mm p))). Qed.

Lemma ntF_cell_read_other o : ~ (X <= o < X + 12) ->
  cell_read (get_shadow stF (fst b)) o = cell_read (get_shadow nt_stT (fst b)) o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Ho. unfold get_shadow at 1. rewrite ntF_shadow_eq. fold (get_shadow (hdr_havoc p nt_stT) (fst b)).
  change (fst b) with (fst p). apply cell_read_hdr_havoc_other; [exact X_mod16| exact Ho].
Qed.

Lemma ntF_cells o : (r_cells (get_shadow stF (fst b))) !! o = (r_cells (get_shadow nt_stT (fst b))) !! o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold get_shadow at 1. rewrite ntF_shadow_eq. fold (get_shadow (hdr_havoc p nt_stT) (fst b)).
  change (fst b) with (fst p). rewrite (proj1 (cells_hdr_havoc nt_stT p)). reflexivity.
Qed.

Lemma ntF_havp : r_havp (get_shadow stF (fst b)) = r_havp (get_shadow st3 (fst b)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold get_shadow at 1. rewrite ntF_shadow_eq. fold (get_shadow (hdr_havoc p nt_stT) (fst b)).
  change (fst b) with (fst p) at 1. rewrite (proj2 (cells_hdr_havoc nt_stT p)). unfold p. cbn [fst]. apply (proj2 ntT_hav).
Qed.

Lemma ntF_hav u : u <> X / 16 -> (r_hav (get_shadow stF (fst b))) !! u = (r_hav (get_shadow st3 (fst b))) !! u.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NE. unfold get_shadow at 1. rewrite ntF_shadow_eq. fold (get_shadow (hdr_havoc p nt_stT) (fst b)).
  change (fst b) with (fst p) at 1. rewrite hav_hdr_havoc_other by exact NE. unfold p. cbn [fst]. rewrite (proj1 ntT_hav). reflexivity.
Qed.

Lemma nt_slot_ok (req : Z) : 0 <= req -> req + 4 <= 16 * szc -> slot_ok stF mm p r 0 req.
Proof. ltac2:(KReplay.run1z (kr_t_ASlot_M5P ()) [] "#+Clp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g00?OS10g0000p,4CE__O1g001N!s4/E2S1!s-$NS12f1O2S13Q!s8$HQS14f2g00FiS15g00GGS16Q16g00GlS17O1O1S18O1S19O2g00KRS1:Q15Q!sM$Q!sA%;O1S1<O1S1=p,3szcO2S1>O2g01Plg004PS1?Q11!s^$7O1!sK,@Q1!s4&Q!tN$QAS1AQ!s%E!tg&BO1S1CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO2S1N!uF$2fQ1?g004kS1Og005ES1Pg006SS1Qg007bS1Rp,3st3p,1gO2S1S!vt$98S1Tg009ZS1Up,1bO2O3S1VQ1?Q!sp$:hS1Wg00;JS1X!sY$<\S1Yg00=0S1ZQ1Xg00=NS1[Q1Zg00=bS1\g00>;S1]Q1XO4S1^g00>YS1_Q1ZQ1\Q!s?+`g00?2S1a!s?$0!tN$3S1bg00?mS1c!u$%O1O6Q1TQ1Xp,1rO2S1dO3S1e!tr+A@g00BQ!sD$1g00CaO3S1fQ!wt&2g00ElS1g!t41hO2S1i!sk%Q!z=$FIS1jQ1hQ1=O2S1kQ1!v'$l!so+p,3idxO2S1m!s:'=p,7stride!vt$n!sv+Q1j!sA,!sx&o!sx&p!sd'4p,1X!sh1qg00Hng00JC!uG%O1S!ul%s!tV+Q1:!s[,!tc,tO2S1ug00KoS1v!ud%O2S1wg00LOS1x!th$WQ1xO1Q1YQ1wQ1xQ1[Q1Ug00M!we+0g00N=S1yO4S1zg00NV!x$-0Q1yg00O7S1{O6S1|Q1xO4S1}Q1_Q1UQ1zQ!s:+~f1g00OUS20!x:2xf0O2S21O3!tc$ZQ!xs'f2O3S22Q1bO3g00PgS23!vJ%Q!x0'f3O3S24!}>$A!}s%25O1S26O2S27g00QfS28p,1XQ19O2S29O2Q11Q28Q1q!s9&:Q24O2O2pB1000!s+%i202ghpB1120i212b'!s2$1S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2!wq$VQ2Dg01`@S2E!uu$Fp,2mmp,1pp,1rQ12f6O6f0!sP%!sY$eQ2CQ!sT<:!sT%!sK$1?Q1fQ2B!sT=>!sT%!sK$1?Q1iQ2A!sT=B!sT%!sK$1?Q1lQ2@!sT=F!sT%!sK$1?Q1mQ2?!sT=J!sT%!sK$1?Q1nQ2>!sT=N!sT%!sK$1?Q1pQ2=!sT=R!sT%!sK$1?Q1sQ2<!sT=V!sT%!sK$1?Q1uQ2;!sT=Z!sT%uQ2;g01aX!#6c$RCS2Fg00S[S2G!sZ$O2S2H!~X%g00UBS2IQ1RQ!sD+g00VRg00WbS2JQ1UO1Q!s-312!s%2O9O3S2K!#3V&WQ1X!}l&ZQ1XQ1^Q1`Q!#68,pO3S2LQ1cQ2G!|t%dO3S2M!#3;,g!sS1NO2S2O!#4_-Q2N!#4X$2P!#4X$2Q!#4X'!sB,RQ1rO2S2S!tj-!#3X&UQ1xQ1}Q1~p,1pQ20!t\'2J!sK$O3S2T!s^$!#4&$!#4>6}Q1~f1!sb/!#3++22Q2LO3S2UQ!~u%27Q2N!~<%!tr%!~c%V!~<6!~6%!~0'W!tT$0!s%$Z!u\&2Nf2!wt$XDS2Xf2!um'!#>f'!#=J'2YO1S2ZO1S2[O2O2O2!uB'v!sx%O2S2\!uM&0Q2\Q1[!#69$Q1{Q2\O4Q1_!s71f3g00X`g00Z1S2]Q2GQ2LO2!#60&2\g00[ES2^!t/%f2f1O4O2O3g00[ef2g00\AS2_!vT%!#5-121t!uo$2i231v!s1$3i241o!s1$4S2`!w#'!sf%Q2_!#7W'3S2aO2S2bO2S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2i!#5P$2HQ2i!|e=_!|e$!sK%1?Q2KQ2h!sT=c!sT%!sK$1?Q2MQ2g!sT=g!sT%!sK$1?Q2OQ2f!sT=k!sT%!sK$1?Q2QQ2e!sT=o!sT%!sK$1?Q2SQ2d!sT=s!sT%!sK$1?Q2TQ2c!sT=w!sT%!sK$1?Q2WQ2b!sT={!sT%!sK$1?Q2`Q2a!sT<p+01@!sW%`Q2ag01cE!#A&&12fS2jQ!#DK%F!#4|'kO1S2lQ1>O3g01e!#Hf&Q28p,3cnt!#G&&O2S2mg00k2S2n!{P$8Q1:g00o8S2og010FS2pp,2jnO1O2g01!|%%q!|?&0p,1NQ2qO3S2reS2sQ2rQ!sp%14Q1h!s+$=Q1tO2O2S2t!s]-XQ2tO3S2ueS2vQ2u!s]&!t<$scO1!sQ,3szc!s>-3S2weS2xQ2w!sZ'jQ1SO1S2y!s[,!#CA'2yO3S2zeS2{Q2zg014:S2|Q2a!vb+4aS2}!|H'O1S2~Q!s6$!|P+1S30O3S31g015?S32!#7/$!}%%O1Q2}!sr%O1!s?$Zg015d!#7<%2}f1!sI$f0O!#5^'f1f0!w`$6A!s1$2O3i251ypB0125i261x!s1$6S33!~1,~!ue'~O2!tm-Q30!s?&30O2O<S34f5O4S35Q!u$$6bS36!uE27!#9J%30O2S38Q!sG$!uv'39!sD&2~O2S3:g017ES3;!#H%$fvO3!#:0&=O2S3<!s4'kO2S3=!#4a$S3>Q3;!#Gh23!#HW'!#GY+Q!sg,oO2S3@!#5P-S3AQ3;!#:Z$fOO3!sS,2PO2S3B!sM'Cp,2SC!#;s'!yB%2S3DQ2X!s3$!#8T+2ZO1!u^%EO2S3FO2S3GQ1?Q3DQ3F!si+Q2mO2S3HQ11Q2m!se$DO1S3I!{1$3Jf0!sW%p,1J!tF/jnO2S3K!tF%jnQ!t4%LO2S3M!t4$KQ3LQ!sf%!s1$!zB$<jS3Ng018VS3OO1g00boS3PQ!s3%1=hS3QQ10f1O2S3Rg01>FS3S!z2$g01>dS3Tg01?HS3U!s;'@3S3Vg01@RS3WQ3Wg01A2S3Xg01YdS3YQ!sQ&Q3VQ!sG$Q!sB$ARS3Z!sB:B6S3[!u#%BaS3\!{k$!#3P'3]g01CDS3^g01DNS3!#;h$7O2S3`O4g01E1S3aO7S3bQ!t29Q!t,$Q3`Q3^Q!t-,6Q1<O1S3cO1S3dO2S3eO4Q!sq%fO7Q2JQ3WO1Q!uK9!t:B!t4%!xC$gQ!u2$M5S3h!tV']O3S3i!t=+j!stBi!u0,!yA$!s^%O7O8g01F4!sa,XO2S3kg01FVf0f2Q2ng01GHS3lg01GhS3m!#4{$!s6$HHf0f2O2Q3mO3dg01I4!u+%f1O3O4S3ni274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1pB012:!sr$!#Xj-f!~v$oQ11f0Q!w8%p!#M+%!|&%8f1!xh/qO2S3rQ11Q3q!un%!#@O+12:f0!#9m$p,3CNTO2i2;7__arith!t]$;i2<2H2!t[$<i2=2H!tg%=!#5t$n20010!s#$12!s/&i2>1a!sc$>i2?2H0!sW$?i2@1H!s1$@!sb=!s]'A7__sat17!s7$Ai2B!s7&8!s7$Bi2C!s7&9!s7$Ci2D5cstr!sh%Di2E4cstr!s4$Ei2F4TTK!sB%Fi2G;heq_!#U<&B212Gi2H7!s;$zc!s7$Hi2I5heq_X!s5$Ii2J!s5$N!s5$JO3!w8$!w_/g01fOQ2mO1S3sO2S3tQ2XQ3sg01gbS3u!|='!#Fe$3v!x'&w!#4c$x!wh$uQ3v!#54%yQ!sl%z!xK%3xQ3z!#?o?!#PG$!sN$g01h?!#??'Gp,2sc!#?D%2m!sb+O7Q!#K,%^Q1cg01iV!sS>6S3{O1!#Lt'3S3|!se'[!#Wj'g01jmO4g01l?S3}Q!sY$3}g01mQ!#K}$GO2!sd%~!sd'}Q20!sO$g01nd!#LW'g01o8!s40T!#XR0O4p,1pg0204Q1TQ1U!#Oy'21DQ2m!{S&S40!#L_'7O3S41!u,-!sv&g00_:O4S42g00`JS43!u0%43!uc'44!s\'ZQ2_!sD%!#=,&3!sA+g00a[S45!sd&5!sF13P!#L2&0O2O1S46g00cOS47!sV&7!sV0g021bg0236S48g024ES49!sP$S4:O1Q48Q49!#>W%!tR,0g025RS4;Q!sK%;!sK1OQ1Pg026jS4<!sH&<!sH/!#N0$!vV%=O2S4>O2S4?O2S4@!zG&|Q4@!zG@K!zG%!sN$1?Q3~Q4?!sW@O!sW%!sN$1?Q41Q4>!sW@S!sW$!sN%1?Q44Q4=!sW@W!sW%4Q4=g00]Q!{_/!#CI$!#dA,3S4A!z[0!#Cj$0!sG/!#[>$OQ42!y;'Q43!sG/CQ1?Q2a!yL,!x|&Q45!sM,!sk'6!xj'Q47!sD3g00dcg00f3S4D!sK&D!sK/!{00!yx$U!#b|$4EO4S4Fg00gBS4G!sb&G!sb,!xW'HO2S4IO2S4JO2S4K!xW%4AQ4K!vt@\!vt%!sN$1?Q4BQ4J!sW@`!sW%!sN$1?Q4CQ4I!sW@d!sW%!sN$!vn%4H!sW@h!#NL$aQ4Hg028D!sP=kg00jTS4LQ2Ig029\!#5O0!#D`$!#5R'4MQ2I!|M%Q1Qf0O1!#3z&1pO2S4NO3i2K1mpB012KQ2nQ1PQ4NO2Q2kg02;1S4OO6Q4L!z20^!sx$!#\o82Lf0!#\Z%i2L1g!t$$LS4P!sk+!x7'Q4Pp+01_!s~'f=O6!sE'FO1fNO6p+01[fmfiQ!uf$Q!uE&!#]V'!xu$Q!s4%g02<\S4Rf0O1!#>l$!uI%!#PO$!#Ov$!#OH${Q2zQ35Q31Q!#Nu$31Q34f]O4S4S!s3$7Q38Q39Q3:Q!#Kk&!ty$O3S4TQ3>g02>0S4U!#;='4VQ2XQ12Q3vO2S4WQ3H!s7'y!#@G&S4X!s/'Y!u7&!sT%Zg02>XS4[g02?4S4\!s}%f1O3pB!#@$$M2Ha!uG$MS4]Q4ZQ4[!si'yO2S4^!#AR,MS4_Q!tj%3dO2S4`Q4W!sT'dO2!tg'w!tg,a!s/'b!t&&!tR%3d!tR,!tL'c!tL1wO2S4d!tL1eQ3?Q!#M}-{O3S4fQ!#Mi&!#M214QQ3!~%$g!#Lo/!#LJ-!sA%KQ3Lf=!#FU$V@S4hg02?!w<+O2Q4WeS4iO1S4jQ4af@Q!s3%kQ4Xp-0Q10Q3NQ3OO1Q!#Lv%Q3RQ!#Lb%Q3T!#HS8!#Iw9bg01MXS4l!sE7f3O6S4mO7S4n!#Ji`gQ3^Q3g!#JK&4oQ3jO7O8Q3kQ3n!#Hi$!#H]$!#HT$!#HL$i2N4__p!#Fq$N!ur&1?Q3of1O2S4p!w>'r!#G|0!s+$Nf0!#z\$cnt!yX&q!#H;/3S4r!#H3&O!#FM$22!s7$Oi2P!s7&!#F3$P!#HO$!#HIB!sR$>!#H>$!#H9H!s+$A!s+$B!s+$C!t>%i2Q!tO&1!s7$Q!tf'R!s=&3!s7$R!s+$D!s+$E!s+$Fi2S3PT!t,%S!s+$G!s+$H!s+$I!s+$!#8M$!#3w%Q4RQ4MO1S4sO2O2eQ2kQ!#6+&!#4Z'2XQ!#4A$!vh$!#4BG!#4244TQ3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ!|{+!|n:2XQ2m!x4&t!|n=t!#V:'!|I$Q!|Bx4mQ!#Sb0!#RU@g01_YS4uQ!#TI'!{]C!{U2f1Q3p!#5F$3q!wF&!{R8!$'F,cntO2S4v!{W1!t3$;!ya%!s+$!{>~!{>9!s+$Q!tP-!{$6!s+$!zy=2XQ4s!u}$!zi010Q1>!s+$!#p?$RQ1:f0Q14Q4RQ2kO!#TD,!#o<$rO2i2T1z!uG$T!#=00!si,!s{$4!{c'!si5!{q~!{q:1!#fz%cnt!tt$m!#Vm,4wO3S4x!|/=x!|/7!|+C!#]#@g01Y=S4yg01EQS4z!#[3&]O3!{V&!{TAQ!#gV%0!wt%28f!#^y,!w8-3!#Y$0O!#5o$!{4~!{4~!{4,4xg01N<S4{!xD-0!z@2f0!z-1T!z-<!#D7-6O4S4|!#DM2^O4S4}!#DM>`O3S4~!z^E!#AN'|O3S50Q3Cg01T[S51!#|A'52g00klS5!#M?$0Q1=!#|n$54O1S55!s<&2NQ14!ua$=g01U<S56!si'O!#iG$!xl$000S57g01UYS58!sH%Q2nQ4hg01Vf!#DA'1=O2eS59O3S5:!{c$BQ2XQ2P!sx&S5;g01WLS5<g01WhS5=!u$,>eS5?Q5>Q51!#kk25@Q!u%'!sA/!u0&Q56!sW4AO!#l'$!u5,BQ58!sM0Q!tv%C!tv$@!u8$o!tv+DQ5<Q5=!s~4EeS5FQ5EQ51!$7='5G!tl+!#sf&!te&!sI,HO!#nL$!t^,IQ58!sF%!tW&J!tW$=!tW$k!tW+K!tW%!sp,LeS5MQ5L!#4N5!$4A$4Q2t!sR$!{%%!#:2'5N!{0&S5O!#4V;!sA%KQ3Lf:Q4[Q4ZfGf0f1!{f&>S5PQ4ZQ4d!~r$>S5QfH!#GL$5RQ4af=!s[&L!s[1S!s[$^!s['TfM!s[&U!#>e$!#<a&!s%Eg0186S5VQ3Og01ZHS5Wg019nS5X!sD%[4S5Y!s1&]S5Z!s1%\>!#7P&5[g01\\S5!$9M$1]E!s-&nS5!$9B$6Q1BO1g01^OS5^Q10Q!sl$!#5r-7!s9'2O2O4S5_O3O2S5`Q!tT$Q!tO$Q!t8$:WS5a!t0%;@S5bQ!s%:g01;_S5cO1O1S5dO1S5eO1S5fO1S5gO1S5hO1S5!vS$jO1S5kO2S5lO3!t;+Q!t6$Q5hO2S5mO3S5nO3O3O3!tc'\!s+$`!sN'eO2S5o!sg0!sH2dO2S5p!sk%O3Q5W!uU2!sW'l!s>4!sf%bQ5kO1S5qO2S5r!ty6iO2!t+,!ts/l!sH'fO2S5s!ts6lQ5o!sb'g019BS5t!sj/g01_0S5uQ1!#qf'A!s%[L!#wD$!s$ES5v!yz%w!tu'!v6;bQ5qO1S5x!sV%yO3S5z!sU1!zK+7O1Q!zF&[!z9$[O4O3S5{!sv'xO2S5|!vb,!wV2!sN+jO2S5}O3Q!y0'O3Q5r!wD5!u42y!tf?_O3S5~Q!tM/!sM%~Q!t9%!s:%mQ5pO3S60!tE>!|L+z!u?-!{&;!vw2|!y90}!s[@yQ!tU%!sE1r!tb$!s:1!yT%=O2S61!x'-c!#AM$!sL1!$78'!s%$!xw$!s$'2!sb'cO2S6!{Y+O!z},<>S6!#bu%!#D?&O3Q!#|[,JS64Q10Q!s+/!#|m$8O2f4g01K;S65Q10O1O4f2!sO0!s>&f9!sY&=O2O4f6!s>'O4O4f1Q!t/5!s^'=!s^&<!s^$5!s^,f3!tY0:O2f7!s2&;O2O4O4O4!#ORC!s=8g02@9S66!#|'[!w{$7Q4y!#XK+O6S68!#PKI`Q4yQ4z!#3O$CkS69!v/$7Q!$#$%6Q1AQ2Y!xM%O3!s=0!#uC+6:O1S6;O2S6<!#Hc'O!tR-!v1OQ!u3L!tZ+!#;8$6=!uC+Q!u>3AQ2ZO1S6>!u</AQ6:!s`%?!u+O!#Tc9!#]w8?O6!u<HCO2Q4ug02@]S6@!xO,3vO2S6Ag02A@S6BQ3!$6F$6C!$$m'!t~D!tL?!vL%!#Mj%`!v['7!v^'=!vI,!w''D!~'%S6EQ6=O3Q3^!sJ&2YO2S6F!#NQ&!td_6?!{70!sra7Q3^Q6=!#aP&6G!sua<!tim!zi0!zo28O2S6H!zj+6:O2S6IO3S6JQ67!w>%!sZ%!sW&BO2S6K!s4';O2O3S6L!v`h!|f$!srM!#f=V]!uF$I!t1'!|[:@O6!#^UJ!{?/6E!vQ%6J!vV&!zc'O8!s$5!#gWBU4__x!#Ig$Ui2V4__x3!s4$Vi2W4__x4!s4$Wi2X4__x5!s4$Xi2Y4__x6!s4$Yi2Z4__x7!s4$Zi2[4__x8!s4$[i2\4__x!t>%\i2]5__x1!#mm$]i2^!s5$!#i#$^i2_!s5$!t]%_i2`!s5$!t^%`!s+$Ni2a4__p!sI%a!#KJOQ54g01KYS6M!#O4%6N!#Y@%1!#Oe'f=O2S6Of9!#O[+Q!sM+3Q14Q6Of;!sC-1?f?Q2Xf<Q!$/B$!#O6'!sT%1=Q1:f4f5!#>e$f4O2f8!$DK&f!#U4$!sY$=f6O2S6P!s@&>!s@,!th%!tk$:O2f;O2!#P6&f=f>O!$PA&0f9Q1:f>f?O2!#||%!$6D+=O2fG!tk-Q14f:!tn,;f<!#`2&!#Q8%6O!t%%f?!$RZ3!s+S!#eK&U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$!#Q4$_!s+$`!s+$N!s+$af0Q4qQ3tQ5HQ5AQ3sQ1oQ1kQ!$JD'Q2oQ1r!#fP'szc!$ch$!#Ut-hfCfFf}p+01mp+021p+025p+02=p,4FITNp,3STR!#g8%!#\t$!#_&-Qi2b2z!$93$b!s+$!#]|$!#^0$bi2c3H!{F&ci2d3H!{b&d!$8cDe2H!|E%ei2f2H!|_%f!s^CQ5Oei2g2H!~M%gi2h2H6!s2$hi2i2H5!s2$ii2j2H4!s2$ji2k2H!#id$k!s+$<!s+$=!s+$?!s+$@!s+$!#`bx!zS,!$\G%Q2^!$LG&bQ2tO4O3!zW%!#X['e!#a$+!s:-4wf0O!ub%@!#hc6s!#h_5!#j3+2lfW!#j:5=f0!#a}C!#i,v1!}R$>O2S6Q!#[?;!sA%!#qx5!#5m/5VQ3OQ5WQ62Q!#Sv&g02A^Q10!s:$!#MT-oQ62O3!s'$!#Mo2oQ5p!s:,!s4%!sL$!#Lt$!#Lr4!#K-/2O2S6Rf1!s5&3O2S6SO4S6T!#K3C!#AHED!#AH'U!#=iZb!#=?:5O6S6V!#>j~!#CW,W!tT;6O6S6XO7S6Y!#>sH!v8&!#Bi'`O3S6Z!#>k/!#vWEU!s+$V!#<m$!#<e9!|5$!xN$[!#9o11O2S6\f4O2!s?2!xm$]f6!#:3%=!#;$%!s=$^!#9j9!#9@6!#8\/1N!$t}/!#8G++01gp+02C!#7o%!u]%!#x%~!#x%~!#x%'!#4`5!#iF$jf!#SS$Q12O!#Av$TS6_!sP':!v4%!sH%6_g02BG!s9/1>g02BgS6`Q!%$Q+!#5x82XQ28!#t3%9O2p+01lO2!$IQ%3IO2S6a!#6=~!#6=$!$4f&IO2!$4c,I!#oH'!tR%1000S6b!#C?%!$4`/I!$4`2!$4]/!se,!z'$M!$&N88Q28!v4$9O2S6cp+02>O!sc%!#7f;!s^%!sS%C!sS-KQ3Lf;Q4iO1Q6bQ4kQ4afC!#kD$6d!#kD8!#84%!#d~/Q61Q5oO3S6e!s='pQ62O3S6f!#7^%!#7\;!#7b-4O2S6gf2!#\3,1Q6S!#[nE!#4OEH!#NI`6!#6`B!$Zb-MO2S6h!#Vlh!$6d$!#7a'!#8l}D!#PXA7O6S6i!$02Kh!s+,6Z!v8'!zt$jO3!#XV$4uQ!#ZV$6AQ6BQ1DO1!#\C,!#93WW!#99?!#9<&3O2S6kQ1?f5Q11f1!wy$!#8s%2f3!#9>35O2S6lf8!~J%!};&:Q1=!zr%m!uO$f5O!}|2!#KmN!#9Y0@!#9Y3+02J!#9^+jp+02Fp+02H!#9c%:!v5$;i2l!$9C%!#HE$l!#8J,B!#9t~!#9tMli2m!ts&!#JF$m!s+$!#:3Tp+01i!$3-4p+01l!wY%!#G|'p+01h!#:j7!$}qE!$Im&!$}t%S6nQ!$}i/8!#I{'f4!#xF$2S6o!tP$O!%1A'4Q6o!#@1$9O2!$~/A!#:i%!tV%!t<$g02CI!$\mCf3f2f1O:!tj$!$S+$Uf3p!%%y$6p!s7$xf2Q40O!{K&53Q6pO1!uw3!%%P+f3!%$j,!%4z$2O2!$RG$!t504!t5'q!t5&3!t52q!t5@4!t543!t5%Q!%5h45O3S6rQ26O2!wC/!x@$!wB$sO2S6t!#3u%u!wJ0tQ1>!wK&S6vQ6rO2O2f0!u>,5!u>'w!u>&4!u>-!sI%6!sI'!yO%xf5!sI$!tx67O3S6y!tx%!tW'6vQ6y!y:%zf!#B'$Uf8!sy'{!z\$Up,1p!v>$!zW<0!zW1!vR%!uL$|O!%9]31O3Q2L!s>&xf;!t~/27!ti/!zW/i2n2Hf!zQ$ni2o3H!%8q%o!z^$1!tk=!u4$!tm68O2S6}!tm+2L!%/F$6~!tf&:!tf$g02DfS7!~+$2V!tk$S71!tn'NO2!$6$>!sr&0Q2}Q2LO1S72Q72O3S73Q!$zi>33Q2LQ72!$yS%72O2S74!s:&74O<f5O4Q73!$6v/CO4!$712k!s9%36!tL$!#Cb%72O2!$7A;nO3!$7>Lp+01KO3!#T|;4!%#R$!|$,!s8&1=O2S75Q!|%$76!{f%77O2S78!#Dg;!sA%!$?@61!$?C4!#CV%Rf1!#CF+S79!$?XH!#p\'!#>f$26O!wy$:Q3^!#?&%!#q+167O3S7;!#lx26=O3S7<Q3gO3O3S7=Q6jO3S7>!#@j&!#?4EQ!#>h+4f!tZ%S7?!vm+!#Lc%S7@!#da+1O2S7A!#8I&7B!v}&C!|W$!#>2'f!%'d%p,1XO2S7!#;7$!#P-~!#P-Ui2p5cstr!$Bh$!$vM$!#=05i2q3Hf!t+%q!s+$!#_[=!#_X5!uz$4S7EO3S7F!zo1Q7F!w%&G!zn&H!vo&IO2eQ71eO3i2r2_!$uQ$r!s+$n!s+$of9f0f7f6O8!v781!v7/!sF$0O1!#:?&w!#:??5!#:?34!#:?%!se&x!se@6!se45O2O3Q6zf0!se${!se@9!se-6}O3Q4{!$jh-1}!sb>;!$c|$!tC$:O!#TZ&L!#98+3O1fDO6!si>:!$kr-6Q6|O3p+01Jf;f:f0f8O4!#;C5;O3S7J!|O&KQ!%K^':Q7J!#>}'!sY1<O3S7L!x}&!sV-L!sT8!~K$M!t/&NQ77!#>$-76!#>$,7OQ7M!#>$&1Q7N!t+%70!sy3>O3S7P!tO%!#5u$Q!sW$OQ7PO2S7R!#9r>!#<c1BO3S7SQ1b!#;7%0Q2}Q7SO1S7TQ2}Q1bO1S7UO3S7V!#::B7SQ7T!#::&TO2Q1bQ7U!s7'UO2S7WO<f?O4S7XQ7V!#:2/EO4S7Y!#:H2mO4S7Z!#:K%!u'+!}G$[O1S7\!#:[%2}Q7[O1O2S7]!#:c06!u9&^!#;,&!tV$_!#:|-21O3S7`!#;#PNO3S7a!#;&<!wu,RO3!wr,!#:f;!s[2W!s[3!#;$9!#;'6!#gm`!#:o-6!#::$!#U-3!sfK!#}D/=!#}D%!#;T1DO3!#;Q%!t:/!#S[NQ!#S@-7?!%/1%!#LG'14f1!#7c0f!#x,,^!#;X%!sW&!#Rd:!#;^-!wl,]O3fOO!#Q|$!#;j4k!#;p$!#;jG=!#;p$!#;jns5cstr!$h#$s!s+$!#;p;!s+$!#;i;!#73%!#9~%!#5C$MO2g02E@Q7QQ7Rg02EZ!$a<0Q1>!#45;!~\%!~L%!~<%7\Q!}o27^Q7_Q!}LG!}<>2!#s>$7b!#Dm<b!$f8=1!#b01!#s>/!#b6+62O3S7c!s='s!$Hi%!#rkB!$?K02Q6gO4S7d!#b-%S7e!}}C!#r?E!$3mEF!},$Q3^Q!#oy'S7f!#aFf!$0]&S7g!suC!#r$J!t$&Z!#_gh!xT26!#i]$4f4!#XN$7AO2S7h!y`%f5O2S7i!#_[14O2S7jf7O2S7k!z1&6m!#_EZf0Q4qp+02Y!#qt;29p+02Vp+02W!#_<%!%:h$!#4,~!#4,U!s+$!#3|_!#3D~!#3DD4v!$iB<v!$rKo!${$-b!$qXO4pQ6\!yn4NQ!$yT&!s+$!y$~!y$~!y$8O5!|p$!#_&$!$\{'5!#YcA!#Fo1CO3S7l!#Fo2lO1S7mQ!#Fg$n!#FgClQ7m!#FV&m!#Fg'7WO<f@O4Q7n!#FC/F!#Yx4n!#Yx'!tg+FO3S7o!#Z,'2}Q7o!uW$!{>5!#F:-2!#Z8RO!#Z8<7O!#@i+SO3!#F+@!sS/X!sS'!#<7B!#<@2!#<:'m!s/'!$V$$gO2S7p!$0/,!s/%!$X0'p!$0g'!#<X'!#<VBgf2!#wj%6O2!$UH,!s:%5O2S7qf3!s5&7!$Tm$!#w{`9Q10Q7<Q3]!$Hf-7<Q6HO3S7r!#v,J!#tqD!#\a+I!#Gm%!#v+0!t0_!#z:%!$HR&S7s!#?\e7r!$Kt16FQ6KO3S7t!u&hIQ4yQ!srM!#z/\!#}I&S7u!#z2:9!$KdL!x</7=Q7<!x<7!$K\L!#A/9X!s+$Y!s+$Z!#9H/!s%61Q1:Q7A!$ll-:Q7Af3!#s>/f1f5!#MZ%f3O2Q6P!#R/&:Q6m!$4K$!$H9%8f!#NX%OQ10f8Q1:f9!#[9$!#B:18O2f<!#X|-!#Nz$6!$r;+:Q1=!#BZ$v!#O+&7v!tU'8!$H>K!$G~N!#C&$!$GB/!#C22!#5m+^O3!#PD+fOfPp+02:!$G66!#<6$!#=HJ1!#=HM1!#=H~!#=HBi2t4MM__!s4$t!#PV-!tn-211000!s'$!sN$!#`5&7KQ7I!#^l/H!#^l+!#`,%e!sR,!#r~,!sB&i2u3Hb!$H]$u!tI$ui2v2NE!s2$v!#eMF!tu?!sL$!#fQ%!s+$!s^%1!$9D8g02FHS7wg02G[S7xQ2]!#t%$Q2LO2S7y!#}9/0!#kn'z!#W?%g02HnS7{Q12O1!$:%&!%1u~!%1u7!#qs'[O2S7|Q77O3S7}!#Se<}!#qTM!#q?Z[!#q?$~Q4yQ!#pTW!uP&f!sr%S80Q7C!%1m&!~x%Q!#oo~!#oo\!s+$!$,jN7}Q4{Q10Q7|!up&7wQ!zK/1bO2S8!to$Q!z'34L!sT+Q2G!sQ&2Q7|O2Q7w!ss%f0!s],i2w1c!sb$w!zg<!%2F$!%264!%1~F50!zg@!uZ$:!#[K&O2S83Q7|O3S84!zn<!sA%!znx7~!$eo&gQ7<O3O3!zn$~!zn]Q80!uW&7AO2O2Q80!zt~!zt~!ztC84!zt&83!zt082!zf7g02JAQ12!%9bG7!#NZ4_!#NZ%!$%A9a!#N/Nf}O3S85!%T%=11!&E]$cn!&&0$86!z[=6!#Vw{!$tj9o!#_tF3`!#G&&87!%JBQ!%Rg'13!#kA5!#Wp=!z~~!z~uO2Q7|!$_7,7xQ81Q7|O2g02L4Q7|!#5u~!#5u25!#H6%p,1X!tS$S88Q2XQ7|!s4$O2O1S89!zC=9!zCY!%$Z:!%Qa<!#sk?~Q4u!#6;+O7O6!%QQR2XQ80Q8!%Ex$!$o0&!z</f0Q88!$/-$!sp$!zD~!zD~!zD-O6Q77!$fW-!#><4!#\{%Q7EO3O2!#HN$!#6]'e!sX,7y!#H>$!sB-!#Ft6!#PN$2f0O2S8:!#Oy&4Q7A!$8c$!#Ni%2!$K:$56!#P@$f3Q12!#OI%!$^L$8!$qb+!%3-0!s%83cO!%9W:8<!#O|0i2x3of!$>=$!&6_$TQ10Q!tz5m!#K>&1>O2!u['2Q!$ZW$!u/$f0Q6^!tu'!t6%!#Al&10Q8;!sR+!$\@&!sJ,S8=!$\@'!#z:%S8>Q!s<'f!t6&f0!s~/!#:|F8O4S8?!#;#2`O4S8@!#;&>bO3S8A!#;,M~O3S8B!%^@9fC!u-$!#3Y;2XfH!sH+!#3`5!#WC5!#au1!#aa'!$Z<-7c!#aTF!#vo$!#w1/3Q7q!#a4c!$%1/ZQ6K!#Zi-!$%3'F!$&;5!#x;[!$Zt9i!#^jAF!ta$!$ZipK!#_``!$l&<8!#_3M`Q4u!#P2%8<!&6w+!#^{f!$Ys=!$6m'!%%?&0!%$<$!#3E$6^O2Q!$Z5$7Q11f5!$Z507O2Q1?Q6lf:O2Q2Xf5Q!#4a2!#]YW!$Yp2!$Y`,!#]T1fNfL!$Yt8!$zj$!#Jj~!#Jj~!#Jj&56Q8>Q1=O2g02Mhf2Q1=!#6J;!#6:$!#6&4!#5rF!#5e8g02NH!%\<%2S8C!#BF<C!#Q@7!$7S3!#4b$!#Q?H67g02Nd!%9],!{h:!tL$!s1$!#A'~!#A'~!#A'&3O6Q8;Q6`!#?1%O!#?J$2Q8;!xp$OKQ8;!$Cv$sg02OlQ1>O1O6i2y2OF!u5$yi2z2O!#`k$!%k;$x!$s7:WQ4EO1S8D!$V&%4EQ4F!&jd/4EO4S8E!$JE+2LQ7zO4!&0/&!$VH'4!sJ%UQ10p,2mmQ12O4O2S8F!#a3~!#a3@75Q14!s+$!#kC%g01L6S8G!%I^$LU!&T?%!#l1&Q!s@$f0Q3v!s1+15!%C|'!sF,19!sF/6:!sA/5Q2Y!s611B!s62;!s6-26!sq0!sA0[!s\0C!sl26Q25O1S8H!s>46;O1S8I!s>16>!uW/I!sY28HO1S8J!sq41A!st$O1S8K!t65>!v415Q1!ye$L!t'3J!sN46Q8K!s;61A!s{&S8M!sC2F!sS7!t$%S8N!sC8!t0$S8O!tJ5MO1S8P!s>2G!sN5NO1S8Q!s>5O!u24AQ8PO1S8R!s>2!wd58QO1S8S!u$8!s~$S8T!s[5RO1S8U!s>2I!tS5S!w17T!t}7U!s;4!xm6!te%Q!#KU&V!u+8!t,$S8W!se;R!se'X!sH2!yi58V!u67W!s;7X!s;1M!s1,2Q12i2{1nn0112{0002!#p>$K!s7R1!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7KS8YO!&A-$O2O3S8Z!#D-<Z!#nHu7;Q4yQ7=!#n2Z7@Q7B!#mz0f0Q8Y!#^dU1!#D_M1!#J>~!#J>1!u_&GQ76!#^0%10Q2R!s5$S8[eQ8[!#nK%2R!v7&!#Cu1!#Cd0f0!#Cc2!#CH+g02PM!${7:!&J$-p,2S!%;x%fvQ4{Q2IQ2k!&:>%12Q2j!&G\$!s}$K!%8f21!$~b,!#h8~!#h82!&$c%>O2S8\!{O=\f!$SHL!$>-'oQ!%66>!$RZf!$QzD!$QMo4u!$QM}7hQ7iQ7k!%<t&!$PpdH!%Cf<hp+02E!#V=$!$Pp@!%Ck~!%CkwXO6Q4MQ4OO6O<Q76!#jk0!~f@Q7H!~g7e!s_E6t!s_9!#Q:$g02QeQ2HQ2FQ3{!&bj%S8]!x<%Q8]Q2H!s2%g02R@!%0,C!sh%8fyO4Q!&Tc6g02S\S8^!#3w$Q2XQ!s2%!%_\%!#40%!#QQY!#3`,!#3x-!#QQ@!&n@+Q3!%VW,S8_!tn&_!tj&S8`!#44<`!#44/X!%Cp$Q1!&Q%o!#c6F!%q87!sw:!&t$D!sw1!#3XBQ1!&Pt%!#n'$!%dv&?Q3rQ!&HS%!xS&!#30+f0Q3sfo!#uz~!#uz~!#uz0!yc,8^!&P&$8a!y[&a!ur&!&P58!|+-TmS8b!|+-b!|+~!|+T3sO2S8c!ti&c!|#+d!|#=d!|#W!&Xy\!&|T'`O3S8!&PH&!saA8e!|H3!{MG!v6'f0!#z>$!&A~%8f!{L,!{F'!&HB~!&HB~!&HB1!{D,b!{D&g!uj&g!{DKV>S8h!{D-!s2$!&`N%!{Da!#buW!&gp'!$Pl'2X!s3'!td&S8i!{C=i!#k'X!{E]]!{7H3]!{7$A!{7D!u8$!s1$!zZ~!zZ~!zZ7h!zZ&j!yy&j!x7&!zZDWRS8k!zZ-!s2$!%^@%!#]z%IO1S8lO1S8mO2S8n!zu|!%^F$8m!%^F-!s4$!#HP$8nO2S8o!#<7$S8p!#C4%!%^I-8m!%^I?8n!#<v/M!#s|&!$>j>8oO2S8q!{u=q!{u/8p!#8:%6d!{{^!$>BE!%X118l!%X1-!{a>q!{a0!%Tt-!{g~!{gP!tb%!%TiT!{s,k!{s&r!{:&r!xg$!&h|;3!{v/XdS8s!{v-!s2$Q3E!#C\&!#X&$!s=&8L!''S,!&a,'2O3!zp'!|h&!s$%!#89~!#89823!s5&!to$!'B_$!u&2s!t~0r!#8K$tO2S8uO2S8!$w8<8!$w8:!#SQ/!{g4!$m4-Rf3!%ei0!s=%S!s=/!$2pa!$-N-3EO2S8w!|3&S8x!#W0B8!$0YC!$k^E!~@97uQ!%w:-g01NXS8y!siO87Q8xO7Q6X!#XK[!$0`9!#L7$EO2Q1!&1U&!%uY%7jf6O2!|A/!s@$2Xf4!|2&!$g%A!#Xu6!$06+8uQ4q!#Xs42scf8f9p+01g!#XlW!#df~!#df^!vf-Q8s!#4d%z!#4$%z!#3|4z!}t%8t!#4|3!#cA&g02Z9Q2kO1S8{Q!#I&+!$cj&!#jf&S8|f0!x$%!'Vl$4Q8|f!%<A+O2!$EN-f1!$EM-S8}!x>-4!s2'012TQ8{g00m1!tH,6t!t6,6!'$@$!se1!#g?&l!s+$!z-$3EQ8s!u;&~O2S9!zQ&1:Q1=Q2pQ8~O1O2S9!'-r+Tf0Q1>fXO6Q23Q!sW$Q1>Q!sH%!#f{0!t1,!#85+1>!t'-!s>%1!#7[-f0!#]Y&!sf-z!sb6z!s^'!$55|Q52Q57Q5:Q5;Q!&hL%@Q5BQ5CQ5DQ!&fi%GQ5IQ5JQ5KQ!&eQ96M!#8&;!sA%K!&e$'5PQ5QQ!&d\,5SQ5TQ!&d8:!#8C?!%<%+!$~g04!#8Y,4!&U=8S!s?1!#8g`_!|`$HO2S92Q4uQ!#8g'!#8dCy!t<U8wQ3^Q92!#L7G!$F$+IO3S93Q4uQ93O!$DYJ!&M'E!#_R;6X!t--6iO!%v&x2Xf3!#9V$!|['!#9<%Q6^Q6^!|M$6kQ1?Q6]f7O2f9!#9HQ!%uP26MQ4q!#f:&!$B^6<fYp+027!%uJ0!#8&,!#86$!&@r5!u[$!$k7$d!#G[Ge!s+$!&@XD6Me!s0$!'Qj$!&BB$i!s+$j!s+$!&@:~!&@:9i2|4AZ!$yP%|!s+%!#5x%|!#jx%O!xd%ri2}2PT!s2$}!ua+1!ua5012@i2~2PA!s2$~!sRD302PGpB0130!sRE12PR!sR$1!sR?!wa+ri323PF4!sY$2!t,E33PF3!sS$3!sS'1!sS<43PF!vJ$34!t$E53PF1!sS$5!u0Ci362C!t#%6i372C!s^%7!ywB@i383ST!x`$38i393TTK!s`$9i3:4TOLD!s4$:!uP+0!t{;;4TNO!wZ%;!u~E<3TG!y;$3<!u~E=5TPEN!tX%=!sUE>4TP16!sT$>!sTE?3TP!s3$3?!sSE@4TRE!u[%@!sTEA4TREC!sT$A!sTEB3TMS!sS$B!x\EC3!w3'Ci3D2S!w{%D!t4EE4SPA!w@%E!sTEF4SMO!w?%F!sTEG3S!w>&G!sSEH3IDX!sS$H!sSEI3B!t$&I!sSEJ2B!x?%J!sREK5Skind!sU$K!sUEL4Sreg!sT$L!sTEM4Smem!sT$M!xAEN3SZR!}?$Ni3O3FIT!s`$Oi3P2RQ!s2$Pi3Q<CEIL_RANGE!#7&$3Qi3R3req!sI$Ro").
Qed.

Lemma ntF_span_cells o : X + 16 <= o < X + 16 + 16 * szc - 4 ->
  (r_cells (get_shadow stF (fst b))) !! o = (r_cells (get_shadow st3 (fst b))) !! o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Ho. pose proof szc_range. rewrite ntF_cells. apply ntT_cells_other.
  intros [E|[E|[E|(j & Hj & E)]]]; try lia. assert (j = 0 \/ 1 <= j) as [->|J1] by lia; nia.
Qed.

Lemma ntF_span_hav o : X + 16 <= o -> (r_hav (get_shadow stF (fst b))) !! (o / 16) = (r_hav (get_shadow st3 (fst b))) !! (o / 16).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros Ho. apply ntF_hav. pose proof X_mod16. Z.div_mod_to_equations. lia. Qed.

Lemma ntF_rdv13 o :
  (r_cells (get_shadow st3 (fst b))) !! (X + 13) = None ->
  (r_hav (get_shadow st3 (fst b))) !! ((X + 13) / 16) = None ->
  (r_havp (get_shadow st3 (fst b))) !! ((X + 13) / 4096) = None ->
  rdv pans_mem o stF (fst b, X + 13) = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros HC HH HP. pose proof szc_range. unfold rdv. cbn [fst snd]. rewrite ntF_cell_read_other by lia.
  rewrite ntT_cell_read_other. 2:{ intros [E|[E|[E|(j & Hj & E)]]]; nia. }
  unfold cell_read. rewrite HC, HH, HP. cbn. reflexivity.
Qed.

Lemma ntF_unknown off h : 0 <= off ->
  cell_read (get_shadow stF (fst b)) off = Unknown h ->
  grp_hdr_cov stF (fst b) off
  \/ (cell_read (get_shadow st3 (fst b)) off = Unknown h /\ ~ (X - 3 <= off < X) /\ ~ (exists j, 0 <= j <= cnt /\ off = X + 12 + j * (16 * szc))).
Proof. ltac2:(KReplay.run1z (kr_t_ASlot_M5P ()) [] "#&elp%1p%2p%3p%4p%5p%6p'2g00?OS10Q10g0000p,4CE__O1g001N!s4/E2S1!s-$NS12f2O2S13g004kS14g02FHS15g02G[S16g00Z1S17p,3stFg00?2g00=0S18Q10p,1bO3S19O2S1:f3O2g02[OS1;f2O1O3g01Plg004PS1<Q!tC$FiS1=g00GlS1>O1p,3szcO2Q1!s1&Q!sD$QAS1?Q!s%E>O1O1S1@O1!s$7S1AO2S1B!te$\bS1Cf5p,1XO2g00kLS1Dg00XDS1E!s>'!tU$1Xf5O2O2Q1DQ1Ef6!sA16!sd$PgS1Fg02]IS1G!v;%Q19f7O3Q1<Q14Q15Q16Q!vW&3Q!vA%Hf7O2Q1;f6O1!sP$g00klS1IQ!v='QfS1Jp,1XQ1=!uX/KO2S1L!se%Ef7!ta%S1MO2O1Q1Ig01TAS1NQ!xn$!st$<Q11Q12f0O2S1OQ11f0p,3cntO!x`$P!ts$0f8g00HQS1QQ1Q!tF&g00GGS1RQ1R!tQ/SO1S1TO1S1UO2S1Vg00KRS1Wf0Q1W!t}$R!s%-!s[&XO1S1YO1S1ZO1S1[!x^'S1\!tV%]O3O2i201jpB0120O2O1O2O2O2f0Q1Mg02E@S1^Q!w+/8!w+3Hf8!vv%7!vv&Q!vq'Q1L!sB%Ef8!vS%!vP&Q!vK0!v+'9Q!t_%!tZ1g01N<S1_!t=':!sy%5!tP%f0Q1;f8O1O3i211c!sb$1f4!xn%g00S[S1`!xp&af8O2S1bg02L4S1c!wF$k2S1d!tY$JQ1Wg00o8g010FS1ep,2jnO1!tR$1ZO2S1fO2!t{%p,1NQ1fO3S1geS1hQ1gQ!sm&Qg00ElS1iQ!}]-Q1QQ1[Q1Wp,7stridegp,3idx!w5%S1j!t$-XQ1jO3S1keS1lQ1k!t$'ep,2scO1!sQ,!}k%!s>+3S1meS1nQ1m!sZ%g012fg007b!{q%p,1gO2O1S1o!sk,!t_'Q1oO3S1peS1qQ1pp,2SC!{1+!t1%2S1rQ1E!s3$!z4-T!~Q'sO2S1tO2S1u!s`$rQ1t!x}+!}x$>!x~%>Q1V!x}%f0!sM%p,1J!t</jnO2S1v!t<%jnQ!t&%wO2S1x!sN$vQ1w!t&1C!t&%C!t&0vQ1wp-!z'%0g01<jS1yg018VS1zO1g00boS1{Q!s3%1=JS1|!sP%=hS1}Q10!#7L$~f1g01K;S20Q10O1O4S21g01>FS22!s8$g01>dS23g01?HS24!s;'@3S25g01@RS26Q26g01A2S27g01ARS28Q!sQ&Q25Q!sG$Q!sB$B6S29!tX%DNS2:!u8$!~;&2S2;g01_YS2<Q!sA&>O2S2=O4g01E1S2>O7S2?g00WbS2@Q26O1g02@9S2A!t?:YdS2B!sB7Q!tr9Q!tm$Q2=g01CDS2CQ2;O4Q!tH%Dg01MXS2E!s`7f4O6S2FO7O6O8g01F4!sL,7O2S2Gg01FVf0f2Q1dg01GHS2Hg01GhS2I!zx%!s6$HHf!we$Q2IO3dg01I4!v&$2f1O3O4S2Ji224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!#4@$6i274__p!sB%7!yj+Q1Ef1f0O2!zH%f1!yF$2K!#=$$1KYS2LpB1000!s++125!s+$6!s+$7f!sj$G!zu$fG!{1$?O4i287__arith!tj$8i292H!tZ%9i2:2H!tX%:!tL%n20010!s#$12!s/&i2;1a!sc$;i2<2H0!sW$<i2=1H!s1$=!sb=!s]'>;heq_!#4b&B212>i2?7!s;$zc!s7$?i2@5heq_X!s5$@i2A!s5$N!s5$AO2O6!#8~&b!#8w,Cf9Q1L!#>%'!s3'1Q1Lf9!#>B,:!s?/:O2S2M!#9x2;!#9x$:!#9x6;O2S2NQ1Ef;!#9{E<!#9{7S2O!wk%;!tZ&!#:,'af<!#:,3<O1O3!#:$%3!tp&<O2S2Pg02^cS2Qf<g01RVS2Rf<O1Q1F!tL&=Q1LO3!s60!#?w+!#=o'2SO2S2T!sO<!#3$%UO3!uZ9>!uZ2S2V!w5$2Lf0!sI,!tW$!#:w$!#9{$!#9M$!#8i,!#82,!sa%!#7n+!#7I,!sA%!#7,286S2WQ1zg019BS2Xg019nS2Y!sD%[4S2Z!s1&]S2[!s1%\>S2\!uU+]g01:WS2^!sC%;@S2_g01;_S2`!sH%aO3Q!sE$Q2`O2S2bO3g01<>S2cO2Q1yQ1zO1O3S2dQ!#8O%Q1|!tp$!s+$!#87%f2Q!#8U$!sz$eO4f2!sG5~O4O4S2fQ!#8Z%Q23!#6HU!#7o$!xL$gg01Y=S2hg01M5S2i!sG-@O2S2jg01BaS2k!s9$KO2S2lO3S2m!#7%'nQ!#8F%!t[YgQ2<Q!su-o!su,FO8S2pO8Q2GQ2J!#6Y$!#6M$!#6D$!#6<$!#64$!#6+3!yv$0Q1Jf1!u-&qO3S2rQ1Ef1Q1Jf2!s=$O2f4!#6/$S2s!#68=2Lp,1XfNf?fBO5!#6$$!#5z$!#5tB!#58$!#5i$!#5dH!#5U$!#5J$!#5A$!#58$i2B1E!si$Bf0!~-/>Q!}]1>Q!}L=?!}L0S2tO2S2u!#5^$!sf'?!sv2?!sv>@!#4x2!~?0@!sp$S2v!~B{Q!|d-!{~cgQ2hQ!{i&jQ!{Y%2SO2O3!z\+w!z\,!zWg!t+%S2xQ!z;GPf?fD!z;~!z;@!z67@!y->A!y-&S2y!y1'S2zO2S2{!sg,A!sg$S2|!sj9B!zj2}O2S2~!yv/B!sg%30!yv~!yv~0!#<7,31!y~,32!y~q!t4+O3S33!z'HRf?fF!z'~!z'L!y/7C!#?A234!sO9D!zD'3!vE%0S36!xU&!sO1F!sO+7!s>$!#YQ&1O2Q11f1!#YN,38!sZ&GQ1QQ1VQ1Wf1Q!#X;%39O3!t/&!si'3!si%3!si/:!si&J!si,4!si+;!#AIv!s%+!vD'!s%-2WQ1zQ2XQ!#AO&\\S3<!s1%_0S3=!sN$[O2S3>g02A^S3?!s^$YQ10Q!sP$!#A8&_!s%'`O1O1S3@O1S3AO2S3BQ!#A`$!sZ$!#BU&]nS3C!t+$@g01^OS3D!sE$[Q!|&/Q1>!s9'!v?$EO4S3F!#BU+!t@$3AO1S3G!|Z%HO3Q3BO3!t?+!ts&b!tS$S3IQ2bO3!sF$!uA/!te$Q!t`'Q!t[/2\Q1Z!t['3EO4O3Q!t5$!s`/2]!ta&3GO2!tn+3@O2S3JO3S3K!t_,I!s`'b!tk&3>!tk&L!th%O3Q!#Dp0!#Dm7!s+&}Q10f5O2S3Mf6!#Da&O4f6!sA&!{A$NO4f!#ES@6O2!s[-4O2S3OO4O4!#EGf?!#Jz,3PO2S3QQ2h!sD-SO1O2!#5Y%!#E'chg01EQS3R!vy$!s+$!#6s+UO2S3SO3S3Tg01CkS3U!tw-YO2S3VQ!s:&!sX%!{c$WQ3Q!wb&!#7O&X!twD!#X:V!tB%!{R$YQ2CQ3V!t?+ZQ!#X;98O6S3[!vXFo!u%w31!tv$Q!tv+\!tv;9O6!tsF!tQ\2=!tQ+]!tQ;:!tQ1!sK9;O6O8!s$,!#<rFi2C4__x!#TC$Ci2D4__x!sH%Di2E4__x!sP%Ei2F4__x!#=L$F!#=R$i2G4__p!#:s$Gi2H4__p!sr%Hi2I4__p!sr%I!#7uA!#9Q$1f5O3!s2&!#g?$Qf4!{a$Q1Wf5Q1WQ1[f!yz$^O2O2!#Wy%1Q12f6O2!#jq&5Q1Jf6!#MB%!sH'!#7?$!#3v$_!#Xe$<Q3_f=O2f?!#\t1!s+;!#?`0C!s+$D!s+$E!s+$F!#?x$!s+$G!s+$H!s+$If0Q2L!#sS$cnt!#WZ&Z!#3^$`O2S3aQ1BQ11fD!#<a&S3b!#i6+fDp,1XfZ!#iN$!sI%f<f?f@fNfUp,3CNTO@!#A/~!#A/Bi2J2H!#p;$J!sp?012=!s+$0!sL%i2K1x!sQ112K!sQ+f0O1!sD-211000!s'$!sF01!sF[Q1IQ!#\Y$O1e!#_u,2PQ1;f;O1O3S3cg00hSS3d!sC&!#]N$=!#_@$<!#_@6!sB$Ef=!#_=+S3e!t:$VO1S3fO2f0Q3dQ3eQ3f!#AoL!t1/!#lA&!t1/g!#B6;!s`/H!s`%H!s`,!#Ja4!#=W%!#Jf+1!#<=`;Q2<!#Jf&=Q2lO3S3h!#;~3A!#6WlhQ!#k</3iQ!#jt&!#K`W!#Yw%!#\>%3j!#3^'2qf2O!#GW$!#iCHL!w=%!s-%f@O4!}l~!}l>Q2V!#KE%2!#H_&0Q2yQ1<Q!#JK'BQ!#J9+!#Iu'EQ!#Ic{!#8`/!#IW0!#EF+!#I[&]EQ!#Fv+XQ3F!#Ly$k!#Gc0aQ3B!#G~%S3l!#H'33kQ!#F^-!t20Q2aQ2a!sY5=!s+$`O2!#Ho+!t$&!sG/2S!sG0K!#GF&!#GJP3Of4!#G@,4Q1~!s,%!#G0$ef4Q3N!#FkF!#C{[!#CC<6O6S3m!#CC}3\!~BBQ!~B$!#EO$A!#HU'!#A]D7O6S3n!#A\N!s+$C!s+$D!~z&B012G!#@^6!|4$1!#@L%2!#I/%oQ1Wf3!#@O%0O2S3p!#@O24O2f5!#7A$3Q1Jf4!#@O8!{L$qQ11f3!ul%2f9!#@AW!#@5%!#@%$3b!#?I%U!#?I$f?f@fIfPO:!#4M~!#4M<!sd$B!s+$!#?5O!#?0<Q3feO4O4i2L2H!#wD$Li2M2L!#F,$Mf!y<$Ng00m1S3rQ1<Q3c!#=n2<!wf%<!#v,E=!$1&92`W!#t@%!st%!#>:K!xt/!sh'BO2S3sO2Q11Q3s!#m4&!#>C;!si7GO2S3t!si&t!si-!sY%!#>LY3i!~SD?!sH,!#MP\!#?8';O3S3u!#?8'!sa@u!sa$l!#36'!~dK!v+'1Q3j!#_L$Ef2f1O2S3v!v{4f2!}a%w!vy&w!vy&!}V;f0fK!wW$?fC!#>S~!#>S>O2!{2-!#Fi'a!#|0'!yH%=!{`$2g02HnS3xf0!$8r$N1v!tL$N!slI>!sl%Q!sg'!sb%!#co+!s_<@!s_2!|QN4!#d1%!sv%3tO2O3!|<=!sT$L!tL2L!#7]$!|/N!$2@@!#j~,;!s/-=!#ZP,!zYO!u&$!#j`&!#68%O2O3!z$1!u@$PO2!y|~!y|>!tt&A!vx2A!tx%g00jTS3y!uE$!wo&sO2!y&2!#<2$zQ3xf3!z=%O1z!te$Of1fBf0!$0#+!sU$BO2S3{Q3x!$I8$!$,}/CO!$,}2C!$,},:!t2&!sy-!s7%Q1;fB!ss-3xf4O1!sp$5p-0f0g02>XQ2Li2P4hintn01!v@%21012N1012Pi2Q1e!t8$QS3|g01WLS3}!tR&!tA$2LQ3r!{}$O2S3~!va$=!s+$Li2R2Hv!s2$R!s>'0!s2$012N!#;W>212QO2i2S3GE!u_%Sf0O1i2T1si2U1l!s]$12T01021112U!s'$!s_$T!tK%O3i2V1L!sc$V!#o]$!$>j$7O2Q1Cf8Q1VO!$3o&!s3'1Q1Vf8O!$40+9!s?/9O!#}g$!$G:,:O!$G:3:O2Q1;f9!#S~02MQ1Ef:p!#=/D;!#=/7!#;:$Ef:!t_$g02Df!tW0;O3S40Q2Og02bI!$Q-%Q1`p,2s!#Z/%!zm$!#Z~'>O1O2p,2mmp,!#4;%f;!#>,Q!{~'Q1EfA!$BZ%S41!#=w@!s[$F!s[%F!s[+!#=id!#U7E!#i&%=Q3SO3S4!#hA'44!#>LCD!#>LCDQ44!#=BTEf1Q1Qf!#j_%45O2Q2K!vG%!#=8%46!#HA$3o!#=5A!#4U$?fB!#Tb~!#Tb?!#?J%!$Ln%g00[E!s1%Q19!{`$4O3S47!#cd$Ef;Q1QQ47!uq$O2O2e!sg2p,1pO3S48!sW18!sW,O:O3i2W2L!|<%W!~F&Q1V!}=%^Q!{z$!#6M,:!sr%!#6M/;!#6M,7!#6s%;O2S49Q1c!{{PIQ41O!{f>IQ4!#]e~!#]e&43!#\L/!#]WZF!{8%!#]&Z1Q45!#E]$<f3Q1Ef2Q1Qf1!{P&:O2!#]&I!#38$JO2!{H'!#EU~!#EU@!#<Q'49!$EL'g02cgg00FIS4;Q1JQ1J!#N?&!#m1%\O2S4<Q1!#9M&4!wj$!s7$3S4=!y,$=!#{N$!sD+!sp'=!sp3!s\&>!s\$>O1!#9u2>!#9u$=!#fu6!$T1&!#9|02u!#9Y$f0!tK3>!tK:?Q1C!#9A$g01U<S4@!sW&?!un5A!uM&E!#9r%!s7%1Q4A!$'C+!sG1!ss'@!ss5B!sb&B!sb'!ut3!t'$;f@!ut7!#:G&!ut2~!ut,!tQ4A!tQ5CO!$I{&3{!#3N1B!#3N,6!t_&BO2S4DQ2QfBQ2RfBO!$7R,C!$Ij1C!$=0$4E!s90!$7u+36O2S4FO2S4G!$=j0D!$I'?g017ES4H!uK&I!uK-S4I!uN&J!vD$2Q4I!w&%1!ug'K!s?'!y+'K!sf0L!$02%!}~/S4Mg02dGS4N!sZ&J!sZ0O!t%&P!t%'OO2S4QQ!t:,!wG'L!s^0R!s^&S!t=3T!$9Jc!#7$3!$9OD!$H4ajQ2CQ2g!#7J3FO8S4U!#6rNS4V!$;c,r!#>y$1!$Gm,4W!#6^:S4X!$9V+VfAfN!$9V~212;i2X6__sat!#7k$Xi2Y!s6%!tF%Y!#6{:!t+$!$@{1D!$G;1D!$?a$4Y!#H$8E!$@J04ZO2S4[O!$H6/E!sy2E!sy&\!sy,3!#e3$0O2S4]!}>1F!sd&!}>9Q4HQ!|>&S4^!{Q'LO2S4_Q!|v5M!{b0`!|v8aQ4NQ!{~+b!si'RO2!|[6N!sw0c!s[&dO2S4e!s}1f!|^~!|^<!$I?+!{eSg!{e-xQ!{T?h!{T,XfAfP!$B+~!$B+'X!{@UF!$I==G!$AN&4i!{0'j!{'1G!sd>H!#Pm1!z}/H!s^&!z}>!zE%!yp'`O2S4k!zz6O!z%0l!zz6!zw$c!st0c!zt8P!#<r2!#Ls1!zh~!zh:!$J%,!zhSm!tF,33!zh@n!zh,ZfAfR!zh~!zhX!yr7I!zX+o!yu+!sO8J!zC0!#e'+!sI-L!sI&Q!#~0-M!#~06P!#~0$!#_y%!$I2&5!yB&S4p!s>$O!sT$!#_:&1O2S4qQ1;fR!#DY$!#K'$!sV$r!z@$V!#T'$s!t3%!{@,4p!#G:8t!#Dm55!{l0u!t`&!u,&<!sN,6!{I43i2Z2QB!x{$Zi2[2M!y;%[i2\3GE2!s3$\i2]2G!$7A$]S4v!s/$Li2^2Ho!s2$^i2_3off!w,$_!|g'pO2S4w!v,/!vT,6!vT+xO2S4yQ1;fQ!v@-!sP,7!sP&O2S4z!vP%!sC,8!sC-{!v`2!sL,9!~,'!vp9|!vp5!sb,:!#:\%}!se0S4~!u7'50!#4v>!st2?!tX5S51!#4K-51!#4K/!uB4A!sh7!#4^6Q!#G:&!sb,@!uB%53!se24!tO04O2S55!#5w4!sn,B!tR76!tR6!#n99Q1WfC!tZ&7!t'057!s|28!#nWBQ1WfH!sr&9!sr19!sr0!#nj4!#794!$,I%~f1Q3N!$+{-!#vE?!$JJ$=!s/&3WQ2;O3O3S5:!#o;,!s+$!$KX/!$Lj'!$[J$5;Q3SO3Q5:O3Q5;O3!s5$!#oaM!s+$CS5<!uV-!v@'!%1:$[f!$sq$5=!vG,3oQ5=O2f2!vE+!#8s3CS5>!#p:$!$%J%LO3!#8rC1!#8rM1!#8rVS5?!uV,;!xp&!zi15@!yd2AO3S5BQ1_!s]&<!s]&C!vK+f=Q4@f0!{2%!#Sj$OS5D!#8C$f<!sN-f0!sF,E!%/2$f<O2S5FQ4@Q5!{F'Gg02MhS5H!t;$!#31>!}=&S5IQ!}50;Q!|j8S5JQ4NQ!~Z&S5!sV'52!#@l158!sd8L!}S4g02NHS5M!tv$!y>$N!}2<!sA%!#@o1!$9c4LQ2bO3S5O!$7Q1S5P!$ug?3!$7G$1!s=4!$7L$S5Q!#c>_!}8&g!#kf$5RQ2C!s:&5R!~-'j!~--=O3S5S!#z%/!$70X!$QM;5O6O7S5T!t#,!u6?5Sg02NdQ3Y!$'B&!$6~T7S5U!$6r01Q4:Q1Q!s+$Wf2Q!$6Y%!$6721O2S5Vf4O2S5WQ5MQ3^!yE$!#8G/B!$6/77S5Xf0Q1B!#Q&$!#3U%DfdO6!#3WC!#EK~B212AO3O6!#3E0C!#3E1Yf0!tw&!#yW$Z!s+$[!s+$\!s+$]!s+$!#x[$^fQf0fNfEfIfFfBf?O!#ay$0f5!#Bp+Q!t/0Z!#3~%!#?8CfV!s^0[!#=W/[!#?$6fX!sX0\!~r6!#>p'fW!sR0]!t+0]!#MS7Y!#B:2!#MSj!$X55!#3k1!$eU'3B!$E9+J!$EI'!$DQD!#3d&5!$D[&Mf2!$D[+!$df33Of5!$Dz,5!$DhI!#`3@!%<&&3P!#>K$^!$dM0X!s<%_!#4,an!#3]A^!$_+/!$e`b=Q2<Q!u&M!#7W?T!#cK/S5`!su+3[!$EW_!%&3$!$E]%S5a!$_@9!}n$4f3O3Q1<f6Q11f5!#B+$!$:[$5!|/&Qf5!{j$f4O2f:!#5i1!#5uB!$^A-!$E+%S5b!$^2&Q12fGO2S5cfG!}/,c!}/3p,1Xf!$]q&AfCfQfXO!#5W$8i2`2H!#@D$`!s+$9!#6cG:!s+$<!#U0h!#6<'!$Elo!$]v~!$]v,B!$]v24DQ1;fA!#@b$dQ!$]q1CO2!$54,<Q3gQ1IQ4FO1S5e!$]R'gQ5e!#8@DG!#7:/f!#7:/fO2S5g!#8C/!#p~%!#80:H!st0h!st0h!#801!#pU%!#OAC!#uY,K!{~%!#qx%O2O1S5if!$_;FP!s`%P!s`,f!$$TfD!$$&\2?!$$&RS5j!$$,-f0!$$++3v!$#sES5kf0!v-&TO2fT!~2$L!$#u~!$#u'!}vBQ4F!#_P%4Z!#_5'4i!#^{/H!#^{6K!#^{-!#^i5H!#E-$lQ1;fM!|>$!#\V&!s+$^!u9$_Q!#\>/HQ4xO2S5mQ1;fL!s[%zQ4{Q4|Q50Q5?Q!#OS'5CQ!#O+,5EQ5FQ5GQ!#NUB5IQ5JQ5KQ!#ME5Q!#M5GQ5UQ!#Fs8_!#Fs~!#FsO!#FWSLf0fIf9fDfAf=f:!#FW-S!#F<@!#Fa%!#3q&Z!#F%7S!#4K/n!#4w?R!sR0o!t+0oO2S5p!#F+5T!#;{2S5q!#F/gQ5aQ!#=H&!#=>0^!#=>7^!#=>,LfS!#=>&!w,$!#=8~!#=8~!#=89Q5eeO4!#4r%!y_%Z!$;M&4C!$06'!$[x$5d!v|$!#8f,B!#8f$B!#8f+Q1IQ34!$[U&1T[!w0&B!y$0r!#YlA!sZ%F!sZ0s!y\0s!zb2!#;t%!zO5!#='&!#<x/@!#<x8!#<,84Q10!#Yt%3O1S5t!#3g<t!#Yv7!#YM,!#XqD!#Gk,!sH;T!#;}C!#WM@Q2h!#WK,6!#WMV!#WJ23o!#8x$uQ5W!vP&!#W#$3!#<F400!#H9:7f0Q1!y@$fS!#78%HfN!#78~!#78L!uL&5rQ1QQ1WQ1\Q4@!s5$!y]$!zB$!s3'O!$S<$!#s>,C!{10v!{1&!#g2'!sJ$D!sJ0w!t61w!t%&S5xf0!#d4+f0!$j{$6!tm'v!s]1v!tm'1!te/1QQ5x!$?8%!tR1E!tR0y!#d}+f0Q5xg02e8Q5xO1!t?,wQ5xO3g02eYQ5y!~6@JQ4MQ4PQ!$6o64k!|d=pf!$OD~!#bV&!#lX$S5z!%3{05{!#a4H!%7~$!#mh%u!sr&|!#a@'!$eXP4:f0!#5B'!w`%1!#l{+2!|S5!$^4%VfK!#ltE!#Ef~!#Ef$!xqX1EQ!$>u&5}!x|=}f!$|EY!#\n-!$|402b!${l5JO3Q5O!$zrL!%BX+!%Bu/!s='4Q!%BWH!#8ND!#i=<!$zOG!$nM\!$Ox'3n!t6/!{|C<Q5S!#j0,!$z2t1Q1Qf3!#4b%~!|6%<Q5V!#[F$<Q3q!&&b%!yv$WQ1[f3O2S60!#j=3!#:9<!$yL23a!#:H&V!#A\$!#:N%KfQ!%9g%9!}>~!}>JO4!#A#+5y!#8Y%g02JA!s8$!#B0$S61!$7Z?!#Vf$Q!$H//;!$>t&!#BN4!$@1%Q!$?{/@Q!$?h7!$aO74eQ11Q4d!$OG+f!$xAA!uV%!#KX$S6!xm$1Q62!sg1!#96}Y!#9$063!}:D!$aFC63Q2D!$aFTO!$a5&3Q46!#r[<!&2t&!vV$!#m_$fAfE!#WqE!$##~B!$wK&!$3a5Q6!%Z/&O2Q3xQ1!$oO%!zv;^Q4aQ4bQ!$Eb6!#Rt$O!t&,4@Q!$?K%!#CF'f!$v6@T!sc,5q!s[0v!$-I0!#o~=JO3!#9o%!#9RD3O!#oc-!$//3!zsV5|Q2h!#|;&!#|A'!#oA$XO2O3S64Q5;!#|JK!#A]J!$xb$!#}m%z!tI&5;Q64!#}_,!#8sV!w;0!#FQ-!#`v%!%M=$Q60f!#G0$5u!x:&2Q1QQ5~Q!%`@$WQ1[!&>H$!$0D%!#8gCf!&5f&4@Q!#wh%p!$J@$CfM!#L&E!|a~!|a%!u^&G!{W0!#hz'!#Kw&!$A70!sI$h!sI/!vu'5Q3z!}8,!tt$Of1fH!$z33H!}`1!$z1,IO!$jb2I!$^:,=!s\'!$z2/!s8$Q1;fH!su-!s='3|Q!$yM$I!$yM,!$yC1a2Hz!s2$a!s>-ai2b2QP!s2$bi2c2DM!s2$c!s+/O2i2d2QS!tn$d!#o:'!$y6;012[!#Y:$IQ4?O1!ur0?!ur4?O!&'|4?O2S65Q2Qf?Q2Rf!sk$!%qZ+!$a-&2vQ2{!$NB0A!&&^vQ4VQ!$[0-Qf?fI!%te~!%teRA!$Ym'2|Q2~O!$R,/B!sC+30Q34!vN'4E!vDtgQ!$Ux-Sf?fK!vD~!vDK4GQ1FQ4YQ4[!up&\!uptmQ!$Q$-Uf?fM!up~!upL]!#o|&j!#o|+oQ!#o|-J!#o|6MQ3;O3f?!#o~8!$O_$O!#o?$rQ4s!~F$tO1!#9l%4;Q!$Nk%Q12O3i2e2M1pB112e!s+$\!s+$]S6!#9<$!#pX9!$MS$N!#pM,1IQ4|O1!x&M!t]%53Q54!$H>FE!#Gf%!$I2067!$H>:5<Q!$Dp1I!$Dp~!$Dp'!#;$;Q4}Q4~!#]{'5@!#>H+4;f0!wY,!t;$Og02BG!$E:%Q5A!#p{1!%3}$!#pu%S6!uI%!#px&Nf0fKfBfFfCf?O;O!&AG$!$%q~!$%qz?!$%q265Q1;f>!z6$!$%n1@O2!#:N'!yV$!#lw,!sB$E!$vs&O2O1S69!t2$zO1S6:!$&5&69Q6:!{%N!t1-!%1k&p!$#j/!#[j8i!zd,jQ!#}N,OO2!$b;$fG!%\I~!%\I@z!%\I&}!#4D'35!#4D/E!#4D6H!#4D$:!#4D8!#}:$J!wb$!#3`@!#}/$I!sP%!{>1If0fFf9fAf>f:!{>yQ6:!#sw2ef0O1i2f1n!#B62Q1112!&MY$!%<F'!sY$\!#BdG]!sLCi2g3SZ!%>\$g!v$/i2h<CEIL_RANGE__!sH$hi2i1h!sG$!$jY$_o").
Qed.

Lemma ntF_shadow_other q : q <> fst b -> get_shadow stF q = get_shadow st3 q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NE. unfold stF. rewrite (smg_shadow_other nt_stT sc cnt (cnt - 1) mm p q) by exact NE. apply ntT_shadow_other. exact NE.
Qed.
End NEST.
End WithCeiling0.
