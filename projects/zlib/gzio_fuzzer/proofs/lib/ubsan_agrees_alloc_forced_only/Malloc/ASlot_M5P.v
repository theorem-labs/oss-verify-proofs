(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Malloc/ASlot_M5P.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 6 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocRep F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocHINV MallocKit_A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocKit_AB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import Malloc_fp MallocKit_A2 F_malloc_big.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocKit_A3 ASlot_W9 ASlot_W13 ASlot_W14 ASlot_M4P.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ASlot_M5P () := KReplay.lz_vm "#$y+C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6M!s>$4aptr!s~j!sy&7CeilWinAceil_window_holds!t6y;!t6-C47Corelib4Init5Logic8eq_ind_rI!v^vmeta00!w`v<get_meta_recC;!vXo9ASlot_M5P<WithCeiling04NEST6nt_stWI!vg72eq00!s@26Specif7sumbool00!wI83notC35stdpp4base6decide!s:0:!s:%_rel!s>'9!s9$able;prod_eq_dec!tQ,7Numbers7BinNums1N00C4!sb%7n!sB%1N6!s]DZ!s]6Z!s]&K!yL{1K!vI19Datatypes6option02K!u%?1!z4v8pu!z4%!{8wm_set_maplen!~jq!{8&W137enf0_st!u6v5!w|$K!|$;1!uIq<!s,%Kit_ABE!~k/_put_same!t?~F!t?4other!vtv9zero_hdrsC56Stdlib6ZArith6BinInt1Z3mul!{p@!|6>8positive!sKI3!tS<6to_nat!ts=add!{;xM4P=rec_!vF,!#8[~!#8[5T!#8[73and00!v,<2le!w6G1!uC~!uC29szc_range!#>Fu7cellval!#>Iw9cell_read!t'v:get_sha!#At4!#:-+3fs!{_>sub!#>m9x00K!w2~!#6pq9!s,%Rep<ticks_ok_wr8!#=<;4prod01!vT=snd!#4e?!#3s<3div!uS{8!uS'!ycv3wr8!#6@<shiftr!sF<4land!sdBlC:!#36~!#36%>!xn+same2I!#E|&gma!s'%00!#Ex'countable;N_!s2+!#3hu6!}Z%!#3gw8s!~`'!u-w_tick!xF=!#H4$!{q=lor!#BR9x!#G%w4UNIT!#6gvsize_class!t+v2IB!#8k{tride!#>$=t!#5y<list01I4!sb&9micromega:ZM!s1';!sw%!u$$!#Pn3!sr30K!sr56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!vV8!sI22!sIE!t7F5!u,D3Op2!spG4K!v_A1!wF<8B!v8&C!zU@CZ!sT$Checker_sou!w{?!#XK$K!sFA1!t@A=!t@0C!zk<4find!#Y^76!#^%$!#;k~!#;k'G!#El'_wr8_same_land!u-69SatDivModCZ_div_nonneg!s,&!#3`;7div_mo!#>R=modulo!sF<=mod_pos_b!x'@:comparison!x1>!sL/2!#:074True!#:2k3Lib9LiaTuning9zify_done!#4UE8!sJF7!sJF!}dJ3!#Iu75False00!zK~!zK,D!zK1other'!#8[?1!uvF3!u2~!u2,?!#BZ$_!#_a'!tC~!tC+Bzh_!vR,!#Z{$!|u<of_nat!~76;ZifyClasses7rew_iff!#Ze=ax!sjB9and_morph!sOB6eq!t:$!sLA5mkrel!#m'8iff_refl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#4V;3nat!#?>7!t6+@!wp%_!#]B$_eq!wS<8max_sp!#j4-!#H&-or!#:k>list!#>O7!#C\:3!#3OC5Psatz06!sOK2K!vD@!sEB1!t5K4!#?o=3Pol!sp8!u|;2!tDK5!sOK3!tmC2!sGC!w`L7!u_N1I!#Wbv_fp7slot_ok!#Rdw4o!#{Rl!#mN0_mem!zO<!#rK&1I!sHC0!#VUvreg!t&$!#wE0lookupC!#XG-;gmap_!s?&!tWu9s_!tY%s!u\v5rkind!yLx6r_kindK!u'|3!u'v;round_up_pg!{Xwr_len!#MC<prod!{4x4ghdr!#`'6>prod!#`-+!#`L5Z!sD-!tgu8s_group!#[Av:m_last_idx!#BZ<p!#`kw7s_slot!$1Pq!#hz+9meta!t1$!u3wm_avail!t%yfree!#qfw!t%%!zf{m!$&~p!#3{/m_size!#d0n!yG1_fp7az!#MZ$!{o;Amul!#V}1!#@f4!#WV/mod!#WVI8le_tran!$$X<=add_le_mono_l!sM<Dmul!sM+!tJ&!sT=?mul_add_distr!sO>7mul_1_!#jm83and01!sb<4of_N!#M`77iff_sym!sa34Znat3N2Z7inj!#P#6!sG+9is!u\&!#TBE6!#~p~!#~p2lot_geom!#3%vr_cell!yB-N!w8+Nat1N2lt!ua~!ua28ntT_proj!#='vare!$@rx7s_area!#<Cws_next_ri!#7kws_reserved!$E'wctx!w7x5s_ctx!#7cp!$9-/D!#>/'!#gw$!xM%!#3}69False_ind!|4~!|427ntT!$Gu~!$Gu47X_mod1!#5K~!#5K1?ntT!#4H$!#aL%!tH~!tH1:nt_written!#hFH5!tj~!tj2<nt_tail_hyps!v1~!v15F!#|n&9!tCw4P@mask_upto!$:{$'!#3=u9!t2+!u<{8smg_proj!t/xW148st_mode!#JLv9hdr_havoc!#Y{0inser!$RV'8fin_maps:map_!sB14gmapBgmap_partial_alter!$Q2vghdr!#`pk!#KB/brkstate!#:Yxc_br!$:Rw!#;Xl!s}/>c_mmap!#W<$!$MPw@c_free!$Ne$hea!#]Zj!{<'!s,%!#f4-1!~]{6sm!#=-~!#=-4:ntF_rec_m!$FW<>pow_po!#LJ&I!#~q<!$Lu<:pow!$%]C!$$#$e!#lY=!$/Z%7!$D}=N!#n]L!$-E+!#O0'div:!#S1$mul!v1=8mul_comm!xw{>smg!#_P%_invK!#u3:1!s@<2!y[~!y[2B!#BI&!#|s$zero!tK~!tK2CntF!#~@3!xF:div!xFA2gt!#C9H6!{+=add_0!#WdB0_r!yQ{9smg_slot!$hQ85proj!#4o{=smg_!#Lj'!$RS~2!xS3:!s,%_dec;Z_lt_le_decC!#8[y;grp_hdr_cov!{T~!{T5T!{T4!tL~!tL1A!tL1hd!{'|?!#5V$!w$,!|}B!$1k<7div_pos".
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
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
Proof. ltac2:(KReplay.run1z (kr_t_ASlot_M5P ()) [] "##4qp%1p'2g0000S10g001Hp,4CE__O1g0030!s4/4RS11g0050S12g006JS13g007jS14f1O2S15Q!s@$9[S16Q12f0g00:5S17Q16Q10f2p,2mmO3S18g00:US19Q18O1S1:!s`%:nS1;Q!sD$;BS1<Q10!s%$6Q10!tS$;Zg00<8g00<Vg00<og00=MO4S1=!t+'6O2g00=fg00?@S1>!sa$Q!s-2g00?bS1?Q!s%1O9S1@Q13p,3st3f3O2n20010!s#$2!s-$!s'$O3i201mpB0120Q1;!uV&1!uV+AQ!u33Q1=!sF'6O2S1BQ17Q1AQ19Q1AO1S1CO2!s9$8Q1:!s[$2Q!v~$@@!s\$g00A\S1D!tw$!to&!su%2S1EO2S1Fg00C<!s@'1gp,1bp,3idxO4S1GO3S1Hf3!t4&!t~$3!t~+I!tV$IO1S1J!x$$Q!u~/4O2S1K!v%;f0Q1IQ11Q10!sv$!uk'2Q13Q1Hf0O2Q1@O3i211q!vQ$1!sT$2Q1F!s+$6!t@'O3!vp'1!x~%D\!sG+Q!uq$!ss+!sO%g00F5S1L!sF$@O2Q1Ep,2G0O6!tJ%!v?&g00FO!{2&Q1G!tt&FO4O6f4f0O6i221e!sy$2f!wr$J!tp'3Q1Gf4O2!tw0!v6'5O2!u%,!tS%KO!um'4!tF$H@!tF5!tB%O6i232NE!sf$3f0O1i241si251n!w1$124!w1$112!s'$5pB2124!v,'5!yW'C!s5$B!wx02!zx;S1MO3e!yp%J2p,1pg00KOg00KlS1Ng00LJS1OQ!s%'g00LoS1PO1!s$'p,3szcO2S1QQ1?g00MTg00N4p,3cntQ1NQ!sT$2O1S1RQ14O5f1!v%$NQ!v%&p,1pQ1Qf1Q1R!{5$4O7O6!{Z/P7f1O2Q!tz$i26<CEIL_RANGE__!u|$6!y^%o").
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
Proof. ltac2:(KReplay.run1z (kr_t_ASlot_M5P ()) [] "#$f2p%1p%2p%3p%4p'2g00<oS10g001Hp,4CE__O1g0030!s4/QhS11g00RCS12g00KlS13g00LoS14O1f1O2Q12f1Q!s<$R_S15Q14O1O1S16O2O2g00SDQ11Q12Q13!sB$p,3szcO2S17Q12!s4%!sB$5!s%F!t&&8O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O1S1AO1S1BO1S1C!ta&4RS1Dg00U8S1Eg00VUS1Fg00X2S1Gg007jS1Hg00YPS1Ig00<8S1JQ10p,1pO3S1KO2S1Lg00YmS1Mp,1Xf3O2S1NO2Q!sw$ZJS1OQ10Q!w$$9[S1PQ1Ef1g00ZdS1Qf0O1O3i201vpB0120O2i211c!s3$1S1Rg00\AS1S!wS&p,3st3g00]fS1TQ!t[$Q1IQ!td'bO3S1Ug00N4S1VQ1Vg00^FS1W!sH1XQ1V!wq%LJS1YQ!s%,!vv&ZO1S1[O1S1\O1S1]g00KOS1^p,7stridegp,3idxO2O2O2S1_g00^cS1`!sk/aO2S1bO4S1cg00_AS1dQ1MQ1_!tL$XQ1]O2S1eO2S1f!s3&gp,3TK3O5g00_^S1hg00a?S1iQ1cQ!sD$st3O3S1jO1Q!v4+Q1jQ!v+,U!t,$b!y}'O2S1kO4S1lg00bVS1mQ1g!sC$!uV$nO2S1of0O5Q1hQ1iQ1lQ1oQ1jO3S1p!t41p!t44_Q1`!zN/qO2S1rO4S1s!v?%!t#/!s9&Q!yR%t!t&1tQ1s!wv%c6S1u!sQ'3Q!{@%vO2S1wg00cTg00?bS1x!|:'!w7,yO1S1z!wX%{!tH0Q1{Q1tO3S1|!~-$d4Q1|g00@@S1}p,2mmg00A\Q1xg006JS1~!w1%!sA$!sw$20Q1|O3S21g00F5S22g00ehQ1Jg00<Vg00f<g00fZS23O4g00h6Q1|O1O2Q22!sL%iR!s8&!ti'21!t[$jlS24f8Q16!}K$:5S25Q1PQ10!s;%3S26g00:US27Q26!sz%!sH'9!sH&8Q27Q28O1Q!}#'!sG$EQ1FQ1G!u|%g00kLQ1w!vX$Y!s%4!x5+29O1S2:!s2%;O1!s$$2S2<Q21O3Q1UO2S2=!{2%f;O2S2>O2S2?Q!~/'!~&'f!tS%0f:!tt&@Q1D!ti$6!s+$!#5e-f0!#6B$0!u~$O2S2A!uA6!tE+!}/$!t?4i222HkpB1122i231k!s?$3!t81!t/$S2B!s9$6Q!#7G'kiS2C!t?;!s[&D!tC4Q1uQ2<!t&$=O1S2EO2S2F!xc$0!sa$^g00lCS2Gg00m[S2Hp,2jnO1!tB$o9O2S2IO2!vG%p,1NQ2IO3S2JeS2KQ2J!sp'_!sJ-XQ1_O3S2LeS2MQ2L!sJ&!t%$sc!y7$!sQ&3szc!s>-3S2NeS2OQ2N!sZ%g010OQ!{U,1gO2O1S2P!si,!#5H&Q2PO3S2QeS2RQ2Qp,2SC!vw'x!t/%2S2Sg011mS2T!s8$Q13Q2;O1S2!yJ$VO2S2WQ11Q2SQ2V!t0%Q1rQ2DO3S2Xf0!s?%p,1J!t%/jnO2S2YQ!s|$jnQ!st%ZO2S2[!st$YQ2ZQ!sf%!s1$!x3&0g012IS2\g012iS2]O1g013US2^Q!s3&45S2_!sP%4SS2`Q10f2O2f1Q!s2%3O2S2aO4S2bg0151S2cQ10!sa$5OS2dg0163S2e!s;'6^S2fg017=S2gQ2gg017]S2hg018=S2i!t9%8hS2j!wy$j!s7%9KS2k!u&$4O2S2l!s?,nS2m!s?$]O2S2ng01:QS2o!sc$!sX%!#5W%2S2p!s9'5!s9+qO3O3O3S2rQ!sn&qO2O3S2sg01;4S2tg01;[S2u!sx$!sL+!{T$vO3O4g01<>S2wO7g01<^Q!ub&Q2hO2S2xg01=@f0f2Q22g01>2S2yg01>RS2z!y[%!s6$?2f!vw$Q2zO3dg01?^!t6$xf1O3O4S2{i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!}<$7i284__x2!s4$8i294__x!}X%9!x|+!z-'VQ1Vf!s-%]Q1^f1!#3T$O2S2|!v>$Q1MQ2|!~x%3pB1127!s+$8!s+$9f0!#:=$!|&-1XO3S2}i2:7__arith!tt$:i2;2H!td%;i2<2H!t~%<f1f0O2n200100001012!s/$00i2=1a!sc$=i2>2H0!sW$>i2?1H!s1$?!sb=!s]'@;heq_!#@8&B212@i2A7!s;$zc!s7$Ai2B5heq_X!s5$Bi2C!s5$N!s5$CQ2Xg01@=S2~!vQ$r!v]'!#5k%!#7T$QQ2F!#CG$D1z!tk$Dg01@YS30Q21Q1U!~:$<f5O5Q2Df0O6!t+$?O4!sS$2f;f0f9O7i2E1e!s9$Ef!yq$7Q2@O1Q1D!#:`+!sv$O2S31Q2>O2Q1RQ1DQ23Q1GQ1|!sB&2!s7$!#9+2f1!#9'%=!#9'9F1s!s3$F!t@01t!s|$!t=$S33!t@&!sE,p!tC&4!t_+24f;!#BV+!#=;+!s;,3S35Q27Q35!sH1<!sH/6!sH$6!#=b734!uB&>!uB8!#<`'=!sw/7!#<e&!#;G&0Q2AQ27!sR&1!#=4$38O1S39!tC?3!v_:G2N!|6%G!#<j$!#<e8!v7,BO2!tM+!#=,-3O1Q!#<r4!tM'!sh,S3:!#<w71oQ2EO2S3;Q!#<'%!#;e$!#;7$!#:U+!#9{5kQ3:O3S3<!#9{/!#9V-!sA%!#9V/Q2\Q2]O1Q!#9G%Q2bQ!#8o%Q2d!#6%+fQ2g!s%$hQ2iQ!#8F&!s+'!#6s'aO2O3S3=!s6'!ue,>O3S3?Q2tQ!#7O'3>O3O4Q2wO7Q2xQ2{!#67$!#6'$!#5z$!#5r$!#5j$!#5b=Q2|!tJ$S3@!tB/A!#5]&!s9'!#5b6Q2}!#5@$!#5:$!#54B!#4P$!#5%$!#4|H!#4m$!#4b$!#4Y$!#4P%3<Q!#4K%k!yD2!#4K&3;!y4+DQ30Q1jQ1U!sU$of=O5Q3:!#4A3G!s+$2f>f0f<f3O!vU%!#4D'37O1!yp;g01BVQ!#O1&3!#E5$xQ1fO2!s1']!s1,gO2pB1!u\$1000S3Cg01CG!sf,D!|/-]Q1x!|&$!s6&f!w~$^!s?$gO2g01Ch!s`,E!wp&!s}$Fg01DH!sC%!#=8$Dog01EUO2Q2T!td'eO3S3G!#BQ'Q3E!sE%3E!sE$O2S3Hg01F;g01FW!t9,IeS3JQ3I!|d:fHQ!#K1%!#Jw$3KO3!|m<!sX%MQ!sK'!|w'!|q4`Q10f1O2Q!#Bi+H6S3L!|}7g01HZS3M!}A9!}X@lQ2tQ3>!|q&O6g00?@S3NQ2gO1Q!t=9Q!t8]2v!t8+Q!t3Ag01I>S3O!t8U3>g01IbS3PQ2l!#3B'!tjB3P!tj-7!tj+!uIGm!tC$KO2S3Q!sh'8O8O8!#4_@!#4M'f!#5Z+3g01JIS3R!{?%Q38Q!s2+!#PV02!|s$f2!#PV&3S!ss&3!yq$!}+/!s++127f0fQfCfFfOO!ta%:i2H2H5!ta$Hi2I2H!#3%$I!#4`10!#B^4J2H!#3}$J!#5l$!sXC!to&F!to$e!s:$<!s+$>!#4K$i2K6__sat!#4[$K!#5j;!sn%>!sn$!#>2%3K!wW$AQ39!#>0+!vL+!#3\$!#>/<4O2S3T!#>27L2N1!vY$L!#>8C3K!#5O$3K!w[&!#52+!s9%3!#6]$!s9,!tl/!#BR-j!#BR%U!#>P%!ys%VO2S3WQ1R!#>{23W!#>c6g!#>c%X!#>cSbQ3VO3S3Y!#>c<Y!#>cl3=!#>/0QO3S3Z!#>2c3@!#=o%!v[%[!#=m~!#=mUY!#=m&b!zQ1U!#=m'X!#=m/!#Wa$Q1U!sX$!#dp'Q3V!#=t-!{<&3VO2g01JfS3\!#>N-Q3V!x{M!zh,VQ1kO3O1S3]!y$=]!y$P!#98V3ZQ2tQ3?!#98+!y3][Q3AO3!#6['!y1~!y1SO6O!u7%L!s+$!#C1&?f0f=f4f1O9!x[%!sJ%f0O1i2M1n!t7$12F01021112E1112M!sQ$FQ33Q3\!#O1$Q1r!#hD%2>!xz;Q3BQ3CQ3DQ3FQ3GQ3HQ!#A69!#CC+MQ1_fEO2Q1rO3O1!y><!sX2J!sX0YQ2Zp-0!wt-!y[6_!s<$!s+%`Q10f4O2f2g01L`S3^!yS$O4S3_f1Q2aO4!z1,!#@Zm!#HZ$ZO2S3`!#@ePQ!#@`8g01M>S3a!sB7f6O6!|$B`!#@N:!uTX!#71'`O3!uT$s!uT+!#@eD!},/i2N4__x!#?8$Ni2O4__p!#[b$O!xV3!#@L&16!}N-Q11f5Q12f4!#<A&!yS,Vf2!#]s+3f4!#]s%3bf5O!s@$3b!#a=%!~E/!#AF1!~Q/!s+$N!s+$Of0!#BK-NO2fN!#^L5fCfLO7!#3-,!#]R$!#ArC!sL$!#AlJ!|@2C!|@+!#Ay5!s+$!#Ao;S3cO6O6Q1FQ3!#[7$!~u$t!#]Y%1{Q2>Q!sJ&31g01MbQ1|p,2mmQ20Q1UO4O6Q2?Q3\!#^7-!s\,!#4`$f0O1!#4=>i2P2T!yJ%Pi2Q2T!y\%Qi2R2T3!s2$Ri2S2T2!s2$Si2T2T1!s2$T!#rV=Q2<Q!#u=%!t|$i!#wn3!#z-$!yI&Q2P!#z|/3d!yD%4S3eQ1{Q1iQ3e!#wG&!sr73d!#VM%f!#V:,4Q1mQ!#{H$3dQ1eO2!#PR%gQ1nO2S3h!ss33fO4S3iQ3!#{>+3j!#iE$O3!#t6%Q!#Es7e!v'P!uLB!$#D%Q3iO3!uW$W!s70!uW-3hQ!tobH!#F]%k!s]M3kQ!$&Y%4O2S3l!t<Q!uS'!w>-p,1XO4S3mO3O2Q!swML!sR<FQ1Gg00J2p,1p!#W^$!$-{'3n!#|c$MTS3oQ1Vp,3cnt!#\u-pO1S3qQ1HO5Q1KO2Q1NO2g01OW!su$3nQ1NQ3qQ1x!uH$!#Ou'xf0O2Q2T!#lX%xg01QOS3rQ3qO1S3sO2S3t!#KS$!#Zo;Qo!st,5O2S3uQ2Tf5Q3tO2S3vO2Q11Q!s;'!t4'RVS3wQ1xQ3pO2S3!|U+yg01S3Q3uQ3v!s[1Q10f0i2U1x!vT$U!yt$w!u9&!s9%S3zQ!v%%{O1S3|O2S3}!u~$S\!sy$uQ22p-0Q3uO2Q1P!s1%Q3uO3eO3g01TB!wx&2T!t=$!t8&!s4$!#sq$TgQ2T!#6s$O1i2V1y!sJ$V!sP%f5f5!#y&$f5O2Q3tQ3}g01UE!xw'!s%/V!t1/!s1:V!t^'!#y~%Uk!tX+VNQ1V!tX&4O2i2W1m!s]$W!s+$M!vQ$x!#{`&xO2Q3sQ3|g01W2S3~g01WWS4!t_-3rQ3r!tW:4!tQ&Q3r!zx$!w7&Q3qQ3{Q3~Q10Q!sr+3o!sa/3rQ3zg01X6Q3pQ3p!so'pO2O<O<OBO<O6f4O4Q!xk$Xc!y+'g01YEQ11!#_i%3p!#=V'3!s4$3!yp%12Q3p!uW%!sD+1xO!#kL$3xQ10!#EO?!~t$>O2!#>S$!|k$!$3=&41Q1^f:!#a{%!uU%3o!#~e%!#Tf'!s>$f0Q3K!s1+16!s1,3Q1ZO1S42!s9,z!sD/29!sj-13Q18!s6/n!sA05!sr&3!sY2YQ1yO1S44!s>12:!sN2!t93YQ43O1S45!s>54O1!s;25!sv$S46!s>/v!s^35O1S47!tn55!sy&S48!t;56!t;4;!sK57!sK4YQ48!s;615!sx&S4!ug3<!sS8!t$$S4:!sC8!t0$S4!t_69O1S4!sx/2E!sI3!vO$=!sa5;!v|64<O1S4>!s>2>!sc5=O1S4?!t{8!s~$S4@!s[5>O1S4A!s>2?!tS5?!w+7@!t}7A!s;4!tE5!te&=!$55$S4B!u+8!t,$S4C!se;>!se'D!sH2A!ty5B!u67C!s;7D!s;1C!s1,xQ1xn0112M0002!#T'$W!s7R1!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7KS4EO2S4FO2O2Q42O2!#ZvJp,1X!#Q]$MQ1VQ!#<s$?Q!sp6!#[6%!#Ua30!#AW$Y_Q2]g01Z?S4Gg01ZkS4H!sA%[TS4I!s1%\=S4JQ!s%$g01\\S4K!#3u&LO2S4Mg01];!sR%]dS4N!t-$`!#HH%Q!sm$Q4KO2S4OO3O3Q4GQ!t5$Q4M!sD'JQ!s{$2S4PO3g01^EQ!tX'_1S4Q!s1&Z!s-%`!#ke$[g01`d!sf$!tB%!$+H'14!s9'xO2O4O3O2S4RQ4PO3!tI'Q!s+$RQ4O!s:1g01aE!st'YQ1B!ub$2S4S!sZ'!u$+!s%%LO!$Ep&4T!t0$!t23!s_+TQ!uw'!s6+T!#ON+g01an!#I[$!#_z&O3!#_|1!#_[$!#`/36O2f5Q!#`&'f3!s2,!#`-E!#xP8!#^i98!#^iB!#`I$43O2Q3P!$,X&CO2!#^y5!t^P!#z0A!t;$p!#z'Hp!#`[;!t`t!#KS$y!uu+!vu;9O6!#b3hlQ2p!#b3%!s7%!$2@-lQ2nO3Q!$C=%q!s/'nQ3`!#Vj%!wv%!#3I%!#br-!#btN!s+$Ni2X4__x!#{@$Xi2Y4__x!sT%Y!s+$Oi2Z4__p!#M@$!#4V;Q11f6Q12f5!y^%2Q3S!#}B16O2f9!#LL'1M!#c4$!#Kv'f3!$/Z%^f5!#Kq$f6!|w&!u`%!#cF:!#cLBX!s+$Y!#cX$!s+$Zf0!$_+$!#V|&YQ1\!~}%Q17!#WU$!sD&4EfCfGp,1XfDfEp,3CNTO;!vr$!#oz{i2[2z!x+%[!s+$Ii2\3Hj!sE%\!s+$!#vL6!#9s25O2S4U!w#+!#]c,mO!w3,1Q3nO2S4V!#:4,e!sr,!sg7!$`a$Q2GO2Q!s^1i2]2Hj!u]$]i2^1!s1%^O7O6!#]-7g00P7!#^z%!#\?7i2_3SZR!uX$_!s<$2i2`<CEIL_RANGE__!sB$`!sB$3o").
Qed.

Lemma slot_geom :
  m_mem (get_meta_rec st3 g) = Some b /\ (s_regions st3) !! (fst b) = Some r /\ r_kind r = RKGroup
  /\ 0 <= snd b /\ snd b mod 16 = 0 /\ 0 <= idx /\ 16 <= strideg /\ strideg mod 16 = 0
  /\ X + strideg <= round_up_pg (r_len r) /\ 0 <= strideg * idx
  /\ (forall b' gh, (s_groups st3) !! b' = Some gh -> fst b' = fst b -> snd b' + 9 <= X - 4 \/ X + strideg - 4 <= snd b').
Proof. ltac2:(KReplay.run1z (kr_t_ASlot_M5P ()) [] "#$>ep%1p%2p%3p'2p'3g001Hp,4CE__O1g0030!s4+p,2SOg01bZS10p,3st3p,1gp,1bp,1rp,3idxp,1NO6Q!sGAg00QhS11g009[S12g01d<g01eTg006J!sa,O2S13O1g01fmS14g0000S15p,1bO2O3S16Q11Q!sg$gOS17g01h1S18!sY$iMS19g00<8S1:Q18g00ehS1;Q1:g00<VS1<g00f<S1=Q18O4g01iaS1>Q1:Q1<Q!s<+0YPS1?!s\&oS1@!tM$3S1Ag01j:!t|%O1O6Q14Q18p,1r!tk%B!tk+kWg01m2!sA$1g01nLO3S1CQ!uy$RCS1Dg00?bS1Eg00^FS1F!tS$!t8+GO2S1H!su%Q1@g01ChS1IQ1Gg00KlS1Jg00LJS1KQ!s%'g00LoS1LO1O1S1M!s,%NO1S1OO2S1PQ1EO3S1Q!s{$DQ1E!we%O2S1R!s:'Op,7stride!wP$S!tO+Q1I!sA,Q!sx%T!sx&U!sd%g00N4S1Vp,1X!sm1Wg01ogg021F!v/%O1S1XO2S1Y!t[+g00KOS1Z!s`,!tm,[O2S1\g022_S1]!vG%O2S1^g023?S1_!tr$7Q1_O1Q19Q1^Q1_Q1;Q15g00;Z!xN'@g00=MS1`O4S1ag024Y!xi-@Q1`g025:O6S1bQ1_O4Q1>Q15Q1aQ!s7&f1g025X!xp2_f0!xn%c!tW$:Q!yS$Q1@f2O3Q1AO3S1dg01YES1e!ue$VQ!x_'f3O3S1fQ!x?$R_S1gQ!x&'hO2S1ig00YmS1jp,1XQ1J!sD$S1kO2O2!sq$jQ1WQ1kO2Q1fO2O2S1lpB1000!s+%i202ghpB1120i212b'!s2$1S1mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2S1uO2S1vO2f0Q16Q1BQ1CQ1HQ!y_&RQ1D!wp%g0274Q13O1S1wO2S1xO2g011mS1yQ1w!u2$KQ!zP%zO1S1{!u8&V!s%$G!yl&|Q1Zg010O!sq&}!sD$!se%LO1O2S1~!us%X!sf&OQ1}O2!zf+Q1}!sq$!z\$Q1y!vA$j!s<$kO2p,1NO2g028RS20!tc'!|C%21!s6$g!s%-!s?$!sC%2O1!w;+E!sm%!u5%p,1N!wH&!tV$!z<%cQ1dQ!x]&i!tO$VQ!uS$Q1}!{A+23O2S24!sd$S25!xA,VQ24!su&!sA$6!xL&!xI/!xC%!x=%Q12g00U8S27g00VUS28g00X2!zh%Q1AO2S29Q25O2g00ZdS2:Q1EO1O3!vS$DQ1Ef0O2S2;!wY-ZQ1Of1!vR'!uY/yg00_A!tu$3!sN&2!v;%!w?$JQ!#4F,!s%:z!vx'!s$4!u[0i223off!u\$2!~F']!}L$@O2S2<!~Q+2<!~Q%!}e&2<!}v22<O4g00]fS2=!}2%Q1AQ24O4g028o!~212<Q2=!t4%!#:p$!ww$4O2O3g02:!#:P/!#4r,2;l!zu%2>!vE$Q2>Q20Q21Q1{O2S2?!vC%!sV,=G!sV&@!sV&@Q!sK5>b!sK&A!sK&AQ21!sK3@@!sK&B!sK&B!tH'!wT/g!{U,!w6,!sq%e!st/A\!st&C!st&C!xD4g!sn2S2D!tb+!}A$!sZ&gQ!|I$!z%$!#9D'w!}T,EQ2B!tR%!}N$C;!tH$!sL$!t^$24f0!tS$f0Q26!t1%2Q27Q28Q29f1O2Q!{3+!yJ'31o!yH$!s7&g02D[!#9P2g00F5S2E!t8$jQ1Zg00lCg00m[S2Fp,2jnO1!|=$o9O2S2G!tG%!y#$NQ2GO3S2HeS2IQ2HQ!sm&!#4v$VQ1OQ1[O2O2S2J!s]-XQ2JO3S2KeS2LQ2K!s]&!t<$scO1!sQ,3szc!s>-3S2MeS2NQ2M!t9'!#5I'!#=--}O3S2OeS2PQ2Og02EFS2Q!#6Z$fHO3S2R!xP%!#6j$2S!s4'P!}''S2TQ2Q!#>%22U!#5L&!#=m,2VQ!sg,T!}l1S2Wp,2SC!#?R,2scO2S2XQ1y!s3$Q2DO2S2YO2S2ZQ11Q2XQ2YQ2Vf0!s1%p,1J!sf/jnO2S2[!sf%jn!sf&\O2S2]!sf$[Q2\!sf&!s1$1@g012IS2^g012iS2_O1g013US2`Q!s3&4SS2aQ1@f1O2S2bg0151S2cQ1@!sE$H6S2dg0163S2e!s;'6^S2fg017=S2gQ2gg017]S2hg015OS2iQ!sQ&Q2fQ!sG$Q!sB$8=S2j!tc%9nS2k!x4$!v|$lg01IbS2mg019KS2n!sA$LO2S2oO4g01<>S2pO7g00?@S2qQ2gO1Q!t79Q!t2$Q!t,&EO2Q2mQ2oO4Q2pO7S2rO8g01<^!sb,hO2S2sg01=@f0f2Q2Eg01>2S2tg01>RS2u!}$&tg01?2f0f2O2Q2uO3dg01?^!t7%f1O3O4S2vi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127S2w!#:-&O!~T%D!t&%2S2x!#;<,7S2yf0!zM,fPO2i287__arith!t%$8i292H2!t#$9i2:2H!t3%:f1f0O2n20010!s#$12!s/&i2;1a!sc$;i2<2H0!sW$<i2=1H!s1$=!sb=!s]'>7__sat17!s7$>i2?!s7&8!s7$?i2@;heq_!#4:&B212@i2A7!s;$zc!s7$Ai2B5heq_X!s5$Bi2C!s5$N!s5$CQ!#3{%!#3J$!~t%PQ2OQ2RQ2TQ2UQ!}6'!|i/1R!|i0!|D/!sA%[Q2\p-0!yV$^!|0$Q!|8&Q2bQ!{|&Q2d!{G:I>S2z!zR9rg01M>S2{!sE7f3O6O7Q!{>+rO8Q2sQ2v!yY%!yM%!yD%!y<%i2D4__p!x=%DS2|!u'&11Q2;!#8_$!yC0!s+$DS2}f0Q1x!#8L$fSO3!y=%!y7%!y1C!xM%!x~%!xyI!xn%!xc%!xT%!xI%!x@%!x7%O4Q1\g02F7!#DM'!#6z-V!tz%!#Fz,2~O2S30O2S31!sY8!sF$!#GE$!v1$@!#<7'f2!v9$1DQ1Vf1f3O2!s/%2!#E-+S33!sF&!~C%!s/$!#Ft&f3f2O2S34!sR%Q34!sR&2f4!sR%2f3!sr,g02FYf2!vD$3f1!vF0!s-%0i2E1p!vk$Ei2F1m!s1$Fi2G1n!s1$G!u8,33!x3$E!s+$F!s+$Gf0Q30Q32Q1|g02G@Q2~Q1~!v'-!|4<!#;Y&JO3S35!|A>!#:+1!#9_92wQ!#4=1RO2!ys~!ysJ!uv<!ui@1D!vf%O2S36!ut<!sA%!#37,!#3:4g0145S37!sA$a!#Rl$2f1g01L`S38!~e$O4!#3]AQ!#3X:!#3P84O6!#;^AoQ2mQ!#<P%!#G0%2S39!#;f%!#45-!sm>g018hS3:!sx'!#<[$!}[+3;O3Q2mQ!sG%39Q3;O3!t0'!#52CH4__x!#:U$!#9k$D!w%,11f!}A$!}L,!}z$!tJ,!}=$!s5,!#Bt,!#5^&H!#5d$f0Q1RQ1w!#5d%UO4!zo~!zoJO5!tT&=fAO5Q1DQ31Q1XO2g01@=S3<!vm$!v&%!#Q[$|!#>c$XO2i2I1z!tY$If0!sB$[!#5p1!we,=O2S3>g02Gn!#J32!sM+3O6!t3+Q3>!t4&Q!tR&=!tR/!t<%f0O!#W<&!tU'!t',g02HW!#Gd,1!t+/!se$!#H%-!sm&g02I8S3?Q16Q1vfKQ3?Q1BQ1ufJ!s1$CQ1tfI!s1$HQ1sfH!s1$QQ1rfG!s1$RQ1q!#5[DLO3S3@!#>vbQ2|Q!#<O0W!#<O~!#<OJQ1Re!v&$SQ1pfC!s1$UQ1ofB!s1$YQ1n!#5}<!v3@!x+$2J!#M%/3A!x#$S3B!#67<B!#Kf,!s%,!#BN2!#65$!#6;-4O2f2Q!#66'f1!s>&3O2O4S3C!#6GC!#5m>!#4X%!#5#'lO3!s4%g01:QS3D!#4w%!#67%g!|Y+EO3S3FQ39O3!#5J$!sH&MO2S3G!#5J%!#6RG!tR3!s/&lQ3F!t&$39!#6S%G!#6HI!#6@$i2J4__x3!s4$Ji2K4__x4!s4$K!wH0!}E&Vf0!#][%VQ1Z!#AU$!#6k$!#Ah$!sL'1!#U=&Z!#A,$S3H!sK$2O2f4!#6u;J!s+$Kf0Q1X!#p+&!#4P+GfAO5!|B~!|BLY!|B%\Q1mf3!#cW-fBf3!#CZ%4!#cc6[O2S3I!#c:$3JO!#cU,3!#mV,O!#c\%3K!#c\%Q!#j544O3S3LQ1hO2Q!sp'3KQ3L!sT85O3S3M!sT$S3NQ1jQ2J!t2&O!tT+3A!s9&PQ3M!ws$0!s|$N!t/%!~e:g01Qo!#lF2:O3S3QQ1AO3!#qW&2ISS3RQ3QO1S3SQ3RQ1AO1S3TO3S3Ug01TB!#bT&2Q1:O1!sI$2!{t%1:Q1:g02J!#^_&3Rf1!sI$f0!#^x$2Q1!xw%3g02JN!xV%O3i2L1y!xi$Li2M1x!s1$MQ3QQ3S!#[p%3SO2Q1AQ3T!s7'TO2O<f7O4S3VQ3Ug02JoS3W!uU,;O3S3XO1S3!#5?$EQ3RQ3X!~Q%ZQ3W!uR&[!sD'TO2S3\!#9J+VO3S3]!#6=>!x14AO3S3^!x_&!w{&3PQ3^O2O2S3_!#9z<!sq4FO3S3`!sq5`!sq%a!#F94!#7'9!#6Sf!#DN+hO2O3S3bQ2mg01;[S3cQ!#5N139!#6z%!#6o$EQ3GO3S3dO3S3e!sn'!{&$f!#E$'!#6\&g02KRS3g!twVbQ2mQ!t\09!#6~,dO3O3S3hQ!tC0!#HO86O6S3i!#7CJ!#7;$!#73$!s+$D!wY3!xH$f0!x:%!#3n%Vf1!#7I$3HO2S3jQ!#ud&!xw&f1!sU-f2!#7O+3f4O2!xr%k!s[&f5!#7RB!#GU+!y[$!y{+JO3S3lO2!#7m5Q3lfDO6!#7p$i2N2H!#9u$N!#7|$!#7J11!#7v7:!#7|$!sRE!#7v+i2O5cstr!sA%Oi2P4cstr!s4$Pi2Q3Hf!sA%Q!#8H:!#9:%0O1!#6m&M!#5o<Q3VQ3UQ3YQ3ZQ3[Q3\Q!~Q@!}y>!}I~!}I2!{J/eQ3EO3!{<$!#dS/!#@='!|Z:3i!t3Nh!t3:!|1q!#<Q$j!#ZS$kO2!#M,$ef5!sD-k!#@O$k!#@^&!{]M1VQ3l!#6M+!{XC!{R~!{R+!{I%!{A%!{:K!t$-211000!s'$!sL$3Q1lei2R2Hf!sV$Ri2S3Hb'!s3$S!s+$!#g2$1O4!s$5i2T5SPAN1!sr$T!s+/i2U2SK!s2$Ui2V5so_a!#Q]$Vi2W4_H1!s~%Wi2X3_H!#Cx$Xi2Y3_H!vg%Yi2Z3_H!x}%Zi2[3_H!y8%[i2\3_H5!s3$\i2]3_H!#FX$]i2^3_!#3|%^i2_3_!#j#%_i2`6Snogr!#__$`i2a3_!#j8%ai2b3_!#il%bi2c2_!z>%ci2d5Ssmod!s5$di2e4Ss1!tU%ei2f5Sspa!#`C$fi2g3Sli!s3$gi2h4Sid!#?~$hi2i4Sb!s^&ii2j3Sb!t<%ji2k5Skin!t0%ki2l4Sreg!s4$li2m4Sme!#aW$mfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4!#F%'Hi2n6so_memi2o6so_regi2p7so_kindi2q5so_b0i2r6so_b16i2s6so_idxi2t5so_lii2u7so_spani2v6so_s16i2w!s;$modi2x!s;$31i2y4so_ni2z6so_fiti2{8so_!w>$i2|7so_hdr0i2}6so_q16i2~!sn$loti308so_m!s2%18so_availi328so_freedi33;!s2&ablei349so_mapleni355so_scn6!|L%!|\'H112n12o12p12q12r12s12t12u12v12w12x12y12z12{12|12}12~13013113213313413512Vi361spB2136i37<CEIL_RANGE__!s<$7o").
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
Proof. ltac2:(KReplay.run1z (kr_t_ASlot_M5P ()) [] "#%T5p%1p%2p%3p%4p%5p'2g001Hp,4CE__O1g0030!s4-2L6g00QhS10g009[S11g01d<g01eTg006JS12p,3st3p,1gO2S13O1g01fmS14g0000S15p,1bO2O3S16Q10Q!sj$gOS17g01h1S18!sY$iMS19g00<8S1:Q18g00ehS1;Q1:g00<VS1<g00f<S1=Q18O4S1>g01iaS1?Q1:Q1<Q!s?+@g00YPS1A!sb&oS1B!tS$3S1Cg01j:S1D!u,%O1O6Q14Q18p,1rO2S1EO3S1F!tw+kWg01m2!sD$1g01nLO3S1GQ!v0$RCS1Hg00?bS1Ig00^FS1J!t\$!t>+KO2S1L!su%Q1Bg01ChS1MQ1Kg00KlS1Ng00LJS1OQ!s%'g00LoS1PO1O1S1QO1S1R!s2%SO2S1TQ1IO3S1U!s{$HQ1Ip,3idxO2S1V!s:'Sp,7stride!w\$W!tO+Q1M!sA,Q!sx%X!sx&Y!sd%g00N4S1Zp,1X!sm1[g01ogg021F!v/%O1S1\O2S1]!t[+g00KOS1^!s`,!tm,_O2S1`g022_S1a!vG%O2S1bg023?S1c!tr$7Q1cO1Q19Q1bQ1cQ1;Q15g00;Z!xW'Bg00=MS1dO4S1eg024Y!xr-BQ1dg025:S1fO6S1gQ1cO4S1hQ1?Q15Q1eQ!s:+if1g025XS1j!y#2cf0O2S1kO3!tc$:Q!ye$Q1Bf!{1$lQ1CO3g01YES1m!uq$ZQ!xk'f3O3S1nQ!xK$R_S1oQ!x6%pO1S1qO2S1rg00YmS1sp,1XQ1N!sG&tO2S1uO2!sw$sQ1[Q!s9%vQ1nO2O2pB1000!s+%i202ghpB1120i212b'!s2$1S1wO2S1!w8$yO2S1zO2S1{O2S1|O2S1}O2S1~O2S20O2S21O2!x'$6Q21!{=$2:Jg00P7S22p,2mmO2S23!{w'050S24Q12Q!sD-5g00=fg00?@S26Q15O1Q!s-31I!s%2O9S27O3S28!z['7Q18!xg&:Q18Q1>Q1@!w>+p,1pO3S29Q1DQ22!wo%EO3S2:!z;+Q!}5-!sS$;O2S2<!{d/Q2;!{]$!{Z%2=!sb'Z!s?,\O2S2>!td-!zM'5!zM$hQ1ip,1pQ1j!tV'26!sK$O3S2?!s^$!zw%!{37hQ1if1!sb-1kO3S2@!y|'lQ29O3S2AQ!ym&rQ2;!y#&!tr%qO2S2B!y#6!xy%!xs&2C!tW$B!s%$!v@'2;f2O2g011mS2Df2!sy'N!#4'&oQ!#3~%2EO1S2FO1S2GO2O2O2S2H!uH'a!s{%O2S2IO1S2J!uV$BQ2I!}c$BQ1dQ1fQ2IO4S2K!},$!s:1Lf3g02MjS2Mg00X2S2NQ22Q29O!v2&4Q2Ig00]fS2O!t;%f2f1O4O2O3S2Pg02OES2Qf2g00iRS2R!vl%!|-221t!v+$2i231v!s1$3i241o!s1$4S2S!w<&!sf&Q2R!~d+3S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2!yF$]f!|R,Q1FQ20Q!s:%!s1$10Q1GQ1~!s:&!s1$10Q1LQ1}!s:&!s1$10Q1UQ1|!s:&!s1$10Q1VQ1{!s:&!s1$10Q1WQ1z!s:&!s1$10Q1YQ1y!s:&!s1$10Q1]Q1x!s:&!s1$10Q1`Q1w!s:&`Q1wg02Oa!{W'>!|o'Q!#;l,3S2^!sG'h!z|'Q!#64,3S2_!sG';!#6e'g02QTO4S2`g02RnS2a!w/&a!s_/bQ10Q2T!se':g02TIS2c!sR&c!sR,!sI%g013US2d!zH'BO2O1g02UgS2e!s[&e!s[52WEg02X_S2f!sK&f!sK/!u/0!t%$5!t%%4g028oS2g!s\&g!s\,!|%'hO2S2iO2S2jO2S2k!#6R$2^Q2k!w,%!s1%10Q2_Q2j!s:&!s1$10Q2bQ2i!s:&!s1$!v,%2h!s:&TQ2hg02I8S2lQ23Q2\g02Z8!#C0%!t\%!#76&g004RS2mQ2`!w+-Q2`Q11Q2`f0!wB0i251gpB0125g00F5S2n!s_1O2Q!wz&f5O6p,4MSmmO6Q2lQ28Q2[Q2mQ24g00:5S2o!vc$5!tV$!#8k$3S2pg00:US2qQ2pO1S2r!sV&nQ!sA$;B!w-$5!sa%O1Q1e!sf-6O2S2sQ27Q!#E?+!#9k%tn20010!s#$2!s-$!s'$Q24!u`$4f0Q27O3i261m!uX$6Q2sQ2oQ2pQ2rO2!s1+!sU%!s5,!sa&Q!t0=7O3f0!sT$n!s`$7O2i271e!t5$7f0O1!sn$n!v&'O2!ub$2[hS2u!t='t!sn%1f0O1O2i283HeqpB2128i291n!ss$9f0O1i2:1s!tZ$12:!tZ%12710129!sV$:Q25g02\G!t;%1!we&:Q2ZQ2m!~/%!xw+1>Q!#<Z<!t>$!#<E$!y'%fb!~k'f=!s}&<Q2Y!uR$BQ1sQ1^g00lCS2vg00m[S2wp,2jnO1O2g00o9S2xO2S2yO2!tE$Bp,1NQ2yO3S2zeS2{Q2z!ss'ZQ1K!s+$SQ1_!|e%|!s]-XQ2|O3S2}eS2~Q2}!s]&!t?$sc!zh$!sQ&3szc!s>-3S30eS31Q30!sZ%g010OQ13O1S32!s],!#G<'32O3S33eS34Q33g01QoS35Q2T!sP%g02ISS36!#9+&O1S37Q!s6$!|D+1S38O3S39g01TBS3:!#?}$!#55$O1Q36!sr%O!#>3$:g02J1!s9%Q36f1!sI$!y0$!#EU%!y>$3g02JN!s1$2O3i2;1y!wm$;i2<1x!s1$<S3;!#:m'37!vC&37O2!tm-Q38!s?'8O2O<S3<f5O4S3=Q39g02JoS3>!uU/?!#B=%37O2S3@Q!sD$!uc/A!sG'8O2S3Bg02EFS3C!x@$SfaO3S3D!#C%&SO2S3E!s4'TO2S3F!#=H$S3GQ3C!#Kf23H!#LU&!#KR+Q!sg,XO2S3I!#>7-S3Jp,2S!#A7$!s`%2scO2S3KQ2D!s3$!#A%+2FO1!u:%LO2S3MO2S3NQ10Q3KQ3M!t3&2|O2S3Of!s<&p,1J!t'/jnO2S3P!t'%jnQ!sq%QO2S3R!sq$PQ3QQ!sf%!s1$!#Bu%Bg01Y_S3Sg012iS3Tg01^ES3Ug01ZkS3V!sI%[TS3W!s1%\=S3XQ!s%$g01\\S3Y!u3%ZO1S3[O2S3\Q!s^$Q!sY$!sQ$YO1O2S3]!s9'YO2S3^O3S3_O3g01anS3`O2g012IS3aQ3T!z6$2d!s0$g0145S3b!tO%4SS3c!#Lt$2S3df1Q!s5%3O2S3eO4S3fg0151S3g!{E$g01H6S3hg0163S3i!s;'6^S3jg017=S3kQ3kg017]S3lg015OS3mQ!sQ&Q3jQ!sG$Q!sB$8=S3!}y&9nS3o!ve$IO2S3pg01IbS3qg01:QS3r!sL&KS3s!sL$O!#FY$2S3tQ!s9&o!s9+uO3S3vO4g01<>S3wO7Q26Q3kO1Q3h!tZ7Q!tq9Q!tl$Q!tg&!z|$xQ3qQ3tO4Q3wO7S3y!t$ap!su$!u6%PO2S3z!t$&!s},!sfDg018hS3{!s7$zQ!s/&xQ3vO3O3!sv&O8O8O8g01<^!sv,lO2S3|g01=@f0f2Q2ng01>2S3}g01>RS3~!#6N$!s6$?2f0f2O2Q3~O3dg01?^!wv%f1O3O4S40i2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x1pB012@i2A4__x2!s4$Ai2B4__x!#:V$B!|p+!#3+&^f1f2O2!#M_%Sf!s0'I!s0,Q1Zf3!#9w&^f4f5!#Cd$!#M{3!#N%&@!s+$A!s+$Bf0!#X6$!#4l-KfVfbfnO6i2C7__arith!u@$Ci2D2H!u0%Di2E2H!uJ%E!#8&$!#?^,1!#?_$00i2F1a!sc$Fi2G2H0!sW$Gi2H1H!s1$H!sb=!s]'I7__sat17!s7$Ii2J!s7&8!s7$Ji2K5cstr!sW%Ki2L4cstr!s4$Li2M3PT!sA%Mi2N;heq_!#[%&B212Ni2O7!s;$zc!s7$Oi2P5heq_X!s5$Pi2Q!s5$N!s5$Q!w<'!#Ta%Q2O!#;k&CQ2|O4O3O2eQ2<eQ2lQ2=Q2Xg02^9!s4$>Q2WQ!#>|%~Q2}Q!#=u$34Q33Q3=Q39Q3?Q3@Q3AQ3BQ3DQ3GQ3HQ!#8h&!#812Z!#Y}$!#UU'41!#8:/!#7m-!sA%!#7m/Q3SQ3TQ3U!#6y0ZO2Q3_O3Q3`O2Q!#6W'S42!#6Z&Q3b!sP$!s+%ef2g01L`S43!|}$O4f1Q!s2+S44Q!#6S%!#3@X!~M+!#3C$QO2S45O3!#4M/!#4J`xQ3qQ45!#5A&46!#4BI!th+x!t]2O8O8Q3|Q4!z5%=!~t%!~k%!~c%!~[%!~S7Z!#4'$f1!~R+3O2S47!sC&2!x\$f3!#Y95!~64!~0,\p,1XfZfbO5!~#%!}y%!}sC!}7%!}h%!}cI!}X%!}M%!}D%!}<%!}5%!|~%!|s%!|j%!|a-Z!|a8p,1XO4O3S48!{N,eQ2>!|m%?Q2VQ2m!#U3$!#JK+h!#JK&!#^A8f0!#^;-!uP$5!#^h8!#D['6S49!sx+2n!s1'f0!#HW%!s@&49f0O3S4:!s8%Q4:!sD-f1!tC,i2R1E!wq$Rf1!#_\149Q1kO3Q!#N3$!u=+4Q1c!y,$!sk+fF!uD$1f!#J@$:!#\x$4!#_i%2BQ1uO2S4;!v~$vQ2;O2S4<O2Q1mQ4;Q4<g01JIS4=f0Q4;!#M4-Q2vg01WWS4>!#i-$MTS4?!#M:%Q1NQ1PO1Q!sC$f0!#El&!#_i$4@!s>0!#`%'4A!s>,t!sI3!sd,B!s~12E!t62o!sy/C!sC2R!s6/q!tn24BO1S4D!sI-2G!t%24CO1S4E!uQ5pO1S4F!s>44DO1!tn42FO1S4G!s>44EO1S4H!sk5!sV$I!tC5o!t-&S4J!s[5G!tH64HO1S4K!sS5I!sS4OQ4J!s;61o!t$&S4L!t,5KO1S4M!s[8!t0$S4N!sC8!t8$S4O!tR5LO1S4P!t85MO1S4Q!sV5NO1S4R!s>5O!v+7PO1S4S!s>5QO1S4T!sk5RO1S4U!u88!t-$S4V!s[5SO1S4W!t35TO1S4X!s>5U!wQ7V!u57W!s;7XO1S4Y!tr5!tu%RO!#O{$4Z!u<8!t5$S4[!se;S!se'\!tG5YO1S4]!u15Z!uF7[!s;7\!uF7]!t?%^!s>,IQ1In0112900020010126!s7R1!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7:S4_!s:4O2Q2xO2S4`!#cK/4`O3S4aeS4bQ4aQ!#br-!}9$Q4?!#b`%!}Y$PO1Q!t'6S4c!#c?14cO3S4deS4eQ4d!#LA&5Q2TQ39Q3<f=O4S4f!#LQ3!#_S&iO3S4g!#L^=4=!#LJ<=!#LJ&p-0Q1B!#K{&!#Kv7!#K`%f!s<+cQ1Bf1O2S4h!#L#-!#L50!#L2fs!tM$DO2S4i!#Yb&qO2S4jO3!#X,$;[S4k!sL$!sG+tO2S4l!#X,'!#Ka&g01M>S4!tD8f3O6!#KGBi2S4__p!#Tn$S!vU&!#KF%!td&nQ1sf0!tP$O2f2!#K03Sf0Q4=p,1XfDO3!#Jv$i2T2H!#Gx$T!#K&$!#J|GE!#K&$!#J|y4=eQ4=!#oM$Hf0O1Q4<Q!{e/!zq/!za5!zTl!zWSdf2!zM02!zMj!yy%!zS%4iQ3tO3Q4l!#Qz$4i!#SYJ!#aG+!zD:4O6S4o!#RjO!zG+!zJ%sQ1Z!y&%!zD$!#Rr,1O2f4!#R`?!z\,!#Rg+fDfj!#R`/!zb~!zbc!#wk/1000!s'$!sT$4O!#_i$R!s+$0!{8$!#PM0!#P0'!#Qa,!s;+!sc&n101124!t-%1250!so$!t/$R!t5%!$%f&f9!#vB%CQ2U!$2/%2@Q2Ag01@=S4p!$&:/!#T&3!$2_,4!#wN$4Q1cf3O2!#wU'!$&q-f=O6!si>3Q!$:R52O2O3fFf4f3f0f1!#Ra'!$:;-4O3S4q!#52%rQ!$9e'vQ4q!#e8$!sY45O3S4s!sY$!sV0s!sT86O3S4t!t/&up,1X!sX&!#`4%!s>$vQ4!#6N$0Q1HQ4u!s~%!#aI;!$#F$!$<t,;O3S4wQ1C!#v`%BQ36Q4wO1S4xQ36Q1CO1S4yO3S4zQ!#wf>3;Q4wQ4x!#>:&xO2Q1CQ4y!s7'yO2O<f8O4S4{Q4z!#=b/>O4S4|!s3$>!tj,=O3S4}O1S4~!un$I!tj$}O1O2S50!#>50>!tx%51!sP&4yO2S52!#>N+lO3S53!#d->!wG4EO3S54!w/$!wD,4vQ54O2O2S55!#7Q;!sr5JO3S56!sr66!sr%7!#8&Kd!#?,rzQ4jO3S58Q3q!#7r&tQ!#>b72KRS59!t8U!t&%!#e5+4oO7!#7m[!#?/$1!#?/%!w2+f1!v|$f2!#cU1!#7m4!w@%!wa+NO3S5:!w^%Q5:fGO4!tV$!#7y~!#7y'i2U5cstr2!s5$Ui2V!s5$!#66$V!s+$!#8?/i2W3Hf!so%W!s+$!#8L5!#8D+!#3h&t!~s>!}E%!}5%4~Q!|h251Q52Q!|H@!{o>!{>71BQ!#li,4!#?bl3tQ45!#?b,!#xb5!t09!#kh,!{D:!#?y95O6S5;!|tHtQ!#He%!te,!#lGR!{r4!#@d/2!#@d&0O2Q47Q1mf5!|$&3!|$+!#lUB!|2/1ZQ5:!#4`,!$QA-!|8&fmO6!t|$!#A5~!#A50U!s+$!|$6!s+$!{yF!#A?>!#3S%4rQ48!#<[&Q48!#=H$!#=m$e!sJ,!$Jo&2B!sB'i2X3Hb'!ss$Xi2Y2Hf!tG$Y!s+$X!s+$!#zP$1Q2lQ2SQ2T!x8':Q2HQ2PQ2m!s2$!$3l+1:Q2Qf3f0!#BH%9Q4pQ!$JK-2KQ2Lf4Q2MQ!$Iw$1C!$Iw%2JQ11Q2Jf0!$J&$Q!$I}'4f3!$I}$!sy$4f0!su:!$AL%!sx'S5<g02_kf4g00SD!$1t&!#U/$!#Th$!v2$!#Ts&^O2O2g02aeS5=f5O1!v\$1Q1Bf6Q!$Td%4AO2S5>O3!sB7@O2S5?!sB8!tD&O2S5@O3g00ZJS5A!vm'0!$3`'!#If$Hf0p,3cnt!#<^$!#@R$Bf7Q1Z!#B0&2GO2S5CQ1^f0Q1^Q1S!uH'S5D!s]%EO3O2i2Z1j!vV$Z!$%O$!#NY$!sw'!uA$!#6k;|!#WX;!~}$!#6c%g01CGS5F!$7k25GQ2q!#C/%1SQ1IO3O1S5H!#Y1&!sT,Z!u8%g00_AS5I!so2O2Q1X!xm%1000S5Jg01DHS5K!sO0!$-W$Dog01EUO2Q2D!$9q&eS5LO3S5MQ10Q3I!s@$!#~x$O2S5Ng01F;S5Og01FWS5P!u>4QeS5RQ5QQ5F!uu%O2S5SQ!u@'!$@R&^Q1SQ5I!sI'O2Q1T!u,/TQ5K!sC%Q!t^%U!t^$F!t^$T!t^+VQ5OQ5P!t8,WeS5XQ5W!#T/\!#T2H!#T802Q3dO4f2!s='h!#T?<S5Y!#Cb`s!~+$FO2S5Zg01;4S5[Q!#[S14AO2!#Cl3!t=:g01I>S5\!#=9UiQ3qQ5Z!$%F&5]Q4o!t>-5;O8S5^!#D>Ni2[4__p!#5f$[!wT0!}<%1!#\Z$!uW%!~h%!#;i$f3O2f5!yU'_!#DT:!s+$[f0Q4=Q2DfRQ5CO2fRp,1XfJfO!#;<&i2\2H9!tT$\i2]2H8!s2$]!$3JD^2H7!sR$^i2_2H6!s2$_!s^CQ4=ei2`2H!#Vs$`i2a2H!#F+$!$5'$T!s+$D!s+$E!s+$G!s+$!#V?S!t^$R!#Dq$m!#51+!#70/7Q5@O3Q!#6r-!#6V'8Q!#6&$!#5}/!s`+8!sp28!sp>9!sp4!#6m-9!sp%!#RO=!#Ps'@O4!#6z2!#FU,Q5GQ5JQ5MQ5NQ!#4I%SQ5TQ5UQ5VQ!#34{!~Fb5ZQ!~66@!~67!|qQ!|iD!t2$Q!|QLT!|Q%T!|Q&Q!#Dg/\!|EI!|?%!|9M!s0$`!s+$!|,~!|,'9!{'>:!{'5!s^+:!s^>;!s^2!{a/;!s^%!{aGB!{a5!#?]'nO!{k~!{k~!{kC!#DM,`!{s~!{s$!t:+!{xOV!{x%V!{x&S!{x~!{x~!{x6!{08<!{03!sL8=!sL0!{T&!sI1?!sI&Q!#IY-!#l8$f1!#IY+!sT&@Q1ZQ!#IJ$1Q!#I<$O3!s~&!sc'!ss$Hf3!sc4C!sc,4!sc,!}#GJ!}#>v!}#~!}#1!w#'!s%'3SQ3Tg01Z?S5aQ!$Xf&];!s-&dS5!$WE$0^c!{6&!$XM,XQ3[O1O1S5cO2S5dO3Q3]O3Q!sp'!sQ,5c!},%eQ3\O3!$IF'g01_1S5f!s1&Z!s-%`C!tk$Qg01`dQ1BQ!tR$!|`,Q1P!s9'IO2!$L=$S5g!tJ%!tG%!sy$Q5gQ3^!s:3eQ5e!s:1g01aEQ!#;k%S5h!sP'd!sx$O3!s6'!s?/^O3!s$,Q3`!#@]%!$[&3!#Iq=5!#~V%4O2O4!#w9+ef5!#Ix/5!#JV:!sc$5!sc$!sX0!#66e!#]7%!#we'oQ1B!#Rj%iO3S5jQ3rQ!#Jq'1oQ2E!y1%!s<%x!$#o&BO2S5k!vE&!#__H!#JmV5`Q3qQ5k!t1'!sSAkQ3q!#AL&^O2!#_`'!thZ5]!vpCg02cZS5lQ5j!t;L!#{BD7O6!$\7$!#afNi2b4__x4!s4$bi2c4__x5!s4$c!#:v%!#3&4!#5P$!$Z_$Zf2!xw$!#5W$1^!#{p%!#5^%!#[B/!$[F%f2!#[:%!sD%!$[D$Q2Df5Q1Zf4Q!%%<&Q47f9!#bi1!#buBb!s+$c!#<:$f0Q4=fOf^!#}$$3szc!#}-,JfYf[f}O:!v9$!#<@~!#<@~B012Ri2d2H!#\\$d!t^?!$Rr'Z!sL712<!sL+!#d3>!sF-1!sF[Q2qQ!#`{$O1!v=%HO2!#|r$2JQ5<!#bi23f2!#bi%,6FRESH3f5f4f!#<WH;!#<W=gO!#x>?0Q1Hp,1Xf@!za%@Q1vO!#|9$!#w|9!sX+E!sX%E!sX-P!$]`/!$]2-f!#7JB!#5\V3z!$j-05m!sVBtQ5l!#x@+5i!$ho+!$]Df3u!#H/3!#6?9!tvH!#r4/zQ3u!#r4%O!#pGX!#54,0Q1Hf0!$W]$Df1!$9V$!#4D,!sH&2f3!sH%3!#pn%2f4O!#pn$O2!$^&NfI!yG$Ffh!$^%~!$^%\f0O5i2e2H!$h:$e!$zM&f6O!#]&$ei2f2Ho!s2$!#o3$!#Hk$!#mO&1O4!s$3i2g2_!$jl$gi2h2P!#rv$h!u8+!#3A$1!#4m1Hi2i2P!wy%i!sREj2P!v8%j!sREk2P!$4K$k!sR?!#`$$l3NO!t#%li2m2SK!s2$m!t3En4SPAN!s4$n!sTEo4SMO!xu%o!sTEp3S1!wV%p!sSEq3ID!#sr$q!sSEr3B!t$&r!sSEs2B!s2%s!sREt5Skind!s5$t!sUEu4Sre!%5Z$u!sTEv4Sme!%3V$v!xAEw<CEIL_RANGE__!s<$wo").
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
Proof. ltac2:(KReplay.run1z (kr_t_ASlot_M5P ()) [] "#+Clp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g00<oS10g001Hp,4CE__O1g0030!s4/RCS11g00?bS12f1O2S13Q!s8$N4S14f2g00KlS15g00LJS16Q16g00LoS17O1O1S18O1S19O!sO$OS1:Q15Q!sM$Q!sA%;O1S1<O1S1=p,3szcO2S1>!sV$SDg00QhS1?Q11!s^$7O1!sK,@Q1!s4&Q!tN$R_S1AQ!s%E!tg&BO1S1CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO2S1NO2g02L6Q1?g009[S1Og01d<S1Pg01eTS1Qg006JS1Rp,3st3p,1gO2S1SO1g01fmS1Tg0000S1Up,1bO2O3S1VQ1?Q!sp$gOS1Wg01h1S1X!sY$iMS1Yg00<8S1ZQ1Xg00ehS1[Q1Zg00<VS1\g00f<S1]Q1XO4S1^g01iaS1_Q1ZQ1\Q!s?+`g00YPS1a!s?$0!tN$3S1bg01j:S1c!u$%O1O6Q1TQ1Xp,1rO2S1dO3S1e!tr+kWg01m2!sD$1g01nLO3S1fQ!wt&2g00^FS1g!t41hO2S1i!sk%Q10g01ChS1jQ1hQ1=O2S1kQ1!v'$l!so+p,3idxO2S1m!s:'=p,7stride!vt$n!sv+Q1j!sA,!sx&o!sx&p!sd'4p,1X!sh1qg01ogg021F!uG%O1S!ul%s!tV+Q1:!s[,!tc,tO2S1ug022_S1v!ud%O2S1wg023?S1x!th$WQ1xO1Q1YQ1wQ1xQ1[Q1Ug00;Z!we'0g00=MS1yO4S1zg024Y!x$-0Q1yg025:S1{O6S1|Q1xO4S1}Q1_Q1UQ1zQ!s:+~f1g025XS20!x:2xf0O2S21O3!tc$ZQ!xs'f2O3S22Q1bO3g01YES23!vJ%Q!x0'f3O3S24!}>$A!}s%25O1S26O2S27g00YmS28p,1XQ19O2S29O2Q11Q28Q1q!s9&:Q24O2O2pB1000!s+%i202ghpB1120i212b'!s2$1S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2!wq$VQ2Dg01bZS2E!uu$Fp,2mmp,1pp,1rQ12f6O6f0!sP%!sY$eQ2CQ!sT<:!sT%!sK$1?Q1fQ2B!sT=>!sT%!sK$1?Q1iQ2A!sT=B!sT%!sK$1?Q1lQ2@!sT=F!sT%!sK$1?Q1mQ2?!sT=J!sT%!sK$1?Q1nQ2>!sT=N!sT%!sK$1?Q1pQ2=!sT=R!sT%!sK$1?Q1sQ2<!sT=V!sT%!sK$1?Q1uQ2;!sT=Z!sT%uQ2;g02dAQ1?g02:JS2Fg00P7S2G!sZ$O2S2H!~X%g0050S2IQ1RQ!sD+g00=fg00?@S2JQ1UO1Q!s-312!s%2O9O3S2K!#3V&WQ1X!}l&ZQ1XQ1^Q1`Q!#68,pO3S2LQ1cQ2G!|t%dO3S2M!#3;,g!sS1NO2S2O!#4_-Q2N!#4X$2P!#4X$2Q!#4X'!sB,RQ1rO2S2S!tj-!#3X&UQ1xQ1}Q1~p,1pQ20!t\'2J!sK$O3S2T!s^$!#4&$!#4>6}Q1~f1!sb/!#3++22Q2LO3S2UQ!~u%27Q2N!~<%!tr%!~c%V!~<6!~6%!~0'W!tT$0!s%$Z!u\&2Nf2O2g011mS2Xf2!um'!#>f'!#=J'2YO1S2ZO1S2[O2O2O2!uB'v!sx%O2S2\!uM&0Q2\Q1[!#69$Q1{Q2\O4Q1_!s71f3g02Mjg00X2S2]Q2GQ2LO2!#60&2\g00]fS2^!t/%f2f1O4O2O3g02OEf2g00iRS2_!vT%!#5-121t!uo$2i231v!s1$3i241o!s1$4S2`!w#'!sf%Q2_!#7W'3S2aO2S2bO2S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2i!#5P$2HQ2i!|e=_!|e$!sK%1?Q2KQ2h!sT=c!sT%!sK$1?Q2MQ2g!sT=g!sT%!sK$1?Q2OQ2f!sT=k!sT%!sK$1?Q2QQ2e!sT=o!sT%!sK$1?Q2SQ2d!sT=s!sT%!sK$1?Q2TQ2c!sT=w!sT%!sK$1?Q2WQ2b!sT={!sT%!sK$1?Q2`Q2a!sT<p+01@!sW%`Q2ag02f8!#A&'0OS2jQ!#DK%F!#4|'kO1S2lQ1>!yu$gm!#HX%Q28p,3cnt!#G&&O2S2mg00F5S2n!{P$8Q1:g00lCS2og00m[S2pp,2jnO1O2g00o9O2S2q!|?&0p,1NQ2qO3S2reS2sQ2rQ!sp%14Q1h!s+$=Q1tO2O2S2t!s]-XQ2tO3S2ueS2vQ2u!s]&!t<$scO1!sQ,3szc!s>-3S2weS2xQ2w!sZ'jQ1SO1S2y!s[,!#CA'2yO3S2zeS2{Q2zg01QoS2|Q2a!vb'2ISS2}!|H'O1S2~Q!s6$!|P+1S30O3S31g01TBS32!#7/$!}%%O1Q2}!sr%O1!s?$Zg02J1!#7<%2}f1!sI$f0O!#5^'f1f0!w`$JN!s1$2O3i251ypB0125i261x!s1$6S33!~1,~!ue'~O2!tm-Q30!s?&30O2O<S34f5O4S35Q31g02JoS36!uU-37!#9G%2~O2S38Q!sD$!uc/9!sG&30O2S3:g02EFS3;!#H%$fvO3!#:0&=O2S3<!s4'kO2S3=!#4a$S3>Q3;!#Gh23!#HW'!#GY+Q!sg,oO2S3@!#5P-S3AQ3;!#:Z$fOO3!sS,2PO2S3B!sM'Cp,2SC!#;s'!yB%2S3DQ2X!s3$!#8T+2ZO1!u^%EO2S3FO2S3GQ1?Q3DQ3F!si+Q2mO2S3HQ11Q2m!se$DO1S3I!{1$3Jf0!sW%p,1J!tF/jnO2S3K!tF%jnQ!t4%LO2S3M!t4$KQ3LQ!sf%!s1$!}~$2IS3Ng012iS3OO1g013US3PQ!s3&4SS3QQ10f1O2S3Rg0151S3S!z2$g01H6S3Tg0163S3U!s;'6^S3Vg017=S3WQ3Wg017]S3Xg01I>S3YQ!sQ&Q3VQ!sG$Q!sB$5OS3Z!sB:8=S3[!u#%9nS3\!{k$!#3P'3]g01IbS3^g019KS3!#;h$7O2S3`O4g01<>S3aO7S3bQ!t29Q!t,$Q3`Q3^Q!t-,6Q1<O1S3cO1S3dO2S3eO4Q!sq%fO7Q2JQ3WO1Q!uK9!t:B!t4%!xC$gQ!u2$;[S3h!tV']O3S3i!t=+j!stBi!u0,!yA$!s^%O7O8g01<^!sa,XO2S3kg01=@f0f2Q2ng01>2S3lg01>RS3m!#4{$!s6$?2f0f2O2Q3mO3dg01?!#?,$2f1O3O4S3ni274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1pB012:!sr$!#Xj-f!~X$oQ11f0Q!w8%p!#M+%!|&%8f1!xh/qO2S3rQ11Q3q!un%!#@O+12:f0!#9m$p,3CNTO2i2;7__arith!t]$;i2<2H2!t[$<i2=2H!tg%=!#5t$n20010!s#$12!s/&i2>1a!sc$>i2?2H0!sW$?i2@1H!s1$@!sb=!s]'A7__sat17!s7$Ai2B!s7&8!s7$Bi2C!s7&9!s7$Ci2D5cstr!sh%Di2E4cstr!s4$Ei2F4TTK!sB%Fi2G;heq_!#U<&B212Gi2H7!s;$zc!s7$Hi2I5heq_X!s5$Ii2J!s5$N!s5$JO3!w8$!w_/g02iVQ2mO1S3sO2S3tQ2XQ3sg028RS3u!|='!#Fe$3v!x'&w!#4c$x!wh$uQ3v!#54%yQ!sl%z!xK%3xQ3z!#?o?!#PG$!sN$g02k3!#??'Gp,2sc!#?D%2m!sb+O7Q!#K,%^Q1cg02lT!sS>6S3{O1!#Lt'3S3|!se'[!#Wj'g00fZO4g00h6S3}Q!sY$3}g02n5!#K}$GO2!sd%~!sd'}Q20!sO$g02oR!#LW'g02of!s4-30B!#XR0O4p,1pg030bQ1TQ1U!#Oy+c6Q2m!{S&S40!#L_'7O3S41!u,-!sv&g02QTO4S42g02RnS43!u0%43!uc'44!s\'ZQ2_!sD%!#=N&3!sA+g02TIS45!sd&5!sF13P!#L2&0O2O1S46g02UgS47!sV&7!sV0g032<g033ZS48g0353S49!sP$S4:O1Q48Q49!#>x%!tR,0g036JS4;Q!sK%;!sK1OQ1Pg037lS4<!sH&<!sH/!#N0$!vV%=O2S4>O2S4?O2S4@!zG&|Q4@!zG@K!zG%!sN$1?Q3~Q4?!sW@O!sW%!sN$1?Q41Q4>!sW@S!sW$!sN%1?Q44Q4=!sW@W!sW%4Q4=g02Oa!{_/!#CI$!#dA,3S4A!z[0!#Cj$0!sG/!#[>$OQ42!y;'Q43!sG/CQ1?Q2!t7+Z!x|'Q45!sM,!sk'6!xj'Q47!sD3g02WEg02X_S4D!sK&D!sK/!{00!yx$U!#b|$4EO4S4Fg028oS4G!sb&G!sb,!xW'HO2S4IO2S4JO2S4K!xW%4AQ4K!vt@\!vt%!sN$1?Q4BQ4J!sW@`!sW%!sN$1?Q4CQ4I!sW@d!sW%!sN$!vn%4H!sW@h!#NL$aQ4Hg039P!sP=kg004RS4LQ2Ig03;2!#5O0!#D`$!#5R'4MQ2I!|M%Q1Qf0O1!#3z&1pO2S4NO3i2K1mpB012KQ2nQ1PQ4NO2Q2kg03<QS4OO6Q4L!z20^!sx$!#\o82Lf0!#\Z%i2L1g!t$$LS4P!sk+!x7'Q4Pp+01_!s~'f=O6!sE'FO1fNO6p+01[fmfiQ!uf$Q!uE&!#]V'!xu$Q!s4%g0274S4Rf0O1!#>l$!uI%!#PO$!#Ov$!#OH${Q2zQ35Q31Q!#Nu$31Q34f]O4S4S!s3$7Q38Q39Q3:Q!#Kk&!ty$O3S4TQ3>g03>FS4U!#;='4VQ2XQ12Q3vO2S4WQ3H!s7'y!#@G&S4X!s/'Y!u7&!sT%Zg03>nS4[g03?JS4\!s}%f1O3pB!#@$$M2Ha!uG$MS4]Q4ZQ4[!si'yO2S4^!#AR,MS4_Q!tj%3dO2S4`Q4W!sT'dO2!tg'w!tg,a!s/'b!t&&!tR%3d!tR,!tL'c!tL1wO2S4d!tL1eQ3?Q!#M}-{O3S4fQ!#Mi&!#M214QQ3!~%$g!#Lo/!#LJ-!sA%KQ3Lf=!#FU$DoS4hg03?n!vf'O2Q4WeS4iO1S4jQ4af@Q!s3%kQ4Xp-0Q10Q3NQ3OO1Q!#Lv%Q3RQ!#Lb%Q3T!#HS8!#Iw9bg01M>S4l!sE7f3O6S4mO7S4n!#Ji`gQ3^Q3g!#JK&4oQ3jO7O8Q3kQ3n!#Hi$!#H]$!#HT$!#HL$i2N4__p!#Fq$N!ur&1?Q3of1O2S4p!w>'r!#G|0!s+$Nf0!#z\$cnt!yX&q!#H;/3S4r!#H3&O!#FM$22!s7$Oi2P!s7&!#F3$P!#HO$!#HIB!sR$>!#H>$!#H9H!s+$A!s+$B!s+$C!t>%i2Q!tO&1!s7$Q!tf'R!s=&3!s7$R!s+$D!s+$E!s+$Fi2S3PT!t,%S!s+$G!s+$H!s+$I!s+$!#8M$!#3w%Q4RQ4MO1S4sO2O2eQ2kQ!#6+&!#4Z'2XQ!#4A$!vh$!#4BG!#4244TQ3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ!|{+!|n:2XQ2m!x4&t!|n=t!#V:'!|I$Q!|Bx4mQ!#Sb0!#RU@g02cZS4uQ!#TI'!{]C!{U2f1Q3p!#5F$3q!wF&!{R8!$'F,cntO2S4v!{W1!t3$;!ya%!s+$!{>~!{>9!s+$Q!tP-!{$6!s+$!zy=2XQ4s!u}$!zi010Q1>!s+$!#p?$RQ1:f0Q14Q4RQ2kO!#TD,!#o<$rO2i2T1z!uG$T!#=00!si,!s{$4!{c'!si5!{q~!{q:1!#fz%cnt!tt$m!#Vm,4wO3S4x!|/=x!|/7!|+C!#]#@g01;4S4yg018hS4z!#[3&]O3!{V&!{TAQ!#gV%0!wt%28f!#^y,!w8-3!#Y$0O!#5o$!{4~!{4~!{4,4xg01@=S4{!xD-0!z@2f0!z-1T!z-<!#D7-6O4S4|!#DM2^O4S4}!#DM>`O3S4~!z^E!#AN'|O3S50Q3Cg01CGS51!#|A'52g00:US5!#M?$0Q1=!#|n$54O1S55!s<&2NQ14!ua$=g00_AS56!si'O!#iG$!xl$000S57g01DHS58!sH%Q2nQ4hg01EU!#DA'1=O2eS59O3S5:!{c$BQ2XQ2P!sx&S5;g01F;S5<g01FWS5=!u$,>eS5?Q5>Q51!#kk25@Q!u%'!sA/!u0&Q56!sW4AO!#l'$!u5,BQ58!sM0Q!tv%C!tv$@!u8$o!tv+DQ5<Q5=!s~4EeS5FQ5EQ51!$7='5G!tl+!#sf&!te&!sI,HO!#nL$!t^,IQ58!sF%!tW&J!tW$=!tW$k!tW+K!tW%!sp,LeS5MQ5L!#4N5!$4A$4Q2t!sR$!{%%!#:2'5N!{0&S5O!#4V;!sA%KQ3Lf:Q4[Q4ZfGf0f1!{f&>S5PQ4ZQ4d!~r$>S5QfH!#GL$5RQ4af=!s[&L!s[1S!s[$^!s['TfM!s[&U!#>e$!#<a&!s%Eg01Y_S5VQ3Og01Z?S5Wg01ZkS5X!sD%];S5Y!s1&dS5Z!$93$^c!#7P&5[g01_1S5!$9M$1_!sH%1`CS5!$9B$6Q1BO1g01`dS5^Q10Q!sl$!#5r-7!s9'2O2O4S5_O3O2S5`Q!tT$Q!tO$Q!t8$[TS5a!t0%\=S5bQ!s%:g01\\S5cO1O1S5dO1S5eO1S5fO1S5gO1S5hO1S5!vS$jO1S5kO2S5lO3!t;+Q!t6$Q5hO2S5mO3S5nO3O3O3!tc'\!s+$`!sN'eO2S5o!sg0!sH2dO2S5p!sk%O3Q5W!uU2!sW'l!s>4!sf%bQ5kO1S5qO2S5r!ty6iO2!t+,!ts/l!sH'fO2S5s!ts6lQ5o!sb'g01^ES5t!sj/g01aES5uQ1!#qf'A!s%[L!#wD$!s$ES5v!yz%w!tu'!v6;bQ5qO1S5x!sV%yO3S5z!sU1!zK+7O1Q!zF&[!z9$[O4O3S5{!sv'xO2S5|!vb,!wV2!sN+jO2S5}O3Q!y0'O3Q5r!wD5!u42y!tf?_O3S5~Q!tM/!sM%~Q!t9%!s:%mQ5pO3S60!tE>!|L+z!u?-!{&;!vw2|!y90}!s[@yQ!tU%!sE1r!tb$!s:1!yT%=O2S61!x'-c!#AM$!sL1!$78'!s%$!xw$!s$'2!sb'cO2S6!{Y+O!z},anS6!#bu%!#D?&O3Q!#|[,5S64Q10Q!s+/!#|m$8O2f4g01L`S65Q10O1O4f2!sO0!s>&f9!sY&=O2O4f6!s>'O4O4f1Q!t/5!s^'=!s^&<!s^$5!s^,f3!tY0:O2f7!s2&;O2O4O4O4!#ORCT!#}p9HZS66!#|'[!w{$7Q4y!#XK+O6S68!#PKI`Q4yQ4z!#3O$:QS69!v/$7Q!$#$%6Q1AQ2Y!xM%O3!s=0!#uC+6:O1S6;O2S6<!#Hc'O!tR-!v1OQ!u3L!tZ+!#;8$6=!uC+Q!u>3AQ2ZO1S6>!u</AQ6:!s`%?!u+O!#Tc9!#]w8?O6!u<HCO2Q4ug03@OS6@!xO,3vO2S6Ag03A2S6BQ3!$6F$6C!$$m'!t~D!tL?!vL%!#Mj%`!v['7!v^'=!vI,!w''D!~'%S6EQ6=O3Q3^!sJ&2YO2S6F!#NQ&!td_6?!{70!sra7Q3^Q6=!#aP&6G!sua<!tim!zi0!zo28O2S6H!zj+6:O2S6IO3S6JQ67!w>%!sZ%!sW&BO2S6K!s4';O2O3S6L!v`h!|f$!srM!#f=V]!uF$I!t1'!|[:@O6!#^UJ!{?/6E!vQ%6J!vV&!zc'O8!s$5!#gWBU4__x!#Ig$Ui2V4__x3!s4$Vi2W4__x4!s4$Wi2X4__x5!s4$Xi2Y4__x6!s4$Yi2Z4__x7!s4$Zi2[4__x8!s4$[i2\4__x!t>%\i2]5__x1!#mm$]i2^!s5$!#i#$^i2_!s5$!t]%_i2`!s5$!t^%`!s+$Ni2a4__p!sI%a!#KJOQ54g01JIS6M!#O4%6N!#Y@%1!#Oe'f=O2S6Of9!#O[+Q!sM+3Q14Q6Of;!sC-1?f?Q2Xf<Q!$/B$!#O6'!sT%1=Q1:f4f5!#>e$f4O2f8!$DK&f!#U4$!sY$=f6O2S6P!s@&>!s@,!th%!tk$:O2f;O2!#P6&f=f>O!$PA&0f9Q1:f>f?O2!#||%!$6D+=O2fG!tk-Q14f:!tn,;f<!#`2&!#Q8%6O!t%%f?!$RZ3!s+S!#eK&U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$!#Q4$_!s+$`!s+$N!s+$af0Q4qQ3tQ5HQ5AQ3sQ1oQ1kQ!$JD'Q2oQ1r!#fP'szc!$ch$!#Ut-hfCfFf}p+01mp+021p+025p+02=p,4FITNp,3STR!#g8%!#\t$!#_&-Qi2b2z!$93$b!s+$!#]|$!#^0$bi2c3H!{F&ci2d3H!{b&d!$8cDe2H!|E%ei2f2H!|_%f!s^CQ5Oei2g2H!~M%gi2h2H6!s2$hi2i2H5!s2$ii2j2H4!s2$ji2k2H!#id$k!s+$<!s+$=!s+$?!s+$@!s+$!#`bx!zS,!$\G%Q2^!$LG&bQ2tO4O3!zW%!#X['e!#a$+!s:-4wf0O!ub%@!#hc6s!#h_5!#j3+2lfW!#j:5=f0!#a}C!#i,v1!}R$>O2S6Q!#[?;!sA%!#qx5!#5m/5VQ3OQ5WQ62Q!#Sv&g03APQ10!s:$!#MT-oQ62O3!s'$!#Mo2oQ5p!s:,!s4%!sL$!#Lt$!#Lr4!#K-/2O2S6Rf1!s5&3O2S6SO4S6T!#K3C!#AHED!#AH'U!#=iZb!#=?:5O6S6V!#>j~!#CW,W!tT;6O6S6XO7S6Y!#>sH!v8&!#Bi'`O3S6Z!#>k/!#vWEU!s+$V!#<m$!#<e9!|5$!xN$[!#9o11O2S6\f4O2!s?2!xm$]f6!#:3%=!#;$%!s=$^!#9j9!#9@6!#8\/1N!$t}/!#8G++01gp+02C!#7o%!u]%!#x%~!#x%~!#x%'!#4`5!#iF$jf!#SS$Q12O!#Av$TS6_!sP':!v4%!sH%6_g03B9!s9/1>g03BYS6`Q!%$Q+!#5x82XQ28!#t3%9O2p+01lO2!$IQ%3IO2S6a!#6=~!#6=$!$4f&IO2!$4c,I!#oH'!tR%1000S6b!#C?%!$4`/I!$4`2!$4]/!se,!z'$M!$&N88Q28!v4$9O2S6cp+02>O!sc%!#7f;!s^%!sS%C!sS-KQ3Lf;Q4iO1Q6bQ4kQ4afC!#kD$6d!#kD8!#84%!#d~/Q61Q5oO3S6e!s='pQ62O3S6f!#7^%!#7\;!#7b-4O2S6gf2!#\3,1Q6S!#[nE!#4OEH!#NI`6!#6`B!$Zb-MO2S6h!#Vlh!$6d$!#7a'!#8l}D!#PXA7O6S6i!$02Kh!s+,6Z!v8'!zt$jO3!#XV$4uQ!#ZV$6AQ6BQ1DO1!#\C,!#93WW!#99?!#9<&3O2S6kQ1?f5Q11f1!wy$!#8s%2f3!#9>35O2S6lf8!~J%!};&:Q1=!zr%m!uO$f5O!}|2!#KmN!#9Y0@!#9Y3+02J!#9^+jp+02Fp+02H!#9c%:!v5$;i2l!$9C%!#HE$l!#8J,B!#9t~!#9tMli2m!ts&!#JF$m!s+$!#:3Tp+01i!$3-4p+01l!wY%!#G|'p+01h!#:j7!$}qE!$Im&!$}t%S6nQ!$}i/8!#I{'f4!#xF$2S6o!tP$O!%1A'4Q6o!#@1$9O2!$~/A!#:i%!tV%!t<$g03C;!$\mCf3f2f1O:!tj$!$S+$Uf3p!%%y$6p!s7$xf2Q40O!{K&53Q6pO1!uw3!%%P+f3!%$j,!%4z$2O2!$RG$!t504!t5'q!t5&3!t52q!t5@4!t543!t5%Q!%5h45O3S6rQ26O2!wC/!x@$!wB$sO2S6t!#3u%u!wJ0tQ1>!wK&S6vQ6rO2O2f0!u>,5!u>'w!u>&4!u>-!sI%6!sI'!yO%xf5!sI$!tx67O3S6y!tx%!tW'6vQ6y!y:%zf!#B'$Uf8!sy'{!z\$Up,1p!v>$!zW<0!zW1!vR%!uL$|O!%9]31O3Q2L!s>&xf;!t~/27!ti/!zW/i2n2Hf!zQ$ni2o3H!%8q%o!z^$1!tk=!u4$!tm68O2S6}!tm+2L!%/F$6~!tf&:!tf$g03DbS7!~+$2V!tk$S71!tn'NO2!$6$>!sr&0Q2}Q2LO1S72Q72O3S73Q!$zi>33Q2LQ72!$yS%72O2S74!s:&74O<f5O4Q73!$6v/CO4!$712k!s9%36!tL$!#Cb%72O2!$7A;nO3!$7>Lp+01KO3!#T|;4!%#R$!|$,!s8&1=O2S75Q!|%$76!{f%77O2S78!#Dg;!sA%!$?@61!$?C4!#CV%Rf1!#CF+S79!$?XH!#p\'!#>f$26O!wy$:Q3^!#?&%!#q+167O3S7;!#lx26=O3S7<Q3gO3O3S7=Q6jO3S7>!#@j&!#?4EQ!#>h+4f!tZ%S7?!vm+!#Lc%S7@!#da+1O2S7A!#8I&7B!v}&C!|W$!#>2'f!%'d%p,1XO2S7!#;7$!#P-~!#P-Ui2p5cstr!$Bh$!$vM$!#=05i2q3Hf!t+%q!s+$!#_[=!#_X5!uz$4S7EO3S7F!zo1Q7F!w%&G!zn&H!vo&IO2eQ71eO3i2r2_!$uQ$r!s+$n!s+$of9f0f7f6O8!v781!v7/!sF$0O1!#:?&w!#:??5!#:?34!#:?%!se&x!se@6!se45O2O3Q6zf0!se${!se@9!se-6}O3Q4{!$jh-1}!sb>;!$c|$!tC$:O!#TZ&L!#98+3O1fDO6!si>:!$kr-6Q6|O3p+01Jf;f:f0f8O4!#;C5;O3S7J!|O&KQ!%K^':Q7J!#>}'!sY1<O3S7L!x}&!sV-L!sT8!~K$M!t/&NQ77!#>$-76!#>$,7OQ7M!#>$&1Q7N!t+%70!sy3>O3S7P!tO%!#5u$Q!sW$OQ7PO2S7R!#9r>!#<c1BO3S7SQ1b!#;7%0Q2}Q7SO1S7TQ2}Q1bO1S7UO3S7V!#::B7SQ7T!#::&TO2Q1bQ7U!s7'UO2S7WO<f?O4S7XQ7V!#:2/EO4S7Y!#:H2mO4S7Z!#:K%!u'+!}G$[O1S7\!#:[%2}Q7[O1O2S7]!#:c06!u9&^!#;,&!tV$_!#:|-21O3S7`!#;#PNO3S7a!#;&<!wu,RO3!wr,!#:f;!s[2W!s[3!#;$9!#;'6!#gm`!#:o-6!#::$!#U-3!sfK!#}D/=!#}D%!#;T1DO3!#;Q%!t:/!#S[NQ!#S@-7?!%/1%!#LG'14f1!#7c0f!#x,,^!#;X%!sW&!#Rd:!#;^-!wl,]O3fOO!#Q|$!#;j4k!#;p$!#;jG=!#;p$!#;jns5cstr!$h#$s!s+$!#;p;!s+$!#;i;!#73%!#9~%!#5C$MO2g03E<Q7QQ7Rg02G@!$a<0Q1>!#45;!~\%!~L%!~<%7\Q!}o27^Q7_Q!}LG!}<>2!#s>$7b!#Dm<b!$f8=1!#b01!#s>/!#b6+62O3S7c!s='s!$Hi%!#rkB!$?K02Q6gO4S7d!#b-%S7e!}}C!#r?E!$3mEF!},$Q3^Q!#oy'S7f!#aFf!$0]&S7g!suC!#r$J!t$&Z!#_gh!xT26!#i]$4f4!#XN$7AO2S7h!y`%f5O2S7i!#_[14O2S7jf7O2S7k!z1&6m!#_EZf0Q4qp+02Y!#qt;29p+02Vp+02W!#_<%!%:h$!#4,~!#4,U!s+$!#3|_!#3D~!#3DD4v!$iB<v!$rKo!${$-b!$qXO4pQ6\!yn4NQ!$yT&!s+$!y$~!y$~!y$8O5!|p$!#_&$!$\{'5!#YcA!#Fo1CO3S7l!#Fo2lO1S7mQ!#Fg$n!#FgClQ7m!#FV&m!#Fg'7WO<f@O4Q7n!#FC/F!#Yx4n!#Yx'!tg+FO3S7o!#Z,'2}Q7o!uW$!{>5!#F:-2!#Z8RO!#Z8<7O!#@i+SO3!#F+@!sS/X!sS'!#<7B!#<@2!#<:'m!s/'!$V$$gO2S7p!$0/,!s/%!$X0'p!$0g'!#<X'!#<VBgf2!#wj%6O2!$UH,!s:%5O2S7qf3!s5&7!$Tm$!#w{`9Q10Q7<Q3]!$Hf-7<Q6HO3S7r!#v,J!#tqD!#\a+I!#Gm%!#v+0!t0_!#z:%!$HR&S7s!#?\e7r!$Kt16FQ6KO3S7t!u&hIQ4yQ!srM!#z/\!#}I&S7u!#z2:9!$KdL!x</7=Q7<!x<7!$K\L!#A/9X!s+$Y!s+$Z!#9H/!s%61Q1:Q7A!$ll-:Q7Af3!#s>/f1f5!#MZ%f3O2Q6P!#R/&:Q6m!$4K$!$H9%8f!#NX%OQ10f8Q1:f9!#[9$!#B:18O2f<!#X|-!#Nz$6!$r;+:Q1=!#BZ$v!#O+&7v!tU'8!$H>K!$G~N!#C&$!$GB/!#C22!#5m+^O3!#PD+fOfPp+02:!$G66!#<6$!#=HJ1!#=HM1!#=H~!#=HBi2t4MM__!s4$t!#PV-!tn-211000!s'$!sN$!#`5&7KQ7I!#^l/H!#^l+!#`,%e!sR,!#r~,!sB&i2u3Hb!$H]$u!tI$ui2v2NE!s2$v!#eMF!tu?!sL$!#fQ%!s+$!s^%1!$9D8g00U8S7wg00VUS7xQ2]!#t%$Q2LO2S7y!#}9/0!#kn'z!#W?%g00ZdS7{Q12O1!$:%&!%1u~!%1u7!#qs'[O2S7|Q77O3S7}!#Se<}!#qTM!#q?Z[!#q?$~Q4yQ!#pTW!uP&f!sr%S80Q7C!%1m&!~x%Q!#oo~!#oo\!s+$!$,jN7}Q4{Q10Q7|!up&7wQ!zK/1bO2S8!to$Q!z'34L!sT+Q2G!sQ&2Q7|O2Q7w!ss%f0!s],i2w1c!sb$w!zg<!%2F$!%264!%1~F50!zg@!uZ$:!#[K&O2S83Q7|O3S84!zn<!sA%!znx7~!$eo&gQ7<O3O3!zn$~!zn]Q80!uW&7AO2O2Q80!zt~!zt~!ztC84!zt&83!zt082!zf7g03EVQ12!%9bG7!#NZ4_!#NZ%!$%A9a!#N/Nf}O3S85!%T%=11!&E]$cn!&&0$86!z[=6!#Vw{!$tj9o!#_tF3`!#G&&87!%JBQ!%Rg'13!#kA5!#Wp=!z~~!z~uO2Q7|!$_7,7xQ81Q7|O2g03GSQ7|!#5u~!#5u25!#H6%p,1X!tS$S88Q2XQ7|!s4$O2O1S89!zC=9!zCY!%$Z:!%Qa<!#sk?~Q4u!#6;+O7O6!%QQR2XQ80Q8!%Ex$!$o0&!z</f0Q88!$/-$!sp$!zD~!zD~!zD-O6Q77!$fW-!#><4!#\{%Q7EO3O2!#HN$!#6]'e!sX,7y!#H>$!sB-!#Ft6!#PN$2f0O2S8:!#Oy&4Q7A!$8c$!#Ni%2!$K:$56!#P@$f3Q12!#OI%!$^L$8!$qb+!%3-0!s%83cO!%9W:8<!#O|0i2x3of!$>=$!&6_$TQ10Q!tz5m!#K>&1>O2!u['2Q!$ZW$!u/$f0Q6^!tu'!t6%!#Al&10Q8;!sR+!$\@&!sJ,S8=!$\@'!#z:%S8>Q!s<'f!t6&f0!s~/!#:|F8O4S8?!#;#2`O4S8@!#;&>bO3S8A!#;,M~O3S8B!%^@9fC!u-$!#3Y;2XfH!sH+!#3`5!#WC5!#au1!#aa'!$Z<-7c!#aTF!#vo$!#w1/3Q7q!#a4c!$%1/ZQ6K!#Zi-!$%3'F!$&;5!#x;[!$Zt9i!#^jAF!ta$!$ZipK!#_``!$l&<8!#_3M`Q4u!#P2%8<!&6w+!#^{f!$Ys=!$6m'!%%?&0!%$<$!#3E$6^O2Q!$Z5$7Q11f5!$Z507O2Q1?Q6lf:O2Q2Xf5Q!#4a2!#]YW!$Yp2!$Y`,!#]T1fNfL!$Yt8!$zj$!#Jj~!#Jj~!#Jj&56Q8>Q1=O2g03IQf2Q1=!#6J;!#6:$!#6&4!#5rF!#5e8g03J!$q\$2O2S8C!#BF<C!#Q@7!$7S3!#4b$!#Q?H67g03JM!%9],!{h:!tL$!s1$!#A'~!#A'~!#A'&3O6Q8;Q6`!#?1%O!#?J$2Q8;!xp$K4Q8;!$Cv$sg03KUQ1>O1O6i2y2OF!u5$yi2z2O!#`k$!%k;$x!$s7:WQ4EO1S8D!$V&%4EQ4F!&jd/4EO4S8E!$JE+2LQ7zO4!&0/&!$VH'4!sJ%UQ10p,2mmQ12O4O2S8F!#a3~!#a3@75Q14!s+$!#kC%g01WWS8G!%[k$MT!&T?%!#l1&Q!s@$f0Q3v!s1+15!%C|'!sF,19!sF/6:!sA/5Q2Y!s611B!s62;!s6-26!sq0!sA0[!s\0C!sl26Q25O1S8H!s>46;O1S8I!s>16>!uW/I!sY28HO1S8J!sq41A!st$O1S8K!t65>!v415Q1!ye$L!t'3J!sN46Q8K!s;61A!s{&S8M!sC2F!sS7!t$%S8N!sC8!t0$S8O!tJ5MO1S8P!s>2G!sN5NO1S8Q!s>5O!u24AQ8PO1S8R!s>2!wd58QO1S8S!u$8!s~$S8T!s[5RO1S8U!s>2I!tS5S!w17T!t}7U!s;4!xm6!te%Q!#KU&V!u+8!t,$S8W!se;R!se'X!sH2!yi58V!u67W!s;7X!s;1M!s1,2Q12i2{1nn0112{0002!#p>$K!s7R1!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7KS8YO!&A-$O2O3S8Z!#D-<Z!#nHu7;Q4yQ7=!#n2Z7@Q7B!#mz0f0Q8Y!#^dU1!#D_M1!#J>~!#J>1!u_&GQ76!#^0%10Q2R!s5$S8[eQ8[!#nK%2R!v7&!#Cu1!#Cd0f0!#Cc2!#CH+g03L6!${7:!&J$-p,2S!%;x%fvQ4{Q2IQ2k!&:>%12Q2j!&G\$!s}$K!%8f21!$~b,!#h8~!#h82!&$c%>O2S8\!{O=\f!$SHL!$>-'oQ!%66>!$RZf!$QzD!$QMo4u!$QM}7hQ7iQ7k!%<t&!$PpdH!%Cf<hp+02E!#V=$!$Pp@!%Ck~!%CkwXO6Q4MQ4OO6O<Q76!#jk0!~f@Q7H!~g7e!s_E6t!s_9!#Q:$g03MXQ2HQ2FQ3{!&bj%S8]!x<%Q8]Q2H!s2%g03N!&etD!sh%8fyO4Q!&Tc6g02;lS8^!#3w$Q2XQ!s2%!%_\%!#40%!#QQY!#3`,!#3x-!#QQ@!&n@+Q3!%VW,S8_!tn&_!tj&S8`!#44<`!#44/X!%Cp$Q1!&Q%o!#c6F!%q87!sw:!&t$D!sw1!#3XBQ1!&Pt%!#n'$!%dv&?Q3rQ!&HS%!xS&!#30+f0Q3sfo!#uz~!#uz~!#uz0!yc,8^!&P&$8a!y[&a!ur&!&P58!|+-=GS8b!|+-b!|+~!|+T3sO2S8c!ti&c!|#+d!|#=d!|#W!&Xy\!&|T'`O3S8!&PH&!saA8e!|H3!{MG!v6'f0!#z>$f!v4&f!{L,!{F'!&HB~!&HB~!&HB1!{D,b!{D&g!uj&g!{DK>bS8h!{D-!s2$!&`N%!{Da!#buW!&gp'!$Pl'2X!s3'!td&S8i!{C=i!#k'X!{E]]!{7H3]!{7$A!{7D!u8$!s1$!zZ~!zZ~!zZ7h!zZ&j!yy&j!x7&!zZD@@S8k!zZ-!s2$!%^@%!#]z%IO1S8lO1S8mO2S8n!zu|!%^F$8m!%^F-!s4$!#HP$8nO2S8o!#<7$S8p!#C4%!%^I-8m!%^I?8n!#<v/M!#s|&!$>j>8oO2S8q!{u=q!{u/8p!#8:%6d!{{^!$>BE!%X118l!%X1-!{a>q!{a0!%Tt-!{g~!{gP!tb%!%TiT!{s,k!{s&r!{:&r!xg$!&h|;3!{v/A\S8s!{v-!s2$Q3E!#C\&!#X&$!s=&8L!''S,!&a,'2O3!zp'!|h&!s$%!#89~!#89823!s5&!to$!'B_$!u&2s!t~0r!#8K$tO2S8uO2S8!$w8<8!$w8:!#SQ/!{g4!$m4-Rf3!%ei0!s=%S!s=/!$2pa!$-N-3EO2S8w!|3&S8x!#W0B8!$0YC!$k^E!~@97uQ!%w:-g02KRS8y!siO87Q8xO7Q6X!#XK[!$0`9!#L7$EO2Q1!&1U&!%uY%7jf6O2!|A/!s@$2Xf4!|2&!$g%A!#Xu6!$06+8uQ4q!#Xs42scf8f9p+01g!#XlW!#df~!#df^!vf-Q8s!#4d%z!#4$%z!#3|4z!}t%8t!#4|3!#cA&g02C;Q2kO1S8{Q!#I&+!$cj&!#jf&S8|f0!x$%!'Vl$4Q8|f!%<A+O2!$EN-f1!$EM-S8}!x>-4!s2'012TQ8{g02[h!tH,6t!t6,6!'$@$!se1!#g?&l!s+$!z-$3EQ8s!u;&~O2S9!zQ&1:Q1=Q2pQ8~O1O2S9!'-r+Tf0Q1>fXO6Q23Q!sW$Q1>Q!sH%!#f{0!t1,!#85+1>!t'-!s>%1!#7[-f0!#]Y&!sf-z!sb6z!s^'!$55|Q52Q57Q5:Q5;Q!&hL%@Q5BQ5CQ5DQ!&fi%GQ5IQ5JQ5KQ!&eQ96M!#8&;!sA%K!&e$'5PQ5QQ!&d\,5SQ5TQ!&d8:!#8C?!%<%+!$~g04!#8Y,4!&U=8S!s?1!#8g`_!|`$HO2S92Q4uQ!#8g'!#8dCy!t<U8wQ3^Q92!#L7G!$F$+IO3S93Q4uQ93O!$DYJ!&M'E!#_R;6X!t--6iO!%v&x2Xf3!#9V$!|['!#9<%Q6^Q6^!|M$6kQ1?Q6]f7O2f9!#9HQ!%uP26MQ4q!#f:&!$B^6<fYp+027!%uJ0!#8&,!#86$!&@r5!u[$!$k7$d!#G[Ge!s+$!&@XD6Me!s0$!'Qj$!&BB$i!s+$j!s+$!&@:~!&@:9i2|4AZ!$yP%|!s+%!#5x%|!#jx%O!xd%ri2}2PT!s2$}!ua+1!ua5012@i2~2PA!s2$~!sRD302PGpB0130!sRE12PR!sR$1!sR?!wa+ri323PF4!sY$2!t,E33PF3!sS$3!sS'1!sS<43PF!vJ$34!t$E53PF1!sS$5!u0Ci362C!t#%6i372C!s^%7!ywB@i383ST!x`$38i393TTK!s`$9i3:4TOLD!s4$:!uP+0!t{;;4TNO!wZ%;!u~E<3TG!y;$3<!u~E=5TPEN!tX%=!sUE>4TP16!sT$>!sTE?3TP!s3$3?!sSE@4TRE!u[%@!sTEA4TREC!sT$A!sTEB3TMS!sS$B!x\EC3!w3'Ci3D2S!w{%D!t4EE4SPA!w@%E!sTEF4SMO!w?%F!sTEG3S!w>&G!sSEH3IDX!sS$H!sSEI3B!t$&I!sSEJ2B!x?%J!sREK5Skind!sU$K!sUEL4Sreg!sT$L!sTEM4Smem!sT$M!xAEN3SZR!}?$Ni3O3FIT!s`$Oi3P2RQ!s2$Pi3Q<CEIL_RANGE!#7&$3Qi3R3req!sI$Ro").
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
Proof. ltac2:(KReplay.run1z (kr_t_ASlot_M5P ()) [] "#&elp%1p%2p%3p%4p%5p%6p'2g00<oS10Q10g001Hp,4CE__O1g0030!s4/RCS11g00?bS12f2O2S13g009[S14g00U8S15g00VUS16g00X2S17p,3stFg00YPg00<8S18Q10p,1bO3S19O2S1:f3O2g03OYS1;f2O1O3g00SDg00QhS1<Q!tC$KlS1=g00LoS1>O1p,3szcO2Q1!s1&Q!sD$R_S1?Q!s%E>O1O1S1@O1!s$7S1AO2S1B!te$Q6S1Cf5p,1XO2g00:5S1Dg011mS1E!s>'!tU$1Xf5O2O2Q1DQ1Ef6!sA16O2g01YES1Fg03Q]S1G!v;%Q19f7O3Q1<Q14Q15Q16Q!vW&3Q!vA%Hf7O2Q1;f6O1!sP$g00:US1IQ!v='YmS1Jp,1XQ1=!uX/KO2S1L!se%Ef7!ta%S1MO2O1Q1Ig00ZJS1NQ!xn$!st$<Q11Q12f0O2S1OQ11f0p,3cntO!x`$P!ts$0f8g00N4S1QQ1Q!tF&g00LJS1RQ1R!tQ/SO1S1TO1S1UO2S1Vg00KOS1Wf0Q1W!t}$R!s%-!s[&XO1S1YO1S1ZO1S1[!x^'S1\!tV%]O3O2i201jpB0120O2O1O2O2O2f0Q1Mg03E<S1^Q!w+/8!w+3Hf8!vv%7!vv&Q!vq'Q1L!sB%Ef8!vS%!vP&Q!vK0!v+'9Q!t_%!tZ1g01@=S1_!t=':!sy%5!tP%f0Q1;f8O1O3i211c!sb$1f4!xn%g00P7S1`!xp&af8O2S1bg03GSS1c!wF$F5S1d!tY$JQ1Wg00lCg00m[S1ep,2jnO1!zp$o!sh$fO2!t{%p,1NQ1fO3S1geS1hQ1gQ!sm&Qg00^FS1iQ!}]-Q1QQ1[Q1Wp,7stridegp,3idx!w5%S1j!t$-XQ1jO3S1keS1lQ1k!t$'ep,2scO1!sQ,!}k%!s>+3S1meS1nQ1m!sZ%g010Og006J!{q%p,1gO2O1S1o!sk,!t_'Q1oO3S1peS1qQ1pp,2SC!{1+!t1%2S1rQ1E!s3$!z4-T!~Q'sO2S1tO2S1u!s`$rQ1t!x}+!}x$>!x~%>Q1V!x}%f0!sM%p,1J!t</jnO2S1v!t<%jnQ!t&%wO2S1x!sN$vQ1w!t&1C!t&%C!t&0vQ1wp-!z'%0g012IS1yg012iS1zO1g013US1{Q!s3&45S1|!sP%4SS1}Q10!#7L$~f1g01L`S20Q10O1O4S21g0151S22!s8$g01H6S23g0163S24!s;'6^S25g017=S26Q26g017]S27g015OS28Q!sQ&Q25Q!sG$Q!sB$8=S29!tX%9KS2:!u8$!~;&2S2;g02cZS2<Q!sA&>O2S2=O4g01<>S2>O7S2?g00?@S2@Q26!to%ZS2A!t?:I>S2B!sB7Q!tr9Q!tm$Q2=g01IbS2CQ2;O4Q!tH%Dg01M>S2E!s`7f4O6S2FO7O6O8g01<^!sL,7O2S2Gg01=@f0f2Q1dg01>2S2Hg01>RS2I!zx%!s6$?2f!we$Q2IO3dg01?^!v&$2f1O3O4S2Ji224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!#4@$6i274__p!sB%7!yj+Q1Ef1f0O2!zH%f1!yF$2K!#=$$1JIS2LpB1000!s++125!s+$6!s+$7f!sj$G!zu$fG!{1$?O4i287__arith!tj$8i292H!tZ%9i2:2H!tX%:!tL%n20010!s#$12!s/&i2;1a!sc$;i2<2H0!sW$<i2=1H!s1$=!sb=!s]'>;heq_!#4b&B212>i2?7!s;$zc!s7$?i2@5heq_X!s5$@i2A!s5$N!s5$AO2O6!#8~&b!#8w,Cf9Q1L!#>%'!s3'1Q1Lf9!#>B,:!s?/:O2S2M!#9x2;!#9x$:!#9x6;O2S2NQ1Ef;!#9{E<!#9{7S2O!wk%;!tZ&!#:,'af<!#:,3<O1O3!#:$%3!tp&<O2S2Pg03SAS2Qf<g02aeS2Rf<O1Q1F!tL&=Q1LO3!s60!#?w+!#=o'2SO2S2T!sO<!#3$%UO3!uZ9>!uZ2S2V!w5$2Lf0!sI,!tW$!#:w$!#9{$!#9M$!#8i,!#82,!sa%!#7n+!#7I,!sA%!#7,2Y_S2WQ1zg01^ES2Xg01ZkS2Y!sD%];S2Z!s1&dS2[!#G~$^cS2\!uU+]g01[TS2^!sN%\=S2_g01\\S2`!sH%aO3Q!sE$Q2`O2S2bO3g01anS2cO2Q1yQ1zO1O3S2dQ!#8O%Q1|!tp$!s+$!#87%f2Q!#8U$!sz$eO4f2!sG5~O4O4S2fQ!#8Z%Q23!#6HU!#7o$!xL$gg01;4S2hg01;[S2i!sG-@O2S2jg019nS2k!s9$KO2S2lO3S2m!#7%'nQ!#8F%!t[YgQ2<Q!su-o!su,FO8S2pO8Q2GQ2J!#6Y$!#6M$!#6D$!#6<$!#64$!#6+3!yv$0Q1Jf1!u-&qO3S2rQ1Ef1Q1Jf2!s=$O2f4!#6/$S2s!#68=2Lp,1XfNf?fBO5!#6$$!#5z$!#5tB!#58$!#5i$!#5dH!#5U$!#5J$!#5A$!#58$i2B1E!si$Bf0!~-/>Q!}]1>Q!}L=?!}L0S2tO2S2u!#5^$!sf'?!sv2?!sv>@!#4x2!~?0@!sp$S2v!~B{Q!|d-!{~cgQ2hQ!{i&jQ!{Y%2SO2O3!z\+w!z\,!zWg!t+%S2xQ!z;GPf?fD!z;~!z;@!z67@!y->A!y-&S2y!y1'S2zO2S2{!sg,A!sg$S2|!sj9B!zj2}O2S2~!yv/B!sg%30!yv~!yv~0!#<7,31!y~,32!y~q!t4+O3S33!z'HRf?fF!z'~!z'L!y/7C!#?A234!sO9D!zD'3!vE%0S36!xU&!sO1F!sO+7!s>$!#YQ&1O2Q11f1!#YN,38!sZ&GQ1QQ1VQ1Wf1Q!#X;%39O3!t/&!si'3!si%3!si/:!si&J!si,4!si+;!#AIv!s%+!vD'!s%-2WQ1zQ2XQ!#AO&_1S3<!s1%aES3=!sN$[O2S3>g03APS3?!s^$YQ10Q!sP$!#A8&_!s%'`O1O1S3@O1S3AO2S3BQ!#A`$!sZ$!#BU&`CS3C!t+$@g01`dS3D!sE$[Q!|&/Q1>!s9'!v?$EO4S3F!#BU+!t@$3AO1S3G!|Z%HO3Q3BO3!t?+!ts&b!tS$S3IQ2bO3!sF$!uA/!te$Q!t`'Q!t[/2\Q1Z!t['3EO4O3Q!t5$!s`/2]!ta&3GO2!tn+3@O2S3JO3S3K!t_,I!s`'b!tk&3>!tk&L!th%O3Q!#Dp0!#Dm7!s+&}Q10f5O2S3Mf6!#Da&O4f6!sA&!{A$NO4f!#ES@6O2!s[-4O2S3OO4O4!#EGf?!#Jz,3PO2S3QQ2h!sD-SO1O2!#5Y%!#E'chg018hS3R!vy$!s+$!#6s+UO2S3SO3S3Tg01:QS3U!tw-YO2S3VQ!s:&!sX%!{c$WQ3Q!wb&!#7O&X!twD!#X:V!tB%!{R$YQ2CQ3V!t?+ZQ!#X;98O6S3[!vXFo!u%w31!tv$Q!tv+\!tv;9O6!tsF!tQ\2=!tQ+]!tQ;:!tQ1!sK9;O6O8!s$,!#<rFi2C4__x!#TC$Ci2D4__x!sH%Di2E4__x!sP%Ei2F4__x!#=L$F!#=R$i2G4__p!#:s$Gi2H4__p!sr%Hi2I4__p!sr%I!#7uA!#9Q$1f5O3!s2&!#g?$Qf4!{a$Q1Wf5Q1WQ1[f!yz$^O2O2!#Wy%1Q12f6O2!#jq&5Q1Jf6!#MB%!sH'!#7?$!#3v$_!#Xe$<Q3_f=O2f?!#\t1!s+;!#?`0C!s+$D!s+$E!s+$F!#?x$!s+$G!s+$H!s+$If0Q2L!#sS$cnt!#WZ&Z!#3^$`O2S3aQ1BQ11fD!#<a&S3b!#i6+fDp,1XfZ!#iN$!sI%f<f?f@fNfUp,3CNTO@!#A/~!#A/Bi2J2H!#p;$J!sp?012=!s+$0!sL%i2K1x!sQ112K!sQ+f0O1!sD-211000!s'$!sF01!sF[Q1IQ!#\Y$O1e!#_u,2PQ1;f;O1O3S3cg02I8S3d!sC&!#]N$=!#_@$<!#_@6!sB$Ef=!#_=+S3e!t:$VO1S3fO2f0Q3dQ3eQ3f!#AoL!t1/!#lA&!t1/g!#B6;!s`/H!s`%H!s`,!#Ja4!#=W%!#Jf+1!#<=`;Q2<!#Jf&=Q2lO3S3h!#;~3A!#6WlhQ!#k</3iQ!#jt&!#K`W!#Yw%!#\>%3j!#3^'2qf2O!#GW$!#iCHL!w=%!s-%f@O4!}l~!}l>Q2V!#KE%2!#H_&0Q2yQ1<Q!#JK'BQ!#J9+!#Iu'EQ!#Ic{!#8`/!#IW0!#EF+!#I[&_!#Fv-XQ3F!#Ly$k!#Gc0aQ3B!#G~%S3l!#H'33kQ!#F^-!t20Q2aQ2a!sY5=!s+$`O2!#Ho+!t$&!sG/2S!sG0K!#GF&!#GJP3Of4!#G@,4Q1~!s,%!#G0$ef4Q3N!#FkF!#C{[!#CC<6O6S3m!#CC}3\!~BBQ!~B$!#EO$A!#HU'!#A]D7O6S3n!#A\N!s+$C!s+$D!~z&B012G!#@^6!|4$1!#@L%2!#I/%oQ1Wf3!#@O%0O2S3p!#@O24O2f5!#7A$3Q1Jf4!#@O8!{L$qQ11f3!ul%2f9!#@AW!#@5%!#@%$3b!#?I%U!#?I$f?f@fIfPO:!#4M~!#4M<!sd$B!s+$!#?5O!#?0<Q3feO4O4i2L2H!#wD$Li2M2L!#F,$Mf!y<$Ng02[hS3rQ1<Q3c!#=n2<!wf%<!#v,E=!$1&93U?!#t@%!st%!#>:K!xt/!sh'BO2S3sO2Q11Q3s!#m4&!#>C;!si7GO2S3t!si&t!si-!sY%!#>LY3i!~SD?!sH,!#MP\!#?8';O3S3u!#?8'!sa@u!sa$l!#36'!~dK!v+'1Q3j!#_L$Ef2f1O2S3v!v{4f2!}a%w!vy&w!vy&!}V;f0fK!wW$?fC!#>S~!#>S>O2!{2-!#Fi'a!#|0'!yH%=!{`$2g00ZdS3xf0!$8r$N1v!tL$N!slI>!sl%Q!sg'!sb%!#co+!s_<@!s_2!|QN4!#d1%!sv%3tO2O3!|<=!sT$L!tL2L!#7]$!|/N!$2@@!#j~,;!s/-=!#ZP,!zYO!u&$!#j`&!#68%O2O3!z$1!u@$PO2!y|~!y|>!tt&A!vx2A!tx%g004RS3y!uE$!wo&sO2!y&2!#<2$zQ3xf3!z=%O1z!te$Of1fBf0!$0#+!sU$BO2S3{Q3x!$I8$!$,}/CO!$,}2C!$,},:!t2&!sy-!s7%Q1;fB!ss-3xf4O1!sp$5p-0f0g03>nQ2Li2P4hintn01!v@%21012N1012Pi2Q1e!t8$QS3|g01F;S3}!tR&!tA$2LQ3r!{}$O2S3~!va$=!s+$Li2R2Hv!s2$R!s>'0!s2$012N!#;W>212QO2i2S3GE!u_%Sf0O1i2T1si2U1l!s]$12T01021112U!s'$!s_$T!tK%O3i2V1L!sc$V!#o]$!$>j$7O2Q1Cf8Q1VO!$3o&!s3'1Q1Vf8O!$40+9!s?/9O!#}g$!$G:,:O!$G:3:O2Q1;f9!#S~02MQ1Ef:p!#=/D;!#=/7!#;:$Ef:!t_$g03Db!tW0;O3S40Q2Og03W;!$Q-%Q1`p,2s!#Z/%!zm$!#Z~'>O1O2p,2mmp,!#4;%f;!#>,Q!{~'Q1EfA!$BZ%S41!#=w@!s[$F!s[%F!s[+!#=id!#U7E!#i&%=Q3SO3S4!#hA'44!#>LCD!#>LCDQ44!#=BTEf1Q1Qf!#j_%45O2Q2K!vG%!#=8%46!#HA$3o!#=5A!#4U$?fB!#Tb~!#Tb?!#?J%!$Ln%g00]f!s1%Q19!{`$4O3S47!#cd$Ef;Q1QQ47!uq$O2O2e!sg2p,1pO3S48!sW18!sW,O:O3i2W2L!|<%W!~F&Q1V!}=%^Q!{z$!#6M,:!sr%!#6M/;!#6M,7!#6s%;O2S49Q1c!{{PIQ41O!{f>IQ4!#]e~!#]e&43!#\L/!#]WZF!{8%!#]&Z1Q45!#E]$<f3Q1Ef2Q1Qf1!{P&:O2!#]&I!#38$JO2!{H'!#EU~!#EU@!#<Q'49!$EL'g00jlg01ChS4;Q1JQ1J!#N?&!#m1%\O2S4<Q1!#9M&4!wj$!s7$3S4=!y,$=!#{N$!sD+!sp'=!sp3!s\&>!s\$>O1!#9u2>!#9u$=!#fu6!$T1&!#9|02u!#9Y$f0!tK3>!tK:?Q1C!#9A$g00_AS4@!sW&?!un5A!uM&E!#9r%!s7%1Q4A!$'C+!sG1!ss'@!ss5B!sb&B!sb'!ut3!t'$;f@!ut7!#:G&!ut2~!ut,!tQ4A!tQ5CO!$I{&3{!#3N1B!#3N,6!t_&BO2S4DQ2QfBQ2RfBO!$7R,C!$Ij1C!$=0$4E!s90!$7u+36O2S4FO2S4G!$=j0D!$I'?g02EFS4H!uK&I!uK-S4I!uN&J!vD$2Q4I!w&%1!ug'K!s?'!y+'K!sf0L!$02%!}~/S4Mg01BVS4N!sZ&J!sZ0O!t%&P!t%'OO2S4QQ!t:,!wG'L!s^0R!s^&S!t=3T!$9Jc!#7$3!$9OD!$H4ajQ2CQ2g!#7J3FO8S4U!#6rNS4V!$;c,r!#>y$1!$Gm,4W!#6^:S4X!$9V+VfAfN!$9V~212;i2X6__sat!#7k$Xi2Y!s6%!tF%Y!#6{:!t+$!$@{1D!$G;1D!$?a$4Y!#H$8E!$@J04ZO2S4[O!$H6/E!sy2E!sy&\!sy,3!#e3$0O2S4]!}>1F!sd&!}>9Q4HQ!|>&S4^!{Q'LO2S4_Q!|v5M!{b0`!|v8aQ4NQ!{~+b!si'RO2!|[6N!sw0c!s[&dO2S4e!s}1f!|^~!|^<!$I?+!{eSg!{e-xQ!{T?h!{T,XfAfP!$B+~!$B+'X!{@UF!$I==G!$AN&4i!{0'j!{'1G!sd>H!#Pm1!z}/H!s^&!z}>!zE%!yp'`O2S4k!zz6O!z%0l!zz6!zw$c!st0c!zt8P!#<r2!#Ls1!zh~!zh:!$J%,!zhSm!tF,33!zh@n!zh,ZfAfR!zh~!zhX!yr7I!zX+o!yu+!sO8J!zC0!#e'+!sI-L!sI&Q!#~0-M!#~06P!#~0$!#_y%!$I2&5!yB&S4p!s>$O!sT$!#_:&1O2S4qQ1;fR!#DY$!#K'$!sV$r!z@$V!#T'$s!t3%!{@,4p!#G:8t!#Dm55!{l0u!t`&!u,&<!sN,6!{I43i2Z2QB!x{$Zi2[2M!y;%[i2\3GE2!s3$\i2]2G!$7A$]S4v!s/$Li2^2Ho!s2$^i2_3off!w,$_!|g'pO2S4w!v,/!vT,6!vT+xO2S4yQ1;fQ!v@-!sP,7!sP&O2S4z!vP%!sC,8!sC-{!v`2!sL,9!~,'!vp9|!vp5!sb,:!#:\%}!se0S4~!u7'50!#4v>!st2?!tX5S51!#4K-51!#4K/!uB4A!sh7!#4^6Q!#G:&!sb,@!uB%53!se24!tO04O2S55!#5w4!sn,B!tR76!tR6!#n99Q1WfC!tZ&7!t'057!s|28!#nWBQ1WfH!sr&9!sr19!sr0!#nj4!#794!$,I%~f1Q3N!$+{-!#vE?!$JJ$=!s/&3WQ2;O3O3S5:!#o;,!s+$!$KX/!$Lj'!$[J$5;Q3SO3Q5:O3Q5;O3!s5$!#oaM!s+$CS5<!uV-!v@'!%1:$[f!$sq$5=!vG,3oQ5=O2f2!vE+!#8s3CS5>!#p:$!$%J%LO3!#8rC1!#8rM1!#8rVS5?!uV,;!xp&!zi15@!yd2AO3S5BQ1_!s]&<!s]&C!vK+f=Q4@f0!{2%!#Sj$OS5D!#8C$f<!sN-f0!sF,E!%/2$f<O2S5FQ4@Q5!{F'Gg03IQS5H!t;$!#31>!}=&S5IQ!}50;Q!|j8S5JQ4NQ!~Z&S5!sV'52!#@l158!sd8L!}S4g03J1S5M!tv$!y>$N!}2<!sA%!#@o1!$9c4LQ2bO3S5O!$7Q1S5P!$ug?3!$7G$1!s=4!$7L$S5Q!#c>_!}8&g!#kf$5RQ2C!s:&5R!~-'j!~--=O3S5S!#z%/!$70X!$QM;5O6O7S5T!t#,!u6?5Sg03JMQ3Y!$'B&!$6~T7S5U!$6r01Q4:Q1Q!s+$Wf2Q!$6Y%!$6721O2S5Vf4O2S5WQ5MQ3^!yE$!#8G/B!$6/77S5Xf0Q1B!#Q&$!#3U%DfdO6!#3WC!#EK~B212AO3O6!#3E0C!#3E1Yf0!tw&!#yW$Z!s+$[!s+$\!s+$]!s+$!#x[$^fQf0fNfEfIfFfBf?O!#ay$0f5!#Bp+Q!t/0Z!#3~%!#?8CfV!s^0[!#=W/[!#?$6fX!sX0\!~r6!#>p'fW!sR0]!t+0]!#MS7Y!#B:2!#MSj!$X55!#3k1!$eU'3B!$E9+J!$EI'!$DQD!#3d&5!$D[&Mf2!$D[+!$df33Of5!$Dz,5!$DhI!#`3@!%<&&3P!#>K$^!$dM0X!s<%_!#4,an!#3]A^!$_+/!$e`b=Q2<Q!u&M!#7W?T!#cK/S5`!su+3[!$EW_!%&3$!$E]%S5a!$_@9!}n$4f3O3Q1<f6Q11f5!#B+$!$:[$5!|/&Qf5!{j$f4O2f:!#5i1!#5uB!$^A-!$E+%S5b!$^2&Q12fGO2S5cfG!}/,c!}/3p,1Xf!$]q&AfCfQfXO!#5W$8i2`2H!#@D$`!s+$9!#6cG:!s+$<!#U0h!#6<'!$Elo!$]v~!$]v,B!$]v24DQ1;fA!#@b$dQ!$]q1CO2!$54,<Q3gQ1IQ4FO1S5e!$]R'gQ5e!#8@DG!#7:/f!#7:/fO2S5g!#8C/!#p~%!#80:H!st0h!st0h!#801!#pU%!#OAC!#uY,K!{~%!#qx%O2O1S5if!$_;FP!s`%P!s`,f!$$TfD!$$&\2?!$$&RS5j!$$,-f0!$$++3v!$#sES5kf0!v-&TO2fT!~2$L!$#u~!$#u'!}vBQ4F!#_P%4Z!#_5'4i!#^{/H!#^{6K!#^{-!#^i5H!#E-$lQ1;fM!|>$!#\V&!s+$^!u9$_Q!#\>/HQ4xO2S5mQ1;fL!s[%zQ4{Q4|Q50Q5?Q!#OS'5CQ!#O+,5EQ5FQ5GQ!#NUB5IQ5JQ5KQ!#ME5Q!#M5GQ5UQ!#Fs8_!#Fs~!#FsO!#FWSLf0fIf9fDfAf=f:!#FW-S!#F<@!#Fa%!#3q&Z!#F%7S!#4K/n!#4w?R!sR0o!t+0oO2S5p!#F+5T!#;{2S5q!#F/gQ5aQ!#=H&!#=>0^!#=>7^!#=>,LfS!#=>&!w,$!#=8~!#=8~!#=89Q5eeO4!#4r%!y_%Z!$;M&4C!$06'!$[x$5d!v|$!#8f,B!#8f$B!#8f+Q1IQ34!$[U&1CG!w0&B!y$0r!#YlA!sZ%F!sZ0s!y\0s!zb2!#;t%!zO5!#='&!#<x/@!#<x8!#<,84Q10!#Yt%3O1S5t!#3g<t!#Yv7!#YM,!#XqD!#Gk,!sH;T!#;}C!#WM@Q2h!#WK,6!#WMV!#WJ23o!#8x$uQ5W!vP&!#W#$3!#<F400!#H9:7f0Q1!y@$fS!#78%HfN!#78~!#78L!uL&5rQ1QQ1WQ1\Q4@!s5$!y]$!zB$!s3'O!$S<$!#s>,C!{10v!{1&!#g2'!sJ$D!sJ0w!t61w!t%&S5xf0!#d4+f0!$j{$6!tm'v!s]1v!tm'1!te/1QQ5x!$?8%!tR1E!tR0y!#d}+f0Q5xg03XcQ5xO1!t?,wQ5xO3g03YDQ5y!~6@JQ4MQ4PQ!$6o64k!|d=pf!$OD~!#bV&!#lX$S5z!%3{05{!#a4H!%7~$!#mh%u!sr&|!#a@'!$eXP4:f0!#5B'!w`%1!#l{+2!|S5!$^4%VfK!#ltE!#Ef~!#Ef$!xqX1EQ!$>u&5}!x|=}f!$|EY!#\n-!$|402b!${l5JO3Q5O!$zrL!%BX+!%Bu/!s='4Q!%BWH!#8ND!#i=<!$zOG!$nM\!$Ox'3n!t6/!{|C<Q5S!#j0,!$z2t1Q1Qf3!#4b%~!|6%<Q5V!#[F$<Q3q!&&b%!yv$WQ1[f3O2S60!#j=3!#:9<!$yL23a!#:H&V!#A\$!#:N%KfQ!%9g%9!}>~!}>JO4!#A#+5y!#8Y%g03EV!s8$!#B0$S61!$7Z?!#Vf$Q!$H//;!$>t&!#BN4!$@1%Q!$?{/@Q!$?h7!$aO74eQ11Q4d!$OG+f!$xAA!uV%!#KX$S6!xm$1Q62!sg1!#96}Y!#9$063!}:D!$aFC63Q2D!$aFTO!$a5&3Q46!#r[<!&2t&!vV$!#m_$fAfE!#WqE!$##~B!$wK&!$3a5Q6!%Z/&O2Q3xQ1!$oO%!zv;^Q4aQ4bQ!$Eb6!#Rt$O!t&,4@Q!$?K%!#CF'f!$v6@T!sc,5q!s[0v!$-I0!#o~=JO3!#9o%!#9RD3O!#oc-!$//3!zsV5|Q2h!#|;&!#|A'!#oA$XO2O3S64Q5;!#|JK!#A]J!$xb$!#}m%z!tI&5;Q64!#}_,!#8sV!w;0!#FQ-!#`v%!%M=$Q60f!#G0$5u!x:&2Q1QQ5~Q!%`@$WQ1[!&>H$!$0D%!#8gCf!&5f&4@Q!#wh%p!$J@$CfM!#L&E!|a~!|a%!u^&G!{W0!#hz'!#Kw&!$A70!sI$h!sI/!vu'5Q3z!}8,!tt$Of1fH!$z33H!}`1!$z1,IO!$jb2I!$^:,=!s\'!$z2/!s8$Q1;fH!su-!s='3|Q!$yM$I!$yM,!$yC1a2Hz!s2$a!s>-ai2b2QP!s2$bi2c2DM!s2$c!s+/O2i2d2QS!tn$d!#o:'!$y6;012[!#Y:$IQ4?O1!ur0?!ur4?O!&'|4?O2S65Q2Qf?Q2Rf!sk$!%qZ+!$a-&2vQ2{!$NB0A!&&^vQ4VQ!$[0-Qf?fI!%te~!%teRA!$Ym'2|Q2~O!$R,/B!sC+30Q34!vN'4E!vDtgQ!$Ux-Sf?fK!vD~!vDK4GQ1FQ4YQ4[!up&\!uptmQ!$Q$-Uf?fM!up~!upL]!#o|&j!#o|+oQ!#o|-J!#o|6MQ3;O3f?!#o~8!$O_$O!#o?$rQ4s!~F$tO1!#9l%4;Q!$Nk%Q12O3i2e2M1pB112e!s+$\!s+$]S6!#9<$!#pX9!$MS$N!#pM,1IQ4|O1!x&M!t]%53Q54!$H>FE!#Gf%!$I2067!$H>:5<Q!$Dp1I!$Dp~!$Dp'!#;$;Q4}Q4~!#]{'5@!#>H+4;f0!wY,!t;$Og03B9!$E:%Q5A!#p{1!%3}$!#pu%S6!uI%!#px&Nf0fKfBfFfCf?O;O!&AG$!$%q~!$%qz?!$%q265Q1;f>!z6$!$%n1@O2!#:N'!yV$!#lw,!sB$E!$vs&O2O1S69!t2$zO1S6:!$&5&69Q6:!{%N!t1-!%1k&p!$#j/!#[j8i!zd,jQ!#}N,OO2!$b;$fG!%\I~!%\I@z!%\I&}!#4D'35!#4D/E!#4D6H!#4D$:!#4D8!#}:$J!wb$!#3`@!#}/$I!sP%!{>1If0fFf9fAf>f:!{>yQ6:!#sw2ef0O1i2f1n!#B62Q1112!&MY$!%<F'!sY$\!#BdG]!sLCi2g3SZ!%>\$g!v$/i2h<CEIL_RANGE__!sH$hi2i1h!sG$!$jY$_o").
Qed.

Lemma ntF_shadow_other q : q <> fst b -> get_shadow stF q = get_shadow st3 q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NE. unfold stF. rewrite (smg_shadow_other nt_stT sc cnt (cnt - 1) mm p q) by exact NE. apply ntT_shadow_other. exact NE.
Qed.
End NEST.
End WithCeiling0.
