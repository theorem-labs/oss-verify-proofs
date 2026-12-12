(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import SysStep SFModel. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocRep F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocHINV MallocKit_A.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_AB.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import Malloc_fp MallocKit_A2 F_malloc_big.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A3 ASlot_W9 ASlot_W13 ASlot_W14 ASlot_M4P.
Import ListNotations.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ASlot_M5P () := KReplay.lz_vm "#$GkI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t?~lWin;!t?-!up,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!vO?2!sD=8positive03!sKG1C<!v$q4UnpW!v,&9ASlot_M5P<WithCeiling04NEST9szc_rangeC!v?78eq_ind_rI!wpr4Spec!wu'cellval!z?u!t4/9cell_read!t4~c:get_shadow!xA~!xA@6nt_stW!x>29Datatypes3fst!~f>N!{w>3sub!|W82ex00!s@:q00K!yT~!yT+1C:!w7~!s,%Rep<ticks_ok_wr8K!w';4prod01!vh=add!wh=snd!#3<F2!t,=mul!#4i?3!sa=div!vh~!vh-8!vh'!}G~c3wr8!ub<6shiftr!sF<4land!sdB!w-A1C;!~d~!~d9>!z`+same2!v|~c8put_meta!t3~c<m_set_maplen!t7~c<ge!uD%_recK!#4|:1I35stdpp4gma!s'%00C4!s:%7n!xq%1N6eq_decC!sS&9countable;N_!s2+!#<E~6!#9}$!#<D~oc8s!#;4&!u@~6s_tick!}?=!w1%!#9v16Specif7sumbool00!#@p73not!#5b<lor!xv:x01!ui~c4UNIT!#@7~:size_class!t5~c2IB!#BM~!#BM$tride!#I<=t!#==<list01I4!sb&9micromega:ZM!s1';!sw%!u1$!#@t3!sr30K!sr56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!vV8!sI22!sIE!t7F5!u,D3Op2!spG4K!v_A1!wF<8B!v8&C!zU@CZ!sT$Checker_sou!w{?!#5Y$K!sFA1!t@A=!t@0C!zk<4find!#6l76!#P^$!#AK~!#AK9G!#Oe'_wr8_same_land!u<69SatDivModCZ_div_nonneg!s,&!#3n;7div_mo!#D^=modulo!sF<=mod_pos_b!x9@:comparison!x?>!sL/2!#:b74True!#:dt3Lib9LiaTuning9zify_done!#4lE8!sJF7!uh<6opti!ud%!slD!~EJ3!#R175False00!{+~!{+;D!{+1other'!#9J?1!v+F3!u@~!u@;?!#De$_!#J_~!#J_&9zero_hdrs!}R=to_nat!v#~!v#;Bzh_!xD,!x@$!tt=of!tt$!xA5;ZifyClasses7rew_iff!#Ut=ax!sjB9and_morph!sOB6eq!t:$!sLA5mkrel!#bA8iff_refl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#7%;3nat!#Aw7!t6+@!wp%_!ym%_eq!wS<8max_sp!#L,3!#K/%or!#=L>list!#5G7!#F=:3!#5OC5Psatz06!sOK2K!vD@!sEB1!t5K4!#BP=3Pol!sp8!u|;2!tDK5!sOK3!tmC2!sGC!w`L7!u_N1!#hS~!#hSDT!#o=~!#o=@lot_geom!#TS~4optr!t/~c5m_mem!#A$C!#W0~c4aptrI!tQC0!#]`~6reg!t3$!#_3&4base6lookupC!#_t-;gmap_!s?&!#?8~s_!tb%s!un~c5rkind!#`O~oc6r_kindK!u=~!u=&3!u=~c;round_up_pg!}H~c5r_len!#Sm<prod!{s~loc4ghdr!{q,9decidable;prod_!#hD%!#h]2Z!#h];>!s]$!s5+!#h~5Z!sD-!uO~8s_groups!#t+~!#t++9meta_slot!wt~c4meta!#{G~!t1'!#8R~c7r_cell!#MU,N!#FC'Nat1N2lt!#>%~!#>%>8ntT_proj!x5~c4area!#7/~oc7s_area!#kT~c:s_next_ri!$/'~c:s_reserved!|j~c4mctx!w[~loc5s_ctx!xe~c7s_slots!#`173and!$-V~oc<!s,%Kit_ABD!#5i'!#dN$!zN%!#BR/decide!s:0:!s:%_!#U7:9False_ind!#3%~!#3%>7ntT_rec!$'n<of_N!u387iff_sym!sa34Znat3N2Z7inj!#Yc6!sG+9is!#g`&!#Nv4!#h9/mod!#h91!vN~!vN@X_mod16!#aqE6!tr~!tr@?ntT!#:3$!#^r%!tV~!tV?:nt_written!#gzH5".
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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
Proof. ltac2:(KReplay.run1z (kr_t_ASlot_M5P ()) [] "#$f2p%1p%2p%3p%4p'2g0000S10g000Np,4CE__O1g002?!s4/3jS11g004ES12g004aS13g005?S14O1f1O2Q12f1Q!s<%dS15Q14O1O1S16O2O2g006IQ11Q12Q13!sB$p,3szcO2S17Q12!s4%!sB$5!s%F!t&&8O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O1S1AO1S1BO1S1C!ta&8KS1Dg008iS1Eg00:OS1Fg00<5S1Gg00=\S1Hg00?[S1Ig00@8S1JQ10p,1pO3S1KO2S1Lg00@VS1Mp,1Xf3O2S1NO2Q!sw$A3S1OQ10Q!w$$AMS1PQ1Ef1g00AgS1Qf0O1O3i201vpB0120O2i211c!s3$1S1Rg00CMS1S!wS&p,3st3g00E@S1TQ!t[$Q1IQ!td'bO3S1Ug00E`S1VQ1Vg00F=S1W!sH1XQ1V!wq%FZS1YQ!s%,!vv&ZO1S1[O1S1\O1S1]g00G?S1^p,7stridegp,3idxO2O2O2S1_g00G\S1`!sk/aO2S1bO4S1cg00H:S1dQ1MQ1_!tL$XQ1]O2S1eO2S1f!s3&gp,3TK3O5g00HWS1hg00JFS1iQ1cQ!sD$st3O3S1jO1Q!v4+Q1jQ!v+,U!t,$b!y}'O2S1kO4S1lg00KfS1mQ1g!sC$!uV$nO2S1of0O5Q1hQ1iQ1lQ1oQ1jO3S1p!t41p!t44_Q1`!zN/qO2S1rO4S1s!v?%!t#/!s9&Q!yR%t!t&1tQ1s!wv%LFS1u!sQ'3Q!{@%vO2S1wg00Ldg00MDS1x!|:'!w7,yO1S1z!wX%{!tH0Q1{Q1tO3S1|!~-$MbQ1|g00OdS1}p,2mmg00QIQ1xg00S2S1~!w1%!sA$!sw$20Q1|O3S21g00T[S22g00U5Q1Jg00UIg00Ubg00V@S23O4g00WeQ1|O1O2Q22!sL%YJ!s8&!ti'21!t[$ZmS24f8Q16!}K$[MS25Q1PQ10!s;%3S26g00[mS27Q26!sz%!sH'9!sH&8Q27Q28O1Q!}#'!sG$EQ1FQ1G!u|%g00\FQ1w!vX$Y!s%4!x5+29O1S2:!s2%;O1!s$$2S2<Q21O3Q1UO2S2=!{2%f;O2S2>O2S2?Q!~/'!~&'f!tS%0f:!tt&@Q1D!ti$6!s+$!#5e-f0!#6B$0!u~$O2S2A!uA6!tE+!}/$!t?4i222HkpB1122i231k!s?$3!t81!t/$S2B!s9$6Q!#7G'\cS2C!t?;!s[&D!tC4Q1uQ2<!t&$=O1S2EO2S2F!xc$0!sa$^g00]=S2Gg00^^S2Hp,2jnO1!tB$`!sU$IO2!vG%p,1NQ2IO3S2JeS2KQ2J!sp'_!sJ-XQ1_O3S2LeS2MQ2L!sJ&!t%$sc!y7$!sQ&3szc!s>-3S2NeS2OQ2N!sZ%g00adQ!{U,1gO2O1S2P!si,!#5H&Q2PO3S2QeS2RQ2Qp,2SC!vw'x!t/%2S2Sg00cKS2T!s8$Q13Q2;O1S2!yJ$VO2S2WQ11Q2SQ2V!t0%Q1rQ2DO3S2Xf0!s?%p,1J!t%/jnO2S2YQ!s|$jnQ!st%ZO2S2[!st$YQ2ZQ!sf%!s1$!x3&0g00cgS2\g00dGS2]!|~$e3S2^Q!s3'SS2_!sP%f1S2`Q10f2O2f1Q!s2%3O2S2aO4S2bg00fOS2cQ10!sa$fmS2dg00gQS2e!s;'h<S2fg00h[S2gQ2gg00i;S2hg00i[S2i!t9%jFS2j!wy$j!s7&iS2k!u&$4O2S2l!s?+kLS2m!s?$]O2S2ng00koS2o!sc$!sX%!#5W%2S2p!s9'5!s9+qO3O3O3S2rQ!sn&qO2O3S2sg00lRS2tg00m9S2u!sx$!sL+!{T$vO!#4z$m\S2wO7g00n<Q!ub&Q2hO2S2xg00n^f0f2Q22g00oPS2yg0100S2z!y[%!s6%Pf!vw$Q2zO3dg011<!t6$xf1O3O4S2{i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!}<$7i284__x2!s4$8i294__x!}X%9!x|+!z-'VQ1Vf!s-%]Q1^f1!#3T$O2S2|!v>$Q1MQ2|!~x%3pB1127!s+$8!s+$9f0!#:=$!|&-1XO3S2}i2:7__arith!tt$:i2;2H!td%;i2<2H!t~%<f1f0O2n200100001012!s/$00i2=1a!sc$=i2>2H0!sW$>i2?1H!s1$?!sb=!s]'@;heq_!#@8&B212@i2A7!s;$zc!s7$Ai2B5heq_X!s5$Bi2C!s5$N!s5$CQ2Xg011[S2~!vQ$r!v]'!#5k%!#7T$QQ2F!#CG$D1z!tk$Dg0127S30Q21Q1U!~:$<f5O5Q2Df0O6!t+$?O4!sS$2f;f0f9O7i2E1e!s9$Ef!yq$7Q2@O1Q1D!#:`+!sv$O2S31Q2>O2Q1RQ1DQ23Q1GQ1|!sB&2!s7$!#9+2f1!#9'%=!#9'9F1s!s3$F!t@01t!s|$!t=$S33!t@&!sE,p!tC&4!t_+24f;!#BV+!#=;+!s;,3S35Q27Q35!sH1<!sH/6!sH$6!#=b734!uB&>!uB8!#<`'=!sw/7!#<e&!#;G&0Q2AQ27!sR&1!#=4$38O1S39!tC?3!v_:G2N!|6%G!#<j$!#<e8!v7,BO2!tM+!#=,-3O1Q!#<r4!tM'!sh,S3:!#<w71oQ2EO2S3;Q!#<'%!#;e$!#;7$!#:U+!#9{5kQ3:O3S3<!#9{/!#9V-!sA%!#9V/Q2\Q2]O1Q!#9G%Q2bQ!#8o%Q2d!#6%+fQ2g!s%$hQ2iQ!#8F&!s+'!#6s'aO2O3S3=!s6'!ue,>O3S3?Q2tQ!#7O'3>O3O4Q2wO7Q2xQ2{!#67$!#6'$!#5z$!#5r$!#5j$!#5b=Q2|!tJ$S3@!tB/A!#5]&!s9'!#5b6Q2}!#5@$!#5:$!#54B!#4P$!#5%$!#4|H!#4m$!#4b$!#4Y$!#4P%3<Q!#4K%k!yD2!#4K&3;!y4+DQ30Q1jQ1U!sU$of=O5Q3:!#4A3G!s+$2f>f0f<f3O!vU%!#4D'37O1!yp;g014BQ!#O1&3!#E5$xQ1fO2!s1']!s1,gO2pB1!u\$1000S3Cg0153!sf,D!|/-]Q1x!|&$!s6&f!w~$^!s?$gO2g015T!s`,E!wp&!s}$Fg0164!sC%Q22g016[g017AO2Q2T!td'eO3S3G!#BQ'Q3E!sE%3E!sE$O2S3Hg017gg018C!t9,IeS3JQ3I!|d:fHQ!#K1%!#Jw$3KO3!|m<!sX%MQ!sK'!|w'!|q4`Q10f1O2!|x'g019kS3L!|}7g01:OS3M!}A9!}X@lQ2tQ3>!|q&O6g01;3S3NQ2gO1Q!t=9Q!t8]2v!t8+Q!t3Ag01;US3O!t8U3>g01<9S3PQ2l!#3B'!tjB3P!tj-7!tj+!uIGm!tC$KO2S3Q!sh'8O8O8!#4_@!#4M'f!#5Z+3g01<`S3R!{?%Q38Q!s2+!#PV02!|s$f2!#PV&3S!ss&3!yq$!}+/!s++127f0fQfCfFfOO!ta%:i2H2H5!ta$Hi2I2H!#3%$I!#4`10!#B^4J2H!#3}$J!#5l$!sXC!to&F!to$e!s:$<!s+$>!#4K$i2K6__sat!#4[$K!#5j;!sn%>!sn$!#>2%3K!wW$AQ39!#>0+!vL+!#3\$!#>/<4O2S3T!#>27L2N1!vY$L!#>8C3K!#5O$3K!w[&!#52+!s9%3!#6]$!s9,!tl/!#BR-j!#BR%U!#>P%!ys%VO2S3WQ1R!#>{23W!#>c6g!#>c%X!#>cSbQ3VO3S3Y!#>c<Y!#>cl3=!#>/0QO3S3Z!#>2c3@!#=o%!v[%[!#=m~!#=mUY!#=m&b!zQ1U!#=m'X!#=m/!#Wa$Q1U!sX$!#dp'Q3V!#=t-!{<&3VO2g01==S3\!#>N-Q3V!x{M!zh,VQ1kO3O1S3]!y$=]!y$P!#98V3ZQ2tQ3?!#98+!y3][Q3AO3!#6['!y1~!y1SO6O!u7%L!s+$!#C1&?f0f=f4f1O9!x[%!sJ%f0O1i2M1n!t7$12F01021112E1112M!sQ$FQ33Q3\!#O1$Q1r!#hD%2>!xz;Q3BQ3CQ3DQ3FQ3GQ3HQ!#A69!#CC+MQ1_fEO2Q1rO3O1!y><!sX2J!sX0YQ2Zp-0!wt-!y[6_!s<$!s+%`Q10f4O2f2g01?ES3^!yS$O4S3_f1Q2aO4!z1,!#@Zm!#HZ$ZO2S3`!#@ePQ!#@`8g01?cS3a!sB7f6O6!|$B`!#@N:!uTX!#71'`O3!uT$s!uT+!#@eD!},/i2N4__x!#?8$Ni2O4__p!#[b$O!xV3!#@L&16!}N-Q11f5Q12f4!#<A&!yS,Vf2!#]s+3f4!#]s%3bf5O!s@$3b!#a=%!~E/!#AF1!~Q/!s+$N!s+$Of0!#BK-NO2fN!#^L5fCfLO7!#3-,!#]R$!#ArC!sL$!#AlJ!|@2C!|@+!#Ay5!s+$!#Ao;S3cO6O6Q1FQ3!#[7$!~u$t!#]Y%1{Q2>Q!sJ&31g01@GQ1|p,2mmQ20Q1UO4O6Q2?Q3\!#^7-!s\,!#4`$f0O1!#4=>i2P2T!yJ%Pi2Q2T!y\%Qi2R2T3!s2$Ri2S2T2!s2$Si2T2T1!s2$T!#rV=Q2<Q!#u=%!t|$i!#wn3!#z-$!yI&Q2P!#z|/3d!yD%4S3eQ1{Q1iQ3e!#wG&!sr73d!#VM%f!#V:,4Q1mQ!#{H$3dQ1eO2!#PR%gQ1nO2S3h!ss33fO4S3iQ3!#{>+3j!#iE$O3!#t6%Q!#Es7e!v'P!uLB!$#D%Q3iO3!uW$W!s70!uW-3hQ!tobH!#F]%k!s]M3kQ!$&Y%4O2S3l!t<Q!uS'!w>-p,1XO4S3mO3O2Q!swML!sR<FQ1Gg01BJp,1p!#W^$!$-{'3nQ1xg01D0S3oQ1Vp,3cnt!#\u-pO1S3qQ1HO5Q1KO2Q1NO2g01DP!su$3nQ1NQ3qQ1x!uH$!#Ou'xf0O2Q2T!#lX%xg01FVS3rQ3qO1S3sO2S3t!#KS$!#Zo;G6!st,5O2S3uQ2Tf5Q3tO2S3vO2Q11Q!s;'!t4'G]S3wQ1xQ3pO2S3!|U+yg01H:Q3uQ3v!s[1Q10f0i2U1x!vT$U!yt$w!u9&!s9%S3zQ!v%%{O1S3|O2S3}!u~$Hc!sy$uQ22p-0Q3uO2Q1P!s1%Q3uO3eO3g01II!wx&2T!t=$!t8&!s4$Q10g01InQ2T!#6s$O1i2V1y!sJ$V!sP%f5f5!#y&$f5O2Q3tQ3}g01JL!xw'!s%/V!t1/!s1:V!t^'!#y~$1K2!tX+KUQ1V!tX&4O2i2W1m!s]$W!s+$M!vQ$x!#{`&xO2Q3sQ3|g01L9S3~g01L^S4!t_-3rQ3r!tW:4!tQ&Q3r!zx$!w7&Q3qQ3{Q3~Q10Q!sr+3o!sa/3rQ3zg01M=Q3pQ3p!so'pO2O<O<OBO<O6f4O4Q!xk$Mj!y+'g01NLQ11!#_i%3p!#=V'3!s4$3!yp%12Q3p!uW%!sD+1xO!#kL$3xQ10!#EO?!~t$>O2!#>S$!|k$!$3=&41Q1^f:!#a{%!uU%3o!#~e%!#Tf'!s>$f0Q3K!s1+16!s1,3Q1ZO1S42!s9,z!sD/29!sj-13Q18!s6/n!sA05!sr&3!sY2YQ1yO1S44!s>12:!sN2!t93YQ43O1S45!s>54O1!s;25!sv$S46!s>/v!s^35O1S47!tn55!sy&S48!t;56!t;4;!sK57!sK4YQ48!s;615!sx&S4!ug3<!sS8!t$$S4:!sC8!t0$S4!t_69O1S4!sx/2E!sI3!vO$=!sa5;!v|64<O1S4>!s>2>!sc5=O1S4?!t{8!s~$S4@!s[5>O1S4A!s>2?!tS5?!w+7@!t}7A!s;4!tE5!te&=!$55$S4B!u+8!t,$S4C!se;>!se'D!sH2A!ty5B!u67C!s;7D!s;1C!s1,xQ1xn0112M0002!#T'$W!s7R1!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7KS4EO2S4FO2O2Q42O2!#ZvJp,1X!#Q]$MQ1VQ!#<s$?Q!sp6!#[6%!#Ua30!#AW$NfQ2]g01OFS4Gg01P2S4H!sA%P[S4I!s1%QDS4JQ!s%$g01QcS4K!#3u&LO2S4Mg01RB!sR%RkS4N!t-$`!#HH%Q!sm$Q4KO2S4OO3O3Q4GQ!t5$Q4M!sD'JQ!s{$2S4PO3g01SLQ!tX'T8S4Q!s1&a!s-%U!#K&$[g01Uk!sf$!tB%!$+H'14!s9'xO2O4O3O2S4RQ4PO3!tI'Q!s+$RQ4O!s:1g01VL!st'YQ1B!ub$2S4S!sZ'!u$+!s%%LO!$Ep&4T!t0$!t23!s_+TQ!uw'!s6+T!#ON+g01W5!#I[$!#_z&O3!#_|1!#_[$!#`/36O2f5Q!#`&'f3!s2,!#`-E!#xP8!#^i98!#^iB!#`I$43O2Q3P!$,X&CO2!#^y5!t^P!#z0A!t;$p!#z'Hp!#`[;!t`t!#cN$y!uu+!vu;9O6!#b3hlQ2p!#b3%!s7%!$2@-lQ2nO3Q!$C=%q!s/'nQ3`!#Vj%!wv%!#3I%!#br-!#btN!s+$Ni2X4__x!#{@$Xi2Y4__x!sT%Y!s+$Oi2Z4__p!#M@$!#4V;Q11f6Q12f5!y^%2Q3S!#}B16O2f9!#LL'1M!#c4$!#Kv'f3!$/Z%^f5!#Kq$f6!|w&!u`%!#cF:!#cLBX!s+$Y!#cX$!s+$Zf0!$_+$!#V|&YQ1\!~}%Q17!#WU$!sD&4EfCfGp,1XfDfEp,3CNTO;!vr$!#oz{i2[2z!x+%[!s+$Ii2\3Hj!sE%\!s+$!#vL6!#9s25O2S4U!w#+!#]c,mO!w3,1Q3nO2S4V!#:4,e!sr,!sg7!$`a$Q2GO2Q!s^1i2]2Hj!u]$]i2^1!s1%^O7O6!#]-7g01Wa!#^z%!#\?7i2_3SZR!uX$_!s<$2i2`<CEIL_RANGE__!sB$`!sB$3o").
Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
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
Proof. ltac2:(KReplay.run1z (kr_t_ASlot_M5P ()) [] "#%T5p%1p%2p%3p%4p%5p'2g000Np,4CE__O1g002?!s4-1Y`g003jS10g00AMS11g01[bg01]Cg00S2S12p,3st3p,1gO2S13!s^$^eS14g01_GS15p,1bO2O3S16Q10Q!sj$`hS17g01aJS18!sY$boS19g00@8S1:Q18g00U5S1;Q1:g00UIS1<g00UbS1=Q18O4S1>g01cCS1?Q1:Q1<Q!s?+@g00?[S1A!sb%00S1B!tS$3S1Cg01c\S1D!u,%O1O6Q14Q18p,1rO2S1EO3S1F!tw+eBg01ff!sD$1g01hIO3S1GQ!v0$4ES1Hg00MDS1Ig00F=S1J!t\$!t>+KO2S1L!su%Q1Bg015TS1MQ1Kg004aS1Ng00FZS1OQ!s%'g005?S1PO1O1S1QO1S1R!s2%SO2S1TQ1!tR$U!s{$HQ1Ip,3idxO2S1V!s:'Sp,7stride!w\$W!tO+Q1M!sA,Q!sx%X!sx&Y!sd%g00E`S1Zp,1X!sm1[g01img01kU!v/%O1S1\O2S1]!t[+g00G?S1^!s`,!tm,_O2S1`g01m7S1a!vG%O2S1bg01mWS1c!tr$7Q1cO1Q19Q1bQ1cQ1;Q15g01o:!xW'Bg01oXS1dO4S1eg0201!xr-BQ1dg020RS1fO6S1gQ1cO4S1hQ1?Q15Q1eQ!s:+if1g0210S1j!y#2cf0O2S1kO3!tc$:Q!ye$Q1Bf!{1$lQ1CO3g01NLS1m!uq$ZQ!xk'f3O3S1nQ!xK$5dS1oQ!x6%pO1S1qO2S1rg00@VS1sp,1XQ1N!sG&tO2S1uO2!sw$sQ1[Q!s9%vQ1nO2O2pB1000!s+%i202ghpB1120i212b'!s2$1S1wO2S1!w8$yO2S1zO2S1{O2S1|O2S1}O2S1~O2S20O2S21O2!x'$6Q21!{=$22Ug01WaS22p,2mmO2S23!{w'24ES24Q12Q!sD-5g025hg01;3S26Q15O1Q!s-31I!s%2O9S27O3S28!z['7Q18!xg&:Q18Q1>Q1@!w>+p,1pO3S29Q1DQ22!wo%EO3S2:!z;+Q!}5-!sS$;O2S2<!{d/Q2;!{]$!{Z%2=!sb'Z!s?,\O2S2>!td-!zM'5!zM$hQ1ip,1pQ1j!tV'26!sK$O3S2?!s^$!zw%!{37hQ1if1!sb-1kO3S2@!y|'lQ29O3S2AQ!ym&rQ2;!y#&!tr%qO2S2B!y#6!xy%!xs&2C!tW$B!s%$!v@'2;f2O2g00cKS2Df2!sy'N!#4'&oQ!#3~%2EO1S2FO1S2GO2O2O2S2H!uH'a!s{%O2S2IO1S2J!uV$BQ2I!}c$BQ1dQ1fQ2IO4S2K!},$!s:1Lf3g027KS2Mg00<5S2NQ22Q29O!v2&4Q2Ig00E@S2O!t;%f2f1O4O2O3S2Pg028oS2Qf2g00YJS2R!vl%!|-221t!v+$2i231v!s1$3i241o!s1$4S2S!w<&!sf&Q2R!~d+3S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2!yF$]f!|R,Q1FQ20Q!s:%!s1$10Q1GQ1~!s:&!s1$10Q1LQ1}!s:&!s1$10Q1UQ1|!s:&!s1$10Q1VQ1{!s:&!s1$10Q1WQ1z!s:&!s1$10Q1YQ1y!s:&!s1$10Q1]Q1x!s:&!s1$10Q1`Q1w!s:&`Q1wg029K!{W'>!|o'Q!#;l,3S2^!sG'h!z|'Q!#64,3S2_!sG';!#6e'g02;LO4S2`g02<oS2a!w/&a!s_/bQ10Q2T!se':g02>SS2c!sR&c!sR,!sI%g00e3S2d!zH'BO2O1g02@:S2e!s[&e!s[52Aag02CDS2f!sK&f!sK/!u/0!t%$5!t%%4g02DfS2g!s\&g!s\,!|%'hO2S2iO2S2jO2S2k!#6R$2^Q2k!w,%!s1%10Q2_Q2j!s:&!s1$10Q2bQ2i!s:&!s1$!v,%2h!s:&TQ2hg02FJS2lQ23Q2\g02Fe!#C0%!t\%!#76&g008KS2mQ2`!w+-Q2`Q11Q2`f0!wB0i251gpB0125g00T[S2n!s_1O2Q!wz&f5O6p,4MSmmO6Q2lQ28Q2[Q2mQ24g00[MS2o!vc$5!tV$!#8k$3S2pg00[mS2qQ2pO1S2r!sV$2HcQ2pg02I7!w-$5!sa%O1Q1e!sf-6O2S2sQ27Q!#E?+!#9k%tn20010!s#$2!s-$!s'$Q24!u`$4f0Q27O3i261m!uX$6Q2sQ2oQ2pQ2rO2!s1+!sU%!s5,!sa&Q!t0=7O3f0!sT$n!s`$7O2i271e!t5$7f0O1!sn$n!v&'O2!ub&OS2u!t='t!sn%1f0O1O2i283HeqpB2128i291n!ss$9f0O1i2:1s!tZ$12:!tZ%12710129!sV$:Q25g02In!t;%1!we&:Q2ZQ2m!~/%!xw+1>Q!#<Z<!t>$!#<E$!y'%fb!~k'f=!s}&<Q2Y!uR$BQ1sQ1^g00]=S2vg00^^S2wp,2jnO1O2g00`ES2xO2S2yO2!tE$Bp,1NQ2yO3S2zeS2{Q2z!ss'ZQ1K!s+$SQ1_!|e%|!s]-XQ2|O3S2}eS2~Q2}!s]&!t?$sc!zh$!sQ&3szc!s>-3S30eS31Q30!sZ%g00adQ13O1S32!s],!#G<'32O3S33eS34Q33g01G6S35Q2T!sP%g02KnS36!#9+&O1S37Q!s6$!|D+1S38O3S39g01IIS3!#F9$B!#55$O1Q36!sr%O!#>3$:g02LL!s9%Q36f1!sI$!y0$!#EU%!y>$3g02Li!s1$2O3i2;1y!wm$;i2<1x!s1$<S3;!#:m'37!vC&37O2!tm-Q38!s?'8O2O<S3<f5O4S3=Q39g02MJS3>!uU/?!#B=%37O2S3@Q!sD$!uc/A!sG'8O2S3Bg02MmS3C!x@$SfaO3S3D!#C%&SO2S3E!s4'TO2S3F!#=H$S3GQ3C!#Kf23H!#LU&!#KR+Q!sg,XO2S3I!#>7-S3Jp,2S!#A7$!s`%2scO2S3KQ2D!s3$!#A%+2FO1!u:%LO2S3MO2S3NQ10Q3KQ3M!t3&2|O2S3Of!s<&p,1J!t'/jnO2S3P!t'%jnQ!sq%QO2S3R!sq$PQ3QQ!sf%!s1$!#Bu%Bg01NfS3Sg00dGS3Tg01SLS3Ug01P2S3V!sI%P[S3W!s1%QDS3XQ!s%$g01QcS3Y!u3%ZO1S3[O2S3\Q!s^$Q!sY$!sQ$YO1O2S3]!s9'YO2S3^O3S3_O3g01W5S3`!#DE$gS3aQ3T!z6$2d!s0$g00eSS3b!|G%f1S3c!#Lt$2S3df1Q!s5%3O2S3eO4S3fg00fOS3g!{E$g019kS3hg00gQS3i!s;&0h<S3jg00h[S3kQ3kg00i;S3lg00fmS3mQ!sQ&Q3jQ!sG$Q!sB$i[S3!}y&kLS3o!ve$IO2S3pg01<9S3qg00koS3r!sL%jiS3s!sL$O!#FY$2S3tQ!s9&o!s9+uO3S3vO4g00m\S3wO7Q26Q3kO1Q3h!tZ7Q!tq9Q!tl$Q!tg&!z|$xQ3qQ3tO4Q3wO7S3y!t$ap!su$!u6%PO2S3z!t$&!s},!sfDg00jFS3{!s7$zQ!s/&xQ3vO3O3!sv&O8O8O8g00n<!sv,lO2S3|g00n^f0f2Q2ng00oPS3}g0100S3~!#6N$!s6%Pf0f2O2Q3~O3dg011<!wv%f1O3O4S40i2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x1pB012@i2A4__x2!s4$Ai2B4__x!#:V$B!|p+!#3+&^f1f2O2!#M_%Sf!s0'I!s0,Q1Zf3!#9w&^f4f5!#Cd$!#M{3!#N%&@!s+$A!s+$Bf0!#X6$!#4l-KfVfbfnO6i2C7__arith!u@$Ci2D2H!u0%Di2E2H!uJ%E!#8&$!#?^,1!#?_$00i2F1a!sc$Fi2G2H0!sW$Gi2H1H!s1$H!sb=!s]'I7__sat17!s7$Ii2J!s7&8!s7$Ji2K5cstr!sW%Ki2L4cstr!s4$Li2M3PT!sA%Mi2N;heq_!#[%&B212Ni2O7!s;$zc!s7$Oi2P5heq_X!s5$Pi2Q!s5$N!s5$Q!w<'!#Ta%Q2O!#;k&CQ2|O4O3O2eQ2<eQ2lQ2=Q2Xg02N^!s4$>Q2WQ!#>|%~Q2}Q!#=u$34Q33Q3=Q39Q3?Q3@Q3AQ3BQ3DQ3GQ3HQ!#8h&!#812Z!#Y}$!#UU'41!#8:/!#7m-!sA%!#7m/Q3SQ3TQ3U!#6y0ZO2Q3_O3Q3`O2Q!#6W'S42!#6Z&Q3b!sP$!s+%ef2g01?ES43!|}$O4f1Q!s2+S44Q!#6S%!#3@X!~M+!#3C$QO2S45O3!#4M/!#4J`xQ3qQ45!#5A&46!#4BI!th+x!t]2O8O8Q3|Q4!z5%=!~t%!~k%!~c%!~[%!~S7Z!#4'$f1!~R+3O2S47!sC&2!x\$f3!#Y95!~64!~0,\p,1XfZfbO5!~#%!}y%!}sC!}7%!}h%!}cI!}X%!}M%!}D%!}<%!}5%!|~%!|s%!|j%!|a-Z!|a8p,1XO4O3S48!{N,eQ2>!|m%?Q2VQ2m!#U3$!#JK+h!#JK&!#^A8f0!#^;-!uP$5!#^h8!#D['6S49!sx+2n!s1'f0!#HW%!s@&49f0O3S4:!s8%Q4:!sD-f1!tC,i2R1E!wq$Rf1!#_\149Q1kO3Q!#N3$!u=+4Q1c!y,$!sk+fF!uD$1f!#J@$:!#\x$4!#_i%2BQ1uO2S4;!v~$vQ2;O2S4<O2Q1mQ4;Q4<g01<`S4=f0Q4;!#M4-Q2vg01L^S4>!#CH$D0S4?!#M:%Q1NQ1PO1Q!sC$f0!#El&!#_i$4@!s>0!#`%'4A!s>,t!sI3!sd,B!s~12E!t62o!sy/C!sC2R!s6/q!tn24BO1S4D!sI-2G!t%24CO1S4E!uQ5pO1S4F!s>44DO1!tn42FO1S4G!s>44EO1S4H!sk5!sV$I!tC5o!t-&S4J!s[5G!tH64HO1S4K!sS5I!sS4OQ4J!s;61o!t$&S4L!t,5KO1S4M!s[8!t0$S4N!sC8!t8$S4O!tR5LO1S4P!t85MO1S4Q!sV5NO1S4R!s>5O!v+7PO1S4S!s>5QO1S4T!sk5RO1S4U!u88!t-$S4V!s[5SO1S4W!t35TO1S4X!s>5U!wQ7V!u57W!s;7XO1S4Y!tr5!tu%RO!#O{$4Z!u<8!t5$S4[!se;S!se'\!tG5YO1S4]!u15Z!uF7[!s;7\!uF7]!t?%^!s>,IQ1In0112900020010126!s7R1!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7:S4_!s:4O2Q2xO2S4`!#cK/4`O3S4aeS4bQ4aQ!#br-!}9$Q4?!#b`%!}Y$PO1Q!t'6S4c!#c?14cO3S4deS4eQ4d!#LA&5Q2TQ39Q3<f=O4S4f!#LQ3!#_S&iO3S4g!#L^=4=!#LJ<=!#LJ&p-0Q1B!#K{&!#Kv7!#K`%f!s<+cQ1Bf1O2S4h!#L#-!#L50!#L2fs!tM$DO2S4i!#Yb&qO2S4jO3!#X,$m9S4k!sL$!sG+tO2S4l!#X,'!#Ka&g01?cS4!tD8f3O6!#KGBi2S4__p!#Tn$S!vU&!#KF%!td&nQ1sf0!tP$O2f2!#K03Sf0Q4=p,1XfDO3!#Jv$i2T2H!#Gx$T!#K&$!#J|GE!#K&$!#J|y4=eQ4=!#oM$Hf0O1Q4<Q!{e/!zq/!za5!zTl!zWSdf2!zM02!zMj!yy%!zS%4iQ3tO3Q4l!#Qz$4i!#SYJ!#aG+!zD:4O6S4o!#RjO!zG+!zJ%sQ1Z!y&%!zD$!#Rr,1O2f4!#R`?!z\,!#Rg+fDfj!#R`/!zb~!zbc!#wk/1000!s'$!sT$4O!#_i$R!s+$0!{8$!#PM0!#P0'!#Qa,!s;+!sc&n101124!t-%1250!so$!t/$R!t5%!$%f&f9!#vB%CQ2U!$2/%2@Q2Ag011[S4p!$&:/!#T&3!$2_,4!#wN$4Q1cf3O2!#wU'!$&q-f=O6!si>3Q!$:R52O2O3fFf4f3f0f1!#Ra'!$:;-4O3S4q!#52%rQ!$9e'vQ4q!#e8$!sY45O3S4s!sY$!sV0s!sT86O3S4t!t/&up,1X!sX&!#`4%!s>$vQ4!#6N$0Q1HQ4u!s~%!#aI;!$#F$!$<t,;O3S4wQ1C!#v`%BQ36Q4wO1S4xQ36Q1CO1S4yO3S4zQ!#wf>3;Q4wQ4x!#>:&xO2Q1CQ4y!s7'yO2O<f8O4S4{Q4z!#=b/>O4S4|!s3$>!tj,=O3S4}O1S4~!un$I!tj$}O1O2S50!#>50>!tx%51!sP&4yO2S52!#>N+lO3S53!#d->!wG4EO3S54!w/$!wD,4vQ54O2O2S55!#7Q;!sr5JO3S56!sr66!sr%7!#8&Kd!#?,rzQ4jO3S58Q3q!#7r&tQ!#>b72P^S59!t8U!t&%!#e5+4oO7!#7m[!#?/$1!#?/%!w2+f1!v|$f2!#cU1!#7m4!w@%!wa+NO3S5:!w^%Q5:fGO4!tV$!#7y~!#7y'i2U5cstr2!s5$Ui2V!s5$!#66$V!s+$!#8?/i2W3Hf!so%W!s+$!#8L5!#8D+!#3h&t!~s>!}E%!}5%4~Q!|h251Q52Q!|H@!{o>!{>71BQ!#li,4!#?bl3tQ45!#?b,!#xb5!t09!#kh,!{D:!#?y95O6S5;!|tHtQ!#He%!te,!#lGR!{r4!#@d/2!#@d&0O2Q47Q1mf5!|$&3!|$+!#lUB!|2/1ZQ5:!#4`,!$QA-!|8&fmO6!t|$!#A5~!#A50U!s+$!|$6!s+$!{yF!#A?>!#3S%4rQ48!#<[&Q48!#=H$!#=m$e!sJ,!$Jo&2B!sB'i2X3Hb'!ss$Xi2Y2Hf!tG$Y!s+$X!s+$!#zP$1Q2lQ2SQ2T!x8':Q2HQ2PQ2m!s2$!$3l+1:Q2Qf3f0!#BH%9Q4pQ!$JK-2KQ2Lf4Q2MQ!$Iw$1C!$Iw%2JQ11Q2Jf0!$J&$Q!$I}'4f3!$I}$!sy$4f0!su:!$AL%!sx'S5<g02QBf4g006I!$1t&!#U/$!#Th$!v2$!#Ts&^O2O2g02SJS5=f5O1!v\$1Q1Bf6Q!$Td%4AO2S5>O3!sB7@O2S5?!sB8!tD&O2S5@O3g00A3S5A!vm'0!$3`'!#If$Hf0p,3cnt!#<^$!#@R$Bf7Q1Z!#B0&2GO2S5CQ1^f0Q1^Q1S!uH'S5D!s]%EO3O2i2Z1j!vV$Z!$%O$!#NY$!sw'!uA$!#6k;|!#WX;!~}$!#6c%g0153S5F!$7k25GQ2q!#C/%1SQ1IO3O1S5H!#Y1&!sT,Z!u8%g00H:S5I!so2O2Q1X!xm%1000S5Jg0164S5K!sO0Q2ng016[g017AO2Q2D!$9q&eS5LO3S5MQ10Q3I!s@$!#~x$O2S5Ng017gS5Og018CS5P!u>4QeS5RQ5QQ5F!uu%O2S5SQ!u@'!$@R&^Q1SQ5I!sI'O2Q1T!u,/TQ5K!sC%Q!t^%U!t^$F!t^$T!t^+VQ5OQ5P!t8,WeS5XQ5W!#T/\!#T2H!#T802Q3dO4f2!s='h!#T?<S5Y!#Cb`s!~+$FO2S5Zg00lRS5[Q!#[S14AO2!#Cl3!t=:g01;US5\!#=9UiQ3qQ5Z!$%F&5]Q4o!t>-5;O8S5^!#D>Ni2[4__p!#5f$[!wT0!}<%1!#\Z$!uW%!~h%!#;i$f3O2f5!yU'_!#DT:!s+$[f0Q4=Q2DfRQ5CO2fRp,1XfJfO!#;<&i2\2H9!tT$\i2]2H8!s2$]!$3JD^2H7!sR$^i2_2H6!s2$_!s^CQ4=ei2`2H!#Vs$`i2a2H!#F+$!$5'$T!s+$D!s+$E!s+$G!s+$!#V?S!t^$R!#Dq$m!#51+!#70/7Q5@O3Q!#6r-!#6V'8Q!#6&$!#5}/!s`+8!sp28!sp>9!sp4!#6m-9!sp%!#RO=!#Ps'@O4!#6z2!#FU,Q5GQ5JQ5MQ5NQ!#4I%SQ5TQ5UQ5VQ!#34{!~Fb5ZQ!~66@!~67!|qQ!|iD!t2$Q!|QLT!|Q%T!|Q&Q!#Dg/\!|EI!|?%!|9M!s0$`!s+$!|,~!|,'9!{'>:!{'5!s^+:!s^>;!s^2!{a/;!s^%!{aGB!{a5!#?]'nO!{k~!{k~!{kC!#DM,`!{s~!{s$!t:+!{xOV!{x%V!{x&S!{x~!{x~!{x6!{08<!{03!sL8=!sL0!{T&!sI1?!sI&Q!#IY-!#l8$f1!#IY+!sT&@Q1ZQ!#IJ$1Q!#I<$O3!s~&!sc'!ss$Hf3!sc4C!sc,4!sc,!}#GJ!}#>v!}#~!}#1!w#'!s%'3SQ3Tg01OFS5aQ!$Xf&RB!s-&kS5!$WE%G\!{6&!$XM,XQ3[O1O1S5cO2S5dO3Q3]O3Q!sp'!sQ,5c!},%eQ3\O3!$IF'g01T8S5f!s1&a!s-%UJ!tk$Qg01U!}w$!tR$!|`,Q1P!s9'IO2!$L=$S5g!tJ%!tG%!sy$Q5gQ3^!s:3eQ5e!s:1g01VLQ!#;k%S5h!sP'd!sx$O3!s6'!s?/^O3!s$,Q3`!#@]%!$[&3!#Iq=5!#~V%4O2O4!#w9+ef5!#Ix/5!#JV:!sc$5!sc$!sX0!#66e!#]7%!#we'oQ1B!#Rj%iO3S5jQ3rQ!#Jq'1oQ2E!y1%!s<%x!$#o&BO2S5k!vE&!#__H!#JmV5`Q3qQ5k!t1'!sSAkQ3q!#AL&^O2!#_`'!thZ5]!vpCg02UMS5lQ5j!t;L!#{BD7O6!$\7$!#afNi2b4__x4!s4$bi2c4__x5!s4$c!#:v%!#3&4!#5P$!$Z_$Zf2!xw$!#5W$1^!#{p%!#5^%!#[B/!$[F%f2!#[:%!sD%!$[D$Q2Df5Q1Zf4Q!%%<&Q47f9!#bi1!#buBb!s+$c!#<:$f0Q4=fOf^!#}$$3szc!#}-,JfYf[f}O:!v9$!#<@~!#<@~B012Ri2d2H!#\\$d!t^?!$Rr'Z!sL712<!sL+!#d3>!sF-1!sF[Q2qQ!#`{$O1!v=%HO2!#|r$2JQ5<!#bi23f2!#bi%,6FRESH3f5f4f!#<WH;!#<W=gO!#x>?0Q1Hp,1Xf@!za%@Q1vO!#|9$!#w|9!sX+E!sX%E!sX-P!$]`/!$]2-f!#7JB!#5\V3z!$j-05m!sVBtQ5l!#x@+5i!$ho+!$]Df3u!#H/3!#6?9!tvH!#r4/zQ3u!#r4%O!#pGX!#54,0Q1Hf0!$W]$Df1!$9V$!#4D,!sH&2f3!sH%3!#pn%2f4O!#pn$O2!$^&NfI!yG$Ffh!$^%~!$^%\f0O5i2e2H!$h:$e!$zM&f6O!#]&$ei2f2Ho!s2$!#o3$!#Hk$!#mO&1O4!s$3i2g2_!$jl$gi2h2P!#rv$h!u8+!#3A$1!#4m1Hi2i2P!wy%i!sREj2P!v8%j!sREk2P!$4K$k!sR?!#`$$l3NO!t#%li2m2SK!s2$m!t3En4SPAN!s4$n!sTEo4SMO!xu%o!sTEp3S1!wV%p!sSEq3ID!#sr$q!sSEr3B!t$&r!sSEs2B!s2%s!sREt5Skind!s5$t!sUEu4Sre!%5Z$u!sTEv4Sme!%3V$v!xAEw<CEIL_RANGE__!s<$wo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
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

(* [comment removed for export] *)
Lemma nt_slot_ok (req : Z) : 0 <= req -> req + 4 <= 16 * szc -> slot_ok stF mm p r 0 req.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros RQ FIT. pose proof szc_range as SZR.
  destruct slot_geom as (Smem & Sreg & Skind & B0 & B16 & IDX & S16 & SMOD & SPAN & SK & NOG).
  destruct nt_tail_hyps as (TMS & TREC & TREG & TP0 & TP16 & TPEND & TGN & TNOG & TOLD & TTK).
  pose proof ntF_stride as STF.
  pose proof (mask_upto_range' (cnt - 1) ltac:(lia)) as [C1 C2].
  destruct (smg_proj nt_stT sc cnt (cnt - 1) mm p) as (PF1 & PF2 & PF3 & PF4 & _). fold stF in PF1, PF2, PF3, PF4.
  destruct ntT_proj as (PR & PG & PA & PT & _).
  constructor; rewrite ?STF.
  - rewrite ntF_rec_mt. reflexivity.
  - rewrite PF1, PR. exact Sreg.
  - exact Skind.
  - exact TP0.
  - exact TP16.
  - rewrite ntF_rec_mt. cbn [m_last_idx sm_rec]. lia.
  - rewrite ntF_rec_mt. cbn [m_last_idx sm_rec]. lia.
  - rewrite ntF_rec_mt. cbn [m_last_idx sm_rec snd]. replace (cnt - 1 + 1) with cnt by lia. unfold p, X. cbn [snd]. unfold X in SPAN. nia.
  - lia.
  - rewrite Z.mul_comm. apply Z_mod_mult.
  - lia.
  - exact RQ.
  - exact FIT.
  - intros b' gh Hb' Hf. destruct (smg_groups_inv nt_stT sc cnt (cnt - 1) mm p b' gh Hb') as [[-> _]|[NE Hb3]].
    + left. unfold p. cbn [snd]. lia.
    + rewrite PG in Hb3. unfold p in Hf |- *. cbn [fst snd] in Hf |- *. destruct (NOG b' gh Hb3 Hf); [left; lia| right]. pose proof (Z.mul_le_mono_nonneg_l 1 cnt (16 * szc) ltac:(lia) ltac:(lia)) as MM__. lia.
  - unfold p at 1 2. cbn [fst snd]. replace (X + 16 + 16 * szc * 0 - 4) with (X + 12) by lia.
    rewrite ntF_cell_read_other by lia. replace (X + 12) with (X + 12 + 0 * (16 * szc)) by lia. apply ntT_cell_read_zero. lia.
  - intros off O0 OF. rewrite Z.mul_0_r, Z.add_0_l. rewrite Z.mul_comm, Z_div_mult by lia. lia.
  - unfold p at 2. cbn [fst snd]. replace (X + 16 + 16 * szc * 0) with (snd p + 16) by (unfold p; cbn; lia). change (fst b) with (fst p).
    apply (smg_slot0 nt_stT sc cnt (cnt - 1) 0 mm p SC CNT TREC). rewrite <- ntF_rec_mt, STF. lia.
  - apply (proj1 (smg_meta_slot nt_stT sc cnt (cnt - 1) mm p mm)). exact TMS.
  - rewrite ntF_rec_mt. cbn [m_avail sm_rec]. lia.
  - rewrite ntF_rec_mt. cbn [m_freed sm_rec]. lia.
  - rewrite ntF_rec_mt. cbn [m_freeable sm_rec]. lia.
  - rewrite ntF_rec_mt. cbn [m_maplen sm_rec]. lia.
  - rewrite ntF_rec_mt. cbn [m_sizeclass sm_rec]. lia.
  - (* [comment removed for export] *) intros AZ__. exfalso. unfold az_meta in AZ__. rewrite ?STF in AZ__. rewrite ntF_rec_mt in AZ__.
    cbn [m_sizeclass sm_rec] in AZ__. fold szc in AZ__. lia.
Qed.

(* [comment removed for export] *)
Lemma ntF_span_cells o : X + 16 <= o < X + 16 + 16 * szc - 4 ->
  (r_cells (get_shadow stF (fst b))) !! o = (r_cells (get_shadow st3 (fst b))) !! o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Ho. pose proof szc_range. rewrite ntF_cells. apply ntT_cells_other.
  intros [E|[E|[E|(j & Hj & E)]]]; try lia. assert (j = 0 \/ 1 <= j) as [->|J1] by lia; nia.
Qed.

Lemma ntF_span_hav o : X + 16 <= o -> (r_hav (get_shadow stF (fst b))) !! (o / 16) = (r_hav (get_shadow st3 (fst b))) !! (o / 16).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros Ho. apply ntF_hav. pose proof X_mod16. Z.div_mod_to_equations. lia. Qed.

(* [comment removed for export] *)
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

(* [comment removed for export] *)
Lemma ntF_unknown off h : 0 <= off ->
  cell_read (get_shadow stF (fst b)) off = Unknown h ->
  grp_hdr_cov stF (fst b) off
  \/ (cell_read (get_shadow st3 (fst b)) off = Unknown h /\ ~ (X - 3 <= off < X) /\ ~ (exists j, 0 <= j <= cnt /\ off = X + 12 + j * (16 * szc))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Ho Hc. pose proof szc_range as SZR.
  destruct (Z_lt_le_dec off X) as [L|GE]; [| destruct (Z_lt_le_dec off (X + 12)) as [L2|GE2]].
  2:{ left. change (fst b) with (fst p). apply smg_grp_hdr_cov; [exact SC|]. unfold p. cbn [snd]. lia. }
  all: right; rewrite ntF_cell_read_other in Hc by lia.
  - destruct (Z_lt_le_dec off (X - 3)) as [L3|GE3].
    + rewrite ntT_cell_read_other in Hc. 2:{ intros [E|[E|[E|(j & Hj & E)]]]; first [lia | nia]. }
      split; [exact Hc|]. split; [lia|]. intros (j & Hj & E). nia.
    + exfalso. destruct (ntT_cell_read_hdr (X - off) ltac:(lia)) as [v Hv]. replace (X - (X - off)) with off in Hv by lia. rewrite Hv in Hc. discriminate.
  - destruct (Z.eq_dec ((off - X - 12) mod (16 * szc)) 0) as [M0|M1];
      [destruct (Z_lt_le_dec cnt ((off - X - 12) / (16 * szc))) as [QB|QS]|].
    + rewrite ntT_cell_read_other in Hc. 2:{ intros [E|[E|[E|(j & Hj & E)]]]; try lia.
        assert (j = (off - X - 12) / (16 * szc)) by (subst off; replace (X + 12 + j * (16 * szc) - X - 12) with (j * (16 * szc)) by lia; rewrite Z_div_mult by lia; reflexivity). lia. }
      split; [exact Hc|]. split; [lia|]. intros (j & Hj & E).
      assert (j = (off - X - 12) / (16 * szc)) by (subst off; replace (X + 12 + j * (16 * szc) - X - 12) with (j * (16 * szc)) by lia; rewrite Z_div_mult by lia; reflexivity). lia.
    + exfalso. pose proof (Z.div_mod (off - X - 12) (16 * szc) ltac:(lia)) as DM. rewrite M0, Z.add_0_r in DM.
      pose proof (Z.div_pos (off - X - 12) (16 * szc) ltac:(lia) ltac:(lia)) as QP.
      pose proof (ntT_cell_read_zero ((off - X - 12) / (16 * szc)) ltac:(lia)) as Hz.
      replace (X + 12 + (off - X - 12) / (16 * szc) * (16 * szc)) with off in Hz by lia. rewrite Hz in Hc. discriminate.
    + rewrite ntT_cell_read_other in Hc. 2:{ intros [E|[E|[E|(j & Hj & E)]]]; try lia.
        apply M1. subst off. replace (X + 12 + j * (16 * szc) - X - 12) with (j * (16 * szc)) by lia. apply Z_mod_mult. }
      split; [exact Hc|]. split; [lia|]. intros (j & Hj & E).
      apply M1. subst off. replace (X + 12 + j * (16 * szc) - X - 12) with (j * (16 * szc)) by lia. apply Z_mod_mult.
Qed.

Lemma ntF_shadow_other q : q <> fst b -> get_shadow stF q = get_shadow st3 q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NE. unfold stF. rewrite (smg_shadow_other nt_stT sc cnt (cnt - 1) mm p q) by exact NE. apply ntT_shadow_other. exact NE.
Qed.
End NEST.
End WithCeiling0.
