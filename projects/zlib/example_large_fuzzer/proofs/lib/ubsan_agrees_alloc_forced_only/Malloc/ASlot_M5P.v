(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocRep F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocHINV MallocKit_A.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocKit_AB.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import Malloc_fp MallocKit_A2 F_malloc_big.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocKit_A3 ASlot_W9 ASlot_W13 ASlot_W14 ASlot_M4P.
Import ListNotations.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ASlot_M5P () := KReplay.lz_vm "#$SYI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t?~lWin;!t?-C56Stdlib6ZArith6BinInt1Z2leK!v4?1!s`<3add!sa@2!sD=8positive!sKI3!tS=mulC;!vex9ASlot_M5P<WithCeiling04NEST9szc_range!yi,4Init5Logic3and00!uPG1!u3~!u3=lot_geom!u382eq!{ru4Spec!tj&4optr!t/~c5m_mem!t0~c<get_meta_recK!vd19Datatypes6option01!vl~c4aptrI!tQC0I!tQ~6reg!t3$C35stdpp4base6lookup!#6r=N00I!sX'gma!s'%00C4!s:%7n!sV%1N6eq_dec!t,'9countable;N_!s2+C!sq/;gmap_!tP%C!v;;3fst!wa~c9s_!v8%s!wD~c5rkind!}i~!xP$_kindK!u=~!u=&3!wt=snd!#8V;6modulo!uz~c;round_up_pg!#4l~5r_len!~0<4prod!~-~loc4ghdr!~+,9decid!|}$prod_!}C&!}\3Z!}\<>!s]$!}_4!}}-Z!sD-!uO~8s_groups!#;?8or00!#?P<subI!#C7x9!s,%_fp7slot_ok00!#>V~!#>V9<nt_tail_hyp!#Erz!ua&Rep9meta_slot!ua~!ua;6nt_stT!|S~c4meta00K!t1~!t1%1!#?fC2!#It=!#;G~c7r_cells!t2~c:get_shadowK!#62@!#L9,N!u}+Nat1N!u}~lloc6s_tick!{N~!{N;:ntF_stride!wJ~!wJ&!t5x!u[24P@mask_upto!#N?$'K!#L3:!#HE~c4UNIT!vr~c:size_clas!|M~oc2IBC4!{}&9micromega;ZifyClasses7rew_iff!#3K;4of_N!skB5mkrelC!wq77iff_sym!t-34Znat3N2Z7inj!tO7!sG+9is_nonneg!tT69SatDivModCZ_mod!sP&!s,&!#39<list01I!sw5:ZM!uX,!tW$!wY$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t[F4!wH<8B!uJ&C!z9@CZ!sT$Checker_sou!w}?bool!#]#-!sF81!t@A=!t@0C!zm<4find!#S]~9!#8P'!#H{<pow!#:$~t_M4P8smg_proj!t8~ot_W148st_model!#Zd~6!#A{$!#VG~oc8s!#C2%!y7~c9hdr_havoc!#]#0insert!s:'8fin_maps:map_!sB14gmapBgmap_partial_alter!#ID~!#S|$!#k6<4land!#Kx~4area!xm~loc7s_area!#J/~c:s_next_rid!t5~c:s_reserve!w[~oc8brkstate!w_~loc5c_brk!t0~c3ctx!t-~c>c_mmap!#\7$e!#mv~c@c_free!#lo$head!#O@~!#O@98ntT_proj!#Wj~4mctx!z7~loc5s_!y/~l!#3z$slots!#7br!wk'!s,%!#`K-1!#LV78eq_ind_r!#@#~t_M4P6sm_rec!#Vn~!#Vn>rec_m!#YG~c:m_last_idx!#;u;>pow_po!#P$&!#fp74True!#fr=:pow!sf9!#Gb+:comparison!sp>7!sL%e!#LdE3!#KnH5!sMI!#KRE3!zm86!zm%!uH=div_mod!sc83not!#Hk<div!sC<=mod!w}$boundK!w<G2K!xJ=!#[Js3Lib9LiaTuning9zify_done!#VGA2K!#Mr?!#VG/!xoE5Psatz06!sOK4!xs>3Pol!#gj-!$1?5!t_L5!sOK3!t_C2!sGC!tbL!#T[<3nat!sEC1!w~N2!taK7!s{N!tO7!#[^+3!sD@!#Y~F7!~~E5!sIE7!yV>N02!#6{75False!#\;7!vT8!#WE+!#a6'div:!#`c$mul!#3w<8mul_comm!#<h~t_M4P>smg!#yY%_inv!#hi8or!#qj3!s@,!#qb<Dmul_le_mono!#cK&!#Ug~c7cellval!#D/~oc9cell_rea!$,4~!uB,!$;w~!$;w:BntT_!u]+_zero!tT~!tT;CntF!tT-oth!#`T,!|a2div!|aA2gt!}nD3Op206!#?#<add_0_l!sG=mul_0_!$:;<3nat!#BR=6to_nat!~S~!~S%9smg_slot0!#AB75proj1!tT~!tT%=smg_!$&2+!|Z~7m_avail!t2~c7m_free!#Z`~c:!t2%!$3;~lloc8m_maplen!t3~c;m_sizeclass!#>4E6C!#Rk~c_fp7az!zL$!{y89False_ind".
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
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  destruct slot_geom as (Smem & Sreg & Skind & B0 & B16 & IDX & S16 & SMOD & SPAN & SK & NOG).
  destruct ntT_proj as (PR & PG & PA & PT & _).
  split. { eapply meta_slot_same_areas; [| exact MSmm]. rewrite PA. reflexivity. }
  split. { rewrite ntT_rec. destruct (decide (mm = mm)); [reflexivity| congruence]. }
  split. { rewrite PR. exact Sreg. }
  split. { unfold p, X. cbn. lia. }
  split. { exact X_mod16. }
  split. { unfold p. cbn [snd]. lia. }
  split. { rewrite PG. destruct ((s_groups st3) !! p) as [gh|] eqn:E; [|reflexivity]. exfalso.
           destruct (NOG p gh E eq_refl); unfold p in *; cbn in *; lia. }
  split. { intros b' gh Hb' Hf. rewrite PG in Hb'. unfold p in Hf |- *. cbn in Hf |- *. destruct (NOG b' gh Hb' Hf); lia. }
  split. { intros o v t Ho Hc. rewrite PT. unfold p in Ho, Hc. cbn [fst snd] in Ho, Hc.
           rewrite ntT_cells_other in Hc. 2:{ pose proof szc_range. intros [E|[E|[E|(j & Hj & E)]]]; nia. }
           eapply FRESH3; [| exact Hc]. lia. }
  exact PT.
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
Proof. ltac2:(KReplay.run1z (kr_t_ASlot_M5P ()) [] "#+Clp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000Np,4CE__O1g002?!s4/3jS11g004FS12f1O2S13Q!s8%dS14f2g005AS15g005_S16Q16g006DS17O1O1S18O1S19O2g006iS1:Q15Q!sM$Q!sA%;O1S1<O1S1=p,3szcO2S1>!sV$7Fg009CS1?Q11!s^$7O1!sK,@Q1!s4&Q!tN$9^S1AQ!s%E!tg&BO1S1CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO2S1N!tn$:CQ1?g00<@S1Og00<ZS1Pg00>;S1Qg00?]S1Rp,3st3p,1gO2S1S!vt$AFS1Tg00AhS1Up,1bO2O3S1VQ1?Q!sp$CIS1Wg00CkS1X!sY$EPS1Yg00EdS1ZQ1Xg00FBS1[Q1Zg00FVS1\g00FoS1]Q1XO4S1^g00GMS1_Q1ZQ1\Q!s?+`g00GfS1a!s?$0!tN$3S1bg00HCS1c!u$%O1O6Q1TQ1Xp,1rO2S1dO3S1e!tr+Iig00KM!sD$1g00M0O3S1fQ!wt&2g00NTS1g!t41hO2S1i!sk%Q!z=$O1S1jQ1hQ1=O2S1kQ1!v'$l!so+p,3idxO2S1m!s:'=p,7stride!vt$n!sv+Q1j!sA,!sx&o!sx&p!sd'4p,1X!sh1qg00OQg00Q9!uG%O1S!ul%s!tV+Q1:!s[,!tc,tO2S1ug00R[S1v!ud%O2S1wg00S;S1x!th$WQ1xO1Q1YQ1wQ1xQ1[Q1Ug00T^!we'0g00U<S1yO4S1zg00UU!x$-0Q1yg00V6S1{O6S1|Q1xO4S1}Q1_Q1UQ1zQ!s:+~f1g00VTS20!x:2xf0O2S21O3!tc$ZQ!xs'f2O3S22Q1bO3g00X9S23!vJ%Q!x0'f3O3S24!}>$A!}s%25O1S26O2S27g00XSS28p,1XQ19O2S29O2Q11Q28Q1q!s9&:Q24O2O2pB1000!s+%i202ghpB1120i212b'!s2$1S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2!wq$VQ2Dg00Y0S2E!uu$Fp,2mmp,1pp,1rQ12f6O6f0!sP%!sY$eQ2CQ!sT<:!sT%!sK$1?Q1fQ2B!sT=>!sT%!sK$1?Q1iQ2A!sT=B!sT%!sK$1?Q1lQ2@!sT=F!sT%!sK$1?Q1mQ2?!sT=J!sT%!sK$1?Q1nQ2>!sT=N!sT%!sK$1?Q1pQ2=!sT=R!sT%!sK$1?Q1sQ2<!sT=V!sT%!sK$1?Q1uQ2;!sT=Z!sT%uQ2;g00Z[!#6c$\[S2Fg00^FS2G!sZ$O2S2H!~X%g00`@S2IQ1RQ!sD+g00acg00cFS2JQ1UO1Q!s-312!s%2O9O3S2K!#3V&WQ1X!}l&ZQ1XQ1^Q1`Q!#68,pO3S2LQ1cQ2G!|t%dO3S2M!#3;,g!sS1NO2S2O!#4_-Q2N!#4X$2P!#4X$2Q!#4X'!sB,RQ1rO2S2S!tj-!#3X&UQ1xQ1}Q1~p,1pQ20!t\'2J!sK$O3S2T!s^$!#4&$!#4>6}Q1~f1!sb/!#3++22Q2LO3S2UQ!~u%27Q2N!~<%!tr%!~c%V!~<6!~6%!~0'W!tT$0!s%$Z!u\&2Nf2!wt$chS2Xf2!um'!#>f'!#=J'2YO1S2ZO1S2[O2O2O2!uB'v!sx%O2S2\!uM&0Q2\Q1[!#69$Q1{Q2\O4Q1_!s71f3g00dDg00ehS2]Q2GQ2LO2!#60&2\g00gOS2^!t/%f2f1O4O2O3g00gof2g00hKS2_!vT%!#5-121t!uo$2i231v!s1$3i241o!s1$4S2`!w#'!sf%Q2_!#7W'3S2aO2S2bO2S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2i!#5P$2HQ2i!|e=_!|e$!sK%1?Q2KQ2h!sT=c!sT%!sK$1?Q2MQ2g!sT=g!sT%!sK$1?Q2OQ2f!sT=k!sT%!sK$1?Q2QQ2e!sT=o!sT%!sK$1?Q2SQ2d!sT=s!sT%!sK$1?Q2TQ2c!sT=w!sT%!sK$1?Q2WQ2b!sT={!sT%!sK$1?Q2`Q2a!sT<p+01@!sW%`Q2ag00in!#A&'klS2jQ!#DK%F!#4|'kO1S2lQ1>!yu$mS!#HX%Q28p,3cnt!#G&&O2S2mg00oES2n!{P$8Q1:g00o_S2og011@S2pp,2jnO1O2g01!yD%q!|?&0p,1NQ2qO3S2reS2sQ2rQ!sp%14Q1h!s+$=Q1tO2O2S2t!s]-XQ2tO3S2ueS2vQ2u!s]&!t<$scO1!sQ,3szc!s>-3S2weS2xQ2w!sZ'jQ1SO1S2y!s[,!#CA'2yO3S2zeS2{Q2zg014FS2|Q2a!vb'14mS2}!|H'O1S2~Q!s6$!|P+1S30O3S31g015KS32!#7/$!}%%O1Q2}!sr%O1!s?$Zg016!sD%0Q2}f1!sI$f0O!#5^'f1f0O3g016M!s1$2O3i251ypB0125i261x!s1$6S33!~1,~!ue'~O2!tm-Q30!s?&30O2O<S34f5O4S35Q!u$$6nS36!uU-37!#9G%2~O2S38Q!sD$!uc/9!sG&30O2S3:g017QS3;!#H%$fvO3!#:0&=O2S3<!s4'kO2S3=!#4a$S3>Q3;!#Gh23!#HW'!#GY+Q!sg,oO2S3@!#5P-S3AQ3;!#:Z$fOO3!sS,2PO2S3B!sM'Cp,2SC!#;s'!yB%2S3DQ2X!s3$!#8T+2ZO1!u^%EO2S3FO2S3GQ1?Q3DQ3F!si+Q2mO2S3HQ11Q2m!se$DO1S3I!{1$3Jf0!sW%p,1J!tF/jnO2S3K!tF%jnQ!t4%LO2S3M!t4$KQ3LQ!sf%!s1$!zB$8BS3Ng018bS3OO1g019NS3PQ!s3'nS3QQ10f1O2S3Rg01:LS3S!z2$g01:jS3Tg01;NS3U!s;'<9S3Vg01<XS3WQ3Wg01=8S3Xg01=XS3YQ!sQ&Q3VQ!sG$Q!sB$><S3Z!sB;`S3[!u#%?KS3\!{k$!#3P'3]g01?nS3^g01@US3!#;h$7O2S3`O4g01A8S3aO7S3bQ!t29Q!t,$Q3`Q3^Q!t-,6Q1<O1S3cO1S3dO2S3eO4Q!sq%fO7Q2JQ3WO1Q!uK9!t:B!t4%!xC$gQ!u2$AXS3h!tV']O3S3i!t=+j!stBi!u0,!yA$!s^%O7O8g01B;!sa,XO2S3kg01B]f0f2Q2ng01COS3lg01CoS3m!#4{$!s6$DOf0f2O2Q3mO3dg01E;!u+%f1O3O4S3ni274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1pB012:!sr$!#Xj-f!~X$oQ11f0Q!w8%p!#M+%!|&%8f1!xh/qO2S3rQ11Q3q!un%!#@O+12:f0!#9m$p,3CNTO2i2;7__arith!t]$;i2<2H2!t[$<i2=2H!tg%=!#5t$n20010!s#$12!s/&i2>1a!sc$>i2?2H0!sW$?i2@1H!s1$@!sb=!s]'A7__sat17!s7$Ai2B!s7&8!s7$Bi2C!s7&9!s7$Ci2D5cstr!sh%Di2E4cstr!s4$Ei2F4TTK!sB%Fi2G;heq_!#U<&B212Gi2H7!s;$zc!s7$Hi2I5heq_X!s5$Ii2J!s5$N!s5$JO3!w8$!w_/g01EZQ2mO1S3sO2S3tQ2XQ3sg01G@S3u!|='!#Fe$3v!x'&w!#4c$x!wh$uQ3v!#54%yQ!sl%z!xK%3xQ3z!#?o?!#PG$!sN$g01G]!#??'Gp,2sc!#?D%2m!sb+O7Q!#K,%^Q1cg01IG!sS>6S3{O1!#Lt'3S3|!se'[!#Wj'g01K1O4g01LVS3}Q!sY$3}g01N;!#K}$GO2!sd%~!sd'}Q20!sO$g01Oa!#LW'g01P5!s40Q!#XR0O4p,1pg01Q1Q1TQ1U!#Oy'1RTQ2m!{S&S40!#L_'7O3S41!u,-!sv&g01S2O4S42g01TUS43!u0%43!uc'44!s\'ZQ2_!sD%!#=N&3!sA+g01V9S45!sd&5!sF13P!#L2&0O2O1S46g01W`S47!sV&7!sV0g01YGg01ZnS48g01\PS49!sP$S4:O1Q48Q49!#>x%!tR,0g01^0S4;Q!sK%;!sK1OQ1Pg01_[S4<!sH&<!sH/!#N0$!vV%=O2S4>O2S4?O2S4@!zG&|Q4@!zG@K!zG%!sN$1?Q3~Q4?!sW@O!sW%!sN$1?Q41Q4>!sW@S!sW$!sN%1?Q44Q4=!sW@W!sW%4Q4=g01aH!{_/!#CI$!#dA,3S4A!z[0!#Cj$0!sG/!#[>$OQ42!y;'Q43!sG/CQ1?Q2a!yL,!x|&Q45!sM,!sk'6!xj'Q47!sD3g01cDg01dgS4D!sK&D!sK/!{00!yx$U!#b|$4EO4S4Fg01fIS4G!sb&G!sb,!xW'HO2S4IO2S4JO2S4K!xW%4AQ4K!vt@\!vt%!sN$1?Q4BQ4J!sW@`!sW%!sN$1?Q4CQ4I!sW@d!sW%!sN$!vn%4H!sW@h!#NL$aQ4Hg01gm!sP=kg01iXS4LQ2Ig01j6!#5O0!#D`$!#5R'4MQ2I!|M%Q1Qf0O!#3z'1pO2S4NO3i2K1mpB012KQ2nQ1PQ4NO2Q2kg01k^S4OO6Q4L!z20^!sx$!#\o82Lf0!#\Z%i2L1g!t$$LS4P!sk+!x7'Q4Pp+01_!s~'f=O6!sE'FO1fNO6p+01[fmfiQ!uf$Q!uE&!#]V'!xu$Q!s4%g01m\S4Rf0O1!#>l$!uI%!#PO$!#Ov$!#OH${Q2zQ35Q31Q!#Nu$31Q34f]O4S4S!s3$7Q38Q39Q3:Q!#Kk&!ty$O3S4TQ3>g01oCS4U!#;='4VQ2XQ12Q3vO2S4WQ3H!s7'y!#@G&S4X!s/'Y!u7&!sT%Zg01okS4[g020GS4\!s}%f1O3pB!#@$$M2Ha!uG$MS4]Q4ZQ4[!si'yO2S4^!#AR,MS4_Q!tj%3dO2S4`Q4W!sT'dO2!tg'w!tg,a!s/'b!t&&!tR%3d!tR,!tL'c!tL1wO2S4d!tL1eQ3?Q!#M}-{O3S4fQ!#Mi&!#M214QQ3!~%$g!#Lo/!#LJ-!sA%KQ3Lf=Q2ng020kS4hg021Q!vf'O2Q4WeS4iO1S4jQ4af@Q!s3%kQ4Xp-0Q10Q3NQ3OO1Q!#Lv%Q3RQ!#Lb%Q3T!#HS8!#Iw9bg0222S4l!sE7f3O6S4mO7S4n!#Ji`gQ3^Q3g!#JK&4oQ3jO7O8Q3kQ3n!#Hi$!#H]$!#HT$!#HL$i2N4__p!#Fq$N!ur&1?Q3of1O2S4p!w>'r!#G|0!s+$Nf0!#z\$cnt!yX&q!#H;/3S4r!#H3&O!#FM$22!s7$Oi2P!s7&!#F3$P!#HO$!#HIB!sR$>!#H>$!#H9H!s+$A!s+$B!s+$C!t>%i2Q!tO&1!s7$Q!tf'R!s=&3!s7$R!s+$D!s+$E!s+$Fi2S3PT!t,%S!s+$G!s+$H!s+$I!s+$!#8M$!#3w%Q4RQ4MO1S4sO2O2eQ2kQ!#6+&!#4Z'2XQ!#4A$!vh$!#4BG!#4244TQ3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ!|{+!|n:2XQ2m!x4&t!|n=t!#V:'!|I$Q!|Bx4mQ!#Sb0!#RU@g022VS4uQ!#TI'!{]C!{U2f1Q3p!#5F$3q!wF&!{R8!$'F,cntO2S4v!{W1!t3$;!ya%!s+$!{>~!{>9!s+$Q!tP-!{$6!s+$!zy=2XQ4s!u}$!zi010Q1>!s+$!#p?$RQ1:f0Q14Q4RQ2kO!#TD,!#o<$rO2i2T1z!uG$T!#=00!si,!s{$4!{c'!si5!{q~!{q:1!#fz%cnt!tt$m!#Vm,4wO3S4x!|/=x!|/7!|+C!#]#@g023=S4yg023dS4z!#[3&]O3!{V&!{TAQ!#gV%0!wt%28f!#^y,!w8-3!#Y$0O!#5o$!{4~!{4~!{4,4xg024GS4{!xD-0!z@2f0!z-1T!z-<!#D7-6O4S4|!#DM2^O4S4}!#DM>`O3S4~!z^E!#AN'|O3S50Q3Cg024cS51!#|A'52g025DS5!#M?$0Q1=!#|n$54O1S55!s<&2NQ14!ua$=g025]S56!si'O!#iG$!xl$000S57g026:S58!sH%Q2nQ4hg026a!#DA'1=O2eS59O3S5:!{c$BQ2XQ2P!sx&S5;g027GS5<g027cS5=!u$,>eS5?Q5>Q51!#kk25@Q!u%'!sA/!u0&Q56!sW4AO!#l'$!u5,BQ58!sM0Q!tv%C!tv$@!u8$o!tv+DQ5<Q5=!s~4EeS5FQ5EQ51!$7='5G!tl+!#sf&!te&!sI,HO!#nL$!t^,IQ58!sF%!tW&J!tW$=!tW$k!tW+K!tW%!sp,LeS5MQ5L!#4N5!$4A$4Q2t!sR$!{%%!#:2'5N!{0&S5O!#4V;!sA%KQ3Lf:Q4[Q4ZfGf0f1!{f&>S5PQ4ZQ4d!~r$>S5QfH!#GL$5RQ4af=!s[&L!s[1S!s[$^!s['TfM!s[&U!#>e$!#<a&!s%Eg029KS5VQ3Og029kS5Wg02:WS5X!sD%;@S5Y!s1&iS5Z!s1%<J!#7P&5[g02<hS5!$9M$2=Q!s-%>:S5!$9B$6Q1BO1g02>[S5^Q10Q!sl$!#5r-7!s9'2O2O4S5_O3O2S5`Q!tT$Q!tO$Q!t8$?<S5a!t0%?eS5bQ!s%:g02@DS5cO1O1S5dO1S5eO1S5fO1S5gO1S5hO1S5!vS$jO1S5kO2S5lO3!t;+Q!t6$Q5hO2S5mO3S5nO3O3O3!tc'\!s+$`!sN'eO2S5o!sg0!sH2dO2S5p!sk%O3Q5W!uU2!sW'l!s>4!sf%bQ5kO1S5qO2S5r!ty6iO2!t+,!ts/l!sH'fO2S5s!ts6lQ5o!sb'g02@cS5t!sj/g02AOS5uQ1!#qf'A!s%[L!#wD$!s$ES5v!yz%w!tu'!v6;bQ5qO1S5x!sV%yO3S5z!sU1!zK+7O1Q!zF&[!z9$[O4O3S5{!sv'xO2S5|!vb,!wV2!sN+jO2S5}O3Q!y0'O3Q5r!wD5!u42y!tf?_O3S5~Q!tM/!sM%~Q!t9%!s:%mQ5pO3S60!tE>!|L+z!u?-!{&;!vw2|!y90}!s[@yQ!tU%!sE1r!tb$!s:1!yT%=O2S61!x'-c!#AM$!sL1!$78'!s%$!xw$!s$'2!sb'cO2S6!{Y+O!z},B8S6!#bu%!#D?&O3!#DA&g02BdS64Q10Q!s+/!#|m$8O2f4g02CBS65Q10O1O4f2!sO0!s>&f9!sY&=O2O4f6!s>'O4O4f1Q!t/5!s^'=!s^&<!s^$5!s^,f3!tY0:O2f7!s2&;O2O4O4O4!#ORC!s=8g02C`S66!#|'[!w{$7Q4y!#XK+O6S68!#PKI`Q4yQ4z!#3O$DDS69!v/$7Q!$#$%6Q1AQ2Y!xM%O3!s=0!#uC+6:O1S6;O2S6<!#Hc'O!tR-!v1OQ!u3L!tZ+!#;8$6=!uC+Q!u>3AQ2ZO1S6>!u</AQ6:!s`%?!u+O!#Tc9!#]w8?O6!u<HCO2Q4ug02DgS6@!xO,3vO2S6Ag02EJS6BQ3!$6F$6C!$$m'!t~D!tL?!vL%!#Mj%`!v['7!v^'=!vI,!w''D!~'%S6EQ6=O3Q3^!sJ&2YO2S6F!#NQ&!td_6?!{70!sra7Q3^Q6=!#aP&6G!sua<!tim!zi0!zo28O2S6H!zj+6:O2S6IO3S6JQ67!w>%!sZ%!sW&BO2S6K!s4';O2O3S6L!v`h!|f$!srM!#f=V]!uF$I!t1'!|[:@O6!#^UJ!{?/6E!vQ%6J!vV&!zc'O8!s$5!#gWBU4__x!#Ig$Ui2V4__x3!s4$Vi2W4__x4!s4$Wi2X4__x5!s4$Xi2Y4__x6!s4$Yi2Z4__x7!s4$Zi2[4__x8!s4$[i2\4__x!t>%\i2]5__x1!#mm$]i2^!s5$!#i#$^i2_!s5$!t]%_i2`!s5$!t^%`!s+$Ni2a4__p!sI%a!#KJOQ54g02EhS6M!#O4%6N!#Y@%1!#Oe'f=O2S6Of9!#O[+Q!sM+3Q14Q6Of;!sC-1?f?Q2Xf<Q!$/B$!#O6'!sT%1=Q1:f4f5!#>e$f4O2f8!$DK&f!#U4$!sY$=f6O2S6P!s@&>!s@,!th%!tk$:O2f;O2!#P6&f=f>O!$PA&0f9Q1:f>f?O2!#||%!$6D+=O2fG!tk-Q14f:!tn,;f<!#`2&!#Q8%6O!t%%f?!$RZ3!s+S!#eK&U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$!#Q4$_!s+$`!s+$N!s+$af0Q4qQ3tQ5HQ5AQ3sQ1oQ1kQ!$JD'Q2oQ1r!#fP'szc!$ch$!#Ut-hfCfFf}p+01mp+021p+025p+02=p,4FITNp,3STR!#g8%!#\t$!#_&-Qi2b2z!$93$b!s+$!#]|$!#^0$bi2c3H!{F&ci2d3H!{b&d!$8cDe2H!|E%ei2f2H!|_%f!s^CQ5Oei2g2H!~M%gi2h2H6!s2$hi2i2H5!s2$ii2j2H4!s2$ji2k2H!#id$k!s+$<!s+$=!s+$?!s+$@!s+$!#`bx!zS,!$\G%Q2^!$LG&bQ2tO4O3!zW%!#X['e!#a$+!s:-4wf0O!ub%@!#hc6s!#h_5!#j3+2lfW!#j:5=f0!#a}C!#i,v1!}R$>O2S6Q!#[?;!sA%!#qx5!#5m/5VQ3OQ5WQ62Q!#Sv&g02FEQ10!s:$!#MT-oQ62O3!s'$!#Mo2oQ5p!s:,!s4%!sL$!#Lt$!#Lr4!#K-/2O2S6Rf1!s5&3O2S6SO4S6T!#K3C!#AHED!#AH'U!#=iZb!#=?:5O6S6V!#>j~!#CW,W!tT;6O6S6XO7S6Y!#>sH!v8&!#Bi'`O3S6Z!#>k/!#vWEU!s+$V!#<m$!#<e9!|5$!xN$[!#9o11O2S6\f4O2!s?2!xm$]f6!#:3%=!#;$%!s=$^!#9j9!#9@6!#8\/1N!$t}/!#8G++01gp+02C!#7o%!u]%!#x%~!#x%~!#x%'!#4`5!#iF$jf!#SS$Q12O!#Av$TS6_!sP':!v4%!sH%6_g02Fn!s9/1>g02GNS6`Q!%$Q+!#5x82XQ28!#t3%9O2p+01lO2!$IQ%3IO2S6a!#6=~!#6=$!$4f&IO2!$4c,I!#oH'!tR%1000S6b!#C?%!$4`/I!$4`2!$4]/!se,!z'$M!$&N88Q28!v4$9O2S6cp+02>O!sc%!#7f;!s^%!sS%C!sS-KQ3Lf;Q4iO1Q6bQ4kQ4afC!#kD$6d!#kD8!#84%!#d~/Q61Q5oO3S6e!s='pQ62O3S6f!#7^%!#7\;!#7b-4O2S6gf2!#\3,1Q6S!#[nE!#4OEH!#NI`6!#6`B!$Zb-MO2S6h!#Vlh!$6d$!#7a'!#8l}D!#PXA7O6S6i!$02Kh!s+,6Z!v8'!zt$jO3!#XV$4uQ!#ZV$6AQ6BQ1DO1!#\C,!#93WW!#99?!#9<&3O2S6kQ1?f5Q11f1!wy$!#8s%2f3!#9>35O2S6lf8!~J%!};&:Q1=!zr%m!uO$f5O!}|2!#KmN!#9Y0@!#9Y3+02J!#9^+jp+02Fp+02H!#9c%:!v5$;i2l!$9C%!#HE$l!#8J,B!#9t~!#9tMli2m!ts&!#JF$m!s+$!#:3Tp+01i!$3-4p+01l!wY%!#G|'p+01h!#:j7!$}qE!$Im&!$}t%S6nQ!$}i/8!#I{'f4!#xF$2S6o!tP$O!%1A'4Q6o!#@1$9O2!$~/A!#:i%!tV%!t<$g02H0!$\mCf3f2f1O:!tj$!$S+$Uf3p!%%y$6p!s7$xf2Q40O!{K&53Q6pO1!uw3!%%P+f3!%$j,!%4z$2O2!$RG$!t504!t5'q!t5&3!t52q!t5@4!t543!t5%Q!%5h45O3S6rQ26O2!wC/!x@$!wB$sO2S6t!#3u%u!wJ0tQ1>!wK&S6vQ6rO2O2f0!u>,5!u>'w!u>&4!u>-!sI%6!sI'!yO%xf5!sI$!tx67O3S6y!tx%!tW'6vQ6y!y:%zf!#B'$Uf8!sy'{!z\$Up,1p!v>$!zW<0!zW1!vR%!uL$|O!%9]31O3Q2L!s>&xf;!t~/27!ti/!zW/i2n2Hf!zQ$ni2o3H!%8q%o!z^$1!tk=!u4$!tm68O2S6}!tm+2L!%/F$6~!tf&:!tf$g02I`S7!~+$2V!tk$S71!tn'NO2!$6$>!sr&0Q2}Q2LO1S72Q72O3S73Q!$zi>33Q2LQ72!$yS%72O2S74!s:&74O<f5O4Q73!$6v/CO4!$712k!s9%36!tL$!#Cb%72O2!$7A;nO3!$7>Lp+01KO3!#T|;4!%#R$!|$,!s8&1=O2S75Q!|%$76!{f%77O2S78!#Dg;!sA%!$?@61!$?C4!#CV%Rf1!#CF+S79!$?XH!#p\'!#>f$26O!wy$:Q3^!#?&%!#q+167O3S7;!#lx26=O3S7<Q3gO3O3S7=Q6jO3S7>!#@j&!#?4EQ!#>h+4f!tZ%S7?!vm+!#Lc%S7@!#da+1O2S7A!#8I&7B!v}&C!|W$!#>2'f!%'d%p,1XO2S7!#;7$!#P-~!#P-Ui2p5cstr!$Bh$!$vM$!#=05i2q3Hf!t+%q!s+$!#_[=!#_X5!uz$4S7EO3S7F!zo1Q7F!w%&G!zn&H!vo&IO2eQ71eO3i2r2_!$uQ$r!s+$n!s+$of9f0f7f6O8!v781!v7/!sF$0O1!#:?&w!#:??5!#:?34!#:?%!se&x!se@6!se45O2O3Q6zf0!se${!se@9!se-6}O3Q4{!$jh-1}!sb>;!$c|$!tC$:O!#TZ&L!#98+3O1fDO6!si>:!$kr-6Q6|O3p+01Jf;f:f0f8O4!#;C5;O3S7J!|O&KQ!%K^':Q7J!#>}'!sY1<O3S7L!x}&!sV-L!sT8!~K$M!t/&NQ77!#>$-76!#>$,7OQ7M!#>$&1Q7N!t+%70!sy3>O3S7P!tO%!#5u$Q!sW$OQ7PO2S7R!#9r>!#<c1BO3S7SQ1b!#;7%0Q2}Q7SO1S7TQ2}Q1bO1S7UO3S7V!#::B7SQ7T!#::&TO2Q1bQ7U!s7'UO2S7WO<f?O4S7XQ7V!#:2/EO4S7Y!#:H2mO4S7Z!#:K%!u'+!}G$[O1S7\!#:[%2}Q7[O1O2S7]!#:c06!u9&^!#;,&!tV$_!#:|-21O3S7`!#;#PNO3S7a!#;&<!wu,RO3!wr,!#:f;!s[2W!s[3!#;$9!#;'6!#gm`!#:o-6!#::$!#U-3!sfK!#}D/=!#}D%!#;T1DO3!#;Q%!t:/!#S[NQ!#S@-7?!%/1%!#LG'14f1!#7c0f!#x,,^!#;X%!sW&!#Rd:!#;^-!wl,]O3fOO!#Q|$!#;j4k!#;p$!#;jG=!#;p$!#;jns5cstr!$h#$s!s+$!#;p;!s+$!#;i;!#73%!#9~%!#5C$MO2g02J:Q7QQ7Rg02JT!$a<0Q1>!#45;!~\%!~L%!~<%7\Q!}o27^Q7_Q!}LG!}<>2!#s>$7b!#Dm<b!$f8=1!#b01!#s>/!#b6+62O3S7c!s='s!$Hi%!#rkB!$?K02Q6gO4S7d!#b-%S7e!}}C!#r?E!$3mEF!},$Q3^Q!#oy'S7f!#aFf!$0]&S7g!suC!#r$J!t$&Z!#_gh!xT26!#i]$4f4!#XN$7AO2S7h!y`%f5O2S7i!#_[14O2S7jf7O2S7k!z1&6m!#_EZf0Q4qp+02Y!#qt;29p+02Vp+02W!#_<%!%:h$!#4,~!#4,U!s+$!#3|_!#3D~!#3DD4v!$iB<v!$rKo!${$-b!$qXO4pQ6\!yn4NQ!$yT&!s+$!y$~!y$~!y$8O5!|p$!#_&$!$\{'5!#YcA!#Fo1CO3S7l!#Fo2lO1S7mQ!#Fg$n!#FgClQ7m!#FV&m!#Fg'7WO<f@O4Q7n!#FC/F!#Yx4n!#Yx'!tg+FO3S7o!#Z,'2}Q7o!uW$!{>5!#F:-2!#Z8RO!#Z8<7O!#@i+SO3!#F+@!sS/X!sS'!#<7B!#<@2!#<:'m!s/'!$V$$gO2S7p!$0/,!s/%!$X0'p!$0g'!#<X'!#<VBgf2!#wj%6O2!$UH,!s:%5O2S7qf3!s5&7!$Tm$!#w{`9Q10Q7<Q3]!$Hf-7<Q6HO3S7r!#v,J!#tqD!#\a+I!#Gm%!#v+0!t0_!#z:%!$HR&S7s!#?\e7r!$Kt16FQ6KO3S7t!u&hIQ4yQ!srM!#z/\!#}I&S7u!#z2:9!$KdL!x</7=Q7<!x<7!$K\L!#A/9X!s+$Y!s+$Z!#9H/!s%61Q1:Q7A!$ll-:Q7Af3!#s>/f1f5!#MZ%f3O2Q6P!#R/&:Q6m!$4K$!$H9%8f!#NX%OQ10f8Q1:f9!#[9$!#B:18O2f<!#X|-!#Nz$6!$r;+:Q1=!#BZ$v!#O+&7v!tU'8!$H>K!$G~N!#C&$!$GB/!#C22!#5m+^O3!#PD+fOfPp+02:!$G66!#<6$!#=HJ1!#=HM1!#=H~!#=HBi2t4MM__!s4$t!#PV-!tn-211000!s'$!sN$!#`5&7KQ7I!#^l/H!#^l+!#`,%e!sR,!#r~,!sB&i2u3Hb!$H]$u!tI$ui2v2NE!s2$v!#eMF!tu?!sL$!#fQ%!s+$!s^%1!$9D8g02KBS7wg02LhS7xQ2]!#t%$Q2LO2S7y!#}9/0!#kn'z!#W?%g02NNS7{Q12O1!$:%&!%1u~!%1u7!#qs'[O2S7|Q77O3S7}!#Se<}!#qTM!#q?Z[!#q?$~Q4yQ!#pTW!uP&f!sr%S80Q7C!%1m&!~x%Q!#oo~!#oo\!s+$!$,jN7}Q4{Q10Q7|!up&7wQ!zK/1bO2S8!to$Q!z'34L!sT+Q2G!sQ&2Q7|O2Q7w!ss%f0!s],i2w1c!sb$w!zg<!%2F$!%264!%1~F50!zg@!uZ$:!#[K&O2S83Q7|O3S84!zn<!sA%!znx7~!$eo&gQ7<O3O3!zn$~!zn]Q80!uW&7AO2O2Q80!zt~!zt~!ztC84!zt&83!zt082!zf7g02P4Q12!%9bG7!#NZ4_!#NZ%!$%A9a!#N/Nf}O3S85!%T%=11!&E]$cn!&&0$86!z[=6!#Vw{!$tj9o!#_tF3`!#G&&87!%JBQ!%Rg'13!#kA5!#Wp=!z~~!z~uO2Q7|!$_7,7xQ81Q7|O2g02R:Q7|!#5u~!#5u25!#H6%p,1X!tS$S88Q2XQ7|!s4$O2O1S89!zC=9!zCY!%$Z:!%Qa<!#sk?~Q4u!#6;+O7O6!%QQR2XQ80Q8!%Ex$!$o0&!z</f0Q88!$/-$!sp$!zD~!zD~!zD-O6Q77!$fW-!#><4!#\{%Q7EO3O2!#HN$!#6]'e!sX,7y!#H>$!sB-!#Ft6!#PN$2f0O2S8:!#Oy&4Q7A!$8c$!#Ni%2!$K:$56!#P@$f3Q12!#OI%!$^L$8!$qb+!%3-0!s%83cO!%9W:8<!#O|0i2x3of!$>=$!&6_$TQ10Q!tz5m!#K>&1>O2!u['2Q!$ZW$!u/$f0Q6^!tu'!t6%!#Al&10Q8;!sR+!$\@&!sJ,S8=!$\@'!#z:%S8>Q!s<'f!t6&f0!s~/!#:|F8O4S8?!#;#2`O4S8@!#;&>bO3S8A!#;,M~O3S8B!%^@9fC!u-$!#3Y;2XfH!sH+!#3`5!#WC5!#au1!#aa'!$Z<-7c!#aTF!#vo$!#w1/3Q7q!#a4c!$%1/ZQ6K!#Zi-!$%3'F!$&;5!#x;[!$Zt9i!#^jAF!ta$!$ZipK!#_``!$l&<8!#_3M`Q4u!#P2%8<!&6w+!#^{f!$Ys=!$6m'!%%?&0!%$<$!#3E$6^O2Q!$Z5$7Q11f5!$Z507O2Q1?Q6lf:O2Q2Xf5Q!#4a2!#]YW!$Yp2!$Y`,!#]T1fNfL!$Yt8!$zj$!#Jj~!#Jj~!#Jj&56Q8>Q1=O2g02TAf2Q1=!#6J;!#6:$!#6&4!#5rF!#5e8g02Ta!%\<%2S8C!#BF<C!#Q@7!$7S3!#4b$!#Q?H67g02U=!%9],!{h:!tL$!s1$!#A'~!#A'~!#A'&3O6Q8;Q6`!#?1%O!#?J$2Q8;!xp$UdQ8;!$Cv$sg02VEQ1>O1O6i2y2OF!u5$yi2z2O!#`k$!%k;$x!$s7:WQ4EO1S8D!$V&%4EQ4F!&jd/4EO4S8E!$JE+2LQ7zO4!&0/&!$VH'4!sJ%UQ10p,2mmQ12O4O2S8F!#a3~!#a3@75Q14!s+$!#kC%g02VfS8G!%%=$WE!&T?%!#l1&Q!s@$f0Q3v!s1+15!%C|'!sF,19!sF/6:!sA/5Q2Y!s611B!s62;!s6-26!sq0!sA0[!s\0C!sl26Q25O1S8H!s>46;O1S8I!s>16>!uW/I!sY28HO1S8J!sq41A!st$O1S8K!t65>!v415Q1!ye$L!t'3J!sN46Q8K!s;61A!s{&S8M!sC2F!sS7!t$%S8N!sC8!t0$S8O!tJ5MO1S8P!s>2G!sN5NO1S8Q!s>5O!u24AQ8PO1S8R!s>2!wd58QO1S8S!u$8!s~$S8T!s[5RO1S8U!s>2I!tS5S!w17T!t}7U!s;4!xm6!te%Q!#KU&V!u+8!t,$S8W!se;R!se'X!sH2!yi58V!u67W!s;7X!s;1M!s1,2Q12i2{1nn0112{0002!#p>$K!s7R1!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7KS8YO!&A-$O2O3S8Z!#D-<Z!#nHu7;Q4yQ7=!#n2Z7@Q7B!#mz0f0Q8Y!#^dU1!#D_M1!#J>~!#J>1!u_&GQ76!#^0%10Q2R!s5$S8[eQ8[!#nK%2R!v7&!#Cu1!#Cd0f0!#Cc2!#CH+g02We!${7:!&J$-p,2S!%;x%fvQ4{Q2IQ2k!&:>%12Q2j!&G\$!s}$K!%8f21!$~b,!#h8~!#h82!&$c%>O2S8\!{O=\f!$SHL!$>-'oQ!%66>!$RZf!$QzD!$QMo4u!$QM}7hQ7iQ7k!%<t&!$PpdH!%Cf<hp+02E!#V=$!$Pp@!%Ck~!%CkwXO6Q4MQ4OO6O<Q76!#jk0!~f@Q7H!~g7e!s_E6t!s_9!#Q:$g02YPQ2HQ2FQ3{!&bj%S8]!x<%Q8]Q2H!s2%g02Yk!%0,C!sh%8fyO4Q!&Tc6g02[ZS8^!#3w$Q2XQ!s2%!%_\%!#40%!#QQY!#3`,!#3x-!#QQ@!&n@+Q3!%VW,S8_!tn&_!tj&S8`!#44<`!#44/X!%Cp$Q1!&Q%o!#c6F!%q87!sw:!&t$D!sw1!#3XBQ1!&Pt%!#n'$!%dv&?Q3rQ!&HS%!xS&!#30+f0Q3sfo!#uz~!#uz~!#uz0!yc,8^!&P&$8!&<L%8a!ur&!&P58!|+-]>S8b!|+-b!|+~!|+T3sO2S8c!ti&c!|#+d!|#=d!|#W!&Xy\!&|T'`O3S8!&PH&!saA8e!|H3!{MG!v6'f0!#z>$f!v4&f!{L,!{F'!&HB~!&HB~!&HB1!{D,b!{D&g!uj&g!{DK^bS8h!{D-!s2$!&`N%!{Da!#buW!&gp'!$Pl'2X!s3'!td&S8i!{C=i!#k'X!{E]]!{7H3]!{7$A!{7D!u8$!s1$!zZ~!zZ~!zZ7h!zZ&j!yy&j!x7&!zZD`IS8k!zZ-!s2$!%^@%!#]z%IO1S8lO1S8mO2S8n!zu|!%^F$8m!%^F-!s4$!#HP$8nO2S8o!#<7$S8p!#C4%!%^I-8m!%^I?8n!#<v/M!#s|&!$>j>8oO2S8q!{u=q!{u/8p!#8:%6d!{{^!$>BE!%X118l!%X1-!{a>q!{a0!%Tt-!{g~!{gP!tb%!%TiT!{s,k!{s&r!{:&r!xg$!&h|;3!{v/anS8s!{v-!s2$Q3E!#C\&!#X&$!s=&8L!''S,!&a,'2O3!zp'!|h&!s$%!#89~!#89823!s5&!to$!'B_$!u&2s!t~0r!#8K$tO2S8uO2S8!$w8<8!$w8:!#SQ/!{g4!$m4-Rf3!%ei0!s=%S!s=/!$2pa!$-N-3EO2S8w!|3&S8x!#W0B8!$0YC!$k^E!~@97uQ!%w:-g02cVS8y!siO87Q8xO7Q6X!#XK[!$0`9!#L7$EO2Q1!&1U&!%uY%7jf6O2!|A/!s@$2Xf4!|2&!$g%A!#Xu6!$06+8uQ4q!#Xs42scf8f9p+01g!#XlW!#df~!#df^!vf-Q8s!#4d%z!#4$%z!#3|4z!}t%8t!#4|3!#cA&g02d:Q2kO1S8{Q!#I&+!$cj&!#jf&S8|f0!x$%!'Vl$4Q8|f!%<A+O2!$EN-f1!$EM-S8}!x>-4!s2'012TQ8{g02ec!tH,6t!t6,6!'$@$!se1!#g?&l!s+$!z-$3EQ8s!u;&~O2S9!zQ&1:Q1=Q2pQ8~O1O2S9!'-r+Tf0Q1>fXO6Q23Q!sW$Q1>Q!sH%!#f{0!t1,!#85+1>!t'-!s>%1!#7[-f0!#]Y&!sf-z!sb6z!s^'!$55|Q52Q57Q5:Q5;Q!&hL%@Q5BQ5CQ5DQ!&fi%GQ5IQ5JQ5KQ!&eQ96M!#8&;!sA%K!&e$'5PQ5QQ!&d\,5SQ5TQ!&d8:!#8C?!%<%+!$~g04!#8Y,4!&U=8S!s?1!#8g`_!|`$HO2S92Q4uQ!#8g'!#8dCy!t<U8wQ3^Q92!#L7G!$F$+IO3S93Q4uQ93O!$DYJ!&M'E!#_R;6X!t--6iO!%v&x2Xf3!#9V$!|['!#9<%Q6^Q6^!|M$6kQ1?Q6]f7O2f9!#9HQ!%uP26MQ4q!#f:&!$B^6<fYp+027!%uJ0!#8&,!#86$!&@r5!u[$!$k7$d!#G[Ge!s+$!&@XD6Me!s0$!'Qj$!&BB$i!s+$j!s+$!&@:~!&@:9i2|4AZ!$yP%|!s+%!#5x%|!#jx%O!xd%ri2}2PT!s2$}!ua+1!ua5012@i2~2PA!s2$~!sRD302PGpB0130!sRE12PR!sR$1!sR?!wa+ri323PF4!sY$2!t,E33PF3!sS$3!sS'1!sS<43PF!vJ$34!t$E53PF1!sS$5!u0Ci362C!t#%6i372C!s^%7!ywB@i383ST!x`$38i393TTK!s`$9i3:4TOLD!s4$:!uP+0!t{;;4TNO!wZ%;!u~E<3TG!y;$3<!u~E=5TPEN!tX%=!sUE>4TP16!sT$>!sTE?3TP!s3$3?!sSE@4TRE!u[%@!sTEA4TREC!sT$A!sTEB3TMS!sS$B!x\EC3!w3'Ci3D2S!w{%D!t4EE4SPA!w@%E!sTEF4SMO!w?%F!sTEG3S!w>&G!sSEH3IDX!sS$H!sSEI3B!t$&I!sSEJ2B!x?%J!sREK5Skind!sU$K!sUEL4Sreg!sT$L!sTEM4Smem!sT$M!xAEN3SZR!}?$Ni3O3FIT!s`$Oi3P2RQ!s2$Pi3Q<CEIL_RANGE!#7&$3Qi3R3req!sI$Ro").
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
