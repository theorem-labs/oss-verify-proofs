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
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A3 ASlot_W9 ASlot_W14.
Import ListNotations.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ASlot_M4P () := KReplay.lz_vm "#$B~I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t?~lWin;!t?-!up,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!vO?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!tS=add!sC=mul!was4Spec!wf&:size_class!w]82eq!zKu!tO/5r_len!v`G1!to9or00C:!torUnpW!to&9!s,%Rep9meta_slot!t>~!t>-@!wb,_rangeC!uw78eq_ind_r!wl~c;round_up_pg!zj<6modulo!{2=opp!sC<>pow_pos_nonneg!xZ84True!#3'=:pow!sf&K!{3;!y\39Datatypes:comparison!t2>7!sL%eK!sm;4list01I4!sg&9micromega:ZM!s1';!s|%!wl$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr05!sIE6!sIE2!sIE!u,E3Op201K!v<A1!v{<8B!um&C!yl@CZ!sT$Checker_sou!wX?bool00K!sFA1!t@A=!t@0C!zH<4find!#4m76!#4m$!w'E3!t++!}I&4Zdiv:Z_mod_mu!#=|=4lan!#<P<4ones!sD<9land_ones!};@!xpJ3I!#7J}4meta00C;!#::}ASlot_M4P<WithCeiling06sm_rec!#@6~:get_stride!#9V<eqb!sC=sub!#7ZA!~H7!#7Z:2!x_D5Psatz!#3h7!sO84!{i>3Pol!#3E-!#F$53!t6K2!u|<3nat!sEC1!vBN1!|A@!u#7!#:828!t[<6option!#7DF4C<!{x~!{x92SM9sm!zo'!{~~<get_meta!}7$!u_~!u_Arec_m!#7$<8eqb_spec!#:+;7reflect!#:/3!#P+,!z:O!ytG5!sJF3!#8#H!#?QE7!}u>N!#3VL5!sOK7!#3VB2!sGC3!#=G73not!vWF7!#I875False!#D67!u;81I!#N$~!#N$$_fp7slot_ok!#<+~!#<+;@mask_upto!#OL$'!#36~9!t;+!}c<=sub_le_mono_r!sM=pow!sM,K!wn~!wn61!vB~c4opt!#ST~c5m_mem!#:zC!u[~oc4aptrI35stdpp4gma!s'%!#QC-!#4U50C4!sX%7n!sB%1N6eq_decC!sq&9countable;N_!s2+!#Fv~6region!#]=~oc9s_!t5%sI!w}C0!v%'4base6lookupC!w0/;gmap_!s?&!#BM;fst!#7#75proj1!vp~c6shadow!vp~loc8s_!t5%!w}~c9hdr_havo!z^,decid!z^$prod_!z|&!{=3Z!{=<>!s]$!s5+!{^6Z!{^~!{^-4ghdr!wj~!wj%groups!{91insert!s:'8fin_maps:map_!sB1!{U$B!{U$partial_alterK!v6~!v6%!|/~oc4area!wA~loc7s_areas!t2~c6s_tick!#mv~:s_next_ri!#\x=prod!vl~!tU%reserved!y-~c8brkstate!#pB~oc5c_br!w}~oc3ctx!t-~c>c_mmap!#6#$e!#BK~c@c_free!#S'$head!#S+~!#S+<7sm_proj!#>-<sndK!|1A!#D?~c:m_last_idx!v@~!v@>?!#Y#'_mod16!tT~!tT>=sm!#;:%_rid!#sM8o!#9U~loc7cellval!#FQ~oc9cell_read!ym~!#f7%hadowK!vQ~!vQ+!$+7<3ltb!tQ~!tQ,2!zx~!zx><sm_!xA,!u|<div!#pX:div!#pX@2gt!#^NH6!#aA<mul_comm!#|P<add_0_l!sG=mul_0!$%#~oc7s_slots!x9~!x9>8sm!tM$0!y`~!y`B!$-j+!w+~7m_avail!t2~c7m_free!#5;~c:!t2%abl!#l[~c8m_maplen!t3~c;m_sizeclass!#ffE6C!#a0~!#a0+az!zQ$!$#&;sym!$$YA2!#3W;6ltb_ge!#hcJ!#mrF1".
Open Scope Z_scope.

(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* [comment removed for export] *)
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma pos_iter_slots' (m p : aptr) (stride : Z) : forall n tb,
  0 < stride ->
  let F := fun acc : Z * gmap aptr (aptr * Z) => let (i, t) := acc in (i + 1, <[aadd p (UNIT + stride * i) := (m, i)]> t) in
  fst (Pos.iter F (0, tb) n) = Z.pos n
  /\ (snd (Pos.iter F (0, tb) n)) !! (aadd p UNIT) = Some (m, 0)
  /\ (forall q, (snd (Pos.iter F (0, tb) n)) !! q <> None -> tb !! q <> None \/ exists i, 0 <= i < Z.pos n /\ q = aadd p (UNIT + stride * i)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros n tb HS F. induction n as [|n IH] using Pos.peano_ind.
  - cbn [Pos.iter]. unfold F. rewrite Z.mul_0_r, Z.add_0_r. split; [reflexivity|]. split; [apply lookup_insert_eq|].
    intros q Hq. destruct (decide (q = aadd p UNIT)) as [->|NE]; [right; exists 0; rewrite Z.mul_0_r, Z.add_0_r; split; [lia| reflexivity]|].
    left. rewrite lookup_insert_ne in Hq by congruence. exact Hq.
  - rewrite Pos.iter_succ. destruct IH as (I1 & I2 & I3). fold F. destruct (Pos.iter F (0, tb) n) as [i t] eqn:EP. cbn [fst snd] in I1, I2, I3 |- *.
    unfold F at 1. unfold F at 1. unfold F at 1. cbn [fst snd]. subst i.
    split; [lia|]. split.
    + rewrite lookup_insert_ne; [exact I2|]. unfold aadd. intros E. apply (f_equal snd) in E. cbn in E. unfold UNIT in E. nia.
    + intros q Hq. destruct (decide (q = aadd p (UNIT + stride * Z.pos n))) as [->|NE].
      * right. exists (Z.pos n). split; [lia| reflexivity].
      * rewrite lookup_insert_ne in Hq by congruence. destruct (I3 q Hq) as [X|(i & Hi & ->)]; [left; exact X| right; exists i; split; [lia| reflexivity]].
Qed.

Lemma add_slots_first' m p stride c st : 1 <= c -> 0 < stride ->
  (s_slots (add_slots m p stride c st)) !! (aadd p UNIT) = Some (m, 0)
  /\ (forall q, (s_slots (add_slots m p stride c st)) !! q <> None -> (s_slots st) !! q <> None \/ exists i, 0 <= i < c /\ q = aadd p (UNIT + stride * i)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hc HS. unfold add_slots. cbn [s_slots set_slots].
  destruct c as [|n|n]; [lia| |lia]. cbn [Z.iter].
  destruct (pos_iter_slots' m p stride n (s_slots st) HS) as (_ & A & B). split; [exact A| exact B].
Qed.

Lemma mask_upto_range' k : 0 <= k <= 31 -> 1 <= mask_upto k < 2^32 /\ 2^k <= mask_upto k.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hkk. unfold mask_upto. rewrite Z.pow_add_r by lia. change (2^1) with 2.
  assert (1 <= 2^k) by (change 1 with (2^0); apply Z.pow_le_mono_r; lia).
  assert (2^k <= 2^31) by (apply Z.pow_le_mono_r; lia).
  change (2^32) with (2 * 2^31). lia.
Qed.

(* [comment removed for export] *)
Lemma put_meta_wr8_comm mt r q v st : put_meta mt r (wr8 q v st) = wr8 q v (put_meta mt r st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). destruct st; reflexivity. Qed.
Lemma put_meta_zero_hdrs_comm mt r p size : forall k i st,
  put_meta mt r (zero_hdrs p size i k st) = zero_hdrs p size i k (put_meta mt r st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). induction k as [|k IH]; intros i st; cbn [zero_hdrs]; [reflexivity|]. rewrite IH, put_meta_wr8_comm. reflexivity. Qed.
Lemma rec_zero_hdrs p size q : forall k i st, get_meta_rec (zero_hdrs p size i k st) q = get_meta_rec st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). induction k as [|k IH]; intros i st; cbn [zero_hdrs]; [reflexivity|]. rewrite IH. destruct st; reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section SMG.
Variables (stT : mstate) (sc cnt ai ml : Z) (mt p : aptr).
Let stF := st_model stT sc cnt ai mt p.
Hypothesis SC : 0 <= sc < 48.
Hypothesis CNT : 1 <= cnt <= 32.
Hypothesis AI : 0 <= ai <= cnt - 1.
Hypothesis ML : 0 <= ml.
Hypothesis REC : get_meta_rec stT mt = mkMeta None None None 0 0 0 0 0 ml.
Hypothesis P0 : 0 <= snd p.

Definition sm_rec : meta :=
  mkMeta (Some mt) (Some mt) (Some p) (mask_upto ai - 1) (mask_upto (cnt - 1) - mask_upto ai) (cnt - 1) 1 sc ml.

Lemma smg_proj :
  s_regions stF = s_regions stT /\ s_shadow stF = s_shadow (hdr_havoc p stT)
  /\ s_groups stF = <[p := mkGhdr (Some mt) (Z.land ai 31)]> (s_groups stT)
  /\ s_areas stF = s_areas stT /\ s_tick stF = s_tick stT /\ s_next_rid stF = s_next_rid stT /\ s_reserved stF = s_reserved stT
  /\ c_brk (ctx stF) = c_brk (ctx stT) /\ c_mmap_counter (ctx stF) = c_mmap_counter (ctx stT)
  /\ c_free_meta_head (ctx stF) = c_free_meta_head (ctx stT).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). repeat split; reflexivity. Qed.

Lemma smg_rec_mt : get_meta_rec stF mt = sm_rec.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold stF. rewrite (st_model_eq_rec stT sc cnt ai ml mt p SC CNT REC P0).
  unfold stFin, stE. rewrite rec_set_active, get_meta_rec_put_same. reflexivity.
Qed.

Lemma smg_active c : active stF c = if c =? sc then Some mt else active stT c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold stF, st_model. cbv zeta. rewrite active_set_active. destruct (c =? sc); [reflexivity|].
  rewrite !active_upd_meta. reflexivity.
Qed.

Lemma smg_stride : get_stride sm_rec = if (cnt =? 1) && negb (ml =? 0) then ml * 4096 - 16 else 16 * size_class sc.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold get_stride, sm_rec. cbn [m_last_idx m_maplen m_sizeclass].
  replace (cnt - 1 =? 0) with (cnt =? 1) by (destruct (Z.eqb_spec cnt 1); destruct (Z.eqb_spec (cnt - 1) 0); try reflexivity; lia).
  unfold UNIT. reflexivity.
Qed.

Lemma smg_slot0 : 0 < get_stride sm_rec -> (s_slots stF) !! (fst p, snd p + 16) = Some (mt, 0).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros HS. unfold stF, st_model. cbv zeta.
  match goal with |- s_slots (set_active _ _ (upd_meta _ _ (upd_meta _ _ ?X))) !! _ = _ =>
    change (s_slots (set_active _ _ (upd_meta _ _ (upd_meta _ _ X)))) with (s_slots X) end.
  match goal with |- s_slots (add_slots mt p ?s cnt ?X) !! _ = _ =>
    replace s with (get_stride sm_rec) end.
  2:{ unfold upd_meta. rewrite rec_put_group, get_meta_rec_put_same, rec_set_usage, rec_hdr_havoc, REC. unfold get_stride, sm_rec.
      cbn [m_last_idx m_maplen m_sizeclass m_set_sizeclass m_set_freeable m_set_last_idx m_set_mem m_set_freed m_set_avail].
      replace (Z.land (cnt - 1) 31) with (cnt - 1) by (change 31 with (Z.ones 5); rewrite Z.land_ones, Z.mod_small by lia; reflexivity).
      replace (Z.land sc 63) with sc by (change 63 with (Z.ones 6); rewrite Z.land_ones, Z.mod_small by lia; reflexivity).
      reflexivity. }
  change (fst p, snd p + 16) with (aadd p UNIT).
  apply (proj1 (add_slots_first' mt p (get_stride sm_rec) cnt _ ltac:(lia) HS)).
Qed.

Lemma smg_shadow_other q : q <> fst p -> get_shadow stF q = get_shadow stT q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NE. unfold get_shadow. rewrite (proj1 (proj2 smg_proj)). unfold hdr_havoc, upd_shadow. cbn [s_shadow set_shadow].
  rewrite lookup_insert_ne by congruence. reflexivity.
Qed.

Lemma smg_shadow_p :
  get_shadow stF (fst p) = mkShadow (r_cells (get_shadow stT (fst p)))
                             (<[snd p / 16 := hav_add 12 (s_tick stT) (default [] ((r_hav (get_shadow stT (fst p))) !! (snd p / 16)))]> (r_hav (get_shadow stT (fst p))))
                             (r_havp (get_shadow stT (fst p))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold get_shadow at 1. rewrite (proj1 (proj2 smg_proj)). unfold hdr_havoc, upd_shadow. cbn [s_shadow set_shadow].
  rewrite lookup_insert_eq. reflexivity.
Qed.

Lemma smg_group_p : (s_groups stF) !! p = Some (mkGhdr (Some mt) (Z.land ai 31)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). rewrite (proj1 (proj2 (proj2 smg_proj))). apply lookup_insert_eq. Qed.

Lemma smg_groups_inv b' gh : (s_groups stF) !! b' = Some gh -> (b' = p /\ gh = mkGhdr (Some mt) (Z.land ai 31)) \/ (b' <> p /\ (s_groups stT) !! b' = Some gh).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  rewrite (proj1 (proj2 (proj2 smg_proj))). intros H. destruct (decide (b' = p)) as [->|NE].
  - left. rewrite lookup_insert_eq in H. inversion H. auto.
  - right. rewrite lookup_insert_ne in H by congruence. auto.
Qed.

Lemma smg_groups_old b' gh : (s_groups stT) !! p = None -> (s_groups stT) !! b' = Some gh -> (s_groups stF) !! b' = Some gh.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros GN H. rewrite (proj1 (proj2 (proj2 smg_proj))). rewrite lookup_insert_ne; [exact H|]. intros ->. rewrite GN in H. discriminate.
Qed.

Lemma smg_grp_hdr_cov off : snd p <= off < snd p + 12 -> grp_hdr_cov stF (fst p) off.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros Ho. exists p, (mkGhdr (Some mt) (Z.land ai 31)). split; [exact smg_group_p|]. split; [reflexivity| lia]. Qed.

Lemma smg_grp_hdr_cov_old q off : (s_groups stT) !! p = None -> grp_hdr_cov stT q off -> grp_hdr_cov stF q off.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros GN (b' & gh & Hb & Hf & Ho). exists b', gh. split; [apply smg_groups_old; assumption| auto]. Qed.

Lemma smg_conc q : conc stF q = conc stT q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold conc, get_region. rewrite (proj1 smg_proj). reflexivity. Qed.

Lemma smg_meta_slot q : meta_slot stT q <-> meta_slot stF q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). split; intros H; (eapply meta_slot_same_areas; [| exact H]); rewrite (proj1 (proj2 (proj2 (proj2 smg_proj)))); reflexivity. Qed.

(* [comment removed for export] *)
Lemma smg_ret_span rid' S len :
  (exists g b, active stF sc = Some g /\ m_mem (get_meta_rec stF g) = Some b /\ rid' = fst b
     /\ S = snd b + 16 + get_stride (get_meta_rec stF g) * 0 /\ len = get_stride (get_meta_rec stF g) - 4) ->
  rid' = fst p /\ S = snd p + 16 /\ len = get_stride sm_rec - 4.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros (g & b & HA & HM & -> & -> & ->). rewrite smg_active, Z.eqb_refl in HA. inversion HA; subst g.
  rewrite smg_rec_mt in HM |- *. cbn in HM. inversion HM; subst b. split; [reflexivity| split; [lia| reflexivity]].
Qed.
End SMG.

Lemma Zle_1_nonneg' x : 1 <= x < 2^28 -> 0 <= x /\ True.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. split; [lia| exact I]. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section SM.
Variables (stT : mstate) (sc cnt ai ml : Z) (mt : aptr) (rid : N) (r0 : region).
Let p : aptr := (rid, 0).
Let stF := st_model stT sc cnt ai mt p.
Hypothesis SC : 0 <= sc < 48.
Hypothesis CNT : 1 <= cnt <= 32.
Hypothesis AI : 0 <= ai <= cnt - 1.
Hypothesis ML : 1 <= ml < 2^28.
Hypothesis REC : get_meta_rec stT mt = mkMeta None None None 0 0 0 0 0 ml.
Hypothesis HrT : (s_regions stT) !! rid = Some r0.
Hypothesis Hk0 : r_kind r0 = RKGroup.
Hypothesis SHT : (s_shadow stT) !! rid = None.
Hypothesis GNT : forall off, (s_groups stT) !! (rid, off) = None.

Let P0 : 0 <= snd p := Z.le_refl 0.
Let ML0 : 0 <= ml := proj1 (Zle_1_nonneg' ml ML).

Lemma sm_proj :
  s_regions stF = s_regions stT /\ s_shadow stF = s_shadow (hdr_havoc p stT)
  /\ s_groups stF = <[p := mkGhdr (Some mt) (Z.land ai 31)]> (s_groups stT)
  /\ s_areas stF = s_areas stT /\ s_tick stF = s_tick stT /\ s_next_rid stF = s_next_rid stT /\ s_reserved stF = s_reserved stT
  /\ c_brk (ctx stF) = c_brk (ctx stT) /\ c_mmap_counter (ctx stF) = c_mmap_counter (ctx stT)
  /\ c_free_meta_head (ctx stF) = c_free_meta_head (ctx stT).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). exact (smg_proj stT sc cnt ai mt p). Qed.

Lemma sm_rec_mt : get_meta_rec stF mt = sm_rec sc cnt ai ml mt p.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply (smg_rec_mt stT sc cnt ai ml mt p); assumption. Qed.

Lemma sm_active c : active stF c = if c =? sc then Some mt else active stT c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). exact (smg_active stT sc cnt ai mt p c). Qed.

Lemma sm_ml_nz : (ml =? 0) = false.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply Z.eqb_neq. lia. Qed.

Lemma sm_stride : get_stride (sm_rec sc cnt ai ml mt p) = if cnt =? 1 then ml * 4096 - 16 else 16 * size_class sc.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). rewrite (smg_stride sc cnt ai ml mt p) by assumption. rewrite sm_ml_nz, andb_true_r. reflexivity. Qed.

Lemma sm_slot0 : 0 < get_stride (sm_rec sc cnt ai ml mt p) -> (s_slots stF) !! (rid, 16) = Some (mt, 0).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros HS. apply (smg_slot0 stT sc cnt ai ml mt p); assumption. Qed.

(* [comment removed for export] *)
Lemma sm_cell_read off : 0 <= off -> cell_read (get_shadow stF rid) off = if off <? 12 then Unknown 0 else Known 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  clear ML0 P0 SC CNT AI ML REC HrT Hk0 GNT.
  intros Ho. unfold get_shadow. rewrite (proj1 (proj2 sm_proj)). fold (get_shadow (hdr_havoc p stT) rid).
  apply cell_read_hh0; [exact SHT| exact Ho].
Qed.

Lemma sm_cells_none off : (r_cells (get_shadow stF rid)) !! off = None.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  clear ML0 P0 SC CNT AI ML REC HrT Hk0 GNT.
  change rid with (fst p). rewrite (smg_shadow_p stT sc cnt ai mt p). cbn [r_cells]. unfold p, get_shadow. cbn [fst]. rewrite SHT. cbn. apply lookup_empty.
Qed.

Lemma sm_hav_none off : 16 <= off -> (r_hav (get_shadow stF rid)) !! (off / 16) = None.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  clear ML0 P0 SC CNT AI ML REC HrT Hk0 GNT. intros Ho. change rid with (fst p). rewrite (smg_shadow_p stT sc cnt ai mt p). cbn [r_hav]. unfold p. cbn [fst snd]. change (0 / 16) with 0.
  rewrite lookup_insert_ne by (Z.div_mod_to_equations; lia). unfold get_shadow. rewrite SHT. cbn. apply lookup_empty.
Qed.

Lemma sm_havp_none k : (r_havp (get_shadow stF rid)) !! k = None.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  clear ML0 P0 SC CNT AI ML REC HrT Hk0 GNT.
  change rid with (fst p). rewrite (smg_shadow_p stT sc cnt ai mt p). cbn [r_havp]. unfold p, get_shadow. cbn [fst]. rewrite SHT. cbn. apply lookup_empty.
Qed.

Lemma sm_shadow_other q : q <> rid -> get_shadow stF q = get_shadow stT q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros NE. exact (smg_shadow_other stT sc cnt ai mt p q NE). Qed.

Lemma sm_groups_rid off gh : (s_groups stF) !! (rid, off) = Some gh -> off = 0 /\ gh = mkGhdr (Some mt) (Z.land ai 31).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros H. destruct (smg_groups_inv stT sc cnt ai mt p _ _ H) as [[E ->]|[NE H']].
  - unfold p in E. inversion E. auto.
  - rewrite GNT in H'. discriminate.
Qed.

Lemma sm_grp_hdr_cov off : 0 <= off < 12 -> grp_hdr_cov stF rid off.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). clear ML0 P0 CNT AI ML REC HrT Hk0 GNT SHT. intros Ho. apply (smg_grp_hdr_cov stT sc cnt ai mt p SC off). cbn. lia. Qed.

Lemma sm_grp_hdr_cov_old q off : grp_hdr_cov stT q off -> grp_hdr_cov stF q off.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. exact (smg_grp_hdr_cov_old stT sc cnt ai mt p P0 q off (GNT 0) H). Qed.

Lemma sm_conc q : conc stF q = conc stT q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). exact (smg_conc stT sc cnt ai mt p q). Qed.

Lemma sm_meta_slot q : meta_slot stT q <-> meta_slot stF q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). exact (smg_meta_slot stT sc cnt ai mt p q). Qed.

Lemma sm_rdv o : rdv pans_mem o stF (rid, 13) = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). clear ML0 P0 SC CNT AI ML REC HrT Hk0 GNT. unfold rdv. cbn [fst snd]. rewrite sm_cell_read by lia. reflexivity. Qed.

Lemma sm_stride_mod16 : get_stride (get_meta_rec stF mt) mod 16 = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  rewrite sm_rec_mt, sm_stride. destruct (cnt =? 1).
  - replace (ml * 4096 - 16) with ((256 * ml - 1) * 16) by lia. apply Z_mod_mult.
  - rewrite Z.mul_comm. apply Z_mod_mult.
Qed.

(* [comment removed for export] *)
Lemma sm_slot_ok (req nd : Z) :
  0 <= req < 2^32 -> req + 4 <= 16 * size_class sc ->
  r_len r0 = nd -> nd = 4096 * ml -> req + 20 <= nd -> 16 * size_class sc < 2^18 ->
  (cnt = 1 /\ nd < req + 20 + 4096 \/ 16 * size_class sc * cnt + 16 <= nd /\ nd < 16 * size_class sc * cnt + 16 + 4096) ->
  meta_slot stT mt ->
  slot_ok stF mt p r0 0 req
  /\ get_stride (get_meta_rec stF mt) = (if cnt =? 1 then nd - 16 else 16 * size_class sc)
  /\ 16 <= get_stride (get_meta_rec stF mt) /\ 16 + get_stride (get_meta_rec stF mt) <= nd.
Proof. ltac2:(KReplay.run1z (kr_t_ASlot_M4P ()) [] "#+`Ap%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10Q10g000Np,4CE__O1g002?!s4/3jS11g004ES12g004aS13f2O2S14g005?S15f2g005[S16g0068S17g006VS18g007;S19O1O1S1:Q17Q18!s%1!sB&;O1S1<O1S1=O1S1>O1S1?O2S1@O2O2Q!tJ$7`S1Af3!sl$!sV$BO2g008=S1C!s;$!sa$Dg008ZS1Ep,2scO1O2S1F!sO$:AS1G!ui%:[S1Hp,2r0O1f3O3Q!s?$f4Q!sp&8!s%7>O1!s$/S1IO1S1Jp,2mlO2S1KO3Q12Q1Af6!sk+g00<=S1L!ub/M!s,%NO1S1OO2f5O2Q15Q1FQ16Q!vD,L!u\&PO1S1QO1S1RO2S1S!uB$<bS1TQ11!u/%p,3cnt!s_$9O1O3S1UQ15f7Q1AQ1Af8Q1OO2Q1JO2!vl%1!tv%!ud$F!sc%O2S1VQ1DO2S1Wf7!ta$!sg&W!s`$S1X!se%g00=<S1Yp,3stTp,2m!sc$Zg00>l!yR&!wB$p,2SCO3!t='!tk%Q!w_0[!s@$!s8'!sJ$L!s%F!vg&\!s,%]O1S1^!wc3_O1S1`O2S1a!u&$@cS1bQ10Q1K!s+$!xx&AAS1cf0O1f0O3i202ndpB0120Q!sT$g00BiS1dg00CIS1eQ1KO1S1f!wq18!td/gO1S1hO1S1i!w4%!t;&!vj$Kf0O2Q1KO3i211z!t9$1S1jg00CfS1k!s{$!{_$l!y&$3Q1:O2S1m!vG$3!sB$!s?'@O2pB1!~$$n!s/'o!sN'!s\$pg00DNS1qg00DjS1r!t,%f1O3pB0000i222Ha!tT$2S1sQ1pQ1q!si'!t--tpB1!sI$uQ!tr&!uo+!wK&vO1S1wO2S1xQ!t|,w!t|,!vN%!sH$y!t#,z!s/'{!tJ'!tr%w!tr,!tl'|!tl1!sk+!ti'}!ti'!|5$~!tT-R!tT,S!tI+20!s/'1!tI1R!tI422!tI1S!tI223!{Q$!{O'3!{5%2S24Q15!s3$!vN-h!z_&25O2S26O2S27Q11Q24Q26!y@'CQ1e!#3^$1!}3%28Q1fO3S29f0!sQ%f6g00ENS2:g00Ehg00FN!xh'O2Q1meS2;O1S2<Q20f9Q!s3%=Q1zf<!s3&>Q1n!{J%FoS2?g00GOS2@O1g00H;S2AQ!s3'[S2BQ10f1O2S2Cg00I9S2DQ10!sE$IWS2Eg00J;S2F!s;'JfS2Gg00KES2HQ2Hg00KeS2Ig00LES2J!tG%M0S2K!s1&SS2L!s1%N6S2M!v#$9O2S2N!}w$NYS2O!s;$!v/$PO3g00O<S2QQ!s^$Q!so$Q2PQ2NO3S2RO2O4g00OcS2SO7g00PCQ!tn&Q2IO2S2Tg00Pef0f2Q!ve$QWS2Ug00R7S2VO2Q1GQ!s6%Wf0f2O2Q2VO3dg00SC!tW$3f1O3O4S2Wi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!yw$6!#3%,CQ1ef0!xd&Q1e!s8$Jf0O2S2XO!zW$1126f0!y4&i277__arith!t$$7i286__sat6!s6$8i29!s6%4!s6$9i2:!s6%2!s6$:i2;2H!{O%;i2<1H!s1$<f1f0O2n200100001012!s/$00i2=1a!sb$=i2>!sr%1!s6$>!sx'?!s<%3!s6$?!tF'@!s<%5!s6$@!tl%Q29g00SbS2Y!x&$8!#6+1Q1df!x_%!#64%!#6/$!#7B$!{T$jQ1lQ1oQ1sQ1uQ1xQ1{Q1|Q1}Q1~Q21Q22Q!}U'!|v6!t2%3!t'&!|i'Q!|B$Q!|;$Q!|4'Q2?!{u$Q!{}&Q2CQ!{i&Q2E!yo,GQ!{U$Q2IQ!{K'T>S2Z!si$RQ!{%&3O2S2[O3Q2QQ2RO4Q2SO7Q2TQ2W!yY%!yM%!yD%!y<4AQ2X!u,%2X!y%4!xv%!v~%!wB%!w^%!xR%!xMC!xH%!x>/!x4/!x&01d!ww$J!}T$Ta!#4a1O6Q1ff0O!zF%<g00UAS2\Q1fg00U_Q1iO1!s`$V=Q1fQ1i!x7Z!#79$iO2S2]!x/>!x+2g00V`S2^!w{&!x6FQ2[g00W>S2_!x3'!tC$`!x'BQ2]f!vt%7S2a!w]P0!w]WO3O!{E+cQ1KO1!{B$ef:f5!s@-f:O1f:O3Q1bg00WeS2bg00YH!#C@%3cntp,2ai!xA$p,2mtp,1pO6S2cQ2b!#Au'[BS2df!vO$U!s8%\i!#Ed12S2eg00]FS2ff<Q1DO2Q1Fn!uY'20000S2gO3i2A1m!v#$A!~?&!sz$Q2eQ2fQ1C!tY$!#5o%DO2S2h!sn4!|2+f0Q2g!#35'2eQ2U!st$G!s}+f0Q!sg7!sB+ff=!tz9O3f0!#3{^2hQ2ffD!u:&i!#3}B!vs$]cS2jQ2@g00^CS2kg00^oS2l!sD%_XS2m!s1%`AS2!#=j%`b!wF+og00a@S2p!s@%aiS2qg00bHS2r!sH%sO3Q!sE$Q2rO2S2tO3g00bgS2uO2!|K'O3!|M-cSS2v!sW$BQ10f2O2S2wf1Q!|b&O4S2xQ!#>b+d1S2y!|l9!}'@!#>E$8!uA+z!#60/g00dUS2{Q2H!#7,De7S2|Q!#>g+NQ2PO3!~''!wT$}!#78%!sM%zQ2}O3S2~!t<&O8!#7H@i2B4__x2!s4$B!x'%!zM&1Q2X!#Pu&!{4%f1!{1,Q2ff!{;&30O3!#E3,6!s+$Bf0fK!{e$fFO!tG%7!#3P~!#3P$!#<H_FQ1F!#<@y!x-'}!#Co$31Q2QQ31!#<3RCQ1Df0O2S32Q32!#<5+!#QX,1!w1~!w10i2C1bn0112C0102010!tI%CQ2dQ2c!|P$eZO6g00gZp,3stF!#T#&33g00iCS34!#8+'2dQ33O1S35!#6@-f;!#4~:!#6l&g!v6$!#L3$!v9&6!#V',DQ1Cf!#Vj%O2O2f=O!#VJ+f>Q1BO2S37!#R@$1Q15Q2fQ2ff0!s@$f>O2!#S<,]O1S38O2S39O!#S&$!t3%AQ32f?O2!st&:f1O2Q15f1!#Z63I!#UD,3;O2S3<!|G%i2D3off!x>$D!#WZ$O!}J%1g00kC!#:>2g00keS3=Q1UQ2eO2!#8}%!s7%!vp%!vh'f1Q2ff@!}a&>!vj8!v^&!sW&!~:$A!#;<93?!v`-!w#%Q3?!w$-A!w$/B!v2&@Q!s^+!w%&Q3?!w&%BO2Q!vo7C!vo+A!tf&3Q2ffB!u?&B!u?52Q!vm'!vf1i2E3STR!s;$Ef1!vA03>!yb+!#[4'!yg,Q3!tO$C!ug4Bf0!uc$B!uc/C!t~&!s]%!uc1!v#%!uK$!uc7D!uc+EQ2ffC!u[$!uG8S3F!uJ%F3cnt!y9$FQ!#_>%UQ15fA!#_$%B!#_$0S3G!tx'W!wj%!sQ$X!sB%HQ11Q!u^7!z1,!wq'!tM$f9!t?,B!t?&C!t?3I!sJ,C!sJ&D!sJ/S3J!z9-i!yn52i!tM0D!w3/E!vN&K!s`,!w3'2i!w3%E!w3:F!w3+LQ2ffE!w3=!tt%Mf0!u=&F!u=&G!u=1Ng00lHS3O!uB'ffG!ze&PO2S3Q!vv4P!uO0GO2S3R!uR,H!tm&SQ!sf%T!yb1P!uU%H!uU&S3U!uX3I!uX+VQ2ffH!uX&S3W!u[2S3XO2S3YO2S3ZO2S3[!#LA\!un$O!un&\O2S3!#LK=p-!#?P$0Q!#DS&lcS3^Q2l!s:$m!s+$o!#Cf&q!s%$r!#66$_O2S3`O3S3aQ2tO3Q2k!s]'tQ3`O3Q2u!x>$!#D13Q!#D+%!s+%wf2!#D$,3b!#D7-!#=k+!#D/VNQ2Q!#Zy,!#D>$;O2S3cO3S3d!#>5'!#D3&!t38g00mOS3e!tOV!#DM$!#L;'3fQ2_Q3c!tF&S3gg00n3S3h!sk7f4O6S3i!tn/!t;@}Q2_!#EU&N!#EU$3j!#EU'!#EWB!#EO$i2G4__p!#\K$G!y3,!#M/&!#\A$1O2!#kb2f!{=$kf3O2S3l!#7\&0!#ct,!#Em1!s+$Gf0!#cm$mlQ1yO2S3m!#F%$VfQp,2MLO!#[9$7S3ni2H!#[L$!#B2$H!#A:,?!#B2S!#B+;!t&%Q3OQ3RQ3Z!}<]!#3i'\!#3i/OO2S3o!#FZyZ!xv'!{Y$3jQ3fO3O3!y-$N!#FbL!#8H-ff!#LN$!u;0!xE%126f0fV!#Fh&S3p!w_~!w_/TQ3Y!w_^f!#7^$S3qQ!#5u$r!#SLB!wX5x!#4G`Z!}['!#3#$!y'$s!wo&z!#4D3!sqO!uO$tO3S3u!st$!#Q6J!~]%!~L'!vE$!tg%!#Gk$!s7$1!t,&v!~71!#Px-VfWfP!#Pu&S3w!y$~!y$/UQ3X!y$1kQ1:Q!#JC$!#s[,38O!#r,&39!#r,'3y!s/'z!#r,/38!#r,33{!#r,/!sk,!ux$2S3|!zKN!#A^'ffQ!|s&BO2fR!#?6'}!zW;3yf?!#q?$3~!zd}Ng00nWS4!y|+!s+%zQ!zj%PO3!ziQ|!s+,3jQ3tO3Q2zO3Q40g00o>S41!sG$!{/%:O2S42g00oaS43Q1]O1O3S44!#<&&45!{9Q5f!#kz$!{,$!#Dc+!wL01!wL-2!wL&!{M8ZfYfB!{M'i2I!#:7$!z\%I!{Z~!{Z&i2J!t@%!s6%J!tF%!vv$W!#5oY5f9Q3;O2S46!#5dC1!#D[%!#Cw+3`!#D$&sg010?S47Q10g010hS4!#qO$DO2S49Q2tO3S4:O3S4;!#DP%!#DNB!#D:$f3Q2wO4S4<f!sF2BQ10f3O2S4=f3!#Dx,4>!s5/!#Dzb!{h-31!#Dz&gO2S4?O3!{3$S4@!#B`,!sG%PO2S4AQ2}!|:+S4B!#EFA!tWA4AQ!}G24?!}G[N!sq$!|~$3;O2!tp+C!#D]LK4__x!#jJ$!$/B$!#97+!#Lr%1!#Lr&4!#D?$Q15f3!}A&2!}A2f2!tW$!#Db?Kf0fXfYf@f?fA!#DN&!}&~!}&+L4Hoff!sx$L!s+$DO4!s$%i2M1X!s9$Mi2N2_!#{O$N!#v$>!te$0O1!#Gl&W!#Wi$5fB!#Ub&4E!sB,CO2S4F!#To%XO2S4GQ!#Rm$!sE$EO2S4H!#Rw%!sE$IQ3OQ3QQ!#PVZ!#PA>Q3n!#3},!#cb'!w5R!w/<!t&%!#HPa!#H1?!#F#%!u6~!u6&!#F#\!#Ej?!#B5%!u6~!u6&!#B533xQ3zQ3{Q!#@vN!#@U>Q3~!#W'$!#Py,!#9Z0!#W20g011Q!sF$gg0122S4!#4x$!#:9$DO2Q19!s4'3O2S4KO4!#tM+!#We$qQ3_O1S4LO1S4MO1S4NO2S4OO3!t8'!sT$4LO2S4PQ3aO3O3S4Q!#;5+4:!s/'7!s+$9Q4OO3S4R!s='P!#;^,sO3!s$%!#X]Cw!#:x+BQ10f4O2S4Sf3!s5&5O2S4T!#:hd!#:8$!$>s%2S4UQ2QQ3f!#X[HQ!#XV9!#Wi97O6S4V!t_H\O2S4WQ!$%Y+`O2S4X!#:3'Y!tjE!#;4F!#FH-K!s+-}Q4WO3S4ZQ4UO3Q!#wu$!#<@6!#\wkMO2S4[O3S4\!wBa!tJA[!#Pd/S4]!wr;8O6S4^!tT-45O8!s$'!#>LF!#>D$i2O4__x4!s4$Oi2P4__x!sN%P!s+$Gi2Q4__p!#pf$Q!~[9!#\_$!#Vu+3S4_Q11f6Q12f5!y3$!#>p&!#?P$1C!#w=%6O2f4O!#{c%!#?@&!st$3!#]U%6O2S4`!#]X+3f5O2f:!#J'15!#F2%a!#J-$6!#J-2!s+;!#@<1!s+$O!s+$P!#^2$!s+$Qf0Q15fZQ1@O2S4bQ1[!#y3+!$/_%3cntfZfYfIfOfBfTfWO<!w<$7i2R7!$;D$!#7y$R!#8_~!#8_$!s+$!#LJ$RQ!#K0]!#J~>!xy:!#8Y,!#7+7!#8+-4NO1S4cO1S4dO2S4e!sS'!#7B6!#7e'!#7K+!#7OG!s+$4=f2Q4SO4!#KV7!yz$ff6!#KG+f6Q!#7dH!#J?a!$-e$!#7v'S4g!#3]Y4^Q!#6sc!#Kt4!#5\$4Z!#UQ$!#6eo4A!up$d!#6L~[Q2_Q4?!v{+h!#6L:9O6S4!#l'-!#Ml$!#6NT!#6F$!#6>$i2S4__x!sF%S!#6L$!#6D?!#NI03!#NI%Q4aO2Q!#6O$8Q12f6!#6O,8!#6O27!#6O;9Q!#6E08O2f<!sl%6!#O/6!#61ZS!#674Y!#67%jQ1[fX!#69+fY!#6;-@f?fHfNfAfSfVO!$/o$7!#6&~!#6&&!#P26T2X!#;9$Ti2U2X!#pr$U!t>+1!t5$!#P37!sD-2!s/$!s'$!uZ&1O!x}%Ei2V2E!s|%Vf0O1g012SQ1UO1!$&E+1FO3Q1TQ3GQ!$#R$!#q_$1FO2S4kQ!#{e/VO2S4l!$&9,3!sO%Q!#{K-1F!#U3%m!$&223E!sT%!#}d8f9Q!$#~'!$#e$!tM+4l!$#H,3K!tB24m!$#623L!t7?S4n!#~u$3N!#L9d!tu2QO!$%?,R!|i%!t|4!#fM'4o!}F3S!}F'!vG?!#MRK!#f}3!#:,$C!#|>Mg012l!#8[8gO6!#6OB!#9`[!#6q?!#{{$!#F?,p!#6q:3O6S4q!#6q,3i!#6kK!#6E4!#{8&!#EW&g013P!wh%!$B7'!sC+Q3lf5!#52?!#4l,!y[1Y!y[/Z!y[:Z!$/i9[!yXFQ12!$9m&?O2S4r!#3?%IfCp,3CNT!$S-%!#5o$!#i5P1!#_1V!#5{&!t<%012N!s+$M!#^nG!#^U$4FQ4GQ!~9$4HQ!#^,$!vs/GO2S4s!#3J&S!#57%t!vr0!$1-'4u!#3P&V!sO&v!$0m24wO2S4xO2S4yO2!#FxYk!#FxI!#XG+t!#Fl'g013!$0[$t!#Vz0P!$0J%t!#F8$!sA1!$0T$l!s4-!#F^A!#s8C!}x^!$#h&S4zQ!$-U0!#EmP!~^<5O6S4{!$/VP!$I2'!#BsO!#BS7!$/5/0O2S4|f!}5$1Q3k!#Ax$!#<[$CQ1Df2O2S4}!$/FB!#3;'4rQ1a!}}'!#@{'L!}w6!#aM~J!|v$sQ4y!$&^[4lfO!#:t<!#sj/!#:n8wf1Q4=O4S4~!#r0f!$/Q$1Q2zO3S50!#KX%_Q4UO!#pZO!$0J&50!sf2!#IbNQ!#I,2C!#pP'D!#z2%!#B~+!#Hn&1O2S51f!#>l$3!#zP6!s+$Kf0fV!yX4@O4!yR~!yR5tQ4x!yR\3qQ1F!ySF!$%?q!$/q%!$UP'z!#ws+52!y5+52!$02XBO2Q5!$03%3vQ!~r0!$#Z,!wz-WfS!$Z$/!w|~!w|&uQ4w!#Gdd4o!#lwO!$#J1!#ZK'3`O3S5!#ks's!$#:$54O!$#5<!#:uZ3i!#fWD_Q!#hs'!#:r\]Q!#:WM!$/n-1!$/n/Q!$/F'!#:mef2Q12f0!#Uq'1Q14!#:e$!#Oc&4}!#dJ$3!#dJ8!#:j;bQ1[fZ!{8-OfW!#:b/!#cV~!#cV94v!#cV~!#cV$!{83!#bi&53Q4;!#Bx'!#bV;!$-y-!$/;'4=!#rpc!$-6$4Z!#^v`4{!#aeG!sd;!#_/;6O6S55!#_/5!#_%Q!#^g:2Q4DQ4}!{H$f4Q12f3!{Y/2Q13f3!#lo%15f3!#]o<!#]]6!{\-j!#lR/!$-@%NfVO!zV%!#]-~!#]-=!s4$T!s+$!#\z^B!#\p$W3N!#\q%Wf0O1i2X1ri2Y1ei2Z1nn10212C12X!sd%12Y1112Zf2!$I{%C!s+$XQ35f0O!$f~'DQ35O2S5!$g72Q35!%>?'57O2S58!#b]$!#ST&=!#<L$35O!#]K035!#]K$59f=!#S_9>O2!sc-!#S_:1Q!tc+58!$hb,37!tC259!sx$!#]L-:!t%=Q11g014VS5:!$k7,p,1pp,2r0Q13f?!v=&!$gI/!$k3%>!$fq8!#f$$5!$Pm,!vu%;f>!#\[,!uG/@!vk/A!vk759fA!v`:B!v`D!t7,!$h:+3@!t05B!vX2A!sy;!uV$!vQ<C!vQ;!$hR6!vJ-5;fB!v?-!u$%C!u$,K!u$5!#c$4!u$>!v}%F!v}:F!v}:G!v}@!v$AG!yS>F!ySE5;fF!v/13S!u/5I!u/:J!u/D!si+J!si:K!si>!upAK!up>J!upHJ!up/!tw'L!tw:N!tw>g016FS5<p,2ai!#hig1!%CG%aiO2S5=Q12!t&%38O!#goHQ!#@573`Q!#H'w!$-5F!#[z'5>!#HXF!%%s'3fO3S5!#wM'5@!#@#[!#IyCz!$3y,?O2S5A!#J+4!t&:!uKJ!$H/$8O2S5B!t&+!#IWQ!#]=23f0O2S5C!#IY$!$Qr$!$h6'5DO2S5E!}D$f3Q12f2!uR$!}U&4!s8%!ym%!#Ij@!$E9%!t$%!#=C+F!%7L0AI!#]^%!$H\%i2[!$-]$3!#@Y$[i2\!s7&!#A\$\i2]!s7&!sY%]i2^!s7&!v$%^!#ArNi2_!sc&!%E0$_!si%i2`!s=&!vv%`!t9'a!s=&!#Ky$a!ta'b!s=&!#BR$b!u1%!vR&!#aS-g018JS5G!}a%!%#K$Q!s5+!#zw$5HO2S5I!s\$6Q1:!~5+J!sP,O2S5K!#8:%IQ5K!#5Q@P!#;E;\!#5JBO!#5J,!t8%5<Q2f!%;s35L!$_'4!u/+MQ1mQ5=Q!$^}$5J!$^}'5N!s/'O!$^}-!s_$!$_#35P!$_#/!sm,!z-$2S5Q!#6=`Q5LO2S5R!up$L!#69G5NfB!$_3$5S!$kHE!#M,Pz!#3$F!#3y'S5T!#3|D!#6vF!$rd&!#6F$!#cQ&S5!$BiA5U!t]$!#4T-!$mFE1Q4|!#Vi%?O2S5WO2!wV-DO2S5X!wV$D!#3z2!%JZ%!#3R$3CNTO!}w%7i2c!}C%4!#Jw$c!}C%!}`%!}}%!~B%!#MyS!~z&!s+$`!sp-a!t&-!~Y&i2d!tS&!sg%d!tY%!~p6Q5GQ5LO1S5YO2S5Z!~o$!$-a$O2S5[!~e+!z]&\Q!sO%]!~\&[Q5]!~\AU!#A/=T!#A/GT!~c/!t?%!#9J/f!$lY'2ff3!s2$2f!s;%!~I,^!sF&2f0!sF%!w9$!s]$f!%kb$5_!sR%Q5_!sR&4!%We$f!sG%!sr'g01:0f2!sg$3f1!w|0!s-%0i2e1p!xI$e!s+$A!s+$Z!u-,5^!yZ$e!s+$A!s+$Zf0!%88&A!#Bx%!#55+`O!%8U'AQ5L!sA/aO!#8,-:W!wr$`Q5a!$ma%!w~%bQ1mQ5R!#5Z&\!v7,c!s/'d!$mY/5L!#5X4e!#5X0\!#5X2f!#7'/5MQ5OQ5PQ!#5p[m!#5UBQ5SQ1nfE!#5[%gQ5c!#5X4!%QePQ40Q4!$b/&!#3I:!ti$!s1$7i2f!|y&!sH%!%]c$!~T~!~T=!s+$!~I&i2g!te&!#4F$g!s+$fQ5bQ5dQ5eQ!wst2!z4%!#:RD!w{%Q!wt$!#Iq,!#pHS!#G]<!#HC0!#v;E!#9e$Q2_!s7&5?!%#g$!#vFSG!#i=1!#FI$2!$qs%!}k'Q1AQ!%L'$!s8,!%$3+!#FP=5=!#F=2!#vC/!z:~!z:O!s+$!z/&O5!tp&<!y8$!#EA'!#9<$heQ5hQ3O!#95=Y!#95=X!#95:S5i!#98/XO2S5jO2S5kO2g01;>!t=<Q1bQ2bQ!%ZO&g01<nS5lg01>O!$@&%@1S5mg01@SS5np,1pO2S5o!%Y-%AQ2:Q5lQ5oO2Q33Q!%K$$bg01B4S5pg01BHS5qg01BfS5rg01C?S5sg01C]S5tO4S5ug01EBS5v!%x{$O1Q5u!tY%FhS5wQ5t!tU$GJS5xQ5qQ5tQ!sZ$G^S5y!s7$rQ5sQ5tO4g01H7S5zQ5qQ10!tz$3S5{f0O6Q5mQ5t!%}e$2O3i2h1g!u8$hp,3HrTQ!tN&F!t;$HTS5|Q1GQ5u!s?-Q!tr,!$Gt%GQ5p!tQ+g01Ho!tS$JTS5}!s\,}g01L9!w?%!se$2!sg2ng01M_!so&10g01N=S5~O4S6!s3$V!u],10Q5~g01O7O6S61g01OUS62O4S63g01Q8S64!u?-R]Q5nQ62Q!sD$S1!s40M!s4$0Q61Q62O4O4p,1pg01Sm!vL$n!%PM%Q2\!#X--S65Q!t2&TO1O7!u@1!sv%g01UP!v%$W3S66!v%+!s1&!v_0qg01XWS67!sL,7!sL9Z:S68!sL,8!sL42Ag01[aS69!#4D$O2!u{$\AS6:!s^,:!s^3g01]hg01_OS6;g01a1S6<!sV'O1Q6;Q!s6&TO1!t=-!wp$bQS6=Q!sV1=!sV4GQ!|c$d<S6>!sS2>!sS2!#D,&!s$'g01eiO3O6p,3Hk0!#:r~Q13!$kU$6?!#:uN!#?kc2_Q2[!#Lj&6@!#?n;6?!#?n&!#6m$!#7#,!#8O~!#8OM!vc%g01ggS6A!#46$g01hDS6B!#4D&3ridQ13O4S6CO3S6DO2e!wC&!sY'!#4i%6EO2eQ2:!{4$3O2!#7T01Q6?!t>+hdS6Ff0!#<B&012A!y@~!tI$5R!#A4W!#Tbn!$Jd0!sM96@Q5V!#@eI!#@_'1Q4|!#M}$!ua%X!#@75Gf0Q!$Hs&!#Rt%!$2L-!z\~!z\]!yJ,Q6FQ2cO1S6GO2O2e!#=T,!yz-5Q!yl%Q1?!ym~!ym'5Q5L!t8$!ym~!ymEqQ!#Z|/!#Z#B40!#[^+!y{Rf1Q!#Y{$5Q5D!w%&!y{6!#fE+!y{~!y{n5Q6G!uD$!yk:G!vX$L!yq&!#Dx-10Q6G!#Dx-!sQ,!%h}$6HO3Q!&+7$5L!vc$!#rd&6!%\E$S6I!$$@$!$=L%!#K/+O2Q1cQ!&Bq'O1!{7&!&+X%fY!su,!sj+5aO2S6JO2S6KQ!&=Z$!s\:6Kf0!sA+!|0}G!&Bh+5aO3S6L!#=?O1!%Q']!${b$!#P?$U!#P?-!#bXE!$ZB&AQ!%Pw$!#Oo53!#bE0!%pf/!{L~!{L\6L!zF%!#kc&!zI-13!zI&M!y]%!#_a$f[!y6~!y6'!z}%MQ57O2fh!#6GPQ1!#WD:!$O$h}!%|C,zO3S6N!$O$^!s+%[!%^>$6OQ!st4!$O6_!%tv$!#e&$!$O5,!x@$f!$O&H!#>X%Q35f^!#W^~!#W^fQ5a!&6E+!#6R,!&,X%6PQ6JO2fY!#F$%6K!s1&cfYO1fNO6!#6V+fUO6Q6H!su,fHg01jKf<!#L$~Q13fg!#>v~!#>vD5>!#Ee05>!#EIR5C!%Y{'3f1O2S6Q!#>N715fq!#z\$6Rfqfn!#>P~!#>Pff@Q69!#LG$O2S6SQ62Q1GQ5wQ62O1Q5xQ!s:%63Q5y!#W:0S6Tf1Q!#Wy+!#Zg$62f0!%hi$GQ5qQ!#[7&f2O3Q5{O3!t=+!t5;6Tf0!s|73!s|71!s|'1T!~e'A!t?,S6UQ17Q1PO1S6VO2Q2f!#?%/!#SV$WO2S6X!$@\$6Y!#qu&!sO$X!$79%!sA$ZQ6UO2O2i2i2H!&$,$ii2j3Hb'!s3$jf3!uPCQ!#Px&!xM$4!u]76!u]6!s],2f1O4!uj+bQ5q!#Qj%5q!tDG0f3!tD99!tD%!vc3!t~/4O4O3S6[Q!vh$!vG'6ZQ6[!#R6$112ji2k2b!$F;$k!t_F!u3%f!yc$\!tf78O2O3g01lQf3f9f0!#Z~,f3Q1!&`I%62f9Q65O3!#O{$!sE%4!sE/:!sE$!uW>!tX&5!u[%]!u[5]O!$:N%!t'$6!t'&!&KN'0!udM0O4S6^!ud7>!xj'62f?!u$<\O3S6_!tp5_O!#ky0ji2l2b!#@f$l!tm?C!tZ7=!tZ->!tZ$g01nU!#9w&3!tN$S6`!|9'MQ!|W%!%=A$S6bO2S6c!|Z-a!|Z/d!#Y&$!#9l{6c!#HJ~!#HJ/!#@{'O!wd$V!vV$!$+n+!sE$6O!#B>,[O3O3S6e!%]G$6f!#HyL2Q!w6/1Cf!#\i$O2S6g!vw&h!}@&6f0Q35O1S6i!sm$!#qM~!#qM`!{J/D!yl&j!u\'P!yl&k!uU&l!#7E/k!yi,Q6D!#Xy$!ss%6j!|%0!sB%!uO$!${n$jf7f0f4O7!uc8!$}$5!sZ$3f0f1!sZ&i!s:%!|l%!#5G$!sl-12e!sl%12Z121!s@%!s^/i2m2gh!s2$mi2n2b'!s2$n!#QV~!yZ$iQ6bO3S6m!|/~!|/1`Q2QQ!{MO!tw+h!#Q0&Q!{+~!{+hQ6m!#XI%1i!u:%g01noS6ng020US6og022;S6!#sm$F!#8Y$O2S6qf0O2g023bS6rQ13!#Yk'1Q1bQ6nQ2UQ!sl$5HS6s!t,$i!sW$5eS6t!sW$Q!s_&!&R%16nQ1GQ6nf0!sG'O3i2o1c!t,$oS6uQ2:Q6n!sD+2S6vQ6oQ6q!t2'7KS6wQ1i!zT}!&ZS<!#o48!wZ%!#4v~!#4vZ2O6Q6b!#Ni-G!v{$oQ!xc'!#CV,CO3S6xO2S6yQ6lO2!wh,e!s^7{O2S6z!#5%$!sP/0Q5C!#=$&AQ51!%4:+!#5o$!#@,-5g029NS6{!#_d%CQ1Df3!#_b$DO!%lc&!#^}+Q4}!s^%Q6{f0!sJ3S6|!t,'C!&Qr&6}Q!s<'f!$Tu$5f0!sZ-f>!$:R%6{Q6}!sZ$g029k!sf$!yy|g02:KQ1D!#Id%~!#v<~!#v<1}g02:g!#v>+!#v;<~!#v;~!#v;fO3O6Q4}g02;N!%0I%O6!#D8%4}!x7$<0Q4}O1O6Q6Wg02<QQ35O1O6i2p2OF!t}$pi2q2O!$<t$q!s+$D!#;7~!zB$DQ6aO3S70!#;7~!#;7/}Q2QQ6e!#;7RDQ6g!#;7~!#;7p70!#;7&DQ!#Ll+9Q5n!#VI$71O1S72!#K3%71!$,Y-Q71O4S7!#VQ0!s:%4Q6^g02=2S75!#KZ071Q6B!t,%p,2mtQ13O4O2S76!#;w&g02>VQ2YQ2bQ33!#uz%13Q!&hp$!#uz~!#uz'13Q35!#fYT!#^#T!z@D!&>m/!#f:G[Q40!s[,!$Q+F3!uj&f1!#eD0f0Q35faO!$PW%!yH%!yZ-!{&~!{&P2cQ34O6O1Q6!#e:/GQ!zw/73Q74!#Ts'Q6xQ6kO4Q!z^076!#=P%!s_>5{Q6X!s_95|Q1ZQ!'5j%!&`i'77!$O,%77Q1Z!$Nq&2@U!sG%1fOO4!$,M21!$,J$2BXS78!{]%Q15Q!s2%!$Rk%!{n&!{b0!{z-!$,Yf!tU$Q2f!$_y-!$OO'79!tc&9!t_&!|=G5cQ5g!$[a~!$[a940Q!&:r$42Q43!'=\$3S7:!$5%&7;!$hrEV!$$8F!sz+!$[9O5f0!vd&Q11Q5X!$$?&@O!$['3!wS,fO!}R~!}Ri!y[+78!$/2$7!%c\$Q7<!uS&!$$P9!{j,D<S7=!{j-=!{j~!{j@Y!$h>/7>!t^&>!{eV!%0I$!%h85!$sw1!&%v%MO2S7?!%5B,t!%59D!%5?%S!&Zq-!%If%!#:4`z!#:49!#r%P5Q!}%0!~ORpQ4V!sd\!$@zE!&[_+7@Q!%}`/!t9n!%T{$!#|<'S7AQ!%oM/!$i'e2zO3S7!$hS&!saA7B!#4m3!%pq_!%8t%i2r4__p!#Cc$ri2s4__p!%6&$s!{m<1!$cT$2Q11f5Q!&s?$!#5t'1!%Ur+3O2!'Kl$!$wq&6O2f9!sM46O2f;!sM-Q2ff5f6O2S7C!}|&C!#6j2!s+;!%:96!%pp$!%:?%!s+$r!s+$s!%Vm%!%#d%5LO2S7DQ5HQ5Z!$Y%%!$3/$!$W,,fHfJfO!$xY-!#74$!#82~!#82j=!#82%E!vs&E!#82JE`S7F!#82,!$@`%:O!$GQ~!$GQ+!u5%!$5J,5!$nM'!tR%S7G!#Voo!#4H]f!~'H3f!$g^/!#W[=7G!$Np~!$Nph!yw+!$G7%7H!y>&H!wf&!ywDGGS7I!yw-!s2$!'Tm0NO1S7JO1S7KO2S7L!z:F!$o7$7KO2!&]o+!s4%5!s1$L!#3V&S7M!#I{%!$o9-7K!$o92!$o6/!se,pB1122!{Qmp!']C$!&l_'!uc%!{HG7M!#@O$fHQ2;O1!#RW[!#I@lvO1!$j7+!%3-f!t/27J!t/0!#IJRy!#:T&6Q!#:f$!yo'!#II-!&&G%2ML!#IG&i2t!$p=%!%1L$!'P@$!}S~!}S[i2u!tw&!u}%u!s+$t!}j-I!}j&N!}1&N!uy&!}j:T!}m/HlS7O!}m-!s2$Q25!#>I'GQ10!s='17Q1^O1S7P!$,6,!$R|'3O3!}M'!~g&!s$%!#9U~!}&$T!s5&!$J8%2scQ!tp2G!tl0N!#9g$QO2S7!$Z^T!%Xw3!}Q3!&;f-w!&_}-f1Q4>!#J;b!&]^,!wl$!#FY&S!#GgB5>!#ID|4!#l$'!%aQ0!$wmPgQ!%Y2-g02JT!sfO5>Q7!tQ$V!#H$+!#G~Q!%Yn&B012r!#G_65f!w=%Q6!'0-'3f4O2S7Tf5!#G<34!#Gc&!}%$7TQ15f4!|k&f!&H-@!%Z>=!#F}$f0Q7RQ4rQ7D!#Fg,!{d$f7f8!#F]-!&$q$!#?db1!#?d|!#4@+Q7O!#4{%U!#4?%U!#4;4U!~=%7Q!#5;/g02K8Q33!';T-6X!#LR$5f0Q6Z!sm%!#~k+Q6sf1!'V]$7VQ!#~cAug02LfQ2UQ7Vg02MBS7W!y+'!$q/$U!sv$!t?$7WO3!#My$2O2S7X!#@%&2!$Mf$!sU,!%46$7WO!'KS%S7YQ7X!sF,3f2!sF0g02Mb!t3%f0!#9r/!s-%0i2v1y!x-$vi2w1x!s1$w!tw&7Y!yR$v!s+$wf0f2!$$B~!x@$if@!%+Nk!%gt/!s632Q3bO4O4S7Z!#AQY!#5>@!$9V1!&\G'MO1O2!$9c%!#ZV03iO7S7[!#mlI`!sc0!%MF_!$TR'!$:T%!yD$!zG$\!wZ&!#nF1!#3p,!$Mr%JQ6dO2Q35fJf!%,H~!%,Hh!v?%<O4!|G&7WQ7V!$dS$!s4%!']%$!~V'f0!~KC!$3#/CQ6v!}b$Q1i!vk$!#of&6oQ6q!}w$6wf!$]h~2!%dt$!|Vj!|/E!zs-!$TpI!zI47\Q!$Th5!yz0I!yz+IfH!yz~!yzi2!$kQ$!$38%y!xe%!$3S6z!sA2i2x2Ho!t|$xi2y1!s1%!#7J$NONQ3OQ5iQ5kfL!s1$6Q5jfH!yc~2Q5;ff!#Fuc!s%/!&=[+!&]4-dO1S7]O1S7^O2S7_!&%U3!'%c$!+1}:!s%j7JO1!s$WS7`!s5-2!u&&!&?x'!u`/7^!sW%aO2!s>&7]O2S7bO3S7c!&@:4!un~!un,18!+1<&8Q1_O!u`>O1S7d!sGA!s$02S7e!uA&7c!v,'!'Lk&7bO3Q2sO3S7f!up4!s^57_!sX$!vB=!wL$2!s],4e!s|<g02NB!s=$!#<@$n!w,'!#bQ%9Q4K!$/0$gQ7?!tk>gQ4P!w|>L!vw-8!+5S<!s%%P!vmE!yq'!yh/aO1S7h!w3%iQ!vi6!v?,d!v?/iQ4O!uP=!z[&hO2Q!wd?!#uj%cO2S7j!sP'!u|38!s%|L!s21_!v`D!s$K!vD+jQ!}M%!s$7!'T7I!&iu,7O2f4!#U<,!#x]0!#xt%Tf3Q4f!&-}Gy!#T4[2!#y%Hg02Nk!s?7O5!$4qK2_!#tw,8O8!#UJB!#H'E4W!$ZH$7k!#{FO!t$F!$vu-4UO!#Hx&z!t0h!&Aa'!#J1$<O2O3S7l!#du3Q!#cl,!vLjs!u?pzQ2QQ!&}6K!#{0@!x1$7l!srJ!#\g]W!#\g'i!$#&~!#]w+!&7`9:O6!tN\7@!tQBc!$#Y+4!%,M/!tA]A!u?;;!u?1!|kIN!zG2!$$g+O!&rfc!s+$Si2z4__x!$aJ$!+H^$!#`;C!s%/pQ1t!#Y|'Q!+Ob$B!'T`-!%$~%2f4O!%$f%Q15!$Tl%9O2Q1S!sP'f9Q!+Ov+!$nd&CQ1J!$r<&!sK$;!$Uv$!sg%<O!$&8,3f<O2S7m!&6v$!#ag/!s?$n!&4:&7mQ12f<Q!'yJ$!%7+01Q7n!&1O$!u3&f;!&t?$!#b2=!s+M!$&a<!&tS-z!#O4$!s+$!#bt+4rQ3mQ6R!&>=,q!#q5&!#c,&fpQ35fDfXf\fifjfkfmfnp,2ML!#c>-E!y5$!#Oy~!#Oy`!&uB%{2AM!s8${i2|2C!#oV$|i2}2C!$wH$}!#dxA<i2~2A!s^%~i302A!s^$30!s^D313G18!sS$1i323G3!s`%2!s`+!&@l9i334GFIT!sT$3!sTE43GS!}@$34!sSE53G2!s3$35!sS=i363S2!u?$!&$&%Ei372RU!s8$7i383SZR!s3$8i392MS!sx$9i3:3NDC!s3$:i3;2SZ!s2$;i3<3NDR!s3$<i3=3EML!s3$=i3>3LEN!s3$>i3?3!uo'?i3@2RQ!s2$@i3A<CEIL_RANGE_!y7$3!%q=$0i3B3req!sO$Bo").
Qed.

Lemma sm_ret_span rid' S len :
  (exists g b, active stF sc = Some g /\ m_mem (get_meta_rec stF g) = Some b /\ rid' = fst b
     /\ S = snd b + 16 + get_stride (get_meta_rec stF g) * 0 /\ len = get_stride (get_meta_rec stF g) - 4) ->
  rid' = rid /\ S = 16.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros H. destruct (smg_ret_span stT sc cnt ai ml mt p SC CNT REC P0 rid' S len H) as (-> & -> & _). unfold p. cbn. split; reflexivity.
Qed.
End SM.
End WithCeiling0.
