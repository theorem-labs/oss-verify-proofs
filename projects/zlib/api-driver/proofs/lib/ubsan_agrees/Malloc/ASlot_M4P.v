(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocRep F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocHINV MallocKit_A.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocKit_AB.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import Malloc_fp MallocKit_A2 F_malloc_big.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocKit_A3 ASlot_W9 ASlot_W14.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ASlot_M4P () := KReplay.lz_vm "#$'`I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!tS=add!sC=mulC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec6Malloc:size_class!wA82eq00!t3c5r_len!v$G1!tS9or!tSY!tN&9!s,%Rep9meta_slot!suh@!v\,_rangeC!u578eq_ind_r!vfc;round_up_pg!y+<6modulo!yL=opp!sC<>pow_pos_nonneg!wT84True!}E>:pow!sf&K!yi;!xV39Datatypes:comparison!t2>7!sL%eK!sm;4list01I4!sg&9micromega:ZM!s1';!s|%!wP$!#4%3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr05!sIE6!sIE2!sIE!u,E3Op201K!v<A1!v{<8B!um&C!yl@CZ!sT$Checker_sou!wX?bool00K!sFA1!t@A=!t@0C!zH<4find!#4Q76!#4Q$!w'E3!t++!}I&4Zdiv:Z_mod_mu!#<>=4lan!#:j<4ones!sD<9land_ones!};@!xpJ3I!#7-a4meta00C:!#99\ASlot_M4P7CANSEC16sm_rec!#=fcget_stride!#8P<eqb!sC=sub!#6TA!}B7!#6T:2!wYD5Psatz!~b8!sO84!zc>3Pol!~?/!#C<53!t6K2!u|<3nat!sEC1!vBN1!{;@!u#7!#9228!t[<6option!#6>F4C;!{6n2SM9sm!zI'!{<b<get_meta!|1$!tuvrec_m!#4j<8eqb_spec!#7n;7reflect!#7q3!#L0,!y&O!xdG5!sJF3!#5iH!#=;E7!|e>N!~FM5!sOK7!~FC2!sGC3!#;173not!vWF7!#Fz75False!#Ax7!u;81I!#K,c_fp7slot_ok!#9iq@mask_upto!#L'$'!}]c9!sw+!|X<=sub_le_mono_r!sM=pow!sM,K!vcp1!u]c4opt!#O2c5m_mem!#7^C!t{eaptrI35stdpp4gma!s'%!#L]-!~,60C4!sX%7n!sB%1N6eq_decC!sq&9countable;N_!s2+!#B8b6region!#Vqd9s_!sq%sI!w%C0!uI'4base6lookupC!vP/;gmap_!s?&!#>5;fst!#3w75proj1!v8dshadow!v8e8s_!sq%!w%dhdr_havo!y&,decid!y&$prod_!yH&!ya3Z!ya<>!s]$!s5+!z&6Z!z&m4ghdr!vnhgroups!y]1insert!s:'8fin_maps:map_!sB1!yy$B!yy$partial_alte!#5LW!uV5!z7d4area!vEe7s_areas!snc6s_tick!#M>cs_next_ri!#TJ=prod!upe:s_reserved!wRc8brkstate!#ejec_br!ved3ctx!sjc>c_mmap!~7%e!#<Gc@c_free!#JM$head!#JNr7sm_proj!#8X<sndK!ykA!#=mc:m_last_idx!uVs?!#Nu'_mod16!t-s=sm!#60%_rid!#gI8o!#4ge7cellval!#?3ecell_read!w}dget!#<m%K!uUk!#u5<3ltb!t5l2!xvs<sm_!vw,!u:<div!#bR:div!#bR@2gt!#R^H6!#UQ<mul_comm!#nJ<add_0_l!sG=mul_0!#r]d7s_slots!wOs8sm!t#$0!xPw!#vo_!ut0m_avail!snffree!~%e!sn%abl!#]uc8m_maplen!soc;m_sizeclass!#X2E!#eJK!#\|F1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Lemma pos_iter_slots' (m p : aptr) (stride : Z) : forall n tb,
  0 < stride ->
  let F := fun acc : Z * gmap aptr (aptr * Z) => let (i, t) := acc in (i + 1, <[aadd p (UNIT + stride * i) := (m, i)]> t) in
  fst (Pos.iter F (0, tb) n) = Z.pos n
  /\ (snd (Pos.iter F (0, tb) n)) !! (aadd p UNIT) = Some (m, 0)
  /\ (forall q, (snd (Pos.iter F (0, tb) n)) !! q <> None -> tb !! q <> None \/ exists i, 0 <= i < Z.pos n /\ q = aadd p (UNIT + stride * i)).
Proof.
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
Proof.
  intros Hc HS. unfold add_slots. cbn [s_slots set_slots].
  destruct c as [|n|n]; [lia| |lia]. cbn [Z.iter].
  destruct (pos_iter_slots' m p stride n (s_slots st) HS) as (_ & A & B). split; [exact A| exact B].
Qed.

Lemma mask_upto_range' k : 0 <= k <= 31 -> 1 <= mask_upto k < 2^32 /\ 2^k <= mask_upto k.
Proof.
  intros Hkk. unfold mask_upto. rewrite Z.pow_add_r by lia. change (2^1) with 2.
  assert (1 <= 2^k) by (change 1 with (2^0); apply Z.pow_le_mono_r; lia).
  assert (2^k <= 2^31) by (apply Z.pow_le_mono_r; lia).
  change (2^32) with (2 * 2^31). lia.
Qed.

(* [comment removed for export] *)
Lemma put_meta_wr8_comm mt r q v st : put_meta mt r (wr8 q v st) = wr8 q v (put_meta mt r st).
Proof. destruct st; reflexivity. Qed.
Lemma put_meta_zero_hdrs_comm mt r p size : forall k i st,
  put_meta mt r (zero_hdrs p size i k st) = zero_hdrs p size i k (put_meta mt r st).
Proof. induction k as [|k IH]; intros i st; cbn [zero_hdrs]; [reflexivity|]. rewrite IH, put_meta_wr8_comm. reflexivity. Qed.
Lemma rec_zero_hdrs p size q : forall k i st, get_meta_rec (zero_hdrs p size i k st) q = get_meta_rec st q.
Proof. induction k as [|k IH]; intros i st; cbn [zero_hdrs]; [reflexivity|]. rewrite IH. destruct st; reflexivity. Qed.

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
Proof. repeat split; reflexivity. Qed.

Lemma smg_rec_mt : get_meta_rec stF mt = sm_rec.
Proof.
  unfold stF. rewrite (st_model_eq_rec stT sc cnt ai ml mt p SC CNT REC P0).
  unfold stFin, stE. rewrite rec_set_active, get_meta_rec_put_same. reflexivity.
Qed.

(* [comment removed for export] *)

Lemma smg_active c : active stF c = if c =? sc then Some mt else active stT c.
Proof.
  unfold stF, st_model. cbv zeta. rewrite active_set_active. destruct (c =? sc); [reflexivity|].
  rewrite !active_upd_meta. reflexivity.
Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)

Lemma smg_stride : get_stride sm_rec = if (cnt =? 1) && negb (ml =? 0) then ml * 4096 - 16 else 16 * size_class sc.
Proof.
  unfold get_stride, sm_rec. cbn [m_last_idx m_maplen m_sizeclass].
  replace (cnt - 1 =? 0) with (cnt =? 1) by (destruct (Z.eqb_spec cnt 1); destruct (Z.eqb_spec (cnt - 1) 0); try reflexivity; lia).
  unfold UNIT. reflexivity.
Qed.

Lemma smg_slot0 : 0 < get_stride sm_rec -> (s_slots stF) !! (fst p, snd p + 16) = Some (mt, 0).
Proof.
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
Proof.
  intros NE. unfold get_shadow. rewrite (proj1 (proj2 smg_proj)). unfold hdr_havoc, upd_shadow. cbn [s_shadow set_shadow].
  rewrite lookup_insert_ne by congruence. reflexivity.
Qed.

Lemma smg_shadow_p :
  get_shadow stF (fst p) = mkShadow (r_cells (get_shadow stT (fst p)))
                             (<[snd p / 16 := hav_add 12 (s_tick stT) (default [] ((r_hav (get_shadow stT (fst p))) !! (snd p / 16)))]> (r_hav (get_shadow stT (fst p))))
                             (r_havp (get_shadow stT (fst p))).
Proof.
  unfold get_shadow at 1. rewrite (proj1 (proj2 smg_proj)). unfold hdr_havoc, upd_shadow. cbn [s_shadow set_shadow].
  rewrite lookup_insert_eq. reflexivity.
Qed.

Lemma smg_group_p : (s_groups stF) !! p = Some (mkGhdr (Some mt) (Z.land ai 31)).
Proof. rewrite (proj1 (proj2 (proj2 smg_proj))). apply lookup_insert_eq. Qed.

Lemma smg_groups_inv b' gh : (s_groups stF) !! b' = Some gh -> (b' = p /\ gh = mkGhdr (Some mt) (Z.land ai 31)) \/ (b' <> p /\ (s_groups stT) !! b' = Some gh).
Proof.
  rewrite (proj1 (proj2 (proj2 smg_proj))). intros H. destruct (decide (b' = p)) as [->|NE].
  - left. rewrite lookup_insert_eq in H. inversion H. auto.
  - right. rewrite lookup_insert_ne in H by congruence. auto.
Qed.

Lemma smg_groups_old b' gh : (s_groups stT) !! p = None -> (s_groups stT) !! b' = Some gh -> (s_groups stF) !! b' = Some gh.
Proof.
  intros GN H. rewrite (proj1 (proj2 (proj2 smg_proj))). rewrite lookup_insert_ne; [exact H|]. intros ->. rewrite GN in H. discriminate.
Qed.

Lemma smg_grp_hdr_cov off : snd p <= off < snd p + 12 -> grp_hdr_cov stF (fst p) off.
Proof. intros Ho. exists p, (mkGhdr (Some mt) (Z.land ai 31)). split; [exact smg_group_p|]. split; [reflexivity| lia]. Qed.

Lemma smg_grp_hdr_cov_old q off : (s_groups stT) !! p = None -> grp_hdr_cov stT q off -> grp_hdr_cov stF q off.
Proof. intros GN (b' & gh & Hb & Hf & Ho). exists b', gh. split; [apply smg_groups_old; assumption| auto]. Qed.

Lemma smg_conc q : conc stF q = conc stT q.
Proof. unfold conc, get_region. rewrite (proj1 smg_proj). reflexivity. Qed.

Lemma smg_meta_slot q : meta_slot stT q <-> meta_slot stF q.
Proof. split; intros H; (eapply meta_slot_same_areas; [| exact H]); rewrite (proj1 (proj2 (proj2 (proj2 smg_proj)))); reflexivity. Qed.

(* [comment removed for export] *)
Lemma smg_ret_span rid' S len :
  (exists g b, active stF sc = Some g /\ m_mem (get_meta_rec stF g) = Some b /\ rid' = fst b
     /\ S = snd b + 16 + get_stride (get_meta_rec stF g) * 0 /\ len = get_stride (get_meta_rec stF g) - 4) ->
  rid' = fst p /\ S = snd p + 16 /\ len = get_stride sm_rec - 4.
Proof.
  intros (g & b & HA & HM & -> & -> & ->). rewrite smg_active, Z.eqb_refl in HA. inversion HA; subst g.
  rewrite smg_rec_mt in HM |- *. cbn in HM. inversion HM; subst b. split; [reflexivity| split; [lia| reflexivity]].
Qed.
End SMG.

Lemma Zle_1_nonneg' x : 1 <= x < 2^28 -> 0 <= x /\ True.
Proof. intros H. split; [lia| exact I]. Qed.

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
Proof. exact (smg_proj stT sc cnt ai mt p). Qed.

Lemma sm_rec_mt : get_meta_rec stF mt = sm_rec sc cnt ai ml mt p.
Proof. apply (smg_rec_mt stT sc cnt ai ml mt p); assumption. Qed.

Lemma sm_active c : active stF c = if c =? sc then Some mt else active stT c.
Proof. exact (smg_active stT sc cnt ai mt p c). Qed.

Lemma sm_ml_nz : (ml =? 0) = false.
Proof. apply Z.eqb_neq. lia. Qed.

Lemma sm_stride : get_stride (sm_rec sc cnt ai ml mt p) = if cnt =? 1 then ml * 4096 - 16 else 16 * size_class sc.
Proof. rewrite (smg_stride sc cnt ai ml mt p) by assumption. rewrite sm_ml_nz, andb_true_r. reflexivity. Qed.

Lemma sm_slot0 : 0 < get_stride (sm_rec sc cnt ai ml mt p) -> (s_slots stF) !! (rid, 16) = Some (mt, 0).
Proof. intros HS. apply (smg_slot0 stT sc cnt ai ml mt p); assumption. Qed.

(* [comment removed for export] *)
Lemma sm_cell_read off : 0 <= off -> cell_read (get_shadow stF rid) off = if off <? 12 then Unknown 0 else Known 0.
Proof.
  clear ML0 P0 SC CNT AI ML REC HrT Hk0 GNT.
  intros Ho. unfold get_shadow. rewrite (proj1 (proj2 sm_proj)). fold (get_shadow (hdr_havoc p stT) rid).
  apply cell_read_hh0; [exact SHT| exact Ho].
Qed.

Lemma sm_cells_none off : (r_cells (get_shadow stF rid)) !! off = None.
Proof.
  clear ML0 P0 SC CNT AI ML REC HrT Hk0 GNT.
  change rid with (fst p). rewrite (smg_shadow_p stT sc cnt ai mt p). cbn [r_cells]. unfold p, get_shadow. cbn [fst]. rewrite SHT. cbn. apply lookup_empty.
Qed.

Lemma sm_hav_none off : 16 <= off -> (r_hav (get_shadow stF rid)) !! (off / 16) = None.
Proof.
  clear ML0 P0 SC CNT AI ML REC HrT Hk0 GNT. intros Ho. change rid with (fst p). rewrite (smg_shadow_p stT sc cnt ai mt p). cbn [r_hav]. unfold p. cbn [fst snd]. change (0 / 16) with 0.
  rewrite lookup_insert_ne by (Z.div_mod_to_equations; lia). unfold get_shadow. rewrite SHT. cbn. apply lookup_empty.
Qed.

Lemma sm_havp_none k : (r_havp (get_shadow stF rid)) !! k = None.
Proof.
  clear ML0 P0 SC CNT AI ML REC HrT Hk0 GNT.
  change rid with (fst p). rewrite (smg_shadow_p stT sc cnt ai mt p). cbn [r_havp]. unfold p, get_shadow. cbn [fst]. rewrite SHT. cbn. apply lookup_empty.
Qed.

Lemma sm_shadow_other q : q <> rid -> get_shadow stF q = get_shadow stT q.
Proof. intros NE. exact (smg_shadow_other stT sc cnt ai mt p q NE). Qed.

Lemma sm_groups_rid off gh : (s_groups stF) !! (rid, off) = Some gh -> off = 0 /\ gh = mkGhdr (Some mt) (Z.land ai 31).
Proof.
  intros H. destruct (smg_groups_inv stT sc cnt ai mt p _ _ H) as [[E ->]|[NE H']].
  - unfold p in E. inversion E. auto.
  - rewrite GNT in H'. discriminate.
Qed.

Lemma sm_grp_hdr_cov off : 0 <= off < 12 -> grp_hdr_cov stF rid off.
Proof. clear ML0 P0 CNT AI ML REC HrT Hk0 GNT SHT. intros Ho. apply (smg_grp_hdr_cov stT sc cnt ai mt p SC off). cbn. lia. Qed.

Lemma sm_grp_hdr_cov_old q off : grp_hdr_cov stT q off -> grp_hdr_cov stF q off.
Proof. intros H. exact (smg_grp_hdr_cov_old stT sc cnt ai mt p P0 q off (GNT 0) H). Qed.

Lemma sm_conc q : conc stF q = conc stT q.
Proof. exact (smg_conc stT sc cnt ai mt p q). Qed.

Lemma sm_meta_slot q : meta_slot stT q <-> meta_slot stF q.
Proof. exact (smg_meta_slot stT sc cnt ai mt p q). Qed.

Lemma sm_rdv o : rdv pans_mem o stF (rid, 13) = 0.
Proof. clear ML0 P0 SC CNT AI ML REC HrT Hk0 GNT. unfold rdv. cbn [fst snd]. rewrite sm_cell_read by lia. reflexivity. Qed.

Lemma sm_stride_mod16 : get_stride (get_meta_rec stF mt) mod 16 = 0.
Proof.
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
Proof.
  ltac2:(KReplay.run1z (kr_t_ASlot_M4P ()) [] "#+Klp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10Q10g000NS11g000iS12g001ES13f1O2S14g001cS15f1g002?S16g002\S17g003:S18g003_S19O1O1S1:Q17Q18!s%1!sB&;O1S1<O1S1=O1S1>O1S1?O2S1@O2S1AO2Q!tM$4DS1Bf2!so$!sY$CO!s=$aS1D!s;$!sd$Eg005>S1Fp,2scO!t|$G!sO$6IS1H!uP%6cS1Ip,2r0O1f2O3Q!s?$f3Q!sp&8!s%7>O1!s$/S1JO1S1Kp,2mlO2S1LO3Q12Q1Bf5!sk+g007iS1M!ue/N!s,%OO1S1PO2f4O2Q15Q1GQ16Q!vG,M!u\&QO1S1RO1S1SO2S1T!uB$8NS1UQ11!u/%p,3cnt!s_$9O1O3S1VQ15f6Q1BQ1Bf7Q1PO2Q1KO2O2O2!s]$2!sB$DQ1G!sc%O2S1WQ1EO2S1Xf6!ta$!sg&X!s`$S1Y!se%g008hS1Zp,3stTp,2m!sc$[g00:7!w;$p,2SC!t6,!td%Q!wX0\!s@$!s8'!sJ$M!s%F!v`&]!s,%^O1S1_!w\3`O1S1aO2S1b!t{$;MS1cQ10Q1L!s+$!xq&;kS1df0O1f0O3i202ndpB0120Q!sT$g00=7S1eg00=WS1fQ1LO1S1g!wj18!td/hO1S1iO1S1j!w,%!t;&!vc$Lf0O2Q1LO3i211z!t9$1S1kg00>4S1l!s{$!{[$m!x{$3Q1:O2S1n!vG$3!sB$!s?'@O2pB1!}`$o!s/'p!sN'!s\$qg00>\S1rg00?8S1s!t,%f1O3pB0000i222Ha!tT$2S1tQ1qQ1r!si'!t--upB1!sI$vQ!tr&!uo+!wK&wO1S1xO2S1yQ!t|,x!t|,!vN%!sH$z!t#,{!s/'|!tJ'!tr%x!tr,!tl'}!tl1!sk+!ti'~!ti'SO2S20!tT-S!tT,T!tI+21!s/'2!tI1S!tI423!tI1T!tI224!{Q$!{O'3!{5%2S25Q15!s3$!vN-i!z_&26O2S27O2S28Q11Q25Q27!y@'DQ1f!#3W$1!}+%29Q1gO3S2:f0!sQ%f6g00?\S2;g00@6g00@\!xh'O2Q1neS2<O1S2=Q21f9Q!s3%>Q1{f<!s3&?Q1o!{J%A=S2@g00A]S2AO1g00BIS2BQ!s3'iS2CQ10f1O2S2Dg00CGS2EQ10!sE$CeS2Fg00DIS2G!s;'E4S2Hg00ESS2IQ2Ig00F3S2Jg00FSS2K!tG%G>S2L!s1&aS2M!s1%HDS2N!v#$9O2S2O!}w$HgS2P!s;$!v/$QO3g00IJS2RQ!s^$Q!so$Q2QQ2OO3S2SO2O4g00J1S2TO7g00JQQ!tn&Q2JO2S2Ug00K3f0f2Q!ve$KeS2Vg00LES2WO2Q1HQ!s6%ef0f2O2Q2WO3dg00MQ!tW$3f1O3O4S2Xi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!yw$6!#3%,DQ1ff0!xd&Q1f!s8$Kf0O2S2YO!zW$1126f0!y4&i277__arith!t$$7i286__sat6!s6$8i29!s6%4!s6$9i2:!s6%2!s6$:i2;2H!{O%;i2<1H!s1$<f1f0O2n200100001012!s/$00i2=1a!sb$=i2>!sr%1!s6$>!sx'?!s<%3!s6$?!tF'@!s<%5!s6$@!tl%Q2:g00N0S2Z!x&$9!#6+1Q1ef!x_%!#64%!#6/$!#7B$!{T$kQ1mQ1pQ1tQ1vQ1yQ1|Q1}Q1~Q20Q22Q23Q!}U'!|v6!t2%3!t'&!|i'Q!|B$Q!|;$Q!|4'Q2@!{u$Q!{}&Q2DQ!{i&Q2F!yo,HQ!{U$Q2JQ!{K'NLS2[!si$SQ!{%&3O2S2\O3Q2RQ2SO4Q2TO7Q2UQ2X!yY%!yM%!yD%!y<4BQ2Y!u,%2Y!y%4!xv%!v~%!wB%!w^%!xR%!xMC!xH%!x>/!x4/!x&01e!ww$K!}T$No!#4a1O6Q1gf0O!zF%<g00OOS2]Q1gg00OmQ1jO1!s`$PKQ1gQ1j!x7Z!#79$jO2S2^!x/>!x+2g00PnS2_!w{&!x6FQ2\g00QLS2`!x3'!tC$a!x'BQ2^f!vt%7S2b!w]P0!w]WO3O6!y>'dQ1LO1!{B$ef9f5!s@-f9O1f9O3Q1cg00R3S2cg00S:!#C@%3cntp,2ai!xA$p,2mtp,1pO6S2dQ2c!#Au'TNS2ef!vO$V!s8%UY!#E]12S2fg00V6S2gf;Q1EO2Q1Gn!uY'20000S2hO3i2A1m!v#$A!~?&!sz$Q2fQ2gQ1D!tY$!#5o%EO2S2i!sn4!|2+f0Q2h!#35'2fQ2V!st$H!s}+f0Q!sg7!sB+gf<!tz9O3f0!#3{^2iQ2gfC!u:&j!#3}B!vs$VSS2kQ2Ag00W3S2lg00W_S2m!sD%XHS2n!s1%Y1S2!#=j%YR!wF+pg00Z0S2q!s@%ZYS2rg00[8S2s!sH%tO3Q!sE$Q2sO2S2uO3g00[WS2vO2!|K'O3!|M-\CS2w!sW$CQ10f2O2S2xf1Q!|b&O4S2yQ!#>b+\aS2z!|l9!}'@!#>E$8!uA+{!#60/g00]ES2|Q2I!#7,D]gS2}Q!#>g+OQ2QO3!~''!wT$~!#78%!sM%{Q2~O3S30!t<&O8!#7H@i2B4__x2!s4$B!x'%!zM&1Q2Y!#Pn&!{4%f1!{1,Q2gf!{;&3!#=z$!#E3&6!s+$Bf0fJ!{e$fFO!tG%7!#3P~!#3P$!#<H_GQ1G!#<@y!x-'~!#Co$32Q2RQ32!#<3RDQ1Ef0O2S33Q33!#<5+!#QX,1!w1~!w10i2C1bn0112C0102010!tI%CQ2eQ2d!|P$^JO6g00_dp,3stF!#Sx&34g00a1S3!#8++2eQ34O1S36!#6@-f:!#4~:!#6l&h!v6$!#L3$!v9&7!#U|,EQ1Df!#Vc%O2O2f<!#U3+Bf=Q1CO2S38!#R@$1Q15Q2gQ2gf0!s@$f=O2!#S<,^O1S39O2S3:O!#S&$!t3%BQ33f>O2!st&;f1O2Q15f1!#Z/3J!#UD,3<O2S3=!|G%i2D3off!x>$D!#WS$O!}J%1g00bK!#:>2g00bmS3>Q1VQ2fO2!#8}%!s7%!vp%!vh'f1Q2gf?!}a&?!vj8!v^&!sW&!~:$@!#;<93@!v`-!w#%Q3@!w$-!sF/fA!v2&AQ!s^+!w%&Q3@!w&%AO2Q!vo7B!vo+B!tf&3Q2gfA!u?&C!u?52Q!vm'!vf1i2E3STR!s;$Ef1!vA03?!yb+!#[4'!yg,Q3!tO$D!ug4Cf0!uc$A!uc/B!t~&!s]%!uc1C!uc%B!uc:C!uc+FQ2gfB!u[$!uG8S3G!uJ%F3cnt!y9$FQ!#_7%VQ15f@!#^y%A!#^y0S3H!tx'X!wj%!sQ$Y!sB%IQ11Q!u^7!z1,!wq'!tM$f9!t?,A!t?&B!t?3J!sJ,B!sJ&C!sJ/S3K!z9-j!yn52j!tM0!#`#,BfD!vN&L!s`,!w3'2j!w3%D!w3:E!w3+MQ2gfD!w3=!tt%Nf0!u=&E!u=&F!u=1Og00cPS3P!uB'gfF!ze&QO2S3R!vv4Q!uO0FO2S3S!uR,G!tm&TQ!sf%U!yb1Q!uU%G!uU&S3V!uX3H!uX+WQ2gfG!uX&S3X!u[2S3YO2S3ZO2S3[O2S3\!#LA\!un$N!un&]O2S3!#LK=p-!#?P$0Q!#DS&ckS3_Q2m!s:$n!s+$p!#Cf&r!s%$s!#66$`O2S3aO3S3bQ2uO3Q2l!s]'uQ3aO3Q2v!x>$!#D13Q!#D+%!s+%xf2!#D$+!#D4-!#=h+!#D+VOQ2R!#Zv,!#D;$;O2S3cO3S3d!#>2'!#D0&!t38g00dWS3e!tOV!#DJ$!#L8'3fQ2`Q3c!tF&S3gg00e;S3h!sk7f4O6S3i!tn/!t;@~Q2`!#ER&O!#ER%j!#ER'!#ETB!#EL$i2G4__p!#\H$G!y0,!#M+&!#\>$1O2!#:I+!uT%f!{:$kf3O2S3l!#7Y&1!#cq,!#Ej1!s+$Gf0!#cj$mlQ1zO2S3m!#E~$UfQp,2MLO!#[6$7S3ni2H!#[I$!#B/$H!#A7,?!#B/S!#B%;!t&%Q3PQ3SQ3[!}9]!#3f']!#3f/NO2S3o!#FWy[!xv'!{Y$3jQ3fO3O3!y-$O!#F_L!#8E-gf!#LK$!u;00!xE$126f0fU!#Fe&S3p!w_~!w_/UQ3Z!w_^fO!#77%qQ!#5r$r!#SIB!wX5y!#4G`[!}['!#3#$PO2S3s!wo&{!#4D3!sqO!uO$tO3S3uQ2`Q!#Q3K!~]%!~L'!vE$!tg%!#Gh$!s7$1!t,&v!~71!#Pu-UfVfP!#Pr&S3w!y$~!y$/VQ3Y!y$1lQ1:Q!#J@$x!#r&+39O!#r&&3:!#r&'3y!s/'z!#r&/39!#r&33{!#r&/!sk,!ux$2S3|!zKN!#A['gfP!|s&CO2fQ!#?3'}!zW;3yf?!#q<$3~!zd}Og00e_S4!y|+!s+%{Q!zj%QO3!ziQ}!s+,3jQ3tO3Q2{O3Q40g00fFS41!sG$!{/%:O2S42g00fiS43Q1^O1O3S44!#<&&45!{9Q5f!#kw$!{,$!#D`+!wL01!wL-2!wL&!{M8YfXfB!{M'i2I!#:7$!z\%I!{Z~!{Z&i2J!t@%!s6%J!tF%!vv$X!#5oY5f9Q3<O2S46!#5dC1!#DX%!#Ct+3a!#C}&tg00gGS47!#^s$h0S48!sZ$EO2S49Q2uO3S4:O3S4;!#DM%!#DKB!#D:$f3Q2xO4S4<f!sF2CQ10f3O2S4=f3!#aw,4>!s5/!#Dzb!{h-32!#Dz&hO2S4?O3!{3$S4@!#B`,!sG%QO2S4AQ2~!|:+S4B!#EFA!tWA4AQ!}G24?!}G[O!sq$!|~$3<O!#^A&S4C!#D]LK4__x!#jG$!sz$!#97,!#Lo%1!#Lo&4DQ3!#Z,%3!}A&2!}A2f2!tW$!#Db?Kf0fWfXf@f?fA!#DN&!}&~!}&+L4Hoff!sx$L!s+$DO4!s$%i2M1X!s9$Mi2N2_!#{L$N!#u}>!te$0O1!#Gl&X!#Wf$5fA!#U_&4E!sB,BO2S4F!#Tl%YO2S4GQ!#Rj$!sE$DO2S4H!#Rt%!sE$IQ3PQ3RQ!#PSZ!#P>>Q3n!#3},!#c_'!w5R!w/<!t&%!#HPa!#H1?!#F#%!u6~!u6&!#F#\!#Ej?!#B5%!u6~!u6&!#B533xQ3zQ3{Q!#@vN!#@U>Q3~!#W$$!#Py,!#9Z0!#W/0g00hY!sF$hg00i:S4J!sB$!#:9$EO2Q19!s4'3O2S4KO4!#tJ+!#Wb$rQ3`O1S4LO1S4MO1S4NO2S4OO3!t8'!sT$4LO2S4PQ3bO3O3S4Q!#;5+4:!s/'7!s+$9Q4OO3S4R!s='P!#;^,tO3!s$%!#XZCx!#:x+CQ10f4O2S4Sf3!s5&5O2S4T!#:hd!#:8$!$>p%2S4UQ2RQ3f!#X[HQ!#XV9!#Wi97O6S4V!t_H]O2S4WQ!$%V+aO2S4X!#:3'Y!tjE!#;4F!#FH-L!s+-~Q4WO3S4ZQ4UO3Q!#wr$!#<@6!#\wk!z4$[O3S4\!wBa!tJA\!#Pd/S4]!wr;8O6S4^!tT-45O8!s$'!#>LF!#>D$i2O4__x4!s4$Oi2P4__x!sN%P!s+$Gi2Q4__p!#pc$Q!~[9!#\_$!#Vu+3S4_Q11f6Q12f5!y3$!#>p&!#?P$1D!#w:%6!$L;&E!#?@,H!$Mo+Kf6O2S4`!#]X+3f5O2f:!#J'15!#F2%a!#J-$6!#J-2!s+;!#@<1!s+$O!s+$P!#^2$!s+$Qf0Q15fYQ1@O2S4bQ1\!#y0+!$/\%3cntfYfXfIfOfBfTfWO<!w<$7i2R7!$;A$!#7y$R!#8_~!#8_$!s+$!#LJ$RQ!#K0]!#J~>!xy:!#8Y,!#7+7!#8+-4NO1S4cO1S4dO2S4e!sS'!#7B6!#7e'!#7K+!#7OG!s+$4=f2Q4S!#h~$!#KV3!yz$ff6!#iM,6Q!#7dH!#J?a!$-b$!#7v'S4g!#3]Y4^Q!#6sc!#Kt4!#5\$4Z!#UQ$!#6eo4A!up$d!#6L~\Q2`Q4?!v{+h!#6L:9O6S4!#l'-!#Ml$!#6NT!#6F$!#6>$i2S4__x!sF%S!#6L$!#6D?!#NI03!#NI%Q4aO2Q!#6O$8Q12f6!#6O,8!#6O27!#6O;9Q!#6E08!$'\&5f6!#O/6!#61ZS!#674X!#67%jQ1\fW!#69+fX!#6;-@f?fHfNfAfSfVO!$/l$7!#6&~!#6&&!#P26T2X!#;9$Ti2U2X!#pr$U!t>+1!t5$!#P37!sD-2!s/$!s'$!uZ&1O!x}%Ei2V2E!s|%Vf!$;=$i[Q1VO1!$&B+1GO3Q1UQ3HQ!$#O$!#q_$1GO2S4kQ!#{b/WO2S4l!$&6,3!sO%Q!#{H-1!#{g%4m!$&/23F!sT%!#}a8f9Q!$#{'!$#b$!tM+4l!$#E,3L!tB24m!$#323M!t7?S4n!#~r$3O!#L9d!tu2PO!$%<,!#~I$!t|5!#fM'4o!}F3R!}F'!vG?!#MRK!#f}3!#:,$D!#|>Mg00j4!#8[8gO6!#6OB!#9`[!#6q?!#{{$!#F?,p!#6q:3O6S4q!#6q,3i!#6kK!#6E4!#{8&!#EW&g00jX!wh%!$B4'!sC+Q3lf5!#52?!#4l,!y[1X!y[/Y!y[:Y!$/f9Z!yXFQ12!$9j&?O2S4r!#3?%IfCp,3CNT!$S'%!#5o$!#i5P1!#_1V!#5{&!t<%012N!s+$M!#^nG!#^U$4FQ4GQ!~9$4HQ!#^,$!vs/FO2S4s!#3J&T!#57%t!vr0!$1''4u!#3P&W!sO&v!$0j24wO2S4xO2S4yO2!#FxYk!#FxI!#XG+u!#Fl'g00k5!sC$u!#Vz0P!$0G%u!#F8$!sA1!$0Q$m!s4-!#F^A!#s8C!}x^!$#h&S4zQ!$-U0!#EmP!~^<5O6S4{!$/VP!$I/'!#BsO!#BS7!$/5/0O2S4|f!}5$1Q3k!#Ax$!#<[$DQ1Ef2O2S4}!$/FB!#3;'4rQ1b!}}'!#@{'L!}w6!#aM~J!|v$sQ4y!$&^[4lfN!#:t<!#sj/!#:n8xf1Q4=O4S4~!#r0f!$/Q$2Q2{O3S50!#KX%`Q4UO!#pZO!$0J&50!sf2!#IbNQ!#I,2D!#pP'E!#z2%!#B~+!#Hn&1O2S51f!#>l$3!#zP6!s+$Kf0fU!yX4@O4!yR~!yR5tQ4x!yR\3qQ1G!ySF!$%?q!$/q$!$UM+{!#ws+52!y5+52!$02XCO2Q5!$03%3vQ!~r0!$#Z,!wz-VfS!$Y}/!w|~!w|&uQ4w!#Gdd4o!#lwO!$#J1!#ZK'3aO3S5!#ks't!$#:$54O!$#5<!#:uZ3i!#fWD`Q!#hs'!#:r\]Q!#:WM!$/n-2!$/n/Q!$/F'!#:mef2Q12f0!#Uq'!#U<&2O2S55!%2O&!#Om$4}!#dT$3!#dT8!#:t;bQ1\fY!{B-OfW!#:l/!#c`~!#c`94v!#c`~!#c`$!{B3!#bs&53Q4;!#C&'!#b`;!$/'-!$/E'4=!#rzc!$-@$4Z!#_$`4{!#aoG!sd;!#_9;6O6S56!#_95!#_3Q!#^q:2Q4DQ4}!{R$f4Q12f3!{c43!#ly%15f3!#]y<!#]g6!{\-j!#l\/!$-J%NfVO!zV%!#]8~!#]8=!s4$T!s+$!#]+^B!#\z$W3N!#\{%Wf0O1i2X1ri2Y1ei2Z1nn10212C12X!sd%12Y1112Zf2!$J,%C!s+$XQ36f0O6!wF'EQ36O2S5!$g>2Q36!%>?'58O2S59f;!w},Bf<!#<V$36O!#]U036!#]U$5:f<!#Si9=O2!sc-!#Si:1Q!tc+59!$hi,38!tC25:!sx$!#]V-;!t%=Q11g00k^S5;!$k>,p,1pp,2r0Q13f>!v=&!$gP/!$k:%=!$fx8!#f2$5!$Pw,!vu%<f=!#\e,!uG/?!vk/@!vk75:f@!v`:A!v`D!t7,!$hA+3A!t05!$h/13B!sy;!uV$!vQ<B!vQ;!$hY6!vJ-5<fA!v?-!u$%B!u$,L!u$5!#c24!u$>!v}%E!v}:E!v}:F!v}@!v$AF!yS>E!ySE5<fE!v/13T!u/5H!u/:I!u/D!si+I!si:J!si>!upAJ!up>I!upHI!up/!tw'K!tw:M!tw>g00lmS5=p,2ai!#hsg1!%CN%aiO2S5>Q12!t&%39O!#gyHQ!#@573aQ!#H5w!$-?F!#\+'5?!#HbF!%%z'3fO3S5@!sd+A!#@#[!#J'C{!$4',?O2S5B!#J64!t&:!uKJ!$H9$9O2S5C!t&+!#IaQ!#]G23f0O2S5D!#Ic$!$Q|$!$h@'5EO2S5F!}D$f3Q12f2!uR$!#3^%5!s8%!ym%!#Ij@!$EC%!t$%!#=C+G!%7S0AI!#]h%!$Hf%i2[!$-g$3!#@Y$[i2\!s7&!#A\$\i2]!s7&!sY%]i2^!s7&!v$%^!#ArNi2_!sc&!%E7$_!si%i2`!s=&!vv%`!t9'a!s=&!#Ky$a!ta'b!s=&!#BR$!%;}$[!#5%%!#a]-g00nKS5H!}a%!$LK$Q!s5+!#{%$5IO2S5J!s\$6Q1:!~5+K!sP,O2S5L!wZ&JQ5L!#5Q@O!#;E;]!#5JBN!#5J,!t8%5=Q2g!%;z35M!$_54!u/+NQ1nQ5>Q!$_/$5K!$_/'5O!s/'P!$_/-!s_$!$_135Q!$_1/!sm,!z-$2S5R!#6=`Q5MO2S5S!up$M!#69G5OfB!$_=$5T!$kRE!#M,Pz!#3$F!#3y'S5U!#3|D!#6vF!$rn&!#6F$V!t,+W!sdA5V!t]$!#4T-!$mPE1Q4|!#Vs%?O2S5!#ur,3Q!#4:$Y!wV$E!#3z2!%Ja%!#3R$3CNTO!}w%7i2c!}C%4!#Jw$c!}C%!}`%!}}%!~B%!#MyS!~z&!s+$`!sp-a!t&-!~Y&i2d!tS&!sg%d!tY%!~p6Q5HQ5MO1S5ZO2S5[!~o$Z!~h$O2S5\!~e+!z]&]Q!sO%^!~\&\Q5^!~\AT!#A/=S!#A/GS!~c/!t?%!#9J/f!$lc'2gf!#i5$2g!s;%!~I,_!sF&2f0!sF%!w9$!s]$f!#\R%`!sR%Q5`!sR&4!%Wl$g!sG%!sr'g00oUf2!sg$3f1!w|0!s-%0i2e1p!xI$e!s+$A!s+$Z!u-,5_!yZ$e!s+$A!s+$Zf0!%8?&B!#Bx%!#55+aO!%8\'BQ5M!sA/bO!#8,,10<!wr$aQ5b!$mk%!w~%cQ1nQ5S!#5Z&]!v7,d!s/'e!$mc/5M!#5X4f!#5X0]!#5X2g!#7'/5NQ5PQ5QQ!#5p[n!#5UBQ5TQ1ofE!#5[%hQ5d!#5X4!%QlPQ40Q4!%ATB!ti$!s1$7i2f!|y&!sH%!%]j$!~T~!~T=!s+$!~I&i2g!te&!#4F$g!s+$fQ5cQ5eQ5fQ!wst2!z4%!#:RD!w{%Q!wt$!#Iq,!#pRS!#G]<!#HC0!#vEE!#9e$Q2`!s7&5@!%#q$!#vPSG!#iG1!#FI$2!$q}%!}k'Q1BQ!%L2$!s8,!%$=+!#FP=5>!#F=2!#vM/!z:~!z:O!s+$!z/&O5!tp&<!y8$!#EA'!#9<$ieQ5iQ3P!#95=X!#95=W!#95:S5j!#98/WO2S5kO2S5lO2g010c!t=<Q1cQ2cQ!%ZV&g!#5P$mg0137!$@4$14=S5ng014_S5op,1pO2S5p!%Y5%AQ2;Q5mQ5pO2Q34Q!%K/$cg015dS5qg0168S5rg016VS5sg016oS5tg017MS5uO4S5vg018VS5w!%x{$O1Q5v!tY%9`S5xQ5u!tU$:BS5yQ5rQ5uQ!sZ$:VS5z!s7$sQ5tQ5uO4g01:oS5{Q5rQ10!tz$3S5|f0O6Q5nQ5u!%}e$2O3i2h1g!u8$hp,3HrTQ!tN&F!t;$;LS5}Q1HQ5v!s?-Q!tr,!$G~%HQ5q!tQ+g01;g!tS$=0S5~!s\,~g01>9!w?%!se$2!sg2og01?C!so&10g01?aS60O4S61g01@:!u],10Q60g01@[O6S62g01A9S63O4S64g01B@S65!u?-CIQ5oQ63Q!sD$C]!s4/D9!s4$1Q62Q63O4O4p,1pg01DY!vL$o!%PT%Q2]!#X--S66Q!t2&TO1O7!u@1!sv%g01E`!v%$FgS67!v%+!s1&!v_0rg01GoS68!sL,8!sL9I6S69!sL,9!sL42Bg01JAS6:!#4D$O2!u{$JaS6;!s^,;!s^3g01Klg01M7S6<g01N=S6=!sV'O1Q6<Q!s6&TO1!t=-!wp$OAS6>Q!sV1>!sV4HQ!|c$PPS6?!sS2?!sS2!#D,&!s$'g01QaO3O6p,3Hk0!#:r~Q13!$k_$6@!#:uN!#?kc2`Q2!$e<&S6A!#?n;6@!#?n&!#6m$!#7#,!#8O~!#8OM!vc%g01S9S6B!#46$g01SVS6C!#4D&3ridQ1!}i$DO3S6EO2e!wC&!sY'!#4i%6FO2eQ2;!{4$3O2!#7T01Q6@!t>+T6S6Gf0!#<B&012A!y@~!tI$5S!#A4W!#Tbn!$Jn0!sM96AQ5W!#@eI!#@_'1Q4|!#M}$!ua%Y!#@75Gf0Q!$H}&!#Rt%!$2V-!z\~!z\]!yJ,Q6GQ2dO1S6HO2O2e!#=T,!yz-5Q!yl%Q1?!ym~!ym'5Q5M!t8$!ym~!ymEqQ!#Z|/!#Z#B40!#[^+!y{Rf1Q!#Y{$5Q5E!w%&!y{6!#fE+!y{~!y{n5Q6H!uD$!yk:H!vX$M!yq&!#Dx-10Q6H!#Dx-!sQ,!%i+$6IO3Q!#VY$5M!vc$!#rd&6!%[O%6J!$$@$!$=V%!#K/+O2Q1dQ!&Bq'O1!{7&!&+_%fX!su,!sj+5bO2S6KO2S6LQ!&=a$!s\:6Lf0!sA+!|0}H!&Bh+5bO3S6M!#=?O1!%Q5]!${l$!#P?$V!#P?-!#bXE!$ZL&BQ!%Q%$!#Oo53!#bE0!%pm/!{L~!{L\6M!zF%!#kc&!zI-13!zI&N!y]%!#_a$fZ!y6~!y6'!z}%NQ58O2fg!#6GPQ1!#WD:!$O2h~!%|J,{O3S6O!$O2^!s+%\!%^H$6PQ!st4!$O@_!%t}$!#e&$!$O?,!x@$f!$O4Hq!y0&36f^!#W^~!#W^fQ5b!&6L+!#6R,!$,{$S6QQ6KO2fX!#F$%6L!s1&dfXO1fNO6!#6V+fUO6Q6I!su,fHg01UAf<!#L$~Q13ff!#>v~!#>vD5?!#Ee05?!#EIR5D!#EI$4!#>D715fp!#zR$6Rfpfn!#>F~!#>Fff@Q6:!#L=$O2S6SQ6!#Rf$xQ63O1Q5yQ!s:%64Q5z!#W00S6Tf1Q!#Wo+!#Z]$63f0!%hi$HQ5rQ!#[,&f2O3Q5|O3!t=+!t5;6Tf0!s|73!s|71!s|'1U!~['B!t?,S6UQ17Q1QO1S6VO2Q2g!#>w/!#SL$WO2S6X!$@R$6Y!#qk&!sO$X!$7/%!sA$ZQ6UO2O2i2i2H!&$&$ii2j3Hb'!s3$jf3!uPCQ!#Pn&!xM$4!u]76!u]6!s],2f1O4!uj+cQ5r!#Q`%5r!tDG0f3!tD99!tD%!vc3!t~/4O4O3S6[Q!vh$!vG'6ZQ6[!#R+$112ji2k2b!$F1$k!t_F!u3%f2O4S6\!tf78O2O3g01Vaf3f9f0!#Zt,f3Q13!vI%63f9Q66O3!#Oq$!sE%4!sE/:!sE$!uW>!tX&5!u[%]!u[5]O!$:D%!t'$6!t'&!&KK'0!udM0O4S6^!ud7>!xj'63f?!u$<\O3S6_!tp5_O!#ko0ji2l2b!#@\$l!tm?D!tZ7=!tZ->!tZ$g01X?!#9m&3!tN$S6`!|9'NQ!|W%!%=A$S6bO2S6c!|Z-a!|Z,!#Xu$!#9_{6c!#H=~!#H=/!#@n'P!wa$V!vS$!$+a+!sE$6P!#B1,\O3O3S6d!%]D$6e!#HlL2Q!w3/1Df!#\\$O2S6f!w:&g!}=&6f0Q36O1S6!&Ui%!#8:$!#8L,!#q@~!#q@N!{G/E!yi&i!u\'Q!yi&!&->$S6k!#7B/j!yf-6E!#Xl$!ss%6i!{~0!sB%!uO$!${k$jf7f0f4O7!uc8!$|}5!sZ$3f0f1!sZ&i!s:%!|i%!#5D$!sl-12e!sl%12Z121!s@%!s^/i2m2gh!s2$mi2n2b'!s2$n!#QI~!yZ$jQ6bO3S6l!|/~!|/1aQ2RQ!{MO!tw+g!#P{&Q!{+~!{+hQ6l!#X<%1j!u:%g01XYS6mg01YcS6ng01ZmS6o!#6d$!#8V$O2S6pf0O2g01\8S6qQ13!#Y^'1Q1cQ6mQ2VQ!sl$]B!t&$j!sT$]_!sQ$Q!sY&!&Qu16mQ1HQ6mf0!sG'O3i2o1c!t#$oQ2;Q6m!sA+2Q6nQ6p!t%'^iQ1j!zE}!&Z><!#np8!w?%!#4g~!#4gZ2O6Q6!#NM/H!vu$nQ!xT'!#CD,DO3S6rO2Q6kO2!w\,e!s[7|!#=l&!sM/0Q5D!#<h&BQ51!%3z+!#5Z$!#?m-5g01`FS6s!#_B%DQ1Ef3!#_@$EO!%lK&!#^[+Q4}!s^%Q6sf0!sJ3S6t!t,'D!&QW&6uQ!s<'f!$TS$5f0!sZ-f>!$:0%6sQ6u!sZ$g01`c!sf$!ys|g01aCQ1E!#IL%v!#ur~!#ur1~g01a_!#ut+!#uq<v!#uq~!#uqfO3O6Q4}g01bF!%01%O!&~;$3Q4}!x7$bhQ4}O1O6Q6Wg01cIQ36O1O6i2p2OF!t}$pi2q2O!$<R$q!s+$D!#:z~!zB$EQ6aO3S6w!#:z~!#:z/~Q2RQ6d!#:zREQ6f!#:z~!#:zqw!#:z&EQ!#LT+:Q5o!#V1%xO1S6y!#Js&x!$,7-Q6xO4S6z!#V90!s:${Q6^g01cjS6|!#KB1xQ6C!t,%p,2mtQ13O4O2S6}!#;b&g01e2Q2ZQ2cQ34!#uX%13Q!&hU$!#uX~!#uX'13Q36!#f7T!#]]T!z@D!&>U/!#epG\Q40!s[,!$PbF3!uj&f!&9%1f0Q36faO!$P5%!yH%!yZ-!{&~!{&P2dQ35O6O1Q6a!#=I1!zw-6zQ6{!#T['Q6rQ6jO4Q!z^06}!#=M&!s_=5|Q6X!s_95}Q1[Q!'5H%!&`N'6~!$Nc%6~Q1[!$NO&1fK!sG%1fOO4!$,'21!$,$%ghS70!{]%Q15Q!s2%!$RI%!{n&!{b0!{z-!$,7f!tU$Q2g!$_W-!$O,'7!tc'!t_'!|=G5dQ5h!$[?~!$[?940Q!&:Z$42Q43!'=:$3S7!&0_'73!$hPEW!$#nF!sz+!$ZoO5f0!vd&Q11Q5Y!$#u&@O!$Za3!wS,fO!}R~!}Ri!y[+70!$-h$7!%5'%74!uS&!$$-9!{j,i0S75!{j-5!{j~!{j@Z!$gt/76!t^&6!{eV!%0#$!%gx5!$sU1!&%^%MO2S77!%4x,u!%4oD!%4u%S!&ZV14=O!&$ka{!#:49!#q_P6Q!}%0!~ORpQ4V!sd\!$@XE!&[G+78Q!%}H/!t9n!%Tc$!#{r'S79Q!%o5/!$hae2{O3S7:!wr+!sa?7:!#4m3!%pY_!%8R%i2r4__p!#Cc$ri2s4__p!%5`$s!{m<1!$c2$2Q11f5Q1!&mO,!%US%3O2f7!s<,3f6O2f9!sM46O2!%4T-3Q2gf5f6O2S7;!}u&;!#6c2!s+;!%9h6!%pQ$!%9n%!s+$r!s+$s!%VN%!%#;%5!}w$<Q5IQ5[!$XX%!$2^$!$V\,fHfJfO!$x0-!#7,$!#8'~!#8'j5!#8'%=!vs&=!#8'Jj8S7>!#8',!s2$!'Ey%!#8'%!$G$~!u5%!$4y,5!$m|'!tR%S7?!#Vho!#4A]f!}|H3f!$g5/!#WT=7?!$NG~!$NGh!yw+>!yw&!&w2$Q7@!wf&!ywDkCS7A!yw-!s2$!'TK0OO1S7BO1S7CO2S7D!z:F!$nf$7CO2!&]P+!s4%5!s1$D!#3V&S7E!#It%!$nh-7C!$nh2!$ne/!se,pB1122!{Qmp!'\r$!&l@'!uc%!{HG7E!#@H$fHQ2<O1!#RP[!#I9lwO1!$if+!%2]f!t/27B!t/0!#ICRz!#IC&14Q15f1!w2&!#IB0!&&$%2ML!#I@&i2t!$ol%!%0{$!'Ov$!}S~!}S[i2u!tw&!u}%u!s+$t!}j-A!}j&F!}1&F!uy&!}j:U!}m/lLS7G!}m-!$Qw$26!vs+HQ10!s='17Q1_O1S7H!$+o,!$RS'3O3!}M'!~g&!s$%!#9U~!}&$U!s5&!$Ig%2scQ!tp2H!tl0F!#9g$IO2S7J!$;NS!%XN3!}Q3!&;G-x!&_^-f1Q4>!#J4b!&]?,!wl$!#FR&K!#G`B5?!#I=|4[!#;z&!%a20!$wDPgQ!%Xa-g01mX!sfO5?Q7KO7Q4V!#Gy+!#GwQ!%YE&B012r!#GX65f!w=%Q14!|T+f4O2S7Lf5!#G<34!#Gc&!}%$7LQ15f4!|k&f9!#G1?!%Ym=!#F}$f0Q7JQ4rQ7<!#Fg,!{d$f7f8!#F]-!&$R$!#?db1!#?d|!#4@+Q7!$_O%7M!#4?%M!#4;4M!~=%7I!#5;/OMQ3PQ5jQ5lfL!s1$7Q5kfH!$Gp~Q5<fe!#3Hc!#W>43_!&I@0!v0$NO1S7OO2S7P!%ma3!&mo$!'v#:!s%j7BO1!s$WS7Q!s5-2!u&&!&++'!u`/7O!sW%RO2!s>&7NO2S7SO3S7T!&+F4!un~!un,18!'uE&8Q1`O!u`>O1S7U!sGA!s$02S7V!uA&7T!v,'!'8t&7SO3Q2tO3S7W!up4!s^57P!sX$!vB=!wL$2!s],4e!s|<g01n<!s=$!&b2-!#N|+9Q4KO4O2S7XQ77!tk>XQ4P!w|>M!vw-8!'y_?MQ1Q!vmE!yq'!yh/RO1S7Y!w3%ZQ!vi6!v?,U!v?/ZQ4O!uP=!z[&YO2Q!wd?!#b6%cO2S7[!sP'!u|38!s%|M!s21`!v`D!s$K!vD+[Q!}M%!s$7!'@@I!&V%,7O2f4!#Ag,!'@Y1!#e@$Tf3Q4f!%s#Gz!#@_[2!#eMHg01n!#?t7O5!#y=K2`!#aC,8O8!#AuB!svA!&{N$W!$FW$7\!#gjO!t$F!$bw-4U!xT%!'6h7!t0W!&,m'!&g<$<O2O3S7]!#QH3R!#P?,!vLjs!u?p{Q2RQ!&iBK!#gT@!y7%]!srJ!#I:]W!#I:'i!#kN~!#JJ+!%{b9:O6!tN\78!tQBc!#k}+4U!%Bh/!tA\9!u?;;!u?1!|kIO!zG2!#m3+O!&^rc!s+$Si2v4__x!$MY$v!#LfH!s%/qQ1u!#_R&2Q1Bf!%yo$!'@l+!$m$%2f4O!$lh%Q15!$A8%9O2Q1T!sP'f9!'AO$5O!&_-&6!&nW%!$^H%!sK$;!$WT%!sg$<O!%sh,3f<O2S7^!'c-$!#N:/!s?$_!%w'&7^Q12f<Q!'uO$!${-01Q7_!&Y]$!u3&f;!&`K$!#nhC!s+G!#o4<!&`_-v!#OG74rQ3mQ6R!&&?,p!#]`&!#OX&foQ36fDfXf\fifjfkfmfnp,2ML!#Oi-E!y5$!$@}~!$@}`!&aN%w2AM!s8$wi2x2C!#\%$xi2y2C!$cT$y!#QKA<i2z2A!s^%zi2{2A!s^%{!s^E|3G18!sS$|i2}3G3!s`%}!s`+!&+n9i2~4GFI!&,D$~!sTD303GS!}@$30!sSE13G2!s3$31!sS=i323S2!u?$!%lZ%Ei332RU!s8$3i343SZR!s3$4i352MS!sx$5i363NDC!s3$6i372SZ!s2$7i383NDR!s3$8i393EML!s3$9i3:3LEN!s3$:i3;3!uo&3;i3<2RQ!s2$<!u4$0i3=3req!s9$=o").
Qed.

Lemma sm_ret_span rid' S len :
  (exists g b, active stF sc = Some g /\ m_mem (get_meta_rec stF g) = Some b /\ rid' = fst b
     /\ S = snd b + 16 + get_stride (get_meta_rec stF g) * 0 /\ len = get_stride (get_meta_rec stF g) - 4) ->
  rid' = rid /\ S = 16.
Proof.
  intros H. destruct (smg_ret_span stT sc cnt ai ml mt p SC CNT REC P0 rid' S len H) as (-> & -> & _). unfold p. cbn. split; reflexivity.
Qed.
End SM.


End CANSEC1.
