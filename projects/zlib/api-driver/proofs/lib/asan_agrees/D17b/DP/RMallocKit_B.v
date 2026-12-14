(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]









 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
(* tablify: table AddrP.v md5                                 , map                *)
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require Import F_malloc_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require Export MallocKit_B.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require Import RMallocRep RMallocTree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import STree Malloc MallocCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_RMallocKit_B () := KReplay.lz_vm "##alI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib4Step8rw_cellsC:!skT4D17b2DP5DPImg5pseg!sm_:RMallocRep4RCTX!sqi?rctx_head!u^%!ve83and00!w$9eq!s@49Datatypes4list00I!wHY5Cells4cell!t2/7Numbers7BinNums1Z00C46Stdlib5Lists4List2In!tg=prod00K!sFA1C5!s}&6ZArith6BinInt1Z2le!sB<3addK!t|?2!sD=8positive!sKI1!sKG3!{gZ3Arr6u64arr!shV6!yy%9!z$+7activesI45stdpp9bitvector;definitions2bv!w]/!v\4N02!t[g6usages!v8^5u8!v7j:unmap_seqs!sug8bounces!ssh>ctx_tail!#5\c!#3z,5rmrep!sri;rregions_wf!sxi9!tl$_ctx!svi=!sv%globa!v`k;!sz%area!sxj<!tt&roup!syqshadowK!#9N;1C!sA78eq_ind_rC;!tZ\<!tZ&Kit_B7CANSEC1?r!#=i&!sT%C<!t-q8CTXFRAME;rctxW_avoid!#8z;6of_natC!#;g^:!uD%sizeK!#A;:2!#;0;3nat!sEC1K!#=w@1I!#<m&9micromega:ZM!s1';!uk%!uN$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'!#?X+!su35eKind!#?`<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!w@8!sI22!sIE1!tbD3Op203K!v=A!z/=6option!tZ8!v?36!sJF3!x6<8B!sJ&!sH6!{C-CZ!sT$Checker_sound!}=9eq01!y,=bool!#Eg>!sF$1!tZA=!tZ0C!{u<4fin!#Ey@!#Fx<>pow_pos_nonneg!#GH=t!#GH<pow!#Jl74True00!s_<:pow!tG&!vh<:comparison!sp>7!sL%e!{9E7!#9xr=r!#G{$!sR%I!#6x?0!#CK\;!tI-8!s@$_on!wY=mul!v&E5C!}N<length!t}i>!#JI%_!s{o=!#Ii$!sz'!xCr<ru8!xB+!u#iA!#J6+!v#p?!#J?&!v%z@!#Gg'_frame'!#@lZFrame<munch_weaken!#?nA2!t8`7outside!#Ef73not!{c<8list_i!#8G9!#5'$1!#Bz;!#;z6!#At:2!#<NC5Psatz!#;B7!sO82!tLN!#?|F5!sJF7!#>dH5!#8r75False!#`e[!xZ%6sub_fp".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.


(* ====================================================================== *)
(* ---- from kitB1.v: MallocKit_B part 1: footprint predicates, generic transport, put_meta/ctx frame lemmas ---- *)


(* ====================================================================== *)
(** ** §1 The representation footprint [rrepfoot st a]: byte address [a] is
    described by [rmrep st m] (so a write there must be justified against
    the model).  Everything else may change freely ([rmrep_transport_unowned]). *)

Section CANSEC1. Context {rc : runConstT}.
Definition rrepfoot (st : mstate) (a : Z) : Prop :=
  (RCTX <= a < RCTX + 928) \/ (RMLOCK <= a < RMLOCK + 4) \/ (RNEED_LOCKS <= a < RNEED_LOCKS + 1) \/ (RPAGE_SIZE <= a < RPAGE_SIZE + 8)
  \/ (exists ak ar, (s_areas st) !! ak = Some ar /\ conc st ak <= a < conc st ak + 4096)
  \/ (exists b gh, (s_groups st) !! b = Some gh /\ conc st b <= a < conc st b + 9)
  \/ (exists rid r v, (s_regions st) !! rid = Some r /\ r_kind r = RKGroup
        /\ r_base r <= a < r_base r + round_up_pg (r_len r) /\ cell_read (get_shadow st rid) (a - r_base r) = Known v)
  \/ (RGOT_SSP <= a < RGOT_SSP + 8) \/ (RSSP_GUARD <= a < RSSP_GUARD + 8).

Lemma rrepfoot_ctx st a : RCTX <= a < RCTX + 928 -> rrepfoot st a. Proof. intros; left; assumption. Qed.
Lemma rrepfoot_mlock st a : RMLOCK <= a < RMLOCK + 4 -> rrepfoot st a. Proof. intros; right; left; assumption. Qed.
Lemma rrepfoot_nl st a : RNEED_LOCKS <= a < RNEED_LOCKS + 1 -> rrepfoot st a. Proof. intros; do 2 right; left; assumption. Qed.
Lemma rrepfoot_pgsz st a : RPAGE_SIZE <= a < RPAGE_SIZE + 8 -> rrepfoot st a. Proof. intros; do 3 right; left; assumption. Qed.
Lemma rrepfoot_area st a ak ar : (s_areas st) !! ak = Some ar -> conc st ak <= a < conc st ak + 4096 -> rrepfoot st a.
Proof. intros; do 4 right; left. exists ak, ar. auto. Qed.
Lemma rrepfoot_group st a b gh : (s_groups st) !! b = Some gh -> conc st b <= a < conc st b + 9 -> rrepfoot st a.
Proof. intros; do 5 right; left. exists b, gh. auto. Qed.
Lemma rrepfoot_known st a rid r v : (s_regions st) !! rid = Some r -> r_kind r = RKGroup ->
  r_base r <= a < r_base r + round_up_pg (r_len r) -> cell_read (get_shadow st rid) (a - r_base r) = Known v -> rrepfoot st a.
Proof. intros; do 6 right; left. exists rid, r, v. auto. Qed.
Lemma rrepfoot_got st a : RGOT_SSP <= a < RGOT_SSP + 8 -> rrepfoot st a. Proof. intros; do 7 right; left; assumption. Qed.
Lemma rrepfoot_guard st a : RSSP_GUARD <= a < RSSP_GUARD + 8 -> rrepfoot st a. Proof. intros; do 8 right; assumption. Qed.

Lemma rbytes_at_agree : forall m m' A bs,
  bytes_at psegs m A bs -> agree_on m m' A (Z.of_nat (length bs)) -> bytes_at psegs m' A bs.
Proof.
  intros m m' A bs (H0 & H1 & HB) AG. split; [exact H0|]. split; [exact H1|].
  intros i Hi. unfold mrd. rewrite (AG (A + Z.of_nat i)) by lia. apply HB. exact Hi.
Qed.

Lemma rrw_cells_agree : forall m m' A cs,
  rw_cells psegs m A cs -> agree_on m m' A (Z.of_nat (cells_size cs)) -> wmono psegs m m' -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf HB] HW] AG WM. split; [split; [exact Hwf|]|].
  - eapply rbytes_at_agree; [exact HB|]. rewrite cells_bytes_length by assumption. exact AG.
  - eapply wr_at_transport; eauto.
Qed.

Lemma ru64arr_agree : forall m m' A ws,
  u64arr psegs m A ws -> agree_on m m' A (8 * Z.of_nat (length ws)) -> wmono psegs m m' -> u64arr psegs m' A ws.
Proof.
  intros m m' A ws [HB HW] AG WM. split; [|eapply wr_at_transport; eauto].
  eapply rbytes_at_agree; [exact HB|]. rewrite u64s_length. replace (Z.of_nat (8 * length ws)) with (8 * Z.of_nat (length ws)) by lia. exact AG.
Qed.

Lemma ru8arr_agree : forall m m' A bs,
  u8arr psegs m A bs -> agree_on m m' A (Z.of_nat (length bs)) -> wmono psegs m m' -> u8arr psegs m' A bs.
Proof. intros m m' A bs [HB HW] AG WM. split; [eapply rbytes_at_agree; eauto| eapply wr_at_transport; eauto]. Qed.

(** generalises [rmrep_transport_high]: any write set avoiding the footprint keeps [rmrep] *)
Lemma rmrep_transport_unowned : forall st m m' W,
  rmrep st m -> munch W m m' -> wmono psegs m m' -> ivs_avoid W (rrepfoot st) -> rmrep st m'.
Proof.
  intros st m m' W (WF & CX & GL & AR & GR & SH) MU WM HW.
  pose proof WF as (Hres & WR & DJ & WA & WG).
  assert (TC : forall A cs, rw_cells psegs m A cs -> (forall a, A <= a < A + Z.of_nat (cells_size cs) -> rrepfoot st a) -> rw_cells psegs m' A cs).
  { intros A cs H HP. pose proof (rw_cells_bound psegs m A cs H). eapply rrw_cells_agree; eauto. eapply munch_agree; eauto; lia. }
  split; [exact WF|]. split; [|split; [|split; [|split]]].
  - destruct CX as (C1 & C2 & C3 & C4 & C5 & C6). unfold rmrep_ctx.
    assert (L1 : length (actives st) = 48%nat) by (unfold actives; rewrite map_length, seq_length; reflexivity).
    assert (L2 : length (usages st) = 48%nat) by (unfold usages; rewrite map_length, seq_length; reflexivity).
    assert (L3 : length (unmap_seqs st) = 32%nat) by (unfold unmap_seqs; rewrite map_length, seq_length; reflexivity).
    assert (L4 : length (bouncess st) = 32%nat) by (unfold bouncess; rewrite map_length, seq_length; reflexivity).
    pose proof (u64arr_bound psegs m _ _ C2) as B2. pose proof (u64arr_bound psegs m _ _ C3) as B3.
    pose proof (u8arr_bound psegs m _ _ C4) as B4. pose proof (u8arr_bound psegs m _ _ C5) as B5.
    split; [|split; [|split; [|split; [|split]]]].
    + apply TC; [exact C1 |]. intros a Ha. apply rrepfoot_ctx. cbn in Ha. unfold RCTX in *. lia.
    + eapply ru64arr_agree; eauto. eapply munch_agree; eauto; rewrite ?L1 in *; try lia. intros a Ha. apply rrepfoot_ctx. unfold RCTX in *. lia.
    + eapply ru64arr_agree; eauto. eapply munch_agree; eauto; rewrite ?L2 in *; try lia. intros a Ha. apply rrepfoot_ctx. unfold RCTX in *. lia.
    + eapply ru8arr_agree; eauto. eapply munch_agree; eauto; rewrite ?L3 in *; try lia. intros a Ha. apply rrepfoot_ctx. unfold RCTX in *. lia.
    + eapply ru8arr_agree; eauto. eapply munch_agree; eauto; rewrite ?L4 in *; try lia. intros a Ha. apply rrepfoot_ctx. unfold RCTX in *. lia.
    + apply TC; [exact C6 |]. intros a Ha. apply rrepfoot_ctx. cbn in Ha. unfold RCTX in *. lia.
  - destruct GL as (G1 & G2 & G3 & G4 & G5). split; [|split; [|split; [|split]]].
    + apply TC; [exact G1 |]. intros a Ha. apply rrepfoot_mlock. cbn in Ha. unfold RMLOCK in *. lia.
    + apply TC; [exact G2 |]. intros a Ha. apply rrepfoot_nl. cbn in Ha. unfold RNEED_LOCKS in *. lia.
    + apply TC; [exact G3 |]. intros a Ha. apply rrepfoot_pgsz. cbn in Ha. unfold RPAGE_SIZE in *. lia.
    + apply TC; [exact G4 |]. intros a Ha. apply rrepfoot_got. cbn in Ha. unfold RGOT_SSP in *. lia.
    + apply TC; [exact G5 |]. intros a Ha. apply rrepfoot_guard. cbn in Ha. unfold RSSP_GUARD in *. lia.
  - intros ak ar Ha. destruct (AR ak ar Ha) as (A1 & A2 & A3).
    split; [|split].
    + apply TC; [exact A1 |]. intros a H. cbn in H. eapply rrepfoot_area; [exact Ha|lia].
    + intros k Hk. apply TC; [apply A2; exact Hk |]. unfold meta_cells; cbn [cells_size csize Nat.add length].
      unfold AREA_HDR, META_SIZE, NSLOTS in *. intros a H. eapply rrepfoot_area; [exact Ha|lia].
    + apply TC; [exact A3 |]. intros a H. cbn in H. eapply rrepfoot_area; [exact Ha|lia].
  - intros b gh Hb. destruct (GR b gh Hb) as (w8 & R & Hw8). exists w8. split; [|exact Hw8].
    apply TC; [exact R |]. intros a H. cbn in H. eapply rrepfoot_group; [exact Hb|lia].
  - intros rid r Hr Hk. destruct (SH rid r Hr Hk) as [HWr HB]. split.
    + eapply wr_at_transport; eauto.
    + intros o v Ho Hc. destruct (HB o v Ho Hc) as [Bt Hv]. split; [|exact Hv].
      pose proof Bt as (B0 & B1 & _). cbn in B1.
      eapply rbytes_at_agree; [exact Bt|]. eapply munch_agree; eauto; cbn; try lia. intros a Ha.
      eapply (rrepfoot_known st a rid r v Hr Hk ltac:(lia)). replace (a - r_base r) with o by lia. exact Hc.
Qed.

Lemma rmrep_put_meta_frame : forall st m m' g mr',
  rmrep st m -> meta_slot st g ->
  munch [(conc st g, conc st g + META_SIZE)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (conc st g) (meta_cells st mr') ->
  rmrep (put_meta g mr' st) m'.
Proof.
  intros st m m' g mr' MR (a & ar & k & Ha & Hk & Eg) MU WM CH.
  pose proof MR as (WF & CX & GL & AR & GR & SH).
  destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC). atop_facts.
  assert (HG : conc st g = conc st a + (AREA_HDR + META_SIZE * k)) by (rewrite Eg, conc_aadd by (rewrite Hra; eauto); reflexivity).
  unfold AREA_HDR, META_SIZE, NSLOTS in *.
  pose proof WF as (Hres & WR & DJ & WA & WG).
  destruct (WR (fst a) ra Hra) as (_ & _ & _ & _ & RFa). destruct (rreserved_disjoint _ _ RFa) as [_ DRa].
  pose proof (round_up_pg_ge (r_len ra)) as RU.
  (* the write interval lies inside area page [conc st a, +4096) at offsets [24+40k, 24+40k+40) *)
  assert (Hconc : forall q, conc (put_meta g mr' st) q = conc st q) by (intros; reflexivity).
  assert (Hpw : forall q, pw (put_meta g mr' st) q = pw st q) by (intros [q|]; reflexivity).
  assert (Hmc : forall mr, meta_cells (put_meta g mr' st) mr = meta_cells st mr) by (intros; unfold meta_cells; rewrite !Hpw; reflexivity).
  assert (TC : forall A cs, rw_cells psegs m A cs ->
            (A + Z.of_nat (cells_size cs) <= conc st g \/ conc st g + 40 <= A) -> rw_cells psegs m' A cs).
  { intros A cs H HD. eapply rw_cells_transport; eauto. cbn. split; [lia|exact I]. }
  split; [|split; [|split; [|split; [|split]]]].
  - exact WF.
  - eapply rmrep_ctx_ext; [reflexivity|exact Hconc|].
    destruct CX as (C1 & C2 & C3 & C4 & C5 & C6). unfold rmrep_ctx. unfold RCTX in *.
    assert (L1 : length (actives st) = 48%nat) by (unfold actives; rewrite map_length, seq_length; reflexivity).
    assert (L2 : length (usages st) = 48%nat) by (unfold usages; rewrite map_length, seq_length; reflexivity).
    assert (L3 : length (unmap_seqs st) = 32%nat) by (unfold unmap_seqs; rewrite map_length, seq_length; reflexivity).
    assert (L4 : length (bouncess st) = 32%nat) by (unfold bouncess; rewrite map_length, seq_length; reflexivity).
    split; [|split; [|split; [|split; [|split]]]].
    + apply TC; [exact C1 | cbn; lia].
    + eapply u64arr_transport; eauto. cbn [disjoint_from]. rewrite L1. split; [lia|exact I].
    + eapply u64arr_transport; eauto. cbn [disjoint_from]. rewrite L2. split; [lia|exact I].
    + eapply u8arr_transport; eauto. cbn [disjoint_from]. rewrite L3. split; [lia|exact I].
    + eapply u8arr_transport; eauto. cbn [disjoint_from]. rewrite L4. split; [lia|exact I].
    + apply TC; [exact C6 | cbn; lia].
  - destruct GL as (G1 & G2 & G3 & G4 & G5). unfold rmrep_globals, RMLOCK, RNEED_LOCKS, RPAGE_SIZE, RGOT_SSP, RSSP_GUARD in *.
    split; [|split; [|split; [|split]]]; (apply TC; [assumption | cbn; lia]).
  - intros a' ar' Ha'. cbn in Ha'.
    destruct (rarea_conc st a' ar' WF Ha') as (ra' & Hra' & Ca' & Sa0' & Sa1' & SaL' & NK' & _).
    destruct (decide (a' = a)) as [->|NEa].
    + rewrite Ha in Ha'. inversion Ha'; subst ar'.
      destruct (AR a ar Ha) as (HD & SL & PD). unfold rarea_rep. rewrite !Hconc, Hpw.
      split; [|split].
      * apply TC; [exact HD| cbn; lia].
      * intros k' Hk'. rewrite Hmc, get_meta_rec_put.
        destruct (Z.eq_dec k' k) as [->|NEk].
        -- rewrite <- Eg, aptr_eqb_refl.
           replace (conc st a + 24 + 40 * k) with (conc st g) by (rewrite HG; lia). exact CH.
        -- replace (aptr_eqb (aadd a (24 + 40 * k')) g) with false.
           2:{ symmetry. rewrite Eg. unfold aptr_eqb, aadd. cbn. rewrite N.eqb_refl. cbn. apply Z.eqb_neq. lia. }
           apply TC; [apply SL; lia|]. unfold meta_cells. cbn [cells_size csize Nat.add length]. unfold AREA_HDR, META_SIZE. nia.
      * apply TC; [exact PD| cbn; lia].
    + assert (PG : fst a' <> fst a \/ (fst a' = fst a /\ (snd a' + 4096 <= snd a \/ snd a + 4096 <= snd a'))).
      { destruct (N.eq_dec (fst a') (fst a)) as [E|NE]; [right|left; exact NE]. split; [exact E|].
        assert (snd a' <> snd a) by (intros E2; apply NEa; destruct a, a'; cbn in *; congruence).
        Z.div_mod_to_equations. nia. }
      assert (DD : conc st a' + 4096 <= conc st g \/ conc st g + 40 <= conc st a').
      { rewrite Ca', HG, Ca. destruct PG as [NE|[E PG]].
        - pose proof (rarea_lr_lo st a ar ra WF Ha Hra). pose proof (rarea_lr_lo st a' ar' ra' WF Ha' Hra').
          destruct (DJ (fst a') ra' (fst a) ra Hra' Hra NE); lia.
        - rewrite E, Hra in Hra'. inversion Hra'; subst ra'. lia. }
      eapply rarea_rep_ext; [exact Hconc| |].
      { intros k0 Hk0. rewrite get_meta_rec_put. unfold AREA_HDR, META_SIZE, NSLOTS in *.
        replace (aptr_eqb (aadd a' (24 + 40 * k0)) g) with false; [reflexivity|].
        symmetry. rewrite Eg. unfold aptr_eqb, aadd. cbn [fst snd].
        destruct PG as [NE|[E PG]].
        - rewrite (proj2 (N.eqb_neq _ _) NE). reflexivity.
        - rewrite E, N.eqb_refl. cbn [andb]. apply Z.eqb_neq. lia. }
      destruct (AR a' ar' Ha') as (HD & SL & PD). split; [|split].
      * apply TC; [exact HD| cbn; lia].
      * intros k0 Hk0. apply TC; [apply SL; exact Hk0|]. unfold meta_cells. cbn [cells_size csize Nat.add length]. unfold AREA_HDR, META_SIZE, NSLOTS in *. nia.
      * apply TC; [exact PD| cbn; lia].
  - intros b gh Hb. cbn in Hb. eapply rgroup_rep_ext; [exact Hconc|].
    destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & _).
    destruct (GR b gh Hb) as (w8 & R & Hw8). exists w8. split; [|exact Hw8].
    apply TC; [exact R|]. cbn. rewrite Cb, HG, Ca.
    assert (NE : fst b <> fst a) by (intros E; rewrite E, Hra in Hrb; inversion Hrb; subst; congruence).
    pose proof (rarea_lr_lo st a ar ra WF Ha Hra). pose proof (lr_lo_group rb Kb).
    destruct (DJ (fst b) rb (fst a) ra Hrb Hra NE); lia.
  - intros rid r' Hr' Hk'. cbn in Hr'. eapply rshadow_rep_ext; [reflexivity|].
    destruct (SH rid r' Hr' Hk') as [HWr HB]. split; [eapply wr_at_transport; eauto|].
    intros o v Ho Hc. destruct (HB o v Ho Hc) as [Bt Hv]. split; [|exact Hv].
    eapply bytes_at_transport; eauto. cbn. split; [|exact I].
    assert (NE : rid <> fst a) by (intros E; subst; rewrite Hra in Hr'; inversion Hr'; subst; congruence).
    pose proof (rarea_lr_lo st a ar ra WF Ha Hra). pose proof (lr_lo_group r' Hk').
    rewrite HG, Ca. destruct (DJ rid r' (fst a) ra Hr' Hra NE); lia.
Qed.

(* ====================================================================== *)
(** ** §3 Replacing the ctx block *)

Lemma rmrep_ctx_frame' : forall st st' m m',
  rmrep st m -> munch [(RCTX, RCTX + 928)] m m' -> wmono psegs m m' ->
  s_regions st' = s_regions st -> s_metas st' = s_metas st -> s_areas st' = s_areas st ->
  s_groups st' = s_groups st -> s_shadow st' = s_shadow st -> s_statics st' = s_statics st ->
  rmrep_ctx st' m' -> rmrep st' m'.
Proof.
  intros st st' m m' (WF & CX & GL & AR & GR & SH) MU WM ER EM EA EG ES ERs CX'.
  pose proof WF as (Hres & WR & DJ & WA & WG).
  assert (Hconc : forall q, conc st' q = conc st q) by (intros q; unfold conc, get_region; rewrite ER; reflexivity).
  assert (Hgm : forall q, get_meta_rec st' q = get_meta_rec st q) by (intros q; unfold get_meta_rec; rewrite EM; reflexivity).
  assert (Hsh : forall rid, get_shadow st' rid = get_shadow st rid) by (intros rid; unfold get_shadow; rewrite ES; reflexivity).
  assert (TC : forall A cs, rw_cells psegs m A cs -> (A + Z.of_nat (cells_size cs) <= RCTX \/ RCTX + 928 <= A) -> rw_cells psegs m' A cs).
  { intros A cs H HD. eapply rw_cells_transport; eauto. cbn. split; [lia|exact I]. }
  unfold RCTX in *.
  split; [|split; [exact CX'|split; [|split; [|split]]]].
  - exact (rregions_wf_restatics _ _ ER EA EG ERs WF).
  - destruct GL as (G1 & G2 & G3 & G4 & G5). unfold rmrep_globals, RMLOCK, RNEED_LOCKS, RPAGE_SIZE, RGOT_SSP, RSSP_GUARD in *.
    split; [|split; [|split; [|split]]]; (apply TC; [assumption | cbn; lia]).
  - intros ak ar Ha. rewrite EA in Ha. eapply rarea_rep_ext; [exact Hconc| intros; apply Hgm |].
    destruct (rarea_conc st ak ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC).
    destruct (WR (fst ak) ra Hra) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [_ D].
    pose proof (round_up_pg_ge (r_len ra)).
    destruct (AR ak ar Ha) as (A1 & A2 & A3). split; [|split].
    + apply TC; [exact A1| cbn; lia].
    + intros k Hk. apply TC; [apply A2; exact Hk|]. unfold meta_cells, AREA_HDR, META_SIZE, NSLOTS in *. cbn [cells_size csize Nat.add length]. lia.
    + apply TC; [exact A3| cbn; lia].
  - intros b gh Hb. rewrite EG in Hb. eapply rgroup_rep_ext; [exact Hconc|].
    destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & SbA & RB0 & RBC).
    destruct (WR (fst b) rb Hrb) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [_ D].
    pose proof (round_up_pg_ge (r_len rb)).
    destruct (GR b gh Hb) as (w8 & R & Hw8). exists w8. split; [|exact Hw8]. apply TC; [exact R| cbn; lia].
  - intros rid r Hr Hk. rewrite ER in Hr. eapply rshadow_rep_ext; [apply Hsh|].
    destruct (WR rid r Hr) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [_ D].
    destruct (SH rid r Hr Hk) as [HWr HB]. split; [eapply wr_at_transport; eauto|].
    intros o v Ho Hc. destruct (HB o v Ho Hc) as [Bt Hv]. split; [|exact Hv].
    eapply bytes_at_transport; eauto. cbn. split; [lia|exact I].
Qed.

(* ====================================================================== *)
(** ** §4 Pure bookkeeping: del_group, slots, components untouched *)

Lemma rmrep_del_group : forall st m p, rmrep st m -> rmrep (del_group p st) m.
Proof.
  intros st m p (WF & CX & GL & AR & GR & SH). pose proof WF as (Hres & WR & DJ & WA & WG).
  assert (Hconc : forall q, conc (del_group p st) q = conc st q) by (intros; reflexivity).
  split; [|split; [|split; [exact GL|split; [|split]]]].
  - split; [exact Hres|]. split; [exact WR|]. split; [exact DJ|]. split; [exact WA|].
    intros b gh Hb. cbn in Hb. apply lookup_delete_Some in Hb. destruct Hb as [_ Hb]. exact (WG b gh Hb).
  - eapply rmrep_ctx_ext; [reflexivity|exact Hconc|exact CX].
  - intros a ar Ha. eapply rarea_rep_ext; [exact Hconc|intros; reflexivity|exact (AR a ar Ha)].
  - intros b gh Hb. cbn in Hb. apply lookup_delete_Some in Hb. destruct Hb as [_ Hb].
    eapply rgroup_rep_ext; [exact Hconc|exact (GR b gh Hb)].
  - intros rid r Hr Hk. eapply rshadow_rep_ext; [reflexivity|exact (SH rid r Hr Hk)].
Qed.

Lemma rmrep_set_slots : forall st m v, rmrep st m -> rmrep (set_slots v st) m.
Proof.
  intros st m v (WF & CX & GL & AR & GR & SH).
  assert (Hconc : forall q, conc (set_slots v st) q = conc st q) by (intros; reflexivity).
  split; [exact WF|]. split; [|split; [exact GL|split; [|split]]].
  - eapply rmrep_ctx_ext; [reflexivity|exact Hconc|exact CX].
  - intros a ar Ha. eapply rarea_rep_ext; [exact Hconc|intros; reflexivity|exact (AR a ar Ha)].
  - intros b gh Hb. eapply rgroup_rep_ext; [exact Hconc|exact (GR b gh Hb)].
  - intros rid r Hr Hk. eapply rshadow_rep_ext; [reflexivity|exact (SH rid r Hr Hk)].
Qed.

Lemma rmrep_del_slots : forall st m p s c, rmrep st m -> rmrep (del_slots p s c st) m.
Proof. intros. rewrite del_slots_eq. apply rmrep_set_slots. assumption. Qed.

Lemma rmrep_active_read : forall st m sc a, rmrep st m -> 0 <= sc < 48 -> a = wa (RCTX + 80 + 8 * sc) ->
  ov_read_bytes psegs m a 8 = Some (le8 (pw st (active st sc))).
Proof.
  intros st m sc a (_ & (_ & C2 & _) & _) Hsc ->.
  eapply u64arr_read; [exact C2 | apply actives_nth; exact Hsc | lia | reflexivity].
Qed.

Lemma rmrep_usage_read : forall st m sc a, rmrep st m -> 0 <= sc < 48 -> a = wa (RCTX + 464 + 8 * sc) ->
  ov_read_bytes psegs m a 8 = Some (le8 (wz (usage st sc))).
Proof.
  intros st m sc a (_ & (_ & _ & C3 & _) & _) Hsc ->.
  eapply u64arr_read; [exact C3 | apply usages_nth; exact Hsc | lia | reflexivity].
Qed.

Lemma rmrep_bounces_read : forall st m i a, rmrep st m -> 0 <= i < 32 -> a = wa (RCTX + 880 + i) ->
  ov_read_bytes psegs m a 1 = Some [b8 (bounces st i)].
Proof.
  intros st m i a (_ & (_ & _ & _ & _ & C5 & _) & _) Hi ->.
  eapply u8arr_read; [exact C5 | apply bouncess_nth; exact Hi | lia | reflexivity].
Qed.

Lemma rmrep_seq_read : forall st m a, rmrep st m -> a = wa (RCTX + 912) ->
  ov_read_bytes psegs m a 1 = Some [b8 (c_seq (ctx st))].
Proof.
  intros st m a (_ & (_ & _ & _ & _ & _ & C6) & _) ->.
  apply (rw_cells_read_at psegs m _ _ 0 (C1 (b8 (c_seq (ctx st)))) 1 _ C6); reflexivity.
Qed.

(* unused in this slice, removed at assembly: rmrep_fmh_read *)

(** the 8-byte word at a live group's +8: only its low 5 bits are constrained *)
(* unused in this slice, removed at assembly: rbytes_at_cons *)

(* unused in this slice, removed at assembly: rmrep_group_word8 *)

(** address bounds packaged for lia *)
Lemma rmeta_slot_bounds : forall st m g, rmrep st m -> meta_slot st g ->
  0 < conc st g /\ conc st g + 40 <= ATOP /\ (conc st g + 40 <= AddrP.img_lo \/ AddrP.img_hi <= conc st g) /\ conc st g mod 4 = 0
  /\ conc st g mod 4096 >= 24.
Proof.
  intros st m g MR (a & ar & k & Ha & Hk & Eg). pose proof MR as (WF & _). pose proof WF as (_ & WR & _).
  destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC).
  destruct (WR (fst a) ra Hra) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [D1 D2].
  assert (HG : conc st g = conc st a + (AREA_HDR + META_SIZE * k)) by (rewrite Eg, conc_aadd by (rewrite Hra; eauto); reflexivity).
  unfold AREA_HDR, META_SIZE, NSLOTS in *. atop_facts. pose proof (round_up_pg_ge (r_len ra)).
  rewrite HG, Ca. repeat split; first [lia | Z.div_mod_to_equations; nia].
Qed.

Lemma rgroup_bounds : forall st m b gh, rmrep st m -> (s_groups st) !! b = Some gh ->
  0 <= conc st b /\ conc st b + 16 <= ATOP /\ (conc st b + 16 <= AddrP.img_lo \/ AddrP.img_hi <= conc st b) /\ conc st b mod 16 = 0.
Proof.
  intros st m b gh MR Hb. pose proof MR as (WF & _). pose proof WF as (_ & WR & _).
  destruct (rgroup_conc st b gh WF Hb) as (r & Hr & Cb & Kr & Sb0 & Sb1 & SbA & RB0 & RBC).
  destruct (WR (fst b) r Hr) as (_ & RAL & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [D1 D2].
  atop_facts. pose proof (round_up_pg_ge (r_len r)).
  rewrite Cb. repeat split; try lia. all: apply base16_mod; assumption.
Qed.

(* ====================================================================== *)
(* ---- from kitB5.v: MallocKit_B part 5: the free-side footprint predicate [rfree_fp] and munch -> rpres_except conversion ---- *)


(** Everything [free] may write before its final munmap: its stack frames
    [lo, sp), the ctx block, every NON-group allocator region (meta areas
    live there), the first 8 bytes of every live group (the nested-group
    header store [g->mem->meta = 0]), and the allocator-owned (Known) in-band
    bytes of group regions (the freed chunk's header p[-3..-1]).  NOT the
    errno cell ([__libc_free] saves/restores it around munmap; nontrivial_free
    never touches it) — [          ] errno dropped (was: [ralloc_fp]).  (The
    unmapped region of the final munmap is accounted separately.) *)
Definition rfree_fp (st : mstate) (lo sp : Z) (a : Z) : Prop :=
  (lo <= a < sp
   \/ RCTX <= a < RCTX + 928
   \/ exists rid r, (s_regions st) !! rid = Some r /\ r_kind r <> RKGroup /\ lr_lo r <= a < r_base r + round_up_pg (r_len r))
  \/ (exists b gh, (s_groups st) !! b = Some gh /\ conc st b <= a < conc st b + 8)
  \/ (exists rid r v, (s_regions st) !! rid = Some r /\ r_kind r = RKGroup
        /\ r_base r <= a < r_base r + round_up_pg (r_len r) /\ cell_read (get_shadow st rid) (a - r_base r) = Known v).

Lemma rfree_fp_stack st lo sp a : lo <= a < sp -> rfree_fp st lo sp a.
Proof. intros; left; left; assumption. Qed.
Lemma rfree_fp_ctx st lo sp a : RCTX <= a < RCTX + 928 -> rfree_fp st lo sp a.
Proof. intros; left; right; left; assumption. Qed.
Lemma rfree_fp_region st lo sp a rid r : (s_regions st) !! rid = Some r -> r_kind r <> RKGroup ->
  lr_lo r <= a < r_base r + round_up_pg (r_len r) -> rfree_fp st lo sp a.
Proof. intros; left; right; right. exists rid, r. auto. Qed.
Lemma rfree_fp_group st lo sp a b gh : (s_groups st) !! b = Some gh -> conc st b <= a < conc st b + 8 -> rfree_fp st lo sp a.
Proof. intros; right; left. exists b, gh. auto. Qed.

Lemma rfree_fp_meta : forall st m lo sp q a, rmrep st m -> meta_slot st q ->
  conc st q <= a < conc st q + 40 -> rfree_fp st lo sp a.
Proof.
  intros st m lo sp q a MR (ar & arr & k & Har & Hk & Eq) Ha. pose proof MR as (WF & _).
  destruct (rarea_conc st ar arr WF Har) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC).
  assert (HG : conc st q = conc st ar + (AREA_HDR + META_SIZE * k)) by (rewrite Eq, conc_aadd by (rewrite Hra; eauto); reflexivity).
  pose proof (rarea_lr_lo st ar arr ra WF Har Hra).
  unfold AREA_HDR, META_SIZE, NSLOTS in *.
  eapply rfree_fp_region; [exact Hra | exact NK | lia].
Qed.

(** monotonicity along the free cascade: fewer groups, same regions/shadow, lower sp *)
Lemma rfree_fp_mono : forall st st' lo sp sp' a,
  s_regions st' = s_regions st -> s_shadow st' = s_shadow st ->
  (forall b gh, (s_groups st') !! b = Some gh -> (s_groups st) !! b = Some gh) ->
  sp' <= sp ->
  rfree_fp st' lo sp' a -> rfree_fp st lo sp a.
Proof.
  intros st st' lo sp sp' a ER ES HG HS H.
  assert (Hconc : forall q, conc st' q = conc st q) by (intros q; unfold conc, get_region; rewrite ER; reflexivity).
  destruct H as [H|[H|H]].
  - left. destruct H as [H|[H|H]]; [left; lia| right; left; exact H |].
    right; right. destruct H as (rid & r & H1 & H2 & H3). exists rid, r. rewrite <- ER. auto.
  - right; left. destruct H as (b & gh & H1 & H2). exists b, gh. rewrite <- Hconc. auto.
  - right; right. destruct H as (rid & r & v & H1 & H2 & H3 & H4). exists rid, r, v.
    rewrite <- ER. unfold get_shadow. rewrite <- ES. auto.
Qed.

Lemma rpres_except_of_munch' : forall C W m m',
  munch W m m' -> wmono psegs m m' ->
  (forall lo hi, In (lo, hi) W -> forall x, lo <= x < hi -> C x) ->
  rpres_except C m m'.
Proof.
  intros C W m m' MU WM HW. eapply rpres_except_of_munch; [exact MU | exact WM |].
  intros a _ HC. eapply outside_of_cover; eauto.
Qed.

Lemma rpres_except_of_munch_cov : forall C W m m',
  munch W m m' -> wmono psegs m m' -> ivs_covered C W -> rpres_except C m m'.
Proof. intros. eapply rpres_except_of_munch'; eauto. apply ivs_covered_In. assumption. Qed.

(* ====================================================================== *)
(* ---- from kitB6.v: MallocKit_B part 6: ctx component replacement lemmas ---- *)


Section CTXFRAME.
Variables (st st' : mstate) (m m' : word -> option byte) (W : list (Z * Z)).
Hypothesis MR : rmrep st m.
Hypothesis MU : munch W m m'.
Hypothesis WM : wmono psegs m m'.
Hypothesis ER : s_regions st' = s_regions st.
Hypothesis EM : s_metas st' = s_metas st.
Hypothesis EA : s_areas st' = s_areas st.
Hypothesis EG : s_groups st' = s_groups st.
Hypothesis ES : s_shadow st' = s_shadow st.
Hypothesis ERs : s_statics st' = s_statics st.
(** W lies inside the ctx block *)
Hypothesis WIN : forall lo hi, In (lo, hi) W -> RCTX <= lo /\ hi <= RCTX + 928.

Lemma rctxW_avoid : forall A n, (A + n <= RCTX \/ RCTX + 928 <= A) \/ (forall lo hi, In (lo, hi) W -> A + n <= lo \/ hi <= A) ->
  0 <= A -> A + n <= 2^64 -> agree_on m m' A n.
Proof.
  intros A n HD HA HB a Ha. apply MU. rewrite wa_unsigned by lia.
  clear -WIN HD Ha. induction W as [|[lo hi] W' IH]; cbn; [exact I|]. split.
  - destruct HD as [HD|HD].
    + pose proof (WIN lo hi ltac:(left; reflexivity)). lia.
    + pose proof (HD lo hi ltac:(left; reflexivity)). lia.
  - apply IH.
    + intros lo' hi' Hin. apply WIN. right; exact Hin.
    + destruct HD as [HD|HD]; [left; exact HD| right]. intros lo' hi' Hin. apply HD. right; exact Hin.
Qed.

Lemma rmrep_ctx_frameW :
  (rw_cells psegs m' RCTX (rctx_head_cells st') \/ (rctx_head_cells st' = rctx_head_cells st /\ forall lo hi, In (lo, hi) W -> RCTX + 80 <= lo \/ hi <= RCTX)) ->
  (u64arr psegs m' (RCTX + 80) (actives st') \/ (actives st' = actives st /\ forall lo hi, In (lo, hi) W -> RCTX + 464 <= lo \/ hi <= RCTX + 80)) ->
  (u64arr psegs m' (RCTX + 464) (usages st') \/ (usages st' = usages st /\ forall lo hi, In (lo, hi) W -> RCTX + 848 <= lo \/ hi <= RCTX + 464)) ->
  (u8arr psegs m' (RCTX + 848) (unmap_seqs st') \/ (unmap_seqs st' = unmap_seqs st /\ forall lo hi, In (lo, hi) W -> RCTX + 880 <= lo \/ hi <= RCTX + 848)) ->
  (u8arr psegs m' (RCTX + 880) (bouncess st') \/ (bouncess st' = bouncess st /\ forall lo hi, In (lo, hi) W -> RCTX + 912 <= lo \/ hi <= RCTX + 880)) ->
  (rw_cells psegs m' (RCTX + 912) (ctx_tail_cells st') \/ (ctx_tail_cells st' = ctx_tail_cells st /\ forall lo hi, In (lo, hi) W -> RCTX + 928 <= lo \/ hi <= RCTX + 912)) ->
  rmrep st' m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_RMallocKit_B ()) [] "#$~wp%1p%2p%3p%4p'2g0000S10g000JS11g001OS12p,2m'g002VS13g003aS14p,2rcp,3st'O2S15O4S16g0057S17g005RS18g005lS19g006LS1:O1Q15Q!sc+2stO2S1;O3S1<g007PS1=Q1=g007nS1>g008ES1?Q!s<$O2S1@g008eS1A!s9%f1f0O4S1Bp,1WO3S1CQ!u5$9ES1Dg009aS1EQ!u'$:>S1Fg00:\S1GQ!s%'g00;AS1H!s1&fS1IO1!s$/S1JO2S1Kf2O2Q1Df1Q13O2S1LO2S1MpB1000i202hipB1120i212lo!s2$1S1NO2S1OO2!td%<KS1PQ!vn&Q1Kg00=MS1Q!vd&1O4S1RQ17Q18Q!vR$>YS1Sg00?<S1TQ!u,-!s%'!t{$S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\Q!t6,!s1$2stO1O3S1]!vi%Q!vZ$Q1DQ!vP$Q1F!t91H!s+'H!tE&O1S1^!vG/_O1S1`O2S1a!vL-KO2S1bO2S1c!vL%!vF%!v@'dO2S1e!v@$Q!v;/ag00?ZS1f!v;/g!v;'\Q!s?,!s1$!uD+h!uDRG!uG,S1iO1S1j!xo3kO2S1l!uI-aO2S1mO2S1n!uI7oO2S1p!xc'@eS1q!uN,lg00AfS1r!uN/s!xc+Q1SQ1TQ1V!tI%tO1S1uQ!sT,!s1$!uc+v!ucLHQ1jO1S1w!uQ1xO2S1y!uQ-lO2S1zO2S1{!uQ7|O2S1}!wt&!uL-yg00C5S1~!uL-20!uL'uQ!s?,!s1$!u7'21!wtO^!w_222O2S23!u4-yO2S24O2S25!u4626O2S27!u4&1!u4+23g00DBS28!u4/9!wZ-:O1Q!sD,!s1$!u9+:!u9@_!tx%;O2S2<!tx,23O2S2=O2S2>!tx7?O2S2@O2p,2MRg00EUS2A!#63+p,1mO3Q17g00Fa!#6K/2B!s=%H3S2C!sX3S2D!sD%I!sA'!{,$2E!s<%JW!sW5F!sA%Ki!s<,2S2Gg00M<!s90HO2S2IO2S2JO2S2KO2S2LQ!u++3st'!w5$O3S2Mf0Q2BQ2LQ17Q2DQ2KQ!s:%D!w;$!wa%1m!vf$;O4S2N!s>$P!s>+K!#4q,4S2O!sE2a!~r-4S2P!sE$q!sE+l!|T-4S2Q!sE2y!zb-4S2R!t_-23!xk-4S2SO2S2TO2S2UO2S2VO2S2W!uE%!xE%S2Xf0Q2NQ2W!ub$OQ2VQ!s:%!s1$17Q2PQ2U!s:&!s1$17Q2QQ2T!s:&!s1$17Q2RQ2S!s:&!s1%K!s=$EQ2J!v]&!s1$17Q2FQ2I!s:&!s1$17Q2GQ2H!s:&GQ2Hg00NOS2YQ16!uv$!#9o$!#6`$s!sW$0Q29O2S2ZO2S2[O2S2\!|J&6Q1OQ16f^Q16f0i221HpB0122f0O1!sB$7Q1<Q1N!sF$Q1<g00NjS2]!|\+1;!s1,N!}C/13f1O4!#<F&31l!t#$3Q1Ng00OHS2^p,1m!sR'Q1;fTg00PhS2_!#=~$RMS2`g00RmS2aQ1;!}7%bg00T5S2c!}[02bO2S2dQ13!}O$Q2<!s1$O2!~232d!}r%LO2!}e7e!sV+f3f2f1f0O3S2fQ1M!t='Kf!t1%f2!t;&!tT/`g00TOS2gQ!s%~!s%~!s%Yg00TnS2h!wg%iO1S2jO1S2k!#850!#8?-l!sA;!sI,m!sIEn!sIC!s$F2f4!x>%3!#D>$2oO2f!xY'4O2p-0!y&%g00UMS2pg00UmS2qO1Q19Q2qO1g00VYS2r!sK%W7S2sQ1=f2O2S2tf1g00WUS2uQ1=!#3r$vg00X3S2w!s8$g00XQS2xg00Y5S2y!s;'Y`S2zg00Z?S2{Q2{g00Z_S2|g00[?S2}Q!sQ&Q2zQ!sG$Q!sB%cS2~!tX%\NS30!s1%]1S3!#=9$IO2S32g00]TS33!s9$JO2S34O3S35g00^7S36Q!sT&!#Ep%2S37O4g00^^S38O7S39g00_>S3:Q2{!t}$_`S3;!tb7Q!sR$`D!sB7f4O6S3<O7O8g00`h!sJ,|O2S3=g00aJf0f2g00b<S3>g00bVS3?g00c6S3@O2Q18Q!s6%Vf0!~:$3@O3dg00dB!ur%daS3Af1O3O4S3Bi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__p!sB%9!y?+!~n%f0!vw&Cf1!#3,,f1!s=&Df2O2f3!#45/7!s+$8!s+$9!zC$f5!zT$f6!#6M%i2:7__arith!tn$:!#7T,2o!tQ,2pQ!z`/Q!z[$Q!zB&f1Q2tO4S3EQ!zB&Q2x!x%8!y|9Q!yw$!y9'H!y9+FQ36Q32O4Q!y:%GQ!y5&Q!y0;<Q3GO7O8Q3=Q3B!wY%!wM%!wD%!w<%!w4%!w+5f1f0!vy$f3Q1Df2f1O2!vnBQ1Kf6O2!vu$!#:=$!vc1n2001000010211000!s'$i2;1o!sQ$;i2<3Hin!sX$<!s+$0!s+$1Q2eeO3!w?5!w9%!w/,!vp@!}F$3AO2S3H!vk$!}W%!#Gk1!#J#'!#Lm1!s%%w!#5G@S3!~`$J!wl&!w@;Q1DQ3AQ3IO2f0!vD%!s9&13O2eg00e?!tg'!#N2$3K!s6$YO1S3LO2S3Mg00egS3N!so$KO2S3O!s}'LO2Q!s?$g00fCQ3K!s9$S3P!x-'S3Q!s/'R!s['!si$Sg00f`S3Tg00g<!s`%f1O3pB0!wp$=2Ha!wX$=S3UQ3SQ3T!sf'P!y30=S3Vf1Q3>g00g`g00hF!t4'O2Q3OeO1S3WQ3Q!xBb!zn$3JQ!#6`$XQ36g00hg!x^-KO2Q1ZO3S3Y!w\F1EQ3I!#3K%Z!uK$!wg'i2>6__sat1!s6$>i2?!s6%!sF%?!s<%!sj,2bO2!sg$e!#AP$!s2%O5p,2WMO7i2@2HD!vj$@Q15f0O!}F%!#AM$2!|9+0012!s/&!|W600!sC%!|W$Q2YQ1RQ2\Q10Q1RQ1eQ1Rf]Q1Rf!sb-!s=$7Q1]Q1d!sA$Q1]Q2]Q!#XI%2stO1!s3$d!#Vg/K!#EF+!sr$3Q1dg00iJS3[!#EA,!#K8,fPQ2]g00jhS3\Q2nQ3\g00kGS3]!sW/g00lVS3^!{F$VO1S3_Q2`f0!#5L$`O4i2A1!~q%AQ2_Q1KQ3^Q!sK$Q2n!sL%aQ!#F0/KQ3aO2S3b!#F0/K!#F063b!#F0$b!#F073c!sV,2fQ1!t3+a!#E~,K!#9w'3b!#@},!|^$d!#@}'a!#@}/!{\5v!#8|`!{n%2!#5&&`O2S3eO3S3fQ36Q37!{a+!#9&@!t3G5g00m3!|p-_O2!#6J6i!#5k+gO2O3S3hO3!t\2<!#:>\!#>D%!u`$i!#>D/Q3D!y9&3gO2S3jO2!#>MKK!#>M,!#:]2Q3d!x/=!#>,b!#=u$5!#=u'k!#=uFk!#=u^Q3C!#=v-Q3D!#=wE!|l%jO2!#>#U!sL$;!sL$!#=s03c!#=sd!#=h$X!#<gIZ!#<g4KO2eQ3MQ3RQ3UQ3VQ!#:=lXQ!{a+!#9zJZ!w'$!#9w/!s+$>!s+$!#9c1ZQ3a!#9c-3b!#9c&g00mVS3lQ1[!#[Q,2g00n6!s4'6!#:0%!wS$@!#iv,!#:251!#:2?1!#:29gQ2[!}T$gQ1pQ1gf\Q1g!#:20pQ17Q1hQ1o!sA$Q1h!#:2&f!#:2-o!#is0!#:24oQ!#:,/!#]x,fLQ2]Q!#:$&Q!#9{/aQ3`O4!sj$!#9Z$aQ!#9J2a!#9J%m!#9J/a!#9J7m!#9J$m!#9J8nQ!#9J/n!t3'l!#9J,a!#9J+m!#9J,!tP$!#SI+l!#9J~!#9J3kO2S3pO3S3q!#9JsfQ!#8kw!u%$r!#8k0!#P4$`O2S3sQ!#8jOa!#8j?o!#8j~36Q3f!#8j't!#8jFt!#8j`i!#8j0s!#8jHa!#8jtn!#8jj!#JI'eO3S3u!#8xH!#J-%!yE$v!#9'4a!#9'|u!#9'Tv!#9'Nv!#9'2m!#9'&Q!#8~%f!#8~-oK!#8~:f!#8~ssQ2Z!}g$sQ1}Q1sf[Q1s!#8~0}Q17Q1vQ1|!sA$Q1vQ2]Q!#xR%!#8~%u!sD$!#yK-!#8~4|g010_S3w!#8\,!#o^,fH!#9'&m!#9'3l!#Km&!#9/-lQ2`Q2mO1S3x!#970lQ3xO2S3y!#97/l!#977!#ya%z!#978zQ!#97/{!t3'y!#97,l!#97+y!#97,lO2S3{!#97'y!#97~!#973!uu$|O3S3}!#97sq!#KH,XO1S3~O2S40!#9JuxO2S41!#9J6kO2S42Q3~!#9JMl!#9J?{!#9J~36Q3q!#9J&43!#9JE43!#9J`r!#9J/42!#9JHl!vp%!#9Jnz!#9JspO3S44!#9JO!yE$5!#9J4l!#9J{44Q!{y+!#9JI45!wD$!#9JH45Q3x!#9J/y!#9J/t!$#7,2g!w]$!#9J9r!#9Jr20Q29Q10!s/$7Q20fZQ20!#9J/27Q17Q21Q26!sA$!s1$]!$0e&!#9J'26!$1I0!#9J326Q!#9E/!$%^,fD!#9E<y!#9E6yQ!#9=2y!#9=$46!#9=/y!#9=646f2O2Q24!#9=747Q!#9=-25!s\&23!#9=,y!#5<'46!#9=,yO2S48!#9=&23!#9=~!#9=222O2S49O3S4:!#9=s}Q!#9&v!u%%;!#9&6!x:$<!#9&Py!#9&>48!#9&~36Q3}!#9&'=!#9&F=!#9&_41!#9&0<!#9&Hy!#9&s47!#9&s|O3S4>!#9&O!yE$?!#9&4y!#9&|>!#9&T?!#9&N?!#9&146!#9&2~!#9&-3T!#9&:~!#9&o10Q29Q2@Q29fYQ29!#8y0@Q17Q2:Q2?!sA$!s1$!$6t+!$:Z'!s8,?!$A@0!#9'4?Q!$6q-!$;G-fCQ2_!s8$`Q2a!$;_,1O1S4@!#8m/23Q4@O2S4A!#8m-2!$6k74A!#8m$=!#8m8BQ!#8m/>!#8m&<!#8m+2!$6a/!tp&l!$1m023O2S4C!#8z'<!#8z~!#8z3;O2S4D!#7x3!#8wc4:!#K6,WO1S4EO2S4F!#92u;O2!#9/5!#9I$GQ4E!#9/L23!#9/?C!#9/~36Q4:!#9/'H!#9/FH!#9/`;!#9/0G!#9/G23!vp%!#9/nB!#9/r!#A3$I!#9/N!yE%J!#9/323!#9/|IQ!{v+!#9/JJ!wD$!#9/IJQ4@!#9//A!$&A1!#8g%!$P`+!#8gfO4!s$'Q!$O_'!$N3-4KeQ4Kg014jp,2st!sD'!#8$%!$Px%16Kp,1Wg017US4LQ1@Q!$_R&Q13Q2<O4Q2pQ1@O1S4MO3S4N!#JI,=g0185S4OQ4N!$6c$7g019:S4!$NA$D!zx%2Q3Nf1Q2<O2O2O1Q3TQ4Op,1Wf2O2f0Q!sT/3!sT%3!sT/p,1WQ19!tT&Qg019SQ1@Q4Q!tx'>!u/$Bf2O3!sq,!$T++!sq$S4R!#9U6SQ4Of1f8O2i2B3WIN!s?$B!#;U%!t-1Q4MO3Q!sn7g01:5Q4OQ4Mf7O2e!se$B!s\$!$cT%Q4QQ!t;':!~`$!sG$!t-2LQ1@f4f3O3!t7:!t2$!sL$3f2O3f;!sq'!sQ-3f0!tB5=!tB@!xd+f5f4O!tO@2Y!ww+f4f>!wv%>f3!wu&4Of2f>O2f0f4f3g01:QQ18!t104f3O4S4TQ4TO3!tW&4T!x'$3!s3&O2!tO$!x:+!#=]+<!#?%-!u[%LQ2qg01:kS4Ug01;WS4V!z[%<@S4WQ1=Q2kO2Q!s<$Q!s7&iO2S4X!s4'gQ2hO1!tD%g01<iS4YO2!t%%Q4U!sa1j!sr,!sg+h!u$&!s]$!#4d%!u9%!#4h&!$B:$!s+%s!u}$O2f2!#5$&O4f1!s>&3O2O4!#;-Ag01=US4Z!#;JU!$Bn$UO2S4[Q3!$Bi,!#N3G!#6Q$[Q4DO3S4\!sa&!#@Z,!t~<>9S4]!t/8!u=W!u2&7!u2I7g01>]S4^Q!u%-O6!u'+!tgn32!tgPQ4^Q3F!tb-O8!#?SHi2C4__x3!s4$Ci2D4__x!#ZQ$DQ!|,/!}`%3!#7F$Df2Q1Ef3Q2;!}f$2!~#+2!~#%!sE$4!sE+g01?DS4_!~f%!sS&2!#7L'f4!sj$!sF'!s+2!#@k0C!s+$Df0Q13f5f@f6f1f<O6!#<M,2f!$gG'!#7x&4O3!$YZ$Q2c!#3N27f6O4!s5,2f1O4S4`!#3Z+`f5O3f0O3O!vE%<i2E3hi'!s3$Ei2F3lo!s3%FO1O4!#6Z'!#4<%f>!#7p'i2G2I!$^3$Gi2H2W!s]%!s8%!#B@%!#=b$i2I1pi2J1zn200112I01012112J12Ji2K1!$EO$Kf0p,3WIN!ux&3i2L2_!sw%Li2M2Hx!s2$M!$A~AMi2N1!sQ%Ng01?ap,1WQ4NO2ep,2MU!#QU%p,2ERp,2E!s0$Ap,2EGp,2ESp,3ERsf0O>i2O3CX'!t\$Oi2P2S!t\%Pi2Q2GR!s2$Q!$C\Bi2R2A!sR%R!sRES2GL!s2$S!sRET2C!{g%Ti2U2C5!s2$U!s^EV2C!{}%V!#BKBi2W2C!y@%W!sREX2C!$U8$X!sREY2C!$UV$Y!#CwC!uFDZ2WF!s2$Z!sR?2!sR$[2H!vR%[i2\2H!vR%\i2]2H!v2%]i2^2H!uj%^i2_2H!uJ%_i2`2H!u&%`o").
Qed.
End CTXFRAME.

(** standard return-state post of [nontrivial_free] fragments that reach [ret] *)
Definition rntf_ret_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (st : mstate) (m : word -> option byte) (st' : mstate) (a0v a1v : word) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0v a1v a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ rpres_except (rfree_fp st lo (bv_unsigned sp)) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rmrep st' m'.
End CANSEC1.
