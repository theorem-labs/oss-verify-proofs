(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Step MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require ZtLawsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_ipushPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA ZtRepA ZtRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP A_minvA A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt A_infwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require QueryAccessA InflatePushSeparateA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.

 
Local Lemma header m la ha id hd :
  ZtRepA.head_repA m la ha (id,hd) -> A_infwStmt.hrepA m ha id hd.
Proof.
  intros (live & (p & address & _ & record) & extra & name & comment).
  assert (buffer : forall key o, ZtRepA.obuf_cellsA m la ha key o -> A_infwStmt.obuf_cells0A m ha key o).
  { intros key [bytes|] represented; [|exact I]. destruct represented as (q & at_q & _ & contents).
    exists q. exact (conj at_q contents). }
  split; [exact live|]. split; [now exists p|].
  exact (conj (buffer _ _ extra) (conj (buffer _ _ name) (buffer _ _ comment))).
Qed.

 
Local Lemma owner m la ha id hd r :
  ZtRepA.head_repA m la ha (id,hd) -> In r (ZtRepA.head_rangesA ha (id,hd)) ->
  LibRepA.in_lib_arenaA la (fst r) (snd r) /\ 0 <= snd r.
Proof.
  intros (_ & (p & address & record & _) & extra & name & comment) member.
  assert (buffer : forall key o, ZtRepA.obuf_cellsA m la ha key o -> In r (ZtRepA.obuf_rangeA ha key o) ->
    LibRepA.in_lib_arenaA la (fst r) (snd r) /\ 0 <= snd r).
  { intros key [bytes|] cells hit; [|contradiction]. destruct cells as (q & at_q & placement & _).
    unfold ZtRepA.obuf_rangeA in hit; rewrite at_q in hit. destruct hit as [<-|[]]. split; [exact placement|cbn; lia]. }
  unfold ZtRepA.head_rangesA in member. rewrite address in member.
  apply in_app_or in member as [[<-|[]]|member]; [split; [exact record|cbn; lia]|].
  apply in_app_or in member as [hit|member]; [exact (buffer _ _ extra hit)|].
  apply in_app_or in member as [hit|hit]; [exact (buffer _ _ name hit)|exact (buffer _ _ comment hit)].
Qed.

Local Lemma apart m t la ha id hd :
  ZtRepA.trepA m t la ha -> In (id,hd) (DslZlibS.zt_heads t) ->
  ZtRepA.ranges_apartA (ZtRepA.head_rangesA ha (id,hd)).
Proof.
  intros (_ & _ & _ & _ & _ & all & _) member. apply in_split in member as (prefix & suffix & heads).
  unfold ZtRepA.trep_rangesA in all. rewrite heads, flat_map_app in all. cbn [flat_map] in all.
  eapply ZtLawsPfA.apart_sublA; [|exact all].
  apply A_ipushPA.sublA_pre20, A_ipushPA.sublA_pre20, A_ipushPA.sublA_pre20, A_ipushPA.sublA_post20.
Qed.

Section Caller.
Context {rc : runConstT}.
Variables (F : actxA) (R : ExecF.footprint) (st : AsanCtrl.astate) (m : mem)
  (la lbl : list (AsanCtrl.aptr * Z * Z)).
Hypothesis heap : AMalloc_iface.AHEAP AI (ac_L F) R st (A_minvA.LBa F la lbl) m.

Lemma input_tail d inp :
  scratch_okA m d la -> rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (Z_to_bv 64 inp)] ->
  0 <= inp < 2^64 -> exists p, In (p,inp-16,8208) (A_minvA.scr_tailA la).
Proof.
  intros (_ & _ & _ & _ & prefix & p1 & p2 & p3 & p4 & a1 & a2 & a3 & a4 & j1 & j2 & j3 &
    layout & pointer & _) loaded bounded.
  assert (tail : In (p1,a1,8208) (A_minvA.scr_tailA la)).
  { unfold A_minvA.scr_tailA. rewrite layout, length_app. cbn [length].
    replace (length prefix + 4 - 3)%nat with (S (length prefix)) by lia.
    rewrite skipn_app, skipn_all2 by lia. replace (S (length prefix) - length prefix)%nat with 1%nat by lia.
    cbn. tauto. }
  assert (member : In (p1,a1,8208) (ac_lb F ++ la ++ lbl)).
  { apply in_or_app; right; apply in_or_app; left; now apply A_minvA.In_scr_tailA. }
  destruct (A_minvA.blkA_range AI _ _ _ _ _ _ _ _ heap member) as [extent _].
  destruct (ABase.ablk_lin _ _ extent) as (_ & low & _ & high).
  change (0 <= a1) in low. change (a1+8208+8 <= 2^47) in high.
  pose proof (f_equal bv_unsigned (A_hinsPfA.rw_cells_C8_eqHA _ _ _ _ loaded pointer)) as value.
  rewrite !unsigned_lit in value by lia. now exists p1; replace (inp-16) with a1 by lia.
Qed.

Definition ready (d : dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) ha pv ist inp len lo (sp : word) hp :=
  let id := is_head ist in let hd := DslZlib.hd_lookup (DslZlibS.zt_heads (d_t d)) id in
  A_infwStmt.head_atA ha ist hp /\ (hp <> 0 -> A_infwStmt.hrepA m ha id hd) /\
  (id <> 0 -> A_infwStmt.hfitA hd) /\
  (id <> 0 -> forall r, In r (ZtRepA.head_rangesA ha (id,hd)) ->
    A_infwStmt.in_blocksA ((ac_lb F ++ la) ++ lbl) (fst r) (snd r) /\ amem_rng (fst r) (snd r) /\
    AddrAUS.img_hi <= fst r /\ (fst r + snd r <= lo \/ bv_unsigned sp <= fst r) /\
    A_irwStmt.slice_okIA R m (fst r) (snd r)) /\
  (id <> 0 -> ZtRepA.ranges_apartA (ZtRepA.head_rangesA ha (id,hd))) /\
  (id <> 0 -> forall a, A_infwStmt.hfpA ha id hd a ->
    ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) lbl) (LibRepA.inf_blksA ist) a /\
    ~ (inp-4 <= a < inp+len)).

Theorem from_driver d ps ha slot z ist pv inp len lo sp :
  LibRepFullA.librepFullAH ha m d ps la lbl -> (slot < 16)%N ->
  h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_inf z ist) -> nth (N.to_nat slot) ps 0 = pv ->
  scratch_okA m d la -> rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (Z_to_bv 64 inp)] ->
  0 <= inp < 2^64 -> len <= 8192 -> ATOP <= lo -> exists hp, ready d ha pv ist inp len lo sp hp.
Proof.
  intros (_ & [table _] & _ & _ & streams & _ & size & _ & _ & invariant & _) small selected word
    scratch loaded bounded length top.
  set (id := is_head ist). set (hd := DslZlib.hd_lookup (DslZlibS.zt_heads (d_t d)) id).
  destruct (Z.eqb_spec id 0) as [zero|live].
  - exists 0. unfold ready, A_infwStmt.head_atA; fold id. rewrite zero. cbn [Z.eqb]. tauto.
  - pose proof invariant as (_ & _ & _ & ids & _ & fits & _).
    set (e := nthN slot (d_h d) h_empty). fold e in selected.
    assert (present : In e (d_h d)) by (unfold e; rewrite nthN_nth; apply nth_In; rewrite size; lia).
    destruct (ids e z ist present selected) as [zero|hit]; [contradiction|].
    pose proof (A_ipushPA.hd_lookup_In20 _ _ hit) as stored. fold id hd in stored.
    pose proof table as (_ & _ & records & _). pose proof (proj1 (Forall_forall _ _) records _ stored) as complete.
    pose proof complete as (_ & (hp & pointer & _) & _).
    exists hp. unfold ready. fold id hd. split.
    + unfold A_infwStmt.head_atA. fold id. rewrite (proj2 (Z.eqb_neq _ _) live). exact pointer.
    + split; [intros _; exact (header m la ha id hd complete)|].
      split; [intros _;exact (fits e z ist present selected live)|]. split.
      * intros _ r hit_r. destruct (owner m la ha id hd r complete hit_r) as ((b & pay & base & size_b) & nonnegative).
        assert (arena : In b (A_minvA.lib_arenaA la)) by now apply LibRepAP.pay_arenaA_sub.
        assert (member : In b (ac_lb F ++ la ++ lbl)) by (apply in_or_app;right;apply in_or_app;left;now apply A_minvA.In_lib_arenaA).
        destruct (A_minvA.blkA_range AI _ _ _ _ _ _ _ _ heap member) as (extent & _ & below).
        split; [exists b; rewrite <- app_assoc; split; [exact member|lia]|].
        split; [clear -extent base size_b; unfold amem_rng, HIGHMEM_LO, ShadowA.SHB, ABase.ablk, ABase.AIMG_HI, ABase.KLS in *; intuition lia|].
        split; [pose proof (proj1 (ABase.ablk_lin _ _ extent)); unfold ABase.AIMG_HI in *; lia|].
        split; [left; lia|]. intros p n lower upper pos.
        eapply (QueryAccessA.slice F R st m la lbl heap b (A_minvA.In_LBa_l _ _ _ _ member));
          [lia|lia|exact pos].
      * split; [intros _;exact (apart m (d_t d) la ha id hd table stored)|].
        intros _ a (r & hit_r & covered).
        assert (in_table : ZtRepA.tfpA (d_t d) la ha a).
        { eapply ZtRepLawsA.tfpA_of_range; [eapply ZtRepLawsA.head_rangeA_in; eassumption|exact covered]. }
        destruct (ZtRepLawsA.head_rangeA_arena m la ha _ r a complete hit_r covered) as (b & arena & inside).
        assert (away := InflatePushSeparateA.distinct F la lbl (ac_L F) R st m heap b).
        split.
        -- intro used. eapply (streams (N.to_nat slot) a ltac:(lia)); [right;exists z,ist;unfold e in selected;now rewrite <- nthN_nth|now rewrite word|exact in_table].
        -- split.
           ++ intros (key & other & _ & mapped & touch). eapply (away other a arena); [apply in_or_app;right;eapply LibBlkMapA.bmapA_In;exact mapped|exact inside|exact touch].
           ++ destruct (input_tail d inp scratch loaded bounded) as (p & tail). intro touch.
              eapply (away (p,inp-16,8208) a arena); [apply in_or_app;now left|exact inside|].
              change (inp-16 <= a < inp-16+8208). lia.
Qed.
End Caller.
