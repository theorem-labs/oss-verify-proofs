(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require ZtRepA ZtLawsA ZtLawsPfA ZtSyncA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zi Require A_irwStmt A_infwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_hsiteS A_ksiteA ShadowKitA A_tr_20A ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
Lemma inf_flushes_eq20 : forall bb, 0 <= bb < 256 ->
  ZArmsGen.inf_flushes (Z.to_N bb mod 5)%N = ASegKitA.inf_flushA (bb mod 5).
Proof.
  intros bb H. change 5%N with (Z.to_N 5). rewrite <- Z2N.inj_mod by lia.
  assert (C : bb mod 5 = 0 \/ bb mod 5 = 1 \/ bb mod 5 = 2 \/ bb mod 5 = 3 \/ bb mod 5 = 4)
    by (pose proof (Z.mod_pos_bound bb 5 ltac:(lia)); lia).
  destruct C as [E|[E|[E|[E|E]]]]; rewrite E; reflexivity.
Qed.

 
Lemma hd_lookup_In20 : forall (l : list (Z * gz_header)) id, In id (map fst l) -> In (id, hd_lookup l id) l.
Proof.
  intros l id H. destruct (ZtLawsPfA.hd_splitA l id (hd_lookup l id) H) as (pre & g0 & post & E & _ & L & _).
  rewrite L, E. apply in_or_app. right. left. reflexivity.
Qed.

 
Lemma pay_arena_tail20 : forall (LA0 : list ablk3) b4 b3 b2 b1, A_hsiteS.pay_arenaA (LA0 ++ [b4; b3; b2; b1]) = LA0.
Proof.
  intros LA0 b4 b3 b2 b1. unfold A_hsiteS.pay_arenaA. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 4)%nat with (length LA0) by lia.
  rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. apply app_nil_r.
Qed.

Lemma sublA_pre20 {A} : forall (l a l' : list A), ZtLawsPfA.sublA l l' -> ZtLawsPfA.sublA l (a ++ l').
Proof. intros l a l' H. exact (ZtLawsPfA.sublA_app [] a l l' (ZtLawsPfA.sublA_nil_l a) H). Qed.
Lemma sublA_post20 {A} : forall (l l' : list A), ZtLawsPfA.sublA l (l ++ l').
Proof.
  intros l l'. rewrite <- (app_nil_r l) at 1.
  exact (ZtLawsPfA.sublA_app l l [] l' (ZtLawsPfA.sublA_refl l) (ZtLawsPfA.sublA_nil_l l')).
Qed.

Section P20P.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).

   
  Lemma blk_slice20 : forall L RNG st (LBx : list ablk3) FK m (b : ablk3) P n,
    AHEAPa L RNG st (map to_ablock LBx ++ FK) m -> In b LBx ->
    ab3_addr b <= P -> P + n <= ab3_addr b + ab3_size b -> A_irwStmt.slice_okIA RNG m P n.
  Proof.
    intros L RNG st LBx FK m [[p A] k] P n HP Hb H1 H2 P' n' Q1 Q2 Q3.
    assert (IN : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A k) (map to_ablock LBx ++ FK))
      by (apply in_or_app; left; exact (in_map to_ablock _ _ Hb)).
    unfold ab3_addr, ab3_size in H1, H2. cbn [fst snd] in H1, H2.
    exact (A_ksiteA.blk_factsK AI L RNG st _ m p A k P' n' HP IN ltac:(lia) ltac:(lia) Q3).
  Qed.

   
  Lemma blk_apart_split20 : forall L RNG st (LP L1 L2 LS : list ablk3) FK m (b1 b2 : ablk3),
    AHEAPa L RNG st (map to_ablock (LP ++ L1 ++ L2 ++ LS) ++ FK) m -> In b1 L1 -> In b2 L2 ->
    ab3_addr b1 + ab3_size b1 <= ab3_addr b2 \/ ab3_addr b2 + ab3_size b2 <= ab3_addr b1.
  Proof.
    intros L RNG st LP L1 L2 LS FK m b1 b2 HP H1 H2.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (NE : to_ablock b1 <> to_ablock b2).
    { intros E. apply NoDup_app_remove_r in ND. rewrite !map_app in ND.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.LibRepAP.nodup_app_lA in ND.
      rewrite app_assoc in ND. apply NoDup_app_remove_r in ND.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.LibRepAP.nodup_app_disjA _ _ (to_ablock b1) ND);
        [apply in_map; exact H1| rewrite E; apply in_map; exact H2]. }
    assert (I1 : In (to_ablock b1) (map to_ablock (LP ++ L1 ++ L2 ++ LS) ++ FK)).
    { apply in_or_app; left. apply in_map. apply in_or_app; right. apply in_or_app; left. exact H1. }
    assert (I2 : In (to_ablock b2) (map to_ablock (LP ++ L1 ++ L2 ++ LS) ++ FK)).
    { apply in_or_app; left. apply in_map. apply in_or_app; right. apply in_or_app; right. apply in_or_app; left.
      exact H2. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP I1 I2 NE) as D.
    destruct b1 as [[p1 A1] n1], b2 as [[p2 A2] n2]. unfold ab3_addr, ab3_size. cbn in D |- *. lia.
  Qed.

   
  Lemma shz0_gran20 : forall m P len k, shz0 psegs m P len -> P mod 8 = 0 -> 0 <= P -> P + len <= 2 ^ 60 ->
    0 <= k -> 8 * k + 8 <= len -> u8ro psegs m (Z.shiftr (P + 8 * k) 3 + SHB) [Z_to_bv 8 0].
  Proof.
    intros m P len k SZ P8 P0 PT K0 KL.
    pose proof (ShadowKitA.shz0_sub psegs m P len (P + 8 * k) 8 P0 ltac:(lia) ltac:(lia) ltac:(lia) PT SZ) as S1.
    unfold shz0 in S1.
    assert (N1 : nshz (P + 8 * k) 8 = 1%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((P + 8 * k + 8 - 1) / 8) with ((P + 8 * k) / 8) by (clear - P8 P0 K0; Z.div_mod_to_equations; lia).
      replace ((P + 8 * k) / 8 - (P + 8 * k) / 8 + 1) with 1 by lia. reflexivity. }
    rewrite N1 in S1. exact S1.
  Qed.
End P20P.

Section P20Q.
  Context {rc : runConstT}.

   
  Lemma arena_chain_cellA20 : forall m head ar LA b A sz, arena_chain psegs m head ar LA -> In (b, A, sz) LA ->
    exists nx, rw_cells psegs m A [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 sz)].
  Proof.
    intros m head ar. revert head. induction ar as [|[b0 t] ar IH]; intros head [|[[b' A'] sz'] LA] b A sz CH Hin;
      cbn in CH, Hin; try contradiction.
    destruct CH as (Eb & Es & Eh & A0 & T & nx & CELLS & CH'). destruct Hin as [E|Hin].
    - injection E as E1 E2 E3. subst. exists nx. exact CELLS.
    - exact (IH nx LA b A sz CH' Hin).
  Qed.

   
  Lemma pad0_20 : forall m A nx, rw_cells psegs m A [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 8208)] ->
    bytes_at psegs m (A + 16 - 4) (to_bytes [0; 0; 0; 0]).
  Proof.
    intros m A nx CC.
    pose proof (proj1 (rw_cells_app psegs m A [C8 (Z_to_bv 64 nx)] [C8 (Z_to_bv 64 8208)]) CC) as [_ CS2].
    change (Z.of_nat (cells_size [C8 (Z_to_bv 64 nx)])) with 8 in CS2.
    pose proof (rw_cells_bytes_at _ _ _ _ CS2) as ZB2.
    replace (cells_bytes [C8 (Z_to_bv 64 8208)]) with (to_bytes [16; 32; 0; 0] ++ to_bytes [0; 0; 0; 0]) in ZB2
      by (vm_compute; repeat first [apply bv_eq; vm_compute; reflexivity | f_equal]).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_app in ZB2. destruct ZB2 as [_ ZB2].
    replace (A + 8 + Z.of_nat (length (to_bytes [16; 32; 0; 0]))) with (A + 16 - 4) in ZB2 by (cbn; clear; lia).
    exact ZB2.
  Qed.

   
  Lemma flush_sh20 : forall m fl, shz psegs m A_tr_20A.A_FLUSHES20 20 -> 0 <= fl < 5 ->
    exists kf, u8ro psegs m (Z.shiftr (A_tr_20A.A_FLUSHES20 + 4 * fl) 3 + SHB) [Z_to_bv 8 kf]
      /\ (kf = 0 \/ (1 <= kf <= 7 /\ (A_tr_20A.A_FLUSHES20 + 4 * fl) mod 8 + 3 < kf)).
  Proof.
    intros m fl (r & SL & U) FL. unfold shz_bytes in U.
    replace (nshz A_tr_20A.A_FLUSHES20 20) with 3%nat in U by (vm_compute; reflexivity).
    cbn [Nat.pred repeat app] in U. unfold u8ro, shadow_of in *.
    change [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 r] with ([Z_to_bv 8 0] ++ [Z_to_bv 8 0] ++ [Z_to_bv 8 r]) in U.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_app in U. destruct U as [U0 U12].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_app in U12. destruct U12 as [U1 U2].
    cbn [length Z.of_nat Pos.of_succ_nat] in U1, U2.
    assert (C : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4) by lia.
    destruct C as [E|[E|[E|[E|E]]]]; subst fl.
    - exists 0. split; [exact U0| left; reflexivity].
    - exists 0. split; [| left; reflexivity].
      replace (Z.shiftr (A_tr_20A.A_FLUSHES20 + 4 * 1) 3 + SHB) with (Z.shiftr A_tr_20A.A_FLUSHES20 3 + SHB) by reflexivity.
      exact U0.
    - exists 0. split; [| left; reflexivity].
      replace (Z.shiftr (A_tr_20A.A_FLUSHES20 + 4 * 2) 3 + SHB) with (Z.shiftr A_tr_20A.A_FLUSHES20 3 + SHB + 1)
        by reflexivity.
      exact U1.
    - exists 0. split; [| left; reflexivity].
      replace (Z.shiftr (A_tr_20A.A_FLUSHES20 + 4 * 3) 3 + SHB) with (Z.shiftr A_tr_20A.A_FLUSHES20 3 + SHB + 1)
        by reflexivity.
      exact U1.
    - exists r. split.
      + replace (Z.shiftr (A_tr_20A.A_FLUSHES20 + 4 * 4) 3 + SHB) with (Z.shiftr A_tr_20A.A_FLUSHES20 3 + SHB + 1 + 1)
          by reflexivity.
        exact U2.
      + unfold shz_last_ok in SL. destruct SL as [SL|SL]; [left; exact SL| right].
        unfold A_tr_20A.A_FLUSHES20 in *. cbn in SL |- *. lia.
  Qed.

   
  Lemma obuf_cells0_of20 : forall m LA HA key o, ZtRepA.obuf_cellsA m LA HA key o -> A_infwStmt.obuf_cells0A m HA key o.
  Proof.
    intros m LA HA key [l|] H; [| exact I]. destruct H as (p & E & _ & R & P0 & P1 & P2 & P3).
    exists p. split; [exact E|]. split; [exact R|]. split; [exact P0|]. split; [exact P1|]. split; [exact P2| exact P3].
  Qed.

  Lemma hrep_of_head20 : forall m LA HA id g, ZtRepA.head_repA m LA HA (id, g) -> A_infwStmt.hrepA m HA id g.
  Proof.
    intros m LA HA id g (I0 & (s & Es & _ & GC) & O1 & O2 & O3).
    split; [exact I0|]. split; [exists s; split; assumption|].
    split; [exact (obuf_cells0_of20 _ _ _ _ _ O1)|].
    split; [exact (obuf_cells0_of20 _ _ _ _ _ O2)| exact (obuf_cells0_of20 _ _ _ _ _ O3)].
  Qed.

  Lemma head_rep_lookup20 : forall m t LA HA id, ZtRepA.trepA m t LA HA -> In id (map fst (zt_heads t)) ->
    ZtRepA.head_repA m LA HA (id, hd_lookup (zt_heads t) id).
  Proof.
    intros m t LA HA id TR Hin. pose proof TR as (_ & _ & FH & _). rewrite Forall_forall in FH.
    apply FH. apply hd_lookup_In20. exact Hin.
  Qed.

  Lemma head_ranges_apart20 : forall m t LA HA id, ZtRepA.trepA m t LA HA -> In id (map fst (zt_heads t)) ->
    ZtRepA.ranges_apartA (ZtRepA.head_rangesA HA (id, hd_lookup (zt_heads t) id)).
  Proof.
    intros m t LA HA id TR Hin. pose proof TR as (_ & _ & _ & _ & _ & RA & _).
    destruct (ZtLawsPfA.hd_splitA (zt_heads t) id (hd_lookup (zt_heads t) id) Hin) as (pre & g0 & post & E & _ & L & _).
    rewrite L. unfold ZtRepA.trep_rangesA in RA. rewrite E, flat_map_app in RA. cbn [flat_map] in RA.
    eapply ZtLawsPfA.apart_sublA; [| exact RA].
    apply sublA_pre20. apply sublA_pre20. apply sublA_pre20. apply sublA_post20.
  Qed.

  Lemma head_ranges_tfp20 : forall t LA HA id r a, In id (map fst (zt_heads t)) ->
    In r (ZtRepA.head_rangesA HA (id, hd_lookup (zt_heads t) id)) -> fst r <= a < fst r + snd r -> ZtRepA.tfpA t LA HA a.
  Proof.
    intros t LA HA id r a Hin Hr Ha. right. exists r. split; [| exact Ha].
    unfold ZtRepA.trep_rangesA. apply in_or_app; right. apply in_or_app; right.
    apply in_flat_map. exists (id, hd_lookup (zt_heads t) id). split; [apply hd_lookup_In20; exact Hin| exact Hr].
  Qed.

  Lemma obuf_range_arena20 : forall m LA HA key o r, ZtRepA.obuf_cellsA m LA HA key o ->
    In r (ZtRepA.obuf_rangeA HA key o) ->
    exists b, In b (A_hsiteS.pay_arenaA LA) /\ ab3_addr b + 16 <= fst r /\ fst r + snd r <= ab3_addr b + ab3_size b
              /\ 0 <= snd r.
  Proof.
    intros m LA HA key [l|] r H Hr; [| destruct Hr].
    destruct H as (p & E & (b & Hb & Eb & Sb) & _). unfold ZtRepA.obuf_rangeA in Hr. rewrite E in Hr.
    destruct Hr as [<-|[]]. exists b. cbn [fst snd]. split; [exact Hb| lia].
  Qed.

  

  Lemma obuf_range_kept20 : forall HA key o o', ZtSyncA.buf_keptA o o' ->
    ZtLawsPfA.sublA (ZtRepA.obuf_rangeA HA key o') (ZtRepA.obuf_rangeA HA key o).
  Proof.
    intros HA key o [l'|] K; [| apply ZtLawsPfA.sublA_nil_l].
    destruct K as (l & -> & EL). unfold ZtRepA.obuf_rangeA. destruct (HA key);
      [rewrite EL; apply ZtLawsPfA.sublA_refl| apply ZtLawsPfA.sublA_refl].
  Qed.
  Lemma head_ranges_kept20 : forall HA id g g' r, ZtSyncA.bufs_keptA g g' ->
    In r (ZtRepA.head_rangesA HA (id, g')) -> In r (ZtRepA.head_rangesA HA (id, g)).
  Proof.
    intros HA id g g' r (KE & KN & KC & _). apply ZtLawsPfA.sublA_incl. unfold ZtRepA.head_rangesA.
    apply ZtLawsPfA.sublA_app; [apply ZtLawsPfA.sublA_refl|].
    apply ZtLawsPfA.sublA_app; [apply obuf_range_kept20; exact KE|].
    apply ZtLawsPfA.sublA_app; apply obuf_range_kept20; assumption.
  Qed.

   
  Lemma out_cells20 : forall m A (out : list Z) cap junk, 0 <= zlength out <= cap ->
    rw_cells psegs m A [CB (length out) (to_bytes out); CB (Z.to_nat (cap - zlength out)) junk] ->
    exists jo, rw_cells psegs m A [CB (Z.to_nat cap) jo].
  Proof.
    intros m A out cap junk R H.
    pose proof (rw_cells_merge psegs m A [] [CB (length out) (to_bytes out); CB (Z.to_nat (cap - zlength out)) junk] [] H)
      as X.
    cbn [app cells_size csize] in X. rewrite Nat.add_0_r in X. eexists.
    replace (Z.to_nat cap) with (length out + Z.to_nat (cap - zlength out))%nat; [exact X|].
    unfold zlength in R |- *. lia.
  Qed.

   
  Lemma head_ranges_arena20 : forall m LA HA id g r, ZtRepA.head_repA m LA HA (id, g) ->
    In r (ZtRepA.head_rangesA HA (id, g)) ->
    exists b, In b (A_hsiteS.pay_arenaA LA) /\ ab3_addr b + 16 <= fst r /\ fst r + snd r <= ab3_addr b + ab3_size b
              /\ 0 <= snd r.
  Proof.
    intros m LA HA id g r (I0 & (s & Es & (b & Hb & Eb & Sb) & _) & O1 & O2 & O3) Hr.
    unfold ZtRepA.head_rangesA in Hr. rewrite Es in Hr.
    apply in_app_or in Hr. destruct Hr as [[<-|[]]|Hr].
    - exists b. cbn [fst snd]. change (Z.of_N SIZEOF_gz_header) with 80 in *. split; [exact Hb| lia].
    - apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_range_arena20 _ _ _ _ _ _ O1 Hr)|].
      apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_range_arena20 _ _ _ _ _ _ O2 Hr)|].
      exact (obuf_range_arena20 _ _ _ _ _ _ O3 Hr).
  Qed.
End P20Q.
