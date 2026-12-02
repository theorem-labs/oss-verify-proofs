(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap GzCloseCalleeS GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzOpenS GzKeepSeqP RMalloc_iface RMalloc_ifaceP
  GzReadTopK GzReadTopN ZliftSeqDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section ErrWin.
  Context {rc : runConstT}.

   
  Lemma rd_freed_in_blks : forall g b, gz_msg_freed g = Some b -> In b (gz_blks g).
  Proof.
    intros g b E. unfold gz_msg_freed in E.
    destruct (gz_msg g) as [|bm sm] eqn:EM; [discriminate E|].
    destruct (gz_err g =? Z_MEM_ERROR); [discriminate E|]. injection E as <-.
    change (gz_blks g) with (gz_self g :: gz_owned g). right. exact (in_owned_msg g bm sm EM).
  Qed.

  Lemma rd_errx_drop : forall (st1 : PState) (d d1 : DS) (LB LBL LBL1 : list block) (m1 : mem) (SP p tR : Z)
      (g1 : gzst) (Xc : Z -> Prop) (a : Z),
    RMalloc_iface.RHEAP st1 (LB ++ LBL1) m1 ->
    LibBlkMap.lbl_rel (DState.d_blocks d) LBL -> List.NoDup (map fst (DState.d_blocks d)) ->
    LibBlkMap.lbl_rel (DState.d_blocks d1) LBL1 ->
    Forall (fun x => Z.of_N (fst x) < tR) (DState.d_blocks d) ->
    GzCallP.gz_bkeep d d1 LBL Xc ->
    (forall k', In k' LBL -> In k' LBL1 \/ (forall x, blk_addr k' <= x < blk_addr k' + blk_size k' -> Xc x)) ->
    (forall x, p + 120 <= x < p + 136 -> Xc x) ->
    (forall b0, gz_msg_freed g1 = Some b0 ->
       (forall k, LibBlkMap.bmap (DState.d_blocks d1) LBL1 b0 = Some k ->
          forall x, blk_addr k <= x < blk_addr k + blk_size k -> Xc x) \/ tR <= Z.of_N b0) ->
    ATOP <= SP ->
    GzOpenS.gz_error_x (LibBlkMap.bmap (DState.d_blocks d1) LBL1) p g1 a ->
    Xc a \/ (~ RMalloc_iface.rclient_addr (LB ++ LBL) SP a /\ ~ GzCallP.gz_in_blks LBL a).
  Proof.
    intros st1 d d1 LB LBL LBL1 m1 SP p tR g1 Xc a RH LR0 ND0 LR1 OLDd BK LEAVE HCELLS HMSG AS Ha.
    destruct Ha as [H|[H|(b0 & Eb0 & b1 & k & Hb1 & Ek & Hxk)]].
    - left. apply HCELLS. lia.
    - left. apply HCELLS. lia.
    - destruct Hb1 as [->|[]].
      destruct (HMSG b1 Eb0) as [HO|HF]; [left; exact (HO k Ek a Hxk)|].
      pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH) as NDA. rewrite map_app in NDA.
      pose proof (NoDup_app_remove_l _ _ NDA) as NDB1.
      apply (GzReadTopN.rd_fresh_drop st1 LB LBL LBL1 m1 SP Xc k a RH (LibBlkMap.bmap_In _ _ _ _ Ek)); [| exact LEAVE| exact AS| exact Hxk].
      intros k' Hk'L Hk'L1.
      destruct (GzReadTopK.rd_bmap_of_in _ _ k' LR0 ND0 Hk'L) as (x0 & e0 & Lx0 & Fx0 & Bx0).
      destruct (BK x0 e0 Lx0) as [Lx1|HXk']; [| right; intros x Hx; exact (HXk' k' Hk'L (eq_sym Fx0) x Hx)].
      left.
      destruct (GzReadTopK.rd_bmap_of_lookup _ _ x0 e0 LR1 Lx1) as (k0 & Bk0 & Ik0).
      assert (Nx : x0 <> b1).
      { intros ->. pose proof (GzKeepSeqP.lookup_some_in_k _ _ _ Lx0) as Ix.
        rewrite Forall_forall in OLDd. apply in_map_iff in Ix. destruct Ix as ([y v] & Ey & Iy). cbn in Ey. subst y.
        pose proof (OLDd _ Iy) as Hy. cbn in Hy. lia. }
      intros E.
      apply (GzReadTopK.rd_bmap_distinct _ _ x0 b1 k0 k LR1 NDB1 Bk0 Ek Nx).
      rewrite Ik0, Fx0. exact (eq_sym E).
  Qed.
  

  Lemma rd_old_kept : forall (dR d1 : DS) (LBLR LBL1 : list block) (es : list ZHooksD.zev) (p : Z) (gR g1 : gzst)
      (k : block) (a : Z),
    LibBlkMap.lbl_rel (DState.d_blocks dR) LBLR -> List.NoDup (map fst (DState.d_blocks dR)) ->
    LibBlkMap.lbl_rel (DState.d_blocks d1) LBL1 -> List.NoDup (map blk_id LBL1) ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n dR) (DState.d_blocks dR) -> 0 <= DState.d_alloc_n dR ->
    DState.d_alloc_n dR + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
    map fst (DState.d_blocks d1) = ZliftSeqDP.ids_replay es (map fst (DState.d_blocks dR)) ->
    GzRunS.gz_events_ok (DState.d_alloc_n dR) (gz_blks gR) [] es ->
    GzKeepSeqP.gz_oldkeep dR d1 -> GzCallP.gz_lkeep LibBlkMap.bmap dR d1 LBLR LBL1 ->
    gz_self g1 = gz_self gR -> gz_in_heap (LibBlkMap.bmap (DState.d_blocks d1) LBL1) g1 LBL1 ->
    In k LBLR -> blk_addr k <= a < blk_addr k + blk_size k ->
    ~ gzfp (LibBlkMap.bmap (DState.d_blocks dR) LBLR) p gR a ->
    exists x, LibBlkMap.bmap (DState.d_blocks d1) LBL1 x = Some k /\ Z.of_N x < DState.d_alloc_n dR.
  Proof.
    intros dR d1 LBLR LBL1 es p gR g1 k a LRR NDR LR1 NDB1 LTR T0 TB Eids EVO OKP LK SE HIH1 Hk Ha HNF.
    destruct (GzReadTopK.rd_bmap_of_in _ _ k LRR NDR Hk) as (x & e & Lx & Fx & Bx).
    assert (Xin : In x (map fst (DState.d_blocks dR))) by exact (GzKeepSeqP.lookup_some_in_k _ _ _ Lx).
    assert (Xlt : Z.of_N x < DState.d_alloc_n dR).
    { rewrite Forall_forall in LTR. apply in_map_iff in Xin. destruct Xin as ([y v] & Ey & Iy). cbn in Ey. subst y.
      exact (LTR _ Iy). }
    assert (S1 : exists e1, ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e1).
    { destruct (in_dec N.eq_dec x (gz_blks gR)) as [Own|NOwn].
      - destruct (N.eq_dec x (gz_self gR)) as [Self|NSelf].
        + destruct HIH1 as (_ & HIN1 & _).
          destruct (HIN1 (gz_self g1) (or_introl eq_refl)) as (k1 & Ek1 & _).
          rewrite SE, <- Self in Ek1.
          destruct (GzReadTopK.rd_lookup_of_bmap _ _ x k1 LR1 Ek1) as (e1 & L1 & _). exists e1. exact L1.
        + exfalso. apply HNF. right. exists x, k. split; [exact Own|]. split; [exact NSelf|]. split; [exact Bx| exact Ha].
      - apply GzReadTopK.rd_lookup_of_in. rewrite Eids.
        exact (GzReadTopK.rd_ids_replay_keep es (DState.d_alloc_n dR) (gz_blks gR) [] _ x EVO T0 TB Xin NOwn
                 (fun H => H) Xlt). }
    destruct S1 as (e1 & L1x).
    pose proof (OKP x e1 Xlt L1x) as LRx. rewrite Lx in LRx. injection LRx as <-.
    pose proof (LK x e k Lx L1x Bx) as Hk1.
    destruct (GzReadTopK.rd_bmap_of_lookup _ _ x e LR1 L1x) as (k2 & Ek2 & Ik2).
    assert (Ekk : k2 = k).
    { apply (GzReadTopK.rd_nodup_map_inj blk_id LBL1 k2 k NDB1 (LibBlkMap.bmap_In _ _ _ _ Ek2) Hk1). congruence. }
    subst k2. exists x. split; [exact Ek2| exact Xlt].
  Qed.

   
  Lemma rd_freed_not_self : forall (L : N -> option block) (g : gzst) (p : Z) b,
    gz_apart L g p -> blk_is L (gz_self g) p 248 -> gz_msg_freed g = Some b -> b <> gz_self g.
  Proof.
    intros L g p b Hap HS E. unfold gz_msg_freed in E.
    destruct (gz_msg g) as [|bm sm] eqn:EM; [discriminate E|].
    destruct (gz_err g =? Z_MEM_ERROR); [discriminate E|]. injection E as <-.
    exact (owned_not_self L g p bm Hap HS (in_owned_msg g bm sm EM)).
  Qed.

   
  Lemma rd_buf_client : forall (dR d1 : DS) (LB LBLR LBL1 : list block) (es : list ZHooksD.zev) (p : Z) (gR g1 : gzst)
      (SP a : Z),
    LibBlkMap.lbl_rel (DState.d_blocks dR) LBLR -> List.NoDup (map fst (DState.d_blocks dR)) ->
    LibBlkMap.lbl_rel (DState.d_blocks d1) LBL1 -> List.NoDup (map blk_id LBL1) ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n dR) (DState.d_blocks dR) -> 0 <= DState.d_alloc_n dR ->
    DState.d_alloc_n dR + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
    map fst (DState.d_blocks d1) = ZliftSeqDP.ids_replay es (map fst (DState.d_blocks dR)) ->
    GzRunS.gz_events_ok (DState.d_alloc_n dR) (gz_blks gR) [] es ->
    GzKeepSeqP.gz_oldkeep dR d1 -> GzCallP.gz_lkeep LibBlkMap.bmap dR d1 LBLR LBL1 ->
    gz_self g1 = gz_self gR -> gz_in_heap (LibBlkMap.bmap (DState.d_blocks d1) LBL1) g1 LBL1 ->
    ~ gzfp (LibBlkMap.bmap (DState.d_blocks dR) LBLR) p gR a ->
    RMalloc_iface.rclient_addr (LB ++ LBLR) SP a -> RMalloc_iface.rclient_addr (LB ++ LBL1) SP a.
  Proof.
    intros dR d1 LB LBLR LBL1 es p gR g1 SP a LRR NDR LR1 NDB1 LTR T0 TB Eids EVO OKP LK SE HIH1 HNF HC.
    destruct HC as [HS|[HI|(k & Hk & Ha)]]; [left; exact HS| right; left; exact HI|].
    right. right. apply in_app_or in Hk. destruct Hk as [HkB|HkR].
    - exists k. split; [apply in_or_app; left; exact HkB| exact Ha].
    - destruct (rd_old_kept dR d1 LBLR LBL1 es p gR g1 k a LRR NDR LR1 NDB1 LTR T0 TB Eids EVO OKP LK SE HIH1 HkR Ha HNF)
        as (x & Ek & _).
      exists k. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Ek)| exact Ha].
  Qed.

   
  Lemma rd_buf_not_errx : forall (st1 : PState) (dR d1 : DS) (LB LBLR LBL1 : list block) (m1 : mem)
      (es : list ZHooksD.zev) (p : Z) (gR g1 : gzst) (SP a : Z),
    LibBlkMap.lbl_rel (DState.d_blocks dR) LBLR -> List.NoDup (map fst (DState.d_blocks dR)) ->
    LibBlkMap.lbl_rel (DState.d_blocks d1) LBL1 ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n dR) (DState.d_blocks dR) -> 0 <= DState.d_alloc_n dR ->
    DState.d_alloc_n dR + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
    map fst (DState.d_blocks d1) = ZliftSeqDP.ids_replay es (map fst (DState.d_blocks dR)) ->
    GzRunS.gz_events_ok (DState.d_alloc_n dR) (gz_blks gR) [] es ->
    GzKeepSeqP.gz_oldkeep dR d1 -> GzCallP.gz_lkeep LibBlkMap.bmap dR d1 LBLR LBL1 ->
    gz_self g1 = gz_self gR -> gz_in_heap (LibBlkMap.bmap (DState.d_blocks d1) LBL1) g1 LBL1 ->
    RMalloc_iface.RHEAP st1 (LB ++ LBL1) m1 -> ATOP <= SP ->
    (forall b0, In b0 (gz_blks gR) -> In b0 (gz_blks g1) ->
       LibBlkMap.bmap (DState.d_blocks d1) LBL1 b0 = LibBlkMap.bmap (DState.d_blocks dR) LBLR b0) ->
    (forall b0, In b0 (gz_blks g1) -> In b0 (gz_blks gR) \/ DState.d_alloc_n dR <= Z.of_N b0) ->
    gz_apart (LibBlkMap.bmap (DState.d_blocks d1) LBL1) g1 p ->
    blk_is (LibBlkMap.bmap (DState.d_blocks d1) LBL1) (gz_self g1) p 248 ->
    ~ gzfp (LibBlkMap.bmap (DState.d_blocks dR) LBLR) p gR a ->
    RMalloc_iface.rclient_addr (LB ++ LBLR) SP a ->
    ~ GzOpenS.gz_error_x (LibBlkMap.bmap (DState.d_blocks d1) LBL1) p g1 a.
  Proof.
    intros st1 dR d1 LB LBLR LBL1 m1 es p gR g1 SP a LRR NDR LR1 LTR T0 TB Eids EVO OKP LK SE HIH1 RH AS MK NEW Hap HS
      HNF HC Hx.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH) as NDA. rewrite map_app in NDA.
    pose proof (NoDup_app_remove_l _ _ NDA) as NDB1.
    destruct Hx as [H|[H|(b0 & Eb0 & b1 & k & Hb1 & Ek & Hxk)]].
    - apply HNF. left. lia.
    - apply HNF. left. lia.
    - destruct Hb1 as [->|[]].
      pose proof (rd_freed_in_blks g1 b1 Eb0) as Ib1.
      destruct (NEW b1 Ib1) as [IR|IF].
      + apply HNF. right. exists b1, k. split; [exact IR|]. split.
        * rewrite <- SE. exact (rd_freed_not_self _ g1 p b1 Hap HS Eb0).
        * split; [rewrite <- (MK b1 IR Ib1); exact Ek| exact Hxk].
      + assert (Hk1 : In k (LB ++ LBL1)) by (apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Ek)).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ k RH Hk1) as (R1 & R2 & R3 & R4 & R5).
        destruct HC as [HS'|[[H1 H2]|(k' & Hk' & Ha')]]; [lia| lia|].
        apply in_app_or in Hk'. destruct Hk' as [HkB|HkR].
        * assert (NE : blk_id k <> blk_id k').
          { intros E. apply (GzReadTopN.rd_nodup_app_disj (map blk_id LB) (map blk_id LBL1) (blk_id k) NDA);
              [rewrite E; apply in_map; exact HkB| apply in_map; exact (LibBlkMap.bmap_In _ _ _ _ Ek)]. }
          pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ k k' RH Hk1
                        ltac:(apply in_or_app; left; exact HkB) NE) as DJ.
          lia.
        * assert (HNF' : ~ gzfp (LibBlkMap.bmap (DState.d_blocks dR) LBLR) p gR a) by exact HNF.
          destruct (rd_old_kept dR d1 LBLR LBL1 es p gR g1 k' a LRR NDR LR1 NDB1 LTR T0 TB Eids EVO OKP LK SE HIH1
                      HkR Ha' HNF') as (x & Ek' & Xlt).
          assert (Nx : x <> b1) by (intros ->; lia).
          pose proof (GzReadTopK.rd_bmap_distinct _ _ x b1 k' k LR1 NDB1 Ek' Ek Nx) as NE.
          pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ k k' RH Hk1
                        ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Ek'))
                        ltac:(intros E; apply NE; symmetry; exact E)) as DJ.
          lia.
  Qed.

   
  Lemma rd_bkeep_mono : forall (d d' : DS) (LBL : list block) (X X' : Z -> Prop),
    GzCallP.gz_bkeep d d' LBL X ->
    (forall k, In k LBL -> (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a) ->
       forall a, blk_addr k <= a < blk_addr k + blk_size k -> X' a) ->
    GzCallP.gz_bkeep d d' LBL X'.
  Proof.
    intros d d' LBL X X' BK HM x e Hx. destruct (BK x e Hx) as [H|H]; [left; exact H|].
    right. intros k Hk Ek. exact (HM k Hk (H k Hk Ek)).
  Qed.

   
  Lemma rd_in_heap_drop : forall (bl : list (N * (bptr * Z))) (LB LBL : list block) (g : gzst),
    gz_in_heap (LibBlkMap.bmap bl LBL) g (LB ++ LBL) -> gz_in_heap (LibBlkMap.bmap bl LBL) g LBL.
  Proof.
    intros bl LB LBL g (ND & HIN & HDJ). split; [exact ND|]. split; [| exact HDJ].
    intros b Hb. destruct (HIN b Hb) as (k & Ek & _). exists k. split; [exact Ek| exact (LibBlkMap.bmap_In _ _ _ _ Ek)].
  Qed.

   
  Lemma rd_bkeep_refl : forall (d : DS) (LBL : list block) (X : Z -> Prop), GzCallP.gz_bkeep d d LBL X.
  Proof. intros d LBL X x e Hx. left. exact Hx. Qed.

  

  Lemma rd_bkeep_freed : forall (d d' : DS) (LBL LBL' : list block) (p : Z) (g : gzst),
    GzCloseCalleeS.freed_post LibBlkMap.bmap d d' LBL LBL' (GzCloseCalleeS.msg_frees g) ->
    LibBlkMap.lbl_rel (DState.d_blocks d) LBL -> List.NoDup (map blk_id LBL) ->
    GzCallP.gz_bkeep d d' LBL (GzOpenS.gz_error_x (LibBlkMap.bmap (DState.d_blocks d) LBL) p g).
  Proof.
    intros d d' LBL LBL' p g FP LR NDB x e Hx.
    destruct FP as (_ & LK & _ & _). rewrite LK.
    destruct (existsb (N.eqb x) (GzCloseCalleeS.msg_frees g)) eqn:EF; [| left; exact Hx].
    right. intros k Hk Ek a Ha.
    apply existsb_exists in EF. destruct EF as (y & Iy & Ey). apply N.eqb_eq in Ey. subst y.
    unfold GzCloseCalleeS.msg_frees in Iy.
    destruct (gz_msg_freed g) as [bm|] eqn:Ef; [| destruct Iy].
    destruct Iy as [<-|[]].
    destruct (GzReadTopK.rd_bmap_of_lookup _ _ bm e LR Hx) as (kx & Ekx & Ikx).
    assert (Ekk : kx = k).
    { apply (GzReadTopK.rd_nodup_map_inj blk_id LBL kx k NDB (LibBlkMap.bmap_In _ _ _ _ Ekx) Hk). congruence. }
    subst kx.
    right. right. exists bm. split; [exact Ef|].
    exists bm, k. split; [left; reflexivity| split; [exact Ekx| exact Ha]].
  Qed.
End ErrWin.
