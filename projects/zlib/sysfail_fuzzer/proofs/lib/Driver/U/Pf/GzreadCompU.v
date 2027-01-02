(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun
  GzBoundS GzRdSFuel GzRunFacts GzErrorRun GzReadRunPf GzReadLfrS GzReadRunW2 GzRunS SysState GzRdErrno GzStrErrCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP ZliftSKitP GzReadP GzReadPW
  GzKeepSeqP ZliftSeqDP GzBmapLawsP GzBmapLaws2P GzFpKeepP GzReadLawsP GzReadLaws2P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzAvailPfU GzErrorNullU GzErrCallSegU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzreadTopWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzOpenSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GZ_STR_OUT_RO_lawSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzMsgRoKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzReadSUW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
Import ListNotations.
Open Scope Z_scope.

 
Definition gzread_tailv (bytes : list Z) (g1 : gzst) : Z :=
  if (length bytes =? 0)%nat then (if GzReadM.gz_serious g1 then -1 else 0) else Z.of_nat (length bytes).
Lemma tailv_range : forall bytes g1 len, Z.of_nat (length bytes) <= len <= 32768 -> -2^31 <= gzread_tailv bytes g1 < 2^31.
Proof. intros bytes g1 len H. unfold gzread_tailv. destruct (length bytes =? 0)%nat; [destruct (GzReadM.gz_serious g1)|]; lia. Qed.

Lemma ulit : forall z, 0 <= z < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z Hz. rewrite unsigned_lit by lia. reflexivity. Qed.

 
Lemma cells_field : forall m A cs n, rw_cells psegsUS m A cs ->
  rw_cells psegsUS m (A + Z.of_nat (cells_size (firstn n cs))) (firstn 1 (skipn n cs)).
Proof.
  intros m A cs n H. rewrite <- (firstn_skipn n cs) in H.
  destruct (GzAvailPfU.rw_cells_split2 m A _ _ H) as [_ H2].
  rewrite <- (firstn_skipn 1 (skipn n cs)) in H2.
  destruct (GzAvailPfU.rw_cells_split2 m _ _ _ H2) as [H3 _]. exact H3.
Qed.

 
Lemma cells_munch_below : forall m m' A cs q h, rw_cells psegsUS m A cs -> munch [(q, h)] m m' -> wmono psegsUS m m' ->
  A + Z.of_nat (cells_size cs) <= q -> rw_cells psegsUS m' A cs.
Proof.
  intros m m' A cs q h C MU WM HA.
  apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ (DrvAgree.magree_of_munch psegsUS _ m m' MU WM) C).
  intros a Ha. cbn [Frame.outside]. split; [lia | exact I].
Qed.

 
Definition gzread_tail (r : list Z * gzst) (hk : ZHooksS.gzhooks ZHooksS.zgS)
    : ZIface.SM ZHooksS.zgS (Z * list Z * gzst) :=
  let '(bytes, g1) := r in
  if (length bytes =? 0)%nat then
    if GzReadM.gz_serious g1 then ZIface.sret (-1, bytes, g1)
    else if negb (gz_again g1 =? 0) then
      ZIface.sbind (ZHooksS.gh_errno hk)
        (fun e => ZIface.sbind (GzErrorS.gz_error_h hk g1 ZIface.Z_ERRNO (Some (StrError.strerror_m e)))
                    (fun g2 => ZIface.sret (-1, bytes, g2)))
    else ZIface.sret (0, bytes, g1)
  else ZIface.sret (Z.of_nat (length bytes), bytes, g1).

 
Definition gzread_KA (f sf : nat) (len : Z) (g1 : gzst) (hk : ZHooksS.gzhooks ZHooksS.zgS)
    : ZIface.SM ZHooksS.zgS (Z * list Z * gzst) :=
  ZIface.sbind (GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
                  (@GzReadFuel.rd_decomp StrError.strerror_m f) hk f sf f len g1)
    (fun r => gzread_tail r hk).

 
Lemma gzread_tail_runL : forall (g0 : gzst) (r : list Z * gzst) (kept : list N),
  GzReadRun.rrelW g0 r kept -> GzRunFacts.gz_runL 1 1 ZHooksD.G0 (gzread_tail r) (gz_blks (snd r)) (fun _ _ => True).
Proof.
  intros g0 [bytes g1] kept HR. unfold gzread_tail.
  destruct HR as ((HI & _ & _) & _). destruct HI as (HRH & HMOK). cbn [snd] in HRH, HMOK |- *.
  destruct (length bytes =? 0)%nat; [destruct (GzReadM.gz_serious g1); [|destruct (negb (gz_again g1 =? 0))]|].
  - apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
  - eapply (GzRunFacts.gz_runL_weaken (0 + (1 + 0)) (0 + (1 + 0)) 1 1 ZHooksD.G0 _ (gz_blks g1)
              (fun _ _ => True) (fun _ _ => True)); [lia | lia | intros; exact I |].
    eapply (GzRunFacts.gz_runL_bind 0 0 (1 + 0) (1 + 0) ZHooksD.G0 (fun hk => ZHooksS.gh_errno hk) _ (gz_blks g1)
              (fun _ k' => k' = gz_blks g1) (fun _ _ => True)).
    + lia.
    + apply GzRunFacts.gz_runL_errno. intros e. reflexivity.
    + intros e k' ->.
      eapply (GzRunFacts.gz_runL_bind 1 1 0 0 ZHooksD.G0
                (fun hk => GzErrorS.gz_error_h hk g1 ZIface.Z_ERRNO (Some (StrError.strerror_m e))) _ (gz_blks g1)
                _ (fun _ _ => True)).
      * lia.
      * apply GzErrorRun.gz_error_runL; [exact HMOK | apply Permutation_refl |].
        intros s Es b0. injection Es as <-.
        apply GzErrCallSegU.gzerr_req_ok.
        -- destruct HRH as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HP). exact HP.
        -- pose proof (GzReadRunPf.strerror_short e). lia.
      * intros g2 k2 _. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
  - apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
  - apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
Qed.

Lemma gzread_tail_lfr : forall r, GzRunFacts.gz_lfr ZHooksD.G0 (gzread_tail r).
Proof.
  intros [bytes g1]. unfold gzread_tail.
  destruct (length bytes =? 0)%nat; [destruct (GzReadM.gz_serious g1); [|destruct (negb (gz_again g1 =? 0))]|].
  - apply GzRunFacts.gz_lfr_ret.
  - apply GzRunFacts.gz_lfr_bind; [apply GzRunFacts.gz_lfr_errno | intros e].
    apply GzRunFacts.gz_lfr_bind; [apply GzReadLfrS.gz_error_h_lfr | intros g2; apply GzRunFacts.gz_lfr_ret].
  - apply GzRunFacts.gz_lfr_ret.
  - apply GzRunFacts.gz_lfr_ret.
Qed.

Lemma gzread_KA_lfr : forall f sf len g1, GzRunFacts.gz_lfr ZHooksD.G0 (gzread_KA f sf len g1).
Proof.
  intros f sf len g1. unfold gzread_KA.
  apply GzRunFacts.gz_lfr_bind; [apply GzReadLfrS.gz_read_m_lfr_rd | intros r; apply gzread_tail_lfr].
Qed.

 
Lemma rhinv_errok : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (gz_set_errmsg ZIface.Z_OK GzNoMsg g).
Proof.
  intros g (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12
          (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj (or_introl eq_refl) H19)))))))))))))))))).
Qed.
Lemma msgok_errok : forall g, GzReadRun.gz_msgok (gz_set_errmsg ZIface.Z_OK GzNoMsg g).
Proof. intros g _. reflexivity. Qed.
Lemma rdW_errmsg : forall e mm g, GzReadRun.gz_rdW g -> GzReadRun.gz_rdW (gz_set_errmsg e mm g).
Proof. intros e mm g H. exact H. Qed.
Lemma sfuel_errmsg : forall e mm g, GzRdSFuel.GZ_RD_SFUEL (gz_set_errmsg e mm g) = GzRdSFuel.GZ_RD_SFUEL g.
Proof. intros e mm g. unfold GzRdSFuel.GZ_RD_SFUEL. f_equal. Qed.



Lemma callee_seq_keU : forall (segs : list Segment) {A B : Type}
    (m1 : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
    (m2 : A -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS B)
    (n : A -> Z) (NB : Z) (jj : Z) (own : list N) (R : A -> list N -> Prop)
    (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st : PState)
    (Q1 : A * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop)
    (Q : B * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop) (ms : machine_state),
  GzRunFacts.gz_runLd n jj ZHooksD.G0 m1 own R ->
  (forall a, n a <= NB) ->
  (forall a, GzRunFacts.gz_lfr ZHooksD.G0 (m2 a)) ->
  (forall a kept gh, R a kept -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
     exists b gh2, m2 a (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (b, gh2)
                   /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh) ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  List.NoDup own -> incl own (map fst (DState.d_blocks d)) -> List.NoDup (map fst (DState.d_blocks d)) ->
  Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
  0 <= DState.d_alloc_n d -> DState.d_alloc_n d + NB <= 2^32 ->
  implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st Q1 ms ->
  (forall a es d1 st1 ms1 (gh1 : ZHooksS.zgS),
     m1 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (a, gh1) ->
     DslZlibS.zt_errno (DState.d_t d1) = ZHooksS.gs_errno gh1 ->
     map fst (DState.d_blocks d1) = ZliftSeqDP.ids_replay es (map fst (DState.d_blocks d)) ->
     R a (GzRunS.gz_kept own es) -> GzRunS.gz_events_ok (DState.d_alloc_n d) own [] es ->
     Z.of_nat (GzRunS.gz_ntick es) <= n a ->
     DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es ->
     DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
     SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
     GzKeepSeqP.gz_oldkeep d d1 ->
     Q1 (a, d1) st1 ms1 ->
     implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 a) d1) st1 Q ms1) ->
  implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d)
    st Q ms.
Proof.
  intros segs A B m1 m2 n NB jj own R d st Q1 Q ms RUN HNB LFR TOT SW NDO INC ND LT T0 TR Hi HC.
  assert (SW0 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d))) by exact SW.
  destruct (RUN (ZHooksS.gs0 d) SW0) as (a1 & gh1 & es & Erun & Elog & Esch & Ecfg & EOK & Etk & Ent & _ & _ & SW1 & HR).
  pose proof (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free segs _ ZHooksD.G0 m1 NB d own st Q1 ms a1 gh1 es Erun
                ltac:(rewrite Elog; cbn [ZHooksS.gs0 ZHooksS.gs_log]; apply app_nil_r)
                EOK ltac:(pose proof (HNB a1); lia) NDO INC ND LT T0 TR Hi) as Hi'.
  destruct gh1 as [u1 sch1 cfg1 y1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0 ZHooksS.gs_log]
    in Esch, Ecfg, Etk, SW1, EOK, Elog.
  rewrite app_nil_r in Elog.
  subst sch1 cfg1.
  destruct (TOT a1 _ (ZHooksS.mkGS u1 (DState.d_sched32 d) (DState.d_cfg d) y1 e1 []) HR SW1) as (a2 & gh2 & E2 & S2 & C2).
  destruct gh2 as [u2 sch2 cfg2 y2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
  assert (E2l : forall l, m2 a1 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.mkGS u1 (DState.d_sched32 d) (DState.d_cfg d) y1 e1 l)
                          = Prog.MRet (a2, ZHooksS.mkGS u2 (DState.d_sched32 d) (DState.d_cfg d) y2 e2 (l2 ++ l))).
  { intros l. exact (LFR a1 _ _ _ E2 l). }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free segs _ _ ZHooksD.G0 m1 m2 d a1 u1 y1 e1 l1 a2 u2 y2 e2 l2 st _ Q ms
           Erun E2l Hi').
  intros d1 st1 ms1 [HQ1 OKP] Ean Esc1 Ecf1 Edt Eids.
  rewrite Elog, rev_involutive in Eids.
  apply (HC a1 es d1 st1 ms1 (ZHooksS.mkGS u1 (DState.d_sched32 d) (DState.d_cfg d) y1 e1 l1) Erun
           ltac:(rewrite Edt; reflexivity) Eids HR EOK Ent).
  - rewrite Ean. exact Etk.
  - exact Esc1.
  - exact Ecf1.
  - rewrite Edt. exact SW1.
  - exact OKP.
  - exact HQ1.
Qed.

 
Lemma errx_fp : forall L p g a, base.NoDup (gz_blks g) -> GzOpenS.gz_error_x L p g a -> gzfp L p g a.
Proof.
  intros L p g a ND [H | [H | (b & Eb & (b' & k & Ib' & Lb & Rk))]]; [left; lia | left; lia |].
  destruct Ib' as [<- | []].
  unfold GzStateS.gz_msg_freed in Eb.
  destruct (GzStateS.gz_msg g) as [| b0 s0] eqn:EM; [discriminate Eb |].
  destruct (gz_err g =? ZIface.Z_MEM_ERROR); [discriminate Eb |]. injection Eb as <-.
  assert (IT : In b0 (gz_path_blk g :: (match gz_in g with Some (b, _) => [b] | None => [] end
                 ++ match gz_out g with Some (b, _) => [b] | None => [] end
                 ++ match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end
                 ++ gz_strm_blks (gz_strm g)))).
  { right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. rewrite EM. left. reflexivity. }
  right. exists b0, k. split; [unfold gz_blks; right; exact IT |].
  split; [| split; [exact Lb | exact Rk]].
  intros E. apply NoDup_ListNoDup in ND. unfold gz_blks in ND. cbn [app] in ND.
  apply NoDup_cons_iff in ND. destruct ND as [NI _]. apply NI. rewrite <- E. exact IT.
Qed.

 
Lemma fp_in_blks : forall L p g (LBx : list block) a, gz_in_heap L g LBx -> blk_is L (gz_self g) p 248 ->
  gzfp L p g a -> GzCallP.gz_in_blks LBx a.
Proof.
  intros L p g LBx a (_ & HIN & _) (k & Hk & Ha & Hs) [H | (b & k' & Ib & _ & Lb & R)].
  - destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk0 & Ik0).
    rewrite Hk in Hk0. injection Hk0 as <-. exists k. split; [exact Ik0 | lia].
  - destruct (HIN b Ib) as (k0 & Hk0 & Ik0). rewrite Lb in Hk0. injection Hk0 as <-. exists k'. exact (conj Ik0 R).
Qed.

Lemma in_heap_app : forall L g (LB LBL : list block), gz_in_heap L g LBL -> gz_in_heap L g (LB ++ LBL).
Proof.
  intros L g LB LBL (N0 & HIN & U). split; [exact N0 | split; [| exact U]].
  intros b Hb. destruct (HIN b Hb) as (k & Hk & Ik). exists k. split; [exact Hk | apply in_or_app; right; exact Ik].
Qed.

 
Lemma nodup_map_inj : forall {A B : Type} (f : A -> B) (l : list A) (x y : A),
  List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l. induction l as [|z l IH]; intros x y ND Ix Iy E; [destruct Ix|].
  cbn [map] in ND. inversion ND as [|? ? NI ND']; subst.
  destruct Ix as [<-|Ix]; destruct Iy as [<-|Iy].
  - reflexivity.
  - exfalso. apply NI. rewrite E. apply in_map. exact Iy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Ix.
  - exact (IH x y ND' Ix Iy E).
Qed.

 
Lemma blk_eq_dec : forall k1 k2 : block, {k1 = k2} + {k1 <> k2}.
Proof.
  intros [[[[n1 u1] v1] w1] x1] [[[[n2 u2] v2] w2] x2].
  destruct (N.eq_dec n1 n2) as [<-|E]; [| right; intros H; apply E; congruence].
  destruct (Z.eq_dec u1 u2) as [<-|E]; [| right; intros H; apply E; congruence].
  destruct (Z.eq_dec v1 v2) as [<-|E]; [| right; intros H; apply E; congruence].
  destruct (Z.eq_dec w1 w2) as [<-|E]; [| right; intros H; apply E; congruence].
  destruct (Z.eq_dec x1 x2) as [<-|E]; [left; reflexivity | right; intros H; apply E; congruence].
Qed.

 
Lemma gz_error_m_errno : forall g s al, exists e mm,
  gz_error_m g ZIface.Z_ERRNO (Some s) al = gz_set_errmsg e mm g /\ (e = ZIface.Z_ERRNO \/ e = ZIface.Z_MEM_ERROR).
Proof.
  intros g s [bn|].
  - exists ZIface.Z_ERRNO, (GzMsg bn (gz_path g ++ [58; 32] ++ s)). split; [reflexivity | left; reflexivity].
  - exists ZIface.Z_MEM_ERROR, GzNoMsg. split; [reflexivity | right; reflexivity].
Qed.

 
Lemma rhinv_errset : forall g e mm, GzReadM.gz_rhinv g -> (e = ZIface.Z_ERRNO \/ e = ZIface.Z_MEM_ERROR) ->
  GzReadM.gz_rhinv (gz_set_errmsg e mm g).
Proof.
  intros g e mm (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & _ & H19) HE.
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12
          (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj _ H19)))))))))))))))))).
  destruct HE as [-> | ->].
  - exact (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))).
  - exact (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))).
Qed.

Section GzreadComp.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> (word -> option byte) -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> (word -> option byte) -> (word -> option byte) -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : (word -> option byte) -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : (word -> option byte) -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : (word -> option byte) -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variables D_read D_gzerr : Z.
  Hypothesis HD_read : 0 <= D_read.
  Hypothesis HD_gzerr : 0 <= D_gzerr.
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc psegsUS prelro0S.
  Hypothesis GZ_TLS_BELOW : @GzDpostSeqP.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RHEAP_HSTORE : GzCallP.GZ_RHEAP_HSTORE psegsUS RHEAP.
  Hypothesis GZ_RPRES_X : GzCallP.GZ_RPRES_X psegsUS rpresS.
  Hypothesis GZ_RAUXV_HSTORE : GzCallP.GZ_RAUXV_HSTORE psegsUS RHEAP rauxv_okS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_SHIFT : GzDpostSeqP.GZ_RPRES_SHIFT rpresS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_RCLIENT_MONO : GzCallP.GZ_RCLIENT_MONO rclientS.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis BMAP_IN : GzCallP.BMAP_IN bmapS.
  Hypothesis GZ_BMAP_LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis GZ_BMAP_KEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RHEAP_TLS : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
   
  Hypothesis GZ_PRELRO_BUF : GzReadLawsP.GZ_PRELRO_BUF AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_RPRES_SHRINK : GzReadLawsP.GZ_RPRES_SHRINK rpresS rclientS.
  Hypothesis GZ_ERRNO_POS : GzReadLawsP.GZ_ERRNO_POS RATPS.
   
  Hypothesis HSTRERR : @GzStrErrCalleeS.strerror_gz_spec_S_stmt rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS
    sched_rep sched_fp rauxv_okS RATPS prelro0S AddrUS.f_strerror.
   
  Hypothesis GZ_RHEAP_NOT_RO : GzMsgRoKitP.RHEAP_NOT_RO psegsUS RHEAP.
   
  Hypothesis GZ_STR_OUT_RO : GZ_STR_OUT_RO_lawSU.GZ_STR_OUT_RO str_out.
   
  Hypothesis GZ_FRESH_DROP : @GzReadLaws2P.GZ_FRESH_DROP rc RHEAP rclientS.
   
  Hypothesis GZ_LBL_NAMED : GzBmapLawsP.GZ_LBL_NAMED lbl_relS bmapS.
  

  Hypothesis GZ_BMAP_INJ : GzBmapLaws2P.GZ_BMAP_INJ lbl_relS bmapS.

   
  Lemma cpre_weaken : forall (D T D' T' : Z) (m : word -> option byte) (st : PState)
      (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LB LBL : list block) (ra ra' sp tp : word) (fc : bv 32)
      (lo B : Z),
    GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D T m st d LB LBL
      ra sp tp fc lo B ->
    D' <= D -> T' <= T -> bv_unsigned ra' mod 2 = 0 ->
    GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D' T' m st d LB LBL
      ra' sp tp fc lo B.
  Proof using.
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre.
    intros D T D' T' m st d LB LBL ra ra' sp tp fc lo B
      [(HRH & HLR & HND & HRA & HSPB & HSYS & HERR & HSCH & HATOP & HBRK)
       (HTP & HSP16 & HRA2 & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)] HD HT Hra'.
    unfold TrampSysStmt.sys_pre, TrampSysStmt.errno_pre in *.
    destruct HSYS as (HSC & HSTK & HLO & HMI & HWIN & HTP164). destruct HERR as (HEC & HEW1 & HEW2).
    split.
    - refine (conj HRH (conj HLR (conj HND (conj HRA (conj HSPB (conj (conj HSC (conj HSTK (conj _ (conj HMI
               (conj _ HTP164))))) (conj (conj HEC (conj _ HEW2)) (conj HSCH (conj HATOP HBRK))))))))); lia.
    - refine (conj HTP (conj HSP16 (conj Hra' (conj HFRM (conj HB47 (conj HPRE (conj HLOC (conj HS32 (conj HAN0
               (conj _ (conj HCFG HIDS))))))))))); lia.
  Qed.

  

  Lemma zpre_next_prU : forall (D T D2 T2 : Z) (m : word -> option byte) (st : PState)
      (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LB LBL : list block) (ra ra2 sp tp : word) (fc : bv 32)
      (lo B : Z) (X : Z -> Prop) (st' : PState) (d' : DState.dstate bptr DslZlibS.zt DslZlibS.zobj)
      (m' : word -> option byte) (LBL' : list block) (fc' : bv 32),
    GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D T m st d LB LBL
      ra sp tp fc lo B ->
    GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X lo
      m st' d' m' LBL' fc' B ->
    prelro0S m' ->
    (forall i, 0 <= i < 8 -> ~ X (bv_unsigned tp - 48 + i)) ->
    D2 <= D -> bv_unsigned ra2 mod 2 = 0 ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' -> DState.d_alloc_n d' + T2 < 2^31 ->
    GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D2 T2 m' st' d' LB
      LBL' ra2 sp tp fc' lo B.
  Proof using GZ_RPRES_CLIENT GZ_TLS_CLIENT.
    clear GZ_ERRNO_POS.
    unfold GzCallP.gz_call_pre, GzCallP.gz_call_post, GzCallP.gz_dpre, GzCallP.gz_xpre, GzCallP.gz_dpost,
      GzCallP.gz_xpost.
    intros D TICKS D2 TICKS2 m st d LB LBL ra ra2 sp tp fc lo B X st' d' m' LBL' fc'
      [(HRH & HLR & HND & HRA & HSPB & HSYS & HERR & HSCH & HATOP & HBRK)
       (HTP & HSP16 & HRA2 & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)]
      ((HMI' & HSTK' & HRA' & HRH' & HLR' & HRP & HSC' & HERR' & HSCH' & HKEEP) & (HFRM' & HBRK') & HND' & HIDS')
      HPRE' HXT HD2 Hra2 HS32' HCFG' HAN HANT2.
    subst tp.
    unfold TrampSysStmt.sys_pre, TrampSysStmt.errno_pre in *.
    destruct HSYS as (HSC & HSTK & HLO & HMI & HWIN & HTP164).
    destruct HERR as (HEC & HEW1 & HEW2).
    assert (HLOC' : GzCallP.gz_locale_ok psegsUS m' (Z_to_bv 64 RATPS)).
    { destruct HLOC as (H48 & L & c & HL & Hc & Hrom).
      split; [exact H48|].
      pose proof (bv_unsigned_in_range 64 (Z_to_bv 64 RATPS)) as Htp.
      change (bv_modulus 64) with (2 ^ 64) in Htp.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_at_bound _ _ _ _ Hc) as [HcA HcB].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.csize]
        in HcB.
      destruct (GzDpostSeqP.gzpn_ro_c8_rom psegsUS m' (bv_unsigned L + 40) ltac:(lia) ltac:(lia) Hrom) as [c' Hc'].
      exists L, c'. split; [|split; [exact Hc'|exact Hrom]].
      apply (GzDpostSeqP.gzpn_ro_cells_agree psegsUS m m' _ _ HL).
      intros i Hi. cbn in Hi.
      destruct (GZ_TLS_CLIENT (LB ++ LBL) (bv_unsigned sp) (Z.of_nat i) ltac:(lia)) as [Hcl Hxs].
      refine (proj1 (GZ_RPRES_CLIENT (LB ++ LBL) (bv_unsigned sp) _ m m' _ HRP _ Hcl _)); [lia|].
      intros [HXa | HXs]; [exact (HXT (Z.of_nat i) ltac:(lia) HXa) | exact (Hxs HXs)]. }
    split.
    - refine (conj HRH' (conj HLR' (conj HND' (conj HRA' (conj HSPB (conj _ (conj _ (conj HSCH' (conj HATOP HBRK')))))))))
      .
      + refine (conj HSC' (conj HSTK' (conj _ (conj HMI' (conj _ HTP164))))); lia.
      + refine (conj HERR' (conj _ HEW2)). lia.
    - refine (conj eq_refl (conj HSP16 (conj Hra2 (conj HFRM' (conj HB47 (conj HPRE' (conj HLOC'
               (conj _ (conj _ (conj HANT2 (conj _ HIDS'))))))))))).
      + rewrite HS32'. exact HS32.
      + lia.
      + rewrite HCFG'. exact HCFG.
  Qed.

   
  Lemma lkeep_transS : forall (d d1 d2 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LBL LBL1 LBL2 : list block),
    GzCallP.gz_lkeep bmapS d d1 LBL LBL1 -> GzCallP.gz_lkeep bmapS d1 d2 LBL1 LBL2 -> GzKeepSeqP.gz_oldkeep d1 d2 ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
    DState.d_alloc_n d <= DState.d_alloc_n d1 ->
    lbl_relS (DState.d_blocks d) LBL -> lbl_relS (DState.d_blocks d1) LBL1 -> List.NoDup (map blk_id LBL1) ->
    GzCallP.gz_lkeep bmapS d d2 LBL LBL2.
  Proof using GZ_BMAP_KEEP.
    intros d d1 d2 LBL LBL1 LBL2 K1 K2 OK LT TM R R1 ND1 x e k L0 L2 M0.
    assert (Xlt : Z.of_N x < DState.d_alloc_n d1).
    { pose proof (GzKeepSeqP.lookup_some_mem_k _ x e L0) as Hm. rewrite Forall_forall in LT.
      pose proof (LT _ Hm) as H. cbn in H. lia. }
    pose proof (OK x e Xlt L2) as L1.
    pose proof (K1 x e k L0 L1 M0) as I1.
    assert (M1 : bmapS (DState.d_blocks d1) LBL1 x = Some k).
    { apply (GZ_BMAP_KEEP (DState.d_blocks d) LBL (DState.d_blocks d1) LBL1 x k R R1 ND1 M0); [| exact I1].
      rewrite L0, L1. reflexivity. }
    exact (K2 x e k L1 L2 M1).
  Qed.

  

  Lemma msg_drop : forall (st3 : PState) (LB LBL0 LBL3 : list block) (m3 : word -> option byte)
      (d0 d3 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (SP p : Z) (g0 g3 : gzst) (W : Z -> Prop) (a : Z),
    RHEAP st3 (LB ++ LBL3) m3 -> lbl_relS (DState.d_blocks d0) LBL0 -> lbl_relS (DState.d_blocks d3) LBL3 ->
    List.NoDup (map fst (DState.d_blocks d0)) -> List.NoDup (map fst (DState.d_blocks d3)) ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d0) (DState.d_blocks d0) ->
    GzCallP.gz_bkeep d0 d3 LBL0 W ->
    (forall k, In k LBL0 -> In k LBL3 \/ (forall x, blk_addr k <= x < blk_addr k + blk_size k -> W x)) ->
    base.NoDup (gz_blks g3) -> gz_self g3 = gz_self g0 ->
    GzReadPW2.blk_mkeep g0 g3 (bmapS (DState.d_blocks d0) LBL0) (bmapS (DState.d_blocks d3) LBL3) ->
    (forall b0, In b0 (gz_blks g3) -> In b0 (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b0) ->
    ATOP <= SP ->
    (forall x, gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 x -> W x) ->
    GzOpenS.gz_error_x (bmapS (DState.d_blocks d3) LBL3) p g3 a ->
    W a \/ (~ rclientS (LB ++ LBL0) SP a /\ ~ GzCallP.gz_in_blks LBL0 a).
  Proof using BMAP_IN GZ_BMAP_LOOKUP GZ_BMAP_KEEP GZ_LBL_NAMED GZ_BMAP_INJ GZ_RHEAP_NODUP GZ_FRESH_DROP.
    intros st3 LB LBL0 LBL3 m3 d0 d3 SP p g0 g3 W a HR3 HL0 LR3 ND0 ND3 LT0 BK KP ND3g ES MK NEW AT FPW X.
    destruct (errx_fp _ p g3 a ND3g X) as [Hs | (bm & k' & Ib3 & Ns & Lk' & Rk')].
    { left. apply FPW. left. exact Hs. }
    pose proof (GZ_RHEAP_NODUP st3 _ m3 HR3) as NDI. rewrite map_app in NDI.
    pose proof (List.NoDup_app_remove_l _ _ NDI) as NDI3.
    destruct (NEW bm Ib3) as [Ib0 | Fr].
    { left. apply FPW. right. exists bm, k'. split; [exact Ib0 |]. split; [rewrite <- ES; exact Ns |].
      split; [rewrite <- (MK bm Ib0 Ib3); exact Lk' | exact Rk']. }
    pose proof (BMAP_IN _ _ _ _ Lk') as Ik3.
    destruct (in_dec blk_eq_dec k' LBL0) as [IN0 | NIN0].
    - destruct (GZ_LBL_NAMED _ _ _ HL0 ND0 IN0) as (y & Ly).
      pose proof (GZ_BMAP_LOOKUP _ _ _ _ HL0 Ly) as LY0.
      assert (Ylt : Z.of_N y < DState.d_alloc_n d0).
      { pose proof (GzKeepSeqP.lookup_some_mem_k _ y _ LY0) as Hm. rewrite Forall_forall in LT0.
        pose proof (LT0 _ Hm) as H. cbn in H. exact H. }
      destruct (BK y _ LY0) as [KY | FY].
      + exfalso.
        assert (L3y : bmapS (DState.d_blocks d3) LBL3 y = Some k').
        { apply (GZ_BMAP_KEEP (DState.d_blocks d0) LBL0 (DState.d_blocks d3) LBL3 y k' HL0 LR3 NDI3 Ly);
            [rewrite KY, LY0; reflexivity | exact Ik3]. }
        pose proof (GZ_BMAP_INJ _ _ _ _ _ LR3 ND3 NDI3 Lk' L3y) as Exy. subst y. clear - Fr Ylt. lia.
      + left. exact (FY k' IN0 eq_refl a Rk').
    - assert (IDP : forall k'', In k'' LBL0 -> In k'' LBL3 -> blk_id k' <> blk_id k'').
      { intros k'' I0 I3 E. apply NIN0. rewrite (nodup_map_inj blk_id LBL3 k' k'' NDI3 Ik3 I3 E). exact I0. }
      destruct (GZ_FRESH_DROP st3 LB LBL0 LBL3 m3 SP W k' a HR3 Ik3 IDP KP AT Rk') as [WA | NR];
        [left; exact WA | right; exact NR].
  Qed.

   
  Hypothesis HREAD : @GzReadSUW.gz_read_stmtSUW2 rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                       rclientS bmapS gz_defrep gz_infrep D_read.
  Hypothesis HGERR : @GzOpenSU.gz_error_spec_sU_stmtD rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                       sched_fp rauxv_okS str_out RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep D_gzerr.
   
  Hypothesis RUNW2 : GzReadRunW2.gz_read_runW2_stmt.

  Lemma gzread_KA_runL : forall f sf len g1, 0 <= len < 2 ^ 64 -> GzReadRun.gz_rhinvE g1 -> GzReadRun.gz_rdW g1 ->
    GzRunFacts.gz_runL 9 9 ZHooksD.G0 (gzread_KA f sf len g1) (gz_blks g1) (fun _ _ => True).
  Proof using RUNW2.
    intros f sf len g1 HL HE HW. unfold gzread_KA.
    eapply (GzRunFacts.gz_runL_bind 8 8 1 1 ZHooksD.G0 _ _ (gz_blks g1) (GzReadRun.rrelW g1)); [lia | exact (RUNW2 g1 f sf len HL HE HW) |].
    intros r kept HR.
    pose proof (gzread_tail_runL g1 r kept HR) as T.
    destruct HR as ((_ & HP & _) & _).
    exact (GzRunFacts.gz_runL_perm 1 1 ZHooksD.G0 (gzread_tail r) (gz_blks (snd r)) kept (fun _ _ => True) HP
             (fun _ _ _ _ H => H) T).
  Qed.

  Local Notation sp48 sp := (Z_to_bv 64 (bv_unsigned sp + -48)).

   
  Lemma gzr_call_read : forall (p b len : Z) (a1 : word) (f sf : nat)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (lo B : Z) (LB : list block)
      (g0 : gzst) (m0 : word -> option byte) (st0 : PState) (d0 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj)
      (LBL0 : list block) (F0 : bvmap 5 word) (fc0 : bv 32)
      (v5 v6 v7 v13 v14 v15 v16 v17 v18 v19 v28 v29 v30 v31 : word)
      (QP' : Z * list Z * gzst * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop),
    0 < p -> p mod 8 = 0 -> p + 248 <= ATOP -> ATOP <= bv_unsigned sp + -48 ->
    bv_unsigned a1 = b -> 0 <= len <= 32768 -> (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g0 <= sf)%nat ->
    GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S (Z.max D_read D_gzerr)
      GzReadPW2.GZREAD_TICKS_W m0 st0 d0 LB LBL0 (Z_to_bv 64 GzreadTopWalkU.GW_90) (sp48 sp) tp fc0 lo B ->
    GzReadP.rep psegsUS gz_defrep gz_infrep m0 (bmapS (DState.d_blocks d0) LBL0) p g0 ->
    gz_in_heap (bmapS (DState.d_blocks d0) LBL0) g0 (LB ++ LBL0) ->
    (GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g0 /\ GzReadRun.gz_wq g0 /\ GzReadRun.gz_ui g0
      /\ GzReadRun.gz_msgok g0 /\ GzReadRun.gz_rdWB g0
      /\ (gz_how g0 = COPY -> gz_avail_in g0 = 0)
      /\ (gz_how g0 <> COPY -> gz_eof g0 <> 0 -> gz_again g0 = 0 \/ gz_avail_in g0 = 0)
      /\ GzBoundS.gz_bndU g0
      /\ (gz_size g0 = 0 -> gz_how g0 = LOOK /\ gz_again g0 = 0)) ->
    GzReadPW2.rd_f2s g0 d0 ->
    (errno_addr tp mod 4 = 0
      /\ GzReadP.buf_pre psegsUS AddrUS.d_fabsent sched_fp p g0 b len m0 (bmapS (DState.d_blocks d0) LBL0) tp
      /\ (forall a, b <= a < b + len -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40)) /\ 0 < b
      /\ (forall m1 m2 : word -> option byte, prelro0S m1 ->
            (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> m2 x = m1 x) -> prelro0S m2)) ->
    (forall a, GzReadP.in_buf b len a -> (a < bv_unsigned sp + -48 - D_read \/ bv_unsigned sp <= a) /\ a < B) ->
    (forall a, GzReadP.in_buf b len a -> rclientS (LB ++ LBL0) (bv_unsigned sp + -48) a) ->
    (forall a, bv_unsigned sp + -48 <= a < bv_unsigned sp -> ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a) ->
    rw_cells psegsUS m0 (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    (forall (v : Z) (bytes : list Z) (g3 : gzst) (d3 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st3 : PState)
            (m3 : word -> option byte) (LBL3 : list block) (F3 : bvmap 5 word) (fc3 : bv 32)
            (w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 : word),
       GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (sp48 sp) tp LB LBL0
         (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ GzReadP.in_buf b len a) lo m0 st3 d3 m3 LBL3 fc3 B ->
       GzCallP.gz_lkeep bmapS d0 d3 LBL0 LBL3 ->
       gz_in_heap (bmapS (DState.d_blocks d3) LBL3) g3 LBL3 ->
       GzCallP.gz_bkeep d0 d3 LBL0 (fun a => gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a) ->
       GzKeepSeqP.gz_oldkeep d0 d3 ->
       (forall b0, In b0 (gz_blks g3) -> In b0 (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b0) ->
       GzReadPW2.rd_hpostW2 psegsUS gz_defrep gz_infrep (fun _ : Z * list Z * gzst => g3) p (v, bytes, g3) m3
         (bmapS (DState.d_blocks d3) LBL3) ->
       GzReadP.buf_bytes psegsUS b bytes m3 ->
       GzReadPW2.blk_mkeep g0 g3 (bmapS (DState.d_blocks d0) LBL0) (bmapS (DState.d_blocks d3) LBL3) ->
       (exists junk, rw_cells psegsUS m3 b [CB (Z.to_nat len) junk]) ->
       mem_inv psegsUS m3 -> stk psegsUS m3 (bv_unsigned sp + -48) (bv_unsigned sp) ->
       QP' (v, bytes, g3, d3) st3
         (MS (mkR ra sp gp tp w5 w6 w7 s0 s1 (Z_to_bv 64 v) w11 w12 w13 w14 w15 w16 w17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  w28 w29 w30 w31) F3 (ret_pc ra) fc3 None m3 (seg_rom psegsUS))) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (gzread_KA f sf len g0) d0) st0 QP'
      (MS (mkR (Z_to_bv 64 GzreadTopWalkU.GW_90) (sp48 sp) gp tp v5 v6 v7 (Z_to_bv 64 p) (Z_to_bv 64 (-1)) (Z_to_bv 64 p)
               a1 (Z_to_bv 64 len) v13 v14 v15 v16 v17 v18 v19 s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 v31)
          F0 (Z_to_bv 64 AddrUS.f_gz_read) fc0 None m0 (seg_rom psegsUS)).
  Proof using BMAP_IN GZ_BMAP_INJ GZ_BMAP_KEEP GZ_BMAP_LOOKUP GZ_ERRNO_POS GZ_FRESH_DROP GZ_LBL_NAMED GZ_PRELRO_BUF
    GZ_RCLIENT_ABOVE GZ_RCLIENT_MONO GZ_RHEAP_BELOW GZ_RHEAP_NODUP GZ_RHEAP_NOT_RO GZ_RHEAP_TLS GZ_RPRES_CLIENT
    GZ_RPRES_LIST GZ_RPRES_SHRINK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_STR_OUT_RO GZ_TLS_CLIENT HD_read HGERR HREAD HSTRERR
    RUNW2.
    intros p b len a1 f sf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j lo B LB g0 m0 st0 d0 LBL0 F0 fc0
      v5 v6 v7 v13 v14 v15 v16 v17 v18 v19 v28 v29 v30 v31 QP'
      HP0 HP8 HPB HSP48 B1 LR HF HSF CPRE Hrep Hheap Hh Hd Hx HW HRC HFX FR1 HQ.
    set (L0 := bmapS (DState.d_blocks d0) LBL0) in *.
    pose proof Hh as Hh0. destruct Hh0 as (Hptr & Hrh & Hwq & Hui & Hmok & Hwb & Hcopy & Hea & Hbnd & Hsz0).
    pose proof Hd as (Hf2 & HSW & HER0).
    pose proof CPRE as CP0.
    destruct CP0 as ((HR & HL0 & ND0 & _ & _ & (_ & ST0 & HLOD & MI0 & _ & _) & _ & _ & HATOP & _)
                     & (_ & _ & _ & _ & _ & _ & _ & _ & AN0 & BUD0 & _ & IDS0)).
    destruct IDS0 as (LT0 & _).
    unfold GzReadPW2.GZREAD_TICKS_W in BUD0.
    pose proof (bv_unsigned_in_range _ sp) as HSPR. unfold bv_modulus in HSPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in HSPR.
    pose proof (@ATOP_lo rc) as HA0.
    assert (Usp' : bv_unsigned (sp48 sp) = bv_unsigned sp + -48) by (apply ulit; clear - HSP48 HA0 HSPR; lia).
    rewrite Usp' in HLOD.
    pose proof Hheap as (NDg & HINg & _).
    assert (NDown : List.NoDup (gz_blks g0)) by exact (proj1 (NoDup_ListNoDup _) NDg).
    assert (INCLown : incl (gz_blks g0) (map fst (DState.d_blocks d0))).
    { intros b0 Ib0. destruct (HINg b0 Ib0) as (k & Ek & _).
      exact (GzKeepSeqP.lookup_some_in_k _ b0 _ (GZ_BMAP_LOOKUP _ _ b0 k HL0 Ek)). }
     
    assert (TOT : forall r kept gh, GzReadRun.rrelW g0 r kept -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
              exists bt gh2, gzread_tail r (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (bt, gh2)
                             /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh).
    { intros r kept gh HRr SWg.
      destruct (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ (gzread_tail_runL g0 r kept HRr) gh SWg)
        as (bt & gh2 & es2 & E2 & _ & S2 & C2 & _).
      exists bt, gh2. exact (conj E2 (conj S2 C2)). }
    unfold gzread_KA.
    eapply (callee_seq_keU psegsUS
              (fun hk => GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h)
                           (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f)
                           hk f sf f len g0)
              gzread_tail (fun _ => 8) 8 8 (gz_blks g0) (GzReadRun.rrelW g0) d0 st0 _ QP' _
              (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _
                 (RUNW2 g0 f sf len ltac:(clear - LR; lia) (conj Hrh Hmok) (conj Hwb (conj Hwq Hui))))
              (fun _ => Z.le_refl 8) gzread_tail_lfr TOT HSW NDown INCLown ND0 LT0 AN0 ltac:(clear - BUD0; lia)).
    -  
      pose proof (HREAD p g0 a1 (Z_to_bv 64 len) b len B1 (ulit len ltac:(clear - LR; lia)) LR f sf HF HSF) as HR1.
      unfold GzReadPW2.rd_contractBKDB, GzReadPW2.rdo_contractBKDB in HR1.
      eapply HR1; clear HR1.
      + split; [apply ulit; clear - HP0 HPB HSP48 HSPR; lia | split; reflexivity].
      + exact (cpre_weaken _ _ D_read _ m0 st0 d0 LB LBL0 (Z_to_bv 64 GzreadTopWalkU.GW_90)
                 (Z_to_bv 64 GzreadTopWalkU.GW_90) (sp48 sp) tp fc0 lo B CPRE (Z.le_max_l _ _) (Z.le_refl _)
                 ltac:(vm_compute; reflexivity)).
      + exact Hrep.
      + exact Hheap.
      + exact Hh.
      + exact Hd.
      + exact Hx.
      + intros a Ha. destruct (HW a Ha) as [Hw Hb]. split; [| exact Hb]. rewrite Usp'. clear - Hw HD_read. lia.
      + intros a Ha. rewrite Usp'. exact (HRC a Ha).
    -  
      intros [bytes g3] es d3 st3 ms3 gh1 Erun Eerr Eids RW EVO Ent Ean Esc Ecf SW3 OKP HQ1. cbv beta iota in HQ1, Ent.
      assert (NEW3 : forall b0, In b0 (gz_blks g3) -> In b0 (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b0).
      { intros b0 Ib0. pose proof RW as ((_ & PE1 & _) & _). cbn [snd] in PE1.
        apply (Permutation_in _ PE1) in Ib0.
        exact (GzErrCallSegU.gzerr_kept_fresh es (DState.d_alloc_n d0) (gz_blks g0) b0 AN0
                 ltac:(clear - Ent BUD0; lia) EVO Ib0). }
      destruct HQ1 as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F' & fc' & m3
                       & LBL3 & Ems & Hcp & Hlk & Hih3 & Hbk3 & Hq).
      subst ms3.
      destruct Hq as (Hhp & Hbb & Hmk & Hjunk & Hlen). cbn [fst snd] in Hlen, Hbb, Hmk.
      pose proof Hcp as Hcp0. destruct Hcp0 as ((MI3 & ST3 & RX3 & HR3 & LR3 & RP3 & SC3 & EC3 & SR3 & KP3) & _).
      assert (MG3 : DrvAgree.magree psegsUS (fun a => bv_unsigned sp + -48 <= a < bv_unsigned sp) m0 m3).
      { intros a Ha Hpa.
        apply (GZ_RPRES_CLIENT (LB ++ LBL0) (bv_unsigned (sp48 sp)) _ m0 m3 a RP3 Ha).
        - apply GZ_RCLIENT_ABOVE. rewrite Usp'. clear - Hpa. lia.
        - intros [[Hfp | Hib] | Hx3].
          + destruct Hfp as [Hfp | (b' & k0 & Hb' & Hbs & Hk & Hfp)]; [clear - Hfp Hpa HPB HSP48; lia|].
            destruct Hheap as (_ & HIN & _). destruct (HIN b' Hb') as (k' & Hk' & Hin').
            fold L0 in Hk. rewrite Hk in Hk'. injection Hk' as <-.
            pose proof (GZ_RHEAP_BELOW st0 (LB ++ LBL0) m0 k0 HR Hin') as (_ & _ & HB0).
            clear - HB0 Hfp Hpa HSP48. lia.
          + destruct (HW a Hib) as [Hw _]. clear - Hw Hpa HD_read. lia.
          + exact (HFX a Hpa Hx3). }
      assert (FR3 : rw_cells psegsUS m3 (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (DrvAgree.rw_cells_magree psegsUS _ m0 m3 _ _ MG3 FR1). cbn [cells_size csize Nat.add].
        intros a Ha. clear - Ha. lia. }
      assert (SK3 : stk psegsUS m3 (bv_unsigned sp + -48) (bv_unsigned sp)).
      { pose proof (Frame.stk_of_rw_cells psegsUS m3 _ _ FR3) as SK. cbn [cells_size csize Nat.add] in SK.
        replace (bv_unsigned sp + -48 + Z.of_nat 48) with (bv_unsigned sp) in SK by lia. exact SK. }
      rewrite Usp' in ST3.
      assert (CASES : ((length bytes = 0)%nat /\ GzReadM.gz_serious g3 = false /\ gz_again g3 <> 0) \/
                      ((length bytes <> 0)%nat \/ ((length bytes = 0)%nat /\ GzReadM.gz_serious g3 = true) \/
                       ((length bytes = 0)%nat /\ GzReadM.gz_serious g3 = false /\ gz_again g3 = 0))).
      { destruct (Nat.eq_dec (length bytes) 0) as [BZ|BNZ]; [|right; left; exact BNZ].
        destruct (GzReadM.gz_serious g3) eqn:SER; [right; right; left; split; [exact BZ | reflexivity]|].
        destruct (Z.eq_dec (gz_again g3) 0) as [AG1|AG1];
          [right; right; right; split; [exact BZ | split; [reflexivity | exact AG1]]
          | left; split; [exact BZ | split; [reflexivity | exact AG1]]]. }
      destruct CASES as [IMP | PURE].
      {  
        destruct IMP as (BZ & SER & AG1).
         
        assert (ER3 : -2^31 <= DslZlibS.zt_errno (DState.d_t d3) < 2^31).
        { rewrite Eerr.
          exact (GzRdErrno.gz_read_errno ZHooksD.G0 f f sf f len g0 (ZHooksS.gs0 d0) (bytes, g3) gh1 HER0 Erun). }
         
        apply (GzErrorNullU.zliftS_run_eq _
                 (fun hk => ZIface.sbind
                              (GzErrorS.gz_error_h hk g3 ZIface.Z_ERRNO
                                 (Some (StrError.strerror_m (DslZlibS.zt_errno (DState.d_t d3)))))
                              (fun g4 => ZIface.sret (-1, bytes, g4)))).
        { cbv beta. unfold gzread_tail. rewrite (proj2 (Nat.eqb_eq _ _) BZ), SER, (proj2 (Z.eqb_neq _ _) AG1).
          cbn [negb]. reflexivity. }
         
        pose proof Hhp as Hhp0. unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost in Hhp0.
        destruct Hhp0 as ((Hrep3 & Hrh3) & _ & _ & _). cbn [snd] in Hrep3, Hrh3.
        pose proof Hrep3 as Hrep3'. unfold GzReadP.rep, gzrep in Hrep3'.
        destruct Hrep3' as (pa3 & ma3 & ia3 & oa3 & nx3 & st03 & jk3 & hw3 & ef3 & rs3 & fn3 & ni3 & no3 & ao3 & pad13
                            & pad23 & zr13 & zr23 & Hself3 & HCL3 & _).
        assert (CAG3 : rw_cells psegsUS m3 (p + 76) [C4 (Z_to_bv 64 (gz_again g3))]) by exact (cells_field m3 p _ 14 HCL3).
        assert (CERR3 : rw_cells psegsUS m3 (p + 120) [C4 (Z_to_bv 64 (gz_err g3))]) by exact (cells_field m3 p _ 23 HCL3).
        pose proof Hrh3 as Hrh3'.
        destruct Hrh3' as (_ & _ & _ & _ & _ & _ & _ & _ & HAG3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & HPATH3).
        pose proof CPRE as (_ & (Etp & _)).
        pose proof Hx as (Hen & _).
        assert (TPR : 0 <= bv_unsigned tp < 2^64)
          by (pose proof (bv_unsigned_in_range _ tp) as H; unfold bv_modulus in H; exact H).
         
        pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
        destruct Hrep0 as (pa0 & ma0 & ia0 & oa0 & nx0 & st00 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & pad10
                           & pad20 & zr10 & zr20 & Hself0 & _).
        assert (FPB0 : forall a, gzfp L0 p g0 a -> GzCallP.gz_in_blks (LB ++ LBL0) a)
          by (intros a Ha; exact (fp_in_blks L0 p g0 (LB ++ LBL0) a Hheap Hself0 Ha)).
        assert (PRL3 : prelro0S m3).
        { pose proof CPRE as (_ & (_ & _ & _ & _ & _ & PRL0 & _)).
          pose proof Hx as (_ & _ & _ & _ & HRO).
          rewrite Etp in RP3.
          exact (GZ_PRELRO_BUF st0 (LB ++ LBL0) (bv_unsigned (sp48 sp)) (gzfp L0 p g0) b len m0 m3 PRL0 HR FPB0 RP3
                   HRO). }
        assert (TLSX : forall i, 0 <= i < 8 ->
                  ~ ((fun a => gzfp L0 p g0 a \/ GzReadP.in_buf b len a) (bv_unsigned tp - 48 + i))).
        { pose proof Hx as (_ & _ & HTL & _).
          intros i Hi [Hf | Hib].
          - apply (GZ_RHEAP_TLS st0 (LB ++ LBL0) m0 (bv_unsigned tp - 48 + i) HR (FPB0 _ Hf)).
            rewrite <- Etp. clear - Hi. lia.
          - unfold GzReadP.in_buf in Hib. exact (HTL _ Hib ltac:(clear - Hi; lia)). }
        assert (AE3 : DState.d_alloc_n d3 = DState.d_alloc_n d0 + Z.of_nat (GzRunS.gz_ntick es)).
        { rewrite Ean. unfold GzRunFacts.gz_tick_end. apply ZLiftFacts.ticks_eq; [exact AN0 | clear - Ent BUD0; lia]. }
        assert (CPS : GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S 0 0
                        m3 st3 d3 LB LBL3 (Z_to_bv 64 GzreadTopWalkU.GW_d0) (sp48 sp) tp fc' lo B).
        { apply (zpre_next_prU _ _ 0 0 m0 st0 d0 LB LBL0 _ (Z_to_bv 64 GzreadTopWalkU.GW_d0) (sp48 sp) tp fc0 lo B _
                   st3 d3 m3 LBL3 fc' CPRE Hcp PRL3 TLSX);
            [clear - HD_read; lia | vm_compute; reflexivity | exact Esc | exact Ecf | clear - AE3; lia
            | clear - AE3 Ent BUD0; lia]. }
        assert (CPE : GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                        D_gzerr GzOpenS.GZERROR_TICKS m3 st3 d3 LB LBL3 (Z_to_bv 64 GzreadTopWalkU.GW_e4) (sp48 sp) tp fc'
                        lo B).
        { apply (zpre_next_prU _ _ D_gzerr GzOpenS.GZERROR_TICKS m0 st0 d0 LB LBL0 _ (Z_to_bv 64 GzreadTopWalkU.GW_e4)
                   (sp48 sp) tp fc0 lo B _ st3 d3 m3 LBL3 fc' CPRE Hcp PRL3 TLSX);
            [clear - HD_gzerr; lia | vm_compute; reflexivity | exact Esc | exact Ecf | clear - AE3; lia
            | unfold GzOpenS.GZERROR_TICKS; clear - AE3 Ent BUD0; lia]. }
        set (E3 := DslZlibS.zt_errno (DState.d_t d3)) in *.
        apply (implM_evt psegsUS _ st3 QP'
                 (fun ms => implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                    (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g3 ZIface.Z_ERRNO (Some (StrError.strerror_m E3)))
                                 (fun g4 => ZIface.sret (-1, bytes, g4))) d3) st3 QP' ms)); [| intros ms Hm; exact Hm].
        rewrite (ret_pc_even GzreadTopWalkU.GW_90); [| unfold GzreadTopWalkU.GW_90; lia | reflexivity].
        cbn [fst]. rewrite BZ. cbn [Z.of_nat].
         
        assert (KB : forall w9 w10 w11 : word,
          evt psegsUS (fun ms => implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                    (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g3 ZIface.Z_ERRNO (Some (StrError.strerror_m E3)))
                                 (fun g4 => ZIface.sret (-1, bytes, g4))) d3) st3 QP' ms)
            (MS (mkR (Z_to_bv 64 GzreadTopWalkU.GW_90) (sp48 sp) gp tp t0' t1' t2' (Z_to_bv 64 p) w9 w10 w11
                     b2 b3 b4 b5 b6 b7 v18 v19 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F' (Z_to_bv 64 GzreadTopWalkU.GW_b0) fc' None m3 (seg_rom psegsUS))).
        { intros w9 w10 w11.
          eapply (GzreadTopWalkU.gw_b0n _ p (gz_again g3));
            [exact HP0 | clear - HPB HSP48 HSPR; lia | clear - HAG3; destruct HAG3 as [E|E]; rewrite E; lia
            | exact AG1 | exact CAG3 |].
          apply GzreadTopWalkU.gw_eloc.
          rewrite (ret_pc_even GzreadTopWalkU.GW_bc); [| unfold GzreadTopWalkU.GW_bc; lia | reflexivity].
          eapply (GzreadTopWalkU.gw_bc _ (bv_unsigned tp + -164) E3);
            [ pose proof GZ_ERRNO_POS as EPOS; unfold GzReadLawsP.GZ_ERRNO_POS in EPOS;
              rewrite Etp in TPR |- *; clear - EPOS TPR; lia | exact Hen | exact ER3 | exact EC3 |].
           
          eapply (evt_cut psegsUS); [eapply HSTRERR; [reflexivity | exact ER3 | exact CPS] |].
          intros ms' (a0' & a1' & a2' & Ems' & CPs & ROs). subst ms'.
          rewrite (ret_pc_even GzreadTopWalkU.GW_d0); [| unfold GzreadTopWalkU.GW_d0; lia | reflexivity].
          rewrite <- (Z_to_bv_bv_unsigned a0').
          eapply (GzreadTopWalkU.gw_d0 _ p (bv_unsigned a0')).
          apply evt_done.
           
          pose proof ROs as (MA0 & MAE & MBY & MBR & MLEN & MRO & mslack & MSL & MSLB).
          pose proof RW as (((_ & MOK3) & _) & _).
          assert (SO : str_out (bv_unsigned a0') (Z.of_nat (length (StrError.strerror_m E3)) + 1)).
          { pose proof GZ_STR_OUT_RO as SOR. unfold GZ_STR_OUT_RO_lawSU.GZ_STR_OUT_RO in SOR.
            apply SOR; [clear; lia |]. intros x Ix. apply MRO. clear - Ix. lia. }
          eapply (@GzErrCallSegU.gz_error_call_segU_next rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                    prelro0S bmapS rclientS str_out gz_defrep gz_infrep D_gzerr GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE BMAP_IN
                    GZ_BMAP_LOOKUP HGERR _ (fun g4 _ => ZIface.sret (-1, bytes, g4)) ZIface.Z_ERRNO
                    (Some (StrError.strerror_m E3)) 0 0 (fun g4 => gz_blks g4) (fun _ _ _ => True) 48 m3 st3 d3 LB LBL3
                    (Z_to_bv 64 GzreadTopWalkU.GW_e4) (sp48 sp) gp tp t0' t1' t2' (Z_to_bv 64 p) (Z_to_bv 64 (-1))
                    (Z_to_bv 64 p) (Z_to_bv 64 (-1)) (Z_to_bv 64 (bv_unsigned a0')) b3 b4 b5 b6 b7 v18 v19
                    s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc' lo B (bv_unsigned sp) p g3
                    [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] QP').
          + exact CPE.
          + rewrite Usp'. clear. lia.
          + replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) by (clear; lia). exact FR3.
          + cbn [cells_size csize Nat.add]. reflexivity.
          + intros a Ha. split; [| exact (HFX a ltac:(clear - Ha; lia))].
            intros [X|[X|(b0 & _ & (b' & k' & _ & Lk' & Hk'))]];
              [clear - X Ha HPB HSP48; lia | clear - X Ha HPB HSP48; lia |].
            destruct (GZ_RHEAP_BELOW st3 (LB ++ LBL3) m3 k' HR3 (in_or_app _ _ _ (or_intror (BMAP_IN _ _ _ _ Lk'))))
              as (K0 & K1 & K2).
            clear - Hk' K0 K1 K2 Ha HSP48. lia.
          + apply ulit. clear - HP0 HPB HSP48 HSPR. lia.
          + exact (conj HP0 HP8).
          + vm_compute. reflexivity.
          + unfold gz_s32, ZIface.Z_ERRNO. clear. lia.
          + rewrite Z_to_bv_bv_unsigned.
            exact (GzMsgRoKitP.gz_msg_some_ok psegsUS AddrUS.d_fabsent sched_fp str_out rclientS m3 (bv_unsigned a0')
                     (StrError.strerror_m E3) mslack (LB ++ LBL3) (sp48 sp) tp (bmapS (DState.d_blocks d3) LBL3) p g3
                     MA0 MAE MBY MBR MLEN MRO MSL MSLB SO
                     (GzMsgRoKitP.gz_error_x_not_ro psegsUS RHEAP gz_defrep gz_infrep GZ_RHEAP_NOT_RO st3 m3 LB LBL3
                        (bmapS (DState.d_blocks d3) LBL3) p g3 MI3 Hrep3 Hih3 HR3)).
          + exact HPATH3.
          + exact Hrep3.
          + exact (in_heap_app _ _ LB LBL3 Hih3).
          + exact MOK3.
          + exact SW3.
          + intros g4 kept _. apply GzRunFacts.gz_runL_ret; [clear; lia | clear; lia | exact I].
          + intros g4. apply GzRunFacts.gz_lfr_ret.
          + intros g4 d4 st4 m4 LBL4 F4 fc4 u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 EG4 FRG4 Hcp4 Hbk4 Hlk4 HLK4
              Hrep4 Hih4 FR4 Esc4 Ecf4 ALC4 SYS4 ERR4 OLDK4 NEWK4.
             
            pose proof RW as ((_ & _ & ES3) & _). cbn [snd] in ES3.
            pose proof Hih3 as (NDg3 & _).
            pose proof Hcp as (DP3 & _ & ND3 & _).
            pose proof Hcp4 as (DP4 & XP4 & ND4 & IDS4).
            pose proof DP4 as (MI4 & ST4 & RX4 & HR4 & LR4 & RP4 & SC4 & EC4 & SR4 & KP4).
            assert (ATSP : ATOP <= bv_unsigned (sp48 sp)) by (rewrite Usp'; clear - HSP48; lia).
            assert (NDI3 : List.NoDup (map blk_id LBL3)).
            { pose proof (GZ_RHEAP_NODUP st3 _ m3 HR3) as NDI. rewrite map_app in NDI.
              exact (List.NoDup_app_remove_l _ _ NDI). }
             
            assert (BKF : GzCallP.gz_bkeep d0 d3 LBL0 (gzfp L0 p g0)) by exact Hbk3.
             
            assert (KPF : forall k, In k LBL0 ->
                      In k LBL3 \/ (forall x, blk_addr k <= x < blk_addr k + blk_size k -> gzfp L0 p g0 x)).
            { intros k Ik. destruct (GZ_LBL_NAMED _ _ _ HL0 ND0 Ik) as (y & Ly).
              pose proof (GZ_BMAP_LOOKUP _ _ _ _ HL0 Ly) as LY0.
              destruct (BKF y _ LY0) as [KY | FY].
              - left. exact (Hlk y _ k LY0 KY Ly).
              - right. exact (FY k Ik eq_refl). }
             
            assert (DROPX : forall a, GzOpenS.gz_error_x (bmapS (DState.d_blocks d3) LBL3) p g3 a ->
                      (gzfp L0 p g0 a \/ GzReadP.in_buf b len a)
                      \/ (~ rclientS (LB ++ LBL0) (bv_unsigned (sp48 sp)) a /\ ~ GzCallP.gz_in_blks LBL0 a)).
            { intros a X.
              assert (BKW : GzCallP.gz_bkeep d0 d3 LBL0 (fun a => gzfp L0 p g0 a \/ GzReadP.in_buf b len a)).
              { intros x e Lx. destruct (BKF x e Lx) as [K | Fx]; [left; exact K | right].
                intros k Ik E y Ry. left. exact (Fx k Ik E y Ry). }
              exact (msg_drop st3 LB LBL0 LBL3 m3 d0 d3 (bv_unsigned (sp48 sp)) p g0 g3 _ a HR3 HL0 LR3 ND0 ND3 LT0
                       BKW KP3 NDg3 ES3 Hmk NEW3 ATSP (fun x H => or_introl H) X). }
             
            assert (DROPF : forall a, GzOpenS.gz_error_x (bmapS (DState.d_blocks d3) LBL3) p g3 a ->
                      gzfp L0 p g0 a
                      \/ (~ rclientS (LB ++ LBL0) (bv_unsigned (sp48 sp)) a /\ ~ GzCallP.gz_in_blks LBL0 a)).
            { intros a X.
              exact (msg_drop st3 LB LBL0 LBL3 m3 d0 d3 (bv_unsigned (sp48 sp)) p g0 g3 _ a HR3 HL0 LR3 ND0 ND3 LT0
                       BKF KPF NDg3 ES3 Hmk NEW3 ATSP (fun x H => H) X). }
             
            pose proof (GzDpostSeqP.gz_dpost_trans psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                          rauxv_okS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST (sp48 sp) tp LB LBL0 LBL3 LBL4 _ _ lo B
                          m0 m3 m4 st3 st4 d3 d4 DP3 DP4 KP3) as DPU.
            assert (DPW : GzCallP.gz_dpost psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                            (sp48 sp) tp LB LBL0 (fun a => gzfp L0 p g0 a \/ GzReadP.in_buf b len a) lo m0 st4 d4 m4 LBL4
                            B).
            { destruct DPU as (U1 & U2 & U3 & U4 & U5 & URP & U7 & U8 & U9 & UKP).
              refine (conj U1 (conj U2 (conj U3 (conj U4 (conj U5 (conj _ (conj U7 (conj U8 (conj U9 _))))))))).
              - apply (GZ_RPRES_SHRINK _ _ _ (GzOpenS.gz_error_x (bmapS (DState.d_blocks d3) LBL3) p g3)).
                + apply (GZ_RPRES_WEAKEN _ _ _ _ _ _ m0 m4 URP); [clear; lia | intros k Hk; exact Hk |].
                  intros a [[Ia | Ia] | Ia]; [left; left; exact Ia | right; exact Ia | left; right; exact Ia].
                + intros a Xa. destruct (DROPX a Xa) as [Wa | (NR & _)]; [left; left; exact Wa | right; exact NR].
              - intros k Ik. destruct (UKP k Ik) as [I4 | Wk]; [left; exact I4 | right].
                intros a Ra. destruct (Wk a Ra) as [Wa | Xa]; [exact Wa |].
                destruct (DROPX a Xa) as [Wa | (_ & NB)]; [exact Wa |].
                exfalso. apply NB. exists k. exact (conj Ik Ra). }
             
            assert (LK4 : GzCallP.gz_lkeep bmapS d0 d4 LBL0 LBL4)
              by exact (lkeep_transS d0 d3 d4 LBL0 LBL3 LBL4 Hlk Hlk4 OLDK4 LT0 ltac:(clear - AE3; lia) HL0 LR3 NDI3).
            assert (BK4 : GzCallP.gz_bkeep d0 d4 LBL0 (fun a => gzfp L0 p g0 a)).
            { intros x e Lx. destruct (BKF x e Lx) as [K3 | Y3]; [| right; exact Y3].
              destruct (Hbk4 x e K3) as [K4 | Y4]; [left; exact K4 | right].
              intros k Ik Eid a Ra. destruct (KPF k Ik) as [I3 | Fk]; [| exact (Fk a Ra)].
              destruct (DROPF a (Y4 k I3 Eid a Ra)) as [Fa | (_ & NB)]; [exact Fa |].
              exfalso. apply NB. exists k. exact (conj Ik Ra). }
            assert (OK4 : GzKeepSeqP.gz_oldkeep d0 d4).
            { intros x e Ix Lx. apply (OKP x e Ix). apply (OLDK4 x e); [clear - Ix AE3; lia | exact Lx]. }
            assert (NEW4 : forall b0, In b0 (gz_blks g4) -> In b0 (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b0).
            { intros b0 Ib0. destruct (NEWK4 b0 Ib0) as [I3 | Fb]; [exact (NEW3 b0 I3) | right; clear - Fb AE3; lia]. }
            assert (MK4 : GzReadPW2.blk_mkeep g0 g4 L0 (bmapS (DState.d_blocks d4) LBL4)).
            { intros b0 I0 I4.
              destruct (HINg b0 I0) as (k0 & L0b & _).
              pose proof (GZ_BMAP_LOOKUP _ _ _ _ HL0 L0b) as LK0.
              assert (B0lt : Z.of_N b0 < DState.d_alloc_n d0).
              { pose proof (GzKeepSeqP.lookup_some_mem_k _ b0 _ LK0) as Hm. pose proof LT0 as LT0'.
                rewrite Forall_forall in LT0'. pose proof (LT0' _ Hm) as H. cbn in H. exact H. }
              assert (I3 : In b0 (gz_blks g3)).
              { destruct (NEWK4 b0 I4) as [I3 | Fb]; [exact I3 | exfalso; clear - Fb B0lt AE3; lia]. }
              pose proof (Hmk b0 I0 I3) as E30. fold L0 in E30. rewrite L0b in E30.
              pose proof Hih4 as (_ & HIN4 & _). destruct (HIN4 b0 I4) as (k4 & L4b & _).
              rewrite L4b, L0b. f_equal.
              pose proof (GZ_BMAP_LOOKUP _ _ _ _ LR4 L4b) as LK4'.
              pose proof (GZ_BMAP_LOOKUP _ _ _ _ LR3 E30) as LK3.
              pose proof (OLDK4 b0 _ ltac:(clear - B0lt AE3; lia) LK4') as LK3'.
              rewrite LK3 in LK3'. injection LK3' as Eid Esz.
              pose proof (Hlk4 b0 _ k0 LK3 ltac:(rewrite LK4', Eid, Esz; reflexivity) E30) as I04.
              pose proof (GZ_RHEAP_NODUP st4 _ m4 HR4) as NDI4.
              exact (nodup_map_inj blk_id (LB ++ LBL4) k4 k0 NDI4 (in_or_app _ _ _ (or_intror (BMAP_IN _ _ _ _ L4b)))
                       (in_or_app _ _ _ (or_intror I04)) (eq_sym Eid)). }
             
            assert (HP4 : GzReadPW2.rd_hpostW2 psegsUS gz_defrep gz_infrep (fun _ : Z * list Z * gzst => g4) p
                            (-1, bytes, g4) m4 (bmapS (DState.d_blocks d4) LBL4)).
            { pose proof Hhp as (_ & Wq3 & Ui3 & Cp3).
              destruct EG4 as (al & EG).
              destruct (gz_error_m_errno g3 (StrError.strerror_m E3) al) as (e4 & mm4 & EGM & HE4).
              rewrite EGM in EG.
              unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost. cbv beta.
              split; [split; [exact Hrep4 | rewrite EG; exact (rhinv_errset g3 e4 mm4 Hrh3 HE4)] |].
              rewrite EG. exact (conj Wq3 (conj Ui3 Cp3)). }
             
            pose proof Hx as (_ & (_ & BUFP) & _).
            assert (MG4 : DrvAgree.magree psegsUS (GzReadP.in_buf b len) m3 m4).
            { intros a Ia Ib.
              apply (GZ_RPRES_CLIENT (LB ++ LBL3) (bv_unsigned (sp48 sp)) _ m3 m4 a RP4 Ia).
              - rewrite Usp'. apply (GZ_RCLIENT_MONO (LB ++ LBL0) (LB ++ LBL3) _ _ a (HRC a Ib) (Z.le_refl _)).
                intros (k & Ik & Rk). apply in_app_or in Ik. destruct Ik as [Ik | Ik].
                + exists k. split; [apply in_or_app; left; exact Ik | exact Rk].
                + destruct (KPF k Ik) as [I3 | Fk].
                  * exists k. split; [apply in_or_app; right; exact I3 | exact Rk].
                  * exfalso. exact (proj1 (BUFP a Ib) (Fk a Rk)).
              - intros [Xa | XS].
                + destruct (msg_drop st3 LB LBL0 LBL3 m3 d0 d3 (bv_unsigned (sp48 sp)) p g0 g3 (gzfp L0 p g0) a HR3 HL0
                              LR3 ND0 ND3 LT0 BKF KPF NDg3 ES3 Hmk NEW3 ATSP (fun x H => H) Xa) as [Fa | (NR & _)].
                  * exact (proj1 (BUFP a Ib) Fa).
                  * apply NR. rewrite Usp'. exact (HRC a Ib).
                + exact (proj2 (BUFP a Ib) XS). }
            assert (BB4 : GzReadP.buf_bytes psegsUS b bytes m4).
            { apply (DrvAgree.rw_cells_magree psegsUS _ m3 m4 _ _ MG4 Hbb). cbn [cells_size csize Nat.add].
              intros a Ia. unfold GzReadP.in_buf. clear - Ia Hlen. lia. }
            assert (JK4 : exists junk, rw_cells psegsUS m4 b [CB (Z.to_nat len) junk]).
            { destruct Hjunk as (jk & HJ). exists jk.
              apply (DrvAgree.rw_cells_magree psegsUS _ m3 m4 _ _ MG4 HJ). cbn [cells_size csize Nat.add].
              intros a Ia. unfold GzReadP.in_buf. clear - Ia LR. lia. }
             
            assert (FR4' : rw_cells psegsUS m4 (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
            { replace (bv_unsigned sp + -48) with (bv_unsigned sp - 48) by (clear; lia). exact FR4. }
            assert (SK4 : stk psegsUS m4 (bv_unsigned sp + -48) (bv_unsigned sp)).
            { pose proof (Frame.stk_of_rw_cells psegsUS m4 _ _ FR4') as SK. cbn [cells_size csize Nat.add] in SK.
              replace (bv_unsigned sp + -48 + Z.of_nat 48) with (bv_unsigned sp) in SK by (clear; lia). exact SK. }
            rewrite Usp' in ST4.
             
            apply (GzAvailPfU.avail_implMU _ _ (-1, bytes, g4) d4 st4 QP' _); [reflexivity |].
            rewrite (ret_pc_even GzreadTopWalkU.GW_e4); [| unfold GzreadTopWalkU.GW_e4; lia | reflexivity].
            apply GzreadTopWalkU.gw_e4.
            eapply (GzreadTopWalkU.gw_epi _ (bv_unsigned sp) lo (-1) j ra s0 s1 s2 s3 m4 F4 fc4);
              [clear; lia | exact MI4 | exact ST4 | clear - HLOD HD_read HD_gzerr; lia | exact FR4' |].
            intros STf. rewrite Z_to_bv_bv_unsigned. apply evt_done.
            apply (HQ (-1) bytes g4 d4 st4 m4 LBL4 F4 fc4);
              [exact (conj DPW (conj XP4 (conj ND4 IDS4))) | exact LK4 | exact Hih4 | exact BK4 | exact OK4
              | exact NEW4 | exact HP4 | exact BB4 | exact MK4 | exact JK4 | exact MI4 | exact SK4]. }
        unfold GzReadM.gz_serious, ZIface.Z_OK, ZIface.Z_BUF_ERROR in SER.
        apply negb_false_iff, orb_true_iff in SER.
        destruct SER as [S|S]; apply Z.eqb_eq in S; rewrite S in CERR3.
        - eapply GzreadTopWalkU.gw_90z0; [exact HP0 | clear - HPB HSP48 HSPR; lia | exact CERR3 | apply KB].
        - eapply GzreadTopWalkU.gw_90z5; [exact HP0 | clear - HPB HSP48 HSPR; lia | exact CERR3 | apply KB]. }
      apply (GzAvailPfU.avail_implMU _ _ (gzread_tailv bytes g3, bytes, g3) d3 st3 QP' _).
      { unfold gzread_tail, gzread_tailv.
        destruct PURE as [BNZ | [(BZ & SER) | (BZ & SER & AG1)]].
        - rewrite (proj2 (Nat.eqb_neq _ _) BNZ). reflexivity.
        - rewrite BZ, SER. reflexivity.
        - rewrite BZ, SER, AG1. reflexivity. }
       
      assert (TAIL : forall (v : Z) (y10 y11 : word), v = gzread_tailv bytes g3 ->
        evt psegsUS (QP' (gzread_tailv bytes g3, bytes, g3, d3) st3)
          (MS (mkR (Z_to_bv 64 GzreadTopWalkU.GW_90) (sp48 sp) gp tp t0' t1' t2' (Z_to_bv 64 p) (Z_to_bv 64 v) y10 y11
                   b2 b3 b4 b5 b6 b7 v18 v19 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
              F' (Z_to_bv 64 GzreadTopWalkU.GW_110) fc' None m3 (seg_rom psegsUS))).
      { intros v z10 z11 Ev. subst v.
        eapply (GzreadTopWalkU.gw_epi _ (bv_unsigned sp) lo (gzread_tailv bytes g3) j ra s0 s1 s2 s3 m3 F' fc');
          [exact (tailv_range bytes g3 len (conj Hlen (proj2 LR))) | exact MI3 | exact ST3
          | clear - HLOD HD_read; lia | exact FR3 |].
        intros STf. rewrite Z_to_bv_bv_unsigned. apply evt_done.
        apply (HQ _ bytes g3 d3 st3 m3 LBL3 F' fc'); [exact Hcp | exact Hlk | exact Hih3 | exact Hbk3 | exact OKP
                  | exact NEW3 | exact Hhp | exact Hbb
                  | exact Hmk | exact Hjunk | exact MI3 | exact SK3]. }
      rewrite (ret_pc_even GzreadTopWalkU.GW_90); [| unfold GzreadTopWalkU.GW_90; lia | reflexivity].
      cbn [fst].
      pose proof Hhp as Hhp0. unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost in Hhp0.
      destruct Hhp0 as ((Hrep3 & Hrh3) & _ & _ & _). cbn [snd] in Hrep3, Hrh3.
      unfold GzReadP.rep, gzrep in Hrep3.
      destruct Hrep3 as (pa3 & ma3 & ia3 & oa3 & nx3 & st03 & jk3 & hw3 & ef3 & rs3 & fn3 & ni3 & no3 & ao3 & pad13
                         & pad23 & zr13 & zr23 & Hself3 & HCL3 & _).
      assert (CAG3 : rw_cells psegsUS m3 (p + 76) [C4 (Z_to_bv 64 (gz_again g3))]) by exact (cells_field m3 p _ 14 HCL3).
      assert (CERR3 : rw_cells psegsUS m3 (p + 120) [C4 (Z_to_bv 64 (gz_err g3))]) by exact (cells_field m3 p _ 23 HCL3).
      destruct Hrh3 as (_ & _ & _ & _ & _ & _ & _ & _ & HAG3 & _ & _ & _ & _ & _ & _ & _ & _ & HERR3 & _).
      cbn [In] in HERR3.
      unfold ZIface.Z_OK, ZIface.Z_BUF_ERROR, ZIface.Z_ERRNO, ZIface.Z_STREAM_ERROR, ZIface.Z_DATA_ERROR,
        ZIface.Z_MEM_ERROR in HERR3.
      assert (ERR3 : -2^31 <= gz_err g3 < 2^31) by (clear - HERR3; lia).
      clear HERR3.
      destruct PURE as [BNZ | [(BZ & SER) | (BZ & SER & AG1)]].
      + assert (TV : gzread_tailv bytes g3 = Z.of_nat (length bytes))
          by (unfold gzread_tailv; rewrite (proj2 (Nat.eqb_neq _ _) BNZ); reflexivity).
        eapply GzreadTopWalkU.gw_90n; [clear - Hlen LR; lia | clear - BNZ; lia |].
        eapply TAIL. exact (eq_sym TV).
      + assert (TV : gzread_tailv bytes g3 = -1) by (unfold gzread_tailv; rewrite BZ, SER; reflexivity).
        rewrite BZ. cbn [Z.of_nat].
        unfold GzReadM.gz_serious, ZIface.Z_OK, ZIface.Z_BUF_ERROR in SER.
        apply negb_true_iff, orb_false_iff in SER. destruct SER as [S0 S5].
        apply Z.eqb_neq in S0. apply Z.eqb_neq in S5.
        eapply GzreadTopWalkU.gw_90ze;
          [exact HP0 | clear - HPB HSP48 HSPR; lia | exact ERR3 | exact S0 | exact S5 | exact CERR3 |].
        eapply TAIL. exact (eq_sym TV).
      + assert (TV : gzread_tailv bytes g3 = 0) by (unfold gzread_tailv; rewrite BZ, SER; reflexivity).
        rewrite BZ. cbn [Z.of_nat].
        assert (K0 : forall w9 w10 w11 : word,
          evt psegsUS (QP' (gzread_tailv bytes g3, bytes, g3, d3) st3)
            (MS (mkR (Z_to_bv 64 GzreadTopWalkU.GW_90) (sp48 sp) gp tp t0' t1' t2' (Z_to_bv 64 p) w9 w10 w11
                     b2 b3 b4 b5 b6 b7 v18 v19 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F' (Z_to_bv 64 GzreadTopWalkU.GW_b0) fc' None m3 (seg_rom psegsUS))).
        { intros w9 w10 w11.
          eapply GzreadTopWalkU.gw_b0z;
            [exact HP0 | clear - HPB HSP48 HSPR; lia | rewrite AG1 in CAG3; exact CAG3 |].
          eapply GzreadTopWalkU.gw_130. eapply TAIL. exact (eq_sym TV). }
        unfold GzReadM.gz_serious, ZIface.Z_OK, ZIface.Z_BUF_ERROR in SER.
        apply negb_false_iff, orb_true_iff in SER.
        destruct SER as [S|S]; apply Z.eqb_eq in S; rewrite S in CERR3.
        * eapply GzreadTopWalkU.gw_90z0; [exact HP0 | clear - HPB HSP48 HSPR; lia | exact CERR3 | apply K0].
        * eapply GzreadTopWalkU.gw_90z5; [exact HP0 | clear - HPB HSP48 HSPR; lia | exact CERR3 | apply K0].
  Qed.

  Theorem gzread_compU :
    @GzReadSUW.gzread_stmtSUW2 rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS bmapS
      gz_defrep gz_infrep (48 + Z.max D_read D_gzerr).
  Proof using BMAP_IN FDH FIH GZ_BMAP_INJ GZ_BMAP_KEEP GZ_BMAP_LOOKUP GZ_ERRNO_POS GZ_FRESH_DROP GZ_HEAP_APART_XSYS
    GZ_LBL_NAMED GZ_PRELRO_BUF GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RAUXV_HSTORE GZ_RCLIENT_ABOVE
    GZ_RCLIENT_MONO GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RHEAP_HSTORE GZ_RHEAP_NODUP GZ_RHEAP_NOT_RO GZ_RHEAP_TLS
    GZ_RPRES_CLIENT GZ_RPRES_LIST GZ_RPRES_SHIFT GZ_RPRES_SHRINK GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_X
    GZ_SCHED_BELOW GZ_SCHED_FRAME GZ_STR_OUT_RO GZ_TLS_BELOW GZ_TLS_CLIENT HD_gzerr HD_read HGERR HREAD HSTRERR RUNW2.
    unfold GzReadSUW.gzread_stmtSUW2.
    intros p g a1 a2 b len B1 L2 SX LR f sf HF HSF.
    unfold GzReadPW2.rd_contractBKDB, GzReadPW2.rdo_contractBKDB.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc lo B (Ha0 & Ha1 & Ha2) Hpre Hrep Hheap Hh Hd Hx HW HRC.
    subst a1' a2'.
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    pose proof Hh as Hh0. destruct Hh0 as (Hptr & Hrh & Hwq & Hui & Hmok & Hwb & Hcopy & Hea & Hbnd & Hsz0).
    destruct Hptr as (HP0 & HP8).
    pose proof Hx as Hx0. destruct Hx0 as (Hen & Hbuf & Htls & Hb0 & Hro).
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    pose proof Hrh as Hrh0.
    destruct Hrh0 as (HMODE & HHOW & HSZC & HHV & HHN & HAI & HNI & HSK & HAG & HEOF & HPAST & HGZ & HSI & HWANT & HSZM &
                      HS0 & HCAR & HERR & HPATH).
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & HCL & _).
    assert (HPB : p + 248 <= ATOP).
    { destruct Hheap as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz'). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k0 HR Hin) as (_ & _ & HBk). clear - Ha Hsz' HBk. lia. }
    pose proof (bv_unsigned_in_range _ sp) as HSPR. unfold bv_modulus in HSPR.
    change (2 ^ Z.of_N 64) with (2 ^ 64) in HSPR.
    pose proof (@ATOP_lo rc) as HA0.
    assert (EA0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    subst a0.
    unfold GzReadM.GZ_RD_LEN_MAX in LR.
    assert (EA2 : a2 = Z_to_bv 64 len).
    { rewrite SX. unfold sx32. f_equal.
      unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
      change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
      rewrite Zplus_mod, L2. rewrite (Z.mod_small 2147483648) by lia. rewrite Z.mod_small by lia. lia. }
    assert (ESP : sp = Z_to_bv 64 (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    assert (CMODE : rw_cells psegsUS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))]) by exact (cells_field m p _ 4 HCL).
    assert (CAG : rw_cells psegsUS m (p + 76) [C4 (Z_to_bv 64 (gz_again g))]) by exact (cells_field m p _ 14 HCL).
    assert (CERR : rw_cells psegsUS m (p + 120) [C4 (Z_to_bv 64 (gz_err g))]) by exact (cells_field m p _ 23 HCL).
    assert (CHV : rw_cells psegsUS m p [C4 (Z_to_bv 64 (gz_have g))]).
    { pose proof (cells_field m p _ 0 HCL) as C. cbn [firstn cells_size Z.of_nat] in C. rewrite Z.add_0_r in C. exact C. }
    apply GzAvailPfU.keep_intro in HSAP.
    assert (HVR : gz_have g <= 131072).
    { pose proof HHN as HHN'. clear - HHV HHN' HSZM.
      destruct (Z.lt_ge_cases 0 (gz_have g)) as [Hp|Hp]; [specialize (HHN' Hp) |]; lia. }
    clear HHOW HSZC HHN HNI HEOF HPAST HGZ HSI HS0 HCAR HWANT.
    cbn [In] in HERR.
    unfold ZIface.Z_OK, ZIface.Z_BUF_ERROR, ZIface.Z_ERRNO, ZIface.Z_STREAM_ERROR, ZIface.Z_DATA_ERROR,
      ZIface.Z_MEM_ERROR in HERR.
    assert (ERR : -2^31 <= gz_err g < 2^31) by (clear - HERR; lia).
    assert (EK : (gz_err g = 0 \/ gz_err g = -5) \/ (gz_err g <> 0 /\ gz_err g <> -5)) by (clear - HERR; lia).
    clear HERR.
    assert (HSP48 : ATOP <= bv_unsigned sp + -48) by (clear - HLOD HATOP HD_read HD_gzerr; lia).
    assert (Usp' : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48)
      by (apply ulit; clear - HSP48 HA0 HSPR; lia).
     
    assert (HFX : forall a, bv_unsigned sp + -48 <= a < bv_unsigned sp -> ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a).
    { intros a Ha Hx3. destruct Hx3 as [Hx3|[Hx3|Hx3]].
      - pose proof (GzAvailPfU.keep_elim _ HSAP) as HS'. clear - HS' Hx3 Ha HD_read HD_gzerr. lia.
      - destruct HERRP as (_ & HEAP1 & _). clear - HEAP1 Hx3 Ha HD_read HD_gzerr. lia.
      - pose proof (GZ_SCHED_BELOW _ Hx3) as HSB. clear - HSB Ha HSP48. lia. }
    match goal with |- implM _ ?C _ ?Q _ => set (CC := C); set (QP := Q) end.
    apply (implM_evt psegsUS CC st QP (fun ms1 => implM psegsUS CC st QP ms1)); [| intros ms1 Hm; exact Hm].
    rewrite ESP. rewrite EA2.
    eapply (GzreadTopWalkU.gw_pro _ (bv_unsigned sp) lo p (gz_mode g) m F fc ra gp tp t0 t1 t2 s0 s1 a1 (Z_to_bv 64 len)
              a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 HMI HSTK);
      [ clear - HLOD HD_read HD_gzerr; lia | exact HP0 | clear - HPB HSP48 HSPR; lia | exact HP8
      | rewrite HMODE; unfold GZ_READ; lia | clear - HPB HATOP; lia | exact CMODE | ].
    intros m1 j MU1 WM1 MI1 ST1 FR1.
    assert (CAG1 : rw_cells psegsUS m1 (p + 76) [C4 (Z_to_bv 64 (gz_again g))])
      by exact (cells_munch_below m m1 _ _ _ _ CAG MU1 WM1 ltac:(cbn [cells_size csize]; clear - HPB HSP48; lia)).
    assert (CERR1 : rw_cells psegsUS m1 (p + 120) [C4 (Z_to_bv 64 (gz_err g))])
      by exact (cells_munch_below m m1 _ _ _ _ CERR MU1 WM1 ltac:(cbn [cells_size csize]; clear - HPB HSP48; lia)).
    assert (CHV1 : rw_cells psegsUS m1 p [C4 (Z_to_bv 64 (gz_have g))])
      by exact (cells_munch_below m m1 _ _ _ _ CHV MU1 WM1 ltac:(cbn [cells_size csize]; clear - HPB HSP48; lia)).
     
    assert (Cj1 : exists junk, rw_cells psegsUS m1 b [CB (Z.to_nat len) junk]).
    { destruct Hbuf as ((junk & Cj) & _). exists junk.
      apply (DrvAgree.rw_cells_magree psegsUS _ m m1 _ _ (DrvAgree.magree_of_munch psegsUS _ m m1 MU1 WM1) Cj).
      cbn [cells_size csize]. intros a Ha. cbn [Frame.outside]. split; [|exact I].
      assert (Hib : GzReadP.in_buf b len a) by (unfold GzReadP.in_buf; clear - Ha LR; lia).
      destruct (HW a Hib) as [Hw _]. clear - Hw HD_read HD_gzerr. lia. }
    rewrite HMODE. unfold GZ_READ.
    apply GzreadTopWalkU.gw_38y.
     
    assert (K5 : gz_again g = 0 -> GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0) = false ->
      forall y10 y13 : word,
      evt psegsUS (fun ms1 => implM psegsUS CC st QP ms1)
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-1)) y10 a1
                 (Z_to_bv 64 len) y13 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 GzreadTopWalkU.GW_5c) fc None m1 (seg_rom psegsUS))).
    { intros EAG0 GG y10 y13.
      eapply GzreadTopWalkU.gw_5c0;
        [exact HP0 | clear - HPB HSP48 HSPR; lia | rewrite EAG0 in CAG1; exact CAG1 |].
      eapply GzreadTopWalkU.gw_84; [clear - LR; lia |].
      apply evt_done. unfold CC.
      apply (GzErrorNullU.zliftS_run_eq _ (gzread_KA f sf len g)).
      { cbv beta. unfold GzReadM.gzread_m, gzread_KA.
        rewrite (proj2 (Z.eqb_eq _ _) HMODE). rewrite GG. rewrite EAG0.
        replace (2147483648 <=? len) with false by (symmetry; apply Z.leb_gt; clear - LR; lia).
        cbn [negb andb ZIface.sbind ZIface.sret Prog.mbind fst snd Z.eqb].
        reflexivity. }
      eapply (gzr_call_read p b len a1 f sf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j lo B LB g m1 st d LBL F fc
                t0 t1 t2 y13 a4 a5 a6 a7 s2 s3 t3 t4 t5 t6 QP).
      - exact HP0.
      - exact HP8.
      - exact HPB.
      - exact HSP48.
      - exact B1.
      - exact LR.
      - exact HF.
      - exact HSF.
      - exact (GzDpostSeqP.gz_call_pre_push psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS
                 prelro0S GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME GZ_TLS_BELOW
                 _ _ (Z.max D_read D_gzerr) GzReadPW2.GZREAD_TICKS_W m m1 st d LB LBL ra (Z_to_bv 64 GzreadTopWalkU.GW_90)
                 sp tp fc
                 (bv_unsigned sp + -48) lo B Hpre ltac:(clear - HD_read HD_gzerr; lia)
                 ltac:(clear - HD_read HD_gzerr; lia) ltac:(lia) ltac:(clear - HLOD HD_read HD_gzerr; lia)
                 ltac:(replace (bv_unsigned sp - (bv_unsigned sp + -48)) with 48 by lia; reflexivity)
                 ltac:(unfold GzReadPW2.GZREAD_TICKS_W, GzReadPW2.GZREADX_TICKS_W; lia)
                 ltac:(vm_compute; reflexivity) MU1 WM1 MI1 ST1).
      - exact (GzAvailPfU.avail_rep_munch RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH m m1 L p g st (LB ++ LBL)
                 (bv_unsigned sp + -48) (bv_unsigned sp) HSP48 ltac:(clear - HSPR; lia) HR Hheap Hrep MU1 WM1).
      - exact Hheap.
      - exact Hh.
      - exact Hd.
      - split; [exact Hen|]. split; [| split; [exact Htls | split; [exact Hb0 | exact Hro]]].
        destruct Hbuf as (_ & Hbx). split; [exact Cj1 | exact Hbx].
      - intros a Ha. destruct (HW a Ha) as [Hw Hb]. split; [| exact Hb]. clear - Hw HD_read HD_gzerr. lia.
      - intros a Ha. apply (GZ_RCLIENT_MONO (LB ++ LBL) (LB ++ LBL) (bv_unsigned sp) _ a (HRC a Ha));
          [lia | intros H; exact H].
      - exact HFX.
      - exact FR1.
      -  
        intros v bytes g3 d3 st3 m3 LBL3 F3 fc3 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31
          Hcp Hlk Hih3 Hbk3 _ _ Hhp Hbb Hmk Hjunk MI3 SK3.
        unfold QP. cbv beta iota.
        exists w5, w6, w7, w11, w12, w13, w14, w15, w16, w17, w28, w29, w30, w31, F3, fc3, m3, LBL3.
        split; [reflexivity|].
        split; [| split; [exact Hlk | split; [exact Hih3 | split; [exact Hbk3
                  | exact (conj Hhp (conj Hbb (conj Hmk Hjunk)))]]]].
        eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                  rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME
                  GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                  _ _ m st d LB LBL ra sp (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc fc3 lo B m1 m3 m3 _ _ st3 d3 LBL3 Hpre);
          [ rewrite Usp'; clear - HD_read HD_gzerr; lia
          | intros x Hxx _; apply MU1; cbn [Frame.outside]; split; [rewrite Usp' in Hxx; exact Hxx | exact I]
          | exact WM1 | exact Hcp | intros x _ _; reflexivity | exact (wmono_refl psegsUS m3) | exact MI3
          | rewrite Usp'; exact SK3 | intros a Ha; left; exact Ha ]. }
     
    assert (K5A : gz_again g = 1 -> forall y10 y13 : word,
      evt psegsUS (fun ms1 => implM psegsUS CC st QP ms1)
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-1)) y10 a1
                 (Z_to_bv 64 len) y13 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 GzreadTopWalkU.GW_5c) fc None m1 (seg_rom psegsUS))).
    { intros EAG1 y10 y13.
      eapply (GzreadTopWalkU.gw_5c1 _ p (gz_again g));
        [exact HP0 | clear - HPB HSP48 HSPR; lia | rewrite EAG1; lia | rewrite EAG1; lia | exact CAG1 |].
      apply evt_done. unfold CC.
      apply (GzErrorNullU.zliftS_run_eq _ (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_OK None)
               (fun g1 => gzread_KA f sf len g1 hk))).
      { cbv beta. unfold GzReadM.gzread_m.
        rewrite (proj2 (Z.eqb_eq _ _) HMODE). rewrite EAG1. cbn [Z.eqb negb].
        rewrite andb_false_r. cbn [andb].
        replace (2147483648 <=? len) with false by (symmetry; apply Z.leb_gt; clear - LR; lia).
        reflexivity. }
      pose proof Hpre as HpreQ. rewrite ESP in HpreQ.
      eapply (@GzErrCallSegU.gz_error_call_segU rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                bmapS rclientS str_out gz_defrep gz_infrep D_gzerr
                GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME GZ_TLS_BELOW
                GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE BMAP_IN GZ_BMAP_LOOKUP HGERR
                _ (gzread_KA f sf len) ZIface.Z_OK None 9 9 (fun g1 => gz_blks g1) (fun _ _ _ => True)
                (48 + Z.max D_read D_gzerr) GzReadPW2.GZREADX_TICKS_W 48 m m1 st d LB LBL ra
                (Z_to_bv 64 GzreadTopWalkU.GW_7c) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2
                (Z_to_bv 64 p) (Z_to_bv 64 (-1)) (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) y13 a4 a5 a6 a7
                a1 (Z_to_bv 64 len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B (bv_unsigned sp) p g
                [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] QP HpreQ).
      - exact HSPR.
      - lia.
      - reflexivity.
      - exact HD_gzerr.
      - clear - HD_read HD_gzerr; lia.
      - unfold GzOpenS.GZERROR_TICKS, GzReadPW2.GZREADX_TICKS_W; lia.
      - rewrite Usp'; lia.
      - vm_compute; reflexivity.
      - replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) by lia; exact MU1.
      - exact WM1.
      - exact MI1.
      - replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) by lia; exact ST1.
      - replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) by lia; exact FR1.
      - reflexivity.
      - apply ulit; clear - HP0 HPB HSP48 HSPR; lia.
      - exact (conj HP0 HP8).
      - vm_compute; reflexivity.
      - unfold gz_s32, ZIface.Z_OK; lia.
      - vm_compute; reflexivity.
      - exact HPATH.
      - exact (GzAvailPfU.avail_rep_munch RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH m m1 L p g st (LB ++ LBL)
                 (bv_unsigned sp + -48) (bv_unsigned sp) HSP48 ltac:(clear - HSPR; lia) HR Hheap Hrep MU1 WM1).
      - exact Hheap.
      - exact Hmok.
      - exact (proj1 (proj2 Hd)).
      - intros g1 kept (_ & alloc & ->). cbn [gz_error_m].
        apply gzread_KA_runL; [clear - LR; lia | exact (conj (rhinv_errok g Hrh) (msgok_errok g))
                              | exact (rdW_errmsg _ _ g (conj Hwb (conj Hwq Hui)))].
      - intros g1. apply gzread_KA_lfr.
      -  
        intros g1 d1 st1 m1' LBL1 F1 fc1 t0' t1' t2' a0' a1'' a2'' a3' a4' a5' a6' a7' t3' t4' t5' t6'
          (alloc & Eg1) HF1 Hcp1 Hbk1 Hlk1 Hlkp1 Hrep1 Hih1 FR1' HS1 HC1 HAN1 HSYS1 HERRK1 OLDK1 NEWK1.
        subst g1. cbn [gz_error_m] in *.
        rewrite (ret_pc_even GzreadTopWalkU.GW_7c); [| unfold GzreadTopWalkU.GW_7c; lia | reflexivity].
        apply (implM_evt psegsUS _ st1 QP (fun ms => implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                 (gzread_KA f sf len (gz_set_errmsg ZIface.Z_OK GzNoMsg g)) d1) st1 QP ms)); [| intros ms Hm; exact Hm].
        eapply GzreadTopWalkU.gw_7c.
        eapply GzreadTopWalkU.gw_84; [clear - LR; lia |].
        apply evt_done.
         
        pose proof Hxpre as (Etp & _ & _ & _ & _ & _ & _ & _ & AN & BUD & _ & IDS).
        destruct IDS as (LTd & _).
        pose proof Hcp1 as ((_ & _ & _ & RH1 & LR1 & RP1 & _ & _ & _ & KP1) & _).
        rewrite Usp' in RP1.
        pose proof Hheap as (NDg & HINg & UNg).
        assert (HHL : gz_in_heap L g LBL).
        { split; [exact NDg | split; [| exact UNg]].
          intros b0 Ib0. destruct (HINg b0 Ib0) as (k & Hk & _). exists k. split; [exact Hk | exact (BMAP_IN _ _ _ _ Hk)]. }
        assert (ND1 : List.NoDup (map blk_id LBL1)).
        { pose proof (GZ_RHEAP_NODUP st1 (LB ++ LBL1) m1' RH1) as NDA. rewrite map_app in NDA.
          exact (NoDup_app_remove_l _ _ NDA). }
        set (L1 := bmapS (DState.d_blocks d1) LBL1) in *.
        assert (FPK : forall a, gzfp L1 p (gz_set_errmsg ZIface.Z_OK GzNoMsg g) a -> gzfp L p g a).
        { intros a Ha. exact (GzFpKeepP.gzfp_keep_err0 RHEAP lbl_relS bmapS GZ_BMAP_LOOKUP GZ_RHEAP_NODUP d d1 LB LBL LBL1
                                st1 m1' p g alloc a HL LR1 RH1 HHL Hih1 Hlk1 Hlkp1 Ha). }
        assert (XFP : forall a, GzOpenS.gz_error_x L p g a -> gzfp L p g a)
          by (intros a Ha; exact (errx_fp L p g a NDg Ha)).
        assert (FPB : forall a, gzfp L p g a -> GzCallP.gz_in_blks (LB ++ LBL) a)
          by (intros a Ha; exact (fp_in_blks L p g (LB ++ LBL) a Hheap Hself Ha)).
        assert (BUFX : forall a, GzReadP.in_buf b len a ->
                  ~ (GzOpenS.gz_error_x L p g a \/ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a)).
        { intros a Ha Hx1. destruct Hbuf as (_ & Hbx). destruct (Hbx a Ha) as [N1 N2].
          destruct Hx1 as [Hx1 | Hx1]; [exact (N1 (XFP a Hx1)) | exact (N2 Hx1)]. }
        assert (MGB : DrvAgree.magree psegsUS (fun a => GzReadP.in_buf b len a) m1 m1').
        { intros a Hrg Ha.
          apply (GZ_RPRES_CLIENT (LB ++ LBL) (bv_unsigned sp + -48) _ m1 m1' a RP1 Hrg).
          - apply (GZ_RCLIENT_MONO (LB ++ LBL) (LB ++ LBL) (bv_unsigned sp) _ a (HRC a Ha));
              [clear; lia | intros H; exact H].
          - exact (BUFX a Ha). }
        assert (Cj1' : exists junk, rw_cells psegsUS m1' b [CB (Z.to_nat len) junk]).
        { destruct Cj1 as (junk & Cj). exists junk.
          apply (DrvAgree.rw_cells_magree psegsUS _ m1 m1' _ _ MGB Cj).
          cbn [cells_size csize]. intros a Ha. unfold GzReadP.in_buf. clear - Ha LR. lia. }
         
        assert (CPM : GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                        (Z.max D_read D_gzerr) GzReadPW2.GZREADX_TICKS_W m1 st d LB LBL (Z_to_bv 64 GzreadTopWalkU.GW_7c)
                        (sp48 sp) tp fc lo B).
        { exact (GzDpostSeqP.gz_call_pre_push psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS
                   prelro0S GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME GZ_TLS_BELOW
                   _ _ (Z.max D_read D_gzerr) GzReadPW2.GZREADX_TICKS_W m m1 st d LB LBL ra
                   (Z_to_bv 64 GzreadTopWalkU.GW_7c) sp tp fc (bv_unsigned sp + -48) lo B Hpre
                   ltac:(clear - HD_read; lia) ltac:(clear - HD_read; lia) ltac:(clear; lia)
                   ltac:(clear - HLOD HD_read HD_gzerr; lia)
                   ltac:(replace (bv_unsigned sp - (bv_unsigned sp + -48)) with 48 by lia; reflexivity)
                   ltac:(apply Z.le_refl) ltac:(vm_compute; reflexivity) MU1 WM1 MI1 ST1). }
        assert (ALLOC1 : DState.d_alloc_n d1 + GzReadPW2.GZREAD_TICKS_W < 2 ^ 31).
        { clear - HAN1 BUD. unfold GzReadPW2.GZREAD_TICKS_W, GzReadPW2.GZREADX_TICKS_W, GzOpenS.GZERROR_TICKS in *. lia. }
        assert (CPR : GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                        (Z.max D_read D_gzerr) GzReadPW2.GZREAD_TICKS_W m1' st1 d1 LB LBL1 (Z_to_bv 64 GzreadTopWalkU.GW_90)
                        (sp48 sp) tp fc1 lo B).
        { apply (GzDpostSeqP.gz_call_pre_next psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                   RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                   (Z.max D_read D_gzerr) GzReadPW2.GZREADX_TICKS_W (Z.max D_read D_gzerr) GzReadPW2.GZREAD_TICKS_W
                   m1 st d LB LBL
                   (Z_to_bv 64 GzreadTopWalkU.GW_7c) (Z_to_bv 64 GzreadTopWalkU.GW_90) (sp48 sp) tp fc lo B
                   (GzOpenS.gz_error_x L p g) st1 d1 m1' LBL1 fc1 CPM Hcp1).
          - intros a Ha. exact (FPB a (XFP a Ha)).
          - intros i Hi Hxi.
            apply (GZ_RHEAP_TLS st (LB ++ LBL) m (bv_unsigned tp - 48 + i) HR (FPB _ (XFP _ Hxi))).
            rewrite <- Etp. clear - Hi. lia.
          - clear - HD_read. lia.
          - vm_compute. reflexivity.
          - exact HS1.
          - exact HC1.
          - exact (proj1 HAN1).
          - exact ALLOC1. }
        eapply (gzr_call_read p b len a1 f sf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j lo B LB
                  (gz_set_errmsg ZIface.Z_OK GzNoMsg g) m1' st1 d1 LBL1 F1 fc1
                  t0' t1' t2' a3' a4' a5' a6' a7' a1 (Z_to_bv 64 len) t3' t4' t5' t6' QP).
        + exact HP0.
        + exact HP8.
        + exact HPB.
        + exact HSP48.
        + exact B1.
        + exact LR.
        + exact HF.
        + rewrite sfuel_errmsg. exact HSF.
        + exact CPR.
        + exact Hrep1.
        + exact (in_heap_app _ _ LB LBL1 Hih1).
        + destruct (rdW_errmsg ZIface.Z_OK GzNoMsg g (conj Hwb (conj Hwq Hui))) as (Wb1 & Wq1 & Ui1).
          exact (conj (proj1 Hh) (conj (rhinv_errok g Hrh) (conj Wq1 (conj Ui1 (conj (msgok_errok g) (conj Wb1
                   (conj Hcopy (conj Hea (conj Hbnd Hsz0))))))))).
        + split; [unfold GzReadPW2.rd_f2; rewrite HSYS1; exact (proj1 Hd) |].
          split; [rewrite HSYS1; exact (proj1 (proj2 Hd)) |].
          exact (HERRK1 (proj2 (proj2 Hd))).
        + split; [exact Hen |]. split; [| split; [exact Htls | split; [exact Hb0 | exact Hro]]].
          split; [exact Cj1' |].
          intros a Ha. destruct Hbuf as (_ & Hbx). destruct (Hbx a Ha) as [N1 N2].
          split; [intros H; exact (N1 (FPK a H)) | exact N2].
        + intros a Ha. destruct (HW a Ha) as [Hw Hb]. split; [| exact Hb]. clear - Hw HD_read HD_gzerr. lia.
        + intros a Ha. apply (GZ_RCLIENT_MONO (LB ++ LBL) (LB ++ LBL1) (bv_unsigned sp) _ a (HRC a Ha)); [clear; lia |].
          intros (k & Ik & Rk). apply in_app_or in Ik. destruct Ik as [Ik | Ik].
          * exists k. split; [apply in_or_app; left; exact Ik | exact Rk].
          * destruct (KP1 k Ik) as [Ik1 | Hall].
            -- exists k. split; [apply in_or_app; right; exact Ik1 | exact Rk].
            -- exfalso. destruct Hbuf as (_ & Hbx). exact (proj1 (Hbx a Ha) (XFP a (Hall a Rk))).
        + exact HFX.
        + replace (bv_unsigned sp + -48) with (bv_unsigned sp - 48) by lia. exact FR1'.
        +  
          intros v bytes g3 d3 st3 m3 LBL3 F3 fc3 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31
            Hcp3 Hlk3 Hih3 Hbk3 OLD3 NEW3 Hhp3 Hbb3 Hmk3 Hjunk3 MI3 SK3.
          unfold QP. cbv beta iota.
          exists w5, w6, w7, w11, w12, w13, w14, w15, w16, w17, w28, w29, w30, w31, F3, fc3, m3, LBL3.
          split; [reflexivity |].
          split; [| split; [| split; [exact Hih3 | split]]].
          * assert (CPK : GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                            rauxv_okS (sp48 sp) tp LB LBL
                            (fun a => GzOpenS.gz_error_x L p g a \/
                                      (gzfp L1 p (gz_set_errmsg ZIface.Z_OK GzNoMsg g) a \/ GzReadP.in_buf b len a))
                            lo m1 st3 d3 m3 LBL3 fc3 B).
            { split; [| exact (proj2 Hcp3)].
              exact (GzDpostSeqP.gz_dpost_trans psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                       rauxv_okS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST (sp48 sp) tp LB LBL LBL1 LBL3 _ _ lo B
                       m1 m1' m3 st1 st3 d1 d3 (proj1 Hcp1) (proj1 Hcp3) KP1). }
            eapply (@GzDpostSeqP.gz_call_post_seq_wf rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                      sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE
                      GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
                      _ _ m st d LB LBL ra sp (sp48 sp) tp fc fc3 lo B m1 m3 m3 _ _ st3 d3 LBL3 Hpre);
              [ rewrite Usp'; clear - HD_read HD_gzerr; lia
              | intros x Hxx _; apply MU1; cbn [Frame.outside]; split; [rewrite Usp' in Hxx; exact Hxx | exact I]
              | exact WM1 | exact CPK | intros x _ _; reflexivity | exact (wmono_refl psegsUS m3) | exact MI3
              | rewrite Usp'; exact SK3 | ].
            intros a [Ha | [Ha | Ha]]; left; [left; exact (XFP a Ha) | left; exact (FPK a Ha) | right; exact Ha].
          * exact (lkeep_transS d d1 d3 LBL LBL1 LBL3 Hlk1 Hlk3 OLD3 LTd (proj1 HAN1) HL LR1 ND1).
          *  
            intros x e Lx. destruct (Hbk1 x e Lx) as [Lx1 | ALL1].
            -- destruct (Hbk3 x e Lx1) as [Lx3 | ALL3]; [left; exact Lx3 |].
               right. intros k Ik Idk a Ra.
               destruct (KP1 k Ik) as [Ik1 | RX].
               ++ exact (FPK a (ALL3 k Ik1 Idk a Ra)).
               ++ exact (XFP a (RX a Ra)).
            -- right. intros k Ik Idk a Ra. exact (XFP a (ALL1 k Ik Idk a Ra)).
          * split; [exact Hhp3 |]. split; [exact Hbb3 |]. split; [| exact Hjunk3].
            intros b0 Ib0 Ib3. destruct (NEW3 b0 Ib3) as [Ib1 | FRESH].
            -- rewrite (Hmk3 b0 Ib1 Ib3).
               exact (GzFpKeepP.gzmap_keep_err0 RHEAP lbl_relS bmapS GZ_BMAP_LOOKUP GZ_RHEAP_NODUP d d1 LB LBL LBL1 st1
                        m1' g alloc b0 HL LR1 RH1 HHL Hih1 Hlk1 Hlkp1 Ib1).
            -- exfalso. destruct (HINg b0 Ib0) as (k & Ek & _).
               pose proof (GzKeepSeqP.lookup_some_mem_k _ b0 _ (GZ_BMAP_LOOKUP _ _ b0 k HL Ek)) as Hm.
               rewrite Forall_forall in LTd. pose proof (LTd _ Hm) as Hlt. cbn [fst] in Hlt.
               clear - Hlt FRESH HAN1. lia. }
    destruct EK as [EOK | (EK0 & EK5)].
    - destruct HAG as [EAG0 | EAG1].
      + eapply GzreadTopWalkU.gw_3cok; [exact HP0 | clear - HPB HSP48 HSPR; lia | exact EOK | exact CERR1 |].
        apply (K5 EAG0). unfold GzReadM.gz_serious. destruct EOK as [E|E]; rewrite E; reflexivity.
      + eapply GzreadTopWalkU.gw_3cok; [exact HP0 | clear - HPB HSP48 HSPR; lia | exact EOK | exact CERR1 |].
        apply (K5A EAG1).
    - destruct HAG as [EAG0 | EAG1].
      + destruct (Z.eq_dec (gz_have g) 0) as [HV0|HVN].
        *  
          eapply GzreadTopWalkU.gw_3cbad;
            [exact HP0 | clear - HPB HSP48 HSPR; lia | exact ERR | exact EK0 | exact EK5 | exact CERR1
            | rewrite EAG0 in CAG1; exact CAG1 | rewrite HV0 in CHV1; exact CHV1 |].
          intros y10 y13.
          eapply (GzreadTopWalkU.gw_epi _ (bv_unsigned sp) lo (-1) j ra s0 s1 s2 s3 m1 F fc);
            [lia | exact MI1 | exact ST1 | clear - HLOD HD_read HD_gzerr; lia | exact FR1 |].
          intros STf. rewrite <- ESP. apply evt_done. unfold CC.
          apply (GzAvailPfU.avail_implMU _ _ ((-1), [], g) d st QP _).
          { cbv beta. unfold GzReadM.gzread_m. rewrite (proj2 (Z.eqb_eq _ _) HMODE).
            replace (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)) with true; [reflexivity|].
            unfold GzReadM.gz_serious, ZIface.Z_OK, ZIface.Z_BUF_ERROR. rewrite EAG0, HV0.
            rewrite (proj2 (Z.eqb_neq _ _) EK0), (proj2 (Z.eqb_neq _ _) EK5). reflexivity. }
          apply evt_done. unfold QP. cbv beta iota.
          destruct Cj1 as (junk & Cj1).
          exists t0, t1, t2, a1, (Z_to_bv 64 len), y13, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m1, LBL.
          split; [reflexivity|].
          split.
          { exact (@GzDpostSeqP.gz_call_post_frame rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                     rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME
                     GZ_SCHED_BELOW _ _ m st d LB LBL ra sp tp fc lo B (bv_unsigned sp + -48) m1 _ Hpre
                     ltac:(clear - HLOD HD_read HD_gzerr; lia) MU1 WM1 MI1 STf). }
          split; [intros x e k _ _ Hk; exact (BMAP_IN _ _ _ _ Hk)|].
          split.
          { destruct Hheap as (N0 & HIN0 & U0). split; [exact N0 | split; [| exact U0]].
            intros b0 Ib0. destruct (HIN0 b0 Ib0) as (k & Hk & _). exists k. exact (conj Hk (BMAP_IN _ _ _ _ Hk)). }
          split; [intros x e Lx; left; exact Lx |].
          split.
          { split; [split; [| exact Hrh] | split; [exact Hwq | split; [exact Hui | exact Hcopy]]].
            exact (GzAvailPfU.avail_rep_munch RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH m m1 L p g st (LB ++ LBL)
                     (bv_unsigned sp + -48) (bv_unsigned sp) HSP48 ltac:(clear - HSPR; lia) HR Hheap Hrep MU1 WM1). }
          split.
          { pose proof Cj1 as [[CW _] _]. cbn [cells_wf cell_wf] in CW. destruct CW as (CW1 & _).
            pose proof (GzAvailPfU.rw_cells_rebytes m1 b _ ([CB 0 []] ++ [CB (Z.to_nat len) junk]) Cj1
                          ltac:(cbn [app cells_wf cell_wf]; split; [reflexivity | split; [exact CW1 | exact I]])
                          ltac:(cbn [app cells_bytes cbytes]; reflexivity)) as C2.
            destruct (GzAvailPfU.rw_cells_split2 m1 b [CB 0 []] _ C2) as [C0 _]. exact C0. }
          split; [intros b0 _ _; reflexivity | exists junk; exact Cj1].
        * eapply (GzreadTopWalkU.gw_3chv _ p (gz_err g) (gz_have g));
            [exact HP0 | clear - HPB HSP48 HSPR; lia | exact ERR | exact EK0 | exact EK5 | clear - HHV HVR; lia
            | exact HVN | exact CERR1 | rewrite EAG0 in CAG1; exact CAG1 | exact CHV1 |].
          apply (K5 EAG0).
          unfold GzReadM.gz_serious. rewrite EAG0.
          replace (gz_have g =? 0) with false by (symmetry; apply Z.eqb_neq; exact HVN).
          rewrite andb_false_r. reflexivity.
      + eapply (GzreadTopWalkU.gw_3cag _ p (gz_err g) (gz_again g));
          [exact HP0 | clear - HPB HSP48 HSPR; lia | exact ERR | exact EK0 | exact EK5 | rewrite EAG1; lia
          | rewrite EAG1; lia | exact CERR1 | exact CAG1 |].
        apply (K5A EAG1).
  Qed.
End GzreadComp.
