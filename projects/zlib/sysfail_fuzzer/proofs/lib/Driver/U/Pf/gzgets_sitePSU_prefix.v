(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells Step Frame ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun
  GzRunFacts GzRunS SysState GzBoundS GzGetsM GzReadRunL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzLocaleP GzReadPW2 ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC GzReadSUW GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadSkipWS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require gzgets_sitePSU_kit gzgets_sitePSU_facts gzgets_sitePSU_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require gzgets_sitePSU_kit2 gzgets_sitePSU_loop GzArmCallSU GzArmCallSUf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzLiftDropP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS GzReadReadWS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP ZliftSExitP GzOpenS GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require SpineGlueSU ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunPd GzErrorRun GzReadLfrS GzReadCP0 GzReadKeepS SysReach GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require gzgets_siteP_runWS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzReadSzPf GzReadFuelSPf GzRdPreProofs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzHandleSU GzReadSUW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require gzgets_sitePSU_closePf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.



Local Ltac gzk_is_ar T :=
  lazymatch T with
  | @eq Z _ _ => idtac
  | @eq nat _ _ => idtac
  | @eq N _ _ => idtac
  | @eq bool _ _ => idtac
  | ?A <-> ?B => gzk_is_ar A; gzk_is_ar B
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  | le _ _ => idtac
  | lt _ _ => idtac
  | ge _ _ => idtac
  | gt _ _ => idtac
  | N.le _ _ => idtac
  | N.lt _ _ => idtac
  | False => idtac
  | not ?A => gzk_is_ar A
  | ?A /\ ?B => gzk_is_ar A; gzk_is_ar B
  | ?A \/ ?B => gzk_is_ar A; gzk_is_ar B
  end.
Local Ltac gzk_arith :=
  repeat match goal with
  | H : ?T |- _ => lazymatch type of T with Prop => tryif gzk_is_ar T then fail else clear H end
  end.
Local Ltac gzk_ar_goal G :=
  lazymatch G with
  | ?A -> ?B => gzk_is_ar A; gzk_ar_goal B
  | _ => gzk_is_ar G
  end.
Local Ltac klia := lazymatch goal with |- ?G => gzk_ar_goal G end; gzk_arith; lia.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation drC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
#[local] Abbreviation irC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation hk0 := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation INVW := GzReadSkipWS.INVW.
#[local] Abbreviation psiL := GzReadRunL.gz_psiL.
#[local] Abbreviation Lmap := gzgets_sitePSU_kit.Lmap.
#[local] Abbreviation WQ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ.

 
 
Definition LTm (len : Z) (f : nat) (g : gzst) : GH -> SMG (option (list Z) * gzst) :=
  fun hk => ZIface.sbind
    (if len - 1 =? 0 then ZIface.sret ([], g) else gzgets_sitePSU_loop.gl f (Z.to_nat (len - 1)) (len - 1) [] g hk)
    (fun r => gzgets_sitePSU_loop.gtail len r hk).
 
Definition RESTm (len : Z) (f : nat) (r : Z * gzst) : GH -> SMG (option (list Z) * gzst) :=
  fun hk => let '(rs, g) := r in if rs =? -1 then ZIface.sret (None, g) else LTm len f g hk.
 
Definition skl (f n : nat) (g : gzst) : GH -> SMG (Z * gzst) :=
  fun hk => GzReadM.gz_skip_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk n f g.
Definition SKm (len : Z) (f n : nat) (g : gzst) : GH -> SMG (option (list Z) * gzst) :=
  fun hk => ZIface.sbind (skl f n g hk) (fun r => RESTm len f r hk).
 
Definition K1m (len : Z) (f sf : nat) (g : gzst) : GH -> SMG (option (list Z) * gzst) :=
  fun hk => ZIface.sbind (if negb (gz_skip g =? 0) then skl f sf g hk else ZIface.sret (0, g)) (fun r => RESTm len f r hk).



Definition skiphave_rep_stmt : Prop :=
  forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst)
         (pa ma ia oa nx st0 jk hw ef rs fn ni no ao nx' : Z) (pad1 pad2 zr1 zr2 : list byte),
    GzStateP.blk_is L (gz_self g) p 248 ->
    rw_cells psegsUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_ranges g -> GzStateP.gzrest psegsUS drC irC m L p g pa ma ia oa ->
    (GzStateP.gz_bufs g = false -> gz_in g = None /\ gz_out g = None) ->
    GzStateP.gz_apart L g p -> GzReadM.gz_rhinv g ->
    0 < gz_have g -> 0 < gz_skip g ->
    Frame.munch [(p, p + 248)] m m' -> Frame.wmono psegsUS m m' ->
    rw_cells psegsUS m' p
      (GzStateP.gz_cells (GzReadM.gz_skip_have_m g) pa ma ia oa nx' st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    GzStateP.gzrep psegsUS drC irC m' L p (GzReadM.gz_skip_have_m g).
Definition eofres_rep_stmt : Prop :=
  forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst)
         (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    GzStateP.blk_is L (gz_self g) p 248 ->
    rw_cells psegsUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_ranges g -> GzStateP.gzrest psegsUS drC irC m L p g pa ma ia oa ->
    (GzStateP.gz_bufs g = false -> gz_in g = None /\ gz_out g = None) ->
    GzStateP.gz_apart L g p -> GzReadM.gz_rhinv g ->
    Frame.munch [(p, p + 248)] m m' -> Frame.wmono psegsUS m m' ->
    rw_cells psegsUS m' p
      (GzStateP.gz_cells (GzReadLoopDS.eofres g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    GzStateP.gzrep psegsUS drC irC m' L p (GzReadLoopDS.eofres g).
 
Definition skip_wq_stmt (f : nat) : Prop :=
  forall sf g gh rc g1 gh1, skl f sf g hk0 gh = Prog.MRet ((rc, g1), gh1) -> WQ g -> WQ g1.
 
Definition fetch_ps_stmt (f : nat) : Prop :=
  forall g gh rc g1 gh1, gzgets_sitePSU_kit.fetch_m f g hk0 gh = Prog.MRet ((rc, g1), gh1) ->
    gz_pos g1 = gz_pos g /\ gz_skip g1 = gz_skip g /\ (WQ g -> WQ g1).

 
Lemma sbind_assoc_ret : forall {St A B C} (m : ZIface.SM St A) (k1 : A -> ZIface.SM St B) (k2 : B -> ZIface.SM St C) s a s1,
  m s = Prog.MRet (a, s1) ->
  ZIface.sbind (ZIface.sbind m k1) k2 s = ZIface.sbind m (fun a => ZIface.sbind (k1 a) k2) s.
Proof. intros St A B C m k1 k2 s a s1 E. unfold ZIface.sbind. rewrite E. reflexivity. Qed.

 
Lemma fetch_rc : forall f g gh r gh', gzgets_sitePSU_kit.fetch_m f g hk0 gh = Prog.MRet (r, gh') -> fst r = 0 \/ fst r = -1.
Proof.
  intros f g gh r gh' H. unfold gzgets_sitePSU_kit.fetch_m, GzReadM.gz_fetch_m in H.
  destruct (GzReadM.gz_serious g && (gz_again g =? 0)).
  { apply GzReadCP0.sret_mret in H as (-> & _). right. reflexivity. }
  revert g gh r gh' H. generalize f at 2 as fu. intros fu. induction fu as [|fu IH]; intros g gh r gh' H;
    cbn [GzReadM.gz_fetch_loop] in H.
  { apply GzReadCP0.sret_mret in H as (-> & _). right. reflexivity. }
  repeat (cbv beta iota zeta in H; first
    [ (apply GzReadCP0.sret_mret in H as (-> & _); cbn [fst]; first [left; reflexivity | right; reflexivity])
    | (exact (IH _ _ _ _ H))
    | (let x := fresh "x" in let s := fresh "s" in apply GzReadCP0.sbind_mret in H as (x & s & _ & H))
    | match type of H with
      | (if ?b then _ else _) _ = Prog.MRet _ => destruct b
      | (match ?x with _ => _ end) _ = Prog.MRet _ => destruct x
      | (if ?b then _ else _) = _ => destruct b
      end ]).
Qed.

 
Lemma skip_rc : forall f sf g gh r gh', skl f sf g hk0 gh = Prog.MRet (r, gh') -> fst r = 0 \/ fst r = -1.
Proof.
  intros f sf. unfold skl. induction sf as [|n IH]; intros g gh r gh' H; cbn [GzReadM.gz_skip_loop] in H.
  { apply GzReadCP0.sret_mret in H as (-> & _). right. reflexivity. }
  repeat (cbv beta iota zeta in H; first
    [ (apply GzReadCP0.sret_mret in H as (-> & _); cbn [fst]; first [left; reflexivity | right; reflexivity])
    | (exact (IH _ _ _ _ H))
    | (let x := fresh "x" in let s := fresh "s" in apply GzReadCP0.sbind_mret in H as (x & s & _ & H))
    | match type of H with
      | (if ?b then _ else _) _ = Prog.MRet _ => destruct b
      | (match ?x with _ => _ end) _ = Prog.MRet _ => destruct x
      | (if ?b then _ else _) = _ => destruct b
      end ]).
Qed.

 
#[local] Abbreviation TT := (fun (_ : option (list Z) * gzst) (_ : list N) => True).

Lemma run_LT : forall len f g, 1 <= len -> INVW g -> GzRunFacts.gz_runL 7 7 ZHooksD.G0 (LTm len f g) (gz_blks g) TT.
Proof.
  intros len f g L1 HI. pose proof (GzReadSkipWS.psiL_range g) as PR. unfold LTm.
  destruct (len - 1 =? 0) eqn:EZ.
  - eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0)
      (R1 := fun r k => r = ([], g) /\ k = gz_blks g);
      [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
    intros r kk [-> ->]. unfold gzgets_sitePSU_loop.gtail. cbv beta iota.
    destruct (_ && _); apply GzRunFacts.gz_runL_ret; [lia | lia | exact I | lia | lia | exact I].
  - apply Z.eqb_neq in EZ.
    eapply GzReadRunPf.gz_runL_bindN with (n1 := psiL g + 1) (j1 := psiL g + 1) (n2 := 0) (j2 := 0);
      [lia | lia | lia | |].
    + exact (gzgets_siteP_runWS.gzs43_loop_runW GzReadRunPd.gz_fetch_runPdL (Z.to_nat (len - 1)) f (len - 1) [] g ltac:(lia) HI).
    + intros [bytes g2] kept2 _. unfold gzgets_sitePSU_loop.gtail. cbv beta iota.
      destruct (_ && _); apply GzRunFacts.gz_runL_ret; [lia | lia | exact I | lia | lia | exact I].
Qed.

Lemma run_REST : forall len f r, 1 <= len -> INVW (snd r) -> GzRunFacts.gz_runL 7 7 ZHooksD.G0 (RESTm len f r) (gz_blks (snd r)) TT.
Proof.
  intros len f [rs g] L1 HI. cbn [snd] in HI |- *. unfold RESTm.
  destruct (rs =? -1); [apply GzRunFacts.gz_runL_ret; [lia | lia | exact I] | exact (run_LT len f g L1 HI)].
Qed.

Lemma run_skl : forall f n g, INVW g ->
  GzRunFacts.gz_runL (psiL g) (psiL g) ZHooksD.G0 (skl f n g) (gz_blks g) (GzReadRun.rrelI INVW g).
Proof.
  intros f n g HI.
  exact (GzReadLoopDS.gz_skip_loop_runL (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) f psiL INVW
           (GzReadSkipWS.fetch_inst GzReadRunPd.gz_fetch_runPdL f) GzReadSkipWS.INVW_msgok GzReadSkipWS.INVW_path
           GzReadSkipWS.INVW_skip_have GzReadSkipWS.psiL_skip_have GzReadSkipWS.psiL_nonneg GzReadSkipWS.psiL_eofmsg
           GzReadSkipWS.INVW_have_nonneg GzReadSkipWS.INVW_eof GzReadSkipWS.INVW_eof_err n g HI).
Qed.

Lemma run_SK : forall len f n g, 1 <= len -> INVW g -> GzRunFacts.gz_runL 13 13 ZHooksD.G0 (SKm len f n g) (gz_blks g) TT.
Proof.
  intros len f n g L1 HI. pose proof (GzReadSkipWS.psiL_range g) as PR. unfold SKm.
  eapply GzReadRunPf.gz_runL_bindN with (n1 := psiL g) (j1 := psiL g) (n2 := 7) (j2 := 7); [lia | lia | lia | exact (run_skl f n g HI) |].
  intros a kept (HI1 & P1 & _).
  eapply GzRunFacts.gz_runL_perm; [exact P1 | intros; exact I | exact (run_REST len f a L1 HI1)].
Qed.

Lemma run_K1 : forall len f sf g, 1 <= len -> INVW g -> GzRunFacts.gz_runL 20 20 ZHooksD.G0 (K1m len f sf g) (gz_blks g) TT.
Proof.
  intros len f sf g L1 HI. unfold K1m.
  destruct (negb (gz_skip g =? 0)).
  - eapply GzRunFacts.gz_runL_weaken; [| | | exact (run_SK len f sf g L1 HI)]; [lia | lia | intros; exact I].
  - eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 7) (j2 := 7)
      (R1 := fun r kk => r = (0, g) /\ kk = gz_blks g);
      [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
    intros r kk [-> ->]. exact (run_REST len f (0, g) L1 HI).
Qed.

 
Lemma lf_fetch : forall f fu g, GzReadLfrS.lf
  (GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 fu g).
Proof. intros f fu g. exact (GzReadLfrS.gz_fetch_m_lfr_rd strerr f ZHooksD.G0 fu g). Qed.
Lemma lf_skl : forall f n g, GzReadLfrS.lf (skl f n g hk0).
Proof. intros f n g. exact (GzReadLfrS.gz_skip_m_lfr_rd strerr f ZHooksD.G0 n f g). Qed.
Lemma lf_gl : forall f fuel left acc g, GzReadLfrS.lf (gzgets_sitePSU_loop.gl f fuel left acc g hk0).
Proof.
  intros f fuel. unfold gzgets_sitePSU_loop.gl. induction fuel as [|fu IH]; intros left acc g; cbn [GzGetsM.gzgets_loop];
    GzReadLfrS.lf_go ltac:(first [apply IH | apply lf_fetch]).
Qed.
Lemma lf_LT : forall len f g, GzReadLfrS.lf (LTm len f g hk0).
Proof. intros len f g. unfold LTm, gzgets_sitePSU_loop.gtail. GzReadLfrS.lf_go ltac:(first [apply lf_gl]). Qed.
Lemma lf_REST : forall len f r, GzReadLfrS.lf (RESTm len f r hk0).
Proof. intros len f r. unfold RESTm. GzReadLfrS.lf_go ltac:(first [apply lf_LT]). Qed.
Lemma lfr_REST : forall len f r, GzRunFacts.gz_lfr ZHooksD.G0 (RESTm len f r).
Proof. intros len f r. apply GzReadLfrS.lfr_of_lf. apply lf_REST. Qed.
Lemma lfr_K1 : forall len f sf g, GzRunFacts.gz_lfr ZHooksD.G0 (K1m len f sf g).
Proof. intros len f sf g. apply GzReadLfrS.lfr_of_lf. unfold K1m. GzReadLfrS.lf_go ltac:(first [apply lf_REST | apply lf_skl]). Qed.
Lemma lfr_LT : forall len f g, GzRunFacts.gz_lfr ZHooksD.G0 (LTm len f g).
Proof. intros len f g. apply GzReadLfrS.lfr_of_lf. apply lf_LT. Qed.

 
Lemma gs_app_gs0 : forall (d : DS) gh', ZHooksS.gs_tick gh' = d_alloc_n d -> ZHooksS.gs_sched32 gh' = d_sched32 d ->
  ZHooksS.gs_cfg gh' = d_cfg d -> ZHooksS.gs_sys gh' = DslZlibS.zt_sys (d_t d) -> ZHooksS.gs_errno gh' = DslZlibS.zt_errno (d_t d) ->
  gh' = GzRunFacts.gs_app (ZHooksS.gs0 d) (ZHooksS.gs_log gh').
Proof.
  intros d [t sc cf sy er lg] T S C Y E. cbn in *. subst. unfold GzRunFacts.gs_app, ZHooksS.gs_with. cbn. reflexivity.
Qed.
Lemma gs_app_app : forall gh l1 l2, GzRunFacts.gs_app (GzRunFacts.gs_app gh l1) l2 = GzRunFacts.gs_app gh (l1 ++ l2).
Proof. intros [t sc cf sy er lg] l1 l2. unfold GzRunFacts.gs_app, ZHooksS.gs_with. cbn. rewrite app_assoc. reflexivity. Qed.
Lemma gs_app_nil : forall gh, GzRunFacts.gs_app gh [] = gh.
Proof. intros [t sc cf sy er lg]. unfold GzRunFacts.gs_app, ZHooksS.gs_with. cbn. rewrite app_nil_r. reflexivity. Qed.

 
Lemma rpc_A0 : ret_pc (wz gzgets_sitePSU_walk.U_GG_A0) = wz gzgets_sitePSU_walk.U_GG_A0.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma rpc_B0 : ret_pc (wz gzgets_sitePSU_walk.U_GG_B0) = wz gzgets_sitePSU_walk.U_GG_B0.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

 
Lemma im_walk : forall {A} (c : Monad.M PState A) s Q ms,
  evt psegsUS (fun ms' => implM psegsUS c s Q ms') ms -> implM psegsUS c s Q ms.
Proof. intros A c s Q ms H. eapply Monad.implM_evt; [exact H|]. intros ms' X. exact X. Qed.

 
Lemma io0 : forall (m : mem), sbufs_cellsSU m ->
  exists junk, rw_cells psegsUS m SU_SC_IO [CB (length (@nil Z)) (to_bytes []); CB (32769 - length (@nil Z)) junk].
Proof.
  intros m ((io & [[W B] R]) & _). exists io. cbn [length]. rewrite Nat.sub_0_r.
  split; [split|].
  - split; [reflexivity | exact W].
  - exact B.
  - exact R.
Qed.

 
Lemma fetch_run : forall f g, INVW g -> gz_have g = 0 -> negb (gz_eof g =? 0) && (gz_avail_in g =? 0) = false ->
  GzRunFacts.gz_runLd (fun r => Z.max 0 (if GzReadRun.gz_exitR r then psiL g else psiL g - psiL (snd r))) 5 ZHooksD.G0
    (gzgets_sitePSU_kit.fetch_m f g) (gz_blks g)
    (fun r kept => GzReadRun.rrelI INVW g r kept /\ (GzReadRun.gz_exitR r = false -> psiL (snd r) <= psiL g)).
Proof.
  intros f g HI H0 NE.
  eapply GzRunFacts.gz_runLd_weaken; [| | | exact (GzReadSkipWS.fetch_inst GzReadRunPd.gz_fetch_runPdL f g HI H0 NE)];
    [intros r; apply Z.le_max_r | lia | intros r kept X; exact X].
Qed.


 
Definition io_keep_stmt {rc : runConstT} (hp : option DslZlibS.zobj -> Z -> Prop) : Prop :=
  forall (F : actxSU) (d d' : DS) (st st' : PState) (m m' : mem) (c : vmc) (LA LBL LBL' : list block) (W : Z -> Prop)
         (sp : Z) (fc' : bv 32) (g : gzst),
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
    GzStateP.gz_in_heap (Lmap d LBL) g ((ac_lb F ++ LA) ++ LBL) ->
    ac_lo F <= sp <= GzArmCallSU.gzarm_spU F ->
    GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      (Z_to_bv 64 sp) (Z_to_bv 64 RATP) (ac_lb F ++ LA) LBL W (ac_lo F) m st' d' m' LBL' fc' (ac_ab F) ->
    (forall a, W a -> in_block LBL a \/ GzReadP.no_buf a) ->
    forall a, SU_SC_IO <= a < SU_SC_IO + 32769 -> m' (wa a) = m (wa a).

Lemma io_keep : forall {rc : runConstT} (hp : option DslZlibS.zobj -> Z -> Prop), io_keep_stmt hp.
Proof.
  intros rc hp F d d' st st' m m' c LA LBL LBL' W sp fc' g AOK MI _ SPR CP WB a Ha.
  destruct CP as ((_ & _ & _ & _ & _ & RP & _) & _).
  pose proof MI as (_ & _ & _ & _ & _ & HP & _).
  assert (RA : bv_unsigned (Z_to_bv 64 RATP) = RATP) by (unfold RATP; vm_compute; reflexivity).
  refine (proj1 (RP a _ _ _)).
  - unfold SU_SC_IO in Ha. lia.
  - right; left. split; [unfold SU_SC_IO in Ha; lia|].
    unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, SU_SC_IO in *. lia.
  - intros [Wa|Xa].
    + destruct (WB a Wa) as [(k & Hk & Hr)|[]].
      assert (Hk' : In k (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hk).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hk') as (Q1 & _ & _ & Q4 & Q5).
      unfold SU_SC_IO in Ha. lia.
    + unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepSU.sched_fpSU, PAEF_BLOCK, PAEF_EXT in Xa.
      rewrite RA in Xa. unfold RATP, SU_SC_IO in *. lia.
Qed.

Lemma frame12_size : forall x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26,
  Z.of_nat (cells_size (gzgets_sitePSU_loop.frame12 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26)) = 96.
Proof. reflexivity. Qed.

Lemma s64_id : forall x, -2^63 <= x < 2^63 -> SysState.s64 x = x.
Proof.
  intros x Hx. unfold SysState.s64, SysState.m64.
  destruct (Z.le_gt_cases 0 x) as [Hp|Hn].
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec x (2^63)); lia.
  - replace (x mod 2^64) with ((x + 1 * 2^64) mod 2^64) by (apply Z.mod_add; lia).
    rewrite Z.mod_small by lia. destruct (Z.ltb_spec (x + 1 * 2^64) (2^63)); lia.
Qed.

Lemma skip_have_ps : forall g, 0 <= gz_have g -> 0 <= gz_skip g -> -2^63 <= gz_pos g -> gz_pos g + gz_skip g < 2^63 ->
  gz_pos (GzReadM.gz_skip_have_m g) + gz_skip (GzReadM.gz_skip_have_m g) = gz_pos g + gz_skip g.
Proof.
  intros g H S P Q. unfold GzReadM.gz_skip_have_m, GzReadM.gz_set_xfer.
  change (gz_pos (gz_set_skip (gz_skip g - Z.min (gz_have g) (gz_skip g)) (gz_set_x (gz_have g - Z.min (gz_have g) (gz_skip g))
            (gz_next g + Z.min (gz_have g) (gz_skip g)) (SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g))) g)))
    with (SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g))).
  change (gz_skip (gz_set_skip (gz_skip g - Z.min (gz_have g) (gz_skip g)) (gz_set_x (gz_have g - Z.min (gz_have g) (gz_skip g))
            (gz_next g + Z.min (gz_have g) (gz_skip g)) (SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g))) g)))
    with (gz_skip g - Z.min (gz_have g) (gz_skip g)).
  rewrite s64_id by lia. lia.
Qed.

Section Prefix.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
   
  Variable GZSKIP_DEPTH_SU : Z.
  Hypothesis GZK : @GzReadSUW.gz_skip_stmtSUW2 rc GzCallConcU.gzc_RHEAPU
    GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
    GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU
    drC irC GZSKIP_DEPTH_SU.
  Hypothesis GZKD : 0 <= GZSKIP_DEPTH_SU.
  Variable GZERROR_STACK_SU : Z.
  Hypothesis GZE : forall (F : actxSU) (LA : list block),
    @GzOpenSU.gz_error_spec_sU_stmtD rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU (GzCallConcU.gzc_str_outU F LA) GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
      GzCallConcU.gzc_rclientU AddrUS.f_gz_error GzCallConcU.gzc_bmapU drC irC GZERROR_STACK_SU.
  Hypothesis GZED : 0 <= GZERROR_STACK_SU.


   
    Lemma gzs_error_callG : forall {B : Type} (F : actxSU) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block)
      (sp p : Z) (g : gzst) (err : Z) (msg : option (list Z)) (k : gzst -> GH -> SMG B)
      (n1 : gzst -> Z) (N1 j1 : Z) (R1 : gzst -> list N -> Prop) (n2 j2 : Z) (own2 : gzst -> list N)
      (R2 : gzst -> B -> list N -> Prop) (Q : B * DS -> PState -> machine_state -> Prop)
      (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
    LibBlkMap.lbl_rel (d_blocks d) LBL -> List.NoDup (map fst (d_blocks d)) -> ids_ok (d_blocks d) (d_alloc_n d) ->
    d_alloc_n d + N1 < 2^31 -> GzOpenS.GZERROR_TICKS <= N1 -> (forall a, 0 <= n1 a <= N1) ->
    ac_lo F + GZERROR_STACK_SU <= sp -> sp <= GzArmCallSU.gzarm_spU F -> sp mod 16 = 0 ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc -> GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
    0 <= p < 2^64 -> GzHandleSU.gz_ptrU p ->
    bv_signed a1 = err -> In err gzgets_sitePSU_kit2.rd_errs -> gzgets_sitePSU_kit2.err_msg_pre F LA LBL d m sp p g msg a2 ->
    GzStateP.gzrep psegsUS drC irC m (Lmap d LBL) p g ->
    GzStateP.gz_in_heap (Lmap d LBL) g ((ac_lb F ++ LA) ++ LBL) ->
    gzgets_sitePSU_kit2.err_hpre g -> GzReadPW2.rd_f2s g d ->
    GzRunFacts.gz_runLd n1 j1 ZHooksD.G0 (gzgets_sitePSU_kit2.err_m g err msg) (gz_blks g) R1 ->
    (forall a kept, R1 a kept -> forall b, In b (gz_blks a) -> In b kept) ->
    (forall a kept, R1 a kept -> GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (k a) (own2 a) (R2 a)) ->
    (forall a, GzRunFacts.gz_lfr ZHooksD.G0 (k a)) ->
    (forall g' d' st' m' LBL' fc' (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
            (FR' : bvmap 5 word),
       gzgets_sitePSU_kit2.err_post hp F d st m c LA LBL sp p g err msg (n1 g') g' d' st' m' LBL' fc' ->
       (forall r, bv_unsigned r <> 10 ->
          LinuxProcessSemantics.Riscv.Sem.reg_get FR' r = LinuxProcessSemantics.Riscv.Sem.reg_get FR r) ->
       (exists kept, R1 g' kept) ->
       GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
         GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
         (Z_to_bv 64 sp) (Z_to_bv 64 RATP) (ac_lb F ++ LA) LBL (GzOpenS.gz_error_x (Lmap d LBL) p g) (ac_lo F) m st' d' m'
         LBL' fc' (ac_ab F) ->
       implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k g') d') st' Q
         (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP) t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegsUS))) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                    (fun hk => ZIface.sbind (gzgets_sitePSU_kit2.err_m g err msg hk) (fun a => k a hk)) d) st Q
      (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP) t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrUS.f_gz_error) fc None m (seg_rom psegsUS)).
  Proof using GZE GZED.
    intros B F d st m c LA LBL sp p g err msg k n1 N1 j1 R1 n2 j2 own2 R2 Q ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc AOK NL LBR NDB IDS ROOM NT NB DLO DHI SP16 RA FC LOC PR PTR
      A1 ERR MSG REP INH HPRE F2S RUN1d RINC RUN2 LF2 K.
    pose proof (GzRunFacts.gz_runL_of_runLd n1 N1 j1 ZHooksD.G0 (gzgets_sitePSU_kit2.err_m g err msg) (gz_blks g) R1
                  (fun a => proj2 (NB a)) RUN1d) as RUN1.
    pose proof F2S as (F2 & SW & F2E).
    destruct (RUN1d (ZHooksS.gs0 d) SW) as (g' & gh' & es & E & LG & _ & _ & EV & TK & NTK & _ & _ & _ & HR1).
    pose proof NL as (_ & _ & WF0 & _).
    assert (T0 : 0 <= d_alloc_n d) by (pose proof (vw_alloc_n _ WF0); lia).
    assert (EV0 : GzRunS.gz_events_ok (d_alloc_n d) (gz_blks g) [] es) by exact EV.
    assert (RL : rev (ZHooksS.gs_log gh') = es).
    { rewrite LG. cbn [ZHooksS.gs_log ZHooksS.gs0]. rewrite app_nil_r, rev_involutive. reflexivity. }
    assert (TB : d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es) < 2^31) by (pose proof (NB g'); lia).
    assert (EV1 : GzRunS.gz_events_ok (d_alloc_n d) (gz_blks g) [] (rev (ZHooksS.gs_log gh'))) by (rewrite RL; exact EV0).
    assert (TB1 : d_alloc_n d + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh'))) < 2^31) by (rewrite RL; exact TB).
    assert (IDL : forall y, In y (d_blocks d) -> Z.of_N (fst y) < d_alloc_n d)
      by (intros y Hy; exact (proj1 (Forall_forall _ _) (proj1 IDS) y Hy)).
    pose proof (GzLiftSeqP.gzl_fresh raw_malloc raw_free _ ZHooksD.G0 (gzgets_sitePSU_kit2.err_m g err msg) d g' gh'
                  (gz_blks g) E EV1 T0 TB1 NDB) as FL.
    pose proof (GzLiftDropP.gzl_dropped raw_malloc raw_free _ ZHooksD.G0 (gzgets_sitePSU_kit2.err_m g err msg) d g' gh'
                  (gz_blks g) E EV1 T0 TB1 NDB IDL) as DL.
    destruct (gzgets_sitePSU_kit2.gzs_err_run_facts ZHooksD.G0 g err msg (ZHooksS.gs0 d) g' gh' E ERR HPRE)
      as (SHP & HPRE' & MSG' & _ & SAME & CODE & SYS').
    cbn [ZHooksS.gs_sys ZHooksS.gs0] in SYS'.
    eapply (GzLiftSeqP.gzl_seq raw_malloc raw_free psegsUS _ _ ZHooksD.G0 (gzgets_sitePSU_kit2.err_m g err msg) k d N1 j1 n2 j2 (gz_blks g) R1
              own2 R2 st _ Q _ SW RUN1 RUN2 LF2).
    - eapply GzLiftSeqP.gzl_implM_leaves; [eapply GzLiftSeqP.gzl_implM_leaves|].
      2: exact FL.
      2: exact DL.
      refine (GzLiftSeqP.gzl_implM_leaves psegsUS _ (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (gzgets_sitePSU_kit2.err_m g err msg)) d st
                _ _ _ _ (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 (gzgets_sitePSU_kit2.err_m g err msg) d g' gh' E)).
      refine (ZliftSExitP.zliftS_exit_implM psegsUS _ ZHooksD.G0 (gzgets_sitePSU_kit2.err_m g err msg) d g' gh' st _ _ E _).
      refine (GZE F LA ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP) t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m st d (ac_lb F ++ LA) LBL p g err msg (ac_lo F) (ac_ab F)
                _ PTR A1 (gzgets_sitePSU_kit2.gzs_rd_errs_s32 err ERR) MSG (GzReadM.gz_rhinv_path g (proj1 HPRE)) REP
                (gzgets_sitePSU_kit2.gzs_inh_lbl d LBL g _ INH) _).
      + apply unsigned_lit. lia.
      + refine (gzgets_sitePSU_kit.gzs_call_pre_lbl hp F d st m c LA LBL sp GZERROR_STACK_SU GzOpenS.GZERROR_TICKS ra fc
                  AOK NL LBR IDS _ GZED DLO DHI SP16 _ RA FC LOC);
          [lia | unfold GzOpenS.GZERROR_TICKS, ARM_TICKS_MAX; lia].
    - intros g0 d1 s1' ms1 ((((POST & FA & ZX & TKD & SO') & LV) & FRSH) & DRP).
      cbn [fst snd] in FA, TKD, LV, FRSH, DRP. subst g0.
      destruct LV as (_ & _ & _ & _ & SY & SE).
      destruct POST as (F' & fc' & FPR & POST & LKP).
      cbv beta iota in POST.
      destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & LBL'
                        & -> & GPOST & BK & LK & REP' & INH').
      unfold GzOpenS.cpost in GPOST.
      pose proof GPOST as ((_ & _ & _ & _ & LRB' & _) & _).
      pose proof NL as (_ & _ & WF & _).
      assert (ALB : d_alloc_n d <= d_alloc_n d1 <= d_alloc_n d + n1 g').
      { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        pose proof (vw_alloc_n _ WF) as WA. pose proof (NB g') as NBa. clear - WA ROOM NTK NBa.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
      assert (ALN : 0 <= d_alloc_n d1 < 2^31) by (pose proof (vw_alloc_n _ WF); pose proof (NB g'); lia).
      assert (SPR : ac_lo F <= sp <= GzArmCallSU.gzarm_spU F) by lia.
      destruct (GzArmCallSUf.minv_of_gz_call_postU hp F d d1 st s1' m m' c LA LBL LBL' _ sp fc'
                  AOK SPR NL GPOST (fun a Ha => gzgets_sitePSU_kit2.gzs_err_xin d LBL p g m a REP Ha) ZX ALN SO')
        as (NL' & PRC & MAG & FRM'' & NDB'' & IDS'').
      assert (F2S' : GzReadPW2.rd_f2s g' d1).
      { pose proof SAME as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FD & _).
        unfold GzReadPW2.rd_f2s, GzReadPW2.rd_f2 in *. rewrite SY, SYS', FD.
        refine (conj F2 (conj SW _)).
        pose proof (GzRdErrno.error_ek ZHooksD.G0 g err msg (ZHooksS.gs0 d) g' gh' F2E E) as ER1.
        unfold GzRdErrno.erange in ER1. first [rewrite SE; exact ER1 | rewrite <- SE; exact ER1]. }
      assert (FIDS : gzgets_sitePSU_kit.fetch_ids d d1 g g').
      { split; [exact FRSH|]. split; [exact DRP|].
        intros b Hb. destruct (GzRunFacts.gz_kept_incl es (gz_blks g) b (RINC _ _ HR1 b Hb)) as [Hb'|Hb'];
          [left; exact Hb'| right].
        exact (GzLiftSeqP.gzl_granted_ge es (d_alloc_n d) (gz_blks g) [] EV0 T0 TB b Hb'). }
      apply (K g' d1 s1' m' LBL' fc' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F').
      4: { exact GPOST. }
      3: { exists (GzRunS.gz_kept (gz_blks g) es). exact HR1. }
      2: { exact FPR. }
      unfold gzgets_sitePSU_kit2.err_post.
      refine (conj NL' (conj PRC (conj MAG (conj FRM'' (conj NDB'' (conj IDS'' (conj LRB' (conj ZX (conj SO'
               (conj ALB (conj REP' (conj _ (conj F2S' (conj BK (conj LKP (conj LK (conj SHP
               (conj (conj HPRE' (conj MSG' (gzgets_sitePSU_kit2.gzs_rep_lowU _ _ _ _ REP'))) (conj SAME (conj CODE (conj FIDS GPOST))))))))))))))))))))).
      exact (gzgets_sitePSU_kit2.gzs_inh_app _ _ _ _ INH').
  Qed.

  Variables (F : actxSU) (c : vmc) (LA : list block) (p len : Z) (f sf : nat).
  Variables (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word).
  Variable TMAX : Z.
  Variable POST : (option (list Z) * gzst) * DS -> PState -> machine_state -> Prop.
  Variable AG : DS -> PState -> mem -> list block -> gzst -> Prop.
  Variable M0 : mem.
   
  Variable EA : gzst -> Prop.

  #[local] Abbreviation SPD := (ac_sp F - SU_DS_FRAME).
  #[local] Abbreviation SP := (ac_sp F - SU_DS_FRAME + -96).
  #[local] Notation LIZ := (gzgets_sitePSU_loop.LI0 hp F c LA p len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 AG M0 []).

  Hypothesis STMINV : gzgets_sitePSU_facts.state_minv_stmt hp.
  Hypothesis LOCK : gzgets_sitePSU_facts.locale_keep_stmt hp.
  Hypothesis SKWQ : skip_wq_stmt f.
  Hypothesis AOK : suactx_ok F.
  Hypothesis LEN : 1 <= len <= 32769.
  Hypothesis PR : 0 < p /\ p + 248 <= ATOP.
  Hypothesis FU : (GzReadM.GZ_RD_FUEL <= f)%nat.
  Hypothesis TMR : 0 <= TMAX /\ TMAX + 8 < 2^31.
  Hypothesis DKE : ac_lo F + GZSKIP_DEPTH_SU <= SP.
  Hypothesis DER : ac_lo F + GZERROR_STACK_SU <= SP.
   
  Hypothesis PTRU : GzHandleSU.gz_ptrU p.
  Hypothesis ERRA : (bv_unsigned (Z_to_bv 64 RATP) + (-164)) mod 4 = 0.
   
  Hypothesis AG_skip : forall acc g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept,
    gzgets_sitePSU_loop.LI0 hp F c LA p len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 AG M0 acc g d st m LBL fc ->
    gzgets_sitePSU_kit.skip_post hp F d st m c LA LBL SP p g f sf n rcv g' d' st' m' LBL' fc' ->
    GzReadRun.rrelW g (rcv, g') kept ->
    AG d' st' m' LBL' g'.
  Hypothesis AG_state : forall d st m m' LBL g g',
    AG d st m LBL g -> Frame.munch [(p, p + 248)] m m' -> Frame.wmono psegsUS m m' ->
    GzStateP.gzrep psegsUS drC irC m' (Lmap d LBL) p g' ->
    gz_blks g' = gz_blks g -> gz_self g' = gz_self g -> AG d st m' LBL g'.
  Hypothesis AG_err : forall g d st m LBL fc err msg n g' d' st' m' LBL' fc',
    gzgets_sitePSU_loop.LI0 hp F c LA p len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 AG M0 [] g d st m LBL fc ->
    gzgets_sitePSU_kit2.err_post hp F d st m c LA LBL SP p g err msg n g' d' st' m' LBL' fc' ->
    AG d' st' m' LBL' g'.
   
  Hypothesis EX_SOME : forall acc g d st m LBL fc (FR : bvmap 5 word) (y1 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y23 y24 y25 y26
                                                     y28 y29 y30 y31 x5 x6 x7 : word),
    gzgets_sitePSU_loop.LI0 hp F c LA p len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 AG M0 acc g d st m LBL fc ->
    Z.of_nat (length acc) <= len - 1 -> ((0 < length acc)%nat \/ len < 2) ->
    evt psegsUS (POST ((Some (acc ++ [0]), g), d) st)
      (MS (mkR y1 (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz SU_SC_IO) y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 (wz (SU_SC_IO + Z.of_nat (length acc))) y22 y23 y24 y25 y26 x27 y28 y29 y30 y31)
          FR (wz gzgets_sitePSU_walk.U_GG_1C8) fc None m (seg_rom psegsUS)).
  Hypothesis EX_NULL : forall g d st m LBL fc (FR : bvmap 5 word) (y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 x5 x6 x7 : word),
    LIZ g d st m LBL fc ->
    POST ((None, g), d) st
      (MS (mkR x1 (wz SPD) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz 0) y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) FR (ret_pc x1) fc None m (seg_rom psegsUS)).
   
  Hypothesis LOOPH : 2 <= len -> forall fuel,
    gzgets_sitePSU_loop.LOOPS hp F c LA p len f x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 TMAX POST AG M0 fuel.
   
  Hypothesis EA_ERR : forall g, EA g -> EA (gz_error_m g ZIface.Z_OK None None).
  Hypothesis EA_LAW : forall g, EA g -> (gz_how g <> COPY -> gz_eof g <> 0 -> gz_again g = 0 \/ gz_avail_in g = 0).
   
  Lemma state_apart : forall g d st m LBL fc, LIZ g d st m LBL fc ->
    p + 248 <= SP /\ (p + 248 <= SU_SC_IO \/ SU_SC_IO + 32769 <= p)
    /\ exists k, In k LBL /\ blk_addr k = p /\ 248 <= blk_size k.
  Proof using AG AOK F FU LA M0 PR TMAX TMR c f hp len p rc x1 x18 x19 x20 x21 x22 x23 x24 x25 x26 x8 x9.
    intros g d st m LBL fc HI.
    pose proof HI as (MI & _ & _ & _ & _ & _ & REP & _).
    pose proof MI as (_ & _ & _ & _ & _ & HP & _).
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & (k & Lk & Ak & Sk) & _).
    pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as Ik.
    assert (Ik' : In k (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Ik).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Ik') as (Q1 & _ & _ & Q4 & Q5).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc). pose proof PR.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME, SU_SC_IO in *.
    split; [lia|]. split; [lia|]. exists k. split; [exact Ik|]. split; [exact Ak | lia].
  Qed.

   
  Lemma li_store : forall g g' d st m m' LBL fc,
    LIZ g d st m LBL fc -> Frame.munch [(p, p + 248)] m m' -> Frame.wmono psegsUS m m' -> mem_inv psegsUS m' ->
    GzStateP.gzrep psegsUS drC irC m' (Lmap d LBL) p g' -> gz_blks g' = gz_blks g -> gz_self g' = gz_self g ->
    INVW g' -> (gz_how g' = COPY -> gz_avail_in g' = 0) -> gz_fd g' = gz_fd g -> gz_strm g' = gz_strm g ->
    gz_pos g' + gz_skip g' <= gz_pos g + gz_skip g ->
    gz_size g' = gz_size g -> gz_how g' = gz_how g -> gz_again g' = gz_again g -> LIZ g' d st m' LBL fc.
  Proof using AG AG_state AOK F FU LA LOCK M0 PR STMINV TMAX TMR c f hp len p rc x1 x18 x19 x20 x21 x22 x23 x24 x25 x26 x8 x9.
    intros g g' d st m m' LBL fc HI MU WM MI' REP' EB ES INV' CP' EF ESM EP ESZ EHW EAG.
    destruct (state_apart g d st m LBL fc HI) as (AP1 & AP2 & k & Ik & Ak & Sk).
    destruct HI as (MI & LBR & NDB & IDS & FRC & LOC & REP & INH & MR & INV & CP0 & LOW & SUM & F2S & IO & M0K & ACCB & FC & WQ0 & SZ0 & AGH).
    pose proof (STMINV F d st m m' c LA LBL _ k p AOK MI Ik Ak Sk MU WM MI') as MI2.
    pose proof MI2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SB2 & _).
    refine (conj MI2 (conj LBR (conj NDB (conj IDS (conj _ (conj _ (conj REP' (conj _ (conj _ (conj INV' (conj CP'
             (conj (gzgets_sitePSU_kit2.gzs_rep_lowU _ _ _ _ REP') (conj _ (conj _ (conj (io0 m' SB2) (conj _
             (conj ACCB (conj FC (conj _ (conj _ (AG_state d st m m' LBL g g' AGH MU WM REP' EB ES))))))))))))))))))))).
    - eapply rw_cells_transport; [exact FRC | exact MU | exact WM |]. rewrite frame12_size. cbn [disjoint_from]. split; [lia | exact I].
    - apply (LOCK F d st m m' c LA LBL _ p (p + 248) AOK MI LOC); [| exact MU | exact WM].
      right; left. exists k. split; [exact Ik|]. lia.
    - unfold GzStateP.gz_in_heap in *. rewrite EB. exact INH.
    - destruct INV' as [[RH _] _]. exact (proj1 RH).
    - cbn [length Z.of_nat] in *. lia.
    - unfold GzReadPW2.rd_f2s, GzReadPW2.rd_f2 in *. rewrite EF. exact F2S.
    - intros _ a Ha. rewrite <- (M0K eq_refl a Ha). apply MU.
      pose proof (@ATOP_hi rc). unfold SU_SC_IO in *. rewrite wa_unsigned by lia. cbn [outside]. split; [lia | exact I].
    - unfold WQ in *. rewrite ESM. exact WQ0.
    - intros HS. rewrite EHW, EAG. apply SZ0. rewrite <- ESZ. exact HS.
  Qed.

   
  Lemma li_skip : forall g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept,
    LIZ g d st m LBL fc -> gzgets_sitePSU_kit.skip_post hp F d st m c LA LBL SP p g f sf n rcv g' d' st' m' LBL' fc' ->
    GzReadRun.rrelI INVW g (rcv, g') kept -> gz_pos g' + gz_skip g' <= gz_pos g + gz_skip g -> WQ g' ->
    GzReadSzPf.SZ0 g' ->
    LIZ g' d' st' m' LBL' fc'.
  Proof using AG AG_skip AOK F FU LA M0 TMAX TMR c f sf hp len p rc x1 x18 x19 x20 x21 x22 x23 x24 x25 x26 x8 x9.
    intros g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept HI SKP RRI PSK WQ1 SZ1.
    pose proof HI as (MI & LBR & NDB & IDS & FRC & LOC & REP & INH & MR & INV & CP0 & LOW & SUM & F2S & IO & M0K & ACCB & FC & WQ0 & SZ0 & AGH).
    pose proof SKP as (NL' & PRC & MAG & FRM & NDB' & IDS' & LRB' & ZX & SO & ALB & REP' & RH' & WQ' & UI' & CP' & MSG' & WB'
                       & INH' & F2S' & MK & LK & EX & GP & FIDS).
    pose proof NL' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SB2 & _).
    destruct RRI as ((RHE & RDW) & P & S).
    assert (SPR : ac_lo F <= SP <= GzArmCallSU.gzarm_spU F).
    { pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold GzArmCallSU.gzarm_spU, ARM_STACK_SU, SU_DS_FRAME in *. lia. }
    pose proof (io_keep hp F d d' st st' m m' c LA LBL LBL' _ SP fc' g AOK MI INH SPR GP
                  (fun a Ha => or_introl (gzgets_sitePSU_kit.gzs_xin d LBL p g m a REP Ha))) as IOK.
    refine (conj NL' (conj LRB' (conj NDB' (conj IDS' (conj _ (conj _ (conj REP' (conj INH' (conj (proj1 RH')
             (conj (conj RHE RDW) (conj CP' (conj (gzgets_sitePSU_kit2.gzs_rep_lowU _ _ _ _ REP') (conj _ (conj F2S'
             (conj (io0 m' SB2) (conj _ (conj ACCB (conj FRM (conj WQ1 (conj SZ1 (AG_skip [] g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept HI SKP
                (conj (conj RHE (conj P S)) RDW)))))))))))))))))))))).
    - eapply (DrvAgree.rw_cells_magree psegsUS (fun a => SP <= a)); [exact MAG | exact FRC |].
      rewrite frame12_size. intros a Ha. lia.
    - apply (ExitKitUS.LOCALE_OK_magreeSU (pclientSU F (winArmSU F)) m m'); [exact PRC | | exact LOC].
      intros a Ha. apply (SpineGlueSU.exit_kit_outside_winSU F (winArmSU F) a). right; right. exact Ha.
    - cbn [length Z.of_nat] in *. lia.
    - intros _ a Ha. rewrite (IOK a Ha). exact (M0K eq_refl a Ha).
  Qed.

   
  Lemma li_err : forall g d st m LBL fc err msg n g' d' st' m' LBL' fc',
    LIZ g d st m LBL fc -> gzgets_sitePSU_kit2.err_post hp F d st m c LA LBL SP p g err msg n g' d' st' m' LBL' fc' ->
    GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      (Z_to_bv 64 SP) (Z_to_bv 64 RATP) (ac_lb F ++ LA) LBL (GzOpenS.gz_error_x (Lmap d LBL) p g) (ac_lo F) m st' d' m'
      LBL' fc' (ac_ab F) ->
    LIZ g' d' st' m' LBL' fc'.
  Proof using AG AG_err AOK F FU LA M0 TMAX TMR c f hp len p rc x1 x18 x19 x20 x21 x22 x23 x24 x25 x26 x8 x9.
    intros g d st m LBL fc err msg n g' d' st' m' LBL' fc' HI EP GP.
    pose proof HI as (MI & LBR & NDB & IDS & FRC & LOC & REP & INH & MR & INV & CP0 & LOW & SUM & F2S & IO & M0K & ACCB & FC & WQ0 & SZ0 & AGH).
    pose proof EP as (NL' & PRC & MAG & FRM & NDB' & IDS' & LRB' & ZX & SO & ALB & REP' & INH' & F2S' & BK & LKP & LK & SHP
                      & ((RH & WQr & UI & WB & CP) & MSG' & LOW') & SAME & CODE & _).
    pose proof NL' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SB2 & _).
    pose proof SAME as (MD & _ & _ & PS & SK & _ & _ & _ & _ & _ & _ & _ & _ & SM & _).
    assert (SPR : ac_lo F <= SP <= GzArmCallSU.gzarm_spU F).
    { pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold GzArmCallSU.gzarm_spU, ARM_STACK_SU, SU_DS_FRAME in *. lia. }
    pose proof (io_keep hp F d d' st st' m m' c LA LBL LBL' _ SP fc' g AOK MI INH SPR GP
                  (fun a Ha => or_introl (gzgets_sitePSU_kit2.gzs_err_xin d LBL p g m a REP Ha))) as IOK.
    refine (conj NL' (conj LRB' (conj NDB' (conj IDS' (conj _ (conj _ (conj REP' (conj INH' (conj _
             (conj (conj (conj RH MSG') (conj WB (conj WQr UI))) (conj CP (conj LOW' (conj _ (conj F2S'
             (conj (io0 m' SB2) (conj _ (conj ACCB (conj FRM (conj _ (conj _ (AG_err g d st m LBL fc err msg n g' d' st' m' LBL' fc' HI EP))))))))))))))))))))).
    - eapply (DrvAgree.rw_cells_magree psegsUS (fun a => SP <= a)); [exact MAG | exact FRC |].
      rewrite frame12_size. intros a Ha. lia.
    - apply (ExitKitUS.LOCALE_OK_magreeSU (pclientSU F (winArmSU F)) m m'); [exact PRC | | exact LOC].
      intros a Ha. apply (SpineGlueSU.exit_kit_outside_winSU F (winArmSU F) a). right; right. exact Ha.
    - rewrite MD. exact MR.
    - rewrite PS, SK. exact SUM.
    - intros _ a Ha. rewrite (IOK a Ha). exact (M0K eq_refl a Ha).
    - unfold WQ in *. rewrite SM. exact WQ0.
    - destruct SHP as [al ->]. unfold gz_error_m, gz_set_errmsg.
      destruct msg as [s|]; [destruct (err =? Z_MEM_ERROR); [|destruct al]|]; exact SZ0.
  Qed.

   
  Lemma li_rng : forall g d st m LBL fc, LIZ g d st m LBL fc ->
    0 <= gz_have g < 2^31 /\ 0 <= gz_skip g < 2^63 /\ -2^31 <= gz_eof g < 2^31 /\ 0 <= gz_avail_in g < 2^32
    /\ -2^31 <= gz_how g < 2^31 /\ -2^31 <= gz_err g < 2^31 /\ -2^31 <= gz_again g < 2^31 /\ -2^63 <= gz_pos g < 2^63
    /\ 0 < p /\ p + 248 < 2^64.
  Proof using AG F FU LA M0 PR TMAX TMR c f hp len p rc x1 x18 x19 x20 x21 x22 x23 x24 x25 x26 x8 x9.
    intros g d st m LBL fc HI.
    pose proof HI as (_ & _ & _ & _ & _ & _ & REP & _ & _ & [[RH _] _] & _).
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & _ & _ & _ & _ & _ & _ & RG & _).
    destruct RG as (RHv & RPs & RMd & RFd & RSz & RWn & RDi & RJk & RHw & RAg & RSt & REf & RPa & RLv & RSg & RRs & RFn & RSk
                    & REr & RAi & RAo & _).
    destruct RH as (_ & _ & _ & H4 & H5 & _ & _ & H8 & _ & _ & _ & _ & _ & _ & H15 & _).
    pose proof (@ATOP_hi rc). pose proof PR.
    unfold gz_u32, gz_s32, gz_s64 in *.
    assert (gz_have g < 2^31) by (destruct (Z.eq_dec (gz_have g) 0); [lia | destruct (H5 ltac:(lia)); lia]).
    repeat split; lia.
  Qed.

   
  Lemma gzs_tail : forall g d st m LBL fc (FR : bvmap 5 word)
      (y1 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y22 y24 y25 y26 y28 y29 y30 y31 : word),
    LIZ g d st m LBL fc -> d_alloc_n d + psiL g + 1 <= TMAX ->
    (len - 1 <> 0 -> implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (LTm len f g) d) st POST
       (MS (mkR y1 (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz SU_SC_IO) (wz len) y10 y11 y12 y13 y14 y15 y16 y17
                (wz p) y19 y20 (wz SU_SC_IO) y22 (wz (len - 1)) y24 y25 y26 x27 y28 y29 y30 y31)
           FR (wz gzgets_sitePSU_walk.U_GG_C4) fc None m (seg_rom psegsUS)))
    /\ (len - 1 = 0 -> implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (LTm len f g) d) st POST
       (MS (mkR y1 (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz SU_SC_IO) (wz len) y10 y11 y12 y13 y14 y15 y16 y17
                (wz p) y19 y20 (wz SU_SC_IO) y22 (wz (len - 1)) y24 y25 y26 x27 y28 y29 y30 y31)
           FR (wz gzgets_sitePSU_walk.U_GG_1C8) fc None m (seg_rom psegsUS))).
  Proof using AG EX_SOME F FU LA LEN LOOPH M0 POST PR TMAX TMR c f hp len p rc x1 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x8 x9.
    intros g d st m LBL fc FR y1 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y22 y24 y25 y26 y28 y29 y30 y31 HI BUD.
    pose proof (li_rng g d st m LBL fc HI) as (RHv & _ & _ & _ & _ & _ & _ & _ & P0 & P1).
    split; intros EZ.
    - pose proof HI as (_ & _ & _ & _ & _ & _ & REP & _).
      destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & Lp1 & Lp2 & Lp3 & Lp4 & _).
      apply im_walk.
      eapply (gzgets_sitePSU_walk.gzw8_c4 _ p m FR fc g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
        [exact P0 | exact P1 | exact Hc | exact Lp1 | exact Lp2 | exact Lp3 | exact Lp4 | exact RHv |].
      apply evt_done.
      apply (gzgets_sitePSU_loop.zliftS_congr _ (gzgets_sitePSU_loop.LM f len (Z.to_nat (len - 1)) (len - 1) [] g)).
      { unfold LTm, gzgets_sitePSU_loop.LM. replace (len - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact EZ).
        reflexivity. }
      exact (LOOPH ltac:(lia) (Z.to_nat (len - 1)) (len - 1) [] g d st m LBL fc FR y1 y10 y11 y12 y13 y14 y15 y16 y17 y20 (wz SU_SC_IO) y22 y26
               y28 y29 y30 y31 x5 x6 x7 (conj HI BUD) ltac:(lia) ltac:(cbn [length Z.of_nat]; lia) ltac:(lia)).
    - apply (gzgets_sitePSU_loop.zliftS_congr _ (fun _ => ZIface.sret (Some ([] ++ [0]), g))).
      { unfold LTm, gzgets_sitePSU_loop.gtail. replace (len - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; exact EZ).
        unfold ZIface.sbind, ZIface.sret. cbn [Prog.mbind fst snd length Nat.eqb andb].
        replace (1 <? len) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 (Some ([] ++ [0]), g) d st _ _)).
      unfold retD. apply Monad.implM_ret.
      exact (EX_SOME [] g d st m LBL fc FR y1 (wz len) y10 y11 y12 y13 y14 y15 y16 y17 (wz p) y19 y20 y22 (wz (len - 1))
               y24 y25 y26 y28 y29 y30 y31 x5 x6 x7 HI ltac:(cbn [length Z.of_nat]; lia) ltac:(right; lia)).
  Qed.

   
  Lemma gzs_tailB8 : forall g d st m LBL fc (FR : bvmap 5 word)
      (y1 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y28 y29 y30 y31 : word),
    LIZ g d st m LBL fc -> d_alloc_n d + psiL g + 1 <= TMAX ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (LTm len f g) d) st POST
      (MS (mkR y1 (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz SU_SC_IO) (wz len) y10 y11 y12 y13 y14 y15 y16 y17
               (wz p) y19 y20 y21 y22 y23 y24 y25 y26 x27 y28 y29 y30 y31)
          FR (wz gzgets_sitePSU_walk.U_GG_B8) fc None m (seg_rom psegsUS)).
  Proof using AG EX_SOME F FU LA LEN LOOPH M0 POST PR TMAX TMR c f hp len p rc x1 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x8 x9.
    intros g d st m LBL fc FR y1 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y28 y29 y30 y31 HI BUD.
    apply im_walk.
    eapply (gzgets_sitePSU_walk.gzw7 _ len m FR fc); [lia | intros EZ | intros EZ]; apply evt_done.
    - exact (proj1 (gzs_tail g d st m LBL fc FR y1 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y22 y24 y25 y26
                     y28 y29 y30 y31 HI BUD) EZ).
    - exact (proj2 (gzs_tail g d st m LBL fc FR y1 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y22 y24 y25 y26
                     y28 y29 y30 y31 HI BUD) EZ).
  Qed.

  

  Lemma gzs_A0 : forall g d st m LBL fc (FR : bvmap 5 word)
      (y1 x5 x6 x7 a0 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y28 y29 y30 y31 : word),
    LIZ g d st m LBL fc -> d_alloc_n d + 8 <= TMAX -> EA g -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
    gz_pos g + gz_skip g <= 2^62 ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K1m len f sf g) d) st POST
      (MS (mkR y1 (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz SU_SC_IO) (wz len) a0 y11 y12 y13 y14 y15 y16 y17
               (wz p) y19 y20 y21 y22 y23 y24 y25 y26 x27 y28 y29 y30 y31)
          FR (wz gzgets_sitePSU_walk.U_GG_A0) fc None m (seg_rom psegsUS)).
  Proof using GZK GZKD AOK LEN PR FU TMR DKE PTRU ERRA SKWQ AG_skip EX_SOME EX_NULL LOOPH EA_LAW.
    intros g d st m LBL fc FR y1 x5 x6 x7 a0 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y28 y29 y30 y31
      HI BUD HEA HSF PSB.
    pose proof (li_rng g d st m LBL fc HI) as (RHv & RSk & _ & _ & _ & _ & _ & RPs & P0 & P1).
    pose proof HI as (MI & LBR & NDB & IDS & FRC & LOC & REP & INH & MR & INV & CP0 & LOW & SUM & F2S & IO & M0K & ACCB & FC & WQ0 & SZ0 & AGH).
    pose proof INV as [[RH MO] [WB [WQ UI]]].
    pose proof MI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    pose proof REP as REP0.
    destruct REP0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & _ & Hc & Lp1 & Lp2 & Lp3 & Lp4 & _).
    pose proof (GzReadSkipWS.psiL_range g) as PRg.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPR : 2^40 <= SPD < 2^47) by (unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *; lia).
    assert (SP16 : SP mod 16 = 0) by (unfold SU_DS_FRAME; lia).
    assert (SPH : SP <= GzArmCallSU.gzarm_spU F) by (unfold GzArmCallSU.gzarm_spU; lia).
    apply im_walk.
    destruct (Z.eq_dec (gz_skip g) 0) as [S0|S0].
    -  
      eapply (gzgets_sitePSU_walk.gzw4_none _ p m FR fc g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
        [exact MEMI | exact P0 | exact P1 | exact Hc | exact Lp1 | exact Lp2 | exact Lp3 | exact Lp4 | exact S0 |].
      intros a0'. apply evt_done.
      apply (gzgets_sitePSU_loop.zliftS_congr _ (LTm len f g)).
      { unfold K1m, RESTm. rewrite S0. reflexivity. }
      eapply gzs_tailB8; [exact HI | clear - BUD PRg; lia].
    -  
      eapply (gzgets_sitePSU_walk.gzw4_call _ p m FR fc g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
        [exact MEMI | exact P0 | exact P1 | exact Hc | exact Lp1 | exact Lp2 | exact Lp3 | exact Lp4 | lia |].
      apply evt_done.
      apply (gzgets_sitePSU_loop.zliftS_congr _
               (fun hk => ZIface.sbind (gzgets_sitePSU_kit.skip_m f sf g hk) (fun a => RESTm len f a hk))).
      { unfold K1m, skl, gzgets_sitePSU_kit.skip_m, GzReadM.gz_skip_m.
        replace (negb (gz_skip g =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact S0).
        reflexivity. }
      destruct INV as [RHE RDW].
       
      assert (RUNd : GzRunFacts.gz_runLd (fun a => Z.max 0 (GzReadLoopDS.nsk psiL g a)) (psiL g + 1) ZHooksD.G0
                       (gzgets_sitePSU_kit.skip_m f sf g) (gz_blks g) (GzReadRun.rrelI INVW g)).
      { eapply GzRunFacts.gz_runLd_weaken; [| apply Z.le_refl | intros a k Hk; exact Hk
                                            | exact (gzgets_sitePSU_closePf.gz_skip_runWd_f g sf f RHE RDW)].
        intros a. lia. }
      unfold gzgets_sitePSU_walk.U_GG_SKIP.
      eapply (gzgets_sitePSU_kit.gzs_skip_call hp GZSKIP_DEPTH_SU GZK GZKD F d st m c LA LBL SP p g f sf (RESTm len f)
                (fun a => Z.max 0 (GzReadLoopDS.nsk psiL g a)) 15 (psiL g + 1) (GzReadRun.rrelI INVW g) 7 7
                (fun a => gz_blks (snd a)) (fun _ _ _ => True) POST
                (wz gzgets_sitePSU_walk.U_GG_B0) (wz (ac_gp F)) x5 x6 x7 (wz SU_SC_IO) (wz len) y11 y12 y13 y14 y15 y16 y17
                (wz p) y19 y20 y21 y22 y23 y24 y25 y26 x27 y28 y29 y30 y31 FR fc AOK MI LBR NDB IDS).
      all: try assumption.
      all: try (lazymatch goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end).
      1-4: try (lazymatch goal with |- ?G => gzk_ar_goal G end; gzk_arith;
                unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME, GzArmCallSU.gzarm_spU, GzReadSUW.GZSKIP_TICKS_WU in *; lia).
      all: try (lazymatch goal with |- ?G => gzk_ar_goal G end; gzk_arith;
                unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME, GzArmCallSU.gzarm_spU, GzReadSUW.GZSKIP_TICKS_WU in *; lia).
      + intros a. pose proof (GzReadSkipWS.psiL_range (snd a)) as PRa. pose proof (GzReadLoopDS.eofc_range (snd a)) as ECa.
        unfold GzReadLoopDS.nsk. destruct (fst a =? -1); lia.
      +  
        pose proof (GzRdPreProofs.pp_have_le g RH) as HL.
        split; [exact RH|]. split; [exact WQ|]. split; [exact UI|]. split; [exact MO|]. split; [exact WB|].
        split; [lia|]. split; [exact CP0|]. split; [exact (EA_LAW g HEA)|]. split; [exact LOW|].
        split; [| exact SZ0]. unfold GzBoundS.gz_sum, GzBoundS.GZ_BND, GzBoundS.GZ_STEP in *.
        cbn [length Z.of_nat] in SUM. lia.
      + intros a kept (_ & PK & _) b Hb. first [exact (Permutation_in _ PK Hb) | exact (Permutation_in _ (Permutation_sym PK) Hb)].
      + intros a kept (HI1 & _ & _). exact (run_REST len f a ltac:(lia) HI1).
      + intros a. apply lfr_REST.
      +  
        intros rcv g' d' st' m' LBL' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' SKP (kept & RRI).
        pose proof SKP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ALB & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (gh1 & E1) & _).
        pose proof (skip_rc f sf g (ZHooksS.gs0 d) (rcv, g') gh1 E1) as RC. cbn [fst] in RC.
         
        assert (FJ : GzReadFuelSPf.fj g (ZHooksS.gs0 d))
          by exact (GzReadFuelSPf.fj_intro g (ZHooksS.gs0 d) RHE RDW (proj1 (proj2 F2S)) CP0 (proj1 F2S)).
        pose proof (GzRdPreProofs.ps_skip_loop (gz_pos g + gz_skip g) sf f g (ZHooksS.gs0 d) (rcv, g') gh1 PSB FJ FU
                      ltac:(unfold GzRdPreProofs.PT, GzBoundS.gz_lowU in *; lia) E1) as PT1.
        unfold GzRdPreProofs.PT in PT1. cbn [snd] in PT1.
        pose proof (SKWQ sf g (ZHooksS.gs0 d) rcv g' gh1 E1 WQ0) as WQ1.
        pose proof (GzReadSzPf.skip_sz ZHooksD.G0 f sf f g SZ0 (GzReadSzPf.rhinv_want g RH) _ _ _ E1) as SZ1.
        pose proof (li_skip g d st m LBL fc _ rcv g' d' st' m' LBL' fc' kept HI SKP RRI ltac:(lia) WQ1 (proj1 SZ1)) as LI1.
        pose proof LI1 as (MI1 & _ & _ & _ & FRC1 & _).
        pose proof MI1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI1 & _).
        rewrite rpc_B0. apply im_walk.
        eapply (gzgets_sitePSU_walk.gzw4_ret _ SPD rcv m' F' fc' x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26);
          [exact SPR | exact MEMI1 | exact FRC1 | lia | |].
        *  
          intros ERC a1x. apply evt_done. subst rcv.
          apply (gzgets_sitePSU_loop.zliftS_congr _ (fun _ => ZIface.sret (@None (list Z), g'))).
          { unfold RESTm. reflexivity. }
          apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 (@None (list Z), g') d' st' _ _)).
          unfold retD. apply Monad.implM_ret. apply evt_done.
          exact (EX_NULL g' d' st' m' LBL' fc' F' _ _ _ _ _ _ _ _ _ _ _ _ _ _ LI1).
        *  
          intros NRC a1x. apply evt_done.
          assert (RC0 : rcv = 0) by lia. subst rcv.
          apply (gzgets_sitePSU_loop.zliftS_congr _ (LTm len f g')).
          { unfold RESTm. reflexivity. }
          pose proof (GzReadSkipWS.psiL_range g') as PRg'. pose proof (GzReadLoopDS.eofc_range g') as EC.
          cbv beta in ALB. unfold GzReadLoopDS.nsk in ALB. cbn [fst snd Z.eqb] in ALB.
          eapply gzs_tailB8; [exact LI1 | clear - ALB BUD PRg PRg' EC; lia].
  Qed.

   
  Lemma gzs_prefix : forall g d st m LBL fc (FR : bvmap 5 word)
      (y1 x5 x6 x7 a0 a1 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y28 y29 y30 y31 : word),
    LIZ g d st m LBL fc -> d_alloc_n d + 8 <= TMAX -> EA g -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
    gz_pos g + gz_skip g <= 2^62 ->
    (gz_err g = 0 \/ gz_err g = -5 \/ gz_again g <> 0 \/ gz_have g <> 0) ->
    implM psegsUS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk => GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h)
                      (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f)
                      hk sf f len g) d) st POST
      (MS (mkR y1 (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz SU_SC_IO) (wz len) a0 a1 y12 y13 y14 y15 y16 y17
               (wz p) y19 y20 y21 y22 y23 y24 y25 y26 x27 y28 y29 y30 y31)
          FR (wz gzgets_sitePSU_walk.U_GG_88) fc None m (seg_rom psegsUS)).
  Proof using GZK GZKD GZE GZED AOK LEN PR FU TMR DKE DER PTRU ERRA SKWQ AG_skip AG_err
    EX_SOME EX_NULL LOOPH EA_ERR EA_LAW.
    intros g d st m LBL fc FR y1 x5 x6 x7 a0 a1 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y28 y29 y30 y31
      HI BUD HEA HSF PSB GO.
    pose proof (li_rng g d st m LBL fc HI) as (_ & _ & _ & _ & _ & _ & RAg & _ & P0 & P1).
    pose proof HI as (MI & LBR & NDB & IDS & FRC & LOC & REP & INH & MR & INV & CP0 & LOW & SUM & F2S & IO & M0K & ACCB & FC & WQ0 & SZ0 & AGH).
    pose proof INV as [[RH MO] [WB [WQ UI]]].
    pose proof MI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    pose proof REP as REP0.
    destruct REP0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & _ & Hc & Lp1 & Lp2 & Lp3 & Lp4 & _).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SP16 : SP mod 16 = 0) by (unfold SU_DS_FRAME; lia).
    assert (SPH : SP <= GzArmCallSU.gzarm_spU F) by (unfold GzArmCallSU.gzarm_spU; lia).
     
    assert (GB : negb (gz_err g =? ZIface.Z_OK) && negb (gz_err g =? ZIface.Z_BUF_ERROR) && (gz_again g =? 0) && (gz_have g =? 0)
                 = false).
    { destruct GO as [E|[E|[E|E]]].
      - rewrite E. reflexivity.
      - rewrite E. cbn [negb andb]. rewrite andb_false_r. reflexivity.
      - replace (gz_again g =? 0) with false by (symmetry; apply Z.eqb_neq; exact E). rewrite !andb_false_r. reflexivity.
      - replace (gz_have g =? 0) with false by (symmetry; apply Z.eqb_neq; exact E). rewrite andb_false_r. reflexivity. }
    assert (GM : forall hk gh, GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h)
                      (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk sf f len g gh
                 = ZIface.sbind (if negb (gz_again g =? 0) then GzErrorS.gz_error_h hk g ZIface.Z_OK None else ZIface.sret g)
                     (fun g1 => K1m len f sf g1 hk) gh).
    { intros hk gh. unfold GzGetsM.gzgets_m.
      replace (len <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
      replace (gz_mode g =? GZ_READ) with true by (rewrite MR; symmetry; apply Z.eqb_refl).
      cbn [negb]. rewrite GB. reflexivity. }
    apply im_walk.
    destruct (Z.eq_dec (gz_again g) 0) as [A0|A0].
    -  
      eapply (gzgets_sitePSU_walk.gzw3_none _ p m FR fc g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
        [exact MEMI | exact P0 | exact P1 | exact Hc | exact Lp1 | exact Lp2 | exact Lp3 | exact Lp4 | exact A0 |].
      intros a0'. apply evt_done.
      apply (gzgets_sitePSU_loop.zliftS_congr _ (K1m len f sf g)).
      { rewrite GM. rewrite A0. reflexivity. }
      eapply gzs_A0; [exact HI | exact BUD | exact HEA | exact HSF | exact PSB].
    -  
      eapply (gzgets_sitePSU_walk.gzw3_err _ p m FR fc g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
        [exact MEMI | exact P0 | exact P1 | exact Hc | exact Lp1 | exact Lp2 | exact Lp3 | exact Lp4 | exact RAg | exact A0 |].
      apply evt_done.
      apply (gzgets_sitePSU_loop.zliftS_congr _
               (fun hk => ZIface.sbind (gzgets_sitePSU_kit2.err_m g ZIface.Z_OK None hk) (fun a => K1m len f sf a hk))).
      { rewrite GM. replace (negb (gz_again g =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact A0).
        reflexivity. }
      pose proof (GzErrorRun.gz_error_none_runL ZHooksD.G0 g ZIface.Z_OK (gz_blks g) MO (Permutation_refl _)) as RUNE.
      unfold gzgets_sitePSU_walk.U_GG_ERR.
      eapply (gzs_error_callG F d st m c LA LBL SP p g ZIface.Z_OK None (K1m len f sf) (fun _ => 0) 1 0 _ 20 20
                (fun a => gz_blks a) (fun _ => TT) POST);
        [exact AOK | exact MI | exact LBR | exact NDB | exact IDS | first [solve [clear - BUD TMR; lia] | lia]
        | first [solve [clear; unfold GzOpenS.GZERROR_TICKS; lia] | (unfold GzOpenS.GZERROR_TICKS; lia)]
        | first [solve [intros; clear; cbv beta; lia] | (intros; lia)]
        | exact DER | exact SPH | exact SP16 | vm_compute; reflexivity | exact FC | exact LOC | first [solve [clear - PR; pose proof (@ATOP_hi rc); lia] | lia] | exact PTRU | vm_compute; reflexivity
        | left; reflexivity | vm_compute; reflexivity | exact REP | exact INH
        | exact (conj RH (conj WQ (conj UI (conj WB CP0)))) | exact F2S
        | exact (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ RUNE) | | | | ].
      + intros a kept (P & _) b Hb. exact (Permutation_in _ P Hb).
      + intros a kept (_ & ->).
        exact (run_K1 len f sf _ ltac:(lia) (GzReadReadWS.rdl_INVW_error g ZIface.Z_OK None None INV ltac:(left; reflexivity))).
      + intros a. apply lfr_K1.
      + intros g' d' st' m' LBL' fc' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' EP _ (kept & _ & Eg') GP.
        pose proof (li_err g d st m LBL fc _ _ _ g' d' st' m' LBL' fc' HI EP GP) as LI1.
        pose proof EP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ALB & _). cbv beta in ALB.
        assert (PSB' : gz_pos g' + gz_skip g' <= 2^62).
        { pose proof EP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SAME & _).
          pose proof SAME as (_ & _ & _ & PS & SK & _). clear - PS SK PSB. lia. }
        subst g'. rewrite rpc_A0.
        apply (gzs_A0 _ d' st' m' LBL' fc' F' _ t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' _ y20 y21 y22 y23 y24 y25 y26
                 t3' t4' t5' t6' LI1); [clear - ALB BUD; lia | exact (EA_ERR g HEA) | exact HSF | exact PSB'].
  Qed.
End Prefix.
