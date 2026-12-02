(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Prog.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_lib PA_model PA_minv A26_sim A26_model H_u16 H_bounded.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift LibInvD ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzRunFacts ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitP ZliftSRefileP SysCellsP GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_kit GzqStmtSU GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzqLeafPfU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadArmS GzRdRun39.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS StrError GzReadM GzReadFuel GzReadRun GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS SysState GzCloseRunS GzReadRunW2 SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS GzReadRunW2Pf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzReadSUW GzReadNrSUK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU GzArmCallSUf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzInHeapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_u16_SU U_u16_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRocDSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU hput_siteSU keep_capSU SchedRepSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require keep_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Arm39Facts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzEAKeepLoad GzReadSzPf.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdStepPf GzBytesS GzBytesLC.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A40_bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A39_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A39_note.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A39.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU note_siteGSU dsl_flag_spec_r2 report_siteGPSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzArmRdF2 GzRdErrno GzReadRunLen GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdDinvS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require WriteKitP GzReadP GzReadPW2 GzReadRunLenC ZliftSExitErrnoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallBufSU GzRefileMachBufSU HStoreKitSU GzPutArmSitesU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From stdpp Require base.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).



Lemma gzread_rdWB39U : forall (g : GzStateS.gzst) (len : Z) (gh : ZHooksS.zgS) (r : Z) (bytes : list Z) (g' : GzStateS.gzst)
    (gh' : ZHooksS.zgS),
  GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> 0 <= len <= GzReadM.GZ_RD_LEN_MAX -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) (ZHooksS.hooksS ZHooksD.G0)
    GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g gh = Prog.MRet ((r, bytes, g'), gh') ->
  GzReadRun.gz_rdWB g'.
Proof.
  intros g len gh r bytes g' gh' RH RW LR SW RUN.
  assert (L32 : 0 <= len < 4294967296) by (unfold GzReadM.GZ_RD_LEN_MAX in LR; lia).
  destruct (GzReadRunW2Pf.gzread_runW2C g GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) len L32 RH RW gh SW)
    as (a & gh2 & es & RA & _ & _ & _ & _ & _ & _ & _ & _ & _ & RL).
  pose proof (eq_trans (eq_sym RA) RUN) as E.
  injection E as EA _. subst a.
  destruct RL as (_ & WB & _). exact WB.
Qed.

 
Definition gz_rstep39U (g g1 : GzStateS.gzst) : Prop :=
  GzBoundS.gz_lowU g1 /\ GzBoundS.gz_sum g1 <= GzBoundS.gz_sum g + GzBoundS.GZ_STEP.

 
Lemma gzread_rstep39U : forall (g : GzStateS.gzst) (len : Z) (gh : ZHooksS.zgS) (r : Z) (bytes : list Z) (g' : GzStateS.gzst)
    (gh' : ZHooksS.zgS),
  GzReadM.gz_rhinv g -> GzReadRun.gz_msgok g -> GzReadRun.gz_rdW g ->
  (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0) -> GzBoundS.gz_bndU g ->
  SysState.sys_wf (ZHooksS.gs_sys gh) ->
  (SysState.desc_of (ZHooksS.gs_sys gh) (GzStateS.gz_fd g) <> None ->
     SysState.s_size (ZHooksS.gs_sys gh) <= GzReadM.GZ_RD_FILE_MAX) ->
  0 <= len <= GzReadM.GZ_RD_LEN_MAX ->
  GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) (ZHooksS.hooksS ZHooksD.G0)
    GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g gh = Prog.MRet ((r, bytes, g'), gh') ->
  gz_rstep39U g g'.
Proof.
  intros g len gh r bytes g' gh' RH MS RW CP BN SW FS LN E.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRdStepPf.gzread_rstep g gh len GzReadM.GZ_RD_FUEL
           (GzRdSFuel.GZ_RD_SFUEL g) (r, bytes, g') gh' (conj (conj RH MS) (conj RW (conj CP (conj BN (conj SW FS)))))
           (le_n _) (le_n _) LN E).
Qed.

Lemma mf_sd_pc39 : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.
Lemma vm_wf_sd_pc39 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma dinv_sd_pc39 : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x DI R. destruct DI as [W L A H0 B I]. constructor.
  - apply vm_wf_sd_pc39; [exact W| exact R].
  - destruct d; exact L.
  - destruct d; exact A.
  - destruct d; exact H0.
  - destruct d; exact B.
  - destruct d; exact I.
Qed.
 
Lemma ztinv_t39U : forall (d : DS) s e, ZtInvU.ztinv d -> - 2^31 <= e < 2^31 ->
  ZtInvU.ztinv (sd_t d (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s) e)).
Proof.
  intros d s e H R. destruct d. destruct d_t.
  first [ (destruct H as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & _);
           exact (conj Z1 (conj Z2 (conj Z3 (conj Z4 (conj Z5 (conj Z6 (conj Z7 (conj Z8 (conj Z9 (conj Z10 (conj Z11
                    (conj Z12 R)))))))))))))
        | exact H ].
Qed.

 
Lemma runU_set39 : forall (hs : list (handle DslZlibS.zobj)) (slot : N) (he : handle DslZlibS.zobj) (s : Z),
  (forall i g, (i < 16)%N -> h_p (nthN i hs h_empty) = Some (DslZlibS.ZO_gz g) -> GzBoundS.gz_runU s g) ->
  (forall g, h_p he = Some (DslZlibS.ZO_gz g) -> GzBoundS.gz_runU s g) ->
  forall i g, (i < 16)%N -> h_p (nthN i (set_nthN slot hs he) h_empty) = Some (DslZlibS.ZO_gz g) -> GzBoundS.gz_runU s g.
Proof.
  intros hs slot he s H Hhe i g Hi Hg.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.nthN_set_nthN_cases hs slot i he h_empty) as [E|E];
    rewrite E in Hg; [exact (Hhe g Hg)| exact (H i g Hi Hg)].
Qed.



Lemma prelro_sc_io39U : forall len, 0 <= len <= 32769 ->
  forall m1 m2 : mem, prelro_cells0 m1 -> (forall x : word, ~ GzReadP.in_buf S39_SCIO len (bv_unsigned x) -> m2 x = m1 x) ->
  prelro_cells0 m2.
Proof.
  intros len HL m1 m2 P1 E a Ha. rewrite E; [exact (P1 a Ha)|].
  assert (U : bv_unsigned (wz a) = a).
  { try unfold wz. apply unsigned_lit. unfold PRELRO_LO, PRELRO_HI in Ha. lia. }
  rewrite U. unfold GzReadP.in_buf, PRELRO_LO, PRELRO_HI, S39_SCIO in *. lia.
Qed.

 
Lemma implMD_ret_bind39U : forall {A B} (a : A) (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsUS (k a d) st Q ms -> implM psegsUS (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.
Lemma implMD_bind_assoc39U : forall {A B C} (m0 : MD PState bptr DslZlibS.zt DslZlibS.zobj A)
    (g : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (f : B -> MD PState bptr DslZlibS.zt DslZlibS.zobj C) (d : DS) st Q ms,
  implM psegsUS (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegsUS (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply MonadX.implM_bind_assoc. exact H. Qed.

 
Lemma dinv_zexit39U : forall (d d' : DS), dinv d -> ZliftSExitP.zexit_shape d d' ->
  ids_ok (d_blocks d') (d_alloc_n d') -> 0 <= d_alloc_n d' < 2^31 -> dinv d'.
Proof.
  intros d d' [W L A H0 B I] H IDS AN. unfold ZliftSExitP.zexit_shape in H. rewrite H.
  constructor; cbn; try assumption.
  destruct W; constructor; cbn; assumption.
Qed.

 
Lemma zliftS_ext39U : forall {A} (garb : Z -> Z -> Z) (m1 m2 : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (d : DS),
  m1 (ZHooksS.hooksS garb) (ZHooksS.gs0 d) = m2 (ZHooksS.hooksS garb) (ZHooksS.gs0 d) ->
  @ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m1 d = @ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m2 d.
Proof.
  intros A garb m1 m2 d E. unfold ZHooksS.zliftS.
  match goal with |- bindD _ ?K1 d = bindD _ ?K2 d => change (K1 d d = K2 d d) end.
  cbv beta. rewrite E. reflexivity.
Qed.

 
Lemma zliftS_exit_nolog39U : forall (segs : list Segment) {A} (garb : Z -> Z -> Z)
    (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (d0 : DS) (a : A) (g : ZHooksS.zgS) (s0 : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  m (ZHooksS.hooksS garb) (ZHooksS.gs0 d0) = Prog.MRet (a, g) -> ZHooksS.gs_log g = [] ->
  implM segs (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m d0) s0 Q ms ->
  implM segs (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m d0) s0
    (fun r s' ms' => Q r s' ms' /\ d_blocks (snd r) = d_blocks d0) ms.
Proof.
  intros segs A garb m d0 a g s0 Q ms E L H.
  pose proof (ZliftSExitP.implMD_tallP segs _ (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m) d0 s0 _ Q ms H
                (ZliftSExitP.zliftS_exit A garb m d0 a g s0 E)) as H2.
  eapply implM_mono; [exact H2|]. intros [a' d'] s' ms' [HQ (_ & (ps & _ & Ed) & _)]. cbn [fst snd] in *.
  split; [exact HQ|]. rewrite Ed, L. reflexivity.
Qed.

Lemma cells_size_map_C8_39 : forall (l : list word), Z.of_nat (cells_size (map C8 l)) = 8 * Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map cells_size length]. rewrite Nat2Z.inj_add, IH. cbn [csize]. lia.
Qed.

 
Lemma locals_C4_39 : forall segs (m : word -> option byte) A (bs : list byte), rw_cells segs m A [CB 248 bs] ->
  exists x y w, length x = 128%nat /\ length y = 116%nat /\ rw_cells segs m A [CB 128 x; C4 w; CB 116 y].
Proof.
  intros segs m A bs H.
  pose proof (proj1 (proj1 H)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as [LB _].
  pose proof (Step.rw_cells_cb_split segs m A [CB 248 bs] _ 128 4 H eq_refl eq_refl) as H2. cbn in H2.
  assert (L4 : length (firstn 4 (skipn 128 bs)) = 4%nat) by (rewrite length_firstn, length_skipn; lia).
  destruct (firstn 4 (skipn 128 bs)) as [|b0 [|b1 [|b2 [|b3 [|b4 r]]]]] eqn:EB; cbn in L4; try discriminate L4.
  destruct (RDriver_kit.le4_of_bytes b0 b1 b2 b3) as [w Hw4].
  exists (firstn 128 bs), (skipn 132 bs), w.
  split; [rewrite length_firstn; lia|]. split; [rewrite length_skipn; lia|].
  destruct H2 as [[Wf Hb] Hw]. split; [split|].
  - cbn in Wf |- *. tauto.
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite Hw4. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

Lemma locals_merge39 : forall segs (m : word -> option byte) A x y w, length x = 128%nat -> length y = 116%nat ->
  rw_cells segs m A [CB 128 x; C4 w; CB 116 y] -> rw_cells segs m A [CB 248 (x ++ le4 w ++ y)].
Proof.
  intros segs m A x y w Lx Ly [[Wf Hb] Hw]. split; [split|].
  - cbn [cells_wf cell_wf]. split; [rewrite !length_app, Mem.length_le4, Lx, Ly; reflexivity| exact I].
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite !app_nil_r in *. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

 
Lemma gzrep_gzerror_cells39 : forall segs gz_defrep gz_infrep (m : word -> option byte) L p g,
  GzStateP.gzrep segs gz_defrep gz_infrep m L p g -> 0 < p ->
  exists msg, GzqLeaf.gzerror_cells segs m p (GzStateS.gz_mode g) (GzStateS.gz_err g) msg.
Proof.
  intros segs gz_defrep gz_infrep m L p g HR P0.
  pose proof (GzqRepCellsP.gzrep_bounds segs gz_defrep gz_infrep m L p g HR) as (B0 & B1 & Hr).
  destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                  Hs & Hc & L1 & L2 & L3 & L4 & _).
  unfold GzStateS.gz_ranges in Hr. exists (bv_unsigned (Z_to_bv 64 ma)).
  unfold GzqLeaf.gzerror_cells.
  split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|].
  split; [pose proof (bv_unsigned_in_range 64 (Z_to_bv 64 ma)) as R; unfold bv_modulus in R; exact R|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 4 1 Hc) as X; cbn in X; exact X|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 23 1 Hc) as X; cbn in X; exact X|].
  pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 25 1 Hc) as X; cbn in X. rewrite Z_to_bv_bv_unsigned. exact X.
Qed.

 
Lemma zlift_exit_fields39 : forall (d d' : DS), GzArmCallSU.zlift_exitU d d' ->
  d_h d' = d_h d /\ d_arena d' = d_arena d /\ d_steps d' = d_steps d
  /\ d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) (DslZlibS.zt_sys (d_t d'))) (DslZlibS.zt_errno (d_t d')).
Proof.
  intros d d' H. unfold GzArmCallSU.zlift_exitU in H.
  split; [rewrite H; reflexivity|]. split; [rewrite H; reflexivity|]. split; [rewrite H; reflexivity|].
  rewrite H at 1. reflexivity.
Qed.

Lemma cells_size_C4_39 : forall w, Z.of_nat (cells_size [C4 w]) = 4.
Proof. intros w. reflexivity. Qed.



Lemma gzreadx_depth_witness39 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRocDSU.GZREADX_DEPTH_U <= ARM_STACK_SU.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.

Section Post39U.
  Context {rc : runConstT}.
  

  Lemma gz_call_post_nobuf39U : forall sp tp LB LBL (X : Z -> Prop) lo m st' d' m' LBL' fc' B,
    GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU sp tp LB LBL
      (fun a => X a \/ GzReadP.no_buf a) lo m st' d' m' LBL' fc' B ->
    GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU sp tp LB LBL
      X lo m st' d' m' LBL' fc' B.
  Proof.
    intros sp tp LB LBL X lo m st' d' m' LBL' fc' B ((MI & STK & AUX & HP & LBR & RP & SYSC & ERR & SCH & KL) & XP & ND & IDS).
    refine (conj (conj MI (conj STK (conj AUX (conj HP (conj LBR (conj _ (conj SYSC (conj ERR (conj SCH _)))))))))
                 (conj XP (conj ND IDS))).
    - eapply USpPres.rpres_weaken; [exact RP| lia| intros b Hb; exact Hb|].
      intros a [[Xa|[]]|Ya]; [left; exact Xa| right; exact Ya].
    - intros k Hk. destruct (KL k Hk) as [K|K]; [left; exact K|].
      right. intros a Ha. destruct (K a Ha) as [Xa|[]]. exact Xa.
  Qed.
End Post39U.

Section SU39.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
  Variable GZREADX_DEPTH_SU : Z.
  Variable GZCLOSE_STACK_SU : Z.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis HGET0 : hget0_siteSU.hget0_siteSU_stmt.
  Hypothesis FLAG : dsl_flag_spec_r2.dsl_flag_spec_stmt_r2.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis Z39S : zstepS 39%N = @GzReadArmS.op_gz_read PState bptr raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK39S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 39%N.
  Hypothesis BKK39S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 39%N.
   
  Hypothesis GZRD_LE : 0 <= GZREADX_DEPTH_SU <= ARM_STACK_SU.
  Hypothesis GZR : @GzReadSUW.gzread_stmtSUW2 rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
                     GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
                     GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC GZREADX_DEPTH_SU.
  Hypothesis GZRNR : @GzReadNrSUK.gzread_nr_stmtSUK rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
                       GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
                       GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC GZREADX_DEPTH_SU.
  Hypothesis GZS_LE : 0 <= GZCLOSE_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis REPORT : report_siteGPSU.report_siteGPSU_stmt.
   
  Hypothesis KEEP_IO : keep_siteOSU.keep_siteOSU_static_stmt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC
                         librep hp GZCLOSE_STACK_SU.
  Hypothesis KILLS : kill_stmtSU.KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU.
  Hypothesis HPUT : hput_siteSU.hput_siteSU_stmt KD KI KG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp GZCLOSE_STACK_SU.
  Hypothesis KFILE : forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
    hput_siteSU.pend_lawsSU KD KI KG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp
      GZCLOSE_STACK_SU (keep_capSU.keep_viewSU librep bs pv) kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs)).
  Hypothesis GZOK : forall m L p g,
    GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m L p g ->
    List.NoDup (GzStateS.gz_blks g) -> GzCloseRunS.gzclose_ok g.
  Hypothesis GZEA : forall m L p g,
    GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m L p g ->
    GzStateS.gz_mode g = GzStateS.GZ_READ ->
    (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0).
  Hypothesis GZS0 : forall m L p g,
    GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m L p g ->
    GzStateS.gz_mode g = GzStateS.GZ_READ ->
    (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0).
  Hypothesis GZRRUN : GzRdRun39.gzread_run_stmt.

   
  Lemma minvc_runU39 : forall F d st m c, MemInvSUc librep hp F d st m c ->
    forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (DslZlibS.ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g.
  Proof using.
    intros F d st m c MC.
    destruct MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR &
                    SYS & SB & MEMI & ST & AUX & G23).
    lazymatch type of G23 with _ /\ _ => exact (proj1 G23) | _ => exact G23 end.
  Qed.

   
  Lemma presSU_of_munchG39 : forall F (Wp : Z -> Prop) (Wl : list (Z * Z)) (m m' : mem),
    (forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME) ->
    GLOBALS_TOP <= ac_sp F - SU_DS_FRAME ->
    munch Wl m m' -> wmono psegsUS m m' ->
    Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> Wp a /\ ac_sp F - SU_DS_FRAME <= a) Wl ->
    presSU F Wp m m'.
  Proof using.
    intros F Wp Wl m m' KB GT MU WM FW a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (~ Wp x \/ x < ac_sp F - SU_DS_FRAME) -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] Wr IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. destruct (F1 x R) as [F1a F1b]. destruct Hx as [Hx|Hx]; [apply Hx; exact F1a| lia]. }
    apply OUT. unfold pclientSU in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; exact H2| right| right].
    - destruct HC as (b & Hb & Hr). exact (KB b a Hb Hr).
    - unfold PRELRO_LO in HC. lia.
  Qed.

  Lemma presSU_monoG39 : forall F (W W' : Z -> Prop) (m m' : mem), presSU F W m m' -> (forall a, W a -> W' a) -> presSU F W' m m'.
  Proof using.
    intros F W W' m m' P H a Ha HC. apply P; [exact Ha|].
    unfold pclientSU in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, H, X]| right; exact HC].
  Qed.

  

  

  Lemma su39_read_pos :
    forall (F : actxSU)
      (d : DS)
      (st : PState)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (sv : list word)
      (m : mem)
      (AOK : suactx_ok F)
      (c : vmc)
      (NB0 : d_nbits d = 0)
      (LSV : length sv = 13%nat)
      (FSZ : (28 <= 39)%N → SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX)
      (XK : ExitKitUS.exit_kitSU m)
      (FS39 : SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX)
      (A16 : ac_sp F mod 16 = 0)
      (ALO : ATOP <= ac_lo F)
      (ARS : ac_lo F + ARM_STACK_SU <= ac_sp F - SU_DS_FRAME)
      (ATR : ac_sp F + SU_TR_FRAME <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (PKC : pk_cfg (ac_k F) = ac_cfg F)
      (slot : N)
      (e : handle zobj)
      (d2 : DS := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d))
      (c2 : vmc := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d))
      (pv : Z := nthN slot (pws c) 0)
      (A0R : 0 <= pv < 2 ^ 64)
      (SL : (slot < 16)%N)
      (EE : e = nthN slot (d_h d) h_empty)
      (HK : h_kind e = K_GZ)
      (P0 : 0 < pv)
      (P : list byte := to_bytes (d_prog d2))
      (IB12 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F)
      (IB32 : ac_pay F + zlength (d_prog d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (G232 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d2) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d2) g)
      (PPOS2 : 0 < ac_pay F)
      (PTOP2 : ac_pay F + zlength (d_prog d2) <= ATOP)
      (E21 : mv_prog c2 = ac_pay F)
      (E22 : mv_prog_len c2 = zlength (d_prog d2))
      (E23 : mv_pc c2 = d_pc d2)
      (E24 : mv_op_off c2 = d_op_off d2)
      (E25 : mv_frame_end c2 = d_fe d2)
      (PC2 : d_pc d2 <= d_fe d2)
      (PLO2 : mv_prog c2 + mv_prog_len c2 <= ac_lo F)
      (b0 : N)
      (d3 : DS)
      (EBD : A26D.boundedD SC_IO d2 = (b0, d3))
      (len : Z)
      (BB : len = H_bounded.bounded_val c2 P 32768)
      (c3 : vmc := set_pc c2 (H_u16.u16_pc c2 P))
      (ESC : Z.of_N SC_IO = 32768)
      (E3P : d_prog d3 = d_prog d2)
      (E3C : d_cfg d3 = d_cfg d2)
      (E3F : d_fe d3 = d_fe d2)
      (E3H : d_h d3 = d_h d2)
      (E3T : d_t d3 = d_t d2)
      (E3A : d_arena d3 = d_arena d2)
      (E3B : d_blocks d3 = d_blocks d2)
      (E3S : d_sched32 d3 = d_sched32 d2)
      (E3N : d_alloc_n d3 = d_alloc_n d2)
      (E3OB : d_out_bytes d3 = d_out_bytes d2)
      (E3OW : d_out_written d3 = d_out_written d2)
      (E3DG : d_digest d3 = d_digest d2)
      (E3TE : d_terse d3 = d_terse d2)
      (DST3 : d_steps d3 = d_steps d2)
      (IB13 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB23 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F)
      (IB33 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (G233 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d3) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d3) g)
      (PPOS3 : 0 < ac_pay F)
      (PTOP3 : ac_pay F + zlength (d_prog d3) <= ATOP)
      (E31 : mv_prog c3 = ac_pay F)
      (E32 : mv_prog_len c3 = zlength (d_prog d3))
      (E33 : mv_pc c3 = d_pc d3)
      (E34 : mv_op_off c3 = d_op_off d3)
      (E35 : mv_frame_end c3 = d_fe d3)
      (EB3 : mv_bits c3 = d_bits d3)
      (ENB3 : mv_nbits c3 = d_nbits d3)
      (P3E : to_bytes (d_prog d3) = P)
      (wb : bool := (PA_model.flagD d3).1)
      (FV : Z.b2z wb = dsl_flag_spec_r2.flag_val c3 P)
      (d4 : DS := (PA_model.flagD d3).2)
      (c4 : vmc := dsl_flag_spec_r2.flag_vmc c3 P)
      (DI4 : dinv d4)
      (m4 : mem)
      (DST4 : d_steps d4 = d_steps d3)
      (KP : d_prog d4 = d_prog d3)
      (KC : d_cfg d4 = d_cfg d3)
      (KFE : d_fe d4 = d_fe d3)
      (KH : d_h d4 = d_h d3)
      (KT : d_t d4 = d_t d3)
      (KA : d_arena d4 = d_arena d3)
      (KB : d_blocks d4 = d_blocks d3)
      (KS : d_sched32 d4 = d_sched32 d3)
      (KN : d_alloc_n d4 = d_alloc_n d3)
      (KOB : d_out_bytes d4 = d_out_bytes d3)
      (KOW : d_out_written d4 = d_out_written d3)
      (KDG : d_digest d4 = d_digest d3)
      (KTE : d_terse d4 = d_terse d3)
      (PVE : pv = nthN slot (pws c) 0)
      (LA4 : list block)
      (LBL4 : list block)
      (IB14 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB24 : ac_cfg F + zlength (d_cfg d4) <= ac_pay F)
      (IB34 : ac_pay F + zlength (d_prog d4) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (GZB4 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d4) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d4) g)
      (DH2 : d_h d2 = d_h d)
      (DT2 : d_t d2 = d_t d)
      (DB2 : d_blocks d2 = d_blocks d)
      (DN2 : d_alloc_n d2 = d_alloc_n d)
      (DO2 : d_out_bytes d2 = d_out_bytes d)
      (DS2 : d_steps d2 = d_steps d)
      (DH4 : d_h d4 = d_h d)
      (DT4 : d_t d4 = d_t d)
      (DB4 : d_blocks d4 = d_blocks d)
      (AN4 : d_alloc_n d4 = d_alloc_n d)
      (DO4 : d_out_bytes d4 = d_out_bytes d)
      (DS4 : d_steps d4 = d_steps d)
      (MH4 : mv_h c4 = mv_h c)
      (PWS4 : pws c4 = pws c)
      (KGZ : h_kind e = K_GZ ↔ ∃ g : GzStateS.gzst, h_p e = Some (ZO_gz g))
      (g : GzStateS.gzst)
      (HPG : h_p e = Some (ZO_gz g))
      (HPG4 : h_p (nthN slot (d_h d4) h_empty) = Some (ZO_gz g))
      (HPGd : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g))
      (LENR : 0 <= len <= 32768)
      (HHI : GzStateS.gz_mode g = GzStateS.GZ_READ → U.GzRepsC.gz_rhinvC m4 (LibBlkMap.bmap (d_blocks d4) LBL4) pv g)
      (HIH : GzStateS.gz_mode g = GzStateS.GZ_WRITE → GzStateS.gz_have g = 0 ∧ U.GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (d_blocks d4) LBL4) pv g)
      (RAE : bv_unsigned (Z_to_bv 64 S39_RET_READ) mod 2 = 0)
      (GRC : GzCloseS.GZCLOSE_STACK_S <= ARM_STACK_SU)
      (SCIO_LO : SU_SC_IO + 32769 <= ac_lo F)
      (KPOS : 0 <= SU_SC_IO ∧ 0 <= ARM_STACK_SU ∧ 0 <= SU_TR_FRAME ∧ 0 <= SU_DS_FRAME)
      (WA4 : 0 <= d_alloc_n d4 < 2 ^ 31)
      (j : Z)
      (gs1 : ZHooksS.zgS)
      (es1 : list ZHooksD.zev)
      (r1 : Z)
      (bytes1 : list Z)
      (g1 : GzStateS.gzst)
      (LG1 : ZHooksS.gs_log gs1 = rev es1 ++ ZHooksS.gs_log (ZHooksS.gs0 d4))
      (SC1 : ZHooksS.gs_sched32 gs1 = ZHooksS.gs_sched32 (ZHooksS.gs0 d4))
      (CF1 : ZHooksS.gs_cfg gs1 = ZHooksS.gs_cfg (ZHooksS.gs0 d4))
      (TK1 : ZHooksS.gs_tick gs1 = GzRunFacts.gz_tick_end (ZHooksS.gs_tick (ZHooksS.gs0 d4)) es1)
      (NT1 : Z.of_nat (GzRunS.gz_ntick es1) <= GzRdRun39.GZREAD_RUN_TICKS)
      (PK1 : GzRunS.gz_peak 0 es1 <= j)
      (ERRD4 : - 2 ^ 31 <= zt_errno (d_t d4) < 2 ^ 31)
      (PTR : 0 < pv ∧ pv mod 8 = 0)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + 64 < 2 ^ 31)
      (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62)
      (MR : GzStateS.gz_mode g = GzStateS.GZ_READ)
      (RCP0 : GzStateS.gz_how g = GzStateS.COPY → GzStateS.gz_avail_in g = 0)
      (RDF4 : SysState.desc_of (zt_sys (d_t d4)) (GzStateS.gz_fd g) ≠ None → SysState.s_size (zt_sys (d_t d4)) <= GzReadM.GZ_RD_FILE_MAX)
      (SCB : 0 < S39_SCIO ∧ 65536 <= S39_SCIO ∧ S39_SCIO + 32769 <= 1683456)
      (A1E : bv_unsigned (Z_to_bv 64 S39_SCIO) = S39_SCIO)
      (A2E : bv_unsigned (Z_to_bv 64 len) mod 4294967296 = len)
      (LENM : 0 <= len <= GzReadM.GZ_RD_LEN_MAX)
      (RMT : d_alloc_n d4 + GzReadPW2.GZREADX_TICKS_W < 2 ^ 31)
      (d5 : DS)
      (st5 : PState)
      (m5 : mem)
      (LBL5 : list block)
      (GCP5 : GzStateS.gz_how g1 = GzStateS.COPY → GzStateS.gz_avail_in g1 = 0)
      (BB5 : GzReadP.buf_bytes psegsUS S39_SCIO bytes1 m5)
      (ZX : ZliftSExitP.zexit_shape d4 d5)
      (TK : d_alloc_n d5 = ZHooksS.gs_tick gs1)
      (SO : ps_so st5 = ps_so st)
      (EE5 : zt_errno (d_t d5) = ZHooksS.gs_errno gs1)
      (RL1 : -1 <= r1)
      (RL2 : 0 < r1 → r1 = Z.of_nat (length bytes1))
      (RL3 : Z.of_nat (length bytes1) <= len)
      (RL4 : Forall (λ b : Z, 0 <= b < 256) bytes1)
      (R1R : - 2 ^ 31 <= r1 < 2 ^ 31)
      (ERR5R : - 2 ^ 31 <= zt_errno (d_t d5) < 2 ^ 31)
      (NTB : 0 <= Z.of_nat (GzRunS.gz_ntick es1) <= 9)
      (TKE : d_alloc_n d5 = d_alloc_n d4 + Z.of_nat (GzRunS.gz_ntick es1))
      (TKR : 0 <= d_alloc_n d5 < 2 ^ 31)
      (XIN : ∀ a : Z, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d4) LBL4) pv g a ∨ GzReadP.in_buf S39_SCIO len a → in_block LBL4 a ∨ SU_SC_IO <= a < SU_SC_IO + len)
      (SPA : ac_lo F <= ac_sp F - SU_DS_FRAME <= GzArmCallSU.gzarm_spU F)
      (MAG5 : DrvAgree.magree psegsUS (λ a : Z, ac_sp F - SU_DS_FRAME <= a) m4 m5)
      (IDS5 : ids_ok (d_blocks d5) (d_alloc_n d5))
      (HE6 : handle zobj := ({| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n e |} : handle zobj))
      (d6 : DS := sd_h d5 (set_nthN slot (d_h d5) HE6))
      (Fr : list N)
      (nb : list (N * (bptr * Z)))
      (DB : d_blocks d5 = nb ++ LibBlkMap.brems Fr (d_blocks d4))
      (DH5 : d_h d5 = d_h d4)
      (NBF : ∀ x : N, In x (map fst nb) → d_alloc_n d4 <= Z.of_N x < d_alloc_n d4 + GzRdRun39.GZREAD_RUN_TICKS)
      (KL5 : ∀ k : block, In k LBL4 → In k LBL5 ∨ ∀ a : Z, blk_addr k <= a < blk_addr k + blk_size k → GzStateP.gzfp (LibBlkMap.bmap (d_blocks d4) LBL4) pv g a ∨ GzReadP.in_buf S39_SCIO len a)
      (NL : list block)
      (ELBL : LBL5 = NL ++ LibBlkMap.lrems Fr (d_blocks d4) LBL4)
      (M2 : ∀ a : Z, in_block (LibBlkMap.lrems (GzStateS.gz_blks g) (d_blocks d4) LBL4) a ∨ in_block (lib_arena LA4) a ∨ PDSL_STATICS <= a < PDSL_STATICS + 88 → m5 (wa a) = m4 (wa a))
      (M3 : ∀ a : Z, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d5) LBL5) (nthN slot (pws c4) 0) g1 a → ¬ in_block (LibBlkMap.lrems (GzStateS.gz_blks g) (d_blocks d4) LBL4) a ∧ ¬ in_block (lib_arena LA4) a ∧ ¬ PDSL_STATICS <= a < PDSL_STATICS + 88)
      (GM1 : GzStateS.gz_mode g1 = GzStateS.gz_mode g)
      (DT5 : d_t d5 = zt_set_errno (zt_set_sys (d_t (PA_model.flag_refill d3)) (zt_sys (d_t d5))) (zt_errno (d_t d5)))
      (DA5 : d_arena d5 = d_arena (PA_model.flag_refill d3))
      (DHX : d_h d5 = d_h (PA_model.flag_refill d3))
      (EN : nthN slot (d_h d4) h_empty = e)
      (WHL5 : length (d_h d5) = 16%nat)
      (WH5 : Forall (λ e : handle zobj, 0 <= h_kind e <= 64 ∧ 0 <= h_n e < 2 ^ 64) (d_h d5))
      (HS6 : list (handle zobj) := set_nthN slot (d_h d5) HE6)
      (WF6 : vm_wf d6)
      (GR6 : ∀ (i : N) (g0 : GzStateS.gzst), (i < 16)%N → h_p (nthN i HS6 h_empty) = Some (ZO_gz g0) → GzBoundS.gz_runU (d_steps (sd_h d5 HS6)) g0)
      (GC1 : 0 < pv)
      (GC2 : pv + 248 <= 2 ^ 64)
      (lx : list byte)
      (ly : list byte)
      (Llx : length lx = 128%nat)
      (Lly : length ly = 116%nat)
      (PVR : pv + 248 <= ac_sp F - SU_DS_FRAME + 128 ∧ (pv + 248 <= 65536 ∨ 1683456 <= pv))
      (MODE1 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g1) = true)
      (m7 : mem)
      (STO : GzqLeaf.gzerror_stores pv (GzStateS.gz_mode g1) (ac_sp F - SU_DS_FRAME + 128) = true)
      (ER7 : - 2 ^ 31 <= GzStateS.gz_err g1 < 2 ^ 31)
      (ER1' : - 2 ^ 31 <= GzStateS.gz_err g1 < 2 ^ 31)
      (vf : Z := GzqS.gzeof_m g1)
      (EVF : GzqLeaf.gzeof_val pv (GzStateS.gz_mode g1) (GzStateS.gz_past g1) = vf)
      (VFR : - 2 ^ 31 <= vf < 2 ^ 31)
      (MU57 : munch [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] m5 m7)
      (WM57 : wmono psegsUS m5 m7)
      (B15 : blk_addr (ac_buf F) <= ac_cfg F)
      (B25 : ac_cfg F + zlength (d_cfg d5) <= ac_pay F)
      (B35 : ac_pay F + zlength (d_prog d5) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (GZB5 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d5) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d5) g)
      (GV1 : GzqS.gz_valid g1 = true)
      (ERRN : GzqS.gz_errnum g1 = GzStateS.gz_err g1)
      (OBE : d_out_bytes d6 = d_out_bytes d4)
      (OB6 : d_out_bytes d6 + 239 < 2 ^ 63)
      (st8 : PState)
      (o0 : word)
      (o1 : word)
      (o2 : word)
      (p0 : word)
      (p1 : word)
      (p2 : word)
      (p3 : word)
      (p4 : word)
      (p5 : word)
      (p6 : word)
      (p7 : word)
      (o3 : word)
      (o4 : word)
      (o5 : word)
      (o6 : word)
      (FR8 : bvmap 5 word)
      (fc8 : bv 32)
      (m8 : mem)
      (FC8 : frm0 fc8)
      (ln39 : list Z := SU_A39_note.rd39_line len r1 (GzStateS.gz_err g1) vf)
      (MC8 : MemInvSUc librep hp F (PA_model.vnote_d true ln39 d6) st8 m8 (P_vnote.vnote_vmc_f true ln39 c4 (zlength ln39) (P_vnote.vnote_emitted c4 (zlength ln39))))
      (MU8 : munch (note_siteGSU.noteW_GSU F (ac_sp F - SU_DS_FRAME)) m7 m8)
      (WM8 : wmono psegsUS m7 m8)
      (LL1 : 1 <= zlength ln39 <= 239)
      (PC4' : d_pc d4 <= d_fe d4)
      (AN45 : d_alloc_n d4 <= d_alloc_n d5 <= d_alloc_n d4 + 9)
      (PC6 : d_pc d6 <= d_fe d6)
      (MF08 : mf (0 + 0 + 0 + 9 + 1) d (PA_model.vnote_d true ln39 d6))
      (KB8 : ∀ (b : block) (a : Z), In b (ac_lb F) → blk_addr b <= a < blk_addr b + blk_size b → a < ac_sp F - SU_DS_FRAME)
      (GT8 : GLOBALS_TOP <= ac_sp F - SU_DS_FRAME)
      (PR08 : presSU F (winArmSU F) m m8)
      (LO8 : rw_cells psegsUS m8 (ac_sp F - SU_DS_FRAME) [CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g1)) ++ ly)])
      (SV8 : rw_cells psegsUS m8 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv))
      (OB8 : d_out_bytes (PA_model.vnote_d true ln39 d6) + 239 < 2 ^ 63)
      (RPOS : 0 < r1),
      implM psegsUS (((if 0 <? r1 then zreport ps_so set_so_ps (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true false false false false true true false) String.EmptyString))))))) 0 bytes1;;; (if wb then ZArmsD.keepD raw_malloc raw_free K_RAW bytes1 else ret ()) else ret ());;; ret (if r1 <? 0 then DSL_LIBERR else DSL_OK)) (PA_model.vnote_d true ln39 d6)) st8 (arm_postSU librep hp F 39 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) (MS (mkR (Z_to_bv 64 S39_RET_NOTE) (wz (ac_sp F - SU_DS_FRAME)) (wz (ac_gp F)) (wz RATP) o0 o1 o2 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (GzReadP.wz (r1, bytes1, g1).1.1) p0 p1 p2 p3 p4 p5 p6 p7 (Z_to_bv 64 (Z.b2z wb)) (Z_to_bv 64 len) (Z_to_bv 64 pv) (Z_to_bv 64 (GzStateS.gz_err g1)) s6 s7 s8 s9 s10 s11 o3 o4 o5 o6) FR8 (Z_to_bv 64 S39_RET_NOTE) fc8 None m8 (seg_rom psegsUS)).
  Proof using GZCLOSE_STACK_SU GZS_LE HPUT KEEP_IO KFILE KILLS LR_FRAME LR_VM REPORT hp librep.
    intros F d st s6 s7 s8 s9 s10 s11 sv m AOK c NB0 LSV FSZ XK FS39 A16 ALO ARS ATR AB47 PKC slot e d2 c2 pv A0R SL EE HK P0 P IB12 IB22 IB32 G232 PPOS2 PTOP2 E21 E22 E23 E24 E25 PC2 PLO2 b0 d3 EBD len BB c3 ESC E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE DST3 IB13 IB23 IB33 G233 PPOS3 PTOP3 E31 E32 E33 E34 E35 EB3 ENB3 P3E wb FV d4 c4 DI4 m4 DST4 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE PVE LA4 LBL4 IB14 IB24 IB34 GZB4 DH2 DT2 DB2 DN2 DO2 DS2 DH4 DT4 DB4 AN4 DO4 DS4 MH4 PWS4 KGZ g HPG HPG4 HPGd LENR HHI HIH RAE GRC SCIO_LO KPOS WA4 j gs1 es1 r1 bytes1 g1 LG1 SC1 CF1 TK1 NT1 PK1 ERRD4 PTR RM1 RM2 RM3 MR RCP0 RDF4 SCB A1E A2E LENM RMT d5 st5 m5 LBL5 GCP5 BB5 ZX TK SO EE5 RL1 RL2 RL3 RL4 R1R ERR5R NTB TKE TKR XIN SPA MAG5 IDS5 HE6 d6 Fr nb DB DH5 NBF KL5 NL ELBL M2 M3 GM1 DT5 DA5 DHX EN WHL5 WH5 HS6 WF6 GR6 GC1 GC2 lx ly Llx Lly PVR MODE1 m7 STO ER7 ER1' vf EVF VFR MU57 WM57 B15 B25 B35 GZB5 GV1 ERRN OBE OB6 st8 o0 o1 o2 p0 p1 p2 p3 p4 p5 p6 p7 o3 o4 o5 o6 FR8 fc8 m8 FC8 ln39 MC8 MU8 WM8 LL1 PC4' AN45 PC6 MF08 KB8 GT8 PR08 LO8 SV8 OB8 RPOS.
          rewrite (proj2 (Z.ltb_lt 0 r1) RPOS). cbv iota.
          apply implMD_bind_assoc39U.
          assert (ZL : zlength bytes1 = r1) by (unfold zlength; symmetry; exact (RL2 RPOS)).
           
          assert (BB7 : rw_cells psegsUS m7 S39_SCIO [CB (length bytes1) (map (Z_to_bv 8) bytes1)]).
          { eapply (rw_cells_transport psegsUS); [exact BB5| exact MU57| exact WM57|].
            cbn [disjoint_from cells_size csize]. change S39_SCIO with SU_SC_IO.
            split; [clear - RL3 LENR SCIO_LO KPOS ALO ARS; lia| exact I]. }
          assert (BB8 : rw_cells psegsUS m8 S39_SCIO [CB (length bytes1) (map (Z_to_bv 8) bytes1)]).
          { eapply (rw_cells_transport psegsUS); [exact BB7| exact MU8| exact WM8|].
            unfold note_siteGSU.noteW_GSU. cbn [disjoint_from cells_size csize]. change S39_SCIO with SU_SC_IO.
            assert (SB : SU_SC_IO + 32769 <= AddrUS.d___stdout_FILE \/ AddrUS.d___stdout_FILE + 232 <= SU_SC_IO)
              by (vm_compute; first [left; reflexivity | right; reflexivity | (left; discriminate) | (right; discriminate)]).
            assert (SC : SU_SC_IO + 32769 <= (addr! (AddrUS.d_stdout__buf + 0x8)) \/ (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024 <= SU_SC_IO)
              by (vm_compute; first [left; reflexivity | right; reflexivity | (left; discriminate) | (right; discriminate)]).
            repeat split; try exact I; clear - RL3 LENR SCIO_LO KPOS ALO ARS SB SC; unfold SU_V_OFF in *; lia. }
          assert (U8 : u8ro psegsUS m8 S39_SCIO (F_fmt_fp_lib.zb bytes1)).
          { unfold u8ro. pose proof (rw_cells_bytes_at _ _ _ _ BB8) as BA. cbn [cells_bytes cbytes] in BA.
            rewrite app_nil_r in BA. exact BA. }
           
          apply PA_fr_lib.implM_prefix'.
          apply (ss39_s7 _ r1 m8 FR8 fc8); [exact R1R| intros X; exfalso; clear - X RPOS; lia |intros _].
          apply evt_done.
          rewrite <- ZL in *.
          eapply implMD_bind.
          { eapply (REPORT librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - SU_DS_FRAME) _ st8 m8 _
                      _ bytes1 S39_DATA S39_SCIO 0 []);
              [ exact AOK
              | exact MC8
              | apply HStoreKitSU.rw_cells_nil37U; clear - KPOS SCIO_LO ARS ATR AB47; lia
              | unfold SU_DS_FRAME; cbn [cells_size Z.of_nat]; clear - KPOS; lia
              | unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia
              | lia
              | assert (VND : SU_VNOTE_DEPTH <= ARM_STACK_SU) by (apply Z.leb_le; vm_compute; reflexivity); clear - VND ARS; lia
              | vm_compute; reflexivity
              | cbn; lia
              | lia
              | exact RL4
              | exact U8
              | unfold S39_SCIO; first [ lia | (vm_compute; reflexivity) ]
              | assert (SCB2 : S39_SCIO + 2^32 < 2^64) by (unfold S39_SCIO; first [ lia | (vm_compute; reflexivity) ]);
                clear - R1R SCB2; lia
              | exact OB8
              | exact FC8 ]. }
          cbv beta. intros [] d9 st9 ms9 PO9.
          destruct PO9 as (h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & FR9 & fc9 & m9 & -> & FC9
                           & Ed9 & MC9 & FRM9 & PR9 & MU9 & WM9).
          cbn [snd] in Ed9, MC9. subst d9.
          rewrite (ret_pc_even S39_RET_REP) by (unfold S39_RET_REP; cbn; lia).
           
          assert (SV9 : rw_cells psegsUS m9 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
          { eapply (HStoreKitSU.rw_cells_presS37U F (winVSU F)); [exact SV8| exact PR9| unfold SU_DS_SAVES_OFF; lia|].
            intros q Hq X. rewrite cells_size_map_C8_39, LSV in Hq. unfold winVSU, SU_V_OFF, SU_DS_SAVES_OFF, SU_DS_FRAME in *. clear - Hq X; lia. }
          assert (LO9 : rw_cells psegsUS m9 (ac_sp F - SU_DS_FRAME) [CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g1)) ++ ly)]).
          { eapply (HStoreKitSU.rw_cells_presS37U F (winVSU F)); [exact LO8| exact PR9| lia|].
            intros q Hq X. cbn in Hq. unfold winVSU, SU_V_OFF, SU_DS_FRAME in *. clear - Hq X; lia. }
          assert (PRA9 : presSU F (winArmSU F) m m9).
          { eapply PA_fr_lib.presSU_trans; [exact PR08|]. eapply presSU_monoG39; [exact PR9| intros q X; left; exact X]. }
          pose proof (PA_model.mf_pcfe _ _ _ MF08) as PC8.
          set (rl := firstn 239 (report_line _ 0 bytes1)) in *.
          assert (LR9 : zlength rl <= 239) by (unfold rl, zlength; rewrite length_firstn; clear; lia).
          assert (MF9 : mf (0 + 0 + 0 + 9 + 1 + 1) d (PA_model.vnote_d true rl (PA_model.vnote_d true ln39 d6))).
          { eapply mf_trans; [exact MF08| apply PA_model.vnote_d_mf; [exact LR9| exact PC8]| lia| lia]. }
           
          clearbody wb. destruct wb.
          --  
             apply PA_fr_lib.implM_prefix'.
             apply (ss39_s8 _ (zlength bytes1) (Z.b2z true) m9 FR9 fc9);
               [exact R1R| cbn; lia| intros X; exfalso; discriminate X | intros _].
             apply evt_done.
              
             assert (BA9 : bytes_at psegsUS m9 SU_SC_IO (to_bytes bytes1)).
             { assert (BB9 : rw_cells psegsUS m9 S39_SCIO [CB (length bytes1) (map (Z_to_bv 8) bytes1)]).
               { eapply (rw_cells_transport psegsUS); [exact BB8| exact MU9| exact WM9|].
                 unfold note_siteGSU.noteW_GSU. cbn [disjoint_from cells_size csize]. change S39_SCIO with SU_SC_IO.
                 assert (SB : SU_SC_IO + 32769 <= AddrUS.d___stdout_FILE \/ AddrUS.d___stdout_FILE + 232 <= SU_SC_IO)
                   by (vm_compute; first [left; reflexivity | right; reflexivity | (left; discriminate) | (right; discriminate)]).
                 assert (SC : SU_SC_IO + 32769 <= (addr! (AddrUS.d_stdout__buf + 0x8)) \/ (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024 <= SU_SC_IO)
                   by (vm_compute; first [left; reflexivity | right; reflexivity | (left; discriminate) | (right; discriminate)]).
                 repeat split; try exact I; clear - RL3 LENR SCIO_LO KPOS ALO ARS SB SC; unfold SU_V_OFF in *; lia. }
               pose proof (rw_cells_bytes_at _ _ _ _ BB9) as BA. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA. exact BA. }
             assert (LOC9X : GzLocaleP.LOCALE_OK psegsUS m9 (Z_to_bv 64 RATP)) by exact (GzPutArmSitesU.loc_presSU F m m9 XK PRA9).
              
             assert (DI5 : dinv d5) by (eapply dinv_zexit39U; [exact DI4| exact ZX| exact IDS5| exact TKR]).
             assert (DI6 : dinv d6).
             { change (dinv (sd_h d5 HS6)). destruct DI5 as [W5' L5' A5' H05 HB5 HI5].
               constructor; [exact WF6| exact L5'| exact A5'| | | exact HI5].
               - change (Forall (fun e => h_kind e = 0 -> e = h_empty) HS6).
                 unfold HS6. rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact H05|].
                 unfold HE6. cbn [h_kind]. intros KZ. exfalso. unfold K_GZ in KZ. lia.
               - change (Forall hbytes_ok HS6).
                 unfold HS6. rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact HB5|].
                 intros bs [E|E]; discriminate E. }
             assert (DI8 : dinv (PA_model.vnote_d true ln39 d6)).
             { apply PA_model.vnote_d_dinv; [clear - LL1; lia| rewrite OBE, DO4; unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; clear - RM3; lia| exact DI6]. }
             assert (DI9 : dinv (PA_model.vnote_d true rl (PA_model.vnote_d true ln39 d6))).
             { apply PA_model.vnote_d_dinv; [exact LR9| clear - OB8; lia| exact DI8]. }
             destruct (proj1 (MemInvSUc_NL librep hp F _ st9 m9 _) MC9) as (LA9 & LBL9 & NL9 & LRB9).
             assert (KDS : keep_siteOSU.KEEP_DEPTH_SU GZCLOSE_STACK_SU <= ARM_STACK_SU).
             { assert (C1 : 48 + dsl_zalloc_spec_r2.ZALLOC_STACK <= ARM_STACK_SU) by (apply Z.leb_le; vm_compute; reflexivity).
               assert (C2 : 48 + Z.max kill_stmtSU.KILL_STACK_SU GzCloseS.GZCLOSE_STACK_S <= ARM_STACK_SU)
                 by (apply Z.leb_le; vm_compute; reflexivity).
               unfold keep_siteOSU.KEEP_DEPTH_SU, hput_siteSU.HPUT_DEPTH_SU. clear - C1 C2 GZS_LE. lia. }
             eapply implMD_bind.
             { eapply (KEEP_IO KILLS HPUT KFILE LR_FRAME F (ac_sp F - SU_DS_FRAME) [] _ st9 m9 _ LA9 LBL9 1 bytes1).
               - exact AOK.
               - exact NL9.
               - exact LRB9.
               - apply HStoreKitSU.rw_cells_nil37U; clear - KPOS SCIO_LO ARS ATR AB47; lia.
               - unfold SU_DS_FRAME; cbn [cells_size Z.of_nat]; clear - KPOS; lia.
               - unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia.
               - lia.
               - clear - KDS ARS; lia.
               - exact DI9.
               - exact (PA_model.mf_pcfe _ _ _ MF9).
               - left; reflexivity.
               - exact RL4.
               - unfold DslZlibS.SC_IO. unfold zlength. clear - RL3 LENR; lia.
               - exact BA9.
               - unfold S39_RET_KEEP; vm_compute; reflexivity.
               - exact FC9.
               - exact LOC9X.
               - pose proof (mf_alloc_n _ _ _ MF9) as MA9; unfold GzCloseM.GZCLOSE_TICKS_S; clear - MA9 RM2; lia. }
             cbv beta. intros [] d10 st10 ms10 PO10.
             destruct PO10 as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & k15 & FR10 & fc10 & m10
                               & c10 & -> & FRM10 & MC10 & FC10 & PR10 & DI10 & MF910).
             apply implMD_ret.
             rewrite (ret_pc_even S39_RET_KEEP) by (unfold S39_RET_KEEP; cbn; lia).
             apply (ss39_s9 _ (zlength bytes1) m10 FR10 fc10); [exact R1R|].
             apply evt_done.
             assert (SV10 : rw_cells psegsUS m10 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
             { eapply (HStoreKitSU.rw_cells_presS37U F (winVSU F)); [exact SV9| exact PR10| unfold SU_DS_SAVES_OFF; lia|].
               intros q Hq X. rewrite cells_size_map_C8_39, LSV in Hq. unfold winVSU, SU_V_OFF, SU_DS_SAVES_OFF, SU_DS_FRAME in *. clear - Hq X; lia. }
             assert (LO10 : rw_cells psegsUS m10 (ac_sp F - SU_DS_FRAME) [CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g1)) ++ ly)]).
             { eapply (HStoreKitSU.rw_cells_presS37U F (winVSU F)); [exact LO9| exact PR10| lia|].
               intros q Hq X. cbn in Hq. unfold winVSU, SU_V_OFF, SU_DS_FRAME in *. clear - Hq X; lia. }
             assert (PRA10 : presSU F (winArmSU F) m m10).
             { eapply PA_fr_lib.presSU_trans; [exact PRA9|]. eapply presSU_monoG39; [exact PR10| intros q X; left; exact X]. }
             assert (MF10 : mf (0 + 0 + 0 + 9 + 1 + 1 + GzCloseM.GZCLOSE_TICKS_S) d d10)
               by (eapply mf_trans; [exact MF9| exact MF910| lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia]).
             unfold arm_postSU. cbv beta iota.
             do 31 eexists. split; [reflexivity|].
             split; [exact FRM10|]. split; [destruct (zlength bytes1 <? 0); unfold DSL_LIBERR, DSL_OK; lia|].
             split; [eexists; exact MC10|].
             split; [exact SV10|]. split; [exact LO10|]. split; [exact PRA10|].
             eapply mf_arm_frame; [exact MF10| unfold ARM_OUT_MAX, ARM_NOTES_MAX, GzCloseM.GZCLOSE_TICKS_S; lia].
          --  
             apply implMD_ret_bind39U. apply implMD_ret.
             apply (ss39_s8 _ (zlength bytes1) (Z.b2z false) m9 FR9 fc9);
               [exact R1R| cbn; lia| intros _| intros X; exfalso; apply X; reflexivity].
             apply evt_done.
             unfold arm_postSU. cbv beta iota.
             do 31 eexists. split; [reflexivity|].
             split; [exact FC9|]. split; [destruct (zlength bytes1 <? 0); unfold DSL_LIBERR, DSL_OK; lia|].
             split; [eexists; exact MC9|].
             split; [exact SV9|]. split; [exact LO9|]. split; [exact PRA9|].
             eapply mf_arm_frame; [exact MF9| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

  Lemma su39_read_route :
    forall (F : actxSU)
      (d : DS)
      (st : PState)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (sv : list word)
      (loc : list byte)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (AOK : suactx_ok F)
      (c : vmc)
      (MC : MemInvSUc librep hp F d st m c)
      (DI : dinv d)
      (ROOM : arm_room d)
      (NB0 : d_nbits d = 0)
      (LSV : length sv = 13%nat)
      (SV : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv))
      (LOC : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) [CB 248 loc])
      (FRM : frm0 fc)
      (FSZ : (28 <= 39)%N → SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX)
      (GR : gz_roomSU d)
      (XK : ExitKitUS.exit_kitSU m)
      (FS39 : SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX)
      (SAO : SysAbsentOk.sys_absent_ok (zt_sys (d_t d)))
      (A16 : ac_sp F mod 16 = 0)
      (ALO : ATOP <= ac_lo F)
      (ARS : ac_lo F + ARM_STACK_SU <= ac_sp F - SU_DS_FRAME)
      (ATR : ac_sp F + SU_TR_FRAME <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (INB : In (ac_buf F) (ac_lb F))
      (PKC : pk_cfg (ac_k F) = ac_cfg F)
      (slot : N)
      (e : handle zobj)
      (y1 y11 y12 y13 y14 y15 : word)
      (m2 : mem)
      (d2 : DS := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d))
      (c2 : vmc := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d))
      (MC2 : MemInvSUc librep hp F d2 st m2 c2)
      (pv : Z := nthN slot (pws c) 0)
      (A0R : 0 <= pv < 2 ^ 64)
      (SL : (slot < 16)%N)
      (EE : e = nthN slot (d_h d) h_empty)
      (HK : h_kind e = K_GZ)
      (HPN : h_p e ≠ None)
      (HPA : hp (h_p e) pv)
      (P0 : 0 < pv)
      (MU2 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] m m2)
      (WM2 : wmono psegsUS m m2)
      (PR2 : presSU F (winVSU F) m m2)
      (MF2 : mf 0 d d2)
      (DI2 : dinv d2)
      (LA2 LBL2 : list block)
      (V2 : VAT psegsUS m2 (ac_sp F + SU_V_OFF) c2)
      (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2)
      (WF2 : vm_wf d2)
      (CH2 : arena_chain psegsUS m2 (mv_arena c2) (d_arena d2) LA2)
      (SCR2 : scratch_ok m2 d2 LA2)
      (HP2 : RHEAP st (ac_lb F ++ LA2 ++ LBL2) m2)
      (CB2 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried)
      (LR2 : librep m2 d2 (pws c2) LA2 LBL2)
      (AEF2 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m2 d2)
      (SO2 : stdout_file m2 (ps_so st))
      (P : list byte := to_bytes (d_prog d2))
      (PAY2 : bytes_at psegsUS m2 (ac_pay F) P)
      (CFG2 : bytes_at psegsUS m2 (ac_cfg F) (to_bytes (d_cfg d2)))
      (IB12 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F)
      (IB32 : ac_pay F + zlength (d_prog d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR2 : rw_cells psegsUS m2 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d2)))])
      (UP2 : stdout_ptr_cells m2)
      (UR2 : prelro_cells0 m2)
      (SYS2 : TrampSysStmtSU.sys_cells m2 (zt_sys (d_t d2)))
      (SB2 : sbufs_cellsSU m2)
      (MEMI2 : mem_inv psegsUS m2)
      (ST2 : stk psegsUS m2 (ac_lo F) (ac_sp F))
      (AUX2 : rauxv_ok m2 (ac_ab F))
      (G232 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d2) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d2) g)
      (WFC2 : vmc_wf c2)
      (PRE2 : u8_pre (ac_sp F + SU_V_OFF) c2 P)
      (PPOS2 : 0 < ac_pay F)
      (PTOP2 : ac_pay F + zlength (d_prog d2) <= ATOP)
      (E21 : mv_prog c2 = ac_pay F)
      (E22 : mv_prog_len c2 = zlength (d_prog d2))
      (E23 : mv_pc c2 = d_pc d2)
      (E24 : mv_op_off c2 = d_op_off d2)
      (E25 : mv_frame_end c2 = d_fe d2)
      (PB2 : u8ro psegsUS m2 (mv_prog c2) P)
      (PC2 : d_pc d2 <= d_fe d2)
      (PLO2 : mv_prog c2 + mv_prog_len c2 <= ac_lo F)
      (b0 : N)
      (d3 : DS)
      (EBD : A26D.boundedD SC_IO d2 = (b0, d3))
      (len : Z)
      (BB : len = H_bounded.bounded_val c2 P 32768)
      (c3 : vmc := set_pc c2 (H_u16.u16_pc c2 P))
      (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF3 : vm_wf d3)
      (K23 : PA_model.dkeep d2 d3)
      (PS3 : PA_model.prstep d2 d3)
      (STL2 : stk psegsUS m2 (ac_lo F) (ac_sp F - SU_DS_FRAME))
      (STH2 : stk psegsUS m2 (ac_sp F - SU_DS_FRAME) (ac_sp F))
      (z1 z11 z12 z13 z14 z15 : word)
      (m3 : mem)
      (MU3 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] m2 m3)
      (WM3 : wmono psegsUS m2 m3)
      (MI3 : mem_inv psegsUS m3)
      (V3 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c3)
      (PB3 : u8ro psegsUS m3 (mv_prog c2) P)
      (STL3 : stk psegsUS m3 (ac_lo F) (ac_sp F - SU_DS_FRAME))
      (ESC : Z.of_N SC_IO = 32768)
      (E3P : d_prog d3 = d_prog d2)
      (E3C : d_cfg d3 = d_cfg d2)
      (E3F : d_fe d3 = d_fe d2)
      (E3H : d_h d3 = d_h d2)
      (E3T : d_t d3 = d_t d2)
      (E3A : d_arena d3 = d_arena d2)
      (E3B : d_blocks d3 = d_blocks d2)
      (E3S : d_sched32 d3 = d_sched32 d2)
      (E3N : d_alloc_n d3 = d_alloc_n d2)
      (E3OB : d_out_bytes d3 = d_out_bytes d2)
      (E3OW : d_out_written d3 = d_out_written d2)
      (E3DG : d_digest d3 = d_digest d2)
      (E3TE : d_terse d3 = d_terse d2)
      (MF23 : mf 0 d2 d3)
      (DI3 : dinv d3)
      (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F))
      (DST3 : d_steps d3 = d_steps d2)
      (MC3 : MemInvSUc librep hp F d3 st m3 c3)
      (LA3 LBL3 : list block)
      (V3m : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c3)
      (REL3m : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF3m : vm_wf d3)
      (CH3m : arena_chain psegsUS m3 (mv_arena c3) (d_arena d3) LA3)
      (SCR3 : scratch_ok m3 d3 LA3)
      (HP3 : RHEAP st (ac_lb F ++ LA3 ++ LBL3) m3)
      (CB3 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried)
      (LR3 : librep m3 d3 (pws c3) LA3 LBL3)
      (AEF3 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m3 d3)
      (SO3 : stdout_file m3 (ps_so st))
      (PAY3 : bytes_at psegsUS m3 (ac_pay F) (to_bytes (d_prog d3)))
      (CFG3 : bytes_at psegsUS m3 (ac_cfg F) (to_bytes (d_cfg d3)))
      (IB13 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB23 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F)
      (IB33 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR3 : rw_cells psegsUS m3 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d3)))])
      (UP3 : stdout_ptr_cells m3)
      (UR3 : prelro_cells0 m3)
      (SYS3 : TrampSysStmtSU.sys_cells m3 (zt_sys (d_t d3)))
      (SB3 : sbufs_cellsSU m3)
      (MEMI3 : mem_inv psegsUS m3)
      (ST3m : stk psegsUS m3 (ac_lo F) (ac_sp F))
      (AUX3 : rauxv_ok m3 (ac_ab F))
      (G233 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d3) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d3) g)
      (WFC3 : vmc_wf c3)
      (PRE3 : u8_pre (ac_sp F + SU_V_OFF) c3 P)
      (PPOS3 : 0 < ac_pay F)
      (PTOP3 : ac_pay F + zlength (d_prog d3) <= ATOP)
      (E31 : mv_prog c3 = ac_pay F)
      (E32 : mv_prog_len c3 = zlength (d_prog d3))
      (E33 : mv_pc c3 = d_pc d3)
      (E34 : mv_op_off c3 = d_op_off d3)
      (E35 : mv_frame_end c3 = d_fe d3)
      (EB3 : mv_bits c3 = d_bits d3)
      (ENB3 : mv_nbits c3 = d_nbits d3)
      (P3E : to_bytes (d_prog d3) = P)
      (FOK3 : dsl_flag_spec_r2.flag_ok c3)
      (STlo3 : stk psegsUS m3 (ac_lo F) (ac_sp F - SU_DS_FRAME))
      (SThi3 : stk psegsUS m3 (ac_sp F - SU_DS_FRAME) (ac_sp F))
      (wb : bool := (PA_model.flagD d3).1)
      (FV : Z.b2z wb = dsl_flag_spec_r2.flag_val c3 P)
      (d4 : DS := (PA_model.flagD d3).2)
      (c4 : vmc := dsl_flag_spec_r2.flag_vmc c3 P)
      (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4)
      (WF4 : vm_wf d4)
      (DK4 : PA_model.dkeep d3 d4)
      (MF34 : mf 0 d3 d4)
      (DI4 : dinv d4)
      (y51 y511 y512 y513 : word)
      (m4 : mem)
      (MU4 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F + SU_V_OFF + 576, ac_sp F + SU_V_OFF + 584); (ac_sp F - SU_DS_FRAME - 16, ac_sp F - SU_DS_FRAME)] m3 m4)
      (WM4 : wmono psegsUS m3 m4)
      (MI4 : mem_inv psegsUS m4)
      (V4 : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c4)
      (PB4 : u8ro psegsUS m4 (mv_prog c3) P)
      (STlo4 : stk psegsUS m4 (ac_lo F) (ac_sp F - SU_DS_FRAME))
      (ST4 : stk psegsUS m4 (ac_lo F) (ac_sp F))
      (DST4 : d_steps d4 = d_steps d3)
      (KP : d_prog d4 = d_prog d3)
      (KC : d_cfg d4 = d_cfg d3)
      (KFE : d_fe d4 = d_fe d3)
      (KH : d_h d4 = d_h d3)
      (KT : d_t d4 = d_t d3)
      (KA : d_arena d4 = d_arena d3)
      (KB : d_blocks d4 = d_blocks d3)
      (KS : d_sched32 d4 = d_sched32 d3)
      (KN : d_alloc_n d4 = d_alloc_n d3)
      (KOB : d_out_bytes d4 = d_out_bytes d3)
      (KOW : d_out_written d4 = d_out_written d3)
      (KDG : d_digest d4 = d_digest d3)
      (KTE : d_terse d4 = d_terse d3)
      (MC4 : MemInvSUc librep hp F d4 st m4 c4)
      (SV4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv))
      (LOC4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME) [CB 248 loc])
      (PRA23 : presSU F (winArmSU F) m2 m3)
      (PRA34 : presSU F (winArmSU F) m3 m4)
      (PRA4 : presSU F (winArmSU F) m m4)
      (MFA : arm_frame d d4)
      (PNZ : pv ≠ 0)
      (PVE : pv = nthN slot (pws c) 0)
      (LA4 LBL4 : list block)
      (NL4 : MemInvSUcNL hp F d4 st m4 c4 LA4 LBL4 (Z_to_bv 64 (zt_errno (d_t d4))))
      (LR4 : librep m4 d4 (pws c4) LA4 LBL4)
      (V4n : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c4)
      (REL4n : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4)
      (WF4n : vm_wf d4)
      (CH4n : arena_chain psegsUS m4 (mv_arena c4) (d_arena d4) LA4)
      (SCR4 : scratch_ok m4 d4 LA4)
      (HP4 : RHEAP st (ac_lb F ++ LA4 ++ LBL4) m4)
      (BRK4 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried)
      (AEF4 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m4 d4)
      (SO4 : stdout_file m4 (ps_so st))
      (PAY4 : bytes_at psegsUS m4 (ac_pay F) (to_bytes (d_prog d4)))
      (CFG4 : bytes_at psegsUS m4 (ac_cfg F) (to_bytes (d_cfg d4)))
      (IB14 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB24 : ac_cfg F + zlength (d_cfg d4) <= ac_pay F)
      (IB34 : ac_pay F + zlength (d_prog d4) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR4 : rw_cells psegsUS m4 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d4)))])
      (UP4 : stdout_ptr_cells m4)
      (UR4 : prelro_cells0 m4)
      (SYS4 : TrampSysStmtSU.sys_cells m4 (zt_sys (d_t d4)))
      (SB4 : sbufs_cellsSU m4)
      (MEMI4 : mem_inv psegsUS m4)
      (ST4n : stk psegsUS m4 (ac_lo F) (ac_sp F))
      (AUX4 : rauxv_ok m4 (ac_ab F))
      (GZB4 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d4) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d4) g)
      (KE : ∀ e : handle zobj, In e (d_h d4) → (h_kind e = K_DEF ↔ ∃ (z : zstrm) (ds : deflate_state), h_p e = Some (ZO_def z ds)) ∧ (h_kind e = K_INF ↔ ∃ (z : zstrm) (st : inflate_state), h_p e = Some (ZO_inf z st)) ∧ (h_kind e = 0 → h_p e = None) ∧ (∃ pv : Z, hp (h_p e) pv ∧ 0 <= pv < 2 ^ 64) ∧ (h_kind e = K_RAW ↔ ∃ bs : list Z, h_p e = Some (ZO_raw bs)) ∧ (h_kind e = K_ZBUF ↔ ∃ bs : list Z, h_p e = Some (ZO_zbuf bs)) ∧ (h_kind e = K_GZ ↔ ∃ g : GzStateS.gzst, h_p e = Some (ZO_gz g)) ∧ (h_kind e = K_FD ↔ ∃ fd : Z, h_p e = Some (ZO_fd fd)))
      (KG : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d4) h_empty) = Some (ZO_gz g) → GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (d_blocks d4) LBL4) (nthN i (pws c4) 0) g)
      (DH2 : d_h d2 = d_h d)
      (DT2 : d_t d2 = d_t d)
      (DB2 : d_blocks d2 = d_blocks d)
      (DN2 : d_alloc_n d2 = d_alloc_n d)
      (DO2 : d_out_bytes d2 = d_out_bytes d)
      (DS2 : d_steps d2 = d_steps d)
      (DH4 : d_h d4 = d_h d)
      (DT4 : d_t d4 = d_t d)
      (DB4 : d_blocks d4 = d_blocks d)
      (AN4 : d_alloc_n d4 = d_alloc_n d)
      (DO4 : d_out_bytes d4 = d_out_bytes d)
      (DS4 : d_steps d4 = d_steps d)
      (MH4 : mv_h c4 = mv_h c)
      (PWS4 : pws c4 = pws c)
      (EIN : In e (d_h d4))
      (KGZ : h_kind e = K_GZ ↔ ∃ g : GzStateS.gzst, h_p e = Some (ZO_gz g))
      (g : GzStateS.gzst)
      (HPG : h_p e = Some (ZO_gz g))
      (HPG4 : h_p (nthN slot (d_h d4) h_empty) = Some (ZO_gz g))
      (HPGd : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g))
      (GHI : GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (d_blocks d4) LBL4) pv g)
      (LENR : 0 <= len <= 32768)
      (HREP : GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m4 (LibBlkMap.bmap (d_blocks d4) LBL4) pv g)
      (HHI : GzStateS.gz_mode g = GzStateS.GZ_READ → OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC m4 (LibBlkMap.bmap (d_blocks d4) LBL4) pv g)
      (HIH : GzStateS.gz_mode g = GzStateS.GZ_WRITE → GzStateS.gz_have g = 0 ∧ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (d_blocks d4) LBL4) pv g)
      (PBK4 : Permutation (map fst (d_blocks d4)) (Spec.DslSpec.LibInvD.slots_blks (d_h d4)))
      (LBR4 : LibBlkMap.lbl_rel (d_blocks d4) LBL4)
      (ND4 : List.NoDup (map fst (d_blocks d4)))
      (NB4 : List.NoDup (map blk_id LBL4))
      (GIH : GzStateP.gz_in_heap (LibBlkMap.bmap (d_blocks d4) LBL4) g ((ac_lb F ++ LA4) ++ LBL4))
      (GND : List.NoDup (GzStateS.gz_blks g))
      (SW4 : SysState.sys_wf (zt_sys (d_t d4)))
      (LOC4X : GzLocaleP.LOCALE_OK psegsUS m4 (Z_to_bv 64 RATP))
      (RAE : bv_unsigned (Z_to_bv 64 S39_RET_READ) mod 2 = 0)
      (GRC : GzCloseS.GZCLOSE_STACK_S <= ARM_STACK_SU)
      (SCIO_LO : SU_SC_IO + 32769 <= ac_lo F)
      (KPOS : 0 <= SU_SC_IO ∧ 0 <= ARM_STACK_SU ∧ 0 <= SU_TR_FRAME ∧ 0 <= SU_DS_FRAME)
      (WA4 : 0 <= d_alloc_n d4 < 2 ^ 31)
      (ENT : GzRdDinvS.rd_entry g)
      (j : Z)
      (RUN : GzRunFacts.gz_runL GzRdRun39.GZREAD_RUN_TICKS j ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (λ G : Type, GzReadFuel.rd_look StrError.strerror_m) (λ G : Type, GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g) (GzStateS.gz_blks g) (λ (r : Z * list Z * GzStateS.gzst) (kept : list N), Permutation (GzStateS.gz_blks r.2) kept ∧ (List.NoDup kept → GzCloseRunS.gzclose_ok r.2)))
      (ga1 : Z * list Z * GzStateS.gzst)
      (gs1 : ZHooksS.zgS)
      (es1 : list ZHooksD.zev)
      (RR1 : GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (λ G : Type, GzReadFuel.rd_look StrError.strerror_m) (λ G : Type, GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) (ZHooksS.hooksS ZHooksD.G0) GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g (ZHooksS.gs0 d4) = Prog.MRet (ga1, gs1))
      (LG1 : ZHooksS.gs_log gs1 = rev es1 ++ ZHooksS.gs_log (ZHooksS.gs0 d4))
      (SC1 : ZHooksS.gs_sched32 gs1 = ZHooksS.gs_sched32 (ZHooksS.gs0 d4))
      (CF1 : ZHooksS.gs_cfg gs1 = ZHooksS.gs_cfg (ZHooksS.gs0 d4))
      (EV1 : GzRunS.gz_events_ok (ZHooksS.gs_tick (ZHooksS.gs0 d4)) (GzStateS.gz_blks g) [] es1)
      (TK1 : ZHooksS.gs_tick gs1 = GzRunFacts.gz_tick_end (ZHooksS.gs_tick (ZHooksS.gs0 d4)) es1)
      (NT1 : Z.of_nat (GzRunS.gz_ntick es1) <= GzRdRun39.GZREAD_RUN_TICKS)
      (RQ1 : Forall ZLiftFacts.req_okT es1)
      (PK1 : GzRunS.gz_peak 0 es1 <= j)
      (SW1 : SysState.sys_wf (ZHooksS.gs_sys gs1))
      (REL1 : Permutation (GzStateS.gz_blks ga1.2) (GzRunS.gz_kept (GzStateS.gz_blks g) es1) ∧ (List.NoDup (GzRunS.gz_kept (GzStateS.gz_blks g) es1) → GzCloseRunS.gzclose_ok ga1.2))
      (ERRD4 : - 2 ^ 31 <= zt_errno (d_t d4) < 2 ^ 31)
      (PTR : 0 < pv ∧ pv mod 8 = 0)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + 64 < 2 ^ 31)
      (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62)
      (MR : GzStateS.gz_mode g = GzStateS.GZ_READ),
      implM psegsUS ((' (r, bytes, g') <- ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g);; ZArmsGen.hstore slot K_GZ (ZO_gz g') (h_n e);;; znote ps_so set_so_ps (s (String.String (Ascii.Ascii true true true false false true true false) (String.String (Ascii.Ascii false true false true true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))) ++ udecZ len ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ r ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (GzqS.gz_errnum g') ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (GzqS.gzeof_m g') ++ [10]);;; (if 0 <? r then zreport ps_so set_so_ps (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true false false false false true true false) String.EmptyString))))))) 0 bytes;;; (if wb then ZArmsD.keepD raw_malloc raw_free K_RAW bytes else ret ()) else ret ());;; ret (if r <? 0 then DSL_LIBERR else DSL_OK)) d4) st (arm_postSU librep hp F 39 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) (MS (mkR (Z_to_bv 64 S39_RET_READ) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 2) (Z_to_bv 64 pv) (Z_to_bv 64 S39_SCIO) (Z_to_bv 64 len) y513 z14 z15 a6 a7 (Z_to_bv 64 (Z.b2z wb)) (Z_to_bv 64 len) (Z_to_bv 64 pv) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrUS.f_gzread) fc None m4 (seg_rom psegsUS)).
  Proof using GZCLOSE_STACK_SU GZEA GZR GZRD_LE GZREADX_DEPTH_SU GZS0 GZS_LE HPUT KEEP_IO KFILE KILLS LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_REFILE_GZ LR_VM LR_ZTINV NOTE REPORT hp librep.
    intros F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM FSZ GR XK FS39 SAO A16 ALO ARS ATR AB47 INB PKC slot e y1 y11 y12 y13 y14 y15 m2 d2 c2 MC2 pv A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 MF2 DI2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 LR2 AEF2 SO2 P PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 G232 WFC2 PRE2 PPOS2 PTOP2 E21 E22 E23 E24 E25 PB2 PC2 PLO2 b0 d3 EBD len BB c3 REL3 WF3 K23 PS3 STL2 STH2 z1 z11 z12 z13 z14 z15 m3 MU3 WM3 MI3 V3 PB3 STL3 ESC E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE MF23 DI3 ST3 DST3 MC3 LA3 LBL3 V3m REL3m WF3m CH3m SCR3 HP3 CB3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3m AUX3 G233 WFC3 PRE3 PPOS3 PTOP3 E31 E32 E33 E34 E35 EB3 ENB3 P3E FOK3 STlo3 SThi3 wb FV d4 c4 REL4 WF4 DK4 MF34 DI4 y51 y511 y512 y513 m4 MU4 WM4 MI4 V4 PB4 STlo4 ST4 DST4 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE MC4 SV4 LOC4 PRA23 PRA34 PRA4 MFA PNZ PVE LA4 LBL4 NL4 LR4 V4n REL4n WF4n CH4n SCR4 HP4 BRK4 AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 MEMI4 ST4n AUX4 GZB4 KE KG DH2 DT2 DB2 DN2 DO2 DS2 DH4 DT4 DB4 AN4 DO4 DS4 MH4 PWS4 EIN KGZ g HPG HPG4 HPGd GHI LENR HREP HHI HIH PBK4 LBR4 ND4 NB4 GIH GND SW4 LOC4X RAE GRC SCIO_LO KPOS WA4 ENT j RUN ga1 gs1 es1 RR1 LG1 SC1 CF1 EV1 TK1 NT1 RQ1 PK1 SW1 REL1 ERRD4 PTR RM1 RM2 RM3 MR.
        destruct (HHI MR) as (RH & RWQ & RUI & RWB & RCP0x).
         
        assert (RCP0 : GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
          by (lazymatch type of RCP0x with _ /\ _ => exact (proj1 RCP0x) | _ => exact RCP0x end).
        clear RCP0x.
        assert (BND : GzBoundS.gz_bndU g).
        { assert (STP : 0 <= d_steps d - 1 <= GzBoundS.GZ_STEPS_MAX).
          { pose proof (di_wf _ DI) as WFd. pose proof (vw_steps _ WFd) as STV1. pose proof (vw_budget _ WFd) as STV2.
            pose proof (vw_step_max _ WFd) as STV3. pose proof GR as (STV0 & _).
            unfold GzBoundS.GZ_STEPS_MAX. clear - STV0 STV1 STV2 STV3. lia. }
          pose proof GR as (_ & GSR).
          exact (GzBoundS_proof.gz_runU_bnd _ g STP (GSR slot g SL HPGd)). }
        assert (RDF4 : SysState.desc_of (zt_sys (d_t d4)) (GzStateS.gz_fd g) <> None ->
                       SysState.s_size (zt_sys (d_t d4)) <= GzReadM.GZ_RD_FILE_MAX).
        { intros D. rewrite DT4 in D |- *. exact (GzArmRdF2.rd_f2_of_guard _ (GzStateS.gz_fd g) FS39 SAO D). }
        assert (RDW : GzReadRun.gz_rdW g) by exact (conj RWB (conj RWQ RUI)).
        assert (MSGOK : GzReadRun.gz_msgok g).
        { intros EM. destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            _ & _ & _ & _ & _ & _ & _ & (_ & _ & MOK & _) & _).
          unfold GzStateP.msg_ok in MOK. destruct (GzStateS.gz_msg g) as [|b s]; [reflexivity|].
          destruct MOK as (NE & _). contradiction (NE EM). }
        assert (SCB : 0 < S39_SCIO /\ AddrUS.img_lo <= S39_SCIO /\ S39_SCIO + 32769 <= AddrUS.img_hi) by (unfold S39_SCIO; lia).
        assert (A1E : bv_unsigned (Z_to_bv 64 S39_SCIO) = S39_SCIO)
          by (rewrite unsigned_lit; [reflexivity| unfold S39_SCIO; lia]).
        assert (A2E : bv_unsigned (Z_to_bv 64 len) mod 4294967296 = len)
          by (rewrite unsigned_lit by lia; apply Z.mod_small; lia).
        assert (LENM : 0 <= len <= GzReadM.GZ_RD_LEN_MAX) by (unfold GzReadM.GZ_RD_LEN_MAX; lia).
        pose proof (GZR pv g (Z_to_bv 64 S39_SCIO) (Z_to_bv 64 len) S39_SCIO len A1E A2E (eq_sym (sx32_small len ltac:(lia))) LENM
                      GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) (le_n _) (le_n _)) as CT.
        unfold GzReadPW2.rd_contractBKD, GzReadPW2.rdo_contractBKD in CT.
        assert (RMT : d_alloc_n d4 + GzReadPW2.GZREADX_TICKS_W < 2^31).
        { unfold GzReadPW2.GZREADX_TICKS_W. rewrite AN4. clear - RM2 WA4. lia. }
        pose proof (@GzArmCallSU.minv_gz_call_pre_roomU rc librep hp F d4 st m4 c4 LA4 LBL4 (ac_sp F - SU_DS_FRAME)
                      GZREADX_DEPTH_SU GzReadPW2.GZREADX_TICKS_W (Z_to_bv 64 S39_RET_READ) fc
                      AOK NL4 LR4 LR_BLKS DI4 RMT) as PRE0.
        eapply implMD_bind.
        { eapply (ZliftSRefileP.zliftS_refile raw_malloc raw_free psegsUS _ ZHooksD.G0 _ snd
                    (fun r kept => Permutation (GzStateS.gz_blks (snd r)) kept
                                   /\ (List.NoDup kept -> GzCloseRunS.gzclose_ok (snd r)))
                    GzRdRun39.GZREAD_RUN_TICKS j d4 slot g st).
          - exact RUN.
          - intros a kept PK. exact (proj1 PK).
          - exact SW4.
          - exact HPG4.
          - exact PBK4.
          - exact ND4.
          - pose proof (di_ids _ DI4) as [X _]. exact X.
          - lia.
          - unfold GzRdRun39.GZREAD_RUN_TICKS. lia.
          - eapply (ZliftSExitErrnoP.zliftS_exit_implM_errno psegsUS _ ZHooksD.G0 _ d4 ga1 gs1 st); [exact RR1|].
            assert (TKW : 0 <= GzReadPW2.GZREADX_TICKS_W <= ARM_TICKS_MAX)
              by (unfold GzReadPW2.GZREADX_TICKS_W, ARM_TICKS_MAX; lia).
            assert (DLO : ac_lo F + GZREADX_DEPTH_SU <= ac_sp F - SU_DS_FRAME) by (clear - GZRD_LE ARS; lia).
            assert (DHI : ac_sp F - SU_DS_FRAME <= GzArmCallSU.gzarm_spU F) by (unfold GzArmCallSU.gzarm_spU; lia).
            assert (SPD16 : (ac_sp F - SU_DS_FRAME) mod 16 = 0) by (unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia).
            destruct SB4 as ((io & IO4) & _).
            assert (LN : (Z.to_nat len <= 32769)%nat).
            { change 32769%nat with (Z.to_nat 32769). apply Z2Nat.inj_le; clear - LENR; lia. }
            pose proof (WriteKitP.rw_cells_CB_split2 psegsUS m4 SU_SC_IO 32769 io (Z.to_nat len) LN IO4) as (IOW & _).
            eapply CT;
              [ split; [rewrite unsigned_lit; [reflexivity| lia]| split; reflexivity]
              | apply PRE0; [ exact (proj1 GZRD_LE) | exact DLO | exact DHI | exact SPD16 | exact TKW | exact RAE | exact FRM
                            | exact LOC4X ]
              | exact HREP | exact GIH
              | exact (conj (PTR : GzHandleSU.gz_ptrU pv) (conj RH (conj RWQ (conj RUI (conj MSGOK (conj RWB
                         (conj RCP0 (conj (GZEA _ _ _ _ GHI MR)
                         (conj BND (GZS0 _ _ _ _ GHI MR))))))))))
              | exact (conj RDF4 (conj SW4 ERRD4)) | | |].
            * 

              assert (PVR : pv + 248 <= ATOP /\ (pv + 248 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv)).
              { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                                  (k & Hk & HA & Hn) & _).
                pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KIN.
                pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4
                              ltac:(apply in_or_app; right; apply in_or_app; right; exact KIN)) as (_ & _ & _ & R4 & R5).
                clear - HA Hn R4 R5. lia. }
              split; [rewrite (unsigned_lit RATP) by (unfold RATP; lia); unfold RATP; first [ reflexivity | (vm_compute; reflexivity) ]|].
              split; [split|split].
              -- exists (firstn (Z.to_nat len) io). exact IOW.
              -- intros a Ha. unfold GzReadP.in_buf in Ha. split.
                 ++ intros GF. destruct GF as [Ha2|(bx & k & Hb & Hbs & Hk & Ha2)].
                    ** unfold S39_SCIO in *. clear - Ha Ha2 PVR SCB LENR. lia.
                    ** pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KIN.
                       pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4
                                     ltac:(apply in_or_app; right; apply in_or_app; right; exact KIN)) as (_ & _ & _ & R4 & R5).
                       unfold S39_SCIO in *. clear - Ha Ha2 R5 SCB LENR. lia.
                 ++ unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepSU.sched_fpSU, PAEF_BLOCK, PAEF_EXT.
                    rewrite (unsigned_lit RATP) by (unfold RATP; lia).
                    unfold RATP, S39_SCIO in *. clear - Ha LENR. lia.
              -- intros a Ha. rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP, S39_SCIO in *. clear - Ha LENR. lia.
              -- split; [exact (proj1 SCB)| exact (prelro_sc_io39U len ltac:(clear - LENR; lia))].
            *  
              intros a Ha. unfold GzReadP.in_buf in Ha. change S39_SCIO with SU_SC_IO in Ha.
              assert (SPDR : 0 <= ac_sp F - SU_DS_FRAME < 2^64) by (clear - KPOS SCIO_LO ARS ATR AB47; lia).
              rewrite (unsigned_lit (ac_sp F - SU_DS_FRAME)) by exact SPDR.
              split; [left; clear - Ha LENR SCIO_LO DLO; lia| clear - Ha LENR SCIO_LO KPOS ARS ATR; lia].
            *  
              intros a Ha. unfold GzReadP.in_buf in Ha. right; left. split; [unfold S39_SCIO in *; clear - Ha LENR; lia|].
              unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, S39_SCIO in *. clear - Ha LENR. lia. }
         
        cbv beta. intros [[r1 bytes1] g1] d5 st5 ms5 ((POST & ER1 & ZX & TK & SO & EE5) & RF).
        destruct POST as (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & FR5 & fc5 & m5 & LBL5 & -> &
                          GPOST & LK5 & QP).
        cbn [fst snd] in ER1, ZX, TK, SO, EE5, RF, QP. subst ga1.
        destruct QP as (GIH5 & BKP5 & ((GREP5 & GRH5) & GWQ5 & GUI5 & GCP5) & BB5 & MK5 & (junk5 & WIN5)).
        cbv beta in RR1.
        pose proof (GzReadRunLenC.gzread_resL _ _ len g (ZHooksS.gs0 d4) r1 bytes1 g1 gs1 (conj RH MSGOK) RDW SW4 LENM RR1)
          as (RL1 & RL2 & RL3).
        

        assert (GBOK : GzStateS.gz_bytes_ok g)
          by (destruct HREP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                                _ & _ & _ & _ & _ & _ & GRG & _);
              exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBytesS.gz_ranges_bytes g GRG)).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A40_bytes.rb_entry40 g ENT GBOK RH) as RB4.
        assert (IB4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBytesLC.Ib (ZHooksS.gs0 d4))
          by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBytesLC.Ib; destruct SW4 as (_ & IBY & _); exact IBY).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.Arm39Facts.gzread_bytes39 g len (ZHooksS.gs0 d4) r1 bytes1
                      g1 gs1 RB4 IB4 RR1) as RL4.
        assert (R1R : - 2 ^ 31 <= r1 < 2 ^ 31).
        { destruct (Z_lt_ge_dec 0 r1) as [H|H]; [rewrite (RL2 H); clear - RL3 LENR; lia| clear - RL1 H; lia]. }
         
        assert (ERR5R : - 2^31 <= DslZlibS.zt_errno (d_t d5) < 2^31).
        { rewrite EE5.
          apply (GzRdErrno.gzread_errno ZHooksD.G0 GzReadM.GZ_RD_FUEL GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)
                   GzReadM.GZ_RD_FUEL len g (ZHooksS.gs0 d4) (r1, bytes1, g1) gs1); [| exact RR1].
          unfold GzRdErrno.erange. cbn [ZHooksS.gs_errno ZHooksS.gs0]. exact ERRD4. }
        assert (NTB : 0 <= Z.of_nat (GzRunS.gz_ntick es1) <= 9) by (unfold GzRdRun39.GZREAD_RUN_TICKS in NT1; lia).
        assert (TKE : d_alloc_n d5 = d_alloc_n d4 + Z.of_nat (GzRunS.gz_ntick es1)).
        { rewrite TK, TK1. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq; clear - WA4 AN4 RM2 NTB; lia. }
        assert (TKR : 0 <= d_alloc_n d5 < 2^31) by (rewrite TKE; clear - WA4 AN4 RM2 NTB; lia).
        assert (XIN : forall a, (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d4) LBL4) pv g a \/ GzReadP.in_buf S39_SCIO len a) ->
                        in_block LBL4 a \/ (SU_SC_IO <= a < SU_SC_IO + len)).
        { intros a [[Ha|(bx & k & _ & _ & Hk & Hr)]|Hb].
          - left. destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                              (k & Hk & HA & Hn) & _).
            exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| clear - Ha HA Hn; lia].
          - left. exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact Hr].
          - right. exact Hb. }
        assert (SPA : ac_lo F <= ac_sp F - SU_DS_FRAME <= GzArmCallSU.gzarm_spU F)
          by (unfold GzArmCallSU.gzarm_spU; clear - KPOS ARS; lia).
        pose proof (@GzArmCallBufSU.minv_of_gz_call_post_bufU rc hp F d4 d5 st st5 m4 m5 c4 LA4 LBL4 LBL5 _ (ac_sp F - SU_DS_FRAME)
                      fc5 len AOK SPA NL4 GPOST XIN ltac:(lia) (ex_intro _ junk5 WIN5) ZX TKR SO)
          as (NL5 & PRA5 & MAG5 & FC5 & ND5 & IDS5).
         
        unfold ZArmsGen.hstore.
        apply PA_fr_lib.implMD_modify_bind. cbv beta.
        set (HE6 := {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n e |} : handle DslZlibS.zobj).
        set (d6 := sd_h d5 (set_nthN slot (d_h d5) HE6)).
        pose proof RF as (Fr & nb & INC & DB & DH5 & PERM5 & ND5' & NBF).
        pose proof GPOST as (DP5 & XP5 & NDB5 & IDB5).
        pose proof DP5 as (MI5 & STK5 & RAUX5 & RH5 & LBR5 & RP5 & SYS5 & ERR5 & SCH5 & KL5).
        assert (NB5 : List.NoDup (map blk_id LBL5)).
        { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH5) as NDA.
          rewrite !map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
        destruct (ZliftSRefileP.refile_lbl d4 d5 Fr nb LBL4 LBL5 DB LBR4 LBR5 ND4 NDB5 NB5 LK5) as (NL & ELBL & LRNL).
        assert (SELF4 : GzStateP.blk_is (LibBlkMap.bmap (d_blocks d4) LBL4) (GzStateS.gz_self g) pv 248).
        { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            SB & _). exact SB. }
        destruct (@GzRefileMachBufSU.refile_mach_bufU rc hp F d4 d5 st st5 m4 m5 c4 LA4 LBL4 LBL5 (ac_sp F - SU_DS_FRAME) fc5 slot g g1
                    GzRdRun39.GZREAD_RUN_TICKS len AOK SPA NL4 GPOST ltac:(lia) SL HPG4 SELF4 PBK4 ND4 LBR4 RF) as (M2 & M3).
         
        assert (GM1 : GzStateS.gz_mode g1 = GzStateS.gz_mode g) by (destruct GRH5 as (M1 & _); rewrite M1, MR; reflexivity).
        assert (HINV6 : GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC
                          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m5 (LibBlkMap.bmap (d_blocks d6) LBL5) pv g1).
        { change (d_blocks d6) with (d_blocks d5).
          split; [exact GREP5|]. split.
          - intros _. split; [exact GRH5|].
            pose proof (gzread_rdWB39U g len (ZHooksS.gs0 d4) r1 bytes1 g1 gs1 (conj RH MSGOK) RDW LENM SW4 RR1) as WB1.
            

            assert (SZ1 : GzStateS.gz_size g1 = 0 -> GzStateS.gz_how g1 = GzStateS.LOOK /\ GzStateS.gz_again g1 = 0).
            { exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadSzPf.gzread_sz ZHooksD.G0 GzReadM.GZ_RD_FUEL
                              GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g (GZS0 _ _ _ _ GHI MR)
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadSzPf.rhinv_want g RH)
                              (ZHooksS.gs0 d4) (r1, bytes1, g1) gs1 RR1)). }
            assert (EA1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzEAKeepLoad.gz_ea g1).
            { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzEAKeepLoad.gzread_m_ear GzStateS.GZ_READ
                        StrError.strerror_m GzReadM.GZ_RD_FUEL (ZHooksS.hooksS ZHooksD.G0) GzReadM.GZ_RD_FUEL
                        (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g (ZHooksS.gs0 d4) (r1, bytes1, g1) gs1 _ RR1 _).
              - intros _. exact (GZEA _ _ _ _ GHI MR).
              - cbn [snd]. rewrite GM1. exact MR. }
            first [ exact (conj GWQ5 (conj GUI5 (conj WB1 (conj GCP5 (conj SZ1 EA1)))))
                  | exact (conj GWQ5 (conj GUI5 (conj WB1 GCP5))) ].
          - intros MW. exfalso. rewrite GM1, MR in MW. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in MW. lia. }
        pose proof (f_equal d_t ZX) as DT5. pose proof (f_equal d_arena ZX) as DA5. pose proof (f_equal d_h ZX) as DHX.
        cbn in DT5, DA5, DHX.
         
        assert (ZT6 : ZtInvU.ztinv d6).
        { pose proof (LR_ZTINV _ _ _ _ _ LR4) as Z4.
          pose proof (ztinv_t39U d4 (zt_sys (d_t d5)) (zt_errno (d_t d5)) Z4 ERR5R) as Z4t.
          apply (HStoreKitSU.ztinv_refile37U _ d6 slot HE6 Z4t).
          - unfold d6. cbn [d_t sd_h sd_t]. exact DT5.
          - unfold d6. cbn [d_h sd_h sd_t]. rewrite DHX. reflexivity.
          - intros z ds H. discriminate H.
          - intros z st0 H. discriminate H.
          - intros g0 Hp. unfold HE6 in Hp |- *. cbn [h_p h_n] in Hp |- *. injection Hp as Eg0. subst g0.
            rewrite GM1.
             
            assert (SM4 : ZtInvU.GZ_SLOT_MODE d4).
            { unfold ZtInvU.ztinv in Z4.
              first [ (destruct Z4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SM & _); exact SM)
                    | (destruct Z4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SM); exact SM) ]. }
            destruct (SM4 e g EIN HPG) as [[M N]|[M N]]; [left | right]; (split; [exact M | exact N]). }
        assert (EN : nthN slot (d_h d4) h_empty = e) by (rewrite DH4; symmetry; exact EE).
         
        assert (LR6 : librep m5 d6 (pws c4) LA4 LBL5).
        { refine (LR_REFILE_GZ m4 m5 d4 d6 (pws c4) LA4 LBL4 LBL5 slot g g1 (zt_sys (d_t d5)) (zt_errno (d_t d5)) Fr nb NL
                    LR4 SL _ _ _ _ INC DB ELBL LRNL ND4 NDB5 _ ZT6 HINV6 M2 M3).
          - exact HPG4.
          - unfold d6. cbn [d_h sd_h]. rewrite DHX, EN. reflexivity.
          - unfold d6. cbn [d_t sd_h]. exact DT5.
          - unfold d6. cbn [d_arena sd_h]. exact DA5.
          - unfold d6. cbn [d_h d_blocks sd_h]. rewrite DHX.
            unfold ZliftSRefileP.gz_refile_h in PERM5. rewrite EN in PERM5. exact PERM5. }
         
        pose proof NL5 as (V5 & REL5 & WF5 & _).
        pose proof WF5 as WF50. destruct WF50 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL5 WH5 _ _ _ _].
        assert (EIN5 : In e (d_h d5)) by (rewrite DHX; exact EIN).
        assert (HSR5 : hs_rel hp (d_h d5) (mv_h c4)).
        { pose proof REL5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                              & _ & _ & H & _). exact H. }
        set (HS6 := set_nthN slot (d_h d5) HE6).
        assert (HSR6 : hs_rel hp HS6 (mv_h c4)).
        { unfold HS6. rewrite set_nthN_set_nth. apply (HStoreKitSU.hs_rel_set_nth37U hp _ _ _ HE6 h_empty HSR5).
          intros [[k p] n] HR. rewrite <- nthN_nth, DHX, EN in HR. unfold HE6. cbn in HR |- *.
          destruct HR as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ4.
          split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; clear - PNZ4 Hp; lia|]. split; [exact Hp | exact Hn]. }
        assert (WF6 : vm_wf (sd_h d5 HS6)).
        { apply HStoreKitSU.vm_wf_sd_h37U; [exact WF5 | unfold HS6; rewrite length_set_nthN; exact WHL5 |].
          unfold HS6. rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact WH5 |].
          pose proof (proj1 (Forall_forall _ _) WH5 e EIN5) as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE6.
          cbn [h_kind h_n]. rewrite <- HK. split; [exact W1 | exact W2]. }
         
        assert (GR6 : forall i g0, (i < 16)%N -> h_p (nthN i HS6 h_empty) = Some (ZO_gz g0) ->
                        GzBoundS.gz_runU (d_steps (sd_h d5 HS6)) g0).
        { assert (ST6 : d_steps (sd_h d5 HS6) = d_steps d4).
          { change (d_steps (sd_h d5 HS6)) with (d_steps d5).
            destruct (zlift_exit_fields39 d4 d5 ZX) as (_ & _ & XS5 & _). exact XS5. }
          rewrite ST6. unfold HS6. rewrite DHX.
          apply (runU_set39 (d_h d4) slot HE6 (d_steps d4) (minvc_runU39 _ _ _ _ _ MC4)).
          intros g0 Hp. unfold HE6 in Hp. cbn [h_p] in Hp. injection Hp as <-.
          pose proof GR as (GS1 & GSR).
          destruct (gzread_rstep39U g len (ZHooksS.gs0 d4) r1 bytes1 g1 gs1 RH MSGOK RDW RCP0
                      BND SW4 RDF4 LENM RR1) as (LW1 & SM1).
          pose proof (GzBoundS_proof.gz_runU_step (d_steps d - 1) g g1 ltac:(lia) (GSR slot g SL HPGd) LW1 SM1) as RU.
          rewrite DS4. replace (d_steps d) with (d_steps d - 1 + 1) by lia. exact RU. }
        pose proof (HStoreKitSU.minvnl_hstore37U hp F d5 HS6 st5 m5 m5 c4 LA4 LBL5 _ [] AOK NL5 (munch_refl [] m5)
                      (wmono_refl psegsUS m5) MI5 (Forall_nil _) (HStoreKitSU.vm_rel_sd_h37U _ _ _ _ _ _ REL5 HSR6) WF6 GR6) as NL6.
        change (sd_h d5 HS6) with d6 in NL6.
        assert (MC6 : MemInvSUc librep hp F d6 st5 m5 c4)
          by (apply MemInvSUc_NL; exists LA4, LBL5; split; [exact NL6 | exact LR6]).
         
        rewrite (ret_pc_even S39_RET_READ) by (unfold S39_RET_READ; cbn; lia).
        pose proof (GzqRepCellsP.gzrep_gzeof_cells psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m5 _ pv g1 GREP5 P0) as GC5.
        pose proof (GzqRepCellsP.gzrep_bounds psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m5 _ pv g1 GREP5) as (_ & _ & GR5).
        destruct (gzrep_gzerror_cells39 psegsUS _ _ m5 _ pv g1 GREP5 ltac:(lia)) as (msg & GE).
         
        assert (LOC5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
        { eapply (DrvAgree.rw_cells_magree psegsUS _ m4 m5); [exact MAG5| exact LOC4|].
          cbn [cells_size csize]. intros a Ha. lia. }
        destruct (locals_C4_39 psegsUS m5 _ loc LOC5) as (lx & ly & lw & Llx & Lly & SPL5).
        assert (CW5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + 128) [C4 lw]).
        { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m5 _ _ 1 1 SPL5) as X. cbn in X. exact X. }
         
        assert (PVR : pv + 248 <= ac_sp F - SU_DS_FRAME + 128 /\ (pv + 248 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv)).
        { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            (k & Hk & HA & Hn) & _).
          pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KIN.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4
                        ltac:(apply in_or_app; right; apply in_or_app; right; exact KIN)) as (R1 & R2 & R3 & R4 & R5).
          pose proof (@ATOP_lo rc) as ATL.
          clear - HA Hn R1 R2 R3 R4 R5 ATL ALO ARS KPOS. lia. }
        apply PA_fr_lib.implM_prefix'.
        eapply (ss39_s4 _ _ (ac_sp F - SU_DS_FRAME) lw m5 FR5 fc5); [exact CW5| exact MI5|].
        intros m6 CQ6 MU6 WM6 MI6.
        assert (GEC6 : GzqLeaf.gzerror_cells psegsUS m6 pv (GzStateS.gz_mode g1) (GzStateS.gz_err g1) msg).
        { destruct GE as (G1 & G2 & G3 & G4 & G5 & C1 & C2 & C3).
          split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|]. split; [exact G5|].
          split; [eapply (rw_cells_transport psegsUS); [exact C1| exact MU6| exact WM6| cbn [disjoint_from cells_size csize]; lia]|].
          split; [eapply (rw_cells_transport psegsUS); [exact C2| exact MU6| exact WM6| cbn [disjoint_from cells_size csize]; lia]|].
          eapply (rw_cells_transport psegsUS); [exact C3| exact MU6| exact WM6| cbn [disjoint_from cells_size csize]; lia]. }
        assert (MODE1 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g1) = true) by (rewrite GM1, MR; reflexivity).
        eapply (GzqLeafPfU.gzerror_stmtSU_proof _ pv (ac_sp F - SU_DS_FRAME + 128) (GzStateS.gz_mode g1) (GzStateS.gz_err g1) msg
                  m6 FR5 fc5).
        { exact MI6. }
        { right. split; [exact GEC6| unfold GzHandleSU.gz_ptrU; exact PTR]. }
        { right. pose proof ATOP_lo as ATL. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
          split; [clear - KPOS ALO ARS SCIO_LO; lia|].
          split; [clear - KPOS ALO ARS ATR AB47; lia|].
          split; [clear - A16; unfold SU_DS_FRAME in *; Z.div_mod_to_equations; lia|].
          split; [exists (Z_to_bv 64 0); exact CQ6| right; clear - PVR; lia]. }
        { intros e11 e12 e13 NS. exfalso. unfold GzqLeaf.gzerror_stores in NS. rewrite MODE1 in NS.
          rewrite (proj2 (Z.eqb_neq pv 0)) in NS by (clear - PTR; lia).
          rewrite (proj2 (Z.eqb_neq (ac_sp F - SU_DS_FRAME + 128) 0)) in NS by (clear - PVR PTR; lia).
          cbn in NS. discriminate NS. }
        intros m7 e11 e12 e13 STO CQ7 MU7 WM7 MI7.
        rewrite (ret_pc_even S39_RET_ERR) by (unfold S39_RET_ERR; cbn; lia).
         
        pose proof GEC6 as (_ & _ & _ & ER7 & _). unfold GzStateS.gz_s32 in ER7.
        assert (ER1' : - 2 ^ 31 <= GzStateS.gz_err g1 < 2 ^ 31) by (clear - ER7; lia).
        eapply (ss39_s5 _ _ (ac_sp F - SU_DS_FRAME) (GzStateS.gz_err g1) m7 FR5 fc5); [exact ER1'| exact MI7| exact CQ7|].
        unfold GzqLeaf.gzeof_cells in GC5. destruct GC5 as (GC1 & GC2 & GC4 & GC5' & GC6 & GC7).
        assert (TRH7 : forall A cs, rw_cells psegsUS m5 A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F - SU_DS_FRAME + 128 ->
                         rw_cells psegsUS m7 A cs).
        { intros A cs RC HA1. eapply (rw_cells_transport psegsUS); [| exact MU7| exact WM7|].
          - eapply (rw_cells_transport psegsUS); [exact RC| exact MU6| exact WM6|]. cbn [disjoint_from]. split; [lia| exact I].
          - cbn [disjoint_from]. split; [lia| exact I]. }
        eapply (GzqLeafPfU.gzeof_stmtSU_proof _ pv (GzStateS.gz_mode g1) (GzStateS.gz_past g1) m7 FR5 fc5);
          [exact MI7| right; split; [split; [exact GC1|]; split; [exact GC2|]; split; [exact GC4|]; split; [exact GC5'|];
                      split; [apply TRH7; [exact GC6| cbn [cells_size csize]; clear - PVR; lia]
                             | apply TRH7; [exact GC7| cbn [cells_size csize]; clear - PVR; lia]]
                     | unfold GzHandleSU.gz_ptrU; exact PTR]|].
        intros ze11 ze12.
        set (vf := GzqS.gzeof_m g1).
        assert (EVF : GzqLeaf.gzeof_val pv (GzStateS.gz_mode g1) (GzStateS.gz_past g1) = vf).
        { unfold GzqLeaf.gzeof_val, vf, GzqS.gzeof_m. rewrite (proj2 (Z.eqb_neq pv 0)) by (clear - P0; lia). reflexivity. }
        assert (VFR : -2^31 <= vf < 2^31).
        { unfold vf, GzqS.gzeof_m. unfold GzStateS.gz_ranges, GzStateS.gz_s32 in GR5.
          destruct (GzStateS.gz_mode g1 =? GzStateS.GZ_READ); clear - GR5; lia. }
        rewrite EVF.
        rewrite (ret_pc_even S39_RET_EOF) by (unfold S39_RET_EOF; cbn; lia).
         
        eapply (ss39_s6 _ (Z_to_bv 64 vf) m7 FR5 fc5).
        apply evt_done.
         
        replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in MU7 by lia.
        assert (MU57 : munch [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] m5 m7)
          by (eapply munch_trans; [exact MU6 | exact MU7]).
        assert (WM57 : wmono psegsUS m5 m7) by (eapply wmono_trans; [exact WM6 | exact WM7]).
        pose proof NL5 as (V5x & REL5x & WF5x & CH5 & SCR5 & HP5 & BRK5 & AEF5 & SO5x & PAY5 & CFG5 & B15 & B25 & B35 & ERR5x
                           & SOP5 & PRE5 & SYS5x & SB5 & MEMI5 & ST5 & AUX5 & GZB5).
        lazymatch type of GZB5 with _ /\ _ => destruct GZB5 as [GZB5 ASTR5] | _ => idtac end.
        assert (ST7 : stk psegsUS m7 (ac_lo F) (ac_sp F)).
        { destruct (stk_split psegsUS m5 (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F) ST5
                      ltac:(unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [SA7 SB7].
          destruct (stk_split psegsUS m5 (ac_sp F - SU_DS_FRAME + 128) (ac_sp F - SU_DS_FRAME + 132) (ac_sp F) SB7
                      ltac:(unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [_ SC7].
          pose proof (stk_of_rw_cells psegsUS m7 _ _ CQ7) as SM7. rewrite cells_size_C4_39 in SM7.
          replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in SM7 by lia.
          assert (SPx : ac_lo F <= ac_sp F - SU_DS_FRAME /\ 0 <= SU_DS_FRAME) by (clear - KPOS ARS; lia).
          eapply (stk_merge psegsUS m7 (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F));
            [ eapply (stk_transport_disjoint psegsUS); [exact SA7 | exact MU57 | exact WM57 | cbn [disjoint_from]; clear; lia]
            | eapply (stk_merge psegsUS m7 _ (ac_sp F - SU_DS_FRAME + 132) (ac_sp F));
                [ exact SM7
                | eapply (stk_transport_disjoint psegsUS); [exact SC7 | exact MU57 | exact WM57 | cbn [disjoint_from]; clear; lia]
                | clear - SPx; unfold SU_DS_FRAME in *; lia ]
            | clear - SPx; unfold SU_DS_FRAME in *; lia ]. }
        assert (V7 : VAT psegsUS m7 (ac_sp F + SU_V_OFF) c4).
        { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V5 | exact MU57 | exact WM57 |].
          rewrite vcells_size. cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME in *; lia. }
        pose proof (HStoreKitSU.vm_rel_sd_h37U _ _ _ _ _ _ REL5 HSR6) as REL6. change (sd_h d5 HS6) with d6 in REL6, WF6.
        assert (MC7 : MemInvSUc librep hp F d6 st5 m7 c4).
        { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d6 d6 st5 m5 m7
                    [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] c4 c4);
            first [ exact AOK | exact MC6 | exact MU57 | exact WM57 | exact MI7 | exact ST7 | exact V7 | exact REL6
                  | exact WF6 | reflexivity | apply Z.le_refl
                  | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia)
                  | (match goal with |- ?G => idtac "MC7_LEFT" G end; fail 1) ]. }
         
        assert (LX7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME) [CB 128 lx]).
        { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m5 _ _ 0 1 SPL5) as X. cbn in X. rewrite ?Z.add_0_r in X.
          eapply (rw_cells_transport psegsUS); [| exact MU7| exact WM7| cbn [cells_size csize disjoint_from]; lia].
          eapply (rw_cells_transport psegsUS); [exact X| exact MU6| exact WM6| cbn [cells_size csize disjoint_from]; lia]. }
        assert (LY7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME + 132) [CB 116 ly]).
        { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m5 _ _ 2 1 SPL5) as X. cbn in X.
          eapply (rw_cells_transport psegsUS); [| exact MU7| exact WM7| cbn [cells_size csize disjoint_from]; lia].
          eapply (rw_cells_transport psegsUS); [exact X| exact MU6| exact WM6| cbn [cells_size csize disjoint_from]; lia]. }
        assert (LOC7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME) [CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g1)) ++ ly)]).
        { apply locals_merge39; [exact Llx| exact Lly|].
          apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ [CB 128 lx] [C4 (Z_to_bv 64 (GzStateS.gz_err g1)); CB 116 ly])).
          split; [exact LX7|].
          apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g1))] [CB 116 ly])).
          split.
          - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 128) by (cbn; lia) end. exact CQ7.
          - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 132) by (cbn; lia) end. exact LY7. }
        assert (SV5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
        { pose proof (cells_size_map_C8_39 sv) as CS. rewrite LSV in CS.
          eapply (DrvAgree.rw_cells_magree psegsUS _ m4 m5); [exact MAG5| exact SV4|].
          intros a Ha. rewrite CS in Ha. unfold SU_DS_SAVES_OFF in *. lia. }
        assert (SV7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
        { pose proof (cells_size_map_C8_39 sv) as CS. rewrite LSV in CS.
          eapply (rw_cells_transport psegsUS); [| exact MU7| exact WM7| rewrite CS; cbn [disjoint_from]; unfold SU_DS_SAVES_OFF; lia].
          eapply (rw_cells_transport psegsUS); [exact SV5| exact MU6| exact WM6| rewrite CS; cbn [disjoint_from]; unfold SU_DS_SAVES_OFF; lia]. }
        assert (FR7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME)
                        ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g1)) ++ ly)] ++ map C8 sv)).
        { apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ _ _)). split; [exact LOC7|].
          match goal with |- rw_cells _ _ ?A _ =>
            replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
          exact SV7. }
         
        assert (GV1 : GzqS.gz_valid g1 = true) by (unfold GzqS.gz_valid in *; rewrite GM1, MR; reflexivity).
        assert (ERRN : GzqS.gz_errnum g1 = GzStateS.gz_err g1) by (unfold GzqS.gz_errnum; rewrite GV1; reflexivity).
        rewrite ERRN.
        match goal with |- context [@znote PState bptr ps_so set_so_ps ?L] =>
          change L with (SU_A39_note.rd39_line len r1 (GzStateS.gz_err g1) vf) end.
        assert (OBE : d_out_bytes d6 = d_out_bytes d4) by (unfold d6; rewrite ZX; reflexivity).
        assert (OB6 : d_out_bytes d6 + 239 < 2^63).
        { rewrite OBE, DO4. unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. clear - RM3. lia. }
        assert (FRM5 : frm0 fc5) by exact FC5.
         
        eapply implMD_bind.
        { eapply (NOTE librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - SU_DS_FRAME) d6 st5 m7 c4
                    SU_A39_note.ZF_gz_read39
                    (SU_A39_note.rd39_line len r1 (GzStateS.gz_err g1) vf)
                    (SU_A39_note.rd39_args len r1 (GzStateS.gz_err g1) vf)
                    S39_FMT [] ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g1)) ++ ly)] ++ map C8 sv));
            [ exact AOK
            | exact MC7
            | exact FR7
            | pose proof (cells_size_map_C8_39 sv) as CS; rewrite LSV in CS; cbn [cells_size app csize];
              clear - CS; unfold SU_DS_FRAME in *; lia
            | unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia
            | clear - KPOS A16 ALO ARS ATR AB47; lia
            | assert (VND : SU_VNOTE_DEPTH <= ARM_STACK_SU) by (apply Z.leb_le; vm_compute; reflexivity); clear - VND ARS; lia
            | cbn [u64s map app concat]; apply bytes_at_nil;
              pose proof ATOP_lo as ATL; pose proof (@ATOP_range rc) as AR; unfold ATOP_MIN, ATOP_MAX in AR;
              clear - ATL AR KPOS A16 ALO ARS ATR AB47; lia
            | exact SU_A39_note.rd39_fmt_static
            | apply SU_A39_note.rd39_args_static; clear - LENR R1R ER1' VFR; lia
            | apply SU_A39_note.rd39_renders; clear - LENR R1R ER1' VFR; lia
            | apply SU_A39_note.rd39_fp_calls
            | apply SU_A39_note.rd39_line_len
            | apply SU_A39_note.rd39_line_bytes
            | unfold zlength; cbn [length Z.of_nat]; clear - KPOS A16 ALO ARS ATR AB47; unfold SU_V_OFF in *; lia
            | exact OB6
            | exact FRM5 ]. }
        cbv beta. intros [] d8 st8 ms8 PO8.
        destruct PO8 as (o0 & o1 & o2 & p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & o3 & o4 & o5 & o6 & FR8 & fc8 & m8 & -> & FC8 & Ed8
                         & MC8 & FRM8 & PR78 & MU8 & WM8).
        cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
        rewrite (ret_pc_even S39_RET_NOTE) by (unfold S39_RET_NOTE; cbn; lia).
        

        set (ln39 := SU_A39_note.rd39_line len r1 (GzStateS.gz_err g1) vf) in *.
        pose proof (SU_A39_note.rd39_line_len len r1 (GzStateS.gz_err g1) vf) as LL1. fold ln39 in LL1.
        assert (M4 : mf (0 + 0 + 0) d d4).
        { apply (mf_trans (0 + 0) 0 d d3 d4); [apply (mf_trans 0 0 d d2 d3); [exact MF2| exact MF23| lia| lia]| exact MF34| lia| lia]. }
        assert (PC4' : d_pc d4 <= d_fe d4) by exact (PA_model.mf_pcfe _ _ _ M4).
        assert (AN45 : d_alloc_n d4 <= d_alloc_n d5 <= d_alloc_n d4 + 9) by (rewrite TKE; clear - NTB; lia).
        assert (MF46 : mf 9 d4 d6).
        { unfold d6. clear - ZX AN45 PC4'. clearbody d4. rewrite ZX.
          constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). }
        assert (PC6 : d_pc d6 <= d_fe d6) by exact (PA_model.mf_pcfe _ _ _ MF46).
        assert (MF68 : mf 1 d6 (PA_model.vnote_d true ln39 d6))
          by (apply PA_model.vnote_d_mf; [clear - LL1; lia| exact PC6]).
        assert (MF08 : mf (0 + 0 + 0 + 9 + 1) d (PA_model.vnote_d true ln39 d6)).
        { eapply mf_trans; [| exact MF68| lia| lia]. eapply mf_trans; [exact M4| exact MF46| lia| lia]. }
         
        assert (KB8 : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME).
        { intros bk a8 Hb Hr.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5
                        (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
          pose proof (@ATOP_lo rc) as ATL. clear - R4 Hr ATL KPOS ALO ARS. lia. }
        assert (GT8 : GLOBALS_TOP <= ac_sp F - SU_DS_FRAME).
        { pose proof (@ATOP_range rc) as (ATL & _). assert (E : (GLOBALS_TOP <=? ATOP_MIN) = true) by (vm_compute; reflexivity).
          apply Z.leb_le in E. clear - E ATL KPOS ALO ARS. lia. }
        assert (PR57 : presSU F (winArmSU F) m5 m7).
        { eapply presSU_of_munchG39; [exact KB8| exact GT8| exact MU57| exact WM57|].
          apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq. clear - Hq.
          split; [right; unfold winDSU, SU_DS_SAVES_OFF; lia| lia]. }
        assert (PR08 : presSU F (winArmSU F) m m8).
        { eapply PA_fr_lib.presSU_trans; [| eapply presSU_monoG39; [exact PR78| intros q X; left; exact X]].
          eapply PA_fr_lib.presSU_trans; [| exact PR57].
          eapply PA_fr_lib.presSU_trans; [exact PRA4| exact PRA5]. }
         
        pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM8) as [LO8 SV8].
        match type of SV8 with rw_cells _ _ ?A _ =>
          replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV8
            by (clear - A16; cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
        assert (OB8 : d_out_bytes (PA_model.vnote_d true ln39 d6) + 239 < 2^63).
        { pose proof (mf_out_bytes _ _ _ MF68) as OBm. rewrite OBE, DO4 in OBm.
          unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. clear - OBm RM3 LL1. lia. }
        destruct (Z_lt_ge_dec 0 r1) as [RPOS|RNP].
        *  
          exact (su39_read_pos F d st s6 s7 s8 s9 s10 s11 sv m AOK c NB0 LSV FSZ XK FS39 A16 ALO ARS ATR AB47 PKC slot e A0R SL EE HK P0 IB12 IB22 IB32 G232 PPOS2 PTOP2 E21 E22 E23 E24 E25 PC2 PLO2 b0 d3 EBD len BB ESC E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE DST3 IB13 IB23 IB33 G233 PPOS3 PTOP3 E31 E32 E33 E34 E35 EB3 ENB3 P3E FV DI4 m4 DST4 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE PVE LA4 LBL4 IB14 IB24 IB34 GZB4 DH2 DT2 DB2 DN2 DO2 DS2 DH4 DT4 DB4 AN4 DO4 DS4 MH4 PWS4 KGZ g HPG HPG4 HPGd LENR HHI HIH RAE GRC SCIO_LO KPOS WA4 j gs1 es1 r1 bytes1 g1 LG1 SC1 CF1 TK1 NT1 PK1 ERRD4 PTR RM1 RM2 RM3 MR RCP0 RDF4 SCB A1E A2E LENM RMT d5 st5 m5 LBL5 GCP5 BB5 ZX TK SO EE5 RL1 RL2 RL3 RL4 R1R ERR5R NTB TKE TKR XIN SPA MAG5 IDS5 Fr nb DB DH5 NBF KL5 NL ELBL M2 M3 GM1 DT5 DA5 DHX EN WHL5 WH5 WF6 GR6 GC1 GC2 lx ly Llx Lly PVR MODE1 m7 STO ER7 ER1' EVF VFR MU57 WM57 B15 B25 B35 GZB5 GV1 ERRN OBE OB6 st8 o0 o1 o2 p0 p1 p2 p3 p4 p5 p6 p7 o3 o4 o5 o6 FR8 fc8 m8 FC8 MC8 MU8 WM8 LL1 PC4' AN45 PC6 MF08 KB8 GT8 PR08 LO8 SV8 OB8 RPOS).
        *  
          rewrite (proj2 (Z.ltb_ge 0 r1) ltac:(clear - RNP; lia)). cbv iota.
          apply implMD_ret_bind39U. apply implMD_ret.
          apply (ss39_s7 _ r1 m8 FR8 fc8); [exact R1R| intros _ | intros X; exfalso; clear - X RNP; lia].
          apply evt_done.
          unfold arm_postSU. cbv beta iota.
          do 31 eexists. split; [reflexivity|].
          split; [exact FC8|]. split; [destruct (r1 <? 0); unfold DSL_LIBERR, DSL_OK; lia|].
          split; [eexists; exact MC8|].
          split; [exact SV8|]. split; [exact LO8|]. split; [exact PR08|].
          eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

  

  Lemma su39_nr_route :
    forall (F : actxSU)
      (d : DS)
      (st : PState)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (sv : list word)
      (loc : list byte)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (AOK : suactx_ok F)
      (c : vmc)
      (MC : MemInvSUc librep hp F d st m c)
      (DI : dinv d)
      (ROOM : arm_room d)
      (NB0 : d_nbits d = 0)
      (LSV : length sv = 13%nat)
      (SV : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv))
      (LOC : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) [CB 248 loc])
      (FRM : frm0 fc)
      (FSZ : (28 <= 39)%N → SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX)
      (GR : gz_roomSU d)
      (XK : ExitKitUS.exit_kitSU m)
      (FS39 : SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX)
      (SAO : SysAbsentOk.sys_absent_ok (zt_sys (d_t d)))
      (A16 : ac_sp F mod 16 = 0)
      (ALO : ATOP <= ac_lo F)
      (ARS : ac_lo F + ARM_STACK_SU <= ac_sp F - SU_DS_FRAME)
      (ATR : ac_sp F + SU_TR_FRAME <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (INB : In (ac_buf F) (ac_lb F))
      (PKC : pk_cfg (ac_k F) = ac_cfg F)
      (slot : N)
      (e : handle zobj)
      (y1 y11 y12 y13 y14 y15 : word)
      (m2 : mem)
      (d2 : DS := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d))
      (c2 : vmc := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d))
      (MC2 : MemInvSUc librep hp F d2 st m2 c2)
      (pv : Z := nthN slot (pws c) 0)
      (A0R : 0 <= pv < 2 ^ 64)
      (SL : (slot < 16)%N)
      (EE : e = nthN slot (d_h d) h_empty)
      (HK : h_kind e = K_GZ)
      (HPN : h_p e ≠ None)
      (HPA : hp (h_p e) pv)
      (P0 : 0 < pv)
      (MU2 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] m m2)
      (WM2 : wmono psegsUS m m2)
      (PR2 : presSU F (winVSU F) m m2)
      (MF2 : mf 0 d d2)
      (DI2 : dinv d2)
      (LA2 LBL2 : list block)
      (V2 : VAT psegsUS m2 (ac_sp F + SU_V_OFF) c2)
      (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2)
      (WF2 : vm_wf d2)
      (CH2 : arena_chain psegsUS m2 (mv_arena c2) (d_arena d2) LA2)
      (SCR2 : scratch_ok m2 d2 LA2)
      (HP2 : RHEAP st (ac_lb F ++ LA2 ++ LBL2) m2)
      (CB2 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried)
      (LR2 : librep m2 d2 (pws c2) LA2 LBL2)
      (AEF2 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m2 d2)
      (SO2 : stdout_file m2 (ps_so st))
      (P : list byte := to_bytes (d_prog d2))
      (PAY2 : bytes_at psegsUS m2 (ac_pay F) P)
      (CFG2 : bytes_at psegsUS m2 (ac_cfg F) (to_bytes (d_cfg d2)))
      (IB12 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F)
      (IB32 : ac_pay F + zlength (d_prog d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR2 : rw_cells psegsUS m2 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d2)))])
      (UP2 : stdout_ptr_cells m2)
      (UR2 : prelro_cells0 m2)
      (SYS2 : TrampSysStmtSU.sys_cells m2 (zt_sys (d_t d2)))
      (SB2 : sbufs_cellsSU m2)
      (MEMI2 : mem_inv psegsUS m2)
      (ST2 : stk psegsUS m2 (ac_lo F) (ac_sp F))
      (AUX2 : rauxv_ok m2 (ac_ab F))
      (G232 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d2) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d2) g)
      (WFC2 : vmc_wf c2)
      (PRE2 : u8_pre (ac_sp F + SU_V_OFF) c2 P)
      (PPOS2 : 0 < ac_pay F)
      (PTOP2 : ac_pay F + zlength (d_prog d2) <= ATOP)
      (E21 : mv_prog c2 = ac_pay F)
      (E22 : mv_prog_len c2 = zlength (d_prog d2))
      (E23 : mv_pc c2 = d_pc d2)
      (E24 : mv_op_off c2 = d_op_off d2)
      (E25 : mv_frame_end c2 = d_fe d2)
      (PB2 : u8ro psegsUS m2 (mv_prog c2) P)
      (PC2 : d_pc d2 <= d_fe d2)
      (PLO2 : mv_prog c2 + mv_prog_len c2 <= ac_lo F)
      (b0 : N)
      (d3 : DS)
      (EBD : A26D.boundedD SC_IO d2 = (b0, d3))
      (len : Z)
      (BB : len = H_bounded.bounded_val c2 P 32768)
      (c3 : vmc := set_pc c2 (H_u16.u16_pc c2 P))
      (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF3 : vm_wf d3)
      (K23 : PA_model.dkeep d2 d3)
      (PS3 : PA_model.prstep d2 d3)
      (STL2 : stk psegsUS m2 (ac_lo F) (ac_sp F - SU_DS_FRAME))
      (STH2 : stk psegsUS m2 (ac_sp F - SU_DS_FRAME) (ac_sp F))
      (z1 z11 z12 z13 z14 z15 : word)
      (m3 : mem)
      (MU3 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] m2 m3)
      (WM3 : wmono psegsUS m2 m3)
      (MI3 : mem_inv psegsUS m3)
      (V3 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c3)
      (PB3 : u8ro psegsUS m3 (mv_prog c2) P)
      (STL3 : stk psegsUS m3 (ac_lo F) (ac_sp F - SU_DS_FRAME))
      (ESC : Z.of_N SC_IO = 32768)
      (E3P : d_prog d3 = d_prog d2)
      (E3C : d_cfg d3 = d_cfg d2)
      (E3F : d_fe d3 = d_fe d2)
      (E3H : d_h d3 = d_h d2)
      (E3T : d_t d3 = d_t d2)
      (E3A : d_arena d3 = d_arena d2)
      (E3B : d_blocks d3 = d_blocks d2)
      (E3S : d_sched32 d3 = d_sched32 d2)
      (E3N : d_alloc_n d3 = d_alloc_n d2)
      (E3OB : d_out_bytes d3 = d_out_bytes d2)
      (E3OW : d_out_written d3 = d_out_written d2)
      (E3DG : d_digest d3 = d_digest d2)
      (E3TE : d_terse d3 = d_terse d2)
      (MF23 : mf 0 d2 d3)
      (DI3 : dinv d3)
      (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F))
      (DST3 : d_steps d3 = d_steps d2)
      (MC3 : MemInvSUc librep hp F d3 st m3 c3)
      (LA3 LBL3 : list block)
      (V3m : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c3)
      (REL3m : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF3m : vm_wf d3)
      (CH3m : arena_chain psegsUS m3 (mv_arena c3) (d_arena d3) LA3)
      (SCR3 : scratch_ok m3 d3 LA3)
      (HP3 : RHEAP st (ac_lb F ++ LA3 ++ LBL3) m3)
      (CB3 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried)
      (LR3 : librep m3 d3 (pws c3) LA3 LBL3)
      (AEF3 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m3 d3)
      (SO3 : stdout_file m3 (ps_so st))
      (PAY3 : bytes_at psegsUS m3 (ac_pay F) (to_bytes (d_prog d3)))
      (CFG3 : bytes_at psegsUS m3 (ac_cfg F) (to_bytes (d_cfg d3)))
      (IB13 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB23 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F)
      (IB33 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR3 : rw_cells psegsUS m3 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d3)))])
      (UP3 : stdout_ptr_cells m3)
      (UR3 : prelro_cells0 m3)
      (SYS3 : TrampSysStmtSU.sys_cells m3 (zt_sys (d_t d3)))
      (SB3 : sbufs_cellsSU m3)
      (MEMI3 : mem_inv psegsUS m3)
      (ST3m : stk psegsUS m3 (ac_lo F) (ac_sp F))
      (AUX3 : rauxv_ok m3 (ac_ab F))
      (G233 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d3) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d3) g)
      (WFC3 : vmc_wf c3)
      (PRE3 : u8_pre (ac_sp F + SU_V_OFF) c3 P)
      (PPOS3 : 0 < ac_pay F)
      (PTOP3 : ac_pay F + zlength (d_prog d3) <= ATOP)
      (E31 : mv_prog c3 = ac_pay F)
      (E32 : mv_prog_len c3 = zlength (d_prog d3))
      (E33 : mv_pc c3 = d_pc d3)
      (E34 : mv_op_off c3 = d_op_off d3)
      (E35 : mv_frame_end c3 = d_fe d3)
      (EB3 : mv_bits c3 = d_bits d3)
      (ENB3 : mv_nbits c3 = d_nbits d3)
      (P3E : to_bytes (d_prog d3) = P)
      (FOK3 : dsl_flag_spec_r2.flag_ok c3)
      (STlo3 : stk psegsUS m3 (ac_lo F) (ac_sp F - SU_DS_FRAME))
      (SThi3 : stk psegsUS m3 (ac_sp F - SU_DS_FRAME) (ac_sp F))
      (wb : bool := (PA_model.flagD d3).1)
      (FV : Z.b2z wb = dsl_flag_spec_r2.flag_val c3 P)
      (d4 : DS := (PA_model.flagD d3).2)
      (c4 : vmc := dsl_flag_spec_r2.flag_vmc c3 P)
      (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4)
      (WF4 : vm_wf d4)
      (DK4 : PA_model.dkeep d3 d4)
      (MF34 : mf 0 d3 d4)
      (DI4 : dinv d4)
      (y51 y511 y512 y513 : word)
      (m4 : mem)
      (MU4 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F + SU_V_OFF + 576, ac_sp F + SU_V_OFF + 584); (ac_sp F - SU_DS_FRAME - 16, ac_sp F - SU_DS_FRAME)] m3 m4)
      (WM4 : wmono psegsUS m3 m4)
      (MI4 : mem_inv psegsUS m4)
      (V4 : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c4)
      (PB4 : u8ro psegsUS m4 (mv_prog c3) P)
      (STlo4 : stk psegsUS m4 (ac_lo F) (ac_sp F - SU_DS_FRAME))
      (ST4 : stk psegsUS m4 (ac_lo F) (ac_sp F))
      (DST4 : d_steps d4 = d_steps d3)
      (KP : d_prog d4 = d_prog d3)
      (KC : d_cfg d4 = d_cfg d3)
      (KFE : d_fe d4 = d_fe d3)
      (KH : d_h d4 = d_h d3)
      (KT : d_t d4 = d_t d3)
      (KA : d_arena d4 = d_arena d3)
      (KB : d_blocks d4 = d_blocks d3)
      (KS : d_sched32 d4 = d_sched32 d3)
      (KN : d_alloc_n d4 = d_alloc_n d3)
      (KOB : d_out_bytes d4 = d_out_bytes d3)
      (KOW : d_out_written d4 = d_out_written d3)
      (KDG : d_digest d4 = d_digest d3)
      (KTE : d_terse d4 = d_terse d3)
      (MC4 : MemInvSUc librep hp F d4 st m4 c4)
      (SV4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv))
      (LOC4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME) [CB 248 loc])
      (PRA23 : presSU F (winArmSU F) m2 m3)
      (PRA34 : presSU F (winArmSU F) m3 m4)
      (PRA4 : presSU F (winArmSU F) m m4)
      (MFA : arm_frame d d4)
      (PNZ : pv ≠ 0)
      (PVE : pv = nthN slot (pws c) 0)
      (LA4 LBL4 : list block)
      (NL4 : MemInvSUcNL hp F d4 st m4 c4 LA4 LBL4 (Z_to_bv 64 (zt_errno (d_t d4))))
      (LR4 : librep m4 d4 (pws c4) LA4 LBL4)
      (V4n : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c4)
      (REL4n : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4)
      (WF4n : vm_wf d4)
      (CH4n : arena_chain psegsUS m4 (mv_arena c4) (d_arena d4) LA4)
      (SCR4 : scratch_ok m4 d4 LA4)
      (HP4 : RHEAP st (ac_lb F ++ LA4 ++ LBL4) m4)
      (BRK4 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried)
      (AEF4 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m4 d4)
      (SO4 : stdout_file m4 (ps_so st))
      (PAY4 : bytes_at psegsUS m4 (ac_pay F) (to_bytes (d_prog d4)))
      (CFG4 : bytes_at psegsUS m4 (ac_cfg F) (to_bytes (d_cfg d4)))
      (IB14 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB24 : ac_cfg F + zlength (d_cfg d4) <= ac_pay F)
      (IB34 : ac_pay F + zlength (d_prog d4) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR4 : rw_cells psegsUS m4 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d4)))])
      (UP4 : stdout_ptr_cells m4)
      (UR4 : prelro_cells0 m4)
      (SYS4 : TrampSysStmtSU.sys_cells m4 (zt_sys (d_t d4)))
      (SB4 : sbufs_cellsSU m4)
      (MEMI4 : mem_inv psegsUS m4)
      (ST4n : stk psegsUS m4 (ac_lo F) (ac_sp F))
      (AUX4 : rauxv_ok m4 (ac_ab F))
      (GZB4 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d4) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d4) g)
      (KE : ∀ e : handle zobj, In e (d_h d4) → (h_kind e = K_DEF ↔ ∃ (z : zstrm) (ds : deflate_state), h_p e = Some (ZO_def z ds)) ∧ (h_kind e = K_INF ↔ ∃ (z : zstrm) (st : inflate_state), h_p e = Some (ZO_inf z st)) ∧ (h_kind e = 0 → h_p e = None) ∧ (∃ pv : Z, hp (h_p e) pv ∧ 0 <= pv < 2 ^ 64) ∧ (h_kind e = K_RAW ↔ ∃ bs : list Z, h_p e = Some (ZO_raw bs)) ∧ (h_kind e = K_ZBUF ↔ ∃ bs : list Z, h_p e = Some (ZO_zbuf bs)) ∧ (h_kind e = K_GZ ↔ ∃ g : GzStateS.gzst, h_p e = Some (ZO_gz g)) ∧ (h_kind e = K_FD ↔ ∃ fd : Z, h_p e = Some (ZO_fd fd)))
      (KG : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d4) h_empty) = Some (ZO_gz g) → GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (d_blocks d4) LBL4) (nthN i (pws c4) 0) g)
      (DH2 : d_h d2 = d_h d)
      (DT2 : d_t d2 = d_t d)
      (DB2 : d_blocks d2 = d_blocks d)
      (DN2 : d_alloc_n d2 = d_alloc_n d)
      (DO2 : d_out_bytes d2 = d_out_bytes d)
      (DS2 : d_steps d2 = d_steps d)
      (DH4 : d_h d4 = d_h d)
      (DT4 : d_t d4 = d_t d)
      (DB4 : d_blocks d4 = d_blocks d)
      (AN4 : d_alloc_n d4 = d_alloc_n d)
      (DO4 : d_out_bytes d4 = d_out_bytes d)
      (DS4 : d_steps d4 = d_steps d)
      (MH4 : mv_h c4 = mv_h c)
      (PWS4 : pws c4 = pws c)
      (EIN : In e (d_h d4))
      (KGZ : h_kind e = K_GZ ↔ ∃ g : GzStateS.gzst, h_p e = Some (ZO_gz g))
      (g : GzStateS.gzst)
      (HPG : h_p e = Some (ZO_gz g))
      (HPG4 : h_p (nthN slot (d_h d4) h_empty) = Some (ZO_gz g))
      (HPGd : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g))
      (GHI : GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (d_blocks d4) LBL4) pv g)
      (LENR : 0 <= len <= 32768)
      (HREP : GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m4 (LibBlkMap.bmap (d_blocks d4) LBL4) pv g)
      (HHI : GzStateS.gz_mode g = GzStateS.GZ_READ → OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC m4 (LibBlkMap.bmap (d_blocks d4) LBL4) pv g)
      (HIH : GzStateS.gz_mode g = GzStateS.GZ_WRITE → GzStateS.gz_have g = 0 ∧ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (d_blocks d4) LBL4) pv g)
      (PBK4 : Permutation (map fst (d_blocks d4)) (Spec.DslSpec.LibInvD.slots_blks (d_h d4)))
      (LBR4 : LibBlkMap.lbl_rel (d_blocks d4) LBL4)
      (ND4 : List.NoDup (map fst (d_blocks d4)))
      (NB4 : List.NoDup (map blk_id LBL4))
      (GIH : GzStateP.gz_in_heap (LibBlkMap.bmap (d_blocks d4) LBL4) g ((ac_lb F ++ LA4) ++ LBL4))
      (GND : List.NoDup (GzStateS.gz_blks g))
      (SW4 : SysState.sys_wf (zt_sys (d_t d4)))
      (LOC4X : GzLocaleP.LOCALE_OK psegsUS m4 (Z_to_bv 64 RATP))
      (RAE : bv_unsigned (Z_to_bv 64 S39_RET_READ) mod 2 = 0)
      (GRC : GzCloseS.GZCLOSE_STACK_S <= ARM_STACK_SU)
      (SCIO_LO : SU_SC_IO + 32769 <= ac_lo F)
      (KPOS : 0 <= SU_SC_IO ∧ 0 <= ARM_STACK_SU ∧ 0 <= SU_TR_FRAME ∧ 0 <= SU_DS_FRAME)
      (WA4 : 0 <= d_alloc_n d4 < 2 ^ 31)
      (ENT : GzRdDinvS.rd_entry g)
      (j : Z)
      (RUN : GzRunFacts.gz_runL GzRdRun39.GZREAD_RUN_TICKS j ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (λ G : Type, GzReadFuel.rd_look StrError.strerror_m) (λ G : Type, GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g) (GzStateS.gz_blks g) (λ (r : Z * list Z * GzStateS.gzst) (kept : list N), Permutation (GzStateS.gz_blks r.2) kept ∧ (List.NoDup kept → GzCloseRunS.gzclose_ok r.2)))
      (ga1 : Z * list Z * GzStateS.gzst)
      (gs1 : ZHooksS.zgS)
      (es1 : list ZHooksD.zev)
      (RR1 : GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (λ G : Type, GzReadFuel.rd_look StrError.strerror_m) (λ G : Type, GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) (ZHooksS.hooksS ZHooksD.G0) GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g (ZHooksS.gs0 d4) = Prog.MRet (ga1, gs1))
      (LG1 : ZHooksS.gs_log gs1 = rev es1 ++ ZHooksS.gs_log (ZHooksS.gs0 d4))
      (SC1 : ZHooksS.gs_sched32 gs1 = ZHooksS.gs_sched32 (ZHooksS.gs0 d4))
      (CF1 : ZHooksS.gs_cfg gs1 = ZHooksS.gs_cfg (ZHooksS.gs0 d4))
      (EV1 : GzRunS.gz_events_ok (ZHooksS.gs_tick (ZHooksS.gs0 d4)) (GzStateS.gz_blks g) [] es1)
      (TK1 : ZHooksS.gs_tick gs1 = GzRunFacts.gz_tick_end (ZHooksS.gs_tick (ZHooksS.gs0 d4)) es1)
      (NT1 : Z.of_nat (GzRunS.gz_ntick es1) <= GzRdRun39.GZREAD_RUN_TICKS)
      (RQ1 : Forall ZLiftFacts.req_okT es1)
      (PK1 : GzRunS.gz_peak 0 es1 <= j)
      (SW1 : SysState.sys_wf (ZHooksS.gs_sys gs1))
      (REL1 : Permutation (GzStateS.gz_blks ga1.2) (GzRunS.gz_kept (GzStateS.gz_blks g) es1) ∧ (List.NoDup (GzRunS.gz_kept (GzStateS.gz_blks g) es1) → GzCloseRunS.gzclose_ok ga1.2))
      (ERRD4 : - 2 ^ 31 <= zt_errno (d_t d4) < 2 ^ 31)
      (PTR : 0 < pv ∧ pv mod 8 = 0)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + 64 < 2 ^ 31)
      (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62)
      (MNR : GzStateS.gz_mode g ≠ GzStateS.GZ_READ),
      implM psegsUS ((' (r, bytes, g') <- ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g);; ZArmsGen.hstore slot K_GZ (ZO_gz g') (h_n e);;; znote ps_so set_so_ps (s (String.String (Ascii.Ascii true true true false false true true false) (String.String (Ascii.Ascii false true false true true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))) ++ udecZ len ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ r ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (GzqS.gz_errnum g') ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (GzqS.gzeof_m g') ++ [10]);;; (if 0 <? r then zreport ps_so set_so_ps (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true false false false false true true false) String.EmptyString))))))) 0 bytes;;; (if wb then ZArmsD.keepD raw_malloc raw_free K_RAW bytes else ret ()) else ret ());;; ret (if r <? 0 then DSL_LIBERR else DSL_OK)) d4) st (arm_postSU librep hp F 39 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) (MS (mkR (Z_to_bv 64 S39_RET_READ) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 2) (Z_to_bv 64 pv) (Z_to_bv 64 S39_SCIO) (Z_to_bv 64 len) y513 z14 z15 a6 a7 (Z_to_bv 64 (Z.b2z wb)) (Z_to_bv 64 len) (Z_to_bv 64 pv) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrUS.f_gzread) fc None m4 (seg_rom psegsUS)).
  Proof using GZRD_LE GZREADX_DEPTH_SU GZRNR LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_REFILE_GZ LR_VM LR_ZTINV NOTE hp librep.
    intros F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM FSZ GR XK FS39 SAO A16 ALO ARS ATR AB47 INB PKC slot e y1 y11 y12 y13 y14 y15 m2 d2 c2 MC2 pv A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 MF2 DI2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 LR2 AEF2 SO2 P PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 G232 WFC2 PRE2 PPOS2 PTOP2 E21 E22 E23 E24 E25 PB2 PC2 PLO2 b0 d3 EBD len BB c3 REL3 WF3 K23 PS3 STL2 STH2 z1 z11 z12 z13 z14 z15 m3 MU3 WM3 MI3 V3 PB3 STL3 ESC E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE MF23 DI3 ST3 DST3 MC3 LA3 LBL3 V3m REL3m WF3m CH3m SCR3 HP3 CB3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3m AUX3 G233 WFC3 PRE3 PPOS3 PTOP3 E31 E32 E33 E34 E35 EB3 ENB3 P3E FOK3 STlo3 SThi3 wb FV d4 c4 REL4 WF4 DK4 MF34 DI4 y51 y511 y512 y513 m4 MU4 WM4 MI4 V4 PB4 STlo4 ST4 DST4 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE MC4 SV4 LOC4 PRA23 PRA34 PRA4 MFA PNZ PVE LA4 LBL4 NL4 LR4 V4n REL4n WF4n CH4n SCR4 HP4 BRK4 AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 MEMI4 ST4n AUX4 GZB4 KE KG DH2 DT2 DB2 DN2 DO2 DS2 DH4 DT4 DB4 AN4 DO4 DS4 MH4 PWS4 EIN KGZ g HPG HPG4 HPGd GHI LENR HREP HHI HIH PBK4 LBR4 ND4 NB4 GIH GND SW4 LOC4X RAE GRC SCIO_LO KPOS WA4 ENT j RUN ga1 gs1 es1 RR1 LG1 SC1 CF1 EV1 TK1 NT1 RQ1 PK1 SW1 REL1 ERRD4 PTR RM1 RM2 RM3 MNR.
        assert (MNRb : (GzStateS.gz_mode g =? GzStateS.GZ_READ) = false) by (apply Z.eqb_neq; exact MNR).
        assert (RNR : ga1 = (-1, [], g) /\ gs1 = ZHooksS.gs0 d4).
        { cbv beta in RR1. unfold GzReadM.gzread_m in RR1. rewrite MNRb in RR1. cbv iota in RR1.
          unfold ZIface.sret in RR1. injection RR1 as E1 E2. split; symmetry; assumption. }
        destruct RNR as [-> ->].
        pose proof (GZRNR pv g S39_SCIO len) as CTN.
        unfold GzReadPW2.rdo_contractBK in CTN.
        assert (RMT0 : d_alloc_n d4 + 0 < 2^31) by (rewrite AN4; clear - WA4 AN4 RM2; lia).
        pose proof (@GzArmCallSU.minv_gz_call_pre_roomU rc librep hp F d4 st m4 c4 LA4 LBL4 (ac_sp F - SU_DS_FRAME)
                      GZREADX_DEPTH_SU 0 (Z_to_bv 64 S39_RET_READ) fc AOK NL4 LR4 LR_BLKS DI4 RMT0) as PRE0.
        assert (DLO : ac_lo F + GZREADX_DEPTH_SU <= ac_sp F - SU_DS_FRAME) by (clear - GZRD_LE ARS; lia).
        assert (DHI : ac_sp F - SU_DS_FRAME <= GzArmCallSU.gzarm_spU F) by (unfold GzArmCallSU.gzarm_spU; lia).
        assert (SPD16 : (ac_sp F - SU_DS_FRAME) mod 16 = 0) by (unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia).
        assert (TK0 : 0 <= 0 <= ARM_TICKS_MAX) by (unfold ARM_TICKS_MAX; lia).
        eapply implMD_bind.
        { eapply (ZliftSRefileP.zliftS_refile raw_malloc raw_free psegsUS _ ZHooksD.G0 _ snd
                    (fun r kept => Permutation (GzStateS.gz_blks (snd r)) kept
                                   /\ (List.NoDup kept -> GzCloseRunS.gzclose_ok (snd r)))
                    GzRdRun39.GZREAD_RUN_TICKS j d4 slot g st).
          - exact RUN.
          - intros a kept PK. exact (proj1 PK).
          - exact SW4.
          - exact HPG4.
          - exact PBK4.
          - exact ND4.
          - pose proof (di_ids _ DI4) as [X _]. exact X.
          - lia.
          - unfold GzRdRun39.GZREAD_RUN_TICKS. lia.
          - eapply (ZliftSExitErrnoP.zliftS_exit_implM_errno psegsUS _ ZHooksD.G0 _ d4 (-1, [], g) (ZHooksS.gs0 d4) st); [exact RR1|].
            eapply (zliftS_exit_nolog39U psegsUS ZHooksD.G0 _ d4 (-1, [], g) (ZHooksS.gs0 d4) st); [exact RR1| reflexivity|].
            match goal with |- implM _ (ZHooksS.zliftS _ _ _ ?M _) _ _ _ =>
              rewrite (zliftS_ext39U ZHooksD.G0 M (fun hk => GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h)
                         (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m 0) hk 0 0 0 len g) d4)
            end.
            2: { cbv beta. unfold GzReadM.gzread_m. rewrite MNRb. reflexivity. }
            eapply CTN;
              [ split; [rewrite unsigned_lit; [reflexivity| lia]|
                        split; [rewrite unsigned_lit; [reflexivity| unfold S39_SCIO; lia]|
                                rewrite unsigned_lit by lia; apply Z.mod_small; lia]]
              | apply PRE0; [ exact (proj1 GZRD_LE) | exact DLO | exact DHI | exact SPD16 | exact TK0 | exact RAE | exact FRM
                            | exact LOC4X ]
              | exact HREP | exact GIH | exact (conj (PTR : GzHandleSU.gz_ptrU pv) MNR) | exact I | (intros ? []) .. ]. }
        cbv beta. intros [[r1 bytes1] g1] d5 st5 ms5
          ((((u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & FR5 & fc5 & m5 & LBL5 & -> &
              GPOST & LK5 & EQR & EQG & GREP5 & WK5) & DB0) & ER1 & ZX & TK & SO & EE5) & RF).
        cbn [fst snd] in ER1, ZX, TK, SO, EE5, RF, DB0, EQR, EQG, GREP5, WK5.
        injection ER1 as -> -> ->.
        assert (R1R : - 2 ^ 31 <= -1 < 2 ^ 31) by lia.
        pose proof (gz_call_post_nobuf39U _ _ _ _ _ _ _ _ _ _ _ _ _ GPOST) as GPOSTX.
        assert (TKE : d_alloc_n d5 = d_alloc_n d4 + 0) by (rewrite TK; cbn [ZHooksS.gs_tick ZHooksS.gs0]; lia).
        assert (TKR : 0 <= d_alloc_n d5 < 2^31) by (rewrite TKE; clear - WA4 AN4 RM2; lia).
        assert (ERR5R : - 2^31 <= DslZlibS.zt_errno (d_t d5) < 2^31)
          by (rewrite EE5; cbn [ZHooksS.gs_errno ZHooksS.gs0]; exact ERRD4).
        assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d4) LBL4) pv g a -> in_block LBL4 a).
        { intros a [Ha|(bx & k & _ & _ & Hk & Hr)].
          - destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                              (k & Hk & HA & Hn) & _).
            exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| clear - Ha HA Hn; lia].
          - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact Hr]. }
        assert (SPA : ac_lo F <= ac_sp F - SU_DS_FRAME <= GzArmCallSU.gzarm_spU F)
          by (unfold GzArmCallSU.gzarm_spU; clear - KPOS ARS; lia).
        pose proof (@GzArmCallSUf.minv_of_gz_call_postU rc hp F d4 d5 st st5 m4 m5 c4 LA4 LBL4 LBL5 _ (ac_sp F - SU_DS_FRAME) _
                      AOK SPA NL4 GPOSTX XIN ZX TKR SO)
          as (NL5 & PRA5 & MAG5 & FC5 & ND5 & IDS5).
         
        unfold ZArmsGen.hstore.
        apply PA_fr_lib.implMD_modify_bind. cbv beta.
        set (HE6 := {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := h_n e |} : handle DslZlibS.zobj).
        set (d6 := sd_h d5 (set_nthN slot (d_h d5) HE6)).
        pose proof RF as (Fr & nb & INC & DB & DH5 & PERM5 & ND5' & NBF).
        pose proof GPOSTX as (DP5 & XP5 & NDB5 & IDB5).
        pose proof DP5 as (MI5 & STK5 & RAUX5 & RH5 & LBR5 & RP5 & SYS5 & ERR5 & SCH5 & KL5).
        assert (NB5 : List.NoDup (map blk_id LBL5)).
        { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH5) as NDA.
          rewrite !map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
        destruct (ZliftSRefileP.refile_lbl d4 d5 Fr nb LBL4 LBL5 DB LBR4 LBR5 ND4 NDB5 NB5 LK5) as (NL & ELBL & LRNL).
        assert (SELF4 : GzStateP.blk_is (LibBlkMap.bmap (d_blocks d4) LBL4) (GzStateS.gz_self g) pv 248).
        { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            SB & _). exact SB. }
        destruct (@GzRefileMachSU.refile_machU rc hp F d4 d5 st st5 m4 m5 c4 LA4 LBL4 LBL5 (ac_sp F - SU_DS_FRAME) fc5 slot g g
                    GzRdRun39.GZREAD_RUN_TICKS AOK SPA NL4 GPOSTX SL HPG4 SELF4 PBK4 ND4 LBR4 RF) as (M2 & M3).
         
        assert (MW : GzStateS.gz_mode g = GzStateS.GZ_WRITE).
        { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            _ & _ & _ & _ & _ & _ & _ & _ & _ & GM & _).
          destruct GM as [GR'|GW]; [exfalso; exact (MNR GR')| exact GW]. }
        assert (HINV6 : GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC
                          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m5 (LibBlkMap.bmap (d_blocks d6) LBL5) pv g).
        { change (d_blocks d6) with (d_blocks d5).
          split; [exact GREP5|]. split.
          - intros MR'. exfalso. exact (MNR MR').
          - intros _. destruct (HIH MW) as (HV0 & WH4). split; [exact HV0| exact (WK5 WH4)]. }
        pose proof (f_equal d_t ZX) as DT5. pose proof (f_equal d_arena ZX) as DA5. pose proof (f_equal d_h ZX) as DHX.
        cbn in DT5, DA5, DHX.
        assert (ZT6 : ZtInvU.ztinv d6).
        { pose proof (LR_ZTINV _ _ _ _ _ LR4) as Z4.
          pose proof (ztinv_t39U d4 (zt_sys (d_t d5)) (zt_errno (d_t d5)) Z4 ERR5R) as Z4t.
          apply (HStoreKitSU.ztinv_refile37U _ d6 slot HE6 Z4t).
          - unfold d6. cbn [d_t sd_h sd_t]. exact DT5.
          - unfold d6. cbn [d_h sd_h sd_t]. rewrite DHX. reflexivity.
          - intros z ds H. discriminate H.
          - intros z st0 H. discriminate H.
          - intros g0 Hp. unfold HE6 in Hp |- *. cbn [h_p h_n] in Hp |- *. injection Hp as Eg0. subst g0.
             
            assert (SM4 : ZtInvU.GZ_SLOT_MODE d4).
            { unfold ZtInvU.ztinv in Z4.
              first [ (destruct Z4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SM & _); exact SM)
                    | (destruct Z4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SM); exact SM) ]. }
            destruct (SM4 e g EIN HPG) as [[M N]|[M N]]; [left | right]; (split; [exact M | exact N]). }
        assert (EN : nthN slot (d_h d4) h_empty = e) by (rewrite DH4; symmetry; exact EE).
        assert (LR6 : librep m5 d6 (pws c4) LA4 LBL5).
        { refine (LR_REFILE_GZ m4 m5 d4 d6 (pws c4) LA4 LBL4 LBL5 slot g g (zt_sys (d_t d5)) (zt_errno (d_t d5)) Fr nb NL
                    LR4 SL _ _ _ _ INC DB ELBL LRNL ND4 NDB5 _ ZT6 HINV6 M2 M3).
          - exact HPG4.
          - unfold d6. cbn [d_h sd_h]. rewrite DHX, EN. reflexivity.
          - unfold d6. cbn [d_t sd_h]. exact DT5.
          - unfold d6. cbn [d_arena sd_h]. exact DA5.
          - unfold d6. cbn [d_h d_blocks sd_h]. rewrite DHX.
            unfold ZliftSRefileP.gz_refile_h in PERM5. rewrite EN in PERM5. exact PERM5. }
        pose proof NL5 as (V5 & REL5 & WF5 & _).
        pose proof WF5 as WF50. destruct WF50 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL5 WH5 _ _ _ _].
        assert (EIN5 : In e (d_h d5)) by (rewrite DHX; exact EIN).
        assert (HSR5 : hs_rel hp (d_h d5) (mv_h c4)).
        { pose proof REL5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                              & _ & _ & H & _). exact H. }
        set (HS6 := set_nthN slot (d_h d5) HE6).
        assert (HSR6 : hs_rel hp HS6 (mv_h c4)).
        { unfold HS6. rewrite set_nthN_set_nth. apply (HStoreKitSU.hs_rel_set_nth37U hp _ _ _ HE6 h_empty HSR5).
          intros [[k p] n] HR. rewrite <- nthN_nth, DHX, EN in HR. unfold HE6. cbn in HR |- *.
          destruct HR as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ4.
          split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; clear - PNZ4 Hp; lia|]. split; [exact Hp | exact Hn]. }
        assert (WF6 : vm_wf (sd_h d5 HS6)).
        { apply HStoreKitSU.vm_wf_sd_h37U; [exact WF5 | unfold HS6; rewrite length_set_nthN; exact WHL5 |].
          unfold HS6. rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact WH5 |].
          pose proof (proj1 (Forall_forall _ _) WH5 e EIN5) as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE6.
          cbn [h_kind h_n]. rewrite <- HK. split; [exact W1 | exact W2]. }
         
        assert (GR6 : forall i g0, (i < 16)%N -> h_p (nthN i HS6 h_empty) = Some (ZO_gz g0) ->
                        GzBoundS.gz_runU (d_steps (sd_h d5 HS6)) g0).
        { assert (ST6 : d_steps (sd_h d5 HS6) = d_steps d4).
          { change (d_steps (sd_h d5 HS6)) with (d_steps d5).
            destruct (zlift_exit_fields39 d4 d5 ZX) as (_ & _ & XS5 & _). exact XS5. }
          rewrite ST6. unfold HS6. rewrite DHX.
          apply (runU_set39 (d_h d4) slot HE6 (d_steps d4) (minvc_runU39 _ _ _ _ _ MC4)).
          intros g0 Hp. unfold HE6 in Hp. cbn [h_p] in Hp. injection Hp as <-.
          exact (minvc_runU39 _ _ _ _ _ MC4 slot g SL HPG4). }
        pose proof (HStoreKitSU.minvnl_hstore37U hp F d5 HS6 st5 m5 m5 c4 LA4 LBL5 _ [] AOK NL5 (munch_refl [] m5)
                      (wmono_refl psegsUS m5) MI5 (Forall_nil _) (HStoreKitSU.vm_rel_sd_h37U _ _ _ _ _ _ REL5 HSR6) WF6 GR6) as NL6.
        change (sd_h d5 HS6) with d6 in NL6.
        assert (MC6 : MemInvSUc librep hp F d6 st5 m5 c4)
          by (apply MemInvSUc_NL; exists LA4, LBL5; split; [exact NL6 | exact LR6]).
         
        rewrite (ret_pc_even S39_RET_READ) by (unfold S39_RET_READ; cbn; lia).
        pose proof (GzqRepCellsP.gzrep_gzeof_cells psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m5 _ pv g GREP5 P0) as GC5.
        pose proof (GzqRepCellsP.gzrep_bounds psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m5 _ pv g GREP5) as (_ & _ & GR5).
        destruct (gzrep_gzerror_cells39 psegsUS _ _ m5 _ pv g GREP5 ltac:(lia)) as (msg & GE).
        assert (LOC5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
        { eapply (DrvAgree.rw_cells_magree psegsUS _ m4 m5); [exact MAG5| exact LOC4|].
          cbn [cells_size csize]. intros a Ha. lia. }
        destruct (locals_C4_39 psegsUS m5 _ loc LOC5) as (lx & ly & lw & Llx & Lly & SPL5).
        assert (CW5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + 128) [C4 lw]).
        { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m5 _ _ 1 1 SPL5) as X. cbn in X. exact X. }
        assert (PVR : pv + 248 <= ac_sp F - SU_DS_FRAME + 128 /\ (pv + 248 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv)).
        { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            (k & Hk & HA & Hn) & _).
          pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KIN.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4
                        ltac:(apply in_or_app; right; apply in_or_app; right; exact KIN)) as (R1 & R2 & R3 & R4 & R5).
          pose proof (@ATOP_lo rc) as ATL.
          clear - HA Hn R1 R2 R3 R4 R5 ATL ALO ARS KPOS. lia. }
        apply PA_fr_lib.implM_prefix'.
        eapply (ss39_s4 _ _ (ac_sp F - SU_DS_FRAME) lw m5 FR5 fc5); [exact CW5| exact MI5|].
        intros m6 CQ6 MU6 WM6 MI6.
        assert (GEC6 : GzqLeaf.gzerror_cells psegsUS m6 pv (GzStateS.gz_mode g) (GzStateS.gz_err g) msg).
        { destruct GE as (G1 & G2 & G3 & G4 & G5 & C1 & C2 & C3).
          split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|]. split; [exact G5|].
          split; [eapply (rw_cells_transport psegsUS); [exact C1| exact MU6| exact WM6| cbn [disjoint_from cells_size csize]; lia]|].
          split; [eapply (rw_cells_transport psegsUS); [exact C2| exact MU6| exact WM6| cbn [disjoint_from cells_size csize]; lia]|].
          eapply (rw_cells_transport psegsUS); [exact C3| exact MU6| exact WM6| cbn [disjoint_from cells_size csize]; lia]. }
        assert (MODE1 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g) = true).
        { rewrite MW. unfold GzqLeaf.gz_mode_ok. apply orb_true_r. }
        eapply (GzqLeafPfU.gzerror_stmtSU_proof _ pv (ac_sp F - SU_DS_FRAME + 128) (GzStateS.gz_mode g) (GzStateS.gz_err g) msg
                  m6 FR5 fc5).
        { exact MI6. }
        { right. split; [exact GEC6| unfold GzHandleSU.gz_ptrU; exact PTR]. }
        { right. pose proof ATOP_lo as ATL. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
          split; [clear - KPOS ALO ARS SCIO_LO; lia|].
          split; [clear - KPOS ALO ARS ATR AB47; lia|].
          split; [clear - A16; unfold SU_DS_FRAME in *; Z.div_mod_to_equations; lia|].
          split; [exists (Z_to_bv 64 0); exact CQ6| right; clear - PVR; lia]. }
        { intros e11 e12 e13 NS. exfalso. unfold GzqLeaf.gzerror_stores in NS. rewrite MODE1 in NS.
          rewrite (proj2 (Z.eqb_neq pv 0)) in NS by (clear - PTR; lia).
          rewrite (proj2 (Z.eqb_neq (ac_sp F - SU_DS_FRAME + 128) 0)) in NS by (clear - PVR PTR; lia).
          cbn in NS. discriminate NS. }
        intros m7 e11 e12 e13 STO CQ7 MU7 WM7 MI7.
        rewrite (ret_pc_even S39_RET_ERR) by (unfold S39_RET_ERR; cbn; lia).
         
        pose proof GEC6 as (_ & _ & _ & ER7 & _). unfold GzStateS.gz_s32 in ER7.
        assert (ER1' : - 2 ^ 31 <= GzStateS.gz_err g < 2 ^ 31) by (clear - ER7; lia).
        eapply (ss39_s5 _ _ (ac_sp F - SU_DS_FRAME) (GzStateS.gz_err g) m7 FR5 fc5); [exact ER1'| exact MI7| exact CQ7|].
        unfold GzqLeaf.gzeof_cells in GC5. destruct GC5 as (GC1 & GC2 & GC4 & GC5' & GC6 & GC7).
        assert (TRH7 : forall A cs, rw_cells psegsUS m5 A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F - SU_DS_FRAME + 128 ->
                         rw_cells psegsUS m7 A cs).
        { intros A cs RC HA1. eapply (rw_cells_transport psegsUS); [| exact MU7| exact WM7|].
          - eapply (rw_cells_transport psegsUS); [exact RC| exact MU6| exact WM6|]. cbn [disjoint_from]. split; [lia| exact I].
          - cbn [disjoint_from]. split; [lia| exact I]. }
        eapply (GzqLeafPfU.gzeof_stmtSU_proof _ pv (GzStateS.gz_mode g) (GzStateS.gz_past g) m7 FR5 fc5);
          [exact MI7| right; split; [split; [exact GC1|]; split; [exact GC2|]; split; [exact GC4|]; split; [exact GC5'|];
                      split; [apply TRH7; [exact GC6| cbn [cells_size csize]; clear - PVR; lia]
                             | apply TRH7; [exact GC7| cbn [cells_size csize]; clear - PVR; lia]]
                     | unfold GzHandleSU.gz_ptrU; exact PTR]|].
        intros ze11 ze12.
        set (vf := GzqS.gzeof_m g).
        assert (EVF : GzqLeaf.gzeof_val pv (GzStateS.gz_mode g) (GzStateS.gz_past g) = vf).
        { unfold GzqLeaf.gzeof_val, vf, GzqS.gzeof_m. rewrite (proj2 (Z.eqb_neq pv 0)) by (clear - P0; lia). reflexivity. }
        assert (VFR : -2^31 <= vf < 2^31).
        { unfold vf, GzqS.gzeof_m. unfold GzStateS.gz_ranges, GzStateS.gz_s32 in GR5.
          destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ); clear - GR5; lia. }
        rewrite EVF.
        rewrite (ret_pc_even S39_RET_EOF) by (unfold S39_RET_EOF; cbn; lia).
         
        eapply (ss39_s6 _ (Z_to_bv 64 vf) m7 FR5 fc5).
        apply evt_done.
        replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in MU7 by lia.
        assert (MU57 : munch [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] m5 m7)
          by (eapply munch_trans; [exact MU6 | exact MU7]).
        assert (WM57 : wmono psegsUS m5 m7) by (eapply wmono_trans; [exact WM6 | exact WM7]).
        pose proof NL5 as (V5x & REL5x & WF5x & CH5 & SCR5 & HP5 & BRK5 & AEF5 & SO5x & PAY5 & CFG5 & B15 & B25 & B35 & ERR5x
                           & SOP5 & PRE5 & SYS5x & SB5 & MEMI5 & ST5 & AUX5 & GZB5).
        lazymatch type of GZB5 with _ /\ _ => destruct GZB5 as [GZB5 ASTR5] | _ => idtac end.
        assert (ST7 : stk psegsUS m7 (ac_lo F) (ac_sp F)).
        { destruct (stk_split psegsUS m5 (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F) ST5
                      ltac:(unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [SA7 SB7].
          destruct (stk_split psegsUS m5 (ac_sp F - SU_DS_FRAME + 128) (ac_sp F - SU_DS_FRAME + 132) (ac_sp F) SB7
                      ltac:(unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [_ SC7].
          pose proof (stk_of_rw_cells psegsUS m7 _ _ CQ7) as SM7. rewrite cells_size_C4_39 in SM7.
          replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in SM7 by lia.
          assert (SPx : ac_lo F <= ac_sp F - SU_DS_FRAME /\ 0 <= SU_DS_FRAME) by (clear - KPOS ARS; lia).
          eapply (stk_merge psegsUS m7 (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F));
            [ eapply (stk_transport_disjoint psegsUS); [exact SA7 | exact MU57 | exact WM57 | cbn [disjoint_from]; clear; lia]
            | eapply (stk_merge psegsUS m7 _ (ac_sp F - SU_DS_FRAME + 132) (ac_sp F));
                [ exact SM7
                | eapply (stk_transport_disjoint psegsUS); [exact SC7 | exact MU57 | exact WM57 | cbn [disjoint_from]; clear; lia]
                | clear - SPx; unfold SU_DS_FRAME in *; lia ]
            | clear - SPx; unfold SU_DS_FRAME in *; lia ]. }
        assert (V7 : VAT psegsUS m7 (ac_sp F + SU_V_OFF) c4).
        { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V5 | exact MU57 | exact WM57 |].
          rewrite vcells_size. cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME in *; lia. }
        pose proof (HStoreKitSU.vm_rel_sd_h37U _ _ _ _ _ _ REL5 HSR6) as REL6. change (sd_h d5 HS6) with d6 in REL6, WF6.
        assert (MC7 : MemInvSUc librep hp F d6 st5 m7 c4).
        { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d6 d6 st5 m5 m7
                    [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] c4 c4);
            first [ exact AOK | exact MC6 | exact MU57 | exact WM57 | exact MI7 | exact ST7 | exact V7 | exact REL6
                  | exact WF6 | reflexivity | apply Z.le_refl
                  | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia)
                  | (match goal with |- ?G => idtac "MC7N_LEFT" G end; fail 1) ]. }
        assert (LX7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME) [CB 128 lx]).
        { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m5 _ _ 0 1 SPL5) as X. cbn in X. rewrite ?Z.add_0_r in X.
          eapply (rw_cells_transport psegsUS); [| exact MU7| exact WM7| cbn [cells_size csize disjoint_from]; lia].
          eapply (rw_cells_transport psegsUS); [exact X| exact MU6| exact WM6| cbn [cells_size csize disjoint_from]; lia]. }
        assert (LY7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME + 132) [CB 116 ly]).
        { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m5 _ _ 2 1 SPL5) as X. cbn in X.
          eapply (rw_cells_transport psegsUS); [| exact MU7| exact WM7| cbn [cells_size csize disjoint_from]; lia].
          eapply (rw_cells_transport psegsUS); [exact X| exact MU6| exact WM6| cbn [cells_size csize disjoint_from]; lia]. }
        assert (LOC7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME) [CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g)) ++ ly)]).
        { apply locals_merge39; [exact Llx| exact Lly|].
          apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ [CB 128 lx] [C4 (Z_to_bv 64 (GzStateS.gz_err g)); CB 116 ly])).
          split; [exact LX7|].
          apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g))] [CB 116 ly])).
          split.
          - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 128) by (cbn; lia) end. exact CQ7.
          - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 132) by (cbn; lia) end. exact LY7. }
        assert (SV5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
        { pose proof (cells_size_map_C8_39 sv) as CS. rewrite LSV in CS.
          eapply (DrvAgree.rw_cells_magree psegsUS _ m4 m5); [exact MAG5| exact SV4|].
          intros a Ha. rewrite CS in Ha. unfold SU_DS_SAVES_OFF in *. lia. }
        assert (SV7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
        { pose proof (cells_size_map_C8_39 sv) as CS. rewrite LSV in CS.
          eapply (rw_cells_transport psegsUS); [| exact MU7| exact WM7| rewrite CS; cbn [disjoint_from]; unfold SU_DS_SAVES_OFF; lia].
          eapply (rw_cells_transport psegsUS); [exact SV5| exact MU6| exact WM6| rewrite CS; cbn [disjoint_from]; unfold SU_DS_SAVES_OFF; lia]. }
        assert (FR7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME)
                        ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g)) ++ ly)] ++ map C8 sv)).
        { apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ _ _)). split; [exact LOC7|].
          match goal with |- rw_cells _ _ ?A _ =>
            replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
          exact SV7. }
        assert (GV1 : GzqS.gz_valid g = true).
        { unfold GzqS.gz_valid. rewrite MW. apply orb_true_r. }
        assert (ERRN : GzqS.gz_errnum g = GzStateS.gz_err g) by (unfold GzqS.gz_errnum; rewrite GV1; reflexivity).
        rewrite ERRN.
        match goal with |- context [@znote PState bptr ps_so set_so_ps ?L] =>
          change L with (SU_A39_note.rd39_line len (-1) (GzStateS.gz_err g) vf) end.
        assert (OBE : d_out_bytes d6 = d_out_bytes d4) by (unfold d6; rewrite ZX; reflexivity).
        assert (OB6 : d_out_bytes d6 + 239 < 2^63).
        { rewrite OBE, DO4. clear - RM3. lia. }
        assert (FRM5 : frm0 fc5) by exact FC5.
        eapply implMD_bind.
        { eapply (NOTE librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - SU_DS_FRAME) d6 st5 m7 c4
                    SU_A39_note.ZF_gz_read39
                    (SU_A39_note.rd39_line len (-1) (GzStateS.gz_err g) vf)
                    (SU_A39_note.rd39_args len (-1) (GzStateS.gz_err g) vf)
                    S39_FMT [] ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g)) ++ ly)] ++ map C8 sv));
            [ exact AOK
            | exact MC7
            | exact FR7
            | pose proof (cells_size_map_C8_39 sv) as CS; rewrite LSV in CS; cbn [cells_size app csize];
              clear - CS; unfold SU_DS_FRAME in *; lia
            | unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia
            | clear - KPOS A16 ALO ARS ATR AB47; lia
            | assert (VND : SU_VNOTE_DEPTH <= ARM_STACK_SU) by (apply Z.leb_le; vm_compute; reflexivity); clear - VND ARS; lia
            | cbn [u64s map app concat]; apply bytes_at_nil;
              pose proof ATOP_lo as ATL; pose proof (@ATOP_range rc) as AR; unfold ATOP_MIN, ATOP_MAX in AR;
              clear - ATL AR KPOS A16 ALO ARS ATR AB47; lia
            | exact SU_A39_note.rd39_fmt_static
            | apply SU_A39_note.rd39_args_static; clear - LENR ER1' VFR; lia
            | apply SU_A39_note.rd39_renders; clear - LENR ER1' VFR; lia
            | apply SU_A39_note.rd39_fp_calls
            | apply SU_A39_note.rd39_line_len
            | apply SU_A39_note.rd39_line_bytes
            | unfold zlength; cbn [length Z.of_nat]; clear - KPOS A16 ALO ARS ATR AB47; unfold SU_V_OFF in *; lia
            | exact OB6
            | exact FRM5 ]. }
        cbv beta. intros [] d8 st8 ms8 PO8.
        destruct PO8 as (o0 & o1 & o2 & p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & o3 & o4 & o5 & o6 & FR8 & fc8 & m8 & -> & FC8 & Ed8
                         & MC8 & FRM8 & PR78 & MU8 & WM8).
        cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
        rewrite (ret_pc_even S39_RET_NOTE) by (unfold S39_RET_NOTE; cbn; lia).
        set (ln39 := SU_A39_note.rd39_line len (-1) (GzStateS.gz_err g) vf) in *.
        pose proof (SU_A39_note.rd39_line_len len (-1) (GzStateS.gz_err g) vf) as LL1. fold ln39 in LL1.
        assert (M4 : mf (0 + 0 + 0) d d4).
        { apply (mf_trans (0 + 0) 0 d d3 d4); [apply (mf_trans 0 0 d d2 d3); [exact MF2| exact MF23| lia| lia]| exact MF34| lia| lia]. }
        assert (PC4' : d_pc d4 <= d_fe d4) by exact (PA_model.mf_pcfe _ _ _ M4).
        assert (AN45 : d_alloc_n d4 <= d_alloc_n d5 <= d_alloc_n d4 + 9) by (rewrite TKE; lia).
        assert (MF46 : mf 9 d4 d6).
        { unfold d6. clear - ZX AN45 PC4'. clearbody d4. rewrite ZX.
          constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). }
        assert (PC6 : d_pc d6 <= d_fe d6) by exact (PA_model.mf_pcfe _ _ _ MF46).
        assert (MF68 : mf 1 d6 (PA_model.vnote_d true ln39 d6))
          by (apply PA_model.vnote_d_mf; [clear - LL1; lia| exact PC6]).
        assert (MF08 : mf (0 + 0 + 0 + 9 + 1) d (PA_model.vnote_d true ln39 d6)).
        { eapply mf_trans; [| exact MF68| lia| lia]. eapply mf_trans; [exact M4| exact MF46| lia| lia]. }
        assert (KB8 : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME).
        { intros bk a8 Hb Hr.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5
                        (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
          pose proof (@ATOP_lo rc) as ATL. clear - R4 Hr ATL KPOS ALO ARS. lia. }
        assert (GT8 : GLOBALS_TOP <= ac_sp F - SU_DS_FRAME).
        { pose proof (@ATOP_range rc) as (ATL & _). assert (E : (GLOBALS_TOP <=? ATOP_MIN) = true) by (vm_compute; reflexivity).
          apply Z.leb_le in E. clear - E ATL KPOS ALO ARS. lia. }
        assert (PR57 : presSU F (winArmSU F) m5 m7).
        { eapply presSU_of_munchG39; [exact KB8| exact GT8| exact MU57| exact WM57|].
          apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq. clear - Hq.
          split; [right; unfold winDSU, SU_DS_SAVES_OFF; lia| lia]. }
        assert (PR08 : presSU F (winArmSU F) m m8).
        { eapply PA_fr_lib.presSU_trans; [| eapply presSU_monoG39; [exact PR78| intros q X; left; exact X]].
          eapply PA_fr_lib.presSU_trans; [| exact PR57].
          eapply PA_fr_lib.presSU_trans; [exact PRA4| exact PRA5]. }
        pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM8) as [LO8 SV8].
        match type of SV8 with rw_cells _ _ ?A _ =>
          replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV8
            by (clear - A16; cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
         
        change (0 <? -1) with false. cbv iota.
        apply implMD_ret_bind39U. apply implMD_ret.
        apply (ss39_s7 _ (-1) m8 FR8 fc8); [lia| intros _ | intros X; exfalso; clear - X; lia].
        apply evt_done.
        unfold arm_postSU. cbv beta iota.
        do 31 eexists. split; [reflexivity|].
        split; [exact FC8|]. split; [cbn; unfold DSL_LIBERR, DSL_OK; lia|].
        split; [eexists; exact MC8|].
        split; [exact SV8|]. split; [exact LO8|]. split; [exact PR08|].
        eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

  Theorem su39_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 39%N.
  Proof using FLAG GZCLOSE_STACK_SU GZEA GZOK GZR GZRD_LE GZREADX_DEPTH_SU GZRNR GZRRUN
    GZS0 GZS_LE HGET0 HPUT KEEP_IO KFILE KILLS LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV
    NOTE REPORT Z39S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
     
    assert (FS39 : SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX).
    { first [ exact (FSZ ltac:(lia)) | exact (proj1 (FSZ ltac:(lia))) ]. }
    assert (SAO : SysAbsentOk.sys_absent_ok (zt_sys (d_t d))).
    { exact (proj2 (FSZ ltac:(lia))). }
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((39 =? 27)%N) with false. change ((28 <=? 39)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge _ _) FS39).
    rewrite Z39S. unfold GzReadArmS.op_gz_read.
    rewrite <- S39_ENTRY_arm.
     
    apply PA_fr_lib.implM_prefix'. apply ss39_s0. apply evt_done.
    eapply implMD_bind.
    { unfold wz.
      eapply (HGET0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM
                LR_KINDS LR_HP_NZ F d st m c K_GZ (ac_sp F - SU_DS_FRAME));
        first [ exact AOK | exact MC | (cbn; tauto) | (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (match goal with |- ?G => idtac "SU39_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2. cbn [fst snd].
    set (pv := match w with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) in *.
    set (d2 := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    set (c2 := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    assert (MF2 : mf 0 d d2).
    { apply mf_sd_pc39. pose proof (vw_cur _ (di_wf _ DI)) as CUR. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    assert (DI2 : dinv d2).
    { apply dinv_sd_pc39; [exact DI|]. pose proof (vw_cur _ (di_wf _ DI)) as CUR.
      destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    rewrite (ret_pc_even S39_RET_HGET) by (unfold S39_RET_HGET; cbn; lia).
     
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22
                       & IB32 & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & G232).
    lazymatch type of G232 with _ /\ _ => destruct G232 as [G232 ASTR2] | _ => idtac end.
    pose proof (PA_lib.u8_pre_ofA hp F d2 st m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    pose proof REL2 as (E21 & E22 & E23 & E24 & E25 & _).
    set (P := to_bytes (d_prog d2)) in *.
    assert (PB2 : u8ro psegsUS m2 (mv_prog c2) P) by (rewrite E21; exact PAY2).
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    assert (PLO2 : mv_prog c2 + mv_prog_len c2 <= ac_lo F).
    { rewrite E21, E22. unfold zlength in *. lia. }
    eapply (PA_lib.implMD_run_bind (DslPrimD.dsl_bounded Lz SC_IO) (A26D.boundedD SC_IO));
      [intros st0; apply A26D.dsl_bounded_run|].
    pose proof (A26_sim.bounded_sim hp (ac_pay F) (ac_cfg F) SC_IO d2 c2 REL2 WF2) as (BB & REL3 & WF3 & K23).
    pose proof (A26_model.boundedD_prstep SC_IO d2) as PS3.
    destruct (A26D.boundedD SC_IO d2) as [b0 d3] eqn:EBD. cbn [fst snd] in BB, REL3, WF3, K23, PS3 |- *.
    fold P in BB, REL3.
    apply PA_fr_lib.implM_prefix'.
    eapply (ss39_s1 _ pv m2 FR fc).
    destruct (stk_split psegsUS m2 (ac_lo F) (ac_sp F - SU_DS_FRAME) (ac_sp F) ST2
                ltac:(unfold SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [STL2 STH2].
    eapply evt_cut; [eapply (U_u16_SU_proof.U_dsl_bounded_SU_proof (ac_sp F - SU_DS_FRAME) (ac_sp F + SU_V_OFF) c2 P 32768
                              (ac_lo F) m2);
                     [exact V2| exact PB2| exact MEMI2| exact PRE2| lia| exact STL2
                     | unfold SU_DS_FRAME, ARM_STACK_SU in *; lia| unfold SU_DS_FRAME, SU_V_OFF in *; lia| exact PLO2]|].
    cbv beta. intros ms3 (z1 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3 & STL3).
    rewrite (ret_pc_even S39_RET_BND) by (unfold S39_RET_BND; cbn; lia).
    assert (ESC : Z.of_N SC_IO = 32768) by reflexivity.
    rewrite ESC in BB. rewrite <- BB.
    set (c3 := set_pc c2 (H_u16.u16_pc c2 P)) in *.
    pose proof K23 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
    pose proof (PA_model.prstep_mf _ _ PS3 PC2) as MF23.
    pose proof (PA_model.prstep_dinv _ _ PS3 PC2 DI2) as DI3.
    assert (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F)).
    { eapply stk_merge; [exact STL3| eapply stk_transport_disjoint; [exact STH2| exact MU3| exact WM3|]
                        | unfold SU_DS_FRAME, ARM_STACK_SU in *; lia].
      cbn. unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *. split; [lia| split; [lia| exact I]]. }
    assert (DST3 : d_steps d3 = d_steps d2)
      by exact (af_steps _ _ (mf_arm_frame 0 d2 d3 MF23 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    assert (MC3 : MemInvSUc librep hp F d3 st m3 c3).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d3 st m2 m3 _ c2 c3 AOK MC2 MU3 WM3);
        try first [exact MI3| exact ST3| exact V3| exact REL3| exact WF3| exact E3A| exact E3H| exact E3T| exact E3B| exact E3P
                  | exact E3C| exact E3S| exact E3N| exact DST3| exact (Z.eq_le_incl _ _ (eq_sym DST3))| reflexivity].
      unfold PA_fr_lib.wbelow. repeat constructor; cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
     
    apply evt_done.
    pose proof MC3 as (LA3 & LBL3 & V3m & REL3m & WF3m & CH3m & SCR3 & HP3 & CB3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23
                       & IB33 & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3m & AUX3 & G233).
    lazymatch type of G233 with _ /\ _ => destruct G233 as [G233 ASTR3] | _ => idtac end.
    pose proof (PA_lib.u8_pre_ofA hp F d3 st m3 c3 LA3 LBL3 AOK V3m REL3m WF3m CH3m HP3 IB13 IB23 IB33) as (WFC3 & PRE3 & PPOS3 & PTOP3).
    pose proof REL3m as (E31 & E32 & E33 & E34 & E35 & _).
    pose proof REL3m as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB3 & ENB3).
    assert (P3E : to_bytes (d_prog d3) = P) by (rewrite E3P; reflexivity).
    rewrite P3E in PRE3.
    assert (FOK3 : dsl_flag_spec_r2.flag_ok c3).
    { pose proof (vw_bits _ WF3m) as RB. pose proof (vw_nbits _ WF3m) as RNB. unfold dsl_flag_spec_r2.flag_ok. rewrite EB3, ENB3. lia. }
    destruct (stk_split _ _ _ (ac_sp F - SU_DS_FRAME) _ ST3m ltac:(unfold SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [STlo3 SThi3].
    pose proof (PA_model.flag_sim hp (ac_pay F) (ac_cfg F) d3 c3 REL3m WF3m) as (FV & REL4 & WF4 & DK4).
    rewrite P3E in FV, REL4.
    pose proof (PA_model.flagD_mf d3 (DinvKeepD.dinv_pc d3 DI3)) as MF34. pose proof (PA_model.flagD_dinv d3 DI3) as DI4.
    eapply (PA_lib.implMD_run_bind _ PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|].
    set (wb := fst (PA_model.flagD d3)) in *. set (d4 := snd (PA_model.flagD d3)) in *.
    apply PA_fr_lib.implM_prefix'.
    eapply (ss39_s2 _ (Z.of_N b0) m3 FR fc).
    eapply evt_cut.
    { eapply (FLAG (ac_sp F - SU_DS_FRAME) (ac_sp F + SU_V_OFF) c3 P (ac_lo F) m3 FR fc);
        [exact V3| exact PB3| exact MI3| exact PRE3| exact FOK3| exact STlo3| unfold SU_DS_FRAME, ARM_STACK_SU in *; lia
        | unfold SU_DS_FRAME, SU_V_OFF, ARM_STACK_SU in *; lia
        | clear - E31 E32 PTOP3 ALO; unfold zlength in *; lia]. }
    cbv beta. intros ms4 (y51 & y511 & y512 & y513 & m4 & -> & MU4 & WM4 & MI4 & V4 & PB4 & STlo4).
    rewrite (ret_pc_even S39_RET_FLAG) by (unfold S39_RET_FLAG; cbn; lia).
    rewrite <- FV. unfold wz.
    set (c4 := dsl_flag_spec_r2.flag_vmc c3 P) in *.
    assert (ST4 : stk psegsUS m4 (ac_lo F) (ac_sp F))
      by (eapply stk_merge; [exact STlo4| eapply stk_transport_disjoint; [exact SThi3| exact MU4| exact WM4| cbn; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia]
          | unfold SU_DS_FRAME, ARM_STACK_SU in *; lia]).
    assert (DST4 : d_steps d4 = d_steps d3)
      by exact (af_steps _ _ (mf_arm_frame 0 d3 d4 MF34 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    pose proof DK4 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (MC4 : MemInvSUc librep hp F d4 st m4 c4).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d3 d4 st m3 m4 _ c3 c4 AOK MC3 MU4 WM4);
        try first [exact MI4| exact ST4| exact V4| exact REL4| exact WF4| exact KA| exact KH| exact KT| exact KB| exact KP| exact KC
                  | exact KS| exact KN| exact DST4| exact (Z.eq_le_incl _ _ (eq_sym DST4))
                  | (subst c4; unfold dsl_flag_spec_r2.flag_vmc; vmcbn; reflexivity)].
      unfold PA_fr_lib.wbelow.
      repeat (apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|]).
      apply Forall_nil. }
     
    assert (SV4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8_39 sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [| exact MU4| exact WM4
        | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3
        | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [exact SV| exact MU2| exact WM2
        | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia]. }
    assert (LOC4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply (rw_cells_transport psegsUS); [| exact MU4| exact WM4
        | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3
        | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [exact LOC| exact MU2| exact WM2
        | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia]. }
    assert (PRA23 : presSU F (winArmSU F) m2 m3).
    { eapply (PA_minv.presSU_arm F st LA2 LBL2 m2 m3 _ []); [exact HP2| exact AOK| exact MU3| exact WM3| | intros iv []].
      apply PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
      apply PA_minv.wpres_cons_stk; [unfold SU_DS_FRAME, ARM_STACK_SU in *; lia| unfold SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia|].
      apply PA_minv.wpres_nil. }
    assert (PRA34 : presSU F (winArmSU F) m3 m4).
    { eapply (PA_minv.presSU_arm F st LA3 LBL3 m3 m4 _ []); [exact HP3| exact AOK| exact MU4| exact WM4| | intros iv []].
      apply PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
      apply PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
      apply PA_minv.wpres_cons_stk; [unfold SU_DS_FRAME, ARM_STACK_SU in *; lia| unfold SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia|].
      apply PA_minv.wpres_nil. }
    assert (PRA4 : presSU F (winArmSU F) m m4).
    { eapply PA_fr_lib.presSU_trans; [eapply presSU_monoG39; [exact PR2| intros q X; left; exact X]|].
      eapply PA_fr_lib.presSU_trans; [exact PRA23| exact PRA34]. }
    assert (MFA : arm_frame d d4).
    { assert (M3 : mf (0 + 0) d d3) by (apply (mf_trans 0 0 d d2 d3); [exact MF2| exact MF23| lia| lia]).
      assert (M4 : mf (0 + 0 + 0) d d4) by (apply (mf_trans (0 + 0) 0 d d3 d4); [exact M3| exact MF34| lia| lia]).
      apply (mf_arm_frame (0 + 0 + 0) d d4 M4). unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia. }
     
    eapply (ss39_s3 _ pv (Z.of_N b0) (Z.b2z wb) m4 FR fc); [exact A0R| |].
    -  
      intros PZ. apply evt_done.
      destruct w as [[slot e]|].
      + exfalso. destruct FOUND as (_ & _ & _ & _ & _ & P0). unfold pv in PZ. lia.
      + cbv iota. apply implMD_ret. apply evt_done.
        unfold arm_postSU.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
        split; [exists c4; exact MC4|].
        split; [exact SV4|]. split; [exact LOC4|]. split; [exact PRA4| exact MFA].
    -  
      intros PNZ.
      destruct w as [[slot e]|]; [| exfalso; apply PNZ; reflexivity].
      assert (PVE : pv = nthN slot (pws c) 0) by reflexivity.
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0). rewrite <- PVE in HPA, P0.
      apply evt_done.
      destruct (proj1 (MemInvSUc_NL librep hp F d4 st m4 c4) MC4) as (LA4 & LBL4 & NL4 & LR4).
      pose proof NL4 as (V4n & REL4n & WF4n & CH4n & SCR4 & HP4 & BRK4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34
                         & ERR4 & UP4 & UR4 & SYS4 & SB4 & MEMI4 & ST4n & AUX4 & GZB4).
      lazymatch type of GZB4 with _ /\ _ => destruct GZB4 as [GZB4 ASTR4] | _ => idtac end.
      destruct (LR_KINDS m4 d4 (pws c4) LA4 LBL4 LR4) as (KE & KG & _).
       
      assert (DF2 : d_h d2 = d_h d /\ d_t d2 = d_t d /\ d_blocks d2 = d_blocks d /\ d_alloc_n d2 = d_alloc_n d
                    /\ d_out_bytes d2 = d_out_bytes d /\ d_steps d2 = d_steps d).
      { unfold d2. destruct d; cbn; repeat split. }
      destruct DF2 as (DH2 & DT2 & DB2 & DN2 & DO2 & DS2).
      assert (DH4 : d_h d4 = d_h d) by (rewrite KH, E3H; exact DH2).
      assert (DT4 : d_t d4 = d_t d) by (rewrite KT, E3T; exact DT2).
      assert (DB4 : d_blocks d4 = d_blocks d) by (rewrite KB, E3B; exact DB2).
      assert (AN4 : d_alloc_n d4 = d_alloc_n d) by (rewrite KN, E3N; exact DN2).
      assert (DO4 : d_out_bytes d4 = d_out_bytes d) by (rewrite KOB, E3OB; exact DO2).
      assert (DS4 : d_steps d4 = d_steps d) by (rewrite DST4, DST3; exact DS2).
      assert (MH4 : mv_h c4 = mv_h c) by (unfold c4, c3, c2, dsl_flag_spec_r2.flag_vmc; vmcbn; reflexivity).
      assert (PWS4 : pws c4 = pws c) by (unfold pws; rewrite MH4; reflexivity).
      assert (EIN : In e (d_h d4)).
      { rewrite DH4, EE. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WF4n) as HL. rewrite DH4 in HL. lia. }
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      rewrite HPG. cbv zeta iota.
      assert (HPG4 : h_p (nthN slot (d_h d4) h_empty) = Some (ZO_gz g)) by (rewrite DH4, <- EE; exact HPG).
      assert (HPGd : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite <- EE; exact HPG).
      pose proof (KG slot g SL HPG4) as GHI. rewrite PWS4, <- PVE in GHI.
      set (len := Z.of_N b0) in *.
      assert (LENR : 0 <= len <= 32768).
      { rewrite BB. unfold H_bounded.bounded_val, H_bounded.cap_clamp.
        match goal with |- 0 <= ?x mod (?c + 1) <= _ =>
          assert (CE : c = 32768) by (vm_compute; reflexivity); rewrite CE; pose proof (Z.mod_pos_bound x (32768 + 1) ltac:(lia)); lia
        end. }
      clearbody len.
       
      pose proof GHI as (HREP & HHI & HIH).
      pose proof (LR_BLKS m4 _ (pws c4) LA4 LBL4 LR4) as (PBK4 & LBR4).
      assert (ND4 : List.NoDup (map fst (d_blocks d4))) by exact (proj2 (di_ids _ DI4)).
      assert (NB4 : List.NoDup (map blk_id LBL4)).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as NDA. rewrite !map_app in NDA.
        apply NoDup_app_remove_l in NDA. apply NoDup_app_remove_l in NDA. exact NDA. }
      pose proof (GzInHeapS.gz_in_heap_slotS d4 (ac_lb F ++ LA4) LBL4 slot g HPG4 ND4 PBK4 LBR4 NB4) as GIH.
      assert (GND : List.NoDup (GzStateS.gz_blks g)) by (destruct GIH as [X _]; exact (proj1 (stdpp.base.NoDup_ListNoDup _) X)).
      assert (SW4 : SysState.sys_wf (zt_sys (d_t d4))) by exact (SysCellsP.sys_cells_wf _ _ _ _ SYS4).
      assert (LOC4X : GzLocaleP.LOCALE_OK psegsUS m4 (Z_to_bv 64 RATP)) by exact (GzPutArmSitesU.loc_presSU F m m4 XK PRA4).
      assert (RAE : bv_unsigned (Z_to_bv 64 S39_RET_READ) mod 2 = 0) by (unfold S39_RET_READ; vm_compute; reflexivity).
      assert (GRC : GzCloseS.GZCLOSE_STACK_S <= ARM_STACK_SU) by (apply Z.leb_le; vm_compute; reflexivity).
      assert (SCIO_LO : SU_SC_IO + 32769 <= ac_lo F).
      { pose proof ATOP_range as (AR1 & _).
        assert (E : (SU_SC_IO + 32769 <=? ATOP_MIN) = true) by (vm_compute; reflexivity). apply Z.leb_le in E. lia. }
      assert (KPOS : 0 <= SU_SC_IO /\ 0 <= ARM_STACK_SU /\ 0 <= SU_TR_FRAME /\ 0 <= SU_DS_FRAME)
        by (repeat split; apply Z.leb_le; vm_compute; reflexivity).
      pose proof (vw_alloc_n _ WF4n) as WA4.
      assert (ENT : GzRdDinvS.rd_entry g).
      { split; [exact (GZOK _ _ _ _ GHI GND)|]. intros MR.
        destruct (HHI MR) as (_ & RWQ & RUI0 & RWB0 & _). exact (conj RWQ (conj RUI0 RWB0)). }
      destruct (GZRRUN g len ENT ltac:(lia)) as [j RUN].
      destruct (RUN (ZHooksS.gs0 d4) SW4) as (ga1 & gs1 & es1 & RR1 & LG1 & SC1 & CF1 & EV1 & TK1 & NT1 & RQ1 & PK1 & SW1 & REL1).
       
      assert (ERRD4 : - 2^31 <= DslZlibS.zt_errno (d_t d4) < 2^31) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.Arm39Facts.errno_rng_of_ztinv d4 (LR_ZTINV _ _ _ _ _ LR4)).
      assert (PTR : 0 < pv /\ pv mod 8 = 0).
      { split; [lia|].
        destruct HREP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                          & BI & _).
        destruct BI as (k & Lk & Ak & Sk).
        pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KIN))))) as (R1 & R2 & _).
        rewrite <- Ak. Z.div_mod_to_equations. lia. }
      pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
       
      assert (FSZ1 : (28 <= 39)%N -> SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX)
        by (intros HN; first [exact (proj1 (FSZ HN)) | exact (FSZ HN)]).
      destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_READ) as [MR|MNR].
      +  
        exact (su39_read_route F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM FSZ1 GR XK FS39 SAO A16 ALO ARS ATR AB47 INB PKC slot e y1 y11 y12 y13 y14 y15 m2 MC2 A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 MF2 DI2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 LR2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 G232 WFC2 PRE2 PPOS2 PTOP2 E21 E22 E23 E24 E25 PB2 PC2 PLO2 b0 d3 EBD len BB REL3 WF3 K23 PS3 STL2 STH2 z1 z11 z12 z13 z14 z15 m3 MU3 WM3 MI3 V3 PB3 STL3 ESC E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE MF23 DI3 ST3 DST3 MC3 LA3 LBL3 V3m REL3m WF3m CH3m SCR3 HP3 CB3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3m AUX3 G233 WFC3 PRE3 PPOS3 PTOP3 E31 E32 E33 E34 E35 EB3 ENB3 P3E FOK3 STlo3 SThi3 FV REL4 WF4 DK4 MF34 DI4 y51 y511 y512 y513 m4 MU4 WM4 MI4 V4 PB4 STlo4 ST4 DST4 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE MC4 SV4 LOC4 PRA23 PRA34 PRA4 MFA PNZ PVE LA4 LBL4 NL4 LR4 V4n REL4n WF4n CH4n SCR4 HP4 BRK4 AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 MEMI4 ST4n AUX4 GZB4 KE KG DH2 DT2 DB2 DN2 DO2 DS2 DH4 DT4 DB4 AN4 DO4 DS4 MH4 PWS4 EIN KGZ g HPG HPG4 HPGd GHI LENR HREP HHI HIH PBK4 LBR4 ND4 NB4 GIH GND SW4 LOC4X RAE GRC SCIO_LO KPOS WA4 ENT j RUN ga1 gs1 es1 RR1 LG1 SC1 CF1 EV1 TK1 NT1 RQ1 PK1 SW1 REL1 ERRD4 PTR RM1 RM2 RM3 MR).
      +  
        exact (su39_nr_route F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM FSZ1 GR XK FS39 SAO A16 ALO ARS ATR AB47 INB PKC slot e y1 y11 y12 y13 y14 y15 m2 MC2 A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 MF2 DI2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 LR2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 G232 WFC2 PRE2 PPOS2 PTOP2 E21 E22 E23 E24 E25 PB2 PC2 PLO2 b0 d3 EBD len BB REL3 WF3 K23 PS3 STL2 STH2 z1 z11 z12 z13 z14 z15 m3 MU3 WM3 MI3 V3 PB3 STL3 ESC E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE MF23 DI3 ST3 DST3 MC3 LA3 LBL3 V3m REL3m WF3m CH3m SCR3 HP3 CB3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3m AUX3 G233 WFC3 PRE3 PPOS3 PTOP3 E31 E32 E33 E34 E35 EB3 ENB3 P3E FOK3 STlo3 SThi3 FV REL4 WF4 DK4 MF34 DI4 y51 y511 y512 y513 m4 MU4 WM4 MI4 V4 PB4 STlo4 ST4 DST4 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE MC4 SV4 LOC4 PRA23 PRA34 PRA4 MFA PNZ PVE LA4 LBL4 NL4 LR4 V4n REL4n WF4n CH4n SCR4 HP4 BRK4 AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 MEMI4 ST4n AUX4 GZB4 KE KG DH2 DT2 DB2 DN2 DO2 DS2 DH4 DT4 DB4 AN4 DO4 DS4 MH4 PWS4 EIN KGZ g HPG HPG4 HPGd GHI LENR HREP HHI HIH PBK4 LBR4 ND4 NB4 GIH GND SW4 LOC4X RAE GRC SCIO_LO KPOS WA4 ENT j RUN ga1 gs1 es1 RR1 LG1 SC1 CF1 EV1 TK1 NT1 RQ1 PK1 SW1 REL1 ERRD4 PTR RM1 RM2 RM3 MNR).
  Qed.

   
  Theorem SU_A39_proof : SU_A39.SU_A39_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK39S BKK39S FLAG GZCLOSE_STACK_SU GZEA GZOK GZR GZRD_LE GZREADX_DEPTH_SU GZRNR
    GZRRUN GZS0 GZS_LE HGET0 HPUT KEEP_IO KFILE KILLS LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ
    LR_VM LR_ZTINV NOTE REPORT Z39S.
    unfold SU_A39.SU_A39_stmt. eapply arm_stmtSUxB_of0; [exact su39_core | exact BK39S | exact BKK39S].
  Qed.
End SU39.
