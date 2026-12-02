(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS GzqS GzqM GzqLeaf SysState ZHooksS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmt TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadArmS GzRdDinvS GzRdRun39.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzErrorS GzReadM GzReadFuel GzRdOpsM GzReadRun GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS GzRdSFuel GzBoundS GzBoundS_proof SysAbsentOk GzArmRdF2 GzRdErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadRunLenC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model PA_lib PA_stageS P_u16_u64 P_aflag PA_mut.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqRun GzRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzqStmtPS GzCallP GzCallConcP SchedRepS ZliftSRefileP ZliftSExitP ZliftSExitErrnoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzRepsC GzReadP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 WriteKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadRunW2Pf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdStepS GzRdStepPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBytesL GzBytesLC GzBytesS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzEAKeepLoad GzReadSzPf.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A40_bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRdOpsP GzReadNrPK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzArmCallP GzArmCallPf GzRefileMachS HStoreKitS GzArmCallBufP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRefileMachBufP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzInHeapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsCFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP GzqLocalsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From Stdlib Require Import Permutation.
From stdpp Require base.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzqArmLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hget0_siteS report_siteGPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require keep_siteOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require kill_stmtS hput_siteS keep_capS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require flag_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_Agzq_walk S_Agzq_walk2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A39_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A39.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
 
Definition FMT_gz_readS : list Z := str "gz_read len=%u rc=%d err=%d eof=%d" ++ [10; 0].
Definition read_lineS (n r e f : Z) : list Z :=
  s"gz_read len=" ++ udecZ n ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ e ++ s" eof=" ++ sdecZ f ++ nl.
Lemma line_gz_readS : forall n r e f, 0 <= n < 2^32 -> -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 -> -2^31 <= f < 2^31 ->
  renders FMT_gz_readS [PA_u n; PA_i r; PA_i e; PA_i f] (read_lineS n r e f).
Proof. intros n r e f R0 R1 R2 R3. unfold FMT_gz_readS, read_lineS, nl. pp_line. Qed.
Lemma read_lineS_len : forall n r e f, 1 <= zlength (read_lineS n r e f) <= 239.
Proof.
  intros n r e f. unfold read_lineS, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.udecZ_length n) as L0. pose proof (PA_model.sdecZ_length r) as L1.
  pose proof (PA_model.sdecZ_length e) as L2. pose proof (PA_model.sdecZ_length f) as L3.
  cbv delta [DslBytes.byte] in L0, L1, L2, L3.
  generalize dependent (udecZ n). generalize dependent (sdecZ r). generalize dependent (sdecZ e).
  generalize dependent (sdecZ f). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma read_lineS_bytes : forall n r e f, Forall (fun ch => 0 <= ch < 256) (read_lineS n r e f).
Proof.
  intros. unfold read_lineS, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

 
Local Lemma presS_of_munch_out39 : forall F (Wn : Z -> Prop) W (m m' : word -> option byte), munch W m m' -> wmono psegsS m m' ->
  (forall a, 0 <= a < 2^64 -> pclientS F Wn a -> outside W a) -> presS F Wn m m'.
Proof.
  intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
Qed.

 
Lemma implMD_ret_bind39 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsS (k a d) st Q ms -> implM psegsS (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.
Lemma implMD_bind_assoc39 : forall {A B C} (m0 : MD PState bptr DslZlibS.zt DslZlibS.zobj A)
    (g : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (f : B -> MD PState bptr DslZlibS.zt DslZlibS.zobj C) (d : DS) st Q ms,
  implM psegsS (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegsS (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply MonadX.implM_bind_assoc. exact H. Qed.

 
Local Lemma stk_store4_39 : forall (m m' : word -> option byte) lo hi q w, stk psegsS m lo hi -> munch [(q, q + 4)] m m' ->
  wmono psegsS m m' -> rw_cells psegsS m' q [C4 w] -> 0 <= q -> stk psegsS m' lo hi.
Proof.
  intros m m' lo hi q w (L0 & H0 & HS) MU WM [[_ HB] _] Q0. split; [exact L0|]. split; [exact H0|].
  intros a Ha. destruct (HS a Ha) as [W [b B]]. split; [apply WM; exact W|].
  destruct HB as (B0 & B1 & HB). cbn [cells_bytes cbytes app] in HB, B1.
  destruct (Z_lt_ge_dec a q) as [L|L]; [| destruct (Z_lt_ge_dec a (q + 4)) as [L2|L2]].
  - exists b. unfold mrd in *. rewrite MU; [exact B|]. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
  - assert (I4 : (Z.to_nat (a - q) < length (le4 w ++ []))%nat) by (rewrite app_nil_r, length_le4; lia).
    pose proof (HB _ I4) as HBi.
    destruct (nth_error (le4 w ++ []) (Z.to_nat (a - q))) as [x|] eqn:NE; [| apply nth_error_None in NE; lia].
    exists x. replace (wa a) with (wa (q + Z.of_nat (Z.to_nat (a - q)))) by (f_equal; lia). exact HBi.
  - exists b. unfold mrd in *. rewrite MU; [exact B|]. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
Qed.

 
Lemma opnd_pre_of_u8_39 : forall vA v payload, P_aflag.u8_pre vA v payload -> P_u16_u64.opnd_pre vA v payload.
Proof.
  intros vA v payload (W & _ & P0 & VB & L & LE & FE & PP & SEP).
  unfold P_u16_u64.opnd_pre. refine (conj W (conj _ (conj VB (conj L (conj LE (conj FE (conj _ SEP))))))); lia.
Qed.



Lemma zliftS_ext39 : forall {A} (garb : Z -> Z -> Z) (m1 m2 : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (d : DS),
  m1 (ZHooksS.hooksS garb) (ZHooksS.gs0 d) = m2 (ZHooksS.hooksS garb) (ZHooksS.gs0 d) ->
  @ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m1 d = @ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m2 d.
Proof.
  intros A garb m1 m2 d E. unfold ZHooksS.zliftS.
  match goal with |- bindD _ ?K1 d = bindD _ ?K2 d => change (K1 d d = K2 d d) end.
  cbv beta. rewrite E. reflexivity.
Qed.

 
Lemma ztinv_t39 : forall (d : DS) s e, ZtInvU.ztinv d -> - 2 ^ 31 <= e < 2 ^ 31 ->
  ZtInvU.ztinv (sd_t d (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s) e)).
Proof.
  intros d s e H HE. destruct d as [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ?]; destruct d_t;
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & _);
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
          (conj H12 HE)
          ))))))))))).
Qed.



Lemma mf_zexit_h39 : forall (d d' : DS) hs k, ZliftSExitP.zexit_shape d d' ->
  d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k -> 0 <= k -> d_pc d <= d_fe d -> mf k d (sd_h d' hs).
Proof.
  intros d d' hs k ZX A K P. unfold ZliftSExitP.zexit_shape in ZX. rewrite ZX. destruct d.
  constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

Section Post39.
  Context {rc : runConstT}.
  

  Lemma gz_call_post_nobuf39 : forall sp tp LB LBL (X : Z -> Prop) lo m st' d' m' LBL' fc' B,
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP PSpPres.rpres LibBlkMap.lbl_rel
      (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS rauxv_ok sp tp LB LBL
      (fun a => X a \/ GzReadP.no_buf a) lo m st' d' m' LBL' fc' B ->
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP PSpPres.rpres LibBlkMap.lbl_rel
      (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS rauxv_ok sp tp LB LBL X lo m st' d' m' LBL' fc' B.
  Proof.
    intros sp tp LB LBL X lo m st' d' m' LBL' fc' B ((MI & STK & AUX & HP & LBR & RP & SYSC & ERR & SCH & KL) & XP & ND & IDS).
    refine (conj (conj MI (conj STK (conj AUX (conj HP (conj LBR (conj _ (conj SYSC (conj ERR (conj SCH _)))))))))
                 (conj XP (conj ND IDS))).
    - eapply PSpPres.rpres_weaken; [exact RP| lia| intros b Hb; exact Hb|].
      intros a [[Xa|[]]|Ya]; [left; exact Xa| right; exact Ya].
    - intros k Hk. destruct (KL k Hk) as [K|K]; [left; exact K|].
      right. intros a Ha. destruct (K a Ha) as [Xa|[]]. exact Xa.
  Qed.
End Post39.

Section Locale39.
  Context {rc : runConstT}.
  

  Lemma locale_post39 : forall sp LB LBL (X : Z -> Prop) lo m st' d' m' LBL' fc' B,
    GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATP) ->
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP PSpPres.rpres LibBlkMap.lbl_rel
      (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS rauxv_ok sp (Z_to_bv 64 RATP) LB LBL X lo m st' d'
      m' LBL' fc' B ->
    (forall i, 0 <= i < 8 -> ~ X (bv_unsigned (Z_to_bv 64 RATP) - 48 + i)) ->
    GzLocaleP.LOCALE_OK psegsS m' (Z_to_bv 64 RATP).
  Proof.
    intros sp LB LBL X lo m st' d' m' LBL' fc' B (H48 & L & c & HL & Hc & Hrom) ((_ & _ & _ & _ & _ & HRP & _) & _) HXT.
    split; [exact H48|].
    pose proof (bv_unsigned_in_range 64 (Z_to_bv 64 RATP)) as Htp. change (bv_modulus 64) with (2 ^ 64) in Htp.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_at_bound _ _ _ _ Hc) as [HcA HcB].
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.csize] in HcB.
    destruct (GzDpostSeqP.gzpn_ro_c8_rom psegsS m' (bv_unsigned L + 40) ltac:(lia) ltac:(lia) Hrom) as [c' Hc'].
    exists L, c'. split; [|split; [exact Hc'|exact Hrom]].
    apply (GzDpostSeqP.gzpn_ro_cells_agree psegsS m m' _ _ HL).
    intros i Hi. cbn in Hi.
    destruct (GzCallConcP.gzc_tls_client (LB ++ LBL) (bv_unsigned sp) (Z.of_nat i) ltac:(lia)) as [Hcl Hxs].
    refine (proj1 (GzCallConcP.gzc_rpres_client (LB ++ LBL) (bv_unsigned sp) _ m m' _ HRP _ Hcl _)); [lia|].
    intros [HXa | HXs]; [exact (HXT (Z.of_nat i) ltac:(lia) HXa) | exact (Hxs HXs)].
  Qed.
End Locale39.

 
Lemma magree_of_munch39 : forall W (m m' : word -> option byte), munch W m m' -> wmono psegsS m m' ->
  DrvAgree.magree psegsS (fun a => outside W a) m m'.
Proof. intros W m m' MU WM a Ha Hp. split; [apply MU; rewrite wa_unsigned by lia; exact Hp| apply WM]. Qed.

 
Lemma dinv_zexit39 : forall (d d' : DS), dinv d -> ZliftSExitP.zexit_shape d d' ->
  ids_ok (d_blocks d') (d_alloc_n d') -> 0 <= d_alloc_n d' < 2^31 -> dinv d'.
Proof.
  intros d d' [W L A H0 B I] H IDS AN. unfold ZliftSExitP.zexit_shape in H. rewrite H.
  constructor; cbn; try assumption.
  destruct W; constructor; cbn; assumption.
Qed.

 
Lemma zliftS_exit_nolog39 : forall (segs : list Segment) {A} (garb : Z -> Z -> Z)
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

 
Lemma sx32_small39 : forall z, 0 <= z < 2^31 -> Z_to_bv 64 z = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 (Z_to_bv 64 z).
Proof.
  intros z Z. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32.
  rewrite (unsigned_lit z) by lia. f_equal.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 `div` 2) with 2147483648.
  rewrite Z.mod_small by lia. lia.
Qed.



Lemma prelro_sc_io39 : forall len, 0 <= len <= 32769 ->
  forall m1 m2 : mem, prelro_cells0 m1 -> (forall x : word, ~ GzReadP.in_buf S_SC_IO39 len (bv_unsigned x) -> m2 x = m1 x) ->
  prelro_cells0 m2.
Proof.
  intros len HL m1 m2 P1 E a Ha. rewrite E; [exact (P1 a Ha)|].
  assert (U : bv_unsigned (wz a) = a).
  { try unfold wz. apply unsigned_lit. unfold PRELRO_LO, PRELRO_HI in Ha. lia. }
  rewrite U. unfold GzReadP.in_buf, PRELRO_LO, PRELRO_HI, S_SC_IO39 in *. lia.
Qed.

 
Definition gz_rstep39 (g g1 : GzStateS.gzst) : Prop :=
  GzBoundS.gz_lowU g1 /\ GzBoundS.gz_sum g1 <= GzBoundS.gz_sum g + GzBoundS.GZ_STEP.

 
Lemma runU_set39 : forall (hs : list (handle DslZlibS.zobj)) (slot : N) (he : handle DslZlibS.zobj) (s : Z),
  (forall i g, (i < 16)%N -> h_p (nthN i hs h_empty) = Some (DslZlibS.ZO_gz g) -> GzBoundS.gz_runU s g) ->
  (forall g, h_p he = Some (DslZlibS.ZO_gz g) -> GzBoundS.gz_runU s g) ->
  forall i g, (i < 16)%N -> h_p (nthN i (set_nthN slot hs he) h_empty) = Some (DslZlibS.ZO_gz g) -> GzBoundS.gz_runU s g.
Proof.
  intros hs slot he s H Hhe i g Hi Hg.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.nthN_set_nthN_cases hs slot i he h_empty) as [E|E];
    rewrite E in Hg; [exact (Hhe g Hg)| exact (H i g Hi Hg)].
Qed.

Section Run39.
  Context {rc : runConstT}.
   
  Lemma minvc_runU39 : forall librep hp F d st m c, MemInvSc librep hp F d st m c ->
    forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (DslZlibS.ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g.
  Proof.
    intros librep hp F d st m c MC.
    destruct MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AE0 & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR &
                    SYS & SB & MEMI & ST & AUX & G23).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm] | _ => idtac end.
    exact G23.
  Qed.
End Run39.



Lemma gzread_rdWB39 : forall (g : GzStateS.gzst) (len : Z) (gh : ZHooksS.zgS) (r : Z) (bytes : list Z) (g' : GzStateS.gzst)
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

 
Lemma gzread_rstep39 : forall (g : GzStateS.gzst) (len : Z) (gh : ZHooksS.zgS) (r : Z) (bytes : list Z) (g' : GzStateS.gzst)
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
  gz_rstep39 g g'.
Proof.
  intros g len gh r bytes g' gh' RH MSG RW CP BND SWF FB LEN RUN.
  exact (GzRdStepPf.gzread_rstep g gh len GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) (r, bytes, g') gh'
           (conj (conj RH MSG) (conj RW (conj CP (conj BND (conj SWF FB))))) (le_n _) (le_n _) LEN RUN).
Qed.

Section Arm39S.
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
   
  Variable GZREADX_DEPTH_S : Z.

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
   
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis note_siteGS : note_siteGS.note_siteGS_stmt.
  Hypothesis hget0_siteS : hget0_siteS.hget0_siteS_stmt.
  Hypothesis FLAG : flag_siteS.P_dsl_flag_S_stmt.
   
  Hypothesis Z39S : zstepS 39%N = @GzReadArmS.op_gz_read PState bptr raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK39S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 39%N.
  Hypothesis BKK39S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 39%N.
   
   
  Hypothesis GZRD_LE : 0 <= GZREADX_DEPTH_S <= ArmStmtS.ARM_STACK_S.
  Hypothesis GZR : @GzReadPW2.gzread_stmtPW2 rc DPSImg.psegsS AddrPS.d_fabsent RHEAP PSpPres.rpres LibBlkMap.lbl_rel
                     (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS rauxv_ok RATP prelro_cells0
                     rclient_addr LibBlkMap.bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gzread GZREADX_DEPTH_S.
   
  Hypothesis GZRNR : @GzReadNrPK.gzread_nr_stmtPK rc DPSImg.psegsS AddrPS.d_fabsent RHEAP PSpPres.rpres LibBlkMap.lbl_rel
                       (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS rauxv_ok RATP prelro_cells0
                       LibBlkMap.bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gzread GZREADX_DEPTH_S.
  Hypothesis GZE : GzqStmtPS.gzerror_stmtPS.
  Hypothesis GZF : GzqStmtPS.gzeof_stmtPS.
  

  #[local] Abbreviation KD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz raw_malloc raw_free).
  Hypothesis REPS : report_siteGPS.report_siteGPS_stmt.
  Hypothesis KEEP_IO : keep_siteOS.keep_siteOS_static_stmt GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC
                         GzRepsC.gz_whinvC librep hp.
  Hypothesis KILLS : kill_stmtS.KILL_S_stmt KD KI KG librep hp.
  Hypothesis HPUT : hput_siteS.hput_siteS_stmt KD KI KG GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC
                      GzRepsC.gz_whinvC librep hp.
  Hypothesis KFILE : forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
    hput_siteS.pend_lawsS KD KI KG GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp
      (keep_capS.keep_viewS librep bs pv) kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs)).
   
  Hypothesis GZOK : forall m L p g,
    GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m L p g ->
    List.NoDup (GzStateS.gz_blks g) -> GzCloseRunS.gzclose_ok g.
  

  Hypothesis GZEA : forall m L p g,
    GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m L p g ->
    GzStateS.gz_mode g = GzStateS.GZ_READ ->
    (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0).
  

  Hypothesis GZS0 : forall m L p g,
    GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m L p g ->
    GzStateS.gz_mode g = GzStateS.GZ_READ ->
    (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0).
  

  Hypothesis ERRNO_RNG : forall (d : DS), ZtInvU.ztinv d -> - 2^31 <= DslZlibS.zt_errno (d_t d) < 2^31.
   
  Hypothesis GZRRUN : GzRdRun39.gzread_run_stmt.
  

  Hypothesis GZRBYTES : forall (g : GzStateS.gzst) (len : Z) (gh : ZHooksS.zgS) (r : Z) (bytes : list Z) (g' : GzStateS.gzst)
      (gh' : ZHooksS.zgS),
    GzBytesL.RB GzBytesLC.WBc g -> GzBytesLC.Ib gh ->
    GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) (ZHooksS.hooksS ZHooksD.G0)
      GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g gh = Prog.MRet ((r, bytes, g'), gh') ->
    Forall (fun b => 0 <= b < 256) bytes.

   
  Lemma arm39_rd_tail2 :
    forall (F : actxS)
      (d : dstate bptr zt zobj)
      (st : PState)
      (ra : bv 64)
      (t0 : bv 64)
      (t1 : bv 64)
      (t2 : bv 64)
      (a0 : bv 64)
      (a1 : bv 64)
      (a2 : bv 64)
      (a3 : bv 64)
      (a4 : bv 64)
      (a5 : bv 64)
      (a6 : bv 64)
      (a7 : bv 64)
      (s2 : bv 64)
      (s3 : bv 64)
      (s4 : bv 64)
      (s5 : bv 64)
      (s6 : bv 64)
      (s7 : bv 64)
      (s8 : bv 64)
      (s9 : bv 64)
      (s10 : bv 64)
      (s11 : bv 64)
      (t3 : bv 64)
      (t4 : bv 64)
      (t5 : bv 64)
      (t6 : bv 64)
      (sv : list (bv 64))
      (loc : list (bv 8))
      (FR : bvmap 5 (bv 64))
      (fc : bv 32)
      (m : forall _ : bv 64, option (bv 8))
      (AOK : @sactx_ok rc F)
      (c : vmc)
      (MC : @MemInvSc rc librep hp F d st m c)
      (DI : dinv d)
      (ROOM : arm_room d)
      (NB0 : @eq Z (@d_nbits bptr zt zobj d) 0)
      (LSV : @eq nat (@Datatypes.length (bv 64) sv) 13%nat)
      (SV : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv))
      (LOC : rw_cells psegsS m (Z.sub (ac_sp F) 336) (@cons cell (CB 232 loc) (@nil cell)))
      (FRM : frm0 fc)
      (GRM : gz_roomS d)
      (EXK : ExitKitP.exit_kitP m)
      (A16 : @eq Z (Z.modulo (ac_sp F) 16) 0)
      (ALO : Z.le (@ATOP rc) (ac_lo F))
      (ARS : Z.le (Z.add (ac_lo F) 65536) (Z.sub (ac_sp F) 336))
      (ATR : Z.le (Z.add (ac_sp F) 1232) (ac_ab F))
      (AB47 : Z.le (ac_ab F) (Z.pow 2 47))
      (INB : @In block (ac_buf F) (ac_lb F))
      (PKC : @eq Z (pk_cfg (ac_k F)) (ac_cfg F))
      (AL : Z.le 140735332483072 (@ATOP rc))
      (RM1 : Z.le (@d_pc bptr zt zobj d) (@d_fe bptr zt zobj d))
      (RM2 : Z.lt (Z.add (@d_alloc_n bptr zt zobj d) 64) (Z.pow 2 31))
      (RM3 : Z.lt (Z.add (@d_out_bytes bptr zt zobj d) (Z.mul 239 64)) (Z.pow 2 62))
      (FS39 : Z.le (SysState.sysm_file_size (zt_sys (@d_t bptr zt zobj d))) SysState.FILE_MAX)
      (SPD16 : @eq Z (Z.modulo (Z.sub (ac_sp F) 336) 16) 0)
      (slot : N)
      (e : handle zobj)
      (y13 : bv 64)
      (y14 : bv 64)
      (y15 : bv 64)
      (y16 : bv 64)
      (m2 : forall _ : bv 64, option (bv 8)),
    let d2 : dstate bptr zt zobj := @sd_pc bptr zt zobj d (hget0_siteS.hget0_pcS d) in
    let c2 : vmc := set_pc c (hget0_siteS.hget0_pcS d) in
    forall (MC2 : @MemInvSc rc librep hp F d2 st m2 c2),
    let pv : Z := hget0_siteS.hget0_a0S c (@Some (prod N (handle zobj)) (@pair N (handle zobj) slot e)) in
    forall (A0R : and (Z.le 0 pv) (Z.lt pv (Z.pow 2 64)))
      (SL : N.lt slot 16)
      (EE : @eq (handle zobj) e (@nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj)))
      (HK : @eq Z (@h_kind zobj e) K_GZ)
      (HPN : not (@eq (option zobj) (@h_p zobj e) (@None zobj)))
      (HPA : hp (@h_p zobj e) pv)
      (P0 : Z.lt 0 pv)
      (MU2 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@nil (prod Z Z))) m m2)
      (WM2 : wmono psegsS m m2)
      (PR2 : presS F (winVS F) m m2)
      (PCB : and (Z.le (@d_pc bptr zt zobj d) (hget0_siteS.hget0_pcS d)) (Z.le (hget0_siteS.hget0_pcS d) (@d_fe bptr zt zobj d)))
      (DH2 : @eq (list (handle zobj)) (@d_h bptr zt zobj d2) (@d_h bptr zt zobj d))
      (PC2 : Z.le (@d_pc bptr zt zobj d2) (@d_fe bptr zt zobj d2))
      (MF2 : mf 0 d d2)
      (LA2 : list block)
      (LBL2 : list block)
      (V2 : VAT psegsS m2 (Z.add (ac_sp F) S_V_OFF) c2)
      (REL2 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d2 c2)
      (WF2 : @vm_wf zt zobj d2)
      (CH2 : arena_chain psegsS m2 (mv_arena c2) (@d_arena bptr zt zobj d2) LA2)
      (SCR2 : scratch_ok m2 d2 LA2)
      (HP2 : @RHEAP rc st (@app block (ac_lb F) (@app block LA2 LBL2)) m2)
      (BRK2 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried))
      (LR2 : librep m2 d2 (pws c2) LA2 LBL2)
      (AEF2 : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m2 d2)
      (SO2 : stdout_file m2 (ps_so st)),
    let P : list (bv 8) := to_bytes (@d_prog bptr zt zobj d2) in
    forall (PAY2 : bytes_at psegsS m2 (ac_pay F) P)
      (CFG2 : bytes_at psegsS m2 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d2)))
      (IB12 : Z.le (blk_addr (ac_buf F)) (ac_cfg F))
      (IB22 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d2))) (ac_pay F))
      (IB32 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d2))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F))))
      (ERR2 : rw_cells psegsS m2 RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d2)))) (@nil cell)))
      (UP2 : stdout_ptr_cells m2)
      (UR2 : prelro_cells0 m2)
      (SYS2 : TrampSysStmtS.sys_cells m2 (zt_sys (@d_t bptr zt zobj d2)))
      (SB2 : sbufs_cellsS m2)
      (MEMI2 : mem_inv psegsS m2)
      (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F))
      (WFC2 : vmc_wf c2)
      (PRE2 : P_aflag.u8_pre (Z.add (ac_sp F) S_V_OFF) c2 P)
      (PPOS2 : Z.lt 0 (ac_pay F))
      (PTOP2 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d2))) (@ATOP rc))
      (b0 : N)
      (d3 : dstate bptr zt zobj)
      (EBD : @eq (prod N (dstate bptr zt zobj)) (A26D.boundedD SC_IO d2) (@pair N (dstate bptr zt zobj) b0 d3))
      (BB : @eq Z (Z.of_N b0) (PA_stageS.bounded_val c2 P (Z.of_N SC_IO)))
      (REL3 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d3 (set_pc c2 (TakeModelS.u16_pc c2 P)))
      (WF3 : @vm_wf zt zobj d3)
      (K23 : PA_model.dkeep d2 d3)
      (PS3 : PA_model.prstep d2 d3)
      (PB2 : u8ro psegsS m2 (mv_prog c2) P)
      (z11 : bv 64)
      (z12 : bv 64)
      (z13 : bv 64)
      (z14 : bv 64)
      (m3 : forall _ : bv 64, option (bv 8))
      (MU3 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@nil (prod Z Z))) m2 m3)
      (WM3 : wmono psegsS m2 m3)
      (MI3 : mem_inv psegsS m3),
    let c3 : vmc := set_pc c2 (@snd Z Z (P_u16_u64.u16_fun (mv_frame_end c2) P (mv_pc c2))) in
    forall (V3 : VAT psegsS m3 (Z.add (ac_sp F) S_V_OFF) c3)
      (PB3 : u8ro psegsS m3 (mv_prog c2) P)
      (PW : vmc_wf c2)
      (PLE : Z.le (mv_pc c2) (mv_frame_end c2)),
    let u : Z := @fst Z Z (P_u16_u64.u16_fun (mv_frame_end c2) P (mv_pc c2)) in
    forall (UB : and (Z.le 0 u) (Z.lt u 65536))
      (len : Z)
      (B0E : @eq Z (Z.of_N b0) len)
      (E3P : @eq (list Z) (@d_prog bptr zt zobj d3) (@d_prog bptr zt zobj d2))
      (E3C : @eq (list Z) (@d_cfg bptr zt zobj d3) (@d_cfg bptr zt zobj d2))
      (E3F : @eq Z (@d_fe bptr zt zobj d3) (@d_fe bptr zt zobj d2))
      (E3H : @eq (list (handle zobj)) (@d_h bptr zt zobj d3) (@d_h bptr zt zobj d2))
      (E3T : @eq zt (@d_t bptr zt zobj d3) (@d_t bptr zt zobj d2))
      (E3A : @eq (list (prod bptr Z)) (@d_arena bptr zt zobj d3) (@d_arena bptr zt zobj d2))
      (E3B : @eq (list (prod N (prod bptr Z))) (@d_blocks bptr zt zobj d3) (@d_blocks bptr zt zobj d2))
      (E3S : @eq Z (@d_sched32 bptr zt zobj d3) (@d_sched32 bptr zt zobj d2))
      (E3N : @eq Z (@d_alloc_n bptr zt zobj d3) (@d_alloc_n bptr zt zobj d2))
      (E3OB : @eq Z (@d_out_bytes bptr zt zobj d3) (@d_out_bytes bptr zt zobj d2))
      (E3OW : @eq Z (@d_out_written bptr zt zobj d3) (@d_out_written bptr zt zobj d2))
      (E3DG : @eq Z (@d_digest bptr zt zobj d3) (@d_digest bptr zt zobj d2))
      (E3TE : @eq bool (@d_terse bptr zt zobj d3) (@d_terse bptr zt zobj d2))
      (MC3 : @MemInvSc rc librep hp F d3 st m3 c3)
      (MF23 : mf 0 d2 d3)
      (MF3 : mf 0 d d3)
      (PC3 : Z.le (@d_pc bptr zt zobj d3) (@d_fe bptr zt zobj d3))
      (SV2 : rw_cells psegsS m2 (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv))
      (LOC2 : rw_cells psegsS m2 (Z.sub (ac_sp F) 336) (@cons cell (CB 232 loc) (@nil cell)))
      (SV3 : rw_cells psegsS m3 (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv))
      (LOC3 : rw_cells psegsS m3 (Z.sub (ac_sp F) 336) (@cons cell (CB 232 loc) (@nil cell)))
      (PRA3 : presS F (winArmS F) m m3)
      (LA3 : list block)
      (LBL3 : list block)
      (V3' : VAT psegsS m3 (Z.add (ac_sp F) S_V_OFF) c3)
      (REL3' : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF3' : @vm_wf zt zobj d3)
      (CH3 : arena_chain psegsS m3 (mv_arena c3) (@d_arena bptr zt zobj d3) LA3)
      (SCR3 : scratch_ok m3 d3 LA3)
      (HP3 : @RHEAP rc st (@app block (ac_lb F) (@app block LA3 LBL3)) m3)
      (BRK3 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried))
      (LR3 : librep m3 d3 (pws c3) LA3 LBL3)
      (AEF3 : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m3 d3)
      (SO3 : stdout_file m3 (ps_so st))
      (PAY3 : bytes_at psegsS m3 (ac_pay F) (to_bytes (@d_prog bptr zt zobj d3)))
      (CFG3 : bytes_at psegsS m3 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d3)))
      (IB13 : Z.le (blk_addr (ac_buf F)) (ac_cfg F))
      (IB23 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d3))) (ac_pay F))
      (IB33 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d3))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F))))
      (ERR3 : rw_cells psegsS m3 RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d3)))) (@nil cell)))
      (UP3 : stdout_ptr_cells m3)
      (UR3 : prelro_cells0 m3)
      (SYS3 : TrampSysStmtS.sys_cells m3 (zt_sys (@d_t bptr zt zobj d3)))
      (SB3 : sbufs_cellsS m3)
      (MEMI3 : mem_inv psegsS m3)
      (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F))
      (WFC3 : vmc_wf c3)
      (PRE3 : P_aflag.u8_pre (Z.add (ac_sp F) S_V_OFF) c3 P)
      (P3E : @eq (list (bv 8)) (to_bytes (@d_prog bptr zt zobj d3)) P)
      (FOK : P_aflag.flag_ok c3)
      (kf : bool)
      (d4 : dstate bptr zt zobj)
      (EFL : @eq (prod bool (dstate bptr zt zobj)) (PA_model.flagD d3) (@pair bool (dstate bptr zt zobj) kf d4))
      (KFV : @eq Z (Z.b2z kf) (P_aflag.flag_val c3 P)),
    let c4 : vmc := P_aflag.flag_vmc c3 P in
    forall (REL4 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d4 c4)
      (WF4 : @vm_wf zt zobj d4)
      (K34 : PA_model.dkeep d3 d4)
      (MF34 : mf 0 d3 d4)
      (z1 : bv 64)
      (w11 : bv 64)
      (w12 : bv 64)
      (w13 : bv 64)
      (w14 : bv 64)
      (m4 : forall _ : bv 64, option (bv 8))
      (MU4 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 576) (Z.add (Z.add (ac_sp F) S_V_OFF) 584)) (@nil (prod Z Z)))) m3 m4)
      (WM4 : wmono psegsS m3 m4)
      (MI4 : mem_inv psegsS m4)
      (V4 : VAT psegsS m4 (Z.add (ac_sp F) S_V_OFF) c4)
      (PB4 : u8ro psegsS m4 (mv_prog c3) P)
      (E4P : @eq (list Z) (@d_prog bptr zt zobj d4) (@d_prog bptr zt zobj d3))
      (E4C : @eq (list Z) (@d_cfg bptr zt zobj d4) (@d_cfg bptr zt zobj d3))
      (E4F : @eq Z (@d_fe bptr zt zobj d4) (@d_fe bptr zt zobj d3))
      (E4H : @eq (list (handle zobj)) (@d_h bptr zt zobj d4) (@d_h bptr zt zobj d3))
      (E4T : @eq zt (@d_t bptr zt zobj d4) (@d_t bptr zt zobj d3))
      (E4A : @eq (list (prod bptr Z)) (@d_arena bptr zt zobj d4) (@d_arena bptr zt zobj d3))
      (E4B : @eq (list (prod N (prod bptr Z))) (@d_blocks bptr zt zobj d4) (@d_blocks bptr zt zobj d3))
      (E4S : @eq Z (@d_sched32 bptr zt zobj d4) (@d_sched32 bptr zt zobj d3))
      (E4N : @eq Z (@d_alloc_n bptr zt zobj d4) (@d_alloc_n bptr zt zobj d3))
      (E4OB : @eq Z (@d_out_bytes bptr zt zobj d4) (@d_out_bytes bptr zt zobj d3))
      (E4OW : @eq Z (@d_out_written bptr zt zobj d4) (@d_out_written bptr zt zobj d3))
      (E4DG : @eq Z (@d_digest bptr zt zobj d4) (@d_digest bptr zt zobj d3))
      (E4TE : @eq bool (@d_terse bptr zt zobj d4) (@d_terse bptr zt zobj d3))
      (MC4 : @MemInvSc rc librep hp F d4 st m4 c4)
      (MF4 : mf 0 d d4)
      (PC4 : Z.le (@d_pc bptr zt zobj d4) (@d_fe bptr zt zobj d4))
      (SV4 : rw_cells psegsS m4 (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv))
      (LOC4 : rw_cells psegsS m4 (Z.sub (ac_sp F) 336) (@cons cell (CB 232 loc) (@nil cell)))
      (PRA4 : presS F (winArmS F) m m4)
      (PNZ : not (@eq Z pv 0))
      (LA4 : list block)
      (LBL4 : list block)
      (NL4 : @MemInvScNL rc hp F d4 st m4 c4 LA4 LBL4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d4))))
      (LR4 : librep m4 d4 (pws c4) LA4 LBL4)
      (V4n : VAT psegsS m4 (Z.add (ac_sp F) S_V_OFF) c4)
      (REL4n : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d4 c4)
      (WF4n : @vm_wf zt zobj d4)
      (CH4 : arena_chain psegsS m4 (mv_arena c4) (@d_arena bptr zt zobj d4) LA4)
      (SCR4 : scratch_ok m4 d4 LA4)
      (HP4 : @RHEAP rc st (@app block (ac_lb F) (@app block LA4 LBL4)) m4)
      (BRK4 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried))
      (AEF4 : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m4 d4)
      (SO4 : stdout_file m4 (ps_so st))
      (PAY4 : bytes_at psegsS m4 (ac_pay F) (to_bytes (@d_prog bptr zt zobj d4)))
      (CFG4 : bytes_at psegsS m4 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d4)))
      (IB14 : Z.le (blk_addr (ac_buf F)) (ac_cfg F))
      (IB24 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d4))) (ac_pay F))
      (IB34 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d4))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F))))
      (ERR4 : rw_cells psegsS m4 RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d4)))) (@nil cell)))
      (UP4 : stdout_ptr_cells m4)
      (UR4 : prelro_cells0 m4)
      (SYS4 : TrampSysStmtS.sys_cells m4 (zt_sys (@d_t bptr zt zobj d4)))
      (SB4 : sbufs_cellsS m4)
      (MEMI4 : mem_inv psegsS m4)
      (ST4 : stk psegsS m4 (ac_lo F) (ac_sp F))
      (WHL4 : @eq nat (@Datatypes.length (handle zobj) (@d_h bptr zt zobj d4)) 16%nat)
      (KE : forall (e : handle zobj) (_ : @In (handle zobj) e (@d_h bptr zt zobj d4)), and (iff (@eq Z (@h_kind zobj e) K_DEF) (@ex zstrm (fun z : zstrm => @ex deflate_state (fun ds : deflate_state => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_def z ds)))))) (and (iff (@eq Z (@h_kind zobj e) K_INF) (@ex zstrm (fun z : zstrm => @ex inflate_state (fun st : inflate_state => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_inf z st)))))) (and (forall _ : @eq Z (@h_kind zobj e) 0, @eq (option zobj) (@h_p zobj e) (@None zobj)) (and (@ex Z (fun pv : Z => and (hp (@h_p zobj e) pv) (and (Z.le 0 pv) (Z.lt pv (Z.pow 2 64))))) (and (iff (@eq Z (@h_kind zobj e) K_RAW) (@ex (list Z) (fun bs : list Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_raw bs))))) (and (iff (@eq Z (@h_kind zobj e) K_ZBUF) (@ex (list Z) (fun bs : list Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_zbuf bs))))) (and (iff (@eq Z (@h_kind zobj e) K_GZ) (@ex GzStateS.gzst (fun g : GzStateS.gzst => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g))))) (iff (@eq Z (@h_kind zobj e) K_FD) (@ex Z (fun fd : Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_fd fd))))))))))))
      (KG : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i 16) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d4) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) (@nthN Z i (pws c4) 0) g)
      (DH4 : @eq (list (handle zobj)) (@d_h bptr zt zobj d4) (@d_h bptr zt zobj d))
      (DT4 : @eq zt (@d_t bptr zt zobj d4) (@d_t bptr zt zobj d))
      (EN : @eq (handle zobj) (@nthN (handle zobj) slot (@d_h bptr zt zobj d4) (@h_empty zobj)) e)
      (EIN : @In (handle zobj) e (@d_h bptr zt zobj d4))
      (KGZ : iff (@eq Z (@h_kind zobj e) K_GZ) (@ex GzStateS.gzst (fun g : GzStateS.gzst => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g)))))
      (g : GzStateS.gzst)
      (HPG : @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g)))
      (HPG4 : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) slot (@d_h bptr zt zobj d4) (@h_empty zobj))) (@Some zobj (ZO_gz g)))
      (GHI : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g)
      (LENR : and (Z.le 0 len) (Z.le len 32768))
      (HREP : GzStateP.gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g)
      (HHI : forall _ : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_READ, GzRepsC.gz_rhinvC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g)
      (HIH : forall _ : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_WRITE, and (@eq Z (GzStateS.gz_have g) 0) (GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g))
      (PBK4 : @Permutation N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d4)) (Spec.DslSpec.LibInvD.slots_blks (@d_h bptr zt zobj d4)))
      (LBR4 : LibBlkMap.lbl_rel (@d_blocks bptr zt zobj d4) LBL4)
      (DI2 : dinv d2)
      (DI3 : dinv d3)
      (DI4 : dinv d4)
      (ND4 : @List.NoDup N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d4)))
      (NB4 : @List.NoDup bptr (@map block bptr blk_id LBL4))
      (GIH : GzStateP.gz_in_heap (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) g (@app block (@app block (ac_lb F) LA4) LBL4))
      (GND : @List.NoDup N (GzStateS.gz_blks g))
      (SW4 : SysState.sys_wf (zt_sys (@d_t bptr zt zobj d4)))
      (LOC4X : GzLocaleP.LOCALE_OK psegsS m4 (Z_to_bv 64 RATP))
      (RAE : @eq Z (Z.modulo (@bv_unsigned 64 (Z_to_bv 64 S39_RET_READ)) 2) 0)
      (WA4 : and (Z.le 0 (@d_alloc_n bptr zt zobj d4)) (Z.lt (@d_alloc_n bptr zt zobj d4) (Z.pow 2 31)))
      (AN4 : @eq Z (@d_alloc_n bptr zt zobj d4) (@d_alloc_n bptr zt zobj d))
      (ENT : GzRdDinvS.rd_entry g)
      (j : Z)
      (RUN : @GzRunFacts.gz_runL (prod (prod Z (list Z)) GzStateS.gzst) GzRdRun39.GZREAD_RUN_TICKS j ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (fun G : Type => @GzReadFuel.rd_look StrError.strerror_m G) (fun G : Type => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G) ZHooksS.zgS hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g) (GzStateS.gz_blks g) (fun (r : prod (prod Z (list Z)) GzStateS.gzst) (kept : list N) => and (@Permutation N (GzStateS.gz_blks (@snd (prod Z (list Z)) GzStateS.gzst r)) kept) (forall _ : @List.NoDup N kept, GzCloseRunS.gzclose_ok (@snd (prod Z (list Z)) GzStateS.gzst r))))
      (gs1 : ZHooksS.zgS)
      (es1 : list ZHooksD.zev)
      (r1 : Z)
      (bytes1 : list Z)
      (g1 : GzStateS.gzst)
      (RR1 : @eq (Prog.M (prod (prod (prod Z (list Z)) GzStateS.gzst) ZHooksS.zgS)) (@GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (fun G : Type => @GzReadFuel.rd_look StrError.strerror_m G) (fun G : Type => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G) ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g (@ZHooksS.gs0 bptr d4)) (@Prog.MRet (prod (prod (prod Z (list Z)) GzStateS.gzst) ZHooksS.zgS) (@pair (prod (prod Z (list Z)) GzStateS.gzst) ZHooksS.zgS (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1) gs1)))
      (LG1 : @eq (list ZHooksD.zev) (ZHooksS.gs_log gs1) (@app ZHooksD.zev (@rev ZHooksD.zev es1) (ZHooksS.gs_log (@ZHooksS.gs0 bptr d4))))
      (SC1 : @eq Z (ZHooksS.gs_sched32 gs1) (ZHooksS.gs_sched32 (@ZHooksS.gs0 bptr d4)))
      (CF1 : @eq (list Z) (ZHooksS.gs_cfg gs1) (ZHooksS.gs_cfg (@ZHooksS.gs0 bptr d4)))
      (EV1 : GzRunS.gz_events_ok (ZHooksS.gs_tick (@ZHooksS.gs0 bptr d4)) (GzStateS.gz_blks g) (@nil N) es1)
      (TK1 : @eq Z (ZHooksS.gs_tick gs1) (GzRunFacts.gz_tick_end (ZHooksS.gs_tick (@ZHooksS.gs0 bptr d4)) es1))
      (NT1 : Z.le (Z.of_nat (GzRunS.gz_ntick es1)) GzRdRun39.GZREAD_RUN_TICKS)
      (RQ1 : @Forall ZHooksD.zev OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es1)
      (PK1 : Z.le (GzRunS.gz_peak 0 es1) j)
      (SW1 : SysState.sys_wf (ZHooksS.gs_sys gs1))
      (REL1 : and (@Permutation N (GzStateS.gz_blks (@snd (prod Z (list Z)) GzStateS.gzst (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1))) (GzRunS.gz_kept (GzStateS.gz_blks g) es1)) (forall _ : @List.NoDup N (GzRunS.gz_kept (GzStateS.gz_blks g) es1), GzCloseRunS.gzclose_ok (@snd (prod Z (list Z)) GzStateS.gzst (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1))))
      (MR : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_READ)
      (RH : GzReadM.gz_rhinv g)
      (RWQ : OIdef.WQ g)
      (RUI : OIdef.GzUI g)
      (RWB : OIdef.GzWB g)
      (RCP0 : forall _ : @eq Z (GzStateS.gz_how g) GzStateS.COPY, @eq Z (GzStateS.gz_avail_in g) 0)
      (BND : GzBoundS.gz_bndU g)
      (RDF4 : forall _ : not (@eq (option SysState.desc) (SysState.desc_of (zt_sys (@d_t bptr zt zobj d4)) (GzStateS.gz_fd g)) (@None SysState.desc)), Z.le (SysState.s_size (zt_sys (@d_t bptr zt zobj d4))) GzReadM.GZ_RD_FILE_MAX)
      (RDW : GzReadRun.gz_rdW g)
      (MSGOK : GzReadRun.gz_msgok g)
      (RB : GzReadFuel.rd_bounded g (@ZHooksS.gs0 bptr d4))
      (SCB : and (Z.lt 0 S_SC_IO39) (and (Z.le AddrPS.img_lo S_SC_IO39) (Z.le (Z.add S_SC_IO39 32769) AddrPS.img_hi)))
      (LENM : and (Z.le 0 len) (Z.le len GzReadM.GZ_RD_LEN_MAX))
      (RMT : Z.lt (Z.add (@d_alloc_n bptr zt zobj d4) GzReadPW2.GZREADX_TICKS_W) (Z.pow 2 31))
      (d5 : dstate bptr zt zobj)
      (st5 : PState)
      (u0 : bv 64)
      (u1 : bv 64)
      (u2 : bv 64)
      (u3 : bv 64)
      (u4 : bv 64)
      (u5 : bv 64)
      (u6 : bv 64)
      (u7 : bv 64)
      (u8 : bv 64)
      (u9 : bv 64)
      (u10 : bv 64)
      (u11 : bv 64)
      (u12 : bv 64)
      (u13 : bv 64)
      (FR5 : bvmap 5 (bv 64))
      (fc5 : bv 32)
      (m5 : forall _ : bv 64, option (bv 8))
      (LBL5 : list block)
      (GPOST : GzCallP.gz_call_post psegsS AddrPS.d_fabsent (@RHEAP rc) PSpPres.rpres LibBlkMap.lbl_rel (@SchedRepS.sched_repS zt zobj) SchedRepS.sched_fpS (@rauxv_ok rc) (Z_to_bv 64 (Z.sub (ac_sp F) 336)) (Z_to_bv 64 RATP) (@app block (ac_lb F) LA4) LBL4 (fun a : Z => or (GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g a) (GzReadP.in_buf S_SC_IO39 len a)) (ac_lo F) m4 st5 d5 m5 LBL5 fc5 (ac_ab F))
      (LK5 : GzCallP.gz_lkeep LibBlkMap.bmap d4 d5 LBL4 LBL5)
      (GIH5 : GzStateP.gz_in_heap (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) (@snd (prod Z (list Z)) GzStateS.gzst (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1)) LBL5)
      (GBK5 : GzCallP.gz_bkeep d4 d5 LBL4 (fun a : Z => GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g a))
      (GREP5 : GzReadP.rep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m5 (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g1)
      (GRH5 : GzReadM.gz_rhinv g1)
      (GWQ5 : GzReadRun.gz_wq g1)
      (GUI5 : GzReadRun.gz_ui g1)
      (GCP5 : forall _ : @eq Z (GzStateS.gz_how g1) GzStateS.COPY, @eq Z (GzStateS.gz_avail_in g1) 0)
      (BB5 : GzReadP.buf_bytes psegsS S_SC_IO39 bytes1 m5)
      (MK5 : GzReadPW2.blk_mkeep g g1 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5))
      (junk5 : list (bv 8))
      (WIN5 : rw_cells psegsS m5 S_SC_IO39 (@cons cell (CB (Z.to_nat len) junk5) (@nil cell)))
      (ZX : ZliftSExitP.zexit_shape d4 d5)
      (TK : @eq Z (@d_alloc_n bptr zt zobj d5) (ZHooksS.gs_tick gs1))
      (SO : @eq stdout_st (ps_so st5) (ps_so st))
      (EE5 : @eq Z (zt_errno (@d_t bptr zt zobj d5)) (ZHooksS.gs_errno gs1))
      (RF : ZliftSRefileP.gz_refile_facts d4 d5 slot g g1 GzRdRun39.GZREAD_RUN_TICKS)
      (RL1 : Z.le (-1) r1)
      (RL2 : forall _ : Z.lt 0 r1, @eq Z r1 (Z.of_nat (@Datatypes.length Z bytes1)))
      (RL3 : Z.le (Z.of_nat (@Datatypes.length Z bytes1)) len)
      (GBOK : GzStateS.gz_bytes_ok g)
      (RB4 : GzBytesL.RB GzBytesLC.WBc g)
      (IB4 : GzBytesLC.Ib (@ZHooksS.gs0 bptr d4))
      (RL4 : @Forall Z (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) bytes1)
      (R1R : and (Z.le (Z.opp (Z.pow 2 31)) r1) (Z.lt r1 (Z.pow 2 31)))
      (NTB : and (Z.le 0 (Z.of_nat (GzRunS.gz_ntick es1))) (Z.le (Z.of_nat (GzRunS.gz_ntick es1)) 9))
      (TKE : @eq Z (@d_alloc_n bptr zt zobj d5) (Z.add (@d_alloc_n bptr zt zobj d4) (Z.of_nat (GzRunS.gz_ntick es1))))
      (TKR : and (Z.le 0 (@d_alloc_n bptr zt zobj d5)) (Z.lt (@d_alloc_n bptr zt zobj d5) (Z.pow 2 31)))
      (XIN : forall (a : Z) (_ : or (GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g a) (GzReadP.in_buf S_SC_IO39 len a)), or (in_block LBL4 a) (and (Z.le S_SC_IO a) (Z.lt a (Z.add S_SC_IO len))))
      (NL5 : @MemInvScNL rc hp F d5 st5 m5 c4 LA4 LBL5 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d5))))
      (PRA5 : presS F (winArmS F) m4 m5)
      (MAG5 : DrvAgree.magree psegsS (fun a : Z => Z.le (Z.sub (ac_sp F) 336) a) m4 m5)
      (FC5 : frm0 fc5)
      (ND5 : @List.NoDup N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d5)))
      (IDS5 : ids_ok (@d_blocks bptr zt zobj d5) (@d_alloc_n bptr zt zobj d5)),
    let HE6 : handle zobj := ({| h_kind := K_GZ; h_p := @Some zobj (ZO_gz g1); h_n := @h_n zobj e |} : handle zobj) in
    let d6 : dstate bptr zt zobj := @sd_h bptr zt zobj d5 (@set_nthN (handle zobj) slot (@d_h bptr zt zobj d5) HE6) in
    forall (Fr : list N)
      (nb : list (prod N (prod bptr Z)))
      (INC : @incl N Fr (GzStateS.gz_blks g))
      (DB : @eq (list (prod N (prod bptr Z))) (@d_blocks bptr zt zobj d5) (@app (prod N (prod bptr Z)) nb (LibBlkMap.brems Fr (@d_blocks bptr zt zobj d4))))
      (DH5 : @eq (list (handle zobj)) (@d_h bptr zt zobj d5) (@d_h bptr zt zobj d4))
      (PERM5 : @Permutation N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d5)) (Spec.DslSpec.LibInvD.slots_blks (ZliftSRefileP.gz_refile_h d4 slot g1)))
      (ND5' : @List.NoDup N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d5)))
      (NBF : forall (x : N) (_ : @In N x (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) nb)), and (Z.le (@d_alloc_n bptr zt zobj d4) (Z.of_N x)) (Z.lt (Z.of_N x) (Z.add (@d_alloc_n bptr zt zobj d4) GzRdRun39.GZREAD_RUN_TICKS)))
      (DP5 : GzCallP.gz_dpost psegsS AddrPS.d_fabsent (@RHEAP rc) PSpPres.rpres LibBlkMap.lbl_rel (@SchedRepS.sched_repS zt zobj) SchedRepS.sched_fpS (@rauxv_ok rc) (Z_to_bv 64 (Z.sub (ac_sp F) 336)) (Z_to_bv 64 RATP) (@app block (ac_lb F) LA4) LBL4 (fun a : Z => or (GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g a) (GzReadP.in_buf S_SC_IO39 len a)) (ac_lo F) m4 st5 d5 m5 LBL5 (ac_ab F))
      (XP5 : GzCallP.gz_xpost fc5 st5)
      (NDB5 : @List.NoDup N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d5)))
      (IDB5 : GzCallP.gz_ids_ok (@d_blocks bptr zt zobj d5) (@d_alloc_n bptr zt zobj d5))
      (MI5 : mem_inv psegsS m5)
      (STK5 : stk psegsS m5 (ac_lo F) (@bv_unsigned 64 (Z_to_bv 64 (Z.sub (ac_sp F) 336))))
      (RAUX5 : @rauxv_ok rc m5 (ac_ab F))
      (RH5 : @RHEAP rc st5 (@app block (@app block (ac_lb F) LA4) LBL5) m5)
      (LBR5 : LibBlkMap.lbl_rel (@d_blocks bptr zt zobj d5) LBL5)
      (RP5 : PSpPres.rpres (@app block (@app block (ac_lb F) LA4) LBL4) (@bv_unsigned 64 (Z_to_bv 64 (Z.sub (ac_sp F) 336))) (fun a : Z => or (or (GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g a) (GzReadP.in_buf S_SC_IO39 len a)) (GzCallP.gz_xsys AddrPS.d_fabsent SchedRepS.sched_fpS (Z_to_bv 64 RATP) a)) m4 m5)
      (SYS5 : TrampSysStmt.sys_cells psegsS AddrPS.d_fabsent m5 (zt_sys (@d_t bptr zt zobj d5)))
      (ERR5 : rw_cells psegsS m5 (Z.add (@bv_unsigned 64 (Z_to_bv 64 RATP)) (-164)) (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d5)))) (@nil cell)))
      (SCH5 : @SchedRepS.sched_repS zt zobj m5 d5)
      (KL5 : forall (k : block) (_ : @In block k LBL4), or (@In block k LBL5) (forall (a : Z) (_ : and (Z.le (blk_addr k) a) (Z.lt a (Z.add (blk_addr k) (blk_size k)))), or (GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g a) (GzReadP.in_buf S_SC_IO39 len a)))
      (NB5 : @List.NoDup bptr (@map block bptr blk_id LBL5))
      (NL : list block)
      (ELBL : @eq (list block) LBL5 (@app block NL (LibBlkMap.lrems Fr (@d_blocks bptr zt zobj d4) LBL4)))
      (LRNL : LibBlkMap.lbl_rel nb NL)
      (SELF4 : GzStateP.blk_is (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) (GzStateS.gz_self g) pv 248)
      (M2 : forall (a : Z) (_ : or (in_block (LibBlkMap.lrems (GzStateS.gz_blks g) (@d_blocks bptr zt zobj d4) LBL4) a) (or (in_block (lib_arena LA4) a) (and (Z.le PDSL_STATICS a) (Z.lt a (Z.add PDSL_STATICS 88))))), @eq (option (bv 8)) (m5 (wa a)) (m4 (wa a)))
      (M3 : forall (a : Z) (_ : GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) (@nthN Z slot (pws c4) 0) g1 a), and (not (in_block (LibBlkMap.lrems (GzStateS.gz_blks g) (@d_blocks bptr zt zobj d4) LBL4) a)) (and (not (in_block (lib_arena LA4) a)) (not (and (Z.le PDSL_STATICS a) (Z.lt a (Z.add PDSL_STATICS 88))))))
      (GM1 : @eq Z (GzStateS.gz_mode g1) (GzStateS.gz_mode g))
      (HINV6 : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m5 (LibBlkMap.bmap (@d_blocks bptr zt zobj d6) LBL5) pv g1)
      (DT5 : @eq zt (@d_t bptr zt zobj d5) (zt_set_errno (zt_set_sys (@d_t bptr zt zobj d4) (zt_sys (@d_t bptr zt zobj d5))) (zt_errno (@d_t bptr zt zobj d5))))
      (DA5 : @eq (list (prod bptr Z)) (@d_arena bptr zt zobj d5) (@d_arena bptr zt zobj d4))
      (DHX : @eq (list (handle zobj)) (@d_h bptr zt zobj d5) (@d_h bptr zt zobj d4))
      (ZT6 : @ZtInvU.ztinv bptr d6)
      (LR6 : librep m5 d6 (pws c4) LA4 LBL5)
      (V5 : VAT psegsS m5 (Z.add (ac_sp F) S_V_OFF) c4)
      (REL5 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d5 c4)
      (WF5 : @vm_wf zt zobj d5)
      (WHL5 : @eq nat (@Datatypes.length (handle zobj) (@d_h bptr zt zobj d5)) 16%nat)
      (WH5 : @Forall (handle zobj) (fun e : handle zobj => and (and (Z.le 0 (@h_kind zobj e)) (Z.le (@h_kind zobj e) 64)) (and (Z.le 0 (@h_n zobj e)) (Z.lt (@h_n zobj e) (Z.pow 2 64)))) (@d_h bptr zt zobj d5))
      (EIN5 : @In (handle zobj) e (@d_h bptr zt zobj d5))
      (HSR5 : @hs_rel zobj hp (@d_h bptr zt zobj d5) (mv_h c4)),
    let HS6 : list (handle zobj) := @set_nthN (handle zobj) slot (@d_h bptr zt zobj d5) HE6 in
    forall (HSR6 : @hs_rel zobj hp HS6 (mv_h c4))
      (WF6 : @vm_wf zt zobj d6)
      (GR6 : forall (i : N) (g0 : GzStateS.gzst) (_ : N.lt i 16) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i HS6 (@h_empty zobj))) (@Some zobj (ZO_gz g0))), GzBoundS.gz_runU (@d_steps bptr zt zobj (@sd_h bptr zt zobj d5 HS6)) g0)
      (NL6 : @MemInvScNL rc hp F d6 st5 m5 c4 LA4 LBL5 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d5))))
      (MC6 : @MemInvSc rc librep hp F d6 st5 m5 c4)
      (GC1 : Z.lt 0 pv)
      (GC2 : Z.le (Z.add pv 248) (Z.pow 2 64))
      (GC4 : GzStateS.gz_s32 (GzStateS.gz_mode g1))
      (GC5' : GzStateS.gz_s32 (GzStateS.gz_past g1))
      (GC6 : rw_cells psegsS m5 (Z.add pv 24) (@cons cell (C4 (Z_to_bv 64 (GzStateS.gz_mode g1))) (@nil cell)))
      (GC7 : rw_cells psegsS m5 (Z.add pv 92) (@cons cell (C4 (Z_to_bv 64 (GzStateS.gz_past g1))) (@nil cell)))
      (GR5 : GzStateS.gz_ranges g1)
      (ma : Z)
      (GE1 : Z.lt 0 pv)
      (GE2 : Z.le (Z.add pv 248) (Z.pow 2 64))
      (GE3 : GzStateS.gz_s32 (GzStateS.gz_mode g1))
      (GE4 : GzStateS.gz_s32 (GzStateS.gz_err g1))
      (GE5 : and (Z.le 0 ma) (Z.lt ma (Z.pow 2 64)))
      (GE6 : rw_cells psegsS m5 (Z.add pv 24) (@cons cell (C4 (Z_to_bv 64 (GzStateS.gz_mode g1))) (@nil cell)))
      (GE7 : rw_cells psegsS m5 (Z.add pv 120) (@cons cell (C4 (Z_to_bv 64 (GzStateS.gz_err g1))) (@nil cell)))
      (GE8 : rw_cells psegsS m5 (Z.add pv 128) (@cons cell (C8 (Z_to_bv 64 ma)) (@nil cell)))
      (LOC5 : rw_cells psegsS m5 (Z.sub (ac_sp F) 336) (@cons cell (CB 232 loc) (@nil cell)))
      (l1 : list (bv 8))
      (w : bv 64)
      (l2 : list (bv 8))
      (LS5 : rw_cells psegsS m5 (Z.sub (ac_sp F) 336) (@cons cell (CB 112 l1) (@cons cell (C4 w) (@cons cell (CB 116 l2) (@nil cell)))))
      (EC5 : rw_cells psegsS m5 (Z.add (Z.sub (ac_sp F) 336) 112) (@cons cell (C4 w) (@nil cell)))
      (m6 : forall _ : bv 64, option (bv 8))
      (CQ6 : rw_cells psegsS m6 (Z.add (Z.sub (ac_sp F) 336) 112) (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell)))
      (MU6 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.sub (ac_sp F) 336) 112) (Z.add (Z.sub (ac_sp F) 336) 116)) (@nil (prod Z Z))) m5 m6)
      (WM6 : wmono psegsS m5 m6)
      (MI6 : mem_inv psegsS m6)
      (PVR : and (Z.le (Z.add pv 248) (@ATOP rc)) (or (Z.le (Z.add pv 248) 65536) (Z.le AddrPS.img_hi pv)))
      (TRH6 : forall (A : Z) (cs : list cell) (_ : rw_cells psegsS m5 A cs) (_ : Z.le (Z.add A (Z.of_nat (cells_size cs))) (@ATOP rc)), rw_cells psegsS m6 A cs)
      (VALID1 : @eq bool (GzqLeaf.gz_mode_ok (GzStateS.gz_mode g1)) true)
      (m7 : forall _ : bv 64, option (bv 8))
      (y11'' : bv 64)
      (y12'' : bv 64)
      (y13'' : bv 64)
      (STO : @eq bool (GzqLeaf.gzerror_stores pv (GzStateS.gz_mode g1) (Z.add (Z.sub (ac_sp F) 336) 112)) true)
      (CQ7 : rw_cells psegsS m7 (Z.add (Z.sub (ac_sp F) 336) 112) (@cons cell (C4 (Z_to_bv 64 (GzStateS.gz_err g1))) (@nil cell)))
      (MU7 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.sub (ac_sp F) 336) 112) (Z.add (Z.add (Z.sub (ac_sp F) 336) 112) 4)) (@nil (prod Z Z))) m6 m7)
      (WM7 : wmono psegsS m6 m7)
      (MI7 : mem_inv psegsS m7)
      (ER1' : and (Z.le (Z.opp (Z.pow 2 31)) (GzStateS.gz_err g1)) (Z.lt (GzStateS.gz_err g1) (Z.pow 2 31)))
      (TRH7 : forall (A : Z) (cs : list cell) (_ : rw_cells psegsS m5 A cs) (_ : Z.le (Z.add A (Z.of_nat (cells_size cs))) (@ATOP rc)), rw_cells psegsS m7 A cs)
      (ze11 : bv 64)
      (ze12 : bv 64),
    let vf : Z := GzqS.gzeof_m g1 in
    forall (EVF : @eq Z (GzqLeaf.gzeof_val pv (GzStateS.gz_mode g1) (GzStateS.gz_past g1)) vf)
      (VFR : and (Z.le (Z.opp (Z.pow 2 31)) vf) (Z.lt vf (Z.pow 2 31)))
      (GV1 : @eq bool (GzqS.gz_valid g1) true)
      (ERRN : @eq Z (GzqS.gz_errnum g1) (GzStateS.gz_err g1))
      (OBX : @eq Z (@d_out_bytes bptr zt zobj d5) (@d_out_bytes bptr zt zobj d4))
      (PCX : @eq Z (@d_pc bptr zt zobj d5) (@d_pc bptr zt zobj d4))
      (FEX : @eq Z (@d_fe bptr zt zobj d5) (@d_fe bptr zt zobj d4))
      (OB6 : @eq Z (@d_out_bytes bptr zt zobj d6) (@d_out_bytes bptr zt zobj d))
      (PC6 : Z.le (@d_pc bptr zt zobj d6) (@d_fe bptr zt zobj d6))
      (HP5 : @RHEAP rc st5 (@app block (ac_lb F) (@app block LA4 LBL5)) m5)
      (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F))
      (MU57 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.sub (ac_sp F) 336) 112) (Z.add (Z.sub (ac_sp F) 336) 116)) (@nil (prod Z Z))) m5 m7)
      (WM57 : wmono psegsS m5 m7)
      (ST7 : stk psegsS m7 (ac_lo F) (ac_sp F))
      (V7 : VAT psegsS m7 (Z.add (ac_sp F) S_V_OFF) c4)
      (REL6 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d6 c4)
      (MC7 : @MemInvSc rc librep hp F d6 st5 m7 c4)
      (FRM5 : frm0 fc5)
      (ND : Z.le S_VNOTE_DEPTH 65536)
      (st8 : PState)
      (o0 : bv 64)
      (o1 : bv 64)
      (o2 : bv 64)
      (q0 : bv 64)
      (q1 : bv 64)
      (q2 : bv 64)
      (q3 : bv 64)
      (q4 : bv 64)
      (q5 : bv 64)
      (q6 : bv 64)
      (q7 : bv 64)
      (o3 : bv 64)
      (o4 : bv 64)
      (o5 : bv 64)
      (o6 : bv 64)
      (FR8 : bvmap 5 (bv 64))
      (fc8 : bv 32)
      (m8 : forall _ : bv 64, option (bv 8))
      (FRM8 : frm0 fc8)
      (MC8 : @MemInvSc rc librep hp F (PA_model.vnote_d true (read_lineS len r1 (GzStateS.gz_err g1) vf) d6) st8 m8 (P_vnote.vnote_vmc_f true (read_lineS len r1 (GzStateS.gz_err g1) vf) c4 (@zlength Z (read_lineS len r1 (GzStateS.gz_err g1) vf)) (P_vnote.vnote_emitted c4 (@zlength Z (read_lineS len r1 (GzStateS.gz_err g1) vf)))))
      (FC8 : rw_cells psegsS m8 (Z.sub (ac_sp F) 336) (@nil cell))
      (PR8 : presS F (winVS F) m7 m8)
      (MU8 : munch (note_siteGS.noteW_GS F (Z.sub (ac_sp F) 336)) m7 m8)
      (WM8 : wmono psegsS m7 m8)
      (LL : and (Z.le 1 (@zlength Z (read_lineS len r1 (GzStateS.gz_err g1) vf))) (Z.le (@zlength Z (read_lineS len r1 (GzStateS.gz_err g1) vf)) 239))
      (SV5 : rw_cells psegsS m5 (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv))
      (SV7 : rw_cells psegsS m7 (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv))
      (loc7 : list (bv 8))
      (LOC7 : rw_cells psegsS m7 (Z.sub (ac_sp F) 336) (@cons cell (CB 232 loc7) (@nil cell)))
      (SV8 : rw_cells psegsS m8 (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv))
      (LOC8 : rw_cells psegsS m8 (Z.sub (ac_sp F) 336) (@cons cell (CB 232 loc7) (@nil cell)))
      (PR57 : presS F (winArmS F) m5 m7)
      (PRA8 : presS F (winArmS F) m m8)
      (MF6 : mf 9 d d6)
      (MF8 : mf (Z.add 9 1) d (PA_model.vnote_d true (read_lineS len r1 (GzStateS.gz_err g1) vf) d6)),
    @implM PState psegsS (prod Z (dstate bptr zt zobj)) (@bindD PState bptr zt zobj unit Z (if Z.ltb 0 r1 then @bindD PState bptr zt zobj unit unit (@zreport PState bptr ps_so set_so_ps (s "  data") 0 bytes1) (fun _ : unit => if kf then @ZArmsD.keepD PState bptr raw_malloc raw_free K_RAW bytes1 else @ret PState bptr zt zobj unit tt) else @ret PState bptr zt zobj unit tt) (fun _ : unit => @ret PState bptr zt zobj Z (if Z.ltb r1 0 then DSL_LIBERR else DSL_OK)) (PA_model.vnote_d true (read_lineS len r1 (GzStateS.gz_err g1) vf) d6)) st8 (@arm_postS rc librep hp F 39 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) (MS (mkR (Z_to_bv 64 S39_RET_NOTE) (wz (Z.sub (ac_sp F) 336)) (wz (ac_gp F)) (wz RATP) o0 o1 o2 (Z_to_bv 64 (Z.add (ac_sp F) S_V_OFF)) (GzReadP.wz (@fst Z (list Z) (@fst (prod Z (list Z)) GzStateS.gzst (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1)))) q0 q1 q2 q3 q4 q5 q6 q7 (Z_to_bv 64 (P_aflag.flag_val c3 P)) (Z_to_bv 64 pv) (Z_to_bv 64 len) (Z_to_bv 64 (GzStateS.gz_err g1)) s6 s7 s8 s9 s10 s11 o3 o4 o5 o6) FR8 (Z_to_bv 64 S39_RET_NOTE) fc8 (@None (bv 64)) m8 (seg_rom psegsS)).
  Proof.
    intros F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM GRM EXK A16 ALO ARS ATR AB47 INB PKC AL RM1 RM2 RM3 FS39 SPD16 slot e y13 y14 y15 y16 m2 d2 c2 MC2 pv A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 PCB DH2 PC2 MF2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 BRK2 LR2 AEF2 SO2 P PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 WFC2 PRE2 PPOS2 PTOP2 b0 d3 EBD BB REL3 WF3 K23 PS3 PB2 z11 z12 z13 z14 m3 MU3 WM3 MI3 c3 V3 PB3 PW PLE u UB len B0E E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE MC3 MF23 MF3 PC3 SV2 LOC2 SV3 LOC3 PRA3 LA3 LBL3 V3' REL3' WF3' CH3 SCR3 HP3 BRK3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3 WFC3 PRE3 P3E FOK kf d4 EFL KFV c4 REL4 WF4 K34 MF34 z1 w11 w12 w13 w14 m4 MU4 WM4 MI4 V4 PB4 E4P E4C E4F E4H E4T E4A E4B E4S E4N E4OB E4OW E4DG E4TE MC4 MF4 PC4 SV4 LOC4 PRA4 PNZ LA4 LBL4 NL4 LR4 V4n REL4n WF4n CH4 SCR4 HP4 BRK4 AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 MEMI4 ST4 WHL4 KE KG DH4 DT4 EN EIN KGZ g HPG HPG4 GHI LENR HREP HHI HIH PBK4 LBR4 DI2 DI3 DI4 ND4 NB4 GIH GND SW4 LOC4X RAE WA4 AN4 ENT j RUN gs1 es1 r1 bytes1 g1 RR1 LG1 SC1 CF1 EV1 TK1 NT1 RQ1 PK1 SW1 REL1 MR RH RWQ RUI RWB RCP0 BND RDF4 RDW MSGOK RB SCB LENM RMT d5 st5 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 FR5 fc5 m5 LBL5 GPOST LK5 GIH5 GBK5 GREP5 GRH5 GWQ5 GUI5 GCP5 BB5 MK5 junk5 WIN5 ZX TK SO EE5 RF RL1 RL2 RL3 GBOK RB4 IB4 RL4 R1R NTB TKE TKR XIN NL5 PRA5 MAG5 FC5 ND5 IDS5 HE6 d6 Fr nb INC DB DH5 PERM5 ND5' NBF DP5 XP5 NDB5 IDB5 MI5 STK5 RAUX5 RH5 LBR5 RP5 SYS5 ERR5 SCH5 KL5 NB5 NL ELBL LRNL SELF4 M2 M3 GM1 HINV6 DT5 DA5 DHX ZT6 LR6 V5 REL5 WF5 WHL5 WH5 EIN5 HSR5 HS6 HSR6 WF6 GR6 NL6 MC6 GC1 GC2 GC4 GC5' GC6 GC7 GR5 ma GE1 GE2 GE3 GE4 GE5 GE6 GE7 GE8 LOC5 l1 w l2 LS5 EC5 m6 CQ6 MU6 WM6 MI6 PVR TRH6 VALID1 m7 y11'' y12'' y13'' STO CQ7 MU7 WM7 MI7 ER1' TRH7 ze11 ze12 vf EVF VFR GV1 ERRN OBX PCX FEX OB6 PC6 HP5 ST5 MU57 WM57 ST7 V7 REL6 MC7 FRM5 ND st8 o0 o1 o2 q0 q1 q2 q3 q4 q5 q6 q7 o3 o4 o5 o6 FR8 fc8 m8 FRM8 MC8 FC8 PR8 MU8 WM8 LL SV5 SV7 loc7 LOC7 SV8 LOC8 PR57 PRA8 MF6 MF8.
        destruct (Z_lt_ge_dec 0 r1) as [RPOS|RNP].
        *  
          rewrite (proj2 (Z.ltb_lt 0 r1) RPOS). cbv iota.
          apply implMD_bind_assoc39.
          assert (ZL : zlength bytes1 = r1) by (unfold zlength; symmetry; exact (RL2 RPOS)).
           
          assert (BB7 : rw_cells psegsS m7 S_SC_IO39 [CB (length bytes1) (map (Z_to_bv 8) bytes1)]).
          { eapply (rw_cells_transport psegsS); [exact BB5| exact MU57| exact WM57|].
            cbn [disjoint_from cells_size csize]. unfold S_SC_IO39, ATOP_MIN in *.
            split; [clear - RL3 LENR AL ALO ARS ATR AB47; lia| exact I]. }
          assert (BB8 : rw_cells psegsS m8 S_SC_IO39 [CB (length bytes1) (map (Z_to_bv 8) bytes1)]).
          { eapply (rw_cells_transport psegsS); [exact BB7| exact MU8| exact WM8|].
            unfold note_siteGS.noteW_GS. cbn [disjoint_from cells_size csize]. unfold S_SC_IO39, ATOP_MIN, S_V_OFF in *.
            repeat split; try exact I; clear - RL3 LENR AL ALO ARS ATR AB47; lia. }
          assert (U8 : u8ro psegsS m8 S_SC_IO39 (F_fmt_fp_lib.zb bytes1)).
          { unfold u8ro. pose proof (rw_cells_bytes_at _ _ _ _ BB8) as BA. cbn [cells_bytes cbytes] in BA.
            rewrite app_nil_r in BA. exact BA. }
           
          apply PA_fr_lib.implM_prefix'.
          apply (s39_s7 _ r1 m8 FR8 fc8); [exact R1R| intros X; exfalso; clear - X RPOS; lia |intros _].
          apply evt_done.
          rewrite <- ZL in *.
          eapply implMD_bind.
          { eapply (REPS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) _ st8 m8 _ (s"  data") bytes1 S_STR_DATA39 S_SC_IO39 0 []).
            - exact AOK.
            - exact MC8.
            - apply rw_cells_nilG; clear - AL ALO ARS ATR AB47; lia.
            - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
            - exact SPD16.
            - unfold S_DS_FRAME; lia.
            - clear - ND ARS AL ALO; lia.
            - vm_compute; reflexivity.
            - cbn; lia.
            - lia.
            - exact RL4.
            - exact U8.
            - unfold S_SC_IO39; lia.
            - unfold S_SC_IO39. clear - R1R; lia.
            - unfold PA_model.vnote_d; cbv zeta;
              destruct (d_terse d6); [| destruct (262144 <? _)];
              cbn [d_out_bytes sd_out sd_out_written sd_digest sd_out_bytes]; rewrite OB6; clear - RM3 LL; lia.
            - exact FRM8. }
          cbv beta. intros [] d9 st9 ms9 PO9.
          destruct PO9 as (h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & FR9 & fc9 & m9 & -> & FRM9
                           & Ed9 & MC9 & FC9 & PR9 & MU9 & WM9).
          cbn [snd] in Ed9, MC9. subst d9.
          rewrite (ret_pc_even S39_RET_REP) by (unfold S39_RET_REP; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
           
          assert (SV9 : rw_cells psegsS m9 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
          { eapply (rw_cells_presSG F (winVS F)); [exact SV8| exact PR9| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
            intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *. clear - Hq X; lia. }
          assert (LOC9 : rw_cells psegsS m9 (ac_sp F - 336) [CB 232 loc7]).
          { eapply (rw_cells_presSG F (winVS F)); [exact LOC8| exact PR9| unfold S_DS_FRAME; lia|].
            intros q Hq X. cbn in Hq. unfold winVS, S_V_OFF in *. clear - Hq X; lia. }
          assert (PRA9 : presS F (winArmS F) m m9).
          { eapply PA_fr_lib.presS_trans; [exact PRA8|]. eapply presS_monoG; [exact PR9| intros q X; left; exact X]. }
          pose proof (PA_model.mf_pcfe _ _ _ MF8) as PC8.
          set (rl := firstn 239 (report_line (s"  data") 0 bytes1)) in *.
          assert (LR9 : zlength rl <= 239) by (unfold rl, zlength; rewrite length_firstn; clear; lia).
          assert (MF9 : mf (9 + 1 + 1) d (PA_model.vnote_d true rl
                                           (PA_model.vnote_d true (read_lineS len (zlength bytes1) (GzStateS.gz_err g1) vf) d6))).
          { eapply mf_trans; [exact MF8| apply PA_model.vnote_d_mf; [exact LR9| exact PC8]| lia| lia]. }
           
          destruct kf; cbn [Z.b2z] in KFV.
          --  
             apply PA_fr_lib.implM_prefix'.
             apply (s39_s8 _ (zlength bytes1) (P_aflag.flag_val c3 P) m9 FR9 fc9);
               [exact R1R| rewrite <- KFV; lia| intros X; exfalso; rewrite <- KFV in X; discriminate X | intros _].
             apply evt_done.
              
             assert (BA9 : bytes_at psegsS m9 S_SC_IO (to_bytes bytes1)).
             { assert (BB9 : rw_cells psegsS m9 S_SC_IO39 [CB (length bytes1) (map (Z_to_bv 8) bytes1)]).
               { eapply (rw_cells_transport psegsS); [exact BB8| exact MU9| exact WM9|].
                 unfold note_siteGS.noteW_GS. cbn [disjoint_from cells_size csize]. unfold S_SC_IO39, ATOP_MIN, S_V_OFF in *.
                 repeat split; try exact I; clear - RL3 LENR AL ALO ARS ATR AB47; lia. }
               pose proof (rw_cells_bytes_at _ _ _ _ BB9) as BA. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA. exact BA. }
              
             assert (LOC9X : GzLocaleP.LOCALE_OK psegsS m9 (Z_to_bv 64 RATP)).
             { assert (LOC5X : GzLocaleP.LOCALE_OK psegsS m5 (Z_to_bv 64 RATP)).
               { apply (locale_post39 _ _ _ _ _ _ _ _ _ _ _ _ LOC4X GPOST).
                 intros i Hi [GF|Hb].
                 - destruct GF as [Ha2|(bx & k & Hb & Hbs & Hk & Ha2)].
                   + rewrite unsigned_lit in Ha2 by (unfold RATP; lia). unfold RATP in Ha2. clear - Ha2 PVR Hi. lia.
                   + pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KIN.
                     pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4
                                   ltac:(apply in_or_app; right; apply in_or_app; right; exact KIN)) as (_ & _ & _ & R4 & R5).
                     rewrite unsigned_lit in Ha2 by (unfold RATP; lia). unfold RATP in Ha2. clear - Ha2 R5 Hi. lia.
                 - unfold GzReadP.in_buf in Hb. rewrite unsigned_lit in Hb by (unfold RATP; lia).
                   unfold RATP, S_SC_IO39 in Hb. clear - Hb LENR Hi. lia. }
               assert (LOC7X : GzLocaleP.LOCALE_OK psegsS m7 (Z_to_bv 64 RATP)).
               { apply (ExitKitP.LOCALE_OK_magreeP _ m5 m7 (magree_of_munch39 _ m5 m7 MU57 WM57)); [| exact LOC5X].
                 intros a Ha. unfold ExitKitP.locale_tlsP in Ha. cbn [outside]. unfold RATP, ATOP_MIN in *.
                 split; [clear - Ha AL ALO ARS ATR AB47; lia| exact I]. }
               assert (LOC8X : GzLocaleP.LOCALE_OK psegsS m8 (Z_to_bv 64 RATP)).
               { apply (ExitKitP.LOCALE_OK_magreeP _ m7 m8 (magree_of_munch39 _ m7 m8 MU8 WM8)); [| exact LOC7X].
                 intros a Ha. unfold ExitKitP.locale_tlsP in Ha. unfold note_siteGS.noteW_GS. cbn [outside].
                 unfold RATP, ATOP_MIN, S_V_OFF in *. repeat split; try exact I; clear - Ha AL ALO ARS ATR AB47; lia. }
               apply (ExitKitP.LOCALE_OK_magreeP _ m8 m9 (magree_of_munch39 _ m8 m9 MU9 WM9)); [| exact LOC8X].
               intros a Ha. unfold ExitKitP.locale_tlsP in Ha. unfold note_siteGS.noteW_GS. cbn [outside].
               unfold RATP, ATOP_MIN, S_V_OFF in *. repeat split; try exact I; clear - Ha AL ALO ARS ATR AB47; lia. }
              
             assert (DI5 : dinv d5) by (eapply dinv_zexit39; [exact DI4| exact ZX| exact IDS5| exact TKR]).
             assert (DI6 : dinv d6).
             { change (dinv (sd_h d5 HS6)). destruct DI5 as [W5' L5' A5' H05 HB5 HI5].
               constructor; [exact WF6| exact L5'| exact A5'| | | exact HI5].
               - change (Forall (fun e => h_kind e = 0 -> e = h_empty) HS6).
                 unfold HS6. rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact H05|].
                 unfold HE6. cbn [h_kind]. intros KZ. exfalso. unfold K_GZ in KZ. lia.
               - change (Forall hbytes_ok HS6).
                 unfold HS6. rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact HB5|].
                 intros bs [E|E]; discriminate E. }
             assert (DI8 : dinv (PA_model.vnote_d true (read_lineS len (zlength bytes1) (GzStateS.gz_err g1) vf) d6)).
             { apply PA_model.vnote_d_dinv; [lia| rewrite OB6; clear - RM3; lia| exact DI6]. }
             assert (DI9 : dinv (PA_model.vnote_d true rl
                                   (PA_model.vnote_d true (read_lineS len (zlength bytes1) (GzStateS.gz_err g1) vf) d6))).
             { apply PA_model.vnote_d_dinv; [exact LR9| | exact DI8].
               unfold PA_model.vnote_d; cbv zeta;
               destruct (d_terse d6); [| destruct (262144 <? _)];
               cbn [d_out_bytes sd_out sd_out_written sd_digest sd_out_bytes]; rewrite OB6; clear - RM3 LL; lia. }
             destruct (proj1 (MemInvSc_NL librep hp F _ st9 m9 _) MC9) as (LA9 & LBL9 & NL9 & LRB9).
             assert (KDS : keep_siteOS.KEEP_DEPTH_S <= ARM_STACK_S) by (apply Z.leb_le; vm_compute; reflexivity).
             eapply implMD_bind.
             { eapply (KEEP_IO KILLS HPUT KFILE LR_FRAME F (ac_sp F - 336) [] _ st9 m9 _ LA9 LBL9 1 bytes1).
               - exact AOK.
               - exact NL9.
               - exact LRB9.
               - apply rw_cells_nilG; clear - AL ALO ARS ATR AB47; lia.
               - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
               - exact SPD16.
               - unfold S_DS_FRAME; lia.
               - unfold ARM_STACK_S in KDS. clear - KDS ARS; lia.
               - exact DI9.
               - exact (PA_model.mf_pcfe _ _ _ MF9).
               - left; reflexivity.
               - exact RL4.
               - unfold DslZlibS.SC_IO. unfold zlength. clear - RL3 LENR; lia.
               - exact BA9.
               - unfold S39_RET_KEEP; vm_compute; reflexivity.
               - exact FRM9.
               - exact LOC9X.
               - pose proof (mf_alloc_n _ _ _ MF9) as MA9; unfold GzCloseM.GZCLOSE_TICKS_S; clear - MA9 RM2; lia. }
             cbv beta. intros [] d10 st10 ms10 PO10.
             destruct PO10 as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & k15 & FR10 & fc10 & m10
                               & c10 & -> & FRM10 & MC10 & FC10 & PR10 & DI10 & MF910).
             apply implMD_ret.
             rewrite (ret_pc_even S39_RET_KEEP) by (unfold S39_RET_KEEP; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
             apply (s39_s9 _ (zlength bytes1) m10 FR10 fc10); [exact R1R|].
             apply evt_done.
             assert (SV10 : rw_cells psegsS m10 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
             { eapply (rw_cells_presSG F (winVS F)); [exact SV9| exact PR10| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
               intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *. clear - Hq X; lia. }
             assert (LOC10 : rw_cells psegsS m10 (ac_sp F - 336) [CB 232 loc7]).
             { eapply (rw_cells_presSG F (winVS F)); [exact LOC9| exact PR10| unfold S_DS_FRAME; lia|].
               intros q Hq X. cbn in Hq. unfold winVS, S_V_OFF in *. clear - Hq X; lia. }
             assert (PRA10 : presS F (winArmS F) m m10).
             { eapply PA_fr_lib.presS_trans; [exact PRA9|]. eapply presS_monoG; [exact PR10| intros q X; left; exact X]. }
             assert (MF10 : mf (9 + 1 + 1 + GzCloseM.GZCLOSE_TICKS_S) d d10)
               by (eapply mf_trans; [exact MF9| exact MF910| lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia]).
             unfold arm_postS.
             do 31 eexists. split; [reflexivity|].
             split; [exact FRM10|]. split; [destruct (zlength bytes1 <? 0); unfold DSL_LIBERR, DSL_OK; lia|].
             split; [eexists; exact MC10|].
             split; [exact SV10|]. split; [exact LOC10|]. split; [exact PRA10|].
             eapply mf_arm_frame; [exact MF10| unfold ARM_OUT_MAX, ARM_NOTES_MAX, GzCloseM.GZCLOSE_TICKS_S; lia].
          --  
             apply implMD_ret_bind39. apply implMD_ret.
             apply (s39_s8 _ (zlength bytes1) (P_aflag.flag_val c3 P) m9 FR9 fc9);
               [exact R1R| rewrite <- KFV; lia| intros _| intros X; exfalso; apply X; rewrite <- KFV; reflexivity].
             apply evt_done.
             unfold arm_postS.
             do 31 eexists. split; [reflexivity|].
             split; [exact FRM9|]. split; [destruct (zlength bytes1 <? 0); unfold DSL_LIBERR, DSL_OK; lia|].
             split; [eexists; exact MC9|].
             split; [exact SV9|]. split; [exact LOC9|]. split; [exact PRA9|].
             eapply mf_arm_frame; [exact MF9| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
        *  
          rewrite (proj2 (Z.ltb_ge 0 r1) ltac:(clear - RNP; lia)). cbv iota.
          apply implMD_ret_bind39. apply implMD_ret.
          apply (s39_s7 _ r1 m8 FR8 fc8); [exact R1R| intros _ | intros X; exfalso; clear - X RNP; lia].
          apply evt_done.
          unfold arm_postS.
          do 31 eexists. split; [reflexivity|].
          split; [exact FRM8|]. split; [destruct (r1 <? 0); unfold DSL_LIBERR, DSL_OK; lia|].
          split; [eexists; exact MC8|].
          split; [exact SV8|]. split; [exact LOC8|]. split; [exact PRA8|].
          eapply mf_arm_frame; [exact MF8| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

   
  Lemma arm39_rd_tail :
    forall (F : actxS)
      (d : dstate bptr zt zobj)
      (st : PState)
      (ra : bv 64)
      (t0 : bv 64)
      (t1 : bv 64)
      (t2 : bv 64)
      (a0 : bv 64)
      (a1 : bv 64)
      (a2 : bv 64)
      (a3 : bv 64)
      (a4 : bv 64)
      (a5 : bv 64)
      (a6 : bv 64)
      (a7 : bv 64)
      (s2 : bv 64)
      (s3 : bv 64)
      (s4 : bv 64)
      (s5 : bv 64)
      (s6 : bv 64)
      (s7 : bv 64)
      (s8 : bv 64)
      (s9 : bv 64)
      (s10 : bv 64)
      (s11 : bv 64)
      (t3 : bv 64)
      (t4 : bv 64)
      (t5 : bv 64)
      (t6 : bv 64)
      (sv : list (bv 64))
      (loc : list (bv 8))
      (FR : bvmap 5 (bv 64))
      (fc : bv 32)
      (m : forall _ : bv 64, option (bv 8))
      (AOK : @sactx_ok rc F)
      (c : vmc)
      (MC : @MemInvSc rc librep hp F d st m c)
      (DI : dinv d)
      (ROOM : arm_room d)
      (NB0 : @eq Z (@d_nbits bptr zt zobj d) 0)
      (LSV : @eq nat (@Datatypes.length (bv 64) sv) 13%nat)
      (SV : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv))
      (LOC : rw_cells psegsS m (Z.sub (ac_sp F) 336) (@cons cell (CB 232 loc) (@nil cell)))
      (FRM : frm0 fc)
      (GRM : gz_roomS d)
      (EXK : ExitKitP.exit_kitP m)
      (A16 : @eq Z (Z.modulo (ac_sp F) 16) 0)
      (ALO : Z.le (@ATOP rc) (ac_lo F))
      (ARS : Z.le (Z.add (ac_lo F) 65536) (Z.sub (ac_sp F) 336))
      (ATR : Z.le (Z.add (ac_sp F) 1232) (ac_ab F))
      (AB47 : Z.le (ac_ab F) (Z.pow 2 47))
      (INB : @In block (ac_buf F) (ac_lb F))
      (PKC : @eq Z (pk_cfg (ac_k F)) (ac_cfg F))
      (AL : Z.le 140735332483072 (@ATOP rc))
      (RM1 : Z.le (@d_pc bptr zt zobj d) (@d_fe bptr zt zobj d))
      (RM2 : Z.lt (Z.add (@d_alloc_n bptr zt zobj d) 64) (Z.pow 2 31))
      (RM3 : Z.lt (Z.add (@d_out_bytes bptr zt zobj d) (Z.mul 239 64)) (Z.pow 2 62))
      (FS39 : Z.le (SysState.sysm_file_size (zt_sys (@d_t bptr zt zobj d))) SysState.FILE_MAX)
      (SPD16 : @eq Z (Z.modulo (Z.sub (ac_sp F) 336) 16) 0)
      (slot : N)
      (e : handle zobj)
      (y13 : bv 64)
      (y14 : bv 64)
      (y15 : bv 64)
      (y16 : bv 64)
      (m2 : forall _ : bv 64, option (bv 8)),
    let d2 : dstate bptr zt zobj := @sd_pc bptr zt zobj d (hget0_siteS.hget0_pcS d) in
    let c2 : vmc := set_pc c (hget0_siteS.hget0_pcS d) in
    forall (MC2 : @MemInvSc rc librep hp F d2 st m2 c2),
    let pv : Z := hget0_siteS.hget0_a0S c (@Some (prod N (handle zobj)) (@pair N (handle zobj) slot e)) in
    forall (A0R : and (Z.le 0 pv) (Z.lt pv (Z.pow 2 64)))
      (SL : N.lt slot 16)
      (EE : @eq (handle zobj) e (@nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj)))
      (HK : @eq Z (@h_kind zobj e) K_GZ)
      (HPN : not (@eq (option zobj) (@h_p zobj e) (@None zobj)))
      (HPA : hp (@h_p zobj e) pv)
      (P0 : Z.lt 0 pv)
      (MU2 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@nil (prod Z Z))) m m2)
      (WM2 : wmono psegsS m m2)
      (PR2 : presS F (winVS F) m m2)
      (PCB : and (Z.le (@d_pc bptr zt zobj d) (hget0_siteS.hget0_pcS d)) (Z.le (hget0_siteS.hget0_pcS d) (@d_fe bptr zt zobj d)))
      (DH2 : @eq (list (handle zobj)) (@d_h bptr zt zobj d2) (@d_h bptr zt zobj d))
      (PC2 : Z.le (@d_pc bptr zt zobj d2) (@d_fe bptr zt zobj d2))
      (MF2 : mf 0 d d2)
      (LA2 : list block)
      (LBL2 : list block)
      (V2 : VAT psegsS m2 (Z.add (ac_sp F) S_V_OFF) c2)
      (REL2 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d2 c2)
      (WF2 : @vm_wf zt zobj d2)
      (CH2 : arena_chain psegsS m2 (mv_arena c2) (@d_arena bptr zt zobj d2) LA2)
      (SCR2 : scratch_ok m2 d2 LA2)
      (HP2 : @RHEAP rc st (@app block (ac_lb F) (@app block LA2 LBL2)) m2)
      (BRK2 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried))
      (LR2 : librep m2 d2 (pws c2) LA2 LBL2)
      (AEF2 : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m2 d2)
      (SO2 : stdout_file m2 (ps_so st)),
    let P : list (bv 8) := to_bytes (@d_prog bptr zt zobj d2) in
    forall (PAY2 : bytes_at psegsS m2 (ac_pay F) P)
      (CFG2 : bytes_at psegsS m2 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d2)))
      (IB12 : Z.le (blk_addr (ac_buf F)) (ac_cfg F))
      (IB22 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d2))) (ac_pay F))
      (IB32 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d2))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F))))
      (ERR2 : rw_cells psegsS m2 RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d2)))) (@nil cell)))
      (UP2 : stdout_ptr_cells m2)
      (UR2 : prelro_cells0 m2)
      (SYS2 : TrampSysStmtS.sys_cells m2 (zt_sys (@d_t bptr zt zobj d2)))
      (SB2 : sbufs_cellsS m2)
      (MEMI2 : mem_inv psegsS m2)
      (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F))
      (WFC2 : vmc_wf c2)
      (PRE2 : P_aflag.u8_pre (Z.add (ac_sp F) S_V_OFF) c2 P)
      (PPOS2 : Z.lt 0 (ac_pay F))
      (PTOP2 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d2))) (@ATOP rc))
      (b0 : N)
      (d3 : dstate bptr zt zobj)
      (EBD : @eq (prod N (dstate bptr zt zobj)) (A26D.boundedD SC_IO d2) (@pair N (dstate bptr zt zobj) b0 d3))
      (BB : @eq Z (Z.of_N b0) (PA_stageS.bounded_val c2 P (Z.of_N SC_IO)))
      (REL3 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d3 (set_pc c2 (TakeModelS.u16_pc c2 P)))
      (WF3 : @vm_wf zt zobj d3)
      (K23 : PA_model.dkeep d2 d3)
      (PS3 : PA_model.prstep d2 d3)
      (PB2 : u8ro psegsS m2 (mv_prog c2) P)
      (z11 : bv 64)
      (z12 : bv 64)
      (z13 : bv 64)
      (z14 : bv 64)
      (m3 : forall _ : bv 64, option (bv 8))
      (MU3 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@nil (prod Z Z))) m2 m3)
      (WM3 : wmono psegsS m2 m3)
      (MI3 : mem_inv psegsS m3),
    let c3 : vmc := set_pc c2 (@snd Z Z (P_u16_u64.u16_fun (mv_frame_end c2) P (mv_pc c2))) in
    forall (V3 : VAT psegsS m3 (Z.add (ac_sp F) S_V_OFF) c3)
      (PB3 : u8ro psegsS m3 (mv_prog c2) P)
      (PW : vmc_wf c2)
      (PLE : Z.le (mv_pc c2) (mv_frame_end c2)),
    let u : Z := @fst Z Z (P_u16_u64.u16_fun (mv_frame_end c2) P (mv_pc c2)) in
    forall (UB : and (Z.le 0 u) (Z.lt u 65536))
      (len : Z)
      (B0E : @eq Z (Z.of_N b0) len)
      (E3P : @eq (list Z) (@d_prog bptr zt zobj d3) (@d_prog bptr zt zobj d2))
      (E3C : @eq (list Z) (@d_cfg bptr zt zobj d3) (@d_cfg bptr zt zobj d2))
      (E3F : @eq Z (@d_fe bptr zt zobj d3) (@d_fe bptr zt zobj d2))
      (E3H : @eq (list (handle zobj)) (@d_h bptr zt zobj d3) (@d_h bptr zt zobj d2))
      (E3T : @eq zt (@d_t bptr zt zobj d3) (@d_t bptr zt zobj d2))
      (E3A : @eq (list (prod bptr Z)) (@d_arena bptr zt zobj d3) (@d_arena bptr zt zobj d2))
      (E3B : @eq (list (prod N (prod bptr Z))) (@d_blocks bptr zt zobj d3) (@d_blocks bptr zt zobj d2))
      (E3S : @eq Z (@d_sched32 bptr zt zobj d3) (@d_sched32 bptr zt zobj d2))
      (E3N : @eq Z (@d_alloc_n bptr zt zobj d3) (@d_alloc_n bptr zt zobj d2))
      (E3OB : @eq Z (@d_out_bytes bptr zt zobj d3) (@d_out_bytes bptr zt zobj d2))
      (E3OW : @eq Z (@d_out_written bptr zt zobj d3) (@d_out_written bptr zt zobj d2))
      (E3DG : @eq Z (@d_digest bptr zt zobj d3) (@d_digest bptr zt zobj d2))
      (E3TE : @eq bool (@d_terse bptr zt zobj d3) (@d_terse bptr zt zobj d2))
      (MC3 : @MemInvSc rc librep hp F d3 st m3 c3)
      (MF23 : mf 0 d2 d3)
      (MF3 : mf 0 d d3)
      (PC3 : Z.le (@d_pc bptr zt zobj d3) (@d_fe bptr zt zobj d3))
      (SV2 : rw_cells psegsS m2 (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv))
      (LOC2 : rw_cells psegsS m2 (Z.sub (ac_sp F) 336) (@cons cell (CB 232 loc) (@nil cell)))
      (SV3 : rw_cells psegsS m3 (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv))
      (LOC3 : rw_cells psegsS m3 (Z.sub (ac_sp F) 336) (@cons cell (CB 232 loc) (@nil cell)))
      (PRA3 : presS F (winArmS F) m m3)
      (LA3 : list block)
      (LBL3 : list block)
      (V3' : VAT psegsS m3 (Z.add (ac_sp F) S_V_OFF) c3)
      (REL3' : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF3' : @vm_wf zt zobj d3)
      (CH3 : arena_chain psegsS m3 (mv_arena c3) (@d_arena bptr zt zobj d3) LA3)
      (SCR3 : scratch_ok m3 d3 LA3)
      (HP3 : @RHEAP rc st (@app block (ac_lb F) (@app block LA3 LBL3)) m3)
      (BRK3 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried))
      (LR3 : librep m3 d3 (pws c3) LA3 LBL3)
      (AEF3 : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m3 d3)
      (SO3 : stdout_file m3 (ps_so st))
      (PAY3 : bytes_at psegsS m3 (ac_pay F) (to_bytes (@d_prog bptr zt zobj d3)))
      (CFG3 : bytes_at psegsS m3 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d3)))
      (IB13 : Z.le (blk_addr (ac_buf F)) (ac_cfg F))
      (IB23 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d3))) (ac_pay F))
      (IB33 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d3))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F))))
      (ERR3 : rw_cells psegsS m3 RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d3)))) (@nil cell)))
      (UP3 : stdout_ptr_cells m3)
      (UR3 : prelro_cells0 m3)
      (SYS3 : TrampSysStmtS.sys_cells m3 (zt_sys (@d_t bptr zt zobj d3)))
      (SB3 : sbufs_cellsS m3)
      (MEMI3 : mem_inv psegsS m3)
      (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F))
      (WFC3 : vmc_wf c3)
      (PRE3 : P_aflag.u8_pre (Z.add (ac_sp F) S_V_OFF) c3 P)
      (P3E : @eq (list (bv 8)) (to_bytes (@d_prog bptr zt zobj d3)) P)
      (FOK : P_aflag.flag_ok c3)
      (kf : bool)
      (d4 : dstate bptr zt zobj)
      (EFL : @eq (prod bool (dstate bptr zt zobj)) (PA_model.flagD d3) (@pair bool (dstate bptr zt zobj) kf d4))
      (KFV : @eq Z (Z.b2z kf) (P_aflag.flag_val c3 P)),
    let c4 : vmc := P_aflag.flag_vmc c3 P in
    forall (REL4 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d4 c4)
      (WF4 : @vm_wf zt zobj d4)
      (K34 : PA_model.dkeep d3 d4)
      (MF34 : mf 0 d3 d4)
      (z1 : bv 64)
      (w11 : bv 64)
      (w12 : bv 64)
      (w13 : bv 64)
      (w14 : bv 64)
      (m4 : forall _ : bv 64, option (bv 8))
      (MU4 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 576) (Z.add (Z.add (ac_sp F) S_V_OFF) 584)) (@nil (prod Z Z)))) m3 m4)
      (WM4 : wmono psegsS m3 m4)
      (MI4 : mem_inv psegsS m4)
      (V4 : VAT psegsS m4 (Z.add (ac_sp F) S_V_OFF) c4)
      (PB4 : u8ro psegsS m4 (mv_prog c3) P)
      (E4P : @eq (list Z) (@d_prog bptr zt zobj d4) (@d_prog bptr zt zobj d3))
      (E4C : @eq (list Z) (@d_cfg bptr zt zobj d4) (@d_cfg bptr zt zobj d3))
      (E4F : @eq Z (@d_fe bptr zt zobj d4) (@d_fe bptr zt zobj d3))
      (E4H : @eq (list (handle zobj)) (@d_h bptr zt zobj d4) (@d_h bptr zt zobj d3))
      (E4T : @eq zt (@d_t bptr zt zobj d4) (@d_t bptr zt zobj d3))
      (E4A : @eq (list (prod bptr Z)) (@d_arena bptr zt zobj d4) (@d_arena bptr zt zobj d3))
      (E4B : @eq (list (prod N (prod bptr Z))) (@d_blocks bptr zt zobj d4) (@d_blocks bptr zt zobj d3))
      (E4S : @eq Z (@d_sched32 bptr zt zobj d4) (@d_sched32 bptr zt zobj d3))
      (E4N : @eq Z (@d_alloc_n bptr zt zobj d4) (@d_alloc_n bptr zt zobj d3))
      (E4OB : @eq Z (@d_out_bytes bptr zt zobj d4) (@d_out_bytes bptr zt zobj d3))
      (E4OW : @eq Z (@d_out_written bptr zt zobj d4) (@d_out_written bptr zt zobj d3))
      (E4DG : @eq Z (@d_digest bptr zt zobj d4) (@d_digest bptr zt zobj d3))
      (E4TE : @eq bool (@d_terse bptr zt zobj d4) (@d_terse bptr zt zobj d3))
      (MC4 : @MemInvSc rc librep hp F d4 st m4 c4)
      (MF4 : mf 0 d d4)
      (PC4 : Z.le (@d_pc bptr zt zobj d4) (@d_fe bptr zt zobj d4))
      (SV4 : rw_cells psegsS m4 (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv))
      (LOC4 : rw_cells psegsS m4 (Z.sub (ac_sp F) 336) (@cons cell (CB 232 loc) (@nil cell)))
      (PRA4 : presS F (winArmS F) m m4)
      (PNZ : not (@eq Z pv 0))
      (LA4 : list block)
      (LBL4 : list block)
      (NL4 : @MemInvScNL rc hp F d4 st m4 c4 LA4 LBL4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d4))))
      (LR4 : librep m4 d4 (pws c4) LA4 LBL4)
      (V4n : VAT psegsS m4 (Z.add (ac_sp F) S_V_OFF) c4)
      (REL4n : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d4 c4)
      (WF4n : @vm_wf zt zobj d4)
      (CH4 : arena_chain psegsS m4 (mv_arena c4) (@d_arena bptr zt zobj d4) LA4)
      (SCR4 : scratch_ok m4 d4 LA4)
      (HP4 : @RHEAP rc st (@app block (ac_lb F) (@app block LA4 LBL4)) m4)
      (BRK4 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried))
      (AEF4 : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m4 d4)
      (SO4 : stdout_file m4 (ps_so st))
      (PAY4 : bytes_at psegsS m4 (ac_pay F) (to_bytes (@d_prog bptr zt zobj d4)))
      (CFG4 : bytes_at psegsS m4 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d4)))
      (IB14 : Z.le (blk_addr (ac_buf F)) (ac_cfg F))
      (IB24 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d4))) (ac_pay F))
      (IB34 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d4))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F))))
      (ERR4 : rw_cells psegsS m4 RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d4)))) (@nil cell)))
      (UP4 : stdout_ptr_cells m4)
      (UR4 : prelro_cells0 m4)
      (SYS4 : TrampSysStmtS.sys_cells m4 (zt_sys (@d_t bptr zt zobj d4)))
      (SB4 : sbufs_cellsS m4)
      (MEMI4 : mem_inv psegsS m4)
      (ST4 : stk psegsS m4 (ac_lo F) (ac_sp F))
      (WHL4 : @eq nat (@Datatypes.length (handle zobj) (@d_h bptr zt zobj d4)) 16%nat)
      (KE : forall (e : handle zobj) (_ : @In (handle zobj) e (@d_h bptr zt zobj d4)), and (iff (@eq Z (@h_kind zobj e) K_DEF) (@ex zstrm (fun z : zstrm => @ex deflate_state (fun ds : deflate_state => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_def z ds)))))) (and (iff (@eq Z (@h_kind zobj e) K_INF) (@ex zstrm (fun z : zstrm => @ex inflate_state (fun st : inflate_state => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_inf z st)))))) (and (forall _ : @eq Z (@h_kind zobj e) 0, @eq (option zobj) (@h_p zobj e) (@None zobj)) (and (@ex Z (fun pv : Z => and (hp (@h_p zobj e) pv) (and (Z.le 0 pv) (Z.lt pv (Z.pow 2 64))))) (and (iff (@eq Z (@h_kind zobj e) K_RAW) (@ex (list Z) (fun bs : list Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_raw bs))))) (and (iff (@eq Z (@h_kind zobj e) K_ZBUF) (@ex (list Z) (fun bs : list Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_zbuf bs))))) (and (iff (@eq Z (@h_kind zobj e) K_GZ) (@ex GzStateS.gzst (fun g : GzStateS.gzst => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g))))) (iff (@eq Z (@h_kind zobj e) K_FD) (@ex Z (fun fd : Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_fd fd))))))))))))
      (KG : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i 16) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d4) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) (@nthN Z i (pws c4) 0) g)
      (DH4 : @eq (list (handle zobj)) (@d_h bptr zt zobj d4) (@d_h bptr zt zobj d))
      (DT4 : @eq zt (@d_t bptr zt zobj d4) (@d_t bptr zt zobj d))
      (EN : @eq (handle zobj) (@nthN (handle zobj) slot (@d_h bptr zt zobj d4) (@h_empty zobj)) e)
      (EIN : @In (handle zobj) e (@d_h bptr zt zobj d4))
      (KGZ : iff (@eq Z (@h_kind zobj e) K_GZ) (@ex GzStateS.gzst (fun g : GzStateS.gzst => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g)))))
      (g : GzStateS.gzst)
      (HPG : @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g)))
      (HPG4 : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) slot (@d_h bptr zt zobj d4) (@h_empty zobj))) (@Some zobj (ZO_gz g)))
      (GHI : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g)
      (LENR : and (Z.le 0 len) (Z.le len 32768))
      (HREP : GzStateP.gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g)
      (HHI : forall _ : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_READ, GzRepsC.gz_rhinvC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g)
      (HIH : forall _ : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_WRITE, and (@eq Z (GzStateS.gz_have g) 0) (GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g))
      (PBK4 : @Permutation N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d4)) (Spec.DslSpec.LibInvD.slots_blks (@d_h bptr zt zobj d4)))
      (LBR4 : LibBlkMap.lbl_rel (@d_blocks bptr zt zobj d4) LBL4)
      (DI2 : dinv d2)
      (DI3 : dinv d3)
      (DI4 : dinv d4)
      (ND4 : @List.NoDup N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d4)))
      (NB4 : @List.NoDup bptr (@map block bptr blk_id LBL4))
      (GIH : GzStateP.gz_in_heap (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) g (@app block (@app block (ac_lb F) LA4) LBL4))
      (GND : @List.NoDup N (GzStateS.gz_blks g))
      (SW4 : SysState.sys_wf (zt_sys (@d_t bptr zt zobj d4)))
      (LOC4X : GzLocaleP.LOCALE_OK psegsS m4 (Z_to_bv 64 RATP))
      (RAE : @eq Z (Z.modulo (@bv_unsigned 64 (Z_to_bv 64 S39_RET_READ)) 2) 0)
      (WA4 : and (Z.le 0 (@d_alloc_n bptr zt zobj d4)) (Z.lt (@d_alloc_n bptr zt zobj d4) (Z.pow 2 31)))
      (AN4 : @eq Z (@d_alloc_n bptr zt zobj d4) (@d_alloc_n bptr zt zobj d))
      (ENT : GzRdDinvS.rd_entry g)
      (j : Z)
      (RUN : @GzRunFacts.gz_runL (prod (prod Z (list Z)) GzStateS.gzst) GzRdRun39.GZREAD_RUN_TICKS j ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (fun G : Type => @GzReadFuel.rd_look StrError.strerror_m G) (fun G : Type => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G) ZHooksS.zgS hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g) (GzStateS.gz_blks g) (fun (r : prod (prod Z (list Z)) GzStateS.gzst) (kept : list N) => and (@Permutation N (GzStateS.gz_blks (@snd (prod Z (list Z)) GzStateS.gzst r)) kept) (forall _ : @List.NoDup N kept, GzCloseRunS.gzclose_ok (@snd (prod Z (list Z)) GzStateS.gzst r))))
      (ga1 : prod (prod Z (list Z)) GzStateS.gzst)
      (gs1 : ZHooksS.zgS)
      (es1 : list ZHooksD.zev)
      (RR1 : @eq (Prog.M (prod (prod (prod Z (list Z)) GzStateS.gzst) ZHooksS.zgS)) (@GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (fun G : Type => @GzReadFuel.rd_look StrError.strerror_m G) (fun G : Type => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G) ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g (@ZHooksS.gs0 bptr d4)) (@Prog.MRet (prod (prod (prod Z (list Z)) GzStateS.gzst) ZHooksS.zgS) (@pair (prod (prod Z (list Z)) GzStateS.gzst) ZHooksS.zgS ga1 gs1)))
      (LG1 : @eq (list ZHooksD.zev) (ZHooksS.gs_log gs1) (@app ZHooksD.zev (@rev ZHooksD.zev es1) (ZHooksS.gs_log (@ZHooksS.gs0 bptr d4))))
      (SC1 : @eq Z (ZHooksS.gs_sched32 gs1) (ZHooksS.gs_sched32 (@ZHooksS.gs0 bptr d4)))
      (CF1 : @eq (list Z) (ZHooksS.gs_cfg gs1) (ZHooksS.gs_cfg (@ZHooksS.gs0 bptr d4)))
      (EV1 : GzRunS.gz_events_ok (ZHooksS.gs_tick (@ZHooksS.gs0 bptr d4)) (GzStateS.gz_blks g) (@nil N) es1)
      (TK1 : @eq Z (ZHooksS.gs_tick gs1) (GzRunFacts.gz_tick_end (ZHooksS.gs_tick (@ZHooksS.gs0 bptr d4)) es1))
      (NT1 : Z.le (Z.of_nat (GzRunS.gz_ntick es1)) GzRdRun39.GZREAD_RUN_TICKS)
      (RQ1 : @Forall ZHooksD.zev OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es1)
      (PK1 : Z.le (GzRunS.gz_peak 0 es1) j)
      (SW1 : SysState.sys_wf (ZHooksS.gs_sys gs1))
      (REL1 : and (@Permutation N (GzStateS.gz_blks (@snd (prod Z (list Z)) GzStateS.gzst ga1)) (GzRunS.gz_kept (GzStateS.gz_blks g) es1)) (forall _ : @List.NoDup N (GzRunS.gz_kept (GzStateS.gz_blks g) es1), GzCloseRunS.gzclose_ok (@snd (prod Z (list Z)) GzStateS.gzst ga1)))
      (MR : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_READ)
      (RH : GzReadM.gz_rhinv g)
      (RWQ : OIdef.WQ g)
      (RUI : OIdef.GzUI g)
      (RWB : OIdef.GzWB g)
      (RCP0 : forall _ : @eq Z (GzStateS.gz_how g) GzStateS.COPY, @eq Z (GzStateS.gz_avail_in g) 0)
      (BND : GzBoundS.gz_bndU g)
      (RDF4 : forall _ : not (@eq (option SysState.desc) (SysState.desc_of (zt_sys (@d_t bptr zt zobj d4)) (GzStateS.gz_fd g)) (@None SysState.desc)), Z.le (SysState.s_size (zt_sys (@d_t bptr zt zobj d4))) GzReadM.GZ_RD_FILE_MAX)
      (RDW : GzReadRun.gz_rdW g)
      (MSGOK : GzReadRun.gz_msgok g)
      (RB : GzReadFuel.rd_bounded g (@ZHooksS.gs0 bptr d4))
      (SCB : and (Z.lt 0 S_SC_IO39) (and (Z.le AddrPS.img_lo S_SC_IO39) (Z.le (Z.add S_SC_IO39 32769) AddrPS.img_hi)))
      (LENM : and (Z.le 0 len) (Z.le len GzReadM.GZ_RD_LEN_MAX))
      (RMT : Z.lt (Z.add (@d_alloc_n bptr zt zobj d4) GzReadPW2.GZREADX_TICKS_W) (Z.pow 2 31))
      (r1 : Z)
      (bytes1 : list Z)
      (g1 : GzStateS.gzst)
      (d5 : dstate bptr zt zobj)
      (st5 : PState)
      (ms5 : machine_state)
      (POST : @ex (bv 64) (fun t0' : bv 64 => @ex (bv 64) (fun t1' : bv 64 => @ex (bv 64) (fun t2' : bv 64 => @ex (bv 64) (fun a1' : bv 64 => @ex (bv 64) (fun a2' : bv 64 => @ex (bv 64) (fun a3' : bv 64 => @ex (bv 64) (fun a4' : bv 64 => @ex (bv 64) (fun a5' : bv 64 => @ex (bv 64) (fun a6' : bv 64 => @ex (bv 64) (fun a7' : bv 64 => @ex (bv 64) (fun t3' : bv 64 => @ex (bv 64) (fun t4' : bv 64 => @ex (bv 64) (fun t5' : bv 64 => @ex (bv 64) (fun t6' : bv 64 => @ex (bvmap 5 (bv 64)) (fun F' : bvmap 5 (bv 64) => @ex (bv 32) (fun fc' : bv 32 => @ex (forall _ : bv 64, option (bv 8)) (fun m' : forall _ : bv 64, option (bv 8) => @ex (list block) (fun LBL' : list block => and (@eq machine_state ms5 (MS (mkR (Z_to_bv 64 S39_RET_READ) (Z_to_bv 64 (Z.sub (ac_sp F) 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0' t1' t2' (Z_to_bv 64 (Z.add (ac_sp F) S_V_OFF)) (Z_to_bv 64 2) (GzReadP.wz (@fst Z (list Z) (@fst (prod Z (list Z)) GzStateS.gzst (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1)))) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (P_aflag.flag_val c3 P)) (Z_to_bv 64 pv) (Z_to_bv 64 len) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc (Z_to_bv 64 S39_RET_READ)) fc' (@None (bv 64)) m' (seg_rom psegsS))) (and (GzCallP.gz_call_post psegsS AddrPS.d_fabsent (@RHEAP rc) PSpPres.rpres LibBlkMap.lbl_rel (@SchedRepS.sched_repS zt zobj) SchedRepS.sched_fpS (@rauxv_ok rc) (Z_to_bv 64 (Z.sub (ac_sp F) 336)) (Z_to_bv 64 RATP) (@app block (ac_lb F) LA4) LBL4 (fun a : Z => or (GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g a) (GzReadP.in_buf S_SC_IO39 len a)) (ac_lo F) m4 st5 d5 m' LBL' fc' (ac_ab F)) (and (GzCallP.gz_lkeep LibBlkMap.bmap d4 d5 LBL4 LBL') (and (GzStateP.gz_in_heap (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL') (@snd (prod Z (list Z)) GzStateS.gzst (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1)) LBL') (and (GzCallP.gz_bkeep d4 d5 LBL4 (fun a : Z => GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g a)) (and (@GzReadPW2.rd_hpostW2 psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC (prod (prod Z (list Z)) GzStateS.gzst) (fun _ : prod (prod Z (list Z)) GzStateS.gzst => g1) pv (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1) m' (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL')) (and (GzReadP.buf_bytes psegsS S_SC_IO39 bytes1 m') (and (GzReadPW2.blk_mkeep g g1 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL')) (@ex (list (bv 8)) (fun junk : list (bv 8) => rw_cells psegsS m' S_SC_IO39 (@cons cell (CB (Z.to_nat len) junk) (@nil cell))))))))))))))))))))))))))))))
      (ER1 : @eq (prod (prod Z (list Z)) GzStateS.gzst) (@fst (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1) d5)) ga1)
      (ZX : ZliftSExitP.zexit_shape d4 (@snd (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1) d5)))
      (TK : @eq Z (@d_alloc_n bptr zt zobj (@snd (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1) d5))) (ZHooksS.gs_tick gs1))
      (SO : @eq stdout_st (ps_so st5) (ps_so st))
      (EE5 : @eq Z (zt_errno (@d_t bptr zt zobj d5)) (ZHooksS.gs_errno gs1))
      (RF : ZliftSRefileP.gz_refile_facts d4 (@snd (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1) d5)) slot g (@snd (prod Z (list Z)) GzStateS.gzst (@fst (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1) d5))) GzRdRun39.GZREAD_RUN_TICKS),
    @implM PState psegsS (prod Z (dstate bptr zt zobj)) (@bindD PState bptr zt zobj unit Z (@ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g1) (@h_n zobj e)) (fun _ : unit => @bindD PState bptr zt zobj unit Z (@znote PState bptr ps_so set_so_ps (@app Z (s "gz_read len=") (@app Z (udecZ len) (@app Z (s " rc=") (@app Z (sdecZ r1) (@app Z (s " err=") (@app Z (sdecZ (GzqS.gz_errnum g1)) (@app Z (s " eof=") (@app Z (sdecZ (GzqS.gzeof_m g1)) (@cons Z 10 (@nil Z))))))))))) (fun _ : unit => @bindD PState bptr zt zobj unit Z (if Z.ltb 0 r1 then @bindD PState bptr zt zobj unit unit (@zreport PState bptr ps_so set_so_ps (s "  data") 0 bytes1) (fun _ : unit => if kf then @ZArmsD.keepD PState bptr raw_malloc raw_free K_RAW bytes1 else @ret PState bptr zt zobj unit tt) else @ret PState bptr zt zobj unit tt) (fun _ : unit => @ret PState bptr zt zobj Z (if Z.ltb r1 0 then DSL_LIBERR else DSL_OK)))) d5) st5 (@arm_postS rc librep hp F 39 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms5.
  Proof.
    intros F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM GRM EXK A16 ALO ARS ATR AB47 INB PKC AL RM1 RM2 RM3 FS39 SPD16 slot e y13 y14 y15 y16 m2 d2 c2 MC2 pv A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 PCB DH2 PC2 MF2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 BRK2 LR2 AEF2 SO2 P PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 WFC2 PRE2 PPOS2 PTOP2 b0 d3 EBD BB REL3 WF3 K23 PS3 PB2 z11 z12 z13 z14 m3 MU3 WM3 MI3 c3 V3 PB3 PW PLE u UB len B0E E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE MC3 MF23 MF3 PC3 SV2 LOC2 SV3 LOC3 PRA3 LA3 LBL3 V3' REL3' WF3' CH3 SCR3 HP3 BRK3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3 WFC3 PRE3 P3E FOK kf d4 EFL KFV c4 REL4 WF4 K34 MF34 z1 w11 w12 w13 w14 m4 MU4 WM4 MI4 V4 PB4 E4P E4C E4F E4H E4T E4A E4B E4S E4N E4OB E4OW E4DG E4TE MC4 MF4 PC4 SV4 LOC4 PRA4 PNZ LA4 LBL4 NL4 LR4 V4n REL4n WF4n CH4 SCR4 HP4 BRK4 AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 MEMI4 ST4 WHL4 KE KG DH4 DT4 EN EIN KGZ g HPG HPG4 GHI LENR HREP HHI HIH PBK4 LBR4 DI2 DI3 DI4 ND4 NB4 GIH GND SW4 LOC4X RAE WA4 AN4 ENT j RUN ga1 gs1 es1 RR1 LG1 SC1 CF1 EV1 TK1 NT1 RQ1 PK1 SW1 REL1 MR RH RWQ RUI RWB RCP0 BND RDF4 RDW MSGOK RB SCB LENM RMT r1 bytes1 g1 d5 st5 ms5 POST ER1 ZX TK SO EE5 RF.
        destruct POST as (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & FR5 & fc5 & m5 & LBL5 & -> &
                          GPOST & LK5 & GIH5 & GBK5 & QP).    
        cbn [fst snd] in ER1, ZX, TK, SO, RF, QP. subst ga1.
        destruct QP as (((GREP5 & GRH5) & GWQ5 & GUI5 & GCP5) & BB5 & MK5 & (junk5 & WIN5)).
        cbv beta in RR1.
        pose proof (GzReadRunLenC.gzread_resL _ _ len g (ZHooksS.gs0 d4) r1 bytes1 g1 gs1 (conj RH MSGOK) RDW SW4 LENM RR1)
          as (RL1 & RL2 & RL3).
         
        assert (GBOK : GzStateS.gz_bytes_ok g)
          by (destruct HREP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                                _ & _ & _ & _ & _ & _ & GRG & _);
              exact (GzBytesS.gz_ranges_bytes g GRG)).
        pose proof (S_A40_bytes.rb_entry40 g ENT GBOK RH) as RB4.
        assert (IB4 : GzBytesLC.Ib (ZHooksS.gs0 d4)) by (unfold GzBytesLC.Ib; destruct SW4 as (_ & IBY & _); exact IBY).
        pose proof (GZRBYTES g len (ZHooksS.gs0 d4) r1 bytes1 g1 gs1 RB4 IB4 RR1) as RL4.
        assert (R1R : - 2 ^ 31 <= r1 < 2 ^ 31).
        { destruct (Z_lt_ge_dec 0 r1) as [H|H]; [rewrite (RL2 H); clear - RL3 LENR; lia| clear - RL1 H; lia]. }
        assert (NTB : 0 <= Z.of_nat (GzRunS.gz_ntick es1) <= 9) by (unfold GzRdRun39.GZREAD_RUN_TICKS in NT1; lia).
        assert (TKE : d_alloc_n d5 = d_alloc_n d4 + Z.of_nat (GzRunS.gz_ntick es1)).
        { rewrite TK, TK1. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq; clear - WA4 AN4 RM2 NTB; lia. }
        assert (TKR : 0 <= d_alloc_n d5 < 2^31) by (rewrite TKE; clear - WA4 AN4 RM2 NTB; lia).
        assert (XIN : forall a, (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d4) LBL4) pv g a \/ GzReadP.in_buf S_SC_IO39 len a) ->
                        in_block LBL4 a \/ (S_SC_IO <= a < S_SC_IO + len)).
        { intros a [[Ha|(bx & k & _ & _ & Hk & Hr)]|Hb].
          - left. destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                              (k & Hk & HA & Hn) & _).
            exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| clear - Ha HA Hn; lia].
          - left. exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact Hr].
          - right. exact Hb. }
        pose proof (@GzArmCallBufP.minv_of_gz_call_post_buf rc hp F d4 d5 st st5 m4 m5 c4 LA4 LBL4 LBL5 _ (ac_sp F - 336) fc5 len
                      AOK ltac:(unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia) NL4 GPOST XIN ltac:(lia) (ex_intro _ junk5 WIN5)
                      ZX TKR SO)
          as (NL5 & PRA5 & MAG5 & FC5 & ND5 & IDS5).
         
        unfold ZArmsGen.hstore.
        apply PA_fr_lib.implMD_modify_bind. cbv beta.
        set (HE6 := {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n e |} : handle DslZlibS.zobj).
        set (d6 := sd_h d5 (set_nthN slot (d_h d5) HE6)).
        pose proof RF as (Fr & nb & INC & DB & DH5 & PERM5 & ND5' & NBF).
        pose proof GPOST as (DP5 & XP5 & NDB5 & IDB5).
        pose proof DP5 as (MI5 & STK5 & RAUX5 & RH5 & LBR5 & RP5 & SYS5 & ERR5 & SCH5 & KL5).
        assert (NB5 : List.NoDup (map blk_id LBL5)).
        { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH5) as NDA. rewrite !map_app in NDA.
          exact (NoDup_app_remove_l _ _ NDA). }
        destruct (ZliftSRefileP.refile_lbl d4 d5 Fr nb LBL4 LBL5 DB LBR4 LBR5 ND4 NDB5 NB5 LK5) as (NL & ELBL & LRNL).
        assert (SELF4 : GzStateP.blk_is (LibBlkMap.bmap (d_blocks d4) LBL4) (GzStateS.gz_self g) pv 248).
        { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            SB & _). exact SB. }
        destruct (@GzRefileMachBufP.refile_mach_buf rc hp F d4 d5 st st5 m4 m5 c4 LA4 LBL4 LBL5 (ac_sp F - 336) fc5 slot g g1
                    GzRdRun39.GZREAD_RUN_TICKS len AOK ltac:(unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia) NL4 GPOST
                    ltac:(lia) SL HPG4 SELF4 PBK4 ND4 LBR4 RF) as (M2 & M3).
         
        assert (GM1 : GzStateS.gz_mode g1 = GzStateS.gz_mode g) by (destruct GRH5 as (M1 & _); rewrite M1, MR; reflexivity).
        assert (HINV6 : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC
                          GzRepsC.gz_whinvC m5 (LibBlkMap.bmap (d_blocks d6) LBL5) pv g1).
        { change (d_blocks d6) with (d_blocks d5).
          split; [exact GREP5|]. split.
          - intros _. split; [exact GRH5|].
            pose proof (gzread_rdWB39 g len (ZHooksS.gs0 d4) r1 bytes1 g1 gs1 (conj RH MSGOK) RDW LENM SW4 RR1) as WB1.
            

            assert (SZ1 : GzStateS.gz_size g1 = 0 -> GzStateS.gz_how g1 = GzStateS.LOOK /\ GzStateS.gz_again g1 = 0).
            { exact (proj1 (GzReadSzPf.gzread_sz ZHooksD.G0 GzReadM.GZ_RD_FUEL
                              GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g (GZS0 _ _ _ _ GHI MR)
                              (GzReadSzPf.rhinv_want g RH)
                              (ZHooksS.gs0 d4) (r1, bytes1, g1) gs1 RR1)). }
            assert (EA1 : GzEAKeepLoad.gz_ea g1).
            { refine (GzEAKeepLoad.gzread_m_ear GzStateS.GZ_READ
                        StrError.strerror_m GzReadM.GZ_RD_FUEL (ZHooksS.hooksS ZHooksD.G0) GzReadM.GZ_RD_FUEL
                        (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g (ZHooksS.gs0 d4) (r1, bytes1, g1) gs1 _ RR1 _).
              - intros _. exact (GZEA _ _ _ _ GHI MR).
              - cbn [snd]. rewrite GM1. exact MR. }
            lazymatch goal with
            | |- _ /\ _ /\ _ /\ _ /\ _ /\ _ => exact (conj GWQ5 (conj GUI5 (conj WB1 (conj GCP5 (conj SZ1 EA1)))))
            | |- _ => exact (conj GWQ5 (conj GUI5 (conj WB1 GCP5)))
            end.
          - intros MW. exfalso. rewrite GM1, MR in MW. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in MW. lia. }
        pose proof (f_equal d_t ZX) as DT5. pose proof (f_equal d_arena ZX) as DA5. pose proof (f_equal d_h ZX) as DHX.
        cbn in DT5, DA5, DHX.
         
        assert (ZT6 : ZtInvU.ztinv d6).
        { pose proof (LR_ZTINV _ _ _ _ _ LR4) as Z4.
           
          assert (ERR5R : - 2 ^ 31 <= zt_errno (d_t d5) < 2 ^ 31).
          { rewrite EE5.
            apply (GzRdErrno.gzread_errno ZHooksD.G0 GzReadM.GZ_RD_FUEL GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)
                     GzReadM.GZ_RD_FUEL len g (ZHooksS.gs0 d4) (r1, bytes1, g1) gs1); [| exact RR1].
            unfold GzRdErrno.erange. cbn [ZHooksS.gs_errno ZHooksS.gs0]. exact (ERRNO_RNG d4 Z4). }
          pose proof (ztinv_t39 d4 (zt_sys (d_t d5)) (zt_errno (d_t d5)) Z4 ERR5R) as Z4t.
          apply (HStoreKitS.ztinv_refile37 _ d6 slot HE6 Z4t).
          - unfold d6. cbn [d_t sd_h sd_t]. exact DT5.
          - unfold d6. cbn [d_h sd_h sd_t]. rewrite DHX. reflexivity.
          - intros z ds H. discriminate H.
          - intros z st0 H. discriminate H.
          - intros g0 Hp. unfold HE6 in Hp |- *. cbn [h_p h_n] in Hp |- *. injection Hp as Eg0. subst g0.
            rewrite GM1.
            pose proof Z4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
            destruct (ZSM e g EIN HPG) as [[M N]|[M N]]; [left | right]; (split; [exact M | exact N]). }
         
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
        { unfold HS6. rewrite set_nthN_set_nth. apply (HStoreKitS.hs_rel_set_nth37 hp _ _ _ HE6 h_empty HSR5).
          intros [[k p] n] HR. rewrite <- nthN_nth, DHX, EN in HR. unfold HE6. cbn in HR |- *.
          destruct HR as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ4.
          split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; clear - PNZ4 Hp; lia|]. split; [exact Hp | exact Hn]. }
        assert (WF6 : vm_wf (sd_h d5 HS6)).
        { apply HStoreKitS.vm_wf_sd_h37; [exact WF5 | unfold HS6; rewrite length_set_nthN; exact WHL5 |].
          unfold HS6. rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact WH5 |].
          pose proof (proj1 (Forall_forall _ _) WH5 e EIN5) as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE6.
          cbn [h_kind h_n]. rewrite <- HK. split; [exact W1 | exact W2]. }
        

        assert (GR6 : forall i g0, (i < 16)%N -> h_p (nthN i HS6 h_empty) = Some (ZO_gz g0) ->
                        GzBoundS.gz_runU (d_steps (sd_h d5 HS6)) g0).
        { assert (ST6 : d_steps (sd_h d5 HS6) = d_steps d4).
          { cbn [d_steps sd_h]. pose proof (f_equal d_steps ZX) as SX. cbn in SX. clear - SX; lia. }
          rewrite ST6. unfold HS6. rewrite DHX.
          apply (runU_set39 (d_h d4) slot HE6 (d_steps d4) (minvc_runU39 _ _ _ _ _ _ _ MC4)).
          intros g0 Hp. unfold HE6 in Hp. cbn [h_p] in Hp. injection Hp as <-.
          destruct GRM as (GS1 & GSR).
          assert (HPGd : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite <- DH4; exact HPG4).
          destruct (gzread_rstep39 g len (ZHooksS.gs0 d4) r1 bytes1 g1 gs1 RH MSGOK RDW RCP0
                      BND SW4 RDF4 LENM RR1) as (LW1 & SM1).
          pose proof (GzBoundS_proof.gz_runU_step (d_steps d - 1) g g1 ltac:(lia) (GSR slot g SL HPGd) LW1 SM1) as RU.
          rewrite (mf_steps _ _ _ MF4). replace (d_steps d) with (d_steps d - 1 + 1) by lia. exact RU. }
        pose proof (HStoreKitS.minvnl_hstore37 hp F d5 HS6 st5 m5 m5 c4 LA4 LBL5 _ [] AOK NL5 (munch_refl [] m5)
                      (wmono_refl psegsS m5) MI5 (Forall_nil _) (HStoreKitS.vm_rel_sd_h37 _ _ _ _ _ _ REL5 HSR6) WF6 GR6) as NL6.
        change (sd_h d5 HS6) with d6 in NL6.
        assert (MC6 : MemInvSc librep hp F d6 st5 m5 c4)
          by (apply MemInvSc_NL; exists LA4, LBL5; split; [exact NL6 | exact LR6]).
         
        rewrite (ret_pc_even S39_RET_READ) by (unfold S39_RET_READ; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
        pose proof (GzqRepCellsP.gzrep_gzeof_cells psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m5 _ pv g1 GREP5 P0) as GC5.
        pose proof (GzqRepCellsP.gzrep_bounds psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m5 _ pv g1 GREP5) as (_ & _ & GR5).
        destruct (GzqLocalsP.gzrep_gzerror_cells psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m5 _ pv g1 GREP5 P0) as (ma & GE).
        assert (LOC5 : rw_cells psegsS m5 (ac_sp F - 336) [CB 232 loc]).
        { apply (GzRepsCFrame.rw_cells_agree_pw m4 m5 _ _ LOC4). intros a Ha. cbn [cells_size csize] in Ha.
          apply MAG5; clear - Ha AL ALO ARS ATR AB47; lia. }
        destruct (GzqLocalsP.locals_split112 psegsS m5 (ac_sp F - 336) loc LOC5) as (l1 & w & l2 & LS5).
        pose proof (GzqLocalsP.locals_e_cell psegsS m5 (ac_sp F - 336) l1 w l2 LS5) as EC5.
        apply PA_fr_lib.implM_prefix'.
        eapply (s39_s4 _ _ (ac_sp F - 336) w m5 FR5 fc5); [exact EC5| exact MI5|].
        intros m6 CQ6 MU6 WM6 MI6.
         
        assert (PVR : pv + 248 <= ATOP /\ (pv + 248 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv)).
        { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            (k & Hk & HA & Hn) & _).
          pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KIN.
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4
                        ltac:(apply in_or_app; right; apply in_or_app; right; exact KIN)) as (_ & _ & _ & R4 & R5).
          clear - HA Hn R4 R5. lia. }
        assert (TRH6 : forall A cs, rw_cells psegsS m5 A cs -> A + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsS m6 A cs).
        { intros A cs RC HA1. eapply (rw_cells_transport psegsS); [exact RC| exact MU6| exact WM6|].
          cbn [disjoint_from]. split; [clear - HA1 AL ALO ARS; lia| exact I]. }
        assert (VALID1 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g1) = true) by (rewrite GM1, MR; reflexivity).
        destruct GE as (GE1 & GE2 & GE3 & GE4 & GE5 & GE6 & GE7 & GE8).
        unfold S_GQ_ERR.
        eapply (GZE _ pv (ac_sp F - 336 + 112) (GzStateS.gz_mode g1) (GzStateS.gz_err g1) ma m6 FR5 fc5).
        { exact MI6. }
        { right. split; [exact GE1|]. split; [exact GE2|]. split; [exact GE3|]. split; [exact GE4|]. split; [exact GE5|].
          split; [apply TRH6; [exact GE6| cbn [cells_size csize]; clear - PVR; lia]|].
          split; [apply TRH6; [exact GE7| cbn [cells_size csize]; clear - PVR; lia]|].
          apply TRH6; [exact GE8| cbn [cells_size csize]; clear - PVR; lia]. }
        { right. split; [clear - PVR AL ALO ARS ATR AB47; lia|]. split; [clear - PVR AL ALO ARS ATR AB47; lia|].
          split; [exists (Z_to_bv 64 0); exact CQ6|]. right. clear - PVR AL ALO ARS ATR AB47. lia. }
        { intros y11'' y12'' y13'' NS. exfalso. unfold GzqLeaf.gzerror_stores in NS.
          rewrite VALID1, (proj2 (Z.eqb_neq pv 0)), (proj2 (Z.eqb_neq (ac_sp F - 336 + 112) 0)) in NS
            by (clear - P0 AL ALO ARS ATR AB47; lia).
          discriminate. }
        intros m7 y11'' y12'' y13'' STO CQ7 MU7 WM7 MI7.
        rewrite (ret_pc_even S39_RET_ERR) by (unfold S39_RET_ERR; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
         
        assert (ER1' : - 2 ^ 31 <= GzStateS.gz_err g1 < 2 ^ 31) by (unfold GzStateS.gz_s32 in GE4; clear - GE4; lia).
        eapply (s39_s5 _ _ (ac_sp F - 336) (GzStateS.gz_err g1) m7 FR5 fc5); [exact ER1'| exact CQ7|].
        assert (TRH7 : forall A cs, rw_cells psegsS m5 A cs -> A + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsS m7 A cs).
        { intros A cs RC HA1. eapply (rw_cells_transport psegsS); [apply TRH6; [exact RC| exact HA1]| exact MU7| exact WM7|].
          cbn [disjoint_from]. split; [clear - HA1 AL ALO ARS; lia| exact I]. }
        unfold GzqLeaf.gzeof_cells in GC5. destruct GC5 as (GC1 & GC2 & GC4 & GC5' & GC6 & GC7).
        unfold S_GQ_EOF.
        eapply (GZF _ pv (GzStateS.gz_mode g1) (GzStateS.gz_past g1) m7 FR5 fc5);
          [exact MI7| right; split; [exact GC1|]; split; [exact GC2|]; split; [exact GC4|]; split; [exact GC5'|];
                      split; [apply TRH7; [exact GC6| cbn [cells_size csize]; clear - PVR; lia]
                             | apply TRH7; [exact GC7| cbn [cells_size csize]; clear - PVR; lia]]|].
        intros ze11 ze12.
        set (vf := GzqS.gzeof_m g1).
        assert (EVF : GzqLeaf.gzeof_val pv (GzStateS.gz_mode g1) (GzStateS.gz_past g1) = vf).
        { unfold GzqLeaf.gzeof_val, vf, GzqS.gzeof_m. rewrite (proj2 (Z.eqb_neq pv 0)) by (clear - P0; lia). reflexivity. }
        assert (VFR : -2^31 <= vf < 2^31).
        { unfold vf, GzqS.gzeof_m. unfold GzStateS.gz_ranges, GzStateS.gz_s32 in GR5.
          destruct (GzStateS.gz_mode g1 =? GzStateS.GZ_READ); clear - GR5; lia. }
        rewrite EVF.
        rewrite (ret_pc_even S39_RET_EOF) by (unfold S39_RET_EOF; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
         
        eapply (s39_s6 _ (Z_to_bv 64 vf) m7 FR5 fc5).
        apply evt_done.
        assert (GV1 : GzqS.gz_valid g1 = true) by (unfold GzqS.gz_valid in *; rewrite GM1, MR; reflexivity).
        assert (ERRN : GzqS.gz_errnum g1 = GzStateS.gz_err g1) by (unfold GzqS.gz_errnum; rewrite GV1; reflexivity).
        rewrite ERRN.
        change (s"gz_read len=" ++ udecZ len ++ s" rc=" ++ sdecZ r1 ++ s" err=" ++ sdecZ (GzStateS.gz_err g1) ++ s" eof="
                ++ sdecZ vf ++ [10])
          with (read_lineS len r1 (GzStateS.gz_err g1) vf).
        pose proof (f_equal d_out_bytes ZX) as OBX. pose proof (f_equal d_pc ZX) as PCX. pose proof (f_equal d_fe ZX) as FEX.
        cbn in OBX, PCX, FEX.
        assert (OB6 : d_out_bytes d6 = d_out_bytes d)
          by (unfold d6; cbn [d_out_bytes sd_h]; rewrite OBX, E4OB, E3OB; unfold d2; destruct d; reflexivity).
        assert (PC6 : d_pc d6 <= d_fe d6) by (unfold d6; cbn [d_pc d_fe sd_h]; rewrite PCX, FEX; exact PC4).
         
        pose proof NL5 as (_ & _ & _ & _ & _ & HP5 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST5 & _).
        assert (MU57 : munch [(ac_sp F - 336 + 112, ac_sp F - 336 + 116)] m5 m7).
        { intros x Hx. rewrite (MU7 x).
          - apply MU6. exact Hx.
          - cbn [outside] in *. replace (ac_sp F - 336 + 112 + 4) with (ac_sp F - 336 + 116) by lia. exact Hx. }
        assert (WM57 : wmono psegsS m5 m7) by exact (wmono_trans psegsS m5 m6 m7 WM6 WM7).
        assert (ST7 : stk psegsS m7 (ac_lo F) (ac_sp F)).
        { apply (stk_store4_39 m5 m7 (ac_lo F) (ac_sp F) (ac_sp F - 336 + 112) (Z_to_bv 64 (GzStateS.gz_err g1)) ST5);
            [| exact WM57| exact CQ7| clear - AL ALO ARS; lia].
          replace (ac_sp F - 336 + 112 + 4) with (ac_sp F - 336 + 116) by lia. exact MU57. }
        assert (V7 : VAT psegsS m7 (ac_sp F + S_V_OFF) c4).
        { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V5| exact MU57| exact WM57|].
          cbn [disjoint_from]. unfold S_V_OFF. split; [lia| exact I]. }
        pose proof (HStoreKitS.vm_rel_sd_h37 _ _ _ _ _ _ REL5 HSR6) as REL6. change (sd_h d5 HS6) with d6 in REL6, WF6.
        assert (MC7 : MemInvSc librep hp F d6 st5 m7 c4).
        { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d6 d6 st5 m5 m7 _ c4 c4 AOK MC6 MU57 WM57); try reflexivity;
            try apply Z.le_refl.
          - unfold PA_fr_lib.wbelow. repeat constructor; cbn [fst snd]; unfold S_V_OFF; clear - AL ALO ARS ATR AB47; lia.
          - exact MI7.
          - exact ST7.
          - exact V7.
          - exact REL6.
          - exact WF6. }
        assert (FRM5 : frm0 fc5) by exact (proj1 XP5).
        assert (ND : S_VNOTE_DEPTH <= 65536) by (apply Z.leb_le; vm_compute; reflexivity).
        eapply implMD_bind.
        { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d6 st5 m7 c4 FMT_gz_readS
                    (read_lineS len r1 (GzStateS.gz_err g1) vf)
                    [PA_u len; PA_i r1; PA_i (GzStateS.gz_err g1); PA_i vf] S_FMT_GZ_READ [] []).
          - exact AOK.
          - exact MC7.
          - apply rw_cells_nilG; clear - AL ALO ARS ATR AB47; lia.
          - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
          - exact SPD16.
          - unfold S_DS_FRAME; lia.
          - clear - ND ARS AL ALO; lia.
          - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nilG;
            clear - AL ALO ARS ATR AB47; lia.
          - vm_compute; reflexivity.
          - cbn [Pf_iface.args_static Pf_iface.arg_static app].
            split; [split; [clear - LENR; lia| rewrite unsigned_lit by (clear - LENR; lia); apply Z.mod_small; clear - LENR; lia]|].
            split; [split; [exact R1R| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                            change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]|].
            split; [split; [exact ER1'| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                            change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]|].
            split; [split; [exact VFR| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                            change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]| exact I].
          - apply line_gz_readS; [clear - LENR; lia| exact R1R| exact ER1'| exact VFR].
          - vm_compute; reflexivity.
          - apply read_lineS_len.
          - apply read_lineS_bytes.
          - change (zlength (@nil word)) with 0. unfold S_V_OFF. lia.
          - rewrite OB6. clear - RM3. lia.
          - exact FRM5. }
        cbv beta. intros [] d8 st8 ms8 PO8.
        destruct PO8 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR8 & fc8 & m8 & -> & FRM8 & Ed8
                         & MC8 & FC8 & PR8 & MU8 & WM8).
        cbn [snd] in Ed8, MC8. subst d8.
        rewrite (ret_pc_even S39_RET_NOTE) by (unfold S39_RET_NOTE; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
        pose proof (read_lineS_len len r1 (GzStateS.gz_err g1) vf) as LL.
         
        assert (SV5 : rw_cells psegsS m5 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
        { apply (GzRepsCFrame.rw_cells_agree_pw m4 m5 _ _ SV4). intros a Ha. rewrite cells_size_map_C8G, LSV in Ha.
          apply MAG5; unfold S_DS_SAVES_OFF in Ha |- *; clear - Ha AL ALO ARS ATR AB47; lia. }
        assert (SV7 : rw_cells psegsS m7 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
        { eapply (rw_cells_transport psegsS); [exact SV5| exact MU57| exact WM57|].
          cbn [disjoint_from]. unfold S_DS_SAVES_OFF. split; [lia| exact I]. }
        assert (LOC7 : exists loc', rw_cells psegsS m7 (ac_sp F - 336) [CB 232 loc']).
        { pose proof (GzqRepCellsP.rw_cells_slice psegsS m5 _ _ 0 1 LS5) as P1. cbn in P1. rewrite Z.add_0_r in P1.
          pose proof (GzqRepCellsP.rw_cells_slice psegsS m5 _ _ 2 1 LS5) as P3. cbn in P3.
          assert (P1' : rw_cells psegsS m7 (ac_sp F - 336) [CB 112 l1]).
          { eapply (rw_cells_transport psegsS); [exact P1| exact MU57| exact WM57|]. cbn [disjoint_from]. split; [cbn; lia| exact I]. }
          assert (P3' : rw_cells psegsS m7 (ac_sp F - 336 + 116) [CB 116 l2]).
          { eapply (rw_cells_transport psegsS); [exact P3| exact MU57| exact WM57|]. cbn [disjoint_from]. split; [lia| exact I]. }
          assert (J : rw_cells psegsS m7 (ac_sp F - 336) [CB 112 l1; C4 (Z_to_bv 64 (GzStateS.gz_err g1)); CB 116 l2]).
          { apply (GzqLocalsP.rw_cells_app2 psegsS m7 _ [CB 112 l1] [C4 (Z_to_bv 64 (GzStateS.gz_err g1)); CB 116 l2]); [exact P1'|].
            replace (ac_sp F - 336 + Z.of_nat (cells_size [CB 112 l1])) with (ac_sp F - 336 + 112) by reflexivity.
            apply (GzqLocalsP.rw_cells_app2 psegsS m7 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g1))] [CB 116 l2]); [exact CQ7|].
            replace (ac_sp F - 336 + 112 + Z.of_nat (cells_size [C4 (Z_to_bv 64 (GzStateS.gz_err g1))])) with (ac_sp F - 336 + 116)
              by (cbn; lia).
            exact P3'. }
          exact (GzqLocalsP.locals_merge112 psegsS m7 _ _ _ _ J). }
        destruct LOC7 as (loc7 & LOC7).
        assert (SV8 : rw_cells psegsS m8 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
        { eapply (rw_cells_presSG F (winVS F)); [exact SV7| exact PR8| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
          intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *. clear - Hq X; lia. }
        assert (LOC8 : rw_cells psegsS m8 (ac_sp F - 336) [CB 232 loc7]).
        { eapply (rw_cells_presSG F (winVS F)); [exact LOC7| exact PR8| unfold S_DS_FRAME; lia|].
          intros q Hq X. cbn in Hq. unfold winVS, S_V_OFF in *. clear - Hq X; lia. }
         
        assert (PR57 : presS F (winArmS F) m5 m7).
        { apply (presS_of_munch_out39 F _ _ m5 m7 MU57 WM57). intros a Ha HC.
          unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
          - cbn [outside]. split; [| exact I]. intros X. apply H2. right. unfold winDS, S_DS_SAVES_OFF, S_DS_FRAME. lia.
          - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
            cbn [outside]. split; [clear - R1 R4 R5 Hr AL ALO ARS; lia| exact I].
          - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1. split; [clear - H1 AL ALO ARS ATR AB47; lia| exact I]. }
        assert (PRA8 : presS F (winArmS F) m m8).
        { eapply PA_fr_lib.presS_trans; [exact PRA4|]. eapply PA_fr_lib.presS_trans; [exact PRA5|].
          eapply PA_fr_lib.presS_trans; [exact PR57|]. eapply presS_monoG; [exact PR8| intros q X; left; exact X]. }
         
        assert (MF6 : mf 9 d d6).
        { change 9 with (0 + 9). eapply mf_trans; [exact MF4| | lia| lia].
          apply mf_zexit_h39; [exact ZX| rewrite TKE; clear - NTB; lia| lia| exact PC4]. }
        assert (MF8 : mf (9 + 1) d (PA_model.vnote_d true (read_lineS len r1 (GzStateS.gz_err g1) vf) d6)).
        { eapply mf_trans; [exact MF6| apply PA_model.vnote_d_mf; [lia| exact PC6]| lia| lia]. }
         
        exact (arm39_rd_tail2 F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM GRM EXK A16 ALO ARS ATR AB47 INB PKC AL RM1 RM2 RM3 FS39 SPD16 slot e y13 y14 y15 y16 m2 MC2 A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 PCB DH2 PC2 MF2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 BRK2 LR2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 WFC2 PRE2 PPOS2 PTOP2 b0 d3 EBD BB REL3 WF3 K23 PS3 PB2 z11 z12 z13 z14 m3 MU3 WM3 MI3 V3 PB3 PW PLE UB len B0E E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE MC3 MF23 MF3 PC3 SV2 LOC2 SV3 LOC3 PRA3 LA3 LBL3 V3' REL3' WF3' CH3 SCR3 HP3 BRK3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3 WFC3 PRE3 P3E FOK kf d4 EFL KFV REL4 WF4 K34 MF34 z1 w11 w12 w13 w14 m4 MU4 WM4 MI4 V4 PB4 E4P E4C E4F E4H E4T E4A E4B E4S E4N E4OB E4OW E4DG E4TE MC4 MF4 PC4 SV4 LOC4 PRA4 PNZ LA4 LBL4 NL4 LR4 V4n REL4n WF4n CH4 SCR4 HP4 BRK4 AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 MEMI4 ST4 WHL4 KE KG DH4 DT4 EN EIN KGZ g HPG HPG4 GHI LENR HREP HHI HIH PBK4 LBR4 DI2 DI3 DI4 ND4 NB4 GIH GND SW4 LOC4X RAE WA4 AN4 ENT j RUN gs1 es1 r1 bytes1 g1 RR1 LG1 SC1 CF1 EV1 TK1 NT1 RQ1 PK1 SW1 REL1 MR RH RWQ RUI RWB RCP0 BND RDF4 RDW MSGOK RB SCB LENM RMT d5 st5 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 FR5 fc5 m5 LBL5 GPOST LK5 GIH5 GBK5 GREP5 GRH5 GWQ5 GUI5 GCP5 BB5 MK5 junk5 WIN5 ZX TK SO EE5 RF RL1 RL2 RL3 GBOK RB4 IB4 RL4 R1R NTB TKE TKR XIN NL5 PRA5 MAG5 FC5 ND5 IDS5 Fr nb INC DB DH5 PERM5 ND5' NBF DP5 XP5 NDB5 IDB5 MI5 STK5 RAUX5 RH5 LBR5 RP5 SYS5 ERR5 SCH5 KL5 NB5 NL ELBL LRNL SELF4 M2 M3 GM1 HINV6 DT5 DA5 DHX ZT6 LR6 V5 REL5 WF5 WHL5 WH5 EIN5 HSR5 HSR6 WF6 GR6 NL6 MC6 GC1 GC2 GC4 GC5' GC6 GC7 GR5 ma GE1 GE2 GE3 GE4 GE5 GE6 GE7 GE8 LOC5 l1 w l2 LS5 EC5 m6 CQ6 MU6 WM6 MI6 PVR TRH6 VALID1 m7 y11'' y12'' y13'' STO CQ7 MU7 WM7 MI7 ER1' TRH7 ze11 ze12 EVF VFR GV1 ERRN OBX PCX FEX OB6 PC6 HP5 ST5 MU57 WM57 ST7 V7 REL6 MC7 FRM5 ND st8 o0 o1 o2 q0 q1 q2 q3 q4 q5 q6 q7 o3 o4 o5 o6 FR8 fc8 m8 FRM8 MC8 FC8 PR8 MU8 WM8 LL SV5 SV7 loc7 LOC7 SV8 LOC8 PR57 PRA8 MF6 MF8).
  Qed.

   
  Lemma arm39_rd_head :
    forall (F : actxS)
      (d : dstate bptr zt zobj)
      (st : PState)
      (ra : bv 64)
      (t0 : bv 64)
      (t1 : bv 64)
      (t2 : bv 64)
      (a0 : bv 64)
      (a1 : bv 64)
      (a2 : bv 64)
      (a3 : bv 64)
      (a4 : bv 64)
      (a5 : bv 64)
      (a6 : bv 64)
      (a7 : bv 64)
      (s2 : bv 64)
      (s3 : bv 64)
      (s4 : bv 64)
      (s5 : bv 64)
      (s6 : bv 64)
      (s7 : bv 64)
      (s8 : bv 64)
      (s9 : bv 64)
      (s10 : bv 64)
      (s11 : bv 64)
      (t3 : bv 64)
      (t4 : bv 64)
      (t5 : bv 64)
      (t6 : bv 64)
      (sv : list (bv 64))
      (loc : list (bv 8))
      (FR : bvmap 5 (bv 64))
      (fc : bv 32)
      (m : forall _ : bv 64, option (bv 8))
      (AOK : @sactx_ok rc F)
      (c : vmc)
      (MC : @MemInvSc rc librep hp F d st m c)
      (DI : dinv d)
      (ROOM : arm_room d)
      (NB0 : @eq Z (@d_nbits bptr zt zobj d) 0)
      (LSV : @eq nat (@Datatypes.length (bv 64) sv) 13%nat)
      (SV : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv))
      (LOC : rw_cells psegsS m (Z.sub (ac_sp F) 336) (@cons cell (CB 232 loc) (@nil cell)))
      (FRM : frm0 fc)
      (GRM : gz_roomS d)
      (EXK : ExitKitP.exit_kitP m)
      (A16 : @eq Z (Z.modulo (ac_sp F) 16) 0)
      (ALO : Z.le (@ATOP rc) (ac_lo F))
      (ARS : Z.le (Z.add (ac_lo F) 65536) (Z.sub (ac_sp F) 336))
      (ATR : Z.le (Z.add (ac_sp F) 1232) (ac_ab F))
      (AB47 : Z.le (ac_ab F) (Z.pow 2 47))
      (INB : @In block (ac_buf F) (ac_lb F))
      (PKC : @eq Z (pk_cfg (ac_k F)) (ac_cfg F))
      (AL : Z.le 140735332483072 (@ATOP rc))
      (RM1 : Z.le (@d_pc bptr zt zobj d) (@d_fe bptr zt zobj d))
      (RM2 : Z.lt (Z.add (@d_alloc_n bptr zt zobj d) 64) (Z.pow 2 31))
      (RM3 : Z.lt (Z.add (@d_out_bytes bptr zt zobj d) (Z.mul 239 64)) (Z.pow 2 62))
      (FS39 : Z.le (SysState.sysm_file_size (zt_sys (@d_t bptr zt zobj d))) SysState.FILE_MAX)
      (SAO39 : SysAbsentOk.sys_absent_ok (zt_sys (@d_t bptr zt zobj d)))
      (SPD16 : @eq Z (Z.modulo (Z.sub (ac_sp F) 336) 16) 0)
      (slot : N)
      (e : handle zobj)
      (y13 : bv 64)
      (y14 : bv 64)
      (y15 : bv 64)
      (y16 : bv 64)
      (m2 : forall _ : bv 64, option (bv 8)),
    let d2 : dstate bptr zt zobj := @sd_pc bptr zt zobj d (hget0_siteS.hget0_pcS d) in
    let c2 : vmc := set_pc c (hget0_siteS.hget0_pcS d) in
    forall (MC2 : @MemInvSc rc librep hp F d2 st m2 c2),
    let pv : Z := hget0_siteS.hget0_a0S c (@Some (prod N (handle zobj)) (@pair N (handle zobj) slot e)) in
    forall (A0R : and (Z.le 0 pv) (Z.lt pv (Z.pow 2 64)))
      (SL : N.lt slot 16)
      (EE : @eq (handle zobj) e (@nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj)))
      (HK : @eq Z (@h_kind zobj e) K_GZ)
      (HPN : not (@eq (option zobj) (@h_p zobj e) (@None zobj)))
      (HPA : hp (@h_p zobj e) pv)
      (P0 : Z.lt 0 pv)
      (MU2 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@nil (prod Z Z))) m m2)
      (WM2 : wmono psegsS m m2)
      (PR2 : presS F (winVS F) m m2)
      (PCB : and (Z.le (@d_pc bptr zt zobj d) (hget0_siteS.hget0_pcS d)) (Z.le (hget0_siteS.hget0_pcS d) (@d_fe bptr zt zobj d)))
      (DH2 : @eq (list (handle zobj)) (@d_h bptr zt zobj d2) (@d_h bptr zt zobj d))
      (PC2 : Z.le (@d_pc bptr zt zobj d2) (@d_fe bptr zt zobj d2))
      (MF2 : mf 0 d d2)
      (LA2 : list block)
      (LBL2 : list block)
      (V2 : VAT psegsS m2 (Z.add (ac_sp F) S_V_OFF) c2)
      (REL2 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d2 c2)
      (WF2 : @vm_wf zt zobj d2)
      (CH2 : arena_chain psegsS m2 (mv_arena c2) (@d_arena bptr zt zobj d2) LA2)
      (SCR2 : scratch_ok m2 d2 LA2)
      (HP2 : @RHEAP rc st (@app block (ac_lb F) (@app block LA2 LBL2)) m2)
      (BRK2 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried))
      (LR2 : librep m2 d2 (pws c2) LA2 LBL2)
      (AEF2 : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m2 d2)
      (SO2 : stdout_file m2 (ps_so st)),
    let P : list (bv 8) := to_bytes (@d_prog bptr zt zobj d2) in
    forall (PAY2 : bytes_at psegsS m2 (ac_pay F) P)
      (CFG2 : bytes_at psegsS m2 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d2)))
      (IB12 : Z.le (blk_addr (ac_buf F)) (ac_cfg F))
      (IB22 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d2))) (ac_pay F))
      (IB32 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d2))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F))))
      (ERR2 : rw_cells psegsS m2 RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d2)))) (@nil cell)))
      (UP2 : stdout_ptr_cells m2)
      (UR2 : prelro_cells0 m2)
      (SYS2 : TrampSysStmtS.sys_cells m2 (zt_sys (@d_t bptr zt zobj d2)))
      (SB2 : sbufs_cellsS m2)
      (MEMI2 : mem_inv psegsS m2)
      (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F))
      (WFC2 : vmc_wf c2)
      (PRE2 : P_aflag.u8_pre (Z.add (ac_sp F) S_V_OFF) c2 P)
      (PPOS2 : Z.lt 0 (ac_pay F))
      (PTOP2 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d2))) (@ATOP rc))
      (b0 : N)
      (d3 : dstate bptr zt zobj)
      (EBD : @eq (prod N (dstate bptr zt zobj)) (A26D.boundedD SC_IO d2) (@pair N (dstate bptr zt zobj) b0 d3))
      (BB : @eq Z (Z.of_N b0) (PA_stageS.bounded_val c2 P (Z.of_N SC_IO)))
      (REL3 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d3 (set_pc c2 (TakeModelS.u16_pc c2 P)))
      (WF3 : @vm_wf zt zobj d3)
      (K23 : PA_model.dkeep d2 d3)
      (PS3 : PA_model.prstep d2 d3)
      (PB2 : u8ro psegsS m2 (mv_prog c2) P)
      (z11 : bv 64)
      (z12 : bv 64)
      (z13 : bv 64)
      (z14 : bv 64)
      (m3 : forall _ : bv 64, option (bv 8))
      (MU3 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@nil (prod Z Z))) m2 m3)
      (WM3 : wmono psegsS m2 m3)
      (MI3 : mem_inv psegsS m3),
    let c3 : vmc := set_pc c2 (@snd Z Z (P_u16_u64.u16_fun (mv_frame_end c2) P (mv_pc c2))) in
    forall (V3 : VAT psegsS m3 (Z.add (ac_sp F) S_V_OFF) c3)
      (PB3 : u8ro psegsS m3 (mv_prog c2) P)
      (PW : vmc_wf c2)
      (PLE : Z.le (mv_pc c2) (mv_frame_end c2)),
    let u : Z := @fst Z Z (P_u16_u64.u16_fun (mv_frame_end c2) P (mv_pc c2)) in
    forall (UB : and (Z.le 0 u) (Z.lt u 65536))
      (len : Z)
      (B0E : @eq Z (Z.of_N b0) len)
      (E3P : @eq (list Z) (@d_prog bptr zt zobj d3) (@d_prog bptr zt zobj d2))
      (E3C : @eq (list Z) (@d_cfg bptr zt zobj d3) (@d_cfg bptr zt zobj d2))
      (E3F : @eq Z (@d_fe bptr zt zobj d3) (@d_fe bptr zt zobj d2))
      (E3H : @eq (list (handle zobj)) (@d_h bptr zt zobj d3) (@d_h bptr zt zobj d2))
      (E3T : @eq zt (@d_t bptr zt zobj d3) (@d_t bptr zt zobj d2))
      (E3A : @eq (list (prod bptr Z)) (@d_arena bptr zt zobj d3) (@d_arena bptr zt zobj d2))
      (E3B : @eq (list (prod N (prod bptr Z))) (@d_blocks bptr zt zobj d3) (@d_blocks bptr zt zobj d2))
      (E3S : @eq Z (@d_sched32 bptr zt zobj d3) (@d_sched32 bptr zt zobj d2))
      (E3N : @eq Z (@d_alloc_n bptr zt zobj d3) (@d_alloc_n bptr zt zobj d2))
      (E3OB : @eq Z (@d_out_bytes bptr zt zobj d3) (@d_out_bytes bptr zt zobj d2))
      (E3OW : @eq Z (@d_out_written bptr zt zobj d3) (@d_out_written bptr zt zobj d2))
      (E3DG : @eq Z (@d_digest bptr zt zobj d3) (@d_digest bptr zt zobj d2))
      (E3TE : @eq bool (@d_terse bptr zt zobj d3) (@d_terse bptr zt zobj d2))
      (MC3 : @MemInvSc rc librep hp F d3 st m3 c3)
      (MF23 : mf 0 d2 d3)
      (MF3 : mf 0 d d3)
      (PC3 : Z.le (@d_pc bptr zt zobj d3) (@d_fe bptr zt zobj d3))
      (SV2 : rw_cells psegsS m2 (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv))
      (LOC2 : rw_cells psegsS m2 (Z.sub (ac_sp F) 336) (@cons cell (CB 232 loc) (@nil cell)))
      (SV3 : rw_cells psegsS m3 (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv))
      (LOC3 : rw_cells psegsS m3 (Z.sub (ac_sp F) 336) (@cons cell (CB 232 loc) (@nil cell)))
      (PRA3 : presS F (winArmS F) m m3)
      (LA3 : list block)
      (LBL3 : list block)
      (V3' : VAT psegsS m3 (Z.add (ac_sp F) S_V_OFF) c3)
      (REL3' : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF3' : @vm_wf zt zobj d3)
      (CH3 : arena_chain psegsS m3 (mv_arena c3) (@d_arena bptr zt zobj d3) LA3)
      (SCR3 : scratch_ok m3 d3 LA3)
      (HP3 : @RHEAP rc st (@app block (ac_lb F) (@app block LA3 LBL3)) m3)
      (BRK3 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried))
      (LR3 : librep m3 d3 (pws c3) LA3 LBL3)
      (AEF3 : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m3 d3)
      (SO3 : stdout_file m3 (ps_so st))
      (PAY3 : bytes_at psegsS m3 (ac_pay F) (to_bytes (@d_prog bptr zt zobj d3)))
      (CFG3 : bytes_at psegsS m3 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d3)))
      (IB13 : Z.le (blk_addr (ac_buf F)) (ac_cfg F))
      (IB23 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d3))) (ac_pay F))
      (IB33 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d3))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F))))
      (ERR3 : rw_cells psegsS m3 RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d3)))) (@nil cell)))
      (UP3 : stdout_ptr_cells m3)
      (UR3 : prelro_cells0 m3)
      (SYS3 : TrampSysStmtS.sys_cells m3 (zt_sys (@d_t bptr zt zobj d3)))
      (SB3 : sbufs_cellsS m3)
      (MEMI3 : mem_inv psegsS m3)
      (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F))
      (WFC3 : vmc_wf c3)
      (PRE3 : P_aflag.u8_pre (Z.add (ac_sp F) S_V_OFF) c3 P)
      (P3E : @eq (list (bv 8)) (to_bytes (@d_prog bptr zt zobj d3)) P)
      (FOK : P_aflag.flag_ok c3)
      (kf : bool)
      (d4 : dstate bptr zt zobj)
      (EFL : @eq (prod bool (dstate bptr zt zobj)) (PA_model.flagD d3) (@pair bool (dstate bptr zt zobj) kf d4))
      (KFV : @eq Z (Z.b2z kf) (P_aflag.flag_val c3 P)),
    let c4 : vmc := P_aflag.flag_vmc c3 P in
    forall (REL4 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d4 c4)
      (WF4 : @vm_wf zt zobj d4)
      (K34 : PA_model.dkeep d3 d4)
      (MF34 : mf 0 d3 d4)
      (z1 : bv 64)
      (w11 : bv 64)
      (w12 : bv 64)
      (w13 : bv 64)
      (w14 : bv 64)
      (m4 : forall _ : bv 64, option (bv 8))
      (MU4 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 576) (Z.add (Z.add (ac_sp F) S_V_OFF) 584)) (@nil (prod Z Z)))) m3 m4)
      (WM4 : wmono psegsS m3 m4)
      (MI4 : mem_inv psegsS m4)
      (V4 : VAT psegsS m4 (Z.add (ac_sp F) S_V_OFF) c4)
      (PB4 : u8ro psegsS m4 (mv_prog c3) P)
      (E4P : @eq (list Z) (@d_prog bptr zt zobj d4) (@d_prog bptr zt zobj d3))
      (E4C : @eq (list Z) (@d_cfg bptr zt zobj d4) (@d_cfg bptr zt zobj d3))
      (E4F : @eq Z (@d_fe bptr zt zobj d4) (@d_fe bptr zt zobj d3))
      (E4H : @eq (list (handle zobj)) (@d_h bptr zt zobj d4) (@d_h bptr zt zobj d3))
      (E4T : @eq zt (@d_t bptr zt zobj d4) (@d_t bptr zt zobj d3))
      (E4A : @eq (list (prod bptr Z)) (@d_arena bptr zt zobj d4) (@d_arena bptr zt zobj d3))
      (E4B : @eq (list (prod N (prod bptr Z))) (@d_blocks bptr zt zobj d4) (@d_blocks bptr zt zobj d3))
      (E4S : @eq Z (@d_sched32 bptr zt zobj d4) (@d_sched32 bptr zt zobj d3))
      (E4N : @eq Z (@d_alloc_n bptr zt zobj d4) (@d_alloc_n bptr zt zobj d3))
      (E4OB : @eq Z (@d_out_bytes bptr zt zobj d4) (@d_out_bytes bptr zt zobj d3))
      (E4OW : @eq Z (@d_out_written bptr zt zobj d4) (@d_out_written bptr zt zobj d3))
      (E4DG : @eq Z (@d_digest bptr zt zobj d4) (@d_digest bptr zt zobj d3))
      (E4TE : @eq bool (@d_terse bptr zt zobj d4) (@d_terse bptr zt zobj d3))
      (MC4 : @MemInvSc rc librep hp F d4 st m4 c4)
      (MF4 : mf 0 d d4)
      (PC4 : Z.le (@d_pc bptr zt zobj d4) (@d_fe bptr zt zobj d4))
      (SV4 : rw_cells psegsS m4 (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv))
      (LOC4 : rw_cells psegsS m4 (Z.sub (ac_sp F) 336) (@cons cell (CB 232 loc) (@nil cell)))
      (PRA4 : presS F (winArmS F) m m4)
      (PNZ : not (@eq Z pv 0))
      (LA4 : list block)
      (LBL4 : list block)
      (NL4 : @MemInvScNL rc hp F d4 st m4 c4 LA4 LBL4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d4))))
      (LR4 : librep m4 d4 (pws c4) LA4 LBL4)
      (V4n : VAT psegsS m4 (Z.add (ac_sp F) S_V_OFF) c4)
      (REL4n : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d4 c4)
      (WF4n : @vm_wf zt zobj d4)
      (CH4 : arena_chain psegsS m4 (mv_arena c4) (@d_arena bptr zt zobj d4) LA4)
      (SCR4 : scratch_ok m4 d4 LA4)
      (HP4 : @RHEAP rc st (@app block (ac_lb F) (@app block LA4 LBL4)) m4)
      (BRK4 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried))
      (AEF4 : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m4 d4)
      (SO4 : stdout_file m4 (ps_so st))
      (PAY4 : bytes_at psegsS m4 (ac_pay F) (to_bytes (@d_prog bptr zt zobj d4)))
      (CFG4 : bytes_at psegsS m4 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d4)))
      (IB14 : Z.le (blk_addr (ac_buf F)) (ac_cfg F))
      (IB24 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d4))) (ac_pay F))
      (IB34 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d4))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F))))
      (ERR4 : rw_cells psegsS m4 RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d4)))) (@nil cell)))
      (UP4 : stdout_ptr_cells m4)
      (UR4 : prelro_cells0 m4)
      (SYS4 : TrampSysStmtS.sys_cells m4 (zt_sys (@d_t bptr zt zobj d4)))
      (SB4 : sbufs_cellsS m4)
      (MEMI4 : mem_inv psegsS m4)
      (ST4 : stk psegsS m4 (ac_lo F) (ac_sp F))
      (WHL4 : @eq nat (@Datatypes.length (handle zobj) (@d_h bptr zt zobj d4)) 16%nat)
      (KE : forall (e : handle zobj) (_ : @In (handle zobj) e (@d_h bptr zt zobj d4)), and (iff (@eq Z (@h_kind zobj e) K_DEF) (@ex zstrm (fun z : zstrm => @ex deflate_state (fun ds : deflate_state => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_def z ds)))))) (and (iff (@eq Z (@h_kind zobj e) K_INF) (@ex zstrm (fun z : zstrm => @ex inflate_state (fun st : inflate_state => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_inf z st)))))) (and (forall _ : @eq Z (@h_kind zobj e) 0, @eq (option zobj) (@h_p zobj e) (@None zobj)) (and (@ex Z (fun pv : Z => and (hp (@h_p zobj e) pv) (and (Z.le 0 pv) (Z.lt pv (Z.pow 2 64))))) (and (iff (@eq Z (@h_kind zobj e) K_RAW) (@ex (list Z) (fun bs : list Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_raw bs))))) (and (iff (@eq Z (@h_kind zobj e) K_ZBUF) (@ex (list Z) (fun bs : list Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_zbuf bs))))) (and (iff (@eq Z (@h_kind zobj e) K_GZ) (@ex GzStateS.gzst (fun g : GzStateS.gzst => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g))))) (iff (@eq Z (@h_kind zobj e) K_FD) (@ex Z (fun fd : Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_fd fd))))))))))))
      (KG : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i 16) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d4) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) (@nthN Z i (pws c4) 0) g)
      (DH4 : @eq (list (handle zobj)) (@d_h bptr zt zobj d4) (@d_h bptr zt zobj d))
      (DT4 : @eq zt (@d_t bptr zt zobj d4) (@d_t bptr zt zobj d))
      (EN : @eq (handle zobj) (@nthN (handle zobj) slot (@d_h bptr zt zobj d4) (@h_empty zobj)) e)
      (EIN : @In (handle zobj) e (@d_h bptr zt zobj d4))
      (KGZ : iff (@eq Z (@h_kind zobj e) K_GZ) (@ex GzStateS.gzst (fun g : GzStateS.gzst => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g)))))
      (g : GzStateS.gzst)
      (HPG : @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g)))
      (HPG4 : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) slot (@d_h bptr zt zobj d4) (@h_empty zobj))) (@Some zobj (ZO_gz g)))
      (GHI : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g)
      (LENR : and (Z.le 0 len) (Z.le len 32768))
      (HREP : GzStateP.gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g)
      (HHI : forall _ : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_READ, GzRepsC.gz_rhinvC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g)
      (HIH : forall _ : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_WRITE, and (@eq Z (GzStateS.gz_have g) 0) (GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g))
      (PBK4 : @Permutation N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d4)) (Spec.DslSpec.LibInvD.slots_blks (@d_h bptr zt zobj d4)))
      (LBR4 : LibBlkMap.lbl_rel (@d_blocks bptr zt zobj d4) LBL4)
      (DI2 : dinv d2)
      (DI3 : dinv d3)
      (DI4 : dinv d4)
      (ND4 : @List.NoDup N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d4)))
      (NB4 : @List.NoDup bptr (@map block bptr blk_id LBL4))
      (GIH : GzStateP.gz_in_heap (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) g (@app block (@app block (ac_lb F) LA4) LBL4))
      (GND : @List.NoDup N (GzStateS.gz_blks g))
      (SW4 : SysState.sys_wf (zt_sys (@d_t bptr zt zobj d4)))
      (LOC4X : GzLocaleP.LOCALE_OK psegsS m4 (Z_to_bv 64 RATP))
      (RAE : @eq Z (Z.modulo (@bv_unsigned 64 (Z_to_bv 64 S39_RET_READ)) 2) 0)
      (WA4 : and (Z.le 0 (@d_alloc_n bptr zt zobj d4)) (Z.lt (@d_alloc_n bptr zt zobj d4) (Z.pow 2 31)))
      (AN4 : @eq Z (@d_alloc_n bptr zt zobj d4) (@d_alloc_n bptr zt zobj d))
      (ENT : GzRdDinvS.rd_entry g)
      (j : Z)
      (RUN : @GzRunFacts.gz_runL (prod (prod Z (list Z)) GzStateS.gzst) GzRdRun39.GZREAD_RUN_TICKS j ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (fun G : Type => @GzReadFuel.rd_look StrError.strerror_m G) (fun G : Type => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G) ZHooksS.zgS hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g) (GzStateS.gz_blks g) (fun (r : prod (prod Z (list Z)) GzStateS.gzst) (kept : list N) => and (@Permutation N (GzStateS.gz_blks (@snd (prod Z (list Z)) GzStateS.gzst r)) kept) (forall _ : @List.NoDup N kept, GzCloseRunS.gzclose_ok (@snd (prod Z (list Z)) GzStateS.gzst r))))
      (ga1 : prod (prod Z (list Z)) GzStateS.gzst)
      (gs1 : ZHooksS.zgS)
      (es1 : list ZHooksD.zev)
      (RR1 : @eq (Prog.M (prod (prod (prod Z (list Z)) GzStateS.gzst) ZHooksS.zgS)) (@GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (fun G : Type => @GzReadFuel.rd_look StrError.strerror_m G) (fun G : Type => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G) ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g (@ZHooksS.gs0 bptr d4)) (@Prog.MRet (prod (prod (prod Z (list Z)) GzStateS.gzst) ZHooksS.zgS) (@pair (prod (prod Z (list Z)) GzStateS.gzst) ZHooksS.zgS ga1 gs1)))
      (LG1 : @eq (list ZHooksD.zev) (ZHooksS.gs_log gs1) (@app ZHooksD.zev (@rev ZHooksD.zev es1) (ZHooksS.gs_log (@ZHooksS.gs0 bptr d4))))
      (SC1 : @eq Z (ZHooksS.gs_sched32 gs1) (ZHooksS.gs_sched32 (@ZHooksS.gs0 bptr d4)))
      (CF1 : @eq (list Z) (ZHooksS.gs_cfg gs1) (ZHooksS.gs_cfg (@ZHooksS.gs0 bptr d4)))
      (EV1 : GzRunS.gz_events_ok (ZHooksS.gs_tick (@ZHooksS.gs0 bptr d4)) (GzStateS.gz_blks g) (@nil N) es1)
      (TK1 : @eq Z (ZHooksS.gs_tick gs1) (GzRunFacts.gz_tick_end (ZHooksS.gs_tick (@ZHooksS.gs0 bptr d4)) es1))
      (NT1 : Z.le (Z.of_nat (GzRunS.gz_ntick es1)) GzRdRun39.GZREAD_RUN_TICKS)
      (RQ1 : @Forall ZHooksD.zev OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es1)
      (PK1 : Z.le (GzRunS.gz_peak 0 es1) j)
      (SW1 : SysState.sys_wf (ZHooksS.gs_sys gs1))
      (REL1 : and (@Permutation N (GzStateS.gz_blks (@snd (prod Z (list Z)) GzStateS.gzst ga1)) (GzRunS.gz_kept (GzStateS.gz_blks g) es1)) (forall _ : @List.NoDup N (GzRunS.gz_kept (GzStateS.gz_blks g) es1), GzCloseRunS.gzclose_ok (@snd (prod Z (list Z)) GzStateS.gzst ga1)))
      (MR : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_READ),
    @implM PState psegsS (prod Z (dstate bptr zt zobj)) (@bindD PState bptr zt zobj (prod (prod Z (list Z)) GzStateS.gzst) Z (@ZHooksS.zliftS PState bptr raw_malloc raw_free (prod (prod Z (list Z)) GzStateS.gzst) ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) ZHooksS.zgS hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g)) (fun '(@pair _ _ (@pair _ _ r bytes) g') => @bindD PState bptr zt zobj unit Z (@ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g') (@h_n zobj e)) (fun _ : unit => @bindD PState bptr zt zobj unit Z (@znote PState bptr ps_so set_so_ps (@app Z (s "gz_read len=") (@app Z (udecZ len) (@app Z (s " rc=") (@app Z (sdecZ r) (@app Z (s " err=") (@app Z (sdecZ (GzqS.gz_errnum g')) (@app Z (s " eof=") (@app Z (sdecZ (GzqS.gzeof_m g')) (@cons Z 10 (@nil Z))))))))))) (fun _ : unit => @bindD PState bptr zt zobj unit Z (if Z.ltb 0 r then @bindD PState bptr zt zobj unit unit (@zreport PState bptr ps_so set_so_ps (s "  data") 0 bytes) (fun _ : unit => if kf then @ZArmsD.keepD PState bptr raw_malloc raw_free K_RAW bytes else @ret PState bptr zt zobj unit tt) else @ret PState bptr zt zobj unit tt) (fun _ : unit => @ret PState bptr zt zobj Z (if Z.ltb r 0 then DSL_LIBERR else DSL_OK))))) d4) st (@arm_postS rc librep hp F 39 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) (MS (mkR (Z_to_bv 64 S39_RET_READ) (Z_to_bv 64 (Z.sub (ac_sp F) 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (Z.add (ac_sp F) S_V_OFF)) (Z_to_bv 64 2) (Z_to_bv 64 pv) (Z_to_bv 64 S_SC_IO39) (Z_to_bv 64 len) w13 w14 y15 y16 a7 (Z_to_bv 64 (P_aflag.flag_val c3 P)) (Z_to_bv 64 pv) (Z_to_bv 64 len) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 S_GQ_READ) fc (@None (bv 64)) m4 (seg_rom psegsS)).
  Proof.
    intros F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM GRM EXK A16 ALO ARS ATR AB47 INB PKC AL RM1 RM2 RM3 FS39 SAO39 SPD16 slot e y13 y14 y15 y16 m2 d2 c2 MC2 pv A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 PCB DH2 PC2 MF2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 BRK2 LR2 AEF2 SO2 P PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 WFC2 PRE2 PPOS2 PTOP2 b0 d3 EBD BB REL3 WF3 K23 PS3 PB2 z11 z12 z13 z14 m3 MU3 WM3 MI3 c3 V3 PB3 PW PLE u UB len B0E E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE MC3 MF23 MF3 PC3 SV2 LOC2 SV3 LOC3 PRA3 LA3 LBL3 V3' REL3' WF3' CH3 SCR3 HP3 BRK3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3 WFC3 PRE3 P3E FOK kf d4 EFL KFV c4 REL4 WF4 K34 MF34 z1 w11 w12 w13 w14 m4 MU4 WM4 MI4 V4 PB4 E4P E4C E4F E4H E4T E4A E4B E4S E4N E4OB E4OW E4DG E4TE MC4 MF4 PC4 SV4 LOC4 PRA4 PNZ LA4 LBL4 NL4 LR4 V4n REL4n WF4n CH4 SCR4 HP4 BRK4 AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 MEMI4 ST4 WHL4 KE KG DH4 DT4 EN EIN KGZ g HPG HPG4 GHI LENR HREP HHI HIH PBK4 LBR4 DI2 DI3 DI4 ND4 NB4 GIH GND SW4 LOC4X RAE WA4 AN4 ENT j RUN ga1 gs1 es1 RR1 LG1 SC1 CF1 EV1 TK1 NT1 RQ1 PK1 SW1 REL1 MR.
        destruct (HHI MR) as (RH & RWQ & RUI & RWB & RCP0x).    
         
        assert (RCP0 : GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
          by (lazymatch type of RCP0x with _ /\ _ => exact (proj1 RCP0x) | _ => exact RCP0x end).
        clear RCP0x.
        

        assert (BND : GzBoundS.gz_bndU g).
        { assert (STP : 0 <= d_steps d - 1 <= GzBoundS.GZ_STEPS_MAX).
          { pose proof (di_wf _ DI) as WFd. pose proof (vw_steps _ WFd) as STV1. pose proof (vw_budget _ WFd) as STV2.
            pose proof (vw_step_max _ WFd) as STV3. pose proof GRM as (STV0 & _).
            unfold GzBoundS.GZ_STEPS_MAX. clear - STV0 STV1 STV2 STV3. lia. }
          pose proof GRM as (_ & GSR).
          assert (HPGd : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite <- DH4; exact HPG4).
          exact (GzBoundS_proof.gz_runU_bnd _ g STP (GSR slot g SL HPGd)). }
         
        assert (RDF4 : SysState.desc_of (zt_sys (d_t d4)) (GzStateS.gz_fd g) <> None ->
                       SysState.s_size (zt_sys (d_t d4)) <= GzReadM.GZ_RD_FILE_MAX).
        { intros D. rewrite DT4 in D |- *.    
          exact (GzArmRdF2.rd_f2_of_guard _ (GzStateS.gz_fd g) FS39 SAO39 D). }
        assert (RDW : GzReadRun.gz_rdW g) by exact (conj RWB (conj RWQ RUI)).
        assert (MSGOK : GzReadRun.gz_msgok g).
        { intros EM. destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            _ & _ & _ & _ & _ & _ & _ & (_ & _ & MOK & _) & _).
          unfold GzStateP.msg_ok in MOK. destruct (GzStateS.gz_msg g) as [|b s]; [reflexivity|].
          destruct MOK as (NE & _). contradiction (NE EM). }
        assert (RB : GzReadFuel.rd_bounded g (ZHooksS.gs0 d4)).
        { pose proof (GzReadM.gz_rhinv_want g RH) as (W1 & W2).
          split; [exact RH|]. split; [unfold GzReadM.GZ_RD_BUF_MAX; lia|]. split; [unfold GzReadM.GZ_RD_BUF_MAX; lia|].
          cbn [ZHooksS.gs_sys ZHooksS.gs0]. rewrite DT4. unfold GzReadM.GZ_RD_FILE_MAX. unfold SysState.FILE_MAX in FS39. lia. }
        assert (SCB : 0 < S_SC_IO39 /\ AddrPS.img_lo <= S_SC_IO39 /\ S_SC_IO39 + 32769 <= AddrPS.img_hi) by (unfold S_SC_IO39; lia).
         
        assert (A1E : bv_unsigned (Z_to_bv 64 S_SC_IO39) = S_SC_IO39)
          by (rewrite unsigned_lit; [reflexivity| unfold S_SC_IO39; lia]).
        assert (A2E : bv_unsigned (Z_to_bv 64 len) mod 4294967296 = len)
          by (rewrite unsigned_lit by lia; apply Z.mod_small; lia).
        assert (LENM : 0 <= len <= GzReadM.GZ_RD_LEN_MAX) by (unfold GzReadM.GZ_RD_LEN_MAX; lia).
        pose proof (GZR pv g (Z_to_bv 64 S_SC_IO39) (Z_to_bv 64 len) S_SC_IO39 len A1E A2E (sx32_small39 len ltac:(lia)) LENM
                      GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) (le_n _) (le_n _)) as CT.
        unfold GzReadPW2.rd_contractBKD, GzReadPW2.rdo_contractBKD in CT.
        assert (RMT : d_alloc_n d4 + GzReadPW2.GZREADX_TICKS_W < 2^31).
        { unfold GzReadPW2.GZREADX_TICKS_W. rewrite AN4. lia. }
        pose proof (@GzArmCallP.minv_gz_call_pre_room rc librep hp F d4 st m4 c4 LA4 LBL4 (ac_sp F - 336)
                      GZREADX_DEPTH_S GzReadPW2.GZREADX_TICKS_W (Z_to_bv 64 S39_RET_READ) fc
                      AOK NL4 LR4 LR_BLKS DI4 RMT) as PRE0.
        eapply implMD_bind.
        { eapply (ZliftSRefileP.zliftS_refile raw_malloc raw_free psegsS _ ZHooksD.G0 _ snd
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
          - eapply (ZliftSExitErrnoP.zliftS_exit_implM_errno psegsS _ ZHooksD.G0 _ d4 ga1 gs1 st); [exact RR1|].
             
            assert (TKW : 0 <= GzReadPW2.GZREADX_TICKS_W <= ARM_TICKS_MAX)
              by (unfold GzReadPW2.GZREADX_TICKS_W, ARM_TICKS_MAX; lia).
            assert (DLO : ac_lo F + GZREADX_DEPTH_S <= ac_sp F - 336) by (clear - GZRD_LE ARS; try unfold ArmStmtS.ARM_STACK_S in GZRD_LE; lia).
            assert (DHI : ac_sp F - 336 <= GzArmCallP.gzarm_sp F) by (unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia).
             
            destruct SB4 as ((io & IO4) & _).
            assert (LN : (Z.to_nat len <= 32769)%nat).
            { change 32769%nat with (Z.to_nat 32769). apply Z2Nat.inj_le; clear - LENR; lia. }
            pose proof (WriteKitP.rw_cells_CB_split2 psegsS m4 S_SC_IO 32769 io (Z.to_nat len) LN IO4) as (IOW & _).
            eapply CT;
              [ split; [rewrite unsigned_lit; [reflexivity| lia]| split; reflexivity]
              | apply PRE0; [ exact (proj1 GZRD_LE) | exact DLO | exact DHI | exact SPD16 | exact TKW | exact RAE | exact FRM
                            | exact LOC4X ]
              | exact HREP | exact GIH
              | exact (conj RH (conj RWQ (conj RUI (conj MSGOK (conj RWB
                         (conj RCP0 (conj (GZEA _ _ _ _ GHI MR)
                         (conj BND (GZS0 _ _ _ _ GHI MR)))))))))
              | exact (conj RDF4 (conj SW4 (ERRNO_RNG d4 (LR_ZTINV _ _ _ _ _ LR4)))) | | |].
            * 

              assert (PVR : pv + 248 <= ATOP /\ (pv + 248 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv)).
              { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                                  (k & Hk & HA & Hn) & _).
                pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KIN.
                pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4
                              ltac:(apply in_or_app; right; apply in_or_app; right; exact KIN)) as (_ & _ & _ & R4 & R5).
                clear - HA Hn R4 R5. lia. }
              split; [split|split].
              -- exists (firstn (Z.to_nat len) io). exact IOW.
              -- intros a Ha. unfold GzReadP.in_buf in Ha. split.
                 ++ intros GF. destruct GF as [Ha2|(bx & k & Hb & Hbs & Hk & Ha2)].
                    ** unfold S_SC_IO39 in *. clear - Ha Ha2 PVR SCB LENR. lia.
                    ** pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KIN.
                       pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4
                                     ltac:(apply in_or_app; right; apply in_or_app; right; exact KIN)) as (_ & _ & _ & R4 & R5).
                       unfold S_SC_IO39 in *. clear - Ha Ha2 R5 SCB LENR. lia.
                 ++ unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepS.sched_fpS, PAEF_BLOCK, PAEF_EXT.
                    rewrite (unsigned_lit RATP) by (unfold RATP; lia).
                    unfold RATP, S_SC_IO39 in *. clear - Ha LENR. lia.
              -- intros a Ha. rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP, S_SC_IO39 in *. clear - Ha LENR. lia.
              -- split; [exact (proj1 SCB)| exact (prelro_sc_io39 len ltac:(clear - LENR; lia))].
            *  
              intros a Ha. unfold GzReadP.in_buf in Ha. rewrite unsigned_lit by (clear - Ha LENR AL ALO ARS ATR AB47 INB DLO GZRD_LE; lia).
              unfold S_SC_IO39, ATOP_MIN in *. clear - Ha LENR AL ALO ARS ATR AB47 INB DLO GZRD_LE. lia.
            *  
              intros a Ha. unfold GzReadP.in_buf in Ha. right; left. split; [unfold S_SC_IO39 in *; clear - Ha LENR; lia|].
              unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, S_SC_IO39 in *. clear - Ha LENR. lia. }
         
        cbv beta. intros [[r1 bytes1] g1] d5 st5 ms5 ((POST & ER1 & ZX & TK & SO & EE5) & RF).
        exact (arm39_rd_tail F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM GRM EXK A16 ALO ARS ATR AB47 INB PKC AL RM1 RM2 RM3 FS39 SPD16 slot e y13 y14 y15 y16 m2 MC2 A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 PCB DH2 PC2 MF2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 BRK2 LR2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 WFC2 PRE2 PPOS2 PTOP2 b0 d3 EBD BB REL3 WF3 K23 PS3 PB2 z11 z12 z13 z14 m3 MU3 WM3 MI3 V3 PB3 PW PLE UB len B0E E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE MC3 MF23 MF3 PC3 SV2 LOC2 SV3 LOC3 PRA3 LA3 LBL3 V3' REL3' WF3' CH3 SCR3 HP3 BRK3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3 WFC3 PRE3 P3E FOK kf d4 EFL KFV REL4 WF4 K34 MF34 z1 w11 w12 w13 w14 m4 MU4 WM4 MI4 V4 PB4 E4P E4C E4F E4H E4T E4A E4B E4S E4N E4OB E4OW E4DG E4TE MC4 MF4 PC4 SV4 LOC4 PRA4 PNZ LA4 LBL4 NL4 LR4 V4n REL4n WF4n CH4 SCR4 HP4 BRK4 AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 MEMI4 ST4 WHL4 KE KG DH4 DT4 EN EIN KGZ g HPG HPG4 GHI LENR HREP HHI HIH PBK4 LBR4 DI2 DI3 DI4 ND4 NB4 GIH GND SW4 LOC4X RAE WA4 AN4 ENT j RUN ga1 gs1 es1 RR1 LG1 SC1 CF1 EV1 TK1 NT1 RQ1 PK1 SW1 REL1 MR RH RWQ RUI RWB RCP0 BND RDF4 RDW MSGOK RB SCB LENM RMT r1 bytes1 g1 d5 st5 ms5 POST ER1 ZX TK SO EE5 RF).
  Qed.

   
  Lemma arm39_nr_tail :
    forall (F : actxS)
      (d : dstate bptr zt zobj)
      (st : PState)
      (ra : bv 64)
      (t0 : bv 64)
      (t1 : bv 64)
      (t2 : bv 64)
      (a0 : bv 64)
      (a1 : bv 64)
      (a2 : bv 64)
      (a3 : bv 64)
      (a4 : bv 64)
      (a5 : bv 64)
      (a6 : bv 64)
      (a7 : bv 64)
      (s2 : bv 64)
      (s3 : bv 64)
      (s4 : bv 64)
      (s5 : bv 64)
      (s6 : bv 64)
      (s7 : bv 64)
      (s8 : bv 64)
      (s9 : bv 64)
      (s10 : bv 64)
      (s11 : bv 64)
      (t3 : bv 64)
      (t4 : bv 64)
      (t5 : bv 64)
      (t6 : bv 64)
      (sv : list (bv 64))
      (loc : list (bv 8))
      (FR : bvmap 5 (bv 64))
      (fc : bv 32)
      (m : forall _ : bv 64, option (bv 8))
      (AOK : @sactx_ok rc F)
      (c : vmc)
      (MC : @MemInvSc rc librep hp F d st m c)
      (DI : dinv d)
      (ROOM : arm_room d)
      (NB0 : @eq Z (@d_nbits bptr zt zobj d) 0)
      (LSV : @eq nat (@Datatypes.length (bv 64) sv) 13%nat)
      (SV : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv))
      (LOC : rw_cells psegsS m (Z.sub (ac_sp F) 336) (@cons cell (CB 232 loc) (@nil cell)))
      (FRM : frm0 fc)
      (GRM : gz_roomS d)
      (EXK : ExitKitP.exit_kitP m)
      (A16 : @eq Z (Z.modulo (ac_sp F) 16) 0)
      (ALO : Z.le (@ATOP rc) (ac_lo F))
      (ARS : Z.le (Z.add (ac_lo F) 65536) (Z.sub (ac_sp F) 336))
      (ATR : Z.le (Z.add (ac_sp F) 1232) (ac_ab F))
      (AB47 : Z.le (ac_ab F) (Z.pow 2 47))
      (INB : @In block (ac_buf F) (ac_lb F))
      (PKC : @eq Z (pk_cfg (ac_k F)) (ac_cfg F))
      (AL : Z.le 140735332483072 (@ATOP rc))
      (RM1 : Z.le (@d_pc bptr zt zobj d) (@d_fe bptr zt zobj d))
      (RM2 : Z.lt (Z.add (@d_alloc_n bptr zt zobj d) 64) (Z.pow 2 31))
      (RM3 : Z.lt (Z.add (@d_out_bytes bptr zt zobj d) (Z.mul 239 64)) (Z.pow 2 62))
      (FS39 : Z.le (SysState.sysm_file_size (zt_sys (@d_t bptr zt zobj d))) SysState.FILE_MAX)
      (SPD16 : @eq Z (Z.modulo (Z.sub (ac_sp F) 336) 16) 0)
      (slot : N)
      (e : handle zobj)
      (y13 : bv 64)
      (y14 : bv 64)
      (y15 : bv 64)
      (y16 : bv 64)
      (m2 : forall _ : bv 64, option (bv 8)),
    let d2 : dstate bptr zt zobj := @sd_pc bptr zt zobj d (hget0_siteS.hget0_pcS d) in
    let c2 : vmc := set_pc c (hget0_siteS.hget0_pcS d) in
    forall (MC2 : @MemInvSc rc librep hp F d2 st m2 c2),
    let pv : Z := hget0_siteS.hget0_a0S c (@Some (prod N (handle zobj)) (@pair N (handle zobj) slot e)) in
    forall (A0R : and (Z.le 0 pv) (Z.lt pv (Z.pow 2 64)))
      (SL : N.lt slot 16)
      (EE : @eq (handle zobj) e (@nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj)))
      (HK : @eq Z (@h_kind zobj e) K_GZ)
      (HPN : not (@eq (option zobj) (@h_p zobj e) (@None zobj)))
      (HPA : hp (@h_p zobj e) pv)
      (P0 : Z.lt 0 pv)
      (MU2 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@nil (prod Z Z))) m m2)
      (WM2 : wmono psegsS m m2)
      (PR2 : presS F (winVS F) m m2)
      (PCB : and (Z.le (@d_pc bptr zt zobj d) (hget0_siteS.hget0_pcS d)) (Z.le (hget0_siteS.hget0_pcS d) (@d_fe bptr zt zobj d)))
      (DH2 : @eq (list (handle zobj)) (@d_h bptr zt zobj d2) (@d_h bptr zt zobj d))
      (PC2 : Z.le (@d_pc bptr zt zobj d2) (@d_fe bptr zt zobj d2))
      (MF2 : mf 0 d d2)
      (LA2 : list block)
      (LBL2 : list block)
      (V2 : VAT psegsS m2 (Z.add (ac_sp F) S_V_OFF) c2)
      (REL2 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d2 c2)
      (WF2 : @vm_wf zt zobj d2)
      (CH2 : arena_chain psegsS m2 (mv_arena c2) (@d_arena bptr zt zobj d2) LA2)
      (SCR2 : scratch_ok m2 d2 LA2)
      (HP2 : @RHEAP rc st (@app block (ac_lb F) (@app block LA2 LBL2)) m2)
      (BRK2 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried))
      (LR2 : librep m2 d2 (pws c2) LA2 LBL2)
      (AEF2 : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m2 d2)
      (SO2 : stdout_file m2 (ps_so st)),
    let P : list (bv 8) := to_bytes (@d_prog bptr zt zobj d2) in
    forall (PAY2 : bytes_at psegsS m2 (ac_pay F) P)
      (CFG2 : bytes_at psegsS m2 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d2)))
      (IB12 : Z.le (blk_addr (ac_buf F)) (ac_cfg F))
      (IB22 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d2))) (ac_pay F))
      (IB32 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d2))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F))))
      (ERR2 : rw_cells psegsS m2 RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d2)))) (@nil cell)))
      (UP2 : stdout_ptr_cells m2)
      (UR2 : prelro_cells0 m2)
      (SYS2 : TrampSysStmtS.sys_cells m2 (zt_sys (@d_t bptr zt zobj d2)))
      (SB2 : sbufs_cellsS m2)
      (MEMI2 : mem_inv psegsS m2)
      (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F))
      (WFC2 : vmc_wf c2)
      (PRE2 : P_aflag.u8_pre (Z.add (ac_sp F) S_V_OFF) c2 P)
      (PPOS2 : Z.lt 0 (ac_pay F))
      (PTOP2 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d2))) (@ATOP rc))
      (b0 : N)
      (d3 : dstate bptr zt zobj)
      (EBD : @eq (prod N (dstate bptr zt zobj)) (A26D.boundedD SC_IO d2) (@pair N (dstate bptr zt zobj) b0 d3))
      (BB : @eq Z (Z.of_N b0) (PA_stageS.bounded_val c2 P (Z.of_N SC_IO)))
      (REL3 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d3 (set_pc c2 (TakeModelS.u16_pc c2 P)))
      (WF3 : @vm_wf zt zobj d3)
      (K23 : PA_model.dkeep d2 d3)
      (PS3 : PA_model.prstep d2 d3)
      (PB2 : u8ro psegsS m2 (mv_prog c2) P)
      (z11 : bv 64)
      (z12 : bv 64)
      (z13 : bv 64)
      (z14 : bv 64)
      (m3 : forall _ : bv 64, option (bv 8))
      (MU3 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@nil (prod Z Z))) m2 m3)
      (WM3 : wmono psegsS m2 m3)
      (MI3 : mem_inv psegsS m3),
    let c3 : vmc := set_pc c2 (@snd Z Z (P_u16_u64.u16_fun (mv_frame_end c2) P (mv_pc c2))) in
    forall (V3 : VAT psegsS m3 (Z.add (ac_sp F) S_V_OFF) c3)
      (PB3 : u8ro psegsS m3 (mv_prog c2) P)
      (PW : vmc_wf c2)
      (PLE : Z.le (mv_pc c2) (mv_frame_end c2)),
    let u : Z := @fst Z Z (P_u16_u64.u16_fun (mv_frame_end c2) P (mv_pc c2)) in
    forall (UB : and (Z.le 0 u) (Z.lt u 65536))
      (len : Z)
      (B0E : @eq Z (Z.of_N b0) len)
      (E3P : @eq (list Z) (@d_prog bptr zt zobj d3) (@d_prog bptr zt zobj d2))
      (E3C : @eq (list Z) (@d_cfg bptr zt zobj d3) (@d_cfg bptr zt zobj d2))
      (E3F : @eq Z (@d_fe bptr zt zobj d3) (@d_fe bptr zt zobj d2))
      (E3H : @eq (list (handle zobj)) (@d_h bptr zt zobj d3) (@d_h bptr zt zobj d2))
      (E3T : @eq zt (@d_t bptr zt zobj d3) (@d_t bptr zt zobj d2))
      (E3A : @eq (list (prod bptr Z)) (@d_arena bptr zt zobj d3) (@d_arena bptr zt zobj d2))
      (E3B : @eq (list (prod N (prod bptr Z))) (@d_blocks bptr zt zobj d3) (@d_blocks bptr zt zobj d2))
      (E3S : @eq Z (@d_sched32 bptr zt zobj d3) (@d_sched32 bptr zt zobj d2))
      (E3N : @eq Z (@d_alloc_n bptr zt zobj d3) (@d_alloc_n bptr zt zobj d2))
      (E3OB : @eq Z (@d_out_bytes bptr zt zobj d3) (@d_out_bytes bptr zt zobj d2))
      (E3OW : @eq Z (@d_out_written bptr zt zobj d3) (@d_out_written bptr zt zobj d2))
      (E3DG : @eq Z (@d_digest bptr zt zobj d3) (@d_digest bptr zt zobj d2))
      (E3TE : @eq bool (@d_terse bptr zt zobj d3) (@d_terse bptr zt zobj d2))
      (MC3 : @MemInvSc rc librep hp F d3 st m3 c3)
      (MF23 : mf 0 d2 d3)
      (MF3 : mf 0 d d3)
      (PC3 : Z.le (@d_pc bptr zt zobj d3) (@d_fe bptr zt zobj d3))
      (SV2 : rw_cells psegsS m2 (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv))
      (LOC2 : rw_cells psegsS m2 (Z.sub (ac_sp F) 336) (@cons cell (CB 232 loc) (@nil cell)))
      (SV3 : rw_cells psegsS m3 (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv))
      (LOC3 : rw_cells psegsS m3 (Z.sub (ac_sp F) 336) (@cons cell (CB 232 loc) (@nil cell)))
      (PRA3 : presS F (winArmS F) m m3)
      (LA3 : list block)
      (LBL3 : list block)
      (V3' : VAT psegsS m3 (Z.add (ac_sp F) S_V_OFF) c3)
      (REL3' : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF3' : @vm_wf zt zobj d3)
      (CH3 : arena_chain psegsS m3 (mv_arena c3) (@d_arena bptr zt zobj d3) LA3)
      (SCR3 : scratch_ok m3 d3 LA3)
      (HP3 : @RHEAP rc st (@app block (ac_lb F) (@app block LA3 LBL3)) m3)
      (BRK3 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried))
      (LR3 : librep m3 d3 (pws c3) LA3 LBL3)
      (AEF3 : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m3 d3)
      (SO3 : stdout_file m3 (ps_so st))
      (PAY3 : bytes_at psegsS m3 (ac_pay F) (to_bytes (@d_prog bptr zt zobj d3)))
      (CFG3 : bytes_at psegsS m3 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d3)))
      (IB13 : Z.le (blk_addr (ac_buf F)) (ac_cfg F))
      (IB23 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d3))) (ac_pay F))
      (IB33 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d3))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F))))
      (ERR3 : rw_cells psegsS m3 RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d3)))) (@nil cell)))
      (UP3 : stdout_ptr_cells m3)
      (UR3 : prelro_cells0 m3)
      (SYS3 : TrampSysStmtS.sys_cells m3 (zt_sys (@d_t bptr zt zobj d3)))
      (SB3 : sbufs_cellsS m3)
      (MEMI3 : mem_inv psegsS m3)
      (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F))
      (WFC3 : vmc_wf c3)
      (PRE3 : P_aflag.u8_pre (Z.add (ac_sp F) S_V_OFF) c3 P)
      (P3E : @eq (list (bv 8)) (to_bytes (@d_prog bptr zt zobj d3)) P)
      (FOK : P_aflag.flag_ok c3)
      (kf : bool)
      (d4 : dstate bptr zt zobj)
      (EFL : @eq (prod bool (dstate bptr zt zobj)) (PA_model.flagD d3) (@pair bool (dstate bptr zt zobj) kf d4))
      (KFV : @eq Z (Z.b2z kf) (P_aflag.flag_val c3 P)),
    let c4 : vmc := P_aflag.flag_vmc c3 P in
    forall (REL4 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d4 c4)
      (WF4 : @vm_wf zt zobj d4)
      (K34 : PA_model.dkeep d3 d4)
      (MF34 : mf 0 d3 d4)
      (z1 : bv 64)
      (w11 : bv 64)
      (w12 : bv 64)
      (w13 : bv 64)
      (w14 : bv 64)
      (m4 : forall _ : bv 64, option (bv 8))
      (MU4 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 576) (Z.add (Z.add (ac_sp F) S_V_OFF) 584)) (@nil (prod Z Z)))) m3 m4)
      (WM4 : wmono psegsS m3 m4)
      (MI4 : mem_inv psegsS m4)
      (V4 : VAT psegsS m4 (Z.add (ac_sp F) S_V_OFF) c4)
      (PB4 : u8ro psegsS m4 (mv_prog c3) P)
      (E4P : @eq (list Z) (@d_prog bptr zt zobj d4) (@d_prog bptr zt zobj d3))
      (E4C : @eq (list Z) (@d_cfg bptr zt zobj d4) (@d_cfg bptr zt zobj d3))
      (E4F : @eq Z (@d_fe bptr zt zobj d4) (@d_fe bptr zt zobj d3))
      (E4H : @eq (list (handle zobj)) (@d_h bptr zt zobj d4) (@d_h bptr zt zobj d3))
      (E4T : @eq zt (@d_t bptr zt zobj d4) (@d_t bptr zt zobj d3))
      (E4A : @eq (list (prod bptr Z)) (@d_arena bptr zt zobj d4) (@d_arena bptr zt zobj d3))
      (E4B : @eq (list (prod N (prod bptr Z))) (@d_blocks bptr zt zobj d4) (@d_blocks bptr zt zobj d3))
      (E4S : @eq Z (@d_sched32 bptr zt zobj d4) (@d_sched32 bptr zt zobj d3))
      (E4N : @eq Z (@d_alloc_n bptr zt zobj d4) (@d_alloc_n bptr zt zobj d3))
      (E4OB : @eq Z (@d_out_bytes bptr zt zobj d4) (@d_out_bytes bptr zt zobj d3))
      (E4OW : @eq Z (@d_out_written bptr zt zobj d4) (@d_out_written bptr zt zobj d3))
      (E4DG : @eq Z (@d_digest bptr zt zobj d4) (@d_digest bptr zt zobj d3))
      (E4TE : @eq bool (@d_terse bptr zt zobj d4) (@d_terse bptr zt zobj d3))
      (MC4 : @MemInvSc rc librep hp F d4 st m4 c4)
      (MF4 : mf 0 d d4)
      (PC4 : Z.le (@d_pc bptr zt zobj d4) (@d_fe bptr zt zobj d4))
      (SV4 : rw_cells psegsS m4 (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv))
      (LOC4 : rw_cells psegsS m4 (Z.sub (ac_sp F) 336) (@cons cell (CB 232 loc) (@nil cell)))
      (PRA4 : presS F (winArmS F) m m4)
      (PNZ : not (@eq Z pv 0))
      (LA4 : list block)
      (LBL4 : list block)
      (NL4 : @MemInvScNL rc hp F d4 st m4 c4 LA4 LBL4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d4))))
      (LR4 : librep m4 d4 (pws c4) LA4 LBL4)
      (V4n : VAT psegsS m4 (Z.add (ac_sp F) S_V_OFF) c4)
      (REL4n : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d4 c4)
      (WF4n : @vm_wf zt zobj d4)
      (CH4 : arena_chain psegsS m4 (mv_arena c4) (@d_arena bptr zt zobj d4) LA4)
      (SCR4 : scratch_ok m4 d4 LA4)
      (HP4 : @RHEAP rc st (@app block (ac_lb F) (@app block LA4 LBL4)) m4)
      (BRK4 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried))
      (AEF4 : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m4 d4)
      (SO4 : stdout_file m4 (ps_so st))
      (PAY4 : bytes_at psegsS m4 (ac_pay F) (to_bytes (@d_prog bptr zt zobj d4)))
      (CFG4 : bytes_at psegsS m4 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d4)))
      (IB14 : Z.le (blk_addr (ac_buf F)) (ac_cfg F))
      (IB24 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d4))) (ac_pay F))
      (IB34 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d4))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F))))
      (ERR4 : rw_cells psegsS m4 RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d4)))) (@nil cell)))
      (UP4 : stdout_ptr_cells m4)
      (UR4 : prelro_cells0 m4)
      (SYS4 : TrampSysStmtS.sys_cells m4 (zt_sys (@d_t bptr zt zobj d4)))
      (SB4 : sbufs_cellsS m4)
      (MEMI4 : mem_inv psegsS m4)
      (ST4 : stk psegsS m4 (ac_lo F) (ac_sp F))
      (WHL4 : @eq nat (@Datatypes.length (handle zobj) (@d_h bptr zt zobj d4)) 16%nat)
      (KE : forall (e : handle zobj) (_ : @In (handle zobj) e (@d_h bptr zt zobj d4)), and (iff (@eq Z (@h_kind zobj e) K_DEF) (@ex zstrm (fun z : zstrm => @ex deflate_state (fun ds : deflate_state => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_def z ds)))))) (and (iff (@eq Z (@h_kind zobj e) K_INF) (@ex zstrm (fun z : zstrm => @ex inflate_state (fun st : inflate_state => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_inf z st)))))) (and (forall _ : @eq Z (@h_kind zobj e) 0, @eq (option zobj) (@h_p zobj e) (@None zobj)) (and (@ex Z (fun pv : Z => and (hp (@h_p zobj e) pv) (and (Z.le 0 pv) (Z.lt pv (Z.pow 2 64))))) (and (iff (@eq Z (@h_kind zobj e) K_RAW) (@ex (list Z) (fun bs : list Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_raw bs))))) (and (iff (@eq Z (@h_kind zobj e) K_ZBUF) (@ex (list Z) (fun bs : list Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_zbuf bs))))) (and (iff (@eq Z (@h_kind zobj e) K_GZ) (@ex GzStateS.gzst (fun g : GzStateS.gzst => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g))))) (iff (@eq Z (@h_kind zobj e) K_FD) (@ex Z (fun fd : Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_fd fd))))))))))))
      (KG : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i 16) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d4) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) (@nthN Z i (pws c4) 0) g)
      (DH4 : @eq (list (handle zobj)) (@d_h bptr zt zobj d4) (@d_h bptr zt zobj d))
      (DT4 : @eq zt (@d_t bptr zt zobj d4) (@d_t bptr zt zobj d))
      (EN : @eq (handle zobj) (@nthN (handle zobj) slot (@d_h bptr zt zobj d4) (@h_empty zobj)) e)
      (EIN : @In (handle zobj) e (@d_h bptr zt zobj d4))
      (KGZ : iff (@eq Z (@h_kind zobj e) K_GZ) (@ex GzStateS.gzst (fun g : GzStateS.gzst => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g)))))
      (g : GzStateS.gzst)
      (HPG : @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g)))
      (HPG4 : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) slot (@d_h bptr zt zobj d4) (@h_empty zobj))) (@Some zobj (ZO_gz g)))
      (GHI : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g)
      (LENR : and (Z.le 0 len) (Z.le len 32768))
      (HREP : GzStateP.gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g)
      (HHI : forall _ : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_READ, GzRepsC.gz_rhinvC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g)
      (HIH : forall _ : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_WRITE, and (@eq Z (GzStateS.gz_have g) 0) (GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g))
      (PBK4 : @Permutation N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d4)) (Spec.DslSpec.LibInvD.slots_blks (@d_h bptr zt zobj d4)))
      (LBR4 : LibBlkMap.lbl_rel (@d_blocks bptr zt zobj d4) LBL4)
      (DI2 : dinv d2)
      (DI3 : dinv d3)
      (DI4 : dinv d4)
      (ND4 : @List.NoDup N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d4)))
      (NB4 : @List.NoDup bptr (@map block bptr blk_id LBL4))
      (GIH : GzStateP.gz_in_heap (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) g (@app block (@app block (ac_lb F) LA4) LBL4))
      (GND : @List.NoDup N (GzStateS.gz_blks g))
      (SW4 : SysState.sys_wf (zt_sys (@d_t bptr zt zobj d4)))
      (LOC4X : GzLocaleP.LOCALE_OK psegsS m4 (Z_to_bv 64 RATP))
      (RAE : @eq Z (Z.modulo (@bv_unsigned 64 (Z_to_bv 64 S39_RET_READ)) 2) 0)
      (WA4 : and (Z.le 0 (@d_alloc_n bptr zt zobj d4)) (Z.lt (@d_alloc_n bptr zt zobj d4) (Z.pow 2 31)))
      (AN4 : @eq Z (@d_alloc_n bptr zt zobj d4) (@d_alloc_n bptr zt zobj d))
      (ENT : GzRdDinvS.rd_entry g)
      (j : Z)
      (RUN : @GzRunFacts.gz_runL (prod (prod Z (list Z)) GzStateS.gzst) GzRdRun39.GZREAD_RUN_TICKS j ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (fun G : Type => @GzReadFuel.rd_look StrError.strerror_m G) (fun G : Type => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G) ZHooksS.zgS hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g) (GzStateS.gz_blks g) (fun (r : prod (prod Z (list Z)) GzStateS.gzst) (kept : list N) => and (@Permutation N (GzStateS.gz_blks (@snd (prod Z (list Z)) GzStateS.gzst r)) kept) (forall _ : @List.NoDup N kept, GzCloseRunS.gzclose_ok (@snd (prod Z (list Z)) GzStateS.gzst r))))
      (es1 : list ZHooksD.zev)
      (CF1 : @eq (list Z) (ZHooksS.gs_cfg (@ZHooksS.gs0 bptr d4)) (ZHooksS.gs_cfg (@ZHooksS.gs0 bptr d4)))
      (SC1 : @eq Z (ZHooksS.gs_sched32 (@ZHooksS.gs0 bptr d4)) (ZHooksS.gs_sched32 (@ZHooksS.gs0 bptr d4)))
      (LG1 : @eq (list ZHooksD.zev) (ZHooksS.gs_log (@ZHooksS.gs0 bptr d4)) (@app ZHooksD.zev (@rev ZHooksD.zev es1) (ZHooksS.gs_log (@ZHooksS.gs0 bptr d4))))
      (RR1 : @eq (Prog.M (prod (prod (prod Z (list Z)) GzStateS.gzst) ZHooksS.zgS)) (@GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (fun G : Type => @GzReadFuel.rd_look StrError.strerror_m G) (fun G : Type => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G) ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g (@ZHooksS.gs0 bptr d4)) (@Prog.MRet (prod (prod (prod Z (list Z)) GzStateS.gzst) ZHooksS.zgS) (@pair (prod (prod Z (list Z)) GzStateS.gzst) ZHooksS.zgS (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) (-1) (@nil Z)) g) (@ZHooksS.gs0 bptr d4))))
      (EV1 : GzRunS.gz_events_ok (ZHooksS.gs_tick (@ZHooksS.gs0 bptr d4)) (GzStateS.gz_blks g) (@nil N) es1)
      (TK1 : @eq Z (ZHooksS.gs_tick (@ZHooksS.gs0 bptr d4)) (GzRunFacts.gz_tick_end (ZHooksS.gs_tick (@ZHooksS.gs0 bptr d4)) es1))
      (NT1 : Z.le (Z.of_nat (GzRunS.gz_ntick es1)) GzRdRun39.GZREAD_RUN_TICKS)
      (RQ1 : @Forall ZHooksD.zev OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es1)
      (PK1 : Z.le (GzRunS.gz_peak 0 es1) j)
      (SW1 : SysState.sys_wf (ZHooksS.gs_sys (@ZHooksS.gs0 bptr d4)))
      (REL1 : and (@Permutation N (GzStateS.gz_blks (@snd (prod Z (list Z)) GzStateS.gzst (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) (-1) (@nil Z)) g))) (GzRunS.gz_kept (GzStateS.gz_blks g) es1)) (forall _ : @List.NoDup N (GzRunS.gz_kept (GzStateS.gz_blks g) es1), GzCloseRunS.gzclose_ok (@snd (prod Z (list Z)) GzStateS.gzst (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) (-1) (@nil Z)) g))))
      (MNR : not (@eq Z (GzStateS.gz_mode g) GzStateS.GZ_READ))
      (MNRb : @eq bool (Z.eqb (GzStateS.gz_mode g) GzStateS.GZ_READ) false)
      (RMT0 : Z.lt (Z.add (@d_alloc_n bptr zt zobj d4) 0) (Z.pow 2 31))
      (DLO : Z.le (Z.add (ac_lo F) GZREADX_DEPTH_S) (Z.sub (ac_sp F) 336))
      (DHI : Z.le (Z.sub (ac_sp F) 336) (GzArmCallP.gzarm_sp F))
      (TK0 : and (Z.le 0 0) (Z.le 0 ARM_TICKS_MAX))
      (r1 : Z)
      (bytes1 : list Z)
      (g1 : GzStateS.gzst)
      (d5 : dstate bptr zt zobj)
      (st5 : PState)
      (ms5 : machine_state)
      (POST : @ex (bv 64) (fun t0' : bv 64 => @ex (bv 64) (fun t1' : bv 64 => @ex (bv 64) (fun t2' : bv 64 => @ex (bv 64) (fun a1' : bv 64 => @ex (bv 64) (fun a2' : bv 64 => @ex (bv 64) (fun a3' : bv 64 => @ex (bv 64) (fun a4' : bv 64 => @ex (bv 64) (fun a5' : bv 64 => @ex (bv 64) (fun a6' : bv 64 => @ex (bv 64) (fun a7' : bv 64 => @ex (bv 64) (fun t3' : bv 64 => @ex (bv 64) (fun t4' : bv 64 => @ex (bv 64) (fun t5' : bv 64 => @ex (bv 64) (fun t6' : bv 64 => @ex (bvmap 5 (bv 64)) (fun F' : bvmap 5 (bv 64) => @ex (bv 32) (fun fc' : bv 32 => @ex (forall _ : bv 64, option (bv 8)) (fun m' : forall _ : bv 64, option (bv 8) => @ex (list block) (fun LBL' : list block => and (@eq machine_state ms5 (MS (mkR (Z_to_bv 64 S39_RET_READ) (Z_to_bv 64 (Z.sub (ac_sp F) 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0' t1' t2' (Z_to_bv 64 (Z.add (ac_sp F) S_V_OFF)) (Z_to_bv 64 2) (GzReadP.wz (@fst Z (list Z) (@fst (prod Z (list Z)) GzStateS.gzst (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1)))) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (P_aflag.flag_val c3 P)) (Z_to_bv 64 pv) (Z_to_bv 64 len) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc (Z_to_bv 64 S39_RET_READ)) fc' (@None (bv 64)) m' (seg_rom psegsS))) (and (GzCallP.gz_call_post psegsS AddrPS.d_fabsent (@RHEAP rc) PSpPres.rpres LibBlkMap.lbl_rel (@SchedRepS.sched_repS zt zobj) SchedRepS.sched_fpS (@rauxv_ok rc) (Z_to_bv 64 (Z.sub (ac_sp F) 336)) (Z_to_bv 64 RATP) (@app block (ac_lb F) LA4) LBL4 (fun a : Z => or (GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g a) (GzReadP.no_buf a)) (ac_lo F) m4 st5 d5 m' LBL' fc' (ac_ab F)) (and (@eq (list block) LBL' LBL4) (@GzRdOpsP.rdo_nrpost psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC (prod (prod Z (list Z)) GzStateS.gzst) (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) (-1) (@nil Z)) g) (@snd (prod Z (list Z)) GzStateS.gzst) pv g (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1) m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) m' (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL')))))))))))))))))))))))
      (DB0 : @eq (list (prod N (prod bptr Z))) (@d_blocks bptr zt zobj (@snd (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1) d5))) (@d_blocks bptr zt zobj d4))
      (ER1 : @eq (prod (prod Z (list Z)) GzStateS.gzst) (@fst (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1) d5)) (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) (-1) (@nil Z)) g))
      (ZX : ZliftSExitP.zexit_shape d4 (@snd (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1) d5)))
      (TK : @eq Z (@d_alloc_n bptr zt zobj (@snd (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1) d5))) (ZHooksS.gs_tick (@ZHooksS.gs0 bptr d4)))
      (SO : @eq stdout_st (ps_so st5) (ps_so st))
      (EE5 : @eq Z (zt_errno (@d_t bptr zt zobj d5)) (ZHooksS.gs_errno (@ZHooksS.gs0 bptr d4)))
      (RF : ZliftSRefileP.gz_refile_facts d4 (@snd (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1) d5)) slot g (@snd (prod Z (list Z)) GzStateS.gzst (@fst (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod (prod Z (list Z)) GzStateS.gzst) (dstate bptr zt zobj) (@pair (prod Z (list Z)) GzStateS.gzst (@pair Z (list Z) r1 bytes1) g1) d5))) GzRdRun39.GZREAD_RUN_TICKS),
    @implM PState psegsS (prod Z (dstate bptr zt zobj)) (@bindD PState bptr zt zobj unit Z (@ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g1) (@h_n zobj e)) (fun _ : unit => @bindD PState bptr zt zobj unit Z (@znote PState bptr ps_so set_so_ps (@app Z (s "gz_read len=") (@app Z (udecZ len) (@app Z (s " rc=") (@app Z (sdecZ r1) (@app Z (s " err=") (@app Z (sdecZ (GzqS.gz_errnum g1)) (@app Z (s " eof=") (@app Z (sdecZ (GzqS.gzeof_m g1)) (@cons Z 10 (@nil Z))))))))))) (fun _ : unit => @bindD PState bptr zt zobj unit Z (if Z.ltb 0 r1 then @bindD PState bptr zt zobj unit unit (@zreport PState bptr ps_so set_so_ps (s "  data") 0 bytes1) (fun _ : unit => if kf then @ZArmsD.keepD PState bptr raw_malloc raw_free K_RAW bytes1 else @ret PState bptr zt zobj unit tt) else @ret PState bptr zt zobj unit tt) (fun _ : unit => @ret PState bptr zt zobj Z (if Z.ltb r1 0 then DSL_LIBERR else DSL_OK)))) d5) st5 (@arm_postS rc librep hp F 39 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms5.
  Proof.
    intros F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM GRM EXK A16 ALO ARS ATR AB47 INB PKC AL RM1 RM2 RM3 FS39 SPD16 slot e y13 y14 y15 y16 m2 d2 c2 MC2 pv A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 PCB DH2 PC2 MF2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 BRK2 LR2 AEF2 SO2 P PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 WFC2 PRE2 PPOS2 PTOP2 b0 d3 EBD BB REL3 WF3 K23 PS3 PB2 z11 z12 z13 z14 m3 MU3 WM3 MI3 c3 V3 PB3 PW PLE u UB len B0E E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE MC3 MF23 MF3 PC3 SV2 LOC2 SV3 LOC3 PRA3 LA3 LBL3 V3' REL3' WF3' CH3 SCR3 HP3 BRK3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3 WFC3 PRE3 P3E FOK kf d4 EFL KFV c4 REL4 WF4 K34 MF34 z1 w11 w12 w13 w14 m4 MU4 WM4 MI4 V4 PB4 E4P E4C E4F E4H E4T E4A E4B E4S E4N E4OB E4OW E4DG E4TE MC4 MF4 PC4 SV4 LOC4 PRA4 PNZ LA4 LBL4 NL4 LR4 V4n REL4n WF4n CH4 SCR4 HP4 BRK4 AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 MEMI4 ST4 WHL4 KE KG DH4 DT4 EN EIN KGZ g HPG HPG4 GHI LENR HREP HHI HIH PBK4 LBR4 DI2 DI3 DI4 ND4 NB4 GIH GND SW4 LOC4X RAE WA4 AN4 ENT j RUN es1 CF1 SC1 LG1 RR1 EV1 TK1 NT1 RQ1 PK1 SW1 REL1 MNR MNRb RMT0 DLO DHI TK0 r1 bytes1 g1 d5 st5 ms5 POST DB0 ER1 ZX TK SO EE5 RF.
        destruct POST as (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & FR5 & fc5 & m5 & LBL5 & -> &
                          GPOST & ELB5 & EQR & EQG & GREP5 & WK5).
        cbn [fst snd] in ER1, ZX, TK, SO, RF, DB0, EQR, EQG, GREP5, WK5.
        injection ER1 as ER1a ER1m ER1b.
        rewrite <- ER1b in GREP5.
        assert (R1R : - 2 ^ 31 <= r1 < 2 ^ 31) by (rewrite ER1a; lia).
        pose proof (gz_call_post_nobuf39 _ _ _ _ _ _ _ _ _ _ _ _ _ GPOST) as GPOSTX.
        assert (NTB : 0 <= 0 <= 9) by lia.
        assert (TKE : d_alloc_n d5 = d_alloc_n d4 + 0) by (rewrite TK; cbn [ZHooksS.gs_tick ZHooksS.gs0]; lia).
        assert (TKR : 0 <= d_alloc_n d5 < 2^31) by (rewrite TKE; clear - WA4 AN4 RM2; lia).
        assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d4) LBL4) pv g a -> in_block LBL4 a).
        { intros a [Ha|(bx & k & _ & _ & Hk & Hr)].
          - destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                              (k & Hk & HA & Hn) & _).
            exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| clear - Ha HA Hn; lia].
          - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact Hr]. }
        pose proof (@GzArmCallPf.minv_of_gz_call_post rc hp F d4 d5 st st5 m4 m5 c4 LA4 LBL4 LBL5 _ (ac_sp F - 336) _
                      AOK ltac:(unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia) NL4 GPOSTX XIN ZX TKR SO)
          as (NL5 & PRA5 & MAG5 & FC5 & ND5 & IDS5).
         
        unfold ZArmsGen.hstore.
        apply PA_fr_lib.implMD_modify_bind. cbv beta.
        set (HE6 := {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n e |} : handle DslZlibS.zobj).
        set (d6 := sd_h d5 (set_nthN slot (d_h d5) HE6)).
        pose proof RF as (Fr & nb & INC & DB & DH5 & PERM5 & ND5' & NBF).
        pose proof GPOSTX as (DP5 & XP5 & NDB5 & IDB5).
        pose proof DP5 as (MI5 & STK5 & RAUX5 & RH5 & LBR5 & RP5 & SYS5 & ERR5 & SCH5 & KL5).
        assert (SELF4 : GzStateP.blk_is (LibBlkMap.bmap (d_blocks d4) LBL4) (GzStateS.gz_self g) pv 248).
        { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            SB & _). exact SB. }
        destruct (@GzRefileMachS.refile_mach rc hp F d4 d5 st st5 m4 m5 c4 LA4 LBL4 LBL5 (ac_sp F - 336) fc5 slot g g1
                    GzRdRun39.GZREAD_RUN_TICKS AOK ltac:(unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia) NL4 GPOSTX SL HPG4
                    SELF4 PBK4 ND4 LBR4 RF) as (M2 & M3).
         
        assert (GM1 : GzStateS.gz_mode g1 = GzStateS.gz_mode g) by (rewrite ER1b; reflexivity).
        assert (MW : GzStateS.gz_mode g = GzStateS.GZ_WRITE).
        { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            _ & _ & _ & _ & _ & _ & _ & _ & _ & GM & _).
          destruct GM as [GR|GW]; [exfalso; exact (MNR GR)| exact GW]. }
        assert (HINV6 : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC
                          GzRepsC.gz_whinvC m5 (LibBlkMap.bmap (d_blocks d6) LBL5) pv g1).
        { change (d_blocks d6) with (d_blocks d5). rewrite ER1b.
          split; [rewrite <- ER1b; exact GREP5|]. split.
          - intros MR'. exfalso. exact (MNR MR').
          - intros _. destruct (HIH MW) as (HV0 & WH4). split; [exact HV0| exact (WK5 WH4)]. }
        pose proof (f_equal d_t ZX) as DT5. pose proof (f_equal d_arena ZX) as DA5. pose proof (f_equal d_h ZX) as DHX.
        cbn in DT5, DA5, DHX.
        assert (ZT6 : ZtInvU.ztinv d6).
        { pose proof (LR_ZTINV _ _ _ _ _ LR4) as Z4.
           
          assert (ERR5R : - 2 ^ 31 <= zt_errno (d_t d5) < 2 ^ 31)
            by (rewrite EE5; cbn [ZHooksS.gs_errno ZHooksS.gs0]; exact (ERRNO_RNG d4 Z4)).
          pose proof (ztinv_t39 d4 (zt_sys (d_t d5)) (zt_errno (d_t d5)) Z4 ERR5R) as Z4t.
          apply (HStoreKitS.ztinv_refile37 _ d6 slot HE6 Z4t).
          - unfold d6. cbn [d_t sd_h sd_t]. exact DT5.
          - unfold d6. cbn [d_h sd_h sd_t]. rewrite DHX. reflexivity.
          - intros z ds H. discriminate H.
          - intros z st0 H. discriminate H.
          - intros g0 Hp. unfold HE6 in Hp |- *. cbn [h_p h_n] in Hp |- *. injection Hp as Eg0. subst g0.
            rewrite GM1.
            pose proof Z4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
            destruct (ZSM e g EIN HPG) as [[M N]|[M N]]; [left | right]; (split; [exact M | exact N]). }
         
        assert (LR6 : librep m5 d6 (pws c4) LA4 LBL5).
        { refine (LR_REFILE_GZ m4 m5 d4 d6 (pws c4) LA4 LBL4 LBL5 slot g g1 (zt_sys (d_t d5)) (zt_errno (d_t d5)) [] [] []
                    LR4 SL _ _ _ _ _ _ _ _ ND4 NDB5 _ ZT6 HINV6 M2 M3).
          - exact HPG4.
          - unfold d6. cbn [d_h sd_h]. rewrite DHX, EN. reflexivity.
          - unfold d6. cbn [d_t sd_h]. exact DT5.
          - unfold d6. cbn [d_arena sd_h]. exact DA5.
          - intros ? [].
          - unfold d6. cbn [d_blocks sd_h app]. rewrite DB0. reflexivity.
          - rewrite ELB5. reflexivity.
          - first [exact I | constructor | reflexivity].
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
        { unfold HS6. rewrite set_nthN_set_nth. apply (HStoreKitS.hs_rel_set_nth37 hp _ _ _ HE6 h_empty HSR5).
          intros [[k p] n] HR. rewrite <- nthN_nth, DHX, EN in HR. unfold HE6. cbn in HR |- *.
          destruct HR as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ4.
          split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; clear - PNZ4 Hp; lia|]. split; [exact Hp | exact Hn]. }
        assert (WF6 : vm_wf (sd_h d5 HS6)).
        { apply HStoreKitS.vm_wf_sd_h37; [exact WF5 | unfold HS6; rewrite length_set_nthN; exact WHL5 |].
          unfold HS6. rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact WH5 |].
          pose proof (proj1 (Forall_forall _ _) WH5 e EIN5) as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE6.
          cbn [h_kind h_n]. rewrite <- HK. split; [exact W1 | exact W2]. }
         
        assert (GR6 : forall i g0, (i < 16)%N -> h_p (nthN i HS6 h_empty) = Some (ZO_gz g0) ->
                        GzBoundS.gz_runU (d_steps (sd_h d5 HS6)) g0).
        { assert (ST6 : d_steps (sd_h d5 HS6) = d_steps d4).
          { cbn [d_steps sd_h]. pose proof (f_equal d_steps ZX) as SX. cbn in SX. clear - SX; lia. }
          rewrite ST6. unfold HS6. rewrite DHX.
          apply (runU_set39 (d_h d4) slot HE6 (d_steps d4) (minvc_runU39 _ _ _ _ _ _ _ MC4)).
          intros g0 Hp. unfold HE6 in Hp. cbn [h_p] in Hp. injection Hp as <-.
          assert (G1G : g1 = g) by (first [exact ER1b | exact (eq_sym ER1b)]).
          rewrite G1G. exact (minvc_runU39 _ _ _ _ _ _ _ MC4 slot g SL HPG4). }
        pose proof (HStoreKitS.minvnl_hstore37 hp F d5 HS6 st5 m5 m5 c4 LA4 LBL5 _ [] AOK NL5 (munch_refl [] m5)
                      (wmono_refl psegsS m5) MI5 (Forall_nil _) (HStoreKitS.vm_rel_sd_h37 _ _ _ _ _ _ REL5 HSR6) WF6 GR6) as NL6.
        change (sd_h d5 HS6) with d6 in NL6.
        assert (MC6 : MemInvSc librep hp F d6 st5 m5 c4)
          by (apply MemInvSc_NL; exists LA4, LBL5; split; [exact NL6 | exact LR6]).
         
        rewrite (ret_pc_even S39_RET_READ) by (unfold S39_RET_READ; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
        pose proof (GzqRepCellsP.gzrep_gzeof_cells psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m5 _ pv g1 GREP5 P0) as GC5.
        pose proof (GzqRepCellsP.gzrep_bounds psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m5 _ pv g1 GREP5) as (_ & _ & GR5).
        destruct (GzqLocalsP.gzrep_gzerror_cells psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m5 _ pv g1 GREP5 P0) as (ma & GE).
        assert (LOC5 : rw_cells psegsS m5 (ac_sp F - 336) [CB 232 loc]).
        { apply (GzRepsCFrame.rw_cells_agree_pw m4 m5 _ _ LOC4). intros a Ha. cbn [cells_size csize] in Ha.
          apply MAG5; clear - Ha AL ALO ARS ATR AB47; lia. }
        destruct (GzqLocalsP.locals_split112 psegsS m5 (ac_sp F - 336) loc LOC5) as (l1 & w & l2 & LS5).
        pose proof (GzqLocalsP.locals_e_cell psegsS m5 (ac_sp F - 336) l1 w l2 LS5) as EC5.
        apply PA_fr_lib.implM_prefix'.
        eapply (s39_s4 _ _ (ac_sp F - 336) w m5 FR5 fc5); [exact EC5| exact MI5|].
        intros m6 CQ6 MU6 WM6 MI6.
         
        assert (PVR : pv + 248 <= ATOP /\ (pv + 248 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv)).
        { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            (k & Hk & HA & Hn) & _).
          pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KIN.
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4
                        ltac:(apply in_or_app; right; apply in_or_app; right; exact KIN)) as (_ & _ & _ & R4 & R5).
          clear - HA Hn R4 R5. lia. }
        assert (TRH6 : forall A cs, rw_cells psegsS m5 A cs -> A + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsS m6 A cs).
        { intros A cs RC HA1. eapply (rw_cells_transport psegsS); [exact RC| exact MU6| exact WM6|].
          cbn [disjoint_from]. split; [clear - HA1 AL ALO ARS; lia| exact I]. }
        assert (VALID1 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g1) = true) by (rewrite GM1, MW; reflexivity).
        destruct GE as (GE1 & GE2 & GE3 & GE4 & GE5 & GE6 & GE7 & GE8).
        unfold S_GQ_ERR.
        eapply (GZE _ pv (ac_sp F - 336 + 112) (GzStateS.gz_mode g1) (GzStateS.gz_err g1) ma m6 FR5 fc5).
        { exact MI6. }
        { right. split; [exact GE1|]. split; [exact GE2|]. split; [exact GE3|]. split; [exact GE4|]. split; [exact GE5|].
          split; [apply TRH6; [exact GE6| cbn [cells_size csize]; clear - PVR; lia]|].
          split; [apply TRH6; [exact GE7| cbn [cells_size csize]; clear - PVR; lia]|].
          apply TRH6; [exact GE8| cbn [cells_size csize]; clear - PVR; lia]. }
        { right. split; [clear - PVR AL ALO ARS ATR AB47; lia|]. split; [clear - PVR AL ALO ARS ATR AB47; lia|].
          split; [exists (Z_to_bv 64 0); exact CQ6|]. right. clear - PVR AL ALO ARS ATR AB47. lia. }
        { intros y11'' y12'' y13'' NS. exfalso. unfold GzqLeaf.gzerror_stores in NS.
          rewrite VALID1, (proj2 (Z.eqb_neq pv 0)), (proj2 (Z.eqb_neq (ac_sp F - 336 + 112) 0)) in NS
            by (clear - P0 AL ALO ARS ATR AB47; lia).
          discriminate. }
        intros m7 y11'' y12'' y13'' STO CQ7 MU7 WM7 MI7.
        rewrite (ret_pc_even S39_RET_ERR) by (unfold S39_RET_ERR; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
         
        assert (ER1' : - 2 ^ 31 <= GzStateS.gz_err g1 < 2 ^ 31) by (unfold GzStateS.gz_s32 in GE4; clear - GE4; lia).
        eapply (s39_s5 _ _ (ac_sp F - 336) (GzStateS.gz_err g1) m7 FR5 fc5); [exact ER1'| exact CQ7|].
        assert (TRH7 : forall A cs, rw_cells psegsS m5 A cs -> A + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsS m7 A cs).
        { intros A cs RC HA1. eapply (rw_cells_transport psegsS); [apply TRH6; [exact RC| exact HA1]| exact MU7| exact WM7|].
          cbn [disjoint_from]. split; [clear - HA1 AL ALO ARS; lia| exact I]. }
        unfold GzqLeaf.gzeof_cells in GC5. destruct GC5 as (GC1 & GC2 & GC4 & GC5' & GC6 & GC7).
        unfold S_GQ_EOF.
        eapply (GZF _ pv (GzStateS.gz_mode g1) (GzStateS.gz_past g1) m7 FR5 fc5);
          [exact MI7| right; split; [exact GC1|]; split; [exact GC2|]; split; [exact GC4|]; split; [exact GC5'|];
                      split; [apply TRH7; [exact GC6| cbn [cells_size csize]; clear - PVR; lia]
                             | apply TRH7; [exact GC7| cbn [cells_size csize]; clear - PVR; lia]]|].
        intros ze11 ze12.
        set (vf := GzqS.gzeof_m g1).
        assert (EVF : GzqLeaf.gzeof_val pv (GzStateS.gz_mode g1) (GzStateS.gz_past g1) = vf).
        { unfold GzqLeaf.gzeof_val, vf, GzqS.gzeof_m. rewrite (proj2 (Z.eqb_neq pv 0)) by (clear - P0; lia). reflexivity. }
        assert (VFR : -2^31 <= vf < 2^31).
        { unfold vf, GzqS.gzeof_m. unfold GzStateS.gz_ranges, GzStateS.gz_s32 in GR5.
          destruct (GzStateS.gz_mode g1 =? GzStateS.GZ_READ); clear - GR5; lia. }
        rewrite EVF.
        rewrite (ret_pc_even S39_RET_EOF) by (unfold S39_RET_EOF; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
         
        eapply (s39_s6 _ (Z_to_bv 64 vf) m7 FR5 fc5).
        apply evt_done.
        assert (GV1 : GzqS.gz_valid g1 = true) by (unfold GzqS.gz_valid in *; rewrite GM1, MW; reflexivity).
        assert (ERRN : GzqS.gz_errnum g1 = GzStateS.gz_err g1) by (unfold GzqS.gz_errnum; rewrite GV1; reflexivity).
        rewrite ERRN.
        change (s"gz_read len=" ++ udecZ len ++ s" rc=" ++ sdecZ r1 ++ s" err=" ++ sdecZ (GzStateS.gz_err g1) ++ s" eof="
                ++ sdecZ vf ++ [10])
          with (read_lineS len r1 (GzStateS.gz_err g1) vf).
        pose proof (f_equal d_out_bytes ZX) as OBX. pose proof (f_equal d_pc ZX) as PCX. pose proof (f_equal d_fe ZX) as FEX.
        cbn in OBX, PCX, FEX.
        assert (OB6 : d_out_bytes d6 = d_out_bytes d)
          by (unfold d6; cbn [d_out_bytes sd_h]; rewrite OBX, E4OB, E3OB; unfold d2; destruct d; reflexivity).
        assert (PC6 : d_pc d6 <= d_fe d6) by (unfold d6; cbn [d_pc d_fe sd_h]; rewrite PCX, FEX; exact PC4).
         
        pose proof NL5 as (_ & _ & _ & _ & _ & HP5 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST5 & _).
        assert (MU57 : munch [(ac_sp F - 336 + 112, ac_sp F - 336 + 116)] m5 m7).
        { intros x Hx. rewrite (MU7 x).
          - apply MU6. exact Hx.
          - cbn [outside] in *. replace (ac_sp F - 336 + 112 + 4) with (ac_sp F - 336 + 116) by lia. exact Hx. }
        assert (WM57 : wmono psegsS m5 m7) by exact (wmono_trans psegsS m5 m6 m7 WM6 WM7).
        assert (ST7 : stk psegsS m7 (ac_lo F) (ac_sp F)).
        { apply (stk_store4_39 m5 m7 (ac_lo F) (ac_sp F) (ac_sp F - 336 + 112) (Z_to_bv 64 (GzStateS.gz_err g1)) ST5);
            [| exact WM57| exact CQ7| clear - AL ALO ARS; lia].
          replace (ac_sp F - 336 + 112 + 4) with (ac_sp F - 336 + 116) by lia. exact MU57. }
        assert (V7 : VAT psegsS m7 (ac_sp F + S_V_OFF) c4).
        { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V5| exact MU57| exact WM57|].
          cbn [disjoint_from]. unfold S_V_OFF. split; [lia| exact I]. }
        pose proof (HStoreKitS.vm_rel_sd_h37 _ _ _ _ _ _ REL5 HSR6) as REL6. change (sd_h d5 HS6) with d6 in REL6, WF6.
        assert (MC7 : MemInvSc librep hp F d6 st5 m7 c4).
        { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d6 d6 st5 m5 m7 _ c4 c4 AOK MC6 MU57 WM57); try reflexivity;
            try apply Z.le_refl.
          - unfold PA_fr_lib.wbelow. repeat constructor; cbn [fst snd]; unfold S_V_OFF; clear - AL ALO ARS ATR AB47; lia.
          - exact MI7.
          - exact ST7.
          - exact V7.
          - exact REL6.
          - exact WF6. }
        assert (FRM5 : frm0 fc5) by exact (proj1 XP5).
        assert (ND : S_VNOTE_DEPTH <= 65536) by (apply Z.leb_le; vm_compute; reflexivity).
        eapply implMD_bind.
        { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d6 st5 m7 c4 FMT_gz_readS
                    (read_lineS len r1 (GzStateS.gz_err g1) vf)
                    [PA_u len; PA_i r1; PA_i (GzStateS.gz_err g1); PA_i vf] S_FMT_GZ_READ [] []).
          - exact AOK.
          - exact MC7.
          - apply rw_cells_nilG; clear - AL ALO ARS ATR AB47; lia.
          - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
          - exact SPD16.
          - unfold S_DS_FRAME; lia.
          - clear - ND ARS AL ALO; lia.
          - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nilG;
            clear - AL ALO ARS ATR AB47; lia.
          - vm_compute; reflexivity.
          - cbn [Pf_iface.args_static Pf_iface.arg_static app].
            split; [split; [clear - LENR; lia| rewrite unsigned_lit by (clear - LENR; lia); apply Z.mod_small; clear - LENR; lia]|].
            split; [split; [exact R1R| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                            change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]|].
            split; [split; [exact ER1'| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                            change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]|].
            split; [split; [exact VFR| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                            change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]| exact I].
          - apply line_gz_readS; [clear - LENR; lia| exact R1R| exact ER1'| exact VFR].
          - vm_compute; reflexivity.
          - apply read_lineS_len.
          - apply read_lineS_bytes.
          - change (zlength (@nil word)) with 0. unfold S_V_OFF. lia.
          - rewrite OB6. clear - RM3. lia.
          - exact FRM5. }
        cbv beta. intros [] d8 st8 ms8 PO8.
        destruct PO8 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR8 & fc8 & m8 & -> & FRM8 & Ed8
                         & MC8 & FC8 & PR8 & MU8 & WM8).
        cbn [snd] in Ed8, MC8. subst d8.
        rewrite (ret_pc_even S39_RET_NOTE) by (unfold S39_RET_NOTE; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
        pose proof (read_lineS_len len r1 (GzStateS.gz_err g1) vf) as LL.
         
        assert (SV5 : rw_cells psegsS m5 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
        { apply (GzRepsCFrame.rw_cells_agree_pw m4 m5 _ _ SV4). intros a Ha. rewrite cells_size_map_C8G, LSV in Ha.
          apply MAG5; unfold S_DS_SAVES_OFF in Ha |- *; clear - Ha AL ALO ARS ATR AB47; lia. }
        assert (SV7 : rw_cells psegsS m7 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
        { eapply (rw_cells_transport psegsS); [exact SV5| exact MU57| exact WM57|].
          cbn [disjoint_from]. unfold S_DS_SAVES_OFF. split; [lia| exact I]. }
        assert (LOC7 : exists loc', rw_cells psegsS m7 (ac_sp F - 336) [CB 232 loc']).
        { pose proof (GzqRepCellsP.rw_cells_slice psegsS m5 _ _ 0 1 LS5) as P1. cbn in P1. rewrite Z.add_0_r in P1.
          pose proof (GzqRepCellsP.rw_cells_slice psegsS m5 _ _ 2 1 LS5) as P3. cbn in P3.
          assert (P1' : rw_cells psegsS m7 (ac_sp F - 336) [CB 112 l1]).
          { eapply (rw_cells_transport psegsS); [exact P1| exact MU57| exact WM57|]. cbn [disjoint_from]. split; [cbn; lia| exact I]. }
          assert (P3' : rw_cells psegsS m7 (ac_sp F - 336 + 116) [CB 116 l2]).
          { eapply (rw_cells_transport psegsS); [exact P3| exact MU57| exact WM57|]. cbn [disjoint_from]. split; [lia| exact I]. }
          assert (J : rw_cells psegsS m7 (ac_sp F - 336) [CB 112 l1; C4 (Z_to_bv 64 (GzStateS.gz_err g1)); CB 116 l2]).
          { apply (GzqLocalsP.rw_cells_app2 psegsS m7 _ [CB 112 l1] [C4 (Z_to_bv 64 (GzStateS.gz_err g1)); CB 116 l2]); [exact P1'|].
            replace (ac_sp F - 336 + Z.of_nat (cells_size [CB 112 l1])) with (ac_sp F - 336 + 112) by reflexivity.
            apply (GzqLocalsP.rw_cells_app2 psegsS m7 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g1))] [CB 116 l2]); [exact CQ7|].
            replace (ac_sp F - 336 + 112 + Z.of_nat (cells_size [C4 (Z_to_bv 64 (GzStateS.gz_err g1))])) with (ac_sp F - 336 + 116)
              by (cbn; lia).
            exact P3'. }
          exact (GzqLocalsP.locals_merge112 psegsS m7 _ _ _ _ J). }
        destruct LOC7 as (loc7 & LOC7).
        assert (SV8 : rw_cells psegsS m8 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
        { eapply (rw_cells_presSG F (winVS F)); [exact SV7| exact PR8| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
          intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *. clear - Hq X; lia. }
        assert (LOC8 : rw_cells psegsS m8 (ac_sp F - 336) [CB 232 loc7]).
        { eapply (rw_cells_presSG F (winVS F)); [exact LOC7| exact PR8| unfold S_DS_FRAME; lia|].
          intros q Hq X. cbn in Hq. unfold winVS, S_V_OFF in *. clear - Hq X; lia. }
         
        assert (PR57 : presS F (winArmS F) m5 m7).
        { apply (presS_of_munch_out39 F _ _ m5 m7 MU57 WM57). intros a Ha HC.
          unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
          - cbn [outside]. split; [| exact I]. intros X. apply H2. right. unfold winDS, S_DS_SAVES_OFF, S_DS_FRAME. lia.
          - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
            cbn [outside]. split; [clear - R1 R4 R5 Hr AL ALO ARS; lia| exact I].
          - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1. split; [clear - H1 AL ALO ARS ATR AB47; lia| exact I]. }
        assert (PRA8 : presS F (winArmS F) m m8).
        { eapply PA_fr_lib.presS_trans; [exact PRA4|]. eapply PA_fr_lib.presS_trans; [exact PRA5|].
          eapply PA_fr_lib.presS_trans; [exact PR57|]. eapply presS_monoG; [exact PR8| intros q X; left; exact X]. }
         
        assert (MF6 : mf 9 d d6).
        { change 9 with (0 + 9). eapply mf_trans; [exact MF4| | lia| lia].
          apply mf_zexit_h39; [exact ZX| rewrite TKE; clear - NTB; lia| lia| exact PC4]. }
        assert (MF8 : mf (9 + 1) d (PA_model.vnote_d true (read_lineS len r1 (GzStateS.gz_err g1) vf) d6)).
        { eapply mf_trans; [exact MF6| apply PA_model.vnote_d_mf; [lia| exact PC6]| lia| lia]. }
         
        rewrite (proj2 (Z.ltb_ge 0 r1) ltac:(clear - ER1a; lia)). cbv iota.
        apply implMD_ret_bind39. apply implMD_ret.
        apply (s39_s7 _ r1 m8 FR8 fc8); [exact R1R| intros _ | intros X; exfalso; clear - X ER1a; lia].
        apply evt_done.
        unfold arm_postS.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM8|]. split; [destruct (r1 <? 0); unfold DSL_LIBERR, DSL_OK; lia|].
        split; [eexists; exact MC8|].
        split; [exact SV8|]. split; [exact LOC8|]. split; [exact PRA8|].
        eapply mf_arm_frame; [exact MF8| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

  Theorem arm39_x : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 39%N.
  Proof.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GRM EXK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((39 =? 27)%N) with false. change ((28 <=? 39)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    pose proof (FSZ ltac:(lia)) as (FS39 & SAO39).    
    rewrite (proj2 (Z.ltb_ge _ _) FS39).
    rewrite Z39S. unfold GzReadArmS.op_gz_read.
    rewrite <- S39_ENTRY_arm. unfold wz in *.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
     
    apply PA_fr_lib.implM_prefix'. apply s39_s0. apply evt_done.
    eapply implMD_bind.
    { eapply (hget0_siteS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM
                LR_KINDS LR_HP_NZ F d st m c K_GZ);
        first [ exact AOK| exact MC| (cbn; tauto) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y13 & y14 & y15 & y16 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2.
    rewrite (ret_pc_even S39_RET_HGET) by (unfold S39_RET_HGET; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
    unfold wz in *.
    assert (PCB : d_pc d <= hget0_siteS.hget0_pcS d <= d_fe d).
    { unfold hget0_siteS.hget0_pcS. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    set (d2 := sd_pc d (hget0_siteS.hget0_pcS d)) in *.
    set (c2 := set_pc c (hget0_siteS.hget0_pcS d)) in *.
    set (pv := hget0_siteS.hget0_a0S c w) in *.
    assert (DH2 : d_h d2 = d_h d) by (unfold d2; destruct d; reflexivity).
    assert (PC2 : d_pc d2 <= d_fe d2) by (unfold d2; destruct d; cbn in *; lia).
    assert (MF2 : mf 0 d d2) by (apply mf_sd_pcG; exact PCB).
     
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & BRK2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22
                       & IB32 & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2).
    pose proof (PA_lib.u8_pre_ofA hp F d2 st m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    eapply (PA_lib.implMD_run_bind (DslPrimD.dsl_bounded Lz SC_IO) (A26D.boundedD SC_IO));
      [intros st0; apply A26D.dsl_bounded_run|].
    pose proof (PA_stageS.bounded_sim hp (ac_pay F) (ac_cfg F) SC_IO d2 c2 REL2 WF2) as (BB & REL3 & WF3 & K23).
    pose proof (PA_stageS.boundedD_prstep SC_IO d2) as PS3.
    destruct (A26D.boundedD SC_IO d2) as [b0 d3] eqn:EBD. cbn [fst snd] in BB, REL3, WF3, K23, PS3 |- *.
    set (P := to_bytes (d_prog d2)) in *.
    assert (PB2 : u8ro psegsS m2 (mv_prog c2) P) by (pose proof REL2 as (E21 & _); rewrite E21; unfold u8ro; exact PAY2).
    apply PA_fr_lib.implM_prefix'.
    eapply (s39_s1 _ pv m2 FR fc).
    eapply evt_cut; [eapply (P_u16_u64.P_dsl_u16_spec (ac_sp F + S_V_OFF) c2 P);
                     [exact V2| exact PB2| exact MEMI2| apply opnd_pre_of_u8_39; exact PRE2]|].
    intros ms3 (z11 & z12 & z13 & z14 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3).
    rewrite (ret_pc_even S39_RET_U16) by (unfold S39_RET_U16; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
    pose proof PRE2 as (PW & _ & _ & _ & _ & PLE & _ & _ & _).
    pose proof (P_u16_u64.u16_bounds (mv_frame_end c2) P (mv_pc c2) PLE) as [UB _].
    set (u := fst (P_u16_u64.u16_fun (mv_frame_end c2) P (mv_pc c2))) in *.
    assert (B0E : Z.of_N b0 = u mod 32769).
    { rewrite BB. unfold PA_stageS.bounded_val, PA_stageS.cap_clamp, PA_stageS.DSL_BUF_MAX. reflexivity. }
    set (c3 := set_pc c2 (snd (P_u16_u64.u16_fun (mv_frame_end c2) P (mv_pc c2)))) in *.
    pose proof K23 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
    assert (MC3 : MemInvSc librep hp F d3 st m3 c3).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d3 st m2 m3 [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] c2 c3);
        [ exact AOK
        | exact MC2
        | exact MU3
        | exact WM3
        | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold S_V_OFF in *; lia)
        | exact MI3
        | (eapply (stk_transport_disjoint psegsS); [exact ST2 | exact MU3 | exact WM3 |]; eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24)); [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia | unfold S_V_OFF; lia])
        | exact V3
        | exact REL3
        | exact WF3
        | reflexivity
        | reflexivity
        | exact E3A
        | exact E3H
        | exact E3T
        | exact E3B
        | exact E3P
        | exact E3C
        | exact E3S
        | exact E3N
        | (rewrite (mf_steps _ _ _ (PA_model.prstep_mf _ _ PS3 PC2)); apply Z.le_refl) ]. }
    pose proof (PA_model.prstep_mf _ _ PS3 PC2) as MF23.
    assert (MF3 : mf 0 d d3) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF2| exact MF23| lia| lia]).
    pose proof (PA_model.mf_pcfe _ _ _ MF3) as PC3.
     
    assert (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsS); [exact SV| exact MU2| exact WM2|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| rewrite cells_size_map_C8G, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; lia]. }
    assert (LOC2 : rw_cells psegsS m2 (ac_sp F - 336) [CB 232 loc]).
    { eapply (rw_cells_transport psegsS); [exact LOC| exact MU2| exact WM2|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| cbn; unfold S_V_OFF; lia]. }
    assert (SV3 : rw_cells psegsS m3 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsS); [exact SV2| exact MU3| exact WM3|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| rewrite cells_size_map_C8G, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; lia]. }
    assert (LOC3 : rw_cells psegsS m3 (ac_sp F - 336) [CB 232 loc]).
    { eapply (rw_cells_transport psegsS); [exact LOC2| exact MU3| exact WM3|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| cbn; unfold S_V_OFF; lia]. }
    assert (PRA3 : presS F (winArmS F) m m3).
    { eapply PA_fr_lib.presS_trans; [eapply presS_monoG; [exact PR2| intros q X; left; exact X]|].
      eapply presS_monoG; [| intros q X; left; exact X].
      intros q Hq HC. split; [| intros X; apply WM3; exact X].
      apply MU3. rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I].
      unfold pclientS, winVS, S_V_OFF in *.
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - intros X. apply H2. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        unfold PRELRO_LO, GLOBALS_TOP in *. lia.
      - unfold PRELRO_LO, GLOBALS_TOP in *. lia. }
     
    pose proof MC3 as (LA3 & LBL3 & V3' & REL3' & WF3' & CH3 & SCR3 & HP3 & BRK3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23
                       & IB33 & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3).
    pose proof (PA_lib.u8_pre_ofA hp F d3 st m3 c3 LA3 LBL3 AOK V3' REL3' WF3' CH3 HP3 IB13 IB23 IB33) as (WFC3 & PRE3 & _ & _).
    assert (P3E : to_bytes (d_prog d3) = P) by (rewrite E3P; reflexivity).
    rewrite P3E in PRE3.
    assert (FOK : P_aflag.flag_ok c3).
    { pose proof (vw_bits _ WF3') as WB. pose proof (vw_nbits _ WF3') as WNB.
      pose proof REL3' as RX. unfold vm_rel in RX.
      repeat match type of RX with _ /\ _ => let A := fresh "RX" in destruct RX as [A RX] end.
      unfold P_aflag.flag_ok. lia. }
    apply evt_done.
    eapply (PA_lib.implMD_run_bind DslPrimD.dsl_flag PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|].
    pose proof (PA_model.flag_sim hp (ac_pay F) (ac_cfg F) d3 c3 REL3' WF3') as (KFV & REL4 & WF4 & K34).
    rewrite P3E in KFV, REL4.
    pose proof (PA_model.flagD_mf d3 PC3) as MF34.
    destruct (PA_model.flagD d3) as [kf d4] eqn:EFL. cbn [fst snd] in KFV, REL4, WF4, K34, MF34 |- *.
    apply PA_fr_lib.implM_prefix'.
    eapply (s39_s2 _ u m3 FR fc).
    eapply evt_cut; [eapply (FLAG (ac_sp F - 336) (ac_sp F + S_V_OFF) c3 P m3); [exact V3| exact PB3| exact MI3| exact PRE3| exact FOK]|].
    intros ms4 PO4. unfold flag_siteS.P_dsl_flag_S_post in PO4.
    destruct PO4 as (z1 & w11 & w12 & w13 & w14 & m4 & -> & MU4 & WM4 & MI4 & V4 & PB4).
    rewrite (ret_pc_even S39_RET_FLAG) by (unfold S39_RET_FLAG; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
    set (c4 := P_aflag.flag_vmc c3 P) in *.
    pose proof K34 as (E4P & E4C & E4F & E4H & E4T & E4A & E4B & E4S & E4N & E4OB & E4OW & E4DG & E4TE).
    assert (MC4 : MemInvSc librep hp F d4 st m4 c4).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d3 d4 st m3 m4
                [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (ac_sp F + S_V_OFF + 576, ac_sp F + S_V_OFF + 584)] c3 c4);
        [ exact AOK
        | exact MC3
        | exact MU4
        | exact WM4
        | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold S_V_OFF in *; lia)
        | exact MI4
        | (eapply (stk_transport_disjoint psegsS); [exact ST3 | exact MU4 | exact WM4 |]; eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 584)); [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia | unfold S_V_OFF; lia])
        | exact V4
        | exact REL4
        | exact WF4
        | reflexivity
        | reflexivity
        | exact E4A
        | exact E4H
        | exact E4T
        | exact E4B
        | exact E4P
        | exact E4C
        | exact E4S
        | exact E4N
        | (rewrite (mf_steps _ _ _ MF34); apply Z.le_refl) ]. }
    assert (MF4 : mf 0 d d4) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF3| exact MF34| lia| lia]).
    pose proof (PA_model.mf_pcfe _ _ _ MF4) as PC4.
     
    assert (SV4 : rw_cells psegsS m4 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsS); [exact SV3| exact MU4| exact WM4|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 584));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| rewrite cells_size_map_C8G, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; lia]. }
    assert (LOC4 : rw_cells psegsS m4 (ac_sp F - 336) [CB 232 loc]).
    { eapply (rw_cells_transport psegsS); [exact LOC3| exact MU4| exact WM4|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 584));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| cbn; unfold S_V_OFF; lia]. }
    assert (PRA4 : presS F (winArmS F) m m4).
    { eapply PA_fr_lib.presS_trans; [exact PRA3|].
      eapply presS_monoG; [| intros q X; left; exact X].
      intros q Hq HC. split; [| intros X; apply WM4; exact X].
      apply MU4. rewrite wa_unsigned by lia.
      assert (OUTV : q < ac_sp F + S_V_OFF + 16 \/ ac_sp F + S_V_OFF + 584 <= q).
      { unfold pclientS, winVS, S_V_OFF in *.
        destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
        - lia.
        - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
          unfold PRELRO_LO, GLOBALS_TOP in *. lia.
        - unfold PRELRO_LO, GLOBALS_TOP in *. lia. }
      cbn [outside]. split; [lia| split; [lia| exact I]]. }
     
    destruct w as [[slot e]|].
    -  
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0).
       
      eapply (s39_s3 _ pv u (P_aflag.flag_val c3 P) m4 FR fc); [lia| exact UB| intros PZ; exfalso; lia |].
      intros PNZ. apply evt_done.
      destruct (proj1 (MemInvSc_NL librep hp F d4 st m4 c4) MC4) as (LA4 & LBL4 & NL4 & LR4).
      pose proof NL4 as (V4n & REL4n & WF4n & CH4 & SCR4 & HP4 & BRK4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34
                         & ERR4 & UP4 & UR4 & SYS4 & SB4 & MEMI4 & ST4 & AUX4).
      pose proof WF4 as WF40. destruct WF40 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL4 _ _ _ _ _].
      destruct (LR_KINDS m4 d4 (pws c4) LA4 LBL4 LR4) as (KE & KG & _).
      assert (DH4 : d_h d4 = d_h d) by (rewrite E4H, E3H; exact DH2).
      assert (DT4 : d_t d4 = d_t d) by (rewrite E4T, E3T; unfold d2; destruct d; reflexivity).
      assert (EN : nthN slot (d_h d4) h_empty = e) by (rewrite DH4; symmetry; exact EE).
      assert (EIN : In e (d_h d4)) by (rewrite <- EN, nthN_nth; apply nth_In; rewrite WHL4; lia).
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      assert (HPG4 : h_p (nthN slot (d_h d4) h_empty) = Some (ZO_gz g)) by (rewrite EN; exact HPG).
      pose proof (KG slot g SL HPG4) as GHI.
      change (nthN slot (pws c4) 0) with pv in GHI.
       
      rewrite HPG. cbv zeta iota. rewrite B0E.
      set (len := u mod 32769) in *.
      assert (LENR : 0 <= len <= 32768) by (unfold len; pose proof (Z.mod_pos_bound u 32769 ltac:(lia)); lia).
      clearbody len.
       
      pose proof GHI as (HREP & HHI & HIH).
      pose proof (LR_BLKS m4 _ (pws c4) LA4 LBL4 LR4) as (PBK4 & LBR4).
      assert (DI2 : dinv d2) by (unfold d2; destruct d; destruct DI; constructor; cbn in *; assumption).
      pose proof (PA_model.prstep_dinv _ _ PS3 PC2 DI2) as DI3.
      pose proof (PA_model.flagD_dinv d3 DI3) as DI4. rewrite EFL in DI4. cbn [snd] in DI4.
      assert (ND4 : List.NoDup (map fst (d_blocks d4))) by (pose proof (di_ids _ DI4) as [_ X]; exact X).
      assert (NB4 : List.NoDup (map blk_id LBL4)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as NDA. rewrite !map_app in NDA.
        exact (NoDup_app_remove_l _ _ (NoDup_app_remove_l _ _ NDA)). }
      pose proof (GzInHeapS.gz_in_heap_slotS d4 (ac_lb F ++ LA4) LBL4 slot g HPG4 ND4 PBK4 LBR4 NB4) as GIH.
      assert (GND : List.NoDup (GzStateS.gz_blks g)) by (destruct GIH as [X _]; exact (proj1 (stdpp.base.NoDup_ListNoDup _) X)).
      assert (SW4 : SysState.sys_wf (zt_sys (d_t d4))) by exact (SysCellsP.sys_cells_wf _ _ _ _ SYS4).
      assert (LOC4X : GzLocaleP.LOCALE_OK psegsS m4 (Z_to_bv 64 RATP)).
      { assert (EXK2 : ExitKitP.exit_kitP m2).
        { eapply ExitKitP.exit_kitP_munch; [exact MU2| exact WM2| | exact EXK].
          intros a Ha. destruct (ExitKitP.exit_kit_cells_imgP a Ha) as (H1 & _).
          cbn [outside]. unfold S_V_OFF, ATOP_MIN in *. split; [lia| exact I]. }
        assert (EXK3 : ExitKitP.exit_kitP m3).
        { eapply ExitKitP.exit_kitP_munch; [exact MU3| exact WM3| | exact EXK2].
          intros a Ha. destruct (ExitKitP.exit_kit_cells_imgP a Ha) as (H1 & _).
          cbn [outside]. unfold S_V_OFF, ATOP_MIN in *. split; [lia| exact I]. }
        assert (EXK4 : ExitKitP.exit_kitP m4).
        { eapply ExitKitP.exit_kitP_munch; [exact MU4| exact WM4| | exact EXK3].
          intros a Ha. destruct (ExitKitP.exit_kit_cells_imgP a Ha) as (H1 & _).
          cbn [outside]. unfold S_V_OFF, ATOP_MIN in *. split; [lia| split; [lia| exact I]]. }
        exact (proj2 (proj2 EXK4)). }
      assert (RAE : bv_unsigned (Z_to_bv 64 S39_RET_READ) mod 2 = 0) by (unfold S39_RET_READ; vm_compute; reflexivity).
      pose proof (vw_alloc_n _ WF4) as WA4.
      assert (AN4 : d_alloc_n d4 = d_alloc_n d) by (rewrite E4N, E3N; unfold d2; destruct d; reflexivity).
      assert (ENT : GzRdDinvS.rd_entry g).
      { split; [exact (GZOK _ _ _ _ GHI GND)|]. intros MR.
        destruct (HHI MR) as (_ & RWQ & RUI0 & RWB0 & _). exact (conj RWQ (conj RUI0 RWB0)). }    
      destruct (GZRRUN g len ENT ltac:(lia)) as [j RUN].
      destruct (RUN (ZHooksS.gs0 d4) SW4) as (ga1 & gs1 & es1 & RR1 & LG1 & SC1 & CF1 & EV1 & TK1 & NT1 & RQ1 & PK1 & SW1 & REL1).
      destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_READ) as [MR|MNR].
      +  
        exact (arm39_rd_head F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM GRM EXK A16 ALO ARS ATR AB47 INB PKC AL RM1 RM2 RM3 FS39 SAO39 SPD16 slot e y13 y14 y15 y16 m2 MC2 A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 PCB DH2 PC2 MF2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 BRK2 LR2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 WFC2 PRE2 PPOS2 PTOP2 b0 d3 EBD BB REL3 WF3 K23 PS3 PB2 z11 z12 z13 z14 m3 MU3 WM3 MI3 V3 PB3 PW PLE UB len B0E E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE MC3 MF23 MF3 PC3 SV2 LOC2 SV3 LOC3 PRA3 LA3 LBL3 V3' REL3' WF3' CH3 SCR3 HP3 BRK3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3 WFC3 PRE3 P3E FOK kf d4 EFL KFV REL4 WF4 K34 MF34 z1 w11 w12 w13 w14 m4 MU4 WM4 MI4 V4 PB4 E4P E4C E4F E4H E4T E4A E4B E4S E4N E4OB E4OW E4DG E4TE MC4 MF4 PC4 SV4 LOC4 PRA4 PNZ LA4 LBL4 NL4 LR4 V4n REL4n WF4n CH4 SCR4 HP4 BRK4 AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 MEMI4 ST4 WHL4 KE KG DH4 DT4 EN EIN KGZ g HPG HPG4 GHI LENR HREP HHI HIH PBK4 LBR4 DI2 DI3 DI4 ND4 NB4 GIH GND SW4 LOC4X RAE WA4 AN4 ENT j RUN ga1 gs1 es1 RR1 LG1 SC1 CF1 EV1 TK1 NT1 RQ1 PK1 SW1 REL1 MR).
      +  
        assert (MNRb : (GzStateS.gz_mode g =? GzStateS.GZ_READ) = false) by (apply Z.eqb_neq; exact MNR).
        assert (RNR : ga1 = (-1, [], g) /\ gs1 = ZHooksS.gs0 d4).
        { cbv beta in RR1. unfold GzReadM.gzread_m in RR1. rewrite MNRb in RR1. cbv iota in RR1.
          unfold ZIface.sret in RR1. injection RR1 as E1 E2. split; symmetry; assumption. }
        destruct RNR as [-> ->].
        pose proof (GZRNR pv g S_SC_IO39 len) as CTN.
        unfold GzRdOpsP.rdo_contractX in CTN.
        assert (RMT0 : d_alloc_n d4 + 0 < 2^31) by (clear - WA4 AN4 RM2; lia).
        pose proof (@GzArmCallP.minv_gz_call_pre_room rc librep hp F d4 st m4 c4 LA4 LBL4 (ac_sp F - 336)
                      GZREADX_DEPTH_S 0 (Z_to_bv 64 S39_RET_READ) fc AOK NL4 LR4 LR_BLKS DI4 RMT0) as PRE0.
        assert (DLO : ac_lo F + GZREADX_DEPTH_S <= ac_sp F - 336) by (clear - GZRD_LE ARS; try unfold ArmStmtS.ARM_STACK_S in GZRD_LE; lia).
        assert (DHI : ac_sp F - 336 <= GzArmCallP.gzarm_sp F) by (unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia).
        assert (TK0 : 0 <= 0 <= ARM_TICKS_MAX) by (unfold ARM_TICKS_MAX; lia).
        eapply implMD_bind.
        { eapply (ZliftSRefileP.zliftS_refile raw_malloc raw_free psegsS _ ZHooksD.G0 _ snd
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
          - eapply (ZliftSExitErrnoP.zliftS_exit_implM_errno psegsS _ ZHooksD.G0 _ d4 (-1, [], g) (ZHooksS.gs0 d4) st); [exact RR1|].
            eapply (zliftS_exit_nolog39 psegsS ZHooksD.G0 _ d4 (-1, [], g) (ZHooksS.gs0 d4) st); [exact RR1| reflexivity|].
            match goal with |- implM _ (ZHooksS.zliftS _ _ _ ?M _) _ _ _ =>
              rewrite (zliftS_ext39 ZHooksD.G0 M (fun hk => GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h)
                         (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m 0) hk 0 0 0 len g) d4)
            end.
            2: { cbv beta. unfold GzReadM.gzread_m. rewrite MNRb. reflexivity. }
            eapply CTN;
              [ split; [rewrite unsigned_lit; [reflexivity| lia]|
                        split; [rewrite unsigned_lit; [reflexivity| unfold S_SC_IO39; lia]|
                                rewrite unsigned_lit by lia; apply Z.mod_small; lia]]
              | apply PRE0; [ exact (proj1 GZRD_LE) | exact DLO | exact DHI | exact SPD16 | exact TK0 | exact RAE | exact FRM
                            | exact LOC4X ]
              | exact HREP | exact GIH | exact MNR | exact I | intros ? [] ]. }
        cbv beta. intros [[r1 bytes1] g1] d5 st5 ms5 (((POST & DB0) & ER1 & ZX & TK & SO & EE5) & RF).
        exact (arm39_nr_tail F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM GRM EXK A16 ALO ARS ATR AB47 INB PKC AL RM1 RM2 RM3 FS39 SPD16 slot e y13 y14 y15 y16 m2 MC2 A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 PCB DH2 PC2 MF2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 BRK2 LR2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 WFC2 PRE2 PPOS2 PTOP2 b0 d3 EBD BB REL3 WF3 K23 PS3 PB2 z11 z12 z13 z14 m3 MU3 WM3 MI3 V3 PB3 PW PLE UB len B0E E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE MC3 MF23 MF3 PC3 SV2 LOC2 SV3 LOC3 PRA3 LA3 LBL3 V3' REL3' WF3' CH3 SCR3 HP3 BRK3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3 WFC3 PRE3 P3E FOK kf d4 EFL KFV REL4 WF4 K34 MF34 z1 w11 w12 w13 w14 m4 MU4 WM4 MI4 V4 PB4 E4P E4C E4F E4H E4T E4A E4B E4S E4N E4OB E4OW E4DG E4TE MC4 MF4 PC4 SV4 LOC4 PRA4 PNZ LA4 LBL4 NL4 LR4 V4n REL4n WF4n CH4 SCR4 HP4 BRK4 AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 MEMI4 ST4 WHL4 KE KG DH4 DT4 EN EIN KGZ g HPG HPG4 GHI LENR HREP HHI HIH PBK4 LBR4 DI2 DI3 DI4 ND4 NB4 GIH GND SW4 LOC4X RAE WA4 AN4 ENT j RUN es1 CF1 SC1 LG1 RR1 EV1 TK1 NT1 RQ1 PK1 SW1 REL1 MNR MNRb RMT0 DLO DHI TK0 r1 bytes1 g1 d5 st5 ms5 POST DB0 ER1 ZX TK SO EE5 RF).
    -  
      cbv zeta iota.
      eapply (s39_s3 _ 0 u (P_aflag.flag_val c3 P) m4 FR fc); [lia| exact UB| |intros X; exfalso; apply X; reflexivity].
      intros _. apply evt_done. apply implMD_ret. apply evt_done.
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM|]. split; [unfold DSL_SKIP; lia|]. split; [exists c4; exact MC4|].
      split; [exact SV4|]. split; [exact LOC4|]. split; [exact PRA4|].
      eapply mf_arm_frame; [exact MF4| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

   
  Theorem S_A39_proof : S_A39.S_A39_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold S_A39.S_A39_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 39%N
             arm39_x BK39S BKK39S).
  Qed.
End Arm39S.
