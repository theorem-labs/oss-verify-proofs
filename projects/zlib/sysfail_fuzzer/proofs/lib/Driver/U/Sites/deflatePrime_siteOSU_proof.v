(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 Api14 DeflateHpk.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes Mem Frame MState Exec Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZArmsDef2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU ZdHdrpU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_minv PA_supd ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require Import blk_prime14_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import deflatePrime_siteOSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).



Lemma dprime_blks14_L : forall ds bits value ds' rc, Api14.deflatePrime14_m ds bits value = (ds', rc) ->
  LibInvD.def_blks ds' = LibInvD.def_blks ds.
Proof.
  intros ds bits value ds' rc. unfold Api14.deflatePrime14_m. cbv zeta.
  destruct (ZArmsDef2.pend_to_start_keep ds) as (PB & _ & _). revert PB. generalize (Api14.pend_to_start ds). intros p PB.
  generalize (ZArmsDef2.prime_loop_shape 20 p bits value). generalize (DeflateApi2.deflatePrime_loop 20 p bits value).
  intros l [B _] E.
  lazymatch type of E with (if ?c then _ else _) = _ => destruct c end; [injection E as <- _; reflexivity|].
  lazymatch type of E with (if ?c then _ else _) = _ => destruct c end; [injection E as <- _; reflexivity|].
  lazymatch type of E with (if ?c then _ else _) = _ => destruct c end; injection E as <- _; [exact PB| exact (eq_trans B PB)].
  

Qed.
Lemma dprime_gzhead14_L : forall s bits value s' rc, Api14.deflatePrime14_m s bits value = (s', rc) -> ds_gzhead s' = ds_gzhead s.
Proof.
  intros s bits value s' rc E. pose proof (A_deffU.hpk_prime14 s bits value) as K. rewrite E in K. cbn [fst] in K.
  exact (ZdHdrpU.hp_gh _ _ K).
Qed.

 
Lemma hstore_dinvP : forall (d : DS) i kind (o' : DslZlibS.zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply SpinePure.dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.
Lemma hs_rel_same_sP : forall (hp : option DslZlibS.zobj -> Z -> Prop) hs cs i e e',
  hs_rel hp hs cs -> (i < length hs)%nat -> nth i hs h_empty = e ->
  h_kind e' = h_kind e -> h_n e' = h_n e -> (forall pv, 0 <= pv < 2^64 -> hp (h_p e) pv -> hp (h_p e') pv) ->
  hs_rel hp (set_nth i hs e') cs.
Proof.
  induction hs as [|x hs IH]; intros [|y cs] [|i] e e' R Hi E EK EN EP; cbn in R, Hi |- *; try contradiction; try lia.
  - destruct R as [R1 R']. subst e. split; [| exact R']. destruct y as [[k p] n]. cbn in R1 |- *. rewrite EK, EN.
    destruct R1 as (R1 & R2 & R3 & R4). split; [exact R1|]. split; [exact (EP p R3 R2)|]. split; [exact R3| exact R4].
  - destruct R as [R1 R']. split; [exact R1|]. eapply IH; eauto. lia.
Qed.
Lemma blk_ivls_forallP : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (blk_addr blk, blk_addr blk + blk_size blk)) -> Forall P (blk_ivls L ids).
Proof.
  intros L ids P. unfold blk_ivls. induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [eapply H; [left; reflexivity| exact E]| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. eapply H; [right; exact Hb'| exact E'].
Qed.
Lemma disj_off_imgP : forall (W : list (Z * Z)) A n, Forall (fun iv : Z * Z => snd iv <= AddrUS.img_lo \/ AddrUS.img_hi <= fst iv) W ->
  AddrUS.img_lo <= A -> A + n <= AddrUS.img_hi -> disjoint_from W A n.
Proof.
  induction W as [|[l h] W IH]; cbn; intros A n HF H1 H2; [exact I|]. inversion HF as [|? ? F1 F2]; subst. cbn [fst snd] in F1.
  split; [lia| apply IH; assumption].
Qed.
Lemma blk_ivls_invP : forall L ids iv, In iv (blk_ivls L ids) ->
  exists b blk, In b ids /\ L b = Some blk /\ iv = (blk_addr blk, blk_addr blk + blk_size blk).
Proof.
  intros L ids iv H. unfold blk_ivls in H. apply in_flat_map in H. destruct H as (b & Hb & Hi).
  destruct (L b) as [blk|] eqn:E; [| destruct Hi]. destruct Hi as [<-|[]]. exists b, blk. auto.
Qed.
Lemma ids_app_apartP : forall (L1 L2 : list block) b1 b2, List.NoDup (map blk_id (L1 ++ L2)) -> In b1 L1 -> In b2 L2 ->
  blk_id b1 <> blk_id b2.
Proof.
  induction L1 as [|x L1 IH]; intros L2 b1 b2 ND H1 H2 E; [destruct H1|]. cbn in ND. inversion ND as [|y l NI ND']; subst.
  destruct H1 as [<-|H1].
  - apply NI. rewrite E, map_app. apply in_or_app. right. apply in_map. exact H2.
  - exact (IH L2 b1 b2 ND' H1 H2 E).
Qed.
Lemma lrem_subP : forall b bl LBL k, In k (LibBlkMap.lrem b bl LBL) -> In k LBL.
Proof.
  induction bl as [|[b' pn] bl IH]; intros [|blk LBL] k H; cbn in H; try exact H.
  destruct (b' =? b)%N; [right; exact H| destruct H as [<-|H]; [left; reflexivity| right; eapply IH; exact H]].
Qed.
Lemma lrems_subP : forall F bl LBL k, In k (LibBlkMap.lrems F bl LBL) -> In k LBL.
Proof.
  induction F as [|b F IH]; intros bl LBL k H; cbn in H; [exact H|]. apply (lrem_subP b bl LBL k). exact (IH _ _ _ H).
Qed.
Lemma nodup_ids_lremP : forall b bl LBL, LibBlkMap.lbl_rel bl LBL -> List.NoDup (map blk_id LBL) ->
  List.NoDup (map blk_id (LibBlkMap.lrem b bl LBL)).
Proof.
  intros b bl LBL Hr ND. destruct (LibBlkMap.bmap bl LBL b) as [blk|] eqn:E.
  - pose proof (LibBlkMap.lrem_perm b bl LBL blk Hr E) as P. apply (Permutation_map blk_id) in P.
    pose proof (Permutation_NoDup (Permutation_sym P) ND) as ND2. cbn in ND2. inversion ND2; assumption.
  - rewrite (LibBlkMap.lrem_none b bl LBL Hr E). exact ND.
Qed.
Lemma lrems_apartP : forall F bl LBL k' b k, LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) ->
  List.NoDup (map blk_id LBL) -> In k' (LibBlkMap.lrems F bl LBL) -> In b F -> LibBlkMap.bmap bl LBL b = Some k ->
  blk_id k' <> blk_id k.
Proof.
  induction F as [|b0 F IH]; intros bl LBL k' b k Hr ND NDL Hk' HbF E; [destruct HbF|]. cbn in Hk'.
  destruct (N.eq_dec b0 b) as [->|NE].
  - pose proof (LibBlkMap.lrem_perm b bl LBL k Hr E) as P. apply (Permutation_map blk_id) in P.
    pose proof (Permutation_NoDup (Permutation_sym P) NDL) as ND2. cbn in ND2. inversion ND2 as [|x l NI ND3]; subst.
    intros EQ. apply NI. rewrite <- EQ. apply in_map. exact (lrems_subP F _ _ k' Hk').
  - destruct HbF as [HbF|HbF]; [exact (False_ind _ (NE HbF))|].
    apply (IH (LibBlkMap.brem b0 bl) (LibBlkMap.lrem b0 bl LBL) k' b k (LibBlkMap.lrem_brem_rel _ _ _ Hr)
             (LibBlkMap.NoDup_brem _ _ ND) (nodup_ids_lremP _ _ _ Hr NDL) Hk' HbF).
    rewrite LibBlkMap.brem_remove. rewrite (LibBlkMap.bmap_rem b0 bl LBL b ND (not_eq_sym NE) Hr). exact E.
Qed.
Lemma disj_belowP : forall (W : list (Z * Z)) A n, Forall (fun iv : Z * Z => snd iv <= A) W -> disjoint_from W A n.
Proof.
  induction W as [|[l h] W IH]; cbn; intros A n HF; [exact I|]. inversion HF as [|? ? F1 F2]; subst. cbn [fst snd] in F1.
  split; [lia| apply IH; assumption].
Qed.
Lemma blocks_apart_contraP {rc : runConstT} : forall st L m b1 b2 a, RHEAP st L m -> In b1 L -> In b2 L -> blk_id b1 <> blk_id b2 ->
  blk_addr b1 <= a < blk_addr b1 + blk_size b1 -> blk_addr b2 <= a < blk_addr b2 + blk_size b2 -> False.
Proof. intros st L m b1 b2 a HP H1 H2 NE R1 R2. pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP H1 H2 NE). lia. Qed.

Section DprimeHelpers.
  Context {rc : runConstT}.
   
  Lemma xl_not_LBP : forall st LB LA LBL m XL b a, RHEAP st (LB ++ LA ++ LBL) m -> libdom LA LBL XL -> In b LB ->
    blk_addr b <= a < blk_addr b + blk_size b -> ~ XL a.
  Proof.
    intros st LB LA LBL m XL b a HP XLH Hb Ha Xa. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    destruct (XLH a Xa) as [(b2 & Hb2 & Hr2)|(b2 & Hb2 & Hr2)].
    - assert (In2 : In b2 (LA ++ LBL)) by (apply in_or_app; right; exact Hb2).
      apply (blocks_apart_contraP st _ m b b2 a HP ltac:(apply in_or_app; left; exact Hb) ltac:(apply in_or_app; right; exact In2)
               (ids_app_apartP LB (LA ++ LBL) b b2 ND Hb In2) Ha). lia.
    - assert (In2 : In b2 (LA ++ LBL)) by (apply in_or_app; left; exact (In_lib_arena _ _ Hb2)).
      apply (blocks_apart_contraP st _ m b b2 a HP ltac:(apply in_or_app; left; exact Hb) ltac:(apply in_or_app; right; exact In2)
               (ids_app_apartP LB (LA ++ LBL) b b2 ND Hb In2) Ha). lia.
  Qed.
  Lemma presVS_of_rpresP : forall F st LA LBL XL m m' sp,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> suactx_ok F -> libdom LA LBL XL -> sp <= ac_sp F - SU_DS_FRAME ->
    (forall a, XL a -> a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a)) ->
    rpres (ac_lb F ++ LA ++ LBL) sp XL m m' -> presSU F (winVSU F) m m'.
  Proof.
    intros F st LA LBL XL m m' sp HP AOK XLH SPL XH PR a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold SU_TR_FRAME, ARM_STACK_SU in *.
    unfold pclientSU, winVSU, plib_wSU, GLOBALS_TOP, SU_V_OFF, PLIB_W_LO, PLIB_W_HI, PRELRO_LO in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply PR; [exact Ha| left; lia| intros X; pose proof (XH a X); unfold SU_DS_FRAME in *; lia].
    - destruct HC as (b & Hb & Hr). apply PR; [exact Ha| right; right; exists b; split; [apply in_or_app; left; exact Hb| exact Hr]|].
      exact (xl_not_LBP st (ac_lb F) LA LBL m XL b a HP XLH Hb Hr).
    - apply PR; [exact Ha| right; left; split; [lia| intros R; apply NU; right; left; exact R]|].
      intros X. pose proof (XH a X). lia.
  Qed.
End DprimeHelpers.

Section DprimeSiteOSUProof.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Hypothesis DPRIME : deflatePrime_stmtU srep_def.    
  Hypothesis BP14 : blk_prime14_r2_stmt.              

  Theorem deflatePrime_siteOSU_proof : deflatePrime_siteOSU_stmt librep hp srep_def.
  Proof using DPRIME BP14.
    unfold deflatePrime_siteOSU_stmt.
    intros F d st m c slot z ds hnv bits value sp frame x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
           x27 x28 x29 x30 x31 FR fc LRSD LRBK LRZT LRHS LRHN LRZS AOK MC3 DI3 DBLK FRM3 FRB SP16 SPL DEP SLT NTH3 BR VR PEND STAT
           RAE FRM2.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, DEFLATEPRIME_DEPTH_SU, SU_DS_FRAME in *.
    pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & CB3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23
                       & IB33 & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GZ3).
    lazymatch type of GZ3 with _ /\ _ => destruct GZ3 as [GZ3 ASTRm] | _ => idtac end.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as NDL.
    assert (NDAL : List.NoDup (map blk_id (LA3 ++ LBL3))) by (pose proof NDL as N0; rewrite map_app in N0; apply NoDup_app_remove_l in N0; exact N0).
    assert (NDL3 : List.NoDup (map blk_id LBL3)) by (pose proof NDAL as N0; rewrite map_app in N0; apply NoDup_app_remove_l in N0; exact N0).
     
    assert (NTHp : h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite NTH3; reflexivity).
    destruct (LRSD m d (pws c) LA3 LBL3 slot z ds LR3 SLT NTHp (ex_intro _ st (ex_intro _ (ac_lb F) HP3))) as (HA3 & SREP3 & CLOSE).
    set (pv := nthN slot (pws c) 0) in *.
    destruct (LRZS m d (pws c) LA3 LBL3 slot (ZO_def z ds) LR3 SLT NTHp (or_introl (ex_intro _ z (ex_intro _ ds eq_refl))))
      as (sp_ & A_ & t_ & INsb & EPV & SBT).
    assert (INsbL : In (sp_, A_, t_) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arena _ _ INsb)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 INsbL) as (QB1 & QB2 & QB3 & QB4 & QB5). cbn in QB1, QB2, QB3, QB4, QB5.
    destruct (LRBK m d (pws c) LA3 LBL3 LR3) as [PERM3 LREL3].
    pose proof (proj2 (di_ids _ DI3)) as ND3.
    set (L3 := LibBlkMap.bmap (d_blocks d) LBL3) in *.
    set (XL := fun a => Spec.D17b.DslSpec.LibRepP.fp_strm pv a \/ Spec.D17b.DslSpec.LibRepP.fp_blks L3 (LibInvD.def_blks ds) a).
    assert (XDOM : libdom LA3 LBL3 XL).
    { intros a [Fs|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      - right. exists (sp_, A_, t_). split; [exact INsb|]. unfold Spec.D17b.DslSpec.LibRepP.fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs. cbn. lia.
      - left. exists blk0. split; [eapply LibBlkMap.bmap_In; exact Hblk0| exact R0]. }
    assert (XH : forall a, XL a -> a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a)).
    { intros a Xa. destruct (XDOM a Xa) as [(b & Hb & Hr)|(b & Hb & Hr)].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & R2 & R3 & R4 & R5). lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 ltac:(apply in_or_app; right; apply in_or_app; left; exact (In_lib_arena _ _ Hb))) as (R1 & R2 & R3 & R4 & R5). lia. }
    assert (NXF : forall a, ac_lo F <= a -> ~ XL a) by (intros a Ha X; pose proof (XH a X); lia).
     
    destruct (Api14.deflatePrime14_m ds bits value) as [ds' rcv] eqn:ER.
    pose proof (dprime_blks14_L _ _ _ _ _ ER) as EBLK.
    pose proof (dprime_gzhead14_L _ _ _ _ _ ER) as GZH.
    assert (HPK : DeflateHpk.hpk ds' = DeflateHpk.hpk ds).
    { pose proof (A_deffU.hpk_prime14 ds bits value) as K. rewrite ER in K. cbn [fst] in K. exact K. }
     
    assert (USP : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; lia).
    assert (ZDPRE : zd_pre m (ac_lo F) (Z_to_bv 64 sp) x1 fc).
    { unfold zd_pre. rewrite USP. split; [exact MEMI3|]. split; [exact (proj1 (stk_split psegsUS _ _ sp _ ST3 ltac:(lia)))|].
      split; [unfold ZdStmtDU.ZD_STACK_U; lia|]. split; [exact SP16|]. split; [exact RAE| exact FRM2]. }
    assert (SIV3 : Forall (fun iv : Z * Z => 0 <= fst iv /\ snd iv <= ATOP /\ (snd iv <= AddrUS.img_lo \/ AddrUS.img_hi <= fst iv))
                     (strm_ivls L3 pv ds)).
    { unfold strm_ivls. constructor.
      + cbn [fst snd]. unfold ZdStmtDU.ZSTRM_SIZE. lia.
      + apply blk_ivls_forallP. intros b blk Hb E.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 ltac:(apply in_or_app; right; apply in_or_app; right; eapply LibBlkMap.bmap_In; exact E)) as (R1 & R2 & R3 & R4 & R5).
        cbn [fst snd]. lia. }
    assert (SAP : stk_apart L3 pv ds (ac_lo F) (Z_to_bv 64 sp)).
    { unfold stk_apart. rewrite USP. eapply Forall_impl; [| exact SIV3]. intros [l h] (H1 & H2 & H3). cbn [fst snd] in *. right. lia. }
    unfold wz.
    eapply evt_cut.
    { eapply (DPRIME L3 HA3 m FR fc _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ (ac_lo F) pv bits value z ds);
        [ exact SREP3 | exact ZDPRE | exact SAP | exact BR | exact VR | exact PEND | exact STAT ]. }
    intros ms4 PO4. rewrite ER in PO4. cbn beta iota in PO4.
    destruct PO4 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc4 & m4 & -> & FRM4 & RCR & MU34 & WM34 & MI4 & ST4 & SREP4).
    rewrite USP in MU34, ST4.
    apply evt_done. cbv beta iota. unfold dprime_postOSU. rewrite ER.
     
    pose proof NTH3 as NTH3n. rewrite nthN_nth in NTH3n.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (WIV : Forall (fun iv : Z * Z => (fst iv = ac_lo F /\ snd iv = sp)
                    \/ (exists b, In b (ac_lb F ++ LA3 ++ LBL3) /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b))
                  (blk_ivls L3 (LibInvD.def_blks ds) ++ [(ac_lo F, sp)])).
    { apply Forall_app. split.
      - apply Forall_forall. intros iv Hiv. destruct (blk_ivls_invP _ _ _ Hiv) as (b & blk & Hb & Eb & ->).
        right. exists blk. split; [apply in_or_app; right; apply in_or_app; right; eapply LibBlkMap.bmap_In; exact Eb| cbn [fst snd]; lia].
      - constructor; [left; cbn [fst snd]; split; reflexivity| constructor]. }
    assert (HP4 : RHEAP st (ac_lb F ++ LA3 ++ LBL3) m4).
    { eapply (RMalloc_ifaceP.RHEAP_frame_proof st _ m m4 _ HP3 MU34 WM34).
      eapply Forall_impl; [| exact WIV]. intros iv [(X1 & X2)|X]; [left; rewrite X1; exact CE| right; right; exact X]. }
    assert (OFFIMG : Forall (fun iv : Z * Z => snd iv <= AddrUS.img_lo \/ AddrUS.img_hi <= fst iv) (blk_ivls L3 (LibInvD.def_blks ds) ++ [(ac_lo F, sp)])).
    { eapply Forall_impl; [| exact WIV]. intros iv [(X1 & X2)|(b & Hb & X1 & X2)].
      - right. rewrite X1. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hb) as (R1 & R2 & R3 & R4 & R5).
        destruct R5 as [R5|R5]; [left| right]; lia. }
    assert (BELOWSP : Forall (fun iv : Z * Z => snd iv <= sp) (blk_ivls L3 (LibInvD.def_blks ds) ++ [(ac_lo F, sp)])).
    { eapply Forall_impl; [| exact WIV]. intros iv [(X1 & X2)|(b & Hb & X1 & X2)].
      - rewrite X2. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hb) as (R1 & R2 & R3 & R4 & R5). lia. }
    assert (ERR4 : rw_cells psegsUS m4 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
    { eapply rw_cells_transport; [exact ERR3| exact MU34| exact WM34|]. apply disj_off_imgP; [exact OFFIMG| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (AUX4 : rauxv_ok m4 (ac_ab F)).
    { eapply (rauxv_ok_frame m m4 (ac_ab F) _ AUX3 MU34 WM34).
      eapply Forall_impl; [| exact WIV]. intros iv [(X1 & X2)|(b & Hb & X1 & X2)]; unfold RAUXV_CELL.
      - rewrite X1, X2. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hb) as (R1 & R2 & R3 & R4 & R5). lia. }
    assert (ST4' : stk psegsUS m4 (ac_lo F) (ac_sp F)).
    { apply (stk_merge psegsUS m4 (ac_lo F) sp (ac_sp F)); [exact ST4| |lia].
      apply (stk_transport_disjoint psegsUS _ m m4 sp (ac_sp F) (proj2 (stk_split psegsUS _ _ sp _ ST3 ltac:(lia))) MU34 WM34).
      apply disj_belowP. exact BELOWSP. }
    assert (PR34 : rpres (ac_lb F ++ LA3 ++ LBL3) sp XL m m4).
    { eapply (rpres_of_munch st _ sp (ac_lo F) _ _ m m4 HP3 MU34 WM34); [| exact CE| lia].
      apply Forall_app. split.
      - apply Forall_forall. intros iv Hiv. destruct (blk_ivls_invP _ _ _ Hiv) as (b & blk & Hb & Eb & ->).
        left. intros a Ra. right. exists b, blk. split; [exact Hb|]. split; [exact Eb|]. cbn [fst snd] in Ra. exact Ra.
      - constructor; [right; cbn [fst snd]; lia| constructor]. }
    assert (PR34w : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - SU_DS_FRAME) (lupX (ac_lo F) (ac_sp F) XL) m m4).
    { eapply rpres_weaken; [exact PR34| unfold SU_DS_FRAME; lia| intros b0 Hb0; exact Hb0| intros a Xa; right; exact Xa]. }
    assert (V4 : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rpres_rw_cells; [exact PR34| exact V3| left; unfold SU_V_OFF; lia|]. intros a Ha. apply NXF. unfold SU_V_OFF in Ha. lia. }
    assert (FRM4' : rw_cells psegsUS m4 sp frame).
    { eapply rpres_rw_cells; [exact PR34| exact FRM3| left; lia|]. intros a Ha. apply NXF. lia. }
     
    set (e' := {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := hnv |}).
    set (d5 := sd_h d (set_nthN slot (d_h d) e')).
    assert (HLEN : length (d_h d) = 16%nat) by exact (vw_h_len _ WF3).
    assert (DB' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds').
    { pose proof (BP14 ds bits value (BlkDef.dblk_slot d slot z ds DBLK NTHp)) as BLK'. rewrite ER in BLK'. exact BLK'. }
    assert (ZT5 : ZtInvU.ztinv d5).
    { pose proof (LRZT _ _ _ _ _ LR3) as ZT3. subst d5. rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.ztinv_set; [exact ZT3|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.zt_slot_ok_def_keep;
        [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.ztinv_slot d (N.to_nat slot) ZT3 ltac:(lia)) | rewrite NTH3n; reflexivity | subst e'; reflexivity
        | exact GZH
        | intros D; rewrite NTH3n in D; exact (A_deffU.dho_hpk _ _ ds ds' HPK D) ]. }
    assert (FRAME : forall a, in_block (LibBlkMap.lrems (LibInvD.def_blks ds) (d_blocks d) LBL3) a
                    \/ (in_block (lib_arena LA3) a /\ ~ (pv <= a < pv + 112))
                    \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m4 (wa a) = m (wa a)).
    { intros a Ha.
      destruct Ha as [(k' & Hk' & Rk')|[((k' & Hk' & Rk') & NPV)|HS]].
      - pose proof (lrems_subP _ _ _ _ Hk') as Hk3.
        assert (Hk'L : In k' (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; exact Hk3).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hk'L) as (R1 & R2 & R3 & R4 & R5).
        apply PR34; [lia| right; right; exists k'; split; [exact Hk'L| exact Rk']|].
        intros [Fs|(b0 & blk0 & Hb0 & Hblk0 & R0)].
        + unfold Spec.D17b.DslSpec.LibRepP.fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs.
          apply (blocks_apart_contraP st _ m k' (sp_, A_, t_) a HP3 Hk'L INsbL); [| exact Rk'| cbn; lia].
          intros E. apply (ids_app_apartP LA3 LBL3 (sp_, A_, t_) k' NDAL (In_lib_arena _ _ INsb) Hk3). rewrite E. reflexivity.
        + assert (Hb0L : In blk0 (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; eapply LibBlkMap.bmap_In; exact Hblk0).
          exact (blocks_apart_contraP st _ m k' blk0 a HP3 Hk'L Hb0L (lrems_apartP _ _ _ _ _ _ LREL3 ND3 NDL3 Hk' Hb0 Hblk0) Rk' R0).
      - assert (Hk'L : In k' (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arena _ _ Hk')).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hk'L) as (R1 & R2 & R3 & R4 & R5).
        apply PR34; [lia| right; right; exists k'; split; [exact Hk'L| exact Rk']|].
        intros [Fs|(b0 & blk0 & Hb0 & Hblk0 & R0)].
        + unfold Spec.D17b.DslSpec.LibRepP.fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs. exact (NPV Fs).
        + assert (Hb3 : In blk0 LBL3) by (eapply LibBlkMap.bmap_In; exact Hblk0).
          assert (Hb0L : In blk0 (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; exact Hb3).
          exact (blocks_apart_contraP st _ m k' blk0 a HP3 Hk'L Hb0L
                   (ids_app_apartP LA3 LBL3 k' blk0 NDAL (In_lib_arena _ _ Hk') Hb3) Rk' R0).
      - apply PR34; [unfold PDSL_STATICS in *; lia| right; left; split; [unfold PDSL_STATICS in *; lia|]|].
        + unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PDSL_STATICS in *; lia.
        + intros X. pose proof (XH a X). unfold PDSL_STATICS in *. lia. }
    assert (FPAPART : forall a b k, In b (LibInvD.def_blks ds') -> LibBlkMap.bmap (d_blocks d5) LBL3 b = Some k ->
              blk_addr k <= a < blk_addr k + blk_size k ->
              ~ in_block (LibBlkMap.lrems (LibInvD.def_blks ds) (d_blocks d) LBL3) a /\ ~ in_block (lib_arena LA3) a
              /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
    { intros a b k Hb Ek Ra. rewrite EBLK in Hb.
      assert (Hk3 : In k LBL3) by (eapply LibBlkMap.bmap_In; exact Ek).
      assert (HkL : In k (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; exact Hk3).
      split; [| split].
      - intros (k' & Hk' & Rk').
        assert (Hk'L : In k' (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; exact (lrems_subP _ _ _ _ Hk')).
        exact (blocks_apart_contraP st _ m k' k a HP3 Hk'L HkL (lrems_apartP _ _ _ _ _ _ LREL3 ND3 NDL3 Hk' Hb Ek) Rk' Ra).
      - intros (k' & Hk' & Rk').
        assert (Hk'L : In k' (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arena _ _ Hk')).
        exact (blocks_apart_contraP st _ m k' k a HP3 Hk'L HkL (ids_app_apartP LA3 LBL3 k' k NDAL (In_lib_arena _ _ Hk') Hk3) Rk' Ra).
      - intros HS. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 HkL) as (R1 & R2 & R3 & R4 & R5).
        unfold PDSL_STATICS in *. lia. }
    assert (PERM5 : Permutation (map fst (d_blocks d5)) (LibInvD.slots_blks (d_h d5))).
    { subst d5. cbn [sd_h d_blocks d_h].
      pose proof (LibInvD.slots_blks_set_nthN (d_h d) slot e' ltac:(rewrite HLEN; lia)) as P.
      rewrite NTH3 in P. cbn [h_p LibInvD.obj_blks] in P. subst e'. cbn [h_p LibInvD.obj_blks] in P. rewrite EBLK in P.
      apply Permutation_app_inv_r in P. eapply Permutation_trans; [exact PERM3| apply Permutation_sym; exact P]. }
    assert (LRX4 : librep m4 d5 (pws c) LA3 LBL3).
    { apply (CLOSE m4 d5 LBL3 z ds' (DslZlibS.zt_sys (d_t d)) (DslZlibS.zt_errno (d_t d)) [] [] []).
      - subst d5 e'. cbn [sd_h d_h]. rewrite NTH3. reflexivity.
      - subst d5. cbn [sd_h d_t]. destruct (d_t d); reflexivity.
      - subst d5. reflexivity.
      - intros x Hx; destruct Hx.
      - subst d5. reflexivity.
      - reflexivity.
      - exact I.
      - exact ND3.
      - subst d5. exact ND3.
      - exact PERM5.
      - exact ZT5.
      - exact DB'.
      - subst d5. exact SREP4.
      - exact FRAME.
      - exact FPAPART. }
     
    assert (HNR : 0 <= hnv < 2^64).
    { pose proof (vw_h _ (di_wf _ DI3)) as VH. rewrite Forall_forall in VH.
      assert (INs : In (nth (N.to_nat slot) (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite HLEN; lia).
      rewrite NTH3n in INs. pose proof (VH _ INs) as X. cbn in X. lia. }
    assert (DI5 : dinv d5) by (subst d5 e'; apply hstore_dinvP; [exact DI3| reflexivity| unfold K_DEF; lia| exact HNR]).
    assert (WF5 : vm_wf d5) by exact (di_wf _ DI5).
    assert (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c).
    { pose proof REL3 as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      subst d5. unfold vm_rel. cbn -[zlength set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. eapply hs_rel_same_sP; [exact HSR| rewrite HLEN; exact SLT'| exact NTH3n| reflexivity| reflexivity|].
      intros pv0 R0 Hp. subst e'. cbn [h_p] in Hp |- *. apply LRHS. split; [exact (LRHN _ _ Hp)| lia]. }
    assert (MC5 : MemInvSUc librep hp F d5 st m4 c).
    { eapply (minvc_close_supd librep hp F d d5 st m m4 XL c c LA3 LBL3);
        [ exact V3 | exact REL3 | exact WF3 | exact CH3 | exact SCR3 | exact HP3 | exact AEF3 | exact PAY3 | exact CFG3 | exact IB13
        | exact IB23 | exact IB33 | exact UP3 | exact UR3 | exact SO3 | exact SYS3 | exact SB3 | exact AOK | exact PR34w | exact XDOM
        | exact MI4 | exact ST4' | exact HP4 | exact CB3 | exact ERR4 | exact AUX4 | exact LRX4 | exact V4 | exact REL5 | exact WF5
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | (try (lazymatch goal with |- _ /\ _ => split; [| exact ASTRm] end); intros i0 g0 Hi0 Hg0; unfold d5 in Hg0 |- *; cbn [d_h d_steps sd_h] in Hg0 |- *;
           rewrite nthN_nth, set_nthN_set_nth in Hg0;
           assert (CSL : forall (A0 : Type) (l0 : list A0) (i1 j1 : nat) (v0 w0 : A0),
                     nth j1 (set_nth i1 l0 v0) w0 = v0 \/ nth j1 (set_nth i1 l0 v0) w0 = nth j1 l0 w0)
             by (intros A0 l0; induction l0 as [|x0 l0 IH0]; intros [|i1] [|j1] v0 w0; cbn;
                 first [right; reflexivity | left; reflexivity | apply IH0]);
           destruct (CSL _ (d_h d) (N.to_nat slot) (N.to_nat i0) e' h_empty) as [E0|E0]; rewrite E0 in Hg0;
           [ subst e'; cbn [h_p] in Hg0; discriminate Hg0 | rewrite <- nthN_nth in Hg0; exact (GZ3 i0 g0 Hi0 Hg0) ]) ]. }
    assert (PR34U : presSU F (winVSU F) m m4)
      by exact (presVS_of_rpresP F st LA3 LBL3 XL m m4 sp HP3 AOK XDOM ltac:(unfold SU_DS_FRAME; lia) XH PR34).
     
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc4, m4.
    split; [reflexivity|]. split; [exact FRM4|]. split; [exact RCR|].
    split; [exact MC5|]. split; [exact DI5|]. split; [exact PR34U| exact FRM4'].
  Qed.
End DprimeSiteOSUProof.
