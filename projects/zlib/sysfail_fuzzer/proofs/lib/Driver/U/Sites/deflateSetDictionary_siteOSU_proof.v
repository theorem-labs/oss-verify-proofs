(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate Api14 DeflateHpk.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_pieces.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require A6_bk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZArmsDef2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU ZdHdrpApiU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_minv PA_supd ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require Import blk_setdict14_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import deflateSetDictionary_siteOSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma bytes_le_to_Z_of_le : forall n z, bytes_le_to_Z (Z_to_le_bytes n z) = z mod 2 ^ (8 * Z.of_nat n).
Proof.
  induction n as [|n IH]; intros z.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. change (8 * Z.of_nat 0) with 0. rewrite Z.pow_0_r, Z.mod_1_r. reflexivity.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. rewrite IH.
    rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
    assert (P : 0 < 2 ^ (8 * Z.of_nat n)) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.mod_pos_bound z 256 ltac:(lia)) as M1.
    pose proof (Z.mod_pos_bound (Z.shiftr z 8) (2 ^ (8 * Z.of_nat n)) P) as M2.
    rewrite lor_shiftl8_add by lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
    rewrite Z.rem_mul_r by lia. reflexivity.
Qed.
Lemma rw_cells_C8_lit_eq : forall m A x y, rw_cells psegsUS m A [C8 (Z_to_bv 64 x)] -> rw_cells psegsUS m A [C8 (Z_to_bv 64 y)] ->
  0 <= x < 2^64 -> 0 <= y < 2^64 -> x = y.
Proof.
  intros m A x y H1 H2 Rx Ry.
  pose proof (rw_cells_bytes_at _ _ _ _ H1) as (_ & _ & B1). pose proof (rw_cells_bytes_at _ _ _ _ H2) as (_ & _ & B2).
  cbn [cells_bytes cbytes] in B1, B2. rewrite app_nil_r in B1, B2.
  assert (E : le8 (Z_to_bv 64 x) = le8 (Z_to_bv 64 y)).
  { apply nth_error_ext. intros k. destruct (Nat.lt_ge_cases k 8) as [Hk|Hk].
    - rewrite <- (B1 k ltac:(rewrite length_le8; exact Hk)), <- (B2 k ltac:(rewrite length_le8; exact Hk)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 (Z_to_bv 64 x)) k)) by (rewrite length_le8; exact Hk).
      rewrite (proj2 (nth_error_None (le8 (Z_to_bv 64 y)) k)) by (rewrite length_le8; exact Hk). reflexivity. }
  apply (f_equal bytes_le_to_Z) in E. unfold le8, word_to_le_bytes in E. rewrite !bytes_le_to_Z_of_le in E.
  rewrite !unsigned_lit in E by lia. change (8 * Z.of_nat 8) with 64 in E. rewrite !Z.mod_small in E by lia. exact E.
Qed.
Lemma hstore_dinv : forall (d : DS) i kind (o' : DslZlibS.zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply SpinePure.dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.
 
Lemma hs_rel_same_s : forall (hp : option DslZlibS.zobj -> Z -> Prop) hs cs i e e',
  hs_rel hp hs cs -> (i < length hs)%nat -> nth i hs h_empty = e ->
  h_kind e' = h_kind e -> h_n e' = h_n e -> (forall pv, 0 <= pv < 2^64 -> hp (h_p e) pv -> hp (h_p e') pv) ->
  hs_rel hp (set_nth i hs e') cs.
Proof.
  induction hs as [|x hs IH]; intros [|y cs] [|i] e e' R Hi E EK EN EP; cbn in R, Hi |- *; try contradiction; try lia.
  - destruct R as [R1 R']. subst e. split; [| exact R']. destruct y as [[k p] n]. cbn in R1 |- *. rewrite EK, EN.
    destruct R1 as (R1 & R2 & R3 & R4). split; [exact R1|]. split; [exact (EP p R3 R2)|]. split; [exact R3| exact R4].
  - destruct R as [R1 R']. split; [exact R1|]. eapply IH; eauto. lia.
Qed.
Lemma blk_ivls_forallO : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (blk_addr blk, blk_addr blk + blk_size blk)) -> Forall P (blk_ivls L ids).
Proof.
  intros L ids P. unfold blk_ivls. induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [eapply H; [left; reflexivity| exact E]| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. eapply H; [right; exact Hb'| exact E'].
Qed.
Lemma disj_off_img6 : forall (W : list (Z * Z)) A n, Forall (fun iv : Z * Z => snd iv <= AddrUS.img_lo \/ AddrUS.img_hi <= fst iv) W ->
  AddrUS.img_lo <= A -> A + n <= AddrUS.img_hi -> disjoint_from W A n.
Proof.
  induction W as [|[l h] W IH]; cbn; intros A n HF H1 H2; [exact I|]. inversion HF as [|? ? F1 F2]; subst. cbn [fst snd] in F1.
  split; [lia| apply IH; assumption].
Qed.
Lemma blk_ivls_inv : forall L ids iv, In iv (blk_ivls L ids) ->
  exists b blk, In b ids /\ L b = Some blk /\ iv = (blk_addr blk, blk_addr blk + blk_size blk).
Proof.
  intros L ids iv H. unfold blk_ivls in H. apply in_flat_map in H. destruct H as (b & Hb & Hi).
  destruct (L b) as [blk|] eqn:E; [| destruct Hi]. destruct Hi as [<-|[]]. exists b, blk. auto.
Qed.

 
Lemma ids_app_apart : forall (L1 L2 : list block) b1 b2, List.NoDup (map blk_id (L1 ++ L2)) -> In b1 L1 -> In b2 L2 ->
  blk_id b1 <> blk_id b2.
Proof.
  induction L1 as [|x L1 IH]; intros L2 b1 b2 ND H1 H2 E; [destruct H1|]. cbn in ND. inversion ND as [|y l NI ND']; subst.
  destruct H1 as [<-|H1].
  - apply NI. rewrite E, map_app. apply in_or_app. right. apply in_map. exact H2.
  - exact (IH L2 b1 b2 ND' H1 H2 E).
Qed.
Lemma lrem_sub : forall b bl LBL k, In k (LibBlkMap.lrem b bl LBL) -> In k LBL.
Proof.
  induction bl as [|[b' pn] bl IH]; intros [|blk LBL] k H; cbn in H; try exact H.
  destruct (b' =? b)%N; [right; exact H| destruct H as [<-|H]; [left; reflexivity| right; eapply IH; exact H]].
Qed.
Lemma lrems_sub : forall F bl LBL k, In k (LibBlkMap.lrems F bl LBL) -> In k LBL.
Proof.
  induction F as [|b F IH]; intros bl LBL k H; cbn in H; [exact H|]. apply (lrem_sub b bl LBL k). exact (IH _ _ _ H).
Qed.
Lemma nodup_ids_lrem : forall b bl LBL, LibBlkMap.lbl_rel bl LBL -> List.NoDup (map blk_id LBL) ->
  List.NoDup (map blk_id (LibBlkMap.lrem b bl LBL)).
Proof.
  intros b bl LBL Hr ND. destruct (LibBlkMap.bmap bl LBL b) as [blk|] eqn:E.
  - pose proof (LibBlkMap.lrem_perm b bl LBL blk Hr E) as P. apply (Permutation_map blk_id) in P.
    pose proof (Permutation_NoDup (Permutation_sym P) ND) as ND2. cbn in ND2. inversion ND2; assumption.
  - rewrite (LibBlkMap.lrem_none b bl LBL Hr E). exact ND.
Qed.
Lemma lrems_apart : forall F bl LBL k' b k, LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) ->
  List.NoDup (map blk_id LBL) -> In k' (LibBlkMap.lrems F bl LBL) -> In b F -> LibBlkMap.bmap bl LBL b = Some k ->
  blk_id k' <> blk_id k.
Proof.
  induction F as [|b0 F IH]; intros bl LBL k' b k Hr ND NDL Hk' HbF E; [destruct HbF|]. cbn in Hk'.
  destruct (N.eq_dec b0 b) as [->|NE].
  - pose proof (LibBlkMap.lrem_perm b bl LBL k Hr E) as P. apply (Permutation_map blk_id) in P.
    pose proof (Permutation_NoDup (Permutation_sym P) NDL) as ND2. cbn in ND2. inversion ND2 as [|x l NI ND3]; subst.
    intros EQ. apply NI. rewrite <- EQ. apply in_map. exact (lrems_sub F _ _ k' Hk').
  - destruct HbF as [HbF|HbF]; [exact (False_ind _ (NE HbF))|].
    apply (IH (LibBlkMap.brem b0 bl) (LibBlkMap.lrem b0 bl LBL) k' b k (LibBlkMap.lrem_brem_rel _ _ _ Hr)
             (LibBlkMap.NoDup_brem _ _ ND) (nodup_ids_lrem _ _ _ Hr NDL) Hk' HbF).
    rewrite LibBlkMap.brem_remove. rewrite (LibBlkMap.bmap_rem b0 bl LBL b ND (not_eq_sym NE) Hr). exact E.
Qed.


 
Lemma disj_below : forall (W : list (Z * Z)) A n, Forall (fun iv : Z * Z => snd iv <= A) W -> disjoint_from W A n.
Proof.
  induction W as [|[l h] W IH]; cbn; intros A n HF; [exact I|]. inversion HF as [|? ? F1 F2]; subst. cbn [fst snd] in F1.
  split; [lia| apply IH; assumption].
Qed.
 
Lemma blocks_apart_contra {rc : runConstT} : forall st L m b1 b2 a, RHEAP st L m -> In b1 L -> In b2 L -> blk_id b1 <> blk_id b2 ->
  blk_addr b1 <= a < blk_addr b1 + blk_size b1 -> blk_addr b2 <= a < blk_addr b2 + blk_size b2 -> False.
Proof. intros st L m b1 b2 a HP H1 H2 NE R1 R2. pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP H1 H2 NE). lia. Qed.

Section DSetDictSiteSUProof.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Hypothesis LRSD : LR_SLOT_DEF_lawSU librep srep_def.
  Hypothesis LRBK : LR_BLKS_lawSU librep.
  Hypothesis LRZT : LR_ZTINV_lawSU librep.
  Hypothesis LRHS : LR_HP_SOME_lawSU hp.
  Hypothesis LRHN : LR_HP_NZ_lawSU hp.
  Hypothesis LRZS : LR_ZSTRM_lawSU librep.
  Hypothesis ZD2 : zd_lib2DU srep_def trep.
  Hypothesis SADL : SREP_DEF_ADLER_SU srep_def.
  Hypothesis SRDI : SREP_DEF_RDI_SU srep_def.
  Hypothesis B14 : blk_setdict14_r2_stmt.

   
  Lemma xl_not_LB : forall st LB LA LBL m XL b a, RHEAP st (LB ++ LA ++ LBL) m -> libdom LA LBL XL -> In b LB ->
    blk_addr b <= a < blk_addr b + blk_size b -> ~ XL a.
  Proof.
    intros st LB LA LBL m XL b a HP XLH Hb Ha Xa. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    destruct (XLH a Xa) as [(b2 & Hb2 & Hr2)|(b2 & Hb2 & Hr2)].
    - assert (In2 : In b2 (LA ++ LBL)) by (apply in_or_app; right; exact Hb2).
      apply (blocks_apart_contra st _ m b b2 a HP ltac:(apply in_or_app; left; exact Hb) ltac:(apply in_or_app; right; exact In2)
               (ids_app_apart LB (LA ++ LBL) b b2 ND Hb In2) Ha). lia.
    - assert (In2 : In b2 (LA ++ LBL)) by (apply in_or_app; left; exact (In_lib_arena _ _ Hb2)).
      apply (blocks_apart_contra st _ m b b2 a HP ltac:(apply in_or_app; left; exact Hb) ltac:(apply in_or_app; right; exact In2)
               (ids_app_apart LB (LA ++ LBL) b b2 ND Hb In2) Ha). lia.
  Qed.

   
  Lemma presVS_of_rpres : forall F st LA LBL XL m m' sp,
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
      exact (xl_not_LB st (ac_lb F) LA LBL m XL b a HP XLH Hb Hr).
    - apply PR; [exact Ha| right; left; split; [lia| intros R; apply NU; right; left; exact R]|].
      intros X. pose proof (XH a X). lia.
  Qed.

  Lemma dsd_body : deflateSetDictionary_siteOSU_body librep hp.
  Proof.
    unfold deflateSetDictionary_siteOSU_body.
    intros F sp d st m c slot hnv z ds dp dc frame x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 FR fc AOK MC3 FRM3 FRB SP16 SPL DEP DI3 DBLK SLT NTH3 SDp IBY IBOK ILEN RAE FRM2.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, DSD_DEPTH_SU, SU_DS_FRAME in *.
    pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & CB3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23
                       & IB33 & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GZ3).
    lazymatch type of GZ3 with _ /\ _ => destruct GZ3 as [GZ3 ASTRm3] | _ => idtac end.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as NDL.
    assert (NDAL : List.NoDup (map blk_id (LA3 ++ LBL3))) by (pose proof NDL as N0; rewrite map_app in N0; apply NoDup_app_remove_l in N0; exact N0).
    assert (NDL3 : List.NoDup (map blk_id LBL3)) by (pose proof NDAL as N0; rewrite map_app in N0; apply NoDup_app_remove_l in N0; exact N0).
     
    pose proof SCR3 as (T13 & T23 & T33 & T43 & LA0' & p1' & p2' & p3' & p4' & A1' & A2' & A3 & A4' & j1' & j2' & j3' & ELA3 & SCC3 & J13 & J23 & J33).
    pose proof (proj1 (Malloc_ifaceP.rw_cells_app psegsUS _ _ [_; _] _) SCC3) as [_ SCC34']. cbn [cells_size csize Nat.add] in SCC34'.
    pose proof (proj1 (Malloc_ifaceP.rw_cells_app psegsUS _ _ [_] _) SCC34') as [SD24' _]. cbn [cells_size csize Nat.add] in SD24'.
    replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24' by lia.
    clear SCC34'.
    assert (IN3L' : In (p3', A3, 32784) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN3L') as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
    pose proof IBY as (DP0 & DP1 & _). rewrite to_bytes_length in DP1.
    assert (EDP : dp mod 2^64 = A3 + 16).
    { unfold wz in SDp. rewrite <- Z_to_bv_mod64' in SDp. change 18446744073709551616 with (2^64) in SDp.
      apply (rw_cells_C8_lit_eq _ _ _ _ SDp SD24'); [apply Z.mod_pos_bound; lia| clear - Z1 Z4 AH; lia]. }
    assert (EDP' : dp = A3 + 16).
    { destruct (Z.eq_dec dp (2^64)) as [E|NE]; [subst dp; rewrite Z.mod_same in EDP by lia; clear - EDP Z1; lia|].
      rewrite Z.mod_small in EDP by lia. exact EDP. }
    subst dp. clear EDP.
    assert (TL3 : In (p3', A3, 32784) (scr_tail LA3)).
    { (unfold scr_tail; rewrite ELA3, length_app; cbn [length]; replace (length LA0' + 4 - 3)%nat with (length LA0' + 1)%nat by lia;
      rewrite skipn_app, skipn_all2 by lia; replace (length LA0' + 1 - length LA0')%nat with 1%nat by lia; cbn; tauto). }
    set (nst := zlength dc) in *.
    assert (NR : 0 <= nst <= 32768) by (subst nst; pose proof (Printf_pieces.zlength_nonneg' dc); cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia).
     
    assert (NTHp : h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite NTH3; reflexivity).
    destruct (LRSD m d (pws c) LA3 LBL3 slot z ds LR3 SLT NTHp (ex_intro _ st (ex_intro _ (ac_lb F) HP3))) as (HA3 & SREP3 & CLOSE).
    set (pv := nthN slot (pws c) 0) in *.
    destruct (LRZS m d (pws c) LA3 LBL3 slot (ZO_def z ds) LR3 SLT NTHp (or_introl (ex_intro _ z (ex_intro _ ds eq_refl))))
      as (sp_ & A_ & t_ & INsb & EPV & SBT).
    assert (INsbL : In (sp_, A_, t_) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arena _ _ INsb)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 INsbL) as (QB1 & QB2 & QB3 & QB4 & QB5). cbn in QB1, QB2, QB3, QB4, QB5.
    assert (PVP : 0 < pv < 2^64) by lia.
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
     
    assert (DAP : forall a, A3 + 16 - 1 <= a < A3 + 16 + nst -> ~ XL a).
    { intros a Ha Xa. destruct (XDOM a Xa) as [(b & Hb & Hr)|(b & Hb & Hr)].
      - assert (NEb : b <> (p3', A3, 32784)) by (intros ->; exact (lbl_not_tail st (ac_lb F) LA3 LBL3 m _ HP3 Hb TL3)).
        assert (Hb' : In b (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
        apply (blocks_apart_contra st _ m b (p3', A3, 32784) a HP3 Hb' IN3L' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.ids_apart_vals _ _ _ NDL Hb' IN3L' NEb) Hr). cbn. lia.
      - assert (NEb : b <> (p3', A3, 32784)) by (intros ->; exact (lib_arena_not_tail st (ac_lb F) LA3 LBL3 m _ HP3 Hb TL3)).
        assert (Hb' : In b (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arena _ _ Hb)).
        apply (blocks_apart_contra st _ m b (p3', A3, 32784) a HP3 Hb' IN3L' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.ids_apart_vals _ _ _ NDL Hb' IN3L' NEb)); [lia| cbn; lia]. }
     
    destruct (Api14.deflateSetDictionary14_m ds (mkZCall [] 0 z) dc) as [ds' zr] eqn:ER.
    assert (K14 : LibInvD.def_blks ds' = LibInvD.def_blks ds /\ ds_gzhead ds' = ds_gzhead ds /\ DeflateHpk.hpk ds' = DeflateHpk.hpk ds).
    { unfold Api14.deflateSetDictionary14_m in ER.
      revert ER. lazymatch goal with |- (if ?cnd then _ else _) = _ -> _ => destruct cnd end; intros ER.
      - injection ER as <- _. split; [reflexivity|]. split; [reflexivity| exact (ZdHdrpApiU.hpk_set_strm ds _)].
      - split; [exact (ZArmsDef2.def_blks_of_bk _ _ (A6_bk.setdict_bk _ _ _ _ _ ER))|]. split; [exact (ZtKeepD.dsetdict_gzhead _ _ _ _ _ ER)|].
        lazymatch type of ER with Deflate.deflateSetDictionary_m ?a ?b ?c = _ =>
          pose proof (ZdHdrpApiU.hpk_setdict a b c) as W end; rewrite ER in W; exact W. }
    pose proof (proj1 K14) as EBLK.
     
    assert (USP : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; lia).
    assert (ZDPRE : zd_pre m (ac_lo F) (Z_to_bv 64 sp) x1 fc).
    { unfold zd_pre. rewrite USP. split; [exact MEMI3|]. split; [exact (proj1 (stk_split psegsUS _ _ sp _ ST3 ltac:(lia)))|].
      split; [unfold ZdStmtDU.ZD_STACK_U; lia|]. split; [exact SP16|]. split; [exact RAE| exact FRM2]. }
    assert (SIV3 : Forall (fun iv : Z * Z => 0 <= fst iv /\ snd iv <= ATOP /\ (snd iv <= AddrUS.img_lo \/ AddrUS.img_hi <= fst iv))
                     (strm_ivls L3 pv ds)).
    { unfold strm_ivls. constructor.
      + cbn [fst snd]. unfold ZdStmtDU.ZSTRM_SIZE. lia.
      + apply blk_ivls_forallO. intros b blk Hb E.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 ltac:(apply in_or_app; right; apply in_or_app; right; eapply LibBlkMap.bmap_In; exact E)) as (R1 & R2 & R3 & R4 & R5).
        cbn [fst snd]. lia. }
    assert (SAP : stk_apart L3 pv ds (ac_lo F) (Z_to_bv 64 sp)).
    { unfold stk_apart. rewrite USP. eapply Forall_impl; [| exact SIV3]. intros [l h] (H1 & H2 & H3). cbn [fst snd] in *. right. lia. }
    unfold wz.
    eapply evt_cut.
    { eapply (zd2_setdict _ _ ZD2 L3 HA3 m FR fc _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ (ac_lo F) pv (A3 + 16) dc z ds);
        [ exact SREP3 | exact ZDPRE | exact SAP
        | exact CE
        | pose proof (Forall_inv SIV3) as H0; cbn [fst snd] in H0; unfold ZdStmtDU.ZSTRM_SIZE in H0; lia
        | rewrite USP; lia
        | pose proof (Forall_inv SIV3) as H0; cbn [fst snd] in H0; unfold ZdStmtDU.ZSTRM_SIZE in *; lia
        | exact IBY | exact IBOK | fold nst; lia
        | lia
        | fold nst; lia
        | intros a Ha; pose proof (DAP a Ha) as NX; split; intros X; apply NX; [left; exact X| right; exact X] ]. }
    intros ms4 PO4. rewrite ER in PO4. cbn beta iota in PO4.
    destruct PO4 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc4 & m4 & -> & FRM4 & RCR & MU34 & WM34 & MI4 & ST4 & SREP4).
    rewrite USP in MU34, ST4.
    apply evt_done. cbv beta iota. unfold dsetdict_postOSU.
     
    pose proof NTH3 as NTH3n. rewrite nthN_nth in NTH3n.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (WIV : Forall (fun iv : Z * Z => (fst iv = ac_lo F /\ snd iv = sp)
                    \/ (exists b, In b (ac_lb F ++ LA3 ++ LBL3) /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b))
                  (strm_ivls L3 pv ds ++ [(ac_lo F, sp)])).
    { apply Forall_app. split.
      - unfold strm_ivls. constructor.
        + right. exists (sp_, A_, t_). split; [exact INsbL|]. cbn. unfold ZdStmtDU.ZSTRM_SIZE. lia.
        + apply Forall_forall. intros iv Hiv. destruct (blk_ivls_inv _ _ _ Hiv) as (b & blk & Hb & Eb & ->).
          right. exists blk. split; [apply in_or_app; right; apply in_or_app; right; eapply LibBlkMap.bmap_In; exact Eb| cbn [fst snd]; lia].
      - constructor; [left; cbn [fst snd]; split; reflexivity| constructor]. }
    assert (HP4 : RHEAP st (ac_lb F ++ LA3 ++ LBL3) m4).
    { eapply (RMalloc_ifaceP.RHEAP_frame_proof st _ m m4 _ HP3 MU34 WM34).
      eapply Forall_impl; [| exact WIV]. intros iv [(X1 & X2)|X]; [left; rewrite X1; exact CE| right; right; exact X]. }
    assert (OFFIMG : Forall (fun iv : Z * Z => snd iv <= AddrUS.img_lo \/ AddrUS.img_hi <= fst iv) (strm_ivls L3 pv ds ++ [(ac_lo F, sp)])).
    { eapply Forall_impl; [| exact WIV]. intros iv [(X1 & X2)|(b & Hb & X1 & X2)].
      - right. rewrite X1. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hb) as (R1 & R2 & R3 & R4 & R5).
        destruct R5 as [R5|R5]; [left| right]; lia. }
    assert (BELOWSP : Forall (fun iv : Z * Z => snd iv <= sp) (strm_ivls L3 pv ds ++ [(ac_lo F, sp)])).
    { eapply Forall_impl; [| exact WIV]. intros iv [(X1 & X2)|(b & Hb & X1 & X2)].
      - rewrite X2. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hb) as (R1 & R2 & R3 & R4 & R5). lia. }
    assert (ERR4 : rw_cells psegsUS m4 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
    { eapply rw_cells_transport; [exact ERR3| exact MU34| exact WM34|]. apply disj_off_img6; [exact OFFIMG| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (AUX4 : rauxv_ok m4 (ac_ab F)).
    { eapply (rauxv_ok_frame m m4 (ac_ab F) _ AUX3 MU34 WM34).
      eapply Forall_impl; [| exact WIV]. intros iv [(X1 & X2)|(b & Hb & X1 & X2)]; unfold RAUXV_CELL.
      - rewrite X1, X2. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hb) as (R1 & R2 & R3 & R4 & R5). lia. }
    assert (ST4' : stk psegsUS m4 (ac_lo F) (ac_sp F)).
    { apply (stk_merge psegsUS m4 (ac_lo F) sp (ac_sp F)); [exact ST4| |lia].
      apply (stk_transport_disjoint psegsUS _ m m4 sp (ac_sp F) (proj2 (stk_split psegsUS _ _ sp _ ST3 ltac:(lia))) MU34 WM34).
      apply disj_below. exact BELOWSP. }
    assert (PR34 : rpres (ac_lb F ++ LA3 ++ LBL3) sp XL m m4).
    { eapply (rpres_of_munch st _ sp (ac_lo F) _ _ m m4 HP3 MU34 WM34); [| exact CE| lia].
      apply Forall_app. split.
      - unfold strm_ivls. constructor.
        + left. intros a Ra. left. unfold Spec.D17b.DslSpec.LibRepP.fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. cbn [fst snd] in Ra. unfold ZdStmtDU.ZSTRM_SIZE in Ra. lia.
        + apply Forall_forall. intros iv Hiv. destruct (blk_ivls_inv _ _ _ Hiv) as (b & blk & Hb & Eb & ->).
          left. intros a Ra. right. exists b, blk. split; [exact Hb|]. split; [exact Eb|]. cbn [fst snd] in Ra. exact Ra.
      - constructor; [right; cbn [fst snd]; lia| constructor]. }
    assert (PR34w : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F - SU_DS_FRAME) (lupX (ac_lo F) (ac_sp F) XL) m m4).
    { eapply rpres_weaken; [exact PR34| unfold SU_DS_FRAME; lia| intros b0 Hb0; exact Hb0| intros a Xa; right; exact Xa]. }
    assert (V4 : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rpres_rw_cells; [exact PR34| exact V3| left; unfold SU_V_OFF; lia|]. intros a Ha. apply NXF. unfold SU_V_OFF in Ha. lia. }
    assert (FRM4' : rw_cells psegsUS m4 sp frame).
    { eapply rpres_rw_cells; [exact PR34| exact FRM3| left; lia|]. intros a Ha. apply NXF. lia. }
     
    set (e' := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |}).
    set (d5 := sd_h d (set_nthN slot (d_h d) e')).
    assert (HLEN : length (d_h d) = 16%nat) by exact (vw_h_len _ WF3).
    assert (DB' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds').
    { pose proof (B14 ds z (mkZCall [] 0 z) dc (SRDI _ _ _ _ _ _ SREP3) (DBLK slot z ds NTHp)) as BLK'. rewrite ER in BLK'. exact BLK'. }
    assert (ZT5 : ZtInvU.ztinv d5).
    { pose proof (LRZT _ _ _ _ _ LR3) as ZT3. subst d5. rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.ztinv_set; [exact ZT3|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.zt_slot_ok_def_keep;
        [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.ztinv_slot d (N.to_nat slot) ZT3 ltac:(lia)) | rewrite NTH3n; reflexivity | subst e'; reflexivity
        | exact (proj1 (proj2 K14))
        | intros D; rewrite NTH3n in D; exact (A_deffU.dho_hpk _ _ ds ds' (proj2 (proj2 K14)) D) ]. }
    assert (FRAME : forall a, in_block (LibBlkMap.lrems (LibInvD.def_blks ds) (d_blocks d) LBL3) a
                    \/ (in_block (lib_arena LA3) a /\ ~ (pv <= a < pv + 112))
                    \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m4 (wa a) = m (wa a)).
    { intros a Ha.
      destruct Ha as [(k' & Hk' & Rk')|[((k' & Hk' & Rk') & NPV)|HS]].
      - pose proof (LibBlkMap.lbl_rel_rems (LibInvD.def_blks ds) _ _ LREL3) as _.
        pose proof (lrems_sub _ _ _ _ Hk') as Hk3.
        assert (Hk'L : In k' (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; exact Hk3).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hk'L) as (R1 & R2 & R3 & R4 & R5).
        apply PR34; [lia| right; right; exists k'; split; [exact Hk'L| exact Rk']|].
        intros [Fs|(b0 & blk0 & Hb0 & Hblk0 & R0)].
        + unfold Spec.D17b.DslSpec.LibRepP.fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs.
          apply (blocks_apart_contra st _ m k' (sp_, A_, t_) a HP3 Hk'L INsbL); [| exact Rk'| cbn; lia].
          intros E. apply (ids_app_apart LA3 LBL3 (sp_, A_, t_) k' NDAL (In_lib_arena _ _ INsb) Hk3). rewrite E. reflexivity.
        + assert (Hb0L : In blk0 (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; eapply LibBlkMap.bmap_In; exact Hblk0).
          exact (blocks_apart_contra st _ m k' blk0 a HP3 Hk'L Hb0L (lrems_apart _ _ _ _ _ _ LREL3 ND3 NDL3 Hk' Hb0 Hblk0) Rk' R0).
      - assert (Hk'L : In k' (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arena _ _ Hk')).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hk'L) as (R1 & R2 & R3 & R4 & R5).
        apply PR34; [lia| right; right; exists k'; split; [exact Hk'L| exact Rk']|].
        intros [Fs|(b0 & blk0 & Hb0 & Hblk0 & R0)].
        + unfold Spec.D17b.DslSpec.LibRepP.fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs. exact (NPV Fs).
        + assert (Hb3 : In blk0 LBL3) by (eapply LibBlkMap.bmap_In; exact Hblk0).
          assert (Hb0L : In blk0 (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; exact Hb3).
          exact (blocks_apart_contra st _ m k' blk0 a HP3 Hk'L Hb0L
                   (ids_app_apart LA3 LBL3 k' blk0 NDAL (In_lib_arena _ _ Hk') Hb3) Rk' R0).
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
        assert (Hk'L : In k' (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; exact (lrems_sub _ _ _ _ Hk')).
        exact (blocks_apart_contra st _ m k' k a HP3 Hk'L HkL (lrems_apart _ _ _ _ _ _ LREL3 ND3 NDL3 Hk' Hb Ek) Rk' Ra).
      - intros (k' & Hk' & Rk').
        assert (Hk'L : In k' (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arena _ _ Hk')).
        exact (blocks_apart_contra st _ m k' k a HP3 Hk'L HkL (ids_app_apart LA3 LBL3 k' k NDAL (In_lib_arena _ _ Hk') Hk3) Rk' Ra).
      - intros HS. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 HkL) as (R1 & R2 & R3 & R4 & R5).
        unfold PDSL_STATICS in *. lia. }
    assert (PERM5 : Permutation (map fst (d_blocks d5)) (LibInvD.slots_blks (d_h d5))).
    { subst d5. cbn [sd_h d_blocks d_h].
      pose proof (LibInvD.slots_blks_set_nthN (d_h d) slot e' ltac:(rewrite HLEN; lia)) as P.
      rewrite NTH3 in P. cbn [h_p LibInvD.obj_blks] in P. subst e'. cbn [h_p LibInvD.obj_blks] in P. rewrite EBLK in P.
      apply Permutation_app_inv_r in P. eapply Permutation_trans; [exact PERM3| apply Permutation_sym; exact P]. }
    assert (LRX4 : librep m4 d5 (pws c) LA3 LBL3).
    { apply (CLOSE m4 d5 LBL3 (zr_strm zr) ds' (DslZlibS.zt_sys (d_t d)) (DslZlibS.zt_errno (d_t d)) [] [] []).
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
    assert (DI5 : dinv d5) by (subst d5 e'; apply hstore_dinv; [exact DI3| reflexivity| unfold K_DEF; lia| exact HNR]).
    assert (WF5 : vm_wf d5) by exact (di_wf _ DI5).
    assert (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c).
    { pose proof REL3 as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      subst d5. unfold vm_rel. cbn -[zlength set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. eapply hs_rel_same_s; [exact HSR| rewrite HLEN; exact SLT'| exact NTH3n| reflexivity| reflexivity|].
      intros pv0 R0 Hp. subst e'. cbn [h_p] in Hp |- *. apply LRHS. split; [exact (LRHN _ _ Hp)| lia]. }
     
    assert (GZ5 : forall i g, (i < 16)%N -> h_p (nthN i (d_h d5) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d5) g).
    { intros i g Hi Hg. subst d5. cbn [sd_h d_h d_steps] in Hg |- *. rewrite !nthN_nth, set_nthN_set_nth in Hg.
      destruct (N.eq_dec i slot) as [->|NE].
      - rewrite nth_set_nth_same in Hg by (rewrite HLEN; lia). subst e'. cbn [h_p] in Hg. discriminate Hg.
      - rewrite nth_set_nth_other in Hg by lia. apply (GZ3 i g Hi). rewrite nthN_nth. exact Hg. }
     
    assert (PV8 : nthN slot (pws c) 0 mod 8 = 0) by (rewrite EPV; clear - QB2; lia).
    assert (MC5 : MemInvSUc librep hp F d5 st m4 c).
    { eapply (minvc_close_supd librep hp F d d5 st m m4 XL c c LA3 LBL3);
        [ exact V3 | exact REL3 | exact WF3 | exact CH3 | exact SCR3 | exact HP3 | exact AEF3 | exact PAY3 | exact CFG3 | exact IB13
        | exact IB23 | exact IB33 | exact UP3 | exact UR3 | exact SO3 | exact SYS3 | exact SB3 | exact AOK | exact PR34w | exact XDOM
        | exact MI4 | exact ST4' | exact HP4 | exact CB3 | exact ERR4 | exact AUX4 | exact LRX4 | exact V4 | exact REL5 | exact WF5
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | first [exact GZ5 | exact (conj GZ5 ASTRm3)] ]. }
    assert (PR34U : presSU F (winVSU F) m m4)
      by exact (presVS_of_rpres F st LA3 LBL3 XL m m4 sp HP3 AOK XDOM ltac:(unfold SU_DS_FRAME; lia) XH PR34).
    destruct (SADL _ _ _ _ _ _ SREP4) as (ADL & ADR).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR, fc4, m4.
    split; [reflexivity|]. split; [exact FRM4|]. split; [exact RCR|]. split; [exact MC5|]. split; [exact FRM4'|].
    split; [exact PR34U|]. split; [exact ADL|]. split; [exact ADR| exact PV8].
  Qed.
End DSetDictSiteSUProof.

 
Theorem deflateSetDictionary_siteOSU_proof {rc : runConstT} : deflateSetDictionary_siteOSU_stmt.
Proof.
  intros librep hp srep_def trep LRSD LRBK LRZT LRHS LRHN LRZS ZD2 SADL SRDI B14.
  eapply dsd_body; eassumption.
Qed.
