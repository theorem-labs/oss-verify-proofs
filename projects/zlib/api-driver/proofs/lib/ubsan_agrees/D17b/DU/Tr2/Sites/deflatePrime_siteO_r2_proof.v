(*                             (           item 2; claim                             , for       ;      DU twin): the PROOF of
   the UBSan (DU) site                                          (         's twin of          's statement) at the DU concrete
   representation D17b/DU/Tr2/LibRepP.librepP / hpP (         's DU LibRepP         ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflatePrime_siteO_r2_proof. It is             's plain proof
                                               (md5 in                    ) with ONLY these changes (                    ):
   the image / vocabulary / Tr2.Sp modules D17b.DP -> D17b.DU (AddrU, DUImg, DU RMalloc*, DU StdioFiles, DU RDriver_kit /
   RDriver_iface, DU Tr2 PSpFrame / PSpInv / ArmStmtP / LibRepP, DU Tr2/Sp PA_fr_lib / PA_lib / PA_minv / PA_hnO / PA_supd /
   PA_model), PSpPres -> USpPres,       's DU ports ZdStmtDU / ZdStmt2DU for ZdStmtDP / ZdStmt2DP (ZD_STACK_P -> ZD_STACK_U,
   zd_lib2DP -> zd_lib2DU, zd2_prime same name); DU pactx_ok has six conjuncts (           C1 is plain only); DU
   PA_hnO.pconsts_rpresO takes the three DU bands C / A / B (plain: band A and the prime cell); and the re-filed slot's
   [slot_blk] is I (DU LibRepP l.742: slot_blk e := True; there is no lux_slot_blk), so the R3 site blk_prime14_r2 is not used
   and drops out of the closed theorem. The plain header below is the source record. *)
(*                         (           item 2; claim                          , for       ): the PROOF of the site
                                         (         's statement) at the concrete representation Tr2/LibRepP.librepP / hpP.
   ROUTE: the 11-15 arm 9 text D17b/DP/Sp/P_dprimeO_p.v l.158-200 (the slot's stream by PA_defslotO.def_slot_lowO, the call
   law ZdStmt2DU.zd2_prime, the model facts A9_lem.dprime_blks14 / dprime_gzhead14 and A_deffU.hpk_prime14 / dho_hpk, the
   block invariant ZdRdiSymLoU.blk_prime14, the re-file of the slot), carried to r2 in the form of         's
   deflateSetDictionary_siteO_r2_proof (the re-file by Tr2/LibRepP.lu_same, the close by Tr2/Sp/PA_supd.minvc_close_supd and
   presP_supd; 11-15 A6PO.v l.394-610), since deflatePrime keeps the stream's blocks exactly as deflateSetDictionary does and
   the 11-15 PA_refileOG has no r2 twin. The contract ZD2 stays a premise (           b).
   Section hypotheses (the 11-15 Section Arm9P laws it uses, by name, D17b/DP/Sp/P_dprimeO_p.v): srep_def_frame :77,
   srep_inf_frame :79, srep_def_map :81, srep_inf_map :83, trep_frame :85, trep_fp :87, ZD2 :90; and the R3 site
   blk_prime14_r2 (                              ,         ; 11-15 ZdRdiSymLoU.blk_prime14, cited at P_dprimeO_p.v:184; its
   module does not build on r2). Local pure lemmas (RULING    ) name their 11-15 source. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Bytes Mem Frame MState Exec Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require A9_lem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Api14 Deflate DeflateHpk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD SpinePure ArmKitP LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_hnO PA_supd ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_model.   (* set_nth_nth_error only *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import blk_prime14_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import deflatePrime_siteO_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** 11-15 D17b/DslSpec/ArmGrowP.v:38 (not built on r2) *)
Lemma hstore_dinv : forall (d : DS) i kind (o' : zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.

(** 11-15 A6PO.v:154 *)
Lemma hs_rel_same_sO : forall (hp : option DslZlib.zobj -> Z -> Prop) hs cs i e e',
  hs_rel hp hs cs -> (i < length hs)%nat -> nth i hs h_empty = e ->
  h_kind e' = h_kind e -> h_n e' = h_n e -> (forall pv, hp (h_p e) pv -> hp (h_p e') pv) ->
  hs_rel hp (set_nth i hs e') cs.
Proof.
  induction hs as [|x hs IH]; intros [|y cs] [|i] e e' R Hi E EK EN EP; cbn in R, Hi |- *; try contradiction; try lia.
  - destruct R as [R1 R']. subst e. split; [| exact R']. destruct y as [[k p] n]. cbn in R1 |- *. rewrite EK, EN. intuition auto.
  - destruct R as [R1 R']. split; [exact R1|]. eapply IH; eauto. lia.
Qed.

(** 11-15 A6PO.v:215, :224, :231 *)
Lemma blk_ivls_forallO : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (blk_addr blk, blk_addr blk + blk_size blk)) -> Forall P (blk_ivls L ids).
Proof.
  intros L ids P. unfold blk_ivls. induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [eapply H; [left; reflexivity| exact E]| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. eapply H; [right; exact Hb'| exact E'].
Qed.
Lemma disj_off_img6 : forall (W : list (Z * Z)) A n, Forall (fun iv : Z * Z => snd iv <= AddrU.img_lo \/ AddrU.img_hi <= fst iv) W ->
  AddrU.img_lo <= A -> A + n <= AddrU.img_hi -> disjoint_from W A n.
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

Section DPrimeSiteProof.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis ZD2 : zd_lib2DU srep_def trep.
  (** R3 site for 11-15 ZdRdiSymLoU.blk_prime14 (cited at P_dprimeO_p.v l.184; its module does not build on r2 yet) *)
  Hypothesis blk_prime14_r2 : blk_prime14_r2_stmt.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).
  #[local] Abbreviation MINVC := (MemInvPc (librepP srep_def srep_inf trep tfp) hpP).
  Let LUX_APART_BLKS := lux_apart_blks srep_def srep_inf trep tfp trep_fp.
  Let LUX_APART_STRM := lux_apart_strm srep_def srep_inf trep tfp.

  (** 11-15 A6PO.v:181 *)
  Lemma slot_fp_dom_sO : forall m (d : DS) ps LA LBL HA j a,
    LIBX m d ps LA LBL HA -> (j < 16)%nat -> slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
    (exists b, In b LBL /\ blk_addr b <= a < blk_addr b + blk_size b) \/ (exists b, In b (lib_arena LA) /\ blk_addr b + 16 <= a < blk_addr b + blk_size b).
  Proof.
    intros m d ps LA LBL HA j a LRX Hj FP. pose proof (LibRepP.lux_slot_rep LRX) as SL. pose proof (SL j Hj) as (_ & _ & SR). unfold slot_fp in FP.
    destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z ist]|]; [| | | | destruct FP].
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|].
      assert (0 <= zlength bs) by (unfold zlength; lia). cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia.
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|].
      assert (0 <= zlength bs) by (unfold zlength; lia). cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia.
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. unfold fp_strm in FP. change (Z.of_N SIZEOF_z_stream) with 112 in *. lia.
      + left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. unfold fp_strm in FP. change (Z.of_N SIZEOF_z_stream) with 112 in *. lia.
      + left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
  Qed.

  (** 11-15 D17b/DP/Sp/PA_defslotO.v (def_slot_lowO; the A6PO.v:239 form) *)
  Lemma def_slot_lowO : forall F (d : DS) st m c LA LBL HA slot z ds hn pv,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIBX m d (pws c) LA LBL HA -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} -> nthN slot (pws c) 0 = pv ->
    srep_def m (bmap (d_blocks d) LBL) HA pv z ds
    /\ Forall (fun iv : Z * Z => 0 <= fst iv /\ snd iv <= ATOP) (strm_ivls (bmap (d_blocks d) LBL) pv ds)
    /\ (exists sblk, In sblk (pay_arena LA) /\ pv = blk_addr sblk + 16 /\ 16 + 112 <= blk_size sblk)
    /\ (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv).
  Proof.
    intros F d st m c LA LBL HA slot z ds hn pv HP LRX SLT NTH PWSL.
    pose proof (LibRepP.lux_slot_rep LRX) as SL.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SL (N.to_nat slot) SLT') as SR. unfold slot_rep in SR.
    rewrite nthN_nth in NTH. rewrite nthN_nth in PWSL. rewrite NTH, PWSL in SR. cbn [h_kind h_p kind_of] in SR.
    destruct SR as (_ & _ & ILA & SREP).
    destruct ILA as (sblk & INsblk & EPV & SBSZ). change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ.
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (SB1 & SB2 & SB3 & SB4 & SB5).
    split; [exact SREP|]. split.
    2:{ split; [exists sblk; split; [exact INsblk| split; [exact EPV| exact SBSZ]]|].
        clear - EPV SBSZ SB5. lia. }
    unfold strm_ivls. constructor.
    + cbn [fst snd]. unfold ZdStmtDU.ZSTRM_SIZE. clear -EPV SBSZ SB1 SB4. lia.
    + apply blk_ivls_forallO. intros b blk Hb E.
      assert (IN0 : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact E).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN0) as (R1 & _ & _ & R4 & _). cbn [fst snd]. clear -R1 R4. lia.
  Qed.

  Theorem deflatePrime_siteO_r2_proof : deflatePrime_siteO_r2_stmt LIB hpP.
  Proof.
    unfold deflatePrime_siteO_r2_stmt.
    intros F d st m c slot z ds hnv bits value x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           FR fc AOK MC3 DI3 SLT NTH3 BR VR PND PST RAE FRM2.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
    pose proof LR3 as [HA3 LRX3].
    set (pv := nthN slot (pws c) 0) in *.
    assert (PWSL3 : nthN slot (pws c) 0 = pv) by reflexivity.
    (* ---- the slot's stream (def_slot_lowO) ---- *)
    destruct (def_slot_lowO F d st m c LA3 LBL3 HA3 slot z ds hnv pv HP3 LRX3 SLT NTH3 PWSL3) as (SREP3 & SIV3 & (sblk & INsblk & EPV & SBSZ) & PVI).
    assert (INsblkL : In sblk (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 INsblkL) as (SB1' & SB2' & SB3' & SB4' & SB5').
    assert (PVP : 0 < pv < 2^64) by (clear - EPV SBSZ SB1' SB2' SB3' SB4' SB5' AH AL; lia).
    set (L3 := bmap (d_blocks d) LBL3) in *.
    set (XL := fun a => fp_strm pv a \/ fp_blks L3 (def_blks ds) a).
    assert (XDOM : libdom LA3 LBL3 XL).
    { intros a [Fs|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      - right. exists sblk. split; [exact (LibRepP.pay_arena_sub _ _ INsblk)|]. unfold fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs. lia.
      - left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0]. }
    (* ---- the model: deflatePrime (Api14) is pure; it keeps the blocks, the gzhead and the header key (11-15 P_dprimeO_p.v
       l.178, l.188-190, l.195) ---- *)
    destruct (Api14.deflatePrime14_m ds bits value) as [ds' rcv] eqn:ER.
    assert (K14 : LibInvD.def_blks ds' = LibInvD.def_blks ds /\ ds_gzhead ds' = ds_gzhead ds /\ DeflateHpk.hpk ds' = DeflateHpk.hpk ds).
    { split; [exact (A9_lem.dprime_blks14 _ _ _ _ _ ER)|]. split; [exact (A9_lem.dprime_gzhead14 _ _ _ _ _ ER)|].
      pose proof (A_deffU.hpk_prime14 ds bits value) as X. rewrite ER in X. cbn [fst] in X. exact X. }
    pose proof (proj1 K14) as EBLK.
    set (e' := {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := hnv |}).
    set (d5 := sd_h d (set_nthN slot (d_h d) e')).
    (* ---- the call law ---- *)
    assert (ZDPRE : zd_pre m (ac_lo F) (Z_to_bv 64 (ac_sp F)) x1 fc).
    { unfold zd_pre. rewrite (unsigned_lit (ac_sp F)) by lia.
      split; [exact MEMI3|]. split; [exact ST3|]. split; [unfold ZdStmtDU.ZD_STACK_U; lia|].
      split; [exact A16|]. split; [exact RAE| exact FRM2]. }
    assert (SAP : stk_apart L3 pv ds (ac_lo F) (Z_to_bv 64 (ac_sp F))).
    { unfold stk_apart. rewrite (unsigned_lit (ac_sp F)) by lia.
      eapply Forall_impl; [| exact SIV3]. intros [l h] (H1 & H2). cbn [fst snd] in *. first [left; lia| right; lia]. }
    unfold wz.
    eapply evt_cut.
    { eapply (zd2_prime _ _ ZD2 L3 HA3 m FR fc _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ (ac_lo F) pv bits value z ds);
        [ exact SREP3 | exact ZDPRE | exact SAP | exact BR | exact VR | exact PND | exact PST ]. }
    intros ms4 PO4. rewrite ER in PO4. cbn beta iota in PO4.
    destruct PO4 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc4 & m4 & -> & FRM4 & RCR & MU34 & WM34 & MI4 & ST4 & SREP4).
    rewrite unsigned_lit in MU34, ST4 by lia.
    apply evt_done. unfold dprime_postO. rewrite ER.
    (* ---- the call's write set: the stream's blocks and the callee's stack [lo, SPF) ---- *)
    pose proof NTH3 as NTH3n. rewrite nthN_nth in NTH3n. pose proof PWSL3 as PWSL3n. rewrite nthN_nth in PWSL3n.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (proj2 (di_ids _ DI3)) as ND3.
    pose proof (LibRepP.lux_trep LRX3) as TR3.
    assert (WIV : Forall (fun iv : Z * Z => (fst iv = ac_lo F /\ snd iv = ac_sp F)
                    \/ (exists b, In b (ac_lb F ++ LA3 ++ LBL3) /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b))
                  (blk_ivls L3 (def_blks ds) ++ [(ac_lo F, ac_sp F)])).
    { apply Forall_app. split.
      - apply Forall_forall. intros iv Hiv. destruct (blk_ivls_inv _ _ _ Hiv) as (b & blk & Hb & Eb & ->).
        right. exists blk. split; [apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact Eb| cbn [fst snd]; lia].
      - constructor; [left; cbn [fst snd]; split; reflexivity| constructor]. }
    assert (HP4 : RHEAP st (ac_lb F ++ LA3 ++ LBL3) m4).
    { eapply (RMalloc_ifaceP.RHEAP_frame_proof st _ m m4 _ HP3 MU34 WM34).
      eapply Forall_impl; [| exact WIV]. intros iv [(X1 & X2)|X]; [left; rewrite X1; exact CE| right; right; exact X]. }
    assert (OFFIMG : Forall (fun iv : Z * Z => snd iv <= AddrU.img_lo \/ AddrU.img_hi <= fst iv) (blk_ivls L3 (def_blks ds) ++ [(ac_lo F, ac_sp F)])).
    { eapply Forall_impl; [| exact WIV]. intros iv [(X1 & X2)|(b & Hb & X1 & X2)].
      - right. rewrite X1. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hb) as (R1 & R2 & R3 & R4 & R5).
        destruct R5 as [R5|R5]; [left| right]; lia. }
    assert (ERR4 : rw_cells psegs m4 RERRNO [C4 errv3]).
    { eapply rw_cells_transport; [exact ERR3| exact MU34| exact WM34|]. apply disj_off_img6; [exact OFFIMG| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (AUX4 : rauxv_ok m4 (ac_ab F)).
    { eapply (rauxv_ok_frame m m4 (ac_ab F) _ AUX3 MU34 WM34).
      eapply Forall_impl; [| exact WIV]. intros iv [(X1 & X2)|(b & Hb & X1 & X2)]; unfold RAUXV_CELL.
      - rewrite X1, X2. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hb) as (R1 & R2 & R3 & R4 & R5). lia. }
    assert (PR34 : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) XL m m4).
    { eapply (rpres_of_munch st _ (ac_sp F) (ac_lo F) _ _ m m4 HP3 MU34 WM34); [| exact CE| clear - ALO AL CE; lia].
      apply Forall_app. split.
      - apply Forall_forall. intros iv Hiv. destruct (blk_ivls_inv _ _ _ Hiv) as (b & blk & Hb & Eb & ->).
        left. intros a Ra. right. exists b, blk. split; [exact Hb|]. split; [exact Eb|]. cbn [fst snd] in Ra. exact Ra.
      - constructor; [right; cbn [fst snd]; lia| constructor]. }
    assert (PR34w : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (lupX (ac_lo F) (ac_sp F) XL) m m4).
    { eapply rpres_weaken; [exact PR34| lia| intros b0 Hb0; exact Hb0| intros a Xa; right; exact Xa]. }
    (* ---- V and the band at m4 ---- *)
    assert (NXF : forall a, ac_lo F <= a -> ~ XL a).
    { intros a Ha X. destruct (xl_heap XL st (ac_lb F) LA3 LBL3 m HP3 XDOM a X) as [X1 _]. lia. }
    assert (V4 : VAT psegs m4 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rpres_rw_cells; [exact PR34| exact V3| left; unfold P_V_OFF; lia|]. intros a Ha. apply NXF. unfold P_V_OFF in Ha. lia. }
    assert (BAND4 : PCONSTS_any F m4).
    { eapply pconsts_rpresO; [exact BAND3| exact PR34| unfold P_BANDC_OFF; lia| | |].   (* DU: three bands *)
      - intros a Ha Xa. apply (NXF a); [unfold P_BANDC_OFF in Ha; lia| exact Xa].
      - intros a Ha Xa. apply (NXF a); [unfold P_BAND_OFF in Ha; lia| exact Xa].
      - intros a Ha Xa. apply (NXF a); [unfold P_BANDB_OFF in Ha; lia| exact Xa]. }
    (* ---- the memory outside the slot's footprint is unchanged (for lu_same) ---- *)
    assert (XFP : forall a, fp_blks L3 (def_blks ds) a -> fp_blks L3 (obj_blks (h_p (nth (N.to_nat slot) (d_h d) h_empty))) a).
    { intros a Xa. rewrite NTH3n. cbn [h_p obj_blks]. exact Xa. }
    assert (HLS : lib_payload (h_p (nth (N.to_nat slot) (d_h d) h_empty)) = true) by (rewrite NTH3n; reflexivity).
    assert (FSS : forall a, fp_strm pv a -> fp_strm (nth (N.to_nat slot) (pws c) 0) a) by (intros a Xa; rewrite PWSL3n; exact Xa).
    assert (AG : forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40) \/ tfp (d_t d) LA3 HA3 a
                      \/ (exists j, (j < 16)%nat /\ j <> N.to_nat slot /\ slot_fp L3 (nth j (pws c) 0) (nth j (d_h d) h_empty) a) ->
                 m4 (wa a) = m (wa a)).
    { intros a Ha.
      assert (J0 : exists j0, (j0 < 16)%nat /\ j0 <> N.to_nat slot) by (destruct (Nat.eq_dec (N.to_nat slot) 0); [exists 1%nat| exists 0%nat]; lia).
      destruct J0 as (j0 & Hj0 & NE0).
      assert (NX : ~ XL a).
      { intros [Xs|Xa].
        - pose proof (LUX_APART_STRM m d (pws c) LA3 LBL3 HA3 st (ac_lb F) (N.to_nat slot) a LRX3 HP3 ND3 SLT' HLS (FSS a Xs)) as (NS & NT & NJ).
          destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
          + apply NS. unfold PDSL_STATICS in *. lia.
          + exact (NT Ha).
          + apply (NJ j Hj NE); [| exact FPj].
            apply (lux_words_apart srep_def srep_inf trep tfp m d (pws c) LA3 LBL3 HA3 LRX3 j (N.to_nat slot) Hj SLT' NE);
              [exact (slot_fp_some _ _ _ _ FPj)| rewrite NTH3n; discriminate].
        - pose proof (XFP a Xa) as Fb.
          destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
          + destruct (LUX_APART_BLKS m d (pws c) LA3 LBL3 HA3 st (ac_lb F) (N.to_nat slot) j0 a LRX3 HP3 ND3 SLT' Hj0 (not_eq_sym NE0) Fb) as (_ & NS & _).
            apply NS. unfold PDSL_STATICS in *. lia.
          + destruct (LUX_APART_BLKS m d (pws c) LA3 LBL3 HA3 st (ac_lb F) (N.to_nat slot) j0 a LRX3 HP3 ND3 SLT' Hj0 (not_eq_sym NE0) Fb) as (_ & _ & NT).
            exact (NT Ha).
          + destruct (LUX_APART_BLKS m d (pws c) LA3 LBL3 HA3 st (ac_lb F) (N.to_nat slot) j a LRX3 HP3 ND3 SLT' Hj (not_eq_sym NE) Fb) as (NJ & _ & _).
            exact (NJ FPj). }
      destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
      - apply (pl_img (ac_lo F) (ac_sp F) _ st (ac_lb F) LA3 LBL3 m m4 HP3 XDOM CE ltac:(lia) PR34w); unfold PDSL_STATICS in Ha; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
      - destruct (trep_fp _ _ _ _ _ TR3 Ha) as [IH|(b0 & Hb0 & R0)].
        + unfold ihdr_range, PDSL_STATICS in IH.
          apply (pl_img (ac_lo F) (ac_sp F) _ st (ac_lb F) LA3 LBL3 m m4 HP3 XDOM CE ltac:(lia) PR34w); unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
        + assert (Hb0L : In b0 (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR34; [lia| right; right; exists b0; split; [exact Hb0L| exact R0]| exact NX].
      - destruct (slot_fp_dom_sO m d (pws c) LA3 LBL3 HA3 j a LRX3 Hj FPj) as [(b0 & Hb0 & R0)|(b0 & Hb0 & R0)].
        + assert (Hb0L : In b0 (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR34; [lia| right; right; exists b0; split; [exact Hb0L| exact R0]| exact NX].
        + assert (Hb0L : In b0 (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR34; [lia| right; right; exists b0; split; [exact Hb0L| lia]| exact NX]. }
    (* ---- re-file the slot (the blocks kept: lu_same) ---- *)
    assert (LRX4 : LIBX m4 d5 (pws c) LA3 LBL3 HA3).
    { pose proof (lu_same srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame
                    m m4 d (pws c) LA3 LBL3 HA3 (N.to_nat slot) e' pv LRX3 SLT') as LS.
      assert (LPS : length (pws c) = 16%nat) by (exact (LibRepP.lux_ps16 LRX3)).
      rewrite (PA_model.set_nth_nth_error (pws c) (N.to_nat slot) pv) in LS by (rewrite <- PWSL3n; apply nth_error_nth'; rewrite LPS; exact SLT').
      replace d5 with (sd_h d (set_nth (N.to_nat slot) (d_h d) e')) by (subst d5; rewrite set_nthN_set_nth; reflexivity).
      apply LS.
      - rewrite NTH3n. subst e'. cbn [h_p obj_blks]. rewrite EBLK. apply Permutation_refl.
      - exact AG.
      - unfold slot_rep. subst e'. cbn [h_kind h_p h_n kind_of hpP]. split; [reflexivity|]. split; [exact PVP|].
        split; [exists sblk; split; [exact INsblk| split; [exact EPV| change (Z.of_N SIZEOF_z_stream) with 112; lia]]|]. exact SREP4.
      - intros _ a FS TF. refine (proj1 (proj2 (LUX_APART_STRM m d (pws c) LA3 LBL3 HA3 st (ac_lb F) (N.to_nat slot) a LRX3 HP3 ND3 SLT' HLS (FSS a FS))) TF).
      - intros _. rewrite <- PWSL3n. apply (lux_words_same srep_def srep_inf trep tfp m d (pws c) LA3 LBL3 HA3 (N.to_nat slot) LRX3 SLT'). rewrite NTH3n. discriminate.
      - eapply zt_slot_ok_def_keep;
          [ exact (lux_slot_ok srep_def srep_inf trep tfp m d (pws c) LA3 LBL3 HA3 (N.to_nat slot) LRX3 SLT') | rewrite NTH3n; reflexivity
          | subst e'; reflexivity | exact (proj1 (proj2 K14))
          | intros D; rewrite NTH3n in D; exact (A_deffU.dho_hpk _ _ ds ds' (proj2 (proj2 K14)) D) ].
      - subst e'. LibRepP.btn.
      - subst e'. exact I. }   (* DU LibRepP: slot_blk e := True (no lux_slot_blk;          's DU twin, l.742) *)
    (* ---- the D-state after the re-file, and the invariant at m4 ---- *)
    assert (HNR : 0 <= hnv < 2^64).
    { pose proof (vw_h _ (di_wf _ DI3)) as VH. rewrite Forall_forall in VH.
      assert (INs : In (nth (N.to_nat slot) (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite (vw_h_len _ (di_wf _ DI3)); lia).
      rewrite NTH3n in INs. pose proof (VH _ INs) as X. cbn in X. lia. }
    assert (DI5 : dinv d5) by (subst d5 e'; apply hstore_dinv; [exact DI3| reflexivity| unfold K_DEF; lia| exact HNR]).
    assert (WF5 : vm_wf d5) by exact (di_wf _ DI5).
    assert (REL5 : vm_rel hpP (ac_pay F) (ac_cfg F) d5 c).
    { pose proof REL3 as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      subst d5. unfold vm_rel. cbn -[zlength hpP set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. eapply hs_rel_same_sO; [exact HSR| rewrite (vw_h_len _ WF3); exact SLT'| exact NTH3n| reflexivity| reflexivity| intros pv0 Hp; exact Hp]. }
    assert (MC5 : MINVC F d5 st m4 c).
    { eapply (minvc_close_supd LIB hpP F d d5 st m m4 XL c c LA3 LBL3 errv3);
        [ exact V3 | exact REL3 | exact WF3 | exact CH3 | exact SCR3 | exact HP3 | exact AEF3 | exact PAY3 | exact CFG3 | exact IB13 | exact IB23 | exact IB33
        | exact UP3 | exact UR3 | exact SO3 | exact AOK | exact PR34w | exact XDOM | exact MI4 | exact ST4 | exact HP4 | exact ERR4 | exact AUX4
        | exists HA3; exact LRX4 | exact V4 | exact REL5 | exact WF5 | reflexivity | subst d5; reflexivity | subst d5; reflexivity | subst d5; reflexivity
        | subst d5; reflexivity | subst d5; reflexivity | subst d5; reflexivity | exact BAND4 ]. }
    assert (PR34U : presP F (winVP F) m m4) by exact (presP_supd F st LA3 LBL3 _ m m4 HP3 AOK PR34w XDOM).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc4, m4.
    split; [reflexivity|]. split; [exact FRM4|]. split; [exact RCR|]. split; [exact MC5|]. split; [exact DI5| exact PR34U].
  Qed.
End DPrimeSiteProof.
