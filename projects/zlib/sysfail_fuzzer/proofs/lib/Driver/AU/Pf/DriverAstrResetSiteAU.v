(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SAU_fr_RK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSerializationFrameAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StdoutGrantAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
 
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateApi2 Api14 DeflateHpk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA RtCellsHeapA Callee6a CalleeF6a DeflPremA GlobRelroHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP A_hsiteS RelroLawsAS ShadowKitA BlkFactsKA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require ResetCallSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import KillKitSA KillKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdKillA2S ZdKillA3S ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdDeflRepA ZdStmtA ZdStmt2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsDef2S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU ZtInvGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdHdrpU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import deflateReset_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation footprintA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.

Lemma img_hi_lowDR : AddrAUS.img_hi <= 0x7fff7f800000.
Proof. intro X. vm_compute in X. discriminate X. Qed.

Lemma pay_arena_InDR : forall (b : ablk3) LA, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA LA) -> In b LA.
Proof.
  intros b LA H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA in H.
  rewrite <- (firstn_skipn (length LA - 4) LA). apply in_or_app. left. exact H.
Qed.

Lemma bmapA_InDR : forall bl (LBL : list ablk3) b blk,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL b = Some blk -> In blk LBL.
Proof.
  induction bl as [|[b' x] bl IH]; intros LBL b blk E; [discriminate E|].
  destruct LBL as [|blk0 LBL]; [discriminate E|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA] in E.
  destruct (N.eqb b' b); [injection E as <-; left; reflexivity| right; exact (IH _ _ _ E)].
Qed.

Lemma blk_ivlsDR : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (ab3_addr blk, ab3_addr blk + ab3_size blk)) ->
  Forall P (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.blk_ivlsA L ids).
Proof.
  intros L ids P. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.blk_ivlsA.
  induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [exact (H b blk (or_introl eq_refl) E)| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. exact (H b' blk' (or_intror Hb') E').
Qed.

 
Lemma outside_forallDR : forall (W : list (Z * Z)) x, Forall (fun iv => x < fst iv \/ snd iv <= x) W -> outside W x.
Proof.
  induction W as [|[l h] W IH]; intros x F; cbn; [exact I|].
  pose proof (Forall_inv F) as F1. pose proof (Forall_inv_tail F) as F2. cbn [fst snd] in F1.
  split; [lia| apply IH; exact F2].
Qed.

Lemma disjoint_forallDR : forall (W : list (Z * Z)) A n, Forall (fun iv => A + n <= fst iv \/ snd iv <= A) W ->
  disjoint_from W A n.
Proof.
  induction W as [|[l h] W IH]; intros A n F; cbn; [exact I|].
  pose proof (Forall_inv F) as F1. pose proof (Forall_inv_tail F) as F2. cbn [fst snd] in F1.
  split; [lia| apply IH; exact F2].
Qed.

Lemma set_nth_same_valDR {T : Type} : forall (l : list T) (n : nat) (x : T),
  (n < length l)%nat -> set_nth n l (nth n l x) = l.
Proof.
  induction l as [|y l IH]; intros [|n] x Hn; cbn in *; try lia; [reflexivity|].
  f_equal. apply IH. lia.
Qed.

 
Lemma bmapA_lrem_apartDR : forall bl (LBL : list ablk3) b k k', List.NoDup (map to_ablock LBL) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL b = Some k ->
  In k' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA b bl LBL) -> to_ablock k <> to_ablock k'.
Proof.
  induction bl as [|[b0 pn] bl IH]; intros [|blk LBL] b k k' ND E H; cbn in E, H; try discriminate E.
  cbn [map] in ND. inversion ND as [|x l NI ND']; subst.
  destruct (b0 =? b)%N eqn:EB.
  - injection E as <-. intros EQ. apply NI. rewrite EQ. apply in_map. exact H.
  - destruct H as [<-|H].
    + intros EQ. apply NI. rewrite <- EQ. apply in_map. exact (bmapA_InDR _ _ _ _ E).
    + exact (IH LBL b k k' ND' E H).
Qed.

Lemma bmapA_in_lremDR : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (b b' : N) blk,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL b' = Some blk -> b' <> b ->
  In blk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA b bl LBL).
Proof.
  induction bl as [|[b0 pn] bl IH]; intros [|blk0 LBL] b b' blk H NE; cbn in H |- *; try discriminate H.
  destruct (b0 =? b')%N eqn:E1.
  - injection H as <-. apply N.eqb_eq in E1. subst b0.
    destruct (b' =? b)%N eqn:E2; [apply N.eqb_eq in E2; contradiction| left; reflexivity].
  - destruct (b0 =? b)%N eqn:E2.
    + exact (bmapA_InDR _ _ _ _ H).
    + right. eapply IH; [exact H| exact NE].
Qed.

 
Lemma dreset_blksDR : forall ds zc ds' zr, Api14.deflateReset14_m ds zc = (ds', zr) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA ds' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA ds.
Proof.
  intros ds zc ds' zr E.
  exact (ZArmsDef2S.def_blks_of_bk _ _ (ZArmsDef2S.reset_bk true ds zc ds' zr E)).
Qed.

 
Lemma ztinv_slot_defDR : forall (d : DS) i z ds, ZtInvU.ztinv d -> (i < length (d_h d))%nat ->
  h_p (nth i (d_h d) h_empty) = Some (ZO_def z ds) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.zt_slot_okA (d_t d) (nth i (d_h d) h_empty).
Proof.
  intros d i z ds H Hi E. pose proof H as (_ & _ & DG & IH & _ & FT & XL & (RD & RI) & IC & WB & DH & GZ).
  pose proof (nth_In (d_h d) h_empty Hi) as IN.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.zt_slot_okA. rewrite E.
  split; [| exact (DH _ z ds IN E)].
  destruct (DG _ z ds IN E) as [G0|[Gin GN]]; [left; exact G0| right].
  split; [exact Gin|]. split; [exact GN|]. split; [| exact (RD _ z ds IN E)].
  apply (XL _ z ds IN E). intros G0. rewrite G0 in Gin. pose proof H as ((HF & _) & IB & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.zi_head_posA _ HF 0 Gin). lia.
Qed.



Lemma zt_slot_resetDR : forall t z z' ds zc ds' zr n, Api14.deflateReset14_m ds zc = (ds', zr) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.zt_slot_okA t {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.zt_slot_okA t {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := n |}.
Proof.
  intros t z z' ds zc ds' zr n E OK. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.zt_slot_okA in OK |- *.
  cbn [h_p h_n] in OK |- *. destruct OK as (G & D).
  pose proof (A_deffU.dho_reset_m t n ds zc D) as D'. rewrite E in D'. cbn [fst] in D'.
  split; [| exact D'].
  destruct (A_deffU.reset_any_gzhead true ds zc ds' zr E) as [GE|GE]; rewrite GE; [exact G| left; reflexivity].
Qed.

 
Lemma hs_rel_same_sDR : forall (hp : option zobj -> Z -> Prop) hs cs i e e',
  hs_rel hp hs cs -> (i < length hs)%nat -> nth i hs h_empty = e ->
  h_kind e' = h_kind e -> h_n e' = h_n e -> (forall pv, 0 <= pv < 2^64 -> hp (h_p e) pv -> hp (h_p e') pv) ->
  hs_rel hp (set_nth i hs e') cs.
Proof.
  induction hs as [|x hs IH]; intros [|y cs] [|i] e e' R Hi E EK EN EP; cbn in R, Hi |- *; try contradiction; try lia.
  - destruct R as [R1 R']. subst e. split; [| exact R']. destruct y as [[k p] n]. cbn in R1 |- *. rewrite EK, EN.
    destruct R1 as (R1 & R2 & R3 & R4). split; [exact R1|]. split; [exact (EP p R3 R2)|]. split; [exact R3| exact R4].
  - destruct R as [R1 R']. split; [exact R1|]. eapply IH; eauto. lia.
Qed.

 
Lemma dinv_set_hDR : forall (d : DS) hs, dinv d -> length hs = 16%nat ->
  Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> Forall (fun e => h_kind e = 0 -> e = h_empty) hs ->
  Forall hbytes_ok hs -> dinv (sd_h d hs).
Proof. intros d hs [W L A H00 HBY HID] Lh F F0 FB. constructor; cbn; auto. apply vm_wf_set_hA; auto. Qed.

Lemma dinv_set_defDR : forall (d : DS) slot z z' ds ds' n, dinv d -> (slot < 16)%N ->
  nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} ->
  dinv (sd_h d (set_nthN slot (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := n |})).
Proof.
  intros d slot z z' ds ds' n D SLT NTH.
  pose proof (vw_h_len _ (di_wf _ D)) as HL. pose proof (vw_h _ (di_wf _ D)) as VH.
  assert (Hn : (N.to_nat slot < length (d_h d))%nat) by lia.
  rewrite nthN_nth in NTH.
  assert (IN : In (nth (N.to_nat slot) (d_h d) h_empty) (d_h d)) by (apply nth_In; exact Hn).
  rewrite NTH in IN. pose proof (proj1 (Forall_forall _ _) VH _ IN) as X. cbn [h_kind h_n] in X.
  apply dinv_set_hDR; [exact D| rewrite length_set_nthN; exact HL| | |].
  - rewrite set_nthN_set_nth. apply Forall_set_nthA; [exact VH| cbn [h_kind h_n]; exact X].
  - rewrite set_nthN_set_nth. apply Forall_set_nthA; [exact (di_h0 _ D)|].
    cbn [h_kind]. intros K0. exfalso. revert K0. vm_compute. intro Q. discriminate Q.
  - rewrite set_nthN_set_nth. apply Forall_set_nthA; [exact (di_bytes _ D)|].
    intros bs [E|E]; cbn [h_p] in E; discriminate E.
Qed.

Section DResetSiteSAProof.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable gz_defrepA : mem -> (N -> option ablk3) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrepA : mem -> (N -> option ablk3) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinvA : mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Local Notation AI := AInstanceFSAU.AI_SA.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA).

  

  Hypothesis RESET : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmt2A.deflateReset_stmtA.
  Hypothesis SREP_DA : forall m L HA pv z ds,
    srep_defA m L HA pv z ds <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA m L HA pv z ds.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lib_lawsA LIB hp.
  Hypothesis RL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.rep_lawsA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA.
  Hypothesis GS_ACI : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsAS.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsAS.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAUS.d___stack_chk_guard /\ AddrAUS.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAUS.d_ofl_lock /\ (AddrAUS.d_stdout__buf + 0x428) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAUS.img_lo /\ (AddrAUS.seg1_lo + 0x1000) <= snd iv.

  Hypothesis ACI_SYS : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent
                                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent <= snd iv.
  Hypothesis ACI_SB_IO : exists iv, In iv CI /\ fst iv <= AddrAUS.d_sc_io /\ AddrAUS.d_sc_io + 32769 <= snd iv.
  Hypothesis ACI_SB_FILE : exists iv, In iv CI /\ fst iv <= AddrAUS.d_sc_file /\ AddrAUS.d_sc_file + 65536 <= snd iv.
  Hypothesis ACI_SB_ASTR : exists iv, In iv CI /\ fst iv <= AddrAUS.d_sc_astr /\ AddrAUS.d_sc_astr + 40001 <= snd iv.
  Hypothesis ACI_SB_WIN : exists iv, In iv CI /\ fst iv <= AddrAUS.d_ser_win /\ AddrAUS.d_ser_win + 32768 <= snd iv.

   
  Lemma callpreDR : forall F RNG (d : DS) s m c LA LBL errv HA (slot : N) z ds hn pv lo sp (ra : word) (fc : bv 32),
    actx_siteA F -> fpA F RNG ->
    MemInvAo LIB hp AI F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepAx srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA m d (pws c) LA LBL HA ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    ac_lo F + 4096 = lo -> sp <= ac_sp F - 32 -> sp mod 16 = 0 -> ac_sp F - ARM_STACK_A + DEFLATERESET_DEPTH_SA <= sp ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL) HA pv z ds
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.zd_preA m lo (wz sp) ra fc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmt2A.RESET_STACK_A
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.stk_apartA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL) pv ds lo (wz sp)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.zd_fpA RNG m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL) pv ds (wz sp)
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmt2A.RESET_STACK_A.
  Proof.
    intros F RNG d s m c LA LBL errv HA slot z ds hn pv lo sp ra fc AOK FP MO LX SLT NTH PWS LO1 SPT SP16 SPD RA FC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LRp & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN & _).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof img_hi_lowDR as IMGT.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmt2A.RESET_STACK_A,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmt2A.RESETKEEP_STACK_A, DEFLATERESET_DEPTH_SA in *.
    pose proof LX as (_ & (_ & SLOTS) & _).
    assert (HI : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SLOTS (N.to_nat slot) HI) as SR. rewrite <- !nthN_nth, NTH, PWS in SR.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_repA in SR.
    cbn [h_kind h_p h_n OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.kind_ofA] in SR.
    destruct SR as (_ & _ & ILA & SRD).
    pose proof ILA as (bi & Hbi & Epv & Hni).
    assert (HbiL : In bi (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply pay_arena_InDR; exact Hbi).
    pose proof (blkA_range AI _ _ _ F LA LBL m bi HP HbiL) as (BR1 & BR2 & BR3).
    assert (BLB : forall b blk, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA ds) ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL b = Some blk ->
                  In blk (ac_lb F ++ LA ++ LBL)).
    { intros b blk Hb E. apply in_or_app; right; apply in_or_app; right. exact (bmapA_InDR _ _ _ _ E). }
    assert (SLC : forall b, In b (ac_lb F ++ LA ++ LBL) -> forall P n, ab3_addr b <= P -> P + n <= ab3_addr b + ab3_size b ->
                  0 < n ->
                  shz psegsAUS m P n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P n
                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P n
                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P n).
    { intros [[pb Ab] kb] Hb P n X1 X2 X3. unfold ab3_addr, ab3_size in X1, X2. cbn [fst snd] in X1, X2.
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.BlkFactsKA.blk_factsK AI _ _ _ _ m pb Ab kb P n HP
               (In_LBa_l _ _ _ _ Hb) X1 X2 X3). }
    split; [exact (proj1 (SREP_DA _ _ _ _ _ _) SRD)|].
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.zd_preA.
      rewrite MState.unsigned_lit by (unfold ARM_STACK_A in *; lia).
      split; [exact MI|]. split; [exact RT|].
      split.
      { destruct (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) STK0 ltac:(unfold ARM_STACK_A in *; lia)) as [X _].
        exact (proj2 (stk_split psegsAUS m (ac_lo F) lo sp X ltac:(unfold ARM_STACK_A in *; lia))). }
      split; [unfold ARM_STACK_A in *; lia|]. split; [unfold ARM_STACK_A in *; lia|].
      split; [unfold HIGHMEM_LO, ARM_STACK_A in *; lia|]. split; [unfold ARM_STACK_A in *; lia|]. split; [exact SP16|].
      split; [| split; [exact RA| exact FC]].
      unfold stk_shz0 in *.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (ac_sp F - ARM_STACK_A) ARM_STACK_A);
        [(unfold ARM_STACK_A in *; lia) ..| exact SZS]. }
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.stk_apartA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA.
      rewrite MState.unsigned_lit by (unfold ARM_STACK_A in *; lia). constructor.
      - cbn [fst snd]. right. unfold ab3_addr, ab3_size, ARM_STACK_A in *. lia.
      - apply blk_ivlsDR. intros b blk Hb E. cbn [fst snd]. right.
        pose proof (blkA_range AI _ _ _ F LA LBL m blk HP (BLB b blk Hb E)) as (_ & _ & X).
        unfold ARM_STACK_A in *. lia. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.zd_fpA.
    rewrite MState.unsigned_lit by (unfold ARM_STACK_A in *; lia).
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMG6A_RLO,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMG6A_RLEN; exact FIMG|].
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMGSH6A_RLO,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMGSH6A_RLEN; exact FIMGS|].
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| unfold ARM_STACK_A in *; lia| unfold ARM_STACK_A in *; lia]|].
    split.
    - intros P n X1 X2 X3. apply (SLC bi HbiL P n); [unfold ab3_addr, ab3_size in *; lia| unfold ab3_addr, ab3_size in *; lia| exact X3].
    - intros b blk Hb E P n X1 X2 X3. apply (SLC blk (BLB b blk Hb E) P n X1 X2 X3).
  Qed.

   
  Lemma client_placeDR : forall F RNG st LA LBL (m : mem) sp a,
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> actx_siteA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
    sp <= a \/ a < ac_lo F + 4096.
  Proof.
    intros F RNG st LA LBL m sp a HP AOK HC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct HC as [H1|[(iv & Hiv & Hr)|[(b & Hb & Hr)|(a' & Ha' & ->)]]].
    - left. lia.
    - right. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI. unfold ARM_STACK_A in *. lia.
    - right. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb) as (B0 & _ & BB).
      unfold ARM_STACK_A in *. lia.
    - right.
      assert (A47 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [Y|[(iv & Hin & Hr)|(cl & A' & k' & Hin & Hr)]]; [lia| |].
        + pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hin) as HI.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Hin) as HL.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI. lia.
        + pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hin) as (HB0 & _ & HB).
          cbn in HB0, HB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HB0. lia. }
      rewrite shad_shadow_of.
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      unfold HIGHMEM_LO, ARM_STACK_A in *. lia.
  Qed.

   
  Lemma client_keepDR : forall F RNG st LA LBL (m m' : mem) L ids pv lo sp,
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> actx_siteA F -> ac_lo F + 4096 = lo -> lo <= sp ->
    munch ((pv, pv + 112) :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.blk_ivlsA L ids ++ [(lo, sp)]) m m' ->
    wmono psegsAUS m m' ->
    forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
      ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA pv a ->
      ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA L ids a ->
      m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None).
  Proof.
    intros F RNG st LA LBL m m' L ids pv lo sp HP AOK LO LS MU WM a Ha HC NS NX.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite Mem.wa_unsigned by lia. apply outside_forallDR. constructor.
    - cbn [fst snd]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA in NS. lia.
    - apply Forall_app. split.
      + apply blk_ivlsDR. intros b blk Hb E. cbn [fst snd].
        destruct (Z_lt_le_dec a (ab3_addr blk)) as [X|X]; [left; exact X|].
        destruct (Z_lt_le_dec a (ab3_addr blk + ab3_size blk)) as [Y|Y]; [| right; exact Y].
        exfalso. apply NX. exists b, blk. split; [exact Hb|]. split; [exact E| lia].
      + constructor; [| constructor]. cbn [fst snd].
        destruct (client_placeDR F RNG st LA LBL m sp a HP AOK HC) as [X|X]; [right; exact X| left; lia].
  Qed.

   
  Lemma img_keepDR : forall F RNG st LA LBL (m m' : mem) L ids pv lo sp,
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> actx_siteA F -> ac_lo F + 4096 = lo -> lo <= sp ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= pv ->
    (forall b blk, In b ids -> L b = Some blk -> In blk LBL) ->
    munch ((pv, pv + 112) :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.blk_ivlsA L ids ++ [(lo, sp)]) m m' ->
    forall iv x, In iv CI -> fst iv <= x < snd iv -> m' (Mem.wa x) = m (Mem.wa x).
  Proof.
    intros F RNG st LA LBL m m' L ids pv lo sp HP AOK LO LS PVH INL MU iv x IN Hx.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI, PVH.
    apply MU. rewrite Mem.wa_unsigned by (unfold ARM_STACK_A in *; lia). apply outside_forallDR. constructor.
    - cbn [fst snd]. left. lia.
    - apply Forall_app. split.
      + apply blk_ivlsDR. intros b blk Hb E. cbn [fst snd]. left.
        assert (INb : In (to_ablock blk) (LBa F LA LBL))
          by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; right; exact (INL b blk Hb E)).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INb) as (B0 & _ & BB).
        cbn in B0, BB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B0.
        destruct blk as [[p A] k]. unfold ab3_addr. cbn in *. lia.
      + constructor; [| constructor]. cbn [fst snd]. left. unfold ARM_STACK_A in *. lia.
  Qed.

  

  Lemma presF_libDR : forall F RNG RNG' st st' (LA LBL : list ablk3) sp (m m' : mem) (X : Z -> Prop),
    actx_siteA F -> AHEAPa (ac_L F) RNG st (LBa F LA LBL) m ->
    AHEAPa (ac_L F) RNG' st' (LBa F LA LBL) m' -> ac_lo F <= sp -> sp <= ac_sp F ->
    (forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
       ~ X a -> m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)) ->
    (forall a, X a -> exists b, In b (LA ++ LBL) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) ->
    presFA AI F (fun _ => False) m m'.
  Proof.
    intros F RNG RNG' st st' LA LBL sp m m' X AOK HP HP' SPL SPS ZP XB a Ha HC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP') as ND.
    assert (XH : forall x, X x ->
                 exists b, In b (LA ++ LBL) /\ ab3_addr b <= x < ab3_addr b + ab3_size b
                           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)).
    { intros x Xx. destruct (XB x Xx) as (b & Hb & Hr). exists b. split; [exact Hb|]. split; [exact Hr|].
      exact (proj1 (blkA_range AI _ _ _ F LA LBL m' b HP' ltac:(apply in_or_app; right; exact Hb))). }
    assert (XLT : forall x, X x -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= x < ATOP).
    { intros x Xx. destruct (XH x Xx) as (b & _ & Hr & BK).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK |- *. lia. }
    assert (XNS : forall a', 0 <= a' < 2^47 -> ~ X (shadow_of a')).
    { intros a' Ha' Xa.
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      destruct (XH _ Xa) as (b & _ & Hr & BK).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK. unfold SHB, HIGHMEM_LO in SR. lia. }
    assert (APX : forall b, In b (LBa F LA LBL) -> (forall b', In b' (LA ++ LBL) -> b <> to_ablock b') ->
                  forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b <= x
                            < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b -> ~ X x).
    { intros b Hb NE x Hx Xx.
      destruct (XH x Xx) as (b' & Hb' & Hr' & _).
      assert (IN' : In (to_ablock b') (LBa F LA LBL))
        by (apply In_LBa_l; apply in_or_app; right; exact Hb').
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP' Hb IN'
                    (NE b' Hb')) as DJ.
      destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in DJ. lia. }
    unfold aclientA in HC.
    destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
    - apply ZP; [exact Ha| left; lia|]. intros Xa. pose proof (XLT a Xa). unfold ARM_STACK_A in *. lia.
    - assert (INq : In (to_ablock bq) (LBa F LA LBL)) by (apply In_LBa_l; apply in_or_app; left; exact Hb).
      apply ZP; [exact Ha| right; right; left; exists (to_ablock bq); split; [exact INq|]|].
      + destruct bq as [[p A] k]. unfold ab3_addr, ab3_size in Hr. cbn in Hr |- *. lia.
      + apply (APX (to_ablock bq) INq); [| destruct bq as [[p A] k]; unfold ab3_addr, ab3_size in Hr; cbn in Hr |- *; lia].
        intros b' Hb' E. unfold LBa in ND. rewrite map_app in ND.
        apply (nodup_app_apartK (map to_ablock (ac_lb F)) (map to_ablock (LA ++ LBL) ++ ac_fk F) (to_ablock bq) (to_ablock b'));
          [rewrite app_assoc; exact ND| apply in_map; exact Hb| apply in_or_app; left; apply in_map; exact Hb'| exact E].
    - assert (INq : In bq (LBa F LA LBL)) by (apply In_LBa_fk; exact Hb).
      apply ZP; [exact Ha| right; right; left; exists bq; split; [exact INq| exact Hr]|].
      apply (APX bq INq); [| exact Hr].
      intros b' Hb' E. unfold LBa in ND.
      apply (nodup_app_apartK (map to_ablock (ac_lb F ++ LA ++ LBL)) (ac_fk F) (to_ablock b') bq);
        [exact ND| apply in_map; apply in_or_app; right; exact Hb'| exact Hb| symmetry; exact E].
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI.
      apply ZP; [exact Ha| right; left; exists iv; split; [exact Hiv| exact Hr]|].
      intros Xa. pose proof (XLT a Xa). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *. lia.
    - assert (A47 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [Y|(bq & Hb & Hr)]; [lia|].
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP'
                      (In_LBa_fk F LA LBL bq Hb)) as (HB0 & _ & HB).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HB0. lia. }
      destruct Ha' as [Y|(bq & Hb & Hr)].
      + apply ZP; [exact Ha| | exact (XNS a' A47)]. right; right; right. exists a'.
        split; [left; lia| symmetry; apply shad_shadow_of].
      + destruct bq as [[pq|cl] bA bn]; cbn in Hr.
        * destruct (shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pq bA bn a' HP (In_LBa_fk F LA LBL _ Hb) HP'
                      (In_LBa_fk F LA LBL _ Hb) Hr) as [E W].
          split; [exact E| intros _; exact W].
        * apply ZP; [exact Ha| | exact (XNS a' A47)]. right; right; right. exists a'.
          split; [right; right; exists cl, bA, bn; split; [apply In_LBa_fk; exact Hb| exact Hr]|].
          symmetry; apply shad_shadow_of.
  Qed.

  Lemma presFA_weakDR : forall F (W : Z -> Prop) (m m' : mem), presFA AI F (fun _ => False) m m' -> presFA AI F W m m'.
  Proof.
    intros F W m m' P a Ha HC. apply P; [exact Ha|]. unfold aclientA in HC |- *.
    destruct HC as [[H1 _]|[H|[(b & Hb & Hr & _)|[H|(a' & Ha' & _ & E)]]]].
    - left. split; [exact H1| intros []].
    - right. left. exact H.
    - right. right. left. exists b. split; [exact Hb|]. split; [exact Hr| intros []].
    - right. right. right. left. exact H.
    - right. right. right. right. exists a'. split; [exact Ha'|]. split; [intros []| exact E].
  Qed.

   
  Lemma shadow_bandDR : forall a', 0 <= a' < 2 ^ 47 -> SHB <= shadow_of a' < HIGHMEM_LO.
  Proof.
    intros a' Ha'. unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia.
  Qed.

  

  Lemma dcfg_heapDR : forall L RNG st LB (m : mem), AHEAPa L RNG st LB m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.dcfg_okA m.
  Proof.
    intros L RNG st LB m H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.dcfg_okA. split.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.relro_noneA. intros i Hi.
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ H i Hi).
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobRelroHeapA.cfg_shz_heapA AI _ _ _ _ _ H).
  Qed.

   
  Lemma pay_apartDR : forall F RNG st LA LBL (m : mem) (bi bj : ablk3) pv pj n a,
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m ->
    In bi (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA LA) -> pv = ab3_addr bi + 16 -> 16 + 112 <= ab3_size bi ->
    In bj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA LA) -> pj = ab3_addr bj + 16 -> 16 + n <= ab3_size bj ->
    pj <> pv -> pj <= a < pj + n -> ~ (pv <= a < pv + 112).
  Proof.
    intros F RNG st LA LBL m bi bj pv pj n a HP Hbi Epv Hni Hbj Epj Hnj NE Ha Xa.
    assert (IN1 : In (to_ablock bi) (LBa F LA LBL))
      by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; apply pay_arena_InDR; exact Hbi).
    assert (IN2 : In (to_ablock bj) (LBa F LA LBL))
      by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; apply pay_arena_InDR; exact Hbj).
    assert (NEb : to_ablock bi <> to_ablock bj).
    { intros EQ. apply NE. apply (f_equal OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr) in EQ.
      destruct bi as [[p A] k]. destruct bj as [[p' A'] k']. unfold ab3_addr in *. cbn in EQ, Epv, Epj |- *. lia. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN1 IN2 NEb) as DJ.
    destruct bi as [[p A] k]. destruct bj as [[p' A'] k']. unfold ab3_addr, ab3_size in *. cbn in DJ, Epv, Epj, Hni, Hnj. lia.
  Qed.

   
  Lemma lbl_apartDR : forall F RNG st LA LBL (m : mem) (bi : ablk3) pv (blk : ablk3) a,
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m ->
    In bi (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA LA) -> pv = ab3_addr bi + 16 -> 16 + 112 <= ab3_size bi ->
    In blk LBL -> ab3_addr blk <= a < ab3_addr blk + ab3_size blk -> ~ (pv <= a < pv + 112).
  Proof.
    intros F RNG st LA LBL m bi pv blk a HP Hbi Epv Hni Hb Ha Xa.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (IN1 : In (to_ablock bi) (LBa F LA LBL))
      by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; apply pay_arena_InDR; exact Hbi).
    assert (IN2 : In (to_ablock blk) (LBa F LA LBL))
      by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; right; exact Hb).
    assert (NEb : to_ablock bi <> to_ablock blk).
    { intros EQ.
      assert (ND2 : List.NoDup (map to_ablock (ac_lb F ++ LA) ++ (map to_ablock LBL ++ ac_fk F))).
      { replace (map to_ablock (ac_lb F ++ LA) ++ (map to_ablock LBL ++ ac_fk F))
          with (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) by (rewrite !map_app, !app_assoc; reflexivity).
        exact ND. }
      apply (nodup_app_apartK _ _ (to_ablock bi) (to_ablock blk) ND2).
      - apply in_map. apply in_or_app. right. apply pay_arena_InDR. exact Hbi.
      - apply in_or_app. left. apply in_map. exact Hb.
      - exact EQ. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN1 IN2 NEb) as DJ.
    destruct bi as [[p A] k]. destruct blk as [[p' A'] k']. unfold ab3_addr, ab3_size in *. cbn in DJ, Epv, Hni, Ha. lia.
  Qed.

   
  Theorem deflateReset_siteSA_proof : ResetCallSpecA.reset_call (DriverAstrSerializationFrameAU.with_string LIB) hp AI.
  Proof.
    unfold deflateReset_siteSA_stmt.
    intros F RNG sp d s m c slot z ds hnv x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
           x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP MC SPT SP16 SPD DI SLT NTH RA FC.
    apply DriverAstrStreamLawsAU.closed in MC as [MC valid].
    destruct (proj1 (MemInvAc_iff LIB hp AI F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LRp & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN & ERRV & SYS & SBUF & GZ).
    fold (LBa F LA LBL) in HP.
    destruct LRp as (HA & LX).
    set (pv := nthN slot (pws c) 0).
    set (lo := ac_lo F + 4096).
    destruct (callpreDR F RNG d s m c LA LBL errv HA slot z ds hnv pv lo sp x1 fc AOK FP MO LX SLT NTH eq_refl eq_refl
                SPT SP16 SPD RA FC) as (SR & ZP & SA & ZF).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof img_hi_lowDR as IMGT.
    set (L := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL) in *.
    change (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.deflateReset_siteSA.A_DEFLATERESET)
      with (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmt2A.A_DEFLATERESET).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    { eapply (RESET RNG L HA m FR fc) with (lo := lo) (pv := pv) (z := z) (ds := ds).
      1: exact SR. 1: exact ZP. 1: exact SA. 1: exact ZF. 1: exact (dcfg_heapDR _ _ _ _ m HP). }
    intros ms'. unfold dreset_postSA.
    destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:EPR.
    intros POST. cbv beta iota in POST |- *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.zd_retA in POST.
    destruct POST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fc' & m' & EMS & FC' & RCV
                      & MU & WM & MI' & RT' & ST' & SZ' & SR').
    unfold ARM_STACK_A, DEFLATERESET_DEPTH_SA in *.
    assert (USP : bv_unsigned (wz sp) = sp) by (apply MState.unsigned_lit; lia).
    rewrite USP in MU, ST', SZ'.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA in MU. rewrite <- app_comm_cons in MU.
     
    pose proof (dreset_blksDR _ _ _ _ EPR) as EBLK.
     
    pose proof LX as (STc & (TR & SL) & LBr & PM & AP & HL4 & H16 & P16 & DW & ZI & BT).
    assert (Hn : (N.to_nat slot < 16)%nat) by lia.
    pose proof NTH as NTHn. rewrite nthN_nth in NTHn.
    assert (PVn : nth (N.to_nat slot) (pws c) 0 = pv) by (unfold pv; rewrite nthN_nth; reflexivity).
    pose proof (SL (N.to_nat slot) Hn) as SRs. rewrite NTHn, PVn in SRs.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_repA in SRs.
    cbn [h_kind h_p h_n OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.kind_ofA] in SRs.
    destruct SRs as (KND & HPV & IAR & SRD).
     
    pose proof IAR as (bi & Hbi & Epv & Hni).
    assert (HbiL : In bi (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply pay_arena_InDR; exact Hbi).
    pose proof (blkA_range AI _ _ _ F LA LBL m bi HP HbiL) as (BK1 & BK2 & BK3).
    assert (PVH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= pv /\ pv + 112 <= ATOP).
    { clear - BK1 BK3 Epv Hni.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK1 |- *. lia. }
    pose proof (proj2 (di_ids _ DI)) as NDB.
    assert (NDS : List.NoDup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slots_blksA (d_h d)))
      by (eapply Permutation_NoDup; [exact PM| exact NDB]).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as NDLB.
    assert (NDL : List.NoDup (map to_ablock LBL)).
    { unfold LBa in NDLB. apply NoDup_app_remove_r in NDLB. rewrite map_app in NDLB. apply NoDup_app_remove_l in NDLB.
      rewrite map_app in NDLB. apply NoDup_app_remove_l in NDLB. exact NDLB. }
    assert (INL : forall b blk, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA ds) -> L b = Some blk -> In blk LBL)
      by (intros b blk _ E; exact (bmapA_InDR _ _ _ _ E)).
     
    set (XK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA ds)).
    set (X := fun a => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA pv a \/ XK a).
    assert (XKB : forall a, XK a -> exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
    { intros a (b & blk & Hb & E & Hr). exists blk. split; [exact (INL b blk Hb E)| exact Hr]. }
    assert (XB2 : forall a, X a -> exists b, In b (LA ++ LBL) /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
    { intros a [Xa|Xa].
      - exists bi. split; [apply in_or_app; left; apply pay_arena_InDR; exact Hbi|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA in Xa. lia.
      - destruct (XKB a Xa) as (b & Hb & Hr). exists b. split; [apply in_or_app; right; exact Hb| exact Hr]. }
    assert (ZPc : forall a, 0 <= a < 2^64 ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a ->
                  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)).
    { intros a Ha HC NX. exact (client_keepDR F RNG (psa_m s) LA LBL m m' L _ pv lo sp HP AOK eq_refl ltac:(unfold lo; lia) MU WM a Ha HC
                                 (fun Q => NX (or_introl Q)) (fun Q => NX (or_intror Q))). }
    assert (KCIv : forall iv x, In iv CI -> fst iv <= x < snd iv -> m' (Mem.wa x) = m (Mem.wa x))
      by exact (img_keepDR F RNG (psa_m s) LA LBL m m' L _ pv lo sp HP AOK eq_refl ltac:(unfold lo; lia) (proj1 PVH) INL MU).
     
    assert (HP' : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
      constructor.
      { cbn [fst snd]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range. right. left.
        exists (to_ablock bi). split; [apply In_LBa_l; exact HbiL|].
        clear - Epv Hni. destruct bi as [[p A] k]. unfold ab3_addr, ab3_size in *. cbn in *. lia. }
      apply Forall_app. split.
      - apply blk_ivlsDR. intros b blk Hb E. cbn [fst snd].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range. right. left.
        exists (to_ablock blk). split.
        + apply In_LBa_l. apply in_or_app; right; apply in_or_app; right. exact (INL b blk Hb E).
        + destruct blk as [[p A] k]. unfold ab3_addr, ab3_size. cbn. lia.
      - constructor; [| constructor]. cbn [fst snd].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_app_range.
        left. left. unfold lo. lia. }
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.LU_SAME_A_ok srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL m m' d (pws c) LA LBL HA
                  (N.to_nat slot) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |} pv LX Hn) as LU.
    pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT).
     
    assert (XLA : forall a b0, XK a -> In b0 (lib_arenaA LA) -> ~ (ab3_addr b0 <= a < ab3_addr b0 + ab3_size b0)).
    { intros a b0 (b & blk & Hb & E & Hr) Hb0 R0.
      assert (IN1 : In (to_ablock blk) (LBa F LA LBL))
        by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; right; exact (INL b blk Hb E)).
      assert (IN0 : In (to_ablock b0) (LBa F LA LBL))
        by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; exact Hb0).
      assert (NE : to_ablock blk <> to_ablock b0).
      { intros EQ.
        assert (ND2 : List.NoDup (map to_ablock (ac_lb F ++ LA) ++ (map to_ablock LBL ++ ac_fk F))).
        { replace (map to_ablock (ac_lb F ++ LA) ++ (map to_ablock LBL ++ ac_fk F))
            with (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) by (rewrite !map_app, !app_assoc; reflexivity).
          exact NDLB. }
        apply (nodup_app_apartK _ _ (to_ablock b0) (to_ablock blk) ND2).
        - apply in_map. apply in_or_app. right. apply In_lib_arenaA. exact Hb0.
        - apply in_or_app. left. apply in_map. exact (INL b blk Hb E).
        - symmetry. exact EQ. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN1 IN0 NE) as DJ.
      destruct blk as [[p A] k]. destruct b0 as [[p0 A0] k0]. unfold ab3_addr, ab3_size in *. cbn in DJ, Hr, R0. lia. }
    assert (XHI : forall a, XK a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= a < ATOP).
    { intros a (b & blk & Hb & E & Hr).
      assert (INb : In (to_ablock blk) (LBa F LA LBL))
        by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; right; exact (INL b blk Hb E)).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INb) as (B0 & _ & BB).
      cbn in B0, BB. destruct blk as [[p A] k]. unfold ab3_addr, ab3_size in Hr. cbn in *. lia. }
    assert (XSH : forall a', 0 <= a' < 2 ^ 47 -> ~ XK (shadow_of a')).
    { intros a' Ha' (b & blk & Hb & E & Hr).
      pose proof (blkA_range AI _ _ _ F LA LBL m blk HP
                    ltac:(apply in_or_app; right; apply in_or_app; right; exact (INL b blk Hb E))) as (BK & _ & _).
      pose proof (shadow_bandDR a' Ha') as SR0. clear - BK SR0 Hr.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK. unfold SHB, HIGHMEM_LO in SR0. lia. }
    assert (XLBL : forall a j b' blk', (j < 16)%nat -> j <> N.to_nat slot ->
                   In b' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.obj_blksA (h_p (nth j (d_h d) h_empty))) ->
                   L b' = Some blk' -> ab3_addr blk' <= a < ab3_addr blk' + ab3_size blk' -> ~ XK a).
    { intros a j b' blk' Hj Hji Hb' E' R' (b & blk & Hb & E & Hr).
      assert (SELF : In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.obj_blksA (h_p (nth (N.to_nat slot) (d_h d) h_empty))))
        by (rewrite NTHn; exact Hb).
      assert (NEb : b' <> b)
        by (intros Eb; subst b'; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.slots_disjointA _ (N.to_nat slot) j _ NDS
                                          (fun Q => Hji (eq_sym Q)) ltac:(lia) ltac:(lia) SELF Hb')).
      pose proof (bmapA_in_lremDR _ _ _ _ _ E' NEb) as INR.
      pose proof (bmapA_lrem_apartDR _ _ _ _ _ NDL E INR) as NE.
      assert (IN1 : In (to_ablock blk) (LBa F LA LBL))
        by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; right; exact (INL b blk Hb E)).
      assert (IN2 : In (to_ablock blk') (LBa F LA LBL))
        by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; right; exact (bmapA_InDR _ _ _ _ E')).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN1 IN2 NE) as DJ.
      destruct blk as [[p A] k]. destruct blk' as [[p' A'] k']. unfold ab3_addr, ab3_size in *. cbn in DJ, Hr, R'. lia. }
    assert (STI : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.statics_rngA a ->
                  a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI).
    { intros a H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.statics_rngA in H.
      assert (C : AddrAUS.d_dsl_alloc_armed + 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI
                  /\ AddrAUS.d_fa_ready + 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI
                  /\ AddrAUS.d_sc_in + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI
                  /\ AddrAUS.d_sc_out + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI
                  /\ AddrAUS.d_sc_dict + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI
                  /\ AddrAUS.d_sc_win + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI)
        by (vm_compute; repeat split; intro Q; discriminate Q).
      lia. }
    assert (IHI : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ihdr_rangeA a ->
                  a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI).
    { intros a H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ihdr_rangeA in H.
      assert (C : AddrAUS.d_ihdr + 48 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI)
        by (vm_compute; intro Q; discriminate Q).
      lia. }
    assert (LAB : forall a b0, In b0 (lib_arenaA LA) -> ab3_addr b0 <= a < ab3_addr b0 + ab3_size b0 -> a < ATOP).
    { intros a b0 Hb0 R0.
      pose proof (blkA_range AI _ _ _ F LA LBL m b0 HP
                    ltac:(apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; exact Hb0)) as (_ & _ & B3).
      lia. }
    assert (LBB : forall a b0, In b0 LBL -> ab3_addr b0 <= a < ab3_addr b0 + ab3_size b0 -> a < ATOP).
    { intros a b0 Hb0 R0.
      pose proof (blkA_range AI _ _ _ F LA LBL m b0 HP
                    ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb0)) as (_ & _ & B3).
      lia. }
    assert (LBK : forall a b0, In b0 (lib_arenaA LA) \/ In b0 LBL -> ab3_addr b0 <= a < ab3_addr b0 + ab3_size b0 ->
                  0 <= a < 2 ^ 47).
    { intros a b0 [Hb0|Hb0] R0.
      - pose proof (blkA_range AI _ _ _ F LA LBL m b0 HP
                      ltac:(apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; exact Hb0)) as (B1 & B2 & B3).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B1. lia.
      - pose proof (blkA_range AI _ _ _ F LA LBL m b0 HP
                      ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb0)) as (B1 & B2 & B3).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B1. lia. }
     
    assert (KEEPK : forall a, 0 <= a < 2^64 ->
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.statics_rngA a
               \/ tfpA (d_t d) LA HA a
               \/ (exists j, (j < 16)%nat /\ j <> N.to_nat slot
                             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_fpA L (nth j (pws c) 0) (nth j (d_h d) h_empty) a)) ->
              ~ XK a /\ a < lo).
    { intros a Ha R.
      destruct R as [RS|[RT0|(j & Hj & Hji & FPj)]].
      - pose proof (STI a RS). split; [intros Xa; pose proof (XHI a Xa); lia|].
        unfold lo, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *. lia.
      - destruct (TFP m _ LA HA a TR RT0) as [IH0|(b0 & Hb0 & Rb0)].
        + pose proof (IHI a IH0). split; [intros Xa; pose proof (XHI a Xa); lia|].
          unfold lo, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *. lia.
        + split; [intros Xa; exact (XLA a b0 Xa Hb0 Rb0)| pose proof (LAB a b0 Hb0 Rb0); unfold lo; lia].
      - pose proof (SL j Hj) as SRj.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_fpA in FPj.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_repA in SRj.
        destruct (h_p (nth j (d_h d) h_empty)) as [o|] eqn:Ej; [| destruct FPj].
        destruct o as [bs|bs|zj dsj|zj stj|g|f].
        + destruct SRj as (_ & _ & _ & _ & IAj).
          destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.in_lib_arenaA_bytes LA _ _ a IAj FPj) as (b0 & Hb0 & Rb0).
          split; [intros Xa; exact (XLA a b0 Xa Hb0 Rb0)| pose proof (LAB a b0 Hb0 Rb0); unfold lo; lia].
        + destruct SRj as (_ & _ & _ & _ & IAj).
          destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.in_lib_arenaA_bytes LA _ _ a IAj FPj) as (b0 & Hb0 & Rb0).
          split; [intros Xa; exact (XLA a b0 Xa Hb0 Rb0)| pose proof (LAB a b0 Hb0 Rb0); unfold lo; lia].
        + destruct SRj as (_ & _ & IAj & _).
          destruct FPj as [[FS|FB] | (a' & [FS|FB] & ->)].
          * destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.in_lib_arenaA_strm LA _ a IAj FS) as (b0 & Hb0 & Rb0).
            split; [intros Xa; exact (XLA a b0 Xa Hb0 Rb0)| pose proof (LAB a b0 Hb0 Rb0); unfold lo; lia].
          * destruct FB as (b' & blk' & Hb' & E' & R').
            split; [apply (XLBL a j b' blk' Hj Hji); [rewrite Ej; exact Hb'| exact E'| exact R']|].
            pose proof (LBB a blk' (bmapA_InDR _ _ _ _ E') R'). unfold lo; lia.
          * destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.in_lib_arenaA_strm LA _ a' IAj FS) as (b0 & Hb0 & Rb0).
            pose proof (LBK a' b0 (or_introl Hb0) Rb0) as A47.
            split; [exact (XSH a' A47)|].
            pose proof (shadow_bandDR a' A47) as SR0.
            unfold HIGHMEM_LO in *. unfold lo. lia.
          * destruct FB as (b' & blk' & Hb' & E' & R').
            pose proof (LBK a' blk' (or_intror (bmapA_InDR _ _ _ _ E')) R') as A47.
            split; [exact (XSH a' A47)|].
            pose proof (shadow_bandDR a' A47) as SR0.
            unfold HIGHMEM_LO in *. unfold lo. lia.
        + destruct SRj as (_ & _ & IAj & _).
          destruct FPj as [[FS|FB] | (a' & [FS|FB] & ->)].
          * destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.in_lib_arenaA_strm LA _ a IAj FS) as (b0 & Hb0 & Rb0).
            split; [intros Xa; exact (XLA a b0 Xa Hb0 Rb0)| pose proof (LAB a b0 Hb0 Rb0); unfold lo; lia].
          * destruct FB as (b' & blk' & Hb' & E' & R').
            split; [apply (XLBL a j b' blk' Hj Hji); [rewrite Ej; exact Hb'| exact E'| exact R']|].
            pose proof (LBB a blk' (bmapA_InDR _ _ _ _ E') R'). unfold lo; lia.
          * destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.in_lib_arenaA_strm LA _ a' IAj FS) as (b0 & Hb0 & Rb0).
            pose proof (LBK a' b0 (or_introl Hb0) Rb0) as A47.
            split; [exact (XSH a' A47)|].
            pose proof (shadow_bandDR a' A47) as SR0.
            unfold HIGHMEM_LO in *. unfold lo. lia.
          * destruct FB as (b' & blk' & Hb' & E' & R').
            pose proof (LBK a' blk' (or_intror (bmapA_InDR _ _ _ _ E')) R') as A47.
            split; [exact (XSH a' A47)|].
            pose proof (shadow_bandDR a' A47) as SR0.
            unfold HIGHMEM_LO in *. unfold lo. lia.
        + destruct FPj as [FB | (a' & FB & ->)].
          * destruct FB as (b' & blk' & Hb' & E' & R').
            split; [apply (XLBL a j b' blk' Hj Hji); [rewrite Ej; exact Hb'| exact E'| exact R']|].
            pose proof (LBB a blk' (bmapA_InDR _ _ _ _ E') R'). unfold lo; lia.
          * destruct FB as (b' & blk' & Hb' & E' & R').
            pose proof (LBK a' blk' (or_intror (bmapA_InDR _ _ _ _ E')) R') as A47.
            split; [exact (XSH a' A47)|].
            pose proof (shadow_bandDR a' A47) as SR0.
            unfold HIGHMEM_LO in *. unfold lo. lia.
        + destruct FPj. }
     
    assert (PVJ : forall j, (j < 16)%nat -> j <> N.to_nat slot -> h_p (nth j (d_h d) h_empty) <> None ->
                  nth j (pws c) 0 <> pv).
    { intros j Hj Hji Hnj. rewrite <- PVn.
      exact (DW j (N.to_nat slot) Hj Hn Hji Hnj ltac:(rewrite NTHn; cbn; discriminate)
                 ltac:(intros (_ & (fd & FD)); rewrite NTHn in FD; cbn in FD; discriminate FD)). }
    assert (XSS : forall a', 0 <= a' < 2 ^ 47 -> ~ (pv <= shadow_of a' < pv + 112)).
    { intros a' Ha' Xa. pose proof (shadow_bandDR a' Ha') as SR0. clear - BK1 SR0 Xa Epv Hni.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK1. unfold SHB, HIGHMEM_LO in SR0. lia. }
    assert (KEEPS : forall a, 0 <= a < 2^64 ->
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.statics_rngA a
               \/ tfpA (d_t d) LA HA a
               \/ (exists j, (j < 16)%nat /\ j <> N.to_nat slot
                             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_fpA L (nth j (pws c) 0) (nth j (d_h d) h_empty) a)) ->
              ~ (pv <= a < pv + 112)).
    { intros a Ha R.
      destruct R as [RS|[RT0|(j & Hj & Hji & FPj)]].
      - pose proof (STI a RS). intros XSa. lia.
      - intros XSa. apply (AP (N.to_nat slot) a Hn); [left; exists z, ds; rewrite NTHn; reflexivity| rewrite PVn; exact XSa| exact RT0].
      - pose proof (SL j Hj) as SRj.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_fpA in FPj.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_repA in SRj.
        destruct (h_p (nth j (d_h d) h_empty)) as [o|] eqn:Ej; [| destruct FPj].
        assert (NEj : nth j (pws c) 0 <> pv) by (apply (PVJ j Hj Hji); rewrite Ej; discriminate).
        destruct o as [bs|bs|zj dsj|zj stj|g|f].
        + destruct SRj as (_ & _ & _ & _ & (bj & Hbj & Epj & Hnj)).
          exact (pay_apartDR F RNG (psa_m s) LA LBL m bi bj pv _ _ a HP Hbi Epv Hni Hbj Epj Hnj NEj FPj).
        + destruct SRj as (_ & _ & _ & _ & (bj & Hbj & Epj & Hnj)).
          exact (pay_apartDR F RNG (psa_m s) LA LBL m bi bj pv _ _ a HP Hbi Epv Hni Hbj Epj Hnj NEj FPj).
        + destruct SRj as (_ & _ & IAj & _). pose proof IAj as (bj & Hbj & Epj & Hnj).
          destruct FPj as [[FS|FB] | (a' & [FS|FB] & ->)].
          * exact (pay_apartDR F RNG (psa_m s) LA LBL m bi bj pv _ _ a HP Hbi Epv Hni Hbj Epj Hnj NEj FS).
          * destruct FB as (b' & blk' & Hb' & E' & R').
            exact (lbl_apartDR F RNG (psa_m s) LA LBL m bi pv blk' a HP Hbi Epv Hni (bmapA_InDR _ _ _ _ E') R').
          * destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.in_lib_arenaA_strm LA _ a' IAj FS) as (b0 & Hb0 & Rb0).
            exact (XSS a' (LBK a' b0 (or_introl Hb0) Rb0)).
          * destruct FB as (b' & blk' & Hb' & E' & R').
            exact (XSS a' (LBK a' blk' (or_intror (bmapA_InDR _ _ _ _ E')) R')).
        + destruct SRj as (_ & _ & IAj & _). pose proof IAj as (bj & Hbj & Epj & Hnj).
          destruct FPj as [[FS|FB] | (a' & [FS|FB] & ->)].
          * exact (pay_apartDR F RNG (psa_m s) LA LBL m bi bj pv _ _ a HP Hbi Epv Hni Hbj Epj Hnj NEj FS).
          * destruct FB as (b' & blk' & Hb' & E' & R').
            exact (lbl_apartDR F RNG (psa_m s) LA LBL m bi pv blk' a HP Hbi Epv Hni (bmapA_InDR _ _ _ _ E') R').
          * destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.in_lib_arenaA_strm LA _ a' IAj FS) as (b0 & Hb0 & Rb0).
            exact (XSS a' (LBK a' b0 (or_introl Hb0) Rb0)).
          * destruct FB as (b' & blk' & Hb' & E' & R').
            exact (XSS a' (LBK a' blk' (or_intror (bmapA_InDR _ _ _ _ E')) R')).
        + destruct FPj as [FB | (a' & FB & ->)].
          * destruct FB as (b' & blk' & Hb' & E' & R').
            exact (lbl_apartDR F RNG (psa_m s) LA LBL m bi pv blk' a HP Hbi Epv Hni (bmapA_InDR _ _ _ _ E') R').
          * destruct FB as (b' & blk' & Hb' & E' & R').
            exact (XSS a' (LBK a' blk' (or_intror (bmapA_InDR _ _ _ _ E')) R')).
        + destruct FPj. }
    assert (EPS : set_nth (N.to_nat slot) (pws c) pv = pws c) by (rewrite <- PVn; apply set_nth_same_valDR; lia).
    assert (LX' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepAx srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA m'
                    (sd_h d (set_nth (N.to_nat slot) (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |}))
                    (pws c) LA LBL HA).
    { rewrite <- EPS. apply LU.
      -  
        rewrite NTHn. cbn [h_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.obj_blksA]. rewrite EBLK. apply Permutation_refl.
      -  
        intros a Ha R. destruct (KEEPK a Ha R) as (NX & BLO). pose proof (KEEPS a Ha R) as NS.
        split; [| intros Q; apply WM; exact Q].
        apply MU. rewrite Mem.wa_unsigned by lia. apply outside_forallDR. constructor; [cbn [fst snd]; lia|].
        apply Forall_app. split.
        + apply blk_ivlsDR. intros b blk Hb E. cbn [fst snd].
          destruct (Z_lt_le_dec a (ab3_addr blk)) as [Q|Q]; [left; exact Q|].
          destruct (Z_lt_le_dec a (ab3_addr blk + ab3_size blk)) as [Q2|Q2]; [| right; exact Q2].
          exfalso. apply NX. exists b, blk. split; [exact Hb|]. split; [exact E| lia].
        + constructor; [| constructor]. cbn [fst snd]. left. exact BLO.
      -  
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_repA.
        cbn [h_kind h_p h_n OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.kind_ofA].
        split; [exact KND|]. split; [exact HPV|]. split; [exact IAR|].
        exact (proj2 (SREP_DA _ _ _ _ _ _) SR').
      -  
        intros _ a Fa Ta.
        apply (AP (N.to_nat slot) a Hn); [left; exists z, ds; rewrite NTHn; reflexivity| rewrite PVn; exact Fa| exact Ta].
      -  
        intros _ j Hj Hji Hnj. rewrite <- PVn.
        exact (DW j (N.to_nat slot) Hj Hn Hji Hnj ltac:(rewrite NTHn; cbn; discriminate)
                 ltac:(intros (_ & (fd & FD)); rewrite NTHn in FD; cbn in FD; discriminate FD)).
      -  
        apply (zt_slot_resetDR (d_t d) z (zr_strm zr) ds (mkZCall [] 0 z) ds' zr hnv EPR). rewrite <- NTHn.
        exact (ztinv_slot_defDR d (N.to_nat slot) z ds ZI ltac:(lia) ltac:(rewrite NTHn; reflexivity)).
      - exact I. }
     
    set (d' := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.deflateReset_siteSA.def_slot_setSA d slot (zr_strm zr) ds' hnv).
    assert (ED' : d' = sd_h d (set_nthN slot (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |}))
      by reflexivity.
    assert (DI' : dinv d') by (rewrite ED'; exact (dinv_set_defDR d slot z (zr_strm zr) ds ds' hnv DI SLT NTH)).
    assert (HNR : 0 < pv < 2 ^ 64) by exact HPV.
    assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) d' c).
    { pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19
                         & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      rewrite ED'. unfold vm_rel. cbn -[zlength set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth.
      eapply hs_rel_same_sDR; [exact HSR| rewrite (vw_h_len _ WF); exact Hn| exact NTHn| reflexivity| reflexivity|].
      intros pv0 R0 Hp. cbn [h_p] in Hp |- *.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_hp_someA _ _ LAWS).
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_hp_nzA _ _ LAWS _ _ Hp)| lia]. }
    assert (MC' : MemInvAc LIB hp AI F RNG d' s m' c).
    { apply (proj2 (MemInvAc_iff LIB hp AI F RNG d' s m' c)). exists LA, LBL, errv.
      eapply (minvc_close_killA LIB hp AI GS_ACI ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC
                ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG LIB F RNG RNG d d' s s m m' c
                LA LBL LBL errv sp X);
        [exact AOK| exact MO| unfold lo in *; lia| lia| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl
        | exact ZPc| | exact HP'| reflexivity| | exact MI'| exact RT'|
        | | | | | | | | | | | ].
      -  
        intros a [Xa|Xa].
        + left. exists bi. split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.pay_arenaA_sub LA bi Hbi)|].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA in Xa. lia.
        + right. right. exact (XKB a Xa).
      -  
        assert (AEFd : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m d') by (rewrite ED'; first [exact AEF| destruct d; exact AEF]).
        destruct ACI_DSLC as (iv & IN & Lv & Hv).
        assert (KA : forall x, 0 <= x < 2 ^ 64 -> A_DSLC_LO <= x < A_DSLC_HI -> m' (Mem.wa x) = m (Mem.wa x)).
        { intros x Hx0 Hx. apply (KCIv iv x IN). lia. }
        destruct AEFd as (AE1 & AE2 & AE3 & (rest & RL' & AE4)).
        unfold PAEF_BLOCK, PAEF_EXT in *.
        split; [eapply LibRepAP.rw_cells_keepA; [exact AE1|]; intros x Hx0 Hx; apply (KA x Hx0); cbn in Hx; unfold A_DSLC_LO, A_DSLC_HI; lia|].
        split; [eapply LibRepAP.rw_cells_keepA; [exact AE2|]; intros x Hx0 Hx; apply (KA x Hx0); cbn in Hx; unfold A_DSLC_LO, A_DSLC_HI; lia|].
        split; [eapply LibRepAP.rw_cells_keepA; [exact AE3|]; intros x Hx0 Hx; apply (KA x Hx0); cbn in Hx; unfold A_DSLC_LO, A_DSLC_HI; lia|].
        exists rest. split; [exact RL'|].
        eapply LibRepAP.rw_cells_keepA; [exact AE4|]. intros x Hx0 Hx. apply (KA x Hx0).
        assert (S4 : forall l, Z.of_nat (cells_size [CB 4096 l]) = 4096) by (intros l; vm_compute; reflexivity).
        rewrite S4 in Hx. unfold A_DSLC_LO, A_DSLC_HI. lia.
      -  
        destruct (stk_split psegsAUS m (ac_lo F) lo (ac_sp F) STK0 ltac:(unfold lo; lia)) as [SB _].
        apply (stk_merge psegsAUS m' (ac_lo F) lo sp); [| exact ST'| unfold lo; lia].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.stk_munchA; [exact SB| exact MU| exact WM|].
        apply disjoint_forallDR. constructor.
        { cbn [fst snd]. right.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                        (In_LBa_l _ _ _ _ HbiL)) as (B0 & _ & BB).
          destruct bi as [[p A] k]. unfold ab3_addr, ab3_size in *. cbn in *. unfold lo in *. lia. }
        apply Forall_app. split.
        + apply blk_ivlsDR. intros b blk Hb E. cbn [fst snd]. right.
          assert (INb : In (to_ablock blk) (LBa F LA LBL))
            by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; right; exact (INL b blk Hb E)).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INb) as (B0 & _ & BB).
          destruct blk as [[p A] k]. unfold ab3_addr, ab3_size. cbn in *. unfold lo in *. lia.
        + constructor; [| constructor]. cbn [fst snd]. left. unfold lo. lia.
      - exact REL'.
      - exact (di_wf _ DI').
      - rewrite ED'. first [reflexivity| destruct d; reflexivity].
      - rewrite ED'. first [reflexivity| destruct d; reflexivity].
      - rewrite ED'. first [reflexivity| destruct d; reflexivity].
      - rewrite ED'. first [reflexivity| destruct d; reflexivity].
      - exists HA. rewrite ED', set_nthN_set_nth. exact LX'.
      - assert (EDT : d_t d' = d_t d) by (rewrite ED'; first [reflexivity| destruct d; reflexivity]). rewrite EDT.
        destruct ACI_SYS as (iv & IN & L1 & H1).
        eapply sys_cells_agreeSA; [exact SYS|]. intros x Hx. apply (KCIv iv x IN). lia.
      - eapply sbufs_cellsA_agree; [exact SBUF|].
        intros x [Hx|[Hx|[Hx|Hx]]];
          [destruct ACI_SB_IO as (iv & IN & L1 & H1)| destruct ACI_SB_FILE as (iv & IN & L1 & H1)
          | destruct ACI_SB_ASTR as (iv & IN & L1 & H1)| destruct ACI_SB_WIN as (iv & IN & L1 & H1)];
          apply (KCIv iv x IN); lia.
      - intros j g Hj Hg.
        assert (EH : d_h d' = set_nthN slot (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |})
          by (rewrite ED'; first [reflexivity| destruct d; reflexivity]).
        assert (ES : d_steps d' = d_steps d) by (rewrite ED'; first [reflexivity| destruct d; reflexivity]).
        rewrite ES. apply (GZ j g Hj). rewrite EH, nthN_nth, set_nthN_set_nth in Hg.
        rewrite nthN_nth. revert Hg.
        apply (nth_set_nth_P (fun e => h_p e = Some (ZO_gz g))). cbn. discriminate.
      - apply StdoutGrantAU.from_image_shadow. intros a inside.
        assert (a47:0<=a<2^47).
        { destruct inside as (iv & hin & range). pose proof (AMalloc_iface.AI_aci_img AI _ hin).
          pose proof (AMalloc_iface.AI_aci_lo AI _ hin). unfold ABase.AIMG_HI in *;lia. }
        apply ZPc.
        + unfold shadow_of,SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations;lia.
        + right;right;right;exists a. split;[right;left;exact inside|symmetry;apply KillKitSA.shad_shadow_of].
        + eapply ZdKillCloseAS.x_not_shadow;[exact HP| |exact a47].
          intros u [strm|blk].
          * left;exists bi. split;[exact (LibRepAP.pay_arenaA_sub LA bi Hbi)|].
            unfold LibRepA.fp_strmA in strm;lia.
          * right;right;exact (XKB u blk). }
     
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, fc', m'.
    split; [exact EMS|]. split; [exact FC'|]. split; [exact RCV|].
    split.
{ apply DriverAstrStreamLawsAU.closed. split;[exact MC'|].
  eapply SAU_fr_RK.astr_ok_keepSAU;[|exact valid].
  intros a range. split;[|apply WM]. destruct ACI_SB_ASTR as (iv & listed & lower & upper).
  apply (KCIv iv a listed). change (AddrAUS.d_sc_astr<=a<AddrAUS.d_sc_astr+40001) in range. lia. }
split; [exact DI'|].
    split.
    { apply presFA_weakDR.
      exact (presF_libDR F RNG RNG (psa_m s) (psa_m s) LA LBL sp m m' X AOK HP HP' ltac:(unfold lo in *; lia) ltac:(lia) ZPc XB2). }
    split; [exact WM|].
    intros a Ha. apply MU. rewrite Mem.wa_unsigned by lia. apply outside_forallDR.
    constructor; [cbn [fst snd]; right; destruct PVH as [_ PV2]; unfold lo in *; lia|]. apply Forall_app. split.
    - apply blk_ivlsDR. intros b blk Hb E. cbn [fst snd]. right. unfold lo in *.
      pose proof (blkA_range AI _ _ _ F LA LBL m blk HP
                    ltac:(apply in_or_app; right; apply in_or_app; right; exact (INL b blk Hb E))) as (_ & _ & B3).
      lia.
    - constructor; [| constructor]. cbn [fst snd]. right. lia.
  Qed.
End DResetSiteSAProof.
