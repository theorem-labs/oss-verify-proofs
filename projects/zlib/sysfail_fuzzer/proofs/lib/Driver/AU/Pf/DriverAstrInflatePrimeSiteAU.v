(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateBits Require BitsCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SAU_fr_RK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSerializationFrameAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_iprwStmt A_primeStmt ZiRepA A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibLawsSlotSetA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2 InflateCarrier InflateCarT.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import deflateReset_siteSA_proof.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import inflatePrime_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.   Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation footprintA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.

Lemma iprime_fieldsI : forall s bits value s' rc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateApi2.inflatePrime_m s bits value = (s', rc) ->
  is_self_blk s' = is_self_blk s /\ is_window_blk s' = is_window_blk s /\ is_head s' = is_head s
  /\ is_reqbits s' = is_reqbits s /\ is_reqwrap s' = is_reqwrap s /\ is_wrap s' = is_wrap s /\ is_flags s' = is_flags s.
Proof.
  intros s bits value s' rc E. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateApi2.inflatePrime_m in E.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inflate.inflateStateCheck s); [injection E as <- _; repeat split|].
  destruct (bits =? 0); [injection E as <- _; repeat split|].
  destruct (bits <? 0); [injection E as <- _; repeat split|].
  destruct (_ || _); injection E as <- _; repeat split.
Qed.

Lemma iprime_blksI : forall s bits value s' rc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateApi2.inflatePrime_m s bits value = (s', rc) ->
  inf_blksA s' = inf_blksA s.
Proof.
  intros s bits value s' rc E. destruct (iprime_fieldsI _ _ _ _ _ E) as (E1 & E2 & _).
  unfold inf_blksA. rewrite E1, E2. reflexivity.
Qed.

Lemma iprime_carsI : forall s bits value s' rc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateApi2.inflatePrime_m s bits value = (s', rc) ->
  CARS s -> CARS s'.
Proof.
  intros s bits value s' rc E (C & Q & W).
  destruct (iprime_fieldsI _ _ _ _ _ E) as (_ & _ & _ & R1 & R2 & R3 & R4).
  split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarrier.car_prime _ _ _ _ _ E C)|].
  split.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARq in *. rewrite R1, R2. exact Q.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARw in *. rewrite R2, R3, R4.
    destruct W as (W1 & W2 & W3 & W4). split; [exact W1|]. split; [exact W2|]. split; [exact W3|].
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.cart_ctq _ _
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarT.prime_ctq _ _ _ _ _ E) W4).
Qed.

Lemma slot_after_prime : forall t z ds bits value ds' rcv n,
  InflateApi2.inflatePrime_m ds bits value = (ds', rcv) ->
  zt_slot_okA t {| h_kind := K_INF; h_p := Some (ZO_inf z ds); h_n := n |} ->
  zt_slot_okA t {| h_kind := K_INF; h_p := Some (ZO_inf z ds'); h_n := n |}.
Proof.
  intros t z ds bits value ds' rcv n E [head cars]. split.
  - destruct (iprime_fieldsI _ _ _ _ _ E) as (_ & _ & H & _).
    cbn [h_p]. rewrite H. exact head.
  - apply (iprime_carsI _ _ _ _ _ E cars).
Qed.

Lemma dinv_set_inf : forall (d : DS) slot z z' ds ds' n, dinv d -> (slot < 16)%N ->
  nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ds); h_n := n |} ->
  dinv (sd_h d (set_nthN slot (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z' ds'); h_n := n |})).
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

Section InflatePrimeSite.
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

  Hypothesis SREP_IA : forall m L HA pv z ds,
    srep_infA m L HA pv z ds <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA m L HA pv z ds.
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

  Lemma open_stream : forall F RNG (d : DS) s m c LA LBL errv HA (slot : N) z ds hn pv lo sp (ra : word) (fc : bv 32),
    actx_siteA F -> fpA F RNG ->
    MemInvAo LIB hp AI F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepAx srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA m d (pws c) LA LBL HA ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    ac_lo F + 4096 = lo -> sp <= ac_sp F - 32 -> sp mod 16 = 0 -> ac_sp F - ARM_STACK_A + INFLATEPRIME_DEPTH_SA <= sp ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL) HA pv z ds
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.zi_preA m lo (wz sp) ra fc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iprwStmt.IPR_STACK_A
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.zi_apartA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL) pv ds lo (wz sp)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.zi_fpA RNG m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL) pv ds (wz sp)
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iprwStmt.IPR_STACK_A.
  Proof.
    intros F RNG d s m c LA LBL errv HA slot z ds hn pv lo sp ra fc AOK FP MO LX SLT NTH PWS LO1 SPT SP16 SPD RA FC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LRp & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN & _).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof img_hi_lowDR as IMGT.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iprwStmt.IPR_STACK_A, INFLATEPRIME_DEPTH_SA in *.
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
    assert (BLB : forall b blk, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA ds) ->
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
    split; [exact (proj1 (SREP_IA _ _ _ _ _ _) SRD)|].
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.zi_preA.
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
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.zi_apartA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.strm_ivlsIA.
      rewrite MState.unsigned_lit by (unfold ARM_STACK_A in *; lia). constructor.
      - cbn [fst snd]. right. unfold ab3_addr, ab3_size, ARM_STACK_A in *. lia.
      - apply blk_ivlsDR. intros b blk Hb E. cbn [fst snd]. right.
        pose proof (blkA_range AI _ _ _ F LA LBL m blk HP (BLB b blk Hb E)) as (_ & _ & X).
        unfold ARM_STACK_A in *. lia. }
    unfold A_irwStmt.zi_fpA, A_irwStmt.zi_strm_fpA.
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

  

  Theorem prime : inflatePrime_siteSA_stmt (DriverAstrSerializationFrameAU.with_string LIB) hp AI.
  Proof.
    unfold inflatePrime_siteSA_stmt.
    intros F RNG sp d s m c slot z ds hnv bits value x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
           x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP MC SPT SP16 SPD DI SLT NTH BR VR RA FC.
    apply DriverAstrStreamLawsAU.closed in MC as [MC valid].
    destruct (proj1 (MemInvAc_iff LIB hp AI F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LRp & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN & ERRV & SYS & SBUF & GZ).
    fold (LBa F LA LBL) in HP.
    destruct LRp as (HA & LX).
    set (pv := nthN slot (pws c) 0).
    set (lo := ac_lo F + 4096).
    destruct (open_stream F RNG d s m c LA LBL errv HA slot z ds hnv pv lo sp x1 fc AOK FP MO LX SLT NTH eq_refl eq_refl
                SPT SP16 SPD RA FC) as (SR & ZP & SA & ZF).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof img_hi_lowDR as IMGT.
    set (L := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL) in *.
    change (wz A_INFLATEPRIME_SITE) with (wz A_primeStmt.A_IPR).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    { eapply (BitsCombined.prime RNG m L HA FR fc) with (lo := lo) (pv := pv) (z := z) (ist := ds);
        [exact SR | exact ZP | exact SA | exact ZF | exact BR | exact VR]. }
    intros ms'. unfold iprime_postSA.
    destruct (InflateApi2.inflatePrime_m ds bits value) as [ds' zr] eqn:EPR.
    intros POST. cbv beta iota in POST |- *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.zi_retA in POST.
    destruct POST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fc' & m' & EMS & FC' & RCV
                      & MU & WM & MI' & RT' & ST' & SZ' & SR').
    unfold ARM_STACK_A, INFLATEPRIME_DEPTH_SA in *.
    assert (USP : bv_unsigned (wz sp) = sp) by (apply MState.unsigned_lit; lia).
    rewrite USP in MU, ST', SZ'.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.strm_ivlsIA in MU. rewrite <- app_comm_cons in MU.
    pose proof (iprime_blksI _ _ _ _ _ EPR) as EBLK.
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
    assert (INL : forall b blk, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA ds) -> L b = Some blk -> In blk LBL)
      by (intros b blk _ E; exact (bmapA_InDR _ _ _ _ E)).
    set (XK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA ds)).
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
                  (N.to_nat slot) {| h_kind := K_INF; h_p := Some (ZO_inf z ds'); h_n := hnv |} pv LX Hn) as LU.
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
      - intros XSa. apply (AP (N.to_nat slot) a Hn); [right; exists z, ds; rewrite NTHn; reflexivity| rewrite PVn; exact XSa| exact RT0].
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
                    (sd_h d (set_nth (N.to_nat slot) (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z ds'); h_n := hnv |}))
                    (pws c) LA LBL HA).
    { rewrite <- EPS. apply LU.
      - rewrite NTHn. cbn [h_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.obj_blksA]. rewrite EBLK. apply Permutation_refl.
      - intros a Ha R. destruct (KEEPK a Ha R) as (NX & BLO). pose proof (KEEPS a Ha R) as NS.
        split; [| intros Q; apply WM; exact Q].
        apply MU. rewrite Mem.wa_unsigned by lia. apply outside_forallDR. constructor; [cbn [fst snd]; lia|].
        apply Forall_app. split.
        + apply blk_ivlsDR. intros b blk Hb E. cbn [fst snd].
          destruct (Z_lt_le_dec a (ab3_addr blk)) as [Q|Q]; [left; exact Q|].
          destruct (Z_lt_le_dec a (ab3_addr blk + ab3_size blk)) as [Q2|Q2]; [| right; exact Q2].
          exfalso. apply NX. exists b, blk. split; [exact Hb|]. split; [exact E| lia].
        + constructor; [| constructor]. cbn [fst snd]. left. exact BLO.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_repA.
        cbn [h_kind h_p h_n OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.kind_ofA].
        split; [exact KND|]. split; [exact HPV|]. split; [exact IAR|].
        exact (proj2 (SREP_IA _ _ _ _ _ _) SR').
      - intros _ a Fa Ta.
        apply (AP (N.to_nat slot) a Hn); [right; exists z, ds; rewrite NTHn; reflexivity| rewrite PVn; exact Fa| exact Ta].
      - intros _ j Hj Hji Hnj. rewrite <- PVn.
        exact (DW j (N.to_nat slot) Hj Hn Hji Hnj ltac:(rewrite NTHn; cbn; discriminate)
                 ltac:(intros (_ & (fd & FD)); rewrite NTHn in FD; cbn in FD; discriminate FD)).
      - apply (slot_after_prime (d_t d) z ds bits value ds' zr hnv EPR). rewrite <- NTHn.
        exact (LibLawsSlotSetA.ztinv_slotA d (N.to_nat slot) ZI ltac:(lia)).
      - exact I. }
    set (d' := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsSlotSetA.inf_slot_setA d slot z ds' hnv).
    assert (ED' : d' = sd_h d (set_nthN slot (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z ds'); h_n := hnv |}))
      by reflexivity.
    assert (DI' : dinv d') by (rewrite ED'; exact (dinv_set_inf d slot z z ds ds' hnv DI SLT NTH)).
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
      - intros a [Xa|Xa].
        + left. exists bi. split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.pay_arenaA_sub LA bi Hbi)|].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA in Xa. lia.
        + right. right. exact (XKB a Xa).
      - assert (AEFd : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m d') by (rewrite ED'; first [exact AEF| destruct d; exact AEF]).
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
      - destruct (stk_split psegsAUS m (ac_lo F) lo (ac_sp F) STK0 ltac:(unfold lo; lia)) as [SB _].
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
        assert (EH : d_h d' = set_nthN slot (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z ds'); h_n := hnv |})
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
End InflatePrimeSite.
