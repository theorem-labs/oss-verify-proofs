(** *                 the P twin of               , inflateEnd at a hook kind, srep-level (unit-d;          ,                     /       ).

    ZcHkStmtIP.inflateEnd_hkP hk req is inflateEnd's contract over the representation (srep_inf_h hk). It follows from
    the byte-level walk at that hook kind (pc-inflate's ZiEndWalkP.end_walkP at the fa hooks, unit-d's
    ZiEndWalkZP.end_walkZ at zlib's zcalloc / zcfree) by ONE bridge over hk, [srep_end_bytes]. The bridge is the
    srep-to-bytes step KILL_INF_U does inline (ZiKillU), at any hook kind:
    - the SEQ twin keeps the mode and the two block ids;
    - zsrep's four cells are the walk's zs4 cells (opaque 0);
    - is6's strm / mode / window cells are rw cells inside the struct's writable range;
    - isk_blocks names the state's and the window's blocks;
    - isk_apart with isk_inv keeps the two ids distinct.
    [inflateEnd_zcP] / [inflateEnd_faP] are the two instances. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP ZRepP RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.


From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiCopyWalkP ZiRepP ZiEndWalkP ZiEndWalkPProof ZiEndWalkZP IS6P. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require HookP.   (*      HookP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcHkStmtIP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiStmtDP.   (*      ZiStmtDP -> Tr2 *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** SEQ's core tuple keeps the mode and the two block ids (ZiKillU.seq_core3) *)
Lemma seq_core3h : forall s s', InflateIeq.SEQ s s' ->
  is_mode s' = is_mode s /\ is_self_blk s' = is_self_blk s /\ is_window_blk s' = is_window_blk s.
Proof. intros s s' (E & _). unfold InflateIeq.icoreq in E. injection E. intros. repeat split; assumption. Qed.

Section B.
  Context {rc : runConstT}.

  Lemma wr_at_subh : forall (m : mem) A n A' n', wr_at psegs m A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
    wr_at psegs m A' n'.
  Proof.
    intros m A n A' n' (H0 & H1 & H) L1 L2 L3. split; [lia|]. split; [lia|]. intros j Hj.
    replace (A' + j) with (A + (A' - A + j)) by lia. apply H. lia.
  Qed.

  (** an is6 cell inside the struct's writable range is an rw cell (ZiKillU.cell_rw_C8 / _C4) *)
  Lemma cell_rw_C8h : forall (m : mem) a v A n, MemRel.cell psegs m a 8 v -> wr_at psegs m A n -> A <= a -> a + 8 <= A + n ->
    rw_cells psegs m a [C8 (Z_to_bv 64 v)].
  Proof.
    intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
    split; [apply (CellBridge.cell_ro_cells_C8 psegs); [exact C| lia| lia]|]. cbn. eapply wr_at_subh; [exact W| lia| lia| lia].
  Qed.
  Lemma cell_rw_C4h : forall (m : mem) a v A n, MemRel.cell psegs m a 4 v -> wr_at psegs m A n -> A <= a -> a + 4 <= A + n ->
    rw_cells psegs m a [C4 (Z_to_bv 64 v)].
  Proof.
    intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
    split; [apply (CellBridge.cell_ro_cells_C4 psegs); [exact C| lia| lia]|]. cbn. eapply wr_at_subh; [exact W| lia| lia| lia].
  Qed.

  (** ** The bridge: srep_inf_h hk gives the walk's byte premises at hk's constants *)
  Theorem srep_end_bytes : forall hk (m : mem) L HA pv z s, 0 <= ZRepP.hk_hdr hk ->
    ZiRepP.srep_inf_h hk m L HA pv z s ->
    exists S W,
      rw_cells psegs m (pv + 56) (ZiEndWalkP.zs4_cells S (ZRepP.hk_za hk) (ZRepP.hk_zf hk) 0)
      /\ 0 < pv /\ pv mod 8 = 0
      /\ rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (is_mode s))]
      /\ rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)]
      /\ 0 < S /\ S + ZiCopyWalkP.IST_SIZE <= 2^47 /\ S mod 8 = 0
      /\ Inflate.inflateStateCheck s = false
      /\ (exists bS, L (is_self_blk s) = Some bS /\ S = blk_addr bS + ZRepP.hk_hdr hk
                     /\ S + ZiCopyWalkP.IST_SIZE <= blk_addr bS + blk_size bS)
      /\ match is_window_blk s with
         | Some bw => exists bW, L bw = Some bW /\ W = blk_addr bW + ZRepP.hk_hdr hk /\ bw <> is_self_blk s
         | None => W = 0
         end.
  Proof.
    intros hk m L HA pv z s H0 (s' & (SQ & _) & S & W & h & SAt).
    destruct (seq_core3h s s' SQ) as (EMD & ESF & EWB).
    destruct SAt as (ZSr & GZ & SC & AR & WN & RG & BLK & WRb & APt & IV).
    destruct ZSr as (C1 & C2 & C3 & C4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & _).
    pose proof (IS6P.is6_strm _ _ _ _ SC) as CSTRM. pose proof (IS6P.is6_mode _ _ _ _ SC) as CMODE.
    pose proof (IS6P.is6_window _ _ _ _ SC) as CWIN.
    cbn [ISLayout.q_strm ISLayout.q_window is_mode iset_head] in CSTRM, CMODE, CWIN.
    rewrite EMD in CMODE.
    destruct WRb as (WRS & _). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in WRS.
    destruct BLK as ((bS & LS & ES & RS) & GW).
    destruct IV as (S8 & (SLO & _) & SHI & WE & WP & _). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in SHI, RS.
    destruct RG as (MR & _). unfold HEAD, SYNC in MR.
    rewrite ESF in LS. rewrite EWB in GW, WE.
    exists S, W.
    split; [apply ZiEndWalkPProof.zs4_cells_split; split; [exact C1| split; [exact C2| split; [exact C3| exact C4]]]|].
    split; [exact PV0|]. split; [exact PV8|].
    split.
    { apply ZiEndWalkPProof.strm_mode_split. split.
      - eapply cell_rw_C8h; [rewrite Z.add_0_r in CSTRM; exact CSTRM| exact WRS| lia| lia].
      - eapply cell_rw_C4h; [exact CMODE| exact WRS| lia| lia]. }
    split; [eapply cell_rw_C8h; [exact CWIN| exact WRS| lia| lia]|].
    split; [lia|]. split; [unfold ZiCopyWalkP.IST_SIZE; lia|]. split; [exact S8|].
    split.
    { unfold Inflate.inflateStateCheck. rewrite <- EMD. unfold HEAD, SYNC. apply orb_false_iff.
      split; apply Z.ltb_ge; lia. }
    split; [exists bS; split; [exact LS|]; split; [exact ES| unfold ZiCopyWalkP.IST_SIZE; lia]|].
    destruct (is_window_blk s) as [bw|] eqn:EWs; cbn [ZRepP.ogrant_at_hz] in GW.
    - destruct GW as (bW & LW & EW' & RW). exists bW. split; [exact LW|]. split; [exact EW'|].
      intros Ebw. subst bw. rewrite LS in LW. injection LW as <-.
      assert (WNZ : W <> 0) by (intros W0; apply (proj1 WE) in W0; discriminate W0).
      destruct (WP WNZ) as (_ & WL & _).
      destruct APt as (_ & AW). destruct (AW WNZ) as (_ & AWS).
      pose proof (Z.pow_pos_nonneg 2 (is_wbits s') ltac:(lia) ltac:(lia)).
      unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in AWS. lia.
    - exact GW.
  Qed.

  (** ** The two instances *)
  Theorem inflateEnd_zcP : forall req, ZiEndWalkZP.end_walkZ req -> ZcHkStmtIP.inflateEnd_hkP ZRepP.HK_ZC req.
  Proof.
    intros req WALK. unfold ZcHkStmtIP.inflateEnd_hkP.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab errv HA s z pv SR HP LR NDB ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM PVR PVA PVS.
    destruct (srep_end_bytes ZRepP.HK_ZC m _ HA pv z s ltac:(cbn; lia) SR)
      as (S & W & ZS & PV0 & PV8 & CS & CW & S0 & SH & S8 & ISC & (bS & BS & ES & RS) & BW).
    cbn [ZRepP.hk_za ZRepP.hk_zf ZRepP.hk_hdr ZRepP.HK_ZC] in ZS, ES, BW. rewrite Z.add_0_r in ES.
    pose proof (bmap_In _ _ _ _ BS) as INS.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bS HP ltac:(apply in_or_app; right; exact INS)) as (RS1 & _).
    assert (PVH : pv + ZiCopyWalkP.ZS_SIZE <= 2^47) by (unfold ZiCopyWalkP.ZS_SIZE; unfold ZiStmtDP.ZSTRM_SIZE' in PVA; lia).
    assert (RCS : rclient_range (LB ++ LBL) (bv_unsigned sp) S ZiCopyWalkP.IST_SIZE)
      by (right; right; exists bS; split; [apply in_or_app; right; exact INS| lia]).
    assert (BS' : exists bS0, bmap (d_blocks d) LBL (is_self_blk s) = Some bS0 /\ S = blk_addr bS0) by (exists bS; auto).
    assert (BW' : match is_window_blk s with
                  | Some bw => exists bW, bmap (d_blocks d) LBL bw = Some bW /\ W = blk_addr bW /\ bw <> is_self_blk s
                  | None => W = 0
                  end).
    { destruct (is_window_blk s) as [bw|]; [destruct BW as (bW & LW & EW & NE); exists bW; rewrite Z.add_0_r in EW; auto| exact BW]. }
    eapply implM_mono.
    { exact (WALK d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                lo ab errv s z pv S W 0 (is_mode s) HP LR NDB ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM ZS PV0 PVH PV8
                PVR PVA CS CW S0 SH S8 RCS eq_refl ISC BS' BW'). }
    intros [zr d'] s' ms' POST. cbv beta iota in POST.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                      & EMS & FRM' & EZR & ED' & HP' & SO' & MI' & ST' & ERR' & AUX' & ZS' & RP').
    apply ZiEndWalkPProof.zs4_cells_split in ZS'. destruct ZS' as (ZST' & _).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m'.
    repeat (split; [eassumption|]). exact RP'.
  Qed.

  Theorem inflateEnd_faP : ZiEndWalkP.end_walkP -> ZcHkStmtIP.inflateEnd_hkP ZRepP.HK_FA req_fa.
  Proof.
    intros WALK. unfold ZcHkStmtIP.inflateEnd_hkP.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab errv HA s z pv SR HP LR NDB ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM PVR PVA PVS.
    destruct (srep_end_bytes ZRepP.HK_FA m _ HA pv z s ltac:(cbn; unfold ZRepP.HOOK_HDR; lia) SR)
      as (S & W & ZS & PV0 & PV8 & CS & CW & S0 & SH & S8 & ISC & (bS & BS & ES & RS) & BW).
    cbn [ZRepP.hk_za ZRepP.hk_zf ZRepP.hk_hdr ZRepP.HK_FA] in ZS, ES, BW. unfold ZRepP.HOOK_HDR in ES.
    pose proof (bmap_In _ _ _ _ BS) as INS.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ bS HP ltac:(apply in_or_app; right; exact INS)) as (RS1 & _).
    assert (PVH : pv + ZiCopyWalkP.ZS_SIZE <= 2^47) by (unfold ZiCopyWalkP.ZS_SIZE; unfold ZiStmtDP.ZSTRM_SIZE' in PVA; lia).
    assert (RCS : rclient_range (LB ++ LBL) (bv_unsigned sp) S ZiCopyWalkP.IST_SIZE)
      by (right; right; exists bS; split; [apply in_or_app; right; exact INS| lia]).
    assert (BS' : exists bS0, bmap (d_blocks d) LBL (is_self_blk s) = Some bS0 /\ S = blk_addr bS0 + HookP.HOOK_HDR)
      by (exists bS; split; [exact BS| unfold HookP.HOOK_HDR; exact ES]).
    eapply implM_mono.
    { exact (WALK d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                lo ab errv s z pv S W 0 (is_mode s) HP LR NDB ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM ZS PV0 PVH PV8
                PVR PVA CS CW S0 SH S8 RCS eq_refl ISC BS' BW). }
    intros [zr d'] s' ms' POST. cbv beta iota in POST.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                      & EMS & FRM' & EZR & ED' & HP' & SO' & MI' & ST' & ERR' & AUX' & ZS' & RP').
    apply ZiEndWalkPProof.zs4_cells_split in ZS'. destruct ZS' as (ZST' & _).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m'.
    repeat (split; [eassumption|]). exact RP'.
  Qed.

  (** ** From free's contract alone (the walks' discharges) *)
  Theorem inflateEnd_zcP_ok : rfree_stmt -> ZcHkStmtIP.inflateEnd_hkP ZRepP.HK_ZC req_zc.
  Proof. intros FREE. apply inflateEnd_zcP. exact (ZiEndWalkZP.end_walkZ_ok FREE req_zc). Qed.

  Theorem inflateEnd_faP_ok : rfree_stmt -> ZcHkStmtIP.inflateEnd_hkP ZRepP.HK_FA req_fa.
  Proof. intros FREE. apply inflateEnd_faP. exact (ZiEndWalkPProof.end_walkP_ok FREE). Qed.
End B.
