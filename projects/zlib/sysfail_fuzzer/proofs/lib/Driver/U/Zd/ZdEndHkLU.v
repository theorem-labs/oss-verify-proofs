(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u DS6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookRawUProof ZiEndWalkU ZiEndWalkUProof ZiEndHkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require HookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdEndWalk1U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdEndWalk1ZU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHookU ZcHkStmtU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdEndHkU ZdEndWalk1ZLU ZdEndWalk1LU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
Section BL.
  Context {rc : runConstT}.
  Definition deflateEnd_hkUL (hk : ZRepU.hook_kind) (req : Z -> Z -> Z) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word) (HA : Z -> option Z)
           (ds : deflate_state) (z : zstrm) (pv : Z),
      ZdRepU.srep_def_h hk m (bmap (d_blocks d) LBL) HA pv z ds ->
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> List.NoDup (map fst (d_blocks d)) ->
      rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m ->
      stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZdEndWalk1U.DE_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab ->
      ab <= 2^47 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      rclient_range (LB ++ lrems (ZdEndWalk1U.de_frees ds) (d_blocks d) LBL) (bv_unsigned sp) pv ZdStmtDU.ZSTRM_SIZE -> pv + ZdStmtDU.ZSTRM_SIZE <= ab ->
      (pv + ZdStmtDU.ZSTRM_SIZE <= lo \/ bv_unsigned sp <= pv) ->
      implM psegsUS (zliftD raw_malloc raw_free req G0 (fun hk' => Deflate.deflateEnd_m hk' ds (mkZCall [] 0 z)) d) st
        (fun r st' ms' => let '(zr, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1' a2' a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR (ret_pc ra) fc' None m' (seg_rom psegsUS)
             /\ frm0 fc'
             /\ zr = zret0 z (if ds_status ds =? BUSY_STATE then Z_DATA_ERROR else Z_OK)
             /\ d' = sd_alloc_n (sd_blocks d (brems (ZdEndWalk1U.de_frees ds) (d_blocks d))) (d_alloc_n d)
             /\ RHEAP st' (LB ++ lrems (ZdEndWalk1U.de_frees ds) (d_blocks d) LBL) m' /\ ps_so st' = ps_so st
             /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
             /\ rw_cells psegsUS m' (pv + AddrUS.o_z_stream__state) [C8 (Z_to_bv 64 0)]
             /\ rpres (LB ++ lrems (ZdEndWalk1U.de_frees ds) (d_blocks d) LBL) (bv_unsigned sp)
                  (fun a => pv + AddrUS.o_z_stream__state <= a < pv + AddrUS.o_z_stream__state + 8) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrUS.f_deflateEnd) fc None m (seg_rom psegsUS)).
  Theorem deflateEnd_zcUL : forall req, ZdEndWalk1ZLU.dend_walkZL req -> deflateEnd_hkUL ZRepU.HK_ZC req.
  Proof.
    intros req WALK. unfold deflateEnd_hkUL.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab errv HA ds z pv SR HP LR NDB ERR AUX MI ST ATL LOSP SPAB AB TP RAE FRM PVR PVA PVS.
    destruct (ZdEndHkU.srep_dend_bytes ZRepU.HK_ZC m _ HA pv z ds ltac:(cbn; lia) SR)
      as (S & PB & HD & PR & WN & ZS & PV0 & PV8 & CS & CST & C16 & C96 & C112 & C120 & S0 & SH & S8 & CHK & STR
          & (bS & BS & ES & RS) & DPB & DHD & DPR & DWN & NDF).
    cbn [ZRepU.hk_za ZRepU.hk_zf ZRepU.hk_hdr ZRepU.HK_ZC] in ZS, ES, DPB, DHD, DPR, DWN. rewrite Z.add_0_r in ES.
    assert (PVH : pv + 112 <= 2^47) by (unfold ZdStmtDU.ZSTRM_SIZE in PVA; lia).
    assert (BS' : exists bS0, bmap (d_blocks d) LBL (ds_self_blk ds) = Some bS0 /\ S = blk_addr bS0
                              /\ S + 5968 <= blk_addr bS0 + blk_size bS0) by (exists bS; auto).
    eapply implM_mono.
    { exact (WALK d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                lo ab errv ds z pv S 0 PB HD PR WN HP LR NDB ERR AUX MI ST ATL LOSP SPAB AB TP ZS PV0 PVH PV8 PVR PVA PVS
                CS CST C16 C96 C112 C120 S0 SH S8 CHK STR BS' (ZdEndHkU.hptr_dptrZ _ _ _ _ DPB) (ZdEndHkU.hptr_dptrZ _ _ _ _ DHD)
                (ZdEndHkU.hptr_dptrZ _ _ _ _ DPR) (ZdEndHkU.hptr_dptrZ _ _ _ _ DWN) NDF). }
    intros [zr d'] s' ms' POST. cbv beta iota in POST.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                      & EMS & EZR & ED' & HP' & SO' & MI' & ST' & ERR' & AUX' & ZS' & RP').
    apply ZiEndWalkUProof.zs4_cells_split in ZS'. destruct ZS' as (ZST' & _).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc, m'.
    split; [exact EMS|]. split; [exact FRM|]. repeat (split; [eassumption|]).
    eapply rpres_weaken; [exact RP'| lia| intros b Hb; exact Hb| intros a Ha; cbv beta in *; lia].
  Qed.
  Theorem deflateEnd_faUL : ZdEndWalk1LU.dend_walkUL -> deflateEnd_hkUL ZRepU.HK_FA req_fa.
  Proof.
    intros WALK. unfold deflateEnd_hkUL.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab errv HA ds z pv SR HP LR NDB ERR AUX MI ST ATL LOSP SPAB AB TP RAE FRM PVR PVA PVS.
    destruct (ZdEndHkU.srep_dend_bytes ZRepU.HK_FA m _ HA pv z ds ltac:(cbn; unfold HookU.HOOK_HDR; lia) SR)
      as (S & PB & HD & PR & WN & ZS & PV0 & PV8 & CS & CST & C16 & C96 & C112 & C120 & S0 & SH & S8 & CHK & STR
          & (bS & BS & ES & RS) & DPB & DHD & DPR & DWN & NDF).
    cbn [ZRepU.hk_za ZRepU.hk_zf ZRepU.hk_hdr ZRepU.HK_FA] in ZS, ES, DPB, DHD, DPR, DWN.
    assert (PVH : pv + 112 <= 2^47) by (unfold ZdStmtDU.ZSTRM_SIZE in PVA; lia).
    assert (BS' : exists bS0, bmap (d_blocks d) LBL (ds_self_blk ds) = Some bS0 /\ S = blk_addr bS0 + HookU.HOOK_HDR
                              /\ S + 5968 <= blk_addr bS0 + blk_size bS0) by (exists bS; auto).
    eapply implM_mono.
    { exact (WALK d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                lo ab errv ds z pv S 0 PB HD PR WN HP LR NDB ERR AUX MI ST ATL LOSP SPAB AB TP ZS PV0 PVH PV8 PVR PVA PVS
                CS CST C16 C96 C112 C120 S0 SH S8 CHK STR BS' DPB DHD DPR DWN NDF). }
    intros [zr d'] s' ms' POST. cbv beta iota in POST.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                      & EMS & EZR & ED' & HP' & SO' & MI' & ST' & ERR' & AUX' & ZS' & RP').
    apply ZiEndWalkUProof.zs4_cells_split in ZS'. destruct ZS' as (ZST' & _).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc, m'.
    split; [exact EMS|]. split; [exact FRM|]. repeat (split; [eassumption|]).
    eapply rpres_weaken; [exact RP'| lia| intros b Hb; exact Hb| intros a Ha; cbv beta in *; lia].
  Qed.
   
  Theorem deflateEnd_zc_okL : rfree_stmt -> deflateEnd_hkUL ZRepU.HK_ZC req_zc.
  Proof. intros FREE. apply deflateEnd_zcUL. exact (ZdEndWalk1ZLU.dend_walkZL_proof (ZcHookU.zc_zfree_raw_ok FREE) req_zc). Qed.
  Theorem deflateEnd_fa_okL : rfree_stmt -> deflateEnd_hkUL ZRepU.HK_FA req_fa.
  Proof. intros FREE. apply deflateEnd_faUL. exact (ZdEndWalk1LU.dend_walkUL_proof (HookRawUProof.zfree_hook_raw_ok FREE)). Qed.
End BL.
