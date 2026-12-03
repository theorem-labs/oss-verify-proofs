(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateHead InflateSync GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadAt InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmtDP ZiStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtHkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtZcE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtZcEQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require MatOverlay MatOverlayImpl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtZcEQW ZiMatXferP ZiInflZcPEQ ZiInflZcPEQW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section ZiInflZcPEQWM.
  Context {rc : runConstT}.

   
  Lemma mat_ok_rwP : forall outp n, AddrPS.a___init_ssp_1 + 8 <= outp -> outp + n <= AddrPS.img_hi ->
    MatOverlay.MAT_OK psegsS outp n.
  Proof using.
    intros outp n R1 R2. split.
    - apply MatOverlay.RW_R_of_segs. apply MatOverlay.wr_segs_b_ok. vm_compute. reflexivity.
    - apply (MatOverlay.x_apart_b_ok psegsS outp n (AddrPS.a___init_ssp_1 + 8) AddrPS.img_hi R1 R2).
      vm_compute. reflexivity.
  Qed.

  Lemma imgw_rwP : forall outp n, ZiStmtZcEQW.zi_out_rw_ok outp n -> ZiMatXferP.IMGW outp n.
  Proof using.
    exact ZiMatXferP.IMGW_of_rw.
  Qed.

   
  Theorem dinf0_zcPEQW_of : ZiInflZcPEQW.inflate_stmtP_zcQM -> ZiStmtZcEQ.inflate_stmtP_zcQ -> ZiStmtZcEQW.inflate_stmtP_zcQW.
  Proof using.
    intros HWM HQ. unfold ZiStmtZcEQW.inflate_stmtP_zcQW.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk
           PRE CB0 HE SR HAT H3 HF HR HRA HFP CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR HS IAB INDJ
           OUT OCAP OPL OUTR OAB FLR ODJ E0.
    destruct OPL as [OP0 [OFF | RWO]].
    - exact (HQ d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
               lo ab pv flush inp outp out_cap errv inb z ist hd junk
               PRE CB0 HE SR HAT H3 HF HR HRA HFP CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR HS IAB INDJ
               OUT OCAP (conj OP0 OFF) OUTR OAB FLR ODJ E0).
    - pose proof RWO as (R1 & R2 & _).
      pose proof (mat_ok_rwP outp out_cap R1 R2) as OK.
      pose proof (proj1 OK) as RW.
      pose proof (imgw_rwP outp out_cap RWO) as IW.
      set (mm := MatOverlay.materialize psegsS outp out_cap m).
      pose proof (MatOverlay.materialize_memR psegsS outp out_cap m) as MR.
      pose proof (ZiMatXferP.RX_of_memR psegsS outp out_cap m mm RW MR) as X.
      eapply (MatOverlayImpl.implM_memR_back psegsS outp out_cap OK _ st _ _ _
                (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    FR (Z_to_bv 64 P_INFLATE) fc None mm (seg_rom psegsS))).
      + exact (MatOverlayImpl.TAD_zliftZC outp out_cap raw_malloc raw_free _ _ _
                 (MatOverlayImpl.TA_raw_malloc outp out_cap) (MatOverlayImpl.TA_raw_free outp out_cap) d st).
      + exact (ZiMatXferP.memR_ms_entry outp out_cap _ _ _ _ _ m _).
      + refine (HWM d st LB LBL HA mm ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                   lo ab pv flush inp outp out_cap errv inb z ist hd junk
                   (ZiMatXferP.zi_hook_pre_mat outp out_cap d st LB LBL m errv ra sp tp fc lo ab RW IW PRE)
                   CB0 HE (ZiMatXferP.RX_srep_h _ m mm _ HA pv z ist X SR) HAT H3 HF _ HRA HFP CARi
                   (ZiMatXferP.prelro_mat outp out_cap m _ _ _ URO)
                   PV0 PVI PVR PVAB (ZiMatXferP.RX_cursors m mm pv _ _ _ _ X CUR)
                   (ZiMatXferP.RX_bytes_at psegsS m mm X _ _ INB) INBB N4 (ZiMatXferP.RX_pad m mm inp X PAD)
                   INI INR HS IAB INDJ (ZiMatXferP.RX_rw_cells psegsS m mm X _ _ OUT) OCAP (conj OP0 RWO)
                   (ZiMatXferP.mapped_mat outp out_cap m _ (proj1 OCAP) _ OUT) OUTR OAB FLR ODJ E0).
        * intros Hh r Hr. destruct (HR Hh r Hr) as (A1 & A2 & A3 & A4).
          exact (conj A1 (conj (ZiMatXferP.RX_wr_at psegsS m mm X _ _ A2) (conj A3 A4))).
        * unfold RDriver_iface.PRELRO_LO. apply Z.leb_le. vm_compute. reflexivity.
        * unfold RDriver_iface.PRELRO_HI. lia.
        * unfold RDriver_iface.PRELRO_HI. apply Z.leb_le. vm_compute. reflexivity.
        * cbn [cells_size csize]. rewrite Nat.add_0_r. lia.
      + intros [[[ist' zr] hd'] d'] st' u u' HU HP. cbn beta iota in HP |- *.
        apply (ZiMatXferP.zi_hook_postE_back outp out_cap _ d st LB LBL m
                 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st' _ u u' RW IW); [| | exact HU | exact HP].
        * intros a Ha. unfold ZiStmtHkP.zi2X_h. right. right. left. exact Ha.
        * intros m1 m1' L nb fr MR1 (F1 & F2 & F3 & F4 & (junk' & F5) & REST).
          pose proof (ZiMatXferP.RX_sym psegsS _ _ (ZiMatXferP.RX_of_memR psegsS outp out_cap m1 m1' RW MR1)) as X1.
          split; [exact F1|]. split; [exact F2|].
          split; [exact (ZiMatXferP.RX_srep_h _ m1' m1 L HA pv _ _ X1 F3)|].
          split; [exact (ZiMatXferP.RX_cursors m1' m1 pv _ _ _ _ X1 F4)|].
          split; [exists junk'; exact (ZiMatXferP.RX_rw_cells psegsS m1' m1 X1 _ _ F5)|].
          exact REST.
  Qed.

   
  Theorem dinf0_zcPEQW : ZiStmtZcEQW.inflate_stmtP_zcQW.
  Proof using.
    exact (dinf0_zcPEQW_of ZiInflZcPEQW.dinf0_zcPEQM ZiInflZcPEQ.dinf0_zcPEQ).
  Qed.
End ZiInflZcPEQWM.
