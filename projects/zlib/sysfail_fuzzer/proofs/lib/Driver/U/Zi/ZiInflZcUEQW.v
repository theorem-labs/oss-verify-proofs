(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateHead InflateSync GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU ZiStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtHkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require MatOverlay MatOverlayImpl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtZcEQU ZiStmtZcEQWU ZiMatXferU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflProofHkUEW ZiInflZcUEQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfcLoop InfcCall InflatePad InfcWb0 InflateCarrier InfcFastOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookGU HookGUE HookGUEProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHookUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_mallocE RHeapHdr4 RHeapHdr4Proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require InfcFfOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InfcClPinvU InfcLlU InflBind6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflHkUEQW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section ZiInflZcUEQW.
  Context {rc : runConstT}.

   
  Definition inflate_stmtU_zcQWM : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : gz_header) (junk : list byte),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      errv = Z_to_bv 64 (DslZlibS.zt_errno (d_t d)) ->
      ZiRepU.srep_inf_h (ZiStmtHkU.hi_kind ZiStmtHkU.HI_ZC) m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist 0 ->
      (0 <> 0 -> (fun _ _ _ _ => True) m HA (is_head ist) hd) ->
      (is_head ist <> 0 -> ZiHdKept.hfit hd) ->
      (is_head ist <> 0 -> forall r, In r (ZtRepU.head_ranges HA (is_head ist, hd)) ->
           rclient_range (LB ++ LBL) (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegsUS m (fst r) (snd r)
           /\ (fst r + snd r <= AddrUS.img_lo \/ AddrUS.img_hi <= fst r) /\ fst r + snd r <= ab) ->
      (is_head ist <> 0 -> ZtRepU.ranges_apart (ZtRepU.head_ranges HA (is_head ist, hd))) ->
      (is_head ist <> 0 -> forall a, (fun _ _ _ _ => False) HA (is_head ist) hd a ->
           ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      InflateCarDef.CAR ist ->
      ArmStmtSU.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegsUS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      InflPadPlace.pad_place psegsUS m inp ->
      (inp + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) inp (zlength inb) ->
      (bv_unsigned sp <= inp -> bv_unsigned sp + 4 <= inp) ->
      inp + zlength inb <= ab ->
      (forall a, inp - 4 <= a < inp + zlength inb ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegsUS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ ZiStmtZcEQWU.zi_out_rw_ok outp out_cap ->
      MemRel.mapped m outp out_cap ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      outp + out_cap <= ab ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)
         /\ (0 <> 0 -> ~ (fun _ _ _ _ => False) HA (is_head ist) hd a) /\ ~ ZiStmtHkU.hi_X ZiStmtHkU.HI_ZC a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                            /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      implM psegsUS (zliftZC raw_malloc raw_free (ZiStmtHkU.hi_req ZiStmtHkU.HI_ZC) G0
                     (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
           ZiStmtZcEQU.zi_hook_postEU (ZiStmtHkU.zi2X_h (fun _ _ _ _ => False) ZiStmtHkU.HI_ZC (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hd') d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
                /\ ZiRepU.srep_inf_h (ZiStmtHkU.hi_kind ZiStmtHkU.HI_ZC) m' L' HA pv (zr_strm zr) ist'
                /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                                 (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                /\ (exists junk', rw_cells psegsUS m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                       CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
                /\ (0 <> 0 -> (fun _ _ _ _ => True) m' HA (is_head ist) hd')
                /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegsUS)).

   
  Lemma mat_ok_rwU : forall outp n, AddrUS.a___init_ssp_1 + 8 <= outp -> outp + n <= AddrUS.img_hi ->
    MatOverlay.MAT_OK psegsUS outp n.
  Proof using.
    intros outp n R1 R2. split.
    - apply MatOverlay.RW_R_of_segs. apply MatOverlay.wr_segs_b_ok. vm_compute. reflexivity.
    - apply (MatOverlay.x_apart_b_ok psegsUS outp n (AddrUS.a___init_ssp_1 + 8) AddrUS.img_hi R1 R2).
      vm_compute. reflexivity.
  Qed.

  Lemma imgw_rwU : forall outp n, ZiStmtZcEQWU.zi_out_rw_ok outp n -> ZiMatXferU.IMGW outp n.
  Proof using.
    intros outp n (R1 & R2 & _ & _ & R5 & R6).
    assert (S2 : AddrUS.seg2_lo <= AddrUS.a___init_ssp_1) by (apply Z.leb_le; vm_compute; reflexivity).
    unfold ZiMatXferU.IMGW, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. lia.
  Qed.

   
  Theorem dinf0_zcUEQW_of : inflate_stmtU_zcQWM -> ZiStmtZcEQU.inflate_stmtU_zcQ -> ZiStmtZcEQWU.inflate_stmtU_zcQW.
  Proof using.
    intros HWM HQ. unfold ZiStmtZcEQWU.inflate_stmtU_zcQW.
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
      pose proof (mat_ok_rwU outp out_cap R1 R2) as OK.
      pose proof (proj1 OK) as RW.
      pose proof (imgw_rwU outp out_cap RWO) as IW.
      set (mm := MatOverlay.materialize psegsUS outp out_cap m).
      pose proof (MatOverlay.materialize_memR psegsUS outp out_cap m) as MR.
      pose proof (ZiMatXferU.RX_of_memR psegsUS outp out_cap m mm RW MR) as X.
      eapply (MatOverlayImpl.implM_memR_back psegsUS outp out_cap OK _ st _ _ _
                (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    FR (Z_to_bv 64 U_INFLATE) fc None mm (seg_rom psegsUS))).
      + exact (MatOverlayImpl.TAD_zliftZC outp out_cap raw_malloc raw_free _ _ _
                 (MatOverlayImpl.TA_raw_malloc outp out_cap) (MatOverlayImpl.TA_raw_free outp out_cap) d st).
      + exact (ZiMatXferU.memR_ms_entry outp out_cap _ _ _ _ _ m _).
      + refine (HWM d st LB LBL HA mm ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                   lo ab pv flush inp outp out_cap errv inb z ist hd junk
                   (ZiMatXferU.zi_hook_pre_mat outp out_cap d st LB LBL m errv ra sp tp fc lo ab RW IW PRE)
                   CB0 HE (ZiMatXferU.RX_srep_h _ m mm _ HA pv z ist X SR) HAT H3 HF _ HRA HFP CARi
                   (ZiMatXferU.prelro_mat outp out_cap m _ _ _ URO)
                   PV0 PVI PVR PVAB (ZiMatXferU.RX_cursors m mm pv _ _ _ _ X CUR)
                   (ZiMatXferU.RX_bytes_at psegsUS m mm X _ _ INB) INBB N4 (ZiMatXferU.RX_pad m mm inp X PAD)
                   INI INR HS IAB INDJ (ZiMatXferU.RX_rw_cells psegsUS m mm X _ _ OUT) OCAP (conj OP0 RWO)
                   (ZiMatXferU.mapped_mat outp out_cap m _ (proj1 OCAP) _ OUT) OUTR OAB FLR ODJ E0).
        * intros Hh r Hr. destruct (HR Hh r Hr) as (A1 & A2 & A3 & A4).
          exact (conj A1 (conj (ZiMatXferU.RX_wr_at psegsUS m mm X _ _ A2) (conj A3 A4))).
        * unfold RDriver_iface.PRELRO_LO. apply Z.leb_le. vm_compute. reflexivity.
        * unfold RDriver_iface.PRELRO_HI. lia.
        * unfold RDriver_iface.PRELRO_HI. apply Z.leb_le. vm_compute. reflexivity.
        * cbn [cells_size csize]. rewrite Nat.add_0_r. lia.
      + intros [[[ist' zr] hd'] d'] st' u u' HU HP. cbn beta iota in HP |- *.
        apply (ZiMatXferU.zi_hook_postEU_back outp out_cap _ d st LB LBL m
                 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st' _ u u' RW IW); [| | exact HU | exact HP].
        * intros a Ha. unfold ZiStmtHkU.zi2X_h. right. right. left. exact Ha.
        * intros m1 m1' L nb fr MR1 (F1 & F2 & F3 & F4 & (junk' & F5) & REST).
          pose proof (ZiMatXferU.RX_sym psegsUS _ _ (ZiMatXferU.RX_of_memR psegsUS outp out_cap m1 m1' RW MR1)) as X1.
          split; [exact F1|]. split; [exact F2|].
          split; [exact (ZiMatXferU.RX_srep_h _ m1' m1 L HA pv _ _ X1 F3)|].
          split; [exact (ZiMatXferU.RX_cursors m1' m1 pv _ _ _ _ X1 F4)|].
          split; [exists junk'; exact (ZiMatXferU.RX_rw_cells psegsUS m1' m1 X1 _ _ F5)|].
          exact REST.
  Qed.

  

  Definition infl_exit_zcW : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header) (junk : list byte),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st)) <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      ZiRepU.srep_inf_h (ZiStmtHkU.hi_kind ZiStmtHkU.HI_ZC) m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist 0 ->
      (0 <> 0 -> (fun _ _ _ _ => True) m HA (is_head ist) hd) ->
      (is_head ist <> 0 -> ZiHdKept.hfit hd) ->
      (is_head ist <> 0 -> forall r, In r (ZtRepU.head_ranges HA (is_head ist, hd)) ->
           rclient_range ( LB ++ LBL) (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegsUS m (fst r) (snd r)
           /\ (fst r + snd r <= AddrUS.img_lo \/ AddrUS.img_hi <= fst r) /\ fst r + snd r <= ab) ->
      (is_head ist <> 0 -> ZtRepU.ranges_apart (ZtRepU.head_ranges HA (is_head ist, hd))) ->
      (is_head ist <> 0 -> forall a, (fun _ _ _ _ => False) HA (is_head ist) hd a ->
           ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      InflateCarDef.CAR ist ->
      ArmStmtSU.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegsUS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      InflPadPlace.pad_place psegsUS m inp ->
      (inp + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp)inp (zlength inb) ->
      (bv_unsigned sp <= inp -> bv_unsigned sp + 4 <= inp) ->
      inp + zlength inb <= ab ->
      (forall a, inp - 4 <= a < inp + zlength inb ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegsUS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ ((outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp)
                   \/ (ZiStmtZcEQWU.zi_out_rw_ok outp out_cap /\ MemRel.mapped m outp out_cap)) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      outp + out_cap <= ab ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)
         /\ (0 <> 0 -> ~ (fun _ _ _ _ => False) HA (is_head ist) hd a) /\ ~ ZiStmtHkU.hi_X ZiStmtHkU.HI_ZC a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                            /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      implM psegsUS (zliftD raw_malloc raw_free (ZiStmtHkU.hi_req ZiStmtHkU.HI_ZC) G0 (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
           ZiInflProofHkUEW.zi_hook_postD (fun _ => Z_to_bv 64 DslZlibS.ENOMEM) errv
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog (ZiStmtHkU.hi_req ZiStmtHkU.HI_ZC) G0 (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d)
             (ZiStmtHkU.zi2X_h (fun _ _ _ _ => False) ZiStmtHkU.HI_ZC (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hd') d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
                /\ ZiRepU.srep_inf_h (ZiStmtHkU.hi_kind ZiStmtHkU.HI_ZC) m' L' HA pv (zr_strm zr) ist'
                /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                                 (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                /\ (exists junk', rw_cells psegsUS m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                       CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
                /\ (0 <> 0 -> (fun _ _ _ _ => True) m' HA (is_head ist) hd')
                /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegsUS)).

   
  Lemma inflate_stmtU_zcQWM_of_exit : infl_exit_zcW -> inflate_stmtU_zcQWM.
  Proof using.
    intros H0. unfold inflate_stmtU_zcQWM.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk
           PRE CB0 HE SR HAT H3 HF HR HRA HFP CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR HS IAB INDJ
           OUT OCAP OPL MAP OUTR OAB FLR ODJ E0.
    apply ZHooksSFacts.zliftZC_implM_of.
    eapply implM_mono;
      [exact (H0 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                 lo ab pv flush inp outp out_cap errv inb z ist hd junk
                 PRE CB0 SR HAT H3 HF HR HRA HFP CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR HS IAB INDJ
                 OUT OCAP (conj (proj1 OPL) (or_intror (conj (proj2 OPL) MAP))) OUTR OAB FLR ODJ E0)|].
    intros [[[ist' zr] hd'] d'] st' ms' HP. cbn [fst snd] in HP |- *.
    eapply (ZiInflZcUEQ.zi_hook_postEU_of_D _ _ _ _ _ _ _ errv); [exact HE| exact HP].
  Qed.

   
  Theorem dinf0_zcUEQW_of_exit : infl_exit_zcW -> ZiStmtZcEQWU.inflate_stmtU_zcQW.
  Proof using.
    intros H0. exact (dinf0_zcUEQW_of (inflate_stmtU_zcQWM_of_exit H0) ZiInflZcUEQ.dinf0_zcUEQ).
  Qed.

  

  Lemma infl_exit_zcW_ok : infl_exit_zcW.
  Proof using.
    pose proof (ZiInflHkUEQW.infl_stmt_at0QW (hi := ZiStmtHkU.HI_ZC) (fun _ => Z_to_bv 64 DslZlibS.ENOMEM)
                  RHeapHdr4Proof.rheap_hdr4_spec
                  InfcFfOk.ffokc InfcFastOk.fastok InfcClPinvU.cl_pinvc InflBind6u.cb_c_u InfcLlU.ll1_stepc InfcLlU.ll2c
                  InfcLoop.dispatch_okc InfcCall.entryc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.padc_proof
                  InfcLoop.inf_loop_rcc InfcCall.postc InfcWb0.askwb
                  (HookGUEProof.zalloc_hook_granted_gE_zc (ZcHookUE.zc_zalloc_granted_e_ok RF_mallocE.rmalloc_spec_e))
                  (HookGUEProof.zalloc_hook_denied_gE_zc ZcHookUE.zc_zalloc_denied_e_proof)
                  (fun s C => InflateCarrier.car_lxs s C)) as H0.
    unfold ZiInflHkUEQW.infl_stmt_atQ, ZiInflHkUEQW.infl_stmt_puQ, ZiInflHkUEQW.pu_okQ in H0.
    exact H0.
  Qed.

   
  Theorem dinf0_zcUEQW : ZiStmtZcEQWU.inflate_stmtU_zcQW.
  Proof using.
    exact (dinf0_zcUEQW_of_exit infl_exit_zcW_ok).
  Qed.
End ZiInflZcUEQW.
