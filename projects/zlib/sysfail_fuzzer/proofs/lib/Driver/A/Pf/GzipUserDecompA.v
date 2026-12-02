(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA GzipOutputCtxA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzipInputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzipUserStatement GzInflCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipInflateLiftA GzipInflateReturnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require StreamInitStaticA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateHead InflateCarDef GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateInvCall.
Import -(notations) ZIface InflateState GzHeader.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA StackA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookStmt A_tmallocStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflCtx6a.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation psa_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m.
#[local] Abbreviation psa_so := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top.
#[local] Abbreviation al_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U.
#[local] Abbreviation AMALLOC_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation to_ablockS := GzCallA.to_ablockS.
#[local] Abbreviation bmapA := LibBlkMapA.bmapA.
Local Notation wz z := (Z_to_bv 64 z).


#[local] Abbreviation inf_blksS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks.

Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc.GzipUserStatement.
Module Lift := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzipInflateLiftA.
Module Returns := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzipInflateReturnA.
Import GzInflCallSA.
Local Abbreviation AI := AInstanceFSA.AI_SA.
Local Abbreviation gz_infrep := GzRepsCA.gz_infrepCA.
Local Abbreviation sm_freeS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free.
Local Abbreviation ck_tabs_shz0S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21.Ck6aStmt.ck_tabs_shz0.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzDecompWalkPfA GzRdOpsNrLeafPfA GzipUserPublicA.
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzDecompWalkPfA.
Section Decompress.
Context {rc : runConstT}.
Variable RESV : list (Z * Z).

Definition input_start (from_head:bool) p had s3 last ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc m SP :=
  if from_head then Walk.gdc_at_msA (AddrAS.f_gz_decomp + 172) p had s3 last ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc m SP else Walk.gdc_at_msA AddrAS.f_inflate p had s3 last (wz (AddrAS.f_gz_decomp + 232)) gp tp t0 t1 t2 (wz (p+136)) (wz 0) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc m SP.

Theorem read_input (from_head:bool) : forall (L : alayout) (RNG : footprint) (d : DSA) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (m : mem)
           (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 last t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (SP p had lo inp outp out_cap : Z)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (junk : list byte),
      GzHandleSA.gz_blkA m p -> GzRdOpsNrLeafPfA.nrl_fpA RNG 144 SP ->
      GzHandleSA.gz_fpA RNG p ->

      gzi_hook_preA AI RESV L RNG d s LB LBL FK m (wz (AddrAS.f_gz_decomp + 232)) (wz (SP + -144)) tp fc lo Native.INFZ_STACK_A ->
      bv_unsigned (wz (SP + -144)) < 2^47 ->

      rw_cells psegsAS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_tmallocStmt.tm_errno [C4 (wz (DslZlibS.zt_errno (DState.d_t d)))] ->

      
      bv_unsigned (wz (SP + -144)) + 16 < al_top L ->
      In [AMALLOC_PC] (al_U L) ->
      (exists CT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.uchain m (al_top L) AMALLOC_PC
                    (bv_unsigned (wz (SP + -144))) (bv_unsigned (wz p))
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.UDEPTH - 1) CT
         /\ In ([AMALLOC_PC; GZI_UPW_MRA_SA; bv_unsigned (wz (AddrAS.f_gz_decomp + 232))] ++ CT) (al_U L)) ->
      bv_unsigned (wz p) <> bv_unsigned (wz (SP + -144)) + 8 ->

      uar_on psegsAS m -> shbase_ok psegsAS m ->
      sm_freeS L (map to_ablockS (LB ++ LBL) ++ FK) 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.afake_rng L RNG ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (al_fake L) (al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ) ->

      gz_infrep m (bmapA (DState.d_blocks d) LBL) (p + 136) z ist ->
      (p + 136) mod 8 = 0 -> gzi_in_blocksA (LB ++ LBL) (p + 136) 112 ->
      gzi_apartA (bmapA (DState.d_blocks d) LBL) (p + 136) ist lo (wz (SP + -144)) ->
      gzi_strm_fpA RNG m (bmapA (DState.d_blocks d) LBL) (p + 136) ist ->
      InflateCarDef.CAR ist -> is_head ist = 0 ->

      InflateInvCall.UI ist ->
      gzi_cursorsA m (p + 136) inp (zlength inb) outp out_cap ->

      bytes_at psegsAS m inp (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> 0 < zlength inb -> zlength inb + 4 < 2^31 ->
      AddrAS.img_hi <= inp - 4 ->
      (inp + zlength inb <= lo \/ bv_unsigned (wz (SP + -144)) <= inp - 4) ->
      (forall a, inp - 4 <= a < inp + zlength inb ->
         ~ ((p + 136) <= a < (p + 136) + 112) /\ ~ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL) (inf_blksS ist) a) ->
      (0 < zlength inb -> amem_rng inp (zlength inb) /\ gzi_in_blocksA (LB ++ LBL) inp (zlength inb) /\ gzi_slice_okA RNG m inp (zlength inb)) ->

      rw_cells psegsAS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 < outp ->
      GzipOutputLayoutA.location outp out_cap ->
      (outp + out_cap <= lo \/ bv_unsigned (wz (SP + -144)) <= outp) -> rng RNG outp out_cap -> amem_rng outp out_cap ->
      (0 < out_cap ->
         amem_rng outp out_cap
         /\ (gzi_in_blocksA (LB ++ LBL) outp out_cap \/ GzipDecompStaticOutputA.inside outp out_cap)
         /\ gzi_slice_okA RNG m outp out_cap) ->
      (forall a, outp <= a < outp + out_cap ->
         ~ ((p + 136) <= a < (p + 136) + 112) /\ ~ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL) (inf_blksS ist) a
         /\ ~ (inp - 4 <= a < inp + zlength inb) /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_tmallocStmt.tm_XA a) ->
      (out_cap = 0 -> ~ ((p + 136) < outp < (p + 136) + 112) /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (inf_blksS ist) /\ bmapA (DState.d_blocks d) LBL b = Some blk
                            /\ LibBlkMapA.ab3_addr blk < outp < LibBlkMapA.ab3_addr blk + LibBlkMapA.ab3_size blk)) ->
      

      shz0 psegsAS m AddrAS.d_inflate__fixedtables__lenfix 2048 ->
      shz0 psegsAS m AddrAS.d_inflate__fixedtables__distfix 128 ->
      shz psegsAS m AddrAS.d_inflate__order 38 -> ck_tabs_shz0S m ->
      shz psegsAS m AddrAS.d_inflate_table__lbase 62 -> shz psegsAS m AddrAS.d_inflate_table__lext 62 ->
      shz0 psegsAS m AddrAS.d_inflate_table__dbase 64 -> shz0 psegsAS m AddrAS.d_inflate_table__dext 64 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
        (ZHooksS.zliftZC (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.req_zc ZHooksD.G0
           (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) (0) gz_header_zero) d) s
        (gzi_postA AI gz_infrep (wz (AddrAS.f_gz_decomp + 232)) (wz (SP + -144)) gp tp (wz p) (wz (p + 68)) (wz (p + 168)) (s3) (wz (p + 144)) (wz (p + 136)) (wz (shadow_of p + 18)) (wz (-3)) (wz SHB) (wz had) (wz (shadow_of p + 21)) (last) L RNG d s LB LBL FK lo (p + 136) inp outp out_cap
           inb ist m)
        (input_start from_head p had s3 last ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc m SP).
Proof.
  intros L RNG d s LB LBL FK m ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 last t3 t4 t5 t6
    FR fc SP p had lo inp outp cap inb z ist junk block stack handle.
  intros. assert (rd : Walk.gdc_rd_preA p (zlength inb) m RNG SP).
  { split; [lia|]. split.
    - match goal with H : gzi_cursorsA _ _ _ _ _ _ |- _ => destruct H as (_ & cursor & _) end.
      replace (p + 144) with ((p + 136) + AddrAS.o_z_stream__avail_in) by lia.
      exact cursor.
    - exact (conj block (conj stack handle)). }
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA. eapply ITreeAU2.implF_evtF.
  - destruct from_head.
    + exact (Walk.gz_decomp_loop_inflate_walkA s3 last ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
        FR fc m p had (zlength inb) RNG SP rd ltac:(lia)).
    + apply evtF_done;reflexivity.
  - intros ms ->. eapply (GzipUserPublicA.call RESV L RNG d s LB LBL FK m
      (wz (AddrAS.f_gz_decomp + 232)) (wz (SP + -144)) gp tp t0 t1 t2 (wz p) (wz (p + 68)) a2 a3 a4 a5 a6 a7 (wz (p + 168)) (s3) (wz (p + 144)) (wz (p + 136)) (wz (shadow_of p + 18)) (wz (-3)) (wz SHB) (wz had) (wz (shadow_of p + 21)) (last) t3 t4 t5 t6 FR fc lo (p+136) 0 inp outp cap inb z ist junk);
      first [assumption | solve [vm_compute; intuition discriminate]].
Qed.
Definition read_pending := read_input true.
End Decompress.
