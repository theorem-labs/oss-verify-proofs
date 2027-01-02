(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA GzipOutputCtxA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzipUserPlacement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzipInputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputTableInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateHead GzHeader InflateCarDef.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a CalleeF6a FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA A_hookStmt A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require Import A_infwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require HarnessFacts Prog InflateIeq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_infwJR A_infwEntry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateArms InflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputCtxA GzipOutputEntryMemoryA InflA_Lv7a GzipOutputCallBA GzipOutputCallFA GzipOutputCallGA GzipUserBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require Import GzipUserStatement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcHkStmtA GzipUserZcInfWEA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflatePadOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Import ListNotations.
Open Scope Z_scope.

Local Notation FKBo0 F := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake 0) F
                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 0)).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).


Section infw_exitZA_sec.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  Definition infw_exitZA : Prop :=

    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv flush inp outp out_cap : Z)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (junk : list byte)
           (sT : inflate_state) (S W : Z) (ans : option (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.blk * (Z -> Z)))
           (pd : list Z),
       
      A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo INFZ_STACK_A ->
      bv_unsigned sp < 2^47 -> (exists errv, rw_cells psegsAS m RERRNO_A [C4 errv]) ->
      

      4096 <= bv_unsigned ra -> bv_unsigned ra <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC ->
      bv_unsigned sp + 16 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L ->
      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L) ->
      (exists CT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.uchain m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L)
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC (bv_unsigned sp) (bv_unsigned s0)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.UDEPTH - 1) CT
         /\ In ([OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; UPW_MRA; bv_unsigned ra] ++ CT)
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L)) ->
       
      bv_unsigned s0 <> bv_unsigned sp + 8 ->
       
      uar_on psegsAS m -> shbase_ok psegsAS m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.afake_rng L RNG ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L)
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ) ->
       
      ZiRepA.srep_infA_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC) (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC)
        m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ist ->
      pv mod 8 = 0 -> (A_infwStmt.in_blocksA (LB ++ LBL) pv 112 \/ ZiBackStmtA.in_fake_listA FK pv 112) ->
      A_irwStmt.zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ist lo sp ->
      A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist ->
      InflateCarDef.CAR ist -> is_head ist = 0 ->
      A_infwStmt.zi_cursorsA m pv inp (zlength inb) outp out_cap ->
      

      bytes_at psegsAS m inp (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
       
      InflatePadOk.pad_bytes pd -> 
      AddrAS.img_hi <= inp - 4 -> amem_rng (inp - 4) (zlength inb + 4) ->
      GzipInputLayoutA.allocated L (LB ++ LBL) inp (zlength inb) ->
      (inp + zlength inb <= lo \/ bv_unsigned sp <= inp - 4) ->
      A_irwStmt.slice_okIA RNG m inp (zlength inb) ->
      (forall a, inp - 4 <= a < inp + zlength inb ->
         ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a) ->
      

      rw_cells psegsAS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 < outp -> GzipOutputLayoutA.location outp out_cap ->
      (outp + out_cap <= lo \/ bv_unsigned sp <= outp) -> rng RNG outp out_cap -> amem_rng outp out_cap ->
      (0 < out_cap ->
         amem_rng outp out_cap
         /\ (A_infwStmt.in_blocksA (LB ++ LBL) outp out_cap \/ ZiBackStmtA.in_fake_listA FK outp out_cap \/ GzipUserPlacement.fixed (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) outp out_cap)
         /\ A_irwStmt.slice_okIA RNG m outp out_cap) ->
      (forall a, outp <= a < outp + out_cap ->
         ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a
         /\ ~ (inp - 4 <= a < inp + zlength inb) /\ ~ zcXA a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + 112) /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (LibRepA.inf_blksA ist) /\ LibRepA.bmapA (d_blocks d) LBL b = Some blk
                            /\ ab3_addr blk < outp < ab3_addr blk + ab3_size blk)) ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
       
      shz0 psegsAS m A_infwStmt.INF_LENFIX_A 2048 -> shz0 psegsAS m A_infwStmt.INF_DISTFIX_A 128 ->
      shz psegsAS m A_infwStmt.INF_ORDER_A 38 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21.Ck6aStmt.ck_tabs_shz0 m ->

       
      InflateIeq.SEQ ist sT ->

      ZiRepA.srep_infA_at_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC) (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) m
        (LibRepA.bmapA (d_blocks d) LBL) HA pv z sT S W 0 ->
      snd (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) = None ->

      forall (m' : mem) (F : Z) (stop : InflateArms.istop) (w' wf : iw) (rcf : Z) (M' : mem),
        let v := GzipUserZcInfWEA.infw_cvZA (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                          s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap (arr_len (is_window sT)) flush
                   (zs_total_out z) F L in
        let c := GzipUserBody.cpA pd (mkZCall inb out_cap z) in
        let flagp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fflag L 0 F in
        let pJ := HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush in
         
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out ([(bv_unsigned sp - 640, 640)] ++ FrameA.fake_out L
                   ++ stk_out (InflCtx6a.fa_ofA (bv_unsigned sp)) FrameA.SM_STK) m m' ->
        (forall x, m x <> None -> m' x <> None) ->
        mem_inv psegsAS m' -> RtCellsA.rt_cellsA m' -> stk psegsAS m' lo (bv_unsigned sp) ->
        stk_shz0 psegsAS m' (InflCtx6a.fa_ofA (bv_unsigned sp)) FrameA.SM_STK ->
        A_infwEntry.infw_fkokA L F ->
        AHEAPa L RNG (psa_m s) (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) m' ->
        shz0 psegsAS m' F 64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowWrA.shw psegsAS m' F 64 ->
        GzipOutputCtxA.ictxA v -> GzipOutputCtxA.IAFP v RNG -> GzipOutputEntryMemoryA.CMEMA v sT c m' ->
         
        InflateArms.inf_loop ivar_16 flush (GzipOutputEntryMemoryA.W1A sT c) = (stop, w') -> GzipOutputCallGA.finA v stop w' = (wf, rcf) ->
        fst (fst pJ) = w_s wf -> snd (fst pJ) = zret_of_icall (InflCallC.cunpad (w_c wf)) rcf ->
        InflateInv.LRNGq (zlength inb + 4) out_cap (arr_len (is_window sT)) (zs_total_out z) w' ->
        InflateInv.sinv (w_s w') ->    
        (forall rc0, stop = InflateArms.SRet rc0 -> ic_next_out (w_c w') = ir_put (w_r w')) ->
        GzipOutputCtxA.LMEMANS v wf M' ->
        (forall x : word, ~ GzipOutputCallFA.bodyXA v (ir_put (w_r (GzipOutputEntryMemoryA.W1A sT c))) (ir_put (w_r w')) (bv_unsigned x) ->
                          ~ (W <= bv_unsigned x < W + arr_len (is_window sT)) -> M' x = m' x) ->
        (forall x, m' x <> None -> M' x <> None) ->
        GzipOutputCallBA.fkfA v M' flagp ->
        

        FrameA.fk_keep (map to_ablock (LB ++ LBL) ++ FK) m m' ->
        FrameA.fk_keep_out [(S, 7176); (pv, 112); (outp, out_cap); (W, arr_len (is_window sT)); (F, 64);
                            (shadow_of F, 8)] (map to_ablock (LB ++ LBL) ++ FK) m' M' ->
        (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + 88 <= a
                   < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + 97 -> M' (wa a) = m' (wa a)) ->
        (forall c pos, 0 <= c < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FK_NCLS ->
           0 <= pos < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_nframes c ->
           M' (wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_flag L c pos))
           = m' (wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_flag L c pos))) ->
         
        (zs_msg (zr_strm (snd (fst pJ))) = MSG_NULL \/ 10 <= zs_msg (zr_strm (snd (fst pJ))) <= 27) ->
         
        let m2 := InflA_Lv7a.lv_memEF M' F (shadow_of F) flagp in
        AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m2
        /\ aef_cells psegsAS PAEF_BLOCK PAEF_EXT m2 d
        /\ mem_inv psegsAS m2 /\ RtCellsA.rt_cellsA m2 /\ (forall input_errno, rw_cells psegsAS m RERRNO_A [C4 input_errno] -> rw_cells psegsAS m2 RERRNO_A [C4 input_errno])
        /\ stk psegsAS m2 lo (bv_unsigned sp)
        /\ stk_shz0 psegsAS m2 (bv_unsigned sp) INFW_STACK_A
        /\ (forall a, 0 <= a < 2^64 ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK)
                (bv_unsigned sp) a -> ~ infzX (LibRepA.bmapA (d_blocks d) LBL) pv ist outp out_cap a ->
              m2 (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m2 (wa a) <> None))
        /\ ZiRepA.srep_infA_at_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC) (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC)
             m2 (LibRepA.bmapA (d_blocks d) LBL) HA pv (zr_strm (snd (fst pJ))) (fst (fst pJ)) S W 0
        /\ zi_cursorsA m2 pv (inp + zr_consumed (snd (fst pJ))) (zlength inb - zr_consumed (snd (fst pJ)))
             (outp + zlength (zr_output (snd (fst pJ)))) (out_cap - zlength (zr_output (snd (fst pJ))))
        /\ (exists junk', rw_cells psegsAS m2 outp
              [CB (length (zr_output (snd (fst pJ)))) (Stdio.to_bytes (zr_output (snd (fst pJ))));
               CB (Z.to_nat (out_cap - zlength (zr_output (snd (fst pJ))))) junk'])
        /\ -4 <= zr_consumed (snd (fst pJ)) <= zlength inb /\ zlength (zr_output (snd (fst pJ))) <= out_cap
        /\ -2^31 <= rcf < 2^31 /\ Forall (fun b => 0 <= b < 256) (zr_output (snd (fst pJ))).
End infw_exitZA_sec.
