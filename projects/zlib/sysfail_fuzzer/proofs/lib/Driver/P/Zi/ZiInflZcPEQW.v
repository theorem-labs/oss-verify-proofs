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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef InfcLoop InfcCall InflatePad InfcWb0 InflateCarrier.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksSFacts ZcErrnoPost.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmt2DPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtHkP HookGP HookGPE ZiInflProofHkPE ZiInflHkPE ZiStmtZcE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiInflZcPE HookGPEProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require InflBind6p Callee6cBp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require CalleeKits6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcHookZaP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RF_mallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RHeapHdr4Proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiInflZcPfPE ZiInflHkPEQW ZiStmtZcEQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtZcEQW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section ZiInflZcPEQW.
  Context {rc : runConstT}.

  Definition inflate_stmtP_zcQM : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : gz_header) (junk : list byte),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      errv = Z_to_bv 64 (DslZlibS.zt_errno (d_t d)) ->
      ZiRepP.srep_inf_h (ZiStmtHkP.hi_kind ZiStmtHkP.HI_ZC) m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist 0 ->
      (0 <> 0 -> (fun _ _ _ _ => True) m HA (is_head ist) hd) ->
      (is_head ist <> 0 -> ZiHdKept.hfit hd) ->
      (is_head ist <> 0 -> forall r, In r (ZtRepP.head_ranges HA (is_head ist, hd)) ->
           rclient_range (LB ++ LBL) (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegsS m (fst r) (snd r)
           /\ (fst r + snd r <= AddrPS.img_lo \/ AddrPS.img_hi <= fst r) /\ fst r + snd r <= ab) ->
      (is_head ist <> 0 -> ZtRepP.ranges_apart (ZtRepP.head_ranges HA (is_head ist, hd))) ->
      (is_head ist <> 0 -> forall a, (fun _ _ _ _ => False) HA (is_head ist) hd a ->
           ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      InflateCarDef.CAR ist ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrPS.img_lo \/ AddrPS.img_hi <= pv) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegsS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      InflPadPlace.pad_place psegsS m inp ->
      (inp + zlength inb <= AddrPS.img_lo \/ AddrPS.img_hi <= inp - 4) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) inp (zlength inb) ->
      (bv_unsigned sp <= inp -> bv_unsigned sp + 4 <= inp) ->
      inp + zlength inb <= ab ->
      (forall a, inp - 4 <= a < inp + zlength inb ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegsS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ ZiStmtZcEQW.zi_out_rw_ok outp out_cap ->
      (forall x : word, outp <= bv_unsigned x < outp + out_cap -> m x <> None) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      outp + out_cap <= ab ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)
         /\ (0 <> 0 -> ~ (fun _ _ _ _ => False) HA (is_head ist) hd a) /\ ~ ZiStmtHkP.hi_X ZiStmtHkP.HI_ZC a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                            /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      implM psegsS (zliftZC raw_malloc raw_free (ZiStmtHkP.hi_req ZiStmtHkP.HI_ZC) G0
                     (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
           ZiStmtZcE.zi_hook_postE (ZiStmtHkP.zi2X_h (fun _ _ _ _ => False) ZiStmtHkP.HI_ZC (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hd') d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
                /\ ZiRepP.srep_inf_h (ZiStmtHkP.hi_kind ZiStmtHkP.HI_ZC) m' L' HA pv (zr_strm zr) ist'
                /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                                 (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                /\ (exists junk', rw_cells psegsS m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                       CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
                /\ (0 <> 0 -> (fun _ _ _ _ => True) m' HA (is_head ist) hd')
                /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATE) fc None m (seg_rom psegsS)).

  Lemma inflate_stmtP_zcQM_of_hooks :
    HookGPE.zalloc_hook_granted_gE ZiStmtHkP.HI_ZC ->
    HookGPE.zalloc_hook_denied_gE ZiStmtHkP.HI_ZC (fun _ => Z_to_bv 64 DslZlibS.ENOMEM) ->
    inflate_stmtP_zcQM.
  Proof using.
    intros G D.
    pose proof (ZiInflHkPEQW.infl_stmt_at0Q (hi := ZiStmtHkP.HI_ZC) (fun _ => Z_to_bv 64 DslZlibS.ENOMEM)
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RHeapHdr4Proof.rheap_hdr4_spec
                  (fun fx => @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P.InflBind6p.LOOP6p fx)
                  (fun fx => @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P.Callee6cBp.crc32_run6pj_rl fx
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.CalleeKits6p.ROM6p
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.CalleeKits6p.rom_local6p_ok)
                  InfcLoop.dispatch_okc InfcCall.entryc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.padc_proof
                  InfcLoop.inf_loop_rcc InfcCall.postc InfcWb0.askwb
                  G D (fun s C => InflateCarrier.car_lxs s C)) as H0.
    unfold ZiInflHkPEQW.infl_stmt_atQ, ZiInflHkPEQW.infl_stmt_puQ, ZiInflHkPEQW.pu_okQ in H0.
    unfold inflate_stmtP_zcQM.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk
           PRE CB0 HE SR HAT H3 HF HR HRA HFP CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR HS IAB INDJ
           OUT OCAP OPL MAPO OUTR OAB FLR ODJ E0.
    apply ZHooksSFacts.zliftZC_implM_of.
    eapply implM_mono;
      [exact (H0 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                 lo ab pv flush inp outp out_cap errv inb z ist hd junk
                 PRE CB0 SR HAT H3 HF HR HRA HFP CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR HS IAB INDJ
                 OUT OCAP OPL MAPO OUTR OAB FLR ODJ E0)|].
    intros [[[ist' zr] hd'] d'] st' ms' HP. cbn [fst snd] in HP |- *.
    eapply (ZiInflZcPfPE.zi_hook_postE_of_D _ _ _ _ _ _ _ errv); [exact HE| exact HP].
  Qed.


  Theorem dinf0_zcPEQM : inflate_stmtP_zcQM.
  Proof using.
    exact (inflate_stmtP_zcQM_of_hooks
             (HookGPEProof.zalloc_hook_granted_gE_zc (ZcHookZaP.zc_zalloc_granted_ok RF_mallocE.rmalloc_spec_e))
             (HookGPEProof.zalloc_hook_denied_gE_zc ZcHookZaP.zc_zalloc_denied_ok)).
  Qed.
End ZiInflZcPEQW.
