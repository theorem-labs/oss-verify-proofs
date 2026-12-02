(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateIeq InflateHead GzHeader Prog.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepP AddrPS RMalloc_ifaceP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtHrepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD DslMonad DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiRepP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmtDP ZiStmt2DP HookP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import FlGen6p FlInf6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require HarnessFacts InflateCarDef InflateInvCall InflateIeqApi.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflInvC InflCallC InflWb0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require InflCtx6p Callee6cp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require CalleeKits6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiInflProofHkPE ZiInflMsgP ZiInflRHkPE ZiInflWHkPE HookRawP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateIeq16 InflateResultOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtHkP HookGP HookGPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflatePadOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadAt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiInflProofHkPEQW ZiInflWHkPEQW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtZcEQW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RHeapHdr4.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section ZiInflGQ.
  Context {rc : runConstT}.



  Context {hi : ZiStmtHkP.hook_inst} {HKOK : HookGP.HkOk hi}.
  Variable den_err : word -> word.
  #[local] Abbreviation zaH := (ZRepP.hk_za (ZiStmtHkP.hi_kind hi)).
  #[local] Abbreviation zfH := (ZRepP.hk_zf (ZiStmtHkP.hi_kind hi)).
  #[local] Abbreviation hdrH := (ZRepP.hk_hdr (ZiStmtHkP.hi_kind hi)).
  Let HDR_lo : 0 <= hdrH <= 32 := proj1 HookGP.hk_hdr_ok.

  Let REQ1 : forall n, 0 <= n <= 2 ^ 23 -> ZiStmtHkP.hi_req hi n 1 = hdrH + n := HookGP.hk_req1.

  Let HX_sub : forall a, ZiStmtHkP.hi_X hi a -> HookP.hook_X a := HookGP.hk_x_sub.



  Lemma infl_G_hp0Q :
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header) (junk : list byte) (sz : Z),

      @RHeapHdr4.rheap_hdr4_stmt rc ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st)) <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->


      (forall fx' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState, @InflCtx6p.loop_stmt fx') ->
      (forall fx' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState, @Callee6cp.crc32_run6pj fx' CalleeKits6p.ROM6p) ->
      InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt -> InflWb0.askwb_stmt ->
      (HookGPE.zalloc_hook_granted_gE hi) ->

      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      ZiRepP.srep_inf_h (ZiStmtHkP.hi_kind hi) m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist 0 ->
      InflateCarDef.CAR ist -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrPS.img_lo \/ AddrPS.img_hi <= pv) -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegsS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      InflPadPlace.pad_place psegsS m inp ->
      (inp + zlength inb <= AddrPS.img_lo \/ AddrPS.img_hi <= inp - 4) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) inp (zlength inb) ->
      (bv_unsigned sp <= inp -> bv_unsigned sp + 4 <= inp) ->
      inp + zlength inb <= ab ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegsS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ ZiStmtZcEQW.zi_out_rw_ok outp out_cap ->
      (forall x : word, outp <= bv_unsigned x < outp + out_cap -> m x <> None) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      outp + out_cap <= ab ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      (forall a, outp <= a < outp + out_cap -> ~ ZiStmtHkP.hi_X hi a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
         /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                             /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->

      is_mode ist = SYNC \/ LXS4 ist ->
      snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush) = Some sz ->
      aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false ->
      ZiInflProofHkPE.infl_goal (hi := hi) den_err d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd.
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk sz
           LAW CBRK LOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAG
           PRE SR HAT CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR HS IAB INDJ OUT OCAP OPL MAPO OUTR OAB FLR ODJ NXO E0
           LXi ASKi AEB.

    assert (BI : inp + zlength inb < 2^63).
    { pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AB & _). lia. }

    unfold ZiRepP.srep_inf_h, srep_inf_hz in SR. destruct SR as (sT & (SQ & RQ) & X).
    unfold srep_inf_x_hz in X. destruct X as (S & W & h & SAt).

    pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0. destruct SQ0 as (EC0 & _).
    injection EC0 as _ _ _ _ _ _ _ EHD _ _ _ _ _ _ _ _ _ _ _ _ _.
    assert (Eh : h = 0).
    { pose proof SAt as (_ & GA & _). unfold ZRepP.gzh_addr in GA. unfold head_at in HAT. rewrite EHD in GA.
      revert GA HAT. destruct (is_head ist =? 0); intros GA HAT; [exact GA|].
      destruct GA as (_ & GA1 & GA2). rewrite HAT in GA1. injection GA1 as E1. lia. }
    subst h.

    pose proof SAt as (ZS & _).
    pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & Z9 & _).
    destruct Z9 as (ma & ZM & MC).
    pose proof (ZiInflMsgP.zmsgP_msg6p (zs_msg z) ltac:(rewrite ZM; discriminate)) as ZM6.
    rewrite ZM in ZM6. injection ZM6 as Ema.
    assert (MSGC : rw_cells psegsS m (pv + AddrPS.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))]).
    { unfold FL_MSGA. rewrite <- Ema. exact MC. }

    assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
    { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4).
      unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm]. unfold ZIface.zlength, Prelim.zlength in *.
      repeat split; try exact INBB; lia. }
    assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
    assert (N4G : zlength inb + 4 < 2 ^ 32) by lia.
    destruct (InflateIeq16.SEQ_INFL16 None ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & _).
    assert (HASK : snd (HarnessFacts.inflate_p ivar_16 None sT (mkZCall inb out_cap z) flush) = Some sz)
      by (rewrite EASK; exact ASKi).

    destruct (ZiInflProofHkPEQW.infl_L1Q d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist sT S W junk PRE SQ SAt CUR OUT MAPO
                LOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC
                CARi URO PV0 PVI PVR PVAB INB INBB N4 PAD INI INR HS INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI)
      as (_ & LW & APX).

    assert (MR : let rM := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                                      (mkZCall inb out_cap z) flush)) in
       ZRepP.zmsgP (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)).
    { pose proof (InflateResultOk.infl_result_ok (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist (mkZCall inb out_cap z)
                    flush CARi ZC N4') as RO.
      cbv zeta in RO |- *. destruct RO as (Q1 & Q2 & Q3 & Q4 & Q5 & FB & MS).
      split.
      { apply ZiInflMsgP.zmsgP_msg6p. destruct MS as [EM|LM].
        - rewrite EM. cbn [zc_strm]. rewrite ZM. discriminate.
        - exact (ZiInflRHkPE.zmsgP_lit _ LM). }
      split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|]. split; [exact Q5 | exact FB]. }
    exact (ZiInflWHkPEQW.infl_G_coreQ den_err d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd CBRK sT S W junk PRE SQ RQ SAt OUT MAPO NXO
             None sz LAW POSTC ZAG CARi ZC N4G ASKi AEB (LW ASKWB None sz HASK) APX URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR HS PAD
             (fun a Ha => conj (proj1 (ODJ a Ha)) (proj1 (proj2 (ODJ a Ha)))) OAB MR).
  Qed.
End ZiInflGQ.
