(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateIeq InflateHead GzHeader Prog.
Import -(notations) ZIface InflateState.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_ifaceP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtHrepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU ZiStmt2DU HookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import FlGen6u FlInf6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require HarnessFacts InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_LenF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_Cl3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_ClS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflInvC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflWb0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtHkU HookGU HookGUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadAt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateIeqH InflateIeqHW InflateHpTie InflateCarrier.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp Require PSpMD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflProofHkUEW ZiInflHkUEW ZiInflRHUEW ZiInflTopHUEW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfcLoop InfcCall InfcWb0 InfcFastOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InfcClPinvU InfcLlU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require InfcFfOk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma zi_hook_post_e_monoUEW {rc : runConstT} : forall (X X' : Z -> Prop) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
    (errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo ab rcv : Z) (d' : DS) (st' : PState)
    (P P' : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop) (ms' : machine_state),
  (forall a, X a -> X' a) -> (forall m' L nb fr, P m' L nb fr -> P' m' L nb fr) ->
  ZiStmt2DUE.zi_hook_post_e X d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms' ->
  ZiStmt2DUE.zi_hook_post_e X' d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P' ms'.
Proof.
  intros X X' d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P P' ms' XS PS H.
  unfold ZiStmt2DUE.zi_hook_post_e in *.
  destruct H as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR' & fc' & m' & nb & NL & fr & LBL'
                 & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & C18 & RP & PP).
  exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR', fc', m', nb, NL, fr, LBL'.
  do 18 (split; [assumption|]). split; [| apply PS; exact PP].
  unfold rpres in RP |- *. intros a Ha Hc HX'. apply (RP a Ha Hc). intros HX. apply HX'. apply XS. exact HX.
Qed.

Section ZiInflCloseUE.
  Context {rc : runConstT}.

  

  Definition infl_stmt_atUEW (hp : Z) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header) (junk : list byte),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      ZiRepU.srep_inf m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist hp ->
      (hp <> 0 -> ZtHrepU.hrep m HA (is_head ist) hd) ->
      (is_head ist <> 0 -> ZiHdKept.hfit hd) ->
      (is_head ist <> 0 -> forall r, In r (ZtRepU.head_ranges HA (is_head ist, hd)) ->
           rclient_range LB (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegsUS m (fst r) (snd r)
           /\ (fst r + snd r <= AddrUS.img_lo \/ AddrUS.img_hi <= fst r) /\ fst r + snd r <= ab) ->
      (is_head ist <> 0 -> ZtRepU.ranges_apart (ZtRepU.head_ranges HA (is_head ist, hd))) ->
      (is_head ist <> 0 -> forall a, ZtHrepU.hfp HA (is_head ist) hd a ->
           ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      InflateCarDef.CAR ist ->
      ArmStmtSU.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegsUS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegsUS m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (inp + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      inp + zlength inb <= ab ->
      (forall a, inp - 4 <= a < inp + zlength inb ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegsUS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ (outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      outp + out_cap <= ab ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)
         /\ (hp <> 0 -> ~ ZtHrepU.hfp HA (is_head ist) hd a) /\ ~ HookU.hook_X a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                            /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      ZiInflRHUEW.infl_goal_hUEW d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd hp.

   
  Lemma infl_stmt_splitUEW :
    (forall hp, infl_stmt_atUEW hp) -> ZiStmt2DUE.inflate_stmtU_e ZiRepU.srep_inf ZtHrepU.hrep ZtHrepU.hfp.
  Proof using.
    intros H. unfold ZiStmt2DUE.inflate_stmtU_e.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap hp errv inb z ist hd junk.
    exact (H hp d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR
             fc lo ab pv flush inp outp out_cap errv inb z ist hd junk).
  Qed.

  

  Lemma infl_stmt_at0UEW :
    InflA_LenF.ffok_stmt -> InflA_LenF.fastok_stmt -> InflA_Cl3.InflA_Codelens7.cl_pinv_stmt ->
    InflA_Cl3.InflA_Codelens10.cb_c_stmt -> InflA_ClS.InflA_LenlensS.ll1_stepc_stmt ->
    InflA_ClS.InflA_LenlensS.ll2c_stmt -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
    InflCallC.rcc_stmt -> InflCallC.postc_stmt -> InflWb0.askwb_stmt ->
    HookGUE.zalloc_hook_granted_gE ZiStmtHkU.HI_FA -> HookGUE.zalloc_hook_denied_gE ZiStmtHkU.HI_FA (fun e => e) ->
    infl_stmt_atUEW 0.
  Proof using.
    intros FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAG ZAD.
    pose proof (ZiInflHkUEW.infl_stmt_at0 (hi := ZiStmtHkU.HI_FA) (fun e => e)
                  FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAG ZAD
                  (fun s C => InflateCarrier.car_lxs s C)) as H0.
    unfold ZiInflHkUEW.infl_stmt_at, ZiInflHkUEW.infl_stmt_pu, ZiInflHkUEW.pu_ok in H0.
    unfold infl_stmt_atUEW.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk
           PRE CB0 SR HAT HR HF1 HF2 HF3 HF4 CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL OUTR
           OAB FLR ODJ E0.
    assert (ODJ' : forall a, outp <= a < outp + out_cap ->
              ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)
              /\ (0 <> 0 -> ~ (fun _ _ _ _ => False) HA (is_head ist) hd a) /\ ~ ZiStmtHkU.hi_X ZiStmtHkU.HI_FA a).
    { intros a Ha. destruct (ODJ a Ha) as (X1 & X2 & X3 & _ & X5).
      split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [intros _ F; exact F| exact X5]. }
    unfold ZiInflRHUEW.infl_goal_hUEW.
    eapply PSpMD.implM_post_evt.
    { exact (H0 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
               lo ab pv flush inp outp out_cap errv inb z ist hd junk
               PRE CB0 SR HAT (fun _ => I) HF1 HF2 HF3 (fun _ a F => False_ind _ F) CARi URO PV0 PVI PVR PVAB CUR INB INBB N4
               (InflPadAt.pad_at_zero _ _ _ _ _ PAD) INI INR IAB INDJ OUT OCAP OPL OUTR OAB FLR ODJ' E0). }
    intros [[[ist' zr] hd'] d'] st' ms' POST. apply evt_done.
    unfold ZiInflProofHkUEW.zi_hook_postD in POST.
    match type of POST with context [if ?b then _ else _] => destruct b end;
      (eapply zi_hook_post_e_monoUEW; [| | exact POST]).
    all: try (intros a Ha; unfold ZiStmtHkU.zi2X_h, ZiStmt2DU.zi2X in *;
              destruct Ha as [H|[H|[H|[(H & _)|H]]]];
              [left; exact H| right; left; exact H| right; right; left; exact H| exfalso; apply H; reflexivity|
               right; right; right; right; exact H]).
    all: intros m' L' nb fr (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9);
         exact (conj P1 (conj P2 (conj P3 (conj P4 (conj P5 (conj P6 (conj P7 (conj (fun H => False_ind _ (H eq_refl)) P9)))))))).
  Qed.

  

  Theorem inflate_stmtU_e_ok :
    InflA_LenF.ffok_stmt -> InflA_LenF.fastok_stmt -> InflA_Cl3.InflA_Codelens7.cl_pinv_stmt ->
    InflA_Cl3.InflA_Codelens10.cb_c_stmt -> InflA_ClS.InflA_LenlensS.ll1_stepc_stmt ->
    InflA_ClS.InflA_LenlensS.ll2c_stmt -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
    InflCallC.rcc_stmt -> InflCallC.postc_stmt -> InflWb0.askwb_stmt ->
    HookGUE.zalloc_hook_granted_gE ZiStmtHkU.HI_FA -> HookGUE.zalloc_hook_denied_gE ZiStmtHkU.HI_FA (fun e => e) ->
    ZiStmt2DUE.inflate_stmtU_e ZiRepU.srep_inf ZtHrepU.hrep ZtHrepU.hfp.
  Proof using.
    intros FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAG ZAD.
    apply infl_stmt_splitUEW. intros hp.
    destruct (Z.eq_dec hp 0) as [->|NZ].
    - exact (infl_stmt_at0UEW FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAG ZAD).
    - unfold infl_stmt_atUEW.
      intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
             lo ab pv flush inp outp out_cap errv inb z ist hd junk
             PRE CB0 SR HAT HR HF1 HF2 HF3 HF4 CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL OUTR
             OAB FLR ODJ E0.
      pose proof (InflateCarrier.car_lxs ist CARi) as LXi.
      pose proof (InflateHpTie.seq_hlenq ist) as HLQ. pose proof (InflateHpTie.idisp_hl flush) as IDH.
      destruct (snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush)) as [sz|] eqn:ASK.
      + destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:AEB.
        * exact (ZiInflTopHUEW.infl_D_hpUEW d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                   s10 s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd junk hp sz
                   FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAD HLQ IDH NZ
                   PRE CB0 SR HAT HR HF1 HF2 HF3 HF4 CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL
                   OUTR OAB FLR ODJ E0 LXi ASK AEB).
        * exact (ZiInflTopHUEW.infl_G_hpUEW d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                   s10 s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd junk hp sz
                   FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAG HLQ IDH NZ
                   PRE CB0 SR HAT HR HF1 HF2 HF3 HF4 CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL
                   OUTR OAB FLR ODJ E0 LXi ASK AEB).
      + exact (ZiInflTopHUEW.infl_R_hpUEW d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd junk hp
                 FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC HLQ IDH NZ
                 PRE CB0 SR HAT HR HF1 HF2 HF3 HF4 CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL
                 OUTR OAB FLR ODJ E0 LXi ASK).
  Qed.

  

  Theorem inflate_stmtU_e_top :
    InflA_Cl3.InflA_Codelens10.cb_c_stmt ->
    HookGUE.zalloc_hook_granted_gE ZiStmtHkU.HI_FA -> HookGUE.zalloc_hook_denied_gE ZiStmtHkU.HI_FA (fun e => e) ->
    ZiStmt2DUE.inflate_stmtU_e ZiRepU.srep_inf ZtHrepU.hrep ZtHrepU.hfp.
  Proof using.
    intros CBC ZAG ZAD.
    exact (inflate_stmtU_e_ok InfcFfOk.ffokc InfcFastOk.fastok InfcClPinvU.cl_pinvc CBC InfcLlU.ll1_stepc InfcLlU.ll2c
             InfcLoop.dispatch_okc InfcCall.entryc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.padc_proof
             InfcLoop.inf_loop_rcc InfcCall.postc InfcWb0.askwb ZAG ZAD).
  Qed.
End ZiInflCloseUE.
