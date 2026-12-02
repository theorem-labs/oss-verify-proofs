(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateHead InflateSync GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef InfcLoop InfcCall InflatePad InfcWb0 InflateCarrier.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmt2DPE ZtHrepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiStmtHkP HookGP HookGPE ZiInflProofHkPE ZiInflHkPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require HookRawP HookRawPE HookRawPEProof HookRawPProof ZiInflPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadAt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require InflBind6p Callee6cBp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require CalleeKits6p.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section ZiInflFaPfPE.
  Context {rc : runConstT}.

   
  Lemma zalloc_hook_denied_gE_fa : HookGPE.zalloc_hook_denied_gE_fa_stmt.
  Proof using.
    intros D. unfold HookGPE.zalloc_hook_denied_gE. intros until errv. intros PRE HI HS HN HB.
    exact (D dd st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 FR fc lo ab items size errv PRE HI HS HN HB).
  Qed.

   
  Lemma zalloc_hook_granted_gE_fa : HookGPE.zalloc_hook_granted_gE_fa_stmt.
  Proof using.
    intros G. unfold HookGPE.zalloc_hook_granted_gE. intros until errv. intros PRE HI HS HN HB BRK.
    eapply implM_mono; [exact (G dd st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                 t3 t4 t5 t6 FR fc lo ab items size errv PRE HI HS HN HB BRK)|].
    intros [q|] st' ms' K; [|exact I].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Exec.evt_mono; [exact K|].
    intros ms'' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                 & A & EMS & BRK' & F0 & HP & SO & HC & BODY & AEF & MI & STK & ERR & AUX & RP).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', A.
    split; [exact EMS|]. split; [exact BRK'|]. split; [exact F0|]. split; [exact HP|]. split; [exact SO|].
    split; [intros _; exact HC|]. split; [exact BODY|].
    split; [exact AEF|]. split; [exact MI|]. split; [exact STK|]. split; [exact ERR|]. split; [exact AUX| exact RP].
  Qed.

   
  Lemma zi_hook_postE_of_Dfa : forall (L : list zev) (X X' : Z -> Prop) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo ab rcv : Z) (d' : DS) (st' : PState)
      (P P' : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop) (ms' : machine_state),
    (forall a, X a -> X' a) -> (forall m' L' nb fr, P m' L' nb fr -> P' m' L' nb fr) ->
    ZiInflProofHkPE.zi_hook_postD (fun e => e) errv L X d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms' ->
    ZiStmt2DPE.zi_hook_post_e X' d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P' ms'.
  Proof using.
    intros L X X' d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P P' ms' HX HPP H.
    unfold ZiInflProofHkPE.zi_hook_postD in H.
    assert (E : (if has_deny L then (fun e : word => e) errv else errv) = errv) by (destruct (has_deny L); reflexivity).
    rewrite E in H. clear E.
    unfold ZiStmt2DPE.zi_hook_post_e in H |- *.
    destruct H as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR' & fc' & m'
                    & nb & NL & fr & LBL' & EMS & BRK & F0 & RC & ED & AN & NBI & NBD & LR1 & LR2 & FRM & RH & SO & AEF
                    & MI & STK & ERR & AUX & RP & PP).
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR', fc', m', nb, NL, fr, LBL'.
    split; [exact EMS|]. split; [exact BRK|]. split; [exact F0|]. split; [exact RC|].
    split; [exact ED|]. split; [exact AN|]. split; [exact NBI|]. split; [exact NBD|].
    split; [exact LR1|]. split; [exact LR2|]. split; [exact FRM|]. split; [exact RH|]. split; [exact SO|].
    split; [exact AEF|]. split; [exact MI|]. split; [exact STK|]. split; [exact ERR|]. split; [exact AUX|].
    split; [eapply rpres_weaken; [exact RP| lia| intros b Hb; exact Hb| exact HX]|].
    apply HPP. exact PP.
  Qed.

   
  Lemma infl_stmt_at0_fa_e :
    HookGPE.zalloc_hook_granted_gE ZiStmtHkP.HI_FA -> HookGPE.zalloc_hook_denied_gE ZiStmtHkP.HI_FA (fun e => e) ->
    ZiInflPE.infl_stmt_at_e 0.
  Proof using.
    intros G D.
    pose proof (ZiInflHkPE.infl_stmt_at0 (hi := ZiStmtHkP.HI_FA) (fun e => e)
                  (fun fx => @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P.InflBind6p.LOOP6p fx)
                  (fun fx => @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P.Callee6cBp.crc32_run6pj_rl fx
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.CalleeKits6p.ROM6p
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.CalleeKits6p.rom_local6p_ok)
                  InfcLoop.dispatch_okc InfcCall.entryc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.padc_proof
                  InfcLoop.inf_loop_rcc InfcCall.postc InfcWb0.askwb
                  G D (fun s C => InflateCarrier.car_lxs s C)) as H0.
    unfold ZiInflHkPE.infl_stmt_at, ZiInflHkPE.infl_stmt_pu, ZiInflHkPE.pu_ok in H0.
    unfold ZiInflPE.infl_stmt_at_e.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk
           PRE CB0 SR HAT H3 HF HR HRA HFP CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ
           OUT OCAP OPL OUTR OAB FLR ODJ E0.
    assert (ODJ' : forall a, outp <= a < outp + out_cap ->
              ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)
              /\ (0 <> 0 -> ~ (fun _ _ _ _ => False) HA (is_head ist) hd a) /\ ~ ZiStmtHkP.hi_X ZiStmtHkP.HI_FA a).
    { intros a Ha. destruct (ODJ a Ha) as (X1 & X2 & X3 & _ & X5).
      split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [intros _ F; exact F| exact X5]. }
    eapply implM_mono;
      [exact (H0 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                 lo ab pv flush inp outp out_cap errv inb z ist hd junk
                 PRE CB0 SR HAT (fun _ => I) HF HR HRA (fun _ a F => False_ind _ F) CARi URO PV0 PVI PVR PVAB CUR INB INBB N4
                 (InflPadAt.pad_at_zero psegsS m inp inb out_cap PAD) INI INR IAB INDJ OUT OCAP OPL OUTR OAB FLR ODJ' E0)|].
    intros [[[ist' zr] hd'] d'] st' ms' HP. cbn [fst snd] in HP |- *.
    eapply (zi_hook_postE_of_Dfa _ _ _ d st LB LBL m errv); [| | exact HP].
    - intros a [X|[X|[X|[[_ F]|X]]]]; [left; exact X| right; left; exact X| right; right; left; exact X| destruct F|].
      right; right; right; right. exact X.
    - intros m' L' nb fr (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9).
      refine (conj E1 (conj E2 (conj E3 (conj E4 (conj E5 (conj E6 (conj E7 (conj _ E9)))))))).
      intros N0. exfalso. apply N0. reflexivity.
  Qed.

   
  Theorem infl_fa0_e : ZiInflPE.infl_stmt_at_e 0.
  Proof using.
    exact (infl_stmt_at0_fa_e
             (zalloc_hook_granted_gE_fa HookRawPEProof.zalloc_hook_grantedE_closed)
             (zalloc_hook_denied_gE_fa HookRawPProof.zalloc_hook_denied_ok)).
  Qed.
End ZiInflFaPfPE.
