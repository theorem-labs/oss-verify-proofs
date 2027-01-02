(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS ZRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD DslMonad DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import HookRawP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import HookP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcHookZaP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtHkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Exec.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).



Class HkOk (hi : ZiStmtHkP.hook_inst) : Prop := {
  hk_hdr_ok : 0 <= ZRepP.hk_hdr (ZiStmtHkP.hi_kind hi) <= 32 /\ ZRepP.hk_hdr (ZiStmtHkP.hi_kind hi) mod 16 = 0;
  hk_za_ok : 0 < ZRepP.hk_za (ZiStmtHkP.hi_kind hi) < 2 ^ 64;
  hk_zf_ok : 0 < ZRepP.hk_zf (ZiStmtHkP.hi_kind hi) < 2 ^ 64;
  hk_za_even : ZRepP.hk_za (ZiStmtHkP.hi_kind hi) mod 2 = 0;
  hk_req1 : forall n, 0 <= n <= 2 ^ 23 -> ZiStmtHkP.hi_req hi n 1 = ZRepP.hk_hdr (ZiStmtHkP.hi_kind hi) + n;
  hk_x_sub : forall a, ZiStmtHkP.hi_X hi a -> HookP.hook_X a }.

Section HookGP.
  Context {rc : runConstT}.
  Variable hi : ZiStmtHkP.hook_inst.
  #[local] Abbreviation zaH := (ZRepP.hk_za (ZiStmtHkP.hi_kind hi)).
  #[local] Abbreviation hdrH := (ZRepP.hk_hdr (ZiStmtHkP.hi_kind hi)).

   
  Definition zalloc_hook_denied_g : Prop :=
    forall (dd : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab items size : Z) (errv : word),
      hook_preR dd st LB m errv ra sp tp fc lo ab ->
      0 <= items < 2^32 -> 0 <= size < 2^32 -> items * size + hdrH < 2^32 ->
      aef_bit (d_sched32 dd) (sched_ext (d_cfg dd)) (d_alloc_n dd) = true ->
      evt psegsS
        (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32)
                           (m' : mem) (errv' : word),
           ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7'
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                    FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
           /\ frm0 fc' /\ RHEAP st LB m' /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' (dd_tick dd)
           /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
           /\ rpres LB (bv_unsigned sp) (ZiStmtHkP.hi_X hi) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 zaH) fc None m (seg_rom psegsS)).

  

  Definition zalloc_hook_granted_g : Prop :=
    forall (dd : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab items size : Z) (errv : word),
      hook_preR dd st LB m errv ra sp tp fc lo ab ->
      0 <= items < 2^32 -> 0 <= size < 2^32 -> items * size + hdrH < 2^32 ->
      aef_bit (d_sched32 dd) (sched_ext (d_cfg dd)) (d_alloc_n dd) = false ->
      implM psegsS (raw_malloc (ZiStmtHkP.hi_req hi items size)) st
        (fun r st' ms' => match r with
           | None => True
           | Some q =>
               evt psegsS
                 (fun ms'' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word)
                                     (fc' : bv 32) (m' : mem) (errv' : word) (A : Z),
                    ms'' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (A + hdrH)) a1' a2' a3' a4' a5' a6' a7'
                                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                             FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
                    /\ frm0 fc' /\ RHEAP st' ((q, A, ZiStmtHkP.hi_req hi items size) :: LB) m' /\ ps_so st' = ps_so st
                    /\ (hdrH <> 0 -> rw_cells psegsS m' A [C8 (Z_to_bv 64 (items * size))])
                    /\ (exists body, rw_cells psegsS m' (A + hdrH) [CB (Z.to_nat (items * size)) body])
                    /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' (dd_tick dd)
                    /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv']
                    /\ rauxv_ok m' ab /\ rpres LB (bv_unsigned sp) (ZiStmtHkP.hi_X hi) m m')
                 ms'
           end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 zaH) fc None m (seg_rom psegsS)).
End HookGP.

 
Section Bridges.
  Context {rc : runConstT}.

  Lemma zalloc_hook_denied_g_fa : zalloc_hook_denied -> zalloc_hook_denied_g ZiStmtHkP.HI_FA.
  Proof using rc.
    intros D. unfold zalloc_hook_denied_g. intros until errv. intros PRE HI HS HN HB.
    eapply Exec.evt_mono; [exact (D dd st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                     t3 t4 t5 t6 FR fc lo ab items size errv PRE HI HS HN HB)|].
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & POST).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', errv. exact POST.
  Qed.

  Lemma zalloc_hook_granted_g_fa : zalloc_hook_granted -> zalloc_hook_granted_g ZiStmtHkP.HI_FA.
  Proof using rc.
    intros G. unfold zalloc_hook_granted_g. intros until errv. intros PRE HI HS HN HB.
    eapply implM_mono; [exact (G dd st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                 t3 t4 t5 t6 FR fc lo ab items size errv PRE HI HS HN HB)|].
    intros [q|] st' ms' K; [|exact I].
    eapply Exec.evt_mono; [exact K|].
    intros ms'' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & errv'
                 & A & EMS & F0 & HP & SO & HC & BODY & REST).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', errv', A.
    split; [exact EMS|]. split; [exact F0|]. split; [exact HP|]. split; [exact SO|].
    split; [intros _; exact HC|]. split; [exact BODY| exact REST].
  Qed.

  Lemma zalloc_hook_denied_g_zc : ZcHookZaP.zc_zalloc_denied -> zalloc_hook_denied_g ZiStmtHkP.HI_ZC.
  Proof using rc.
    intros D. unfold zalloc_hook_denied_g. intros until errv. intros PRE HI HS HN HB.
    eapply Exec.evt_mono; [exact (D dd st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                     t3 t4 t5 t6 FR fc lo ab items size errv PRE HI HS ltac:(cbn in HN; lia) HB)|].
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & POST).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', (Z_to_bv 64 DslZlibS.ENOMEM).
    exact POST.
  Qed.
End Bridges.

 
#[global] Instance hk_ok_fa : HkOk ZiStmtHkP.HI_FA.
Proof.
  constructor; cbn [ZiStmtHkP.hi_kind ZiStmtHkP.HI_FA ZRepP.HK_FA ZRepP.hk_hdr ZRepP.hk_za ZRepP.hk_zf
                    ZiStmtHkP.hi_req ZiStmtHkP.hi_X]; unfold ZRepP.HOOK_HDR.
  - lia.
  - lia.
  - lia.
  - reflexivity.
  - intros n Hn. unfold req_fa. lia.
  - intros a Ha. exact Ha.
Qed.

#[global] Instance hk_ok_zc : HkOk ZiStmtHkP.HI_ZC.
Proof.
  constructor; cbn [ZiStmtHkP.hi_kind ZiStmtHkP.HI_ZC ZRepP.HK_ZC ZRepP.hk_hdr ZRepP.hk_za ZRepP.hk_zf
                    ZiStmtHkP.hi_req ZiStmtHkP.hi_X].
  - lia.
  - lia.
  - lia.
  - reflexivity.
  - intros n Hn. destruct (ZcHookZaP.zc_req n 1 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & E). rewrite E. lia.
  - intros a Ha. unfold ZiStmtHkP.zc_X in Ha. unfold HookP.hook_X. left. exact Ha.
Qed.
