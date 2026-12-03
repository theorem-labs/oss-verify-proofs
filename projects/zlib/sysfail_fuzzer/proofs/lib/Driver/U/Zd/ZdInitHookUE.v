(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import HookRawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import HookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookRawUE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdInitHookU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section CE.
  Context {rc : runConstT}.
  Hypothesis ZAD : zalloc_hook_denied.
  Hypothesis ZAGE : HookRawUE.zalloc_hook_grantedE.

  Lemma di_zaE : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev) (d dd : DS) (st : PState)
      (LB : list block) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo ab items size : Z) (errv : word) (b : bool),
    hook_preR dd st LB m errv ra sp tp fc lo ab -> aef_bit (d_sched32 dd) (sched_ext (d_cfg dd)) (d_alloc_n dd) = b ->
    0 <= items < 2^32 -> 0 <= size < 2^32 -> items * size + HOOK_HDR < 2^32 ->
    Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried ->
    (b = true ->
     forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
       frm0 fc' -> RHEAP st LB m' -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick dd) ->
       mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) -> rw_cells psegsUS m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       rpres LB (bv_unsigned sp) hook_X m m' ->
       implM psegsUS (replayD raw_malloc raw_free rest d) st Q
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             FR' (ret_pc ra) fc' None m' (seg_rom psegsUS))) ->
    (b = false ->
     forall (q : bptr) (st' : PState) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word)
            (fc' : bv 32) (m' : mem) (A : Z) (body : list byte),
       Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried ->
       frm0 fc' -> RHEAP st' ((q, A, req_fa items size) :: LB) m' -> ps_so st' = ps_so st ->
       rw_cells psegsUS m' A [C8 (Z_to_bv 64 (items * size))] ->
       rw_cells psegsUS m' (A + HOOK_HDR) [CB (Z.to_nat (items * size)) body] ->
       aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick dd) ->
       mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) -> rw_cells psegsUS m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       rpres LB (bv_unsigned sp) hook_X m m' ->
       implM psegsUS (replayD raw_malloc raw_free rest (d_grant d (d_alloc_n dd) q (req_fa items size))) st' Q
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (A + HOOK_HDR)) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             FR' (ret_pc ra) fc' None m' (seg_rom psegsUS))) ->
    implM psegsUS
      (replayD raw_malloc raw_free
         (zev_of b (d_alloc_n dd) items size :: rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrUS.f_fa_zalloc_hook) fc None m (seg_rom psegsUS)).
  Proof.
    intros until b. intros HPR HB I0 S0 IS CB KD KG. subst b.
    destruct (aef_bit (d_sched32 dd) (sched_ext (d_cfg dd)) (d_alloc_n dd)) eqn:GB; cbn [zev_of replayD].
    -  
      apply implM_prefix'.
      eapply evt_cut; [eapply ZAD; [exact HPR | exact I0 | exact S0 | exact IS | exact GB] |].
      cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                            & E & FRM' & HP' & AEF' & MI' & ST' & ERR' & AUX' & RP').
      subst ms'. apply evt_done. exact (KD eq_refl _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR' fc' m' FRM' HP' AEF' MI' ST' ERR' AUX' RP').
    -  
      apply implMD_bind_cps.
      eapply implMD_liftP; [eapply ZAGE; [exact HPR | exact I0 | exact S0 | exact IS | exact GB | exact CB] |].
      cbv beta. intros r st3 ms3 HR. destruct r as [q|]; [| apply evt_done; apply implMD_unr].
      eapply evt_cut; [exact HR |]. cbv beta.
      intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                  & A & E & CB' & FRM' & HP' & SO' & HDR & (body & BODY) & AEF' & MI' & ST' & ERR' & AUX' & RP').
      subst ms4. apply evt_done. cbn [fst snd]. apply implM_modify_seq. cbv beta.
      exact (KG eq_refl q st3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR' fc' m' A body CB' FRM' HP' SO' HDR BODY AEF' MI' ST' ERR'
               AUX' RP').
  Qed.
End CE.
