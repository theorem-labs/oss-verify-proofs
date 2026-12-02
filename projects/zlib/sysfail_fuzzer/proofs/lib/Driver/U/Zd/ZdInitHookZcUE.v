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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import HookRawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import HookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHookU ZcHookUE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Definition ZC_HDR : Z := 0.

 
Definition zev_of (bit : bool) (i items size : Z) : zev :=
  if bit then ZD i else ZA (Z.to_N i) (req_zc items size).

 
Definition d_grant (d : DS) (i : Z) (q : bptr) (req : Z) : DS := sd_blocks d ((Z.to_N i, (q, req)) :: d_blocks d).

Section C.
  Context {rc : runConstT}.
  Hypothesis ZAD : ZcHookUE.zc_zalloc_denied_e.
  Hypothesis ZAG : ZcHookUE.zc_zalloc_granted_e.

  Lemma di_za : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev) (d dd : DS) (st : PState)
      (LB : list block) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo ab items size : Z) (errv : word) (b : bool),
    hook_preR dd st LB m errv ra sp tp fc lo ab -> Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried ->
    aef_bit (d_sched32 dd) (sched_ext (d_cfg dd)) (d_alloc_n dd) = b ->
    0 <= items < 2^32 -> 0 <= size < 2^32 -> items * size < 2^32 ->
    (b = true ->
     forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
       frm0 fc' -> RHEAP st LB m' -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick dd) ->
       mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) -> rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 12)] -> rauxv_ok m' ab ->
       rpres LB (bv_unsigned sp) ZcHookU.zc_X m m' ->
       implM psegsUS (replayD raw_malloc raw_free rest d) st Q
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             FR' (ret_pc ra) fc' None m' (seg_rom psegsUS))) ->
    (b = false ->
     forall (q : bptr) (st' : PState) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word)
            (fc' : bv 32) (m' : mem) (A : Z) (body : list byte),
       frm0 fc' -> RHEAP st' ((q, A, req_zc items size) :: LB) m' -> Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried ->
       ps_so st' = ps_so st ->
       rw_cells psegsUS m' (A + ZC_HDR) [CB (Z.to_nat (items * size)) body] ->
       aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick dd) ->
       mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) -> rw_cells psegsUS m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       rpres LB (bv_unsigned sp) ZcHookU.zc_X m m' ->
       implM psegsUS (replayD raw_malloc raw_free rest (d_grant d (d_alloc_n dd) q (req_zc items size))) st' Q
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (A + ZC_HDR)) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             FR' (ret_pc ra) fc' None m' (seg_rom psegsUS))) ->
    implM psegsUS
      (replayD raw_malloc raw_free
         (zev_of b (d_alloc_n dd) items size :: rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrUS.f_zcalloc) fc None m (seg_rom psegsUS)).
  Proof.
    intros until b. intros HPR BRK HB I0 S0 IS KD KG. subst b.
    destruct (aef_bit (d_sched32 dd) (sched_ext (d_cfg dd)) (d_alloc_n dd)) eqn:GB; cbn [zev_of replayD].
    -  
      apply implM_prefix'.
      eapply evt_cut; [eapply ZAD; [exact HPR | exact I0 | exact S0 | exact IS | exact GB] |].
      cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                            & E & FRM' & HP' & AEF' & MI' & ST' & ERR' & AUX' & RP').
      subst ms'. apply evt_done.
      exact (KD eq_refl _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR' fc' m' FRM' HP' AEF' MI' ST' ERR' AUX' RP').
    -  
      apply implMD_bind_cps.
      eapply implMD_liftP; [eapply ZAG; [exact HPR | exact BRK | exact I0 | exact S0 | exact IS | exact GB] |].
      cbv beta. intros r st3 ms3 HR. destruct r as [q|]; [| apply evt_done; apply implMD_unr].
      eapply evt_cut; [exact HR |]. cbv beta.
      intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                  & A & E & BRK' & FRM' & HP' & SO' & (body & BODY) & AEF' & MI' & ST' & ERR' & AUX' & RP').
      subst ms4. apply evt_done. cbn [fst snd]. apply implM_modify_seq. cbv beta.
      assert (BODY' : rw_cells psegsUS m' (A + ZC_HDR) [CB (Z.to_nat (items * size)) body])
        by (unfold ZC_HDR; rewrite Z.add_0_r; exact BODY).
      replace (Z_to_bv 64 A) with (Z_to_bv 64 (A + ZC_HDR)) by (unfold ZC_HDR; rewrite Z.add_0_r; reflexivity).
      exact (KG eq_refl q st3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR' fc' m' A body FRM' HP' BRK' SO' BODY' AEF' MI' ST' ERR'
               AUX' RP').
  Qed.
End C.
