(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocTree. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require Import RunDraw. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import F_memset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_zalloc_spec_r2 dsl_zalloc_spec_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.



Lemma dsl_zalloc_walk_e {rc : runConstT} :
  forall (T H : Type), RMallocE.rmalloc_stmt_e ->
  forall (L : dsl_limits), DSL_BUF_MAX L = 65536%N -> DSL_LIVE_MAX L = 4194304%N -> DSL_ARENA_HDR L = 16%N ->
  forall (sp vA n lo B : Z) (v : vmc) (d : dstate bptr T H) (s : PState) (LB : list block)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsUS m vA v -> vmc_wf v -> vA mod 8 = 0 -> sp <= vA -> vA + VSIZE <= B -> mv_live v = d_live d -> 0 <= mv_live v <= 4194304 ->
    0 <= n < 2^64 ->
    RHEAP s LB m -> rauxv_ok m B -> sp <= B -> B <= 2^47 -> stk psegsUS m lo sp -> ATOP <= lo -> AddrUS.img_hi <= lo -> lo <= sp - ZALLOC_STACK -> sp mod 16 = 0 ->
    rw_cells psegsUS m RERRNO [C4 errv] -> mem_inv psegsUS m -> frm0 fc ->
    ~ RMallocE.rbrk_untried s ->
    implM psegsUS (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc PState bptr T H raw_malloc L (Z.to_N n) d) s
          (fun r s' ms' => @dsl_zalloc_post rc T H x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 sp vA n v d s LB lo B m r s' ms'
                           /\ rw_cells psegsUS (ms_mem ms') RERRNO [C4 errv] /\ ~ RMallocE.rbrk_untried s')
          (MS (mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 n) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 U_DSL_ZALLOC) fc None m (seg_rom psegsUS)).
Proof.
  intros T H MALLOC L LBUF LLIVE LHDR.
  intros until x31. intros V WF AL SPV VB LIVE LR NR HP AUX SPB B47 ST CEIL GT LO SP16 ERR MI FRM NU.
  assert (VB2 : vA + 648 <= 2^64) by (unfold VSIZE in VB; lia).
  unfold ZALLOC_STACK, RMALLOC_STACK, VSIZE in *. unfold RERRNO in *.
  pose proof (wf_live v WF) as R1. pose proof (wf_arena v WF) as R2. unfold zu64 in R1, R2.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (munch_refl [(sp - 32, sp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc. rewrite LBUF, LLIVE, LHDR. unfold U_DSL_ZALLOC.
   
  apply implM_getD.
  vat_open V.
  destruct (N.ltb_spec 65536 (Z.to_N n)) as [NBIG|NOK].
  {  
    assert (NB : 65536 < n) by (apply N2Z.inj_lt in NBIG; rewrite Z2N.id in NBIG by lia; cbn in NBIG; lia).
    apply implMD_ret.
     
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. br_t Br. clear Br.
    zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
    apply evt_done. split; [| split; [cbn [ms_mem]; exact ERR| exact NU]].
    unfold dsl_zalloc_post. do 17 eexists.
    split; [reflexivity|]. split; [exact MI|]. split; [exact ST|]. split; [exact ERR|].
    split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor]|].
    split; [reflexivity|].
    split; [eapply (zalloc_pres_of_stack_munch s LB sp vA lo); [exact HP| exact MU| exact WM| constructor; [cbn; lia| constructor]| exact CEIL| exact GT]|].
    split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|].
    split; [eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]; constructor; [left; cbn; lia| constructor]|].
    vat_close. exact V. }
  assert (NS : n <= 65536) by (apply N2Z.inj_le in NOK; rewrite Z2N.id in NOK by lia; cbn in NOK; lia).
   
  apply implM_prefix.
  zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. br_f Br. clear Br.
  zstep. zstep. zstep. rewrite (land7_mod8 vA) by lia. br_f G0. clear G0.
  zstep. zstep. zstep. zstep. zstep.
  destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [LBIG|LOK].
  {  
    assert (LB2 : 4194304 < mv_live v + (16 + n)) by (apply N2Z.inj_lt in LBIG; rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia; cbn in LBIG; lia).
    br_f Br. clear Br. apply evt_done. apply implMD_ret.
    zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
    apply evt_done. split; [| split; [cbn [ms_mem]; exact ERR| exact NU]].
    unfold dsl_zalloc_post. do 17 eexists.
    split; [reflexivity|]. split; [exact MI|]. split; [exact ST|]. split; [exact ERR|].
    split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor]|].
    split; [reflexivity|].
    split; [eapply (zalloc_pres_of_stack_munch s LB sp vA lo); [exact HP| exact MU| exact WM| constructor; [cbn; lia| constructor]| exact CEIL| exact GT]|].
    split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|].
    split; [eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]; constructor; [left; cbn; lia| constructor]|].
    vat_close. exact V. }
  assert (LOK2 : mv_live v + (16 + n) <= 4194304) by (apply N2Z.inj_le in LOK; rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LOK by lia; cbn in LOK; lia).
  br_t Br. clear Br.
   
  zstep. zstep. zstep. apply evt_done.
  replace (Z.of_N (16 + Z.to_N n)) with (16 + n) by lia.
  eapply implMD_bind with (Q1 := fun p s' ms' =>
      RMallocE.rmalloc_post_e (Z_to_bv 64 (addr! (AddrUS.f_dsl_zalloc + 0x60))) (Z_to_bv 64 (sp + -32)) x3 (Z_to_bv 64 RATP) (Z_to_bv 64 vA) (Z_to_bv 64 (n + 16))
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc s LB (16 + n) lo B _ errv (fst p) s' ms' /\ snd p = d).
  { eapply implMD_liftP.
    - unfold RMallocE.rmalloc_stmt_e in MALLOC.
      eapply (MALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s LB (16 + n) lo B errv);
        rewrite ?(unsigned_lit (sp + -32)) by lia.
      + eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor; [left; cbn; lia| constructor].
      + eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor].
      + lia.
      + exact ST.
      + exact CEIL.
      + unfold RMALLOC_STACK. lia.
      + rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP. replace ((addr! (AddrUS.d_builtin_tls + 0xc8)) + -164) with (addr! (AddrUS.d_builtin_tls + 0x24)) by reflexivity. exact ERR.
      + exact MI.
      + reflexivity.
      + f_equal. lia.
      + lia.
    - intros a s' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
  cbv beta. intros r d' s' ms' [PO E]. cbn [fst snd] in PO, E. subst d'.
  destruct r as [p|]; [| apply implMD_unr].
  destruct PO as (t0 & t1 & t2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & RR & EE & MO).
   
  assert (EV : errv2 = errv).
  { cbn [RMallocE.rmalloc_errno_e] in EE. destruct EE as [EV| [U _]]; [exact EV| contradiction (NU U)]. }
  subst errv2. pose proof (MO NU) as NU'. clear EE MO.
  destruct RR as (A & junkb & -> & BR & HEAP2 & BLK & _).
  pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
  rewrite ?(unsigned_lit (sp + -32)) in ST2, HPR by lia. rewrite (unsigned_lit RATP) in ERR2 by (unfold RATP; lia). unfold RATP in ERR2.
  replace ((addr! (AddrUS.d_builtin_tls + 0xc8)) + -164) with (addr! (AddrUS.d_builtin_tls + 0x24)) in ERR2 by reflexivity.
  replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_dsl_zalloc + 0x60)))) with (Z_to_bv 64 (addr! (AddrUS.f_dsl_zalloc + 0x60))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
  assert (FR2 : rw_cells psegsUS m2 (sp + -32) [C8 x18; C8 x9; C8 x8; C8 x1]) by (eapply rheap_pres_rw_cells; [exact HPR| exact FR| left; lia]).
  assert (V2 : rw_cells psegsUS m2 vA (vcells v)) by (eapply rheap_pres_rw_cells; [exact HPR| vat_close; exact V| left; lia]).
  clear FR V ST MI ERR.
  pose proof (munch_refl [(A, A + (16 + n)); (vA + 176, vA + 192); (sp - 32, sp)] m2) as MU2. pose proof (wmono_refl psegsUS m2) as WM2.
  apply implM_modify_ret.
   
  zstep. br_f Br. clear Br. zstep. zstep. zstep. zstep.
  vat_open V2.
  replace (n + 16) with (16 + n) by lia.
  call (memset_specZ A 0 (16 + n)); [lia| lia| lia| lia| exact BLK| exact MI2|].
  apply zero_block_split in POST; [| lia]. destruct POST as [BH BP].
   
  zstep. zstep. rewrite (land15_mod16 A) by lia. br_f G1. clear G1.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. br_f G2. clear G2. zstep. zstep.
   
  zstep. zstep. zstep. zstep. zstep. release_frame FR2 ST2 sp. zstep.
   
  apply evt_done. split; [| split; [cbn [ms_mem]; exact ERR2| exact NU']].
  unfold dsl_zalloc_post. do 17 eexists.
  split; [reflexivity|]. split; [exact MI|]. split; [exact ST2|]. split; [exact ERR2|].
  split; [eapply rauxv_ok_frame; [exact AUX2| exact MU2| exact WM2|];
          constructor; [cbn; unfold RAUXV_CELL; lia| constructor; [cbn; unfold RAUXV_CELL; lia| constructor; [cbn; unfold RAUXV_CELL; lia| constructor]]]|].
  split; [exact SOE|].
  split; [eapply (zalloc_pres_grant s s' LB sp vA lo A (16 + n) p m m2); [exact HP| | exact MU2| exact WM2| | exact CEIL| exact GT| lia]; [| eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|]; constructor; [right; right; exists (p, A, 16 + n); split; [left; reflexivity| cbn; lia]|]; constructor; [left; cbn; lia|]; constructor; [left; cbn; lia| constructor]];
          eapply rheap_pres_trans; [| eapply rheap_pres_weaken; [exact HPR| lia| intros b Hb; exact Hb]];
          eapply (rheap_pres_of_stack_munch s LB sp lo); [exact HP| exact MU| exact WM| constructor; [cbn; lia| constructor]| exact CEIL| exact GT]|].
  exists p, A, m2. split; [reflexivity|]. split; [reflexivity|]. split; [exact BR|]. split; [exact LOK2|].
  split. { eapply rheap_pres_trans; [| eapply rheap_pres_weaken; [exact HPR| lia| intros b Hb; exact Hb]].
           eapply (rheap_pres_of_stack_munch s LB sp lo); [exact HP| exact MU| exact WM| | exact CEIL| exact GT].
           constructor; [cbn; lia| constructor]. }
  split; [exact MU2|]. split; [exact WM2|].
  split.
  { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
    constructor; [right; right; exists (p, A, 16 + n); split; [left; reflexivity| cbn; lia]|].
    constructor; [left; cbn; lia|]. constructor; [left; cbn; lia| constructor]. }
  split.
  { apply (proj2 (rw_cells_app psegsUS m3 A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + n))] [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).
    split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. exact BP. }
  vat_close. exact V2.
Qed.
