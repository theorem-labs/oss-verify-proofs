(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_u16f A_vop_u64F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpFrame SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_Vkit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Definition SA_WD_DIGEST : Z := (addr! (AddrAS.f_target_run + 0x964)).      
Definition SA_WD_R_U64 : Z := (addr! (AddrAS.f_target_run + 0xadc)).       
Definition SA_FMT_DIGEST_SHORT : Z := AddrAS.d_dsl____str__5.    
Definition SA_FMT_DIGEST : Z := AddrAS.d_dsl____str__6.          
Definition SA_STR_PASS : Z := AddrAS.d_dsl____str__7.            
Definition SA_STR_FAIL : Z := AddrAS.d_dsl____str__8.            
Definition sa_pf_str (ok : bool) : Z := if ok then SA_STR_PASS else SA_STR_FAIL.

Section WalkSA1.
  Context {rc : runConstT}.

  

  Lemma trSA_D1 :
    forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE lo : Z) (v : vmc) (payload : list byte)
           (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
           (x1 x5 x6 x7 x10 x11 x12 x14 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
      mv_pc v <= mv_frame_end v -> mv_frame_end v < 2^64 ->
      VAT psegsAS m (V_A F) v -> u8ro psegsAS m (mv_prog v) payload -> mem_inv psegsAS m -> u8_pre (V_A F) v payload ->
      stk psegsAS m lo (ac_sp F) -> lo + 48 <= ac_sp F -> ATOP <= lo ->
      (ac_sp F <= V_A F \/ V_A F + VSIZE <= ac_sp F - 48) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
      shbase_ok psegsAS m -> shz0 psegsAS m (V_A F) VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
      amem_rng (V_A F) VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrAS.img_hi <= V_A F ->
      rng RNG lo (ac_sp F - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
      rng RNG (V_A F) VSIZE -> rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE)) ->
      rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
       
      (forall y10 : word, mv_frame_end v - mv_pc v < 8 ->
         evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 y10 (wz SA_FMT_DIGEST_SHORT) x12 (wz (mv_frame_end v - mv_pc v))
                                   x14 (wz (mv_pc v)) x16 x17 x19 x20 (wz 1) x28 x29 x30 x31)
                       FR (wz SA_K_NOTE_FAIL) fc None m (seg_rom psegsAS))) ->
      

      (forall (y10 y12 y13 y15 y16 y17 : word) (m' : word -> option byte), 8 <= mv_frame_end v - mv_pc v ->
         munch [(V_A F + 16, V_A F + 24); (ac_sp F - 48, ac_sp F)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
         VAT psegsAS m' (V_A F) (vu4 v payload) -> u8ro psegsAS m' (mv_prog v) payload -> stk psegsAS m' lo (ac_sp F) ->
         shbase_ok psegsAS m' -> shz0 psegsAS m' (V_A F) VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
         evtF psegsAS RNG Q (MS (lregsSA F SPE (wz SA_WD_R_U64) x5 x6 x7 y10 (wz SA_FMT_DIGEST) y12 y13
                                   (wz (sa_pf_str (u64_val4 v payload =? mv_digest v))) y15 y16 y17
                                   (wz (mv_digest v)) (wz (u64_val4 v payload)) (wz 1) x28 x29 x30 x31)
                       FR (wz SA_K_LINE) fc None m' (seg_rom psegsAS))) ->
      evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 (wz (mv_frame_end v)) x14 (wz (mv_pc v))
                                x16 x17 x19 x20 x21 x28 x29 x30 x31)
                    FR (wz SA_WD_DIGEST) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31.
    intros PC FE V PB MI PRE ST LO LOA SEP PLO PLP SHB SZV SZP RV RP VIM FSTK FIMG FV FVS FP FPS KS KL.
    pose proof PRE as PRE0. pose proof PRE as (WF & _). pose proof (wf_pc v WF) as R1. unfold zu64 in R1.
    unfold lregsSA in *. unfold SA_WD_DIGEST, SA_K_NOTE_FAIL, SA_WD_R_U64, SA_K_LINE, SA_FMT_DIGEST_SHORT, SA_FMT_DIGEST,
      SA_STR_PASS, SA_STR_FAIL, sa_pf_str in *.
     
    zstep. zstep. zstep. zstep.
    destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 8) as [LT|GE].
    - brF_f Br. clear Br.  
      zstep. zstep. zstep. exact (KS _ LT).
    - brF_t Br. clear Br.  
      pose proof PRE as (_ & _ & VP & VB & _). pose proof (@ATOP_lo rc) as ALO.
      assert (VR : 0 <= V_A F /\ V_A F + VSIZE <= 2^64) by (unfold VSIZE in *; destruct RV as [[? ?]|[? ?]]; lia).
      unfold VSIZE in *. set (vA := V_A F) in *. pose proof V as V0. vat_open V0.
      zstep. zstep. zstep.
      eapply ExecF.evtF_cut.
      { eapply (A_vop_u64F_spec RNG (ac_sp F) (V_A F) v payload lo); eassumption. }
      intros ms1 (y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & -> & MU & WM & MI' & V' & PB' & ST' & SB' & SZV' & SZP').
      rewrite (ret_pc_even (addr! (AddrAS.f_target_run + 0xadc))) by first [reflexivity | lia].
      pose proof (wf_digest v WF) as R3. unfold zu64 in R3.
      assert (UB : 0 <= u64_val4 v payload < 2^64).
      { pose proof (u16_pre_next _ _ _ PRE) as PRE1. pose proof (u16_pre_next _ _ _ PRE1) as PRE2.
        pose proof (u16_pre_next _ _ _ PRE2) as PRE3.
        pose proof PRE as (_ & _ & _ & _ & _ & L0 & _). pose proof PRE1 as (_ & _ & _ & _ & _ & L1 & _).
        pose proof PRE2 as (_ & _ & _ & _ & _ & L2 & _). pose proof PRE3 as (_ & _ & _ & _ & _ & L3 & _).
        assert (B0 : 0 <= u16_val v payload < 2^16) by exact (proj1 (u16_bounds _ payload _ L0)).
        assert (B1 : 0 <= u16_val (vu1 v payload) payload < 2^16) by exact (proj1 (u16_bounds _ payload _ L1)).
        assert (B2 : 0 <= u16_val (vu2 v payload) payload < 2^16) by exact (proj1 (u16_bounds _ payload _ L2)).
        assert (B3 : 0 <= u16_val (vu3 v payload) payload < 2^16) by exact (proj1 (u16_bounds _ payload _ L3)).
        unfold u64_val4. lia. }
       
      zstep. zstep.
      destruct (Z.eqb_spec (u64_val4 v payload) (mv_digest v)) as [E|NE].
      + brF_t Br. clear Br.  
        zstep. zstep. zstep. zstep. zstep.
        try rewrite (proj2 (Z.eqb_eq _ _) E) in KL. exact (KL _ _ _ _ _ _ m' GE MU WM MI' V' PB' ST' SB' SZV' SZP').
      + brF_f Br. clear Br.  
        zstep. zstep. zstep. zstep. zstep. zstep.
        try rewrite (proj2 (Z.eqb_neq _ _) NE) in KL. exact (KL _ _ _ _ _ _ m' GE MU WM MI' V' PB' ST' SB' SZV' SZP').
  Qed.
End WalkSA1.
