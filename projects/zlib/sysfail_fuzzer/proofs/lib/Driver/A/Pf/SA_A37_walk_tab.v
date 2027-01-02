(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA A_flag A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A37_wdefs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma sa37_tab_eq_a : forall b, AddrAS.d_dsl_step__sizes + b * 4 = AddrAS.d_dsl_step__sizes + 4 * b.
Proof. intros b. lia. Qed.
Lemma sa37_tab_eq_b : forall b, b * 4 + AddrAS.d_dsl_step__sizes = AddrAS.d_dsl_step__sizes + 4 * b.
Proof. intros b. lia. Qed.

Section SA37WalkTab.
  Context {rc : runConstT}.

  

  Lemma sa37_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (pv sel FB tv ks : Z) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 -> 0 <= sel < 21 -> 0 <= FB -> FB + 512 <= 2^64 -> mem_inv psegsAS m ->
    0 <= SA37_TAB + 4 * sel -> SA37_TAB + 4 * sel + 4 <= 2^47 ->
    ro_cells psegsAS m (SA37_TAB + 4 * sel) [C4 (wz tv)] -> rng RNG (SA37_TAB + 4 * sel) 4 ->
    mrd psegsAS m (wa (shadow_of (SA37_TAB + 4 * sel))) = Some (Z_to_bv 8 ks) ->
    (ks = 0 \/ (1 <= ks <= 7 /\ (SA37_TAB + 4 * sel) mod 8 + 3 < ks)) ->
    rng RNG (shadow_of (SA37_TAB + 4 * sel)) 1 ->
    (pv = 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz sel) x11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 x21 (wz pv) x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
    (pv <> 0 -> forall y12 : word,
       evtF psegsAS RNG Q (MS (mkR (wz SA37_RET_GZB) x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) (sx32 (wz tv)) y12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (sx32 (wz tv)) (wz pv) (wz (FB + 304)) x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz AddrAS.f_gzbuffer) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz sel) x11 x12 x13 x14 x15 x16 x17
                              (wz FB) x19 x20 x21 (wz pv) x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA37_JOIN) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros PVR SR F0 F1 MI T0 T1 RO RT RDS AOK RSH K0 KC.
    unfold SA37_JOIN, SA37_RET_GZB, SA_DEPI, SA37_TAB in *.
     
    zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    -  
      subst pv. brF_f B0. try clear B0. zstep.
      first [exact (K0 eq_refl) | idtac "S2NULLGOAL"; match goal with |- ?G => idtac G end; fail 1].
    - brF_t B0. try clear B0.
       
      do 4 zstep.
      rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4.
      first [ rewrite (sa37_tab_eq_a sel) | rewrite (sa37_tab_eq_b sel)
            | idtac "S2TABFORM"; match goal with |- ?G => idtac G end; fail 1 ].
       
      remember (AddrAS.d_dsl_step__sizes + 4 * sel) as TA eqn:ETA.
       
      do 2 zstep.
      unfold shadow_of in RDS, RSH.
      set (QS := Z.shiftr TA 3 + SHB) in *.
      assert (RDQ : ov_read_bytes psegsAS m (wa QS) 1 = Some [Z_to_bv 8 ks])
        by (rewrite ov_rdn, rdn_unfold, RDS; reflexivity).
      first [ assert (QS0 : 0 <= QS)
                by (unfold QS, SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia)
            | idtac "noQS0" ].
       
      zstep.
      destruct (Z.eqb_spec ks 0) as [KZ|KN].
      +  
        subst ks. zstep. brlit.
         
        do 5 zstep.
        first [exact (KC PNZ _) | idtac "S2FASTGOAL"; match goal with |- ?G => idtac G end; fail 1].
      +  
        assert (KR : 1 <= ks <= 7 /\ TA mod 8 + 3 < ks) by (destruct AOK as [A0|(A1 & A2)]; [lia | split; assumption]).
        destruct KR as [KR KA].
        rewrite (sxb_small ks) by lia.
         
        zstep. brF_f K3. try clear K3.
        zstep. zstep. zstep. zstep.
        first [ rewrite (lts_land7p3_20 TA ks) by lia
              | idtac "S2SLOWBR"; match goal with |- ?G => idtac G end; fail 1 ].
        brlit. zstep.
         
        do 5 zstep.
        first [exact (KC PNZ _) | idtac "S2SLOWGOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.
End SA37WalkTab.
