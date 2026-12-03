(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require IS6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiEndWalkU ZiEndWalkUProof ZiLawsU ZiUpdU ZiApiU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiMarkU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmt2DUE.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section MarkUE.
  Context {rc : runConstT}.

  

  Lemma pure_post_sameU_e : forall X st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab (m : mem) rv z ist
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) fc errv,
    frm0 fc -> RHEAP st LB m -> rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m ->
    stk psegsUS m lo (bv_unsigned sp) -> ZiRepU.srep_inf m L HA pv z ist ->
    zi_pure_post_e ZiRepU.srep_inf X st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab m errv rv z ist
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (ret_pc ra) fc None m (seg_rom psegsUS)).
  Proof.
    intros. unfold zi_pure_post_e. do 16 eexists.
    split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. split; [eassumption|]. split; [apply rpres_refl| eassumption].
  Qed.

  Theorem mark_U_e : inflateMark_stmtU_e ZiRepU.srep_inf.
  Proof.
    unfold inflateMark_stmtU_e. intros until ist. intros PRE.
    destruct PRE as (SR & HP & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & PVz & PV8z & PVR & IBL).
    pose proof SR as SR0.
    destruct (ZiApiU.srep_inf_open _ _ _ _ _ _ SR) as (st' & S & W & hh & SQ & SAt & ZS4 & SM & WRS & S8 & SLO & SHI & PV0 & PV8 & PVH & MR).
    destruct (ZiUpdU.seq_core3 ist st' SQ) as (EMD & _ & _).
    assert (EBK : is_back st' = is_back ist).
    { destruct SQ as (E & _). unfold InflateIeq.icoreq in E. injection E. intros. assumption. }
    pose proof SAt as (_ & _ & SC & _ & _ & RG & _).
    pose proof (IS6.is6_back _ _ _ _ SC) as CBK. pose proof (IS6.is6_length _ _ _ _ SC) as CLN. pose proof (ZiMarkU.is6_was _ _ _ _ SC) as CWS.
    unfold Segs6u.s6u_segs in CBK, CLN, CWS. cbn [is_back is_length is_was iset_head] in CBK, CLN, CWS.
    assert (BKC : rw_cells psegsUS m (S + 7164) [C4 (Z_to_bv 64 (is_back st'))]) by (eapply ZiUpdU.cell_rw_C4; [exact CBK| exact WRS| lia| lia]).
    assert (LNC : rw_cells psegsUS m (S + 108) [C4 (Z_to_bv 64 (is_length st'))]) by (eapply ZiUpdU.cell_rw_C4; [exact CLN| exact WRS| lia| lia]).
    assert (WSC : rw_cells psegsUS m (S + 7168) [C4 (Z_to_bv 64 (is_was st'))]) by (eapply ZiUpdU.cell_rw_C4; [exact CWS| exact WRS| lia| lia]).
    unfold ZiRepU.isk_ranges in RG.
    assert (RBK : -2^31 <= is_back st' < 2^31) by (decompose [and] RG; lia).
    assert (RLN : 0 <= is_length st' < 2^32) by (decompose [and] RG; lia).
    assert (RWS : 0 <= is_was st' < 2^32) by (decompose [and] RG; lia).
    clear RG.
    apply ZiEndWalkUProof.zs4_cells_split in ZS4. destruct ZS4 as (ZST & ZZA & ZZF & ZOP).
    apply ZiEndWalkUProof.strm_mode_split in SM. destruct SM as (ISTRM & IMODE).
    pose proof (@ATOP_lo rc) as AL. unfold HEAD, SYNC in MR.
     
    zstep. zstep. zstep. bf B0. zstep. zstep. first [br_f_by B1 ltac:(apply B1; apply land7_mod8; lia); try clear B1 | idtac].
     
    zstep. zstep. bf B2. zstep. zstep. bf B3.
    zstep. zstep. bf B4. zstep. zstep. first [br_f_by B5 ltac:(apply B5; apply land7_mod8; lia); try clear B5 | idtac].
     
    zstep. zstep. bt B6.
     
    zstep. rewrite (Stdio_pure.sx32_small (is_mode ist)) by lia.
    zstep. zstep. zstep. zstep. zstep.
    rewrite (ZiEndWalkUProof.swrap_mode_e (is_mode ist)) by lia. rewrite (ZiEndWalkUProof.mode_ltu_e (is_mode ist)) by lia. bf B7.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    assert (CK : Inflate.inflateStateCheck ist = false).
    { unfold Inflate.inflateStateCheck. apply orb_false_iff. unfold HEAD, SYNC. split; apply Z.ltb_ge; lia. }
    destruct SQ as (_ & _ & LL & _ & LW & _).
    assert (RB : -2^31 <= is_back ist < 2^31) by (rewrite <- EBK; exact RBK).
    destruct (Z.eq_dec (is_mode ist) 16204) as [EM|EM].
    -  
      br_t_by B8 ltac:(lia).
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply evt_done.
      assert (ELN : is_length st' = is_length ist) by (apply LL; left; unfold InflateIeq.live_length; rewrite EM; reflexivity).
      assert (EWS : is_was st' = is_was ist) by (apply LW; unfold InflateIeq.live_was; rewrite EM; reflexivity).
      assert (EV : InflateApi2.inflateMark_m ist = is_back ist * 65536 + (is_was ist - is_length ist) mod 2^32).
      { unfold InflateApi2.inflateMark_m. rewrite CK, EM. reflexivity. }
      match goal with |- context [Z_to_bv 64 (bv_unsigned (sx32 (Z_to_bv 64 (is_back st'))) ≪ 16 + ?R)] =>
        replace (Z_to_bv 64 (bv_unsigned (sx32 (Z_to_bv 64 (is_back st'))) ≪ 16 + R)) with (Z_to_bv 64 (InflateApi2.inflateMark_m ist))
      end.
      2:{ rewrite EV. rewrite (Stdio_pure.sx32_small (is_back st')) by lia. rewrite ZiMarkU.mark_bv, EBK, ZiApiU.zext_swrap32.
          f_equal. f_equal.
          rewrite (Zminus_mod (bv_unsigned (sx32 (Z_to_bv 64 (is_was st'))))), !ZiMarkU.sx32_mod32, <- Zminus_mod, ELN, EWS.
          reflexivity. }
      split; [rewrite EV; pose proof (Z.mod_pos_bound (is_was ist - is_length ist) (2^32) ltac:(lia)); lia|].
      eapply pure_post_sameU_e; eassumption.
    - br_f_by B8 ltac:(lia).
       
      zstep. zstep.
      destruct (Z.eq_dec (is_mode ist) 16195) as [EC|EC].
      +  
        br_f_by B9 ltac:(lia).
        zstep. zstep. zstep. zstep. zstep. apply evt_done.
        assert (ELN : is_length st' = is_length ist) by (apply LL; left; unfold InflateIeq.live_length; rewrite EC; reflexivity).
        assert (EV : InflateApi2.inflateMark_m ist = is_back ist * 65536 + is_length ist).
        { unfold InflateApi2.inflateMark_m. rewrite CK, EC. reflexivity. }
        assert (RL : 0 <= is_length ist < 2^32) by (rewrite <- ELN; exact RLN).
        match goal with |- context [Z_to_bv 64 (bv_unsigned (sx32 (Z_to_bv 64 (is_back st'))) ≪ 16 + ?R)] =>
          replace (Z_to_bv 64 (bv_unsigned (sx32 (Z_to_bv 64 (is_back st'))) ≪ 16 + R)) with (Z_to_bv 64 (InflateApi2.inflateMark_m ist))
        end.
        2:{ rewrite EV. rewrite (Stdio_pure.sx32_small (is_back st')) by lia. rewrite ZiMarkU.mark_bv, EBK.
            f_equal. f_equal. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
            rewrite (ZiMarkU.sx32_mod32 (is_length st')), ELN, Z.mod_small by exact RL. reflexivity. }
        split; [rewrite EV; lia|].
        eapply pure_post_sameU_e; eassumption.
      +  
        br_t_by B9 ltac:(lia).
        zstep. zstep. zstep. zstep. apply evt_done.
        assert (EV : InflateApi2.inflateMark_m ist = is_back ist * 65536 + 0).
        { unfold InflateApi2.inflateMark_m. rewrite CK. unfold COPY, MATCH.
          rewrite (proj2 (Z.eqb_neq _ _) EC), (proj2 (Z.eqb_neq _ _) EM). reflexivity. }
        replace (Z_to_bv 64 (bv_unsigned (sx32 (Z_to_bv 64 (is_back st'))) ≪ 16)) with (Z_to_bv 64 (InflateApi2.inflateMark_m ist)).
        2:{ rewrite EV. rewrite (Stdio_pure.sx32_small (is_back st')) by lia.
            rewrite <- (Z.add_0_r (bv_unsigned (Z_to_bv 64 (is_back st')) ≪ 16)), ZiMarkU.mark_bv, EBK. reflexivity. }
        split; [rewrite EV; lia|].
        eapply pure_post_sameU_e; eassumption.
  Qed.
End MarkUE.
