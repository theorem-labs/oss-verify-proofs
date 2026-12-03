(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst SysStep Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCloseS GzCallConcP GzRepsC GzWriteS GzZrC0 GzZrC0b GzZrC5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzcwSeqP_d1 GzcwSeq2P_d1 GzcwInvP_d2 GzcwTailStmtP_d4
  GzcwFieldsP_d1 GzCompAt5P GzcwHeadP_d2.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.

Local Ltac to_evtP :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.

Section GzCloseWWalk.
  Context {rc : runConstT}.
   
  Variables (Tg Dc Tc Dcb Tcb Dz Tz : Z).
  Hypothesis GZW_TAIL : GzcwTailStmtP_d4.gzw_tail_stmt Tg.
  Hypothesis HZERO : GzZrC0b.zzero_at5 Dz Tz.
  Hypothesis HCOMP : GzZrC0b.zcomp_at5 Dc Tc.
  Hypothesis HCOMPB : GzCompAt5P.zcomp_at5_bufs Dcb Tcb.
  Hypothesis ZRES : GzcwSeq2P_d1.zero_res_stmt.
  Hypothesis CRES : GzcwSeq2P_d1.comp_res_stmt.
  Hypothesis HTg : 0 <= Tg.
  Hypothesis HBz : 0 <= Dz /\ Dz + 32 <= GzCloseS.GZCLOSE_STACK_S /\ 0 <= Tz /\ Tz <= GzCloseM.GZCLOSE_TICKS_S.
  Hypothesis HBc : 0 <= Dc /\ Dc + 32 <= GzCloseS.GZCLOSE_STACK_S /\ 0 <= Dcb /\ Dcb + 32 <= GzCloseS.GZCLOSE_STACK_S
                   /\ 0 <= Tc /\ 0 <= Tcb /\ 7 + Tc <= GzCloseM.GZCLOSE_TICKS_S /\ 8 + Tcb <= GzCloseM.GZCLOSE_TICKS_S.
  Hypothesis HBg : 7 + 8 + Tg <= GzCloseM.GZCLOSE_TICKS_S.

  Theorem gzclose_w_walk_d4 :
    @GzCloseS.gzclose_w_spec_s_stmt rc PS GzCallConcP.gzc_SYS_B AddrPS.f_gzclose_w GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC.
  Proof.
    unfold GzCloseS.gzclose_w_spec_s_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g lo B Ha0 Hp MW PRE.
    assert (PR : 0 <= p < 2 ^ 64).
    { rewrite <- Ha0. pose proof (bv_unsigned_in_range _ a0) as R0. unfold bv_modulus in R0. cbn in R0. lia. }
    assert (A0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    subst a0.
    pose proof PRE as PRE'. unfold GzCloseS.gzclose_pre in PRE'. destruct PRE' as (CP & (HR & HRI & HWI) & HIN).
    destruct (GzcwFieldsP_d1.gzrep_fieldsW _ _ _ _ _ _ HR)
      as (pa & ma & ia & oa & CMD & CFD & CPA & CSZ & CIA & COA & CDR & CSK & C120 & C128 & REST & BSELF & RG & AP & BF).
    rewrite MW in CMD. unfold GZ_WRITE in CMD.
    pose proof CP as CP'. destruct CP' as ((HRH & _ & _ & _ & _ & (_ & ST & LOD & MI & _) & _ & _ & HATOP & _) & XP).
    pose proof XP as (_ & _ & RAE & _ & _ & _ & _ & _ & AN0 & ATK & _).
    assert (SB : p + 248 <= ATOP).
    { pose proof BSELF as (k0 & Lk0 & Ak0 & Sk0).
      pose proof HIN as (_ & HINB & _). destruct (HINB (gz_self g) (or_introl eq_refl)) as (k1 & Lk1 & Ik1).
      unfold GzCloseS.gzc_L in Lk0, Lk1. rewrite Lk0 in Lk1. injection Lk1 as <-.
      pose proof (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k0 HRH (in_or_app _ _ _ (or_intror Ik1))) as (_ & _ & BL).
      lia. }
    assert (HW0 : GzZrC0.ZWH m d LBL p g).
    { destruct (HWI MW) as (HH & WI). unfold GzZrC0.ZWH, GzWriteS.gz_whandle.
      exact (conj MW (conj HR (conj HH (conj WI HIN)))). }
    to_evtP.
     
    assert (DST : 32 <= GzCloseS.GZCLOSE_STACK_S) by (unfold GzCloseS.GZCLOSE_STACK_S; lia).
    assert (C32 : lo <= bv_unsigned sp - Z.of_nat 32) by (change (Z.of_nat 32) with 32; lia).
    destruct (stk_carve psegsS m lo (bv_unsigned sp) 32 ST C32) as [ST32 (junk & FRJ)].
    change (Z.of_nat 32) with 32 in ST32, FRJ.
    replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in ST32, FRJ by lia.
    pose proof (rw_cells_split_CB psegsS m (bv_unsigned sp + -32) [] 32 junk [] [8; 8; 8; 8]%nat FRJ ltac:(reflexivity)) as FR.
    cbn [mk_CB_cells app] in FR. clear FRJ.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MUN.
    pose proof (wmono_refl psegsS m) as WM.
    zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. br_f Br.
     
    zstep. rewrite (sx32_small 31153 ltac:(lia)). zstep. zstep. zstep. br_f Bm.
     
    zstep. zstep.
    assert (SKP : 0 <= gz_skip g).
    { pose proof HW0 as (_ & _ & _ & Hwh & _). pose proof (proj1 (proj1 Hwh)) as Hwok.
      destruct Hwok as (_ & _ & _ & _ & Hsk & _). exact Hsk. }
    pose proof RG as RG'. unfold gz_ranges, gz_u32, gz_s32, gz_s64 in RG'.
    destruct RG' as (_ & _ & _ & (FD0 & FD1) & (SZ0 & SZ1) & _ & (DR0 & DR1) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                     & (SK0' & SK1') & (ER0 & ER1) & _).
     
    pose proof (GzcwInvP_d2.zpre_push32 GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S (GzCloseS.GZCLOSE_STACK_S - 32) 0
                  m m0 st d LB LBL ra ra sp tp fc lo B CP ltac:(lia) ltac:(lia) ltac:(unfold GzCloseM.GZCLOSE_TICKS_S; lia)
                  ltac:(unfold GzCloseM.GZCLOSE_TICKS_S in ATK; lia) RAE MUN WM MI
                  ltac:(replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) by lia; exact ST32)) as PRE1.
    destruct (GzcwInvP_d2.invw_init GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S m st d LB LBL ra sp tp fc lo B p g
                s0 s1 (firstn 8 junk) m0 CP DST ra PRE1 ltac:(unfold GzCloseM.GZCLOSE_TICKS_S; lia) MUN WM HW0 MI ST32 FR)
      as (INV0 & HW0').
    destruct (Z.eqb_spec (gz_skip g) 0) as [SK0|SKN].
    -  
      rewrite SK0.
      match goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:Bsk end;
        [| exfalso; unfold bv_eqb in Bsk; apply Z.eqb_neq in Bsk; apply Bsk; reflexivity].
      eapply evt_mono.
      { exact (GzcwHeadP_d2.cw_at44 Tg GZW_TAIL m st d LB LBL ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                 s11 (firstn 8 junk) m0 Hp HTg CP MUN WM Dc Tc Dcb Tcb HCOMP HCOMPB CRES HBc HBg PR g m0 st d LBL fc
                 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV0 HW0' ltac:(destruct (gz_size g =? 0); lia) eq_refl
                 (fun b H => or_introl H)). }
      intros ms' H. unfold GzCloseS.gzclose_w_z.
      refine (GzZrC5.zliftS_run_eq _ (fun hk => GzcwSeqP_d1.cw_k1 0 g hk) d st _ ms' _ H).
      cbv beta. rewrite (GzcwSeqP_d1.cw_eq_skip0 _ g SK0). reflexivity.
    -  
      match goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:Bsk end.
      { exfalso. unfold bv_eqb in Bsk. apply Z.eqb_eq in Bsk. rewrite !unsigned_lit in Bsk by lia. lia. }
      zstep. zstep.
      apply evt_done.
      unfold GzCloseS.gzclose_w_z.
      exact (GzcwHeadP_d2.cw_zero_call Tg GZW_TAIL m st d LB LBL ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
               s11 (firstn 8 junk) m0 Hp HTg CP MUN WM Dc Tc Dcb Tcb HCOMP HCOMPB CRES HBc HBg PR Dz Tz HZERO ZRES HBz
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV0 HW0' ltac:(lia)).
  Qed.
End GzCloseWWalk.
