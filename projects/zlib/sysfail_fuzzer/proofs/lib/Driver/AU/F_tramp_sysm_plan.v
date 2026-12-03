(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a RtCellsA Callee6a CalleeIF6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA A_zallocA A_hclearA A_u32 A_aefXF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import WriteKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import F_tramp_sysm_plan_k.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import F_tramp_sysm_plan_c0z.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import F_tramp_sysm_plan_c0c.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import F_tramp_sysm_plan_c1z.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import F_tramp_sysm_plan_c1c.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import F_tramp_sysm_plan_c2z.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import F_tramp_sysm_plan_c2c.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import F_tramp_sysm_plan_c3z.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import F_tramp_sysm_plan_c3c.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import F_tramp_sysm_plan_c4z.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import F_tramp_sysm_plan_c4c.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import F_tramp_sysm_plan_c5z.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import F_tramp_sysm_plan_c5c.

Theorem tramp_sysm_planSAU_spec : forall (rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT), TrampSysStmt2SAU.tramp_sysm_planSAU_stmt.
Proof.
  intros rc. unfold TrampSysStmt2SAU.tramp_sysm_planSAU_stmt. intros until ents.
  intros PRE -> HK -> HN EN ICP BAS RIMG RSTK.
  pose proof PRE as PRE0.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  pose proof SC as SC0.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s 0 WF H0)) in SC.
  destruct SC as (_ & _ & CL & CP & _ & _ & _ & _ & CT & _ & _ & _).
  destruct WF as (_ & _ & _ & _ & _ & LL & LP & _ & _ & FL & FP & _ & _).
  unfold entry_ms.
  lstep. lstep. if_cases K; zify_cond K.
  -  
    assert (KC : kind = 0 \/ kind = 1 \/ kind = 2 \/ kind = 3 \/ kind = 4 \/ kind = 5) by lia.
    destruct (plan_n2 a1 n =? 0) eqn:HZ;
    destruct KC as [EK | [EK | [EK | [EK | [EK | EK]]]]];
      [ first [eapply (@plan_lt6_0z rc kind EK) | eapply (plan_lt6_0z kind EK)]
      | first [eapply (@plan_lt6_1z rc kind EK) | eapply (plan_lt6_1z kind EK)]
      | first [eapply (@plan_lt6_2z rc kind EK) | eapply (plan_lt6_2z kind EK)]
      | first [eapply (@plan_lt6_3z rc kind EK) | eapply (plan_lt6_3z kind EK)]
      | first [eapply (@plan_lt6_4z rc kind EK) | eapply (plan_lt6_4z kind EK)]
      | first [eapply (@plan_lt6_5z rc kind EK) | eapply (plan_lt6_5z kind EK)]
      | first [eapply (@plan_lt6_0c rc kind EK) | eapply (plan_lt6_0c kind EK)]
      | first [eapply (@plan_lt6_1c rc kind EK) | eapply (plan_lt6_1c kind EK)]
      | first [eapply (@plan_lt6_2c rc kind EK) | eapply (plan_lt6_2c kind EK)]
      | first [eapply (@plan_lt6_3c rc kind EK) | eapply (plan_lt6_3c kind EK)]
      | first [eapply (@plan_lt6_4c rc kind EK) | eapply (plan_lt6_4c kind EK)]
      | first [eapply (@plan_lt6_5c rc kind EK) | eapply (plan_lt6_5c kind EK)] ];
      eassumption.
  -  
    remember (s_len s) as ll eqn:ELL. remember (s_pos s) as pl eqn:EPL.
    destruct ll as [|l0 [|l1 [|l2 [|l3 [|l4 [|l5 [|l6 lr]]]]]]]; cbn [length] in LL; try discriminate.
    destruct pl as [|p0 [|p1 [|p2 [|p3 [|p4 [|p5 [|p6 pr]]]]]]]; cbn [length] in LP; try discriminate.
    cbn [map] in CL, CP.
    pose proof (proj2 (rw_cells_app psegsAUS m _ _ _) (conj CL CP)) as CLP.
    clear CL CP.
    assert (CB48 : rw_cells psegsAUS m (addr! (AddrAUS.d_fabsent + 16)) [CB 48 (cells_bytes
                  [C4 (Z_to_bv 64 l0); C4 (Z_to_bv 64 l1); C4 (Z_to_bv 64 l2); C4 (Z_to_bv 64 l3); C4 (Z_to_bv 64 l4);
                   C4 (Z_to_bv 64 l5); C4 (Z_to_bv 64 p0); C4 (Z_to_bv 64 p1); C4 (Z_to_bv 64 p2); C4 (Z_to_bv 64 p3);
                   C4 (Z_to_bv 64 p4); C4 (Z_to_bv 64 p5)])]).
    { refine (rw_cells_same_bytes psegsAUS m _ _ _ _ _ _ CLP).
      - split; [| exact I]. cbn [cell_wf]. rewrite cells_bytes_length by (cbn; tauto). reflexivity.
      - exact (app_nil_r _).
      - reflexivity. }
    clear CLP.
    unfold SYS_END, PLAN_TAB in SEP.
    pose proof (munch_refl [(bv_unsigned sp - PLAN_DEPTH_A, bv_unsigned sp);
                            (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                            stk_shadow_ivlA sp PLAN_DEPTH_A]%Z m) as MU.
    unfold stk_shadow_ivlA, PLAN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
    pose proof (munch_refl [(addr! (AddrAUS.d_fabsent + 16), addr! (AddrAUS.d_fabsent + 64))]%Z m) as MU3.
    pose proof (wmono_refl psegsAUS m) as WM.
    pose proof (conj CT I) as CTK. clear CT.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
     
    match goal with |- context [MS _ _ _ _ _ ?mm _] =>
      assert (CZ : rw_cells psegsAUS mm (addr! (AddrAUS.d_fabsent + 16))
                     (map (fun v => C4 (Z_to_bv 64 v)) zeros6 ++ map (fun v => C4 (Z_to_bv 64 v)) zeros6))
        by (refine (rw_cells_same_bytes psegsAUS _ _ _ _ _ _ _ CB48); [cbn; tauto | reflexivity | reflexivity])
    end.
    apply rw_cells_app in CZ as [CZL CZP].
    apply evtF_done. eexists. unfold sys_postA.
    do 15 eexists. split; [reflexivity |].
    split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
     
    split; [ destruct ICP as (_ & HML & S47 & _ & SZK & _);
             unfold PLAN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HML, SZK |- *;
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
             refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS _ m _ _ _ _ _ _ _ SZK MU3);
             [ lia | lia | lia
             | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
               repeat split; try exact I; clear - Hx; lia ] |].
    replace (sysm_plan s kind (map bv_unsigned ents) n (bv_unsigned a1 =? 0)) with (with_plan s (s_tab s) zeros6 zeros6)
      by (unfold sysm_plan, NKINDS; replace (kind >=? 6) with true by (symmetry; apply Z.geb_le; lia); reflexivity).
    refine (sys_cells_plan psegsAUS AddrAUS.d_fabsent _ m _ s (s_tab s) zeros6 zeros6 _
              (magree_of_munch psegsAUS _ m _ MU3 WM) _ SC0 _ _ _).
    + pose proof (sys_cells_wf _ _ _ _ SC0) as WF2. destruct WF2 as (_ & _ & _ & LT & FT & _).
      apply sys_wf_plan; [exact (sys_cells_wf _ _ _ _ SC0) | exact LT | exact FT | reflexivity | reflexivity |
        repeat constructor; unfold PLAN_MAX; lia | repeat constructor; lia].
    + intros a Ha H1 H2. cbn [outside]. split; [clear - H2; lia | exact I].
    + refine (rw_cells_magree psegsAUS _ m _ _ _ (magree_of_munch psegsAUS _ m _ MU3 WM) (proj1 CTK) _).
      intros a Ha. change (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (s_tab s)))])) with 1536 in Ha.
      unfold PLAN_TAB in Ha. cbn [outside]. split; [clear - Ha; lia | exact I].
    + exact CZL.
    + refine (rwc_at _ _ _ _ _ _ CZP). reflexivity.
Qed.
