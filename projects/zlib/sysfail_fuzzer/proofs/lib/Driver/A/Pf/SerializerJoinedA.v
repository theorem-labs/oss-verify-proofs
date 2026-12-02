(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA SerializerLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerSiteA SerializerRegionA SerializerStorageA SerializerFrameBranchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_vnvA A_serKeptA ArmFrameEntSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module G := SerializerRegionA.
Definition frame_size fk := if fk =? 0 then 192 else 256.
Record joined {rc:runConstT} (F:actxA) (R:footprint) (st:AsanCtrl.astate) (LB:list ABase.ablock)
 (m0:mem) (sav:list cell) (fk loc sp:Z) (live:list ABase.ablock) (m:mem) := {
 placed : G.placement F LB fk loc sp live;
 heap : AMalloc_iface.AHEAP AI (ac_L F) R st live m;
 kept : A_serKeptA.ser_keepA LB (G.base F) m0 m;
 grew : wmono psegsAS m0 m;
 memory : mem_inv psegsAS m;
 stack : stk psegsAS m (ac_lo F) (ac_sp F);
 stack_zero : stk_shz0 psegsAS m (ac_sp F) ARM_STACK_A;
 record_space : stk psegsAS m loc (loc+frame_size fk);
 record_zero : shz0 psegsAS m loc (frame_size fk);
 record_writable : shw psegsAS m loc (frame_size fk);
 tail : fk<>0 -> rw_cells psegsAS m (loc+248) [C8 (wz (AFake_iface.fflag (ac_L F) 2 loc))];
 saved : rw_cells psegsAS m (ac_sp F + -104) sav
}.
Section Enter.
Context {rc:runConstT}.
Lemma enter F K SPE R d st c LA LBL errv (m0:mem) (kind:Z)
  (ra gp t0 t1 t2 s0 s1 pv n output a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
  (FR:bvmap 5 word)(fc:bv 32) :
 spctx_okSA F K SPE -> fpA F R -> MemInvAo LR HP AI F R d st m0 c LA LBL errv ->
 evtF psegsAS R (fun ms => exists fk loc sp live m
    (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31:word),
  ms=MS (mkR y1 (wz sp) gp (wz RATP_A) y5 y6 y7 (wz (ac_sp F)) (wz (ac_sp F-160))
    y10 y11 y12 y13 y14 y15 y16 y17 (wz fk) output pv n (wz kind) (wz SHB) s8 s9 s10 (wz loc) y28 y29 y30 y31)
    FR (wz A_SER_JOIN) fc None m (seg_rom psegsAS) /\
  joined F R (psa_m st) (LBa F LA LBL) m0 (ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) fk loc sp live m)
 (MS (mkR ra (wz (ac_sp F)) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz kind) pv n output a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    FR (wz A_SER) fc None m0 (seg_rom psegsAS)).
Proof.
  intros CTX FP MO. pose proof (proj1 CTX) as (M32 & LO & ROOM & AB & HI & _ & _ & _ & FKR & FKA & _).
  pose proof (@ATOP_lo rc) as TL. pose proof (@ATOP_hi rc) as TH.
  pose proof (ASpKitFSA.al_top_speSA F K SPE CTX) as TOP.
  pose proof (ASpKitFSA.spctx_s1SA F K SPE CTX) as (SPC & _).
  pose proof MO as (_ & _ & _ & _ & _ & H0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST0 & _ & _ & _ & SW0 & _).
  pose proof (ArmFrameEntSA.lb_ablk_LBa AI _ _ _ F LA LBL m0 H0 FKA) as BK.
  pose proof FP as (RS & _). set (LB:=LBa F LA LBL) in *.
  set (SP:=ac_sp F - 160).
  assert (SP32:SP mod 32=0) by (unfold SP;Z.div_mod_to_equations;lia).
  assert (ROOM0:ac_lo F+8192<=SP-192) by (unfold SP,ARM_STACK_A in *;lia).
  assert (RR:rng R (SP-4096) 4096) by (eapply rng_sub;[exact RS|lia|unfold SP;destruct SPC;lia]).
  lazymatch goal with |- evtF _ _ ?Q _ => eapply evtF_cut with (P:=fun ms=>evtF psegsAS R Q ms) end.
  { eapply (SerializerSiteA.allocate _ m0 F K SPE R d st c LA LBL errv);[exact CTX|exact FP|exact MO|].
    intros m fk j y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 KP WM MI ST B U GOT SZ OUT FR0 GAP SAV.
    fold LB in KP,OUT |- *. fold SP in ST |- *.
    assert (ST1:stk psegsAS m (ac_lo F) (ac_sp F)) by (eapply A_vnvA.vnv_stk_wmono;[exact ST0|exact WM|lia]).
    destruct OUT as [(-> & HA)|(P & MD & AF & FI & FE & HA & Z & W & h0 & h1 & h2 & junk & REC)].
    - eapply SerializerFrameBranchA.ser_join_realA with (lo:=ac_lo F);try eassumption;try (unfold SP;lia).
      intros mb z10 MU WMb MIb STb PR.
      do 3 eexists. exists LB,mb. do 16 eexists. split;[reflexivity|].
      assert (PL:G.placement F LB 0 (SP-192) (SP-192) LB) by (left;repeat split;reflexivity).
      assert (WINDOW:Forall (fun i:Z*Z => G.small F (SP-192) (fst i)(snd i)) [(SP-4096,SP-4088)]) by
        (constructor;[left; unfold SP;cbn;lia|constructor]).
      pose proof (wmono_trans _ _ _ _ WM WMb) as W0.
      assert (ST2:stk psegsAS mb (ac_lo F) (ac_sp F)) by (eapply A_vnvA.vnv_stk_wmono;[exact ST0|exact W0|lia]).
      assert (SZ2:stk_shz0 psegsAS mb (ac_sp F) ARM_STACK_A).
      { eapply ASpPresSA.shz0_munchA;[exact SZ|exact MU|].
        cbn [disjoint_from]. rewrite ShzArithA.nshz_val by (unfold ARM_STACK_A in *;lia).
        rewrite ShzArithA.shadow_of_div. unfold SP,SHB,ARM_STACK_A in *;Z.div_mod_to_equations;lia. }
      assert (SW2:stk_shw psegsAS mb (ac_sp F) ARM_STACK_A)
        by (unfold stk_shw,shw in *;eapply wr_at_transport;[exact SW0|exact W0]).
      constructor;[exact PL| | |exact W0|exact MIb|exact ST2|exact SZ2| | | |congruence|].
      + eapply G.frame; eassumption.
      + eapply G.kept_step; eassumption.
      + change (stk psegsAS mb (SP-192) (SP-192+192)). replace (SP-192+192) with SP by lia.
        exact (proj2 (stk_split psegsAS mb (ac_lo F) (SP-192) SP STb ltac:(lia))).
      + change (shz0 psegsAS mb (SP-192) 192). unfold stk_shz0 in SZ2.
        eapply ShadowKitA.shz0_sub;[| | | | |exact SZ2];unfold SP,ARM_STACK_A in *;lia.
      + change (shw psegsAS mb (SP-192) 192). unfold stk_shw in SW2.
        eapply ShadowKitA.shw_sub;[| | | | |exact SW2];unfold SP,ARM_STACK_A in *;lia.
      + eapply ASpPresSA.rw_cells_munchD;[exact SAV|exact MU|].
        change (disjoint_from [(SP-4096,SP-4088)] (ac_sp F+ -104) 104). unfold SP;cbn;lia.
    - assert (SCH:frame_size fk=256) by (unfold frame_size;destruct (Z.eqb_spec fk 0);lia).
      change (ABase.ablk fk (fk+256)) in AF. pose proof (ABase.ablk_lin _ _ AF) as (_ & _ & FT & _).
      eapply SerializerFrameBranchA.ser_join_fakeA;[lia|].
      do 3 eexists. exists (G.block fk::LB),m. do 16 eexists. split;[reflexivity|].
      constructor;[right;repeat (split;[assumption || reflexivity|]);reflexivity|exact HA|exact KP|exact WM|exact MI|exact ST1|exact SZ| |rewrite SCH;exact Z|rewrite SCH;exact W| |exact SAV].
      + rewrite SCH. exact (stk_of_rw_cells _ _ _ _ REC).
      + intros _. change (rw_cells psegsAS m fk ([C8 h0;C8 h1;C8 h2; CB 224 junk]++[C8(wz(AFake_iface.fflag (ac_L F) 2 fk))])) in REC.
        exact (proj2 (proj1 (Startup_kit.rw_cells_app _ _ _ _ _) REC)).
  }
  intros ms X; exact X.
Qed.
End Enter.
