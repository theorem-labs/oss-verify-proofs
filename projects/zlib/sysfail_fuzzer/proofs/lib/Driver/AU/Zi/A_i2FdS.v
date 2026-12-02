(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_updwinFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_iendFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_iinitFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_rkKitAS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_iinitStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_irStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_ir2StmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_i2StmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_i2FkS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_i2FcS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.
Local Ltac disj := cbn [disjoint_from cells_size csize Nat.add length]; rewrite ?repeat_length; repeat split; try exact I; lia.
Local Ltac trc H MUc WMc :=
  lazymatch type of H with rw_cells ?sg ?m0 ?A ?cs =>
    lazymatch type of MUc with munch _ _ ?m1 =>
      let H' := fresh in
      assert (H' : rw_cells sg m1 A cs) by (eapply rw_cells_transport; [exact H| exact MUc| exact WMc| disj]);
      clear H; rename H' into H
    end
  end.

Section Walk.
Context {rc : runConstT}.

Lemma ai2A_zaS_ok : ai2A_zaS.
Proof.
  unfold ai2A_zaS.
  intros MSR RNG F fc sp lo pv S w Q m st zah zfh opq body x1 x8 x9 x18 x19 x20 x21 x22 x23 x24
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y25 y26 y27 y28 y29 y30 y31
    GEO FP SPL8 ST MI RT SZ0 FR ZS SZP ZA ZF ZFE ZO WR SB BL SZS AWIN K.
  pose proof GEO as GEO0. pose proof FP as FP0. pose proof SPL8 as SPL80.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  destruct SPL8 as (S0 & S8 & SM & SI & SST & SPV & RS & RSS & RWIN).
  unfold A_I2_RA_ZA, II_STATE_SIZE in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in *.
  change (Z.to_nat 7176) with 7176%nat in SB, BL.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).

  pose proof (A_dkitF.win_nshzG (sp - 80) ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(lia)) as (NW & EW).
  assert (NS : Z.of_nat (nshz S 7176) = 897) by (rewrite (nshz_al8 S 7176 S0 S8 eq_refl eq_refl); reflexivity).
  assert (NP : Z.of_nat (nshz pv 112) = 14) by (rewrite (nshz_al8 pv 112 PV0 PV8 eq_refl eq_refl); reflexivity).
  assert (NL : Z.of_nat (nshz (sp - 80 - 4240) 144) = 18)
    by (rewrite (nshz_al (sp - 80 - 4240) 144) by (Z.div_mod_to_equations; lia); reflexivity).
  assert (SHS : 2147450880 <= shadow_of S /\ shadow_of S + 897 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SHP : 2147450880 <= shadow_of pv /\ shadow_of pv + 14 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SHW : 2147450880 <= shadow_of (sp - 80 - 4096) /\ shadow_of (sp - 80 - 4096) + 512 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SHL : 2147450880 <= shadow_of (sp - 80 - 4240) /\ shadow_of (sp - 80 - 4240) + 18 = shadow_of (sp - 80 - 4096))
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (WS : shadow_of S + 897 <= shadow_of (sp - 80 - 4096) \/ shadow_of (sp - 80 - 4096) + 512 <= shadow_of S).
  { pose proof (A_dkitF.sh_apart_rng S 7176 (sp - 80 - 4096) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(reflexivity) ltac:(clear - SST LO; lia)) as D.
    rewrite NS in D. exact D. }
  assert (WP : shadow_of pv + 14 <= shadow_of (sp - 80 - 4096) \/ shadow_of (sp - 80 - 4096) + 512 <= shadow_of pv).
  { pose proof (A_dkitF.sh_apart_rng pv 112 (sp - 80 - 4096) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(reflexivity) ltac:(clear - PVA LO; lia)) as D.
    rewrite NP in D. exact D. }
  unfold ai2A_frame, aii_strm in FR, ZS.

  zstep. brF_f K0. clear K0.
  zstep. zstep. zstep. zstep.

  assert (SH : 0 < 7176 -> shz psegsAUS m S 7176 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m S 7176)
    by (intros _; split; [exact (shz0_shz psegsAUS m S 7176 ltac:(lia) ltac:(lia) SZS) | exact AWIN]).
  assert (SZW : stk_shz0 psegsAUS m (sp - 80) 4096)
    by (unfold stk_shz0 in *; apply (shz0_sub psegsAUS m (sp - 80 - (144 + 4096)) (144 + 4096));
        [lia | lia | lia | lia | lia | exact SZ0]).
  pose proof (proj2 (stk_split psegsAUS m lo (sp - 80 - 4096) (sp - 80) ST ltac:(lia))) as STW.
  assert (MAPW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (sp - 80 - 4096) 4096)
    by (eapply A_dkitF.stk_mappedA; [exact STW| lia| lia| lia]).
  assert (RSTKW : rng RNG (sp - 80 - 4096) 4096) by (eapply rng_sub; [exact RSTK| lia| lia]).
  eapply (A_dkitF.amsR MSR RNG Q _ F fc) with (spc := sp - 80) (D := S) (c := 0) (n := 7176) (junk := body);
    [ f_equal; lia | lia | lia | lia | lia | lia | exact SB | exact SH | exact RT | exact MI
    | unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; lia | lia | exact SZW | exact MAPW
    | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; clear - SST LO; lia
    | exact RIMG | exact RSTKW | exact RS | intros _; exact RWIN | ].
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m1 DC MU1 WM1 SZ1 MI1.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU1, SZ1. rewrite NW in MU1.
  rewrite ret_pc_even by lia.
  replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.ms_bb 0) with (Z_to_bv 8 0) in DC by (apply bv_eq; reflexivity).
  change (Z.to_nat 7176) with 7176%nat in DC.
  trc FR MU1 WM1. trc ZS MU1 WM1.
  assert (SZP1 : shz0 psegsAUS m1 pv 112) by (eapply A_dkitF.shz0_transport; [exact SZP| exact MU1| rewrite NP; disj]).
  assert (SZS1 : shz0 psegsAUS m1 S 7176) by (eapply A_dkitF.shz0_transport; [exact SZS| exact MU1| rewrite NS; disj]).
  assert (ST1 : stk psegsAUS m1 lo (sp - 80)) by (eapply A_dkitF.stk_wmonoA; [exact ST| lia| exact WM1]).
  pose proof (i2_zpiecesB m1 S DC) as SBZ.

  assert (TOT : forall m2 : (word -> option byte), munch [(pv + 56, pv + 64); (S, S + 7176)] m1 m2 -> wmono psegsAUS m1 m2 ->
    munch [(sp - 80 - 4096, sp); (shadow_of (sp - 80 - 4096), shadow_of (sp - 80)); (pv + 56, pv + 64);
           (S, S + 7176)] m m2
    /\ wmono psegsAUS m m2 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m2
    /\ stk_shz0 psegsAUS m2 (sp - 80) (144 + 4096)).
  { intros m2 MU2 WM2.
    assert (MU : munch [(sp - 80 - 4096, sp); (shadow_of (sp - 80 - 4096), shadow_of (sp - 80)); (pv + 56, pv + 64);
                        (S, S + 7176)] m m2).
    { rewrite EW. eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
        unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia. }
    pose proof (wmono_trans psegsAUS _ _ _ WM1 WM2) as WM.
    split; [exact MU|]. split; [exact WM|]. split.
    - eapply A_dkitF.rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; rewrite EW; repeat constructor; cbn [fst]; lia.
    - unfold stk_shz0 in *.
      assert (LOW : shz0 psegsAUS m2 (sp - 80 - 4240) 144).
      { eapply A_dkitF.shz0_transport; [| exact MU|].
        - apply (shz0_sub psegsAUS m (sp - 80 - (144 + 4096)) (144 + 4096)); [lia | lia | lia | lia | lia | exact SZ0].
        - rewrite NL, EW. disj. }
      assert (UP : shz0 psegsAUS m2 (sp - 80 - 4096) 4096)
        by (eapply A_dkitF.shz0_transport; [exact SZ1| exact MU2| rewrite NW; disj]).
      replace (sp - 80 - (144 + 4096)) with (sp - 80 - 4240) by lia.
      apply shz0_app; [lia | lia | lia | clear - SP16; Z.div_mod_to_equations; lia
                      | clear - SP16; Z.div_mod_to_equations; lia | lia | exact LOW |].
      replace (sp - 80 - 4240 + 144) with (sp - 80 - 4096) by lia. exact UP. }
  eapply (ai2_sB RNG F fc sp lo pv S w Q m1 st zah zfh opq);
    [ exact GEO0 | exact FP0 | exact SPL80 | exact ST1 | exact MI1 | exact FR | exact ZS | exact SZP1
    | exact SBZ | exact SZS1 | ].
  intros m2 MU2 WM2 MI2 ST2 FR2 ZS2 SZP2 SB2 SZS2.
  destruct (TOT m2 MU2 WM2) as (MU & WM & RT2 & SZ2).
  eapply K; [exact MU | exact WM | exact MI2 | exact RT2 | exact ST2 | exact SZ2 | exact FR2 | exact ZS2
            | exact SZP2 | exact SB2 | exact SZS2].
Qed.
End Walk.
