(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_i2Fd.v (mmap-port (               ),           ; ZI-12, unit-d's twelve): the both
   RE-WALK of DUA/Zi/A_i2Fd.v: ai2A_zaS_ok, the laid Both/DUA/Zi/A_i2Stmt.ai2A_zaS on the both inflateInit2_. Back
   from strm->zalloc with the state S (+ 0x13c, B l.112743): beqz a0 (S <> NULL) ; mv s3,a0 ; li a1,0 ; mv a2,s2 ;
   jal __asan_memset (+ 0x14c, B l.112747): the both code clears the WHOLE state, __asan_memset(S, 0, 7176), through
   mmap-port's contract D6A/CalleeR6a.asan_memset_run6aR in Both/DUA/Zd/A_dkitF.amsR's form (the ASan code cleared
   S + 8 .. S + 7176); then Both/DUA/Zi/A_i2Fc.ai2_sB to inflateReset2's entry. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dkitF.   (* amsR, shz0_transport, win_nshzG, .. (qualified) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_rkKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_irStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_ir2Stmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2Stmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2Fk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2Fc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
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
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
  change (Z.to_nat 7176) with 7176%nat in SB, BL.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  (* the shadow ranges, as atoms *)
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
  (* beqz a0 (S <> NULL) ; mv s3,a0 ; li a1,0 ; mv a2,s2 ; jal __asan_memset *)
  zstep. brF_f K0. clear K0.
  zstep. zstep. zstep. zstep.
  (* __asan_memset(S, 0, 7176): the call's facts *)
  assert (SH : 0 < 7176 -> shz psegs m S 7176 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m S 7176)
    by (intros _; split; [exact (shz0_shz psegs m S 7176 ltac:(lia) ltac:(lia) SZS) | exact AWIN]).
  assert (SZW : stk_shz0 psegs m (sp - 80) 4096)
    by (unfold stk_shz0 in *; apply (shz0_sub psegs m (sp - 80 - (144 + 4096)) (144 + 4096));
        [lia | lia | lia | lia | lia | exact SZ0]).
  pose proof (proj2 (stk_split psegs m lo (sp - 80 - 4096) (sp - 80) ST ltac:(lia))) as STW.
  assert (MAPW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (sp - 80 - 4096) 4096)
    by (eapply A_dkitF.stk_mappedA; [exact STW| lia| lia| lia]).
  assert (RSTKW : rng RNG (sp - 80 - 4096) 4096) by (eapply rng_sub; [exact RSTK| lia| lia]).
  eapply (A_dkitF.amsR MSR RNG Q _ F fc) with (spc := sp - 80) (D := S) (c := 0) (n := 7176) (junk := body);
    [ f_equal; lia | lia | lia | lia | lia | lia | exact SB | exact SH | exact RT | exact MI
    | unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia | lia | exact SZW | exact MAPW
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; clear - SST LO; lia
    | exact RIMG | exact RSTKW | exact RS | intros _; exact RWIN | ].
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m1 DC MU1 WM1 SZ1 MI1.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in MU1, SZ1. rewrite NW in MU1.
  rewrite ret_pc_even by lia.
  replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) with (Z_to_bv 8 0) in DC by (apply bv_eq; reflexivity).
  change (Z.to_nat 7176) with 7176%nat in DC.
  trc FR MU1 WM1. trc ZS MU1 WM1.
  assert (SZP1 : shz0 psegs m1 pv 112) by (eapply A_dkitF.shz0_transport; [exact SZP| exact MU1| rewrite NP; disj]).
  assert (SZS1 : shz0 psegs m1 S 7176) by (eapply A_dkitF.shz0_transport; [exact SZS| exact MU1| rewrite NS; disj]).
  assert (ST1 : stk psegs m1 lo (sp - 80)) by (eapply A_dkitF.stk_wmonoA; [exact ST| lia| exact WM1]).
  pose proof (i2_zpiecesB m1 S DC) as SBZ.
  (* what the continuation needs across the second step: the munch, the grown memory, the runtime cells, and the
     zero shadow of the stack below the frame (the memset's window, returned zero, and the 144 bytes below it,
     untouched) *)
  assert (TOT : forall m2 : (word -> option byte), munch [(pv + 56, pv + 64); (S, S + 7176)] m1 m2 -> wmono psegs m1 m2 ->
    munch [(sp - 80 - 4096, sp); (shadow_of (sp - 80 - 4096), shadow_of (sp - 80)); (pv + 56, pv + 64);
           (S, S + 7176)] m m2
    /\ wmono psegs m m2 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m2
    /\ stk_shz0 psegs m2 (sp - 80) (144 + 4096)).
  { intros m2 MU2 WM2.
    assert (MU : munch [(sp - 80 - 4096, sp); (shadow_of (sp - 80 - 4096), shadow_of (sp - 80)); (pv + 56, pv + 64);
                        (S, S + 7176)] m m2).
    { rewrite EW. eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
        unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia. }
    pose proof (wmono_trans psegs _ _ _ WM1 WM2) as WM.
    split; [exact MU|]. split; [exact WM|]. split.
    - eapply A_dkitF.rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; rewrite EW; repeat constructor; cbn [fst]; lia.
    - unfold stk_shz0 in *.
      assert (LOW : shz0 psegs m2 (sp - 80 - 4240) 144).
      { eapply A_dkitF.shz0_transport; [| exact MU|].
        - apply (shz0_sub psegs m (sp - 80 - (144 + 4096)) (144 + 4096)); [lia | lia | lia | lia | lia | exact SZ0].
        - rewrite NL, EW. disj. }
      assert (UP : shz0 psegs m2 (sp - 80 - 4096) 4096)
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
