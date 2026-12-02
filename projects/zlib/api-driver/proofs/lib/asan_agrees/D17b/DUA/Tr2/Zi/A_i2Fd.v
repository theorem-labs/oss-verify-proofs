(*                    ONE PART of DUA/Zi/A_i2F.v          (the walks of inflateInit2_ on the dsl ASan image), cut
   out by                    with no proof line changed, so that the parts build in parallel and none sits
   near the box's per-text cap (the whole text: 462 s in the twin, the cap's 1200 s on the box in round m68).
   THIS PART: ai2A_zaS_ok. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require InitMem.   (* rw_cells_recast *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_dkitF.   (* amsR, shz0_transport, win_nshzG, .. (qualified) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_updwinF A_iendF A_iinitF A_rkKitA A_iinitStmt A_irStmt A_ir2Stmt A_ir2F A_i2Stmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_i2Fk A_i2Fb A_i2Fc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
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

(** the shared epilogue from [a1115]: mv a0,a4 ; the 13 restores ; add sp,sp,112 ; ret *)
Local Ltac i2_ret FR ST sp := zstep; do 14 zstep; release_frame FR ST sp; zstep; apply evtF_done.

Section Walk.
Context {rc : runConstT}.

(** [sh_back E X B a k]: the inverse of sh_atx, everywhere: X + k back to the shadow address of [a] *)
Local Ltac sh_back E X B a k :=
  try (replace (X + k) with (Z.shiftr a 3 + 2147450880) in *
         by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia])).

Lemma ai2A_zaS_ok : ai2A_zaS.
Proof.
  unfold ai2A_zaS.
  intros MSR RNG F fc sp lo pv S w Q m st zah zfh opq body jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y21 y25 y28 y29 y30 y31
    GEO FP SPL8 ST MI RT SZ0 FR ZS SZP ZA ZF ZFE ZO WR SB BL SZS AWIN KB KG.
  pose proof GEO as GEO0. pose proof FP as FP0. pose proof SPL8 as SPL80.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  destruct SPL8 as (S0 & S8 & SM & SI & SST & SPV & RS & RSS & RWIN).
  unfold A_I2_RA_ZA, II_STATE_SIZE in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  change (Z.to_nat 7176) with 7176%nat in SB, BL. change (7176 - 8) with 7168 in AWIN, RWIN.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  (* the shadow ranges, as atoms *)
  pose proof (A_dkitF.win_nshzG (sp - 112) ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(lia)) as (NW & EW).
  assert (NS : Z.of_nat (nshz S 7176) = 897) by (rewrite (nshz_al8 S 7176 S0 S8 eq_refl eq_refl); reflexivity).
  assert (NP : Z.of_nat (nshz pv 112) = 14) by (rewrite (nshz_al8 pv 112 PV0 PV8 eq_refl eq_refl); reflexivity).
  assert (NL : Z.of_nat (nshz (sp - 112 - 4240) 144) = 18)
    by (rewrite (nshz_al (sp - 112 - 4240) 144) by (Z.div_mod_to_equations; lia); reflexivity).
  assert (SHS : 2147450880 <= shadow_of S /\ shadow_of S + 897 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SHP : 2147450880 <= shadow_of pv /\ shadow_of pv + 14 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SHW : 2147450880 <= shadow_of (sp - 112 - 4096) /\ shadow_of (sp - 112 - 4096) + 512 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SHL : 2147450880 <= shadow_of (sp - 112 - 4240) /\ shadow_of (sp - 112 - 4240) + 18 = shadow_of (sp - 112 - 4096))
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (WS : shadow_of S + 897 <= shadow_of (sp - 112 - 4096) \/ shadow_of (sp - 112 - 4096) + 512 <= shadow_of S).
  { pose proof (A_dkitF.sh_apart_rng S 7176 (sp - 112 - 4096) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(reflexivity) ltac:(clear - SST LO; lia)) as D.
    rewrite NS in D. exact D. }
  assert (WP : shadow_of pv + 14 <= shadow_of (sp - 112 - 4096) \/ shadow_of (sp - 112 - 4096) + 512 <= shadow_of pv).
  { pose proof (A_dkitF.sh_apart_rng pv 112 (sp - 112 - 4096) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(reflexivity) ltac:(clear - PVA LO; lia)) as D.
    rewrite NP in D. exact D. }
  unfold ai2A_frame, aii_strm in FR, ZS.
  (* beqz a0 (S <> 0) ; mv s2,a0 ; add s5,a0,8 ; li a2,7 ; sll a2,a2,10 ; mv a0,s5 ; li a1,0 ; jal __asan_memset *)
  zstep. brF_f K0. clear K0.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* __asan_memset(S + 8, 0, 7168): the grant cut at 8, the call's facts *)
  pose proof (i2_grant_split m S body BL SB) as (SB0 & SB8).
  assert (L8 : length (firstn 8 body) = 8%nat) by (rewrite length_firstn, BL; reflexivity).
  assert (SH8 : 0 < 7168 -> shz psegs m (S + 8) 7168
                            /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m (S + 8) 7168)
    by (intros _; split;
        [ exact (A_dkitF.shz_sub m S 7176 (S + 8) 7168 (shz0_shz psegs m S 7176 ltac:(lia) ltac:(lia) SZS)
                   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
        | exact AWIN ]).
  assert (SZW : stk_shz0 psegs m (sp - 112) 4096)
    by (unfold stk_shz0 in *; apply (shz0_sub psegs m (sp - 112 - (144 + 4096)) (144 + 4096));
        [lia | lia | lia | lia | lia | exact SZ0]).
  pose proof (proj2 (stk_split psegs m lo (sp - 112 - 4096) (sp - 112) ST ltac:(lia))) as STW.
  assert (MAPW : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (sp - 112 - 4096) 4096)
    by (eapply A_dkitF.stk_mappedA; [exact STW| lia| lia| lia]).
  assert (RS8 : rng RNG (S + 8) 7168) by (eapply rng_sub; [exact RS| lia| lia]).
  assert (RSTKW : rng RNG (sp - 112 - 4096) 4096) by (eapply rng_sub; [exact RSTK| lia| lia]).
  eapply (A_dkitF.amsR MSR RNG Q _ F fc) with (spc := sp - 112) (D := S + 8) (c := 0) (n := 7168) (junk := skipn 8 body);
    [ f_equal; lia | lia | lia | lia | lia | lia | exact SB8 | exact SH8 | exact RT | exact MI
    | unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; lia | lia | exact SZW | exact MAPW
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; clear - SST LO; lia
    | exact RIMG | exact RSTKW | exact RS8 | intros _; exact RWIN | ].
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m1 DC MU1 WM1 SZ1 MI1.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in MU1, SZ1. rewrite NW in MU1.
  rewrite ret_pc_even by lia.
  replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemFill.ms_bb 0) with (Z_to_bv 8 0) in DC by (apply bv_eq; reflexivity).
  trc SB0 MU1 WM1. trc FR MU1 WM1. trc ZS MU1 WM1.
  assert (SZP1 : shz0 psegs m1 pv 112) by (eapply A_dkitF.shz0_transport; [exact SZP| exact MU1| rewrite NP; disj]).
  assert (SZS1 : shz0 psegs m1 S 7176) by (eapply A_dkitF.shz0_transport; [exact SZS| exact MU1| rewrite NS; disj]).
  assert (ST1 : stk psegs m1 lo (sp - 112)) by (eapply A_dkitF.stk_wmonoA; [exact ST| lia| exact WM1]).
  pose proof (i2_zpieces m1 S (firstn 8 body) L8 SB0 DC) as SBZ.
  (* what both continuations need across the two steps: the munch, the grown memory, the runtime cells, and the zero
     shadow of the stack below the frame (the memset's window, returned zero, and the 144 bytes below it, untouched) *)
  assert (TOT : forall m2 : (word -> option byte), munch [(pv + 56, pv + 64); (S, S + 7176)] m1 m2 -> wmono psegs m1 m2 ->
    munch [(sp - 112 - 4096, sp); (shadow_of (sp - 112 - 4096), shadow_of (sp - 112)); (pv + 56, pv + 64);
           (S, S + 7176)] m m2
    /\ wmono psegs m m2 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m2 /\ stk_shz0 psegs m2 (sp - 112) (144 + 4096)).
  { intros m2 MU2 WM2.
    assert (MU : munch [(sp - 112 - 4096, sp); (shadow_of (sp - 112 - 4096), shadow_of (sp - 112)); (pv + 56, pv + 64);
                        (S, S + 7176)] m m2).
    { rewrite EW. eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
        unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia. }
    pose proof (wmono_trans psegs _ _ _ WM1 WM2) as WM.
    split; [exact MU|]. split; [exact WM|]. split.
    - eapply A_dkitF.rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; rewrite EW; repeat constructor; cbn [fst]; lia.
    - unfold stk_shz0 in *.
      assert (LOW : shz0 psegs m2 (sp - 112 - 4240) 144).
      { eapply A_dkitF.shz0_transport; [| exact MU|].
        - apply (shz0_sub psegs m (sp - 112 - (144 + 4096)) (144 + 4096)); [lia | lia | lia | lia | lia | exact SZ0].
        - rewrite NL, EW. disj. }
      assert (UP : shz0 psegs m2 (sp - 112 - 4096) 4096)
        by (eapply A_dkitF.shz0_transport; [exact SZ1| exact MU2| rewrite NW; disj]).
      replace (sp - 112 - (144 + 4096)) with (sp - 112 - 4240) by lia.
      apply shz0_app; [lia | lia | lia | clear - SP16; Z.div_mod_to_equations; lia
                      | clear - SP16; Z.div_mod_to_equations; lia | lia | exact LOW |].
      replace (sp - 112 - 4240 + 144) with (sp - 112 - 4096) by lia. exact UP. }
  eapply (ai2_sS2 RNG F fc sp lo pv S w Q m1 st zah zfh opq (firstn 8 body) jk);
    [ exact GEO0 | exact FP0 | exact SPL80 | exact ST1 | exact MI1 | exact FR | exact ZS | exact SZP1
    | exact ZA | exact ZF | exact ZFE | exact ZO | exact WR | exact SBZ | exact SZS1 | | ].
  - intros NOK m2 a3 a4 a5 a6 a7 MU2 WM2 MI2 ST2 FR2 ZS2 SZP2 SB2 SZS2.
    destruct (TOT m2 MU2 WM2) as (MU & WM & RT2 & SZ2).
    eapply KB; [exact NOK | exact MU | exact WM | exact MI2 | exact RT2 | exact ST2 | exact SZ2 | exact FR2 | exact ZS2
               | exact SZP2 | exact SB2 | exact SZS2].
  - intros OKW m2 a1 a2 a3 a4 a5 a6 a7 MU2 WM2 MI2 ST2 FR2 ZS2 SZP2 SB2 SZS2.
    destruct (TOT m2 MU2 WM2) as (MU & WM & RT2 & SZ2).
    eapply KG; [exact OKW | exact MU | exact WM | exact MI2 | exact RT2 | exact ST2 | exact SZ2 | exact FR2 | exact ZS2
               | exact SZP2 | exact SB2 | exact SZS2].
Qed.
End Walk.
