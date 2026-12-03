(*         (ASan arm 12's DCOPY, layer A): the piece A_dcStmt.adcA_sS of deflateCopy's walks.
   zlib 1.4 (                 ;                   holds the code read): back from the state's zalloc with the copy NS:
   memcpy(NS, S, 5968) through A_dcKitF.amcRD, the source state's address spilled to the slot 48, on to the window's
   zalloc. The disjunctions the stepper's lia would split stay hidden. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA.   (* rt_cellsA_munch *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_dkitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Zd Require Import A_dcCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_dcStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_dcKitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_back E X B a k :=
  replace (X + k) with (Z.shiftr a 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
Local Ltac hide H := let T := type of H in change (id T) in H.
(* a cell fact across a callee's munch, with the lia of its disjointness given the facts it needs *)
Local Ltac trcw H MUc WMc tac :=
  lazymatch type of H with rw_cells ?sg ?m0 ?A ?cs =>
    lazymatch type of MUc with munch _ _ ?m1 =>
      let H' := fresh in
      assert (H' : rw_cells sg m1 A cs)
        by (eapply rw_cells_transport; [exact H| exact MUc| exact WMc|];
            cbn [disjoint_from cells_size csize Nat.add length]; tac);
      clear H; rename H' into H
    end
  end.

Section Walk.
Context {rc : runConstT}.
Hypothesis MCR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeR6a.asan_memcpy_run6aR.

Lemma adcA_sS_ok : adcA_sS.
Proof.
  unfold adcA_sS.
  intros RNG F fc sp lo pv pd S NS Q m za opq body j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j88 c
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y24 y26 y28 y29 y30 y31
    GEO SGEO NGEO SNS FP SFP ST MI RT SZW FR ZZA ZOP SZP SC SZS AWS NB SZN AWN ZA ZA2 ZO WSR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PPD & LI).
  destruct SGEO as (S0 & S8 & SM & SA & SI & SPV & SPD).
  destruct NGEO as (N0 & N8 & NM & NA & NI & NPV & NPD).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS & WPV & WPD).
  destruct SFP as (RS & RSS & RN & RNS & WS & WN).
  unfold A_DC_RA_S, A_DC_RA_W, DC_SIZE, adcA_frame in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, NM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (NR : 0 < NS /\ NS + 5968 <= 2 ^ 47) by (clear - N0 NM; lia).
  change (Z.to_nat 5968) with 5968%nat in NB.
  assert (MAP0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (sp - 208 - 4096) 4096)
    by (eapply stk_mappedA; [exact ST| exact LI| lia| lia]).
  (* the shadow ranges as atoms, for the facts carried across the call *)
  pose proof (win_nshzG (sp - 208) ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(lia)) as (NW & EW).
  assert (NSN : Z.of_nat (nshz NS 5968) = 746)
    by (rewrite (nshz_al NS 5968) by (clear - N8 N0; Z.div_mod_to_equations; lia); reflexivity).
  assert (NSP : Z.of_nat (nshz pv 112) = 14)
    by (rewrite (nshz_al pv 112) by (clear - PV8 PV0; Z.div_mod_to_equations; lia); reflexivity).
  assert (SHN : 2147450880 <= shadow_of NS /\ shadow_of NS + 746 <= 17594333495296)
    by (unfold shadow_of, SHB; clear - NR; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SHP : 2147450880 <= shadow_of pv /\ shadow_of pv + 14 <= 17594333495296)
    by (unfold shadow_of, SHB; clear - PVR; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SHW : 2147450880 <= shadow_of (sp - 208 - 4096) /\ shadow_of (sp - 208 - 4096) + 512 <= 17594333495296)
    by (unfold shadow_of, SHB; clear - SP16 SPL SPH; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (WNS : shadow_of NS + 746 <= shadow_of (sp - 208 - 4096) \/ shadow_of (sp - 208 - 4096) + 512 <= shadow_of NS).
  { pose proof (sh_apart_rng NS 5968 (sp - 208 - 4096) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(reflexivity) ltac:(clear - NA LO; lia)) as D.
    rewrite NSN in D. exact D. }
  assert (WPS : shadow_of pv + 14 <= shadow_of (sp - 208 - 4096) \/ shadow_of (sp - 208 - 4096) + 512 <= shadow_of pv).
  { pose proof (sh_apart_rng pv 112 (sp - 208 - 4096) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(reflexivity) ltac:(clear - PVA LO; lia)) as D.
    rewrite NSP in D. exact D. }
  (* the two separations stay hidden from the lias of the steps and the call (each lia would split on them); the two
     transports below unhide them inside their clear lists *)
  hide WNS. hide WPS.
  (* so do the separations the frame does not need, up to the call's return (          speed edit: the call's lias split
     on every disjunction in the context); PVA and NA (pv / NS off the frame) stay, as at the second hide below *)
  hide SA. hide SPV. hide SPD. hide NPV. hide NPD. hide PPD. hide PDA. hide SNS.
  (* beqz a0 (NS <> 0) ; mv s0,a0 ; mv a1,s7 ; mv a2,s5 ; jal __asan_memcpy *)
  zstep. brF_f K0. clear K0. zstep. zstep. zstep. zstep.
  eapply (amcRD MCR RNG Q _ F fc) with (spc := sp - 208) (D := NS) (Sr := S) (n := 5968)
    (src := cells_bytes (dc_cells c)) (junk := body).
  (*           speed edit: the call's 24 premises one sentence each, in the premise order (was one bracket list) *)
  1: reflexivity. 1: lia. 1: lia. 1: lia. 1: lia. 1: lia. 1: lia.
  1: exact (SysStep.rw_cells_bytes_at _ _ _ _ SC).
  1: rewrite cells_bytes_length by (destruct SC as [[WF _] _]; exact WF); reflexivity.
  1: exact NB. 1: unfold id in SNS; lia.
  1: intros _; split; [apply shz0_shz; [lia| lia| exact SZS]|];
     split; [apply shz0_shz; [lia| lia| exact SZN]|]; split; [exact AWS| exact AWN].
  1: exact RT. 1: exact MI.
  1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK, HIGHMEM_LO; lia. 1: lia.
  1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; exact SZW.
  1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; exact MAP0.
  1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; lia.
  1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; unfold id in SA; lia.
  1: exact RIMG.
  1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; eapply rng_sub; [exact RSTK| lia| lia].
  1: exact RS. 1: exact RN. 1: intros _; split; [exact WS| exact WN].
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m1 DST1 MU1 WM1 SZW1 MI1.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in MU1, SZW1. rewrite NW in MU1.
  rewrite ret_pc_even by lia.
  unfold id in SA, SPV, SPD, NPV, NPD, PPD, PDA, SNS.
  (* the walk's facts across the call: it wrote NS's 5968 bytes, the stack window below the frame and its shadow *)
  assert (NC1 : rw_cells psegs m1 NS (dc_cells c)).
  { eapply recast_CBA; [exact DST1| destruct SC as [[WF _] _]; exact WF| reflexivity| reflexivity]. }
  trcw FR MU1 WM1 ltac:(clear - LO NA SHW SPL; repeat split; try exact I; lia).
  trcw ZZA MU1 WM1 ltac:(clear - LO NPV PVA PVM PV0 SHW; repeat split; try exact I; lia).
  trcw ZOP MU1 WM1 ltac:(clear - LO NPV PVA PVM PV0 SHW; repeat split; try exact I; lia).
  assert (SZP1 : shz0 psegs m1 pv 112)
    by (eapply shz0_transport; [exact SZP| exact MU1|]; rewrite NSP; cbn [disjoint_from];
        clear - SHP NM NR SPL WPS; unfold id in WPS; repeat split; try exact I; lia).
  assert (SZN1 : shz0 psegs m1 NS 5968)
    by (eapply shz0_transport; [exact SZN| exact MU1|]; rewrite NSN; cbn [disjoint_from];
        clear - SHN NM NR SPL WNS; unfold id in WNS; repeat split; try exact I; lia).
  assert (ST1 : stk psegs m1 lo (sp - 208)) by (eapply stk_wmonoA; [exact ST| exact LI| exact WM1]).
  assert (RT1 : rt_cellsA m1)
    by (eapply rt_cellsA_hiW; [exact RT| exact MU1| exact WM1|]; repeat constructor; cbn [fst]; clear - NI SPL SHW; lia).
  pose proof (dc_cells_ws m1 NS c NC1) as NWS.
  clear SC NB SZS SZN SZP SZW MI RT ST MAP0 AWS AWN DST1.
  (* the walk's forms on m1: the shadows as bytes at atoms *)
  unfold shz0 in SZP1, SZN1. rewrite (nshz_al pv 112) in SZP1 by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al NS 5968) in SZN1 by (clear - N8 N0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP1. change (Z.to_nat (5968 / 8)) with 746%nat in SZN1.
  unfold stk_shz0, shz0 in SZW1.
  rewrite (nshz_al (sp - 208 - 4096) 4096) in SZW1 by (clear - SP16 SPL; Z.div_mod_to_equations; lia).
  change (Z.to_nat (4096 / 8)) with 512%nat in SZW1.
  hide SHN. hide SHP. hide SHW.
  unfold shadow_of in SZP1, SZN1, SZW1, MU1, EW, RPVS, RNS, K |- *.
  unfold SHB in SZP1, SZN1, SZW1, MU1, EW, RPVS, RNS, K |- *.
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVN := Z.shiftr NS 3 + 2147450880) in *.
  assert (ESVN : id (SVN = Z.shiftr NS 3 + 2147450880)) by reflexivity. clearbody SVN.
  set (SVW := Z.shiftr (sp - 208 - 4096) 3 + 2147450880) in *.
  assert (ESVW : id (SVW = Z.shiftr (sp - 208 - 4096) 3 + 2147450880)) by reflexivity. clearbody SVW.
  assert (SPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
    by (unfold id in ESVP; rewrite ESVP; clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SNB : 2147450880 <= SVN /\ SVN + 746 <= 17594333495296)
    by (unfold id in ESVN; rewrite ESVN; clear - NR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SWB : 2147450880 <= SVW /\ SVW + 512 <= 17594333495296)
    by (unfold id in ESVW; rewrite ESVW; clear - SP16 SPL SPH; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SPS : 0 <= SVP /\ SVP + 14 <= sp - 208) by (clear - SPB SPL; lia).
  assert (SNS' : 0 <= SVN /\ SVN + 746 <= sp - 208) by (clear - SNB SPL; lia).
  assert (SWS : 0 <= SVW /\ SVW + 512 <= sp - 208) by (clear - SWB SPL; lia).
  assert (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512) by (rewrite repeat_length; reflexivity).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  sh_atx ESVP SVP pv (pv + 64) 8. sh_atx ESVP SVP pv (pv + 80) 10. sh_atx ESVP SVP pv (pv + 72) 9.
  (* the stepper's lia closes over every disjunction in the context: only the two the frame store needs stay *)
  hide PVM. hide SM. hide SA. hide SPV. hide SPD. hide NM. hide NPV. hide NPD. hide PPD. hide PDA. hide PDM. hide SNS.
  hide NC1. hide MU1. hide WM1. hide EW.
  pose proof (munch_refl [(sp - 208, sp)] m1) as MU2. pose proof (wmono_refl psegs m1) as WM2.
  (* lbu a0,0(s9) = shadow(pv + 64) ; bnez ; lbu a0,0(s4) = shadow(pv + 80) ; bnez ; sd s7,48(sp) *)
  sh_rd SZP1 8. zstep. zstep. if_false. sh_rd SZP1 10. zstep. zstep. if_false. zstep.
  (* add s5,s0,80 ; srl a0,s5,3 ; add s7,a0,s1 ; lb shadow(NS + 80) ; ld a3 = zalloc ; ld a0 = opaque ; bnez *)
  zstep. zstep. zstep. sh_atx ESVN SVN NS (NS + 80) 10. sh_rd SZN1 10. zstep. sx0. zstep. zstep. zstep. if_false.
  (* lw a1 = w_size ; li a2,2 ; jalr a3 *)
  zstep. rewrite (Stdio_pure.sx32_small (c_ws c)) by lia. zstep. zstep.
  rewrite (ret_pc_even za) by lia.
  sh_back ESVP SVP pv (pv + 64) 8. sh_back ESVP SVP pv (pv + 80) 10. sh_back ESVP SVP pv (pv + 72) 9.
  sh_back ESVN SVN NS (NS + 80) 10.
  unfold id in NC1, MU1, WM1, EW.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M2 _) =>
    assert (RT2 : rt_cellsA M2)
      by (eapply A_hclearA.rt_cellsA_munch; [exact RT1| exact MU2| exact WM2|];
          intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; lia);
    assert (NC2 : rw_cells psegs M2 NS (dc_cells c))
      by (eapply rw_cells_transport; [exact NC1| exact MU2| exact WM2|]; rewrite dc_cells_sizeA;
          change (Z.of_nat 5968) with 5968; cbn [disjoint_from]; clear - NA LO; repeat split; try exact I; lia);
    assert (SZW2 : stk_shz0 psegs M2 (sp - 208) 4096)
      by (unfold stk_shz0, shz0;
          rewrite (nshz_al (sp - 208 - 4096) 4096) by (clear - SP16 SPL; Z.div_mod_to_equations; lia);
          change (Z.to_nat (4096 / 8)) with 512%nat; unfold shadow_of, SHB; unfold id in ESVW; rewrite <- ESVW; exact SZW1)
  end.
  eapply K; [ | eapply wmono_trans; [exact WM1| exact WM2] | exact MI1 | exact RT2 | exact ST1 | exact SZW2 | exact FR
            | exact NC2 ].
  rewrite EW.
  eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]].
  - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & _). repeat split; try exact I; lia.
  - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & _). repeat split; try exact I; lia.
Qed.

End Walk.
