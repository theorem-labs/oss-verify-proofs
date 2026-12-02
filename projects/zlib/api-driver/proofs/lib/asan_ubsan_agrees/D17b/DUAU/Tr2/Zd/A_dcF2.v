(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (      's cut): the BOTH walk of DUA/Zd/A_dcF2.v (template md5         ) against the laid both
   Both/DUA/Zd/A_dcStmt (        , b5's form), on the both deflateCopy (both listing l.107049, l.107074-      ,
   l.107433-      , the epilogue l.107002-      ). What the both code does differently: a 192-byte frame; on NULL,
   dest (slot 80) is checked 8-aligned before dest->state := NULL; the window's piece keeps NS + 96 in s10 and its
   shadow in s4 and spills NS + 80 / its shadow to slots 40 / 24; prev's piece keeps NS + 112 in s6 and its shadow in
   s11 and spills NS + 132 / its shadow to slots 32 / 16; head's piece spills NS + 120 / its shadow to slots 64 / 56 and
   NS + 5896 / its shadow to slots 8 / 0, s5 := NS + 5888; the shadows of pv + 80 / pv + 64 are read through s7 / s5.
   No head is re-stated; the lemmas keep the template's names; the step comments are the both code's. *)
(*         (ASan arm 12's DCOPY, layer A): the piece A_dcStmt.adcA_s0 of deflateCopy's walks.
   zlib 1.4 (                 ;                   holds the code read): back from the state's zalloc with NULL:
   dest->state := NULL, the epilogue, Z_MEM_ERROR (adcA_s0_ok); and the three array pieces adcA_w_ok, adcA_p_ok,
   adcA_h_ok (                  holds their code): the result stored in the copy, the spills, the next zalloc. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA.   (* rt_cellsA_munch *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_diStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcKitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_back E X B a k :=
  replace (X + k) with (Z.shiftr a 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
Local Ltac hide H := let T := type of H in change (id T) in H.

Section Walk.
Context {rc : runConstT}.

Lemma adcA_s0_ok : adcA_s0.
Proof.
  unfold adcA_s0.
  intros RNG F fc sp lo pv pd Q m dst0 j0 j8 j16 j24 j32 j40 j56 j64 j72 v48
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI RT FR DSC SZD K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PPD & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS & WPV & WPD).
  (* both: the fact the inserted alignment check closes on (`dest & 7`) *)
  pose proof (land7_mod8 pd ltac:(lia) PD8) as PD7.
  unfold A_DC_RA_S, adcA_frame in *.
  unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PDM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PDR : 0 < pd /\ pd + 112 <= 2 ^ 47) by (clear - PD0 PDM; lia).
  assert (RSTK' : rng RNG (sp - 192) 192) by (eapply rng_sub; [exact RSTK| lia| lia]).
  unfold shz0 in SZD. rewrite (nshz_al pd 112) in SZD by (clear - PD8 PD0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZD.
  unfold shadow_of in SZD, RPDS |- *. unfold SHB in SZD, RPDS |- *.
  set (SVD := Z.shiftr pd 3 + 2147450880) in *.
  assert (ESVD : id (SVD = Z.shiftr pd 3 + 2147450880)) by reflexivity. clearbody SVD.
  assert (SDB : 2147450880 <= SVD /\ SVD + 14 <= 17594333495296)
    by (unfold id in ESVD; rewrite ESVD; clear - PDR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  pose proof (munch_refl [(pd + 56, pd + 64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* + 0x1ac: beqz a0 (taken -> + 0x7ac) *)
  zstep. if_true.
  (* ld a0,80(sp) = dest ; and a1,a0,7 ; bnez -> unimp *)
  zstep. zstep. zstep. brF_f KTa. clear KTa.
  (* add a0,a0,56 ; srl a1 ; add a1,a1,s1 ; lbu shadow(pd + 56) ; bnez ; sd zero -> dest->state ; li a0,-4 ; j + 0xf0 *)
  zstep. zstep. zstep. sh_atx ESVD SVD pd (pd + 56) 7. sh_rd SZD 7. zstep. zstep. if_false. zstep. zstep. zstep.
  (* the 13 restores ; add sp,192 ; ret *)
  do 14 zstep. release_frame FR ST sp. zstep.
  apply evtF_done.
  match goal with |- context [Z_to_bv 64 (?a + 192)] => replace (a + 192) with sp by lia end.
  lazymatch goal with |- _ (MS _ _ _ _ _ ?mm _) =>
    assert (RT1 : rt_cellsA mm)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; cbn [outside]; repeat split; try exact I; lia)
  end.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact DSC].
Qed.

Local Ltac sh_new E X B k := match goal with |- context [Z.shiftr ?a 3 + 2147450880] => sh_atx E X B a k end.

(** zlib 1.4: back from the window's zalloc *)
Lemma adcA_w_ok : adcA_w.
Proof.
  unfold adcA_w.
  intros RNG F fc sp lo pv pd S NS Q m za opq W c j0 j8 j16 j24 j32 j40 j56 j64
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y26 y28 y29 y30 y31
    GEO SGEO FP SFP ST MI RT FR CZA COP SZP NC SZN ZA ZA2 ZO WSR WR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PPD & LI).
  destruct SGEO as (N0 & N8 & NM & NA & NI & NPV & NPD).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS & WPV & WPD).
  destruct SFP as (RS & RSS & RN & RNS & WS & WN).
  unfold A_DC_RA_W, A_DC_RA_P, DC_SIZE, adcA_frame in *.
  unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, NM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (NR : 0 < NS /\ NS + 5968 <= 2 ^ 47) by (clear - N0 NM; lia).
  assert (RSTK' : rng RNG (sp - 192) 192) by (eapply rng_sub; [exact RSTK| lia| lia]).
  (* the copy's struct in three short runs; the two long ones hidden *)
  apply dc_cells_split3 in NC. destruct NC as (NH & N7 & NMD & N11 & NTL).
  unfold dc_hdA in NH. unfold dc_midA in NMD. unfold dc_tlA in NTL. hide N7. hide N11.
  (* the shadow reads *)
  unfold shz0 in SZP, SZN. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al NS 5968) in SZN by (clear - N8 N0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZN.
  unfold shadow_of in SZP, SZN, RPVS, RNS, K |- *. unfold SHB in SZP, SZN, RPVS, RNS, K |- *.
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVN := Z.shiftr NS 3 + 2147450880) in *.
  assert (ESVN : id (SVN = Z.shiftr NS 3 + 2147450880)) by reflexivity. clearbody SVN.
  assert (SPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
    by (unfold id in ESVP; rewrite ESVP; clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SNB : 2147450880 <= SVN /\ SVN + 746 <= 17594333495296)
    by (unfold id in ESVN; rewrite ESVN; clear - NR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SPS : 0 <= SVP /\ SVP + 14 <= sp - 192) by (clear - SPB SPL; lia).
  assert (SNS' : 0 <= SVN /\ SVN + 746 <= sp - 192) by (clear - SNB SPL; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  sh_atx ESVP SVP pv (pv + 64) 8. sh_atx ESVP SVP pv (pv + 80) 10. sh_atx ESVP SVP pv (pv + 72) 9.
  sh_atx ESVN SVN NS (NS + 80) 10.
  (* the stepper's lia closes over every disjunction in the context: the ones no store here needs stay hidden (NM
     stays: the store into the copy must miss the shadow bytes) *)
  hide PVM. hide PPD. hide PDA. hide NPD.
  pose proof (munch_refl [(sp - 192, sp); (NS + 96, NS + 104)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* + 0x210: add s10,s0,96 ; srl s4,s10,3 ; add s4,s4,s1 ; lbu shadow(NS + 96) ; bnez ; sd a0 -> NS->window *)
  zstep. zstep. zstep. sh_atx ESVN SVN NS (NS + 96) 12. sh_rd SZN 12. zstep. zstep. if_false. zstep.
  (* lbu a0,0(s5) = shadow(pv + 64) ; bnez ; lbu a0,0(s7) = shadow(pv + 80) ; bnez ; sd s6,40(sp) ; sd s11,24(sp) *)
  sh_rd SZP 8. zstep. zstep. if_false. sh_rd SZP 10. zstep. zstep. if_false. zstep. zstep.
  (* lb a1,0(s11) = shadow(NS + 80) ; ld a3 = zalloc ; ld a0 = opaque ; bnez ; lw a1 = w_size ; li a2,2 ; jalr a3 *)
  sh_rd SZN 10. zstep. sx0. zstep. zstep. zstep. if_false.
  zstep. rewrite (Stdio_pure.sx32_small (c_ws c)) by lia. zstep. zstep.
  rewrite (ret_pc_even za) by lia.
  sh_back ESVP SVP pv (pv + 64) 8. sh_back ESVP SVP pv (pv + 80) 10. sh_back ESVP SVP pv (pv + 72) 9.
  sh_back ESVN SVN NS (NS + 80) 10. sh_back ESVN SVN NS (NS + 96) 12.
  replace (SVN + 10) with (Z.shiftr (NS + 80) 3 + 2147450880) in FR
    by (let E' := fresh "E'" in pose proof ESVN as E'; unfold id in E'; apply (shb_off NS); [lia | lia | exact E' | lia | lia]).
  unfold id in N7, N11.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
    assert (RT1 : rt_cellsA M1)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; cbn [outside]; repeat split; try exact I; lia);
    assert (N71 : rw_cells psegs M1 (NS + 176) [CB 2728 (c_b8 c)])
      by (eapply rw_CB_transportA; [exact N7| exact MU| exact WM|]; change (Z.of_nat 2728) with 2728;
          cbn [disjoint_from]; repeat split; try exact I; lia);
    assert (N111 : rw_cells psegs M1 (NS + 3008) [CB 2880 (c_b12 c)])
      by (eapply rw_CB_transportA; [exact N11| exact MU| exact WM|]; change (Z.of_nat 2880) with 2880;
          cbn [disjoint_from]; repeat split; try exact I; lia)
  end.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR |].
  apply dc_cells_split3. split; [exact NH|]. split; [exact N71|]. split; [exact NMD|]. split; [exact N111| exact NTL].
Qed.

(** zlib 1.4: back from prev's zalloc *)
Lemma adcA_p_ok : adcA_p.
Proof.
  unfold adcA_p.
  intros RNG F fc sp lo pv pd S NS Q m za opq P c j0 j8 j16 j32 j56 j64
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y22 y27 y28 y29 y30 y31
    GEO SGEO FP SFP ST MI RT FR CZA COP SZP NC SZN ZA ZA2 ZO HSR PR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PPD & LI).
  destruct SGEO as (N0 & N8 & NM & NA & NI & NPV & NPD).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS & WPV & WPD).
  destruct SFP as (RS & RSS & RN & RNS & WS & WN).
  unfold A_DC_RA_P, A_DC_RA_H, DC_SIZE, adcA_frame in *.
  unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, NM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (NR : 0 < NS /\ NS + 5968 <= 2 ^ 47) by (clear - N0 NM; lia).
  assert (RSTK' : rng RNG (sp - 192) 192) by (eapply rng_sub; [exact RSTK| lia| lia]).
  (* the copy's struct in three short runs; the two long ones hidden *)
  apply dc_cells_split3 in NC. destruct NC as (NH & N7 & NMD & N11 & NTL).
  unfold dc_hdA in NH. unfold dc_midA in NMD. unfold dc_tlA in NTL. hide N7. hide N11.
  (* the shadow reads *)
  unfold shz0 in SZP, SZN. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al NS 5968) in SZN by (clear - N8 N0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZN.
  unfold shadow_of in SZP, SZN, RPVS, RNS, K |- *. unfold SHB in SZP, SZN, RPVS, RNS, K |- *.
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVN := Z.shiftr NS 3 + 2147450880) in *.
  assert (ESVN : id (SVN = Z.shiftr NS 3 + 2147450880)) by reflexivity. clearbody SVN.
  assert (SPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
    by (unfold id in ESVP; rewrite ESVP; clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SNB : 2147450880 <= SVN /\ SVN + 746 <= 17594333495296)
    by (unfold id in ESVN; rewrite ESVN; clear - NR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SPS : 0 <= SVP /\ SVP + 14 <= sp - 192) by (clear - SPB SPL; lia).
  assert (SNS' : 0 <= SVN /\ SVN + 746 <= sp - 192) by (clear - SNB SPL; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  sh_atx ESVP SVP pv (pv + 64) 8. sh_atx ESVP SVP pv (pv + 80) 10. sh_atx ESVP SVP pv (pv + 72) 9.
  sh_atx ESVN SVN NS (NS + 96) 12.
  (* the stepper's lia closes over every disjunction in the context: the ones no store here needs stay hidden (NM
     stays: the store into the copy must miss the shadow bytes) *)
  hide PVM. hide PPD. hide PDA. hide NPD.
  pose proof (munch_refl [(sp - 192, sp); (NS + 112, NS + 120)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* + 0x25c: add s6,s0,112 ; srl s11,s6,3 ; add s11,s11,s1 ; lbu shadow(NS + 112) ; bnez ; sd a0 -> NS->prev *)
  zstep. zstep. zstep. sh_atx ESVN SVN NS (NS + 112) 14. sh_rd SZN 14. zstep. zstep. if_false. zstep.
  (* lbu a0,0(s7) = shadow(pv + 80) ; bnez ; lbu a0,0(s5) = shadow(pv + 64) ; bnez *)
  sh_rd SZP 10. zstep. zstep. if_false. sh_rd SZP 8. zstep. zstep. if_false.
  (* add a0,s0,132 ; sd a0,32(sp) ; srl a0,a0,3 ; add a0,a0,s1 ; sd a0,16(sp) ; lb shadow(NS + 132) ; ld a3 = zalloc ;
     ld a0 = opaque ; bnez *)
  zstep. zstep. zstep. zstep. sh_atx ESVN SVN NS (NS + 132) 16. zstep. sh_rd SZN 16. zstep. sx0. zstep. zstep. zstep.
  if_false.
  (* lw a1 = hash_size ; li a2,2 ; jalr a3 *)
  zstep. rewrite (Stdio_pure.sx32_small (c_hs c)) by lia. zstep. zstep.
  rewrite (ret_pc_even za) by lia.
  sh_back ESVP SVP pv (pv + 64) 8. sh_back ESVP SVP pv (pv + 80) 10. sh_back ESVP SVP pv (pv + 72) 9.
  sh_back ESVN SVN NS (NS + 112) 14. sh_back ESVN SVN NS (NS + 96) 12.
  replace (SVN + 16) with (Z.shiftr (NS + 132) 3 + 2147450880) in FR
    by (let E' := fresh "E'" in pose proof ESVN as E'; unfold id in E'; apply (shb_off NS); [lia | lia | exact E' | lia | lia]).
  unfold id in N7, N11.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
    assert (RT1 : rt_cellsA M1)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; cbn [outside]; repeat split; try exact I; lia);
    assert (N71 : rw_cells psegs M1 (NS + 176) [CB 2728 (c_b8 c)])
      by (eapply rw_CB_transportA; [exact N7| exact MU| exact WM|]; change (Z.of_nat 2728) with 2728;
          cbn [disjoint_from]; repeat split; try exact I; lia);
    assert (N111 : rw_cells psegs M1 (NS + 3008) [CB 2880 (c_b12 c)])
      by (eapply rw_CB_transportA; [exact N11| exact MU| exact WM|]; change (Z.of_nat 2880) with 2880;
          cbn [disjoint_from]; repeat split; try exact I; lia)
  end.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR |].
  apply dc_cells_split3. split; [exact NH|]. split; [exact N71|]. split; [exact NMD|]. split; [exact N111| exact NTL].
Qed.

(** zlib 1.4: back from head's zalloc *)
Lemma adcA_h_ok : adcA_h.
Proof.
  unfold adcA_h.
  intros RNG F fc sp lo pv pd S NS Q m za opq H c j0 j8 j56 j64
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
    GEO SGEO FP SFP ST MI RT FR CZA COP SZP NC SZN ZA ZA2 ZO LBR HR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PPD & LI).
  destruct SGEO as (N0 & N8 & NM & NA & NI & NPV & NPD).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS & WPV & WPD).
  destruct SFP as (RS & RSS & RN & RNS & WS & WN).
  unfold A_DC_RA_H, A_DC_RA_B, DC_SIZE, adcA_frame in *.
  unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, NM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (NR : 0 < NS /\ NS + 5968 <= 2 ^ 47) by (clear - N0 NM; lia).
  assert (RSTK' : rng RNG (sp - 192) 192) by (eapply rng_sub; [exact RSTK| lia| lia]).
  (* the copy's struct in three short runs; the two long ones hidden *)
  apply dc_cells_split3 in NC. destruct NC as (NH & N7 & NMD & N11 & NTL).
  unfold dc_hdA in NH. unfold dc_midA in NMD. unfold dc_tlA in NTL. hide N7. hide N11.
  (* the shadow reads *)
  unfold shz0 in SZP, SZN. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al NS 5968) in SZN by (clear - N8 N0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZN.
  unfold shadow_of in SZP, SZN, RPVS, RNS, K |- *. unfold SHB in SZP, SZN, RPVS, RNS, K |- *.
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVN := Z.shiftr NS 3 + 2147450880) in *.
  assert (ESVN : id (SVN = Z.shiftr NS 3 + 2147450880)) by reflexivity. clearbody SVN.
  assert (SPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
    by (unfold id in ESVP; rewrite ESVP; clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SNB : 2147450880 <= SVN /\ SVN + 746 <= 17594333495296)
    by (unfold id in ESVN; rewrite ESVN; clear - NR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SPS : 0 <= SVP /\ SVP + 14 <= sp - 192) by (clear - SPB SPL; lia).
  assert (SNS' : 0 <= SVN /\ SVN + 746 <= sp - 192) by (clear - SNB SPL; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  sh_atx ESVP SVP pv (pv + 64) 8. sh_atx ESVP SVP pv (pv + 80) 10. sh_atx ESVP SVP pv (pv + 72) 9.
  sh_atx ESVN SVN NS (NS + 112) 14. sh_atx ESVN SVN NS (NS + 96) 12.
  (* the stepper's lia closes over every disjunction in the context: the ones no store here needs stay hidden (NM
     stays: the store into the copy must miss the shadow bytes) *)
  hide PVM. hide PPD. hide PDA. hide NPD.
  pose proof (munch_refl [(sp - 192, sp); (NS + 120, NS + 128)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* + 0x2b4: add a1,s0,120 ; sd a1,64(sp) ; srl a1,a1,3 ; add a1,a1,s1 ; sd a1,56(sp) ; lbu shadow(NS + 120) ; bnez ;
     sd a0 -> NS->head *)
  zstep. zstep. zstep. zstep. sh_atx ESVN SVN NS (NS + 120) 15. zstep. sh_rd SZN 15. zstep. zstep. if_false. zstep.
  (* lbu a0,0(s7) = shadow(pv + 80) ; bnez ; lbu a0,0(s5) = shadow(pv + 64) ; bnez *)
  sh_rd SZP 10. zstep. zstep. if_false. sh_rd SZP 8. zstep. zstep. if_false.
  (* li a0,23 ; sll a0,a0,8 ; add s5,s0,a0 ; add a4,s5,8 ; srl a0,a4,3 ; add a0,a0,s1 ; sd a0,0(sp) ;
     lb shadow(NS + 5896) ; ld a3 = zalloc ; ld a0 = opaque ; bnez *)
  zstep. zstep. zstep. zstep. zstep. zstep. sh_new ESVN SVN NS 737. zstep. sh_rd SZN 737. zstep. sx0.
  zstep. zstep. zstep. if_false.
  (* sd a4,8(sp) ; lw a1 = lit_bufsize ; li a2,4 ; jalr a3 *)
  zstep. zstep. rewrite (Stdio_pure.sx32_small (c_lb c)) by lia. zstep. zstep.
  rewrite (ret_pc_even za) by lia.
  try replace (NS + 5888 + 8) with (NS + 5896) by lia.
  try replace (NS + 5888 + 8) with (NS + 5896) in FR by lia.
  sh_back ESVP SVP pv (pv + 80) 10. sh_back ESVP SVP pv (pv + 72) 9.
  sh_back ESVN SVN NS (NS + 112) 14. sh_back ESVN SVN NS (NS + 96) 12.
  replace (SVN + 15) with (Z.shiftr (NS + 120) 3 + 2147450880) in FR
    by (let E' := fresh "E'" in pose proof ESVN as E'; unfold id in E'; apply (shb_off NS); [lia | lia | exact E' | lia | lia]).
  replace (SVN + 737) with (Z.shiftr (NS + 5896) 3 + 2147450880) in FR
    by (let E' := fresh "E'" in pose proof ESVN as E'; unfold id in E'; apply (shb_off NS); [lia | lia | exact E' | lia | lia]).
  unfold id in N7, N11.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
    assert (RT1 : rt_cellsA M1)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; cbn [outside]; repeat split; try exact I; lia);
    assert (N71 : rw_cells psegs M1 (NS + 176) [CB 2728 (c_b8 c)])
      by (eapply rw_CB_transportA; [exact N7| exact MU| exact WM|]; change (Z.of_nat 2728) with 2728;
          cbn [disjoint_from]; repeat split; try exact I; lia);
    assert (N111 : rw_cells psegs M1 (NS + 3008) [CB 2880 (c_b12 c)])
      by (eapply rw_CB_transportA; [exact N11| exact MU| exact WM|]; change (Z.of_nat 2880) with 2880;
          cbn [disjoint_from]; repeat split; try exact I; lia)
  end.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR |].
  apply dc_cells_split3. split; [exact NH|]. split; [exact N71|]. split; [exact NMD|]. split; [exact N111| exact NTL].
Qed.

End Walk.
