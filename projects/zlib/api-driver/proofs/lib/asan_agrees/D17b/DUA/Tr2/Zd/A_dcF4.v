(*         (ASan arm 12's DCOPY, layer A): the failure path of deflateCopy's walks.
   zlib 1.4 (                 ;                   holds the code read): adcA_fail_ok (pending_buf stored, the four
   tests, the first free or on), adcA_fH_ok / adcA_fP_ok / adcA_fW_ok (a buffer to the source's zfree when it is not
   NULL), adcA_fS_ok (the copy itself), adcA_fret_ok (dest->state := NULL, Z_MEM_ERROR). 1.3.1 had one piece here
   (to deflateEnd(dest)). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA.   (* rt_cellsA_munch *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_dkitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Zd Require Import A_dcCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_dcStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_dcKitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*      step 3, text-local (    ): lia := lia_fast below *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_atxH E X B a k H :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k) in H
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_back E X B a k :=
  replace (X + k) with (Z.shiftr a 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_backH E X B a k H :=
  replace (X + k) with (Z.shiftr a 3 + 2147450880) in H
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
Local Ltac hide H := let T := type of H in change (id T) in H.

Section Walk.
Context {rc : runConstT}.

Lemma adcA_fail_ok : adcA_fail.
Proof.
  unfold adcA_fail.
  intros RNG F fc sp lo pv pd S NS Q m zf opq B c j0
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
    GEO SGEO FP SFP ST MI RT FR CZF COP SZP NC SZN ZF ZF2 ZO BR WR PR HR NUL K1 K2.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PPD & LI).
  destruct SGEO as (N0 & N8 & NM & NA & NI & NPV & NPD).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS & WPV & WPD).
  destruct SFP as (RS & RSS & RN & RNS & WS & WN).
  unfold A_DC_RA_B, A_DC_RA_FB, DC_SIZE, adcA_frame in *.
  unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, NM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (NR : 0 < NS /\ NS + 5968 <= 2 ^ 47) by (clear - N0 NM; lia).
  assert (RSTK' : rng RNG (sp - 208) 208) by (eapply rng_sub; [exact RSTK| lia| lia]).
  (* the copy's struct in three short runs; the two long ones hidden *)
  apply dc_cells_split3 in NC. destruct NC as (NH & N7 & NMD & N11 & NTL).
  unfold dc_hdA in NH. unfold dc_midA in NMD. unfold dc_tlA in NTL. hide N7. hide N11.
  (* the shadow reads *)
  unfold shz0 in SZP, SZN. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al NS 5968) in SZN by (clear - N8 N0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZN.
  unfold shadow_of in SZP, SZN, RPVS, RNS, K1, K2, FR |- *. unfold SHB in SZP, SZN, RPVS, RNS, K1, K2, FR |- *.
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
  assert (SPS : 0 <= SVP /\ SVP + 14 <= sp - 208) by (clear - SPB SPL; lia).
  assert (SNS' : 0 <= SVN /\ SVN + 746 <= sp - 208) by (clear - SNB SPL; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  sh_atx ESVP SVP pv (pv + 80) 10. sh_atx ESVP SVP pv (pv + 72) 9. sh_atx ESVN SVN NS (NS + 112) 14.
  sh_atxH ESVN SVN NS (NS + 96) 12 FR.
  sh_atxH ESVN SVN NS (NS + 120) 15 FR.
  hide PVM. hide PPD. hide PDA. hide NPD.
  sh_atx ESVP SVP pv (pv + 64) 8.
  pose proof (munch_refl [(NS + 16, NS + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* add s11,s0,16 ; srl s9,s11,3 ; add s9,s9,s1 ; lbu shadow(NS + 16) ; bnez ; mv a2,a0 ; sd a0 -> pending_buf *)
  zstep. zstep. zstep. sh_atx ESVN SVN NS (NS + 16) 2. sh_rd SZN 2. zstep. zstep. if_false. zstep. zstep.
  (* the memory from here on: its facts for the two continuations *)
  unfold id in N7, N11.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
    assert (RT1 : rt_cellsA M1)
      by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; lia);
    assert (N71 : rw_cells psegs M1 (NS + 176) [CB 2728 (c_b8 c)])
      by (eapply rw_CB_transportA; [exact N7| exact MU| exact WM|]; change (Z.of_nat 2728) with 2728;
          cbn [disjoint_from]; repeat split; try exact I; lia);
    assert (N111 : rw_cells psegs M1 (NS + 3008) [CB 2880 (c_b12 c)])
      by (eapply rw_CB_transportA; [exact N11| exact MU| exact WM|]; change (Z.of_nat 2880) with 2880;
          cbn [disjoint_from]; repeat split; try exact I; lia);
    assert (NCB : rw_cells psegs M1 NS (dc_cells (dc_pbuf c B)))
      by (apply dc_cells_split3; split; [exact NH|]; split; [exact N71|]; split; [exact NMD|];
          split; [exact N111| exact NTL])
  end.
  hide N71. hide N111. hide NCB. clear N7 N11.
  (* ld a0,88(sp) ; lbu a0,0(a0) = shadow(NS + 96) ; ld a1,80(sp) ; bnez a0 ; ld a0 = window ; beqz a0 *)
  zstep. sh_rd SZN 12. zstep. zstep. zstep. if_false. zstep. zstep.
  (* TAILF: + 0x610, the failure path's head, with B in a2 *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAILF : forall a0' : word,
      evtF psegs RNG Q
        (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 2147450880)
                 a0' (Z_to_bv 64 pv) (Z_to_bv 64 B) y13 y14 y15 y16 y17
                 (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (SVP + 10)) (Z_to_bv 64 (NS + 112))
                 (Z_to_bv 64 (SVP + 9)) (Z_to_bv 64 (SVN + 14)) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (SVN + 2))
                 (Z_to_bv 64 (NS + 120)) (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
            F (Z_to_bv 64 (AddrA.f_deflateCopy + 0x610)) fc None M0 (seg_rom psegs)))
  end.
  { intros a0'.
    sh_backH ESVN SVN NS (NS + 96) 12 FR. sh_backH ESVN SVN NS (NS + 120) 15 FR.
    unfold id in NCB.
    destruct (Z.eq_dec B 0) as [B0|B0].
    - (* beqz a2 (taken -> + 0x634) *)
      subst B. zstep. if_true.
    sh_back ESVP SVP pv (pv + 80) 10. sh_back ESVP SVP pv (pv + 72) 9. sh_back ESVN SVN NS (NS + 112) 14.
    sh_back ESVN SVN NS (NS + 16) 2.
      eapply (K2 eq_refl); [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact NCB].
    - zstep. brF_f B9. clear B9.
      (* lbu shadow(pv + 72) ; bnez ; lbu shadow(pv + 80) ; bnez ; ld a3 = zfree ; ld a0 = opaque ; mv a1,a2 ; jalr a3 *)
      sh_rd SZP 9. zstep. zstep. if_false. sh_rd SZP 10. zstep. zstep. if_false. zstep. zstep. zstep. zstep.
      rewrite (ret_pc_even zf) by lia.
    sh_back ESVP SVP pv (pv + 80) 10. sh_back ESVP SVP pv (pv + 72) 9. sh_back ESVN SVN NS (NS + 112) 14.
    sh_back ESVN SVN NS (NS + 16) 2.
      eapply (K1 B0); [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact NCB]. }
  destruct (Z.eq_dec (c_win c) 0) as [W0|W0].
  - rewrite W0. if_true. apply TAILF.
  - brF_f B1. clear B1.
    (* lbu a0,0(s7) = shadow(NS + 112) ; bnez ; ld a0 = prev ; beqz a0 *)
    sh_rd SZN 14. zstep. zstep. if_false. zstep. zstep.
    destruct (Z.eq_dec (c_prv c) 0) as [P0|P0].
    + rewrite P0. if_true. apply TAILF.
    + brF_f B2. clear B2.
      (* ld a0,72(sp) ; lbu a0,0(a0) = shadow(NS + 120) ; bnez ; ld a0 = head ; beqz a0 *)
      zstep. sh_rd SZN 15. zstep. zstep. if_false. zstep. zstep.
      destruct (Z.eq_dec (c_hd c) 0) as [H0|H0].
      * rewrite H0. if_true. apply TAILF.
      * brF_f B3. clear B3.
        (* beqz a2: pending_buf is the NULL one *)
        assert (B0 : B = 0) by (clear - NUL W0 P0 H0; tauto).
        subst B. zstep. if_true. apply TAILF.
Qed.

Lemma adcA_fH_ok : adcA_fH.
Proof.
  unfold adcA_fH.
  intros RNG F fc sp lo pv pd S NS Q m zf opq c j0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
    GEO SGEO FP SFP ST MI FR CZF COP SZP NC SZN ZF ZF2 ZO VR K1 K2.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PPD & LI).
  destruct SGEO as (N0 & N8 & NM & NA & NI & NPV & NPD).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS & WPV & WPD).
  destruct SFP as (RS & RSS & RN & RNS & WS & WN).
  unfold A_DC_RA_FB, A_DC_RA_FH, DC_SIZE, adcA_frame in *.
  unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, NM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (NR : 0 < NS /\ NS + 5968 <= 2 ^ 47) by (clear - N0 NM; lia).
  assert (RSTK' : rng RNG (sp - 208) 208) by (eapply rng_sub; [exact RSTK| lia| lia]).
  (* the copy's struct in three short runs; the two long ones hidden *)
  apply dc_cells_split3 in NC. destruct NC as (NH & N7 & NMD & N11 & NTL).
  unfold dc_hdA in NH. unfold dc_midA in NMD. unfold dc_tlA in NTL. hide N7. hide N11.
  (* the shadow reads *)
  unfold shz0 in SZP, SZN. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al NS 5968) in SZN by (clear - N8 N0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZN.
  unfold shadow_of in SZP, SZN, RPVS, RNS, K1, K2, FR |- *. unfold SHB in SZP, SZN, RPVS, RNS, K1, K2, FR |- *.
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
  assert (SPS : 0 <= SVP /\ SVP + 14 <= sp - 208) by (clear - SPB SPL; lia).
  assert (SNS' : 0 <= SVN /\ SVN + 746 <= sp - 208) by (clear - SNB SPL; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  sh_atx ESVP SVP pv (pv + 80) 10. sh_atx ESVP SVP pv (pv + 72) 9. sh_atx ESVN SVN NS (NS + 112) 14.
  sh_atxH ESVN SVN NS (NS + 120) 15 FR.
  hide PVM. hide PPD. hide PDA. hide NPD.
  sh_atx ESVN SVN NS (NS + 16) 2.
  (* ld a0,72(sp) ; lbu a0,0(a0) = shadow(NS + 120) ; bnez ; ld a1 = head ; beqz a1 *)
  zstep. sh_rd SZN 15. zstep. zstep. if_false. zstep.
  destruct (Z.eq_dec (c_hd c) 0) as [E0|E0].
  - rewrite E0. zstep. if_true.
  sh_back ESVP SVP pv (pv + 80) 10. sh_back ESVP SVP pv (pv + 72) 9. sh_back ESVN SVN NS (NS + 112) 14.
  sh_back ESVN SVN NS (NS + 16) 2.
    eapply (K2 E0).
  - zstep. brF_f B0. clear B0.
    (* lbu a0,0(s6) = shadow(pv + 72) ; bnez ; lbu a0,0(s4) = shadow(pv + 80) ; bnez ; ld zfree ; ld a0 = opaque ;
     jalr *)
    sh_rd SZP 9. zstep. zstep. if_false. sh_rd SZP 10. zstep. zstep. if_false. zstep. zstep. zstep.
    rewrite (ret_pc_even zf) by lia.
  sh_back ESVP SVP pv (pv + 80) 10. sh_back ESVP SVP pv (pv + 72) 9. sh_back ESVN SVN NS (NS + 112) 14.
  sh_back ESVN SVN NS (NS + 16) 2.
    eapply (K1 E0).
Qed.

Lemma adcA_fP_ok : adcA_fP.
Proof.
  unfold adcA_fP.
  intros RNG F fc sp lo pv pd S NS Q m zf opq c j0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
    GEO SGEO FP SFP ST MI FR CZF COP SZP NC SZN ZF ZF2 ZO VR K1 K2.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PPD & LI).
  destruct SGEO as (N0 & N8 & NM & NA & NI & NPV & NPD).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS & WPV & WPD).
  destruct SFP as (RS & RSS & RN & RNS & WS & WN).
  unfold A_DC_RA_FH, A_DC_RA_FP, DC_SIZE, adcA_frame in *.
  unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, NM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (NR : 0 < NS /\ NS + 5968 <= 2 ^ 47) by (clear - N0 NM; lia).
  assert (RSTK' : rng RNG (sp - 208) 208) by (eapply rng_sub; [exact RSTK| lia| lia]).
  (* the copy's struct in three short runs; the two long ones hidden *)
  apply dc_cells_split3 in NC. destruct NC as (NH & N7 & NMD & N11 & NTL).
  unfold dc_hdA in NH. unfold dc_midA in NMD. unfold dc_tlA in NTL. hide N7. hide N11.
  (* the shadow reads *)
  unfold shz0 in SZP, SZN. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al NS 5968) in SZN by (clear - N8 N0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZN.
  unfold shadow_of in SZP, SZN, RPVS, RNS, K1, K2 |- *. unfold SHB in SZP, SZN, RPVS, RNS, K1, K2 |- *.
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
  assert (SPS : 0 <= SVP /\ SVP + 14 <= sp - 208) by (clear - SPB SPL; lia).
  assert (SNS' : 0 <= SVN /\ SVN + 746 <= sp - 208) by (clear - SNB SPL; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  sh_atx ESVP SVP pv (pv + 80) 10. sh_atx ESVP SVP pv (pv + 72) 9. sh_atx ESVN SVN NS (NS + 112) 14.
  hide PVM. hide PPD. hide PDA. hide NPD.
  sh_atx ESVN SVN NS (NS + 16) 2.
  (* lbu a0,0(s7) = shadow(NS + 112) ; bnez ; ld a1 = prev ; beqz a1 *)
  sh_rd SZN 14. zstep. zstep. if_false. zstep.
  destruct (Z.eq_dec (c_prv c) 0) as [E0|E0].
  - rewrite E0. zstep. if_true.
  sh_back ESVP SVP pv (pv + 80) 10. sh_back ESVP SVP pv (pv + 72) 9. sh_back ESVN SVN NS (NS + 112) 14.
  sh_back ESVN SVN NS (NS + 16) 2.
    eapply (K2 E0).
  - zstep. brF_f B0. clear B0.
    (* lbu a0,0(s6) = shadow(pv + 72) ; bnez ; lbu a0,0(s4) = shadow(pv + 80) ; bnez ; ld zfree ; ld a0 = opaque ;
     jalr *)
    sh_rd SZP 9. zstep. zstep. if_false. sh_rd SZP 10. zstep. zstep. if_false. zstep. zstep. zstep.
    rewrite (ret_pc_even zf) by lia.
  sh_back ESVP SVP pv (pv + 80) 10. sh_back ESVP SVP pv (pv + 72) 9. sh_back ESVN SVN NS (NS + 112) 14.
  sh_back ESVN SVN NS (NS + 16) 2.
    eapply (K1 E0).
Qed.

Lemma adcA_fW_ok : adcA_fW.
Proof.
  unfold adcA_fW.
  intros RNG F fc sp lo pv pd S NS Q m zf opq c j0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
    GEO SGEO FP SFP ST MI FR CZF COP SZP NC SZN ZF ZF2 ZO VR K1 K2.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PPD & LI).
  destruct SGEO as (N0 & N8 & NM & NA & NI & NPV & NPD).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS & WPV & WPD).
  destruct SFP as (RS & RSS & RN & RNS & WS & WN).
  unfold A_DC_RA_FP, A_DC_RA_FW, DC_SIZE, adcA_frame in *.
  unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, NM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (NR : 0 < NS /\ NS + 5968 <= 2 ^ 47) by (clear - N0 NM; lia).
  assert (RSTK' : rng RNG (sp - 208) 208) by (eapply rng_sub; [exact RSTK| lia| lia]).
  (* the copy's struct in three short runs; the two long ones hidden *)
  apply dc_cells_split3 in NC. destruct NC as (NH & N7 & NMD & N11 & NTL).
  unfold dc_hdA in NH. unfold dc_midA in NMD. unfold dc_tlA in NTL. hide N7. hide N11.
  (* the shadow reads *)
  unfold shz0 in SZP, SZN. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al NS 5968) in SZN by (clear - N8 N0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZN.
  unfold shadow_of in SZP, SZN, RPVS, RNS, K1, K2, FR |- *. unfold SHB in SZP, SZN, RPVS, RNS, K1, K2, FR |- *.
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
  assert (SPS : 0 <= SVP /\ SVP + 14 <= sp - 208) by (clear - SPB SPL; lia).
  assert (SNS' : 0 <= SVN /\ SVN + 746 <= sp - 208) by (clear - SNB SPL; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  sh_atx ESVP SVP pv (pv + 80) 10. sh_atx ESVP SVP pv (pv + 72) 9. sh_atx ESVN SVN NS (NS + 112) 14.
  sh_atxH ESVN SVN NS (NS + 96) 12 FR.
  hide PVM. hide PPD. hide PDA. hide NPD.
  sh_atx ESVN SVN NS (NS + 16) 2.
  (* ld a0,88(sp) ; lbu a0,0(a0) = shadow(NS + 96) ; bnez ; ld a1 = window ; beqz a1 *)
  zstep. sh_rd SZN 12. zstep. zstep. if_false. zstep.
  destruct (Z.eq_dec (c_win c) 0) as [E0|E0].
  - rewrite E0. zstep. if_true.
  sh_back ESVP SVP pv (pv + 80) 10. sh_back ESVP SVP pv (pv + 72) 9. sh_back ESVN SVN NS (NS + 112) 14.
  sh_back ESVN SVN NS (NS + 16) 2.
    eapply (K2 E0).
  - zstep. brF_f B0. clear B0.
    (* lbu a0,0(s6) = shadow(pv + 72) ; bnez ; lbu a0,0(s4) = shadow(pv + 80) ; bnez ; ld zfree ; ld a0 = opaque ;
     jalr *)
    sh_rd SZP 9. zstep. zstep. if_false. sh_rd SZP 10. zstep. zstep. if_false. zstep. zstep. zstep.
    rewrite (ret_pc_even zf) by lia.
  sh_back ESVP SVP pv (pv + 80) 10. sh_back ESVP SVP pv (pv + 72) 9. sh_back ESVN SVN NS (NS + 112) 14.
  sh_back ESVN SVN NS (NS + 16) 2.
    eapply (K1 E0).
Qed.

Lemma adcA_fS_ok : adcA_fS.
Proof.
  unfold adcA_fS.
  intros RNG F fc sp lo pv pd S NS Q m zf opq
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
    GEO SGEO FP SFP ST MI CZF COP SZP ZF ZF2 ZO K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PPD & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS & WPV & WPD).
  unfold A_DC_RA_FW, A_DC_RA_FS in *.
  unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS, K |- *. unfold SHB in SZP, RPVS, K |- *.
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  assert (SPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
    by (unfold id in ESVP; rewrite ESVP; clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  sh_atx ESVP SVP pv (pv + 80) 10. sh_atx ESVP SVP pv (pv + 72) 9.
  (* lbu shadow(pv + 72) ; bnez ; lbu shadow(pv + 80) ; bnez ; ld a2 = zfree ; ld a0 = opaque ; mv a1,s0 ; jalr a2 *)
  sh_rd SZP 9. zstep. zstep. if_false. sh_rd SZP 10. zstep. zstep. if_false. zstep. zstep. zstep. zstep.
  rewrite (ret_pc_even zf) by lia.
  sh_back ESVP SVP pv (pv + 80) 10. sh_back ESVP SVP pv (pv + 72) 9.
  exact K.
Qed.

Lemma adcA_fret_ok : adcA_fret.
Proof.
  unfold adcA_fret.
  intros RNG F fc sp lo pv pd Q m dst0 j0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI RT FR DSC SZD K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PPD & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS & WPV & WPD).
  unfold A_DC_RA_FS, adcA_frame in *.
  unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PDM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PDR : 0 < pd /\ pd + 112 <= 2 ^ 47) by (clear - PD0 PDM; lia).
  assert (RSTK' : rng RNG (sp - 208) 208) by (eapply rng_sub; [exact RSTK| lia| lia]).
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
  (* ld a0,96(sp) = dest ; add a0,a0,56 ; srl a1 ; add a1,a1,s1 ; lbu shadow(pd + 56) ; beqz (-> + 0x728) ;
     sd zero -> dest->state ; li a0,-4 ; j + 0xd8 *)
  zstep. zstep. zstep. zstep. sh_atx ESVD SVD pd (pd + 56) 7. sh_rd SZD 7. zstep. zstep. if_true. zstep. zstep. zstep.
  (* the 13 restores ; add sp,208 ; ret *)
  do 14 zstep. release_frame FR ST sp. zstep.
  apply evtF_done.
  match goal with |- context [Z_to_bv 64 (?a + 208)] => replace (a + 208) with sp by lia end.
  lazymatch goal with |- _ (MS _ _ _ _ _ ?mm _) =>
    assert (RT1 : rt_cellsA mm)
      by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; lia)
  end.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact DSC].
Qed.

End Walk.
