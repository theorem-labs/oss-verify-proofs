(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require Import A_updwinFS A_iendFS A_iinitFS A_rkKitAS A_icStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Lemma aicA_frame_cb : forall sp (m : word -> option byte) c0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27,
  csize c0 = 8%nat -> aicA_frame sp m c0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
  exists j, aicA_frame sp m (CB 8 j) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27.
Proof.
  intros sp m c0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 CS FR. unfold aicA_frame in *.
  pose proof (rw_cells_merge psegsAS m (sp - 112) [] [c0] _ FR) as M. cbn [app cells_size] in M.
  rewrite CS in M. exists (cells_bytes [c0]). exact M.
Qed.
Lemma mode_chk2 : forall mode, 16180 <= mode <= 16211 ->
  bv_swrap 32 (bv_unsigned (sx32 (Z_to_bv 64 mode)) + 18446744073709535436) = mode - 16180.
Proof.
  intros mode H. unfold sx32. rewrite (unsigned_lit mode) by lia. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
  ZBridge.mlia.
Qed.
Lemma sllw_pow : forall w, 0 <= w <= 23 ->
  bv_swrap 32 (Z.shiftl 1 (bv_unsigned (zx32 (Z_to_bv 64 w)) mod 32)) = 2 ^ w.
Proof.
  intros w H. unfold zx32. rewrite (unsigned_lit w) by lia. rewrite ?Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
  rewrite ?(Z.mod_small w (2^64)) by lia. rewrite ?(Z.mod_small w (2^32)) by lia.
  replace ((w mod 2 ^ 64) mod 32) with w by (rewrite !Z.mod_small by lia; reflexivity).
  rewrite Z.shiftl_1_l.
  assert (P : 0 < 2 ^ w <= 2 ^ 23) by (split; [apply Z.pow_pos_nonneg; lia| apply Z.pow_le_mono_r; lia]).
  rewrite Z.mod_small by lia. lia.
Qed.
Lemma rebaseA_out : forall S C p, p < S + 1384 \/ S + 7156 < p -> rebaseA S C p = p.
Proof.
  intros S C p H. unfold rebaseA.
  destruct (Z.leb_spec (S + 1384) p); destruct (Z.leb_spec p (S + 7156)); cbn [andb]; try reflexivity. lia.
Qed.
Lemma rebaseA_in : forall S C p, S + 1384 <= p <= S + 7156 -> rebaseA S C p = C + (p - (S + 1384)) + 1384.
Proof.
  intros S C p H. unfold rebaseA.
  rewrite (proj2 (Z.leb_le _ _) (proj1 H)), (proj2 (Z.leb_le _ _) (proj2 H)). cbn [andb]. lia.
Qed.
Lemma rebaseA_in2 : forall S C p, S + 1384 <= p <= S + 7156 -> rebaseA S C p = C + 1384 + (p - (S + 1384)).
Proof.
  intros S C p H. unfold rebaseA.
  rewrite (proj2 (Z.leb_le _ _) (proj1 H)), (proj2 (Z.leb_le _ _) (proj2 H)). cbn [andb]. reflexivity.
Qed.
Lemma rebase_dcA_out : forall S C lc dc, lc < S + 1384 \/ S + 7156 < lc -> rebase_dcA S C lc dc = dc.
Proof.
  intros S C lc dc H. unfold rebase_dcA.
  destruct (Z.leb_spec (S + 1384) lc); destruct (Z.leb_spec lc (S + 7156)); cbn [andb]; try reflexivity. lia.
Qed.
Lemma rebase_dcA_in : forall S C lc dc, S + 1384 <= lc <= S + 7156 ->
  rebase_dcA S C lc dc = C + 1384 - (S + 1384) + dc.
Proof.
  intros S C lc dc H. unfold rebase_dcA.
  rewrite (proj2 (Z.leb_le _ _) (proj1 H)), (proj2 (Z.leb_le _ _) (proj2 H)). cbn [andb]. lia.
Qed.
Lemma rebase_dcA_same : forall S C lc dc,
  (S + 1384 <= lc <= S + 7156 <-> S + 1384 <= dc <= S + 7156) -> rebase_dcA S C lc dc = rebaseA S C dc.
Proof.
  intros S C lc dc H. unfold rebase_dcA, rebaseA.
  destruct (Z.leb_spec (S + 1384) lc); destruct (Z.leb_spec lc (S + 7156));
    destruct (Z.leb_spec (S + 1384) dc); destruct (Z.leb_spec dc (S + 7156)); cbn [andb]; try reflexivity; lia.
Qed.
Local Ltac ic_ret FR ST sp := do 15 zstep; release_frame FR ST sp; zstep; apply evtF_done.
Section Walk.
Context {rc : runConstT}.
Lemma aicA_ftail : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd rcv : Z)
    (Q : machine_state -> Prop) (m : word -> option byte)
    (j0 j56 : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (y1 y3 y4 y5 y6 y7 y9 y11 y13 y14 y15 y16 y17 y18 y19 y20 y21 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  aicA_geo sp lo pv pd -> aicA_fp RNG sp pv pd ->
  stk psegsAS m lo (sp - 112) -> mem_inv psegsAS m ->
  aicA_frame sp m (CB 8 j0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
  rw_cells psegsAS m (pd + 56) [CB 8 j56] -> shz0 psegsAS m pd 112 ->
  aicA_fail_post Q F fc sp lo pd m rcv x1 y3 y4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
  evtF psegsAS RNG Q
    (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 0) y9 (Z_to_bv 64 pd) y11 (Z_to_bv 64 rcv)
             y13 y14 y15 y16 y17 y18 y19 y20 y21 (Z_to_bv 64 SHB) y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 (AddrAS.f_inflateCopy + 0x1f4)) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG F fc sp lo pv pd rcv Q m j0 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y9 y11 y13 y14 y15 y16 y17 y18 y19 y20 y21 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR D56 SZD K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PDV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS).
  unfold aicA_frame, aicA_fail_post, aicA_ret in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PDM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZD. rewrite (nshz_al pd 112) in SZD by (clear - PD0 PD8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZD.
  unfold shadow_of in SZD, RPDS |- *. unfold SHB in SZD, RPDS |- *.
  assert (SVDB : 2147450880 <= Z.shiftr pd 3 + 2147450880 /\ Z.shiftr pd 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PD0 PDM; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVD := Z.shiftr pd 3 + 2147450880) in *.
  assert (ESVD : id (SVD = Z.shiftr pd 3 + 2147450880)) by reflexivity. clearbody SVD.
  pose proof (munch_refl [(pd + 56, pd + 64)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  zstep. zstep. zstep. sh_atx ESVD SVD pd (pd + 56) 7. sh_rd SZD 7. zstep. zstep. if_false. zstep. zstep.
  ic_ret FR ST sp.
  replace (sp - 112 + 112) with sp by lia.
  eapply K; [exact MU | exact WM | exact MI | exact ST | exact D56].
Qed.
Lemma aicA_zf_ok : aicA_zf.
Proof.
  unfold aicA_zf.
  intros RNG F fc sp lo pv pd Q m j0 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR D56 SZD K.
  pose proof FP as (RIMG & _).
  unfold A_IC_RA_ZF.
  zstep. zstep. zstep. zstep.
  eapply (aicA_ftail RNG F fc sp lo pv pd (-4) Q m j0 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27); eassumption.
Qed.
Lemma aicA_za0_ok : aicA_za0.
Proof.
  unfold aicA_za0.
  intros RNG F fc sp lo pv pd Q m j0 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR D56 SZD K.
  pose proof FP as (RIMG & _).
  unfold A_IC_RA_ZA.
  zstep. zstep. if_true. zstep. zstep. zstep.
  eapply (aicA_ftail RNG F fc sp lo pv pd (-4) Q m j0 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27); eassumption.
Qed.
Lemma aicA_mc1_ok : aicA_mc1.
Proof.
  unfold aicA_mc1.
  intros RNG F fc sp S C Q m
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 K.
  unfold A_IC_RA_M1, A_IC_RA_M2, A_MEMCPY in *.
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.
Lemma aicA_zwW_ok : aicA_zwW.
Proof.
  unfold aicA_zwW.
  intros RNG F fc sp pv pd W' Q m
    y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y25 y26 y27 y28 y29 y30 y31
    W0 K.
  unfold A_IC_RA_ZW, A_IC_RA_M1, A_MEMCPY in *.
  zstep. zstep. zstep. zstep. brF_t K0. clear K0. zstep. zstep. exact K.
Qed.
Lemma aicA_zw0_ok : aicA_zw0.
Proof.
  unfold aicA_zw0.
  intros RNG F fc sp lo pv pd C zfh opq Q m
    y1 y3 y4 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 y20 y22 y23 y24 y26 y28 y29 y30 y31
    GEO FP ST MI ZS SZP ZF ZFE ZO C0 K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & _).
  destruct FP as (RIMG & RSTK & RPV & RPVS & _).
  unfold A_IC_RA_ZW, A_IC_RA_ZF in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS |- *. unfold SHB in SZP, RPVS |- *.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PV0 PVM; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  sh_atx ESVP SVP pv (pv + 72) 9. sh_atx ESVP SVP pv (pv + 80) 10.
  zstep. zstep. zstep. zstep. if_false.
  sh_rd SZP 9. zstep. zstep. if_false. sh_rd SZP 10. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep.
  replace (ret_pc (Z_to_bv 64 zfh)) with (Z_to_bv 64 zfh) by (symmetry; apply ret_pc_even; [lia| exact ZFE]).
  replace (SVP + 9) with (Z.shiftr (pv + 72) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
  replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
  exact K.
Qed.
Lemma aicA_mc3_ok : aicA_mc3.
Proof.
  unfold aicA_mc3.
  intros RNG F fc sp lo pv pd C W' Q m j0 j88 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP BC ST MI FR C88 SZC D56 SZD WR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PDV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS).
  destruct BC as (C0 & C8 & CM & CI & CLO & CPV & CPD & RC & RCS).
  unfold A_IC_RA_M3, aicA_frame, aicA_ret in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PDM, CM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZC, SZD. rewrite (nshz_al C 7176) in SZC by (clear - C0 C8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al pd 112) in SZD by (clear - PD0 PD8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (7176 / 8)) with 897%nat in SZC. change (Z.to_nat (112 / 8)) with 14%nat in SZD.
  unfold shadow_of in SZC, SZD, RCS, RPDS |- *. unfold SHB in SZC, SZD, RCS, RPDS |- *.
  change (7176 / 8) with 897 in RCS.
  assert (SVCB : 2147450880 <= Z.shiftr C 3 + 2147450880 /\ Z.shiftr C 3 + 2147450880 + 897 <= 17594333495296)
    by (clear - C0 CM; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVDB : 2147450880 <= Z.shiftr pd 3 + 2147450880 /\ Z.shiftr pd 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PD0 PDM; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVC := Z.shiftr C 3 + 2147450880) in *.
  assert (ESVC : id (SVC = Z.shiftr C 3 + 2147450880)) by reflexivity. clearbody SVC.
  set (SVD := Z.shiftr pd 3 + 2147450880) in *.
  assert (ESVD : id (SVD = Z.shiftr pd 3 + 2147450880)) by reflexivity. clearbody SVD.
  pose proof (munch_refl [(C + 88, C + 96); (pd + 56, pd + 64)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  zstep. zstep. zstep. zstep. sh_atx ESVC SVC C (C + 88) 11. sh_rd SZC 11. zstep. zstep. if_false. zstep. zstep.
  zstep. zstep. zstep. sh_atx ESVD SVD pd (pd + 56) 7. sh_rd SZD 7. zstep. zstep. if_false. zstep. zstep.
  ic_ret FR ST sp.
  replace (sp - 112 + 112) with sp by lia.
  eapply K; [exact MU | exact WM | exact MI | exact ST | exact C88 | exact D56].
Qed.
Lemma aicA_enter_ok : aicA_enter.
Proof.
  unfold aicA_enter.
  intros RNG F fc sp lo pv pd S Q m zah zfh opq mode
    x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP BS ST MI RT ZS SZP SS SZS ZA ZAE ZF ZO MR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PDV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS).
  destruct BS as (S0 & S8 & SM & SI & SLO & SPV & SPD & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in GOT, SHV.
  unfold A_IC, A_IC_RA_ZA, aicA_frame in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, PDM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (PDR : 0 < pd /\ pd + 112 <= 2 ^ 47) by (clear - PD0 PDM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 7176) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS, SHV |- *.
  change (7176 / 8) with 897 in RSS.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PV0 PVM; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (clear - S0 SM; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  pose proof (munch_refl [(sp - 112, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  zstep. carve_frame 112%nat ST.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. brF_f K0. clear K0.
  zstep. zstep. zstep. zstep. zstep. brF_f K1. clear K1.
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8. zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9. zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7. zstep. zstep. if_false. zstep. zstep. brF_f K4. clear K4.
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f K5. clear K5.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
  zstep. zstep. zstep. zstep. rewrite (mode_chk2 mode) by lia.
  zstep. zstep. brF_f_by K6 ltac:(Z.div_mod_to_equations; lia). clear K6.
  sh_rd SZP 7. zstep. zstep. if_false. sh_rd SZP 8. zstep. zstep. if_false. zstep.
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false.
  do 9 zstep. rewrite ret_pc_even by lia.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (SZP1 : shz0 psegsAS mm pv 112) end.
  { unfold shz0; rewrite (nshz_al pv 112) by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
    change (Z.to_nat (112 / 8)) with 14%nat.
    unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP. }
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (SZS1 : shz0 psegsAS mm S 7176) end.
  { unfold shz0; rewrite (nshz_al S 7176) by (clear - S0 S8; Z.div_mod_to_equations; lia).
    change (Z.to_nat (7176 / 8)) with 897%nat.
    unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS. }
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA mm) end.
  { apply (rt_cellsA_eq_on m _ RT); intros x Hx; apply MU; cbn [outside]; repeat split; try exact I; lia. }
  replace (SVP + 8) with (Z.shiftr (pv + 64) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv);
        [exact PV8 | clear - PV0; lia | exact E' | clear - PV0; lia | clear - PV0; lia]).
  replace (SVP + 9) with (Z.shiftr (pv + 72) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv);
        [exact PV8 | clear - PV0; lia | exact E' | clear - PV0; lia | clear - PV0; lia]).
  replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv);
        [exact PV8 | clear - PV0; lia | exact E' | clear - PV0; lia | clear - PV0; lia]).
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1 | exact SS
            | exact SZS1].
Qed.
Lemma aicA_zaC_ok : aicA_zaC.
Proof.
  unfold aicA_zaC.
  intros RNG F fc sp C Q m
    y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 C0 K.
  unfold A_IC_RA_ZA, A_IC_RA_MS, A_MEMSET in *.
  zstep. zstep. brF_f K0. clear K0. zstep. zstep. zstep. zstep. exact K.
Qed.
Lemma aicA_ms_ok : aicA_ms.
Proof.
  unfold aicA_ms.
  intros RNG F fc sp lo pv pd S W wbits zah opq Q m
    y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31
    GEO FP BS ST MI ZAC OPC SZP W88 SZS WR ZA ZAE ZO WB K0 KW.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PDV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS).
  destruct BS as (S0 & S8 & SM & SI & SLO & SPV & SPD & RS & RSS).
  unfold A_IC_RA_MS, A_IC_RA_ZW, A_IC_RA_M1, A_MEMCPY in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, PDM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 7176) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS |- *.
  change (7176 / 8) with 897 in RSS.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PV0 PVM; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (clear - S0 SM; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  sh_atx ESVP SVP pv (pv + 64) 8. sh_atx ESVP SVP pv (pv + 80) 10.
  destruct (Z.eq_dec W 0) as [W0|W0]; [clear WB| destruct (WB W0) as (WBC & WBR); clear WB].
  all:
       zstep; zstep; zstep; sh_atx ESVS SVS S (S + 88) 11; sh_rd SZS 11; zstep; zstep; if_false;
       zstep; zstep.
  -
    subst W. if_true. do 6 zstep.
    replace (SVS + 11) with (Z.shiftr (S + 88) 3 + 2147450880)
      by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; apply (shb_off S); [lia | lia | exact E' | lia | lia]).
    replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880)
      by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
    eapply K0; reflexivity.
  -
    brF_f K1. clear K1.
    sh_rd SZP 8. zstep. zstep. if_false. sh_rd SZP 10. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 68) 8. sh_rd SZS 8. zstep. rewrite ?(sxb_small 0) by lia.
    zstep. zstep. zstep. if_false.
    zstep. zstep. zstep. rewrite (sllw_pow wbits) by lia.
    zstep. zstep. zstep. rewrite ret_pc_even by lia.
    replace (SVS + 11) with (Z.shiftr (S + 88) 3 + 2147450880)
      by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; apply (shb_off S); [lia | lia | exact E' | lia | lia]).
    replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880)
      by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
    eapply KW; exact W0.
Qed.
End Walk.
