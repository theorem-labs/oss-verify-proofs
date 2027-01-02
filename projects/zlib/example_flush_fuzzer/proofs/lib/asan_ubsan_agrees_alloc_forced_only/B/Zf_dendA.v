(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_ubsan_halts_any_exit/U1B/InfB_w7top.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 for the binaries of zlib/example_flush_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe HarnessSmall ZApiInst DeflateTaintRel ZTaint BoundPat.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import ZApi ZInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA Z_zrdA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BoundPat.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require DeflPat2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_dend2A Zf_iface.

Section DENDF.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
Hypothesis FREE : free_contract RT.

Local Ltac walk_cps W c Hc Sg MST := to_cps RT AF W c Hc Sg MST.

Local Transparent the_zapi.

Theorem deflateEnd_proofF : forall R : zrepsA,
  (forall m S ch ds, Zlib_iface.zr_dA R m S ch ds ->
     exists L sa, ch = dchunks L /\ dl_S L = S /\ DREPq haI bsegs m L sa (dz_z ds) /\ DREL sa ds /\ DeflPat2.PATG2 sa /\ zstrm_okP (dz_z ds)) ->
  deflateEnd_cpsF RT R.
Proof.
  intros R RD. unfold deflateEnd_cpsF.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S As Aw Ap Ah Ab base ds ni ai ti no ao to p1 p2 lo.
  intros FDO MST -> -> PUB ZR LV SOK ENV CRED. intros T c Hc Hk.
  destruct (RD _ _ _ _ ZR) as (L & sa & EQ & ES & DQ & DR & PT & ZP). clear ZR.
  cbv [d_chunks dchunks z_dpend z_dhead z_dprev z_dwin z_dstate the_zapi zinst] in EQ, LV. injection EQ as EAb EAh EAp EAw EAs. subst Ab Ah Ap Aw As.
  assert (DE : d_end za ds <> Z_STREAM_ERROR).
  { cbv [d_end the_zapi zinst]. destruct (DREL_facts _ _ DR) as (_ & _ & _ & CL).
    assert (E : ds_status sa = ds_status (dz_s ds)) by (change (ds_status (clean sa) = ds_status (clean (dz_s ds))); rewrite CL; reflexivity).
    unfold dend_rc, deflateStateCheck. rewrite <- E.
    destruct (DeflPat2.pg2_st sa PT) as [ES0|[ES0|ES0]]; rewrite ES0; cbv; discriminate. }
  assert (ERC' : d_end za ds = (if ds_status sa =? BUSY_STATE then Z_DATA_ERROR else ZIface.Z_OK) /\ deflateStateCheck sa = false).
  { cbv [d_end the_zapi zinst] in DE |- *. destruct (dend_rc_ok2 sa ds DR DE) as (CHK & E). split; [exact E| exact CHK]. }
  destruct ERC' as [ERC CHK].
  assert (STAT : ds_status sa = 42 \/ ds_status sa = 57 \/ ds_status sa = 69 \/ ds_status sa = 73 \/ ds_status sa = 91 \/ ds_status sa = 103 \/ ds_status sa = 113 \/ ds_status sa = 666).
  { pose proof (state_check_cases sa CHK) as CS. cbv zeta in CS. lia. }
  clear CHK DE DR RD.
  destruct DQ as ((p3 & resv & ZQ) & DSTm). destruct ENV as (ART0 & MI0 & ST0 & LOW & LOR & SPT & SPA & SP0 & FRM).
  destruct SOK as (S8 & (f & k & INf & Hf1 & Hf2) & ACC). unfold ZS_SIZEOF in Hf2, ACC. unfold ZA_STACK in LOR.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (st_lay _ _ _ _ _ _ DSTm) as LAY. pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof (af_frames_range RT AF Σ m f k ART0 INf) as (FR0 & FR1 & _ & _). pose proof (fs_size_nonneg k) as FSZ.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (rewrite LV; cbn; do 4 right; left; reflexivity).
  pose proof (af_live_range RT AF Σ m (dl_As L) 5968 ART0 INs) as (_ & AsR & _).
  assert (G_LO : lo + 0x20000 <= sp_) by (unfold STACK_WIN in *; lia).
  assert (G_LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in *; lia).
  assert (G_SPH : sp_ + 16 <= 2^47) by (unfold USTACK_TOP in SPT; lia).
  assert (G_SLO : S + 112 <= lo) by (unfold STACK_WIN in *; lia).
  assert (G_AsLO : dl_As L + 5968 <= lo) by (unfold STACK_WIN in *; lia).

  assert (CELLS : rw_cells bsegs m S (strm_cells (dz_z ds) p1 p2 p3 resv ni ai ti no ao to (dl_As L))).
  { unfold strm_cells. apply (rw_cells_app m S). split; [exact PUB|]. cbn [cells_size csize Nat.add zs_pub]. rewrite <- ES. exact ZQ. }
  assert (ZS : zsh bsegs m S 14) by (apply (zsh_of_acc m S 14 S8); [lia| lia| exact ACC]).
  destruct (st_A _ _ _ _ _ _ DSTm) as (h1 & h2 & h3 & h4 & h5 & GA).

  pose proof (dend_w1a RT AF sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa (dz_z ds) p1 p2 p3 resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO STAT
                Σ ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 t3 t4 t5 t6 F fc m h1 h2 h3 h4 h5
                ST0 (af_client_consts RT AF Σ m ART0) MI0 ART0 LOW INs CELLS ZS GA) as W.
  rewrite <- ESP in W. unfold e_deflateEnd in Hc. change 548844 with ZA_DEFLATE_END in Hc.
  walk_cps W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & -> & MU1 & WM1 & MI1 & ST1 & FR1' & CELLS1 & ZS1 & GA1) & Hc1'). clear Hc1.
  pose proof (dend_w1j sp_ S gp (wz TP_A) s7 s8 s9 s10 s11 sa STAT ra t0 t1 t2 a4 a5 a6 a7 s2 s6 t3 t4 t5 t6 F fc m1 MI1) as W.
  walk_cps W c1 Hc1' Σ MST. intros c2 Hc2.
  destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (x13 & x14 & ->) & Hc2'). clear Hc2.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  pose proof (dend_w1b RT AF sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa (dz_z ds) p1 p2 p3 resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO STAT
                Σ ra t0 t1 t2 x13 x14 a5 a6 a7 s2 s6 t3 t4 t5 t6 F fc m1 h1 h2 h3 h4 h5 MI1 ART1 INs CELLS1 ZS1 GA1) as W.
  walk_cps W c2 Hc2' Σ MST. intros c3 Hc3.
  destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (x13b & ->) & Hc3'). clear Hc3.

  set (FRC := dend_saved s6 s5 s4 s3 s2 s1 s0 ra) in FR1'.
  set (SC := strm_cells (dz_z ds) p1 p2 p3 resv ni ai ti no ao to (dl_As L)) in *.
  set (AC := dsA_cells L sa h1 h2 h3 h4 h5) in *.
  assert (EU64 : bv_unsigned (wz (sp_ + -64)) = sp_ + -64) by (apply unsigned_lit; lia).
  assert (SH14 : shad S + 14 <= shad (f + fs_size k)).
  { rewrite <- (shad_add8 S 14 S8). apply shad_mono. lia. }
  pose proof (shad_mono f S Hf1) as SHf.
  assert (KEEPT : forall live' (ma mb : mem), rt_pres live' (rt_frames RT Σ) (sp_ + -64) ma mb ->
    (rw_cells bsegs ma (sp_ + -64) FRC -> rw_cells bsegs mb (sp_ + -64) FRC)
    /\ (rw_cells bsegs ma S SC -> rw_cells bsegs mb S SC)
    /\ (zsh bsegs ma S 14 -> zsh bsegs mb S 14)
    /\ (In (dl_As L, 5968) live' -> rw_cells bsegs ma (dl_As L) AC -> rw_cells bsegs mb (dl_As L) AC)).
  { intros live' ma mb PR. split; [| split; [| split]].
    - intros H. apply (rw_cells_agree bsegs ma mb _ _ H). apply (agree_iv_of_pw _ ma mb _ _ PR); [lia| |].
      + subst FRC. unfold dend_saved. cbn [cells_size csize Nat.add]. lia.
      + intros x Hx. left. subst FRC. unfold dend_saved in Hx. cbn [cells_size csize Nat.add] in Hx. unfold USTACK_TOP. lia.
    - intros H. apply (rw_cells_agree bsegs ma mb _ _ H). apply (agree_iv_of_pw _ ma mb _ _ PR); [lia| |].
      + subst SC. unfold strm_cells, zs_pub. cbn [cells_size csize Nat.add app]. lia.
      + intros x Hx. subst SC. unfold strm_cells, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
        right; right; right; left. exists f, k. split; [exact INf| lia].
    - intros H. apply (zsh_agree bsegs ma mb S 14 H). intros a Ha. apply PR. unfold wa. rewrite unsigned_lit by (unfold shad, SHB in *; lia).
      right; right; right; right. exists f, k. split; [exact INf|]. change (Z.of_nat 14) with 14 in Ha. lia.
    - intros HIN H. apply (rw_cells_agree bsegs ma mb _ _ H). apply (agree_iv_of_pw _ ma mb _ _ PR); [lia| |].
      + subst AC. unfold dsA_cells. cbn [cells_size csize Nat.add]. lia.
      + intros x Hx. subst AC. unfold dsA_cells in Hx. cbn [cells_size csize Nat.add] in Hx. right; right; left. exists (dl_As L), 5968. split; [exact HIN| lia]. }

  eapply (cps_realizes bsegs _ _ T c3).
  { apply (FREE Σ PMc (wz DEND_RA1) (wz (sp_ + -64)) gp (wz TP_A) t0 t1 t2 (wz (S + 56)) (wz (S + 72)) (wz (dl_Ab L)) (wz (dl_Ab L)) (wz ZA_ZCFREE) x13b x14 a5 a6 a7
             (wz (S + 80)) (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (ds_status sa)) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1
             (dl_Ab L) 65536 lo FDO MST).
    - rewrite LV. cbn. left. reflexivity.
    - reflexivity.
    - reflexivity.
    - exact ART1.
    - exact MI1.
    - unfold call_ok. rewrite EU64. split; [exact ST1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold DEND_RA1; lia). unfold DEND_RA1, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).     }
  { exact Hc3'. }
  clear Hc3'. intros c4 (Σ1 & v1 & Hc4 & LV1 & FRS1 & SP1 & CR1).
  destruct (ASTA_unpack RT Σ1 _ _ c4 Hc4) as (ms4 & (m2 & RS4 & (ART2 & MI2 & ST2) & PRES2) & Hc4'). clear Hc4.
  destruct RS4 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & ->).
  rewrite EU64 in ST2, PRES2.
  rewrite LV in LV1. rewrite (live_remove_hd (dl_Ab L) 65536) in LV1 by (exact (xf_live_nodup RT AXF Σ m [] (dl_Ab L) 65536 _ ART0 LV)).
  destruct (KEEPT _ m1 m2 PRES2) as (K1 & K2 & K3 & K4).
  pose proof (K1 FR1') as FR2. pose proof (K2 CELLS1) as CELLS2. pose proof (K3 ZS1) as ZS2.
  pose proof (K4 ltac:(rewrite LV1; cbn; do 3 right; left; reflexivity) GA1) as GA2. clear K1 K2 K3 K4 FR1' CELLS1 ZS1 GA1.
  assert (INs1 : In (dl_As L, 5968) (rt_live RT Σ1)) by (rewrite LV1; cbn; do 3 right; left; reflexivity).

  pose proof (dend_w2 RT AF sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa (dz_z ds) p1 p2 p3 resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO STAT
                Σ1 u0 u1 u2 v1 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F2 fc2 m2 h1 h2 h3 h4 h5 MI2 ART2 INs1 CELLS2 ZS2 GA2) as W.
  walk_cps W c4 Hc4' Σ1 MST. intros c5 Hc5.
  destruct (ASTA_unpack RT Σ1 _ _ c5 Hc5) as (ms5 & (x13c & ->) & Hc5'). clear Hc5 Hc4'.
  eapply (cps_realizes bsegs _ _ T c5).
  { apply (FREE Σ1 PMc (wz DEND_RA2) (wz (sp_ + -64)) gp (wz TP_A) u0 u1 u2 (wz (S + 56)) (wz (S + 72)) (wz (dl_Ah L)) (wz (dl_Ah L)) (wz ZA_ZCFREE) x13c b4 b5 b6 b7
             (wz (S + 80)) (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (ds_status sa)) s7 s8 s9 s10 s11 u3 u4 u5 u6 F2 fc2 m2
             (dl_Ah L) 65536 lo FDO MST).
    - rewrite LV1. cbn. left. reflexivity.
    - reflexivity.
    - reflexivity.
    - exact ART2.
    - exact MI2.
    - unfold call_ok. rewrite EU64, SP1. split; [exact ST2|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold DEND_RA2; lia). unfold DEND_RA2, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).     }
  { exact Hc5'. }
  clear Hc5'. intros c6 (Σ2 & v2 & Hc6 & LV2 & FRS2 & SP2 & CR2).
  destruct (ASTA_unpack RT Σ2 _ _ c6 Hc6) as (ms6 & (m3 & RS6 & (ART3 & MI3 & ST3) & PRES3) & Hc6'). clear Hc6.
  destruct RS6 as (v0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F3 & fc3 & ->).
  rewrite EU64 in ST3, PRES3. rewrite FRS1 in PRES3. rewrite FRS1 in FRS2. rewrite SP1 in SP2. rewrite CR1 in CR2.
  rewrite LV1 in LV2. rewrite (live_remove_hd (dl_Ah L) 65536) in LV2 by (exact (xf_live_nodup RT AXF Σ1 m2 [] (dl_Ah L) 65536 _ ART2 LV1)).
  destruct (KEEPT _ m2 m3 PRES3) as (K1 & K2 & K3 & K4).
  pose proof (K1 FR2) as FR3. pose proof (K2 CELLS2) as CELLS3. pose proof (K3 ZS2) as ZS3.
  pose proof (K4 ltac:(rewrite LV2; cbn; do 2 right; left; reflexivity) GA2) as GA3. clear K1 K2 K3 K4 FR2 CELLS2 ZS2 GA2.
  assert (INs2 : In (dl_As L, 5968) (rt_live RT Σ2)) by (rewrite LV2; cbn; do 2 right; left; reflexivity).

  pose proof (dend_w3 RT AF sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa (dz_z ds) p1 p2 p3 resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO STAT
                Σ2 v0 w1 w2 v2 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 F3 fc3 m3 h1 h2 h3 h4 h5 MI3 ART3 INs2 CELLS3 ZS3 GA3) as W.
  walk_cps W c6 Hc6' Σ2 MST. intros c7 Hc7.
  destruct (ASTA_unpack RT Σ2 _ _ c7 Hc7) as (ms7 & (x13d & ->) & Hc7'). clear Hc7 Hc6'.
  eapply (cps_realizes bsegs _ _ T c7).
  { apply (FREE Σ2 PMc (wz DEND_RA3) (wz (sp_ + -64)) gp (wz TP_A) v0 w1 w2 (wz (S + 56)) (wz (S + 72)) (wz (dl_Ap L)) (wz (dl_Ap L)) (wz ZA_ZCFREE) x13d d4 d5 d6 d7
             (wz (S + 80)) (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (ds_status sa)) s7 s8 s9 s10 s11 w3 w4 w5 w6 F3 fc3 m3
             (dl_Ap L) 65536 lo FDO MST).
    - rewrite LV2. cbn. left. reflexivity.
    - reflexivity.
    - reflexivity.
    - exact ART3.
    - exact MI3.
    - unfold call_ok. rewrite EU64, SP2. split; [exact ST3|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold DEND_RA3; lia). unfold DEND_RA3, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).     }
  { exact Hc7'. }
  clear Hc7'. intros c8 (Σ3 & v3 & Hc8 & LV3 & FRS3 & SP3 & CR3).
  destruct (ASTA_unpack RT Σ3 _ _ c8 Hc8) as (ms8 & (m4 & RS8 & (ART4 & MI4 & ST4) & PRES4) & Hc8'). clear Hc8.
  destruct RS8 as (y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & F4 & fc4 & ->).
  rewrite EU64 in ST4, PRES4. rewrite FRS2 in PRES4. rewrite FRS2 in FRS3. rewrite SP2 in SP3. rewrite CR2 in CR3.
  rewrite LV2 in LV3. rewrite (live_remove_hd (dl_Ap L) 65536) in LV3 by (exact (xf_live_nodup RT AXF Σ2 m3 [] (dl_Ap L) 65536 _ ART3 LV2)).
  destruct (KEEPT _ m3 m4 PRES4) as (K1 & K2 & K3 & K4).
  pose proof (K1 FR3) as FR4. pose proof (K2 CELLS3) as CELLS4. pose proof (K3 ZS3) as ZS4.
  pose proof (K4 ltac:(rewrite LV3; cbn; right; left; reflexivity) GA3) as GA4. clear K1 K2 K3 K4 FR3 CELLS3 ZS3 GA3.
  assert (INs3 : In (dl_As L, 5968) (rt_live RT Σ3)) by (rewrite LV3; cbn; right; left; reflexivity).

  pose proof (dend_w4 RT AF sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa (dz_z ds) p1 p2 p3 resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO STAT
                Σ3 y0 y1 y2 v3 e1 e2 e3 e4 e5 e6 e7 y3 y4 y5 y6 F4 fc4 m4 h1 h2 h3 h4 h5 MI4 ART4 INs3 CELLS4 ZS4 GA4) as W.
  walk_cps W c8 Hc8' Σ3 MST. intros c9 Hc9.
  destruct (ASTA_unpack RT Σ3 _ _ c9 Hc9) as (ms9 & (x13e & ->) & Hc9'). clear Hc9 Hc8'.
  eapply (cps_realizes bsegs _ _ T c9).
  { apply (FREE Σ3 PMc (wz DEND_RA4) (wz (sp_ + -64)) gp (wz TP_A) y0 y1 y2 (wz (S + 56)) (wz (S + 72)) (wz (dl_Aw L)) (wz (dl_Aw L)) (wz ZA_ZCFREE) x13e e4 e5 e6 e7
             (wz (S + 80)) (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (ds_status sa)) s7 s8 s9 s10 s11 y3 y4 y5 y6 F4 fc4 m4
             (dl_Aw L) 65536 lo FDO MST).
    - rewrite LV3. cbn. left. reflexivity.
    - reflexivity.
    - reflexivity.
    - exact ART4.
    - exact MI4.
    - unfold call_ok. rewrite EU64, SP3. split; [exact ST4|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold DEND_RA4; lia). unfold DEND_RA4, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).     }
  { exact Hc9'. }
  clear Hc9'. intros c10 (Σ4 & v4 & Hc10 & LV4 & FRS4 & SP4 & CR4).
  destruct (ASTA_unpack RT Σ4 _ _ c10 Hc10) as (ms10 & (m5 & RS10 & (ART5 & MI5 & ST5) & PRES5) & Hc10'). clear Hc10.
  destruct RS10 as (z0 & z1 & z2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & z3 & z4 & z5 & z6 & F5 & fc5 & ->).
  rewrite EU64 in ST5, PRES5. rewrite FRS3 in PRES5. rewrite FRS3 in FRS4. rewrite SP3 in SP4. rewrite CR3 in CR4.
  rewrite LV3 in LV4. rewrite (live_remove_hd (dl_Aw L) 65536) in LV4 by (exact (xf_live_nodup RT AXF Σ3 m4 [] (dl_Aw L) 65536 _ ART4 LV3)).
  destruct (KEEPT _ m4 m5 PRES5) as (K1 & K2 & K3 & K4).
  pose proof (K1 FR4) as FR5. pose proof (K2 CELLS4) as CELLS5. pose proof (K3 ZS4) as ZS5.
  pose proof (K4 ltac:(rewrite LV4; cbn; left; reflexivity) GA4) as GA5. clear K1 K2 K3 K4 FR4 CELLS4 ZS4 GA4.
  assert (INs4 : In (dl_As L, 5968) (rt_live RT Σ4)) by (rewrite LV4; cbn; left; reflexivity).

  pose proof (dend_w5 sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa (dz_z ds) p1 p2 p3 resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO
                z0 z1 z2 v4 g1 g2 g3 g4 g5 g6 g7 z3 z4 z5 z6 F5 fc5 m5 MI5 CELLS5 ZS5) as W.
  walk_cps W c10 Hc10' Σ4 MST. intros c11 Hc11.
  destruct (ASTA_unpack RT Σ4 _ _ c11 Hc11) as (ms11 & (x11f & -> & _) & Hc11'). clear Hc11 Hc10'.
  eapply (cps_realizes bsegs _ _ T c11).
  { apply (FREE Σ4 PMc (wz DEND_RA5) (wz (sp_ + -64)) gp (wz TP_A) z0 z1 z2 (wz (S + 56)) (wz (S + 72)) (wz (dl_As L)) (wz (dl_As L)) (wz ZA_ZCFREE) g3 g4 g5 g6 g7
             (wz (S + 80)) (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (ds_status sa)) s7 s8 s9 s10 s11 z3 z4 z5 z6 F5 fc5 m5
             (dl_As L) 5968 lo FDO MST).
    - exact INs4.
    - reflexivity.
    - reflexivity.
    - exact ART5.
    - exact MI5.
    - unfold call_ok. rewrite EU64, SP4. split; [exact ST5|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold DEND_RA5; lia). unfold DEND_RA5, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).     }
  { exact Hc11'. }
  clear Hc11'. intros c12 (Σ5 & v5 & Hc12 & LV5 & FRS5 & SP5 & CR5).
  destruct (ASTA_unpack RT Σ5 _ _ c12 Hc12) as (ms12 & (m6 & RS12 & (ART6 & MI6 & ST6) & PRES6) & Hc12'). clear Hc12.
  destruct RS12 as (q0 & q1 & q2 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & q3 & q4 & q5 & q6 & F6 & fc6 & ->).
  rewrite EU64 in ST6, PRES6. rewrite FRS4 in PRES6. rewrite FRS4 in FRS5. rewrite SP4 in SP5. rewrite CR4 in CR5.
  rewrite LV4 in LV5. rewrite (live_remove_hd (dl_As L) 5968) in LV5 by (exact (xf_live_nodup RT AXF Σ4 m5 [] (dl_As L) 5968 _ ART5 LV4)).
  destruct (KEEPT _ m5 m6 PRES6) as (K1 & K2 & K3 & _).
  pose proof (K1 FR5) as FR6. pose proof (K2 CELLS5) as CELLS6. pose proof (K3 ZS5) as ZS6. clear K1 K2 K3 FR5 CELLS5 ZS5 GA5.

  subst FRC.
  pose proof (dend_w6 sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa (dz_z ds) p1 p2 p3 resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO STAT
                q0 q1 q2 v5 i1 i2 i3 i4 i5 i6 i7 q3 q4 q5 q6 s6 s5 s4 s3 s2 s1 s0 ra F6 fc6 m6 MI6 ST6 FR6 CELLS6 ZS6) as W.
  walk_cps W c12 Hc12' Σ5 MST. intros c13 Hc13. clear Hc12'.

  apply Hk. exists Σ5. split; [| split; [exact LV5| split; [exact FRS5| split; [exact SP5| rewrite CR5; unfold ZA_END_COST; lia]]]].
  eapply ASTA_conseq; [exact Hc13|]. intros ms (m7 & RS7 & MU7 & WM7 & MI7 & ST7 & CELLS7).
  exists m7. split; [rewrite ESP, ERC; exact RS7|].
  split.
  { split; [| split; [exact MI7| exact ST7]].
    apply (ART_of_munch RT AF Σ5 m6 m7 [(sp_ - 64, sp_); (S + 56, S + 64)] lo ART6); [rewrite SP5; exact LOW| exact MU7| exact WM7|].
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists f, k. rewrite FRS5. split; [exact INf| lia]. }
  split.
  { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (Ho & _). unfold ZS_SIZEOF in Ho.
    pose proof (aclient_low' RT AF Σ m base (rt_frames RT Σ) sp_ lo (bv_unsigned a) ART0 LOW ltac:(intros e He; rewrite LV; do 5 right; exact He) ltac:(auto) Ha) as AL.
    assert (HB : forall live', (forall e, In e base -> In e live') -> aclient live' (rt_frames RT Σ) (sp_ + -64) (bv_unsigned a)).
    { intros live' HL. apply (aclient_mono base (rt_frames RT Σ) sp_); [exact Ha| exact HL| auto| lia]. }
    rewrite (MU7 a) by (cbn [outside]; split; [lia| split; [lia| exact I]]).
    rewrite (PRES6 a) by (apply HB; intros e He; rewrite LV5; exact He).
    rewrite (PRES5 a) by (apply HB; intros e He; rewrite LV4; right; exact He).
    rewrite (PRES4 a) by (apply HB; intros e He; rewrite LV3; right; right; exact He).
    rewrite (PRES3 a) by (apply HB; intros e He; rewrite LV2; right; right; right; exact He).
    rewrite (PRES2 a) by (apply HB; intros e He; rewrite LV1; do 4 right; exact He).
    apply MU1. cbn [outside]. split; [lia| exact I]. }
  unfold strm_cells, zs_pub in CELLS7. cbn [app] in CELLS7.
  apply (rw_cells_merge bsegs m7 S [] [_; _; _; _; _; _; _] (_ :: _)) in CELLS7.
  apply (rw_cells_merge bsegs m7 S [_; _] [_; _; _; _; _; _; _; _; _] []) in CELLS7.
  cbn [cells_size csize Nat.add app] in CELLS7.
  eexists; eexists; exact CELLS7.
Qed.

End DENDF.
