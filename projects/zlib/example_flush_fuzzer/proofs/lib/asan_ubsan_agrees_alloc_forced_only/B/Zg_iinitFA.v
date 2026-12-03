(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_dinit_kit Z_iinit_kit Z_ireset2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_iinit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState RefInflateSafeTY ZApiInst ZTaintI.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import ZApi ZInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned R_unwind_chain RT_iface D_defs D_kit D_clx I_lift I_lkit X_atexit Zlib_iface Zh_kit Z_bkit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit ZA_ikit Z_dimgA Z_iimgA Z_zriA ZG_iinit_kit Z_iinitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZSyncRel ZInflRq.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_zriAF Zg_iinit_ifaceF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Notation za := the_zapi.

(* the stream's 24 private bytes after opaque, cut as 1.4's inflateResetKeep writes them: data_type (4), its pad (4),
   adler (8), reserved (8) *)
Lemma strm_w2_split14 : forall (m : mem) S A ni ai ti no ao to p1 p2 jrest,
  rw_cells bsegs m S (strm_w2 ni ai ti no ao to p1 p2 A jrest) ->
  exists jdt jpad jad jrs, rw_cells bsegs m S (strm_w3_14 ni ai no ao p1 p2 A ti to jdt jpad jad jrs).
Proof.
  intros until jrest. intros CE. unfold strm_w2, zs_pub in CE. cbn [app] in CE.
  apply (rw_cells_split_CB bsegs _ _ [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to); C8 (wz 0); C8 (wz A); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0)]
           24 jrest [] [4; 4; 8; 8]%nat) in CE; [| reflexivity]. cbn [mk_CB_cells app] in CE.
  pose proof (proj1 (proj1 CE)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as (_ & _ & Lp1 & _ & _ & _ & Lp2 & _ & _ & _ & _ & _ & _ & L1 & L2 & L3 & L4 & _).
  destruct (le4_of_bytes (firstn 4 jrest)) as (zdt & _ & Edt); [exact L1|].
  destruct (le8_of_bytes (firstn 8 (skipn 4 (skipn 4 jrest)))) as (zad & _ & Ead); [exact L3|].
  exists (wz zdt), (firstn 4 (skipn 4 jrest)), (wz zad), (firstn 8 (skipn 8 (skipn 4 (skipn 4 jrest)))).
  unfold strm_w3_14, zs_pub. cbn [app].
  apply (rw_cells_recast m _ _ _ CE).
  - cbn [cells_wf cell_wf]. repeat split; assumption.
  - cbn [cells_bytes cbytes app]. rewrite Edt, Ead. reflexivity.
Qed.

(* the two init states' reqwrap / reqbits (inflateInit2_ at windowBits 15: 5 / 15) *)
Lemma rq_iinit_of : forall g, rq (iinit_of g) = (5, 15).
Proof. intros g. reflexivity. Qed.
Lemma rq_zi_init : rq (iz_s zi_init) = (5, 15).
Proof. unfold zi_init. cbn [iz_s]. rewrite is0_of. apply rq_iinit_of. Qed.

Section IINIT2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MALLOC : malloc_contract RT.
Hypothesis AMSET : memset_icontract RT e_asan_memset.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Local Transparent the_zapi.
Theorem inflateInit_proofF : inflateInit_cpsF RT.
Proof.
  unfold inflateInit_cpsF.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S ni ai ti no ao to p1 p2 jmsg jstate jrest lo.
  intros FDO MST -> -> -> -> CELLS0 SOK ENV UW LVM CRED. intros T c Hc Hk.
  destruct ENV as (ART0 & MI0 & ST0 & LOW & LOR & SPT & SPA & SP0 & FRM).
  destruct SOK as (S8 & (f & k & INf & Hf1 & Hf2) & ACC). unfold ZS_SIZEOF in Hf2, ACC. unfold ZA_STACK in LOR.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (SPR : 0 <= sp_ < 2^64) by (subst sp_; apply bv_unsigned_in_range).

  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof (af_frames_range RT AF Σ m f k ART0 INf) as (FRa & FRb & _ & FRL).
  pose proof (af_frames_align RT AF Σ m f k ART0 INf) as (_ & FSEG).
  pose proof (af_frames_hi RT AF Σ m f k ART0 INf) as FHI.
  pose proof (fs_size_nonneg k) as FSZ.
  assert (G_LO : lo + 0x20000 <= sp_) by lia.
  assert (G_LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in *; lia).
  assert (G_SPH : sp_ + 16 <= 2^47) by (unfold USTACK_TOP in SPT; lia).
  assert (G_SLO : S + 112 <= lo) by (unfold STACK_WIN in *; lia).
  assert (G_SHI : 0x5f9d40 <= S) by (unfold SEGTOP_A in FSEG; lia).
  assert (G_SHS : S + 112 <= shad S \/ shad S + 14 <= S) by (unfold shad, SHB; clear - FHI Hf1 Hf2 FSZ; Z.div_mod_to_equations; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EU80 : bv_unsigned (wz (sp_ + -80)) = sp_ + -80) by (apply unsigned_lit; lia).
  assert (EIS : z_isize za = 7176) by reflexivity.

  pose proof (af_acc_lits RT AF Σ m ART0) as LITS. apply Forall_inv in LITS. cbn [fst snd] in LITS.
  destruct (LITS 0 ltac:(lia)) as (b & BY & SHOK). rewrite Z.add_0_r in BY, SHOK. change 135008 with A_ZVERSION in BY, SHOK. clear LITS.
  assert (ZS : zsh bsegs m S 14) by (apply (zsh_of_acc m S 14 S8); [lia| lia| exact ACC]).

  (* w0: the frame and the version check *)
  pose proof (iinit14_w0 sp_ lo S gp (wz TP_A) s9 s10 s11 G_LO G_LOS G_SPH S8 G_SLO G_SHI G_SHS ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 t3 t4 t5 t6 b F fc m
                ST0 (af_client_consts RT AF Σ m ART0) MI0 BY SHOK) as W.
  rewrite <- ESP in W. unfold e_inflateInit_ in Hc. change 644676 with ZA_INFLATE_INIT in Hc.
  walk_cps W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & x13 & x14 & -> & MU1 & WM1 & MI1 & ST1 & SAV1) & Hc1'). clear Hc1.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  assert (CELLS1 : rw_cells bsegs m1 S (strm_in ni ai ti no ao to p1 p2 jmsg jstate jrest)).
  { apply (rw_cells_transport bsegs _ m m1 _ _ CELLS0 MU1 WM1). unfold strm_in, zs_pub. cbn [app cells_size csize Nat.add disjoint_from]. split; [lia| exact I]. }
  assert (ZS1 : zsh bsegs m1 S 14) by (apply (zsh_munch bsegs _ m m1 S 14 ZS MU1); cbn [disjoint_from]; change (Z.of_nat 14) with 14; split; [lia| exact I]).

  (* w1: to malloc's entry *)
  pose proof (iinit14_w1 RT AF sp_ lo S gp (wz TP_A) s9 s10 s11 ni ai ti no ao to p1 p2 G_LO G_LOS G_SPH S8 G_SLO G_SHI G_SHS
                Σ ra t0 t1 t2 s0 s1 x13 x14 a5 a6 a7 s2 s3 s6 s7 s8 t3 t4 t5 t6 jmsg jstate jrest F fc m1 MI1 ART1 ST1 CELLS1 ZS1) as W.
  walk_cps W c1 Hc1' Σ MST. intros c2 Hc2. clear Hc1'.
  destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (m2 & -> & MU2 & WM2 & MI2 & ST2 & CELLS2 & ZS2) & Hc2'). clear Hc2.
  assert (ART2 : ART RT Σ m2).
  { apply (ART_of_munch RT AF Σ m1 m2 _ lo ART1 LOW MU2 WM2).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists f, k. split; [exact INf| lia]. }
  assert (SAV2 : rw_cells bsegs m2 (sp_ + -80) (iinit14_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_transport bsegs _ m1 m2 _ _ SAV1 MU2 WM2). unfold iinit14_saved. cbn [cells_size csize Nat.add disjoint_from]. split; [lia| exact I]. }

  (* malloc(7176) *)
  eapply (cps_realizes bsegs _ _ T c2).
  { apply (MALLOC Σ PMc (wz IINIT_RA1) (wz (sp_ + -80)) gp (wz TP_A) t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz 7176) (wz 1) (wz 7176) (wz ZA_ZCALLOC) x14 a5 a6 a7
             (wz 7176) s3 (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s8 s9 s10 s11
             t3 t4 t5 t6 F fc m2 7176 lo FDO MST).
    - lia.
    - reflexivity.
    - reflexivity.
    - lia.
    - unfold ZA_IINIT_COST in CRED. rewrite EIS in CRED. lia.
    - exact ART2.
    - exact MI2.
    - unfold call_ok. rewrite EU80. split; [exact ST2|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU80, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold IINIT_RA1; lia). unfold IINIT_RA1, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]). }
  { exact Hc2'. }
  clear Hc2'. intros c3 (Σ1 & A & Hc3 & LV1 & FRS1 & SP1 & CR1 & A0 & A16 & ATOP).
  destruct (ASTA_unpack RT Σ1 _ _ c3 Hc3) as (ms3 & (m3 & RS3 & (ART3 & MI3 & WM3 & ST3) & PRES3 & WA3 & ACC3) & Hc3'). clear Hc3.
  destruct RS3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & fc3 & ->).
  rewrite EU80 in ST3, PRES3.

  assert (INA : In (A, 7176) (rt_live RT Σ1)) by (rewrite LV1; left; reflexivity).
  assert (INf1 : In (f, k) (rt_frames RT Σ1)) by (rewrite FRS1; exact INf).
  assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
  pose proof (af_live_range RT AF Σ1 m3 A 7176 ART3 INA) as (_ & AR1 & AR2). rewrite SP1 in AR1.
  assert (ALO : A + 7176 <= lo) by lia.
  pose proof (af_frames_range RT AF Σ1 m3 f k ART3 INf1) as (_ & _ & _ & FRL1). pose proof (FRL1 A 7176 INA) as SA0.
  assert (SA : S + 112 <= A \/ A + 7176 <= S) by lia.
  pose proof (proj1 (af_fshadow_apart RT AF Σ1 m3 f k ART3 INf1) A 7176 INA) as SHA0.
  assert (SH14 : shad S + 14 <= shad (f + fs_size k)) by (rewrite <- (shad_add8 S 14 S8); apply shad_mono; lia).
  pose proof (shad_mono f S Hf1) as SHf.
  assert (SHA : A + 7176 <= shad S \/ shad S + 14 <= A) by lia.
  assert (NCA : forall a, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ a -> ~ (A <= a < A + 7176)).
  { intros a Ha. apply (fresh_chunk_nclient RT AF Σ1 m3 A 7176 (rt_live RT Σ) sp_ a ART3 LV1 ltac:(lia)). rewrite FRS1. exact Ha. }
  assert (AH : A < 2^47) by (unfold USTACK_TOP, STACK_WIN in *; lia).

  assert (KEEP3 : forall (P : Z -> Prop), (forall x, P x -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -80) x) -> agree_on P m2 m3).
  { intros P HP. apply (agree_of_pres _ _ _ _ _ _ PRES3). exact HP. }
  assert (SAV3 : rw_cells bsegs m3 (sp_ + -80) (iinit14_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree_nw bsegs m2 m3 _ _ SAV2). apply KEEP3. intros x Hx. unfold iinit14_saved in Hx. cbn [cells_size csize Nat.add] in Hx. left. unfold USTACK_TOP. lia. }
  assert (CELLS3 : rw_cells bsegs m3 S (strm_w1 ni ai ti no ao to p1 p2 jstate jrest)).
  { apply (rw_cells_agree_nw bsegs m2 m3 _ _ CELLS2). apply KEEP3. intros x Hx. unfold strm_w1, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
    right; right; right; left. exists f, k. split; [exact INf| lia]. }
  assert (ZS3 : zsh bsegs m3 S 14).
  { apply (zsh_agree bsegs m2 m3 S 14 ZS2). intros a Ha. apply (KEEP3 (fun x => shad S <= x < shad S + 14)); [| unfold wa; rewrite unsigned_lit by lia; change (Z.of_nat 14) with 14 in Ha; lia].
    intros x Hx. right; right; right; right. exists f, k. split; [exact INf| lia]. }
  clear KEEP3 SAV2 CELLS2 ZS2.

  (* w2: to __asan_memset's entry *)
  pose proof (iinit14_w2 sp_ S gp (wz TP_A) s9 s10 s11 S8 G_SHI u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 s3 s8 u3 u4 u5 u6 A F3 fc3 m3 A0 AH) as W.
  walk_cps W c3 Hc3' Σ1 MST. intros c4 Hc4. clear Hc3'.
  destruct (ASTA_unpack RT Σ1 _ _ c4 Hc4) as (ms4 & -> & Hc4'). clear Hc4.

  (* __asan_memset(A, 0, 7176) *)
  eapply (cps_realizes bsegs _ _ T c4).
  { apply (AMSET Σ1 PMc (wz IINIT_RA_MEMSET) (wz (sp_ + -80)) gp (wz TP_A) u0 u1 u2 (wz (S + 80)) (wz (S + 72)) (wz A) (wz 0) (wz 7176) b3 b4 b5 b6 b7
             (wz 7176) (wz A) (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s8 s9 s10 s11
             u3 u4 u5 u6 F3 fc3 m3 A 7176 (Z_to_bv 8 0) lo FDO MST).
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - lia.
    - lia.
    - unfold checked_dst. split; [| split].
      + intros _. split; [exact ACC3|]. unfold rng_class. left. exists A, 7176. split; [exact INA| lia].
      + intros i Hi. unfold aclient. right; right; left. exists A, 7176. split; [exact INA| lia].
      + exact WA3.
    - exact ART3.
    - exact MI3.
    - unfold call_ok. rewrite EU80. split; [exact ST3|]. split; [exact LOW1|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. Z.div_mod_to_equations. lia. }
  { exact Hc4'. }
  clear Hc4'. intros c5 Hc5.
  destruct (ASTA_unpack RT Σ1 _ _ c5 Hc5) as (ms5 & (m4 & RS4 & (ART4 & MI4 & WM4 & ST4) & PRES4 & ZB4) & Hc5'). clear Hc5.
  destruct RS4 as (v0 & v1 & v2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F4 & fc4 & ->).
  rewrite EU80 in ST4, PRES4.

  (* the zeroed block, as the 1.4 kit's rows *)
  pose proof (wr_at_transport bsegs m3 m4 A 7176 WA3 WM4) as WA4.
  assert (ZBLK : rw_cells bsegs m4 A [CB (Z.to_nat 7176) (zeros 7176)]).
  { split; [split|].
    - cbn [cells_wf cell_wf]. split; [apply zeros_len; lia| exact I].
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. unfold zeros. exact ZB4.
    - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact WA4. }
  pose proof (irecast14_head bsegs m4 A ZBLK) as GA4. pose proof (irecast14_tail bsegs m4 A ZBLK) as GT4.
  pose proof (irecast14_lens bsegs m4 A ZBLK) as ZL4. pose proof (irecast14_work bsegs m4 A ZBLK) as ZW4.
  pose proof (irecast14_codes bsegs m4 A ZBLK) as ZC4.
  clear ZBLK ZB4 WA3 ACC3.

  assert (KEEP4 : forall (P : Z -> Prop), (forall x, P x -> aclient (rt_live RT Σ1) (rt_frames RT Σ1) (sp_ + -80) x /\ ~ (A <= x < A + 7176)) -> agree_on P m3 m4).
  { intros P HP. apply (agree_of_pres_ex _ _ _ _ _ _ _ _ PRES4). exact HP. }
  assert (SAV4 : rw_cells bsegs m4 (sp_ + -80) (iinit14_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree_nw bsegs m3 m4 _ _ SAV3). apply KEEP4. intros x Hx. unfold iinit14_saved in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [left; unfold USTACK_TOP; lia| lia]. }
  assert (CELLS4 : rw_cells bsegs m4 S (strm_w1 ni ai ti no ao to p1 p2 jstate jrest)).
  { apply (rw_cells_agree_nw bsegs m3 m4 _ _ CELLS3). apply KEEP4. intros x Hx. unfold strm_w1, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
    split; [right; right; right; left; exists f, k; split; [exact INf1| lia]| lia]. }
  assert (ZS4 : zsh bsegs m4 S 14).
  { apply (zsh_agree bsegs m3 m4 S 14 ZS3). intros a Ha. apply (KEEP4 (fun x => shad S <= x < shad S + 14)); [| unfold wa; rewrite unsigned_lit by lia; change (Z.of_nat 14) with 14 in Ha; lia].
    intros x Hx. split; [right; right; right; right; exists f, k; split; [exact INf1| lia]| lia]. }
  clear KEEP4 SAV3 CELLS3 ZS3.

  (* w2b: the three stores, to inflateReset2's entry *)
  pose proof (iinit14_w2b RT AF sp_ lo S gp (wz TP_A) s9 s10 s11 ni ai ti no ao to p1 p2 G_LO G_LOS G_SPH S8 G_SLO G_SHI G_SHS f k Hf1 Hf2
                Σ1 v0 v1 v2 d1 d2 d3 d4 d5 d6 d7 s8 v3 v4 v5 v6 jstate jrest A F4 fc4 m4
                MI4 ART4 LOW1 INf1 INA A0 ALO A16 SA SHA CELLS4 ZS4 GA4) as W.
  walk_cps W c5 Hc5' Σ1 MST. intros c6 Hc6. clear Hc5'.
  destruct (ASTA_unpack RT Σ1 _ _ c6 Hc6) as (ms6 & (m5 & -> & MU5 & WM5 & MI5 & CELLS5 & ZS5 & GA5) & Hc6'). clear Hc6.
  assert (ART5 : ART RT Σ1 m5).
  { apply (ART_of_munch RT AF Σ1 m4 m5 _ lo ART4 LOW1 MU5 WM5).
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf1| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  pose proof (stk_wmono' m4 m5 _ _ ST4 WM5) as ST5.
  assert (SAV5 : rw_cells bsegs m5 (sp_ + -80) (iinit14_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_transport bsegs _ m4 m5 _ _ SAV4 MU5 WM5). unfold iinit14_saved. cbn [cells_size csize Nat.add disjoint_from]. repeat split; lia. }
  assert (GT5 : rw_cells bsegs m5 (A + 7160) (ist14_tail 0 0)).
  { apply (rw_cells_transport bsegs _ m4 m5 _ _ GT4 MU5 WM5). unfold ist14_tail. cbn [cells_size csize Nat.add disjoint_from]. repeat split; lia. }
  assert (ZL5 : rw_cells bsegs m5 (A + 168) [CB (Z.to_nat 640) (zeros 640)])
    by (apply (rw_cells_transport bsegs _ m4 m5 _ _ ZL4 MU5 WM5); cbn [cells_size csize Nat.add disjoint_from]; repeat split; lia).
  assert (ZW5 : rw_cells bsegs m5 (A + 808) [CB (Z.to_nat 576) (zeros 576)])
    by (apply (rw_cells_transport bsegs _ m4 m5 _ _ ZW4 MU5 WM5); cbn [cells_size csize Nat.add disjoint_from]; repeat split; lia).
  assert (ZC5 : rw_cells bsegs m5 (A + 1384) [CB (Z.to_nat 5776) (zeros 5776)])
    by (apply (rw_cells_transport bsegs _ m4 m5 _ _ ZC4 MU5 WM5); cbn [cells_size csize Nat.add disjoint_from]; repeat split; lia).
  clear SAV4 GT4 ZL4 ZW4 ZC4 CELLS4 ZS4 GA4.

  (* wr1: inflateReset2 *)
  pose proof (iinit14_wr1 RT AF sp_ lo S gp (wz TP_A) s9 s10 s11 ni ai ti no ao to p1 p2 G_LO G_LOS G_SPH S8 G_SLO G_SHI G_SHS f k Hf1 Hf2
                Σ1 v0 v1 v2 d3 d4 d5 d6 d7 v3 v4 v5 v6 jrest A F4 fc4 m5
                MI5 ART5 LOW1 INf1 INA A0 ALO A16 SA SHA (af_client_consts RT AF Σ1 m5 ART5) ST5 CELLS5 ZS5 GA5) as W.
  walk_cps W c6 Hc6' Σ1 MST. intros c7 Hc7. clear Hc6'.
  destruct (ASTA_unpack RT Σ1 _ _ c7 Hc7) as (ms7 & (y12 & y13 & y14 & y15 & y16 & y17 & m6 & -> & MU6 & WM6 & MI6 & ST6 & CELLS6 & ZS6 & GA6) & Hc7'). clear Hc7.
  assert (ART6 : ART RT Σ1 m6).
  { apply (ART_of_munch RT AF Σ1 m5 m6 _ lo ART5 LOW1 MU6 WM6).
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exists A, 7176; split; [exact INA| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  assert (SAV6 : rw_cells bsegs m6 (sp_ + -80) (iinit14_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_transport bsegs _ m5 m6 _ _ SAV5 MU6 WM6). unfold iinit14_saved. cbn [cells_size csize Nat.add disjoint_from]. repeat split; lia. }
  assert (GT6 : rw_cells bsegs m6 (A + 7160) (ist14_tail 0 0)).
  { apply (rw_cells_transport bsegs _ m5 m6 _ _ GT5 MU6 WM6). unfold ist14_tail. cbn [cells_size csize Nat.add disjoint_from]. repeat split; lia. }
  assert (ZL6 : rw_cells bsegs m6 (A + 168) [CB (Z.to_nat 640) (zeros 640)])
    by (apply (rw_cells_transport bsegs _ m5 m6 _ _ ZL5 MU6 WM6); cbn [cells_size csize Nat.add disjoint_from]; repeat split; lia).
  assert (ZW6 : rw_cells bsegs m6 (A + 808) [CB (Z.to_nat 576) (zeros 576)])
    by (apply (rw_cells_transport bsegs _ m5 m6 _ _ ZW5 MU6 WM6); cbn [cells_size csize Nat.add disjoint_from]; repeat split; lia).
  assert (ZC6 : rw_cells bsegs m6 (A + 1384) [CB (Z.to_nat 5776) (zeros 5776)])
    by (apply (rw_cells_transport bsegs _ m5 m6 _ _ ZC5 MU6 WM6); cbn [cells_size csize Nat.add disjoint_from]; repeat split; lia).
  clear SAV5 GT5 ZL5 ZW5 ZC5 GA5 CELLS5 ZS5.
  destruct (strm_w2_split14 m6 S A ni ai ti no ao to p1 p2 jrest CELLS6) as (jdt & jpad & jad & jrs & CELLS6').

  (* wr2: inflateReset (entered by the tail jump) *)
  pose proof (iinit14_wr2 RT AF sp_ lo S gp (wz TP_A) s9 s10 s11 ni ai no ao p1 p2 G_LO G_LOS G_SPH S8 G_SLO G_SHI G_SHS f k Hf1 Hf2
                Σ1 v0 v1 v2 y12 y13 y14 y15 y16 y17 v3 v4 v5 v6 jdt jad jpad jrs ti to A F4 fc4 m6
                MI6 ART6 LOW1 INf1 INA A0 ALO A16 SA SHA (af_client_consts RT AF Σ1 m6 ART6) ST6 CELLS6' ZS6 GA6 GT6) as W.
  walk_cps W c7 Hc7' Σ1 MST. intros c8 Hc8. clear Hc7'.
  destruct (ASTA_unpack RT Σ1 _ _ c8 Hc8) as (ms8 & (z11 & z12 & z13 & z14 & z15 & z16 & z17 & m7 & -> & MU7 & WM7 & MI7 & ST7 & CELLS7 & ZS7 & GA7 & GT7) & Hc8'). clear Hc8.
  assert (WC7 : wclient [(sp_ + -224, sp_ + -80); (S + 16, S + 24); (S + 40, S + 56); (S + 88, S + 104); (A + 8, A + 36); (A + 48, A + 64);
                         (A + 72, A + 84); (A + 96, A + 108); (A + 120, A + 136); (A + 160, A + 168); (A + 7160, A + 7168)] (rt_live RT Σ1) (rt_frames RT Σ1) lo).
  { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    do 3 (apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf1| lia]|]).
    do 6 (apply wclient_cons; [intros x Hx; right; right; left; exists A, 7176; split; [exact INA| lia]|]).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  assert (ART7 : ART RT Σ1 m7) by (exact (ART_of_munch RT AF Σ1 m6 m7 _ lo ART6 LOW1 MU7 WM7 WC7)).
  assert (SAV7 : rw_cells bsegs m7 (sp_ + -80) (iinit14_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_transport bsegs _ m6 m7 _ _ SAV6 MU7 WM7). unfold iinit14_saved. cbn [cells_size csize Nat.add disjoint_from]. repeat split; lia. }
  assert (ZL7 : rw_cells bsegs m7 (A + 168) [CB (Z.to_nat 640) (zeros 640)])
    by (apply (rw_cells_transport bsegs _ m6 m7 _ _ ZL6 MU7 WM7); cbn [cells_size csize Nat.add disjoint_from]; repeat split; lia).
  assert (ZW7 : rw_cells bsegs m7 (A + 808) [CB (Z.to_nat 576) (zeros 576)])
    by (apply (rw_cells_transport bsegs _ m6 m7 _ _ ZW6 MU7 WM7); cbn [cells_size csize Nat.add disjoint_from]; repeat split; lia).
  assert (ZC7 : rw_cells bsegs m7 (A + 1384) [CB (Z.to_nat 5776) (zeros 5776)])
    by (apply (rw_cells_transport bsegs _ m6 m7 _ _ ZC6 MU7 WM7); cbn [cells_size csize Nat.add disjoint_from]; repeat split; lia).
  clear SAV6 ZL6 ZW6 ZC6 GA6 GT6 CELLS6 CELLS6' ZS6.

  (* w3: the return *)
  pose proof (iinit14_w3 sp_ lo S gp (wz TP_A) s9 s10 s11 G_LO G_LOS G_SPH S8 G_SHI v0 v1 v2 z11 z12 z13 z14 z15 z16 z17
                (wz (S + 56)) (wz A) (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz (Z.shiftr (S + 56) 3 + SHB))
                v3 v4 v5 v6 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra F4 fc4 m7 MI7 ST7 SAV7) as W.
  walk_cps W c8 Hc8' Σ1 MST. intros c9 Hc9. clear Hc8'.

  apply Hk. exists Σ1, A.
  split; [| split; [cbn [i_chunks z_wsize z_isize the_zapi zinst app]; exact LV1| split; [exact FRS1| split; [exact SP1| rewrite CR1; unfold ZA_IINIT_COST; rewrite EIS; lia]]]].
  eapply ASTA_conseq; [exact Hc9|]. intros ms (m8 & RS8 & MU8 & WM8 & MI8 & ST8).
  exists m8. split; [rewrite ESP; change (wint Z_OK) with (wz 0); exact RS8|].
  assert (CELLS8 : rw_cells bsegs m8 S (strm_w3_14 ni ai no ao p1 p2 A 0 0 (wz 0) jpad (wz 1) jrs)).
  { apply (rw_cells_transport bsegs _ m7 m8 _ _ CELLS7 MU8 WM8). unfold strm_w3_14, zs_pub. cbn [app cells_size csize Nat.add disjoint_from]. split; [lia| exact I]. }
  assert (GA8 : rw_cells bsegs m8 A (ist14 S 16180 0 5 5 0 (-1) 32768 0 0 15 15 0 0 0 0 0 (A + 1384) (A + 1384) (A + 1384))).
  { apply (rw_cells_transport bsegs _ m7 m8 _ _ GA7 MU8 WM8). unfold ist14. cbn [cells_size csize Nat.add disjoint_from]. split; [lia| exact I]. }
  assert (GT8 : rw_cells bsegs m8 (A + 7160) (ist14_tail 1 (-1))).
  { apply (rw_cells_transport bsegs _ m7 m8 _ _ GT7 MU8 WM8). unfold ist14_tail. cbn [cells_size csize Nat.add disjoint_from]. split; [lia| exact I]. }
  assert (ZL8 : rw_cells bsegs m8 (A + 168) [CB (Z.to_nat 640) (zeros 640)])
    by (apply (rw_cells_transport bsegs _ m7 m8 _ _ ZL7 MU8 WM8); cbn [cells_size csize Nat.add disjoint_from]; split; [lia| exact I]).
  assert (ZW8 : rw_cells bsegs m8 (A + 808) [CB (Z.to_nat 576) (zeros 576)])
    by (apply (rw_cells_transport bsegs _ m7 m8 _ _ ZW7 MU8 WM8); cbn [cells_size csize Nat.add disjoint_from]; split; [lia| exact I]).
  assert (ZC8 : rw_cells bsegs m8 (A + 1384) [CB (Z.to_nat 5776) (zeros 5776)])
    by (apply (rw_cells_transport bsegs _ m7 m8 _ _ ZC7 MU8 WM8); cbn [cells_size csize Nat.add disjoint_from]; split; [lia| exact I]).
  split.
  {
    split; [| split; [exact MI8| split; [| exact ST8]]].
    - apply (ART_of_munch RT AF Σ1 m7 m8 _ lo ART7 LOW1 MU8 WM8). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia.
    - apply (wmono_trans bsegs m m4 m8).
      + apply (wmono_trans bsegs m m3 m4); [| exact WM4].
        apply (wmono_trans bsegs m m2 m3); [apply (wmono_trans bsegs m m1 m2); [exact WM1| exact WM2]| exact WM3].
      + apply (wmono_trans bsegs m4 m7 m8); [| exact WM8].
        apply (wmono_trans bsegs m4 m6 m7); [apply (wmono_trans bsegs m4 m5 m6); [exact WM5| exact WM6]| exact WM7]. }
  split.
  {
    intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (Ho & _). unfold ZS_SIZEOF in Ho.
    pose proof (aclient_low RT AF Σ m sp_ lo (bv_unsigned a) ART0 LOW Ha) as AL. pose proof (NCA _ Ha) as NA.
    assert (Ha' : aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -80) (bv_unsigned a)).
    { destruct Ha as [H|H]; [left; lia| right; exact H]. }
    assert (Ha1 : aclient (rt_live RT Σ1) (rt_frames RT Σ1) (sp_ + -80) (bv_unsigned a)).
    { rewrite LV1, FRS1. destruct Ha' as [H|[H|[H|[H|H]]]].
      - left. exact H.
      - right; left. exact H.
      - right; right; left. destruct H as (p & n & HIn & Hr). exists p, n. split; [right; exact HIn| exact Hr].
      - right; right; right; left. exact H.
      - right; right; right; right. exact H. }
    rewrite (MU8 a) by (cbn [outside]; repeat split; lia).
    rewrite (MU7 a) by (cbn [outside]; repeat split; lia).
    rewrite (MU6 a) by (cbn [outside]; repeat split; lia).
    rewrite (MU5 a) by (cbn [outside]; repeat split; lia).
    rewrite (PRES4 a Ha1 NA).
    rewrite (PRES3 a Ha').
    rewrite (MU2 a) by (cbn [outside]; repeat split; lia).
    apply MU1. cbn [outside]. split; [lia| exact I]. }
  pose proof CELLS8 as PUB8. unfold strm_w3_14 in PUB8. apply rw_cells_app in PUB8 as (PUB8 & PRIV8).
  split; [exact PUB8|].

  unfold zs_pub in PRIV8. cbn [cells_size csize Nat.add] in PRIV8. change (Z.of_nat 48) with 48 in PRIV8.
  assert (LOK : ilay_okA haII (Z_irep.mkIL S A 0 0 0) (iinit_of (orc (zeros 7176)))).
  { unfold ilay_okA, ichunk_ok, istrm_ok, apart, sh_apart. cbn [Z_irep.il_S Z_irep.il_As Z_irep.il_Aw ii_top haII]. unfold ZA_SEGTOP.
    unfold USTACK_TOP, SEGTOP_A in *.
    split; [repeat split; lia|]. split; [repeat split; lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    intros NE. exfalso. apply NE. reflexivity. }
  pose proof (iinit_IST14_A haII bsegs m8 S A 0 0 GA8 GT8 ZL8 ZW8 ZC8 LOK) as HIST.
  destruct Z_iinit.zi_init_z as (EMSG & EADL & _ & _).
  exists (Z_irep.mkIL S A 0 0 0), (iinit_of (orc (zeros 7176))). cbn [Z_irep.il_S].
  split; [unfold ichunks; cbn [Z_irep.il_As Z_irep.il_Aw]; replace (is_window_blk (iinit_of (orc (zeros 7176)))) with (@None blk) by reflexivity; reflexivity|].
  split; [reflexivity|].
  split.
  { split; [| exact HIST].
    pose proof (proj1 (proj1 PRIV8)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as (_ & _ & _ & _ & _ & _ & L1 & _ & L2 & _).
    destruct (le8_of_bytes jrs) as (zrs & _ & Ers); [exact L2|].
    exists (wz 0), jpad, (wz zrs). cbn [Z_irep.il_S].
    apply (rw_cells_recast m8 _ _ _ PRIV8).
    - unfold izs_priv_cells. cbn [cells_wf cell_wf]. repeat split. exact L1.
    - unfold izs_priv_cells. cbn [cells_bytes cbytes Z_irep.il_As ii_zcalloc ii_zcfree haII]. rewrite EMSG, EADL. change (imsg_ptr haII MSG_NULL) with 0.
      rewrite Ers. reflexivity. }
  split.
  { (* IRELF: compress's IREL_init, plus reqwrap / reqbits equal on the two init states (5 / 15 both) *)
    assert (HI0 : IREL (iinit_of (orc (zeros 7176))) zi_init) by apply IREL_init.
    destruct HI0 as (E & U & I1 & I2). unfold IRELF, ICALLF.
    (* by rewriting with the two rq lemmas: a conversion of is0 against iinit_of runs the whole inflateInit model *)
    assert (RQ : rq (iz_s zi_init) = rq (iinit_of (orc (zeros 7176)))) by (rewrite rq_zi_init, rq_iinit_of; reflexivity).
    unfold rq in RQ. pose proof (f_equal fst RQ) as R1. pose proof (f_equal snd RQ) as R2. cbn [fst snd] in R1, R2.
    exact (conj E (conj U (conj I1 (conj I2 (conj R1 R2))))). }
  split.
  { unfold ATY. iinit_redA14. split; [apply ty16_init|]. split; [apply ty16_init| apply ty32_init]. }
  (* B's PATIq (the widened P PATIq + bk_ok, compress-both's proof with wrap 5 the left disjunct), split into PATIqF
     (+ reqwrap 5 / reqbits 15) and bk_ok, the B flush relation's last two conjuncts *)
  assert (HPQ0 : PATIq (iinit_of (orc (zeros 7176)))).
  { unfold PATIq. iinit_redA14. split; [left; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [right; split; [reflexivity| left; reflexivity]|]. split; [unfold HEAD, FLAGS, HCRC; lia|]. split; [left; reflexivity|]. split; [left; reflexivity|].
    split; [intros i Hi; unfold arr_make in Hi; rewrite arr_len_init in Hi; lia|].
    unfold bk_ok, bkmax. iinit_redA14. cbn. lia. }
  destruct HPQ0 as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  pose proof (rq_iinit_of (orc (zeros 7176))) as RQI. unfold rq in RQI.
  pose proof (f_equal fst RQI) as Q1. pose proof (f_equal snd RQI) as Q2. cbn [fst snd] in Q1, Q2.
  split; [unfold PATIqF; exact (conj P1 (conj P2 (conj P3 (conj P4 (conj P5 (conj P6 (conj P7 (conj P8 (conj Q1 Q2)))))))))| exact P9].
Qed.

End IINIT2.
