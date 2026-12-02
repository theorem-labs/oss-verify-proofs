(* SPDX-License-Identifier: MIT *)
(* inflateInit_proofA at 1.4 for the E-family lineage,
   dict B (the ASan + UBSan image).  The cps chain: Z_iinitA's leg 1 -> malloc (MALLOC) -> leg 2 ->
   memset(A, 0, 7176) (MSET) -> leg 3 -> Z_iresetA.ireset2_14B ->
   leg 4; the post is built with ZG_iinit_kit's iinit_IST14A.  Mirrors A/Z_iinitA2; B has one memset
   (the whole state) and no interceptor call inside the reset. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_dinit_kit Z_iinit_kit Z_ireset2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_iinit InitMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState RefInflateSafeTY ZApiInst ZTaintI.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import ZApi ZInst.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned R_unwind_chain RT_iface D_defs D_kit D_clx I_lift I_lkit X_atexit Zlib_iface Zh_kit Z_bkit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit ZA_ikit Z_dimgA Z_iimgA Z_zriA ZG_iinit_kit Z_iinitA Z_iresetA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_irep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Notation za := the_zapi.

(** the zero-filled state block A .. A + 7176 that the memset leaves, as the cells the next steps read *)
Lemma blk14B_cells : forall (m : mem) A (junk : list byte),
  rw_cells bsegs m A [CB (Z.to_nat 7176) junk] -> bytes_at bsegs m A (repeat z8 (Z.to_nat 7176)) -> 0 <= A ->
  rw_cells bsegs m A hzB
  /\ rw_cells bsegs m (A + 168) [CB (Z.to_nat 6992) (repeat (Z_to_bv 8 0) (Z.to_nat 6992))]
  /\ rw_cells bsegs m (A + 7160) [C8 (wz 0); C4 (wz 0); C4 (wz 0)].
Proof.
  intros m A junk WJ ZB A0.
  assert (LJ : length junk = Z.to_nat 7176) by exact (proj1 (proj1 (proj1 WJ))).
  assert (WJ' : rw_cells bsegs m A [CB (length junk) junk]) by (rewrite LJ; exact WJ).
  pose proof (rw_cells_bytes m _ _ WJ') as BJ. cbn [cells_bytes cbytes app] in BJ. rewrite app_nil_r in BJ.
  pose proof (bytes_at_inj m A _ (repeat z8 (Z.to_nat 7176)) BJ ZB ltac:(rewrite LJ, repeat_length; reflexivity)) as E.
  rewrite E in WJ'. clear BJ E.
  pose proof (cb_subZ bsegs m A _ 0 168 WJ' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as HZ.
  pose proof (cb_subZ bsegs m A _ 168 6992 WJ' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as ZL.
  pose proof (cb_subZ bsegs m A _ 7160 16 WJ' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as ZT.
  rewrite Z.add_0_r in HZ.
  rewrite sub_repeatA in HZ, ZL, ZT by lia.
  split; [| split].
  - eapply (InitMem.rw_cells_recast bsegs); [exact HZ| unfold hzB; cbn [cells_wf cell_wf]; repeat split| vm_compute; reflexivity| reflexivity].
  - exact ZL.
  - eapply (InitMem.rw_cells_recast bsegs); [exact ZT| cbn [cells_wf cell_wf]; repeat split| vm_compute; reflexivity| reflexivity].
Qed.

Section IINIT2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MALLOC : malloc_contract RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Local Transparent the_zapi.
Theorem inflateInit_proofA : forall R : zrepsA, Zlib_iface.zr_iA R = Z_zriA.zr_iA -> inflateInit_cpsA RT R.
Proof.
  intros R RD. unfold inflateInit_cpsA.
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
  assert (G_SHI : 0x61c000 <= S) by (unfold SEGTOP_A in FSEG; lia).
  assert (G_SHS : S + 112 <= shad S \/ shad S + 14 <= S) by (unfold shad, SHB; clear - FHI Hf1 Hf2 FSZ; Z.div_mod_to_equations; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EU80 : bv_unsigned (wz (sp_ + -80)) = sp_ + -80) by (apply unsigned_lit; lia).
  assert (EIS : z_isize za = 7176) by reflexivity.

  (* the version string's entry of ACC_LITS, found by membership (its position differs per image) *)
  pose proof (af_acc_lits RT AF Σ m ART0) as LITS. rewrite Forall_forall in LITS.
  specialize (LITS (A_ZVERSION, 4) ltac:(unfold ACC_LITS, A_ZVERSION; cbn [In]; repeat (first [left; reflexivity| right]))).
  cbn [fst snd] in LITS.
  destruct (LITS 0 ltac:(lia)) as (b & BY & SHOK). rewrite Z.add_0_r in BY, SHOK. clear LITS.
  assert (ZS : zsh bsegs m S 14) by (apply (zsh_of_acc m S 14 S8); [lia| lia| exact ACC]).

  (* leg 1: inflateInit_ (inflateInit2_ inlined) and zcalloc to malloc *)
  pose proof (iinit14B_w1 sp_ lo S gp (wz TP_A) ni ai ti no ao to p1 p2 G_LO G_LOS G_SPH S8 G_SLO G_SHI G_SHS
                ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 b jmsg jstate jrest F fc m
                ST0 (af_client_consts RT AF Σ m ART0) MI0 BY SHOK CELLS0 ZS) as W.
  rewrite <- ESP in W. unfold e_inflateInit_ in Hc. change 0x9dd10 with ZA_INFLATE_INIT in Hc.
  walk_cps W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & x14 & -> & MU1 & WM1 & MI1 & ST1 & FR1 & CELLS1 & ZS1) & Hc1'). clear Hc1.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1).
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists f, k. split; [exact INf| lia]. }

  (* malloc(7176) *)
  eapply (cps_realizes bsegs _ _ T c1).
  { apply (MALLOC Σ PMc (wz IINIT_RA1) (wz (sp_ + -80)) gp (wz TP_A) t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz 7176) (wz 1) (wz 7176) (wz ZA_ZCALLOC) x14 a5 a6 a7
             (wz 7176) s3 (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s8 s9 s10 s11
             t3 t4 t5 t6 F fc m1 7176 lo FDO MST).
    - lia.
    - reflexivity.
    - reflexivity.
    - lia.
    - unfold ZA_IINIT_COST in CRED. rewrite EIS in CRED. lia.
    - exact ART1.
    - exact MI1.
    - unfold call_ok. rewrite EU80. split; [exact ST1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. split.
      + rewrite unsigned_lit by (unfold IINIT_RA1; lia). unfold IINIT_RA1, ALLOC_RAS. cbn [In]. tauto.
      + left. rewrite !unsigned_lit by lia. lia. }
  { exact Hc1'. }
  clear Hc1'. intros c3 (Σ1 & A & Hc3 & LV1 & FRS1 & SP1 & CR1 & A0 & A16 & ATOP).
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

  assert (KEEP3 : forall (P : Z -> Prop), (forall x, P x -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -80) x) -> agree_on P m1 m3).
  { intros P HP. apply (agree_of_pres _ _ _ _ _ _ PRES3). exact HP. }
  assert (FR3 : rw_cells bsegs m3 (sp_ + -80) (iinit_savedB s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree_nw bsegs m1 m3 _ _ FR1). apply KEEP3. intros x Hx. unfold iinit_savedB in Hx. cbn [cells_size csize Nat.add] in Hx. left. unfold USTACK_TOP. lia. }
  assert (CELLS3 : rw_cells bsegs m3 S (strm_w1 ni ai ti no ao to p1 p2 jstate jrest)).
  { apply (rw_cells_agree_nw bsegs m1 m3 _ _ CELLS1). apply KEEP3. intros x Hx. unfold strm_w1, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
    right; right; right; left. exists f, k. split; [exact INf| lia]. }
  assert (ZS3 : zsh bsegs m3 S 14).
  { apply (zsh_agree bsegs m1 m3 S 14 ZS1). intros a Ha. apply (KEEP3 (fun x => shad S <= x < shad S + 14)); [| unfold wa; rewrite unsigned_lit by lia; change (Z.of_nat 14) with 14 in Ha; lia].
    intros x Hx. right; right; right; right. exists f, k. split; [exact INf| lia]. }
  clear KEEP3 FR1 CELLS1 ZS1.

  (* leg 2: malloc's return to memset(A, 0, 7176) *)
  pose proof (iinit14B_w2 sp_ lo S gp (wz TP_A) ni ai ti no ao to p1 p2 G_LO G_LOS G_SPH S8 G_SLO G_SHI G_SHS
                u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 s3 s8 s9 s10 s11 u3 u4 u5 u6 A F3 fc3 m3 A0 ALO) as W.
  walk_cps W c3 Hc3' Σ1 MST. intros c4 Hc4. clear Hc3'.
  destruct (ASTA_unpack RT Σ1 _ _ c4 Hc4) as (ms4 & -> & Hc4'). clear Hc4.

  (* memset(A, 0, 7176) *)
  pose proof (af_acc_live RT AF Σ1 m3 A 7176 ART3 INA) as (WA3' & ACC3').
  eapply (cps_realizes bsegs _ _ T c4).
  { apply (MSET Σ1 PMc (wz IINIT_RA2) (wz (sp_ + -80)) gp (wz TP_A) u0 u1 u2 (wz (S + 80)) (wz (S + 72)) (wz A) (wz 0) (wz 7176) b3 b4 b5 b6 b7
             (wz 7176) (wz A) (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s8 s9 s10 s11
             u3 u4 u5 u6 F3 fc3 m3 A 7176 z8 lo FDO MST eq_refl eq_refl eq_refl); [lia| lia| | exact ART3| exact MI3|].
    - split; [intros _; split| split].
      + apply (acc_sub bsegs m3 A 7176); [exact ACC3'| lia| lia].
      + left. exists A, 7176. split; [exact INA| lia].
      + intros i Hi. rewrite EU80. right; right; left. exists A, 7176. split; [exact INA| lia].
      + apply (wr_at_sub m3 A 7176 A 7176); [exact WA3'| lia| lia| lia].
    - unfold call_ok. rewrite EU80, SP1. split; [exact ST3|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. Z.div_mod_to_equations. lia. }
  { exact Hc4'. }
  clear Hc4'. intros c5 Hc5. unfold icpt_post in Hc5.
  destruct (ASTA_unpack RT Σ1 _ _ c5 Hc5) as (ms5 & (m5 & RS5 & (ART5 & MI5 & WM5 & ST5) & PRES5 & ZB5) & Hc5'). clear Hc5.
  destruct RS5 as (v0 & v1 & v2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F5 & fc5 & ->).
  rewrite EU80 in ST5, PRES5.

  assert (KEEP5 : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ1) (rt_frames RT Σ1) (sp_ + -80) x /\ ~ (A <= x < A + 7176)) ->
                  0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m3 m5).
  { intros lo' hi' HP H0 H1. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ1) (rt_frames RT Σ1) (sp_ + -80) x /\ ~ (A <= x < A + 7176)) m3 m5 lo' hi');
      [intros a (Ha & Hb); exact (PRES5 a Ha Hb)| exact H0| exact H1| exact HP]. }
  assert (FR5 : rw_cells bsegs m5 (sp_ + -80) (iinit_savedB s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree bsegs m3 m5 _ _ FR3). apply KEEP5; [| lia| unfold iinit_savedB; cbn [cells_size csize Nat.add]; lia]. intros x Hx. unfold iinit_savedB in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [left; unfold USTACK_TOP; lia| lia]. }
  assert (CELLS5 : rw_cells bsegs m5 S (strm_w1 ni ai ti no ao to p1 p2 jstate jrest)).
  { apply (rw_cells_agree bsegs m3 m5 _ _ CELLS3). apply KEEP5; [| lia| unfold strm_w1, zs_pub; cbn [cells_size csize Nat.add app]; lia]. intros x Hx.
    unfold strm_w1, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
    split; [| lia]. right; right; right; left. exists f, k. split; [exact INf1| lia]. }
  assert (ZS5 : zsh bsegs m5 S 14).
  { apply (zsh_agree bsegs m3 m5 S 14 ZS3). change (Z.of_nat 14) with 14. apply KEEP5; [| lia| lia]. intros x Hx.
    split; [| lia]. right; right; right; right. exists f, k. split; [exact INf1| lia]. }
  clear KEEP5 FR3 CELLS3 ZS3.
  pose proof (af_acc_live RT AF Σ1 m5 A 7176 ART5 INA) as (WA5 & _).
  destruct (wr_at_rw_CB m5 A 7176 WA5 ltac:(lia)) as (junk & WJ).
  destruct (blk14B_cells m5 A junk WJ ZB5 ltac:(lia)) as (GA5 & GZ5 & GT5).
  (* the stream's last 24 bytes as inflateReset reads them: data_type, its pad, adler, reserved *)
  unfold strm_w1, zs_pub in CELLS5. cbn [app] in CELLS5.
  apply (rw_cells_split_CB bsegs m5 S [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to); C8 (wz 0); C8 jstate; C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0)]
           24 jrest [] [4; 4; 8; 8]%nat) in CELLS5; [|reflexivity]. cbn [app mk_CB_cells] in CELLS5.

  (* leg 3: the stores (UBSan alignment checks), then inflateReset2's entry *)
  pose proof (iinit14B_w3 RT AF sp_ lo S gp (wz TP_A) ni ai ti no ao to p1 p2 G_LO G_LOS G_SPH S8 G_SLO G_SHI G_SHS
                Σ1 f k v0 v1 v2 (wz A) d1 d2 d3 d4 d5 d6 d7 s8 s9 s10 s11 v3 v4 v5 v6 jstate
                (firstn 4 jrest) (firstn 4 (skipn 4 jrest)) (firstn 8 (skipn 4 (skipn 4 jrest))) (firstn 8 (skipn 8 (skipn 4 (skipn 4 jrest))))
                A F5 fc5 m5 A0 A16 ALO SA SHA ART5 LOW1 INA INf1 Hf1 Hf2 MI5 ST5
                ltac:(unfold strm_w3, zs_pub; cbn [app]; exact CELLS5) ZS5 GA5) as W.
  walk_cps W c5 Hc5' Σ1 MST. intros c6 Hc6. clear Hc5'.
  destruct (ASTA_unpack RT Σ1 _ _ c6 Hc6) as (ms6 & (m6 & -> & MU6 & WM6 & MI6 & ST6 & CELLS6 & ZS6 & GA6) & Hc6'). clear Hc6.
  assert (ART6 : ART RT Σ1 m6).
  { apply (ART_of_munch RT AF Σ1 m5 m6 _ lo ART5 LOW1 MU6 WM6).
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf1| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  assert (GT6 : rw_cells bsegs m6 (A + 7160) [C8 (wz 0); C4 (wz 0); C4 (wz 0)]).
  { apply (rw_cells_transport bsegs _ m5 m6 _ _ GT5 MU6 WM6). cbn [cells_size csize Nat.add disjoint_from]. repeat split; lia. }
  assert (GZ6 : rw_cells bsegs m6 (A + 168) [CB (Z.to_nat 6992) (repeat (Z_to_bv 8 0) (Z.to_nat 6992))]).
  { apply (rw_cells_transport bsegs _ m5 m6 _ _ GZ5 MU6 WM6). cbn [cells_size csize Nat.add disjoint_from]. rewrite ?repeat_length. repeat split; lia. }
  assert (FR6 : rw_cells bsegs m6 (sp_ + -80) (iinit_savedB s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_transport bsegs _ m5 m6 _ _ FR5 MU6 WM6). unfold iinit_savedB. cbn [cells_size csize Nat.add disjoint_from]. repeat split; lia. }
  clear GT5 GZ5 FR5 GA5 CELLS5 ZS5.
  set (jdt0 := firstn 4 jrest) in *. set (jdt := firstn 4 (skipn 4 jrest)) in *.
  set (jad := firstn 8 (skipn 4 (skipn 4 jrest))) in *. set (jrs := firstn 8 (skipn 8 (skipn 4 (skipn 4 jrest)))) in *.

  (* inflateReset2's entry, its tail call of inflateReset, to the return *)
  assert (IRP : IRB_PRE RT Σ1 f k S A lo ni ai ti no ao to p1 p2 jdt0 jdt jad jrs (wz (sp_ + -80)) m6).
  { unfold IRB_PRE. rewrite EU80.
    split; [exact ST6|]. split; [lia|]. split; [exact G_LOS|]. split; [lia|].
    split; [exact (af_client_consts RT AF Σ1 m6 ART6)|]. split; [exact MI6|].
    split; [exact S8|]. split; [exact G_SHI|]. split; [exact G_SLO|]. split; [exact G_SHS|].
    split; [exact A0|]. split; [exact A16|]. split; [unfold SEGTOP_A in AR2; exact AR2|]. split; [exact ALO|]. split; [exact SHA|].
    split; [exact SA|].
    split; [exact ART6|]. split; [exact LOW1|]. split; [exact INA|]. split; [exact INf1|]. split; [exact Hf1|]. split; [exact Hf2|].
    split; [exact CELLS6|]. split; [exact ZS6|]. split; [exact GA6| exact GT6]. }
  pose proof (ireset2_14B RT AF Σ1 f k S A lo ni ai ti no ao to p1 p2 jdt0 jdt jad jrs
                (wz IINIT_RA3) (wz (sp_ + -80)) gp (wz TP_A) v0 v1 v2 (wz (S + 80)) (wz (S + 72)) (wz 16180) d3 d4 d5 d6 d7
                (wz (S + 56)) (wz A) (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB))
                (wz (Z.shiftr (S + 56) 3 + SHB)) s9 s10 s11 v3 v4 v5 v6 F5 fc5 m6 IRP) as W.
  change ZB_IRESET2 with IINIT_RST2 in W.
  walk_cps W c6 Hc6' Σ1 MST. intros c7 Hc7. clear Hc6'.
  destruct (ASTA_unpack RT Σ1 _ _ c7 Hc7) as (ms7 & (y0 & y1 & y2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & y3 & y4 & y5 & y6 & m7 & -> & MU7 & WM7 & MI7 & ST7 & CELLS7 & ZS7 & GA7 & GT7) & Hc7'). clear Hc7.
  rewrite EU80 in MU7, ST7.

  (* the caller's frame and the zero block, carried from m6 to m7 *)
  assert (FR7 : rw_cells bsegs m7 (sp_ + -80) (iinit_savedB s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_transport bsegs _ m6 m7 _ _ FR6 MU7 WM7). unfold iinit_savedB. cbn [cells_size csize Nat.add disjoint_from]. repeat split; lia. }
  assert (GZ7 : rw_cells bsegs m7 (A + 168) [CB (Z.to_nat 6992) (repeat (Z_to_bv 8 0) (Z.to_nat 6992))]).
  { apply (rw_cells_transport bsegs _ m6 m7 _ _ GZ6 MU7 WM7). cbn [cells_size csize Nat.add disjoint_from]. rewrite ?repeat_length. repeat split; lia. }
  clear FR6 GZ6.

  (* leg 4: inflateReset's return to inflateInit_'s return *)
  pose proof (iinit14B_w4 sp_ lo S gp (wz TP_A) ni ai ti no ao to p1 p2 G_LO G_LOS G_SPH S8 G_SLO G_SHI G_SHS
                y0 y1 y2 g1 g2 g3 g4 g5 g6 g7 y3 y4 y5 y6 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra s9 s10 s11 A F5 fc5 m7 MI7 ST7 FR7) as W.
  walk_cps W c7 Hc7' Σ1 MST. intros c8 Hc8. clear Hc7'.

  assert (NCA : forall a, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ a -> ~ (A <= a < A + 7176)).
  { intros a Ha. apply (fresh_chunk_nclient RT AF Σ1 m3 A 7176 (rt_live RT Σ) sp_ a ART3 LV1 ltac:(lia)). rewrite FRS1. exact Ha. }
  assert (ART7 : ART RT Σ1 m7).
  { apply (ART_of_munch RT AF Σ1 m6 m7 _ lo ART6 LOW1 MU7 WM7).
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf1| lia]|].
    apply wclient_cons; [intros x Hx; right; right; left; exists A, 7176; split; [exact INA| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }

  apply Hk. exists Σ1, A.
  split; [| split; [cbn [i_chunks z_wsize z_isize the_zapi zinst app]; exact LV1| split; [exact FRS1| split; [exact SP1| rewrite CR1; unfold ZA_IINIT_COST; rewrite EIS; lia]]]].
  eapply ASTA_conseq; [exact Hc8|]. intros ms (m8 & RS8 & E8 & ST8). subst m8.
  exists m7. split; [rewrite ESP; change (wint Z_OK) with (wz 0); exact RS8|].
  split.
  { split; [exact ART7| split; [exact MI7| split; [| exact ST8]]].
    apply (wmono_trans bsegs m m6 m7); [| exact WM7].
    apply (wmono_trans bsegs m m5 m6); [| exact WM6]. apply (wmono_trans bsegs m m3 m5); [| exact WM5].
    apply (wmono_trans bsegs m m1 m3); [exact WM1| exact WM3]. }
  split.
  { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (Ho & _). unfold ZS_SIZEOF in Ho.
    pose proof (aclient_low RT AF Σ m sp_ lo (bv_unsigned a) ART0 LOW Ha) as AL. pose proof (NCA _ Ha) as NA.
    assert (Ha' : aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -80) (bv_unsigned a)).
    { destruct Ha as [H|H]; [left; lia| right; exact H]. }
    assert (Ha1 : aclient (rt_live RT Σ1) (rt_frames RT Σ1) (sp_ + -80) (bv_unsigned a)).
    { rewrite LV1, FRS1. destruct Ha' as [H|[H|[H|H]]]; [left; exact H| right; left; exact H| | right; right; right; exact H].
      right; right; left. destruct H as (p & n & Hin & Hp). exists p, n. split; [right; exact Hin| exact Hp]. }
    rewrite (MU7 a) by (cbn [outside]; repeat split; lia).
    rewrite (MU6 a) by (cbn [outside]; repeat split; lia).
    rewrite (PRES5 a Ha1) by lia.
    rewrite (PRES3 a Ha').
    apply MU1. cbn [outside]. repeat split; lia. }
  pose proof CELLS7 as PUB7. apply rw_cells_app in PUB7 as (PUB7 & PRIV7).
  split; [exact PUB7|].

  rewrite RD. unfold zs_pub in PRIV7. cbn [cells_size csize Nat.add] in PRIV7. change (Z.of_nat 48) with 48 in PRIV7.
  assert (LOK : ilay_okA haII (Z_irep.mkIL S A 0 0 0) (iinit_of (orc junk))).
  { unfold ilay_okA, ichunk_ok, istrm_ok, apart, sh_apart. cbn [Z_irep.il_S Z_irep.il_As Z_irep.il_Aw ii_top haII]. unfold ZA_SEGTOP.
    unfold USTACK_TOP, SEGTOP_A in *.
    split; [repeat split; lia|]. split; [repeat split; lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    intros NE. exfalso. apply NE. reflexivity. }
  pose proof (iinit_IST14A haII bsegs m7 S A 0 0 junk (ist14A_of_post bsegs m7 S A GA7) (ist14T_of_post bsegs m7 A GT7) GZ7 LOK) as HIST.
  destruct Z_iinit.zi_init_z as (EMSG & EADL & _ & _).
  change (i_init za) with zi_init.
  exists (Z_irep.mkIL S A 0 0 0), (iinit_of (orc junk)). cbn [Z_irep.il_S].
  split; [unfold ichunks; cbn [Z_irep.il_As Z_irep.il_Aw]; replace (is_window_blk (iinit_of (orc junk))) with (@None blk) by reflexivity; reflexivity|].
  split; [reflexivity|].
  split.
  { split; [| exact HIST].
    pose proof (proj1 (proj1 PRIV7)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as (_ & _ & _ & _ & _ & _ & L1 & _ & L2 & _).
    destruct (le8_of_bytes jrs) as (zrs & _ & Ers); [exact L2|].
    exists (wz 0), jdt, (wz zrs). cbn [Z_irep.il_S].
    apply (rw_cells_recast m7 _ _ _ PRIV7).
    - unfold izs_priv_cells. cbn [cells_wf cell_wf]. repeat split. exact L1.
    - unfold izs_priv_cells. cbn [cells_bytes cbytes Z_irep.il_As ii_zcalloc ii_zcfree haII]. rewrite EMSG, EADL. change (imsg_ptr haII MSG_NULL) with 0.
      rewrite Ers. reflexivity. }
  split; [apply IREL_init|]. split.
  { unfold ATY. iinit_red14A. split; [apply ty16_init|]. split; [apply ty16_init| apply ty32_init]. }
  (* B's PATIq is P/Z_irep's plus bk_ok (Z_zriA.PATIq_intro) *)
  apply PATIq_intro.
  - unfold Z_irep.PATIq. iinit_red14A. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [right; split; [reflexivity| left; reflexivity]|]. split; [unfold HEAD, FLAGS, HCRC; lia|]. split; [left; reflexivity|]. split; [left; reflexivity|].
    intros i Hi. unfold arr_make in Hi. rewrite arr_len_init in Hi. lia.
  - unfold bk_ok. iinit_red14A.
    match goal with |- _ <= _ <= bkmax ?y => pose proof (bkmax_range y) as BKR end. lia.
Qed.

End IINIT2.
