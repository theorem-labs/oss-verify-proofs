(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 183 of its 202 lines of code are new or changed and 1718 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_defl_finA.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_kitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflFast1 RefDeflFastM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_trkit Zg_defl_armsA Zg_defl_pshortA Zg_defl_hdr2A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FING.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

Definition DKFP2G (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y20 y22 y25 y26 y27 y28 y29 y30 y31 : word) (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m ->
    evt bsegs Q (MS (mkR (wz 0xa0d20) (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_S L)) y11 y12 y13 y14 y15 y16 y17
                         (wz (dl_As L + 48)) (wz (dl_As L)) y20 (wz SHB) y22 (wz (gsh (dl_As L + 48))) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZA_FLUSH_PENDING) fc None m (seg_rom bsegs)).
Definition DKFR2G (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y20 y22 y25 y26 y27 y28 y29 y30 y31 : word) (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m ->
    evt bsegs Q (MS (mkR (wz 0xa0d20) (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 y10 y11 y12 y13 y14 y15 y16 y17
                         (wz (dl_As L + 48)) (wz (dl_As L)) y20 (wz SHB) y22 (wz (gsh (dl_As L + 48))) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz 0xa0d20) fc None m (seg_rom bsegs)).

Lemma defl_fin_tailG : forall Σ c (Q : machine_state -> Prop) (X2 : deflate_state) F (fc : fcsr0)
    (z1 z5 z6 z7 z9 z10 z11 z12 z13 z14 z15 z16 z17 z20 z22 z25 z26 z27 z28 z29 z30 z31 : word) (k0 k128 : list byte) (mm : mem),
  DI Σ c X2 (spF L flush k0 k128) mm ->
  DKFP2G Σ c Q X2 ->
  evt bsegs Q (MS (mkR z1 (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) z5 z6 z7 (wz (dl_As L + 40)) z9 z10 z11 z12 z13 z14 z15 z16 z17 (wz (dl_As L + 48))
                   (wz (dl_As L)) z20 (wz SHB) z22 (wz (gsh (dl_As L + 48))) (wz (gsh (dl_As L + 8))) z25 z26 z27 z28 z29 z30 z31)
              F (wz 0xa0d18) fc None mm (seg_rom bsegs)).
Proof.
  intros until mm. intros DI3 KFP.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI3 as (DR3 & DOUT3 & ROOM3 & FR3 & ENV3 & PR3 & WM3 & ZSM). destruct ENV3 as [HA3 MI3 STK3 LOWf _ _ _ LVf _ ZSH3 _ LB3].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  unfold spF, deflA_saved in FR3. cbn [app] in FR3.
  zhide.
  zstep. zstep.
  unfold DKFP2G in KFP. eapply KFP. exact DI3.
Qed.

Lemma defl_fin_midG : forall Σ c (Q : machine_state -> Prop) (X s1 s2 : deflate_state) F (fc : fcsr0)
    (z1 z5 z6 z7 z9 z10 z11 z12 z13 z14 z15 z16 z17 z25 z26 z27 z28 z29 z30 z31 : word) (k0 k128 : list byte) (mm : mem),
  s2 = putShortMSB s1 (wrap32 (Z.shiftr (cs_adler (ds_strm X)) 16)) -> ds_strm s1 = ds_strm X ->
  0 <= ds_pending s1 -> ds_pending s1 + 4 <= 65536 -> ds_lit_bufsize s1 = 16384 -> 0 <= cs_adler (ds_strm X) < 2^64 ->
  DI Σ c s2 (spF L flush k0 k128) mm ->
  DKFP2G Σ c Q (put_adler s1) ->
  evt bsegs Q (MS (mkR z1 (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) z5 z6 z7 (wz (dl_As L + 40)) z9 z10 z11 z12 z13 z14 z15 z16 z17 (wz (dl_As L + 48))
                   (wz (dl_As L)) (wz (gsh (dl_S L + 96))) (wz SHB) (wz (dl_S L + 96)) (wz (gsh (dl_As L + 48))) (wz (gsh (dl_As L + 8))) z25 z26 z27 z28 z29 z30 z31)
              F (wz 0xa0d00) fc None mm (seg_rom bsegs)).
Proof.
  intros until mm. intros ES2 ES1 RP0 RP4 LBS RAD DI3 KFP.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI3 as (DR3 & DOUT3 & ROOM3 & FR3 & ENV3 & PR3 & WM3 & ZSM). destruct ENV3 as [HA3 MI3 STK3 LOWf _ _ _ LVf _ ZSH3 _ LB3].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zS _ _ LAY) as SEPzS. pose proof (la_zs _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  pose proof DR3 as [ZS3 ST3]. destruct ZS3 as (q1 & q2 & q3 & q4 & ZS3). unfold zs_call_cells, zs_priv_cells in ZS3. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS3.
  unfold ZA_ZCALLOC, ZA_ZCFREE in ZS3.
  assert (ESA : cs_adler (ds_strm s2) = cs_adler (ds_strm X)) by (rewrite ES2; unfold putShortMSB, put_byte; dsred; rewrite ES1; reflexivity). rewrite ESA in ZS3.
  assert (EP2 : ds_pending s2 = ds_pending s1 + 1 + 1) by (rewrite ES2; unfold putShortMSB, put_byte; dsred; reflexivity).
  assert (LBS2 : ds_lit_bufsize s2 = 16384) by (rewrite ES2; unfold putShortMSB, put_byte; dsred; exact LBS).
  unfold spF, deflA_saved in FR3. cbn [app] in FR3.
  remember (cs_adler (ds_strm X)) as a eqn:Ea.
  assert (EUa : bv_unsigned (wz a) = a) by (apply unsigned_lit; lia).
  zhide.
  zstep. slT.
  rd_lo2 ZS3 96%nat. zstep. rewrite ?zx16_as_wz, ?EUa. zstep. zstep. clear RD.
  eapply (defl_pshortG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q s2 (a mod 2^16) (Z.land a 65535) 0xa0d18 (spF L flush k0 k128));
    [exact DI3| reflexivity| | | lia| lia| exact LBS2| lia| reflexivity|].
  { change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small. pose proof (Z.mod_pos_bound a (2^16) ltac:(lia)). lia. }
  { change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound a (2^16) ltac:(lia)). lia. }
  intros m2 u5 u6 u10 u11 u12 u13 u14 u15 u16 u17 DI4.
  eapply (defl_fin_tailG Σ c Q (put_adler s1)); [| exact KFP].
  replace (put_adler s1) with (putShortMSB s2 (Z.land a 65535)); [exact DI4|]. unfold put_adler. rewrite ES1, <- Ea, ES2. reflexivity.
Qed.

Lemma defl_fin1G : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  - 2 <= ds_wrap X <= 2 -> ds_wrap X <> 2 ->
  (flush = 4 -> 0 < ds_wrap X -> 0 <= ds_pending X /\ ds_pending X + 4 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64 /\ ds_lit_bufsize X = 16384) ->
  (flush <> 4 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) X) ->
  (flush = 4 -> ds_wrap X <= 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 1) X) ->
  (flush = 4 -> 0 < ds_wrap X -> DKFP2G Σ c Q (put_adler X)) ->
  DKF RT Σ0 L flush rest0 lo r me Σ c Q X.
Proof.
  intros Σ c Q X RW W2 TRL KOK KEND KFP. unfold DKF, DKG. intros x10 F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HFL _ _]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL.
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zS _ _ LAY) as SEPzS. pose proof (la_zs _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (st_A _ _ _ _ _ _ ST) as GA. open_A GA.
  assert (RW' : - 2^31 <= ds_wrap X < 2^31) by lia.

  assert (X1F : forall b, ds_pending (putShortMSB X b) = ds_pending X + 1 + 1 /\ ds_strm (putShortMSB X b) = ds_strm X /\ ds_lit_bufsize (putShortMSB X b) = ds_lit_bufsize X).
  { intros b. unfold putShortMSB, put_byte. dsred. repeat split; reflexivity. }
  unfold spF, deflA_saved in FR. cbn [app] in FR. unfold ZA_DEFL_FIN.
  zhide.
  zstep. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  -
    zstep. zstep. unfold DKE in KOK. eapply (KOK ltac:(lia)) with (spc := spF L flush j0 j128); [exact DI0| reflexivity].
  - assert (F4 : flush = 4) by lia. specialize (KEND F4). specialize (KFP F4). specialize (TRL F4). clear KOK.

    zstep. ck3. sl. zs.
    assert (HW : ds_wrap X = -2 \/ ds_wrap X = -1 \/ ds_wrap X = 0 \/ ds_wrap X = 1) by lia.
    destruct HW as [EW|[EW|[EW|EW]]]; rewrite EW; zstep; closed_br.
    1,2,3: zstep; zstep; unfold DKE in KEND; eapply (KEND ltac:(lia)) with (spc := spF L flush j0 j128); [exact DI0| reflexivity].
    assert (WP : 0 < ds_wrap X) by lia. specialize (KFP WP). destruct (TRL WP) as (RP0 & RP4 & RAD & LBS). clear KEND TRL.
    remember (cs_adler (ds_strm X)) as a eqn:Ea.
    assert (R2 : 0 <= Z.shiftr a 16 < 2^48) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (EU2 : bv_unsigned (wz (Z.shiftr a 16)) = Z.shiftr a 16) by (apply unsigned_lit; lia).

    zstep. ck3. slT. zstep. zstep. zstep. closed_br.
    zstep. zs. rewrite ?sx32_as_wz, ?EU2, ?Z.add_0_r. zstep. zstep.
    eapply (defl_pshortG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X (bv_swrap 32 (Z.shiftr a 16)) (wrap32 (Z.shiftr a 16)) 0xa0d00 (spF L flush j0 j128));
      [exact DI0| reflexivity| | apply wrap32_range| lia| lia| exact LBS| lia| reflexivity|].
    { rewrite swrap32_mod32, wrap32_mod. reflexivity. }
    intros m1 u5 u6 u10 u11 u12 u13 u14 u15 u16 u17 DI1.
    destruct (X1F (wrap32 (Z.shiftr a 16))) as (P1 & T1 & B1).
    eapply (defl_fin_midG Σ c Q X X); [rewrite Ea; reflexivity| reflexivity| exact RP0| exact RP4| exact LBS| rewrite <- Ea; exact RAD| rewrite <- Ea; exact DI1| exact KFP].
Qed.

Lemma defl_fin2G : forall Σ c (Q : machine_state -> Prop) (s2 : deflate_state),
  ds_wrap s2 = 1 -> 0 <= ds_pending s2 < 2^64 ->
  (ds_pending s2 = 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 1) (set_wrap s2 (- ds_wrap s2))) ->
  (ds_pending s2 <> 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) (set_wrap s2 (- ds_wrap s2))) ->
  DKFR2G Σ c Q s2.
Proof.
  intros Σ c Q s2 EW RPF KT1 KT0. unfold DKFR2G. intros F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zs _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c s2 _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUg.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (st_A _ _ _ _ _ _ ST) as GA. open_A GA.
  pose proof (unbox _ ROOM) as RM0.
  assert (RW2 : - 2^31 <= ds_wrap s2 < 2^31) by lia.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  zhide.
  zstep. sl. zs. rewrite EW. zstep. closed_br. zstep. sl. zs. zs. name_mem mE.
  zstep. zstep. sl. zstep.
  assert (DIE : DI Σ c (set_wrap s2 (- ds_wrap s2)) (spF L flush j0 j128) mE).
  { apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c s2 _ m mE _ _ DI0 MU WM); [assumption| exact STK| assumption| | | dsred; exact ROOM| unfold spF, deflA_saved; cbn [app]; exact FR].
    - split; [exists zp1, zp2, zp3, zresv; dsred; exact ZS|].
      clear GA0 || idtac. open_DST ST. clear GA0. tr_groupsA MUg. rewrite EW.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0].
    - dsred. apply (dout_agree bsegs m mE L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mE _ _ MUg); [lia| lia| cbn [disjoint_from]; slia]. }
  destruct (Z.eq_dec (ds_pending s2) 0) as [P0|PN].
  - rewrite P0. zstep. zstep. unfold DKE in KT1. eapply (KT1 P0) with (spc := spF L flush j0 j128); [exact DIE| reflexivity].
  - zstep. replace (ds_pending s2 <? 1) with false by (symmetry; apply Z.ltb_ge; lia). change (Z.b2z false) with 0.
    zstep. unfold DKE in KT0. eapply (KT0 PN) with (spc := spF L flush j0 j128); [exact DIE| reflexivity].
Qed.
End FING.
