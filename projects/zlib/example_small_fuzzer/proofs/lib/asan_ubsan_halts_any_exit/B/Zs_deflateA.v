(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)



(* Modified by Theorem Labs, 2026-12. Expose the shared stream assertion at the representation rewrite. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS Arr Frame Mem MState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_defl_iface Z_dkit Z_deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Z_defl_path Zg_defl_path2 Zs_defl_pathg2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe RefDeflateRel BoundFw BoundCall BoundPat ZApiInst ZApiOk ZTaint ZPat.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs RT_iface RT_freelift D_defs D_kit D_libiface D_clx L_libA Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA ZA_env Z_zrdA Z_defl_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Zg_defl_ifaceA Zg_defl_iface2A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation dl_io := P.Z_deflate.dl_io.
Notation czc := P.Z_deflate.czc.
Notation cd0 := P.Z_deflate.cd0.

Lemma zs_to_bytes_app : forall l1 l2, to_bytes (l1 ++ l2) = to_bytes l1 ++ to_bytes l2.
Proof. intros. unfold to_bytes. apply map_app. Qed.
Lemma zs_to_bytes_firstn : forall n l, to_bytes (firstn n l) = firstn n (to_bytes l).
Proof. intros. unfold to_bytes. symmetry. apply firstn_map. Qed.
Lemma zs_to_bytes_skipn : forall n l, to_bytes (skipn n l) = skipn n (to_bytes l).
Proof. intros. unfold to_bytes. symmetry. apply skipn_map. Qed.
Lemma zs_to_bytes_length : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.

Lemma zs_DST_io : forall (m : mem) L s ni no, DST haI bsegs m L s -> DST haI bsegs m (dl_io L ni no) s.
Proof.
  intros m L s ni no [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay]. destruct L as [LS LAs LAw LAp LAh LAb LNI LNO].
  unfold P.Z_deflate.dl_io. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab].
  constructor; [exact HA| exact HB0| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap| exact Hdep
               | exact Hwin| exact Hprev| exact Hhead| exact Hpend| exact Hlens |].
  destruct Hlay. constructor; cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab] in *; assumption.
Qed.
Lemma zs_DST_io_back : forall (m : mem) L s ni no, DST haI bsegs m (dl_io L ni no) s -> DST haI bsegs m L s.
Proof.
  intros m L s ni no [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay]. destruct L as [LS LAs LAw LAp LAh LAb LNI LNO].
  unfold P.Z_deflate.dl_io in *. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab] in *.
  constructor; [exact HA| exact HB0| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap| exact Hdep
               | exact Hwin| exact Hprev| exact Hhead| exact Hpend| exact Hlens |].
  destruct Hlay. constructor; cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab] in *; assumption.
Qed.

Lemma costg_le_cost64 : forall d, 0 <= ds_lookahead d <= 65798 -> 0 <= cs_avail_in (ds_strm d) <= 1 ->
  ZA_DEFL_COSTG d <= ZA_DEFLATE_COST.
Proof.
  intros d H A. unfold ZA_DEFL_COSTG, za_slow_costg, ZA_DEFLATE_COST.
  assert (X : (49152 + 3 * (ds_lookahead d + cs_avail_in (ds_strm d))) / 49149 <= 246549 / 49149) by (apply Z.div_le_mono; lia).
  change (246549 / 49149) with 5 in X. lia.
Qed.

Lemma czc_pathB : forall (sa : deflate_state) (d : list Z) (x : dstream) (ai ao flush : Z),
  DREL sa x -> PAT sa -> zstrm_okP (dz_z x) -> 0 <= ai <= 1 -> zs_total_in (dz_z x) + ai <= asan_ubsan_halts_any_exit.Z.ZIface.zlength d -> 0 <= ao <= 1 ->
  Forall (fun c => 0 <= c < 256) d -> (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  B.Z_defl_path.defl_path (zc_input (czc d x ai ao)) flush (deflate_core (cd0 sa d x ai ao) flush) (cd0 sa d x ai ao).
Proof.
  intros sa d x ai ao flush DR PT ZOK HAI HTIN HAO HD HFL.
  destruct (DREL_facts sa x DR) as (_ & HDD & _).
  apply (B.Z_defl_path.defl_path_intro sa (czc d x ai ao) flush HDD); [| exact PT| exact HFL| |].
  - eapply P.Z_deflate.czc_wf; eassumption.
  - rewrite (P.Z_deflate.czc_len d x ai ao ZOK HAI HTIN). lia.
  - unfold P.Z_deflate.czc. cbn. lia.
Qed.

Local Transparent the_zapi.

Section CLOSE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HDIN : deflate_in_cpsG2 RT.

Theorem deflate_proofG2A : forall R : zrepsA, Zlib_iface.zr_dA R = Z_zrdA.zr_dA -> deflate_cpsA RT R.
Proof.
  intros R RD. unfold deflate_cpsA.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S D C cl ch d out ds ai ao flush p1 p2 lo.
  intros FDO MST -> -> TP HFL ZP ZR LVch SOK ENV LIB PB PF PD DCH CO CL CP CCH SBC SBD SDC HAI HTIN HAO ROOM CRED.
  Zlib_iface.expose_stream_state. rewrite RD in ZR |- *.
  cbn [d_total_in d_total_out d_deflate the_zapi zinst] in *.
  destruct ZR as (L & sa & ECH & ES & DQ & DR & PT & ZOK). subst ch.
  pose proof ENV as (ART0 & MI0 & ST0 & LOW & DEPTH & TOP & AL & SP0 & FRS).
  pose proof SOK as (S8 & (f & k & INf & Ff1 & Ff2) & ACC). unfold ZS_SIZEOF in Ff2, ACC.
  pose proof (af_sp0_range RT AF Σ m ART0) as SPR. pose proof (af_sp0_win RT AF Σ m ART0) as SPW.
  pose proof (af_frames_range RT AF Σ m f k ART0 INf) as (Ff0 & FfR & _ & FfL). pose proof (fs_size_nonneg k) as FSZ.
  pose proof (proj1 (af_fshadow_apart RT AF Σ m f k ART0 INf)) as FSH.
  destruct DCH as (pd & kd & INd & Pd1 & Pd2). pose proof (af_live_range RT AF Σ m pd kd ART0 INd) as (RD0 & RD1 & RD2).
  destruct CCH as (pc & kc & INc & Pc1 & Pc2). pose proof (af_live_range RT AF Σ m pc kc ART0 INc) as (RC0 & RC1 & RC2).
  apply box in RD2. apply box in RC2.
  assert (YSd : Box (f + fs_size k <= pd \/ pd + kd <= f)) by (apply box; exact (FfL pd kd INd)).
  assert (YSc : Box (f + fs_size k <= pc \/ pc + kc <= f)) by (apply box; exact (FfL pc kc INc)).
  assert (YZc : Box (pc + kc <= shad f \/ shad (f + fs_size k) <= pc)) by (apply box; exact (FSH pc kc INc)). clear FfL FSH.
  pose proof (shad_mono f S Ff1) as SM1. pose proof (shad_mono (S + 8 * 14) (f + fs_size k) ltac:(lia)) as SM2. rewrite (shad_add8 S 14 S8) in SM2.
  unfold USTACK_TOP, STACK_WIN, SEGTOP_A, ZA_STACK in *.
  unfold Prelim.zlength in *.

  assert (HDL : asan_ubsan_halts_any_exit.Z.ZIface.zlength d < 2 ^ 63) by (unfold asan_ubsan_halts_any_exit.Z.ZIface.zlength; clear - Pd1 Pd2 RD1 PD SPR; lia).
  assert (HTIN' : zs_total_in (dz_z ds) + ai <= asan_ubsan_halts_any_exit.Z.ZIface.zlength d) by (unfold asan_ubsan_halts_any_exit.Z.ZIface.zlength; exact HTIN).
  pose proof (P.Z_deflate.zd_call_facts sa d ds ai ao flush DR PT ZOK HAI HTIN' HDL HAO PF HFL) as FACTS.
  pose proof (czc_pathB sa d ds ai ao flush DR PT ZOK HAI HTIN' HAO PF HFL) as PATH.
  pose proof (P.Z_deflate.czc_len d ds ai ao ZOK HAI HTIN') as LAI.
  pose proof (B.Zs_defl_pathg2.defl_path_g2 _ _ _ _ PATH) as PATHG.
  cbv zeta in FACTS.
  destruct (zd_deflate d ds ai ao flush) as [[[[x' ai'] ao'] bs] rc]. cbn [fst snd] in ROOM.
  remember (fst (deflate_core (cd0 sa d ds ai ao) flush)) as sF eqn:EsF.
  remember (snd (deflate_core (cd0 sa d ds ai ao) flush)) as rcF eqn:ErcF.
  destruct FACTS as (DR' & PT' & ZOK' & Erc & Ebs & Etin' & Etout' & Emsg' & Edt' & Ead' & TI & NI & AI & Eai' & TO & AOU & Eao' & LBS & BSB).

  set (tin := zs_total_in (dz_z ds)) in *. set (tout := zs_total_out (dz_z ds)) in *.
  pose proof ZOK as (Rti & Rto & _). fold tin in Rti. fold tout in Rto.
  unfold asan_ubsan_halts_any_exit.Z.ZIface.zlength in *.
  assert (LOUT : length (to_bytes out) = length out) by apply zs_to_bytes_length.

  pose proof (st_lay _ _ _ _ _ _ (proj2 DQ)) as LAY. pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct L as [LS LAs LAw LAp LAh LAb LNI LNO]. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NI dl_NO dchunks] in *. subst LS.
  set (L' := dl_io (Z_drep.mkDL S LAs LAw LAp LAh LAb LNI LNO) (D + tin) (C + tout)).
  assert (EL' : L' = Z_drep.mkDL S LAs LAw LAp LAh LAb (D + tin) (C + tout)) by reflexivity.

  assert (Yb : Box ((LAb + 65536 <= C \/ C + cl <= LAb) /\ (LAb + 65536 <= D \/ D + Z.of_nat (length d) <= LAb)))
    by (apply box; split; [exact (SBC _ ltac:(left; reflexivity))| exact (SBD _ ltac:(left; reflexivity))]).
  assert (Yh : Box ((LAh + 65536 <= C \/ C + cl <= LAh) /\ (LAh + 65536 <= D \/ D + Z.of_nat (length d) <= LAh)))
    by (apply box; split; [exact (SBC _ ltac:(right; left; reflexivity))| exact (SBD _ ltac:(right; left; reflexivity))]).
  assert (Yp : Box ((LAp + 65536 <= C \/ C + cl <= LAp) /\ (LAp + 65536 <= D \/ D + Z.of_nat (length d) <= LAp)))
    by (apply box; split; [exact (SBC _ ltac:(do 2 right; left; reflexivity))| exact (SBD _ ltac:(do 2 right; left; reflexivity))]).
  assert (Yw : Box ((LAw + 65536 <= C \/ C + cl <= LAw) /\ (LAw + 65536 <= D \/ D + Z.of_nat (length d) <= LAw)))
    by (apply box; split; [exact (SBC _ ltac:(do 3 right; left; reflexivity))| exact (SBD _ ltac:(do 3 right; left; reflexivity))]).
  assert (Ys : Box ((LAs + 5968 <= C \/ C + cl <= LAs) /\ (LAs + 5968 <= D \/ D + Z.of_nat (length d) <= LAs)))
    by (apply box; split; [exact (SBC _ ltac:(do 4 right; left; reflexivity))| exact (SBD _ ltac:(do 4 right; left; reflexivity))]).
  clear SBC SBD.
  apply box in SDC.

  
  pose proof (proj1 (af_acc_live RT AF Σ m pc kc ART0 INc)) as WRc.
  assert (OALL : u8arr bsegs m C (to_bytes out)).
  { split; [exact CO|]. rewrite LOUT. apply (wr_at_sub m pc kc); [exact WRc| lia| lia| lia]. }
  pose proof OALL as CO'. rewrite <- (firstn_skipn (Z.to_nat tout) (to_bytes out)) in CO'. apply u8arr_app in CO'. destruct CO' as [OPRE OREST].
  rewrite length_firstn, Nat.min_l in OREST by (clear - LOUT CL ROOM LBS Rto; lia).
  replace (Z.of_nat (Z.to_nat tout)) with tout in OREST by (clear - Rto; lia).
  remember (skipn (Z.to_nat tout) (to_bytes out)) as rest0 eqn:Erest0.
  assert (LR0 : Z.of_nat (length rest0) = cl - tout) by (subst rest0; rewrite length_skipn; clear - LOUT CL ROOM LBS Rto; lia).

  assert (DREP0 : DREP haI bsegs m L' (cd0 sa d ds ai ao)).
  { split.
    - destruct (proj1 DQ) as (p3 & resv & ZQ). exists p1, p2, p3, resv.
      assert (ZS : rw_cells bsegs m S (zs_pub (D + tin) ai tin (C + tout) ao tout p1 p2 ++ zs_priv_cells haI (Z_drep.mkDL S LAs LAw LAp LAh LAb LNI LNO) (zs_msg (dz_z ds)) (zs_data_type (dz_z ds)) (zs_adler (dz_z ds)) p3 resv)).
      { apply (proj2 (Startup_glue.rw_cells_app bsegs m S _ _)). split; [exact ZP|].
        lazymatch goal with |- rw_cells _ _ (_ + Z.of_nat ?n) _ => replace (Z.of_nat n) with 48 by reflexivity end. exact ZQ. }
      rewrite EL'. unfold zs_call_cells, zs_priv_cells, P.Z_deflate.cd0, P.Z_deflate.czc, zd_zcall.
      cbn [dl_S dl_As dl_NI dl_NO ds_strm set_strm cstrm_of_call zc_input zc_avail_out zc_strm
        cs_next_in cs_avail_in cs_total_in cs_out_rev cs_avail_out cs_total_out cs_msg cs_data_type cs_adler length Z.of_nat app].
      unfold zs_pub, zs_priv_cells in ZS. cbn [app dl_As] in ZS.
      unfold P.Z_deflate.czc, zd_zcall in LAI. cbn [zc_input] in LAI. fold tin. fold tout. unfold asan_ubsan_halts_any_exit.Z.ZIface.zlength. rewrite LAI.
      close_cells ZS.
    - apply zs_DST_io. apply DST_set_strm; [intros H; exact H| exact (proj2 DQ)]. }

  assert (DIN0 : din bsegs m L' (zc_input (czc d ds ai ao))).
  { rewrite EL'. unfold din, P.Z_deflate.czc, zd_zcall. cbn [dl_NI zc_input]. unfold zfirstn, zskipn, zb8. fold tin.
    rewrite <- firstn_map, <- skipn_map. change (map (Z_to_bv 8) d) with (to_bytes d).
    replace (D + tin) with (D + Z.of_nat (Z.to_nat tin)) by (clear - Rti; lia).
    pose proof PB as PB'. rewrite <- (firstn_skipn (Z.to_nat tin) (to_bytes d)) in PB'. apply bytes_at_app in PB'. destruct PB' as [_ PB'].
    rewrite length_firstn, Nat.min_l in PB' by (rewrite zs_to_bytes_length; clear - Rti HTIN HAI; lia).
    rewrite <- (firstn_skipn (Z.to_nat ai) (skipn (Z.to_nat tin) (to_bytes d))) in PB'. apply bytes_at_app in PB'. exact (proj1 PB'). }
  assert (DOUT0 : dout bsegs m L' rest0 (ds_strm (cd0 sa d ds ai ao))).
  { rewrite EL'. unfold dout, outv, P.Z_deflate.cd0, P.Z_deflate.czc, zd_zcall.
    cbn [dl_NO ds_strm set_strm cstrm_of_call cs_out_rev rev zb8 map length skipn app]. exact OREST. }

  assert (ENVd : denvA RT Σ m L' (bv_unsigned sp) lo).
  { rewrite EL'. constructor; cbn [dl_S dchunks dl_As dl_Aw dl_Ap dl_Ah dl_Ab].
    - exact ART0. - exact MI0. - exact ST0. - unfold STACK_WIN. exact LOW. - unfold USTACK_TOP. exact TOP. - exact AL. - exact SP0.
    - exact LVch.
    - exists f, k. split; [exact INf| split; [exact Ff1| exact Ff2]].
    - apply (zsh_of_acc m S 14 S8); [clear - RS; lia| clear - RS; lia| change (8 * Z.of_nat 14) with 112; exact ACC].
    - exact FRS.
    - exact LIB. }
  pose proof (denvA_geom RT AF Σ m L' (bv_unsigned sp) lo ENVd) as GEO. rewrite EL' in GEO. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab] in GEO.
  destruct GEO as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  assert (BEL : dlay_below L' lo (bv_unsigned sp)).
  { rewrite EL'. unfold dlay_below. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab]. clear - G_LOS G_SLO G_As G_Aw G_Ap G_Ah G_Ab DEPTH. lia. }
  assert (IO : dio_sep haI L' (asan_ubsan_halts_any_exit.Z.ZIface.zlength (zc_input (czc d ds ai ao))) (Z.of_nat (length rest0)) lo).
  { pose proof (P.Z_deflate.czc_len d ds ai ao ZOK HAI HTIN') as LAI2. rewrite LAI2, LR0. rewrite EL'.
    pose proof (unbox _ Yb) as [Xb1 Xb2]. pose proof (unbox _ Yh) as [Xh1 Xh2]. pose proof (unbox _ Yp) as [Xp1 Xp2]. pose proof (unbox _ Yw) as [Xw1 Xw2]. pose proof (unbox _ Ys) as [Xs1 Xs2].
    constructor; cbn [dl_NI dl_NO dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab di_top haI]; unfold apart, sh_apart, ZA_SEGTOP.
    - clear - PD Pd1 Pd2 RD1 LOW Rti HAI HTIN. lia.
    - clear - CP HAO Pc1 Pc2 RC1 LOW Rto ROOM LBS CL LOUT. lia.
    - pose proof (unbox _ RC2) as X. clear - X Pc1 Pc2 Rto ROOM LBS CL LOUT. lia.
    - pose proof (unbox _ SDC) as X. clear - X Rti Rto HAI HTIN ROOM LBS CL LOUT. lia.
    - clear - Xs2 Rti HAI HTIN. lia. - clear - Xw2 Rti HAI HTIN. lia. - clear - Xp2 Rti HAI HTIN. lia. - clear - Xh2 Rti HAI HTIN. lia. - clear - Xb2 Rti HAI HTIN. lia.
    - pose proof (unbox _ YSd) as X. clear - X Pd1 Pd2 Ff1 Ff2 Rti HAI HTIN. lia.
    - clear - Xs1 Rto ROOM LBS CL LOUT. lia. - clear - Xw1 Rto ROOM LBS CL LOUT. lia. - clear - Xp1 Rto ROOM LBS CL LOUT. lia. - clear - Xh1 Rto ROOM LBS CL LOUT. lia. - clear - Xb1 Rto ROOM LBS CL LOUT. lia.
    - pose proof (unbox _ YSc) as X. clear - X Pc1 Pc2 Ff1 Ff2 Rto ROOM LBS CL LOUT. lia.
    - pose proof (unbox _ YZc) as X. clear - X Pc1 Pc2 SM1 SM2 Ff2 Rto ROOM LBS CL LOUT. lia. }
  assert (ROOM' : (length (cs_out_rev (ds_strm (fst (deflate_core (cd0 sa d ds ai ao) flush)))) <= length rest0)%nat).
  { rewrite <- EsF. clear - ROOM LBS LR0. lia. }
  destruct (DREL_facts sa ds DR) as (_ & HDD & _).
  assert (SYE : ds_sym_end (cd0 sa d ds ai ao) = 49149).
  { unfold P.Z_deflate.cd0. cbn [ds_sym_end set_strm]. rewrite (df_symend _ (proj1 HDD)), (pt_lbs _ PT). reflexivity. }
  assert (LA0 : 0 <= ds_lookahead (cd0 sa d ds ai ao) <= 65798).
  { unfold P.Z_deflate.cd0. cbn [ds_lookahead set_strm]. pose proof (df_look _ (proj1 HDD)). pose proof (df_sl _ (proj1 HDD)). pose proof (df_strstart _ (proj1 HDD)).
    pose proof (pt_ws _ PT). lia. }
  assert (AIN : 0 <= cs_avail_in (ds_strm (cd0 sa d ds ai ao)) <= 1).
  { unfold P.Z_deflate.cd0, P.Z_deflate.czc, zd_zcall. cbn [ds_strm set_strm cstrm_of_call cs_avail_in zc_input].
    unfold P.Z_deflate.czc, zd_zcall in LAI. cbn [zc_input] in LAI. unfold asan_ubsan_halts_any_exit.Z.ZIface.zlength in LAI.
    unfold asan_ubsan_halts_any_exit.Z.ZIface.zlength, Prelim.zlength in *. lia. }
  pose proof (costg_le_cost64 (cd0 sa d ds ai ao) LA0 AIN) as CLE.

  intros T c Hc Hk.
  apply (HDIN Σ PMc ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
           L' (cd0 sa d ds ai ao) flush (zc_input (czc d ds ai ao)) rest0 lo FDO MST).
  - rewrite EL'. reflexivity.
  - reflexivity.
  - exact TP.
  - exact DREP0.
  - exact DIN0.
  - exact DOUT0.
  - exact ENVd.
  - unfold ZA_DEFL_STACK, RT_STACK. clear - DEPTH. lia.
  - clear - CRED CLE. lia.
  - exact BEL.
  - exact IO.
  - right. exists pd, kd. split; [exact INd|]. rewrite EL'. cbn [dl_NI].
    pose proof (P.Z_deflate.czc_len d ds ai ao ZOK HAI HTIN') as LAI2. rewrite LAI2. clear - Pd1 Pd2 Rti HAI HTIN. lia.
  - right. exists pc, kc. split; [exact INc|]. rewrite EL'. cbn [dl_NO]. rewrite LR0. clear - Pc1 Pc2 Rto ROOM LBS CL LOUT. lia.
  - clear - HFL. destruct HFL as [E|E]; rewrite E; [left; reflexivity| right; left; reflexivity].
  - exact SYE.
  - exact (proj1 LA0).
  - exact PATHG.
  - exact ROOM'.
  - exact Hc.
  - intros c' (Σ' & Hc' & SAME). clear Hc. apply Hk. cbv beta iota. exists Σ'.
    rewrite <- EsF, <- ErcF in Hc'. rewrite <- EsF in ROOM'.
    destruct (ASTA_unpack RT Σ' _ _ c' Hc') as (ms' & (v & m' & RST & RA & PRES & -> & DREP' & DOUT') & Hc''). clear Hc'.
    destruct DREP' as [ZS' ST']. destruct ZS' as (q1 & q2 & q3 & qr & ZS').
    rewrite EL' in ZS'. unfold zs_call_cells, zs_priv_cells in ZS'. cbn [dl_S dl_NI dl_NO dl_As app] in ZS'.
    lazymatch type of ZS' with rw_cells _ _ _ ?cs =>
      let a := eval cbv beta iota delta [firstn] in (firstn 8 cs) in let b' := eval cbv beta iota delta [skipn] in (skipn 8 cs) in
      change (rw_cells bsegs m' S (a ++ b')) in ZS' end.
    apply Startup_glue.rw_cells_app in ZS'. destruct ZS' as [ZP' ZQ'].
    lazymatch type of ZQ' with rw_cells _ _ (_ + Z.of_nat ?n) _ => replace (Z.of_nat n) with 48 in ZQ' by reflexivity end.
    rewrite EL' in DOUT'. unfold dout in DOUT'. cbn [dl_NO] in DOUT'.
    assert (TOX : cs_total_out (ds_strm sF) = tout + Z.of_nat (length (cs_out_rev (ds_strm sF)))).
    { rewrite TO. apply wrap64_id.
      clear - Rto ROOM LBS CL LOUT Pc1 Pc2 RC1 SPR CP. unfold asan_ubsan_halts_any_exit.Z.ZIface.zlength, Prelim.zlength in *. lia. }
    exists q1, q2. split; [| unfold za_same in SAME |- *; clear - SAME CLE;
                             destruct SAME as (Z1 & Z2 & Z3 & Z4); split; [exact Z1| split; [exact Z2| split; [exact Z3| lia]]]].
    eapply ASTA_conseq; [exact Hc''|]. intros ms <-. exists m'.
    split; [rewrite Erc; unfold wint; exact RST|].
    split; [exact RA|].
    split.
    { pose proof (unbox _ RC2) as XI.
      intros y Hy OUT. cbn [map app fst snd outside dchunks dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab] in OUT. unfold ZS_SIZEOF in OUT.
      destruct OUT as (OS & OO & Ob & Oh & Op & Ow & Os & _).
      pose proof (bv_unsigned_in_range 64 y) as Ry. unfold bv_modulus in Ry. cbn in Ry.
      destruct (Z.lt_ge_cases (bv_unsigned y) lo) as [YLO|YLO].
      2:{ destruct (Z.lt_ge_cases (bv_unsigned y) (bv_unsigned sp)) as [YSP|YSP].
          - exfalso. destruct Hy as [H|[H|[H|[H|H]]]].
            + unfold USTACK_TOP in H. clear - H YSP. lia.
            + pose proof (client_static_range _ H) as X. unfold SEGTOP_A in X. clear - X YLO G_LOS. lia.
            + destruct H as (p & n & Hin & Hr). pose proof (af_live_range RT AF Σ m p n ART0 Hin) as (_ & X & _). unfold STACK_WIN in X. clear - X Hr YLO LOW. lia.
            + destruct H as (f' & k' & Hin & Hr). pose proof (af_frames_range RT AF Σ m f' k' ART0 Hin) as (_ & X & _). pose proof (fs_size_nonneg k') as X1.
              unfold STACK_WIN in X. clear - X X1 Hr YLO LOW. lia.
            + destruct H as (f' & k' & Hin & Hr). pose proof (af_frames_range RT AF Σ m f' k' ART0 Hin) as (X0 & X & _). pose proof (fs_size_nonneg k') as X1.
              unfold STACK_WIN in X. unfold shad, SHB in Hr. clear - X0 X1 X Hr YLO LOW SPR G_LOS. Z.div_mod_to_equations. lia.
          - apply PRES; [exact Hy|]. rewrite EL'. unfold slow_W. cbn [outside dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NO].
            clear - YSP YLO G_SLO G_As G_Aw G_Ap G_Ah G_Ab LR0 Pc2 RC1 LOW HAO Rto ROOM LBS CL LOUT. repeat split; lia. }
      destruct (Z.le_gt_cases (C + tout + Z.of_nat (length bs)) (bv_unsigned y)) as [H1|H1]; [destruct (Z.lt_ge_cases (bv_unsigned y) (C + cl)) as [H2|H2]|].
      - set (i := Z.to_nat (bv_unsigned y - (C + tout))).
        assert (Ei : wa (C + tout + Z.of_nat i) = y) by (subst i; apply bv_eq; rewrite wa_unsigned by (clear - H1 H2 Ry LBS CP Rto; lia); clear - H1 H2 Ry LBS CP Rto; lia).
        destruct OREST as [(_ & _ & B1) _]. destruct DOUT' as [(_ & _ & B2) _].
        assert (Li : (i < length rest0)%nat) by (subst i; clear - H1 H2 LR0 LBS Rto; lia).
        pose proof (B1 i Li) as Q1. pose proof (B2 i ltac:(rewrite outv_length; [exact Li| exact ROOM'])) as Q2.
        rewrite (P.Z_deflate.nth_error_outv_tail rest0 _ i ROOM') in Q2 by (subst i; clear - H1 LBS Rto CP; lia).
        rewrite Ei in Q1, Q2.
        assert (ROM : seg_rom bsegs y = None) by (apply fn_seg_rom_off; unfold img_hull_lo, img_hull_hi; clear - XI H1 H2 CP LBS Pc1 Pc2 Rto; lia).
        unfold mrd in Q1, Q2. rewrite ROM in Q1, Q2. rewrite <- Q1 in Q2. destruct (m y), (m' y); congruence.
      - apply PRES; [exact Hy|]. rewrite EL'. unfold slow_W. cbn [outside dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NO].
        refine (conj _ (conj OS (conj Os (conj Ow (conj Op (conj Oh (conj Ob (conj _ I)))))))); [clear - YLO; lia| clear - H2 LR0 Rto; lia].
      - destruct (Z.lt_ge_cases (bv_unsigned y) (C + tout)) as [H3|H3].
        + apply PRES; [exact Hy|]. rewrite EL'. unfold slow_W. cbn [outside dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NO].
          refine (conj _ (conj OS (conj Os (conj Ow (conj Op (conj Oh (conj Ob (conj _ I)))))))); [clear - YLO; lia| clear - H3; lia].
        + exfalso. clear - OO H1 H3. lia. }
    split.
    { unfold zs_pub. rewrite Etin', Etout', Eai', Eao', TOX. rewrite ?LBS. close_cells ZP'. }
    split.
    { apply (zr_dA_intro m' (Z_drep.mkDL S LAs LAw LAp LAh LAb LNI LNO) sF x').
      - split; [| apply (zs_DST_io_back m' (Z_drep.mkDL S LAs LAw LAp LAh LAb LNI LNO) sF (D + tin) (C + tout)); exact ST'].
        exists q3, qr. rewrite Emsg', Edt', Ead'. unfold zs_priv_cells. cbn [dl_S dl_As]. exact ZQ'.
      - exact DR'.
      - exact PT'.
      - exact ZOK'. }
    
    assert (OPRE' : u8arr bsegs m' C (firstn (Z.to_nat tout) (to_bytes out))).
    { eapply ZG_dview.u8arr_agree; [exact OPRE|]. rewrite length_firstn, Nat.min_l by (clear - LOUT CL ROOM LBS Rto; lia).
      intros a Ha. replace (Z.of_nat (Z.to_nat tout)) with tout in Ha by (clear - Rto; lia).
      pose proof (unbox _ RC2) as XI.
      assert (EA : bv_unsigned (wa a) = a) by (apply wa_unsigned; clear - Ha CP Pc1 Pc2 RC1 SPR XI Rto ROOM LBS CL LOUT; lia).
      apply PRES.
      - right; right; left. exists pc, kc. split; [exact INc|]. rewrite EA. clear - Ha Pc1 Pc2 Rto ROOM LBS CL LOUT; lia.
      - rewrite EA, EL'. unfold slow_W. cbn [outside dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NO].
        pose proof (unbox _ Yb) as [Xb1 _]. pose proof (unbox _ Yh) as [Xh1 _]. pose proof (unbox _ Yp) as [Xp1 _].
        pose proof (unbox _ Yw) as [Xw1 _]. pose proof (unbox _ Ys) as [Xs1 _]. pose proof (unbox _ YSc) as X.
        clear - Ha Pc1 Pc2 RC1 SPR LOW X Ff1 Ff2 Xb1 Xh1 Xp1 Xw1 Xs1 Rto ROOM LBS CL LOUT.
        repeat split; lia. }
    assert (OUT : u8arr bsegs m' C (firstn (Z.to_nat tout) (to_bytes out) ++ outv rest0 (ds_strm sF))).
    { apply (proj2 (u8arr_app bsegs m' C _ _)). split; [exact OPRE'|]. rewrite length_firstn, Nat.min_l by (clear - LOUT CL ROOM LBS Rto; lia).
      replace (Z.of_nat (Z.to_nat tout)) with tout by (clear - Rto; lia). exact DOUT'. }
    replace (to_bytes (zstore out tout bs)) with (firstn (Z.to_nat tout) (to_bytes out) ++ outv rest0 (ds_strm sF)); [exact (proj1 OUT)|].
    rewrite P.Z_deflate.zstore_at by (clear - Rto CL ROOM LBS LOUT; lia).
    rewrite zs_to_bytes_app, zs_to_bytes_app, zs_to_bytes_firstn, zs_to_bytes_skipn, zs_to_bytes_skipn. f_equal.
    unfold outv. subst rest0. rewrite Ebs. unfold zb8, to_bytes. rewrite length_rev. reflexivity.
Qed.
End CLOSE.
