(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zc_deflate.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 244 of its 273 lines of code are new or changed and 118 lines of the source are left out. *)

(* Modified by Theorem Labs, 2026-12. Use the common stream state and cursor contracts. *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.Contracts.Stream Require Private Buffers Segment.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS Arr Frame Mem MState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim ZApi ZHarness ZInst ZApiC ZHarnessC ZInstC.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_defl_iface Z_defl_path Zg_defl_path Zg_defl_path2 Zg_defl_pathi2 Z_dkit Z_deflate Zc_zrd.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe RefDeflateRel RefDeflSafeI1 BoundFw BoundCall BoundPat ZApiInst ZApiInstC ZApiOkC ZTaint ZTaintC DeflateTaintRel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs RT_iface RT_freelift D_defs D_kit D_libiface D_clx L_libA Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA ZA_env Z_defl_iface Zg_defl_ifaceA Zg_defl_iface2A Z_deflateA Zc_iface Zc_zrdA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Zg_defl_pathi2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation dl_io := P.Z_deflate.dl_io.
Notation czcC := P.Zc_zrd.czcC.
Notation cd0C := P.Zc_zrd.cd0C.

#[local] Transparent the_zapiC the_zapi.

Definition dsc_tin (ds : DSC the_zapiC) : Z := ZIface.zs_total_in (ZApiInst.dz_z ds).
Definition dsc_tout (ds : DSC the_zapiC) : Z := ZIface.zs_total_out (ZApiInst.dz_z ds).

Section Api.
Variable RT : rt_sig.
Variable R : zrepsA.
Local Notation za := the_zapiC.

Definition deflate_cpsC : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S NI NO : Z) (ch : list (Z * Z)) (inp oldc : list Z) (ds : DSC za) (ao flush : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz flush -> tp = wz TP_A -> (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  rw_cells bsegs m S (zs_pub NI (Prelim.zlength inp) (dsc_tin ds) NO ao (dsc_tout ds) p1 p2) ->
  zr_dA R m S ch ds -> (forall c, In c ch -> In c (rt_live RT Σ)) ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo -> LIB_A m ->
  bytes_at bsegs m NI (to_bytes inp) -> Forall (fun c => 0 <= c < 256) inp -> 0 < NI -> in_chunk (rt_live RT Σ) NI (Prelim.zlength inp) ->
  bytes_at bsegs m NO (to_bytes oldc) -> Prelim.zlength oldc = ao -> 0 < NO -> in_chunk (rt_live RT Σ) NO ao ->
  (forall c, In c ch -> fst c + snd c <= NO \/ NO + ao <= fst c) -> (forall c, In c ch -> fst c + snd c <= NI \/ NI + Prelim.zlength inp <= fst c) ->
  (NI + Prelim.zlength inp <= NO \/ NO + ao <= NI) ->
  Prelim.zlength inp <= ZC_MAX -> 0 <= ao < 2^31 ->
  0 <= dsc_tin ds -> dsc_tin ds + Prelim.zlength inp < 2^63 -> 0 <= dsc_tout ds -> dsc_tout ds + ao < 2^63 ->
  ZA_DEFL_COSTC <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_deflate m)))
    (fun c => exists (Σ' : rts RT) (p1' p2' : list byte),
       let '(ds', consumed, bs, rc) := dc_deflate za inp ds ao flush in
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF); (NO, NO + Prelim.zlength bs)] ++ map (fun c => (fst c, fst c + snd c)) ch) m m'
         /\ 0 <= consumed <= Prelim.zlength inp /\ Prelim.zlength bs <= ao /\ Forall (fun c => 0 <= c < 256) bs
         /\ dsc_tin ds' = dsc_tin ds + consumed /\ dsc_tout ds' = dsc_tout ds + Prelim.zlength bs
         /\ Segment.push
          (fun i a t o b z => rw_cells bsegs m' S (zs_pub i a t o b z p1' p2'))
          (Private.shadow in_live (zr_dA R) (zr_dA_frame R) S ch ds') m'
          NI (Prelim.zlength inp) NO ao consumed (Prelim.zlength bs) (dsc_tin ds') (dsc_tout ds')
          (fun xs => bytes_at bsegs m' NO (to_bytes xs)) ZHarness.zstore oldc bs) c
       /\ za_same RT Σ Σ' ZA_DEFL_COSTC).
End Api.

Lemma costg_le_costc : forall d ain, 0 <= ds_lookahead d <= 65798 -> cs_avail_in (ds_strm d) = ain -> 0 <= ain <= ZC_MAX -> ZA_DEFL_COSTG d <= ZA_DEFL_COSTC.
Proof.
  intros d ain H E A. unfold ZA_DEFL_COSTG, za_slow_costg, ZA_DEFL_COSTC. rewrite E. unfold ZC_MAX in A.
  assert (X : (49152 + 3 * (ds_lookahead d + ain)) / 49149 <= 3392274 / 49149) by (apply Z.div_le_mono; lia).
  change (3392274 / 49149) with 69 in X.   (* the partner of the assert's 3392274 = 49152 + 3 * (65798 + ZC_MAX) *) lia.
Qed.

Section CLOSE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HDIN : deflate_in_cpsG2 RT.

Theorem deflate_proofC : forall R : zrepsA, zr_dA R = zr_dCA -> deflate_cpsC RT R.
Proof.
  intros R RD. unfold deflate_cpsC.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S NI NO ch inp oldc ds ao flush p1 p2 lo.
  intros FDO MST -> -> TP HFL ZP ZR LVch SOK ENV LIB PB PF PNI DCH CO CL CNO CCH SBC SBD SDC HIL HAO T1 T2 T3 T4 CRED.
  cbv beta iota delta [Segment.push Spatial.holds Private.shadow].
  rewrite RD in ZR |- *. unfold dsc_tin, dsc_tout in *. cbn [dc_deflate the_zapiC ZApiInstC.zinstC] in *.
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
  assert (HIL' : ZIface.zlength inp < 2 ^ 31) by (unfold ZIface.zlength, ZC_MAX in *; clear - HIL; lia).
  assert (HTIN' : zs_total_in (dz_z ds) + ZIface.zlength inp < 2 ^ 63) by (unfold ZIface.zlength; clear - T1 T2; lia).
  pose proof (P.Zc_zrd.zdc_call_facts sa inp ds ao flush DR PT ZOK HIL' HTIN' HAO PF HFL) as FACTS.

  destruct (P.Zc_zrd.DREL_sizes sa ds DR) as (HDD & _ & _ & WS & HS & LBSZ).
  pose proof (Zg_defl_pathi2.defl_pathg2_intro sa (P.Zc_zrd.czcC inp ds ao) flush HDD (P.Zc_zrd.czcC_wf inp ds ao ZOK HIL' HAO PF) PT WS HS LBSZ
                (P.Zc_zrd.HFL3C flush HFL) HIL' (proj2 HAO)) as PATH.
  change (zc_input (P.Zc_zrd.czcC inp ds ao)) with inp in PATH.
  change (set_strm sa (cstrm_of_call (P.Zc_zrd.czcC inp ds ao))) with (P.Zc_zrd.cd0C sa inp ds ao) in PATH.
  cbv zeta in FACTS. unfold ZIface.zlength in FACTS.
  destruct (zdc_deflate inp ds ao flush) as [[[x' consumed] bs] rc].
  remember (fst (deflate_core (cd0C sa inp ds ao) flush)) as sF eqn:EsF.
  remember (snd (deflate_core (cd0C sa inp ds ao) flush)) as rcF eqn:ErcF.
  destruct FACTS as (DR' & PT' & ZOK' & Erc & Ebs & Etin' & Etout' & Emsg' & Edt' & Ead' & TI & RNI & AI & Eco & TO & AOU & LBS & OROOM & BSB).

  set (tin := zs_total_in (dz_z ds)) in *. set (tout := zs_total_out (dz_z ds)) in *.
  pose proof ZOK as (Rti & Rto & _). fold tin in Rti. fold tout in Rto.
  unfold ZIface.zlength in *.
  assert (LOUT : length (to_bytes oldc) = length oldc) by apply to_bytes_length.
  assert (LD : length (to_bytes inp) = length inp) by apply to_bytes_length.

  pose proof (st_lay _ _ _ _ _ _ (proj2 DQ)) as LAY. pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct L as [LS LAs LAw LAp LAh LAb LNI LNO]. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NI dl_NO dchunks] in *. subst LS.
  set (L' := dl_io (Z_drep.mkDL S LAs LAw LAp LAh LAb LNI LNO) NI NO).
  assert (EL' : L' = Z_drep.mkDL S LAs LAw LAp LAh LAb NI NO) by reflexivity.

  assert (Yb : Box ((LAb + 65536 <= NO \/ NO + ao <= LAb) /\ (LAb + 65536 <= NI \/ NI + Z.of_nat (length inp) <= LAb)))
    by (apply box; split; [exact (SBC _ ltac:(left; reflexivity))| exact (SBD _ ltac:(left; reflexivity))]).
  assert (Yh : Box ((LAh + 65536 <= NO \/ NO + ao <= LAh) /\ (LAh + 65536 <= NI \/ NI + Z.of_nat (length inp) <= LAh)))
    by (apply box; split; [exact (SBC _ ltac:(right; left; reflexivity))| exact (SBD _ ltac:(right; left; reflexivity))]).
  assert (Yp : Box ((LAp + 65536 <= NO \/ NO + ao <= LAp) /\ (LAp + 65536 <= NI \/ NI + Z.of_nat (length inp) <= LAp)))
    by (apply box; split; [exact (SBC _ ltac:(do 2 right; left; reflexivity))| exact (SBD _ ltac:(do 2 right; left; reflexivity))]).
  assert (Yw : Box ((LAw + 65536 <= NO \/ NO + ao <= LAw) /\ (LAw + 65536 <= NI \/ NI + Z.of_nat (length inp) <= LAw)))
    by (apply box; split; [exact (SBC _ ltac:(do 3 right; left; reflexivity))| exact (SBD _ ltac:(do 3 right; left; reflexivity))]).
  assert (Ys : Box ((LAs + 5968 <= NO \/ NO + ao <= LAs) /\ (LAs + 5968 <= NI \/ NI + Z.of_nat (length inp) <= LAs)))
    by (apply box; split; [exact (SBC _ ltac:(do 4 right; left; reflexivity))| exact (SBD _ ltac:(do 4 right; left; reflexivity))]).
  clear SBC SBD.
  apply box in SDC.

  pose proof (proj1 (af_acc_live RT AF Σ m pc kc ART0 INc)) as WRc.
  assert (OREST : u8arr bsegs m NO (to_bytes oldc)).
  { split; [exact CO|]. rewrite LOUT. apply (wr_at_sub m pc kc); [exact WRc| lia| lia| lia]. }
  remember (to_bytes oldc) as rest0 eqn:Erest0.
  assert (LR0 : Z.of_nat (length rest0) = ao) by (clear - LOUT CL; lia).

  assert (DREP0 : DREP haI bsegs m L' (cd0C sa inp ds ao)).
  { split.
    - destruct (proj1 DQ) as (p3 & resv & ZQ). exists p1, p2, p3, resv.
      assert (ZS : rw_cells bsegs m S (zs_pub NI (Z.of_nat (length inp)) tin NO ao tout p1 p2 ++ zs_priv_cells haI (Z_drep.mkDL S LAs LAw LAp LAh LAb LNI LNO) (zs_msg (dz_z ds)) (zs_data_type (dz_z ds)) (zs_adler (dz_z ds)) p3 resv)).
      { apply (proj2 (Startup_glue.rw_cells_app bsegs m S _ _)). split; [exact ZP|].
        lazymatch goal with |- rw_cells _ _ (_ + Z.of_nat ?n) _ => replace (Z.of_nat n) with 48 by reflexivity end. exact ZQ. }
      rewrite EL'. unfold zs_call_cells, zs_priv_cells, P.Zc_zrd.cd0C, P.Zc_zrd.czcC. cbn [dl_S dl_As dl_NI dl_NO ds_strm set_strm cstrm_of_call zc_input zc_avail_out zc_strm
        cs_next_in cs_avail_in cs_total_in cs_out_rev cs_avail_out cs_total_out cs_msg cs_data_type cs_adler length Z.of_nat app].
      unfold zs_pub, zs_priv_cells in ZS. cbn [app dl_As] in ZS.
      fold tin. fold tout. unfold ZIface.zlength.
      close_cells ZS.
    - apply DST_io. apply DST_set_strm; [intros H; exact H| exact (proj2 DQ)]. }

  assert (DIN0 : din bsegs m L' inp).
  { rewrite EL'. unfold din. cbn [dl_NI]. unfold zb8. change (map (Z_to_bv 8) inp) with (to_bytes inp). exact PB. }
  assert (DOUT0 : dout bsegs m L' rest0 (ds_strm (cd0C sa inp ds ao))).
  { rewrite EL'. unfold dout, outv, P.Zc_zrd.cd0C, P.Zc_zrd.czcC. cbn [dl_NO ds_strm set_strm cstrm_of_call cs_out_rev rev zb8 map length skipn app]. exact OREST. }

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
  assert (IO : dio_sep haI L' (Z.of_nat (length inp)) (Z.of_nat (length rest0)) lo).
  { rewrite LR0. rewrite EL'.
    pose proof (unbox _ Yb) as [Xb1 Xb2]. pose proof (unbox _ Yh) as [Xh1 Xh2]. pose proof (unbox _ Yp) as [Xp1 Xp2]. pose proof (unbox _ Yw) as [Xw1 Xw2]. pose proof (unbox _ Ys) as [Xs1 Xs2].
    constructor; cbn [dl_NI dl_NO dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab di_top haI]; unfold apart, sh_apart, ZA_SEGTOP.
    - clear - PNI Pd1 Pd2 RD1 LOW. lia.
    - clear - CNO HAO Pc1 Pc2 RC1 LOW. lia.
    - pose proof (unbox _ RC2) as X. clear - X Pc1 Pc2 HAO. lia.
    - pose proof (unbox _ SDC) as X. clear - X. lia.
    - clear - Xs2. lia. - clear - Xw2. lia. - clear - Xp2. lia. - clear - Xh2. lia. - clear - Xb2. lia.
    - pose proof (unbox _ YSd) as X. clear - X Pd1 Pd2 Ff1 Ff2. lia.
    - clear - Xs1. lia. - clear - Xw1. lia. - clear - Xp1. lia. - clear - Xh1. lia. - clear - Xb1. lia.
    - pose proof (unbox _ YSc) as X. clear - X Pc1 Pc2 Ff1 Ff2. lia.
    - pose proof (unbox _ YZc) as X. clear - X Pc1 Pc2 SM1 SM2 Ff2. lia. }
  assert (ROOM' : (length (cs_out_rev (ds_strm (fst (deflate_core (cd0C sa inp ds ao) flush)))) <= length rest0)%nat).
  { rewrite <- EsF. clear - OROOM LR0. lia. }
  assert (SYE : ds_sym_end (cd0C sa inp ds ao) = 49149).
  { unfold P.Zc_zrd.cd0C. cbn [ds_sym_end set_strm]. rewrite (df_symend _ (proj1 HDD)), LBSZ. reflexivity. }
  assert (LA0 : 0 <= ds_lookahead (cd0C sa inp ds ao) <= 65798).
  { unfold P.Zc_zrd.cd0C. cbn [ds_lookahead set_strm]. pose proof (df_look _ (proj1 HDD)). pose proof (df_sl _ (proj1 HDD)). pose proof (df_strstart _ (proj1 HDD)). rewrite WS in *. lia. }
  assert (AIN : cs_avail_in (ds_strm (cd0C sa inp ds ao)) = Z.of_nat (length inp)).
  { unfold P.Zc_zrd.cd0C, P.Zc_zrd.czcC. cbn [ds_strm set_strm cstrm_of_call cs_avail_in zc_input]. reflexivity. }
  pose proof (costg_le_costc (cd0C sa inp ds ao) (Z.of_nat (length inp)) LA0 AIN ltac:(unfold ZC_MAX in *; clear - HIL; lia)) as CLE.

  intros T c Hc Hk.
  apply (HDIN Σ PMc ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
           L' (cd0C sa inp ds ao) flush inp rest0 lo FDO MST).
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
  - unfold ZIface.zlength. exact IO.
  - right. exists pd, kd. split; [exact INd|]. rewrite EL'. cbn [dl_NI]. unfold ZIface.zlength. clear - Pd1 Pd2. lia.
  - right. exists pc, kc. split; [exact INc|]. rewrite EL'. cbn [dl_NO]. rewrite LR0. clear - Pc1 Pc2. lia.
  - clear - HFL. destruct HFL as [E|E]; rewrite E; [left; reflexivity| right; left; reflexivity].
  - exact SYE.
  - exact (proj1 LA0).
  - exact PATH.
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
    { rewrite TO. apply wrap64_id. clear - Rto OROOM T4 HAO. lia. }
    exists q1, q2. split; [| unfold za_same in SAME |- *; clear - SAME CLE;
                             destruct SAME as (Z1 & Z2 & Z3 & Z4); split; [exact Z1| split; [exact Z2| split; [exact Z3| lia]]]].
    eapply ASTA_conseq; [exact Hc''|]. intros ms <-. exists m'.
    split; [rewrite Erc; unfold wint; exact RST|].
    split; [exact RA|].
    split.
    {
      pose proof (unbox _ RC2) as XI.
      intros y Hy OUT. cbn [map app fst snd outside dchunks dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab] in OUT. unfold ZS_SIZEOF in OUT.
      destruct OUT as (OS & OO & Ob & Oh & Op & Ow & Os & _).
      pose proof (bv_unsigned_in_range 64 y) as Ry. unfold bv_modulus in Ry. cbn in Ry.
      destruct (Z.lt_ge_cases (bv_unsigned y) lo) as [YLO|YLO].
      2:{ destruct (Z.lt_ge_cases (bv_unsigned y) (bv_unsigned sp)) as [YSP|YSP].
          -
            exfalso. destruct Hy as [H|[H|[H|[H|H]]]].
            + unfold USTACK_TOP in H. clear - H YSP. lia.
            + pose proof (client_static_range _ H) as X. unfold SEGTOP_A in X. clear - X YLO G_LOS. lia.
            + destruct H as (p & n & Hin & Hr). pose proof (af_live_range RT AF Σ m p n ART0 Hin) as (_ & X & _). unfold STACK_WIN in X. clear - X Hr YLO LOW. lia.
            + destruct H as (f' & k' & Hin & Hr). pose proof (af_frames_range RT AF Σ m f' k' ART0 Hin) as (_ & X & _). pose proof (fs_size_nonneg k') as X1.
              unfold STACK_WIN in X. clear - X X1 Hr YLO LOW. lia.
            + destruct H as (f' & k' & Hin & Hr). pose proof (af_frames_range RT AF Σ m f' k' ART0 Hin) as (X0 & X & _). pose proof (fs_size_nonneg k') as X1.
              unfold STACK_WIN in X. unfold shad, SHB in Hr. clear - X0 X1 X Hr YLO LOW SPR G_LOS. Z.div_mod_to_equations. lia.
          - apply PRES; [exact Hy|]. rewrite EL'. unfold slow_W. cbn [outside dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NO].
            clear - YSP YLO G_SLO G_As G_Aw G_Ap G_Ah G_Ab LR0 Pc2 RC1 LOW HAO. repeat split; lia. }
      destruct (Z.le_gt_cases (NO + Z.of_nat (length bs)) (bv_unsigned y)) as [H1|H1]; [destruct (Z.lt_ge_cases (bv_unsigned y) (NO + ao)) as [H2|H2]|].
      -
        set (i := Z.to_nat (bv_unsigned y - NO)).
        assert (Ei : wa (NO + Z.of_nat i) = y) by (subst i; apply bv_eq; rewrite wa_unsigned by (clear - H1 H2 Ry LBS CNO; lia); clear - H1 H2 Ry LBS CNO; lia).
        destruct OREST as [(_ & _ & B1) _]. destruct DOUT' as [(_ & _ & B2) _].
        assert (Li : (i < length rest0)%nat) by (subst i; clear - H1 H2 LR0 LBS; lia).
        pose proof (B1 i Li) as Q1. pose proof (B2 i ltac:(rewrite outv_length; [exact Li| exact ROOM'])) as Q2.
        rewrite (P.Z_deflate.nth_error_outv_tail rest0 _ i ROOM') in Q2 by (subst i; clear - H1 LBS CNO; lia).
        rewrite Ei in Q1, Q2.
        assert (ROM : seg_rom bsegs y = None) by (apply fn_seg_rom_off; unfold img_hull_lo, img_hull_hi; clear - XI H1 H2 CNO LBS Pc1 Pc2; lia).
        unfold mrd in Q1, Q2. rewrite ROM in Q1, Q2. rewrite <- Q1 in Q2. destruct (m y), (m' y); congruence.
      - apply PRES; [exact Hy|]. rewrite EL'. unfold slow_W. cbn [outside dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NO].
        refine (conj _ (conj OS (conj Os (conj Ow (conj Op (conj Oh (conj Ob (conj _ I)))))))); [clear - YLO; lia| clear - H2 LR0; lia].
      - apply PRES; [exact Hy|]. rewrite EL'. unfold slow_W. cbn [outside dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NO].
        refine (conj _ (conj OS (conj Os (conj Ow (conj Op (conj Oh (conj Ob (conj _ I)))))))); [clear - YLO; lia| clear - H1 OO; lia]. }
    split; [clear - Eco RNI; lia|].
    split; [clear - LBS OROOM; lia|].
    split; [exact BSB|].
    split; [rewrite Etin', TI, Eco; clear - Rti RNI; lia|].
    split; [rewrite Etout', TOX, LBS; clear - Rto OROOM LR0; lia|].
    split.
    { unfold zs_pub. rewrite Etin', Etout', Eco, TOX. rewrite LBS. close_cells ZP'. }
    split.
    { apply (zr_dCA_intro m' (Z_drep.mkDL S LAs LAw LAp LAh LAb LNI LNO) sF x').
      - split; [| apply (DST_io_back m' (Z_drep.mkDL S LAs LAw LAp LAh LAb LNI LNO) sF NI NO); exact ST']. exists q3, qr. rewrite Emsg', Edt', Ead'. unfold zs_priv_cells. cbn [dl_S dl_As]. exact ZQ'.
      - exact DR'.
      - exact PT'.
      - exact ZOK'. }

    replace (to_bytes (zstore oldc 0 bs)) with (outv rest0 (ds_strm sF)); [exact (proj1 DOUT')|].
    rewrite P.Z_deflate.zstore_at by (clear - CL OROOM LBS LOUT; lia).
    rewrite !to_bytes_app, !to_bytes_skipn, to_bytes_firstn. change (Z.to_nat 0) with 0%nat. rewrite !skipn_O. cbn [firstn]. rewrite app_nil_l. subst rest0.
    unfold outv. rewrite Ebs. unfold zb8, to_bytes. rewrite length_rev. reflexivity.
Qed.
End CLOSE.
