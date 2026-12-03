(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 167 of its 187 lines of code are new or changed and 1717 lines of the source are left out. *)
(** * GzWB.WA_GzTrl2: deflate()'s trailer at wrap 2 (the gzip trailer) on the both image, part 2

    The B twin of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzWA/WA_GzTrl2.v, over large-both's image and its B deflate kits.  [defl_fin1GZ2]: from
    total_in's bytes (0x8ab80, [WA_GzTrl.DKTZ2]) through its four bytes, least significant first, and the trailers'
    shared call of flush_pending (0x8add8, compress_fuzzer's [DKFP2G], return address 0x8ade0).  [defl_fin1GZ]: the whole arm
    at [put_gztrl].  [defl_fin2GZ]: flush_pending's return at wrap 2 (compress_fuzzer's [defl_fin2G], wrap 1, the same code:
    wrap = -wrap, then Z_STREAM_END when nothing is pending, else Z_OK).  [defl_fin1G3] / [defl_fin2G3]: the joins
    with compress_fuzzer's wrap <> 2 arms. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_kitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflFast1 RefDeflFastM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_trkit Z_bkit Zg_defl_armsA Zg_defl_finA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzWB Require Import WA_GzTrl.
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

Local Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.
Local Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.
Local Ltac pbs ARR A idx v RNG := lazymatch type of ARR with u8arr _ _ _ (av8 ?a ?n) => pb_store ARR a n A idx v RNG end.

(** a trailer byte's pending++ and UBSan pointer guards, then its shadow (the value already loaded) *)
Local Ltac tr_guards := zstep; zstep; zs; gF; zstep; zstep; zstep; gX; gF; ck3; sl.

Section FINGZ2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

Lemma defl_fin1GZ2 : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  0 <= ds_pending X -> ds_pending X + 4 <= 65536 -> 0 <= cs_total_in (ds_strm X) < 2^64 ->
  DKFP2G RT Σ0 L flush rest0 lo r me Σ c Q (gzt8_st X) ->
  DKTZ2 RT Σ0 L flush rest0 lo r me Σ c Q X.
Proof.
  intros Σ c Q X RP0 RP4 RTI KFP. unfold DKTZ2. intros F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz (dl_Ab L)) = dl_Ab L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (unbox _ ROOM) as RM0. unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X) RM0) as OL.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zs _ _ LAY) as SEPzs. pose proof (la_zb _ _ LAY) as SEPzb.
  pose proof (la_sb _ _ LAY) as SEPsb. pose proof (la_Sb _ _ LAY) as SEPSb. unfold apart, sh_apart in SEPSs, SEPzs, SEPzb, SEPsb, SEPSb.
  pose proof (io_os _ _ _ _ _ _ IO) as SEPos. pose proof (io_ob _ _ _ _ _ _ IO) as SEPob. unfold apart in SEPos, SEPob.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] m) as MUf.
  pose proof ST as ST0. open_DST ST. open_A GA. open_pend Gpend. pose proof (ln_pend _ LENS) as Lpend.
  remember (cs_total_in (ds_strm X)) as t eqn:Et.
  assert (Rt1 : 0 <= Z.shiftr t 8 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (Rt2 : 0 <= Z.shiftr t 16 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (Rt3 : 0 <= Z.shiftr t 24 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  unfold ZA_GZT_TI.
  zhide.
  (* total_in, least significant byte first, reloaded from strm before each byte *)
  ck3. slT. zstep. slT. zstep. zstep. slT.
  zs. zs. zs. tr_guards.
  pbs Gpend (dl_Ab L) (ds_pending X) (wrap8 (Z.land t 255)) ltac:(rewrite unsigned_lit by lia; apply byte_lo).
  zstep. slT. zstep. slT. zstep. zstep. slT.
  zs. zs. zs. tr_guards. zstep.
  pbs Gpend (dl_Ab L) (ds_pending X + 1) (wrap8 (Z.land (Z.shiftr t 8) 255)) ltac:(rewrite unsigned_lit by lia; apply byte_lo).
  zstep. slT. zstep. slT. zstep. zstep. slT.
  zs. zs. zs. tr_guards. zstep.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1) (wrap8 (Z.land (Z.shiftr t 16) 255)) ltac:(rewrite unsigned_lit by lia; apply byte_lo).
  zstep. slT. zstep. slT. zstep. zstep. slT.
  zs. zs. zs. tr_guards. zstep.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 24) 255)) ltac:(rewrite unsigned_lit by lia; apply byte_lo).
  (* j to the trailers' shared code: strm into a0, the call *)
  zstep. zstep. zstep. name_mem mB.
  (* the state is gzt8_st X: the trailers' call of flush_pending *)
  unfold DKFP2G in KFP. eapply KFP.
  apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mB _ _ DI0 MU WM); [assumption| exact STK| assumption| | | |].
  + split.
    * exists zp1, zp2, zp3, zresv. unfold gzt8_st, zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haI].
      unfold ZA_ZCALLOC, ZA_ZCFREE. dsred. rewrite <- Et. exact ZS.
    * clear ST0. tr_groupsA MUf. unfold gzt8_st, gzt8_pb. cbv zeta. rewrite <- Et.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt
                   | exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| unfold dpend; dsred; exact Gpend| close_lens_set LENS | exact LAY0].
  + unfold gzt8_st, dout. dsred. exact DOUT.
  + unfold gzt8_st. dsred. exact ROOM.
  + unfold spF, deflA_saved. cbn [app]. exact FR.
Qed.

(** the whole gzip trailer arm, from the finish test to the call of flush_pending at [put_gztrl] *)
Lemma defl_fin1GZ : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  ds_wrap X = 2 ->
  (flush = 4 -> 0 <= ds_pending X /\ ds_pending X + 8 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64
                /\ 0 <= cs_total_in (ds_strm X) < 2^64) ->
  (flush <> 4 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) X) ->
  (flush = 4 -> DKFP2G RT Σ0 L flush rest0 lo r me Σ c Q (put_gztrl X)) ->
  DKF RT Σ0 L flush rest0 lo r me Σ c Q X.
Proof using AF CTX.
  intros Σ c Q X W2 TRL KOK KFP.
  apply (defl_fin1GZ1 RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X W2); [| exact KOK|].
  - intros F4. destruct (TRL F4) as (? & ? & ? & _). lia.
  - intros F4. destruct (TRL F4) as (RP0 & RP8 & RAD & RTI).
    apply (defl_fin1GZ2 Σ c Q (gzt4_st X)); [unfold gzt4_st; dsred; lia ..| rewrite gzt8_gzt4; exact (KFP F4)].
Qed.

(** flush_pending's return at wrap 2: B.Zg_defl_finA's [defl_fin2G] (wrap 1), the same code *)
Lemma defl_fin2GZ : forall Σ c (Q : machine_state -> Prop) (s2 : deflate_state),
  ds_wrap s2 = 2 -> 0 <= ds_pending s2 < 2^64 ->
  (ds_pending s2 = 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 1) (set_wrap s2 (- ds_wrap s2))) ->
  (ds_pending s2 <> 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) (set_wrap s2 (- ds_wrap s2))) ->
  DKFR2G RT Σ0 L flush rest0 lo r me Σ c Q s2.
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

(** the finish test at any wrap -2..2: compress_fuzzer's arm, or the gzip trailer at wrap 2 *)
Lemma defl_fin1G3 : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  - 2 <= ds_wrap X <= 2 ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 ->
     0 <= ds_pending X /\ ds_pending X + 4 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64 /\ ds_lit_bufsize X = 16384) ->
  (flush = 4 -> ds_wrap X = 2 -> 0 <= ds_pending X /\ ds_pending X + 8 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64
                                 /\ 0 <= cs_total_in (ds_strm X) < 2^64) ->
  (flush <> 4 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) X) ->
  (flush = 4 -> ds_wrap X <= 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 1) X) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 -> DKFP2G RT Σ0 L flush rest0 lo r me Σ c Q (put_adler X)) ->
  (flush = 4 -> ds_wrap X = 2 -> DKFP2G RT Σ0 L flush rest0 lo r me Σ c Q (put_gztrl X)) ->
  DKF RT Σ0 L flush rest0 lo r me Σ c Q X.
Proof using AF CTX.
  intros Σ c Q X RW TRL TRLZ KOK KEND KFP KFPZ.
  destruct (Z.eq_dec (ds_wrap X) 2) as [W2|W2].
  - apply defl_fin1GZ; [exact W2| intros F4; exact (TRLZ F4 W2)| exact KOK| intros F4; exact (KFPZ F4 W2)].
  - apply (defl_fin1G RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X RW W2); [| exact KOK| exact KEND|].
    + intros F4 WP. exact (TRL F4 WP W2).
    + intros F4 WP. exact (KFP F4 WP W2).
Qed.

(** flush_pending's return at wrap 1 or 2 *)
Lemma defl_fin2G3 : forall Σ c (Q : machine_state -> Prop) (s2 : deflate_state),
  (ds_wrap s2 = 1 \/ ds_wrap s2 = 2) -> 0 <= ds_pending s2 < 2^64 ->
  (ds_pending s2 = 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 1) (set_wrap s2 (- ds_wrap s2))) ->
  (ds_pending s2 <> 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) (set_wrap s2 (- ds_wrap s2))) ->
  DKFR2G RT Σ0 L flush rest0 lo r me Σ c Q s2.
Proof using AF CTX.
  intros Σ c Q s2 [EW|EW] RPF KT1 KT0.
  - exact (defl_fin2G RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q s2 EW RPF KT1 KT0).
  - exact (defl_fin2GZ Σ c Q s2 EW RPF KT1 KT0).
Qed.

End FINGZ2.
