(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 151 of its 168 lines of code are new or changed and 1720 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Zg_defl_finA.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_kitA.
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflFast1 RefDeflFastM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZA_trkit Zg_defl_armsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FING.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

Definition DKFP2G (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word) (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m ->
    evt asegs Q (MS (mkR (wz 0x910f0) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 (wz (gsh (dl_As L + 48))) y9 (wz (dl_S L)) y11 y12 y13 y14 y15 y16 y17
                         (wz SHB) (wz (dl_As L + 48)) y20 (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) (wz (dl_S L + 56)) (wz (dl_S L + 24)) (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_FLUSH_PENDING) fc None m (seg_rom asegs)).
Definition DKFR2G (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word) (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m ->
    evt asegs Q (MS (mkR (wz 0x910f0) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 (wz (gsh (dl_As L + 48))) y9 y10 y11 y12 y13 y14 y15 y16 y17
                         (wz SHB) (wz (dl_As L + 48)) y20 (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) (wz (dl_S L + 56)) (wz (dl_S L + 24)) (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz 0x910f0) fc None m (seg_rom asegs)).

Lemma defl_fin1G : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  - 2 <= ds_wrap X <= 2 -> ds_wrap X <> 2 ->
  (flush = 4 -> 0 < ds_wrap X -> 0 <= ds_pending X /\ ds_pending X + 4 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64) ->
  (flush <> 4 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) X) ->
  (flush = 4 -> ds_wrap X <= 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 1) X) ->
  (flush = 4 -> 0 < ds_wrap X -> DKFP2G Σ c Q (put_adler X)) ->
  DKF RT Σ0 L flush rest0 lo r me Σ c Q X.
Proof using AF CTX.
  intros Σ c Q X RW W2 TRL KOK KEND KFP. unfold DKF, DKG. intros x10 F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HFL _ _]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL.
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). destruct (dlayA_ranges haI L LAY) as ((Rs0' & _ & Rs47') & (Rw0' & _ & Rw47') & (Rp0' & _ & Rp47') & (Rh0' & _ & Rh47') & (Rb0' & _ & Rb47') & (RS0' & _ & RS47' & RStop')). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz (dl_Ab L)) = dl_Ab L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (st_A _ _ _ _ _ _ ST) as GA. open_A GA.
  pose proof (unbox _ ROOM) as RM0. unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X) RM0) as OL.
  assert (RW' : - 2^31 <= ds_wrap X < 2^31) by lia.
  unfold spF, deflA_saved in FR. cbn [app] in FR. unfold ZA_DEFL_FIN.
  zhide.
  zstep. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  -
    zstep. zstep. unfold DKE in KOK. eapply (KOK ltac:(lia)) with (spc := spF L flush j0 j128); [exact DI0| reflexivity].
  - assert (F4 : flush = 4) by lia. specialize (KEND F4). specialize (KFP F4). specialize (TRL F4). clear KOK.
    zstep. zstep. zstep. zstep. sl. zs.
    assert (HW : ds_wrap X = -2 \/ ds_wrap X = -1 \/ ds_wrap X = 0 \/ ds_wrap X = 1) by lia.
    destruct HW as [EW|[EW|[EW|EW]]]; rewrite EW; zstep; closed_br.
    1,2,3: zstep; zstep; unfold DKE in KEND; eapply (KEND ltac:(lia)) with (spc := spF L flush j0 j128); [exact DI0| reflexivity].
    assert (WP : 0 < ds_wrap X) by lia. specialize (KFP WP). destruct (TRL WP) as (RP0 & RP4 & RAD). clear KEND TRL.
    pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zs _ _ LAY) as SEPzs. pose proof (la_zb _ _ LAY) as SEPzb.
    pose proof (la_sb _ _ LAY) as SEPsb. pose proof (la_Sb _ _ LAY) as SEPSb. unfold apart, sh_apart in SEPSs, SEPzs, SEPzb, SEPsb, SEPSb.
    pose proof (io_os _ _ _ _ _ _ IO) as SEPos. pose proof (io_ob _ _ _ _ _ _ IO) as SEPob. unfold apart in SEPos, SEPob.
    pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] m) as MUf.
    pose proof ST as ST0. open_DST ST. clear GA0. open_pend Gpend. pose proof (ln_pend _ LENS) as Lpend.
    remember (cs_adler (ds_strm X)) as a eqn:Ea.
    assert (R3 : 0 <= Z.shiftr a 24 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (R2 : 0 <= Z.shiftr a 16 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (R1 : 0 <= Z.shiftr a 8 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    zstep. ck3. slT. zstep. zstep. zstep. closed_br.
    zstep. zstep. ck3. slT. zstep. zstep. slT.
    zstep. zstep. zstep. zstep. zstep. zs. ck3. sl.
    zstep. pb_store Gpend (ds_pending_buf X) 65536 (dl_Ab L) (ds_pending X) (wrap8 (Z.shiftr (wrap32 (Z.shiftr a 16)) 8)) ltac:(rewrite unsigned_lit by lia; exact (adler_b3 a RAD)).
    zstep. zstep. zstep. zstep. zstep. zs. ck3. sl.
    zstep. pb_store Gpend (arr_set (ds_pending_buf X) (ds_pending X) (wrap8 (Z.shiftr (wrap32 (Z.shiftr a 16)) 8))) 65536 (dl_Ab L) (ds_pending X + 1)
      (wrap8 (Z.land (wrap32 (Z.shiftr a 16)) 255)) ltac:(rewrite unsigned_lit by lia; exact (adler_b2 a RAD)).
    zstep. slT.
    zstep. zstep. zstep. zstep. zstep. zs. ck3. zstep. sl.
    zstep. pb_store Gpend (arr_set (arr_set (ds_pending_buf X) (ds_pending X) (wrap8 (Z.shiftr (wrap32 (Z.shiftr a 16)) 8))) (ds_pending X + 1) (wrap8 (Z.land (wrap32 (Z.shiftr a 16)) 255)))
      65536 (dl_Ab L) (ds_pending X + 1 + 1) (wrap8 (Z.shiftr (Z.land a 65535) 8)) ltac:(rewrite unsigned_lit by lia; exact (adler_b1 a RAD)).
    ck3. slT. zstep. zstep. slT.
    zstep. zstep. zstep. zstep. zstep. zs. ck3. sl.
    pb_store Gpend (arr_set (arr_set (arr_set (ds_pending_buf X) (ds_pending X) (wrap8 (Z.shiftr (wrap32 (Z.shiftr a 16)) 8))) (ds_pending X + 1) (wrap8 (Z.land (wrap32 (Z.shiftr a 16)) 255)))
                     (ds_pending X + 1 + 1) (wrap8 (Z.shiftr (Z.land a 65535) 8)))
      65536 (dl_Ab L) (ds_pending X + 1 + 1 + 1) (wrap8 (Z.land (Z.land a 65535) 255)) ltac:(rewrite unsigned_lit by lia; exact (adler_b0 a RAD)).
    zstep. zstep. name_mem mB.
    unfold DKFP2G in KFP. eapply KFP.
    apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mB _ _ DI0 MU WM); [assumption| exact STK| assumption| | | |].
    + split.
      * exists zp1, zp2, zp3, zresv. unfold put_adler, putShortMSB, put_byte, zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haI]. unfold ZA_ZCALLOC, ZA_ZCFREE. dsred.
        rewrite <- Ea. exact ZS.
      * clear ST0. tr_groupsA MUf. unfold put_adler, putShortMSB, put_byte. rewrite <- Ea.
        constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| unfold dpend; dsred; exact Gpend| close_lens_set LENS | exact LAY0].
    + unfold put_adler, putShortMSB, put_byte, dout. dsred. exact DOUT.
    + unfold put_adler, putShortMSB, put_byte. dsred. exact ROOM.
    + unfold spF, deflA_saved. cbn [app]. exact FR.
Qed.

Lemma defl_fin2G : forall Σ c (Q : machine_state -> Prop) (s2 : deflate_state),
  ds_wrap s2 = 1 -> 0 <= ds_pending s2 < 2^64 ->
  (ds_pending s2 = 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 1) (set_wrap s2 (- ds_wrap s2))) ->
  (ds_pending s2 <> 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) (set_wrap s2 (- ds_wrap s2))) ->
  DKFR2G Σ c Q s2.
Proof using AF CTX.
  intros Σ c Q s2 EW RPF KT1 KT0. unfold DKFR2G. intros F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). destruct (dlayA_ranges haI L LAY) as ((Rs0' & _ & Rs47') & (Rw0' & _ & Rw47') & (Rp0' & _ & Rp47') & (Rh0' & _ & Rh47') & (Rb0' & _ & Rb47') & (RS0' & _ & RS47' & RStop')). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zs _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c s2 _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUg.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (st_A _ _ _ _ _ _ ST) as GA. open_A GA.
  pose proof (unbox _ ROOM) as RM0.
  assert (RW2 : - 2^31 <= ds_wrap s2 < 2^31) by lia.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  zhide.
  zstep. sl. zs. rewrite EW. zstep. closed_br. zstep. sl. zs. zs. name_mem mE.
  zstep. zstep. slT. zstep. zstep.
  assert (DIE : DI Σ c (set_wrap s2 (- ds_wrap s2)) (spF L flush j0 j128) mE).
  { apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c s2 _ m mE _ _ DI0 MU WM); [assumption| exact STK| assumption| | | dsred; exact ROOM| unfold spF, deflA_saved; cbn [app]; exact FR].
    - split; [exists zp1, zp2, zp3, zresv; dsred; exact ZS|].
      clear GA0 || idtac. open_DST ST. clear GA0. tr_groupsA MUg. rewrite EW.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0].
    - dsred. apply (dout_agree asegs m mE L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mE _ _ MUg); [lia| lia| cbn [disjoint_from]; slia]. }
  destruct (Z.eq_dec (ds_pending s2) 0) as [P0|PN].
  - rewrite P0. zstep. zstep. unfold DKE in KT1. eapply (KT1 P0) with (spc := spF L flush j0 j128); [exact DIE| reflexivity].
  - zstep. replace (ds_pending s2 <? 1) with false by (symmetry; apply Z.ltb_ge; lia). change (Z.b2z false) with 0.
    zstep. unfold DKE in KT0. eapply (KT0 PN) with (spc := spF L flush j0 j128); [exact DIE| reflexivity].
Qed.
End FING.
