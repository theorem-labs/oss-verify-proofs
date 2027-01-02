(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_defl_hdrA.v md5                                  *)
(* w5a-carry (            ): A/Zg_defl_hdrA.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta c3a590c12713a3a9846caeb7b2290447 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFastM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_armsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac brFs := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz, ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brTs := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz, ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Section HDRG.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

(*                    (1.4): the status-42 arm at        , after DISP's five spills.  The 1.3.1 roles move as the
   kit's (unit-d       ): SHB s2, S+32 s10, As s11, As+76 s5, pending's address / shadow s9 / s6; As+8 and its shadow
   are in the spill (184 / 176). *)
Definition DKHG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y8 y9 y10 y12 y14 y15 y16 y17 y19 y20 y23 y24 y28 y29 y30 y31 : word)
         (j0 j128 j136 j152 : list byte) (m' : mem),
    DI Σ c X (spF L flush j0 j128 j136 j152) m' ->
    evt asegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 (wz flush) y12 (wz (dl_S L)) y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76))
                         (wz (gsh (dl_As L + 40))) y23 y24 (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Asan.s_deflate + 0x4e4)%Z)) fc None m' (seg_rom asegs)).

Lemma defl_dispG : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  (ds_status X = 42 \/ ds_status X = 113 \/ ds_status X = 666) -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  (ds_status X = 42 -> DKHG Σ c Q X) ->
  (ds_status X = 113 -> DKC RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X) ->
  (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> DK98 RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X) ->
  (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz (-5)) (fst (err_return X Z_BUF_ERROR))) ->
  DKB RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X HST RAI KH K113 K98 KERR. unfold DKB. intros F fc. intros until j208. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (munch_refl [(lo, sp)] m) as MUf.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  pose proof (stg_A _ _ _ _ _ _ _ _ _ ST) as GA. open_A GA.
  pose proof (unbox _ ROOM) as RM0.
  assert (RST : - 2^31 <= ds_status X < 2^31) by lia.
  unfold spP, deflA_saved in FR. cbn [app] in FR. unfold ZA_DEFL_DISP.
  zhide.
  (* 1.4 DISP                       ; lb (status shadow); beqz; ld a0,184(sp); lw status; li 42; five spills *)
  zstep. zstep. slT. zstep. zs. zstep. zs. zs. zs. zs. zs. name_mem mF.

  assert (DIF : DI Σ c X (spF L flush j0 j128 j136 j152) mF).
  { apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mF _ _ DI0 MU WM); [assumption| exact STK| assumption| | | exact ROOM|].
    - apply (DREPAGs_agree haG asegs m mF L X DR).
      + eapply (ag_blocksAGs_munch haG); [exact LAY| exact MUf| | | | |]; cbn [disjoint_from]; slia.
      + apply (agree_iv_of_munch _ m mF _ _ MUf); [lia| lia| cbn [disjoint_from]; slia].
    - apply (dout_agree asegs m mF L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mF _ _ MUf); [lia| lia| cbn [disjoint_from]; slia].
    - unfold spF, deflA_saved. cbn [app]. exact FR. }
  destruct HST as [E|[E|E]]; rewrite E in *.
  -
    zstep. closed_br. unfold DKHG in KH. eapply (KH eq_refl). exact DIF.
  -
    zstep. closed_br. zstep. zstep. closed_br. unfold DKC, DKG in K113. rewrite E in K113. eapply (K113 eq_refl). exact DIF.
  -
    zstep. closed_br. zstep. zstep. closed_br.
    zstep. zstep. slT. zstep. zs. zstep. if_cases KI; zify_cond KI; rewrite ?unsigned_lit in KI by lia.
    + eapply (defl_buferrG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X (symaddr (Symbols.Asan.s_deflate + 0x4ac)%Z)); [right; right; split; reflexivity| exact DIF| reflexivity| apply (KERR eq_refl); lia].
    + zstep. unfold DK98, DKG in K98. eapply (K98 eq_refl ltac:(lia)). exact DIF.
Qed.

(*         1.4: the call of flush_pending at         (return        ), a0 = strm; the roles as in DKHG. *)
Definition DKFPG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y19 y20 y23 y24 y28 y29 y30 y31 : word) (j0 j128 j136 j152 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128 j136 j152) m ->
    evt asegs Q (MS (mkR (wz (symaddr (Symbols.Asan.s_deflate + 0x7b4)%Z)) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (dl_S L)) y11 y12 y13 y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76))
                         (wz (gsh (dl_As L + 40))) y23 y24 (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_FLUSH_PENDING) fc None m (seg_rom asegs)).

Lemma defl_hdr_tailG : forall Σ c (Q : machine_state -> Prop) (X s3 : deflate_state) F (fc : fcsr0)
    (z1 z5 z6 z7 z8 z9 z10 z11 z12 z14 z15 z16 z17 z19 z20 z23 z24 z28 z29 z30 z31 : word) (k0 k128 k136 k152 : list byte) (mm : mem),
  zhdr_st X = set_status (set_strm s3 (cset_adler (ds_strm s3) adler32_init)) BUSY_STATE -> ds_strm s3 = ds_strm X ->
  DI Σ c s3 (spF L flush k0 k128 k136 k152) mm ->
  DKFPG Σ c Q (zhdr_st X) ->
  evt asegs Q (MS (mkR z1 (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) z5 z6 z7 z8 z9 z10 z11 z12 (wz (dl_S L)) z14 z15 z16 z17 (wz SHB) z19 z20 (wz (dl_As L + 76))
                   (wz (gsh (dl_As L + 40))) z23 z24 (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) z28 z29 z30 z31)
              F (wz (symaddr (Symbols.Asan.s_deflate + 0x760)%Z)) fc None mm (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until mm. intros EH3 ES3 DI3 KFP.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI3 as (DR3 & DOUT3 & ROOM3 & FR3 & ENV3 & PR3 & WM3 & ZSM). destruct ENV3 as [HA3 MI3 STK3 LOWf _ _ _ LVf _ ZSH3 _ LB3].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof DR3 as [ZS3 ST3]. destruct ZS3 as (q1 & q2 & q3 & q4 & ZS3). unfold zs_call_cells, zs_priv_cells in ZS3.
    cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS3.
  unfold ZG_ZALLOC, ZG_ZFREE in ZS3.
  pose proof (stg_A _ _ _ _ _ _ _ _ _ ST3) as GA3. open_A GA3.
  unfold spF, deflA_saved in FR3. cbn [app] in FR3.
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) mm) as MU3. unfold deflA_W, slow_W in MU3. fold sp in MU3. pose proof (wmono_refl asegs mm) as WM3'.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c s3 _ mm DI3) as AM3. unfold deflA_W, slow_W in AM3. fold sp in AM3.
  pose proof (munch_refl [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] mm) as MUg.
  pose proof (unbox _ ROOM3) as RM3.
  zhide.
  zstep. zstep. zstep. zstep. zstep.
  call (adler32_null_specA (sp + -336) lo 0 0).
  1:{ exact STK3. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
  1:{ apply (af_client_consts RT AF Σ). apply AM3; assumption. } 1:{ assumption. }
  zstep. ck3. slT. zs.
  (* 1.4: ld a0,176(sp); lb; beqz; li 113; ld a1,184(sp); sw; ld a0,224(sp); jal flush_pending *)
  zstep. zstep. slT. zstep. zstep. zs. zstep. zstep. name_mem mC.
  unfold DKFPG in KFP. eapply KFP.
  apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c s3 _ mm mC _ _ DI3 MU3 WM3'); [assumption| assumption| assumption| | | |].
  - rewrite EH3. split.
    + exists q1, q2, q3, q4. unfold zs_call_cells, zs_priv_cells, adler32_init. cbn [app msg_ptr di_zcalloc di_zcfree
      haG]. unfold ZG_ZALLOC, ZG_ZFREE. dsred. close_cells ZS3.
    + open_DSTAGs ST3. clear GA. tr_groupsAGs MUg.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells, BUSY_STATE; dsred; close_cells GA3| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
  - rewrite EH3. dsred. replace (dout asegs mC L rest0 (cset_adler (ds_strm s3) adler32_init)) with (dout asegs mC L rest0 (ds_strm s3)) by reflexivity.
    apply (dout_agree asegs mm mC L rest0 _ DOUT3 RM3). apply (agree_iv_of_munch _ mm mC _ _ MUg); [lia| lia| cbn [disjoint_from]; slia].
  - rewrite EH3. dsred. exact ROOM3.
  - unfold spF, deflA_saved. cbn [app]. exact FR3.
Qed.

Lemma defl_hdr_dictG : forall Σ c (Q : machine_state -> Prop) (X s2 : deflate_state) F (fc : fcsr0)
    (z1 z5 z6 z7 z8 z9 z11 z12 z14 z16 z17 z19 z20 z23 z24 z28 z29 z30 z31 : word) (k0 k128 k136 k152 : list byte) (mm : mem),
  zhdr_st X = set_status (set_strm (put_adler s2) (cset_adler (ds_strm (put_adler s2)) adler32_init)) BUSY_STATE -> ds_strm s2 = ds_strm X ->
  0 <= ds_pending s2 -> ds_pending s2 + 4 <= 4 * lbG -> 0 <= cs_adler (ds_strm X) < 2^64 ->
  DI Σ c s2 (spF L flush k0 k128 k136 k152) mm ->
  DKFPG Σ c Q (zhdr_st X) ->
  evt asegs Q (MS (mkR z1 (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) z5 z6 z7 z8 z9 (wz (dl_As L + 16)) z11 z12 (wz (dl_S L)) z14 (wz (gsh (dl_As L + 16))) z16 z17 (wz SHB) z19 z20 (wz (dl_As L + 76))
                   (wz (gsh (dl_As L + 40))) z23 z24 (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) z28 z29 z30 z31)
              F (wz (symaddr (Symbols.Asan.s_deflate + 0x66c)%Z)) fc None mm (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until mm. intros EH ES2 RP0 RP4 RAD DI3 KFP.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI3 as (DR3 & DOUT3 & ROOM3 & FR3 & ENV3 & PR3 & WM3 & ZSM). destruct ENV3 as [HA3 MI3 STK3 LOWf _ _ _ LVf _ ZSH3 _ LB3].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz (dl_Ab L)) = dl_Ab L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. pose proof (lag_zb _ _ _ _ _ LAY) as SEPzb.
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPsb. pose proof (lag_Sb _ _ _ _ _ LAY) as SEPSb. unfold apart, sh_apart in SEPSs, SEPzs, SEPzb, SEPsb, SEPSb.
  pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. unfold apart in SEPos, SEPob.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof DR3 as [ZS3 ST3]. destruct ZS3 as (q1 & q2 & q3 & q4 & ZS3). unfold zs_call_cells, zs_priv_cells in ZS3.
    cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS3.
  unfold ZG_ZALLOC, ZG_ZFREE in ZS3. rewrite ES2 in ZS3.
  pose proof ST3 as ST3'. open_DSTAGs ST3. open_A GA. open_pendGs Gpend. pose proof (lnag_pend _ LENS) as Lpend.
  unfold spF, deflA_saved in FR3. cbn [app] in FR3.
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) mm) as MU3. unfold deflA_W, slow_W in MU3. fold sp in MU3. pose proof (wmono_refl asegs mm) as WM3'.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * lbG)] mm) as MUf.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c s2 _ mm DI3) as AM3. unfold deflA_W, slow_W in AM3. fold sp in AM3.
  pose proof (unbox _ ROOM3) as RM3. unfold dout in DOUT3. rewrite ES2 in DOUT3, RM3. pose proof (outv_length rest0 (ds_strm X) RM3) as OL.
  remember (cs_adler (ds_strm X)) as a eqn:Ea.
  assert (R3 : 0 <= Z.shiftr a 24 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (R2 : 0 <= Z.shiftr a 16 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (R1 : 0 <= Z.shiftr a 8 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  zhide.
  zstep. ck3. slT. zstep. slT. zstep. slT.
  zstep. zstep. zstep. zstep. zs. ck3. zstep. slT.
  zstep. pb_store Gpend (ds_pending_buf s2) (4 * lbG) (dl_Ab L) (ds_pending s2) (wrap8 (Z.shiftr (wrap32 (Z.shiftr a 16)) 8)) ltac:(rewrite unsigned_lit by lia; exact (adler_b3 a RAD)).
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  zstep. pb_store Gpend (arr_set (ds_pending_buf s2) (ds_pending s2) (wrap8 (Z.shiftr (wrap32 (Z.shiftr a 16)) 8))) (4 * lbG) (dl_Ab L) (ds_pending s2 + 1)
      (wrap8 (Z.land (wrap32 (Z.shiftr a 16)) 255)) ltac:(rewrite unsigned_lit by lia; exact (adler_b2 a RAD)).
  zstep. zstep. zstep. zstep. zs. ck3. zstep. slT.
  zstep. pb_store Gpend (arr_set (arr_set (ds_pending_buf s2) (ds_pending s2) (wrap8 (Z.shiftr (wrap32 (Z.shiftr a 16)) 8))) (ds_pending s2 + 1) (wrap8 (Z.land (wrap32 (Z.shiftr a 16)) 255)))
      (4 * lbG) (dl_Ab L) (ds_pending s2 + 1 + 1) (wrap8 (Z.shiftr (Z.land a 65535) 8)) ltac:(rewrite unsigned_lit by lia; exact (adler_b1 a RAD)).
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  pb_store Gpend (arr_set (arr_set (arr_set (ds_pending_buf s2) (ds_pending s2) (wrap8 (Z.shiftr (wrap32 (Z.shiftr a 16)) 8))) (ds_pending s2 + 1) (wrap8 (Z.land (wrap32 (Z.shiftr a 16)) 255)))
                     (ds_pending s2 + 1 + 1) (wrap8 (Z.shiftr (Z.land a 65535) 8)))
      (4 * lbG) (dl_Ab L) (ds_pending s2 + 1 + 1 + 1) (wrap8 (Z.land (Z.land a 65535) 255)) ltac:(rewrite unsigned_lit by lia; exact (adler_b0 a RAD)).
  name_mem mB.
  eapply (defl_hdr_tailG Σ c Q X (put_adler s2)); [exact EH| unfold put_adler, putShortMSB, put_byte; dsred; exact ES2| | exact KFP].
  apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c s2 _ mm mB _ _ DI3 MU3 WM3'); [assumption| exact STK3| assumption| | | |].
  - split.
    + exists q1, q2, q3, q4. unfold put_adler, putShortMSB, put_byte, zs_call_cells, zs_priv_cells. cbn [app msg_ptr
      di_zcalloc di_zcfree haG]. unfold ZG_ZALLOC, ZG_ZFREE. dsred.
      rewrite ES2, <- Ea. exact ZS3.
    + clear ST3'. tr_groupsAGs MUf. unfold put_adler, putShortMSB, put_byte. rewrite ES2, <- Ea.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| unfold dpendGs; dsred; exact Gpend| close_lens_set LENS | exact LAY0| assumption| assumption].
  - unfold put_adler, putShortMSB, put_byte, dout. dsred. rewrite ES2. exact DOUT3.
  - unfold put_adler, putShortMSB, put_byte. dsred. exact ROOM3.
  - unfold spF, deflA_saved. cbn [app]. exact FR3.
Qed.

End HDRG.
Arguments DKHG : clear implicits. Arguments DKHG {ALLOC}.
Arguments DKFPG : clear implicits. Arguments DKFPG {ALLOC}.
