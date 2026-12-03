(* W5BD clone (                         ,                       ): W5BR/G/Zg_defl_hdr2A.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_defl_hdr2A.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_defl_hdr2A.v from live:BOBB/Zg_defl_hdr2A.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 71e864f4dd71e46de2efe248598861c2 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_path.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateBlk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Deflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.SendModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFastM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_defl_hdr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_armsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_pendA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_hdrA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_pshortA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac brFs := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz, ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brTs := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz, ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Lemma sx32_as_wz : forall w, sx32 w = wz (bv_swrap 32 (bv_unsigned w)).
Proof. intros w. reflexivity. Qed.
Lemma zx16_as_wz : forall w, zx16 w = wz (bv_unsigned w mod 2^16).
Proof. intros w. reflexivity. Qed.
Lemma swrap32_mod32 : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof.
  intros z. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn -[Z.add Z.sub Z.modulo Z.pow Z.mul].
  Z.div_mod_to_equations. lia.
Qed.

Section HDR2G.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

Definition DKFPG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 y20 y22 y25 y26 y27 y28 y29 y30 y31 : word) (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m ->
    evt bosegs Q (MS (mkR (wz 0x8ac44) (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_S L)) y11 y12 y13 y14 y15 y16 y17 y18
                         (wz (dl_As L)) y20 (wz SHB) y22 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZA_FLUSH_PENDING) fc None m (seg_rom bosegs)).

Lemma defl_hdr_tailG : forall Σ c (Q : machine_state -> Prop) (X s3 : deflate_state) F (fc : fcsr0)
    (z1 z5 z6 z7 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z20 z22 z25 z26 z27 z28 z29 z30 z31 : word) (k0 k128 : list byte) (mm : mem),
  zhdr_st X = set_status (set_strm s3 (cset_adler (ds_strm s3) adler32_init)) BUSY_STATE -> ds_strm s3 = ds_strm X ->
  DI Σ c s3 (spF L flush k0 k128) mm ->
  DKFPG Σ c Q (zhdr_st X) ->
  evt bosegs Q (MS (mkR z1 (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) z5 z6 z7 (wz (dl_As L + 40)) z9 z10 z11 z12 z13 z14 z15 z16 z17 z18
                   (wz (dl_As L)) z20 (wz SHB) z22 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) z25 z26 z27 z28 z29 z30 z31)
              F (wz 0x8abf8) fc None mm (seg_rom bosegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until mm. intros EH3 ES3 DI3 KFP.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI3 as (DR3 & DOUT3 & ROOM3 & FR3 & ENV3 & PR3 & WM3 & ZSM). destruct ENV3 as [HA3 MI3 STK3 LOWf _ _ _ LVf _ ZSH3 _ LB3].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof DR3 as [ZS3 ST3]. destruct ZS3 as (q1 & q2 & q3 & q4 & ZS3). unfold zs_call_cells, zs_priv_cells in ZS3. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS3.
  unfold ZA_ZCALLOC, ZA_ZCFREE in ZS3.
  pose proof (stg_A _ _ _ _ _ _ _ _ _ ST3) as GA3. open_A GA3.
  unfold spF, deflA_saved in FR3. cbn [app] in FR3.
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) mm) as MU3. unfold deflA_W, slow_W in MU3. fold sp in MU3. pose proof (wmono_refl bosegs mm) as WM3'.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c s3 _ mm DI3) as AM3. unfold deflA_W, slow_W in AM3. fold sp in AM3.
  pose proof (munch_refl [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] mm) as MUg.
  pose proof (unbox _ ROOM3) as RM3.
  zhide.
  zstep. zstep. zstep. zstep.
  call (adler32_null_specA (sp + -256) lo 0 0).
  1:{ exact STK3. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
  1:{ apply (af_client_consts RT AF Σ). apply AM3; assumption. } 1:{ assumption. }
  zstep. zstep. ck3. slT. zs.
  zstep. slT. zstep. zs. zstep. zstep. name_mem mC.
  unfold DKFPG in KFP. eapply KFP.
  apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c s3 _ mm mC _ _ DI3 MU3 WM3'); [assumption| assumption| assumption| | | |].
  - rewrite EH3. split.
    + exists q1, q2, q3, q4. unfold zs_call_cells, zs_priv_cells, adler32_init. cbn [app msg_ptr di_zcalloc di_zcfree haI]. unfold ZA_ZCALLOC, ZA_ZCFREE. dsred. close_cells ZS3.
    + open_DSTAGs ST3. clear GA. tr_groupsAGs MUg.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells, BUSY_STATE; dsred; close_cells GA3| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
  - rewrite EH3. dsred. replace (dout bosegs mC L rest0 (cset_adler (ds_strm s3) adler32_init)) with (dout bosegs mC L rest0 (ds_strm s3)) by reflexivity.
    apply (dout_agree bosegs mm mC L rest0 _ DOUT3 RM3). apply (agree_iv_of_munch _ mm mC _ _ MUg); [lia| lia| cbn [disjoint_from]; slia].
  - rewrite EH3. dsred. exact ROOM3.
  - unfold spF, deflA_saved. cbn [app]. exact FR3.
Qed.

Lemma defl_hdr_dict2G : forall Σ c (Q : machine_state -> Prop) (X s1 s2 : deflate_state) F (fc : fcsr0)
    (z1 z5 z6 z7 z9 z10 z11 z12 z13 z14 z15 z16 z17 z22 z25 z26 z27 z28 z29 z30 z31 : word) (k0 k128 : list byte) (mm : mem),
  zhdr_st X = set_status (set_strm (put_adler s1) (cset_adler (ds_strm (put_adler s1)) adler32_init)) BUSY_STATE ->
  s2 = putShortMSB s1 (wrap32 (Z.shiftr (cs_adler (ds_strm X)) 16)) -> ds_strm s1 = ds_strm X ->
  0 <= ds_pending s1 -> ds_pending s1 + 4 <= 4 * lbG -> ds_lit_bufsize s1 = lbG -> 0 <= cs_adler (ds_strm X) < 2^64 ->
  DI Σ c s2 (spF L flush k0 k128) mm ->
  DKFPG Σ c Q (zhdr_st X) ->
  evt bosegs Q (MS (mkR z1 (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) z5 z6 z7 (wz (dl_As L + 40)) z9 z10 z11 z12 z13 z14 z15 z16 z17 (wz (dl_S L + 96))
                   (wz (dl_As L)) (wz (gsh (dl_S L + 96))) (wz SHB) z22 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) z25 z26 z27 z28 z29 z30 z31)
              F (wz 0x8abe0) fc None mm (seg_rom bosegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until mm. intros EH ES2 ES1 RP0 RP4 LBS RAD DI3 KFP.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI3 as (DR3 & DOUT3 & ROOM3 & FR3 & ENV3 & PR3 & WM3 & ZSM). destruct ENV3 as [HA3 MI3 STK3 LOWf _ _ _ LVf _ ZSH3 _ LB3].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  pose proof DR3 as [ZS3 ST3]. destruct ZS3 as (q1 & q2 & q3 & q4 & ZS3). unfold zs_call_cells, zs_priv_cells in ZS3. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS3.
  unfold ZA_ZCALLOC, ZA_ZCFREE in ZS3.
  assert (ESA : cs_adler (ds_strm s2) = cs_adler (ds_strm X)) by (rewrite ES2; unfold putShortMSB, put_byte; dsred; rewrite ES1; reflexivity). rewrite ESA in ZS3.
  assert (EP2 : ds_pending s2 = ds_pending s1 + 1 + 1) by (rewrite ES2; unfold putShortMSB, put_byte; dsred; reflexivity).
  assert (LBS2 : ds_lit_bufsize s2 = lbG) by (rewrite ES2; unfold putShortMSB, put_byte; dsred; exact LBS).
  unfold spF, deflA_saved in FR3. cbn [app] in FR3.
  remember (cs_adler (ds_strm X)) as a eqn:Ea.
  assert (EUa : bv_unsigned (wz a) = a) by (apply unsigned_lit; lia).
  zhide.
  zstep. slT.
  rd_lo2 ZS3 96%nat. zstep. rewrite ?zx16_as_wz, ?EUa. zstep. zstep. clear RD.
  eapply (defl_pshortG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q s2 (a mod 2^16) (Z.land a 65535) 0x8abf8 (spF L flush k0 k128));
    [exact DI3| reflexivity| | | lia| lia| exact LBS2| lia| reflexivity|].
  { change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small. pose proof (Z.mod_pos_bound a (2^16) ltac:(lia)). lia. }
  { change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound a (2^16) ltac:(lia)). lia. }
  intros m2 u5 u6 u10 u11 u12 u13 u14 u15 u16 u17 DI4.
  eapply (defl_hdr_tailG Σ c Q X (put_adler s1)); [exact EH| | | exact KFP].
  - unfold put_adler, putShortMSB, put_byte. dsred. exact ES1.
  - replace (put_adler s1) with (putShortMSB s2 (Z.land a 65535)); [exact DI4|]. unfold put_adler. rewrite ES1, <- Ea, ES2. reflexivity.
Qed.

Lemma defl_hdr_midG : forall Σ c (Q : machine_state -> Prop) (X s1 : deflate_state) F (fc : fcsr0)
    (z1 z5 z6 z7 z9 z10 z11 z12 z13 z14 z15 z16 z17 z22 z25 z26 z27 z28 z29 z30 z31 : word) (k0 k128 : list byte) (mm : mem),
  (ds_strstart X = 0 -> zhdr_st X = set_status (set_strm s1 (cset_adler (ds_strm s1) adler32_init)) BUSY_STATE) ->
  (ds_strstart X <> 0 -> zhdr_st X = set_status (set_strm (put_adler s1) (cset_adler (ds_strm (put_adler s1)) adler32_init)) BUSY_STATE) ->
  ds_strm s1 = ds_strm X -> ds_strstart s1 = ds_strstart X -> 0 <= ds_strstart X < 2^31 ->
  0 <= ds_pending s1 -> ds_pending s1 + 4 <= 4 * lbG -> ds_lit_bufsize s1 = lbG -> 0 <= cs_adler (ds_strm X) < 2^64 ->
  DI Σ c s1 (spF L flush k0 k128) mm ->
  DKFPG Σ c Q (zhdr_st X) ->
  evt bosegs Q (MS (mkR z1 (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) z5 z6 z7 (wz (dl_As L + 40)) z9 z10 z11 z12 z13 z14 z15 z16 z17 (wz (dl_As L + 172))
                   (wz (dl_As L)) (wz (gsh (dl_As L + 172))) (wz SHB) z22 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) z25 z26 z27 z28 z29 z30 z31)
              F (wz 0x8ab9c) fc None mm (seg_rom bosegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until mm. intros EH0 EH1 ES1 SS1 RSS RP0 RP4 LBS RAD DI3 KFP.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI3 as (DR3 & DOUT3 & ROOM3 & FR3 & ENV3 & PR3 & WM3 & ZSM). destruct ENV3 as [HA3 MI3 STK3 LOWf _ _ _ LVf _ ZSH3 _ LB3].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof DR3 as [ZS3 ST3]. destruct ZS3 as (q1 & q2 & q3 & q4 & ZS3). unfold zs_call_cells, zs_priv_cells in ZS3. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS3.
  unfold ZA_ZCALLOC, ZA_ZCFREE in ZS3. rewrite ES1 in ZS3.
  pose proof (stg_A _ _ _ _ _ _ _ _ _ ST3) as GA3. open_A GA3. rewrite SS1 in GA3.
  unfold spF, deflA_saved in FR3. cbn [app] in FR3.
  remember (cs_adler (ds_strm X)) as a eqn:Ea.
  assert (R2 : 0 <= Z.shiftr a 16 < 2^48) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (EU2 : bv_unsigned (wz (Z.shiftr a 16)) = Z.shiftr a 16) by (apply unsigned_lit; lia).
  assert (RSS' : - 2^31 <= ds_strstart X < 2^31) by lia.
  zhide.
  zstep. slT. zs. zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
  -
    eapply (defl_hdr_tailG Σ c Q X s1); [exact (EH0 ltac:(lia))| exact ES1| exact DI3| exact KFP].
  -
    zstep. zstep. ck3. slT.
    zstep. zstep. zs. rewrite ?sx32_as_wz, ?EU2, ?Z.add_0_r. zstep. zstep.
      eapply (defl_pshortG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q s1 (bv_swrap 32 (Z.shiftr a 16)) (wrap32 (Z.shiftr a 16)) 0x8abe0 (spF L flush k0 k128));
      [exact DI3| reflexivity| | apply wrap32_range| lia| lia| exact LBS| lia| reflexivity|].
    { rewrite swrap32_mod32, wrap32_mod. reflexivity. }
    intros m2 u5 u6 u10 u11 u12 u13 u14 u15 u16 u17 DI4.
    eapply (defl_hdr_dict2G Σ c Q X s1); [exact (EH1 ltac:(lia))| reflexivity| exact ES1| exact RP0| exact RP4| exact LBS| rewrite <- Ea; exact RAD| rewrite <- Ea; exact DI4| exact KFP].
Qed.

Ltac decide_closed := vm_compute; repeat split; first [ reflexivity | discriminate | intro; discriminate | congruence ].
Ltac unhide_sym := repeat match goal with H : Box (?v = _) |- _ => apply unbox in H; subst v end.
Ltac by_flags X EF :=
  unhide_sym; destruct (hflags_range X) as [E|[E|[E|E]]]; rewrite E in EF; cbn [Z.mul] in EF;
  lazymatch type of EF with ?f = ?c => subst f end; decide_closed.
Ltac hide_q X EF RF16 Eh14 h :=
  lazymatch goal with |- context [Some (Z_to_bv 64 (Z.shiftr ?a 4))] =>
    remember (Z.shiftr a 4) as jq eqn:Ejq in |- *; apply box in Ejq;
    assert (Qd : 31 * jq <= h < 31 * jq + 31) by (generalize Ejq Eh14; clear - GR EF RF16; intros Ejq Eh14; by_flags X EF) end.
Ltac hide_r X EF RF16 Eh14 Ejq h14 jq :=
  match goal with |- context [Some (Z_to_bv 64 ?t)] =>
    lazymatch t with context [h14] => lazymatch t with context [jq] =>
      remember t as jr eqn:Ejr in |- *; apply box in Ejr;
      assert (Rd : 0 <= jr < 31) by (generalize Ejr Eh14 Ejq; clear - GR EF RF16; intros Ejr Eh14 Ejq; by_flags X EF) end end end.

Lemma defl_hbytesG : forall Σ c (Q : machine_state -> Prop) (X : deflate_state) (f16 : Z) F (fc : fcsr0)
    (y1 y5 y6 y7 y9 y12 y13 y14 y15 y16 y17 y18 y25 y26 y27 y28 y29 y30 y31 : word) (j0 j128 : list byte) (m : mem),
  f16 = 64 * hflags X ->
  ds_wrap X = 1 -> ds_w_bits X = 15 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 1 ->
  0 <= ds_strstart X < 2^31 -> 0 <= ds_pending X -> ds_pending X + 6 <= 4 * lbG -> ds_lit_bufsize X = lbG ->
  0 <= cs_adler (ds_strm X) < 2^64 ->
  DI Σ c X (spF L flush j0 j128) m ->
  DKFPG Σ c Q (zhdr_st X) ->
  evt bosegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz f16) (wz (ds_w_bits X)) y12 y13 y14 y15 y16 y17 y18
                   (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
              F (wz 0x8ab1c) fc None m (seg_rom bosegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EF WR WB LV SG RSS RP0 RP6 LBS RAD DI0 KFP.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (zhdr_eqg X WB SG) as EH. cbv zeta in EH.
  pose proof DR as [ZS ST]. pose proof (stg_A _ _ _ _ _ _ _ _ _ ST) as GA. open_A GA.
  assert (RW : - 2^31 <= ds_wrap X < 2^31) by lia. assert (RWB : - 2^31 <= ds_w_bits X < 2^31) by lia.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  assert (RSS' : - 2^31 <= ds_strstart X < 2^31) by lia.
  assert (RF16 : 0 <= f16 <= 192) by (pose proof (hflags_range X) as HF; clear - GRw GRh GRl GRwa GRha GRla EF HF; lia).

  assert (X1F : forall b, ds_strstart (putShortMSB X b) = ds_strstart X /\ ds_pending (putShortMSB X b) = ds_pending X + 1 + 1
                          /\ ds_strm (putShortMSB X b) = ds_strm X /\ ds_lit_bufsize (putShortMSB X b) = ds_lit_bufsize X).
  { intros b. unfold putShortMSB, put_byte. dsred. repeat split; reflexivity. }
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  zhide.
  zstep. ck3. slT.

  rewrite WB. xstep. xstep. xstep. xstep. zs.
  destruct (Z.eq_dec (ds_strstart X) 0) as [SS0|SSN].
  - replace (ds_strstart X =? 0) with true in EH by (symmetry; apply Z.eqb_eq; exact SS0).
    rewrite SS0. xstep.
    remember (Z.lor f16 30720) as h14 eqn:Eh14 in |- *.
    assert (R14 : 30720 <= h14 < 30976)
      by (clear - GRw GRh GRl GRwa GRha GRla Eh14 EF RF16; subst h14; destruct (hflags_range X) as [E|[E|[E|E]]]; rewrite E in EF; cbn [Z.mul] in EF; subst f16; decide_closed).
    apply box in Eh14.
    xstep. xstep. xstep. zstep. change (Z.b2z (0 <? 0)) with 0. do 2 xstep.
    try match goal with |- context [Some (Z_to_bv 64 (Z.lor ?a ?b))] =>
      replace (Z.lor a b) with h14 by (generalize Eh14; clear - GRw GRh GRl GRwa GRha GRla EF RF16; intros Eh14; by_flags X EF) end.
    do 7 xstep. hide_q X EF RF16 Eh14 h14. do 3 xstep. hide_r X EF RF16 Eh14 Ejq h14 jq. do 2 xstep.
    lazymatch goal with |- context [Some (Z_to_bv 64 (Z.lxor ?a 31))] =>
      remember (Z.lxor a 31) as v14 eqn:Ev14 in |- *; apply box in Ev14;
      assert (HBB : Box (Z.shiftr (v14 mod 2^32) 8 = 120 /\ Z.land (v14 mod 2^32) 255 = hb0 (hflags X)))
        by (apply box; generalize Ev14 Ejr Ejq Eh14; clear - GRw GRh GRl GRwa GRha GRla EF RF16; intros Ev14 Ejr Ejq Eh14; unhide_sym;
            destruct (hflags_range X) as [E|[E|[E|E]]]; rewrite E in EF |- *; cbn [Z.mul] in EF; subst f16; unfold hb0; cbn [Z.eqb Pos.eqb]; split; vm_compute; reflexivity) end.
    clear Eh14 Ejq Ejr Ev14 Qd Rd R14.
    zstep. zstep.
    eapply (defl_pshortG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X v14 (v14 mod 2^32) 0x8ab9c (spF L flush j0 j128));
      [exact DI0| reflexivity| reflexivity| apply Z.mod_pos_bound; lia| lia| lia| exact LBS| lia| reflexivity|].
    intros m1 u5 u6 u10 u11 u12 u13 u14 u15 u16 u17 DI1.
    destruct (X1F (v14 mod 2^32)) as (S1 & P1 & T1 & B1).
    eapply (defl_hdr_midG Σ c Q X (putShortMSB X (v14 mod 2^32)));
      [ intros _; rewrite EH; unfold putShortMSB; cbv zeta; rewrite (proj1 (unbox _ HBB)), (proj2 (unbox _ HBB)); reflexivity
      | intros NE; exfalso; exact (NE SS0)
      | exact T1| exact S1| exact RSS| rewrite P1; lia| rewrite P1; lia| rewrite B1; exact LBS| exact RAD| exact DI1| exact KFP].
  - replace (ds_strstart X =? 0) with false in EH by (symmetry; apply Z.eqb_neq; exact SSN).
    xstep.
    remember (Z.lor f16 30720) as h14 eqn:Eh14 in |- *.
    assert (R14 : 30720 <= h14 < 30976)
      by (clear - GRw GRh GRl GRwa GRha GRla Eh14 EF RF16; subst h14; destruct (hflags_range X) as [E|[E|[E|E]]]; rewrite E in EF; cbn [Z.mul] in EF; subst f16; decide_closed).
    apply box in Eh14.
    xstep. xstep. xstep. zstep. replace (0 <? ds_strstart X) with true by (symmetry; apply Z.ltb_lt; lia). change (Z.b2z true) with 1. do 2 xstep.
    match goal with |- context [Some (Z_to_bv 64 (Z.lor ?a ?b))] =>
      replace (Z.lor a b) with (h14 + 32) by (generalize Eh14; clear - GRw GRh GRl GRwa GRha GRla EF RF16; intros Eh14; by_flags X EF) end.
    assert (R14' : 30752 <= h14 + 32 < 31008) by (clear - GRw GRh GRl GRwa GRha GRla R14; lia).
    do 7 xstep. hide_q X EF RF16 Eh14 (h14 + 32). do 3 xstep. hide_r X EF RF16 Eh14 Ejq h14 jq. do 2 xstep.
    lazymatch goal with |- context [Some (Z_to_bv 64 (Z.lxor ?a 31))] =>
      remember (Z.lxor a 31) as v14 eqn:Ev14 in |- *; apply box in Ev14;
      assert (HBB : Box (Z.shiftr (v14 mod 2^32) 8 = 120 /\ Z.land (v14 mod 2^32) 255 = hb1 (hflags X)))
        by (apply box; generalize Ev14 Ejr Ejq Eh14; clear - GRw GRh GRl GRwa GRha GRla EF RF16; intros Ev14 Ejr Ejq Eh14; unhide_sym;
            destruct (hflags_range X) as [E|[E|[E|E]]]; rewrite E in EF |- *; cbn [Z.mul] in EF; subst f16; unfold hb1; cbn [Z.eqb Pos.eqb]; split; vm_compute; reflexivity) end.
    clear Eh14 Ejq Ejr Ev14 Qd Rd R14 R14'.
    zstep. zstep.
    eapply (defl_pshortG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X v14 (v14 mod 2^32) 0x8ab9c (spF L flush j0 j128));
      [exact DI0| reflexivity| reflexivity| apply Z.mod_pos_bound; lia| lia| lia| exact LBS| lia| reflexivity|].
    intros m1 u5 u6 u10 u11 u12 u13 u14 u15 u16 u17 DI1.
    destruct (X1F (v14 mod 2^32)) as (S1 & P1 & T1 & B1).
    eapply (defl_hdr_midG Σ c Q X (putShortMSB X (v14 mod 2^32)));
      [ intros E0; exfalso; exact (SSN E0)
      | intros _; rewrite EH; unfold put_adler, putShortMSB; cbv zeta; rewrite (proj1 (unbox _ HBB)), (proj2 (unbox _ HBB)); reflexivity
      | exact T1| exact S1| exact RSS| rewrite P1; lia| rewrite P1; lia| rewrite B1; exact LBS| exact RAD| exact DI1| exact KFP].
Qed.

Lemma defl_hdrG : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  ds_status X = 42 -> ds_wrap X = 1 -> ds_w_bits X = 15 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 1 ->
  0 <= ds_strstart X < 2^31 -> 0 <= ds_pending X -> ds_pending X + 6 <= 4 * lbG -> ds_lit_bufsize X = lbG ->
  0 <= cs_adler (ds_strm X) < 2^64 ->
  DKFPG Σ c Q (zhdr_st X) ->
  DKHG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X ST42 WR WB LV SG RSS RP0 RP6 LBS RAD KFP. unfold DKHG, DKG. intros F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof DR as [ZS ST]. pose proof (stg_A _ _ _ _ _ _ _ _ _ ST) as GA. open_A GA.
  assert (RW : - 2^31 <= ds_wrap X < 2^31) by lia. assert (RWB : - 2^31 <= ds_w_bits X < 2^31) by lia.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  assert (RST : - 2^31 <= ds_status X < 2^31) by lia. assert (RSS' : - 2^31 <= ds_strstart X < 2^31) by lia.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  assert (JN : forall (f16 : Z) (y12 y13 : word), f16 = 64 * hflags X ->
    evt bosegs Q (MS (mkR y1 (wz (sp + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz f16) (wz (ds_w_bits X)) y12 y13 y14 y15 y16 y17 y18
                     (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                F (wz 0x8ab1c) fc None m (seg_rom bosegs))).
  { intros f16 z12 z13 EF. exact (defl_hbytesG Σ c Q X f16 F fc y1 y5 y6 y7 y9 z12 z13 y14 y15 y16 y17 y18 y25 y26 y27 y28 y29 y30 y31 j0 j128 m
                                     EF WR WB LV SG RSS RP0 RP6 LBS RAD DI0 KFP). }
  zhide.

  zstep. ck3. slT. zs. zstep. brF.
  zstep. slT. zs. rewrite ST42. zstep. zstep. closed_br.
  zstep. ck3. slT.
  zstep. zstep. zstep. zstep. zs. slT.
  zs. zstep. zstep. brFs.
  zstep. ck3. slT. zs.

  zstep. zstep. if_cases KL2; zify_cond KL2; rewrite ?signed_wz, ?unsigned_lit in KL2 by lia.
  -
    zstep. zstep. if_cases KL6; zify_cond KL6; rewrite ?signed_wz, ?unsigned_lit in KL6 by lia.
    +
      zstep. if_cases KE6; zify_cond KE6; rewrite ?signed_wz, ?unsigned_lit in KE6 by lia.
      *
        zstep. zstep. zstep. apply JN. clear - GRw GRh GRl GRwa GRha GRla KL2 KL6 KE6. unfold hflags. destruct (Z.ltb_spec (ds_level X) 2); [lia|]. destruct (Z.ltb_spec (ds_level X) 6); [lia|].
        destruct (Z.eqb_spec (ds_level X) 6); lia.
      *
        zstep. zstep. zstep. zstep. apply JN. clear - GRw GRh GRl GRwa GRha GRla KL2 KL6 KE6. unfold hflags. destruct (Z.ltb_spec (ds_level X) 2); [lia|]. destruct (Z.ltb_spec (ds_level X) 6); [lia|].
        destruct (Z.eqb_spec (ds_level X) 6); lia.
    +
      zstep. zstep. zstep. zstep. apply JN. clear - GRw GRh GRl GRwa GRha GRla KL2 KL6. unfold hflags. destruct (Z.ltb_spec (ds_level X) 2); [lia|]. destruct (Z.ltb_spec (ds_level X) 6); lia.
  -
    zstep. zstep. apply JN. clear - GRw GRh GRl GRwa GRha GRla KL2. unfold hflags. destruct (Z.ltb_spec (ds_level X) 2); lia.
Qed.

Definition DKFRG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y22 y25 y26 y27 y28 y29 y30 y31 : word) (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m ->
    evt bosegs Q (MS (mkR (wz 0x8ac44) (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18
                         (wz (dl_As L)) y20 (wz SHB) y22 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz 0x8ac44) fc None m (seg_rom bosegs)).

Lemma defl_hdr_retG : forall Σ c (Q : machine_state -> Prop) (X2 : deflate_state),
  0 <= ds_pending X2 < 2^64 -> 0 <= ds_status X2 < 1000 ->
  (ds_pending X2 <> 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 0) (set_last_flush X2 (-1))) ->
  (ds_pending X2 = 0 -> DKC RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X2) ->
  DKFRG Σ c Q X2.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X2 RPF RST KLF K113. unfold DKFRG. intros F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof DR as [ZS ST]. pose proof (stg_A _ _ _ _ _ _ _ _ _ ST) as GA. open_A GA.
  assert (RST' : - 2^31 <= ds_status X2 < 2^31) by lia.
  pose proof (rw_cells_app_r' m _ [CB 56 j0; C8 (wz (gsh (dl_S L + 32))); C8 (wz (dl_S L + 32)); C8 (wz (gsh (dl_As L + 76)))] _ FR) as FR80.
  cbn [cells_size csize Nat.add app Z.of_nat Pos.of_succ_nat Pos.succ] in FR80.
  replace (bv_unsigned (r_sp r) + -256 + 80) with (sp + -176) in FR80 by lia.
  pose proof FR as FR0. unfold spF, deflA_saved in FR. cbn [app] in FR.
  zhide.
  zstep. zstep. slT. zstep. zstep. if_cases KP; zify_cond KP; rewrite ?unsigned_lit in KP by lia.
  -
    zstep. slT. zs. zstep. zstep.
    unfold DKC, DKG in K113. eapply (K113 ltac:(lia)). exact DI0.
  -
    zstep. zstep. sl. zstep.
    eapply (defl_lfG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X2); [exact DI0| reflexivity| exact FR80| exact (KLF ltac:(lia))].
Qed.
End HDR2G.
Arguments DKFPG : clear implicits.
Arguments DKFRG : clear implicits.
