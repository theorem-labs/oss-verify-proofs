(* W5BD clone (                         ,                       ): W5BR/G/Z_defl_kitA.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_defl_kitA.v md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5b-carry P4 (          ): W5B/A/Z_defl_kitA.v from live:BOBB/Z_defl_kitA.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 8a5340e46b3ada7b79b4d0477a47fbd8 *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Notation gsh a := (Z.shiftr a 3 + SHB).

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Definition ZA_DEFL_EPI : Z := 0x8d184.
Definition ZA_DEFL_LF : Z := 0x8d174.
Definition ZA_DEFL_OK : Z := 0x8d160.
Definition ZA_DEFL_SE : Z := 0x8d1c0.
Definition ZA_DEFL_P1 : Z := 0x8a7e8.
Definition ZA_DEFL_DISP : Z := 0x8a900.
Definition ZA_DEFL_CHAIN : Z := 0x8aca0.
Definition ZA_DEFL_B90 : Z := 0x8ca4c.
Definition ZA_DEFL_B98 : Z := 0x8ca64.
Definition ZA_DEFL_FIN : Z := 0x8cd90.
Definition ZA_DEFL_TRAP : Z := 0x8d230.
Definition ZA_GOT_ERRMSG : Z := 0xc1ea8.
Definition ZA_ERRMSG : Z := 0xc0f60.
Definition ZA_CFG_TABLE : Z := 0xc0ea0.
Definition ZA_CFG6_FUNC : Z := 0xc0f08.
Definition ZA_PUTSHORT : Z := 0x8e170.

Definition deflA_saved (r : sregs) : list cell :=
  [C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r);
   C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition spE (L : dlay) (flush : Z) (j0 j128 : list byte) : list cell :=
  [CB 104 j0; C8 (wz (gsh (dl_S L + 8))); C8 (wz (dl_S L + 8)); C8 (wz flush); CB 16 j128; C8 (wz (dl_S L))].

Definition spP (L : dlay) (flush : Z) (j0 j88 j128 : list byte) : list cell :=
  [CB 72 j0; C8 (wz (gsh (dl_As L + 76))); C8 (wz (dl_As L + 76)); CB 16 j88; C8 (wz (gsh (dl_S L + 8))); C8 (wz (dl_S L + 8)); C8 (wz flush);
   CB 8 j128; C8 (wz (gsh (dl_As L + 40))); C8 (wz (dl_S L))].

Definition spF (L : dlay) (flush : Z) (j0 j128 : list byte) : list cell :=
  [CB 56 j0; C8 (wz (gsh (dl_S L + 32))); C8 (wz (dl_S L + 32)); C8 (wz (gsh (dl_As L + 76))); C8 (wz (dl_As L + 76)); C8 (wz (dl_As L + 8)); C8 (wz (gsh (dl_As L + 8)));
   C8 (wz (gsh (dl_S L + 8))); C8 (wz (dl_S L + 8)); C8 (wz flush); CB 8 j128; C8 (wz (gsh (dl_As L + 40))); C8 (wz (dl_S L))].

Definition deflA_W (L : dlay) (wsG hsG lbG : Z) (rest0 : list byte) (lo : Z) (r : sregs) : list ivl := slow_W L wsG hsG lbG rest0 lo (bv_unsigned (r_sp r)).

Section KIT.
Variable RT : rt_sig.

Record defl_ctxA (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop := mkDctxA {
  dc_lo : lo + ZA_DEFL_STACK <= bv_unsigned (r_sp r);
  dc_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  dc_top : bv_unsigned (r_sp r) + 16 <= USTACK_TOP;
  dc_los : 0x7fff7f800000 <= lo;
  dc_lay : dlay_okAG haI L wsG hsG lbG;
  dc_bel : dlay_belowAG L wsG hsG lbG lo (bv_unsigned (r_sp r));
  dc_io : dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo (bv_unsigned (r_sp r));
  dc_din : din bosegs me L inp;
  dc_low : rt_sp0 RT Σ0 - STACK_WIN <= lo;
  dc_sp0 : bv_unsigned (r_sp r) <= rt_ceil RT Σ0;
  dc_live : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ0);
  dc_frame : shome (rt_live RT Σ0) (rt_frames RT Σ0) (dchunksAG L wsG hsG lbG) (dl_S L);
  dc_frames : (length (rt_frames RT Σ0) + ZA_FRAMES <= FRAMES_MAX)%nat;
  dc_inch : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 (bv_unsigned (r_sp r)) (dl_NI L) (zlength inp);
  dc_outch : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0));
  dc_fl : flush = Z_NO_FLUSH \/ flush = Z_FINISH;
  dc_credit : ZA_DEFL_COST <= rt_credit RT Σ0;
  dc_tp : r_tp r = wz TP_A }.

Definition DINVA (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem)
    (Σ : rts RT) (c : Z) (X : deflate_state) (spc : list cell) (m : mem) : Prop :=
  DREPAGs haI bosegs m L X wsG hsG lbG /\ dout bosegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ rw_cells bosegs m (bv_unsigned (r_sp r) + -256) (spc ++ deflA_saved r)
  /\ denvAG RT Σ m L wsG hsG lbG (bv_unsigned (r_sp r) + -256) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L wsG hsG lbG rest0 lo r) me m
  /\ wmono bosegs me m /\ za_same RT Σ0 Σ c.

Lemma za_same_trans : forall Σ0 Σ Σ' c cost, za_same RT Σ0 Σ c -> za_same RT Σ Σ' cost -> za_same RT Σ0 Σ' (c + cost).
Proof. intros Σ0 Σ Σ' c cost (A1 & A2 & A3 & A5 & A4 & A6) (B1 & B2 & B3 & B5 & B4 & B6). unfold za_same. rewrite B1, B2, B3, B5. repeat split; try assumption; first [lia | intros mo H; exact (B6 mo (A6 mo H))]. Qed.

Section CTX.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : fcsr0) (me : mem).
Let fbw : word := wz (bv_unsigned (r_sp r) + -256).
Let DI := DINVA Σ0 L wsG hsG lbG rest0 lo r me.

Definition DKE (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (w : word) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word)
         (spc : list cell) (m' : mem),
    DI Σ c X spc m' -> cells_size spc = 152%nat ->
    evt bosegs Q (MS (mkR y1 fbw (r_gp r) (r_tp r) y5 y6 y7 y8 y9 w y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZA_DEFL_EPI) fc None m' (seg_rom bosegs)).

Definition DK1 (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y8 y9 y10 y14 y15 y16 y17 y18 y20 y22 y25 y26 y27 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m' : mem),
    DI Σ c X (spE L flush j0 j128) m' ->
    evt bosegs Q (MS (mkR y1 fbw (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 (wz flush) (wz (dl_S L)) (wz (cs_avail_in (ds_strm X))) y14 y15 y16 y17 y18
                         (wz (dl_As L)) y20 (wz SHB) y22 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZA_DEFL_P1) fc None m' (seg_rom bosegs)).

Definition DKB (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y9 y10 y13 y14 y15 y16 y17 y18 y25 y26 y27 y28 y29 y30 y31 : word)
         (j0 j88 j128 : list byte) (m' : mem),
    DI Σ c X (spP L flush j0 j88 j128) m' ->
    evt bosegs Q (MS (mkR y1 fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 y10 (wz flush) (wz (dl_S L)) y13 y14 y15 y16 y17 y18
                         (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZA_DEFL_DISP) fc None m' (seg_rom bosegs)).

Definition DKG (pc : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (x10 x20 x22 : word) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y9 y13 y14 y15 y16 y17 y18 y25 y26 y27 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m' : mem),
    DI Σ c X (spF L flush j0 j128) m' ->
    evt bosegs Q (MS (mkR y1 fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 x10 (wz flush) (wz (dl_S L)) y13 y14 y15 y16 y17 y18
                         (wz (dl_As L)) x20 (wz SHB) x22 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom bosegs)).
Definition DKC Σ c Q X := forall x20 x22, DKG ZA_DEFL_CHAIN Σ c Q (wz (ds_status X)) x20 x22 X.
Definition DK90 Σ c Q X := forall x10, DKG ZA_DEFL_B90 Σ c Q x10 (wz (dl_S L + 32)) (wz (gsh (dl_S L + 32))) X.
Definition DK98 Σ c Q X := forall x10, DKG ZA_DEFL_B98 Σ c Q x10 (wz (dl_S L + 32)) (wz (gsh (dl_S L + 32))) X.
Definition DKF Σ c Q X := forall x10, DKG ZA_DEFL_FIN Σ c Q x10 (wz (dl_S L + 32)) (wz (gsh (dl_S L + 32))) X.

Definition defl_retA (Σ : rts RT) (c : Z) (dF : deflate_state) (w : word) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F (fc : fcsr0) (m' : mem),
    ms' = MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) w a1 a2 a3 a4 a5 a6 a7
                  (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
             F (ret_pc (r_ra r)) fc None m' (seg_rom bosegs)
    /\ rt_after RT Σ (bv_unsigned (r_sp r)) lo me m'
    /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L wsG hsG lbG rest0 lo r) me m'
    /\ za_same RT Σ0 Σ c
    /\ DREPAGs haI bosegs m' L dF wsG hsG lbG /\ din bosegs m' L inp /\ dout bosegs m' L rest0 (ds_strm dF).

Hypothesis AF : art_facts RT.
Hypothesis CTX : defl_ctxA Σ0 L wsG hsG lbG flush inp rest0 lo r me.

Lemma rw_cells_app_r' : forall (m : mem) a cs1 cs2, rw_cells bosegs m a (cs1 ++ cs2) -> rw_cells bosegs m (a + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m a cs1 cs2 [[Hw Hb] W]. rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb as [_ Hb2].
  apply cells_wf_app in Hw as [Hw1 Hw2]. rewrite cells_bytes_length in Hb2 by exact Hw1.
  split; [split; [exact Hw2 | exact Hb2]|].
  rewrite cells_size_app, Nat2Z.inj_add in W. destruct W as (W0 & W1 & W2).
  split; [lia|]. split; [lia|]. intros i Hi. replace (a + Z.of_nat (cells_size cs1) + i) with (a + (Z.of_nat (cells_size cs1) + i)) by lia.
  apply W2. lia.
Qed.

Lemma errmsgA_facts : forall Σ (m : mem), ART RT Σ m -> LIB_A m ->
  ro_cells bosegs m 0xc1ea8 [C8 (wz 0xc0f60)] (* mmap-port 1.4 DEV: the B 1.4 GOT holds z_errmsg at         only (af_got_lib), as the ASan 1.4 edition *)
  /\ ro_cells bosegs m 0xc0f60 LIBC_z_errmsg /\ zsh bosegs m 0xc0f60 10.
Proof using AF.
  intros Σ m HA LB. split; [exact (proj1 (af_got_lib RT AF Σ m HA))|]. split; [exact (LIB_A_z_errmsg m LB)|].
  apply (zsh_of_acc m 0xc0f60 10); [reflexivity| lia| cbn; lia|]. change (8 * Z.of_nat 10) with 80.
  apply (af_acc_static RT AF Σ m 0xc0f60 80 HA); [lia|]. intros i Hi. split; [apply client_static_intro; lia| lia].
Qed.

Lemma cps_of_evtK : forall Σ PMc (Qc : config -> Prop) ms, mat_stable PMc ->
  evt bosegs (fun ms' => cps bosegs (ASTA RT Σ PMc (eq ms')) Qc) ms -> cps bosegs (ASTA RT Σ PMc (eq ms)) Qc.
Proof using AF.
  intros Σ PMc Qc ms MST W. eapply cps_seq.
  - apply (asta_evt' RT AF Σ PMc (eq ms) (fun ms' => cps bosegs (ASTA RT Σ PMc (eq ms')) Qc) MST). intros ms0 <-. exact W.
  - intros T c HA Hk. destruct (ASTA_unpack RT Σ _ _ c HA) as (ms1 & Q1 & HA1). exact (Q1 T c HA1 Hk).
Qed.

End CTX.
End KIT.
Arguments DKE : clear implicits.
Arguments DK1 : clear implicits.
Arguments DKB : clear implicits.
Arguments DKG : clear implicits.
Arguments DKC : clear implicits.
Arguments DK90 : clear implicits.
Arguments DK98 : clear implicits.
Arguments DKF : clear implicits.
Arguments defl_retA : clear implicits.
