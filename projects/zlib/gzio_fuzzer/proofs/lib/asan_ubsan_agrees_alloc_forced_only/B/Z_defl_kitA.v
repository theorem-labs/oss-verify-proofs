(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/B/RT_stackmalloc.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 148 of its 165 lines of code are new or changed and 649 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_ubsan_halts_any_exit/B/Z_defl_kitA.v of this fuzz target, with its module paths changed; 1 of its 165 lines of code is new or changed and 1 line of the source is left out. *)
                                                  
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Notation gsh a := (Z.shiftr a 3 + SHB).

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Definition ZA_DEFL_EPI : Z := 0xa0cac.
Definition ZA_DEFL_LF : Z := 0xa0c9c.
Definition ZA_DEFL_OK : Z := 0xa0c88.
Definition ZA_DEFL_SE : Z := 0xa0ce8.
Definition ZA_DEFL_P1 : Z := 0x9e310.
Definition ZA_DEFL_DISP : Z := 0x9e428.
Definition ZA_DEFL_CHAIN : Z := 0x9e7c8.
Definition ZA_DEFL_B90 : Z := 0xa0574.
Definition ZA_DEFL_B98 : Z := 0xa058c.
Definition ZA_DEFL_FIN : Z := 0xa08b8.
Definition ZA_DEFL_TRAP : Z := 0xa0d58.
Definition ZA_GOT_ERRMSG : Z := 0xc96e8.
Definition ZA_ERRMSG : Z := 0xc86e0.
Definition ZA_CFG_TABLE : Z := 0xc8760.
Definition ZA_CFG6_FUNC : Z := 0xc87c8.
Definition ZA_PUTSHORT : Z := 0xa1e9c.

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

Definition deflA_W (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) : list ivl := slow_W L rest0 lo (bv_unsigned (r_sp r)).

Section KIT.
Variable RT : rt_sig.

Record defl_ctxA (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop := mkDctxA {
  dc_lo : lo + ZA_DEFL_STACK <= bv_unsigned (r_sp r);
  dc_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  dc_top : bv_unsigned (r_sp r) + 16 <= USTACK_TOP;
  dc_los : 0x7fff7f800000 <= lo;
  dc_lay : dlay_okA haI L;
  dc_bel : dlay_below L lo (bv_unsigned (r_sp r));
  dc_io : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo (bv_unsigned (r_sp r));
  dc_din : din bsegs me L inp;
  dc_low : rt_sp0 RT Σ0 - STACK_WIN <= lo;
  dc_sp0 : bv_unsigned (r_sp r) <= rt_ceil RT Σ0;
  dc_live : forall c, In c (dchunks L) -> In c (rt_live RT Σ0);
  dc_frame : shome (rt_live RT Σ0) (rt_frames RT Σ0) (dchunks L) (dl_S L);
  dc_frames : (length (rt_frames RT Σ0) + ZA_FRAMES <= FRAMES_MAX)%nat;
  dc_inch : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 (bv_unsigned (r_sp r)) (dl_NI L) (zlength inp);
  dc_outch : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0));
  dc_fl : flush = Z_NO_FLUSH \/ flush = Z_FINISH;
  dc_credit : ZA_DEFL_COST <= rt_credit RT Σ0;
  dc_tp : r_tp r = wz TP_A }.

Definition DINVA (Σ0 : rts RT) (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem)
    (Σ : rts RT) (c : Z) (X : deflate_state) (spc : list cell) (m : mem) : Prop :=
  DREP haI bsegs m L X /\ dout bsegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ rw_cells bsegs m (bv_unsigned (r_sp r) + -256) (spc ++ deflA_saved r)
  /\ denvA RT Σ m L (bv_unsigned (r_sp r) + -256) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L rest0 lo r) me m
  /\ wmono bsegs me m /\ za_same RT Σ0 Σ c.

Lemma za_same_trans : forall Σ0 Σ Σ' c cost, za_same RT Σ0 Σ c -> za_same RT Σ Σ' cost -> za_same RT Σ0 Σ' (c + cost).
Proof. intros Σ0 Σ Σ' c cost (A1 & A2 & A3 & A5 & A4) (B1 & B2 & B3 & B5 & B4). unfold za_same. rewrite B1, B2, B3, B5. repeat split; try assumption. lia. Qed.

Section CTX.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : fcsr0) (me : mem).
Let fbw : word := wz (bv_unsigned (r_sp r) + -256).
Let DI := DINVA Σ0 L rest0 lo r me.

Definition DKE (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (w : word) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word)
         (spc : list cell) (m' : mem),
    DI Σ c X spc m' -> cells_size spc = 152%nat ->
    evt bsegs Q (MS (mkR y1 fbw (r_gp r) (r_tp r) y5 y6 y7 y8 y9 w y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZA_DEFL_EPI) fc None m' (seg_rom bsegs)).

Definition DK1 (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y8 y9 y10 y14 y15 y16 y17 y18 y20 y22 y25 y26 y27 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m' : mem),
    DI Σ c X (spE L flush j0 j128) m' ->
    evt bsegs Q (MS (mkR y1 fbw (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 (wz flush) (wz (dl_S L)) (wz (cs_avail_in (ds_strm X))) y14 y15 y16 y17 y18
                         (wz (dl_As L)) y20 (wz SHB) y22 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZA_DEFL_P1) fc None m' (seg_rom bsegs)).

Definition DKB (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y9 y10 y13 y14 y15 y16 y17 y18 y25 y26 y27 y28 y29 y30 y31 : word)
         (j0 j88 j128 : list byte) (m' : mem),
    DI Σ c X (spP L flush j0 j88 j128) m' ->
    evt bsegs Q (MS (mkR y1 fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 y10 (wz flush) (wz (dl_S L)) y13 y14 y15 y16 y17 y18
                         (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZA_DEFL_DISP) fc None m' (seg_rom bsegs)).

Definition DKG (pc : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (x10 x20 x22 : word) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y9 y13 y14 y15 y16 y17 y18 y25 y26 y27 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m' : mem),
    DI Σ c X (spF L flush j0 j128) m' ->
    evt bsegs Q (MS (mkR y1 fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 x10 (wz flush) (wz (dl_S L)) y13 y14 y15 y16 y17 y18
                         (wz (dl_As L)) x20 (wz SHB) x22 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom bsegs)).
Definition DKC Σ c Q X := forall x20 x22, DKG ZA_DEFL_CHAIN Σ c Q (wz (ds_status X)) x20 x22 X.
Definition DK90 Σ c Q X := forall x10, DKG ZA_DEFL_B90 Σ c Q x10 (wz (dl_S L + 32)) (wz (gsh (dl_S L + 32))) X.
Definition DK98 Σ c Q X := forall x10, DKG ZA_DEFL_B98 Σ c Q x10 (wz (dl_S L + 32)) (wz (gsh (dl_S L + 32))) X.
Definition DKF Σ c Q X := forall x10, DKG ZA_DEFL_FIN Σ c Q x10 (wz (dl_S L + 32)) (wz (gsh (dl_S L + 32))) X.

Definition defl_retA (Σ : rts RT) (c : Z) (dF : deflate_state) (w : word) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F (fc : fcsr0) (m' : mem),
    ms' = MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) w a1 a2 a3 a4 a5 a6 a7
                  (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
             F (ret_pc (r_ra r)) fc None m' (seg_rom bsegs)
    /\ rt_after RT Σ (bv_unsigned (r_sp r)) lo me m'
    /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L rest0 lo r) me m'
    /\ za_same RT Σ0 Σ c
    /\ DREP haI bsegs m' L dF /\ din bsegs m' L inp /\ dout bsegs m' L rest0 (ds_strm dF).

Hypothesis AF : art_facts RT.
Hypothesis CTX : defl_ctxA Σ0 L flush inp rest0 lo r me.

Lemma rw_cells_app_r' : forall (m : mem) a cs1 cs2, rw_cells bsegs m a (cs1 ++ cs2) -> rw_cells bsegs m (a + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m a cs1 cs2 [[Hw Hb] W]. rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb as [_ Hb2].
  apply cells_wf_app in Hw as [Hw1 Hw2]. rewrite cells_bytes_length in Hb2 by exact Hw1.
  split; [split; [exact Hw2 | exact Hb2]|].
  rewrite cells_size_app, Nat2Z.inj_add in W. destruct W as (W0 & W1 & W2).
  split; [lia|]. split; [lia|]. intros i Hi. replace (a + Z.of_nat (cells_size cs1) + i) with (a + (Z.of_nat (cells_size cs1) + i)) by lia.
  apply W2. lia.
Qed.

Lemma errmsgA_facts : forall Σ (m : mem), ART RT Σ m -> LIB_A m ->
  ro_cells bsegs m 0xc96e8 [C8 (wz 0xc86e0)]
  /\ ro_cells bsegs m 0xc86e0 LIBC_z_errmsg /\ zsh bsegs m 0xc86e0 10.
Proof using AF.
  intros Σ m HA LB. split; [exact (proj1 (af_got_lib RT AF Σ m HA))|]. split; [exact (LIB_A_z_errmsg m LB)|].
  apply (zsh_of_acc m 0xc86e0 10); [reflexivity| lia| cbn; lia|]. change (8 * Z.of_nat 10) with 80.
  apply (af_acc_static RT AF Σ m 0xc86e0 80 HA); [lia|]. intros i Hi. split; [apply client_static_intro; lia| lia].
Qed.

Lemma cps_of_evtK : forall Σ PMc (Qc : config -> Prop) ms, mat_stable PMc ->
  evt bsegs (fun ms' => cps bsegs (ASTA RT Σ PMc (eq ms')) Qc) ms -> cps bsegs (ASTA RT Σ PMc (eq ms)) Qc.
Proof using AF.
  intros Σ PMc Qc ms MST W. eapply cps_seq.
  - apply (asta_evt' RT AF Σ PMc (eq ms) (fun ms' => cps bsegs (ASTA RT Σ PMc (eq ms')) Qc) MST). intros ms0 <-. exact W.
  - intros T c HA Hk. destruct (ASTA_unpack RT Σ _ _ c HA) as (ms1 & Q1 & HA1). exact (Q1 T c HA1 Hk).
Qed.

End CTX.
End KIT.
