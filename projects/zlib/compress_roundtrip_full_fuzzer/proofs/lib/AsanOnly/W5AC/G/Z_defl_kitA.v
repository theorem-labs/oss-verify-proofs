(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            r3: errmsg_got14 is proved from RT_iface full          (af_got_lib), no open cell left; source md5                                  *)
(* unit-d            a14 deflate kit 1.4: frame 336, spills spE / spP / spF and posts DK1 / DKB / DKG from the 1.4 code (                   ,               ); DISP join        ; errmsgA_facts still the 1.3.1 GOT row (waits on RT_iface         ); source md5                                  *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_defl_kitA.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Z_defl_kitA.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 414bb60bcdf16660159f39a4f0ef8171 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Notation gsh a := (Z.shiftr a 3 + SHB).

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Definition ZA_DEFL_EPI : Z := (symaddr (Symbols.Asan.s_deflate + 0x29d0)%Z).
Definition ZA_DEFL_LF : Z := (symaddr (Symbols.Asan.s_deflate + 0x29c4)%Z).
Definition ZA_DEFL_OK : Z := (symaddr (Symbols.Asan.s_deflate + 0x29b0)%Z).
Definition ZA_DEFL_SE : Z := (symaddr (Symbols.Asan.s_deflate + 0x2a0c)%Z).
Definition ZA_DEFL_P1 : Z := (symaddr (Symbols.Asan.s_deflate + 0x234)%Z).
(* unit-d 1.4: the dispatch JOIN is         (a NEW `ld a0,176(sp)`); both paths in (        and        ) jump there. *)
Definition ZA_DEFL_DISP : Z := (symaddr (Symbols.Asan.s_deflate + 0x450)%Z).
Definition ZA_DEFL_CHAIN : Z := (symaddr (Symbols.Asan.s_deflate + 0x8a0)%Z).
Definition ZA_DEFL_B90 : Z := (symaddr (Symbols.Asan.s_deflate + 0x2108)%Z).
Definition ZA_DEFL_B98 : Z := (symaddr (Symbols.Asan.s_deflate + 0x2120)%Z).
Definition ZA_DEFL_FIN : Z := (symaddr (Symbols.Asan.s_deflate + 0x27a8)%Z).
Definition ZA_GOT_ERRMSG : Z := (symaddr (Symbols.Asan.Sec.s_got + 0xcd8)%Z).
Definition ZA_ERRMSG : Z := (symaddr Symbols.Asan.s_z_errmsg).
Definition ZA_CFG6_FUNC : Z := 0xbe308.

Definition deflA_saved (r : sregs) : list cell :=
  [C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r);
   C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

(* unit-d 1.4 (frame 336: 232 spill bytes below the 13 saves at 232..328).  At P1 only 216 is written (       ). *)
Definition spE (L : dlay) (j0 j96 j104 j112 j120 j128 j136 j144 j152 j160 j168 j176 j184 j192 j200 j208 j224 : list byte) : list cell :=
  [CB 96 j0; CB 8 j96; CB 8 j104; CB 8 j112; CB 8 j120; CB 8 j128; CB 8 j136; CB 8 j144; CB 8 j152; CB 8 j160; CB 8 j168; CB 8 j176; CB 8 j184;
   CB 8 j192; CB 8 j200; CB 8 j208; C8 (wz (gsh (dl_S L + 32))); CB 8 j224].

(* unit-d 1.4: at DISP (       ), stores        ..        (96, 104, 176, 184, 112, 224, 160, 168) on both paths. *)
Definition spP (L : dlay) (flush : Z) (j0 j120 j128 j136 j144 j152 j192 j200 j208 : list byte) : list cell :=
  [CB 96 j0; C8 (wz (gsh (dl_S L + 8))); C8 (wz (dl_S L + 8)); C8 (wz (gsh (dl_As L + 76))); CB 8 j120; CB 8 j128; CB 8 j136; CB 8 j144; CB 8 j152;
   C8 (wz flush); C8 (wz (gsh (dl_S L + 24))); C8 (wz (gsh (dl_As L + 8))); C8 (wz (dl_As L + 8));
   CB 8 j192; CB 8 j200; CB 8 j208; C8 (wz (gsh (dl_S L + 32))); C8 (wz (dl_S L))].

(* unit-d 1.4: after DISP the code spills 200 / 192 / 120 / 208 / 144 (       ..       ); As+76 stays in s5. *)
Definition spF (L : dlay) (flush : Z) (j0 j128 j136 j152 : list byte) : list cell :=
  [CB 96 j0; C8 (wz (gsh (dl_S L + 8))); C8 (wz (dl_S L + 8)); C8 (wz (gsh (dl_As L + 76))); C8 (wz (dl_As L)); CB 8 j128; CB 8 j136;
   C8 (wz (dl_S L + 24)); CB 8 j152; C8 (wz flush); C8 (wz (gsh (dl_S L + 24))); C8 (wz (gsh (dl_As L + 8))); C8 (wz (dl_As L + 8));
   C8 (wz (gsh (dl_As L + 40))); C8 (wz (dl_As L + 40)); C8 (wz (dl_S L + 32)); C8 (wz (gsh (dl_S L + 32))); C8 (wz (dl_S L))].

Definition deflA_W (L : dlay) (wsG hsG lbG : Z) (rest0 : list byte) (lo : Z) (r : sregs) : list ivl := slow_W L wsG hsG lbG rest0 lo (bv_unsigned (r_sp r)).

Section KIT.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

Record defl_ctxA (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop := mkDctxA {
  dc_lo : lo + ZA_DEFL_STACK <= bv_unsigned (r_sp r);
  dc_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  dc_top : bv_unsigned (r_sp r) + 16 <= USTACK_TOP;
  dc_los : 0x7fff7f800000 <= lo;
  dc_lay : dlay_okAG haG L wsG hsG lbG;
  dc_bel : dlay_belowAG L wsG hsG lbG lo (bv_unsigned (r_sp r));
  dc_io : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo (bv_unsigned (r_sp r));
  dc_din : din asegs me L inp;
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
  DREPAGs haG asegs m L X wsG hsG lbG /\ dout asegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <=
    length rest0)%nat
  /\ rw_cells asegs m (bv_unsigned (r_sp r) + -336) (spc ++ deflA_saved r)
  /\ denvAG RT Σ m L wsG hsG lbG (bv_unsigned (r_sp r) + -336) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L wsG hsG lbG rest0 lo r) me m
  /\ wmono asegs me m /\ za_same RT Σ0 Σ c.

Lemma za_same_trans : forall Σ0 Σ Σ' c cost, za_same RT Σ0 Σ c -> za_same RT Σ Σ' cost -> za_same RT Σ0 Σ' (c + cost).
Proof. intros Σ0 Σ Σ' c cost (A1 & A2 & A3 & A5 & A4 & A6) (B1 & B2 & B3 & B5 & B4 & B6). unfold za_same. rewrite B1, B2, B3, B5. repeat split; try assumption; first [intros mo H; exact (B6 mo (A6 mo H)) | lia]. Qed.

Section CTX.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : fcsr0) (me : mem).
Let fbw : word := wz (bv_unsigned (r_sp r) + -336).
Let DI := DINVA Σ0 L wsG hsG lbG rest0 lo r me.

Definition DKE (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (w : word) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word)
         (spc : list cell) (m' : mem),
    DI Σ c X spc m' -> cells_size spc = 232%nat ->
    evt asegs Q (MS (mkR y1 fbw (r_gp r) (r_tp r) y5 y6 y7 y8 y9 w y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZA_DEFL_EPI) fc None m' (seg_rom asegs)).

Definition DK1 (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y7 y8 y10 y13 y15 y19 y20 y21 y22 y23 y25 y28 y29 y30 y31 : word)
         (j0 j96 j104 j112 j120 j128 j136 j144 j152 j160 j168 j176 j184 j192 j200 j208 j224 : list byte) (m' : mem),
    DI Σ c X (spE L j0 j96 j104 j112 j120 j128 j136 j144 j152 j160 j168 j176 j184 j192 j200 j208 j224) m' ->
    evt asegs Q (MS (mkR y1 fbw (r_gp r) (r_tp r) (wz (dl_S L + 8)) (wz (gsh (dl_S L + 8))) y7 y8 (wz (gsh (dl_S L + 24))) y10 (wz flush) (wz (dl_S L)) y13
                         (wz (cs_avail_in (ds_strm X))) y15 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) (wz SHB) y19 y20 y21
                         y22 y23 (wz (dl_S L + 24)) y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_DEFL_P1) fc None m' (seg_rom asegs)).

Definition DKB (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y8 y9 y10 y12 y14 y15 y16 y17 y19 y20 y23 y28 y29 y30 y31 : word)
         (j0 j120 j128 j136 j144 j152 j192 j200 j208 : list byte) (m' : mem),
    DI Σ c X (spP L flush j0 j120 j128 j136 j144 j152 j192 j200 j208) m' ->
    evt asegs Q (MS (mkR y1 fbw (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 (wz flush) y12 (wz (dl_S L)) y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76))
                         (wz (gsh (dl_As L + 40))) y23 (wz (dl_S L + 24)) (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_DEFL_DISP) fc None m' (seg_rom asegs)).

Definition DKG (pc : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (x10 : word) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y8 y9 y12 y14 y15 y16 y17 y19 y20 y22 y23 y24 y25 y28 y29 y30 y31 : word)
         (j0 j128 j136 j152 : list byte) (m' : mem),
    DI Σ c X (spF L flush j0 j128 j136 j152) m' ->
    evt asegs Q (MS (mkR y1 fbw (r_gp r) (r_tp r) y5 y6 y7 y8 y9 x10 (wz flush) y12 (wz (dl_S L)) y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76))
                         y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom asegs)).
Definition DKC Σ c Q X := DKG ZA_DEFL_CHAIN Σ c Q (wz (ds_status X)) X.
Definition DK90 Σ c Q X := forall x10, DKG ZA_DEFL_B90 Σ c Q x10 X.
Definition DK98 Σ c Q X := forall x10, DKG ZA_DEFL_B98 Σ c Q x10 X.
Definition DKF Σ c Q X := forall x10, DKG ZA_DEFL_FIN Σ c Q x10 X.

Definition defl_retA (Σ : rts RT) (c : Z) (dF : deflate_state) (w : word) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F (fc : fcsr0) (m' : mem),
    ms' = MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) w a1 a2 a3 a4 a5 a6 a7
                  (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
             F (ret_pc (r_ra r)) fc None m' (seg_rom asegs)
    /\ rt_after RT Σ (bv_unsigned (r_sp r)) lo me m'
    /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L wsG hsG lbG rest0 lo r) me m'
    /\ za_same RT Σ0 Σ c
    /\ DREPAGs haG asegs m' L dF wsG hsG lbG /\ din asegs m' L inp /\ dout asegs m' L rest0 (ds_strm dF).

Hypothesis AF : art_facts RT.
Hypothesis CTX : defl_ctxA Σ0 L wsG hsG lbG flush inp rest0 lo r me.

Lemma rw_cells_app_r' : forall (m : mem) a cs1 cs2, rw_cells asegs m a (cs1 ++ cs2) -> rw_cells asegs m (a + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m a cs1 cs2 [[Hw Hb] W]. rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb as [_ Hb2].
  apply cells_wf_app in Hw as [Hw1 Hw2]. rewrite cells_bytes_length in Hb2 by exact Hw1.
  split; [split; [exact Hw2 | exact Hb2]|].
  rewrite cells_size_app, Nat2Z.inj_add in W. destruct W as (W0 & W1 & W2).
  split; [lia|]. split; [lia|]. intros i Hi. replace (a + Z.of_nat (cells_size cs1) + i) with (a + (Z.of_nat (cells_size cs1) + i)) by lia.
  apply W2. lia.
Qed.

(* unit-d             the 1.4 GOT holds z_errmsg's address at         only (                   ); RT_iface's full
   edition          states it as the first half of af_got_lib. *)
Lemma errmsg_got14 : forall Σ (m : mem), ART RT Σ m -> ro_cells asegs m (symaddr (Symbols.Asan.Sec.s_got + 0xcd8)%Z) [C8 (wz (symaddr Symbols.Asan.s_z_errmsg))].
Proof using AF. intros Σ m HA. exact (proj1 (af_got_lib RT AF Σ m HA)). Qed.

Lemma errmsgA_facts : forall Σ (m : mem), ART RT Σ m -> LIB_A m ->
  ro_cells asegs m (symaddr (Symbols.Asan.Sec.s_got + 0xcd8)%Z) [C8 (wz (symaddr Symbols.Asan.s_z_errmsg))]
  /\ ro_cells asegs m (symaddr Symbols.Asan.s_z_errmsg) LIBC_z_errmsg /\ zsh asegs m (symaddr Symbols.Asan.s_z_errmsg) 10.
Proof using AF.
  intros Σ m HA LB. split; [exact (errmsg_got14 Σ m HA)|]. split; [exact (LIB_A_z_errmsg m LB)|].
  apply (zsh_of_acc m (symaddr Symbols.Asan.s_z_errmsg) 10); [reflexivity| lia| cbn; lia|]. change (8 * Z.of_nat 10) with 80.
  apply (af_acc_static RT AF Σ m (symaddr Symbols.Asan.s_z_errmsg) 80 HA); [lia|]. intros i Hi. split; [apply client_static_intro; lia| lia].
Qed.

Lemma cps_of_evtK : forall Σ PMc (Qc : config -> Prop) ms, mat_stable PMc ->
  evt asegs (fun ms' => cps asegs (ASTA RT Σ PMc (eq ms')) Qc) ms -> cps asegs (ASTA RT Σ PMc (eq ms)) Qc.
Proof using AF.
  intros Σ PMc Qc ms MST W. eapply cps_seq.
  - apply (asta_evt' RT AF Σ PMc (eq ms) (fun ms' => cps asegs (ASTA RT Σ PMc (eq ms')) Qc) MST). intros ms0 <-. exact W.
  - intros T c HA Hk. destruct (ASTA_unpack RT Σ _ _ c HA) as (ms1 & Q1 & HA1). exact (Q1 T c HA1 Hk).
Qed.

End CTX.
End KIT.
Arguments mkDctxA {ALLOC}.
Arguments DKE : clear implicits. Arguments DKE {ALLOC}.
Arguments DK1 : clear implicits. Arguments DK1 {ALLOC}.
Arguments DKB : clear implicits. Arguments DKB {ALLOC}.
Arguments DKG : clear implicits. Arguments DKG {ALLOC}.
Arguments DKC : clear implicits. Arguments DKC {ALLOC}.
Arguments DK90 : clear implicits. Arguments DK90 {ALLOC}.
Arguments DK98 : clear implicits. Arguments DK98 {ALLOC}.
Arguments DKF : clear implicits. Arguments DKF {ALLOC}.
Arguments defl_retA : clear implicits. Arguments defl_retA {ALLOC}.
