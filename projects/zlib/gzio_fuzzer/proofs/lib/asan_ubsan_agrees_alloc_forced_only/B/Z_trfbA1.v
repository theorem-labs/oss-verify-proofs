(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/X_close.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 324 of its 344 lines of code are new or changed and 241 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_trfbA1.v of this fuzz target, with its module paths changed. *)
                                                  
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreeModel SendModel FillWinModel FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_trbtA_iface Z_trscA1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Notation gsh a := (Z.shiftr a 3 + SHB).

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.

Definition ZA_TR_STORED_BLOCK : Z := 0xa99ec.
Definition TFB_TRAP : Z := 0xabc14.
Definition TFB_DET : Z := 0xaaa2c.
Definition TFB_LO : Z := 0xaaae8.
Definition TFB_SC : Z := 0xaaba8.
Definition TFB_MB : Z := 0xaabfc.
Definition TFB_DEC : Z := 0xab02c.
Definition TFB_STO : Z := 0xab038.
Definition TFB_NS : Z := 0xab098.
Definition TFB_STA : Z := 0xab0b4.
Definition TFB_DYN : Z := 0xab220.
Definition TFB_WIND : Z := 0xab058.
Definition TFB_EPI : Z := 0xabbd8.

Definition TFB_R1 : Z := 0xaab9c.
Definition TFB_R2 : Z := 0xaaba8.
Definition TFB_RS1 : Z := 0xaabcc.
Definition TFB_RS2 : Z := 0xaabf0.
Definition TFB_R3 : Z := 0xaabfc.
Definition TFB_RS : Z := 0xab04c.
Definition TFB_RI1 : Z := 0xab054.
Definition TFB_RI2 : Z := 0xab3e0.
Definition TFB_RI3 : Z := 0xabbd4.

Definition TFB_RC1 : Z := 0xab3d8.
Definition TFB_RC2 : Z := 0xabbcc.
Definition TFB_RT1 : Z := 0xabba0.
Definition TFB_RT2 : Z := 0xabbbc.

Definition buf_ptrA (L : dlay) (buf : option Z) : Z := match buf with Some off => dl_Aw L + off | None => 0 end.

Definition tfA_saved (r : sregs) : list cell :=
  [C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r);
   C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition tfW (L : dlay) (lo : Z) (r : sregs) : list ivl :=
  [(lo, bv_unsigned (r_sp r)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + DS_PEND)].

Definition ZA_TSB_STACK : Z := 80 + RT_STACK.

Section KIT.
Variable RT : rt_sig.

Definition tr_stored_block_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : dlay) (s : deflate_state) (buf : option Z) (len last lo : Z),
  fdfs_only PMc -> mat_stable PMc -> tp = wz TP_A ->
  a0 = wz (dl_As L) -> a1 = wz (buf_ptrA L buf) -> a2 = wz len -> a3 = wz last ->
  DST haI bsegs m L s -> denvA RT Σ m L (bv_unsigned sp) lo -> lo + ZA_TSB_STACK <= bv_unsigned sp ->
  BINV 65536 s -> ds_pending (tr_stored_block s buf len last) <= 65536 -> (len <> 0 -> buf <> None) ->
  fb_buf_ok buf len -> 0 <= len < 2^64 -> 0 <= last <= 1 ->
  FP.frm0 fc ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_TR_STORED_BLOCK m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
            [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + DS_PEND)] 0 m
            (fun _ m' => DST haI bsegs m' L (tr_stored_block s buf len last))).

Record tfb_ctxA (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) : Prop := mkTctxA {
  tc_lo : lo + ZA_TRFB_STACK <= bv_unsigned (r_sp r);
  tc_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  tc_top : bv_unsigned (r_sp r) + 16 <= USTACK_TOP;
  tc_los : 0x7fff7f800000 <= lo;
  tc_lay : dlay_okA haI L;
  tc_bel : dlay_below L lo (bv_unsigned (r_sp r));
  tc_low : rt_sp0 RT Σ0 - STACK_WIN <= lo;
  tc_sp0 : bv_unsigned (r_sp r) <= rt_ceil RT Σ0;
  tc_live : forall c, In c (dchunks L) -> In c (rt_live RT Σ0);
  tc_frame : shome (rt_live RT Σ0) (rt_frames RT Σ0) (dchunks L) (dl_S L);
  tc_frames : (length (rt_frames RT Σ0) + ZA_FRAMES <= FRAMES_MAX)%nat;
  tc_credit : ZA_TRFB_COST <= rt_credit RT Σ0;
  tc_tp : r_tp r = wz TP_A;
  tc_bok : fb_buf_ok buf len;
  tc_len : 0 <= len < 2^64;
  tc_last : 0 <= last <= 1 }.

Definition TINVA (Σ0 : rts RT) (L : dlay) (lo : Z) (r : sregs) (me : mem)
    (Σ : rts RT) (c : Z) (X : deflate_state) (j : list byte) (m : mem) : Prop :=
  DREP haI bsegs m L X
  /\ rw_cells bsegs m (bv_unsigned (r_sp r) + -128) (CB 24 j :: tfA_saved r)
  /\ denvA RT Σ m L (bv_unsigned (r_sp r) + -128) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (tfW L lo r) me m
  /\ wmono bsegs me m /\ za_same RT Σ0 Σ c.

Lemma za_same_trans : forall Σ0 Σ Σ' c cost, za_same RT Σ0 Σ c -> za_same RT Σ Σ' cost -> za_same RT Σ0 Σ' (c + cost).
Proof. intros Σ0 Σ Σ' c cost (A1 & A2 & A3 & A5 & A4) (B1 & B2 & B3 & B5 & B4). unfold za_same. rewrite B1, B2, B3, B5. repeat split; try assumption. lia. Qed.

Lemma za_same_refl0 : forall Σ0, za_same RT Σ0 Σ0 0.
Proof. intros. unfold za_same. repeat split; lia. Qed.

Definition TK_DET (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) x10 x11 x12 x13 x14 x15 x16 x17 (wz (dl_As L + 5912)) (wz (dl_As L + 2750))
                         (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz TFB_DET) fc None m' (seg_rom bsegs)).

Definition TK_BT (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (t : tree_id) (rret : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x5 x6 x7 x12 x13 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR (wz rret) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L)) (wz (dl_As L + bt_desc t)) x12 x13 x14 x15 x16 x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz ZA_BUILD_TREE) fc None m' (seg_rom bsegs)).

Definition TK_R (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (rret : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR (wz rret) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) x10 x11 x12 x13 x14 x15 x16 x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz rret) fc None m' (seg_rom bsegs)).

Definition TK_SCT (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (t : tree_id) (rret : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x5 x6 x7 x13 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR (wz rret) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L)) (wz (dl_As L + toff t)) (wz (max_code X t)) x13 x14 x15 x16 x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz ZB_SCAN_TREE) fc None m' (seg_rom bsegs)).

Definition TK_DEC (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (mb SL OL : Z) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x1 x5 x6 x7 x10 x13 x14 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) x10 (wz SL) (wz OL) x13 x14 (wz mb) x16 x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz TFB_DEC) fc None m' (seg_rom bsegs)).

Definition TK_STA (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x1 x5 x6 x11 x12 x13 x14 x15 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 (wz (ds_bi_valid X)) (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) x11 x12 x13 x14 x15
                         (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz TFB_STA) fc None m' (seg_rom bsegs)).

Definition TK_DYN (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (mb : Z) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x1 x5 x6 x11 x12 x13 x14 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 (wz (ds_bi_valid X)) (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) x11 x12 x13 x14 (wz mb)
                         (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz TFB_DYN) fc None m' (seg_rom bsegs)).

Definition TK_TSB (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x5 x6 x7 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR (wz TFB_RS) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L)) (wz (buf_ptrA L buf)) (wz len) (wz last) x14 x15 x16 x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz ZA_TR_STORED_BLOCK) fc None m' (seg_rom bsegs)).

Definition TK_RS (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR (wz TFB_RS) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) x10 x11 x12 x13 x14 x15 x16 x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz TFB_RS) fc None m' (seg_rom bsegs)).

Definition TK_IB (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (rret : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR (wz rret) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L)) x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz ZA_INIT_BLOCK) fc None m' (seg_rom bsegs)).

Definition TK_RI (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (rret : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR (wz rret) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz rret) fc None m' (seg_rom bsegs)).

Definition TK_FIN (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (pcx : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz pcx) fc None m' (seg_rom bsegs)).

Definition tfb_retA (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Rfin : deflate_state) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F (fc : fcsr0) (m' : mem),
    ms' = MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) a0 a1 a2 a3 a4 a5 a6 a7
                  (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
             F (ret_pc (r_ra r)) fc None m' (seg_rom bsegs)
    /\ rt_after RT Σ (bv_unsigned (r_sp r)) lo me m'
    /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (tfW L lo r) me m'
    /\ za_same RT Σ0 Σ c
    /\ DREP haI bsegs m' L Rfin.

Section CTX.
Variables (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem).
Let spw : word := wz (bv_unsigned (r_sp r) + -128).
Let TI := TINVA Σ0 L lo r me.

Hypothesis AF : art_facts RT.
Hypothesis CTX : tfb_ctxA Σ0 L buf len last lo r me.

Lemma tctx_geom :
  lo + 1024 + 0x10000 <= bv_unsigned (r_sp r) /\ bv_unsigned (r_sp r) + 16 <= 2^47 /\ 0x7fff7f800000 <= lo
  /\ dlay_okA haI L /\ dlay_below L lo (bv_unsigned (r_sp r)) /\ bv_unsigned spw = bv_unsigned (r_sp r) + -128.
Proof using CTX.
  destruct CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA]. unfold ZA_TRFB_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact LAY|]. split; [exact BEL|]. cbv delta [spw]. apply unsigned_lit. lia.
Qed.

Lemma tfW_client : forall Σ c, za_same RT Σ0 Σ c -> wclient (tfW L lo r) (rt_live RT Σ) (rt_frames RT Σ) lo.
Proof using CTX.
  intros Σ c (LVe & FRe & SPe & _). destruct CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV HOME FRS CR TP BOK RL RLA].
  unfold ZA_TRFB_STACK, RT_STACK in LO. pose proof BEL as B0. below_openA B0.
  unfold tfW. rewrite LVe, FRe.
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
  apply wclient_cons; [intros x Hx; home_ac|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_As L), 5968; split; [apply LV; do 4 right; left; reflexivity| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_Ab L), 65536; split; [apply LV; left; reflexivity| lia]|].
  apply wclient_nil.
Qed.

Lemma tfW_lib : forall x, in_ranges LIB_FP x -> outside (tfW L lo r) x.
Proof using CTX.
  intros x Hx. pose proof (LIB_FP_range x Hx) as R. destruct CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  destruct (la_s _ _ LAY) as (_ & _ & _ & Hs). destruct (la_b _ _ LAY) as (_ & _ & _ & Hb). destruct (la_S _ _ LAY) as (_ & _ & _ & HS).
  cbn [di_top haI] in Hs, Hb, HS.
  unfold tfW. cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. repeat split; lia.
Qed.

Lemma tfW_zsh : forall x, shad (dl_S L) <= x < shad (dl_S L) + 14 -> outside (tfW L lo r) x.
Proof using CTX.
  intros x Hx. destruct CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  pose proof (la_zs _ _ LAY) as Z1. pose proof (la_zb _ _ LAY) as Z5. pose proof (la_zS _ _ LAY) as Z6. unfold sh_apart in Z1, Z5, Z6.
  pose proof (dlayA_ranges haI L LAY) as (_ & _ & _ & _ & _ & RS).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold K_HIGH_SHADOW_hi in SR.
  unfold tfW. cbn [outside]. unfold SHB in *. repeat split; lia.
Qed.

Lemma tfW_zsh_disj : disjoint_from (tfW L lo r) (shad (dl_S L)) 14.
Proof using CTX.
  destruct CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  pose proof (la_zs _ _ LAY) as Z1. pose proof (la_zb _ _ LAY) as Z5. pose proof (la_zS _ _ LAY) as Z6. unfold sh_apart in Z1, Z5, Z6.
  pose proof (dlayA_ranges haI L LAY) as (_ & _ & _ & _ & _ & RS).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold K_HIGH_SHADOW_hi in SR.
  unfold tfW. cbn [disjoint_from]. unfold SHB in *. repeat split; lia.
Qed.

Lemma denvA_AM : forall Σ c (m : mem), denvA RT Σ m L (bv_unsigned (r_sp r) + -128) lo -> za_same RT Σ0 Σ c ->
  forall m', munch (tfW L lo r) m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof using AF CTX.
  intros Σ c m ENV ZS m' MU WM.
  apply (ART_of_munch RT AF Σ m m' _ lo (de_art _ _ _ _ _ _ ENV) (de_low _ _ _ _ _ _ ENV) MU WM). exact (tfW_client Σ c ZS).
Qed.

Lemma tinvA_AM : forall Σ c X j m, TI Σ c X j m ->
  forall m', munch (tfW L lo r) m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof using AF CTX.
  intros Σ c X j m (_ & _ & ENV & _ & _ & ZS) m' MU WM. exact (denvA_AM Σ c m ENV ZS m' MU WM).
Qed.

Lemma denvA_silent : forall Σ c (m m' : mem), denvA RT Σ m L (bv_unsigned (r_sp r) + -128) lo -> za_same RT Σ0 Σ c ->
  munch (tfW L lo r) m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  stk bsegs m' lo (bv_unsigned (r_sp r) + -128) ->
  denvA RT Σ m' L (bv_unsigned (r_sp r) + -128) lo.
Proof using AF CTX.
  intros Σ c m m' ENV ZS MU WM MI STK. pose proof (denvA_AM Σ c m ENV ZS m' MU WM) as HA.
  destruct ENV as [HA0 MI0 ST0 LOW TOP AL SP0 LV FRM ZSH0 FRS LB]. constructor; try assumption.
  - exact (zsh_munch bsegs _ m m' (dl_S L) 14 ZSH0 MU tfW_zsh_disj).
  - apply (LIB_A_of_munch m m' _ LB MU). exact tfW_lib.
Qed.

Lemma tinvA_intro : forall m' X j,
  denvA RT Σ0 me L (bv_unsigned (r_sp r)) lo ->
  munch (tfW L lo r) me m' -> wmono bsegs me m' -> mem_inv bsegs m' ->
  stk bsegs m' lo (bv_unsigned (r_sp r) + -128) ->
  DREP haI bsegs m' L X ->
  rw_cells bsegs m' (bv_unsigned (r_sp r) + -128) (CB 24 j :: tfA_saved r) ->
  TI Σ0 0 X j m'.
Proof using AF CTX.
  intros m' X j ENV MU WM MI STK DR FR. pose proof CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  unfold ZA_TRFB_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  destruct ENV as [HA0 MI0 ST0 LOW0 TOP0 AL0 SP00 LV0 FRM0 ZSH0 FRS0 LB0].
  split; [exact DR|]. split; [exact FR|]. split.
  - constructor; try assumption.
    + apply (ART_of_munch RT AF Σ0 me m' _ lo HA0 LOW MU WM). exact (tfW_client Σ0 0 (za_same_refl0 Σ0)).
    + unfold USTACK_TOP. lia.
    + replace (bv_unsigned (r_sp r) + -128) with (bv_unsigned (r_sp r) + (-8) * 16) by lia. rewrite Z_mod_plus_full. exact SP16.
    + lia.
    + exact (zsh_munch bsegs _ me m' (dl_S L) 14 ZSH0 MU tfW_zsh_disj).
    + apply (LIB_A_of_munch me m' _ LB0 MU). exact tfW_lib.
  - split; [intros a Ha Ho; exact (MU a Ho)|]. split; [exact WM| exact (za_same_refl0 Σ0)].
Qed.

Lemma tinvA_silent : forall Σ c X j m m' X' j',
  TI Σ c X j m -> munch (tfW L lo r) m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  stk bsegs m' lo (bv_unsigned (r_sp r) + -128) ->
  DREP haI bsegs m' L X' ->
  rw_cells bsegs m' (bv_unsigned (r_sp r) + -128) (CB 24 j' :: tfA_saved r) ->
  TI Σ c X' j' m'.
Proof using AF CTX.
  intros Σ c X j m m' X' j' TI0 MU WM MI STK DR FR.
  destruct TI0 as (_ & _ & ENV & PR & WM0 & ZS).
  split; [exact DR|]. split; [exact FR|]. split.
  - exact (denvA_silent Σ c m m' ENV ZS MU WM MI STK).
  - split; [| split; [exact (wmono_trans _ _ _ _ WM0 WM)| exact ZS]].
    intros a Ha Ho. rewrite (MU a Ho). exact (PR a Ha Ho).
Qed.

Lemma tinvA_call : forall Σ Σ' c cost X j m m' X' Wc,
  TI Σ c X j m ->
  rt_after RT Σ' (bv_unsigned (r_sp r) + -128) lo m m' -> za_same RT Σ Σ' cost ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -128) Wc m m' ->
  (forall x, outside (tfW L lo r) x -> outside Wc x) ->
  (forall x, bv_unsigned (r_sp r) + -128 <= x < bv_unsigned (r_sp r) -> outside Wc x) ->
  DREP haI bsegs m' L X' ->
  TI Σ' (c + cost) X' j m'.
Proof using AF CTX.
  intros Σ Σ' c cost X j m m' X' Wc TI0 RA ZS' PR' HWo HWf DR.
  destruct TI0 as (_ & FR & ENV & PR & WM0 & ZS). pose proof CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  unfold ZA_TRFB_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -128) x /\ outside Wc x) (bv_unsigned a) -> m' a = m a)
    by (intros a [H1 H2]; exact (PR' a H1 H2)).
  split; [exact DR|]. split.
  - apply (rw_cells_agree bsegs m m' _ _ FR). pose proof (rw_cells_bound bsegs m _ _ FR) as B.
    change (cells_size (CB 24 j :: tfA_saved r)) with 128%nat in B |- *.
    apply (agree_iv_of_pw _ m m' _ _ PW); [lia| lia|]. intros x Hx. split; [left; unfold USTACK_TOP; lia| apply HWf; lia].
  - split; [| split; [| split]].
    + apply (denvA_ret RT AF Σ Σ' m m' L _ lo cost Wc ENV); [destruct (la_S _ _ LAY) as (_ & H8 & _); exact H8| exact RA| exact ZS'| exact PR'| |].
      * intros x Hx. apply HWo. exact (tfW_zsh x Hx).
      * intros x Hx. apply HWo. exact (tfW_lib x Hx).
    + intros a Ha Ho. destruct ZS as (LVe & FRe & SPe & _). rewrite (PR' a); [exact (PR a Ha Ho)| | apply HWo; exact Ho].
      apply (aclient_mono (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r))); [exact Ha| rewrite LVe; auto| rewrite FRe; auto| lia].
    + destruct RA as (_ & _ & WM' & _). exact (wmono_trans _ _ _ _ WM0 WM').
    + exact (za_same_trans _ _ _ _ _ ZS ZS').
Qed.

Lemma cps_of_evtK : forall Σ PMc (Qc : config -> Prop) ms, mat_stable PMc ->
  evt bsegs (fun ms' => cps bsegs (ASTA RT Σ PMc (eq ms')) Qc) ms -> cps bsegs (ASTA RT Σ PMc (eq ms)) Qc.
Proof using AF.
  intros Σ PMc Qc ms MST W. eapply cps_seq.
  - apply (asta_evt' RT AF Σ PMc (eq ms) (fun ms' => cps bsegs (ASTA RT Σ PMc (eq ms')) Qc) MST). intros ms0 <-. exact W.
  - intros T c HA Hk. destruct (ASTA_unpack RT Σ _ _ c HA) as (ms1 & Q1 & HA1). exact (Q1 T c HA1 Hk).
Qed.

Lemma tfb_epiA : forall Σ c (Rfin : deflate_state), TK_FIN Σ0 L buf len last lo r me TFB_EPI Σ c (tfb_retA Σ0 L buf len last lo r me Σ c Rfin) Rfin.
Proof using AF CTX.
  intros Σ c Rfin. unfold TK_FIN. cbv delta [spw]. intros F0 fc0. intros until m'. intros TI0. unfold TFB_EPI.
  pose proof tctx_geom as (LO & SPH & LOS & LAY & BEL & EU).
  pose proof TI0 as (DR & FR & ENV & PR & WM & ZS).
  destruct ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZSH FRS LB].
  pose proof (proj1 (Zh_kit.rw_cells_app m' _ [CB 24 j] (tfA_saved r)) FR) as [_ FRS']. cbn [cells_size csize Nat.add] in FRS'. unfold tfA_saved in FRS'.
  replace (bv_unsigned (r_sp r) + -128 + Z.of_nat 24) with (bv_unsigned (r_sp r) + -104) in FRS' by lia.
  do 13 zstep.
  eapply stk_release in FR; [| exact STK| lia]. change (cells_size (CB 24 j :: tfA_saved r)) with 128%nat in FR.
  replace (bv_unsigned (r_sp r) + -128 + Z.of_nat 128) with (bv_unsigned (r_sp r)) in FR by lia.
  zstep. zstep.
  apply evt_done. unfold tfb_retA. do 17 eexists. exists m'.
  split; [reflexivity|]. split; [split; [exact HA| split; [exact MI| split; [exact WM| exact FR]]]|].
  split; [exact PR|]. split; [exact ZS| exact DR].
Qed.

End CTX.
End KIT.
