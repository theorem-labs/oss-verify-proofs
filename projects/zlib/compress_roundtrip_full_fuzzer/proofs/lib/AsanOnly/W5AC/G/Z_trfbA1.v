(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            a14 _tr_flush_block 1.4: TK_* register files permuted (state s0 -> s1, last s1 -> s2, As+5912 s2 -> s0), over        's re-addressed draft; source md5                                  *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trfbA1.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Z_trfbA1.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 2b5283d9bf2cbcad63b101e8d64184f1 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel
  ubsan_halts.Z.FlushBlockModel.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA_iface.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Notation gsh a := (Z.shiftr a 3 + SHB).

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.

Definition ZA_TR_STORED_BLOCK : Z := (symaddr Symbols.Asan.s__tr_stored_block).
Definition TFB_DET : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0x84)%Z).
Definition TFB_LO : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0x440)%Z).
Definition TFB_SC : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0x3c4)%Z).
Definition TFB_MB : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0x84c)%Z).
Definition TFB_DEC : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0xc00)%Z).
Definition TFB_STO : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0xc10)%Z).
Definition TFB_NS : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0xc34)%Z).
Definition TFB_STA : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0xc4c)%Z).
Definition TFB_DYN : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0xd24)%Z).
Definition TFB_WIND : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0x13ac)%Z).
Definition TFB_EPI : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0x1510)%Z).

Definition TFB_R1 : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0x3b8)%Z).
Definition TFB_R2 : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0x3c4)%Z).
Definition TFB_R3 : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0x84c)%Z).
Definition TFB_RS : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0xc24)%Z).
Definition TFB_RI1 : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0xc2c)%Z).
Definition TFB_RI2 : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0xe54)%Z).
Definition TFB_RI3 : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0x13a8)%Z).

Definition TFB_RC1 : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0xe4c)%Z).
Definition TFB_RC2 : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0x13a0)%Z).
Definition TFB_RT1 : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0x137c)%Z).
Definition TFB_RT2 : Z := (symaddr (Symbols.Asan.s__tr_flush_block + 0x1390)%Z).

Definition buf_ptrA (L : dlay) (buf : option Z) : Z := match buf with Some off => dl_Aw L + off | None => 0 end.

Definition tfA_saved (r : sregs) : list cell :=
  [C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r);
   C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition tfW (L : dlay) (wsG hsG lbG : Z) (lo : Z) (r : sregs) : list ivl :=
  [(lo, bv_unsigned (r_sp r)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + (4 * lbG))].

Section KIT.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

Record tfb_ctxA (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) : Prop := mkTctxA {
  tc_lo : lo + ZA_TRFB_STACK <= bv_unsigned (r_sp r);
  tc_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  tc_top : bv_unsigned (r_sp r) + 16 <= USTACK_TOP;
  tc_los : 0x7fff7f800000 <= lo;
  tc_lay : dlay_okAG haG L wsG hsG lbG;
  tc_bel : dlay_belowAG L wsG hsG lbG lo (bv_unsigned (r_sp r));
  tc_low : rt_sp0 RT Σ0 - STACK_WIN <= lo;
  tc_sp0 : bv_unsigned (r_sp r) <= rt_ceil RT Σ0;
  tc_live : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ0);
  tc_frame : shome (rt_live RT Σ0) (rt_frames RT Σ0) (dchunksAG L wsG hsG lbG) (dl_S L);
  tc_frames : (length (rt_frames RT Σ0) + ZA_FRAMES <= FRAMES_MAX)%nat;
  tc_credit : ZA_TRFB_COST <= rt_credit RT Σ0;
  tc_tp : r_tp r = wz TP_A;
  tc_bok : fb_buf_okG wsG buf len;
  tc_len : 0 <= len < 2^64;
  tc_last : 0 <= last <= 1 }.

Definition TINVA (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (lo : Z) (r : sregs) (me : mem)
    (Σ : rts RT) (c : Z) (X : deflate_state) (j : list byte) (m : mem) : Prop :=
  DREPAGs haG asegs m L X wsG hsG lbG
  /\ rw_cells asegs m (bv_unsigned (r_sp r) + -112) (CB 8 j :: tfA_saved r)
  /\ denvAG RT Σ m L wsG hsG lbG (bv_unsigned (r_sp r) + -112) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (tfW L wsG hsG lbG lo r) me m
  /\ wmono asegs me m /\ za_same RT Σ0 Σ c.

Lemma za_same_trans : forall Σ0 Σ Σ' c cost, za_same RT Σ0 Σ c -> za_same RT Σ Σ' cost -> za_same RT Σ0 Σ' (c + cost).
Proof. intros Σ0 Σ Σ' c cost (A1 & A2 & A3 & A5 & A4 & A6) (B1 & B2 & B3 & B5 & B4 & B6). unfold za_same. rewrite B1, B2, B3, B5. repeat split; try assumption; first [intros mo H; exact (B6 mo (A6 mo H)) | lia]. Qed.

Lemma za_same_refl0 : forall Σ0, za_same RT Σ0 Σ0 0.
Proof. intros. unfold za_same. repeat split; first [exact (fun _ h => h) | lia]. Qed.

Definition TK_DET (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt asegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -112)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 x12 x13 x14 x15 x16 x17 (wz last) (wz (dl_As L + 2506))
                         (wz len) (wz (buf_ptrA L buf)) x22 (wz SHB) (wz (dl_As L + 2047)) x25 x26 x27 x28 x29 x30 x31)
                    F (wz TFB_DET) fc None m' (seg_rom asegs)).

Definition TK_BT (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (t : tree_id) (rret : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x5 x6 x7 x12 x13 x14 x15 x16 x17 x22 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt asegs Q (MS (mkR (wz rret) (wz (bv_unsigned (r_sp r) + -112)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) (wz (dl_As L)) (wz (dl_As L + bt_desc t)) x12 x13 x14 x15 x16 x17
                         (wz last) (wz (dl_As L + 2506)) (wz len) (wz (buf_ptrA L buf)) x22 (wz SHB) (wz (dl_As L + 2047)) x25 x26 x27 x28 x29 x30 x31)
                    F (wz ZA_BUILD_TREE) fc None m' (seg_rom asegs)).

Definition TK_R (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (rret : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt asegs Q (MS (mkR (wz rret) (wz (bv_unsigned (r_sp r) + -112)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 x12 x13 x14 x15 x16 x17
                         (wz last) (wz (dl_As L + 2506)) (wz len) (wz (buf_ptrA L buf)) x22 (wz SHB) (wz (dl_As L + 2047)) x25 x26 x27 x28 x29 x30 x31)
                    F (wz rret) fc None m' (seg_rom asegs)).

Definition TK_DEC (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (mb SL OL : Z) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x1 x5 x6 x7 x10 x13 x14 x16 x17 x22 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt asegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -112)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 (wz SL) (wz OL) x13 x14 (wz mb) x16 x17
                         (wz last) (wz (dl_As L + 2506)) (wz len) (wz (buf_ptrA L buf)) x22 (wz SHB) (wz (dl_As L + 2047)) x25 x26 x27 x28 x29 x30 x31)
                    F (wz TFB_DEC) fc None m' (seg_rom asegs)).

Definition TK_STA (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x1 x5 x6 x7 x10 x11 x12 x14 x15 x17 x19 x20 x21 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt asegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -112)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 x12 (wz (ds_bi_valid X)) x14 x15
                         (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x17
                         (wz last) x19 x20 x21 (wz (dl_As L + 5940)) (wz SHB) (wz (dl_As L + 2047)) x25 x26 x27 x28 x29 x30 x31)
                    F (wz TFB_STA) fc None m' (seg_rom asegs)).

Definition TK_DYN (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (mb : Z) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x1 x5 x6 x7 x10 x11 x12 x14 x17 x20 x21 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt asegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -112)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 x12 (wz (ds_bi_valid X)) x14 (wz mb)
                         (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x17
                         (wz last) (wz (dl_As L + 2506)) x20 x21 (wz (dl_As L + 5940)) (wz SHB) (wz (dl_As L + 2047)) x25 x26 x27 x28 x29 x30 x31)
                    F (wz TFB_DYN) fc None m' (seg_rom asegs)).

Definition TK_TSB (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x5 x6 x7 x14 x15 x16 x17 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt asegs Q (MS (mkR (wz TFB_RS) (wz (bv_unsigned (r_sp r) + -112)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) (wz (dl_As L)) (wz (buf_ptrA L buf)) (wz len) (wz last) x14 x15 x16 x17
                         (wz last) (wz (dl_As L + 2506)) (wz len) (wz (buf_ptrA L buf)) (wz (dl_As L + 5940)) (wz SHB) (wz (dl_As L + 2047)) x25 x26 x27 x28 x29 x30 x31)
                    F (wz ZA_TR_STORED_BLOCK) fc None m' (seg_rom asegs)).

Definition TK_RS (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt asegs Q (MS (mkR (wz TFB_RS) (wz (bv_unsigned (r_sp r) + -112)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 x12 x13 x14 x15 x16 x17
                         (wz last) (wz (dl_As L + 2506)) (wz len) (wz (buf_ptrA L buf)) (wz (dl_As L + 5940)) (wz SHB) (wz (dl_As L + 2047)) x25 x26 x27 x28 x29 x30 x31)
                    F (wz TFB_RS) fc None m' (seg_rom asegs)).

Definition TK_IB (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (rret : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt asegs Q (MS (mkR (wz rret) (wz (bv_unsigned (r_sp r) + -112)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) (wz (dl_As L)) x11 x12 x13 x14 x15 x16 x17
                         (wz last) x19 x20 x21 (wz (dl_As L + 5940)) (wz SHB) (wz (dl_As L + 2047)) x25 x26 x27 x28 x29 x30 x31)
                    F (wz ZA_INIT_BLOCK) fc None m' (seg_rom asegs)).

Definition TK_RI (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (rret : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt asegs Q (MS (mkR (wz rret) (wz (bv_unsigned (r_sp r) + -112)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 x12 x13 x14 x15 x16 x17
                         (wz last) x19 x20 x21 (wz (dl_As L + 5940)) (wz SHB) (wz (dl_As L + 2047)) x25 x26 x27 x28 x29 x30 x31)
                    F (wz rret) fc None m' (seg_rom asegs)).

Definition TK_FIN (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (pcx : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt asegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -112)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz pcx) fc None m' (seg_rom asegs)).

Definition tfb_retA (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Rfin : deflate_state) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F (fc : fcsr0) (m' : mem),
    ms' = MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) a0 a1 a2 a3 a4 a5 a6 a7
                  (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
             F (ret_pc (r_ra r)) fc None m' (seg_rom asegs)
    /\ rt_after RT Σ (bv_unsigned (r_sp r)) lo me m'
    /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (tfW L wsG hsG lbG lo r) me m'
    /\ za_same RT Σ0 Σ c
    /\ DREPAGs haG asegs m' L Rfin wsG hsG lbG.

Section CTX.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (buf : option Z) (len last lo : Z) (r : sregs) (me : mem).
Let spw : word := wz (bv_unsigned (r_sp r) + -112).
Let TI := TINVA Σ0 L wsG hsG lbG lo r me.

Hypothesis AF : art_facts RT.
Hypothesis CTX : tfb_ctxA Σ0 L wsG hsG lbG buf len last lo r me.

Lemma tctx_geom :
  lo + 1024 + 0x10000 <= bv_unsigned (r_sp r) /\ bv_unsigned (r_sp r) + 16 <= 2^47 /\ 0x7fff7f800000 <= lo
  /\ dlay_okAG haG L wsG hsG lbG /\ dlay_belowAG L wsG hsG lbG lo (bv_unsigned (r_sp r)) /\ bv_unsigned spw =
    bv_unsigned (r_sp r) + -112.
Proof using CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  destruct CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA]. unfold ZA_TRFB_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact LAY|]. split; [exact BEL|]. cbv delta [spw]. apply unsigned_lit. lia.
Qed.

Lemma tfW_client : forall Σ c, za_same RT Σ0 Σ c -> wclient (tfW L wsG hsG lbG lo r) (rt_live RT Σ) (rt_frames RT Σ) lo.
Proof using CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c (LVe & FRe & SPe & _). destruct CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV HOME FRS CR TP BOK RL RLA].
  unfold ZA_TRFB_STACK, RT_STACK in LO. pose proof BEL as B0. below_openAG B0.
  unfold tfW. rewrite LVe, FRe.
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
  apply wclient_cons; [intros x Hx; home_ac|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_As L), 5968; split; [apply LV; do 4 right; left; reflexivity| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_Ab L), (4 * lbG); split; [apply LV; left; reflexivity| lia]|].
  apply wclient_nil.
Qed.

Lemma tfW_lib : forall x, in_ranges LIB_FP x -> outside (tfW L wsG hsG lbG lo r) x.
Proof using ALLOC CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros x Hx. pose proof (LIB_FP_range x Hx) as R. destruct CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  destruct (lag_s _ _ _ _ _ LAY) as (_ & _ & _ & Hs). destruct (lag_b _ _ _ _ _ LAY) as (_ & _ & _ & Hb). destruct (lag_S _ _ _ _ _ LAY) as (_ & _ & _ & HS).
  cbn [di_top haG] in Hs, Hb, HS.
  unfold tfW. cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. repeat split; lia.
Qed.

Lemma tfW_zsh : forall x, shad (dl_S L) <= x < shad (dl_S L) + 14 -> outside (tfW L wsG hsG lbG lo r) x.
Proof using ALLOC CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros x Hx. destruct CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  pose proof (lag_zs _ _ _ _ _ LAY) as Z1. pose proof (lag_zb _ _ _ _ _ LAY) as Z5. pose proof (lag_zS _ _ _ _ _ LAY) as Z6. unfold sh_apart in Z1, Z5, Z6.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (_ & _ & _ & _ & _ & RS).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold K_HIGH_SHADOW_hi in SR.
  unfold tfW. cbn [outside]. unfold SHB in *. repeat split; lia.
Qed.

Lemma tfW_zsh_disj : disjoint_from (tfW L wsG hsG lbG lo r) (shad (dl_S L)) 14.
Proof using ALLOC CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  destruct CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  pose proof (lag_zs _ _ _ _ _ LAY) as Z1. pose proof (lag_zb _ _ _ _ _ LAY) as Z5. pose proof (lag_zS _ _ _ _ _ LAY) as Z6. unfold sh_apart in Z1, Z5, Z6.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (_ & _ & _ & _ & _ & RS).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold K_HIGH_SHADOW_hi in SR.
  unfold tfW. cbn [disjoint_from]. unfold SHB in *. repeat split; lia.
Qed.

Lemma denvA_AM : forall Σ c (m : mem), denvAG RT Σ m L wsG hsG lbG (bv_unsigned (r_sp r) + -112) lo -> za_same RT Σ0 Σ c ->
  forall m', munch (tfW L wsG hsG lbG lo r) m m' -> wmono asegs m m' -> ART RT Σ m'.
Proof using ALLOC AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c m ENV ZS m' MU WM.
  apply (ART_of_munch RT AF Σ m m' _ lo (deg_art _ _ _ _ _ _ _ _ _ ENV) (deg_low _ _ _ _ _ _ _ _ _ ENV) MU WM). exact (tfW_client Σ c ZS).
Qed.

Lemma tinvA_AM : forall Σ c X j m, TI Σ c X j m ->
  forall m', munch (tfW L wsG hsG lbG lo r) m m' -> wmono asegs m m' -> ART RT Σ m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X j m (_ & _ & ENV & _ & _ & ZS) m' MU WM. exact (denvA_AM Σ c m ENV ZS m' MU WM).
Qed.

Lemma denvA_silent : forall Σ c (m m' : mem), denvAG RT Σ m L wsG hsG lbG (bv_unsigned (r_sp r) + -112) lo -> za_same RT Σ0 Σ c ->
  munch (tfW L wsG hsG lbG lo r) m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  stk asegs m' lo (bv_unsigned (r_sp r) + -112) ->
  denvAG RT Σ m' L wsG hsG lbG (bv_unsigned (r_sp r) + -112) lo.
Proof using ALLOC AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c m m' ENV ZS MU WM MI STK. pose proof (denvA_AM Σ c m ENV ZS m' MU WM) as HA.
  destruct ENV as [HA0 MI0 ST0 LOW TOP AL SP0 LV FRM ZSH0 FRS LB]. constructor; try assumption.
  - exact (zsh_munch asegs _ m m' (dl_S L) 14 ZSH0 MU tfW_zsh_disj).
  - apply (LIB_A_of_munch m m' _ LB MU). exact tfW_lib.
Qed.

Lemma tinvA_intro : forall m' X j,
  denvAG RT Σ0 me L wsG hsG lbG (bv_unsigned (r_sp r)) lo ->
  munch (tfW L wsG hsG lbG lo r) me m' -> wmono asegs me m' -> mem_inv asegs m' ->
  stk asegs m' lo (bv_unsigned (r_sp r) + -112) ->
  DREPAGs haG asegs m' L X wsG hsG lbG ->
  rw_cells asegs m' (bv_unsigned (r_sp r) + -112) (CB 8 j :: tfA_saved r) ->
  TI Σ0 0 X j m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros m' X j ENV MU WM MI STK DR FR. pose proof CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  unfold ZA_TRFB_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  destruct ENV as [HA0 MI0 ST0 LOW0 TOP0 AL0 SP00 LV0 FRM0 ZSH0 FRS0 LB0].
  split; [exact DR|]. split; [exact FR|]. split.
  - constructor; try assumption.
    + apply (ART_of_munch RT AF Σ0 me m' _ lo HA0 LOW MU WM). exact (tfW_client Σ0 0 (za_same_refl0 Σ0)).
    + unfold USTACK_TOP. lia.
    + replace (bv_unsigned (r_sp r) + -112) with (bv_unsigned (r_sp r) + (-7) * 16) by lia. rewrite Z_mod_plus_full. exact SP16.
    + lia.
    + exact (zsh_munch asegs _ me m' (dl_S L) 14 ZSH0 MU tfW_zsh_disj).
    + apply (LIB_A_of_munch me m' _ LB0 MU). exact tfW_lib.
  - split; [intros a Ha Ho; exact (MU a Ho)|]. split; [exact WM| exact (za_same_refl0 Σ0)].
Qed.

Lemma tinvA_silent : forall Σ c X j m m' X' j',
  TI Σ c X j m -> munch (tfW L wsG hsG lbG lo r) m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  stk asegs m' lo (bv_unsigned (r_sp r) + -112) ->
  DREPAGs haG asegs m' L X' wsG hsG lbG ->
  rw_cells asegs m' (bv_unsigned (r_sp r) + -112) (CB 8 j' :: tfA_saved r) ->
  TI Σ c X' j' m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X j m m' X' j' TI0 MU WM MI STK DR FR.
  destruct TI0 as (_ & _ & ENV & PR & WM0 & ZS).
  split; [exact DR|]. split; [exact FR|]. split.
  - exact (denvA_silent Σ c m m' ENV ZS MU WM MI STK).
  - split; [| split; [exact (wmono_trans _ _ _ _ WM0 WM)| exact ZS]].
    intros a Ha Ho. rewrite (MU a Ho). exact (PR a Ha Ho).
Qed.

Lemma tinvA_call : forall Σ Σ' c cost X j m m' X' Wc,
  TI Σ c X j m ->
  rt_after RT Σ' (bv_unsigned (r_sp r) + -112) lo m m' -> za_same RT Σ Σ' cost ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -112) Wc m m' ->
  (forall x, outside (tfW L wsG hsG lbG lo r) x -> outside Wc x) ->
  (forall x, bv_unsigned (r_sp r) + -112 <= x < bv_unsigned (r_sp r) -> outside Wc x) ->
  DREPAGs haG asegs m' L X' wsG hsG lbG ->
  TI Σ' (c + cost) X' j m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ Σ' c cost X j m m' X' Wc TI0 RA ZS' PR' HWo HWf DR.
  destruct TI0 as (_ & FR & ENV & PR & WM0 & ZS). pose proof CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  unfold ZA_TRFB_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -112) x /\ outside Wc x) (bv_unsigned a) -> m' a = m a)
    by (intros a [H1 H2]; exact (PR' a H1 H2)).
  split; [exact DR|]. split.
  - apply (rw_cells_agree asegs m m' _ _ FR). pose proof (rw_cells_bound asegs m _ _ FR) as B.
    change (cells_size (CB 8 j :: tfA_saved r)) with 112%nat in B |- *.
    apply (agree_iv_of_pw _ m m' _ _ PW); [lia| lia|]. intros x Hx. split; [left; unfold USTACK_TOP; lia| apply HWf; lia].
  - split; [| split; [| split]].
    + apply (denvAG_ret RT AF Σ Σ' m m' L _ lo cost Wc ENV); [destruct (lag_S _ _ _ _ _ LAY) as (_ & H8 & _); exact H8| exact RA| exact ZS'| exact PR'| |].
      * intros x Hx. apply HWo. exact (tfW_zsh x Hx).
      * intros x Hx. apply HWo. exact (tfW_lib x Hx).
    + intros a Ha Ho. destruct ZS as (LVe & FRe & SPe & _). rewrite (PR' a); [exact (PR a Ha Ho)| | apply HWo; exact Ho].
      apply (aclient_mono (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r))); [exact Ha| rewrite LVe; auto| rewrite FRe; auto| lia].
    + destruct RA as (_ & _ & WM' & _). exact (wmono_trans _ _ _ _ WM0 WM').
    + exact (za_same_trans _ _ _ _ _ ZS ZS').
Qed.

Lemma cps_of_evtK : forall Σ PMc (Qc : config -> Prop) ms, mat_stable PMc ->
  evt asegs (fun ms' => cps asegs (ASTA RT Σ PMc (eq ms')) Qc) ms -> cps asegs (ASTA RT Σ PMc (eq ms)) Qc.
Proof using AF.
  intros Σ PMc Qc ms MST W. eapply cps_seq.
  - apply (asta_evt' RT AF Σ PMc (eq ms) (fun ms' => cps asegs (ASTA RT Σ PMc (eq ms')) Qc) MST). intros ms0 <-. exact W.
  - intros T c HA Hk. destruct (ASTA_unpack RT Σ _ _ c HA) as (ms1 & Q1 & HA1). exact (Q1 T c HA1 Hk).
Qed.

Lemma tfb_epiA : forall Σ c (Rfin : deflate_state), TK_FIN Σ0 L wsG hsG lbG buf len last lo r me TFB_EPI Σ c (tfb_retA Σ0 L wsG hsG lbG buf len last lo r me Σ c Rfin) Rfin.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Rfin. unfold TK_FIN. cbv delta [spw]. intros F0 fc0. intros until m'. intros TI0. unfold TFB_EPI.
  pose proof tctx_geom as (LO & SPH & LOS & LAY & BEL & EU).
  pose proof TI0 as (DR & FR & ENV & PR & WM & ZS).
  destruct ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZSH FRS LB].
  pose proof (proj1 (Zh_kit.rw_cells_app m' _ [CB 8 j] (tfA_saved r)) FR) as [_ FRS']. cbn [cells_size csize Nat.add] in FRS'. unfold tfA_saved in FRS'.
  replace (bv_unsigned (r_sp r) + -112 + Z.of_nat 8) with (bv_unsigned (r_sp r) + -104) in FRS' by lia.
  do 13 zstep.
  eapply stk_release in FR; [| exact STK| lia]. change (cells_size (CB 8 j :: tfA_saved r)) with 112%nat in FR.
  replace (bv_unsigned (r_sp r) + -112 + Z.of_nat 112) with (bv_unsigned (r_sp r)) in FR by lia.
  zstep. zstep.
  apply evt_done. unfold tfb_retA. do 17 eexists. exists m'.
  split; [reflexivity|]. split; [split; [exact HA| split; [exact MI| split; [exact WM| exact FR]]]|].
  split; [exact PR|]. split; [exact ZS| exact DR].
Qed.

End CTX.
End KIT.
Arguments mkTctxA {ALLOC}.
