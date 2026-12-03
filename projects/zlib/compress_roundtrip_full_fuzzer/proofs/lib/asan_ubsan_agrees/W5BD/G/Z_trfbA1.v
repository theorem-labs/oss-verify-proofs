(* W5BD clone (                         ,                       ): W5BR/G/Z_trfbA1.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trfbA1.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_trfbA1.v from live:BOBB/Z_trfbA1.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 7010bfa4eb6b2d795f9e8a3fe63590d5 *)
(* [comment removed for export] *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBLib.ZZExN.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.TreeModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.SendModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FlushBlockModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trscA1.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Notation gsh a := (Z.shiftr a 3 + SHB).

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.

Definition ZA_TR_STORED_BLOCK : Z := 0x97a28.
Definition TFB_TRAP : Z := 0x99c50.
Definition TFB_DET : Z := 0x98a68.
Definition TFB_LO : Z := 0x98b24.
Definition TFB_SC : Z := 0x98be4.
Definition TFB_MB : Z := 0x98c38.
Definition TFB_DEC : Z := 0x99068.
Definition TFB_STO : Z := 0x99074.
Definition TFB_NS : Z := 0x990d4.
Definition TFB_STA : Z := 0x990f0.
Definition TFB_DYN : Z := 0x9925c.
Definition TFB_WIND : Z := 0x99094.
Definition TFB_EPI : Z := 0x99c14.

Definition TFB_R1 : Z := 0x98bd8.
Definition TFB_R2 : Z := 0x98be4.
Definition TFB_RS1 : Z := 0x98c08.
Definition TFB_RS2 : Z := 0x98c2c.
Definition TFB_R3 : Z := 0x98c38.
Definition TFB_RS : Z := 0x99088.
Definition TFB_RI1 : Z := 0x99090.
Definition TFB_RI2 : Z := 0x9941c.
Definition TFB_RI3 : Z := 0x99c10.

Definition TFB_RC1 : Z := 0x99414.
Definition TFB_RC2 : Z := 0x99c08.
Definition TFB_RT1 : Z := 0x99bdc.
Definition TFB_RT2 : Z := 0x99bf8.

Definition buf_ptrA (L : dlay) (buf : option Z) : Z := match buf with Some off => dl_Aw L + off | None => 0 end.

Definition tfA_saved (r : sregs) : list cell :=
  [C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r);
   C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition tfW (L : dlay) (wsG hsG lbG : Z) (lo : Z) (r : sregs) : list ivl :=
  [(lo, bv_unsigned (r_sp r)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + (4 * lbG))].

Definition ZA_TSB_STACK : Z := 80 + RT_STACK.

Section KIT.
Variable RT : rt_sig.

Definition tr_stored_block_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (buf : option Z) (len last lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> tp = wz TP_A ->
  a0 = wz (dl_As L) -> a1 = wz (buf_ptrA L buf) -> a2 = wz len -> a3 = wz last ->
  DSTAGs haI bosegs m L s wsG hsG lbG -> denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> lo + ZA_TSB_STACK <= bv_unsigned sp ->
  BINV (4 * lbG) s -> ds_pending (tr_stored_block s buf len last) <= 4 * lbG -> (len <> 0 -> buf <> None) ->
  fb_buf_okG wsG buf len -> 0 <= len < 2^64 -> 0 <= last <= 1 ->
  cps bosegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_TR_STORED_BLOCK m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
            [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + (4 * lbG))] 0 m
            (fun _ m' => DSTAGs haI bosegs m' L (tr_stored_block s buf len last) wsG hsG lbG)).

Record tfb_ctxA (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) : Prop := mkTctxA {
  tc_lo : lo + ZA_TRFB_STACK <= bv_unsigned (r_sp r);
  tc_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  tc_top : bv_unsigned (r_sp r) + 16 <= USTACK_TOP;
  tc_los : 0x7fff7f800000 <= lo;
  tc_lay : dlay_okAG haI L wsG hsG lbG;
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
  DREPAGs haI bosegs m L X wsG hsG lbG
  /\ rw_cells bosegs m (bv_unsigned (r_sp r) + -128) (CB 24 j :: tfA_saved r)
  /\ denvAG RT Σ m L wsG hsG lbG (bv_unsigned (r_sp r) + -128) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (tfW L wsG hsG lbG lo r) me m
  /\ wmono bosegs me m /\ za_same RT Σ0 Σ c.

Lemma za_same_trans : forall Σ0 Σ Σ' c cost, za_same RT Σ0 Σ c -> za_same RT Σ Σ' cost -> za_same RT Σ0 Σ' (c + cost).
Proof. intros Σ0 Σ Σ' c cost (A1 & A2 & A3 & A5 & A4 & A6) (B1 & B2 & B3 & B5 & B4 & B6). unfold za_same. rewrite B1, B2, B3, B5. repeat split; try assumption; first [lia | intros mo H; exact (B6 mo (A6 mo H))]. Qed.

Lemma za_same_refl0 : forall Σ0, za_same RT Σ0 Σ0 0.
Proof. intros. unfold za_same. repeat split; first [lia | exact (fun _ h => h)]. Qed.

Definition TK_DET (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt bosegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) x10 x11 x12 x13 x14 x15 x16 x17 (wz (dl_As L + 5912)) (wz (dl_As L + 2750))
                         (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz TFB_DET) fc None m' (seg_rom bosegs)).

Definition TK_BT (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (t : tree_id) (rret : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x5 x6 x7 x12 x13 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt bosegs Q (MS (mkR (wz rret) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L)) (wz (dl_As L + bt_desc t)) x12 x13 x14 x15 x16 x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz ZA_BUILD_TREE) fc None m' (seg_rom bosegs)).

Definition TK_R (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (rret : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt bosegs Q (MS (mkR (wz rret) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) x10 x11 x12 x13 x14 x15 x16 x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz rret) fc None m' (seg_rom bosegs)).

Definition TK_SCT (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (t : tree_id) (rret : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x5 x6 x7 x13 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt bosegs Q (MS (mkR (wz rret) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L)) (wz (dl_As L + toff t)) (wz (max_code X t)) x13 x14 x15 x16 x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz ZB_SCAN_TREE) fc None m' (seg_rom bosegs)).

Definition TK_DEC (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (mb SL OL : Z) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x1 x5 x6 x7 x10 x13 x14 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt bosegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) x10 (wz SL) (wz OL) x13 x14 (wz mb) x16 x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz TFB_DEC) fc None m' (seg_rom bosegs)).

Definition TK_STA (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x1 x5 x6 x11 x12 x13 x14 x15 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt bosegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 (wz (ds_bi_valid X)) (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) x11 x12 x13 x14 x15
                         (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz TFB_STA) fc None m' (seg_rom bosegs)).

Definition TK_DYN (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (mb : Z) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x1 x5 x6 x11 x12 x13 x14 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt bosegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 (wz (ds_bi_valid X)) (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) x11 x12 x13 x14 (wz mb)
                         (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz TFB_DYN) fc None m' (seg_rom bosegs)).

Definition TK_TSB (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x5 x6 x7 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt bosegs Q (MS (mkR (wz TFB_RS) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L)) (wz (buf_ptrA L buf)) (wz len) (wz last) x14 x15 x16 x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz ZA_TR_STORED_BLOCK) fc None m' (seg_rom bosegs)).

Definition TK_RS (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt bosegs Q (MS (mkR (wz TFB_RS) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) x10 x11 x12 x13 x14 x15 x16 x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz TFB_RS) fc None m' (seg_rom bosegs)).

Definition TK_IB (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (rret : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt bosegs Q (MS (mkR (wz rret) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L)) x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz ZA_INIT_BLOCK) fc None m' (seg_rom bosegs)).

Definition TK_RI (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (rret : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt bosegs Q (MS (mkR (wz rret) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz rret) fc None m' (seg_rom bosegs)).

Definition TK_FIN (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (pcx : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L wsG hsG lbG lo r me Σ c X j m' ->
    evt bosegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz pcx) fc None m' (seg_rom bosegs)).

Definition tfb_retA (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Rfin : deflate_state) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F (fc : fcsr0) (m' : mem),
    ms' = MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) a0 a1 a2 a3 a4 a5 a6 a7
                  (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
             F (ret_pc (r_ra r)) fc None m' (seg_rom bosegs)
    /\ rt_after RT Σ (bv_unsigned (r_sp r)) lo me m'
    /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (tfW L wsG hsG lbG lo r) me m'
    /\ za_same RT Σ0 Σ c
    /\ DREPAGs haI bosegs m' L Rfin wsG hsG lbG.

Section CTX.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (buf : option Z) (len last lo : Z) (r : sregs) (me : mem).
Let spw : word := wz (bv_unsigned (r_sp r) + -128).
Let TI := TINVA Σ0 L wsG hsG lbG lo r me.

Hypothesis AF : art_facts RT.
Hypothesis CTX : tfb_ctxA Σ0 L wsG hsG lbG buf len last lo r me.

Lemma tctx_geom :
  lo + 1024 + 0x10000 <= bv_unsigned (r_sp r) /\ bv_unsigned (r_sp r) + 16 <= 2^47 /\ 0x7fff7f800000 <= lo
  /\ dlay_okAG haI L wsG hsG lbG /\ dlay_belowAG L wsG hsG lbG lo (bv_unsigned (r_sp r)) /\ bv_unsigned spw = bv_unsigned (r_sp r) + -128.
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
Proof using CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros x Hx. pose proof (LIB_FP_range x Hx) as R. destruct CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  destruct (lag_s _ _ _ _ _ LAY) as (_ & _ & _ & Hs). destruct (lag_b _ _ _ _ _ LAY) as (_ & _ & _ & Hb). destruct (lag_S _ _ _ _ _ LAY) as (_ & _ & _ & HS).
  cbn [di_top haI] in Hs, Hb, HS.
  unfold tfW. cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. repeat split; lia.
Qed.

Lemma tfW_zsh : forall x, shad (dl_S L) <= x < shad (dl_S L) + 14 -> outside (tfW L wsG hsG lbG lo r) x.
Proof using CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros x Hx. destruct CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  pose proof (lag_zs _ _ _ _ _ LAY) as Z1. pose proof (lag_zb _ _ _ _ _ LAY) as Z5. pose proof (lag_zS _ _ _ _ _ LAY) as Z6. unfold sh_apart in Z1, Z5, Z6.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (_ & _ & _ & _ & _ & RS).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold K_HIGH_SHADOW_hi in SR.
  unfold tfW. cbn [outside]. unfold SHB in *. repeat split; lia.
Qed.

Lemma tfW_zsh_disj : disjoint_from (tfW L wsG hsG lbG lo r) (shad (dl_S L)) 14.
Proof using CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  destruct CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  pose proof (lag_zs _ _ _ _ _ LAY) as Z1. pose proof (lag_zb _ _ _ _ _ LAY) as Z5. pose proof (lag_zS _ _ _ _ _ LAY) as Z6. unfold sh_apart in Z1, Z5, Z6.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (_ & _ & _ & _ & _ & RS).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold K_HIGH_SHADOW_hi in SR.
  unfold tfW. cbn [disjoint_from]. unfold SHB in *. repeat split; lia.
Qed.

Lemma denvA_AM : forall Σ c (m : mem), denvAG RT Σ m L wsG hsG lbG (bv_unsigned (r_sp r) + -128) lo -> za_same RT Σ0 Σ c ->
  forall m', munch (tfW L wsG hsG lbG lo r) m m' -> wmono bosegs m m' -> ART RT Σ m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c m ENV ZS m' MU WM.
  apply (ART_of_munch RT AF Σ m m' _ lo (deg_art _ _ _ _ _ _ _ _ _ ENV) (deg_low _ _ _ _ _ _ _ _ _ ENV) MU WM). exact (tfW_client Σ c ZS).
Qed.

Lemma tinvA_AM : forall Σ c X j m, TI Σ c X j m ->
  forall m', munch (tfW L wsG hsG lbG lo r) m m' -> wmono bosegs m m' -> ART RT Σ m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X j m (_ & _ & ENV & _ & _ & ZS) m' MU WM. exact (denvA_AM Σ c m ENV ZS m' MU WM).
Qed.

Lemma denvA_silent : forall Σ c (m m' : mem), denvAG RT Σ m L wsG hsG lbG (bv_unsigned (r_sp r) + -128) lo -> za_same RT Σ0 Σ c ->
  munch (tfW L wsG hsG lbG lo r) m m' -> wmono bosegs m m' -> mem_inv bosegs m' ->
  stk bosegs m' lo (bv_unsigned (r_sp r) + -128) ->
  denvAG RT Σ m' L wsG hsG lbG (bv_unsigned (r_sp r) + -128) lo.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c m m' ENV ZS MU WM MI STK. pose proof (denvA_AM Σ c m ENV ZS m' MU WM) as HA.
  destruct ENV as [HA0 MI0 ST0 LOW TOP AL SP0 LV FRM ZSH0 FRS LB]. constructor; try assumption.
  - exact (zsh_munch bosegs _ m m' (dl_S L) 14 ZSH0 MU tfW_zsh_disj).
  - apply (LIB_A_of_munch m m' _ LB MU). exact tfW_lib.
Qed.

Lemma tinvA_intro : forall m' X j,
  denvAG RT Σ0 me L wsG hsG lbG (bv_unsigned (r_sp r)) lo ->
  munch (tfW L wsG hsG lbG lo r) me m' -> wmono bosegs me m' -> mem_inv bosegs m' ->
  stk bosegs m' lo (bv_unsigned (r_sp r) + -128) ->
  DREPAGs haI bosegs m' L X wsG hsG lbG ->
  rw_cells bosegs m' (bv_unsigned (r_sp r) + -128) (CB 24 j :: tfA_saved r) ->
  TI Σ0 0 X j m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros m' X j ENV MU WM MI STK DR FR. pose proof CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  unfold ZA_TRFB_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  destruct ENV as [HA0 MI0 ST0 LOW0 TOP0 AL0 SP00 LV0 FRM0 ZSH0 FRS0 LB0].
  split; [exact DR|]. split; [exact FR|]. split.
  - constructor; try assumption.
    + apply (ART_of_munch RT AF Σ0 me m' _ lo HA0 LOW MU WM). exact (tfW_client Σ0 0 (za_same_refl0 Σ0)).
    + unfold USTACK_TOP. lia.
    + replace (bv_unsigned (r_sp r) + -128) with (bv_unsigned (r_sp r) + (-8) * 16) by lia. rewrite Z_mod_plus_full. exact SP16.
    + lia.
    + exact (zsh_munch bosegs _ me m' (dl_S L) 14 ZSH0 MU tfW_zsh_disj).
    + apply (LIB_A_of_munch me m' _ LB0 MU). exact tfW_lib.
  - split; [intros a Ha Ho; exact (MU a Ho)|]. split; [exact WM| exact (za_same_refl0 Σ0)].
Qed.

Lemma tinvA_silent : forall Σ c X j m m' X' j',
  TI Σ c X j m -> munch (tfW L wsG hsG lbG lo r) m m' -> wmono bosegs m m' -> mem_inv bosegs m' ->
  stk bosegs m' lo (bv_unsigned (r_sp r) + -128) ->
  DREPAGs haI bosegs m' L X' wsG hsG lbG ->
  rw_cells bosegs m' (bv_unsigned (r_sp r) + -128) (CB 24 j' :: tfA_saved r) ->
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
  rt_after RT Σ' (bv_unsigned (r_sp r) + -128) lo m m' -> za_same RT Σ Σ' cost ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -128) Wc m m' ->
  (forall x, outside (tfW L wsG hsG lbG lo r) x -> outside Wc x) ->
  (forall x, bv_unsigned (r_sp r) + -128 <= x < bv_unsigned (r_sp r) -> outside Wc x) ->
  DREPAGs haI bosegs m' L X' wsG hsG lbG ->
  TI Σ' (c + cost) X' j m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ Σ' c cost X j m m' X' Wc TI0 RA ZS' PR' HWo HWf DR.
  destruct TI0 as (_ & FR & ENV & PR & WM0 & ZS). pose proof CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  unfold ZA_TRFB_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -128) x /\ outside Wc x) (bv_unsigned a) -> m' a = m a)
    by (intros a [H1 H2]; exact (PR' a H1 H2)).
  split; [exact DR|]. split.
  - apply (rw_cells_agree bosegs m m' _ _ FR). pose proof (rw_cells_bound bosegs m _ _ FR) as B.
    change (cells_size (CB 24 j :: tfA_saved r)) with 128%nat in B |- *.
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
  evt bosegs (fun ms' => cps bosegs (ASTA RT Σ PMc (eq ms')) Qc) ms -> cps bosegs (ASTA RT Σ PMc (eq ms)) Qc.
Proof using AF.
  intros Σ PMc Qc ms MST W. eapply cps_seq.
  - apply (asta_evt' RT AF Σ PMc (eq ms) (fun ms' => cps bosegs (ASTA RT Σ PMc (eq ms')) Qc) MST). intros ms0 <-. exact W.
  - intros T c HA Hk. destruct (ASTA_unpack RT Σ _ _ c HA) as (ms1 & Q1 & HA1). exact (Q1 T c HA1 Hk).
Qed.

Lemma tfb_epiA : forall Σ c (Rfin : deflate_state), TK_FIN Σ0 L wsG hsG lbG buf len last lo r me TFB_EPI Σ c (tfb_retA Σ0 L wsG hsG lbG buf len last lo r me Σ c Rfin) Rfin.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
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
  apply evt_done. unfold tfb_retA. exn_17. exists m'.
  split; [reflexivity|]. split; [split; [exact HA| split; [exact MI| split; [exact WM| exact FR]]]|].
  split; [exact PR|]. split; [exact ZS| exact DR].
Qed.

End CTX.
End KIT.
