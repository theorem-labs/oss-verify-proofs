(* W5BD clone (                         ,                       ): W5BR/G/Zg_stoA_kit.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_stoA_kit.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_stoA_kit.v from live:BOBB/Zg_stoA_kit.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 99472b19eb12dd6a5d340c0115df5f26 *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_readbufA.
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

Definition STB_BODY : Z := 0x8e404.
Definition STB_LATCH : Z := 0x8e400.
Definition STB_BREAK0 : Z := 0x8e994.
Definition STB_BREAK : Z := 0x8e998.
Definition STB_RDOQ : Z := 0x8e818.
Definition STB_APP : Z := 0x8eae8.
Definition STB_UEND : Z := 0x8ec74.
Definition STB_LASTT : Z := 0x8ec94.
Definition STB_FILL : Z := 0x8ed4c.
Definition STB_RD2 : Z := 0x8eeac.
Definition STB_HW2 : Z := 0x8ef98.
Definition STB_FIN : Z := 0x8efc8.
Definition STB_RETL : Z := 0x8f190.
Definition STB_EPI : Z := 0x8f1b4.
Definition STB_TRAP : Z := 0x8f220.

Definition STB_TSB1_RA : Z := 0x8e554.
Definition STB_FP1_RA : Z := 0x8e6c8.
Definition STB_MC1_RA : Z := 0x8e758.
Definition STB_RB1_RA : Z := 0x8e854.
Definition STB_MCL_RA : Z := 0x8ea7c.
Definition STB_MCA_RA : Z := 0x8eb68.
Definition STB_MCS_RA : Z := 0x8ec34.
Definition STB_MC2_RA : Z := 0x8ee24.
Definition STB_RB2_RA : Z := 0x8ef34.
Definition STB_TSB2_RA : Z := 0x8f154.
Definition STB_FP2_RA : Z := 0x8f190.

(* 1.4 (mmap-port           ): the frame is 240 bytes; spills at sp+8 .. sp+128 in a new order, a new 65534 cell at
   sp+88, and sp+0 is never stored: it is the CB 8 j0 cell (j0 = its bytes at entry, a new parameter next to ai0). *)
Definition stoB_spills (L : dlay) (wsG hsG lbG : Z) (flush ai0 : Z) (j0 : list byte) : list cell :=
  let s := dl_As L in
  [CB 8 j0; C8 (wz 7); C8 (wz 7); C8 (wz (gsh (s + 24))); C8 (wz (s + 24)); C8 (wz ai0); C8 (wz (s + 80)); C8 (wz (gsh (s + 80)));
   C8 (wz (s + 5928)); C8 (wz (s + 96)); C8 (wz (mbG wsG lbG)); C8 (wz 65534); C8 (wz (s + 5940)); C8 (wz (gsh (s + 5940)));
   C8 (wz flush); C8 (wz (s + 172)); C8 (wz (gsh (s + 172)))].

Lemma stoB_spills_size : forall {wsG hsG lbG : Z} L flush ai0 j0, cells_size (stoB_spills L wsG hsG lbG flush ai0 j0) = 136%nat.
Proof. intros. reflexivity. Qed.

Section KITB.
Variable RT : rt_sig.

Record sto_ctxB (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop := mkSctxB {
  sc_lo : lo + ZA_STO_STACK <= bv_unsigned (r_sp r);
  sc_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  sc_top : bv_unsigned (r_sp r) + 16 <= USTACK_TOP;
  sc_los : 0x7fff7f800000 <= lo;
  sc_lay : dlay_okAG haI L wsG hsG lbG;
  sc_bel : dlay_belowAG L wsG hsG lbG lo (bv_unsigned (r_sp r));
  sc_io : dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo (bv_unsigned (r_sp r));
  sc_din : din bosegs me L inp;
  sc_low : rt_sp0 RT Σ0 - STACK_WIN <= lo;
  sc_sp0 : bv_unsigned (r_sp r) <= rt_ceil RT Σ0;
  sc_live : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ0);
  sc_frame : shome (rt_live RT Σ0) (rt_frames RT Σ0) (dchunksAG L wsG hsG lbG) (dl_S L);
  sc_frames : (length (rt_frames RT Σ0) + ZA_FRAMES <= FRAMES_MAX)%nat;
  sc_inch : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 (bv_unsigned (r_sp r)) (dl_NI L) (zlength inp);
  sc_outch : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0));
  sc_fl : 0 <= flush <= 5;
  sc_credit : 0 <= rt_credit RT Σ0;
  sc_tp : r_tp r = wz TP_A }.

Definition SINV (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (flush ai0 : Z) (j0 : list byte) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem)
    (Σ : rts RT) (c : Z) (X : deflate_state) (m : mem) : Prop :=
  DREPAGs haI bosegs m L X wsG hsG lbG /\ dout bosegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ rw_cells bosegs m (bv_unsigned (r_sp r) + -240) (stoB_spills L wsG hsG lbG flush ai0 j0 ++ deflA_saved r)
  /\ denvAG RT Σ m L wsG hsG lbG (bv_unsigned (r_sp r) + -240) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L wsG hsG lbG rest0 lo r) me m
  /\ wmono bosegs me m /\ za_same RT Σ0 Σ c.

Definition SINVo (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (flush ai0 : Z) (j0 : list byte) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem)
    (Σ : rts RT) (c : Z) (X : deflate_state) (l : list Z) (m : mem) : Prop :=
  DREPAGs haI bosegs m L X wsG hsG lbG /\ dout bosegs m L rest0 (cs_emit (ds_strm X) l) /\ Box (length (cs_out_rev (ds_strm X)) + length l <= length rest0)%nat
  /\ rw_cells bosegs m (bv_unsigned (r_sp r) + -240) (stoB_spills L wsG hsG lbG flush ai0 j0 ++ deflA_saved r)
  /\ denvAG RT Σ m L wsG hsG lbG (bv_unsigned (r_sp r) + -240) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L wsG hsG lbG rest0 lo r) me m
  /\ wmono bosegs me m /\ za_same RT Σ0 Σ c.
Definition SINVr (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (flush ai0 : Z) (j0 : list byte) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem)
    (Σ : rts RT) (c : Z) (X : deflate_state) (l : list Z) (n : Z) (m : mem) : Prop :=
  (exists p1 p2 p3 resv, rw_cells bosegs m (dl_S L) (rbB_cells L X l n p1 p2 p3 resv)) /\ DSTAGs haI bosegs m L X wsG hsG lbG
  /\ dout bosegs m L rest0 (cs_emit (ds_strm X) l) /\ Box (length (cs_out_rev (ds_strm X)) + length l <= length rest0)%nat
  /\ rw_cells bosegs m (bv_unsigned (r_sp r) + -240) (stoB_spills L wsG hsG lbG flush ai0 j0 ++ deflA_saved r)
  /\ denvAG RT Σ m L wsG hsG lbG (bv_unsigned (r_sp r) + -240) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L wsG hsG lbG rest0 lo r) me m
  /\ wmono bosegs me m /\ za_same RT Σ0 Σ c.

Section CTXB.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush ai0 : Z) (j0 : list byte) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Let fbw : word := wz (bv_unsigned (r_sp r) + -240).
Let DI := SINV Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me.
Let DIo := SINVo Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me.
Let DIr := SINVr Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me.

Definition KG (pc : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop)
    (x1 x10 x11 x12 x13 x18 x20 x21 x22 x25 x26 x27 : word) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    DI Σ c X m' ->
    evt bosegs Q (MS (mkR x1 fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_As L + 152)) x10 x11 x12 x13 y14 y15 y16 y17
                         (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom bosegs)).

Definition KGo (pc : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop)
    (x1 x10 x11 x12 x13 x18 x20 x21 x22 x25 x26 x27 : word) (X : deflate_state) (l : list Z) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    DIo Σ c X l m' ->
    evt bosegs Q (MS (mkR x1 fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_As L + 152)) x10 x11 x12 x13 y14 y15 y16 y17
                         (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom bosegs)).
Definition KGr (pc : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop)
    (x1 x10 x11 x12 x13 x18 x20 x21 x22 x25 x26 x27 : word) (X : deflate_state) (l : list Z) (n : Z) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    DIr Σ c X l n m' ->
    evt bosegs Q (MS (mkR x1 fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_As L + 152)) x10 x11 x12 x13 y14 y15 y16 y17
                         (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom bosegs)).

Definition KEPI (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (w : word) (X : deflate_state) : Prop :=
  forall x1 x11 x12 x13 x18 x20 x21 x22 x25 x26 x27, KG STB_EPI Σ c Q x1 w x11 x12 x13 x18 x20 x21 x22 x25 x26 x27 X.

Definition sto_retB (Σ : rts RT) (c : Z) (dF : deflate_state) (w : word) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F (fc : fcsr0) (m' : mem),
    ms' = MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) w a1 a2 a3 a4 a5 a6 a7
                  (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
             F (ret_pc (r_ra r)) fc None m' (seg_rom bosegs)
    /\ rt_after RT Σ (bv_unsigned (r_sp r)) lo me m'
    /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L wsG hsG lbG rest0 lo r) me m'
    /\ za_same RT Σ0 Σ c
    /\ DREPAGs haI bosegs m' L dF wsG hsG lbG /\ din bosegs m' L inp /\ dout bosegs m' L rest0 (ds_strm dF).

Hypothesis AF : art_facts RT.
Hypothesis CTX : sto_ctxB Σ0 L wsG hsG lbG flush inp rest0 lo r me.

Lemma ctx_geomB :
  lo + 0x10180 <= bv_unsigned (r_sp r) /\ bv_unsigned (r_sp r) + 16 <= 2^47 /\ 0x7fff7f800000 <= lo
  /\ dlay_okAG haI L wsG hsG lbG /\ dlay_belowAG L wsG hsG lbG lo (bv_unsigned (r_sp r)) /\ dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo (bv_unsigned (r_sp r)).
Proof using CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP]. unfold ZA_STO_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact LAY|]. split; [exact BEL| exact IO].
Qed.

Lemma sto_dinB : forall m, rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L wsG hsG lbG rest0 lo r) me m -> din bosegs m L inp.
Proof using CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros m PR. destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  pose proof BEL as B0. below_openAG B0. unfold USTACK_TOP in TOP. unfold zlength in *.
  destruct (Z.eq_dec (Z.of_nat (length inp)) 0) as [Z0|NZ].
  { apply (din_agree bosegs me m L inp DIN). rewrite Z0. intros a Ha. lia. }
  pose proof (dio_fullAG_of _ _ _ _ _ _ _ _ _ IO ltac:(lia)) as IOF.
  destruct IOF as [NI0 _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _].
  apply (din_agree bosegs me m L inp DIN).
  intros a Ha. unfold wa. apply PR.
  - destruct INC as [E|[(p & k & INp & P1 & P2)|(K1 & K2 & _)]]; [rewrite E in NZ; cbn in NZ; lia| |].
    + right; right; left. exists p, k. split; [exact INp|]. rewrite unsigned_lit by lia. lia.
    + left. rewrite unsigned_lit by lia. lia.
  - rewrite unsigned_lit by lia. unfold deflA_W, slow_W. cbn [outside].
    unfold io_low in NI0. unfold apart in *. repeat split; lia.
Qed.

Lemma stoW_client : forall Σ c, za_same RT Σ0 Σ c -> wclient (deflA_W L wsG hsG lbG rest0 lo r) (rt_live RT Σ) (rt_frames RT Σ) lo.
Proof using CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros Σ c (LVe & FRe & SPe & _). destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV HOME FRS INC OUC FL CR TP].
  unfold ZA_STO_STACK, RT_STACK in LO. pose proof BEL as B0. below_openAG B0. pose proof IO as I0. io_openAG I0. unfold zlength in *.
  unfold deflA_W, slow_W. rewrite LVe, FRe.
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
  apply wclient_cons; [intros x Hx; home_ac|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_As L), 5968; split; [apply LV; do 4 right; left; reflexivity| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_Aw L), (2 * wsG); split; [apply LV; do 3 right; left; reflexivity| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_Ap L), (2 * wsG); split; [apply LV; do 2 right; left; reflexivity| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_Ah L), (2 * hsG); split; [apply LV; right; left; reflexivity| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_Ab L), (4 * lbG); split; [apply LV; left; reflexivity| lia]|].
  apply wclient_cons; [| apply wclient_nil].
  intros x Hx. destruct OUC as [E|(p & kk & INp & P1 & P2)]; [rewrite E in Hx; cbn in Hx; lia|].
  right; right; left. exists p, kk. split; [exact INp| lia].
Qed.

Lemma stoW_lib : forall x, in_ranges LIB_FP x -> outside (deflA_W L wsG hsG lbG rest0 lo r) x.
Proof using CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros x Hx. pose proof (LIB_FP_range x Hx) as R. destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  destruct (lag_s _ _ _ _ _ LAY) as (_ & _ & _ & Hs). destruct (lag_w _ _ _ _ _ LAY) as (_ & _ & _ & Hw). destruct (lag_p _ _ _ _ _ LAY) as (_ & _ & _ & Hp).
  destruct (lag_h _ _ _ _ _ LAY) as (_ & _ & _ & Hh). destruct (lag_b _ _ _ _ _ LAY) as (_ & _ & _ & Hb). destruct (lag_S _ _ _ _ _ LAY) as (_ & _ & _ & HS).
  pose proof (iog_img _ _ _ _ _ _ _ _ _ IO) as Ho. cbn [di_top haI] in Hs, Hw, Hp, Hh, Hb, HS, Ho.
  unfold deflA_W, slow_W. cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. repeat split; lia.
Qed.

Lemma stoW_zsh : forall x, shad (dl_S L) <= x < shad (dl_S L) + 14 -> outside (deflA_W L wsG hsG lbG rest0 lo r) x.
Proof using CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros x Hx. destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  pose proof (lag_zs _ _ _ _ _ LAY) as Z1. pose proof (lag_zw _ _ _ _ _ LAY) as Z2. pose proof (lag_zp _ _ _ _ _ LAY) as Z3. pose proof (lag_zh _ _ _ _ _ LAY) as Z4.
  pose proof (lag_zb _ _ _ _ _ LAY) as Z5. pose proof (lag_zS _ _ _ _ _ LAY) as Z6. pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as Z7. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6, Z7.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (_ & _ & _ & _ & _ & RS).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold K_HIGH_SHADOW_hi in SR.
  unfold deflA_W, slow_W. cbn [outside]. unfold SHB in *. repeat split; lia.
Qed.

Lemma denvB_AM : forall Σ c (m : mem), denvAG RT Σ m L wsG hsG lbG (bv_unsigned (r_sp r) + -240) lo -> za_same RT Σ0 Σ c ->
  forall m', munch (deflA_W L wsG hsG lbG rest0 lo r) m m' -> wmono bosegs m m' -> ART RT Σ m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros Σ c m ENV ZS m' MU WM.
  apply (ART_of_munch RT AF Σ m m' _ lo (deg_art _ _ _ _ _ _ _ _ _ ENV) (deg_low _ _ _ _ _ _ _ _ _ ENV) MU WM). exact (stoW_client Σ c ZS).
Qed.

Lemma sinv_AM : forall Σ c X m, DI Σ c X m ->
  forall m', munch (deflA_W L wsG hsG lbG rest0 lo r) m m' -> wmono bosegs m m' -> ART RT Σ m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros Σ c X m (_ & _ & _ & _ & ENV & _ & _ & ZS) m' MU WM. exact (denvB_AM Σ c m ENV ZS m' MU WM).
Qed.

Lemma denvB_silent : forall Σ c (m m' : mem), denvAG RT Σ m L wsG hsG lbG (bv_unsigned (r_sp r) + -240) lo -> za_same RT Σ0 Σ c ->
  munch (deflA_W L wsG hsG lbG rest0 lo r) m m' -> wmono bosegs m m' -> mem_inv bosegs m' ->
  stk bosegs m' lo (bv_unsigned (r_sp r) + -240) -> zsh bosegs m' (dl_S L) 14 ->
  denvAG RT Σ m' L wsG hsG lbG (bv_unsigned (r_sp r) + -240) lo.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros Σ c m m' ENV ZS MU WM MI STK ZSH. pose proof (denvB_AM Σ c m ENV ZS m' MU WM) as HA.
  destruct ENV as [HA0 MI0 ST0 LOW TOP AL SP0 LV FRM ZSH0 FRS LB]. constructor; try assumption.
  apply (LIB_A_of_munch m m' _ LB MU). exact stoW_lib.
Qed.

Lemma za_same_refl0B : za_same RT Σ0 Σ0 0.
Proof. unfold za_same. repeat split; first [lia | exact (fun _ h => h)]. Qed.

Lemma sinv_intro : forall m' X,
  denvAG RT Σ0 me L wsG hsG lbG (bv_unsigned (r_sp r)) lo ->
  munch (deflA_W L wsG hsG lbG rest0 lo r) me m' -> wmono bosegs me m' -> mem_inv bosegs m' ->
  stk bosegs m' lo (bv_unsigned (r_sp r) + -240) -> zsh bosegs m' (dl_S L) 14 ->
  DREPAGs haI bosegs m' L X wsG hsG lbG -> dout bosegs m' L rest0 (ds_strm X) -> Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat ->
  rw_cells bosegs m' (bv_unsigned (r_sp r) + -240) (stoB_spills L wsG hsG lbG flush ai0 j0 ++ deflA_saved r) ->
  DI Σ0 0 X m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros m' X ENV MU WM MI STK ZSH DR DO RM FR. pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  unfold ZA_STO_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  destruct ENV as [HA0 MI0 ST0 LOW0 TOP0 AL0 SP00 LV0 FRM0 ZSH0 FRS0 LB0].
  split; [exact DR|]. split; [exact DO|]. split; [exact RM|]. split; [exact FR|]. split.
  - constructor; try assumption.
    + apply (ART_of_munch RT AF Σ0 me m' _ lo HA0 LOW MU WM). exact (stoW_client Σ0 0 za_same_refl0B).
    + unfold USTACK_TOP. lia.
    + replace (bv_unsigned (r_sp r) + -240) with (bv_unsigned (r_sp r) + (-15) * 16) by lia. rewrite Z_mod_plus_full. exact SP16.
    + lia.
    + apply (LIB_A_of_munch me m' _ LB0 MU). exact stoW_lib.
  - split; [intros a Ha Ho; exact (MU a Ho)|]. split; [exact WM| exact za_same_refl0B].
Qed.

Lemma sinv_silent : forall Σ c X m m' X',
  DI Σ c X m -> munch (deflA_W L wsG hsG lbG rest0 lo r) m m' -> wmono bosegs m m' -> mem_inv bosegs m' ->
  stk bosegs m' lo (bv_unsigned (r_sp r) + -240) -> zsh bosegs m' (dl_S L) 14 ->
  DREPAGs haI bosegs m' L X' wsG hsG lbG -> dout bosegs m' L rest0 (ds_strm X') -> Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  rw_cells bosegs m' (bv_unsigned (r_sp r) + -240) (stoB_spills L wsG hsG lbG flush ai0 j0 ++ deflA_saved r) ->
  DI Σ c X' m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros Σ c X m m' X' DI0 MU WM MI STK ZSH DR DO RM FR.
  destruct DI0 as (_ & _ & _ & _ & ENV & PR & WM0 & ZS).
  split; [exact DR|]. split; [exact DO|]. split; [exact RM|]. split; [exact FR|]. split.
  - exact (denvB_silent Σ c m m' ENV ZS MU WM MI STK ZSH).
  - split; [| split; [exact (wmono_trans _ _ _ _ WM0 WM)| exact ZS]].
    intros a Ha Ho. rewrite (MU a Ho). exact (PR a Ha Ho).
Qed.

Lemma sinv_rebuild : forall Σ c m m' X',
  denvAG RT Σ m L wsG hsG lbG (bv_unsigned (r_sp r) + -240) lo ->
  rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L wsG hsG lbG rest0 lo r) me m -> za_same RT Σ0 Σ c ->
  munch (deflA_W L wsG hsG lbG rest0 lo r) m m' -> wmono bosegs m m' -> wmono bosegs me m' -> mem_inv bosegs m' ->
  stk bosegs m' lo (bv_unsigned (r_sp r) + -240) -> zsh bosegs m' (dl_S L) 14 ->
  DREPAGs haI bosegs m' L X' wsG hsG lbG -> dout bosegs m' L rest0 (ds_strm X') -> Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  rw_cells bosegs m' (bv_unsigned (r_sp r) + -240) (stoB_spills L wsG hsG lbG flush ai0 j0 ++ deflA_saved r) ->
  DI Σ c X' m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros Σ c m m' X' ENV PR ZS MU WM WMt MI STK ZSH DR DO RM FR.
  split; [exact DR|]. split; [exact DO|]. split; [exact RM|]. split; [exact FR|]. split.
  - exact (denvB_silent Σ c m m' ENV ZS MU WM MI STK ZSH).
  - split; [| split; [exact WMt| exact ZS]].
    intros a Ha Ho. rewrite (MU a Ho). exact (PR a Ha Ho).
Qed.

Lemma sinvo_AM : forall Σ c X l m, DIo Σ c X l m ->
  forall m', munch (deflA_W L wsG hsG lbG rest0 lo r) m m' -> wmono bosegs m m' -> ART RT Σ m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros Σ c X l m (_ & _ & _ & _ & ENV & _ & _ & ZS) m' MU WM. exact (denvB_AM Σ c m ENV ZS m' MU WM).
Qed.
Lemma sinvr_AM : forall Σ c X l n m, DIr Σ c X l n m ->
  forall m', munch (deflA_W L wsG hsG lbG rest0 lo r) m m' -> wmono bosegs m m' -> ART RT Σ m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros Σ c X l n m (_ & _ & _ & _ & _ & ENV & _ & _ & ZS) m' MU WM. exact (denvB_AM Σ c m ENV ZS m' MU WM).
Qed.

Lemma sinv_call_rt : forall Σ Σ' c cost X m m' Wc,
  DI Σ c X m ->
  rt_after RT Σ' (bv_unsigned (r_sp r) + -240) lo m m' -> za_same RT Σ Σ' cost ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -240) Wc m m' ->
  (forall x, outside (deflA_W L wsG hsG lbG rest0 lo r) x -> outside Wc x) ->
  (forall x, bv_unsigned (r_sp r) + -240 <= x < bv_unsigned (r_sp r) -> outside Wc x) ->
  rw_cells bosegs m' (bv_unsigned (r_sp r) + -240) (stoB_spills L wsG hsG lbG flush ai0 j0 ++ deflA_saved r)
  /\ denvAG RT Σ' m' L wsG hsG lbG (bv_unsigned (r_sp r) + -240) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L wsG hsG lbG rest0 lo r) me m'
  /\ wmono bosegs me m' /\ za_same RT Σ0 Σ' (c + cost).
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros Σ Σ' c cost X m m' Wc DI0 RA ZS' PR' HWo HWf.
  destruct DI0 as (_ & _ & _ & FR & ENV & PR & WM0 & ZS). pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  unfold ZA_STO_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -240) x /\ outside Wc x) (bv_unsigned a) -> m' a = m a)
    by (intros a [H1 H2]; exact (PR' a H1 H2)).
  split.
  - apply (rw_cells_agree bosegs m m' _ _ FR). pose proof (rw_cells_bound bosegs m _ _ FR) as B.
    rewrite cells_size_app in B |- *. change (cells_size (stoB_spills L wsG hsG lbG flush ai0 j0)) with 136%nat in B |- *. change (cells_size (deflA_saved r)) with 104%nat in B |- *.
    apply (agree_iv_of_pw _ m m' _ _ PW); [lia| lia|]. intros x Hx. split; [left; unfold USTACK_TOP; lia| apply HWf; lia].
  - split; [| split; [| split]].
    + apply (denvAG_ret RT AF Σ Σ' m m' L _ lo cost Wc ENV); [destruct (lag_S _ _ _ _ _ LAY) as (_ & H8 & _); exact H8| exact RA| exact ZS'| exact PR'| |].
      * intros x Hx. apply HWo. exact (stoW_zsh x Hx).
      * intros x Hx. apply HWo. exact (stoW_lib x Hx).
    + intros a Ha Ho. destruct ZS as (LVe & FRe & SPe & _). rewrite (PR' a); [exact (PR a Ha Ho)| | apply HWo; exact Ho].
      apply (aclient_mono (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r))); [exact Ha| rewrite LVe; auto| rewrite FRe; auto| lia].
    + destruct RA as (_ & _ & WM' & _). exact (wmono_trans _ _ _ _ WM0 WM').
    + exact (za_same_trans _ _ _ _ _ _ ZS ZS').
Qed.

Lemma sinv_call : forall Σ Σ' c cost X m m' X' Wc,
  DI Σ c X m ->
  rt_after RT Σ' (bv_unsigned (r_sp r) + -240) lo m m' -> za_same RT Σ Σ' cost ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -240) Wc m m' ->
  (forall x, outside (deflA_W L wsG hsG lbG rest0 lo r) x -> outside Wc x) ->
  (forall x, bv_unsigned (r_sp r) + -240 <= x < bv_unsigned (r_sp r) -> outside Wc x) ->
  DREPAGs haI bosegs m' L X' wsG hsG lbG -> dout bosegs m' L rest0 (ds_strm X') -> Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  DI Σ' (c + cost) X' m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros Σ Σ' c cost X m m' X' Wc DI0 RA ZS' PR' HWo HWf DR DO RM.
  destruct (sinv_call_rt Σ Σ' c cost X m m' Wc DI0 RA ZS' PR' HWo HWf) as (FR & ENV & PR & WM & ZS).
  split; [exact DR|]. split; [exact DO|]. split; [exact RM|]. split; [exact FR|]. split; [exact ENV|]. split; [exact PR|]. split; [exact WM| exact ZS].
Qed.

Lemma sto_epiB : forall Σ c (dF : deflate_state) (w : word), KEPI Σ c (sto_retB Σ c dF w) w dF.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros Σ c dF w. unfold KEPI, KG. cbv delta [fbw]. intros until m'. intros DI0. unfold STB_EPI.
  pose proof ctx_geomB as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & _ & FR & ENV & PR & WM & ZS).
  destruct ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZSH FRS LB].
  pose proof (rw_cells_app_r' m' _ (stoB_spills L wsG hsG lbG flush ai0 j0) _ FR) as FRS'. rewrite stoB_spills_size in FRS'. change (Z.of_nat 136) with 136 in FRS'. unfold deflA_saved in FRS'.
  replace (bv_unsigned (r_sp r) + -240 + 136) with (bv_unsigned (r_sp r) + -104) in FRS' by lia.
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -240)) = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  do 13 zstep.
  eapply stk_release in FR; [| exact STK| lia]. rewrite cells_size_app, stoB_spills_size in FR. change (cells_size (deflA_saved r)) with 104%nat in FR.
  replace (bv_unsigned (r_sp r) + -240 + Z.of_nat (136 + 104)) with (bv_unsigned (r_sp r)) in FR by lia.
  zstep. zstep.
  apply evt_done. unfold sto_retB. exn_16. exists m'.
  split; [reflexivity|]. split; [split; [exact HA| split; [exact MI| split; [exact WM| exact FR]]]|].
  split; [exact PR|]. split; [exact ZS|]. split; [exact DR|]. split; [exact (sto_dinB m' PR)| exact DOUT].
Qed.

(* 1.4 (mmap-port           ): the two `s->bi_used = 8` arms (finish_done at LASTT2, finish_started after the last
   flush_pending) reach EPI with s2 = s + 5944, the store's address, so their epilogue state leaves s2 free. *)
Definition KEPI2 (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (w : word) (X : deflate_state) : Prop :=
  forall (x1 x11 x12 x13 x18 x20 x21 x22 x25 x26 x27 w18 : word) (F : bvmap 5 word) (fc : fcsr0)
         (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    DI Σ c X m' ->
    evt bosegs Q (MS (mkR x1 fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_As L + 152)) w x11 x12 x13 y14 y15 y16 y17
                         w18 x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 y28 y29 y30 y31)
                    F (wz STB_EPI) fc None m' (seg_rom bosegs)).

Lemma sto_epiB2 : forall Σ c (dF : deflate_state) (w : word), KEPI2 Σ c (sto_retB Σ c dF w) w dF.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros Σ c dF w. unfold KEPI2. cbv delta [fbw]. intros until m'. intros DI0. unfold STB_EPI.
  pose proof ctx_geomB as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & _ & FR & ENV & PR & WM & ZS).
  destruct ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZSH FRS LB].
  pose proof (rw_cells_app_r' m' _ (stoB_spills L wsG hsG lbG flush ai0 j0) _ FR) as FRS'. rewrite stoB_spills_size in FRS'. change (Z.of_nat 136) with 136 in FRS'. unfold deflA_saved in FRS'.
  replace (bv_unsigned (r_sp r) + -240 + 136) with (bv_unsigned (r_sp r) + -104) in FRS' by lia.
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -240)) = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  do 13 zstep.
  eapply stk_release in FR; [| exact STK| lia]. rewrite cells_size_app, stoB_spills_size in FR. change (cells_size (deflA_saved r)) with 104%nat in FR.
  replace (bv_unsigned (r_sp r) + -240 + Z.of_nat (136 + 104)) with (bv_unsigned (r_sp r)) in FR by lia.
  zstep. zstep.
  apply evt_done. unfold sto_retB. exn_16. exists m'.
  split; [reflexivity|]. split; [split; [exact HA| split; [exact MI| split; [exact WM| exact FR]]]|].
  split; [exact PR|]. split; [exact ZS|]. split; [exact DR|]. split; [exact (sto_dinB m' PR)| exact DOUT].
Qed.

Lemma kepi_of_kepi2 : forall Σ c Q w X, KEPI2 Σ c Q w X -> KEPI Σ c Q w X.
Proof. intros Σ c Q w X H. unfold KEPI, KG. intros. apply H. assumption. Qed.

Lemma cps_of_evtB : forall Σ PMc (Qc : config -> Prop) ms, mat_stable PMc ->
  evt bosegs (fun ms' => cps bosegs (ASTA RT Σ PMc (eq ms')) Qc) ms -> cps bosegs (ASTA RT Σ PMc (eq ms)) Qc.
Proof using AF. intros Σ PMc Qc ms MST W. exact (cps_of_evtK RT AF Σ PMc Qc ms MST W). Qed.

End CTXB.
End KITB.
Arguments KG : clear implicits.
Arguments KGo : clear implicits.
Arguments KGr : clear implicits.
Arguments KEPI : clear implicits.
Arguments KEPI2 : clear implicits.
Arguments sto_retB : clear implicits.
