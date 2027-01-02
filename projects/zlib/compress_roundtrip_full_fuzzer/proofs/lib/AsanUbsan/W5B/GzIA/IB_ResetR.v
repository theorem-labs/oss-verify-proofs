(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5B/GzIA/IB_ResetR: inflateReset(strm) on the round trip's both image (RtImageB), as inflateReset2(strm, wb)
      tail-calls it (       ,           , the RT-both carry share; NEW: the B twin of        's                   )

    B14 combined 1.4 edition (            ,           , DEV;                ,                   ): the 1.3.1 walk
    re-walked over the combined 1.4 image (                                    ;                          
    inflateReset-14.dis), with the 1.4 state of ZL2W/RtIinitJ14B_cells (the ASan 1.4 IA_ResetR's changes, carried):
    inflateReset is         with a 144-byte frame (13 saves: ra, s0 .. s11).  NEW at 1.4, after inflateStateCheck:
    wbits (A + 68) is compared with reqbits (A + 64) and the window freed when they differ (not taken here:
    inflateReset2 just stored both), then wrap (A + 16) := reqwrap (A + 20); wsize / whave / wnext are A + 72 / 76 /
    80.  The inlined inflateResetKeep stores total (A + 48), total_out (S + 40), total_in (S + 16), msg (S + 48) and,
    NEW, data_type (S + 88, 4 bytes), each by a shadow-checked store (the combined image has no __asan_memset cut, so
    there is still ONE lemma, entry to return); then the 1.3.1 tail at the 1.4 offsets: wrap 0 skips the adler store
    ([beqz] at         to        ), else adler := wrap & 1; mode HEAD, last 0, havedict 0, flags -1, dmax 32768,
    head 0, hold (A + 96) 0, bits (A + 104) 0, next / distcode / lencode (A + 160 / 128 / 120) := A + 1384, sane /
    back (A + 7160 / 7164) := 1 / -1; Z_OK, 13 restores.  The state is the one inflateReset2 leaves (wrap = reqwrap =
    [wr], wbits = reqbits = [wbt]); the window cell is any word (inflateReset reads it only on the not-taken path). *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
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
  Core.P.Z_drep Asan.P.Z_dinit_kit Asan.P.Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview Asan.A.ZG_drep
  Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dresetA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_InitR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_Reset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtIinitJ14B_cells.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation bosegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Notation wz := (Z_to_bv 64).

Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | ib_solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.

Local Ltac ir_br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Local Ltac ir_br_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; ir_br_norm; solve_cond_rec] end.
Local Ltac ir_mode_head := zstep; try (rewrite (ir_sx32_wz 16180) by lia).
Local Ltac ir_mode_sub := try (rewrite (ir_swrap32_sub 16180 16180 _ eq_refl) by lia).
Local Ltac ibr_at_pc p := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.

(** B14 1.4: inflateReset's entry in the combined 1.4 image *)
Definition IBR_IRESET14 : Z := (symaddr Symbols.AsanUbsan.s_inflateReset).

(** B14 1.4: inflateReset's 144-byte frame: 40 unused bytes, then s11 at 40 .. s0 at 128, ra at 136 *)
Definition ibr_saved14 (j : list byte) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [CB 40 j; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** IB_Reset's [ir_strm3] / [ir_strm4] with the round trip's zalloc / zfree; after the adler step the adler cell is
    [ibr_adler wr jad]: unchanged at wrap 0, else wrap & 1 (as W5A/GzIA/IA_ResetR) *)
Definition ibr_strm3 (ni ai ti no ao to : Z) (p1 p2 : list byte) (A : Z) (jdt jad jrs : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz IBR_ZALLOC); C8 (wz IBR_ZFREE); C8 (wz 0); CB 8 jdt; CB 8 jad; CB 8 jrs].
Definition ibr_adler (wr : Z) (jad : list byte) : cell := if wr =? 0 then CB 8 jad else C8 (wz (Z.land wr 1)).
Definition ibr_strm4 (ni ai no ao : Z) (p1 p2 : list byte) (A : Z) (wr : Z) (jdt jad jrs : list byte) : list cell :=
  zs_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz IBR_ZALLOC); C8 (wz IBR_ZFREE); C8 (wz 0); CB 8 jdt; ibr_adler wr jad; CB 8 jrs].

(** B14 1.4: the stream's last 24 bytes (from S + 88) cut 4 / 4 / 8 / 8, since 1.4's inflateResetKeep stores data_type
    (4 bytes at S + 88): before (data_type, its 4 pad bytes, adler, reserved) and after (data_type 0, the adler step) *)
(** r2 (                              , as ASan 1.4's IA_ResetR r2): both at any allocator words [zal] / [zfr]
    (IB_InitR.ibr_zpair), so inflateInit2_ (the rt pair) and B's inflateInit_ (zcalloc) share [ir_wR] *)
Definition ibr_strm3_14 (zal zfr : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (A : Z) (jdt0 jdt jad jrs : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz zal); C8 (wz zfr); C8 (wz 0); CB 4 jdt0; CB 4 jdt; CB 8 jad; CB 8 jrs].
Definition ibr_strm4_14 (zal zfr : Z) (ni ai no ao : Z) (p1 p2 : list byte) (A : Z) (wr : Z) (jdt jad jrs : list byte) : list cell :=
  zs_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz zal); C8 (wz zfr); C8 (wz 0); C4 (wz 0); CB 4 jdt; ibr_adler wr jad; CB 8 jrs].

(** the stream's last 24 bytes cut 4 / 4 / 8 / 8 *)
Lemma ibr_split24_4488 : forall (m : mem) S pre jrest, rw_cells bosegs m S (pre ++ [CB 24 jrest]) ->
  exists a b c d, rw_cells bosegs m S (pre ++ [CB 4 a; CB 4 b; CB 8 c; CB 8 d]).
Proof.
  intros m S pre jrest H. apply (rw_cells_split_CB bosegs m S pre 24 jrest [] [4; 4; 8; 8]%nat) in H; [| reflexivity].
  cbn [mk_CB_cells app] in H. do 4 eexists. exact H.
Qed.

Section IRESETR.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section Mid.
Variables (sp lo S A Sg ng : Z) (gp tp : word).
Variables (ni ai ti no ao to : Z) (p1 p2 : list byte).
Hypothesis LO : lo + 144 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis RS : 0 < S /\ S mod 8 = 0 /\ (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) /\ S + 112 <= lo.
Hypothesis RG : Sg <= S /\ S + 112 <= Sg + ng.
Hypothesis RA : 0 < A /\ A mod 8 = 0 /\ A + 7176 <= lo.
Hypothesis SA : S + 112 <= A \/ A + 7176 <= S.

(** B14 1.4: inflateReset(strm) with the round trip's stream, as inflateReset2(strm, wb) tail-calls it: wrap = reqwrap
    = [wr] in {0, 5, 6, 7} (what [ibr_wrap] makes of an [ibr_wb_ok] windowBits), wbits = reqbits = [wbt]; the window
    cell is any word; wrap 0 skips the adler store ([beqz] at         to        ), else adler := wrap & 1 *)
Lemma ir_wR : forall (Σ : rts RT) (wr wbt zal zfr : Z) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (jdt0 jdt jad jrs padT : list byte)
    (v12 v24 v28 v32 v36 v40 v48 v56 v72 v76 v80 v84 v88 v96 v104 v108 v112 v116 v120 v128 v136 v140 v144 v148 v152 v156 v160 : word)
    (v7160 v7164 vwas : word) F fc (m : mem),
  ibr_zpair zal zfr -> (wr = 0 \/ wr = 5 \/ wr = 6 \/ wr = 7) -> 0 <= wbt < 2^31 ->
  stk bosegs m lo sp -> client_consts m -> mem_inv bosegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (Sg, ng) (rt_live RT Σ) -> In (A, 7176) (rt_live RT Σ) ->
  rw_cells bosegs m S (ibr_strm3_14 zal zfr ni ai ti no ao to p1 p2 A jdt0 jdt jad jrs) ->
  rw_cells bosegs m A (RtIinitJ14B_cells.ib_cellsA14 (wz S) (wz 16180) v12 (wz wr) (wz wr) v24 v28 v32 v36 v40 v48 v56
                        (wz wbt) (wz wbt) v72 v76 v80 v84 v88 v96 v104 v108 v112 v116 v120 v128 v136 v140 v144 v148 v152
                        v156 v160) ->
  rw_cells bosegs m (A + 7160) (RtIinitJ14B_cells.ib_tailA14 v7160 v7164 vwas padT) ->
  evt bosegs (fun ms => exists m' : mem, ib_ret_fc ra (wz sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 0) fc m' ms
      /\ munch [(sp - 144, sp); (S, S + 112); (A, A + 168); (A + 7160, A + 7168)] m m' /\ wmono bosegs m m'
      /\ mem_inv bosegs m' /\ stk bosegs m' lo sp
      /\ rw_cells bosegs m' S (ibr_strm4_14 zal zfr ni ai no ao p1 p2 A wr jdt jad jrs)
      /\ rw_cells bosegs m' A (RtIinitJ14B_cells.ib_cellsA14 (wz S) (wz 16180) (wz 0) (wz wr) (wz wr) (wz 0) (wz (-1))
                                (wz 32768) v36 v40 (wz 0) (wz 0) (wz wbt) (wz wbt) (wz 0) (wz 0) (wz 0) v84 v88 (wz 0)
                                (wz 0) v108 v112 v116 (wz (A + 1384)) (wz (A + 1384)) v136 v140 v144 v148 v152 v156
                                (wz (A + 1384)))
      /\ rw_cells bosegs m' (A + 7160) (RtIinitJ14B_cells.ib_tailA14 (wz 1) (wz (-1)) vwas padT))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz IBR_IRESET14) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH RS RG RA SA.
  intros until m. intros ZAF WR WBR STK CC MI HA LOW ING INA CELLS GA TL.
  unfold ibr_zpair in ZAF. unfold IBR_IRESET14 in *.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RG as (RG1 & RG2).
  pose proof RA as (RA1 & RA2 & RA3).
  pose proof STK as (STa & STb & _).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range A ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EU144 : bv_unsigned (wz (sp + -144)) = sp + -144) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(sp - 144, sp); (S, S + 112); (A, A + 168); (A + 7160, A + 7168)] m) as MU.
  pose proof (wmono_refl bosegs m) as WM.
  assert (AM : forall m', munch [(sp - 144, sp); (S, S + 112); (A, A + 168); (A + 7160, A + 7168)] m m' -> wmono bosegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exists Sg, ng; split; [exact ING| lia]|].
    apply wclient_cons; [intros x Hx; right; right; left; exists A, 7176; split; [exact INA| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold ibr_strm3_14, zs_pub in CELLS. cbn [app] in CELLS.
  unfold RtIinitJ14B_cells.ib_cellsA14 in GA. unfold RtIinitJ14B_cells.ib_tailA14 in TL.
  destruct WR as [E|[E|[E|E]]]; subst wr.
  all: carve_frame 144%nat STK.
  all: apply (rw_cells_split_CB bosegs _ _ [] 144 _ [] [40; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  all: cbn [mk_CB_cells app] in FR.
  all: zhide.
  (* the frame: add sp; 13 saves; li s0,-2 *)
  all: zstep; do 13 zstep; zstep.
  (* strm NULL; UBSan: strm aligned *)
  all: zstep; try brF.
  all: zstep; zstep; try ubrF.
  (* the shadow base *)
  all: zstep; zstep; clear G1; zstep.
  (* inflateStateCheck: zalloc, zfree, state, (UBSan) the state aligned, state->strm (bne not taken), mode *)
  all: zstep; ck3; sl; zstep; zstep; try brF.
  all: zstep; ck3; sl; zstep; zstep; try brF.
  all: zstep; ck3; sl; zstep; zstep; try brF.
  all: zstep; zstep; try ubrF.
  all: ck3; sl; zstep; zstep; try brF.
  all: zstep; ck3; sl.
  all: ir_mode_head; zstep; zstep; zstep; ir_mode_sub; zstep; zstep; ir_br_false.
  (* the state again (UBSan: non-NULL, aligned) *)
  all: zstep; sl.
  all: zstep; zstep; try brF.
  all: zstep; zstep; try ubrF.
  (* 1.4: wbits (A + 68) = reqbits (A + 64): beq taken to        , the window kept *)
  all: zstep; ck3; sl.
  all: zstep; ck3; zstep; sl; zstep; zstep; try brT.
  (* 1.4: wrap := reqwrap *)
  all: zstep; ck3; sl.
  all: zstep; ck3; zstep; sl; zs.
  (* the stored wrap is the sign-extended reqwrap: back to [wz wr] (wr is 0 / 5 / 6 / 7 here) *)
  all: rewrite ?(ir_sx32_wz 0 ltac:(lia)), ?(ir_sx32_wz 5 ltac:(lia)), ?(ir_sx32_wz 6 ltac:(lia)),
         ?(ir_sx32_wz 7 ltac:(lia)) in GA.
  (* wsize, whave, wnext := 0 *)
  all: zstep; ck3; sl; zs.
  all: zstep; ck3; sl; zs.
  all: zstep; ck3; sl; zs.
  (* inflateResetKeep: inflateStateCheck again (zalloc, zfree, state, aligned, state->strm, mode) *)
  all: zstep; sl; zstep; zstep; try brF.
  all: zstep; sl; zstep; zstep; try brF.
  all: zstep; sl; zstep; zstep; try brF.
  all: zstep; zstep; try ubrF.
  all: ck3; sl; zstep; zstep; try brF.
  all: zstep; ck3; sl.
  all: ir_mode_head; zstep; ir_mode_sub; zstep; zstep; ir_br_false.
  (* total (A + 48), total_out (S + 40), total_in (S + 16), msg (S + 48) := 0; 1.4: data_type (S + 88, 4 bytes) := 0 *)
  all: zstep; ck3; sl; zs.
  all: zstep; ck3; sl; zs.
  all: zstep; ck3; sl; zs.
  all: zstep; ck3; sl; zs.
  all: zstep; ck3; sl; zs.
  (* wrap: 0 skips the adler store (to        ), 5 / 6 / 7 store adler = wrap & 1 *)
  all: zstep; ck3; sl; zstep; zstep; first [brT | brF].
  all: tryif ibr_at_pc (symaddr (Symbols.AsanUbsan.s_inflateReset + 0x36c)) then idtac else (zstep; ck3; sl; zstep; zs).
  (* mode = HEAD, last = 0 *)
  all: zstep; sl; zstep; zstep; zstep; zs.
  all: ck3; sl; zs.
  (* havedict = 0 *)
  all: zstep; ck3; sl; zs.
  (* flags = -1 *)
  all: zstep; ck3; sl; zstep; zstep; zs.
  (* dmax = 32768 *)
  all: ck3; sl; zstep; zstep; zs.
  (* head = NULL, hold = 0, bits = 0 *)
  all: ck3; sl; zs.
  all: zstep; ck3; sl; zs.
  all: zstep; ck3; sl; zs.
  (* next, distcode, lencode = codes (A + 1384) *)
  all: zstep; ck3; sl; zstep; zstep; zs.
  all: ck3; sl; zs.
  all: zstep; ck3; sl; zstep; zstep; zstep; zs.
  (* sane = 1; back = -1 (and Z_OK into s0) *)
  all: ck3; sl; zstep; zs.
  all: zstep; ck3; sl; zstep; zstep; zs.
  (* the epilogue: mv a0,s0; 13 restores; add sp; ret *)
  all: zstep; do 13 lstep; lstep.
  all: release_frame FR STK sp.
  all: lstep.
  all: apply evt_done; eexists; split; [unfold ib_ret_fc; exn_15; reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [exact STK|].
  all: split; [unfold ibr_strm4_14, ibr_adler, zs_pub; cbn [app Z.eqb]; first [exact CELLS | close_cells CELLS]|].
  all: split; [unfold RtIinitJ14B_cells.ib_cellsA14; first [exact GA | close_cells GA]
              | unfold RtIinitJ14B_cells.ib_tailA14; first [exact TL | close_cells TL]].
Qed.
End Mid.
End IRESETR.
