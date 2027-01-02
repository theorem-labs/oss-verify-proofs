(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzIA.IA_ResetR: inflateReset(strm) on the round trip's ASan image (RtImageA), as inflateInit2_(strm, wb) calls
      it (       ,           , AX (a) iinit; NEW)

    inflateReset (       , the same code as gzio's        ) with the round trip's stream (zalloc / zfree = rt_zalloc /
    rt_zfree) and any wrap / wbits inflateReset2 stored.  GzIA/IA_Reset's walks, carried, with two changes:
    - [ir_w1R]: the stream's zalloc / zfree words are rt_zalloc / rt_zfree, and the state's wrap / wbits cells are any
      words (inflateReset reads neither before memset);
    - [ir_w2R]: wrap in {0, 5, 6, 7}: wrap 0 skips the adler store ([beqz] at         to        ), else
      adler := wrap & 1.

    ASan 1.4 edition (            ,           ; a14/img14-asan-ireset-9dd48.dis): inflateReset is         with a
    144-byte frame (13 saves: ra, s0 .. s11).  NEW at 1.4, after inflateStateCheck: wbits (A + 68) is compared with
    reqbits (A + 64) and the window freed when they differ (not taken here: inflateInit2_ just stored both), then
    wrap (A + 16) := reqwrap (A + 20); wsize / whave / wnext are A + 72 / 76 / 80.  The inlined inflateResetKeep
    stores total (A + 48), total_in (S + 16) and, NEW, data_type (S + 88, 4 bytes) before __asan_memset(S + 40, 0, 16)
    (return        ); after it the tail has 1.3.1's shape at the 1.4 offsets (mode 8, last 12, havedict 24, flags 28,
    dmax 32, head 56, hold 96, bits 104, next / distcode / lencode 160 / 128 / 120 := A + 1384, sane / back at
    A + 7160 / 7164).  The state is the one inflateInit2_ leaves (every byte from A + 8 known: [iar_head_2] and a
    zero tail), so the walks state it concretely.  The 1.3.1 lemmas [ir_w1R] / [ir_w2R] are replaced by their 1.4
    forms under the same names.
    r2 (                   ): the stream cells (iar_strm2s / 2k / 3_14 / 4_14) and both segments are generic in the
    allocator words (zal, zfr) under IA_InitR.iar_zpair (inflateStateCheck only tests them nonzero), so the round
    trip's rt_zalloc pair and inflateInit_'s zcalloc pair (ZL2W/RtIinitJd) share them. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.P.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.P.Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dresetA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzWA.WA_DInit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzIA.IA_Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzIA.IA_Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzIA.IA_Reset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzIA.IA_InitR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtIinitJ14_cells.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | ia_solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

(** IA_Reset's [ir_strm3] / [ir_strm4] with the round trip's zalloc / zfree; after the adler step the adler cell is
    [iar_adler wr jad]: unchanged at wrap 0, else wrap & 1 *)
Definition iar_strm3 (ni ai no ao : Z) (p1 p2 : list byte) (A : Z) (jdt jad jrs : list byte) : list cell :=
  zs_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz IAR_ZALLOC); C8 (wz IAR_ZFREE); C8 (wz 0); CB 8 jdt; CB 8 jad; CB 8 jrs].
Definition iar_adler (wr : Z) (jad : list byte) : cell := if wr =? 0 then CB 8 jad else C8 (wz (Z.land wr 1)).
Definition iar_strm4 (ni ai no ao : Z) (p1 p2 : list byte) (A : Z) (wr : Z) (jdt jad jrs : list byte) : list cell :=
  zs_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz IAR_ZALLOC); C8 (wz IAR_ZFREE); C8 (wz 0); CB 8 jdt; iar_adler wr jad; CB 8 jrs].

Local Ltac ir_br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Local Ltac ir_br_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; ir_br_norm; solve_cond_rec] end.
Local Ltac ir_mode_head := zstep; try (rewrite (ir_sx32_wz 16180) by lia).
Local Ltac ir_mode_sub := try (rewrite (ir_swrap32_sub 16180 16180 _ eq_refl) by lia).

(** ASan 1.4: inflateReset's entry, and the return address of its __asan_memset(S + 40, 0, 16) *)
Definition IAR_IRESET_RA1_14 : Z := (symaddr (Symbols.Asan.s_inflateReset + 0x2f4)%Z).

(** ASan 1.4: inflateReset's 144-byte frame: 40 unused bytes, then s11 at 40 .. s0 at 128, ra at 136 *)
Definition ir_saved14 (j : list byte) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [CB 40 j; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** ASan 1.4: the stream's last 24 bytes (from S + 88) cut 4 / 4 / 8 / 8, since 1.4's inflateResetKeep stores
    data_type (4 bytes at S + 88): before the stores, after them (total_in 0, data_type 0), after the memset
    (total_out and msg 0), and after the adler step *)
(** r2: generic in the allocator words [zal] / [zfr] (IA_InitR's iar_zpair; RtIinitJ and RtIinitJd share these) *)
Definition iar_strm2s (zal zfr : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (A : Z) (jdt0 jdt jad jrs : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz zal); C8 (wz zfr); C8 (wz 0); CB 4 jdt0; CB 4 jdt; CB 8 jad; CB 8 jrs].
Definition iar_strm2k (zal zfr : Z) (ni ai no ao to : Z) (p1 p2 : list byte) (A : Z) (jdt jad jrs : list byte) : list cell :=
  zs_pub ni ai 0 no ao to p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz zal); C8 (wz zfr); C8 (wz 0); C4 (wz 0); CB 4 jdt; CB 8 jad; CB 8 jrs].
Definition iar_strm3_14 (zal zfr : Z) (ni ai no ao : Z) (p1 p2 : list byte) (A : Z) (jdt jad jrs : list byte) : list cell :=
  zs_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz zal); C8 (wz zfr); C8 (wz 0); C4 (wz 0); CB 4 jdt; CB 8 jad; CB 8 jrs].
Definition iar_strm4_14 (zal zfr : Z) (ni ai no ao : Z) (p1 p2 : list byte) (A : Z) (wr : Z) (jdt jad jrs : list byte) : list cell :=
  zs_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz zal); C8 (wz zfr); C8 (wz 0); C4 (wz 0); CB 4 jdt; iar_adler wr jad; CB 8 jrs].

(** the stream's last 24 bytes cut 4 / 4 / 8 / 8 (IA_InitT's ii_split24 at 1.4's cut) *)
Lemma iar_split24_4488 : forall (m : mem) S pre jrest, rw_cells asegs m S (pre ++ [CB 24 jrest]) ->
  exists a b c d, rw_cells asegs m S (pre ++ [CB 4 a; CB 4 b; CB 8 c; CB 8 d]).
Proof.
  intros m S pre jrest H. apply (rw_cells_split_CB asegs m S pre 24 jrest [] [4; 4; 8; 8]%nat) in H; [| reflexivity].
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

(** ASan 1.4: inflateReset's entry to its __asan_memset(S + 40, 0, 16) (return        ), on the state inflateInit2_
    leaves (mode HEAD, wrap = reqwrap = [wr], wbits = reqbits = [wbt]): inflateStateCheck; wbits = reqbits, so the
    window is kept; wrap := reqwrap; wsize / whave / wnext := 0; inflateResetKeep's inflateStateCheck; total := 0,
    total_in := 0, data_type := 0 *)
Lemma ir_w1R : forall (Σ : rts RT) (wr wbt zal zfr : Z) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (v12 v24 v28 v32 v36 v40 v48 v56 v72 v76 v80 v84 v88 v96 v104 v108 v112 v116 v120 v128 v136 v140 v144 v148 v152 v156 v160 : word)
    (jdt0 jdt jad jrs : list byte) F fc (m : mem),
  iar_zpair zal zfr ->
  0 <= wr < 2^31 -> 0 <= wbt < 2^31 ->
  stk asegs m lo sp -> client_consts m -> mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (Sg, ng) (rt_live RT Σ) -> In (A, 7176) (rt_live RT Σ) ->
  rw_cells asegs m S (iar_strm2s zal zfr ni ai ti no ao to p1 p2 A jdt0 jdt jad jrs) ->
  rw_cells asegs m A (RtIinitJ14_cells.ia_cellsA14 (wz S) (wz 16180) v12 (wz wr) (wz wr) v24 v28 v32 v36 v40 v48 v56
                        (wz wbt) (wz wbt) v72 v76 v80 v84 v88 v96 v104 v108 v112 v116 v120 v128 v136 v140 v144 v148 v152
                        v156 v160) ->
  evt asegs (fun ms => exists (m1 : mem) (j : list byte) (x5 x6 x7 x13 x14 x15 x16 x17 x21 x23 x24 x25 x26 x27 : word),
      ms = MS (mkR (wz IAR_IRESET_RA1_14) (wz (sp + -144)) gp tp x5 x6 x7 (wz A) (wz (A + 8)) (wz (S + 40)) (wz 0) (wz 16)
                   x13 x14 x15 x16 x17 (wz (A + 16)) (wz (Z.shiftr (A + 8) 3 + SHB)) (wz S) x21 (wz SHB) x23 x24 x25 x26 x27
                   t3 t4 t5 t6)
              F (wz e_asan_memset) fc None m1 (seg_rom asegs)
      /\ munch [(sp - 144, sp); (S + 16, S + 24); (S + 88, S + 92); (A, A + 168)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
      /\ stk asegs m1 lo (sp + -144) /\ rw_cells asegs m1 (sp + -144) (ir_saved14 j s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells asegs m1 S (iar_strm2k zal zfr ni ai no ao to p1 p2 A jdt jad jrs)
      /\ rw_cells asegs m1 A (RtIinitJ14_cells.ia_cellsA14 (wz S) (wz 16180) v12 (wz wr) (wz wr) v24 v28 v32 v36 v40 (wz 0)
                                v56 (wz wbt) (wz wbt) (wz 0) (wz 0) (wz 0) v84 v88 v96 v104 v108 v112 v116 v120 v128 v136
                                v140 v144 v148 v152 v156 v160))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz IAR_IRESET14) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH RS RG RA SA.
  intros until m. intros ZAF. intros WRR WBR STK CC MI HA LOW ING INA CELLS GA.
  unfold iar_zpair in ZAF. unfold IAR_IRESET14, IAR_IRESET_RA1_14, e_asan_memset, ir_saved14 in *.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RG as (RG1 & RG2).
  pose proof RA as (RA1 & RA2 & RA3).
  pose proof STK as (STa & STb & _).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range A ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EU144 : bv_unsigned (wz (sp + -144)) = sp + -144) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(sp - 144, sp); (S + 16, S + 24); (S + 88, S + 92); (A, A + 168)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(sp - 144, sp); (S + 16, S + 24); (S + 88, S + 92); (A, A + 168)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exists Sg, ng; split; [exact ING| lia]|].
    apply wclient_cons; [intros x Hx; right; right; left; exists Sg, ng; split; [exact ING| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold iar_strm2s, zs_pub in CELLS. cbn [app] in CELLS.
  unfold RtIinitJ14_cells.ia_cellsA14 in GA.
  carve_frame 144%nat STK.
  apply (rw_cells_split_CB asegs _ _ [] 144 _ [] [40; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  (* the frame: add sp; 13 saves *)
  zstep. do 13 zstep.
  (* strm NULL check; the shadow base *)
  zstep. zstep; try brF.
  zstep. zstep. clear G1. zstep.
  (* inflateStateCheck: zalloc, zfree, state, state->strm, mode *)
  zstep. ck3. sl. zstep. zstep; try brF.
  zstep. ck3. sl. zstep. zstep; try brF.
  zstep. ck3. sl. zstep. zstep; try brF.
  ck3. sl. zstep. zstep; try brF.
  zstep. ck3. sl.
  ir_mode_head. zstep. zstep. zstep. ir_mode_sub. zstep. zstep. ir_br_false.
  (* 1.4: the state again; wbits (A + 68) = reqbits (A + 64): beq taken, the window kept *)
  zstep. sl. zstep.
  zstep. ck3. sl.
  zstep. ck3. zstep. sl. zstep. zstep; try brT.
  (*        : wrap := reqwrap *)
  zstep. ck3. sl.
  zstep. ck3. zstep. sl. zs.
  (* wsize, whave, wnext := 0 *)
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  (* inflateResetKeep: inflateStateCheck again *)
  zstep. sl. zstep. zstep; try brF.
  zstep. sl. zstep. zstep; try brF.
  zstep. sl. zstep. zstep; try brF.
  ck3. sl. zstep. zstep; try brF.
  zstep. ck3. sl.
  ir_mode_head. zstep. ir_mode_sub. zstep. zstep. ir_br_false.
  (* total := 0 (A + 48); total_in := 0 (S + 16); data_type := 0 (S + 88, 4 bytes) *)
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zstep. zstep. zs.
  (* __asan_memset(S + 40, 0, 16) *)
  zstep. zstep. zstep. zstep.
  apply evt_done. do 16 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|]. split; [exact FR|].
  split; [unfold iar_strm2k, zs_pub; cbn [app]; close_cells CELLS
         | unfold RtIinitJ14_cells.ia_cellsA14; rewrite (ir_sx32_wz wr) in GA by lia; close_cells GA].
Qed.

(** ASan 1.4: from the memset's return (       ): adler (skipped at wrap 0, else wrap & 1), mode HEAD, last,
    havedict, flags -1, dmax 32768, head, hold, bits, next / distcode / lencode = codes (A + 1384), sane 1, back -1;
    inflateReset returns Z_OK (13 restores) *)
Lemma ir_w2R : forall (Σ : rts RT) (wr zal zfr : Z) (x1 t0 t1 t2 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word)
    (j : list byte) (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) (jdt jad jrs padT : list byte)
    (v0 v8 v12 v20 v24 v28 v32 v36 v40 v48 v56 v64 v68 v72 v76 v80 v84 v88 v96 v104 v108 v112 v116 v120 v128 v136 v140 v144
       v148 v152 v156 v160 : word)
    (v7160 v7164 vwas : word) F fc (m : mem),
  (wr = 0 \/ wr = 5 \/ wr = 6 \/ wr = 7) ->
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (Sg, ng) (rt_live RT Σ) -> In (A, 7176) (rt_live RT Σ) ->
  stk asegs m lo (sp + -144) -> rw_cells asegs m (sp + -144) (ir_saved14 j c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells asegs m S (iar_strm3_14 zal zfr ni ai no ao p1 p2 A jdt jad jrs) ->
  rw_cells asegs m A (RtIinitJ14_cells.ia_cellsA14 v0 v8 v12 (wz wr) v20 v24 v28 v32 v36 v40 v48 v56 v64 v68 v72 v76 v80 v84
                        v88 v96 v104 v108 v112 v116 v120 v128 v136 v140 v144 v148 v152 v156 v160) ->
  rw_cells asegs m (A + 7160) (RtIinitJ14_cells.ia_tailA14 v7160 v7164 vwas padT) ->
  evt asegs (fun ms => exists m' : mem, ia_ret_fc cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) fc m' ms
      /\ munch [(sp - 144, sp); (S + 96, S + 104); (A, A + 168); (A + 7160, A + 7168)] m m' /\ wmono asegs m m'
      /\ mem_inv asegs m' /\ stk asegs m' lo sp
      /\ rw_cells asegs m' S (iar_strm4_14 zal zfr ni ai no ao p1 p2 A wr jdt jad jrs)
      /\ rw_cells asegs m' A (RtIinitJ14_cells.ia_cellsA14 v0 (wz 16180) (wz 0) (wz wr) v20 (wz 0) (wz (-1)) (wz 32768) v36 v40
                                v48 (wz 0) v64 v68 v72 v76 v80 v84 v88 (wz 0) (wz 0) v108 v112 v116 (wz (A + 1384))
                                (wz (A + 1384)) v136 v140 v144 v148 v152 v156 (wz (A + 1384)))
      /\ rw_cells asegs m' (A + 7160) (RtIinitJ14_cells.ia_tailA14 (wz 1) (wz (-1)) vwas padT))
    (MS (mkR x1 (wz (sp + -144)) gp tp t0 t1 t2 (wz A) (wz (A + 8)) x10 x11 x12 x13 x14 x15 x16 x17
             (wz (A + 16)) (wz (Z.shiftr (A + 8) 3 + SHB)) (wz S) x21 (wz SHB) x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (ret_pc (wz IAR_IRESET_RA1_14)) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH RS RG RA SA.
  intros until m. intros WR MI HA LOW ING INA ST FR CELLS GA TL.
  rewrite (ret_pc_even IAR_IRESET_RA1_14) by (unfold IAR_IRESET_RA1_14; lia).
  unfold IAR_IRESET_RA1_14, ir_saved14 in *.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RG as (RG1 & RG2).
  pose proof RA as (RA1 & RA2 & RA3).
  pose proof ST as (STa & STb & _).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range A ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EU144 : bv_unsigned (wz (sp + -144)) = sp + -144) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(sp - 144, sp); (S + 96, S + 104); (A, A + 168); (A + 7160, A + 7168)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(sp - 144, sp); (S + 96, S + 104); (A, A + 168); (A + 7160, A + 7168)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exists Sg, ng; split; [exact ING| lia]|].
    apply wclient_cons; [intros x Hx; right; right; left; exists A, 7176; split; [exact INA| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  unfold iar_strm3_14, zs_pub in CELLS. cbn [app] in CELLS.
  unfold RtIinitJ14_cells.ia_cellsA14 in GA. unfold RtIinitJ14_cells.ia_tailA14 in TL.
  destruct WR as [E|[E|[E|E]]]; subst wr.
  all: zhide.
  (* wrap 0: the adler store is skipped (beqz to        ); wrap 5 / 6 / 7: adler = wrap & 1 *)
  1: ck3; sl; zstep; zstep; try brT.
  2-4: ck3; sl; zstep; zstep; try brF; zstep; ck3; sl; zstep; zs.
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
  (* next, distcode, lencode = codes *)
  all: zstep; ck3; sl; zstep; zstep; zs.
  all: ck3; sl; zs.
  all: zstep; ck3; sl; zstep; zstep; zstep; zs.
  (* sane = 1, back = -1 *)
  all: ck3; sl; zstep; zs.
  all: zstep; ck3; sl; zstep; zstep; zs.
  (* the epilogue: mv a0,a2; 13 restores; add sp; ret *)
  all: zstep; do 13 lstep; lstep.
  all: release_frame FR ST sp.
  all: lstep.
  all: apply evt_done; eexists; split; [unfold ia_ret_fc; do 15 eexists; reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [exact ST|].
  all: split; [unfold iar_strm4_14, iar_adler, zs_pub; cbn [app Z.eqb]; exact CELLS|].
  all: split; [unfold RtIinitJ14_cells.ia_cellsA14; exact GA| unfold RtIinitJ14_cells.ia_tailA14; exact TL].
Qed.
End Mid.
End IRESETR.

