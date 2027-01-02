(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5B/GzIA/IB_Reset2R: inflateReset2(strm, wb) on the round trip's both image (RtImageB), at every windowBits the
      harness can make (       ,           , the RT-both carry share; NEW)

    RT-A's inflateInit2_ inlines inflateReset2 (W5A/GzIA/IA_InitR's [ii_w2R] covers it); RT-both's calls it (       ,
    byte-equal to gzio-both's, so IB_Reset2's B walk at windowBits 31 is the template).  [ir2_wR] walks it with the
    round trip's stream at every [IB_InitR.ibr_wb_ok] windowBits: wrap / wbits stored as [ibr_wrap] / [ibr_wbits],
    the window NULL (no free), the frame popped, and its tail call of inflateReset (IB_ResetR).

    B14 combined 1.4 edition (            ,           , DEV;                ,                   ): re-walked over the
    combined 1.4 image (                                             ): inflateReset2 is         (the same 80-byte
    frame, 9 saves), its windowBits split ends at the state's UBSan check        ; the window is at A + 88 (1.3.1:
    A + 72) and NULL (the memset zeroed it), so no free; NEW at 1.4 it stores wrap and reqwrap (A + 16 / A + 20), then
    wbits and reqbits (A + 68 / A + 64) = [ibr_wbits wb]; the frame popped; `j inflateReset` (       ). *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_Reset2.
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

(** IB_Reset2's local arithmetic tactics (Local there), restated *)
Local Ltac ir_br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Local Ltac ir_br_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; ir_br_norm; solve_cond_rec] end.
Local Ltac ir_mode_head := zstep; try (rewrite (ir2_sx32_wz 16180) by lia).
Local Ltac ir_mode_sub := try (rewrite (ir2_swrap32_sub 16180 16180 _ eq_refl) by lia).

(** [K], a branch fact or an equation about [wb], for each windowBits that the harness can make. *)
Local Ltac wb_cases WBC :=
  revert WBC; clear; intros WBC; repeat (destruct WBC as [->|WBC]); try subst;
  vm_compute; intros; first [reflexivity | discriminate | match goal with K : _ = _ -> False |- _ =>
    exact (K eq_refl) end].

Section IRESET2R.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section Mid.
Variables (sp lo S A Sg ng : Z) (gp tp : word).
Variables (ni ai ti no ao to : Z) (p1 p2 : list byte) (jrest : list byte).
Hypothesis LO : lo + 80 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis RS : 0 < S /\ S mod 8 = 0 /\ (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) /\ S + 112 <= lo.
Hypothesis RG : Sg <= S /\ S + 112 <= Sg + ng.
Hypothesis RA : 0 < A /\ A mod 8 = 0 /\ A + 7176 <= lo.
Hypothesis SA : S + 112 <= A \/ A + 7176 <= S.

(** B14 1.4: inflateReset2(strm, wb) from its entry to its tail call of inflateReset, at every windowBits the harness
    can make ([ibr_wb_ok]): wrap / reqwrap := [ibr_wrap wb], wbits / reqbits := [ibr_wbits wb], the window NULL (no
    free), the frame popped.  r2 (                   ): at any allocator words [zal] / [zfr] (IB_InitR.ibr_zpair;
    inflateStateCheck only tests them nonzero) *)
Lemma ir2_wR : forall (Σ : rts RT) (wb zal zfr : Z) (ra t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (v12 v16 v20 v24 v28 v32 v36 v40 v48 v56 v64 v68 v72 v76 v80 v84 v96 v104 v108 v112 v116 v120 v128 v136 v140 v144 v148 v152
       v156 v160 : word)
    F fc (m : mem),
  ibr_zpair zal zfr -> ibr_wb_ok wb ->
  stk bosegs m lo sp -> client_consts m -> mem_inv bosegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (Sg, ng) (rt_live RT Σ) -> In (A, 7176) (rt_live RT Σ) ->
  rw_cells bosegs m S (ibr_strm2 zal zfr ni ai ti no ao to p1 p2 A jrest) ->
  rw_cells bosegs m A (RtIinitJ14B_cells.ib_cellsA14 (wz S) (wz 16180) v12 v16 v20 v24 v28 v32 v36 v40 v48 v56 v64 v68 v72
                        v76 v80 v84 (wz 0) v96 v104 v108 v112 v116 v120 v128 v136 v140 v144 v148 v152 v156 v160) ->
  evt bosegs (fun ms => exists (m1 : mem) (x5 x6 x7 x12 x13 x14 x15 x16 x17 : word),
      ms = MS (mkR ra (wz sp) gp tp x5 x6 x7 s0 s1 (wz S) (wz (ibr_wbits wb)) x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz IB_IRESET) fc None m1 (seg_rom bosegs)
      /\ munch [(sp - 80, sp); (A, A + 168)] m m1 /\ wmono bosegs m m1 /\ mem_inv bosegs m1 /\ stk bosegs m1 lo sp
      /\ rw_cells bosegs m1 S (ibr_strm2 zal zfr ni ai ti no ao to p1 p2 A jrest)
      /\ rw_cells bosegs m1 A (RtIinitJ14B_cells.ib_cellsA14 (wz S) (wz 16180) v12 (wz (ibr_wrap wb)) (wz (ibr_wrap wb)) v24 v28
                                v32 v36 v40 v48 v56 (wz (ibr_wbits wb)) (wz (ibr_wbits wb)) v72 v76 v80 v84 (wz 0) v96 v104
                                v108 v112 v116 v120 v128 v136 v140 v144 v148 v152 v156 v160))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wz wb) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz IB_IRESET2) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH RS RG RA SA.
  intros until m. intros ZAF WB STK CC MI HA LOW ING INA CELLS GA.
  unfold ibr_zpair in ZAF. unfold IB_IRESET2, IB_IRESET in *.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RG as (RG1 & RG2).
  pose proof RA as (RA1 & RA2 & RA3).
  pose proof STK as (STa & STb & _).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range A ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU80 : bv_unsigned (wz (sp + -80)) = sp + -80) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(sp - 80, sp); (A, A + 168)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  assert (AM : forall m', munch [(sp - 80, sp); (A, A + 168)] m m' -> wmono bosegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold ibr_strm2, zs_pub in CELLS. cbn [app] in CELLS.
  unfold RtIinitJ14B_cells.ib_cellsA14 in GA.
  assert (WBC : wb = 0 \/ wb = 9 \/ wb = 10 \/ wb = 11 \/ wb = 12 \/ wb = 13 \/ wb = 14 \/ wb = 15
             \/ wb = -15 \/ wb = -14 \/ wb = -13 \/ wb = -12 \/ wb = -11 \/ wb = -10 \/ wb = -9 \/ wb = 16
             \/ wb = 25 \/ wb = 26 \/ wb = 27 \/ wb = 28 \/ wb = 29 \/ wb = 30 \/ wb = 31 \/ wb = 32
             \/ wb = 41 \/ wb = 42 \/ wb = 43 \/ wb = 44 \/ wb = 45 \/ wb = 46 \/ wb = 47) by (unfold ibr_wb_ok in WB; lia).
  clear WB.
  carve_frame 80%nat STK.
  apply (rw_cells_split_CB bosegs _ _ [] 80 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  (* the frame; strm NULL; UBSan: strm aligned *)
  zstep. do 9 zstep.
  zstep; try brF.
  zstep. zstep; try ubrF.
  (* the shadow base *)
  zstep. zstep. clear G1. zstep.
  (* inflateStateCheck: zalloc, zfree, state, (UBSan) the state aligned, state->strm, mode *)
  zstep. ck3. sl. zstep. zstep; try brF.
  zstep. ck3. sl. zstep. zstep; try brF.
  zstep. ck3. sl. zstep. zstep; try brF.
  zstep. zstep; try ubrF.
  ck3. sl. zstep. zstep; try brF.
  zstep. ck3. sl.
  ir_mode_head. zstep. zstep. zstep. ir_mode_sub. zstep. zstep. ir_br_false.
  (* the state again (its shadow, then the load) *)
  zstep. sl.
  zstep.
  (* where the windowBits cases join, inflateReset2 + 0x128: wbits in a1, wrap in s4 *)
  match goal with |- evt _ ?P (MS _ ?F0 _ ?fc0 _ ?m0 _) =>
    assert (JN : forall a1' a3' a4' s4' : word, a1' = wz (ibr_wbits wb) -> s4' = wz (ibr_wrap wb) ->
      evt bosegs P (MS (mkR ra (wz (sp + -80)) gp tp t0 t1 t2 s0 s1 (wz S) a1' (wz (S + 72)) a3' a4'
        (wz (Z.shiftr (S + 72) 3 + SHB))
                          (wz (Z.shiftr (S + 56) 3 + SHB)) (wz 32) (wz SHB) (wz A) s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                            t6)
                      F0 (wz (symaddr (Symbols.AsanUbsan.s_inflateReset2 + 0x128)%Z)) fc0 None m0 (seg_rom bosegs)))
  end.
  { intros a1' a3' a4' s4' -> ->.
    (* UBSan: the state non-NULL and aligned *)
    zstep; try brF.
    zstep; zstep; try ubrF.
    (* the window (A + 88) is NULL: beqz taken to         *)
    zstep; ck3; sl; zstep; zstep; zstep; try brT.
    (* B14 1.4: wrap (A + 16), reqwrap (A + 20), wbits (A + 68), reqbits (A + 64) *)
    zstep; ck3; sl; zs.
    zstep; ck3; sl; zs.
    ck3; sl; zs.
    zstep; ck3; sl; zs.
    (* the frame popped, inflateReset's tail call *)
    do 9 lstep; lstep.
    release_frame FR STK sp.
    lstep.
    apply evt_done; exn_10; split; [reflexivity|].
    split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [exact STK|].
    split; [unfold ibr_strm2, zs_pub; cbn [app]; exact CELLS|].
    unfold RtIinitJ14B_cells.ib_cellsA14; first [exact GA | close_cells GA]. }
  zstep. if_cases KN.
  - (* raw deflate: windowBits -15 .. -9 *)
    zstep. zstep. if_cases K; [exfalso; revert KN K; wb_cases WBC|]. clear K.
    do 5 zstep. if_cases K; [exfalso; revert KN K; wb_cases WBC|]. clear K.
    apply JN; apply bv_eq; revert KN; wb_cases WBC.
  - do 3 zstep. if_cases K; [exfalso; revert KN K; wb_cases WBC|]. clear K.
    do 3 zstep. if_cases KZ.
    + do 3 zstep. if_cases K; [exfalso; revert KN KZ K; wb_cases WBC|]. clear K.
      apply JN; apply bv_eq; revert KN; wb_cases WBC.
    + zstep. apply JN; apply bv_eq; revert KN KZ; wb_cases WBC.
Qed.
End Mid.
End IRESET2R.
