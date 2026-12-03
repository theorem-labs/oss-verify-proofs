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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_kit Z_dview Z_drep Z_dinit_kit Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import ZG_dview ZG_drep ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dresetA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_Kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_Init.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_InitR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_Reset2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtIinitJ14B_cells.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.

(** IB_Reset2's local arithmetic tactics (Local there), restated *)
Local Ltac ir_br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Local Ltac ir_br_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; ir_br_norm; solve_cond_rec] end.
Local Ltac ir_mode_head := zstep; try (rewrite (ir2_sx32_wz 16180) by lia).
Local Ltac ir_mode_sub := try (rewrite (ir2_swrap32_sub 16180 16180 _ eq_refl) by lia).
Local Ltac ibr_at_pc p := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
Local Ltac ibr_go p := repeat (tryif ibr_at_pc p then fail else first [ brT | brF | ubrF | zstep ]).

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
  (* windowBits: one concrete value per case, stepped to the state check at         *)
  destruct WBC as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];
    subst wb.
  all: ibr_go 0xa0588.
  (* UBSan: the state non-NULL and aligned *)
  all: zstep; try brF.
  all: zstep; zstep; try ubrF.
  (* the window (A + 88) is NULL: beqz taken to         *)
  all: zstep; ck3; sl; zstep; zstep; zstep; try brT.
  (* B14 1.4: wrap (A + 16), reqwrap (A + 20), wbits (A + 68), reqbits (A + 64) *)
  all: zstep; ck3; sl; zs.
  all: zstep; ck3; sl; zs.
  all: ck3; sl; zs.
  all: zstep; ck3; sl; zs.
  (* the frame popped, inflateReset's tail call *)
  all: do 9 lstep; lstep.
  all: release_frame FR STK sp.
  all: lstep.
  all: apply evt_done; exn_10; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [exact STK|].
  all: split; [unfold ibr_strm2, zs_pub; cbn [app]; exact CELLS|].
  all: unfold RtIinitJ14B_cells.ib_cellsA14, ibr_wrap, ibr_wbits; cbn -[Z.shiftr Z.land]; first [exact GA | close_cells GA].
Qed.
End Mid.
End IRESET2R.
