(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5B/GzIA/IB_EndR: inflateEnd on the round trip's both image (RtImageB), zfree = rt_zfree (       ,           ,
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* [B14]                         DEV d1 (          s1, the B inflateEnd chain): the state's window pointer is at state + 88 at 1.4 (1.3.1: + 72), as the ASan 1.4 IA_EndR / IA_EndRF and B RtIendJB state it; B 1.4 inflateEnd loads it at         (`add a1,a1,88`). *)
      the RT-both carry share; NEW: the B twin of        's                 )

    The round trip's stream has zalloc / zfree = rt_zalloc / rt_zfree (RtImageB         /        ).  rt_zfree is
    [mv a0,a1; j free], the same two instructions as zcfree (       ), so the walks are IB_End's (the window-NULL arm)
    and B/Zc_iendA's window arm ([iend_ww]) over IA_EndR's stream form [ibr_strmF], with every statement and
    composition IA_EndR's at B.  Two B facts differ from A: inflateEnd's frame saves s0..s5 and ra only (IB_End's
    [ie_saved], s6 untouched), and the window free returns to the state's free block itself (       ), so
    [iend_w2WR] takes no step. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5B.SliaPin.S_P_Z_dkit.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzI.GiReset2 Asan.GzI.GiEnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_Rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_InitR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_End.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5B.SliaPin.S_P_Z_dkit.slia_P_Z_dkit. (* slia pin (
  applier): winner P/Z_dkit.v *)
Local Notation bosegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | ib_solve_load_shz ].
Local Notation wz := (Z_to_bv 64).

(** IB_End's local branch tactics (Local there), restated *)
Local Ltac ieR_br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Local Ltac ieR_br_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; ieR_br_norm; solve_cond_rec] end.
Local Ltac ieR_br_true := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true; [cbv iota| symmetry; ieR_br_norm; solve_cond_rec] end.

(** RT-both's inflateEnd (       , B/Zc_iendA's addresses): the window's free block, and the return from it, which at
    B is the state's free block itself (IB_End.IB_IEND_ST) *)
Definition IBR_IEND_WIN : Z := 0xa7b34.
Definition IBR_IEND_RA1 : Z := 0xa7b58.

(** the stream's 112 bytes, any msg / data_type / adler / reserved, its state pointer [stp] (IA_EndR's [iar_strmF] at
    RtImageB's rt_zalloc / rt_zfree) *)
Definition ibr_strmF (ni ai ti no ao to : Z) (p1 p2 : list byte) (msgp stp : Z) (jdt : list byte) (adl : Z)
    (jrs : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2
  ++ [C8 (wz msgp); C8 (wz stp); C8 (wz IBR_ZALLOC); C8 (wz IBR_ZFREE); C8 (wz 0); CB 8 jdt; C8 (wz adl); CB 8 jrs].

Section StmtWR.
Variable RT : rt_sig.

(** inflateEnd(strm) on a stream whose state at [As] holds a window at [Aw] (cells only: the stream's 112 bytes, the
    state's strm / mode / window fields), the stream inside the live chunk [(Sg, ng)]; the window's chunk is the
    runtime's live chunk at the head, the state's next (inflate allocated the window last), [base] the rest. Both
    frees (window, then state); Z_OK; the stream's private 64 bytes changed (state := NULL), nothing else of the
    client's. *)
Definition inflateEnd_cpsWR : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S As Aw nw Sg ng md msgp adl : Z) (base : list (Z * Z)) (ni ai ti no ao to : Z)
         (p1 p2 jdt jrs : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> tp = wz TP_A ->
  rw_cells bosegs m S (ibr_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs) ->
  rw_cells bosegs m As [C8 (wz S); C4 (wz md)] -> rw_cells bosegs m (As + 88) [C8 (wz Aw)] -> 16180 <= md <= 16211 ->
  rt_live RT Σ = (Aw, nw) :: (As, 7176) :: base -> As mod 8 = 0 -> 0 <= nw ->
  In (Sg, ng) base -> Sg <= S -> S + 112 <= Sg + ng -> S mod 8 = 0 ->
  ART RT Σ m -> mem_inv bosegs m -> stk bosegs m lo (bv_unsigned sp) -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  lo + 64 + RT_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 ->
  cps bosegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc IB_INFLATE_END m)))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) fc m' ms
         /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp base (rt_frames RT Σ) (bv_unsigned sp) [(S, S + 112)] m m'
         /\ (exists j : list byte, rw_cells bosegs m' S (zs_pub ni ai ti no ao to p1 p2 ++ [CB 64 j]))) c
       /\ rt_live RT Σ' = base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ <= rt_credit RT Σ').
End StmtWR.

Section IENDWR.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
Hypothesis FREE : free_contract RT.

Section Mid.
Variables (sp lo S As Aw nw Sg ng md msgp adl : Z) (gp tp s6 s7 s8 s9 s10 s11 : word).
Variables (ni ai ti no ao to : Z) (p1 p2 jdt jrs : list byte).
Hypothesis LO : lo + 64 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis RS : 0 < S /\ S mod 8 = 0 /\ (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) /\ S + 112 <= lo.
Hypothesis RA : 0 < As /\ As mod 8 = 0 /\ As + 7176 <= lo.
Hypothesis RW : 0 < Aw /\ 0 <= nw /\ Aw + nw <= lo.
Hypothesis SA : S + 112 <= As \/ As + 7176 <= S.
Hypothesis RG : Sg <= S /\ S + 112 <= Sg + ng.
Hypothesis MD : 16180 <= md <= 16211.

(** entry to the check of state->window, which is not NULL: on to the window's free block (IB_End's [iend_w1B] run
    over any mode, the last branch not taken, as B/Zc_iendA's [iend_w1] window arm) *)
Lemma iend_w1WR : forall (Σ : rts RT) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word) F fc (m : mem),
  stk bosegs m lo sp -> client_consts m -> mem_inv bosegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (As, 7176) (rt_live RT Σ) -> In (Sg, ng) (rt_live RT Σ) ->
  rw_cells bosegs m S (ibr_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs) ->
  rw_cells bosegs m As [C8 (wz S); C4 (wz md)] -> rw_cells bosegs m (As + 88) [C8 (wz Aw)] ->
  evt bosegs (fun ms => exists (m1 : mem) (x12 x13 : word) (j : list byte),
      ms = MS (IR sp S gp tp s6 s7 s8 s9 s10 s11 ra t0 t1 t2 (wz S) (wz Aw) x12 x13 a4 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6)
              F (wz IBR_IEND_WIN) fc None m1 (seg_rom bosegs)
      /\ munch [(sp - 64, sp)] m m1 /\ wmono bosegs m m1 /\ mem_inv bosegs m1 /\ stk bosegs m1 lo (sp + -64)
      /\ rw_cells bosegs m1 (sp + -64) (ie_saved j s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells bosegs m1 S (ibr_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs)
      /\ rw_cells bosegs m1 As [C8 (wz S); C4 (wz md)] /\ rw_cells bosegs m1 (As + 88) [C8 (wz Aw)])
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz IB_INFLATE_END) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH RS RA RW SA RG MD.
  intros until m. intros ST CC MI HA LOW INs ING CELLS GA GW. unfold IB_INFLATE_END, IBR_IEND_WIN, IR, ie_saved.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RA as (RA1 & RA2 & RA3). pose proof RG as (RG1 & RG2).
  pose proof RW as (RW1 & RW2 & RW3).
  pose proof ST as (STa & STb & _).
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
  assert (EUW : bv_unsigned (wz Aw) = Aw) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range As ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  assert (AM : forall m', munch [(sp - 64, sp)] m m' -> wmono bosegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold ibr_strmF, zs_pub in CELLS. cbn [app] in CELLS. unfold IBR_ZALLOC, IBR_ZFREE, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry in CELLS.
  carve_frame 64%nat ST.
  apply (rw_cells_split_CB bosegs _ _ [] 64 _ [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.

  (* the frame; strm NULL; UBSan: strm aligned *)
  do 8 lstep. lstep. lstep. if_false.
  zstep. zstep; try ubrF.

  lstep. lstep. clear G1. lstep.

  (* inflateStateCheck: zalloc, zfree, state, (UBSan) the state aligned, state->strm, mode *)
  xsteps_to 0xa7a68. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa7a84. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa7aa0. zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. zstep; try ubrF.

  xsteps_to 0xa7ac0. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa7adc. zstep. zstep. if_false. zstep. try (rewrite (ie_sx32_wz md) by lia).
  zstep. zstep. zstep. try (rewrite (ie_swrap32_sub md 16180 _ eq_refl) by lia). zstep. zstep. ieR_br_false.

  (* the state again (UBSan: non-NULL, aligned); window not NULL *)
  zstep. zstep. if_false. zstep.
  zstep. if_false. zstep. zstep; try ubrF.
  xsteps_to 0xa7b20. zstep. zstep. if_false. zstep. zstep.
  zstep. ieR_br_false.
  apply evt_done. eexists. eexists (wz 0), (wz 32), _. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
  split; [| split; [exact GA| exact GW]].
  unfold ibr_strmF, zs_pub. cbn [app]. unfold IBR_ZALLOC, IBR_ZFREE, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry. exact CELLS.
Qed.

(** entry to the check of state->window, which is NULL: on to the state's free ([iend_w1WR]'s run, the last branch
    taken; IB_End's [iend_w1B] over any mode and msg) *)
Lemma iend_w1W0R : forall (Σ : rts RT) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word) F fc (m : mem),
  stk bosegs m lo sp -> client_consts m -> mem_inv bosegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (As, 7176) (rt_live RT Σ) -> In (Sg, ng) (rt_live RT Σ) ->
  rw_cells bosegs m S (ibr_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs) ->
  rw_cells bosegs m As [C8 (wz S); C4 (wz md)] -> rw_cells bosegs m (As + 88) [C8 (wz 0)] ->
  evt bosegs (fun ms => exists (m1 : mem) (x12 x13 : word) (j : list byte),
      ms = MS (IR sp S gp tp s6 s7 s8 s9 s10 s11 ra t0 t1 t2 (wz S) (wz 0) x12 x13 a4 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6)
              F (wz IB_IEND_ST) fc None m1 (seg_rom bosegs)
      /\ munch [(sp - 64, sp)] m m1 /\ wmono bosegs m m1 /\ mem_inv bosegs m1 /\ stk bosegs m1 lo (sp + -64)
      /\ rw_cells bosegs m1 (sp + -64) (ie_saved j s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells bosegs m1 S (ibr_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz IB_INFLATE_END) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH RS RA SA RG MD.
  intros until m. intros ST CC MI HA LOW INs ING CELLS GA GW. unfold IB_INFLATE_END, IB_IEND_ST, IR, ie_saved.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RA as (RA1 & RA2 & RA3). pose proof RG as (RG1 & RG2).
  pose proof ST as (STa & STb & _).
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range As ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  assert (AM : forall m', munch [(sp - 64, sp)] m m' -> wmono bosegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold ibr_strmF, zs_pub in CELLS. cbn [app] in CELLS. unfold IBR_ZALLOC, IBR_ZFREE, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry in CELLS.
  carve_frame 64%nat ST.
  apply (rw_cells_split_CB bosegs _ _ [] 64 _ [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.

  do 8 lstep. lstep. lstep. if_false.
  zstep. zstep; try ubrF.

  lstep. lstep. clear G1. lstep.

  xsteps_to 0xa7a68. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa7a84. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa7aa0. zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. zstep; try ubrF.

  xsteps_to 0xa7ac0. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa7adc. zstep. zstep. if_false. zstep. try (rewrite (ie_sx32_wz md) by lia).
  zstep. zstep. zstep. try (rewrite (ie_swrap32_sub md 16180 _ eq_refl) by lia). zstep. zstep. ieR_br_false.

  zstep. zstep. if_false. zstep.
  zstep. if_false. zstep. zstep; try ubrF.
  xsteps_to 0xa7b20. zstep. zstep. if_false. zstep. zstep.
  zstep. ieR_br_true.
  apply evt_done. eexists. eexists (wz 0), (wz 32), _. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
  unfold ibr_strmF, zs_pub. cbn [app]. unfold IBR_ZALLOC, IBR_ZFREE, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry. exact CELLS.
Qed.

(** from the window's free block: zfree(opaque, window), that is rt_zfree's tail call of free (B/Zc_iendA's [iend_ww]) *)
Lemma iend_wwWR : forall (Σ : rts RT) (x1 t0 t1 t2 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv bosegs m -> ART RT Σ m -> In (Sg, ng) (rt_live RT Σ) ->
  rw_cells bosegs m S (ibr_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs) ->
  evt bosegs (fun ms =>
      ms = MS (IR sp S gp tp s6 s7 s8 s9 s10 s11 (wz IBR_IEND_RA1) t0 t1 t2 (wz Aw) (wz Aw) (wz IBR_ZFREE) x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6)
              F (wz e_free) fc None m (seg_rom bosegs))
    (MS (IR sp S gp tp s6 s7 s8 s9 s10 s11 x1 t0 t1 t2 (wz S) (wz Aw) x12 x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6) F (wz IBR_IEND_WIN) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH RS RA RW SA RG.
  intros until m. intros MI HA ING CELLS. unfold IR, IBR_IEND_WIN, IBR_IEND_RA1, e_free, IBR_ZFREE, RtImageB.rtb_zfree_entry.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RA as (RA1 & RA2 & RA3). pose proof RG as (RG1 & RG2).
  pose proof RW as (RW1 & RW2 & RW3).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUW : bv_unsigned (wz Aw) = Aw) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  unfold ibr_strmF, zs_pub in CELLS. cbn [app] in CELLS. unfold IBR_ZALLOC, IBR_ZFREE, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry in CELLS.
  zhide.
  zstep. zstep. if_false. xsteps_to 0xa7b44. zstep. zstep. if_false.
  zstep. zstep. zstep.
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** from the window free's return: at B it is the state's free block itself (B/Zc_iendA's [iend_w2]) *)
Lemma iend_w2WR : forall (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv bosegs m ->
  evt bosegs (fun ms =>
      ms = MS (IR sp S gp tp s6 s7 s8 s9 s10 s11 (wz IBR_IEND_RA1) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6)
              F (wz IB_IEND_ST) fc None m (seg_rom bosegs))
    (MS (IR sp S gp tp s6 s7 s8 s9 s10 s11 (wz IBR_IEND_RA1) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6)
        F (ret_pc (wz IBR_IEND_RA1)) fc None m (seg_rom bosegs)).
Proof using As RA RS S gp lo s10 s11 s6 s7 s8 s9 sp tp.
  intros until m. intros MI. rewrite (ret_pc_even IBR_IEND_RA1) by (unfold IBR_IEND_RA1; lia). unfold IR, IBR_IEND_RA1, IB_IEND_ST.
  apply evt_done. reflexivity.
Qed.

(** IB_End's [iend_w3B] over [ibr_strmF]: from the state's free block, zfree(opaque, state) *)
Lemma iend_w3FR : forall (Σ : rts RT) (x1 t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv bosegs m -> ART RT Σ m -> In (Sg, ng) (rt_live RT Σ) ->
  rw_cells bosegs m S (ibr_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs) ->
  evt bosegs (fun ms => exists x11' : word,
      ms = MS (IR sp S gp tp s6 s7 s8 s9 s10 s11 (wz IB_IEND_RA2) t0 t1 t2 (wz As) (wz As) (wz IBR_ZFREE) x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6)
              F (wz e_free) fc None m (seg_rom bosegs) /\ x11' = x11')
    (MS (IR sp S gp tp s6 s7 s8 s9 s10 s11 x1 t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6) F (wz IB_IEND_ST) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH RS RA SA RG.
  intros until m. intros MI HA ING CELLS. unfold IR, IB_IEND_ST, IB_IEND_RA2, e_free, IBR_ZFREE, RtImageB.rtb_zfree_entry.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RA as (RA1 & RA2 & RA3). pose proof RG as (RG1 & RG2).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  unfold ibr_strmF, zs_pub in CELLS. cbn [app] in CELLS. unfold IBR_ZALLOC, IBR_ZFREE, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry in CELLS.
  zhide.
  zstep. zstep. if_false. xsteps_to 0xa7b68. zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep.
  zstep. zstep.
  apply evt_done. exists x11. split; reflexivity.
Qed.

(** IB_End's [iend_w4B] over [ibr_strmF]: from the free's return, strm->state = NULL, then Z_OK *)
Lemma iend_w4FR : forall (Σ : rts RT) (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte) (c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  mem_inv bosegs m -> ART RT Σ m -> In (Sg, ng) (rt_live RT Σ) -> stk bosegs m lo (sp + -64) ->
  rw_cells bosegs m (sp + -64) (ie_saved j c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells bosegs m S (ibr_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs) ->
  evt bosegs (fun ms => exists m' : mem, ret_st cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 s6 s7 s8 s9 s10 s11 (wz 0) fc m' ms
      /\ munch [(sp - 64, sp); (S + 56, S + 64)] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m' /\ stk bosegs m' lo sp
      /\ rw_cells bosegs m' S (ibr_strmF ni ai ti no ao to p1 p2 msgp 0 jdt adl jrs))
    (MS (IR sp S gp tp s6 s7 s8 s9 s10 s11 (wz IB_IEND_RA2) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6) F (ret_pc (wz IB_IEND_RA2)) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH RS RA SA RG.
  intros until m. intros MI HA ING ST FR CELLS. rewrite (ret_pc_even IB_IEND_RA2) by (unfold IB_IEND_RA2; lia).
  unfold IR, IB_IEND_RA2, ie_saved in *.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RA as (RA1 & RA2 & RA3). pose proof RG as (RG1 & RG2).
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - 64, sp); (S + 56, S + 64)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  unfold ibr_strmF, zs_pub in CELLS. cbn [app] in CELLS. unfold IBR_ZALLOC, IBR_ZFREE, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry in CELLS.
  zhide.
  zstep. zstep. if_false.
  zstep. lstep.
  zstep. do 7 lstep. lstep.
  release_frame FR ST sp.
  lstep.
  apply evt_done. eexists. split; [unfold ret_st; exn_15; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  unfold ibr_strmF, zs_pub. cbn [app]. unfold IBR_ZALLOC, IBR_ZFREE, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry. exact CELLS.
Qed.

End Mid.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Theorem inflateEnd_proofWR : inflateEnd_cpsWR RT.
Proof.
  unfold inflateEnd_cpsWR.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    S As Aw nw Sg ng md msgp adl base ni ai ti no ao to p1 p2 jdt jrs lo.
  intros FDO MST -> -> CELLS GA GW MD LV A8 NW ING G1 G2 S8 ART0 MI0 ST0 LOW LOR SPT SPA. intros T c Hc Hk.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  assert (INw : In (Aw, nw) (rt_live RT Σ)) by (rewrite LV; left; reflexivity).
  assert (INs : In (As, 7176) (rt_live RT Σ)) by (rewrite LV; right; left; reflexivity).
  assert (INg : In (Sg, ng) (rt_live RT Σ)) by (rewrite LV; right; right; exact ING).
  pose proof (af_live_range RT AF Σ m Aw nw ART0 INw) as (Aw0 & AwR & _).
  pose proof (af_live_range RT AF Σ m As 7176 ART0 INs) as (As0 & AsR & _).
  pose proof (af_live_range RT AF Σ m Sg ng ART0 INg) as (Sg0 & SgR & SgT).
  pose proof (af_live_disj RT AF Σ m As 7176 Sg ng [(Aw, nw)] base ART0 LV (in_or_app _ _ _ (or_intror ING))) as DJ.
  unfold RT_STACK, STACK_WIN, USTACK_TOP, SEGTOP_A in *.
  assert (G_LO : lo + 64 <= sp_) by lia.
  assert (G_LOS : 0x7fff7f800000 <= lo) by lia.
  assert (G_SPH : sp_ + 16 <= 2^47) by lia.
  assert (RSx : 0 < S /\ S mod 8 = 0 /\ (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) /\ S + 112 <= lo) by (unfold ZA_SEGTOP; lia).
  assert (RAx : 0 < As /\ As mod 8 = 0 /\ As + 7176 <= lo) by lia.
  assert (RWx : 0 < Aw /\ 0 <= nw /\ Aw + nw <= lo) by lia.
  assert (SAx : S + 112 <= As \/ As + 7176 <= S) by lia.
  assert (RGx : Sg <= S /\ S + 112 <= Sg + ng) by lia.

  (* entry to the window's free block *)
  pose proof (iend_w1WR sp_ lo S As Aw nw Sg ng md msgp adl gp (wz TP_A) s6 s7 s8 s9 s10 s11 ni ai ti no ao to p1 p2 jdt jrs
                G_LO G_LOS G_SPH RSx RAx RWx SAx RGx MD
                Σ ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 F fc m
                ST0 (af_client_consts RT AF Σ m ART0) MI0 ART0 LOW INs INg CELLS GA GW) as W.
  rewrite <- ESP in W.
  walk_cps W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & x12 & x13 & j & -> & MU1 & WM1 & MI1 & ST1 & FRc1 & CELLS1 & _ & _) & Hc1'). clear Hc1.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  assert (EU64 : bv_unsigned (wz (sp_ + -64)) = sp_ + -64) by (apply unsigned_lit; lia).

  (* zfree(opaque, window): rt_zfree's tail call of free *)
  pose proof (iend_wwWR sp_ lo S As Aw nw Sg ng msgp adl gp (wz TP_A) s6 s7 s8 s9 s10 s11 ni ai ti no ao to p1 p2 jdt jrs
                G_LO G_LOS G_SPH RSx RAx RWx SAx RGx
                Σ ra t0 t1 t2 x12 x13 a4 a5 a6 a7 t3 t4 t5 t6 F fc m1 MI1 ART1 INg CELLS1) as W.
  walk_cps W c1 Hc1' Σ MST. intros c2 Hc2. clear Hc1'.
  destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & -> & Hc2'). clear Hc2.
  eapply (cps_realizes bosegs _ _ T c2).
  { apply (FREE Σ PMc (wz IBR_IEND_RA1) (wz (sp_ + -64)) gp (wz TP_A) t0 t1 t2 (wz (S + 56)) (wz (S + 72)) (wz Aw) (wz Aw) (wz IBR_ZFREE) x13 a4 a5 a6 a7
             (wz (S + 80)) (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1
             Aw nw lo FDO MST).
    - exact INw.
    - reflexivity.
    - reflexivity.
    - exact ART1.
    - exact MI1.
    - unfold call_ok. rewrite EU64. split; [exact ST1|]. split; [unfold STACK_WIN; exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold IBR_IEND_RA1; lia). unfold IBR_IEND_RA1, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]). }
  { exact Hc2'. }
  clear Hc2'. intros c3 (Σ2 & v2 & Hc3 & LV2 & FRS2 & SP2 & _ & CR2).
  destruct (ASTA_unpack RT Σ2 _ _ c3 Hc3) as (ms3 & (m2 & RS3 & (ART2 & MI2 & ST2) & PRES2) & Hc3'). clear Hc3.
  destruct RS3 as (v0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F2 & ->).
  rewrite EU64 in ST2, PRES2.
  rewrite LV in LV2. rewrite (live_remove_hd Aw nw) in LV2 by (exact (xf_live_nodup RT AXF Σ m [] Aw nw _ ART0 LV)).
  assert (INs2 : In (As, 7176) (rt_live RT Σ2)) by (rewrite LV2; left; reflexivity).
  assert (INg2 : In (Sg, ng) (rt_live RT Σ2)) by (rewrite LV2; right; exact ING).
  assert (FRc2 : rw_cells bosegs m2 (sp_ + -64) (ie_saved j s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree bosegs m1 m2 _ _ FRc1). apply (agree_iv_of_pw _ m1 m2 _ _ PRES2); [lia| unfold ie_saved; cbn [cells_size csize Nat.add]; lia|].
    intros x Hx. left. unfold ie_saved in Hx. cbn [cells_size csize Nat.add] in Hx. unfold USTACK_TOP. lia. }
  assert (CELLS2 : rw_cells bosegs m2 S (ibr_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs)).
  { apply (rw_cells_agree bosegs m1 m2 _ _ CELLS1). apply (agree_iv_of_pw _ m1 m2 _ _ PRES2); [lia| unfold ibr_strmF, zs_pub; cbn [cells_size csize Nat.add app]; lia|].
    intros x Hx. unfold ibr_strmF, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
    right; right; left. exists Sg, ng. split; [exact INg2| lia]. }

  (* the window free's return is the state's free block *)
  pose proof (iend_w2WR sp_ lo S As gp (wz TP_A) s6 s7 s8 s9 s10 s11 RSx RAx v0 w1 w2 v2 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 F2 fc m2 MI2) as W.
  walk_cps W c3 Hc3' Σ2 MST. intros c4 Hc4. clear Hc3'.
  destruct (ASTA_unpack RT Σ2 _ _ c4 Hc4) as (ms4 & -> & Hc4'). clear Hc4.

  (* zfree(opaque, state) *)
  pose proof (iend_w3FR sp_ lo S As Sg ng msgp adl gp (wz TP_A) s6 s7 s8 s9 s10 s11 ni ai ti no ao to p1 p2 jdt jrs
                G_LO G_LOS G_SPH RSx RAx SAx RGx
                Σ2 (wz IBR_IEND_RA1) v0 w1 w2 v2 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 F2 fc m2 MI2 ART2 INg2 CELLS2) as W.
  walk_cps W c4 Hc4' Σ2 MST. intros c5 Hc5. clear Hc4'.
  destruct (ASTA_unpack RT Σ2 _ _ c5 Hc5) as (ms5 & (x11f & -> & _) & Hc5'). clear Hc5.
  eapply (cps_realizes bosegs _ _ T c5).
  { apply (FREE Σ2 PMc (wz IB_IEND_RA2) (wz (sp_ + -64)) gp (wz TP_A) v0 w1 w2 (wz (S + 56)) (wz (S + 72)) (wz As) (wz As) (wz IBR_ZFREE) d3 d4 d5 d6 d7
             (wz (S + 80)) (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) s6 s7 s8 s9 s10 s11 w3 w4 w5 w6 F2 fc m2
             As 7176 lo FDO MST).
    - exact INs2.
    - reflexivity.
    - reflexivity.
    - exact ART2.
    - exact MI2.
    - unfold call_ok. rewrite EU64. split; [exact ST2|]. split; [unfold STACK_WIN; rewrite SP2; exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold IB_IEND_RA2; lia). unfold IB_IEND_RA2, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]). }
  { exact Hc5'. }
  clear Hc5'. intros c6 (Σ3 & v3 & Hc6 & LV3 & FRS3 & SP3 & _ & CR3).
  destruct (ASTA_unpack RT Σ3 _ _ c6 Hc6) as (ms6 & (m3 & RS6 & (ART3 & MI3 & ST3) & PRES3) & Hc6'). clear Hc6.
  destruct RS6 as (u0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & F3 & ->).
  rewrite EU64 in ST3, PRES3.
  rewrite LV2 in LV3. rewrite (live_remove_hd As 7176) in LV3 by (exact (xf_live_nodup RT AXF Σ2 m2 [] As 7176 _ ART2 LV2)).
  assert (INg3 : In (Sg, ng) (rt_live RT Σ3)) by (rewrite LV3; exact ING).
  assert (FRc3 : rw_cells bosegs m3 (sp_ + -64) (ie_saved j s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree bosegs m2 m3 _ _ FRc2). apply (agree_iv_of_pw _ m2 m3 _ _ PRES3); [lia| unfold ie_saved; cbn [cells_size csize Nat.add]; lia|].
    intros x Hx. left. unfold ie_saved in Hx. cbn [cells_size csize Nat.add] in Hx. unfold USTACK_TOP. lia. }
  assert (CELLS3 : rw_cells bosegs m3 S (ibr_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs)).
  { apply (rw_cells_agree bosegs m2 m3 _ _ CELLS2). apply (agree_iv_of_pw _ m2 m3 _ _ PRES3); [lia| unfold ibr_strmF, zs_pub; cbn [cells_size csize Nat.add app]; lia|].
    intros x Hx. unfold ibr_strmF, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
    right; right; left. exists Sg, ng. split; [exact INg3| lia]. }

  (* strm->state = NULL, Z_OK *)
  pose proof (iend_w4FR sp_ lo S As Sg ng msgp adl gp (wz TP_A) s6 s7 s8 s9 s10 s11 ni ai ti no ao to p1 p2 jdt jrs
                G_LO G_LOS G_SPH RSx RAx SAx RGx
                Σ3 u0 y1 y2 v3 e1 e2 e3 e4 e5 e6 e7 y3 y4 y5 y6 j s5 s4 s3 s2 s1 s0 ra F3 fc m3 MI3 ART3 INg3 ST3 FRc3 CELLS3) as W.
  walk_cps W c6 Hc6' Σ3 MST. intros c7 Hc7. clear Hc6'.

  apply Hk. exists Σ3. split; [| split; [rewrite LV3; reflexivity| split; [rewrite FRS3; exact FRS2| split; [rewrite SP3; exact SP2| rewrite CR3, CR2; lia]]]].
  eapply ASTA_conseq; [exact Hc7|]. intros ms (m4 & RS4 & MU4 & WM4 & MI4 & ST4 & CELLS4).
  exists m4. split; [rewrite ESP; exact RS4|].
  split.
  { split; [| split; [exact MI4| exact ST4]].
    apply (ART_of_munch RT AF Σ3 m3 m4 [(sp_ - 64, sp_); (S + 56, S + 64)] lo ART3); [rewrite SP3, SP2; exact LOW| exact MU4| exact WM4|].
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists Sg, ng. split; [exact INg3| lia]. }
  split.
  { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (Ho & _).
    pose proof (aclient_low' RT AF Σ m base (rt_frames RT Σ) sp_ lo (bv_unsigned a) ART0 LOW ltac:(intros e He; rewrite LV; right; right; exact He) ltac:(auto) Ha) as AL.
    rewrite (MU4 a) by (cbn [outside]; split; [lia| split; [lia| exact Logic.I]]).
    rewrite (PRES3 a) by (rewrite LV3, FRS2; apply (aclient_mono base (rt_frames RT Σ) sp_); [exact Ha| auto| auto| lia]).
    rewrite (PRES2 a) by (rewrite LV2; apply (aclient_mono base (rt_frames RT Σ) sp_); [exact Ha| intros e He; right; exact He| auto| lia]).
    apply MU1. cbn [outside]. split; [lia| exact Logic.I]. }
  unfold ibr_strmF in CELLS4. apply rw_cells_app in CELLS4 as [PUB4 REST4].
  destruct (rw_cells_forget bosegs m4 _ _ REST4) as (jj & Hj). exists jj. apply rw_cells_app. split; [exact PUB4|].
  cbn [cells_size csize Nat.add app length] in Hj |- *. exact Hj.
Qed.
End IENDWR.

(** ** The window-NULL arm: inflate never allocated its window (it finished, or never needed one) *)
Section Stmt0R.
Variable RT : rt_sig.

(** inflateEnd(strm) on a stream whose state at [As] holds NO window: one free (the state's); Z_OK; the stream's private
    64 bytes changed (state := NULL), nothing else of the client's *)
Definition inflateEnd_cps0R : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S As Sg ng md msgp adl : Z) (base : list (Z * Z)) (ni ai ti no ao to : Z)
         (p1 p2 jdt jrs : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> tp = wz TP_A ->
  rw_cells bosegs m S (ibr_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs) ->
  rw_cells bosegs m As [C8 (wz S); C4 (wz md)] -> rw_cells bosegs m (As + 88) [C8 (wz 0)] -> 16180 <= md <= 16211 ->
  rt_live RT Σ = (As, 7176) :: base -> As mod 8 = 0 ->
  In (Sg, ng) base -> Sg <= S -> S + 112 <= Sg + ng -> S mod 8 = 0 ->
  ART RT Σ m -> mem_inv bosegs m -> stk bosegs m lo (bv_unsigned sp) -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  lo + 64 + RT_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 ->
  cps bosegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc IB_INFLATE_END m)))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) fc m' ms
         /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp base (rt_frames RT Σ) (bv_unsigned sp) [(S, S + 112)] m m'
         /\ (exists j : list byte, rw_cells bosegs m' S (zs_pub ni ai ti no ao to p1 p2 ++ [CB 64 j]))) c
       /\ rt_live RT Σ' = base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ <= rt_credit RT Σ').
End Stmt0R.

Section IEND0R.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
Hypothesis FREE : free_contract RT.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Theorem inflateEnd_proof0R : inflateEnd_cps0R RT.
Proof.
  unfold inflateEnd_cps0R.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    S As Sg ng md msgp adl base ni ai ti no ao to p1 p2 jdt jrs lo.
  intros FDO MST -> -> CELLS GA GW MD LV A8 ING G1 G2 S8 ART0 MI0 ST0 LOW LOR SPT SPA. intros T c Hc Hk.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  assert (INs : In (As, 7176) (rt_live RT Σ)) by (rewrite LV; left; reflexivity).
  assert (INg : In (Sg, ng) (rt_live RT Σ)) by (rewrite LV; right; exact ING).
  pose proof (af_live_range RT AF Σ m As 7176 ART0 INs) as (As0 & AsR & _).
  pose proof (af_live_range RT AF Σ m Sg ng ART0 INg) as (Sg0 & SgR & SgT).
  pose proof (af_live_disj RT AF Σ m As 7176 Sg ng [] base ART0 LV ING) as DJ.
  unfold RT_STACK, STACK_WIN, USTACK_TOP, SEGTOP_A in *.
  assert (G_LO : lo + 64 <= sp_) by lia.
  assert (G_LOS : 0x7fff7f800000 <= lo) by lia.
  assert (G_SPH : sp_ + 16 <= 2^47) by lia.
  assert (RSx : 0 < S /\ S mod 8 = 0 /\ (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) /\ S + 112 <= lo) by (unfold ZA_SEGTOP; lia).
  assert (RAx : 0 < As /\ As mod 8 = 0 /\ As + 7176 <= lo) by lia.
  assert (SAx : S + 112 <= As \/ As + 7176 <= S) by lia.
  assert (RGx : Sg <= S /\ S + 112 <= Sg + ng) by lia.

  (* entry to the state's free block: the window is NULL *)
  pose proof (iend_w1W0R RT AF sp_ lo S As Sg ng md msgp adl gp (wz TP_A) s6 s7 s8 s9 s10 s11 ni ai ti no ao to p1 p2 jdt jrs
                G_LO G_LOS G_SPH RSx RAx SAx RGx MD
                Σ ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 F fc m
                ST0 (af_client_consts RT AF Σ m ART0) MI0 ART0 LOW INs INg CELLS GA GW) as W.
  rewrite <- ESP in W.
  walk_cps W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & x12 & x13 & j & -> & MU1 & WM1 & MI1 & ST1 & FRc1 & CELLS1) & Hc1'). clear Hc1.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  assert (EU64 : bv_unsigned (wz (sp_ + -64)) = sp_ + -64) by (apply unsigned_lit; lia).

  (* zfree(opaque, state): rt_zfree's tail call of free *)
  pose proof (iend_w3FR RT AF sp_ lo S As Sg ng msgp adl gp (wz TP_A) s6 s7 s8 s9 s10 s11 ni ai ti no ao to p1 p2 jdt jrs
                G_LO G_LOS G_SPH RSx RAx SAx RGx
                Σ ra t0 t1 t2 (wz S) (wz 0) x12 x13 a4 a5 a6 a7 t3 t4 t5 t6 F fc m1 MI1 ART1 INg CELLS1) as W.
  walk_cps W c1 Hc1' Σ MST. intros c5 Hc5. clear Hc1'.
  destruct (ASTA_unpack RT Σ _ _ c5 Hc5) as (ms5 & (x11f & -> & _) & Hc5'). clear Hc5.
  eapply (cps_realizes bosegs _ _ T c5).
  { apply (FREE Σ PMc (wz IB_IEND_RA2) (wz (sp_ + -64)) gp (wz TP_A) t0 t1 t2 (wz (S + 56)) (wz (S + 72)) (wz As) (wz As) (wz IBR_ZFREE) x13 a4 a5 a6 a7
             (wz (S + 80)) (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1
             As 7176 lo FDO MST).
    - exact INs.
    - reflexivity.
    - reflexivity.
    - exact ART1.
    - exact MI1.
    - unfold call_ok. rewrite EU64. split; [exact ST1|]. split; [unfold STACK_WIN; exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold IB_IEND_RA2; lia). unfold IB_IEND_RA2, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]). }
  { exact Hc5'. }
  clear Hc5'. intros c6 (Σ3 & v3 & Hc6 & LV3 & FRS3 & SP3 & _ & CR3).
  destruct (ASTA_unpack RT Σ3 _ _ c6 Hc6) as (ms6 & (m3 & RS6 & (ART3 & MI3 & ST3) & PRES3) & Hc6'). clear Hc6.
  destruct RS6 as (u0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & F3 & ->).
  rewrite EU64 in ST3, PRES3.
  rewrite LV in LV3. rewrite (live_remove_hd As 7176) in LV3 by (exact (xf_live_nodup RT AXF Σ m1 [] As 7176 _ ART1 LV)).
  assert (INg3 : In (Sg, ng) (rt_live RT Σ3)) by (rewrite LV3; exact ING).
  assert (FRc3 : rw_cells bosegs m3 (sp_ + -64) (ie_saved j s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree bosegs m1 m3 _ _ FRc1). apply (agree_iv_of_pw _ m1 m3 _ _ PRES3); [lia| unfold ie_saved; cbn [cells_size csize Nat.add]; lia|].
    intros x Hx. left. unfold ie_saved in Hx. cbn [cells_size csize Nat.add] in Hx. unfold USTACK_TOP. lia. }
  assert (CELLS3 : rw_cells bosegs m3 S (ibr_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs)).
  { apply (rw_cells_agree bosegs m1 m3 _ _ CELLS1). apply (agree_iv_of_pw _ m1 m3 _ _ PRES3); [lia| unfold ibr_strmF, zs_pub; cbn [cells_size csize Nat.add app]; lia|].
    intros x Hx. unfold ibr_strmF, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
    right; right; left. exists Sg, ng. split; [exact INg3| lia]. }

  (* strm->state = NULL, Z_OK *)
  pose proof (iend_w4FR RT AF sp_ lo S As Sg ng msgp adl gp (wz TP_A) s6 s7 s8 s9 s10 s11 ni ai ti no ao to p1 p2 jdt jrs
                G_LO G_LOS G_SPH RSx RAx SAx RGx
                Σ3 u0 y1 y2 v3 e1 e2 e3 e4 e5 e6 e7 y3 y4 y5 y6 j s5 s4 s3 s2 s1 s0 ra F3 fc m3 MI3 ART3 INg3 ST3 FRc3 CELLS3) as W.
  walk_cps W c6 Hc6' Σ3 MST. intros c7 Hc7. clear Hc6'.

  apply Hk. exists Σ3. split; [| split; [rewrite LV3; reflexivity| split; [exact FRS3| split; [exact SP3| rewrite CR3; lia]]]].
  eapply ASTA_conseq; [exact Hc7|]. intros ms (m4 & RS4 & MU4 & WM4 & MI4 & ST4 & CELLS4).
  exists m4. split; [rewrite ESP; exact RS4|].
  split.
  { split; [| split; [exact MI4| exact ST4]].
    apply (ART_of_munch RT AF Σ3 m3 m4 [(sp_ - 64, sp_); (S + 56, S + 64)] lo ART3); [rewrite SP3; exact LOW| exact MU4| exact WM4|].
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists Sg, ng. split; [exact INg3| lia]. }
  split.
  { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (Ho & _).
    pose proof (aclient_low' RT AF Σ m base (rt_frames RT Σ) sp_ lo (bv_unsigned a) ART0 LOW ltac:(intros e He; rewrite LV; right; exact He) ltac:(auto) Ha) as AL.
    rewrite (MU4 a) by (cbn [outside]; split; [lia| split; [lia| exact Logic.I]]).
    rewrite (PRES3 a) by (rewrite LV3; apply (aclient_mono base (rt_frames RT Σ) sp_); [exact Ha| auto| auto| lia]).
    apply MU1. cbn [outside]. split; [lia| exact Logic.I]. }
  unfold ibr_strmF in CELLS4. apply rw_cells_app in CELLS4 as [PUB4 REST4].
  destruct (rw_cells_forget bosegs m4 _ _ REST4) as (jj & Hj). exists jj. apply rw_cells_app. split; [exact PUB4|].
  cbn [cells_size csize Nat.add app length] in Hj |- *. exact Hj.
Qed.
End IEND0R.
