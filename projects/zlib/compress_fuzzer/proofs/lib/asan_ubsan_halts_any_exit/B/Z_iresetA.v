(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_itab.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 76 of its 132 lines of code are new or changed and 186 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_ubsan_halts_any_exit/B/Z_itabA_body.v of this fuzz target, with its module paths and module names changed; 211 of its 229 lines of code are new or changed and 114 lines of the source are left out. *)
(* the proof of ireset2_14B, one
   walk from inflateReset2's entry through the tail call to inflateReset's return.  Step style and helpers from
   A/Z_iresetA, at bsegs; the statement text is unchanged. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_irep Z_ikit Z_ireset2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface Zlib_iface Zh_kit ZA_kit Z_dimgA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Z_iinitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* the step-tactic setup of B/Z_iinitA and A/Z_iresetA, local to this file *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac irb_br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Local Ltac irb_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; irb_br_norm; solve_cond_rec] end.
Local Ltac irb_true := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true; [cbv iota| symmetry; irb_br_norm; solve_cond_rec] end.
Local Ltac irb_pc := lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "IRB_PC" pc end.
Local Ltac bf := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_false | irb_false ] | _ => idtac end.
Local Ltac bt := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_true | irb_true ] | _ => idtac end.
Local Ltac irb_beq := vm_compute;
  repeat (lazymatch goal with |- _ :: _ = _ :: _ => apply (f_equal2 (@cons _)); [apply bv_eq; vm_compute; reflexivity|] end);
  reflexivity.
(* a shadow check: addi / srli / add / lb(u), then bne (not taken) *)
Local Ltac irb_chk := zstep; zstep; zstep; zstep; zstep; bf.

Definition ZB_IRESET2 : Z := 0x9d9e4.       (* inflateReset2 (tail-calls inflateReset 0x9d2c4) *)

(** the post at the return: P/Z_ireset2's ireset14_post_st at bsegs, plus the stream's shadow *)
Definition ireset14B_post_st (S As lo : Z) (ni ai no ao : Z) (p1 p2 jdt jrs : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ rw_cells bsegs m' S (zs_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); C4 (wz 0); CB 4 jdt; C8 (wz 1); CB 8 jrs])
    /\ zsh bsegs m' S 14
    /\ rw_cells bsegs m' As (ireset14_post S As)
    /\ rw_cells bsegs m' (As + 7160) [C8 (wz 18446744069414584321); C4 (wz 0); C4 (wz 0)].

(** the same cells under another cut (equal bytes and size); ir_cells_congr at bsegs *)
Lemma irb_cells_congr : forall m A cs cs', cells_bytes cs = cells_bytes cs' ->
  cells_size cs = cells_size cs' -> cells_wf cs' -> rw_cells bsegs m A cs -> rw_cells bsegs m A cs'.
Proof.
  intros m A cs cs' Hb Hs Hw Hr.
  unfold rw_cells, cells_at, wr_at in *.
  destruct Hr as [[_ Hb0] Hwr].
  rewrite Hs in Hwr. rewrite Hb in Hb0.
  split; [split; [exact Hw | exact Hb0] | exact Hwr].
Qed.

(** re-cut a middle stretch of a cell list; ir_cells_mid at bsegs *)
Lemma irb_cells_mid : forall m A pre mid mid' post, cells_bytes mid = cells_bytes mid' ->
  cells_size mid = cells_size mid' -> cells_wf mid' ->
  rw_cells bsegs m A (pre ++ mid ++ post) -> rw_cells bsegs m A (pre ++ mid' ++ post).
Proof.
  intros m A pre mid mid' post Hb Hs Hw H.
  apply (irb_cells_congr m A (pre ++ mid ++ post)); [rewrite !cells_bytes_app, Hb; reflexivity| rewrite !cells_size_app, Hs; reflexivity| | exact H].
  destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [H1 H23]. apply cells_wf_app in H23. destruct H23 as [_ H3].
  apply cells_wf_app. split; [exact H1|]. apply cells_wf_app. split; [exact Hw| exact H3].
Qed.

(** inflateReset2's 9 saves at sp - 80 + 8 .. sp - 80 + 72, and inflateReset's 13 at sp - 144 + 40 .. 136 *)
Definition irb_saved2 (s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition irb_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Section IRB.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** the premises at inflateReset2's entry (from the head leg B/Z_iinitA.iinit14B_w3: a0 = S, a1 = 15, ra = 0x9dec4,
    every other register free); the state's head as inflateInit_ left it: Z_iinitA.irB_pre (strm, mode HEAD, the
    rest 0), and the tail 0 *)
Definition IRB_PRE (Σ : rts RT) (f : Z) (k : nat) (S As lo : Z) (ni ai ti no ao to : Z) (p1 p2 jdt0 jdt jad jrs : list byte) (sp : word) (m : mem) : Prop :=
  stk bsegs m lo (bv_unsigned sp) /\ lo + 144 + 64 <= bv_unsigned sp /\ 0x7fff7f800000 <= lo /\ bv_unsigned sp + 16 <= 2^47
  /\ client_consts m /\ mem_inv bsegs m
  /\ S mod 8 = 0 /\ 0x61c000 <= S /\ S + 112 <= lo /\ (S + 112 <= shad S \/ shad S + 14 <= S)
  /\ 0 < As /\ As mod 16 = 0 /\ (As + 7176 <= 0x10000 \/ 0x61c000 <= As) /\ As + 7176 <= lo /\ (As + 7176 <= shad S \/ shad S + 14 <= As)
  /\ (S + 112 <= As \/ As + 7176 <= S)
  /\ ART RT Σ m /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ In (As, 7176) (rt_live RT Σ)
  /\ In (f, k) (rt_frames RT Σ) /\ f <= S /\ S + 112 <= f + fs_size k - 8
  /\ rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 4 jdt0; CB 4 jdt; CB 8 jad; CB 8 jrs])
  /\ zsh bsegs m S 14
  /\ rw_cells bsegs m As (Z_iinitA.irB_pre S) /\ rw_cells bsegs m (As + 7160) [C8 (wz 0); C4 (wz 0); C4 (wz 0)].

(** the munch window of the walk, and ART across it (ZA_kit.ART_of_munch with a wclient over it: a
    stack write is the stack, a stream write is the caller's frame (f, k), a state write is the live chunk);
    ir_AM at bsegs *)
Lemma irb_AM : forall (Σ : rts RT) (f : Z) (k : nat) (S As lo sp : Z) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> sp + 16 <= 2^47 -> In (As, 7176) (rt_live RT Σ) ->
  In (f, k) (rt_frames RT Σ) -> f <= S -> S + 112 <= f + fs_size k - 8 ->
  forall m', munch [(lo, sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof using AF.
  intros Σ f k S As lo sp m HA LOW SPH IN INf fS Sf m' MU' WM'.
  apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
  apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists As, 7176; split; [exact IN| lia]|].
  apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists As, 7176. split; [exact IN| lia].
Qed.

(** the tail: inflateReset2(strm, 15) and its tail call of inflateReset, to the return (FIXED statement) *)
Lemma ireset2_14B : forall (Σ : rts RT) (f : Z) (k : nat) (S As lo : Z) (ni ai ti no ao to : Z) (p1 p2 jdt0 jdt jad jrs : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  IRB_PRE Σ f k S As lo ni ai ti no ao to p1 p2 jdt0 jdt jad jrs sp m ->
  evt bsegs (ireset14B_post_st S As lo ni ai no ao p1 p2 jdt jrs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz 15) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZB_IRESET2) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros PRE.
  destruct PRE as (ST & LOSP & LOS & SPH & CC & MI & S8 & SHI & SLO & SHS & As0 & As16 & AsHI & AsLO & AsSH & SAs
                   & HA & LOW & IN & INf & fS & Sf & CELLS & ZS & GA & GT).
  unfold ZB_IRESET2, ZA_ZCALLOC, ZA_ZCFREE in *.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _).
  pose proof (bv_unsigned_in_range _ sp) as SPR.
  pose proof (shad_range S ltac:(lia)) as SRS. pose proof (shad_range As ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRS, SRA.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
  assert (A8 : As mod 8 = 0) by (clear - As16; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  pose proof (irb_AM Σ f k S As lo (bv_unsigned sp) m HA LOW SPH IN INf fS Sf) as AM.
  unfold zs_pub in CELLS. cbn [app] in CELLS.
  unfold Z_iinitA.irB_pre in GA.
  (* the 8-byte words at +24 and +72 as two 4-byte cells each (havedict / flags and wsize / whave are two sw) *)
  apply (irb_cells_mid m As [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz 0); C4 (wz 0)] [C8 (wz 0)] [C4 (wz 0); C4 (wz 0)]) in GA;
    [| irb_beq| vm_compute; reflexivity| cbn; tauto].
  apply (irb_cells_mid m As [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0);
                             C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0)] [C8 (wz 0)] [C4 (wz 0); C4 (wz 0)]) in GA;
    [| irb_beq| vm_compute; reflexivity| cbn; tauto].
  cbn [app] in GA.
  (* the 8-byte word at +7160 as two 4-byte cells (sane = 1, back = -1 are two sw) *)
  apply (irb_cells_mid m (As + 7160) [] [C8 (wz 0)] [C4 (wz 0); C4 (wz 0)]) in GT; [| irb_beq| vm_compute; reflexivity| cbn; tauto].
  cbn [app] in GT.
  (* ===== inflateReset2 (0x9d9ec): frame 80, 9 saves at 8..72 ===== *)
  carve_frame 80%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 80 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  zstep. do 9 lstep.
  (* strm == NULL?; strm aligned (UBSan) *)
  zstep. bf.
  zstep. rewrite ?(Z_iinitA.Zland7_mod8B S S8). zstep. bf.
  (* the shadow base (GOT) *)
  zstep. zstep. clear G1. zstep. clear G2.
  (* inflateStateCheck: zalloc, zfree, state (aligned, its shadow), state->strm, mode *)
  irb_chk. zstep. zstep. bf.
  irb_chk. zstep. zstep. bf.
  irb_chk. zstep. zstep. bf.
  zstep. rewrite ?(Z_iinitA.Zland7_mod8B As A8). zstep. bf.
  zstep. zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  irb_chk. zstep. zstep. zstep. zstep. zstep. zstep. bf.
  (* state = strm->state (its shadow again) *)
  zstep. zstep. bf. zstep.
  (* windowBits 15: wrap = 5, windowBits &= 15, the 8..15 check *)
  zstep. bf. zstep. zstep. zstep. bf. zstep. zstep. zstep. bt.
  zstep. zstep. zstep. bf.
  (* state != NULL, aligned; window == NULL: no free *)
  zstep. bf. zstep. rewrite ?(Z_iinitA.Zland7_mod8B As A8). zstep. bf.
  irb_chk. zstep. zstep. zstep. bt.
  (* wrap = 5; reqwrap = 5; wbits = 15; reqbits = 15 *)
  irb_chk. lstep.
  irb_chk. lstep.
  zstep. zstep. zstep. zstep. bf. lstep.
  irb_chk. lstep.
  (* the 9 restores, the frame, then the tail call to inflateReset *)
  do 9 zstep.
  zstep.
  release_frame FR ST (bv_unsigned sp).
  zstep.
  (* ===== inflateReset (0x9d2c4): frame 144, 13 saves at 40..136 ===== *)
  carve_frame 144%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 144 _ [] [40; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zstep. do 13 lstep.
  (* li s0,-2; strm == NULL?; strm aligned (UBSan) *)
  zstep. zstep. bf.
  zstep. rewrite ?(Z_iinitA.Zland7_mod8B S S8). zstep. bf.
  (* the shadow base (GOT) again: client_consts of the current memory from ART across the munch *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (af_client_consts RT AF Σ mm (AM mm MU WM)) as (G1 & G2 & _ & _) end.
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  zstep. zstep. clear G1. zstep. clear G2.
  irb_pc.
  (* inflateStateCheck: zalloc, zfree, state (aligned, its shadow), state->strm, mode *)
  irb_chk. zstep. zstep. bf.
  irb_chk. zstep. zstep. bf.
  irb_chk. zstep. zstep. bf.
  zstep. rewrite ?(Z_iinitA.Zland7_mod8B As A8). zstep. bf.
  zstep. zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  irb_chk. zstep. zstep. zstep. zstep. zstep. zstep. bf.
  (* state again (aligned); wbits == reqbits: no window free *)
  zstep. zstep. bf. zstep.
  zstep. bf. zstep. rewrite ?(Z_iinitA.Zland7_mod8B As A8). zstep. bf.
  irb_chk.
  zstep. zstep. zstep. zstep. zstep. zstep. bf. zstep. zstep. bt.
  irb_pc.
  (* wrap = reqwrap; wsize = whave = wnext = 0 *)
  irb_chk. zstep. zstep. zstep. zstep. zstep. zstep. bf. lstep.
  irb_chk. lstep.
  irb_chk. lstep.
  irb_chk. lstep.
  (* inflateResetKeep: inflateStateCheck again *)
  zstep. zstep. bf. zstep. zstep. bf.
  zstep. zstep. bf. zstep. zstep. bf.
  zstep. zstep. bf. zstep. zstep. bf.
  zstep. rewrite ?(Z_iinitA.Zland7_mod8B As A8). zstep. bf.
  zstep. zstep. zstep. zstep. bf. zstep. zstep. bf.
  irb_chk. zstep. zstep. zstep. zstep. bf.
  irb_pc.
  (* state->total = 0; strm->total_out = 0; strm->total_in = 0; strm->msg = NULL; strm->data_type = 0 *)
  irb_chk. lstep.
  irb_chk. lstep.
  irb_chk. lstep.
  irb_chk. lstep.
  irb_chk. lstep.
  (* if (state->wrap) strm->adler = state->wrap & 1 *)
  irb_chk. zstep. zstep. bf.
  irb_chk. zstep. lstep.
  irb_pc.
  (* mode = HEAD; last = 0; havedict = 0; flags = -1; dmax = 32768; head = NULL; hold = 0; bits = 0 *)
  zstep. zstep. bf.
  zstep. zstep. zstep. lstep.
  zstep. zstep. zstep. zstep. bf. lstep.
  irb_chk. lstep.
  irb_chk. zstep. zstep. lstep.
  zstep. zstep. zstep. zstep. bf. zstep. zstep. lstep.
  zstep. zstep. zstep. zstep. bf. lstep.
  irb_chk. lstep.
  irb_chk. lstep.
  (* lencode = distcode = next = codes *)
  irb_chk. zstep. zstep. lstep.
  zstep. zstep. zstep. zstep. bf. lstep.
  irb_chk. zstep. zstep. zstep. lstep.
  (* sane = 1; back = -1 *)
  zstep. zstep. zstep. zstep. bf. zstep. lstep.
  irb_chk. zstep. zstep. lstep.
  irb_pc.
  (* return Z_OK: a0 = 0, the 13 restores, the frame, ret *)
  zstep.
  do 13 zstep.
  zstep.
  release_frame FR ST (bv_unsigned sp).
  zstep.
  irb_pc.
  (* wrap = (u32) reqwrap; adler = wrap & 1 *)
  assert (E5 : sx32 (wz 5) = wz 5) by reflexivity. rewrite ?E5 in GA, CELLS.
  assert (EAD : Z.land (bv_unsigned (zx32 (wz 5))) 1 = 1) by reflexivity. rewrite ?EAD in CELLS.
  (* the cells back to the post's cut: mode + last, havedict + flags, wsize + whave, sane + back as 8-byte words *)
  apply (irb_cells_mid _ As [C8 (wz S)] [C4 (wz 16180); C4 (wz 0)] [C8 (wz 16180)]) in GA; [| irb_beq| vm_compute; reflexivity| cbn; tauto].
  apply (irb_cells_mid _ As [C8 (wz S); C8 (wz 16180); C4 (wz 5); C4 (wz 5)] [C4 (wz 0); C4 (wz (-1))] [C8 (wz (-4294967296))]) in GA;
    [| irb_beq| vm_compute; reflexivity| cbn; tauto].
  apply (irb_cells_mid _ As [C8 (wz S); C8 (wz 16180); C4 (wz 5); C4 (wz 5); C8 (wz (-4294967296)); C4 (wz 32768); C4 (wz 0);
                             C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 15)] [C4 (wz 0); C4 (wz 0)] [C8 (wz 0)]) in GA;
    [| irb_beq| vm_compute; reflexivity| cbn; tauto].
  cbn [app] in GA.
  apply (irb_cells_mid _ (As + 7160) [] [C4 (wz 1); C4 (wz (-1))] [C8 (wz 18446744069414584321)]) in GT; [| irb_beq| vm_compute; reflexivity| cbn; tauto].
  cbn [app] in GT.
  apply evt_done. unfold ireset14B_post_st. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  split; [unfold zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact CELLS|].
  split; [exact ZS|]. split; [unfold ireset14_post; exact GA| exact GT].
Qed.
End IRB.
