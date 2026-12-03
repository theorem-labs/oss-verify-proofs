(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/MallocP/RF_alloc_slot.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 385 of its 412 lines of code are new or changed and 10177 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_ubsan_halts_any_exit/B/Zc_iendA.v of this fuzz target, with its module paths, module names and numbers changed; 174 of its 224 lines of code are new or changed and 362 lines of the source are left out. *)
(* the 1.4 ASan + UBSan walk of inflateInit_ for the
   E-family lineage, at dict B's addresses.
   B is NOT A's code: inflateInit_ (0x9dd18) inlines inflateInit2_ (frame 80, 10 saves); ZALLOC(opaque, 1, 7176) is
   zcalloc (0x9378c), which tail-calls malloc with ra = 0x9de50 (ZA_IINIT_RA); memset(state, 0, 7176) (ra 0x9de64);
   UBSan alignment checks; strm->state, state->strm, mode = HEAD; then inflateReset2(strm, 15) (0x9d9ec), which
   tail-calls inflateReset (0x9d2c4) and returns to 0x9dec4.  Legs iinit14B_w1..w4; the tail (inflateReset2 +
   inflateReset) is B/Z_iresetA's one evt lemma. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_dinit_kit Z_iinit_kit Z_ireset2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState RefInflateSafeTY ZApiInst ZTaintI.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import ZApi ZInst.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit Z_bkit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA Z_iimgA Z_zriA ZG_iinit_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_irep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Local Notation wz := (Z_to_bv 64).
Notation za := the_zapi.

Definition ZA_INFLATE_INIT : Z := 0x9dd10.
Definition IINIT_RA1 : Z := 0x9de48.
Definition IINIT_RA2 : Z := 0x9de5c.
Definition IINIT_RST2 : Z := 0x9d9e4.     (* inflateReset2 *)
Definition IINIT_RA3 : Z := 0x9debc.      (* inflateReset2 / inflateReset's return site *)

Ltac br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.

Lemma Zland7_mod8B : forall a, a mod 8 = 0 -> Z.land a 7 = 0.
Proof.
  intros a H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact H.
Qed.

Definition iinit_savedB (s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Section IINIT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section Mid.
Variables (sp lo S : Z) (gp tp : word).
Variables (ni ai ti no ao to : Z) (p1 p2 : list byte).
Hypothesis LO : lo + 0x20000 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis S8 : S mod 8 = 0.
Hypothesis SLO : S + 112 <= lo.
Hypothesis SHI : 0x61c000 <= S.
Hypothesis SHS : S + 112 <= shad S \/ shad S + 14 <= S.

Lemma M_EU : bv_unsigned (wz sp) = sp. Proof. apply unsigned_lit. lia. Qed.
Lemma M_EU80 : bv_unsigned (wz (sp + -80)) = sp + -80. Proof. apply unsigned_lit. lia. Qed.
Lemma M_EUS : bv_unsigned (wz S) = S. Proof. apply unsigned_lit. lia. Qed.

Definition strm_in (jmsg jstate : word) (jrest : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest].
Definition strm_w1 (jstate : word) (jrest : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 24 jrest].

(** leg 1: inflateInit_ (inflateInit2_ inlined) and zcalloc to malloc's entry *)
Lemma iinit14B_w1 : forall (ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (b : byte)
    (jmsg jstate : word) (jrest : list byte) F fc (m : mem),
  stk bsegs m lo sp -> client_consts m -> mem_inv bsegs m ->
  bytes_at bsegs m (shad A_ZVERSION) [b] -> sh_ok b A_ZVERSION ->
  rw_cells bsegs m S (strm_in jmsg jstate jrest) -> zsh bsegs m S 14 ->
  evt bsegs (fun ms => exists (m1 : mem) (x14 : word),
      ms = MS (mkR (wz IINIT_RA1) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz 7176) (wz 1) (wz 7176) (wz ZA_ZCALLOC) x14 a5 a6 a7
                   (wz 7176) s3 (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s8 s9 s10 s11
                   t3 t4 t5 t6)
              F (wz e_malloc) fc None m1 (seg_rom bsegs)
      /\ munch [(sp - 80, sp); (S + 48, S + 88)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -80)
      /\ rw_cells bsegs m1 (sp + -80) (iinit_savedB s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells bsegs m1 S (strm_w1 jstate jrest) /\ zsh bsegs m1 S 14)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wz A_ZVERSION) (wz 112) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_INFLATE_INIT) fc None m (seg_rom bsegs)).
Proof using ni ai ti no ao to p1 p2 LO LOS SPH S8 SLO SHI SHS.
  intros until m. intros ST CC MI BY SHOK CELLS ZS.
  unfold ZA_INFLATE_INIT, IINIT_RA1, iinit_savedB, A_ZVERSION, e_malloc, ZA_ZCALLOC, ZA_ZCFREE in *.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _). pose proof M_EU as EU. pose proof M_EUS as EUS. pose proof M_EU80 as EU80.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl [(sp - 80, sp); (S + 48, S + 88)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold shad in BY. assert (SHBV : SHB = 2147450880) by reflexivity.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold strm_in, zs_pub in CELLS. cbn [app] in CELLS.
  carve_frame 80%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 80 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  (* the frame, 10 saves, s4 := -6, version != 0 *)
  zstep. do 10 lstep. zstep. zstep. if_false.
  (* the shadow base (GOT), version's shadow byte *)
  zstep. zstep. clear G1. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (u8ro_read bsegs mm (145856 / 8 + SHB) [b] 0 b (wz (18232 + SHB)) BY eq_refl ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD end.
  zstep. zstep. zstep. rewrite (sxb_small b) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)].
  - rewrite H0. if_false.
    (* stream_size == 112; version[0] == '1'; strm != 0; strm aligned (UBSan) *)
    zstep. zstep. if_false. zstep. zstep. zstep. if_false. zstep. if_false.
    zstep. rewrite ?(Zland7_mod8B S S8). zstep. if_false.
    (* strm->msg = Z_NULL *)
    zstep. zstep. zstep. zstep. zstep. if_false. lstep.
    (* zalloc == 0: zalloc = zcalloc, opaque = 0 *)
    zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. zstep. if_false.
    zstep. zstep. if_false. zstep. zstep. lstep.
    zstep. zstep. zstep. zstep. if_false. lstep.
    (* zfree == 0: zfree = zcfree *)
    zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. if_false.
    zstep. zstep. if_false. zstep. zstep. lstep.
    (* ZALLOC(opaque, 1, 7176): zcalloc -> malloc *)
    zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep.
    apply evt_done. eexists. exists a4. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
    split; [| exact ZS]. unfold strm_w1, zs_pub. cbn [app]. exact CELLS.
  - ifT. zstep. zstep. change (Z.land 145856 7) with 0. ifT_s.
    zstep. zstep. if_false. zstep. zstep. zstep. if_false. zstep. if_false.
    zstep. rewrite ?(Zland7_mod8B S S8). zstep. if_false.
    zstep. zstep. zstep. zstep. zstep. if_false. lstep.
    zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. zstep. if_false.
    zstep. zstep. if_false. zstep. zstep. lstep.
    zstep. zstep. zstep. zstep. if_false. lstep.
    zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. if_false.
    zstep. zstep. if_false. zstep. zstep. lstep.
    zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep.
    apply evt_done. eexists. eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
    split; [| exact ZS]. unfold strm_w1, zs_pub. cbn [app]. exact CELLS.
Qed.

(** leg 2: malloc's return (a0 = the block A) to memset(A, 0, 7176) *)
Lemma iinit14B_w2 : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) (A : Z) F fc (m : mem),
  0 < A -> A + 7176 <= lo ->
  evt bsegs (fun ms => ms = MS (mkR (wz IINIT_RA2) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz A) (wz 0) (wz 7176) a3 a4 a5 a6 a7
                   (wz 7176) (wz A) (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s8 s9 s10 s11
                   t3 t4 t5 t6)
              F (wz e_asan_memset) fc None m (seg_rom bsegs))
    (MS (mkR (wz IINIT_RA1) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz A) a1 a2 a3 a4 a5 a6 a7
             (wz 7176) s3 (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s8 s9 s10 s11
             t3 t4 t5 t6)
        F (ret_pc (wz IINIT_RA1)) fc None m (seg_rom bsegs)).
Proof using ni ai ti no ao to p1 p2 LO LOS SPH S8 SLO SHI SHS.
  intros until m. intros A0 ALO. rewrite (ret_pc_even IINIT_RA1) by (unfold IINIT_RA1; lia).
  unfold IINIT_RA1, IINIT_RA2, e_asan_memset in *.
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  zhide.
  zstep. if_false. zstep. zstep. zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** the zeroed state's head as inflateInit_'s stores and inflateReset2 / inflateReset access it (P/Z_ireset2's
    ireset14_pre layout, every value 0) *)
Definition hzB : list cell :=
  [C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0);
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)].
(** the head after inflateInit_'s stores: strm and mode HEAD, every other byte 0 *)
Definition irB_pre (S : Z) : list cell :=
  [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0);
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)].

Definition strm_w3 (jstate : word) (jdt0 jdt jad jrs : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 4 jdt0; CB 4 jdt; CB 8 jad; CB 8 jrs].

(** leg 3: the memset's return, the stores (UBSan alignment checks), to inflateReset2's entry *)
Lemma iinit14B_w3 : forall (Σ : rts RT) (f : Z) (k : nat) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (jstate : word) (jdt0 jdt jad jrs : list byte) (A : Z) F fc (m : mem),
  0 < A -> A mod 16 = 0 -> A + 7176 <= lo -> (S + 112 <= A \/ A + 7176 <= S) ->
  (A + 7176 <= shad S \/ shad S + 14 <= A) ->
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 7176) (rt_live RT Σ) ->
  In (f, k) (rt_frames RT Σ) -> f <= S -> S + 112 <= f + fs_size k - 8 ->
  mem_inv bsegs m -> stk bsegs m lo (sp + -80) ->
  rw_cells bsegs m S (strm_w3 jstate jdt0 jdt jad jrs) -> zsh bsegs m S 14 ->
  rw_cells bsegs m A hzB ->
  evt bsegs (fun ms => exists (m1 : mem),
      ms = MS (mkR (wz IINIT_RA3) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz S) (wz 15) (wz 16180) a3 a4 a5 a6 a7
                   (wz (S + 56)) (wz A) (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB))
                   (wz (Z.shiftr (S + 56) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
              F (wz IINIT_RST2) fc None m1 (seg_rom bsegs)
      /\ munch [(S + 56, S + 64); (A, A + 12)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -80)
      /\ rw_cells bsegs m1 S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 4 jdt0; CB 4 jdt; CB 8 jad; CB 8 jrs])
      /\ zsh bsegs m1 S 14
      /\ rw_cells bsegs m1 A (irB_pre S))
    (MS (mkR (wz IINIT_RA2) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz 7176) (wz A) (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s8 s9 s10 s11
             t3 t4 t5 t6)
        F (ret_pc (wz IINIT_RA2)) fc None m (seg_rom bsegs)).
Proof using AF ni ai ti no ao to p1 p2 LO LOS SPH S8 SLO SHI SHS.
  intros until m. intros A0 A16 ALO SA SHSA HA LOW IN INf Hf1 Hf2 MI ST CELLS ZS GA. rewrite (ret_pc_even IINIT_RA2) by (unfold IINIT_RA2; lia).
  unfold IINIT_RA2, IINIT_RA3, IINIT_RST2, ZA_ZCALLOC, ZA_ZCFREE in *.
  pose proof (fs_size_nonneg k) as FSZ.
  assert (AM : forall m', munch [(S + 56, S + 64); (A, A + 12)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact IN| lia]. }
  pose proof M_EU as EU. pose proof M_EUS as EUS. pose proof M_EU80 as EU80.
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  assert (A8 : A mod 8 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl [(S + 56, S + 64); (A, A + 12)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold strm_w3, zs_pub in CELLS. cbn [app] in CELLS. unfold hzB in GA.
  zhide.
  (* strm->state = state, with the UBSan alignment check of state *)
  zstep. zstep. zstep. zstep. zstep. if_false.
  zstep. rewrite ?(Zland7_mod8B A A8). lstep. zstep. if_false.
  (* state's shadow; state->strm = strm *)
  zstep. zstep. zstep. zstep. if_false. zstep. lstep.
  (* state->mode = HEAD *)
  zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. lstep.
  (* inflateReset2(strm, 15) *)
  zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  split; [unfold zs_pub; cbn [app]; exact CELLS|]. split; [exact ZS|].
  unfold irB_pre. exact GA.
Qed.

(** leg 4: inflateReset2 / inflateReset's return (a0 = Z_OK) to inflateInit_'s return *)
Lemma iinit14B_w4 : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (c8 c7 c6 c5 c4 c3 c2 c1 c0 cra s9 s10 s11 : word)
    (A : Z) F fc (m : mem),
  mem_inv bsegs m -> stk bsegs m lo (sp + -80) ->
  rw_cells bsegs m (sp + -80) (iinit_savedB c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  evt bsegs (fun ms => exists m1 : mem, ret_st cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 s9 s10 s11 (wz 0) m1 ms
      /\ m1 = m /\ stk bsegs m1 lo sp)
    (MS (mkR (wz IINIT_RA3) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz (S + 56)) (wz A) (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB))
             (wz (Z.shiftr (S + 56) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (wz IINIT_RA3)) fc None m (seg_rom bsegs)).
Proof using ni ai ti no ao to p1 p2 LO LOS SPH S8 SLO SHI SHS.
  intros until m. intros MI ST FR. rewrite (ret_pc_even IINIT_RA3) by (unfold IINIT_RA3; lia).
  unfold IINIT_RA3, iinit_savedB in *.
  pose proof M_EU as EU. pose proof M_EU80 as EU80.
  pose proof ST as (STa & STb & _).
  zhide.
  zstep. ifT. zstep. zstep. do 10 lstep.
  release_frame FR ST sp.
  zstep. zstep.
  apply evt_done. eexists. split; [unfold ret_st; do 16 eexists; reflexivity|].
  split; [reflexivity| exact ST].
Qed.

End Mid.
End IINIT.
