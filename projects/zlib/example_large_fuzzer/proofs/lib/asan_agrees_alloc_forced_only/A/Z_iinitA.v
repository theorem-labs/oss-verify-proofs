(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: written or adapted for zlib/example_large_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_dinit_kit Z_iinit_kit Z_ireset2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState RefInflateSafeTY ZApiInst ZTaintI.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZInst.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_irep ZA_kit Z_dimgA Z_iimgA Z_zriA ZG_iinit_kit.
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

Definition ZA_INFLATE_INIT : Z := 0x9c81c.
Definition IINIT2_ENTRY : Z := 0x9c430.
Definition IINIT_RA1 : Z := 0x9c56c.
Definition IINIT_RA2 : Z := 0x9c58c.

Ltac br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Ltac br_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; br_norm; solve_cond_rec] end.
Ltac br_true := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true; [cbv iota| symmetry; br_norm; solve_cond_rec] end.

Definition iinit_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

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
Hypothesis SHI : 0x61a000 <= S.
Hypothesis SHS : S + 112 <= shad S \/ shad S + 14 <= S.

Lemma M_EU : bv_unsigned (wz sp) = sp. Proof. apply unsigned_lit. lia. Qed.
Lemma M_EU112 : bv_unsigned (wz (sp + -112)) = sp + -112. Proof. apply unsigned_lit. lia. Qed.
Lemma M_EUS : bv_unsigned (wz S) = S. Proof. apply unsigned_lit. lia. Qed.

Definition strm_in (jmsg jstate : word) (jrest : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest].
Definition strm_w1 (jstate : word) (jrest : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 24 jrest].

(** leg 1: inflateInit_ and inflateInit2_ up to malloc's entry (through zcalloc) *)
Lemma iinit14_w1 : forall (ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (b : byte)
    (jmsg jstate : word) (jrest : list byte) F fc (m : mem),
  stk asegs m lo sp -> client_consts m -> mem_inv asegs m ->
  bytes_at asegs m (shad A_ZVERSION) [b] -> sh_ok b A_ZVERSION ->
  rw_cells asegs m S (strm_in jmsg jstate jrest) -> zsh asegs m S 14 ->
  evt asegs (fun ms => exists (m1 : mem) (x16 : word) (j : list byte),
      ms = MS (mkR (wz IINIT_RA1) (wz (sp + -112)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz 7176) (wz 1) (wz 7176) (wz ZA_ZCALLOC) (wz (-6)) (wz 112) x16 a7
                   s2 (wz S) (wz (S + 64)) s5 (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s9 (wz (Z.shiftr (S + 64) 3 + SHB)) (wz 15)
                   t3 t4 t5 t6)
              F (wz e_malloc) fc None m1 (seg_rom asegs)
      /\ munch [(sp - 112, sp); (S + 48, S + 88)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp + -112)
      /\ rw_cells asegs m1 (sp + -112) (CB 8 j :: iinit_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells asegs m1 S (strm_w1 jstate jrest) /\ zsh asegs m1 S 14)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wz A_ZVERSION) (wz 112) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_INFLATE_INIT) fc None m (seg_rom asegs)).
Proof using ni ai ti no ao to p1 p2 LO LOS SPH S8 SLO SHI SHS.
  intros until m. intros ST CC MI BY SHOK CELLS ZS.
  unfold ZA_INFLATE_INIT, IINIT_RA1, iinit_saved, A_ZVERSION, e_malloc, ZA_ZCALLOC, ZA_ZCFREE in *.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _). pose proof M_EU as EU. pose proof M_EUS as EUS. pose proof M_EU112 as EU112.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl [(sp - 112, sp); (S + 48, S + 88)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold shad in BY. assert (SHBV : SHB = 2147450880) by reflexivity.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold strm_in, zs_pub in CELLS. cbn [app] in CELLS.
  carve_frame 112%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 112 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  (* inflateInit_: mv a3,a2; mv a2,a1; li a1,15; j inflateInit2_ *)
  zstep. zstep. zstep. zstep.
  (* inflateInit2_: the frame, 13 saves, li a4,-6, version != 0 *)
  zstep. do 13 lstep. zstep. zstep. if_false.
  (* the shadow base (GOT), version's shadow byte *)
  zstep. zstep. clear G1. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (u8ro_read asegs mm (135008 / 8 + SHB) [b] 0 b (wz (16876 + SHB)) BY eq_refl ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD end.
  zstep. zstep. zstep. rewrite (sxb_small b) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)].
  - rewrite H0. if_false.
    (* stream_size == 112; version[0] == '1'; strm != 0 *)
    zstep. zstep. if_false. zstep. zstep. zstep. if_false. zstep. if_false.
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
    apply evt_done. eexists. exists a6, (firstn 8 junk). split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
    split; [| exact ZS]. unfold strm_w1, zs_pub. cbn [app]. exact CELLS.
  - ifT. zstep. zstep. change (Z.land 135008 7) with 0. ifT_s.
    zstep. zstep. if_false. zstep. zstep. zstep. if_false. zstep. if_false.
    zstep. zstep. zstep. zstep. zstep. if_false. lstep.
    zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. zstep. if_false.
    zstep. zstep. if_false. zstep. zstep. lstep.
    zstep. zstep. zstep. zstep. if_false. lstep.
    zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. if_false.
    zstep. zstep. if_false. zstep. zstep. lstep.
    zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep.
    apply evt_done. eexists. eexists. exists (firstn 8 junk). split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
    split; [| exact ZS]. unfold strm_w1, zs_pub. cbn [app]. exact CELLS.
Qed.

(** leg 2: malloc's return (a0 = the block A) to the first memset, memset(A + 8, 0, 7168) *)
Lemma iinit14_w2 : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s9 t3 t4 t5 t6 : word) (A : Z) F fc (m : mem),
  0 < A -> A + 7176 <= lo ->
  evt asegs (fun ms => ms = MS (mkR (wz IINIT_RA2) (wz (sp + -112)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz (A + 8)) (wz 0) (wz 7168) a3 a4 a5 a6 a7
                   (wz A) (wz S) (wz (S + 64)) (wz (A + 8)) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s9 (wz (Z.shiftr (S + 64) 3 + SHB)) (wz 15)
                   t3 t4 t5 t6)
              F (wz e_asan_memset) fc None m (seg_rom asegs))
    (MS (mkR (wz IINIT_RA1) (wz (sp + -112)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz A) a1 a2 a3 a4 a5 a6 a7
             s2 (wz S) (wz (S + 64)) s5 (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s9 (wz (Z.shiftr (S + 64) 3 + SHB)) (wz 15)
             t3 t4 t5 t6)
        F (ret_pc (wz IINIT_RA1)) fc None m (seg_rom asegs)).
Proof using ni ai ti no ao to p1 p2 LO LOS SPH S8 SLO SHI SHS.
  intros until m. intros A0 ALO. rewrite (ret_pc_even IINIT_RA1) by (unfold IINIT_RA1; lia).
  unfold IINIT_RA1, IINIT_RA2, e_asan_memset in *.
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  zhide.
  zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** the state's bytes 8..168 right after the memset, one cell per access width of inflateInit2_'s stores and of
    inflateReset (= P/Z_ireset2's ireset14_pre from byte 8 on, every value 0) *)
Definition hz_tailA : list cell :=
  [C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0);
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)].

Definition strm_w3 (jstate : word) (jdt0 jdt jad jrs : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 4 jdt0; CB 4 jdt; CB 8 jad; CB 8 jrs].

(** leg 3: the first memset's return, inflateInit2_'s stores, to inflateReset's entry (its pre = IR_PRE's cells) *)
Lemma iinit14_w3 : forall (Σ : rts RT) (f : Z) (k : nat) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9 t3 t4 t5 t6 : word) (jstate : word) (jdt0 jdt jad jrs j0 : list byte) (A : Z) F fc (m : mem),
  0 < A -> A mod 16 = 0 -> A + 7176 <= lo -> (S + 112 <= A \/ A + 7176 <= S) ->
  (A + 7176 <= shad S \/ shad S + 14 <= A) ->
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 7176) (rt_live RT Σ) ->
  In (f, k) (rt_frames RT Σ) -> f <= S -> S + 112 <= f + fs_size k - 8 ->
  mem_inv asegs m -> stk asegs m lo (sp + -112) ->
  rw_cells asegs m S (strm_w3 jstate jdt0 jdt jad jrs) -> zsh asegs m S 14 ->
  rw_cells asegs m A [CB 8 j0] -> rw_cells asegs m (A + 8) hz_tailA ->
  evt asegs (fun ms => exists (m1 : mem),
      ms = MS (mkR (wz 0x9c6b0) (wz (sp + -112)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz S) (wz (A + 64)) (wz 15) (wz 0) (wz 0) a5 a6 a7
                   (wz A) (wz (S + 56)) (wz (-2)) (wz (A + 8)) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB))
                   (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 64) 3 + SHB)) (wz 15) t3 t4 t5 t6)
              F (wz 0x9bd5c) fc None m1 (seg_rom asegs)
      /\ munch [(S + 56, S + 64); (A, A + 72)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp + -112)
      /\ rw_cells asegs m1 S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 4 jdt0; CB 4 jdt; CB 8 jad; CB 8 jrs])
      /\ zsh asegs m1 S 14
      /\ rw_cells asegs m1 A (ireset14_pre S))
    (MS (mkR (wz IINIT_RA2) (wz (sp + -112)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz S) (wz (S + 64)) (wz (A + 8)) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s9 (wz (Z.shiftr (S + 64) 3 + SHB)) (wz 15)
             t3 t4 t5 t6)
        F (ret_pc (wz IINIT_RA2)) fc None m (seg_rom asegs)).
Proof using AF ni ai ti no ao to p1 p2 LO LOS SPH S8 SLO SHI SHS.
  intros until m. intros A0 A16 ALO SA SHSA HA LOW IN INf Hf1 Hf2 MI ST CELLS ZS GA GT. rewrite (ret_pc_even IINIT_RA2) by (unfold IINIT_RA2; lia).
  pose proof (fs_size_nonneg k) as FSZ.
  (* the state's shadow loads read ART (ZA_kit.solve_load_shz's second arm), as in the 1.3.1 proof of iinit_w3 *)
  assert (AM : forall m', munch [(S + 56, S + 64); (A, A + 72)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact IN| lia]. }  unfold IINIT_RA2, ZA_ZCALLOC, ZA_ZCFREE in *.
  pose proof M_EU as EU. pose proof M_EUS as EUS. pose proof M_EU112 as EU112.
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl [(S + 56, S + 64); (A, A + 72)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold strm_w3, zs_pub in CELLS. cbn [app] in CELLS. unfold hz_tailA in GT.
  zhide.
  (* strm->state = state *)
  zstep. zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  (* state->strm = strm *)
  zstep. zstep. zstep. zstep. if_false. zstep. lstep.
  (* state->mode = HEAD *)
  zstep. zstep. zstep. zstep. if_false. zstep. zstep. lstep.
  (* inflateReset2's checks: zalloc / zfree set, windowBits 15 >= 0, < 48, wrap 5, (15 & -8) == 8 *)
  zstep. zstep. if_false. zstep. zstep. zstep. if_false.
  zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. if_false. zstep. zstep. zstep. if_false. zstep. zstep. zstep. ifT.
  zstep. zstep. zstep. if_false.
  (* wrap, reqwrap, wbits, reqbits *)
  zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  (* jal inflateReset *)
  zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  split; [unfold zs_pub; cbn [app]; exact CELLS|]. split; [exact ZS|].
  unfold ireset14_pre.
  change [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz 5); C4 (wz 5); C8 (wz 0); C4 (wz 0); C4 (wz 0);
          C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 15); C8 (wz 0); C4 (wz 0); C4 (wz 0);
          C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0);
          C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)]
    with ([C8 (wz S)] ++ [C4 (wz 16180); C4 (wz 0); C4 (wz 5); C4 (wz 5); C8 (wz 0); C4 (wz 0); C4 (wz 0);
          C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 15); C8 (wz 0); C4 (wz 0); C4 (wz 0);
          C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0);
          C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)]).
  apply rw_cells_app. split; [exact GA|]. cbn [cells_size csize]. replace (A + Z.of_nat (8 + 0)) with (A + 8) by lia.
  exact GT.
Qed.

(** leg 4: inflateReset's return (a0 = Z_OK) to inflateInit2_'s return *)
Lemma iinit14_w4 : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) (j : list byte)
    (A : Z) F fc (m : mem),
  mem_inv asegs m -> stk asegs m lo (sp + -112) ->
  rw_cells asegs m (sp + -112) (CB 8 j :: iinit_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  evt asegs (fun ms => exists m1 : mem, ret_st cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) m1 ms
      /\ m1 = m /\ stk asegs m1 lo sp)
    (MS (mkR (wz 0x9c6b0) (wz (sp + -112)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz (S + 56)) (wz (-2)) (wz (A + 8)) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB))
             (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 64) 3 + SHB)) (wz 15) t3 t4 t5 t6)
        F (ret_pc (wz 0x9c6b0)) fc None m (seg_rom asegs)).
Proof using ni ai ti no ao to p1 p2 LO LOS SPH S8 SLO SHI SHS.
  intros until m. intros MI ST FR. rewrite (ret_pc_even 0x9c6b0) by lia.
  unfold iinit_saved in *.
  pose proof M_EU as EU. pose proof M_EU112 as EU112.
  pose proof ST as (STa & STb & _).
  zhide.
  zstep. zstep. ifT. zstep. zstep.
  zstep. do 13 lstep.
  release_frame FR ST sp.
  zstep. zstep.
  apply evt_done. eexists. split; [unfold ret_st; do 16 eexists; reflexivity|].
  split; [reflexivity| exact ST].
Qed.

End Mid.
End IINIT.
