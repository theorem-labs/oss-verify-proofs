(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_dinit_kit Z_iinit_kit Z_ireset2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState RefInflateSafeTY ZApiInst ZTaintI.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import ZApi ZInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit Z_bkit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA Z_iimgA ZG_iinit_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_irep.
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

Definition ZA_INFLATE_INIT : Z := 0x9d644.
Definition IINIT_J0 : Z := 0x9d694.        (* li x13,112: after the version string's shadow check *)
Definition IINIT_RA1 : Z := 0x9d77c.       (* zalloc's return *)
Definition IINIT_RA_MEMSET : Z := 0x9d790. (* __asan_memset's return *)
Definition IINIT_IRESET2 : Z := 0x9d318.   (* inflateReset2 *)
Definition IINIT_IRESET : Z := 0x9cbf0.    (* inflateReset (inflateReset2 tail-jumps to it) *)
Definition IINIT_RA2 : Z := 0x9d7f0.       (* inflateReset2's return *)

Ltac br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Ltac br_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; br_norm; solve_cond_rec] end.
Ltac br_true := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true; [cbv iota| symmetry; br_norm; solve_cond_rec] end.

Lemma land_zx32_5 : Z.land (bv_unsigned (zx32 (wz 5))) 1 = 1.
Proof. unfold zx32. rewrite (unsigned_lit 5) by lia. change (5 mod 2 ^ 32) with 5. rewrite ?unsigned_lit by lia. reflexivity. Qed.

Lemma sx32_wz : forall v, - 2^31 <= v < 2^31 -> sx32 (wz v) = wz v.
Proof.
  intros v Hv. unfold sx32. apply bv_eq. rewrite !Z_to_bv_unsigned. f_equal.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 31) with 2147483648 in Hv. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.
Lemma swrap32_sub : forall x k c, c = 18446744073709551616 - k -> 0 <= k < 2^31 -> - 2^31 <= x - k < 2^31 -> bv_swrap 32 (x + c) = x - k.
Proof.
  intros x k c -> Hk H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 31) with 2147483648 in H, Hk. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

(* the rows ist14 / ist14_tail are B/ZG_iinit_kit's (1.4) *)

(* the 1.4 frame: s8 at sp - 80 up to ra at sp - 8 (no padding word) *)
Definition iinit14_saved (s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Section IINIT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section Mid.
Variables (sp lo S : Z) (gp tp s9 s10 s11 : word).
Variables (ni ai ti no ao to : Z) (p1 p2 : list byte).
Hypothesis LO : lo + 0x20000 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis S8 : S mod 8 = 0.
Hypothesis SLO : S + 112 <= lo.
Hypothesis SHI : 0x5f9d40 <= S.
Hypothesis SHS : S + 112 <= shad S \/ shad S + 14 <= S.

Variables (f : Z) (k : nat).
Hypothesis Hf1 : f <= S.
Hypothesis Hf2 : S + 112 <= f + fs_size k - 8.

Lemma M_EU : bv_unsigned (wz sp) = sp. Proof. apply unsigned_lit. lia. Qed.
Lemma M_EU80 : bv_unsigned (wz (sp + -80)) = sp + -80. Proof. apply unsigned_lit. lia. Qed.
Lemma M_EUS : bv_unsigned (wz S) = S. Proof. apply unsigned_lit. lia. Qed.

(* entry -> J0: the frame, Z_STREAM_ERROR's -6, version != NULL and its first byte's shadow check *)
Lemma iinit14_w0 : forall (ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 t3 t4 t5 t6 : word) (b : byte) F fc (m : mem),
  stk bsegs m lo sp -> client_consts m -> mem_inv bsegs m ->
  bytes_at bsegs m (shad A_ZVERSION) [b] -> sh_ok b A_ZVERSION ->
  evt bsegs (fun ms => exists (m1 : mem) (x13 x14 : word),
      ms = MS (mkR ra (wz (sp + -80)) gp tp t0 t1 t2 s0 s1 (wz S) (wz A_ZVERSION) (wz 112) x13 x14 a5 a6 a7 s2 s3 (wz (-6)) (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz IINIT_J0) fc None m1 (seg_rom bsegs)
      /\ munch [(sp - 80, sp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -80)
      /\ rw_cells bsegs m1 (sp + -80) (iinit14_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wz A_ZVERSION) (wz 112) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_INFLATE_INIT) fc None m (seg_rom bsegs)).
Proof using LO LOS SPH S8 SLO SHI SHS.
  intros until m. intros ST CC MI BY SHOK. unfold ZA_INFLATE_INIT, IINIT_J0, iinit14_saved, A_ZVERSION in *.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _). pose proof M_EU as EU.
  pose proof (munch_refl [(sp - 80, sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold shad in BY. assert (SHBV : SHB = 2147450880) by reflexivity.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  carve_frame 80%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 80 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.

  do 11 lstep. lstep. lstep. if_false.

  lstep. lstep. clear G1. lstep.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (u8ro_read bsegs mm (135008 / 8 + SHB) [b] 0 b (wz (16876 + SHB)) BY eq_refl ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD end.
  zstep. zstep. zstep. rewrite (sxb_small b) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)].
  - rewrite H0. if_false.
    apply evt_done. eexists. exists (wz (bv_unsigned b)), a4. rewrite H0. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
  - ifT. zstep. zstep. change (Z.land 135008 7) with 0. ifT_s.
    apply evt_done. eexists. exists (wz (bv_unsigned b)), (wz 0). split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

Definition strm_in (jmsg jstate : word) (jrest : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest].
Definition strm_w1 (jstate : word) (jrest : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 24 jrest].
Definition strm_w2 (A : Z) (jrest : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 24 jrest].

(* J0 -> malloc's entry through zcalloc: stream_size, version[0], strm != NULL, msg = NULL, the default zalloc / zfree,
   opaque = NULL, ZALLOC(opaque, 1, 7176) *)
Lemma iinit14_w1 : forall (Σ : rts RT) (ra t0 t1 t2 s0 s1 x13 x14 a5 a6 a7 s2 s3 s6 s7 s8 t3 t4 t5 t6 : word) (jmsg jstate : word) (jrest : list byte)
    F fc (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> stk bsegs m lo (sp + -80) ->
  rw_cells bsegs m S (strm_in jmsg jstate jrest) -> zsh bsegs m S 14 ->
  evt bsegs (fun ms => exists (m1 : mem),
      ms = MS (mkR (wz IINIT_RA1) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz 7176) (wz 1) (wz 7176) (wz ZA_ZCALLOC) x14 a5 a6 a7
                   (wz 7176) s3 (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz e_malloc) fc None m1 (seg_rom bsegs)
      /\ munch [(S + 48, S + 88)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -80)
      /\ rw_cells bsegs m1 S (strm_w1 jstate jrest) /\ zsh bsegs m1 S 14)
    (MS (mkR ra (wz (sp + -80)) gp tp t0 t1 t2 s0 s1 (wz S) (wz A_ZVERSION) (wz 112) x13 x14 a5 a6 a7 s2 s3 (wz (-6)) (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz IINIT_J0) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH S8 SLO SHI SHS.
  intros until m. intros MI HA ST CELLS ZS. unfold IINIT_J0, IINIT_RA1, e_malloc, A_ZVERSION, ZA_ZCALLOC, ZA_ZCFREE in *.
  pose proof ST as (STa & STb & _). pose proof M_EU as EU. pose proof M_EUS as EUS. pose proof M_EU80 as EU80.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl [(S + 48, S + 88)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  destruct (af_got_lib RT AF Σ m HA) as [GOT _].
  unfold strm_in, zs_pub in CELLS. cbn [app] in CELLS.
  zhide.
  (* li; bne stream_size; lbu version[0]; li; bne; beqz strm *)
  zstep. zstep. if_false. zstep. zstep. zstep. if_false. zstep. if_false.
  (* and; bnez (strm aligned) *)
  zstep. al8 S. zstep. if_false.
  (* msg = NULL at S + 48 *)
  zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  (* zalloc == 0 ? at S + 64 *)
  zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. zstep. if_false.
  zstep. zstep. if_false. zstep. zstep. lstep.
  (* opaque = NULL at S + 80 *)
  zstep. zstep. zstep. zstep. if_false. lstep.
  (* zfree == 0 ? at S + 72 *)
  zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. if_false. zstep. zstep. if_false. zstep. zstep. lstep.
  (* the reloaded shadow byte of S + 64; mv s4,a0; shadow of S + 80 *)
  zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. if_false.
  (* ld zalloc; ld opaque; lui; addw 7176; li 1; mv; jalr *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* zcalloc: mul; sll; srl; j malloc *)
  zstep. zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  split; [| exact ZS]. unfold strm_w1, zs_pub. cbn [app]. unfold ZA_ZCALLOC, ZA_ZCFREE. exact CELLS.
Qed.

(* malloc's return with the block A -> __asan_memset(A, 0, 7176)'s entry: beqz a0 (A != NULL); mv s3,a0; li a1,0;
   mv a2,s2 (7176); jal. No store. *)
Lemma iinit14_w2 : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s8 t3 t4 t5 t6 : word) (A : Z) F fc (m : mem),
  0 < A -> A < 2^47 ->
  evt bsegs (fun ms => ms = MS (mkR (wz IINIT_RA_MEMSET) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz A) (wz 0) (wz 7176) a3 a4 a5 a6 a7
                   (wz 7176) (wz A) (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz e_asan_memset) fc None m (seg_rom bsegs))
    (MS (mkR (wz IINIT_RA1) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz A) a1 a2 a3 a4 a5 a6 a7
             (wz 7176) s3 (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (wz IINIT_RA1)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros A0 AH. rewrite (ret_pc_even IINIT_RA1) by (unfold IINIT_RA1; lia).
  unfold IINIT_RA1, IINIT_RA_MEMSET, e_asan_memset.
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  zhide.
  zstep. if_false.
  zstep. zstep. zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(* __asan_memset's return -> inflateReset2(strm, 15)'s entry: strm->state = A, state->strm = strm, state->mode = HEAD
   (16180) on the zeroed block *)
Lemma iinit14_w2b : forall (Σ : rts RT) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word) (jstate : word) (jrest : list byte) (A : Z)
    F fc (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (f, k) (rt_frames RT Σ) ->
  In (A, 7176) (rt_live RT Σ) -> 0 < A -> A + 7176 <= lo -> A mod 16 = 0 ->
  (S + 112 <= A \/ A + 7176 <= S) -> (A + 7176 <= shad S \/ shad S + 14 <= A) ->
  rw_cells bsegs m S (strm_w1 jstate jrest) -> zsh bsegs m S 14 ->
  rw_cells bsegs m A (ist14 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) ->
  evt bsegs (fun ms => exists (m1 : mem),
      ms = MS (mkR (wz IINIT_RA2) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz S) (wz 15) (wz 16180) a3 a4 a5 a6 a7
                   (wz (S + 56)) (wz A) (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB))
                   (wz (Z.shiftr (S + 56) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
              F (wz IINIT_IRESET2) fc None m1 (seg_rom bsegs)
      /\ munch [(S + 56, S + 64); (A, A + 12)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1
      /\ rw_cells bsegs m1 S (strm_w2 A jrest) /\ zsh bsegs m1 S 14
      /\ rw_cells bsegs m1 A (ist14 S 16180 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
    (MS (mkR (wz IINIT_RA_MEMSET) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz A) a1 a2 a3 a4 a5 a6 a7
             (wz 7176) (wz A) (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (wz IINIT_RA_MEMSET)) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH S8 SLO SHI SHS Hf1 Hf2.
  intros until m. intros MI HA LOW INf IN RA ALO A16 SA SHA CELLS ZS GA. rewrite (ret_pc_even IINIT_RA_MEMSET) by (unfold IINIT_RA_MEMSET; lia).
  unfold IINIT_RA_MEMSET, IINIT_RA2, IINIT_IRESET2, ZA_ZCALLOC, ZA_ZCFREE in *.
  pose proof M_EU as EU. pose proof M_EUS as EUS. pose proof M_EU80 as EU80.
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof (fs_size_nonneg k) as FSZ.
  pose proof (munch_refl [(S + 56, S + 64); (A, A + 12)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(S + 56, S + 64); (A, A + 12)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact IN| lia]. }
  unfold strm_w1, zs_pub in CELLS. cbn [app] in CELLS. unfold ist14 in GA.
  zhide.
  (* s2 = S + 56; s8 = its shadow; the shadow check *)
  zstep. zstep. zstep. zstep. zstep. if_false.
  (* and a1,s3,7; sd s3 -> strm->state; bnez *)
  zstep. al8 A. lstep. zstep. if_false.
  (* the shadow check of A *)
  zstep. zstep. zstep. zstep. if_false.
  (* mv a0,s4; sd s4 -> state->strm *)
  zstep. lstep.
  (* the shadow check of A + 8 (lb) *)
  zstep. zstep. zstep. zstep. zstep. if_false.
  (* lui; add (16180); sw -> state->mode *)
  zstep. zstep. lstep.
  (* li a1,15; jal inflateReset2 *)
  zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [unfold strm_w2, zs_pub; cbn [app]; exact CELLS|].
  split; [exact ZS|]. unfold ist14. exact GA.
Qed.

(* inflateReset2(strm, 15): inflateStateCheck, wrap = 5 (15 >> 4) + 5, windowBits 15 & 15, the window is NULL (no
   free), wrap = reqwrap = 5, wbits = reqbits = 15, then the tail jump to inflateReset *)
Lemma iinit14_wr1 : forall (Σ : rts RT) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (jrest : list byte) (A : Z) F fc (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (f, k) (rt_frames RT Σ) ->
  In (A, 7176) (rt_live RT Σ) -> 0 < A -> A + 7176 <= lo -> A mod 16 = 0 ->
  (S + 112 <= A \/ A + 7176 <= S) -> (A + 7176 <= shad S \/ shad S + 14 <= A) ->
  client_consts m -> stk bsegs m lo (sp + -80) ->
  rw_cells bsegs m S (strm_w2 A jrest) -> zsh bsegs m S 14 ->
  rw_cells bsegs m A (ist14 S 16180 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) ->
  evt bsegs (fun ms => exists (x12 x13 x14 x15 x16 x17 : word) (m1 : mem),
      ms = MS (mkR (wz IINIT_RA2) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz S) (wz 15) x12 x13 x14 x15 x16 x17
                   (wz (S + 56)) (wz A) (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB))
                   (wz (Z.shiftr (S + 56) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
              F (wz IINIT_IRESET) fc None m1 (seg_rom bsegs)
      /\ munch [(sp + -160, sp + -80); (A + 16, A + 24); (A + 64, A + 72)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1
      /\ stk bsegs m1 lo (sp + -80)
      /\ rw_cells bsegs m1 S (strm_w2 A jrest) /\ zsh bsegs m1 S 14
      /\ rw_cells bsegs m1 A (ist14 S 16180 0 5 5 0 0 0 0 0 15 15 0 0 0 0 0 0 0 0))
    (MS (mkR (wz IINIT_RA2) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz S) (wz 15) (wz 16180) a3 a4 a5 a6 a7
             (wz (S + 56)) (wz A) (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB))
             (wz (Z.shiftr (S + 56) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
        F (wz IINIT_IRESET2) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH S8 SLO SHI SHS Hf1 Hf2.
  intros until m. intros MI HA LOW INf IN RA ALO A16 SA SHA CC ST CELLS ZS GA.
  unfold IINIT_RA2, IINIT_IRESET2, IINIT_IRESET, ZA_ZCALLOC, ZA_ZCFREE in *.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof M_EU as EU. pose proof M_EUS as EUS. pose proof M_EU80 as EU80.
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  assert (EU160 : bv_unsigned (wz (sp + -80 + -80)) = sp + -80 + -80) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof (fs_size_nonneg k) as FSZ.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp + -160, sp + -80); (A + 16, A + 24); (A + 64, A + 72)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(sp + -160, sp + -80); (A + 16, A + 24); (A + 64, A + 72)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exists A, 7176; split; [exact IN| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact IN| lia]. }
  unfold strm_w2, zs_pub in CELLS. cbn [app] in CELLS. unfold ist14 in GA.
  carve_frame 80%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 80 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  (* the frame: add sp,sp,-80; nine saves *)
  do 10 lstep.
  (* beqz strm; and; bnez (aligned) *)
  zstep. if_false. zstep. al8 S. zstep. if_false.
  (* auipc; ld (the GOT cell); ld s2 (the shadow base) *)
  lstep. lstep. clear G1. lstep.
  (* zalloc != NULL *)
  zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. if_false.
  (* zfree != NULL *)
  zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. if_false.
  (* state != NULL, aligned, its shadow, state->strm == strm *)
  zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. al8 A. zstep. if_false.
  zstep. zstep. zstep. zstep. if_false.
  zstep. zstep. if_false.
  (* state->mode in [HEAD, SYNC] *)
  zstep. zstep. zstep. zstep. zstep. if_false.
  zstep. try rewrite (sx32_wz 16180) by lia. zstep. zstep. zstep. try rewrite (swrap32_sub 16180 16180 _ eq_refl) by lia. zstep. zstep. br_false.
  (* state = strm->state again (its shadow re-read) *)
  zstep. zstep. if_false. zstep.
  (* windowBits 15 >= 0: wrap = (15 >> 4) + 5, 15 < 48 so windowBits &= 15, windowBits != 0 *)
  zstep. if_false.
  zstep. zstep. zstep. br_false.
  zstep. zstep. zstep. br_true.
  (* windowBits & ~7 == 8 *)
  zstep. zstep. zstep. br_false.
  (* state != NULL and aligned (the window test's base) *)
  zstep. if_false. zstep. al8 A. zstep. if_false.
  (* window: its shadow, the load (NULL), beqz -> no free *)
  zstep. zstep. zstep. zstep. zstep. if_false.
  zstep. zstep. zstep. br_true.
  (* wrap = 5 *)
  zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  (* reqwrap = 5 *)
  zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  (* wbits = 15 *)
  zstep. zstep. zstep. zstep. if_false. lstep.
  (* reqbits = 15 *)
  zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  (* the epilogue: nine reloads, add sp,sp,80; the tail jump to inflateReset *)
  do 9 zstep. zstep.
  release_frame FR ST (sp + -80).
  zstep.
  apply evt_done. do 7 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  split; [unfold strm_w2, zs_pub; cbn [app]; exact CELLS|].
  split; [exact ZS|]. unfold ist14. exact GA.
Qed.

(* the stream before / after inflateReset: data_type (4 bytes, NEW at 1.4: inflateResetKeep zeroes it), its pad,
   adler, reserved *)
Definition strm_w3_14 (A tin tout : Z) (jdt : word) (jpad : list byte) (jad : word) (jrs : list byte) : list cell :=
  zs_pub ni ai tin no ao tout p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0);
                                        C4 jdt; CB 4 jpad; C8 jad; CB 8 jrs].

(* inflateReset (entered by inflateReset2's tail jump, ra = RA2): inflateStateCheck, wbits == reqbits (no free),
   wrap = reqwrap, wsize = whave = wnext = 0, then inflateResetKeep: inflateStateCheck, total = total_in = total_out
   = 0, msg = NULL, data_type = 0, adler = wrap & 1, mode = HEAD, last = havedict = 0, flags = -1, dmax = 32768,
   head = NULL, hold = bits = 0, lencode = distcode = next = codes, sane = 1, back = -1; return 0 to RA2 *)
Lemma iinit14_wr2 : forall (Σ : rts RT) (t0 t1 t2 x12 x13 x14 x15 x16 x17 t3 t4 t5 t6 : word)
    (jdt jad : word) (jpad jrs : list byte) (ti0 to0 A : Z) F fc (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (f, k) (rt_frames RT Σ) ->
  In (A, 7176) (rt_live RT Σ) -> 0 < A -> A + 7176 <= lo -> A mod 16 = 0 ->
  (S + 112 <= A \/ A + 7176 <= S) -> (A + 7176 <= shad S \/ shad S + 14 <= A) ->
  client_consts m -> stk bsegs m lo (sp + -80) ->
  rw_cells bsegs m S (strm_w3_14 A ti0 to0 jdt jpad jad jrs) -> zsh bsegs m S 14 ->
  rw_cells bsegs m A (ist14 S 16180 0 5 5 0 0 0 0 0 15 15 0 0 0 0 0 0 0 0) ->
  rw_cells bsegs m (A + 7160) (ist14_tail 0 0) ->
  evt bsegs (fun ms => exists (y11 y12 y13 y14 y15 y16 y17 : word) (m1 : mem),
      ms = MS (mkR (wz IINIT_RA2) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz 0) y11 y12 y13 y14 y15 y16 y17
                   (wz (S + 56)) (wz A) (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB))
                   (wz (Z.shiftr (S + 56) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
              F (ret_pc (wz IINIT_RA2)) fc None m1 (seg_rom bsegs)
      /\ munch [(sp + -224, sp + -80); (S + 16, S + 24); (S + 40, S + 56); (S + 88, S + 104); (A + 8, A + 36); (A + 48, A + 64);
                (A + 72, A + 84); (A + 96, A + 108); (A + 120, A + 136); (A + 160, A + 168); (A + 7160, A + 7168)] m m1
      /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -80)
      /\ rw_cells bsegs m1 S (strm_w3_14 A 0 0 (wz 0) jpad (wz 1) jrs) /\ zsh bsegs m1 S 14
      /\ rw_cells bsegs m1 A (ist14 S 16180 0 5 5 0 (-1) 32768 0 0 15 15 0 0 0 0 0 (A + 1384) (A + 1384) (A + 1384))
      /\ rw_cells bsegs m1 (A + 7160) (ist14_tail 1 (-1)))
    (MS (mkR (wz IINIT_RA2) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz S) (wz 15) x12 x13 x14 x15 x16 x17
             (wz (S + 56)) (wz A) (wz S) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB))
             (wz (Z.shiftr (S + 56) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
        F (wz IINIT_IRESET) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH S8 SLO SHI SHS Hf1 Hf2.
  intros until m. intros MI HA LOW INf IN RA ALO A16 SA SHA CC ST CELLS ZS GA GT.
  unfold IINIT_RA2, IINIT_IRESET, ZA_ZCALLOC, ZA_ZCFREE in *.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof M_EU as EU. pose proof M_EUS as EUS. pose proof M_EU80 as EU80.
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  assert (EU224 : bv_unsigned (wz (sp + -80 + -144)) = sp + -80 + -144) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof (fs_size_nonneg k) as FSZ.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp + -224, sp + -80); (S + 16, S + 24); (S + 40, S + 56); (S + 88, S + 104); (A + 8, A + 36); (A + 48, A + 64);
                          (A + 72, A + 84); (A + 96, A + 108); (A + 120, A + 136); (A + 160, A + 168); (A + 7160, A + 7168)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(sp + -224, sp + -80); (S + 16, S + 24); (S + 40, S + 56); (S + 88, S + 104); (A + 8, A + 36); (A + 48, A + 64);
                                 (A + 72, A + 84); (A + 96, A + 108); (A + 120, A + 136); (A + 160, A + 168); (A + 7160, A + 7168)] m m' ->
               wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    do 3 (apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf| lia]|]).
    do 6 (apply wclient_cons; [intros x Hx; right; right; left; exists A, 7176; split; [exact IN| lia]|]).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact IN| lia]. }
  unfold strm_w3_14, zs_pub in CELLS. cbn [app] in CELLS. unfold ist14 in GA. unfold ist14_tail in GT.
  carve_frame 144%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 144 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  (* the frame: add sp,sp,-144; thirteen saves *)
  do 14 lstep.
  (* li s0,-2; beqz strm; aligned *)
  zstep. zstep. if_false. zstep. al8 S. zstep. if_false.
  (* auipc; ld (the GOT cell); ld s7 (the shadow base) *)
  lstep. lstep. clear G1. lstep.
  (* inflateStateCheck: zalloc, zfree, state, state->strm, mode *)
  zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. al8 A. zstep. if_false.
  zstep. zstep. zstep. zstep. if_false.
  zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. if_false.
  zstep. try rewrite (sx32_wz 16180) by lia. zstep. zstep. zstep. try rewrite (swrap32_sub 16180 16180 _ eq_refl) by lia. zstep. zstep. br_false.
  (* state = strm->state (re-read), not NULL, aligned *)
  zstep. zstep. if_false. zstep. zstep. if_false. zstep. al8 A. zstep. if_false.
  (* wbits == reqbits: no free *)
  zstep. zstep. zstep. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. br_true.
  (* wrap = reqwrap *)
  zstep. zstep. zstep. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  (* wsize = whave = wnext = 0 *)
  zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  (* inflateResetKeep's inflateStateCheck *)
  zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. zstep. if_false. zstep. zstep. if_false. zstep. al8 A. zstep. if_false.
  zstep. zstep. zstep. zstep. if_false.
  zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. if_false.
  zstep. try rewrite (sx32_wz 16180) by lia. zstep. try rewrite (swrap32_sub 16180 16180 _ eq_refl) by lia. zstep. zstep. br_false.
  (* state->total = 0; strm->total_out = strm->total_in = 0; msg = NULL; data_type = 0 *)
  zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  (* wrap != 0: adler = wrap & 1 *)
  zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. if_false. zstep. try rewrite land_zx32_5. lstep.
  (* mode = HEAD; last = 0; havedict = 0; flags = -1; dmax = 32768 *)
  zstep. zstep. if_false.
  zstep. zstep. zstep. lstep.
  zstep. zstep. zstep. zstep. if_false. lstep.
  zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. lstep.
  zstep. zstep. zstep. zstep. if_false. zstep. zstep. lstep.
  (* head = NULL; hold = 0; bits = 0 *)
  zstep. zstep. zstep. zstep. if_false. lstep.
  zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  zstep. zstep. zstep. zstep. zstep. if_false. lstep.
  (* next = distcode = lencode = codes (state + 1384) *)
  zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. lstep.
  zstep. zstep. zstep. zstep. if_false. lstep.
  zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. zstep. lstep.
  (* sane = 1; back = -1; return 0 *)
  zstep. zstep. zstep. zstep. if_false. zstep. lstep.
  zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. lstep.
  (* mv a0,s0; thirteen reloads; add sp,sp,144; ret *)
  zstep. do 13 zstep. zstep.
  release_frame FR ST (sp + -80).
  zstep.
  apply evt_done. do 8 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  split; [unfold strm_w3_14, zs_pub; cbn [app]; exact CELLS|].
  split; [exact ZS|]. split; [unfold ist14; exact GA| unfold ist14_tail; exact GT].
Qed.

(* inflateReset2's return (0) -> inflateInit_'s return: beqz a0 (taken); li s4,0; mv a0,s4; the ten reloads;
   add sp,sp,80; ret *)
Lemma iinit14_w3 : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 t3 t4 t5 t6 : word)
    (c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  mem_inv bsegs m -> stk bsegs m lo (sp + -80) ->
  rw_cells bsegs m (sp + -80) (iinit14_saved c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  evt bsegs (fun ms => exists m1 : mem, ret_st cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 s9 s10 s11 (wz 0) m1 ms
      /\ munch [(sp - 80, sp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo sp)
    (MS (mkR (wz IINIT_RA2) (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz 0) a1 a2 a3 a4 a5 a6 a7
             x18 x19 x20 x21 x22 x23 x24 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (wz IINIT_RA2)) fc None m (seg_rom bsegs)).
Proof using LO LOS SPH S8 SHI.
  intros until m. intros MI ST FR. rewrite (ret_pc_even IINIT_RA2) by (unfold IINIT_RA2; lia).
  unfold IINIT_RA2, iinit14_saved in *.
  pose proof M_EU as EU. pose proof M_EU80 as EU80. pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - 80, sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zhide.
  zstep. br_true. zstep. zstep.
  do 10 lstep. lstep.
  release_frame FR ST sp.
  lstep.
  apply evt_done. eexists. split; [unfold ret_st; do 16 eexists; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact ST].
Qed.

End Mid.
End IINIT.
