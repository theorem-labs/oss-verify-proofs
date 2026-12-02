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
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_irep Z_ikit Z_ireset2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface Zlib_iface Zh_kit ZA_kit Z_dimgA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require ZG_dview.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac ir_br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Local Ltac ir_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; ir_br_norm; solve_cond_rec] end.
Local Ltac ir_true := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true; [cbv iota| symmetry; ir_br_norm; solve_cond_rec] end.
Local Ltac ir_pc := lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "IR_PC" pc end.
(* a branch not taken / taken; zstep already folds a branch whose condition is a literal, so both pass through when
   no `if` is left (a wrong fold then fails at the next zstep, at a wrong pc) *)
Local Ltac bf := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_false | ir_false ] | _ => idtac end.
Local Ltac bt := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_true | ir_true ] | _ => idtac end.
(* two closed byte lists, equal byte for byte (vm_compute can leave two equal bytes with unequal range proofs) *)
Local Ltac ir_beq := vm_compute;
  repeat (lazymatch goal with |- _ :: _ = _ :: _ => apply (f_equal2 (@cons _)); [apply bv_eq; vm_compute; reflexivity|] end);
  reflexivity.
(* a shadow check: addi / srli / add / lb(u), then bne (not taken) *)
Local Ltac ir_chk := zstep; zstep; zstep; zstep; zstep; bf.

Definition ZA_IRESET : Z := 0x9bd5c.        (* inflateReset; prologue addi sp,-144 + 13 saves at 40..136 *)
Definition IR_MSET_RA : Z := 0x9c050.       (* the return site of `jal ra, e_asan_memset` at 0x9bffc *)

(** the post at inflateReset's return: P/Z_ireset2's ireset14_post_st at asegs, plus the stream's shadow *)
Definition ireset14A_post_st (S As lo : Z) (ni ai no ao : Z) (p1 p2 jdt jrs : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' S (zs_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); C4 (wz 0); CB 4 jdt; C8 (wz 1); CB 8 jrs])
    /\ zsh asegs m' S 14
    /\ rw_cells asegs m' As (ireset14_post S As)
    /\ rw_cells asegs m' (As + 7160) [C8 (wz 18446744069414584321); C4 (wz 0); C4 (wz 0)].

Definition ir_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition ireset14_preA (S : Z) : list cell :=
  [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz 5); C4 (wz 5); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 15); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0);
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)].

Lemma ir_cells_congr : forall m A cs cs', cells_bytes cs = cells_bytes cs' ->
  cells_size cs = cells_size cs' -> cells_wf cs' -> rw_cells asegs m A cs -> rw_cells asegs m A cs'.
Proof.
  intros m A cs cs' Hb Hs Hw Hr.
  unfold rw_cells, cells_at, wr_at in *.
  destruct Hr as [[_ Hb0] Hwr].
  rewrite Hs in Hwr. rewrite Hb in Hb0.
  split; [split; [exact Hw | exact Hb0] | exact Hwr].
Qed.

Lemma ir_cells_mid : forall m A pre mid mid' post, cells_bytes mid = cells_bytes mid' ->
  cells_size mid = cells_size mid' -> cells_wf mid' ->
  rw_cells asegs m A (pre ++ mid ++ post) -> rw_cells asegs m A (pre ++ mid' ++ post).
Proof.
  intros m A pre mid mid' post Hb Hs Hw H.
  apply (ir_cells_congr m A (pre ++ mid ++ post)); [rewrite !cells_bytes_app, Hb; reflexivity| rewrite !cells_size_app, Hs; reflexivity| | exact H].
  destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [H1 H23]. apply cells_wf_app in H23. destruct H23 as [_ H3].
  apply cells_wf_app. split; [exact H1|]. apply cells_wf_app. split; [exact Hw| exact H3].
Qed.

Definition IR_MID (S As lo : Z) (ni ai ti no ao to : Z) (p1 p2 jdt0 jdt jad jrs : list byte)
    (ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (m m1 : mem) : Prop :=
  x8 = wz As /\ x18 = wz (As + 16) /\ x19 = wz (Z.shiftr (As + 8) 3 + SHB) /\ x20 = wz S /\ x22 = wz SHB
  /\ (exists j : list byte, rw_cells asegs m1 (bv_unsigned sp - 144) (CB 40 j :: ir_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
  /\ rw_cells asegs m1 S (zs_pub ni ai 0 no ao to p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); C4 (wz 0); CB 4 jdt; CB 8 jad; CB 8 jrs])
  /\ zsh asegs m1 S 14
  /\ rw_cells asegs m1 As (ireset14_preA S) /\ rw_cells asegs m1 (As + 7160) [C8 (wz 0); C4 (wz 0); C4 (wz 0)].

(** the state's shadow comes from ART, not from a zsh plus separations.  The separation
    (As + 7176 <= shad As \/ shad As + 897 <= As) is NOT derivable from the art_facts (a live chunk is only kept off
    [0x10000, SEGTOP_A) and below the stack), so the state's shadow loads go by ZA_kit's solve_load_shz second arm:
    AF + `AM : forall m', munch W m m' -> wmono asegs m m' -> ART RT Σ m'` + MU + WM + `In (As, 7176) (rt_live RT Σ)`
    (build AM from ART_of_munch with a wclient over W, as the 1.3.1 proof of iinit_w3 does).  The stream's shadow
    stays a zsh (its separations from As come from af_fshadow_apart). *)
Section IR.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** the common premises at inflateReset's entry (from my head leg 3: a0 = S, ra = 0x9c660, every other register free) *)
Definition IR_PRE (Σ : rts RT) (f : Z) (k : nat) (S As lo : Z) (ni ai ti no ao to : Z) (p1 p2 jdt0 jdt jad jrs : list byte) (sp : word) (m : mem) : Prop :=
  stk asegs m lo (bv_unsigned sp) /\ lo + 144 + 64 <= bv_unsigned sp /\ 0x7fff7f800000 <= lo /\ bv_unsigned sp + 16 <= 2^47
  /\ client_consts m /\ mem_inv asegs m
  /\ S mod 8 = 0 /\ 0x61a000 <= S /\ S + 112 <= lo /\ (S + 112 <= shad S \/ shad S + 14 <= S)
  (* af_live_range gives only the disjunction for a live chunk, not 0x5fa000 <= As *)
  /\ 0 < As /\ As mod 16 = 0 /\ (As + 7176 <= 0x10000 \/ 0x61a000 <= As) /\ As + 7176 <= lo /\ (As + 7176 <= shad S \/ shad S + 14 <= As)
  /\ (S + 112 <= As \/ As + 7176 <= S)
  /\ ART RT Σ m /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ In (As, 7176) (rt_live RT Σ)
  /\ In (f, k) (rt_frames RT Σ) /\ f <= S /\ S + 112 <= f + fs_size k - 8
  /\ rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 4 jdt0; CB 4 jdt; CB 8 jad; CB 8 jrs])
  /\ zsh asegs m S 14
  /\ rw_cells asegs m As (ireset14_pre S) /\ rw_cells asegs m (As + 7160) [C8 (wz 0); C4 (wz 0); C4 (wz 0)].

Lemma ir_AM : forall (Σ : rts RT) (f : Z) (k : nat) (S As lo sp : Z) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> sp + 16 <= 2^47 -> In (As, 7176) (rt_live RT Σ) ->
  In (f, k) (rt_frames RT Σ) -> f <= S -> S + 112 <= f + fs_size k - 8 ->
  forall m', munch [(lo, sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m m' -> wmono asegs m m' -> ART RT Σ m'.
Proof using AF.
  intros Σ f k S As lo sp m HA LOW SPH IN INf fS Sf m' MU' WM'.
  apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
  apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists As, 7176; split; [exact IN| lia]|].
  apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists As, 7176. split; [exact IN| lia].
Qed.

(** leg 1: inflateReset's entry to its memset call (FIXED statement) *)
Lemma ireset14A_w1 : forall (Σ : rts RT) (f : Z) (k : nat) (S As lo : Z) (ni ai ti no ao to : Z) (p1 p2 jdt0 jdt jad jrs : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  IR_PRE Σ f k S As lo ni ai ti no ao to p1 p2 jdt0 jdt jad jrs sp m ->
  evt asegs (fun ms => exists (m1 : mem) (x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      ms = MS (mkR (wz IR_MSET_RA) (wz (bv_unsigned sp - 144)) gp tp x5 x6 x7 x8 x9 (wz (S + 40)) (wz 0) (wz 16) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz e_asan_memset) fc None m1 (seg_rom asegs)
      /\ IR_MID S As lo ni ai ti no ao to p1 p2 jdt0 jdt jad jrs ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 m m1
      /\ munch [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
      /\ stk asegs m1 lo (bv_unsigned sp - 144)
      /\ wr_at asegs m1 (S + 40) 16)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_IRESET) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros PRE.
  destruct PRE as (ST & LOSP & LOS & SPH & CC & MI & S8 & SHI & SLO & SHS & As0 & As16 & AsHI & AsLO & AsSH & SAs
                   & HA & LOW & IN & INf & fS & Sf & CELLS & ZS & GA & GT).
  unfold ZA_IRESET, IR_MSET_RA, e_asan_memset, ZA_ZCALLOC, ZA_ZCFREE in *.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _).
  pose proof (bv_unsigned_in_range _ sp) as SPR.
  pose proof (shad_range S ltac:(lia)) as SRS. pose proof (shad_range As ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRS, SRA.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  pose proof (ir_AM Σ f k S As lo (bv_unsigned sp) m HA LOW SPH IN INf fS Sf) as AM.
  unfold zs_pub in CELLS. cbn [app] in CELLS.
  unfold ireset14_pre in GA.
  (* the 8-byte words at +24 and +72 as two 4-byte cells each (the ASan code stores them as two sw) *)
  apply (ir_cells_mid m As [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz 5); C4 (wz 5)] [C8 (wz 0)] [C4 (wz 0); C4 (wz 0)]) in GA;
    [| ir_beq| vm_compute; reflexivity| cbn; tauto].
  apply (ir_cells_mid m As [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz 5); C4 (wz 5); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0);
                            C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 15)] [C8 (wz 0)] [C4 (wz 0); C4 (wz 0)]) in GA;
    [| ir_beq| vm_compute; reflexivity| cbn; tauto].
  cbn [app] in GA.
  carve_frame 144%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 144 _ [] [40; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  (* the frame and the 13 saves *)
  zstep. do 13 lstep.
  (* li a2,-2; strm == NULL? *)
  zstep. zstep. bf.
  (* the shadow base (GOT) *)
  zstep. zstep. clear G1. zstep.
  (* inflateStateCheck: zalloc, zfree, state, state->strm, mode *)
  ir_chk. zstep. zstep. bf.
  ir_chk. zstep. zstep. bf.
  ir_chk. zstep. zstep. bf.
  zstep. zstep. zstep. zstep. bf. zstep. zstep. bf.
  ir_chk. zstep. zstep. zstep. zstep. zstep. zstep. bf.
  (* inflateReset: the window bits compare (wbits == reqbits: no free) *)
  zstep. zstep. bf. zstep.
  ir_chk. zstep. zstep. zstep. zstep. zstep. zstep. bf. zstep. zstep. bt.
  (* wrap = reqwrap; wsize = whave = wnext = 0 *)
  ir_chk. zstep. zstep. zstep. zstep. zstep. zstep. bf. lstep.
  ir_chk. lstep.
  ir_chk. lstep.
  ir_chk. lstep.
  (* inflateResetKeep: inflateStateCheck again *)
  zstep. zstep. bf. zstep. zstep. bf.
  zstep. zstep. bf. zstep. zstep. bf.
  zstep. zstep. bf. zstep. zstep. bf.
  zstep. zstep. zstep. zstep. bf. zstep. zstep. bf.
  ir_chk. zstep. zstep. zstep. zstep. bf.
  (* state->total = 0; strm->total_in = 0; strm->data_type = 0 *)
  ir_chk. lstep.
  ir_chk. lstep.
  ir_chk. zstep. zstep. lstep.
  (* the memset call *)
  zstep. zstep. zstep. zstep.
  assert (E5 : sx32 (wz 5) = wz 5) by reflexivity. rewrite ?E5 in GA.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (WS : wr_at asegs mm S 112) by (destruct CELLS as [_ W]; exact W) end.
  apply evt_done. do 25 eexists. split; [reflexivity|].
  split.
  { unfold IR_MID. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exists (firstn 40 junk); exact FR|].
    split; [exact CELLS|]. split; [exact ZS|]. split; [exact GA| exact GT]. }
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  apply (wr_at_sub _ S 112); [exact WS| lia| lia| lia].
Qed.

(** leg 2: from the memset's return to inflateReset's return (FIXED statement): the memset kept every callee-saved
    register and returned a0 = S + 40; the other caller-saved registers are free.
    the interceptor contract (RT_iface.icpt_post: rt_pres_ex over aclient) promises agreement only on
    CLIENT addresses outside [S+40, S+56), so leg 2 gets that agreement on the regions below (the frame, the stream
    around the hole, the state, the stream's shadow), not a munch over all memory; the state's shadow comes from
    ART RT Σ m2 (it is not a client address); and the post is relative to m2, the memory after the memset (I chain
    the client agreement m -> m1 -> m2 -> m' in the top). *)
Lemma ireset14A_w2 : forall (Σ : rts RT) (f : Z) (k : nat) (S As lo : Z) (ni ai ti no ao to : Z) (p1 p2 jdt0 jdt jad jrs : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m m1 m2 : mem),
  IR_PRE Σ f k S As lo ni ai ti no ao to p1 p2 jdt0 jdt jad jrs sp m ->
  IR_MID S As lo ni ai ti no ao to p1 p2 jdt0 jdt jad jrs ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 m m1 ->
  munch [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m m1 -> wmono asegs m m1 ->
  (forall a, (bv_unsigned sp - 144 <= a < bv_unsigned sp) \/ (S <= a < S + 40) \/ (S + 56 <= a < S + 112)
             \/ (As <= a < As + 7176) \/ (shad S <= a < shad S + 14) -> m2 (wa a) = m1 (wa a)) ->
  wmono asegs m1 m2 -> mem_inv asegs m2 -> stk asegs m2 lo (bv_unsigned sp - 144) -> ART RT Σ m2 ->
  bytes_at asegs m2 (S + 40) (repeat z8 16) ->
  evt asegs (ireset14A_post_st S As lo ni ai no ao p1 p2 jdt jrs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m2)
    (MS (mkR (wz IR_MSET_RA) (wz (bv_unsigned sp - 144)) gp tp t0 t1 t2 x8 x9 (wz (S + 40)) a1 a2 a3 a4 a5 a6 a7
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz IR_MSET_RA) fc None m2 (seg_rom asegs)).
Proof.
  intros until m2. intros PRE MID MU1 WM1 AG WM2 MI2 ST HA2 BZ.
  destruct PRE as (ST0 & LOSP & LOS & SPH & _ & _ & S8 & SHI & SLO & SHS & As0 & As16 & AsHI & AsLO & AsSH & SAs
                   & _ & LOW & IN & INf & fS & Sf & _ & _ & _ & _).
  destruct MID as (E8 & E18 & E19 & E20 & E22 & (j & FR1) & CELLS1 & ZS1 & GA1 & GT1). subst x8 x18 x19 x20 x22.
  clear ST0 MU1 WM1.
  unfold IR_MSET_RA, ZA_ZCALLOC, ZA_ZCFREE in *.
  pose proof (bv_unsigned_in_range _ sp) as SPR.
  pose proof (shad_range S ltac:(lia)) as SRS. pose proof (shad_range As ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRS, SRA.
  (* m1 -> m2 over the regions the memset kept *)
  assert (FR : rw_cells asegs m2 (bv_unsigned sp - 144) (CB 40 j :: ir_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (ZG_dview.rw_cells_agree asegs m1 m2 _ _ FR1). intros a Ha. apply AG. left. cbn [ir_saved cells_size csize] in Ha. lia. }
  clear FR1.
  unfold zs_pub in CELLS1. cbn [app] in CELLS1.
  apply (proj1 (rw_cells_app m1 S [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz 0); C8 (wz no); C4 (wz ao); CB 4 p2] _)) in CELLS1.
  destruct CELLS1 as [C1a C1b]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in C1b.
  apply (proj1 (rw_cells_app m1 (S + 40) [C8 (wz to); C8 (wz 0)] _)) in C1b.
  destruct C1b as [C1m C1c]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in C1c.
  replace (S + 40 + 16) with (S + 56) in C1c by lia.
  assert (C2a : rw_cells asegs m2 S [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz 0); C8 (wz no); C4 (wz ao); CB 4 p2]).
  { apply (ZG_dview.rw_cells_agree asegs m1 m2 _ _ C1a). intros a Ha. apply AG. right; left. cbn [cells_size csize] in Ha. lia. }
  assert (C2c : rw_cells asegs m2 (S + 56) [C8 (wz As); C8 (wz 602504); C8 (wz 602520); C8 (wz 0); C4 (wz 0); CB 4 jdt; CB 8 jad; CB 8 jrs]).
  { apply (ZG_dview.rw_cells_agree asegs m1 m2 _ _ C1c). intros a Ha. apply AG. right; right; left. cbn [cells_size csize] in Ha. lia. }
  assert (C2m : rw_cells asegs m2 (S + 40) [C8 (wz 0); C8 (wz 0)]).
  { destruct C1m as [_ (W1 & W2 & W3)]. split; [split; [cbn; tauto| exact BZ]|].
    split; [exact W1|]. split; [exact W2|]. intros i Hi. apply WM2. apply W3. exact Hi. }
  clear C1a C1c C1m.
  assert (ZS : zsh asegs m2 S 14).
  { apply (zsh_agree asegs m1 m2 S 14 ZS1). intros a Ha. apply AG. right; right; right; right. lia. }
  clear ZS1.
  assert (GA : rw_cells asegs m2 As (ireset14_preA S)).
  { apply (ZG_dview.rw_cells_agree asegs m1 m2 _ _ GA1). intros a Ha. apply AG. right; right; right; left. cbn [ireset14_preA cells_size csize] in Ha. lia. }
  assert (GT : rw_cells asegs m2 (As + 7160) [C8 (wz 0); C4 (wz 0); C4 (wz 0)]).
  { apply (ZG_dview.rw_cells_agree asegs m1 m2 _ _ GT1). intros a Ha. apply AG. right; right; right; left. cbn [cells_size csize] in Ha. lia. }
  clear GA1 GT1 AG.
  (* the 8-byte word at +7160 as two 4-byte cells (sane = 1, back = -1 are two sw) *)
  apply (ir_cells_mid m2 (As + 7160) [] [C8 (wz 0)] [C4 (wz 0); C4 (wz 0)]) in GT; [| ir_beq| vm_compute; reflexivity| cbn; tauto].
  cbn [app] in GT. unfold ireset14_preA in GA. unfold ir_saved in FR.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m2) as MU.
  pose proof (wmono_refl asegs m2) as WM.
  pose proof (ir_AM Σ f k S As lo (bv_unsigned sp) m2 HA2 LOW SPH IN INf fS Sf) as AM.
  zhide.
  (* if (state->wrap) strm->adler = state->wrap & 1 *)
  zstep. zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  ir_chk. zstep. lstep.
  (* mode = HEAD; last = 0; havedict = 0; flags = -1; dmax = 32768; head = NULL; hold = 0; bits = 0 *)
  zstep. zstep. bf.
  zstep. zstep. zstep. lstep.
  zstep. zstep. zstep. zstep. bf. lstep.
  ir_chk. lstep.
  ir_chk. zstep. zstep. lstep.
  zstep. zstep. zstep. zstep. bf. zstep. zstep. lstep.
  zstep. zstep. zstep. zstep. bf. lstep.
  ir_chk. lstep.
  ir_chk. lstep.
  (* lencode = distcode = next = codes *)
  ir_chk. zstep. zstep. lstep.
  zstep. zstep. zstep. zstep. bf. lstep.
  ir_chk. zstep. zstep. zstep. lstep.
  (* sane = 1; back = -1 *)
  zstep. zstep. zstep. zstep. bf. zstep. lstep.
  ir_chk. zstep. zstep. lstep.
  (* return Z_OK: a0 = 0, the 13 restores, the frame, ret *)
  zstep.
  do 13 zstep.
  zstep.
  release_frame FR ST (bv_unsigned sp).
  zstep.
  replace (bv_unsigned sp - 144 + 144) with (bv_unsigned sp) by lia. rewrite Z_to_bv_bv_unsigned.
  (* the cells back to the post's cut: mode + last, havedict + flags, wsize + whave, sane + back as 8-byte words *)
  apply (ir_cells_mid _ As [C8 (wz S)] [C4 (wz 16180); C4 (wz 0)] [C8 (wz 16180)]) in GA; [| ir_beq| vm_compute; reflexivity| cbn; tauto].
  apply (ir_cells_mid _ As [C8 (wz S); C8 (wz 16180); C4 (wz 5); C4 (wz 5)] [C4 (wz 0); C4 (wz (-1))] [C8 (wz (-4294967296))]) in GA;
    [| ir_beq| vm_compute; reflexivity| cbn; tauto].
  apply (ir_cells_mid _ As [C8 (wz S); C8 (wz 16180); C4 (wz 5); C4 (wz 5); C8 (wz (-4294967296)); C4 (wz 32768); C4 (wz 0);
                            C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 15)] [C4 (wz 0); C4 (wz 0)] [C8 (wz 0)]) in GA;
    [| ir_beq| vm_compute; reflexivity| cbn; tauto].
  cbn [app] in GA.
  apply (ir_cells_mid _ (As + 7160) [] [C4 (wz 1); C4 (wz (-1))] [C8 (wz 18446744069414584321)]) in GT; [| ir_beq| vm_compute; reflexivity| cbn; tauto].
  cbn [app] in GT.
  assert (EAD : Z.land (bv_unsigned (zx32 (wz 5))) 1 = 1) by reflexivity. rewrite ?EAD in C2c.
  apply evt_done. unfold ireset14A_post_st. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  split.
  { unfold zs_pub. cbn [app].
    apply (proj2 (rw_cells_app _ S [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz 0); C8 (wz no); C4 (wz ao); CB 4 p2] _)). split; [exact C2a|].
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
    apply (proj2 (rw_cells_app _ (S + 40) [C8 (wz 0); C8 (wz 0)] _)). split; [exact C2m|].
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
    replace (S + 40 + 16) with (S + 56) by lia. exact C2c. }
  split; [exact ZS|]. split; [unfold ireset14_post; exact GA| exact GT].
Qed.
End IR.
