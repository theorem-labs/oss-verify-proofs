(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import KitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require RLook.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require RLook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Definition GLK : Z := 0xa41f8.
Definition GLK_TST : Z := 0xa425c.
Definition GLK_AV : Z := 0xa42a0.
Definition GLK_AV2 : Z := 0xa4500.
Definition GLK_IR : Z := 0xa4330.
Definition INFLATERESET_A : Z := 0xa60d0.
Definition GLK_M1 : Z := 0xa4390.
Definition GLK_M2 : Z := 0xa43c0.
Definition GLK_MS : Z := 0xa4440.
Definition GLK_II : Z := 0xa4458.
Definition GZ_AVAIL_A : Z := 0xa5c80.
Definition INFLATEINIT2_A : Z := 0xa67a4.
(** gz_look's ZLIB_VERSION literal "1.3.1" in .rodata. *)
Definition GLK_ZVER : Z := 0x23f40.

Lemma glk_zx32_wz : forall v, 0 <= v < 2 ^ 32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof. intros v Hv. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

(** [want * 2] as [sll 33; srl 32] computes it. *)
Lemma glk_dbl : forall w, 0 <= w < 2 ^ 30 -> (w ≪ 33 mod 18446744073709551616) ≫ 32 = w * 2.
Proof.
  intros w Hw. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 33) with 8589934592.
  rewrite Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 32) with 4294967296.
  replace (w * 8589934592) with (w * 2 * 4294967296) by lia. apply Z.div_mul. lia.
Qed.

(** gz_look's frame from its sp: s10 down to s0, then ra. *)
Definition glk_frame (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra : word) : list cell :=
  [C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].


Lemma glk_recast : forall m A cs cs', rw_cells asegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells asegs m A cs'.
Proof.
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

(** A read handle's model head as [RLook.glk_hd] (junk and again as word cells), and back (RLook's, at [asegs]). *)
Lemma glk_hd_ofA : forall {ptr DS IS : Type} (g : gzst ptr DS IS) m A have nxt pos mode fd path size want inp outp
                         direct how start eof past level strategy reset skip seek err msg p pad1,
  g_mode g = GZ_READ ->
  rw_cells asegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                        reset skip seek err msg (pad0_14 g p) pad1) ->
  rw_cells asegs m A (RLook.glk_hd have nxt pos mode fd path size want inp outp direct (g_junk g) how (g_again g) start eof
                        past level strategy reset skip err msg (firstn 4 p) (firstn 4 (skipn 12 p)) pad1).
Proof.
  intros ptr DS IS g m A have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset
         skip seek err msg p pad1 Hm H.
  assert (L : (16 <= length p)%nat) by (eapply head_cells_pad0_len; exact H).
  destruct (RLook.glk_runs_len p L) as (L1 & L2 & L3 & L4).
  pose proof H as [[W _] _].
  rewrite (RLook.glk_pad0_split g p L) in H, W.
  destruct (RLook.glk_pad0_4444 g _ _ _ _ L1 L2 L3 L4) as (E1 & E2 & E3 & E4).
  unfold gz_head in H, W. rewrite E1, E2, E3, E4, Hm, Z.eqb_refl in H, W.
  eapply glk_recast; [exact H| |].
  - unfold RLook.glk_hd. cbn [cells_wf cell_wf] in W |- *. tauto.
  - unfold RLook.glk_hd. cbn [cells_bytes cbytes]. reflexivity.
Qed.

Lemma glk_hd_toA : forall {ptr DS IS : Type} (g : gzst ptr DS IS) m A have nxt pos mode fd path size want inp outp
                         direct how start eof past level strategy reset skip seek err msg p pad1,
  g_mode g = GZ_READ -> (16 <= length p)%nat ->
  rw_cells asegs m A (RLook.glk_hd have nxt pos mode fd path size want inp outp direct (g_junk g) how (g_again g) start eof
                        past level strategy reset skip err msg (firstn 4 p) (firstn 4 (skipn 12 p)) pad1) ->
  rw_cells asegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                        reset skip seek err msg (pad0_14 g p) pad1).
Proof.
  intros ptr DS IS g m A have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset
         skip seek err msg p pad1 Hm L H.
  destruct (RLook.glk_runs_len p L) as (L1 & L2 & L3 & L4).
  pose proof H as [[W _] _].
  rewrite (RLook.glk_pad0_split g p L).
  destruct (RLook.glk_pad0_4444 g _ _ _ _ L1 L2 L3 L4) as (E1 & E2 & E3 & E4).
  eapply glk_recast; [exact H| |].
  - unfold gz_head. rewrite E1, E2, E3, E4, Hm, Z.eqb_refl. unfold RLook.glk_hd in W. cbn [cells_wf cell_wf] in W |- *.
    rewrite le4_length14. tauto.
  - unfold gz_head, RLook.glk_hd. rewrite E1, E2, E3, E4, Hm, Z.eqb_refl. cbn [cells_bytes cbytes]. reflexivity.
Qed.

Section Walks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A : Z) (have nxt pos mode fd path want direct how start eof past level strategy reset skip seek err msg : Z).
Variables (pad0 pad1 : list byte) (ti no ao to : Z) (zp1 zp2 : list byte).
Variables (ag : Z) (pa pd : list byte).

Local Notation head size inp outp :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek err msg
           pad0 pad1).
Local Notation ghd size inp outp d jk hw :=
  (RLook.glk_hd have nxt pos mode fd path size want inp outp d jk hw ag start eof past level strategy reset skip err msg
                pa pd pad1).
Local Notation zpub ni ai := (zs_head ni ai ti no ao to zp1 zp2).

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.

(** The buffers exist: to the direct / junk test. *)
Lemma glk_wnz : forall (Σ : rts RT) (usp lo size inp outp ni : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk asegs m lo usp -> lo <= usp - 96 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells asegs m A (head size inp outp) -> rw_cells asegs m (A + 136) (zpub ni 0) ->
  size <> 0 -> - 2 ^ 31 <= size < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (m' : mem) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (mkR ra (wz (usp + -96)) gp tp t0' t1' t2' (wz A) (wz (A + 136)) a0' a1' a2' a3' a4' a5' a6' a7'
                    (wz (A + 40)) s3 s4 s5 (wz SHB) (wz ((A + 40) ≫ 3 + SHB)) s8 s9 s10 s11 t3' t4' t5' t6')
               F (wz GLK_TST) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' (usp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra)
      /\ stk asegs m' lo (usp + -96)
      /\ rw_cells asegs m' A (head size inp outp) /\ rw_cells asegs m' (A + 136) (zpub ni 0)
      /\ munch [(usp - 96, usp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc GLK m).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH ZP Hsz Hszr MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GLK, GLK_TST, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gz_head in GH. unfold zs_head in ZP.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 96, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 96, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 96%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 96 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 13 lstep.
  do 9 zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. brf K1;
    [first [apply mod64_int_eq_l in K1; [exfalso; lia | lia | lia]
           | exfalso; apply Hsz; clear - K1 Hszr; Z.div_mod_to_equations; lia] |].
  apply evt_done. do 16 eexists. split; [reflexivity|].
  split; [unfold glk_frame; exact FR|]. split; [exact ST|]. split; [exact GH|]. split; [exact ZP|].
  split; [first [exact MU | replace (usp - 96) with (usp + -96) by lia; exact MU]|]. split; [exact WM| exact MI].
Qed.

(** gz_avail returned [r] (the first site): -1 at once, or 0 with avail_in still 0; the saved registers back. *)
Lemma glk_waft : forall (Σ : rts RT) (usp lo ni r : Z)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11
     t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -96) (glk_frame cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cra) ->
  stk asegs m lo (usp + -96) -> lo <= usp - 96 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells asegs m (A + 136) (zpub ni 0) -> (r = 0 \/ r = -1) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word,
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz r) a1' a2' a3' a4' a5' a6' a7' cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 s11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m (seg_rom asegs)
      /\ stk asegs m lo usp)
    (MS (mkR (wz GLK_AV) (wz (usp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz r) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GLK_AV) fc None m (seg_rom asegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo ZP Hr MI.
  unfold GLK_AV, glk_frame in *. unfold zs_head in ZP.
  destruct Hr as [-> | ->].
  - zstep. zstep. zstep. first [if_lit | br K0].
    do 5 zstep. first [if_lit | br K1].
    zstep. zstep. first [if_lit | br K2].
    do 2 zstep. do 14 zstep. release_frame FR ST usp.
    apply evt_done. do 14 eexists. split; [reflexivity| exact ST].
  - zstep. zstep. zstep. first [if_lit | br K0].
    do 14 zstep. release_frame FR ST usp.
    apply evt_done. do 14 eexists. split; [reflexivity| exact ST].
Qed.

(** No buffers yet: to malloc(want). *)
Lemma glk_wz1 : forall (Σ : rts RT) (usp lo inp outp ni : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk asegs m lo usp -> lo <= usp - 96 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells asegs m A (head 0 inp outp) -> rw_cells asegs m (A + 136) (zpub ni 0) ->
  0 < want < 2 ^ 30 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (mkR (wz GLK_M1) (wz (usp + -96)) gp tp t0' t1' t2' (wz A) (wz (A + 136)) (wz want)
                    a1' a2' a3' a4' a5' a6' a7' (wz (A + 40)) s3 s4 (wz (A + 44)) (wz SHB)
                    (wz ((A + 40) ≫ 3 + SHB)) s8 s9 (wz ((A + 44) ≫ 3 + SHB)) s11 t3' t4' t5' t6')
               F (wz e_malloc) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' (usp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra)
      /\ stk asegs m' lo (usp + -96)
      /\ rw_cells asegs m' A (head 0 inp outp) /\ rw_cells asegs m' (A + 136) (zpub ni 0)
      /\ munch [(usp - 96, usp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc GLK m).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH ZP Hw MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GLK, GLK_M1, e_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gz_head in GH. unfold zs_head in ZP.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 96, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 96, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 96%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 96 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 13 lstep.
  do 9 zstep. first [if_lit | br K0].
  zstep. zstep. zstep. first [if_lit | br K1].
  do 5 zstep. first [if_lit | br K2].
  do 2 zstep. rewrite glk_zx32_wz by lia.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [unfold glk_frame; exact FR|]. split; [exact ST|]. split; [exact GH|]. split; [exact ZP|].
  split; [first [exact MU | replace (usp - 96) with (usp + -96) by lia; exact MU]|]. split; [exact WM| exact MI].
Qed.

(** in = the first block; to malloc(want * 2). *)
Lemma glk_wz2 : forall (Σ : rts RT) (usp lo inp outp ni pin : Z)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s8 s9 s11 t3 t4 t5 t6
     : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -96) (glk_frame cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cra) ->
  stk asegs m lo (usp + -96) -> lo <= usp - 96 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells asegs m A (head 0 inp outp) -> rw_cells asegs m (A + 136) (zpub ni 0) ->
  0 < want < 2 ^ 30 -> 0 < pin < 2 ^ 47 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (mkR (wz GLK_M2) (wz (usp + -96)) gp tp t0' t1' t2' (wz A) (wz (A + 136)) (wz (want * 2))
                    a1' a2' a3' a4' a5' a6' a7' (wz (A + 40)) (wz (A + 48)) s4 (wz (A + 44)) (wz SHB)
                    (wz ((A + 40) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB)) s9 (wz ((A + 44) ≫ 3 + SHB)) s11
                    t3' t4' t5' t6')
               F (wz e_malloc) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' (usp + -96) (glk_frame cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cra)
      /\ stk asegs m' lo (usp + -96)
      /\ rw_cells asegs m' A (head 0 pin outp) /\ rw_cells asegs m' (A + 136) (zpub ni 0)
      /\ munch [(A, A + 136)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (MS (mkR (wz GLK_M1) (wz (usp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz pin) a1 a2 a3 a4 a5 a6 a7
             (wz (A + 40)) s3 s4 (wz (A + 44)) (wz SHB) (wz ((A + 40) ≫ 3 + SHB)) s8 s9 (wz ((A + 44) ≫ 3 + SHB)) s11
             t3 t4 t5 t6)
        F (wz GLK_M1) fc None m (seg_rom asegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP Hw Hpin MI.
  unfold GLK_M1, GLK_M2, e_malloc, glk_frame in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  do 5 zstep. first [if_lit | br K0].
  ls.
  do 2 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  do 3 zstep. rewrite glk_dbl by lia.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact ST|]. split; [exact GH|]. split; [exact ZP|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** out = the second block; size = want, avail_in = 0, next_in = NULL; to __asan_memset(strm + 64, 0, 24). *)
Lemma glk_wz3 : forall (Σ : rts RT) (usp lo outp ni pin pout : Z)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s9 s11 t3 t4 t5 t6
     : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -96) (glk_frame cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cra) ->
  stk asegs m lo (usp + -96) -> lo <= usp - 96 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells asegs m A (head 0 pin outp) -> rw_cells asegs m (A + 136) (zpub ni 0) ->
  0 < want < 2 ^ 30 -> 0 < pin < 2 ^ 47 -> 0 < pout < 2 ^ 47 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (m' : mem) (t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (mkR (wz GLK_MS) (wz (usp + -96)) gp tp t0' t1' t2' (wz A) (wz (A + 136)) (wz (A + 200)) (wz 0) (wz 24)
                    a3' a4' a5' a6' a7' (wz (A + 40)) (wz (A + 48)) (wz (A + 56)) (wz (A + 44)) (wz SHB)
                    (wz ((A + 40) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 56) ≫ 3 + SHB))
                    (wz ((A + 44) ≫ 3 + SHB)) s11 t3' t4' t5' t6')
               F (wz e_asan_memset) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' (usp + -96) (glk_frame cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cra)
      /\ stk asegs m' lo (usp + -96)
      /\ rw_cells asegs m' A (head want pin pout) /\ rw_cells asegs m' (A + 136) (zpub 0 0)
      /\ munch [(A, A + 184)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (MS (mkR (wz GLK_M2) (wz (usp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz pout) a1 a2 a3 a4 a5 a6 a7
             (wz (A + 40)) (wz (A + 48)) s4 (wz (A + 44)) (wz SHB) (wz ((A + 40) ≫ 3 + SHB))
             (wz ((A + 48) ≫ 3 + SHB)) s9 (wz ((A + 44) ≫ 3 + SHB)) s11 t3 t4 t5 t6)
        F (wz GLK_M2) fc None m (seg_rom asegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP Hw Hpin Hpout MI.
  unfold GLK_M2, GLK_MS, e_asan_memset, glk_frame in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(A, A + 184)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 184)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  do 5 zstep. first [if_lit | br K0].
  ls.
  do 2 zstep. first [if_lit | br K1].
  zstep. zstep. brf K2; [exfalso; clear - K2 Hpin; Z.div_mod_to_equations; lia|].
  zstep. brf K3; [exfalso; clear - K3 Hpout; Z.div_mod_to_equations; lia|].
  do 2 zstep. first [if_lit | br K4].
  zstep. zstep. rewrite sx32_wz by lia. zstep. first [if_lit | br K5].
  ls.
  do 5 zstep. first [if_lit | br K6].
  ls.
  do 4 zstep. first [if_lit | br K7].
  zstep. ls.
  do 3 zstep.
  apply evt_done. do 13 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact ST|]. split; [exact GH|]. split; [exact ZP|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** to inflateInit2_(strm, 31, "1.3.1", 112). *)
Lemma glk_wz4 : forall (usp : Z)
    (gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv asegs m ->
  evt asegs (fun ms' => exists a4' a5' a6' a7' : word,
      ms' = MS (mkR (wz GLK_II) (wz usp) gp tp t0 t1 t2 s0 (wz (A + 136)) (wz (A + 136)) (wz 31) (wz GLK_ZVER) (wz 112)
                    a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz INFLATEINIT2_A) fc None m (seg_rom asegs))
    (MS (mkR (wz GLK_MS) (wz usp) gp tp t0 t1 t2 s0 (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6)
        F (wz GLK_MS) fc None m (seg_rom asegs)).
Proof using.
  intros until m. intros MI.
  unfold GLK_MS, GLK_II, INFLATEINIT2_A, GLK_ZVER.
  do 6 zstep.
  apply evt_done. do 4 eexists. reflexivity.
Qed.

(** inflateInit2_ returned Z_OK: on to the direct / junk test (registers untouched). *)
Lemma glk_wz5 : forall (usp : Z)
    (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv asegs m ->
  evt asegs (fun ms' =>
      ms' = MS (mkR ra (wz usp) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz 0) a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz GLK_TST) fc None m (seg_rom asegs))
    (MS (mkR ra (wz usp) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GLK_II) fc None m (seg_rom asegs)).
Proof using.
  intros until m. intros MI.
  unfold GLK_II, GLK_TST.
  zstep. first [if_lit | br K0].
  apply evt_done. reflexivity.
Qed.


(** The direct / junk test, direct <> -1 and junk = -1 (auto-detect at the start): to gz_avail(state). *)
Lemma glk_tst_avail : forall (Σ : rts RT) (usp size inp outp ni d : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (ghd size inp outp d (-1) how) -> rw_cells asegs m (A + 136) (zpub ni 0) ->
  (d = 0 \/ d = 1) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word,
      ms' = MS (mkR (wz GLK_AV) (wz usp) gp tp t0' t1' t2' (wz A) (wz (A + 136)) (wz A) a1' a2' a3' a4' a5' a6' a7'
                    (wz (A + 64)) (wz (A + 68)) s4 (wz ((A + 64) ≫ 3 + SHB)) (wz SHB) (wz ((A + 68) ≫ 3 + SHB))
                    s8 s9 s10 s11 t3' t4' t5' t6')
               F (wz GZ_AVAIL_A) fc None m (seg_rom asegs))
    (MS (mkR ra (wz usp) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz SHB) s7
             s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GLK_TST) fc None m (seg_rom asegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA IN GH ZP Hd MI.
  unfold GLK_TST, GLK_AV, GZ_AVAIL_A, RLook.glk_hd in *. unfold zs_head in ZP.
  destruct Hd as [-> | ->].
  - do 5 zstep. first [if_lit | br K0].
    do 4 zstep. rewrite sx32_wz by lia. first [if_lit | br K1].
    do 4 zstep. first [if_lit | br K2].
    do 2 zstep. rewrite sx32_wz by lia. first [if_lit | br K3].
    do 2 zstep.
    apply evt_done. do 14 eexists. reflexivity.
  - do 5 zstep. first [if_lit | br K0].
    do 4 zstep. rewrite sx32_wz by lia. first [if_lit | br K1].
    do 4 zstep. first [if_lit | br K2].
    do 2 zstep. rewrite sx32_wz by lia. first [if_lit | br K3].
    do 2 zstep.
    apply evt_done. do 14 eexists. reflexivity.
Qed.

(** direct = -1, junk = -1 (a 'G' handle's first look): to inflateReset(strm). *)
Lemma glk_tst_reset : forall (Σ : rts RT) (usp size inp outp ni : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (ghd size inp outp (-1) (-1) how) -> rw_cells asegs m (A + 136) (zpub ni 0) ->
  mem_inv asegs m ->
  evt asegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word,
      ms' = MS (mkR (wz GLK_IR) (wz usp) gp tp t0' t1' t2' (wz A) (wz (A + 136)) (wz (A + 136)) a1' a2' a3' a4' a5' a6' a7'
                    (wz (A + 64)) (wz (A + 68)) s4 (wz ((A + 64) ≫ 3 + SHB)) (wz SHB) (wz ((A + 68) ≫ 3 + SHB))
                    s8 s9 s10 s11 t3' t4' t5' t6')
               F (wz INFLATERESET_A) fc None m (seg_rom asegs))
    (MS (mkR ra (wz usp) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz SHB) s7
             s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GLK_TST) fc None m (seg_rom asegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA IN GH ZP MI.
  unfold GLK_TST, GLK_IR, INFLATERESET_A, RLook.glk_hd in *. unfold zs_head in ZP.
  do 5 zstep. first [if_lit | br K0].
  do 4 zstep. rewrite sx32_wz by lia. first [if_lit | br K1].
  do 4 zstep. first [if_lit | br K2].
  do 2 zstep. rewrite sx32_wz by lia. first [if_lit | br K3].
  do 2 zstep.
  apply evt_done. do 14 eexists. reflexivity.
Qed.

(** junk = 0, avail_in = 0 (a later member): to gz_avail(state), the second site. *)
Lemma glk_tst_avail2 : forall (Σ : rts RT) (usp size inp outp ni d : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (ghd size inp outp d 0 how) -> rw_cells asegs m (A + 136) (zpub ni 0) ->
  (d = -1 \/ d = 0 \/ d = 1) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word,
      ms' = MS (mkR (wz GLK_AV2) (wz usp) gp tp t0' t1' t2' (wz A) (wz (A + 136)) (wz A) a1' a2' a3' a4' a5' a6' a7'
                    (wz (A + 64)) (wz (A + 68)) (wz (A + 144)) (wz ((A + 64) ≫ 3 + SHB)) (wz SHB)
                    (wz ((A + 68) ≫ 3 + SHB)) (wz ((A + 144) ≫ 3 + SHB)) s9 s10 s11 t3' t4' t5' t6')
               F (wz GZ_AVAIL_A) fc None m (seg_rom asegs))
    (MS (mkR ra (wz usp) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz SHB) s7
             s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GLK_TST) fc None m (seg_rom asegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA IN GH ZP Hd MI.
  unfold GLK_TST, GLK_AV2, GZ_AVAIL_A, RLook.glk_hd in *. unfold zs_head in ZP.
  destruct Hd as [-> | [-> | ->]].
  - do 5 zstep. first [if_lit | br K0].
    do 4 zstep. rewrite sx32_wz by lia. first [if_lit | br K1].
    do 4 zstep. first [if_lit | br K2].
    zstep. rewrite sx32_wz by lia. zstep. first [if_lit | br K3].
    do 5 zstep. first [if_lit | br K4].
    zstep. zstep. first [if_lit | br K5].
    do 2 zstep.
    apply evt_done. do 14 eexists. reflexivity.
  - do 5 zstep. first [if_lit | br K0].
    do 4 zstep. rewrite sx32_wz by lia. first [if_lit | br K1].
    do 4 zstep. first [if_lit | br K1b].
    zstep. rewrite sx32_wz by lia. zstep. first [if_lit | br K1c].
    do 4 zstep. first [if_lit | br K2].
    zstep. rewrite sx32_wz by lia. zstep. first [if_lit | br K3].
    do 5 zstep. first [if_lit | br K4].
    zstep. zstep. first [if_lit | br K5].
    do 2 zstep.
    apply evt_done. do 14 eexists. reflexivity.
  - do 5 zstep. first [if_lit | br K0].
    do 4 zstep. rewrite sx32_wz by lia. first [if_lit | br K1].
    do 4 zstep. first [if_lit | br K1b].
    zstep. rewrite sx32_wz by lia. zstep. first [if_lit | br K1c].
    do 4 zstep. first [if_lit | br K2].
    zstep. rewrite sx32_wz by lia. zstep. first [if_lit | br K3].
    do 5 zstep. first [if_lit | br K4].
    zstep. zstep. first [if_lit | br K5].
    do 2 zstep.
    apply evt_done. do 14 eexists. reflexivity.
Qed.

(** gz_avail returned [r] (the second site): -1 at once, or 0 with avail_in still 0; the saved registers back. *)
Lemma glk_waft2 : forall (Σ : rts RT) (usp lo ni r : Z)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s7 s9 s10 s11
     t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -96) (glk_frame cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cra) ->
  stk asegs m lo (usp + -96) -> lo <= usp - 96 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells asegs m (A + 136) (zpub ni 0) -> (r = 0 \/ r = -1) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word,
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz r) a1' a2' a3' a4' a5' a6' a7' cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 s11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m (seg_rom asegs)
      /\ stk asegs m lo usp)
    (MS (mkR (wz GLK_AV2) (wz (usp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz r) a1 a2 a3 a4 a5 a6 a7
             s2 s3 (wz (A + 144)) s5 (wz SHB) s7 (wz ((A + 144) ≫ 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
        F (wz GLK_AV2) fc None m (seg_rom asegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo ZP Hr MI.
  unfold GLK_AV2, glk_frame in *. unfold zs_head in ZP.
  destruct Hr as [-> | ->].
  - zstep. zstep. zstep. first [if_lit | br K0].
    do 2 zstep. first [if_lit | br K1].
    zstep. rewrite sx32_wz by lia. zstep. first [if_lit | br K2].
    zstep. do 14 zstep. release_frame FR ST usp.
    apply evt_done. do 14 eexists. split; [reflexivity| exact ST].
  - zstep. zstep. zstep. first [if_lit | br K0].
    do 14 zstep. release_frame FR ST usp.
    apply evt_done. do 14 eexists. split; [reflexivity| exact ST].
Qed.

(** inflateReset returned: direct = 0, junk = (junk != -1) = 0, how = GZIP; gz_look returns 0. *)
Lemma glk_wrst : forall (Σ : rts RT) (usp lo size inp outp ni : Z)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s8 s9 s10 s11
     t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -96) (glk_frame cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cra) ->
  stk asegs m lo (usp + -96) -> lo <= usp - 96 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells asegs m A (ghd size inp outp (-1) (-1) how) -> rw_cells asegs m (A + 136) (zpub ni 0) ->
  mem_inv asegs m ->
  evt asegs (fun ms' => exists (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz 0) a1' a2' a3' a4' a5' a6' a7' cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 s11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m' (seg_rom asegs)
      /\ stk asegs m' lo usp
      /\ rw_cells asegs m' A (ghd size inp outp 0 0 2) /\ rw_cells asegs m' (A + 136) (zpub ni 0)
      /\ munch [(A, A + 136)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (MS (mkR (wz GLK_IR) (wz (usp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (A + 64)) (wz (A + 68)) s4 (wz ((A + 64) ≫ 3 + SHB)) (wz SHB) (wz ((A + 68) ≫ 3 + SHB))
             s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GLK_IR) fc None m (seg_rom asegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP MI.
  unfold GLK_IR, glk_frame, RLook.glk_hd in *. unfold zs_head in ZP.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  do 5 zstep. first [if_lit | br K0].
  zstep. ls.
  do 2 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia. zstep. ls.
  do 2 zstep. first [if_lit | br K2].
  zstep. ls. zstep.
  do 14 zstep. release_frame FR ST usp.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact ST|]. split; [exact GH|]. split; [exact ZP|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

End Walks.
