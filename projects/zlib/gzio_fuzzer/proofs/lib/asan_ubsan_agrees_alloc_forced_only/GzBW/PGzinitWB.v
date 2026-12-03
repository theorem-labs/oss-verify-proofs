(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzU Require Import UTrap.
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

(** gz_init's entry and its call sites' return addresses (the patched link). *)
Definition GZI : Z := 0x9a0a4.
Definition GZI_M1 : Z := 0x9a114.
Definition GZI_M2 : Z := 0x9a1cc.
Definition GZI_MS : Z := 0x9a230.
(** 1.4 (g6): the return site of gz_init's `jal deflateInit2_` at 0x8a9e8 (the 1.3.1-era 0x8a320 lies in gzvprintf). *)
Definition GZI_DI : Z := 0x9a280.
Definition GZI_F1 : Z := 0x9a294.
Definition GZI_F2 : Z := 0x9a2a4.
Definition GZI_GE : Z := 0x9a1b4.
(** gz_error and deflateInit2_ on the patched link; "out of memory" in .rodata (.str.3; the version string is
    GzDeflCallsB's [GZDA_ZVERSION], .str.4). *)
Definition GZ_ERROR_P : Z := 0x88d4c.
Definition DEFLATEINIT2_P : Z := 0x9b70c.
Definition GZI_OOM : Z := 0x24460.

Lemma gi_zx32_wz : forall v, 0 <= v < 2 ^ 32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof. intros v Hv. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

(** [want * 2] as [sll 33; srl 32] computes it. *)
Lemma gi_dbl : forall w, 0 <= w < 2 ^ 30 -> (w ≪ 33 mod 18446744073709551616) ≫ 32 = w * 2.
Proof.
  intros w Hw. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 33) with 8589934592.
  rewrite Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 32) with 4294967296.
  replace (w * 8589934592) with (w * 2 * 4294967296) by lia. apply Z.div_mul. lia.
Qed.

Definition gi_frame (pb : list byte) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra : word) : list cell :=
  [C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Section Walks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A : Z) (have pos mode fd path want direct how start eof past level strategy reset skip seek err msg : Z).
Variables (pad0 pad1 : list byte) (ai ti to : Z) (zp1 zp2 : list byte).

Local Notation head nxt size inp outp :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek err msg
           pad0 pad1).
Local Notation zpub ni no ao := (zs_head ni ai ti no ao to zp1 zp2).

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.

(** The entry: to malloc(want * 2).  B: the frame (12 saves), mv s0,a0, the UBSan handle alignment check (and a0,a0,7;
    bnez a0: its trap closed from [HA8]), the shadow base in s6, want's check through s7. *)
Lemma gi_w1 : forall (Σ : rts RT) (usp lo nxt inp outp ni no ao : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> lo <= usp - 96 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells bsegs m A (head nxt 0 inp outp) -> rw_cells bsegs m (A + 136) (zpub ni no ao) ->
  0 < want < 2 ^ 30 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (pb : list byte) (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (mkR (wz GZI_M1) (wz (usp + -96)) gp tp t0' t1' t2' (wz A) (wz (A + 44)) (wz (want * 2))
                    a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 (wz SHB) (wz ((A + 44) ≫ 3 + SHB)) s8 s9 s10 s11
                    t3' t4' t5' t6')
               F (wz e_malloc) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -96) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)
      /\ stk bsegs m' lo (usp + -96)
      /\ rw_cells bsegs m' A (head nxt 0 inp outp) /\ rw_cells bsegs m' (A + 136) (zpub ni no ao)
      /\ munch [(usp - 96, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc GZI m).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH ZP Hw MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GZI, GZI_M1, e_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gz_head in GH. unfold zs_head in ZP.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 96, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 96, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 96%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 96 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  (* add sp,sp,-96; the 12 saves *)
  do 13 lstep.
  (* B (UBSan): mv s0,a0; and a0,a0,7; bnez a0 (the handle alignment; A mod 8 = 0) *)
  zstep. zstep. zstep. ubr Kal.
  (* auipc a0; ld a0; ld s6,0(a0); add s1,s0,44; srl s7,s1,3; add s7,s7,s6; lb a0,0(s7); bnez a0 *)
  do 8 zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia.
  do 3 zstep. rewrite gi_dbl by lia.
  apply evt_done. exists []. do 15 eexists. split; [reflexivity|].
  split; [unfold gi_frame; exact FR|]. split; [exact ST|]. split; [exact GH|]. split; [exact ZP|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** From malloc's return with [in]: in = it; a direct write: next_in = NULL, size = want; B checks direct again (the
    shared tail); return 0. *)
Lemma gi_w2d : forall (Σ : rts RT) (usp lo nxt inp outp ni no ao pin : Z) (pb : list byte)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11
     t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -96) (gi_frame pb cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -96) -> lo <= usp - 96 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (head nxt 0 inp outp) -> rw_cells bsegs m (A + 136) (zpub ni no ao) ->
  0 < want < 2 ^ 30 -> 0 < pin < 2 ^ 47 -> direct <> 0 -> - 2 ^ 31 <= direct < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz 0) a1' a2' a3' a4' a5' a6' a7' cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 s11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m' (seg_rom bsegs)
      /\ stk bsegs m' lo usp
      /\ rw_cells bsegs m' A (head nxt want pin outp) /\ rw_cells bsegs m' (A + 136) (zpub 0 no ao)
      /\ munch [(A, A + 184)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (mkR (wz GZI_M1) (wz (usp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 44)) (wz pin) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 (wz SHB) (wz ((A + 44) ≫ 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZI_M1) fc None m (seg_rom bsegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP Hw Hpin Hd Hdr MI.
  unfold GZI_M1, gi_frame in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(A, A + 184)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 184)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  (* add s3,s0,48; srl s9,s3,3; add s9,s9,s6; lbu a1,0(s9); bnez a1 *)
  do 5 zstep. first [if_lit | br K0].
  (* sd a0,0(s3): in *)
  ls.
  zstep. brf K1; [exfalso; clear - K1 Hpin; Z.div_mod_to_equations; lia|].
  (* add s2,s0,64; srl s8,s2,3; add s8,s8,s6; lb a0,0(s8); bnez a0 *)
  do 5 zstep. first [if_lit | br K2].
  (* lw a0,0(s2); add s4,s0,136; beqz a0 (direct) *)
  zstep. rewrite sx32_wz by lia. zstep. zstep. brf K3;
    [first [apply mod64_int_eq_l in K3; [exfalso; lia | lia | lia]
           | exfalso; apply Hd; clear - K3 Hdr; Z.div_mod_to_equations; lia] |].
  (* srl a0,s4,3; add a0,a0,s6; lbu a0,0(a0); bnez a0 *)
  do 4 zstep. first [if_lit | br K4].
  (* sd zero,0(s4): next_in = NULL *)
  ls.
  (* lb a0,0(s7); bnez a0 *)
  do 2 zstep. first [if_lit | br K5].
  (* add a0,s0,40; srl a1,a0,3; add a1,a1,s6; lb a2,0(a1); lw a1,44(s0); bnez a2 *)
  do 6 zstep. first [if_lit | br K6].
  (* sw a1,0(a0): size = want *)
  ls.
  (* B: lb a0,0(s8); bnez a0; lw a0,0(s2); beqz a0 (direct again: not taken) *)
  do 2 zstep. first [if_lit | br K7].
  zstep. rewrite !sx32_wz by lia. zstep. brf K8;
    [first [apply mod64_int_eq_l in K8; [exfalso; lia | lia | lia]
           | exfalso; apply Hd; clear - K8 Hdr; Z.div_mod_to_equations; lia] |].
  (* li a0,0; j 0x9a350 *)
  zstep. zstep.
  (* the epilogue: ra, s0..s10, add sp, ret *)
  do 14 zstep. release_frame FR ST usp.
  rewrite sx32_wz in GH by lia.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact ST|]. split; [exact GH|]. split; [exact ZP|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** From malloc's return with [in]: in = it, then the direct test; a compressing write: to malloc(want). *)
Lemma gi_w2c : forall (Σ : rts RT) (usp lo nxt inp outp ni no ao pin : Z) (pb : list byte)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11
     t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -96) (gi_frame pb cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -96) -> lo <= usp - 96 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (head nxt 0 inp outp) -> rw_cells bsegs m (A + 136) (zpub ni no ao) ->
  0 < want < 2 ^ 30 -> 0 < pin < 2 ^ 47 -> direct = 0 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (mkR (wz GZI_M2) (wz (usp + -96)) gp tp t0' t1' t2' (wz A) (wz (A + 44)) (wz want)
                    a1' a2' a3' a4' a5' a6' a7' (wz (A + 64)) (wz (A + 48)) (wz (A + 136)) s5 (wz SHB)
                    (wz ((A + 44) ≫ 3 + SHB)) (wz ((A + 64) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB)) s10 s11
                    t3' t4' t5' t6')
               F (wz e_malloc) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -96) (gi_frame pb cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra)
      /\ stk bsegs m' lo (usp + -96)
      /\ rw_cells bsegs m' A (head nxt 0 pin outp) /\ rw_cells bsegs m' (A + 136) (zpub ni no ao)
      /\ munch [(A, A + 136)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (mkR (wz GZI_M1) (wz (usp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 44)) (wz pin) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 (wz SHB) (wz ((A + 44) ≫ 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZI_M1) fc None m (seg_rom bsegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP Hw Hpin Hd MI.
  unfold GZI_M1, GZI_M2, e_malloc, gi_frame in *. unfold gz_head in GH. unfold zs_head in ZP. rewrite Hd in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  do 5 zstep. first [if_lit | br K0].
  ls.
  zstep. brf K1; [exfalso; clear - K1 Hpin; Z.div_mod_to_equations; lia|].
  do 5 zstep. first [if_lit | br K2].
  zstep. rewrite sx32_wz by lia. zstep. zstep. br K3.
  (* lb a0,0(s7); bnez a0; lwu a0,44(s0); jal malloc *)
  do 2 zstep. first [if_lit | br K4].
  zstep. rewrite gi_zx32_wz by lia. zstep.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact ST|]. split; [unfold gz_head; rewrite Hd; exact GH|]. split; [exact ZP|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** From malloc's return with [out]: out = it; B: zalloc, zfree, opaque cleared by three checked stores (A called
    __asan_memset(strm + 64, 0, 24)), to [GZI_MS], the point after them. *)
Lemma gi_w3 : forall (Σ : rts RT) (usp lo nxt pin outp ni no ao pout : Z) (pb : list byte)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s10 s11
     t3 t4 t5 t6 : word) F fc (m : mem) (zm zst za zf zo : word) (zr : list byte),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -96) (gi_frame pb cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -96) -> lo <= usp - 96 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (head nxt 0 pin outp) -> rw_cells bsegs m (A + 136) (zpub ni no ao) ->
  rw_cells bsegs m (A + 184) [C8 zm; C8 zst; C8 za; C8 zf; C8 zo; CB 24 zr] ->
  0 < pout < 2 ^ 47 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (mkR (wz GZI_M2) (wz (usp + -96)) gp tp t0' t1' t2' (wz A) (wz (A + 44)) a0' a1' a2'
                    a3' a4' a5' a6' a7' (wz (A + 64)) (wz (A + 48)) (wz (A + 136)) (wz (A + 56)) (wz SHB)
                    (wz ((A + 44) ≫ 3 + SHB)) (wz ((A + 64) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB))
                    (wz ((A + 56) ≫ 3 + SHB)) s11 t3' t4' t5' t6')
               F (wz GZI_MS) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -96) (gi_frame pb cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra)
      /\ stk bsegs m' lo (usp + -96)
      /\ rw_cells bsegs m' A (head nxt 0 pin pout) /\ rw_cells bsegs m' (A + 136) (zpub ni no ao)
      /\ rw_cells bsegs m' (A + 184) [C8 zm; C8 zst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 zr]
      /\ munch [(A, A + 248)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (mkR (wz GZI_M2) (wz (usp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 44)) (wz pout) a1 a2 a3 a4 a5 a6 a7
             (wz (A + 64)) (wz (A + 48)) (wz (A + 136)) s5 (wz SHB) (wz ((A + 44) ≫ 3 + SHB))
             (wz ((A + 64) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB)) s10 s11 t3 t4 t5 t6)
        F (wz GZI_M2) fc None m (seg_rom bsegs)).
Proof using HAh HA8 HA0 AF.
  intros until zr. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP ZQ Hpout MI.
  unfold GZI_M2, GZI_MS, gi_frame in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(A, A + 248)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 248)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  (* add s5,s0,56; srl s10,s5,3; add s10,s10,s6; lbu a1,0(s10); bnez a1 *)
  do 5 zstep. first [if_lit | br K0].
  (* sd a0,0(s5): out *)
  ls.
  zstep. brf K1; [exfalso; clear - K1 Hpout; Z.div_mod_to_equations; lia|].
  (* B: add a0,s0,200 / 208 / 216; srl a1,a0,3; add a1,a1,s6; lbu a1,0(a1); bnez a1; sd zero,200 / 208 / 216(s0) *)
  do 5 zstep. first [if_lit | br K2]. ls.
  do 5 zstep. first [if_lit | br K3]. ls.
  do 5 zstep. first [if_lit | br K4]. ls.
  apply evt_done. do 16 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact ST|]. split; [exact GH|]. split; [exact ZP|]. split; [exact ZQ|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** From [GZI_MS]: to deflateInit2_(strm, level, 8, 31, 8, strategy, "1.4", 112), its return at [GZI_DI]. *)
Lemma gi_w4 : forall (Σ : rts RT) (usp lo nxt pin pout ni no ao : Z)
    (gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt 0 pin pout) -> rw_cells bsegs m (A + 136) (zpub ni no ao) ->
  - 2 ^ 31 <= level < 2 ^ 31 -> - 2 ^ 31 <= strategy < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists t0' t1' t2' t3' t4' t5' t6' : word,
      ms' = MS (mkR (wz GZI_DI) (wz usp) gp tp t0' t1' t2' (wz A) s1 (wz (A + 136)) (wz level) (wz 8) (wz 31) (wz 8)
                    (wz strategy) (wz 0x24480) (wz 112) (wz (A + 64)) (wz (A + 48)) (wz (A + 136)) (wz (A + 56)) (wz SHB)
                    (wz ((A + 44) ≫ 3 + SHB)) (wz ((A + 64) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB))
                    (wz ((A + 56) ≫ 3 + SHB)) s11 t3' t4' t5' t6')
               F (wz DEFLATEINIT2_P) fc None m (seg_rom bsegs))
    (MS (mkR (wz GZI_M2) (wz usp) gp tp t0 t1 t2 (wz A) s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (A + 64)) (wz (A + 48))
             (wz (A + 136)) (wz (A + 56)) (wz SHB) (wz ((A + 44) ≫ 3 + SHB)) (wz ((A + 64) ≫ 3 + SHB))
             (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 56) ≫ 3 + SHB)) s11 t3 t4 t5 t6)
        F (wz GZI_MS) fc None m (seg_rom bsegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN GH ZP Hlv Hst MI.
  unfold GZI_M2, GZI_MS, GZI_DI, DEFLATEINIT2_P in *. unfold gz_head in GH. unfold zs_head in ZP.
  (* B: add a0,s0,96; srl a1,a0,3; add a1,a1,s6; lb a1,0(a1); bnez a1 *)
  do 5 zstep. first [if_lit | br K0].
  (* add a2,s0,100; srl a1,a2,3; add a1,a1,s6; lb a3,0(a1); lw a1,0(a0): level; bnez a3 *)
  do 4 zstep. zstep. rewrite sx32_wz by lia. zstep. first [if_lit | br K1].
  (* lw a5,0(a2): strategy *)
  zstep. rewrite sx32_wz by lia.
  (* auipc a0; li a2,8; li a3,31; li a4,8; add a6,a0,512; li a7,112; mv a0,s4; jal deflateInit2_ *)
  do 8 zstep.
  apply evt_done. do 7 eexists. reflexivity.
Qed.

(** deflateInit2_ returned Z_OK: B joins the direct path's tail: next_in = NULL, size = want, the direct test again
    (0: taken), avail_out = size, next_out = out, x.next = next_out; return 0. *)
Lemma gi_w5s : forall (Σ : rts RT) (usp lo nxt pin pout ni no ao : Z) (pb : list byte)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -96) (gi_frame pb cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -96) -> lo <= usp - 96 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (head nxt 0 pin pout) -> rw_cells bsegs m (A + 136) (zpub ni no ao) ->
  0 < want < 2 ^ 30 -> direct = 0 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz 0) a1' a2' a3' a4' a5' a6' a7' cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 s11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m' (seg_rom bsegs)
      /\ stk bsegs m' lo usp
      /\ rw_cells bsegs m' A (head pout want pin pout) /\ rw_cells bsegs m' (A + 136) (zpub 0 pout want)
      /\ munch [(A, A + 184)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (mkR (wz GZI_DI) (wz (usp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 44)) (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz (A + 64)) (wz (A + 48)) (wz (A + 136)) (wz (A + 56)) (wz SHB) (wz ((A + 44) ≫ 3 + SHB))
             (wz ((A + 64) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 56) ≫ 3 + SHB)) s11 t3 t4 t5 t6)
        F (wz GZI_DI) fc None m (seg_rom bsegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP Hw Hd MI.
  unfold GZI_DI, gi_frame in *. unfold gz_head in GH. unfold zs_head in ZP. rewrite Hd in GH.
  pose proof (munch_refl [(A, A + 184)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 184)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  (* beqz a0: taken, to the shared tail at 0x9a190 *)
  zstep. first [if_lit | br K0].
  (* srl a0,s4,3; add a0,a0,s6; lbu a0,0(a0); bnez a0 *)
  do 4 zstep. first [if_lit | br K1].
  (* sd zero,0(s4): next_in = NULL *)
  ls.
  (* lb a0,0(s7); bnez a0 *)
  do 2 zstep. first [if_lit | br Ka].
  (* add a0,s0,40; srl a1,a0,3; add a1,a1,s6; lb a2,0(a1); lw a1,44(s0); bnez a2 *)
  do 4 zstep. zstep. rewrite !sx32_wz by lia. zstep. first [if_lit | br K4].
  (* sw a1,0(a0): size = want *)
  ls.
  (* lb a0,0(s8); bnez a0; lw a0,0(s2); beqz a0 (direct = 0: taken, to 0x9a2f0) *)
  do 2 zstep. first [if_lit | br K3].
  zstep. rewrite !sx32_wz by lia. zstep. first [if_lit | br K5].
  (* add a0,s0,168; srl a2,a0,3; add a2,a2,s6; lb a2,0(a2); bnez a2 *)
  do 5 zstep. first [if_lit | br K6].
  (* sw a1,168(s0): avail_out = want *)
  ls.
  (* add a0,s0,56; srl a1,a0,3; add a1,a1,s6; lbu a1,0(a1); bnez a1 *)
  do 5 zstep. first [if_lit | br K7].
  (* add a0,s0,160; srl a1,a0,3; add a1,a1,s6; lbu a1,0(a1); bnez a1 *)
  do 5 zstep. first [if_lit | br K8].
  (* ld a2,56(s0); add a1,s0,8; sd a2,160(s0): next_out = out *)
  zstep. zstep. ls.
  (* srl a0,a1,3; add a0,a0,s6; lbu a0,0(a0); bnez a0 *)
  do 4 zstep. first [if_lit | br K9].
  (* sd a2,0(a1): x.next = next_out *)
  ls.
  (* the epilogue *)
  do 14 zstep. release_frame FR ST usp.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact ST|]. split; [unfold gz_head; rewrite Hd; exact GH|]. split; [exact ZP|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** deflateInit2_ failed: out's check; to free(out). *)
Lemma gi_w5f : forall (Σ : rts RT) (usp lo nxt pin pout ni no ao r : Z)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt 0 pin pout) -> 0 < r < 2 ^ 64 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' t0' t1' t2' t3' t4' t5' t6' : word,
      ms' = MS (mkR (wz GZI_F1) (wz usp) gp tp t0' t1' t2' (wz A) (wz (A + 44)) (wz pout) a1' a2 a3 a4 a5 a6 a7
                    (wz (A + 64)) (wz (A + 48)) (wz (A + 136)) (wz (A + 56)) (wz SHB) (wz ((A + 44) ≫ 3 + SHB))
                    (wz ((A + 64) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 56) ≫ 3 + SHB)) s11
                    t3' t4' t5' t6')
               F (wz e_free) fc None m (seg_rom bsegs))
    (MS (mkR (wz GZI_DI) (wz usp) gp tp t0 t1 t2 (wz A) (wz (A + 44)) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz (A + 64)) (wz (A + 48)) (wz (A + 136)) (wz (A + 56)) (wz SHB) (wz ((A + 44) ≫ 3 + SHB))
             (wz ((A + 64) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 56) ≫ 3 + SHB)) s11 t3 t4 t5 t6)
        F (wz GZI_DI) fc None m (seg_rom bsegs)).
Proof using HA8 HA0 AF.
  intros until m. intros HA LOW IN GH Hr MI.
  unfold GZI_DI, GZI_F1, e_free in *. unfold gz_head in GH.
  zstep. brf K0; [exfalso; clear - K0 Hr; Z.div_mod_to_equations; lia|].
  (* lbu a0,0(s10); bnez a0; ld a0,0(s5); jal free *)
  do 2 zstep. first [if_lit | br K1].
  do 2 zstep.
  apply evt_done. do 8 eexists. reflexivity.
Qed.

(** free(out) returned: in's check; to free(in). *)
Lemma gi_w6f : forall (Σ : rts RT) (usp lo nxt pin pout : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s7 s8 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt 0 pin pout) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists t0' t1' t2' t3' t4' t5' t6' : word,
      ms' = MS (mkR (wz GZI_F2) (wz usp) gp tp t0' t1' t2' (wz A) (wz (A + 44)) (wz pin) a1 a2 a3 a4 a5 a6 a7
                    s2 (wz (A + 48)) s4 s5 (wz SHB) s7 s8 (wz ((A + 48) ≫ 3 + SHB)) s10 s11 t3' t4' t5' t6')
               F (wz e_free) fc None m (seg_rom bsegs))
    (MS (mkR (wz GZI_F1) (wz usp) gp tp t0 t1 t2 (wz A) (wz (A + 44)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 (wz (A + 48)) s4 s5 (wz SHB) s7 s8 (wz ((A + 48) ≫ 3 + SHB)) s10 s11 t3 t4 t5 t6)
        F (wz GZI_F1) fc None m (seg_rom bsegs)).
Proof using HA8 HA0 AF.
  intros until m. intros HA LOW IN GH MI.
  unfold GZI_F1, GZI_F2, e_free in *. unfold gz_head in GH.
  (* lbu a0,0(s9); bnez a0; ld a0,48(s0); jal free *)
  do 2 zstep. first [if_lit | br K0].
  do 2 zstep.
  apply evt_done. do 7 eexists. reflexivity.
Qed.

(** free(in) returned: to gz_error(state, Z_MEM_ERROR, "out of memory"). *)
Lemma gi_w7f : forall (usp : Z) (gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                               : word) F fc (m : mem),
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists t0' t1' t2' t3' t4' t5' t6' : word,
      ms' = MS (mkR (wz GZI_GE) (wz usp) gp tp t0' t1' t2' (wz A) s1 (wz A) (wz (-4)) (wz GZI_OOM) a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (wz GZ_ERROR_P) fc None m (seg_rom bsegs))
    (MS (mkR (wz GZI_F2) (wz usp) gp tp t0 t1 t2 (wz A) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GZI_F2) fc None m (seg_rom bsegs)).
Proof using.
  intros until m. intros MI.
  unfold GZI_F2, GZI_GE, GZ_ERROR_P, GZI_OOM.
  (* auipc a0; add a2,a0,412; j 0x9a1e8; li a1,-4; mv a0,s0; jal gz_error *)
  do 6 zstep.
  apply evt_done. do 7 eexists. reflexivity.
Qed.

(** gz_error returned: return -1. *)
Lemma gi_w8f : forall (usp lo : Z) (pb : list byte)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
     s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells bsegs m (usp + -96) (gi_frame pb cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -96) -> lo <= usp - 96 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists t0' t1' t2' t3' t4' t5' t6' : word,
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 s11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m (seg_rom bsegs)
      /\ stk bsegs m lo usp)
    (MS (mkR (wz GZI_GE) (wz (usp + -96)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GZI_GE) fc None m (seg_rom bsegs)).
Proof using A.
  intros until m. intros FR ST LO SPH LOS MI.
  unfold GZI_GE, gi_frame in *.
  (* li a0,-1; B: j 0x9a350 *)
  zstep. zstep.
  do 14 zstep. release_frame FR ST usp.
  apply evt_done. do 7 eexists. split; [reflexivity| exact ST].
Qed.

End Walks.
