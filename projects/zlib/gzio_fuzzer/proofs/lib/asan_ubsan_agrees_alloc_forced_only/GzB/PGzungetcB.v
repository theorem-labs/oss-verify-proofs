(* SPDX-License-Identifier: MIT *)
(** * GzB.PGzungetcB — gzungetc's machine stretches on gzio's both image (zlib 1.4)

    gzungetc (0x8b554): a 64-byte frame saving ra and s0 .. s5 (the low 8 bytes unused); s0 = the state, s2 = the
    shadow base, s3 = the state's low bits (UBSan's alignment check); from the entry test (J1) on, s1 = &err and
    s4 = its shadow address; c is kept in s1 across gz_look and in s5 across gz_error / gz_skip.  The stretches run
    between the calls (gz_look, gz_error(Z_OK), gz_skip, gz_error(Z_DATA_ERROR)).  The slide (0x8b8d0) is not walked:
    under [gz_er] it would need x.next at out's start with bytes pending, which is the no-room arm. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec Arr ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB UTrapB.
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

Definition GUNA : Z := 0x8b514.
Definition GUNA_LKR : Z := 0x8b5b4.    (* gz_look's return: mv a0,s1 *)
Definition GUNA_J1 : Z := 0x8b5b8.     (* the entry test *)
Definition GUNA_J2 : Z := 0x8b614.     (* the stall test *)
Definition GUNA_UNR : Z := 0x8b640.    (* gz_error(Z_OK)'s return: mv a0,s5 *)
Definition GUNA_SK : Z := 0x8b644.     (* the skip test *)
Definition GUNA_SKR : Z := 0x8b66c.    (* gz_skip's return *)
Definition GUNA_P : Z := 0x8b688.      (* the push *)
Definition GUNA_RE : Z := 0x8b6f0.     (* gz_error(Z_DATA_ERROR)'s return *)
Definition GUNA_LOOK : Z := 0x8bb40.
Definition GUNA_SKIP : Z := 0x8c27c.
Definition GUNA_ERR : Z := 0x88d4c.
Definition GUNA_MSG : Z := 0x22cc0.    (* "out of room to push characters" *)

(** [sll 33; srl 32] of a size: twice it. *)
Lemma gunA_shl33 : forall w, 0 <= w < 2 ^ 30 -> Z.shiftr (Z.shiftl w 33 mod 18446744073709551616) 32 = 2 * w.
Proof.
  intros w H. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia.
  replace (w * 2 ^ 33) with (2 * w * 2 ^ 32) by lia. apply Z.div_mul. lia.
Qed.

Lemma gunA_byte : forall c, 0 <= c < 2 ^ 31 -> Z_to_bv 8 (bv_unsigned (wz c)) = Z_to_bv 8 c.
Proof. intros c Hc. rewrite unsigned_lit by lia. reflexivity. Qed.

(** [sll 32; srl 32] of a count: itself. *)
Lemma gunA_shl32 : forall w, 0 <= w < 2 ^ 31 -> Z.shiftr (Z.shiftl w 32 mod 18446744073709551616) 32 = w.
Proof.
  intros w H. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia.
  apply Z.div_mul. lia.
Qed.

Lemma gunA_zx32 : forall v, 0 <= v < 2 ^ 32 -> zx32 (wz v) = wz v.
Proof. intros v Hv. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma gunA_swrap32 : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite Z.mod_small by lia. lia.
Qed.

(** A byte store into an array of the memory (GzRU.RUngetc's [gun_sb] on this image). *)
Ltac gunA_sb U IDX :=
  let SOK := fresh "SOK" in
  let U' := fresh "U" in
  lazymatch type of U with u8arr _ ?mm ?Aa ?bs =>
    pose proof (u8arr_store_ok bsegs mm Aa bs IDX _ U ltac:(lia) eq_refl) as SOK end;
  step;
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mm ?a (le1 ?v)) _) =>
    lazymatch type of U with u8arr _ _ ?Aa ?bs =>
      replace (write_to_mem mm a (le1 v)) with (write_to_mem mm (wa (Aa + IDX)) [Z_to_bv 8 (bv_unsigned v)])
        by (f_equal; try reflexivity; unfold wa; f_equal; lia);
      pose proof (u8arr_write bsegs mm Aa bs IDX (Z_to_bv 8 (bv_unsigned v)) U ltac:(lia)) as U'
    end
  end;
  clear U; store_done; try clear SOK; rename U' into U.

(** The 1.4 head with pad0's junk (68) and again (76) as word cells (GzR.RLook's [glk_hd]). *)
Definition gunA_hd (have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy
                    reset skip err msg : Z) (pa pd pad1 : list byte) : list cell :=
  [C4 (wz have); CB 4 pa; C8 (wz nxt); C8 (wz pos);
   C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
   C4 (wz direct); C4 (wz jk); C4 (wz how); C4 (wz ag);
   C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
   C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 pd; C8 (wz msg)].

Section Walks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A lo usp : Z).
Variables (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp : word) (F : bvmap 5 word) (fc : bv 32).
Variables (fd path size want inp outp direct jk start level strategy reset msg : Z) (pa pd pad1 : list byte).

Local Notation hd have nxt pos mode how ag eof past skip err :=
  (gunA_hd have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy reset skip err
           msg pa pd pad1).

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.
Hypothesis HAlo : A + 248 <= lo.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis LO : lo <= usp - 64.
Hypothesis SPH : usp + 16 <= USTACK_TOP.

(** The frame from gzungetc's sp (64 bytes): 8 unused bytes, then the saved s5 .. s0 and ra. *)
Definition gunB_fr (j0 : list byte) : list cell :=
  [CB 8 j0; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra].

(** gzungetc's return with [r]: the saved registers back, [P] of the memory, written only inside [W]. *)
Definition gunB_ret (r : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz r) a1 a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10
                  cs11 t3 t4 t5 t6) F (ret_pc cra) fc None m' (seg_rom bsegs)
    /\ munch W m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo usp /\ P m'.

(** The registers inside gzungetc's body: s0 = the state, s2 = the shadow base, s3 = the state's low bits (UBSan's
    alignment check, 0); s1 / s4 / s5 as the stretch leaves them (from J1 on, &err and its shadow address; s5 = c
    across gz_error / gz_skip); s6 .. s11 the caller's. *)
Local Notation UR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6 :=
  (mkR xra (wz (usp + -64)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 (wz SHB) s3v s4v s5v cs6 cs7 cs8 cs9
       cs10 cs11 t3 t4 t5 t6).

(** A body stretch's end at [pc]: the registers [UR] with c in a0, the frame, [P] of the memory, written only inside
    [W]. *)
Definition gunB_at (pc : Z) (c : Z) (s1v s4v s5v : word) (W : list (Z * Z)) (P : mem -> Prop) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s3v : word) (m' : mem) (j0 : list byte),
    ms' = MS (UR xra t0 t1 t2 (wz c) a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6) F (wz pc) fc None m'
             (seg_rom bsegs)
    /\ rw_cells bsegs m' (usp + -64) (gunB_fr j0) /\ stk bsegs m' lo (usp + -64) /\ P m'
    /\ munch W m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'.

(* ------------------------------------------------------------------------- *)
(* The entry                                                                 *)
(* ------------------------------------------------------------------------- *)

(** file = NULL: -1 (the frame is pushed and popped). *)
Lemma gunB_wnull : forall (c : Z) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  stk bsegs m lo usp -> mem_inv bsegs m ->
  evt bsegs (gunB_ret (-1) [(usp - 64, usp)] (fun _ => True) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz c) (wz 0) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10
       cs11 t3 t4 t5 t6 F fc GUNA m).
Proof.
  intros until m. intros ST MI.
  unfold entry_st, GUNA.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 64, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  carve_frame 64%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 64 _ [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 8 lstep. zstep. first [if_lit | if_true].
  do 10 zstep. release_frame FR ST usp.
  apply evt_done. unfold gunB_ret. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 64) with (usp + -64) by lia; exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact ST| exact I].
Qed.

(** Not a read state: -1. *)
Lemma gunB_wnotread : forall (Σ : rts RT) (c have nxt pos mode how ag eof past skip err : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> client_consts m -> rw_cells bsegs m A (hd have nxt pos mode how ag eof past skip err) ->
  - 2 ^ 31 <= mode < 2 ^ 31 -> mode <> GZ_READ -> mem_inv bsegs m ->
  evt bsegs (gunB_ret (-1) [(usp - 64, usp)] (fun _ => True) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz c) (wz A) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10
       cs11 t3 t4 t5 t6 F fc GUNA m).
Proof.
  intros until m. intros HA LOW IN ST CC GH Hm NR MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GUNA, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gunA_hd in GH. unfold GZ_READ in NR.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 64, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 64, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 64%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 64 _ [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 8 lstep. zstep. br K0.
  (* mv s0; the handle's alignment (UBSan) *)
  zstep. zstep. zstep. ubr Kh.
  (* the shadow base; the check on mode passes; mode *)
  do 8 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  2: (apply mod64_int_eq_l in K2; [exfalso; exact (NR K2)| lia| lia]).
  do 10 zstep. release_frame FR ST usp.
  apply evt_done. unfold gunB_ret. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 64) with (usp + -64) by lia; exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact ST| exact I].
Qed.

(** A fresh read state (how = LOOK, x.have = 0): c saved in s1, gz_look(state), its return at [GUNA_LKR]. *)
Lemma gunB_wtolook : forall (Σ : rts RT) (c nxt pos ag eof past skip err : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> client_consts m -> rw_cells bsegs m A (hd 0 nxt pos GZ_READ LOOK ag eof past skip err) ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (s3v a1' a2' a3' a4' a5' a6' a7' : word) (m' : mem) (j0 : list byte),
      ms' = MS (UR (wz GUNA_LKR) t0 t1 t2 (wz A) a1' a2' a3' a4' a5' a6' a7' (wz c) s3v cs4 cs5 t3 t4 t5 t6)
               F (wz GUNA_LOOK) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -64) (gunB_fr j0) /\ stk bsegs m' lo (usp + -64)
      /\ rw_cells bsegs m' A (hd 0 nxt pos GZ_READ LOOK ag eof past skip err)
      /\ munch [(usp - 64, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz c) (wz A) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10
       cs11 t3 t4 t5 t6 F fc GUNA m).
Proof.
  intros until m. intros HA LOW IN ST CC GH MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GUNA, GUNA_LKR, GUNA_LOOK, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gunA_hd in GH. unfold GZ_READ, LOOK in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 64, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 64, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 64%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 64 _ [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 8 lstep. zstep. br K0.
  zstep. zstep. zstep. ubr Kh.
  do 8 zstep. first [if_lit | br K1].
  zstep. zstep. zstep. zstep. first [if_lit | br K2].
  (* the check on how passes; how = LOOK *)
  do 5 zstep. first [if_lit | br K3].
  zstep. zstep. first [if_lit | br K4].
  (* the check on x.have passes; x.have = 0 *)
  do 4 zstep. first [if_lit | br K5].
  zstep. zstep. first [if_lit | br K6].
  (* mv s1,a0; mv a0,s0; jal gz_look *)
  zstep. zstep. zstep.
  apply evt_done. do 10 eexists. split; [reflexivity|].
  split; [unfold gunB_fr; exact FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ, LOOK; exact GH|].
  split; [replace (usp - 64) with (usp + -64) by lia; exact MU|]. split; [exact WM| exact MI].
Qed.

(** A read state that is not fresh (how <> LOOK, or bytes pending): on to J1. *)
Lemma gunB_wentry : forall (Σ : rts RT) (c have nxt pos how ag eof past skip err : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> client_consts m -> rw_cells bsegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  - 2 ^ 31 <= how < 2 ^ 31 -> - 2 ^ 31 <= have < 2 ^ 31 -> (how <> LOOK \/ have <> 0) -> mem_inv bsegs m ->
  evt bsegs (gunB_at GUNA_J1 c cs1 cs4 cs5 [(usp - 64, usp)]
               (fun m' => rw_cells bsegs m' A (hd have nxt pos GZ_READ how ag eof past skip err)) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz c) (wz A) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10
       cs11 t3 t4 t5 t6 F fc GUNA m).
Proof.
  intros until m. intros HA LOW IN ST CC GH Hh Hv NF MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GUNA, GUNA_J1, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gunA_hd in GH. unfold GZ_READ in GH. unfold LOOK in NF.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 64, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 64, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 64%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 64 _ [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 8 lstep. zstep. br K0.
  zstep. zstep. zstep. ubr Kh.
  do 8 zstep. first [if_lit | br K1].
  zstep. zstep. zstep. zstep. first [if_lit | br K2].
  do 5 zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K4.
  2: (apply mod64_int_eq_l in K4; [| lia | lia];
      do 4 zstep; first [if_lit | br K5];
      zstep; rewrite sx32_wz by lia;
      zstep; brf K6;
      [| apply mod64_int_eq_l in K6; [exfalso; destruct NF; contradiction| lia| lia]]).
  all: apply evt_done; unfold gunB_at; do 18 eexists; split; [reflexivity|].
  all: split; [unfold gunB_fr; exact FR|]; split; [exact ST|]; split; [unfold gunA_hd, GZ_READ; exact GH|].
  all: split; [replace (usp - 64) with (usp + -64) by lia; exact MU|]; split; [exact WM| exact MI].
Qed.

(** gz_look returned: c back into a0 (from s1), on to J1. *)
Lemma gunB_wlkr : forall (c : Z) (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s5v t3 t4 t5 t6 : word) (m : mem),
  mem_inv bsegs m ->
  evt bsegs (fun ms' =>
      ms' = MS (UR xra t0 t1 t2 (wz c) a1 a2 a3 a4 a5 a6 a7 (wz c) s3v s4v s5v t3 t4 t5 t6) F (wz GUNA_J1) fc None m
               (seg_rom bsegs))
    (MS (UR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz c) s3v s4v s5v t3 t4 t5 t6) F (wz GUNA_LKR) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros MI. unfold GUNA_LKR, GUNA_J1. zstep. apply evt_done. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The entry test (J1), the stall test (J2), the skip test (SK)              *)
(* ------------------------------------------------------------------------- *)

(** At the skip test: the registers [UR] with c in a0, s1 = &err, s4 = its shadow address, s5 as given. *)
Definition gunB_sk (c : Z) (s5v : word) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  gunB_at GUNA_SK c (wz (A + 120)) (wz ((A + 120) ≫ 3 + SHB)) s5v W P m.

(** J1 refuses (err is neither Z_OK nor Z_BUF_ERROR, no stall, no output buffer): -1. *)
Lemma gunB_wj1_refused : forall (Σ : rts RT) (c have nxt pos how eof past skip err : Z) (j0 : list byte)
    (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -64) (gunB_fr j0) -> stk bsegs m lo (usp + -64) ->
  rw_cells bsegs m A (hd have nxt pos GZ_READ how 0 eof past skip err) ->
  err <> 0 -> err <> -5 -> - 2 ^ 31 <= err < 2 ^ 31 -> size = 0 -> mem_inv bsegs m ->
  evt bsegs (gunB_ret (-1) [] (fun _ => True) m)
    (MS (UR xra t0 t1 t2 (wz c) a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6) F (wz GUNA_J1) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH He1 He2 Her Hs MI.
  unfold GUNA_J1, gunB_fr in *. unfold gunA_hd in GH. unfold GZ_READ in GH. rewrite Hs in GH.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(usp - 64, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  (* the check on err passes; err; neither Z_BUF_ERROR nor Z_OK *)
  do 5 zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K1; [exfalso; first [lia | (apply mod64_int_eq_l in K1; [lia | lia | lia])] |].
  zstep. brf K2; [exfalso; first [lia | (apply mod64_int_eq_l in K2; [lia | lia | lia])] |].
  (* the check on again passes; again = 0; the check on size passes; size = 0: -1 *)
  do 4 zstep. first [if_lit | br K3].
  zstep. zstep. first [if_lit | br K4].
  do 5 zstep. first [if_lit | br K5].
  zstep. zstep. first [if_lit | br K6].
  do 10 zstep. release_frame FR ST usp.
  apply evt_done. unfold gunB_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I].
Qed.

(** J1 lets the push on with err Z_OK or Z_BUF_ERROR, no stall: J2, then the skip test. *)
Lemma gunB_wj1_ok : forall (Σ : rts RT) (c have nxt pos how eof past skip err : Z)
    (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd have nxt pos GZ_READ how 0 eof past skip err) -> (err = 0 \/ err = -5) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a1' a2' a3' : word),
      ms' = MS (UR xra t0 t1 t2 (wz c) a1' a2' a3' a4 a5 a6 a7 (wz (A + 120)) s3v (wz ((A + 120) ≫ 3 + SHB)) s5v
                   t3 t4 t5 t6) F (wz GUNA_SK) fc None m (seg_rom bsegs))
    (MS (UR xra t0 t1 t2 (wz c) a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6) F (wz GUNA_J1) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH Herr MI.
  unfold GUNA_J1, GUNA_SK in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  destruct Herr as [-> | ->].
  - do 5 zstep. first [if_lit | br K0].
    zstep. zstep. zstep. zstep. first [if_lit | br K1].
    zstep. first [if_lit | br K2].
    do 4 zstep. first [if_lit | br K3].
    zstep. zstep. first [if_lit | br K4].
    apply evt_done. do 3 eexists. reflexivity.
  - do 5 zstep. first [if_lit | br K0].
    zstep. zstep. zstep. zstep. first [if_lit | br K1].
    do 4 zstep. first [if_lit | br K3].
    zstep. zstep. first [if_lit | br K4].
    apply evt_done. do 3 eexists. reflexivity.
Qed.

(** J1 with a serious error, no stall, an output buffer: J2, then the skip test. *)
Lemma gunB_wj1_ser : forall (Σ : rts RT) (c have nxt pos how eof past skip err : Z)
    (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd have nxt pos GZ_READ how 0 eof past skip err) ->
  err <> 0 -> err <> -5 -> - 2 ^ 31 <= err < 2 ^ 31 -> size <> 0 -> 0 <= size < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a1' a2' a3' : word),
      ms' = MS (UR xra t0 t1 t2 (wz c) a1' a2' a3' a4 a5 a6 a7 (wz (A + 120)) s3v (wz ((A + 120) ≫ 3 + SHB)) s5v
                   t3 t4 t5 t6) F (wz GUNA_SK) fc None m (seg_rom bsegs))
    (MS (UR xra t0 t1 t2 (wz c) a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6) F (wz GUNA_J1) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH He1 He2 Her Hs Hsr MI.
  unfold GUNA_J1, GUNA_SK in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  do 5 zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K1; [exfalso; first [lia | (apply mod64_int_eq_l in K1; [lia | lia | lia])] |].
  zstep. brf K2; [exfalso; first [lia | (apply mod64_int_eq_l in K2; [lia | lia | lia])] |].
  do 4 zstep. first [if_lit | br K3].
  zstep. zstep. first [if_lit | br K4].
  do 5 zstep. first [if_lit | br K5].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K6; [exfalso; first [lia | (apply mod64_int_eq_l in K6; [lia | lia | lia])] |].
  do 4 zstep. first [if_lit | br K7].
  zstep. zstep. first [if_lit | br K8].
  apply evt_done. do 3 eexists. reflexivity.
Qed.

(** A stall (again <> 0), any err: J2's gz_error(state, Z_OK, NULL), c kept in s5; its return at [GUNA_UNR]. *)
Lemma gunB_wj1_unst : forall (Σ : rts RT) (c have nxt pos how ag eof past skip err : Z)
    (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd have nxt pos GZ_READ how ag eof past skip err) -> ag <> 0 -> - 2 ^ 31 <= ag < 2 ^ 31 ->
  - 2 ^ 31 <= err < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a3' : word),
      ms' = MS (UR (wz GUNA_UNR) t0 t1 t2 (wz A) (wz 0) (wz 0) a3' a4 a5 a6 a7 (wz (A + 120)) s3v
                   (wz ((A + 120) ≫ 3 + SHB)) (wz c) t3 t4 t5 t6) F (wz GUNA_ERR) fc None m (seg_rom bsegs))
    (MS (UR xra t0 t1 t2 (wz c) a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6) F (wz GUNA_J1) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH Hag Hagr Her MI.
  unfold GUNA_J1, GUNA_UNR, GUNA_ERR in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  do 5 zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K1.
  - (* err = Z_BUF_ERROR: J2 *)
    do 4 zstep. first [if_lit | br K3].
    zstep. rewrite sx32_wz by lia.
    zstep. brf K4; [exfalso; first [lia | (apply mod64_int_eq_l in K4; [lia | lia | lia])] |].
    do 5 zstep.
    apply evt_done. eexists. reflexivity.
  - zstep. brf K2.
    + (* err = Z_OK: J2 *)
      do 4 zstep. first [if_lit | br K3].
      zstep. rewrite sx32_wz by lia.
      zstep. brf K4; [exfalso; first [lia | (apply mod64_int_eq_l in K4; [lia | lia | lia])] |].
      do 5 zstep.
      apply evt_done. eexists. reflexivity.
    + (* a serious error: again <> 0, on to J2 *)
      do 4 zstep. first [if_lit | br K3].
      zstep. rewrite sx32_wz by lia.
      zstep. brf K5; [| exfalso; first [lia | (apply mod64_int_eq_l in K5; [lia | lia | lia])] ].
      do 4 zstep. first [if_lit | br K6].
      zstep. rewrite sx32_wz by lia.
      zstep. brf K7; [exfalso; first [lia | (apply mod64_int_eq_l in K7; [lia | lia | lia])] |].
      do 5 zstep.
      apply evt_done. eexists. reflexivity.
Qed.

(** gz_error(Z_OK) returned: c back into a0 (from s5), the skip test. *)
Lemma gunB_wunr : forall (c : Z) (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v t3 t4 t5 t6 : word) (m : mem),
  mem_inv bsegs m ->
  evt bsegs (fun ms' =>
      ms' = MS (UR xra t0 t1 t2 (wz c) a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v (wz c) t3 t4 t5 t6) F (wz GUNA_SK) fc None m
               (seg_rom bsegs))
    (MS (UR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v (wz c) t3 t4 t5 t6) F (wz GUNA_UNR) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros MI. unfold GUNA_UNR, GUNA_SK. zstep. apply evt_done. reflexivity.
Qed.

(** No skip pending, c >= 0: to the push. *)
Lemma gunB_wsk_none : forall (Σ : rts RT) (c have nxt pos how ag eof past err : Z)
    (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd have nxt pos GZ_READ how ag eof past 0 err) -> 0 <= c < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a1' a2' : word),
      ms' = MS (UR xra t0 t1 t2 (wz c) a1' a2' a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6) F (wz GUNA_P) fc None m
               (seg_rom bsegs))
    (MS (UR xra t0 t1 t2 (wz c) a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6) F (wz GUNA_SK) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH Hc MI.
  unfold GUNA_SK, GUNA_P in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  do 5 zstep. first [if_lit | br K0].
  zstep. zstep. first [if_lit | br K1].
  zstep. brf K2; [exfalso; slt_norm K2; lia |].
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(** No skip pending, c < 0: -1. *)
Lemma gunB_wsk_none_neg : forall (Σ : rts RT) (c have nxt pos how ag eof past err : Z) (j0 : list byte)
    (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -64) (gunB_fr j0) -> stk bsegs m lo (usp + -64) ->
  rw_cells bsegs m A (hd have nxt pos GZ_READ how ag eof past 0 err) -> - 2 ^ 31 <= c < 0 -> mem_inv bsegs m ->
  evt bsegs (gunB_ret (-1) [] (fun _ => True) m)
    (MS (UR xra t0 t1 t2 (wz c) a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6) F (wz GUNA_SK) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hc MI.
  unfold GUNA_SK, gunB_fr in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  do 5 zstep. first [if_lit | br K0].
  zstep. zstep. first [if_lit | br K1].
  zstep. brf K2; [| exfalso; slt_norm K2; lia].
  do 10 zstep. release_frame FR ST usp.
  apply evt_done. unfold gunB_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I].
Qed.

(** A skip pending: c kept in s5, gz_skip(state), its return at [GUNA_SKR]. *)
Lemma gunB_wsk_call : forall (Σ : rts RT) (c have nxt pos how ag eof past skip err : Z)
    (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd have nxt pos GZ_READ how ag eof past skip err) -> skip <> 0 -> 0 <= skip < 2 ^ 63 ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a1' a2' : word),
      ms' = MS (UR (wz GUNA_SKR) t0 t1 t2 (wz A) a1' a2' a3 a4 a5 a6 a7 s1v s3v s4v (wz c) t3 t4 t5 t6)
               F (wz GUNA_SKIP) fc None m (seg_rom bsegs))
    (MS (UR xra t0 t1 t2 (wz c) a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6) F (wz GUNA_SK) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH Hsk Hskr MI.
  unfold GUNA_SK, GUNA_SKR, GUNA_SKIP in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  do 5 zstep. first [if_lit | br K0].
  zstep. zstep. brf K1; [exfalso; first [lia | (apply mod64_int_eq_l in K1; [lia | lia | lia])] |].
  zstep. zstep. zstep.
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(** gz_skip returned, c < 0: -1. *)
Lemma gunB_wskr_neg : forall (Σ : rts RT) (c : Z) (j0 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -64) (gunB_fr j0) -> stk bsegs m lo (usp + -64) -> - 2 ^ 31 <= c < 0 -> mem_inv bsegs m ->
  evt bsegs (gunB_ret (-1) [] (fun _ => True) m)
    (MS (UR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v (wz c) t3 t4 t5 t6) F (wz GUNA_SKR) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST Hc MI.
  unfold GUNA_SKR, gunB_fr in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zstep. brf K0; [| exfalso; slt_norm K0; lia].
  do 10 zstep. release_frame FR ST usp.
  apply evt_done. unfold gunB_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I].
Qed.

(** gz_skip returned -1, c >= 0: -1. *)
Lemma gunB_wskr_fail : forall (Σ : rts RT) (c : Z) (j0 : list byte)
    (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -64) (gunB_fr j0) -> stk bsegs m lo (usp + -64) -> 0 <= c < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (gunB_ret (-1) [] (fun _ => True) m)
    (MS (UR xra t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v (wz c) t3 t4 t5 t6) F (wz GUNA_SKR) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST Hc MI.
  unfold GUNA_SKR, gunB_fr in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zstep. brf K0; [exfalso; slt_norm K0; lia |].
  zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep.
  do 10 zstep. release_frame FR ST usp.
  apply evt_done. unfold gunB_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I].
Qed.

(** gz_skip returned 0, c >= 0: c back into a0, to the push. *)
Lemma gunB_wskr_ok : forall (c : Z) (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v t3 t4 t5 t6 : word) (m : mem),
  0 <= c < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a1' a2' : word),
      ms' = MS (UR xra t0 t1 t2 (wz c) a1' a2' a3 a4 a5 a6 a7 s1v s3v s4v (wz c) t3 t4 t5 t6) F (wz GUNA_P) fc None m
               (seg_rom bsegs))
    (MS (UR xra t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v (wz c) t3 t4 t5 t6) F (wz GUNA_SKR) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros Hc MI.
  unfold GUNA_SKR, GUNA_P in *.
  zstep. brf K0; [exfalso; slt_norm K0; lia |].
  zstep. zstep. zstep. zstep. first [if_lit | br K1].
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The push (P)                                                              *)
(* ------------------------------------------------------------------------- *)

(* UBSan's checks on the push, as projects/zlib/gzio_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/GzU/URSkip.v and GzBS/PGzskipBW close them *)
Local Ltac utrap_cmp K :=
  exfalso; revert K;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  simpl; intros K; first [discriminate K | lia].
Lemma gunB_land64 : forall v, Z.land v 18446744073709551615 = v mod 18446744073709551616.
Proof. intros v. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma gunB_land32 : forall v, Z.land v 4294967295 = v mod 4294967296.
Proof. intros v. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. reflexivity. Qed.
Local Ltac upre K := rewrite ?gunB_land64, ?gunB_land32 in K; rewrite ?zb_lxor_ones in K by lia.
Local Ltac utrap_slt K := exfalso; upre K; slt_norm K; lia.
Local Ltac utrap_lin K := exfalso; upre K; lia.
Local Ltac ubrx := let K := fresh "K" in brf K; try first [utrap_close K | utrap_cmp K | utrap_slt K | utrap_lin K];
  try clear K.
Local Ltac kc K := exfalso; first [ lia | (apply mod64_int_eq_l in K; [lia | lia | lia]) ].

(** At the push: c in a0 and s5 as given, s1 = &err, s4 = its shadow address. *)
Local Notation UP xra t0 t1 t2 c a1 a2 a3 a4 a5 a6 a7 s3v s5v t3 t4 t5 t6 :=
  (UR xra t0 t1 t2 (wz c) a1 a2 a3 a4 a5 a6 a7 (wz (A + 120)) s3v (wz ((A + 120) ≫ 3 + SHB)) s5v t3 t4 t5 t6).

(** P, x.have = 0: the byte at the end of out (x.have = 1, x.next = out + 2 size - 1), x.pos - 1, past = 0;
    returns c. *)
Lemma gunB_wp_empty : forall (Σ : rts RT) (c nxt pos how ag eof past skip err : Z) (ob : list byte) (j0 : list byte)
    (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3v s5v t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) -> In (outp, 2 * size) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -64) (gunB_fr j0) -> stk bsegs m lo (usp + -64) ->
  rw_cells bsegs m A (hd 0 nxt pos GZ_READ how ag eof past skip err) ->
  u8arr bsegs m outp ob -> Z.of_nat (length ob) = 2 * size ->
  0 < size < 2 ^ 30 -> 0 < outp -> outp + 2 * size <= lo -> (A + 248 <= outp \/ outp + 2 * size <= A) ->
  - 2 ^ 62 <= pos <= 2 ^ 62 -> 0 <= c < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (gunB_ret c [(A, A + 136); (outp, outp + 2 * size)]
               (fun m' => rw_cells bsegs m' A (hd 1 (outp + 2 * size - 1) (pos - 1) GZ_READ how ag eof 0 skip err)
                          /\ u8arr bsegs m' outp (upd ob (Z.to_nat (2 * size - 1)) (Z_to_bv 8 c))) m)
    (MS (UP xra t0 t1 t2 c a1 a2 a3 a4 a5 a6 a7 s3v s5v t3 t4 t5 t6) F (wz GUNA_P) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN INP FR ST GH U Lob Hs Ho Hol Hoa Hp Hc MI.
  unfold GUNA_P, gunB_fr in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136); (outp, outp + 2 * size)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136); (outp, outp + 2 * size)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_cons; [| apply wclient_nil]];
        intros x Hx; right; right; left;
        [exists A, 248; split; [exact IN| lia] | exists outp, (2 * size); split; [exact INP| lia]]).
  pose proof (af_live_range RT AF Σ m _ _ HA INP) as (P0 & Pe & _).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  unfold STACK_WIN, USTACK_TOP, SEGTOP_A in Pe, SPR.
  set (bo := outp + 2 * size - 1).
  assert (LND : Z.land bo 7 = bo mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (keep_intro _ INP) as KP. clear INP.
  (* the check on x.have passes; x.have = 0: to the empty arm *)
  do 4 zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia.
  zstep. first [if_lit | br K1].
  zstep. zstep. first [if_lit | br K2].
  (* x.have = 1 *)
  zstep. zstep. ls.
  (* the checks on out and size pass; out, size; out + 2 size neither wraps nor is NULL, out is not NULL *)
  do 4 zstep. first [if_lit | br K3].
  do 6 zstep. first [if_lit | br K4].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. try rewrite gunA_shl33 by lia.
  zstep. zstep. ubrx.
  do 4 zstep. ubrx.
  zstep. ubrx.
  zstep. zstep. ubrx.
  (* the check on x.next passes; x.next = out + 2 size - 1 *)
  do 5 zstep. first [if_lit | br K5].
  zstep. try replace (outp + 2 * size + -1) with bo in * by (unfold bo; lia).
  try replace (2 * size + outp + -1) with bo in * by (unfold bo; lia). ls.
  zstep. zstep.
  (* the byte's shadow byte, read from the runtime at the current memory *)
  pose proof (AM _ MU WM) as HAc.
  unfold keep in KP.
  destruct (proj2 (af_acc_live RT AF Σ _ outp (2 * size) HAc KP) (2 * size - 1) ltac:(lia)) as (b & HB & SB).
  replace (outp + (2 * size - 1)) with bo in HB, SB by (unfold bo; lia).
  unfold shad in HB.
  replace (bo / 8) with (Z.shiftr bo 3) in HB by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (bytes_at_ov_read bsegs _ _ _ 0 1 HB ltac:(cbn; lia)) as RD.
  rewrite Z.add_0_r in RD.
  cbn [firstn skipn] in RD.
  unfold sh_ok in SB.
  pose proof (Z.mod_pos_bound bo 8 ltac:(lia)) as NM.
  destruct SB as [Sb0 | (Sb1 & Sb2)];
    [ assert (Eb : b = Z_to_bv 8 0) by (apply bv_eq; rewrite Sb0; reflexivity); subst b;
      zstep; zstep; first [if_lit | br K6]
    | assert (Es : sxb b = wz (bv_unsigned b))
        by (unfold sxb, bv_signed, bv_swrap, bv_wrap; change (bv_half_modulus 8) with 128;
            change (bv_modulus 8) with 256; f_equal; rewrite Z.mod_small by lia; lia);
      zstep; zstep; rewrite Es; br K6; zstep; rewrite ?LND; zstep; brf K7;
      [ | rewrite !signed_wz in K7 by lia; exfalso; lia ] ].
  all: unfold bo in *.
  all: gunA_sb U (2 * size - 1).
  (* the check on x.pos passes; x.pos - 1 does not overflow (UBSan); x.pos - 1 *)
  all: do 5 zstep.
  all: first [if_lit | br K8].
  all: zstep; zstep; zstep; ubrx.
  all: zstep; zstep; first [if_lit | br K9].
  all: ls.
  (* the check on past passes; past = 0; the epilogue *)
  all: do 5 zstep.
  all: first [if_lit | br K10].
  all: ls; zstep.
  all: do 9 zstep.
  all: release_frame FR ST usp.
  all: rewrite gunA_byte in U by lia.
  all: apply evt_done; unfold gunB_ret; do 15 eexists; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [exact MI|]; split; [exact ST|].
  all: split; [unfold gunA_hd, GZ_READ; exact GH| exact U].
Qed.

(** P, no room (x.have = 2 size), err Z_OK or Z_BUF_ERROR: gz_error(state, Z_DATA_ERROR, "out of room to push
    characters"), which returns to RE. *)
Lemma gunB_wp_full : forall (Σ : rts RT) (c nxt pos how ag eof past skip err : Z)
    (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3v s5v t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd (2 * size) nxt pos GZ_READ how ag eof past skip err) -> 0 < size < 2 ^ 30 ->
  (err = 0 \/ err = -5) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a3' a4' a5' a6' a7' t0' : word),
      ms' = MS (UR (wz GUNA_RE) t0' t1 t2 (wz A) (wz (-3)) (wz GUNA_MSG) a3' a4' a5' a6' a7' (wz (A + 120)) s3v
                   (wz ((A + 120) ≫ 3 + SHB)) s5v t3 t4 t5 t6)
               F (wz GUNA_ERR) fc None m (seg_rom bsegs))
    (MS (UP xra t0 t1 t2 c a1 a2 a3 a4 a5 a6 a7 s3v s5v t3 t4 t5 t6) F (wz GUNA_P) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH Hs Herr MI.
  unfold GUNA_P, GUNA_RE, GUNA_ERR, GUNA_MSG in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  do 4 zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia.
  zstep. brf K1; [kc K1|].
  do 5 zstep. first [if_lit | br K2].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K3;
    [exfalso; apply K3; rewrite Z.shiftl_mul_pow2 by lia; f_equal; f_equal; first [lia | rewrite gunA_swrap32 by lia; lia]|].
  zstep. zstep. first [if_lit | br K4].
  destruct Herr as [-> | ->].
  - zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K5].
    do 5 zstep.
    apply evt_done. do 6 eexists. reflexivity.
  - zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K5].
    zstep. zstep. first [if_lit | br K6].
    do 5 zstep.
    apply evt_done. do 6 eexists. reflexivity.
Qed.

(** P, no room, a serious error pending: -1 (the error kept). *)
Lemma gunB_wp_keep : forall (Σ : rts RT) (c nxt pos how ag eof past skip err : Z) (j0 : list byte)
    (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3v s5v t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -64) (gunB_fr j0) -> stk bsegs m lo (usp + -64) ->
  rw_cells bsegs m A (hd (2 * size) nxt pos GZ_READ how ag eof past skip err) -> 0 < size < 2 ^ 30 ->
  err <> 0 -> err <> -5 -> - 2 ^ 31 <= err < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (gunB_ret (-1) [] (fun _ => True) m)
    (MS (UP xra t0 t1 t2 c a1 a2 a3 a4 a5 a6 a7 s3v s5v t3 t4 t5 t6) F (wz GUNA_P) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN FR ST GH Hs He1 He2 Her MI.
  unfold GUNA_P, gunB_fr in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  do 4 zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia.
  zstep. brf K1; [kc K1|].
  do 5 zstep. first [if_lit | br K2].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K3;
    [exfalso; apply K3; rewrite Z.shiftl_mul_pow2 by lia; f_equal; f_equal; first [lia | rewrite gunA_swrap32 by lia; lia]|].
  zstep. zstep. first [if_lit | br K4].
  zstep. rewrite sx32_wz by lia. zstep. brf K5; [kc K5 |].
  zstep. zstep. brf K6; [| kc K6].
  do 10 zstep. release_frame FR ST usp.
  apply evt_done. unfold gunB_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I].
Qed.

(** RE (gz_error returned): -1. *)
Lemma gunB_wre : forall (j0 : list byte) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6 : word) (m : mem),
  rw_cells bsegs m (usp + -64) (gunB_fr j0) -> stk bsegs m lo (usp + -64) -> mem_inv bsegs m ->
  evt bsegs (gunB_ret (-1) [] (fun _ => True) m)
    (MS (UR (wz GUNA_RE) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6) F (wz GUNA_RE) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros FR ST MI.
  unfold GUNA_RE, gunB_fr in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  do 11 zstep. release_frame FR ST usp.
  apply evt_done. unfold gunB_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I].
Qed.

(** P, 0 < x.have < 2 size, x.next past out's start: the byte before x.next (x.have + 1, x.next - 1), x.pos - 1,
    past = 0; returns c. *)
Lemma gunB_wp_insert : forall (Σ : rts RT) (c have nxt pos how ag eof past skip err : Z) (ob : list byte)
    (j0 : list byte) (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3v s5v t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) -> In (outp, 2 * size) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -64) (gunB_fr j0) -> stk bsegs m lo (usp + -64) ->
  rw_cells bsegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  u8arr bsegs m outp ob -> Z.of_nat (length ob) = 2 * size ->
  0 < size < 2 ^ 30 -> 0 < have < 2 * size -> outp < nxt <= outp + 2 * size -> 0 < outp -> outp + 2 * size <= lo ->
  (A + 248 <= outp \/ outp + 2 * size <= A) -> - 2 ^ 62 <= pos <= 2 ^ 62 -> 0 <= c < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (gunB_ret c [(A, A + 136); (outp, outp + 2 * size)]
               (fun m' => rw_cells bsegs m' A (hd (have + 1) (nxt - 1) (pos - 1) GZ_READ how ag eof 0 skip err)
                          /\ u8arr bsegs m' outp (upd ob (Z.to_nat (nxt - 1 - outp)) (Z_to_bv 8 c))) m)
    (MS (UP xra t0 t1 t2 c a1 a2 a3 a4 a5 a6 a7 s3v s5v t3 t4 t5 t6) F (wz GUNA_P) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN INP FR ST GH U Lob Hs Hh Hn Ho Hol Hoa Hp Hc MI.
  unfold GUNA_P, gunB_fr in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136); (outp, outp + 2 * size)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136); (outp, outp + 2 * size)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_cons; [| apply wclient_nil]];
        intros x Hx; right; right; left;
        [exists A, 248; split; [exact IN| lia] | exists outp, (2 * size); split; [exact INP| lia]]).
  pose proof (af_live_range RT AF Σ m _ _ HA INP) as (P0 & Pe & _).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  unfold STACK_WIN, USTACK_TOP, SEGTOP_A in Pe, SPR.
  set (bo := nxt - 1).
  assert (LND : Z.land bo 7 = bo mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (keep_intro _ INP) as KP. clear INP.
  (* the check on x.have passes; x.have <> 0; the check on size passes; x.have <> 2 size *)
  do 4 zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia.
  zstep. brf K1; [kc K1|].
  do 5 zstep. first [if_lit | br K2].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K3;
    [| exfalso; rewrite Z.shiftl_mul_pow2 in K3 by lia; rewrite !gunA_swrap32 in K3 by lia;
       rewrite !Z.mod_small in K3 by lia; lia].
  (* the checks on x.next and out pass; x.next <> out *)
  do 5 zstep. first [if_lit | br K4].
  do 5 zstep. first [if_lit | br K5].
  zstep. zstep. zstep. brf K6; [| kc K6].
  (* the check on x.have passes; x.have + 1; x.next - 1 is not NULL (UBSan) *)
  zstep. zstep. first [if_lit | br K7].
  zstep. rewrite sx32_wz by lia. zstep. zstep. ls.
  zstep. ubrx.
  (* the check on x.next passes; x.next - 1 *)
  zstep. zstep. first [if_lit | br K8].
  zstep. replace (nxt + -1) with bo in * by (unfold bo; lia). ls.
  zstep. zstep.
  pose proof (AM _ MU WM) as HAc.
  unfold keep in KP.
  destruct (proj2 (af_acc_live RT AF Σ _ outp (2 * size) HAc KP) (nxt - 1 - outp) ltac:(lia)) as (b & HB & SB).
  replace (outp + (nxt - 1 - outp)) with bo in HB, SB by (unfold bo; lia).
  unfold shad in HB.
  replace (bo / 8) with (Z.shiftr bo 3) in HB by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (bytes_at_ov_read bsegs _ _ _ 0 1 HB ltac:(cbn; lia)) as RD.
  rewrite Z.add_0_r in RD.
  cbn [firstn skipn] in RD.
  unfold sh_ok in SB.
  pose proof (Z.mod_pos_bound bo 8 ltac:(lia)) as NM.
  destruct SB as [Sb0 | (Sb1 & Sb2)];
    [ assert (Eb : b = Z_to_bv 8 0) by (apply bv_eq; rewrite Sb0; reflexivity); subst b;
      zstep; zstep; first [if_lit | br K9]
    | assert (Es : sxb b = wz (bv_unsigned b))
        by (unfold sxb, bv_signed, bv_swrap, bv_wrap; change (bv_half_modulus 8) with 128;
            change (bv_modulus 8) with 256; f_equal; rewrite Z.mod_small by lia; lia);
      zstep; zstep; rewrite Es; br K9; zstep; rewrite ?LND; zstep; brf K9';
      [ | rewrite !signed_wz in K9' by lia; exfalso; lia ] ].
  all: unfold bo in *.
  all: gunA_sb U (nxt - 1 - outp).
  all: do 5 zstep.
  all: first [if_lit | br K10].
  all: zstep; zstep; zstep; ubrx.
  all: zstep; zstep; first [if_lit | br K11].
  all: ls.
  all: do 5 zstep.
  all: first [if_lit | br K12].
  all: ls; zstep.
  all: do 9 zstep.
  all: release_frame FR ST usp.
  all: rewrite gunA_byte in U by lia.
  all: apply evt_done; unfold gunB_ret; do 15 eexists; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [exact MI|]; split; [exact ST|].
  all: split; [unfold gunA_hd, GZ_READ; exact GH| exact U].
Qed.

End Walks.
