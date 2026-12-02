(* SPDX-License-Identifier: MIT *)
(** * GzA.PGzungetcA — gzungetc's machine stretches on gzio's ASan image, zlib 1.4

    gzungetc (ASan 0xa3a20; gz_skip inlined, its loop at 0xa3bf0): a 192-byte frame saving ra and s0-s11 (slots 0 ..
    80 are locals: 8 .. 56 and 72 are the skip loop's spills, 64 / 80 hold err's shadow address and err's address),
    s0 = c, s1 = the state, s2 = the shadow base (from the GOT cell), s3 = state >> 3. The segments run between the
    calls (gz_look, gz_error, gz_fetch); projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzRU/RUngetc.v (the plain 1.4 walk) is the template:
    - [gunA_wnull] (file NULL), [gunA_wnotread] (mode is not GZ_READ): -1;
    - [gunA_wtolook] (how = LOOK, x.have = 0): gz_look(state), its return at [GUNA_J1]; [gunA_wentry]: any other read
      state, to [GUNA_J1];
    - at J1, 1.4's entry test: [gunA_wj1_refused] (a serious error, no stall, no output buffer: -1),
      [gunA_wj1_noag] (on, no stall: to the skip test [GUNA_SK]), [gunA_wj1_unst] (on, a stall: gz_error(state, Z_OK,
      NULL), which returns to [GUNA_SK]);
    - at SK: [gunA_wsk_none] / [gunA_wsk_none_neg] (no skip pending: to the push [GUNA_P] if c >= 0, else -1),
      [gunA_wsk_loop] (the loop's registers and spills set, to the loop's head [GUNA_L]);
    - at L (the inlined gz_skip): [gunA_wl_part] / [gunA_wl_done] (x.have covers what is left: skip it, to the exit
      [GUNA_X]), [gunA_wl_more] (skip all x.have bytes, L again), [gunA_wl_tofetch] (nothing pending, eof clear:
      gz_fetch(state), which returns to [GUNA_RF]), [gunA_wl_eof_go] (at the end of the input with no error to raise:
      skip := 0, past := 1, to X), [gunA_wl_eof_err] (inside a gzip member with err Z_OK: gz_error(state, Z_BUF_ERROR,
      "unexpected end of file"), which returns to [GUNA_PAST]); [gunA_wpast] (skip := 0, past := 1, to X);
    - at RF: [gunA_wfetch_fail] (gz_fetch failed with nothing pending: -1), [gunA_wfetch_more] (skip left: L),
      [gunA_wfetch_done] (none left: X);
    - at X: [gunA_wx_neg] (c < 0: -1), [gunA_wx] (to P; the loop's frame read as raw bytes, [gunA_frL_frS]);
    - at P: [gunA_wp_empty] (the byte at the end of out), [gunA_wp_full] (no room, err Z_OK / Z_BUF_ERROR:
      gz_error(state, Z_DATA_ERROR, "out of room to push characters"), which returns to [GUNA_RE]) with [gunA_wre]
      (-1), [gunA_wp_keep] (no room, a serious error pending: -1), [gunA_wp_insert] (the byte before x.next).
    The slide at 0xa3f64 is not walked: it runs only when x.next is out's start with bytes pending, which gz_er makes
    the no-room arm (GzRU.UngModel's header).  Each field access has its inline check; the state is a live chunk, so
    each check's shadow byte is 0 ([solve_load_shz]); the byte stored into out is checked on its chunk's shadow byte (0,
    or a partial granule covering it: [af_acc_live]).  The head is [gunA_hd]: [GzRel.gz_head] with pad0's junk (68)
    and again (76) as word cells (GzR.RLook's [glk_hd] cells). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec Arr ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import KitA.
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

Definition GUNA : Z := 0xa39c0.
Definition GUNA_J1 : Z := 0xa3a70.     (* the entry test; gz_look's return *)
Definition GUNA_SK : Z := 0xa3afc.     (* the skip test; gz_error(Z_OK)'s return *)
Definition GUNA_L : Z := 0xa3b90.      (* the skip loop's head *)
Definition GUNA_RF : Z := 0xa3c34.     (* return from gz_fetch, in the skip loop *)
Definition GUNA_PAST : Z := 0xa3cf4.   (* the end of the input: skip = 0, past = 1 (gz_error(Z_BUF_ERROR)'s return) *)
Definition GUNA_X : Z := 0xa3d1c.      (* the skip loop's exit: c < 0 ? *)
Definition GUNA_P : Z := 0xa3d2c.      (* the push *)
Definition GUNA_RE : Z := 0xa3d98.     (* return from gz_error(Z_DATA_ERROR) *)
Definition GUNA_LOOK : Z := 0xa41f8.
Definition GUNA_FETCH : Z := 0xa4ee8.
Definition GUNA_ERR : Z := 0x889f8.
Definition GUNA_MSG : Z := 0x23e00.    (* "out of room to push characters" *)
Definition GUNA_EMSG : Z := 0x23e40.   (* "unexpected end of file" *)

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

(** A byte store into an array of the memory ([gun_sb] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzRU/RUngetc.v on this image). *)
Ltac gunA_sb U IDX :=
  let SOK := fresh "SOK" in
  let U' := fresh "U" in
  lazymatch type of U with u8arr _ ?mm ?Aa ?bs =>
    pose proof (u8arr_store_ok asegs mm Aa bs IDX _ U ltac:(lia) eq_refl) as SOK end;
  step;
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mm ?a (le1 ?v)) _) =>
    lazymatch type of U with u8arr _ _ ?Aa ?bs =>
      replace (write_to_mem mm a (le1 v)) with (write_to_mem mm (wa (Aa + IDX)) [Z_to_bv 8 (bv_unsigned v)])
        by (f_equal; try reflexivity; unfold wa; f_equal; lia);
      pose proof (u8arr_write asegs mm Aa bs IDX (Z_to_bv 8 (bv_unsigned v)) U ltac:(lia)) as U'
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
Hypothesis LO : lo <= usp - 192.
Hypothesis SPH : usp + 16 <= USTACK_TOP.

(** The frame from gzungetc's sp at the entry: the eleven local slots raw, then the saved s11 .. s0 and ra. *)
Definition gunA_frE (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 : list byte) : list cell :=
  [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; CB 8 j40; CB 8 j48; CB 8 j56; CB 8 j64; CB 8 j72; CB 8 j80;
   C8 cs11; C8 cs10; C8 cs9; C8 cs8; C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra].

(** gzungetc's return with [r]: the saved registers back, [P] of the memory, written only inside [W]. *)
Definition gunA_ret (r : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz r) a1 a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10
                  cs11 t3 t4 t5 t6) F (ret_pc cra) fc None m' (seg_rom asegs)
    /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo usp /\ P m'.

(* ------------------------------------------------------------------------- *)
(* The entry                                                                 *)
(* ------------------------------------------------------------------------- *)

(** file = NULL: -1 (the frame is pushed and popped first). *)
Lemma gunA_wnull : forall (c : Z) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  stk asegs m lo usp -> mem_inv asegs m ->
  evt asegs (gunA_ret (-1) [(usp - 192, usp)] (fun _ => True) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz c) (wz 0) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10
       cs11 t3 t4 t5 t6 F fc GUNA m).
Proof.
  intros until m. intros ST MI.
  unfold entry_st, GUNA.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 192, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  carve_frame 192%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 192 _ []
           [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep. zstep. first [if_lit | if_true].
  do 16 zstep. release_frame FR ST usp.
  apply evt_done. unfold gunA_ret. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 192) with (usp + -192) by lia; exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact ST| exact I].
Qed.

(** Not a read state: -1. *)
Lemma gunA_wnotread : forall (Σ : rts RT) (c have nxt pos mode how ag eof past skip err : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk asegs m lo usp -> client_consts m -> rw_cells asegs m A (hd have nxt pos mode how ag eof past skip err) ->
  - 2 ^ 31 <= mode < 2 ^ 31 -> mode <> GZ_READ -> mem_inv asegs m ->
  evt asegs (gunA_ret (-1) [(usp - 192, usp)] (fun _ => True) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz c) (wz A) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10
       cs11 t3 t4 t5 t6 F fc GUNA m).
Proof.
  intros until m. intros HA LOW IN ST CC GH Hm NR MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GUNA, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gunA_hd in GH. unfold GZ_READ in NR.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 192, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 192, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 192%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 192 _ []
           [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep. zstep. br K0.
  do 10 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  2: (apply mod64_int_eq_l in K2; [exfalso; exact (NR K2)| lia| lia]).
  do 16 zstep. release_frame FR ST usp.
  apply evt_done. unfold gunA_ret. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 192) with (usp + -192) by lia; exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact ST| exact I].
Qed.

(** At the entry test (J1): s0 = c, s1 = the state, s2 = the shadow base, s3 = state >> 3, s5 = &how, s6 its
    shadow address; the frame's local slots raw. *)
Definition gunA_j1 (c : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem)
                    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 : list byte),
    ms' = MS (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 (wz c) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
                  (wz SHB) (wz (A ≫ 3)) cs4 (wz (A + 72)) (wz ((A + 72) ≫ 3 + SHB)) cs7 cs8 cs9 cs10 cs11 t3 t4 t5 t6)
             F (wz GUNA_J1) fc None m' (seg_rom asegs)
    /\ rw_cells asegs m' (usp + -192) (gunA_frE j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80)
    /\ stk asegs m' lo (usp + -192) /\ P m' /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m'.

(** A fresh read state (how = LOOK, x.have = 0): to gz_look(state), which returns to J1. *)
Lemma gunA_wtolook : forall (Σ : rts RT) (c nxt pos ag eof past skip err : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk asegs m lo usp -> client_consts m -> rw_cells asegs m A (hd 0 nxt pos GZ_READ LOOK ag eof past skip err) ->
  mem_inv asegs m ->
  evt asegs (fun ms' => exists (a1' a2' a3' a4' a5' a6' a7' : word) (m' : mem)
                               (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 : list byte),
      ms' = MS (mkR (wz GUNA_J1) (wz (usp + -192)) gp tp t0 t1 t2 (wz c) (wz A) (wz A) a1' a2' a3' a4' a5' a6' a7'
                    (wz SHB) (wz (A ≫ 3)) cs4 (wz (A + 72)) (wz ((A + 72) ≫ 3 + SHB)) cs7 cs8 cs9 cs10 cs11
                    t3 t4 t5 t6)
               F (wz GUNA_LOOK) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' (usp + -192) (gunA_frE j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80)
      /\ stk asegs m' lo (usp + -192)
      /\ rw_cells asegs m' A (hd 0 nxt pos GZ_READ LOOK ag eof past skip err)
      /\ munch [(usp - 192, usp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz c) (wz A) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10
       cs11 t3 t4 t5 t6 F fc GUNA m).
Proof.
  intros until m. intros HA LOW IN ST CC GH MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GUNA, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gunA_hd in GH. unfold GZ_READ, LOOK in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 192, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 192, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 192%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 192 _ []
           [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep. zstep. br K0.
  do 10 zstep. first [if_lit | br K1].
  zstep. zstep. zstep. zstep. first [if_lit | br K2].
  do 5 zstep. first [if_lit | br K3].
  zstep. zstep. zstep. first [if_lit | br K4].
  zstep. zstep. zstep. first [if_lit | br K5].
  zstep. zstep. first [if_lit | br K6].
  zstep. zstep.
  apply evt_done. do 19 eexists. split; [reflexivity|].
  split; [unfold gunA_frE; exact FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ, LOOK; exact GH|].
  split; [replace (usp - 192) with (usp + -192) by lia; exact MU|]. split; [exact WM| exact MI].
Qed.

(** A read state that is not fresh (how <> LOOK, or bytes pending): on to J1. *)
Lemma gunA_wentry : forall (Σ : rts RT) (c have nxt pos how ag eof past skip err : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk asegs m lo usp -> client_consts m -> rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  - 2 ^ 31 <= how < 2 ^ 31 -> - 2 ^ 31 <= have < 2 ^ 31 -> (how <> LOOK \/ have <> 0) -> mem_inv asegs m ->
  evt asegs (gunA_j1 c [(usp - 192, usp)]
               (fun m' => rw_cells asegs m' A (hd have nxt pos GZ_READ how ag eof past skip err)) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz c) (wz A) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10
       cs11 t3 t4 t5 t6 F fc GUNA m).
Proof.
  intros until m. intros HA LOW IN ST CC GH Hh Hv NF MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GUNA, GUNA_J1, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gunA_hd in GH. unfold GZ_READ in GH. unfold LOOK in NF.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 192, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 192, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 192%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 192 _ []
           [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep. zstep. br K0.
  do 10 zstep. first [if_lit | br K1].
  zstep. zstep. zstep. zstep. first [if_lit | br K2].
  do 5 zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. brf K4.
  2: (apply mod64_int_eq_l in K4; [| lia | lia];
      zstep; zstep; zstep; first [if_lit | br K5];
      zstep; rewrite sx32_wz by lia;
      zstep; brf K6;
      [| apply mod64_int_eq_l in K6; [exfalso; destruct NF; contradiction| lia| lia]]).
  all: apply evt_done; unfold gunA_j1; do 28 eexists; split; [reflexivity|].
  all: split; [unfold gunA_frE; exact FR|]; split; [exact ST|]; split; [unfold gunA_hd, GZ_READ; exact GH|].
  all: split; [replace (usp - 192) with (usp + -192) by lia; exact MU|]; split; [exact WM| exact MI].
Qed.

(* ------------------------------------------------------------------------- *)
(* The entry test (J1), the stall test, and the skip test (SK)               *)
(* ------------------------------------------------------------------------- *)

(** From the entry test on, the frame's slot 64 holds err's shadow address and slot 80 err's address. *)
Definition gunA_frS (j0 j8 j16 j24 j32 j40 j48 j56 j72 : list byte) : list cell :=
  [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; CB 8 j40; CB 8 j48; CB 8 j56; C8 (wz ((A + 120) ≫ 3 + SHB));
   CB 8 j72; C8 (wz (A + 120));
   C8 cs11; C8 cs10; C8 cs9; C8 cs8; C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra].

(** At the skip test (SK): the registers of J1, the frame [gunA_frS]. *)
Definition gunA_sk (c : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem)
                    (j0 j8 j16 j24 j32 j40 j48 j56 j72 : list byte),
    ms' = MS (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 (wz c) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
                  (wz SHB) (wz (A ≫ 3)) cs4 (wz (A + 72)) (wz ((A + 72) ≫ 3 + SHB)) cs7 cs8 cs9 cs10 cs11 t3 t4 t5 t6)
             F (wz GUNA_SK) fc None m' (seg_rom asegs)
    /\ rw_cells asegs m' (usp + -192) (gunA_frS j0 j8 j16 j24 j32 j40 j48 j56 j72)
    /\ stk asegs m' lo (usp + -192) /\ P m' /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m'.

(** J1 refuses (err is neither Z_OK nor Z_BUF_ERROR, no stall, no output buffer): -1. *)
Lemma gunA_wj1_refused : forall (Σ : rts RT) (c have nxt pos how eof past skip err : Z)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -192) (gunA_frE j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80) -> stk asegs m lo (usp + -192) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how 0 eof past skip err) ->
  err <> 0 -> err <> -5 -> - 2 ^ 31 <= err < 2 ^ 31 -> size = 0 -> mem_inv asegs m ->
  evt asegs (gunA_ret (-1) [(usp - 192, usp)] (fun _ => True) m)
    (MS (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 (wz c) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             (wz SHB) (wz (A ≫ 3)) cs4 (wz (A + 72)) (wz ((A + 72) ≫ 3 + SHB)) cs7 cs8 cs9 cs10 cs11 t3 t4 t5 t6)
        F (wz GUNA_J1) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH He1 He2 Her Hs MI.
  unfold GUNA_J1, gunA_frE in *. unfold gunA_hd in GH. unfold GZ_READ in GH. rewrite Hs in GH.
  pose proof (munch_refl [(usp - 192, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(usp - 192, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  zstep. zstep. zstep. lstep. zstep. zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K1; [exfalso; apply mod64_int_eq_l in K1; [lia | lia | lia] |].
  zstep. brf K2; [exfalso; apply mod64_int_eq_l in K2; [lia | lia | lia] |].
  do 4 zstep. first [if_lit | br K3].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K4].
  do 5 zstep. first [if_lit | br K5].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K6].
  do 16 zstep. release_frame FR ST usp.
  apply evt_done. unfold gunA_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I].
Qed.

(** J1 lets the push on (err Z_OK / Z_BUF_ERROR, or an output buffer), no stall: to the skip test. *)
Lemma gunA_wj1_noag : forall (Σ : rts RT) (c have nxt pos how eof past skip err : Z)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -192) (gunA_frE j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80) -> stk asegs m lo (usp + -192) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how 0 eof past skip err) ->
  (err = 0 \/ err = -5 \/ size <> 0) -> - 2 ^ 31 <= err < 2 ^ 31 -> - 2 ^ 31 <= size < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (gunA_sk c [(usp - 192, usp)] (fun m' => rw_cells asegs m' A (hd have nxt pos GZ_READ how 0 eof past skip err)) m)
    (MS (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 (wz c) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             (wz SHB) (wz (A ≫ 3)) cs4 (wz (A + 72)) (wz ((A + 72) ≫ 3 + SHB)) cs7 cs8 cs9 cs10 cs11 t3 t4 t5 t6)
        F (wz GUNA_J1) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hgo Her Hsz MI.
  unfold GUNA_J1, GUNA_SK, gunA_frE in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(usp - 192, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(usp - 192, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  zstep. zstep. zstep. lstep. zstep. zstep. first [if_lit | br K0].
  destruct (Z.eq_dec err 0) as [E0|N0]; [subst err|].
  - (* err = Z_OK *)
    zstep. try rewrite sx32_wz by lia.
    zstep. zstep. zstep. first [if_lit | br K1].
    zstep. first [if_lit | br K2].
    do 4 zstep. first [if_lit | br K7].
    lstep. zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K8].
    apply evt_done; unfold gunA_sk; do 26 eexists; split; [reflexivity|].
    split; [unfold gunA_frS; exact FR|]; split; [exact ST|]; split; [unfold gunA_hd, GZ_READ; exact GH|].
    split; [replace (usp - 192) with (usp + -192) by lia; exact MU|]; split; [exact WM| exact MI].
  - destruct (Z.eq_dec err (-5)) as [E5|N5]; [subst err|].
    + (* err = Z_BUF_ERROR *)
      zstep. try rewrite sx32_wz by lia.
      zstep. zstep. zstep. first [if_lit | br K1].
      do 4 zstep. first [if_lit | br K7].
      lstep. zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K8].
      apply evt_done; unfold gunA_sk; do 26 eexists; split; [reflexivity|].
      split; [unfold gunA_frS; exact FR|]; split; [exact ST|]; split; [unfold gunA_hd, GZ_READ; exact GH|].
      split; [replace (usp - 192) with (usp + -192) by lia; exact MU|]; split; [exact WM| exact MI].
    + (* a serious error: an output buffer *)
      assert (Hsn : size <> 0) by (destruct Hgo as [E|[E|E]]; [exfalso; exact (N0 E)| exfalso; exact (N5 E)| exact E]).
      zstep. rewrite sx32_wz by lia.
      zstep. zstep. zstep. brf K1; [exfalso; apply mod64_int_eq_l in K1; [lia | lia | lia] |].
      zstep. brf K2; [exfalso; apply mod64_int_eq_l in K2; [lia | lia | lia] |].
      do 4 zstep. first [if_lit | br K3].
      zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K4].
      do 5 zstep. first [if_lit | br K5].
      zstep. rewrite sx32_wz by lia. zstep. brf K6; [exfalso; apply mod64_int_eq_l in K6; [lia | lia | lia] |].
      do 4 zstep. first [if_lit | br K7].
      lstep. zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K8].
  all: apply evt_done; unfold gunA_sk; do 26 eexists; split; [reflexivity|].
  all: split; [unfold gunA_frS; exact FR|]; split; [exact ST|]; split; [unfold gunA_hd, GZ_READ; exact GH|].
  all: split; [replace (usp - 192) with (usp + -192) by lia; exact MU|]; split; [exact WM| exact MI].
Qed.

(** J1 lets the push on, a stall (again <> 0): gz_error(state, Z_OK, NULL), which returns to the skip test. *)
Lemma gunA_wj1_unst : forall (Σ : rts RT) (c have nxt pos how ag eof past skip err : Z)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -192) (gunA_frE j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80) -> stk asegs m lo (usp + -192) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  ag <> 0 -> - 2 ^ 31 <= ag < 2 ^ 31 -> - 2 ^ 31 <= err < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (a3' a4' a5' a6' a7' : word) (m' : mem) (j0' j8' j16' j24' j32' j40' j48' j56' j72' : list byte),
      ms' = MS (mkR (wz GUNA_SK) (wz (usp + -192)) gp tp t0 t1 t2 (wz c) (wz A) (wz A) (wz 0) (wz 0) a3' a4' a5' a6' a7'
                    (wz SHB) (wz (A ≫ 3)) cs4 (wz (A + 72)) (wz ((A + 72) ≫ 3 + SHB)) cs7 cs8 cs9 cs10 cs11
                    t3 t4 t5 t6)
               F (wz GUNA_ERR) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' (usp + -192) (gunA_frS j0' j8' j16' j24' j32' j40' j48' j56' j72')
      /\ stk asegs m' lo (usp + -192)
      /\ rw_cells asegs m' A (hd have nxt pos GZ_READ how ag eof past skip err)
      /\ munch [(usp - 192, usp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (MS (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 (wz c) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             (wz SHB) (wz (A ≫ 3)) cs4 (wz (A + 72)) (wz ((A + 72) ≫ 3 + SHB)) cs7 cs8 cs9 cs10 cs11 t3 t4 t5 t6)
        F (wz GUNA_J1) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hag Hagr Her MI.
  unfold GUNA_J1, GUNA_SK, GUNA_ERR, gunA_frE in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(usp - 192, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(usp - 192, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  zstep. zstep. zstep. lstep. zstep. zstep. first [if_lit | br K0].
  destruct (Z.eq_dec err 0) as [E0|N0]; [subst err|].
  - (* err = Z_OK *)
    zstep. try rewrite sx32_wz by lia.
    zstep. zstep. zstep. first [if_lit | br K1].
    zstep. first [if_lit | br K2].
    do 4 zstep. first [if_lit | br K7].
    lstep. zstep. rewrite sx32_wz by lia. zstep. brf K8; [exfalso; apply mod64_int_eq_l in K8; [lia | lia | lia] |].
    do 4 zstep.
    apply evt_done; do 15 eexists; split; [reflexivity|].
    split; [unfold gunA_frS; exact FR|]; split; [exact ST|]; split; [unfold gunA_hd, GZ_READ; exact GH|].
    split; [replace (usp - 192) with (usp + -192) by lia; exact MU|]; split; [exact WM| exact MI].
  - destruct (Z.eq_dec err (-5)) as [E5|N5]; [subst err|].
    + (* err = Z_BUF_ERROR *)
      zstep. try rewrite sx32_wz by lia.
      zstep. zstep. zstep. first [if_lit | br K1].
      do 4 zstep. first [if_lit | br K7].
      lstep. zstep. rewrite sx32_wz by lia. zstep. brf K8; [exfalso; apply mod64_int_eq_l in K8; [lia | lia | lia] |].
      do 4 zstep.
      apply evt_done; do 15 eexists; split; [reflexivity|].
      split; [unfold gunA_frS; exact FR|]; split; [exact ST|]; split; [unfold gunA_hd, GZ_READ; exact GH|].
      split; [replace (usp - 192) with (usp + -192) by lia; exact MU|]; split; [exact WM| exact MI].
    + (* a serious error: the stall lets the push on *)
      zstep. rewrite sx32_wz by lia.
      zstep. zstep. zstep. brf K1; [exfalso; apply mod64_int_eq_l in K1; [lia | lia | lia] |].
      zstep. brf K2; [exfalso; apply mod64_int_eq_l in K2; [lia | lia | lia] |].
      do 4 zstep. first [if_lit | br K3].
      zstep. rewrite sx32_wz by lia. zstep. brf K4; [| exfalso; apply mod64_int_eq_l in K4; [lia | lia | lia]].
      do 4 zstep. first [if_lit | br K7].
      lstep. zstep. rewrite sx32_wz by lia. zstep. brf K8; [exfalso; apply mod64_int_eq_l in K8; [lia | lia | lia] |].
      do 4 zstep.
  all: apply evt_done; do 15 eexists; split; [reflexivity|].
  all: split; [unfold gunA_frS; exact FR|]; split; [exact ST|]; split; [unfold gunA_hd, GZ_READ; exact GH|].
  all: split; [replace (usp - 192) with (usp + -192) by lia; exact MU|]; split; [exact WM| exact MI].
Qed.

(** In the skip loop the frame's slots hold: 8 / 16 / 24 report constants, 32 how's shadow address, 40 &how,
    48 state >> 3, 56 c, 64 err's shadow address, 72 the shadow base, 80 &err. *)
Definition gunA_frL (c : Z) (j0 : list byte) (w8 w16 w24 : word) : list cell :=
  [CB 8 j0; C8 w8; C8 w16; C8 w24; C8 (wz ((A + 72) ≫ 3 + SHB)); C8 (wz (A + 72)); C8 (wz (A ≫ 3)); C8 (wz c);
   C8 (wz ((A + 120) ≫ 3 + SHB)); C8 (wz SHB); C8 (wz (A + 120));
   C8 cs11; C8 cs10; C8 cs9; C8 cs8; C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra].

(** At the skip loop's head (L): the field addresses and their shadow addresses in s0 .. s11. *)
Definition gunA_l (c : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (j0 : list byte)
                    (w8 w16 w24 : word),
    ms' = MS (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 (wz ((A + 8) ≫ 3 + SHB)) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
                  (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 144) ≫ 3 + SHB)) (wz (A + 112)) (wz (A + 8)) (wz (A + 16))
                  (wz (A + 88)) (wz (A + 144)) (wz ((A + 112) ≫ 3 + SHB)) (wz (A ≫ 3 + SHB))
                  (wz ((A + 88) ≫ 3 + SHB)) t3 t4 t5 t6)
             F (wz GUNA_L) fc None m' (seg_rom asegs)
    /\ rw_cells asegs m' (usp + -192) (gunA_frL c j0 w8 w16 w24) /\ stk asegs m' lo (usp + -192)
    /\ P m' /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m'.

(** At the skip loop's exit (X): the state in s1, the loop's frame. *)
Definition gunA_x (c : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word)
                    (m' : mem) (j0 : list byte) (w8 w16 w24 : word),
    ms' = MS (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 x0 (wz A) a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
                  t3 t4 t5 t6)
             F (wz GUNA_X) fc None m' (seg_rom asegs)
    /\ rw_cells asegs m' (usp + -192) (gunA_frL c j0 w8 w16 w24) /\ stk asegs m' lo (usp + -192)
    /\ P m' /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m'.

(** At the push (P): t6 = c, s1 the state, s2 the shadow base, s3 = state >> 3; slots 64 / 80 known. *)
Definition gunA_p (c : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 : word) (m' : mem)
                    (j0 j8 j16 j24 j32 j40 j48 j56 j72 : list byte),
    ms' = MS (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 x0 (wz A) a0 a1 a2 a3 a4 a5 a6 a7 (wz SHB) (wz (A ≫ 3))
                  x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 (wz c))
             F (wz GUNA_P) fc None m' (seg_rom asegs)
    /\ rw_cells asegs m' (usp + -192) (gunA_frS j0 j8 j16 j24 j32 j40 j48 j56 j72) /\ stk asegs m' lo (usp + -192)
    /\ P m' /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m'.

(** The loop's frame read as raw bytes where the push does not look. *)
Lemma gunA_frL_frS : forall (m : mem) c j0 w8 w16 w24,
  rw_cells asegs m (usp + -192) (gunA_frL c j0 w8 w16 w24) ->
  rw_cells asegs m (usp + -192) (gunA_frS j0 (le8 w8) (le8 w16) (le8 w24) (le8 (wz ((A + 72) ≫ 3 + SHB)))
                                   (le8 (wz (A + 72))) (le8 (wz (A ≫ 3))) (le8 (wz c)) (le8 (wz SHB))).
Proof.
  intros m c j0 w8 w16 w24 [[Hwf Hb] Hw]. split; [split; [| exact Hb]| exact Hw].
  cbn [cells_wf cell_wf] in Hwf |- *. destruct Hwf as [Hj _]. repeat split; first [exact Hj | reflexivity].
Qed.

(** SK, no skip pending, c >= 0: to the push. *)
Lemma gunA_wsk_none : forall (Σ : rts RT) (c have nxt pos how ag eof past err : Z)
    (j0 j8 j16 j24 j32 j40 j48 j56 j72 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -192) (gunA_frS j0 j8 j16 j24 j32 j40 j48 j56 j72) -> stk asegs m lo (usp + -192) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past 0 err) -> 0 <= c < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (gunA_p c [] (fun m' => rw_cells asegs m' A (hd have nxt pos GZ_READ how ag eof past 0 err)) m)
    (MS (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 (wz c) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             (wz SHB) (wz (A ≫ 3)) cs4 (wz (A + 72)) (wz ((A + 72) ≫ 3 + SHB)) cs7 cs8 cs9 cs10 cs11 t3 t4 t5 t6)
        F (wz GUNA_SK) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR ST GH Hc MI.
  unfold GUNA_SK, GUNA_P, gunA_frS in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  do 5 zstep. first [if_lit | br K0].
  zstep. zstep. first [if_lit | br K1].
  zstep. zstep. brf K2; [| exfalso; try rewrite !signed_wz in K2 by lia; clear - K2 Hc; Z.div_mod_to_equations; lia].
  apply evt_done. unfold gunA_p. do 34 eexists. split; [reflexivity|].
  split; [unfold gunA_frS; exact FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** SK, no skip pending, c < 0: -1. *)
Lemma gunA_wsk_none_neg : forall (Σ : rts RT) (c have nxt pos how ag eof past err : Z)
    (j0 j8 j16 j24 j32 j40 j48 j56 j72 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -192) (gunA_frS j0 j8 j16 j24 j32 j40 j48 j56 j72) -> stk asegs m lo (usp + -192) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past 0 err) -> - 2 ^ 31 <= c < 0 -> mem_inv asegs m ->
  evt asegs (gunA_ret (-1) [] (fun _ => True) m)
    (MS (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 (wz c) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             (wz SHB) (wz (A ≫ 3)) cs4 (wz (A + 72)) (wz ((A + 72) ≫ 3 + SHB)) cs7 cs8 cs9 cs10 cs11 t3 t4 t5 t6)
        F (wz GUNA_SK) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR ST GH Hc MI.
  unfold GUNA_SK, gunA_frS in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  do 5 zstep. first [if_lit | br K0].
  zstep. zstep. first [if_lit | br K1].
  zstep. zstep. brf K2; [exfalso; try rewrite !signed_wz in K2 by lia; clear - K2 Hc; Z.div_mod_to_equations; lia|].
  zstep. do 16 zstep. release_frame FR ST usp.
  apply evt_done. unfold gunA_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I].
Qed.

(** SK, a skip pending: the loop's registers and spills set; to L. *)
Lemma gunA_wsk_loop : forall (Σ : rts RT) (c have nxt pos how ag eof past skip err : Z)
    (j0 j8 j16 j24 j32 j40 j48 j56 j72 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -192) (gunA_frS j0 j8 j16 j24 j32 j40 j48 j56 j72) -> stk asegs m lo (usp + -192) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) -> 0 < skip < 2 ^ 63 -> mem_inv asegs m ->
  evt asegs (gunA_l c [(usp - 192, usp)] (fun m' => rw_cells asegs m' A (hd have nxt pos GZ_READ how ag eof past skip err)) m)
    (MS (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 (wz c) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             (wz SHB) (wz (A ≫ 3)) cs4 (wz (A + 72)) (wz ((A + 72) ≫ 3 + SHB)) cs7 cs8 cs9 cs10 cs11 t3 t4 t5 t6)
        F (wz GUNA_SK) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hk MI.
  unfold GUNA_SK, GUNA_L, gunA_frS in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(usp - 192, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(usp - 192, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  do 5 zstep. first [if_lit | br K0].
  zstep. zstep. brf K1; [exfalso; lia |].
  lstep. lstep. lstep. do 4 zstep. lstep. do 3 zstep. lstep. do 9 zstep. lstep. do 2 zstep. lstep. zstep. lstep.
  zstep. zstep.
  apply evt_done. unfold gunA_l. do 21 eexists. split; [reflexivity|].
  split; [unfold gunA_frL; exact FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [replace (usp - 192) with (usp + -192) by lia; exact MU|]. split; [exact WM| exact MI].
Qed.

(* ------------------------------------------------------------------------- *)
(* The skip loop (L), gz_fetch's return (RF), the end of the input, the exit  *)
(* ------------------------------------------------------------------------- *)

(** A branch that cannot be taken, by its condition. *)
Local Ltac kc K := exfalso; first [ lia | apply mod64_int_eq_l in K; [lia | lia | lia] ].

(** The loop's register file, at L or at a return into the loop. *)
Local Notation gunA_lr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 (wz ((A + 8) ≫ 3 + SHB)) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
       (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 144) ≫ 3 + SHB)) (wz (A + 112)) (wz (A + 8)) (wz (A + 16))
       (wz (A + 88)) (wz (A + 144)) (wz ((A + 112) ≫ 3 + SHB)) (wz (A ≫ 3 + SHB))
       (wz ((A + 88) ≫ 3 + SHB)) t3 t4 t5 t6).

(** L, fewer bytes to skip than x.have: skip them; nothing left: to the exit. *)
Lemma gunA_wl_part : forall (Σ : rts RT) (c have nxt pos how ag eof past skip err : Z) (j0 : list byte)
    (w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -192) (gunA_frL c j0 w8 w16 w24) -> stk asegs m lo (usp + -192) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  0 < skip < have -> have < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (gunA_x c [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd (have - skip) (nxt + skip) (pos + skip) GZ_READ how ag eof past 0 err)) m)
    (MS (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 (wz ((A + 8) ≫ 3 + SHB)) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 144) ≫ 3 + SHB)) (wz (A + 112)) (wz (A + 8)) (wz (A + 16))
             (wz (A + 88)) (wz (A + 144)) (wz ((A + 112) ≫ 3 + SHB)) (wz (A ≫ 3 + SHB))
             (wz ((A + 88) ≫ 3 + SHB)) t3 t4 t5 t6)
        F (wz GUNA_L) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hl Hh MI.
  unfold GUNA_L, GUNA_X, gunA_frL in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia.
  zstep. br K1.
  zstep. zstep. first [if_lit | br K2].
  zstep. zstep. zstep. brf K3; [| exfalso; try rewrite !signed_wz in K3 by lia; lia].
  zstep. zstep. first [if_lit | br K4].
  zstep. try rewrite sx32_wz by lia. lstep.
  zstep. zstep. first [if_lit | br K5].
  zstep. zstep. zstep. try rewrite gunA_shl32 by lia. zstep. lstep.
  zstep. zstep. first [if_lit | br K6].
  zstep. zstep. lstep.
  zstep. zstep. first [if_lit | br K7].
  zstep. lstep.
  zstep. zstep. br K8.
  rewrite gunA_swrap32 in GH by lia. rewrite (Z.mod_small skip 4294967296) in GH by lia.
  replace (skip + - skip) with 0 in GH by lia.
  apply evt_done. unfold gunA_x. do 32 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** L, exactly x.have bytes to skip: skip them all; nothing left: to the exit. *)
Lemma gunA_wl_done : forall (Σ : rts RT) (c have nxt pos how ag eof past err : Z) (j0 : list byte)
    (w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -192) (gunA_frL c j0 w8 w16 w24) -> stk asegs m lo (usp + -192) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past have err) ->
  0 < have < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (gunA_x c [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd 0 (nxt + have) (pos + have) GZ_READ how ag eof past 0 err)) m)
    (MS (gunA_lr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GUNA_L) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hh MI.
  unfold GUNA_L, GUNA_X, gunA_frL in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia.
  zstep. br K1.
  zstep. zstep. first [if_lit | br K2].
  zstep. zstep. zstep. brf K3; [exfalso; try rewrite !signed_wz in K3 by lia; lia|].
  zstep.
  zstep. zstep. first [if_lit | br K4].
  zstep. try rewrite sx32_wz by lia. lstep.
  zstep. zstep. first [if_lit | br K5].
  zstep. zstep. zstep. try rewrite gunA_shl32 by lia. zstep. lstep.
  zstep. zstep. first [if_lit | br K6].
  zstep. zstep. lstep.
  zstep. zstep. first [if_lit | br K7].
  zstep. lstep.
  zstep. zstep. br K8.
  rewrite gunA_swrap32 in GH by lia. rewrite (Z.mod_small have 4294967296) in GH by lia.
  replace (have - have) with 0 in GH by lia. replace (have + - have) with 0 in GH by lia.
  apply evt_done. unfold gunA_x. do 32 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** L, more bytes to skip than x.have: skip all x.have bytes; some left: L again. *)
Lemma gunA_wl_more : forall (Σ : rts RT) (c have nxt pos how ag eof past skip err : Z) (j0 : list byte)
    (w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -192) (gunA_frL c j0 w8 w16 w24) -> stk asegs m lo (usp + -192) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  0 < have < skip -> have < 2 ^ 31 -> skip < 2 ^ 63 -> mem_inv asegs m ->
  evt asegs (gunA_l c [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd 0 (nxt + have) (pos + have) GZ_READ how ag eof past (skip - have) err)) m)
    (MS (gunA_lr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GUNA_L) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hl Hh Hs MI.
  unfold GUNA_L, gunA_frL in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia.
  zstep. br K1.
  zstep. zstep. first [if_lit | br K2].
  zstep. zstep. zstep. brf K3; [exfalso; try rewrite !signed_wz in K3 by lia; lia|].
  zstep.
  zstep. zstep. first [if_lit | br K4].
  zstep. try rewrite sx32_wz by lia. lstep.
  zstep. zstep. first [if_lit | br K5].
  zstep. zstep. zstep. try rewrite gunA_shl32 by lia. zstep. lstep.
  zstep. zstep. first [if_lit | br K6].
  zstep. zstep. lstep.
  zstep. zstep. first [if_lit | br K7].
  zstep. lstep.
  zstep. zstep. brf K8; [kc K8 |].
  rewrite gunA_swrap32 in GH by lia. rewrite (Z.mod_small have 4294967296) in GH by lia.
  replace (have - have) with 0 in GH by lia. replace (skip + - have) with (skip - have) in GH by lia.
  apply evt_done. unfold gunA_l. do 21 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** L, nothing pending (x.have = 0), eof not set: gz_fetch(state), which returns to RF. *)
Lemma gunA_wl_tofetch : forall (Σ : rts RT) (c nxt pos how ag past skip err : Z) (j0 : list byte)
    (w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ how ag 0 past skip err) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (a1' a2' a3' a4' a5' a6' a7' : word),
      ms' = MS (gunA_lr (wz GUNA_RF) t0 t1 t2 (wz A) a1' a2' a3' a4' a5' a6' a7' t3 t4 t5 t6)
               F (wz GUNA_FETCH) fc None m (seg_rom asegs))
    (MS (gunA_lr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GUNA_L) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN GH MI.
  unfold GUNA_L, GUNA_RF, GUNA_FETCH in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia. zstep. first [if_lit | br K1].
  zstep. zstep. first [if_lit | br K2].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K3].
  zstep. zstep.
  apply evt_done. do 7 eexists. reflexivity.
Qed.

(** L, nothing pending at the end of the input (eof set, avail_in = 0), no gz_error to raise (not a gzip member
    or an error set): skip := 0, past := 1, to the exit. *)
Lemma gunA_wl_eof_go : forall (Σ : rts RT) (c nxt pos how ag eof past skip err ni ti no ao to : Z)
    (p1 p2 : list byte) (j0 : list byte)
    (w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -192) (gunA_frL c j0 w8 w16 w24) -> stk asegs m lo (usp + -192) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ how ag eof past skip err) ->
  rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  eof <> 0 -> - 2 ^ 31 <= eof < 2 ^ 31 -> - 2 ^ 31 <= how < 2 ^ 31 -> - 2 ^ 31 <= err < 2 ^ 31 ->
  (how <> GZIP \/ err <> 0) -> mem_inv asegs m ->
  evt asegs (gunA_x c [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd 0 nxt pos GZ_READ how ag eof 1 0 err)
                          /\ rw_cells asegs m' (A + 136) (zs_head ni 0 ti no ao to p1 p2)) m)
    (MS (gunA_lr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GUNA_L) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH ZS He Her Hhr Herr Hne MI.
  unfold GUNA_L, GUNA_X, gunA_frL in *. unfold gunA_hd in GH. unfold GZ_READ in GH. unfold GZIP in Hne.
  pose proof ZS as ZS0. unfold zs_head in ZS.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia. zstep. first [if_lit | br K1].
  zstep. zstep. first [if_lit | br K2].
  zstep. rewrite sx32_wz by lia. zstep. brf K3; [kc K3 |].
  zstep. zstep. first [if_lit | br K4].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K5].
  zstep. zstep. zstep. first [if_lit | br K6].
  destruct (Z.eq_dec how 2) as [Eh|Nh].
  - (* a gzip member: an error is set *)
    subst how. assert (Ne : err <> 0) by (destruct Hne as [N|N]; [exfalso; exact (N eq_refl)| exact N]).
    zstep. zstep. try rewrite sx32_wz by lia. zstep. zstep. zstep. first [if_lit | br K7].
    zstep. zstep. zstep. first [if_lit | br K8].
    zstep. zstep. rewrite sx32_wz by lia. zstep. brf K9; [| kc K9].
    zstep. zstep. first [if_lit | br K10].
    lstep.
    zstep. zstep. zstep. zstep. zstep. first [if_lit | br K11].
    zstep. lstep.
    apply evt_done. unfold gunA_x. do 32 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact ST|].
    split; [split; [unfold gunA_hd, GZ_READ; exact GH| exact ZS0]|].
    split; [exact MU|]. split; [exact WM| exact MI].
  - zstep. zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K7; [| kc K7].
    zstep. zstep. first [if_lit | br K10].
    lstep.
    zstep. zstep. zstep. zstep. zstep. first [if_lit | br K11].
    zstep. lstep.
    apply evt_done. unfold gunA_x. do 32 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact ST|].
    split; [split; [unfold gunA_hd, GZ_READ; exact GH| exact ZS0]|].
    split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** L, nothing pending at the end of the input inside a gzip member with no error yet: gz_error(state,
    Z_BUF_ERROR, "unexpected end of file"), which returns to PAST. *)
Lemma gunA_wl_eof_err : forall (Σ : rts RT) (c nxt pos ag eof past skip ni ti no ao to : Z)
    (p1 p2 : list byte) (j0 : list byte)
    (w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -192) (gunA_frL c j0 w8 w16 w24) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ GZIP ag eof past skip 0) ->
  rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  eof <> 0 -> - 2 ^ 31 <= eof < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (a3' a4' a5' a6' a7' : word),
      ms' = MS (mkR (wz GUNA_PAST) (wz (usp + -192)) gp tp t0 t1 t2 (wz SHB) (wz A) (wz A) (wz (-5)) (wz GUNA_EMSG)
                    a3' a4' a5' a6' a7'
                    (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 144) ≫ 3 + SHB)) (wz (A + 112)) (wz (A + 8)) (wz (A + 16))
                    (wz (A + 88)) (wz (A + 144)) (wz ((A + 112) ≫ 3 + SHB)) (wz (A ≫ 3 + SHB))
                    (wz ((A + 88) ≫ 3 + SHB)) t3 t4 t5 t6)
               F (wz GUNA_ERR) fc None m (seg_rom asegs))
    (MS (gunA_lr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GUNA_L) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR GH ZS He Her MI.
  unfold GUNA_L, GUNA_PAST, GUNA_ERR, GUNA_EMSG, gunA_frL in *. unfold gunA_hd in GH. unfold GZ_READ, GZIP in GH.
  unfold zs_head in ZS.
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia. zstep. first [if_lit | br K1].
  zstep. zstep. first [if_lit | br K2].
  zstep. rewrite sx32_wz by lia. zstep. brf K3; [kc K3 |].
  zstep. zstep. first [if_lit | br K4].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K5].
  zstep. zstep. zstep. first [if_lit | br K6].
  zstep. zstep. try rewrite sx32_wz by lia. zstep. zstep. zstep. first [if_lit | br K7].
  zstep. zstep. zstep. first [if_lit | br K8].
  zstep. zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K9].
  do 5 zstep.
  apply evt_done. do 5 eexists. reflexivity.
Qed.

(** PAST (gz_error returned): skip := 0, past := 1, to the exit. *)
Lemma gunA_wpast : forall (Σ : rts RT) (c have nxt pos how ag eof past skip err : Z) (j0 : list byte)
    (w8 w16 w24 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -192) (gunA_frL c j0 w8 w16 w24) -> stk asegs m lo (usp + -192) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) -> mem_inv asegs m ->
  evt asegs (gunA_x c [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd have nxt pos GZ_READ how ag eof 1 0 err)) m)
    (MS (mkR (wz GUNA_PAST) (wz (usp + -192)) gp tp t0 t1 t2 (wz SHB) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 144) ≫ 3 + SHB)) (wz (A + 112)) (wz (A + 8)) (wz (A + 16))
             (wz (A + 88)) (wz (A + 144)) (wz ((A + 112) ≫ 3 + SHB)) (wz (A ≫ 3 + SHB))
             (wz ((A + 88) ≫ 3 + SHB)) t3 t4 t5 t6)
        F (wz GUNA_PAST) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH MI.
  unfold GUNA_PAST, GUNA_X, gunA_frL in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  zstep. zstep. first [if_lit | br K10].
  lstep.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K11].
  zstep. lstep.
  apply evt_done. unfold gunA_x. do 32 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** RF, gz_fetch failed with nothing pending: -1. *)
Lemma gunA_wfetch_fail : forall (Σ : rts RT) (c nxt pos how ag eof past skip err : Z) (j0 : list byte)
    (w8 w16 w24 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -192) (gunA_frL c j0 w8 w16 w24) -> stk asegs m lo (usp + -192) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ how ag eof past skip err) -> mem_inv asegs m ->
  evt asegs (gunA_ret (-1) [] (fun _ => True) m)
    (MS (gunA_lr (wz GUNA_RF) t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GUNA_RF) fc None m
        (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR ST GH MI.
  unfold GUNA_RF, gunA_frL in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. first [if_lit | br K0].
  zstep. zstep. first [if_lit | br K1].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K2].
  do 16 zstep. release_frame FR ST usp.
  apply evt_done. unfold gunA_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I].
Qed.

(** RF, gz_fetch did not fail with nothing pending, skip left: L again. *)
Lemma gunA_wfetch_more : forall (Σ : rts RT) (c r have nxt pos how ag eof past skip err : Z) (j0 : list byte)
    (w8 w16 w24 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (P : mem -> Prop) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -192) (gunA_frL c j0 w8 w16 w24) -> stk asegs m lo (usp + -192) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) -> P m ->
  ~ (r = -1 /\ have = 0) -> - 2 ^ 31 <= r < 2 ^ 31 -> - 2 ^ 31 <= have < 2 ^ 31 -> 0 < skip < 2 ^ 63 ->
  mem_inv asegs m ->
  evt asegs (gunA_l c [] P m)
    (MS (gunA_lr (wz GUNA_RF) t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GUNA_RF) fc None m
        (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR ST GH HP Hnf Hr Hh Hs MI.
  unfold GUNA_RF, GUNA_L, gunA_frL in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. destruct (Z.eq_dec r (-1)) as [Er|Nr].
  - subst r. assert (Nh : have <> 0) by (intros E; exact (Hnf (conj eq_refl E))).
    first [if_lit | br K0].
    zstep. zstep. first [if_lit | br K1].
    zstep. rewrite sx32_wz by lia. zstep. brf K2; [kc K2 |].
    zstep. zstep. first [if_lit | br K3].
    zstep. zstep. zstep. brf K4; [kc K4 |].
    apply evt_done. unfold gunA_l. do 21 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact ST|]. split; [exact HP|]. split; [exact MU|]. split; [exact WM| exact MI].
  - brf K0; [| kc K0].
    zstep. zstep. first [if_lit | br K3].
    zstep. zstep. zstep. brf K4; [kc K4 |].
    apply evt_done. unfold gunA_l. do 21 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact ST|]. split; [exact HP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** RF, gz_fetch did not fail with nothing pending, no skip left: to the exit. *)
Lemma gunA_wfetch_done : forall (Σ : rts RT) (c r have nxt pos how ag eof past err : Z) (j0 : list byte)
    (w8 w16 w24 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (P : mem -> Prop) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -192) (gunA_frL c j0 w8 w16 w24) -> stk asegs m lo (usp + -192) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past 0 err) -> P m ->
  ~ (r = -1 /\ have = 0) -> - 2 ^ 31 <= r < 2 ^ 31 -> - 2 ^ 31 <= have < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (gunA_x c [] P m)
    (MS (gunA_lr (wz GUNA_RF) t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GUNA_RF) fc None m
        (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR ST GH HP Hnf Hr Hh MI.
  unfold GUNA_RF, GUNA_X, gunA_frL in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. destruct (Z.eq_dec r (-1)) as [Er|Nr].
  - subst r. assert (Nh : have <> 0) by (intros E; exact (Hnf (conj eq_refl E))).
    first [if_lit | br K0].
    zstep. zstep. first [if_lit | br K1].
    zstep. rewrite sx32_wz by lia. zstep. brf K2; [kc K2 |].
    zstep. zstep. first [if_lit | br K3].
    zstep. zstep. zstep. first [if_lit | br K4].
    apply evt_done. unfold gunA_x. do 32 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact ST|]. split; [exact HP|]. split; [exact MU|]. split; [exact WM| exact MI].
  - brf K0; [| kc K0].
    zstep. zstep. first [if_lit | br K3].
    zstep. zstep. zstep. first [if_lit | br K4].
    apply evt_done. unfold gunA_x. do 32 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact ST|]. split; [exact HP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** X, c < 0: -1. *)
Lemma gunA_wx_neg : forall (c : Z) (j0 : list byte)
    (w8 w16 w24 xra t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (m : mem),
  rw_cells asegs m (usp + -192) (gunA_frL c j0 w8 w16 w24) -> stk asegs m lo (usp + -192) ->
  - 2 ^ 31 <= c < 0 -> mem_inv asegs m ->
  evt asegs (gunA_ret (-1) [] (fun _ => True) m)
    (MS (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 x0 (wz A) a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
             t3 t4 t5 t6) F (wz GUNA_X) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FR ST Hc MI.
  unfold GUNA_X, gunA_frL in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. zstep. zstep.
  brf K0; [| exfalso; try rewrite !signed_wz in K0 by lia; clear - K0 Hc; Z.div_mod_to_equations; lia].
  do 16 zstep. release_frame FR ST usp.
  apply evt_done. unfold gunA_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I].
Qed.

(** X, c >= 0: to the push. *)
Lemma gunA_wx : forall (c : Z) (P : mem -> Prop) (j0 : list byte)
    (w8 w16 w24 xra t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (m : mem),
  rw_cells asegs m (usp + -192) (gunA_frL c j0 w8 w16 w24) -> stk asegs m lo (usp + -192) -> P m ->
  0 <= c < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (gunA_p c [] P m)
    (MS (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 x0 (wz A) a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
             t3 t4 t5 t6) F (wz GUNA_X) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FR ST HP Hc MI.
  pose proof (gunA_frL_frS m c j0 w8 w16 w24 FR) as FRS.
  unfold GUNA_X, GUNA_P, gunA_frL in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. zstep. zstep.
  brf K0; [exfalso; try rewrite !signed_wz in K0 by lia; clear - K0 Hc; Z.div_mod_to_equations; lia|].
  apply evt_done. unfold gunA_p. do 34 eexists. split; [reflexivity|].
  split; [exact FRS|]. split; [exact ST|]. split; [exact HP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(* ------------------------------------------------------------------------- *)
(* The push (P)                                                              *)
(* ------------------------------------------------------------------------- *)

(** The push's register file: t6 = c, s1 the state, s2 the shadow base, s3 = state >> 3. *)
Local Notation gunA_pr xra t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 c :=
  (mkR xra (wz (usp + -192)) gp tp t0 t1 t2 x0 (wz A) a0 a1 a2 a3 a4 a5 a6 a7 (wz SHB) (wz (A ≫ 3))
       x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 (wz c)).

(** P, x.have = 0: the byte at the end of out (x.have = 1, x.next = out + 2 size - 1), x.pos - 1, past = 0;
    returns c. *)
Lemma gunA_wp_empty : forall (Σ : rts RT) (c nxt pos how ag eof past skip err : Z) (ob : list byte)
    (j0 j8 j16 j24 j32 j40 j48 j56 j72 : list byte)
    (xra t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) -> In (outp, 2 * size) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -192) (gunA_frS j0 j8 j16 j24 j32 j40 j48 j56 j72) -> stk asegs m lo (usp + -192) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ how ag eof past skip err) ->
  u8arr asegs m outp ob -> Z.of_nat (length ob) = 2 * size ->
  0 < size < 2 ^ 30 -> 0 < outp -> outp + 2 * size <= lo -> (A + 248 <= outp \/ outp + 2 * size <= A) ->
  - 2 ^ 62 <= pos <= 2 ^ 62 -> 0 <= c < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (gunA_ret c [(A, A + 136); (outp, outp + 2 * size)]
               (fun m' => rw_cells asegs m' A (hd 1 (outp + 2 * size - 1) (pos - 1) GZ_READ how ag eof 0 skip err)
                          /\ u8arr asegs m' outp (upd ob (Z.to_nat (2 * size - 1)) (Z_to_bv 8 c))) m)
    (MS (gunA_pr xra t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 c) F (wz GUNA_P) fc None m
        (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN INP FR ST GH U Lob Hs Ho Hol Hoa Hp Hc MI.
  unfold GUNA_P, gunA_frS in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136); (outp, outp + 2 * size)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136); (outp, outp + 2 * size)] m m' -> wmono asegs m m' -> ART RT Σ m')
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
  zstep. zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia.
  zstep. zstep. first [if_lit | br K1].
  zstep. zstep. first [if_lit | br K2].
  zstep. zstep. lstep.
  do 4 zstep. first [if_lit | br K3].
  do 6 zstep. first [if_lit | br K4].
  do 5 zstep. first [if_lit | br K5].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. try rewrite gunA_shl33 by lia.
  zstep. zstep. replace (outp + 2 * size + -1) with bo in * by (unfold bo; lia). lstep.
  zstep. zstep.
  (* the byte's shadow byte, read from the runtime at the current memory *)
  pose proof (AM _ MU WM) as HAc.
  unfold keep in KP.
  destruct (proj2 (af_acc_live RT AF Σ _ outp (2 * size) HAc KP) (2 * size - 1) ltac:(lia)) as (b & HB & SB).
  replace (outp + (2 * size - 1)) with bo in HB, SB by (unfold bo; lia).
  unfold shad in HB.
  replace (bo / 8) with (Z.shiftr bo 3) in HB by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (bytes_at_ov_read asegs _ _ _ 0 1 HB ltac:(cbn; lia)) as RD.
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
  all: do 5 zstep.
  all: first [if_lit | br K8].
  all: zstep; zstep; lstep.
  all: do 5 zstep.
  all: first [if_lit | br K9].
  all: lstep; zstep; zstep.
  all: do 15 zstep.
  all: release_frame FR ST usp.
  all: rewrite gunA_byte in U by lia.
  all: apply evt_done; unfold gunA_ret; do 15 eexists; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [exact MI|]; split; [exact ST|].
  all: split; [unfold gunA_hd, GZ_READ; exact GH| exact U].
Qed.

(** P, no room (x.have = 2 size), err Z_OK or Z_BUF_ERROR: gz_error(state, Z_DATA_ERROR, "out of room to push
    characters"), which returns to RE. *)
Lemma gunA_wp_full : forall (Σ : rts RT) (c nxt pos how ag eof past skip err : Z)
    (j0 j8 j16 j24 j32 j40 j48 j56 j72 : list byte)
    (xra t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -192) (gunA_frS j0 j8 j16 j24 j32 j40 j48 j56 j72) ->
  rw_cells asegs m A (hd (2 * size) nxt pos GZ_READ how ag eof past skip err) -> 0 < size < 2 ^ 30 ->
  (err = 0 \/ err = -5) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (a3' a4' a5' a6' a7' : word),
      ms' = MS (gunA_pr (wz GUNA_RE) t0 t1 t2 x0 (wz A) (wz (-3)) (wz GUNA_MSG) a3' a4' a5' a6' a7'
                        x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 c)
               F (wz GUNA_ERR) fc None m (seg_rom asegs))
    (MS (gunA_pr xra t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 c) F (wz GUNA_P) fc None m
        (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR GH Hs Herr MI.
  unfold GUNA_P, GUNA_RE, GUNA_ERR, GUNA_MSG, gunA_frS in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  zstep. zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia.
  zstep. zstep. br K1.
  do 5 zstep. first [if_lit | br K2].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K3;
    [exfalso; apply K3; rewrite Z.shiftl_mul_pow2 by lia; f_equal; f_equal; first [lia | rewrite gunA_swrap32 by lia; lia]|].
  zstep. zstep. zstep. first [if_lit | br K4].
  destruct Herr as [-> | ->].
  - zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K5].
    do 5 zstep.
    apply evt_done. do 5 eexists. reflexivity.
  - zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K5].
    zstep. zstep. first [if_lit | br K6].
    do 5 zstep.
    apply evt_done. do 5 eexists. reflexivity.
Qed.

(** P, no room, a serious error pending: -1 (the error kept). *)
Lemma gunA_wp_keep : forall (Σ : rts RT) (c nxt pos how ag eof past skip err : Z)
    (j0 j8 j16 j24 j32 j40 j48 j56 j72 : list byte)
    (xra t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -192) (gunA_frS j0 j8 j16 j24 j32 j40 j48 j56 j72) -> stk asegs m lo (usp + -192) ->
  rw_cells asegs m A (hd (2 * size) nxt pos GZ_READ how ag eof past skip err) -> 0 < size < 2 ^ 30 ->
  err <> 0 -> err <> -5 -> - 2 ^ 31 <= err < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (gunA_ret (-1) [] (fun _ => True) m)
    (MS (gunA_pr xra t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 c) F (wz GUNA_P) fc None m
        (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR ST GH Hs He1 He2 Her MI.
  unfold GUNA_P, gunA_frS in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia.
  zstep. zstep. br K1.
  do 5 zstep. first [if_lit | br K2].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K3;
    [exfalso; apply K3; rewrite Z.shiftl_mul_pow2 by lia; f_equal; f_equal; first [lia | rewrite gunA_swrap32 by lia; lia]|].
  zstep. zstep. zstep. first [if_lit | br K4].
  zstep. rewrite sx32_wz by lia. zstep. brf K5; [kc K5 |].
  zstep. zstep. brf K6; [| kc K6].
  do 16 zstep. release_frame FR ST usp.
  apply evt_done. unfold gunA_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I].
Qed.

(** RE (gz_error returned): -1. *)
Lemma gunA_wre : forall (j0 j8 j16 j24 j32 j40 j48 j56 j72 : list byte)
    (t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (m : mem),
  rw_cells asegs m (usp + -192) (gunA_frS j0 j8 j16 j24 j32 j40 j48 j56 j72) -> stk asegs m lo (usp + -192) ->
  mem_inv asegs m ->
  evt asegs (gunA_ret (-1) [] (fun _ => True) m)
    (MS (mkR (wz GUNA_RE) (wz (usp + -192)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10
             x11 t3 t4 t5 t6) F (wz GUNA_RE) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FR ST MI.
  unfold GUNA_RE, gunA_frS in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  do 17 zstep. release_frame FR ST usp.
  apply evt_done. unfold gunA_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I].
Qed.

(** P, 0 < x.have < 2 size, x.next past out's start: the byte before x.next (x.have + 1, x.next - 1), x.pos - 1,
    past = 0; returns c.  (x.next at out's start with bytes pending would need the slide at 0xa3f64; under gz_er that
    means x.have = 2 size, the no-room arm.) *)
Lemma gunA_wp_insert : forall (Σ : rts RT) (c have nxt pos how ag eof past skip err : Z) (ob : list byte)
    (j0 j8 j16 j24 j32 j40 j48 j56 j72 : list byte)
    (xra t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) -> In (outp, 2 * size) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -192) (gunA_frS j0 j8 j16 j24 j32 j40 j48 j56 j72) -> stk asegs m lo (usp + -192) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  u8arr asegs m outp ob -> Z.of_nat (length ob) = 2 * size ->
  0 < size < 2 ^ 30 -> 0 < have < 2 * size -> outp < nxt <= outp + 2 * size -> 0 < outp -> outp + 2 * size <= lo ->
  (A + 248 <= outp \/ outp + 2 * size <= A) -> - 2 ^ 62 <= pos <= 2 ^ 62 -> 0 <= c < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (gunA_ret c [(A, A + 136); (outp, outp + 2 * size)]
               (fun m' => rw_cells asegs m' A (hd (have + 1) (nxt - 1) (pos - 1) GZ_READ how ag eof 0 skip err)
                          /\ u8arr asegs m' outp (upd ob (Z.to_nat (nxt - 1 - outp)) (Z_to_bv 8 c))) m)
    (MS (gunA_pr xra t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 c) F (wz GUNA_P) fc None m
        (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN INP FR ST GH U Lob Hs Hh Hn Ho Hol Hoa Hp Hc MI.
  unfold GUNA_P, gunA_frS in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136); (outp, outp + 2 * size)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136); (outp, outp + 2 * size)] m m' -> wmono asegs m m' -> ART RT Σ m')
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
  zstep. zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia.
  zstep. zstep. br K1.
  do 5 zstep. first [if_lit | br K2].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K3;
    [| exfalso; rewrite Z.shiftl_mul_pow2 in K3 by lia; rewrite !gunA_swrap32 in K3 by lia;
       rewrite !Z.mod_small in K3 by lia; lia].
  do 5 zstep. first [if_lit | br K4].
  do 5 zstep. first [if_lit | br K5].
  zstep. zstep. zstep. br K6.
  zstep. zstep. first [if_lit | br K7].
  zstep. rewrite sx32_wz by lia. zstep. lstep.
  zstep. zstep. first [if_lit | br K8].
  zstep. zstep. replace (nxt + -1) with bo in * by (unfold bo; lia). lstep.
  zstep. zstep.
  pose proof (AM _ MU WM) as HAc.
  unfold keep in KP.
  destruct (proj2 (af_acc_live RT AF Σ _ outp (2 * size) HAc KP) (nxt - 1 - outp) ltac:(lia)) as (b & HB & SB).
  replace (outp + (nxt - 1 - outp)) with bo in HB, SB by (unfold bo; lia).
  unfold shad in HB.
  replace (bo / 8) with (Z.shiftr bo 3) in HB by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (bytes_at_ov_read asegs _ _ _ 0 1 HB ltac:(cbn; lia)) as RD.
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
  all: zstep; zstep; lstep.
  all: do 5 zstep.
  all: first [if_lit | br K11].
  all: lstep; zstep; zstep.
  all: do 15 zstep.
  all: release_frame FR ST usp.
  all: rewrite gunA_byte in U by lia.
  all: apply evt_done; unfold gunA_ret; do 15 eexists; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [exact MI|]; split; [exact ST|].
  all: split; [unfold gunA_hd, GZ_READ; exact GH| exact U].
Qed.

End Walks.
