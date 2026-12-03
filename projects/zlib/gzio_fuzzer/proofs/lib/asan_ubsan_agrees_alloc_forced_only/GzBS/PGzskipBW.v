(* SPDX-License-Identifier: MIT *)
(** * GzBS.PGzskipBW — gz_skip's walks on gzio's both image (zlib 1.4)

    gz_skip (0x8c2bc): a 144-byte frame (the low 8 bytes unused; three spill words for the slow shadow paths at
    8 / 16 / 24; the shadow base at 32; then s11 down to s0, and ra).  The loop's registers: s0 = state;
    s1, s2, s3, s4, s5 = &skip, &x.next, &x.pos, &eof, &avail_in; the shadow addresses of x.have, skip, eof, x.pos,
    avail_in and x.next in s6 .. s11.  The walks:
    - [gsk_entry]: the frame, UBSan's alignment check on the handle, the addresses; to the loop head [GSK_L];
    - [gsk_have_done] / [gsk_have_more]: bytes in [out]: x.have, x.next, x.pos, skip stepped by
      [n = min(skip, have)] (UBSan: x.next + n neither wraps nor is NULL, x.pos + n and skip - n do not
      overflow); skip now 0: return 0; else back to the head;
    - [gsk_tofetch]: [out] empty, [eof] not set: gz_fetch(state), its return at [GSK_FR];
    - [gsk_fr_m1] / [gsk_fr_0]: gz_fetch returned -1 with [out] empty (return -1) or 0 (the skip test [GSK_T]);
    - [gsk_test_loop] / [gsk_test_ret]: skip pending (to the head) or 0 (return 0);
    - [gsk_end_ret]: [out] empty, the file at its end, no input, no gzip member with err = Z_OK: skip = 0,
      past = 1, return 0;
    - [gsk_end_err]: ... inside a gzip member with err = Z_OK: gz_error(state, Z_BUF_ERROR, "unexpected end of
      file"), its return at [GSK_ER]; [gsk_after_err]: skip = 0, past = 1, return 0.
    The end path reloads the shadow base from the frame into s2 ([SKE]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB GzReadKitB WalkB KitB UTrapB.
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

(* UBSan's checks on the have step, as projects/zlib/gzio_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/GzU/URSkip.v closes them: a NULL / wrap check of a pointer sum ([snez] /
   [seqz], [xor]ed; [bltu]) and a signed-overflow check ([slt] / [slti] / [sgtz] compared) *)
Local Ltac utrap_cmp K :=
  exfalso; revert K;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  simpl; intros K; first [discriminate K | lia].
Lemma gsk_land64 : forall v, Z.land v 18446744073709551615 = v mod 18446744073709551616.
Proof. intros v. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma gsk_land32 : forall v, Z.land v 4294967295 = v mod 4294967296.
Proof. intros v. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. reflexivity. Qed.
Local Ltac upre K := rewrite ?gsk_land64, ?gsk_land32 in K; rewrite ?zb_lxor_ones in K by lia.
Local Ltac utrap_slt K := exfalso; upre K; slt_norm K; lia.
Local Ltac utrap_lin K := exfalso; upre K; lia.
Local Ltac kc K := exfalso; first [ lia | (apply mod64_int_eq_l in K; [lia | lia | lia]) | (Z.div_mod_to_equations; lia) ].
Local Ltac kc2 K H1 H2 := exfalso; clear - K H1 H2; first [ lia | (apply mod64_int_eq_l in K; [lia | lia | lia]) | (rewrite ?Z.sub_diag in K; first [lia | (Z.div_mod_to_equations; lia)]) | (Z.div_mod_to_equations; lia) ].
Local Ltac ubrx := let K := fresh "K" in brf K; try first [utrap_close K | utrap_cmp K | utrap_slt K | utrap_lin K];
  try clear K.

Lemma gsk_zx32 : forall v, 0 <= v < 2 ^ 32 -> zx32 (wz v) = wz v.
Proof. intros v Hv. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma gsk_swrap32 : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite Z.mod_small by lia. lia.
Qed.

Definition GSK : Z := 0x8c27c.
Definition GSK_L : Z := 0x8c334.       (* the loop head: if (state->x.have) *)
Definition GSK_FR : Z := 0x8c418.      (* return from gz_fetch *)
Definition GSK_T : Z := 0x8c430.       (* the skip test after gz_fetch *)
Definition GSK_ER : Z := 0x8c4d8.      (* return from gz_error(Z_BUF_ERROR) *)
Definition GSK_FETCH : Z := 0x8c9e0.
Definition GSK_ERR : Z := 0x88d4c.
Definition GSK_EMSG : Z := 0x22d00.    (* "unexpected end of file" *)

(** gz_skip's frame from its sp: 8 unused bytes, the three slow-path spills, the shadow base, then s11 down to s0,
    and ra. *)
Definition gsk_frame (j : list byte) (b8 b16 b24 f32 : word) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra : word)
    : list cell :=
  [CB 8 j; C8 b8; C8 b16; C8 b24; C8 f32;
   C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Section Walks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A : Z) (mode fd path size want inp outp direct start level strategy reset seek msg : Z).
Variables (pad0 pad1 : list byte) (ni ti no to : Z) (zp1 zp2 : list byte).

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.

(** The head at any have / next / pos / how / eof / past / skip / err. *)
Local Notation hd have nxt pos how eof past skip err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek err
           msg pad0 pad1).
Local Notation zpub ain ao := (zs_head ni ain ti no ao to zp1 zp2).

Local Notation gsk_fr j b8 b16 b24 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra :=
  (gsk_frame j b8 b16 b24 (wz SHB) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra).

(** The registers in the loop. *)
Local Notation SKR ra' usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  (mkR ra' (wz (usp + -144)) gp tp t0 t1 t2 (wz A) (wz (A + 112)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz (A + 8)) (wz (A + 16)) (wz (A + 88)) (wz (A + 144)) (wz (A ≫ 3 + SHB)) (wz ((A + 112) ≫ 3 + SHB))
       (wz ((A + 88) ≫ 3 + SHB)) (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 144) ≫ 3 + SHB)) (wz ((A + 8) ≫ 3 + SHB))
       t3 t4 t5 t6).

(** ... on the end path, where s2 holds the shadow base (reloaded from the frame). *)
Local Notation SKE ra' usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  (mkR ra' (wz (usp + -144)) gp tp t0 t1 t2 (wz A) (wz (A + 112)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz SHB) (wz (A + 16)) (wz (A + 88)) (wz (A + 144)) (wz (A ≫ 3 + SHB)) (wz ((A + 112) ≫ 3 + SHB))
       (wz ((A + 88) ≫ 3 + SHB)) (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 144) ≫ 3 + SHB)) (wz ((A + 8) ≫ 3 + SHB))
       t3 t4 t5 t6).

(** The entry: the frame pushed, the handle's alignment (UBSan), the addresses; to the loop head. *)
Lemma gsk_entry : forall (Σ : rts RT) (usp lo : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> lo <= usp - 144 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
                               (b8 b16 b24 : word) (j : list byte),
      ms' = MS (SKR ra usp gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6') F (wz GSK_L) fc None m'
               (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -144) (gsk_fr j b8 b16 b24 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)
      /\ stk bsegs m' lo (usp + -144)
      /\ munch [(usp - 144, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc GSK m).
Proof.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GSK, GSK_L, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 144, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 144, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 144%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 144 _ []
           [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep.
  (* mv s0; the handle's alignment (UBSan) *)
  zstep. zstep. zstep. ubr Kh.
  (* the field addresses, the shadow base, the shadow addresses; three spills and the shadow base at 32 *)
  do 8 zstep. lstep. do 10 zstep. lstep. zstep. lstep. do 5 zstep. lstep. zstep.
  apply evt_done. do 20 eexists. split; [reflexivity|].
  split; [unfold gsk_frame; exact FR|]. split; [exact ST|].
  split; [first [exact MU | replace (usp - 144) with (usp + -144) by lia; exact MU]|]. split; [exact WM| exact MI].
Qed.

(** Bytes in [out], [skip <= have]: [n = skip]; skip is now 0: return 0. *)
Lemma gsk_have_done : forall (Σ : rts RT) (usp lo have nxt pos how eof past skip err : Z) (j : list byte)
    (b8 b16 b24 : word)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
     : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -144) (gsk_fr j b8 b16 b24 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -144) -> lo <= usp - 144 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (hd have nxt pos how eof past skip err) -> 0 < have < 2 ^ 31 -> 0 < skip <= have ->
  0 < nxt -> nxt + have < 2 ^ 63 -> - 2 ^ 62 <= pos -> pos + skip <= 2 ^ 62 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz 0) a1' a2' a3' a4' a5' a6' a7' cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 cs11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m' (seg_rom bsegs)
      /\ stk bsegs m' lo usp
      /\ rw_cells bsegs m' A (hd (have - skip) (nxt + skip) (pos + skip) how eof past 0 err)
      /\ munch [(A, A + 136)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (SKR ra' usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_L) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH Hhv Hsk Hn0 Hn Hp0 Hp MI.
  unfold GSK_L, gsk_frame in *. unfold gz_head in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  (* the check on x.have passes; x.have (zero-extended) is not 0 *)
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gsk_zx32 by lia.
  zstep. brf K1; [kc K1|].
  (* the check on skip passes; skip; n = skip < have ? skip : have *)
  zstep. zstep. first [if_lit | br K2].
  zstep. zstep.
  destruct (Z.eq_dec skip have) as [E|E].
  - subst skip.
    zstep. brf K3; [exfalso; slt_norm K3; lia|]. zstep.
    zstep. zstep. first [if_lit | br K4].
    zstep. ls.
    zstep. zstep. first [if_lit | br K5].
    do 5 zstep. ubrx. do 4 zstep. ubrx.
    zstep. zstep. first [if_lit | br K6]. ls.
    zstep. zstep. first [if_lit | br K7].
    do 5 zstep. ubrx.
    zstep. zstep. first [if_lit | br K8].
    do 3 zstep. ls. zstep. ubrx.
    zstep. zstep. first [if_lit | br K9]. ls.
    (* skip is 0: j; li a0,0; the epilogue *)
    zstep. brf K10; [kc2 K10 Hhv Hsk|].
    zstep. zstep. do 15 zstep. release_frame FR ST usp.
    rewrite ?(Z.mod_small have 4294967296) in GH by lia. rewrite ?(Z.add_comm have nxt) in GH.
    rewrite ?(Z.add_comm have pos) in GH. rewrite ?Z.sub_diag in GH. rewrite ?Z.add_opp_diag_r in GH. rewrite ?gsk_swrap32 in GH by lia.
    apply evt_done. do 15 eexists. split; [reflexivity|].
    split; [exact ST|]. split; [unfold gz_head; rewrite ?Z.sub_diag; exact GH|].
    split; [exact MU|]. split; [exact WM| exact MI].
  - zstep. brf K3; [| exfalso; slt_norm K3; lia].
    zstep. zstep. first [if_lit | br K4].
    zstep. ls.
    zstep. zstep. first [if_lit | br K5].
    do 5 zstep. ubrx. do 4 zstep. ubrx.
    zstep. zstep. first [if_lit | br K6]. ls.
    zstep. zstep. first [if_lit | br K7].
    do 5 zstep. ubrx.
    zstep. zstep. first [if_lit | br K8].
    do 3 zstep. ls. zstep. ubrx.
    zstep. zstep. first [if_lit | br K9]. ls.
    zstep. brf K10; [kc2 K10 Hhv Hsk|].
    zstep. zstep. do 15 zstep. release_frame FR ST usp.
    rewrite ?(Z.mod_small skip 4294967296) in GH by lia. rewrite ?(Z.add_comm skip nxt) in GH.
    rewrite ?(Z.add_comm skip pos) in GH. rewrite ?Z.sub_diag in GH. rewrite ?Z.add_opp_diag_r in GH. rewrite ?gsk_swrap32 in GH by lia.
    apply evt_done. do 15 eexists. split; [reflexivity|].
    split; [exact ST|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** Bytes in [out], [have < skip]: [n = have]; skip still pending: back to the head. *)
Lemma gsk_have_more : forall (Σ : rts RT) (usp lo have nxt pos how eof past skip err : Z) (j : list byte)
    (b8 b16 b24 : word)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
     : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -144) (gsk_fr j b8 b16 b24 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -144) -> lo <= usp - 144 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (hd have nxt pos how eof past skip err) -> 0 < have < 2 ^ 31 -> have < skip < 2 ^ 63 ->
  0 < nxt -> nxt + have < 2 ^ 63 -> - 2 ^ 62 <= pos -> pos + skip <= 2 ^ 62 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a0' a1' a2' a3' a4' : word),
      ms' = MS (SKR ra' usp gp tp t0 t1 t2 a0' a1' a2' a3' a4' a5 a6 a7 t3 t4 t5 t6) F (wz GSK_L) fc None m'
               (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -144) (gsk_fr j b8 b16 b24 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra)
      /\ stk bsegs m' lo (usp + -144)
      /\ rw_cells bsegs m' A (hd 0 (nxt + have) (pos + have) how eof past (skip - have) err)
      /\ munch [(A, A + 136)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (SKR ra' usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_L) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH Hhv Hsk Hn0 Hn Hp0 Hp MI.
  unfold GSK_L, gsk_frame in *. unfold gz_head in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gsk_zx32 by lia.
  zstep. brf K1; [kc K1|].
  zstep. zstep. first [if_lit | br K2].
  zstep. zstep.
  (* blt skip,have: not taken; n = have *)
  zstep. brf K3; [exfalso; slt_norm K3; lia|]. zstep.
  zstep. zstep. first [if_lit | br K4].
  zstep. ls.
  zstep. zstep. first [if_lit | br K5].
  do 5 zstep. ubrx. do 4 zstep. ubrx.
  zstep. zstep. first [if_lit | br K6]. ls.
  zstep. zstep. first [if_lit | br K7].
  do 5 zstep. ubrx.
  zstep. zstep. first [if_lit | br K8].
  do 3 zstep. ls. zstep. ubrx.
  zstep. zstep. first [if_lit | br K9]. ls.
  (* skip still pending: bnez, back to the head *)
  zstep. brf K10; [|kc2 K10 Hhv Hsk].
  rewrite ?(Z.mod_small have 4294967296) in GH by lia. rewrite ?(Z.add_comm have nxt) in GH.
  rewrite ?(Z.add_comm have pos) in GH. rewrite ?Z.sub_diag in GH. rewrite ?Z.add_opp_diag_r in GH. rewrite ?gsk_swrap32 in GH by lia.
  apply evt_done. do 6 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact ST|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** [out] empty and [eof] not set: gz_fetch(state). *)
Lemma gsk_tofetch : forall (usp nxt pos how past skip err : Z)
    (ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem) (Σ : rts RT) (lo : Z),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  lo <= usp - 144 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (hd 0 nxt pos how 0 past skip err) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' : word,
      ms' = MS (SKR (wz GSK_FR) usp gp tp t0 t1 t2 (wz A) a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_FETCH) fc None m
               (seg_rom bsegs))
    (MS (SKR ra' usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_L) fc None m (seg_rom bsegs)).
Proof.
  intros until lo. intros HA LOW IN LO SPH LOS HAlo GH MI.
  unfold GSK_L, GSK_FR, GSK_FETCH in *. unfold gz_head in GH.
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gsk_zx32 by lia.
  zstep. first [if_lit | br K1].
  zstep. zstep. first [if_lit | br K2].
  zstep. try rewrite sx32_wz by lia.
  zstep. first [if_lit | br K3].
  zstep. zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** gz_fetch returned -1 and [out] is empty: return -1. *)
Lemma gsk_fr_m1 : forall (Σ : rts RT) (usp lo nxt pos how eof past skip err : Z) (j : list byte) (b8 b16 b24 : word)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -144) (gsk_fr j b8 b16 b24 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -144) -> lo <= usp - 144 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (hd 0 nxt pos how eof past skip err) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word,
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz (-1)) a1' a2' a3' a4' a5' a6' a7' cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 cs11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m (seg_rom bsegs)
      /\ stk bsegs m lo usp)
    (MS (SKR (wz GSK_FR) usp gp tp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_FR) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH MI.
  unfold GSK_FR, gsk_frame in *. unfold gz_head in GH.
  (* li a1,-1; bne: not taken; the check on x.have passes; x.have = 0: li a0,-1; j; the epilogue *)
  zstep. zstep. first [if_lit | br K0].
  zstep. zstep. first [if_lit | br K1].
  zstep. try rewrite sx32_wz by lia.
  zstep. first [if_lit | br K2].
  zstep. zstep. do 15 zstep. release_frame FR ST usp.
  apply evt_done. do 14 eexists. split; [reflexivity| exact ST].
Qed.

(** gz_fetch returned 0: to the skip test. *)
Lemma gsk_fr_0 : forall (usp : Z) (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv bsegs m ->
  evt bsegs (fun ms' =>
      ms' = MS (SKR (wz GSK_FR) usp gp tp t0 t1 t2 (wz 0) (wz (-1)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_T) fc None m
               (seg_rom bsegs))
    (MS (SKR (wz GSK_FR) usp gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_FR) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros MI.
  unfold GSK_FR, GSK_T in *.
  zstep. zstep. first [if_lit | br K0].
  apply evt_done. reflexivity.
Qed.

(** The skip test with skip pending: back to the head. *)
Lemma gsk_test_loop : forall (Σ : rts RT) (usp lo have nxt pos how eof past skip err : Z)
    (ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  lo <= usp - 144 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (hd have nxt pos how eof past skip err) -> skip <> 0 -> 0 <= skip < 2 ^ 63 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a0' a1' : word,
      ms' = MS (SKR ra' usp gp tp t0 t1 t2 a0' a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_L) fc None m
               (seg_rom bsegs))
    (MS (SKR ra' usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_T) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN LO SPH LOS HAlo GH Hsk Hskr MI.
  unfold GSK_T, GSK_L in *. unfold gz_head in GH.
  zstep. zstep. first [if_lit | br K0].
  zstep. zstep. brf K1; [| exfalso; apply Hsk; first [lia | (apply (mod64_int_eq_l _ _ K1); lia)]].
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(** The skip test with skip 0: return 0. *)
Lemma gsk_test_ret : forall (Σ : rts RT) (usp lo have nxt pos how eof past err : Z) (j : list byte) (b8 b16 b24 : word)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
     : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -144) (gsk_fr j b8 b16 b24 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -144) -> lo <= usp - 144 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (hd have nxt pos how eof past 0 err) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word,
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz 0) a1' a2' a3' a4' a5' a6' a7' cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 cs11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m (seg_rom bsegs)
      /\ stk bsegs m lo usp)
    (MS (SKR ra' usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_T) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH MI.
  unfold GSK_T, gsk_frame in *. unfold gz_head in GH.
  zstep. zstep. first [if_lit | br K0].
  zstep. zstep. first [if_lit | br K1].
  zstep. zstep. do 15 zstep. release_frame FR ST usp.
  apply evt_done. do 14 eexists. split; [reflexivity| exact ST].
Qed.

(** [out] empty, the file at its end, no input, not (how = GZIP and err = Z_OK): skip = 0, past = 1, return 0. *)
Lemma gsk_end_ret : forall (Σ : rts RT) (usp lo nxt pos how eof past skip err ao : Z) (j : list byte)
    (b8 b16 b24 : word)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
     : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -144) (gsk_fr j b8 b16 b24 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -144) -> lo <= usp - 144 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (hd 0 nxt pos how eof past skip err) -> rw_cells bsegs m (A + 136) (zpub 0 ao) ->
  eof <> 0 -> - 2 ^ 31 <= eof < 2 ^ 31 -> (how <> 2 \/ err <> 0) -> - 2 ^ 31 <= how < 2 ^ 31 ->
  - 2 ^ 31 <= err < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz 0) a1' a2' a3' a4' a5' a6' a7' cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 cs11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m' (seg_rom bsegs)
      /\ stk bsegs m' lo usp
      /\ rw_cells bsegs m' A (hd 0 nxt pos how eof 1 0 err) /\ rw_cells bsegs m' (A + 136) (zpub 0 ao)
      /\ munch [(A, A + 136)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (SKR ra' usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_L) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP Hef Hefr Hne Hhw Her MI.
  unfold GSK_L, gsk_frame in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  (* from the head: out empty (x.have = 0), the check on eof passes; eof *)
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gsk_zx32 by lia.
  zstep. first [if_lit | br K1].
  zstep. zstep. first [if_lit | br K2].
  zstep. try rewrite sx32_wz by lia.
  zstep. brf K3.
  { exfalso. apply Hef.
    first [ (apply (mod64_int_eq_l _ _ K3); lia) | (clear - K3 Hefr; Z.div_mod_to_equations; lia)
          | (lazymatch type of K3 with ?T => fail 2 "K3TYPE" T end) ]. }
  zstep. zstep. first [if_lit | br K4].
  zstep. try rewrite sx32_wz by lia.
  zstep. first [if_lit | br K5].
  (* the check on how passes (the shadow base from the frame) *)
  do 6 zstep. first [if_lit | br K6].
  zstep. try rewrite sx32_wz by lia.
  zstep. zstep. brf K7.
  - (* how <> GZIP *)
    zstep. zstep. first [if_lit | br K8]. ls.
    do 5 zstep. first [if_lit | br K9].
    zstep. ls.
    zstep. do 15 zstep. release_frame FR ST usp.
    apply evt_done. do 15 eexists. split; [reflexivity|].
    split; [exact ST|]. split; [unfold gz_head; exact GH|]. split; [unfold zs_head; exact ZP|].
    split; [exact MU|]. split; [exact WM| exact MI].
  - (* how = GZIP, so err <> Z_OK *)
    assert (Eh : how = 2)
      by first [ (apply (mod64_int_eq_l _ _ K7); lia) | (clear - K7 Hhw; Z.div_mod_to_equations; lia)
               | (lazymatch type of K7 with ?T => fail 2 "K7TYPE" T end) ].
    destruct Hne as [Hne|Hne]; [exfalso; exact (Hne Eh)|].
    do 5 zstep. first [if_lit | br K8].
    zstep. try rewrite sx32_wz by lia.
    zstep. brf K9.
    + zstep. zstep. first [if_lit | br K10]. ls.
      do 5 zstep. first [if_lit | br K11].
      zstep. ls.
      zstep. do 15 zstep. release_frame FR ST usp.
      apply evt_done. do 15 eexists. split; [reflexivity|].
      split; [exact ST|]. split; [unfold gz_head; exact GH|]. split; [unfold zs_head; exact ZP|].
      split; [exact MU|]. split; [exact WM| exact MI].
    + exfalso. apply Hne.
      first [ (apply (mod64_int_eq_l _ _ K9); lia) | (clear - K9 Her; Z.div_mod_to_equations; lia)
            | (lazymatch type of K9 with ?T => fail 2 "K9TYPE" T end) ].
Qed.

(** ... inside a gzip member with err = Z_OK: gz_error(state, Z_BUF_ERROR, "unexpected end of file"). *)
Lemma gsk_end_err : forall (Σ : rts RT) (usp lo nxt pos eof past skip ao : Z) (j : list byte) (b8 b16 b24 : word)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
     : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -144) (gsk_fr j b8 b16 b24 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -144) -> lo <= usp - 144 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (hd 0 nxt pos 2 eof past skip 0) -> rw_cells bsegs m (A + 136) (zpub 0 ao) ->
  eof <> 0 -> - 2 ^ 31 <= eof < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' =>
      ms' = MS (SKE (wz GSK_ER) usp gp tp t0 t1 t2 (wz A) (wz (-5)) (wz GSK_EMSG) a3 a4 a5 a6 a7 t3 t4 t5 t6) F
               (wz GSK_ERR) fc None m (seg_rom bsegs))
    (MS (SKR ra' usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_L) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP Hef Hefr MI.
  unfold GSK_L, GSK_ER, GSK_ERR, GSK_EMSG, gsk_frame in *. unfold gz_head in GH. unfold zs_head in ZP.
  (* from the head: out empty (x.have = 0), the check on eof passes; eof *)
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gsk_zx32 by lia.
  zstep. first [if_lit | br K1].
  zstep. zstep. first [if_lit | br K2].
  zstep. try rewrite sx32_wz by lia.
  zstep. brf K3.
  { exfalso. apply Hef.
    first [ (apply (mod64_int_eq_l _ _ K3); lia) | (clear - K3 Hefr; Z.div_mod_to_equations; lia)
          | (lazymatch type of K3 with ?T => fail 2 "K3TYPE" T end) ]. }
  zstep. zstep. first [if_lit | br K4].
  zstep. try rewrite sx32_wz by lia.
  zstep. first [if_lit | br K5].
  do 6 zstep. first [if_lit | br K6].
  zstep. try rewrite sx32_wz by lia.
  zstep. zstep. first [if_lit | br K7].
  do 5 zstep. first [if_lit | br K8].
  zstep. try rewrite sx32_wz by lia.
  zstep. first [if_lit | br K9].
  (* the message, Z_BUF_ERROR, the state; jal gz_error *)
  do 5 zstep.
  apply evt_done. reflexivity.
Qed.

(** gz_error returned: skip = 0, past = 1, return 0. *)
Lemma gsk_after_err : forall (Σ : rts RT) (usp lo nxt pos how eof past skip err ao : Z) (j : list byte)
    (b8 b16 b24 : word)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
     : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -144) (gsk_fr j b8 b16 b24 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -144) -> lo <= usp - 144 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (hd 0 nxt pos how eof past skip err) -> rw_cells bsegs m (A + 136) (zpub 0 ao) ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz 0) a1' a2' a3' a4' a5' a6' a7' cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 cs11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m' (seg_rom bsegs)
      /\ stk bsegs m' lo usp
      /\ rw_cells bsegs m' A (hd 0 nxt pos how eof 1 0 err) /\ rw_cells bsegs m' (A + 136) (zpub 0 ao)
      /\ munch [(A, A + 136)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (SKE (wz GSK_ER) usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_ER) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP MI.
  unfold GSK_ER, gsk_frame in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  zstep. zstep. first [if_lit | br K0]. ls.
  do 5 zstep. first [if_lit | br K1].
  zstep. ls.
  zstep. do 15 zstep. release_frame FR ST usp.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact ST|]. split; [unfold gz_head; exact GH|]. split; [unfold zs_head; exact ZP|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

End Walks.
