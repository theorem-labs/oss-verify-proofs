(* SPDX-License-Identifier: MIT *)
(* the numerals by the maker, then all 32 walks re-stated and
   re-walked by hand over B's gz_comp (0x9a9c4, 519 instructions): B keeps flush and the
   state in the frame (104 / 112) and the shadow base in s2, so the frames take [fl] / [st] and the register
   notations ([pregs], [dregs], [lregs]) keep A's parameter lists over B's registers; GZC_LS is 0x9ac4c (the plan's
   offset was off); the UBSan arms (the state's alignment; __errno_location's null / alignment; the pointer sums
   next_in + n and x.next + n) are closed by GzU/UTrap; gc_w3c / gc_w12l / gc_w12d take the frame, gc_w12l / gc_w12d
   take 0 < nx; gc_w3d / gc_w10w return to 0x9aa90 / 0x9ad54 (the plan's offsets were off by 4). *)
(** * GzBW.PGzcompWB — gz_comp's walks on gzio's ASan image, zlib 1.4

    gz_comp at 1.4 (patched ASan link 0x8b0f0 .. 0x8b6e8): a 256-byte frame saving
    ra and s0-s11 at 152..248, nineteen eight-byte locals at 0..144; the shadow base in s6 (from the GOT cell), the
    state in s5, flush in s9; every field access has its inline check, and the state is a live chunk, so each shadow
    byte is 0.  1.4 clears errno (through __errno_location, 0xb56d0: tp - 164) and [state->again] (state + 76)
    before each write, in the direct loop and in the write-out loop.  The error arms (a failed write: errno ==
    EAGAIN, strerror, gz_error; deflate's Z_STREAM_ERROR) are not walked: the callers' specs rule them out.
    - [gc_w1] / [gc_w1n]: the entry, to gz_init(state) (size = 0) or to the direct test;
    - [gc_w2f] / [gc_w2s]: gz_init's return;
    - [gc_w3c] / [gc_w3z] / [gc_w3d], [gc_w4], [gc_w5l] / [gc_w5z]: the direct test and the direct write loop;
    - [gc_w6n] / [gc_w6z] / [gc_w6r], [gc_w7]: the reset test (1.4: no input AND Z_NO_FLUSH returns) and deflateReset;
    - [gc_w8]: the loop's set-up; [gc_w9a] .. [gc_w9e]: the loop's head;
    - [gc_w10w] / [gc_w10d], [gc_w11], [gc_w12l] / [gc_w12d]: the write-out;
    - [gc_w13n] / [gc_w13r]: the buffer test; [gc_w14], [gc_w15l] / [gc_w15e]: deflate; [gc_w16n] / [gc_w16f]: the
      exit. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Bytes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import PGzinitWB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzU Require Import UTrap.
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

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** errno's cell (tp - 164 at [tp = TP_A] = 6300716) is client static data, its shadow byte is 0. *)
Lemma gc_errA_static : forall x, 6311024 <= x < 6311032 -> client_static x.
Proof.
  intros x Hx. split.
  - exists 0x6043d0, 0x6265f8. split; [do 3 right; left; reflexivity| lia].
  - intros (lo & hi & Hin & Hlh). unfold RT_STATIC in Hin.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
Qed.

Lemma gc_shz_err : forall (RT : rt_sig), art_facts RT -> forall (Σ : rts RT) (m : mem) (E : Z) (a : word),
  ART RT Σ m -> E = 6311028 -> a = wz (Z.shiftr E 3 + SHB) -> ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 0].
Proof.
  intros RT AF Σ m E a HA -> Ha.
  assert (AC : acc bsegs m 6311024 8).
  { apply (af_acc_static RT AF Σ m 6311024 8 HA); [lia|]. intros i Hi. split; [apply gc_errA_static; lia| lia]. }
  pose proof (zsh_of_acc m 6311024 1 ltac:(reflexivity) ltac:(lia) ltac:(lia) AC) as ZS.
  exact (shz_rdS bsegs m 6311024 1 6311028 a ZS ltac:(reflexivity) ltac:(lia) ltac:(cbn; lia) Ha).
Qed.

Lemma gc_shz_err2 : forall (RT : rt_sig), art_facts RT -> forall (Σ : rts RT) (m : mem),
  ART RT Σ m -> ov_read_bytes bsegs m (wz (788878 + SHB)) 1 = Some [Z_to_bv 8 0].
Proof.
  intros RT AF Σ m HA. apply (gc_shz_err RT AF Σ m 6311028 _ HA eq_refl). reflexivity.
Qed.

Local Ltac solve_load_err :=
  match goal with
  | |- context [ov_read_bytes bsegs ?m (Z_to_bv 64 (788878 + SHB)) 1] =>
      first
      [ match goal with
        | AF : art_facts ?RT, AM : forall m', munch ?W ?m0 m' -> wmono bsegs ?m0 m' -> ART ?RT ?Σ m', MU : munch ?W ?m0 m, WM : wmono bsegs ?m0 m |- _ =>
            rewrite (gc_shz_err2 RT AF Σ m (AM m MU WM))
        | AF : art_facts ?RT, HA : ART ?RT ?Σ m |- _ =>
            rewrite (gc_shz_err2 RT AF Σ m HA)
        end ]
  end; fold_lit_load; load_post.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_err ].

(** gz_comp's entry and its call sites' return addresses (zlib 1.4, the patched link). *)
Definition GZC : Z := 0x9a984.
Definition GZC_GI : Z := 0x9aa00.
(** the direct test, reached from size <> 0 and from gz_init's success *)
Definition GZC_DT : Z := 0x9aa08.
(** the compressing path *)
Definition GZC_CP : Z := 0x9abbc.
(** the direct write loop's head (1.4: the errno / again stores, then put) *)
Definition GZC_DL : Z := 0x9aac4.
(** after the direct loop's errno store: the again store *)
Definition GZC_DA : Z := 0x9aad0.
(** the direct loop's write call returns here; the write trampoline (runtime) *)
Definition GZC_DW : Z := 0x9ab10.
Definition GZC_WR : Z := 0x473a8.
(** the loop's set-up; deflateReset's return and entry *)
Definition GZC_LS : Z := 0x9ac0c.  (* B: the join after the reset store (the plan's 0x9ac54 was the equal-span offset) *)
Definition GZC_DR : Z := 0x9ac00.
Definition GZC_DRP : Z := 0x9c3c4.
(** the compressing loop's head (the avail_out test) *)
Definition GZC_LH : Z := 0x9acdc.
(** the write-out and the compression *)
Definition GZC_WO : Z := 0x9acf4.
Definition GZC_CS : Z := 0x9ae60.
(** the inner write loop's head (1.4: the errno / again stores, then put), its write's return, the buffer test *)
Definition GZC_IW : Z := 0x9ad2c.  (* B: the loop recomputes errno's shadow each round (srl s8,s11,3 at 0x9ad64 is the
   branch target); the walks meet at 0x9ad6c, after s8 is set, so [iregs] holds there *)
(** after the inner loop's errno store: the again store *)
Definition GZC_IA : Z := 0x9ad38.
Definition GZC_IR : Z := 0x9ad7c.
Definition GZC_BT : Z := 0x9adf8.
(** deflate's return and entry; the loop's exit *)
Definition GZC_DF : Z := 0x9ae78.
Definition GZC_DFP : Z := 0x9e0a4.
Definition GZC_EX : Z := 0x9af80.

(** gz_comp's frame from its sp (B): the prologue stores flush at 104 and the state at 112 (A kept them in s9 / s5),
    the other locals unknown; then s11 down to s0, then ra. *)
Definition gc_frame (lc : list byte) (fl st : word) (lc2 : list byte) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra : word)
    : list cell :=
  [CB 104 lc; C8 fl; C8 st; CB 32 lc2;
   C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** The frame in the direct write loop (B): flush at 104, the state at 112, 120 unknown, the granule ends of again,
    errno and avail_in at 128 / 136 / 144. *)
Definition gc_frameD (l0 : list byte) (fl st : word) (l120 : list byte) (w128 w136 w144 : word)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra : word) : list cell :=
  [CB 104 l0; C8 fl; C8 st; CB 8 l120; C8 w128; C8 w136; C8 w144;
   C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** The frame in the compressing loop (B): slot 0 never written (bytes), the others eight-byte slots (B stores no
    errno granule end per write-out; A kept one at 48 as bytes). *)
Definition gc_frameL (b0 : list byte) (w8 w16 w24 w32 w40 w48 w56 w64 w72 w80 w88 w96 w104 w112 w120 w128 w136
    w144 : word) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra : word) : list cell :=
  [CB 8 b0; C8 w8; C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80; C8 w88; C8 w96; C8 w104;
   C8 w112; C8 w120; C8 w128; C8 w136; C8 w144;
   C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** Eight bytes known as a word are eight unknown bytes (GzP/GzHead14's rw_cells_c4_cb4 for a C8 cell). *)
Lemma gc_c8_cb8 : forall segs m A pre (w : word) post,
  rw_cells segs m A (pre ++ C8 w :: post) -> rw_cells segs m A (pre ++ CB 8 (le8 w) :: post).
Proof.
  intros segs m A pre w post [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [_ H3]].
  split; [split|].
  - apply cells_wf_app. split; [exact H1| split; [reflexivity| exact H3]].
  - rewrite cells_bytes_app in *. cbn [cells_bytes cbytes] in *. exact Hb.
  - rewrite cells_size_app in *. cbn [cells_size csize] in *. exact Hw.
Qed.

(** sext.w of a small non-negative value (GzP/GzComp's swrap32_small / swrap32_small'). *)

Lemma gc_swrap0 : forall v, 0 <= v < 2 ^ 31 -> bv_swrap 32 (v + 0) = v.
Proof.
  intros v Hv. rewrite Z.add_0_r. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma gc_swrap_id : forall v, 0 <= v < 2 ^ 31 -> bv_swrap 32 v = v.
Proof.
  intros v Hv. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite Z.mod_small by lia. lia.
Qed.

(** [put] zero-extended as [sll 32; srl 32] computes it. *)

Lemma gc_signed64 : forall v, - 2 ^ 63 <= v < 2 ^ 63 -> bv_signed (Z_to_bv 64 v) = v.
Proof.
  intros v Hv. rewrite Z_to_bv_signed. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 64) with (2 ^ 63). change (bv_modulus 64) with (2 ^ 64).
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma gc_lsign31 : forall v, 0 <= v < 2 ^ 31 -> Z.land v 2147483648 = 0.
Proof.
  intros v Hv. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eq_dec i 31) as [->|Hne].
  - rewrite (Z.bits_above_log2 v 31); [reflexivity| lia|].
    destruct (Z.eq_dec v 0) as [E|E]; [rewrite E; cbn; lia|]. assert (Z.log2 v < 31) by (apply Z.log2_lt_pow2; lia). lia.
  - change 2147483648 with (2 ^ 31). rewrite Z.pow2_bits_false by lia. apply andb_false_r.
Qed.

Lemma gc_land31 : forall v, 0 <= v < 2 ^ 31 -> Z.land v 2147483647 = v.
Proof. intros v Hv. change 2147483647 with (Z.ones 31). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

(** 1.4's reset test [avail_in == 0 && flush == Z_NO_FLUSH] is one [or]. *)
Lemma gc_lor_pos : forall a b, 0 <= a < 2 ^ 31 -> 0 <= b < 2 ^ 31 -> a <> 0 \/ b <> 0 -> 0 < Z.lor a b < 2 ^ 31.
Proof.
  intros a b Ha Hb Hab. pose proof (Bytes.lor_lt_pow2 a b 31 Ha Hb) as H.
  assert (Z.lor a b <> 0) by (intro E; apply Z.lor_eq_0_iff in E; lia). lia.
Qed.

Section Walks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A : Z) (have pos mode fd path want direct how start eof past level strategy reset skip seek err msg : Z).
Variables (pad0 pad1 : list byte) (ai ti to : Z) (zp1 zp2 : list byte).

Local Notation head nxt size inp outp :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek err msg
           pad0 pad1).
(** the head after [state->again = 0] *)
Local Notation head0 nxt size inp outp :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek err msg
           (pad0_ag 0 pad0) pad1).
Local Notation zpub ni no ao := (zs_head ni ai ti no ao to zp1 zp2).

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.

(** The registers after the prologue (B): s0 = the state, s2 = the shadow base, s3 = &size, s4 = its shadow; flush
    is in the frame at 104 only.  The parameter list is A's (s3 s4 there are the free s5 s6 here), so the stitching's
    calls keep their shape. *)
Local Notation pregs rr usp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 :=
  (mkR rr (wz (usp + -256)) gp tp t0 t1 t2 (wz A) s1 a0 a1 a2 a3 a4 a5 a6 a7
       (wz SHB) (wz (A + 40)) (wz ((A + 40) ≫ 3 + SHB)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).

(** size = 0, from the entry: the frame, then to gz_init(state). *)
Lemma gc_w1 : forall (Σ : rts RT) (usp lo nxt inp outp ni no ao : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> lo <= usp - 256 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells bsegs m A (head nxt 0 inp outp) -> rw_cells bsegs m (A + 136) (zpub ni no ao) ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (lc lc2 : list byte) (t0' t1' t2' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (pregs (wz GZC_GI) usp gp tp t0' t1' t2' s1 (wz A) a1 a2' a3' a4' a5' a6' a7' s5 s6 s7 s8 s9 s10 s11
                      t3' t4' t5' t6')
               F (wz GZI) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -256) (gc_frame lc a1 (wz A) lc2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)
      /\ stk bsegs m' lo (usp + -256)
      /\ rw_cells bsegs m' A (head nxt 0 inp outp) /\ rw_cells bsegs m' (A + 136) (zpub ni no ao)
      /\ munch [(usp - 256, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc GZC m).
Proof.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH ZP MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GZC, GZC_GI, GZI, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gz_head in GH. unfold zs_head in ZP.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 256, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 256, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 256%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 256 _ [] [104; 8; 8; 32; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep.
  (* B: sd a0,112(sp); and a0,a0,7; sd a1,104(sp); bnez a0 (UBSan: the state's alignment; HA8) *)
  lstep. zstep. lstep. zstep. ubr Kal.
  (* B: auipc a0; ld a0,..; ld s2,0(a0); ld s0,112(sp); add s3,s0,40; srl a0,s3,3; add s4,a0,s2; lb a0,0(s4); bnez *)
  do 9 zstep. first [if_lit | br K0].
  do 2 zstep. first [if_lit | br K1].
  do 2 zstep.
  apply evt_done. do 16 eexists. split; [reflexivity|].
  split; [unfold gc_frame; exact FR|]. split; [exact ST|]. split; [exact GH|]. split; [exact ZP|].
  split; [first [exact MU | replace (usp - 256) with (usp + -256) by lia; exact MU]|]. split; [exact WM| exact MI].
Qed.

(** size <> 0, from the entry: the frame, then to the direct test at [GZC_DT]. *)
Lemma gc_w1n : forall (Σ : rts RT) (usp lo nxt size inp outp ni no ao : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> lo <= usp - 256 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells bsegs m A (head nxt size inp outp) -> rw_cells bsegs m (A + 136) (zpub ni no ao) ->
  0 < size < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (lc lc2 : list byte) (t0' t1' t2' a0' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (pregs ra usp gp tp t0' t1' t2' s1 a0' a1 a2' a3' a4' a5' a6' a7' s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (wz GZC_DT) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -256) (gc_frame lc a1 (wz A) lc2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)
      /\ stk bsegs m' lo (usp + -256)
      /\ rw_cells bsegs m' A (head nxt size inp outp) /\ rw_cells bsegs m' (A + 136) (zpub ni no ao)
      /\ munch [(usp - 256, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc GZC m).
Proof.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH ZP Hsz MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GZC, GZC_DT, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gz_head in GH. unfold zs_head in ZP.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 256, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 256, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 256%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 256 _ [] [104; 8; 8; 32; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep.
  (* B: sd a0,112(sp); and a0,a0,7; sd a1,104(sp); bnez a0 (UBSan: the state's alignment; HA8) *)
  lstep. zstep. lstep. zstep. ubr Kal.
  do 9 zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia. zstep.
  brf K1; [| exfalso; clear - K1 Hsz; Z.div_mod_to_equations; lia].
  apply evt_done. do 17 eexists. split; [reflexivity|].
  split; [unfold gc_frame; exact FR|]. split; [exact ST|]. split; [exact GH|]. split; [exact ZP|].
  split; [first [exact MU | replace (usp - 256) with (usp + -256) by lia; exact MU]|]. split; [exact WM| exact MI].
Qed.

(** gz_init returned -1: return -1. *)
Lemma gc_w2f : forall (usp lo : Z) (lc lc2 : list byte) (fl st : word)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
     s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells bsegs m (usp + -256) (gc_frame lc fl st lc2 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -256) -> lo <= usp - 256 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists t0' t1' t2' t3' t4' t5' t6' : word,
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 cs11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m (seg_rom bsegs)
      /\ stk bsegs m lo usp)
    (MS (mkR (wz GZC_GI) (wz (usp + -256)) gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz GZC_GI) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros FR ST LO SPH LOS MI.
  unfold GZC_GI, gc_frame in *.
  do 2 zstep. first [if_lit | br K0].
  do 16 zstep. release_frame FR ST usp.
  apply evt_done. do 7 eexists. split; [reflexivity| exact ST].
Qed.

(** gz_init returned 0: to the direct test at [GZC_DT]. *)
Lemma gc_w2s : forall (usp : Z)
    (gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv bsegs m ->
  evt bsegs (fun ms' =>
      ms' = MS (mkR (wz GZC_GI) (wz (usp + -256)) gp tp t0 t1 t2 s0 (wz (-1)) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz GZC_DT) fc None m (seg_rom bsegs))
    (MS (mkR (wz GZC_GI) (wz (usp + -256)) gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz GZC_GI) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros MI.
  unfold GZC_GI, GZC_DT in *.
  do 2 zstep. first [if_lit | br K0].
  apply evt_done. reflexivity.
Qed.

(** The direct test, a compressing write (direct = 0): to the compressing path at [GZC_CP], s1 = strm; B loads flush
    from the frame into s8 here (ld s8,104(sp)). *)
Lemma gc_w3c : forall (Σ : rts RT) (usp lo nxt size inp outp ni no ao : Z) (lc lc2 : list byte)
    (fl st cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra : word)
    (rr gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -256) (gc_frame lc fl st lc2 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  rw_cells bsegs m A (head nxt size inp outp) -> rw_cells bsegs m (A + 136) (zpub ni no ao) ->
  direct = 0 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a0' a1' t0' t1' t2' t3' t4' t5' t6' : word,
      ms' = MS (pregs rr usp gp tp t0' t1' t2' (wz (A + 136)) a0' a1' a2 a3 a4 a5 a6 a7 s3 s4 s7 fl s9 s10 s11
                      t3' t4' t5' t6')
               F (wz GZC_CP) fc None m (seg_rom bsegs))
    (MS (pregs rr usp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZC_DT) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR GH ZP Hd MI.
  unfold GZC_DT, GZC_CP, gc_frame in *. unfold gz_head in GH. unfold zs_head in ZP. rewrite Hd in GH.
  do 5 zstep. first [if_lit | br K0].
  (* B: lw a0,0(a0); add s1,s0,136; ld s8,104(sp); beqz a0 *)
  do 4 zstep. first [if_lit | br K1].
  apply evt_done. do 9 eexists. reflexivity.
Qed.

(** The direct test, a direct write with no pending input: return 0. *)
Lemma gc_w3z : forall (Σ : rts RT) (usp lo nxt size inp outp ni no ao : Z) (lc lc2 : list byte) (fl st : word)
    (rr cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4
     s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -256) (gc_frame lc fl st lc2 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -256) -> lo <= usp - 256 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (head nxt size inp outp) -> rw_cells bsegs m (A + 136) (zs_head ni 0 ti no ao to zp1 zp2) ->
  direct <> 0 -> - 2 ^ 31 <= direct < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' a2' t0' t1' t2' t3' t4' t5' t6' : word,
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz 0) a1' a2' a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 cs11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m (seg_rom bsegs)
      /\ stk bsegs m lo usp)
    (MS (pregs rr usp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZC_DT) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP Hd Hdr MI.
  unfold GZC_DT, gc_frame in *. unfold gz_head in GH. unfold zs_head in ZP.
  do 5 zstep. first [if_lit | br K0].
  (* B: lw a0,0(a0); add s1,s0,136; ld s8,104(sp); beqz a0 *)
  zstep. rewrite sx32_wz by lia. do 3 zstep.
  brf K1; [exfalso; apply Hd; clear - K1 Hdr; Z.div_mod_to_equations; lia|].
  do 5 zstep. first [if_lit | br K2].
  do 2 zstep. first [if_lit | br K3].
  (* B: li s1,0; mv a0,s1; the 13 loads; add sp,sp,256; ret *)
  do 17 zstep. release_frame FR ST usp.
  apply evt_done. do 9 eexists. split; [reflexivity| exact ST].
Qed.

(** The direct write loop's registers: s0 = avail_in's shadow, s1 = strm, s2 = &errno, s3 = &avail_in, s4 = &again,
    s5 = &fd, s6 = fd's shadow, s7 = errno's shadow, s8 = 2^31 - 1 ([x8]), s10 = again's shadow, s11 = strm's
    shadow. *)
(* B: s6 = fd's granule-end check constant ([x9]), s8 = strm's shadow, s9 = fd's shadow, s11 = 2^31 - 1 ([x8]); the
   parameter list is A's. *)
Local Notation dregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x8 x9 t3 t4 t5 t6 :=
  (mkR rr (wz (usp + -256)) gp tp t0 t1 t2 (wz ((A + 144) ≫ 3 + SHB)) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz 6311028) (wz (A + 144)) (wz (A + 76)) (wz (A + 28)) x9 (wz (788878 + SHB))
       (wz ((A + 136) ≫ 3 + SHB)) (wz ((A + 28) ≫ 3 + SHB)) (wz ((A + 76) ≫ 3 + SHB)) x8 t3 t4 t5 t6).

(** The direct test, a direct write with [hv] pending bytes: __errno_location, the loop's registers and locals; to
    the write loop's head at [GZC_DL]. *)
Lemma gc_w3d : forall (Σ : rts RT) (usp lo nxt size inp outp ni no ao hv : Z) (lc lc2 : list byte) (fl : word)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 rr gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9
     s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -256) (gc_frame lc fl (wz A) lc2 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -256) -> lo <= usp - 256 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (head nxt size inp outp) -> rw_cells bsegs m (A + 136) (zs_head ni hv ti no ao to zp1 zp2) ->
  tp = wz TP_A ->
  direct <> 0 -> - 2 ^ 31 <= direct < 2 ^ 31 -> 0 < hv < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (l0 l120 : list byte)
                               (w128 w136 w144 a0' a1' a2' s8' s9' t0' t1' t2' t3' t4' t5' t6' : word),
      ms' = MS (dregs (wz 633424) usp gp tp t0' t1' t2' a0' a1' a2' a3 a4 a5 a6 a7 s8' s9' t3' t4' t5' t6')
               F (wz GZC_DL) fc None m' (seg_rom bsegs)
      /\ s8' = wz 2147483647
      /\ rw_cells bsegs m' (usp + -256)
           (gc_frameD l0 fl (wz A) l120 w128 w136 w144 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra)
      /\ stk bsegs m' lo (usp + -256)
      /\ rw_cells bsegs m' A (head nxt size inp outp)
      /\ rw_cells bsegs m' (A + 136) (zs_head ni hv ti no ao to zp1 zp2)
      /\ munch [(usp - 256, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (pregs rr usp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZC_DT) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP Htp Hd Hdr Hhv MI.
  subst tp. unfold TP_A in *.
  unfold GZC_DT, GZC_DL, gc_frame, gc_frameD in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(usp - 256, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(usp - 256, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  apply (rw_cells_split_CB bsegs _ _ [CB 104 lc; C8 fl; C8 (wz A)] 32 _
           [C8 cs11; C8 cs10; C8 cs9; C8 cs8; C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra]
           [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 5 zstep. first [if_lit | br K0].
  (* B: lw a0,0(a0); add s1,s0,136; ld s8,104(sp); beqz a0 *)
  zstep. rewrite sx32_wz by lia. do 3 zstep.
  brf K1; [exfalso; apply Hd; clear - K1 Hdr; Z.div_mod_to_equations; lia|].
  do 5 zstep. first [if_lit | br K2].
  zstep. rewrite sx32_wz by lia. zstep.
  brf K3; [exfalso; clear - K3 Hhv; Z.div_mod_to_equations; lia|].
  (* B: mv s6,s2; jal __errno_location (0xb7fb8): mv a0,tp; add a0,a0,-164; ret *)
  do 5 zstep.
  (* B (UBSan): beqz a0 (null); mv s2,a0; and a0,a0,3; bnez a0 (alignment): literals *)
  zstep. first [if_lit | ubr Ke0]. zstep. zstep. zstep. first [if_lit | ubr Ke1].
  (* B: ld s5,112(sp); add s4,s5,76; add s5,s5,28; lui s11; srl s7,s2,3; and a0,s2,7; and a1,s3,7; srl s8,s1,3;
     addw s11; mv a2,s6; add s7,s7,s6; add a0,a0,3; sd a0,136(sp); srl s10,s4,3; and a0,s4,7; add a1,a1,3;
     sd a1,144(sp); srl s9,s5,3; and s6,s5,7; add s10,s10,a2; add a0,a0,3; sd a0,128(sp); add s9,s9,a2;
     add s6,s6,3; add s8,s8,a2 *)
  do 12 zstep. lstep. do 3 zstep. lstep. do 4 zstep. lstep. do 3 zstep.
  apply evt_done. do 18 eexists. split; [reflexivity|].
  split; [first [reflexivity | vm_compute; reflexivity]|].
  split; [exact FR|]. split; [exact ST|]. split; [exact GH|]. split; [exact ZP|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** The direct write loop's head: errno = 0 (its own lemma: the store is the client's memory, the rest the
    handle's); to the again store at [GZC_DA]. *)
Lemma gc_w4e : forall (Σ : rts RT) (lo : Z) (usp : Z) (ev : word)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x8 x9 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  rw_cells bsegs m (TP_A - 164) [C4 ev] -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a0' : word),
      ms' = MS (dregs rr usp gp tp t0 t1 t2 a0' a1 a2 a3 a4 a5 a6 a7 x8 x9 t3 t4 t5 t6)
               F (wz GZC_DA) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (TP_A - 164) [C4 (wz 0)]
      /\ munch [(TP_A - 164, TP_A - 160)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (dregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x8 x9 t3 t4 t5 t6)
        F (wz GZC_DL) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW ER MI.
  change (TP_A - 164) with 6311028 in *. change (TP_A - 160) with 6311032 in *.
  unfold GZC_DL, GZC_DA in *.
  pose proof (munch_refl [(6311028, 6311032)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(6311028, 6311032)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [intros x Hx; right; left; apply gc_errA_static; lia | apply wclient_nil]).
  do 2 zstep. first [if_lit | br K0].
  ls.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact ER|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** From [GZC_DA]: again = 0, put = min(have, 2^30); to write(fd, next_in, put), its return at [GZC_DW]. *)
Lemma gc_w4 : forall (Σ : rts RT) (lo nxt size inp outp ni no ao hv : Z) (usp : Z)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x8 x9 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt size inp outp) -> rw_cells bsegs m (A + 136) (zs_head ni hv ti no ao to zp1 zp2) ->
  0 < hv < 2 ^ 31 -> - 2 ^ 31 <= fd < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (t0' t1' t2' t3' t4' t5' t6' : word),
      ms' = MS (dregs (wz GZC_DW) usp gp tp t0' t1' t2' (wz fd) (wz ni) (wz (Z.min hv (2 ^ 30))) a3 a4 a5 a6 a7
                      x8 x9 t3' t4' t5' t6')
               F (wz GZC_WR) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' A (head0 nxt size inp outp)
      /\ rw_cells bsegs m' (A + 136) (zs_head ni hv ti no ao to zp1 zp2)
      /\ munch [(A + 76, A + 80)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (dregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x8 x9 t3 t4 t5 t6)
        F (wz GZC_DA) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN GH ZP Hhv Hfd MI.
  assert (L12 : (12 <= length pad0)%nat) by (eapply gz_head_pad0_len; exact GH).
  unfold GZC_DA, GZC_DW, GZC_WR in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(A + 76, A + 80)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A + 76, A + 80)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  do 2 zstep. first [if_lit | br K1].
  ls.
  do 2 zstep. first [if_lit | br K2].
  zstep. rewrite ?sx32_wz by lia. do 2 zstep.
  destruct (Z.ltb_spec hv (2 ^ 30)) as [Hlt|Hge].
  - brf K3; [| exfalso; clear - K3 Hhv Hlt; Z.div_mod_to_equations; lia].
    do 2 zstep. first [if_lit | br K4].
    do 2 zstep. first [if_lit | br K5].
    zstep. zstep. rewrite sx32_wz by lia. zstep.
    apply evt_done. do 8 eexists.
    split; [rewrite Z.min_l by lia; reflexivity|].
    split; [apply head_again_set; [exact L12| exact GH]|]. split; [exact ZP|].
    split; [exact MU|]. split; [exact WM| exact MI].
  - brf K3; [exfalso; clear - K3 Hhv Hge; Z.div_mod_to_equations; lia|].
    zstep.
    do 2 zstep. first [if_lit | br K4].
    do 2 zstep. first [if_lit | br K5].
    zstep. zstep. rewrite sx32_wz by lia. zstep.
    apply evt_done. do 8 eexists.
    split; [rewrite Z.min_r by lia; first [reflexivity | f_equal; vm_compute; reflexivity]|].
    split; [apply head_again_set; [exact L12| exact GH]|]. split; [exact ZP|].
    split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** write returned [n] (all of put): avail_in -= n, next_in += n; input left: back to the loop's head. *)
Lemma gc_w5l : forall (Σ : rts RT) (lo nxt size inp outp ni no ao hv n : Z) (usp : Z)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x9 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt size inp outp) -> rw_cells bsegs m (A + 136) (zs_head ni hv ti no ao to zp1 zp2) ->
  0 < n < hv -> hv < 2 ^ 31 -> 0 < ni -> ni + hv < 2 ^ 63 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a0' a1' a2' a3' : word),
      ms' = MS (dregs rr usp gp tp t0 t1 t2 a0' a1' a2' a3' a4 a5 a6 a7 (wz 2147483647) x9 t3 t4 t5 t6)
               F (wz GZC_DL) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' A (head nxt size inp outp)
      /\ rw_cells bsegs m' (A + 136) (zs_head (ni + n) (hv - n) ti no ao to zp1 zp2)
      /\ munch [(A + 136, A + 148)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (dregs rr usp gp tp t0 t1 t2 (wz n) a1 a2 a3 a4 a5 a6 a7 (wz 2147483647) x9 t3 t4 t5 t6)
        F (wz GZC_DW) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN GH ZP Hn Hhv Hni Hnih MI.
  unfold GZC_DW, GZC_DL in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(A + 136, A + 148)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A + 136, A + 148)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  zstep. rewrite ?sx32_wz by lia. zstep.
  brf K0; [exfalso; rewrite gc_swrap0 in K0 by lia; clear - K0 Hn Hhv; Z.div_mod_to_equations; lia|].
  do 2 zstep. first [if_lit | br K1].
  zstep. rewrite ?sx32_wz by lia. zstep. rewrite ?sx32_wz by lia.
  ls.
  do 2 zstep. first [if_lit | br K2].
  (* B: ld a1,0(s1); and a0,a0,s11; add a0,a0,a1 *)
  do 3 zstep. rewrite ?gc_land31 by lia.
  (* B (UBSan): bltu a0,a1; snez a1,a1; seqz a2,a0; xor a1,a1,a2; beqz a1 (next_in + n wraps or is null) *)
  zstep. ubr Kp1. do 4 zstep. ubr Kp2.
  (* B: lbu a1,0(s8); bnez a1 (next_in's shadow again); sd a0,0(s1) *)
  do 2 zstep. first [if_lit | br K5].
  ls.
  (* B: lb a0,0(s0); bnez a0; lw a0,0(s3); bnez a0 (avail_in reloaded: input left, back to the head) *)
  do 2 zstep. first [if_lit | br K6].
  zstep. rewrite ?sx32_wz by lia. zstep.
  brf K3; [| exfalso; rewrite ?gc_swrap_id in K3 by lia; rewrite ?sx32_wz in K3 by lia;
             rewrite ?unsigned_lit in K3 by lia; clear - K3 Hn Hhv; Z.div_mod_to_equations; lia].
  rewrite ?gc_swrap_id by lia. rewrite ?gc_swrap_id in ZP by lia. rewrite ?gc_land31 in ZP by lia.
  try replace (n + ni) with (ni + n) in ZP by lia.
  apply evt_done. do 5 eexists. split; [reflexivity|].
  split; [exact GH|]. split; [exact ZP|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** write returned all [hv] pending bytes: avail_in = 0, next_in += hv; return 0. *)
Lemma gc_w5z : forall (Σ : rts RT) (lo nxt size inp outp ni no ao hv : Z) (usp : Z) (l0 l120 : list byte)
    (fl st w128 w136 w144 cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
     x9 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -256)
    (gc_frameD l0 fl st l120 w128 w136 w144 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -256) -> lo <= usp - 256 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (head nxt size inp outp) -> rw_cells bsegs m (A + 136) (zs_head ni hv ti no ao to zp1 zp2) ->
  0 < hv < 2 ^ 31 -> 0 < ni -> ni + hv < 2 ^ 63 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a1' a2' a3' t0' t1' t2' t3' t4' t5' t6' : word),
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz 0) a1' a2' a3' a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 cs11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m' (seg_rom bsegs)
      /\ stk bsegs m' lo usp
      /\ rw_cells bsegs m' A (head nxt size inp outp)
      /\ rw_cells bsegs m' (A + 136) (zs_head (ni + hv) 0 ti no ao to zp1 zp2)
      /\ munch [(A + 136, A + 148)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (dregs rr usp gp tp t0 t1 t2 (wz hv) a1 a2 a3 a4 a5 a6 a7 (wz 2147483647) x9 t3 t4 t5 t6)
        F (wz GZC_DW) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP Hhv Hni Hnih MI.
  unfold GZC_DW, gc_frameD in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(A + 136, A + 148)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A + 136, A + 148)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  zstep. rewrite ?sx32_wz by lia. zstep.
  brf K0; [exfalso; rewrite gc_swrap0 in K0 by lia; clear - K0 Hhv; Z.div_mod_to_equations; lia|].
  do 2 zstep. first [if_lit | br K1].
  zstep. rewrite ?sx32_wz by lia. zstep. rewrite ?sx32_wz by lia.
  ls.
  do 2 zstep. first [if_lit | br K2].
  (* B: ld a1,0(s1); and a0,a0,s11; add a0,a0,a1; UBSan: bltu; snez/seqz/xor/beqz; lbu a1,0(s8); bnez; sd a0,0(s1) *)
  do 3 zstep. rewrite ?gc_land31 by lia.
  zstep. ubr Kp1. do 4 zstep. ubr Kp2.
  do 2 zstep. first [if_lit | br K5].
  ls.
  (* B: lb a0,0(s0); bnez a0; lw a0,0(s3); bnez a0 (avail_in 0 now: on to the exit) *)
  do 2 zstep. first [if_lit | br K6].
  zstep. rewrite ?sx32_wz by lia. zstep.
  brf K3; [exfalso; try replace (hv - hv) with 0 in K3 by lia;
           rewrite ?gc_swrap_id in K3 by lia; rewrite ?gc_swrap0 in K3 by lia; rewrite ?sx32_wz in K3 by lia;
           rewrite ?unsigned_lit in K3 by lia; first [vm_compute in K3; congruence | clear - K3 Hhv; Z.div_mod_to_equations; lia]|].
  (* B: j 0x9afe8; li s1,0; mv a0,s1; the 13 loads; add sp,sp,256; ret *)
  do 18 zstep. release_frame FR ST usp.
  try replace (hv - hv) with 0 in ZP by lia. rewrite ?gc_swrap_id in ZP by lia. rewrite ?gc_land31 in ZP by lia.
  try replace (hv + ni) with (ni + hv) in ZP by lia.
  apply evt_done. do 11 eexists. split; [reflexivity|].
  split; [exact ST|]. split; [exact GH|]. split; [exact ZP|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** The compressing path, no reset pending: to the loop's set-up at [GZC_LS]. *)
Lemma gc_w6n : forall (Σ : rts RT) (nxt size inp outp ni no ao : Z) (usp : Z)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt size inp outp) -> rw_cells bsegs m (A + 136) (zpub ni no ao) ->
  reset = 0 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a0' a1' t0' t1' t2' t3' t4' t5' t6' : word,
      ms' = MS (pregs rr usp gp tp t0' t1' t2' (wz (A + 136)) a0' a1' a2 a3 a4 a5 a6 a7
                      (wz (A + 104)) (wz ((A + 104) ≫ 3 + SHB)) s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (wz GZC_LS) fc None m (seg_rom bsegs))
    (MS (pregs rr usp gp tp t0 t1 t2 (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZC_CP) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH ZP Hr MI.
  unfold GZC_CP, GZC_LS in *. unfold gz_head in GH. unfold zs_head in ZP. rewrite Hr in GH.
  do 5 zstep. first [if_lit | br K0].
  do 2 zstep. first [if_lit | br K1].
  apply evt_done. do 9 eexists. reflexivity.
Qed.

(** The compressing path, a reset pending, no input and Z_NO_FLUSH: return 0. *)
Lemma gc_w6z : forall (Σ : rts RT) (lo nxt size inp outp ni no ao : Z) (usp : Z) (lc lc2 : list byte) (fl st : word)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4
     s7 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -256) (gc_frame lc fl st lc2 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -256) -> lo <= usp - 256 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (head nxt size inp outp) -> rw_cells bsegs m (A + 136) (zs_head ni 0 ti no ao to zp1 zp2) ->
  reset <> 0 -> - 2 ^ 31 <= reset < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' a2' t0' t1' t2' t3' t4' t5' t6' : word,
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz 0) a1' a2' a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 cs11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m (seg_rom bsegs)
      /\ stk bsegs m lo usp)
    (MS (pregs rr usp gp tp t0 t1 t2 (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 (wz 0) s9 s10 s11 t3 t4 t5 t6)
        F (wz GZC_CP) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP Hr Hrr MI.
  unfold GZC_CP, gc_frame in *. unfold gz_head in GH. unfold zs_head in ZP.
  do 5 zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia. zstep.
  brf K1; [exfalso; apply Hr; clear - K1 Hrr; Z.div_mod_to_equations; lia|].
  do 5 zstep. first [if_lit | br K2].
  zstep. rewrite ?sx32_wz by lia. do 2 zstep. first [if_lit | br K3].
  do 17 zstep. release_frame FR ST usp.
  apply evt_done. do 9 eexists. split; [reflexivity| exact ST].
Qed.

(** The compressing path, a reset pending with input or a flush: to deflateReset(strm), its return at [GZC_DR]. *)
Lemma gc_w6r : forall (Σ : rts RT) (nxt size inp outp ni no ao hv fl : Z) (usp : Z)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt size inp outp) -> rw_cells bsegs m (A + 136) (zs_head ni hv ti no ao to zp1 zp2) ->
  reset <> 0 -> - 2 ^ 31 <= reset < 2 ^ 31 -> 0 <= hv < 2 ^ 31 -> 0 <= fl <= 5 -> hv <> 0 \/ fl <> 0 ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' t0' t1' t2' t3' t4' t5' t6' : word,
      ms' = MS (pregs (wz GZC_DR) usp gp tp t0' t1' t2' (wz (A + 136)) (wz (A + 136)) a1' a2 a3 a4 a5 a6 a7
                      (wz (A + 104)) (wz ((A + 104) ≫ 3 + SHB)) s7 (wz fl) s9 s10 s11 t3' t4' t5' t6')
               F (wz GZC_DRP) fc None m (seg_rom bsegs))
    (MS (pregs rr usp gp tp t0 t1 t2 (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 (wz fl) s9 s10 s11 t3 t4 t5 t6)
        F (wz GZC_CP) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH ZP Hr Hrr Hhv Hfl Hne MI.
  unfold GZC_CP, GZC_DR, GZC_DRP in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (gc_lor_pos hv fl ltac:(lia) ltac:(lia) Hne) as Hlor.
  do 5 zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia. zstep.
  brf K1; [exfalso; apply Hr; clear - K1 Hrr; Z.div_mod_to_equations; lia|].
  do 5 zstep. first [if_lit | br K2].
  zstep. rewrite ?sx32_wz by lia. do 2 zstep.
  brf K3; [exfalso;
           clear - K3 Hlor; Z.div_mod_to_equations; lia|].
  do 2 zstep.
  apply evt_done. do 8 eexists. reflexivity.
Qed.

(** deflateReset returned: reset = 0; to the loop's set-up at [GZC_LS]. *)
Lemma gc_w7 : forall (Σ : rts RT) (lo nxt size inp outp : Z) (usp : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt size inp outp) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a0' : word),
      ms' = MS (pregs (wz GZC_DR) usp gp tp t0 t1 t2 (wz (A + 136)) a0' a1 a2 a3 a4 a5 a6 a7
                      (wz (A + 104)) (wz ((A + 104) ≫ 3 + SHB)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz GZC_LS) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level
                                       strategy 0 skip seek err msg pad0 pad1)
      /\ munch [(A, A + 136)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (pregs (wz GZC_DR) usp gp tp t0 t1 t2 (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
               (wz (A + 104)) (wz ((A + 104) ≫ 3 + SHB)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZC_DR) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN GH MI.
  unfold GZC_DR, GZC_LS in *. unfold gz_head in GH |- *.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  do 2 zstep. first [if_lit | br K0].
  ls.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact GH|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** The compressing loop's frame (B): 0 never written (bytes), 8 / 16 / 24 / 32 the granule-end check constants of
    size, avail_out, fd and again ([w8] .. [w32]), 40 reset's shadow, 48 &reset, 56 out's shadow, 64 &out, 72 size's
    shadow, 80 &size, 88 avail_out's shadow, 96 &avail_out, 104 flush, 112 the state, 120 2^31 - 1, 128 &fd, 136
    again's shadow, 144 &again.  The parameter list is A's (A's w0 .. w24 / b48 are B's w8 .. w32 / b0). *)
Local Notation lframe w8 w16 w24 w32 b0 fl cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra :=
  (gc_frameL b0 w8 w16 w24 w32 (wz ((A + 104) ≫ 3 + SHB)) (wz (A + 104)) (wz ((A + 56) ≫ 3 + SHB)) (wz (A + 56))
             (wz ((A + 40) ≫ 3 + SHB)) (wz (A + 40)) (wz ((A + 168) ≫ 3 + SHB)) (wz (A + 168)) fl (wz A)
             (wz 2147483647) (wz (A + 28)) (wz ((A + 76) ≫ 3 + SHB)) (wz (A + 76))
             cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra).

(** The loop's set-up (B 0x9ac4c .. 0x9ad18): the locals stored, ret = Z_OK; to the loop's head at [GZC_LH] with
    a1 = avail_out; flush stays in s8 (loaded at the direct test). *)
Lemma gc_w8 : forall (Σ : rts RT) (lo nxt size inp outp ni hv no ao : Z) (usp : Z) (lc lc2 : list byte) (fl : word)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10
     s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -256) (gc_frame lc fl (wz A) lc2 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -256) -> lo <= usp - 256 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (head nxt size inp outp) -> rw_cells bsegs m (A + 136) (zs_head ni hv ti no ao to zp1 zp2) ->
  0 <= ao < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (b0 : list byte) (w8 w16 w24 w32 a2' a3' a4' a5' a6' a7' s2' : word),
      ms' = MS (mkR rr (wz (usp + -256)) gp tp t0 t1 t2 (wz ((A + 8) ≫ 3 + SHB)) (wz (A + 136)) (wz 0) (wz ao) a2' a3'
                    a4' a5' a6' a7' s2' (wz (A + 40)) (wz SHB) (wz ((A + 28) ≫ 3 + SHB)) (wz ((A + 160) ≫ 3 + SHB))
                    (wz (A + 8)) s8 (wz (A + 160)) (wz (A + 168)) (wz ((A + 168) ≫ 3 + SHB)) t3 t4 t5 t6)
               F (wz GZC_LH) fc None m' (seg_rom bsegs)
      /\ s2' = wz 2147483648
      /\ rw_cells bsegs m' (usp + -256) (lframe w8 w16 w24 w32 b0 fl cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra)
      /\ stk bsegs m' lo (usp + -256)
      /\ rw_cells bsegs m' A (head nxt size inp outp) /\ rw_cells bsegs m' (A + 136) (zs_head ni hv ti no ao to zp1 zp2)
      /\ munch [(usp - 256, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (pregs rr usp gp tp t0 t1 t2 (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
               (wz (A + 104)) (wz ((A + 104) ≫ 3 + SHB)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZC_LS) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP Hao MI.
  unfold GZC_LS, GZC_LH, gc_frame, gc_frameL in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(usp - 256, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(usp - 256, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  apply (rw_cells_split_CB bsegs _ _ [CB 104 lc; C8 fl; C8 (wz A)] 32 _
           [C8 cs11; C8 cs10; C8 cs9; C8 cs8; C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra]
           [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  apply (rw_cells_split_CB bsegs _ _ [] 104 _ _ [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  (* B: sd s6,40; sd s5,48; sd s4,72; add s10,s0,168; srl a0,s10,3; add s11,a0,s2; lb a0,0(s11); and a2,s10,7;
     bnez a0 *)
  do 3 lstep. do 6 zstep. first [if_lit | br K0].
  (* B: li a0,0; add a3,s0,160; add s7,s0,8; add a4,s0,76; add a5,s0,28; add a6,s0,56; lui s4; lw a1,0(s10);
     add a2,a2,3 *)
  do 7 zstep. zstep. rewrite ?sx32_wz by lia. zstep.
  (* B: sd a2,16; sd s3,80; and a2,s3,7; addw s4; mv s9,a3; srl s6,a3,3; srl s0,s7,3; srl a3,a4,3; sd a4,144;
     and a4,a4,7; srl s5,a5,3; sd a5,128; and a5,a5,7; add a2,a2,3; sd a2,8; sd a6,64 *)
  lstep. lstep. do 6 zstep. lstep. do 2 zstep. lstep. do 2 zstep. lstep. lstep.
  (* B: srl a2,a6,3; add s6,s6,s2; add s0,s0,s2; add a3,a3,s2; sd a3,136; add a4,a4,3; sd a4,32; add s5,s5,s2;
     add a5,a5,3; sd a5,24; mv a3,s2; sd s4,120; add s2,s4,1; mv s4,a3; add a2,a2,a3; sd a2,56; sd s10,96;
     sd s11,88 *)
  do 4 zstep. lstep. zstep. lstep. do 2 zstep. lstep. zstep. lstep. do 3 zstep. lstep. lstep. lstep.
  apply evt_done. do 13 eexists. split; [reflexivity|].
  split; [first [reflexivity | vm_compute; reflexivity]|].
  split; [exact FR|]. split; [exact ST|]. split; [exact GH|]. split; [exact ZP|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** The compressing loop's registers (B): s0 = x.next's shadow, s1 = strm, s2 = 2^31, s4 = the shadow base, s5 =
    fd's shadow, s6 = next_out's shadow, s7 = &x.next, s9 = &next_out; s3 ([x0]: &size, the write-out's next_out)
    and s8 / s10 / s11 ([x9] / [x10] / [x11]) by the place: [mregs] (the loop: flush, &avail_out and its shadow) or
    [iregs] (the inner write loop: errno's shadow, x.next, &errno, s3 = next_out).  The parameter list is A's. *)
Local Notation lregs rr usp gp tp t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x9 x10 x11 t3 t4 t5 t6 :=
  (mkR rr (wz (usp + -256)) gp tp t0 t1 t2 (wz ((A + 8) ≫ 3 + SHB)) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz 2147483648) x0 (wz SHB) (wz ((A + 28) ≫ 3 + SHB)) (wz ((A + 160) ≫ 3 + SHB))
       (wz (A + 8)) x9 (wz (A + 160)) x10 x11 t3 t4 t5 t6).
Local Notation mregs rr usp gp tp t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6 :=
  (lregs rr usp gp tp t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 (wz fl) (wz (A + 168)) (wz ((A + 168) ≫ 3 + SHB))
         t3 t4 t5 t6).
Local Notation iregs rr usp gp tp t0 t1 t2 no nx a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  (lregs rr usp gp tp t0 t1 t2 (wz no) a0 a1 a2 a3 a4 a5 a6 a7 (wz (788878 + SHB)) (wz nx) (wz 6311028)
         t3 t4 t5 t6).

(** The loop's head, avail_out = 0: to the write-out at [GZC_WO]. *)
Lemma gc_w9a : forall (usp fl : Z) (rr gp tp t0 t1 t2 x0 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv bsegs m ->
  evt bsegs (fun ms' => ms' = MS (mregs rr usp gp tp t0 t1 t2 x0 a0 (wz 0) a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6)
                              F (wz GZC_WO) fc None m (seg_rom bsegs))
    (MS (mregs rr usp gp tp t0 t1 t2 x0 a0 (wz 0) a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6) F (wz GZC_LH) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros MI. unfold GZC_LH, GZC_WO.
  zstep. first [if_lit | br K0].
  apply evt_done. reflexivity.
Qed.

(** The loop's head, avail_out <> 0, flush = Z_NO_FLUSH: to the compression at [GZC_CS]. *)
Lemma gc_w9b : forall (usp ao fl : Z) (rr gp tp t0 t1 t2 x0 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  0 < ao < 2 ^ 31 -> fl = 0 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' : word,
      ms' = MS (mregs rr usp gp tp t0 t1 t2 x0 a0 a1' a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6) F (wz GZC_CS) fc None m
               (seg_rom bsegs))
    (MS (mregs rr usp gp tp t0 t1 t2 x0 a0 (wz ao) a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6) F (wz GZC_LH) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros Hao Hfl0 MI. subst fl. unfold GZC_LH, GZC_CS in *.
  zstep. brf K0; [exfalso; clear - K0 Hao; Z.div_mod_to_equations; lia|].
  zstep. first [if_lit | br K1].
  apply evt_done. eexists. reflexivity.
Qed.

(** The loop's head, avail_out <> 0, flush neither Z_NO_FLUSH nor Z_FINISH: to the write-out at [GZC_WO]. *)
Lemma gc_w9c : forall (usp ao fl : Z) (rr gp tp t0 t1 t2 x0 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  0 < ao < 2 ^ 31 -> 0 < fl <= 5 -> fl <> 4 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' : word,
      ms' = MS (mregs rr usp gp tp t0 t1 t2 x0 a0 a1' a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6) F (wz GZC_WO) fc None m
               (seg_rom bsegs))
    (MS (mregs rr usp gp tp t0 t1 t2 x0 a0 (wz ao) a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6) F (wz GZC_LH) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros Hao Hfl Hf4 MI. unfold GZC_LH, GZC_WO in *.
  zstep. brf K0; [exfalso; clear - K0 Hao; Z.div_mod_to_equations; lia|].
  zstep. brf K1; [exfalso; clear - K1 Hfl; Z.div_mod_to_equations; lia|].
  do 2 zstep. brf K2; [| exfalso; apply Hf4; clear - K2 Hfl; Z.div_mod_to_equations; lia].
  apply evt_done. eexists. reflexivity.
Qed.

(** The loop's head, avail_out <> 0, flush = Z_FINISH, ret <> Z_STREAM_END: to the compression at [GZC_CS]. *)
Lemma gc_w9d : forall (usp ao ret fl : Z) (rr gp tp t0 t1 t2 x0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  0 < ao < 2 ^ 31 -> - 2 ^ 31 <= ret < 2 ^ 31 -> ret <> 1 -> fl = 4 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' : word,
      ms' = MS (mregs rr usp gp tp t0 t1 t2 x0 (wz ret) a1' a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6) F (wz GZC_CS) fc None m
               (seg_rom bsegs))
    (MS (mregs rr usp gp tp t0 t1 t2 x0 (wz ret) (wz ao) a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6) F (wz GZC_LH) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros Hao Hr Hr1 Hfl4 MI. subst fl. unfold GZC_LH, GZC_CS in *.
  zstep. brf K0; [exfalso; clear - K0 Hao; Z.div_mod_to_equations; lia|].
  zstep. first [if_lit | br K1].
  do 2 zstep. first [if_lit | br K2].
  do 2 zstep. brf K3; [| exfalso; apply Hr1; clear - K3 Hr; Z.div_mod_to_equations; lia].
  apply evt_done. eexists. reflexivity.
Qed.

(** The loop's head, avail_out <> 0, flush = Z_FINISH, ret = Z_STREAM_END: to the write-out at [GZC_WO]. *)
Lemma gc_w9e : forall (usp ao fl : Z) (rr gp tp t0 t1 t2 x0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  0 < ao < 2 ^ 31 -> fl = 4 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' : word,
      ms' = MS (mregs rr usp gp tp t0 t1 t2 x0 (wz 1) a1' a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6) F (wz GZC_WO) fc None m
               (seg_rom bsegs))
    (MS (mregs rr usp gp tp t0 t1 t2 x0 (wz 1) (wz ao) a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6) F (wz GZC_LH) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros Hao Hfl4 MI. subst fl. unfold GZC_LH, GZC_WO in *.
  zstep. brf K0; [exfalso; clear - K0 Hao; Z.div_mod_to_equations; lia|].
  zstep. first [if_lit | br K1].
  do 2 zstep. first [if_lit | br K2].
  do 2 zstep. first [if_lit | br K3].
  apply evt_done. eexists. reflexivity.
Qed.

(** The write-out, x.next < next_out: __errno_location, its granule end stored; to the inner write loop's head at
    [GZC_IW] with s0 = next_out, s10 = x.next. *)
Lemma gc_w10w : forall (Σ : rts RT) (lo size inp outp ni hv no ao nx fl : Z) (usp : Z) (b48 : list byte)
    (w0 w8 w16 w24 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra rr gp tp t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7
     t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -256) (lframe w0 w8 w16 w24 b48 (wz fl) cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -256) -> lo <= usp - 256 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (head nx size inp outp) -> rw_cells bsegs m (A + 136) (zs_head ni hv ti no ao to zp1 zp2) ->
  tp = wz TP_A -> 0 <= nx < no -> no < 2 ^ 63 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (b48' : list byte) (a0' a1' : word),
      ms' = MS (iregs (wz 634132) usp gp tp t0 t1 t2 no nx a0' a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GZC_IW) fc
               None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -256)
           (lframe w0 w8 w16 w24 b48' (wz fl) cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra)
      /\ stk bsegs m' lo (usp + -256)
      /\ rw_cells bsegs m' A (head nx size inp outp) /\ rw_cells bsegs m' (A + 136) (zs_head ni hv ti no ao to zp1 zp2)
      /\ munch [(usp - 256, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (mregs rr usp gp tp t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6) F (wz GZC_WO) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP Htp Hnx Hno MI.
  subst tp. unfold TP_A in *.
  unfold GZC_WO, GZC_IW, gc_frameL in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(usp - 256, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(usp - 256, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  do 2 zstep. first [if_lit | br K0].
  do 2 zstep. first [if_lit | br K1].
  do 3 zstep. brf K2; [exfalso; clear - K2 Hnx Hno; Z.div_mod_to_equations; lia|].
  (* __errno_location (B 0xb7fb8): jal, mv a0,tp, add a0,a0,-164, ret *)
  zstep. do 3 zstep.
  (* B (UBSan): beqz a0 (null); mv s11,a0; and a0,a0,3; bnez a0 (alignment): literals; then the head's
     srl s8,s11,3; add s8,s8,s4 (B stores no granule end; A's sd a0,48(sp) is gone) *)
  zstep. first [if_lit | ubr Ke0]. zstep. zstep. zstep. first [if_lit | ubr Ke1].
  do 2 zstep.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact ST|]. split; [exact GH|]. split; [exact ZP|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** The write-out, x.next >= next_out: to the buffer test at [GZC_BT]. *)
Lemma gc_w10d : forall (Σ : rts RT) (size inp outp ni hv no ao nx fl : Z) (usp : Z)
    (rr gp tp t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nx size inp outp) -> rw_cells bsegs m (A + 136) (zs_head ni hv ti no ao to zp1 zp2) ->
  0 <= no <= nx -> nx < 2 ^ 63 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists x0' a0' x10' : word,
      ms' = MS (lregs rr usp gp tp t0 t1 t2 x0' a0' a1 a2 a3 a4 a5 a6 a7 (wz fl) x10' (wz ((A + 168) ≫ 3 + SHB))
                      t3 t4 t5 t6) F (wz GZC_BT) fc None m (seg_rom bsegs))
    (MS (mregs rr usp gp tp t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6) F (wz GZC_WO) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH ZP Hnx Hno MI.
  unfold GZC_WO, GZC_BT in *. unfold gz_head in GH. unfold zs_head in ZP.
  do 2 zstep. first [if_lit | br K0].
  do 2 zstep. first [if_lit | br K1].
  do 3 zstep. brf K2; [| exfalso; clear - K2 Hnx Hno; Z.div_mod_to_equations; lia].
  apply evt_done. do 3 eexists. reflexivity.
Qed.

(** The inner write loop's head: errno = 0 (its own lemma, as [gc_w4e]); to the again store at [GZC_IA]. *)
Lemma gc_w11e : forall (Σ : rts RT) (lo no nx : Z) (usp : Z) (ev : word)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  rw_cells bsegs m (TP_A - 164) [C4 ev] -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a0' : word),
      ms' = MS (iregs rr usp gp tp t0 t1 t2 no nx a0' a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GZC_IA) fc None m'
               (seg_rom bsegs)
      /\ rw_cells bsegs m' (TP_A - 164) [C4 (wz 0)]
      /\ munch [(TP_A - 164, TP_A - 160)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (iregs rr usp gp tp t0 t1 t2 no nx a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GZC_IW) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW ER MI.
  change (TP_A - 164) with 6311028 in *. change (TP_A - 160) with 6311032 in *.
  unfold GZC_IW, GZC_IA in *.
  pose proof (munch_refl [(6311028, 6311032)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(6311028, 6311032)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [intros x Hx; right; left; apply gc_errA_static; lia | apply wclient_nil]).
  do 2 zstep. first [if_lit | br K0].
  ls.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact ER|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** From [GZC_IA]: again = 0, put = min(next_out - x.next, 2^30); to write(fd, x.next, put), its return at
    [GZC_IR]. *)
Lemma gc_w11 : forall (Σ : rts RT) (lo nx size inp outp ni hv no ao fl : Z) (usp : Z) (b48 : list byte)
    (w0 w8 w16 w24 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
     t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -256) (lframe w0 w8 w16 w24 b48 (wz fl) cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  lo <= usp - 256 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (head nx size inp outp) -> rw_cells bsegs m (A + 136) (zs_head ni hv ti no ao to zp1 zp2) ->
  0 <= nx < no -> no < 2 ^ 63 -> - 2 ^ 31 <= fd < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (t0' t1' t2' t3' t4' t5' t6' : word),
      ms' = MS (iregs (wz GZC_IR) usp gp tp t0' t1' t2' no nx (wz fd) (wz nx) (wz (Z.min (no - nx) (2 ^ 30)))
                      a3 a4 a5 a6 a7 t3' t4' t5' t6') F (wz GZC_WR) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -256)
           (lframe w0 w8 w16 w24 b48 (wz fl) cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra)
      /\ rw_cells bsegs m' A (head0 nx size inp outp) /\ rw_cells bsegs m' (A + 136) (zs_head ni hv ti no ao to zp1 zp2)
      /\ munch [(A + 76, A + 80)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (iregs rr usp gp tp t0 t1 t2 no nx a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GZC_IA) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR LO SPH LOS HAlo GH ZP Hnx Hno Hfd MI.
  assert (L12 : (12 <= length pad0)%nat) by (eapply gz_head_pad0_len; exact GH).
  unfold GZC_IA, GZC_IR, GZC_WR, gc_frameL in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(A + 76, A + 80)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A + 76, A + 80)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  do 3 zstep. first [if_lit | br K1].
  do 3 zstep. ls.
  zstep.
  destruct (Z.ltb_spec (no - nx) (2 ^ 30)) as [Hlt|Hge].
  - brf K2; [| exfalso; rewrite gc_signed64 in K2 by lia; clear - K2 Hnx Hno Hlt; lia].
    do 2 zstep. first [if_lit | br K3].
    zstep. zstep. rewrite sx32_wz by lia. do 4 zstep.
    rewrite ?(Z.mod_small (no + - nx) 4294967296) by lia.
    apply evt_done. do 8 eexists.
    split; [rewrite Z.min_l by lia; reflexivity|].
    split; [exact FR|].
    split; [apply head_again_set; [exact L12| exact GH]|]. split; [exact ZP|].
    split; [exact MU|]. split; [exact WM| exact MI].
  - brf K2; [exfalso; rewrite gc_signed64 in K2 by lia; clear - K2 Hnx Hno Hge; lia|].
    zstep.
    do 2 zstep. first [if_lit | br K3].
    zstep. zstep. rewrite sx32_wz by lia. do 4 zstep.
    apply evt_done. do 8 eexists.
    split; [rewrite Z.min_r by lia; first [reflexivity | f_equal; vm_compute; reflexivity]|].
    split; [exact FR|].
    split; [apply head_again_set; [exact L12| exact GH]|]. split; [exact ZP|].
    split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** The inner write returned [pt] (all of put): x.next += pt; more to write: back to [GZC_IW]. *)
Lemma gc_w12l : forall (Σ : rts RT) (lo nx size inp outp ni hv no ao pt fl : Z) (usp : Z) (b0 : list byte)
    (w8 w16 w24 w32 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra : word)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  (* B reads 2^31 - 1 from the frame (ld a2,120(sp)) *)
  rw_cells bsegs m (usp + -256) (lframe w8 w16 w24 w32 b0 (wz fl) cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  rw_cells bsegs m A (head nx size inp outp) -> rw_cells bsegs m (A + 136) (zs_head ni hv ti no ao to zp1 zp2) ->
  0 < nx -> 0 < pt -> nx + pt < no -> no < 2 ^ 63 -> pt < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a0' a1' a2' : word),
      ms' = MS (iregs rr usp gp tp t0 t1 t2 no (nx + pt) a0' a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GZC_IW) fc None
               m' (seg_rom bsegs)
      /\ rw_cells bsegs m' A (head (nx + pt) size inp outp)
      /\ rw_cells bsegs m' (A + 136) (zs_head ni hv ti no ao to zp1 zp2)
      /\ munch [(A, A + 136)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (iregs rr usp gp tp t0 t1 t2 no nx (wz pt) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GZC_IR) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR GH ZP Hnx Hpt Hlt Hno Hp31 MI.
  unfold GZC_IR, GZC_IW, gc_frameL in *. unfold gz_head in GH |- *. unfold zs_head in ZP |- *.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  do 2 zstep. brf K0; [exfalso; rewrite gc_lsign31 in K0 by lia; vm_compute in K0; congruence|].
  do 2 zstep. first [if_lit | br K1].
  (* B: ld a1,0(s7); ld a2,120(sp); and s10,a0,a2; add s10,s10,a1 *)
  do 4 zstep. rewrite ?gc_land31 by lia. try replace (pt + nx) with (nx + pt) by lia.
  (* B (UBSan): bltu s10,a1; snez a0,a1; seqz a1,s10; xor a0,a0,a1; beqz a0 (x.next + pt wraps or is null) *)
  zstep. ubr Kp1. do 4 zstep. ubr Kp2.
  (* B: lbu a0,0(s0); bnez a0 (x.next's shadow again); sd s10,0(s7) *)
  do 2 zstep. first [if_lit | br K5].
  ls.
  do 2 zstep. first [if_lit | br K2].
  do 2 zstep. brf K3; [| exfalso; clear - K3 Hnx Hpt Hlt Hno; Z.div_mod_to_equations; lia].
  (* B: the head's srl s8,s11,3; add s8,s8,s4 (to GZC_IW) *)
  do 2 zstep.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [exact GH|]. split; [exact ZP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** The inner write returned [pt]: x.next += pt; all written: to the buffer test at [GZC_BT]. *)
Lemma gc_w12d : forall (Σ : rts RT) (lo nx size inp outp ni hv no ao pt fl : Z) (usp : Z) (b0 : list byte)
    (w8 w16 w24 w32 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra : word)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -256) (lframe w8 w16 w24 w32 b0 (wz fl) cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  rw_cells bsegs m A (head nx size inp outp) -> rw_cells bsegs m (A + 136) (zs_head ni hv ti no ao to zp1 zp2) ->
  0 < nx -> 0 < pt -> 0 <= no <= nx + pt -> nx + pt < 2 ^ 63 -> pt < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a0' a1' a2' : word),
      ms' = MS (iregs rr usp gp tp t0 t1 t2 no (nx + pt) a0' a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GZC_BT) fc None
               m' (seg_rom bsegs)
      /\ rw_cells bsegs m' A (head (nx + pt) size inp outp)
      /\ rw_cells bsegs m' (A + 136) (zs_head ni hv ti no ao to zp1 zp2)
      /\ munch [(A, A + 136)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (iregs rr usp gp tp t0 t1 t2 no nx (wz pt) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GZC_IR) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR GH ZP Hnx Hpt Hge Hno Hp31 MI.
  unfold GZC_IR, GZC_BT, gc_frameL in *. unfold gz_head in GH |- *. unfold zs_head in ZP |- *.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  do 2 zstep. brf K0; [exfalso; rewrite gc_lsign31 in K0 by lia; vm_compute in K0; congruence|].
  do 2 zstep. first [if_lit | br K1].
  (* B: ld a1,0(s7); ld a2,120(sp); and s10,a0,a2; add s10,s10,a1; UBSan sum check; lbu; bnez; sd s10,0(s7) *)
  do 4 zstep. rewrite ?gc_land31 by lia. try replace (pt + nx) with (nx + pt) by lia.
  zstep. ubr Kp1. do 4 zstep. ubr Kp2.
  do 2 zstep. first [if_lit | br K5].
  ls.
  do 2 zstep. first [if_lit | br K2].
  do 2 zstep. brf K3; [exfalso; clear - K3 Hnx Hpt Hge Hno; Z.div_mod_to_equations; lia|].
  zstep.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [exact GH|]. split; [exact ZP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** The buffer test, avail_out <> 0: s9 / s10 / s11 back from the frame; to the compression at [GZC_CS]. *)
Lemma gc_w13n : forall (Σ : rts RT) (nx size inp outp ni hv no ao fl : Z) (usp : Z) (b48 : list byte)
    (w0 w8 w16 w24 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra rr gp tp t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7
     x9 x10 x11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -256) (lframe w0 w8 w16 w24 b48 (wz fl) cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  rw_cells bsegs m A (head nx size inp outp) -> rw_cells bsegs m (A + 136) (zs_head ni hv ti no ao to zp1 zp2) ->
  0 < ao < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a0' : word,
      ms' = MS (mregs rr usp gp tp t0 t1 t2 x0 a0' a1 a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6) F (wz GZC_CS) fc None m
               (seg_rom bsegs))
    (MS (lregs rr usp gp tp t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x9 x10 x11 t3 t4 t5 t6) F (wz GZC_BT) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN FR GH ZP Hao MI.
  unfold GZC_BT, GZC_CS, gc_frameL in *. unfold gz_head in GH. unfold zs_head in ZP.
  do 3 zstep. first [if_lit | br K0].
  do 2 zstep. rewrite ?sx32_wz by lia. do 2 zstep.
  brf K1; [| exfalso; clear - K1 Hao; Z.div_mod_to_equations; lia].
  apply evt_done. eexists. reflexivity.
Qed.

(** The buffer test, avail_out = 0: avail_out = size, next_out = out, x.next = out; to the compression at
    [GZC_CS]. *)
Lemma gc_w13r : forall (Σ : rts RT) (lo nx size inp outp ni hv no fl : Z) (usp : Z) (b48 : list byte)
    (w0 w8 w16 w24 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra rr gp tp t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7
     x9 x10 x11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -256) (lframe w0 w8 w16 w24 b48 (wz fl) cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  rw_cells bsegs m A (head nx size inp outp) -> rw_cells bsegs m (A + 136) (zs_head ni hv ti no 0 to zp1 zp2) ->
  lo <= usp - 256 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  0 <= size < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a0' a1' : word),
      ms' = MS (mregs rr usp gp tp t0 t1 t2 x0 a0' a1' a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6) F (wz GZC_CS) fc None m'
               (seg_rom bsegs)
      /\ rw_cells bsegs m' A (head outp size inp outp)
      /\ rw_cells bsegs m' (A + 136) (zs_head ni hv ti outp size to zp1 zp2)
      /\ munch [(A, A + 176)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (lregs rr usp gp tp t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x9 x10 x11 t3 t4 t5 t6) F (wz GZC_BT) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR GH ZP LO SPH LOS HAlo Hsz MI.
  unfold GZC_BT, GZC_CS, gc_frameL in *. unfold gz_head in GH |- *. unfold zs_head in ZP |- *.
  pose proof (munch_refl [(A, A + 176)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 176)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  do 3 zstep. first [if_lit | br K0].
  do 2 zstep. rewrite ?sx32_wz by lia. do 2 zstep. first [if_lit | br K1].
  do 3 zstep. first [if_lit | br K2].
  do 3 zstep. rewrite ?sx32_wz by lia. zstep. first [if_lit | br K3].
  ls.
  do 3 zstep. first [if_lit | br K4].
  do 2 zstep. first [if_lit | br K5].
  do 2 zstep. ls.
  do 2 zstep. first [if_lit | br K6].
  ls.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [exact GH|]. split; [exact ZP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** The compression: have = avail_out; to deflate(strm, flush), its return at [GZC_DF]. *)
Lemma gc_w14 : forall (Σ : rts RT) (ni hv no ao fl : Z) (usp : Z)
    (rr gp tp t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (A + 136) (zs_head ni hv ti no ao to zp1 zp2) ->
  0 <= ao < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists t0' t1' t2' t3' t4' t5' t6' : word,
      ms' = MS (mregs (wz GZC_DF) usp gp tp t0' t1' t2' (wz ao) (wz (A + 136)) (wz fl) a2 a3 a4 a5 a6 a7 fl
                      t3' t4' t5' t6')
               F (wz GZC_DFP) fc None m (seg_rom bsegs))
    (MS (mregs rr usp gp tp t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6) F (wz GZC_CS) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN ZP Hao MI.
  unfold GZC_CS, GZC_DF, GZC_DFP in *. unfold zs_head in ZP.
  do 2 zstep. first [if_lit | br K0].
  zstep. rewrite ?sx32_wz by lia. do 3 zstep.
  apply evt_done. do 7 eexists. reflexivity.
Qed.

(** deflate returned [rc] (not Z_STREAM_ERROR) with avail_out' <> have: back to the loop's head. *)
Lemma gc_w15l : forall (Σ : rts RT) (ni hv no ao rc hv0 fl : Z) (usp : Z)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (A + 136) (zs_head ni hv ti no ao to zp1 zp2) ->
  0 <= ao < 2 ^ 31 -> 0 <= hv0 < 2 ^ 31 -> ao <> hv0 -> - 2 ^ 31 <= rc < 2 ^ 31 -> rc <> -2 -> mem_inv bsegs m ->
  evt bsegs (fun ms' =>
      ms' = MS (mregs rr usp gp tp t0 t1 t2 (wz hv0) (wz rc) (wz ao) a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6)
               F (wz GZC_LH) fc None m (seg_rom bsegs))
    (MS (mregs rr usp gp tp t0 t1 t2 (wz hv0) (wz rc) a1 a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6) F (wz GZC_DF) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN ZP Hao Hhv Hne Hrc Hrc2 MI.
  unfold GZC_DF, GZC_LH in *. unfold zs_head in ZP.
  do 2 zstep. brf K0; [exfalso; apply Hrc2; clear - K0 Hrc; Z.div_mod_to_equations; lia|].
  do 2 zstep. first [if_lit | br K1].
  zstep. rewrite ?sx32_wz by lia. zstep.
  brf K2; [| exfalso; apply Hne; clear - K2 Hao Hhv; Z.div_mod_to_equations; lia].
  apply evt_done. reflexivity.
Qed.

(** deflate returned [rc] with avail_out' = have: to the loop's exit at [GZC_EX]. *)
Lemma gc_w15e : forall (Σ : rts RT) (ni hv no ao rc fl : Z) (usp : Z)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (A + 136) (zs_head ni hv ti no ao to zp1 zp2) ->
  0 <= ao < 2 ^ 31 -> - 2 ^ 31 <= rc < 2 ^ 31 -> rc <> -2 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' : word,
      ms' = MS (mregs rr usp gp tp t0 t1 t2 (wz ao) (wz rc) a1' a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6)
               F (wz GZC_EX) fc None m (seg_rom bsegs))
    (MS (mregs rr usp gp tp t0 t1 t2 (wz ao) (wz rc) a1 a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6) F (wz GZC_DF) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN ZP Hao Hrc Hrc2 MI.
  unfold GZC_DF, GZC_EX in *. unfold zs_head in ZP.
  do 2 zstep. brf K0; [exfalso; apply Hrc2; clear - K0 Hrc; Z.div_mod_to_equations; lia|].
  do 2 zstep. first [if_lit | br K1].
  zstep. rewrite ?sx32_wz by lia. zstep.
  brf K2; [exfalso; clear - K2 Hao; Z.div_mod_to_equations; lia|].
  zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** The loop's exit, flush <> Z_FINISH: return 0. *)
Lemma gc_w16n : forall (lo fl : Z) (usp : Z) (b48 : list byte)
    (w0 w8 w16 w24 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra rr gp tp t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7
     t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells bsegs m (usp + -256) (lframe w0 w8 w16 w24 b48 (wz fl) cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -256) -> lo <= usp - 256 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo ->
  0 <= fl <= 5 -> fl <> 4 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' a2' t0' t1' t2' t3' t4' t5' t6' : word,
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz 0) a1' a2' a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 cs11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m (seg_rom bsegs)
      /\ stk bsegs m lo usp)
    (MS (mregs rr usp gp tp t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 fl t3 t4 t5 t6) F (wz GZC_EX) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros FR ST LO SPH LOS Hfl Hf4 MI.
  unfold GZC_EX, gc_frameL in *.
  do 3 zstep. brf K0; [| exfalso; apply Hf4; clear - K0 Hfl; Z.div_mod_to_equations; lia].
  do 17 zstep. release_frame FR ST usp.
  apply evt_done. do 9 eexists. split; [reflexivity| exact ST].
Qed.

(** The loop's exit, flush = Z_FINISH: reset = 1, return 0. *)
Lemma gc_w16f : forall (Σ : rts RT) (lo nx size inp outp : Z) (usp : Z) (b48 : list byte)
    (w0 w8 w16 w24 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra rr gp tp t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7
     t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -256) (lframe w0 w8 w16 w24 b48 (wz 4) cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -256) -> lo <= usp - 256 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (head nx size inp outp) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a1' a2' t0' t1' t2' t3' t4' t5' t6' : word),
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz 0) a1' a2' a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 cs11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m' (seg_rom bsegs)
      /\ stk bsegs m' lo usp
      /\ rw_cells bsegs m' A (gz_head have nx pos mode fd path size want inp outp direct how start eof past level
                                       strategy 1 skip seek err msg pad0 pad1)
      /\ munch [(A, A + 136)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (mregs rr usp gp tp t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 4 t3 t4 t5 t6) F (wz GZC_EX) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH MI.
  unfold GZC_EX, gc_frameL in *. unfold gz_head in GH |- *.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  do 3 zstep. first [if_lit | br K0].
  do 3 zstep. first [if_lit | br K1].
  do 2 zstep. ls.
  do 17 zstep. release_frame FR ST usp.
  apply evt_done. do 10 eexists. split; [reflexivity|].
  split; [exact ST|]. split; [exact GH|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

End Walks.
