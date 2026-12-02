(* SPDX-License-Identifier: MIT *)
(** * GzBS.PGzloadBW — gz_load's walks on gzio's both image (zlib 1.4)

    gz_load (0x8d1bc, a 128-byte frame: three spill words at sp + 0 / 8 / 16, then s11 down to s0 and ra), on an
    empty file:
    - [gldB_wtoread]: the frame; the state's alignment check (UBSan); [again = 0] after its shadow check (the state
      is a live chunk: shadow 0); errno's cell from __errno_location, its NULL and alignment checks (UBSan) and
      its shadow check (client static data: shadow 0), errno = 0; [have]'s alignment check (UBSan) and shadow
      check (its granule's shadow byte [bsh]: 0, or a count above [have]'s last byte, which the slow path
      accepts), [*have = 0]; the loop's [have] reload, the wrap / NULL check on [buf + *have] (UBSan), the clamp to
      2^30, the fd's shadow check and load, to read(fd, buf, min(len, 2^30)) through the read interceptor, its
      return at [GLD_RD];
    - [gldB_wafter]: that read returned 0: [eof = 1]; the saved registers back, 0. *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzHead14.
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

(* UBSan's NULL check of a pointer sum ([snez] / [seqz], [xor]ed), as projects/zlib/gzio_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/GzU/URAvail.v closes it *)
Local Ltac ucmpB K :=
  exfalso; revert K;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  simpl; intros K; first [discriminate K | lia].

Definition GLD : Z := 0x8d17c.
Definition GLD_RD : Z := 0x8d2a0.

(** A 4-aligned cell's last byte is 3 past the cell's offset in its granule. *)
Lemma gld_m8 : forall H : Z, H mod 4 = 0 -> (H + 3) mod 8 = H mod 8 + 3.
Proof.
  intros H H4.
  assert (E : H = 4 * (H / 4)) by (pose proof (Z.div_mod H 4 ltac:(lia)); lia).
  destruct (Z.even (H / 4)) eqn:EV.
  - apply Z.even_spec in EV as [k Ek]. rewrite E, Ek.
    replace (4 * (2 * k) + 3) with (3 + k * 8) by lia. replace (4 * (2 * k)) with (0 + k * 8) by lia.
    rewrite !Z.mod_add by lia. reflexivity.
  - assert (OD : Z.odd (H / 4) = true) by (rewrite <- Z.negb_even, EV; reflexivity).
    apply Z.odd_spec in OD as [k Ek]. rewrite E, Ek.
    replace (4 * (2 * k + 1) + 3) with (7 + k * 8) by lia. replace (4 * (2 * k + 1)) with (4 + k * 8) by lia.
    rewrite !Z.mod_add by lia. reflexivity.
Qed.

(** B/R_isPoisoned's [sxb_small] (a copy: that file's import cone is the runtime's). *)
Lemma gld_sxb_small : forall b : byte, bv_unsigned b < 128 -> sxb b = Z_to_bv 64 (bv_unsigned b).
Proof.
  intros b Hb. unfold sxb. f_equal. pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn [Z.of_N] in R.
  unfold bv_signed, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  cbn -[bv_unsigned Z.modulo Z.add Z.sub Z.ltb Z.mul]. change (2 ^ 8 / 2) with 128. change (2 ^ 8) with 256.
  rewrite Z.mod_small; lia.
Qed.

(** 1.4: errno's cell (tp - 164 at [tp = TP_A]) is client static data, its shadow byte is 0 (as in the ASan proof, from
    GzB/PGzavailB, where the inlined gz_load cleared it). *)
Lemma errA_static : forall x, 6311024 <= x < 6311032 -> client_static x.
Proof.
  intros x Hx. split.
  - exists 0x6043d0, 0x6265f8. split; [do 3 right; left; reflexivity| lia].
  - intros (lo & hi & Hin & Hlh). unfold RT_STATIC in Hin.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
Qed.

Lemma shz_err : forall (RT : rt_sig), art_facts RT -> forall (Σ : rts RT) (m : mem) (E : Z) (a : word),
  ART RT Σ m -> E = 6311028 -> a = wz (Z.shiftr E 3 + SHB) -> ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 0].
Proof.
  intros RT AF Σ m E a HA -> Ha.
  assert (AC : acc bsegs m 6311024 8).
  { apply (af_acc_static RT AF Σ m 6311024 8 HA); [lia|]. intros i Hi. split; [apply errA_static; lia| lia]. }
  pose proof (zsh_of_acc m 6311024 1 ltac:(reflexivity) ltac:(lia) ltac:(lia) AC) as ZS.
  exact (shz_rdS bsegs m 6311024 1 6311028 a ZS ltac:(reflexivity) ltac:(lia) ltac:(cbn; lia) Ha).
Qed.

Lemma shz_err2 : forall (RT : rt_sig), art_facts RT -> forall (Σ : rts RT) (m : mem),
  ART RT Σ m -> ov_read_bytes bsegs m (wz (788878 + SHB)) 1 = Some [Z_to_bv 8 0].
Proof.
  intros RT AF Σ m HA. apply (shz_err RT AF Σ m 6311028 _ HA eq_refl). reflexivity.
Qed.

(** errno's shadow byte, in either form the stepper leaves its address in. *)
Local Ltac solve_load_err :=
  match goal with
  | |- context [ov_read_bytes bsegs ?m (Z_to_bv 64 (788878 + SHB)) 1] =>
      first
      [ match goal with
        | AF : art_facts ?RT, AM : forall m', munch ?W ?m0 m' -> wmono bsegs ?m0 m' -> ART ?RT ?Σ m', MU : munch ?W ?m0 m, WM : wmono bsegs ?m0 m |- _ =>
            rewrite (shz_err2 RT AF Σ m (AM m MU WM))
        | AF : art_facts ?RT, HA : ART ?RT ?Σ m |- _ =>
            rewrite (shz_err2 RT AF Σ m HA)
        end ]
  | |- context [ov_read_bytes bsegs ?m (Z_to_bv 64 (Z.shiftr 6311028 3 + SHB)) 1] =>
      first
      [ match goal with
        | AF : art_facts ?RT, AM : forall m', munch ?W ?m0 m' -> wmono bsegs ?m0 m' -> ART ?RT ?Σ m', MU : munch ?W ?m0 m, WM : wmono bsegs ?m0 m |- _ =>
            rewrite (shz_err RT AF Σ m 6311028 _ (AM m MU WM) eq_refl eq_refl)
        | AF : art_facts ?RT, HA : ART ?RT ?Σ m |- _ =>
            rewrite (shz_err RT AF Σ m 6311028 _ HA eq_refl eq_refl)
        end ]
  end; fold_lit_load; load_post.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_err ].

(** gz_load's frame from its sp: the three spill words, s11 down to s0, then ra. *)
Definition gld_frame (b0 b8 b16 : word) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra : word) : list cell :=
  [C8 b0; C8 b8; C8 b16; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Section Walks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A : Z) (have nxt pos mode fd path size want inp outp direct how start past level strategy reset skip seek msg : Z).
Variables (pad0 pad1 : list byte).

Local Notation head eof err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek err msg
           pad0 pad1).
(** 1.4: gz_load stores 0 into [again] (pad0's bytes [8,12)) first. *)
Local Notation head0 eof err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek err msg
           (pad0_ag 0 pad0) pad1).

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.

(** To read(fd, buf, min(len, 2^30)): the frame pushed, [again = 0], errno = 0, [*have = 0]. *)
Lemma gldB_wtoread : forall (Σ : rts RT) (usp lo eof err H Bf len : Z) (j : list byte) (ev : word)
    (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> lo <= usp - 128 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells bsegs m A (head eof err) ->
  rw_cells bsegs m H [CB 4 j] -> H mod 4 = 0 -> usp <= H -> H + 4 <= 2 ^ 47 ->
  (* [have] is stack below the runtime's ceiling: addressable in every memory the runtime accepts
     ([af_acc_stack]); the walk reads its shadow after the stores into the state and errno *)
  (forall m' : mem, ART RT Σ m' -> acc bsegs m' H 4) ->
  tp = wz TP_A -> rw_cells bsegs m (TP_A + -164) [C4 ev] -> TP_A + -160 <= lo ->
  (TP_A + -160 <= A \/ A + 248 <= TP_A + -164) ->
  0 <= len < 2 ^ 31 -> 0 < Bf < 2 ^ 47 -> Bf + len < 2 ^ 47 -> 0 <= fd < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (t0' t1' t2' x9 a3' a4' a5' a6' a7' x18 x19 x20 x21 x22 x24 x25 x26 x27
                                t3' t4' t5' t6' b0 b8 b16 : word),
      ms' = MS (mkR (wz GLD_RD) (wz (usp + -128)) gp tp t0' t1' t2' (wz A) x9 (wz fd) (wz Bf)
                    (wz (Z.min len 1073741824)) a3' a4' a5' a6' a7' x18 x19 x20 x21 x22 (wz SHB) x24 x25 x26 x27
                    t3' t4' t5' t6')
               F (wz e_read) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -128) (gld_frame b0 b8 b16 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)
      /\ stk bsegs m' lo (usp + -128)
      /\ rw_cells bsegs m' A (head0 eof err) /\ rw_cells bsegs m' H [C4 (wz 0)]
      /\ rw_cells bsegs m' (TP_A + -164) [C4 (wz 0)]
      /\ munch [(usp - 128, usp); (H, H + 4); (A, A + 136); (TP_A + -164, TP_A + -160)] m m'
      /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) (wz Bf) (wz len) (wz H) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
       s11 t3 t4 t5 t6 F fc GLD m).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH HC HH4 HHs HHh ACCS ETP ER TP2 TP3 Hlen HBf HBfl Hfd MI.
  destruct CC as (G1 & G2 & _ & _).
  assert (L12 : (12 <= length pad0)%nat) by (eapply gz_head_pad0_len; exact GH).
  subst tp. unfold TP_A in *. change (6311192 + -164) with 6311028 in *. change (6311192 + -160) with 6311032 in *.
  unfold entry_st, GLD, GLD_RD, e_read, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gz_head in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 128, usp); (H, H + 4); (A, A + 136); (6311028, 6311032)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(usp - 128, usp); (H, H + 4); (A, A + 136); (6311028, 6311032)] m m' ->
                 wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|];
        apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|];
        apply wclient_cons; [intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia] |];
        apply wclient_cons; [intros x Hx; right; left; apply errA_static; lia | apply wclient_nil]).
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (E3 : Z.shiftr H 3 = H / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (EL : Z.land H 7 = H mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound H 8 ltac:(lia)) as RB8.
  carve_frame 128%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 128 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  (* the prologue: 13 saves (each branch below is its zstep, then the case split) *)
  do 14 lstep.
  (* mv s0; the state's alignment (UBSan) *)
  zstep. zstep. zstep. ubr Kh.
  (* have, len, buf; the shadow base *)
  zstep. zstep. zstep.
  zstep. zstep. zstep.
  (* again's shadow (the state is a live chunk), again = 0 *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K0].
  lstep.
  (* __errno_location (a leaf: tp - 164), its NULL and alignment checks (UBSan) *)
  zstep. zstep. zstep. zstep.
  zstep. first [if_lit | ubr Ke1].
  zstep. zstep. zstep. first [if_lit | ubr Ke2].
  (* errno's shadow (client static data), have's alignment (UBSan), errno = 0 *)
  zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. lstep. zstep. ubr Kh4.
  (* again's shadow address spilled *)
  lstep.
  (* have's shadow byte, read from the memory reached here (ART holds there: [AM]); its address in the literal form
     (H / 8 + the shadow base) the store tactic keeps apart from the frame and from have (the 1.3.1 walk's form) *)
  lazymatch goal with
  | MU0 : munch _ m ?mc, WM0 : wmono bsegs m ?mc |- _ =>
      destruct (ACCS mc (AM mc MU0 WM0) 3 ltac:(lia)) as (bsh & SHB0 & SHOK);
      assert (SR : ro_cells bsegs mc (H / 8 + 2147450880) [C1 bsh])
  end.
  { replace (shad (H + 3)) with (H / 8 + 2147450880) in SHB0
      by (unfold shad, SHB; pose proof (gld_m8 H HH4); Z.div_mod_to_equations; lia).
    unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact SHB0]. }
  clear SHB0.
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [Hz|Hz]; lia).
  pose proof (bv_unsigned_in_range 8 bsh) as (BR0 & _).
  (* have's shadow: 0, or the slow path's count above have's last byte *)
  zstep. rewrite ?E3. zstep. change SHB with 2147450880. zstep. rewrite (gld_sxb_small bsh) by lia. zstep. zstep.
  brf Kb.
  1: (zstep; zstep; brf Kc;
      [| exfalso; try rewrite EL in Kc; slt_norm Kc; destruct SHOK as [Z0|(Z1 & Z2)]; [lia|];
         rewrite (gld_m8 H HH4) in Z2; lia]).
  (* *have = 0 *)
  all: lstep.
  (* the loop's registers: &fd, have's granule offset + 3, buf != 0, fd's shadow address and offset + 3 *)
  all: zstep; zstep; lstep.
  all: zstep; zstep; zstep; zstep; zstep; lstep.
  (* have's shadow again (the store at have changed no shadow) *)
  all: zstep; rewrite (gld_sxb_small bsh) by lia; zstep.
  all: brf Kb2.
  2,3: (exfalso; lia).
  1: (zstep; zstep; brf Kc2;
      [| exfalso; try rewrite EL in Kc2; slt_norm Kc2; destruct SHOK as [Z0|(Z1 & Z2)]; [lia|];
         rewrite (gld_m8 H HH4) in Z2; lia]).
  (* *have (0), buf + *have and its wrap / NULL checks (UBSan) *)
  all: zstep; zstep; zstep; first [ubr Kw1 | brf Kw1; [exfalso; lia |]].
  all: zstep; zstep; zstep; first [ubr Kw2 | brf Kw2; [ucmpB Kw2 |]].
  (* read's length: len - *have, clamped to 2^30 *)
  all: zstep; zstep; zstep; brf Kd.
  2,4: zstep.
  (* fd's shadow (the state is a live chunk), fd, the call *)
  all: change 2147450880 with SHB.
  all: zstep; zstep; first [if_lit | br Kf].
  all: zstep.
  all: try rewrite sx32_wz by lia.
  all: zstep.
  (* read's arguments: buf + 0, and the length *)
  all: replace (0 + Bf) with Bf by lia.
  all: assert (Esw : bv_swrap 32 (len - bv_unsigned (zx32 (wz 0))) = len)
         by (change (bv_unsigned (zx32 (wz 0))) with 0; unfold bv_swrap, bv_wrap;
             change (bv_half_modulus 32) with 2147483648; change (bv_modulus 32) with 4294967296;
             Z.div_mod_to_equations; lia).
  all: rewrite ?Esw in *.
  all: pose proof (Z.mod_small len 18446744073709551616 ltac:(lia)) as EM.
  all: first [ rewrite (Z.min_l len 1073741824) by lia | rewrite (Z.min_r len 1073741824) by lia ].
  all: apply evt_done; do 26 eexists; split; [reflexivity|].
  all: split; [unfold gld_frame; exact FR|]; split; [exact ST|].
  all: split; [apply head_again_set; [exact L12| exact GH]|]; split; [exact HC|]; split; [eassumption|].
  all: split; [first [exact MU | replace (usp - 128) with (usp + -128) by lia; exact MU]|]; split; [exact WM| exact MI].
Qed.

(** read returned 0: [eof = 1]; the saved registers back, 0. *)
Lemma gldB_wafter : forall (Σ : rts RT) (usp lo eof err : Z) (b0 b8 b16 : word)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp t0 t1 t2 x9 a1 a2 a3 a4 a5 a6 a7
     x18 x19 x20 x21 x22 x24 x25 x26 x27 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -128) (gld_frame b0 b8 b16 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -128) -> lo <= usp - 128 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (head0 eof err) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz 0) a1' a2' a3' a4' a5' a6' a7' cs2 cs3 cs4 cs5 cs6 cs7 cs8
                    cs9 cs10 cs11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m' (seg_rom bsegs)
      /\ munch [(A, A + 136)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo usp
      /\ rw_cells bsegs m' A (head0 1 err))
    (MS (mkR (wz GLD_RD) (wz (usp + -128)) gp tp t0 t1 t2 (wz A) x9 (wz 0) a1 a2 a3 a4 a5 a6 a7
             x18 x19 x20 x21 x22 (wz SHB) x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz GLD_RD) fc None m (seg_rom bsegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH MI.
  unfold GLD_RD, gld_frame in *. unfold gz_head in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  (* sext.w; blez (taken: 0); bltz (not taken) *)
  zstep. zstep. first [if_lit | br K0].
  zstep. first [if_lit | br K1].
  (* eof's shadow (the state is a live chunk), eof = 1 *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K2].
  zstep. zstep. lstep.
  (* to the epilogue: the result, 13 restores, the pop, the return *)
  zstep. zstep.
  do 15 zstep. release_frame FR ST usp.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST|].
  unfold gz_head; exact GH.
Qed.
End Walks.
