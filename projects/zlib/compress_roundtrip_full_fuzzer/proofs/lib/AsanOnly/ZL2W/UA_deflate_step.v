(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ZL2W/UA_deflate_step.v: deflate_step's statements for zlib-compress_roundtrip_full_fuzzer-repro-asan, written by a STATEMENT unit from the frozen plain file U_deflate_step.v (md5                                 ).
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
   Every segment Theorem began as a stub; the owner reviewed, proved and froze the file.
   Owner's review (          ,           ): dsa_s6e's post took the input a1, but the code loads deflate's total_in
   into a1 (       ) before the return; the post now names a1' (the draft's binder, unused before). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_piece Core.ZL2W.U_run_init Core.ZL2W.U_inflate_call
  Core.ZL2W.U_cells_conv Core.ZL2W.U_deflate_step Asan.ZL2W.UA_run_end Core.ZL2W.UU_rt_cur Asan.ZL2W.UA_rt_u16
  AsanOnly.ZL2W.UA_run_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageA.rta_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac solve_load_shzB :=
  match goal with
  | |- context [ov_read_bytes psegs ?m (Z_to_bv 64 (Z.shiftr ?E 3 + SHB)) 1] =>
    match goal with
    | ZS : bytes_at psegs m (?S / 8 + 2147450880) ?L |- _ =>
      rewrite (shz_rdL psegs m S L E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) ZS)
        by (first [ solve [repeat constructor] | reflexivity | (rewrite repeat_length; lia) | lia ])
    end
  end; fold_lit_load; load_post.
Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shzR psegs | solve_load_shzB | solve_load_shzL psegs | solve_load_base | solve_load_image ].


(** deflate_step (r, p, n, flush, room) at        , 406 instructions, frame 288 bytes.  Frame (sp-relative):
    +0 unused, +8 ((r+16) & 7) + 3, +16 ((r+40) & 7) + 3, +24 ((r+128) & 7) + 3, +32 flush - 1, +40 shadow of r+32,
    +48 r+32, +56 r+8, +64 the room, +72 flush, +80 the saved deflate stall count, +88 the moved flag, +96 shadow of
    r+16, +104 r+16, +112 (flush = Z_FINISH), +120 shadow of r+232, +128 ds.avail_out after deflate, +136 shadow of
    r+40, +144 r+40, +152 r+232, +160 shadow of r, +168 r+248, +176 / +180 the two inflate_call sites' *moved
    (4 bytes each), +184 s11 .. +272 s0, +280 ra.  rt_run: ds 8 (next_in 8, avail_in 16, total_in 24, next_out 32,
    avail_out 40), is 120 (next_in 120, avail_in 128, total_out 160), cbuf 232, ik 248, inf_end 256.  Every access to
    r and to pl is checked by ASan against zero shadow granules ([zshR]); the failing checks call the report functions
    (        /         /         /        ) and the stall overflow calls         then abort: all excluded here. *)

Definition dsa_ret1 : Z := (symaddr (Symbols.Asan.s_deflate_step + 0x19c)%Z).   (* after jal deflate *)
Definition dsa_ret2 : Z := (symaddr (Symbols.Asan.s_deflate_step + 0x324)%Z).   (* after jal inflate_call, feed loop *)
Definition dsa_ret3 : Z := (symaddr (Symbols.Asan.s_deflate_step + 0x504)%Z).   (* after jal inflate_call, drain loop *)
Definition dsa_feed : Z := (symaddr (Symbols.Asan.s_deflate_step + 0x21c)%Z).   (* the feed loop's head *)
Definition dsa_exit : Z := (symaddr (Symbols.Asan.s_deflate_step + 0x39c)%Z).   (* the feed loop's exit: ret != Z_STREAM_END, a0 = 1 *)
Definition dsa_deflate : Z := (symaddr Symbols.Asan.s_deflate).

(** the address of the shadow byte of [a], as the image computes it: (a >> 3) + SHB *)
Definition dsa_sh (a : Z) : Z := Z.shiftr a 3 + SHB.

Local Ltac fix0 := match goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?v)) _) =>
      change (Z_to_le_bytes 8 v) with (le8 (wz v)); mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?v)) _) =>
      change (Z_to_le_bytes 4 v) with (le4 (wz v)); mem_after_store end.


Local Ltac zf := zstep; try fix0.

Local Ltac dsa_sw :=
  repeat match goal with
         | |- context [bv_swrap 32 (?x + 0)] => rewrite (Z.add_0_r x)
         | |- context [bv_swrap 32 ?x] => rewrite (U_deflate_step.ds_swrap32 x) by lia
         end.


(** the 22 eight-byte slots sp+0 .. sp+168 of the frame *)
Definition dsa_slots (R FL RM B4 : Z) (j0 x80 x88 x128 : word) : list word :=
  [j0; wz (((R + 16) mod 8) + 3); wz (((R + 40) mod 8) + 3); wz (((R + 128) mod 8) + 3); wz (FL - 1);
   wz (dsa_sh (R + 32)); wz (R + 32); wz (R + 8); wz RM; wz FL; x80; x88; wz (dsa_sh (R + 16)); wz (R + 16);
   wz B4; wz (dsa_sh (R + 232)); x128; wz (dsa_sh (R + 40)); wz (R + 40); wz (R + 232); wz (dsa_sh R); wz (R + 248)].

Definition dsa_frame (l : list word) (m1 m2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list cell :=
  map C8 l ++ [C4 m1; C4 m2; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** the shadow bytes of r (40 granules) lie outside r's cells and outside the frame [fb, fe) *)
Definition dsa_shsep (fb fe R : Z) : Prop :=
  (shad R + 40 <= R \/ R + 320 <= shad R) /\ (shad R + 40 <= fb \/ fe <= shad R).

(** Segment 1: entry to deflate's entry.  ds.next_in = p, ds.avail_in = n, ds.next_out = cbuf, ds.avail_out =
    droom(flush, room); the shadow offset is read from the GOT; the frame is filled (the stall count at +80 is 0). *)
Definition dsa_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (x0 x1 x2 x3 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R P N FL ROOM CBUF : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 288 -> rta_shadow_dyn + 8 <= lo ->
    UA_run_end.rta_shadow_cells m ->
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 ->
    rw_cells psegs m (R + 8) [C8 x0; C4 x1] -> rw_cells psegs m (R + 32) [C8 x2; C4 x3] ->
    ro_cells psegs m (R + 232) [C8 (wz CBUF)] ->
    0 <= P < 2 ^ 64 -> 0 <= N < 2 ^ 31 -> 0 <= FL <= 5 -> 0 <= ROOM < 2 ^ 31 -> 0 <= CBUF < 2 ^ 64 ->
    (bv_unsigned sp <= R \/ R + 320 <= lo) ->
    zshR psegs m R 40 -> dsa_shsep (bv_unsigned sp - 288) (bv_unsigned sp) R ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (j0 x88 x128 m1 m2 : word) (m' : mem),
                 ms' = MS (mkR (wz dsa_ret1) (wz (bv_unsigned sp - 288)) gp tp (wz (R + 32)) (wz (dsa_sh (R + 232))) t2
                               (wz R) (wz (R + 256)) (wz (R + 8)) (wz FL) (wz (dsa_sh (R + 32)))
                               (wz (dsa_sh (R + 40))) (wz (((R + 40) mod 8) + 3)) (wz (((R + 128) mod 8) + 3))
                               (wz (R + 16)) (wz (dsa_sh (R + 16)))
                               (wz N) (wz (dsa_sh (R + 128))) (wz FL) (wz SHB) (wz (R + 8)) (wz (R + 128))
                               (wz (dsa_sh (R + 248))) (wz (R + 120)) (wz (U_deflate_step.ds_room FL ROOM)) s11
                               t3 t4 t5 t6)
                          F (wz dsa_deflate) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 288)
                      (dsa_frame (dsa_slots R FL (U_deflate_step.ds_room FL ROOM) (Z.b2z (FL =? 4)) j0 (wz 0) x88 x128)
                                 m1 m2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
                 /\ stk psegs m' lo (bv_unsigned sp - 288)
                 /\ rw_cells psegs m' (R + 8) [C8 (wz P); C4 (wz N)]
                 /\ rw_cells psegs m' (R + 32) [C8 (wz CBUF); C4 (wz (U_deflate_step.ds_room FL ROOM))]
                 /\ munch [(bv_unsigned sp - 288, bv_unsigned sp); (R + 8, R + 20); (R + 32, R + 44)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) (wz P) (wz N) (wz FL) (wz ROOM) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz rta_deflate_step_entry) fc None m (seg_rom psegs)).

Lemma dsa_land7 : forall x, Z.land x 7 = x mod 8.
Proof. intros x. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma dsa_rw_eq : forall m A cs cs', rw_cells psegs m A cs -> cs = cs' -> rw_cells psegs m A cs'.
Proof. intros m A cs cs' H E. subst cs'. exact H. Qed.

(** A fresh frame as word cells of 4 and 8 bytes from the start: a store then replaces one cell, and need not cut the
    frame's unknown bytes once more (their terms grow with every cut). *)
Fixpoint dsa_cells (ns : list nat) (ws : list word) : list cell :=
  match ns, ws with
  | n :: ns', w :: ws' => (if Nat.eqb n 4 then C4 w else C8 w) :: dsa_cells ns' ws'
  | _, _ => []
  end.

Lemma dsa_cells_of_bytes : forall ns, forallb (fun n => Nat.eqb n 4 || Nat.eqb n 8) ns = true ->
  forall bs : list byte, length bs = sum_nat ns ->
  exists ws, length ws = length ns /\ cells_wf (dsa_cells ns ws) /\ cells_bytes (dsa_cells ns ws) = bs.
Proof.
  induction ns as [|n ns IH]; intros HN bs HL.
  - exists []. destruct bs; [repeat split | discriminate HL].
  - cbn [forallb] in HN. apply andb_true_iff in HN. destruct HN as [Hn HN]. cbn [sum_nat] in HL.
    destruct (IH HN (skipn n bs)) as (ws & LW & WF & BS); [rewrite skipn_length; lia|].
    exists (le_bytes_to_word (firstn n bs) :: ws). cbn [dsa_cells]. split; [cbn [length]; rewrite LW; reflexivity|].
    assert (HF : length (firstn n bs) = n) by (rewrite firstn_length; lia).
    destruct (Nat.eqb_spec n 4) as [E4|N4].
    + subst n. split; [exact (conj I WF)|]. cbn [cells_bytes cbytes].
      rewrite BS, U_cells_conv.cc_le4_bytes by exact HF. apply firstn_skipn.
    + destruct (Nat.eqb_spec n 8) as [E8|N8]; [subst n | discriminate Hn]. split; [exact (conj I WF)|].
      cbn [cells_bytes cbytes]. rewrite BS, U_cells_conv.cc_le8_bytes by exact HF. apply firstn_skipn.
Qed.

Lemma dsa_frame_cells : forall ns, forallb (fun n => Nat.eqb n 4 || Nat.eqb n 8) ns = true ->
  forall (m : mem) A bs, rw_cells psegs m A [CB (sum_nat ns) bs] ->
  exists ws, length ws = length ns /\ rw_cells psegs m A (dsa_cells ns ws).
Proof.
  intros ns HN m A bs [[[HL _] HB] HW]. cbn [cell_wf] in HL. cbn [cells_bytes cbytes] in HB. rewrite app_nil_r in HB.
  destruct (dsa_cells_of_bytes ns HN bs HL) as (ws & LW & WF & BS). exists ws. split; [exact LW|].
  split; [split; [exact WF | rewrite BS; exact HB]|].
  rewrite <- (cells_bytes_length _ WF), BS, HL. cbn [cells_size csize] in HW. rewrite Nat.add_0_r in HW. exact HW.
Qed.

Theorem dsa_s1_proof : dsa_s1_stmt.
Proof.
  unfold dsa_s1_stmt, rta_deflate_step_entry, dsa_ret1, dsa_deflate, dsa_frame, dsa_slots, dsa_sh. intros until CBUF.
  intros ST LO LO2 [G1 G2] R0 R1 R2 CIN COUT CCB RP RN RFL RRM RCB D1 ZS SEP MI.
  unfold rta_got_shadow, rta_shadow_dyn in G1, G2, LO2.
  unfold zshR, shad, SHB in ZS. unfold dsa_shsep, shad, SHB in SEP. destruct SEP as [SEP1 SEP2].
  pose proof (munch_refl [(bv_unsigned sp - 288, bv_unsigned sp); (R + 8, R + 20); (R + 32, R + 44)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (repeat_length z8 40) as HLR.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 288%nat ST.
  destruct (dsa_frame_cells (repeat 8 22 ++ [4; 4] ++ repeat 8 13)%nat eq_refl _ _ _ FR) as (ws & LW & FR').
  clear FR. rename FR' into FR.
  do 37 (destruct ws as [|? ws]; [discriminate LW|]). destruct ws; [|discriminate LW]. clear LW.
  cbn [dsa_cells repeat app Nat.eqb] in FR.
  do 14 zstep.
  do 6 zstep. dsa_sw.
  (* the two tests that limit the room: their four ways meet at +0x6c, with the room in s10 *)
  pose proof (U_deflate_step.ds_room_cases FL ROOM RFL RRM) as ER.
  lazymatch goal with |- evt _ _ (MS ?R0 _ _ _ _ ?m0 _) =>
    apply (evt_cut psegs (fun ms =>
      ms = MS (bvmap_set (Z_to_bv 5 26) (wz (U_deflate_step.ds_room FL ROOM)) (bvmap_set (Z_to_bv 5 21) (wz SHB)
                 (bvmap_set (Z_to_bv 5 10) (wz 3) R0))) F
              (wz (symaddr (Symbols.Asan.s_deflate_step + 0x6c)%Z)) fc None m0 (seg_rom psegs))) end.
  { zstep. zstep. if_cases KA; zify_cond KA; [| zstep].
    all: zstep; zstep; zstep; if_cases KB; zify_cond KB; [| zstep].
    all: rewrite (U_deflate_step.ds_flm1 FL RFL) in KB.
    all: rewrite ER; destruct (Z.eqb_spec FL 0), (Z.leb_spec 1 FL), (Z.leb_spec FL 3); cbn [andb]; try (exfalso; lia).
    all: first [ rewrite Z.max_l by lia | rewrite Z.max_r by lia | idtac ].
    all: apply evt_done; reflexivity. }
  intros ms' ->.
  assert (RRM2 : 0 <= U_deflate_step.ds_room FL ROOM < 2 ^ 31)
    by (rewrite ER; destruct ((1 <=? FL) && (FL <=? 3)); lia).
  clear ER. set (RM := U_deflate_step.ds_room FL ROOM) in *. clearbody RM.
  do 4 zstep. first [ if_cases KC; zify_cond KC; [exfalso; lia|] | bad_br ].
  do 8 zstep. first [ if_cases KD; zify_cond KD; [exfalso; lia|] | bad_br ].
  zstep. try fix0.
  do 44 zf.
  zf. first [ if_cases KS1; zify_cond KS1; [exfalso; lia|] | bad_br ].
  zf. first [ if_cases KS2; zify_cond KS2; [exfalso; lia|] | bad_br ].
  do 5 zf. first [ if_cases KS3; zify_cond KS3; [exfalso; lia|] | bad_br ].
  do 3 zf. first [ if_cases KS4; zify_cond KS4; [exfalso; lia|] | bad_br ].
  do 4 zf.

  all: rewrite ?U_run_init.ri_sx32_small by lia.
  all: apply evt_done; do 6 eexists.
  all: split; [ first [ reflexivity | (unfold mkR; repeat f_equal) ] | ].
  all: cbn [map app].
  all: repeat match goal with |- context [bv_unsigned ?S - 288] => replace (bv_unsigned S - 288) with (bv_unsigned S + -288) by lia end.
  all: repeat match goal with |- _ /\ _ => split end.
  all: try eassumption.
  all: try (eapply dsa_rw_eq; [eassumption|]; repeat f_equal).
  all: try reflexivity.
  all: rewrite ?dsa_land7 in *.
  all: try reflexivity.
  all: try lia.
  all: try (f_equal; lia).

  all: match goal with |- ?G => fail 0 "LEFT" G end.
Qed.

(** Segment 2: deflate returned [RET], checked (RET = (flush = Z_FINISH), Z_BUF_ERROR or Z_OK); made = room -
    avail_out is kept in s10, the avail_out at +128, moved = made != 0 || ds.avail_in changed at +88; on to the feed
    loop's head with fed = 0 and the feed stall count 0. *)
Definition dsa_s2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s11 t3 t4 t5 t6 : word)
         (j0 x88 x128 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R FL RET B4 AIN0 AIN1 AOUT RM STD CBUF : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      (dsa_frame (dsa_slots R FL RM B4 j0 (wz STD) x88 x128) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 ->
    ro_cells psegs m (R + 16) [C4 (wz AIN1)] -> ro_cells psegs m (R + 40) [C4 (wz AOUT)] ->
    ro_cells psegs m (R + 232) [C8 (wz CBUF)] ->
    (RET = B4 \/ RET = -5 \/ RET = 0) -> 0 <= B4 <= 1 ->
    0 <= AIN0 < 2 ^ 31 -> 0 <= AIN1 < 2 ^ 31 -> 0 <= AOUT <= RM -> RM < 2 ^ 31 -> 0 <= STD < 2 ^ 64 ->
    0 <= CBUF < 2 ^ 64 ->
    (bv_unsigned sp + 288 <= R \/ R + 320 <= lo) ->
    zshR psegs m R 40 -> dsa_shsep (bv_unsigned sp) (bv_unsigned sp + 288) R ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a0' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) a0' a1 a2 a3 a4 a5 a6 a7
                               (wz 0) (wz (dsa_sh (R + 128))) (wz 0) (wz SHB) (wz CBUF) (wz (R + 128))
                               (wz (dsa_sh (R + 248))) (wz (R + 120)) (wz (RM - AOUT)) (wz RET) t3 t4 t5 t6)
                          F (wz dsa_feed) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp)
                      (dsa_frame (dsa_slots R FL RM B4 j0 (wz STD)
                                    (wz (U_inflate_call.ic_moved (RM - AOUT) AIN1 AIN0)) (wz AOUT))
                                 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(bv_unsigned sp + 88, bv_unsigned sp + 96); (bv_unsigned sp + 128, bv_unsigned sp + 136)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) (wz RET) a1 a2 a3 a4 a5 a6 a7
               (wz AIN0) (wz (dsa_sh (R + 128))) (wz FL) (wz SHB) (wz (R + 8)) (wz (R + 128))
               (wz (dsa_sh (R + 248))) (wz (R + 120)) (wz RM) s11 t3 t4 t5 t6)
          F (wz dsa_ret1) fc None m (seg_rom psegs)).

Theorem dsa_s2_proof : dsa_s2_stmt.
Proof.
  unfold dsa_s2_stmt, dsa_feed, dsa_ret1, dsa_frame, dsa_slots, dsa_sh. intros until CBUF.
  intros ST LO FR R0 R1 R2 CAI CAO CCB RETC B4R A0R A1R AOR RMR STDR CBR D1 ZS SEP MI.
  cbn [map app] in FR.
  unfold zshR, shad, SHB in ZS. unfold dsa_shsep, shad, SHB in SEP. destruct SEP as [SEP1 SEP2].
  pose proof (munch_refl [(bv_unsigned sp + 88, bv_unsigned sp + 96); (bv_unsigned sp + 128, bv_unsigned sp + 136)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (repeat_length z8 40) as HLR.
  assert (DSX : R / 8 + 2147450880 + 40 <= bv_unsigned sp + 88 \/ bv_unsigned sp + 96 <= R / 8 + 2147450880) by lia.
  (* the three values of RET that pass the check meet at +0x1b4 *)
  lazymatch goal with |- evt _ ?P _ =>
    assert (JN : forall a0' : word, evt psegs P
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) a0' a1 a2 a3 a4 a5 a6 a7
               (wz AIN0) (wz (Z.shiftr (R + 128) 3 + SHB)) (wz FL) (wz SHB) (wz (R + 8)) (wz (R + 128))
               (wz (Z.shiftr (R + 248) 3 + SHB)) (wz (R + 120)) (wz RM) (wz RET) t3 t4 t5 t6)
          F (wz (symaddr (Symbols.Asan.s_deflate_step + 0x1b4)%Z)) fc None m (seg_rom psegs))) end;
    [ intros a0'
    | zstep; zstep; zstep; if_cases K1; [apply JN|]; zify_cond K1;
      zstep; zstep; if_cases K2; [apply JN|]; zify_cond K2;
      zstep; if_cases K3; zify_cond K3; first [ apply JN | exfalso; lia ] ].
  all: zstep. all: zstep. all: bad_br. all: zstep. all: zstep. all: zstep. all: zstep. all: if_cases K4; zify_cond K4.
  all: try (lazymatch goal with |- evt _ _ (MS _ _ (wz 553444) _ _ _ _) => zstep; remember (wz 1) as ONE eqn:E1; zstep end).
  all: try (lazymatch goal with |- evt _ _ (MS _ _ (wz 553412) _ _ _ _) => zstep; zstep; bad_br; zstep; zstep; rewrite ?U_run_init.ri_sx32_small by lia; zstep; zstep; zstep; zstep end).
  all: zstep. all: zstep. all: bad_br.
  all: do 6 zstep.
  all: (rewrite (U_inflate_call.ic_zx32_small AOUT) in * by lia).
  all: (rewrite (unsigned_lit AOUT) in * by lia).
  all: apply evt_done; do 2 eexists.
  all: (split; [reflexivity|]).
  all: try subst ONE.
  all: first [ (replace (U_inflate_call.ic_moved (RM - AOUT) AIN1 AIN0) with 1 by (unfold U_inflate_call.ic_moved; destruct (Z.eqb_spec (RM - AOUT) 0); [exfalso; lia | reflexivity])) | (replace (RM - AOUT) with 0 by lia; rewrite <- (U_inflate_call.ic_moved0 AIN1 AIN0) by lia) ].
  all: (refine (conj _ (conj _ (conj _ (conj _ _)))); assumption).
Qed.

(** Segment 3f, from the feed loop's head: is.avail_in = 0 and fed < made, so the next piece goes in:
    n = min(pl->i[ik % ni].in, made - fed); is.next_in = cbuf + fed, is.avail_in = n, fed += n; inflate not ended;
    on to inflate_call(r, sp + 176). *)
Definition dsa_s3f_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (j0 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xni : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R FL CBUF RET FED RM STF AOUT MV9 MADE B4 STD PL IK NI SIN : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      (dsa_frame (dsa_slots R FL RM B4 j0 (wz STD) (wz MV9) (wz AOUT)) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 -> 0 <= PL -> PL + 432 <= 2 ^ 64 -> PL mod 8 = 0 ->
    ro_cells psegs m R [C8 (wz PL)] -> ro_cells psegs m (R + 248) [C8 (wz IK)] ->
    ro_cells psegs m (PL + 40) [C4 (wz NI)] -> ro_cells psegs m (PL + 24 * (IK mod NI) + 240) [C8 (wz SIN)] ->
    rw_cells psegs m (R + 120) [C8 xni; C4 (wz 0)] -> ro_cells psegs m (R + 256) [C4 (wz 0)] ->
    1 <= NI <= 8 -> 0 <= IK < 2 ^ 64 -> 1 <= SIN < 2 ^ 64 ->
    0 <= FED < MADE -> MADE < 2 ^ 31 -> 0 <= CBUF -> CBUF + MADE < 2 ^ 64 ->
    (bv_unsigned sp + 288 <= R \/ R + 320 <= lo) ->
    zshR psegs m R 40 -> zshR psegs m PL 54 -> dsa_shsep (bv_unsigned sp) (bv_unsigned sp + 288) R ->
    (shad PL + 54 <= R + 120 \/ R + 132 <= shad PL) ->
    (shad PL + 54 <= bv_unsigned sp \/ bv_unsigned sp + 288 <= shad PL) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' a3' : word) (m' : mem),
                 ms' = MS (mkR (wz dsa_ret2) sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) (wz R)
                               (wz (bv_unsigned sp + 176)) a2' a3' a4 a5 a6 a7
                               (wz (Z.min SIN (MADE - FED) + FED)) (wz (dsa_sh (R + 128))) (wz STF) (wz SHB)
                               (wz CBUF) (wz (R + 128)) (wz (dsa_sh (R + 248))) (wz (R + 120)) (wz MADE) (wz RET)
                               t3 t4 t5 t6)
                          F (wz rta_inflate_call_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 120) [C8 (wz (CBUF + FED)); C4 (wz (Z.min SIN (MADE - FED)))]
                 /\ rw_cells psegs m' (bv_unsigned sp)
                      (dsa_frame (dsa_slots R FL RM B4 j0 (wz STD) (wz MV9) (wz AOUT)) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 120, R + 132)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) a0 a1 a2 a3 a4 a5 a6 a7
               (wz FED) (wz (dsa_sh (R + 128))) (wz STF) (wz SHB) (wz CBUF) (wz (R + 128))
               (wz (dsa_sh (R + 248))) (wz (R + 120)) (wz MADE) (wz RET) t3 t4 t5 t6)
          F (wz dsa_feed) fc None m (seg_rom psegs)).

Theorem dsa_s3f_proof : dsa_s3f_stmt.
Proof.
  unfold dsa_s3f_stmt, dsa_feed, dsa_ret2, dsa_frame, dsa_slots, dsa_sh. intros until SIN.
  intros ST LO FR R0 R1 R2 P0 P1 P2 CPL CIK CNI CSIN CIN CIE RNI RIK RSIN RFED RMADE RCB RCBM D1 ZS ZP SEP SP1 SP2 MI.
  cbn [map app] in FR.
  pose proof (Z.mod_pos_bound IK NI ltac:(lia)) as RIX.
  unfold zshR, shad, SHB in ZS, ZP, SP1, SP2. unfold dsa_shsep, shad, SHB in SEP. destruct SEP as [SEP1 SEP2].
  pose proof (munch_refl [(R + 120, R + 132)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (repeat_length z8 40) as HLR.
  pose proof (repeat_length z8 54) as HLP.
  assert (DSX : R / 8 + 2147450880 + 40 <= R + 120 \/ R + 132 <= R / 8 + 2147450880) by lia.
  zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. if_cases KC0; zify_cond KC0; [exfalso; lia|].
  zstep. zstep. zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
  zstep. zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
  do 7 zstep. bad_br.
  zstep. zstep. zstep.
  assert (EQR : mul_div M_REMU (wz IK) (zx32 (wz NI)) = wz (IK mod NI)).
  { apply bv_eq. rewrite (U_inflate_call.ic_remu_zx32 IK NI) by lia. rewrite (unsigned_lit (IK mod NI)) by lia. reflexivity. }
  rewrite EQR.
  do 4 zstep.
  rewrite ?(U_inflate_call.ic_times24 (IK mod NI)) by lia.
  do 3 zstep. first [ if_cases KG; zify_cond KG; [exfalso; lia|] | bad_br ].
  replace (PL + 240 + 24 * (IK mod NI)) with (PL + 24 * (IK mod NI) + 240) by lia.
  zstep. zstep. zstep. if_cases KC; zify_cond KC;
    [ rewrite (Z.min_l SIN (MADE - FED)) by lia | zstep; rewrite (Z.min_r SIN (MADE - FED)) by lia ].
  all: zstep; zstep; zstep; zstep; first [ if_cases KH; zify_cond KH; [exfalso; lia|] | bad_br ].
  all: zstep; zstep.
  all: zstep; zstep; first [ if_cases KI; zify_cond KI; [exfalso; lia|] | bad_br ].
  all: zstep; zstep.
  all: zstep; zstep; first [ if_cases KJ; zify_cond KJ; [exfalso; lia|] | bad_br ].
  all: zstep; rewrite ?U_run_init.ri_sx32_small by lia.
  all: zstep; if_cases KK; zify_cond KK; [|exfalso; lia].
  all: zstep; zstep; zstep; zstep; first [ if_cases KL; zify_cond KL; [exfalso; lia|] | bad_br ].
  all: zstep; rewrite ?U_run_init.ri_sx32_small by lia.
  all: zstep; first [ if_cases KM; zify_cond KM; [exfalso; lia|] | bad_br ].
  all: do 3 zstep.
  all: finish.
  all: match goal with |- ?G => fail 0 "LEFT3F" G end.
Qed.

(** Segment 3i, from the feed loop's head: is.avail_in != 0 (inflate still has input); inflate not ended; on to
    inflate_call(r, sp + 176).  No memory is touched. *)
Definition dsa_s3i_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R CBUF RET FED STF MADE IAIN : Z),
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 -> zshR psegs m R 40 ->
    ro_cells psegs m (R + 128) [C4 (wz IAIN)] -> 1 <= IAIN < 2 ^ 31 -> ro_cells psegs m (R + 256) [C4 (wz 0)] ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz dsa_ret2) sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) (wz R)
                               (wz (bv_unsigned sp + 176)) a2 a3 a4 a5 a6 a7
                               (wz FED) (wz (dsa_sh (R + 128))) (wz STF) (wz SHB) (wz CBUF) (wz (R + 128))
                               (wz (dsa_sh (R + 248))) (wz (R + 120)) (wz MADE) (wz RET) t3 t4 t5 t6)
                          F (wz rta_inflate_call_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) a0 a1 a2 a3 a4 a5 a6 a7
               (wz FED) (wz (dsa_sh (R + 128))) (wz STF) (wz SHB) (wz CBUF) (wz (R + 128))
               (wz (dsa_sh (R + 248))) (wz (R + 120)) (wz MADE) (wz RET) t3 t4 t5 t6)
          F (wz dsa_feed) fc None m (seg_rom psegs)).

Theorem dsa_s3i_proof : dsa_s3i_stmt.
Proof.
  unfold dsa_s3i_stmt, dsa_feed, dsa_ret2, dsa_sh. intros until IAIN.
  intros R0 R1 R2 ZS CAI RAI CIE.
  zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KD; zify_cond KD; [|exfalso; lia].
  zstep. zstep. zstep. zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KF; zify_cond KF; [exfalso; lia|].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment 3x, from the feed loop's head: is.avail_in = 0, all made bytes fed, deflate did not end: on to the
    loop's exit (       , a0 = 1).  No memory is touched. *)
Definition dsa_s3x_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R CBUF RET FED STF MADE : Z),
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 -> zshR psegs m R 40 ->
    ro_cells psegs m (R + 128) [C4 (wz 0)] -> FED = MADE -> 0 <= MADE < 2 ^ 31 ->
    RET <> 1 -> - 2 ^ 31 <= RET < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) (wz 1) a1 a2 a3 a4 a5 a6 a7
                               (wz FED) (wz (dsa_sh (R + 128))) (wz STF) (wz SHB) (wz CBUF) (wz (R + 128))
                               (wz (dsa_sh (R + 248))) (wz (R + 120)) (wz MADE) (wz RET) t3 t4 t5 t6)
                          F (wz dsa_exit) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) a0 a1 a2 a3 a4 a5 a6 a7
               (wz FED) (wz (dsa_sh (R + 128))) (wz STF) (wz SHB) (wz CBUF) (wz (R + 128))
               (wz (dsa_sh (R + 248))) (wz (R + 120)) (wz MADE) (wz RET) t3 t4 t5 t6)
          F (wz dsa_feed) fc None m (seg_rom psegs)).

Theorem dsa_s3x_proof : dsa_s3x_stmt.
Proof.
  unfold dsa_s3x_stmt, dsa_feed, dsa_exit, dsa_sh. intros until MADE.
  intros R0 R1 R2 ZS CAI EF RM0 RNE RRET. subst FED.
  zstep. zstep. if_cases KS1; zify_cond KS1; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  zstep. zstep. if_cases KS2; zify_cond KS2; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KA2; zify_cond KA2; [exfalso; lia|].
  zstep. if_cases KB2; zify_cond KB2; [exfalso; lia|].
  zstep. zstep. if_cases KC2; zify_cond KC2; [|exfalso; lia].
  apply evt_done. reflexivity.
Qed.

(** Segment 3e, from the feed loop's head: all made bytes fed, deflate ended (Z_STREAM_END) and so has inflate:
    deflate_step returns 0 (go on).  No memory is touched; the frame is released. *)
Definition dsa_s3e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (l : list word) (m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R CBUF FED STF MADE IE : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp -> length l = 22%nat ->
    rw_cells psegs m (bv_unsigned sp) (dsa_frame l m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 -> zshR psegs m R 40 ->
    ro_cells psegs m (R + 128) [C4 (wz 0)] -> FED = MADE -> 0 <= MADE < 2 ^ 31 ->
    ro_cells psegs m (R + 256) [C4 (wz IE)] -> 1 <= IE < 2 ^ 31 ->
    (bv_unsigned sp + 288 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 288)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 288))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) a0 a1 a2 a3 a4 a5 a6 a7
               (wz FED) (wz (dsa_sh (R + 128))) (wz STF) (wz SHB) (wz CBUF) (wz (R + 128))
               (wz (dsa_sh (R + 248))) (wz (R + 120)) (wz MADE) (wz 1) t3 t4 t5 t6)
          F (wz dsa_feed) fc None m (seg_rom psegs)).

Theorem dsa_s3e_proof : dsa_s3e_stmt.
Proof.
  unfold dsa_s3e_stmt, dsa_feed, dsa_sh, dsa_frame. intros until IE.
  intros ST LO LEN FR R0 R1 R2 ZS CAI EF RM0 CIE RIE D1 MI.
  do 22 (destruct l as [|? l]; [cbn in LEN; lia|]).
  destruct l; [|cbn in LEN; lia].
  cbn [map app] in FR.
  subst FED.
  zstep. zstep. if_cases KS1; zify_cond KS1; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  zstep. zstep. if_cases KS2; zify_cond KS2; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KA2; zify_cond KA2; [exfalso; lia|].
  zstep. if_cases KB2; zify_cond KB2; [exfalso; lia|].
  zstep. zstep. if_cases KC2; zify_cond KC2; [exfalso; lia|].
  zstep. zstep. zstep. zstep. if_cases KS3; zify_cond KS3; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KF; zify_cond KF; [|exfalso; lia].
  do 16 zstep.
  release_frame FR ST (bv_unsigned sp + 288).
  apply evt_done. eexists. split.
  - exact ST.
Qed.

(** Segment 3c, from the feed loop's head: all made bytes fed, deflate ended, inflate not yet: on to
    inflate_call(r, sp + 176) to drain inflate's output.  No memory is touched. *)
Definition dsa_s3c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R CBUF FED STF MADE : Z),
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 -> zshR psegs m R 40 ->
    ro_cells psegs m (R + 128) [C4 (wz 0)] -> FED = MADE -> 0 <= MADE < 2 ^ 31 ->
    ro_cells psegs m (R + 256) [C4 (wz 0)] ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz dsa_ret2) sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) (wz R)
                               (wz (bv_unsigned sp + 176)) a2 a3 a4 a5 a6 a7
                               (wz FED) (wz (dsa_sh (R + 128))) (wz STF) (wz SHB) (wz CBUF) (wz (R + 128))
                               (wz (dsa_sh (R + 248))) (wz (R + 120)) (wz MADE) (wz 1) t3 t4 t5 t6)
                          F (wz rta_inflate_call_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) a0 a1 a2 a3 a4 a5 a6 a7
               (wz FED) (wz (dsa_sh (R + 128))) (wz STF) (wz SHB) (wz CBUF) (wz (R + 128))
               (wz (dsa_sh (R + 248))) (wz (R + 120)) (wz MADE) (wz 1) t3 t4 t5 t6)
          F (wz dsa_feed) fc None m (seg_rom psegs)).

Theorem dsa_s3c_proof : dsa_s3c_stmt.
Proof.
  unfold dsa_s3c_stmt, dsa_feed, dsa_sh. intros until MADE.
  intros R0 R1 R2 ZS CAI EF RM0 CIE. subst FED.
  zstep. zstep. if_cases KS1; zify_cond KS1; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  zstep. zstep. if_cases KS2; zify_cond KS2; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KA2; zify_cond KA2; [exfalso; lia|].
  zstep. if_cases KB2; zify_cond KB2; [exfalso; lia|].
  zstep. zstep. if_cases KC2; zify_cond KC2; [exfalso; lia|].
  zstep. zstep. zstep. zstep. if_cases KS3; zify_cond KS3; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KF; zify_cond KF; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment 4r: the feed site's inflate_call returned [G] != 0 (stop): deflate_step returns 1.  No memory is
    touched; the frame is released. *)
Definition dsa_s4r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (l : list word) (m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo G : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp -> length l = 22%nat ->
    rw_cells psegs m (bv_unsigned sp) (dsa_frame l m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    G <> 0 -> - 2 ^ 31 <= G < 2 ^ 31 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 288)) gp tp t0 t1 t2 s0x s1x (wz 1) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 288))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz dsa_ret2) fc None m (seg_rom psegs)).

Theorem dsa_s4r_proof : dsa_s4r_stmt.
Proof.
  unfold dsa_s4r_stmt, dsa_ret2, dsa_frame. intros until G.
  intros ST LO LEN FR RG RG2 MI.
  do 22 (destruct l as [|? l]; [cbn in LEN; lia|]).
  destruct l; [|cbn in LEN; lia].
  cbn [map app] in FR.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 17 zstep.
  release_frame FR ST (bv_unsigned sp + 288).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment 4g: the feed site's inflate_call returned 0 (go on); the feed stall count is reset when *moved1 (at
    sp + 176), else counted (at most 1024); back to the feed loop's head.  No memory is touched. *)
Definition dsa_s4g_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (l : list word) (m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R CBUF RET FED STF MADE MV1 : Z),
    length l = 22%nat ->
    rw_cells psegs m (bv_unsigned sp)
      (dsa_frame l (wz MV1) m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= MV1 < 2 ^ 31 -> 0 <= STF < 2 ^ 31 -> (MV1 = 0 -> STF < 1024) ->
    evt psegs (fun ms' => exists a0' : word,
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) a0' a1 a2 a3 a4 a5 a6 a7
                               (wz FED) (wz (dsa_sh (R + 128))) (wz (U_deflate_step.ds_stall MV1 STF)) (wz SHB)
                               (wz CBUF) (wz (R + 128)) (wz (dsa_sh (R + 248))) (wz (R + 120)) (wz MADE) (wz RET)
                               t3 t4 t5 t6)
                          F (wz dsa_feed) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) (wz 0) a1 a2 a3 a4 a5 a6 a7
               (wz FED) (wz (dsa_sh (R + 128))) (wz STF) (wz SHB) (wz CBUF) (wz (R + 128))
               (wz (dsa_sh (R + 248))) (wz (R + 120)) (wz MADE) (wz RET) t3 t4 t5 t6)
          F (wz dsa_ret2) fc None m (seg_rom psegs)).

Theorem dsa_s4g_proof : dsa_s4g_stmt.
Proof.
  unfold dsa_s4g_stmt, dsa_ret2, dsa_feed, dsa_frame. intros until MV1.
  intros LEN FR RMV RST RSS.
  do 22 (destruct l as [|? l]; [cbn in LEN; lia|]).
  destruct l; [|cbn in LEN; lia].
  cbn [map app] in FR.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KB; zify_cond KB.
  - zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
    zstep. dsa_sw. zstep.
    replace (U_deflate_step.ds_stall MV1 STF) with (STF + 1)
      by (unfold U_deflate_step.ds_stall; destruct (Z.eqb_spec MV1 0); [reflexivity | exfalso; lia]).
    apply evt_done. eexists. reflexivity.
  - zstep. zstep.
    replace (U_deflate_step.ds_stall MV1 STF) with 0
      by (unfold U_deflate_step.ds_stall; destruct (Z.eqb_spec MV1 0); [exfalso; lia | reflexivity]).
    apply evt_done. eexists. reflexivity.
Qed.

(** Segment 5l, from the feed loop's exit: deflate goes round again (flush = Z_FINISH, or the output was not
    done): the deflate stall count (at +80) is reset when moved, else counted (at most 1024); ds.next_out = cbuf,
    ds.avail_out = room; on to deflate(&ds, flush). *)
Definition dsa_s5l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (j0 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xno xao : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R FL CBUF RET FED RM STF AOUT MV9 MADE B4 STD DAIN : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      (dsa_frame (dsa_slots R FL RM B4 j0 (wz STD) (wz MV9) (wz AOUT)) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 ->
    ro_cells psegs m (R + 16) [C4 (wz DAIN)] -> rw_cells psegs m (R + 32) [C8 xno; C4 xao] ->
    ro_cells psegs m (R + 232) [C8 (wz CBUF)] ->
    0 <= FL <= 5 -> 0 <= B4 <= 1 -> 0 <= MV9 <= 1 -> 0 <= STD < 2 ^ 31 -> (MV9 = 0 -> STD < 1024) ->
    0 <= DAIN < 2 ^ 31 -> 0 <= AOUT < 2 ^ 31 -> 0 <= RM < 2 ^ 31 -> 0 <= CBUF < 2 ^ 64 ->
    (FL = 4 \/ AOUT = 0 \/ DAIN <> 0) ->
    (bv_unsigned sp + 288 <= R \/ R + 320 <= lo) ->
    zshR psegs m R 40 -> dsa_shsep (bv_unsigned sp) (bv_unsigned sp + 288) R ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz dsa_ret1) sp gp tp (wz (R + 32)) (wz (dsa_sh (R + 232))) t2
                               (wz R) (wz (R + 256)) (wz (R + 8)) (wz FL) (wz (dsa_sh (R + 32))) a3 a4 a5
                               (wz (R + 16)) (wz (dsa_sh (R + 16)))
                               (wz DAIN) (wz (dsa_sh (R + 128))) (wz FL) (wz SHB) (wz (R + 8)) (wz (R + 128))
                               (wz (dsa_sh (R + 248))) (wz (R + 120)) (wz RM) (wz RET) t3 t4 t5 t6)
                          F (wz dsa_deflate) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 32) [C8 (wz CBUF); C4 (wz RM)]
                 /\ rw_cells psegs m' (bv_unsigned sp)
                      (dsa_frame (dsa_slots R FL RM B4 j0 (wz (U_deflate_step.ds_stall MV9 STD)) (wz MV9) (wz AOUT))
                                 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(bv_unsigned sp + 80, bv_unsigned sp + 88); (R + 32, R + 44)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) a0 a1 a2 a3 a4 a5 a6 a7
               (wz FED) (wz (dsa_sh (R + 128))) (wz STF) (wz SHB) (wz CBUF) (wz (R + 128))
               (wz (dsa_sh (R + 248))) (wz (R + 120)) (wz MADE) (wz RET) t3 t4 t5 t6)
          F (wz dsa_exit) fc None m (seg_rom psegs)).

Theorem dsa_s5l_proof : dsa_s5l_stmt.
Proof.
  unfold dsa_s5l_stmt, dsa_exit, dsa_ret1, dsa_deflate, dsa_frame, dsa_slots, dsa_sh. intros until DAIN.
  intros ST LO FR R0 R1 R2 CDA COUT CCB RFL RB4 RMV RSTD RSS RDA RAO RRM RCB KL D1 ZS SEP MI.
  cbn [map app] in FR.
  unfold zshR, shad, SHB in ZS. unfold dsa_shsep, shad, SHB in SEP. destruct SEP as [SEP1 SEP2].
  pose proof (munch_refl [(bv_unsigned sp + 80, bv_unsigned sp + 88); (R + 32, R + 44)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (repeat_length z8 40) as HLR.
  assert (DSX : R / 8 + 2147450880 + 40 <= bv_unsigned sp + 80 \/ bv_unsigned sp + 88 <= R / 8 + 2147450880) by lia.
  (* the ways through the stall count (flush = Z_FINISH or not, moved or not) meet at +0x444 with a0 = 0 *)
  lazymatch goal with |- evt _ ?P _ =>
    assert (JN : forall (a1' a2' : word) (m' : mem), stk psegs m' lo (bv_unsigned sp) ->
      rw_cells psegs m' (bv_unsigned sp)
        (dsa_frame (dsa_slots R FL RM B4 j0 (wz (U_deflate_step.ds_stall MV9 STD)) (wz MV9) (wz AOUT))
                   m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
      ro_cells psegs m' (R + 16) [C4 (wz DAIN)] -> rw_cells psegs m' (R + 32) [C8 xno; C4 xao] ->
      ro_cells psegs m' (R + 232) [C8 (wz CBUF)] ->
      bytes_at psegs m' (R / 8 + 2147450880) (repeat z8 40) ->
      munch [(bv_unsigned sp + 80, bv_unsigned sp + 88); (R + 32, R + 44)] m m' ->
      wmono psegs m m' -> mem_inv psegs m' ->
      evt psegs P (MS (mkR ra sp gp tp (wz (R + 32)) (wz (Z.shiftr (R + 232) 3 + SHB)) t2 (wz R) (wz (R + 256))
                           (wz 0) a1' a2' a3 a4 a5 (wz (R + 16)) (wz (Z.shiftr (R + 16) 3 + SHB))
                           (wz FED) (wz (Z.shiftr (R + 128) 3 + SHB)) (wz FL) (wz SHB) (wz (R + 8)) (wz (R + 128))
                           (wz (Z.shiftr (R + 248) 3 + SHB)) (wz (R + 120)) (wz RM) (wz RET) t3 t4 t5 t6)
                      F (wz (symaddr (Symbols.Asan.s_deflate_step + 0x444)%Z)) fc None m' (seg_rom psegs))) end.
  { clear MI WM MU ZS CCB COUT CDA FR ST. intros a1' a2' m' ST FR CDA COUT CCB ZS MU WM MI.
    unfold dsa_frame, dsa_slots, dsa_sh in FR. cbn [map app] in FR.
    zstep. zstep. if_cases KD; zify_cond KD; [|exfalso; lia].
    zstep.
    zstep; first [ if_cases KS1; zify_cond KS1; [exfalso; lia|] | bad_br ].
    zstep.
    zstep; first [ if_cases KS2; zify_cond KS2; [exfalso; lia|] | bad_br ].
    zstep.
    zstep.
    zstep.
    zstep.
    zstep; first [ if_cases KS3; zify_cond KS3; [exfalso; lia|] | bad_br ].
    zstep.
    zstep.
    zstep.
    zstep; first [ if_cases KS4; zify_cond KS4; [exfalso; lia|] | bad_br ].
    zstep; rewrite ?U_run_init.ri_sx32_small by lia.
    zstep.
    zstep.
    zstep.
    finish.
    all: match goal with |- ?G => fail 0 "LEFT" G end. }
  unfold dsa_frame, dsa_slots, dsa_sh in JN. cbn [map app] in JN.
  zstep. zstep. zstep. if_cases KA; zify_cond KA.
  - zstep. rewrite ?U_run_init.ri_sx32_small by lia.
    do 6 zstep.
    zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
    zstep. rewrite ?U_run_init.ri_sx32_small by lia.
    do 8 zstep.
    assert (KN : AOUT = 0 \/ DAIN <> 0) by lia.
    rewrite (U_deflate_step.ds_notdone AOUT DAIN KN) by lia. rewrite Z.lor_0_l, (U_deflate_step.ds_land1 MV9) by lia.
    if_cases KB2; zify_cond KB2.
    + assert (MV9 = 0) by lia. subst MV9. zstep. zstep. dsa_sw. zstep. zstep. if_cases KC; zify_cond KC;
        [exfalso; lia|].
      zstep. zstep. eapply JN; eassumption.
    + assert (MV9 = 1) by lia. subst MV9. do 6 zstep. rewrite ?Z.land_0_l in *. eapply JN; eassumption.
  - zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. if_cases KB; zify_cond KB.
    + assert (MV9 = 0) by lia. subst MV9. zstep. zstep. dsa_sw. zstep. zstep. if_cases KC; zify_cond KC;
        [exfalso; lia|].
      zstep. zstep. eapply JN; eassumption.
    + assert (MV9 = 1) by lia. subst MV9. zstep. try (change (Z.of_nat 80) with 80).
        replace (Z_to_le_bytes 8 0) with (cbytes (C8 (wz 0))) by (vm_compute; reflexivity).
      pose proof FR as [_ [FRa [FRb _]]]. simpl in FRb.
      pose proof (rw_cells_store_ok psegs m _ _ 80 _ 8 FR eq_refl eq_refl) as SOK.
      pose proof (rw_cells_write psegs m _ _ 80 _ (C8 (wz 0)) FR eq_refl eq_refl I) as FR'.
      cbn [cell_upd csize Nat.eqb Nat.ltb Nat.sub] in FR'.
      change (Z.of_nat 80) with 80 in *.
      pose proof (munch_refl [(bv_unsigned sp + 80, bv_unsigned sp + 88)]%Z m) as MW1.
      apply (munch_write _ _ m (bv_unsigned sp + 80) (cbytes (C8 (wz 0)))) in MW1; [| lia | simpl_sizes; slia | cbn [inside]; simpl_sizes; slia].
      apply (munch_write _ _ m (bv_unsigned sp + 80) (cbytes (C8 (wz 0)))) in MU; [| lia | simpl_sizes; slia | cbn [inside]; simpl_sizes; slia].
      apply (wmono_write psegs _ m (wa (bv_unsigned sp + 80)) (cbytes (C8 (wz 0)))) in WM.
      apply (stk_write psegs m lo (bv_unsigned sp) (bv_unsigned sp + 80) (cbytes (C8 (wz 0)))) in ST; [| lia | simpl_sizes; slia].
      apply (mem_inv_store psegs m (wa (bv_unsigned sp + 80)) (cbytes (C8 (wz 0)))) in MI; [| exact SOK].
      apply (ro_cells_frame psegs m _ _ (bv_unsigned sp + 80) (cbytes (C8 (wz 0)))) in CDA; [| lia | simpl_sizes; slia | simpl_sizes; cbn [cells_size csize]; slia].
      apply (ro_cells_frame psegs m _ _ (bv_unsigned sp + 80) (cbytes (C8 (wz 0)))) in CCB; [| lia | simpl_sizes; slia | simpl_sizes; cbn [cells_size csize]; slia].
      apply (rw_cells_frame psegs m _ _ (bv_unsigned sp + 80) (cbytes (C8 (wz 0)))) in COUT; [| lia | simpl_sizes; slia | simpl_sizes; cbn [cells_size csize]; slia].
      apply (bytes_at_transport psegs _ m _ _ _ ZS) in MW1; [| cbn; rewrite ?HLR; lia]. clear ZS. rename MW1 into ZS.
      clear FR. rename FR' into FR. clear SOK FRa FRb.
      remember (write_to_mem m (wa (bv_unsigned sp + 80)) (cbytes (C8 (wz 0)))) as m0 eqn:EM0. clear EM0.
      zstep. zstep. eapply JN; eassumption.
Qed.

(** Segment 5r, from the feed loop's exit: DXBreak (the output was not full and deflate took all input; flush is
    not Z_FINISH) with no marker flush (Z_NO_FLUSH or Z_BLOCK): deflate_step returns 0.  The stall count slot (+80)
    is stored back with its own value; the frame is released. *)
Definition dsa_s5r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (j0 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R FL CBUF RET FED RM STF AOUT MV9 MADE B4 STD DAIN : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      (dsa_frame (dsa_slots R FL RM B4 j0 (wz STD) (wz MV9) (wz AOUT)) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 ->
    ro_cells psegs m (R + 16) [C4 (wz DAIN)] ->
    (FL = 0 \/ FL = 5) -> 0 <= MV9 <= 1 -> 0 <= STD < 2 ^ 31 -> 0 < AOUT < 2 ^ 31 -> DAIN = 0 ->
    (bv_unsigned sp + 288 <= R \/ R + 320 <= lo) ->
    zshR psegs m R 40 -> dsa_shsep (bv_unsigned sp) (bv_unsigned sp + 288) R ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' a6' a7' t0' t1' : word) (m' : mem),
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 288)) gp tp t0' t1' t2 s0x s1x (wz 0) a1' a2' a3 a4 a5 a6' a7'
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ stk psegs m' lo (bv_unsigned sp + 288)
                 /\ munch [(bv_unsigned sp + 80, bv_unsigned sp + 88)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) a0 a1 a2 a3 a4 a5 a6 a7
               (wz FED) (wz (dsa_sh (R + 128))) (wz STF) (wz SHB) (wz CBUF) (wz (R + 128))
               (wz (dsa_sh (R + 248))) (wz (R + 120)) (wz MADE) (wz RET) t3 t4 t5 t6)
          F (wz dsa_exit) fc None m (seg_rom psegs)).

Theorem dsa_s5r_proof : dsa_s5r_stmt.
Proof.
  unfold dsa_s5r_stmt, dsa_exit, dsa_frame, dsa_slots, dsa_sh. intros until DAIN.
  intros ST LO FR R0 R1 R2 CDA D1 RMV RSTD RAO RDA SPB ZS SEP MI.
  cbn [map app] in FR.
  unfold zshR, shad, SHB in ZS. unfold dsa_shsep, shad, SHB in SEP. destruct SEP as [SEP1 SEP2].
  pose proof (munch_refl [(bv_unsigned sp + 80, bv_unsigned sp + 88)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (repeat_length z8 40) as HLR.
  assert (DSX : R / 8 + 2147450880 + 40 <= bv_unsigned sp + 80 \/ bv_unsigned sp + 88 <= R / 8 + 2147450880) by lia.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  do 6 zstep.
  zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  do 8 zstep.
  rewrite (U_deflate_step.ds_done AOUT DAIN) by lia. rewrite (U_deflate_step.ds_lor1 MV9) by lia.
  rewrite (U_deflate_step.ds_land1 1) by lia.
  if_cases KB2; zify_cond KB2; [exfalso; lia|].
  do 5 zstep. zstep. zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  zstep. zstep. zstep. zstep. if_cases KE; zify_cond KE; [|exfalso; lia].
  do 16 zstep.
  release_frame FR ST (bv_unsigned sp + 288).
  finish.
Qed.

(** Segment 5d, from the feed loop's exit: DXBreak with a marker flush (Z_PARTIAL / SYNC / FULL_FLUSH): the
    drain; inflate's total_out has caught up with deflate's total_in: deflate_step returns 0.  The stall count slot
    (+80) is stored back with its own value; the frame is released. *)
Definition dsa_s5d_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (j0 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R FL CBUF RET FED RM STF AOUT MV9 MADE B4 STD DAIN TT : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      (dsa_frame (dsa_slots R FL RM B4 j0 (wz STD) (wz MV9) (wz AOUT)) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 ->
    ro_cells psegs m (R + 16) [C4 (wz DAIN)] ->
    ro_cells psegs m (R + 160) [C8 (wz TT)] -> ro_cells psegs m (R + 24) [C8 (wz TT)] -> 0 <= TT < 2 ^ 64 ->
    1 <= FL <= 3 -> 0 <= MV9 <= 1 -> 0 <= STD < 2 ^ 31 -> 0 < AOUT < 2 ^ 31 -> DAIN = 0 ->
    (bv_unsigned sp + 288 <= R \/ R + 320 <= lo) ->
    zshR psegs m R 40 -> dsa_shsep (bv_unsigned sp) (bv_unsigned sp + 288) R ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' a6' a7' t0' t1' : word) (m' : mem),
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 288)) gp tp t0' t1' t2 s0x s1x (wz 0) a1' a2' a3 a4 a5 a6' a7'
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ stk psegs m' lo (bv_unsigned sp + 288)
                 /\ munch [(bv_unsigned sp + 80, bv_unsigned sp + 88)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) a0 a1 a2 a3 a4 a5 a6 a7
               (wz FED) (wz (dsa_sh (R + 128))) (wz STF) (wz SHB) (wz CBUF) (wz (R + 128))
               (wz (dsa_sh (R + 248))) (wz (R + 120)) (wz MADE) (wz RET) t3 t4 t5 t6)
          F (wz dsa_exit) fc None m (seg_rom psegs)).

Theorem dsa_s5d_proof : dsa_s5d_stmt.
Proof.
  unfold dsa_s5d_stmt, dsa_exit, dsa_frame, dsa_slots, dsa_sh. intros until TT.
  intros ST LO FR R0 R1 R2 CDA CTO CTI RTT RFL RMV RSTD RAO RDA D1 ZS SEP MI.
  cbn [map app] in FR.
  unfold zshR, shad, SHB in ZS. unfold dsa_shsep, shad, SHB in SEP. destruct SEP as [SEP1 SEP2].
  pose proof (munch_refl [(bv_unsigned sp + 80, bv_unsigned sp + 88)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (repeat_length z8 40) as HLR.
  assert (DSX : R / 8 + 2147450880 + 40 <= bv_unsigned sp + 80 \/ bv_unsigned sp + 88 <= R / 8 + 2147450880) by lia.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  do 6 zstep.
  zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  do 8 zstep.
  rewrite (U_deflate_step.ds_done AOUT DAIN) by lia. rewrite (U_deflate_step.ds_lor1 MV9) by lia.
  rewrite (U_deflate_step.ds_land1 1) by lia.
  if_cases KB2; zify_cond KB2; [exfalso; lia|].
  do 8 zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
  zstep. zstep. zstep. zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
  do 4 zstep. bad_br.
  do 4 zstep. bad_br.
  zstep. zstep. zstep. if_cases KH; zify_cond KH; [|exfalso; lia].
  zstep. if_cases KI; zify_cond KI; [exfalso; lia|].
  do 16 zstep.
  release_frame FR ST (bv_unsigned sp + 288).
  finish.
Qed.

(** Segment 5c, from the feed loop's exit: DXBreak with a marker flush, inflate's total_out behind deflate's
    total_in, inflate not ended: the drain loop begins (s7 = 0 its stall count, s9 = 1024); on to
    inflate_call(r, sp + 180).  The stall count slot (+80) is stored back with its own value. *)
Definition dsa_s5c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (j0 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R FL CBUF RET FED RM STF AOUT MV9 MADE B4 STD DAIN ITOUT DTIN : Z),
    rw_cells psegs m (bv_unsigned sp)
      (dsa_frame (dsa_slots R FL RM B4 j0 (wz STD) (wz MV9) (wz AOUT)) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 ->
    ro_cells psegs m (R + 16) [C4 (wz DAIN)] ->
    ro_cells psegs m (R + 160) [C8 (wz ITOUT)] -> ro_cells psegs m (R + 24) [C8 (wz DTIN)] ->
    0 <= ITOUT < DTIN -> DTIN < 2 ^ 64 -> ro_cells psegs m (R + 256) [C4 (wz 0)] ->
    1 <= FL <= 3 -> 0 <= MV9 <= 1 -> 0 <= STD < 2 ^ 31 -> 0 < AOUT < 2 ^ 31 -> DAIN = 0 ->
    (bv_unsigned sp + 288 <= R \/ R + 320 <= bv_unsigned sp) ->
    zshR psegs m R 40 -> dsa_shsep (bv_unsigned sp) (bv_unsigned sp + 288) R ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' a6' a7' t0' t1' : word) (m' : mem),
                 ms' = MS (mkR (wz dsa_ret3) sp gp tp t0' t1' t2 (wz R) (wz (R + 256)) (wz R)
                               (wz (bv_unsigned sp + 180)) a2' a3 a4 a5 a6' a7'
                               (wz (R + 160)) (wz (dsa_sh (R + 160))) (wz (R + 24)) (wz (dsa_sh (R + 256)))
                               (wz (dsa_sh (R + 24))) (wz 0) (wz (((R + 256) mod 8) + 3)) (wz 1024)
                               (wz RM) (wz RET) t3 t4 t5 t6)
                          F (wz rta_inflate_call_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp)
                      (dsa_frame (dsa_slots R FL RM B4 j0 (wz STD) (wz MV9) (wz AOUT)) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
                 /\ munch [(bv_unsigned sp + 80, bv_unsigned sp + 88)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) a0 a1 a2 a3 a4 a5 a6 a7
               (wz FED) (wz (dsa_sh (R + 128))) (wz STF) (wz SHB) (wz CBUF) (wz (R + 128))
               (wz (dsa_sh (R + 248))) (wz (R + 120)) (wz MADE) (wz RET) t3 t4 t5 t6)
          F (wz dsa_exit) fc None m (seg_rom psegs)).

Theorem dsa_s5c_proof : dsa_s5c_stmt.
Proof.
  unfold dsa_s5c_stmt, dsa_exit, dsa_ret3, dsa_frame, dsa_slots, dsa_sh. intros until DTIN.
  intros FR R0 R1 R2 CDA CTO CTI RTT RTI CIE RFL RMV RSTD RAO RDA D1 ZS SEP MI.
  cbn [map app] in FR.
  unfold zshR, shad, SHB in ZS. unfold dsa_shsep, shad, SHB in SEP. destruct SEP as [SEP1 SEP2].
  pose proof (munch_refl [(bv_unsigned sp + 80, bv_unsigned sp + 88)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (repeat_length z8 40) as HLR.
  assert (DSX : R / 8 + 2147450880 + 40 <= bv_unsigned sp + 80 \/ bv_unsigned sp + 88 <= R / 8 + 2147450880) by lia.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  do 6 zstep.
  zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  do 8 zstep.
  rewrite (U_deflate_step.ds_done AOUT DAIN) by lia. rewrite (U_deflate_step.ds_lor1 MV9) by lia.
  rewrite (U_deflate_step.ds_land1 1) by lia.
  if_cases KB2; zify_cond KB2; [exfalso; lia|].
  do 8 zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
  zstep. zstep. zstep. zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
  do 4 zstep. bad_br.
  do 4 zstep. bad_br.
  zstep. zstep. zstep.
  if_cases KI; zify_cond KI; [exfalso; lia|].
  do 7 zstep. bad_br.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KJ; zify_cond KJ; [exfalso; lia|].
  do 3 zstep.
  rewrite ?UU_rt_cur.land7_mod8 by lia.
  apply evt_done. do 5 eexists. exists m0. 
  split; [unfold rta_inflate_call_entry; reflexivity|].
  assert (EST : Z.land 18446744073709551615 STD = STD).
  { rewrite Z.land_comm. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    apply Z.mod_small. lia. }
  rewrite EST in FR.
  exact (conj FR (conj MU (conj WM MI))).
Qed.

(** Segment 6r: the drain site's inflate_call returned [G] != 0 (stop): deflate_step returns 1.  No memory is
    touched; the frame is released. *)
Definition dsa_s6r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (l : list word) (m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo G : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp -> length l = 22%nat ->
    rw_cells psegs m (bv_unsigned sp) (dsa_frame l m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    G <> 0 -> - 2 ^ 31 <= G < 2 ^ 31 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 288)) gp tp t0 t1 t2 s0x s1x (wz 1) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 288))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz dsa_ret3) fc None m (seg_rom psegs)).

Theorem dsa_s6r_proof : dsa_s6r_stmt.
Proof.
  unfold dsa_s6r_stmt, dsa_ret3, dsa_frame. intros until G.
  intros ST LO LEN FR RG RG2 MI.
  do 22 (destruct l as [|? l]; [cbn in LEN; lia|]).
  destruct l; [|cbn in LEN; lia].
  cbn [map app] in FR.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 17 zstep.
  release_frame FR ST (bv_unsigned sp + 288).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment 6c: the drain site's inflate_call returned 0; the drain stall count (s7) is reset when *moved2 (at
    sp + 180), else counted (at most 1024); inflate's total_out still behind deflate's total_in and inflate not
    ended: round the drain loop to inflate_call(r, sp + 180).  No memory is touched. *)
Definition dsa_s6c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s10 s11 t3 t4 t5 t6 : word)
         (l : list word) (m1 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R S1 MV2 ITOUT DTIN : Z),
    length l = 22%nat ->
    rw_cells psegs m (bv_unsigned sp)
      (dsa_frame l m1 (wz MV2) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 -> zshR psegs m R 40 ->
    ro_cells psegs m (R + 160) [C8 (wz ITOUT)] -> ro_cells psegs m (R + 24) [C8 (wz DTIN)] ->
    0 <= ITOUT < DTIN -> DTIN < 2 ^ 64 -> ro_cells psegs m (R + 256) [C4 (wz 0)] ->
    0 <= MV2 < 2 ^ 31 -> 0 <= S1 < 2 ^ 31 -> (MV2 = 0 -> S1 < 1024) ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz dsa_ret3) sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) (wz R)
                               (wz (bv_unsigned sp + 180)) a2 a3 a4 a5 a6 a7
                               (wz (R + 160)) (wz (dsa_sh (R + 160))) (wz (R + 24)) (wz (dsa_sh (R + 256)))
                               (wz (dsa_sh (R + 24))) (wz (U_deflate_step.ds_stall MV2 S1))
                               (wz (((R + 256) mod 8) + 3)) (wz 1024) s10 s11 t3 t4 t5 t6)
                          F (wz rta_inflate_call_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) (wz 0) a1 a2 a3 a4 a5 a6 a7
               (wz (R + 160)) (wz (dsa_sh (R + 160))) (wz (R + 24)) (wz (dsa_sh (R + 256)))
               (wz (dsa_sh (R + 24))) (wz S1) (wz (((R + 256) mod 8) + 3)) (wz 1024) s10 s11 t3 t4 t5 t6)
          F (wz dsa_ret3) fc None m (seg_rom psegs)).

Theorem dsa_s6c_proof : dsa_s6c_stmt.
Proof.
  unfold dsa_s6c_stmt, dsa_ret3, dsa_frame, dsa_sh. intros until DTIN.
  intros LEN FR R0 R1 R2 ZS CTO CTI RTO RTI CIE RMV RS1 RSS.
  do 22 (destruct l as [|? l]; [cbn in LEN; lia|]).
  destruct l; [|cbn in LEN; lia].
  cbn [map app] in FR.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KB; zify_cond KB.
  - zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
    zstep. dsa_sw.
    zstep. zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
    zstep. zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
    zstep. zstep. zstep. if_cases KF; zify_cond KF; [|exfalso; lia].
    zstep. zstep. if_cases KG; zify_cond KG; [exfalso; lia|].
    zstep. rewrite ?U_run_init.ri_sx32_small by lia.
    zstep. if_cases KH; zify_cond KH; [exfalso; lia|].
    do 3 zstep.
    replace (U_deflate_step.ds_stall MV2 S1) with (S1 + 1)
      by (unfold U_deflate_step.ds_stall; destruct (Z.eqb_spec MV2 0); [reflexivity | exfalso; lia]).
    apply evt_done. reflexivity.
  - zstep. zstep.
    zstep. zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
    zstep. zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
    zstep. zstep. zstep. if_cases KF; zify_cond KF; [|exfalso; lia].
    zstep. zstep. if_cases KG; zify_cond KG; [exfalso; lia|].
    zstep. rewrite ?U_run_init.ri_sx32_small by lia.
    zstep. if_cases KH; zify_cond KH; [exfalso; lia|].
    do 3 zstep.
    replace (U_deflate_step.ds_stall MV2 S1) with 0
      by (unfold U_deflate_step.ds_stall; destruct (Z.eqb_spec MV2 0); [exfalso; lia | reflexivity]).
    apply evt_done. reflexivity.
Qed.

(** Segment 6e: the drain site's inflate_call returned 0 (stall count checked as in 6c); inflate's total_out has
    caught up with deflate's total_in: deflate_step returns 0.  No memory is touched; the frame is released. *)
Definition dsa_s6e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s10 s11 t3 t4 t5 t6 : word)
         (l : list word) (m1 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R S1 MV2 TT : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp -> length l = 22%nat ->
    rw_cells psegs m (bv_unsigned sp)
      (dsa_frame l m1 (wz MV2) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 -> zshR psegs m R 40 ->
    ro_cells psegs m (R + 160) [C8 (wz TT)] -> ro_cells psegs m (R + 24) [C8 (wz TT)] -> 0 <= TT < 2 ^ 64 ->
    0 <= MV2 < 2 ^ 31 -> 0 <= S1 < 2 ^ 31 -> (MV2 = 0 -> S1 < 1024) ->
    (bv_unsigned sp + 288 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists a1' : word,
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 288)) gp tp t0 t1 t2 s0x s1x (wz 0) a1' a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 288))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) (wz 0) a1 a2 a3 a4 a5 a6 a7
               (wz (R + 160)) (wz (dsa_sh (R + 160))) (wz (R + 24)) (wz (dsa_sh (R + 256)))
               (wz (dsa_sh (R + 24))) (wz S1) (wz (((R + 256) mod 8) + 3)) (wz 1024) s10 s11 t3 t4 t5 t6)
          F (wz dsa_ret3) fc None m (seg_rom psegs)).

Theorem dsa_s6e_proof : dsa_s6e_stmt.
Proof.
  unfold dsa_s6e_stmt, dsa_ret3, dsa_frame, dsa_sh. intros until TT.
  intros ST LO LEN FR R0 R1 R2 ZS CTO CTI RTT RMV RS1 RSS D1 MI.
  do 22 (destruct l as [|? l]; [cbn in LEN; lia|]).
  destruct l; [|cbn in LEN; lia].
  cbn [map app] in FR.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KB; zify_cond KB.
  - zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
    zstep. dsa_sw.
    zstep. zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
    zstep. zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
    zstep. zstep. zstep. if_cases KF; zify_cond KF; [exfalso; lia|].
    zstep. zstep. if_cases KG; zify_cond KG; [exfalso; lia|].
    do 16 zstep.
    release_frame FR ST (bv_unsigned sp + 288).
    apply evt_done. eexists. split; [reflexivity | exact ST].
  - zstep. zstep.
    zstep. zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
    zstep. zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
    zstep. zstep. zstep. if_cases KF; zify_cond KF; [exfalso; lia|].
    zstep. zstep. if_cases KG; zify_cond KG; [exfalso; lia|].
    do 16 zstep.
    release_frame FR ST (bv_unsigned sp + 288).
    apply evt_done. eexists. split; [reflexivity | exact ST].
Qed.
