(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ZL2W/UU_deflate_step.v: deflate_step's statements for zlib-compress_roundtrip_full_fuzzer-repro-ubsan, written by a STATEMENT unit from the frozen plain file U_deflate_step.v (md5                                 ).
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
   *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_piece Core.ZL2W.U_run_init Core.ZL2W.U_inflate_call Core.ZL2W.U_cells_conv
  Core.ZL2W.U_deflate_step Core.ZL2W.UU_rt_cur Core.ZL2W.UU_run_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.


Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageU.rtu_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** deflate_step at         in the UBSan image: 187 instructions, frame 160: sp+0 spare, sp+8 flush - 1, sp+16 (flush =
    Z_FINISH), sp+24 &r->ds, sp+32 the deflate stall count (stored before every deflate call), sp+40 the moved flag,
    sp+48 / sp+52 the two inflate_call sites' *moved, then s11 .. s0, ra.  The feed stall limit is s10 = 1023 (bltu);
    the drain stall limit is s2 = 1023.  UBSan: [r] alignment (and a0,s0,7), pl null/alignment, ni = 0, pointer
    overflow and the null check of cbuf + fed: unimp        , excluded by premises; abort         at        . *)
Definition dsu_ret1 : Z := (symaddr (Symbols.Ubsan.s_deflate_step + 0xb4)%Z).   (* after jal deflate *)
Definition dsu_ret2 : Z := (symaddr (Symbols.Ubsan.s_deflate_step + 0x1a4)%Z).   (* after jal inflate_call, feed loop *)
Definition dsu_ret3 : Z := (symaddr (Symbols.Ubsan.s_deflate_step + 0x26c)%Z).   (* after jal inflate_call, drain loop *)
Definition dsu_feed : Z := (symaddr (Symbols.Ubsan.s_deflate_step + 0xfc)%Z).   (* the feed loop's head *)
Definition dsu_exit : Z := (symaddr (Symbols.Ubsan.s_deflate_step + 0x1c4)%Z).   (* the feed loop's exit *)
Definition dsu_deflate : Z := (symaddr Symbols.Ubsan.s_deflate).

(** snez cbuf *)
Definition dsu_nz (c : Z) : Z := if c =? 0 then 0 else 1.

Definition dsu_frame (l0 l1 l2 l3 l4 l5 : word) (m1 m2 : word)
  (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list cell :=
  [C8 l0; C8 l1; C8 l2; C8 l3; C8 l4; C8 l5; C4 m1; C4 m2; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4;
   C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma dsu_lxor_m : forall x, 0 <= x < 2 ^ 64 -> Z.lxor x 18446744073709551615 = 18446744073709551615 - x.
Proof.
  intros x H. rewrite lnot_mod64 by lia. unfold Z.lnot. lia.
Qed.

Lemma dsu_nullck (C F : Z) : 0 <= C -> 0 <= F -> (C = 0 -> F = 0) ->
  Z.lxor (dsu_nz C mod 18446744073709551616) (Z.b2z (F + C <? 1)) = 0 -> False.
Proof.
  intros HC HF HZ H. destruct (Z.eqb_spec C 0) as [E|E].
  - subst C. assert (F = 0) by (apply HZ; reflexivity). subst F.
    unfold dsu_nz in H. vm_compute in H. discriminate H.
  - assert (Hn : dsu_nz C mod 18446744073709551616 = 1).
    { unfold dsu_nz. apply Z.eqb_neq in E. rewrite E. reflexivity. }
    assert (Hb : Z.b2z (F + C <? 1) = 0).
    { destruct (Z.ltb_spec (F + C) 1) as [L|L]; [lia | reflexivity]. }
    rewrite Hn, Hb in H. vm_compute in H. discriminate H.
Qed.

Lemma dsu_zx_ni : forall x, 1 <= x <= 8 -> bv_unsigned (zx32 (wz x)) = 0 -> False.
Proof.
  intros x Hx H. rewrite (U_inflate_call.ic_zx32_small x) in H by lia. rewrite unsigned_lit in H by lia. lia.
Qed.

Lemma dsu_nz_b2z : forall c, 0 <= c -> dsu_nz c = Z.b2z (0 <? c).
Proof.
  intros c H. unfold dsu_nz. destruct (Z.eqb_spec c 0) as [E|E]; destruct (Z.ltb_spec 0 c); cbn; try reflexivity; lia.
Qed.

(* helper lemmas (                plain walk) *)
Lemma ds_swrap32 : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ (Z.of_N 32 - 1)) with (2 ^ 31). change (2 ^ Z.of_N 32) with (2 ^ 32).
  change (2 ^ 32 / 2) with (2 ^ 31).
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma ds_flm1 : forall FL, 0 <= FL <= 5 ->
  (FL + -1) mod 18446744073709551616 = if FL =? 0 then 18446744073709551615 else FL - 1.
Proof.
  intros FL H. destruct (Z.eqb_spec FL 0) as [->|NE]; [reflexivity|]. apply Z.mod_small. lia.
Qed.

Lemma ds_seqz4 : forall FL, 0 <= FL <= 5 -> ((FL + -4) mod 18446744073709551616 <? 1) = (FL =? 4).
Proof.
  intros FL H. destruct (Z.eqb_spec FL 4) as [->|NE]; [reflexivity|]. apply Z.ltb_ge.
  assert (C : FL < 4 \/ FL = 5) by lia. destruct C as [L|E].
  - rewrite <- (Z.mod_add (FL + -4) 1 18446744073709551616) by lia. rewrite Z.mod_small by lia. lia.
  - subst FL. rewrite Z.mod_small by lia. lia.
Qed.

Lemma ds_room_cases : forall FL ROOM, 0 <= FL <= 5 -> 0 <= ROOM < 2 ^ 31 ->
  U_deflate_step.ds_room FL ROOM = if (1 <=? FL) && (FL <=? 3) then Z.max ROOM 7 else ROOM.
Proof.
  intros FL ROOM HF HR. unfold U_deflate_step.ds_room.
  destruct (Z.eqb_spec FL 1), (Z.eqb_spec FL 2), (Z.eqb_spec FL 3), (Z.ltb_spec ROOM 7),
    (Z.leb_spec 1 FL), (Z.leb_spec FL 3); cbn [orb andb]; lia.
Qed.

Lemma ds_moved_nz : forall k a b, k <> 0 -> U_inflate_call.ic_moved k a b = 1.
Proof. intros k a b H. unfold U_inflate_call.ic_moved. destruct (Z.eqb_spec k 0); [contradiction | reflexivity]. Qed.

Local Ltac ds_sw :=
  repeat match goal with
         | |- context [bv_swrap 32 (?x + 0)] => rewrite (Z.add_0_r x)
         | |- context [bv_swrap 32 ?x] => rewrite (ds_swrap32 x) by lia
         end.

Lemma ds_notdone : forall AOUT DAIN, AOUT = 0 \/ DAIN <> 0 -> 0 <= AOUT -> 0 <= DAIN ->
  Z.land (Z.b2z (0 <? AOUT)) (Z.b2z (DAIN <? 1)) = 0.
Proof.
  intros AOUT DAIN K HA HD. destruct (Z.ltb_spec 0 AOUT), (Z.ltb_spec DAIN 1); cbn; try reflexivity; lia.
Qed.

Lemma ds_done : forall AOUT DAIN, AOUT <> 0 -> DAIN = 0 -> 0 <= AOUT ->
  Z.land (Z.b2z (0 <? AOUT)) (Z.b2z (DAIN <? 1)) = 1.
Proof.
  intros AOUT DAIN K HD HA. subst DAIN. destruct (Z.ltb_spec 0 AOUT); [reflexivity | lia].
Qed.

Lemma ds_land1 : forall x, 0 <= x <= 1 -> Z.land x 1 = x.
Proof. intros x H. assert (C : x = 0 \/ x = 1) by lia. destruct C as [-> | ->]; reflexivity. Qed.

Lemma ds_lor1 : forall x, 0 <= x <= 1 -> Z.lor 1 x = 1.
Proof. intros x H. assert (C : x = 0 \/ x = 1) by lia. destruct C as [-> | ->]; reflexivity. Qed.

Lemma ds_land_all : forall x, 0 <= x < 2 ^ 64 -> Z.land 18446744073709551615 x = x.
Proof.
  intros x H. rewrite Z.land_comm. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.


Ltac zsl := zstep; try fix_lit_store.

Lemma dsu_xor1 : forall x y, (x = 0 \/ x = 1) -> (y = 0 \/ y = 1) -> Z.lxor x y <> 0 -> Z.lxor x y = 1.
Proof. intros x y Hx Hy H. destruct Hx as [-> | ->]; destruct Hy as [-> | ->]; first [reflexivity | (exfalso; apply H; reflexivity)]. Qed.

Lemma dsu_nz_mod01 : forall c, dsu_nz c mod 18446744073709551616 = 0 \/ dsu_nz c mod 18446744073709551616 = 1.
Proof. intros c. unfold dsu_nz. destruct (c =? 0) eqn:E; [left | right]; reflexivity. Qed.

Lemma dsu_b2z01 : forall b : bool, Z.b2z b = 0 \/ Z.b2z b = 1.
Proof. intros b. destruct b; [right | left]; reflexivity. Qed.

(** Segment 1: entry to deflate's entry (through the loop head        ): ds.next_in = p, ds.avail_in = n,
    ds.next_out = cbuf, ds.avail_out = droom(flush, room); s1 = flush, s2 = n, s4 = &ds, s5 = the room,
    s6 = (flush = Z_FINISH), s7 = 1, s10 = 1023; the deflate stall count 0 is saved at sp+32.  [r] is 8-aligned. *)
Definition dsu_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (x0 x1 x2 x3 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R P N FL ROOM CBUF : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 160 ->
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 ->
    rw_cells psegs m (R + 8) [C8 x0; C4 x1] -> rw_cells psegs m (R + 32) [C8 x2; C4 x3] ->
    ro_cells psegs m (R + 232) [C8 (wz CBUF)] ->
    0 <= P < 2 ^ 64 -> 0 <= N < 2 ^ 31 -> 0 <= FL <= 5 -> 0 <= ROOM < 2 ^ 31 -> 0 <= CBUF < 2 ^ 64 ->
    (bv_unsigned sp <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (l0 l5 m1 m2 : word) (m' : mem),
                 ms' = MS (mkR (wz dsu_ret1) (wz (bv_unsigned sp - 160)) gp tp t0 t1 t2 (wz R) (wz FL) (wz (R + 8))
                               (wz FL) (wz N) (wz 0) (wz ROOM) a5 a6 a7 (wz N) s3 (wz (R + 8))
                               (wz (U_deflate_step.ds_room FL ROOM)) (wz (Z.b2z (FL =? 4))) (wz 1) s8 s9 (wz 1023) s11
                               t3 t4 t5 t6)
                          F (wz dsu_deflate) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 160)
                      (dsu_frame l0 (wz (FL - 1)) (wz (Z.b2z (FL =? 4))) (wz (R + 8)) (wz 0) l5 m1 m2
                                 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
                 /\ stk psegs m' lo (bv_unsigned sp - 160)
                 /\ rw_cells psegs m' (R + 8) [C8 (wz P); C4 (wz N)]
                 /\ rw_cells psegs m' (R + 32) [C8 (wz CBUF); C4 (wz (U_deflate_step.ds_room FL ROOM))]
                 /\ munch [(bv_unsigned sp - 160, bv_unsigned sp); (R + 8, R + 20); (R + 32, R + 44)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) (wz P) (wz N) (wz FL) (wz ROOM) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz rtu_deflate_step_entry) fc None m (seg_rom psegs)).

Theorem dsu_s1_proof : dsu_s1_stmt.
Proof.
  unfold dsu_s1_stmt, rtu_deflate_step_entry, dsu_ret1, dsu_deflate, dsu_frame. intros until CBUF.
  intros ST LO R0 R1 R8 CIN COUT CCB RP RN RFL RRM RCB D1 MI.
  pose proof (munch_refl [(bv_unsigned sp - 160, bv_unsigned sp); (R + 8, R + 20); (R + 32, R + 44)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 160%nat ST.
  assert (DJ8 : R + 240 <= bv_unsigned sp + -160 + Z.of_nat 8 \/ bv_unsigned sp + -160 + Z.of_nat 8 + 8 <= R + 232) by lia.
  assert (DJ16 : R + 240 <= bv_unsigned sp + -160 + Z.of_nat 16 \/ bv_unsigned sp + -160 + Z.of_nat 16 + 8 <= R + 232) by lia.
  assert (DJ24 : R + 240 <= bv_unsigned sp + -160 + Z.of_nat 24 \/ bv_unsigned sp + -160 + Z.of_nat 24 + 8 <= R + 232) by lia.
  assert (DJ32 : R + 240 <= bv_unsigned sp + -160 + Z.of_nat 32 \/ bv_unsigned sp + -160 + Z.of_nat 32 + 8 <= R + 232) by lia.
  assert (DJ40 : R + 240 <= bv_unsigned sp + -160 + Z.of_nat 40 \/ bv_unsigned sp + -160 + Z.of_nat 40 + 8 <= R + 232) by lia.
  do 14 zstep.
  do 4 zstep. rewrite (ds_swrap32 (FL + -1)) by lia.
  zstep. zstep. if_cases KA; zify_cond KA; [| zstep].
  all: zstep; zstep; if_cases KB; zify_cond KB; [| zstep].
  all: zstep; zstep; zstep; if_cases KC; zify_cond KC; [rewrite ?UU_rt_cur.land7_mod8 in KC by lia; exfalso; lia|].
  all: do 18 zsl.
  all: pose proof (ds_flm1 FL RFL) as EF; pose proof (ds_room_cases FL ROOM RFL RRM) as ER.
  all: rewrite !U_run_init.ri_sx32_small by lia; rewrite (ds_seqz4 FL RFL) in *.
  all: match goal with H : rw_cells _ _ (bv_unsigned _ + -160) _ |- _ =>
         pose proof (U_cells_conv.cc_cb8 _ _ _ [] _ _ H) as FR1; cbn [app] in FR1;
         destruct (U_cells_conv.cc_cb16 _ _ _ [_; _; _; _; _] _ _ FR1) as (w8 & mm1 & mm2 & FR2); cbn [app] in FR2; clear H FR1 end.
  all: first
    [ replace (U_deflate_step.ds_room FL ROOM) with ROOM
        by (rewrite ER; rewrite EF in KB; revert KB;
            destruct (Z.eqb_spec FL 0), (Z.leb_spec 1 FL), (Z.leb_spec FL 3); cbn [andb]; intro KB; lia)
    | replace (U_deflate_step.ds_room FL ROOM) with 7
        by (rewrite ER; rewrite EF in KB; revert KB;
            destruct (Z.eqb_spec FL 0), (Z.leb_spec 1 FL), (Z.leb_spec FL 3); cbn [andb]; intro KB; lia) ].
  all: apply evt_done; do 5 eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|].
  all: split; [eassumption|]; split; eassumption.
Qed.

(** Segment 2: deflate returned [RET] (checked: RET = (flush = Z_FINISH), Z_BUF_ERROR or Z_OK); made = room -
    avail_out; moved = made != 0 || ds.avail_in changed, stored at sp+40; on to the feed loop's head with fed = 0
    and the feed stall count 0. *)
Definition dsu_s2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s8 s9 s11 t3 t4 t5 t6 : word)
         (l0 l1 l2 l3 l4 l5 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R FL RET B4 AIN0 AIN1 AOUT RM CBUF : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (dsu_frame l0 l1 l2 l3 l4 l5 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    ro_cells psegs m (R + 16) [C4 (wz AIN1)] -> ro_cells psegs m (R + 40) [C4 (wz AOUT)] ->
    ro_cells psegs m (R + 232) [C8 (wz CBUF)] ->
    (RET = B4 \/ RET = -5 \/ RET = 0) -> 0 <= B4 <= 1 ->
    0 <= AIN0 < 2 ^ 31 -> 0 <= AIN1 < 2 ^ 31 -> 0 <= AOUT <= RM -> RM < 2 ^ 31 -> 0 <= CBUF < 2 ^ 64 ->
    (bv_unsigned sp + 160 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a0' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz FL) a0' a1 a2 a3 a4 a5 a6 a7 (wz 0) (wz RET) (wz 0)
                               (wz RM) (wz (RM - AOUT)) (wz 1) (wz AOUT) (wz (dsu_nz CBUF)) (wz 1023) (wz CBUF)
                               t3 t4 t5 t6)
                          F (wz dsu_feed) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp)
                      (dsu_frame l0 l1 l2 l3 l4 (wz (U_inflate_call.ic_moved (RM - AOUT) AIN1 AIN0)) m1 m2
                                 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(bv_unsigned sp + 40, bv_unsigned sp + 48)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz FL) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz AIN0) s3 (wz (R + 8)) (wz RM)
               (wz B4) (wz 1) s8 s9 (wz 1023) s11 t3 t4 t5 t6)
          F (wz dsu_ret1) fc None m (seg_rom psegs)).

Theorem dsu_s2_proof : dsu_s2_stmt.
Proof.
  unfold dsu_s2_stmt, dsu_ret1, dsu_feed, dsu_frame. intros until CBUF.
  intros ST LO FR R0 R1 CAI CAO CCB RRET RB4 RA0 RA1 RAO RRM RCB D1 MI.
  pose proof (munch_refl [(bv_unsigned sp + 40, bv_unsigned sp + 48)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. if_cases KA; zify_cond KA;
    [| zstep; zstep; if_cases KA2; zify_cond KA2; [| zstep; if_cases KA3; zify_cond KA3; [exfalso; lia|] ] ].
  all: zstep; zstep; rewrite (U_inflate_call.ic_zx32_small AOUT) by lia.
  all: if_cases KB; zify_cond KB;
    [ do 7 zsl; rewrite (ds_moved_nz (RM - AOUT) AIN1 AIN0) by lia
    | do 3 zsl;
      rewrite !U_run_init.ri_sx32_small by lia; rewrite unsigned_lit by lia;
      rewrite (U_inflate_call.ic_moved0 AIN1 AIN0) by lia;
      do 7 zsl; replace (RM - AOUT) with 0 by lia ].
  all: rewrite (dsu_nz_b2z CBUF) by lia.
  all: apply evt_done; do 2 eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.

(** Segment 3f, from the feed loop's head: is.avail_in = 0 and fed < made, so the next piece goes in:
    n = min(pl->i[ik % ni].in, made - fed); is.next_in = cbuf + fed, is.avail_in = n, fed += n; inflate not ended;
    on to inflate_call(r, &moved1 = sp+48).  UBSan: pl non-null and 8-aligned, ni != 0, no pointer overflow in
    pl + 240 + 24 * (ik % ni) and cbuf + fed, and the null check (cbuf = 0 -> fed = 0). *)
Definition dsu_s3f_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (l0 l1 l2 l3 l4 l5 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xni : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R FL CBUF RET FED RM STF AOUT MADE PL IK NI SIN : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (dsu_frame l0 l1 l2 l3 l4 l5 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 -> 0 < PL -> PL mod 8 = 0 -> PL + 432 <= 2 ^ 64 ->
    ro_cells psegs m R [C8 (wz PL)] -> ro_cells psegs m (R + 248) [C8 (wz IK)] ->
    ro_cells psegs m (PL + 40) [C4 (wz NI)] -> ro_cells psegs m (PL + 24 * (IK mod NI) + 240) [C8 (wz SIN)] ->
    rw_cells psegs m (R + 120) [C8 xni; C4 (wz 0)] -> ro_cells psegs m (R + 256) [C4 (wz 0)] ->
    1 <= NI <= 8 -> 0 <= IK < 2 ^ 64 -> 1 <= SIN < 2 ^ 64 ->
    0 <= FED < MADE -> MADE < 2 ^ 31 -> 0 <= CBUF -> CBUF + MADE < 2 ^ 64 -> (CBUF = 0 -> FED = 0) ->
    (bv_unsigned sp + 160 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz dsu_ret2) sp gp tp t0 t1 t2 (wz R) (wz FL) (wz R) (wz (bv_unsigned sp + 48))
                               (wz (MADE - FED)) (wz 1) a4 a5 a6 a7 (wz STF) (wz RET)
                               (wz (Z.min SIN (MADE - FED) + FED)) (wz RM) (wz MADE) (wz 1) (wz AOUT)
                               (wz (dsu_nz CBUF)) (wz 1023) (wz CBUF) t3 t4 t5 t6)
                          F (wz rtu_inflate_call_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 120) [C8 (wz (CBUF + FED)); C4 (wz (Z.min SIN (MADE - FED)))]
                 /\ rw_cells psegs m' (bv_unsigned sp)
                      (dsu_frame l0 l1 l2 l3 l4 l5 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 120, R + 132)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz FL) a0 a1 a2 a3 a4 a5 a6 a7 (wz STF) (wz RET) (wz FED) (wz RM)
               (wz MADE) (wz 1) (wz AOUT) (wz (dsu_nz CBUF)) (wz 1023) (wz CBUF) t3 t4 t5 t6)
          F (wz dsu_feed) fc None m (seg_rom psegs)).

Theorem dsu_s3f_proof : dsu_s3f_stmt.
Proof.
  unfold dsu_s3f_stmt, dsu_feed, dsu_ret2, rtu_inflate_call_entry, dsu_frame. intros until SIN.
  intros ST LO FR R0 R1 P0 P8 P1 CPL CIK CNI CSIN CIN CIE RNI RIK RSIN RFED RMADE RCB RCBM RZ D1 MI.
  pose proof (Z.mod_pos_bound IK NI ltac:(lia)) as RIX.
  pose proof (munch_refl [(R + 120, R + 132)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  replace (PL + 24 * (IK mod NI) + 240) with (PL + 240 + 24 * (IK mod NI)) in CSIN by lia.
  assert (RSIN2 : ov_read_bytes psegs m (wz (PL + 240 + 24 * (IK mod NI))) 8 = Some (cbytes (C8 (wz SIN)))).
  { eapply (ro_cells_read_at psegs m _ _ 0 (C8 (wz SIN)) 8); [exact CSIN | reflexivity | reflexivity | unfold wa; cbn; f_equal; lia]. }
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  zstep. zstep. if_cases KD; zify_cond KD; [exfalso; rewrite ?UU_rt_cur.land7_mod8 in KD by lia; lia|].
  zstep. zstep. if_cases KE; zify_cond KE; [exfalso; exact (dsu_zx_ni NI RNI KE)|].
  do 7 zstep. rewrite (U_inflate_call.ic_remu_zx32 IK NI) by lia. rewrite (U_inflate_call.ic_times24 (IK mod NI)) by lia.
  zstep. if_cases KF; zify_cond KF; [exfalso; rewrite dsu_lxor_m in KF by lia; lia|].
  zstep. zstep. if_cases KG; zify_cond KG; [exfalso; lia|].
  zstep. zstep. zstep. if_cases KH; zify_cond KH; [exfalso; exact (dsu_nullck CBUF FED RCB (proj1 RFED) RZ KH)|].
  zstep. zstep. zstep. zstep. if_cases KM; zify_cond KM;
    [ rewrite (Z.min_l SIN (MADE - FED)) by lia | zstep; rewrite (Z.min_r SIN (MADE - FED)) by lia ].
  all: do 4 zsl.
  all: match goal with |- context [bv_swrap 32 (?x + 0)] => rewrite (Z.add_0_r x); rewrite (ds_swrap32 x) by lia end.
  all: zstep; if_cases KI; zify_cond KI; [ | exfalso; lia ].
  all: zstep; zstep; if_cases KJ; zify_cond KJ; [exfalso; apply KJ; first [reflexivity | vm_compute; reflexivity] | ].
  all: do 3 zstep.
  all: rewrite (dsu_xor1 _ _ (dsu_nz_mod01 CBUF) (dsu_b2z01 (FED + CBUF <? 1)) KH).
  all: apply evt_done; eexists; split; [reflexivity|].
  all: try rewrite (Z.add_comm CBUF FED).
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; eassumption.

Qed.

(** Segment 3i, from the feed loop's head: is.avail_in != 0 (inflate still has input); inflate not ended; on to
    inflate_call(r, &moved1).  No memory is touched. *)
Definition dsu_s3i_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R FL CBUF RET FED RM STF AOUT MADE IAIN : Z),
    0 <= R -> R + 320 <= 2 ^ 64 ->
    ro_cells psegs m (R + 128) [C4 (wz IAIN)] -> 1 <= IAIN < 2 ^ 31 -> ro_cells psegs m (R + 256) [C4 (wz 0)] ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz dsu_ret2) sp gp tp t0 t1 t2 (wz R) (wz FL) (wz R) (wz (bv_unsigned sp + 48)) a2 a3
                               a4 a5 a6 a7 (wz STF) (wz RET) (wz FED) (wz RM) (wz MADE) (wz 1) (wz AOUT)
                               (wz (dsu_nz CBUF)) (wz 1023) (wz CBUF) t3 t4 t5 t6)
                          F (wz rtu_inflate_call_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz FL) a0 a1 a2 a3 a4 a5 a6 a7 (wz STF) (wz RET) (wz FED) (wz RM)
               (wz MADE) (wz 1) (wz AOUT) (wz (dsu_nz CBUF)) (wz 1023) (wz CBUF) t3 t4 t5 t6)
          F (wz dsu_feed) fc None m (seg_rom psegs)).

Theorem dsu_s3i_proof : dsu_s3i_stmt.
Proof.
  unfold dsu_s3i_stmt, dsu_feed, dsu_ret2, rtu_inflate_call_entry. intros until IAIN.
  intros R0 R1 CAI RAI CIE.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. ds_sw.
  zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment 3x, from the feed loop's head: is.avail_in = 0, all made bytes fed, deflate did not end: on to the
    loop's exit (       ).  No memory is touched. *)
Definition dsu_s3x_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R FL CBUF RET FED RM STF AOUT MADE : Z),
    0 <= R -> R + 320 <= 2 ^ 64 ->
    ro_cells psegs m (R + 128) [C4 (wz 0)] -> FED = MADE -> 0 <= MADE < 2 ^ 31 ->
    RET <> 1 -> - 2 ^ 31 <= RET < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz FL) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz STF) (wz RET)
                               (wz FED) (wz RM) (wz MADE) (wz 1) (wz AOUT) (wz (dsu_nz CBUF)) (wz 1023) (wz CBUF)
                               t3 t4 t5 t6)
                          F (wz dsu_exit) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz FL) a0 a1 a2 a3 a4 a5 a6 a7 (wz STF) (wz RET) (wz FED) (wz RM)
               (wz MADE) (wz 1) (wz AOUT) (wz (dsu_nz CBUF)) (wz 1023) (wz CBUF) t3 t4 t5 t6)
          F (wz dsu_feed) fc None m (seg_rom psegs)).

Theorem dsu_s3x_proof : dsu_s3x_stmt.
Proof.
  unfold dsu_s3x_stmt, dsu_feed, dsu_exit. intros until MADE.
  intros R0 R1 CAI EF RM0 RNE RRET. subst FED.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  zstep. ds_sw.
  zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
  zstep. if_cases KE; zify_cond KE; [|exfalso; lia].
  apply evt_done. reflexivity.
Qed.

(** Segment 3e, from the feed loop's head: all made bytes fed, deflate ended (Z_STREAM_END) and so has inflate:
    deflate_step returns 0 (go on).  No memory is touched; the frame is released. *)
Definition dsu_s3e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (l0 l1 l2 l3 l4 l5 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R FL CBUF FED RM STF AOUT MADE IE : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (dsu_frame l0 l1 l2 l3 l4 l5 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    ro_cells psegs m (R + 128) [C4 (wz 0)] -> FED = MADE -> 0 <= MADE < 2 ^ 31 ->
    ro_cells psegs m (R + 256) [C4 (wz IE)] -> 1 <= IE < 2 ^ 31 ->
    (bv_unsigned sp + 160 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 160)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 160))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz FL) a0 a1 a2 a3 a4 a5 a6 a7 (wz STF) (wz 1) (wz FED) (wz RM)
               (wz MADE) (wz 1) (wz AOUT) (wz (dsu_nz CBUF)) (wz 1023) (wz CBUF) t3 t4 t5 t6)
          F (wz dsu_feed) fc None m (seg_rom psegs)).

Theorem dsu_s3e_proof : dsu_s3e_stmt.
Proof.
  unfold dsu_s3e_stmt, dsu_feed, dsu_frame. intros until IE.
  intros ST LO FR R0 R1 CAI EF RM0 CIE RIE D1 MI. subst FED.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  zstep. ds_sw.
  zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
  zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KF; zify_cond KF; [|exfalso; lia].
  do 17 zstep.
  release_frame FR ST (bv_unsigned sp + 160).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment 3c, from the feed loop's head: all made bytes fed, deflate ended, inflate not yet: on to
    inflate_call(r, &moved1) to drain inflate's output.  No memory is touched. *)
Definition dsu_s3c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R FL CBUF FED RM STF AOUT MADE : Z),
    0 <= R -> R + 320 <= 2 ^ 64 ->
    ro_cells psegs m (R + 128) [C4 (wz 0)] -> FED = MADE -> 0 <= MADE < 2 ^ 31 ->
    ro_cells psegs m (R + 256) [C4 (wz 0)] ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz dsu_ret2) sp gp tp t0 t1 t2 (wz R) (wz FL) (wz R) (wz (bv_unsigned sp + 48)) a2 a3
                               a4 a5 a6 a7 (wz STF) (wz 1) (wz FED) (wz RM) (wz MADE) (wz 1) (wz AOUT)
                               (wz (dsu_nz CBUF)) (wz 1023) (wz CBUF) t3 t4 t5 t6)
                          F (wz rtu_inflate_call_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz FL) a0 a1 a2 a3 a4 a5 a6 a7 (wz STF) (wz 1) (wz FED) (wz RM)
               (wz MADE) (wz 1) (wz AOUT) (wz (dsu_nz CBUF)) (wz 1023) (wz CBUF) t3 t4 t5 t6)
          F (wz dsu_feed) fc None m (seg_rom psegs)).

Theorem dsu_s3c_proof : dsu_s3c_stmt.
Proof.
  unfold dsu_s3c_stmt, dsu_feed, dsu_ret2, rtu_inflate_call_entry. intros until MADE.
  intros R0 R1 CAI EF RM0 CIE. subst FED.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  zstep. ds_sw.
  zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
  zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KF; zify_cond KF; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment 4r: the feed site's inflate_call returned [G] != 0 (stop): deflate_step returns 1.  No memory is
    touched; the frame is released. *)
Definition dsu_s4r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (l0 l1 l2 l3 l4 l5 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo G : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (dsu_frame l0 l1 l2 l3 l4 l5 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    G <> 0 -> - 2 ^ 31 <= G < 2 ^ 31 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 160)) gp tp t0 t1 t2 s0x s1x (wz 1) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 160))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz dsu_ret2) fc None m (seg_rom psegs)).

Theorem dsu_s4r_proof : dsu_s4r_stmt.
Proof.
  unfold dsu_s4r_stmt, dsu_ret2, dsu_frame. intros until G.
  intros ST LO FR RG RG2 MI.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 16 zstep.
  release_frame FR ST (bv_unsigned sp + 160).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment 4g: the feed site's inflate_call returned 0 (go on); the feed stall count is reset when *moved1 (sp+48),
    else counted (at most 1023 before it); back to the feed loop's head.  No memory is touched. *)
Definition dsu_s4g_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (l0 l1 l2 l3 l4 l5 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R FL CBUF RET FED RM STF AOUT MADE MV1 : Z),
    rw_cells psegs m (bv_unsigned sp)
      (dsu_frame l0 l1 l2 l3 l4 l5 (wz MV1) m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= MV1 < 2 ^ 31 -> 0 <= STF < 2 ^ 31 -> (MV1 = 0 -> STF < 1024) ->
    evt psegs (fun ms' => exists a0' : word,
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz FL) a0' a1 a2 a3 a4 a5 a6 a7
                               (wz (U_deflate_step.ds_stall MV1 STF)) (wz RET) (wz FED) (wz RM) (wz MADE) (wz 1)
                               (wz AOUT) (wz (dsu_nz CBUF)) (wz 1023) (wz CBUF) t3 t4 t5 t6)
                          F (wz dsu_feed) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz FL) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz STF) (wz RET) (wz FED) (wz RM)
               (wz MADE) (wz 1) (wz AOUT) (wz (dsu_nz CBUF)) (wz 1023) (wz CBUF) t3 t4 t5 t6)
          F (wz dsu_ret2) fc None m (seg_rom psegs)).

Theorem dsu_s4g_proof : dsu_s4g_stmt.
Proof.
  unfold dsu_s4g_stmt, dsu_ret2, dsu_feed, dsu_frame, ds_stall. intros until MV1.
  intros FR RMV RST RSS.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KB; zify_cond KB.
  - zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
    zstep. ds_sw. zstep.
    destruct (Z.eqb_spec MV1 0); [|exfalso; lia].
    apply evt_done. eexists. reflexivity.
  - zstep. zstep.
    destruct (Z.eqb_spec MV1 0); [exfalso; lia|].
    apply evt_done. eexists. reflexivity.
Qed.

(** Segment 5l, from the feed loop's exit: deflate goes round again (flush = Z_FINISH, or the output was full, or
    deflate left input): the deflate stall count is reset when moved, else counted (abort when it was already 1024),
    and stored at sp+32; ds.next_out = cbuf, ds.avail_out = room; on to deflate(&ds, flush). *)
Definition dsu_s5l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (l0 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xno xao : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R FL CBUF RET FED RM STF AOUT MADE B4 STD MV9 DAIN : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      (dsu_frame l0 (wz (FL - 1)) (wz B4) (wz (R + 8)) (wz STD) (wz MV9) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                 s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    ro_cells psegs m (R + 16) [C4 (wz DAIN)] -> rw_cells psegs m (R + 32) [C8 xno; C4 xao] ->
    ro_cells psegs m (R + 232) [C8 (wz CBUF)] ->
    0 <= FL <= 5 -> 0 <= B4 <= 1 -> 0 <= MV9 <= 1 -> 0 <= STD < 2 ^ 31 -> (MV9 = 0 -> STD < 1024) ->
    0 <= DAIN < 2 ^ 31 -> 0 <= AOUT < 2 ^ 31 -> 0 <= RM < 2 ^ 31 -> 0 <= CBUF < 2 ^ 64 ->
    (FL = 4 \/ AOUT = 0 \/ DAIN <> 0) ->
    (bv_unsigned sp + 160 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz dsu_ret1) sp gp tp t0 t1 t2 (wz R) (wz FL) (wz (R + 8)) (wz FL) a2
                               (wz (U_deflate_step.ds_stall MV9 STD)) a4 a5 a6 a7
                               (wz DAIN) (wz RET) (wz (R + 8)) (wz RM) (wz B4) (wz 1) (wz AOUT)
                               (wz (dsu_nz CBUF)) (wz 1023) (wz CBUF) t3 t4 t5 t6)
                          F (wz dsu_deflate) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 32) [C8 (wz CBUF); C4 (wz RM)]
                 /\ rw_cells psegs m' (bv_unsigned sp)
                      (dsu_frame l0 (wz (FL - 1)) (wz B4) (wz (R + 8)) (wz (U_deflate_step.ds_stall MV9 STD)) (wz MV9)
                                 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(bv_unsigned sp + 32, bv_unsigned sp + 40); (R + 32, R + 44)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz FL) a0 a1 a2 a3 a4 a5 a6 a7 (wz STF) (wz RET) (wz FED) (wz RM)
               (wz MADE) (wz 1) (wz AOUT) (wz (dsu_nz CBUF)) (wz 1023) (wz CBUF) t3 t4 t5 t6)
          F (wz dsu_exit) fc None m (seg_rom psegs)).

Theorem dsu_s5l_proof : dsu_s5l_stmt.
Proof.
  unfold dsu_s5l_stmt, dsu_exit, dsu_ret1, dsu_deflate, dsu_frame, ds_stall. intros until DAIN.
  intros ST LO FR R0 R1 CDA COUT CCB RFL RB4 RMV RSTD RSS RDA RAO RRM RCB KL D1 MI.
  pose proof (munch_refl [(bv_unsigned sp + 32, bv_unsigned sp + 40); (R + 32, R + 44)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. if_cases KA; zify_cond KA.
  - (* flush != Z_FINISH *)
    zstep. rewrite ?U_run_init.ri_sx32_small by lia.
    do 6 zstep.
    assert (KN : AOUT = 0 \/ DAIN <> 0) by lia.
    rewrite (ds_notdone AOUT DAIN KN) by lia. rewrite Z.lor_0_l, (ds_land1 MV9) by lia.
    do 3 zstep.
    if_cases KB; zify_cond KB.
    + zstep. zstep. ds_sw. zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
      zstep. if_true. do 8 zstep.
      destruct (Z.eqb_spec MV9 0) as [E0|]; [|exfalso; lia]. subst MV9.
      rewrite ?U_run_init.ri_sx32_small by lia; ds_sw.
      apply evt_done. eexists. split; [reflexivity|].
      split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; eassumption.
    + do 4 zstep. zstep. if_cases KD; zify_cond KD; [|exfalso; lia].
      rewrite Z.land_0_l.
      do 8 zsl. rewrite ?U_run_init.ri_sx32_small by lia.
      destruct (Z.eqb_spec MV9 0); [exfalso; lia|].
      apply evt_done. eexists. split; [reflexivity|].
      split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; eassumption.
  - (* flush = Z_FINISH *)
    do 3 zstep. zstep. if_cases KB; zify_cond KB.
    + zstep. zstep. ds_sw. zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
      zstep. if_true. do 8 zstep.
      destruct (Z.eqb_spec MV9 0) as [E0|]; [|exfalso; lia]. subst MV9.
      rewrite ?U_run_init.ri_sx32_small by lia; ds_sw.
      apply evt_done. eexists. split; [reflexivity|].
      split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; eassumption.
    + zsl. zstep. zstep. if_true. do 8 zsl. rewrite ?U_run_init.ri_sx32_small by lia.
      destruct (Z.eqb_spec MV9 0) as [E0|E0]; [exfalso; lia|].
      replace (U_deflate_step.ds_stall MV9 STD) with 0 by (unfold U_deflate_step.ds_stall; rewrite (proj2 (Z.eqb_neq MV9 0) E0); reflexivity).
      apply evt_done. eexists. split; [reflexivity|].
      split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; eassumption.
Qed.

(** Segment 5r, from the feed loop's exit: DXBreak (the output was not full and deflate took all input; flush is
    not Z_FINISH) with no marker flush (Z_NO_FLUSH or Z_BLOCK): deflate_step returns 0.  No memory is touched; the
    frame is released. *)
Definition dsu_s5r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (l0 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R FL CBUF RET FED RM STF AOUT MADE B4 STD MV9 DAIN : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      (dsu_frame l0 (wz (FL - 1)) (wz B4) (wz (R + 8)) (wz STD) (wz MV9) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                 s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    ro_cells psegs m (R + 16) [C4 (wz DAIN)] ->
    (FL = 0 \/ FL = 5) -> 0 <= MV9 <= 1 -> 0 <= STD < 2 ^ 31 -> 0 < AOUT < 2 ^ 31 -> DAIN = 0 ->
    (bv_unsigned sp + 160 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 160)) gp tp t0 t1 t2 s0x s1x (wz 0) (wz (FL - 1)) a2 (wz STD)
                               a4 a5 a6 a7 s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 160))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz FL) a0 a1 a2 a3 a4 a5 a6 a7 (wz STF) (wz RET) (wz FED) (wz RM)
               (wz MADE) (wz 1) (wz AOUT) (wz (dsu_nz CBUF)) (wz 1023) (wz CBUF) t3 t4 t5 t6)
          F (wz dsu_exit) fc None m (seg_rom psegs)).

Theorem dsu_s5r_proof : dsu_s5r_stmt.
Proof.
  unfold dsu_s5r_stmt, dsu_exit, dsu_frame. intros until DAIN.
  intros ST LO FR R0 R1 CDA RFL RMV RSTD RAO RDA D1 MI.
  zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  do 6 zstep.
  rewrite (ds_done AOUT DAIN) by lia. rewrite (ds_lor1 MV9) by lia. rewrite (ds_land1 1) by lia.
  do 3 zstep.
  if_cases KB; zify_cond KB; [exfalso; lia|].
  do 4 zstep. zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
  do 4 zstep. if_cases KX; zify_cond KX.
  2: { exfalso. destruct RFL as [E|E]; subst FL; cbn in KX; lia. }
  do 17 zstep.
  release_frame FR ST (bv_unsigned sp + 160).
  rewrite ?ds_land_all by lia.
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment 5d, from the feed loop's exit: DXBreak with a marker flush (Z_PARTIAL / SYNC / FULL_FLUSH): the drain;
    inflate's total_out has caught up with deflate's total_in: deflate_step returns 0.  No memory is touched; the
    frame is released. *)
Definition dsu_s5d_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (l0 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R FL CBUF RET FED RM STF AOUT MADE B4 STD MV9 DAIN TT : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      (dsu_frame l0 (wz (FL - 1)) (wz B4) (wz (R + 8)) (wz STD) (wz MV9) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                 s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    ro_cells psegs m (R + 16) [C4 (wz DAIN)] ->
    ro_cells psegs m (R + 160) [C8 (wz TT)] -> ro_cells psegs m (R + 24) [C8 (wz TT)] -> 0 <= TT < 2 ^ 64 ->
    1 <= FL <= 3 -> 0 <= MV9 <= 1 -> 0 <= STD < 2 ^ 31 -> 0 < AOUT < 2 ^ 31 -> DAIN = 0 ->
    (bv_unsigned sp + 160 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 160)) gp tp t0 t1 t2 s0x s1x (wz 0) (wz TT) a2 (wz STD)
                               a4 a5 a6 a7 s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 160))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz FL) a0 a1 a2 a3 a4 a5 a6 a7 (wz STF) (wz RET) (wz FED) (wz RM)
               (wz MADE) (wz 1) (wz AOUT) (wz (dsu_nz CBUF)) (wz 1023) (wz CBUF) t3 t4 t5 t6)
          F (wz dsu_exit) fc None m (seg_rom psegs)).

Theorem dsu_s5d_proof : dsu_s5d_stmt.
Proof.
  unfold dsu_s5d_stmt, dsu_exit, dsu_frame. intros until TT.
  intros ST LO FR R0 R1 CDA CTO CTI RTT RFL RMV RSTD RAO RDA D1 MI.
  zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  do 6 zstep.
  rewrite (ds_done AOUT DAIN) by lia. rewrite (ds_lor1 MV9) by lia. rewrite (ds_land1 1) by lia.
  do 3 zstep.
  if_cases KB; zify_cond KB; [exfalso; lia|].
  do 4 zstep. zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
  do 4 zstep. if_cases KX; zify_cond KX.
  1: { exfalso. assert (C : FL = 1 \/ FL = 2 \/ FL = 3) by lia.
       destruct C as [E|[E|E]]; subst FL; cbn in KX; lia. }
  zstep. zstep. zstep. if_cases KY; zify_cond KY; [|exfalso; lia].
  zstep. if_cases KZ; zify_cond KZ; [exfalso; lia|].
  do 17 zstep.
  release_frame FR ST (bv_unsigned sp + 160).
  rewrite ?ds_land_all by lia.
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment 5c, from the feed loop's exit: DXBreak with a marker flush, inflate's total_out behind deflate's
    total_in, inflate not ended: the drain loop begins (s1 = 0 its stall count, s2 = 1023 its limit); on to
    inflate_call(r, &moved2 = sp+52). *)
Definition dsu_s5c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (l0 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (R FL CBUF RET FED RM STF AOUT MADE B4 STD MV9 DAIN ITOUT DTIN : Z),
    rw_cells psegs m (bv_unsigned sp)
      (dsu_frame l0 (wz (FL - 1)) (wz B4) (wz (R + 8)) (wz STD) (wz MV9) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                 s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    ro_cells psegs m (R + 16) [C4 (wz DAIN)] ->
    ro_cells psegs m (R + 160) [C8 (wz ITOUT)] -> ro_cells psegs m (R + 24) [C8 (wz DTIN)] ->
    0 <= ITOUT < DTIN -> DTIN < 2 ^ 64 -> ro_cells psegs m (R + 256) [C4 (wz 0)] ->
    1 <= FL <= 3 -> 0 <= MV9 <= 1 -> 0 <= STD < 2 ^ 31 -> 0 < AOUT < 2 ^ 31 -> DAIN = 0 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz dsu_ret3) sp gp tp t0 t1 t2 (wz R) (wz 0) (wz R) (wz (bv_unsigned sp + 52)) a2
                               (wz STD) a4 a5 a6 a7 (wz 1023) (wz RET) (wz (R + 8)) (wz RM) (wz B4) (wz 1) (wz AOUT)
                               (wz (dsu_nz CBUF)) (wz 1023) (wz CBUF) t3 t4 t5 t6)
                          F (wz rtu_inflate_call_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz FL) a0 a1 a2 a3 a4 a5 a6 a7 (wz STF) (wz RET) (wz FED) (wz RM)
               (wz MADE) (wz 1) (wz AOUT) (wz (dsu_nz CBUF)) (wz 1023) (wz CBUF) t3 t4 t5 t6)
          F (wz dsu_exit) fc None m (seg_rom psegs)).

Theorem dsu_s5c_proof : dsu_s5c_stmt.
Proof.
  unfold dsu_s5c_stmt, dsu_exit, dsu_ret3, rtu_inflate_call_entry, dsu_frame. intros until DTIN.
  intros FR R0 R1 CDA CTO CTI RTO RTI CIE RFL RMV RSTD RAO RDA.
  zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  do 6 zstep.
  rewrite (ds_done AOUT DAIN) by lia. rewrite (ds_lor1 MV9) by lia. rewrite (ds_land1 1) by lia.
  do 3 zstep.
  if_cases KB; zify_cond KB; [exfalso; lia|].
  do 4 zstep. zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
  rewrite (ds_land_all STD) by lia.
  do 4 zstep. if_cases KX; zify_cond KX.
  1: { exfalso. assert (C : FL = 1 \/ FL = 2 \/ FL = 3) by lia.
       destruct C as [E|[E|E]]; subst FL; cbn in KX; lia. }
  zstep. zstep. zstep. if_cases KY; zify_cond KY; [exfalso; lia|].
  zstep. zstep. zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KZ; zify_cond KZ; [exfalso; lia|].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment 6r: the drain site's inflate_call returned [G] != 0 (stop): deflate_step returns 1.  No memory is
    touched; the frame is released. *)
Definition dsu_s6r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (l0 l1 l2 l3 l4 l5 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo G : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (dsu_frame l0 l1 l2 l3 l4 l5 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    G <> 0 -> - 2 ^ 31 <= G < 2 ^ 31 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 160)) gp tp t0 t1 t2 s0x s1x (wz 1) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 160))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz dsu_ret3) fc None m (seg_rom psegs)).

Theorem dsu_s6r_proof : dsu_s6r_stmt.
Proof.
  unfold dsu_s6r_stmt, dsu_ret3, dsu_frame. intros until G.
  intros ST LO FR RG RG2 MI.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 16 zstep.
  release_frame FR ST (bv_unsigned sp + 160).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment 6c: the drain site's inflate_call returned 0; the drain stall count (s1) is reset when *moved2 (sp+52),
    else counted (abort when already above 1023); inflate's total_out still behind deflate's total_in and inflate
    not ended: round the drain loop to inflate_call(r, &moved2).  No memory is touched. *)
Definition dsu_s6c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (l0 l1 l2 l3 l4 l5 m1 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R S1 MV2 ITOUT DTIN : Z),
    rw_cells psegs m (bv_unsigned sp)
      (dsu_frame l0 l1 l2 l3 l4 l5 m1 (wz MV2) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    ro_cells psegs m (R + 160) [C8 (wz ITOUT)] -> ro_cells psegs m (R + 24) [C8 (wz DTIN)] ->
    0 <= ITOUT < DTIN -> DTIN < 2 ^ 64 -> ro_cells psegs m (R + 256) [C4 (wz 0)] ->
    0 <= MV2 < 2 ^ 31 -> 0 <= S1 < 2 ^ 31 -> (MV2 = 0 -> S1 < 1024) ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz dsu_ret3) sp gp tp t0 t1 t2 (wz R) (wz (U_deflate_step.ds_stall MV2 S1)) (wz R)
                               (wz (bv_unsigned sp + 52)) a2 a3 a4 a5 a6 a7 (wz 1023) s3 s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6)
                          F (wz rtu_inflate_call_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz S1) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz 1023) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz dsu_ret3) fc None m (seg_rom psegs)).

Theorem dsu_s6c_proof : dsu_s6c_stmt.
Proof.
  unfold dsu_s6c_stmt, dsu_ret3, rtu_inflate_call_entry, dsu_frame, ds_stall. intros until DTIN.
  intros FR R0 R1 CTO CTI RTO RTI CIE RMV RS1 RSS.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KB; zify_cond KB.
  - zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
    zstep. ds_sw.
    destruct (Z.eqb_spec MV2 0); [|exfalso; lia].
    zstep. zstep. zstep. if_cases KD; zify_cond KD; [|exfalso; lia].
    zstep. rewrite ?U_run_init.ri_sx32_small by lia.
    zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
    do 3 zstep.
    apply evt_done. reflexivity.
  - zstep. zstep.
    destruct (Z.eqb_spec MV2 0); [exfalso; lia|].
    zstep. zstep. zstep. if_cases KD; zify_cond KD; [|exfalso; lia].
    zstep. rewrite ?U_run_init.ri_sx32_small by lia.
    zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
    do 3 zstep.
    apply evt_done. reflexivity.
Qed.

(** Segment 6e: the drain site's inflate_call returned 0 (stall count checked as in 6c); inflate's total_out has
    caught up with deflate's total_in: deflate_step returns 0.  No memory is touched; the frame is released. *)
Definition dsu_s6e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (l0 l1 l2 l3 l4 l5 m1 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R S1 MV2 TT : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      (dsu_frame l0 l1 l2 l3 l4 l5 m1 (wz MV2) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    ro_cells psegs m (R + 160) [C8 (wz TT)] -> ro_cells psegs m (R + 24) [C8 (wz TT)] -> 0 <= TT < 2 ^ 64 ->
    0 <= MV2 < 2 ^ 31 -> 0 <= S1 < 2 ^ 31 -> (MV2 = 0 -> S1 < 1024) ->
    (bv_unsigned sp + 160 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 160)) gp tp t0 t1 t2 s0x s1x (wz 0) (wz TT) a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 160))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz S1) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz 1023) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz dsu_ret3) fc None m (seg_rom psegs)).

Theorem dsu_s6e_proof : dsu_s6e_stmt.
Proof.
  unfold dsu_s6e_stmt, dsu_ret3, dsu_frame. intros until TT.
  intros ST LO FR R0 R1 CTO CTI RTT RMV RS1 RSS D1 MI.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. if_cases KB; zify_cond KB.
  - zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
    zstep. ds_sw.
    zstep. zstep. zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
    zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
    do 17 zstep.
    release_frame FR ST (bv_unsigned sp + 160).
    apply evt_done. split; [reflexivity | exact ST].
  - zstep. zstep.
    zstep. zstep. zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
    zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
    do 17 zstep.
    release_frame FR ST (bv_unsigned sp + 160).
    apply evt_done. split; [reflexivity | exact ST].
Qed.
