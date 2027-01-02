(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ZL2W/UB_deflate_step.v: deflate_step's statements for zlib-compress_roundtrip_full_fuzzer-repro-asanubsan, written by a STATEMENT unit from the frozen plain file U_deflate_step.v (md5                                 ).
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
   Every segment Theorem began as a stub; the owner reviewed, proved and froze the file. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_piece Core.ZL2W.U_run_init Core.ZL2W.U_inflate_call
  Core.ZL2W.U_cells_conv Core.ZL2W.U_deflate_step Core.ZL2W.UU_rt_cur Asan.ZL2W.UA_rt_u16 AsanUbsan.ZL2W.UB_rt_cur
  AsanUbsan.ZL2W.UB_run_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageB.rtb_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
(** ground H: no subterm of H's type is a local variable (only a closed condition is worth evaluating; one
    over a variable never reduces to true = false, and evaluating it can be very costly) *)
Local Ltac ground H :=
  match type of H with
  | context [?x] => is_var x; fail 1
  | _ => idtac
  end.
(** a branch on a closed bv_eqb: keep the one branch its value allows *)
Local Ltac cif_bv :=
  match goal with |- context [if bv_eqb ?a ?b then _ else _] =>
    let H := fresh "HKc" in
    destruct (bv_eqb a b) eqn:H;
    try (ground H; vm_compute in H; discriminate)
  end.
Local Ltac cif_neg :=
  match goal with |- context [if negb (bv_eqb ?a ?b) then _ else _] =>
    let H := fresh "HKn" in
    destruct (bv_eqb a b) eqn:H; cbn [negb];
    try (ground H; vm_compute in H; discriminate)
  end.
Local Ltac rw_hl7 := match goal with H : Z.land _ 7 = 0 |- _ => rewrite H end.
Local Ltac tz R ZSR := match goal with MU' : munch _ _ ?mm |- _ =>
    let Z := fresh "ZSRt" in
    assert (Z : zshR psegs mm R 40) by (unfold zshR in *; eapply bytes_at_transport; [exact ZSR | exact MU' | rewrite repeat_length; cbn [disjoint_from Z.of_nat]; repeat split; try exact I; lia]) end.
Local Ltac drv R ZSR := (repeat (match goal with |- evt _ _ (MS _ _ (Z_to_bv _ 566652) _ _ _ _) => fail 1 | _ => idtac end; first [ rw_hl7 | cif_bv | cif_neg | zstep | (tz R ZSR; zstep) | (let K := fresh "K" in if_cases K; zify_cond K; try (exfalso; lia)) ])).
Local Ltac fix0 := match goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?v)) _) =>
    change (Z_to_le_bytes 8 v) with (le8 (wz v)); mem_after_store end.
Local Ltac drvp N R ZSR := (repeat (match goal with |- evt _ _ (MS _ _ (Z_to_bv _ N) _ _ _ _) => fail 1 | _ => idtac end; first [ fix0 | rw_hl7 | cif_bv | cif_neg | zstep | (tz R ZSR; zstep) | (let K := fresh "K" in if_cases K; zify_cond K; try (exfalso; lia)) ])).
Local Ltac drvq N R ZSR ext := (repeat (match goal with |- evt _ _ (MS _ _ (Z_to_bv _ N) _ _ _ _) => fail 1 | _ => idtac end; first [ ext | fix0 | rw_hl7 | cif_bv | cif_neg | zstep | (tz R ZSR; zstep) | (let K := fresh "K" in if_cases K; zify_cond K; try (exfalso; lia)) ])).
Local Ltac go R ZSR := (repeat (first [ rw_hl7 | cif_bv | cif_neg | zstep | (tz R ZSR; zstep) ])).
(** segment 5l's walk from the feed loop's exit to +0x47c *)
Local Ltac s5l_rw AOUT DAIN := idtac; match goal with
  | |- context [bv_swrap 32 _] => rewrite U_deflate_step.ds_swrap32 by lia
  | |- context [sx32 (Z_to_bv 64 DAIN)] => rewrite (U_run_init.ri_sx32_small DAIN) by lia
  | |- context [bv_unsigned (Z_to_bv 64 DAIN)] => rewrite (unsigned_lit DAIN) by lia
  | |- context [DAIN <? 1] => rewrite (U_deflate_step.ds_notdone AOUT DAIN) by lia
  end.
Local Ltac s5l_walk R ZSR AOUT DAIN :=
  let n := eval vm_compute in (symaddr (Symbols.AsanUbsan.s_deflate_step + 0x47c)%Z) in
  drvq n R ZSR ltac:(s5l_rw AOUT DAIN).
Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shzR psegs | solve_load_shzL psegs | solve_load_base | solve_load_image ].

(** * deflate_step(r, p, n, flush, room) at         in the ASan + UBSan image: 422 instructions, frame 272 bytes.
    The same 16 segments as U_deflate_step, cut at deflate (       , returns to        ), inflate_call (       ,
    feed site returns to        , drain site to        ), the feed loop's head (       ) and its exit (       ,
    where ret != Z_STREAM_END leaves the feed loop).

    Frame (272): sp+0 / sp+8 / sp+16 the three alignment constants 3, sp+24 flush - 1, sp+32 the shadow address of
    &ds.next_out, sp+40 flush, sp+48 &ds.next_out, sp+56 &ds.next_in, sp+64 ds.avail_out after deflate, sp+72 the deflate
    stall count, sp+80 deflate's moved, sp+88 the shadow address of &ds.avail_in, sp+96 &ds.avail_in, sp+104 (flush =
    Z_FINISH), sp+112 the shadow address of &r->cbuf, sp+120 the room, sp+128 the shadow address of &ds.avail_out,
    sp+136 &ds.avail_out, sp+144 &r->cbuf, sp+152 the shadow address of r, sp+160 / sp+164 the two inflate_call sites'
    *moved, then s11 .. s0, ra at sp+168 .. sp+264.  The shadow offset SHB stays in s3 (the drain loop uses s3 for the
    shadow address of r->is.err-field at r+256).  Registers at the feed loop's head: s0 = r, s1 = r + 256, s2 = the feed
    stall count, s3 = SHB, s4 = shadow(r + 128), s5 = made, s6 = fed, s7 = cbuf, s8 = r + 128, s9 = r + 120,
    s10 = r + 248, s11 = deflate's return value.  The sanitizer checks are excluded by premises: UBSan's (r aligned,
    pl non-NULL and aligned, ni non-zero, no pointer overflow) and ASan's (the shadow granules of r, of pl + 40 and of
    the picked piece entry are zero). *)

Definition dsb_ret1 : Z := 0x8712c.   (* after jal deflate *)
Definition dsb_ret2 : Z := 0x872f0.   (* after jal inflate_call, feed loop *)
Definition dsb_ret3 : Z := 0x874d0.   (* after jal inflate_call, drain loop *)
Definition dsb_feed : Z := 0x871b8.   (* the feed loop's head *)
Definition dsb_exit : Z := 0x87368.   (* the feed loop's exit: ret != Z_STREAM_END, all fed, is.avail_in = 0 *)
Definition dsb_deflate : Z := 0x8a57c.

(** [r] as the checks of the image need it: in range, 8-aligned, its 40 shadow granules zero *)
Definition dsb_rro (m : mem) (R : Z) : Prop :=
  0 <= R /\ R + 320 <= 2 ^ 64 /\ R mod 8 = 0 /\ zshR psegs m R 40.

(** ... and, when the segment stores, the shadow granules of [r] clear of [r] *)
Definition dsb_rrw (m : mem) (R : Z) : Prop :=
  dsb_rro m R /\ (shad R + 40 <= R \/ R + 320 <= shad R).

(** the 20 spill slots sp+0 .. sp+152 *)
Definition dsb_spl (R FL RM B4 : Z) (w64 w72 w80 : word) : list cell :=
  [C8 (wz 3); C8 (wz 3); C8 (wz 3); C8 (wz (FL - 1)); C8 (wz (shad (R + 32))); C8 (wz FL); C8 (wz (R + 32));
   C8 (wz (R + 8)); C8 w64; C8 w72; C8 w80; C8 (wz (shad (R + 16))); C8 (wz (R + 16)); C8 (wz B4);
   C8 (wz (shad (R + 232))); C8 (wz RM); C8 (wz (shad (R + 40))); C8 (wz (R + 40)); C8 (wz (R + 232));
   C8 (wz (shad R))].

Definition dsb_frame (R FL RM B4 : Z) (w64 w72 w80 : word) (m1 m2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
  : list cell :=
  dsb_spl R FL RM B4 w64 w72 w80 ++
  [C4 m1; C4 m2; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** the registers at the feed loop's head / exit (the a-registers and t-registers are free) *)
Definition dsb_lhr (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (R STF RET FED CBUF MADE : Z) :=
  mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) a0 a1 a2 a3 a4 a5 a6 a7 (wz STF) (wz SHB) (wz (shad (R + 128)))
      (wz MADE) (wz FED) (wz CBUF) (wz (R + 128)) (wz (R + 120)) (wz (R + 248)) (wz RET) t3 t4 t5 t6.

(** Segment 1: entry to deflate's entry.  ds.next_in = p, ds.avail_in = n, ds.next_out = cbuf, ds.avail_out =
    droom(flush, room); the shadow offset is loaded into s3; the spill slots are filled; s2 = n, s5 = flush,
    s6 = the room. *)
Definition dsb_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a5 a6 a7 t3 t4 t5 t6 : word)
         (x0 x1 x2 x3 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R P N FL ROOM CBUF : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 272 -> rtb_shadow_dyn + 8 <= lo ->
    UB_rt_cur.rtb_shadow_cells m ->
    dsb_rrw m R -> (shad R + 40 <= bv_unsigned sp - 272 \/ bv_unsigned sp <= shad R) ->
    rw_cells psegs m (R + 8) [C8 x0; C4 x1] -> rw_cells psegs m (R + 32) [C8 x2; C4 x3] ->
    ro_cells psegs m (R + 232) [C8 (wz CBUF)] ->
    0 <= P < 2 ^ 64 -> 0 <= N < 2 ^ 31 -> 0 <= FL <= 5 -> 0 <= ROOM < 2 ^ 31 -> 0 <= CBUF < 2 ^ 64 ->
    (bv_unsigned sp <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (l64 l80 m1 m2 : word) (m' : mem),
                 ms' = MS (mkR (wz dsb_ret1) (wz (bv_unsigned sp - 272)) gp tp (wz (R + 32)) (wz (shad (R + 232))) t2
                               (wz R) (wz (R + 256)) (wz (R + 8)) (wz FL) (wz (shad (R + 32))) (wz (shad (R + 40)))
                               (wz 3) (wz 3) (wz (R + 16)) (wz (shad (R + 16))) (wz N) (wz SHB)
                               (wz (shad (R + 128))) (wz FL) (wz (ds_room FL ROOM)) (wz (R + 8)) (wz (R + 128))
                               (wz (R + 120)) (wz (R + 248)) s11 t3 t4 t5 t6)
                          F (wz dsb_deflate) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 272)
                      (dsb_frame R FL (ds_room FL ROOM) (Z.b2z (FL =? 4)) l64 (wz 0) l80 m1 m2
                                 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
                 /\ stk psegs m' lo (bv_unsigned sp - 272)
                 /\ rw_cells psegs m' (R + 8) [C8 (wz P); C4 (wz N)]
                 /\ rw_cells psegs m' (R + 32) [C8 (wz CBUF); C4 (wz (ds_room FL ROOM))]
                 /\ munch [(bv_unsigned sp - 272, bv_unsigned sp); (R + 8, R + 20); (R + 32, R + 44)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) (wz P) (wz N) (wz FL) (wz ROOM) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz rtb_deflate_step_entry) fc None m (seg_rom psegs)).

(** A fresh frame as word cells of 4 and 8 bytes from the start: a store then replaces one cell, and need not cut the
    frame's unknown bytes once more (their terms grow with every cut). *)
Fixpoint dsb_cells (ns : list nat) (ws : list word) : list cell :=
  match ns, ws with
  | n :: ns', w :: ws' => (if Nat.eqb n 4 then C4 w else C8 w) :: dsb_cells ns' ws'
  | _, _ => []
  end.

Lemma dsb_cells_of_bytes : forall ns, forallb (fun n => Nat.eqb n 4 || Nat.eqb n 8) ns = true ->
  forall bs : list byte, length bs = sum_nat ns ->
  exists ws, length ws = length ns /\ cells_wf (dsb_cells ns ws) /\ cells_bytes (dsb_cells ns ws) = bs.
Proof.
  induction ns as [|n ns IH]; intros HN bs HL.
  - exists []. destruct bs; [repeat split | discriminate HL].
  - cbn [forallb] in HN. apply andb_true_iff in HN. destruct HN as [Hn HN]. cbn [sum_nat] in HL.
    destruct (IH HN (skipn n bs)) as (ws & LW & WF & BS); [rewrite skipn_length; lia|].
    exists (le_bytes_to_word (firstn n bs) :: ws). cbn [dsb_cells]. split; [cbn [length]; rewrite LW; reflexivity|].
    assert (HF : length (firstn n bs) = n) by (rewrite firstn_length; lia).
    destruct (Nat.eqb_spec n 4) as [E4|N4].
    + subst n. split; [exact (conj I WF)|]. cbn [cells_bytes cbytes].
      rewrite BS, U_cells_conv.cc_le4_bytes by exact HF. apply firstn_skipn.
    + destruct (Nat.eqb_spec n 8) as [E8|N8]; [subst n | discriminate Hn]. split; [exact (conj I WF)|].
      cbn [cells_bytes cbytes]. rewrite BS, U_cells_conv.cc_le8_bytes by exact HF. apply firstn_skipn.
Qed.

Lemma dsb_frame_cells : forall ns, forallb (fun n => Nat.eqb n 4 || Nat.eqb n 8) ns = true ->
  forall (m : mem) A bs, rw_cells psegs m A [CB (sum_nat ns) bs] ->
  exists ws, length ws = length ns /\ rw_cells psegs m A (dsb_cells ns ws).
Proof.
  intros ns HN m A bs [[[HL _] HB] HW]. cbn [cell_wf] in HL. cbn [cells_bytes cbytes] in HB. rewrite app_nil_r in HB.
  destruct (dsb_cells_of_bytes ns HN bs HL) as (ws & LW & WF & BS). exists ws. split; [exact LW|].
  split; [split; [exact WF | rewrite BS; exact HB]|].
  rewrite <- (cells_bytes_length _ WF), BS, HL. cbn [cells_size csize] in HW. rewrite Nat.add_0_r in HW. exact HW.
Qed.

Theorem dsb_s1_proof : dsb_s1_stmt.
Proof.
  unfold dsb_s1_stmt, rtb_deflate_step_entry, dsb_ret1, dsb_deflate, dsb_frame, dsb_spl. intros until CBUF.
  intros ST LO LOG [G1 G2] HRW HSH C8 C32 CCB HP HN HFL HRM HCB D1 MI.
  unfold rtb_got_shadow, rtb_shadow_dyn in G1, G2, LOG.
  destruct HRW as [[HR0 [HR1 [HRA ZSR]]] HRS].
  assert (SH : forall x, shad x = Z.shiftr x 3 + SHB) by (intro x; unfold shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (HL0 : Z.land R 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; exact HRA).
  assert (HL16 : Z.land (R + 16) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; rewrite Zplus_mod, HRA; reflexivity).
  assert (HL40 : Z.land (R + 40) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; rewrite Zplus_mod, HRA; reflexivity).
  assert (HL128 : Z.land (R + 128) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; rewrite Zplus_mod, HRA; reflexivity).
  pose proof (munch_refl [(bv_unsigned sp - 272, bv_unsigned sp); (R + 8, R + 20); (R + 32, R + 44)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 272%nat ST.
  destruct (dsb_frame_cells (repeat 8 20 ++ [4; 4] ++ repeat 8 13)%nat eq_refl _ _ _ FR) as (ws & LW & FR').
  clear FR. rename FR' into FR.
  do 35 (destruct ws as [|? ws]; [discriminate LW|]). destruct ws; [|discriminate LW]. clear LW.
  cbn [dsb_cells repeat app Nat.eqb] in FR.
  repeat rewrite SH. unfold zshR, shad, SHB in ZSR. unfold shad, SHB in HRS, HSH. cbn [repeat] in ZSR.
  do 19 zstep. rewrite (U_deflate_step.ds_swrap32 (FL + -1)) by lia.
  (* the two tests that limit the room: their four ways meet at +0x60, with the room in s6 *)
  pose proof (U_deflate_step.ds_room_cases FL ROOM HFL HRM) as ER.
  lazymatch goal with |- evt _ _ (MS ?R0 _ _ _ _ ?m0 _) =>
    apply (evt_cut psegs (fun ms =>
      ms = MS (bvmap_set (Z_to_bv 5 22) (wz (ds_room FL ROOM)) (bvmap_set (Z_to_bv 5 10) (wz 3) R0)) F
              (wz (symaddr (Symbols.AsanUbsan.s_deflate_step + 0x60)%Z)) fc None m0 (seg_rom psegs))) end.
  { zstep. if_cases KA; zify_cond KA; [| zstep].
    all: do 2 zstep; if_cases KB; zify_cond KB; [| zstep].
    all: rewrite (U_deflate_step.ds_flm1 FL HFL) in KB.
    all: rewrite ER; destruct (Z.eqb_spec FL 0), (Z.leb_spec 1 FL), (Z.leb_spec FL 3); cbn [andb]; try (exfalso; lia).
    all: first [ rewrite Z.max_l by lia | rewrite Z.max_r by lia | idtac ].
    all: apply evt_done; reflexivity. }
  intros ms' ->.
  assert (HRM2 : 0 <= ds_room FL ROOM < 2 ^ 31) by (rewrite ER; destruct ((1 <=? FL) && (FL <=? 3)); lia).
  clear ER. set (RM := ds_room FL ROOM) in *. clearbody RM.
  repeat (lazymatch goal with
          | |- evt _ _ (MS _ _ (Z_to_bv _ ?pc) _ _ _ _) =>
              tryif constr_eq pc (symaddr Symbols.AsanUbsan.s_deflate) then fail else idtac
          | _ => idtac
          end;
          first [ fix0 | rw_hl7 | cif_neg | zstep ]).
  rewrite ?U_run_init.ri_sx32_small by lia. rewrite (U_deflate_step.ds_seqz4 FL HFL) in *.
  apply evt_done. do 5 eexists. split; [reflexivity|].
  split; [cbn [app]; exact FR|]. repeat (split; [eassumption|]). eassumption.
Qed.


(** Segment 2: deflate returned [RET], checked (RET = (flush = Z_FINISH), Z_BUF_ERROR or Z_OK); made = room -
    avail_out; moved = made != 0 || ds.avail_in changed (spilled to sp+80, avail_out to sp+64); on to the feed loop's
    head with fed = 0 and the feed stall count 0.  The deflate stall count (sp+72) is untouched. *)
Definition dsb_s2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s11 t3 t4 t5 t6 : word)
         (w64 w80 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R FL RET B4 AIN0 AIN1 AOUT RM STD CBUF : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      (dsb_frame R FL RM B4 w64 (wz STD) w80 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    dsb_rrw m R -> (shad R + 40 <= bv_unsigned sp \/ bv_unsigned sp + 272 <= shad R) ->
    ro_cells psegs m (R + 16) [C4 (wz AIN1)] -> ro_cells psegs m (R + 40) [C4 (wz AOUT)] ->
    ro_cells psegs m (R + 232) [C8 (wz CBUF)] ->
    (RET = B4 \/ RET = -5 \/ RET = 0) -> 0 <= B4 <= 1 ->
    0 <= AIN0 < 2 ^ 31 -> 0 <= AIN1 < 2 ^ 31 -> 0 <= AOUT <= RM -> RM < 2 ^ 31 -> 0 <= STD < 2 ^ 64 ->
    0 <= CBUF < 2 ^ 64 ->
    (bv_unsigned sp + 272 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) (wz RM) (wz AOUT) a2' a3 a4 a5 a6 a7
                               (wz 0) (wz SHB) (wz (shad (R + 128))) (wz (RM - AOUT)) (wz 0) (wz CBUF)
                               (wz (R + 128)) (wz (R + 120)) (wz (R + 248)) (wz RET) t3 t4 t5 t6)
                          F (wz dsb_feed) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp)
                      (dsb_frame R FL RM B4 (wz AOUT) (wz STD) (wz (U_inflate_call.ic_moved (RM - AOUT) AIN1 AIN0))
                                 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(bv_unsigned sp + 64, bv_unsigned sp + 72); (bv_unsigned sp + 80, bv_unsigned sp + 88)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz AIN0) (wz SHB)
               (wz (shad (R + 128))) (wz FL) (wz RM) (wz (R + 8)) (wz (R + 128)) (wz (R + 120)) (wz (R + 248)) s11
               t3 t4 t5 t6)
          F (wz dsb_ret1) fc None m (seg_rom psegs)).

Theorem dsb_s2_proof : dsb_s2_stmt.
Proof.
  unfold dsb_s2_stmt, dsb_ret1, dsb_feed, dsb_frame, dsb_spl. intros ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s11 t3 t4 t5 t6 w64 w80 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x F fc m lo R FL RET B4 AIN0 AIN1 AOUT RM STD CBUF ST LO FR HRW HSH HAI HAO HCB HRET HB4 HA0 HA1 HAOr HRM HSTD HCBr D1 MI.
  cbn [app] in FR.
  destruct HRW as [[HR0 [HR1 [HRA ZSR]]] HRS].
  assert (SH : forall x, shad x = Z.shiftr x 3 + SHB) by (intro x; unfold shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (munch_refl [(bv_unsigned sp + 64, bv_unsigned sp + 72); (bv_unsigned sp + 80, bv_unsigned sp + 88)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  repeat rewrite SH in FR. repeat rewrite SH.
  let n := eval vm_compute in dsb_feed in drvq n R ZSR ltac:(idtac; match goal with
    | |- context [zx32 (wz AOUT)] => rewrite (U_inflate_call.ic_zx32_small AOUT) by lia
    | |- context [sx32 (wz AIN1)] => rewrite (U_run_init.ri_sx32_small AIN1) by lia
    | |- context [sx32 (wz AIN0)] => rewrite (U_run_init.ri_sx32_small AIN0) by lia
    | |- context [bv_unsigned (wz AIN1)] => rewrite (unsigned_lit AIN1) by lia
    | |- context [bv_unsigned (wz AIN0)] => rewrite (unsigned_lit AIN0) by lia
    | |- context [Z.lxor AIN1 AIN0] => rewrite (U_inflate_call.ic_moved0 AIN1 AIN0) by lia
    end).
  all: try (exfalso; match goal with H : bv_eqb _ _ = _ |- _ => zify_cond H; lia end).
  all: try (exfalso; destruct HRET as [E|[E|E]]; subst RET; match goal with H : bv_eqb ?x ?x = false |- _ => rewrite bv_eqb_refl in H; discriminate end).
  all: repeat rewrite <- SH in *.
  all: apply evt_done; do 2 eexists; split; [unfold mkR; repeat f_equal; try reflexivity; match goal with |- ?G => fail 100 "LEFT" G end|].
  all: split; [cbn [app]; first [ eassumption | (rewrite U_deflate_step.ds_moved_nz by lia; eassumption) | (replace (RM - AOUT) with 0 by lia; eassumption) | (match goal with H : bv_eqb _ _ = true |- _ => zify_cond H; replace (RM - AOUT) with 0 by lia end; eassumption) | (match goal with H : bv_eqb _ _ = false |- _ => zify_cond H; rewrite U_deflate_step.ds_moved_nz by lia end; eassumption) | match goal with |- rw_cells _ ?mm _ _ => match goal with H : rw_cells _ mm _ ?c |- _ => fail 100 "HAVE" c end end ]|].
  all: split; [eassumption|]. all: split; [eassumption|]. all: split; [eassumption|eassumption].
Qed.

(** Segment 3f, from the feed loop's head: is.avail_in = 0 and fed < made, so the next piece goes in:
    n = min(pl->i[ik % ni].in, made - fed); is.next_in = cbuf + fed, is.avail_in = n, fed += n; inflate not ended;
    on to inflate_call(r, sp+160). *)
Definition dsb_s3f_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xni : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R FL CBUF RET FED RM STF AOUT MV9 MADE B4 STD PL IK NI SIN : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      (dsb_frame R FL RM B4 (wz AOUT) (wz STD) (wz MV9) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    dsb_rrw m R -> 0 < PL -> PL + 432 <= 2 ^ 64 -> PL mod 8 = 0 ->
    ro_cells psegs m R [C8 (wz PL)] -> ro_cells psegs m (R + 248) [C8 (wz IK)] ->
    ro_cells psegs m (PL + 40) [C4 (wz NI)] -> ro_cells psegs m (PL + 24 * (IK mod NI) + 240) [C8 (wz SIN)] ->
    zshR psegs m (PL + 40) 1 -> zshR psegs m (PL + 24 * (IK mod NI) + 240) 1 ->
    rw_cells psegs m (R + 120) [C8 xni; C4 (wz 0)] -> ro_cells psegs m (R + 256) [C4 (wz 0)] ->
    1 <= NI <= 8 -> 0 <= IK < 2 ^ 64 -> 1 <= SIN < 2 ^ 64 ->
    0 <= FED < MADE -> MADE < 2 ^ 31 -> 0 <= CBUF -> CBUF + MADE < 2 ^ 64 -> (CBUF = 0 -> FED = 0) ->
    (bv_unsigned sp + 272 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' a3' a4' : word) (m' : mem),
                 ms' = MS (mkR (wz dsb_ret2) sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) (wz R) (wz (bv_unsigned sp + 160))
                               a2' a3' a4' a5 a6 a7 (wz STF) (wz SHB) (wz (shad (R + 128))) (wz MADE)
                               (wz (Z.min SIN (MADE - FED) + FED)) (wz CBUF) (wz (R + 128)) (wz (R + 120))
                               (wz (R + 248)) (wz RET) t3 t4 t5 t6)
                          F (wz rtb_inflate_call_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 120) [C8 (wz (CBUF + FED)); C4 (wz (Z.min SIN (MADE - FED)))]
                 /\ rw_cells psegs m' (bv_unsigned sp)
                      (dsb_frame R FL RM B4 (wz AOUT) (wz STD) (wz MV9) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x
                                 s8x s9x s10x s11x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 120, R + 132)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (dsb_lhr ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 R STF RET FED CBUF MADE)
          F (wz dsb_feed) fc None m (seg_rom psegs)).

(* unit-d (by-hand finish,           ): UBSan's `~p < off` pointer-overflow check (w/I_qck.lxor_ones64's text) *)
Lemma dsb_lxor_ones : forall s, 0 <= s < 2^64 -> Z.lxor s 18446744073709551615 = 18446744073709551615 - s.
Proof.
  intros s Hs. change 18446744073709551615 with (Z.ones 64).
  assert (H : Z.land s (Z.lxor s (Z.ones 64)) = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.lxor_spec, Z.bits_0.
    destruct (Z.ltb_spec i 64) as [L|L].
    - rewrite Z.ones_spec_low by lia. destruct (Z.testbit s i); reflexivity.
    - rewrite Z.ones_spec_high by lia. replace (Z.testbit s i) with false; [reflexivity|].
      symmetry. apply Z.bits_above_log2; [lia|]. destruct (Z.eq_dec s 0) as [->|NZ]; [cbn; lia|].
      apply Z.log2_lt_pow2; [lia|]. eapply Z.lt_le_trans; [exact (proj2 Hs)| apply Z.pow_le_mono_r; lia]. }
  pose proof (Z.add_nocarry_lxor s (Z.lxor s (Z.ones 64)) H) as E.
  rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l in E. rewrite Z.ones_equiv in E |- *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

(* unit-d: refute a branch side that cannot be taken; keep both sides when both can *)
Local Ltac dsb_kill_ltb K := repeat match type of K with
  | context [?a <? ?b] => first [ replace (a <? b) with true in K by (symmetry; apply Z.ltb_lt; lia)
                                | replace (a <? b) with false in K by (symmetry; apply Z.ltb_ge; lia) ] end;
  cbn in K.
Local Ltac dsb_refute K :=
  first [ (exfalso; lia)
        | (dsb_kill_ltb K; first [ discriminate | congruence | (exfalso; apply K; reflexivity) | (exfalso; lia) ])
        | (rewrite ?U_run_init.ri_sx32_small in K by lia; rewrite ?unsigned_lit in K by lia; exfalso; lia)
        | (vm_compute in K; first [ discriminate | congruence | (exfalso; apply K; reflexivity) | (exfalso; lia) ])
        | (rewrite UU_rt_cur.land7_mod8 in K by lia; exfalso; lia)
        | (rewrite dsb_lxor_ones in K by lia; exfalso; lia) ].
Local Ltac dsb_keep K := first [ dsb_refute K | (let T := type of K in idtac "S3F-KEEP" T) ].
Local Ltac dsb_br :=
  let K := fresh "K" in zstep; if_cases K; zify_cond K; [ dsb_keep K | dsb_keep K ].
Local Ltac dsb_pc := match goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "S3F-PC" pc | |- ?g => idtac "S3F-NOTEVT" end.

Theorem dsb_s3f_proof : dsb_s3f_stmt.
Proof.
  unfold dsb_s3f_stmt, dsb_lhr, dsb_feed, dsb_ret2, dsb_frame, dsb_spl.
  intros ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x
         s10x s11x xni F fc m lo R FL CBUF RET FED RM STF AOUT MV9 MADE B4 STD PL IK NI SIN
         ST LO FR HRW HPL0 HPL1 HPLA CPL CIK CNI CSIN ZNI ZSIN CIS CERR HNI HIK HSIN HFED HMADE HCB0 HCB1 HCBF D1 MI.
  cbn [app] in FR.
  destruct HRW as [[HR0 [HR1 [HRA ZSR]]] HRS].
  pose proof (Z.mod_pos_bound IK NI ltac:(lia)) as RIX.
  set (k := IK mod NI) in *. assert (Ek : k = IK mod NI) by reflexivity. clearbody k.
  assert (SH : forall x, shad x = Z.shiftr x 3 + SHB)
    by (intro x; unfold shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (munch_refl [(R + 120, R + 132)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  repeat rewrite SH in FR. repeat rewrite SH.
  (* the picked piece entry, in the form the image computes its address *)
  replace (PL + 24 * k + 240) with (PL + 240 + 24 * k) in ZSIN by lia.
  (* snez / seqz / xor at        : the two cases of cbuf *)
  destruct (Z.eq_dec CBUF 0) as [HC0 | HC0];
    [ assert (HF0 : FED = 0) by (apply HCBF; exact HC0); subst CBUF FED | ].
  (*         ..        : shadow(r + 128), is.avail_in, fed < made, shadow(r), pl non-NULL *)
  all: dsb_pc.
  all: zstep; dsb_br.
  all: dsb_pc.
  all: zstep.
  all: dsb_pc.
  all: dsb_br.
  all: dsb_pc.
  all: dsb_br.
  all: dsb_pc.
  all: zstep.
  all: dsb_pc.
  all: zstep; dsb_br.
  all: zstep; dsb_br.
  all: dsb_pc.
  (*         ..        : pl aligned, shadow(pl + 40), ni non-zero, shadow(r + 248) *)
  all: zstep; dsb_br.
  all: do 4 zstep; dsb_br.
  all: zstep.
  all: rewrite ?(U_inflate_call.ic_zx32_small NI) by lia.
  all: dsb_br.
  all: do 3 zstep; dsb_br.
  all: dsb_pc.
  (*         ..        : ik, pl + 240, ik % ni, 24 * that, the pointer-overflow check *)
  all: do 6 zstep.
  all: rewrite ?(U_inflate_call.ic_remu_zx32 IK NI) by lia.
  all: rewrite ?(U_rt_piece.remu_val IK NI) by lia.
  all: rewrite <- ?Ek.
  all: rewrite ?(U_inflate_call.ic_times24 k) by lia.
  all: zstep.
  all: dsb_br.
  all: dsb_pc.
  (*         ..        : cbuf + fed, its overflow check, the null-pointer-arithmetic check *)
  all: zstep; dsb_br.
  all: do 3 zstep.
  all: dsb_br.
  all: dsb_pc.
  (*         ..        : the entry's address, its shadow, pl->i[k].in, made - fed, n = min of the two *)
  all: zstep.
  all: do 3 zstep; dsb_br.
  (* the load solver wants a literal last: the cell's own form, pl + 24 k + 240 *)
  all: replace (PL + 240 + 24 * k) with (PL + 24 * k + 240) by lia.
  all: zstep.
  all: zstep.
  all: dsb_br.
  all: match goal with |- evt _ _ (MS _ _ (Z_to_bv _ 553580) _ _ _ _) => zstep | _ => idtac end.
  all: dsb_pc.
  (*         ..        : shadow(r + 120), is.next_in = cbuf + fed, shadow(r + 128), is.avail_in = n, fed += n *)
  all: do 3 zstep; dsb_br.
  all: zstep.
  all: try fix0.   (* cbuf = 0: the stored 0 is a literal (the agent's fix0) *)
  all: tz R ZSR.   (* r's shadow granules, to the stored memory (the agent's tz) *)
  all: zstep; dsb_br.
  all: zstep.
  all: try fix0.
  all: tz R ZSR.
  all: zstep.
  all: dsb_pc.
  (*         ..        : shadow(r + 128), is.avail_in <> 0, shadow(r + 256), r->is.err = 0 *)
  all: zstep; dsb_br.
  all: zstep.
  all: rewrite ?U_run_init.ri_sx32_small by lia.
  all: dsb_br.
  all: dsb_pc.
  all: do 3 zstep; dsb_br.
  all: zstep; dsb_br.
  all: dsb_pc.
  (*         ..        : a1 = sp + 160, a0 = r, jal inflate_call *)
  all: do 3 zstep.
  all: dsb_pc.
  all: rewrite ?U_run_init.ri_sx32_small by lia.
  all: try rewrite Z.min_l by lia.
  all: try rewrite Z.min_r by lia.
  (* the image adds fed + cbuf; the post names cbuf + fed *)
  all: try (match goal with H : rw_cells _ _ _ (C8 (Z_to_bv 64 (?x + ?y)) :: C4 _ :: nil) |- _ =>
              rewrite (Z.add_comm x y) in H end).
  all: apply evt_done; do 4 eexists; split;
    [ first [ reflexivity | (match goal with |- ?g => idtac "S3F-EQ" g end; fail 1) ] | ].
  all: repeat (split; [ first [ eassumption | (match goal with |- ?g => idtac "S3F-CJ" g end; fail 1) ] |]).
  all: first [ eassumption | (match goal with |- ?g => idtac "S3F-LAST" g end; fail 1) ].
Qed.

(** Segment 3i, from the feed loop's head: is.avail_in != 0 (inflate still has input); inflate not ended; on to
    inflate_call(r, sp+160).  No memory is touched. *)
Definition dsb_s3i_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R CBUF RET FED STF MADE IAIN : Z),
    dsb_rro m R ->
    ro_cells psegs m (R + 128) [C4 (wz IAIN)] -> 1 <= IAIN < 2 ^ 31 -> ro_cells psegs m (R + 256) [C4 (wz 0)] ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz dsb_ret2) sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) (wz R) (wz (bv_unsigned sp + 160))
                               a2 a3 a4 a5 a6 a7 (wz STF) (wz SHB) (wz (shad (R + 128))) (wz MADE) (wz FED)
                               (wz CBUF) (wz (R + 128)) (wz (R + 120)) (wz (R + 248)) (wz RET) t3 t4 t5 t6)
                          F (wz rtb_inflate_call_entry) fc None m (seg_rom psegs))
      (MS (dsb_lhr ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 R STF RET FED CBUF MADE)
          F (wz dsb_feed) fc None m (seg_rom psegs)).

Theorem dsb_s3i_proof : dsb_s3i_stmt.
Proof.
  unfold dsb_s3i_stmt, dsb_lhr, dsb_feed, dsb_ret2. intros ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m R CBUF RET FED STF MADE IAIN HRO HIA HIR HZ.
  unfold dsb_rro in HRO. destruct HRO as [HR0 [HR1 [HRA ZSR]]].
  assert (SH : forall x, shad x = Z.shiftr x 3 + SHB) by (intro x; unfold shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E0 : negb (bv_eqb (wz 0) (wz 0)) = false) by (vm_compute; reflexivity).
  repeat rewrite SH.
  zstep. try rewrite E0.
  zstep. try rewrite E0.
  zstep. rewrite U_run_init.ri_sx32_small by lia.
  zstep. if_cases K; zify_cond K.
  all: try (exfalso; lia).
  zstep. try rewrite E0.
  zstep. try rewrite E0.
  zstep. rewrite U_run_init.ri_sx32_small by lia.
  zstep. if_cases K1; zify_cond K1.
  all: try (exfalso; lia).
  zstep. zstep. zstep. zstep. try rewrite E0.
  zstep. try rewrite (U_run_init.ri_sx32_small 0) by lia.
  zstep. try rewrite E0.
  zstep. zstep. zstep.
  repeat rewrite <- SH.
  apply evt_done. reflexivity.
Qed.

(** Segment 3x, from the feed loop's head: is.avail_in = 0, all made bytes fed, deflate did not end: on to the
    loop's exit (       ).  No memory is touched. *)
Definition dsb_s3x_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R CBUF RET FED STF MADE : Z),
    dsb_rro m R ->
    ro_cells psegs m (R + 128) [C4 (wz 0)] -> FED = MADE -> 0 <= MADE < 2 ^ 31 ->
    RET <> 1 -> - 2 ^ 31 <= RET < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (dsb_lhr ra sp gp tp t0 t1 t2 (wz 1) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 R STF RET FED CBUF MADE)
                          F (wz dsb_exit) fc None m (seg_rom psegs))
      (MS (dsb_lhr ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 R STF RET FED CBUF MADE)
          F (wz dsb_feed) fc None m (seg_rom psegs)).

Theorem dsb_s3x_proof : dsb_s3x_stmt.
Proof.
  unfold dsb_s3x_stmt, dsb_lhr, dsb_feed, dsb_exit. intros ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m R CBUF RET FED STF MADE HRO HIZ HFM HM HRET HRET2.
  subst FED.
  unfold dsb_rro in HRO. destruct HRO as [HR0 [HR1 [HRA ZSR]]].
  assert (SH : forall x, shad x = Z.shiftr x 3 + SHB) by (intro x; unfold shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E0 : negb (bv_eqb (wz 0) (wz 0)) = false) by (vm_compute; reflexivity).
  repeat rewrite SH.
  zstep. try rewrite E0.
  zstep. try rewrite E0.
  zstep. try rewrite (U_run_init.ri_sx32_small 0) by lia.
  zstep. try rewrite E0.
  zstep. if_cases K; zify_cond K.
  all: try (exfalso; lia).
  zstep. try rewrite E0.
  zstep. try rewrite E0.
  zstep. try rewrite (U_run_init.ri_sx32_small 0) by lia.
  zstep. try rewrite E0.
  zstep. if_cases K1; zify_cond K1.
  all: try (exfalso; lia).
  zstep. zstep. if_cases K5; zify_cond K5.
  all: try (exfalso; lia).
  repeat rewrite <- SH.
  apply evt_done. reflexivity.
Qed.

(** Segment 3e, from the feed loop's head: all made bytes fed, deflate ended (Z_STREAM_END) and so has inflate:
    deflate_step returns 0 (go on).  No memory is touched; the frame is released. *)
Definition dsb_s3e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R FL CBUF FED RM STF AOUT MV9 MADE B4 STD IE : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      (dsb_frame R FL RM B4 (wz AOUT) (wz STD) (wz MV9) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    dsb_rro m R ->
    ro_cells psegs m (R + 128) [C4 (wz 0)] -> FED = MADE -> 0 <= MADE < 2 ^ 31 ->
    ro_cells psegs m (R + 256) [C4 (wz IE)] -> 1 <= IE < 2 ^ 31 ->
    (bv_unsigned sp + 272 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 272)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 272))
      (MS (dsb_lhr ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 R STF 1 FED CBUF MADE)
          F (wz dsb_feed) fc None m (seg_rom psegs)).

Theorem dsb_s3e_proof : dsb_s3e_stmt.
Proof.
  unfold dsb_s3e_stmt, dsb_lhr, dsb_feed. intros ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x F fc m lo R FL CBUF FED RM STF AOUT MV9 MADE B4 STD IE ST LO FR HRO HIZ HFM HM HIE HIR HDJ MI.
  subst FED.
  unfold dsb_frame, dsb_spl in FR. cbn [app] in FR.
  unfold dsb_rro in HRO. destruct HRO as [HR0 [HR1 [HRA ZSR]]].
  assert (SH : forall x, shad x = Z.shiftr x 3 + SHB) by (intro x; unfold shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E0 : negb (bv_eqb (wz 0) (wz 0)) = false) by (vm_compute; reflexivity).
  repeat rewrite SH.
  zstep. try rewrite E0.
  zstep. try rewrite E0.
  zstep. try rewrite (U_run_init.ri_sx32_small 0) by lia.
  zstep. try rewrite E0.
  zstep. if_cases K; zify_cond K.
  all: try (exfalso; lia).
  zstep. try rewrite E0.
  zstep. try rewrite E0.
  zstep. try rewrite (U_run_init.ri_sx32_small 0) by lia.
  zstep. try rewrite E0.
  zstep. if_cases K1; zify_cond K1.
  all: try (exfalso; lia).
  zstep. zstep. if_cases K2; zify_cond K2.
  all: try (exfalso; lia).
  zstep. zstep. zstep.
  zstep. try rewrite E0.
  zstep. try rewrite (U_run_init.ri_sx32_small IE) by lia.
  zstep. if_cases K3; zify_cond K3.
  all: try (exfalso; lia).
  do 16 zstep.
  release_frame FR ST (bv_unsigned sp + 272).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment 3c, from the feed loop's head: all made bytes fed, deflate ended, inflate not yet: on to
    inflate_call(r, sp+160) to drain inflate's output.  No memory is touched. *)
Definition dsb_s3c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R CBUF FED STF MADE : Z),
    dsb_rro m R ->
    ro_cells psegs m (R + 128) [C4 (wz 0)] -> FED = MADE -> 0 <= MADE < 2 ^ 31 ->
    ro_cells psegs m (R + 256) [C4 (wz 0)] ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz dsb_ret2) sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) (wz R) (wz (bv_unsigned sp + 160))
                               a2 a3 a4 a5 a6 a7 (wz STF) (wz SHB) (wz (shad (R + 128))) (wz MADE) (wz FED)
                               (wz CBUF) (wz (R + 128)) (wz (R + 120)) (wz (R + 248)) (wz 1) t3 t4 t5 t6)
                          F (wz rtb_inflate_call_entry) fc None m (seg_rom psegs))
      (MS (dsb_lhr ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 R STF 1 FED CBUF MADE)
          F (wz dsb_feed) fc None m (seg_rom psegs)).

Theorem dsb_s3c_proof : dsb_s3c_stmt.
Proof.
  unfold dsb_s3c_stmt, dsb_lhr, dsb_feed, dsb_ret2. intros ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m R CBUF FED STF MADE HRO HIZ HFM HM HIE.
  subst FED.
  unfold dsb_rro in HRO. destruct HRO as [HR0 [HR1 [HRA ZSR]]].
  assert (SH : forall x, shad x = Z.shiftr x 3 + SHB) by (intro x; unfold shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E0 : negb (bv_eqb (wz 0) (wz 0)) = false) by (vm_compute; reflexivity).
  repeat rewrite SH.
  zstep. try rewrite E0.
  zstep. try rewrite E0.
  zstep. try rewrite (U_run_init.ri_sx32_small 0) by lia.
  zstep. try rewrite E0.
  zstep. if_cases K; zify_cond K.
  all: try (exfalso; lia).
  zstep. try rewrite E0.
  zstep. try rewrite E0.
  zstep. try rewrite (U_run_init.ri_sx32_small 0) by lia.
  zstep. try rewrite E0.
  zstep. if_cases K1; zify_cond K1.
  all: try (exfalso; lia).
  zstep. zstep. if_cases K2; zify_cond K2.
  all: try (exfalso; lia).
  zstep. zstep. zstep.
  zstep. try rewrite E0.
  zstep. try rewrite (U_run_init.ri_sx32_small 0) by lia.
  zstep. try rewrite E0.
  zstep. zstep. zstep. zstep.
  repeat rewrite <- SH.
  apply evt_done. reflexivity.
Qed.

(** Segment 4r: the feed site's inflate_call returned [G] != 0 (stop): deflate_step returns 1.  No memory is
    touched; the frame is released. *)
Definition dsb_s4r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R FL RM B4 G : Z) (w64 w72 w80 : word),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      (dsb_frame R FL RM B4 w64 w72 w80 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    G <> 0 -> - 2 ^ 31 <= G < 2 ^ 31 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 272)) gp tp t0 t1 t2 s0x s1x (wz 1) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 272))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz dsb_ret2) fc None m (seg_rom psegs)).

Theorem dsb_s4r_proof : dsb_s4r_stmt.
Proof.
  unfold dsb_s4r_stmt, dsb_ret2. intros ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x F fc m lo R FL RM B4 G w64 w72 w80 ST LO FR GNZ GR MI.
  unfold dsb_frame, dsb_spl in FR. cbn [app] in FR.
  zstep. if_cases KG; zify_cond KG.
  all: try (exfalso; lia).
  do 17 zstep.
  release_frame FR ST (bv_unsigned sp + 272).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment 4g: the feed site's inflate_call returned 0 (go on); the feed stall count is reset when *moved1, else
    counted (at most 1024); back to the feed loop's head.  No memory is touched. *)
Definition dsb_s4g_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R CBUF RET FED STF MADE MV1 : Z),
    rw_cells psegs m (bv_unsigned sp + 160) [C4 (wz MV1)] ->
    0 <= MV1 < 2 ^ 31 -> 0 <= STF < 2 ^ 31 -> (MV1 = 0 -> STF < 1024) ->
    evt psegs (fun ms' => exists a0' : word,
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) a0' a1 a2 a3 a4 a5 a6 a7
                               (wz (ds_stall MV1 STF)) (wz SHB) (wz (shad (R + 128))) (wz MADE) (wz FED)
                               (wz CBUF) (wz (R + 128)) (wz (R + 120)) (wz (R + 248)) (wz RET) t3 t4 t5 t6)
                          F (wz dsb_feed) fc None m (seg_rom psegs))
      (MS (dsb_lhr ra sp gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 R STF RET FED CBUF MADE)
          F (wz dsb_ret2) fc None m (seg_rom psegs)).

Theorem dsb_s4g_proof : dsb_s4g_stmt.
Proof.
  unfold dsb_s4g_stmt, dsb_lhr, dsb_ret2, dsb_feed. intros ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m R CBUF RET FED STF MADE MV1 H1 H2 H3 H4.
  assert (E0 : negb (bv_eqb (wz 0) (wz 0)) = false) by (vm_compute; reflexivity).
  zstep. rewrite E0.
  zstep. rewrite U_run_init.ri_sx32_small by lia.
  zstep. if_cases K; zify_cond K.
  - zstep. zstep. if_cases K2; zify_cond K2.
    all: try (exfalso; assert (STF < 1024) by (apply H4; lia); lia).
    zstep. zstep. rewrite U_deflate_step.ds_swrap32 by lia.
    apply evt_done. eexists. unfold ds_stall. rewrite K. cbn. reflexivity.
  - zstep. zstep. assert (ZE : (MV1 =? 0) = false) by (apply Z.eqb_neq; lia).
    apply evt_done. eexists. unfold ds_stall. rewrite ZE. reflexivity.
Qed.

(** Segment 5l, from the feed loop's exit: deflate goes round again (flush = Z_FINISH, or the output was full,
    or deflate left input): the deflate stall count (sp+72) is reset when moved, else counted (at most 1024);
    ds.next_out = cbuf, ds.avail_out = room; on to deflate(&ds, flush). *)
Definition dsb_s5l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xno xao : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R FL CBUF RET FED RM STF AOUT MV9 MADE B4 STD DAIN : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      (dsb_frame R FL RM B4 (wz AOUT) (wz STD) (wz MV9) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    dsb_rrw m R -> (shad R + 40 <= bv_unsigned sp \/ bv_unsigned sp + 272 <= shad R) ->
    ro_cells psegs m (R + 16) [C4 (wz DAIN)] -> rw_cells psegs m (R + 32) [C8 xno; C4 xao] ->
    ro_cells psegs m (R + 232) [C8 (wz CBUF)] ->
    0 <= FL <= 5 -> 0 <= B4 <= 1 -> 0 <= MV9 <= 1 -> 0 <= STD < 2 ^ 31 -> (MV9 = 0 -> STD < 1024) ->
    0 <= DAIN < 2 ^ 31 -> 0 <= AOUT < 2 ^ 31 -> 0 <= RM < 2 ^ 31 -> 0 <= CBUF < 2 ^ 64 ->
    (FL = 4 \/ AOUT = 0 \/ DAIN <> 0) ->
    (bv_unsigned sp + 272 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz dsb_ret1) sp gp tp (wz (R + 32)) (wz (shad (R + 232))) t2 (wz R) (wz (R + 256))
                               (wz (R + 8)) (wz FL) (wz (shad (R + 32))) a3 a4 a5 (wz (R + 16))
                               (wz (shad (R + 16))) (wz DAIN) (wz SHB) (wz (shad (R + 128))) (wz FL) (wz RM)
                               (wz (R + 8)) (wz (R + 128)) (wz (R + 120)) (wz (R + 248)) (wz RET) t3 t4 t5 t6)
                          F (wz dsb_deflate) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 32) [C8 (wz CBUF); C4 (wz RM)]
                 /\ rw_cells psegs m' (bv_unsigned sp)
                      (dsb_frame R FL RM B4 (wz AOUT) (wz (ds_stall MV9 STD)) (wz MV9) m1 m2 rax s0x s1x s2x s3x s4x
                                 s5x s6x s7x s8x s9x s10x s11x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(bv_unsigned sp + 72, bv_unsigned sp + 80); (R + 32, R + 44)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (dsb_lhr ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 R STF RET FED CBUF MADE)
          F (wz dsb_exit) fc None m (seg_rom psegs)).

Theorem dsb_s5l_proof : dsb_s5l_stmt.
Proof.
  unfold dsb_s5l_stmt, dsb_lhr, dsb_exit, dsb_frame, dsb_spl, dsb_ret1, dsb_deflate. intros ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x xno xao F fc m lo R FL CBUF RET FED RM STF AOUT MV9 MADE B4 STD DAIN ST LO FR HRW HSH HDA HNO HCB HFL HB4 HMV HSTD HSS HDAr HAO HRM HCBr KL D1 MI.
  cbn [app] in FR.
  destruct HRW as [[HR0 [HR1 [HRA ZSR]]] HRS].
  assert (SH : forall x, shad x = Z.shiftr x 3 + SHB) by (intro x; unfold shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (munch_refl [(bv_unsigned sp + 72, bv_unsigned sp + 80); (R + 32, R + 44)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  repeat rewrite SH in FR. repeat rewrite SH.
  (* the ways through the stall count (flush = Z_FINISH or not, moved or not) meet at +0x47c with a0 = 0 *)
  match goal with |- evt _ ?P _ =>
    assert (JN : forall (a1' a2' : word) (m' : mem), stk psegs m' lo (bv_unsigned sp) ->
      rw_cells psegs m' (bv_unsigned sp)
        (dsb_frame R FL RM B4 (wz AOUT) (wz (ds_stall MV9 STD)) (wz MV9) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
          s9x s10x s11x) ->
      ro_cells psegs m' (R + 16) [C4 (wz DAIN)] -> rw_cells psegs m' (R + 32) [C8 xno; C4 xao] ->
      ro_cells psegs m' (R + 232) [C8 (wz CBUF)] ->
      munch [(bv_unsigned sp + 72, bv_unsigned sp + 80); (R + 32, R + 44)] m m' ->
      wmono psegs m m' -> mem_inv psegs m' ->
      evt psegs P (MS (mkR ra sp gp tp (wz (R + 32)) (wz (Z.shiftr (R + 232) 3 + SHB)) t2 (wz R) (wz (R + 256)) (wz 0)
        a1' a2' a3 a4 a5
                           (wz (R + 16)) (wz (Z.shiftr (R + 16) 3 + SHB)) (wz STF) (wz SHB)
                             (wz (Z.shiftr (R + 128) 3 + SHB)) (wz FL) (wz RM)
                           (wz (R + 8)) (wz (R + 128)) (wz (R + 120)) (wz (R + 248)) (wz RET) t3 t4 t5 t6)
                      F (wz (symaddr (Symbols.AsanUbsan.s_deflate_step + 0x47c)%Z)) fc None m' (seg_rom psegs)))
  end.
  { clear MI WM MU HCB HNO HDA FR ST. intros a1' a2' m' ST FR HDA HNO HCB MU WM MI.
    unfold dsb_frame, dsb_spl in FR. cbn [app] in FR. repeat rewrite SH in FR.
    let n := eval vm_compute in dsb_deflate in drvq n R ZSR ltac:(fail).
    rewrite (U_run_init.ri_sx32_small DAIN) by lia.
    apply evt_done; eexists; split; [reflexivity|].
    split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; eassumption. }
  unfold dsb_frame, dsb_spl in JN. cbn [app] in JN. repeat rewrite SH in JN.
  assert (CM : MV9 = 0 \/ MV9 = 1) by lia.
  destruct (Z.eq_dec FL 4) as [F4|F4]; destruct CM as [CM|CM]; subst MV9; cbn [ds_stall Z.eqb] in JN.
  all: s5l_walk R ZSR AOUT DAIN.
  all: try (exfalso; match goal with H : bv_eqb _ _ = _ |- _ => zify_cond H; lia end).
  all: rewrite ?Z.land_0_l; eapply JN; eassumption.
Qed.

(** Segment 5r, from the feed loop's exit: DXBreak (the output was not full and deflate took all input; flush is
    not Z_FINISH) with no marker flush (Z_NO_FLUSH or Z_BLOCK): deflate_step returns 0.  The only store is the
    deflate stall count (sp+72), rewritten with its own value; the frame is released. *)
Definition dsb_s5r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R FL CBUF RET FED RM STF AOUT MV9 MADE B4 STD DAIN : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      (dsb_frame R FL RM B4 (wz AOUT) (wz STD) (wz MV9) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    dsb_rrw m R -> (shad R + 40 <= bv_unsigned sp \/ bv_unsigned sp + 272 <= shad R) ->
    ro_cells psegs m (R + 16) [C4 (wz DAIN)] ->
    (FL = 0 \/ FL = 5) -> 0 <= MV9 <= 1 -> 0 <= STD < 2 ^ 31 -> 0 < AOUT < 2 ^ 31 -> DAIN = 0 ->
    (bv_unsigned sp + 272 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 272)) gp tp (wz (R + 32)) (wz (shad (R + 232))) t2 s0x s1x
                               (wz 0) (wz (FL - 1)) (wz (shad (R + 32))) a3 a4 a5 (wz (R + 16))
                               (wz (shad (R + 16))) s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ stk psegs m' lo (bv_unsigned sp + 272)
                 /\ munch [(bv_unsigned sp + 72, bv_unsigned sp + 80)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (dsb_lhr ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 R STF RET FED CBUF MADE)
          F (wz dsb_exit) fc None m (seg_rom psegs)).

Theorem dsb_s5r_proof : dsb_s5r_stmt.
Proof.
  unfold dsb_s5r_stmt, dsb_lhr, dsb_exit. intros ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x F fc m lo R FL CBUF RET FED RM STF AOUT MV9 MADE B4 STD DAIN ST LO0 FR HRO HZ HDA HFL HMV HSTD HAO HD0 HRL MI.
  unfold dsb_frame, dsb_spl in FR. cbn [app] in FR.
  destruct HRO as [[HR0 [HR1 [HRA ZSR]]] _].
  assert (SH : forall x, shad x = Z.shiftr x 3 + SHB) by (intro x; unfold shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E0 : negb (bv_eqb (wz 0) (wz 0)) = false) by (vm_compute; reflexivity).
  pose proof (munch_refl [(bv_unsigned sp + 72, bv_unsigned sp + 80)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  repeat rewrite SH in FR.
  assert (SX : bv_unsigned (sx32 (wz DAIN)) = DAIN) by (rewrite HD0; vm_compute; reflexivity).
  repeat rewrite SH.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  repeat (first [ rewrite (U_deflate_step.ds_done AOUT DAIN) by lia | rewrite SX | (zstep; try rewrite E0) ]).
  repeat (first [ rewrite (U_deflate_step.ds_lor1 MV9) by lia | rewrite (U_deflate_step.ds_land1 1) by lia | (zstep; try rewrite E0) ]).
  assert (E1 : bv_eqb (wz 1) (wz 0) = false) by (vm_compute; reflexivity).
  rewrite E1.
  do 7 zstep.
  repeat (first [ cif_bv | zstep ]).
  if_cases KX; zify_cond KX.
  2: { exfalso. destruct HFL as [E|E]; subst FL; cbn in KX; lia. }
  repeat (first [ cif_bv | zstep ]).
  release_frame FR ST (bv_unsigned sp + 272).
  apply evt_done. eexists. split; [reflexivity | split; [exact ST | split; [exact MU | split; [exact WM | exact MI]]]].
Qed.

(** Segment 5d, from the feed loop's exit: DXBreak with a marker flush (Z_PARTIAL / SYNC / FULL_FLUSH): the
    drain; inflate's total_out has caught up with deflate's total_in: deflate_step returns 0.  The only store is the
    deflate stall count (sp+72), rewritten with its own value; the frame is released. *)
Definition dsb_s5d_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R FL CBUF RET FED RM STF AOUT MV9 MADE B4 STD DAIN TT : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      (dsb_frame R FL RM B4 (wz AOUT) (wz STD) (wz MV9) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    dsb_rrw m R -> (shad R + 40 <= bv_unsigned sp \/ bv_unsigned sp + 272 <= shad R) ->
    ro_cells psegs m (R + 16) [C4 (wz DAIN)] ->
    ro_cells psegs m (R + 160) [C8 (wz TT)] -> ro_cells psegs m (R + 24) [C8 (wz TT)] -> 0 <= TT < 2 ^ 64 ->
    1 <= FL <= 3 -> 0 <= MV9 <= 1 -> 0 <= STD < 2 ^ 31 -> 0 < AOUT < 2 ^ 31 -> DAIN = 0 ->
    (bv_unsigned sp + 272 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 272)) gp tp (wz (R + 32)) (wz (shad (R + 232))) t2 s0x s1x
                               (wz 0) (wz TT) (wz (shad (R + 32))) a3 a4 a5 (wz (R + 16))
                               (wz (shad (R + 16))) s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ stk psegs m' lo (bv_unsigned sp + 272)
                 /\ munch [(bv_unsigned sp + 72, bv_unsigned sp + 80)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (dsb_lhr ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 R STF RET FED CBUF MADE)
          F (wz dsb_exit) fc None m (seg_rom psegs)).

Theorem dsb_s5d_proof : dsb_s5d_stmt.
Proof.
  unfold dsb_s5d_stmt, dsb_lhr, dsb_exit. intros ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x F fc m lo R FL CBUF RET FED RM STF AOUT MV9 MADE B4 STD DAIN TT ST LO0 FR HRO HZ HDA HTA HTB HTT HFL HMV HSTD HAO HD0 HRL MI.
  unfold dsb_frame, dsb_spl in FR. cbn [app] in FR.
  destruct HRO as [[HR0 [HR1 [HRA ZSR]]] _].
  assert (SH : forall x, shad x = Z.shiftr x 3 + SHB) by (intro x; unfold shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E0 : negb (bv_eqb (wz 0) (wz 0)) = false) by (vm_compute; reflexivity).
  pose proof (munch_refl [(bv_unsigned sp + 72, bv_unsigned sp + 80)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  repeat rewrite SH in FR.
  assert (SX : bv_unsigned (sx32 (wz DAIN)) = DAIN) by (rewrite HD0; vm_compute; reflexivity).
  repeat rewrite SH.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  repeat (first [ rewrite (U_deflate_step.ds_done AOUT DAIN) by lia | rewrite SX | (zstep; try rewrite E0) ]).
  repeat (first [ rewrite (U_deflate_step.ds_lor1 MV9) by lia | rewrite (U_deflate_step.ds_land1 1) by lia | (zstep; try rewrite E0) ]).
  assert (E1 : bv_eqb (wz 1) (wz 0) = false) by (vm_compute; reflexivity).
  rewrite E1.
  do 7 zstep.
  repeat (first [ cif_bv | zstep ]).
  if_cases KX; zify_cond KX.
  1: { exfalso. assert (C : FL = 1 \/ FL = 2 \/ FL = 3) by lia.
       destruct C as [E|[E|E]]; subst FL; cbn in KX; lia. }
  assert (ZSR0 : zshR psegs m0 R 40).
  { unfold zshR in *. eapply bytes_at_transport; [exact ZSR | exact MU | rewrite repeat_length; cbn [disjoint_from]; split; [lia | exact I]]. }
  assert (LTT : negb (bv_ltu (wz TT) (wz TT)) = true) by (unfold bv_ltu; rewrite Z.ltb_irrefl; reflexivity).
  assert (EQT : bv_eqb (wz TT) (wz TT) = true) by apply bv_eqb_refl.
  rewrite ?LTT, ?EQT.
  (repeat (first [ rewrite LTT | rewrite EQT | rw_hl7 | cif_bv | cif_neg | zstep | (tz R ZSR; zstep) | (let K := fresh "K" in if_cases K; zify_cond K; try (exfalso; lia)) ])).
  assert (LD : Z.land 18446744073709551615 STD = STD).
  { rewrite Z.land_comm. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  rewrite ?LD in FR.
  release_frame FR ST (bv_unsigned sp + 272).
  apply evt_done. eexists. split; [unfold mkR; repeat rewrite <- SH; repeat f_equal; try reflexivity; match goal with |- ?G => fail 100 "LEFT" G end | split; [exact ST | split; [exact MU | split; [exact WM | exact MI]]]].
Qed.


(** Segment 5c, from the feed loop's exit: DXBreak with a marker flush, inflate's total_out behind deflate's
    total_in, inflate not ended: the drain loop begins (s7 = 0 its stall count, s9 = 1023, s8 = 3, s2 = r + 160,
    s4 = r + 24, s3 = shadow(r + 256), s5 = shadow(r + 160), s6 = shadow(r + 24)); on to inflate_call(r, sp+164).  The
    only store is the deflate stall count (sp+72), rewritten with its own value. *)
Definition dsb_s5c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R FL CBUF RET FED RM STF AOUT MV9 MADE B4 STD DAIN ITOUT DTIN : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      (dsb_frame R FL RM B4 (wz AOUT) (wz STD) (wz MV9) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    dsb_rrw m R -> (shad R + 40 <= bv_unsigned sp \/ bv_unsigned sp + 272 <= shad R) ->
    ro_cells psegs m (R + 16) [C4 (wz DAIN)] ->
    ro_cells psegs m (R + 160) [C8 (wz ITOUT)] -> ro_cells psegs m (R + 24) [C8 (wz DTIN)] ->
    0 <= ITOUT < DTIN -> DTIN < 2 ^ 64 -> ro_cells psegs m (R + 256) [C4 (wz 0)] ->
    1 <= FL <= 3 -> 0 <= MV9 <= 1 -> 0 <= STD < 2 ^ 31 -> 0 < AOUT < 2 ^ 31 -> DAIN = 0 ->
    (bv_unsigned sp + 272 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz dsb_ret3) sp gp tp (wz (R + 32)) (wz (shad (R + 232))) t2 (wz R) (wz (R + 256))
                               (wz R) (wz (bv_unsigned sp + 164)) (wz (shad (R + 32))) a3 a4 a5 (wz (R + 16))
                               (wz (shad (R + 16))) (wz (R + 160)) (wz (shad (R + 256))) (wz (R + 24))
                               (wz (shad (R + 160))) (wz (shad (R + 24))) (wz 0) (wz 3) (wz 1023) (wz (R + 248))
                               (wz RET) t3 t4 t5 t6)
                          F (wz rtb_inflate_call_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp)
                      (dsb_frame R FL RM B4 (wz AOUT) (wz STD) (wz MV9) m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x
                                 s8x s9x s10x s11x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(bv_unsigned sp + 72, bv_unsigned sp + 80)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (dsb_lhr ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 R STF RET FED CBUF MADE)
          F (wz dsb_exit) fc None m (seg_rom psegs)).

Theorem dsb_s5c_proof : dsb_s5c_stmt.
Proof.
  unfold dsb_s5c_stmt, dsb_lhr, dsb_exit. intros ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x F fc m lo R FL CBUF RET FED RM STF AOUT MV9 MADE B4 STD DAIN ITOUT DTIN ST LO0 FR HRO HZ HDA HIT HDT HLT HDL HR2 HFL HMV HSTD HAO HD0 HRL MI.
  unfold dsb_frame, dsb_spl in FR. cbn [app] in FR.
  destruct HRO as [[HR0 [HR1 [HRA ZSR]]] _].
  assert (SH : forall x, shad x = Z.shiftr x 3 + SHB) by (intro x; unfold shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E0 : negb (bv_eqb (wz 0) (wz 0)) = false) by (vm_compute; reflexivity).
  pose proof (munch_refl [(bv_unsigned sp + 72, bv_unsigned sp + 80)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  repeat rewrite SH in FR.
  assert (SX : bv_unsigned (sx32 (wz DAIN)) = DAIN) by (rewrite HD0; vm_compute; reflexivity).
  repeat rewrite SH.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  repeat (first [ rewrite (U_deflate_step.ds_done AOUT DAIN) by lia | rewrite SX | (zstep; try rewrite E0) ]).
  repeat (first [ rewrite (U_deflate_step.ds_lor1 MV9) by lia | rewrite (U_deflate_step.ds_land1 1) by lia | (zstep; try rewrite E0) ]).
  assert (E1 : bv_eqb (wz 1) (wz 0) = false) by (vm_compute; reflexivity).
  rewrite E1.
  do 7 zstep.
  repeat (first [ cif_bv | zstep ]).
  if_cases KX; zify_cond KX.
  1: { exfalso. assert (C : FL = 1 \/ FL = 2 \/ FL = 3) by lia.
       destruct C as [E|[E|E]]; subst FL; cbn in KX; lia. }
  assert (ZSR0 : zshR psegs m0 R 40).
  { unfold zshR in *. eapply bytes_at_transport; [exact ZSR | exact MU | rewrite repeat_length; cbn [disjoint_from]; split; [lia | exact I]]. }
  assert (W1 : bv_wrap 64 ITOUT = ITOUT) by (unfold bv_wrap; apply Z.mod_small; unfold bv_modulus; lia).
  assert (W2 : bv_wrap 64 DTIN = DTIN) by (unfold bv_wrap; apply Z.mod_small; unfold bv_modulus; lia).
  assert (LT : negb (bv_ltu (wz ITOUT) (wz DTIN)) = false).
  { assert (H : bv_ltu (wz ITOUT) (wz DTIN) = true) by (unfold bv_ltu; repeat rewrite Z_to_bv_unsigned; rewrite W1, W2; apply Z.ltb_lt; lia).
    rewrite H. reflexivity. }
  rewrite ?LT.
  drvp 555004 R ZSR.
  repeat rewrite <- SH in *.
  assert (HL7 : Z.land (R + 256) 7 = 0).
  { change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. rewrite Zplus_mod, HRA. reflexivity. }
  apply evt_done. exists m0. split; [unfold dsb_ret3, rtb_inflate_call_entry, mkR; repeat rewrite SH; repeat f_equal; try reflexivity; try (rewrite HL7; reflexivity); match goal with |- ?G => fail 100 "LEFT" G end|].
  assert (LD : Z.land 18446744073709551615 STD = STD).
  { rewrite Z.land_comm. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  rewrite LD in FR.
  split; [unfold dsb_frame, dsb_spl; cbn [app]; exact FR|].
  split; [exact ST|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

(** the drain loop's registers at the return of its inflate_call *)
Definition dsb_dr (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s11 t3 t4 t5 t6 : word) (R S1 : Z) :=
  mkR ra sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) a0 a1 a2 a3 a4 a5 a6 a7 (wz (R + 160)) (wz (shad (R + 256)))
      (wz (R + 24)) (wz (shad (R + 160))) (wz (shad (R + 24))) (wz S1) (wz 3) (wz 1023) (wz (R + 248)) s11
      t3 t4 t5 t6.

(** Segment 6r: the drain site's inflate_call returned [G] != 0 (stop): deflate_step returns 1.  No memory is
    touched; the frame is released. *)
Definition dsb_s6r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R FL RM B4 G : Z) (w64 w72 w80 : word),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      (dsb_frame R FL RM B4 w64 w72 w80 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    G <> 0 -> - 2 ^ 31 <= G < 2 ^ 31 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 272)) gp tp t0 t1 t2 s0x s1x (wz 1) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 272))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz dsb_ret3) fc None m (seg_rom psegs)).

Theorem dsb_s6r_proof : dsb_s6r_stmt.
Proof.
  unfold dsb_s6r_stmt, dsb_ret3. intros ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x F fc m lo R FL RM B4 G w64 w72 w80 ST LO FR GNZ GR MI.
  unfold dsb_frame, dsb_spl in FR. cbn [app] in FR.
  zstep. if_cases KG; zify_cond KG.
  all: try (exfalso; lia).
  do 17 zstep.
  release_frame FR ST (bv_unsigned sp + 272).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment 6c: the drain site's inflate_call returned 0; the drain stall count (s7) is reset when *moved2, else
    counted (at most 1024); inflate's total_out still behind deflate's total_in and inflate not ended: round the drain
    loop to inflate_call(r, sp+164).  No memory is touched. *)
Definition dsb_s6c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R S1 MV2 ITOUT DTIN : Z),
    dsb_rro m R ->
    rw_cells psegs m (bv_unsigned sp + 164) [C4 (wz MV2)] ->
    ro_cells psegs m (R + 160) [C8 (wz ITOUT)] -> ro_cells psegs m (R + 24) [C8 (wz DTIN)] ->
    0 <= ITOUT < DTIN -> DTIN < 2 ^ 64 -> ro_cells psegs m (R + 256) [C4 (wz 0)] ->
    0 <= MV2 < 2 ^ 31 -> 0 <= S1 < 2 ^ 31 -> (MV2 = 0 -> S1 < 1024) ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz dsb_ret3) sp gp tp t0 t1 t2 (wz R) (wz (R + 256)) (wz R) (wz (bv_unsigned sp + 164))
                               a2 a3 a4 a5 a6 a7 (wz (R + 160)) (wz (shad (R + 256))) (wz (R + 24))
                               (wz (shad (R + 160))) (wz (shad (R + 24))) (wz (ds_stall MV2 S1)) (wz 3) (wz 1023)
                               (wz (R + 248)) s11 t3 t4 t5 t6)
                          F (wz rtb_inflate_call_entry) fc None m (seg_rom psegs))
      (MS (dsb_dr ra sp gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s11 t3 t4 t5 t6 R S1)
          F (wz dsb_ret3) fc None m (seg_rom psegs)).

Theorem dsb_s6c_proof : dsb_s6c_stmt.
Proof.
  unfold dsb_s6c_stmt, dsb_dr, dsb_ret3. intros ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s11 t3 t4 t5 t6 F fc m R S1 MV2 ITOUT DTIN HRO HW HI HD HLT HDL HRP HM HS1 HZ.
  unfold dsb_rro in HRO. destruct HRO as [HR0 [HR1 [HRA ZSR]]].
  assert (SH : forall x, shad x = Z.shiftr x 3 + SHB) by (intro x; unfold shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E0 : negb (bv_eqb (wz 0) (wz 0)) = false) by (vm_compute; reflexivity).
  zstep. rewrite E0.
  zstep. rewrite U_run_init.ri_sx32_small by lia.
  zstep. if_cases K; zify_cond K.
  - zstep. if_cases K2; zify_cond K2.
    all: try (exfalso; assert (S1 < 1024) by (apply HZ; lia); lia).
    zstep. try rewrite U_deflate_step.ds_swrap32 by lia.
    repeat rewrite SH. do 7 (zstep; try rewrite (U_run_init.ri_sx32_small 0) by lia; try rewrite E0). if_cases K3; zify_cond K3.
    all: try (exfalso; lia).
    do 7 (zstep; try rewrite (U_run_init.ri_sx32_small 0) by lia; try rewrite E0).
    apply evt_done. unfold ds_stall. rewrite (proj2 (Z.eqb_eq MV2 0) K). reflexivity.
  - zstep. zstep. repeat rewrite SH. assert (ZE : (MV2 =? 0) = false) by (apply Z.eqb_neq; lia).
    do 7 (zstep; try rewrite (U_run_init.ri_sx32_small 0) by lia; try rewrite E0). if_cases K3; zify_cond K3.
    all: try (exfalso; lia).
    do 7 (zstep; try rewrite (U_run_init.ri_sx32_small 0) by lia; try rewrite E0).
    apply evt_done. unfold ds_stall. rewrite ZE. reflexivity.
Qed.

(** Segment 6e: the drain site's inflate_call returned 0 (stall count checked as in 6c); inflate's total_out has
    caught up with deflate's total_in: deflate_step returns 0.  No memory is touched; the frame is released. *)
Definition dsb_s6e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s11 t3 t4 t5 t6 : word)
         (m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R FL RM B4 S1 MV2 TT : Z) (w64 w72 w80 : word),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      (dsb_frame R FL RM B4 w64 w72 w80 m1 (wz MV2) rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    dsb_rro m R ->
    ro_cells psegs m (R + 160) [C8 (wz TT)] -> ro_cells psegs m (R + 24) [C8 (wz TT)] -> 0 <= TT < 2 ^ 64 ->
    0 <= MV2 < 2 ^ 31 -> 0 <= S1 < 2 ^ 31 -> (MV2 = 0 -> S1 < 1024) ->
    (bv_unsigned sp + 272 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 272)) gp tp t0 t1 t2 s0x s1x (wz 0) (wz TT) a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 272))
      (MS (dsb_dr ra sp gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s11 t3 t4 t5 t6 R S1)
          F (wz dsb_ret3) fc None m (seg_rom psegs)).

Theorem dsb_s6e_proof : dsb_s6e_stmt.
Proof.
  unfold dsb_s6e_stmt, dsb_dr, dsb_ret3. intros ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s11 t3 t4 t5 t6 m1 m2 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x F fc m lo R FL RM B4 S1 MV2 TT w64 w72 w80 ST LO FR HRO HI HD HTT HM HS1 HZ HDJ MI.
  unfold dsb_frame, dsb_spl in FR. cbn [app] in FR.
  unfold dsb_rro in HRO. destruct HRO as [HR0 [HR1 [HRA ZSR]]].
  assert (SH : forall x, shad x = Z.shiftr x 3 + SHB) by (intro x; unfold shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E0 : negb (bv_eqb (wz 0) (wz 0)) = false) by (vm_compute; reflexivity).
  zstep. rewrite E0.
  zstep. rewrite U_run_init.ri_sx32_small by lia.
  zstep. if_cases K; zify_cond K.
  - zstep. if_cases K2; zify_cond K2.
    all: try (exfalso; assert (S1 < 1024) by (apply HZ; lia); lia).
    zstep. try rewrite U_deflate_step.ds_swrap32 by lia.
    repeat rewrite SH. do 7 (zstep; try rewrite (U_run_init.ri_sx32_small 0) by lia; try rewrite E0).
    if_cases K3; zify_cond K3.
    all: try (exfalso; lia).
    zstep. zstep. if_cases K4; zify_cond K4.
    all: try (exfalso; lia).
    do 16 zstep.
    release_frame FR ST (bv_unsigned sp + 272).
    apply evt_done. split; [reflexivity | exact ST].
  - zstep. zstep. repeat rewrite SH. assert (ZE : (MV2 =? 0) = false) by (apply Z.eqb_neq; lia).
    do 7 (zstep; try rewrite (U_run_init.ri_sx32_small 0) by lia; try rewrite E0).
    if_cases K3; zify_cond K3.
    all: try (exfalso; lia).
    zstep. zstep. if_cases K4; zify_cond K4.
    all: try (exfalso; lia).
    do 16 zstep.
    release_frame FR ST (bv_unsigned sp + 272).
    apply evt_done. split; [reflexivity | exact ST].
Qed.
