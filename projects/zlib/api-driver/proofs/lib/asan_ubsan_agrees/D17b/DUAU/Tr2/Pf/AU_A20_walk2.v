(* EDITION 2 (                    , SUPERSEDES             ; tree D17b/DUAU/Tr2/Pf/AU_A20_walk2.v):    , one home. Part 1
   (D17b/DUAU/Tr2/Pf/AU_A20_walk1) is Required, and the five declarations both parts carried are dropped here:
   AU20_RET_INF, AU20_TAIL, land7_mod8A, shr3_leA, shr3_rng14_20, and the       Ltacs au20_show / au20_probe (part 1's,
   the same text). Nothing else changed. *)
(*                      (              reclaim       ,     ; WALK ONLY, the proof waits on the AU proof library,     ):
            's part-2 draft (md5         , frozen       ), completed: au20_xc written with its continuation (the four cursor
   clears, the rc status by rcstat20, s5 / s6 reloads); the lwu / lbu / produced forms normalised (zx32_small20,
   u8_unsigned20, produced20); au20_h1's stack words at SP - 16. Built rc 0 over       alone.
                        (             ): ARM 20 (OP_INF_PUSH) on the r2 ASAN+UBSAN pin, PART 2: back from inflate to the rc
   clamp (                           ,             ,             ; target_run-relative). WALK FIRST (    ).
     +0x1634 rc -> s6 ; the shadow checks of s + 32, s + 8 ; note(V, "inf_push wb=%d flush=%d in=%lu cap=%lu rc=%d lef..",
             hn - 64, flush, n, cap, rc, avail_in) (au20_r: part 3)
     +0x16a0 report(V, "inf_push", rc, sc_out, produced) ; +0x16c0 note_counters(V, s) ; +0x16cc note_msg(V, s)
     +0x16d8 hdr := *(slot 336) ; s8 := 1 ; s9 := s + 8 (slot 152) ; hdr == NULL -> +0x1850 | the header note (part 3)
     +0x17e0 .. +0x184c the holder's extra / name / comment buffers (holder = slot 336: words 8, 16, 24; lengths 32, 36, 40),
             each reported when non-NULL: report(V, "  hdr_extra" | "  hdr_name" | "  hdr_comm", 0, buf, len)
     +0x1850 keep(V, 1, sc_out, produced) ; +0x1868 the four cursors cleared behind their shadow checks (part 3) ;
             rc := (rc >= 2 unsigned) ; op back (slot 360) ; j +0x35e4
   Strings (                ): "inf_push" = AddrAU.d___str__104, "  hdr_extra" = d___str__116, "  hdr_name" = d___str__117,
   "  hdr_comm" = d___str__118. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require Import AU_A20_walk1.   (* ed.2: part 1, one home *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition AU20_FMT_push : Z := AddrAU.d___str__63.   (** "inf_push wb=%d flush=%d in=%lu cap=%lu rc=%d lef.." *)
Definition AU20_RET_N1 : Z := (addr! (AddrAU.f_target_run + 0x16a0)).
Definition AU20_RET_REP : Z := (addr! (AddrAU.f_target_run + 0x16c0)).
Definition AU20_RET_NC : Z := (addr! (AddrAU.f_target_run + 0x16cc)).
Definition AU20_RET_NM : Z := (addr! (AddrAU.f_target_run + 0x16d8)).
Definition AU20_RET_HN : Z := (addr! (AddrAU.f_target_run + 0x17e0)).    (** the header note's return *)
Definition AU20_RET_X1 : Z := (addr! (AddrAU.f_target_run + 0x1808)).
Definition AU20_X2 : Z := (addr! (AddrAU.f_target_run + 0x180c)).
Definition AU20_RET_X2 : Z := (addr! (AddrAU.f_target_run + 0x182c)).
Definition AU20_X3 : Z := (addr! (AddrAU.f_target_run + 0x1830)).
Definition AU20_KEEP : Z := (addr! (AddrAU.f_target_run + 0x1850)).      (** also the third report's return *)
Definition AU20_RET_KP : Z := (addr! (AddrAU.f_target_run + 0x1868)).
Definition AU20_W_push : Z := AddrAU.d___str__104.    (** "inf_push" *)
Definition AU20_W_extra : Z := AddrAU.d___str__116.   (** "  hdr_extra" *)
Definition AU20_W_name : Z := AddrAU.d___str__117.    (** "  hdr_name" *)
Definition AU20_W_comm : Z := AddrAU.d___str__118.    (** "  hdr_comm" *)

(** (      D17b/DUA/Tr2/Sp/ASegKitA.v, image free) a shadow check's beqz on a literal 0 byte *)
Ltac brF_t0 K :=
  first [ brF_t K; try clear K
        | lazymatch goal with |- LibA.ExecF.evtF ?s ?r ?q (MS ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
            change (LibA.ExecF.evtF s r q (MS R Fr a x y z w)) end
        | idtac ].

(** (      D17b/DUA/Tr2/Sp/ASegKitA.v, image free) a read fact for a one-byte shadow cell *)
Ltac sh1 H :=
  lazymatch type of H with u8ro ?segs ?m ?A [?b] =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m A [b] 0 b (wa A) H eq_refl ltac:(lia) ltac:(rewrite Z.add_0_r; reflexivity)) as RD
  end.

(** (ed.2: land7_mod8A, shr3_leA, shr3_rng14_20 are part 1's, Required above) *)
(** lwu of a C4 cell holding a 32-bit value (         , as its U_A20_head.zx32_IP; RULING    ) *)
Lemma zx32_small20 : forall v, 0 <= v < 2^32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v H. unfold zx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. rewrite (Z.mod_small v) by lia. rewrite Z.mod_small by lia.
  reflexivity.
Qed.
(** sltiu a0,s6,2 ; xor s4,a0,1 on a 32-bit signed rc: the arm's result DSL_OK (0) for Z_OK / Z_STREAM_END, else
    DSL_LIBERR (1) (         ; the UBSan twin's s10_rc_IP role) *)
Lemma rcstat20 : forall rcv, -2^31 <= rcv < 2^31 ->
  Z.lxor (Z.b2z (rcv mod 18446744073709551616 <? 2)) 1 = if ((rcv =? 0) || (rcv =? 1))%bool then 0 else 1.
Proof.
  intros rcv R.
  destruct (Z.eq_dec rcv 0) as [->|N0]; [reflexivity|].
  destruct (Z.eq_dec rcv 1) as [->|N1]; [reflexivity|].
  replace ((rcv =? 0) || (rcv =? 1))%bool with false
    by (symmetry; apply Bool.orb_false_iff; split; apply Z.eqb_neq; assumption).
  assert (M : 2 <= rcv mod 18446744073709551616) by (Z.div_mod_to_equations; lia).
  replace (rcv mod 18446744073709551616 <? 2) with false by (symmetry; apply Z.ltb_ge; exact M).
  reflexivity.
Qed.
(** lbu of a byte cell (         , as its U_A20_head.wb_of_add64IP's first step; RULING    ) *)
Lemma u8_unsigned20 : forall v, 0 <= v < 256 -> bv_unsigned (Z_to_bv 8 v) = v.
Proof.
  intros v H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  apply Z.mod_small. exact H.
Qed.
(** lw avail_out ; subw from cap ; sll 32 ; srl 32: produced = cap - avail_out (         , as its U_A20_head.produced_UIP;
    RULING    ) *)
Lemma produced20 : forall oc aout, 0 <= aout <= oc -> oc < 2^31 ->
  (bv_swrap 32 (oc - bv_unsigned (sx32 (Z_to_bv 64 aout))) mod 18446744073709551616) mod 4294967296 = oc - aout.
Proof.
  intros oc aout A O. rewrite sx32_small by lia. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. rewrite (Z.mod_small aout) by lia. rewrite swrap32_id by lia.
  rewrite Z.mod_small by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

(* ed.2: au20_show / au20_probe are part 1's (the same text) *)

(** the slot run and the two statics, as part 1's au20_ctx *)
Definition au20_ctx2 (RNG : LibA.ExecF.footprint) (SP SCO DO : Z) : Prop :=
  0 <= SP /\ SP + 512 <= 2^64 /\ 0 <= SCO /\ SCO + 1224 <= 2^64 /\ 0 < DO < 2^64
  /\ LibA.ExecF.rng RNG SP 512 /\ LibA.ExecF.rng RNG (SCO + 1216) 8.

Ltac ctx20b CTX := destruct CTX as (SP0 & SPB & SCO0 & SCOB & DOR & RS & RO).

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (SP vA SCO DO : Z).

  (** [au20_n1] +0x16a0: report(V, "inf_push", rc, sc_out, produced) *)
  Lemma au20_n1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au20_ctx2 RNG SP SCO DO -> mem_inv psegs m ->
    rw_cells psegs m (SP + 424) [C8 (wz SCO)] -> rw_cells psegs m (SCO + 1216) [C8 (wz DO)] ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU20_RET_REP) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz AU20_W_push) x22 (wz DO) x21 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_report) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_RET_N1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX MI S424 SOC K. unfold AU20_RET_N1, AU20_RET_REP, AU20_W_push in *. ctx20b CTX.
    (* ld a0,424(s1) ; ld a3,1216(a0) ; auipc a0 ; add a1,a0,fmt ; mv a0,s10 ; mv a2,s6 ; mv a4,s5 ; jal dsl_report *)
    do 8 zstep. first [ exact K | au20_probe 21 ].
  Qed.

  (** [au20_cm] +0x16c0 note_counters(V, s) ; +0x16cc note_msg(V, s) *)
  Lemma au20_cm : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pc ra fn : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    (pc, ra, fn) = (AU20_RET_REP, AU20_RET_NC, AddrAU.f_note_counters) \/ (pc, ra, fn) = (AU20_RET_NC, AU20_RET_NM, AddrAU.f_note_msg) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz ra) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) x18 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz fn) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz pc) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CASE K.
    destruct CASE as [E|E]; injection E as -> -> ->; unfold AU20_RET_REP, AU20_RET_NC, AU20_RET_NM in *;
      (* mv a0,s10 ; mv a1,s2 ; jal f *)
      do 3 zstep; exact K.
  Qed.

  (** [au20_h0] +0x16d8, no gz header (hdr = NULL): s8 := 1 ; s9 := slot 152 ; on to keep (+0x1850) *)
  Lemma au20_h0 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (HB p8 : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au20_ctx2 RNG SP SCO DO -> 0 <= HB -> HB + 48 <= 2^64 -> LibA.ExecF.rng RNG HB 48 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 336) [C8 (wz HB)] -> rw_cells psegs m HB [C8 (wz 0)] -> rw_cells psegs m (SP + 152) [C8 (wz p8)] ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz 0) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 (wz 1) (wz p8) (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_KEEP) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_RET_NM) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX HB0 HBB RHB MI S336 HZ S152 K. unfold AU20_RET_NM, AU20_KEEP in *. ctx20b CTX.
    (* ld a0,336(s1) ; ld a0,0(a0) ; li s8,1 ; ld s9,152(s1) ; beqz a0 (taken) *)
    do 5 zstep. brF_t B1. try clear B1. first [ exact K | au20_probe 22 ].
  Qed.

  (** [au20_x] the holder's three buffers (holder HB = slot 336; word 8 / 16 / 24 the buffer, word 32 / 36 / 40 its length):
      each non-NULL one reported: report(V, label, 0, buf, len). One lemma per entry point:
      +0x17e0 (back from the header note: sp += 16), +0x1808 / +0x182c (back from a report: reload HB),
      +0x180c / +0x1830 (a NULL buffer skipped: a0 = HB). *)
  Lemma au20_x1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (HB bx lx : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au20_ctx2 RNG SP SCO DO -> 0 <= HB -> HB + 48 <= 2^64 -> LibA.ExecF.rng RNG HB 48 -> 0 <= bx < 2^64 -> 0 <= lx < 2^32 ->
    mem_inv psegs m -> rw_cells psegs m (SP + 336) [C8 (wz HB)] ->
    rw_cells psegs m (HB + 8) [C8 (wz bx)] -> rw_cells psegs m (HB + 32) [C4 (wz lx)] ->
    (bx <> 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU20_RET_X1) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz AU20_W_extra) (wz 0) (wz bx) (wz lx)
                              x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_report) fc None m (seg_rom psegs))) ->
    (bx = 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz HB) x11 x12 (wz 0) x14
                              x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_X2) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz (SP - 16)) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_RET_HN) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX HB0 HBB RHB BXR LXR MI S336 SB8 SL32 KN KZ.
    unfold AU20_RET_HN, AU20_RET_X1, AU20_X2, AU20_W_extra in *. ctx20b CTX.
    (* add sp,sp,16 ; ld a0,336(s1) ; ld a3,8(a0) ; beqz a3 *)
    zstep. rewrite ?Z.sub_add. zstep. zstep. zstep.
    destruct (Z.eq_dec bx 0) as [E0|NZ].
    - subst bx. brF_t B1. try clear B1. first [ exact (KZ eq_refl) | au20_probe 23 ].
    - brF_f B1. try clear B1.
      (* lwu a4,32(a0) ; auipc a0 ; add a1,a0,fmt ; mv a0,s10 ; li a2,0 ; jal dsl_report *)
      do 6 zstep. rewrite ?(zx32_small20 lx) by lia. first [ exact (KN NZ) | au20_probe 24 ].
  Qed.

  (** +0x1808 / +0x182c: back from a report: a0 := HB, then the next buffer's entry (+0x180c / +0x1830) *)
  Lemma au20_xr : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pc nx HB : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    (pc, nx) = (AU20_RET_X1, AU20_X2) \/ (pc, nx) = (AU20_RET_X2, AU20_X3) ->
    au20_ctx2 RNG SP SCO DO -> mem_inv psegs m -> rw_cells psegs m (SP + 336) [C8 (wz HB)] ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz HB) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz nx) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz pc) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CASE CTX MI S336 K. ctx20b CTX.
    destruct CASE as [E|E]; injection E as -> ->; unfold AU20_RET_X1, AU20_X2, AU20_RET_X2, AU20_X3 in *;
      (* ld a0,336(s1) *)
      zstep; exact K.
  Qed.

  (** +0x180c (name: word 16, length 36, ra +0x182c, next +0x1830) / +0x1830 (comment: word 24, length 40, ra = next =
      +0x1850) with a0 = HB *)
  Lemma au20_xb : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pc ra nx w off lof HB bx lx : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    (pc, ra, nx, w, off, lof) = (AU20_X2, AU20_RET_X2, AU20_X3, AU20_W_name, 16, 36)
    \/ (pc, ra, nx, w, off, lof) = (AU20_X3, AU20_KEEP, AU20_KEEP, AU20_W_comm, 24, 40) ->
    au20_ctx2 RNG SP SCO DO -> 0 <= HB -> HB + 48 <= 2^64 -> LibA.ExecF.rng RNG HB 48 -> 0 <= bx < 2^64 -> 0 <= lx < 2^32 ->
    mem_inv psegs m -> rw_cells psegs m (HB + off) [C8 (wz bx)] -> rw_cells psegs m (HB + lof) [C4 (wz lx)] ->
    (bx <> 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz ra) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz w) (wz 0) (wz bx) (wz lx)
                              x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_report) fc None m (seg_rom psegs))) ->
    (bx = 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz HB) x11 x12 (wz 0) x14
                              x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz nx) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz HB) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz pc) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CASE CTX HB0 HBB RHB BXR LXR MI SB SL KN KZ. ctx20b CTX.
    destruct CASE as [E|E]; injection E as -> -> -> -> -> ->;
      unfold AU20_X2, AU20_RET_X2, AU20_X3, AU20_KEEP, AU20_W_name, AU20_W_comm in *;
      (* ld a3,off(a0) ; beqz a3 *)
      zstep; zstep;
      (destruct (Z.eq_dec bx 0) as [E0|NZ];
       [ subst bx; brF_t B1; try clear B1; first [ exact (KZ eq_refl) | au20_probe 25 ]
       | brF_f B1; try clear B1;
         (* lwu a4,lof(a0) ; auipc a0 ; add a1,a0,fmt ; mv a0,s10 ; li a2,0 ; jal dsl_report *)
         do 6 zstep; rewrite ?(zx32_small20 lx) by lia; first [ exact (KN NZ) | au20_probe 26 ] ]).
  Qed.

  (** [au20_k] +0x1850: keep(V, 1, sc_out, produced) *)
  Lemma au20_k : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au20_ctx2 RNG SP SCO DO -> mem_inv psegs m ->
    rw_cells psegs m (SP + 424) [C8 (wz SCO)] -> rw_cells psegs m (SCO + 1216) [C8 (wz DO)] ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU20_RET_KP) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz 1) (wz DO) x21 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_keep) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_KEEP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX MI S424 SOC K. unfold AU20_KEEP, AU20_RET_KP in *. ctx20b CTX.
    (* ld a0,424(s1) ; ld a2,1216(a0) ; li a1,1 ; mv a0,s10 ; mv a3,s5 ; jal keep *)
    do 6 zstep. first [ exact K | au20_probe 27 ].
  Qed.

  (** [au20_r] +0x1634 (back from inflate, a0 = rc): s6 := rc ; the shadow checks of s + 32 and s + 8 ; the produced count
      cap - avail_out -> s5 ; note(V, fmt, hn - 64, flush, n, cap, rc, avail_in) *)
  Lemma au20_r : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pv rcv cap n flv FLA hb ai ao : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x22 x23 x27 x28 x29 x30 x31 : word),
    au20_ctx2 RNG SP SCO DO -> 0 < pv -> pv + 112 <= 2^47 -> pv mod 8 = 0 ->
    (pv + 112 <= SP \/ SP + 512 <= pv) ->
    (Z.shiftr pv 3 + SHB + 14 <= pv \/ pv + 112 <= Z.shiftr pv 3 + SHB) ->
    (Z.shiftr pv 3 + SHB + 14 <= SP \/ SP + 512 <= Z.shiftr pv 3 + SHB) ->
    -2^31 <= rcv < 2^31 -> 0 <= ao <= cap -> cap < 16385 -> 0 <= n < 2^64 -> 0 <= flv < 2^64 -> 0 < FLA < 2^64 ->
    0 <= hb < 256 -> 0 <= ai < 2^32 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 160) [C8 (wz (Z.shiftr (pv + 32) 3 + SHB)); C8 (wz (Z.shiftr (pv + 8) 3 + SHB))] ->
    rw_cells psegs m (SP + 232) [C8 (wz (pv + 32))] -> rw_cells psegs m (SP + 504) [C1 (Z_to_bv 8 hb)] ->
    rw_cells psegs m (pv + 8) [C4 (wz ai)] -> rw_cells psegs m (pv + 32) [C4 (wz ao)] ->
    u8ro psegs m (Z.shiftr (pv + 8) 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0] ->
    LibA.ExecF.rng RNG pv 40 -> LibA.ExecF.rng RNG (Z.shiftr pv 3 + SHB) 14 ->
    (LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU20_RET_N1) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz AU20_FMT_push)
                              (wz (hb - 64)) (wz flv) (wz n) (wz cap) (wz rcv) (wz ai)
                              (wz pv) (wz cap) x20 (wz (cap - ao)) (wz rcv) x23 (wz n) (wz flv) (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz rcv) x11 x12 x13 x14 x15 x16 x17
                              (wz pv) (wz cap) x20 (wz FLA) x22 x23 (wz n) (wz flv) (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_RET_INF) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX PV0 PVH P8 SEPS SEPSH SEPSHS RCR AOR CAPR NR FLVR FLAR HBR AIR MI S160 S232 S504 C8 C32
      SH8 SH32 RPV RSH K.
    unfold AU20_RET_INF, AU20_RET_N1, AU20_FMT_push in *. ctx20b CTX.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rng14_20 pv 8 ltac:(lia) ltac:(lia)) as G8.
    pose proof (shr3_rng14_20 pv 32 ltac:(lia) ltac:(lia)) as G32.
    (* mv s6,a0 ; ld a0,232(s1) ; bnez s5 (taken: the table address is nonzero, UBSan) *)
    zstep. zstep. zstep. brF_t B0. try clear B0.
    sh1 SH32.
    (* ld a1,160(s1) ; lb shadow(s+32) ; lbu a4,504(s1) ; beqz *)
    zstep. zstep. zstep. zstep. brF_t0 G1.
    sh1 SH8.
    (* ld a1,168(s1) ; lb shadow(s+8) ; lw a1,0(a0) (avail_out) ; beqz *)
    zstep. zstep. zstep. zstep. brF_t0 G2.
    (* add a2,a4,-64 ; lwu a7,8(s2) ; subw a0,s3,a1 ; sll a0,a0,32 ; srl s5,a0,32 *)
    zstep. zstep. zstep. zstep. zstep.
    rewrite ?(zx32_small20 ai) by lia.
    rewrite ?(produced20 cap ao) by lia.
    rewrite ?(swrap32_id (cap - ao)) by lia. rewrite ?(Z.mod_small (cap - ao) 18446744073709551616) by lia.
    (* auipc a0 ; add a1,a0,fmt ; mv a0,s10 ; mv a3,s9 ; mv a4,s8 ; mv a5,s3 ; mv a6,s6 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(u8_unsigned20 hb) by lia. try replace (hb + -64) with (hb - 64) by lia.
    first [ eapply K | au20_probe 28 ].
  Qed.

  (** [au20_xc] +0x1868 (back from keep): the four cursors cleared, each behind its shadow check (next_in, avail_in,
      next_out, avail_out := 0) ; s5 := slot 368 ; rc status := (rc >= 2 unsigned) ; j +0x2eb8: s6 := op (slot 360) ;
      j +0x35e4 (         's staged text, completed by           with the continuation K) *)
  Lemma au20_xc : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pv rcv v368 op : Z)
      (w0 w8 w24 w32 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x23 x24 x27 x28 x29 x30 x31 : word),
    au20_ctx2 RNG SP SCO DO -> 0 < pv -> pv + 112 <= 2^47 -> pv mod 8 = 0 ->
    (pv + 112 <= SP \/ SP + 512 <= pv) ->
    (Z.shiftr pv 3 + SHB + 14 <= pv \/ pv + 112 <= Z.shiftr pv 3 + SHB) ->
    (Z.shiftr pv 3 + SHB + 14 <= SP \/ SP + 512 <= Z.shiftr pv 3 + SHB) ->
    -2^31 <= rcv < 2^31 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 136) [C8 (wz (Z.shiftr pv 3 + SHB)); C8 (wz (pv + 24))] ->
    rw_cells psegs m (SP + 160) [C8 (wz (Z.shiftr (pv + 32) 3 + SHB)); C8 (wz (Z.shiftr (pv + 8) 3 + SHB))] ->
    rw_cells psegs m (SP + 232) [C8 (wz (pv + 32))] ->
    rw_cells psegs m (SP + 360) [C8 (wz op); C8 (wz v368)] ->
    rw_cells psegs m pv [C8 w0; C4 w8] -> rw_cells psegs m (pv + 24) [C8 w24; C4 w32] ->
    u8ro psegs m (Z.shiftr pv 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (pv + 8) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (pv + 24) 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0] ->
    LibA.ExecF.rng RNG pv 40 -> LibA.ExecF.rng RNG (Z.shiftr pv 3 + SHB) 14 ->
    (forall m', munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' pv [C8 (wz 0); C4 (wz 0)] -> rw_cells psegs m' (pv + 24) [C8 (wz 0); C4 (wz 0)] ->
       forall (y10 y11 y12 : word),
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) y10 y11 y12 x13 x14 x15 x16 x17
                                 (wz pv) x19 (wz (if ((rcv =? 0) || (rcv =? 1))%bool then 0 else 1)) (wz v368) (wz op)
                                 x23 x24 (wz (pv + 8)) (wz vA) x27 x28 x29 x30 x31)
                            F (wz AU20_TAIL) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 (wz (Z.shiftr (pv + 24) 3 + SHB)) x21 (wz rcv) x23 x24 (wz (pv + 8)) (wz vA)
                              x27 x28 x29 x30 x31)
                         F (wz AU20_RET_KP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX PV0 PVH P8 SEPS SEPSH SEPSHS RCR MI S136 S160 S232 S360 C0 C24 SH0 SH8 SH24 SH32 RPV RSH K.
    unfold AU20_RET_KP, AU20_TAIL in *. ctx20b CTX.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rng14_20 pv 8 ltac:(lia) ltac:(lia)) as G8.
    pose proof (shr3_rng14_20 pv 24 ltac:(lia) ltac:(lia)) as G24.
    pose proof (shr3_rng14_20 pv 32 ltac:(lia) ltac:(lia)) as G32.
    pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    sh1 SH0.
    (* ld a0,136(s1) ; lbu shadow(s) ; beqz ; sd zero,0(s2) *)
    zstep. zstep. zstep. brF_t0 G0. try clear SH0. zstep.
    sh1 SH8.
    (* ld a0,168(s1) ; lb shadow(s+8) ; ld s5,368(s1) ; ld a0,232(s1) ; beqz ; sw zero,0(s9) *)
    zstep. zstep. zstep. zstep. zstep. brF_t0 G1. try clear SH8. zstep.
    sh1 SH24.
    (* lbu shadow(s+24) (s4) ; beqz ; ld a1,144(s1) ; sd zero,0(a1) *)
    zstep. zstep. brF_t0 G2. try clear SH24. zstep. zstep.
    sh1 SH32.
    (* ld a1,160(s1) ; lb shadow(s+32) ; beqz ; sw zero,0(a0) *)
    zstep. zstep. zstep. brF_t0 G3. try clear SH32. zstep.
    (* sltiu a0,s6,2 ; xor s4,a0,1 ; j +0x2eb8 ; ld s6,360(s1) ; j +0x35e4 *)
    zstep. zstep. zstep. zstep. zstep.
    rewrite ?(rcstat20 rcv) by lia.
    first [ eapply K; eassumption | au20_probe 29 ].
  Qed.

  (** [au20_h1] +0x16d8, a gz header present (hdr = *(slot 336) <> NULL): s8 := 1 ; s9 := slot 152 ; hdr's 8-alignment
      (UBSan) ; done, text, time, xflags, os, extra_len, hcrc behind their shadow checks ; sp -= 16, the two stack words
      (extra_len, hcrc) ; note(V, "  %s done=%d text=%d time=%lu xf=%d os=%d xlen=..", "hdr", done, text, time, xflags, os
      | extra_len, hcrc) *)
  Lemma au20_h1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (HB hd p8 dn tx tm xf os el hc : Z)
      (ws0 ws8 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au20_ctx2 RNG SP SCO DO -> 0 < hd -> hd + 80 <= 2^47 -> hd mod 8 = 0 ->
    0 <= HB -> HB + 48 <= 2^64 -> LibA.ExecF.rng RNG HB 48 -> 16 <= SP -> LibA.ExecF.rng RNG (SP - 16) 16 ->
    -2^31 <= dn < 2^31 -> -2^31 <= tx < 2^31 -> 0 <= tm < 2^64 -> -2^31 <= xf < 2^31 -> -2^31 <= os < 2^31 ->
    -2^31 <= el < 2^31 -> -2^31 <= hc < 2^31 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 336) [C8 (wz HB)] -> rw_cells psegs m HB [C8 (wz hd)] -> rw_cells psegs m (SP + 152) [C8 (wz p8)] ->
    rw_cells psegs m (SP + 392) [C8 (wz SHB)] -> rw_cells psegs m (SP - 16) [C8 ws0; C8 ws8] ->
    rw_cells psegs m hd [C4 (wz tx)] -> rw_cells psegs m (hd + 8) [C8 (wz tm)] -> rw_cells psegs m (hd + 16) [C4 (wz xf); C4 (wz os)] ->
    rw_cells psegs m (hd + 32) [C4 (wz el)] -> rw_cells psegs m (hd + 68) [C4 (wz hc); C4 (wz dn)] ->
    u8ro psegs m (Z.shiftr hd 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (hd + 8) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (hd + 16) 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (hd + 20) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (hd + 32) 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (hd + 68) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (hd + 72) 3 + SHB) [Z_to_bv 8 0] ->
    LibA.ExecF.rng RNG hd 80 -> LibA.ExecF.rng RNG (Z.shiftr hd 3 + SHB) 14 ->
    (forall m', munch [(SP - 16, SP)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SP - 16) [C8 (wz el); C8 (wz hc)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU20_RET_HN) (wz (SP - 16)) x3 x4 (wz el) (wz SHB) x7 x8 (wz SP) (wz vA)
                                 (wz AddrAU.d___str__115) (wz AddrAU.d___str__64) (wz dn) (wz tx) (wz tm) (wz xf) (wz os)
                                 x18 x19 x20 x21 x22 x23 (wz 1) (wz p8) (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_note) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_RET_NM) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX HD0 HDH HD8 HB0 HBB RHB SP16 RST DNR TXR TMR XFR OSR ELR HCR MI S336 SHD S152 S392 SST
      H0 H8 H16 H32 H68 SH0 SH8 SH16 SH20 SH32 SH68 SH72 RHD RHS K.
    unfold AU20_RET_NM, AU20_RET_HN in *. ctx20b CTX.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA hd ltac:(lia)) as Q0.
    pose proof (shr3_rng14_20 hd 8 ltac:(lia) ltac:(lia)) as G8. pose proof (shr3_rng14_20 hd 16 ltac:(lia) ltac:(lia)) as G16.
    pose proof (shr3_rng14_20 hd 20 ltac:(lia) ltac:(lia)) as G20. pose proof (shr3_rng14_20 hd 32 ltac:(lia) ltac:(lia)) as G32.
    pose proof (shr3_rng14_20 hd 68 ltac:(lia) ltac:(lia)) as G68. pose proof (shr3_rng14_20 hd 72 ltac:(lia) ltac:(lia)) as G72.
    pose proof (munch_refl [(SP - 16, SP)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld a0,336(s1) ; ld a0,0(a0) ; li s8,1 ; ld s9,152(s1) ; beqz a0 (not taken) *)
    zstep. zstep. zstep. zstep. zstep. brF_f B0. try clear B0.
    (* and a2,a0,7 ; beqz a2 (taken: 8-aligned) *)
    zstep. rewrite ?(land7_mod8A hd) by lia. zstep. brF_t0 G9.
    sh1 SH72.
    (* add a1,a0,72 ; srl a3,a1,3 ; ld t1,392(s1) ; add a3,a3,t1 ; lb shadow(hdr+72) ; beqz *)
    zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 GA.
    sh1 SH0.
    (* srl a1,a0,3 ; add a1,a1,t1 ; lb shadow(hdr) ; lw a3,72(a0) (done) ; beqz *)
    zstep. zstep. zstep. zstep. zstep. brF_t0 GB.
    sh1 SH8.
    (* add a1,a0,8 ; srl a2,a1,3 ; add a2,a2,t1 ; lbu shadow(hdr+8) ; beqz *)
    zstep. zstep. zstep. zstep. zstep. brF_t0 GC.
    sh1 SH16.
    (* add a1,a0,16 ; srl a2,a1,3 ; add a2,a2,t1 ; lb shadow(hdr+16) ; lw a4,0(a0) (text) ; ld a5,8(a0) (time) ; beqz *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 GD.
    sh1 SH20.
    (* add a1,a0,20 ; srl ; add ; lb shadow(hdr+20) ; lw a6,16(a0) (xflags) ; beqz *)
    zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 GE.
    sh1 SH32.
    (* add a1,a0,32 ; srl ; add ; lb shadow(hdr+32) ; lw a7,20(a0) (os) ; beqz *)
    zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 GF.
    sh1 SH68.
    (* add a0,a0,68 ; srl a2,a0,3 ; add a2,a2,t1 ; lb shadow(hdr+68) ; lw t0,0(a1) (extra_len) ; beqz *)
    zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 GG.
    (* lw a0,0(a0) (hcrc) ; add sp,sp,-16 ; auipc a1 ; auipc a2 ; add a1 ; add a2 ; sd t0,0(sp) ; sd a0,8(sp) ; mv a0,s10 ;
       jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(sx32_small el) in * by lia. rewrite ?(sx32_small hc) in * by lia.
    (* add sp,sp,-16 left sp = SP + -16; the two stack words' cell is stated at SP - 16 *)
    try replace (SP + -16) with (SP - 16) by lia.
    zstep. zstep. zstep. zstep.
    rewrite ?(sx32_small dn) in * by lia. rewrite ?(sx32_small tx) in * by lia. rewrite ?(sx32_small xf) in * by lia.
    rewrite ?(sx32_small os) in * by lia.
    first [ eapply K; eassumption | au20_probe 30 ].
  Qed.
End Seg.
