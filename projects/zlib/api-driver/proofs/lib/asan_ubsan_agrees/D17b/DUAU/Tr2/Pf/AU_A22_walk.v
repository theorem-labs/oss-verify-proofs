(*                      (row AU_A22,              ; api r2         , ASAN+UBSAN pin                     , lps         ): THE MACHINE
   SEGMENTS OF ARM 22 (OP_INF_SYNC) of the r2 ASan+UBSan target_run (dsl_step inlined), in the FOOTPRINT form (evtF over RNG), the
   form ArmStmtA         's arm_stmtA (implMDA RNG) needs (                    evtF for every AU arm walk; no evt -> evtF lift
   exists: LibA/ExecF.v has only evtF_evt). Symbol plus offset only. WALK FIRST (   ): no contract, no callee statement here.
   Supersedes my evt-form AU_A22_walk.v (attic). Form:          's D17b/DUA/Tr2/Pf/A_A16_walk.v (DUA.Sp.FpKitA LAST, one rng fact
   per access); shadow reads as          's D17b/DUAU/Tr2/Sites/dsl_u8_specA_r2_proof.v (ShadowA.shz0 + Ltac shz_rd,     copy).
   AU register roles (ArmStmtA.arm_regsA;                    item 9): sp = s1 = S1 (the slot base), s10 = V, s6 = op k at entry,
   s4 = the rc for the accounting tail. r2 AU listing (          dis/target_run_au.dis):
     au22A_s0  target_run+0x1fc4  a0 = V ; a1 = NULL ; jal want_inf                                         (ra + 0x1fd0)
     au22A_s1  target_run+0x1fd0  s4 = 2 ; s = NULL -> + 0x35f0 ; s2 = s ; a1 = [[S1 + 440] + 1192] = sc_in ; NULL -> + 0x35f0 ;
                                  [S1 + 360] = s6 (the op) ; stage_bytes(V, sc_in, 8192, 2)                  (ra + 0x2004)
     au22A_s2a target_run+0x2004  UBSan: s & 7 = 0 (else the trap + 0x3df4) ; s4 = n ; s6 = shadow_of s (slot S1 + 392 = SHB) ;
                                  ASan: shadow(s) = 0 (else the report + 0x3e90) ; a0 = sc_in again ; s3 = s + 8 ; s8 = s3 >> 3
     au22A_s2b target_run+0x203c  next_in = sc_in ; s8 = shadow_of (s + 8) ; ASan: shadow(s + 8) = 0 (else + 0x37d4) ;
                                  avail_in = n ; jal inflateSync                                            (ra + 0x205c)
   (the rest, + 0x205c .. + 0x20e4 and the tail + 0x35f0, follow.) *)
(*                      ED.2 (successor of           on row AU_A22,               owner2;               ): SUPERSEDES ed.1
   f6913a49. Two changes: (1) au22A_s2b / au22A_s5 take [strm_clr22 pv] (pv + 24 <= SHB \/ HIGHMEM_LO <= pv) in place of
   ed.1's HIGHMEM_LO <= pv, which a LowMem heap stream does not meet (ABase.ablk / AI_block's ablock_range allow both
   ranges); shz0_strm22 follows (one more argument, 0 <= pv). (2) the three pieces with a store (au22A_s1: the op word at
   S1 + 360; au22A_s2b / au22A_s5: the stream's next_in / avail_in) take [mem_inv psegs m] and hand [mem_inv psegs m'] to
   their continuation (as          's AU_A20_walk1 au20_w): the top needs it for A_hnslotA.minvo_hnA / A_ipushLA.cur_closeA.
   (3) the stream stores' window is [(pv, pv + 12)] (next_in, 8 bytes, and avail_in, 4: exactly the stores, inside
   LibRepA.cur_ivlA) in place of ed.1's [(pv, pv + 16)], in au22A_s2b, au22A_s5 and shz0_strm22: cur_closeA's frame
   premise keeps every byte outside cur_ivlA, and [pv + 12, pv + 16) is outside it. Every other sentence is ed.1's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.   (* shz0_munch: shadow facts across client writes, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint walk kit (re-exports LibA/StepF) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(**      11-15       Both DUA/A_u16.v:39-50 zeros_nth, Ltac shz_rd (as copied in D17b/DUAU/Tr2/Sites/dsl_u8_specA_r2_proof.v l.29-38) *)
Lemma zeros_nth22 : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.
Ltac shz_rd22 H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nth22 n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

(**      11-15 D17b/DUA/Sp/ASegKitA l.65 snez_int_nzA (as restated in D17b/DUA/Tr2/Pf/A_A16_walk.v l.53) *)
Lemma snez_int_nz22 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.b2z (0 <? r mod 18446744073709551616) = 1.
Proof.
  intros r Hr NZ. change 18446744073709551616 with (2 ^ 64).
  assert (POS : 0 < r mod 2 ^ 64).
  { destruct (Z.lt_ge_cases r 0).
    - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
    - rewrite Z.mod_small by lia. lia. }
  rewrite (proj2 (Z.ltb_lt 0 _) POS). reflexivity.
Qed.

(**      11-15 Both DUA/Sp/A_flag.v sxb_small (as copied in D17b/DUAU/Tr2/Sites/dsl_u8_specA_r2_proof.v l.58): lb of a shadow
    byte k (0 <= k < 128) leaves k *)
Lemma sxb_small22 : forall k, 0 <= k < 128 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sxb (Z_to_bv 8 k) = Z_to_bv 64 k.
Proof.
  intros k Hk. unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_wrap. change (bv_modulus 8) with 256. rewrite Z.mod_small by lia.
  apply bv_swrap_small. change (bv_half_modulus 8) with 128. lia.
Qed.

(** a shadow address of an 8-aligned base plus a literal multiple of 8 *)
Ltac shofs22 := unfold shadow_of; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.

(**           ED.2 (      ): the stream's place. A heap block lies in LowMem or in HighMem (AsanW/ABase.ablk, AI_block's
    ablock_range: AIMG_HI <= A /\ A + n <= KLS, or HIGHMEM_LO <= A), so ed.1's premise HIGHMEM_LO <= pv is not met by every
    heap stream. KLS < SHB, so a LowMem stream ends below the shadow band [SHB, HIGHMEM_LO): the premise is now
    [pv + 24 <= SHB \/ HIGHMEM_LO <= pv] (only names the walk already imports), and the client range [pv, pv + 12) misses the
    shadow band either way (A_u32.shz0_munch's band premise). ed.1's shadow_below22 (HighMem only) is gone: no piece used it
    but through a pose proof. *)
Definition strm_clr22 (pv : Z) : Prop := pv + 24 <= SHB \/ HIGHMEM_LO <= pv.

(** shz0 of [pv, pv + 24) across a write inside the client range [pv, pv + 12), next_in and avail_in (A_u32.shz0_munch's band
    premise) *)
Lemma shz0_strm22 : forall m m' pv, strm_clr22 pv -> pv + 24 <= 2 ^ 47 -> 0 <= pv ->
  shz0 psegs m pv 24 -> munch [(pv, pv + 12)] m m' -> shz0 psegs m' pv 24.
Proof.
  intros m m' pv HM PH P0 SZ MU.
  eapply A_u32.shz0_munch; [lia| lia| lia| | exact SZ| exact MU].
  intros x Hx. cbn [outside]. unfold strm_clr22, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia.
Qed.

Definition AU22_ENTRY : Z := (addr! (AddrAU.f_target_run + 0x1fc4)).       (** = ArmStmtA.A_ARM_ENTRY 22 *)
Definition AU22_RET_NOTE : Z := (addr! (AddrAU.f_target_run + 0x20a8)).    (** ra of the jal dsl_note *)
Definition AU22_RET_NM : Z := (addr! (AddrAU.f_target_run + 0x20b4)).      (** ra of the jal note_msg *)
Definition AU22_FMT : Z := AddrAU.d___str__66.                            (** dsl_note's format (auipc + 0x2090, addi -716) *)
Definition AU22_RET_WI : Z := (addr! (AddrAU.f_target_run + 0x1fd0)).      (** ra of the jal want_inf *)
Definition AU22_RET_STAGE : Z := (addr! (AddrAU.f_target_run + 0x2004)).   (** ra of the jal stage_bytes *)
Definition AU22_SH2 : Z := (addr! (AddrAU.f_target_run + 0x203c)).         (** the second half of the stream set-up *)
Definition AU22_RET_SYNC : Z := (addr! (AddrAU.f_target_run + 0x205c)).    (** ra of the jal inflateSync *)
Definition AU22_ACCT : Z := (addr! (AddrAU.f_target_run + 0x35f0)).        (** the shared accounting tail *)

Section Seg22.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* the slot base (sp = s1 = S1) and V (s10) *)

  (** [au22A_s0]: + 0x1fc4: a0 = V ; a1 = NULL ; jal want_inf *)
  Lemma au22A_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz AU22_RET_WI) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 0) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_want_inf) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU22_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU22_ENTRY, AU22_RET_WI in *.
    (* mv a0,s10 ; li a1,0 ; jal want_inf *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [au22A_s1]: + 0x1fd0, back from want_inf (a0 = s): s4 = 2 ; the two NULL tests (s, sc_in) ; the op spilled to slot
      S1 + 360 ; stage_bytes(V, sc_in, 8192, K_ZBUF) *)
  Lemma au22A_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv B scin : Z) (w360 : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 536 <= 2^47 -> 0 <= B -> B + 1200 <= 2^64 -> 0 <= pv < 2^64 -> 0 <= scin < 2^64 ->
    rw_cells psegs m (S1 + 440) [C8 (wz B)] -> rw_cells psegs m (B + 1192) [C8 (wz scin)] ->
    rw_cells psegs m (S1 + 360) [C8 w360] ->
    rng RNG (S1 + 360) 8 -> rng RNG (S1 + 440) 8 -> rng RNG (B + 1192) 8 -> mem_inv psegs m ->
    (* s = NULL: the accounting tail with rc 2 *)
    (pv = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 (wz 2) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AU22_ACCT) fc None m (seg_rom psegs))) ->
    (* sc_in = NULL: the accounting tail with rc 2 *)
    (pv <> 0 -> scin = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz B) (wz scin) x12 x13 x14 x15 x16 x17
                                 (wz pv) x19 (wz 2) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AU22_ACCT) fc None m (seg_rom psegs))) ->
    (* both live: the op word in slot S1 + 360, then stage_bytes's entry *)
    (pv <> 0 -> scin <> 0 -> forall (m' : mem),
       rw_cells psegs m' (S1 + 360) [C8 x22] -> munch [(S1 + 360, S1 + 368)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evtF psegs RNG Q (MS (mkR (wz AU22_RET_STAGE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz scin)
                                 (wz 8192) (wz 2) x14 x15 x16 x17 (wz pv) x19 (wz 2) x21 x22 x23 x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_stage_bytes) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz AU22_RET_WI)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H B0 BB PVR SCR SB SC SW R360 R440 RB MI KS0 KS1 KC.
    unfold AU22_RET_WI, AU22_RET_STAGE, AU22_ACCT in *.
    rewrite (ret_pc_even (addr! (AddrAU.f_target_run + 0x1fd0))) by (cbn; lia).
    pose proof (munch_refl [(S1 + 360, S1 + 368)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* li s4,2 ; bnez a0 *)
    zstep. zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_f B0'. try clear B0'. (* j +0x35f0 *) zstep. exact (KS0 eq_refl).
    - brF_t B0'. try clear B0'.
      (* mv s2,a0 ; ld a0,440(s1) ; ld a1,1192(a0) ; bnez a1 *)
      zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec scin 0) as [DZ|DNZ].
      + subst scin. brF_f B1. try clear B1. (* j +0x35f0 *) zstep. exact (KS1 PNZ eq_refl).
      + brF_t B1. try clear B1.
        (* sd s6,360(s1) ; lui a2,0x2 ; li a3,2 ; mv a0,s10 ; jal stage_bytes *)
        zstep. zstep. zstep. zstep. zstep.
        eapply (KC PNZ DNZ); [assumption| exact MU| exact WM| assumption].
  Qed.

  (** [au22A_s2a]: + 0x2004, back from stage_bytes (a0 = n): the UBSan alignment check of s ; s4 = n ; s6 = shadow_of s ;
      the ASan check of s's granule ; a0 = sc_in again ; s3 = s + 8 ; s8 = s3 >> 3 *)
  Lemma au22A_s2a : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv B scin n : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 536 <= 2^47 -> 0 <= B -> B + 1200 <= 2^64 -> 0 < pv -> pv + 24 <= 2^47 -> pv mod 8 = 0 ->
    0 <= scin < 2^64 -> 0 <= n < 2^64 ->
    rw_cells psegs m (S1 + 392) [C8 (wz SHB)] -> rw_cells psegs m (S1 + 440) [C8 (wz B)] -> rw_cells psegs m (B + 1192) [C8 (wz scin)] ->
    shz0 psegs m pv 24 ->
    rng RNG (S1 + 392) 8 -> rng RNG (S1 + 440) 8 -> rng RNG (B + 1192) 8 -> rng RNG (shadow_of pv) 3 ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz scin) (wz SHB) x12 x13 x14 x15 x16 x17
                              (wz pv) (wz (pv + 8)) (wz n) x21 (wz (shadow_of pv)) x23 (wz (Z.shiftr (pv + 8) 3)) x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (wz AU22_SH2) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz n) x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz AU22_RET_STAGE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H B0 BB P0 PH P8 SCR NR CSH SB SC SZ RSH R440 RB RZ K.
    unfold AU22_RET_STAGE, AU22_SH2 in *.
    rewrite (ret_pc_even (addr! (AddrAU.f_target_run + 0x2004))) by (cbn; lia).
    assert (N3 : nshz pv 24 = 3%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    unfold shz0 in SZ. rewrite N3 in SZ.
    (* andi a1,s2,7 ; beqz a1 (UBSan: aligned, taken) *)
    zstep. zstep. rewrite (land7_mod8 pv) by lia. brF_t B0'. try clear B0'.
    (* mv s4,a0 ; srli s6,s2,3 ; ld a1,392(s1) ; add s6,s6,a1 ; lbu a0,0(s6) ; beqz a0 (ASan: shadow 0, taken) *)
    zstep. zstep. zstep. zstep.
    replace (Z.shiftr pv 3 + SHB) with (shadow_of pv + 0) by (unfold shadow_of; lia).
    shz_rd22 SZ 0. zstep. zstep. brF_t B1. try clear B1.
    (* ld a0,440(s1) ; ld a0,1192(a0) ; addi s3,s2,8 ; srli s8,s3,3 *)
    zstep. zstep. zstep. zstep.
    exact K.
  Qed.

  (** [au22A_s2b]: + 0x203c: next_in = sc_in ; s8 = shadow_of (s + 8) ; the ASan check of the granule s + 8 ; avail_in = n ;
      inflateSync(s) *)
  Lemma au22A_s2b : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv scin n : Z) (ni : word) (ai : word)
      (y1 x3 x4 x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x21 x23 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 536 <= 2^47 -> 0 < pv -> pv + 24 <= 2^47 -> pv mod 8 = 0 -> 0 <= scin < 2^64 -> 0 <= n < 2^64 ->
    strm_clr22 pv ->
    rw_cells psegs m pv [C8 ni] -> rw_cells psegs m (pv + 8) [C4 ai] -> shz0 psegs m pv 24 ->
    rng RNG pv 16 -> rng RNG (shadow_of pv) 3 -> mem_inv psegs m ->
    (forall (m' : mem),
       rw_cells psegs m' pv [C8 (wz scin)] -> rw_cells psegs m' (pv + 8) [C4 (wz n)] -> shz0 psegs m' pv 24 ->
       munch [(pv, pv + 12)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evtF psegs RNG Q (MS (mkR (wz AU22_RET_SYNC) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) (wz SHB) x12 x13 x14 x15 x16 x17
                                 (wz pv) (wz (pv + 8)) (wz n) x21 (wz (shadow_of pv)) x23 (wz (shadow_of (pv + 8))) x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_inflateSync) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz scin) (wz SHB) x12 x13 x14 x15 x16 x17
                              (wz pv) (wz (pv + 8)) (wz n) x21 (wz (shadow_of pv)) x23 (wz (Z.shiftr (pv + 8) 3)) x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (wz AU22_SH2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H P0 PH P8 SCR NR HM CNI CAI SZ RP RZ MI K.
    unfold AU22_SH2, AU22_RET_SYNC in *.
    pose proof (munch_refl [(pv, pv + 12)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof SZ as SZ0. assert (P0' : 0 <= pv) by lia.
    assert (N3 : nshz pv 24 = 3%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    unfold shz0 in SZ. rewrite N3 in SZ.
    (* sd a0,0(s2) ; add s8,s8,a1 ; lb a0,0(s8) ; beqz a0 (ASan: shadow 0, taken). The store's chunk transport drops the u8ro
       shadow cells; they come back at the new memory from the shz0 fact through the store's munch *)
    clear SZ. zstep.
    match goal with MUc : munch [(pv, pv + 12)] m ?mm |- _ => pose proof (shz0_strm22 m mm pv HM PH P0' SZ0 MUc) as SZ1 end.
    unfold shz0 in SZ1. rewrite N3 in SZ1.
    zstep.
    replace (Z.shiftr (pv + 8) 3 + SHB) with (shadow_of pv + 1) by shofs22.
    shz_rd22 SZ1 1. zstep. rewrite (sxb_small22 0) by lia. zstep. brF_t B1. try clear B1. clear SZ1.
    (* sw s4,8(s2) ; mv a0,s2 ; jal inflateSync *)
    zstep. zstep. zstep.
    replace (shadow_of pv + 1) with (shadow_of (pv + 8)) by shofs22.
    match goal with MUc : munch [(pv, pv + 12)] m ?mm |- _ =>
      pose proof (shz0_strm22 m mm pv HM PH P0' SZ0 MUc) as SZ' end.
    eapply K; try eassumption.
  Qed.

  (** [au22A_s3]: + 0x205c, back from inflateSync (a0 = rc): the ASan re-check of s + 8 ; s5 = rc ; the ASan check of s + 16 ;
      a5 = total_in ; a4 = avail_in ; dsl_note(V, fmt, n, rc, avail_in, total_in) *)
  Lemma au22A_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv n : Z) (rcw tiw aiw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x21 x23 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 536 <= 2^47 -> 0 < pv -> pv + 24 <= 2^47 -> pv mod 8 = 0 -> 0 <= n < 2^64 ->
    rw_cells psegs m (S1 + 392) [C8 (wz SHB)] -> rw_cells psegs m (pv + 16) [C8 tiw] -> rw_cells psegs m (pv + 8) [C4 aiw] ->
    shz0 psegs m pv 24 ->
    rng RNG (S1 + 392) 8 -> rng RNG pv 24 -> rng RNG (shadow_of pv) 3 ->
    evtF psegs RNG Q (MS (mkR (wz AU22_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz AU22_FMT) (wz n) rcw
                              (zx32 aiw) tiw x16 x17 (wz pv) (wz (pv + 8)) (wz n) rcw (wz (shadow_of pv)) x23 (wz (shadow_of (pv + 8)))
                              x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              (wz pv) (wz (pv + 8)) (wz n) x21 (wz (shadow_of pv)) x23 (wz (shadow_of (pv + 8))) x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (ret_pc (wz AU22_RET_SYNC)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H P0 PH P8 NR CSH CTI CAI SZ RSH RP RZ K.
    unfold AU22_RET_SYNC, AU22_RET_NOTE, AU22_FMT in *.
    rewrite (ret_pc_even (addr! (AddrAU.f_target_run + 0x205c))) by (cbn; lia).
    assert (N3 : nshz pv 24 = 3%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    unfold shz0 in SZ. rewrite N3 in SZ.
    assert (E1 : shadow_of (pv + 8) = shadow_of pv + 1) by shofs22.
    rewrite E1 in K |- *.
    (* lb a1,0(s8) ; mv s5,a0 ; beqz a1 (ASan: shadow(s + 8) = 0, taken) *)
    shz_rd22 SZ 1. zstep. rewrite (sxb_small22 0) by lia. zstep. zstep. brF_t B1. try clear B1.
    (* addi a0,s2,16 ; srli a1,a0,3 ; ld a2,392(s1) ; add a1,a1,a2 ; lbu a1,0(a1) ; beqz a1 (ASan: shadow(s + 16) = 0, taken) *)
    zstep. zstep. zstep. zstep.
    replace (Z.shiftr (pv + 16) 3 + SHB) with (shadow_of pv + 2) by shofs22.
    shz_rd22 SZ 2. zstep. zstep. brF_t B2. try clear B2.
    (* ld a5,16(s2) ; lwu a4,0(s3) ; auipc a0 ; addi a1,a0,-716 ; mv a0,s10 ; mv a2,s4 ; mv a3,s5 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

  (** [au22A_s4]: + 0x20a8, back from the note: note_msg(V, s) *)
  Lemma au22A_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz AU22_RET_NM) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz pv) x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_note_msg) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz AU22_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU22_RET_NOTE, AU22_RET_NM in *.
    rewrite (ret_pc_even (addr! (AddrAU.f_target_run + 0x20a8))) by (cbn; lia).
    (* mv a0,s10 ; mv a1,s2 ; jal note_msg *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [au22A_s5]: + 0x20b4, back from note_msg: the ASan re-check of s ; next_in = NULL ; the ASan re-check of s + 8 ;
      s6 = the op (slot S1 + 360) ; avail_in = 0 ; s4 = (rc != 0) ; s5 = slot S1 + 368 ; s8 = 1 ; j the tail + 0x35f0 *)
  Lemma au22A_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv r : Z) (ni ai opw w368 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x23 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> 0 <= S1 -> S1 + 536 <= 2^47 -> 0 < pv -> pv + 24 <= 2^47 -> pv mod 8 = 0 -> strm_clr22 pv ->
    (pv + 16 <= S1 \/ S1 + 536 <= pv) ->   (* the stream (a heap block) apart from the slot area *)
    rw_cells psegs m pv [C8 ni] -> rw_cells psegs m (pv + 8) [C4 ai] -> shz0 psegs m pv 24 ->
    rw_cells psegs m (S1 + 360) [C8 opw] -> rw_cells psegs m (S1 + 368) [C8 w368] ->
    rng RNG pv 16 -> rng RNG (shadow_of pv) 3 -> rng RNG (S1 + 360) 16 -> mem_inv psegs m ->
    (forall (m' : mem) (z10 : word),
       rw_cells psegs m' pv [C8 (wz 0)] -> rw_cells psegs m' (pv + 8) [C4 (wz 0)] -> munch [(pv, pv + 12)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) z10 x11 x12 x13 x14 x15 x16 x17
                                 (wz pv) (wz (pv + 8)) (wz (if r =? 0 then 0 else 1)) w368 opw x23 (wz 1) x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz AU22_ACCT) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) (wz (pv + 8)) x20 (wz r) (wz (shadow_of pv)) x23 (wz (shadow_of (pv + 8))) x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (ret_pc (wz AU22_RET_NM)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR S0 S1H P0 PH P8 HM PSD CNI CAI SZ C360 C368 RP RZ R360 MI K.
    unfold AU22_RET_NM, AU22_ACCT in *.
    rewrite (ret_pc_even (addr! (AddrAU.f_target_run + 0x20b4))) by (cbn; lia).
    pose proof (munch_refl [(pv, pv + 12)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (P0' : 0 <= pv) by lia. pose proof SZ as SZ0.
    assert (N3 : nshz pv 24 = 3%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    unfold shz0 in SZ. rewrite N3 in SZ.
    assert (E1 : shadow_of (pv + 8) = shadow_of pv + 1) by shofs22.
    rewrite E1.
    (* lbu a0,0(s6) ; beqz a0 (ASan: shadow(s) = 0, taken) *)
    replace (shadow_of pv) with (shadow_of pv + 0) by lia.
    shz_rd22 SZ 0. zstep. zstep. brF_t B0'. try clear B0'.
    replace (shadow_of pv + 0) with (shadow_of pv) by lia.
    (* sd zero,0(s2) ; lb a0,0(s8) ; ld s6,360(s1) ; beqz a0 (ASan: shadow(s + 8) = 0, taken); the shadow cells back at the new
       memory from the shz0 fact through the store's munch (as au22A_s2b) *)
    clear SZ. zstep.
    match goal with MUc : munch [(pv, pv + 12)] m ?mm |- _ => pose proof (shz0_strm22 m mm pv HM PH P0' SZ0 MUc) as SZ1 end.
    unfold shz0 in SZ1. rewrite N3 in SZ1.
    shz_rd22 SZ1 1. zstep. rewrite (sxb_small22 0) by lia. zstep. zstep. brF_t B1. try clear B1. clear SZ1.
    (* sw zero,0(s3) ; snez s4,s5 ; ld s5,368(s1) ; li s8,1 ; j + 0x35f0 *)
    zstep. zstep.
    destruct (Z.eq_dec r 0) as [R0|R1].
    - subst r. cbn [Z.eqb] in K. zstep. zstep. zstep. eapply K; eassumption.
    - rewrite (snez_int_nz22 r) by lia. rewrite (proj2 (Z.eqb_neq r 0) R1) in K.
      zstep. zstep. zstep. eapply K; eassumption.
  Qed.
End Seg22.
