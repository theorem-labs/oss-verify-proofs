(*                          (row AU_V5_SUB5,                  ; api r2          ASAN+UBSAN, pin                     , lps
           ): the machine walks of the VM frame's CHECK arm sub 6 (expect obj) on the r2 ASan+UBSan pin, target_run+0x250c
   (AVStmts.A_V_OBJ), footprint form (LibA/ExecF.evtF over DAUImg.psegs, DUA/Sp/FpKitA LAST), symbol + offset only.
   The AU code (                               over             dis/target_run.rel.dis, 157 instructions) has the UBSan
   arm's shape (out-of-line dsl_u8 x2 / dsl_u32 x3, h' stored back to S.h) plus the sanitizers: the shadow checks of h[slot]
   (lb, its partial-granule path + 0x39e4), of h[slot].p / .n (lbu, __asan_report_load8 at + 0x3eb4 / + 0x3ebc), the UBSan
   traps (+ 0x3df4: pointer overflow of &h[slot], null &h[slot]), each shown NOT taken.
   Register files: AU_S06_VOP_wH.aur (= ASpInv.lregsA, frame values as Z) where s5 = F + 160; [aurx] (below) with s5 free,
   for the stretch where s5 holds kind (+ 0x27b0 .. the reload ld s5,368(s1) at + 0x3670 / + 0x3780).
   Strings by value (AddrAU, f_target_run = the AU pin's): short d___str__21, range __22, dead __23, kind __24, unsupported
   __25, obj __26, " trunc" __27, "" __28, pass d_dsl____str__7, FAIL d_dsl____str__8.
   EDITION 2 (supersedes         ): (1) AU_tr_VOB2's kind branch gives a4 = kd (it was a free word; the kind line prints
   kd from a4: lw a4,kd); (2)      wz_modV and S.h's close obj_closeA are              's AVser_lib's (placed l0bl), my
   copy of wz_modV is gone and AU_tr_VOB3's h' is AVser_lib.obj_closeA h t. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA RTlsA LayoutA.   (* LayoutA: amem_rng, HIGHMEM_LO *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require Import AU_S06_VOP_wH.   (* aur, AU_TR_VF, AU_TR_JOIN *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.   (* shz_rd, shr3_add (the AU copy) *)
(*     (                    ,           ): the shared AU VM walk helpers are AU_V2_SUB0_wF's (AU_tr_VSJ + 0x2554,
   lor_shl32F); the short line's note-then-fail block + 0x254c is AVfr_lib.T_shortA's, so the walk stops there *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_V2_SUB0_wF.
(*     (edition 2): the close of S.h and its word form are              's AU AVser_lib's (obj_closeA, wz_modV), placed l0bl *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require AVser_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the cut points of the AU obj arm (target_run + offset) *)
Definition AU_TR_VOB0 : Z := AddrAU.f_target_run + 0x250c.   (** the entry (= AVStmts.A_V_OBJ) *)
Definition AU_TR_VOSN : Z := AddrAU.f_target_run + 0x254c.   (** the short line's note-then-fail block (= AVStmts.A_V_NOTE_FAIL) *)
Definition AU_TR_VOR1 : Z := AddrAU.f_target_run + 0x27a4.   (** after dsl_u8 #1 (slot) *)
Definition AU_TR_VOR2 : Z := AddrAU.f_target_run + 0x27b0.   (** after dsl_u8 #2 (kind) *)
Definition AU_TR_VOR3 : Z := AddrAU.f_target_run + 0x27bc.   (** after dsl_u32 #1 (want_n) *)
Definition AU_TR_VOR4 : Z := AddrAU.f_target_run + 0x27c8.   (** after dsl_u32 #2 (want_h low) *)
Definition AU_TR_VOB2 : Z := AddrAU.f_target_run + 0x27d4.   (** after dsl_u32 #3 (want_h high): the slot tests *)
Definition AU_TR_VOBS : Z := AddrAU.f_target_run + 0x3060.   (** after dsl_serialize *)
Definition AU_TR_VOBU : Z := AddrAU.f_target_run + 0x307c.   (** after the unsupported line: j the restore *)
Definition AU_TR_VOBX : Z := AddrAU.f_target_run + 0x3670.   (** the restore ld s5,368(s1) ; j the fail tail *)
Definition AU_TR_VOBJ : Z := AddrAU.f_target_run + 0x3690.   (** after the kind line: j the restore *)
Definition AU_TR_VOBF : Z := AddrAU.f_target_run + 0x3738.   (** after the obj line, want_n differs: sp += 16 ; j the restore *)
Definition AU_TR_VOBE : Z := AddrAU.f_target_run + 0x377c.   (** after the obj line, want_n agrees: sp += 16 ; reload ; beq h',want_h *)

(** AU_S06_VOP_wH.aur with s5 free (the arm keeps kind there) *)
Definition aurx (SP GP SPE S1 S7 V : Z)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (Z_to_bv 64 SP) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7 (Z_to_bv 64 SPE) (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15
      x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 S7) (Z_to_bv 64 1) x25 (Z_to_bv 64 V) (Z_to_bv 64 (V + 576)) x28 x29 x30 x31.

Lemma aur_aurx : forall SP GP SPE S1 S5 S7 V (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
  aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31
  = aurx SP GP SPE S1 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 S5) x22 x25 x28 x29 x30 x31.
Proof. reflexivity. Qed.

(** want_h as the arm combines it: (hi << 32) | lo, both 32-bit. The land form is AU_V2_SUB0_wF.lor_shl32F (   ); this is
    the same fact for the mod form, which the step tactic may leave instead (as on my ASan walk), stated with its RHS *)
Lemma lor_shl32M : forall lo hi, 0 <= lo < 2^32 -> 0 <= hi < 2^32 ->
  Z.lor (Z.shiftl hi 32 mod 18446744073709551616) lo = lo + 4294967296 * hi.
Proof.
  intros lo hi H1 H2. rewrite <- (AU_V2_SUB0_wF.lor_shl32F lo hi H1 H2). f_equal.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity.
Qed.

Section TrAUV5.
  Context {rc : runConstT}.

  (** + 0x250c: avail = fe - pc; 13 < avail -> the reads (mv a0,s10 ; jal dsl_u8, ra + 0x27a4); else the short line:
      a1 = .str.21 ; j + 0x254c (the note-then-fail block, AVfr_lib.T_shortA's entry) *)
  Lemma AU_tr_VOB0 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    AddrAU.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegs m V v -> vmc_wf v -> mem_inv psegs m -> rng RNG V VSIZE ->
    mv_pc v <= mv_frame_end v ->
    (forall y10 : word, mv_frame_end v - mv_pc v <= 13 ->
       ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 y10 (Z_to_bv 64 AddrAU.d___str__21)
                                     x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                              F (Z_to_bv 64 AU_TR_VOSN) fc None m (seg_rom psegs))) ->
    (forall y11 : word, 13 < mv_frame_end v - mv_pc v ->
       ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V (Z_to_bv 64 AU_TR_VOR1) x5 x6 x7 (Z_to_bv 64 V) y11
                                     x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrAU.f_dsl_u8) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VOB0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB V0 WF MI RV PFE KS KR. unfold aur in *. unfold VSIZE in *.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. unfold zu64 in R1, R2.
    unfold AU_TR_VOB0, AU_TR_VOSN, AU_TR_VOR1 in *.
    vat_open V0.
    (* ld pc ; ld fe ; sub ; li a0,13 ; bltu a0,a1 *)
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z.le_gt_cases (mv_frame_end v - mv_pc v) 13) as [LE|GT].
    - brF_f Br. clear Br.
      (* auipc ; add a1 (.str.21) ; j + 0x254c *)
      zstep. zstep. zstep.
      eapply KS. exact LE.
    - brF_t Br. clear Br.
      (* mv a0,s10 ; jal dsl_u8 *)
      zstep. zstep.
      eapply KR. exact GT.
  Qed.

  (** + 0x27a4 (a0 = slot): mv s2,a0 ; mv a0,s10 ; jal dsl_u8 (ra + 0x27b0) *)
  Lemma AU_tr_VOR1 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V (Z_to_bv 64 AU_TR_VOR2) x5 x6 x7 (Z_to_bv 64 V) x11 x12 x13 x14 x15 x16
                                  x17 x10 x19 x20 x22 x25 x28 x29 x30 x31) F (Z_to_bv 64 AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VOR1) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold aur in *. unfold AU_TR_VOR1, AU_TR_VOR2 in *. zstep. zstep. zstep. exact K. Qed.

  (** + 0x27b0 (a0 = kind): mv s5,a0 ; mv a0,s10 ; jal dsl_u32 (ra + 0x27bc); s5 holds kind from here *)
  Lemma AU_tr_VOR2 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (aurx SP GP SPE S1 S7 V (Z_to_bv 64 AU_TR_VOR3) x5 x6 x7 (Z_to_bv 64 V) x11 x12 x13 x14 x15 x16
                                  x17 x18 x19 x20 x10 x22 x25 x28 x29 x30 x31) F (Z_to_bv 64 AddrAU.f_dsl_u32) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VOR2) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold aur, aurx in *. unfold AU_TR_VOR2, AU_TR_VOR3 in *. zstep. zstep. zstep. exact K. Qed.

  (** + 0x27bc (a0 = want_n): mv s9,a0 ; mv a0,s10 ; jal dsl_u32 (ra + 0x27c8) *)
  Lemma AU_tr_VOR3 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S7 V : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (aurx SP GP SPE S1 S7 V (Z_to_bv 64 AU_TR_VOR4) x5 x6 x7 (Z_to_bv 64 V) x11 x12 x13 x14 x15 x16
                                  x17 x18 x19 x20 x21 x22 x10 x28 x29 x30 x31) F (Z_to_bv 64 AddrAU.f_dsl_u32) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (aurx SP GP SPE S1 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25
                                  x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VOR3) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold aurx in *. unfold AU_TR_VOR3, AU_TR_VOR4 in *. zstep. zstep. zstep. exact K. Qed.

  (** + 0x27c8 (a0 = want_h low): mv s3,a0 ; mv a0,s10 ; jal dsl_u32 (ra + 0x27d4) *)
  Lemma AU_tr_VOR4 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S7 V : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (aurx SP GP SPE S1 S7 V (Z_to_bv 64 AU_TR_VOB2) x5 x6 x7 (Z_to_bv 64 V) x11 x12 x13 x14 x15 x16
                                  x17 x18 x10 x20 x21 x22 x25 x28 x29 x30 x31) F (Z_to_bv 64 AddrAU.f_dsl_u32) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (aurx SP GP SPE S1 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25
                                  x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VOR4) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold aurx in *. unfold AU_TR_VOR4, AU_TR_VOB2 in *. zstep. zstep. zstep. exact K. Qed.

  (** + 0x27d4 (a0 = want_h high; s2 = slot, s5 = kind, s4 = 16): slot >= 16 -> the range line (a1 = .str.22, a2 = slot,
      ra = the restore + 0x3670); else s6 := high, &h[slot] = [456(s1)] + 24 slot (UBSan: no overflow, not null), its
      shadow byte (lb; the partial-granule path + 0x39e4 not taken), kd := h[slot].kind; kd = 0 -> the dead line
      (.str.23); kd <> kind -> the kind line (.str.24, a3 = kind, ra + 0x3690); else S := (the FNV basis [472(s1)], 0, 0)
      at s1 + 504, the shadow bytes of h[slot].p / .n (lbu; __asan_report_load8 not taken), jal dsl_serialize
      (a0 = kind, a1 = p, a2 = n, a3 = &S, ra + 0x3060) *)
  Lemma AU_tr_VOB2 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S7 V slot kind : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (u0 u1 u2 : word)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x22 x25 x28 x29 x30 x31 : word),
    AddrAU.img_hi <= V -> V + VSIZE <= 2^64 -> V mod 8 = 0 -> 0 <= slot < 256 -> 0 <= kind < 256 ->
    VAT psegs m V v -> vmc_wf v -> mem_inv psegs m -> shz0 psegs m V VSIZE -> amem_rng V VSIZE ->
    (V + VSIZE <= S1 \/ S1 + 536 <= V) -> AddrAU.img_hi <= S1 -> S1 + 536 <= 2^47 -> amem_rng S1 536 ->
    rw_cells psegs m (S1 + 456) [C8 (Z_to_bv 64 (V + 192))] ->
    rw_cells psegs m (S1 + 392) [C8 (Z_to_bv 64 SHB)] ->
    rw_cells psegs m (S1 + 472) [C8 (Z_to_bv 64 1469598103934665603)] ->
    rw_cells psegs m (S1 + 504) [C8 u0; C8 u1; C4 u2] ->
    ExecF.rng RNG V VSIZE -> ExecF.rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) -> ExecF.rng RNG S1 536 ->
    (* slot out of range *)
    (16 <= slot ->
       ExecF.evtF psegs RNG Q (MS (aurx SP GP SPE S1 S7 V (Z_to_bv 64 AU_TR_VOBX) x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 AddrAU.d___str__22)
                                     (Z_to_bv 64 slot) x13 x14 x15 x16 x17 (Z_to_bv 64 slot) x19 (Z_to_bv 64 16) (Z_to_bv 64 kind) x22 x25
                                     x28 x29 x30 x31) F (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    (* a dead slot *)
    (forall (p n : Z) (y14 : word), slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (0, p, n) ->
       ExecF.evtF psegs RNG Q (MS (aurx SP GP SPE S1 S7 V (Z_to_bv 64 AU_TR_VOBX) x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 AddrAU.d___str__23)
                                     (Z_to_bv 64 slot) x13 y14 x15 x16 x17 (Z_to_bv 64 slot) x19 (Z_to_bv 64 16) (Z_to_bv 64 kind) x10 x25
                                     x28 x29 x30 x31) F (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    (* the kind differs *)
    (forall (kd p n : Z), slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (kd, p, n) -> kd <> 0 -> kd <> kind ->
       ExecF.evtF psegs RNG Q (MS (aurx SP GP SPE S1 S7 V (Z_to_bv 64 AU_TR_VOBJ) x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 AddrAU.d___str__24)
                                     (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 kd) x15 x16 x17 (Z_to_bv 64 slot) x19 (Z_to_bv 64 16)
                                     (Z_to_bv 64 kind) x10 x25 x28 x29 x30 x31) F (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    (* dsl_serialize's entry *)
    (forall (m' : word -> option byte) (p n : Z) (y14 : word), slot < 16 ->
       nth_error (mv_h v) (Z.to_nat slot) = Some (kind, p, n) -> kind <> 0 ->
       munch [(S1 + 504, S1 + 524)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> VAT psegs m' V v ->
       rw_cells psegs m' (S1 + 504) [C8 (Z_to_bv 64 1469598103934665603); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)] ->
       ExecF.evtF psegs RNG Q (MS (aurx SP GP SPE S1 S7 V (Z_to_bv 64 AU_TR_VOBS) x5 x6 x7 (Z_to_bv 64 kind) (Z_to_bv 64 p)
                                     (Z_to_bv 64 n) (Z_to_bv 64 (S1 + 504)) y14 x15 x16 x17 (Z_to_bv 64 slot) x19 (Z_to_bv 64 16)
                                     (Z_to_bv 64 kind) x10 x25 x28 x29 x30 x31) F (Z_to_bv 64 AddrAU.f_dsl_serialize) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (aurx SP GP SPE S1 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 slot) x19
                                  (Z_to_bv 64 16) (Z_to_bv 64 kind) x22 x25 x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VOB2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB V8 SR KR V0 WF MI SZV VAM VS1 S1I S1B SAM SL456 SL392 SL472 SL504 RV RVS RS1 KRG KD KM KS.
    unfold aurx in *. unfold VSIZE in *. unfold SHB in SL392.
    pose proof (munch_refl [(S1 + 504, S1 + 524)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    assert (N81 : nshz V 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((V + 648 - 1) / 8 - V / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    pose proof SZV as SZVr. unfold shz0 in SZVr. rewrite N81 in SZVr. unfold shadow_of, SHB in SZVr.
    pose proof RVS as RVSr. rewrite N81 in RVSr. unfold shadow_of, SHB in RVSr. change (Z.of_nat 81) with 81 in RVSr.
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    assert (SVJ : Z.shiftr V 3 + 2147450880 + 81 <= S1 \/ S1 + 536 <= Z.shiftr V 3 + 2147450880).
    { clear - VAM SAM V8. rewrite !Z.shiftr_div_pow2 by (unfold amem_rng in VAM; lia). change (2 ^ 3) with 8.
      unfold amem_rng, HIGHMEM_LO, SHB in VAM, SAM. Z.div_mod_to_equations. lia. }
    pose proof V0 as V0k. pose proof V0 as V0c.
    vat_open V0.
    unfold AU_TR_VOB2, AU_TR_VOBX, AU_TR_VOBJ, AU_TR_VOBS in *.
    (* bltu s2,s4 (slot < 16) *)
    zstep.
    destruct (Z.lt_ge_cases slot 16) as [LT16|GE16].
    - brF_t Br. clear Br.
      (* mv s6,a0 ; sll ; sll ; sub ; ld a0,456(s1) ; add -> &h[slot] *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite ?Z.shiftl_mul_pow2 by lia. change (2^3) with 8. change (2^5) with 32.
      change 18446744073709551615 with (Z.ones 64). rewrite ?Z.land_ones by lia. rewrite ?(Z.mod_small _ (2^64)) by lia.
      change (Z.ones 64) with 18446744073709551615 in *.
      try replace (V + 192 + (slot * 32 - slot * 8)) with (V + 192 + 24 * slot) by lia.
      try replace (slot * 32 - slot * 8) with (24 * slot) by lia.
      assert (SHh : Z.shiftr (V + 192 + 24 * slot) 3 = Z.shiftr V 3 + (24 + 3 * slot))
        by (rewrite <- (A_u16.shr3_add V (24 + 3 * slot)) by (unfold amem_rng in VAM; lia); f_equal; lia).
      assert (SHp : Z.shiftr (V + 192 + 24 * slot + 8) 3 = Z.shiftr V 3 + (25 + 3 * slot))
        by (rewrite <- (A_u16.shr3_add V (25 + 3 * slot)) by (unfold amem_rng in VAM; lia); f_equal; lia).
      assert (SHn : Z.shiftr (V + 192 + 24 * slot + 16) 3 = Z.shiftr V 3 + (26 + 3 * slot))
        by (rewrite <- (A_u16.shr3_add V (26 + 3 * slot)) by (unfold amem_rng in VAM; lia); f_equal; lia).
      (* bltu a0,a1 -> the UBSan trap (overflow): not taken *)
      zstep. brF_f Br. clear Br.
      (* srl ; ld a2,392(s1) ; add ; lb shadow(h[slot]) ; bnez -> the partial-granule path: not taken *)
      zstep. zstep. zstep. try rewrite SHh. A_u16.shz_rd SZVr (24 + 3 * slot). zstep. zstep. first [if_true| if_false].
      (* open h[slot] *)
      clear V0.
      apply (proj1 (VAT_hsplit psegs _ V v HL)) in V0c.
      destruct V0c as (VLO & VH & VHI).
      destruct (nth_error (mv_h v) (Z.to_nat slot)) as [[[kd p] n]|] eqn:NTH.
      2:{ exfalso. apply nth_error_None in NTH. unfold NHANDLES in HL. lia. }
      pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
      destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
      apply (proj1 (hcells_split3 psegs _ (V + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
      rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE. clear VH1 VH2 VLO VHI.
      remember (V + 192 + 24 * slot) as hA eqn:EhA.
      (* lw a4,kd ; beqz a4 -> the dead line *)
      zstep. rewrite (sx32_small kd) by lia.
      zstep.
      destruct (Z.eq_dec kd 0) as [K0|K0].
      + (* + 0x365c: auipc ; add a1 (.str.23) ; mv a0,s10 ; mv a2,s2 ; jal dsl_vnote *)
        subst kd. brF_t Br. clear Br.
        zstep. zstep. zstep. zstep. zstep.
        eapply KD; [exact LT16| first [exact NTH| reflexivity]].
      + brF_f Br. clear Br.
        (* beqz a0 -> the UBSan trap (null): not taken *)
        zstep. brF_f Br. clear Br.
        (* bne a4,s5 -> the kind line *)
        zstep.
        destruct (Z.eq_dec kd kind) as [EK|NK].
        * brF_f Br. clear Br. subst kd.
          (* ld a1,472(s1) ; S := basis, 0, 0 *)
          zstep. zstep. zstep. zstep.
          (* add a1,a0,8 ; srl ; ld a3,392(s1) ; add ; lbu shadow(h.p) ; bnez -> report: not taken *)
          zstep. zstep. zstep. zstep. subst hA. try rewrite SHp. A_u16.shz_rd SZVr (25 + 3 * slot). zstep. zstep.
          first [if_true| if_false].
          (* add a0,a0,16 ; srl ; add ; lbu shadow(h.n) ; bnez -> report: not taken *)
          zstep. zstep. zstep. try rewrite SHn. A_u16.shz_rd SZVr (26 + 3 * slot). zstep. zstep. first [if_true| if_false].
          (* ld p ; ld n ; add a3,s1,504 ; mv a0,s5 ; jal dsl_serialize *)
          zstep. zstep. zstep. zstep. zstep.
          eapply KS; [exact LT16| first [exact NTH| reflexivity]| exact K0| eassumption| eassumption| eassumption| | eassumption].
          unfold VAT. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.rw_cells_transport; [exact V0k| eassumption| eassumption|].
          cbn [disjoint_from]. rewrite vcells_size. unfold VSIZE. clear - VS1. lia.
        * brF_t Br. clear Br.
          (* + 0x3678: auipc ; add a1 (.str.24) ; mv a0,s10 ; mv a2,s2 ; mv a3,s5 ; jal dsl_vnote (ra + 0x3690) *)
          zstep. zstep. zstep. zstep. zstep. zstep.
          eapply KM; [exact LT16| first [exact NTH| reflexivity]| exact K0| exact NK].
    - brF_f Br. clear Br.
      (* auipc ; add a1 (.str.22) ; j + 0x3664 ; mv a0,s10 ; mv a2,s2 ; jal dsl_vnote (ra + 0x3670) *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      apply KRG. exact GE16.
  Qed.

  (** + 0x3060 (after dsl_serialize, a0 = rc): rc <> 0 -> the unsupported line (a1 = .str.25, a2 = slot, a3 = kind,
      ra + 0x307c); else t := S.t (520), h := S.h (504), n := S.n (512), want_h := (high << 32) | low into s3,
      h' := (h ^ (t <> 0)) * [464(s1)] into s6 and STORED to S.h (as UBSan); n <> want_n -> the stacked note with FAIL
      (ra + 0x3738); n = want_n -> the stacked note, pass / FAIL by h' = want_h (ra + 0x377c); both at sp - 16 *)
  Lemma AU_tr_VOB3 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S7 V LO : Z)
      (slot kind wn lo hi h n t rcv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    0 <= slot < 256 -> 0 <= kind < 256 -> 0 <= wn < 2^32 -> 0 <= lo < 2^32 -> 0 <= hi < 2^32 ->
    0 <= h < 2^64 -> 0 <= n < 2^64 -> (t = 0 \/ t = 1) -> 0 <= rcv < 2^64 ->
    0 <= S1 -> S1 + 536 <= 2^47 ->
    rw_cells psegs m (S1 + 464) [C8 (Z_to_bv 64 1099511628211)] ->
    rw_cells psegs m (S1 + 504) [C8 (Z_to_bv 64 h); C8 (Z_to_bv 64 n); C4 (Z_to_bv 64 t)] ->
    stk psegs m LO SP -> LO + 16 <= SP -> SP <= S1 -> mem_inv psegs m ->
    ExecF.rng RNG S1 536 -> ExecF.rng RNG (SP - 16) 16 ->
    let want := lo + 4294967296 * hi in
    let hh := AVser_lib.obj_closeA h t in
    let sfx := if t =? 0 then AddrAU.d___str__28 else AddrAU.d___str__27 in
    (* rc <> 0: the unsupported line *)
    (rcv <> 0 ->
       ExecF.evtF psegs RNG Q (MS (aurx SP GP SPE S1 S7 V (Z_to_bv 64 AU_TR_VOBU) x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 AddrAU.d___str__25)
                                     (Z_to_bv 64 slot) (Z_to_bv 64 kind) x14 x15 x16 x17 (Z_to_bv 64 slot) (Z_to_bv 64 lo) (Z_to_bv 64 16)
                                     (Z_to_bv 64 kind) (Z_to_bv 64 hi) (Z_to_bv 64 wn) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    (* n = want_n: the line, pass / FAIL by h' *)
    (forall (m' : word -> option byte), rcv = 0 -> n = wn ->
       munch [(S1 + 504, S1 + 512); (SP - 16, SP)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 504) [C8 (Z_to_bv 64 hh); C8 (Z_to_bv 64 n); C4 (Z_to_bv 64 t)] ->
       rw_cells psegs m' (SP - 16) [C8 (Z_to_bv 64 sfx);
                                    C8 (Z_to_bv 64 (if hh =? want then AddrAU.d_dsl____str__7 else AddrAU.d_dsl____str__8))] ->
       stk psegs m' LO (SP - 16) ->
       ExecF.evtF psegs RNG Q (MS (aurx (SP - 16) GP SPE S1 S7 V (Z_to_bv 64 AU_TR_VOBE) x5 x6 x7 (Z_to_bv 64 V)
                                     (Z_to_bv 64 AddrAU.d___str__26) (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 wn)
                                     (Z_to_bv 64 want) (Z_to_bv 64 wn) (Z_to_bv 64 hh) (Z_to_bv 64 slot) (Z_to_bv 64 want)
                                     (Z_to_bv 64 16) (Z_to_bv 64 kind) (Z_to_bv 64 hh) (Z_to_bv 64 wn) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m' (seg_rom psegs))) ->
    (* n <> want_n: the line, FAIL *)
    (forall (m' : word -> option byte), rcv = 0 -> n <> wn ->
       munch [(S1 + 504, S1 + 512); (SP - 16, SP)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 504) [C8 (Z_to_bv 64 hh); C8 (Z_to_bv 64 n); C4 (Z_to_bv 64 t)] ->
       rw_cells psegs m' (SP - 16) [C8 (Z_to_bv 64 sfx); C8 (Z_to_bv 64 AddrAU.d_dsl____str__8)] ->
       stk psegs m' LO (SP - 16) ->
       ExecF.evtF psegs RNG Q (MS (aurx (SP - 16) GP SPE S1 S7 V (Z_to_bv 64 AU_TR_VOBF) x5 x6 x7 (Z_to_bv 64 V)
                                     (Z_to_bv 64 AddrAU.d___str__26) (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 wn)
                                     (Z_to_bv 64 want) (Z_to_bv 64 n) (Z_to_bv 64 hh) (Z_to_bv 64 slot) (Z_to_bv 64 want)
                                     (Z_to_bv 64 16) (Z_to_bv 64 kind) (Z_to_bv 64 hh) (Z_to_bv 64 wn) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (aurx SP GP SPE S1 S7 V x1 x5 x6 x7 (Z_to_bv 64 rcv) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 slot)
                                  (Z_to_bv 64 lo) (Z_to_bv 64 16) (Z_to_bv 64 kind) (Z_to_bv 64 hi) (Z_to_bv 64 wn) x28 x29 x30 x31)
                           F (Z_to_bv 64 AU_TR_VOBS) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SR KR WNR LOR HIR HR NR TT RCR S1L S1B SL464 SL504 ST LOS SPS MI RS RS2 want hh sfx KU KE KF.
    unfold aurx in *. unfold AU_TR_VOBS, AU_TR_VOBU, AU_TR_VOBE, AU_TR_VOBF in *.
    pose proof (munch_refl [(S1 + 504, S1 + 512); (SP - 16, SP)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* beqz a0 (rc) *)
    zstep.
    destruct (Z.eq_dec rcv 0) as [R0|R0].
    2:{ brF_f Br. clear Br.
        (* auipc ; add a1 (.str.25) ; mv a0,s10 ; mv a2,s2 ; mv a3,s5 ; jal dsl_vnote (ra + 0x307c) *)
        zstep. zstep. zstep. zstep. zstep. zstep.
        apply KU. exact R0. }
    subst rcv. brF_t Br. clear Br.
    (* lw t ; ld h ; ld n ; sll s6 ; or s3 -> want_h *)
    zstep. rewrite (sx32_small t) by (clear - TT; lia).
    zstep. zstep. zstep. zstep.
    first [rewrite (AU_V2_SUB0_wF.lor_shl32F lo hi) by lia| rewrite (lor_shl32M lo hi) by lia]. fold want.
    (* snez ; xor ; ld prime ; mul -> h' ; sd h' -> S.h *)
    zstep. zstep. zstep. zstep.
    replace (Z.b2z (0 <? t)) with t by (clear - TT; destruct TT as [-> | ->]; reflexivity).
    rewrite <- (AVser_lib.wz_modV (Z.lxor h t * 1099511628211)).
    change ((Z.lxor h t * 1099511628211) mod 2^64) with hh.
    zstep.
    assert (HHR : 0 <= hh < 2^64) by (subst hh; unfold AVser_lib.obj_closeA; apply Z.mod_pos_bound; lia).
    assert (WR : 0 <= want < 2^64) by (subst want; lia).
    (* bne a6 (n), s9 (want_n) *)
    zstep.
    destruct (Z.eq_dec n wn) as [EN|NN].
    - brF_f Br. clear Br.
      destruct (Z.eqb_spec hh want) as [EH|NH]; destruct TT as [-> | ->].
      + (* t = 0, h' = want_h: beqz t taken (.str.28) ; beq h',want_h taken (.str.7) *)
        zstep. brF_t Br. clear Br. zstep. zstep. zstep. brF_t Br. clear Br. zstep. zstep.
        zstep. carve_frame 16%nat ST.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KE; [reflexivity| exact EN| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption].
      + (* t = 1, h' = want_h: beqz t not taken (.str.27 ; j) ; beq taken *)
        zstep. brF_f Br. clear Br. zstep. zstep. zstep. zstep. brF_t Br. clear Br. zstep. zstep.
        zstep. carve_frame 16%nat ST.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KE; [reflexivity| exact EN| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption].
      + (* t = 0, h' <> want_h: .str.28 ; beq not taken (.str.8 ; j) *)
        zstep. brF_t Br. clear Br. zstep. zstep. zstep. brF_f Br. clear Br. zstep. zstep. zstep.
        zstep. carve_frame 16%nat ST.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KE; [reflexivity| exact EN| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption].
      + (* t = 1, h' <> want_h *)
        zstep. brF_f Br. clear Br. zstep. zstep. zstep. zstep. brF_f Br. clear Br. zstep. zstep. zstep.
        zstep. carve_frame 16%nat ST.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KE; [reflexivity| exact EN| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption].
    - brF_t Br. clear Br.
      destruct TT as [-> | ->].
      + (* t = 0: beqz taken (+ 0x36f8: .str.28) ; + 0x3700: add sp,-16 ; .str.8 ; .str.26 ; sd ; sd ; mv x6 ; jal *)
        zstep. brF_t Br. clear Br. zstep. zstep.
        zstep. carve_frame 16%nat ST.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KF; [reflexivity| exact NN| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption].
      + (* t = 1: .str.27 ; j + 0x3700 *)
        zstep. brF_f Br. clear Br. zstep. zstep. zstep.
        zstep. carve_frame 16%nat ST.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KF; [reflexivity| exact NN| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption].
  Qed.

  (** + 0x307c (unsupported) and + 0x3690 (kind): j the restore + 0x3670 *)
  Lemma AU_tr_VOBj : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S7 V a : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31 : word),
    (a = AU_TR_VOBU \/ a = AU_TR_VOBJ) ->
    ExecF.evtF psegs RNG Q (MS (aurx SP GP SPE S1 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25
                                  x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VOBX) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (aurx SP GP SPE S1 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25
                                  x28 x29 x30 x31) F (Z_to_bv 64 a) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros EA K. unfold aurx in *.
    destruct EA as [-> | ->]; [unfold AU_TR_VOBU| unfold AU_TR_VOBJ]; zstep; unfold AU_TR_VOBX in K; exact K.
  Qed.

  (** the restore + 0x3670: ld s5,368(s1) (F + 160, the loop's s5) ; j the fail tail *)
  Lemma AU_tr_VOBX : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 536 <= 2^47 -> rw_cells psegs m (S1 + 368) [C8 (Z_to_bv 64 S5)] -> ExecF.rng RNG S1 536 ->
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VF) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (aurx SP GP SPE S1 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25
                                  x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VOBX) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S1L S1B SL368 RS1 K. unfold aur, aurx in *. unfold AU_TR_VOBX.
    zstep. zstep. unfold AU_TR_VF in K. exact K.
  Qed.

  (** + 0x3738 (want_n differs): add sp,16 ; j the restore *)
  Lemma AU_tr_VOBf : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S7 V : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (aurx SP GP SPE S1 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25
                                  x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VOBX) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (aurx (SP - 16) GP SPE S1 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25
                                  x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VOBF) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold aurx in *. unfold AU_TR_VOBF.
    zstep. replace (SP - 16 + 16) with SP by lia. zstep. unfold AU_TR_VOBX in K. exact K.
  Qed.

  (** + 0x377c (want_n agrees): add sp,16 ; ld s5,368(s1) ; beq s6,s3 -> the join, else j the fail tail.
      s3 = want_h, s6 = h' *)
  Lemma AU_tr_VOBe : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V want got : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x25 x28 x29 x30 x31 : word),
    0 <= want < 2^64 -> 0 <= got < 2^64 ->
    0 <= S1 -> S1 + 536 <= 2^47 -> rw_cells psegs m (S1 + 368) [C8 (Z_to_bv 64 S5)] -> ExecF.rng RNG S1 536 ->
    ExecF.evtF psegs RNG Q (MS (aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 want) x20
                                  (Z_to_bv 64 got) x25 x28 x29 x30 x31)
                              F (Z_to_bv 64 (if got =? want then AU_TR_JOIN else AU_TR_VF)) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (aurx (SP - 16) GP SPE S1 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 want)
                                  x20 x21 (Z_to_bv 64 got) x25 x28 x29 x30 x31) F (Z_to_bv 64 AU_TR_VOBE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros WR GR S1L S1B SL368 RS1 K. unfold aur, aurx in *. unfold AU_TR_VOBE.
    zstep. replace (SP - 16 + 16) with SP by lia. zstep. zstep.
    destruct (Z.eqb_spec got want) as [E|N].
    - brF_t Br. clear Br. try (replace (got =? want) with true in K by (symmetry; apply Z.eqb_eq; exact E)).
      unfold AU_TR_JOIN in K. exact K.
    - brF_f Br. clear Br. zstep. try (replace (got =? want) with false in K by (symmetry; apply Z.eqb_neq; exact N)).
      unfold AU_TR_VF in K. exact K.
  Qed.
End TrAUV5.
