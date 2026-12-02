(*                       the machine segments of the r2 UBSan want_def (for the proof of du/want_def_site_stmtO_r2;        owns
   the site). r2          UBSAN pin                     , lps           Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.want_def_site_stmtO_r2_walk.
   The r2 UBSan want_def (                                ) CALLS dsl_hget, new_stream, dsl_u8 (five times), deflateInit2_,
   dsl_note and dsl_hput; the r2 plain want_def inlines the scan, the allocation and the operand reads. So these segments follow
   the STRUCTURE of the 11-15 plain-tactic text w2 D17b/DP/Sp/H_wantdefP.v (wdp_enter, wdp_ret, wdp_hit0, wdp_store_ret,
   wdp_hitN, wdp_miss, wdp_znull, the choices) with the UBSan offsets and calls; the five magic-number remainders are checked
   over all 256 byte values (DU/Sp/USpTac.byte_cases, as H_wantdefP does). The 11-15 UBSan text (        D17b/DU/Sp/H_wantdef.v)
   exists only in replay form and was not read.
   Offsets (function-relative): entry +0x0; [jal dsl_hget] +0x3c (ra +0x40); hit +0x44..+0x5c (hn store +0x58, the alignment
   guard +0x4c/+0x50 -> unimp +0x214); miss +0x60, [jal new_stream] +0x64 (ra +0x68); NULL -> +0x1bc; the five [jal dsl_u8] at
   +0x74, +0xb0, +0xbc, +0x118, +0x140 (ra +0x78, +0xb4, +0xc0, +0x11c, +0x144); [jal deflateInit2_] +0x18c (the tail's entry,
   du/want_def_tail_stmtO_r2); exit +0x1c0. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** ** image constants (symbol + offset through AddrU) *)
Definition U_WANT_DEF : Z := AddrU.f_want_def.
Definition U_WDU_RET_HGET : Z := (addr! (AddrU.f_want_def + 0x40)).
Definition U_WDU_STORE : Z := (addr! (AddrU.f_want_def + 0x58)).
Definition U_WDU_RET_NS : Z := (addr! (AddrU.f_want_def + 0x68)).
Definition U_WDU_RET_U8_1 : Z := (addr! (AddrU.f_want_def + 0x78)).
Definition U_WDU_RET_U8_2 : Z := (addr! (AddrU.f_want_def + 0xb4)).
Definition U_WDU_RET_U8_3 : Z := (addr! (AddrU.f_want_def + 0xc0)).
Definition U_WDU_RET_U8_4 : Z := (addr! (AddrU.f_want_def + 0x11c)).
Definition U_WDU_RET_U8_5 : Z := (addr! (AddrU.f_want_def + 0x144)).
Definition U_WDU_EXIT : Z := (addr! (AddrU.f_want_def + 0x1c0)).
Definition U_WDU_RET_INIT : Z := (addr! (AddrU.f_want_def + 0x190)).   (** = du/want_def_tail_stmtO_r2.P_WD_RET_INIT_r2 *)
Definition U_DSL_HGET' : Z := AddrU.f_dsl_hget.
Definition U_NEW_STREAM' : Z := AddrU.f_new_stream.
Definition U_DEFLATEINIT2' : Z := AddrU.f_deflateInit2_.
Definition U_ZLIB_VERSION' : Z := AddrU.a_compress2_z_1.

(** want_def's 80-byte frame below the caller's sp (= du/want_def_tail_stmtO_r2.wd_frameP_r2) *)
Definition wdu_frame (sp : Z) (m : word -> option byte) (w0 x23 x22 x21 x20 x19 x18 x9 x8 x1 : word) : Prop :=
  rw_cells psegs m (sp + -80) [C8 w0; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

(** a register equation [Z_to_bv 64 e = Z_to_bv 64 t] in one byte [b] (0 <= b < 256), checked over all 256 values *)
Ltac byte_eq b RB :=
  apply bv_eq; rewrite ?unsigned_lit_wrap;
  lazymatch goal with |- ?lhs = ?rhs =>
    let f := (eval pattern b in (Z.eqb lhs rhs)) in
    lazymatch f with ?g _ =>
      let HH := fresh "HH" in
      pose proof (byte_cases g ltac:(vm_compute; reflexivity) b RB) as HH; cbv beta in HH; apply Z.eqb_eq in HH; exact HH
    end
  end.

Section WantDefU.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp vA hn lo : Z).
  Hypothesis HvA : zu64 vA.
  Hypothesis Hhn : zu64 hn.
  Hypothesis LO : lo + 96 <= sp.
  Hypothesis SPH : sp + 8 <= 2^64.

  (** [wdu_enter]: prologue, n = 0, the arguments of dsl_hget(V, K_DEF = 3, &n) (+0x0 .. +0x3c, 16 instructions) *)
  Lemma wdu_enter : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    stk psegs m lo sp -> mem_inv psegs m ->
    (forall (m' : word -> option byte),
       munch [(sp - 80, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (sp + -80) ->
       wdu_frame sp m' (Z_to_bv 64 0) x23 x22 x21 x20 x19 x18 x9 x8 x1 ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 U_WDU_RET_HGET) (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) x9
                  (Z_to_bv 64 vA) (Z_to_bv 64 3) (Z_to_bv 64 (sp + -80)) x13 x14 x15 x16 x17
                  (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_DSL_HGET') fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 hn) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_WANT_DEF) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ST MI K. unfold zu64 in HvA, Hhn. unfold U_WANT_DEF, U_WDU_RET_HGET, U_DSL_HGET', wdu_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 80, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. carve_frame 80%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; [exact MU| exact WM| assumption| exact ST| exact FR].
  Qed.

  (** [wdu_ret]: the common exit +0x1c0: a0 = s1; epilogue; ret (12 instructions) *)
  Lemma wdu_ret : forall (Q : machine_state -> Prop) (m : word -> option byte) (s : Z)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y8 y10 y18 y19 y20 y21 y22 y23 : word),
    stk psegs m lo (sp + -80) -> mem_inv psegs m -> wdu_frame sp m w0 x23 x22 x21 x20 x19 x18 x9 x8 x1 ->
    (stk psegs m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 y8 (Z_to_bv 64 s) y10 x11 x12 x13 x14 x15 x16 x17
               y18 y19 y20 y21 y22 y23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WDU_EXIT) fc None m (seg_rom psegs)).
  Proof.
    intros until y23. intros ST MI FR K. unfold zu64 in HvA, Hhn. unfold U_WDU_EXIT, wdu_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    do 11 zstep. release_frame FR ST sp. zstep.
    apply evt_done. apply K. exact ST.
  Qed.

  (** [wdu_hit0]: dsl_hget hit (a0 = s <> 0), hn = NULL: return s (+0x40 beqz ; +0x44 mv s1 ; +0x48 beqz s0 -> exit) *)
  Lemma wdu_hit0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (s : Z)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y9 y19 y20 y21 y22 y23 : word),
    hn = 0 -> 1 <= s < 2^64 ->
    stk psegs m lo (sp + -80) -> mem_inv psegs m -> wdu_frame sp m w0 x23 x22 x21 x20 x19 x18 x9 x8 x1 ->
    (stk psegs m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) y9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) y19 y20 y21 y22 y23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WDU_RET_HGET) fc None m (seg_rom psegs)).
  Proof.
    intros until y23. intros HN0 SR ST MI FR K. unfold zu64 in HvA, Hhn. unfold U_WDU_RET_HGET in *. rewrite HN0.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    zstep. br_f Br. try clear Br. zstep. zstep. br_t Br. try clear Br.
    eapply wdu_ret; [exact ST| exact MI| exact FR| exact K].
  Qed.

  (** [wdu_store_ret]: +0x58 *hn = s3; +0x5c j exit; return s1 (shared by the hit path and the create path) *)
  Lemma wdu_store_ret : forall (Q : machine_state -> Prop) (m : word -> option byte) (s v19 : Z) (junk : word)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y10 y20 y21 y22 y23 : word),
    1 <= hn -> hn mod 8 = 0 -> 0 <= v19 < 2^64 ->
    (hn + 8 <= sp - 80 \/ sp <= hn) -> (hn + 8 <= lo \/ sp <= hn) ->
    stk psegs m lo (sp + -80) -> mem_inv psegs m -> wdu_frame sp m w0 x23 x22 x21 x20 x19 x18 x9 x8 x1 ->
    rw_cells psegs m hn [C8 junk] ->
    (forall m', munch [(hn, hn + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' hn [C8 (Z_to_bv 64 v19)] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) (Z_to_bv 64 s) y10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) (Z_to_bv 64 v19) y20 y21 y22 y23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WDU_STORE) fc None m (seg_rom psegs)).
  Proof.
    intros until y23. intros HN1 HN8 VR SEP1 SEP2 ST MI FR HC K. unfold zu64 in HvA, Hhn. unfold U_WDU_STORE, wdu_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(hn, hn + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegs mx hn _ |- _ => rename H into HC1 end | idtac "noHC"];
      first [lazymatch goal with H : rw_cells psegs mx (sp + -80) _ |- _ => rename H into FR1 end | idtac "noFR"];
      first [lazymatch goal with H : stk psegs mx lo _ |- _ => rename H into ST1 end | idtac "noST"];
      first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
      first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
      first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
    end.
    eapply wdu_ret; [exact ST1| exact MI1| exact FR1|]. intros ST2. eapply K; [exact MU1| exact WM1| exact MI1| exact ST2| exact HC1].
  Qed.

  (** [wdu_hitN]: dsl_hget hit, hn a caller cell (8-aligned: the UBSan guard +0x4c/+0x50 falls through): n (the frame's slot
      0, written by dsl_hget) to *hn; return s *)
  Lemma wdu_hitN : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (s n : Z) (junk : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y9 y19 y20 y21 y22 y23 : word),
    1 <= hn -> hn mod 8 = 0 -> 1 <= s < 2^64 -> 0 <= n < 2^64 ->
    (hn + 8 <= sp - 80 \/ sp <= hn) -> (hn + 8 <= lo \/ sp <= hn) ->
    stk psegs m lo (sp + -80) -> mem_inv psegs m -> wdu_frame sp m (Z_to_bv 64 n) x23 x22 x21 x20 x19 x18 x9 x8 x1 ->
    rw_cells psegs m hn [C8 junk] ->
    (forall m', munch [(hn, hn + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' hn [C8 (Z_to_bv 64 n)] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) y9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) y19 y20 y21 y22 y23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WDU_RET_HGET) fc None m (seg_rom psegs)).
  Proof.
    intros until y23. intros HN1 HN8 SR NR SEP1 SEP2 ST MI FR HC K. unfold zu64 in HvA, Hhn. unfold U_WDU_RET_HGET in *.
    pose proof FR as FR0. unfold wdu_frame in FR0.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    zstep. br_f Br. try clear Br. zstep. zstep. br_f Br. try clear Br.
    zstep. zstep. rewrite (land7_mod8 hn) by lia. br_f G0. try clear G0.
    zstep.
    clear FR0.
    eapply wdu_store_ret; [exact HN1| exact HN8| exact NR| exact SEP1| exact SEP2| exact ST| exact MI| exact FR| exact HC| exact K].
  Qed.

  (** [wdu_miss]: dsl_hget miss (a0 = 0): new_stream(V) (+0x40 beqz -> +0x60 mv a0,s2 ; +0x64 jal) *)
  Lemma wdu_miss : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word)
      (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegs Q
      (MS (mkR (Z_to_bv 64 U_WDU_RET_NS) (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_NEW_STREAM') fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WDU_RET_HGET) fc None m (seg_rom psegs)).
  Proof.
    intros. unfold zu64 in HvA, Hhn. unfold U_WDU_RET_HGET, U_WDU_RET_NS, U_NEW_STREAM' in *.
    zstep. br_t Br. try clear Br. zstep. zstep. assumption.
  Qed.

  (** [wdu_nnull]: new_stream refused (a0 = 0): +0x68 beqz -> +0x1bc li s1,0 ; exit: return NULL *)
  Lemma wdu_nnull : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y8 y9 y19 y20 y21 y22 y23 : word),
    stk psegs m lo (sp + -80) -> mem_inv psegs m -> wdu_frame sp m w0 x23 x22 x21 x20 x19 x18 x9 x8 x1 ->
    (stk psegs m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) y19 y20 y21 y22 y23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WDU_RET_NS) fc None m (seg_rom psegs)).
  Proof.
    intros until y23. intros ST MI FR K. unfold zu64 in HvA, Hhn. unfold U_WDU_RET_NS in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    zstep. br_t Br. try clear Br. zstep.
    eapply wdu_ret; [exact ST| exact MI| exact FR| exact K].
  Qed.

  (** [wdu_nsok]: new_stream granted q: +0x68 beqz (no) ; mv s1,a0 ; mv a0,s2 ; jal dsl_u8 (ra +0x78) *)
  Lemma wdu_nsok : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (q : Z)
      (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    1 <= q < 2^64 ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 U_WDU_RET_U8_1) (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 q) (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_DSL_U8) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WDU_RET_NS) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros QR K. unfold zu64 in HvA, Hhn. unfold U_WDU_RET_NS, U_WDU_RET_U8_1, U_DSL_U8 in *.
    zstep. br_f Br. try clear Br. zstep. zstep. zstep. exact K.
  Qed.
End WantDefU.
