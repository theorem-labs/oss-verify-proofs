(*                       the machine segments of the r2 UBSan want_inf (for the proof of du/want_inf_site_stmtO_r2,         ;
                                       ; proof owner       ). r2          UBSAN pin                     , lps           Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.want_inf_site_stmtO_r2_walk.
   Written fresh in plain tactics (                    , option (b)), in the shape of          's want_def head walk
   (du/want_def_site_stmtO_r2_walk: the same Section variables, the same piece names with wiu_ for wdu_, the same tactic kit).
   The r2 UBSan want_inf (          dis/want_inf_u.dis, objdump, function-relative) CALLS dsl_hget, new_stream, dsl_u8 (twice),
   inflateInit2_, dsl_note and dsl_hput; the r2 plain want_inf inlines the allocation and the two reads. So these segments follow
   the STRUCTURE of the 11-15 plain-tactic text w2 D17b/DP/Sp/H_wantinfP.v (wiP_enter, wiP_ret, wiP_hit0, wiP_store_ret,
   wiP_hitN, wiP_miss, wiP_znull) with the UBSan offsets and calls; the mode remainder (mul 205, shift 10) is checked over all
   256 byte values (DU/Sp/USpTac.byte_cases). The 11-15 UBSan text (        D17b/DU/Sp/H_wantinf.v) exists only in replay form
   and was not read.
   Frame (64 bytes at sp - 64, = du/want_inf_tail_stmtO_r2.wi_frameP_r2): +0 scratch, +8 n (dsl_hget's out cell), +16 s4,
   +24 s3, +32 s2, +40 s1, +48 s0, +56 ra. Registers: s0 = hn, s1 = the stream, s2 = V, s3 = wb, s4 = rc.
   Offsets: entry +0x0; [jal dsl_hget] +0x30 (ra +0x34); hit +0x38..+0x50 (the alignment guard +0x40/+0x44 -> unimp +0x160, the
   hn store +0x4c); miss +0x54, [jal new_stream] +0x58 (ra +0x5c); NULL -> +0x114 (li s1,0); the two [jal dsl_u8] at +0x68 and
   +0x74 (ra +0x6c, +0x78); the mode / windowBits arms +0x78..+0xd8; [jal inflateInit2_] +0xf0 (ra +0xf4: the tail's entry,
   du/want_inf_tail_stmtO_r2); exit +0x118. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
(** every piece takes ALL its Section's variables and hypotheses, in order, so the argument lists are fixed:
    WantInfU: (F fc sp vA hn lo HvA Hhn LO SPH), ChoicesU: (F fc sp vA HvA SPH) *)
Set Default Proof Using "All".

(** ** image constants (symbol + offset through AddrU) *)
Definition U_WANT_INF_U : Z := AddrU.f_want_inf.
Definition U_WIU_RET_HGET : Z := (addr! (AddrU.f_want_inf + 0x34)).
Definition U_WIU_STORE : Z := (addr! (AddrU.f_want_inf + 0x4c)).
Definition U_WIU_RET_NS : Z := (addr! (AddrU.f_want_inf + 0x5c)).
Definition U_WIU_RET_U8_1 : Z := (addr! (AddrU.f_want_inf + 0x6c)).
Definition U_WIU_RET_U8_2 : Z := (addr! (AddrU.f_want_inf + 0x78)).
Definition U_WIU_EXIT : Z := (addr! (AddrU.f_want_inf + 0x118)).
Definition U_WIU_RET_INIT : Z := (addr! (AddrU.f_want_inf + 0xf4)).   (** = du/want_inf_tail_stmtO_r2.P_WI_RET_INIT_r2 *)
Definition U_WIU_HGET : Z := AddrU.f_dsl_hget.
Definition U_WIU_NEW_STREAM : Z := AddrU.f_new_stream.
Definition U_WIU_INFLATEINIT2 : Z := AddrU.f_inflateInit2_.              (** = du/want_inf_tail_stmtO_r2.P_INFLATEINIT2_r2 *)
Definition U_WIU_VERSION : Z := AddrU.a_want_inf_1.                      (** = du/want_inf_tail_stmtO_r2.P_ZVERSION_I_r2 *)

(** want_inf's 64-byte frame below the caller's sp (the cells of du/want_inf_tail_stmtO_r2.wi_frameP_r2) *)
Definition wiu_frame (sp : Z) (m : word -> option byte) (scr : list byte) (w0 x1 x8 x9 x18 x19 x20 : word) : Prop :=
  rw_cells psegs m (sp + -64) [CB 8 scr; C8 w0; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

(** a register equation [Z_to_bv 64 e = Z_to_bv 64 t] in one byte [b] (0 <= b < 256), checked over all 256 values
    (         's byte_eq of du/want_def_site_stmtO_r2_walk, the same text; to be imported from one shared file when published) *)
Ltac byte_eq b RB :=
  apply bv_eq; rewrite ?unsigned_lit_wrap;
  lazymatch goal with |- ?lhs = ?rhs =>
    let f := (eval pattern b in (Z.eqb lhs rhs)) in
    lazymatch f with ?g _ =>
      let HH := fresh "HH" in
      pose proof (byte_cases g ltac:(vm_compute; reflexivity) b RB) as HH; cbv beta in HH; apply Z.eqb_eq in HH; exact HH
    end
  end.

Section WantInfU.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp vA hn lo : Z).
  Hypothesis HvA : zu64 vA.
  Hypothesis Hhn : zu64 hn.
  Hypothesis LO : lo + 80 <= sp.
  Hypothesis SPH : sp + 8 <= 2^64.

  (** [wiu_enter]: prologue, n = 0, the arguments of dsl_hget(V, K_INF = 4, &n) (+0x0 .. +0x30, 13 instructions) *)
  Lemma wiu_enter : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    stk psegs m lo sp -> mem_inv psegs m ->
    (forall (m' : word -> option byte) (scr : list byte),
       munch [(sp - 64, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (sp + -64) ->
       wiu_frame sp m' scr (Z_to_bv 64 0) x1 x8 x9 x18 x19 x20 ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 U_WIU_RET_HGET) (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) x9
                  (Z_to_bv 64 vA) (Z_to_bv 64 4) (Z_to_bv 64 (sp + -56)) x13 x14 x15 x16 x17
                  (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_WIU_HGET) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 hn) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_WANT_INF_U) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ST MI K. unfold zu64 in HvA, Hhn. unfold U_WANT_INF_U, U_WIU_RET_HGET, U_WIU_HGET, wiu_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. carve_frame 64%nat ST. do 12 zstep.
    lazymatch goal with H : rw_cells psegs _ (sp + -64) _ |- _ => rename H into FR end.
    eapply K; [exact MU| exact WM| assumption| exact ST| exact FR].
  Qed.

  (** [wiu_ret]: the common exit +0x118: a0 = s1; epilogue; ret (9 instructions) *)
  Lemma wiu_ret : forall (Q : machine_state -> Prop) (m : word -> option byte) (s : Z) (scr : list byte)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y8 y10 y18 y19 y20 : word),
    stk psegs m lo (sp + -64) -> mem_inv psegs m -> wiu_frame sp m scr w0 x1 x8 x9 x18 x19 x20 ->
    (stk psegs m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 y8 (Z_to_bv 64 s) y10 x11 x12 x13 x14 x15 x16 x17
               y18 y19 y20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WIU_EXIT) fc None m (seg_rom psegs)).
  Proof.
    intros until y20. intros ST MI FR K. unfold zu64 in HvA, Hhn. unfold U_WIU_EXIT, wiu_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    do 8 zstep. release_frame FR ST sp. zstep.
    apply evt_done. apply K. exact ST.
  Qed.

  (** [wiu_hit0]: dsl_hget hit (a0 = s <> 0), hn = NULL: return s (+0x34 beqz ; +0x38 mv s1 ; +0x3c beqz s0 -> exit) *)
  Lemma wiu_hit0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (s : Z) (scr : list byte)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y9 y19 y20 : word),
    hn = 0 -> 1 <= s < 2^64 ->
    stk psegs m lo (sp + -64) -> mem_inv psegs m -> wiu_frame sp m scr w0 x1 x8 x9 x18 x19 x20 ->
    (stk psegs m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) y9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) y19 y20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WIU_RET_HGET) fc None m (seg_rom psegs)).
  Proof.
    intros until y20. intros HN0 SR ST MI FR K. unfold zu64 in HvA, Hhn. unfold U_WIU_RET_HGET in *. rewrite HN0.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    zstep. br_f Br. try clear Br. zstep. zstep. br_t Br. try clear Br.
    eapply wiu_ret; [exact ST| exact MI| exact FR| exact K].
  Qed.

  (** [wiu_store_ret]: +0x4c *hn = s3; +0x50 j exit; return s1 (shared by the hit path and the create path) *)
  Lemma wiu_store_ret : forall (Q : machine_state -> Prop) (m : word -> option byte) (s v19 : Z) (junk : word) (scr : list byte)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y10 y20 : word),
    1 <= hn -> hn mod 8 = 0 -> 0 <= v19 < 2^64 ->
    (hn + 8 <= sp - 64 \/ sp <= hn) -> (hn + 8 <= lo \/ sp <= hn) ->
    stk psegs m lo (sp + -64) -> mem_inv psegs m -> wiu_frame sp m scr w0 x1 x8 x9 x18 x19 x20 ->
    rw_cells psegs m hn [C8 junk] ->
    (forall m', munch [(hn, hn + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' hn [C8 (Z_to_bv 64 v19)] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) (Z_to_bv 64 s) y10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) (Z_to_bv 64 v19) y20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WIU_STORE) fc None m (seg_rom psegs)).
  Proof.
    intros until y20. intros HN1 HN8 VR SEP1 SEP2 ST MI FR HC K. unfold zu64 in HvA, Hhn. unfold U_WIU_STORE, wiu_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(hn, hn + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegs mx hn _ |- _ => rename H into HC1 end | idtac "noHC"];
      first [lazymatch goal with H : rw_cells psegs mx (sp + -64) _ |- _ => rename H into FR1 end | idtac "noFR"];
      first [lazymatch goal with H : stk psegs mx lo _ |- _ => rename H into ST1 end | idtac "noST"];
      first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
      first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
      first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
    end.
    eapply wiu_ret; [exact ST1| exact MI1| exact FR1|]. intros ST2. eapply K; [exact MU1| exact WM1| exact MI1| exact ST2| exact HC1].
  Qed.

  (** [wiu_hitN]: dsl_hget hit, hn a caller cell (8-aligned: the UBSan guard +0x40/+0x44 falls through): n (the frame's slot
      +8, written by dsl_hget) to *hn; return s *)
  Lemma wiu_hitN : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (s n : Z) (junk : word) (scr : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y9 y19 y20 : word),
    1 <= hn -> hn mod 8 = 0 -> 1 <= s < 2^64 -> 0 <= n < 2^64 ->
    (hn + 8 <= sp - 64 \/ sp <= hn) -> (hn + 8 <= lo \/ sp <= hn) ->
    stk psegs m lo (sp + -64) -> mem_inv psegs m -> wiu_frame sp m scr (Z_to_bv 64 n) x1 x8 x9 x18 x19 x20 ->
    rw_cells psegs m hn [C8 junk] ->
    (forall m', munch [(hn, hn + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' hn [C8 (Z_to_bv 64 n)] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) y9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) y19 y20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WIU_RET_HGET) fc None m (seg_rom psegs)).
  Proof.
    intros until y20. intros HN1 HN8 SR NR SEP1 SEP2 ST MI FR HC K. unfold zu64 in HvA, Hhn. unfold U_WIU_RET_HGET in *.
    pose proof FR as FR0. unfold wiu_frame in FR0.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    zstep. br_f Br. try clear Br. zstep. zstep. br_f Br. try clear Br.
    zstep. zstep. rewrite (land7_mod8 hn) by lia. br_f G0. try clear G0.
    zstep.
    clear FR0.
    eapply wiu_store_ret; [exact HN1| exact HN8| exact NR| exact SEP1| exact SEP2| exact ST| exact MI| exact FR| exact HC| exact K].
  Qed.

  (** [wiu_miss]: dsl_hget miss (a0 = 0): new_stream(V) (+0x34 beqz -> +0x54 mv a0,s2 ; +0x58 jal) *)
  Lemma wiu_miss : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word)
      (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegs Q
      (MS (mkR (Z_to_bv 64 U_WIU_RET_NS) (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WIU_NEW_STREAM) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WIU_RET_HGET) fc None m (seg_rom psegs)).
  Proof.
    intros. unfold zu64 in HvA, Hhn. unfold U_WIU_RET_HGET, U_WIU_RET_NS, U_WIU_NEW_STREAM in *.
    zstep. br_t Br. try clear Br. zstep. zstep. assumption.
  Qed.

  (** [wiu_nnull]: new_stream refused (a0 = 0): +0x5c beqz -> +0x114 li s1,0 ; exit: return NULL *)
  Lemma wiu_nnull : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (scr : list byte)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y8 y9 y19 y20 : word),
    stk psegs m lo (sp + -64) -> mem_inv psegs m -> wiu_frame sp m scr w0 x1 x8 x9 x18 x19 x20 ->
    (stk psegs m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) y19 y20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WIU_RET_NS) fc None m (seg_rom psegs)).
  Proof.
    intros until y20. intros ST MI FR K. unfold zu64 in HvA, Hhn. unfold U_WIU_RET_NS in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    zstep. br_t Br. try clear Br. zstep.
    eapply wiu_ret; [exact ST| exact MI| exact FR| exact K].
  Qed.

  (** [wiu_nsok]: new_stream granted q: +0x5c beqz (no) ; mv s1,a0 ; mv a0,s2 ; jal dsl_u8 (ra +0x6c) *)
  Lemma wiu_nsok : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (q : Z)
      (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    1 <= q < 2^64 ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 U_WIU_RET_U8_1) (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 q) (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_DSL_U8) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WIU_RET_NS) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros QR K. unfold zu64 in HvA, Hhn. unfold U_WIU_RET_NS, U_WIU_RET_U8_1, U_DSL_U8 in *.
    zstep. br_f Br. try clear Br. zstep. zstep. zstep. exact K.
  Qed.
End WantInfU.

(* ===================================================================== *)
(** ** the two program choices between the dsl_u8 calls                  *)
(* ===================================================================== *)
Section ChoicesU.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp vA : Z).
  Hypothesis HvA : zu64 vA.
  Hypothesis SPH : 96 <= sp /\ sp + 8 <= 2^64.

  (** [wiu_c1]: after read 1 (a0 = b): s3 := b & 7 (+0x6c); then dsl_u8(V) (ra +0x78) *)
  Lemma wiu_c1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (b : Z)
      (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= b < 256 ->
    (forall z19 : word, z19 = Z_to_bv 64 (b mod 8) ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 U_WIU_RET_U8_2) (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
                  (Z_to_bv 64 vA) z19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_DSL_U8) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WIU_RET_U8_1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RB K. unfold zu64 in HvA. unfold U_WIU_RET_U8_1, U_WIU_RET_U8_2, U_DSL_U8 in *.
    zstep. zstep. zstep.
    eapply K. byte_eq b RB.
  Qed.

  (** a branch on a CLOSED condition: compute it (         's brc) *)
  Local Ltac brc K := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
                        destruct c eqn:K; vm_compute in K; try discriminate K; clear K end.

  (** the five windowBits arms as the stepper renders s3 (k = the base byte's low 3 bits), checked over the eight k *)
  Lemma wiu_k8 : forall k, 0 <= k < 8 -> k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7.
  Proof. intros k Hk. lia. Qed.

  (** [wiu_c2]: after read 2 (a0 = b): mode := b mod 5 (+0x78 .. +0x94: mul 205, shift 10); windowBits into s3 by mode
      (+0x98 .. +0xd8: 0 -> k + 8, 1 -> -(k + 8), 2 -> k + 24, 3 -> k + 40, 4 -> 0); inflateInit2_'s four arguments
      (+0xdc .. +0xec: a2 = the version string, a3 = 112, a0 = s1, a1 = s3); [jal inflateInit2_] (ra +0xf4): the tail's entry *)
  Lemma wiu_c2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (b k q : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= b < 256 -> 0 <= k < 8 ->
    (forall w19 : word, w19 = Z_to_bv 64 (ZArmsGen.iwb_of (8 + k) (Z.to_N (b mod 5))) ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 U_WIU_RET_INIT) (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 q)
                  (Z_to_bv 64 q) w19 (Z_to_bv 64 U_WIU_VERSION) (Z_to_bv 64 112) x14 x15 x16 x17
                  (Z_to_bv 64 vA) w19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_WIU_INFLATEINIT2) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 q) (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) (Z_to_bv 64 k) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_WIU_RET_U8_2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RB KR K. unfold zu64 in HvA.
    unfold U_WIU_RET_U8_2, U_WIU_RET_INIT, U_WIU_INFLATEINIT2, U_WIU_VERSION in *.
    (* zext.b ; li 205 ; mul ; srl ; sll ; subw ; subw ; zext.b *)
    do 8 zstep.
    (* the stepper keeps the registers as a tree: find a0's term (the zext.b of the two subw) by its shape *)
    lazymatch goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
      assert (EW : Z_to_bv 64 (Z.land e 255) = Z_to_bv 64 (b mod 5)) by (byte_eq b RB); rewrite EW; clear EW
    end.
    assert (WC : b mod 5 = 0 \/ b mod 5 = 1 \/ b mod 5 = 2 \/ b mod 5 = 3 \/ b mod 5 = 4)
      by (pose proof (Z.mod_pos_bound b 5 ltac:(lia)); lia).
    destruct WC as [W | [W | [W | [W | W]]]]; rewrite W in *; cbn [Z.to_N Pos.of_succ_nat] in K.
    - (* mode 0: li ; blt (no) ; add 8 ; beqz (yes) *)
      zstep. zstep. brc Br. zstep. zstep. brc Br. do 6 zstep. eapply K.
      cbn [ZArmsGen.iwb_of N.eqb]. destruct (wiu_k8 k KR) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; apply bv_eq; vm_compute; reflexivity.
    - (* mode 1: li ; blt (no) ; add 8 ; beqz (no) ; li ; bne (no) ; neg ; j *)
      zstep. zstep. brc Br. zstep. zstep. brc Br. zstep. zstep. brc Br. zstep. zstep. do 6 zstep. eapply K.
      cbn [ZArmsGen.iwb_of N.eqb]. destruct (wiu_k8 k KR) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; apply bv_eq; vm_compute; reflexivity.
    - (* mode 2: li ; blt (yes) ; li 2 ; beq (yes) ; add 24 *)
      zstep. zstep. brc Br. zstep. zstep. brc Br. zstep. do 6 zstep. eapply K.
      cbn [ZArmsGen.iwb_of N.eqb]. destruct (wiu_k8 k KR) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; apply bv_eq; vm_compute; reflexivity.
    - (* mode 3: li ; blt (yes) ; li 2 ; beq (no) ; li 3 ; bne (no) ; add 40 ; j *)
      zstep. zstep. brc Br. zstep. zstep. brc Br. zstep. zstep. brc Br. zstep. zstep. do 6 zstep. eapply K.
      cbn [ZArmsGen.iwb_of N.eqb]. destruct (wiu_k8 k KR) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; apply bv_eq; vm_compute; reflexivity.
    - (* mode 4: li ; blt (yes) ; li 2 ; beq (no) ; li 3 ; bne (yes) ; li s3,0 ; j *)
      zstep. zstep. brc Br. zstep. zstep. brc Br. zstep. zstep. brc Br. zstep. zstep. do 6 zstep. eapply K.
      cbn [ZArmsGen.iwb_of N.eqb]. apply bv_eq; vm_compute; reflexivity.
  Qed.
End ChoicesU.
