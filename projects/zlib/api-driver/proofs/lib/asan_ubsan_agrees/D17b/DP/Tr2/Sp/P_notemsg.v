(*                        for        (claim                             ;     path D17b/DP/Tr2/Sp/P_notemsg.v): dsl.c's
   note_msg on the r2 PLAIN pin (        ,         ), retargeted from the 11-15 w2 D17b/DP/Sp/P_notemsg.v. The ONLY change:
   the import D17b.DP.Sp.PSpFrame -> D17b.DP.Tr2.PSpFrame. Lemma p_nm_seg: same name, same statement, same proof.
   r2 code check (symbol + offset): note_msg+0x0 .. +0x6c has the 11-15 shape instruction for instruction: frame 32 (ra @24,
   s0 @16, s1 @8), ld s0,48(a1) ; mv s1,a0 ; beqz s0 -> note_msg+0x50 ; [mv a0,s0 ; jal strlen ; a1 = "  msg" ; mv a4,a0 ;
   mv a0,s1 ; li a2,0 ; mv a3,s0 ; restores ; j dsl_report] | [a1 = "  msg none\n" ; mv a0,s1 ; restores ; j dsl_note].
   strlen: D17b/DP/Pf/F_strlen.strlen_spec as built by        on r2 (round l1a). *)
(*            (Part D,           ): dsl.c's note_msg(V, s) on the graded {02,13,14} PLAIN build (AddrP.f_note_msg, 112 bytes),
   the machine segment for any caller (U twin:                  ; the plain function has no alignment guard and keeps the
   message in s0, V in s1):
     prologue (32 bytes) ; s0 = s->msg ; s1 = V ;
     msg == NULL: tail jump dsl_note(V, "  msg none\n") | else strlen(msg), tail jump dsl_report(V, "  msg", 0, msg, len).
   Both exits restore ra / s0 / s1 and sp first, so the callee returns straight to note_msg's caller. Addresses only through
   AddrP. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_strlen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_NOTE_MSG : Z := AddrP.f_note_msg.
Definition P_NM_NOTE : Z := AddrP.f_dsl_note.
Definition P_NM_REPORT : Z := AddrP.f_dsl_report.
Definition A_STR_msgP : Z := AddrP.a_note_msg_1.       (** "  msg" *)
Definition A_FMT_msg_noneP : Z := AddrP.a_note_msg_2.  (** "  msg none\n" *)

Section NoteMsgP.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp lo vA pv ma : Z) (str slack : list byte).

  (** [p_nm_seg] (U_notemsg.nm_seg on P; the msg cell apart from note_msg's frame: PVSEP) *)
  Lemma p_nm_seg : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    lo + 32 <= sp -> sp <= 2^64 -> pv mod 8 = 0 -> 0 <= pv /\ pv + 56 <= 2^64 -> (pv + 56 <= sp - 32 \/ sp <= pv + 48) ->
    stk psegs m lo sp -> mem_inv psegs m -> rw_cells psegs m (pv + 48) [C8 (Z_to_bv 64 ma)] ->
    (* msg = a string: what strlen needs *)
    (ma <> 0 -> bytes_at psegs m ma (str ++ Z_to_bv 8 0 :: slack) /\ ~ In (Z_to_bv 8 0) str
                /\ ((- (ma + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))
                /\ 0 <= ma /\ ma + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo) ->
    (ma = 0 -> forall (m' : word -> option byte) (z12 : word),
       munch [(sp - 32, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       evt psegs Q
         (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 A_FMT_msg_noneP) z12 x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_NM_NOTE) fc None m' (seg_rom psegs))) ->
    (ma <> 0 -> forall (m' : word -> option byte) (t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(sp - 32, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       bytes_at psegs m' ma (str ++ Z_to_bv 8 0 :: slack) ->
       evt psegs Q
         (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 t2 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 A_STR_msgP) (Z_to_bv 64 0) (Z_to_bv 64 ma)
                  (Z_to_bv 64 (Z.of_nat (length str))) a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (Z_to_bv 64 P_NM_REPORT) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 pv) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_NOTE_MSG) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros LO SPH PV8 PVR PVSEP ST MI MC STRP K0 K1. unfold P_NOTE_MSG, P_NM_NOTE, P_NM_REPORT, A_STR_msgP, A_FMT_msg_noneP in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 32, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* addi sp,-32 ; sd ra ; sd s0 ; sd s1 *)
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep.
    (* ld s0,48(a1) ; mv s1,a0 ; beqz s0 *)
    zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegs mx (sp + -32) _ |- _ => rename H into FR1 end | idtac "noFR"];
      first [lazymatch goal with H : stk psegs mx lo _ |- _ => rename H into ST1 end | idtac "noST"];
      first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
      first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
      first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
    end.
    destruct (Z.eq_dec ma 0) as [M0|MN].
    - (* NULL: "  msg none" *)
      subst ma. br_t Br. try clear Br.
      (* auipc ; addi a1 ; mv a0,s1 ; ld ra ; ld s0 ; ld s1 ; addi sp,32 ; j dsl_note *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      release_frame FR1 ST1 sp. zstep. zstep.
      eapply K0; [reflexivity| exact MU1| exact WM1| exact MI1| exact ST1].
    - (* a string *)
      destruct (STRP MN) as (BY & NZ & PAD & MR & MHI).
      br_f Br. try clear Br.
      (* mv a0,s0 ; jal strlen *)
      zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (BY1 : bytes_at psegs mx ma (str ++ Z_to_bv 8 0 :: slack))
          by (eapply bytes_at_transport; [exact BY| exact MU1|]; rewrite length_app; cbn [length]; unfold outside; cbn; lia) end.
      eapply evt_cut.
      { eapply strlen_spec with (a0 := Z_to_bv 64 ma) (str := str) (slack := slack);
          [rewrite unsigned_lit by lia; exact BY1| exact NZ| rewrite unsigned_lit by lia; exact PAD| exact MI1]. }
      cbv beta. intros ms' PO. unfold strlen_post in PO.
      destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & MU2 & WM2 & MI2 & BY2).
      rewrite unsigned_lit in BY2 by lia.
      rewrite (ret_pc_even (addr! (AddrP.f_note_msg + 0x24))) by (cbn; lia).
      assert (FR2 : rw_cells psegs m2 (sp + -32) _) by (eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| cbn; lia]).
      assert (ST2 : stk psegs m2 lo (sp + -32)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia]).
      clear FR1 ST1.
      (* auipc ; addi a1 ; mv a4,a0 ; mv a0,s1 ; li a2,0 ; mv a3,s0 ; ld ra ; ld s0 ; ld s1 ; addi sp,32 ; j dsl_report *)
      do 9 zstep. release_frame FR2 ST2 sp. zstep. zstep.
      eapply K1; [exact MN| | eapply wmono_trans; [exact WM1| exact WM2]| exact MI2| exact ST2| exact BY2].
      eapply munch_trans; [exact MU1| eapply munch_weaken; [| exact MU2]]. unfold sub_fp; cbn [outside]; intros; lia.
  Qed.
End NoteMsgP.
