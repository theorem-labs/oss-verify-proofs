(*            (shared C5               , rules                ):                                ,                 11-15 text                                 (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_isyncExitA.v (mmap-port (               ),           ;             's marker
                                                  , unit-d's stop line): the both RE-WALK of DUA/Zi/A_isyncExitA.v.
   The both inflateSync (at its f_inflateSync entry, 556 instructions, both listing l.120795-      ; unit-d's
                                         ) has NO fake frame and a 144-byte frame that is not realigned: every exit
   joins at + 0x5fc with a1 = the result, and the epilogue is `mv a0,a1`, the 13 restores from sp + 40 .. sp + 136,
   `add sp,sp,144`, `ret` (+ 0x5fc .. + 0x638).
   The walk-internal statement [isync_exitA] is RE-STATED for the both code (OLD / NEW row to             ): no frame
   release, so no heap, no fake frame, no flag (the template's premises on F, its cells and shadow, and the Section
   hypotheses FREL / FFA are dropped), and the continuation is at the SAME memory. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.
Local Ltac showc := lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ (if ?c then _ else _) _ _ _ _) => idtac "COND:" c
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ ?pc _ _ _ _) => idtac "PC:" pc end.

(** a one-byte cell is the memory's own byte, above the image (the template's lemma, kept) *)
Lemma rw_c1_ownI : forall (m : mem) a b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= a < 2 ^ 63 ->
  m (Z_to_bv 64 a) = Some b.
Proof.
  intros m a b [[_ (B0 & B1 & B)] _] Ha.
  specialize (B 0%nat ltac:(cbn; lia)). cbn [Z.of_nat nth cells_bytes cbytes app] in B. rewrite Z.add_0_r in B.
  rewrite ref_mrd_overlay in B by (rewrite wa_unsigned by lia; lia). unfold wa in B. exact B.
Qed.

(** a cell group's bytes are the memory's own, above the image (the template's lemma, kept) *)
Lemma rw_cells_someI : forall (m : mem) A cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= A ->
  A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) <= 2 ^ 63 ->
  forall x : word, A <= bv_unsigned x < A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) -> m x <> None.
Proof.
  intros m A cs [[Hwf (B0 & B1 & B)] _] HA HT x Hx.
  rewrite cells_bytes_length in B by exact Hwf.
  specialize (B (Z.to_nat (bv_unsigned x - A)) ltac:(lia)).
  rewrite Z2Nat.id in B by lia. replace (A + (bv_unsigned x - A)) with (bv_unsigned x) in B by lia.
  rewrite ref_mrd_overlay in B by (rewrite wa_unsigned by lia; lia).
  unfold wa in B. rewrite Z_to_bv_bv_unsigned in B. rewrite B.
  apply nth_error_Some. rewrite cells_bytes_length by exact Hwf. lia.
Qed.

Section ExitA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** + 0x5fc with a1 = the result r and sp = SP - 144 (SP = the entry's sp): back at the saved ra with a0 = a1 = r,
      sp = SP and the 13 saved registers; nothing written *)
  Definition isync_exitA : Prop :=
    forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (SP r : Z)
           (v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 : word)
           (x1 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
            x31 : word),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi + 144 <= SP -> SP <= 2 ^ 47 -> SP mod 16 = 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (SP - 104) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v27; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v26; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v25; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v24; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v23; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v22; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v21; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v20; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v19; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v18;
                                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v9; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v1] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SP - 144) 144 ->
      Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR v1 (wz SP) x3 x4 x5 x6 x7 v8 v9 (wz r) (wz r) x12 x13 x14 x15 x16 x17 v18 v19 v20 v21 v22 v23 v24 v25
                 v26 v27 x28 x29 x30 x31)
            FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc v1) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz (SP - 144)) x3 x4 x5 x6 x7 x8 x9 x10 (wz r) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateSync + 0x5fc))) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  Lemma isync_exitA_ok : isync_exitA.
  Proof.
    unfold isync_exitA.
    intros RNG m FR fc Q SP r v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27
      x1 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      SPL SPH SP16 CSV RSV K.
    (* the save area in the walk kit's base + offset form *)
    replace (SP - 104) with (SP + -104) in CSV by lia.
    replace (SP - 144) with (SP + -144) by lia. replace (SP - 144) with (SP + -144) in RSV by lia.
    (* mv a0,a1 ; the 13 restores ; add sp,sp,144 ; ret *)
    zstep. do 13 zstep. zstep. zstep.
    apply evtF_done.

    exact K.
  Qed.
End ExitA.
