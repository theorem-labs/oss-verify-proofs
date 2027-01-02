(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Set Default Proof Using "All".

Definition U_WANT_INF_U : Z := AddrUS.f_want_inf.
Definition U_WIU_RET_HGET : Z := (addr! (AddrUS.f_want_inf + 0x34)).
Definition U_WIU_STORE : Z := (addr! (AddrUS.f_want_inf + 0x4c)).
Definition U_WIU_RET_NS : Z := (addr! (AddrUS.f_want_inf + 0x5c)).
Definition U_WIU_RET_U8_1 : Z := (addr! (AddrUS.f_want_inf + 0x6c)).
Definition U_WIU_RET_U8_2 : Z := (addr! (AddrUS.f_want_inf + 0x78)).
Definition U_WIU_EXIT : Z := (addr! (AddrUS.f_want_inf + 0x118)).
Definition U_WIU_RET_INIT : Z := (addr! (AddrUS.f_want_inf + 0xf4)).
Definition U_WIU_HGET : Z := AddrUS.f_dsl_hget.
Definition U_WIU_NEW_STREAM : Z := AddrUS.f_new_stream.
Definition U_WIU_INFLATEINIT2 : Z := AddrUS.f_inflateInit2_.
Definition U_WIU_VERSION : Z := AddrUS.a_want_inf_1.

Definition wiu_frame (sp : Z) (m : word -> option byte) (scr : list byte) (w0 x1 x8 x9 x18 x19 x20 : word) : Prop :=
  rw_cells psegsUS m (sp + -64) [CB 8 scr; C8 w0; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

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

  Lemma wiu_enter : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    stk psegsUS m lo sp -> mem_inv psegsUS m ->
    (forall (m' : word -> option byte) (scr : list byte),
       munch [(sp - 64, sp)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (sp + -64) ->
       wiu_frame sp m' scr (Z_to_bv 64 0) x1 x8 x9 x18 x19 x20 ->
       evt psegsUS Q
         (MS (mkR (Z_to_bv 64 U_WIU_RET_HGET) (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) x9
                  (Z_to_bv 64 vA) (Z_to_bv 64 4) (Z_to_bv 64 (sp + -56)) x13 x14 x15 x16 x17
                  (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_WIU_HGET) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 hn) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_WANT_INF_U) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros ST MI K. unfold zu64 in HvA, Hhn. unfold U_WANT_INF_U, U_WIU_RET_HGET, U_WIU_HGET, wiu_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. carve_frame 64%nat ST. do 12 zstep.
    lazymatch goal with H : rw_cells psegsUS _ (sp + -64) _ |- _ => rename H into FR end.
    eapply K; [exact MU| exact WM| assumption| exact ST| exact FR].
  Qed.

  Lemma wiu_ret : forall (Q : machine_state -> Prop) (m : word -> option byte) (s : Z) (scr : list byte)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y8 y10 y18 y19 y20 : word),
    stk psegsUS m lo (sp + -64) -> mem_inv psegsUS m -> wiu_frame sp m scr w0 x1 x8 x9 x18 x19 x20 ->
    (stk psegsUS m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 y8 (Z_to_bv 64 s) y10 x11 x12 x13 x14 x15 x16 x17
               y18 y19 y20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WIU_EXIT) fc None m (seg_rom psegsUS)).
  Proof.
    intros until y20. intros ST MI FR K. unfold zu64 in HvA, Hhn. unfold U_WIU_EXIT, wiu_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    do 8 zstep. release_frame FR ST sp. zstep.
    apply evt_done. apply K. exact ST.
  Qed.

  Lemma wiu_hit0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (s : Z) (scr : list byte)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y9 y19 y20 : word),
    hn = 0 -> 1 <= s < 2^64 ->
    stk psegsUS m lo (sp + -64) -> mem_inv psegsUS m -> wiu_frame sp m scr w0 x1 x8 x9 x18 x19 x20 ->
    (stk psegsUS m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) y9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) y19 y20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WIU_RET_HGET) fc None m (seg_rom psegsUS)).
  Proof.
    intros until y20. intros HN0 SR ST MI FR K. unfold zu64 in HvA, Hhn. unfold U_WIU_RET_HGET in *. rewrite HN0.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    zstep. br_f Br. try clear Br. zstep. zstep. br_t Br. try clear Br.
    eapply wiu_ret; [exact ST| exact MI| exact FR| exact K].
  Qed.

  Lemma wiu_store_ret : forall (Q : machine_state -> Prop) (m : word -> option byte) (s v19 : Z) (junk : word) (scr : list byte)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y10 y20 : word),
    1 <= hn -> hn mod 8 = 0 -> 0 <= v19 < 2^64 ->
    (hn + 8 <= sp - 64 \/ sp <= hn) -> (hn + 8 <= lo \/ sp <= hn) ->
    stk psegsUS m lo (sp + -64) -> mem_inv psegsUS m -> wiu_frame sp m scr w0 x1 x8 x9 x18 x19 x20 ->
    rw_cells psegsUS m hn [C8 junk] ->
    (forall m', munch [(hn, hn + 8)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo sp ->
       rw_cells psegsUS m' hn [C8 (Z_to_bv 64 v19)] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) (Z_to_bv 64 s) y10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) (Z_to_bv 64 v19) y20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WIU_STORE) fc None m (seg_rom psegsUS)).
  Proof.
    intros until y20. intros HN1 HN8 VR SEP1 SEP2 ST MI FR HC K. unfold zu64 in HvA, Hhn. unfold U_WIU_STORE, wiu_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(hn, hn + 8)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsUS mx hn _ |- _ => rename H into HC1 end | idtac "noHC"];
      first [lazymatch goal with H : rw_cells psegsUS mx (sp + -64) _ |- _ => rename H into FR1 end | idtac "noFR"];
      first [lazymatch goal with H : stk psegsUS mx lo _ |- _ => rename H into ST1 end | idtac "noST"];
      first [lazymatch goal with H : mem_inv psegsUS mx |- _ => rename H into MI1 end | idtac "noMI"];
      first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
      first [lazymatch goal with H : wmono psegsUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
    end.
    eapply wiu_ret; [exact ST1| exact MI1| exact FR1|]. intros ST2. eapply K; [exact MU1| exact WM1| exact MI1| exact ST2| exact HC1].
  Qed.

  Lemma wiu_hitN : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (s n : Z) (junk : word) (scr : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y9 y19 y20 : word),
    1 <= hn -> hn mod 8 = 0 -> 1 <= s < 2^64 -> 0 <= n < 2^64 ->
    (hn + 8 <= sp - 64 \/ sp <= hn) -> (hn + 8 <= lo \/ sp <= hn) ->
    stk psegsUS m lo (sp + -64) -> mem_inv psegsUS m -> wiu_frame sp m scr (Z_to_bv 64 n) x1 x8 x9 x18 x19 x20 ->
    rw_cells psegsUS m hn [C8 junk] ->
    (forall m', munch [(hn, hn + 8)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo sp ->
       rw_cells psegsUS m' hn [C8 (Z_to_bv 64 n)] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) y9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) y19 y20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WIU_RET_HGET) fc None m (seg_rom psegsUS)).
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

  Lemma wiu_miss : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word)
      (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q
      (MS (mkR (Z_to_bv 64 U_WIU_RET_NS) (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WIU_NEW_STREAM) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WIU_RET_HGET) fc None m (seg_rom psegsUS)).
  Proof.
    intros. unfold zu64 in HvA, Hhn. unfold U_WIU_RET_HGET, U_WIU_RET_NS, U_WIU_NEW_STREAM in *.
    zstep. br_t Br. try clear Br. zstep. zstep. assumption.
  Qed.

  Lemma wiu_nnull : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (scr : list byte)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y8 y9 y19 y20 : word),
    stk psegsUS m lo (sp + -64) -> mem_inv psegsUS m -> wiu_frame sp m scr w0 x1 x8 x9 x18 x19 x20 ->
    (stk psegsUS m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) y19 y20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WIU_RET_NS) fc None m (seg_rom psegsUS)).
  Proof.
    intros until y20. intros ST MI FR K. unfold zu64 in HvA, Hhn. unfold U_WIU_RET_NS in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    zstep. br_t Br. try clear Br. zstep.
    eapply wiu_ret; [exact ST| exact MI| exact FR| exact K].
  Qed.

  Lemma wiu_nsok : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (q : Z)
      (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    1 <= q < 2^64 ->
    evt psegsUS Q
      (MS (mkR (Z_to_bv 64 U_WIU_RET_U8_1) (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 q) (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_DSL_U8) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WIU_RET_NS) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros QR K. unfold zu64 in HvA, Hhn. unfold U_WIU_RET_NS, U_WIU_RET_U8_1, U_DSL_U8 in *.
    zstep. br_f Br. try clear Br. zstep. zstep. zstep. exact K.
  Qed.
End WantInfU.

Section ChoicesU.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp vA : Z).
  Hypothesis HvA : zu64 vA.
  Hypothesis SPH : 96 <= sp /\ sp + 8 <= 2^64.

  Lemma wiu_c1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (b : Z)
      (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= b < 256 ->
    (forall z19 : word, z19 = Z_to_bv 64 (b mod 8) ->
       evt psegsUS Q
         (MS (mkR (Z_to_bv 64 U_WIU_RET_U8_2) (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
                  (Z_to_bv 64 vA) z19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_DSL_U8) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WIU_RET_U8_1) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RB K. unfold zu64 in HvA. unfold U_WIU_RET_U8_1, U_WIU_RET_U8_2, U_DSL_U8 in *.
    zstep. zstep. zstep.
    eapply K. byte_eq b RB.
  Qed.

  Local Ltac brc K := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
                        destruct c eqn:K; vm_compute in K; try discriminate K; clear K end.

  Lemma wiu_k8 : forall k, 0 <= k < 8 -> k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7.
  Proof. intros k Hk. lia. Qed.

  Lemma wiu_c2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (b k q : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= b < 256 -> 0 <= k < 8 ->
    (forall w19 : word, w19 = Z_to_bv 64 (ZArmsGen.iwb_of (8 + k) (Z.to_N (b mod 5))) ->
       evt psegsUS Q
         (MS (mkR (Z_to_bv 64 U_WIU_RET_INIT) (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 q)
                  (Z_to_bv 64 q) w19 (Z_to_bv 64 U_WIU_VERSION) (Z_to_bv 64 112) x14 x15 x16 x17
                  (Z_to_bv 64 vA) w19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_WIU_INFLATEINIT2) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 q) (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) (Z_to_bv 64 k) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_WIU_RET_U8_2) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RB KR K. unfold zu64 in HvA.
    unfold U_WIU_RET_U8_2, U_WIU_RET_INIT, U_WIU_INFLATEINIT2, U_WIU_VERSION in *.

    do 8 zstep.

    lazymatch goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
      assert (EW : Z_to_bv 64 (Z.land e 255) = Z_to_bv 64 (b mod 5)) by (byte_eq b RB); rewrite EW; clear EW
    end.
    assert (WC : b mod 5 = 0 \/ b mod 5 = 1 \/ b mod 5 = 2 \/ b mod 5 = 3 \/ b mod 5 = 4)
      by (pose proof (Z.mod_pos_bound b 5 ltac:(lia)); lia).
    destruct WC as [W | [W | [W | [W | W]]]]; rewrite W in *; cbn [Z.to_N Pos.of_succ_nat] in K.
    -
      zstep. zstep. brc Br. zstep. zstep. brc Br. do 6 zstep. eapply K.
      cbn [ZArmsGen.iwb_of N.eqb]. destruct (wiu_k8 k KR) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; apply bv_eq; vm_compute; reflexivity.
    -
      zstep. zstep. brc Br. zstep. zstep. brc Br. zstep. zstep. brc Br. zstep. zstep. do 6 zstep. eapply K.
      cbn [ZArmsGen.iwb_of N.eqb]. destruct (wiu_k8 k KR) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; apply bv_eq; vm_compute; reflexivity.
    -
      zstep. zstep. brc Br. zstep. zstep. brc Br. zstep. do 6 zstep. eapply K.
      cbn [ZArmsGen.iwb_of N.eqb]. destruct (wiu_k8 k KR) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; apply bv_eq; vm_compute; reflexivity.
    -
      zstep. zstep. brc Br. zstep. zstep. brc Br. zstep. zstep. brc Br. zstep. zstep. do 6 zstep. eapply K.
      cbn [ZArmsGen.iwb_of N.eqb]. destruct (wiu_k8 k KR) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; apply bv_eq; vm_compute; reflexivity.
    -
      zstep. zstep. brc Br. zstep. zstep. brc Br. zstep. zstep. brc Br. zstep. zstep. do 6 zstep. eapply K.
      cbn [ZArmsGen.iwb_of N.eqb]. apply bv_eq; vm_compute; reflexivity.
  Qed.
End ChoicesU.
