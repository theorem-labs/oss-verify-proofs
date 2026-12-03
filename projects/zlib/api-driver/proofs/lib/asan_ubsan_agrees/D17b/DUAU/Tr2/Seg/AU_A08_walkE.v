(*                      (             ): the MACHINE WALK of AU arm 8, part E (ADDITIVE; parts A .. D placed in l0bu
   unchanged): au8_exE = part C's au8_ex with the take's word kept on the fe = 0 path. au8_ex's continuation for fe = 0
   gives the parked h+32 at SB+360 but not the word at SB+528, which that path does not store (`sd zero,528(s1)` runs only
   for fe <> 0) while the step's write set covers both scratch words; the arm's exit needs it back (pscratchA's SCR4 run).
   Same instructions, same proof; the stepper carries the untouched SB+528 cell across the SB+360 store.
     au8_exE  +0x31a0  a1 := h+32 parked at SB+360 ; fe = 0 -> +0x3230 (SB+528 kept) ; n := 0 (SB+528) ; dsl_take(V, 256, SB+528)
   Symbol + offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require Import AU_A08_walkA AU_A08_walkB AU_A08_walkC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Section SegE.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).

  (** [au8_exE] +0x31a0 (a0 = fe): add a1,s6,32 ; sd a1,360(s1) ; beqz a0 -> +0x3230 ; sd zero,528(s1) ; li a1,256 ;
      add a2,s1,528 ; mv a0,s10 ; jal dsl_take (part C's au8_ex; the fe = 0 continuation also gets SB+528's word) *)
  Lemma au8_exE : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V h fe : Z) (w360 w528 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 < h -> h + 80 <= 2^64 -> 0 <= fe < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 360) [C8 w360] -> LibA.ExecF.rng RNG (SB + 360) 8 ->
    rw_cells psegs m (SB + 528) [C8 w528] -> LibA.ExecF.rng RNG (SB + 528) 8 ->
    (fe = 0 -> forall m', munch [(SB + 360, SB + 368); (SB + 528, SB + 536)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 360) [C8 (wz (h + 32))] -> rw_cells psegs m' (SB + 528) [C8 w528] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz 0) (wz (h + 32)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                            F (wz P8_NMF) fc None m' (seg_rom psegs))) ->
    (fe <> 0 -> forall m', munch [(SB + 360, SB + 368); (SB + 528, SB + 536)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 360) [C8 (wz (h + 32))] -> rw_cells psegs m' (SB + 528) [C8 (wz 0)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_TK) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) (wz 256) (wz (SB + 528)) x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_take) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz fe) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz h) x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P8_RET_F3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB H0 HB FR MI C360 R360 C528 R528 K0 K1. unfold P8_RET_F3, P8_NMF, P8_RET_TK in *.
    (* ONE munch over both slots: zstep checks every store against every munch hypothesis in context *)
    pose proof (munch_refl [(SB + 360, SB + 368); (SB + 528, SB + 536)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* add a1,s6,32 ; sd a1,360(s1) ; beqz a0 *)
    zstep. first [ zstep | au8_probe 40 ]. zstep.
    destruct (Z.eq_dec fe 0) as [F0|F1].
    - subst fe. brF_t B. try clear B. first [ eapply K0; [reflexivity| eassumption ..] | au8_probe 41 ].
    - brF_f B. try clear B.
      (* sd zero,528(s1) ; li a1,256 ; add a2,s1,528 ; mv a0,s10 ; jal dsl_take *)
      first [ zstep | au8_probe 42 ]. do 4 zstep.
      first [ eapply K1; [exact F1| eassumption ..] | au8_probe 43 ].
  Qed.
End SegE.
