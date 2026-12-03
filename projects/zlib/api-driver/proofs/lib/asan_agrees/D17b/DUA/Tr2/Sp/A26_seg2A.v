(*                      (          , row A_A26,             ; api r2         , ASan pin         , lps         ): NEW, beside
   D17b/DUA/Tr2/Sp/A26_segA.v (        , which it does not change): arm 26's LAST machine segment as the r2 row's top
   closes it. A26_segA.a26A_end walks + 0x29f8 through the accounting to the join; the top stops at the shared rc-0
   accounting piece target_run+0x2adc (A14_accA.A_ACC0, closed by A14_accA.accA_rc0 and A_tr_closeA.arm_cnt0_evtA, as
   arm 14's top), so it needs the three instructions before it alone:
     a26A_e2 + 0x29f8 (ra of the third dsl_note): ld s6,456(s1) (the shadow base back) ; ld s4,424(s1) (the op index
             back) ; j + 0x2adc
   s8 is left as the calls left it (the second crc value): the accounting piece is entered with s8 free
   (A_tr_closeA.arm_selfQ8A); the counter piece reloads it from 520(s1). Symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A26_segA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: StepF's footprint zstep *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.

Definition A26_ACC0 : Z := (addr! (AddrA.f_target_run + 0x2adc)).   (** = A14_accA.A_ACC0, the rc-0 accounting piece *)

Section Seg26b.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base (sp = s1) and V (s10) *)

  (* mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6 *)

  (** [a26A_e2]: back from the third note: s6 := [S1 + 456] ; s4 := [S1 + 424] ; j + 0x2adc *)
  Lemma a26A_e2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (op : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S1 + 424) [C8 (wz op)] -> rng RNG (S1 + 424) 8 ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] -> rng RNG (S1 + 456) 8 ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz op) x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A26_ACC0) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A26_segA.A26_RET_N3)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros C424 R424 C456 R456 K.
    unfold A26_segA.A26_RET_N3, A26_ACC0 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x29f8))) by (cbn; lia).
    (* ld s6,456(s1) ; ld s4,424(s1) ; j + 0x2adc *)
    zstep. zstep. zstep.
    exact K.
  Qed.
End Seg26b.
