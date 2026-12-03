(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_reportWA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Section RepA0.
  Context {rc : runConstT}.

  Lemma rpA_run_g0 : forall (F : bvmap 5 word) (fc : bv 32) (P : Z) (p : list byte),
      0 < P -> P + Z.of_nat (length p) + 16 <= 2 ^ 47 ->
      forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (lo sp vA W : Z) (rcw : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    stk psegsAUS m lo sp -> lo + 16 <= sp -> HIGHMEM_LO <= lo -> sp <= 2 ^ 47 ->
    mem_inv psegsAUS m -> shbase_ok psegsAUS m -> u8ro psegsAUS m P p ->
    (0 < Z.of_nat (length p) -> shz psegsAUS m P (Z.of_nat (length p))) ->
    (P + Z.of_nat (length p) <= lo \/ sp <= P) ->
    rng RNG (sp - 16) 16 -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (0 < Z.of_nat (length p) -> rng RNG P (Z.of_nat (length p))) ->
    (0 < Z.of_nat (length p) -> rng RNG (shadow_of P) (Z.of_nat (nshz P (Z.of_nat (length p))))) ->
    (forall (m' : mem) (y5 y6 y7 y16 y17 y28 y29 y30 : word),
       munch [(sp - 16, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo sp ->
       evtF psegsAUS RNG Q (MS (mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 (wz vA) (wz A_RP_FMT) (wz W) rcw (wz (Z.of_nat (length p)))
                                 (wz (DslBytes.fnv64 (map bv_unsigned p))) y16 y17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 x31)
                            F (wz AddrAUS.f_dsl_note) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz W) rcw (wz P) (wz (Z.of_nat (length p)))
                              x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_RP) fc None m (seg_rom psegsAUS)).
  Proof.
    intros F fc P p P0 PE Q RNG m lo sp vA W rcw x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      x28 x29 x30 x31 ST LO HL SPH MI SHB0 PB SZ PAP RF RIMG RP RS K.
    destruct (Nat.eq_dec (length p) 0) as [L0|L1].
    2: { exact (rpA_run_g F fc P p (Z.lt_le_incl _ _ P0) PE Q RNG m lo sp vA W rcw x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23
                  x24 x25 x26 x27 x28 x29 x30 x31 ST LO HL SPH MI SHB0 PB SZ (fun _ => P0) PAP RF RIMG (RP ltac:(lia)) (RS ltac:(lia)) K). }
    pose proof SHB0 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV.
    unfold A_RP, A_RP_FMT in *.
    destruct (stk_carve psegsAUS m lo sp 16 ST ltac:(lia)) as [ST1 [junk FRj]].
    change (Z.of_nat 16) with 16 in ST1, FRj.
    pose proof (rw_cells_split_CB psegsAUS m (sp - 16) [] 16 junk [] [8%nat; 8%nat] FRj eq_refl) as FR2.
    cbn [app mk_CB_cells] in FR2.
    assert (SPL : 0x10007fff8000 <= sp - 16) by (unfold HIGHMEM_LO in HL; lia).
    assert (PAP2 : P + (Z.of_nat (length p)) <= sp - 16 \/ sp <= P) by lia.
    pose proof (munch_refl [(sp - 16, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.

    zstep. replace (sp + -16) with (sp - 16) by lia. zstep. zstep. zstep. zstep. zstep.

    assert (TL : forall (y5 y6 y7 y11 y13 y17 y28 y29 y30 : word),
      evtF psegsAUS RNG Q (MS (mkR x1 (wz (sp - 16)) x3 x4 y5 y6 y7 x8 x9 (wz vA) y11 (wz W) y13 (wz (Z.of_nat (length p)))
                                (wz (DslBytes.fnv64 (map bv_unsigned p))) rcw y17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 x31)
                           F (wz A_RP_TAIL) fc None m0 (seg_rom psegsAUS))).
    { intros y5 y6 y7 y11 y13 y17 y28 y29 y30. unfold A_RP_TAIL.
      do 4 zstep. zstep. replace (sp - 16 + 16) with sp by lia. zstep.
      eapply K; [eassumption| eassumption| eassumption| exact ST]. }

    assert (EL : Z.of_nat (length p) = 0) by (rewrite L0; reflexivity).
    brF_t G0. try clear G0.
    zstep.
    replace (wz 1469598103934665603) with (wz (DslBytes.fnv64 (map bv_unsigned p)))
      by (destruct p; [reflexivity| discriminate]).
    apply TL.
  Qed.
End RepA0.
