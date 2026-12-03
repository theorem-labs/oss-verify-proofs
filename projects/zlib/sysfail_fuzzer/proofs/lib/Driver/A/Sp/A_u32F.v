(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_flag A_u16f A_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_DSL_U32 : Z := AddrAS.f_dsl_u32.

 
Lemma u32_pc_u16 : forall v payload,
  u16_pc (set_pc v (u16_pc v payload)) payload = u32_pc v payload.
Proof.
  intros v payload. unfold u32_pc, u16_pc. rewrite u32_u16. destruct v; reflexivity.
Qed.

Lemma set_pc_twice : forall v a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros v a b. destruct v; reflexivity. Qed.

Definition dsl_u32_postA (x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x1 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (u32_val v payload)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegsAS)
    /\ munch [(vA + 16, vA + 24); (sp - 48, sp)] m m' /\ wmono psegsAS m m' /\ mem_inv psegsAS m'
    /\ VAT psegsAS m' vA (set_pc v (u32_pc v payload)) /\ u8ro psegsAS m' (mv_prog v) payload /\ stk psegsAS m' lo sp
    /\ shbase_ok psegsAS m' /\ shz0 psegsAS m' vA VSIZE /\ shz psegsAS m' (mv_prog v) (mv_prog_len v).

Section U32F.
  Context {rc : runConstT}.

  Lemma dsl_u32_specA : forall (RNG : footprint) (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) payload -> mem_inv psegsAS m -> u8_pre vA v payload ->
    stk psegsAS m lo sp -> lo + 48 <= sp -> ATOP <= lo ->
    (sp <= vA \/ vA + VSIZE <= sp - 48) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    shbase_ok psegsAS m -> shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrAS.img_hi <= vA ->
    rng RNG lo (sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    evtF psegsAS RNG (dsl_u32_postA x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA v payload lo m)
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DSL_U32) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V PB MI PRE ST LO LOA SEPV SEPP PLP SHB0 SZV SZP RV RP VIM FSTK FIMG FV FVS FP FPS.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
    pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (PB47 : mv_prog v + mv_prog_len v <= 2 ^ 47) by (unfold amem_rng, SHB in RP; lia).
    pose proof (munch_refl [(vA + 16, vA + 24); (sp - 48, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (sp - 48, sp)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    pose proof SHB0 as [GOT SHV]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR in GOT, SHV.
    pose proof (u16_pre_next vA v payload PRE) as PRE2.
    vat_open V.
    unfold A_DSL_U32.
     
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegsAS mx vA v) by (vat_close; exact V) end. clear V.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (SZV1 : shz0 psegsAS mx vA 648) by (eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV| exact MU]);
      assert (SZP1 : shz psegsAS mx (mv_prog v) (mv_prog_len v)) by (eapply shz_munch; [lia| lia| lia| exact BAND| exact SZP| exact MU]) end.
    call (dsl_u16_specA RNG (sp + -32) vA v payload lo);
      [exact V1| exact PB| exact MI| exact PRE| exact ST| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact PLP| split; [exact GOT| exact SHV]
      | exact SZV1| exact SZP1| exact RV| exact RP| exact VIM|].
    rename PC into V2. rename PC0 into PB2. rename PC1 into ST2. rename PC2 into SHB2. rename PC3 into SZV2. rename POST into SZP2.
    rename MI0 into MI.
     
    zstep. zstep. zstep.
    call (dsl_u16_specA RNG (sp + -32) vA (set_pc v (u16_pc v payload)) payload lo);
      [exact V2| exact PB2| exact MI| exact PRE2| exact ST2| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact PLP| exact SHB2
      | exact SZV2| exact SZP2| exact RV| exact RP| exact VIM|].
    rename PC into V3. rename PC0 into PB3. rename PC1 into ST3. rename PC2 into SHB3. rename PC3 into SZV3. rename POST into SZP3.
     
    zstep. zstep. zstep. zstep.
    rewrite u32_combine by lia.
     
    zstep. zstep. zstep. release_frame FR ST3 sp. zstep. zstep.
    apply evtF_done. unfold dsl_u32_postA. unfold VSIZE.
    do 9 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split; [rewrite <- (set_pc_twice v (u16_pc v payload)), <- u32_pc_u16; exact V3|].
    split; [exact PB3|]. split; [exact ST3|]. split; [exact SHB3|]. split; [exact SZV3| exact SZP3].
  Qed.
End U32F.
