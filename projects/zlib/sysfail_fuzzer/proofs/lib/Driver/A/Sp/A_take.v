(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_flag A_u16f A_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_take.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_bounded.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_DSL_TAKE : Z := AddrAS.f_dsl_take.
Definition A_EMPTY_STR : Z := AddrAS.d___str__28.

Definition take_ptrA (v : vmc) (payload : list byte) : Z :=
  let pc1 := u16_pc v payload in
  if pc1 <? mv_frame_end v then mv_prog v + pc1 else A_EMPTY_STR.

Ltac vsh2 x c :=
  let k := eval vm_compute in (c / 8) in
  shr3_lit x c;
  replace (Z.shiftr x 3 + k + SHB) with (Z.shiftr x 3 + SHB + k) by lia.

Definition dsl_take_postA (x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA OA : Z) (v : vmc) (payload : list byte) (cap lo : Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x1 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (take_ptrA v payload)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegsAS)
    /\ munch [(vA + 16, vA + 24); (OA, OA + 8); (sp - 64, sp)] m m' /\ wmono psegsAS m m' /\ mem_inv psegsAS m'
    /\ VAT psegsAS m' vA (take_vmc v payload cap) /\ u8ro psegsAS m' (mv_prog v) payload /\ stk psegsAS m' lo sp
    /\ rw_cells psegsAS m' OA [C8 (Z_to_bv 64 (take_w v payload cap))]
    /\ shbase_ok psegsAS m' /\ shz0 psegsAS m' vA VSIZE /\ shz psegsAS m' (mv_prog v) (mv_prog_len v) /\ shz0 psegsAS m' OA 8.

Section TakeA.
  Context {rc : runConstT}.

  Lemma dsl_take_specA : forall (RNG : footprint) (sp vA OA : Z) (v : vmc) (payload : list byte) (cap lo : Z) (junk : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) payload -> mem_inv psegsAS m -> u8_pre vA v payload ->
    0 <= cap <= 2 ^ 16 ->
    rw_cells psegsAS m OA [C8 junk] -> OA mod 8 = 0 -> (OA + 8 <= vA \/ vA + VSIZE <= OA) -> (OA + 8 <= sp - 64 \/ sp <= OA) ->
    (OA + 8 <= mv_prog v \/ mv_prog v + mv_prog_len v <= OA) ->
    stk psegsAS m lo sp -> lo + 64 <= sp -> ATOP <= lo ->
    (sp <= vA \/ vA + VSIZE <= sp - 64) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    shbase_ok psegsAS m -> shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) -> shz0 psegsAS m OA 8 ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> amem_rng OA 8 -> AddrAS.img_hi <= vA -> AddrAS.img_hi <= OA ->

    rng RNG lo (sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    rng RNG OA 8 -> rng RNG (shadow_of OA) 1 ->
    evtF psegsAS RNG (dsl_take_postA x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA OA v payload cap lo m)
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 cap) (Z_to_bv 64 OA) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DSL_TAKE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V PB MI PRE CAP OC OAL OSV OSS OSP ST LO LOA SEPV SEPP PLP SHB0 SZV SZP SZO RV RP RO VIM OIM
      FSTK FIMG FV FVS FP FPS FO FOS.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
    pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ OC) as OB. cbn [cells_size csize Nat.add] in OB.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (PB47 : mv_prog v + mv_prog_len v <= 2 ^ 47) by (unfold amem_rng, SHB in RP; lia).
    assert (OB47 : OA + 8 <= 2 ^ 47) by (unfold amem_rng, SHB in RO; lia).
    pose proof (munch_refl [(vA + 16, vA + 24); (OA, OA + 8); (sp - 64, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (OA, OA + 8); (sp - 64, sp)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    assert (N1 : nshz OA 8 = 1%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((OA + 8 - 1) / 8 - OA / 8 + 1) with 1 by (Z.div_mod_to_equations; lia). reflexivity. }
    pose proof SHB0 as [GOT SHV]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR in GOT, SHV.

    assert (FVS' : rng RNG (Z.shiftr vA 3 + SHB) 81) by (rewrite N81 in FVS; unfold shadow_of in FVS; exact FVS).
    assert (FOS' : rng RNG (Z.shiftr OA 3 + SHB) 1) by (unfold shadow_of in FOS; exact FOS).
    vat_open V.
    unfold A_DSL_TAKE.

    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegsAS mx vA v) by (vat_close; exact V) end. clear V.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (SZV1 : shz0 psegsAS mx vA 648) by (eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV| exact MU]);
      assert (SZP1 : shz psegsAS mx (mv_prog v) (mv_prog_len v)) by (eapply shz_munch; [lia| lia| lia| exact BAND| exact SZP| exact MU]) end.
    call (dsl_u16_specA RNG (sp + -48) vA v payload lo);
      [exact V1| exact PB| exact MI| exact PRE| exact ST| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact PLP| split; [exact GOT| exact SHV]
      | exact SZV1| exact SZP1| exact RV| exact RP| exact VIM|].
    rename PC into V2. rename PC0 into PB2. rename PC1 into ST2. rename PC2 into SHB2. rename PC3 into SZV2. rename POST into SZP2.
    rename MI0 into MI.
    pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) PCFE) as [RU PU].
    change (fst (u16_fun (mv_frame_end v) payload (mv_pc v))) with (u16_val v payload) in RU.
    change (snd (u16_fun (mv_frame_end v) payload (mv_pc v))) with (u16_pc v payload) in PU.
    unfold shz0, VSIZE in SZV2. rewrite N81 in SZV2. unfold shadow_of in SZV2.
    vat_open V2.

    zstep. zstep. zstep. vsh2 vA 16. shz_rd SZV2 2. zstep. zstep. if_false.
    zstep. zstep. zstep. vsh2 vA 32. shz_rd SZV2 4. zstep. zstep. if_false.

    zstep. zstep. zstep.
    destruct (Z.ltb_spec (u16_pc v payload) (mv_frame_end v)) as [LT|GE].
    -
      brF_f K1. clear K1.

      zstep. zstep. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_bounded.v_remuw_small by lia.
      pose proof (Z.mod_pos_bound (u16_val v payload) (cap + 1) ltac:(lia)) as WB.

      zstep. zstep.
      remember (Z.min ((u16_val v payload) mod (cap + 1)) (mv_frame_end v - u16_pc v payload)) as w eqn:Ew.
      assert (Hw : 0 <= w /\ u16_pc v payload + w <= mv_frame_end v /\ w <= cap) by (subst w; lia).
      assert (TW : take_w v payload cap = w).
      { unfold take_w. replace (u16_pc v payload <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT).
        exact (eq_sym Ew). }
      assert (TP : take_ptrA v payload = mv_prog v + u16_pc v payload).
      { unfold take_ptrA. replace (u16_pc v payload <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT). reflexivity. }
      assert (TV : take_vmc v payload cap = set_pc v (u16_pc v payload + w)) by (unfold take_vmc; rewrite TW; reflexivity).
      destruct (Z.ltb_spec (mv_frame_end v - u16_pc v payload) ((u16_val v payload) mod (cap + 1))) as [AW|WA].
      all: [> brF_t K4; clear K4; replace (Z_to_bv 64 (mv_frame_end v - u16_pc v payload)) with (Z_to_bv 64 w) by (f_equal; lia)
           | brF_f K4; clear K4; zstep; replace (Z_to_bv 64 ((u16_val v payload) mod (cap + 1))) with (Z_to_bv 64 w) by (f_equal; lia) ].

      all: zstep; zstep; shz_rd SZV2 0; fix0; zstep; zstep; if_false.
      all: shz_rd SZV2 2; zstep; zstep; if_false.

      all: zstep. all: zstep. all: zstep. 1: zstep. 2: zstep. all: zstep.

      all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
             assert (SZOc : u8ro psegsAS mc (Z.shiftr OA 3 + SHB) (repeat (Z_to_bv 8 0) 1))
               by (pose proof (shz0_munch psegsAS _ m mc OA 8 ltac:(lia) ltac:(lia) ltac:(lia) BAND SZO MU) as H;
                   unfold shz0 in H; rewrite N1 in H; unfold shadow_of in H; exact H) end.
      all: zstep; zstep; shz_rd SZOc 0; fix0; zstep; zstep; if_false.
      1: zstep. 2: zstep.

      all: zstep; zstep; zstep; zstep; zstep; release_frame FR ST2 sp; zstep; zstep.
      all: apply evtF_done; unfold dsl_take_postA; rewrite TP, TV, TW; unfold VSIZE.
      all: do 9 eexists; split; [reflexivity|].
      all: split; [exact MU|]; split; [exact WM|]; split; [exact MI|].
      all: split; [vat_close; replace (u16_pc v payload + w) with (w + u16_pc v payload) by lia; exact V2|].
      all: split; [exact PB2|]; split; [exact ST2|]; split; [exact OC|].
      all: split; [split; [exact GOT| exact SHV]|].
      all: split; [eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV| exact MU]|].
      all: split; [eapply shz_munch; [lia| lia| lia| exact BAND| exact SZP| exact MU]|].
      all: eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZO| exact MU].
    -
      brF_t K1. clear K1.
      zstep. zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        assert (SZOc : u8ro psegsAS mc (Z.shiftr OA 3 + SHB) (repeat (Z_to_bv 8 0) 1))
          by (pose proof (shz0_munch psegsAS _ m mc OA 8 ltac:(lia) ltac:(lia) ltac:(lia) BAND SZO MU) as H;
              unfold shz0 in H; rewrite N1 in H; unfold shadow_of in H; exact H) end.
      zstep. zstep. shz_rd SZOc 0. fix0. zstep. zstep. if_false.
      zstep.
      zstep. zstep. zstep. zstep. zstep. release_frame FR ST2 sp. zstep. zstep.
      assert (TW0 : take_w v payload cap = 0)
        by (unfold take_w; replace (u16_pc v payload <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE); reflexivity).
      assert (TP0 : take_ptrA v payload = A_EMPTY_STR)
        by (unfold take_ptrA; replace (u16_pc v payload <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE); reflexivity).
      apply evtF_done. unfold dsl_take_postA. rewrite TP0. unfold take_vmc. rewrite TW0, Z.add_0_r. unfold VSIZE.
      do 9 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      split; [vat_close; exact V2|].
      split; [exact PB2|]. split; [exact ST2|]. split; [exact OC|].
      split; [split; [exact GOT| exact SHV]|].
      split; [eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV| exact MU]|].
      split; [eapply shz_munch; [lia| lia| lia| exact BAND| exact SZP| exact MU]|].
      eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZO| exact MU].
  Qed.
End TakeA.
