(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import NoteKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_serbytes. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_seru32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serBytesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serbytesF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serbytesFW. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serU32A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Definition A_U32_SMRET : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_ser_u32 + 0x60)).
Definition A_U32_REL : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_ser_u32 + 0x130)).
Definition u32_saves (x1 x8 x9 x18 x19 x20 x21 x22 : word) : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell :=
  [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x22; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x21; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x20; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x1].
Definition u32_shpat : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell := map (fun x => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 x)) [-15; -15; -15; -15; 4; -13; -13; -13].
Lemma u32_entW_out : forall L lo SP0 SPF x, 0 <= lo -> lo + 4096 <= SPF -> SPF + 96 <= SP0 -> SP0 <= 2^47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnv_entW L lo SP0) x ->
  ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L ++
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out SPF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK) x
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside [(SP0 + -96, SP0)] x.
Proof.
  intros L lo SP0 SPF x L0 LS FS SH O. unfold vnv_entW in O. cbn [outside] in O. destruct O as (O1 & O2 & O3 & O4 & _).
  split; [| cbn [outside]; split; [lia| exact I]].
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK.
  assert (S1 : shadow_of lo <= shadow_of (SPF - 4096)) by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
  assert (S2 : shadow_of (SPF - 4096) + Z.of_nat (nshz (SPF - 4096) 4096) <= shadow_of SP0).
  { rewrite ShzArithA.nshz_val by lia. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    Z.div_mod_to_equations. lia. }
  intros [H|[H|[H|[H|[]]]]]; cbn [fst snd] in H; lia.
Qed.
Section U32Shz.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Lemma u32_shz0_back : forall L (m m0 m' : word -> option byte) lo SP0 SPF W,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= lo -> lo + W <= SP0 -> SP0 - W + 4096 < SPF -> (SP0 - W) mod 32 = 0 -> SP0 mod 16 = 0 -> SPF mod 32 = 0 ->
    SPF + 96 <= SP0 -> SP0 <= 2^47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m SP0 W -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(SP0 + -96, SP0)] m m0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L ++
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out SPF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK) m0 m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' SPF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' SP0 W.
  Proof.
    intros L m m0 m' lo SP0 SPF W LOA LOW WS W32 SP16 SF32 SFB SPH FKR SZ MU AGO SZ'.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK in *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in FKR.
    assert (PIECE : forall P len, SP0 - W <= P -> P + len <= SP0 -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len ->
                      (P + len <= SPF - 4096 \/ SPF <= P) ->
                      shz0 psegsAUS m P len -> shz0 psegsAUS m' P len).
    { intros P len P1 P2 P8 L8 L0 PS H. unfold shz0, u8ro in *.
      eapply bytes_at_agree; [eapply bytes_at_munch; [exact H| exact MU|] | exact AGO |].
      - intros i Hi. rewrite repeat_length in Hi. cbn [outside]. split; [|exact I].
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by (Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
      - intros i Hi. rewrite repeat_length in Hi.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ.
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by (Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8 in *.
        intros [H1|[H1|[H1|[H1|[]]]]]; cbn [fst snd] in H1; Z.div_mod_to_equations; lia. }
    assert (A1 : shz0 psegsAUS m' (SP0 - W) (SPF - 4096 - (SP0 - W))).
    { apply PIECE; try (solve [lia | Z.div_mod_to_equations; lia]).
      apply (shz0_sub psegsAUS m (SP0 - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
    assert (A3 : shz0 psegsAUS m' SPF (SP0 - SPF)).
    { apply PIECE; try (solve [lia | Z.div_mod_to_equations; lia]).
      apply (shz0_sub psegsAUS m (SP0 - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
    replace (SPF - 4096) with (SP0 - W + (SPF - 4096 - (SP0 - W))) in SZ' by lia.
    pose proof (shz0_app psegsAUS m' (SP0 - W) (SPF - 4096 - (SP0 - W)) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) A1 SZ') as A12.
    replace SPF with (SP0 - W + (SPF - 4096 - (SP0 - W) + 4096)) in A3 at 1 by lia.
    pose proof (shz0_app psegsAUS m' (SP0 - W) (SPF - 4096 - (SP0 - W) + 4096) (SP0 - SPF) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) A12 A3) as A123.
    replace (SPF - 4096 - (SP0 - W) + 4096 + (SP0 - SPF)) with W in A123 by lia. exact A123.
  Qed.
End U32Shz.
Section U32EntA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Lemma u32_entryA : forall (Q : machine_state -> Prop) (m : word -> option byte) L RNG st LB (SP0 SPF lo W : Z)
      (x1 x3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= lo -> lo + W <= SP0 -> 8320 <= W -> (SP0 - W) mod 32 = 0 -> SP0 <= 2^47 -> SP0 mod 16 = 0 ->
    SPF mod 32 = 0 -> SP0 - 112 <= SPF <= SP0 - 96 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo SP0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.uar_on OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.A_UAR)] ->
    AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
    SP0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m SP0 W ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L LB 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG ->
    (forall (m' : word -> option byte) (F0 : Z) (jg : list byte) (j0 j1 j2 : word) (jk : list byte)
            (y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 y28 y29 y30 y31 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnv_entW L lo SP0) m m' -> (forall x, m x <> None -> m' x <> None) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep LB m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo SPF ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.uar_on OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.A_UAR)] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' SP0 W ->
       0 < F0 -> F0 mod 64 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk F0 (F0 + 64) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L <= F0 ->
       F0 + 64 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ ->
       AHEAPa L RNG st (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) F0
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0) :: LB) m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' F0 64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.shw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' F0 64 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' F0 [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 j0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 j1; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 j2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 32 jk;
                             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F0))] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (SP0 + -96) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 0)] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (SP0 + -88) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 24 jg] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (SP0 + -64) (u32_saves x1 x8 x9 x18 x19 x20 x21 x22) ->
       Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) y5 y6 y7 (Z_to_bv 64 SP0) (Z_to_bv 64 SPF)
                  (Z_to_bv 64 F0) y11 y12 y13 y14 y15 y16 y17 x18 x11 x10 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) x22 x23 x24 x25 x26 x27
                  y28 y29 y30 y31)
             FRG (Z_to_bv 64 A_U32_SMRET) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 SP0) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serU32A.A_DSL_SER_U32) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    intros until fc. intros LOI LOA LOW W0 W32 SPH SP16 SF32 SFB ST MI SHB0 UAR0 UGOT HA LK FKR HTOP SZ SMF RSTK RIMG RFK K.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof ST as ST0.
    pose proof SHB0 as [GOT SHV]. pose proof UAR0 as UAR.
    unfold uar_on in UAR. unfold A_SHGOT, A_SHVAR, RtCellsA.A_UARGOT, A_UAR in GOT, SHV, UAR, UGOT.
    assert (LO0 : 0 <= lo) by lia.
    unfold A_serU32A.A_DSL_SER_U32, A_U32_SMRET in *.
    pose proof (munch_refl [(SP0 - 96, SP0)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    zstep. carve_frame 96%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. if_false. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => rename mc into mst end.
    assert (HA1 : AHEAPa L RNG st LB mst).
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI L RNG st LB m mst [(SP0 - 96, SP0)] HA _ WM _).
      - replace (SP0 - 96) with (SP0 + -96) by lia. exact MU.
      - constructor; [|constructor]. cbn [fst snd]. left. left. split; lia. }
    assert (ULD : Z.land (SP0 + -96) 18446744073709551584 = SPF).
    { rewrite land_m32 by lia. clear - SP16 SF32 SFB. Z.div_mod_to_equations. lia. }
    rewrite ULD in *.
    replace (SP0 + -96 + 96) with SP0 in * by lia.
    eapply evtF_cut.
    { eapply (HSM0 L RNG st LB mst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRG fc 64 lo);
        rewrite ?unsigned_lit by lia; try reflexivity.
      - left; reflexivity.
      - exact HA1.
      - exact UAR.
      - split; [exact GOT| exact SHV].
      - exact MI.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK. lia.
      - lia.
      - unfold stk_shz0 in *. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK.
        assert (W1 : shz0 psegsAUS m (SPF - 4096) 4096).
        { apply (shz0_sub psegsAUS m (SP0 - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
        unfold shz0, u8ro in *. eapply bytes_at_munch; [exact W1| exact MU|].
        intros i Hi. rewrite repeat_length in Hi. cbn [outside]. split; [|exact I].
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by (Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
      - intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK in Hx.
        pose proof ST as (_ & _ & STa).
        destruct (STa (bv_unsigned x) ltac:(lia)) as (_ & b & Hb).
        unfold wa in Hb. rewrite (Z_to_bv_bv_unsigned x) in Hb.
        rewrite ref_mrd_overlay in Hb by lia.
        rewrite Hb. discriminate.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize. cbn. lia.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK. lia.
      - exact RSTK.
      - exact RIMG.
      - exact RFK.
      - exact SMF. }
    intros ms' POST.
    destruct POST as (F0 & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & EMS
                      & AGO & FKK & GR & SZ' & MI' & FP & F64 & ABK & FIN1 & FIN2 & HA' & SZF & SWF & (j0 & j1 & j2 & jk & FRC)).
    subst ms'.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs)
      with (seg_rom psegsAUS).
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite ?unsigned_lit in AGO, SZ' by lia.
    assert (DJ : forall x, (0 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi \/ SP0 + -96 <= x < SP0) ->
              ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L ++
                   stk_out SPF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK) x).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI L RNG st LB mst HA1)
        as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
      intros x Hx.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
      unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in AF1.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      intros [H|[H|[H|[H|[]]]]]; Z.div_mod_to_equations; lia. }
    eapply rw_cells_agree in FR; [| exact AGO| intros x Hx; apply DJ; right; cbn in Hx; lia].
    eapply rw_cells_agree in GOT; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in SHV; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in UAR; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in UGOT; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    assert (ST' : stk psegsAUS m' lo (SP0 + -96)).
    { destruct ST as (S0 & S1 & S2). split; [exact S0|]. split; [exact S1|]. intros a Ha.
      destruct (S2 a Ha) as (_ & b & Hb). rewrite ref_mrd_overlay in Hb by (rewrite wa_unsigned by lia; lia).
      assert (NN : m' (wa a) <> None) by (apply GR; rewrite Hb; discriminate).
      split.
      - unfold wview. destruct (m' (wa a)) eqn:E; [discriminate| contradiction].
      - rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
        destruct (m' (wa a)) as [b'|] eqn:E; [eauto| contradiction]. }
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in MI', SZ', SZF, SWF, FRC.
    assert (GRm : forall x, m x <> None -> m' x <> None).
    { intros x Hx. destruct (NoteKitA.outside_decA [(SP0 + -96, SP0)] (bv_unsigned x)) as [O|(l & h & IN & R)].
      - apply GR. rewrite (MU x O); exact Hx.
      - cbn in IN. destruct IN as [E|[]]. injection E as <- <-.
        lazymatch goal with C : rw_cells psegsAUS m' (SP0 + -96) _ |- _ =>
          eapply (NoteKitA.cells_someA m' (SP0 + -96)); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end. }
    lazymatch type of FR with rw_cells _ _ _ (?c0 :: ?c1 :: ?rest) =>
      change (rw_cells psegsAUS m' (SP0 + -96) ([c0] ++ [c1] ++ rest)) in FR end.
    apply rw_cells_app in FR. destruct FR as [FR0 FR12]. apply rw_cells_app in FR12. destruct FR12 as [FR1 FR2].
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FR1, FR2.
    assert (STF : stk psegsAUS m' lo SPF).
    { destruct (stk_split psegsAUS m' lo SPF (SP0 + -96) ST' ltac:(lia)) as [S1 _]. exact S1. }
    apply evtF_done. eapply K.
    - intros x Hx. destruct (u32_entW_out L lo SP0 SPF (bv_unsigned x) LO0 ltac:(lia) ltac:(lia) SPH Hx) as (NI & O).
      rewrite (AGO x NI). apply MU. exact O.
    - exact GRm.
    - intros a Ha HB. rewrite (FKK a Ha HB). apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I].
      destruct HB as [(b & Hb & R)|(a' & (cls & A' & n' & Hb & R) & ->)].
      + pose proof (LK b Hb) as AB.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in AB. lia.
      + pose proof (LK _ Hb) as AB. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
                                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in AB.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in AB.
        unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    - exact MI'.
    - exact STF.
    - split; [exact GOT| exact SHV].
    - exact UAR.
    - exact UGOT.
    - eapply (u32_shz0_back L m mst m' lo SP0 SPF W); try eassumption; try lia.
    - exact FP.
    - exact F64.
    - exact ABK.
    - exact FIN1.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize in FIN2. exact FIN2.
    - exact HA'.
    - exact SZF.
    - exact SWF.
    - exact FRC.
    - exact FR0.
    - replace (SP0 + -88) with (SP0 + -96 + 8) by lia. exact FR1.
    - replace (SP0 + -64) with (SP0 + -96 + 8 + 24) by lia. exact FR2.
  Qed.
End U32EntA.
Section U32RelA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPa.
  Lemma u32_relA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) L st LB (m : word -> option byte)
      (SP0 F0 : Z) (hdr : word) (fv b0 b1 b2 b3 b4 b5 b6 b7 : byte)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (y1 y2 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    let FL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F0 in
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= F0 -> F0 mod 64 = 0 -> F0 + 64 <= SP0 - 96 ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F0 + 8 <= F0 \/ F0 + 64 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F0) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F0 + 8 <= SP0 - 96 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= FL -> FL + 1 <= SP0 - 96 -> (FL + 1 <= F0 \/ F0 + 64 <= FL) ->
    (FL + 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F0 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F0 + 8 <= FL) -> SP0 <= 2 ^ 47 ->
    AHEAPa L RNG st (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) F0
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0) :: LB) m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m F0 [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 hdr] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (F0 + 56) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 FL)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m FL [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 fv] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F0) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 b0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 b1; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 b2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 b3; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 b4; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 b5; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 b6; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 b7] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (SP0 + -64) (u32_saves x1 x8 x9 x18 x19 x20 x21 x22) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG F0 64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F0) 8 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FL 1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (SP0 - 96) 96 ->
    (forall (m' : word -> option byte) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(F0, F0 + 8); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F0 + 8); (FL, FL + 1)] m m' ->
       (forall x, m x <> None -> m' x <> None) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> AHEAPa L RNG st LB m' ->
       Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 SP0) x3 x4 t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
             FR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 y2 x3 x4 y5 y6 y7 (Z_to_bv 64 SP0) y9 y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 F0) y19 y20 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F0)) (Z_to_bv 64 F0) x23 x24 x25 x26 x27
               y28 y29 y30 y31)
          FR (Z_to_bv 64 A_U32_REL) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    intros Q RNG L st LB m SP0 F0 hdr fv b0 b1 b2 b3 b4 b5 b6 b7 x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           y1 y2 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y28 y29 y30 y31 FR fc FL
           FI F64 FBS SHS SHI SHL FLI FLS FLF FLSH SPH HP HDR TAIL FLC SHC SAV MI RFR RFS RFL RSV K.
    unfold A_U32_REL, u32_saves in *.
    remember (shadow_of F0) as SHF eqn:HSHF.
    pose proof (munch_refl [(F0, F0 + 8); (SHF, SHF + 8); (FL, FL + 1)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    assert (NZ : bv_eqb (Z_to_bv 64 F0) (Z_to_bv 64 0) = false).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.bv_eqb_neq. intro E.
      apply (f_equal bv_unsigned) in E. rewrite !wa_unsigned in E; lia. }
    zstep.
    replace (Z_to_bv 64 (-8)) with (Z_to_bv 64 18446744073709551608) by (apply Z_to_bv_eqm; reflexivity).
    zstep.
    zstep. zstep. zstep. zstep. brF_f Br. try clear Br. zstep.
    replace (Z_to_bv 64 (-11)) with (Z_to_bv 64 18446744073709551605) by (apply Z_to_bv_eqm; reflexivity).
    do 8 zstep.
    zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evtF_done.
    subst SHF.
    replace (SP0 + -96 + 96) with SP0 in * by lia.
    lazymatch goal with MUF : munch [(F0, F0 + 8); _; (FL, FL + 1)] m ?mf |- _ =>
      assert (GRf : forall x, m x <> None -> mf x <> None);
      [ intros x Hx; destruct (NoteKitA.outside_decA [(F0, F0 + 8); (shadow_of F0, shadow_of F0 + 8); (FL, FL + 1)]
                                 (bv_unsigned x)) as [O|(l & h & IN & R)];
        [ rewrite (MUF x O); exact Hx
        | cbn in IN; destruct IN as [E|[E|[E|[]]]]; injection E as <- <-;
          [ lazymatch goal with C : rw_cells psegsAUS mf F0 _ |- _ =>
              eapply (NoteKitA.cells_someA mf F0); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end
          | lazymatch goal with C : rw_cells psegsAUS mf (shadow_of F0) _ |- _ =>
              eapply (NoteKitA.cells_someA mf (shadow_of F0)); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end
          | lazymatch goal with C : rw_cells psegsAUS mf FL _ |- _ =>
              eapply (NoteKitA.cells_someA mf FL); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end ] ] |];
      assert (FLV : mf (Z_to_bv 64 FL) = Some (Z_to_bv 8 0));
      [ lazymatch goal with C : rw_cells psegsAUS mf FL [C1 ?v] |- _ =>
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.rw_cells_bytes_at _ _ _ _ C) as (_ & _ & HB) end;
        specialize (HB 0%nat ltac:(cbn; lia)); cbn in HB; rewrite Z.add_0_r in HB;
        rewrite ref_mrd_overlay in HB by (rewrite Mem.wa_unsigned by lia; lia); exact HB |];
      eapply (K mf); [exact MUF| exact GRf| assumption|];
      eapply FREL; [exact HP| | exact GRf| exact FLV];
      intros x Hx; apply MUF; cbn [outside]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize in Hx;
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges] in Hx; change (2 ^ (6 + 0) / 8) with 8 in Hx; repeat split; try exact I; subst FL; lia
    end.
  Qed.
End U32RelA.
Lemma cb4_c1x4F : forall (m : word -> option byte) A (j : list byte) rest,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m A (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 4 j :: rest) ->
  exists b0 b1 b2 b3 : byte, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m A (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 b0 :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 b1 :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 b2 :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 b3 :: rest).
Proof.
  intros m A j rest H. pose proof H as [[[WJ WR] _] _]. cbn [cell_wf] in WJ.
  destruct j as [|b0 [|b1 [|b2 [|b3 [|b4 j]]]]]; cbn [length] in WJ; try discriminate WJ.
  exists b0, b1, b2, b3.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.rw_cells_recast; [exact H| | reflexivity| reflexivity].
  cbn [cells_wf cell_wf]. repeat split; exact WR.
Qed.
Lemma u32_buf_shadow : forall F0, 0 < F0 -> F0 mod 64 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (F0 + 32) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F0 + 4.
Proof.
  intros F0 F0P F64. unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.
Lemma u32_buf_nshz : forall F0, 0 < F0 -> F0 mod 64 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (F0 + 32) 4 = 1%nat.
Proof.
  intros F0 F0P F64. unfold nshz.
  replace (Z.shiftr (F0 + 32 + 4 - 1) 3 - Z.shiftr (F0 + 32) 3 + 1) with 1; [reflexivity|].
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.
Lemma u32_buf_shz : forall (m : word -> option byte) (F0 : Z),
  0 < F0 -> F0 mod 64 = 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F0 + 4) [Z_to_bv 8 4] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (F0 + 32) 4.
Proof.
  intros m F0 F0P F64 H. exists 4. split.
  - right. split; [lia|]. clear - F64. Z.div_mod_to_equations. lia.
  - unfold shz_bytes. rewrite (u32_buf_nshz F0 F0P F64), (u32_buf_shadow F0 F0P F64).
    cbn [Nat.pred repeat app]. exact H.
Qed.
Section U32MidA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Local Ltac sbF_fix :=
    lazymatch goal with
    | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS _ _ _ _ _ (write_to_mem _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 ?w)) _) =>
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 w) with [Z_to_bv 8 (bv_unsigned w)]; mem_after_store
    end.
  Lemma u32_midA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : word -> option byte)
      (SP0 SPF F0 S v lo : Z) (acc : list Z) (tr : Z) (j0 j1 j2 FLW : word) (jk jq : list byte)
      (y1 x3 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 x18 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    0 < F0 -> F0 mod 64 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk F0 (F0 + 64) ->
    F0 + 64 <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= lo -> lo + 16 <= SPF -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= SPF -> SP0 <= 2^47 -> SPF mod 32 = 0 ->
    SP0 - 112 <= SPF <= SP0 - 96 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m F0 64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.shw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m F0 64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m F0 [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 j0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 j1; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 j2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 32 jk; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 FLW] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (SPF + 24) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 jq] ->
    S mod 8 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= S -> S + 20 <= 2^47 -> SP0 <= S ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength acc <= 4194304 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) (repeat (Z_to_bv 8 0) 3) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv64 acc)); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength acc)); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 tr)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo SPF -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG F0 64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F0) 8 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (SPF + 24) 8 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (SPF - lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 20 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) 3 ->
    (forall (m' : word -> option byte) (hdr : word) (b0 b1 b2 b3 b4 b5 b6 b7 : byte)
            (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(SPF + 24, SPF + 32); (F0, F0 + 56); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F0 + 8); (S, S + 20); (SPF - 16, SPF)] m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo SPF -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) (repeat (Z_to_bv 8 0) 3) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serBytesA.ser_cellsA m' S acc tr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.ser_u32 v) 4 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' F0 [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 hdr] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (F0 + 56) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 FLW] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F0) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 b0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 b1; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 b2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 b3; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 b4; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 b5; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 b6; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 b7] ->
       Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR z1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) z5 z6 z7 (Z_to_bv 64 SP0) (Z_to_bv 64 SPF)
                  z10 z11 z12 z13 z14 z15 z16 z17
                  (Z_to_bv 64 F0) (Z_to_bv 64 v) (Z_to_bv 64 S) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F0)) (Z_to_bv 64 F0)
                  x23 x24 x25 x26 x27 z28 z29 z30 z31)
             FRG (Z_to_bv 64 A_U32_REL) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) y5 y6 y7 (Z_to_bv 64 SP0) (Z_to_bv 64 SPF)
               (Z_to_bv 64 F0) y11 y12 y13 y14 y15 y16 y17 x18 (Z_to_bv 64 v) (Z_to_bv 64 S) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
               x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          FRG (Z_to_bv 64 A_U32_SMRET) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    intros until fc.
    intros F0P F64 ABK FLO LOA LO16 SPA SPH SF32 SFB SZF SWF FRC SLC S8 SH S47 SPS ACL SZS SC ST MI SHB0
           RIMG RFR RFS RSL RSTK RS RQS K.
    unfold A_U32_SMRET, A_U32_REL in *.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu.
    pose proof SHB0 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV. clear SHB0.
    assert (RB1 : rng RNG (F0 + 32) 4)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RFR| lia| lia]).
    assert (RB2 : rng RNG (shadow_of (F0 + 32)) (Z.of_nat (nshz (F0 + 32) 4))).
    { rewrite (u32_buf_shadow F0 F0P F64), (u32_buf_nshz F0 F0P F64).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RFS| lia| lia]. }
    remember (shadow_of S) as QS eqn:EQS.
    assert (QSF : QS + 3 <= lo /\ QS + 3 <= S /\ (QS + 3 <= F0 \/ F0 + 64 <= QS) /\ Z.shiftr F0 3 + SHB + 8 <= QS).
    { rewrite EQS. unfold shadow_of, SHB.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ABK.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SZSh : id (bytes_at psegsAUS m QS (repeat (Z_to_bv 8 0) 3))) by exact SZS. clear SZS.
    assert (F0L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= F0)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ABK; lia).
    assert (NZ : bv_eqb (Z_to_bv 64 F0) (Z_to_bv 64 0) = false).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.bv_eqb_neq. intro E.
      apply (f_equal bv_unsigned) in E. rewrite !wa_unsigned in E; lia. }
    assert (SBR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= Z.shiftr F0 3 + SHB /\ Z.shiftr F0 3 + SHB + 8 <= lo /\
                  (Z.shiftr F0 3 + SHB + 8 <= F0 \/ F0 + 64 <= Z.shiftr F0 3 + SHB)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ABK.
      unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (N8 : nshz F0 64 = 8%nat).
    { unfold nshz. replace (Z.shiftr (F0 + 64 - 1) 3 - Z.shiftr F0 3 + 1) with 8; [reflexivity|].
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SHC : rw_cells psegsAUS m (Z.shiftr F0 3 + SHB) [CB 8 (repeat (Z_to_bv 8 0) 8)]).
    { unfold shz0, u8ro in SZF. unfold shw in SWF. rewrite N8 in SZF, SWF. unfold shadow_of in SZF, SWF.
      split; [split|].
      - cbn. split; [try rewrite repeat_length; reflexivity| exact I].
      - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact SZF.
      - cbn. exact SWF. }
    clear SZF SWF. change (id (rw_cells psegsAUS m (Z.shiftr F0 3 + SHB) [CB 8 (repeat (Z_to_bv 8 0) 8)])) in SHC.
    pose proof (rw_cells_split_CB psegsAUS m F0 [C8 j0; C8 j1; C8 j2] 32 jk [C8 FLW] [8; 4; 20]%nat FRC eq_refl) as FRC2.
    clear FRC.
    pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAUS m F0
                         [C8 j0; C8 j1; C8 j2; CB 8 (firstn 8 jk)]
                         (mk_CB_cells [4; 20]%nat (skipn 8 jk) ++ [C8 FLW])) FRC2) as [FRH FRB].
    clear FRC2.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ mk_CB_cells app] in FRB.
    destruct (cb4_c1x4F m (F0 + 32) _ _ FRB) as (q0 & q1 & q2 & q3 & FRB2). clear FRB.
    pose proof (munch_refl [(SPF + 24, SPF + 32); (F0, F0 + 56)] m) as MU2. pose proof (wmono_refl psegsAUS m) as WM2.
    pose proof (munch_refl [(SPF + 24, SPF + 32); (F0, F0 + 56); (Z.shiftr F0 3 + SHB, Z.shiftr F0 3 + SHB + 8);
                            (S, S + 20); (SPF - 16, SPF)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    zstep. zstep. zstep. zstep. rewrite NZ. cbn [negb].
    zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SHC2 : rw_cells psegsAUS mc (Z.shiftr F0 3 + SHB) [CB 8 (repeat (Z_to_bv 8 0) 8)]) end.
    { unfold id in SHC. eapply rw_cells_munch; [exact SHC| exact MU2|]. intros x Hx. cbn in Hx. cbn [outside].
      split; [lia|]. split; [lia| exact I]. }
    clear SHC MU2 WM2. change (shadow_of F0) with (Z.shiftr F0 3 + SHB) in RFS. set (SBa := Z.shiftr F0 3 + SHB) in *.
    assert (ESB : id (SBa = Z.shiftr F0 3 + SHB)) by reflexivity.
    clearbody SBa.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SHC1 : rw_cells psegsAUS mc SBa (repeat (C1 (Z_to_bv 8 0)) 8)) end.
    { destruct SHC2 as ((WF & BA) & WR). split; [split|]; [cbn; repeat split| exact BA| exact WR]. }
    clear SHC2. cbn [repeat] in SHC1.
    vnv_hide_cells_but SHC1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      pose proof (munch_refl [(SBa, SBa + 8)] mc) as MU3; pose proof (wmono_refl psegsAUS mc) as WM3 end.
    replace (Z_to_bv 64 (-13)) with (Z_to_bv 64 18446744073709551603) by (apply Z_to_bv_eqm; reflexivity).
    do 4 (zstep; try rewrite le1_Z; try mem_after_store).
    zstep.
    replace (Z_to_bv 64 (-15)) with (Z_to_bv 64 18446744073709551601) by (apply Z_to_bv_eqm; reflexivity).
    do 4 (zstep; try rewrite le1_Z; try mem_after_store).
    vnv_unhide_cells MU3. clear MU3 WM3.
    zstep.
    replace (Z_to_bv 64 (-1)) with (Z_to_bv 64 18446744073709551615) by (apply Z_to_bv_eqm; reflexivity).
    zstep. sbF_fix.
    zstep. brF_f Br. try clear Br.
    zstep. zstep.
    replace (Z_to_bv 64 (-3)) with (Z_to_bv 64 18446744073709551613) by (apply Z_to_bv_eqm; reflexivity).
    zstep. sbF_fix.
    zstep. brF_f Br. try clear Br.
    zstep. zstep.
    replace (Z_to_bv 64 (-4)) with (Z_to_bv 64 18446744073709551612) by (apply Z_to_bv_eqm; reflexivity).
    zstep. sbF_fix.
    zstep. brF_f Br. try clear Br.
    zstep. zstep. sbF_fix.
    zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SHBc : shbase_ok psegsAUS mc) by (split; [exact GOT| exact SHV]);
      assert (SZS1 : bytes_at psegsAUS mc QS (repeat (Z_to_bv 8 0) 3))
        by (unfold id in SZSh; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch;
            [exact SZSh| exact MU| intros j Hj; rewrite repeat_length in Hj; cbn [outside]; repeat split; try exact I; lia])
    end.
    lazymatch goal with HB : rw_cells psegsAUS ?mc (F0 + 32) (C1 ?c0 :: C1 ?c1 :: C1 ?c2 :: C1 ?c3 :: ?rest) |- _ =>
      pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAUS mc (F0 + 32)
                           [C1 c0; C1 c1; C1 c2; C1 c3] rest) HB) as [BUF _];
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.rw_cells_bytes_at in BUF;
      cbn [cells_bytes cbytes app] in BUF
    end.
    lazymatch goal with HS : rw_cells psegsAUS ?mc SBa (?s0 :: ?s1 :: ?s2 :: ?s3 :: ?s4 :: ?rest) |- _ =>
      pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAUS mc SBa
                           [s0; s1; s2; s3] (s4 :: rest)) HS) as [_ SH4];
      pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAUS mc _ [s4] rest) SH4)
        as [SH4' _];
      clear SH4;
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.rw_cells_bytes_at in SH4';
      cbn [cells_size csize cells_bytes cbytes app Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SH4';
      assert (SZB : shz psegsAUS mc (F0 + 32) 4)
        by (apply (u32_buf_shz mc F0 F0P F64); unfold id in ESB; rewrite ESB in SH4'; exact SH4')
    end.
    lazymatch goal with BUF : bytes_at psegsAUS _ (F0 + 32) ?bs |- _ =>
      call (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serbytesFW.dsl_ser_bytes_specA RNG SPF S (F0 + 32) 4 acc tr bs lo)
    end;
      try first
        [ eassumption
        | reflexivity
        | exact RIMG
        | (rewrite <- EQS; eassumption)
        | (intros _; split; [lia| split; [lia| eassumption]])
        | (intros _; split; eassumption)
        | lia ].
    lazymatch goal with SCs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serbytesF.ser_cellsF _ _ _ _ _ _ |- _ =>
      change 18446744073709551615 with (Z.ones 64) in SCs; rewrite ?Z.land_ones in SCs by lia;
      change (2 ^ 64) with 18446744073709551616 in SCs;
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_seru32.ser_u32_bytes in SCs
    end.
    lazymatch goal with HH : rw_cells psegsAUS ?mc F0 (?h0 :: ?hrest) |- _ =>
      pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAUS mc F0 [h0] hrest) HH)
        as [HDR _]
    end.
    lazymatch goal with HB : rw_cells psegsAUS ?mc (F0 + 32) (?a0 :: ?a1 :: ?a2 :: ?a3 :: ?a4 :: ?rest) |- _ =>
      pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAUS mc (F0 + 32)
                           [a0; a1; a2; a3; a4] rest) HB) as [_ TAIL];
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in TAIL;
      replace (F0 + 32 + 24) with (F0 + 56) in TAIL by lia
    end.
    apply evtF_done.
    unfold id in ESB. subst SBa. change (Z.shiftr F0 3 + SHB) with (shadow_of F0) in *.
    subst QS.
    eapply K;
      first [ eassumption
            | (lazymatch goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serbytesF.ser_cellsF _ _ _ _ _ _ |- _ =>
                 exact H end) ].
  Qed.
End U32MidA.
Lemma u32_cellsA_munch : forall (Wl : list (Z * Z)) (m m' : word -> option byte) S acc tr bz n,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serBytesA.ser_cellsA m S acc tr bz n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch Wl m m' ->
  (forall x, S <= x < S + 20 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside Wl x) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serBytesA.ser_cellsA m' S acc tr bz n.
Proof.
  intros Wl m m' S acc tr bz n [(R & C)|(j & Hj & CAP & C)] MU O.
  - left. split; [exact R|]. eapply rw_cells_munch; [exact C| exact MU|].
    intros x Hx. apply O. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. lia.
  - right. exists j. split; [exact Hj|]. split; [exact CAP|]. eapply rw_cells_munch; [exact C| exact MU|].
    intros x Hx. apply O. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. lia.
Qed.
Lemma u32_shz0_munch : forall (Wl : list (Z * Z)) (m m' : word -> option byte) P len,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P len -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch Wl m m' ->
  (forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P len) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside Wl x) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' P len.
Proof.
  intros Wl m m' P len H MU O. unfold shz0, u8ro in *.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch; [exact H| exact MU|].
  intros j Hj. rewrite repeat_length in Hj. apply O. lia.
Qed.
Section SerU32A.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation FLx L F0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F0).
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a AI.
  Lemma ser_u32A : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) st
      (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock)
      (S QS v sp lo W : Z) (s : list Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    S mod 8 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= S -> S + 20 <= 2^47 -> QS = Z.shiftr S 3 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB ->
    sp <= S -> sp mod 32 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= lo -> lo + W <= sp -> 8320 <= W -> (sp - W) mod 32 = 0 -> sp <= 2^47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.uar_on OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.A_UAR)] ->
    AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
    sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m sp W ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L LB 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m QS (repeat (Z_to_bv 8 0) 3) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serU32A.scellsA m S s ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 20 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG QS 3 ->
    (forall (m' : word -> option byte) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnv_entW L lo sp ++ [(S, S + 20)]) m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep LB m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.uar_on OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.A_UAR)] ->
       AHEAPa L RNG st LB m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' sp W ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' QS (repeat (Z_to_bv 8 0) 3) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serU32A.scellsA m' S (s ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.ser_u32 v) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                            F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) x5 x6 x7 x8 x9 (Z_to_bv 64 S) (Z_to_bv 64 v)
                              x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serU32A.A_DSL_SER_U32) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    intros until x31.
    intros S8 SH S47 EQS SPS SP32 LOI LOA LOW W0 W32 SPH ST MI SHB0 UAR0 UGOT HA LK FKR HTOP SZ SMF SZS SC
           RSTK RIMG RFK RS RQS K.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI L RNG st LB m HA)
      as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in AF1.
    pose proof FKR as FKRu.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in FKRu.
    subst QS. change (Z.shiftr S 3 + SHB) with (shadow_of S) in *.
    assert (QSV : shadow_of S = S / 8 + SHB) by apply ShzArithA.shadow_of_div.
    unfold A_serU32A.scellsA in SC.
    remember (firstn (Z.to_nat 4194304) s) as acc eqn:EACC.
    remember (if zlength s <=? 4194304 then 0 else 1) as tr eqn:ETR.
    assert (ACL : 0 <= zlength acc <= 4194304) by (unfold zlength; subst acc; rewrite length_firstn; lia).
    assert (RSL : rng RNG (sp - 96 + 24) 8)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RSTK| lia| lia]).
    assert (RST2 : rng RNG lo (sp - 96 - lo))
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RSTK| lia| lia]).
    assert (RSV : rng RNG (sp - 96) 96)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RSTK| lia| lia]).
    eapply evtF_cut.
    { eapply (u32_entryA AI HSM0 (fun ms => evtF psegsAUS RNG Q ms)) with (SP0 := sp) (SPF := sp - 96) (lo := lo) (W := W);
        try eassumption; try lia.
      1-2: clear - SP32; Z.div_mod_to_equations; lia.
      intros m1 F0 jg j0 j1 j2 jk y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 y28 y29 y30 y31
             MU1 GR1 FK1 MI1 ST1 SHB1 UAR1 UG1 SZ1 F0P F64 ABK FIN1 FIN2 HA1 SZF SWF FRC FR0 FRG FRS.
      cbv beta.
      assert (FLO : F0 + 64 <= lo)
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in FIN2; lia).
      assert (F0L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= F0) by lia.
      assert (SHF : shadow_of F0 = F0 / 8 + SHB) by apply ShzArithA.shadow_of_div.
      assert (RF0 : rng RNG F0 64).
      { destruct RFK as (RF1 & _ & _). eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RF1| lia|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *. lia. }
      assert (RS0 : rng RNG (shadow_of F0) 8).
      { destruct RFK as (_ & RF2 & _).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in RF2.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RF2| |];
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *;
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
      pose proof (rw_cells_split_CB psegsAUS m1 (sp + -88) [] 24 jg [] [16; 8]%nat FRG eq_refl) as FRG2.
      cbn [app] in FRG2.
      pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAUS m1 (sp + -88)
                           [CB 16 (firstn 16 jg)] [CB 8 (firstn 8 (skipn 16 jg))]) FRG2) as [_ SLC].
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SLC.
      replace (sp + -88 + 16) with (sp - 96 + 24) in SLC by lia.
      assert (OUTS : forall x, S <= x < S + 20 -> outside (vnv_entW L lo sp) x).
      { intros x Hx. unfold vnv_entW. cbn [outside]. rewrite !ShzArithA.shadow_of_div. unfold SHB.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
        repeat split; try exact I; Z.div_mod_to_equations; lia. }
      assert (OUTQ : forall x, shadow_of S <= x < shadow_of S + 3 -> outside (vnv_entW L lo sp) x).
      { intros x Hx. unfold vnv_entW. cbn [outside]. rewrite QSV in Hx. rewrite !ShzArithA.shadow_of_div. unfold SHB in *.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
        repeat split; try exact I; Z.div_mod_to_equations; lia. }
      assert (SC1 : rw_cells psegsAUS m1 S [C8 (Z_to_bv 64 (fnv64 acc)); C8 (Z_to_bv 64 (zlength acc)); C4 (Z_to_bv 64 tr)]).
      { eapply rw_cells_munch; [exact SC| exact MU1|]. intros x Hx. apply OUTS.
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. lia. }
      assert (SZS1 : bytes_at psegsAUS m1 (shadow_of S) (repeat (Z_to_bv 8 0) 3)).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch; [exact SZS| exact MU1|].
        intros j Hj. rewrite repeat_length in Hj. apply OUTQ. lia. }
      eapply evtF_cut.
      { eapply (u32_midA (fun ms => evtF psegsAUS RNG Q ms) RNG m1 sp (sp - 96) F0 S v lo acc tr);
          try eassumption; try lia.
        try (clear - SP32; Z.div_mod_to_equations; lia).
        intros m2 hdr b0 b1 b2 b3 b4 b5 b6 b7 z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31
               MU2 WM2 MI2 ST2 SHB2 SZS2 SC2 HDR2 TAIL2 SHP2.
        cbv beta.
        assert (HA2 : AHEAPa L RNG st
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) F0
                           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0) :: LB) m2).
        { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI L RNG _ _ m1 m2 _ HA1 MU2 WM2 _).
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_app_range.
          repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
          - left. left. split; lia.
          - right. left. eexists. split; [left; reflexivity|].
            cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64. lia.
          - right. right. right. right. exists 0, F0, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0).
            split; [left; reflexivity|].
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
            change (2 ^ (6 + 0)) with 64. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
            Z.div_mod_to_equations. lia.
          - left. left. split; lia.
          - left. left. split; lia. }
        pose proof (FFLAG _ _ _ _ _ 0 F0 _ HA2 (or_introl eq_refl)) as (FLC & FLR & FLB & FLA & FLD & FLI & FLR1 & FLR2 & FLR3).
        change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs with psegsAUS in FLC.
        pose proof FLB as FLBu.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FLBu.
        pose proof (FLD _ (or_introl eq_refl)) as FLV.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FLV.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize in FLV. change (2 ^ (6 + 0)) with 64 in FLV.
        pose proof ABK as ABKu.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABKu.
        assert (SHFB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= shadow_of F0 /\ shadow_of F0 + 8 <= sp - 112
                       /\ (shadow_of F0 + 8 <= F0 \/ F0 + 64 <= shadow_of F0)
                       /\ (FLx L F0 + 1 <= shadow_of F0 \/ shadow_of F0 + 8 <= FLx L F0)).
        { rewrite SHF. unfold SHB in *. clear - AF1 AF2 ABKu FIN1 FIN2 FLO FLBu AL AH LOA LOW W0 F64 F0P SPH.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *. Z.div_mod_to_equations. lia. }
        destruct SHFB as (SHF1 & SHF2 & SHF3 & SHF4).
        assert (FRS2 : rw_cells psegsAUS m2 (sp + -64) (u32_saves x1 x8 x9 x18 x19 x20 x21 x22)).
        { eapply rw_cells_munch; [exact FRS| exact MU2|].
          intros x Hx. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ u32_saves] in Hx.
          cbn [outside]. repeat split; try exact I; lia. }
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA2) as ND2.
        apply NoDup_cons_iff in ND2. destruct ND2 as [NIB0 _].
        assert (DB : forall b, In b LB ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b <= F0
                  \/ F0 + 64 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b).
        { intros b Hb. assert (NE : b <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) F0
                                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0))
            by (intros ->; exact (NIB0 Hb)).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA2
                        (or_intror Hb) (or_introl eq_refl) NE) as D.
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in D.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize in D. change (2 ^ (6 + 0)) with 64 in D. lia. }
        eapply evtF_cut.
        { eapply (u32_relA AI FREL (fun ms => evtF psegsAUS RNG Q ms) RNG L st LB m2 sp F0 hdr (Z_to_bv 8 1)
                    b0 b1 b2 b3 b4 b5 b6 b7 x1 x3 (Z_to_bv 64 RATP_A) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27);
            try eassumption; try lia.
          intros m3 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MU3 GR3 MI3 HA3.
          cbv beta.
          assert (WAX : forall x, 0 <= x < 2^64 -> bv_unsigned (Z_to_bv 64 x) = x) by (intros x Hx; apply wa_unsigned; lia).
          pose proof FLR3 as FLR3u.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize in FLR3u.
          change (2 ^ (6 + 0)) with 64 in FLR3u.
          assert (SHC : shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L) <= shadow_of F0
                        /\ shadow_of F0 + 8 <= shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
                                               + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ / 8).
          { clear - FLR2 FLR3u. rewrite !ShzArithA.shadow_of_div.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
            Z.div_mod_to_equations. lia. }
          assert (OUT23 : forall x, outside (vnv_entW L lo sp ++ [(S, S + 20)]) x ->
                    outside [(sp - 96 + 24, sp - 96 + 32); (F0, F0 + 56); (shadow_of F0, shadow_of F0 + 8); (S, S + 20);
                             (sp - 96 - 16, sp - 96)] x
                    /\ outside [(F0, F0 + 8); (shadow_of F0, shadow_of F0 + 8); (FLx L F0, FLx L F0 + 1)] x
                    /\ outside (vnv_entW L lo sp) x).
          { intros x O. apply vnv_outside_app in O. destruct O as [O1 O2]. split; [|split; [|exact O1]];
              unfold vnv_entW in O1; cbn [outside] in O1, O2 |- *;
              destruct O1 as (OWa & _ & OWc & OWd & _); destruct O2 as (OWs & _);
              repeat split; try exact I;
              first [ clear - OWa LOW W0; lia | clear - OWs; lia | clear - OWc FLR1 FLR2 FLR3u; lia
                    | clear - OWd SHC; lia
                    | (rewrite ?ShzArithA.shadow_of_div in *; unfold SHB in *;
                       unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *;
                       Z.div_mod_to_equations; lia) ]. }
          assert (MU13 : munch (vnv_entW L lo sp ++ [(S, S + 20)]) m m3).
          { intros x O. destruct (OUT23 _ O) as (O2 & O3 & O1). rewrite (MU3 x O3), (MU2 x O2). exact (MU1 x O1). }
          assert (WM13 : wmono psegsAUS m m3).
          { eapply wmono_trans; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.wmono_grow; exact GR1|].
            eapply wmono_trans; [exact WM2|].
            apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.wmono_grow; exact GR3. }
          assert (FK13 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep LB m m3).
          { intros a Ha HB.
            assert (KO : outside [(sp - 96 + 24, sp - 96 + 32); (F0, F0 + 56); (shadow_of F0, shadow_of F0 + 8); (S, S + 20);
                                  (sp - 96 - 16, sp - 96)] a
                         /\ outside [(F0, F0 + 8); (shadow_of F0, shadow_of F0 + 8); (FLx L F0, FLx L F0 + 1)] a).
            { destruct HB as [(b & Hb & Hin)|(a' & (cls & A' & n' & Hb & Hin) & ->)].
              - pose proof (LK b Hb) as AB. pose proof (DB b Hb) as DBB. pose proof (FLD b (or_intror Hb)) as FLB'.
                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in AB.
                split; cbn [outside]; repeat split; try exact I;
                  first [ clear - DBB Hin; lia | clear - FLB' Hin; lia | clear - AB Hin LOA LOW W0 AL; lia
                        | clear - AB Hin LOA LOW W0 SPS SHu AL; lia
                        | (rewrite SHF; unfold SHB; clear - AB Hin F0L FLO LOW W0 SPH; Z.div_mod_to_equations; lia)
                        | (rewrite ?SHF; unfold SHB in *; Z.div_mod_to_equations; lia) ].
              - pose proof (LK _ Hb) as AB. pose proof (DB _ Hb) as DBB. pose proof (FLD _ (or_intror Hb)) as FLB'.
                cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]
                  in AB, DBB, FLB'.
                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in AB.
                split; cbn [outside]; rewrite ?SHF, ?ShzArithA.shadow_of_div; unfold SHB in *; repeat split; try exact I;
                  first [ clear - DBB Hin F64; Z.div_mod_to_equations; lia
                        | clear - AB Hin AH ABKu; Z.div_mod_to_equations; lia
                        | clear - AB Hin AH AL LOA LOW W0; Z.div_mod_to_equations; lia
                        | clear - AB Hin AH SHu; Z.div_mod_to_equations; lia
                        | clear - AB Hin AH FLBu; Z.div_mod_to_equations; lia
                        | (Z.div_mod_to_equations; lia) ]. }
            destruct KO as [KO2 KO3].
            rewrite (MU3 (Z_to_bv 64 a)) by (rewrite WAX by exact Ha; exact KO3).
            rewrite (MU2 (Z_to_bv 64 a)) by (rewrite WAX by exact Ha; exact KO2).
            exact (FK1 a Ha HB). }
          assert (ST3 : stk psegsAUS m3 lo sp) by (exact (vnv_stk_wmono m m3 lo sp ST WM13 LOI)).
          assert (IMGa : forall x, 0 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi ->
                    outside [(sp - 96 + 24, sp - 96 + 32); (F0, F0 + 56); (shadow_of F0, shadow_of F0 + 8); (S, S + 20);
                             (sp - 96 - 16, sp - 96)] x).
          { intros x Hx. cbn [outside]. repeat split; try exact I; lia. }
          assert (IMGb : forall x, 0 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi ->
                    outside [(F0, F0 + 8); (shadow_of F0, shadow_of F0 + 8); (FLx L F0, FLx L F0 + 1)] x).
          { intros x Hx. cbn [outside]. repeat split; try exact I; lia. }
          assert (SHB3 : shbase_ok psegsAUS m3).
          { destruct SHB2 as [GOT2 SHV2]. unfold A_SHGOT, A_SHVAR in GOT2, SHV2.
            split; unfold A_SHGOT, A_SHVAR;
              (eapply rw_cells_munch; [eassumption| exact MU3|]);
              intros x Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; apply IMGb; lia. }
          assert (UAR3 : uar_on psegsAUS m3).
          { unfold uar_on, A_UAR in UAR1 |- *.
            eapply rw_cells_munch; [eapply rw_cells_munch; [exact UAR1| exact MU2|]| exact MU3|];
              intros x Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
              first [apply IMGa; lia | apply IMGb; lia]. }
          assert (UG3 : rw_cells psegsAUS m3 RtCellsA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)]).
          { unfold RtCellsA.A_UARGOT in UG1 |- *.
            eapply rw_cells_munch; [eapply rw_cells_munch; [exact UG1| exact MU2|]| exact MU3|];
              intros x Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
              first [apply IMGa; lia | apply IMGb; lia]. }
          assert (SZ3 : stk_shz0 psegsAUS m3 sp W).
          { unfold stk_shz0 in *.
            eapply (u32_shz0_munch _ m2 m3); [eapply (u32_shz0_munch _ m1 m2); [exact SZ1| exact MU2|]| exact MU3|];
              intros x Hx; rewrite ShzArithA.nshz_val in Hx by lia; rewrite ShzArithA.shadow_of_div in Hx;
              cbn [outside]; rewrite ?SHF; unfold SHB in *; repeat split; try exact I;
              first [ clear - Hx FLO LOW W0 W32 F64; Z.div_mod_to_equations; lia
                    | clear - Hx SPH LOA LOW W0 AL; Z.div_mod_to_equations; lia
                    | clear - Hx ABKu SPH LOA LOW W0 AL; Z.div_mod_to_equations; lia
                    | clear - Hx SHu SPH LOA LOW W0; Z.div_mod_to_equations; lia
                    | clear - Hx FLBu SPH LOA LOW W0 AL; Z.div_mod_to_equations; lia
                    | (Z.div_mod_to_equations; lia) ]. }
          assert (SZS3 : bytes_at psegsAUS m3 (shadow_of S) (repeat (Z_to_bv 8 0) 3)).
          { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch; [exact SZS2| exact MU3|].
            intros j Hj. rewrite repeat_length in Hj. cbn [outside]. rewrite QSV, ?SHF. unfold SHB in *.
            repeat split; try exact I; Z.div_mod_to_equations; lia. }
          assert (SC3 : A_serBytesA.ser_cellsA m3 S acc tr (DslState.ser_u32 v) 4).
          { eapply (u32_cellsA_munch _ m2 m3); [exact SC2| exact MU3|].
            intros x Hx. cbn [outside]. repeat split; try exact I; lia. }
          eapply K; [exact MU13| exact WM13| exact FK13| exact MI3| exact ST3| exact SHB3| exact UAR3| exact UG3| exact HA3
                    | exact SZ3| exact SZS3|].
          unfold A_serU32A.scellsA. subst acc tr.
          exact (A_serU32A.ser_cells_convA_K (Z.to_nat 4194304) m3 S s (DslState.ser_u32 v) 4 (Z2Nat.id 4194304 ltac:(lia))
                   eq_refl ltac:(lia) SC3). }
        intros ms' H. exact H. }
      intros ms' H. exact H. }
    intros ms' H. exact H.
  Qed.
End SerU32A.
