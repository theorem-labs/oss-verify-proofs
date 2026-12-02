(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate StaticCopyAU to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/Plain/FlKit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_keepWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferNativeCopyAU.




 
 


From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require CatExec SeqExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_u32. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_stgPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

 
Definition STG_STACK : Z := 48 + 4096.

 
Lemma bytes_at_of_rdnS : forall (M : mem) n a bs,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.rdn psegsAUS M (Mem.wa a) n = Some bs -> 0 <= a -> a + Z.of_nat n <= 2^64 -> bytes_at psegsAUS M a bs.
Proof.
  intros M n. induction n as [|n IH]; intros a bs H Ha Hn.
  - cbn in H. injection H as <-. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - rewrite Mem.rdn_unfold in H.
    destruct (Mem.mrd psegsAUS M (Mem.wa a)) as [b|] eqn:E; [|discriminate].
    rewrite Mem.wa_succ in H.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.rdn psegsAUS M (Mem.wa (a + 1)) n) as [r|] eqn:E2; [|discriminate]. injection H as <-.
    pose proof (IH (a + 1) r E2 ltac:(lia) ltac:(lia)) as (_ & L & B).
    split; [lia|]. split; [cbn [length]; lia|].
    intros [|i] Hi; cbn [nth_error].
    + rewrite Z.add_0_r. exact E.
    + replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply B. cbn in Hi. lia.
Qed.

Section StgCA.
  Context {rc : runConstT}.
  Variables (Q : machine_state -> Prop) (RNG : footprint) (sp lo vA D cap : Z) (v0 : vmc) (P : list byte) (m0 : mem)
            (F : bvmap 5 word) (fc : bv 32) (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word).

   
  Definition stgW : list (Z * Z) := [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - STG_STACK, sp)].

   
  Definition stgK (res : list byte * vmc) : Prop :=
    forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
      VAT psegsAUS m' vA (snd res) -> u8ro psegsAUS m' (mv_prog v0) P -> mem_inv psegsAUS m' -> stk psegsAUS m' lo sp ->
      bytes_at psegsAUS m' D (fst res) -> munch stgW m0 m' -> wmono psegsAUS m0 m' ->
      shbase_ok psegsAUS m' -> shz0 psegsAUS m' vA VSIZE -> shz psegsAUS m' (mv_prog v0) (mv_prog_len v0) ->
      stk_shz0 psegsAUS m' sp STG_STACK ->
      evtF psegsAUS RNG Q (MS (mkR x1 (wz sp) x3 x4 t0 t1 t2 x8 x9 (wz (Z.of_nat (length (fst res)))) a1 a2 a3 a4 a5 a6 a7
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                           F (ret_pc x1) fc None m' (seg_rom psegsAUS)).

  

  Lemma stg_epi2A : forall (staged : list byte) (vf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc) (m : mem) (c0 : list byte)
      (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
    stgK (staged, vf) -> lo + 48 <= sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (sp - 48) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (sp - 48) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 c0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x1] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m vA vf -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0) P -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m D staged ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch stgW m0 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m sp STG_STACK ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (wz (sp - 48)) x3 x4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14
                              y15 y16 y17 y18 (wz (Z.of_nat (length staged))) x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                         F (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_stgPA.A_STG_EPI) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    intros until y31. intros K LO FST ST MI FR V PB DB MU WM SHB0 SZV SZP SZS.
    eapply A_stgPA.stg_epiA; [exact ST| exact MI| exact FST| exact LO| exact FR|].
    intros ST'. exact (K m y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 V PB MI ST' DB MU WM SHB0 SZV SZP SZS).
  Qed.

  

  Lemma stg_copy2A : forall (bs : list byte) (vf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc) (src : Z) (m : mem) (c0 junkc : list byte)
      (y1 y5 y6 y7 y9 y10 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.asan_memcpy_run6aF -> stgK (bs, vf) ->
    0 < Z.of_nat (length bs) <= cap -> 0 < D -> (AddrAUS.d___asan_shadow_memory_dynamic_address+8<=D /\ AddrAUS.img_hi<=lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng D cap ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO + STG_STACK <= sp -> sp <= 2 ^ 47 -> lo + STG_STACK <= sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (sp - 48) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (sp - 48) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 c0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x1] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m D [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat cap) junkc] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m src bs -> 0 <= src -> src + Z.of_nat (length bs) <= lo -> D + cap <= lo ->
    (D + cap <= src \/ src + Z.of_nat (length bs) <= D) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m src (Z.of_nat (length bs)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m D (Z.of_nat (length bs)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m src (Z.of_nat (length bs)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m D (Z.of_nat (length bs)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m sp STG_STACK ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG src (Z.of_nat (length bs)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG D (Z.of_nat (length bs)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG src (Z.of_nat (length bs)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG D (Z.of_nat (length bs)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m vA vf -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0) P -> Z.of_nat (length P) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch stgW m0 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0) ->
    (vA + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE <= D \/ D + cap <= vA) -> (sp <= vA \/ vA + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE <= sp - STG_STACK) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0 <= D \/ D + cap <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0 <= lo ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0 -> 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (wz (sp - 48)) x3 x4 y5 y6 y7 (wz D) y9 y10 (wz src) y12 y13
                              y14 y15 y16 y17 y18 (wz (Z.of_nat (length bs))) x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                         F (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_stgPA.A_STG_COPY) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    intros until y31. intros AMC K KB D0 DIM DAM HM SP47 LOs FST ST MI FR DC SRC S0 SLO DLO SEPc SHP SHQ AWP AWQ RTC SZS
      RIMG RP RQ WP WQ V PB PLv MU0 WM0 SHB0 SZV SZP SEPVD SEPV RV SEPPD SEPP PG0 PLP.
    unfold STG_STACK in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SZ0 : stk_shz0 psegsAUS m (sp - 48) Callee6a.AM_STK).
    { unfold stk_shz0, Callee6a.AM_STK in SZS |- *.
      apply (ShadowKitA.shz0_sub psegsAUS m (sp - (48 + 4096)) (48 + 4096)); [lia| lia| lia| lia| lia| exact SZS]. }
    assert (HI : AddrAUS.img_hi <= sp - 48 - 4096) by (unfold HIGHMEM_LO in HM;lia).
    assert (MAPW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (sp - 48 - 4096) 4096).
    { destruct (stk_split _ _ _ (sp - 48 - 4096) _ ST ltac:(lia)) as [_ S]. pose proof (stk_mappedK m _ _ S HI) as Pm.
      replace (sp-48-(sp-48-4096)) with 4096 in Pm by lia. exact Pm. }
    set (k:= Z.of_nat (length bs)) in *. assert (KLEN : Z.to_nat cap=(length bs+(Z.to_nat cap-length bs))%nat) by lia.
    pose proof (rw_cells_split_CB psegsAUS m D [] (Z.to_nat cap) junkc [] [length bs;(Z.to_nat cap-length bs)%nat]
                    DC ltac:(cbn [sum_nat]; lia)) as DCs.
      cbn [mk_CB_cells app] in DCs.
      pose proof (proj1 (Startup_kit.rw_cells_app psegsAUS _ _ [_] _) DCs) as [DClo DChi]. clear DCs DChi.
      unfold A_stgPA.A_STG_COPY. do 3 zstep. eapply evtF_cut.
    - eapply (BufferNativeCopyAU.copy RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m lo (sp-48) D src (length bs) bs _).
      all: try reflexivity; try eassumption; try (left;lia);try lia.
      + eapply rng_sub;[exact FST|lia|lia].
    - intros ms (v5 & v6 & v7 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & v28 & v29 & v30 & v31 & m3 & -> & MU3 & WM3 & MI3 & BX & SZ3 & ST3).
      change (munch [(D,D+k);(sp-48-4096,sp-48)] m m3) in MU3.
      replace (sp-48-4096) with (sp-4144) in MU3 by lia.
      pose proof (SysStep.rw_cells_bytes_at _ _ _ _ BX) as DB3. cbn [cells_bytes cbytes] in DB3;rewrite app_nil_r in DB3.
      assert (FR3:rw_cells psegsAUS m3 (sp-48) [CB 8 c0;C8 x19;C8 x18;C8 x9;C8 x8;C8 x1]).
      { eapply rw_cells_transport;[exact FR|exact MU3|exact WM3|];cbn [disjoint_from cells_size csize fst snd];intuition lia. }
      lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?pc)) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 pc)) with (Z_to_bv 64 pc) by (apply bv_eq;vm_compute;reflexivity) end.
    pose proof (proj1 (proj2 V)) as Vpos. pose proof (proj1 (proj2 (proj2 V))) as Vhi. rewrite vcells_size in Vhi.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(D, D + k); (sp - 4144, sp - 48)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    eapply (stg_epi2A bs vf m3 c0);[exact K|lia|exact FST|exact ST3|exact MI3|exact FR3| | | | | | | | |].
    + unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU3| exact WM3|].
      rewrite vcells_size. cbn [disjoint_from]. unfold VSIZE in *. repeat split; lia.
    + unfold u8ro in *. eapply bytes_at_transport; [exact PB| exact MU3|]. rewrite PLv. cbn [disjoint_from].
      repeat split; lia.
    + exact DB3.
    + eapply munch_trans; [exact MU0|]. eapply munch_weaken; [| exact MU3].
      intros x Hx. unfold stgW, STG_STACK in Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & H4 & _).
      repeat split; try exact I; lia.
    + eapply wmono_trans; [exact WM0| exact WM3].
    + destruct SHB0 as [GOT SHV]. split.
      * eapply rw_cells_transport; [exact GOT| exact MU3| exact WM3|]. unfold A_SHGOT. cbn [disjoint_from cells_size csize].
        unfold HIGHMEM_LO in *. destruct DIM as [Dmin Lmin];repeat split;lia.
      * eapply rw_cells_transport; [exact SHV| exact MU3| exact WM3|]. unfold A_SHVAR. cbn [disjoint_from cells_size csize].
        unfold HIGHMEM_LO in *. destruct DIM as [Dmin Lmin];repeat split;lia.
    + eapply A_u32.shz0_munch; [| | | exact BAND| exact SZV| exact MU3]; unfold VSIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in *;try lia;match goal with |- ?G => fail 1 "copy-v-shadow" G end.
    + eapply A_u32.shz_munch; [| | | exact BAND| exact SZP| exact MU3]; lia.
    + unfold stk_shz0, STG_STACK in *. eapply A_u32.shz0_munch; [| | | exact BAND| exact SZS| exact MU3]; lia.
  Qed.
End StgCA.
