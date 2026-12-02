(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_stageSU.




 
 
 




From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_take.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_stage.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_u32. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_take. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_cstrWA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_stgHA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_stgPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import StaticCopyAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).



Definition sliceS (RNG : footprint) (m : mem) (A k : Z) : Prop :=
  forall P n, A <= P -> P + n <= A + k -> 0 < n ->
    shz psegsAUS m P n /\ Callee6a.asan_win m P n /\ rng RNG P n /\ CalleeF6a.win_shad_rng RNG P n.

 
Lemma asan_win_wmonoS : forall (m m' : mem) P n, Callee6a.asan_win m P n -> wmono psegsAUS m m' -> Callee6a.asan_win m' P n.
Proof.
  intros m m' P n (AR & NB & RLO & RHI & A1 & A2 & A3 & A4 & SW) WM. split; [exact AR|]. split; [exact NB|].
  exists RLO, RHI. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.shw in *.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *.
  exact (wr_at_transport psegsAUS m m' _ _ SW WM).
Qed.

 
Lemma sliceS_munch : forall RNG W (m m' : mem) A k, sliceS RNG m A k -> munch W m m' -> wmono psegsAUS m m' ->
  0 <= A -> A + k <= 2 ^ 47 -> (forall x, SHB <= x < HIGHMEM_LO -> outside W x) -> sliceS RNG m' A k.
Proof.
  intros RNG W m m' A k S MU WM HA HK HB P n H1 H2 H3. destruct (S P n H1 H2 H3) as (SZ & AW & R & WS).
  split; [eapply A_u32.shz_munch; [| | | exact HB| exact SZ| exact MU]; lia|].
  split; [exact (asan_win_wmonoS _ _ _ _ AW WM)| exact (conj R WS)].
Qed.

 
Lemma rw_cells_C8_CBS : forall (m : mem) A w, rw_cells psegsAUS m A [C8 w] -> rw_cells psegsAUS m A [CB 8 (le8 w)].
Proof.
  intros m A w H. pose proof (rw_cells_merge psegsAUS m A [] [C8 w] [] H) as X.
  cbn [cells_size csize cells_bytes cbytes app Nat.add] in X. rewrite app_nil_r in X. exact X.
Qed.

Lemma bytes_at_firstnS : forall (m : mem) A bs n, bytes_at psegsAUS m A bs -> bytes_at psegsAUS m A (firstn n bs).
Proof.
  intros m A bs n H. rewrite <- (firstn_skipn n bs) in H. apply (proj1 (bytes_at_app _ _ _ _ _)) in H. destruct H as [H _].
  exact H.
Qed.

Lemma bytes_at_skipnS : forall (m : mem) A bs n, bytes_at psegsAUS m A bs ->
  bytes_at psegsAUS m (A + Z.of_nat (Nat.min n (length bs))) (skipn n bs).
Proof.
  intros m A bs n H. rewrite <- (firstn_skipn n bs) in H. apply (proj1 (bytes_at_app _ _ _ _ _)) in H. destruct H as [_ H].
  rewrite length_firstn in H. exact H.
Qed.

Lemma bytes_at_nilS : forall (m : mem) A, 0 <= A <= 2 ^ 64 -> bytes_at psegsAUS m A [].
Proof. intros m A H. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia. Qed.

Section StgTA.
  Context {rc : runConstT}.
  Variables (Q : machine_state -> Prop) (RNG : footprint) (sp lo vA D cap : Z) (v0 : vmc) (P : list byte) (m0 : mem)
            (F : bvmap 5 word) (fc : bv 32) (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word).
  Local Notation KS res := (stgK Q RNG sp lo vA D cap v0 P m0 F fc x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 res).
  Local Notation WS := (stgW sp vA D cap).

   
  Lemma stg_takeA : forall (vc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc) (m : mem) (c0 junkc : list byte)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 x16 x17 y19 y28 y29 y30 y31 : word),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.asan_memcpy_run6aF -> KS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_stage.take_src vc P cap) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pre vA vc P -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog vc = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len vc = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m vA vc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0) P -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (sp - 48) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (sp - 48) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 c0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x1] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m D [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat cap) junkc] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch WS m0 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StaticCopyAU.STG_STACK -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
     
    0 <= cap <= 65535 -> sp mod 16 = 0 -> lo + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StaticCopyAU.STG_STACK <= sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StaticCopyAU.STG_STACK <= sp ->
    sp <= 2 ^ 47 -> (sp <= vA \/ vA + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE <= sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StaticCopyAU.STG_STACK) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= vA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0 <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0) -> 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0 ->
    0 < D -> (AddrAUS.d___asan_shadow_memory_dynamic_address+8<=D /\ AddrAUS.img_hi<=lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng D cap -> D + cap <= lo ->
    (vA + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE <= D \/ D + cap <= vA) -> (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0 <= D \/ D + cap <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0) ->
     
    sliceS RNG m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0) -> sliceS RNG m D cap ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of lo) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of vA) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0)) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (wz (sp - 48)) x3 x4 y5 y6 y7 (wz D) (wz cap) y10 y11 y12 y13 y14 y15 x16 x17
                              (wz vA) y19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                         F (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_stgHA.A_STG_TAKE) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    intros until y31. intros AMC K PRE EPG EPL V PB MI ST FR DC MU0 WM0 SHB0 SZV SZP SZS RTC CAP SP16 LOs LOA HM SP47
      SEPV RV VIM SEPP RPg PLP D0 DIM DAM DLO SEPVD SEPPD SLP SLD FIMG FST FSTS FV FVS FP FPS.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc vc WF) as Rpc. pose proof (wf_frame_end vc WF) as Rfe. unfold zu64 in Rpc, Rfe.
    rewrite EPL in PL, FEPL. rewrite EPG in PP. rewrite EPG, EPL in SEP.
    unfold STG_STACK in *. unfold A_stgHA.A_STG_TAKE.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (H_stageSU.take_w_range vc P cap ltac:(lia) PCFE) as (W0 & W1 & W2).
     
    apply (proj1 (Startup_kit.rw_cells_app psegsAUS m (sp - 48) [CB 8 c0] _)) in FR. destruct FR as [FA FS].
    cbn [cells_size csize] in FS. replace (sp - 48 + Z.of_nat 8) with (sp + -40) in FS by lia.
    pose proof (A_cstrWA.rw_cells_CB8_C8A m (sp - 48) c0 FA) as OC. clear FA.
    assert (SZO : shz0 psegsAUS m (sp - 48) 8).
    { unfold stk_shz0 in SZS. apply (ShadowKitA.shz0_sub psegsAUS m (sp - (48 + 4096)) (48 + 4096)); [lia| lia| lia| lia| lia| exact SZS]. }
    replace (sp - 48) with (sp + -48) in * by lia.
    

    unfold stgW, STG_STACK in MU0.    
    pose proof (munch_refl [(sp + -48, sp + -40)] m) as MUs. pose proof (wmono_refl psegsAUS m) as WMs.
    assert (BANDs : forall x, SHB <= x < HIGHMEM_LO -> outside [(sp + -48, sp + -40)] x).
    { intros x Hx. cbn [outside]. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (Vh : id (VAT psegsAUS m vA vc)) by exact V. clear V.
    assert (Hh : id (shbase_ok psegsAUS m /\ shz0 psegsAUS m vA 648 /\ shz psegsAUS m (mv_prog v0) (mv_prog_len v0)
                     /\ stk_shz0 psegsAUS m sp (48 + 4096) /\ RtCellsA.rt_cellsA m /\ stk psegsAUS m lo (sp + -48)
                     /\ sliceS RNG m (mv_prog v0) (mv_prog_len v0) /\ sliceS RNG m D cap))
      by (exact (conj SHB0 (conj SZV (conj SZP (conj SZS (conj RTC (conj ST (conj SLP SLD)))))))).
    clear SHB0 SZV SZP SZS RTC ST SLP SLD SZO.
     
    zstep.
    lazymatch goal with MU : munch [(sp + -48, sp + -40)] m ?m1 |- _ =>
      unfold id in Vh, Hh; destruct Hh as (SHBh & SZVh & SZPh & SZSh & RTCh & STh & SLPh & SLDh);
      assert (V : VAT psegsAUS m1 vA vc)
        by (unfold VAT in *; eapply rw_cells_transport; [exact Vh| exact MU| exact WMs|]; rewrite vcells_size;
            cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia);
      assert (SHB0 : shbase_ok psegsAUS m1)
        by (destruct SHBh as [GOT SHV]; split; (eapply rw_cells_transport; [eassumption| exact MU| exact WMs|]);
            unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR; cbn [disjoint_from cells_size csize]; unfold HIGHMEM_LO in *;
            repeat split; lia);
      assert (SZV : shz0 psegsAUS m1 vA 648)
        by (eapply A_u32.shz0_munch; [| | | exact BANDs| exact SZVh| exact MU]; unfold amem_rng, SHB in *; lia);
      assert (SZP : shz psegsAUS m1 (mv_prog v0) (mv_prog_len v0))
        by (eapply A_u32.shz_munch; [| | | exact BANDs| exact SZPh| exact MU]; unfold amem_rng, SHB in *; lia);
      assert (SZS : stk_shz0 psegsAUS m1 sp (48 + 4096))
        by (unfold stk_shz0 in *; eapply A_u32.shz0_munch; [| | | exact BANDs| exact SZSh| exact MU]; lia);
      assert (SZO : shz0 psegsAUS m1 (sp + -48) 8)
        by (unfold stk_shz0 in SZS; apply (ShadowKitA.shz0_sub psegsAUS m1 (sp - (48 + 4096)) (48 + 4096));
            [lia| lia| lia| lia| lia| exact SZS]);
      assert (RTC : RtCellsA.rt_cellsA m1)
        by (eapply A_hclearA.rt_cellsA_munch; [exact RTCh| exact MU| exact WMs|]; intros x Hx; cbn [outside];
            unfold HIGHMEM_LO in *; repeat split; try exact I; lia);
      assert (ST : stk psegsAUS m1 lo (sp + -48))
        by (eapply stk_transport_disjoint; [exact STh| exact MU| exact WMs|]; cbn [disjoint_from]; repeat split; lia);
      assert (SLP : sliceS RNG m1 (mv_prog v0) (mv_prog_len v0))
        by (eapply sliceS_munch; [exact SLPh| exact MU| exact WMs| lia| unfold amem_rng, SHB in RPg; lia| exact BANDs]);
      assert (SLD : sliceS RNG m1 D cap)
        by (eapply sliceS_munch; [exact SLDh| exact MU| exact WMs| lia| unfold amem_rng, SHB in DAM; lia| exact BANDs])
    end.
    clear Vh SHBh SZVh SZPh SZSh RTCh STh SLPh SLDh.
     
    zstep. zstep. zstep. zstep.
    lazymatch goal with MU : munch [(sp + -48, sp + -40)] m ?m1 |- _ => rename MU into MUs1; set (m1' := m1) in * end.
    eapply evtF_cut.
    { eapply (A_take.dsl_take_specA RNG (sp + -48) vA (sp + -48) vc P cap lo (wz 0) m1' F fc);
        [ exact V | rewrite EPG; exact PB | exact MI | exact PRE | lia | exact OC | clear - SP16; Z.div_mod_to_equations; lia
        | unfold VSIZE; lia | right; lia | rewrite EPG, EPL; lia | exact ST | lia | exact LOA | unfold VSIZE; lia
        | rewrite EPG, EPL; lia | rewrite EPL; exact PLP
        | exact SHB0 | exact SZV | rewrite EPG, EPL; exact SZP | exact SZO | exact RV | rewrite EPG, EPL; exact RPg
        | unfold amem_rng, HIGHMEM_LO in *; right; lia | exact VIM | unfold HIGHMEM_LO in *; lia
        | eapply rng_sub; [exact FST| lia| lia] | exact FIMG | exact FV | exact FVS
        | rewrite EPG, EPL; exact FP | rewrite EPG, EPL; exact FPS
        | eapply rng_sub; [exact FST| lia| lia]
        | eapply rng_sub; [exact FSTS| rewrite !ShzArithA.shadow_of_div; Z.div_mod_to_equations; lia
                          | rewrite !ShzArithA.shadow_of_div; Z.div_mod_to_equations; lia] ]. }
    intros ms' POST.
    destruct POST as (z1 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & OC2
                      & SHB2 & SZV2 & SZP2 & SZO2).
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k')) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k')) with (Z_to_bv 64 k') by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite EPG in PB2. rewrite EPG, EPL in SZP2.
    set (w := take_w vc P cap) in *.
     
    assert (BAND2 : forall x, SHB <= x < HIGHMEM_LO ->
              outside [(vA + 16, vA + 24); (sp + -48, sp + -48 + 8); (sp + -48 - 64, sp + -48)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (MU02 : munch WS m0 m2).
    { eapply munch_trans; [exact MU0|]. eapply munch_weaken; [| exact MU2].
      intros x Hx. unfold stgW, STG_STACK in Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & H4 & _).
      repeat split; try exact I; lia. }
    assert (WM02 : wmono psegsAUS m0 m2) by (eapply wmono_trans; [exact WM0| exact WM2]).
    assert (SZS2 : stk_shz0 psegsAUS m2 sp (48 + 4096)).
    { unfold stk_shz0 in *. eapply A_u32.shz0_munch; [| | | exact BAND2| exact SZS| exact MU2]; lia. }
     
    zstep. zstep.
    assert (FS2 : rw_cells psegsAUS m2 (sp + -40) [C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
    { eapply rw_cells_transport; [exact FS| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize Nat.add].
      repeat split; lia. }
    assert (FR2 : rw_cells psegsAUS m2 (sp - 48) [CB 8 (le8 (wz w)); C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
    { apply (proj2 (Startup_kit.rw_cells_app psegsAUS m2 (sp - 48) [CB 8 (le8 (wz w))] _)). split.
      - replace (sp - 48) with (sp + -48) by lia. exact (rw_cells_C8_CBS _ _ _ OC2).
      - cbn [cells_size csize]. replace (sp - 48 + Z.of_nat 8) with (sp + -40) by lia. exact FS2. }
    assert (ST2' : stk psegsAUS m2 lo (sp - 48)) by (replace (sp - 48) with (sp + -48) by lia; exact ST2).
    assert (DC2 : rw_cells psegsAUS m2 D [CB (Z.to_nat cap) junkc]).
    { eapply rw_cells_transport; [exact DC| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize].
      rewrite Nat.add_0_r, Z2Nat.id by lia. repeat split; lia. }
    destruct (Z.eq_dec w 0) as [W00|WP].
    -  
      first [brF_t Bx; try clear Bx | if_true].
      assert (TS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_stage.take_src vc P cap = ([], take_vmc vc P cap)).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_stage.take_src. change (take_w vc P cap) with w. rewrite W00. reflexivity. }
      rewrite TS in K.
      replace (wz w) with (wz (Z.of_nat (@length byte []))) by (rewrite W00; reflexivity).
      replace (sp + -48) with (sp - 48) by lia.
      eapply stg_epi2A; [exact K| lia| exact FST| exact ST2'| exact MI2| exact FR2| exact V2| exact PB2
                        | apply bytes_at_nilS; lia | exact MU02| exact WM02| exact SHB2| exact SZV2| exact SZP2
                        | unfold STG_STACK; exact SZS2].
    -  
      first [brF_f Bx; try clear Bx | if_false].
      zstep. zstep.
      assert (PC1 : u16_pc vc P < mv_frame_end vc).
      { unfold w, take_w in WP. cbv zeta in WP. destruct (Z.ltb_spec (u16_pc vc P) (mv_frame_end vc)); lia. }
      assert (TP : A_take.take_ptrA vc P = mv_prog v0 + u16_pc vc P).
      { unfold A_take.take_ptrA. cbv zeta. destruct (Z.ltb_spec (u16_pc vc P) (mv_frame_end vc)); [| lia].
        rewrite EPG. reflexivity. }
      rewrite TP.
      pose proof (u16_bounds (mv_frame_end vc) P (mv_pc vc) PCFE) as [_ U16R]. fold (u16_pc vc P) in U16R.
      set (src := firstn (Z.to_nat w) (skipn (Z.to_nat (u16_pc vc P)) P)).
      assert (TS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_stage.take_src vc P cap = (src, take_vmc vc P cap)) by reflexivity.
      rewrite TS in K.
      pose proof (bytes_at_skipnS _ _ _ (Z.to_nat (u16_pc vc P)) PB2) as S1.
      replace (Z.of_nat (Nat.min (Z.to_nat (u16_pc vc P)) (length P))) with (u16_pc vc P) in S1 by lia.
      pose proof (bytes_at_firstnS _ _ _ (Z.to_nat w) S1) as SRC. fold src in SRC.
      assert (LEN : Z.of_nat (length src) = w) by (subst src; rewrite length_firstn, length_skipn; lia).
      replace (wz w) with (wz (Z.of_nat (length src))) by (rewrite LEN; reflexivity).
      assert (BAND2' : forall x, SHB <= x < HIGHMEM_LO ->
                outside [(vA + 16, vA + 24); (sp + -48, sp + -48 + 8); (sp + -48 - 64, sp + -48)] x) by exact BAND2.
      pose proof (sliceS_munch _ _ _ _ _ _ SLP MU2 WM2 ltac:(lia) ltac:(unfold amem_rng, SHB in *; lia) BAND2') as SLP2.
      pose proof (sliceS_munch _ _ _ _ _ _ SLD MU2 WM2 ltac:(lia) ltac:(unfold amem_rng, SHB in *; lia) BAND2') as SLD2.
      destruct (SLP2 (mv_prog v0 + u16_pc vc P) w ltac:(lia) ltac:(lia) ltac:(lia)) as (SHP & AWP & RP & WSP).
      destruct (SLD2 D w ltac:(lia) ltac:(lia) ltac:(lia)) as (SHQ & AWQ & RQ & WSQ).
      rewrite <- LEN in SHP, AWP, RP, WSP, SHQ, AWQ, RQ, WSQ.
      replace (sp + -48) with (sp - 48) by lia.
      eapply stg_copy2A with (junkc := junkc);
        [ exact AMC | exact K | lia | exact D0 | exact DIM | exact DAM | unfold STG_STACK; lia | exact SP47
        | unfold STG_STACK; lia | exact FST | exact ST2' | exact MI2 | exact FR2 | exact DC2 | exact SRC | lia | lia | exact DLO
        | lia | exact SHP | exact SHQ | exact AWP | exact AWQ
        | eapply A_hclearA.rt_cellsA_munch; [exact RTC| exact MU2| exact WM2|]; intros x Hx; cbn [outside];
          unfold amem_rng, SHB in *; repeat split; try exact I; lia
        | unfold STG_STACK; exact SZS2 | exact FIMG | exact RP | exact RQ | exact WSP | exact WSQ
        | exact V2 | exact PB2 | exact PL | exact MU02 | exact WM02 | exact SHB2 | exact SZV2 | exact SZP2
        | unfold VSIZE; lia | unfold STG_STACK, VSIZE; lia | exact RV | exact SEPPD | exact SEPP | lia | exact PLP ].
  Qed.
End StgTA.
