(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A53_state.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA ASpPresSAU ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.

Definition local53_iv (F : actxA) (FB off k : Z) (iv : Z * Z) :=
  (FB + off <= fst iv /\ snd iv <= FB + off + 4) \/
  (shadow_of FB + k <= fst iv /\ snd iv <= shadow_of FB + k + 1) \/
  (ac_s1 F - 16 <= fst iv /\ snd iv <= ac_s1 F).

Section Local53.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Lemma close_local53 : forall F FB RNG d s m m' c sv lo mid W off k,
    SAU_A53_state.ctx53 RESV F FB sv -> FB mod 64 = 0 ->
    SAU_DS_LOC <= off -> off + 4 <= SAU_DS_FKN -> 4 <= k < 108 ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    dframeA F FB lo mid sv m ->
    rw_cells psegsAUS m FB [C8 (wz SAU_DS_MAGIC); C8 (wz SAU_DS_DESC); C8 (wz SAU_DSL_STEP)] ->
    mem_inv psegsAUS m' -> munch W m m' -> wmono psegsAUS m m' -> Forall (local53_iv F FB off k) W ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m' c /\ dframeA F FB lo mid sv m' /\
    rw_cells psegsAUS m' FB [C8 (wz SAU_DS_MAGIC); C8 (wz SAU_DS_DESC); C8 (wz SAU_DSL_STEP)] /\
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
  Proof.
    intros F FB RNG d s m m' c sv lo mid W off k (OK & SP & BK & LEN & _) F64 O1 O2 K MC DF HD MI MU WM IV.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & _ & SCR & HP & _ & _ & SO & _ & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & SZ & _ & _ & _ & _ & _ & _ & _ & _ & GZ).
    pose proof (ArmFrameKitSA.arm_fb_apartSA librep hp AI F FB RNG d s m c LA LBL errv OK MO) as (NE & DV).
    pose proof (ArmFrameKitSA.arm_site_ofSA F FB OK BK) as (SITE & _ & _ & FBI).
    pose proof OK as (_ & LOW & SPACE & AB & AB47 & _ & _ & _ & _ & FKA & (cf & IC & VS) & _).
    pose proof (FKA _ IC) as VB.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in VB.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024)) in BK.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold SAU_DS_FRAME in SP. unfold ARM_STACK_A in SPACE.
    unfold SAU_DS_LOC in O1. unfold SAU_DS_FKN in O2.
    assert (WA : warmLA (arm_ctxA F FB) FB W []).
    { clear - IV O1 O2 K LOW SPACE SP. induction IV as [|[l h] W C IV IH].
      - apply warmLA_nil.
      - unfold local53_iv in C; cbn [fst snd] in C. destruct C as [C|[C|C]].
        + apply warmLA_cons_loc; [unfold SAU_DS_LOC; lia|unfold SAU_DS_FKN; lia|exact IH].
        + apply warmLA_cons_locsh; [unfold A_FK_LSH_LO; lia|unfold A_FK_LSH_HI; lia|exact IH].
        + apply warmLA_cons_stk; [change (ac_lo F + 4096 <= l); lia|change (h <= ac_sp F); lia|exact IH]. }
    assert (D : forall a n, (a+n <= FB+off \/ FB+off+4 <= a) ->
          (a+n <= shadow_of FB+k \/ shadow_of FB+k+1 <= a) ->
          (a+n <= ac_s1 F-16 \/ ac_s1 F <= a) -> disjoint_from W a n).
    { clear - IV. intros a n P Q R. induction IV as [|[l h] W C IV IH]; cbn; [exact I|].
      split; [unfold local53_iv in C; cbn [fst snd] in C; lia|exact IH]. }
    assert (SI : scr_ivsA LA []) by (intros iv H; inversion H).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk in BK, VB.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK, VB.
    Local Ltac geom53 := rewrite ?ShzArithA.shadow_of_div in *; unfold V_A, SAU_V_OFF, SAU_V_SIZE, SHB, HIGHMEM_LO, ARM_STACK_A in *; Z.div_mod_to_equations; lia.
    assert (IMG : forall a n, a+n <= AddrAUS.img_hi -> disjoint_from W a n) by (intros; apply D; geom53).
    assert (OUT : forall x, 0 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI -> outside W x).
    { intros x X. eapply (disjoint_outside W 0 AddrAUS.img_hi); [apply IMG; lia|exact X]. }
    assert (DSH : disjoint_from W (shadow_of (ac_sp F - ARM_STACK_A)) (Z.of_nat (nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A))).
    { rewrite ShzArithA.nshz_val by (unfold ARM_STACK_A; lia). apply D; geom53. }
    assert (DB : forall b, In b LA -> disjoint_from W (ab3_addr b) (ab3_size b)).
    { intros b Hb. assert (IN : In b (ac_lb (arm_ctxA F FB) ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; auto).
      destruct (blkA_range AI (ac_L (arm_ctxA F FB)) RNG (psa_m s) (arm_ctxA F FB) LA LBL m b HP IN) as (BB & BS & BT).
      assert (FBK : true = true -> In (ds_fkblkA FB) (ac_fk (arm_ctxA F FB)) /\ FB mod 32 = 0 /\ FB <> ac_fr (arm_ctxA F FB)).
      { intro. split; [exact FBI|]. split; [clear - F64; Z.div_mod_to_equations; lia|exact NE]. }
      assert (BD : ab3_addr b + ab3_size b <= FB \/ FB + 1024 <= ab3_addr b)
        by (eapply FBL_apart_blk with (F := arm_ctxA F FB) (LA := LA) (LBL := LBL) (s := s) (RNG := RNG) (m := m) (loc := true); [exact HP|exact FBK|reflexivity|exact IN]).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BB.
      apply D; geom53. }
    eapply (ArmFrameKitSA.arm_close_loc_imgSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG d d s s m m' W [] c c LA LBL errv lo mid sv);
      try exact OK; try exact F64; try exact MO; try exact LEN; try exact DF; try exact HD; try exact MU; try exact WM; try exact WA; try exact SI; try exact MI; try reflexivity; try exact REL; try exact WF; try exact OUT; try exact GZ.
    - exact BK.
    - apply D; geom53.
    - apply D; geom53.
    - eapply A_dkitF.stk_wmonoA; [exact ST|geom53|exact WM].
    - eapply A_hsiteSA.stdout_file_munchA; [exact SO|exact MU|exact WM|apply IMG; vm_compute; congruence|apply IMG; vm_compute; congruence].
    - eapply ASpPresSAU.shz0_munchA; [exact SZ|exact MU|exact DSH].
    - eapply A_hsiteSA.scratch_okA_munchA; [exact SCR|reflexivity|exact MU|exact WM|apply IMG; vm_compute; congruence|apply IMG; vm_compute; congruence|apply IMG; vm_compute; congruence|apply IMG; vm_compute; congruence|exact DB].
    - unfold VAT. eapply rw_cells_transport; [exact V|exact MU|exact WM|]. rewrite vcells_size. change (disjoint_from W (V_A F) SAU_V_SIZE). apply D; geom53.
  Qed.
End Local53.
