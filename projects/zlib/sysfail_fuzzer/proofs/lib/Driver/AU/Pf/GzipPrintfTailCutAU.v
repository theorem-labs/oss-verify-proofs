(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU.


From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts GzWriteRun GzVprintfRunW6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzLeafRebuildAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzLeafKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzVprintfSAU GzDpostSeqAU GzWriteDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunCPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzVprintfPhasesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfErrorStepAU GzipPrintfTailWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzVprintfKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfEntryWalkAU GzipPrintfHeadStepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA GzFpKeepSAU GzRclientLawsAU ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AMallocTail F_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA2S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzPrintf_m.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
Module HRF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunFacts.
Module TVW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzVprintfRunW6.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation SMZ A := (ZIface.SM ZHooksS.zgS A).

 
 
 
Lemma gzv_tl_s64_smallA : forall x, 0 <= x < 2^63 -> SysState.s64 x = x.
Proof.
  intros x H. unfold SysState.s64, SysState.m64. rewrite Z.mod_small by lia.
  rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
Qed.

Lemma gzv_tl_adv_plainA : forall g r, 0 <= gz_avail_in g + r < 2^32 -> 0 <= gz_pos g + r < 2^63 ->
  GzVprintfKitAU.gzv_tl_advA g r = gz_set_pos (gz_pos g + r) (gz_set_avail_in (gz_avail_in g + r) g).
Proof.
  intros g r HA HP. unfold GzVprintfKitAU.gzv_tl_advA. rewrite gzv_tl_s64_smallA by exact HP. unfold SysState.m32.
  rewrite (Z.mod_small (gz_avail_in g + r)) by lia. reflexivity.
Qed.

Lemma gzv_tl_undo_plainA : forall g r, 0 <= gz_avail_in g - r < 2^32 -> 0 <= gz_pos g - r < 2^63 ->
  GzVprintfKitAU.gzv_tl_undoA g r = gz_set_pos (gz_pos g - r) (gz_set_avail_in (gz_avail_in g - r) g).
Proof.
  intros g r HA HP. unfold GzVprintfKitAU.gzv_tl_undoA. rewrite gzv_tl_s64_smallA by exact HP. unfold SysState.m32.
  rewrite (Z.mod_small (gz_avail_in g - r)) by lia. reflexivity.
Qed.

 
Lemma gzv_tl_k_runLA : forall g0 r v g3 kept, TVW.vw_post g0 (v, g3) kept -> gz_size g0 <> 0 -> 0 < r ->
  r < gz_size g0 -> gz_avail_in g0 <= gz_size g0 + r ->
  HRF.gz_runL 1 1 ZHooksD.G0 (GzVprintfKitAU.gzv_tl_kA r (v, g3)) (gz_blks g3) (fun _ _ => True).
Proof.
  intros g0 r v g3 kept (P2 & W2' & SF2 & AV2 & V01 & V0 & V1 & SZ2 & E2 & PO2 & SK2 & HV2) S0 R0 RS AS.
  cbn [fst snd] in *. unfold GzVprintfKitAU.gzv_tl_kA.
  destruct (Z.eqb_spec v 1) as [Ev | Ev].
  - destruct (V1 Ev) as (NX2 & SL2).
    assert (SZ2' : gz_size g3 <> 0) by lia.
    assert (W2 : 2 * gz_want g3 <= 8388640) by (destruct W2' as [(_ & _ & W2 & _) _]; exact W2).
    assert (WS2 : gz_size g3 = gz_want g3) by exact (TVW.vw_wokwc_size g3 W2' SZ2').
    assert (AV3 : SysState.m32 (gz_avail_in g3 - r) = gz_avail_in g3 - r).
    { unfold SysState.m32. apply Z.mod_small. lia. }
    assert (WW3 : GzWriteRun.gz_wokw (GzVprintfKitAU.gzv_tl_undoA g3 r)).
    { unfold GzVprintfKitAU.gzv_tl_undoA. apply TVW.vw_wokwc_strict.
      - rewrite AV3. exact (TVW.vw_wokwc_setavail g3 0 (gz_avail_in g3 - r) _ W2' SZ2' NX2 ltac:(lia) ltac:(lia) ltac:(lia)).
      - intros _. cbn [gz_set_pos gz_set_avail_in gz_next_in gz_avail_in gz_size]. split.
        + intros a E. exfalso. rewrite NX2 in E. discriminate E.
        + intros q' E _. rewrite NX2 in E. injection E as <-. rewrite AV3. lia. }
    destruct (negb (gz_again (GzVprintfKitAU.gzv_tl_undoA g3 r) =? 0)).
    + change (gz_blks g3) with (gz_blks (GzVprintfKitAU.gzv_tl_undoA g3 r)).
      eapply (HRF.gz_runL_weaken 1 1 1 1); [lia | lia | intros p k _; exact I | apply TVW.vw_stall_runL].
      * destruct WW3 as (_ & HX & _). exact HX.
      * destruct WW3 as (_ & _ & _ & HPO). exact HPO.
    + apply HRF.gz_runL_ret; [lia | lia | exact I].
  - destruct (negb (gz_err g3 =? Z_OK) && (gz_again g3 =? 0));
      (apply HRF.gz_runL_ret; [lia | lia | exact I]).
Qed.

 
 
 


Definition gzv_c0A (g : gzst) (oa nx : Z) (pad1 : list byte) : list cell :=
  [GzStateP.c4 (gz_have g); CB 4 pad1; GzStateP.c8 (if GzStateP.gz_next_live g then oa + gz_next g else nx)].
Definition gzv_c1A (g : gzst) (pa ma ia oa st jk hw ef rs fn : Z) (pad2 : list byte) : list cell :=
  [GzStateP.c4 (gz_mode g); GzStateP.c4 (gz_fd g); GzStateP.c8 pa; GzStateP.c4 (gz_size g); GzStateP.c4 (gz_want g);
   GzStateP.c8 ia; GzStateP.c8 oa; GzStateP.c4 (gz_direct g);
   GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk);
   GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw); GzStateP.c4 (gz_again g);
   GzStateP.c8 (GzStateP.pick (GzStateP.gz_rd g) (gz_start g) st);
   GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) ef); GzStateP.c4 (gz_past g);
   GzStateP.c4 (gz_level g); GzStateP.c4 (gz_strategy g);
   GzStateP.c4 (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_reset g) rs);
   GzStateP.c4 (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_finish g) fn);
   GzStateP.c8 (gz_skip g); GzStateP.c4 (gz_err g); CB 4 pad2; GzStateP.c8 ma].
Definition gzv_c136A (g : gzst) (ia ni : Z) : cell :=
  GzStateP.c8 (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)).
Definition gzv_c2A (g : gzst) (oa no ao : Z) (zr1 zr2 : list byte) : list cell :=
  [CB 12 zr1; GzStateP.c8 (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no);
   GzStateP.c4 (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao); CB 76 zr2].

Lemma gzv_cells_splitA : forall g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 =
  gzv_c0A g oa nx pad1 ++ [GzStateP.c8 (gz_pos g)] ++ gzv_c1A g pa ma ia oa st jk hw ef rs fn pad2
  ++ [gzv_c136A g ia ni] ++ [GzStateP.c4 (gz_avail_in g)] ++ gzv_c2A g oa no ao zr1 zr2.
Proof. reflexivity. Qed.

Lemma gzv_c0A_zsize : forall g oa nx pad1, Z.of_nat (cells_size (gzv_c0A g oa nx pad1)) = 16.
Proof. reflexivity. Qed.
Lemma gzv_c1A_zsize : forall g pa ma ia oa st jk hw ef rs fn pad2,
  Z.of_nat (cells_size (gzv_c1A g pa ma ia oa st jk hw ef rs fn pad2)) = 112.
Proof. reflexivity. Qed.
Lemma gzv_c2A_zsize : forall g oa no ao zr1 zr2, Z.of_nat (cells_size (gzv_c2A g oa no ao zr1 zr2)) = 100.
Proof. reflexivity. Qed.
Lemma gzv_c136A_zsize : forall g ia ni, Z.of_nat (cells_size [gzv_c136A g ia ni]) = 8.
Proof. reflexivity. Qed.
Lemma gzv_c8_zsize : forall v, Z.of_nat (cells_size [GzStateP.c8 v]) = 8.
Proof. reflexivity. Qed.
Lemma gzv_c4_zsize : forall v, Z.of_nat (cells_size [GzStateP.c4 v]) = 4.
Proof. reflexivity. Qed.

 
Lemma gzv_cells_getA : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsAUS m (p + 16) [C8 (Z_to_bv 64 (gz_pos g))]
  /\ rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 (gz_avail_in g))].
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc.
  rewrite gzv_cells_splitA in Hc.
  apply Startup_kit.rw_cells_app in Hc as [_ R1]. rewrite gzv_c0A_zsize in R1.
  apply Startup_kit.rw_cells_app in R1 as [HP R2]. rewrite gzv_c8_zsize in R2.
  apply Startup_kit.rw_cells_app in R2 as [_ R3]. rewrite gzv_c1A_zsize in R3.
  apply Startup_kit.rw_cells_app in R3 as [_ R4]. rewrite gzv_c136A_zsize in R4.
  apply Startup_kit.rw_cells_app in R4 as [HA _].
  split; [exact HP |].
  replace (p + 144) with (p + 16 + 8 + 112 + 8) by lia. exact HA.
Qed.

 
Lemma gzv_cells_eaA : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsAUS m (p + 76) [C4 (Z_to_bv 64 (gz_again g))]
  /\ rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 (gz_err g))].
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc.
  split.
  - pose proof Hc as C1. unfold GzStateP.gz_cells in C1.
    match type of C1 with rw_cells ?segs ?m0 ?a ?cs =>
      apply (proj1 (Malloc_ifaceP.rw_cells_app segs m0 a (firstn 14 cs) (skipn 14 cs))) in C1 end.
    destruct C1 as [_ C1]. cbn [firstn skipn cells_size csize GzStateP.c4 GzStateP.c8] in C1.
    match type of C1 with rw_cells _ _ ?a _ => replace a with (p + 76) in C1 by lia end.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 76) [C4 (Z_to_bv 64 (gz_again g))] _)) in C1.
    exact (proj1 C1).
  - pose proof Hc as C1. unfold GzStateP.gz_cells in C1.
    match type of C1 with rw_cells ?segs ?m0 ?a ?cs =>
      apply (proj1 (Malloc_ifaceP.rw_cells_app segs m0 a (firstn 23 cs) (skipn 23 cs))) in C1 end.
    destruct C1 as [_ C1]. cbn [firstn skipn cells_size csize GzStateP.c4 GzStateP.c8] in C1.
    match type of C1 with rw_cells _ _ ?a _ => replace a with (p + 120) in C1 by lia end.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 120) [C4 (Z_to_bv 64 (gz_err g))] _)) in C1.
    exact (proj1 C1).
Qed.



Lemma gzv_cells_setA : forall (m m' : mem) p g g' pa ma ia oa nx st jk hw ef rs fn ni ni' no ao pad1 pad2 zr1 zr2,
  0 <= p -> p + 248 <= 2^64 ->
  rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  gzv_c0A g' oa nx pad1 = gzv_c0A g oa nx pad1 ->
  gzv_c1A g' pa ma ia oa st jk hw ef rs fn pad2 = gzv_c1A g pa ma ia oa st jk hw ef rs fn pad2 ->
  gzv_c136A g' ia ni' = gzv_c136A g ia ni ->
  gzv_c2A g' oa no ao zr1 zr2 = gzv_c2A g oa no ao zr1 zr2 ->
  munch [(p + 144, p + 148); (p + 16, p + 24)] m m' -> wmono psegsAUS m m' ->
  rw_cells psegsAUS m' (p + 144) [C4 (Z_to_bv 64 (gz_avail_in g'))] ->
  rw_cells psegsAUS m' (p + 16) [C8 (Z_to_bv 64 (gz_pos g'))] ->
  rw_cells psegsAUS m' p (GzStateP.gz_cells g' pa ma ia oa nx st jk hw ef rs fn ni' no ao pad1 pad2 zr1 zr2).
Proof.
  intros m m' p g g' pa ma ia oa nx st jk hw ef rs fn ni ni' no ao pad1 pad2 zr1 zr2 P0 P1 Hc E0 E1 E136 E2 MU WM HA HP.
  assert (AG : forall A cs, rw_cells psegsAUS m A cs -> p <= A -> A + Z.of_nat (cells_size cs) <= p + 248 ->
                 (forall a, A <= a < A + Z.of_nat (cells_size cs) ->
                    (a < p + 16 \/ p + 24 <= a) /\ (a < p + 144 \/ p + 148 <= a)) ->
                 rw_cells psegsAUS m' A cs).
  { intros A cs H HA0 HA1 HX. apply (GzStateP.rw_cells_agree psegsAUS m m' A cs H WM).
    intros a Ha. apply MU. rewrite wa_unsigned by lia. cbn [outside].
    destruct (HX a Ha) as [X1 X2]. split; [lia | split; [lia | exact I]]. }
  rewrite gzv_cells_splitA in Hc. rewrite gzv_cells_splitA. rewrite E0, E1, E136, E2.
  apply Startup_kit.rw_cells_app in Hc as [C0 R1]. rewrite gzv_c0A_zsize in R1.
  apply Startup_kit.rw_cells_app in R1 as [_ R2]. rewrite gzv_c8_zsize in R2.
  apply Startup_kit.rw_cells_app in R2 as [C1 R3]. rewrite gzv_c1A_zsize in R3.
  apply Startup_kit.rw_cells_app in R3 as [C136 R4]. rewrite gzv_c136A_zsize in R4.
  apply Startup_kit.rw_cells_app in R4 as [_ C2]. rewrite gzv_c4_zsize in C2.
  apply Startup_kit.rw_cells_app. rewrite gzv_c0A_zsize. split.
  { apply (AG _ _ C0); rewrite ?gzv_c0A_zsize; [lia | lia | intros a Ha; lia]. }
  apply Startup_kit.rw_cells_app. rewrite gzv_c8_zsize. split; [exact HP |].
  apply Startup_kit.rw_cells_app. rewrite gzv_c1A_zsize. split.
  { apply (AG _ _ C1); rewrite ?gzv_c1A_zsize; [lia | lia | intros a Ha; lia]. }
  apply Startup_kit.rw_cells_app. rewrite gzv_c136A_zsize. split.
  { apply (AG _ _ C136); rewrite ?gzv_c136A_zsize; [lia | lia | intros a Ha; lia]. }
  apply Startup_kit.rw_cells_app. rewrite gzv_c4_zsize. split.
  { replace (p + 16 + 8 + 112 + 8) with (p + 144) by lia. exact HA. }
  { apply (AG _ _ C2); rewrite ?gzv_c2A_zsize; [lia | lia | intros a Ha; lia]. }
Qed.

 
Lemma gzv_c136_eqA : forall g g' ia ni ni', gz_avail_in g' <> 0 -> gz_next_in g' = gz_next_in g ->
  (gz_avail_in g = 0 -> ni = GzStateP.gz_ptr_val ia (gz_next_in g)) ->
  gzv_c136A g' ia ni' = gzv_c136A g ia ni.
Proof.
  intros g g' ia ni ni' A' NX NI. unfold gzv_c136A.
  destruct (Z.eqb_spec (gz_avail_in g') 0) as [E | _]; [contradiction |].
  destruct (Z.eqb_spec (gz_avail_in g) 0) as [E | _]; [rewrite (NI E) |]; rewrite NX; reflexivity.
Qed.

 
Lemma gzv_c136_setA : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 v,
  gz_avail_in g = 0 ->
  rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsAUS m (p + 136) [GzStateP.c8 v] ->
  rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn v no ao pad1 pad2 zr1 zr2).
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 v A0 Hc Hv.
  rewrite gzv_cells_splitA in Hc. rewrite gzv_cells_splitA.
  apply Startup_kit.rw_cells_app in Hc as [C0 R1]. rewrite gzv_c0A_zsize in R1.
  apply Startup_kit.rw_cells_app in R1 as [CP R2]. rewrite gzv_c8_zsize in R2.
  apply Startup_kit.rw_cells_app in R2 as [C1 R3]. rewrite gzv_c1A_zsize in R3.
  apply Startup_kit.rw_cells_app in R3 as [_ R4]. rewrite gzv_c136A_zsize in R4.
  apply Startup_kit.rw_cells_app. rewrite gzv_c0A_zsize. split; [exact C0 |].
  apply Startup_kit.rw_cells_app. rewrite gzv_c8_zsize. split; [exact CP |].
  apply Startup_kit.rw_cells_app. rewrite gzv_c1A_zsize. split; [exact C1 |].
  apply Startup_kit.rw_cells_app. rewrite gzv_c136A_zsize. split; [| exact R4].
  unfold gzv_c136A. rewrite A0. cbn [Z.eqb].
  replace (p + 16 + 8 + 112) with (p + 136) by lia. exact Hv.
Qed.



Lemma gzv_cells_niA : forall defrep infrep (m : mem) L p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  GzCallAU.gz_whinvA psegsAUS m L p g -> gz_size g <> 0 -> GzLeafStateAU.gzrestA defrep infrep m L p g pa ma ia oa ->
  exists ni', rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni' no ao pad1 pad2 zr1 zr2)
              /\ (gz_avail_in g = 0 -> ni' = GzStateP.gz_ptr_val ia (gz_next_in g)).
Proof.
  intros defrep infrep m L p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc (_ & H136) Hs
    (_ & _ & _ & _ & Hbuf & _).
  destruct (Z.eq_dec (gz_avail_in g) 0) as [A0 | A0].
  - destruct (H136 Hs) as (b & s & k & Hin & Hk & C).
    assert (Hb : GzStateP.gz_bufs g = true)
      by (unfold GzStateP.gz_bufs; apply negb_true_iff; apply Z.eqb_neq; exact Hs).
    destruct (Hbuf Hb) as [Hi _]. rewrite Hin in Hi. destruct Hi as ((k' & Hk' & HA & _) & _).
    rewrite Hk in Hk'. injection Hk' as <-.
    exists (GzStateP.gz_ptr_val ia (gz_next_in g)). split; [| intros _; reflexivity].
    apply (gzv_c136_setA m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ A0 Hc).
    rewrite <- HA. exact C.
  - exists ni. split; [exact Hc | intros E; exfalso; exact (A0 E)].
Qed.

 
 
 
 
Lemma gzv_gzrest_advA : forall defrep infrep (m : mem) L p g pa ma ia oa q r pos' b s k,
  GzLeafStateAU.gzrestA defrep infrep m L p g pa ma ia oa -> gz_size g <> 0 ->
  gz_next_in g = GpBuf q -> 0 <= q -> 0 <= gz_avail_in g -> 0 < r ->
  gz_in g = Some (b, s) -> L b = Some k -> q + gz_avail_in g + r <= Z.of_nat (length s) ->
  (exists j1 j2, rw_cells psegsAUS m (LibBlkMapA.ab3_addr k)
     [CB (Z.to_nat q) j1;
      CB (Z.to_nat (gz_avail_in g + r)) (GzStateP.zbytes (gz_slice s q (q + gz_avail_in g + r)));
      CB (length s - Z.to_nat (q + gz_avail_in g + r)) j2]) ->
  GzLeafStateAU.gzrestA defrep infrep m L p (gz_set_pos pos' (gz_set_avail_in (gz_avail_in g + r) g)) pa ma ia oa.
Proof.
  intros defrep infrep m L p g pa ma ia oa q r pos' b s k (Hpb & Hpc & Hpsh & Hmsg & Hbuf & Hs) SZ NX Q0 A0 R0 Hin Hk
    LEN (j1 & j2 & C).
  assert (Hb : GzStateP.gz_bufs g = true)
    by (unfold GzStateP.gz_bufs; apply negb_true_iff; apply Z.eqb_neq; exact SZ).
  destruct (Hbuf Hb) as [Hi Ho]. rewrite Hin in Hi. destruct Hi as ((k' & Hk' & HA & Hn) & _ & _ & _ & HSH).
  rewrite Hk in Hk'. injection Hk' as <-.
  split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hpsh|]. split; [exact Hmsg|]. split; [| exact Hs].
  intros _. split; [| exact Ho].
  change (gz_in (gz_set_pos pos' (gz_set_avail_in (gz_avail_in g + r) g))) with (gz_in g). rewrite Hin.
  unfold gz_in_live. change (gz_next_in (gz_set_pos pos' (gz_set_avail_in (gz_avail_in g + r) g))) with (gz_next_in g).
  change (gz_avail_in (gz_set_pos pos' (gz_set_avail_in (gz_avail_in g + r) g))) with (gz_avail_in g + r).
  rewrite NX. replace (gz_avail_in g + r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [fst snd].
  split; [exists k; split; [exact Hk | split; [exact HA | exact Hn]]|].
  split; [lia|]. split; [lia|]. split; [| exact HSH].
  exists j1, j2. rewrite <- HA.
  replace (q + (gz_avail_in g + r) - q) with (gz_avail_in g + r) by lia.
  replace (q + (gz_avail_in g + r)) with (q + gz_avail_in g + r) by lia. exact C.
Qed.

Lemma gzv_firstn_addA : forall {A} n k (l : list A), firstn (n + k) l = firstn n l ++ firstn k (skipn n l).
Proof.
  induction n as [|n IH]; intros k l; [reflexivity|].
  destruct l as [|x l]; [destruct k; reflexivity | cbn [firstn skipn Nat.add app]; rewrite IH; reflexivity].
Qed.

 
Lemma gzv_rw_cells_rebytesA : forall (m : mem) A cs cs', rw_cells psegsAUS m A cs -> cells_wf cs' ->
  cells_bytes cs' = cells_bytes cs -> rw_cells psegsAUS m A cs'.
Proof.
  intros m A cs cs' [[Hw Hb] Hwr] Hw' Heq. split; [split; [exact Hw'| rewrite Heq; exact Hb]|].
  rewrite <- (cells_bytes_length cs') by exact Hw'. rewrite Heq, (cells_bytes_length cs Hw). exact Hwr.
Qed.

 
Lemma gzv_buf_ok_shrinkA : forall (m : mem) L o a lo hi hi',
  GzLeafStateAU.buf_okA m L o a lo hi -> lo <= hi' <= hi -> GzLeafStateAU.buf_okA m L o a lo hi'.
Proof.
  intros m L [[b s]|] a lo hi hi' H R; [| exact I].
  destruct H as (Hb & Hl & Hh & (j1 & j2 & C) & HS).
  split; [exact Hb|]. split; [lia|]. split; [lia|]. split; [| exact HS].
  pose proof C as ((Cwf & _) & _). cbn [cells_wf cell_wf] in Cwf. destruct Cwf as (Lj1 & LX & Lj2 & _).
  exists j1, (GzStateP.zbytes (gz_slice s hi' hi) ++ j2).
  apply (gzv_rw_cells_rebytesA m a _ _ C).
  - cbn [cells_wf cell_wf]. split; [exact Lj1|].
    split; [| split; [| exact I]].
    + unfold GzStateP.zbytes, gz_slice. rewrite length_map, length_firstn, length_skipn. lia.
    + rewrite length_app. unfold GzStateP.zbytes, gz_slice. rewrite length_map, length_firstn, length_skipn, Lj2. lia.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. f_equal. rewrite app_assoc. f_equal.
    unfold GzStateP.zbytes, gz_slice. rewrite <- map_app. f_equal.
    replace (Z.to_nat hi') with (Z.to_nat (hi' - lo) + Z.to_nat lo)%nat by lia.
    rewrite <- skipn_skipn, <- gzv_firstn_addA.
    replace (Z.to_nat (hi' - lo) + Z.to_nat (hi - hi'))%nat with (Z.to_nat (hi - lo)) by lia. reflexivity.
Qed.

 
Lemma gzv_gzrest_undoA : forall defrep infrep (m : mem) L p g pa ma ia oa r pos',
  GzLeafStateAU.gzrestA defrep infrep m L p g pa ma ia oa -> gz_next_in g = GpBuf 0 -> 0 < r < gz_avail_in g ->
  GzLeafStateAU.gzrestA defrep infrep m L p (gz_set_pos pos' (gz_set_avail_in (gz_avail_in g - r) g)) pa ma ia oa.
Proof.
  intros defrep infrep m L p g pa ma ia oa r pos' (Hpb & Hpc & Hpsh & Hmsg & Hbuf & Hs) NX R.
  split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hpsh|]. split; [exact Hmsg|]. split; [| exact Hs].
  intros Hb. destruct (Hbuf Hb) as [Hi Ho]. split; [| exact Ho].
  change (gz_in (gz_set_pos pos' (gz_set_avail_in (gz_avail_in g - r) g))) with (gz_in g).
  unfold gz_in_live in *.
  change (gz_next_in (gz_set_pos pos' (gz_set_avail_in (gz_avail_in g - r) g))) with (gz_next_in g).
  change (gz_avail_in (gz_set_pos pos' (gz_set_avail_in (gz_avail_in g - r) g))) with (gz_avail_in g - r).
  rewrite NX in *. replace (gz_avail_in g =? 0) with false in Hi by (symmetry; apply Z.eqb_neq; lia).
  replace (gz_avail_in g - r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [fst snd] in *.
  apply (gzv_buf_ok_shrinkA m L _ ia 0 (0 + gz_avail_in g) (0 + (gz_avail_in g - r)) Hi). lia.
Qed.

 
Lemma gzv_same_blocks_setA : forall g pos' av',
  GzStateRebuildP.gz_same_blocks g (gz_set_pos pos' (gz_set_avail_in av' g)).
Proof. intros g pos' av'. unfold GzStateRebuildP.gz_same_blocks. repeat (split; [reflexivity|]). left. reflexivity. Qed.

 
Lemma gzv_ranges_setA : forall g pos' av', gz_ranges g -> gz_s64 pos' -> gz_u32 av' ->
  (0 <= gz_skip g /\ 0 <= pos' + gz_have g) /\ pos' + gz_skip g + gz_have g <= 2^63 - 1 ->
  gz_ranges (gz_set_pos pos' (gz_set_avail_in av' g)).
Proof.
  intros g pos' av' (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18
                   & H19 & H20 & H21 & H22 & H23) HP HA HB.
  unfold gz_ranges.
  cbn [gz_set_pos gz_set_avail_in gz_have gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again
       gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out].
  refine (conj H1 (conj HP (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
           (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj HA (conj H21
           (conj H22 _)))))))))))))))))))))).
  unfold gz_posbound, GZ_OFF_MAX. cbn [gz_set_pos gz_set_avail_in gz_have gz_pos gz_skip]. exact HB.
Qed.

 
Lemma gzv_fp_setA : forall (L : N -> option ablk3) p g pos' av' a,
  GzStateBlkA.gzfpA L p (gz_set_pos pos' (gz_set_avail_in av' g)) a <-> GzStateBlkA.gzfpA L p g a.
Proof. intros L p g pos' av' a. reflexivity. Qed.

 
Lemma gzv_lookup_inA : forall (bl : list (N * (aptrA * Z))) (x : N) (e : aptrA * Z),
  ZHooksD.blk_lookup x bl = Some e -> In x (map fst bl).
Proof.
  induction bl as [| [b e'] bl IH]; intros x e H; cbn [ZHooksD.blk_lookup] in H; [discriminate H |].
  cbn [map fst In]. revert H. destruct (N.eqb_spec b x) as [Hb | Hb]; intros H; [left; exact Hb | right; exact (IH x e H)].
Qed.

 
Lemma gzv_lpin_keepA : forall (LOCPS : Z) (m m' : mem) (tp : word) (W : list (Z * Z)),
  GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
  munch W m m' -> wmono psegsAUS m m' ->
  (forall a, bv_unsigned tp - 48 <= a < bv_unsigned tp - 40 \/ LOCPS + 40 <= a < LOCPS + 48 -> outside W a) ->
  GzCallAU.gz_locale_pinA psegsAUS LOCPS m' tp.
Proof.
  intros LOCPS m m' tp W (T & LR & C1 & (c & C2) & R) MU WM HO.
  pose proof (DrvAgree.magree_of_munch psegsAUS W m m' MU WM) as MG.
  split; [exact T |]. split; [exact LR |]. split; [| split; [exists c | exact R]].
  - destruct C1 as (Hwf & HB). split; [exact Hwf |].
    apply (DrvAgree.bytes_at_magree psegsAUS _ m m' _ _ MG HB).
    intros a Ha. apply HO. left. cbn in Ha. lia.
  - destruct C2 as (Hwf & HB). split; [exact Hwf |].
    apply (DrvAgree.bytes_at_magree psegsAUS _ m m' _ _ MG HB).
    intros a Ha. apply HO. right. cbn in Ha. lia.
Qed.

 
 
 
 
Lemma gzv_tl_globs_imgA : forall P k,
  In (P, k) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.ASAN_GLOBALS_A -> P + k <= AddrAUS.img_hi.
Proof.
  intros P k H.
  assert (F : forallb (fun pk : Z * Z => Z.leb (fst pk + snd pk) AddrAUS.img_hi)
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.ASAN_GLOBALS_A = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in F. specialize (F _ H). cbn [fst snd] in F. apply Z.leb_le in F. exact F.
Qed.

 
Lemma gzv_tl_to_ablockA : forall k : ablk3,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock k = GzCallAU.to_ablockS k.
Proof. intros k. reflexivity. Qed.

Section GzVprintfTailKeepA.
  Context {rc : runConstT}.

  

  Lemma gzv_tl_keepA : forall (m m' : mem) (Lm : N -> option ablk3) p g (LBs : list ablk3),
    munch [(p + 144, p + 148); (p + 16, p + 24)] m m' ->
    GzStateBlkA.gz_in_heapA Lm g LBs ->
    (forall k, In k LBs ->
       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    GzStateBlkA.gz_apartA Lm g p -> amem_rng p 248 -> 0 <= p -> p + 248 <= ATOP ->
    GzLeafRebuildAU.gz_stw_keepA Lm p g m m'.
  Proof.
    intros m m' Lm p g LBs MU HIH HB Hap RV HP0 HPB.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (OWN : forall b k a, In b (GzStateBlkA.gz_ownedA g) -> Lm b = Some k ->
              LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
              0 <= a < ATOP /\ (a < p \/ p + 248 <= a)).
    { intros b k a Hb Hk Hr.
      assert (Hbb : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
      destruct HIH as (_ & HIN & _). destruct (HIN b Hbb) as (k' & Hk' & Hin'). rewrite Hk in Hk'. injection Hk' as <-.
      destruct (HB k Hin') as (K0 & K1 & K2). pose proof (Hap b k Hb Hk). lia. }
    assert (OWN0 : forall b k, In b (GzStateBlkA.gz_ownedA g) -> Lm b = Some k ->
              0 <= LibBlkMapA.ab3_addr k <= ATOP).
    { intros b k Hb Hk.
      assert (Hbb : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
      destruct HIH as (_ & HIN & _). destruct (HIN b Hbb) as (k' & Hk' & Hin'). rewrite Hk in Hk'. injection Hk' as <-.
      destruct (HB k Hin') as (K0 & K1 & K2). lia. }
     
    assert (SH : forall a, 0 <= a <= ATOP -> m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros a Ha. apply MU. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite wa_unsigned by (Z.div_mod_to_equations; lia).
      unfold amem_rng, SHB, HIGHMEM_LO in RV.
      cbn [outside]. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    split; [| split].
    - intros a [Hp|(b & k & Hb & Hk & Hr)] Hw.
      + apply MU. rewrite wa_unsigned by lia. unfold GzStateP.gz_state_w in Hw.
        cbn [outside]. repeat split; try exact I; lia.
      + destruct (OWN b k a Hb Hk Hr) as (R1 & R2). apply MU. rewrite wa_unsigned by lia.
        cbn [outside]. repeat split; try exact I; lia.
    - intros a [Hp|(b & k & Hb & Hk & Hr)]; apply SH; [lia|].
      destruct (OWN b k a Hb Hk Hr) as (R1 & R2). lia.
    - intros b k Hb Hk. apply SH. exact (OWN0 b k Hb Hk).
  Qed.
End GzVprintfTailKeepA.

 
 
 
Section GzVprintfTailWcA.
  Context {rc : runConstT}.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis FDK : GzLeafKeepAU.GZA_DEFREP_HEAP_KEEP gz_defrep.
  Hypothesis FIK : GzLeafKeepAU.GZA_INFREP_HEAP_KEEP gz_infrep.

  

  Lemma gzv_tl_whcA : forall (m m' : mem) (d : DSA) (LBL : list ablk3) (p : Z) (g : gzst) (q r : Z),
    GzWriteSAU.gz_whandleAU gz_defrep gz_infrep m d LBL p g -> gz_size g <> 0 ->
    gz_next_in g = GpBuf q -> 0 <= q -> q + gz_avail_in g + r <= 2 * gz_want g -> 0 < r ->
    gz_avail_in g + r < 2 ^ 31 -> gz_pos g + gz_skip g + gz_have g + r <= 2 ^ 63 - 1 ->
    (forall b s k, gz_in g = Some (b, s) -> LibBlkMapA.bmapA (DState.d_blocks d) LBL b = Some k ->
       exists j1 j2, rw_cells psegsAUS m (LibBlkMapA.ab3_addr k)
         [CB (Z.to_nat q) j1;
          CB (Z.to_nat (gz_avail_in g + r)) (GzStateP.zbytes (gz_slice s q (q + gz_avail_in g + r)));
          CB (length s - Z.to_nat (q + gz_avail_in g + r)) j2]) ->
    (forall k, In k LBL ->
       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    0 < p -> p + 248 <= ATOP ->
    munch [(p + 144, p + 148); (p + 16, p + 24)] m m' -> wmono psegsAUS m m' ->
    rw_cells psegsAUS m' (p + 144) [C4 (Z_to_bv 64 (gz_avail_in g + r))] ->
    rw_cells psegsAUS m' (p + 16) [C8 (Z_to_bv 64 (gz_pos g + r))] ->
    GzWriteSAU.gz_whandle_cAU gz_defrep gz_infrep m' d LBL p
      (gz_set_pos (gz_pos g + r) (gz_set_avail_in (gz_avail_in g + r) g)).
  Proof.
    intros m m' d LBL p g q r (MD & REP & HV & WI & IH) SZ NX Q0 QW R0 AVB POB LIVE HB P0 PB MU WM HA HP.
    set (L := LibBlkMapA.bmapA (DState.d_blocks d) LBL) in *.
    set (g' := gz_set_pos (gz_pos g + r) (gz_set_avail_in (gz_avail_in g + r) g)).
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    pose proof REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg & Hrest & Hbf & Hmd & Hap & (AL & SZh & RV)).
    pose proof Hrg as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18
                       & H19 & H20 & H21 & H22 & H23).
    unfold gz_u32 in H20. unfold gz_posbound, GZ_OFF_MAX in H23.
    pose proof WI as (W & H136).
    destruct (H136 SZ) as (b & s & k & Hin & Hk & C136).
    assert (Wc : GzWriteRun.gz_wokwc g) by exact (GzWriteRun.gz_wokw_wokwc g W).
    assert (LENs : Z.of_nat (length s) = 2 * gz_want g).
    { destruct Wc as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & S1) & _).
      destruct (S1 SZ) as (_ & (b0 & bs0 & Hin0 & Hl0 & _) & _).
      rewrite Hin in Hin0. injection Hin0 as <- <-. unfold GzWrite_m.zlen in Hl0. exact Hl0. }
     
    destruct (gzv_cells_niA gz_defrep gz_infrep m L p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                Hc WI SZ Hrest) as (ni0 & Hc0 & NI0).
     
    assert (KP : GzLeafRebuildAU.gz_stw_keepA L p g m m')
      by exact (gzv_tl_keepA m m' L p g LBL MU IH HB Hap RV ltac:(lia) PB).
    split; [exact MD |].
    split.
    { apply (GzLeafRebuildAU.gzrepA_rebuild gz_defrep gz_infrep m m' L p g g' pa ma ia oa nx st jk hw ef rs fn ni0 no ao
               pad1 pad2 zr1 zr2).
      - apply GzLeafKeepAU.gz_defrep_frame_of_keepA. exact FDK.
      - apply GzLeafKeepAU.gz_infrep_frame_of_keepA. exact FIK.
      - exact REP.
      - apply gzv_same_blocks_setA.
      - apply (gzv_gzrest_advA gz_defrep gz_infrep m L p g pa ma ia oa q r (gz_pos g + r) b s k Hrest SZ NX Q0
                 ltac:(lia) R0 Hin Hk ltac:(lia)).
        exact (LIVE b s k Hin Hk).
      - apply gzv_ranges_setA; [exact Hrg | unfold gz_s64; lia | unfold gz_u32; lia | lia].
      - exact Hbf.
      - exact Hmd.
      - exact LP1.
      - exact LP2.
      - exact LZ1.
      - exact LZ2.
      - exact WM.
      - exact KP.
      - apply (gzv_cells_setA m m' p g g' pa ma ia oa nx st jk hw ef rs fn ni0 ni0 no ao pad1 pad2 zr1 zr2);
          [lia | lia | exact Hc0 | reflexivity | reflexivity | | reflexivity | exact MU | exact WM | exact HA | exact HP].
        apply gzv_c136_eqA; [cbn [g' gz_set_pos gz_set_avail_in gz_avail_in]; lia | reflexivity | exact NI0]. }
    split; [exact HV |].
    split.
    { split.
      - exact (TVW.vw_wokwc_setavail g q (gz_avail_in g + r) (gz_pos g + r) Wc SZ NX Q0 ltac:(lia) ltac:(lia)).
      - intros _. exists b, s, k. split; [exact Hin |]. split; [exact Hk |].
        apply (GzStateP.rw_cells_agree psegsAUS m m' (p + 136) _ C136 WM).
        intros a Ha. cbn in Ha. apply MU. rewrite wa_unsigned by lia.
        cbn [outside]. split; [lia | split; [lia | exact I]]. }
    exact IH.
  Qed.

  

  Lemma gzv_tl_undo_whA : forall (m m' : mem) (d : DSA) (LBL : list ablk3) (p : Z) (g : gzst) (r : Z),
    GzWriteSAU.gz_whandle_cAU gz_defrep gz_infrep m d LBL p g -> 0 < gz_size g ->
    gz_next_in g = GpBuf 0 -> 0 < r -> r < gz_avail_in g -> gz_avail_in g - r <= gz_size g ->
    gz_avail_in g < 2 ^ 31 -> r <= gz_pos g ->
    (forall k, In k LBL ->
       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    0 < p -> p + 248 <= ATOP ->
    munch [(p + 144, p + 148); (p + 16, p + 24)] m m' -> wmono psegsAUS m m' ->
    rw_cells psegsAUS m' (p + 144) [C4 (Z_to_bv 64 (gz_avail_in g - r))] ->
    rw_cells psegsAUS m' (p + 16) [C8 (Z_to_bv 64 (gz_pos g - r))] ->
    GzWriteSAU.gz_whandleAU gz_defrep gz_infrep m' d LBL p
      (gz_set_pos (gz_pos g - r) (gz_set_avail_in (gz_avail_in g - r) g)).
  Proof.
    intros m m' d LBL p g r (MD & REP & HV & WI & IH) SZ NX R0 RA ASZ AVB RP HB P0 PB MU WM HA HP.
    set (L := LibBlkMapA.bmapA (DState.d_blocks d) LBL) in *.
    set (g5 := gz_set_pos (gz_pos g - r) (gz_set_avail_in (gz_avail_in g - r) g)).
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    pose proof REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg & Hrest & Hbf & Hmd & Hap & (AL & SZh & RV)).
    pose proof Hrg as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18
                       & H19 & H20 & H21 & H22 & H23).
    unfold gz_u32 in H20. unfold gz_posbound, GZ_OFF_MAX in H23.
    pose proof WI as (Wc & H136).
    assert (SZ0 : gz_size g <> 0) by lia.
    destruct (H136 SZ0) as (b & s & k & Hin & Hk & C136).
    assert (WSZ : gz_size g = gz_want g) by exact (TVW.vw_wokwc_size g Wc SZ0).
     
    assert (KP : GzLeafRebuildAU.gz_stw_keepA L p g m m')
      by exact (gzv_tl_keepA m m' L p g LBL MU IH HB Hap RV ltac:(lia) PB).
    split; [exact MD |].
    split.
    { apply (GzLeafRebuildAU.gzrepA_rebuild gz_defrep gz_infrep m m' L p g g5 pa ma ia oa nx st jk hw ef rs fn ni no ao
               pad1 pad2 zr1 zr2).
      - apply GzLeafKeepAU.gz_defrep_frame_of_keepA. exact FDK.
      - apply GzLeafKeepAU.gz_infrep_frame_of_keepA. exact FIK.
      - exact REP.
      - apply gzv_same_blocks_setA.
      - exact (gzv_gzrest_undoA gz_defrep gz_infrep m L p g pa ma ia oa r (gz_pos g - r) Hrest NX (conj R0 RA)).
      - apply gzv_ranges_setA; [exact Hrg | unfold gz_s64 in *; lia | unfold gz_u32; lia | lia].
      - exact Hbf.
      - exact Hmd.
      - exact LP1.
      - exact LP2.
      - exact LZ1.
      - exact LZ2.
      - exact WM.
      - exact KP.
      - apply (gzv_cells_setA m m' p g g5 pa ma ia oa nx st jk hw ef rs fn ni ni no ao pad1 pad2 zr1 zr2);
          [lia | lia | exact Hc | reflexivity | reflexivity | | reflexivity | exact MU | exact WM | exact HA | exact HP].
        apply gzv_c136_eqA; [cbn [g5 gz_set_pos gz_set_avail_in gz_avail_in]; lia | reflexivity | intros E; lia]. }
    split; [exact HV |].
    split.
    { split.
      - apply TVW.vw_wokwc_strict.
        + exact (TVW.vw_wokwc_setavail g 0 (gz_avail_in g - r) (gz_pos g - r) Wc SZ0 NX ltac:(lia) ltac:(lia) ltac:(lia)).
        + intros _. cbn [g5 gz_set_pos gz_set_avail_in gz_next_in gz_avail_in gz_size]. split.
          * intros a E. rewrite NX in E. discriminate E.
          * intros q' E _. rewrite NX in E. injection E as <-. lia.
      - intros _. exists b, s, k. split; [exact Hin |]. split; [exact Hk |].
        apply (GzStateP.rw_cells_agree psegsAUS m m' (p + 136) _ C136 WM).
        intros a Ha. cbn in Ha. apply MU. rewrite wa_unsigned by lia.
        cbn [outside]. split; [lia | split; [lia | exact I]]. }
    exact IH.
  Qed.
End GzVprintfTailWcA.

 
 
 
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation pargA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.parg.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfVacateSpecAU GzipRuntimePinAU GzipPrintfTailPinAU.
Section GzVprintfTailA.
  Context {rc : runConstT}.
   
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable LOCPS : Z.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A : Z).
  Variables (MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A : Z).
  Variable str_out : Z -> Z -> Prop.
  Variables (GZVACATE_DEPTH_A AMEMMOVE_DEPTH_A ICVSN_DEPTH_A : Z).
   
  Variable FOK : list Z -> list pargA -> list Z -> Z -> Prop.

  #[local] Notation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).
  #[local] Notation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Notation whandle_cA := (GzWriteSAU.gz_whandle_cAU gz_defrep gz_infrep).
  #[local] Notation lpinA := (GzCallAU.gz_locale_pinA psegsAUS LOCPS).
  #[local] Notation gzfpA := GzStateBlkA.gzfpA.
  #[local] Notation blocksA := GzCallAU.gz_blocksA.
  #[local] Notation STK := (GzVprintfSAU.GZVPRINTF_DEPTH_A DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A
                              GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A GZVACATE_DEPTH_A
                              AMEMMOVE_DEPTH_A ICVSN_DEPTH_A).
  #[local] Notation T_REST := (GzVprintfSAU.GZVACATE_TICKS_A + GzOpenS.GZERROR_TICKS).
  #[local] Notation VDEP := (GzipPrintfVacateSpecAU.GZVACATE_DEPTH_A DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A
                               GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A).
  #[local] Notation preA := (GzVprintfPhasesAU.gzv_preA AHEAPS sched_rep sched_fp rauxv_okA sys_preA errno_preA
                              errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS gz_defrep
                              gz_infrep gz_rhinv aclientS DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A
                              GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A str_out GZVACATE_DEPTH_A
                              AMEMMOVE_DEPTH_A ICVSN_DEPTH_A FOK).
  #[local] Notation midA := (GzVprintfPhasesAU.gzv_midA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
                              errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                              aresv_okS LOCPS gz_defrep gz_infrep aclientS DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A
                              TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A
                              GZVACATE_DEPTH_A AMEMMOVE_DEPTH_A ICVSN_DEPTH_A).

  #[local] Notation liftA := (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0).
  #[local] Notation POST := (GzVprintfSAU.gzv_postA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA
                              sys_fpA rt_cellsS glob_shzS gz_defrep gz_infrep gz_rhinv STK).
  #[local] Notation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Notation xsysA := (GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA).
  #[local] Notation whandleA := (GzWriteSAU.gz_whandleAU gz_defrep gz_infrep).
  #[local] Notation ahandleA := (GzWriteSAU.gz_ahandleAU gz_defrep gz_infrep gz_rhinv).

   
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
   
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.
  Hypothesis N_SYS : GzCallAU.GZA_SYS_NEXT psegsAUS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallAU.GZA_ERRNO_NEXT psegsAUS errno_preA errno_addrA.
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
  Hypothesis W_LOCALE : GzCallAU.GZA_LOCALE_WR psegsAUS AHEAPS RATPA.
  Hypothesis W_APRES : @GzCallAU.GZA_APRES_WR rc psegsAUS apresS.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallAU.GZA_APRES_MONO apresS.
  Hypothesis A_LIST : GzCallAU.GZA_APRES_LIST apresS.
  Hypothesis A_SHIFT : GzCallAU.GZA_APRES_SHIFT apresS.
  Hypothesis C_STKSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis C_HEAP : GzCallAU.GZA_ACLIENT_HEAP aclientS.
  Hypothesis X_STKSH : GzCallAU.GZA_XSYS_OFF_STKSH sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis LP_APRES : GzCallAU.GZA_LOCPIN_APRES psegsAUS apresS RATPA LOCPS.
  Hypothesis LP_XSYS : GzCallAU.GZA_LOCPIN_XSYS sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis E_ZAPART : GzCallAU.GZA_ERRNO_ZAPART errno_addrA RATPA.
  Hypothesis A_OFFX : GzCallAU.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis A_IDEQ : GzCallAU.GZA_AHEAP_ID_EQ AHEAPS.
  Hypothesis H_SSPC :
    (forall (LBs : list ablock) (sp a : Z),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard <= a
         < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard + 8 ->
       aclientS LBs sp a /\ ~ xsysA (Z_to_bv 64 RATPA) a)
    /\ (forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (i : Z),
       AHEAPS L RNG s LBs m ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp <= i
         < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp + 8 ->
       m (Mem.wa i) = None).
  Hypothesis A_NONCL : GzRclientLawsAU.GZA_APRES_NONCLIENT apresS aclientS.
   
  

  Hypothesis GZV_RO_WIN : forall m : mem, glob_shzS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m GzVprintfSAU.STALL_SA (Z.of_nat (length STALL_MSG) + 1).
  

  Hypothesis H_SYSWF : forall (m : mem) (s : SysState.sysS), sys_cellsA m s -> SysState.sys_wf s.
   
  Hypothesis HVAC : forall T : Z, GzWriteSAU.GZCOMP_TICKS_AU <= T ->
    @GzipPrintfVacateSpecAU.gz_vacate_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA
      sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep DEFL_DEPTH_A TMALLOC_DEPTH_A
      FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A T.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis pin_off : GzipRuntimePinAU.heap_law AHEAPS RATPA LOCPS.
  Hypothesis A_OFFLOC : GzCallAU.GZA_AHEAP_OFF_LOCALE AHEAPS RATPA LOCPS.
  Hypothesis FDK : GzLeafKeepAU.GZA_DEFREP_HEAP_KEEP gz_defrep.
  Hypothesis FIK : GzLeafKeepAU.GZA_INFREP_HEAP_KEEP gz_infrep.
   
  Hypothesis HVDEP : 128 + VDEP <= STK.
   
  Hypothesis H_AMEMEQ : AMEMMOVE_DEPTH_A = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzStackDepthsSA.AMEMMOVE_STACK_SA.
   
  Let H_CPRE : forall (Dc Tc T : Z) (L : alayout) (RNG : footprint) (m m1 : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra ra' sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop)
      (W : list (Z * Z)),
    call_preA STK T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    0 < Dc -> 128 + Dc <= STK -> Tc <= T -> bv_unsigned ra' mod 2 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m1 ->
    GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL FK) (bv_unsigned sp - 128) (bv_unsigned sp) X W ->
    Mem.mem_inv psegsAUS m1 -> stk psegsAUS m1 lo (bv_unsigned sp) ->
    call_preA Dc Tc L RNG m1 st d LB LBL FK ra' (Z_to_bv 64 (bv_unsigned sp - 128)) tp fc lo B.
  Proof. intros. eapply GzipPrintfErrorStepAU.gzv_callee_preA; eassumption. Defined.
  

  Hypothesis C_APRES : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis C_ABOVE : GzCallAU.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis X_BELOW : GzCallAU.GZA_XSYS_BELOW sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis A_OFFSH : GzCallAU.GZA_AHEAP_OFF_SHADOW AHEAPS.
  

  Hypothesis A_BLKEQ : GzCallAU.GZA_AHEAP_BLK_EQ AHEAPS.
  Hypothesis A_PNODUP : GzFpKeepSAU.GZA_AHEAP_PTR_NODUP AHEAPS.
  Hypothesis A_FRESH : GzRclientLawsAU.GZA_ACLIENT_FRESH AHEAPS aclientS.
  Hypothesis A_FK : forall (L : alayout) (RNG : footprint) (s : astateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
      (k : ablk3) (a : Z),
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m -> In k (LB ++ LBL) ->
    LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
    ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block FK a.
  

  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Hypothesis H_AHEAP_AI : forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem),
    AHEAPS L RNG s LBs m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG s LBs m.
  Hypothesis H_HEAPRD : AMallocTail.ablock_tail8 AI.
  Hypothesis A_IMG : GzCallAU.GZA_AHEAP_ABOVE_IMG AddrAUS.img_hi AHEAPS.
   
  Let H_CPOST : forall (Dc T : Z) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc fc' : bv 32) (lo B : Z) (m1 m2 m' : mem)
      (Xk X : Z -> Prop) (st' : PStateA) (d' : DSA) (LBL' : list ablk3) (RNG' : footprint) (W1 W2 : list (Z * Z)),
    call_preA STK T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    0 < Dc -> 128 + Dc <= STK -> Dc mod 8 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W1 m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m1 ->
    GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL FK) (bv_unsigned sp - 128) (bv_unsigned sp) X W1 ->
    call_postA Dc (Z_to_bv 64 (bv_unsigned sp - 128)) tp L RNG LB LBL FK Xk lo m1 st' d' m2 LBL' fc' B RNG' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W2 m2 m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m2 m' ->
    GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL' FK) (bv_unsigned sp - 128) (bv_unsigned sp) X W2 ->
    Mem.mem_inv psegsAUS m' -> stk psegsAUS m' (bv_unsigned sp - 128) (bv_unsigned sp) ->
    (forall a, Xk a -> X a \/ (bv_unsigned sp - 128 <= a < bv_unsigned sp)) ->
    (forall a, bv_unsigned sp - STK <= a < bv_unsigned sp -> ~ Xk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a)) ->
    call_postA STK sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG'.
  Proof. intros. eapply GzipPrintfErrorStepAU.gzv_callee_postA; eassumption. Defined.
   
  Let H_FOLD : forall (sp tp : word) (L : alayout) (RNG RNG2 RNGf : footprint) (LB LBL LBL2 LBLf : list ablk3)
      (FK : list ablock) (lo B p : Z) (m m2 mf : mem) (st2 stf : PStateA) (d d2 df : DSA) (fc2 fcf : bv 32)
      (g g2 gf : gzst) (Xt : Z -> Prop),
    call_postA STK sp tp L RNG LB LBL FK (fun a => gzfpA (Lof d LBL) p g a \/ gzfpA (Lof d2 LBL2) p g2 a) lo m st2 d2 m2
      LBL2 fc2 B RNG2 ->
    GzCallAU.gz_bkeepA d d2 LBL (fun a => gzfpA (Lof d LBL) p g a \/ gzfpA (Lof d2 LBL2) p g2 a) ->
    GzCallAU.gz_lkeepA d d2 LBL LBL2 ->
    (forall a, gzfpA (Lof d2 LBL2) p g2 a ->
       gzfpA (Lof d LBL) p g a \/ ~ aclientS (blocksA LB LBL FK) (bv_unsigned sp) a) ->
    DState.d_alloc_n d <= DState.d_alloc_n d2 ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
    LibBlkMapA.lbl_relA (DState.d_blocks d) LBL ->
    call_postA STK sp tp L RNG2 LB LBL2 FK Xt lo m2 stf df mf LBLf fcf B RNGf ->
    GzCallAU.gz_bkeepA d2 df LBL2 Xt -> GzCallAU.gz_lkeepA d2 df LBL2 LBLf -> GzipPrintfErrorStepAU.gzv_oldkeepA d2 df ->
    (forall a, Xt a -> gzfpA (Lof d2 LBL2) p g2 a \/ gzfpA (Lof d LBL) p g a
                       \/ ~ aclientS (blocksA LB LBL FK) (bv_unsigned sp) a) ->
    call_postA STK sp tp L RNG LB LBL FK (fun a => gzfpA (Lof d LBL) p g a \/ gzfpA (Lof df LBLf) p gf a) lo m stf df mf
      LBLf fcf B RNGf
    /\ GzCallAU.gz_bkeepA d df LBL (fun a => gzfpA (Lof d LBL) p g a \/ gzfpA (Lof df LBLf) p gf a)
    /\ GzCallAU.gz_lkeepA d df LBL LBLf.
  Proof. intros. eapply GzipPrintfErrorStepAU.gzv_post_foldA; eassumption. Defined.

   
  Lemma gzv_tl_fpblkA : forall (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (x : Z),
    GzStateBlkA.blk_isA (Lof d LBL) (gz_self g) p 248 -> GzStateBlkA.gz_in_heapA (Lof d LBL) g LBL ->
    gzfpA (Lof d LBL) p g x ->
    exists k, In (GzCallAU.to_ablockS k) (blocksA LB LBL FK)
      /\ LibBlkMapA.ab3_addr k <= x < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k.
  Proof using.
    intros d LB LBL FK p g x (kS & LkS & AkS & SkS) IH [Hx | (b & k & Hb & _ & Hk & Hr)].
    - destruct IH as (_ & INH & _).
      assert (SIN : In (gz_self g) (gz_blks g))
        by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); left; reflexivity).
      destruct (INH (gz_self g) SIN) as (k' & Lk' & Ik'). rewrite LkS in Lk'. injection Lk' as Ek. subst k'.
      exists kS. split; [| clear - Hx AkS SkS; lia].
      unfold GzCallAU.gz_blocksA. apply in_or_app; left. apply in_map. apply in_or_app; right. exact Ik'.
    - exists k. split; [| exact Hr].
      unfold GzCallAU.gz_blocksA. apply in_or_app; left. apply in_map. apply in_or_app; right.
      exact (LibBlkMapA.bmapA_In _ _ _ _ Hk).
  Qed.

  

  Lemma gzv_tl_keep_frameA : forall (Dk : Z) (sp' tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3)
      (FK : list ablock) (X : Z -> Prop) (lo : Z) (m1 : mem) (st2 : PStateA) (d2 : DSA) (m2 : mem) (LBL2 : list ablk3)
      (fc2 : bv 32) (B : Z) (RNG2 : footprint) (S : Z) (cs : list cell),
    call_postA Dk sp' tp L RNG LB LBL FK X lo m1 st2 d2 m2 LBL2 fc2 B RNG2 ->
    bv_unsigned sp' <= S -> S + Z.of_nat (cells_size cs) <= 2^47 ->
    (forall a, S <= a < S + Z.of_nat (cells_size cs) -> ~ X a /\ ~ xsysA tp a) ->
    rw_cells psegsAUS m1 S cs -> rw_cells psegsAUS m2 S cs.
  Proof using C_APRES C_ABOVE.
    intros Dk sp' tp L RNG LB LBL FK X lo m1 st2 d2 m2 LBL2 fc2 B RNG2 S cs CP HS HTOP HX C.
    destruct CP as ((_ & _ & _ & _ & _ & _ & AP & _) & _).
    apply (DrvAgree.rw_cells_magree psegsAUS (fun a => bv_unsigned sp' <= a < 2^47 /\ ~ X a /\ ~ xsysA tp a) m1 m2 S cs);
      [| exact C |].
    - intros a Ha (H1 & H2 & H3).
      apply (C_APRES _ _ _ m1 m2 a AP Ha).
      + apply C_ABOVE; lia.
      + intros [HXa | HXa]; [exact (H2 HXa) | exact (H3 HXa)].
    - intros a Ha. destruct (HX a Ha) as (N1 & N2). split; [lia | split; assumption].
  Qed.

   
  Lemma gzv_tl_ahandleA : forall (m : mem) (d : DSA) (LBL : list ablk3) (p : Z) (g : gzst),
    whandleA m d LBL p g -> ahandleA m d LBL p g.
  Proof using.
    intros m d LBL p g (HM & HR & HH & HW & HI).
    split; [| exact HI].
    split; [exact HR |]. split.
    - intros HRD. rewrite HM in HRD. unfold GZ_WRITE, GZ_READ in HRD. lia.
    - intros _. exact (conj HH HW).
  Qed.

   
  Lemma gzv_tl_argreg2A : forall (m m' : mem) (L L' : N -> option ablk3) (p : Z) (g g' : gzst) (LBs : list ablock)
      (sp tp : word) (slots : list word) (args : list pargA) (x : Z),
    GzVprintfSAU.args_vpA sched_fp errno_addrA sys_fpA aclientS m L p g LBs sp tp slots args ->
    GzVprintfSAU.args_vpA sched_fp errno_addrA sys_fpA aclientS m' L' p g' LBs sp tp slots args ->
    GzipPrintfHeadStepAU.gzv_args_regA slots args x ->
    exists (w : word) (s : list Z),
      GzipPrintfHeadStepAU.gzv_s_regA w s x
      /\ GzVprintfSAU.arg_vpA sched_fp errno_addrA sys_fpA aclientS m L p g LBs sp tp w
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_s s)
      /\ GzVprintfSAU.arg_vpA sched_fp errno_addrA sys_fpA aclientS m' L' p g' LBs sp tp w
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_s s).
  Proof using.
    intros m m' L L' p g g' LBs sp tp slots args x. revert slots.
    induction args as [| a args' IH]; intros slots H1 H2 Hx; [destruct slots; destruct Hx |].
    destruct slots as [| w slots']; [destruct Hx |].
    cbn [GzVprintfSAU.args_vpA] in H1, H2. destruct H1 as (A1 & T1). destruct H2 as (A2 & T2).
    cbn [GzipPrintfHeadStepAU.gzv_args_regA] in Hx.
    destruct a; cbv beta iota in Hx; try exact (IH slots' T1 T2 Hx).
    lazymatch type of Hx with
    | GzipPrintfHeadStepAU.gzv_s_regA _ ?s0 _ \/ _ =>
        destruct Hx as [Hx | Hx]; [exists w, s0; exact (conj Hx (conj A1 A2)) | exact (IH slots' T1 T2 Hx)]
    end.
  Qed.

   
  Hypothesis HDEPTHS : 0 <= DEFL_DEPTH_A /\ DEFL_DEPTH_A mod 16 = 0
    /\ 0 <= TMALLOC_DEPTH_A /\ TMALLOC_DEPTH_A mod 16 = 0 /\ 0 <= FREE_DEPTH_A /\ FREE_DEPTH_A mod 16 = 0
    /\ 0 <= TSWRITE_DEPTH_A /\ TSWRITE_DEPTH_A mod 16 = 0 /\ 0 < GZERROR_DEPTH_A /\ GZERROR_DEPTH_A mod 16 = 0
    /\ 0 <= MEMSET_DEPTH_A /\ MEMSET_DEPTH_A mod 16 = 0 /\ 0 <= MEMCPY_DEPTH_A /\ MEMCPY_DEPTH_A mod 16 = 0
    /\ 0 <= STRERR_DEPTH_A /\ STRERR_DEPTH_A mod 16 = 0 /\ 0 <= ERRNO_DEPTH_A /\ ERRNO_DEPTH_A mod 16 = 0
    /\ 0 <= GZVACATE_DEPTH_A /\ GZVACATE_DEPTH_A mod 16 = 0 /\ 0 <= AMEMMOVE_DEPTH_A /\ AMEMMOVE_DEPTH_A mod 16 = 0
    /\ 0 <= ICVSN_DEPTH_A /\ ICVSN_DEPTH_A mod 16 = 0.

   
  Let H_MID : forall (ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (lo B A VA : Z) (fmt : list Z) (slots : list word) (args : list pargA)
      (ps : list (list Z)) (r : Z) (canary : word)
      (T1 : Z) (m1 : mem) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (fc1 : bv 32) (RNG1 : footprint)
      (W1 W2 : list (Z * Z)) (m1' m2 m3 : mem) (Dc Tc T2 : Z) (Xk : Z -> Prop)
      (st2 : PStateA) (d2 : DSA) (LBL2 : list ablk3) (fc2 : bv 32) (RNG2 : footprint) (g3 : gzst),
    preA ra sp tp a0 a1 a2 fc m AL RNG st d LB LBL FK p g lo B A VA fmt slots args ps r canary ->
    midA ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL RNG m d LB LBL FK p g lo B A VA fmt slots args r
      T1 m1 st1 d1 LBL1 g1 fc1 RNG1 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W1 m1 m1' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m1 m1' ->
    GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL1 FK) (bv_unsigned sp - 128) (bv_unsigned sp) (gzfpA (Lof d1 LBL1) p g1) W1 ->
    (forall x, lo <= x < 2 ^ 47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W1 x) ->
    0 < Dc -> 128 + Dc <= STK -> Dc mod 8 = 0 ->
    call_postA Dc (Z_to_bv 64 (bv_unsigned sp - 128)) tp AL RNG1 LB LBL1 FK Xk lo m1' st2 d2 m2 LBL2 fc2 B RNG2 ->
    (forall a, Xk a -> gzfpA (Lof d1 LBL1) p g1 a) ->
    GzCallAU.gz_bkeepA d1 d2 LBL1 (gzfpA (Lof d1 LBL1) p g1) -> GzCallAU.gz_lkeepA d1 d2 LBL1 LBL2 ->
    GzipPrintfErrorStepAU.gzv_oldkeepA d1 d2 ->
    DState.d_sched32 d2 = DState.d_sched32 d1 -> DState.d_cfg d2 = DState.d_cfg d1 ->
    DState.d_alloc_n d1 <= DState.d_alloc_n d2 <= DState.d_alloc_n d1 + Tc -> 0 <= T2 -> Tc + T2 <= T1 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W2 m2 m3 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m2 m3 ->
    GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL2 FK) (bv_unsigned sp - 128) (bv_unsigned sp)
      (fun a => gzfpA (Lof d1 LBL1) p g1 a /\ gzfpA (Lof d2 LBL2) p g3 a) W2 ->
    (forall x, lo <= x < 2 ^ 47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W2 x) ->
    Mem.mem_inv psegsAUS m3 ->
    whandleA m3 d2 LBL2 p g3 -> gz_size g3 <> 0 ->
    (forall a, gzfpA (Lof d2 LBL2) p g3 a ->
       gzfpA (Lof d LBL) p g a \/ gzfpA (Lof d1 LBL1) p g1 a \/ ~ aclientS (blocksA LB LBL FK) (bv_unsigned sp) a) ->
    gz_pos g3 + gz_skip g3 + gz_have g3 + r <= GZ_OFF_MAX ->
    (forall x, GzipPrintfHeadStepAU.gzv_args_regA slots args x -> ~ gzfpA (Lof d2 LBL2) p g3 x) ->
    midA ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL RNG m d LB LBL FK p g lo B A VA fmt slots args r
      T2 m3 st2 d2 LBL2 g3 fc2 RNG2.
  Proof. intros. eapply GzipPrintfHeadStepAU.gzv_mid_stepA with (before:=fun g => gz_size g <> 0)
    (after:=fun g => gz_size g <> 0) (T1:=T1) (m1:=m1) (m1':=m1') (W1:=W1) (W2:=W2)
    (RNG1:=RNG1) (fc1:=fc1) (g1:=g1) (st1:=st1); eassumption. Defined.
   
  Hypothesis H_STALL : forall (ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst)
      (lo B A VA : Z) (fmt : list Z) (slots : list word) (args : list pargA) (ps : list (list Z)) (r : Z)
      (canary : word)
      (t0' t1' t2' k0 k1 x0 x1 x2 a3' a4' a5' a6' a7' k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 t3' t4' t5' t6' : word)
      (F3 : bvmap 5 word) (fc3 : bv 32) (m3 : mem) (st3 : PStateA) (d3 : DSA) (LBL3 : list ablk3) (g3 : gzst)
      (RNG3 : footprint),
    preA ra sp tp a0 a1 a2 fc m AL RNG st d LB LBL FK p g lo B A VA fmt slots args ps r canary ->
    midA ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL RNG m d LB LBL FK p g lo B A VA fmt slots args r
      GzOpenS.GZERROR_TICKS m3 st3 d3 LBL3 g3 fc3 RNG3 ->
    GzipRuntimePinAU.pin psegsAUS LOCPS m tp -> gz_again g3 <> 0 ->
    bv_unsigned k8 = p + 120 -> bv_unsigned k4 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (p + 120) ->
    bv_unsigned x0 = p -> bv_unsigned x1 = (- 5) mod 2 ^ 64 -> bv_unsigned x2 = AddrAUS.d_gzwrite____str__3 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG3 (liftA (fun hk => gzv_stall hk g3) d3) st3
      (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
      (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x540)) (Z_to_bv 64 (bv_unsigned sp - 128)) gp tp t0' t1' t2'
               k0 k1 x0 x1 x2 a3' a4' a5' a6' a7' k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 t3' t4' t5' t6')
          F3 (Z_to_bv 64 AddrAUS.f_gz_error) fc3 None m3 (seg_rom psegsAUS)).
   
  Let H_SEQ : forall {A0 Bt : Type} (m1 : GH -> SMZ A0) (k : A0 -> GH -> SMZ Bt) (RNG : footprint) (d : DSA)
      (st : PStateA) (n1 j1 n2 j2 : Z) (own1 : list N) (R1 : A0 -> list N -> Prop) (own2 : A0 -> list N)
      (R2 : A0 -> Bt -> list N -> Prop) (Qc : A0 * DSA -> PStateA -> footprint -> machine_state -> Prop)
      (Q : Bt * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    HRF.gz_runL n1 j1 ZHooksD.G0 m1 own1 R1 ->
    (forall a kept, R1 a kept -> HRF.gz_runL n2 j2 ZHooksD.G0 (k a) (own2 a) (R2 a)) ->
    (forall a, HRF.gz_lfr ZHooksD.G0 (k a)) ->
    List.NoDup own1 -> incl own1 (map fst (DState.d_blocks d)) ->
    List.NoDup (map fst (DState.d_blocks d)) -> Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
    0 <= DState.d_alloc_n d -> DState.d_alloc_n d + n1 < 2^31 ->
    ImplA.implMDA RNG (liftA m1 d) st Qc ms ->
    (forall a1 d1 st1 RNG1 ms1, Qc (a1, d1) st1 RNG1 ms1 ->
       (exists kept, R1 a1 kept /\ (forall b, In b kept -> In b own1 \/ DState.d_alloc_n d <= Z.of_N b)) ->
       GzipPrintfErrorStepAU.gzv_oldkeepA d d1 ->
       DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + n1 ->
       SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
       ImplA.implMDA RNG1 (liftA (k a1) d1) st1 Q ms1) ->
    ImplA.implMDA RNG (liftA (fun hk => ZIface.sbind (m1 hk) (fun a => k a hk)) d) st Q ms.
  Proof. intros. eapply GzipPrintfErrorStepAU.gzv_seqA; eassumption. Defined.
   
  Let H_VRUN : forall g : gzst, GzWriteRun.gz_wokwc g -> gz_size g <> 0 ->
    (forall a, gz_next_in g = GpAt a -> a = 0 /\ gz_avail_in g = 0) ->
    HRF.gz_runL 1 1 ZHooksD.G0 (fun hk => vacate_x hk g) (gz_blks g) (TVW.vw_post g).
  Proof. intros g W S N.
    exact (TVW.vw_vacate_runL OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunCPf.gz_comp_run_bufs_c
             g W S N). Defined.
  

  Ltac gzv_tl_clr := clear H_VRUN; clear H_SEQ; clear H_STALL; clear H_MID; clear H_FOLD; clear H_CPOST; clear H_CPRE;
    clear GZV_RO_WIN A_NONCL H_HEAPRD H_SSPC A_IDEQ A_OFFX E_ZAPART LP_XSYS LP_APRES X_STKSH C_HEAP C_STKSH A_SHIFT A_LIST A_MONO A_TRANS;
    clear W_APRES W_LOCALE W_STKSH W_GLOB W_RT W_ERRNO W_SYS W_SCHED W_RAUXV W_AHEAP N_ERRNO N_SYS P_ERRNO P_SYS L2.

  

  Lemma gzv_vdepA : 0 < VDEP /\ 128 + VDEP <= STK /\ VDEP mod 8 = 0.
  Proof using HDEPTHS HVDEP H_AMEMEQ.
    pose proof HDEPTHS as (D0 & D1 & T0 & T1 & F0 & F1 & W0 & W1 & G0 & G1 & M0 & M1 & C0 & C1 & S0 & S1 & E0 & E1
                           & V0 & V1 & AM0 & AM1 & I0 & I1).
    assert (VD0 : 0 < VDEP).
    { unfold GzipPrintfVacateSpecAU.GZVACATE_DEPTH_A. rewrite <- H_AMEMEQ.
      pose proof (Z.le_max_r (GzWriteSAU.GZCOMP_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A
                                GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A) AMEMMOVE_DEPTH_A) as MX.
      assert (FR : 0 < GzWriteDSAU.GZVACATE_FRAME_AU) by (apply Z.ltb_lt; vm_compute; reflexivity).
      clear - MX FR AM0. lia. }
    assert (VD16 : Z.divide 16 VDEP).
    { apply GzVprintfKitAU.gzv_mod16_divideA in D1, T1, F1, W1, G1, M1, S1, E1, AM1.
      unfold GzipPrintfVacateSpecAU.GZVACATE_DEPTH_A, GzWriteSAU.GZCOMP_DEPTH_AU, GzWriteSAU.GZCOMP_NOREC_DEPTH_AU,
        GzWriteSAU.GZCOMP_CALLEES_AU, GzWriteSAU.GZINIT_DEPTH_AU, GzWriteDSAU.GZVACATE_FRAME_AU, GzWriteDSAU.GZCOMP_FRAME_AU,
        GzWriteDSAU.GZINIT_FRAME_AU.
      rewrite <- H_AMEMEQ.
      repeat first [ assumption
                   | apply Z.divide_add_r
                   | apply GzVprintfKitAU.gzv_div16_maxA
                   | (apply (proj1 (Z.mod_divide _ 16 ltac:(discriminate))); reflexivity) ]. }
    split; [exact VD0 |]. split; [exact HVDEP |].
    destruct VD16 as (c & Hc). rewrite Hc. clear - Hc. Z.div_mod_to_equations. lia.
  Qed.

  

  Lemma gzv_tl_vac_preA : forall (ra sp tp a0 a1 a2 : word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint)
      (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B A VA : Z)
      (fmt : list Z) (slots : list word) (args : list pargA) (ps : list (list Z)) (r : Z) (canary : word)
      (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m2 : mem) (st2 : PStateA) (d2 : DSA) (LBL2 : list ablk3)
      (g2 : gzst) (fc2 : bv 32) (RNG2 : footprint) (m3 : mem),
    GzipRuntimePinAU.pin psegsAUS LOCPS m2 tp ->
    preA ra sp tp a0 a1 a2 fc m AL RNG st d LB LBL FK p g lo B A VA fmt slots args ps r canary ->
    midA ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL RNG m d LB LBL FK p g lo B A VA fmt slots args r
      T_REST m2 st2 d2 LBL2 g2 fc2 RNG2 ->
    0 < r -> r < gz_size g2 -> GzVprintfPhasesAU.gzv_inlive m2 d2 LBL2 g2 r ->
    munch [(p + 144, p + 148); (p + 16, p + 24)] m2 m3 -> wmono psegsAUS m2 m3 -> Mem.mem_inv psegsAUS m3 ->
    rw_cells psegsAUS m3 (p + 144) [C4 (Z_to_bv 64 (gz_avail_in g2 + r))] ->
    rw_cells psegsAUS m3 (p + 16) [C8 (Z_to_bv 64 (gz_pos g2 + r))] ->
    whandle_cA m3 d2 LBL2 p (gz_set_pos (gz_pos g2 + r) (gz_set_avail_in (gz_avail_in g2 + r) g2))
    /\ gz_size g2 <> 0
    /\ (forall a, gz_next_in g2 = GpAt a -> a = 0 /\ gz_avail_in g2 + r = 0)
    /\ GzipRuntimePinAU.pin psegsAUS LOCPS m3 tp
    /\ call_preA VDEP GzWriteSAU.GZCOMP_TICKS_AU AL RNG2 m3 st2 d2 LB LBL2 FK
         (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x4c8)) (Z_to_bv 64 (bv_unsigned sp - 128)) tp fc2 lo B.
  Proof.
    intros ra sp tp a0 a1 a2 fc m AL RNG st d LB LBL FK p g lo B A VA fmt slots args ps r canary
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m2 st2 d2 LBL2 g2 fc2 RNG2 m3 PIN2 HPRE HMID R0 RS QB MU3 WM3 MI3 HA3 HP3.
    unfold GzVprintfPhasesAU.gzv_preA in HPRE.
    destruct HPRE as (SHZ & Ha0 & Hp & Ha1 & Ha2 & AH0 & SZB & LP0 & CP0 & FB & FC & A64 & ASP & AROM & AGL & AFP
                      & VAA & VSP & VTOP & V47 & VX & ARG & FOK0 & POS & SSP & SOUT).
    unfold GzVprintfPhasesAU.gzv_midA in HMID. cbv zeta in HMID.
    destruct HMID as ((j & FRm) & STK2 & WH2 & SZ2 & CPO1 & BK1 & LK1 & SCH2 & CFG2 & CPR2 & LP2 & FB2 & VA2 & ARG2
                      & CAN2 & POS2 & FPC & ALC & BLK2).
    pose proof CPR2 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (SC2 & ST2 & LD2).
    unfold GzCallAU.GZA_PAGE in P9.
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    destruct QB as (q & NX2 & Q0 & QS & QW & INB).
    pose proof WH2 as (MD2 & REP2 & HV2 & WI2 & IH2).
    pose proof REP2 as (pa & ma & ia & oa & nx & stx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & Hself & Hc & _ & _ & _ & _ & Hrg & _ & _ & _ & Hap & _).
    pose proof Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H20 & _ & _ & _).
    unfold gz_u32 in H20.
     
    destruct Hself as (kS & LkS & AkS & SkS).
    assert (SIN : In (gz_self g2) (gz_blks g2))
      by (change (gz_blks g2) with (gz_self g2 :: GzStateBlkA.gz_ownedA g2); left; reflexivity).
    pose proof IH2 as (_ & INH2 & _).
    destruct (INH2 (gz_self g2) SIN) as (kS' & LkS' & IkS).
    rewrite LkS in LkS'. injection LkS' as EkS. subst kS'.
    assert (INS : In (GzCallAU.to_ablockS kS) (blocksA LB LBL2 FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact IkS).
    assert (SBD : 0 <= LibBlkMapA.ab3_addr kS /\ 0 <= LibBlkMapA.ab3_size kS
                  /\ LibBlkMapA.ab3_addr kS + LibBlkMapA.ab3_size kS <= ATOP) by exact (L3 _ _ _ _ _ _ P1 INS).
    destruct SBD as (SB0 & SB1 & SB2).
    assert (PB : p + 248 <= ATOP) by (gzv_tl_clr; lia).
    assert (HBL : forall k, In k LBL2 -> 0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                                         /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
    { intros k Hk.
      assert (INk : In (GzCallAU.to_ablockS k) (blocksA LB LBL2 FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hk).
      exact (L3 _ _ _ _ _ _ P1 INk). }
     
    assert (WB : 2 * gz_want g2 <= 8388640).
    { destruct WI2 as (W & _). destruct (GzWriteRun.gz_wokw_wokwc g2 W) as [(_ & _ & W2 & _) _]. exact W2. }
    assert (POB : gz_pos g2 + gz_skip g2 + gz_have g2 + r <= 2 ^ 63 - 1).
    { revert POS2. unfold GzBoundS.GZ_OFF_MAX, GZ_OFF_MAX. intros POS2. gzv_tl_clr; lia. }
    assert (AVR : gz_avail_in g2 + r < 2 ^ 31) by (clear - QW WB Q0; lia).
    split.
    { exact (gzv_tl_whcA gz_defrep gz_infrep FDK FIK m2 m3 d2 LBL2 p g2 q r WH2 SZ2 NX2 Q0 QW R0 AVR POB INB HBL
               Hp PB MU3 WM3 HA3 HP3). }
    split; [exact SZ2 |].
    split; [intros a E; rewrite NX2 in E; discriminate E |].
    split.
    {  
      apply (GzipPrintfTailPinAU.keep LOCPS m2 m3 tp _ PIN2 MU3 WM3).
      intros a Ha. cbn [outside].
      assert (NB : ~ (p <= a < p + 248)).
      { intros Hb. apply (pin_off _ _ _ _ _ _ a P1 INS).
        - change (LibBlkMapA.ab3_addr kS <= a < LibBlkMapA.ab3_addr kS + LibBlkMapA.ab3_size kS). clear - Hb AkS SkS. lia.
        - rewrite <- X1. exact Ha. }
      split; [clear - NB; lia | split; [clear - NB; lia | exact I]]. }
     
    destruct gzv_vdepA as (VD0 & VDS & _).
    assert (TT : GzWriteSAU.GZCOMP_TICKS_AU <= T_REST).
    { unfold GzVprintfSAU.GZVACATE_TICKS_A.
      assert (GE0 : 0 <= GzOpenS.GZERROR_TICKS) by (apply Z.leb_le; vm_compute; reflexivity). gzv_tl_clr; lia. }
    assert (RA0 : 0 <= AddrAUS.f_gzvprintf + 0x4c8) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (RA1 : AddrAUS.f_gzvprintf + 0x4c8 < 2 ^ 64) by (apply Z.ltb_lt; vm_compute; reflexivity).
    assert (RA2 : (AddrAUS.f_gzvprintf + 0x4c8) mod 2 = 0) by (vm_compute; reflexivity).
    apply (H_CPRE VDEP GzWriteSAU.GZCOMP_TICKS_AU T_REST AL RNG2 m2 m3 st2 d2 LB LBL2 FK ra
             (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x4c8)) sp tp fc2 lo B (gzfpA (Lof d2 LBL2) p g2)
             [(p + 144, p + 148); (p + 16, p + 24)]).
    - exact CPR2.
    - exact VD0.
    - exact VDS.
    - exact TT.
    - rewrite (unsigned_lit _ (conj RA0 RA1)). exact RA2.
    - exact MU3.
    - exact WM3.
    - unfold GzDpostSeqAU.gz_wfx_okA.
      constructor; [| constructor; [| constructor]];
        (right; split; [exists kS; split; [exact INS | cbn [fst snd]; clear - AkS SkS; lia]
                       | intros a Ha; cbn [fst snd] in Ha; unfold GzStateBlkA.gzfpA; left; clear - Ha; lia]).
    - exact MI3.
    - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport psegsAUS [(p + 144, p + 148); (p + 16, p + 24)] m2 m3 lo (bv_unsigned sp) ST2 MU3 WM3).
      intros x Hx. left. cbn [outside]. split; [clear - Hx P9 PB; lia | split; [clear - Hx P9 PB; lia | exact I]].
  Qed.
  

  Theorem gzv_tail_okA : forall (ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
         (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
         (FK : list ablock) (p : Z) (g : gzst)
         (lo B A VA : Z) (fmt : list Z) (slots : list word) (args : list pargA) (ps : list (list Z)) (r : Z)
         (canary : word)
         (rax' v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 x4 x6 v3 v4 v5 v6 : word) (F2 : bvmap 5 word) (fc2 : bv 32)
         (m2 : mem) (st2 : PStateA) (d2 : DSA) (LBL2 : list ablk3) (g2 : gzst) (RNG2 : footprint),
    GzipRuntimePinAU.pin psegsAUS LOCPS m tp ->
    GzipRuntimePinAU.pin psegsAUS LOCPS m2 tp ->
    preA ra sp tp a0 a1 a2 fc m AL RNG st d LB LBL FK p g lo B A VA fmt slots args ps r canary ->
    midA ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL RNG m d LB LBL FK p g lo B A VA fmt slots args r
      T_REST m2 st2 d2 LBL2 g2 fc2 RNG2 ->
    GzVprintfPhasesAU.gzv_saved_avail m2 sp p ->
    bv_unsigned e0 = r -> 0 < r -> r < gz_size g2 ->
    GzVprintfPhasesAU.gzv_inlive m2 d2 LBL2 g2 r ->
    ImplA.implMDA RNG2 (liftA (fun hk => gzv_tail hk g2 r) d2) st2
      (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
      (GzVprintfPhasesAU.gzv_msA 0x470 p rax' sp gp tp v0 v1 v2 a0 e0 e1 e2 e3 e4 e5 e6 e7 a2 a1 (Z_to_bv 64 (ShadowA.shadow_of (p+144))) x6
         x4 (Z_to_bv 64 (ShadowA.shadow_of (p+136))) v3 v4 v5 v6 F2 fc2 m2).
  Proof.
    intros ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m AL RNG st d LB LBL FK p g lo B A VA fmt slots
      args ps r canary rax' v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 x4 x6 v3 v4 v5 v6 F2 fc2 m2 st2 d2 LBL2 g2 RNG2
      original PIN2 HPRE HMID avail_saved He0 R0 RS QB.
    pose proof HPRE as HPRE0. pose proof HMID as HMID0. pose proof QB as QB0.
    unfold GzVprintfPhasesAU.gzv_preA in HPRE0.
    destruct HPRE0 as (SHZ & Ha0 & Hp & Ha1 & Ha2 & AH0 & SZB & LP0 & CP0 & FB & FC & A64 & ASP & AROM & AGL & AFP
                       & VAA & VSP & VTOP & V47 & VX & ARG & FOK0 & POS & SSP & SOUT).
    unfold GzVprintfPhasesAU.gzv_midA in HMID0. cbv zeta in HMID0.
    destruct HMID0 as ((j & FRm) & STK2 & WH2 & SZ2 & CPO1 & BK1 & LK1 & SCH2 & CFG2 & CPR2 & LP2 & FB2 & VA2 & ARG2
                       & CAN2 & POS2 & FPC & ALC & BLK2).
    pose proof CPR2 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    destruct QB0 as (q & NX2 & Q0 & QS & QW & INB).
    pose proof WH2 as (MD2 & REP2 & HV2 & WI2 & IH2).
    pose proof REP2 as (pa & ma & ia & oa & nx & stx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & Hself & Hc & _ & _ & _ & _ & Hrg & _).
    pose proof Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H20 & _ & _ & H23).
    unfold gz_u32 in H20. unfold gz_posbound, GZ_OFF_MAX in H23.
    destruct (gzv_cells_getA m2 p g2 pa ma ia oa nx stx jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc) as (C16 & C144).
     
    destruct Hself as (kS & LkS & AkS & SkS).
    assert (SIN : In (gz_self g2) (gz_blks g2))
      by (change (gz_blks g2) with (gz_self g2 :: GzStateBlkA.gz_ownedA g2); left; reflexivity).
    pose proof IH2 as (NDg & INH2 & _).
    destruct (INH2 (gz_self g2) SIN) as (kS' & LkS' & IkS).
    rewrite LkS in LkS'. injection LkS' as EkS. subst kS'.
    assert (INS : In (GzCallAU.to_ablockS kS) (blocksA LB LBL2 FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact IkS).
    assert (SBD : 0 <= LibBlkMapA.ab3_addr kS /\ 0 <= LibBlkMapA.ab3_size kS
                  /\ LibBlkMapA.ab3_addr kS + LibBlkMapA.ab3_size kS <= ATOP) by exact (L3 _ _ _ _ _ _ P1 INS).
    destruct SBD as (SB0 & SB1 & SB2).
    destruct (L4 _ _ _ _ _ _ P1 INS) as (RG1 & RG2).
    rewrite AkS in RG1, RG2.
    assert (NL : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p (LibBlkMapA.ab3_size kS))).
    { gzv_tl_clr. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (FP2 : GzHandleSAU.gz_fpA RNG2 p).
    { split.
      - exact (ExecF.rng_sub RNG2 p (LibBlkMapA.ab3_size kS) p 248 RG1 (Z.le_refl p) ltac:(clear - SkS; lia)).
      - exact (ExecF.rng_sub RNG2 (shadow_of p) (Z.of_nat (nshz p (LibBlkMapA.ab3_size kS))) (shadow_of p)
                 (Z.of_nat (nshz p 248)) RG2 (Z.le_refl _) ltac:(clear - NL; lia)). }
     
    assert (WB : 2 * gz_want g2 <= 8388640).
    { destruct WI2 as (W & _). destruct (GzWriteRun.gz_wokw_wokwc g2 W) as [(_ & _ & W2 & _) _]. exact W2. }
    assert (POB : gz_pos g2 + gz_skip g2 + gz_have g2 + r <= 2 ^ 63 - 1).
    { revert POS2. unfold GzBoundS.GZ_OFF_MAX, GZ_OFF_MAX. intros POS2. gzv_tl_clr; lia. }
    assert (TR1 : 1 <= T_REST)
      by (unfold GzVprintfSAU.GZVACATE_TICKS_A; apply Z.leb_le; vm_compute; reflexivity).
     
    assert (PB : p + 248 <= ATOP) by (clear - AkS SkS SB2; lia).
    assert (P64 : p + 248 <= 2 ^ 64) by (gzv_tl_clr; lia).
    assert (AR2 : 0 < r < 2 ^ 31) by (clear - R0 QW WB Q0 H20; lia).
    assert (AV0 : 0 <= gz_avail_in g2) by (clear - H20; lia).
    assert (AVR : gz_avail_in g2 + r < 2 ^ 31) by (clear - QW WB Q0; lia).
    assert (PO0 : 0 <= gz_pos g2) by (gzv_tl_clr; lia).
    assert (POR : gz_pos g2 + r < 2 ^ 63) by (gzv_tl_clr; lia).
    assert (U0 : bv_unsigned (Z_to_bv 64 0) = 0)
      by (apply unsigned_lit; split; [apply Z.leb_le | apply Z.ltb_lt]; vm_compute; reflexivity).
    assert (U1 : bv_unsigned (Z_to_bv 64 1) = 1)
      by (apply unsigned_lit; split; [apply Z.leb_le | apply Z.ltb_lt]; vm_compute; reflexivity).
    assert (USHB : bv_unsigned (Z_to_bv 64 ShadowA.SHB) = ShadowA.SHB)
      by (apply unsigned_lit; unfold ShadowA.SHB; split; [apply Z.leb_le | apply Z.ltb_lt]; vm_compute; reflexivity).
    assert (U120 : bv_unsigned (Z_to_bv 64 (p + 120)) = p + 120) by (apply unsigned_lit; clear - Hp P64; lia).
    assert (U144 : bv_unsigned (Z_to_bv 64 (p + 144)) = p + 144) by (apply unsigned_lit; clear - Hp P64; lia).
    assert (USH120 : bv_unsigned (Z_to_bv 64 (ShadowA.shadow_of (p + 120))) = ShadowA.shadow_of (p + 120)).
    { apply unsigned_lit. unfold ShadowA.shadow_of, ShadowA.SHB. rewrite Z.shiftr_div_pow2 by (apply Z.leb_le; reflexivity).
      change (2 ^ 3) with 8. clear - Hp P64. Z.div_mod_to_equations. lia. }
    assert (USH144 : bv_unsigned (Z_to_bv 64 (ShadowA.shadow_of (p + 144))) = ShadowA.shadow_of (p + 144)).
    { apply unsigned_lit. unfold ShadowA.shadow_of, ShadowA.SHB. rewrite Z.shiftr_div_pow2 by (apply Z.leb_le; reflexivity).
      change (2 ^ 3) with 8. clear - Hp P64. Z.div_mod_to_equations. lia. }
     
    apply GzVprintfKitAU.gzv_implMDA_prefixA.
    unfold GzVprintfPhasesAU.gzv_msA.
    apply (GzipPrintfTailWalkAU.gzv_to_vacate_walkA RNG2 _ rax' (Z_to_bv 64 (bv_unsigned sp - 128)) gp tp v0 v1 v2
             (Z_to_bv 64 (ShadowA.shadow_of (p+120))) a0 e0 e1 e2 e3 e4 e5 e6 e7 a2 a1 (Z_to_bv 64 (ShadowA.shadow_of (p+144))) (Z_to_bv 64 (p+40)) x6 x4
             (Z_to_bv 64 (p+120)) (Z_to_bv 64 ShadowA.SHB) (Z_to_bv 64 (ShadowA.shadow_of (p + 40)))
             (Z_to_bv 64 (ShadowA.shadow_of (p+136))) v3 v4 v5 v6 F2 fc2 m2 p r (gz_avail_in g2) (gz_pos g2));
      [ exact Hp | exact P64 | exact He0 | exact Ha0 | exact USHB | exact USH144
      | exact AR2 | exact AV0 | exact AVR | exact PO0 | exact POR | exact C144 | exact C16 | exact P10 | exact BLK2
      | exact FP2 | ].
    intros a0' a1' s2' s3' s4' m3 Ha0' Hs2' Hs3' Hs4' MU3 WM3 MI3 HA3 HP3.
    apply ExecF.evtF_done. cbv beta.
     
    change (fun hk : GH => gzv_tail hk g2 r)
      with (fun hk : GH => ZIface.sbind (vacate_x hk (GzVprintfKitAU.gzv_tl_advA g2 r))
                             (fun pr => GzVprintfKitAU.gzv_tl_kA r pr hk)).
    rewrite (gzv_tl_adv_plainA g2 r ltac:(clear - AV0 AVR R0; lia) ltac:(clear - PO0 POR R0; lia)).
    destruct (gzv_tl_vac_preA ra sp tp a0 a1 a2 fc m AL RNG st d LB LBL FK p g lo B A VA fmt slots args ps r canary
                s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m2 st2 d2 LBL2 g2 fc2 RNG2 m3 PIN2 HPRE HMID R0 RS QB MU3 WM3 MI3 HA3 HP3)
      as (WHC & SZ' & NUL' & LP3 & CPV).
    eapply (@H_SEQ (Z * gzst) (Z * gzst)
              (fun hk => vacate_x hk (gz_set_pos (gz_pos g2 + r) (gz_set_avail_in (gz_avail_in g2 + r) g2)))
              (GzVprintfKitAU.gzv_tl_kA r) RNG2 d2 st2 1 1 1 1
              (gz_blks (gz_set_pos (gz_pos g2 + r) (gz_set_avail_in (gz_avail_in g2 + r) g2)))
              (TVW.vw_post (gz_set_pos (gz_pos g2 + r) (gz_set_avail_in (gz_avail_in g2 + r) g2)))
              (fun a => gz_blks (snd a)) (fun _ _ _ => True)).
    - destruct (L1 _ _ _ _ _ _ P6) as (SC2 & _ & _). exact (H_SYSWF _ _ SC2).
    - apply H_VRUN.
      + destruct WI2 as (W & _).
        exact (TVW.vw_wokwc_setavail g2 q (gz_avail_in g2 + r) (gz_pos g2 + r) (GzWriteRun.gz_wokw_wokwc g2 W) SZ2 NX2 Q0
                 ltac:(clear - AV0 R0; lia) ltac:(clear - QW; lia)).
      + exact SZ'.
      + exact NUL'.
    - intros [v g3] kept HP.
      apply (gzv_tl_k_runLA (gz_set_pos (gz_pos g2 + r) (gz_set_avail_in (gz_avail_in g2 + r) g2)) r v g3 kept HP);
        [exact SZ' | exact R0 | exact RS | cbn [gz_set_pos gz_set_avail_in gz_avail_in gz_size]; clear - QS Q0; lia].
    - intros a. exact (GzVprintfKitAU.gzv_tl_k_lfrA r a).
    - exact (proj1 (stdpp.base.NoDup_ListNoDup _) NDg).
    - intros b Hb. destruct (INH2 b Hb) as (k & Hk & _).
      destruct (proj1 (GzipPrintfErrorStepAU.gzv_bmap_lookupA _ _ b P2) k Hk) as (n & Hl & _).
      exact (gzv_lookup_inA _ _ _ Hl).
    - exact P3.
    - destruct X11 as (IDS & _). exact IDS.
    - exact X8.
    - clear - X9 TR1. lia.
    -  
      eapply (HVAC GzWriteSAU.GZCOMP_TICKS_AU (Z.le_refl _));
        [exact Ha0' | exact WHC | exact SZ' | exact NUL' | exact LP3 | exact CPV].
    -  
      intros [v g4] d4 st4 RNG4 ms4 VP (kept & HKP & KIN) OK4 SCH4 CFG4 ALC4 SWF4.
      set (g' := gz_set_pos (gz_pos g2 + r) (gz_set_avail_in (gz_avail_in g2 + r) g2)) in *.
      unfold GzipPrintfVacateSpecAU.gz_vacate_postA, GzWriteSAU.gz_w_postAU in VP. cbv beta iota in VP.
      destruct VP as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F4 & fc4 & m4 & LBL4
                      & EMS4 & CP4 & BK4 & LK4 & (WHC4 & BUFK4 & AVLE4 & WH4V0 & V1H)).
      subst ms4.
      pose proof HKP as (PM4 & W4c & SF4 & AV4 & V01 & V0 & V1 & SZ4 & E4 & (PO4 & SK4 & HV4')).
      cbn [fst snd] in PM4, W4c, SF4, AV4, V01, V0, V1, SZ4, E4, PO4, SK4, HV4'.
       
      pose proof CP0 as [(_ & P2e & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (IDSe & _) & _)].
      destruct (L1 _ _ _ _ _ _ P6) as (SC2 & ST2 & LD2).
      unfold GzCallAU.GZA_PAGE in P9.
      destruct gzv_vdepA as (VD0 & VDS & VD8).
      assert (SPB : bv_unsigned sp <= 2 ^ 47) by (clear - P5 X5; lia).
      assert (LOS : lo + 128 <= bv_unsigned sp) by (clear - LD2 VDS VD0; lia).
      assert (LOA : ATOP <= lo) by (clear - P9; lia).
      assert (LO0 : 0 <= lo) by (destruct ST2 as (H0 & _ & _); exact H0).
      assert (SPU : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 128)) = bv_unsigned sp - 128)
        by (apply unsigned_lit; clear - LOS LO0 SPB; lia).
       
      pose proof CP4 as ((FPK4 & MI4 & ST4 & RX4 & AH4 & LR4 & AP4 & SC4 & EC4 & SR4 & KP4 & RT4 & GL4 & SZ04 & SW4)
                         & XP4 & ND4 & IDS4).
      rewrite SPU in ST4.
       
      pose proof WHC4 as (MD4 & REP4 & HVb4 & WI4 & IH4).
      pose proof REP4 as (pa4 & ma4 & ia4 & oa4 & nx4 & stx4 & jk4 & hw4 & ef4 & rs4 & fn4 & ni4 & no4 & ao4 & pad14 & pad24
                          & zr14 & zr24 & Hself4 & Hc4 & _ & _ & _ & _ & Hrg4 & _ & _ & _ & _ & BLK4).
      pose proof Hrg4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & RAG4 & _ & _ & _ & _ & _ & _ & _ & _ & RER4 & RAV4 & _ & _ & _).
      unfold gz_s32 in RAG4, RER4.
      pose proof Hself4 as (kS4 & LkS4 & AkS4 & SkS4).
      pose proof IH4 as (_ & INH4 & _).
      assert (SIN4 : In (gz_self g4) (gz_blks g4))
        by (change (gz_blks g4) with (gz_self g4 :: GzStateBlkA.gz_ownedA g4); left; reflexivity).
      destruct (INH4 (gz_self g4) SIN4) as (kS4' & LkS4' & IkS4).
      rewrite LkS4 in LkS4'. injection LkS4' as EkS4. subst kS4'.
      assert (INS4 : In (GzCallAU.to_ablockS kS4) (blocksA LB LBL4 FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact IkS4).
      destruct (L4 _ _ _ _ _ _ AH4 INS4) as (RG41 & RG42).
      rewrite AkS4 in RG41, RG42.
      assert (NL4 : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p (LibBlkMapA.ab3_size kS4))).
      { clear - Hp AkS4 SkS4. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      assert (FP4 : GzHandleSAU.gz_fpA RNG4 p).
      { split.
        - exact (ExecF.rng_sub RNG4 p (LibBlkMapA.ab3_size kS4) p 248 RG41 (Z.le_refl p) ltac:(clear - SkS4; lia)).
        - exact (ExecF.rng_sub RNG4 (shadow_of p) (Z.of_nat (nshz p (LibBlkMapA.ab3_size kS4))) (shadow_of p)
                   (Z.of_nat (nshz p 248)) RG42 (Z.le_refl _) ltac:(clear - NL4; lia)). }
      destruct (gzv_cells_eaA m4 p g4 pa4 ma4 ia4 oa4 nx4 stx4 jk4 hw4 ef4 rs4 fn4 ni4 no4 ao4 pad14 pad24 zr14 zr24 Hc4)
        as (C76_4 & C120_4).
      destruct (gzv_cells_getA m4 p g4 pa4 ma4 ia4 oa4 nx4 stx4 jk4 hw4 ef4 rs4 fn4 ni4 no4 ao4 pad14 pad24 zr14 zr24 Hc4)
        as (C16_4 & C144_4).
      assert (BSg : GzStateBlkA.blk_isA (Lof d2 LBL2) (gz_self g') p 248)
        by (exists kS; exact (conj LkS (conj AkS SkS))).
       
      assert (FR3 : rw_cells psegsAUS m3 (bv_unsigned sp - 128)
                      [CB 24%nat j; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0;
                       C8 ra]).
      { apply (GzStateP.rw_cells_agree psegsAUS m2 m3 (bv_unsigned sp - 128) _ FRm WM3).
        intros a Ha. cbn in Ha. apply MU3. rewrite wa_unsigned by (clear - Ha LOS LO0 SPB; lia).
        cbn [outside]. split; [clear - Ha PB LOA LOS; lia | split; [clear - Ha PB LOA LOS; lia | exact I]]. }
      assert (FR4 : rw_cells psegsAUS m4 (bv_unsigned sp - 128)
                      [CB 24%nat j; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0;
                       C8 ra]).
      { apply (gzv_tl_keep_frameA VDEP (Z_to_bv 64 (bv_unsigned sp - 128)) tp AL RNG2 LB LBL2 FK (gzfpA (Lof d2 LBL2) p g')
                 lo m3 st4 d4 m4 LBL4 fc4 B RNG4 (bv_unsigned sp - 128) _ CP4).
        - rewrite SPU. apply Z.le_refl.
        - cbn. clear - SPB. lia.
        - intros a Ha. cbn in Ha. split.
          + intros HX.
            destruct (gzv_tl_fpblkA d2 LB LBL2 FK p g' a BSg IH2 HX) as (k & INK & Hk).
            pose proof (L3 _ _ _ _ _ _ P1 INK) as (_ & _ & KB).
            change (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) in KB. clear - Ha Hk KB LOA LOS. lia.
          + intros HXs. rewrite X1 in HXs. pose proof (X_BELOW a HXs) as HB. clear - Ha HB LOA LOS. lia.
        - exact FR3. }
      assert (SLOT3 : rw_cells psegsAUS m3 (bv_unsigned sp - 112) [C8 (Z_to_bv 64 (p+144))]).
      { apply (GzStateP.rw_cells_agree psegsAUS m2 m3 (bv_unsigned sp - 112) _ avail_saved WM3).
        intros a Ha. cbn in Ha. apply MU3. rewrite wa_unsigned by (clear - Ha LOS LO0 SPB; lia).
        cbn [outside]. split; [clear - Ha PB LOA LOS; lia | split; [clear - Ha PB LOA LOS; lia | exact I]]. }
      assert (SLOT4 : rw_cells psegsAUS m4 (bv_unsigned sp - 112) [C8 (Z_to_bv 64 (p+144))]).
      { apply (gzv_tl_keep_frameA VDEP (Z_to_bv 64 (bv_unsigned sp - 128)) tp AL RNG2 LB LBL2 FK (gzfpA (Lof d2 LBL2) p g')
                 lo m3 st4 d4 m4 LBL4 fc4 B RNG4 (bv_unsigned sp - 112) _ CP4).
        - rewrite SPU. lia.
        - cbn. clear - SPB. lia.
        - intros a Ha. cbn in Ha. split.
          + intros HX.
            destruct (gzv_tl_fpblkA d2 LB LBL2 FK p g' a BSg IH2 HX) as (k & INK & Hk).
            pose proof (L3 _ _ _ _ _ _ P1 INK) as (_ & _ & KB).
            change (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) in KB. clear - Ha Hk KB LOA LOS. lia.
          + intros HXs. rewrite X1 in HXs. pose proof (X_BELOW a HXs) as HB. clear - Ha HB LOA LOS. lia.
        - exact SLOT3. }
       
      assert (FSTK4 : ExecF.rng RNG4 lo (bv_unsigned sp - lo)).
      { pose proof P15 as (FPa & _ & _ & _).
        apply (ExecF.rng_sub RNG4 lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top AL - lo));
          [| apply Z.le_refl | clear - X12; lia].
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk AL RNG2 RNG4 _ _ FPK4 FPa).
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_atop. exact LOA. }
       
      assert (WF14 : GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL2 FK) (bv_unsigned sp - 128) (bv_unsigned sp)
                       (gzfpA (Lof d2 LBL2) p g2) [(p + 144, p + 148); (p + 16, p + 24)]).
      { unfold GzDpostSeqAU.gz_wfx_okA.
        constructor; [| constructor; [| constructor]];
          (right; split; [exists kS; split; [exact INS | cbn [fst snd]; clear - AkS SkS; lia]
                         | intros a Ha; cbn [fst snd] in Ha; unfold GzStateBlkA.gzfpA; left; clear - Ha; lia]). }
      assert (XSH : forall a, bv_unsigned sp - STK <= a < bv_unsigned sp ->
                      ~ gzfpA (Lof d2 LBL2) p g' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a)).
      { intros a Ha HX.
        destruct (gzv_tl_fpblkA d2 LB LBL2 FK p g' _ BSg IH2 HX) as (k & INK & Hk).
        exact (A_OFFSH _ _ _ _ _ k a P1 INK ltac:(clear - Ha LD2 LO0 SPB; lia) Hk). }
       
      assert (POSTG : forall (mf : mem) (W2 : list (Z * Z)) (gf : gzst) (res : Z) (a1v a2v : word),
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W2 m4 mf ->
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m4 mf ->
                GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL4 FK) (bv_unsigned sp - 128) (bv_unsigned sp)
                  (gzfpA (Lof d2 LBL2) p g2) W2 ->
                Mem.mem_inv psegsAUS mf -> stk psegsAUS mf lo (bv_unsigned sp) -> ahandleA mf d4 LBL4 p gf ->
                POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d ((res, gf), d4) st4 RNG4
                  (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 res) a1v a2v b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9
                           s10 s11 t3' t4' t5' t6')
                      F4 (ret_pc ra) fc4 None mf (seg_rom psegsAUS))).
      { intros mf W2 gf res a1v a2v MU5 WM5 WF5 MI5 STKf AHf.
        assert (STK5 : stk psegsAUS mf (bv_unsigned sp - 128) (bv_unsigned sp))
          by exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_split psegsAUS mf lo (bv_unsigned sp - 128)
                             (bv_unsigned sp) STKf ltac:(clear - LOS; lia))).
        assert (CPt : call_postA STK sp tp AL RNG2 LB LBL2 FK (gzfpA (Lof d2 LBL2) p g2) lo m2 st4 d4 mf LBL4 fc4 B RNG4).
        { apply (H_CPOST VDEP T_REST AL RNG2 m2 st2 d2 LB LBL2 FK ra sp tp fc2 fc4 lo B m3 m4 mf
                   (gzfpA (Lof d2 LBL2) p g') (gzfpA (Lof d2 LBL2) p g2) st4 d4 LBL4 RNG4
                   [(p + 144, p + 148); (p + 16, p + 24)] W2);
            [ exact CPR2 | exact VD0 | exact VDS | exact VD8 | exact MU3 | exact WM3 | exact WF14 | exact CP4
            | exact MU5 | exact WM5 | exact WF5 | exact MI5 | exact STK5 | intros a Ha; left; exact Ha | exact XSH ]. }
        destruct (H_FOLD sp tp AL RNG RNG2 RNG4 LB LBL LBL2 LBL4 FK lo B p m m2 mf st2 st4 d d2 d4 fc2 fc4 g g2 gf
                    (gzfpA (Lof d2 LBL2) p g2) CPO1 BK1 LK1 FPC ALC IDSe P2e CPt BK4 LK4 OK4 (fun a H => or_introl H))
          as (CPF & BKF & LKF).
        unfold GzVprintfSAU.gzv_postA. cbv beta iota zeta.
        exists t0', t1', t2', a1v, a2v, b3, b4, b5, b6, b7, t3', t4', t5', t6', F4, fc4, mf, LBL4.
        split; [reflexivity |]. split; [exact CPF |]. split; [exact BKF |]. split; [exact LKF |]. exact AHf. }
       
      assert (RA0 : 0 <= AddrAUS.f_gzvprintf + 0x4c8) by (apply Z.leb_le; vm_compute; reflexivity).
      assert (RA1 : AddrAUS.f_gzvprintf + 0x4c8 < 2 ^ 64) by (apply Z.ltb_lt; vm_compute; reflexivity).
      assert (RA2 : (AddrAUS.f_gzvprintf + 0x4c8) mod 2 = 0) by (vm_compute; reflexivity).
      unfold GzVprintfKitAU.gzv_tl_kA. cbv beta iota.
      destruct V01 as [Ev | Ev]; subst v.
      +  
        replace (0 =? 1) with false by reflexivity.
        destruct (negb (gz_err g4 =? Z_OK) && (gz_again g4 =? 0)) eqn:EB; cbv beta iota.
        *  
          apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD
                   RNG4 _ ZHooksD.G0 _ (gz_err g4, g4) d4 st4).
          { reflexivity. }
          rewrite (ret_pc_even (AddrAUS.f_gzvprintf + 0x4c8) (conj RA0 RA1) RA2).
          eapply GzipPrintfTailWalkAU.gzv_after_vac0_walkA with (m := m4) (p := p) (r := r) (e := gz_err g4)
            (ag := gz_again g4);
            [ exact Hp | exact P64 | exact U0 | exact U120 | exact Ha0 | exact Hs3' | exact USH120 | exact USHB
            | clear - AR2; lia | exact RER4 | exact RAG4 | exact C120_4 | exact C76_4 | exact MI4 | exact BLK4
            | exact FP4 | | ].
          -- intros HR'. exfalso. apply andb_true_iff in EB. destruct EB as [EB1 EB2].
             apply negb_true_iff, Z.eqb_neq in EB1. apply Z.eqb_eq in EB2.
             destruct HR' as [H | H]; [exact (EB1 H) | exact (H EB2)].
          -- intros HE0 HA0 a0'' a1'' a2'' Ha0''.
             eapply GzipPrintfEntryWalkAU.gzv_epilogue_walkA with (lo := lo);
               [ exact FR4 | exact ST4 | exact LOA | exact LOS | exact SPB | exact FSTK4 | exact MI4 | ].
             intros STKf. apply ExecF.evtF_done.
             assert (EA : a0'' = Z_to_bv 64 (gz_err g4)) by (apply bv_eq; rewrite Ha0'', unsigned_lit_wrap; reflexivity).
             rewrite EA.
             apply (POSTG m4 [] g4 (gz_err g4) a1'' a2'').
             ++ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl.
             ++ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl.
             ++ unfold GzDpostSeqAU.gz_wfx_okA. constructor.
             ++ exact MI4.
             ++ exact STKf.
             ++ exact (gzv_tl_ahandleA m4 d4 LBL4 p g4 (WH4V0 eq_refl)).
        *  
          apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD
                   RNG4 _ ZHooksD.G0 _ (r, g4) d4 st4).
          { reflexivity. }
          rewrite (ret_pc_even (AddrAUS.f_gzvprintf + 0x4c8) (conj RA0 RA1) RA2).
          eapply GzipPrintfTailWalkAU.gzv_after_vac0_walkA with (m := m4) (p := p) (r := r) (e := gz_err g4)
            (ag := gz_again g4);
            [ exact Hp | exact P64 | exact U0 | exact U120 | exact Ha0 | exact Hs3' | exact USH120 | exact USHB
            | clear - AR2; lia | exact RER4 | exact RAG4 | exact C120_4 | exact C76_4 | exact MI4 | exact BLK4
            | exact FP4 | | ].
          -- intros HR' a0'' a1'' a2'' Ha0''.
             eapply GzipPrintfEntryWalkAU.gzv_epilogue_walkA with (lo := lo);
               [ exact FR4 | exact ST4 | exact LOA | exact LOS | exact SPB | exact FSTK4 | exact MI4 | ].
             intros STKf. apply ExecF.evtF_done.
             rewrite (GzVprintfKitAU.gzv_word_of_unsignedA a0'' r Ha0'').
             apply (POSTG m4 [] g4 r a1'' a2'').
             ++ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl.
             ++ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl.
             ++ unfold GzDpostSeqAU.gz_wfx_okA. constructor.
             ++ exact MI4.
             ++ exact STKf.
             ++ exact (gzv_tl_ahandleA m4 d4 LBL4 p g4 (WH4V0 eq_refl)).
          -- intros HE0 HA0 a0'' a1'' a2'' Ha0''. exfalso. apply andb_false_iff in EB.
             destruct EB as [EB1 | EB2].
             ++ apply negb_false_iff, Z.eqb_eq in EB1. exact (HE0 EB1).
             ++ apply Z.eqb_neq in EB2. exact (EB2 HA0).
      +  
        destruct (V1H ltac:(discriminate)) as (_ & NX4 & SL4).
        assert (EAg : gz_avail_in g' = gz_avail_in g2 + r) by reflexivity.
        assert (ESg : gz_size g' = gz_size g2) by reflexivity.
        assert (EPg : gz_pos g' = gz_pos g2 + r) by reflexivity.
        assert (EKg : gz_skip g' = gz_skip g2) by reflexivity.
        assert (EHg : gz_have g' = gz_have g2) by reflexivity.
        assert (A4r : r < gz_avail_in g4 /\ gz_avail_in g4 < 2 ^ 31 /\ gz_avail_in g4 - r <= gz_size g4)
          by (clear - SL4 SZ4 ESg RS AVLE4 EAg AVR QS Q0; lia).
        assert (P4r : r <= gz_pos g4 /\ gz_pos g4 < 2 ^ 63) by (clear - PO4 EPg PO0 POR; lia).
        assert (SZ4' : 0 < gz_size g4) by (clear - SZ4 ESg RS R0; lia).
        rewrite (gzv_tl_undo_plainA g4 r) by (clear - A4r P4r R0; lia).
        replace (1 =? 1) with true by reflexivity.
        set (g5 := gz_set_pos (gz_pos g4 - r) (gz_set_avail_in (gz_avail_in g4 - r) g4)).
        assert (HBL4 : forall k, In k LBL4 ->
                  0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                  /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
        { intros k Hk.
          assert (INk : In (GzCallAU.to_ablockS k) (blocksA LB LBL4 FK))
            by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hk).
          exact (L3 _ _ _ _ _ _ AH4 INk). }
         
        assert (AFT : forall m5 : mem,
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(p + 144, p + 148); (p + 16, p + 24)] m4 m5 ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m4 m5 -> Mem.mem_inv psegsAUS m5 ->
                  rw_cells psegsAUS m5 (p + 144) [C4 (Z_to_bv 64 (gz_avail_in g4 - r))] ->
                  rw_cells psegsAUS m5 (p + 16) [C8 (Z_to_bv 64 (gz_pos g4 - r))] ->
                  rw_cells psegsAUS m5 (bv_unsigned sp - 128)
                    [CB 24%nat j; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0;
                     C8 ra]
                  /\ stk psegsAUS m5 lo (bv_unsigned sp - 128)
                  /\ whandleA m5 d4 LBL4 p g5
                  /\ rw_cells psegsAUS m5 (p + 120) [C4 (Z_to_bv 64 (gz_err g4))]
                  /\ GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL4 FK) (bv_unsigned sp - 128) (bv_unsigned sp)
                       (gzfpA (Lof d2 LBL2) p g2) [(p + 144, p + 148); (p + 16, p + 24)]
                  /\ GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL4 FK) (bv_unsigned sp - 128) (bv_unsigned sp)
                       (fun a => gzfpA (Lof d2 LBL2) p g2 a /\ gzfpA (Lof d4 LBL4) p g5 a)
                       [(p + 144, p + 148); (p + 16, p + 24)]).
        { intros m5 MU5 WM5 MI5 HA5 HP5.
          split; [| split; [| split; [| split; [| split]]]].
          - apply (GzStateP.rw_cells_agree psegsAUS m4 m5 (bv_unsigned sp - 128) _ FR4 WM5).
            intros a Ha. cbn in Ha. apply MU5. rewrite wa_unsigned by (clear - Ha LOS LO0 SPB; lia).
            cbn [outside]. split; [clear - Ha PB LOA LOS; lia | split; [clear - Ha PB LOA LOS; lia | exact I]].
          - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport psegsAUS [(p + 144, p + 148); (p + 16, p + 24)]
                     m4 m5 lo (bv_unsigned sp - 128) ST4 MU5 WM5).
            intros x Hx. left. cbn [outside]. split; [clear - Hx PB LOA; lia | split; [clear - Hx PB LOA; lia | exact I]].
          - exact (gzv_tl_undo_whA gz_defrep gz_infrep FDK FIK m4 m5 d4 LBL4 p g4 r WHC4 SZ4' NX4 R0 (proj1 A4r)
                     (proj2 (proj2 A4r)) (proj1 (proj2 A4r)) (proj1 P4r) HBL4 Hp PB MU5 WM5 HA5 HP5).
          - apply (GzStateP.rw_cells_agree psegsAUS m4 m5 (p + 120) _ C120_4 WM5).
            intros a Ha. cbn in Ha. apply MU5. rewrite wa_unsigned by (clear - Ha Hp P64; lia).
            cbn [outside]. split; [clear - Ha; lia | split; [clear - Ha; lia | exact I]].
          - unfold GzDpostSeqAU.gz_wfx_okA.
            constructor; [| constructor; [| constructor]];
              (right; split; [exists kS4; split; [exact INS4 | cbn [fst snd]; clear - AkS4 SkS4; lia]
                             | intros a Ha; cbn [fst snd] in Ha; unfold GzStateBlkA.gzfpA; left; clear - Ha; lia]).
          - unfold GzDpostSeqAU.gz_wfx_okA.
            constructor; [| constructor; [| constructor]];
              (right; split; [exists kS4; split; [exact INS4 | cbn [fst snd]; clear - AkS4 SkS4; lia]
                             | intros a Ha; cbn [fst snd] in Ha; split; unfold GzStateBlkA.gzfpA; left; clear - Ha; lia]). }
        destruct (Z.eqb_spec (gz_again g4) 0) as [AG0 | AG1].
        *  
          replace (negb (gz_again g5 =? 0)) with false
            by (change (gz_again g5) with (gz_again g4); rewrite AG0; reflexivity).
          cbv beta iota.
          apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD
                   RNG4 _ ZHooksD.G0 _ (gz_err g5, g5) d4 st4).
          { reflexivity. }
          rewrite (ret_pc_even (AddrAUS.f_gzvprintf + 0x4c8) (conj RA0 RA1) RA2).
          eapply GzipPrintfTailWalkAU.gzv_after_vac1_walkA with (m := m4) (p := p) (r := r) (av := gz_avail_in g4)
            (ps := gz_pos g4) (ag := gz_again g4);
            [ exact Hp | exact P64 | rewrite U1; discriminate | exact Ha0 | exact Hs2' | exact Hs3' | exact Hs4'
            | rewrite SPU; replace (bv_unsigned sp-128+16) with (bv_unsigned sp-112) by lia; exact SLOT4
            | rewrite SPU; eapply ExecF.rng_sub; [exact FSTK4|clear - LOS;lia|lia]
            | rewrite SPU; clear - SPB;lia | exact USH120 | exact USHB | exact USH144 | clear - R0; lia | clear - A4r; lia | exact (proj1 (proj2 A4r))
            | exact (proj1 P4r) | exact (proj2 P4r) | exact RAG4 | exact C144_4 | exact C16_4 | exact C76_4 | exact MI4
            | exact BLK4 | exact FP4 | | ].
          -- intros AGz a0'' a1'' m5 MU5 WM5 MI5 HA5 HP5.
             destruct (AFT m5 MU5 WM5 MI5 HA5 HP5) as (FR5 & ST5 & WH5 & C120_5 & WF16 & _).
             pose proof WH5 as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                     & _ & _ & _ & _ & _ & _ & BLK5) & _ & _ & _).
             eapply GzipPrintfEntryWalkAU.gzv_ret_err_walkA with (lo := lo) (p := p) (e := gz_err g4);
               [ exact Hp | exact P64 | exact U120 | exact RER4 | exact C120_5 | exact BLK5 | exact FP4 | exact FR5
               | exact ST5 | exact LOA | exact LOS | exact SPB | exact FSTK4 | exact MI5 | ].
             intros a0v Ha0v STKf. apply ExecF.evtF_done.
             assert (EA : a0v = Z_to_bv 64 (gz_err g4)) by (apply bv_eq; rewrite Ha0v, unsigned_lit_wrap; reflexivity).
             rewrite EA.
             exact (POSTG m5 [(p + 144, p + 148); (p + 16, p + 24)] g5 (gz_err g4) a1'' (Z_to_bv 64 1) MU5 WM5 WF16 MI5 STKf
                      (gzv_tl_ahandleA m5 d4 LBL4 p g5 WH5)).
          -- intros AGn. exfalso. exact (AGn AG0).
        *  
          replace (negb (gz_again g5 =? 0)) with true
            by (change (gz_again g5) with (gz_again g4); rewrite (proj2 (Z.eqb_neq _ _) AG1); reflexivity).
          cbv beta iota.
          apply GzVprintfKitAU.gzv_implMDA_prefixA.
          rewrite (ret_pc_even (AddrAUS.f_gzvprintf + 0x4c8) (conj RA0 RA1) RA2).
          eapply GzipPrintfTailWalkAU.gzv_after_vac1_walkA with (m := m4) (p := p) (r := r) (av := gz_avail_in g4)
            (ps := gz_pos g4) (ag := gz_again g4);
            [ exact Hp | exact P64 | rewrite U1; discriminate | exact Ha0 | exact Hs2' | exact Hs3' | exact Hs4'
            | rewrite SPU; replace (bv_unsigned sp-128+16) with (bv_unsigned sp-112) by lia; exact SLOT4
            | rewrite SPU; eapply ExecF.rng_sub; [exact FSTK4|clear - LOS;lia|lia]
            | rewrite SPU; clear - SPB;lia | exact USH120 | exact USHB | exact USH144 | clear - R0; lia | clear - A4r; lia | exact (proj1 (proj2 A4r))
            | exact (proj1 P4r) | exact (proj2 P4r) | exact RAG4 | exact C144_4 | exact C16_4 | exact C76_4 | exact MI4
            | exact BLK4 | exact FP4 | | ].
          -- intros AGz. exfalso. exact (AG1 AGz).
          -- intros AGn a0'' a1'' a2'' m5 Ha0'' Ha1'' Ha2'' MU5 WM5 MI5 HA5 HP5.
             destruct (AFT m5 MU5 WM5 MI5 HA5 HP5) as (FR5 & ST5 & WH5 & C120_5 & WF16 & WF16b).
             apply ExecF.evtF_done. cbv beta.
             assert (MID5 : midA ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL RNG m d LB LBL FK p g lo B A VA fmt
                              slots args r GzOpenS.GZERROR_TICKS m5 st4 d4 LBL4 g5 fc4 RNG4).
             { apply (H_MID ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m AL RNG st d LB LBL FK p g lo B
                        A VA fmt slots args ps r canary T_REST m2 st2 d2 LBL2 g2 fc2 RNG2
                        [(p + 144, p + 148); (p + 16, p + 24)] [(p + 144, p + 148); (p + 16, p + 24)] m3 m4 m5
                        VDEP 1 GzOpenS.GZERROR_TICKS (gzfpA (Lof d2 LBL2) p g') st4 d4 LBL4 fc4 RNG4 g5).
               - exact HPRE.
               - exact HMID.
               - exact MU3.
               - exact WM3.
               - exact WF14.
               - intros x Hx. cbn [outside]. split; [clear - Hx PB LOA; lia | split; [clear - Hx PB LOA; lia | exact I]].
               - exact VD0.
               - exact VDS.
               - exact VD8.
               - exact CP4.
               - intros a Ha. exact Ha.
               - exact BK4.
               - exact LK4.
               - exact OK4.
               - exact SCH4.
               - exact CFG4.
               - exact ALC4.
               - apply Z.leb_le. vm_compute. reflexivity.
               - unfold GzVprintfSAU.GZVACATE_TICKS_A. apply Z.leb_le. vm_compute. reflexivity.
               - exact MU5.
               - exact WM5.
               - exact WF16b.
               - intros x Hx. cbn [outside]. split; [clear - Hx PB LOA; lia | split; [clear - Hx PB LOA; lia | exact I]].
               - exact MI5.
               - exact WH5.
               - change (gz_size g5) with (gz_size g4). clear - SZ4'. lia.
               - 

                 intros a Ha.
                 assert (NEW5 : forall b, In b (gz_blks g5) -> In b (gz_blks g2) \/ DState.d_alloc_n d2 <= Z.of_N b).
                 { intros b Hb. change (gz_blks g5) with (gz_blks g4) in Hb.
                   apply KIN. eapply Permutation_in; [exact PM4 | exact Hb]. }
                 assert (SELF5 : gz_self g5 = gz_self g2)
                   by (change (gz_self g5) with (gz_self g4); rewrite SF4; reflexivity).
                 destruct (GzFpKeepSAU.fpk_a_of AHEAPS A_BLKEQ A_PNODUP AL RNG4 _ d2 d4 LB LBL2 LBL4 FK m4 p g2 g5
                             (gzfpA (Lof d2 LBL2) p g2) AH4 P2 P3 LR4 ND4 KP4 BK4 X11 SELF5 NEW5 a Ha)
                   as [H | [H | H]].
                 + right. left. exact H.
                 + right. left. exact H.
                 + destruct Ha as [Hst | (b & k & Hb & Hns & Hk & Hr)].
                   * right. left. left. exact Hst.
                   * destruct (GzFpKeepSAU.in_ablk3_dec LBL a) as [(k0 & Ik0 & Hr0) | NLb].
                     -- pose proof CPO1 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & KP1 & _) & _).
                        destruct (KP1 k0 Ik0) as [I2 | W1].
                        ++ exfalso. apply H. exists k0. split; [apply in_or_app; right; exact I2 | exact Hr0].
                        ++ destruct (W1 a Hr0) as [HE | HC]; [left; exact HE | right; left; exact HC].
                     -- right. right.
                        assert (Ik : In k LBL4) by exact (LibBlkMapA.bmapA_In _ _ _ _ Hk).
                        assert (IkL : In (GzCallAU.to_ablockS k) (blocksA LB LBL4 FK))
                          by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right;
                              exact Ik).
                        pose proof CP0 as [(AHe & _) _].
                        apply (A_FRESH AL AL RNG RNG4 _ _ (blocksA LB LBL FK) (blocksA LB LBL4 FK) m m4 k (bv_unsigned sp) a
                                 AHe AH4 IkL Hr).
                        ** intros (bb & Hbb & Hra). unfold GzCallAU.gz_blocksA in Hbb. apply in_app_or in Hbb.
                           destruct Hbb as [Hbb | Hbb].
                           --- apply in_map_iff in Hbb. destruct Hbb as (k1 & <- & Hk1). apply in_app_or in Hk1.
                               destruct Hk1 as [Hk1 | Hk1].
                               +++ apply H. exists k1. split; [apply in_or_app; left; exact Hk1 | exact Hra].
                               +++ apply NLb. exists k1. split; [exact Hk1 | exact Hra].
                           --- apply (A_FK AL RNG4 _ LB LBL4 FK m4 k a AH4 (in_or_app _ _ _ (or_intror Ik)) Hr).
                               exists bb. split; [exact Hbb | exact Hra].
                        ** pose proof (L3 _ _ _ _ _ _ AH4 IkL) as (_ & _ & HT).
                           change (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) in HT. clear - Hr HT LOA LOS. lia.
               - change (gz_pos g5) with (gz_pos g4 - r). change (gz_skip g5) with (gz_skip g4).
                 change (gz_have g5) with (gz_have g4).
                 clear - POS2 PO4 SK4 HV4' EPg EKg EHg. revert POS2. unfold GzBoundS.GZ_OFF_MAX, GZ_OFF_MAX.
                 intros POS2. lia.
               - 

                 intros x Hx Hfp.
                 assert (NEW5 : forall b, In b (gz_blks g5) -> In b (gz_blks g2) \/ DState.d_alloc_n d2 <= Z.of_N b).
                 { intros b Hb. change (gz_blks g5) with (gz_blks g4) in Hb.
                   apply KIN. eapply Permutation_in; [exact PM4 | exact Hb]. }
                 assert (SELF5 : gz_self g5 = gz_self g2)
                   by (change (gz_self g5) with (gz_self g4); rewrite SF4; reflexivity).
                 pose proof (GzFpKeepSAU.fpk_a_of AHEAPS A_BLKEQ A_PNODUP AL RNG4 _ d2 d4 LB LBL2 LBL4 FK m4 p g2 g5
                               (gzfpA (Lof d2 LBL2) p g2) AH4 P2 P3 LR4 ND4 KP4 BK4 X11 SELF5 NEW5) as FPK5.
                 destruct (gzv_tl_argreg2A m m2 (Lof d LBL) (Lof d2 LBL2) p g g2 (blocksA LB LBL FK) sp tp slots args x
                             ARG ARG2 Hx) as (w & s & Hreg & A1 & A2).
                 unfold GzVprintfSAU.arg_vpA in A1, A2. cbv beta iota in A1, A2.
                 destruct A1 as (sl1 & _ & _ & PD1 & _ & _ & _ & OFF1 & _).
                 destruct A2 as (sl2 & _ & _ & PD2 & _ & _ & POSN & OFF2 & KIND).
                 unfold GzipPrintfHeadStepAU.gzv_s_regA in Hreg.
                 assert (ZL0 : 0 <= Prelim.zlength s) by (unfold Prelim.zlength; apply Zle_0_nat).
                 assert (ZS1 : 0 <= Prelim.zlength sl1) by (unfold Prelim.zlength; apply Zle_0_nat).
                 assert (ZS2 : 0 <= Prelim.zlength sl2) by (unfold Prelim.zlength; apply Zle_0_nat).
                 pose proof CPO1 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & KP1 & _) & _).
                 assert (KEY : forall y, bv_unsigned w <= y < bv_unsigned w + Prelim.zlength s + 1 ->
                           gzfpA (Lof d4 LBL4) p g5 y -> False).
                 { intros y Hy Hfy.
                   destruct (FPK5 y Hfy) as [H | [H | H]];
                     [exact (OFF2 y ltac:(clear - Hy ZS2; lia) H) | exact (OFF2 y ltac:(clear - Hy ZS2; lia) H) |].
                   destruct Hfy as [Hst | (b & k & Hb & Hns & Hk & Hr)];
                     [exact (OFF2 y ltac:(clear - Hy ZS2; lia) (or_introl Hst)) |].
                   assert (Ik : In k LBL4) by exact (LibBlkMapA.bmapA_In _ _ _ _ Hk).
                   assert (IkL : In (GzCallAU.to_ablockS k) (blocksA LB LBL4 FK))
                     by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right;
                         exact Ik).
                   pose proof (L3 _ _ _ _ _ _ AH4 IkL) as (_ & _ & HT).
                   change (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) in HT.
                   destruct POSN as [PBEL | PABV]; [| clear - Hy Hr HT LOA LOS PABV; lia].
                   destruct KIND as [(GL & _) | (HP & _)].
                   + destruct GL as (P0 & k0 & IR & _ & GP1 & GP2).
                     pose proof (gzv_tl_globs_imgA P0 k0 IR) as GI.
                     pose proof (A_IMG _ _ _ _ _ _ AH4 IkL) as AI0.
                     change (AddrAUS.img_hi <= LibBlkMapA.ab3_addr k) in AI0.
                     clear - Hy Hr GP1 GP2 GI AI0. lia.
                   + destruct HP as (kb & Ikb & HB1 & HB2).
                     unfold GzCallAU.gz_blocksA in Ikb. apply in_app_or in Ikb. destruct Ikb as [Ikb | Ikb].
                     * apply in_map_iff in Ikb. destruct Ikb as (kb' & Ekb & Ikb').
                       assert (EA : LibBlkMapA.ab3_addr kb' = LibBlkMapA.ab3_addr kb)
                         by exact (f_equal OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr Ekb).
                       assert (ES : LibBlkMapA.ab3_size kb' = LibBlkMapA.ab3_size kb)
                         by exact (f_equal OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size Ekb).
                       assert (Hy' : LibBlkMapA.ab3_addr kb' <= y < LibBlkMapA.ab3_addr kb' + LibBlkMapA.ab3_size kb')
                         by (clear - Hy HB1 HB2 EA ES ZL0; lia).
                       apply in_app_or in Ikb'. destruct Ikb' as [Ikb' | Ikb'].
                       -- apply H. exists kb'. split; [apply in_or_app; left; exact Ikb' | exact Hy'].
                       -- destruct (KP1 kb' Ikb') as [I2 | W1].
                          ++ apply H. exists kb'. split; [apply in_or_app; right; exact I2 | exact Hy'].
                          ++ destruct (W1 y Hy') as [HE | HC].
                             ** exact (OFF1 y ltac:(clear - Hy ZS1; lia) HE).
                             ** exact (OFF2 y ltac:(clear - Hy ZS2; lia) HC).
                     * apply (A_FK AL RNG4 _ LB LBL4 FK m4 k y AH4 (in_or_app _ _ _ (or_intror Ik)) Hr).
                       exists (GzCallAU.to_ablockS kb). split; [exact Ikb |].
                       change (LibBlkMapA.ab3_addr kb <= y < LibBlkMapA.ab3_addr kb + LibBlkMapA.ab3_size kb).
                       clear - Hy HB1 HB2 ZL0. lia. }
                 destruct (Z_lt_le_dec x (bv_unsigned w + Prelim.zlength s + 1)) as [XS | XN].
                 + exact (KEY x ltac:(clear - Hreg XS; lia) Hfp).
                 + destruct (FPK5 x Hfp) as [H | [H | H]];
                     [exact (OFF2 x ltac:(clear - Hreg PD2 ZS2; lia) H)
                     | exact (OFF2 x ltac:(clear - Hreg PD2 ZS2; lia) H) |].
                   destruct Hfp as [Hst | (b & k & Hb & Hns & Hk & Hr)];
                     [exact (OFF2 x ltac:(clear - Hreg PD2 ZS2; lia) (or_introl Hst)) |].
                   assert (Ik : In k LBL4) by exact (LibBlkMapA.bmapA_In _ _ _ _ Hk).
                   assert (IkL : In (GzCallAU.to_ablockS k) (blocksA LB LBL4 FK))
                     by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right;
                         exact Ik).
                   pose proof (ZdEndA2S.ablk3_factsA AI _ _ _ _ _ k (H_AHEAP_AI _ _ _ _ _ AH4) IkL)
                     as (_ & _ & _ & AL16 & _).
                   change (LibBlkMapA.ab3_addr k mod 16 = 0) in AL16.
                   assert (NUL : LibBlkMapA.ab3_addr k <= bv_unsigned w + Prelim.zlength s + 1 - 1
                                 < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
                   { clear - Hreg XN Hr AL16 ZL0. Z.div_mod_to_equations. lia. }
                   apply (KEY (bv_unsigned w + Prelim.zlength s + 1 - 1) ltac:(clear - ZL0; lia)).
                   right. exists b, k. split; [exact Hb |]. split; [exact Hns |]. split; [exact Hk | exact NUL]. }
             apply (H_STALL ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m AL RNG st d LB LBL FK p g lo B A
                      VA fmt slots args ps r canary t0' t1' t2' s3' a0 a0'' a1'' a2'' b3 b4 b5 b6 b7
                      s2' s4' (Z_to_bv 64 (ShadowA.shadow_of (p+120))) (Z_to_bv 64 (ShadowA.shadow_of (p+120))) x6 x4 (Z_to_bv 64 (p+120))
                      (Z_to_bv 64 ShadowA.SHB) (Z_to_bv 64 (ShadowA.shadow_of (p + 40)))
                      (Z_to_bv 64 (ShadowA.shadow_of (p+136))) t3' t4' t5' t6' F4 fc4 m5 st4 d4 LBL4 g5 RNG4);
               [ exact HPRE | exact MID5 | exact original | change (gz_again g5) with (gz_again g4); exact AG1 | exact U120
               | exact USH120 | exact Ha0'' | exact Ha1'' | exact Ha2'' ].
  Qed.
End GzVprintfTailA.
