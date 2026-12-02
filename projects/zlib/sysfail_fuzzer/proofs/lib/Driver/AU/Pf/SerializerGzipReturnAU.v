(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem RunConst Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import ABase AImg AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMallocTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU ShadowA DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Export ShzArithA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU A_vnvA ShadowKitA LibRepA NoteKitA A_serfrSAU A_serKeptA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require SAUSpInv FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwbodyFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA GlobShzA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState FP.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Local Open Scope Z_scope.
#[local] Abbreviation Saddr F := (ac_sp F + SAU_S_OFF).
#[local] Abbreviation Wret F := (A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F) ++ [(Saddr F, Saddr F + 20)]).
#[local] Abbreviation FB3 f := (ABase.mkABlock (ABase.ABFake 3) f (AFake_iface.fk_fsize 3)).
#[local] Abbreviation Wrel F f := ([(f,f+8); (shadow_of f,shadow_of f+64);
   (AFake_iface.fflag (ac_L F) 3 f, AFake_iface.fflag (ac_L F) 3 f+1)]).

#[local] Abbreviation DWIN := AddrAUS.d_ser_win.
#[local] Abbreviation Wdict F := ((DWIN,DWIN+32768)::Wret F).
Definition dictionary_storage (m:mem) := exists bytes,rw_cells psegsAUS m DWIN [CB 32768 bytes].
Section Geometry.
  Context {rc : runConstT}.
  Variables (F : actxA) (K : SAUSpInv.spconstSAU) (SPE : Z).
  Hypothesis CTX : SAUSpInv.spctx_okSAU F K SPE.

  Lemma gz_return_shadowSAU : forall me mt,
    stk_shz0 psegsAUS me (ac_sp F) ARM_STACK_A ->
    munch ((ac_sp F-160,ac_sp F) :: (A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F-160)
       ++ [(Saddr F,Saddr F+20)])) me mt ->
    stk_shz0 psegsAUS mt (ac_sp F-160) (ARM_STACK_A-160) ->
    stk_shz0 psegsAUS mt (ac_sp F) ARM_STACK_A.
  Proof.
    intros me mt ZE MU ZT.
    pose proof (proj1 CTX) as (SP32 & LO & ROOM & AB & AB47 & _ & _ & _ & FK & _).
    pose proof (@ATOP_lo rc) as TL. pose proof (@ATOP_hi rc) as TH.
    unfold stk_shz0 in *.
    assert (TOP : shz0 psegsAUS me (ac_sp F-160) 160) by
      (apply (ShadowKitA.shz0_sub psegsAUS me (ac_sp F-ARM_STACK_A) ARM_STACK_A); unfold ARM_STACK_A in *; try lia; exact ZE).
    assert (TOP' : shz0 psegsAUS mt (ac_sp F-160) 160).
    { eapply ASpPresSAU.shz0_munchA; [exact TOP|exact MU|].
      cbn [A_vnvA.vnv_entW app disjoint_from]. rewrite ShzArithA.nshz_val by (unfold ARM_STACK_A in *; lia).
      rewrite !ShzArithA.shadow_of_div.
      unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS,AFake_iface.FAKESZ,SHB,SAU_S_OFF,ARM_STACK_A in *.
      repeat split; try exact I; Z.div_mod_to_equations; lia. }
    replace (ac_sp F-160-(ARM_STACK_A-160)) with (ac_sp F-ARM_STACK_A) in ZT by lia.
    replace (ac_sp F-160) with (ac_sp F-ARM_STACK_A+(ARM_STACK_A-160)) in TOP' by lia.
    pose proof (ShadowKitA.shz0_app psegsAUS mt (ac_sp F-ARM_STACK_A) (ARM_STACK_A-160) 160 ltac:(unfold ARM_STACK_A in *; lia)
      ltac:(unfold ARM_STACK_A; lia) ltac:(lia)
      ltac:(unfold ARM_STACK_A; Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia)
      ltac:(lia) ZT TOP') as H.
    replace (ARM_STACK_A-160+160) with ARM_STACK_A in H by lia. exact H.
  Qed.
  Local Lemma s_below_aux : Saddr F + 20 <= ac_ab F.
  Proof.
    pose proof (SAUSpInv.spctx_tr_stackSAU F K SPE CTX) as T.
    destruct CTX as (AO & _ & _ & ES & A16 & AB & _).
    destruct AO as (_ & LO & _). pose proof (@ATOP_lo rc).
    unfold SAUSpInv.TR_STACK_SAU, SAU_TR_FRAME, ARM_STACK_A in T.
    destruct (sau_tr_s1_cases SPE ltac:(lia) A16) as ([E|E] & _); unfold SAU_S_OFF; lia.
  Qed.
  Local Ltac geometry :=
    pose proof (proj1 CTX) as (SP32 & LO & ROOM & AB & AB47 & _ & _ & _ & FK & _);
    pose proof (@ATOP_lo rc); pose proof (@ATOP_hi rc);
    cbn [A_vnvA.vnv_entW app outside disjoint_from];
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, AFake_iface.FAKESZ, ARM_STACK_A, SAU_S_OFF in *;
    rewrite ?ShzArithA.shadow_of_div in *; unfold SHB in *;
    repeat split; try exact I; Z.div_mod_to_equations; lia.
  Local Lemma ret_img : forall A n, 0 <= A -> A+n <= AddrAUS.img_hi -> disjoint_from (Wret F) A n.
  Proof. intros; geometry. Qed.
  Local Lemma ret_lowsh : forall A n, SHB <= A -> A+n <= SHB + AddrAUS.img_hi/8 -> disjoint_from (Wret F) A n.
  Proof. intros; geometry. Qed.
  Local Lemma ret_high : forall A n, ac_ab F <= A -> disjoint_from (Wret F) A n.
  Proof. intros; pose proof s_below_aux; geometry. Qed.
  Local Lemma ret_stack : forall x, ac_sp F <= x -> ~ (Saddr F <= x < Saddr F + 20) -> outside (Wret F) x.
  Proof. intros; geometry. Qed.
  Local Lemma ret_stack_sh : forall x, ac_sp F <= x < 2^47 -> outside (Wret F) (shadow_of x).
  Proof. intros; geometry. Qed.
  Local Lemma dict_img A n : 0<=A -> A+n<=AddrAUS.img_hi ->
    (A+n<=DWIN \/ DWIN+32768<=A) -> disjoint_from (Wdict F) A n.
  Proof. intros;split;[assumption|apply ret_img;assumption]. Qed.
  Local Lemma dict_lowsh A n : SHB<=A -> A+n<=SHB+AddrAUS.img_hi/8 -> disjoint_from (Wdict F) A n.
  Proof. intros;split;[right;unfold SHB in *;lia|apply ret_lowsh;assumption]. Qed.
  Local Lemma dict_high A n : ac_ab F<=A -> disjoint_from (Wdict F) A n.
  Proof. intros;split;[right;pose proof (proj1 CTX) as (_ & LO & ROOM & AB & _);pose proof (@ATOP_lo rc);unfold ARM_STACK_A in *;lia|apply ret_high;assumption]. Qed.
  Local Lemma dict_stack x : ac_sp F<=x -> ~(Saddr F<=x<Saddr F+20) -> outside (Wdict F) x.
  Proof. intros;split;[pose proof (proj1 CTX) as (_ & LO & ROOM & _);pose proof (@ATOP_lo rc);unfold ARM_STACK_A in *;lia|apply ret_stack;assumption]. Qed.
  Local Lemma dict_stack_sh x : ac_sp F<=x<2^47 -> outside (Wdict F) (shadow_of x).
  Proof. intros;split;[pose proof (proj1 CTX) as (_ & LO & ROOM & _);pose proof (@ATOP_lo rc);rewrite ShzArithA.shadow_of_div;unfold SHB,ARM_STACK_A in *;Z.div_mod_to_equations;lia|apply ret_stack_sh;assumption]. Qed.
End Geometry.

Local Lemma glob_ret : forall W m m', munch W m m' -> wmono psegsAUS m m' ->
  (forall a n, SHB <= a -> a+n <= SHB + AddrAUS.img_hi/8 -> disjoint_from W a n) ->
  glob_shzSAU m -> glob_shzSAU m'.
Proof.
  intros W m m' MU WM DS ((G & W1 & W2 & W3) & S & W4).
  assert (D : forall p n, 0 <= p -> 0 < n -> p+n <= AddrAUS.img_hi ->
      disjoint_from W (shadow_of p) (Z.of_nat (nshz p n))).
  { intros p n B N H. apply DS; rewrite ShzArithA.shadow_of_div;
      rewrite ?ShzArithA.nshz_val by lia; Z.div_mod_to_equations; lia. }
  assert (ZS : forall p n, 0 <= p -> 0 < n -> p+n <= AddrAUS.img_hi ->
        shz psegsAUS m p n -> shz psegsAUS m' p n).
  { intros. eapply A_uwbodyFS.shz_munch; [eassumption|eassumption|eassumption|exact MU|apply D; assumption]. }
  assert (Z0 : forall p n, 0 <= p -> 0 < n -> p+n <= AddrAUS.img_hi ->
        shz0 psegsAUS m p n -> shz0 psegsAUS m' p n).
  { intros. eapply ASpPresSAU.shz0_munchA; [eassumption|exact MU|apply D; assumption]. }
  assert (WW : forall p n, shw psegsAUS m p n -> shw psegsAUS m' p n)
    by (intros p n H; eapply wr_at_transport; [exact H|exact WM]).
  split; [split|split].
  - apply Forall_forall. intros row IN. pose proof GlobShzA.asan_globals_rowsA as B.
    rewrite Forall_forall in B,G. destruct (B _ IN) as (BL & BH & _ & N).
    destruct (G _ IN) as [REL|SH]; [left; exact REL|right; apply ZS; try lia; exact SH].
  - exact (conj (WW _ _ W1) (conj (WW _ _ W2) (WW _ _ W3))).
  - unfold glob_stat_shzSAU in *. repeat match type of S with _ /\ _ => destruct S as [? S] end.
    unfold PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX, RERRNO_A,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END in *.
    repeat match goal with |- _ /\ _ => split end;
       first [apply ZS; [lia|lia|lia|assumption] | apply Z0; [lia|lia|lia|assumption]].
  - exact (WW _ _ W4).
Qed.

Section Static.
  Context {rc : runConstT}.
  Variables (F : actxA) (m m' : mem) (W : list (Z*Z)).
  Hypothesis MU : munch W m m'.
  Hypothesis WM : wmono psegsAUS m m'.
  Hypothesis IMG : forall A n, 0 <= A -> A+n <= AddrAUS.img_hi -> (A+n<=DWIN \/ DWIN+32768<=A) -> disjoint_from W A n.
  Hypothesis LOWSH : forall A n, SHB <= A -> A+n <= SHB + AddrAUS.img_hi/8 -> disjoint_from W A n.
  Hypothesis ABOVE : forall A n, ac_ab F <= A -> disjoint_from W A n.

    Local Lemma ret_aef_cells_frame_armA : forall (d : DS), aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m d -> aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d.
    Proof.
      intros d (A1 & A2 & A3 & (rest & LR & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [| split; [| split]].
      - eapply rw_cells_transport; [exact A1| exact MU| exact WM| apply IMG; cbn; lia].
      - eapply rw_cells_transport; [exact A2| exact MU| exact WM| apply IMG; cbn; lia].
      - eapply rw_cells_transport; [exact A3| exact MU| exact WM| apply IMG; cbn; lia].
      -
        exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
        match goal with |- disjoint_from _ _ ?n => replace n with 4096 by reflexivity end.
        apply IMG; cbn; lia.
    Qed.
    Local Lemma ret_astdout_ptr_cells_frame_armA : astdout_ptr_cells m -> astdout_ptr_cells m'.
    Proof.
      intros [U1 U2]. unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *. split.
      - eapply rw_cells_transport; [exact U1| exact MU| exact WM| apply IMG; cbn; lia].
      - eapply rw_cells_transport; [exact U2| exact MU| exact WM| apply IMG; cbn; lia].
    Qed.
    Local Lemma ret_rauxv_ok_frame_armA : rauxv_okA m (ac_ab F) -> rauxv_okA m' (ac_ab F).
    Proof.

      intros (av & vs & r & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, vs, r, rnd. split; [| split; [| split]].
      - unfold RAUXV_CELL in *. eapply rw_cells_transport; [exact C1| exact MU| exact WM| apply IMG; cbn; lia].
      - eapply bytes_at_transport; [exact B1| exact MU| apply ABOVE; lia].
      - eapply bytes_at_transport; [exact B2| exact MU| apply ABOVE; lia].
      - repeat (split; [assumption|]). exact XS.
    Qed.
    Local Lemma ret_penvA_m_frame_armA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m'.
    Proof.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m.
      intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
      split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashsafe.
        repeat split; apply IMG; lia.
      - exists can.
        split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]); cbn [cells_size csize Nat.add];
          cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard];
          apply IMG; lia.
      - split; [| exact LT].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| | exact LT].
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout))
          with ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)) in exact v).
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout))
          with ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)) in exact v).
        apply LOWSH; unfold SHB; pose proof (div8_bounds AddrAUS.img_hi); lia.
      - eapply Forall_impl; [| exact STRS]. intros [a str] (B & FBz & A1 & A2 & U & AW). cbn [fst snd] in *.
        split; [| split; [exact FBz| split; [exact A1| split; [exact A2| split]]]].
        + eapply bytes_at_transport; [exact B| exact MU|].
          rewrite length_app. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb. rewrite length_map.
          cbn [length]. unfold zlength in *. apply IMG; lia.
        + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          apply LOWSH; unfold SHB, zlength in *; Z.div_mod_to_equations; lia.
        + destruct AW as (AR & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW). split; [exact AR|]. split; [exact AN|].
          exists RLO, RHI. repeat (split; [assumption|]). unfold shw in *. eapply wr_at_transport; [exact SW| exact WM].
    Qed.

End Static.

Section Restore.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  Hypothesis LAWS : LibRepA.lib_lawsA librep hp.
  Local Notation HA := (AMalloc_iface.AHEAP AI).

  Local Lemma heap_shadow_eq : forall L RNG st LB m m' p A n x,
    HA L RNG st LB m -> HA L RNG st LB m' -> In (ABase.mkABlock (ABase.ABHeap p) A n) LB ->
    A <= x < A+n -> m' (Mem.wa (shadow_of x)) = m (Mem.wa (shadow_of x)).
  Proof.
    intros L RNG st LB m m' p A n x H0 H1 IN HX.
    pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ p A n H0 IN) as (_ & (_ & _ & _ & ALIGN) & _ & _ & S0 & _).
    pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ p A n H1 IN) as (_ & _ & _ & _ & S1 & _).
    set (g := x/8 - A/8).
    assert (G0 : 0 <= g) by (unfold g; Z.div_mod_to_equations; lia).
    assert (G1 : 8*g < n) by (unfold g; Z.div_mod_to_equations; lia).
    replace (shadow_of x) with (AsanEmbed.shad A+g).
    - rewrite (S1 g G0 G1), (S0 g G0 G1). reflexivity.
    - unfold g, AsanEmbed.shad, shadow_of, SHB, AsanEmbed.ASHOFF; rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia.
  Qed.

  Local Lemma arena_ret : forall LB W m m' head ar LA,
    A_serKeptA.ser_keepA LB W m m' -> (forall b, In b LA -> In (to_ablock b) LB) ->
    arena_chain psegsAUS m head ar LA -> arena_chain psegsAUS m' head ar LA.
  Proof.
    intros LB W m m' head ar. revert head.
    induction ar as [|[b t] ar IH]; intros head LA KP IN CH; destruct LA as [|[[b' A] sz] LA]; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
    exists next. split.
    - eapply A_serKeptA.ser_keep_cellsA; [exact CELLS|exact KP|]. intros x HX.
      apply (A_serKeptA.ser_kept_blk LB W _ x (IN _ (or_introl eq_refl))). cbn in HX |- *; lia.
    - apply IH; [exact KP| |exact CH']. intros bb Hb. apply IN; right; exact Hb.
  Qed.

  Local Lemma scratch_ret : forall F LA LBL d m m',
    A_serKeptA.ser_keepA (LBa F LA LBL) (Wdict F) m m' ->
    (forall A n, 0 <= A -> A+n <= AddrAUS.img_hi -> (A+n<=DWIN \/ DWIN+32768<=A) -> disjoint_from (Wdict F) A n) ->
    scratch_okA m d LA -> scratch_okA m' d LA.
  Proof.
    intros F LA LBL d m m' KP IMG (H1 & H2 & H3 & H4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & E & C1 & C2 & C3 & C4 & B1 & B2 & B3).
    pose proof (A_serKeptA.ser_keep_munchA _ _ _ _ KP) as MU.
    refine (conj H1 (conj H2 (conj H3 (conj H4 _)))). exists LA0,p1,p2,p3,p4,A1,A2,A3,A4,j1,j2,j3.
    split; [exact E|]. do 4 (split; [eapply ASpPresSAU.rw_cells_munchD; [eassumption|exact MU|apply IMG; cbn; lia]|]).
    repeat match goal with |- _ /\ _ => split end;
      lazymatch goal with
      | |- rw_cells _ _ (?a + 16) ?cs =>
        match goal with B : rw_cells _ m (a+16) cs |- _ =>
          eapply A_serKeptA.ser_keep_cellsA; [exact B|exact KP|]; intros x X;
          lazymatch a with
          | A1 => apply (A_serKeptA.ser_kept_blk _ _ (to_ablock (p1,A1,8208)))
          | A2 => apply (A_serKeptA.ser_kept_blk _ _ (to_ablock (p2,A2,16400)))
          | A3 => apply (A_serKeptA.ser_kept_blk _ _ (to_ablock (p3,A3,32784)))
          end;
          [apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; rewrite E; apply in_or_app; right; simpl; tauto
          | lazymatch a with
            | A1 => change (A1+16 <= x < A1+16+8192) in X
            | A2 => change (A2+16 <= x < A2+16+16384) in X
            | A3 => change (A3+16 <= x < A3+16+32768) in X
            end; cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]; lia]
        end
      end.
  Qed.

  Lemma gz_return_restoreSAU : forall F K SPE RNG d st c LA LBL errv m m',
    SAUSpInv.spctx_okSAU F K SPE -> MemInvAo librep hp AI F RNG d st m c LA LBL errv ->
    A_serKeptA.ser_keepA (LBa F LA LBL) (Wdict F) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    HA (ac_L F) RNG (psa_m st) (LBa F LA LBL) m' -> stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A -> dictionary_storage m' ->
    MemInvAc librep hp AI F RNG d st m' c /\ presFA AI F (SAU_ser_callS.winSerSAU F) m m' /\
    (forall a, Saddr F <= a < Saddr F+20 -> m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a)) /\
          (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)).
  Proof.
    intros F K SPE RNG d st c LA LBL errv m m' CTX MO KP WM MI1 HP1 SZ1 BUF.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr) & ERRV & SYS & SBUF & GZ).
    fold (LBa F LA LBL) in HP.
    pose proof (proj1 CTX) as AO. pose proof (actx_okA_site F AO) as (SP32 & LO & ROOM & AB & AB47 & FR32 & INBUF & TOP & FK & FKA & (cf & INF & FSZ) & _).
    pose proof (@ATOP_lo rc) as TL. pose proof (@ATOP_hi rc) as TH.
    pose proof (s_below_aux F K SPE CTX) as SB.
    pose proof (dict_img F K SPE CTX) as IMG. pose proof (dict_lowsh F K SPE CTX) as LOWSH. pose proof (dict_high F K SPE CTX) as ABOVE.
    pose proof (A_serKeptA.ser_keep_munchA _ _ _ _ KP) as MU.
    assert (HBL : forall b, In b (ac_lb F ++ LA ++ LBL) -> forall x, ab3_addr b <= x < ab3_addr b+ab3_size b ->
        A_serKeptA.ser_keptA (LBa F LA LBL) (Wdict F) x).
    { intros [[p A] n] IN x B. exact (A_serKeptA.ser_kept_blk _ _ _ x (In_LBa_l _ _ _ _ IN) B). }
    assert (HBLS : forall b, In b (LBa F LA LBL) -> forall x, ABase.ab_addr b <= x < ABase.ab_addr b+ABase.ab_size b ->
        m' (Mem.wa (shadow_of x)) = m (Mem.wa (shadow_of x))).
    { intros [[p|cl] A n] IN x X.
      - exact (heap_shadow_eq _ _ _ _ _ _ p A n x HP HP1 IN X).
      - pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B & _ & T).
        cbn [ABase.ab_addr ABase.ab_size] in X,B,T. apply KP.
        + rewrite ShzArithA.shadow_of_div. unfold SHB, ABase.AIMG_HI in *. Z.div_mod_to_equations; lia.
        + right; right. exists x; split; [exists cl,A,n; tauto|reflexivity]. }
    assert (LIBSUB : forall b, In b LBL \/ In b (lib_arenaA LA) -> In b (ac_lb F ++ LA ++ LBL)).
    { intros b [I1|I1]; apply in_or_app; right; apply in_or_app; [right; exact I1|left; exact (In_lib_arenaA _ _ I1)]. }
    assert (LR1 : librep m' d (pws c) LA LBL).
    { eapply (LibRepA.ll_frame_sA _ _ LAWS); [exact LR| |eapply arena_chain_blocks_ofA; exact CH].
      intros a A R. split; [|exact (WM _)].
      destruct R as [(b & I1 & B)|[(b & I1 & B)|[X|[X|(x & HX & ->)]]]].
      - apply KP; [exact A|eapply HBL; [apply LIBSUB; left; exact I1|exact B]].
      - apply KP; [exact A|eapply HBL; [apply LIBSUB; right; exact I1|exact B]].
      - apply MU. rewrite Mem.wa_unsigned by exact A. eapply disjoint_outside; [apply (IMG a 1)|]; unfold A_DSLC_LO,A_DSLC_HI in *; lia.
      - apply MU. rewrite Mem.wa_unsigned by exact A. eapply disjoint_outside; [apply (IMG a 1)|]; unfold A_DSLC_LO,A_DSLC_HI in *; lia.
      - destruct HX as [(b & I1 & B)|(b & I1 & B)].
        all: destruct b as [[p A0] n]; apply (HBLS (to_ablock (p,A0,n))); [apply In_LBa_l; apply LIBSUB; tauto|exact B]. }
    pose proof (In_LBa_fk F LA LBL _ INF) as VV.
    split.
    - exists LA,LBL,errv. split.
      { unfold VAT in V |- *. eapply A_serKeptA.ser_keep_cellsA; [exact V|exact KP|]. intros x X.
        apply (A_serKeptA.ser_kept_blk _ _ _ x VV). rewrite vcells_size in X.
        unfold V_A, SAU_V_OFF, SAU_V_SIZE, VSIZE in *; cbn [ABase.ab_addr ABase.ab_size]; lia. }
      split; [exact REL|]. split; [exact WF|].
      split; [eapply arena_ret; [exact KP| |exact CH]; intros b IN; apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact IN|].
      split; [eapply scratch_ret; eassumption|]. split; [exact HP1|]. split; [exact LR1|].
      split; [eapply ret_aef_cells_frame_armA; eassumption|].
      split; [eapply ASpPresSAU.stdout_file_munchA; [exact SO|exact MU|apply IMG; lia|apply IMG; lia]|].
      split; [eapply A_serKeptA.ser_keep_bytesA; [exact PAY|exact KP|]; intros i Hi; apply (HBL (ac_buf F));
        [apply in_or_app; left; exact INBUF|unfold zlength,to_bytes in *; rewrite length_map in Hi; pose proof (Nat2Z.is_nonneg (length (d_cfg d))); lia]|].
      split; [eapply A_serKeptA.ser_keep_bytesA; [exact CFG|exact KP|]; intros i Hi; apply (HBL (ac_buf F));
        [apply in_or_app; left; exact INBUF|unfold zlength,to_bytes in *; rewrite length_map in Hi; pose proof (Nat2Z.is_nonneg (length (d_prog d))); lia]|].
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [eapply ASpPresSAU.rw_cells_munchD; [exact ERR|exact MU|apply IMG; unfold RERRNO_A; cbn; lia]|].
      split; [eapply ret_astdout_ptr_cells_frame_armA; eassumption|]. split; [exact MI1|].
      split; [eapply A_vnvA.vnv_stk_wmono; [exact STK|exact WM|lia]|].
      split; [eapply ret_rauxv_ok_frame_armA; eassumption|].
      split; [eapply RtCellsHeapA.rt_cellsA_heap; [exact HP|exact HP1|exact RTC]|]. split; [exact SZ1|].
      split; [unfold stk_shw,shw in *; eapply wr_at_transport; [exact SW|exact WM]|].
      split.
      { unfold shz0,u8ro in *. eapply A_serKeptA.ser_keep_bytesA; [exact SHZV|exact KP|]. intros i Hi.
        rewrite repeat_length in Hi. eapply A_serKeptA.ser_kept_fsh; [exact VV| | | | |exact Hi];
          unfold V_A,SAU_V_OFF,SAU_V_SIZE in *; try lia.
        pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP VV) as (B & _); cbn [ABase.ab_addr] in B; unfold ABase.AIMG_HI in B; lia. }
      split; [eapply glob_ret; eassumption|].
      split; [eapply vhull_okA_mono; [exact VH|exact WM|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl]|].
      split; [split; [eapply ret_penvA_m_frame_armA; eassumption|exact PENr]|]. split; [exact ERRV|].
      split.
      { eapply ASpPresSAU.sys_cells_munchSAU;[exact SYS|exact MU|]. apply IMG;
        unfold TrampSysStmt.PLAN_TAB,TrampSysStmt.SYS_END;lia. }
      split;[|exact GZ]. destruct SBUF as ((io & IO) & (file & FI) & (astr & ASTR) & _).
      split.
      { exists io. eapply ASpPresSAU.rw_cells_munchD;[exact IO|exact MU|].
        change (disjoint_from (Wdict F) AddrAUS.d_sc_io 32769);apply IMG;lia. }
      split.
      { exists file. eapply ASpPresSAU.rw_cells_munchD;[exact FI|exact MU|].
        change (disjoint_from (Wdict F) AddrAUS.d_sc_file 65536);apply IMG;lia. }
      split;[|exact BUF]. exists astr. eapply ASpPresSAU.rw_cells_munchD;[exact ASTR|exact MU|].
      change (disjoint_from (Wdict F) AddrAUS.d_sc_astr 40001);apply IMG;lia.
    - split.
      + intros a B C. split; [|exact (WM _)].
        destruct C as [[R N]|[(b & I1 & R)|[(b & I1 & R & N)|[[(iv & I1 & IV) N]|(x & H & N & ->)]]]].
        * apply KP; [exact B|left; apply (dict_stack F K SPE CTX); [lia|intro X; apply N; right; exact X]].
        * apply KP; [exact B|apply (HBL b); [apply in_or_app; left; exact I1|exact R]].
        * apply KP; [exact B|eapply A_serKeptA.ser_kept_blk; [apply In_LBa_fk; exact I1|exact R]].
        * pose proof (AMalloc_iface.AI_aci_img AI _ I1) as H1. pose proof (AMalloc_iface.AI_aci_lo AI _ I1) as H2.
          apply KP; [exact B|left; eapply disjoint_outside; [apply (IMG a 1)|]; unfold ABase.AIMG_HI,alib_w,A_DSLC_LO,A_DSLC_HI in *; lia].
        * destruct H as [ST|(b & I1 & R)].
          -- apply KP; [exact B|left; apply (dict_stack_sh F K SPE CTX); exact ST].
          -- apply (HBLS b); [apply In_LBa_fk; exact I1|exact R].
      + intros a X. assert (R : ac_sp F <= a < 2^47) by (unfold SAU_S_OFF in *; lia).
        split; [|exact (WM _)]. apply MU. rewrite Mem.wa_unsigned by
          (clear - R TL LO ROOM; rewrite ShzArithA.shadow_of_div; unfold ARM_STACK_A in ROOM; unfold SHB; pose proof (ShzArithA.div8_bounds a); lia).
        apply (dict_stack_sh F K SPE CTX); exact R.
  Qed.

  Hypothesis FFLAG : FrameFlagA.fake_flag_a AI.
  Hypothesis FREL : FrameA.fake_release_a HA.
  Hypothesis RTMS : forall L RNG st LB m, HA L RNG st LB m -> Callee6a.rt_real_memset m.

  Local Lemma release_frame : forall F K SPE RNG st LB mt f,
    SAUSpInv.spctx_okSAU F K SPE -> NoteKitA.lb_ablk LB -> f mod 64 = 0 ->
    HA (ac_L F) RNG st (FB3 f :: LB) mt ->
    (forall x, 0 <= x < 2^64 -> A_serKeptA.ser_keptA LB (Wret F) x -> outside (Wrel F f) x) /\
    disjoint_from (Wrel F f) (Saddr F) 20 /\
    disjoint_from (Wrel F f) (shadow_of (ac_sp F - ARM_STACK_A))
          (Z.of_nat (nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A)).
  Proof.
    intros F K SPE RNG st LB mt f CTX LK F64 HAX.
    pose proof (proj1 CTX) as (SP32 & LO & ROOM & AB & AB47 & _ & _ & _ & FK & _).
    pose proof (FFLAG _ _ _ _ _ 3 f _ HAX (or_introl eq_refl))
      as (_ & _ & FLB & FLA & FLD & _ & FLIN & FIN & FEND).
    change (f+512 <= ABase.al_fake (ac_L F)+AFake_iface.FAKESZ) in FEND.
    pose proof (@ATOP_lo rc) as TL. pose proof (@ATOP_hi rc) as TH.
    pose proof (AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HAX) as ND.
    inversion ND as [|b bs NIN NDT]; subst.
    assert (SEP : forall b, In b LB -> f+512 <= ABase.ab_addr b \/ ABase.ab_addr b+ABase.ab_size b <= f).
    { intros b IN. assert (NE : FB3 f <> b) by (intro E; apply NIN; rewrite E; exact IN).
      exact (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HAX (or_introl eq_refl) (or_intror IN) NE). }
    assert (ABF : ABase.ablk f (f+512)) by (unfold ABase.ablk in FK |- *; lia).
    assert (SHIN : shadow_of (ABase.al_fake (ac_L F)) <= shadow_of f /\
        shadow_of f+64 <= shadow_of (ABase.al_fake (ac_L F))+AFake_iface.FAKESZ/8).
    { clear - FIN FEND F64. rewrite !ShzArithA.shadow_of_div. unfold AFake_iface.FAKESZ in *. Z.div_mod_to_equations; lia. }
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in ABF,FLB,FK.
    split.
    - intros x HX [OX|[(b & IN & B)|(x' & (cl & A & n & IN & B) & ->)]].
      + unfold A_vnvA.vnv_entW in OX. cbn [app outside] in OX |- *.
        clear - OX FLIN FIN FEND SHIN. unfold AFake_iface.FAKESZ in *. repeat split; try exact I; lia.
      + pose proof (LK _ IN) as BK. pose proof (SEP _ IN) as BF. pose proof (FLD _ (or_intror IN)) as BL.
        unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS in BK. cbn [outside].
        clear - B BK BF BL ABF TL TH. rewrite ShzArithA.shadow_of_div. unfold SHB. repeat split; try exact I; Z.div_mod_to_equations; lia.
      + pose proof (LK _ IN) as BK. pose proof (SEP _ IN) as BF.
        cbn [ABase.ab_addr ABase.ab_size] in BK,BF. unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS in BK.
        cbn [outside]. clear - B BK BF ABF FLB F64 TL TH. rewrite !ShzArithA.shadow_of_div.
        unfold SHB. repeat split; try exact I; Z.div_mod_to_equations; lia.
    - split; cbn [disjoint_from]; rewrite ?ShzArithA.nshz_val by (unfold ARM_STACK_A in *; lia);
        rewrite !ShzArithA.shadow_of_div; unfold ARM_STACK_A, SAU_S_OFF, SHB in *;
        clear - ABF FLB FLA LO ROOM AB AB47 TL TH; repeat split; try exact I; Z.div_mod_to_equations; lia.
  Qed.

  Lemma release_dictionary : forall F K SPE RNG d st c LA LBL errv m0 m stream (F' : Z) (hdr : word)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y23 y24 y26 y27 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    let SPF := ac_sp F in let L := ac_L F in let LB := LBa F LA LBL in
    let FL := AFake_iface.fflag L 3 F' in
    SAUSpInv.spctx_okSAU F K SPE -> MemInvAo librep hp AI F RNG d st m0 c LA LBL errv ->
    A_serKeptA.ser_keepA LB (Wdict F) m0 m -> dictionary_storage m -> wmono psegsAUS m0 m ->
    stk_shz0 psegsAUS m SPF ARM_STACK_A -> SAU_ser_callS.PS_cellsNSAU m F stream -> frm0 fc ->
    F' mod 64 = 0 -> HA L RNG (psa_m st) (FB3 F' :: LB) m ->
    rw_cells psegsAUS m F' [C8 hdr] -> rw_cells psegsAUS m (F'+504) [C8 (wz FL)] ->
    rw_cells psegsAUS m (SPF + -104) (A_serfrSAU.ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    MemRel.mapped m (shadow_of F') 64 -> mem_inv psegsAUS m ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG F' 512 -> rng RNG (shadow_of F') 64 ->
    rng RNG (SPF-160) 160 ->
    evtF psegsAUS RNG (SAU_ser_callS.ser_postSAU librep hp AI F RNG m0 stream d st x1 (wz SPF) x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR y1 (Z_to_bv 64 (SPF + -160)) x3 x4 y5 y6 y7 (Z_to_bv 64 SPF) (Z_to_bv 64 (SPF + -160)) y10 y11 y12 y13
               y14 y15 y16 y17 (Z_to_bv 64 (shadow_of F')) (Z_to_bv 64 F') (wz 0) y21 y22 y23 y24 (Z_to_bv 64 F') y26 y27
               y28 y29 y30 y31)
          FR (Z_to_bv 64 A_serfrSAU.A_SER_TAIL) fc None m (seg_rom psegsAUS)).

  Proof.
    intros until fc. intros SPF L LB FL CTX MO KP BUF WM SZ SC FC F64 HAX HDR TAIL SAV MAPPED MI RIMG RF RSH RST.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    change (HA L RNG (psa_m st) LB m0) in HP.
    pose proof (proj1 CTX) as (SP32 & LO & ROOM & AB & AB47 & _ & _ & _ & FKR & FKA & _).
    fold SPF in SP32,ROOM,AB. fold L in FKR.
    assert (LK : NoteKitA.lb_ablk LB) by (unfold LB; eapply NoteKitA.lb_ablk_LBa; [exact HP|exact FKA]).
    pose proof (FFLAG _ _ _ _ _ 3 F' _ HAX (or_introl eq_refl)) as (FLC & RFL & FLB & FLA & _ & _ & FLIN & FIN & FEND).
    fold FL in FLC,RFL,FLB,FLA,FLIN. change (F'+512 <= ABase.al_fake L+AFake_iface.FAKESZ) in FEND.
    assert (AF : ABase.ablk F' (F'+512)) by (unfold ABase.ablk in FKR |- *; lia).
    pose proof (@ATOP_lo rc) as TAL. pose proof (@ATOP_hi rc) as TAH.
    assert (FRG : 0 <= F' /\ F'+512 <= ATOP) by (unfold ABase.ablk,ABase.KLS,ABase.AIMG_HI in AF; lia).
    assert (SFE : 8*(shadow_of F'-SHB) = F') by (clear - F64; rewrite ShzArithA.shadow_of_div; Z.div_mod_to_equations; lia).
    eapply A_serfrSAU.ser_relA with (hdr := hdr) (fv := Z_to_bv 8 1) (LB := LB) (L := L) (st := psa_m st)
          (x1 := x1) (x8 := x8) (x9 := x9) (x18 := x18) (x19 := x19) (x20 := x20) (x21 := x21)
          (x22 := x22) (x23 := x23) (x24 := x24) (x25 := x25) (x26 := x26) (x27 := x27);
      cbv zeta beta; try fold FL; try eassumption;
      try solve [clear - AF FLB FLA FIN FLIN SP32 AB AB47 LO ROOM TAL TAH SFE FRG;
                 unfold ABase.ablk,ABase.KLS,ABase.AIMG_HI,ARM_STACK_A,SHB in *; lia].
    intros mr t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MUR GR MIR HPR.
    pose proof (ShadowKitA.wmono_grow psegsAUS _ _ GR) as WMR.
    destruct (release_frame F K SPE RNG (psa_m st) LB m F' CTX LK F64 HAX) as (KEEP & SD & ZD).
    assert (KP' : A_serKeptA.ser_keepA LB (Wdict F) m0 mr) by
      (eapply A_serKeptA.ser_keep_stepA; [exact KP|exact MUR|intros x X H; eapply KEEP;[exact X|eapply A_serKeptA.ser_kept_sub;[|exact H];intros y O;exact (proj2 O)]]).
    assert (SZ' : stk_shz0 psegsAUS mr SPF ARM_STACK_A) by
      (eapply ASpPresSAU.shz0_munchA; [exact SZ|exact MUR|exact ZD]).
    assert (BUFR : dictionary_storage mr).
    { destruct BUF as (data & C). exists data. eapply ASpPresSAU.rw_cells_munchD;[exact C|exact MUR|].
      change (disjoint_from (Wrel F F') DWIN 32768).
      cbn [disjoint_from]. fold L FL. rewrite ShzArithA.shadow_of_div.
      unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS,SHB in AF,FLB |- *;repeat split; try exact I;left;Z.div_mod_to_equations;lia. }
    destruct (gz_return_restoreSAU F K SPE RNG d st c LA LBL errv m0 mr CTX MO KP'
        (wmono_trans psegsAUS _ _ _ WM WMR) MIR HPR SZ' BUFR) as (MC & PRES & SS).
    exists t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,FR,fc,mr.
    split; [reflexivity|]. split; [exact FC|]. split; [exists c; exact MC|].
    split; [|exact (conj PRES SS)]. unfold SAU_ser_callS.PS_cellsNSAU in SC |- *.
    eapply ASpPresSAU.rw_cells_munchD; [exact SC|exact MUR|exact SD].
  Qed.
  Lemma gz_releaseSAU : forall F K SPE RNG d st c LA LBL errv m0 m stream (F' : Z) (hdr : word)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y23 y24 y26 y27 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    let SPF := ac_sp F in let L := ac_L F in let LB := LBa F LA LBL in
    let FL := AFake_iface.fflag L 3 F' in
    SAUSpInv.spctx_okSAU F K SPE -> MemInvAo librep hp AI F RNG d st m0 c LA LBL errv ->
    A_serKeptA.ser_keepA LB (Wret F) m0 m -> wmono psegsAUS m0 m ->
    stk_shz0 psegsAUS m SPF ARM_STACK_A -> SAU_ser_callS.PS_cellsNSAU m F stream -> frm0 fc ->
    F' mod 64 = 0 -> HA L RNG (psa_m st) (FB3 F' :: LB) m ->
    rw_cells psegsAUS m F' [C8 hdr] -> rw_cells psegsAUS m (F'+504) [C8 (wz FL)] ->
    rw_cells psegsAUS m (SPF + -104) (A_serfrSAU.ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    MemRel.mapped m (shadow_of F') 64 -> mem_inv psegsAUS m ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG F' 512 -> rng RNG (shadow_of F') 64 ->
    rng RNG (SPF-160) 160 ->
    evtF psegsAUS RNG (SAU_ser_callS.ser_postSAU librep hp AI F RNG m0 stream d st x1 (wz SPF) x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR y1 (Z_to_bv 64 (SPF + -160)) x3 x4 y5 y6 y7 (Z_to_bv 64 SPF) (Z_to_bv 64 (SPF + -160)) y10 y11 y12 y13
               y14 y15 y16 y17 (Z_to_bv 64 (shadow_of F')) (Z_to_bv 64 F') (wz 0) y21 y22 y23 y24 (Z_to_bv 64 F') y26 y27
               y28 y29 y30 y31)
          FR (Z_to_bv 64 A_serfrSAU.A_SER_TAIL) fc None m (seg_rom psegsAUS)).

  Proof.
    intros until fc. cbv zeta. intros CTX MO KP WM SZ SC FC F64 HAX HD TL SV MAP MI RI RF RQ RS.
    eapply release_dictionary with (hdr:=hdr)(c:=c)(K:=K)(SPE:=SPE)(LA:=LA)(LBL:=LBL)(errv:=errv);try eassumption.
    - intros x X H. apply KP;[exact X|eapply A_serKeptA.ser_kept_sub;[|exact H];intros y O;exact (proj2 O)].
    - pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & (bytes & B)) & _).
      exists bytes. eapply ASpPresSAU.rw_cells_munchD;[exact B|eapply A_serKeptA.ser_keep_munchA;exact KP|].
      change (disjoint_from (Wret F) DWIN 32768);apply ret_img with (K:=K)(SPE:=SPE);first [exact CTX|lia].
  Qed.
End Restore.
