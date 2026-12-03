(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzCallAU GzVprintfSAU AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfHeadStepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation pargA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.parg.
Lemma gzv_tl_globs_imgA : forall P k,
  In (P, k) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.ASAN_GLOBALS_A -> P + k <= AddrAUS.img_hi.
Proof.
  intros P k H.
  assert (F : forallb (fun pk : Z * Z => Z.leb (fst pk + snd pk) AddrAUS.img_hi)
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.ASAN_GLOBALS_A = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in F. specialize (F _ H). cbn [fst snd] in F. apply Z.leb_le in F. exact F.
Qed.
Section Frame. Context {rc:runConstT}.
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
  #[local] Notation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Notation xsysA := (GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA).
  #[local] Notation whandleA := (GzWriteSAU.gz_whandleAU gz_defrep gz_infrep).
  #[local] Notation ahandleA := (GzWriteSAU.gz_ahandleAU gz_defrep gz_infrep gz_rhinv).

  Hypothesis C_APRES : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis C_ABOVE : GzCallAU.GZA_ACLIENT_ABOVE aclientS.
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
End Frame.
