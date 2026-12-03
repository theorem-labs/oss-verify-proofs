(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunNoWf GzWriteRunNoWf.
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzWrite_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzReadSA ZliftSKitA GzWriteDSA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrLeafPfA GzRdOpsNrPfA GzAvailIdlePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzWriteLeafPfA GzWriteFPfA GzWriteIdleWalk2A GzWriteIdlePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorRun GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzOpenSA GzDpostSeqA ZliftDexitA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation chg := (GzCallA.gz_stk_chgA psegsAS).

#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Facts.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  #[local] Abbreviation repA := (GzStateA.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation errxA := GzOpenSA.gz_error_xA.
  Lemma w0_impl_evtA : forall (A : Type) (RNG : footprint) (c : Monad.M PStateA A) (s : PStateA)
      (Q : A -> PStateA -> footprint -> machine_state -> Prop) (P : machine_state -> Prop) (ms : machine_state),
    ExecF.evtF psegsAS RNG P ms -> (forall ms', P ms' -> ImplA.implMDA RNG c s Q ms') -> ImplA.implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q P ms H K.
    rewrite ZliftSKitA.implMDA_is_implMF.
    eapply ZliftSKitF.implMF_evt; [exact H |].
    intros ms' HP. rewrite <- ZliftSKitA.implMDA_is_implMF. exact (K ms' HP).
  Qed.

  Lemma w0_freed_inA : forall (g : gzst) (b : N),
    gz_msg_freed g = Some b -> NoDup (gz_blks g) -> In b (gz_blks g) /\ b <> gz_self g.
  Proof.
    intros g b HF ND. unfold gz_msg_freed in HF. unfold gz_blks in ND |- *.
    destruct (gz_msg g) as [| bm sm]; [discriminate HF |].
    destruct (gz_err g =? ZIface.Z_MEM_ERROR); [discriminate HF |]. injection HF as <-.
    assert (IN : In bm ([gz_path_blk g] ++ match gz_in g with Some (b0, _) => [b0] | None => [] end
                        ++ match gz_out g with Some (b0, _) => [b0] | None => [] end
                        ++ [bm] ++ gz_strm_blks (gz_strm g))).
    { apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left.
      left. reflexivity. }
    split.
    - right. exact IN.
    - intros EQ. cbn [app] in ND. apply NoDup_ListNoDup in ND. apply List.NoDup_cons_iff in ND.
      destruct ND as [NI _].
      apply NI. rewrite <- EQ. exact IN.
  Qed.

  Lemma w0_freed_not_inA : forall (g : gzst) (b : N) (s : list Z),
    gz_msg_freed g = Some b -> gz_in g = Some (b, s) -> NoDup (gz_blks g) -> False.
  Proof.
    intros g b s HF HI ND. unfold gz_msg_freed in HF. unfold gz_blks in ND. rewrite HI in ND.
    destruct (gz_msg g) as [| bm sm]; [discriminate HF |].
    destruct (gz_err g =? ZIface.Z_MEM_ERROR); [discriminate HF |]. injection HF as <-.
    apply NoDup_ListNoDup in ND.
    apply (List.NoDup_remove_2 [gz_self g; gz_path_blk g] _ bm) in ND.
    apply ND. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. left. reflexivity.
  Qed.

  Lemma w0_bmap_lookupA : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (b : N) (k : ablk3),
    LibBlkMapA.lbl_relA bl LBL -> bmapA bl LBL b = Some k ->
    exists e : aptrA * Z, ZHooksD.blk_lookup b bl = Some e /\ fst (fst k) = fst e.
  Proof.
    induction bl as [| [b' [pp n]] bl IH]; intros LBL b k HR HB.
    - discriminate HB.
    - destruct LBL as [| blk LBL']; [exact (False_ind _ HR) |].
      cbn [LibBlkMapA.lbl_relA] in HR. destruct HR as (HP & HS & HR').
      cbn [LibBlkMapA.bmapA] in HB. cbn [ZHooksD.blk_lookup].
      destruct (b' =? b)%N eqn:EB.
      + injection HB as <-. exists (pp, n). split; [reflexivity | exact HP].
      + exact (IH LBL' b k HR' HB).
  Qed.

  Lemma w0_self_blkA : forall (L : N -> option ablk3) (p : Z) (g : gzst) (LBs : list ablk3) (m : mem),
    repA m L p g -> GzStateBlkA.gz_in_heapA L g LBs ->
    exists ks : ablk3, L (gz_self g) = Some ks /\ In ks LBs /\ LibBlkMapA.ab3_addr ks = p
                       /\ 144 <= LibBlkMapA.ab3_size ks.
  Proof.
    intros L p g LBs m Hrep (ND & HIN & INJ).
    unfold GzStateA.gzrepA in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & (k & Hk & Hka & Hks) & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k1 & Hk1 & Hin1).
    rewrite Hk in Hk1. injection Hk1 as <-.
    exists k. split; [exact Hk |]. split; [exact Hin1 |]. split; [exact Hka | lia].
  Qed.

  Lemma w0_errx_blkA : forall (L : N -> option ablk3) (p : Z) (g : gzst) (LBs : list ablk3) (m : mem) (a : Z),
    repA m L p g -> GzStateBlkA.gz_in_heapA L g LBs -> errxA L p g a ->
    exists k : ablk3, In k LBs /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k.
  Proof.
    intros L p g LBs m a Hrep (ND & HIN & INJ) HX.
    unfold GzStateA.gzrepA in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & (k & Hk & Hka & Hks) & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k1 & Hk1 & Hin1).
    rewrite Hk in Hk1. injection Hk1 as <-.
    unfold GzOpenSA.gz_error_xA in HX.
    destruct HX as [HX | [HX | (b & HF & (b0 & k0 & HB0 & HK0 & HR0))]].
    - exists k. split; [exact Hin1 | lia].
    - exists k. split; [exact Hin1 | lia].
    - destruct HB0 as [-> | []].
      destruct (w0_freed_inA g b0 HF ND) as (INB & _).
      destruct (HIN b0 INB) as (k2 & Hk2 & Hin2). rewrite HK0 in Hk2. injection Hk2 as <-.
      exists k0. split; [exact Hin2 | exact HR0].
  Qed.

  Lemma w0_errx_fpA : forall (L : N -> option ablk3) (p : Z) (g : gzst) (a : Z),
    NoDup (gz_blks g) -> errxA L p g a -> GzStateBlkA.gzfpA L p g a.
  Proof.
    intros L p g a ND HX. unfold GzOpenSA.gz_error_xA in HX. unfold GzStateBlkA.gzfpA.
    destruct HX as [HX | [HX | (b & HF & (b0 & k0 & HB0 & HK0 & HR0))]].
    - left. lia.
    - left. lia.
    - destruct HB0 as [-> | []].
      destruct (w0_freed_inA g b0 HF ND) as (INB & NS).
      right. exists b0, k0. split; [exact INB |]. split; [exact NS |]. split; [exact HK0 | exact HR0].
  Qed.

End Facts.
