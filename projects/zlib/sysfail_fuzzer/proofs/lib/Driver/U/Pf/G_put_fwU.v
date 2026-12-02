(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzReadM GzPut_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzPutSUw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

Lemma fw_z_len0 : forall (g : gzst) (buf : Z) (src : list Z) (size nitems : Z) (d : DS) (st : PState)
    (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  GzPut_m.gz_guard_w g = true -> size * nitems = 0 ->
  implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
    (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g Z_OK None) (fun a => ZIface.sret (0, a))) d) st Q ms ->
  implM DUSImg.psegsUS (GzPutSUw.gzfwrite_zU g buf src size nitems d) st Q ms.
Proof.
  intros g buf src size nitems d st Q ms HG LZ H.
  unfold GzPutSUw.gzfwrite_zU, GzPut_m.gzfwrite_m. rewrite HG. rewrite LZ.
  destruct (size =? 0); exact H.
Qed.

Section PutFw.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis L2 : GzCallP.GZ_RHEAP_BELOW RHEAP.
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME DUSImg.psegsUS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME DUSImg.psegsUS gz_infrep.

  Lemma rep_agree : forall m m' L L' p g,
    gzrep DUSImg.psegsUS gz_defrep gz_infrep m L p g -> Frame.wmono DUSImg.psegsUS m m' ->
    (forall b, In b (gz_blks g) -> L' b = L b) ->
    (forall a, gzfp L p g a -> m' (wa a) = m (wa a)) ->
    gzrep DUSImg.psegsUS gz_defrep gz_infrep m' L' p g.
  Proof. intros m m' L L' p g H WM HL HK. eapply GzStateP.gzrep_agree; eassumption. Qed.

  Lemma fp_below : forall st LBs m L p g LBL,
    RHEAP st LBs m -> incl LBL LBs ->
    gzrep DUSImg.psegsUS gz_defrep gz_infrep m L p g -> gz_in_heap L g LBL ->
    forall a, gzfp L p g a -> 0 <= a < ATOP.
  Proof.
    intros st LBs m L p g LBL HR HI Hrep (_ & HIN & _) a Ha.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      (k & Lk & Ak & Sk) & _).
    destruct Ha as [Ha | (b & k' & Hb & _ & Lk' & Hk')].
    - destruct (HIN (gz_self g)) as (k2 & Lk2 & Ik2).
      { unfold gz_blks. cbn. left. reflexivity. }
      rewrite Lk in Lk2. injection Lk2 as <-.
      destruct (L2 st LBs m k HR (HI _ Ik2)) as (B0 & B1 & B2). lia.
    - destruct (HIN b Hb) as (k2 & Lk2 & Ik2). rewrite Lk' in Lk2. injection Lk2 as <-.
      destruct (L2 st LBs m k' HR (HI _ Ik2)) as (B0 & B1 & B2). lia.
  Qed.

  Lemma fp_kept : forall (m m' : mem) L p g lo q SP,
    Frame.munch [(q, SP)] m m' -> ATOP <= lo -> lo <= q -> q <= SP -> SP <= 2^64 ->
    (forall a, gzfp L p g a -> 0 <= a < ATOP) ->
    forall a, gzfp L p g a -> m' (wa a) = m (wa a).
  Proof.
    intros m m' L p g lo q SP MU HA HL HQ HS HB a Ha. pose proof (HB a Ha) as Hr.
    apply MU. cbn [Frame.outside]. rewrite wa_unsigned by lia. split; [lia | exact I].
  Qed.

  Lemma msg_freed_owned : forall g b, gz_msg_freed g = Some b -> In b (gz_owned g).
  Proof.
    intros g b FB. unfold gz_msg_freed in FB. unfold gz_owned, gz_blks. cbn [tl].
    destruct (gz_msg g) eqn:GM; try discriminate FB.
    destruct (gz_err g =? Z_MEM_ERROR); [discriminate FB | injection FB as <-].
    apply in_cons. rewrite !in_app_iff. right. right. left. apply in_eq.
  Qed.
End PutFw.
