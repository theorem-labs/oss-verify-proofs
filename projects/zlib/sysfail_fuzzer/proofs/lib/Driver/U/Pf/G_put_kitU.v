(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_put_postU G_put_fwU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsUS := DUSImg.psegsUS.
Local Notation wz z := (Z_to_bv 64 z).

Lemma gz_error_lfr : forall g err msg, GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g err msg).
Proof.
  intros g err msg. unfold GzErrorS.gz_error_h.
  apply (GzRunFacts.gz_lfr_bind ZHooksD.G0 (fun hk => GzErrorS.gz_msg_free_h hk g)
           (fun _ hk => match msg with
                        | Some s => if err =? Z_MEM_ERROR then ZIface.sret (gz_error_m g err msg None)
                                    else ZIface.sbind (ZHooksS.gh_malloc hk (gz_msg_size g s))
                                           (fun r => ZIface.sret (gz_error_m g err msg (option_map fst r)))
                        | None => ZIface.sret (gz_error_m g err None None)
                        end)).
  - unfold GzErrorS.gz_msg_free_h. destruct (gz_msg_freed g); [apply GzRunFacts.gz_lfr_free | apply GzRunFacts.gz_lfr_ret].
  - intros _. destruct msg as [s |]; [| apply GzRunFacts.gz_lfr_ret].
    destruct (err =? Z_MEM_ERROR); [apply GzRunFacts.gz_lfr_ret |].
    apply (GzRunFacts.gz_lfr_bind ZHooksD.G0 (fun hk => ZHooksS.gh_malloc hk (gz_msg_size g s))
             (fun r _ => ZIface.sret (gz_error_m g err (Some s) (option_map fst r)))).
    + apply GzRunFacts.gz_lfr_malloc.
    + intros r. apply GzRunFacts.gz_lfr_ret.
Qed.

Lemma errx_fp : forall L p g, gz_apart L g p -> blk_is L (gz_self g) p 248 ->
  forall a, GzOpenS.gz_error_x L p g a -> gzfp L p g a.
Proof.
  intros L p g HAP HBI a [Ha | [Ha | (b & FB & (b' & k' & Ib & Lk & Rk))]]; [left; lia | left; lia |].
  right. destruct Ib as [<- | []].
  pose proof (G_put_fwU.msg_freed_owned g b FB) as OW.
  exists b, k'. split; [apply in_cons; exact OW |]. split; [| split; [exact Lk | exact Rk]].
  eapply GzStateP.owned_not_self; [exact HAP | exact HBI | exact OW].
Qed.

Lemma errx_blks : forall L p g LB LBL, blk_is L (gz_self g) p 248 -> gz_in_heap L g LBL ->
  forall a, GzOpenS.gz_error_x L p g a -> GzCallP.gz_in_blks (LB ++ LBL) a.
Proof.
  intros L p g LB LBL (k0 & Lk0 & Ak0 & Sk0) (_ & HIN & _) a [Ha | [Ha | (b & FB & (b' & k' & Ib & Lk & Rk))]].
  - destruct (HIN (gz_self g)) as (k & Lk & Ik); [unfold gz_blks; cbn; left; reflexivity |].
    rewrite Lk0 in Lk. injection Lk as <-. exists k0. split; [apply in_or_app; right; exact Ik | lia].
  - destruct (HIN (gz_self g)) as (k & Lk & Ik); [unfold gz_blks; cbn; left; reflexivity |].
    rewrite Lk0 in Lk. injection Lk as <-. exists k0. split; [apply in_or_app; right; exact Ik | lia].
  - destruct Ib as [<- | []].
    pose proof (G_put_fwU.msg_freed_owned g b FB) as OW.
    destruct (HIN b) as (k & Lk2 & Ik); [apply in_cons; exact OW |].
    rewrite Lk in Lk2. injection Lk2 as <-. exists k'. split; [apply in_or_app; right; exact Ik | exact Rk].
Qed.

Lemma errx_nomsg : forall L p g a, gz_msg g = GzNoMsg -> GzOpenS.gz_error_x L p g a ->
  (p + 120 <= a < p + 124) \/ (p + 128 <= a < p + 136).
Proof.
  intros L p g a HM [Ha | [Ha | (b & FB & _)]]; [left; exact Ha | right; exact Ha |].
  unfold gz_msg_freed in FB. rewrite HM in FB. discriminate FB.
Qed.

Section PutKit.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable RATPS : Z.
  Hypothesis L6 : GzCallP.GZ_SCHED_BELOW sched_fp.
  Hypothesis RCLI : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis RCAB : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis RBLK : GzCallP.GZ_RPRES_BLK psegsUS rpresS.
  Hypothesis HAX : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.

  Lemma frame_keep : forall (LBs : list block) (spk : Z) (X : Z -> Prop) (tp : word) (mA mB : mem) (A : Z)
      (cs : list cell) (SP D lo : Z),
    rpresS LBs spk (fun a => X a \/ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a) mA mB ->
    rw_cells psegsUS mA A cs -> spk <= A -> SP - D <= A -> A + Z.of_nat (cells_size cs) <= SP ->
    (forall a, X a -> a < ATOP) -> ATOP <= lo -> lo <= SP - D ->
    (SYS_END AddrUS.d_fabsent <= SP - D \/ SP <= PLAN_TAB AddrUS.d_fabsent) ->
    (errno_addr tp + 4 <= SP - D \/ SP <= errno_addr tp) ->
    rw_cells psegsUS mB A cs.
  Proof.
    intros LBs spk X tp mA mB A cs SP D lo RP RC H1 H2 H3 XB HA HL HS HE.
    apply (rw_cells_magree psegsUS (fun a => A <= a < A + Z.of_nat (cells_size cs)) mA mB A cs); [| exact RC | intros a Ha; exact Ha].
    apply (G_put_postU.above_magree rpresS rclientS RCLI RCAB LBs spk _ mA mB _ RP).
    intros a Ha. split; [lia |]. intros [X1 | X2].
    - pose proof (XB a X1). lia.
    - unfold GzCallP.gz_xsys in X2. destruct X2 as [X2 | [X2 | X2]].
      + destruct HS; lia.
      + destruct HE; lia.
      + pose proof (L6 a X2). lia.
  Qed.

  Lemma state_keep : forall (st : PState) (LBs LBL : list block) (mH : mem) (L : N -> option block) (p : Z) (g : gzst)
      (spk : Z) (X : Z -> Prop) (tp : word) (mA mB : mem) (P : Z -> Prop),
    rpresS (LBs ++ LBL) spk (fun a => X a \/ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a) mA mB ->
    RHEAP st (LBs ++ LBL) mH -> tp = wz RATPS ->
    blk_is L (gz_self g) p 248 -> gz_in_heap L g LBL ->
    (forall a, P a -> p <= a < p + 248 /\ ~ X a) ->
    magree psegsUS P mA mB.
  Proof.
    intros st LBs LBL mH L p g spk X tp mA mB P RP HR HTP (k0 & Lk0 & Ak0 & Sk0) (_ & HIN & _) HP.
    apply (G_put_postU.blk_magree rpresS RBLK (LBs ++ LBL) spk _ mA mB P RP).
    intros a Pa. destruct (HP a Pa) as (Ra & NX).
    assert (IB : GzCallP.gz_in_blks (LBs ++ LBL) a).
    { destruct (HIN (gz_self g)) as (k & Lk & Ik); [unfold gz_blks; cbn; left; reflexivity |].
      rewrite Lk0 in Lk. injection Lk as <-. exists k0. split; [apply in_or_app; right; exact Ik | lia]. }
    split; [exact IB |]. intros [X1 | X2]; [exact (NX X1) |].
    rewrite HTP in X2. exact (HAX st (LBs ++ LBL) mH a HR IB X2).
  Qed.
End PutKit.
