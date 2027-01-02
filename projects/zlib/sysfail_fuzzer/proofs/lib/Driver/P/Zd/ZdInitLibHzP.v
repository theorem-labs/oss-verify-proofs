(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocTree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiCopyWalkPLem ZiEndWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS.  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitModelP ZdInitRawP ZdInitRepP ZdFrameP ZdEndWalkP ZdRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import ZdInitLibP ZdInitRawHzP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section Hz.
Context {rc : runConstT}.
Variables (za zf hdr : Z) (j0 j1 : list byte) (XW : Z -> Prop).
Hypothesis HDR0 : 0 <= hdr.
Hypothesis XIMG : forall a, XW a -> AddrPS.img_lo <= a < AddrPS.img_hi.

  Lemma pv_heap_hz : forall st LB (m : mem) A n,
    RHEAP st LB m -> (exists b, In b LB /\ blk_addr b <= A /\ A + n <= blk_addr b + blk_size b) -> 0 <= n ->
    (forall a, A <= a < A + n -> ~ XW a) /\ A + n <= ATOP /\ (A + n <= AddrPS.img_lo \/ AddrPS.img_hi <= A).
  Proof.
    intros st LB m A n HP (b & Hb & B1 & B2) N0.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (R1 & R2 & R3 & R4 & R5).
    split; [|split; lia].
    intros a Ha HX. apply XIMG in HX. lia.
  Qed.

  

  Lemma pv_place_hz : forall st LB (m : mem) A n SP ab,
    RHEAP st LB m -> ATOP <= SP -> SP <= ab -> 0 <= n ->
    ((exists b, In b LB /\ blk_addr b <= A /\ A + n <= blk_addr b + blk_size b) \/ (SP <= A /\ A + n <= ab)) ->
    (forall a, A <= a < A + n -> ~ XW a) /\ (A + n <= ATOP \/ SP <= A)
    /\ (A + n <= AddrPS.img_lo \/ AddrPS.img_hi <= A) /\ A + n <= ab.
  Proof.
    intros st LB m A n SP ab HP AS SB N0 [H|(F1 & F2)].
    - destruct (pv_heap_hz st LB m A n HP H N0) as (X & Y & Z). split; [exact X|]. split; [left; exact Y|].
      split; [exact Z| lia].
    - pose proof (@ATOP_lo rc) as AL. split; [|split; [right; exact F1| split; [right; lia| exact F2]]].
      intros a Ha HX. apply XIMG in HX. lia.
  Qed.

Lemma zs_msg0_msg_hz : forall (m : mem) pv, rw_cells psegsS m pv (zs_msg0_hz za zf j0 j1) -> 0 <= pv ->
  rw_cells psegsS m (pv + 48) [C8 (Z_to_bv 64 0)].
Proof.
  intros m pv H P0. apply ZdInitRepP.cell_rw8.
  - eapply ZdInitRepP.st_C8; [exact H | reflexivity | lia | reflexivity].
  - pose proof H as (_ & W). change (Z.of_nat (cells_size (zs_msg0_hz za zf j0 j1))) with 112 in W.
    eapply ZdFrameP.wr_at_sub; [exact W | lia | lia | lia].
Qed.

Definition oval_hz (o : option (bptr * Z * list byte)) : Z := match o with None => 0 | Some (_, A, _) => A + hdr end.

Definition obody_hz (m : mem) (o : option (bptr * Z * list byte)) (k : nat) : Prop :=
  match o with None => True | Some (_, A, b) => rw_cells psegsS m (A + hdr) [CB k b] /\ length b = k end.
 
Lemma obody_tr_hz : forall (m m' : mem) o k W, obody_hz m o k -> munch W m m' -> wmono psegsS m m' ->
  (forall q A b, o = Some (q, A, b) -> disjoint_from W (A + hdr) (Z.of_nat k)) -> obody_hz m' o k.
Proof.
  intros m m' [[[q A] b]|] k W H MU WM D; cbn [obody_hz] in *; [|exact I].
  destruct H as [H L]. split; [|exact L].
  eapply rw_cells_transport; [exact H| exact MU| exact WM|]. cbn [cells_size csize]. rewrite Nat.add_0_r.
  exact (D q A b eq_refl).
Qed.

  Lemma obody_rp_hz : forall st LB (m m' : mem) SP o k req, RHEAP st LB m -> rpres LB SP XW m m' -> obody_hz m o k ->
    (forall q A b, o = Some (q, A, b) -> In (q, A, req) LB /\ hdr + Z.of_nat k <= req) -> obody_hz m' o k.
  Proof.
    intros st LB m m' SP [[[q A] b]|] k req HP RP H HB; cbn [obody_hz] in *; [|exact I].
    destruct H as [H L]. split; [|exact L]. destruct (HB q A b eq_refl) as (IN & SZ).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req) HP IN) as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd] in *. idtac.
    eapply rpres_rw_cells; [exact RP| exact H| |].
    - right; right. exists (q, A, req). cbn [blk_addr blk_size fst snd cells_size csize]. rewrite Nat.add_0_r.
      split; [exact IN| lia].
    - cbn [cells_size csize]. rewrite Nat.add_0_r. intros a Ha HX. apply XIMG in HX. lia.
  Qed.

  Lemma obody_tr_pre_hz : forall st P b rest (m m' : mem) o k req W,
    RHEAP st (P ++ b :: rest) m -> obody_hz m o k -> munch W m m' -> wmono psegsS m m' ->
    (forall q A bb, o = Some (q, A, bb) -> In (q, A, req) P /\ hdr + Z.of_nat k <= req) ->
    Forall (fun iv : Z * Z => blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) W ->
    obody_hz m' o k.
  Proof.
    intros st P b rest m m' o k req W HP OB MU WM HO FW.
    eapply obody_tr_hz; [exact OB| exact MU| exact WM|].
    intros q A bb E. destruct (HO q A bb E) as (IN & SZ).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    assert (NE : blk_id (q, A, req) <> blk_id b).
    { intros Eq. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdInitLibP.nodup_app_disj _ _ (blk_id (q, A, req)) ND (in_map _ _ _ IN)). rewrite Eq. left. reflexivity. }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact IN)
                ltac:(apply in_or_app; right; left; reflexivity) NE) as [D|D];
      cbn [blk_addr blk_size fst snd] in D;
      (eapply MallocTree.Forall_disjoint_from; [exact FW|]); intros lo hi (H1 & H2); cbn [fst snd] in H1, H2;
      idtac; lia.
  Qed.

   
  Lemma obody_tr_split_hz : forall st P R (m m' : mem) o k req W,
    RHEAP st (P ++ R) m -> obody_hz m o k -> munch W m m' -> wmono psegsS m m' ->
    (forall q A bb, o = Some (q, A, bb) -> In (q, A, req) P /\ hdr + Z.of_nat k <= req) ->
    Forall (fun iv : Z * Z => exists b, In b R /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) W ->
    obody_hz m' o k.
  Proof.
    intros st P R m m' o k req W HP OB MU WM HO FW.
    eapply obody_tr_hz; [exact OB| exact MU| exact WM|].
    intros q A bb E. destruct (HO q A bb E) as (IN & SZ).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    eapply MallocTree.Forall_disjoint_from; [exact FW|].
    intros lo hi (b & Hb & H1 & H2). cbn [fst snd] in H1, H2.
    assert (NE : blk_id (q, A, req) <> blk_id b).
    { intros Eq. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdInitLibP.nodup_app_disj _ _ (blk_id (q, A, req)) ND (in_map _ _ _ IN)). rewrite Eq. apply in_map. exact Hb. }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact IN)
                ltac:(apply in_or_app; right; exact Hb) NE) as [D|D];
      cbn [blk_addr blk_size fst snd] in D; idtac; lia.
  Qed.

   
  Lemma obody_tr_split'_hz : forall st P R (m m' : mem) o k req W,
    RHEAP st (P ++ R) m -> obody_hz m o k -> munch W m m' -> wmono psegsS m m' ->
    (forall q A bb, o = Some (q, A, bb) -> In (q, A, req) P /\ hdr + Z.of_nat k <= req) ->
    Forall (fun iv : Z * Z => (exists b, In b R /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b)
                              \/ ATOP <= fst iv) W ->
    obody_hz m' o k.
  Proof.
    intros st P R m m' o k req W HP OB MU WM HO FW.
    eapply obody_tr_hz; [exact OB| exact MU| exact WM|].
    intros q A bb E. destruct (HO q A bb E) as (IN & SZ).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req) HP ltac:(apply in_or_app; left; exact IN))
      as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd] in R1, R2, R3, R4, R5.
    eapply MallocTree.Forall_disjoint_from; [exact FW|].
    intros lo hi [(b & Hb & H1 & H2)|HA]; cbn [fst snd] in *; [|idtac; lia].
    assert (NE : blk_id (q, A, req) <> blk_id b).
    { intros Eq. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdInitLibP.nodup_app_disj _ _ (blk_id (q, A, req)) ND (in_map _ _ _ IN)). rewrite Eq. apply in_map. exact Hb. }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact IN)
                ltac:(apply in_or_app; right; exact Hb) NE) as [D|D];
      cbn [blk_addr blk_size fst snd] in D; idtac; lia.
  Qed.

  Lemma oval_cases_hz : forall st L (m : mem) o req, RHEAP st L m -> (forall q A b, o = Some (q, A, b) -> In (q, A, req) L) ->
    (isnone o = true /\ oval_hz o = 0) \/ (isnone o = false /\ hdr < oval_hz o /\ oval_hz o - hdr + req <= ATOP).
  Proof.
    intros st L m [[[q A] b]|] req HP HI; [right| left; split; reflexivity].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (HI q A b eq_refl)) as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd isnone oval_hz] in *. split; [reflexivity| lia].
  Qed.

Lemma zs_fail_parts_hz : forall (m : mem) pv S, rw_cells psegsS m pv (zs_fail_hz za zf j0 j1 S) ->
  rw_cells psegsS m (pv + 48) [C8 (Z_to_bv 64 AddrPS.d_lit_zerr_insufficient_memory)]
  /\ rw_cells psegsS m (pv + 56) (ZiEndWalkP.zs4_cells S za zf 0).
Proof.
  intros m pv S H. unfold zs_fail_hz in H. rewrite !ZiCopyWalkPLem.rw_cells_cons2 in H.
  cbn [csize] in H. change (Z.of_nat 48) with 48 in H. change (Z.of_nat 8) with 8 in H.
  destruct H as (_ & H48 & H56 & H64 & H72 & H80 & _).
  replace (pv + 48 + 8 + 8) with (pv + 64) in H64 by lia. replace (pv + 48 + 8 + 8 + 8) with (pv + 72) in H72 by lia.
  replace (pv + 48 + 8 + 8 + 8 + 8) with (pv + 80) in H80 by lia.
  replace (pv + 48 + 8) with (pv + 56) in H56 by lia.
  split; [exact H48|]. unfold ZiEndWalkP.zs4_cells. rewrite !ZiCopyWalkPLem.rw_cells_cons2.
  cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ].
  replace (pv + 56 + 8) with (pv + 64) by lia. replace (pv + 64 + 8) with (pv + 72) by lia.
  replace (pv + 72 + 8) with (pv + 80) by lia.
  split; [exact H56|]. split; [exact H64|]. split; [exact H72| exact H80].
Qed.

End Hz.
