(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzBoundS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).

Lemma disjoint_outside' : forall W a n x, disjoint_from W a n -> a <= x < a + n -> outside W x.
Proof. intros. eapply disjoint_outside; eassumption. Qed.

Lemma stk_munchA : forall W m m' lo hi,
  stk psegsAUS m lo hi -> munch W m m' -> wmono psegsAUS m m' -> disjoint_from W lo (hi - lo) -> stk psegsAUS m' lo hi.
Proof.
  intros W m m' lo hi (S0 & S1 & S2) MU WM D. split; [exact S0|]. split; [exact S1|].
  intros a Ha. destruct (S2 a Ha) as (WV & b & Hb). split; [apply WM; exact WV|].
  exists b. rewrite <- Hb. unfold Mem.mrd. rewrite (MU (Mem.wa a)); [reflexivity|].
  rewrite Mem.wa_unsigned by lia. eapply disjoint_outside'; [exact D| lia].
Qed.

Lemma rw_cells_munchD : forall W m m' A cs,
  rw_cells psegsAUS m A cs -> munch W m m' -> disjoint_from W A (Z.of_nat (cells_size cs)) -> rw_cells psegsAUS m' A cs.
Proof.
  intros W m m' A cs H MU D. eapply rw_cells_munch; [exact H| exact MU|]. intros x Hx. eapply disjoint_outside'; [exact D| lia].
Qed.

Lemma bytes_at_munchD : forall W m m' A bs,
  bytes_at psegsAUS m A bs -> munch W m m' -> disjoint_from W A (Z.of_nat (length bs)) -> bytes_at psegsAUS m' A bs.
Proof.
  intros W m m' A bs H MU D. eapply bytes_at_munch; [exact H| exact MU|]. intros i Hi. eapply disjoint_outside'; [exact D| lia].
Qed.

Lemma stdout_file_munchA : forall W m m' so,
  stdout_file m so -> munch W m m' -> disjoint_from W RSTDOUT 232 -> disjoint_from W RSTDOUT_BUF 1024 -> stdout_file m' so.
Proof.
  intros W m m' so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6) MU D1 D2.
  exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| split; [exact F4| split; [exact F5| exact F6]]]]].
  - eapply rw_cells_munchD; [exact F1| exact MU|]. cbn [cells_size csize file_cells Nat.add]. exact D1.
  - eapply rw_cells_munchD; [exact F3| exact MU|]. cbn [cells_size csize Nat.add]. exact D2.
Qed.

Lemma shz0_munchA : forall W m m' P len,
  shz0 psegsAUS m P len -> munch W m m' -> disjoint_from W (shadow_of P) (Z.of_nat (nshz P len)) -> shz0 psegsAUS m' P len.
Proof.
  intros W m m' P len H MU D. unfold shz0, u8ro in *. eapply bytes_at_munchD; [exact H| exact MU|]. rewrite repeat_length. exact D.
Qed.

Section PresLaws.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  Lemma presFA_refl : forall F W m, presFA AI F W m m.
  Proof. intros F W m a _ _. split; [reflexivity| intros X; exact X]. Qed.

  Lemma presFA_trans : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 H1 H2 a Ha HC. destruct (H1 a Ha HC) as [E1 W1]. destruct (H2 a Ha HC) as [E2 W2].
    split; [congruence| auto].
  Qed.

  Lemma presFA_weaken : forall F (W W' : Z -> Prop) m m', presFA AI F W m m' -> (forall a, W a -> W' a) -> presFA AI F W' m m'.
  Proof.
    intros F W W' m m' H HW a Ha HC. apply H; [exact Ha|].
    unfold aclientA in *.
    destruct HC as [[H1 H2]|[H3|[(b & Hb & Hr & NW)|[H4|(a' & Ha' & NW & E)]]]].
    - left. split; [exact H1| intros X; apply H2, HW, X].
    - right. left. exact H3.
    - right. right. left. exists b. split; [exact Hb|]. split; [exact Hr| intros X; apply NW, HW, X].
    - right. right. right. left. exact H4.
    - right. right. right. right. exists a'. split; [exact Ha'|]. split; [intros X; apply NW, HW, X| exact E].
  Qed.

   
  Lemma aclientA_push_fkA : forall F b (W : Z -> Prop) a, aclientA AI F W a -> aclientA AI (push_fkA F b) W a.
  Proof.
    intros F b W a HC. unfold aclientA in *. unfold push_fkA. cbn [ac_sp ac_lb ac_fk].
    destruct HC as [H1|[H2|[(b0 & Hb & Hr)|[H4|(a' & Ha' & NW & E)]]]].
    - left. exact H1.
    - right. left. exact H2.
    - right. right. left. exists b0. split; [right; exact Hb| exact Hr].
    - right. right. right. left. exact H4.
    - right. right. right. right. exists a'. split; [| split; [exact NW| exact E]].
      destruct Ha' as [S|(b0 & Hb & Hr)]; [left; exact S| right; exists b0; split; [right; exact Hb| exact Hr]].
  Qed.

  

  Lemma presFA_pop_fkA : forall F b (W : Z -> Prop) m m', presFA AI (push_fkA F b) W m m' -> presFA AI F W m m'.
  Proof. intros F b W m m' H a Ha HC. apply H; [exact Ha| apply aclientA_push_fkA; exact HC]. Qed.

   
   
   
  Lemma cells_size_mapC4A : forall l : list Z, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat.
  Proof. induction l as [| v l IH]; cbn [map cells_size csize length]; [reflexivity | rewrite IH; lia]. Qed.
  Lemma cells_size_descA : forall l, cells_size (concat (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.desc_cells l)) = (24 * length l)%nat.
  Proof.
    induction l as [| d l IH]; cbn [map concat length]; [reflexivity |].
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size_app, IH. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.desc_cells. cbn [cells_size csize]. lia.
  Qed.
  Lemma cells_size_CB1A : forall n bs, cells_size [CB n bs] = n.
  Proof. intros n bs. cbn [cells_size csize]. lia. Qed.

   
  Lemma sys_cells_outsideSAU : forall W m m' s,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m s -> munch W m m' ->
    (forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent -> outside W x) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' s.
  Proof.
    intros W m m' s SC MU OUT. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.sys_cells in *.
    destruct SC as (H1 & H2 & H3 & H4 & (j & H5) & WF).
    pose proof WF as (L0 & _ & L2 & L3 & _ & L4 & L5 & L6 & _).
    assert (K : forall A cs, rw_cells psegsAUS m A cs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= A ->
                  A + Z.of_nat (cells_size cs) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent -> rw_cells psegsAUS m' A cs).
    { intros A cs H LO HI. eapply rw_cells_munch; [exact H| exact MU|]. intros x Hx. apply OUT. lia. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.FBYTES, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SINK in *.
    split; [| split; [| split; [| split; [| split]]]].
    - apply K; [exact H1| lia|]. cbn [cells_size csize]. lia.
    - apply K; [exact H2| lia|]. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size_app. cbn [cells_size csize].
      rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size_app, ?cells_size_mapC4A, ?cells_size_descA, ?L4, ?L5, ?L6, ?L2.
      unfold SysState.NFD. cbn. lia.
    - apply K; [exact H3| lia|]. rewrite cells_size_CB1A.
      match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
        replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
    - apply K; [exact H4| lia|]. rewrite cells_size_CB1A.
      match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
        replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
    - exists j. apply K; [exact H5| lia|]. rewrite cells_size_CB1A.
      match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
        replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
    - exact WF.
  Qed.
  Lemma sys_cells_munchSAU : forall W m m' s,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m s -> munch W m m' ->
    disjoint_from W (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' s.
  Proof.
    intros W m m' s SC MU D. eapply sys_cells_outsideSAU; [exact SC| exact MU|].
    intros x Hx. eapply disjoint_outside'; [exact D| lia].
  Qed.
   
  Lemma sys_cells_imgSAU : forall W m m' s,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m s -> munch W m m' ->
    disjoint_from W AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' s.
  Proof.
    intros W m m' s SC MU D. eapply sys_cells_outsideSAU; [exact SC| exact MU|].
    assert (LO : AddrAUS.img_lo <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent) by (intro X; vm_compute in X; discriminate X).
    assert (HI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent <= AddrAUS.img_hi) by (intro X; vm_compute in X; discriminate X).
    intros x Hx. eapply disjoint_outside'; [exact D| lia].
  Qed.

   
  Lemma sbufs_cellsA_outside : forall W m m',
    sbufs_cellsA m -> munch W m m' ->
    (forall x, (AddrAUS.d_sc_io <= x < AddrAUS.d_sc_io + 32769) \/ (AddrAUS.d_sc_file <= x < AddrAUS.d_sc_file + 65536)
               \/ (AddrAUS.d_sc_astr <= x < AddrAUS.d_sc_astr + 40001) \/ (AddrAUS.d_ser_win <= x < AddrAUS.d_ser_win + 32768) -> outside W x) ->
    sbufs_cellsA m'.
  Proof.
    intros W m m' ((b0 & H0) & (b1 & H1) & (b2 & H2) & (b3 & H3)) MU OUT.
    assert (K : forall A n bs z, rw_cells psegsAUS m A [CB n bs] -> Z.of_nat n = z ->
                  (forall x, A <= x < A + z -> outside W x) -> rw_cells psegsAUS m' A [CB n bs]).
    { intros A n bs z H E O. eapply rw_cells_munch; [exact H| exact MU|]. intros x Hx. apply O.
      rewrite cells_size_CB1A, E in Hx. exact Hx. }
    split; [| split; [| split]].
    - exists b0. eapply K; [exact H0| vm_compute; reflexivity|]. intros x Hx. apply OUT. left. exact Hx.
    - exists b1. eapply K; [exact H1| vm_compute; reflexivity|]. intros x Hx. apply OUT. right. left. exact Hx.
    - exists b2. eapply K; [exact H2| vm_compute; reflexivity|]. intros x Hx. apply OUT. right. right. left. exact Hx.
    - exists b3. eapply K; [exact H3| vm_compute; reflexivity|]. intros x Hx. apply OUT. right. right. right. exact Hx.
  Qed.
  Lemma sbufs_cellsA_munch : forall W m m',
    sbufs_cellsA m -> munch W m m' ->
    disjoint_from W AddrAUS.d_sc_io 32769 -> disjoint_from W AddrAUS.d_sc_file 65536 ->
    disjoint_from W AddrAUS.d_sc_astr 40001 -> disjoint_from W AddrAUS.d_ser_win 32768 ->
    sbufs_cellsA m'.
  Proof.
    intros W m m' SB MU D0 D1 D2 D3. eapply sbufs_cellsA_outside; [exact SB| exact MU|].
    intros x [Hx|[Hx|[Hx|Hx]]]; eapply disjoint_outside'; try exact Hx; assumption.
  Qed.
   
  Lemma sbufs_cellsA_img : forall W m m',
    sbufs_cellsA m -> munch W m m' ->
    disjoint_from W AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    sbufs_cellsA m'.
  Proof.
    intros W m m' SB MU D. eapply sbufs_cellsA_outside; [exact SB| exact MU|].
    assert (L0 : AddrAUS.img_lo <= AddrAUS.d_sc_io) by (intro X; vm_compute in X; discriminate X).
    assert (U0 : AddrAUS.d_sc_io + 32769 <= AddrAUS.img_hi) by (intro X; vm_compute in X; discriminate X).
    assert (L1 : AddrAUS.img_lo <= AddrAUS.d_sc_file) by (intro X; vm_compute in X; discriminate X).
    assert (U1 : AddrAUS.d_sc_file + 65536 <= AddrAUS.img_hi) by (intro X; vm_compute in X; discriminate X).
    assert (L2 : AddrAUS.img_lo <= AddrAUS.d_sc_astr) by (intro X; vm_compute in X; discriminate X).
    assert (U2 : AddrAUS.d_sc_astr + 40001 <= AddrAUS.img_hi) by (intro X; vm_compute in X; discriminate X).
    assert (L3 : AddrAUS.img_lo <= AddrAUS.d_ser_win) by (intro X; vm_compute in X; discriminate X).
    assert (U3 : AddrAUS.d_ser_win + 32768 <= AddrAUS.img_hi) by (intro X; vm_compute in X; discriminate X).
    intros x Hx. eapply disjoint_outside'; [exact D| lia].
  Qed.

   
  Lemma rw_cells_presFA : forall (F : actxA) (W : Z -> Prop) (m m' : mem) (A : Z) (cs : list cell),
    presFA AI F W m m' -> rw_cells psegsAUS m A cs ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> aclientA AI F W a) -> rw_cells psegsAUS m' A cs.
  Proof.
    intros F W m m' A cs HP [[Hwf (Ha & Hl & Hb)] (Wa & Wn & Hw)] HC.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length _ Hwf) as LB.
    split; [split; [exact Hwf|]|].
    - split; [lia|]. split; [lia|]. intros i Hi.
      destruct (HP (A + Z.of_nat i) ltac:(lia) (HC (A + Z.of_nat i) ltac:(lia))) as [E _].
      unfold Mem.mrd. rewrite E. apply Hb. exact Hi.
    - split; [lia|]. split; [lia|]. intros i Hi.
      destruct (HP (A + i) ltac:(lia) (HC (A + i) ltac:(lia))) as [_ E]. apply E. apply Hw. exact Hi.
  Qed.
End PresLaws.
