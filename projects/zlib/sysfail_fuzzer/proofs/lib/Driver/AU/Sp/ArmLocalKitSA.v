(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step CellBridge Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ExitKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ASpPresSAU ArmFrameKitSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation C1v := (fun v : Z => C1 (Z_to_bv 8 v)).

 
Lemma skipn_nth_consLK : forall {A} (l : list A) j d, (j < length l)%nat -> skipn j l = nth j l d :: skipn (S j) l.
Proof.
  induction l as [|a l IH]; intros j d H; cbn in H; [lia|].
  destruct j as [|j]; [reflexivity|]. cbn [skipn nth]. apply IH. lia.
Qed.

Lemma cells_size_mapC1LK : forall l : list Z, cells_size (map C1v l) = length l.
Proof. induction l as [|v l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. reflexivity. Qed.

Lemma cells_wf_mapC1LK : forall l : list Z, cells_wf (map C1v l) .
Proof. induction l as [|v l IH]; [exact I|]. cbn [map cells_wf cell_wf]. split; [exact I| exact IH]. Qed.

Lemma SAU_DS_SHPAT_len108 : length SAU_DS_SHPAT = 108%nat.
Proof. reflexivity. Qed.

Lemma disj_of_forallLK : forall (P : Z * Z -> Prop) W A n, Forall P W ->
  (forall iv, P iv -> A + n <= fst iv \/ snd iv <= A) -> disjoint_from W A n.
Proof.
  intros P W A n FW H. induction FW as [|[lo hi] W' P1 FW' IH]; cbn; [exact I|].
  split; [exact (H (lo, hi) P1)| exact IH].
Qed.

Lemma rd_keep_eqLK : forall (m m' : mem) x,
  m' (wa x) = m (wa x) -> (wview psegsAUS m (wa x) <> None -> wview psegsAUS m' (wa x) <> None) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS m m' x.
Proof. intros m m' x E W. split; [unfold mrd; rewrite E; reflexivity| exact W]. Qed.

 
Lemma rw_cells_CB4_anyC4LK : forall (m : mem) A (b4 : list byte), length b4 = 4%nat ->
  rw_cells psegsAUS m A [CB 4 b4] -> exists w, rw_cells psegsAUS m A [C4 w].
Proof.
  intros m A b4 L R. exists (Z_to_bv 64 (bytes_le_to_Z b4)).
  apply (rw_cells_CB4_C4 psegsAUS m A _ []). rewrite le4_Z_to_bv.
  replace (Z_to_le_bytes 4 (bytes_le_to_Z b4)) with (Z_to_le_bytes (length b4) (bytes_le_to_Z b4)) by (rewrite L; reflexivity).
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ExitKitSAU.Z_to_le_bytes_bytes_le_to_ZSAU. exact R.
Qed.

Lemma rw_cells_C4_CB4LK : forall (m : mem) A (w : word),
  rw_cells psegsAUS m A [C4 w] -> rw_cells psegsAUS m A [CB 4 (le4 w)].
Proof.
  intros m A w R. eapply rw_cells_recast; [exact R| | |].
  - cbn [cells_wf cell_wf]. split; [apply length_le4| exact I].
  - reflexivity.
  - reflexivity.
Qed.

 
Lemma rw_cells_to_CBLK : forall (m : mem) A (cl : list cell),
  rw_cells psegsAUS m A cl -> rw_cells psegsAUS m A [CB (cells_size cl) (cells_bytes cl)].
Proof.
  intros m A cl R. pose proof R as [[WF _] _].
  eapply rw_cells_recast; [exact R| | |].
  - cbn [cells_wf cell_wf]. split; [apply cells_bytes_length; exact WF| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

Lemma rw_cells_CB_split3LK : forall (m : mem) A (N a b : nat) (bs : list byte),
  (a + b <= N)%nat -> rw_cells psegsAUS m A [CB N bs] ->
  rw_cells psegsAUS m A [CB a (firstn a bs)]
  /\ rw_cells psegsAUS m (A + Z.of_nat a) [CB b (firstn b (skipn a bs))]
  /\ rw_cells psegsAUS m (A + Z.of_nat a + Z.of_nat b) [CB (N - a - b) (skipn (a + b) bs)].
Proof.
  intros m A N a b bs H R.
  assert (LB : length bs = N) by (destruct R as [[[W _] _] _]; exact W).
  assert (R3 : rw_cells psegsAUS m A [CB a (firstn a bs); CB b (firstn b (skipn a bs)); CB (N - a - b) (skipn (a + b) bs)]).
  { eapply rw_cells_recast; [exact R| | |].
    - cbn [cells_wf cell_wf]. rewrite !length_firstn, !length_skipn, LB. repeat split; lia.
    - cbn [cells_bytes cbytes]. rewrite !app_nil_r.
      replace (skipn (a + b) bs) with (skipn b (skipn a bs)) by (rewrite skipn_skipn; f_equal; lia).
      rewrite firstn_skipn, firstn_skipn. reflexivity.
    - cbn [cells_size csize]. lia. }
  apply (proj1 (rw_cells_app psegsAUS _ _ [_] _)) in R3. destruct R3 as [R0 R3]. cbn [cells_size csize] in R3.
  apply (proj1 (rw_cells_app psegsAUS _ _ [_] _)) in R3. destruct R3 as [R1 R2]. cbn [cells_size csize] in R2.
  repeat rewrite Nat.add_0_r in R1. repeat rewrite Nat.add_0_r in R2.
  split; [exact R0| split; [exact R1| exact R2]].
Qed.

Lemma rw_cells_CB_join3LK : forall (m : mem) A (a c : nat) (b0 b1 : list byte) (cl : list cell),
  rw_cells psegsAUS m A [CB a b0] -> rw_cells psegsAUS m (A + Z.of_nat a) cl ->
  rw_cells psegsAUS m (A + Z.of_nat a + Z.of_nat (cells_size cl)) [CB c b1] ->
  exists bs, rw_cells psegsAUS m A [CB (a + cells_size cl + c) bs].
Proof.
  intros m A a c b0 b1 cl R0 R1 R2.
  pose proof (rw_cells_to_CBLK m _ cl R1) as R1'.
  assert (R3 : rw_cells psegsAUS m A [CB a b0; CB (cells_size cl) (cells_bytes cl); CB c b1]).
  { apply (proj2 (rw_cells_app psegsAUS _ _ [_] _)). split; [exact R0|]. cbn [cells_size csize]. repeat rewrite Nat.add_0_r.
    apply (proj2 (rw_cells_app psegsAUS _ _ [_] _)). split; [exact R1'|]. cbn [cells_size csize]. repeat rewrite Nat.add_0_r.
    exact R2. }
  exists (b0 ++ cells_bytes cl ++ b1). eapply rw_cells_recast; [exact R3| | |].
  - pose proof R3 as [[WF _] _]. cbn [cells_wf cell_wf] in WF |- *.
    destruct WF as (W0 & W1 & W2 & _). split; [| exact I]. rewrite !length_app, W0, W1, W2. lia.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

Lemma rw_cells_C1v_split3LK : forall (m : mem) A (l : list Z) a b,
  (a + b <= length l)%nat -> rw_cells psegsAUS m A (map C1v l) ->
  rw_cells psegsAUS m A (map C1v (firstn a l))
  /\ rw_cells psegsAUS m (A + Z.of_nat a) (map C1v (firstn b (skipn a l)))
  /\ rw_cells psegsAUS m (A + Z.of_nat a + Z.of_nat b) (map C1v (skipn (a + b) l)).
Proof.
  intros m A l a b H R.
  rewrite <- (firstn_skipn a l) in R. rewrite map_app in R.
  apply (proj1 (rw_cells_app psegsAUS _ _ _ _)) in R. destruct R as [R0 R].
  rewrite cells_size_mapC1LK, length_firstn in R. replace (Nat.min a (length l)) with a in R by lia.
  rewrite <- (firstn_skipn b (skipn a l)) in R. rewrite map_app in R.
  apply (proj1 (rw_cells_app psegsAUS _ _ _ _)) in R. destruct R as [R1 R2].
  rewrite cells_size_mapC1LK, length_firstn, length_skipn in R2. replace (Nat.min b (length l - a)) with b in R2 by lia.
  rewrite skipn_skipn in R2. replace (b + a)%nat with (a + b)%nat in R2 by lia.
  split; [exact R0| split; [exact R1| exact R2]].
Qed.

Lemma rw_cells_C1v_join3LK : forall (m : mem) A (l : list Z) a b (mid : list cell),
  (a + b <= length l)%nat -> cells_size mid = b ->
  rw_cells psegsAUS m A (map C1v (firstn a l)) -> rw_cells psegsAUS m (A + Z.of_nat a) mid ->
  rw_cells psegsAUS m (A + Z.of_nat a + Z.of_nat b) (map C1v (skipn (a + b) l)) ->
  rw_cells psegsAUS m A (map C1v (firstn a l) ++ mid ++ map C1v (skipn (a + b) l)).
Proof.
  intros m A l a b mid H SZ R0 R1 R2.
  apply (proj2 (rw_cells_app psegsAUS _ _ _ _)). split; [exact R0|].
  rewrite cells_size_mapC1LK, length_firstn. replace (Nat.min a (length l)) with a by lia.
  apply (proj2 (rw_cells_app psegsAUS _ _ _ _)). split; [exact R1|]. rewrite SZ. exact R2.
Qed.

Lemma split3_eqLK : forall {X} (l : list X) a b, firstn a l ++ firstn b (skipn a l) ++ skipn (a + b) l = l.
Proof.
  intros X l a b. rewrite (Nat.add_comm a b), <- skipn_skipn, firstn_skipn, firstn_skipn. reflexivity.
Qed.

Lemma map_C1_Z_to_bvLK : forall l : list Z, map C1 (map (Z_to_bv 8) l) = map C1v l.
Proof. intros l. rewrite map_map. reflexivity. Qed.

Lemma cells_size_mapC1bLK : forall l : list (bv 8), cells_size (map C1 l) = length l.
Proof. induction l as [|v l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. reflexivity. Qed.

 
Local Ltac cszLK := repeat lazymatch goal with |- context [Z.of_nat (cells_size ?cs)] =>
  let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n end.

 
Lemma disj1LK : forall lo hi A n, A + n <= lo \/ hi <= A -> disjoint_from [(lo, hi)] A n.
Proof.
  intros lo hi A n H. cbn.
  first [split; [exact H| exact I] | split; [lia| exact I] | lia].
Qed.

Section ArmLocalKitSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  #[local] Ltac abnums := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in *.

   
  Lemma fk_bandsLK : forall FB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + 1024) ->
    FB + 1024 <= shadow_of FB \/ shadow_of FB + 128 <= FB.
  Proof.
    intros FB BK. pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    rewrite shadow_of_div. abnums. unfold SHB. Z.div_mod_to_equations. lia.
  Qed.

   
  Definition dfk_restA (FB off k : Z) (m : mem) : Prop :=
    rw_cells psegsAUS m FB [C8 (wz SAU_DS_MAGIC); C8 (wz SAU_DS_DESC); C8 (wz SAU_DSL_STEP)]
    /\ (exists b0, rw_cells psegsAUS m (FB + SAU_DS_LOC) [CB (Z.to_nat (off - SAU_DS_LOC)) b0])
    /\ (exists b1, rw_cells psegsAUS m (FB + off + 4) [CB (Z.to_nat (SAU_DS_FKN - off - 4)) b1])
    /\ rw_cells psegsAUS m (shadow_of FB) (map C1v (firstn (Z.to_nat k) SAU_DS_SHPAT))
    /\ rw_cells psegsAUS m (shadow_of FB + k + 1) (map C1v (skipn (S (Z.to_nat k)) SAU_DS_SHPAT)).

   
  Lemma dfkA_splitA : forall FB (m : mem) off k,
    dfkA FB m -> SAU_DS_LOC <= off -> off + 4 <= SAU_DS_FKN -> 0 <= k < 108 ->
    dfk_restA FB off k m /\ (exists w, rw_cells psegsAUS m (FB + off) [C4 w])
    /\ rw_cells psegsAUS m (shadow_of FB + k) [C1 (Z_to_bv 8 (nth (Z.to_nat k) SAU_DS_SHPAT 0))].
  Proof.
    intros FB m off k (HD & (bs & R) & S) H1 H2 Hk.
    unfold SAU_DS_LOC, SAU_DS_FKN in *.
    set (n0 := Z.to_nat (off - 32)) in *.
    assert (LB : length bs = SAU_DS_LOCSZ) by (destruct R as [[[W _] _] _]; exact W).
    unfold SAU_DS_LOCSZ in LB.
    assert (R3 : rw_cells psegsAUS m (FB + 32)
                   [CB n0 (firstn n0 bs); CB 4 (firstn 4 (skipn n0 bs)); CB (Z.to_nat (864 - off - 4)) (skipn (n0 + 4) bs)]).
    { eapply rw_cells_recast; [exact R| | |].
      - cbn [cells_wf cell_wf]. rewrite !length_firstn, !length_skipn, LB. unfold n0. repeat split; lia.
      - cbn [cells_bytes cbytes]. rewrite !app_nil_r.
        replace (skipn (n0 + 4) bs) with (skipn 4 (skipn n0 bs)) by (rewrite skipn_skipn; f_equal; lia).
        rewrite firstn_skipn, firstn_skipn. reflexivity.
      - cbn [cells_size csize]. unfold SAU_DS_LOCSZ, n0. lia. }
    apply (proj1 (rw_cells_app psegsAUS _ _ [_] _)) in R3. destruct R3 as [RB0 R3]. cbn [cells_size csize] in R3.
    apply (proj1 (rw_cells_app psegsAUS _ _ [_] _)) in R3. destruct R3 as [RL RB1]. cbn [cells_size csize] in RB1.
    set (j := Z.to_nat k) in *.
    assert (Lj : (j < length SAU_DS_SHPAT)%nat) by (rewrite SAU_DS_SHPAT_len108; unfold j; lia).
    unfold sau_ds_shcells in S.
    rewrite <- (firstn_skipn j SAU_DS_SHPAT) in S. rewrite map_app in S.
    apply (proj1 (rw_cells_app psegsAUS _ _ _ _)) in S. destruct S as [S0 S].
    rewrite (skipn_nth_consLK SAU_DS_SHPAT j 0 Lj) in S. cbn [map] in S.
    apply (proj1 (rw_cells_app psegsAUS _ _ [_] _)) in S. destruct S as [SK S1]. cbn [cells_size csize] in S1.
    rewrite cells_size_mapC1LK, length_firstn, SAU_DS_SHPAT_len108 in SK, S1.
    assert (EJ : Z.of_nat (Nat.min j 108) = k) by (unfold j; lia).
    rewrite EJ in SK, S1.
    split; [| split].
    - split; [exact HD|]. split; [exists (firstn n0 bs); exact RB0|].
      split; [| split; [exact S0|]].
      + exists (skipn (n0 + 4) bs). replace (FB + off + 4) with (FB + 32 + Z.of_nat (n0 + 0) + Z.of_nat (4 + 0)) by (unfold n0; lia).
        exact RB1.
      + replace (shadow_of FB + k + 1) with (shadow_of FB + k + Z.of_nat (1 + 0)) by lia. exact S1.
    - replace (FB + off) with (FB + 32 + Z.of_nat (n0 + 0)) by (unfold n0; lia).
      eapply rw_cells_CB4_anyC4LK; [| exact RL]. rewrite length_firstn, length_skipn, LB. unfold n0. lia.
    - exact SK.
  Qed.

   
  Lemma dfkA_local4A : forall FB (m : mem) off, dfkA FB m -> SAU_DS_LOC <= off -> off + 4 <= SAU_DS_FKN ->
    exists w, rw_cells psegsAUS m (FB + off) [C4 w].
  Proof. intros FB m off D H1 H2. destruct (dfkA_splitA FB m off 4 D H1 H2 ltac:(lia)) as (_ & X & _). exact X. Qed.

  Lemma dfkA_shbyteA : forall FB (m : mem) k, dfkA FB m -> 0 <= k < 108 ->
    rw_cells psegsAUS m (shadow_of FB + k) [C1 (Z_to_bv 8 (nth (Z.to_nat k) SAU_DS_SHPAT 0))].
  Proof.
    intros FB m k D Hk. unfold SAU_DS_LOC, SAU_DS_FKN in *.
    destruct (dfkA_splitA FB m 32 k D ltac:(unfold SAU_DS_LOC; lia) ltac:(unfold SAU_DS_FKN; lia) Hk) as (_ & _ & X). exact X.
  Qed.

   
  Lemma dfkA_joinA : forall FB (m : mem) off k (w : word),
    dfk_restA FB off k m -> SAU_DS_LOC <= off -> off + 4 <= SAU_DS_FKN -> 0 <= k < 108 ->
    rw_cells psegsAUS m (FB + off) [C4 w] ->
    rw_cells psegsAUS m (shadow_of FB + k) [C1 (Z_to_bv 8 (nth (Z.to_nat k) SAU_DS_SHPAT 0))] ->
    dfkA FB m.
  Proof.
    intros FB m off k w (HD & (b0 & RB0) & (b1 & RB1) & S0 & S1) H1 H2 Hk RL SK.
    unfold SAU_DS_LOC, SAU_DS_FKN in *.
    assert (L0 : length b0 = Z.to_nat (off - 32)) by (destruct RB0 as [[[W _] _] _]; exact W).
    assert (L1 : length b1 = Z.to_nat (864 - off - 4)) by (destruct RB1 as [[[W _] _] _]; exact W).
    pose proof (rw_cells_C4_CB4LK m _ w RL) as RL4.
    assert (R3 : rw_cells psegsAUS m (FB + 32) [CB (Z.to_nat (off - 32)) b0; CB 4 (le4 w); CB (Z.to_nat (864 - off - 4)) b1]).
    { apply (proj2 (rw_cells_app psegsAUS _ _ [_] _)). split; [exact RB0|]. cbn [cells_size csize].
      apply (proj2 (rw_cells_app psegsAUS _ _ [_] _)). split.
      - replace (FB + 32 + Z.of_nat (Z.to_nat (off - 32) + 0)) with (FB + off) by lia. exact RL4.
      - cbn [cells_size csize]. replace (FB + 32 + Z.of_nat (Z.to_nat (off - 32) + 0) + Z.of_nat (4 + 0)) with (FB + off + 4) by lia.
        exact RB1. }
    split; [exact HD|]. split.
    - exists (b0 ++ le4 w ++ b1). eapply rw_cells_recast; [exact R3| | |].
      + cbn [cells_wf cell_wf]. split; [| exact I]. rewrite !length_app, length_le4, L0, L1. unfold SAU_DS_LOCSZ. lia.
      + cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
      + cbn [cells_size csize].
        first [unfold SAU_DS_LOCSZ; lia | rewrite !length_app, length_le4, L0, L1; unfold SAU_DS_LOCSZ; lia].
    - set (j := Z.to_nat k) in *.
      assert (Lj : (j < length SAU_DS_SHPAT)%nat) by (rewrite SAU_DS_SHPAT_len108; unfold j; lia).
      unfold sau_ds_shcells. rewrite <- (firstn_skipn j SAU_DS_SHPAT). rewrite map_app.
      apply (proj2 (rw_cells_app psegsAUS _ _ _ _)). split; [exact S0|].
      rewrite (skipn_nth_consLK SAU_DS_SHPAT j 0 Lj). cbn [map].
      apply (proj2 (rw_cells_app psegsAUS _ _ [_] _)).
      rewrite cells_size_mapC1LK, length_firstn, SAU_DS_SHPAT_len108.
      replace (shadow_of FB + Z.of_nat (Nat.min j 108)) with (shadow_of FB + k) by (unfold j; lia).
      split; [exact SK|]. cbn [cells_size csize].
      replace (shadow_of FB + k + Z.of_nat (1 + 0)) with (shadow_of FB + k + 1) by lia. exact S1.
  Qed.

   
  Lemma dfk_restA_munchA : forall FB off k (m m' : mem) W,
    dfk_restA FB off k m -> munch W m m' -> wmono psegsAUS m m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    FB mod 64 = 0 -> SAU_DS_LOC <= off -> off + 4 <= SAU_DS_FKN -> 4 <= k < 108 -> off = 8 * k ->
    Forall (fun iv => (FB + off <= fst iv /\ snd iv <= FB + off + 4)
                      \/ (shadow_of FB + k <= fst iv /\ snd iv <= shadow_of FB + k + 1)) W ->
    dfk_restA FB off k m'.
  Proof.
    intros FB off k m m' W (HD & (b0 & RB0) & (b1 & RB1) & S0 & S1) MU WM BK F64 H1 H2 Hk EO FW.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in BK.
    pose proof (fk_bandsLK FB BK) as BD.
    unfold dfk_restA. unfold SAU_DS_LOC, SAU_DS_FKN in *.
    assert (Lk : (Z.to_nat k < 108)%nat) by lia.
    split; [| split; [| split; [| split]]].
    - eapply rw_cells_transport; [exact HD| exact MU| exact WM|].
      eapply disj_of_forallLK; [exact FW|]. intros [lo hi] P. cbn [fst snd cells_size csize] in *. lia.
    - exists b0. eapply rw_cells_transport; [exact RB0| exact MU| exact WM|].
      eapply disj_of_forallLK; [exact FW|]. intros [lo hi] P. cbn [fst snd cells_size csize] in *. lia.
    - exists b1. eapply rw_cells_transport; [exact RB1| exact MU| exact WM|].
      eapply disj_of_forallLK; [exact FW|]. intros [lo hi] P. cbn [fst snd cells_size csize] in *. lia.
    - eapply rw_cells_transport; [exact S0| exact MU| exact WM|].
      rewrite cells_size_mapC1LK, length_firstn, SAU_DS_SHPAT_len108.
      eapply disj_of_forallLK; [exact FW|]. intros [lo hi] P. cbn [fst snd] in *. lia.
    - eapply rw_cells_transport; [exact S1| exact MU| exact WM|].
      rewrite cells_size_mapC1LK, length_skipn, SAU_DS_SHPAT_len108.
      eapply disj_of_forallLK; [exact FW|]. intros [lo hi] P. cbn [fst snd] in *. lia.
  Qed.

  

  Lemma dfk_restA_presA : forall F FB off k (m m' : mem) (W : Z -> Prop),
    dfk_restA FB off k m -> presFA AI F W m m' -> In (ds_fkblkA FB) (ac_fk F) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    FB mod 64 = 0 -> SAU_DS_LOC <= off -> off + 4 <= SAU_DS_FKN -> 4 <= k < 108 -> off = 8 * k ->
    (forall a, FB <= a < FB + SAU_DS_FKN -> ~ (FB + off <= a < FB + off + 4) -> ~ W a) ->
    dfk_restA FB off k m'.
  Proof.
    intros F FB off k m m' W (HD & (b0 & RB0) & (b1 & RB1) & S0 & S1) PF INF BK F64 H1 H2 Hk EO NW.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in BK.
    pose proof BK as BK'. abnums. pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold dfk_restA. unfold SAU_DS_LOC, SAU_DS_FKN in *.
     
    assert (KA : forall x, FB <= x < FB + 864 -> ~ (FB + off <= x < FB + off + 4) ->
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS m m' x).
    { intros x Hx NL.
      assert (CL : aclientA AI F W x).
      { unfold aclientA. right; right; left. exists (ds_fkblkA FB). split; [exact INF|].
        unfold ds_fkblkA. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024.
        split; [lia| apply NW; [lia| exact NL]]. }
      destruct (PF x ltac:(lia) CL) as [E WV]. apply rd_keep_eqLK; assumption. }
     
    assert (KS : forall j, 0 <= j < 108 -> j <> k ->
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS m m' (shadow_of FB + j)).
    { intros j Hj NJ.
      assert (ESJ : shadow_of (FB + 8 * j) = shadow_of FB + j).
      { rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
      assert (CL : aclientA AI F W (shadow_of FB + j)).
      { unfold aclientA. right; right; right; right. exists (FB + 8 * j). split.
        - right. exists (ds_fkblkA FB). split; [exact INF|].
          unfold ds_fkblkA. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
          change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024. lia.
        - split; [apply NW; lia| symmetry; exact ESJ]. }
      assert (R64 : 0 <= shadow_of FB + j < 2 ^ 64) by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
      destruct (PF _ R64 CL) as [E WV]. apply rd_keep_eqLK; assumption. }
    split; [| split; [| split; [| split]]].
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact HD|].
      intros x Hx. cbn [cells_size csize] in Hx. apply KA; lia.
    - exists b0. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact RB0|].
      intros x Hx. cbn [cells_size csize] in Hx. apply KA; lia.
    - exists b1. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact RB1|].
      intros x Hx. cbn [cells_size csize] in Hx. apply KA; lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact S0|].
      intros x Hx. rewrite cells_size_mapC1LK, length_firstn, SAU_DS_SHPAT_len108 in Hx.
      replace x with (shadow_of FB + (x - shadow_of FB)) by lia. apply KS; lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact S1|].
      intros x Hx. rewrite cells_size_mapC1LK, length_skipn, SAU_DS_SHPAT_len108 in Hx.
      replace x with (shadow_of FB + (x - shadow_of FB)) by lia. apply KS; lia.
  Qed.

   
  Lemma shz_scope4A : forall FB (m : mem) off,
    FB mod 64 = 0 -> off mod 8 = 0 -> 0 <= FB -> 0 <= off ->
    rw_cells psegsAUS m (shadow_of FB + off / 8) [C1 (Z_to_bv 8 4)] -> shz psegsAUS m (FB + off) 4.
  Proof.
    intros FB m off F64 O8 F0 O0 R. exists 4. split.
    - unfold shz_last_ok. right. split; [lia|]. Z.div_mod_to_equations. lia.
    - unfold u8ro.
      assert (NZ : nshz (FB + off) 4 = 1%nat).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        assert (E : (FB + off + 4 - 1) / 8 = (FB + off) / 8) by (Z.div_mod_to_equations; lia).
        rewrite E. replace ((FB + off) / 8 - (FB + off) / 8 + 1) with 1 by lia. reflexivity. }
      unfold shz_bytes. rewrite NZ. cbn [Nat.pred repeat app].
      assert (ES : shadow_of (FB + off) = shadow_of FB + off / 8) by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
      rewrite ES. destruct R as [[_ B] _]. cbn [cells_bytes cbytes app] in B. exact B.
  Qed.

   
  Lemma fk_inzoneLK : forall F FB RNG (d : DS) s m c,
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake (ac_L F) <= FB
    /\ FB + 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake (ac_L F) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ.
  Proof.
    intros F FB RNG d s m c (LA & LBL & errv & _ & _ & _ & _ & _ & HP & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ HP) as (_ & Z1).
    assert (IN : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 4) FB
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 4))
                    (map to_ablock (ac_lb (arm_ctxA F FB) ++ LA ++ LBL) ++ ac_fk (arm_ctxA F FB))).
    { apply in_or_app. right. unfold arm_ctxA, push_fkA, ds_fkblkA. cbn [ac_fk]. left. reflexivity. }
    destruct (Z1 _ _ _ IN) as (Z2 & Z3 & _).
    unfold arm_ctxA, push_fkA in Z2, Z3. cbn [ac_L] in Z2, Z3.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 4) with 1024 in Z3.
    first [lia | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ; lia
          | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *; lia].
  Qed.

  Lemma fk_local_rngA : forall F FB RNG (d : DS) s m c off,
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> SAU_DS_LOC <= off -> off + 4 <= SAU_DS_FKN ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (FB + off) 4.
  Proof.
    intros F FB RNG d s m c off FP MI H1 H2.
    destruct (fk_inzoneLK F FB RNG d s m c MI) as (Z2 & Z3).
    destruct FP as (_ & _ & _ & _ & (FK1 & _ & _) & _).
    unfold SAU_DS_LOC, SAU_DS_FKN in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FK1| lia| lia].
  Qed.

  Lemma fk_shbyte_rngA : forall F FB RNG (d : DS) s m c k,
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> 0 <= k < 108 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of FB + k) 1.
  Proof.
    intros F FB RNG d s m c k FP MI Hk.
    destruct (fk_inzoneLK F FB RNG d s m c MI) as (Z2 & Z3).
    destruct FP as (_ & _ & _ & _ & (_ & FK2 & _) & _).
    assert (ESH : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad x = shadow_of x).
    { intros x. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
        shadow_of, SHB. lia. }
    rewrite ESH in FK2.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen in FK2. rewrite Z.shiftr_div_pow2 in FK2 by lia.
    change (2 ^ 3) with 8 in FK2.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FK2| |].
    - rewrite !shadow_of_div. Z.div_mod_to_equations. lia.
    - rewrite !shadow_of_div. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *. Z.div_mod_to_equations. lia.
  Qed.

   
   
   
   
  Definition dfk_rest2A (FB off n k j : Z) (m : mem) : Prop :=
    rw_cells psegsAUS m FB [C8 (wz SAU_DS_MAGIC); C8 (wz SAU_DS_DESC); C8 (wz SAU_DSL_STEP)]
    /\ (exists b0, rw_cells psegsAUS m (FB + SAU_DS_LOC) [CB (Z.to_nat (off - SAU_DS_LOC)) b0])
    /\ (exists b1, rw_cells psegsAUS m (FB + off + n) [CB (Z.to_nat (SAU_DS_FKN - off - n)) b1])
    /\ rw_cells psegsAUS m (shadow_of FB) (map C1v (firstn (Z.to_nat k) SAU_DS_SHPAT))
    /\ rw_cells psegsAUS m (shadow_of FB + k + j) (map C1v (skipn (Z.to_nat (k + j)) SAU_DS_SHPAT)).

   
  Definition slot_okA (off n k j : Z) : Prop :=
    SAU_DS_LOC <= off /\ 0 <= n /\ off + n <= SAU_DS_FKN /\ 4 <= k /\ 0 <= j /\ k + j <= 108.

   
  Definition arm_slotA (F : actxA) (FB : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS)
      (s : PStateA) (m : mem) (c : vmc) (sv : list word) (off k : Z) (cl : list cell) (sbs : list (bv 8)) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c
    /\ (exists lo mid : list byte, dframeA F FB lo mid sv m)
    /\ dfk_rest2A FB off (Z.of_nat (cells_size cl)) k (Z.of_nat (length sbs)) m
    /\ rw_cells psegsAUS m (FB + off) cl /\ rw_cells psegsAUS m (shadow_of FB + k) (map C1 sbs).

   
  Lemma dfkA_split2A : forall FB (m : mem) off n k j, slot_okA off n k j -> dfkA FB m ->
    dfk_rest2A FB off n k j m
    /\ (exists bs, length bs = Z.to_nat n /\ rw_cells psegsAUS m (FB + off) [CB (Z.to_nat n) bs])
    /\ rw_cells psegsAUS m (shadow_of FB + k) (map C1v (firstn (Z.to_nat j) (skipn (Z.to_nat k) SAU_DS_SHPAT))).
  Proof.
    intros FB m off n k j (O1 & O2 & O3 & O4 & O5 & O6) (HD & (bs & R) & S).
    unfold SAU_DS_LOC, SAU_DS_FKN in *.
    assert (LB : length bs = SAU_DS_LOCSZ) by (destruct R as [[[W _] _] _]; exact W).
    destruct (rw_cells_CB_split3LK m (FB + 32) SAU_DS_LOCSZ (Z.to_nat (off - 32)) (Z.to_nat n) bs
                ltac:(unfold SAU_DS_LOCSZ; lia) R) as (RB0 & RL & RB1).
    unfold sau_ds_shcells in S.
    destruct (rw_cells_C1v_split3LK m (shadow_of FB) SAU_DS_SHPAT (Z.to_nat k) (Z.to_nat j)
                ltac:(rewrite SAU_DS_SHPAT_len108; lia) S) as (S0 & SW & S1).
    unfold dfk_rest2A. unfold SAU_DS_LOC, SAU_DS_FKN.
    split; [| split].
    - split; [exact HD|]. split; [exists (firstn (Z.to_nat (off - 32)) bs); exact RB0|].
      split; [| split; [exact S0|]].
      + exists (skipn (Z.to_nat (off - 32) + Z.to_nat n) bs).
        replace (Z.to_nat (864 - off - n)) with (SAU_DS_LOCSZ - Z.to_nat (off - 32) - Z.to_nat n)%nat
          by (unfold SAU_DS_LOCSZ; lia).
        replace (FB + off + n) with (FB + 32 + Z.of_nat (Z.to_nat (off - 32)) + Z.of_nat (Z.to_nat n)) by lia.
        exact RB1.
      + replace (Z.to_nat (k + j)) with (Z.to_nat k + Z.to_nat j)%nat by lia.
        replace (shadow_of FB + k + j) with (shadow_of FB + Z.of_nat (Z.to_nat k) + Z.of_nat (Z.to_nat j)) by lia.
        exact S1.
    - exists (firstn (Z.to_nat n) (skipn (Z.to_nat (off - 32)) bs)). split.
      + rewrite length_firstn, length_skipn, LB. unfold SAU_DS_LOCSZ. lia.
      + replace (FB + off) with (FB + 32 + Z.of_nat (Z.to_nat (off - 32))) by lia. exact RL.
    - replace (shadow_of FB + k) with (shadow_of FB + Z.of_nat (Z.to_nat k)) by lia. exact SW.
  Qed.

  Lemma dfkA_join2A : forall FB (m : mem) off k (cl : list cell) j,
    slot_okA off (Z.of_nat (cells_size cl)) k j ->
    dfk_rest2A FB off (Z.of_nat (cells_size cl)) k j m ->
    rw_cells psegsAUS m (FB + off) cl ->
    rw_cells psegsAUS m (shadow_of FB + k) (map C1v (firstn (Z.to_nat j) (skipn (Z.to_nat k) SAU_DS_SHPAT))) ->
    dfkA FB m.
  Proof.
    intros FB m off k cl j (O1 & O2 & O3 & O4 & O5 & O6) (HD & (b0 & RB0) & (b1 & RB1) & S0 & S1) RL SW.
    unfold SAU_DS_LOC, SAU_DS_FKN in *.
    split; [exact HD|]. split.
    - assert (RL' : rw_cells psegsAUS m (FB + 32 + Z.of_nat (Z.to_nat (off - 32))) cl)
        by (replace (FB + 32 + Z.of_nat (Z.to_nat (off - 32))) with (FB + off) by lia; exact RL).
      assert (RB1' : rw_cells psegsAUS m (FB + 32 + Z.of_nat (Z.to_nat (off - 32)) + Z.of_nat (cells_size cl))
                       [CB (Z.to_nat (864 - off - Z.of_nat (cells_size cl))) b1])
        by (replace (FB + 32 + Z.of_nat (Z.to_nat (off - 32)) + Z.of_nat (cells_size cl))
              with (FB + off + Z.of_nat (cells_size cl)) by lia; exact RB1).
      destruct (rw_cells_CB_join3LK m (FB + 32) (Z.to_nat (off - 32)) (Z.to_nat (864 - off - Z.of_nat (cells_size cl)))
                  b0 b1 cl RB0 RL' RB1') as (bs & R).
      exists bs.
      replace SAU_DS_LOCSZ with (Z.to_nat (off - 32) + cells_size cl + Z.to_nat (864 - off - Z.of_nat (cells_size cl)))%nat
        by (unfold SAU_DS_LOCSZ; lia).
      exact R.
    - unfold sau_ds_shcells.
      rewrite <- (split3_eqLK SAU_DS_SHPAT (Z.to_nat k) (Z.to_nat j)). rewrite !map_app.
      apply (rw_cells_C1v_join3LK m (shadow_of FB) SAU_DS_SHPAT (Z.to_nat k) (Z.to_nat j)).
      + rewrite SAU_DS_SHPAT_len108. lia.
      + rewrite cells_size_mapC1LK, length_firstn, length_skipn, SAU_DS_SHPAT_len108. lia.
      + exact S0.
      + replace (shadow_of FB + Z.of_nat (Z.to_nat k)) with (shadow_of FB + k) by lia. exact SW.
      + replace (shadow_of FB + Z.of_nat (Z.to_nat k) + Z.of_nat (Z.to_nat j)) with (shadow_of FB + k + j) by lia.
        replace (Z.to_nat k + Z.to_nat j)%nat with (Z.to_nat (k + j)) by lia. exact S1.
  Qed.

   
  Lemma arm_slot_openA : forall F FB RNG (d : DS) s (m : mem) c sv off n k j,
    slot_okA off n k j ->
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    (exists lo mid : list byte, dframeA F FB lo mid sv m) -> dfkA FB m ->
    exists bs : list byte, length bs = Z.to_nat n /\
      arm_slotA F FB RNG d s m c sv off k [CB (Z.to_nat n) bs]
        (map (Z_to_bv 8) (firstn (Z.to_nat j) (skipn (Z.to_nat k) SAU_DS_SHPAT))).
  Proof.
    intros F FB RNG d s m c sv off n k j OK FP MC DF DK.
    pose proof OK as (O1 & O2 & O3 & O4 & O5 & O6).
    destruct (dfkA_split2A FB m off n k j OK DK) as (RS & (bs & LBS & RL) & SW).
    exists bs. split; [exact LBS|].
    unfold arm_slotA. split; [exact FP|]. split; [exact MC|]. split; [exact DF|].
    split.
    - replace (Z.of_nat (cells_size [CB (Z.to_nat n) bs])) with n by (cbn [cells_size csize]; lia).
      replace (Z.of_nat (length (map (Z_to_bv 8) (firstn (Z.to_nat j) (skipn (Z.to_nat k) SAU_DS_SHPAT))))) with j
        by (rewrite length_map, length_firstn, length_skipn, SAU_DS_SHPAT_len108; lia).
      exact RS.
    - split; [exact RL|]. rewrite map_C1_Z_to_bvLK. exact SW.
  Qed.

   
  Lemma arm_slot_open4A : forall F FB RNG (d : DS) s (m : mem) c sv off k,
    slot_okA off 4 k 1 ->
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    (exists lo mid : list byte, dframeA F FB lo mid sv m) -> dfkA FB m ->
    exists (sb : bv 8) (w : word), arm_slotA F FB RNG d s m c sv off k [C4 w] [sb].
  Proof.
    intros F FB RNG d s m c sv off k OK FP MC DF DK.
    pose proof OK as (O1 & O2 & O3 & O4 & O5 & O6).
    destruct (arm_slot_openA F FB RNG d s m c sv off 4 k 1 OK FP MC DF DK) as (bs & LBS & (_ & _ & _ & RS & RL & RSH)).
    destruct (rw_cells_CB4_anyC4LK m (FB + off) bs LBS RL) as (w & RW).
    rewrite (skipn_nth_consLK SAU_DS_SHPAT (Z.to_nat k) 0) in RS, RSH by (rewrite SAU_DS_SHPAT_len108; lia).
    exists (Z_to_bv 8 (nth (Z.to_nat k) SAU_DS_SHPAT 0)), w.
    unfold arm_slotA. split; [exact FP|]. split; [exact MC|]. split; [exact DF|].
    split; [exact RS|]. split; [exact RW| exact RSH].
  Qed.

   
  Lemma arm_slot_cellsA : forall F FB RNG (d : DS) s (m : mem) c sv off k cl sbs,
    arm_slotA F FB RNG d s m c sv off k cl sbs ->
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c /\ mem_inv psegsAUS m /\ glob_shzSAU m
    /\ rw_cells psegsAUS m (FB + off) cl /\ rw_cells psegsAUS m (shadow_of FB + k) (map C1 sbs).
  Proof.
    intros F FB RNG d s m c sv off k cl sbs (FP & MC & _ & _ & RL & RS).
    pose proof MC as (LA & LBL & errv & V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                      & SPC & MI & STK & AUX & RTC & SZ0 & SW & SHZV & GLOB & REST).
    exact (conj FP (conj MC (conj MI (conj GLOB (conj RL RS))))).
  Qed.

   
  Lemma arm_slot_rngA : forall F FB RNG (d : DS) s (m : mem) c off n k j,
    slot_okA off n k j -> fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (FB + off) n
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of FB + k) j.
  Proof.
    intros F FB RNG d s m c off n k j (O1 & O2 & O3 & O4 & O5 & O6) FP MI.
    destruct (fk_inzoneLK F FB RNG d s m c MI) as (Z2 & Z3).
    destruct FP as (_ & _ & _ & _ & (FK1 & FK2 & _) & _).
    unfold SAU_DS_LOC, SAU_DS_FKN in *.
    split.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FK1| lia| lia].
    - assert (ESH : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad x = shadow_of x).
      { intros x. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
          shadow_of, SHB. lia. }
      rewrite ESH in FK2.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen in FK2. rewrite Z.shiftr_div_pow2 in FK2 by lia.
      change (2 ^ 3) with 8 in FK2.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FK2| |].
      + rewrite !shadow_of_div. Z.div_mod_to_equations. lia.
      + rewrite !shadow_of_div. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
        Z.div_mod_to_equations. lia.
  Qed.

   
  Lemma arm_slot_numA : forall FB,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    AddrAUS.img_hi <= FB /\ FB + 1024 + 8 <= 2^47 /\ AddrAUS.img_hi <= shadow_of FB /\ shadow_of FB + 128 <= 2^64.
  Proof.
    intros FB BK. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in BK.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ BK) as (A1 & A2 & A3 & A4).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    rewrite shadow_of_div. abnums. unfold SHB. Z.div_mod_to_equations. lia.
  Qed.

   
  Lemma arm_slot_closeA : forall F FB RNG (d : DS) s (m : mem) c sv off k (cl : list cell) j,
    slot_okA off (Z.of_nat (cells_size cl)) k j ->
    arm_slotA F FB RNG d s m c sv off k cl (map (Z_to_bv 8) (firstn (Z.to_nat j) (skipn (Z.to_nat k) SAU_DS_SHPAT))) ->
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c
    /\ (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ dfkA FB m.
  Proof.
    intros F FB RNG d s m c sv off k cl j OK (FP & MC & DF & RS & RL & RSH).
    split; [exact FP|]. split; [exact MC|]. split; [exact DF|].
    pose proof OK as (O1 & O2 & O3 & O4 & O5 & O6).
    rewrite map_C1_Z_to_bvLK in RSH.
    replace (Z.of_nat (length (map (Z_to_bv 8) (firstn (Z.to_nat j) (skipn (Z.to_nat k) SAU_DS_SHPAT))))) with j in RS
      by (rewrite length_map, length_firstn, length_skipn, SAU_DS_SHPAT_len108; lia).
    exact (dfkA_join2A FB m off k cl j OK RS RL RSH).
  Qed.

   
  Lemma arm_slot_close1A : forall F FB RNG (d : DS) s (m : mem) c sv off k (cl : list cell),
    slot_okA off (Z.of_nat (cells_size cl)) k 1 ->
    arm_slotA F FB RNG d s m c sv off k cl [Z_to_bv 8 (nth (Z.to_nat k) SAU_DS_SHPAT 0)] ->
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c
    /\ (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ dfkA FB m.
  Proof.
    intros F FB RNG d s m c sv off k cl OK S.
    apply (arm_slot_closeA F FB RNG d s m c sv off k cl 1 OK).
    pose proof OK as (O1 & O2 & O3 & O4 & O5 & O6).
    rewrite (skipn_nth_consLK SAU_DS_SHPAT (Z.to_nat k) 0) by (rewrite SAU_DS_SHPAT_len108; lia).
    exact S.
  Qed.

   
  Lemma dfk_rest2A_munchA : forall FB off n k j (m m' : mem) W,
    dfk_rest2A FB off n k j m -> munch W m m' -> wmono psegsAUS m m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    slot_okA off n k j ->
    Forall (fun iv => (FB + off <= fst iv /\ snd iv <= FB + off + n)
                      \/ (shadow_of FB + k <= fst iv /\ snd iv <= shadow_of FB + k + j)) W ->
    dfk_rest2A FB off n k j m'.
  Proof.
    intros FB off n k j m m' W (HD & (b0 & RB0) & (b1 & RB1) & S0 & S1) MU WM BK OK FW.
    pose proof OK as (O1 & O2 & O3 & O4 & O5 & O6).
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in BK.
    pose proof (fk_bandsLK FB BK) as BD.
    unfold dfk_rest2A. unfold SAU_DS_LOC, SAU_DS_FKN in *.
    split; [| split; [| split; [| split]]].
    - eapply rw_cells_transport; [exact HD| exact MU| exact WM|].
      eapply disj_of_forallLK; [exact FW|]. intros [lo hi] P. cbn [fst snd cells_size csize] in *. lia.
    - exists b0. eapply rw_cells_transport; [exact RB0| exact MU| exact WM|].
      eapply disj_of_forallLK; [exact FW|]. intros [lo hi] P. cbn [fst snd cells_size csize] in *. lia.
    - exists b1. eapply rw_cells_transport; [exact RB1| exact MU| exact WM|].
      eapply disj_of_forallLK; [exact FW|]. intros [lo hi] P. cbn [fst snd cells_size csize] in *. lia.
    - eapply rw_cells_transport; [exact S0| exact MU| exact WM|].
      rewrite cells_size_mapC1LK, length_firstn, SAU_DS_SHPAT_len108.
      eapply disj_of_forallLK; [exact FW|]. intros [lo hi] P. cbn [fst snd] in *. lia.
    - eapply rw_cells_transport; [exact S1| exact MU| exact WM|].
      rewrite cells_size_mapC1LK, length_skipn, SAU_DS_SHPAT_len108.
      eapply disj_of_forallLK; [exact FW|]. intros [lo hi] P. cbn [fst snd] in *. lia.
  Qed.

   
   
   
   
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
        \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
        \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)
                        \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b))
                       /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.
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

   
  Definition slot_winA (FB lo hi : Z) : Prop :=
    (FB + SAU_DS_LOC <= lo /\ lo <= hi /\ hi <= FB + SAU_DS_FKN)
    \/ (shadow_of FB + 4 <= lo /\ lo <= hi /\ hi <= shadow_of FB + 108).

   
  Lemma slot_bandsA : forall FB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + 1024) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= FB /\ FB + 1024 <= ATOP
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS < shadow_of FB
    /\ shadow_of FB + 128 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= ATOP.
  Proof.
    intros FB BK. pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    rewrite shadow_of_div. abnums. unfold SHB. Z.div_mod_to_equations. lia.
  Qed.

   
  Lemma slot_blk_apartA : forall F FB RNG st LA LBL (m : mem) b lo hi,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L (arm_ctxA F FB)) RNG st
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa (arm_ctxA F FB) LA LBL) m ->
    In b (ac_lb (arm_ctxA F FB) ++ LA ++ LBL) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + 1024) -> slot_winA FB lo hi ->
    hi <= ab3_addr b \/ ab3_addr b + ab3_size b <= lo.
  Proof.
    intros F FB RNG st LA LBL m b lo hi HP IN BK WIN.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ _ HP IN) as (BB & _ & _).
    assert (FKIN : In (ds_fkblkA FB) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa (arm_ctxA F FB) LA LBL)).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_LBa_fk. unfold arm_ctxA, push_fkA. cbn [ac_fk]. left. reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_LBa_l _ _ _ _ IN) as BIN.
    destruct b as [[p A] n].
    assert (NE : ds_fkblkA FB <> to_ablock (p, A, n)).
    { unfold ds_fkblkA, to_ablock. intro E. inversion E. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_disjoint AI _ _ _ _ _ _ _ _ _ HP FKIN BIN NE) as DJ.
    unfold ds_fkblkA, to_ablock, ab3_addr, ab3_size in *. cbn [fst snd] in *.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in DJ.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in DJ.
    pose proof (slot_bandsA FB BK) as (B1 & B2 & B3 & B4 & B5 & B6).
    unfold slot_winA, SAU_DS_LOC, SAU_DS_FKN in WIN.
    abnums. lia.
  Qed.

   
  Lemma slot_V_apartA : forall F FB lo hi,
    actx_okA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + 1024) -> slot_winA FB lo hi ->
    (FB + 1024 <= V_A F \/ V_A F + SAU_V_SIZE <= FB) ->
    hi <= V_A F \/ V_A F + VSIZE <= lo.
  Proof.
    intros F FB lo hi AOK BK WIN K2.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & ATP & FAKE & FKA & VFK & _).
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as FBK.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FBK.
    pose proof (slot_bandsA FB BK) as (B1 & B2 & B3 & B4 & B5 & B6).
    unfold slot_winA, SAU_DS_LOC, SAU_DS_FKN in WIN. unfold V_A in *. unfold SAU_V_OFF, SAU_V_SIZE, VSIZE in *.
    abnums. lia.
  Qed.

   
  Lemma slot_stksh_apartA : forall F FB lo hi,
    actx_okA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + 1024) -> slot_winA FB lo hi ->
    hi <= shadow_of (ac_sp F - ARM_STACK_A)
    \/ shadow_of (ac_sp F - ARM_STACK_A) + Z.of_nat (nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A) <= lo.
  Proof.
    intros F FB lo hi AOK BK WIN.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & _).
    pose proof (slot_bandsA FB BK) as (B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold slot_winA, SAU_DS_LOC, SAU_DS_FKN in WIN.
    unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    unfold ARM_STACK_A in *.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    rewrite !shadow_of_div in *. abnums. unfold SHB in *.
    Z.div_mod_to_equations. lia.
  Qed.

  

  Lemma slot_storeA : forall F FB RNG (d : DS) s (m m1 : mem) c sv (lo0 mid0 : list byte) lo hi,
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    FB mod 64 = 0 -> length sv = 13%nat ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dframeA F FB lo0 mid0 sv m ->
    rw_cells psegsAUS m FB [C8 (wz SAU_DS_MAGIC); C8 (wz SAU_DS_DESC); C8 (wz SAU_DSL_STEP)] ->
    slot_winA FB lo hi ->
    munch [(lo, hi)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m1 c /\ dframeA F FB lo0 mid0 sv m1
    /\ rw_cells psegsAUS m1 FB [C8 (wz SAU_DS_MAGIC); C8 (wz SAU_DS_DESC); C8 (wz SAU_DSL_STEP)]
    /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m1.
  Proof.
    intros F FB RNG d s m m1 c sv lo0 mid0 lo hi AOK ESP BK0 F64 LSV MC DF HD WIN MU WM MI1.
    pose proof BK0 as BK.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in BK.
    pose proof (slot_bandsA FB BK) as (B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (fk_bandsLK FB BK) as BD.
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC)
      as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN & ERRV & SYS & SB & GZ).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & _).
    assert (WIN' := WIN). unfold slot_winA, SAU_DS_LOC, SAU_DS_FKN in WIN'.
     
    assert (LOI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= lo) by lia.
    assert (HIS : hi <= ac_lo F) by (unfold ARM_STACK_A in *; lia).
    assert (ES1 : ac_lo F <= ac_s1 F) by (unfold ARM_STACK_A, SAU_DS_FRAME in *; lia).
     
    assert (WARM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmLA (arm_ctxA F FB) FB [(lo, hi)] []).
    { destruct WIN as [W1|W1].
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmLA_cons_loc; [lia| lia|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmLA_nil.
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmLA_cons_locsh;
          [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.A_FK_LSH_LO; lia
          | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.A_FK_LSH_HI; lia|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmLA_nil. }
    assert (SCRIV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.scr_ivsA LA []).
    { intros iv H. destruct H. }
    assert (DS1 : disjoint_from [(lo, hi)] (ac_s1 F) 224) by (apply disj1LK; right; lia).
    assert (DFB : disjoint_from [(lo, hi)] FB 24) by (apply disj1LK; lia).
    assert (ST1 : stk psegsAUS m1 (ac_lo F) (ac_sp F)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.stk_munchA; [exact STK| exact MU| exact WM|].
      apply disj1LK. right. lia. }
    assert (RS1 : RSTDOUT + 232 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI
                  /\ RSTDOUT_BUF + 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI.
      split; first [lia | (intro X; vm_compute in X; discriminate X)]. }
    assert (SO1 : stdout_file m1 (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.stdout_file_munchA; [exact SO| exact MU| |];
        apply disj1LK; left; lia. }
    assert (SZ1 : stk_shz0 psegsAUS m1 (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.shz0_munchA; [exact SZS0| exact MU|].
      apply disj1LK. destruct (slot_stksh_apartA F FB lo hi AOK BK WIN) as [X|X]; [right; exact X| left; exact X]. }
    assert (SCR1 : scratch_okA m1 d LA).
    { destruct SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                       & C1 & C2 & C3 & C4 & K1 & K2 & K3).
      assert (INB : forall b, In b LA -> In b (ac_lb (arm_ctxA F FB) ++ LA ++ LBL))
        by (intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb).
      assert (IN1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; auto 10).
      pose proof (slot_blk_apartA F FB RNG (psa_m s) LA LBL m _ lo hi HP (INB _ IN1) BK WIN) as P1.
      lazymatch type of ELA with _ = _ ++ [(_, _, ?s4); (_, _, ?s3); (_, _, ?s2); _] =>
        assert (IN2 : In (p2, A2, s2) LA) by (rewrite ELA; apply in_or_app; right; cbn; auto 10);
        assert (IN3 : In (p3, A3, s3) LA) by (rewrite ELA; apply in_or_app; right; cbn; auto 10)
      end.
      pose proof (slot_blk_apartA F FB RNG (psa_m s) LA LBL m _ lo hi HP (INB _ IN2) BK WIN) as P2.
      pose proof (slot_blk_apartA F FB RNG (psa_m s) LA LBL m _ lo hi HP (INB _ IN3) BK WIN) as P3.
      unfold ab3_addr, ab3_size in P1, P2, P3. cbn [fst snd] in P1, P2, P3.
      assert (IMS : AddrAUS.d_sc_in + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI
                    /\ AddrAUS.d_sc_out + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI
                    /\ AddrAUS.d_sc_dict + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI
                    /\ AddrAUS.d_sc_win + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI.
        repeat split; first [lia | (intro X; vm_compute in X; discriminate X)]. }
      split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3.
      split; [exact ELA|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact C1| exact MU|];
              cbn [cells_size csize]; apply disj1LK; left; lia|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact C2| exact MU|];
              cbn [cells_size csize]; apply disj1LK; left; lia|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact C3| exact MU|];
              cbn [cells_size csize]; apply disj1LK; left; lia|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact C4| exact MU|];
              cbn [cells_size csize]; apply disj1LK; left; lia|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact K1| exact MU|];
              cszLK; apply disj1LK; lia|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact K2| exact MU|];
              cszLK; apply disj1LK; lia|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact K3| exact MU|].
      cszLK; apply disj1LK; lia. }
    assert (V1 : VAT psegsAUS m1 (V_A F) c).
    { destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA librep hp AI F FB RNG d s m c LA LBL errv AOK MO)
        as (_ & K2).
      unfold VAT in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact V| exact MU|].
      rewrite vcells_size. apply disj1LK.
      destruct (slot_V_apartA F FB lo hi AOK BK WIN K2) as [X|X]; [right; exact X| left; exact X]. }
    assert (OUT : forall x, 0 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI -> outside [(lo, hi)] x).
    { intros x Hx. cbn. first [split; [lia| exact I] | lia]. }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_close_loc_imgSA librep hp AI LR_FRAME LR_VM GS_FRAME
                ACI_FILE ACI_BUF F FB RNG d d s s m m1 [(lo, hi)] [] c c LA LBL errv lo0 mid0 sv
                AOK BK0 F64 MO LSV DF HD MU WM WARM SCRIV DS1 DFB MI1 ST1 SO1 eq_refl SZ1 SCR1 V1 REL WF eq_refl eq_refl
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl OUT GZ) as (MC1 & DF1 & HD1 & PR1).
    exact (conj MC1 (conj DF1 (conj HD1 PR1))).
  Qed.

   
  Lemma arm_slot_shA : forall F FB RNG (d : DS) s (m m1 : mem) c sv off k (cl : list cell) (sbs sbs' : list (bv 8)),
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    FB mod 64 = 0 -> length sv = 13%nat ->
    slot_okA off (Z.of_nat (cells_size cl)) k (Z.of_nat (length sbs)) ->
    arm_slotA F FB RNG d s m c sv off k cl sbs ->
    munch [(shadow_of FB + k, shadow_of FB + k + Z.of_nat (length sbs))] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
    rw_cells psegsAUS m1 (shadow_of FB + k) (map C1 sbs') -> length sbs' = length sbs ->
    arm_slotA F FB RNG d s m1 c sv off k cl sbs' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m1.
  Proof.
    intros F FB RNG d s m m1 c sv off k cl sbs sbs' AOK ESP BK F64 LSV OK (FP & MC & (lo0 & mid0 & DF) & RS & RL & RSH)
           MU WM MI1 RSH1 LEN.
    pose proof OK as (O1 & O2 & O3 & O4 & O5 & O6).
    pose proof RS as (HD & _).
    pose proof BK as BK1.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in BK1.
    pose proof (fk_bandsLK FB BK1) as BD.
    destruct (slot_storeA F FB RNG d s m m1 c sv lo0 mid0 (shadow_of FB + k) (shadow_of FB + k + Z.of_nat (length sbs))
                AOK ESP BK F64 LSV MC DF HD ltac:(unfold slot_winA; right; unfold SAU_DS_LOC, SAU_DS_FKN in *; lia) MU WM MI1)
      as (MC1 & DF1 & _ & PR1).
    split; [| exact PR1].
    unfold arm_slotA. split; [exact FP|]. split; [exact MC1|]. split; [exists lo0, mid0; exact DF1|].
    rewrite LEN.
    split; [| split; [| exact RSH1]].
    - eapply dfk_rest2A_munchA; [exact RS| exact MU| exact WM| exact BK| exact OK|].
      constructor; [| constructor]. cbn [fst snd]. right. lia.
    - eapply rw_cells_transport; [exact RL| exact MU| exact WM|].
      apply disj1LK. unfold SAU_DS_LOC, SAU_DS_FKN in *. lia.
  Qed.

   
  Lemma arm_slot_locA : forall F FB RNG (d : DS) s (m m1 : mem) c sv off k (cl cl' : list cell) (sbs : list (bv 8)),
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    FB mod 64 = 0 -> length sv = 13%nat ->
    slot_okA off (Z.of_nat (cells_size cl)) k (Z.of_nat (length sbs)) ->
    arm_slotA F FB RNG d s m c sv off k cl sbs ->
    munch [(FB + off, FB + off + Z.of_nat (cells_size cl))] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
    rw_cells psegsAUS m1 (FB + off) cl' -> cells_size cl' = cells_size cl ->
    arm_slotA F FB RNG d s m1 c sv off k cl' sbs /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m1.
  Proof.
    intros F FB RNG d s m m1 c sv off k cl cl' sbs AOK ESP BK F64 LSV OK (FP & MC & (lo0 & mid0 & DF) & RS & RL & RSH)
           MU WM MI1 RL1 SZ.
    pose proof OK as (O1 & O2 & O3 & O4 & O5 & O6).
    pose proof RS as (HD & _).
    pose proof BK as BK1.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in BK1.
    pose proof (fk_bandsLK FB BK1) as BD.
    destruct (slot_storeA F FB RNG d s m m1 c sv lo0 mid0 (FB + off) (FB + off + Z.of_nat (cells_size cl))
                AOK ESP BK F64 LSV MC DF HD ltac:(unfold slot_winA; left; unfold SAU_DS_LOC, SAU_DS_FKN in *; lia) MU WM MI1)
      as (MC1 & DF1 & _ & PR1).
    split; [| exact PR1].
    unfold arm_slotA. split; [exact FP|]. split; [exact MC1|]. split; [exists lo0, mid0; exact DF1|].
    rewrite SZ.
    split; [| split; [exact RL1|]].
    - eapply dfk_rest2A_munchA; [exact RS| exact MU| exact WM| exact BK| exact OK|].
      constructor; [| constructor]. cbn [fst snd]. left. lia.
    - eapply rw_cells_transport; [exact RSH| exact MU| exact WM|].
      rewrite cells_size_mapC1bLK. apply disj1LK. unfold SAU_DS_LOC, SAU_DS_FKN in *. lia.
  Qed.
End ArmLocalKitSA.
