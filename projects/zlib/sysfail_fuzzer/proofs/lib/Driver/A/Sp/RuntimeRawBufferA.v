(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA DslZlibDS GzBoundS GzCloseM HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require kill_stmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA A_hsiteS RuntimeInsertionA LibRepA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
Lemma in_firstn_monoRA : forall {T} k k' (l : list T) x, (k <= k')%nat -> In x (firstn k l) -> In x (firstn k' l).
Proof.
  intros T k. induction k as [|k IH]; intros k' l x Hk H; [cbn in H; contradiction|].
  destruct k' as [|k']; [lia|]. destruct l as [|y l]; cbn in H |- *; [contradiction|].
  destruct H as [H|H]; [left; exact H| right; apply (IH k' l x); [lia| exact H]].
Qed.

Lemma pay_in_libRA : forall (LA : list ablk3) x, In x (A_hsiteS.pay_arenaA LA) -> In x (A_minvA.lib_arenaA LA).
Proof.
  intros LA x H. unfold A_hsiteS.pay_arenaA, A_minvA.lib_arenaA in *.
  apply (in_firstn_monoRA (length LA - 4) (length LA - 3) LA x); [lia| exact H].
Qed.

Lemma lib_arena_consRA : forall (x : ablk3) LA0 y, In y (A_minvA.lib_arenaA LA0) -> In y (A_minvA.lib_arenaA (x :: LA0)).
Proof.
  intros x LA0 y H. unfold A_minvA.lib_arenaA in *. cbn [length].
  destruct (Nat.le_gt_cases 3 (length LA0)) as [L|L].
  - replace (S (length LA0) - 3)%nat with (S (length LA0 - 3)) by lia. cbn [firstn In]. right. exact H.
  - replace (length LA0 - 3)%nat with 0%nat in H by lia. cbn in H. contradiction.
Qed.

Lemma length_to_bytesRA : forall bs, length (to_bytes bs) = length bs.
Proof. intros bs. unfold to_bytes. induction bs as [|x l IH]; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma nthN_set_nthN_sameOrRA : forall {T} (l : list T) i (a d0 : T),
  nthN i (set_nthN i l a) d0 = a \/ nthN i (set_nthN i l a) d0 = d0.
Proof.
  intros T l i a d0. rewrite nthN_nth, set_nthN_set_nth.
  destruct (Nat.lt_ge_cases (N.to_nat i) (length l)) as [L|L].
  - left. apply nth_set_nth_same. exact L.
  - right. apply nth_overflow. rewrite length_set_nth. exact L.
Qed.

Lemma nthN_set_nthN_otherRA : forall {T} (l : list T) i j (a d0 : T), j <> i -> nthN j (set_nthN i l a) d0 = nthN j l d0.
Proof. intros T l i j a d0 NE. rewrite !nthN_nth, set_nthN_set_nth. apply nth_set_nth_other. lia. Qed.

Lemma d_arena_hclrRA : forall i (d : DS),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena (hclr i d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d.
Proof. intros i d. destruct d; reflexivity. Qed.
Lemma d_h_hclrRA : forall i (d : DS), d_h (hclr i d) = set_nthN i (d_h d) h_empty.
Proof. intros i d. destruct d; reflexivity. Qed.
Lemma d_t_hclrRA : forall i (d : DS),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t (hclr i d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d.
Proof. intros i d. destruct d; reflexivity. Qed.
Lemma d_blocks_hclrRA : forall i (d : DS),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks (hclr i d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d.
Proof. intros i d. destruct d; reflexivity. Qed.

Section HinsRawPendA.
  Context {rc : runConstT}.
  Variable kit : mem -> Prop.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable GZCLOSE_STACK_SA : Z.
  Variable RESV : list (Z * Z).

  

  Definition keep_viewA (bs : list Z) (pv : Z) (m : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) : Prop :=
    exists (p : aptrA) (A n : Z) (LA0 : list ablk3) (b : DS),
      LA = (p, A, n) :: LA0
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d = (p, n) :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena b
      /\ d_h d = d_h b
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t b
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks b
      /\ librep m b ps LA0 LBL
      /\ In (p, A, n) (A_hsiteS.pay_arenaA LA) /\ pv = A + 16 /\ 16 + zlength bs <= n
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at psegsAS m pv (to_bytes bs)
      /\ (forall a, pv <= a < pv + zlength bs -> ~ (A_DSLC_LO <= a < A_DSLC_HI)
            /\ ~ (exists b0, In b0 (A_minvA.lib_arenaA LA0) /\ ab3_addr b0 <= a < ab3_addr b0 + ab3_size b0))
      /\ (forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> pv).

  

  Definition KILL_VIEW_A : Prop :=
    forall bs pv F d i victim, RuntimeInsertionA.kill_at kit zkill_def zkill_inf zkill_gz hp AI GZCLOSE_STACK_SA RESV (keep_viewA bs pv) victim F i d.

   
  Lemma keep_viewA_librep : LibRepA.lib_lawsA librep hp ->
    forall bs pv m d ps LA LBL, keep_viewA bs pv m d ps LA LBL -> librep m d ps LA LBL.
  Proof.
    intros LL bs pv m d ps LA LBL H. unfold keep_viewA in H.
    destruct H as (p & A & n & LA0 & b & HLA & Har & Hh & Ht & Hbl & Hlib & _).
    destruct LL as [Lfr Lfrs Lvm Lar Lcl Lbeg Lemp Lsta Lfa Lby Lki Lhn Lhs Lhz Lzs].
    subst LA. exact (Lar m d ps LA0 LBL b p A n Har Hh Ht Hbl Hlib).
  Qed.

   
  Theorem keep_viewA_pend_laws : LibRepA.lib_lawsA librep hp -> LibRepA.lr_file_stmtA librep -> KILL_VIEW_A ->
    forall (kind : Z) (o : zobj) (bs : list Z) (pv n : Z),
      (kind = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_RAW /\ o = ZO_raw bs)
      \/ (kind = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_ZBUF /\ o = ZO_zbuf bs) ->
      0 < pv < 2^64 -> n = zlength bs ->
      RuntimeInsertionA.pend_lawsA kit zkill_def zkill_inf zkill_gz librep hp AI GZCLOSE_STACK_SA RESV (keep_viewA bs pv) kind o pv n.
  Proof.
    intros LL LRF KV kind o bs pv nn Hko Hpv Hnn. subst nn.
    destruct LL as [Lfr Lfrs Lvm Lar Lcl Lbeg Lemp Lsta Lfa Lby Lki Lhn Lhs Lhz Lzs].
    constructor.
    -   exact Hpv.
    -  
      intros m m' d ps LA LBL H KEEP Hab. unfold keep_viewA in H |- *.
      destruct H as (p & A & n & LA0 & b & HLA & Har & Hh & Ht & Hbl & Hlib & Hpay & Hpv' & Hn & Hby & Hap & Hdi).
      subst LA. exists p, A, n, LA0, b.
      assert (Hab0 : A_minvA.arena_blocks_ofA b LA0).
      { unfold A_minvA.arena_blocks_ofA in *. rewrite Har in Hab.
        apply (f_equal (@tl aptrA)) in Hab. cbn [tl map] in Hab. exact Hab. }
      split; [reflexivity|]. split; [exact Har|]. split; [exact Hh|]. split; [exact Ht|]. split; [exact Hbl|].
      split.
      { apply (Lfr m m' b ps LA0 LBL Hlib); [|exact Hab0].
        intros a Ha Hin. apply KEEP; [exact Ha|].
        destruct Hin as [H1|[H1|[H1|H1]]].
        - left. exact H1.
        - right. left. destruct H1 as (b0 & Hb0 & Hr). exists b0. split; [apply lib_arena_consRA; exact Hb0| exact Hr].
        - right. right. left. exact H1.
        - right. right. right. destruct H1 as (a' & Ha' & Esh). exists a'. split; [|exact Esh].
          destruct Ha' as [H2|H2]; [left; exact H2|].
          right. destruct H2 as (b0 & Hb0 & Hr). exists b0. split; [apply lib_arena_consRA; exact Hb0| exact Hr]. }
      split; [exact Hpay|]. split; [exact Hpv'|]. split; [exact Hn|].
      split.
      { pose proof (length_to_bytesRA bs) as Hlen. unfold zlength in Hn.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at in Hby |- *.
        destruct Hby as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|].
        intros k Hk. rewrite <- (B2 k Hk).
        assert (RG : exists b0, In b0 (A_minvA.lib_arenaA ((p, A, n) :: LA0))
                       /\ ab3_addr b0 <= pv + Z.of_nat k < ab3_addr b0 + ab3_size b0).
        { exists (p, A, n). split; [apply pay_in_libRA; exact Hpay|]. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
        destruct (KEEP (pv + Z.of_nat k) ltac:(lia) (or_intror (or_introl RG))) as [E _].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd. rewrite E. reflexivity. }
      split; [exact Hap|]. exact Hdi.
    -  
      intros m d d' ps LA LBL H E1 E2 E3 E4. unfold keep_viewA in H |- *.
      destruct H as (p & A & n & LA0 & b & HLA & Har & Hh & Ht & Hbl & Hrest).
      exists p, A, n, LA0, b. rewrite E1, E2, E3, E4.
      exact (conj HLA (conj Har (conj Hh (conj Ht (conj Hbl Hrest))))).
    -  
      intros m d ps LA LBL e H He. unfold keep_viewA in H.
      destruct H as (p & A & n & LA0 & b & HLA & Har & Hh & Ht & Hbl & Hlib & _).
      rewrite Hh in He. exact (Lki m b ps LA0 LBL e Hlib He).
    -  
      intros m d ps LA LBL i o0 H Hi Ho Hk. unfold keep_viewA in H.
      destruct H as (p & A & n & LA0 & b & HLA & Har & Hh & Ht & Hbl & Hlib & _).
      rewrite Hh in Ho. destruct (Lzs m b ps LA0 LBL i o0 Hlib Hi Ho Hk) as (p1 & A1 & t1 & Hin & R1 & R2).
      exists p1, A1, t1. subst LA. split; [apply lib_arena_consRA; exact Hin| split; [exact R1| exact R2]].
    -  
      intros m d ps LA LBL i H Hpl. unfold keep_viewA in H |- *.
      destruct H as (p & A & n & LA0 & b & HLA & Har & Hh & Ht & Hbl & Hlib & Hpay & Hpv' & Hn & Hby & Hap & Hdi).
      exists p, A, n, LA0, (hclr i b).
      split; [exact HLA|].
      split; [rewrite !d_arena_hclrRA; exact Har|].
      split; [rewrite !d_h_hclrRA, Hh; reflexivity|].
      split; [rewrite !d_t_hclrRA; exact Ht|].
      split; [rewrite !d_blocks_hclrRA; exact Hbl|].
      split; [apply Lcl; [exact Hlib| rewrite <- Hh; exact Hpl]|].
      split; [exact Hpay|]. split; [exact Hpv'|]. split; [exact Hn|]. split; [exact Hby|]. split; [exact Hap|].
      intros j Hj Hne. rewrite d_h_hclrRA in Hne.
      destruct (N.eq_dec j i) as [->|NE].
      + exfalso. apply Hne. destruct (nthN_set_nthN_sameOrRA (d_h d) i h_empty h_empty) as [E|E]; rewrite E; reflexivity.
      + rewrite (nthN_set_nthN_otherRA (d_h d) i j h_empty h_empty NE) in Hne.
        rewrite (nthN_set_nthN_otherRA ps i j 0 0 NE). exact (Hdi j Hj Hne).
    -   exact (KV bs pv).
    -  
      intros m d ps LA LBL i H Hi Hem. unfold keep_viewA in H.
      destruct H as (p & A & n & LA0 & b & HLA & Har & Hh & Ht & Hbl & Hlib & Hpay & Hpv' & Hn & Hby & Hap & Hdi).
      assert (Hd : librep m d ps LA LBL) by (subst LA; exact (Lar m d ps LA0 LBL b p A n Har Hh Ht Hbl Hlib)).
      exact (LRF m d ps LA LBL i kind o bs pv Hd Hi Hem Hko Hpv Hby
               (ex_intro _ p (ex_intro _ A (ex_intro _ n (conj Hpay (conj Hpv' Hn)))))
               (fun j Hj _ Hne => Hdi j Hj Hne)
               m b ps LA0 LBL (p, A, n) Hlib (eq_sym Ht) HLA Hap).
  Qed.

   
  Corollary keep_viewA_pend_laws_kind : LibRepA.lib_lawsA librep hp -> LibRepA.lr_file_stmtA librep -> KILL_VIEW_A ->
    forall (kind : Z) (bs : list Z) (pv n : Z),
      (kind = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_RAW \/ kind = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_ZBUF) ->
      0 < pv < 2^64 -> n = zlength bs ->
      RuntimeInsertionA.pend_lawsA kit zkill_def zkill_inf zkill_gz librep hp AI GZCLOSE_STACK_SA RESV (keep_viewA bs pv)
        kind (DslZlibS.obj_of_kind kind bs) pv n.
  Proof.
    intros LL LRF KV kind bs pv n Hk Hpv Hn. apply keep_viewA_pend_laws; [exact LL| exact LRF| exact KV| | exact Hpv| exact Hn].
    destruct Hk as [-> | ->]; [left| right]; split; try reflexivity; unfold DslZlibS.obj_of_kind; reflexivity.
  Qed.
End HinsRawPendA.
