(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAUx.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP A_hsiteS.




Lemma Forall_set_nthA {A} (P : A -> Prop) : forall (l : list A) i v, Forall P l -> P v -> Forall P (set_nth i l v).
Proof. induction l as [|x l IH]; intros [|i] v Hl Hv; cbn; [constructor| constructor| |]; inversion Hl; subst; constructor; auto. Qed.

Lemma map_set_nthA : forall {A B} (f : A -> B) (l : list A) i v, map f (set_nth i l v) = set_nth i (map f l) (f v).
Proof. induction l as [|x l IH]; intros [|i] v; cbn; try reflexivity. rewrite IH. reflexivity. Qed.
Lemma set_nth_set_nthA : forall {A} (l : list A) i a b, set_nth i (set_nth i l a) b = set_nth i l b.
Proof. induction l as [|x l IH]; intros [|i] a b; cbn; try reflexivity. rewrite IH. reflexivity. Qed.
Lemma set_nth_nth_errorA : forall {A} (l : list A) i a, nth_error l i = Some a -> set_nth i l a = l.
Proof.
  induction l as [|x l IH]; intros [|i] a H; cbn in H |- *; try discriminate;
    [inversion H; reflexivity| rewrite (IH i a H); reflexivity].
Qed.

Lemma vm_wf_set_hA : forall (d : DS) hs, vm_wf d -> length hs = 16%nat ->
  Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> vm_wf (sd_h d hs).
Proof. intros d hs W L F. destruct W; constructor; cbn; auto. Qed.
Lemma vm_wf_hclrA : forall (d : DS) i, vm_wf d -> vm_wf (hclr i d).
Proof.
  intros d i W. unfold hclr. apply vm_wf_set_hA; [exact W| |].
  - rewrite length_set_nthN. exact (vw_h_len _ W).
  - rewrite set_nthN_set_nth. apply Forall_set_nthA; [exact (vw_h _ W)| cbn; lia].
Qed.
Lemma dinv_clear_slotA : forall (d : DS) slot, dinv d -> dinv (hclr slot d).
Proof.
  intros d slot [W L A H00 HBY HID]. constructor; cbn; auto.
  - apply vm_wf_hclrA. exact W.
  - unfold hclr. cbn. rewrite set_nthN_set_nth. apply Forall_set_nthA; [exact H00| reflexivity].
  - unfold hclr. cbn. rewrite set_nthN_set_nth. apply Forall_set_nthA; [exact HBY| apply hbytes_ok_empty].
Qed.

Lemma dinv_blocksA : forall (d : DS) bl, dinv d -> ids_ok bl (d_alloc_n d) -> dinv (sd_blocks d bl).
Proof. intros d bl [W L A H0 B I] IO. constructor; cbn; try assumption. destruct W; constructor; cbn; assumption. Qed.

Lemma d_blocks_hclrA : forall i (d : DS), d_blocks (hclr i d) = d_blocks d.
Proof. intros i []. reflexivity. Qed.
Lemma d_arena_hclrA : forall i (d : DS), d_arena (hclr i d) = d_arena d.
Proof. intros i []. reflexivity. Qed.

Lemma bremsA_incl : forall F (bl : list (N * (aptrA * Z))), incl (bremsA F bl) bl.
Proof.
  induction F as [|b F IH]; intros bl; cbn [bremsA]; [apply incl_refl|].
  eapply incl_tran; [apply IH|]. rewrite LibRepAP.bremA_remove. clear.
  induction bl as [|[b' pq] bl IH]; cbn; [apply incl_refl|].
  destruct (b' =? b)%N; [apply incl_tl, incl_refl|].
  intros x [<-|Hx]; [left; reflexivity| right; apply IH; exact Hx].
Qed.

Lemma ids_ok_bremsA : forall F (bl : list (N * (aptrA * Z))) n, ids_ok bl n -> ids_ok (bremsA F bl) n.
Proof.
  induction F as [|b F IH]; intros bl n [Fa Nd]; cbn [bremsA]; [split; assumption|].
  apply IH. split.
  - apply Forall_forall. intros x Hx. rewrite Forall_forall in Fa. apply Fa.
    rewrite LibRepAP.bremA_remove in Hx. apply (bremsA_incl [b] bl). cbn [bremsA]. rewrite LibRepAP.bremA_remove. exact Hx.
  - apply LibRepAP.NoDup_bremA. exact Nd.
Qed.

Lemma vm_rel_sd_blocksA : forall hp P C (d : DS) X c, vm_rel hp P C d c -> vm_rel hp P C (sd_blocks d X) c.
Proof. intros hp P C [] X c H. exact H. Qed.
Lemma vm_wf_sd_blocksA : forall (d : DS) X, vm_wf d -> vm_wf (sd_blocks d X).
Proof. intros [] X W. destruct W; constructor; assumption. Qed.

Lemma dinv_killA : forall (d : DS) i F, dinv d -> dinv (sd_blocks (hclr i d) (bremsA F (d_blocks (hclr i d)))).
Proof.
  intros d i F DI. pose proof (dinv_clear_slotA d i DI) as DI'.
  apply dinv_blocksA; [exact DI'|]. apply ids_ok_bremsA. exact (di_ids _ DI').
Qed.

Lemma kill_frameA : forall (d : DS) F, kill_frame d (sd_blocks d (bremsA F (d_blocks d))).
Proof.
  intros d F. constructor.
  - destruct d; reflexivity.
  - destruct d; cbn. apply bremsA_incl.
Qed.

Lemma nodup_flat_map_nthA : forall {A B} (f : A -> list B) (l : list A) i a0, (i < length l)%nat ->
  List.NoDup (flat_map f l) -> List.NoDup (f (nth i l a0)).
Proof.
  intros A B f. induction l as [|x l IH]; intros [|i] a0 Hi ND; cbn in *; try lia.
  - exact (NoDup_app_remove_r _ _ ND).
  - apply IH; [lia|]. exact (NoDup_app_remove_l _ _ ND).
Qed.

Lemma pws_slot0A : forall hp P C (d : DS) c i pv,
  vm_rel hp P C (hclr i d) c -> (forall w, hp None w -> w = 0) -> (N.to_nat i < length (d_h d))%nat ->
  set_nth (N.to_nat i) (set_nthN i (pws c) pv) 0 = pws c.
Proof.
  intros hp P C d c i pv REL HN Hi.
  assert (HSR : hs_rel hp (d_h (hclr i d)) (mv_h c)).
  { pose proof REL as R'. unfold vm_rel in R'.
    repeat match type of R' with
           | hs_rel _ _ _ /\ _ => exact (proj1 R')
           | _ /\ _ => apply proj2 in R'
           end. }
  assert (DH : forall (d0 : DS) X, d_h (sd_h d0 X) = X) by (intros [] X; reflexivity).
  assert (LH : (N.to_nat i < length (d_h (hclr i d)))%nat).
  { unfold hclr. rewrite DH, length_set_nthN. exact Hi. }
  pose proof (hs_rel_nth hp _ _ (N.to_nat i) h_empty (0, 0, 0) HSR LH) as HR.
  assert (EH : nth (N.to_nat i) (d_h (hclr i d)) h_empty = h_empty).
  { unfold hclr. rewrite DH, set_nthN_set_nth. apply nth_set_nth_same. exact Hi. }
  rewrite EH in HR.
  assert (LC : (N.to_nat i < length (mv_h c))%nat) by (rewrite <- (hs_rel_length hp _ _ HSR); exact LH).
  assert (WZ : nth_error (pws c) (N.to_nat i) = Some 0).
  { unfold pws. rewrite nth_error_map.
    destruct (nth_error (mv_h c) (N.to_nat i)) as [[[k p] n]|] eqn:E.
    - cbn. f_equal. rewrite (nth_error_nth (mv_h c) (N.to_nat i) (0, 0, 0) E) in HR.
      cbn in HR. destruct HR as (_ & HP0 & _). exact (HN p HP0).
    - apply nth_error_None in E. lia. }
  rewrite set_nthN_set_nth, set_nth_set_nthA. apply set_nth_nth_errorA. exact WZ.
Qed.

Lemma lremA_incl : forall b bl LBL x, In x (lremA b bl LBL) -> In x LBL.
Proof.
  intros b. induction bl as [|[b' pq] bl IH]; intros [|blk LBL] x H; cbn in H; try exact H.
  destruct (b' =? b)%N; [right; exact H|].
  destruct H as [<-|H]; [left; reflexivity| right; exact (IH LBL x H)].
Qed.

  Lemma wr_at_keepA : forall m m' A n, Mem.wr_at psegsAUS m A n ->
    (forall x, A <= x < A + n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS m m' x) ->
    Mem.wr_at psegsAUS m' A n.
  Proof.
    intros m m' A n (H0 & H1 & H) K. split; [exact H0|]. split; [exact H1|]. intros i Hi.
    apply (proj2 (K (A + i) ltac:(lia))). apply H. exact Hi.
  Qed.

  Lemma shad_shadow_of : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad x = shadow_of x.
  Proof.
    intros x. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
      shadow_of, SHB. lia.
  Qed.

  Lemma cb_keepA : forall m m' A (k : nat) bs, rw_cells psegsAUS m A [CB k bs] ->
    (forall x, A <= x < A + Z.of_nat k -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS m m' x) ->
    rw_cells psegsAUS m' A [CB k bs].
  Proof.
    intros m m' A k bs RC K. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
    intros x Hx. apply K. cbn [cells_size csize] in Hx. rewrite Nat.add_0_r in Hx. exact Hx.
  Qed.

Lemma wview_agreeA : forall (m m' : mem) a, m' a = m a -> wview psegsAUS m' a = wview psegsAUS m a.
Proof. intros m m' a E. unfold wview. rewrite E. reflexivity. Qed.

Lemma rw_cells_agreeA : forall (m m' : mem) A cs, rw_cells psegsAUS m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (Mem.wa a) = m (Mem.wa a)) -> rw_cells psegsAUS m' A cs.
Proof.
  intros m m' A cs [[Hwf (H0 & H1 & HB)] HW] EQ. pose proof (cells_bytes_length cs Hwf) as CL.
  split; [split; [exact Hwf|]|].
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd.
    rewrite EQ by (rewrite CL in Hi; lia). reflexivity.
  - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    rewrite (wview_agreeA m m' (Mem.wa (A + i))) by (apply EQ; lia). apply WW. exact Hi.
Qed.

Lemma nodup_app_apartK : forall {T} (l1 l2 : list T) x y, List.NoDup (l1 ++ l2) -> In x l1 -> In y l2 -> x <> y.
Proof.
  intros T l1. induction l1 as [|h t IH]; intros l2 x y ND Hx Hy; [destruct Hx|].
  inversion ND as [|h' t' NI ND']; subst. destruct Hx as [<-|Hx].
  - intros <-. apply NI. apply in_or_app. right. exact Hy.
  - exact (IH l2 x y ND' Hx Hy).
Qed.

Lemma nth_set_nth_P : forall {A} (P : A -> Prop) (l : list A) i j v d,
  ~ P v -> P (nth j (set_nth i l v) d) -> P (nth j l d).
Proof.
  intros A P. induction l as [|x l IH]; intros [|i] [|j] v d NV H; cbn in *; try assumption;
    try (exfalso; exact (NV H)).
  eapply IH; eassumption.
Qed.

Lemma lremsA_incl : forall FF (bl : list (N * (aptrA * Z))) (LBL : list ablk3) x, In x (lremsA FF bl LBL) -> In x LBL.
Proof.
  induction FF as [|b F' IH]; intros bl L y Hy; cbn [lremsA] in Hy; [exact Hy|].
  exact (lremA_incl b bl L y (IH _ _ _ Hy)).
Qed.

Section K47.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).

  Lemma minvo_hclrA : forall F RNG i pv (d : DS) s m c LA LBL,
    MemInvKcA librep hp AI F RNG i pv d s m c LA LBL ->
    exists errv, MemInvAo (fun _ _ _ _ _ => True) hp AI F RNG (hclr i d) s m c LA LBL errv
      /\ librep m d (set_nthN i (pws c) pv) LA LBL.
  Proof.
    intros F RNG i pv d s m c LA LBL
      (errv & V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
       & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN & ERRV & SYS & SBUF & GZ).
    exists errv. split; [| exact LR].
    pose proof (vm_wf_hclrA d i WF) as WFh.
    assert (GZh : forall j g, (j < 16)%N -> h_p (nthN j (d_h (hclr i d)) h_empty) = Some (ZO_gz g) ->
                    GzBoundS.gz_runU (d_steps (hclr i d)) g).
    { assert (EH : d_h (hclr i d) = set_nthN i (d_h d) h_empty) by (destruct d; reflexivity).
      assert (ES : d_steps (hclr i d) = d_steps d) by (destruct d; reflexivity).
      intros j g Hj Hg. rewrite ES. apply (GZ j g Hj). rewrite EH, nthN_nth, set_nthN_set_nth in Hg.
      rewrite nthN_nth. revert Hg.
      apply (nth_set_nth_P (fun e => h_p e = Some (ZO_gz g))). cbn. discriminate. }
    destruct d.
    exact (conj V (conj REL (conj WFh (conj CH (conj SCR (conj HP (conj I (conj AEF (conj SO (conj PAY (conj CFG
             (conj IB1 (conj IB2 (conj IB3 (conj ERR (conj SPC (conj MI (conj STK (conj AUX (conj RT (conj SZS0 (conj SW0
             (conj SZV (conj GS (conj VH (conj PEN (conj ERRV (conj SYS (conj SBUF GZh))))))))))))))))))))))))))))).
  Qed.

  Lemma shadow_pin_hbA : forall L RNG st LB m L' RNG' st' LB' m' p A n a',
    AHEAPa L RNG st LB m -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n) LB ->
    AHEAPa L' RNG' st' LB' m' -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n) LB' ->
    A <= a' < A + n ->
    m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a')) /\ wview psegsAUS m' (Mem.wa (shadow_of a')) <> None.
  Proof.
    intros L RNG st LB m L' RNG' st' LB' m' p A n a' HP IN HP' IN' Hr.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN)
      as (NB & (ABK & N0 & ATP & A16) & _ & _ & ASH & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (BB0 & _ & _).
    cbn in BB0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BB0.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP' IN')
      as (_ & _ & _ & _ & ASH' & _ & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & _ & RWR)).
    assert (EG : shadow_of a' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad A + (a' - A) / 8).
    { rewrite <- shad_shadow_of. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (G0 : 0 <= (a' - A) / 8) by (apply Z.div_pos; lia).
    assert (G1 : 8 * ((a' - A) / 8) < n) by (pose proof (Z.mul_div_le (a' - A) 8 ltac:(lia)); lia).
    split.
    - rewrite EG, (ASH _ G0 G1), (ASH' _ G0 G1). reflexivity.
    - destruct RWR as (W0 & W1 & W).
      replace (shadow_of a') with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad RLO
                                   + (shadow_of a' - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad RLO)) by ring.
      apply W. rewrite <- shad_shadow_of.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

  Lemma presF_killA : forall F RNG RNG' st st' (LA LBL LBL' : list ablk3) sp (m m' : mem) (X : Z -> Prop),
    actx_siteA F -> AHEAPa (ac_L F) RNG st (LBa F LA LBL) m ->
    AHEAPa (ac_L F) RNG' st' (LBa F LA LBL') m' -> ac_lo F <= sp -> sp <= ac_sp F ->
    (forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL') sp a ->
       ~ X a -> m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)) ->
    (forall a, X a -> exists b, In b LA /\ ab3_addr b <= a < ab3_addr b + ab3_size b) ->
    presFA AI F (fun _ => False) m m'.
  Proof.
    intros F RNG RNG' st st' LA LBL LBL' sp m m' X AOK HP HP' SPL SPS ZP XB a Ha HC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP') as ND.
    assert (XH : forall x, X x ->
                 exists b, In b LA /\ ab3_addr b <= x < ab3_addr b + ab3_size b
                           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)).
    { intros x Xx. destruct (XB x Xx) as (b & Hb & Hr). exists b. split; [exact Hb|]. split; [exact Hr|].
      exact (proj1 (blkA_range AI _ _ _ F LA LBL' m' b HP' ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))). }
    assert (XLT : forall x, X x -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= x < ATOP).
    { intros x Xx. destruct (XH x Xx) as (b & _ & Hr & BK).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK |- *. lia. }
    assert (XNS : forall a', 0 <= a' < 2^47 -> ~ X (shadow_of a')).
    { intros a' Ha' Xa.
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      destruct (XH _ Xa) as (b & _ & Hr & BK).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK. unfold SHB, HIGHMEM_LO in SR. lia. }
    assert (APX : forall b, In b (LBa F LA LBL') -> (forall b', In b' LA -> b <> to_ablock b') ->
                  forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b <= x
                            < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b -> ~ X x).
    { intros b Hb NE x Hx Xx.
      destruct (XH x Xx) as (b' & Hb' & Hr' & _).
      assert (IN' : In (to_ablock b') (LBa F LA LBL'))
        by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact Hb').
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP' Hb IN'
                    (NE b' Hb')) as DJ.
      destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in DJ. lia. }
    unfold aclientA in HC.
    destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
    - apply ZP; [exact Ha| left; lia|]. intros Xa. pose proof (XLT a Xa). unfold ARM_STACK_A in *. lia.
    - assert (INq : In (to_ablock bq) (LBa F LA LBL')) by (apply In_LBa_l; apply in_or_app; left; exact Hb).
      apply ZP; [exact Ha| right; right; left; exists (to_ablock bq); split; [exact INq|]|].
      + destruct bq as [[p A] k]. unfold ab3_addr, ab3_size in Hr. cbn in Hr |- *. lia.
      + apply (APX (to_ablock bq) INq); [| destruct bq as [[p A] k]; unfold ab3_addr, ab3_size in Hr; cbn in Hr |- *; lia].
        intros b' Hb' E. unfold LBa in ND. rewrite map_app in ND.
        apply (nodup_app_apartK (map to_ablock (ac_lb F)) (map to_ablock (LA ++ LBL') ++ ac_fk F) (to_ablock bq) (to_ablock b'));
          [rewrite app_assoc; exact ND| apply in_map; exact Hb| apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb'| exact E].
    - assert (INq : In bq (LBa F LA LBL')) by (apply In_LBa_fk; exact Hb).
      apply ZP; [exact Ha| right; right; left; exists bq; split; [exact INq| exact Hr]|].
      apply (APX bq INq); [| exact Hr].
      intros b' Hb' E. unfold LBa in ND.
      apply (nodup_app_apartK (map to_ablock (ac_lb F ++ LA ++ LBL')) (ac_fk F) (to_ablock b') bq);
        [exact ND| apply in_map; apply in_or_app; right; apply in_or_app; left; exact Hb'| exact Hb| symmetry; exact E].
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI.
      apply ZP; [exact Ha| right; left; exists iv; split; [exact Hiv| exact Hr]|].
      intros Xa. pose proof (XLT a Xa). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *. lia.
    - assert (A47 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [Y|(bq & Hb & Hr)]; [lia|].
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP'
                      (In_LBa_fk F LA LBL' bq Hb)) as (HB0 & _ & HB).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HB0. lia. }
      destruct Ha' as [Y|(bq & Hb & Hr)].
      + apply ZP; [exact Ha| | exact (XNS a' A47)]. right; right; right. exists a'.
        split; [left; lia| symmetry; apply shad_shadow_of].
      + destruct bq as [[pq|cl] bA bn]; cbn in Hr.
        * destruct (shadow_pin_hbA _ _ _ _ _ _ _ _ _ _ pq bA bn a' HP (In_LBa_fk F LA LBL _ Hb) HP'
                      (In_LBa_fk F LA LBL' _ Hb) Hr) as [E W].
          split; [exact E| intros _; exact W].
        * apply ZP; [exact Ha| | exact (XNS a' A47)]. right; right; right. exists a'.
          split; [right; right; exists cl, bA, bn; split; [apply In_LBa_fk; exact Hb| exact Hr]|].
          symmetry; apply shad_shadow_of.
  Qed.
End K47.
