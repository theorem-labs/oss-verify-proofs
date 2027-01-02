(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzLeafRebuildAU.


From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzWriteRunPf GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP GzWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzWriteDSAU GzWriteSAU GzDpostSeqAU GzEntryKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzFreeStepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a Callee6a CalleeF6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation chg := (GzCallAU.gz_stk_chgA psegsAUS).

 
Lemma gziA_frame : GzWriteDSAU.GZINIT_FRAME_AU = 96.
Proof. reflexivity. Qed.

 
Lemma gziA_chg_frame : forall (m m' : mem) lo sp, lo <= sp - 96 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 96, sp)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> chg lo sp m m'.
Proof. intros m m' lo sp HL MU WM. exact (GzEntryKitAU.gz_chg_of_munchA m m' lo sp 96 HL ltac:(lia) MU WM). Qed.

 
Lemma gziA_chg_refl : forall (m : mem) l h, chg l h m m.
Proof. intros m l h. split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl | intros x _; reflexivity]. Qed.

 
Lemma gziA_outside_of : forall (S : Z -> Prop) (W : list (Z * Z)) (a : Z),
  Forall (fun iv => forall x, fst iv <= x < snd iv -> S x) W -> ~ S a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W a.
Proof.
  intros S W a HF HN. induction HF as [|iv W' H HF IH]; [exact I|].
  destruct iv as [lo hi]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [intros Hx; apply HN; apply H; exact Hx | exact IH].
Qed.

 
Lemma gziA_bmap_in : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (x : N) (k : ablk3),
  LibBlkMapA.bmapA bl LBL x = Some k -> In x (map fst bl).
Proof.
  induction bl as [|[b' pq] bl IH]; intros [|k0 LBL] x k H; cbn in H; try discriminate H.
  revert H. destruct (N.eqb_spec b' x) as [->|_]; intros H; [left; reflexivity | right; exact (IH _ _ _ H)].
Qed.
Lemma gziA_bmap_old : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (bi : N) (e : aptrA * Z) (k : ablk3) (x : N),
  x <> bi -> LibBlkMapA.bmapA ((bi, e) :: bl) (k :: LBL) x = LibBlkMapA.bmapA bl LBL x.
Proof.
  intros bl LBL bi e k x NE. cbn [LibBlkMapA.bmapA]. destruct (N.eqb_spec bi x) as [E|_]; [congruence | reflexivity].
Qed.
Lemma gziA_bmap_new : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (bi : N) (e : aptrA * Z) (k : ablk3),
  LibBlkMapA.bmapA ((bi, e) :: bl) (k :: LBL) bi = Some k.
Proof. intros bl LBL bi e k. cbn [LibBlkMapA.bmapA]. rewrite N.eqb_refl. reflexivity. Qed.



Lemma gziA_bmap_id_inj : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (b1 b2 : N) (k1 k2 : ablk3),
  LibBlkMapA.lbl_relA bl LBL -> List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL) ->
  LibBlkMapA.bmapA bl LBL b1 = Some k1 -> LibBlkMapA.bmapA bl LBL b2 = Some k2 -> fst (fst k1) = fst (fst k2) ->
  b1 = b2.
Proof.
  induction bl as [|[b' [p n]] bl IH]; intros [|k0 LBL] b1 b2 k1 k2 R ND H1 H2 E; cbn in R, H1, H2;
    try discriminate H1; try contradiction.
  cbn [map] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI ND'].
  destruct (N.eqb_spec b' b1) as [E1|N1]; destruct (N.eqb_spec b' b2) as [E2|N2].
  - rewrite <- E1, <- E2. reflexivity.
  - exfalso. injection H1 as <-. apply NI. rewrite E.
    exact (in_map (fun k : ablk3 => fst (fst k)) LBL k2 (LibBlkMapA.bmapA_In _ _ _ _ H2)).
  - exfalso. injection H2 as <-. apply NI. rewrite <- E.
    exact (in_map (fun k : ablk3 => fst (fst k)) LBL k1 (LibBlkMapA.bmapA_In _ _ _ _ H1)).
  - exact (IH LBL b1 b2 k1 k2 (proj2 (proj2 R)) ND' H1 H2 E).
Qed.

 
Lemma gziA_nodup_app : forall (l1 l2 : list N),
  List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) -> List.NoDup (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; intros l2 N1 N2 D; [exact N2|].
  apply NoDup_cons_iff in N1. destruct N1 as [Na N1']. cbn [app]. constructor.
  - intros H. apply in_app_or in H. destruct H as [H|H]; [exact (Na H) | exact (D a (or_introl eq_refl) H)].
  - apply IH; [exact N1' | exact N2 |]. intros x Hx. apply D. right. exact Hx.
Qed.

 
Lemma gziA_nodup_app_r : forall {X : Type} (l1 l2 : list X), List.NoDup (l1 ++ l2) -> List.NoDup l2.
Proof.
  intros X l1 l2. induction l1 as [|a l1 IH]; intros H; [exact H|].
  cbn [app] in H. apply NoDup_cons_iff in H. exact (IH (proj2 H)).
Qed.
Lemma gziA_nodup_app_l : forall {X : Type} (l1 l2 : list X), List.NoDup (l1 ++ l2) -> List.NoDup l1.
Proof.
  intros X l1 l2. induction l1 as [|a l1 IH]; intros H; [constructor|].
  cbn [app] in H. apply NoDup_cons_iff in H. destruct H as [Ha H].
  constructor; [intros Hin; apply Ha; apply in_or_app; left; exact Hin | exact (IH H)].
Qed.



Lemma gziA_heap_def : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (g : gzst) (bi bo : N) (si so : list Z)
    (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (W n0 : Z),
  LibBlkMapA.lbl_relA bl LBL -> List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL) ->
  gz_in g = None -> gz_out g = None -> gz_strm g = GzNoStrm ->
  GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA bl LBL) g LBL ->
  (forall b, In b (gz_blks g) -> Z.of_N b < n0) -> n0 <= Z.of_N bi -> Z.of_N bi < Z.of_N bo ->
  (forall b, In b (gz_def_blks ds) -> Z.of_N bo < Z.of_N b) -> List.NoDup (gz_def_blks ds) ->
  (forall b, b = bi \/ b = bo \/ In b (gz_def_blks ds) -> exists k, LibBlkMapA.bmapA bl LBL b = Some k /\ In k LBL) ->
  GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA bl LBL)
    (gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out W (gz_set_size W (gz_set_next_in (GpAt 0)
       (gz_set_strm (GzDef z ds) (gz_set_out (Some (bo, so)) (gz_set_in (Some (bi, si)) g)))))))) LBL.
Proof.
  intros bl LBL g bi bo si so z ds W n0 R ND IN0 OUT0 STR0 (HND & HIN & HID) LOWg Hbi Hbo HIGHd NDd IMG.
  match goal with |- GzStateBlkA.gz_in_heapA _ ?G _ =>
    assert (PERM : Permutation (gz_blks G) (((gz_blks g ++ [bi]) ++ [bo]) ++ gz_def_blks ds)) end.
  { cbn [gz_blks gz_set_next gz_set_next_out gz_set_avail_out gz_set_size gz_set_next_in].
    eapply Permutation_trans; [apply GzWriteRunPf.blks_set_strm; exact STR0|]. apply Permutation_app_tail.
    eapply Permutation_trans; [apply GzWriteRunPf.blks_set_out; exact OUT0|]. apply Permutation_app_tail.
    apply GzWriteRunPf.blks_set_in. exact IN0. }
  assert (NDg : List.NoDup (gz_blks g)) by exact (proj1 (stdpp.base.NoDup_ListNoDup _) HND).
  assert (N1 : List.NoDup (gz_blks g ++ [bi])).
  { apply gziA_nodup_app; [exact NDg | constructor; [intros [] | constructor] |].
    intros x Hx Hin. destruct Hin as [E | []]. subst x. pose proof (LOWg bi Hx). lia. }
  assert (N2 : List.NoDup ((gz_blks g ++ [bi]) ++ [bo])).
  { apply gziA_nodup_app; [exact N1 | constructor; [intros [] | constructor] |].
    intros x Hx Hin. destruct Hin as [E | []]. subst x. apply in_app_or in Hx.
    destruct Hx as [Hx | [E | []]]; [pose proof (LOWg bo Hx); lia | rewrite E in Hbo; lia]. }
  assert (N3 : List.NoDup (((gz_blks g ++ [bi]) ++ [bo]) ++ gz_def_blks ds)).
  { apply gziA_nodup_app; [exact N2 | exact NDd |].
    intros x Hx Hd. pose proof (HIGHd x Hd) as Hx2. apply in_app_or in Hx.
    destruct Hx as [Hx | [E | []]]; [| subst x; lia].
    apply in_app_or in Hx. destruct Hx as [Hx | [E | []]]; [pose proof (LOWg x Hx); lia | subst x; lia]. }
  split; [|split].
  - apply (proj2 (stdpp.base.NoDup_ListNoDup _)).
    eapply Permutation_NoDup; [apply Permutation_sym; exact PERM | exact N3].
  - intros b Hb.
    assert (Hb' : In b (((gz_blks g ++ [bi]) ++ [bo]) ++ gz_def_blks ds))
      by (eapply Permutation_in; [exact PERM | exact Hb]).
    apply in_app_or in Hb'. destruct Hb' as [Hb' | Hd]; [| apply IMG; right; right; exact Hd].
    apply in_app_or in Hb'. destruct Hb' as [Hb' | [E | []]]; [| apply IMG; right; left; symmetry; exact E].
    apply in_app_or in Hb'. destruct Hb' as [Hb' | [E | []]]; [exact (HIN b Hb') | apply IMG; left; symmetry; exact E].
  - intros b1 b2 k1 k2 _ _ Hk1 Hk2 E. exact (gziA_bmap_id_inj bl LBL b1 b2 k1 k2 R ND Hk1 Hk2 E).
Qed.

 
Lemma gziA_ranges_set : forall (g : gzst) (v : Z) (s : list Z) (q : gzptr) (b : N),
  gz_ranges g -> 0 <= v < 2 ^ 32 -> Forall (fun c => 0 <= c < 256) s ->
  gz_ranges (gz_set_size v (gz_set_next_in q (gz_set_in (Some (b, s)) g))).
Proof.
  intros g v s q b R HV HS.
  destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18
                 & R19 & R20 & R21 & (B1 & B2 & B3 & B4) & PB).
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj HV (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
           (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 (conj R19 (conj R20 (conj R21
           (conj (conj B1 (conj B2 (conj HS B4))) PB)))))))))))))))))))))).
Qed.



Lemma gziA_ranges_def : forall (g : gzst) (v : Z) (si so : list Z) (bi bo : N) (S : gzstrm),
  gz_ranges g -> 0 <= v < 2 ^ 32 -> Forall (fun c => 0 <= c < 256) si -> Forall (fun c => 0 <= c < 256) so ->
  gz_ranges (gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out v (gz_set_size v (gz_set_next_in (GpAt 0)
    (gz_set_strm S (gz_set_out (Some (bo, so)) (gz_set_in (Some (bi, si)) g)))))))).
Proof.
  intros g v si so bi bo S R HV HSi HSo.
  destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18
                 & R19 & R20 & R21 & (B1 & B2 & B3 & B4) & PB).
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj HV (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
           (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 (conj R19 (conj R20 (conj HV
           (conj (conj B1 (conj B2 (conj HSi HSo))) PB)))))))))))))))))))))).
Qed.

 
Lemma gziA_cb00 : forall (m : mem) (A : Z) (c : cell),
  rw_cells psegsAUS m A [c] -> rw_cells psegsAUS m A [CB 0 []; CB 0 []; c].
Proof.
  intros m A c H. pose proof H as (_ & H0 & H1 & _).
  apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsAUS m A [CB 0 []; CB 0 []] [c])).
  split.
  - split; [split|].
    + cbn. repeat split.
    + split; [lia | split; [cbn; lia | intros i Hi; exfalso; cbn in Hi; lia]].
    + split; [lia | split; [cbn; lia | intros i Hi; exfalso; cbn in Hi; lia]].
  - replace (A + Z.of_nat (cells_size [CB 0 []; CB 0 []])) with A by (cbn; lia). exact H.
Qed.

 
Lemma gziA_upd3 : forall (m m' : mem) (A : Z) (P0 P1 P2 P3 : list cell) (c1 c1' c2 c2' c3 c3' : cell)
    (o1 n1 o2 n2 o3 n3 e : Z),
  rw_cells psegsAUS m A (P0 ++ c1 :: P1 ++ c2 :: P2 ++ c3 :: P3) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
  Z.of_nat (cells_size P0) = o1 -> Z.of_nat (csize c1) = n1 -> csize c1' = csize c1 ->
  o1 + n1 + Z.of_nat (cells_size P1) = o2 -> Z.of_nat (csize c2) = n2 -> csize c2' = csize c2 ->
  o2 + n2 + Z.of_nat (cells_size P2) = o3 -> Z.of_nat (csize c3) = n3 -> csize c3' = csize c3 ->
  o3 + n3 + Z.of_nat (cells_size P3) = e ->
  (forall a, A <= a < A + e -> ~ (A + o1 <= a < A + o1 + n1) -> ~ (A + o2 <= a < A + o2 + n2) ->
     ~ (A + o3 <= a < A + o3 + n3) -> m' (wa a) = m (wa a)) ->
  rw_cells psegsAUS m' (A + o1) [c1'] -> rw_cells psegsAUS m' (A + o2) [c2'] -> rw_cells psegsAUS m' (A + o3) [c3'] ->
  rw_cells psegsAUS m' A (P0 ++ c1' :: P1 ++ c2' :: P2 ++ c3' :: P3).
Proof.
  intros m m' A P0 P1 P2 P3 c1 c1' c2 c2' c3 c3' o1 n1 o2 n2 o3 n3 e H WM E1 N1 S1 E2 N2 S2 E3 N3 S3 EE AG H1 H2 H3.
  destruct (GzWalkKitP.gzk_cells_split psegsAUS m A P0 c1 _ H) as (Q0 & _ & R1).
  replace (A + Z.of_nat (cells_size P0) + Z.of_nat (csize c1)) with (A + o1 + n1) in R1 by lia.
  destruct (GzWalkKitP.gzk_cells_split psegsAUS m _ P1 c2 _ R1) as (Q1 & _ & R2).
  replace (A + o1 + n1 + Z.of_nat (cells_size P1) + Z.of_nat (csize c2)) with (A + o2 + n2) in R2 by lia.
  destruct (GzWalkKitP.gzk_cells_split psegsAUS m _ P2 c3 _ R2) as (Q2 & _ & Q3).
  replace (A + o2 + n2 + Z.of_nat (cells_size P2) + Z.of_nat (csize c3)) with (A + o3 + n3) in Q3 by lia.
  apply GzWalkKitP.gzk_cells_join.
  - apply (GzStateP.rw_cells_agree psegsAUS m m' A P0 Q0 WM). intros a Ha. apply AG; lia.
  - replace (A + Z.of_nat (cells_size P0)) with (A + o1) by lia. exact H1.
  - rewrite S1. replace (A + Z.of_nat (cells_size P0) + Z.of_nat (csize c1)) with (A + o1 + n1) by lia.
    apply GzWalkKitP.gzk_cells_join.
    + apply (GzStateP.rw_cells_agree psegsAUS m m' _ P1 Q1 WM). intros a Ha. apply AG; lia.
    + replace (A + o1 + n1 + Z.of_nat (cells_size P1)) with (A + o2) by lia. exact H2.
    + rewrite S2. replace (A + o1 + n1 + Z.of_nat (cells_size P1) + Z.of_nat (csize c2)) with (A + o2 + n2) by lia.
      apply GzWalkKitP.gzk_cells_join.
      * apply (GzStateP.rw_cells_agree psegsAUS m m' _ P2 Q2 WM). intros a Ha. apply AG; lia.
      * replace (A + o2 + n2 + Z.of_nat (cells_size P2)) with (A + o3) by lia. exact H3.
      * rewrite S3. replace (A + o2 + n2 + Z.of_nat (cells_size P2) + Z.of_nat (csize c3)) with (A + o3 + n3) by lia.
        apply (GzStateP.rw_cells_agree psegsAUS m m' _ P3 Q3 WM). intros a Ha. apply AG; lia.
Qed.

 
Lemma gziA_upd5 : forall (m m' : mem) (A : Z) (P0 P1 P2 P3 P4 P5 : list cell)
    (c1 c1' c2 c2' c3 c3' c4 c4' c5 c5' : cell) (o1 n1 o2 n2 o3 n3 o4 n4 o5 n5 e : Z),
  rw_cells psegsAUS m A (P0 ++ c1 :: P1 ++ c2 :: P2 ++ c3 :: P3 ++ c4 :: P4 ++ c5 :: P5) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
  Z.of_nat (cells_size P0) = o1 -> Z.of_nat (csize c1) = n1 -> csize c1' = csize c1 ->
  o1 + n1 + Z.of_nat (cells_size P1) = o2 -> Z.of_nat (csize c2) = n2 -> csize c2' = csize c2 ->
  o2 + n2 + Z.of_nat (cells_size P2) = o3 -> Z.of_nat (csize c3) = n3 -> csize c3' = csize c3 ->
  o3 + n3 + Z.of_nat (cells_size P3) = o4 -> Z.of_nat (csize c4) = n4 -> csize c4' = csize c4 ->
  o4 + n4 + Z.of_nat (cells_size P4) = o5 -> Z.of_nat (csize c5) = n5 -> csize c5' = csize c5 ->
  o5 + n5 + Z.of_nat (cells_size P5) = e ->
  (forall a, A <= a < A + e -> ~ (A + o1 <= a < A + o1 + n1) -> ~ (A + o2 <= a < A + o2 + n2) ->
     ~ (A + o3 <= a < A + o3 + n3) -> ~ (A + o4 <= a < A + o4 + n4) -> ~ (A + o5 <= a < A + o5 + n5) ->
     m' (wa a) = m (wa a)) ->
  rw_cells psegsAUS m' (A + o1) [c1'] -> rw_cells psegsAUS m' (A + o2) [c2'] -> rw_cells psegsAUS m' (A + o3) [c3'] ->
  rw_cells psegsAUS m' (A + o4) [c4'] -> rw_cells psegsAUS m' (A + o5) [c5'] ->
  rw_cells psegsAUS m' A (P0 ++ c1' :: P1 ++ c2' :: P2 ++ c3' :: P3 ++ c4' :: P4 ++ c5' :: P5).
Proof.
  intros m m' A P0 P1 P2 P3 P4 P5 c1 c1' c2 c2' c3 c3' c4 c4' c5 c5' o1 n1 o2 n2 o3 n3 o4 n4 o5 n5 e
    H WM E1 N1 S1 E2 N2 S2 E3 N3 S3 E4 N4 S4 E5 N5 S5 EE AG H1 H2 H3 H4 H5.
  destruct (GzWalkKitP.gzk_cells_split psegsAUS m A P0 c1 _ H) as (Q0 & _ & R1).
  replace (A + Z.of_nat (cells_size P0) + Z.of_nat (csize c1)) with (A + o1 + n1) in R1 by lia.
  destruct (GzWalkKitP.gzk_cells_split psegsAUS m _ P1 c2 _ R1) as (Q1 & _ & R2).
  replace (A + o1 + n1 + Z.of_nat (cells_size P1) + Z.of_nat (csize c2)) with (A + o2 + n2) in R2 by lia.
  destruct (GzWalkKitP.gzk_cells_split psegsAUS m _ P2 c3 _ R2) as (Q2 & _ & R3).
  replace (A + o2 + n2 + Z.of_nat (cells_size P2) + Z.of_nat (csize c3)) with (A + o3 + n3) in R3 by lia.
  destruct (GzWalkKitP.gzk_cells_split psegsAUS m _ P3 c4 _ R3) as (Q3 & _ & R4).
  replace (A + o3 + n3 + Z.of_nat (cells_size P3) + Z.of_nat (csize c4)) with (A + o4 + n4) in R4 by lia.
  destruct (GzWalkKitP.gzk_cells_split psegsAUS m _ P4 c5 _ R4) as (Q4 & _ & Q5).
  replace (A + o4 + n4 + Z.of_nat (cells_size P4) + Z.of_nat (csize c5)) with (A + o5 + n5) in Q5 by lia.
  apply GzWalkKitP.gzk_cells_join.
  - apply (GzStateP.rw_cells_agree psegsAUS m m' A P0 Q0 WM). intros a Ha. apply AG; lia.
  - replace (A + Z.of_nat (cells_size P0)) with (A + o1) by lia. exact H1.
  - rewrite S1. replace (A + Z.of_nat (cells_size P0) + Z.of_nat (csize c1)) with (A + o1 + n1) by lia.
    apply GzWalkKitP.gzk_cells_join.
    + apply (GzStateP.rw_cells_agree psegsAUS m m' _ P1 Q1 WM). intros a Ha. apply AG; lia.
    + replace (A + o1 + n1 + Z.of_nat (cells_size P1)) with (A + o2) by lia. exact H2.
    + rewrite S2. replace (A + o1 + n1 + Z.of_nat (cells_size P1) + Z.of_nat (csize c2)) with (A + o2 + n2) by lia.
      apply GzWalkKitP.gzk_cells_join.
      * apply (GzStateP.rw_cells_agree psegsAUS m m' _ P2 Q2 WM). intros a Ha. apply AG; lia.
      * replace (A + o2 + n2 + Z.of_nat (cells_size P2)) with (A + o3) by lia. exact H3.
      * rewrite S3. replace (A + o2 + n2 + Z.of_nat (cells_size P2) + Z.of_nat (csize c3)) with (A + o3 + n3) by lia.
        apply GzWalkKitP.gzk_cells_join.
        -- apply (GzStateP.rw_cells_agree psegsAUS m m' _ P3 Q3 WM). intros a Ha. apply AG; lia.
        -- replace (A + o3 + n3 + Z.of_nat (cells_size P3)) with (A + o4) by lia. exact H4.
        -- rewrite S4.
           replace (A + o3 + n3 + Z.of_nat (cells_size P3) + Z.of_nat (csize c4)) with (A + o4 + n4) by lia.
           apply GzWalkKitP.gzk_cells_join.
           ++ apply (GzStateP.rw_cells_agree psegsAUS m m' _ P4 Q4 WM). intros a Ha. apply AG; lia.
           ++ replace (A + o4 + n4 + Z.of_nat (cells_size P4)) with (A + o5) by lia. exact H5.
           ++ rewrite S5.
              replace (A + o4 + n4 + Z.of_nat (cells_size P4) + Z.of_nat (csize c5)) with (A + o5 + n5) by lia.
              apply (GzStateP.rw_cells_agree psegsAUS m m' _ P5 Q5 WM). intros a Ha. apply AG; lia.
Qed.

 
 
Lemma gziA_cells_same : forall (m : mem) (A : Z) (cs cs' : list cell),
  rw_cells psegsAUS m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> cells_size cs' = cells_size cs ->
  rw_cells psegsAUS m A cs'.
Proof.
  intros m A cs cs' ((_ & HB) & HW) WF EB ES.
  split; [split; [exact WF | rewrite EB; exact HB] | rewrite ES; exact HW].
Qed.

 
Lemma gziA_strm_bytes : forall (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte),
  rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length zr1 = 12%nat -> length zr2 = 76%nat ->
  exists j0 jh j1 : list byte,
    length j0 = 64%nat /\ length jh = 24%nat /\ length j1 = 24%nat
    /\ rw_cells psegsAUS m (p + 136) [CB 64 j0] /\ rw_cells psegsAUS m (p + 200) [CB 24 jh]
    /\ rw_cells psegsAUS m (p + 224) [CB 24 j1].
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc L3 L4.
  remember (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) as cs eqn:Ecs.
  rewrite <- (firstn_skipn 26 cs) in Hc.
  destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsAUS m p _ _) Hc)
    as (_ & H2).
  assert (S136 : Z.of_nat (cells_size (firstn 26 cs)) = 136) by (rewrite Ecs; reflexivity).
  rewrite S136 in H2.
  assert (E6 : skipn 26 cs = firstn 5 (skipn 26 cs) ++ [CB 76 zr2]) by (rewrite Ecs; reflexivity).
  assert (W5 : cells_wf (firstn 5 (skipn 26 cs))) by (rewrite Ecs; cbn; repeat split; exact L3).
  assert (S5 : cells_size (firstn 5 (skipn 26 cs)) = 36%nat) by (rewrite Ecs; reflexivity).
  assert (S6 : cells_size (skipn 26 cs) = 112%nat) by (rewrite Ecs; reflexivity).
  assert (LJ0 : length (cells_bytes (firstn 5 (skipn 26 cs)) ++ firstn 28 zr2) = 64%nat).
  { rewrite length_app, (cells_bytes_length _ W5), S5, firstn_length_le by (rewrite L4; lia). reflexivity. }
  assert (LJH : length (firstn 24 (skipn 28 zr2)) = 24%nat)
    by (rewrite firstn_length_le; [reflexivity | rewrite length_skipn, L4; lia]).
  assert (LJ1 : length (skipn 52 zr2) = 24%nat) by (rewrite length_skipn, L4; reflexivity).
   
  assert (EBY : cells_bytes (skipn 26 cs) = cells_bytes (firstn 5 (skipn 26 cs)) ++ zr2).
  { rewrite E6 at 1. rewrite cells_bytes_app. cbn [cells_bytes cbytes]. rewrite app_nil_r. reflexivity. }
  assert (H3 : rw_cells psegsAUS m (p + 136)
                 [CB 64 (cells_bytes (firstn 5 (skipn 26 cs)) ++ firstn 28 zr2); CB 24 (firstn 24 (skipn 28 zr2));
                  CB 24 (skipn 52 zr2)]).
  { apply (gziA_cells_same m (p + 136) (skipn 26 cs)); [exact H2 | | | rewrite S6; reflexivity].
    - cbn [cells_wf cell_wf]. split; [exact LJ0|]. split; [exact LJH|]. split; [exact LJ1 | exact I].
    - rewrite EBY. cbn [cells_bytes cbytes]. rewrite !app_nil_r, <- !app_assoc. f_equal.
      assert (E52 : skipn 52 zr2 = skipn 24 (skipn 28 zr2)) by (rewrite skipn_skipn; reflexivity).
      rewrite E52, firstn_skipn, firstn_skipn. reflexivity. }
  exists (cells_bytes (firstn 5 (skipn 26 cs)) ++ firstn 28 zr2), (firstn 24 (skipn 28 zr2)), (skipn 52 zr2).
  split; [exact LJ0|]. split; [exact LJH|]. split; [exact LJ1|].
  change [CB 64 (cells_bytes (firstn 5 (skipn 26 cs)) ++ firstn 28 zr2); CB 24 (firstn 24 (skipn 28 zr2));
          CB 24 (skipn 52 zr2)]
    with ([CB 64 (cells_bytes (firstn 5 (skipn 26 cs)) ++ firstn 28 zr2)]
          ++ [CB 24 (firstn 24 (skipn 28 zr2)); CB 24 (skipn 52 zr2)]) in H3.
  destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsAUS m _ _ _) H3)
    as (C0 & R1).
  change (Z.of_nat (cells_size [CB 64 (cells_bytes (firstn 5 (skipn 26 cs)) ++ firstn 28 zr2)])) with 64 in R1.
  replace (p + 136 + 64) with (p + 200) in R1 by lia.
  change [CB 24 (firstn 24 (skipn 28 zr2)); CB 24 (skipn 52 zr2)]
    with ([CB 24 (firstn 24 (skipn 28 zr2))] ++ [CB 24 (skipn 52 zr2)]) in R1.
  destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsAUS m _ _ _) R1)
    as (C1 & C2).
  change (Z.of_nat (cells_size [CB 24 (firstn 24 (skipn 28 zr2))])) with 24 in C2.
  replace (p + 200 + 24) with (p + 224) in C2 by lia.
  split; [exact C0|]. split; [exact C1 | exact C2].
Qed.

 
Lemma gziA_zero3 : forall (m : mem) (A : Z),
  rw_cells psegsAUS m A [CB 24 (repeat (Z_to_bv 8 0) 24)] ->
  rw_cells psegsAUS m A [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)].
Proof.
  intros m A H. apply (gziA_cells_same m A _ _ H); [cbn; repeat split | | reflexivity].
  first [ (vm_compute; reflexivity) | (cbn; repeat f_equal; apply bv_eq; reflexivity) ].
Qed.

 
Lemma gziA_cb2_split : forall (m : mem) (A : Z) (n1 n2 : nat) (w : list byte),
  length w = (n1 + n2)%nat -> rw_cells psegsAUS m A [CB (n1 + n2) w] ->
  rw_cells psegsAUS m A [CB n1 (firstn n1 w)] /\ rw_cells psegsAUS m (A + Z.of_nat n1) [CB n2 (skipn n1 w)].
Proof.
  intros m A n1 n2 w LW H.
  assert (H2 : rw_cells psegsAUS m A ([CB n1 (firstn n1 w)] ++ [CB n2 (skipn n1 w)])).
  { apply (gziA_cells_same m A [CB (n1 + n2) w]); [exact H | | | cbn [app cells_size csize]; lia].
    - cbn [app cells_wf cell_wf]. rewrite firstn_length_le by lia. rewrite length_skipn.
      split; [reflexivity|]. split; [lia | exact I].
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn. }
  destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsAUS m _ _ _) H2) as (C0 & C1).
  split; [exact C0|]. change (Z.of_nat (cells_size [CB n1 (firstn n1 w)])) with (Z.of_nat (n1 + 0)) in C1.
  rewrite Nat.add_0_r in C1. exact C1.
Qed.

Lemma gziA_cb2_join : forall (m : mem) (A : Z) (n1 n2 : nat) (x y : list byte),
  length x = n1 -> length y = n2 ->
  rw_cells psegsAUS m A [CB n1 x] -> rw_cells psegsAUS m (A + Z.of_nat n1) [CB n2 y] ->
  rw_cells psegsAUS m A [CB (n1 + n2) (x ++ y)].
Proof.
  intros m A n1 n2 x y LX LY C0 C1.
  assert (H2 : rw_cells psegsAUS m A ([CB n1 x] ++ [CB n2 y])).
  { apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsAUS m _ _ _)).
    split; [exact C0|]. change (Z.of_nat (cells_size [CB n1 x])) with (Z.of_nat (n1 + 0)).
    rewrite Nat.add_0_r. exact C1. }
  apply (gziA_cells_same m A _ _ H2).
  - cbn [cells_wf cell_wf]. rewrite length_app, LX, LY. split; [reflexivity | exact I].
  - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
  - cbn [app cells_size csize]. lia.
Qed.

 
Lemma gziA_cb3_split : forall (m : mem) (A : Z) (w : list byte),
  length w = 76%nat -> rw_cells psegsAUS m A [CB 76 w] ->
  rw_cells psegsAUS m A [CB 28 (firstn 28 w)] /\ rw_cells psegsAUS m (A + 28) [CB 24 (firstn 24 (skipn 28 w))]
  /\ rw_cells psegsAUS m (A + 52) [CB 24 (skipn 52 w)].
Proof.
  intros m A w LW H.
  assert (H3 : rw_cells psegsAUS m A [CB 28 (firstn 28 w); CB 24 (firstn 24 (skipn 28 w)); CB 24 (skipn 52 w)]).
  { apply (gziA_cells_same m A [CB 76 w]); [exact H | | | reflexivity].
    - cbn [cells_wf cell_wf].
      split; [rewrite firstn_length_le; [reflexivity | lia]|].
      split; [rewrite firstn_length_le; [reflexivity | rewrite length_skipn; lia]|].
      split; [rewrite length_skipn, LW; reflexivity | exact I].
    - cbn [cells_bytes cbytes]. rewrite !app_nil_r.
      assert (E52 : skipn 52 w = skipn 24 (skipn 28 w)) by (rewrite skipn_skipn; reflexivity).
      rewrite E52, firstn_skipn, firstn_skipn. reflexivity. }
  change [CB 28 (firstn 28 w); CB 24 (firstn 24 (skipn 28 w)); CB 24 (skipn 52 w)]
    with ([CB 28 (firstn 28 w)] ++ ([CB 24 (firstn 24 (skipn 28 w))] ++ [CB 24 (skipn 52 w)])) in H3.
  destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsAUS m _ _ _) H3) as (C0 & R1).
  change (Z.of_nat (cells_size [CB 28 (firstn 28 w)])) with 28 in R1.
  destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsAUS m _ _ _) R1) as (C1 & C2).
  change (Z.of_nat (cells_size [CB 24 (firstn 24 (skipn 28 w))])) with 24 in C2.
  replace (A + 28 + 24) with (A + 52) in C2 by lia.
  split; [exact C0|]. split; [exact C1 | exact C2].
Qed.

Lemma gziA_cb3_join : forall (m : mem) (A : Z) (x y z : list byte),
  length x = 28%nat -> length y = 24%nat -> length z = 24%nat ->
  rw_cells psegsAUS m A [CB 28 x] -> rw_cells psegsAUS m (A + 28) [CB 24 y] -> rw_cells psegsAUS m (A + 52) [CB 24 z] ->
  rw_cells psegsAUS m A [CB 76 (x ++ y ++ z)].
Proof.
  intros m A x y z LX LY LZ C0 C1 C2.
  assert (H3 : rw_cells psegsAUS m A ([CB 28 x] ++ ([CB 24 y] ++ [CB 24 z]))).
  { apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsAUS m _ _ _)).
    split; [exact C0|]. change (Z.of_nat (cells_size [CB 28 x])) with 28.
    apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsAUS m _ _ _)).
    split; [exact C1|]. change (Z.of_nat (cells_size [CB 24 y])) with 24.
    replace (A + 28 + 24) with (A + 52) by lia. exact C2. }
  apply (gziA_cells_same m A _ _ H3).
  - cbn [cells_wf cell_wf]. rewrite !length_app, LX, LY, LZ. split; [reflexivity | exact I].
  - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
  - reflexivity.
Qed.

 
Lemma gziA_strm_join : forall (m : mem) (p : Z) (j0 j1 : list byte),
  rw_cells psegsAUS m (p + 136) [CB 64 j0] ->
  rw_cells psegsAUS m (p + 200) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] ->
  rw_cells psegsAUS m (p + 224) [CB 24 j1] ->
  rw_cells psegsAUS m (p + 136) [CB 64 j0; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 j1].
Proof.
  intros m p j0 j1 H0 H1 H2.
  change [CB 64 j0; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 j1]
    with ([CB 64 j0] ++ ([C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] ++ [CB 24 j1])).
  apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsAUS m _ _ _)).
  split; [exact H0|].
  change (Z.of_nat (cells_size [CB 64 j0])) with 64. replace (p + 136 + 64) with (p + 200) by lia.
  apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsAUS m _ _ _)).
  split; [exact H1|].
  change (Z.of_nat (cells_size [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)])) with 24.
  replace (p + 200 + 24) with (p + 224) by lia. exact H2.
Qed.

Section Gz_initKitVer.
  Context {rc : runConstT}.
  

  Lemma gziA_ver_rng : AddrAUS.img_lo <= AddrAUS.d_gzwrite____str__5 /\ AddrAUS.d_gzwrite____str__5 < AddrAUS.img_hi.
  Proof. split; first [lia | (vm_compute; first [discriminate | reflexivity])]. Qed.

  Lemma gziA_ver_byte : forall (m : mem), mem_inv psegsAUS m ->
    bytes_at psegsAUS m AddrAUS.d_gzwrite____str__5 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes [49]).
  Proof.
    intros m MI. apply Mem.ro_bytes_at; [exact MI | | | apply ro_bytes_b_sound; vm_compute; reflexivity];
      first [lia | (vm_compute; discriminate)].
  Qed.
End Gz_initKitVer.

Section Gz_initKitSAU.
  Context {rc : runConstT}.
   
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
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variable LOCPS : Z.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A : Z).

  #[local] Abbreviation DEPTH :=
    (GzWriteSAU.GZINIT_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A).
  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation repA := (GzLeafStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.

   
  Lemma gziA_depths :
    96 + TMALLOC_DEPTH_A <= DEPTH /\ 96 + FREE_DEPTH_A <= DEPTH /\ 96 + GZERROR_DEPTH_A <= DEPTH
    /\ 96 + DEFL_DEPTH_A <= DEPTH /\ 96 + MEMSET_DEPTH_A <= DEPTH.
  Proof. unfold GzWriteSAU.GZINIT_DEPTH_AU, GzWriteDSAU.GZINIT_FRAME_AU. repeat split; lia. Qed.

   
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.
  Hypothesis C_APRES : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis C_ABOVE : GzCallAU.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis C_STKSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis X_STKSH : @GzCallAU.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA.
   
  Hypothesis TPOS : 0 < TMALLOC_DEPTH_A.

   
  Lemma gziA_entry : forall T L RNG m st d LB LBL FK ra sp tp fc lo B p g,
    call_preA DEPTH T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
    /\ lo + 96 <= bv_unsigned sp /\ ATOP + 4096 <= lo /\ lo <= bv_unsigned sp - DEPTH
    /\ bv_unsigned sp mod 16 = 0 /\ bv_unsigned sp <= 2 ^ 47 /\ HIGHMEM_LO <= bv_unsigned sp - 96
    /\ rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\ rng RNG (bv_unsigned sp - 96) 96
    /\ shbase_ok psegsAUS m /\ gz_fpA RNG p /\ gz_blkA m p
    /\ (p + 248 <= bv_unsigned sp - 96 \/ bv_unsigned sp <= p)
    /\ (0 <= p /\ p + 248 <= ATOP)
    /\ (forall k, In k (LB ++ LBL) ->
          0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
          /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
  Proof using rc L1 L3 L4 L6 TPOS.
    intros T L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH.
    pose proof gziA_depths as (DT & _).
    assert (KD : 0 <= 96 <= DEPTH) by lia.
    destruct (GzEntryKitAU.gz_entryA AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA rt_cellsS
                glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep L1 L3 L4 L6 DEPTH T 96 L RNG m st d LB LBL FK ra sp
                tp fc lo B p g KD Hpre Hrep HIH)
      as (MI & ST & LOK & LOA & LD & FSTK & FIMG & SB & FPA & SEP & PB & HB).
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    unfold GzCallAU.GZA_PAGE in P9.
    pose proof (@GzDpostSeqAU.atop_hmA rc) as HM.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BLK).
    split; [exact MI|]. split; [exact ST|]. split; [exact LOK|]. split; [exact P9|]. split; [exact LD|].
    split; [exact X2|]. split; [lia|]. split; [lia|]. split; [exact FIMG|].
    split; [apply (ExecF.rng_sub RNG lo (bv_unsigned sp - lo)); [exact FSTK | lia | lia]|].
    split; [exact SB|]. split; [exact FPA|]. split; [exact BLK|].
    split; [destruct SEP as [S1 | S1]; [left; lia | right; exact S1]|].
    split; [exact PB | exact HB].
  Qed.

   
  Lemma gziA_cpre : forall D T D' T' L RNG (m m1 : mem) st d LB LBL FK ra ra' sp tp fc lo B,
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    0 < D' -> 96 + D' <= D -> lo + 96 <= bv_unsigned sp -> T' <= T -> bv_unsigned ra' mod 2 = 0 ->
    chg (bv_unsigned sp - 96) (bv_unsigned sp) m m1 -> mem_inv psegsAUS m1 -> stk psegsAUS m1 lo (bv_unsigned sp - 96) ->
    call_preA D' T' L RNG m1 st d LB LBL FK ra' (Z_to_bv 64 (bv_unsigned sp - 96)) tp fc lo B.
  Proof using rc HPF L1 P_SYS P_ERRNO.
    intros D T D' T' L RNG m m1 st d LB LBL FK ra ra' sp tp fc lo B Hpre HD0 HD HLO HT HRA CHG MI1 ST1.
    exact (GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
             errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO
             D T D' T' L RNG m m1 st d LB LBL FK ra ra' sp tp fc (bv_unsigned sp - 96) lo B Hpre HD0 ltac:(lia)
             ltac:(lia) ltac:(lia)
             ltac:(replace (bv_unsigned sp - (bv_unsigned sp - 96)) with 96 by lia; reflexivity)
             HT HRA CHG MI1 ST1).
  Qed.

  

  Hypothesis X_BELOW : forall x, GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA (Z_to_bv 64 RATPA) x -> x < ATOP.

  Lemma gziA_frame_keep : forall Dk (sp tp : word) L RNG RNG' LB LBL LBL' FK (Xk : Z -> Prop) lo B (m1 m' : mem)
      st' d' fc' (cs : list cell),
    call_postA Dk (Z_to_bv 64 (bv_unsigned sp - 96)) tp L RNG LB LBL FK Xk lo m1 st' d' m' LBL' fc' B RNG' ->
    tp = Z_to_bv 64 RATPA -> ATOP + 96 <= bv_unsigned sp -> bv_unsigned sp <= 2 ^ 47 ->
    Z.of_nat (cells_size cs) <= 96 ->
    (forall a, bv_unsigned sp - 96 <= a < bv_unsigned sp -> ~ Xk a) ->
    rw_cells psegsAUS m1 (bv_unsigned sp - 96) cs -> rw_cells psegsAUS m' (bv_unsigned sp - 96) cs.
  Proof using rc C_APRES C_ABOVE X_BELOW.
    intros Dk sp tp L RNG RNG' LB LBL LBL' FK Xk lo B m1 m' st' d' fc' cs CP Etp HA H47 HS HX HC.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 96)) = bv_unsigned sp - 96) by (apply unsigned_lit; lia).
    assert (SAME : forall a, bv_unsigned sp - 96 <= a < bv_unsigned sp - 96 + Z.of_nat (cells_size cs) ->
              m' (wa a) = m1 (wa a) /\ (wview psegsAUS m1 (wa a) <> None -> wview psegsAUS m' (wa a) <> None)).
    { intros a Ha.
      apply (GzDpostSeqAU.gz_call_post_stk_sameA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
               errno_addrA sys_fpA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE Dk _ tp L RNG RNG' LB LBL LBL' FK
               Xk lo B m1 m' st' d' fc' a CP); [rewrite USP; lia | lia | apply HX; lia |].
      intros XS. rewrite Etp in XS. pose proof (X_BELOW a XS). lia. }
    apply (GzLeafKeepAU.rw_cells_agree_wkA m1 m' (bv_unsigned sp - 96) cs HC).
    - intros a Ha. exact (proj2 (SAME a Ha)).
    - intros a Ha. exact (proj1 (SAME a Ha)).
  Qed.

  

  Hypothesis F_AHEAP : @GzCallAU.GZA_AHEAP_FRAME rc psegsAUS AHEAPS.
  Hypothesis F_RAUXV : @GzCallAU.GZA_RAUXV_FRAME rc psegsAUS rauxv_okA.
  Hypothesis F_SCHED : @GzCallAU.GZA_SCHED_FRAME rc psegsAUS sched_rep.
  Hypothesis F_RT : @GzCallAU.GZA_RT_FRAME rc psegsAUS rt_cellsS.
  Hypothesis F_GLOB : @GzCallAU.GZA_GLOB_FRAME rc psegsAUS glob_shzS.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallAU.GZA_APRES_MONO apresS.

  Lemma gziA_post_back : forall D T Dk' L RNG (m m1 m2 : mem) st d LB LBL FK ra sp tp fc fc' lo B
      (Xk X : Z -> Prop) st' d' LBL' RNG',
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    0 < Dk' -> 96 + Dk' <= D -> Dk' mod 8 = 0 -> lo + 96 <= bv_unsigned sp ->
    chg (bv_unsigned sp - 96) (bv_unsigned sp) m m1 ->
    call_postA Dk' (Z_to_bv 64 (bv_unsigned sp - 96)) tp L RNG LB LBL FK Xk lo m1 st' d' m2 LBL' fc' B RNG' ->
    stk psegsAUS m2 (bv_unsigned sp - 96) (bv_unsigned sp) ->
    (forall a, Xk a -> X a) ->
    (forall a, bv_unsigned sp - D <= a < bv_unsigned sp -> ~ Xk (shadow_of a)) ->
    call_postA D sp tp L RNG LB LBL FK X lo m st' d' m2 LBL' fc' B RNG'.
  Proof using rc L1 L3 L5 C_APRES C_STKSH X_STKSH F_AHEAP F_RAUXV F_SCHED F_RT F_GLOB W_SYS W_ERRNO A_TRANS A_MONO.
    intros D T Dk' L RNG m m1 m2 st d LB LBL FK ra sp tp fc fc' lo B Xk X st' d' LBL' RNG'
      Hpre HD0 HD H8 HLO CHG CP STK2 XX XSH.
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
    unfold GzCallAU.GZA_PAGE in P9.
    pose proof (@GzDpostSeqAU.atop_hmA rc) as HM.
    pose proof CP as ((_ & MI2 & _) & _).
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 96)) = bv_unsigned sp - 96) by (apply unsigned_lit; lia).
    assert (M8 : (bv_unsigned sp - 96) mod 8 = 0) by (Z.div_mod_to_equations; lia).
     
    assert (CPk : call_postA (D - 96) (Z_to_bv 64 (bv_unsigned sp - 96)) tp L RNG LB LBL FK Xk lo m1 st' d' m2 LBL'
                    fc' B RNG').
    { apply (GzDpostSeqAU.gz_call_post_depthA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA
               sys_fpA RATPA rt_cellsS glob_shzS aclientS C_APRES C_STKSH X_STKSH (D - 96) Dk' _ tp L RNG RNG' LB LBL
               LBL' FK Xk lo B m1 m2 st' d' fc'); rewrite ?USP.
      - exact HD0.
      - lia.
      - Z.div_mod_to_equations. lia.
      - lia.
      - lia.
      - exact X1.
      - intros HLT.
        assert (SK0 : GzDpostSeqAU.shok psegsAUS m (bv_unsigned sp - D) D) by exact (conj P13 P14).
        pose proof (GzDpostSeqAU.shok_chgA psegsAUS (bv_unsigned sp - 96) (bv_unsigned sp) m m1 (bv_unsigned sp - D) D
                      CHG ltac:(unfold HIGHMEM_LO in *; lia) S47 ltac:(unfold HIGHMEM_LO in *; lia) ltac:(lia) ltac:(lia)
                      SK0) as SK1.
        replace (bv_unsigned sp - 96 - (D - 96)) with (bv_unsigned sp - D) by lia.
        exact (GzDpostSeqAU.shok_sub psegsAUS m1 (bv_unsigned sp - D) D (bv_unsigned sp - D) (D - 96 - Dk') SK1
                 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
      - exact CP.
      - intros a Ha. apply XSH. lia. }
    apply (GzDpostSeqAU.gz_call_post_seqA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp rauxv_okA
             sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS
             F_AHEAP L3 L5 F_RAUXV F_SCHED F_RT F_GLOB L1 W_SYS W_ERRNO A_TRANS A_MONO C_APRES C_STKSH X_STKSH
             D (D - 96) T L RNG m st d LB LBL FK ra sp (Z_to_bv 64 (bv_unsigned sp - 96)) tp fc fc' lo B m1 m2 m2
             Xk X st' d' LBL' RNG' Hpre); rewrite ?USP.
    - lia.
    - lia.
    - lia.
    - exact M8.
    - exact CHG.
    - exact CPk.
    - apply gziA_chg_refl.
    - exact MI2.
    - exact STK2.
    - exact XX.
    - intros a Ha. apply XSH. lia.
  Qed.

   
  Hypothesis N_SYS : GzCallAU.GZA_SYS_NEXT psegsAUS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallAU.GZA_ERRNO_NEXT psegsAUS errno_preA errno_addrA.
  Hypothesis LP_APRES : GzCallAU.GZA_LOCPIN_APRES psegsAUS apresS RATPA LOCPS.
  Hypothesis LP_XSYS : GzCallAU.GZA_LOCPIN_XSYS sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis E_ZAPART : @GzCallAU.GZA_ERRNO_ZAPART rc errno_addrA RATPA.

  Lemma gziA_img : AddrAUS.img_lo <= AddrAUS.img_hi /\ AddrAUS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI.
  Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.

  Lemma gziA_pre_next : forall D T D2 T2 L RNG RNG' (m : mem) st d LB LBL FK ra ra2 sp tp fc lo B (X : Z -> Prop)
      st' d' (m' : mem) LBL' fc',
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
    call_postA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
    (forall a, GzCallAU.gz_locale_fpA LOCPS tp a -> ~ X a) ->
    0 < D2 <= D -> bv_unsigned ra2 mod 2 = 0 ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' -> DState.d_alloc_n d' + T2 < 2 ^ 31 ->
    call_preA D2 T2 L RNG' m' st' d' LB LBL' FK ra2 sp tp fc' lo B /\ GzCallAU.gz_locale_pinA psegsAUS LOCPS m' tp.
  Proof using rc L1 N_SYS N_ERRNO LP_APRES LP_XSYS E_ZAPART.
    intros D T D2 T2 L RNG RNG' m st d LB LBL FK ra ra2 sp tp fc lo B X st' d' m' LBL' fc'
      Hpre PIN Hpost HX HD2 HRA HS32 HCFG HAN HANT.
    destruct gziA_img as (I1 & I2).
    exact (GzDpostSeqAU.gz_call_pre_nextA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp rauxv_okA
             sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS
             L1 N_SYS N_ERRNO LP_APRES LP_XSYS E_ZAPART I1 I2 D T D2 T2 L RNG RNG' m st d LB LBL FK ra ra2 sp tp fc lo B X
             st' d' m' LBL' fc' Hpre PIN Hpost HX HD2 HRA HS32 HCFG HAN HANT).
  Qed.

   
  Lemma gziA_fp_after : forall D (sp tp : word) L RNG RNG' LB LBL LBL' FK (X : Z -> Prop) lo (m m' : mem) st' d' fc' B
      p (b : N),
    call_postA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
    GzCallAU.gz_fp0A AddrAUS.img_lo AddrAUS.img_hi L RNG lo -> ATOP <= lo ->
    GzStateBlkA.blk_isA (bmapA (DState.d_blocks d') LBL') b p 248 ->
    gz_fpA RNG' p /\ GzCallAU.gz_fp0A AddrAUS.img_lo AddrAUS.img_hi L RNG' lo.
  Proof using rc L3 L4.
    intros D sp tp L RNG RNG' LB LBL LBL' FK X lo m m' st' d' fc' B p b CP FP0 LOA BLK.
    pose proof CP as ((Q1 & Q2 & Q3 & Q4 & Q5 & _) & _).
    split.
    - destruct BLK as (k & Hk & Hka & Hks).
      assert (Hin : In k (LB ++ LBL')) by (apply in_or_app; right; exact (LibBlkMapA.bmapA_In _ _ _ _ Hk)).
      assert (INB : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL' FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
      destruct (L3 _ _ _ _ _ _ Q5 INB) as (KB0 & KBS & KB1).
      destruct (L4 _ _ _ _ _ k Q5 INB) as (R1 & R2).
      rewrite Hka in R1, R2.
      assert (NL : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p (LibBlkMapA.ab3_size k))).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      split.
      + exact (ExecF.rng_sub RNG' p (LibBlkMapA.ab3_size k) p 248 R1 (Z.le_refl p) ltac:(lia)).
      + exact (ExecF.rng_sub RNG' (shadow_of p) _ (shadow_of p) (Z.of_nat (nshz p 248)) R2 (Z.le_refl _) ltac:(lia)).
    - destruct gziA_img as (I1 & I2).
      exact (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L RNG RNG' lo I1 I2 LOA Q1 FP0).
  Qed.

  

   
  Hypothesis K_BLKSH : forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem)
      (L' : alayout) (RNG' : footprint) (s' : astateA) (LBs' : list ablock) (m' : mem) (k : ablk3) (a : Z),
    AHEAPS L RNG s LBs m -> AHEAPS L' RNG' s' LBs' m' ->
    In (GzCallAU.to_ablockS k) LBs -> In (GzCallAU.to_ablockS k) LBs' ->
    LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
    m' (wa (shadow_of a)) = m (wa (shadow_of a)).
  Hypothesis C_HEAP : GzCallAU.GZA_ACLIENT_HEAP aclientS.
  Hypothesis X_OFFH : GzCallAU.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis ID_EQ : GzCallAU.GZA_AHEAP_ID_EQ AHEAPS.
  Hypothesis FDK : GzLeafKeepAU.GZA_DEFREP_HEAP_KEEP gz_defrep.
  Hypothesis FIK : GzLeafKeepAU.GZA_INFREP_HEAP_KEEP gz_infrep.

   
  Lemma gziA_blks_pos : forall (m : mem) L p g, repA m L p g ->
    gz_in g = None -> gz_out g = None -> gz_strm g = GzNoStrm ->
    forall b k, In b (gz_blks g) -> L b = Some k -> 0 < LibBlkMapA.ab3_size k.
  Proof using rc.
    intros m L p g Hrep EI EO ES b k Hb Hk.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & (ks & Hks & _ & Sks) & _ & _ & _ & _ & _ & _ & (Hpb & _ & _ & Hmsg & _) & _).
    unfold gz_blks in Hb. rewrite EI, EO, ES in Hb. cbn [app gz_strm_blks] in Hb.
    destruct Hb as [E | [E | Hb]].
    - subst b. rewrite Hks in Hk. injection Hk as <-. lia.
    - subst b. destruct Hpb as (k' & Hk' & _ & Sk'). rewrite Hk' in Hk. injection Hk as <-. lia.
    - unfold GzLeafStateAU.msg_okA in Hmsg.
      destruct (gz_msg g) as [|b0 s] eqn:EM.
      + cbn in Hb. destruct Hb.
      + cbn in Hb. destruct Hb as [E | []]. subst b0. destruct Hmsg as (_ & (k' & Hk' & _ & Sk') & _).
        rewrite Hk' in Hk. injection Hk as <-. lia.
  Qed.

  Lemma gziA_same_blocks_refl : forall g, GzStateRebuildP.gz_same_blocks g g.
  Proof using rc.
    intros g. unfold GzStateRebuildP.gz_same_blocks.
    repeat split; first [reflexivity | left; reflexivity | right; reflexivity | idtac].
  Qed.

  Lemma gziA_rep_keep : forall D (sp tp : word) L RNG RNG' (s0 : astateA) LB LBL LBL' FK (X : Z -> Prop) lo
      (m m' : mem) st' (d d' : DSA) fc' B p g,
    AHEAPS L RNG s0 (GzCallAU.gz_blocksA LB LBL FK) m ->
    call_postA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
    tp = Z_to_bv 64 RATPA ->
    GzCallAU.gz_bkeepA d d' LBL X -> GzCallAU.gz_lkeepA d d' LBL LBL' ->
    LibBlkMapA.lbl_relA (DState.d_blocks d) LBL ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    (forall b k, In b (gz_blks g) -> bmapA (DState.d_blocks d) LBL b = Some k -> 0 < LibBlkMapA.ab3_size k) ->
    (forall b k a, In b (gz_blks g) -> bmapA (DState.d_blocks d) LBL b = Some k ->
       LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> ~ X a) ->
    repA m' (bmapA (DState.d_blocks d') LBL') p g
    /\ GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d') LBL') g LBL'.
  Proof using rc L3 C_APRES C_HEAP X_OFFH K_BLKSH ID_EQ FDK FIK.
    intros D sp tp L RNG RNG' s0 LB LBL LBL' FK X lo m m' st' d d' fc' B p g HA CP Etp BK LK REL Hrep HIH HPOS HXB.
    pose proof CP as ((Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & _) & _).
    pose proof HIH as (HND & HIN & HID).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & HL1 & HL2 & HL3 & HL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
    destruct Hs as (ks & Hks & Eks & Sks).
    assert (Hself : In (gz_self g) (gz_blks g)) by (unfold gz_blks; left; reflexivity).
    assert (INpre : forall k, In k LBL -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
      by (intros k Hk; unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hk).
    assert (INpost : forall k, In k LBL' -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL' FK))
      by (intros k Hk; unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hk).
    assert (OWNB : forall b, In b (GzStateBlkA.gz_ownedA g) -> In b (gz_blks g))
      by (intros b Hb; change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
     
    assert (BE : forall b k, In b (gz_blks g) -> bmapA (DState.d_blocks d) LBL b = Some k ->
              bmapA (DState.d_blocks d') LBL' b = Some k /\ In k LBL /\ In k LBL').
    { intros b k Hb Hk.
      assert (INk : In k LBL) by exact (LibBlkMapA.bmapA_In _ _ _ _ Hk).
      pose proof (LibBlkMapKeepA.bmapA_lookup _ _ b k REL Hk) as L0.
      destruct (BK b _ L0) as [LK1 | HW].
      - pose proof (LK b _ k L0 LK1 Hk) as INk'.
        destruct (LibBlkMapKeepA.lookup_bmapA _ _ b _ Q6 LK1) as (k' & Hk' & E1 & E2).
        cbn [fst snd] in E1, E2.
        assert (EK : k' = k).
        { apply (ID_EQ L RNG' (ModelA.psa_m st') (GzCallAU.gz_blocksA LB LBL' FK) m' k' k Q5);
            [exact (INpost k' (LibBlkMapA.bmapA_In _ _ _ _ Hk')) | exact (INpost k INk') | exact E1]. }
        subst k'. split; [exact Hk'|]. split; [exact INk | exact INk'].
      - exfalso. pose proof (HPOS b k Hb Hk) as P0.
        apply (HXB b k (LibBlkMapA.ab3_addr k) Hb Hk ltac:(lia)).
        apply (HW k INk eq_refl). lia. }
    assert (HLm : forall b0, b0 = gz_self g \/ In b0 (GzStateBlkA.gz_ownedA g) ->
              bmapA (DState.d_blocks d') LBL' b0 = bmapA (DState.d_blocks d) LBL b0).
    { intros b0 Hb0.
      assert (Hb : In b0 (gz_blks g)) by (destruct Hb0 as [E | Ho]; [subst b0; exact Hself | exact (OWNB b0 Ho)]).
      destruct (HIN b0 Hb) as (k & Hk & _). rewrite Hk. exact (proj1 (BE b0 k Hb Hk)). }
     
    assert (KB : forall b k a, In b (gz_blks g) -> bmapA (DState.d_blocks d) LBL b = Some k ->
              LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
              (m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None))
              /\ m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros b k a Hb Hk Ha. destruct (BE b k Hb Hk) as (_ & INk & INk').
      destruct (L3 _ _ _ _ _ _ HA (INpre k INk)) as (K0 & K1 & K2).
      split.
      - apply (C_APRES _ (bv_unsigned sp) _ m m' a Q7);
          [| exact (C_HEAP _ _ a k (INpre k INk) Ha) |].
        { pose proof (@ATOP_hi rc) as AHI.
          assert (E47 : 2 ^ 47 = 140737488355328) by reflexivity.
          assert (E64 : 2 ^ 64 = 18446744073709551616) by reflexivity.
          destruct k as [[pk Ak] nk].
          cbn [GzCallAU.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in *.
          lia. }
        intros [Hx | Hxs]; [exact (HXB b k a Hb Hk Ha Hx)|].
        rewrite Etp in Hxs. destruct k as [[pk Ak] nk].
        apply (X_OFFH L RNG s0 _ m (GzCallAU.to_ablockS (pk, Ak, nk)) a HA (INpre _ INk)); [| exact Hxs].
        cbn [GzCallAU.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in *. lia.
      - exact (K_BLKSH L RNG s0 _ m L RNG' (ModelA.psa_m st') _ m' k a HA Q5 (INpre k INk) (INpost k INk') Ha). }
    assert (KSB : forall a, p <= a < p + 248 ->
              (m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None))
              /\ m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros a Ha. exact (KB (gz_self g) ks a Hself Hks ltac:(lia)). }
    assert (KOB : forall a, GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL) (GzStateBlkA.gz_ownedA g) a ->
              (m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None))
              /\ m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros a (b & k & Hb & Hk & Ha). exact (KB b k a (OWNB b Hb) Hk Ha). }
    split.
    - apply (GzLeafKeepAU.gzrepA_rebuild_dropK gz_defrep gz_infrep m m' _ _ p g g pa ma ia oa nx st0 jk hw ef rs fn ni no
               ao pad1 pad2 zr1 zr2 FDK FIK Hrep (gziA_same_blocks_refl g) HLm Hrest Hrg Hbf Hmd HL1 HL2 HL3 HL4).
      + intros a [Ha | Ha] Hw; [exact (proj2 (proj1 (KSB a Ha)) Hw) | exact (proj2 (proj1 (KOB a Ha)) Hw)].
      + split; [| split].
        * intros a [Ha | Ha] _; [exact (proj1 (proj1 (KSB a Ha))) | exact (proj1 (proj1 (KOB a Ha)))].
        * intros a [Ha | Ha]; [exact (proj2 (KSB a Ha)) | exact (proj2 (KOB a Ha))].
        * intros b k Hb Hk. pose proof (HPOS b k (OWNB b Hb) Hk) as P0.
          exact (proj2 (KB b k (LibBlkMapA.ab3_addr k) (OWNB b Hb) Hk ltac:(lia))).
      + apply (GzLeafKeepAU.rw_cells_agree_wkA m m' p _ Hc).
        * intros a Ha Hw. cbv beta in Ha. change (Z.of_nat (cells_size (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs
            fn ni no ao pad1 pad2 zr1 zr2))) with 248 in Ha. exact (proj2 (proj1 (KSB a Ha)) Hw).
        * intros a Ha. change (Z.of_nat (cells_size (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1
            pad2 zr1 zr2))) with 248 in Ha. exact (proj1 (proj1 (KSB a Ha))).
    - split; [exact HND|]. split.
      + intros b Hb. destruct (HIN b Hb) as (k & Hk & _). destruct (BE b k Hb Hk) as (Hk' & _ & INk').
        exists k. split; [exact Hk' | exact INk'].
      + intros b1 b2 k1 k2 Hb1 Hb2 H1 H2 E.
        destruct (HIN b1 Hb1) as (k1' & Hk1 & _). destruct (HIN b2 Hb2) as (k2' & Hk2 & _).
        rewrite (proj1 (BE b1 k1' Hb1 Hk1)) in H1. rewrite (proj1 (BE b2 k2' Hb2 Hk2)) in H2.
        injection H1 as <-. injection H2 as <-.
        exact (HID b1 b2 k1' k2' Hb1 Hb2 Hk1 Hk2 E).
  Qed.

  

  Lemma gziA_rep_keep_be : forall D (sp tp : word) L RNG RNG' (s0 : astateA) LB LBL LBL' FK (X : Z -> Prop) lo
      (m m' : mem) st' (Lm Lm' : N -> option ablk3) (d' : DSA) fc' B p g,
    AHEAPS L RNG s0 (GzCallAU.gz_blocksA LB LBL FK) m ->
    call_postA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
    tp = Z_to_bv 64 RATPA ->
    (forall b k, In b (gz_blks g) -> Lm b = Some k -> Lm' b = Some k /\ In k LBL /\ In k LBL') ->
    repA m Lm p g ->
    GzStateBlkA.gz_in_heapA Lm g LBL ->
    (forall b k, In b (gz_blks g) -> Lm b = Some k -> 0 < LibBlkMapA.ab3_size k) ->
    (forall b k a, In b (gz_blks g) -> Lm b = Some k ->
       LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> ~ X a) ->
    repA m' Lm' p g
    /\ GzStateBlkA.gz_in_heapA Lm' g LBL'.
  Proof using rc L3 C_APRES C_HEAP X_OFFH K_BLKSH FDK FIK.
    intros D sp tp L RNG RNG' s0 LB LBL LBL' FK X lo m m' st' Lm Lm' d' fc' B p g HA CP Etp BE Hrep HIH HPOS HXB.
    pose proof CP as ((Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & _) & _).
    pose proof HIH as (HND & HIN & HID).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & HL1 & HL2 & HL3 & HL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
    destruct Hs as (ks & Hks & Eks & Sks).
    assert (Hself : In (gz_self g) (gz_blks g)) by (unfold gz_blks; left; reflexivity).
    assert (INpre : forall k, In k LBL -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
      by (intros k Hk; unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hk).
    assert (INpost : forall k, In k LBL' -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL' FK))
      by (intros k Hk; unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hk).
    assert (OWNB : forall b, In b (GzStateBlkA.gz_ownedA g) -> In b (gz_blks g))
      by (intros b Hb; change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
    assert (HLm : forall b0, b0 = gz_self g \/ In b0 (GzStateBlkA.gz_ownedA g) -> Lm' b0 = Lm b0).
    { intros b0 Hb0.
      assert (Hb : In b0 (gz_blks g)) by (destruct Hb0 as [E | Ho]; [subst b0; exact Hself | exact (OWNB b0 Ho)]).
      destruct (HIN b0 Hb) as (k & Hk & _). rewrite Hk. exact (proj1 (BE b0 k Hb Hk)). }
    assert (KB : forall b k a, In b (gz_blks g) -> Lm b = Some k ->
              LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
              (m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None))
              /\ m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros b k a Hb Hk Ha. destruct (BE b k Hb Hk) as (_ & INk & INk').
      destruct (L3 _ _ _ _ _ _ HA (INpre k INk)) as (K0 & K1 & K2).
      split.
      - apply (C_APRES _ (bv_unsigned sp) _ m m' a Q7);
          [| exact (C_HEAP _ _ a k (INpre k INk) Ha) |].
        { pose proof (@ATOP_hi rc) as AHI.
          assert (E47 : 2 ^ 47 = 140737488355328) by reflexivity.
          assert (E64 : 2 ^ 64 = 18446744073709551616) by reflexivity.
          destruct k as [[pk Ak] nk].
          cbn [GzCallAU.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in *.
          lia. }
        intros [Hx | Hxs]; [exact (HXB b k a Hb Hk Ha Hx)|].
        rewrite Etp in Hxs. destruct k as [[pk Ak] nk].
        apply (X_OFFH L RNG s0 _ m (GzCallAU.to_ablockS (pk, Ak, nk)) a HA (INpre _ INk)); [| exact Hxs].
        cbn [GzCallAU.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in *. lia.
      - exact (K_BLKSH L RNG s0 _ m L RNG' (ModelA.psa_m st') _ m' k a HA Q5 (INpre k INk) (INpost k INk') Ha). }
    assert (KSB : forall a, p <= a < p + 248 ->
              (m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None))
              /\ m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros a Ha. exact (KB (gz_self g) ks a Hself Hks ltac:(lia)). }
    assert (KOB : forall a, GzStateBlkA.gz_blks_fpA Lm (GzStateBlkA.gz_ownedA g) a ->
              (m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None))
              /\ m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros a (b & k & Hb & Hk & Ha). exact (KB b k a (OWNB b Hb) Hk Ha). }
    split.
    - apply (GzLeafKeepAU.gzrepA_rebuild_dropK gz_defrep gz_infrep m m' _ _ p g g pa ma ia oa nx st0 jk hw ef rs fn ni no
               ao pad1 pad2 zr1 zr2 FDK FIK Hrep (gziA_same_blocks_refl g) HLm Hrest Hrg Hbf Hmd HL1 HL2 HL3 HL4).
      + intros a [Ha | Ha] Hw; [exact (proj2 (proj1 (KSB a Ha)) Hw) | exact (proj2 (proj1 (KOB a Ha)) Hw)].
      + split; [| split].
        * intros a [Ha | Ha] _; [exact (proj1 (proj1 (KSB a Ha))) | exact (proj1 (proj1 (KOB a Ha)))].
        * intros a [Ha | Ha]; [exact (proj2 (KSB a Ha)) | exact (proj2 (KOB a Ha))].
        * intros b k Hb Hk. pose proof (HPOS b k (OWNB b Hb) Hk) as P0.
          exact (proj2 (KB b k (LibBlkMapA.ab3_addr k) (OWNB b Hb) Hk ltac:(lia))).
      + apply (GzLeafKeepAU.rw_cells_agree_wkA m m' p _ Hc).
        * intros a Ha Hw. cbv beta in Ha. change (Z.of_nat (cells_size (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs
            fn ni no ao pad1 pad2 zr1 zr2))) with 248 in Ha. exact (proj2 (proj1 (KSB a Ha)) Hw).
        * intros a Ha. change (Z.of_nat (cells_size (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1
            pad2 zr1 zr2))) with 248 in Ha. exact (proj1 (proj1 (KSB a Ha))).
    - split; [exact HND|]. split.
      + intros b Hb. destruct (HIN b Hb) as (k & Hk & _). destruct (BE b k Hb Hk) as (Hk' & _ & INk').
        exists k. split; [exact Hk' | exact INk'].
      + intros b1 b2 k1 k2 Hb1 Hb2 H1 H2 E.
        destruct (HIN b1 Hb1) as (k1' & Hk1 & _). destruct (HIN b2 Hb2) as (k2' & Hk2 & _).
        rewrite (proj1 (BE b1 k1' Hb1 Hk1)) in H1. rewrite (proj1 (BE b2 k2' Hb2 Hk2)) in H2.
        injection H1 as <-. injection H2 as <-.
        exact (HID b1 b2 k1' k2' Hb1 Hb2 Hk1 Hk2 E).
  Qed.

   
  Lemma gziA_heap_cells_keep : forall D (sp tp : word) L RNG RNG' (s0 : astateA) LB LBL LBL' FK (X : Z -> Prop) lo
      (m m' : mem) st' (d' : DSA) fc' B (k : ablk3) (A : Z) (cs : list cell),
    AHEAPS L RNG s0 (GzCallAU.gz_blocksA LB LBL FK) m ->
    call_postA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
    tp = Z_to_bv 64 RATPA -> In k LBL ->
    LibBlkMapA.ab3_addr k <= A -> A + Z.of_nat (cells_size cs) <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ X a) ->
    rw_cells psegsAUS m A cs -> rw_cells psegsAUS m' A cs.
  Proof using rc L3 C_APRES C_HEAP X_OFFH.
    intros D sp tp L RNG RNG' s0 LB LBL LBL' FK X lo m m' st' d' fc' B k A cs HA CP Etp INk K0 K1 HXk Hc.
    pose proof CP as ((Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & _) & _).
    assert (INpre : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact INk).
    destruct (L3 _ _ _ _ _ _ HA INpre) as (B0 & B1 & B2).
    assert (KA : forall a, A <= a < A + Z.of_nat (cells_size cs) ->
                   m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)).
    { intros a Ha.
      assert (Hak : LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) by lia.
      apply (C_APRES _ (bv_unsigned sp) _ m m' a Q7);
        [| exact (C_HEAP _ _ a k INpre Hak) |].
      { pose proof (@ATOP_hi rc) as AHI.
        assert (E47 : 2 ^ 47 = 140737488355328) by reflexivity.
        assert (E64 : 2 ^ 64 = 18446744073709551616) by reflexivity.
        destruct k as [[pk Ak] nk].
        cbn [GzCallAU.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in *.
        lia. }
      intros [Hx | Hxs]; [exact (HXk a Ha Hx)|].
      rewrite Etp in Hxs. destruct k as [[pk Ak] nk].
      apply (X_OFFH L RNG s0 _ m (GzCallAU.to_ablockS (pk, Ak, nk)) a HA INpre); [| exact Hxs].
      cbn [GzCallAU.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in *. lia. }
    apply (GzLeafKeepAU.rw_cells_agree_wkA m m' A cs Hc).
    - intros a Ha Hw. cbv beta in Ha. exact (proj2 (KA a Ha) Hw).
    - intros a Ha. cbv beta in Ha. exact (proj1 (KA a Ha)).
  Qed.

  

  Lemma gziA_rep_in0 : forall (m m' : mem) L p g,
    repA m L p g -> gz_in g = None -> gz_out g = None -> gz_strm g = GzNoStrm -> GzStateP.gz_bufs g = false ->
    gz_avail_in g = 0 ->
    (forall b k, In b (gz_blks g) -> L b = Some k -> amem_rng (LibBlkMapA.ab3_addr k) (LibBlkMapA.ab3_size k)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(p + 48, p + 56)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
    rw_cells psegsAUS m' (p + 48) [C8 (Z_to_bv 64 0)] ->
    repA m' L p g.
  Proof using rc FDK FIK.
    intros m m' L p g Hrep EI EO ES HB0 AV0 AMB MU WM C0.
    pose proof (gziA_blks_pos m L p g Hrep EI EO ES) as POS.
    assert (OWNB : forall b, In b (GzStateBlkA.gz_ownedA g) -> In b (gz_blks g))
      by (intros b Hb; change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & HL1 & HL2 & HL3 & HL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
    pose proof BLK as (AL & _ & RV).
    assert (P47 : 2 ^ 47 = 140737488355328) by reflexivity.
    assert (P64 : 2 ^ 64 = 18446744073709551616) by reflexivity.
    assert (RW : amem_rng (p + 48) 8) by (unfold amem_rng in *; lia).
     
    assert (AG : forall a, 0 <= a < 2 ^ 64 -> ~ (p + 48 <= a < p + 56) -> m' (wa a) = m (wa a)).
    { intros a Ha HN. apply MU. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. rewrite wa_unsigned by lia. split; [exact HN | exact I]. }
     
    assert (SHK : forall a n x, amem_rng a n -> a <= x < a + n -> m' (wa (shadow_of x)) = m (wa (shadow_of x))).
    { intros a n x Ha Hx. apply AG.
      - unfold amem_rng, shadow_of, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia.
      - intros HH. apply (shadow_apart a n (p + 48) 8 x Ha RW Hx). lia. }
     
    assert (EF : firstn 9 (GzStateP.gz_cells g pa ma 0 oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
                 = firstn 9 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
      by reflexivity.
    assert (ES' : skipn 10 (GzStateP.gz_cells g pa ma 0 oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
                  = skipn 10 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
      by (unfold GzStateP.gz_cells; rewrite AV0; reflexivity).
    change (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) with
      (firstn 9 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
       ++ GzStateP.c8 ia :: skipn 10 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
      in Hc.
    destruct (GzWalkKitP.gzk_cells_split psegsAUS m p _ _ _ Hc) as (Q1 & _ & Q3).
    change (Z.of_nat (cells_size (firstn 9 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
      zr1 zr2)))) with 48 in Q3.
    change (Z.of_nat (csize (GzStateP.c8 ia))) with 8 in Q3.
    assert (Hc' : rw_cells psegsAUS m' p (GzStateP.gz_cells g pa ma 0 oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
    { change (GzStateP.gz_cells g pa ma 0 oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) with
        (firstn 9 (GzStateP.gz_cells g pa ma 0 oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
         ++ C8 (Z_to_bv 64 0) :: skipn 10 (GzStateP.gz_cells g pa ma 0 oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1
                                             zr2)).
      rewrite EF, ES'.
      apply GzWalkKitP.gzk_cells_join.
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS [(p + 48, p + 56)] m m' p _ Q1 MU WM).
        change (Z.of_nat (cells_size (firstn 9 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
          zr1 zr2)))) with 48.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [lia | exact I].
      - change (Z.of_nat (cells_size (firstn 9 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
          zr1 zr2)))) with 48.
        exact C0.
      - change (Z.of_nat (cells_size (firstn 9 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
          zr1 zr2)))) with 48.
        change (Z.of_nat (csize (C8 (Z_to_bv 64 0)))) with 8.
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS [(p + 48, p + 56)] m m' (p + 48 + 8) _ Q3 MU WM).
        change (Z.of_nat (cells_size (skipn 10 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1
          pad2 zr1 zr2)))) with 192.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [lia | exact I]. }
     
    assert (Hrest0 : GzLeafStateAU.gzrestA gz_defrep gz_infrep m L p g pa ma 0 oa).
    { destruct Hrest as (R1 & R2 & R3 & R4 & R5 & R6).
      split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
      split; [intros HB; rewrite HB0 in HB; discriminate HB | exact R6]. }
    apply (GzLeafKeepAU.gzrepA_rebuild_dropK gz_defrep gz_infrep m m' L L p g g pa ma 0 oa nx st0 jk hw ef rs fn ni no ao
             pad1 pad2 zr1 zr2 FDK FIK Hrep (gziA_same_blocks_refl g) (fun _ _ => eq_refl) Hrest0 Hrg Hbf Hmd
             HL1 HL2 HL3 HL4 (GzLeafKeepAU.gz_wkeepA_of_wmono _ m m' WM)).
    - split; [| split].
      + intros a Ha HW. destruct Ha as [Ha | (b & k & Hb & Hk & Ha)].
        * pose proof RV as RV'. unfold amem_rng, SHB, HIGHMEM_LO in RV'.
          apply AG; [lia|]. intros HH. apply HW. unfold GzStateP.gz_state_w. lia.
        * pose proof (AMB b k (OWNB b Hb) Hk) as RA. pose proof (Hap b k Hb Hk) as AP.
          unfold amem_rng, SHB, HIGHMEM_LO in RA.
          apply AG; lia.
      + intros a [Ha | (b & k & Hb & Hk & Ha)].
        * exact (SHK p 248 a RV Ha).
        * exact (SHK _ _ a (AMB b k (OWNB b Hb) Hk) Ha).
      + intros b k Hb Hk. pose proof (POS b k (OWNB b Hb) Hk) as P0.
        apply (SHK (LibBlkMapA.ab3_addr k) (LibBlkMapA.ab3_size k) (LibBlkMapA.ab3_addr k) (AMB b k (OWNB b Hb) Hk)).
        lia.
    - exact Hc'.
  Qed.

   
  Lemma gziA_rep_inv : forall (m m' : mem) L p g (v : Z),
    repA m L p g -> gz_in g = None -> gz_out g = None -> gz_strm g = GzNoStrm -> GzStateP.gz_bufs g = false ->
    gz_avail_in g = 0 ->
    (forall b k, In b (gz_blks g) -> L b = Some k -> amem_rng (LibBlkMapA.ab3_addr k) (LibBlkMapA.ab3_size k)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(p + 48, p + 56)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
    rw_cells psegsAUS m' (p + 48) [C8 (Z_to_bv 64 v)] ->
    repA m' L p g.
  Proof using rc FDK FIK.
    intros m m' L p g v Hrep EI EO ES HB0 AV0 AMB MU WM C0.
    pose proof (gziA_blks_pos m L p g Hrep EI EO ES) as POS.
    assert (OWNB : forall b, In b (GzStateBlkA.gz_ownedA g) -> In b (gz_blks g))
      by (intros b Hb; change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & HL1 & HL2 & HL3 & HL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
    pose proof BLK as (AL & _ & RV).
    assert (P47 : 2 ^ 47 = 140737488355328) by reflexivity.
    assert (P64 : 2 ^ 64 = 18446744073709551616) by reflexivity.
    assert (RW : amem_rng (p + 48) 8) by (unfold amem_rng in *; lia).
    assert (AG : forall a, 0 <= a < 2 ^ 64 -> ~ (p + 48 <= a < p + 56) -> m' (wa a) = m (wa a)).
    { intros a Ha HN. apply MU. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. rewrite wa_unsigned by lia. split; [exact HN | exact I]. }
    assert (SHK : forall a n x, amem_rng a n -> a <= x < a + n -> m' (wa (shadow_of x)) = m (wa (shadow_of x))).
    { intros a n x Ha Hx. apply AG.
      - unfold amem_rng, shadow_of, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia.
      - intros HH. apply (shadow_apart a n (p + 48) 8 x Ha RW Hx). lia. }
    assert (EF : firstn 9 (GzStateP.gz_cells g pa ma v oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
                 = firstn 9 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
      by reflexivity.
    assert (ES' : skipn 10 (GzStateP.gz_cells g pa ma v oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
                  = skipn 10 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
      by (unfold GzStateP.gz_cells; rewrite AV0; reflexivity).
    change (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) with
      (firstn 9 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
       ++ GzStateP.c8 ia :: skipn 10 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
      in Hc.
    destruct (GzWalkKitP.gzk_cells_split psegsAUS m p _ _ _ Hc) as (Q1 & _ & Q3).
    change (Z.of_nat (cells_size (firstn 9 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
      zr1 zr2)))) with 48 in Q3.
    change (Z.of_nat (csize (GzStateP.c8 ia))) with 8 in Q3.
    assert (Hc' : rw_cells psegsAUS m' p (GzStateP.gz_cells g pa ma v oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
    { change (GzStateP.gz_cells g pa ma v oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) with
        (firstn 9 (GzStateP.gz_cells g pa ma v oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
         ++ C8 (Z_to_bv 64 v) :: skipn 10 (GzStateP.gz_cells g pa ma v oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1
                                             zr2)).
      rewrite EF, ES'.
      apply GzWalkKitP.gzk_cells_join.
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS [(p + 48, p + 56)] m m' p _ Q1 MU WM).
        change (Z.of_nat (cells_size (firstn 9 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
          zr1 zr2)))) with 48.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [lia | exact I].
      - change (Z.of_nat (cells_size (firstn 9 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
          zr1 zr2)))) with 48.
        exact C0.
      - change (Z.of_nat (cells_size (firstn 9 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
          zr1 zr2)))) with 48.
        change (Z.of_nat (csize (C8 (Z_to_bv 64 v)))) with 8.
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS [(p + 48, p + 56)] m m' (p + 48 + 8) _ Q3 MU WM).
        change (Z.of_nat (cells_size (skipn 10 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1
          pad2 zr1 zr2)))) with 192.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [lia | exact I]. }
    assert (Hrest0 : GzLeafStateAU.gzrestA gz_defrep gz_infrep m L p g pa ma v oa).
    { destruct Hrest as (R1 & R2 & R3 & R4 & R5 & R6).
      split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
      split; [intros HB; rewrite HB0 in HB; discriminate HB | exact R6]. }
    apply (GzLeafKeepAU.gzrepA_rebuild_dropK gz_defrep gz_infrep m m' L L p g g pa ma v oa nx st0 jk hw ef rs fn ni no ao
             pad1 pad2 zr1 zr2 FDK FIK Hrep (gziA_same_blocks_refl g) (fun _ _ => eq_refl) Hrest0 Hrg Hbf Hmd
             HL1 HL2 HL3 HL4 (GzLeafKeepAU.gz_wkeepA_of_wmono _ m m' WM)).
    - split; [| split].
      + intros a Ha HW. destruct Ha as [Ha | (b & k & Hb & Hk & Ha)].
        * pose proof RV as RV'. unfold amem_rng, SHB, HIGHMEM_LO in RV'.
          apply AG; [lia|]. intros HH. apply HW. unfold GzStateP.gz_state_w. lia.
        * pose proof (AMB b k (OWNB b Hb) Hk) as RA. pose proof (Hap b k Hb Hk) as AP.
          unfold amem_rng, SHB, HIGHMEM_LO in RA.
          apply AG; lia.
      + intros a [Ha | (b & k & Hb & Hk & Ha)].
        * exact (SHK p 248 a RV Ha).
        * exact (SHK _ _ a (AMB b k (OWNB b Hb) Hk) Ha).
      + intros b k Hb Hk. pose proof (POS b k (OWNB b Hb) Hk) as P0.
        apply (SHK (LibBlkMapA.ab3_addr k) (LibBlkMapA.ab3_size k) (LibBlkMapA.ab3_addr k) (AMB b k (OWNB b Hb) Hk)).
        lia.
    - exact Hc'.
  Qed.

  

  Lemma gziA_rep_outv : forall (m m' : mem) L p g (v : Z),
    repA m L p g -> gz_in g = None -> gz_out g = None -> gz_strm g = GzNoStrm -> GzStateP.gz_bufs g = false ->
    GzStateP.gz_rd g = false ->
    (forall b k, In b (gz_blks g) -> L b = Some k -> amem_rng (LibBlkMapA.ab3_addr k) (LibBlkMapA.ab3_size k)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(p + 56, p + 64)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
    rw_cells psegsAUS m' (p + 56) [C8 (Z_to_bv 64 v)] ->
    repA m' L p g.
  Proof using rc FDK FIK.
    intros m m' L p g v Hrep EI EO ES HB0 RD AMB MU WM C0.
    pose proof (gziA_blks_pos m L p g Hrep EI EO ES) as POS.
    assert (OWNB : forall b, In b (GzStateBlkA.gz_ownedA g) -> In b (gz_blks g))
      by (intros b Hb; change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & HL1 & HL2 & HL3 & HL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
    pose proof BLK as (AL & _ & RV).
    assert (P47 : 2 ^ 47 = 140737488355328) by reflexivity.
    assert (P64 : 2 ^ 64 = 18446744073709551616) by reflexivity.
    assert (RW : amem_rng (p + 56) 8) by (unfold amem_rng in *; lia).
    assert (AG : forall a, 0 <= a < 2 ^ 64 -> ~ (p + 56 <= a < p + 64) -> m' (wa a) = m (wa a)).
    { intros a Ha HN. apply MU. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. rewrite wa_unsigned by lia. split; [exact HN | exact I]. }
    assert (SHK : forall a n x, amem_rng a n -> a <= x < a + n -> m' (wa (shadow_of x)) = m (wa (shadow_of x))).
    { intros a n x Ha Hx. apply AG.
      - unfold amem_rng, shadow_of, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia.
      - intros HH. apply (shadow_apart a n (p + 56) 8 x Ha RW Hx). lia. }
     
    assert (NL : GzStateP.gz_next_live g = false) by (unfold GzStateP.gz_next_live; rewrite RD, HB0; reflexivity).
    assert (HD : GzStateP.gz_has_def g = false) by (unfold GzStateP.gz_has_def; rewrite ES; reflexivity).
    assert (EF : firstn 10 (GzStateP.gz_cells g pa ma ia v nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
                 = firstn 10 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
      by (unfold GzStateP.gz_cells; rewrite NL; reflexivity).
    assert (ES' : skipn 11 (GzStateP.gz_cells g pa ma ia v nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
                  = skipn 11 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
      by (unfold GzStateP.gz_cells; rewrite HD; reflexivity).
    assert (EC : GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                 = firstn 10 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
                   ++ GzStateP.c8 oa :: skipn 11 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
                                                    zr1 zr2))
      by reflexivity.
    rewrite EC in Hc.
    destruct (GzWalkKitP.gzk_cells_split psegsAUS m p _ _ _ Hc) as (Q1 & _ & Q3).
    assert (S10 : Z.of_nat (cells_size (firstn 10 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1
                    pad2 zr1 zr2))) = 56)
      by reflexivity.
    assert (S11 : Z.of_nat (cells_size (skipn 11 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1
                    pad2 zr1 zr2))) = 184)
      by reflexivity.
    rewrite S10 in Q3. change (Z.of_nat (csize (GzStateP.c8 oa))) with 8 in Q3.
    assert (Hc' : rw_cells psegsAUS m' p (GzStateP.gz_cells g pa ma ia v nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
    { assert (EC' : GzStateP.gz_cells g pa ma ia v nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                    = firstn 10 (GzStateP.gz_cells g pa ma ia v nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
                      ++ C8 (Z_to_bv 64 v) :: skipn 11 (GzStateP.gz_cells g pa ma ia v nx st0 jk hw ef rs fn ni no ao pad1
                                                          pad2 zr1 zr2))
        by reflexivity.
      rewrite EC', EF, ES'.
      apply GzWalkKitP.gzk_cells_join.
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS [(p + 56, p + 64)] m m' p _ Q1 MU WM).
        rewrite S10. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [lia | exact I].
      - rewrite S10. exact C0.
      - rewrite S10. change (Z.of_nat (csize (C8 (Z_to_bv 64 v)))) with 8.
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS [(p + 56, p + 64)] m m' (p + 56 + 8) _ Q3 MU WM).
        rewrite S11. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [lia | exact I]. }
    assert (Hrest0 : GzLeafStateAU.gzrestA gz_defrep gz_infrep m L p g pa ma ia v).
    { destruct Hrest as (R1 & R2 & R3 & R4 & R5 & R6).
      split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
      split; [intros HB; rewrite HB0 in HB; discriminate HB | exact R6]. }
    apply (GzLeafKeepAU.gzrepA_rebuild_dropK gz_defrep gz_infrep m m' L L p g g pa ma ia v nx st0 jk hw ef rs fn ni no ao
             pad1 pad2 zr1 zr2 FDK FIK Hrep (gziA_same_blocks_refl g) (fun _ _ => eq_refl) Hrest0 Hrg Hbf Hmd
             HL1 HL2 HL3 HL4 (GzLeafKeepAU.gz_wkeepA_of_wmono _ m m' WM)).
    - split; [| split].
      + intros a Ha HW. destruct Ha as [Ha | (b & k & Hb & Hk & Ha)].
        * pose proof RV as RV'. unfold amem_rng, SHB, HIGHMEM_LO in RV'.
          apply AG; [lia|]. intros HH. apply HW. unfold GzStateP.gz_state_w. lia.
        * pose proof (AMB b k (OWNB b Hb) Hk) as RA. pose proof (Hap b k Hb Hk) as AP.
          unfold amem_rng, SHB, HIGHMEM_LO in RA.
          apply AG; lia.
      + intros a [Ha | (b & k & Hb & Hk & Ha)].
        * exact (SHK p 248 a RV Ha).
        * exact (SHK _ _ a (AMB b k (OWNB b Hb) Hk) Ha).
      + intros b k Hb Hk. pose proof (POS b k (OWNB b Hb) Hk) as P0.
        apply (SHK (LibBlkMapA.ab3_addr k) (LibBlkMapA.ab3_size k) (LibBlkMapA.ab3_addr k) (AMB b k (OWNB b Hb) Hk)).
        lia.
    - exact Hc'.
  Qed.

  

  Lemma gziA_rep_pads : forall (m m' : mem) (L L' : N -> option ablk3) p g (z1 z2 : list byte),
    repA m L p g -> gz_strm g = GzNoStrm -> GzStateP.gz_bufs g = false ->
    (forall b0, b0 = gz_self g \/ In b0 (GzStateBlkA.gz_ownedA g) -> L' b0 = L b0) ->
    GzLeafKeepAU.gz_wkeepA (fun a => p <= a < p + 248 \/ GzStateBlkA.gz_blks_fpA L (GzStateBlkA.gz_ownedA g) a) m m' ->
    (forall a, p <= a < p + 248 \/ GzStateBlkA.gz_blks_fpA L (GzStateBlkA.gz_ownedA g) a ->
       ~ (p + 148 <= a < p + 160) -> ~ (p + 172 <= a < p + 248) -> m' (wa a) = m (wa a)) ->
    (forall a, p <= a < p + 248 \/ GzStateBlkA.gz_blks_fpA L (GzStateBlkA.gz_ownedA g) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))) ->
    length z1 = 12%nat -> length z2 = 76%nat ->
    rw_cells psegsAUS m' (p + 148) [CB 12 z1] -> rw_cells psegsAUS m' (p + 172) [CB 76 z2] ->
    repA m' L' p g.
  Proof using rc.
    intros m m' L L' p g z1 z2 Hrep STR BUF HLm WK AG SH LZ1 LZ2 C1 C2.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & Hs & Hc & HL1 & HL2 & HL3 & HL4 & Hrg & Hrest & Hbf & Hmd & Hap & (AL & SZ & RV)).
    pose proof (rw_cells_bound psegsAUS _ _ _ Hc) as [B0 B1].
     
    assert (OWNAP : forall a, GzStateBlkA.gz_blks_fpA L (GzStateBlkA.gz_ownedA g) a -> ~ (p <= a < p + 248)).
    { intros a (b & k & Hb & Hk & Ha) Hp. pose proof (Hap b k Hb Hk) as AP. lia. }
    assert (AGO : forall b k x, In b (GzStateBlkA.gz_ownedA g) -> L b = Some k ->
                    LibBlkMapA.ab3_addr k <= x < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
                    m' (wa x) = m (wa x) /\ m' (wa (shadow_of x)) = m (wa (shadow_of x))).
    { intros b k x Hb Hk Hx.
      assert (Hf : GzStateBlkA.gz_blks_fpA L (GzStateBlkA.gz_ownedA g) x) by (exists b, k; auto).
      pose proof (OWNAP x Hf) as NP.
      split; [apply AG; [right; exact Hf | lia | lia] | apply SH; right; exact Hf]. }
    assert (WKO : forall b k x, In b (GzStateBlkA.gz_ownedA g) -> L b = Some k ->
                    LibBlkMapA.ab3_addr k <= x < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
                    wview psegsAUS m (wa x) <> None -> wview psegsAUS m' (wa x) <> None).
    { intros b k x Hb Hk Hx Hw. apply (WK x); [right; exists b, k; auto | exact Hw]. }
    exists pa, ma, ia, oa, nx, st0, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, z1, z2.
    split.
    { destruct Hs as (k & Hk & HA & Hn). exists k. rewrite (HLm _ (or_introl eq_refl)). auto. }
    split.
    {  
      set (Lc := GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in Hc.
      assert (EL : Lc = firstn 28 Lc ++ CB 12 zr1 :: firstn 2 (skipn 29 Lc) ++ [CB 76 zr2]) by reflexivity.
      assert (EN : GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 z1 z2
                   = firstn 28 Lc ++ CB 12 z1 :: firstn 2 (skipn 29 Lc) ++ [CB 76 z2]) by reflexivity.
      assert (S0 : Z.of_nat (cells_size (firstn 28 Lc)) = 148) by reflexivity.
      assert (S1 : Z.of_nat (cells_size (firstn 2 (skipn 29 Lc))) = 12) by reflexivity.
      rewrite EL in Hc. rewrite EN.
      destruct (GzWalkKitP.gzk_cells_split psegsAUS m p (firstn 28 Lc) (CB 12 zr1) _ Hc) as (Q0 & _ & R1).
      rewrite S0 in R1. change (Z.of_nat (csize (CB 12 zr1))) with 12 in R1.
      destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsAUS m _ _ _) R1)
        as (Q1 & _).
      apply GzWalkKitP.gzk_cells_join.
      - apply (GzLeafKeepAU.rw_cells_agree_wkA m m' p _ Q0).
        + intros a Ha Hw. cbv beta in Ha. rewrite S0 in Ha. apply (WK a); [left; lia | exact Hw].
        + intros a Ha. rewrite S0 in Ha. apply AG; [left; lia | lia | lia].
      - rewrite S0. exact C1.
      - rewrite S0. change (Z.of_nat (csize (CB 12 z1))) with 12.
        apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsAUS m' _ _ _)).
        split.
        + apply (GzLeafKeepAU.rw_cells_agree_wkA m m' (p + 148 + 12) _ Q1).
          * intros a Ha Hw. cbv beta in Ha. rewrite S1 in Ha. apply (WK a); [left; lia | exact Hw].
          * intros a Ha. rewrite S1 in Ha. apply AG; [left; lia | lia | lia].
        + rewrite S1. replace (p + 148 + 12 + 12) with (p + 172) by lia. exact C2. }
    split; [exact HL1|]. split; [exact HL2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact Hrg|].
    split.
    {  
      destruct Hrest as (PB & PC & PSH & MO & BF & SO).
      assert (Hpb : In (gz_path_blk g) (GzStateBlkA.gz_ownedA g)).
      { unfold GzStateBlkA.gz_ownedA, gz_blks. simpl. left. reflexivity. }
      destruct PB as (kp & Hkp & Ekp & Nkp).
      assert (CS : Z.of_nat (cells_size [CB (length (gz_path g) + 1) (GzStateP.zbytes (gz_path g ++ [0]))])
                   = Z.of_nat (length (gz_path g)) + 1) by (cbn [cells_size csize]; lia).
      split; [exists kp; rewrite (HLm _ (or_intror Hpb)); auto|].
      split.
      { apply (GzLeafKeepAU.rw_cells_agree_wkA m m' pa _ PC).
        - intros x Hx Hw. cbv beta in Hx. rewrite CS in Hx. apply (WKO _ kp x Hpb Hkp); [lia | exact Hw].
        - intros x Hx. rewrite CS in Hx. apply (AGO _ kp x Hpb Hkp). lia. }
      split.
      { pose proof (rw_cells_bound psegsAUS _ _ _ PC) as [BP0 _].
        apply (GzLeafStateAU.blk_shA_agree m m' pa _ BP0 PSH).
        - apply (AGO _ kp pa Hpb Hkp). lia.
        - intros x Hx. apply (AGO _ kp x Hpb Hkp). lia. }
      split.
      { unfold GzLeafStateAU.msg_okA in MO |- *. destruct (gz_msg g) as [|b s] eqn:EM; [exact MO|].
        destruct MO as (NE & (km & Hkm & Ekm & Nkm) & MC & MSH).
        assert (Hmb : In b (GzStateBlkA.gz_ownedA g)).
        { unfold GzStateBlkA.gz_ownedA, gz_blks. rewrite EM. simpl.
          right. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
        assert (CSm : Z.of_nat (cells_size [CB (length s + 1) (GzStateP.zbytes (s ++ [0]))]) = Z.of_nat (length s) + 1)
          by (cbn [cells_size csize]; lia).
        split; [exact NE|].
        split; [exists km; rewrite (HLm _ (or_intror Hmb)); auto|].
        split.
        - apply (GzLeafKeepAU.rw_cells_agree_wkA m m' ma _ MC).
          + intros x Hx Hw. cbv beta in Hx. rewrite CSm in Hx. apply (WKO _ km x Hmb Hkm); [lia | exact Hw].
          + intros x Hx. rewrite CSm in Hx. apply (AGO _ km x Hmb Hkm). lia.
        - pose proof (rw_cells_bound psegsAUS _ _ _ MC) as [BM0 _].
          apply (GzLeafStateAU.blk_shA_agree m m' ma _ BM0 MSH).
          + apply (AGO _ km ma Hmb Hkm). lia.
          + intros x Hx. apply (AGO _ km x Hmb Hkm). lia. }
      split; [intros HB; rewrite BUF in HB; discriminate HB|].
      try unfold GzStateAU.gz_strm_okA; try unfold GzLeafStateAU.gz_strm_okA. rewrite STR. exact I. }
    split; [exact Hbf|]. split; [exact Hmd|].
    split.
    { intros b k Hb Hk. rewrite (HLm b (or_intror Hb)) in Hk. exact (Hap b k Hb Hk). }
    split; [exact AL|]. split; [| exact RV].
    apply (GzLeafStateAU.shz0_agreeA psegsAUS m m' p 248 B0 ltac:(lia) SZ). intros x Hx. apply SH. left. exact Hx.
  Qed.

  

  Lemma gziA_rep_keep_pads : forall D (sp tp : word) L RNG RNG' (s0 : astateA) LB LBL LBL' FK (X : Z -> Prop) lo
      (m m' : mem) st' (d d' : DSA) fc' B p g (z1 z2 : list byte),
    AHEAPS L RNG s0 (GzCallAU.gz_blocksA LB LBL FK) m ->
    call_postA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
    tp = Z_to_bv 64 RATPA ->
    GzCallAU.gz_bkeepA d d' LBL X -> GzCallAU.gz_lkeepA d d' LBL LBL' ->
    LibBlkMapA.lbl_relA (DState.d_blocks d) LBL ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    (forall b k, In b (gz_blks g) -> bmapA (DState.d_blocks d) LBL b = Some k -> 0 < LibBlkMapA.ab3_size k) ->
    gz_strm g = GzNoStrm -> GzStateP.gz_bufs g = false ->
    (forall a, X a -> p + 148 <= a < p + 160 \/ p + 172 <= a < p + 248) ->
    length z1 = 12%nat -> length z2 = 76%nat ->
    rw_cells psegsAUS m' (p + 148) [CB 12 z1] -> rw_cells psegsAUS m' (p + 172) [CB 76 z2] ->
    repA m' (bmapA (DState.d_blocks d') LBL') p g
    /\ GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d') LBL') g LBL'
    /\ (forall b k, In b (gz_blks g) -> bmapA (DState.d_blocks d) LBL b = Some k ->
          bmapA (DState.d_blocks d') LBL' b = Some k).
  Proof using rc L3 C_APRES C_HEAP X_OFFH K_BLKSH ID_EQ.
    intros D sp tp L RNG RNG' s0 LB LBL LBL' FK X lo m m' st' d d' fc' B p g z1 z2 HA CP Etp BK LK REL Hrep HIH HPOS
      STR BUF XP LZ1 LZ2 C1 C2.
    pose proof CP as ((Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & _) & _).
    pose proof HIH as (HND & HIN & HID).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & HL1 & HL2 & HL3 & HL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
    destruct Hs as (ks & Hks & Eks & Sks).
    assert (Hself : In (gz_self g) (gz_blks g)) by (unfold gz_blks; left; reflexivity).
    assert (INpre : forall k, In k LBL -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
      by (intros k Hk; unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hk).
    assert (INpost : forall k, In k LBL' -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL' FK))
      by (intros k Hk; unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hk).
    assert (OWNB : forall b, In b (GzStateBlkA.gz_ownedA g) -> In b (gz_blks g))
      by (intros b Hb; change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
     
    assert (HXB0 : forall b k, In b (gz_blks g) -> bmapA (DState.d_blocks d) LBL b = Some k ->
                     ~ X (LibBlkMapA.ab3_addr k)).
    { intros b k Hb Hk Hx. pose proof (XP _ Hx) as XR.
      change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g) in Hb.
      destruct Hb as [Eb | Ho].
      - rewrite <- Eb in Hk. rewrite Hks in Hk. injection Hk as <-. lia.
      - pose proof (Hap b k Ho Hk) as AP. pose proof (HPOS b k (OWNB b Ho) Hk) as P0. lia. }
     
    assert (BE : forall b k, In b (gz_blks g) -> bmapA (DState.d_blocks d) LBL b = Some k ->
              bmapA (DState.d_blocks d') LBL' b = Some k /\ In k LBL /\ In k LBL').
    { intros b k Hb Hk.
      assert (INk : In k LBL) by exact (LibBlkMapA.bmapA_In _ _ _ _ Hk).
      pose proof (LibBlkMapKeepA.bmapA_lookup _ _ b k REL Hk) as L0.
      destruct (BK b _ L0) as [LK1 | HW].
      - pose proof (LK b _ k L0 LK1 Hk) as INk'.
        destruct (LibBlkMapKeepA.lookup_bmapA _ _ b _ Q6 LK1) as (k' & Hk' & E1 & E2).
        cbn [fst snd] in E1, E2.
        assert (EK : k' = k).
        { apply (ID_EQ L RNG' (ModelA.psa_m st') (GzCallAU.gz_blocksA LB LBL' FK) m' k' k Q5);
            [exact (INpost k' (LibBlkMapA.bmapA_In _ _ _ _ Hk')) | exact (INpost k INk') | exact E1]. }
        subst k'. split; [exact Hk'|]. split; [exact INk | exact INk'].
      - exfalso. pose proof (HPOS b k Hb Hk) as P0.
        apply (HXB0 b k Hb Hk). apply (HW k INk eq_refl). lia. }
    assert (HLm : forall b0, b0 = gz_self g \/ In b0 (GzStateBlkA.gz_ownedA g) ->
              bmapA (DState.d_blocks d') LBL' b0 = bmapA (DState.d_blocks d) LBL b0).
    { intros b0 Hb0.
      assert (Hb : In b0 (gz_blks g)) by (destruct Hb0 as [E | Ho]; [subst b0; exact Hself | exact (OWNB b0 Ho)]).
      destruct (HIN b0 Hb) as (k & Hk & _). rewrite Hk. exact (proj1 (BE b0 k Hb Hk)). }
     
    assert (KB : forall b k a, In b (gz_blks g) -> bmapA (DState.d_blocks d) LBL b = Some k ->
              LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
              (~ X a -> m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None))
              /\ m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros b k a Hb Hk Ha. destruct (BE b k Hb Hk) as (_ & INk & INk').
      destruct (L3 _ _ _ _ _ _ HA (INpre k INk)) as (K0 & K1 & K2).
      split.
      - intros NX. apply (C_APRES _ (bv_unsigned sp) _ m m' a Q7);
          [| exact (C_HEAP _ _ a k (INpre k INk) Ha) |].
        { pose proof (@ATOP_hi rc) as AHI.
          assert (E47 : 2 ^ 47 = 140737488355328) by reflexivity.
          assert (E64 : 2 ^ 64 = 18446744073709551616) by reflexivity.
          destruct k as [[pk Ak] nk].
          cbn [GzCallAU.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in *.
          lia. }
        intros [Hx | Hxs]; [exact (NX Hx)|].
        rewrite Etp in Hxs. destruct k as [[pk Ak] nk].
        apply (X_OFFH L RNG s0 _ m (GzCallAU.to_ablockS (pk, Ak, nk)) a HA (INpre _ INk)); [| exact Hxs].
        cbn [GzCallAU.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in *. lia.
      - exact (K_BLKSH L RNG s0 _ m L RNG' (ModelA.psa_m st') _ m' k a HA Q5 (INpre k INk) (INpost k INk') Ha). }
     
    assert (WHERE : forall a, p <= a < p + 248 \/ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL)
                                                    (GzStateBlkA.gz_ownedA g) a ->
                      exists b k, In b (gz_blks g) /\ bmapA (DState.d_blocks d) LBL b = Some k
                        /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k
                        /\ (p <= a < p + 248 \/ ~ X a)).
    { intros a [Ha | (b & k & Hb & Hk & Ha)].
      - exists (gz_self g), ks. split; [exact Hself|]. split; [exact Hks|]. split; [lia | left; exact Ha].
      - exists b, k. split; [exact (OWNB b Hb)|]. split; [exact Hk|]. split; [exact Ha|].
        right. intros Hx. pose proof (XP a Hx) as XR. pose proof (Hap b k Hb Hk) as AP. lia. }
    pose proof C1 as (_ & (_ & _ & HW1)). pose proof C2 as (_ & (_ & _ & HW2)).
    split.
    - apply (gziA_rep_pads m m' _ _ p g z1 z2 Hrep STR BUF HLm); [| | | exact LZ1 | exact LZ2 | exact C1 | exact C2].
      + intros a Ha Hw. destruct (WHERE a Ha) as (b & k & Hb & Hk & Hr & HpNX).
        assert (PADS : (p + 148 <= a < p + 160) \/ (p + 172 <= a < p + 248) \/ ~ X a).
        { destruct HpNX as [Hp | NX]; [| right; right; exact NX].
          destruct (Z.lt_ge_cases a (p + 148)) as [A1 | A1].
          - right; right. intros Hx. destruct (XP a Hx); lia.
          - destruct (Z.lt_ge_cases a (p + 160)) as [A2 | A2]; [left; lia|].
            destruct (Z.lt_ge_cases a (p + 172)) as [A3 | A3].
            + right; right. intros Hx. destruct (XP a Hx); lia.
            + right; left; lia. }
        destruct PADS as [Xa | [Xa | NX]].
        * pose proof (HW1 (a - (p + 148))) as W. cbn [cells_size csize] in W.
          replace (p + 148 + (a - (p + 148))) with a in W by lia. apply W. lia.
        * pose proof (HW2 (a - (p + 172))) as W. cbn [cells_size csize] in W.
          replace (p + 172 + (a - (p + 172))) with a in W by lia. apply W. lia.
        * exact (proj2 (proj1 (KB b k a Hb Hk Hr) NX) Hw).
      + intros a Ha N1 N2. destruct (WHERE a Ha) as (b & k & Hb & Hk & Hr & _).
        assert (NX : ~ X a) by (intros Hx; destruct (XP a Hx); lia).
        exact (proj1 (proj1 (KB b k a Hb Hk Hr) NX)).
      + intros a Ha. destruct (WHERE a Ha) as (b & k & Hb & Hk & Hr & _). exact (proj2 (KB b k a Hb Hk Hr)).
    - split; [split; [exact HND|]; split|].
      + intros b Hb. destruct (HIN b Hb) as (k & Hk & _). destruct (BE b k Hb Hk) as (Hk' & _ & INk').
        exists k. split; [exact Hk' | exact INk'].
      + intros b1 b2 k1 k2 Hb1 Hb2 H1 H2 E.
        destruct (HIN b1 Hb1) as (k1' & Hk1 & _). destruct (HIN b2 Hb2) as (k2' & Hk2 & _).
        rewrite (proj1 (BE b1 k1' Hb1 Hk1)) in H1. rewrite (proj1 (BE b2 k2' Hb2 Hk2)) in H2.
        injection H1 as <-. injection H2 as <-.
        exact (HID b1 b2 k1' k2' Hb1 Hb2 Hk1 Hk2 E).
      + intros b k Hb Hk. exact (proj1 (BE b k Hb Hk)).
  Qed.

  

  Lemma gziA_stw_keep_store : forall (m m' : mem) L p g (W : list (Z * Z)),
    repA m L p g ->
    (forall b k, In b (gz_blks g) -> L b = Some k -> amem_rng (LibBlkMapA.ab3_addr k) (LibBlkMapA.ab3_size k)) ->
    (forall b k, In b (gz_blks g) -> L b = Some k -> 0 < LibBlkMapA.ab3_size k) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' ->
    Forall (fun iv => forall x, fst iv <= x < snd iv -> GzStateP.gz_state_w p x) W ->
    GzLeafRebuildAU.gz_stw_keepA L p g m m'.
  Proof using rc.
    intros m m' L p g W Hrep AMB POS MU WIN.
    assert (OWNB : forall b, In b (GzStateBlkA.gz_ownedA g) -> In b (gz_blks g))
      by (intros b Hb; change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & Hs & Hc & _ & _ & _ & _ & _ & _ & _ & _ & Hap & BLK).
    pose proof BLK as (AL & _ & RV).
    assert (P47 : 2 ^ 47 = 140737488355328) by reflexivity.
    assert (P64 : 2 ^ 64 = 18446744073709551616) by reflexivity.
    assert (WIN' : Forall (fun iv => forall x, fst iv <= x < snd iv -> p <= x < p + 248) W).
    { eapply Forall_impl; [| exact WIN]. intros iv H x Hx. specialize (H x Hx). unfold GzStateP.gz_state_w in H. lia. }
    assert (SHK : forall a n x, amem_rng a n -> a <= x < a + n -> m' (wa (shadow_of x)) = m (wa (shadow_of x))).
    { intros a n x Ha Hx. apply MU.
      rewrite wa_unsigned by (unfold amem_rng, shadow_of, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia;
                              change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
      apply (gziA_outside_of (fun y => p <= y < p + 248) W _ WIN').
      intros HH. apply (shadow_apart a n p 248 x Ha RV Hx). lia. }
    split; [| split].
    - intros a Ha HW. pose proof RV as RV'. unfold amem_rng, SHB, HIGHMEM_LO in RV'.
      apply MU.
      rewrite wa_unsigned
        by (destruct Ha as [Ha | (b & k & Hb & Hk & Ha)]; [lia|];
            pose proof (AMB b k (OWNB b Hb) Hk) as RA; unfold amem_rng, SHB, HIGHMEM_LO in RA; lia).
      exact (gziA_outside_of (GzStateP.gz_state_w p) W a WIN HW).
    - intros a [Ha | (b & k & Hb & Hk & Ha)].
      + exact (SHK p 248 a RV Ha).
      + exact (SHK _ _ a (AMB b k (OWNB b Hb) Hk) Ha).
    - intros b k Hb Hk. pose proof (POS b k (OWNB b Hb) Hk) as P0.
      apply (SHK (LibBlkMapA.ab3_addr k) (LibBlkMapA.ab3_size k) (LibBlkMapA.ab3_addr k) (AMB b k (OWNB b Hb) Hk)).
      lia.
  Qed.

   
  Lemma gziA_post_weaken : forall D (sp tp : word) L RNG LB LBL FK (X X' : Z -> Prop) lo (m : mem) st' d' (m' : mem)
      LBL' fc' B RNG',
    call_postA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' -> (forall a, X a -> X' a) ->
    call_postA D sp tp L RNG LB LBL FK X' lo m st' d' m' LBL' fc' B RNG'.
  Proof using rc A_MONO.
    intros D sp tp L RNG LB LBL FK X X' lo m st' d' m' LBL' fc' B RNG' CP HX.
    destruct CP as ((Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15) & XP & ND & IDS).
    split; [| exact (conj XP (conj ND IDS))].
    split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|]. split; [exact Q5|].
    split; [exact Q6|].
    split.
    { apply (A_MONO _ _ _ _ _ m m' Q7); [lia|]. intros a [Ha | Ha]; [left; exact (HX a Ha) | right; exact Ha]. }
    split; [exact Q8|]. split; [exact Q9|]. split; [exact Q10|].
    split.
    { intros k Hk. destruct (Q11 k Hk) as [H | H]; [left; exact H | right; intros a Ha; exact (HX a (H a Ha))]. }
    split; [exact Q12|]. split; [exact Q13|]. split; [exact Q14 | exact Q15].
  Qed.

  

  Hypothesis A_NONCL : forall (LBs : list ablock) (sp : Z) (X X' : Z -> Prop) (m m' : mem),
    apresS LBs sp X m m' -> (forall a, X a -> X' a \/ ~ aclientS LBs sp a) -> apresS LBs sp X' m m'.

  

  Lemma gziA_post_clip : forall D (sp tp : word) L RNG LB LBL FK (X X' : Z -> Prop) lo (m : mem) st' d' (m' : mem)
      LBL' fc' B RNG',
    call_postA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
    (forall a, X a -> X' a \/ ~ aclientS (GzCallAU.gz_blocksA LB LBL FK) (bv_unsigned sp) a) ->
    (forall k a, In k LBL -> LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> X a -> X' a) ->
    call_postA D sp tp L RNG LB LBL FK X' lo m st' d' m' LBL' fc' B RNG'.
  Proof using rc A_NONCL.
    intros D sp tp L RNG LB LBL FK X X' lo m st' d' m' LBL' fc' B RNG' CP HX HK.
    destruct CP as ((Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15) & XP & ND & IDS).
    split; [| exact (conj XP (conj ND IDS))].
    split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|]. split; [exact Q5|].
    split; [exact Q6|].
    split.
    { apply (A_NONCL _ _ _ _ m m' Q7). intros a [Ha | Ha].
      - destruct (HX a Ha) as [H | H]; [left; left; exact H | right; exact H].
      - left; right; exact Ha. }
    split; [exact Q8|]. split; [exact Q9|]. split; [exact Q10|].
    split.
    { intros k Hk. destruct (Q11 k Hk) as [H | H]; [left; exact H | right; intros a Ha; exact (HK k a Hk Ha (H a Ha))]. }
    split; [exact Q12|]. split; [exact Q13|]. split; [exact Q14 | exact Q15].
  Qed.

  

  Lemma gziA_whandle_dir : forall (m2 m4 : mem) (d d1 : DSA) (LBL : list ablk3) (k : ablk3) (p aa W : Z) (g : gzst)
      (bi : N) (fi : Z -> Z) (junk : list byte) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    W = gz_want g -> gz_mode g = GZ_WRITE -> gz_have g = 0 -> GzWriteRun.gz_wokw g -> gz_size g = 0 ->
    gz_direct g <> 0 ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    GzStateBlkA.blk_isA (bmapA (DState.d_blocks d) LBL) (gz_self g) p 248 ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_ranges g ->
    GzLeafStateAU.gzrestA gz_defrep gz_infrep m4 (bmapA ((bi, (fst (fst k), 2 * W)) :: DState.d_blocks d) (k :: LBL)) p g
      pa ma ia oa ->
    GzStateBlkA.gz_apartA (bmapA (DState.d_blocks d) LBL) g p ->
    rw_cells psegsAUS m2 p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m2 m4 ->
    (forall a, p <= a < p + 248 -> ~ (p + 40 <= a < p + 44) -> ~ (p + 48 <= a < p + 56) ->
       ~ (p + 136 <= a < p + 144) -> m4 (wa a) = m2 (wa a)) ->
    rw_cells psegsAUS m4 (p + 40) [C4 (Z_to_bv 64 W)] -> rw_cells psegsAUS m4 (p + 48) [C8 (Z_to_bv 64 aa)] ->
    rw_cells psegsAUS m4 (p + 136) [C8 (Z_to_bv 64 0)] ->
    rw_cells psegsAUS m4 aa [CB (Z.to_nat (2 * W)) junk] -> GzLeafStateAU.blk_shA m4 aa (2 * W) -> gz_blkA m4 p ->
    DState.d_blocks d1 = (bi, (fst (fst k), 2 * W)) :: DState.d_blocks d ->
    ~ In bi (map fst (DState.d_blocks d)) -> ~ In (fst (fst k)) (map (fun k0 : ablk3 => fst (fst k0)) LBL) ->
    LibBlkMapA.ab3_addr k = aa -> LibBlkMapA.ab3_size k = 2 * W -> (aa + 2 * W <= p \/ p + 248 <= aa) ->
    GzWriteSAU.gz_whandleAU gz_defrep gz_infrep m4 d1 (k :: LBL) p
      (gz_set_size W (gz_set_next_in (GpAt 0) (gz_set_in (Some (bi, GzWrite_m.fresh_bytes fi (2 * W))) g))).
  Proof using rc.
    intros m2 m4 d d1 LBL k p aa W g bi fi junk pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
      EW HMD HHV WW HSZ D0 HHEAP HS HL1 HL2 HL3 HL4 HRG Hrest HAP Hc WM AG C40 C48 C136 CBK SHK BLK4 DB1 FR IDK EKA EKS
      KAP.
    subst W.
    pose proof WW as (WK & WX). pose proof WX as (XA & XB & XC).
    pose proof WK as (WMD & W2 & W8 & WDR & WSK & WAG & WRS & WFN & WZ0 & WZN).
    destruct (WZ0 HSZ) as (IN0 & OUT0 & STR0 & AV0).
    set (s := GzWrite_m.fresh_bytes fi (2 * gz_want g)).
    assert (LS : length s = Z.to_nat (2 * gz_want g)).
    { pose proof (GzWriteRunPf.zlen_fresh fi (2 * gz_want g) ltac:(lia)) as Z1. unfold GzWrite_m.zlen in Z1.
      fold s in Z1. lia. }
    assert (OLD : forall x k0, bmapA (DState.d_blocks d) LBL x = Some k0 ->
                    bmapA ((bi, (fst (fst k), 2 * gz_want g)) :: DState.d_blocks d) (k :: LBL) x = Some k0).
    { intros x k0 H. rewrite gziA_bmap_old; [exact H|]. intros ->. exact (FR (gziA_bmap_in _ _ _ _ H)). }
    assert (NBI : forall b, In b (gz_blks g) -> b <> bi).
    { intros b Hb ->. pose proof HHEAP as (_ & HIN & _). destruct (HIN bi Hb) as (k0 & Hk0 & _).
      exact (FR (gziA_bmap_in _ _ _ _ Hk0)). }
    assert (PERM : Permutation (gz_blks (gz_set_size (gz_want g) (gz_set_next_in (GpAt 0) (gz_set_in (Some (bi, s)) g))))
                     (bi :: gz_blks g)).
    { eapply Permutation_trans; [exact (GzWriteRunPf.blks_set_in g bi s IN0)|].
      apply Permutation_sym, Permutation_cons_append. }
    assert (PIN : forall x, In x (gz_blks (gz_set_size (gz_want g) (gz_set_next_in (GpAt 0) (gz_set_in (Some (bi, s)) g))))
                    -> In x (bi :: gz_blks g)) by (intros x Hx; eapply Permutation_in; [exact PERM | exact Hx]).
    unfold GzWriteSAU.gz_whandleAU. rewrite DB1.
    split; [exact HMD|]. split; [| split; [exact HHV | split]].
    -  
      exists pa, ma, aa, oa, nx, st0, jk, hw, ef, rs, fn, 0, no, ao, pad1, pad2, zr1, zr2.
      split.
      { destruct HS as (k0 & Hk0 & A0 & S0). exists k0. split; [exact (OLD _ _ Hk0)|]. split; [exact A0 | exact S0]. }
      split.
      { set (Lc := GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in Hc.
        assert (DZ : (gz_direct g =? 0) = false) by (apply Z.eqb_neq; exact D0).
        assert (EC : GzStateP.gz_cells (gz_set_size (gz_want g) (gz_set_next_in (GpAt 0) (gz_set_in (Some (bi, s)) g)))
                       pa ma aa oa nx st0 jk hw ef rs fn 0 no ao pad1 pad2 zr1 zr2
                     = firstn 7 Lc ++ C4 (Z_to_bv 64 (gz_want g)) :: firstn 1 (skipn 8 Lc) ++ C8 (Z_to_bv 64 aa)
                         :: firstn 16 (skipn 10 Lc) ++ C8 (Z_to_bv 64 0) :: skipn 27 Lc).
        { unfold Lc, GzStateP.gz_cells, GzStateP.gz_next_live, GzStateP.gz_bufs, GzStateP.gz_rd.
          cbn [firstn skipn app gz_set_size gz_set_next_in gz_set_in gz_self gz_have gz_next gz_pos gz_mode gz_fd
               gz_path_blk gz_path gz_size gz_want gz_in gz_out gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past
               gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_msg gz_next_in gz_avail_in gz_next_out
               gz_avail_out gz_strm].
          rewrite HMD, HSZ, AV0, DZ, !andb_false_r. reflexivity. }
        rewrite EC.
        exact (gziA_upd3 m2 m4 p (firstn 7 Lc) (firstn 1 (skipn 8 Lc)) (firstn 16 (skipn 10 Lc)) (skipn 27 Lc)
                 (nth 7 Lc (CB 0 [])) (C4 (Z_to_bv 64 (gz_want g))) (nth 9 Lc (CB 0 [])) (C8 (Z_to_bv 64 aa))
                 (nth 26 Lc (CB 0 [])) (C8 (Z_to_bv 64 0)) 40 4 48 8 136 8 248 Hc WM
                 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                 (fun a Ha N1 N2 N3 => AG a Ha ltac:(clear - N1; lia) ltac:(clear - N2; lia) ltac:(clear - N3; lia))
                 C40 C48 C136). }
      split; [exact HL1|]. split; [exact HL2|]. split; [exact HL3|]. split; [exact HL4|].
      split.
      { exact (gziA_ranges_set g (gz_want g) s (GpAt 0) bi HRG
                 ltac:(destruct HRG as (_ & _ & _ & _ & _ & R6 & _); exact R6) (GzWriteRunPf.byte_list_fresh fi _)). }
      split.
      {  
        destruct Hrest as (PB0 & PC & PSH & MO & _ & _).
        split; [exact PB0|]. split; [exact PC|]. split; [exact PSH|]. split; [exact MO|].
        split.
        { intros _. split.
          - cbn [gz_in gz_in_live gz_next_in gz_avail_in gz_set_size gz_set_next_in gz_set_in fst snd].
            unfold GzLeafStateAU.buf_okA.
            split; [exists k; split; [apply gziA_bmap_new|]; split; [exact EKA | rewrite EKS, LS; lia]|].
            split; [lia|]. split; [lia|]. split.
            + exists [], junk. rewrite LS.
              replace (Z.to_nat (2 * gz_want g) - Z.to_nat 0)%nat with (Z.to_nat (2 * gz_want g)) by (clear; lia).
              exact (gziA_cb00 m4 aa _ CBK).
            + rewrite LS, Z2Nat.id by lia. exact SHK.
          - cbn [gz_out gz_set_size gz_set_next_in gz_set_in]. rewrite OUT0. exact I. }
        try unfold GzStateAU.gz_strm_okA; try unfold GzLeafStateAU.gz_strm_okA. cbn [gz_strm gz_set_size gz_set_next_in gz_set_in]. rewrite STR0. exact I. }
      split.
      { intros HB. exfalso. unfold GzStateP.gz_bufs in HB. cbn [gz_size gz_set_size] in HB.
        apply negb_false_iff, Z.eqb_eq in HB. lia. }
      split; [right; exact HMD|].
      split.
      {  
        intros b k' Hown Hk'.
        destruct (N.eqb_spec bi b) as [<-|NE].
        + rewrite gziA_bmap_new in Hk'. injection Hk' as Ek. subst k'. rewrite EKA, EKS. exact KAP.
        + rewrite gziA_bmap_old in Hk' by (intros E; apply NE; symmetry; exact E).
          assert (Ho : In b (GzStateBlkA.gz_ownedA g)).
          { unfold GzStateBlkA.gz_ownedA, gz_blks in Hown |- *.
            cbn [tl app gz_in gz_set_size gz_set_next_in gz_set_in gz_path_blk gz_self gz_out gz_msg gz_strm] in Hown.
            rewrite IN0. cbn [tl app].
            destruct Hown as [E|[E|Hown]]; [left; exact E | exfalso; exact (NE E) | right; exact Hown]. }
          exact (HAP b k' Ho Hk'). }
      exact BLK4.
    -  
      split.
      + split; [|split].
        * unfold GzWrite_m.gz_wok. cbn -[GzWrite_m.zlen GzWrite_m.fresh_bytes GzWrite_m.byte_list].
          split; [exact WMD|]. split; [lia|]. split; [lia|]. split; [exact WDR|]. split; [exact WSK|].
          split; [exact WAG|]. split; [exact WRS|]. split; [exact WFN|].
          split; [intros H; lia|]. intros _. split; [reflexivity|].
          split; [exists bi, (GzWrite_m.fresh_bytes fi (2 * gz_want g)); split; [reflexivity|];
                  split; [apply GzWriteRunPf.zlen_fresh; lia | apply GzWriteRunPf.byte_list_fresh]|].
          split; [left; split; [exact AV0 | left; reflexivity]|].
          split; [intros _; split; [exact OUT0 | exact STR0]|]. intros H; lia.
        * exact XA.
        * split; [cbn; rewrite STR0; intros z ds H; discriminate H | exact XC].
      + intros _. exists bi, s, k. split; [reflexivity|]. split; [apply gziA_bmap_new | exact C136].
    -  
      pose proof HHEAP as (HND & HIN & HID).
      split; [|split].
      + apply (proj2 (stdpp.base.NoDup_ListNoDup _)).
        eapply Permutation_NoDup; [apply Permutation_sym; exact PERM|].
        constructor; [intros Hb; exact (NBI bi Hb eq_refl) | exact (proj1 (stdpp.base.NoDup_ListNoDup _) HND)].
      + intros b Hb. apply PIN in Hb. destruct Hb as [<-|Hb].
        * exists k. split; [apply gziA_bmap_new | left; reflexivity].
        * destruct (HIN b Hb) as (k0 & Hk0 & Ik0). exists k0. split; [exact (OLD _ _ Hk0) | right; exact Ik0].
      + intros b1 b2 k1 k2 Hb1 Hb2 Hk1 Hk2 Eid.
        apply PIN in Hb1. apply PIN in Hb2.
        destruct Hb1 as [<-|Hb1]; destruct Hb2 as [<-|Hb2].
        * reflexivity.
        * exfalso. rewrite gziA_bmap_new in Hk1. injection Hk1 as Ek. subst k1.
          rewrite gziA_bmap_old in Hk2 by exact (NBI b2 Hb2).
          destruct (HIN b2 Hb2) as (k0 & Hk0 & Ik0). rewrite Hk0 in Hk2. injection Hk2 as Ek. subst k2.
          apply IDK. rewrite Eid. exact (in_map (fun k3 : ablk3 => fst (fst k3)) LBL k0 Ik0).
        * exfalso. rewrite gziA_bmap_new in Hk2. injection Hk2 as Ek. subst k2.
          rewrite gziA_bmap_old in Hk1 by exact (NBI b1 Hb1).
          destruct (HIN b1 Hb1) as (k0 & Hk0 & Ik0). rewrite Hk0 in Hk1. injection Hk1 as Ek. subst k1.
          apply IDK. rewrite <- Eid. exact (in_map (fun k3 : ablk3 => fst (fst k3)) LBL k0 Ik0).
        * rewrite gziA_bmap_old in Hk1 by exact (NBI b1 Hb1). rewrite gziA_bmap_old in Hk2 by exact (NBI b2 Hb2).
          exact (HID b1 b2 k1 k2 Hb1 Hb2 Hk1 Hk2 Eid).
  Qed.

  

  Lemma gziA_rep_def : forall (m m' : mem) (L : N -> option ablk3) (k kb : ablk3) (p aa oa W : Z) (g : gzst)
      (bi bo : N) (fi fo : Z -> Z) (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (ji jo : list byte),
    W = gz_want g -> gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g -> gz_size g = 0 -> gz_direct g = 0 ->
    repA m L p g ->
    (forall b k0, L b = Some k0 -> amem_rng (LibBlkMapA.ab3_addr k0) (LibBlkMapA.ab3_size k0)) ->
    (forall b k0, L b = Some k0 -> 0 < LibBlkMapA.ab3_size k0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch
      [(p + 136, p + 144); (p + 40, p + 44); (p + 168, p + 172); (p + 160, p + 168); (p + 8, p + 16)] m m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
    rw_cells psegsAUS m (p + 48) [C8 (Z_to_bv 64 aa)] -> rw_cells psegsAUS m (p + 56) [C8 (Z_to_bv 64 oa)] ->
    rw_cells psegsAUS m' (p + 8) [C8 (Z_to_bv 64 oa)] -> rw_cells psegsAUS m' (p + 40) [C4 (Z_to_bv 64 W)] ->
    rw_cells psegsAUS m' (p + 136) [C8 (Z_to_bv 64 0)] -> rw_cells psegsAUS m' (p + 160) [C8 (Z_to_bv 64 oa)] ->
    rw_cells psegsAUS m' (p + 168) [C4 (Z_to_bv 64 W)] -> gz_blkA m' p ->
    L bi = Some k -> LibBlkMapA.ab3_addr k = aa -> LibBlkMapA.ab3_size k = 2 * W ->
    rw_cells psegsAUS m' aa [CB (Z.to_nat (2 * W)) ji] -> GzLeafStateAU.blk_shA m' aa (2 * W) ->
    (aa + 2 * W <= p \/ p + 248 <= aa) ->
    L bo = Some kb -> LibBlkMapA.ab3_addr kb = oa -> LibBlkMapA.ab3_size kb = W ->
    rw_cells psegsAUS m' oa [CB (Z.to_nat W) jo] -> GzLeafStateAU.blk_shA m' oa W ->
    (oa + W <= p \/ p + 248 <= oa) ->
    gz_defrep m L (p + 136) z ds -> ZdRdiBlkDefU.dsk_blk ds ->
    (forall b k0, In b (gz_def_blks ds) -> L b = Some k0 ->
       LibBlkMapA.ab3_addr k0 + LibBlkMapA.ab3_size k0 <= p \/ p + 248 <= LibBlkMapA.ab3_addr k0) ->
    repA m' L p
      (gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out W (gz_set_size W (gz_set_next_in (GpAt 0)
         (gz_set_strm (GzDef z ds) (gz_set_out (Some (bo, GzWrite_m.fresh_bytes fo W))
            (gz_set_in (Some (bi, GzWrite_m.fresh_bytes fi (2 * W))) g)))))))).
  Proof using rc FDK FIK.
    intros m m' L k kb p aa oa W g bi bo fi fo z ds ji jo EW HMD WW HSZ HD0 Hrep AMB POSL MU WM C48 C56 C8' C40 C136
      C160 C168 BLK' LKi EKA EKS CBK SHK KAPi LKo EKAo EKSo CBO SHO KAPo DREP DSK DAP.
    subst W.
    pose proof WW as (WK & WX).
    pose proof WK as (WMD & W2 & W8 & WDR & WSK & WAG & WRS & WFN & WZ0 & WZN).
    destruct (WZ0 HSZ) as (IN0 & OUT0 & STR0 & AV0).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa0 & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & HL1 & HL2 & HL3 & HL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
    pose proof BLK as (AL & _ & RV).
    assert (P47 : 2 ^ 47 = 140737488355328) by reflexivity.
    assert (P64 : 2 ^ 64 = 18446744073709551616) by reflexivity.
    assert (P32 : 2 ^ 32 = 4294967296) by reflexivity.
    assert (WB : (gz_want g =? 0) = false) by (apply Z.eqb_neq; lia).
    assert (RD : (gz_mode g =? GZ_READ) = false) by (rewrite HMD; reflexivity).
    set (si := GzWrite_m.fresh_bytes fi (2 * gz_want g)).
    set (so := GzWrite_m.fresh_bytes fo (gz_want g)).
    assert (LSI : length si = Z.to_nat (2 * gz_want g)).
    { pose proof (GzWriteRunPf.zlen_fresh fi (2 * gz_want g) ltac:(lia)) as Z1. unfold GzWrite_m.zlen in Z1.
      fold si in Z1. lia. }
    assert (LSO : length so = Z.to_nat (gz_want g)).
    { pose proof (GzWriteRunPf.zlen_fresh fo (gz_want g) ltac:(lia)) as Z1. unfold GzWrite_m.zlen in Z1.
      fold so in Z1. lia. }
     
    assert (WIN : Forall (fun iv => forall x, fst iv <= x < snd iv -> GzStateP.gz_state_w p x)
                    [(p + 136, p + 144); (p + 40, p + 44); (p + 168, p + 172); (p + 160, p + 168); (p + 8, p + 16)]).
    { repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; intros x Hx; clear - Hx; unfold GzStateP.gz_state_w; lia. }
    assert (WIN' : Forall (fun iv => forall x, fst iv <= x < snd iv -> p <= x < p + 248)
                     [(p + 136, p + 144); (p + 40, p + 44); (p + 168, p + 172); (p + 160, p + 168); (p + 8, p + 16)]).
    { repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; intros x Hx; clear - Hx; lia. }
    assert (SHK0 : forall a n x, amem_rng a n -> a <= x < a + n -> m' (wa (shadow_of x)) = m (wa (shadow_of x))).
    { intros a n x Ha Hx. apply MU.
      rewrite wa_unsigned by (clear - Ha Hx; unfold amem_rng, shadow_of, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia;
                              change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
      apply (gziA_outside_of (fun y => p <= y < p + 248) _ _ WIN').
      intros HH. apply (shadow_apart a n p 248 x Ha RV Hx). lia. }
    assert (AGo : forall a, 0 <= a < 2 ^ 64 -> ~ (p <= a < p + 248) -> m' (wa a) = m (wa a)).
    { intros a Ha HN. apply MU. rewrite wa_unsigned by exact Ha.
      exact (gziA_outside_of (fun y => p <= y < p + 248) _ a WIN' HN). }
    assert (AGw : forall a, 0 <= a < 2 ^ 64 -> ~ GzStateP.gz_state_w p a -> m' (wa a) = m (wa a)).
    { intros a Ha HN. apply MU. rewrite wa_unsigned by exact Ha. exact (gziA_outside_of (GzStateP.gz_state_w p) _ a WIN HN). }
     
    assert (STW : GzLeafRebuildAU.gz_stw_keepA L p g m m')
      by exact (gziA_stw_keep_store m m' L p g _ Hrep (fun b k0 _ H => AMB b k0 H) (fun b k0 _ H => POSL b k0 H) MU WIN).
    pose proof (GzLeafRebuildAU.gzrestA_munch_fp gz_defrep gz_infrep m m' L p g pa ma ia oa0
                  (GzLeafKeepAU.gz_defrep_frame_of_keepA gz_defrep FDK)
                  (GzLeafKeepAU.gz_infrep_frame_of_keepA gz_infrep FIK) Hrest Hap WM STW) as Hrest'.
    destruct Hrest' as (PB0 & PC & PSH & MO & _ & _).
     
    assert (DREP' : gz_defrep m' L (p + 136) z ds).
    { apply (FDK m m' L L (p + 136) z ds DREP (fun _ _ => eq_refl) (GzLeafKeepAU.gz_wkeepA_of_wmono _ m m' WM)).
      - intros a [Hz | (b & k0 & Hb & Hk0 & Ha)].
        + unfold GzStateP.gz_zs_kept in Hz. pose proof RV as RV'. unfold amem_rng, SHB, HIGHMEM_LO in RV'.
          split.
          * apply AGw; [clear - Hz RV' | clear - Hz; unfold GzStateP.gz_state_w]; lia.
          * apply (SHK0 p 248 a RV). clear - Hz; lia.
        + pose proof (AMB b k0 Hk0) as AMk. pose proof (DAP b k0 Hb Hk0) as APk.
          pose proof AMk as AMk'. unfold amem_rng, SHB, HIGHMEM_LO in AMk'.
          split.
          * apply AGo; [clear - AMk' Ha | clear - APk Ha]; lia.
          * exact (SHK0 _ _ a AMk Ha).
      -  
        intros a Ha. apply (SHK0 p 248 a RV). lia.
      - intros b k0 Hb Hk0. pose proof (POSL b k0 Hk0) as P0.
        apply (SHK0 _ _ _ (AMB b k0 Hk0)). lia. }
     
    set (Lc := GzStateP.gz_cells g pa ma ia oa0 nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in Hc.
    pose proof (gziA_upd3 m m p (firstn 9 Lc) [] [] (skipn 12 Lc)
                  (nth 9 Lc (CB 0 [])) (C8 (Z_to_bv 64 aa)) (nth 10 Lc (CB 0 [])) (C8 (Z_to_bv 64 oa))
                  (nth 11 Lc (CB 0 [])) (nth 11 Lc (CB 0 [])) 48 8 56 8 64 4 248 Hc
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl psegsAUS m)
                  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                  (fun a _ _ _ _ => eq_refl) C48 C56 (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 11 1 Hc)) as Hc0.
    set (Lc1 := firstn 9 Lc ++ C8 (Z_to_bv 64 aa) :: [] ++ C8 (Z_to_bv 64 oa) :: [] ++ nth 11 Lc (CB 0 [])
                  :: skipn 12 Lc) in Hc0.
    assert (AGs : forall a, p <= a < p + 248 -> ~ (p + 8 <= a < p + 8 + 8) -> ~ (p + 40 <= a < p + 40 + 4) ->
                    ~ (p + 136 <= a < p + 136 + 8) -> ~ (p + 160 <= a < p + 160 + 8) ->
                    ~ (p + 168 <= a < p + 168 + 4) -> m' (wa a) = m (wa a)).
    { intros a Ha N1 N2 N3 N4 N5. pose proof RV as RV'. unfold amem_rng, SHB, HIGHMEM_LO in RV'.
      apply MU. rewrite wa_unsigned by (clear - Ha RV'; lia). cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside].
      repeat split; clear - N1 N2 N3 N4 N5; lia. }
    pose proof (gziA_upd5 m m' p (firstn 2 Lc1) (firstn 4 (skipn 3 Lc1)) (firstn 18 (skipn 8 Lc1))
                  (firstn 2 (skipn 27 Lc1)) [] (skipn 31 Lc1)
                  (nth 2 Lc1 (CB 0 [])) (C8 (Z_to_bv 64 oa)) (nth 7 Lc1 (CB 0 [])) (C4 (Z_to_bv 64 (gz_want g)))
                  (nth 26 Lc1 (CB 0 [])) (C8 (Z_to_bv 64 0)) (nth 29 Lc1 (CB 0 [])) (C8 (Z_to_bv 64 oa))
                  (nth 30 Lc1 (CB 0 [])) (C4 (Z_to_bv 64 (gz_want g)))
                  8 8 40 4 136 8 160 8 168 4 248 Hc0 WM
                  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                  AGs C8' C40 C136 C160 C168) as Hc1.
    exists pa, ma, aa, oa, oa, st0, jk, hw, ef, rs, fn, 0, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|].
    split.
    { eapply (eq_ind _ (fun L0 => rw_cells psegsAUS m' p L0)); [exact Hc1|].
      unfold Lc1, Lc, GzStateP.gz_cells, GzStateP.gz_next_live, GzStateP.gz_bufs, GzStateP.gz_rd,
        GzStateP.gz_has_def, GzStateP.gz_ptr_val, GzStateP.pick.
      cbn [firstn skipn app nth gz_set_next gz_set_next_out gz_set_avail_out gz_set_size gz_set_next_in gz_set_strm
           gz_set_out gz_set_in gz_self gz_have gz_next gz_pos gz_mode gz_fd gz_path_blk gz_path gz_size gz_want gz_in
           gz_out gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish
           gz_skip gz_err gz_msg gz_next_in gz_avail_in gz_next_out gz_avail_out gz_strm].
      rewrite RD, AV0, HD0, WB, !Z.add_0_r. reflexivity. }
    split; [exact HL1|]. split; [exact HL2|]. split; [exact HL3|]. split; [exact HL4|].
    split.
    { exact (gziA_ranges_def g (gz_want g) si so bi bo (GzDef z ds) Hrg ltac:(lia)
               (GzWriteRunPf.byte_list_fresh fi _) (GzWriteRunPf.byte_list_fresh fo _)). }
    split.
    {  
      split; [exact PB0|]. split; [exact PC|]. split; [exact PSH|]. split; [exact MO|].
      split.
      { intros _. split.
        - cbn [gz_in gz_in_live gz_next_in gz_avail_in gz_set_next gz_set_next_out gz_set_avail_out gz_set_size
               gz_set_next_in gz_set_strm gz_set_out gz_set_in fst snd].
          unfold GzLeafStateAU.buf_okA.
          split; [exists k; split; [exact LKi|]; split; [exact EKA | rewrite EKS, LSI; lia]|].
          split; [lia|]. split; [lia|]. split.
          + exists [], ji. rewrite LSI.
            replace (Z.to_nat (2 * gz_want g) - Z.to_nat 0)%nat with (Z.to_nat (2 * gz_want g)) by (clear; lia).
            exact (gziA_cb00 m' aa _ CBK).
          + rewrite LSI, Z2Nat.id by lia. exact SHK.
        - unfold gz_out_live.
          cbn [gz_out gz_mode gz_strm gz_next_out gz_next gz_set_next gz_set_next_out gz_set_avail_out
               gz_set_size gz_set_next_in gz_set_strm gz_set_out gz_set_in].
          rewrite RD. cbn [fst snd].
          unfold GzLeafStateAU.buf_okA.
          split; [exists kb; split; [exact LKo|]; split; [exact EKAo | rewrite EKSo, LSO; lia]|].
          split; [lia|]. split; [lia|]. split.
          + exists [], jo. rewrite LSO.
            replace (Z.to_nat (gz_want g) - Z.to_nat 0)%nat with (Z.to_nat (gz_want g)) by (clear; lia).
            exact (gziA_cb00 m' oa _ CBO).
          + rewrite LSO, Z2Nat.id by lia. exact SHO. }
      try unfold GzStateAU.gz_strm_okA; try unfold GzLeafStateAU.gz_strm_okA.
      cbn [gz_strm gz_set_next gz_set_next_out gz_set_avail_out gz_set_size gz_set_next_in gz_set_strm gz_set_out
           gz_set_in].
      split; [exact DREP' | exact DSK]. }
    split.
    { intros HB. exfalso. unfold GzStateP.gz_bufs in HB.
      cbn [gz_size gz_set_next gz_set_next_out gz_set_avail_out gz_set_size] in HB.
      rewrite WB in HB. cbn [negb] in HB. discriminate HB. }
    split; [right; exact HMD|].
    split.
    {  
      intros b k' Hown Hk'.
      unfold GzStateBlkA.gz_ownedA, gz_blks in Hown.
      cbn [tl app gz_in gz_out gz_msg gz_strm gz_path_blk gz_self gz_strm_blks gz_set_next gz_set_next_out
           gz_set_avail_out gz_set_size gz_set_next_in gz_set_strm gz_set_out gz_set_in] in Hown.
      destruct Hown as [E | [E | [E | Hown]]].
      - assert (Ho : In b (GzStateBlkA.gz_ownedA g)).
        { unfold GzStateBlkA.gz_ownedA, gz_blks. rewrite IN0, OUT0, STR0. cbn [tl app gz_strm_blks]. left. exact E. }
        exact (Hap b k' Ho Hk').
      - subst b. rewrite LKi in Hk'. injection Hk' as Ek. subst k'. rewrite EKA, EKS. exact KAPi.
      - subst b. rewrite LKo in Hk'. injection Hk' as Ek. subst k'. rewrite EKAo, EKSo. exact KAPo.
      - apply in_app_or in Hown. destruct Hown as [Hm | Hd].
        + assert (Ho : In b (GzStateBlkA.gz_ownedA g)).
          { unfold GzStateBlkA.gz_ownedA, gz_blks. rewrite IN0, OUT0, STR0. cbn [tl app gz_strm_blks]. right.
            rewrite app_nil_r. exact Hm. }
          exact (Hap b k' Ho Hk').
        + exact (DAP b k' Hd Hk'). }
    exact BLK'.
  Qed.
End Gz_initKitSAU.

 
Section Gz_initKitAI.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.

   
  Lemma gziA_ablk_amem : forall A n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk A (A + n) -> amem_rng A n.
  Proof.
    intros A n H. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ H) as (H1 & H2 & H3 & H4).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in H. unfold amem_rng, SHB, HIGHMEM_LO.
    destruct H as [H | H]; [left | right]; lia.
  Qed.

  Lemma gziA_lblk : forall L RNG s LB LBL FK (m : mem) (k : ablk3),
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m -> In k LBL ->
    In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)
    /\ AddrAUS.img_hi <= LibBlkMapA.ab3_addr k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP
    /\ amem_rng (LibBlkMapA.ab3_addr k) (LibBlkMapA.ab3_size k).
  Proof.
    intros L RNG s LB LBL FK m k HA Hk.
    assert (INB : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hk).
    split; [exact INB|].
    destruct k as [[pk Ak] nk].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INB) as (B1 & B2 & B3).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pk Ak nk HA INB) as (_ & (AB & N0 & _) & _).
    cbn [GzCallAU.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B1.
    split; [lia|]. split; [lia|]. exact (gziA_ablk_amem Ak nk AB).
  Qed.

   
  Lemma gziA_blksh : forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem)
      (L' : alayout) (RNG' : footprint) (s' : astateA) (LBs' : list ablock) (m' : mem) (k : ablk3) (a : Z),
    AHEAPS L RNG s LBs m -> AHEAPS L' RNG' s' LBs' m' ->
    In (GzCallAU.to_ablockS k) LBs -> In (GzCallAU.to_ablockS k) LBs' ->
    LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
    m' (wa (shadow_of a)) = m (wa (shadow_of a)).
  Proof.
    intros L RNG s LBs m L' RNG' s' LBs' m' k a H1 H2 I1 I2 Ha. destruct k as [[pk Ak] nk].
    exact (GzFreeStepSAU.gz_blk_shadow_sameA AI L RNG s LBs m L' RNG' s' LBs' m' pk Ak nk a H1 H2 I1 I2 Ha).
  Qed.

   
  Lemma gziA_hb_ids_app : forall l1 l2 : list ablock, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids (l1 ++ l2) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids l1 ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids l2.
  Proof.
    intros l1 l2. induction l1 as [|b l1 IH]; [reflexivity|].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids in *. cbn [app flat_map]. rewrite IH. apply app_assoc.
  Qed.

  Lemma gziA_hb_ids_cons : forall (LB LBL : list ablk3) (k : ablk3) (FK : list ablock),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids (GzCallAU.gz_blocksA LB (k :: LBL) FK)
    = map (fun b : ablk3 => fst (fst b)) LB
      ++ fst (fst k) :: (map (fun b : ablk3 => fst (fst b)) LBL ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids FK).
  Proof.
    intros LB LBL k FK.
    assert (HM : forall X : list ablk3,
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids (map GzCallAU.to_ablockS X) = map (fun b : ablk3 => fst (fst b)) X).
    { induction X as [|b X IH]; [reflexivity|]. cbn [map]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids in *. cbn [flat_map].
      rewrite IH. reflexivity. }
    unfold GzCallAU.gz_blocksA. rewrite gziA_hb_ids_app, HM, map_app. cbn [map]. rewrite <- app_assoc. reflexivity.
  Qed.

  

  Lemma gziA_new_apart : forall L RNG s LB LBL FK (m : mem) (k ks : ablk3),
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB (k :: LBL) FK) m -> In ks LBL ->
    ~ In (fst (fst k)) (map (fun k0 : ablk3 => fst (fst k0)) LBL)
    /\ (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= LibBlkMapA.ab3_addr ks
        \/ LibBlkMapA.ab3_addr ks + LibBlkMapA.ab3_size ks <= LibBlkMapA.ab3_addr k)
    /\ 0 <= LibBlkMapA.ab3_addr k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP.
  Proof using rc AI L3.
    intros L RNG s LB LBL FK m k ks HA INs.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HA) as ND.
    rewrite gziA_hb_ids_cons in ND.
    apply NoDup_remove_2 in ND.
    assert (IDK : ~ In (fst (fst k)) (map (fun k0 : ablk3 => fst (fst k0)) LBL)).
    { intros H. apply ND. apply in_or_app. right. apply in_or_app. left. exact H. }
    assert (NE : GzCallAU.to_ablockS k <> GzCallAU.to_ablockS ks).
    { intros E. apply IDK. apply (f_equal OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind) in E. unfold GzCallAU.to_ablockS in E. cbn in E.
      injection E as E. rewrite E. exact (in_map (fun k0 : ablk3 => fst (fst k0)) LBL ks INs). }
    assert (I1 : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB (k :: LBL) FK)).
    { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. left. reflexivity. }
    assert (I2 : In (GzCallAU.to_ablockS ks) (GzCallAU.gz_blocksA LB (k :: LBL) FK)).
    { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. right. exact INs. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA I1 I2 NE) as DJ.
    destruct (L3 _ _ _ _ _ _ HA I1) as (K0 & K1 & K2).
    split; [exact IDK|].
    destruct k as [[pk Ak] nk]. destruct ks as [[ps As] ns].
    cbn [GzCallAU.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in *.
    split; [exact DJ|]. lia.
  Qed.

   
  Lemma gziA_hb_ids_in : forall (LBs : list ablock) (b : ablock) (p : aptrA),
    In b LBs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind b = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p ->
    In p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids LBs).
  Proof.
    intros LBs b p Hb Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids. apply in_flat_map.
    exists b. split; [exact Hb|]. rewrite Hk. left. reflexivity.
  Qed.

  

  Lemma gziA_new_apart_all : forall L RNG s LB LBL FK (m : mem) (k : ablk3) (b : ablock),
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB (k :: LBL) FK) m -> In b (GzCallAU.gz_blocksA LB LBL FK) ->
    LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
    \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b
       <= LibBlkMapA.ab3_addr k.
  Proof using rc AI.
    intros L RNG s LB LBL FK m k b HA Hb.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HA) as ND.
    rewrite gziA_hb_ids_cons in ND.
    apply NoDup_remove_2 in ND.
    assert (EH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids (GzCallAU.gz_blocksA LB LBL FK)
                 = map (fun b0 : ablk3 => fst (fst b0)) LB
                   ++ (map (fun b0 : ablk3 => fst (fst b0)) LBL ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids FK)).
    { assert (HM : forall X : list ablk3,
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids (map GzCallAU.to_ablockS X)
                 = map (fun b0 : ablk3 => fst (fst b0)) X).
      { induction X as [|b0 X IH]; [reflexivity|]. cbn [map]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids in *.
        cbn [flat_map]. rewrite IH. reflexivity. }
      unfold GzCallAU.gz_blocksA. rewrite gziA_hb_ids_app, HM, map_app. rewrite <- app_assoc. reflexivity. }
    assert (NE : GzCallAU.to_ablockS k <> b).
    { intros E. apply ND. rewrite <- EH. apply (gziA_hb_ids_in _ b (fst (fst k)) Hb). rewrite <- E. reflexivity. }
    assert (I1 : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB (k :: LBL) FK)).
    { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. left. reflexivity. }
    assert (I2 : In b (GzCallAU.gz_blocksA LB (k :: LBL) FK)).
    { unfold GzCallAU.gz_blocksA in Hb |- *. apply in_app_or in Hb. apply in_or_app.
      destruct Hb as [Hb | Hb]; [left | right; exact Hb].
      rewrite map_app in Hb |- *. cbn [map]. apply in_app_or in Hb. apply in_or_app.
      destruct Hb as [Hb | Hb]; [left; exact Hb | right; right; exact Hb]. }
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA I1 I2 NE).
  Qed.

  

  Lemma gziA_win_blk : forall L RNG s LBs (m : mem) (k : ablk3) P len,
    AHEAPS L RNG s LBs m -> In (GzCallAU.to_ablockS k) LBs ->
    LibBlkMapA.ab3_addr k <= P -> P + len <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> 0 < len ->
    shz psegsAUS m P len
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P len
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P len.
  Proof using rc AI.
    intros L RNG s LBs m k P len HA IN H1 H2 H3. destruct k as [[pk A] n].
    cbn [LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in H1, H2.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pk A n HA IN)
      as ((N1 & N2) & (BK & BN0 & BT & BM) & _ & _ & SB & _ & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRW & WRW)).
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX
      in BK, N2.
    split; [|split].
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShzHeapA.shz_of_ablock_any psegsAUS m A n P len SB);
        [lia | unfold ATOP_MAX in *; lia | Z.div_mod_to_equations; lia | exact H1 | exact H2 | exact H3].
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win.
      split; [unfold amem_rng, SHB, HIGHMEM_LO; unfold ATOP_MAX, ATOP_MIN in *; lia|].
      split; [lia|]. exists RLO, RHI. split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [lia|]. split; [lia|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.shw.
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS.
      replace (shadow_of RLO) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad RLO)
        by (unfold shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB; lia).
      replace (Z.of_nat (nshz RLO (RHI - RLO))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (RHI - RLO));
        [exact WRW|].
      unfold nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen. rewrite !Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RRW| |];
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
  Qed.

   
  Lemma gziA_lblk_pos : forall L RNG s LB LBL FK (m : mem) (k : ablk3),
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m -> In k LBL -> 0 < LibBlkMapA.ab3_size k.
  Proof.
    intros L RNG s LB LBL FK m k HA Hk.
    assert (INB : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hk).
    destruct k as [[pk Ak] nk].
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pk Ak nk HA INB)
      as ((N1 & _) & _).
    cbn [LibBlkMapA.ab3_size snd]. lia.
  Qed.

   
  Lemma gziA_lbl_ids_nodup : forall L RNG s LB LBL FK (m : mem),
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m -> List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL).
  Proof.
    intros L RNG s LB LBL FK m HA.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HA) as ND.
    assert (HM : forall X : list ablk3,
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids (map GzCallAU.to_ablockS X)
               = map (fun b : ablk3 => fst (fst b)) X).
    { induction X as [|b X IH]; [reflexivity|]. cbn [map].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids in *.
      cbn [flat_map]. rewrite IH. reflexivity. }
    unfold GzCallAU.gz_blocksA in ND. rewrite gziA_hb_ids_app, HM, map_app in ND.
    exact (gziA_nodup_app_r _ _ (gziA_nodup_app_l _ _ ND)).
  Qed.

   
  Lemma gziA_lblk_apart : forall L RNG s LB LBL FK (m : mem) (k1 k2 : ablk3),
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m -> In k1 LBL -> In k2 LBL -> fst (fst k1) <> fst (fst k2) ->
    LibBlkMapA.ab3_addr k1 + LibBlkMapA.ab3_size k1 <= LibBlkMapA.ab3_addr k2
    \/ LibBlkMapA.ab3_addr k2 + LibBlkMapA.ab3_size k2 <= LibBlkMapA.ab3_addr k1.
  Proof.
    intros L RNG s LB LBL FK m k1 k2 HA I1 I2 NE.
    assert (J1 : In (GzCallAU.to_ablockS k1) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact I1).
    assert (J2 : In (GzCallAU.to_ablockS k2) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact I2).
    assert (NEb : GzCallAU.to_ablockS k1 <> GzCallAU.to_ablockS k2).
    { intros E. apply NE. apply (f_equal OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind) in E.
      unfold GzCallAU.to_ablockS in E. cbn in E. injection E as E. exact E. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA J1 J2
                  NEb) as DJ.
    destruct k1 as [[p1 A1] n1]. destruct k2 as [[p2 A2] n2].
    cbn [GzCallAU.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd]
      in DJ |- *.
    exact DJ.
  Qed.
End Gz_initKitAI.

 
Lemma gziA_msgfreed_owned : forall g b, gz_msg_freed g = Some b -> In b (GzStateBlkA.gz_ownedA g).
Proof.
  intros g b H. unfold gz_msg_freed in H. destruct (gz_msg g) as [|b0 s0] eqn:EM; [discriminate H|].
  destruct (gz_err g =? ZIface.Z_MEM_ERROR); [discriminate H | injection H as <-].
  unfold GzStateBlkA.gz_ownedA, gz_blks. rewrite EM. simpl.
  right. apply in_or_app. right. apply in_or_app. right. left. reflexivity.
Qed.

 
Lemma gziA_errx_blk : forall (Lm : N -> option ablk3) (LBL : list ablk3) p g x,
  GzStateBlkA.gz_in_heapA Lm g LBL -> GzStateBlkA.blk_isA Lm (gz_self g) p 248 ->
  GzOpenSAU.gz_error_xA Lm p g x ->
  exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= x < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k
            /\ ((p + 120 <= x < p + 136)
                \/ exists b, In b (GzStateBlkA.gz_ownedA g) /\ Lm b = Some k).
Proof.
  intros Lm LBL p g x (HND & HIN & HID) (ks & Hks & Aks & Sks) HX.
  assert (Hself : In (gz_self g) (gz_blks g)) by (unfold gz_blks; left; reflexivity).
  destruct (HIN _ Hself) as (ks' & Hks' & INs). rewrite Hks in Hks'. injection Hks' as <-.
  destruct HX as [HX | [HX | (b & Hb & (b' & k & Hb' & Hk & Hr))]].
  - exists ks. split; [exact INs|]. split; [lia|]. left; lia.
  - exists ks. split; [exact INs|]. split; [lia|]. left; lia.
  - destruct Hb' as [E | []]. subst b'.
    pose proof (gziA_msgfreed_owned g b Hb) as Ho.
    assert (Hm : In b (gz_blks g))
      by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Ho).
    destruct (HIN b Hm) as (k' & Hk' & INk). rewrite Hk in Hk'. injection Hk' as <-.
    exists k. split; [exact INk|]. split; [exact Hr|]. right. exists b. split; [exact Ho | exact Hk].
Qed.

Lemma native_rep : forall dr ir m L p g,
  GzLeafStateAU.gzrepA dr ir m L p g -> GzStateAU.gzrepA dr ir m L p g.
Proof. intros until g. exact (fun x => x). Qed.
