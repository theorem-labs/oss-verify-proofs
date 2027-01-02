(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP ZliftSeqDP.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation BL := (list (N * (bptr * Z))).

 
Lemma rd_nodup_map_inj : forall {A B : Type} (f : A -> B) (l : list A) a b,
  List.NoDup (map f l) -> In a l -> In b l -> f a = f b -> a = b.
Proof.
  intros A B f l. induction l as [|c l IH]; intros a b ND Ha Hb E; [destruct Ha|].
  cbn in ND. inversion ND as [|y l' NI ND']; subst.
  destruct Ha as [<-|Ha]; destruct Hb as [<-|Hb].
  - reflexivity.
  - exfalso. apply NI. rewrite E. apply in_map. exact Hb.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Ha.
  - exact (IH a b ND' Ha Hb E).
Qed.

 
Lemma rd_bmap_of_lookup : forall (bl : BL) (LBL : list block) x e,
  LibBlkMap.lbl_rel bl LBL -> ZHooksD.blk_lookup x bl = Some e ->
  exists k, LibBlkMap.bmap bl LBL x = Some k /\ blk_id k = fst e.
Proof.
  intros bl. induction bl as [|[b' [q n]] bl IH]; intros LBL x e R E; [discriminate E|].
  destruct LBL as [|k LBL]; [destruct R|].
  cbn in R. destruct R as (Ek & Ekn & R).
  cbn in E |- *. destruct (N.eqb b' x).
  - injection E as <-. exists k. split; [reflexivity| exact Ek].
  - exact (IH LBL x e R E).
Qed.

 
Lemma rd_lookup_of_bmap : forall (bl : BL) (LBL : list block) x k,
  LibBlkMap.lbl_rel bl LBL -> LibBlkMap.bmap bl LBL x = Some k ->
  exists e, ZHooksD.blk_lookup x bl = Some e /\ fst e = blk_id k.
Proof.
  intros bl. induction bl as [|[b' [q n]] bl IH]; intros LBL x k R E; [destruct LBL; discriminate E|].
  destruct LBL as [|k' LBL]; [destruct R|].
  cbn in R. destruct R as (Ek & Ekn & R).
  cbn in E |- *. destruct (N.eqb b' x).
  - injection E as <-. exists (q, n). split; [reflexivity| exact (eq_sym Ek)].
  - exact (IH LBL x k R E).
Qed.

 
Lemma rd_bmap_of_in : forall (bl : BL) (LBL : list block) k,
  LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) -> In k LBL ->
  exists x e, ZHooksD.blk_lookup x bl = Some e /\ fst e = blk_id k /\ LibBlkMap.bmap bl LBL x = Some k.
Proof.
  intros bl. induction bl as [|[b' [q n]] bl IH]; intros LBL k R ND Hk.
  - destruct LBL; [destruct Hk| destruct R].
  - destruct LBL as [|k' LBL]; [destruct R|].
    cbn in R. destruct R as (Ek & Ekn & R).
    cbn in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI ND'].
    destruct Hk as [<-|Hk].
    + exists b', (q, n). cbn. rewrite N.eqb_refl. split; [reflexivity| split; [exact (eq_sym Ek)| reflexivity]].
    + destruct (IH LBL k R ND' Hk) as (x & e & E1 & E2 & E3).
      assert (NE : b' <> x).
      { intros <-. apply NI.
        clear -E1. induction bl as [|[b'' v] bl IH']; [discriminate E1|].
        cbn in E1 |- *. destruct (N.eqb_spec b'' b') as [<-|N]; [left; reflexivity| right; exact (IH' E1)]. }
      exists x, e. cbn. rewrite (proj2 (N.eqb_neq b' x) NE). split; [exact E1| split; [exact E2| exact E3]].
Qed.

 
Lemma rd_bmap_distinct : forall (bl : BL) (LBL : list block) x y k1 k2,
  LibBlkMap.lbl_rel bl LBL -> List.NoDup (map blk_id LBL) ->
  LibBlkMap.bmap bl LBL x = Some k1 -> LibBlkMap.bmap bl LBL y = Some k2 -> x <> y -> blk_id k1 <> blk_id k2.
Proof.
  intros bl. induction bl as [|[b' [q n]] bl IH]; intros LBL x y k1 k2 R ND E1 E2 Nxy; [destruct LBL; discriminate E1|].
  destruct LBL as [|k LBL]; [destruct R|].
  cbn in R. destruct R as (Ek & Ekn & R).
  cbn in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI ND'].
  cbn in E1, E2.
  destruct (N.eqb_spec b' x) as [<-|Nx]; destruct (N.eqb_spec b' y) as [<-|Ny].
  - exfalso. exact (Nxy eq_refl).
  - injection E1 as <-. intros E. apply NI. rewrite E. apply in_map. exact (LibBlkMap.bmap_In _ _ _ _ E2).
  - injection E2 as <-. intros E. apply NI. rewrite <- E. apply in_map. exact (LibBlkMap.bmap_In _ _ _ _ E1).
  - exact (IH LBL x y k1 k2 R ND' E1 E2 Nxy).
Qed.

 
Lemma rd_lookup_of_in : forall (bl : BL) x, In x (map fst bl) -> exists e, ZHooksD.blk_lookup x bl = Some e.
Proof.
  intros bl. induction bl as [|[b' v] bl IH]; intros x Hx; [destruct Hx|].
  cbn in Hx |- *. destruct (N.eqb_spec b' x) as [<-|N]; [exists v; reflexivity|].
  destruct Hx as [E|Hx]; [exfalso; exact (N E)| exact (IH x Hx)].
Qed.

 
Lemma rd_ids_rm_in : forall (ids : list N) b x, x <> b -> In x ids -> In x (ZliftSeqDP.ids_rm b ids).
Proof.
  intros ids. induction ids as [|y ids IH]; intros b x Nxb Hx; [destruct Hx|].
  cbn. destruct (N.eqb_spec y b) as [<-|N].
  - destruct Hx as [<-|Hx]; [exfalso; exact (Nxb eq_refl)| exact Hx].
  - destruct Hx as [<-|Hx]; [left; reflexivity| right; exact (IH b x Nxb Hx)].
Qed.

 
Lemma rd_ids_replay_keep : forall (es : list ZHooksD.zev) (t : Z) (own granted ids : list N) (x : N),
  GzRunS.gz_events_ok t own granted es -> 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
  In x ids -> ~ In x own -> ~ In x granted -> Z.of_N x < t -> In x (ZliftSeqDP.ids_replay es ids).
Proof.
  intros es. induction es as [|ev es IH]; intros t own granted ids x EV T0 TB Hx NO NG Xt; [exact Hx|].
  destruct ev as [b req| i| b]; cbn [GzRunS.gz_events_ok GzRunS.gz_ntick ZliftSeqDP.ids_replay] in EV, TB |- *.
  - destruct EV as (Eb & EV). rewrite Nat2Z.inj_succ in TB.
    assert (M : DslBytes.m32 (t + 1) = t + 1).
    { rewrite DslBytes.m32_mod. apply Z.mod_small. unfold DslBytes.two32. lia. }
    rewrite M in EV.
    apply (IH (t + 1) own (b :: granted) (b :: ids) x EV ltac:(lia) ltac:(lia) (or_intror Hx) NO); [| lia].
    intros [Ex|Ex]; [| exact (NG Ex)]. subst b. rewrite <- Ex in Xt. rewrite Z2N.id in Xt by lia. lia.
  - destruct EV as (Ei & EV). rewrite Nat2Z.inj_succ in TB.
    assert (M : DslBytes.m32 (t + 1) = t + 1).
    { rewrite DslBytes.m32_mod. apply Z.mod_small. unfold DslBytes.two32. lia. }
    rewrite M in EV.
    exact (IH (t + 1) own granted ids x EV ltac:(lia) ltac:(lia) Hx NO NG ltac:(lia)).
  - destruct EV as (Hb & EV).
    apply (IH t own granted (ZliftSeqDP.ids_rm b ids) x EV T0 TB); [| exact NO| exact NG| exact Xt].
    apply rd_ids_rm_in; [| exact Hx]. intros ->. destruct Hb as [Hb|Hb]; [exact (NO Hb)| exact (NG Hb)].
Qed.

 
Lemma rd_bkeep_trans : forall (d dR d1 : DS) (LBL LBLR : list block) (X1 X2 : Z -> Prop),
  GzCallP.gz_bkeep d dR LBL X1 -> GzCallP.gz_lkeep LibBlkMap.bmap d dR LBL LBLR ->
  GzCallP.gz_bkeep dR d1 LBLR X2 ->
  LibBlkMap.lbl_rel (DState.d_blocks d) LBL -> List.NoDup (map fst (DState.d_blocks d)) ->
  List.NoDup (map blk_id LBL) ->
  GzCallP.gz_bkeep d d1 LBL (fun a => X1 a \/ X2 a).
Proof.
  intros d dR d1 LBL LBLR X1 X2 B1 LK B2 R ND NDB x e Hx.
  destruct (B1 x e Hx) as [Hx1|H1]; [|right; intros k Hk Ek a Ha; left; exact (H1 k Hk Ek a Ha)].
  destruct (B2 x e Hx1) as [Hx2|H2]; [left; exact Hx2|].
  right. intros k Hk Ek a Ha. right.
  destruct (rd_bmap_of_lookup _ _ x e R Hx) as (kx & Ekx & Ikx).
  assert (Ekk : k = kx).
  { apply (rd_nodup_map_inj blk_id LBL k kx NDB Hk (LibBlkMap.bmap_In _ _ _ _ Ekx)). rewrite Ek, Ikx. reflexivity. }
  subst kx.
  exact (H2 k (LK x e k Hx Hx1 Ekx) Ek a Ha).
Qed.
