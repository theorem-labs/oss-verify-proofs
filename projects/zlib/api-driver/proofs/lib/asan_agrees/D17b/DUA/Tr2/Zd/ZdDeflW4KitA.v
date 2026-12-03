(*              (W4a, ASan deflate() at the stream, the               -11-01): the pieces of deflate_run6agF's
   premises at the stream's representation, from deflate_hkA r1's (ZdDeflW4A.deflate_hkA1) premises: the regions of
   ZcDeflStmtA.strm_rngsA (the z_stream, then each block of the state), a grant inside its block's entry, the slice
   facts of a live heap block (A_ksiteA.blk_factsK), the runtime window from a slice (ZdLiftKit4A.rwin_of_winA), and
   the clear rodata (mem_inv for the trees tables, RELRO for the static descriptors). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel DSLayout ZSLayout FillWinMem RomRead TreesRod.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_ksiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdStmtA ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdLiftKit2A.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a DKBase6a DeflKitA6a DeflPremA TreesRod6a DeflBlkApi6a Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdLiftKit4A.   (*         rwin's two lemmas *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.

(** * The stream's regions *)
Lemma rngs_forall : forall (P : Z * Z -> Prop) (BL : N -> option ablk3) pv ds,
  Forall P (ZcDeflStmtA.strm_rngsA BL pv ds) ->
  P (pv, 112) /\ (forall b blk, In b (LibRepA.def_blksA ds) -> BL b = Some blk -> P (snd (fst blk), snd blk)).
Proof.
  intros P BL pv ds H. unfold ZcDeflStmtA.strm_rngsA in H. apply Forall_cons_iff in H as [H0 H1].
  split; [exact H0 |]. intros b blk Hb Eb. rewrite Forall_forall in H1. apply H1.
  apply in_flat_map. exists b. split; [exact Hb |]. rewrite Eb. left. reflexivity.
Qed.

Lemma in_franges_of_In : forall (l : list (Z * Z)) lo n a, In (lo, n) l -> lo <= a < lo + n -> MemRel.in_franges l a.
Proof.
  induction l as [|[x y] l IH]; intros lo n a I H; [destruct I |]. cbn [MemRel.in_franges].
  destruct I as [E|I]; [injection E as -> ->; left; exact H | right; exact (IH lo n a I H)].
Qed.

Lemma in_rngs_blk : forall (BL : N -> option ablk3) pv ds b blk a,
  In b (LibRepA.def_blksA ds) -> BL b = Some blk -> snd (fst blk) <= a < snd (fst blk) + snd blk ->
  MemRel.in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a.
Proof.
  intros BL pv ds b blk a Hb Eb Ha. apply (in_franges_of_In _ (snd (fst blk)) (snd blk)); [| exact Ha].
  unfold ZcDeflStmtA.strm_rngsA. right. apply in_flat_map. exists b. split; [exact Hb |]. rewrite Eb. left. reflexivity.
Qed.

Lemma in_rngs_pv : forall (BL : N -> option ablk3) pv ds a, pv <= a < pv + 112 ->
  MemRel.in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a.
Proof. intros BL pv ds a Ha. unfold ZcDeflStmtA.strm_rngsA. cbn [MemRel.in_franges]. left. exact Ha. Qed.

(** a grant lies in its block's entry *)
Lemma grant_blkA : forall hdr (BL : N -> option ablk3) b ptr n, 0 <= hdr -> ZRepA.grant_atA hdr BL b ptr n ->
  exists blk, BL b = Some blk /\ snd (fst blk) <= ptr /\ ptr + n <= snd (fst blk) + snd blk.
Proof. intros hdr BL b ptr n H0 (blk & Eb & Ep & En). exists blk. split; [exact Eb | lia]. Qed.

(** * Slices *)
Section Slices.
Context {rc : runConstT}.
Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).

(** a live heap block's slice facts *)
Lemma blkA_slice : forall L RNG st LBk (m : mem) (blk : ablk3),
  AHEAPa L RNG st LBk m -> In (ArmStmtA.to_ablock blk) LBk -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk).
Proof.
  intros L RNG st LBk m blk HP IN P n H1 H2 H3.
  exact (A_ksiteA.blk_factsK AI L RNG st LBk m (fst (fst blk)) (snd (fst blk)) (snd blk) P n HP IN H1 H2 H3).
Qed.

(** a grant of the state's blocks: its slice facts *)
Lemma grant_sliceLB : forall L RNG st LBk (m : mem) hdr (BL : N -> option ablk3) ds b ptr n,
  AHEAPa L RNG st LBk m -> 0 <= hdr -> In b (LibRepA.def_blksA ds) -> ZRepA.grant_atA hdr BL b ptr n ->
  (forall b blk, In b (LibRepA.def_blksA ds) -> BL b = Some blk -> In (ArmStmtA.to_ablock blk) LBk) ->
  ZdStmtA.slice_okA RNG m ptr n.
Proof.
  intros L RNG st LBk m hdr BL ds b ptr n HP H0 Hb G LBK.
  destruct (grant_blkA hdr BL b ptr n H0 G) as (blk & Eb & L1 & L2).
  apply (ZdLiftKit2A.slice_subA RNG m (snd (fst blk)) (snd blk)); [| lia | lia].
  exact (blkA_slice L RNG st LBk m blk HP (LBK b blk Hb Eb)).
Qed.
End Slices.

(** the runtime window over a sub-slice, any length up to the slice's *)
Lemma rwin_of_slice : forall RNG (m : mem) P k n, ZdStmtA.slice_okA RNG m P k -> 0 < k -> 0 <= n <= k ->
  DeflKitA6a.rwin m P n.
Proof.
  intros RNG m P k n S K N. destruct (ZdLiftKit2A.slice_atA RNG m P k S K) as (_ & W & _ & _).
  exact (ZdLiftKit4A.rwin_of_winA m P k n W K N).
Qed.

(** * The clear rodata: the trees tables (read only) and the static descriptors (RELRO) *)
Lemma rod_of_invA : forall (m : mem), Mem.mem_inv psegs m -> DeflPremA.relro_noneA m -> DeflBlkApi6a.rod6a m.
Proof.
  intros m MI RN. unfold DeflBlkApi6a.rod6a, TreesRod6a.trees_rod_clear6a, TreesRod.trees_rod_clear, TreesRod6a.R6a.
  cbn [TreesRod.tr_lo TreesRod.tr_hi TreesRod.tr_sdesc]. split; intros x Hx.
  - destruct (m x) as [b|] eqn:E; [| reflexivity]. exfalso.
    pose proof (MI x b E) as R. rewrite p_ro_addr in R.
    apply andb_false_iff in R as [R|R]; [apply Z.leb_gt in R | apply Z.ltb_ge in R]; lia.
  - specialize (RN (bv_unsigned x) ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_LO,
                                           OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_HI; lia)).
    unfold Mem.wa in RN. rewrite Z_to_bv_bv_unsigned in RN. exact RN.
Qed.
