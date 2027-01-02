(*           r2                   for        (piece               ; the     's        correction after          's z4 finding):
   D17b/DU/Tr2/LibRepP.v r2 = r0's text (fae5162c84bdd6e99bdf4c1fe71156e5) unchanged below this comment. r1 (b59288c7) is
   WITHDRAWN: its [Require D17b.DslSpec.LibRepP] loaded the 11-15 plain module, which Require-Imports the PLAIN D17b.DP RMalloc*
   modules, so in every DU importer the short names RMallocRep.* / RMalloc_ifaceP.* resolved to the plain ones (          
   D17b/DU/Zi/HookUProof l.265, HookRawUProof l.233, ZiCopyWalkULem l.106 fail to unify). r2 loads NO D17b.DslSpec.LibRepP and
   NO D17b.DP module; the vocabulary-free helpers are DU-local definitions with the 11-15 bodies (as r0). DU texts never meet
   the plain constants (           0 DU texts in r2a require or name D17b.DslSpec.LibRepP), so the DP r1 two-constant trap does
   not arise on DU. All 42 LibRepU names G09 uses (         's list,                                         ) are present under
   the same names. *)
(*                             for        (piece               ,            ,    ):                       = the DP twin
   D17b/DP/Tr2/LibRepP.v (            ,                                                                  ) over the r2 UBSAN
   vocabulary, same names (   ). DIFFERENCES from the DP twin, each listed (        where the UBSan representation differs,
   follow 11-15 D17b/DslSpec/LibRepU.v; a by-name comparison of w2's LibRepP.v / LibRepU.v (                          )
   finds, after the U -> P renaming, 190 common declarations and these representation differences):
   (1) imports: D17b.DP -> D17b.DU (DUImg, DU RMalloc*, DU StdioFiles, DU RDriver_iface, ...), AddrP -> AddrU,
       D17b.DP.Tr2.{PSpFrame, ArmStmtP} -> D17b.DU.Tr2.{PSpFrame, ArmStmtP};
   (2) the deflate block invariant (           Orig r2 route (c2), plain only; LibRepU has none): slot_blk := True, so
       DEF_BLK holds of every D-state; the names DEF_BLK, slot_blk, slot_blk_def, slot_blk_nondef, lux_def_blk, the
       librepPx conjunct and the slot_blk premises of lu_replace / lu_same are KEPT (trivial on DU) so the DP proofs and
       their callers carry over; the plain-only reader lux_slot_blk (dsk_blk of a deflate slot) is NOT stated;
   (3) LibRepU's UBSan-only definitions are ADDED, text unchanged: zs_curw, cur_ivl (LibRepU.v:181-189) and the named
       law shapes SREP_DEF_CUR, SREP_INF_CUR, SREP_DEF_CUR_FRAME, SREP_INF_CUR_FRAME, SREP_DEF_HA, SREP_INF_HA
       (LibRepU.v:662-676), inside Section LibRepP.
   Everything else is the DP twin's text; every proof is closed by Qed. *)
(*              for        (claim            )            (api r2          PLAIN, lps         ): D17b/DP/Tr2/LibRepP.v = the
   11-15 D17b/DslSpec/LibRepP.v (md5                                 ) over the r2 vocabulary (RULING    ): the imports
   D17b.DP.Sp.PSpFrame -> D17b.DU.Tr2.PSpFrame and D17b.DslSpec.ArmStmtP -> D17b.DU.Tr2.ArmStmtP; every name and statement
   as 11-15; r2 proof edits are marked "r2:" in place. *)
(*            (Orig/     )           , Orig r1 of the plain carrier (c2): the serializer law is lr_ser_nowin13 (no patch 13
   in the original), and the header-map lifts take the inlined contract premises and post (Orig/DslSpec/ArmStmtP r1). *)
(* [comment removed for export]


























 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMalloc_ifaceP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.   (* r2: the Tr2 frame *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.   (* P revision 3 (          ): the model invariants ride in librepPx *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef.   (* revision 4 (       , GD_WHAVE32): CAR *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarReq.   (* revision 8 (zlib 1.4): CARq *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* r2: the Tr2 arm contract *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiBlkDefU.   (*            Orig r2 (c2): dsk_blk, model only, shared *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** The block map: id -> heap block, from the D-state's table and the library's block list *)
(* ===================================================================== *)
(** the library's heap blocks are the D-state's block table entry by entry (same model pointer, same request, same order) *)
Fixpoint lbl_rel (bl : list (N * (bptr * Z))) (LBL : list block) : Prop :=
  match bl, LBL with
  | [], [] => True
  | (b, (p, n)) :: bl', blk :: LBL' => blk_id blk = p /\ blk_size blk = n /\ lbl_rel bl' LBL'
  | _, _ => False
  end.
Fixpoint bmap (bl : list (N * (bptr * Z))) (LBL : list block) (b : N) : option block :=
  match bl, LBL with
  | (b', _) :: bl', blk :: LBL' => if (b' =? b)%N then Some blk else bmap bl' LBL' b
  | _, _ => None
  end.

Lemma lbl_rel_nil_inv LBL : lbl_rel [] LBL -> LBL = [].
Proof. destruct LBL; cbn; [reflexivity| intros []]. Qed.
Lemma lbl_rel_length : forall bl LBL, lbl_rel bl LBL -> length LBL = length bl.
Proof.
  induction bl as [|[b [p n]] bl IH]; intros [|blk LBL] H; cbn in H |- *; try reflexivity; try contradiction.
  f_equal. apply IH. tauto.
Qed.
Lemma bmap_In : forall bl LBL b blk, bmap bl LBL b = Some blk -> In blk LBL.
Proof.
  induction bl as [|[b' pn] bl IH]; intros [|blk0 LBL] b blk H; cbn in H; try discriminate H.
  destruct (b' =? b)%N; [injection H as ->; left; reflexivity| right; eapply IH; exact H].
Qed.
Lemma lbl_rel_app : forall a A b B, lbl_rel a A -> lbl_rel b B -> lbl_rel (a ++ b) (A ++ B).
Proof.
  induction a as [|[i [p n]] a IH]; intros [|blk A] b B Ha Hb; cbn in Ha |- *; try contradiction; [exact Hb|].
  destruct Ha as (E1 & E2 & Ha). repeat split; auto.
Qed.
(** new entries in front do not shadow the old ids *)
Lemma bmap_app_new : forall nb NL bl LBL b, lbl_rel nb NL -> ~ In b (map fst nb) -> bmap (nb ++ bl) (NL ++ LBL) b = bmap bl LBL b.
Proof.
  induction nb as [|[i [p n]] nb IH]; intros [|blk NL] bl LBL b Hr Hn; cbn in Hr |- *; try contradiction; [reflexivity|].
  destruct (N.eqb_spec i b) as [->|NE]; [exfalso; apply Hn; left; reflexivity|].
  apply IH; [tauto| intros Hin; apply Hn; right; exact Hin].
Qed.
(** removing the entry of id [b] from both lists, at the same position *)
Fixpoint lrem (b : N) (bl : list (N * (bptr * Z))) (LBL : list block) : list block :=
  match bl, LBL with
  | (b', _) :: bl', blk :: LBL' => if (b' =? b)%N then LBL' else blk :: lrem b bl' LBL'
  | _, _ => LBL
  end.
Definition brem (b : N) (bl : list (N * (bptr * Z))) : list (N * (bptr * Z)) :=
  match blk_lookup b bl with Some _ => blk_remove b bl | None => bl end.
Lemma blk_remove_notin : forall b (bl : list (N * (bptr * Z))), blk_lookup b bl = None -> blk_remove b bl = bl.
Proof.
  induction bl as [|[b' pq] bl IH]; cbn; intros H; [reflexivity|].
  destruct (b' =? b)%N; [discriminate H| rewrite IH; [reflexivity| exact H]].
Qed.
Lemma brem_remove : forall b (bl : list (N * (bptr * Z))), brem b bl = blk_remove b bl.
Proof. intros b bl. unfold brem. destruct (blk_lookup b bl) eqn:E; [reflexivity| symmetry; apply blk_remove_notin; exact E]. Qed.
Lemma lbl_rel_rem : forall b (bl : list (N * (bptr * Z))) LBL, lbl_rel bl LBL -> lbl_rel (blk_remove b bl) (lrem b bl LBL).
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk LBL] Hr; cbn in Hr |- *; try contradiction; [exact I|].
  destruct (i =? b)%N; [tauto| cbn; repeat split; try tauto]. apply IH. tauto.
Qed.
Lemma bmap_rem : forall b (bl : list (N * (bptr * Z))) LBL x, List.NoDup (map fst bl) -> x <> b -> lbl_rel bl LBL ->
  bmap (blk_remove b bl) (lrem b bl LBL) x = bmap bl LBL x.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk LBL] x ND NE Hr; cbn in Hr |- *; try contradiction; [reflexivity|].
  inversion ND as [|i0 l0 NI ND']; subst.
  destruct (N.eqb_spec i b) as [->|NEb].
  - cbn. destruct (N.eqb_spec b x) as [->|_]; [exfalso; exact (NE eq_refl)| reflexivity].
  - cbn. destruct (i =? x)%N; [reflexivity|]. apply IH; [exact ND'| exact NE| tauto].
Qed.
Lemma lrem_perm : forall b bl LBL blk, lbl_rel bl LBL -> bmap bl LBL b = Some blk -> Permutation (blk :: lrem b bl LBL) LBL.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk0 LBL] blk Hr Hm; cbn in Hr, Hm |- *; try contradiction; try discriminate Hm.
  destruct (i =? b)%N; [injection Hm as ->; apply Permutation_refl|].
  etransitivity; [apply perm_swap|]. apply perm_skip. apply IH; [tauto| exact Hm].
Qed.
Lemma lrem_none : forall b bl LBL, lbl_rel bl LBL -> bmap bl LBL b = None -> lrem b bl LBL = LBL.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk0 LBL] Hr Hm; cbn in Hr, Hm |- *; try contradiction; try reflexivity.
  destruct (i =? b)%N; [discriminate Hm|]. f_equal. apply IH; [tauto| exact Hm].
Qed.
(** a sequence of removals, oldest id first (the destructor's free order, reversed log) *)
Fixpoint lrems (F : list N) (bl : list (N * (bptr * Z))) (LBL : list block) : list block :=
  match F with [] => LBL | b :: F' => lrems F' (brem b bl) (lrem b bl LBL) end.
Fixpoint brems (F : list N) (bl : list (N * (bptr * Z))) : list (N * (bptr * Z)) :=
  match F with [] => bl | b :: F' => brems F' (brem b bl) end.
Lemma brems_rapply : forall F (bl : list (N * (bptr * Z))), brems F bl = rapply (map ZF F) [] bl.
Proof. induction F as [|b F IH]; intros bl; cbn; [reflexivity|]. rewrite IH. unfold brem. reflexivity. Qed.
Lemma lrem_brem_rel : forall b bl LBL, lbl_rel bl LBL -> lbl_rel (brem b bl) (lrem b bl LBL).
Proof. intros b bl LBL Hr. rewrite brem_remove. apply lbl_rel_rem. exact Hr. Qed.
Lemma lbl_rel_rems : forall F bl LBL, lbl_rel bl LBL -> lbl_rel (brems F bl) (lrems F bl LBL).
Proof. induction F as [|b F IH]; intros bl LBL Hr; cbn; [exact Hr|]. apply IH. apply lrem_brem_rel. exact Hr. Qed.
Lemma NoDup_brem : forall b (bl : list (N * (bptr * Z))), List.NoDup (map fst bl) -> List.NoDup (map fst (brem b bl)).
Proof.
  intros b bl ND. rewrite brem_remove. revert ND. induction bl as [|[i pq] bl IH]; cbn; intros ND; [constructor|].
  inversion ND as [|i0 l0 NI ND']; subst. destruct (i =? b)%N; [exact ND'|]. cbn. constructor; [| apply IH; exact ND'].
  intros Hin. apply NI. clear -Hin. induction bl as [|[i' pq'] bl IH]; cbn in *; [exact Hin|].
  destruct (i' =? b)%N; [right; exact Hin| destruct Hin as [Hin|Hin]; [left; exact Hin| right; apply IH; exact Hin]].
Qed.
Lemma bmap_rems : forall F bl LBL x, List.NoDup (map fst bl) -> ~ In x F -> lbl_rel bl LBL ->
  bmap (brems F bl) (lrems F bl LBL) x = bmap bl LBL x.
Proof.
  induction F as [|b F IH]; intros bl LBL x ND NI Hr; cbn; [reflexivity|].
  rewrite IH; [| apply NoDup_brem; exact ND| intros Hin; apply NI; right; exact Hin| apply lrem_brem_rel; exact Hr].
  rewrite brem_remove. apply bmap_rem; [exact ND| intros ->; apply NI; left; reflexivity| exact Hr].
Qed.

(* ===================================================================== *)
(** ** The concrete nullness token and kinds *)
(* ===================================================================== *)
Definition hpP (o : option zobj) (pv : Z) : Prop := match o with None => pv = 0 | Some _ => 0 < pv < 2^64 end.
Lemma hpP_none pv : hpP None pv <-> pv = 0.  Proof. cbn. tauto. Qed.

Definition kind_of (o : option zobj) : Z :=
  match o with None => 0 | Some (ZO_raw _) => K_RAW | Some (ZO_zbuf _) => K_ZBUF | Some (ZO_def _ _) => K_DEF | Some (ZO_inf _ _) => K_INF end.

(** the footprint of a set of block ids under a block map *)
Definition fp_blks (L : N -> option block) (ids : list N) (a : Z) : Prop :=
  exists b blk, In b ids /\ L b = Some blk /\ blk_addr blk <= a < blk_addr blk + blk_size blk.
(** the z_stream struct at the slot's word *)
Definition fp_strm (pv : Z) (a : Z) : Prop := pv <= a < pv + Z.of_N SIZEOF_z_stream.
(** dsl.c's ihdr: the statics' bytes 40..88 *)
Definition ihdr_range (a : Z) : Prop := PDSL_STATICS + 40 <= a < PDSL_STATICS + 88.

(** pointwise agreement transports the two memory predicates (both read [m] only at the addresses they cover) *)
Lemma bytes_at_agree : forall segs (m m' : mem) a bs, bytes_at segs m a bs ->
  (forall x, a <= x < a + Z.of_nat (length bs) -> m' (wa x) = m (wa x)) -> bytes_at segs m' a bs.
Proof.
  intros segs m m' a bs (H0 & H1 & H) AG. split; [exact H0| split; [exact H1|]]. intros i Hi.
  rewrite <- (H i Hi). unfold mrd. rewrite (AG (a + Z.of_nat i)) by lia. reflexivity.
Qed.
Lemma rw_cells_agree : forall segs (m m' : mem) A cs, rw_cells segs m A cs ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> m' (wa x) = m (wa x)) -> rw_cells segs m' A cs.
Proof.
  intros segs m m' A cs [[WF BY] (W0 & W1 & W)] AG. split; [split; [exact WF|]|].
  - eapply bytes_at_agree; [exact BY|]. intros x Hx. apply AG. rewrite (cells_bytes_length cs WF) in Hx. exact Hx.
  - split; [exact W0| split; [exact W1|]]. intros i Hi. unfold wview. rewrite (AG (A + i)) by lia. apply (W i Hi).
Qed.
Lemma length_to_bytes l : length (to_bytes l) = length l.
Proof. unfold to_bytes. apply length_map. Qed.

(** in a duplicate-free flat map, two different slots name disjoint ids *)
Lemma nodup_app_disj {A} (l1 l2 : list A) x : List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|y l1 IH]; cbn; intros ND H1 H2; [exact H1|].
  inversion ND as [|y0 l0 NI ND']; subst. destruct H1 as [->|H1]; [apply NI; apply in_app_iff; right; exact H2| exact (IH ND' H1 H2)].
Qed.
Lemma nodup_app_l {A} (l1 l2 : list A) : List.NoDup (l1 ++ l2) -> List.NoDup l2.
Proof. induction l1 as [|y l1 IH]; cbn; intros ND; [exact ND|]. inversion ND; subst. apply IH. assumption. Qed.
Lemma slots_disjoint : forall (h : list (handle zobj)) i j b, List.NoDup (slots_blks h) -> i <> j -> (i < length h)%nat -> (j < length h)%nat ->
  In b (obj_blks (h_p (nth i h h_empty))) -> In b (obj_blks (h_p (nth j h h_empty))) -> False.
Proof.
  induction h as [|e h IH]; intros i j b ND NE Hi Hj Hbi Hbj; cbn [length] in Hi, Hj; [lia|].
  unfold slots_blks in ND. cbn [flat_map] in ND. fold (slots_blks h) in ND.
  assert (SUB : forall k, (k < length h)%nat -> forall x, In x (obj_blks (h_p (nth k h h_empty))) -> In x (slots_blks h)).
  { intros k Hk x Hx. unfold slots_blks. apply in_flat_map. exists (nth k h h_empty). split; [apply nth_In; exact Hk| exact Hx]. }
  destruct i as [|i], j as [|j]; cbn [nth] in Hbi, Hbj; [lia| | |].
  - exact (nodup_app_disj _ _ b ND Hbi (SUB j ltac:(lia) b Hbj)).
  - exact (nodup_app_disj _ _ b ND Hbj (SUB i ltac:(lia) b Hbi)).
  - exact (IH i j b (nodup_app_l _ _ ND) ltac:(lia) ltac:(lia) ltac:(lia) Hbi Hbj).
Qed.

(* ===================================================================== *)
(** ** The representation LAWS alone (ArmStmtU.arm_machU's fifteen [lr_*] fields), so that the top assembly can feed the per-arm
    machine theorems (which take the laws as premises) BEFORE the record with its [am_step] field exists;            *)
(* ===================================================================== *)
Section Laws.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Record lib_lawsP : Prop := mkLibLawsP {
    ll_frame : forall m m' d ps LA LBL, librep m d ps LA LBL ->
        (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
        arena_blocks_of d LA -> librep m' d ps LA LBL;
    ll_frame_s : forall m m' d ps LA LBL, librep m d ps LA LBL ->
        (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
        arena_blocks_of d LA -> librep m' d ps LA LBL;
    ll_vm : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
        librep m d' ps LA LBL;
    ll_clear : forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
        librep m (hclr i d) (set_nthN i ps 0) LA LBL;
    ll_arena : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
        d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL;
    (* route X on P (          ): the byte file law left the record (ArmStmtP.lr_file_stmt; [lrH_file] below) *)
    ll_begin : forall m d ps (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z) (cs40 : list cell),
        begun_ok m d -> ps = repeat 0 16%nat -> length (d_h d) = 16%nat -> zt_win (d_t d) = arr_make (Z.of_N SC_WIN) 0 ->
        cells_size cs40 = 40%nat -> rw_cells psegs m PDSL_STATICS cs40 ->
        rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]] ->
        rw_cells psegs m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
        rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
        librep m d ps [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] [];
    ll_empty : forall m d ps LA LBL, librep m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) -> LBL = [] /\ d_blocks d = [];
    ll_statics : forall m d ps LA LBL, librep m d ps LA LBL -> exists cs, cells_size cs = 88%nat /\ rw_cells psegs m PDSL_STATICS cs;
    ll_fa_ready : forall m d ps LA LBL, librep m d ps LA LBL -> rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]];
    ll_bytes : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
        h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
        h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
        /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t;
    ll_kinds : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
        (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
        /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
        /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs));
    ll_hp_none : forall pv, hp None pv <-> pv = 0;
    ll_hp_some : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv;
    ll_hp_nz : forall o pv, hp (Some o) pv -> 0 < pv;
    ll_zstrm : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
        lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t
  }.
  (** the machine record from the laws and the walks *)
  Section Mk.
    Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr zt zobj Z.
    Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr zt zobj unit.
    Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr zt zobj unit.
    Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
    Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
    #[local] Abbreviation AST := (@arm_stmtPxB rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp).   (* C: the B form *)
    #[local] Abbreviation KST := (@kill_stmtP rc librep hp).
    #[local] Abbreviation SST := (@ser_stmtP rc librep hp).
    Theorem arm_machP_ofL : lib_lawsP ->
      (forall k, (k < 28)%N -> k <> 27%N -> AST k) ->
      (forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) -> KST P_DEFLATE_END (zkill_def z ds) pv F i d) ->
      (forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) -> KST P_INFLATE_END (zkill_inf z st) pv F i d) ->
      SST K_DEF (ser_def_streamf zser_def) -> SST K_INF (ser_inf_streamf zser_inf) ->
      SST K_RAW ser_bytes_streamf -> SST K_ZBUF ser_bytes_streamf ->
      (forall m d ps LA LBL i z ds, librep m d ps LA LBL -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) -> dslp_win13 ds = false) ->   (*            Orig r1: lr_ser_nowin13 (the original has no patch 13) *)
      @arm_machP rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
    Proof.
      intros [L1 L2 L3 L4 L5 L7 L8 L9 L9b L10 L11 L12 L13 L14 L15] S KD KI SD SI SR SZ RF.
      exact (mkArmMachP zstepD zkill_def zkill_inf zser_def zser_inf librep hp L1 L2 L3 L4 L5 L7 L8 L9 L9b L10 L11 L12 L13 L14 L15 S KD KI SD SI SR SZ RF).
    Qed.
  End Mk.
End Laws.

(** rev4 (          , LUX_WORDS_P; the P twin of LibRepU's revision           ): occupied slots hold distinct address words
    (each payload is its own fresh arena grant) *)
Definition slot_words_apart (h : list (handle zobj)) (ps : list Z) : Prop :=
  forall i j, (i < 16)%nat -> (j < 16)%nat -> i <> j -> h_p (nth i h h_empty) <> None ->
    h_p (nth j h h_empty) <> None -> nth i ps 0 <> nth j ps 0.
(** writing slot [i]: its new word must differ from every other occupied slot's (when the new payload is occupied) *)
Lemma words_apart_set : forall (h : list (handle zobj)) ps i e pv, slot_words_apart h ps -> length h = 16%nat -> length ps = 16%nat ->
  (h_p e <> None -> forall j, (j < 16)%nat -> j <> i -> h_p (nth j h h_empty) <> None -> nth j ps 0 <> pv) ->
  slot_words_apart (set_nth i h e) (set_nth i ps pv).
Proof.
  intros h ps i e pv DW Lh Lp NEW j1 j2 H1 H2 NE O1 O2.
  destruct (Nat.eq_dec j1 i) as [->|N1]; destruct (Nat.eq_dec j2 i) as [->|N2].
  - exfalso. exact (NE eq_refl).
  - rewrite (nth_set_nth_same h i e) in O1 by lia. rewrite (nth_set_nth_other h i j2) in O2 by exact N2.
    rewrite (nth_set_nth_same ps i pv) by lia. rewrite (nth_set_nth_other ps i j2) by exact N2.
    intros E. exact (NEW O1 j2 H2 N2 O2 (eq_sym E)).
  - rewrite (nth_set_nth_same h i e) in O2 by lia. rewrite (nth_set_nth_other h i j1) in O1 by exact N1.
    rewrite (nth_set_nth_same ps i pv) by lia. rewrite (nth_set_nth_other ps i j1) by exact N1.
    exact (NEW O2 j1 H1 N1 O1).
  - rewrite (nth_set_nth_other h i j1) in O1 by exact N1. rewrite (nth_set_nth_other h i j2) in O2 by exact N2.
    rewrite (nth_set_nth_other ps i j1) by exact N1. rewrite (nth_set_nth_other ps i j2) by exact N2.
    exact (DW j1 j2 H1 H2 NE O1 O2).
Qed.
(** clearing slot [i] keeps it *)
Lemma words_apart_clear : forall (h : list (handle zobj)) ps i, slot_words_apart h ps -> length h = 16%nat -> length ps = 16%nat ->
  slot_words_apart (set_nth i h h_empty) (set_nth i ps 0).
Proof. intros h ps i DW Lh Lp. apply words_apart_set; [exact DW| exact Lh| exact Lp|]. intros H. exfalso. apply H. reflexivity. Qed.

(** P revision 3 (          , GZNUL_P; LibRepU revision 3 / 3b, copied text): ZtInvU.ztinv rides in librepPx. One slot payload agrees with the header table (ZtInvU's
    per-stream parts at one entry). Revision 3b (          , ZtInvU r3): a deflate stream's gzhead is 0 or a known header
    with NUL-terminated strings, its extra_len inside its extra buffer, and no driver view; an inflate stream's header id
    is 0 or a header with a view (so a known one) whose buffers fit their caps. Byte objects and empty slots always
    agree *)
(** P revision 4 (       ,           ,             's               (B), GD_WHAVE32; LibRepU revision 4's text): an
    inflate stream's state also keeps the inflate carrier InflateCarDef.CAR (ZtInvU r4's INF_CAR) *)
Definition zt_slot_ok (t : zt) (e : handle zobj) : Prop :=
  match h_p e with
  | Some (ZO_def _ ds) =>
      (ds_gzhead ds = 0
       \/ (In (ds_gzhead ds) (map fst (zt_heads t)) /\ ZtInvU.hdr_nul (hd_lookup (zt_heads t) (ds_gzhead ds))
           /\ ZtInvU.hdr_xlen (hd_lookup (zt_heads t) (ds_gzhead ds)) /\ ~ In (ds_gzhead ds) (map fst (zt_ibufs t))))
      /\ ZtInvU.def_hdr_ok t (h_n e) ds
  | Some (ZO_inf _ st) =>
      (is_head st = 0 \/ (In (is_head st) (map fst (zt_ibufs t)) /\ ZiHdKept.hfit (hd_lookup (zt_heads t) (is_head st))))
      /\ InflateCarDef.CAR st /\ InflateCarReq.CARq st /\ InflateCarReq.CARw st   (* P revision 8 (zlib 1.4, ZtInvU r9): + the requested pair's CARq, and CARw *)
  | _ => True
  end.
Lemma zt_slot_ok_empty t : zt_slot_ok t h_empty.
Proof. exact I. Qed.
(** the same for a payload not yet in a slot (the pending stream of A_hputL.librepPend), at the n its hput will file
    (revision 7: the DEF part reads n) *)
Definition zt_obj_ok (t : zt) (o : zobj) (n : Z) : Prop := zt_slot_ok t {| h_kind := 0; h_p := Some o; h_n := n |}.
Lemma zt_obj_slot : forall t o e, zt_obj_ok t o (h_n e) -> h_p e = Some o -> zt_slot_ok t e.
Proof. intros t o e H E. unfold zt_obj_ok, zt_slot_ok in *. cbn [h_p h_n] in H. rewrite E. exact H. Qed.
(** a re-filed deflate stream keeps its slot's agreement when the library call kept its gzhead (revision 7: and the
    call's step keeps the header facts: ZdHdrpApiU's DEFF lemmas) *)
Lemma zt_slot_ok_def_keep : forall t e e' z ds z' ds', zt_slot_ok t e -> h_p e = Some (ZO_def z ds) ->
  h_p e' = Some (ZO_def z' ds') -> ds_gzhead ds' = ds_gzhead ds ->
  (ZtInvU.def_hdr_ok t (h_n e) ds -> ZtInvU.def_hdr_ok t (h_n e') ds') ->
  zt_slot_ok t e'.
Proof.
  intros t e e' z ds z' ds' OK E E' G D. unfold zt_slot_ok in *. rewrite E in OK. rewrite E'.
  destruct OK as (OK & H). split; [rewrite G; exact OK | exact (D H)].
Qed.
(** zlib 1.4 (      ,           ): ... or CLEARED its gzhead (1.4's deflateResetKeep stores gzhead := Z_NULL) *)
Lemma zt_slot_ok_def_keep0 : forall t e e' z ds z' ds', zt_slot_ok t e -> h_p e = Some (ZO_def z ds) ->
  h_p e' = Some (ZO_def z' ds') -> ds_gzhead ds' = ds_gzhead ds \/ ds_gzhead ds' = 0 ->
  (ZtInvU.def_hdr_ok t (h_n e) ds -> ZtInvU.def_hdr_ok t (h_n e') ds') ->
  zt_slot_ok t e'.
Proof.
  intros t e e' z ds z' ds' OK E E' G D. unfold zt_slot_ok in *. rewrite E in OK. rewrite E'.
  destruct OK as (OK & H). split; [destruct G as [G|G]; rewrite G; [exact OK| left; reflexivity] | exact (D H)].
Qed.
(** revision 7: a deflate slot's header facts, read back *)
Lemma zt_slot_ok_defhdr : forall t e z ds, zt_slot_ok t e -> h_p e = Some (ZO_def z ds) -> ZtInvU.def_hdr_ok t (h_n e) ds.
Proof. intros t e z ds OK E. unfold zt_slot_ok in OK. rewrite E in OK. exact (proj2 OK). Qed.
(** a re-filed inflate stream keeps it when the call kept its header id or cleared it (inflateResetKeep's head = Z_NULL) *)
Lemma zt_slot_ok_inf_keep : forall t e e' z st z' st', zt_slot_ok t e -> h_p e = Some (ZO_inf z st) ->
  h_p e' = Some (ZO_inf z' st') -> is_head st' = is_head st \/ is_head st' = 0 ->
  (InflateCarDef.CAR st -> InflateCarDef.CAR st') ->   (* revision 4: the call's carrier step (an InflateCarrier lemma) *)
  (InflateCarReq.CARq st -> InflateCarReq.CARq st') ->   (* revision 8 (zlib 1.4): the requested pair's step (DU/ZtKeepQ) *)
  (InflateCarReq.CARw st -> InflateCarReq.CARw st') ->   (* revision 8: wrap against reqwrap (DU/ZtKeepQ) *)
  zt_slot_ok t e'.
Proof.
  intros t e e' z st z' st' OK E E' G CS QS WS. unfold zt_slot_ok in *. rewrite E in OK. rewrite E'.
  destruct OK as (OK & C & Q & W). split; [| exact (conj (CS C) (conj (QS Q) (WS W)))].
  destruct G as [G|G]; rewrite G; [exact OK| left; reflexivity].
Qed.
(** revision 4: a slot's carrier, read back *)
Lemma zt_slot_ok_car : forall t e z st, zt_slot_ok t e -> h_p e = Some (ZO_inf z st) -> InflateCarDef.CAR st.
Proof. intros t e z st OK E. unfold zt_slot_ok in OK. rewrite E in OK. exact (proj1 (proj2 OK)). Qed.
(** revision 8 (zlib 1.4): the requested pair's carrier, read back (the premise of s1's 1.4 reset / sync statements) *)
Lemma zt_slot_ok_carq : forall t e z st, zt_slot_ok t e -> h_p e = Some (ZO_inf z st) -> InflateCarReq.CARq st.
Proof. intros t e z st OK E. unfold zt_slot_ok in OK. rewrite E in OK. exact (proj1 (proj2 (proj2 OK))). Qed.
Lemma zt_slot_ok_carw : forall t e z st, zt_slot_ok t e -> h_p e = Some (ZO_inf z st) -> InflateCarReq.CARw st.
Proof. intros t e z st OK E. unfold zt_slot_ok in OK. rewrite E in OK. exact (proj2 (proj2 (proj2 OK))). Qed.
Lemma in_set_nth_inv {A} : forall (l : list A) i v x, In x (set_nth i l v) -> x = v \/ In x l.
Proof.
  induction l as [|y l IH]; intros [|i] v x H; cbn in H; [destruct H| destruct H| |].
  - destruct H as [<-|H]; [left; reflexivity| right; right; exact H].
  - destruct H as [<-|H]; [right; left; reflexivity|]. destruct (IH i v x H) as [E|E]; [left; exact E| right; right; exact E].
Qed.
(** the unfolding every ztinv lemma below works under *)
Ltac zi_unfold := unfold ZtInvU.ztinv, ZtInvU.HDR_IDS_FRESH, ZtInvU.IBUF_IDS, ZtInvU.DEF_GZHEAD_NUL, ZtInvU.INF_HEAD_IDS,
  ZtInvU.IHDR_VIEW, ZtInvU.INF_HEAD_FIT, ZtInvU.DEF_GZHEAD_XLEN, ZtInvU.HEAD_ROLES, ZtInvU.INF_CAR, ZtInvU.WIN_BYTES, ZtInvU.DEF_HDRP in *.
Lemma ztinv_ext : forall (d d' : DS), d_h d' = d_h d -> d_t d' = d_t d -> ZtInvU.ztinv d -> ZtInvU.ztinv d'.
Proof. intros d d' Eh Et H. zi_unfold. rewrite Eh, Et. exact H. Qed.
(** a view key is a header id (IBUF_IDS), and no header id is 0 (HDR_IDS_FRESH) *)
Lemma zi_view_head : forall (t : zt), (forall id b, In (id, b) (zt_ibufs t) -> In id (map fst (zt_heads t))) ->
  forall x, In x (map fst (zt_ibufs t)) -> In x (map fst (zt_heads t)).
Proof. intros t IB x Hx. apply in_map_iff in Hx. destruct Hx as ([k v] & Ek & Hk). cbn [fst] in Ek. subst k. exact (IB x v Hk). Qed.
Lemma zi_head_pos : forall (t : zt), Forall (fun e : Z * GzHeader.gz_header => 0 < fst e < zt_next_hid t) (zt_heads t) ->
  forall x, In x (map fst (zt_heads t)) -> 0 < x.
Proof. intros t HF x Hx. apply in_map_iff in Hx. destruct Hx as (e & <- & He). exact (proj1 (proj1 (Forall_forall _ _) HF e He)). Qed.
(** writing one slot keeps ztinv when the new payload agrees with the table (the table itself is untouched) *)
Lemma ztinv_set : forall (d : DS) i e, ZtInvU.ztinv d -> zt_slot_ok (d_t d) e -> ZtInvU.ztinv (sd_h d (set_nth i (d_h d) e)).
Proof.
  intros d i e H OK. pose proof H as ((HF & N1) & IB & DG & IH & IV & FT & XL & (RD & RI) & IC & WB & DH). zi_unfold.
  cbn [sd_h d_h d_t].
  assert (NZ : ~ In 0 (map fst (zt_ibufs (d_t d)))).
  { intros C. pose proof (zi_head_pos _ HF 0 (zi_view_head _ IB 0 C)). lia. }
  unfold zt_slot_ok in OK.
  split; [split; [exact HF| exact N1]|]. split; [exact IB|].
  split; [| split; [| split; [exact IV| split; [| split; [| split; [split| split; [| split; [exact WB|]]]]]]]].
  - intros e0 z ds Hin Hp. destruct (in_set_nth_inv _ _ _ _ Hin) as [->|Hin']; [| exact (DG e0 z ds Hin' Hp)].
    rewrite Hp in OK. destruct OK as ([G0|(Gin & GN & _)] & _); [left; exact G0| right; split; [exact Gin| exact GN]].
  - intros e0 z st Hin Hp. destruct (in_set_nth_inv _ _ _ _ Hin) as [->|Hin']; [| exact (IH e0 z st Hin' Hp)].
    rewrite Hp in OK. destruct OK as ([G0|(Gv & _)] & _); [left; exact G0| right; exact (zi_view_head _ IB _ Gv)].
  - intros e0 z st Hin Hp NZ0. destruct (in_set_nth_inv _ _ _ _ Hin) as [->|Hin']; [| exact (FT e0 z st Hin' Hp NZ0)].
    rewrite Hp in OK. destruct OK as ([G0|(_ & GF)] & _); [contradiction| exact GF].
  - intros e0 z ds Hin Hp NZ0. destruct (in_set_nth_inv _ _ _ _ Hin) as [->|Hin']; [| exact (XL e0 z ds Hin' Hp NZ0)].
    rewrite Hp in OK. destruct OK as ([G0|(_ & _ & GX & _)] & _); [contradiction| exact GX].
  - intros e0 z ds Hin Hp. destruct (in_set_nth_inv _ _ _ _ Hin) as [->|Hin']; [| exact (RD e0 z ds Hin' Hp)].
    rewrite Hp in OK. destruct OK as ([G0|(_ & _ & _ & GV)] & _); [rewrite G0; exact NZ| exact GV].
  - intros e0 z st Hin Hp. destruct (in_set_nth_inv _ _ _ _ Hin) as [->|Hin']; [| exact (RI e0 z st Hin' Hp)].
    rewrite Hp in OK. destruct OK as ([G0|(Gv & _)] & _); [left; exact G0| right; exact Gv].
  - (* revision 4: the carrier, from the new slot's agreement *)
    intros e0 z st Hin Hp. destruct (in_set_nth_inv _ _ _ _ Hin) as [->|Hin']; [| exact (IC e0 z st Hin' Hp)].
    rewrite Hp in OK. exact (proj2 OK).
  - (* revision 7: the header facts, from the new slot's agreement *)
    intros e0 z ds Hin Hp. destruct (in_set_nth_inv _ _ _ _ Hin) as [->|Hin']; [| exact (DH e0 z ds Hin' Hp)].
    rewrite Hp in OK. exact (proj2 OK).
Qed.
Lemma ztinv_clear : forall (d : DS) i, ZtInvU.ztinv d -> ZtInvU.ztinv (sd_h d (set_nth i (d_h d) h_empty)).
Proof. intros d i H. apply ztinv_set; [exact H| exact I]. Qed.
(** every slot of a ztinv state agrees with the table *)
Lemma ztinv_slot : forall (d : DS) i, ZtInvU.ztinv d -> (i < length (d_h d))%nat -> zt_slot_ok (d_t d) (nth i (d_h d) h_empty).
Proof.
  intros d i H Hi. pose proof H as (_ & _ & DG & IH & _ & FT & XL & (RD & RI) & IC & WB & DH).
  pose proof (nth_In (d_h d) h_empty Hi) as IN. unfold zt_slot_ok.
  destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st]|] eqn:E; try exact I.
  - split; [| exact (DH _ z ds IN E)].   (* revision 7: the header facts *)
    destruct (DG _ z ds IN E) as [G0|[Gin GN]]; [left; exact G0| right].
    split; [exact Gin|]. split; [exact GN|]. split; [| exact (RD _ z ds IN E)].
    apply (XL _ z ds IN E). intros G0. rewrite G0 in Gin. pose proof H as ((HF & _) & IB & _).
    pose proof (zi_head_pos _ HF 0 Gin). lia.
  - split; [| exact (IC _ z st IN E)].   (* revision 4: the carrier *)
    destruct (RI _ z st IN E) as [G0|Gv]; [left; exact G0| right]. split; [exact Gv|].
    apply (FT _ z st IN E). intros G0. rewrite G0 in Gv. pose proof H as ((HF & _) & IB & _).
    pose proof (zi_head_pos _ HF 0 (zi_view_head _ IB 0 Gv)). lia.
Qed.
(** the begun state (begun_ok: all slots empty, no header, no view, ihdr 0; next id at least 1; r6: the window zeroed,
    lr_begin_ok's premise) *)
Lemma ztinv_begun : forall (d : DS), Forall (fun e => e = h_empty) (d_h d) -> zt_heads (d_t d) = [] -> zt_ibufs (d_t d) = [] ->
  zt_ihdr (d_t d) = 0 -> 1 <= zt_next_hid (d_t d) -> zt_win (d_t d) = arr_make (Z.of_N SC_WIN) 0 -> ZtInvU.ztinv d.
Proof.
  intros d HE H0 I0 Z0 N1 HW. zi_unfold. rewrite H0, I0, Z0. rewrite Forall_forall in HE.
  assert (NS : forall e (P : Prop), In e (d_h d) -> h_p e <> None -> P).
  { intros e P Hin Hp. rewrite (HE e Hin) in Hp. exfalso. apply Hp. reflexivity. }
  split; [split; [constructor| exact N1]|]. split; [intros id b []|].
  split; [intros e z ds Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate))|].
  split; [intros e z st Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate))|].
  split; [intros C; exfalso; apply C; reflexivity|].
  split; [intros e z st Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate))|].
  split; [intros e z ds Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate))|].
  split; [split; [intros e z ds Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate))|]|].
  - intros e z st Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate)).
  - split; [intros e z st Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate))|].   (* revision 4: INF_CAR *)
    split.
    + rewrite HW. split; [apply ZIface.arr_len_make| intros j; rewrite ZIface.arr_get_make; lia].   (* r6 *)
    + intros e z ds Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate)).   (* r7: DEF_HDRP *)
Qed.
(** a new header (zt_new_head: id = the next id, appended by hd_update) keeps ztinv: the old ids stay below the new one *)
Lemma zi_hd_update_ids : forall l id h x, In x (map fst (hd_update l id h)) -> x = id \/ In x (map fst l).
Proof.
  induction l as [|[i g] l IH]; intros id h x H; cbn [hd_update map fst In] in *.
  - destruct H as [<-|[]]; left; reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NE]; cbn [map fst In] in H.
    + destruct H as [<-|H]; [left; reflexivity| right; right; exact H].
    + destruct H as [<-|H]; [right; left; reflexivity|]. destruct (IH id h x H) as [E|E]; [left; exact E| right; right; exact E].
Qed.
Lemma zi_hd_update_ids_in : forall l id h x, In x (map fst l) -> In x (map fst (hd_update l id h)).
Proof.
  induction l as [|[i g] l IH]; intros id h x H; cbn [hd_update map fst In] in *; [destruct H|].
  destruct (Z.eqb_spec i id) as [->|NE]; cbn [map fst In]; destruct H as [E|H]; auto.
Qed.
Lemma zi_hd_lookup_other : forall l id h x, x <> id -> hd_lookup (hd_update l id h) x = hd_lookup l x.
Proof.
  induction l as [|[i g] l IH]; intros id h x NE; cbn [hd_update hd_lookup].
  - destruct (Z.eqb_spec id x) as [E|_]; [congruence| reflexivity].
  - destruct (Z.eqb_spec i id) as [->|NE2]; cbn [hd_lookup].
    + destruct (Z.eqb_spec id x) as [E|_]; [congruence| reflexivity].
    + destruct (Z.eqb_spec i x); [reflexivity| apply IH; exact NE].
Qed.
Lemma ztinv_new_head : forall (d : DS) g, ZtInvU.ztinv d -> ZtInvU.ztinv (sd_t d (snd (zt_new_head (d_t d) g))).
Proof.
  intros d g H. pose proof H as ((HF & N1) & IB & DG & IH & IV & FT & XL & RD & RI & WB & DH).
  assert (BEL : forall x, In x (map fst (zt_heads (d_t d))) -> 0 < x < zt_next_hid (d_t d)).
  { intros x Hx. apply in_map_iff in Hx. destruct Hx as (e & <- & He). exact (proj1 (Forall_forall _ _) HF e He). }
  zi_unfold.
  cbn [sd_t d_t d_h zt_new_head snd zt_heads zt_ibufs zt_ihdr zt_next_hid].
  split; [split; [| lia]|].
  { apply Forall_forall. intros e He. assert (Hx : In (fst e) (map fst (hd_update (zt_heads (d_t d)) (zt_next_hid (d_t d)) g)))
      by (apply in_map; exact He).
    destruct (zi_hd_update_ids _ _ _ _ Hx) as [E|E]; [rewrite E; lia| specialize (BEL _ E); lia]. }
  split; [intros id b Hb; apply zi_hd_update_ids_in; exact (IB id b Hb)|].
  split; [| split; [| split; [exact IV| split; [| split; [| split; [exact RD| split; [exact RI| split; [exact WB|]]]]]]]].
  5: { (* revision 7: a deflate stream's gzhead is 0 or an old id, never the new one, so its record is unchanged *)
       intros e z ds Hin Hp. pose proof (DH e z ds Hin Hp) as D.
       assert (NE : ds_gzhead ds <> zt_next_hid (d_t d))
         by (destruct (DG e z ds Hin Hp) as [G0|[Gin _]]; [rewrite G0; lia| specialize (BEL _ Gin); lia]).
       unfold ZtInvU.def_hdr_ok in *. cbn [zt_heads]. rewrite zi_hd_lookup_other by exact NE. exact D. }
  - intros e z ds Hin Hp. destruct (DG e z ds Hin Hp) as [G0|[Gin GN]]; [left; exact G0| right].
    split; [apply zi_hd_update_ids_in; exact Gin|].
    rewrite zi_hd_lookup_other by (specialize (BEL _ Gin); lia). exact GN.
  - intros e z st Hin Hp. destruct (IH e z st Hin Hp) as [G0|Gin]; [left; exact G0| right]. apply zi_hd_update_ids_in. exact Gin.
  - intros e z st Hin Hp NZ. destruct (IH e z st Hin Hp) as [G0|Gin]; [contradiction|].
    rewrite zi_hd_lookup_other by (specialize (BEL _ Gin); lia). exact (FT e z st Hin Hp NZ).
  - intros e z ds Hin Hp NZ. destruct (DG e z ds Hin Hp) as [G0|[Gin _]]; [contradiction|].
    rewrite zi_hd_lookup_other by (specialize (BEL _ Gin); lia). exact (XL e z ds Hin Hp NZ).
Qed.
(** a driver view filed for a known header (ib_put) keeps ztinv *)
Lemma zi_ib_update_in : forall l id b k v, In (k, v) (ib_update l id b) -> (k = id /\ v = b) \/ In (k, v) l.
Proof.
  induction l as [|[i x] l IH]; intros id b k v H; cbn [ib_update In] in *.
  - destruct H as [E|[]]. injection E as -> ->. left. split; reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NE]; cbn [In] in H.
    + destruct H as [E|H]; [injection E as -> ->; left; split; reflexivity| right; right; exact H].
    + destruct H as [E|H]; [right; left; exact E|]. destruct (IH id b k v H) as [E|E]; [left; exact E| right; right; exact E].
Qed.
Lemma zi_ib_update_keys_in : forall l id b x, In x (map fst l) -> In x (map fst (ib_update l id b)).
Proof.
  induction l as [|[i y] l IH]; intros id b x H; cbn [ib_update map fst In] in *; [destruct H|].
  destruct (Z.eqb_spec i id) as [->|NE]; cbn [map fst In]; destruct H as [E|H]; auto.
Qed.
Lemma zi_ib_update_key : forall l id b, In id (map fst (ib_update l id b)).
Proof.
  induction l as [|[i x] l IH]; intros id b; cbn [ib_update map fst In]; [left; reflexivity|].
  destruct (Z.eqb_spec i id) as [->|NE]; cbn [map fst In]; [left; reflexivity| right; apply IH].
Qed.
Lemma zi_ib_update_keys_inv : forall l id b x, In x (map fst (ib_update l id b)) -> x = id \/ In x (map fst l).
Proof.
  intros l id b x Hx. apply in_map_iff in Hx. destruct Hx as ([k v] & Ek & Hk). cbn [fst] in Ek. subst k.
  destruct (zi_ib_update_in _ _ _ _ _ Hk) as [(-> & _)|Hk']; [left; reflexivity| right; apply in_map_iff; exists (x, v); split; [reflexivity| exact Hk']].
Qed.
(** the header ihdr names gets a driver view first (op_inf_header: ib_put before zt_set_ihdr), so setting ihdr keeps ztinv *)
Lemma ztinv_set_ihdr : forall (d : DS) id, ZtInvU.ztinv d -> (id <> 0 -> In id (map fst (zt_ibufs (d_t d)))) ->
  ZtInvU.ztinv (sd_t d (zt_set_ihdr (d_t d) id)).
Proof.
  intros d id (HF & IB & DG & IH & IV & FT & XL & RD & RI & WB) HV. zi_unfold.
  cbn [sd_t d_t d_h zt_set_ihdr zt_heads zt_ibufs zt_ihdr zt_next_hid].
  split; [exact HF|]. split; [exact IB|]. split; [exact DG|]. split; [exact IH|]. split; [exact HV|].
  split; [exact FT|]. split; [exact XL|]. split; [exact RD| split; [exact RI| exact WB]].
Qed.
(** r6 (      's inflateBack window): inflateBack's window write-back (OP_INF_BACK's zt_set_win) keeps ztinv when the
    new window has the window's length and its entries are bytes (inflateBack_stmtU's post) *)
Lemma ztinv_set_win : forall (d : DS) w, ZtInvU.ztinv d -> arr_len w = Z.of_N SC_WIN -> (forall j, 0 <= arr_get w j < 256) ->
  ZtInvU.ztinv (sd_t d (zt_set_win (d_t d) w)).
Proof.
  intros d w (HF & IB & DG & IH & IV & FT & XL & HR & IC & _ & DH) WL WG. zi_unfold.
  cbn [sd_t d_t d_h zt_set_win zt_heads zt_ibufs zt_ihdr zt_next_hid zt_win].
  split; [exact HF|]. split; [exact IB|]. split; [exact DG|]. split; [exact IH|]. split; [exact IV|].
  split; [exact FT|]. split; [exact XL|]. split; [exact HR|].
  split; [exact IC| split; [split; [exact WL| exact WG]| exact DH]].   (* revision 7: the heads are untouched *)
Qed.
(** a view filed for a known header that no deflate stream names (op_inf_header: a fresh id) keeps ztinv *)
Lemma ztinv_ibuf_put : forall (d : DS) id b, ZtInvU.ztinv d -> In id (map fst (zt_heads (d_t d))) ->
  (forall e z ds, In e (d_h d) -> h_p e = Some (ZO_def z ds) -> ds_gzhead ds <> id) ->
  ZtInvU.ztinv (sd_t d (zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) id b))).
Proof.
  intros d id b (HF & IB & DG & IH & IV & FT & XL & (RD & RI) & IC & WB) Hid ND. zi_unfold.
  cbn [sd_t d_t d_h zt_set_ibufs zt_heads zt_ibufs zt_ihdr zt_next_hid].
  split; [exact HF|]. split.
  - intros k v Hk. destruct (zi_ib_update_in _ _ _ _ _ Hk) as [(-> & _)|Hk']; [exact Hid| exact (IB k v Hk')].
  - split; [exact DG|]. split; [exact IH|]. split; [intros Hn; apply zi_ib_update_keys_in; exact (IV Hn)|].
    split; [exact FT|]. split; [exact XL|]. split; [split| split; [| exact WB]].
    + intros e z ds Hin Hp C. destruct (zi_ib_update_keys_inv _ _ _ _ C) as [E|C']; [exact (ND e z ds Hin Hp E)| exact (RD e z ds Hin Hp C')].
    + intros e z st Hin Hp. destruct (RI e z st Hin Hp) as [G0|Gv]; [left; exact G0| right; apply zi_ib_update_keys_in; exact Gv].
    + exact IC.   (* revision 4: the slots are untouched *)
Qed.
Lemma zi_hd_lookup_same : forall l id g, hd_lookup (hd_update l id g) id = g.
Proof.
  induction l as [|[i x] l IH]; intros id g; cbn [hd_update hd_lookup].
  - rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NE]; cbn [hd_lookup]; [rewrite Z.eqb_refl; reflexivity|].
    destruct (Z.eqb_spec i id) as [E|_]; [congruence| apply IH].
Qed.
(** an inflate head rewritten in place (inflateGetHeader's record, inflate's write-back) keeps ztinv when the new record
    still fits its caps: the id has a view, so no deflate stream names it (HEAD_ROLES) *)
Lemma ztinv_head_put : forall (d : DS) id g, ZtInvU.ztinv d -> In id (map fst (zt_ibufs (d_t d))) -> ZiHdKept.hfit g ->
  ZtInvU.ztinv (sd_t d (zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id g))).
Proof.
  intros d id g ((HF & N1) & IB & DG & IH & IV & FT & XL & (RD & RI) & IC & WB & DH) Hv FG.
  pose proof (zi_view_head _ IB id Hv) as Hid.
  assert (KEYS : forall x, In x (map fst (hd_update (zt_heads (d_t d)) id g)) <-> In x (map fst (zt_heads (d_t d)))).
  { intros x; split; [intros Hx; destruct (zi_hd_update_ids _ _ _ _ Hx) as [->|H]; [exact Hid| exact H]| apply zi_hd_update_ids_in]. }
  assert (NDF : forall e z ds, In e (d_h d) -> h_p e = Some (ZO_def z ds) -> ds_gzhead ds <> id).
  { intros e z ds Hin Hp E. apply (RD e z ds Hin Hp). rewrite E. exact Hv. }
  zi_unfold.
  cbn [sd_t d_t d_h zt_set_heads zt_heads zt_ibufs zt_ihdr zt_next_hid].
  split; [split; [| exact N1]|].
  { apply Forall_forall. intros e He. assert (Hx : In (fst e) (map fst (hd_update (zt_heads (d_t d)) id g))) by (apply in_map; exact He).
    apply KEYS in Hx. apply in_map_iff in Hx. destruct Hx as (e' & Ee & He'). rewrite <- Ee. exact (proj1 (Forall_forall _ _) HF e' He'). }
  split; [intros k v Hk; apply KEYS; exact (IB k v Hk)|].
  split; [| split; [| split; [exact IV| split; [| split; [| split; [split; [exact RD| exact RI]| split; [exact IC| split; [exact WB|]]]]]]]].
  5: { (* revision 7: the rewritten id has a view, so it is no deflate stream's gzhead (HEAD_ROLES) *)
       intros e z ds Hin Hp. pose proof (DH e z ds Hin Hp) as D.
       unfold ZtInvU.def_hdr_ok in *. cbn [zt_heads]. rewrite zi_hd_lookup_other by exact (NDF e z ds Hin Hp). exact D. }
  - intros e z ds Hin Hp. destruct (DG e z ds Hin Hp) as [G0|[Gin GN]]; [left; exact G0| right].
    split; [apply KEYS; exact Gin|]. rewrite zi_hd_lookup_other by exact (NDF e z ds Hin Hp). exact GN.
  - intros e z st Hin Hp. destruct (IH e z st Hin Hp) as [G0|Gin]; [left; exact G0| right; apply KEYS; exact Gin].
  - intros e z st Hin Hp NZ. destruct (Z.eq_dec (is_head st) id) as [E|NE].
    + rewrite E, zi_hd_lookup_same. exact FG.
    + rewrite zi_hd_lookup_other by exact NE. exact (FT e z st Hin Hp NZ).
  - intros e z ds Hin Hp NZ. rewrite zi_hd_lookup_other by exact (NDF e z ds Hin Hp). exact (XL e z ds Hin Hp NZ).
Qed.
(** HEAD_ROLES in             's        words: no id is both a deflate stream's gzhead and an inflate stream's head *)
Lemma head_roles_apart : forall (d : DS) e1 e2 z1 ds z2 st, ZtInvU.ztinv d -> In e1 (d_h d) -> In e2 (d_h d) ->
  h_p e1 = Some (ZO_def z1 ds) -> h_p e2 = Some (ZO_inf z2 st) -> ds_gzhead ds = 0 \/ ds_gzhead ds <> is_head st.
Proof.
  intros d e1 e2 z1 ds z2 st (_ & _ & _ & _ & _ & _ & _ & (RD & RI) & _) H1 H2 P1 P2.
  destruct (RI e2 z2 st H2 P2) as [G0|Gv]; [| right; intros E; apply (RD e1 z1 ds H1 P1); rewrite E; exact Gv].
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [E|NE]; [left; exact E| right; rewrite G0; exact NE].
Qed.

(*           (DU twin): the z_stream's four cursor cells and their intervals, from 11-15 LibRepU (w2                               ),
   text unchanged (AddrU's z_stream field offsets) *)
Definition zs_curw (m : mem) (pv : Z) (ni ai no ao : word) : Prop :=
  rw_cells psegs m (pv + AddrU.o_z_stream__next_in) [C8 ni] /\ rw_cells psegs m (pv + AddrU.o_z_stream__avail_in) [C4 ai]
  /\ rw_cells psegs m (pv + AddrU.o_z_stream__next_out) [C8 no] /\ rw_cells psegs m (pv + AddrU.o_z_stream__avail_out) [C4 ao].
(** an address inside one of those four cells *)
Definition cur_ivl (pv a : Z) : Prop :=
  (pv + AddrU.o_z_stream__next_in <= a < pv + AddrU.o_z_stream__next_in + 8)
  \/ (pv + AddrU.o_z_stream__avail_in <= a < pv + AddrU.o_z_stream__avail_in + 4)
  \/ (pv + AddrU.o_z_stream__next_out <= a < pv + AddrU.o_z_stream__next_out + 8)
  \/ (pv + AddrU.o_z_stream__avail_out <= a < pv + AddrU.o_z_stream__avail_out + 4).

Section LibRepP.
  Context {rc : runConstT}.
  (** *** M2's three representations *)
  (** the deflate / inflate stream behind a K_DEF / K_INF slot: memory, the block map, the header-id map, the z_stream address,
      the z_stream scalars, the state *)
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  (** dsl.c's [ihdr] + sc_win's cells + the gz_header structs and header buffers the arena holds, with the header-id map *)
  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.

  (** *** their laws *)
  (** footprint: a stream's representation reads memory only inside the blocks its ids name and its z_stream struct *)
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  (** id map: only the ids the state names matter *)
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  (** the statics/arena part: footprint = ihdr + the non-scratch arena blocks; a fresh arena block is invisible; it yields the
      48 ihdr cells; dsl_begin's state (no header, zero ihdr, zeroed sc_win = the newest of the four scratch blocks) represents
      the begin record; only (win, ihdr, heads, ibufs) of [zt] matter *)
  (** its FOOTPRINT [tfp] (M2's: ihdr, sc_win's cells, the header structs [HA] addresses, the header buffers) *)
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  Hypothesis trep_cells : forall m t LA HA, trep m t LA HA -> exists cs, cells_size cs = 48%nat /\ rw_cells psegs m (PDSL_STATICS + 40) cs.
  Hypothesis trep_begin : forall m t (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z),
      zt_ihdr t = 0 -> zt_heads t = [] -> zt_ibufs t = [] -> zt_win t = arr_make (Z.of_N SC_WIN) 0 ->
      rw_cells psegs m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      trep m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (fun _ => None).
  Hypothesis trep_t : forall m t t' LA HA, trep m t LA HA -> zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
      zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> trep m t' LA HA.

  (* ------------------------------------------------------------------- *)
  (** *** The representation *)
  (* ------------------------------------------------------------------- *)
  (** a payload's bytes / struct sit at the word, inside a non-scratch arena block other than sc_win ([pay_arena], revision
                ; on P           ) with room for [n] bytes *)
  Definition in_lib_arena (LA : list block) (pv n : Z) : Prop :=
    exists blk, In blk (pay_arena LA) /\ pv = blk_addr blk + 16 /\ 16 + n <= blk_size blk.

  Definition slot_rep (m : mem) (L : N -> option block) (HA : Z -> option Z) (LA : list block) (pv : Z) (e : handle zobj) : Prop :=
    h_kind e = kind_of (h_p e) /\ hpP (h_p e) pv /\
    match h_p e with
    | None => True
    | Some (ZO_raw bs) | Some (ZO_zbuf bs) =>
        h_n e = zlength bs /\ bytes_at psegs m pv (to_bytes bs) /\ in_lib_arena LA pv (zlength bs)
    | Some (ZO_def z ds) => in_lib_arena LA pv (Z.of_N SIZEOF_z_stream) /\ srep_def m L HA pv z ds
    | Some (ZO_inf z st) => in_lib_arena LA pv (Z.of_N SIZEOF_z_stream) /\ srep_inf m L HA pv z st
    end.

  (* [comment removed for export] *)
  Definition fa_ready1 (m : mem) : Prop := rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]].
  (* [comment removed for export]

 *)
  Definition strm_tfp_apart (h : list (handle zobj)) (ps : list Z) (T : Z -> Prop) : Prop :=
    forall i a, (i < 16)%nat -> lib_payload (h_p (nth i h h_empty)) = true -> fp_strm (nth i ps 0) a -> T a -> False.
  (** route X on P (LUX_SLOT_TFP_P,           , LibRepU's twin): the byte twin of [strm_tfp_apart]: a raw / zbuf payload lies
      apart from the tables' footprint *)
  Definition bytes_tfp_apart (h : list (handle zobj)) (ps : list Z) (T : Z -> Prop) : Prop :=
    forall i a bs, (i < 16)%nat -> h_p (nth i h h_empty) = Some (ZO_raw bs) \/ h_p (nth i h h_empty) = Some (ZO_zbuf bs) ->
      nth i ps 0 <= a < nth i ps 0 + zlength bs -> T a -> False.
  (** ... and its premise for ONE new slot content [e] at word [pv] (True unless [e] is a byte object) *)
  Definition bytes_tfp_new (T : Z -> Prop) (pv : Z) (e : handle zobj) : Prop :=
    match h_p e with
    | Some (ZO_raw bs) | Some (ZO_zbuf bs) => forall a, pv <= a < pv + zlength bs -> T a -> False
    | _ => True
    end.
  (**            Orig r2 (          ), route (c2) of 11-13        on P (as LibRepU r2): every deflate stream of a slot carries
      the model block invariant ZdRdiBlkDefU.dsk_blk (model only); a slot without a deflate stream carries True. Arm 4 reads
      it by [lux_slot_blk]; [lu_replace] / [lu_same] take [slot_blk] of the new slot, LAST *)
  (*           (DU twin): the 11-15 UBSan representation LibRepU has NO deflate block invariant (          's route (c2) is
     plain only), so on DU every slot carries True: [slot_blk] is True, [DEF_BLK] holds of every D-state, and the
     plain-only reader [lux_slot_blk] is not in this file. Names kept (   ) so the DP twin's proofs and callers carry over. *)
  Definition slot_blk (e : handle zobj) : Prop := True.
  Definition DEF_BLK (d : DS) : Prop := forall e, In e (d_h d) -> slot_blk e.
  (** for the callers of [lu_replace] / [lu_same]: the new slot fact by kind *)
  Lemma slot_blk_def : forall k z ds n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.dsk_blk ds ->
      slot_blk {| h_kind := k; h_p := Some (ZO_def z ds); h_n := n |}.
  Proof. intros k z ds n B. exact I. Qed.
  Lemma slot_blk_nondef : forall e, (forall z ds, h_p e <> Some (ZO_def z ds)) -> slot_blk e.
  Proof. intros e H. exact I. Qed.
  Lemma in_set_nth_or {A} : forall (l : list A) i y x, In x (set_nth i l y) -> x = y \/ In x l.
  Proof.
    induction l as [|a l IH]; intros [|i] y x H; cbn in H |- *; try tauto.
    - destruct H as [<-|H]; [left; reflexivity| right; right; exact H].
    - destruct H as [<-|H]; [right; left; reflexivity|]. destruct (IH i y x H) as [E|E]; [left; exact E| right; right; exact E].
  Qed.
  Definition librepPx (m : mem) (d : DS) (ps : list Z) (LA LBL : list block) (HA : Z -> option Z) : Prop :=
    ((exists cs, cells_size cs = 40%nat /\ rw_cells psegs m PDSL_STATICS cs) /\ fa_ready1 m)
    /\ (trep m (d_t d) LA HA
        /\ forall i, (i < 16)%nat -> slot_rep m (bmap (d_blocks d) LBL) HA LA (nth i ps 0) (nth i (d_h d) h_empty))
    /\ lbl_rel (d_blocks d) LBL
    /\ Permutation (map fst (d_blocks d)) (slots_blks (d_h d))
    /\ strm_tfp_apart (d_h d) ps (tfp (d_t d) LA HA)
    /\ (4 <= length LA)%nat /\ length (d_h d) = 16%nat /\ length ps = 16%nat   (* LibRepU's revision            on P (          ):
                                                                                the four scratch blocks are in LA *)
    /\ slot_words_apart (d_h d) ps   (* rev4 (          , LUX_WORDS_P): LibRepU's revision            on P *)
    /\ ZtInvU.ztinv d   (* P revision 3 (          , GZNUL_P): LibRepU's revision 3 / 3b on P, the model invariants *)
    /\ bytes_tfp_apart (d_h d) ps (tfp (d_t d) LA HA)   (* route X on P (          ): LUX_SLOT_TFP_P *)
    /\ DEF_BLK d.   (*            Orig r2: route (c2) *)
  Definition librepP(m : mem) (d : DS) (ps : list Z) (LA LBL : list block) : Prop := exists HA, librepPx m d ps LA LBL HA.

  (** the PROJECTIONS (          ,             's        condition, LibRepU's twin): one per conjunct of [librepPx] but the
      last ([lux_words_apart], below, keeps its explicit arguments). Code outside this file cites these instead of
      destructing [librepPx] at a fixed arity *)
  Section Proj.
    Variables (m : mem) (d : DS) (ps : list Z) (LA LBL : list block) (HA : Z -> option Z).
    Hypothesis LX : librepPx m d ps LA LBL HA.
    Lemma lux_statics : (exists cs, cells_size cs = 40%nat /\ rw_cells psegs m PDSL_STATICS cs) /\ fa_ready1 m.
    Proof. destruct LX as (X & _). exact X. Qed.
    Lemma lux_statics40 : exists cs, cells_size cs = 40%nat /\ rw_cells psegs m PDSL_STATICS cs.
    Proof. destruct LX as ((X & _) & _). exact X. Qed.
    Lemma lux_fa_ready : fa_ready1 m.
    Proof. destruct LX as ((_ & X) & _). exact X. Qed.
    Lemma lux_trep : trep m (d_t d) LA HA.
    Proof. destruct LX as (_ & (X & _) & _). exact X. Qed.
    Lemma lux_slot_rep : forall i, (i < 16)%nat -> slot_rep m (bmap (d_blocks d) LBL) HA LA (nth i ps 0) (nth i (d_h d) h_empty).
    Proof. destruct LX as (_ & (_ & X) & _). exact X. Qed.
    Lemma lux_lbl_rel : lbl_rel (d_blocks d) LBL.
    Proof. destruct LX as (_ & _ & X & _). exact X. Qed.
    Lemma lux_perm : Permutation (map fst (d_blocks d)) (slots_blks (d_h d)).
    Proof. destruct LX as (_ & _ & _ & X & _). exact X. Qed.
    Lemma lux_strm_tfp : strm_tfp_apart (d_h d) ps (tfp (d_t d) LA HA).
    Proof. destruct LX as (_ & _ & _ & _ & X & _). exact X. Qed.
    Lemma lux_la4 : (4 <= length LA)%nat.
    Proof. destruct LX as (_ & _ & _ & _ & _ & X & _). exact X. Qed.
    (** kept for its users (derived since the four-block revision) *)
    Lemma lux_la3 : (3 <= length LA)%nat.
    Proof. pose proof lux_la4. lia. Qed.
    Lemma lux_h16 : length (d_h d) = 16%nat.
    Proof. destruct LX as (_ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
    Lemma lux_ps16 : length ps = 16%nat.
    Proof. destruct LX as (_ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
    (** P revision 3 (          ): the model invariants (A11P's / the top's interim GZNUL is a part of it) *)
    Lemma lux_ztinv : ZtInvU.ztinv d.
    Proof. destruct LX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
    (** route X on P (          ): a byte object's payload lies apart from the tables' footprint (P_infpush's interim
        LUX_SLOT_TFP) *)
    Lemma lux_bytes_tfp : bytes_tfp_apart (d_h d) ps (tfp (d_t d) LA HA).
    Proof. destruct LX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
    Lemma lux_slot_tfp : forall j a bs, (j < 16)%nat ->
        h_p (nth j (d_h d) h_empty) = Some (ZO_raw bs) \/ h_p (nth j (d_h d) h_empty) = Some (ZO_zbuf bs) ->
        nth j ps 0 <= a < nth j ps 0 + zlength bs -> tfp (d_t d) LA HA a -> False.
    Proof. exact lux_bytes_tfp. Qed.
    (**            Orig r2 (c2) *)
    Lemma lux_def_blk : DEF_BLK d.
    Proof. destruct LX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X). exact X. Qed.
    (*           (DU twin): the plain-only [lux_slot_blk] (dsk_blk of a deflate slot) is not stated: LibRepU has no such fact *)
  End Proj.

  (** the footprint of one slot and of the whole representation (for the arms' fine-grained framing) *)
  Definition slot_fp (L : N -> option block) (pv : Z) (e : handle zobj) (a : Z) : Prop :=
    match h_p e with
    | None => False
    | Some (ZO_raw bs) | Some (ZO_zbuf bs) => pv <= a < pv + zlength bs
    | Some (ZO_def z ds) => fp_strm pv a \/ fp_blks L (def_blks ds) a
    | Some (ZO_inf z st) => fp_strm pv a \/ fp_blks L (inf_blks st) a
    end.
  Definition lib_fp (d : DS) (ps : list Z) (LA LBL : list block) (HA : Z -> option Z) (a : Z) : Prop :=
    (PDSL_STATICS <= a < PDSL_STATICS + 40) \/ tfp (d_t d) LA HA a
    \/ exists i, (i < 16)%nat /\ slot_fp (bmap (d_blocks d) LBL) (nth i ps 0) (nth i (d_h d) h_empty) a.

  (* ------------------------------------------------------------------- *)
  (** *** small facts *)
  (* ------------------------------------------------------------------- *)
  Lemma lib_arena_cons_in : forall (blk b : block) LA, (3 <= length LA)%nat -> In b (lib_arena LA) -> In b (lib_arena (blk :: LA)).
  Proof.
    intros blk b LA HL Hin. unfold lib_arena in *. cbn [length].
    replace (S (length LA) - 3)%nat with (S (length LA - 3)) by lia. cbn [firstn]. right. exact Hin.
  Qed.
  (** [pay_arena] grows with the chain (revision           ; with 3 blocks it is empty) and lies inside [lib_arena] *)
  Lemma pay_arena_cons_in : forall (blk b : block) LA, (3 <= length LA)%nat -> In b (pay_arena LA) -> In b (pay_arena (blk :: LA)).
  Proof.
    intros blk b LA HL Hin. unfold pay_arena in *. cbn [length].
    destruct (Nat.eq_dec (length LA) 3) as [E3|N3]; [rewrite E3 in Hin; destruct Hin|].
    replace (S (length LA) - 4)%nat with (S (length LA - 4)) by lia. cbn [firstn]. right. exact Hin.
  Qed.
  Lemma pay_arena_sub : forall LA b, In b (pay_arena LA) -> In b (lib_arena LA).
  Proof.
    intros LA b Hin. unfold pay_arena, lib_arena in *.
    replace (firstn (length LA - 4) LA) with (firstn (length LA - 4) (firstn (length LA - 3) LA)) in Hin
      by (rewrite firstn_firstn; f_equal; lia).
    rewrite <- (firstn_skipn (length LA - 4) (firstn (length LA - 3) LA)). apply in_or_app. left. exact Hin.
  Qed.
  Lemma in_lib_arena_cons : forall blk LA pv n, (3 <= length LA)%nat -> in_lib_arena LA pv n -> in_lib_arena (blk :: LA) pv n.
  Proof. intros blk LA pv n HL (b & Hb & E & R). exists b. split; [apply pay_arena_cons_in; assumption| auto]. Qed.

  Lemma fp_blks_in_block : forall bl LBL ids a, fp_blks (bmap bl LBL) ids a -> in_block LBL a.
  Proof. intros bl LBL ids a (b & blk & _ & HL & R). exists blk. split; [eapply bmap_In; exact HL| exact R]. Qed.
  Lemma in_lib_arena_strm : forall LA pv a, in_lib_arena LA pv (Z.of_N SIZEOF_z_stream) -> fp_strm pv a -> in_block (lib_arena LA) a.
  Proof.
    intros LA pv a (blk & Hin & E & R) Ha. unfold fp_strm in Ha. exists blk. split; [apply pay_arena_sub; exact Hin|]. subst pv. lia.
  Qed.
  Lemma in_lib_arena_bytes : forall LA pv n a, in_lib_arena LA pv n -> pv <= a < pv + n -> in_block (lib_arena LA) a.
  Proof. intros LA pv n a (blk & Hin & E & R) Ha. exists blk. split; [apply pay_arena_sub; exact Hin|]. subst pv. lia. Qed.

  Lemma kind_of_none o : kind_of o = 0 -> o = None.
  Proof. destruct o as [[bs|bs|z ds|z st]|]; cbv; intros H; try reflexivity; discriminate H. Qed.
  Lemma slot_rep_empty : forall m L HA LA, slot_rep m L HA LA 0 h_empty.
  Proof. intros. unfold slot_rep. cbn. repeat split; reflexivity. Qed.
  Lemma nthN_i16 {A} (i : N) (l : list A) (d : A) : nthN i l d = nth (N.to_nat i) l d.
  Proof. apply nthN_nth. Qed.

  (* ------------------------------------------------------------------- *)
  (** *** The ten [lr_*] laws of [arm_machP], proved (x versions keep the header-id map) *)
  (* ------------------------------------------------------------------- *)
  Theorem lrx_frame : forall m m' d ps LA LBL HA, librepPx m d ps LA LBL HA ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      librepPx m' d ps LA LBL HA.
  Proof.
    intros m m' d ps LA LBL HA (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI) AG.
    assert (AGs : forall a, PDSL_STATICS <= a < PDSL_STATICS + 88 -> m' (wa a) = m (wa a)).
    { intros a Ha. apply AG. right. right. unfold PLIB_W_LO, PLIB_W_HI, PDSL_STATICS in *. lia. }
    split; [| split; [split| split; [exact LR| split; [exact PM| split; [exact AP| auto]]]]].
    - destruct ST as [(cs & Hsz & RW) FA]. split; [exists cs; split; [exact Hsz|]|];
        (eapply rw_cells_agree; [eassumption|]; intros a Ha; apply AGs; try rewrite Hsz in Ha; cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha; lia).
    - eapply trep_frame; [exact TR|]. intros a Ha.
      destruct (trep_fp _ _ _ _ _ TR Ha) as [Hb|Hb]; [apply AGs; unfold ihdr_range in Hb; lia| apply AG; right; left; exact Hb].
    - intros i Hi. specialize (SL i Hi). destruct SL as (K & HP & R). split; [exact K|]. split; [exact HP|].
      destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st]|]; try exact I.
      + destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA].
        eapply bytes_at_agree; [exact BY|]. intros a Ha. apply AG. right. left.
        eapply in_lib_arena_bytes; [exact IA|]. rewrite length_to_bytes in Ha. exact Ha.
      + destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA].
        eapply bytes_at_agree; [exact BY|]. intros a Ha. apply AG. right. left.
        eapply in_lib_arena_bytes; [exact IA|]. rewrite length_to_bytes in Ha. exact Ha.
      + destruct R as [IA SR]. split; [exact IA|]. eapply srep_def_frame; [exact SR|].
        intros a [Ha|Ha]; apply AG; [right; left; eapply in_lib_arena_strm; eassumption| left; eapply fp_blks_in_block; exact Ha].
      + destruct R as [IA SR]. split; [exact IA|]. eapply srep_inf_frame; [exact SR|].
        intros a [Ha|Ha]; apply AG; [right; left; eapply in_lib_arena_strm; eassumption| left; eapply fp_blks_in_block; exact Ha].
  Qed.
  Theorem lr_frame_ok : forall m m' d ps LA LBL, librepP m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librepP m' d ps LA LBL.
  Proof. intros m m' d ps LA LBL [HA H] AG _. exists HA. eapply lrx_frame; eassumption. Qed.

  (** the FINE frame the arms use: memory that agrees on the representation's own footprint [lib_fp] represents the same *)
  Theorem lrx_frame_fine : forall m m' d ps LA LBL HA, librepPx m d ps LA LBL HA ->
      (forall a, lib_fp d ps LA LBL HA a -> m' (wa a) = m (wa a)) -> librepPx m' d ps LA LBL HA.
  Proof.
    intros m m' d ps LA LBL HA (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI) AG.
    split; [| split; [split| split; [exact LR| split; [exact PM| split; [exact AP| auto]]]]].
    - destruct ST as [(cs & Hsz & RW) FA]. split; [exists cs; split; [exact Hsz|]|];
        (eapply rw_cells_agree; [eassumption|]; intros a Ha; apply AG; left; try rewrite Hsz in Ha; cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha; lia).
    - eapply trep_frame; [exact TR|]. intros a Ha. apply AG. right. left. exact Ha.
    - intros i Hi. pose proof (SL i Hi) as (K & HP & R). split; [exact K|]. split; [exact HP|].
      assert (AGi : forall a, slot_fp (bmap (d_blocks d) LBL) (nth i ps 0) (nth i (d_h d) h_empty) a -> m' (wa a) = m (wa a))
        by (intros a Ha; apply AG; right; right; exists i; auto).
      unfold slot_fp in AGi.
      destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st]|]; try exact I.
      + destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA].
        eapply bytes_at_agree; [exact BY|]. intros a Ha. apply AGi. rewrite length_to_bytes in Ha. exact Ha.
      + destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA].
        eapply bytes_at_agree; [exact BY|]. intros a Ha. apply AGi. rewrite length_to_bytes in Ha. exact Ha.
      + destruct R as [IA SR]. split; [exact IA|]. eapply srep_def_frame; [exact SR| exact AGi].
      + destruct R as [IA SR]. split; [exact IA|]. eapply srep_inf_frame; [exact SR| exact AGi].
  Qed.
  (** ... and that footprint lies inside the coarse region (the library's blocks, the non-scratch arena, the statics) *)
  Theorem lib_fp_sub : forall m d ps LA LBL HA a, librepPx m d ps LA LBL HA -> lib_fp d ps LA LBL HA a ->
      in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88).
  Proof.
    intros m d ps LA LBL HA a (ST & (TR & SL) & _) [Ha|[Ha|(i & Hi & Ha)]].
    - right; right; lia.
    - destruct (trep_fp _ _ _ _ _ TR Ha) as [Hb|Hb]; [right; right; unfold ihdr_range in Hb; lia| right; left; exact Hb].
    - destruct (SL i Hi) as (K & HP & R). unfold slot_fp in Ha.
      destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st]|]; [| | | | destruct Ha].
      + destruct R as (N1 & BY & IA). right; left. eapply in_lib_arena_bytes; [exact IA| exact Ha].
      + destruct R as (N1 & BY & IA). right; left. eapply in_lib_arena_bytes; [exact IA| exact Ha].
      + destruct R as [IA SR]. destruct Ha as [Ha|Ha]; [right; left; eapply in_lib_arena_strm; eassumption| left; eapply fp_blks_in_block; exact Ha].
      + destruct R as [IA SR]. destruct Ha as [Ha|Ha]; [right; left; eapply in_lib_arena_strm; eassumption| left; eapply fp_blks_in_block; exact Ha].
  Qed.

  (** the record's fine frame law (pf m0099): agreement on LBL, the non-scratch arena and dsl.c's 88 statics bytes suffices *)
  Theorem lr_frame_s_ok : forall m m' d ps LA LBL, librepP m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librepP m' d ps LA LBL.
  Proof.
    intros m m' d ps LA LBL [HA H] AG _. exists HA. eapply lrx_frame_fine; [exact H|]. intros a Ha. apply AG. eapply lib_fp_sub; [exact H| exact Ha].
  Qed.

  Theorem lrx_vm : forall m d d' ps LA LBL HA, librepPx m d ps LA LBL HA -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      librepPx m d' ps LA LBL HA.
  Proof.
    intros m d d' ps LA LBL HA H Eh Et Eb. pose proof (ztinv_ext d d' Eh Et (lux_ztinv m d ps LA LBL HA H)) as ZI'.
    unfold librepPx, DEF_BLK in *. rewrite Eh, Et, Eb. destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & _ & H10).
    exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj ZI' H10)))))))))).
  Qed.
  Theorem lr_vm_ok : forall m d d' ps LA LBL, librepP m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librepP m d' ps LA LBL.
  Proof. intros m d d' ps LA LBL [HA H] Eh Et Eb _. exists HA. eapply lrx_vm; eassumption. Qed.

  Theorem lrx_clear : forall m d ps LA LBL HA i, librepPx m d ps LA LBL HA -> lib_payload (h_p (nth i (d_h d) h_empty)) = false ->
      librepPx m (hclr (N.of_nat i) d) (set_nth i ps 0) LA LBL HA.
  Proof.
    intros m d ps LA LBL HA i (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI & BT & DB) NL.
    unfold librepPx, hclr. cbn [d_t d_blocks d_h d_arena sd_h]. rewrite !set_nthN_set_nth, !Nat2N.id, !length_set_nth.
    split; [exact ST|]. split; [| split; [exact LR| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16| split; [apply words_apart_clear; assumption| split; [exact (ztinv_clear d i ZI)| split]]]]]]]]].
    - split; [exact TR|]. intros j Hj.
      destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite !nth_set_nth_same by lia. apply slot_rep_empty.
      + rewrite !nth_set_nth_other by exact NE. apply SL. exact Hj.
    - destruct (Nat.lt_ge_cases i (length (d_h d))) as [LT|GE].
      + pose proof (slots_blks_set_nth (d_h d) i h_empty LT) as P. cbn [h_p obj_blks] in P. rewrite app_nil_r in P.
        rewrite (obj_blks_nonlib _ NL), app_nil_r in P. etransitivity; [exact PM| symmetry; exact P].
      + rewrite set_nth_oob by exact GE. exact PM.
    - intros j a Hj HLj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HLj by lia. discriminate HLj.
      + rewrite nth_set_nth_other in HLj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (AP j a Hj HLj Hs).
    - intros j a bs Hj HBj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. destruct HBj as [E|E]; discriminate E.
      + rewrite nth_set_nth_other in HBj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (BT j a bs Hj HBj Hs).
    - unfold DEF_BLK; cbn [d_h sd_h sd_blocks]; intros e He; try rewrite set_nthN_set_nth, Nat2N.id in He;
      destruct (in_set_nth_or _ _ _ _ He) as [->|He']; [exact I| exact (DB e He')].   (* Orig r2 (c2) *)
  Qed.
  Theorem lr_clear_ok: forall m d ps LA LBL i, librepP m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
      librepP m (hclr i d) (set_nthN i ps 0) LA LBL.
  Proof.
    intros m d ps LA LBL i [HA H] NL. exists HA. rewrite nthN_nth in NL.
    pose proof (lrx_clear m d ps LA LBL HA (N.to_nat i) H NL) as R. rewrite N2Nat.id in R. rewrite set_nthN_set_nth. exact R.
  Qed.

  Theorem lrx_arena : forall m d ps LA LBL HA blk, librepPx m d ps LA LBL HA -> librepPx m d ps (blk :: LA) LBL HA.
  Proof.
    intros m d ps LA LBL HA blk (ST & (TR & SL) & LR & PM & AP & HL4 & H16 & P16 & DW & ZI & BT & DB).
    assert (HL : (3 <= length LA)%nat) by lia.
    unfold librepPx. cbn [length].
    split; [exact ST|]. split; [| split; [exact LR| split; [exact PM| split; [| split; [lia| split; [exact H16| split; [exact P16| split; [exact DW|
      split; [exact ZI| split; [intros i a bs Hi HBi Hs Ht; exact (BT i a bs Hi HBi Hs (proj2 (trep_arena _ _ _ _ blk TR HL) a Ht))| exact DB]]]]]]]]]];
      [| intros i a Hi HLi Hs Ht; exact (AP i a Hi HLi Hs (proj2 (trep_arena _ _ _ _ blk TR HL) a Ht))].
    split; [apply (proj1 (trep_arena _ _ _ _ blk TR HL))|]. intros i Hi. specialize (SL i Hi).
    destruct SL as (K & HP & R). split; [exact K|]. split; [exact HP|].
    destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st]|]; try exact I.
    - destruct R as (N1 & BY & IA). split; [exact N1| split; [exact BY| apply in_lib_arena_cons; assumption]].
    - destruct R as (N1 & BY & IA). split; [exact N1| split; [exact BY| apply in_lib_arena_cons; assumption]].
    - destruct R as [IA SR]. split; [apply in_lib_arena_cons; assumption| exact SR].
    - destruct R as [IA SR]. split; [apply in_lib_arena_cons; assumption| exact SR].
  Qed.
  Theorem lr_arena_ok : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b ->
      d_t d = d_t b -> d_blocks d = d_blocks b -> librepP m b ps LA LBL -> librepP m d ps ((p, A, n) :: LA) LBL.
  Proof.
    intros m d ps LA LBL b p A n Ea Eh Et Eb [HA H]. exists HA. eapply lrx_vm; [apply lrx_arena; exact H| auto| auto| auto].
  Qed.

  (** REVISED begin law (          ): the two memory facts dsl_begin leaves (ihdr zeroed, sc_win zeroed) and the D-side shape of
      the begin state are premises; rl's BegunP carries all of them *)
  Theorem lr_begin_ok : forall m d ps (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z) cs40,
      begun_ok m d -> ps = repeat 0 16%nat -> length (d_h d) = 16%nat ->
      zt_win (d_t d) = arr_make (Z.of_N SC_WIN) 0 ->
      cells_size cs40 = 40%nat -> rw_cells psegs m PDSL_STATICS cs40 ->
      rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]] ->
      rw_cells psegs m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      librepP m d ps [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] [].
  Proof.
    intros m d ps p1 p2 p3 p4 A1 A2 A3 A4 cs40 (HE & HB & HH & HI & HIH & HN) -> H16 HW Hsz ST FA IH WIN.
    exists (fun _ => None). unfold librepPx. rewrite HB. cbn [lbl_rel map length].
    assert (E : forall i, nth i (d_h d) h_empty = h_empty).
    { intros i. destruct (nth_in_or_default i (d_h d) h_empty) as [Hin| ->]; [exact (proj1 (Forall_forall _ _) HE _ Hin)| reflexivity]. }
    split; [split; [exists cs40; auto| exact FA]|]. split; [| split; [exact I| split; [| split; [| split; [lia| split; [exact H16| split; [apply repeat_length| split; [intros j1 j2 _ _ _ O1 _; exfalso; apply O1; rewrite E; reflexivity|
      split; [apply ztinv_begun; assumption| split; [intros i a bs Hi HBi; rewrite E in HBi; destruct HBi as [X|X]; discriminate X| intros e He; destruct (In_nth _ _ h_empty He) as (k & Hk & <-); rewrite E; exact I]]]]]]]]]].   (* route X: BT *)
    - split; [apply (trep_begin m (d_t d) p1 p2 p3 p4 A1 A2 A3 A4); assumption|].
      intros i Hi.
      replace (nth i (repeat 0 16) 0) with 0 by (symmetry; apply nth_repeat).
      rewrite E. apply slot_rep_empty.
    - rewrite (slots_blks_nonlib (d_h d)); [apply Permutation_refl|].
      apply Forall_forall. intros e He. rewrite (proj1 (Forall_forall _ _) HE e He). reflexivity.
    - intros i a Hi HLi. rewrite E in HLi. discriminate HLi.
  Qed.

  Theorem lr_empty_ok : forall m d ps LA LBL, librepP m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) -> LBL = [] /\ d_blocks d = [].
  Proof.
    intros m d ps LA LBL (HA & ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI) HK.
    assert (HN : Forall (fun e => lib_payload (h_p e) = false) (d_h d)).
    { apply Forall_forall. intros e He.
      destruct (In_nth _ _ h_empty He) as (i & Hi & <-).
      destruct (SL i ltac:(lia)) as (K & _ & _). rewrite (proj1 (Forall_forall _ _) HK _ He) in K.
      rewrite (kind_of_none _ (eq_sym K)). reflexivity. }
    rewrite (slots_blks_nonlib _ HN) in PM. apply Permutation_sym, Permutation_nil in PM. apply map_eq_nil in PM.
    split; [| exact PM]. rewrite PM in LR. exact (lbl_rel_nil_inv _ LR).
  Qed.

  Theorem lr_statics_ok : forall m d ps LA LBL, librepP m d ps LA LBL -> exists cs, cells_size cs = 88%nat /\ rw_cells psegs m PDSL_STATICS cs.
  Proof.
    intros m d ps LA LBL (HA & ST & (TR & SL) & _). destruct ST as [(cs & Hsz & RW) FA]. destruct (trep_cells _ _ _ _ TR) as (cs' & Hsz' & RW').
    exists (cs ++ cs'). split; [rewrite cells_size_app, Hsz, Hsz'; reflexivity|].
    apply (proj2 (rw_cells_app psegs m PDSL_STATICS cs cs')). split; [exact RW|]. rewrite Hsz. exact RW'.
  Qed.
  Theorem lr_fa_ready_ok : forall m d ps LA LBL, librepP m d ps LA LBL -> rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]].
  Proof. intros m d ps LA LBL (HA & ST & _). exact (proj2 ST). Qed.

  Theorem lr_bytes_ok : forall m d ps LA LBL i o bs, librepP m d ps LA LBL -> (i < 16)%N ->
      h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
      h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
      /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Proof.
    intros m d ps LA LBL i o bs (HA & ST & (TR & SL) & _) Hi Ho HO. rewrite !nthN_nth in *.
    destruct (SL (N.to_nat i) ltac:(lia)) as (K & HP & R). rewrite Ho in R.
    destruct HO as [-> | ->]; destruct R as (N1 & BY & ([[p A] t] & Hin & E & Rr)); (split; [exact N1| split; [exact BY| exists p, A, t; split; [apply pay_arena_sub; exact Hin| auto]]]).
  Qed.

  Ltac kiff := split; [intros X; first [discriminate X| repeat eexists; reflexivity]| intros X; decompose [ex] X; first [discriminate| reflexivity]].
  Theorem lr_kinds_ok : forall m d ps LA LBL e, librepP m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hpP (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = K_RAW <-> exists bs', h_p e = Some (ZO_raw bs')) /\ (h_kind e = K_ZBUF <-> exists bs', h_p e = Some (ZO_zbuf bs')).
  Proof.
    intros m d ps LA LBL e (HA & ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI) He.
    destruct (In_nth _ _ h_empty He) as (i & Hi & <-).
    destruct (SL i ltac:(lia)) as (K & HP & _). rewrite K. clear K.
    destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st]|]; cbn [kind_of hpP] in HP |- *; cbv [K_DEF K_INF K_RAW K_ZBUF];
      (split; [kiff|]); (split; [kiff|]); (split; [intros X; first [discriminate X| reflexivity]|]);
      (split; [first [exists (nth i ps 0); split; [exact HP| lia]| exists 0; split; [reflexivity| lia]]|]); (split; kiff).
  Qed.

  Theorem lr_hp_none_ok : forall pv, hpP None pv <-> pv = 0.
  Proof. intros pv. cbn. tauto. Qed.
  Theorem lr_hp_some_ok : forall (o : zobj) pv, 0 < pv < 2^64 -> hpP (Some o) pv.
  Proof. intros o pv H. exact H. Qed.
  Theorem lr_hp_nz_ok : forall (o : zobj) pv, hpP (Some o) pv -> 0 < pv.
  Proof. intros o pv H. cbn in H. lia. Qed.
  Theorem lr_zstrm_ok : forall m d ps LA LBL i o, librepP m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  Proof.
    intros m d ps LA LBL i o (HA & ST & (TR & SL) & _) Hi Ho HL. rewrite !nthN_nth in *.
    destruct (SL (N.to_nat i) ltac:(lia)) as (K & HP & R). rewrite Ho in R.
    destruct o as [bs|bs|z ds|z st]; try discriminate HL; destruct R as [([[p A] t] & Hin & E & Rr) _];
      exists p, A, t; (split; [apply pay_arena_sub; exact Hin|]); unfold blk_addr, blk_size in *; cbn in E, Rr; cbv [SIZEOF_z_stream] in Rr; lia.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** UPDATE laws for the arms (first: the byte objects keepD / mutate file) *)
  (* ------------------------------------------------------------------- *)
  (* [comment removed for export]
 *)
  Theorem lu_file_bytes : forall m d ps LA LBL HA i kind o bs pv n,
      librepPx m d ps LA LBL HA -> (i < 16)%nat -> nth i (d_h d) h_empty = h_empty ->
      (kind = K_RAW /\ o = ZO_raw bs) \/ (kind = K_ZBUF /\ o = ZO_zbuf bs) -> n = zlength bs -> 0 < pv < 2^64 ->
      bytes_at psegs m pv (to_bytes bs) -> in_lib_arena LA pv (zlength bs) ->
      (forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv) ->   (* rev4: LUX_WORDS_P *)
      (forall a, pv <= a < pv + zlength bs -> tfp (d_t d) LA HA a -> False) ->   (* route X on P (          ): the bytes apart from tfp *)
      librepPx m (sd_h d (set_nth i (d_h d) {| h_kind := kind; h_p := Some o; h_n := n |})) (set_nth i ps pv) LA LBL HA.
  Proof.
    intros m d ps LA LBL HA i kind o bs pv n (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI & BT & DB) Hi HE HK -> Hpv BY IA NW NT.
    unfold librepPx. cbn [d_t d_blocks d_h sd_h]. rewrite !length_set_nth.
    split; [exact ST|]. split; [| split; [exact LR| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16| split; [apply words_apart_set; [exact DW| exact H16| exact P16| intros _; exact NW]|
      split; [apply ztinv_set; [exact ZI| destruct HK as [[_ ->]|[_ ->]]; exact I]| split]]]]]]]]].
    - split; [exact TR|]. intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite !nth_set_nth_same by lia. unfold slot_rep. cbn [h_kind h_p h_n].
        destruct HK as [[-> ->]|[-> ->]]; cbn [kind_of hpP]; (split; [reflexivity| split; [exact Hpv| split; [reflexivity| split; [exact BY| exact IA]]]]).
      + rewrite !nth_set_nth_other by exact NE. apply SL. exact Hj.
    - pose proof (slots_blks_set_nth (d_h d) i {| h_kind := kind; h_p := Some o; h_n := zlength bs |} ltac:(lia)) as P.
      rewrite HE in P.
      assert (E : obj_blks (Some o) = []) by (destruct HK as [[_ ->]|[_ ->]]; reflexivity).
      cbn [h_p] in P. rewrite E in P. cbn [obj_blks] in P. rewrite !app_nil_r in P.
      etransitivity; [exact PM| symmetry; exact P].
    - intros j a Hj HLj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HLj by lia. cbn [h_p] in HLj. destruct HK as [[_ ->]|[_ ->]]; discriminate HLj.
      + rewrite nth_set_nth_other in HLj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (AP j a Hj HLj Hs).
    - intros j a bs' Hj HBj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. rewrite nth_set_nth_same in Hs by lia. cbn [h_p] in HBj.
        destruct HK as [[_ ->]|[_ ->]]; destruct HBj as [E|E]; inversion E; subst; exact (NT a Hs).
      + rewrite nth_set_nth_other in HBj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (BT j a bs' Hj HBj Hs).
    - unfold DEF_BLK; cbn [d_h sd_h sd_blocks]; intros e He;
      destruct (in_set_nth_or _ _ _ _ He) as [->|He']; [destruct HK as [[_ ->]|[_ ->]]; exact I| exact (DB e He')].   (* Orig r2 (c2) *)
  Qed.
  (** slots name only ids of the table (from the permutation) *)
  Lemma slot_ids_in : forall (h : list (handle zobj)) (bl : list (N * (bptr * Z))) j b,
    Permutation (map fst bl) (slots_blks h) -> In b (obj_blks (h_p (nth j h h_empty))) -> In b (map fst bl).
  Proof.
    intros h bl j b PM Hb. eapply Permutation_in; [symmetry; exact PM|].
    unfold slots_blks. apply in_flat_map. exists (nth j h h_empty). split; [| exact Hb].
    destruct (nth_in_or_default j h h_empty) as [Hin| E]; [exact Hin|]. rewrite E in Hb. cbn in Hb. destruct Hb.
  Qed.
  Lemma slot_rep_map : forall m L L' HA LA pv e, slot_rep m L HA LA pv e ->
    (forall b, In b (obj_blks (h_p e)) -> L' b = L b) -> slot_rep m L' HA LA pv e.
  Proof.
    intros m L L' HA LA pv e (K & HP & R) HL. split; [exact K|]. split; [exact HP|].
    destruct (h_p e) as [[bs|bs|z ds|z st]|]; try exact R.
    - destruct R as [IA SR]. split; [exact IA|]. eapply srep_def_map; [exact SR|]. intros b Hb. apply HL. exact Hb.
    - destruct R as [IA SR]. split; [exact IA|]. eapply srep_inf_map; [exact SR|]. intros b Hb. apply HL. exact Hb.
  Qed.
  Lemma slot_rep_frame : forall m m' L HA LA pv e, slot_rep m L HA LA pv e ->
    (forall a, slot_fp L pv e a -> m' (wa a) = m (wa a)) -> slot_rep m' L HA LA pv e.
  Proof.
    intros m m' L HA LA pv e (K & HP & R) AG. split; [exact K|]. split; [exact HP|]. unfold slot_fp in AG.
    destruct (h_p e) as [[bs|bs|z ds|z st]|]; try exact I.
    - destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA]. eapply bytes_at_agree; [exact BY|]. intros a Ha. apply AG. rewrite length_to_bytes in Ha. exact Ha.
    - destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA]. eapply bytes_at_agree; [exact BY|]. intros a Ha. apply AG. rewrite length_to_bytes in Ha. exact Ha.
    - destruct R as [IA SR]. split; [exact IA|]. eapply srep_def_frame; [exact SR| exact AG].
    - destruct R as [IA SR]. split; [exact IA|]. eapply srep_inf_frame; [exact SR| exact AG].
  Qed.

  (* [comment removed for export]


 *)
  Theorem lu_replace : forall m m' d ps LA LBL HA i e' pv' (nb : list (N * (bptr * Z))) (NL : list block),
      librepPx m d ps LA LBL HA -> (i < 16)%nat ->
      lbl_rel nb NL -> (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
      Permutation (map fst nb ++ obj_blks (h_p (nth i (d_h d) h_empty))) (obj_blks (h_p e')) ->
      (forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40) \/ tfp (d_t d) LA HA a
                 \/ (exists j, (j < 16)%nat /\ j <> i /\ slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a) ->
                 m' (wa a) = m (wa a)) ->
      slot_rep m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA LA pv' e' ->
      (lib_payload (h_p e') = true -> forall a, fp_strm pv' a -> tfp (d_t d) LA HA a -> False) ->     (*             strm_tfp_apart *)
      (h_p e' <> None -> forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv') ->   (* rev4: LUX_WORDS_P *)
      zt_slot_ok (d_t d) e' ->   (* P revision 3 (          ): ztinv; [lux_slot_ok] + [zt_slot_ok_def_keep] / [zt_slot_ok_inf_keep] at a re-file *)
      bytes_tfp_new (tfp (d_t d) LA HA) pv' e' ->   (* route X on P (          ): True for a stream (I), [lux_slot_tfp] at a re-file *)
      slot_blk e' ->   (*            Orig r2 (c2): I for a non-deflate slot; [lux_slot_blk] at a re-file of the same ds *)
      librepPx m' (sd_blocks (sd_h d (set_nth i (d_h d) e')) (nb ++ d_blocks d)) (set_nth i ps pv') LA (NL ++ LBL) HA.
  Proof.
    intros m m' d ps LA LBL HA i e' pv' nb NL (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI & BT & DB) Hi Hnb Hfresh Hperm AG SR' APn NW ZOK BTn SBn.
    pose proof (ztinv_set d i e' ZI ZOK) as ZI'.
    unfold librepPx. cbn [d_t d_blocks d_h sd_h sd_blocks]. rewrite !length_set_nth.
    split; [| split; [split| split; [| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16|
                                                       split; [apply words_apart_set; [exact DW| exact H16| exact P16| exact NW]| split; [exact ZI'| split]]]]]]]]]];
      [| | | | | intros j a Hj HLj Hs; destruct (Nat.eq_dec j i) as [->|NE];
                 [rewrite nth_set_nth_same in HLj by lia; rewrite nth_set_nth_same in Hs by lia; exact (APn HLj a Hs)
                 | rewrite nth_set_nth_other in HLj by exact NE; rewrite nth_set_nth_other in Hs by exact NE; exact (AP j a Hj HLj Hs)]| |].
    - destruct ST as [(cs & Hsz & RW) FA]. split; [exists cs; split; [exact Hsz|]|];
        (eapply rw_cells_agree; [eassumption|]; intros a Ha; apply AG; left; try rewrite Hsz in Ha; cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha; lia).
    - eapply trep_frame; [exact TR|]. intros a Ha. apply AG. right; left. exact Ha.
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite !nth_set_nth_same by lia. exact SR'.
      + rewrite !nth_set_nth_other by exact NE. eapply slot_rep_map.
        * eapply slot_rep_frame; [apply SL; exact Hj|]. intros a Ha. apply AG. right; right. exists j. auto.
        * intros b Hb. apply (bmap_app_new nb NL (d_blocks d) LBL b Hnb). intros Hin.
          destruct (proj1 (in_map_iff fst (d_blocks d) b) (slot_ids_in _ _ j b PM Hb)) as (x & Ex & Hx).
          exact (Hfresh b x Hin Hx Ex).
    - apply lbl_rel_app; [exact Hnb| exact LR].
    - rewrite map_app. pose proof (slots_blks_set_nth (d_h d) i e' ltac:(lia)) as P.
      set (OB := obj_blks (h_p (nth i (d_h d) h_empty))) in *.
      assert (Q : Permutation (slots_blks (set_nth i (d_h d) e') ++ OB) ((map fst nb ++ slots_blks (d_h d)) ++ OB)).
      { etransitivity; [exact P|].
        etransitivity; [apply Permutation_app_head; symmetry; exact Hperm|].
        rewrite app_assoc. apply Permutation_app_tail. apply Permutation_app_comm. }
      apply Permutation_app_inv_r in Q.
      etransitivity; [| symmetry; exact Q]. apply Permutation_app_head. exact PM.
    - intros j a bs Hj HBj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. rewrite nth_set_nth_same in Hs by lia. unfold bytes_tfp_new in BTn.
        destruct HBj as [E|E]; rewrite E in BTn; exact (BTn a Hs).
      + rewrite nth_set_nth_other in HBj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (BT j a bs Hj HBj Hs).
    - unfold DEF_BLK; cbn [d_h sd_h sd_blocks]; intros e He;
      destruct (in_set_nth_or _ _ _ _ He) as [->|He']; [exact SBn| exact (DB e He')].   (* Orig r2 (c2) *)
  Qed.

  (** THE SAME-BLOCKS UPDATE LAW (          , for su's / pf's in-place stream arms = F#5 class S-UPD): slot i's payload is
      replaced by one naming the SAME block ids (up to permutation), memory changed only inside slot i's footprint, the table and
      the library's block list unchanged: [lu_replace] with no grant *)
  Theorem lu_same : forall m m' d ps LA LBL HA i e' pv',
      librepPx m d ps LA LBL HA -> (i < 16)%nat ->
      Permutation (obj_blks (h_p (nth i (d_h d) h_empty))) (obj_blks (h_p e')) ->
      (forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40) \/ tfp (d_t d) LA HA a
                 \/ (exists j, (j < 16)%nat /\ j <> i /\ slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a) ->
                 m' (wa a) = m (wa a)) ->
      slot_rep m' (bmap (d_blocks d) LBL) HA LA pv' e' ->
      (lib_payload (h_p e') = true -> forall a, fp_strm pv' a -> tfp (d_t d) LA HA a -> False) ->     (*             from lux_apart_strm at the PRE state when pv' = nth i ps 0 over a stream *)
      (h_p e' <> None -> forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv') ->   (* rev4: [lux_words_same] when pv' = nth i ps 0 *)
      zt_slot_ok (d_t d) e' ->   (* P revision 3 (          ): ztinv *)
      bytes_tfp_new (tfp (d_t d) LA HA) pv' e' ->   (* route X on P (          ): True for a stream (I), [lux_slot_tfp] at a re-file *)
      slot_blk e' ->   (*            Orig r2 (c2): I for a non-deflate slot; [lux_slot_blk] at a re-file of the same ds *)
      librepPx m' (sd_h d (set_nth i (d_h d) e')) (set_nth i ps pv') LA LBL HA.
  Proof.
    intros m m' d ps LA LBL HA i e' pv' LR Hi Hperm AG SR' APn NW ZOK BTn SBn.
    pose proof (lu_replace m m' d ps LA LBL HA i e' pv' [] [] LR Hi I ltac:(intros b x Hb; destruct Hb) Hperm AG SR' APn NW ZOK BTn SBn) as R.
    cbn [map app] in R. replace (sd_blocks (sd_h d (set_nth i (d_h d) e')) (d_blocks d)) with (sd_h d (set_nth i (d_h d) e')) in R by (destruct d; reflexivity).
    exact R.
  Qed.
  (** rev4 (LUX_WORDS_P): occupied slots hold distinct words (the walkers' interim LUX_WORDS on P is this projection), and the
      form a re-file at the same word uses (LibRepU's [lux_words_same]) *)
  Lemma lux_words_apart : forall m d ps LA LBL HA, librepPx m d ps LA LBL HA -> slot_words_apart (d_h d) ps.
  Proof. intros m d ps LA LBL HA (_ & _ & _ & _ & _ & _ & _ & _ & DW & _). exact DW. Qed.
  Lemma lux_words_same : forall m d ps LA LBL HA i, librepPx m d ps LA LBL HA -> (i < 16)%nat -> h_p (nth i (d_h d) h_empty) <> None ->
      forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> nth i ps 0.
  Proof. intros m d ps LA LBL HA i (_ & _ & _ & _ & _ & _ & _ & _ & DW & _) Hi Oi j Hj NE Oj. exact (DW j i Hj Hi NE Oj Oi). Qed.
  (** P revision 3 (          ): one slot's agreement with the table (LibRepU's [lux_slot_ok]) *)
  Lemma lux_slot_ok : forall m d ps LA LBL HA i, librepPx m d ps LA LBL HA -> (i < 16)%nat ->
      zt_slot_ok (d_t d) (nth i (d_h d) h_empty).
  Proof.
    intros m d ps LA LBL HA i LX Hi.
    apply ztinv_slot; [exact (lux_ztinv m d ps LA LBL HA LX)| rewrite (lux_h16 m d ps LA LBL HA LX); exact Hi].
  Qed.
  (** route X on P (          ): [bytes_tfp_new] of [lu_replace] / [lu_same] for a library stream holds trivially ... *)
  Lemma bytes_tfp_new_lib : forall T pv e, lib_payload (h_p e) = true -> bytes_tfp_new T pv e.
  Proof. intros T pv e HL. unfold bytes_tfp_new. destruct (h_p e) as [[bs|bs|z ds|z st]|]; try discriminate HL; exact I. Qed.
  (** ... and for a re-file keeping slot i's payload object and word, from [lux_slot_tfp] *)
  Lemma lux_bytes_new_same : forall m d ps LA LBL HA i e, librepPx m d ps LA LBL HA -> (i < 16)%nat ->
      h_p e = h_p (nth i (d_h d) h_empty) -> bytes_tfp_new (tfp (d_t d) LA HA) (nth i ps 0) e.
  Proof.
    intros m d ps LA LBL HA i e LX Hi E. unfold bytes_tfp_new. rewrite E.
    destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st]|] eqn:EP; try exact I;
      intros a Ha Ht; exact (lux_bytes_tfp m d ps LA LBL HA LX i a bs Hi ltac:(auto) Ha Ht).
  Qed.
  (** ... packaged at the [librepP] level when the new payload's representation does not mention the header-id map (byte objects)
      or for a caller that re-proves slot_rep at the opened HA: open with [librepP_open], close with [ex_intro] *)
  Lemma librepP_open : forall m d ps LA LBL, librepP m d ps LA LBL -> exists HA, librepPx m d ps LA LBL HA.
  Proof. intros m d ps LA LBL H. exact H. Qed.

  (** THE KILL LAW: slot i's library payload goes (its ids [F], in any order a permutation of the named ones, are freed one by one:
      the table loses those entries, the library's block list the corresponding blocks), the slot is cleared, its word is 0 *)
  Theorem lu_kill : forall m d ps LA LBL HA i F,
      librepPx m d ps LA LBL HA -> (i < 16)%nat -> List.NoDup (map fst (d_blocks d)) ->
      Permutation F (obj_blks (h_p (nth i (d_h d) h_empty))) ->
      librepPx m (sd_blocks (hclr (N.of_nat i) d) (brems F (d_blocks d))) (set_nth i ps 0) LA (lrems F (d_blocks d) LBL) HA.
  Proof.
    intros m d ps LA LBL HA i F (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI & BT & DB) Hi ND HF.
    unfold librepPx, hclr. rewrite set_nthN_set_nth, Nat2N.id. cbn [d_t d_blocks d_h sd_h sd_blocks]. rewrite !length_set_nth.
    (* the ids named by slot i are exactly its own: no other slot names them (NoDup of the table's ids) *)
    assert (NDs : List.NoDup (slots_blks (d_h d))) by (eapply Permutation_NoDup; [exact PM| exact ND]).
    assert (OWN : forall j b, (j < 16)%nat -> j <> i -> In b (obj_blks (h_p (nth j (d_h d) h_empty))) -> ~ In b F).
    { intros j b Hj NE Hb HbF. apply (slots_disjoint (d_h d) j i b NDs NE ltac:(lia) ltac:(lia) Hb).
      eapply Permutation_in; [exact HF| exact HbF]. }
    split; [exact ST|]. split; [split; [exact TR|]| split; [| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16|
                                                       split; [apply words_apart_clear; assumption| split; [exact (ztinv_clear d i ZI)| split]]]]]]]]].
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite !nth_set_nth_same by lia. apply slot_rep_empty.
      + rewrite !nth_set_nth_other by exact NE. eapply slot_rep_map; [apply SL; exact Hj|].
        intros b Hb. apply bmap_rems; [exact ND| exact (OWN j b Hj NE Hb)| exact LR].
    - apply lbl_rel_rems. exact LR.
    - rewrite brems_rapply.
      pose proof (slots_blks_set_nth (d_h d) i h_empty ltac:(lia)) as P. cbn [h_p obj_blks] in P. rewrite app_nil_r in P.
      apply (rapply_frees_perm F []). etransitivity; [exact PM|].
      etransitivity; [| apply Permutation_app; [symmetry; exact HF| apply Permutation_refl]].
      etransitivity; [| apply Permutation_app_comm]. symmetry. exact P.
    - intros j a Hj HLj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HLj by lia. discriminate HLj.
      + rewrite nth_set_nth_other in HLj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (AP j a Hj HLj Hs).
    - intros j a bs Hj HBj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. destruct HBj as [E|E]; discriminate E.
      + rewrite nth_set_nth_other in HBj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (BT j a bs Hj HBj Hs).
    - unfold DEF_BLK; cbn [d_h sd_h sd_blocks]; intros e He; try rewrite set_nthN_set_nth, Nat2N.id in He;
      destruct (in_set_nth_or _ _ _ _ He) as [->|He']; [exact I| exact (DB e He')].   (* Orig r2 (c2) *)
  Qed.

  (* route X on P (          ): [lr_file_ok] (the file law over [librepP]) is gone, as on U: the bytes-apart conjunct needs the
              before the grant at the SAME header map. The file law is [lrH_file] at [librepPH HA] *)

  (* ------------------------------------------------------------------- *)
  (** *** APARTNESS (su m0091,           ): what an in-place stream call may write (slot i's z_stream struct, the blocks its ids
      name) is apart from everything else the representation reads — from rl's heap predicate [RHEAP] over (input ++ arena ++ the
      library's blocks): members at different ids are disjoint ranges, no member meets dsl.c's statics *)
  (* ------------------------------------------------------------------- *)
  Lemma in_firstn_in {A} (n : nat) (l : list A) x : In x (firstn n l) -> In x l.
  Proof. intros H. rewrite <- (firstn_skipn n l). apply in_or_app. left. exact H. Qed.
  Lemma lib_arena_sub : forall LA b, In b (lib_arena LA) -> In b LA.
  Proof. intros LA b. unfold lib_arena. apply in_firstn_in. Qed.

  (** different PARTS of a duplicate-free-id list, or different VALUES in it, carry different ids *)
  Lemma ids_apart_parts : forall (X L1 L2 : list block) b1 b2, List.NoDup (map blk_id (X ++ L1 ++ L2)) -> In b1 L1 -> In b2 L2 -> blk_id b1 <> blk_id b2.
  Proof.
    intros X L1 L2 b1 b2 ND H1 H2 E. rewrite !map_app in ND. apply NoDup_app_remove_l in ND.
    apply (nodup_app_disj _ _ (blk_id b1) ND); [apply in_map; exact H1| rewrite E; apply in_map; exact H2].
  Qed.
  Lemma ids_apart_vals : forall (L : list block) b1 b2, List.NoDup (map blk_id L) -> In b1 L -> In b2 L -> b1 <> b2 -> blk_id b1 <> blk_id b2.
  Proof.
    intros L b1 b2 ND H1 H2 NE E.
    destruct (In_nth_error _ _ H1) as [k1 K1]. destruct (In_nth_error _ _ H2) as [k2 K2].
    assert (L1 : (k1 < length L)%nat) by (destruct (Nat.lt_ge_cases k1 (length L)) as [LT|GE]; [exact LT| rewrite (proj2 (nth_error_None L k1) GE) in K1; discriminate K1]).
    assert (Hk : k1 = k2).
    { apply (proj1 (NoDup_nth_error _) ND k1 k2); [rewrite length_map; exact L1|]. rewrite !nth_error_map, K1, K2. cbn. rewrite E. reflexivity. }
    subst k2. rewrite K1 in K2. injection K2 as ->. exact (NE eq_refl).
  Qed.
  (** the block map sends different ids to members of [LBL] at different ids *)
  Lemma bmap_apart_ids : forall (bl : list (N * (bptr * Z))) LBL b b' B B', lbl_rel bl LBL -> List.NoDup (map blk_id LBL) -> b <> b' ->
      bmap bl LBL b = Some B -> bmap bl LBL b' = Some B' -> blk_id B <> blk_id B'.
  Proof.
    induction bl as [|[b0 [p0 n0]] bl IH]; intros LBL b b' B B' LR ND NE E E'; destruct LBL as [|blk LBL]; cbn in E, E'; try discriminate E.
    cbn in LR. destruct LR as (_ & _ & LR). cbn [map] in ND. inversion ND as [|x l NI ND']; subst.
    destruct (N.eqb_spec b0 b) as [<-|N1]; destruct (N.eqb_spec b0 b') as [<-|N2].
    - exact (False_ind _ (NE eq_refl)).
    - injection E as <-. intros EQ. apply NI. rewrite EQ. apply in_map. eapply bmap_In. exact E'.
    - injection E' as <-. intros EQ. apply NI. rewrite <- EQ. apply in_map. eapply bmap_In. exact E.
    - exact (IH LBL b b' B B' LR ND' NE E E').
  Qed.
  (** rl's facts, as used here: members at different ids are disjoint; no member meets dsl.c's statics *)
  Lemma rheap_apart : forall s L m b1 b2 a, RHEAP s L m -> In b1 L -> In b2 L -> blk_id b1 <> blk_id b2 ->
      blk_addr b1 <= a < blk_addr b1 + blk_size b1 -> ~ (blk_addr b2 <= a < blk_addr b2 + blk_size b2).
  Proof. intros s L m b1 b2 a HP H1 H2 NE Ra. pose proof (RHEAP_blocks_disjoint_proof s L m b1 b2 HP H1 H2 NE). lia. Qed.
  Lemma rheap_not_statics : forall s L m b a, RHEAP s L m -> In b L -> blk_addr b <= a < blk_addr b + blk_size b ->
      ~ (PDSL_STATICS <= a < PDSL_STATICS + 88).
  Proof. intros s L m b a HP Hb Ra. pose proof (RHEAP_block_range_proof s L m b HP Hb) as (R1 & R2 & R3 & R4 & R5). unfold PDSL_STATICS. lia. Qed.
  (** the arena block behind an occupied slot, and the slot's footprint split: its own range there / the blocks its ids name *)
  Lemma slot_rep_blk : forall m L HA LA pv e, slot_rep m L HA LA pv e -> h_p e <> None ->
      exists blk n, In blk (lib_arena LA) /\ pv = blk_addr blk + 16 /\ 16 + n <= blk_size blk /\ 0 <= n
                    /\ (forall a, slot_fp L pv e a -> (pv <= a < pv + n) \/ fp_blks L (obj_blks (h_p e)) a).
  Proof.
    intros m L HA LA pv e (K & HP & R) HN. unfold slot_fp.
    destruct (h_p e) as [[bs|bs|z ds|z st]|]; [| | | | exact (False_ind _ (HN eq_refl))].
    - destruct R as (_ & _ & (blk & Hblk & E & Rn)). exists blk, (zlength bs). unfold zlength in *. split; [apply pay_arena_sub; exact Hblk| split; [exact E| split; [exact Rn| split; [lia| intros a Ha; left; exact Ha]]]].
    - destruct R as (_ & _ & (blk & Hblk & E & Rn)). exists blk, (zlength bs). unfold zlength in *. split; [apply pay_arena_sub; exact Hblk| split; [exact E| split; [exact Rn| split; [lia| intros a Ha; left; exact Ha]]]].
    - destruct R as [(blk & Hblk & E & Rn) _]. exists blk, (Z.of_N SIZEOF_z_stream). split; [apply pay_arena_sub; exact Hblk| split; [exact E| split; [exact Rn| split; [cbv; discriminate| intros a [Ha|Ha]; [left; exact Ha| right; exact Ha]]]]].
    - destruct R as [(blk & Hblk & E & Rn) _]. exists blk, (Z.of_N SIZEOF_z_stream). split; [apply pay_arena_sub; exact Hblk| split; [exact E| split; [exact Rn| split; [cbv; discriminate| intros a [Ha|Ha]; [left; exact Ha| right; exact Ha]]]]].
  Qed.
  Lemma slot_fp_some : forall L pv e a, slot_fp L pv e a -> h_p e <> None.
  Proof. intros L pv e a Hs E0. unfold slot_fp in Hs. rewrite E0 in Hs. exact Hs. Qed.

  (** N1: the blocks slot i's ids name vs: another slot, dsl.c's statics, the statics/arena representation *)
  Theorem lux_apart_blks : forall m d ps LA LBL HA s LB i j a,
      librepPx m d ps LA LBL HA -> RHEAP s (LB ++ LA ++ LBL) m -> List.NoDup (map fst (d_blocks d)) ->
      (i < 16)%nat -> (j < 16)%nat -> i <> j ->
      fp_blks (bmap (d_blocks d) LBL) (obj_blks (h_p (nth i (d_h d) h_empty))) a ->
      ~ slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a
      /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88) /\ ~ tfp (d_t d) LA HA a.
  Proof.
    intros m d ps LA LBL HA s LB i j a (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI) HP ND Hi Hj NE (b & B & Hb & EB & Ra).
    pose proof (RHEAP_blocks_nodup_proof _ _ _ HP) as NDH.
    assert (NDL : List.NoDup (map blk_id LBL)) by (rewrite !map_app in NDH; apply NoDup_app_remove_l in NDH; apply NoDup_app_remove_l in NDH; exact NDH).
    pose proof (bmap_In _ _ _ _ EB) as INB.
    assert (INB3 : In B (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact INB).
    assert (AR : forall blk, In blk (lib_arena LA) -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk)).
    { intros blk Hblk. apply (rheap_apart s _ m B blk a HP INB3); [apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact Hblk| | exact Ra].
      apply not_eq_sym. apply (ids_apart_parts LB LA LBL); [exact NDH| apply lib_arena_sub; exact Hblk| exact INB]. }
    split; [| split; [eapply rheap_not_statics; [exact HP| exact INB3| exact Ra]|]].
    - intros Hs. destruct (slot_rep_blk _ _ _ _ _ _ (SL j Hj) (slot_fp_some _ _ _ _ Hs)) as (blk & n & Hblk & Epv & Rn & Hn & FP).
      destruct (FP a Hs) as [Ha|(b' & B' & Hb' & EB' & Ra')].
      + apply (AR blk Hblk). lia.
      + assert (NEb : b <> b').
        { intros <-. eapply (slots_disjoint (d_h d) i j b); [eapply Permutation_NoDup; [exact PM| exact ND]| exact NE| lia| lia| exact Hb| exact Hb']. }
        apply (rheap_apart s _ m B B' a HP INB3); [apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact EB'
          | exact (bmap_apart_ids _ _ b b' B B' LR NDL NEb EB EB')| exact Ra| exact Ra'].
    - intros Ht. destruct (trep_fp _ _ _ _ _ TR Ht) as [Hh|(blk & Hblk & Rb)].
      + unfold ihdr_range in Hh. apply (rheap_not_statics s _ m B a HP INB3 Ra). lia.
      + exact (AR blk Hblk Rb).
  Qed.

  (* [comment removed for export]

 *)
  Theorem lux_apart_strm : forall m d ps LA LBL HA s LB i a,
      librepPx m d ps LA LBL HA -> RHEAP s (LB ++ LA ++ LBL) m -> List.NoDup (map fst (d_blocks d)) ->
      (i < 16)%nat -> lib_payload (h_p (nth i (d_h d) h_empty)) = true -> fp_strm (nth i ps 0) a ->
      ~ (PDSL_STATICS <= a < PDSL_STATICS + 88) /\ ~ tfp (d_t d) LA HA a
      /\ (forall j, (j < 16)%nat -> j <> i -> nth j ps 0 <> nth i ps 0 -> ~ slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a).
  Proof.
    intros m d ps LA LBL HA s LB i a (ST & (TR & SL) & LR & PM & AP & HL & H16 & P16 & DW & ZI) HP ND Hi HLi Hs.
    pose proof (RHEAP_blocks_nodup_proof _ _ _ HP) as NDH.
    destruct (SL i Hi) as (K & HPi & R).
    assert (Bi : exists blk, In blk (lib_arena LA) /\ nth i ps 0 = blk_addr blk + 16 /\ 16 + Z.of_N SIZEOF_z_stream <= blk_size blk).
    { destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st]|]; try discriminate HLi; destruct (proj1 R) as (blk & Hb & E1 & R1); (exists blk; split; [apply pay_arena_sub; exact Hb| split; assumption]). }
    destruct Bi as (B & INB & Epv & Rsz).
    assert (INB3 : In B (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact INB).
    assert (Ra : blk_addr B <= a < blk_addr B + blk_size B) by (unfold fp_strm in Hs; lia).
    split; [eapply rheap_not_statics; [exact HP| exact INB3| exact Ra]|]. split; [intros Ht; exact (AP i a Hi HLi Hs Ht)|].
    intros j Hj NE NW Hsj.
    destruct (slot_rep_blk _ _ _ _ _ _ (SL j Hj) (slot_fp_some _ _ _ _ Hsj)) as (blk & n & Hblk & Epj & Rn & Hn & FP).
    destruct (FP a Hsj) as [Ha|(b' & B' & Hb' & EB' & Ra')].
    - (* slot j's own range: another arena block *)
      apply (rheap_apart s _ m B blk a HP INB3); [apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact Hblk| | exact Ra| lia].
      apply (ids_apart_vals (LB ++ LA ++ LBL)); [exact NDH| exact INB3| apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact Hblk|].
      intros <-. apply NW. lia.
    - (* slot j's blocks: the library's, apart from the arena *)
      apply (rheap_apart s _ m B B' a HP INB3); [apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact EB'| | exact Ra| exact Ra'].
      apply (ids_apart_parts LB LA LBL); [exact NDH| apply lib_arena_sub; exact INB| eapply bmap_In; exact EB'].
  Qed.

  (** for the FILERS, at dsl_zalloc time: the fresh arena block [blk] (rl's malloc joined it to the heap list) meets nothing the
      representation reads, before and after it joins [LA]; and its payload word differs from every occupied slot's word *)
  Theorem lux_fresh : forall m d ps LA LBL HA s LB blk m',
      librepPx m d ps LA LBL HA -> RHEAP s (LB ++ (blk :: LA) ++ LBL) m' -> 0 < blk_size blk ->
      (forall a, blk_addr blk <= a < blk_addr blk + blk_size blk ->
          ~ (PDSL_STATICS <= a < PDSL_STATICS + 88) /\ ~ tfp (d_t d) LA HA a /\ ~ tfp (d_t d) (blk :: LA) HA a
          /\ forall j, (j < 16)%nat -> ~ slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a)
      /\ (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> blk_addr blk + 16).
  Proof.
    intros m d ps LA LBL HA s LB blk m' (ST & (TR & SL) & LR & PM & AP & HL4 & H16 & P16 & DW & ZI) HP Hsz.
    assert (HL : (3 <= length LA)%nat) by lia.
    pose proof (RHEAP_blocks_nodup_proof _ _ _ HP) as NDH.
    assert (INK : In blk (LB ++ (blk :: LA) ++ LBL)) by (apply in_or_app; right; left; reflexivity).
    assert (IDS : forall x, In x LA \/ In x LBL -> blk_id blk <> blk_id x).
    { intros x Hx. apply (ids_apart_parts LB [blk] (LA ++ LBL)); [exact NDH| left; reflexivity| apply in_or_app; exact Hx]. }
    assert (INX : forall x, In x LA \/ In x LBL -> In x (LB ++ (blk :: LA) ++ LBL)).
    { intros x [Hx|Hx]; apply in_or_app; right; [right; apply in_or_app; left; exact Hx| right; apply in_or_app; right; exact Hx]. }
    assert (AX : forall x a, In x LA \/ In x LBL -> blk_addr blk <= a < blk_addr blk + blk_size blk -> ~ (blk_addr x <= a < blk_addr x + blk_size x)).
    { intros x a Hx Ra. exact (rheap_apart s _ m' blk x a HP INK (INX x Hx) (IDS x Hx) Ra). }
    split.
    - intros a Ra.
      assert (NT : ~ tfp (d_t d) LA HA a).
      { intros Ht. destruct (trep_fp _ _ _ _ _ TR Ht) as [Hh|(x & Hx & Rx)].
        + unfold ihdr_range in Hh. apply (rheap_not_statics s _ m' blk a HP INK Ra). lia.
        + exact (AX x a (or_introl (lib_arena_sub _ _ Hx)) Ra Rx). }
      split; [exact (rheap_not_statics s _ m' blk a HP INK Ra)|]. split; [exact NT|]. split; [intros Ht; exact (NT (proj2 (trep_arena _ _ _ _ blk TR HL) a Ht))|].
      intros j Hj Hs. destruct (slot_rep_blk _ _ _ _ _ _ (SL j Hj) (slot_fp_some _ _ _ _ Hs)) as (x & n & Hx & Epj & Rn & Hn & FP).
      destruct (FP a Hs) as [Ha|(b' & B' & Hb' & EB' & Ra')].
      + apply (AX x a (or_introl (lib_arena_sub _ _ Hx)) Ra). lia.
      + exact (AX B' a (or_intror (bmap_In _ _ _ _ EB')) Ra Ra').
    - intros j Hj HN E. destruct (slot_rep_blk _ _ _ _ _ _ (SL j Hj) HN) as (x & n & Hx & Epj & Rn & Hn & FP).
      apply (AX x (blk_addr blk) (or_introl (lib_arena_sub _ _ Hx))); lia.
  Qed.

  (* ------------------------------------------------------------------- *)
  (* [comment removed for export]


 *)
  (* ------------------------------------------------------------------- *)
  Definition librepPat (LA0 : list block) (HA : Z -> option Z) : mem -> DS -> list Z -> list block -> list block -> Prop :=
    fun m d ps LA LBL => LA = LA0 /\ librepPx m d ps LA LBL HA.
  Definition MemInvPcx (F : actxP) (d : DS) (s : PState) (m : mem) (c : vmc) (LA : list block) (HA : Z -> option Z) : Prop :=
    MemInvPc (librepPat LA HA) hpP F d s m c.
  Definition MemInvPKcx (F : actxP) (i : N) (pv : Z) (d : DS) (s : PState) (m : mem) (c : vmc) (LA LBL : list block) (HA : Z -> option Z) : Prop :=
    MemInvPKc (librepPat LA HA) hpP F i pv d s m c LA LBL.
  (** the destructor statement in the x form: PRE opened at (LA, HA), POST [kill_postP] over [MemInvPc (librepPat LA HA)] = the
      SAME arena list and header map, some smaller block list *)
  Definition kill_stmtPx (entry : Z) (act : DS -> Monad.M PState (unit * DS)) (pv : Z) (F : actxP) (i : N) (d : DS) : Prop :=
    forall LA HA, kill_stmtP (librepPat LA HA) hpP entry act pv F i d.

  Lemma MemInvPKc_open : forall F i pv d s m c LA LBL,
      MemInvPKc librepP hpP F i pv d s m c LA LBL -> exists HA, MemInvPKc (librepPat LA HA) hpP F i pv d s m c LA LBL.
  Proof.
    intros F i pv d s m c LA LBL (errv & H).
    repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
    lazymatch goal with X : librepP _ _ _ _ _ |- _ => destruct X as [HA HX] end.
    exists HA, errv. repeat (split; [first [assumption| split; [reflexivity| assumption]]|]). assumption.
  Qed.
  Lemma MemInvPc_close : forall F d s m c LA HA, MemInvPc (librepPat LA HA) hpP F d s m c -> MemInvPc librepP hpP F d s m c.
  Proof.
    intros F d s m c LA HA (LA' & LBL & errv & H). exists LA', LBL, errv.
    repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
    lazymatch goal with X : librepPat _ _ _ _ _ _ _ |- _ => destruct X as [_ HX] end.
    repeat (split; [first [assumption| exists HA; assumption]|]). assumption.
  Qed.
  Theorem kill_stmtP_of_x : forall entry act pv F i d, kill_stmtPx entry act pv F i d -> kill_stmtP librepP hpP entry act pv F i d.
  Proof.
    intros entry act pv F i d KX. unfold kill_stmtP. intros until LBL. intros AOK MK DI SPR SP16 Hgp Htp Hra Ha0 Hfc.
    destruct (MemInvPKc_open _ _ _ _ _ _ _ _ _ MK) as [HA MKx].
    eapply implM_mono with (Q := kill_postP (librepPat LA HA) hpP F LA pv c (hclr i d) m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11); [pose proof (KX LA HA) as K; red in K; eapply K; eassumption|].
    intros [u d'] s' ms' P. unfold kill_postP in P |- *.
    destruct P as (t0' & t1' & t2' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & FR' & fc' & m'' & E & FRM & MI & REST).
    exists t0', t1', t2', b0, b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', FR', fc', m''.
    split; [exact E|]. split; [exact FRM|]. split; [eapply MemInvPc_close; exact MI| exact REST].
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** ROUTE X on P (          , LUX_SLOT_TFP_P; LibRepU's twin): the representation at a FIXED header map. A byte filer
      (plain arms 1 and 2 through keep, 27 through mutate) runs at [librepPH HA], where the file law ([lrH_file],
      ArmStmtP.lr_file_stmt) reads the library          before the payload's grant at the SAME header map.
      [arm_stmtP_of_H] lifts such an arm to [librepP] *)
  (* ------------------------------------------------------------------- *)
  Definition librepPH (HA : Z -> option Z) : mem -> DS -> list Z -> list block -> list block -> Prop :=
    fun m d ps LA LBL => librepPx m d ps LA LBL HA.

  Section AtH.
    Variable HA : Z -> option Z.
    #[local] Abbreviation LH := (librepPH HA).
    Theorem lrH_frame : forall m m' d ps LA LBL, LH m d ps LA LBL ->
        (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
        arena_blocks_of d LA -> LH m' d ps LA LBL.
    Proof. intros m m' d ps LA LBL H AG _. exact (lrx_frame m m' d ps LA LBL HA H AG). Qed.
    Theorem lrH_frame_s : forall m m' d ps LA LBL, LH m d ps LA LBL ->
        (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
        arena_blocks_of d LA -> LH m' d ps LA LBL.
    Proof.
      intros m m' d ps LA LBL H AG _. eapply lrx_frame_fine; [exact H|]. intros a Ha. apply AG. eapply lib_fp_sub; [exact H| exact Ha].
    Qed.
    Theorem lrH_vm : forall m d d' ps LA LBL, LH m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
        d_arena d' = d_arena d -> LH m d' ps LA LBL.
    Proof. intros m d d' ps LA LBL H Eh Et Eb _. eapply lrx_vm; eassumption. Qed.
    Theorem lrH_clear : forall m d ps LA LBL i, LH m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
        LH m (hclr i d) (set_nthN i ps 0) LA LBL.
    Proof.
      intros m d ps LA LBL i H NL. rewrite nthN_nth in NL.
      pose proof (lrx_clear m d ps LA LBL HA (N.to_nat i) H NL) as R. rewrite N2Nat.id in R. rewrite set_nthN_set_nth. exact R.
    Qed.
    Theorem lrH_arena : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b ->
        d_t d = d_t b -> d_blocks d = d_blocks b -> LH m b ps LA LBL -> LH m d ps ((p, A, n) :: LA) LBL.
    Proof. intros m d ps LA LBL b p A n Ea Eh Et Eb H. eapply lrx_vm; [apply lrx_arena; exact H| auto| auto| auto]. Qed.
    Theorem lrH_bytes : forall m d ps LA LBL i o bs, LH m d ps LA LBL -> (i < 16)%N ->
        h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
        h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
        /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
    Proof. intros m d ps LA LBL i o bs H. exact (lr_bytes_ok m d ps LA LBL i o bs (ex_intro _ HA H)). Qed.
    Theorem lrH_kinds : forall m d ps LA LBL e, LH m d ps LA LBL -> In e (d_h d) ->
        (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
        /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hpP (h_p e) pv /\ 0 <= pv < 2^64)
        /\ (h_kind e = K_RAW <-> exists bs', h_p e = Some (ZO_raw bs')) /\ (h_kind e = K_ZBUF <-> exists bs', h_p e = Some (ZO_zbuf bs')).
    Proof. intros m d ps LA LBL e H. exact (lr_kinds_ok m d ps LA LBL e (ex_intro _ HA H)). Qed.
    Theorem lrH_zstrm : forall m d ps LA LBL i o, LH m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
        lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
    Proof. intros m d ps LA LBL i o H. exact (lr_zstrm_ok m d ps LA LBL i o (ex_intro _ HA H)). Qed.
    Theorem lrH_empty : forall m d ps LA LBL, LH m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) -> LBL = [] /\ d_blocks d = [].
    Proof. intros m d ps LA LBL H. exact (lr_empty_ok m d ps LA LBL (ex_intro _ HA H)). Qed.
    Theorem lrH_statics : forall m d ps LA LBL, LH m d ps LA LBL -> exists cs, cells_size cs = 88%nat /\ rw_cells psegs m PDSL_STATICS cs.
    Proof. intros m d ps LA LBL H. exact (lr_statics_ok m d ps LA LBL (ex_intro _ HA H)). Qed.
    Theorem lrH_fa_ready : forall m d ps LA LBL, LH m d ps LA LBL -> rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]].
    Proof. intros m d ps LA LBL H. exact (lr_fa_ready_ok m d ps LA LBL (ex_intro _ HA H)). Qed.

    (** THE FILE LAW at a fixed header map: the         's trep at the older arena list bounds the tables' footprint at the
        present one (trep_arena), and there it is ihdr or the older non-scratch arena, which the fresh payload misses *)
    Theorem lrH_file : lr_file_stmt LH.
    Proof.
      unfold lr_file_stmt.
      intros m d ps LA LBL i kind o bs pv H Hi HE HK Hpv BY (p & A & t & Hin & E & R) NW m0 d0 ps0 LA0 LBL0 blk H0 Et0 ELA FR.
      unfold librepPH in *. rewrite !set_nthN_set_nth. rewrite nthN_nth in HE.
      apply (lu_file_bytes m d ps LA LBL HA (N.to_nat i) kind o bs pv (zlength bs) H ltac:(lia) HE HK eq_refl Hpv BY).
      - exists (p, A, t). unfold blk_addr, blk_size. cbn. auto.
      - intros j Hj NE Oj. pose proof (NW (N.of_nat j) ltac:(lia) ltac:(lia)) as X. rewrite !nthN_nth, !Nat2N.id in X. exact (X Oj).
      - intros a Ha Ht. destruct (FR a Ha) as [NS NA]. subst LA.
        pose proof (lux_trep m0 d0 ps0 LA0 LBL0 HA H0) as TR0. pose proof (lux_la3 m0 d0 ps0 LA0 LBL0 HA H0) as L3.
        rewrite Et0 in TR0.
        pose proof (proj2 (trep_arena _ _ _ _ blk TR0 ltac:(lia)) a Ht) as Ht0.
        destruct (trep_fp _ _ _ _ _ TR0 Ht0) as [Hh|Hb]; [apply NS; unfold ihdr_range in Hh; lia| exact (NA Hb)].
    Qed.

    (** the memory relation and the destructors at the fixed map *)
    Lemma MemInvPc_closeH : forall F d s m c, MemInvPc LH hpP F d s m c -> MemInvPc librepP hpP F d s m c.
    Proof.
      intros F d s m c (LA & LBL & errv & H). exists LA, LBL, errv.
      repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
      repeat (split; [first [assumption| exists HA; assumption]|]). assumption.
    Qed.
    Theorem kill_stmtP_H_of_x : forall entry act pv F i d, kill_stmtPx entry act pv F i d -> kill_stmtP LH hpP entry act pv F i d.
    Proof.
      intros entry act pv F i d KX. unfold kill_stmtP. intros until LBL. intros AOK MK DI SPR SP16 Hgp Htp Hra Ha0 Hfc.
      assert (MKx : MemInvPKc (librepPat LA HA) hpP F i pv d s m c LA LBL).
      { destruct MK as (errv & H). exists errv.
        repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
        repeat (split; [first [assumption| split; [reflexivity| assumption]]|]). assumption. }
      eapply implM_mono with (Q := kill_postP (librepPat LA HA) hpP F LA pv c (hclr i d) m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
        [pose proof (KX LA HA) as K; red in K; eapply K; eassumption|].
      intros [u d'] s' ms' P. unfold kill_postP in P |- *.
      destruct P as (t0' & t1' & t2' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & FR' & fc' & m'' & E & FRM & MI & REST).
      exists t0', t1', t2', b0, b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', FR', fc', m''.
      split; [exact E|]. split; [exact FRM|]. split; [| exact REST].
      destruct MI as (LA' & LBL' & errv & H). exists LA', LBL', errv.
      repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
      lazymatch goal with X : librepPat _ _ _ _ _ _ _ |- _ => destruct X as [_ HX] end.
      repeat (split; [assumption|]). assumption.
    Qed.
  End AtH.
  Lemma MemInvPc_openH : forall F d s m c, MemInvPc librepP hpP F d s m c -> exists HA, MemInvPc (librepPH HA) hpP F d s m c.
  Proof.
    intros F d s m c (LA & LBL & errv & H).
    repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
    lazymatch goal with X : librepP _ _ _ _ _ |- _ => destruct X as [HA HX] end.
    exists HA, LA, LBL, errv. repeat (split; [assumption|]). assumption.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** The machine record over the CONCRETE representation: only the walks remain *)
  (* ------------------------------------------------------------------- *)
  (** the fifteen laws packaged *)
  Theorem lib_lawsP_ok : lib_lawsP librepP hpP.
  Proof.
    exact (mkLibLawsP librepP hpP lr_frame_ok lr_frame_s_ok lr_vm_ok lr_clear_ok lr_arena_ok lr_begin_ok lr_empty_ok lr_statics_ok lr_fa_ready_ok
             lr_bytes_ok lr_kinds_ok lr_hp_none_ok lr_hp_some_ok lr_hp_nz_ok lr_zstrm_ok).
  Qed.

  Section Record.
    Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr zt zobj Z.
    Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr zt zobj unit.
    Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr zt zobj unit.
    Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
    Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
    #[local] Abbreviation AST := (@arm_stmtPxB rc zstepD zkill_def zkill_inf zser_def zser_inf librepP hpP).   (* C: the B form *)
    #[local] Abbreviation KST := (@kill_stmtP rc librepP hpP).
    #[local] Abbreviation SST := (@ser_stmtP rc librepP hpP).
    Theorem arm_machP_of :
      (forall k, (k < 28)%N -> k <> 27%N -> AST k) ->
      (forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) -> KST P_DEFLATE_END (zkill_def z ds) pv F i d) ->
      (forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) -> KST P_INFLATE_END (zkill_inf z st) pv F i d) ->
      SST K_DEF (ser_def_streamf zser_def) -> SST K_INF (ser_inf_streamf zser_inf) ->
      SST K_RAW ser_bytes_streamf -> SST K_ZBUF ser_bytes_streamf ->
      (forall m d ps LA LBL i z ds, librepP m d ps LA LBL -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) -> dslp_win13 ds = false) ->   (*            Orig r1: lr_ser_nowin13 (the original has no patch 13) *)
      @arm_machP rc zstepD zkill_def zkill_inf zser_def zser_inf librepP hpP.
    Proof.
      intros S KD KI SD SI SR SZ RF.
      exact (mkArmMachP zstepD zkill_def zkill_inf zser_def zser_inf librepP hpP
               lr_frame_ok lr_frame_s_ok lr_vm_ok lr_clear_ok lr_arena_ok lr_begin_ok lr_empty_ok lr_statics_ok lr_fa_ready_ok lr_bytes_ok lr_kinds_ok
               lr_hp_none_ok lr_hp_some_ok lr_hp_nz_ok lr_zstrm_ok S KD KI SD SI SR SZ RF).
    Qed.

    (** route X on P (          ): an arm proved at every fixed header map is an arm of [librepP] *)
    Theorem arm_stmtP_of_H : forall k, (forall HA, @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf (librepPH HA) hpP k) ->
        @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf librepP hpP k.
    Proof.
      intros k AH. unfold arm_stmtP. intros until m. intros AOK [c MI] SC DI AR NOK NLE NSK NB Egp Etp Es3 FC.
      destruct (MemInvPc_openH _ _ _ _ _ MI) as [HA MIh].
      eapply implM_mono; [eapply (AH HA); try eassumption; exists c; exact MIh|].
      intros [rcv d'] s' ms' P. unfold arm_postP in P |- *.
      (* r2: arm_postP has no s10 binder (Tr2/ArmStmtP: s10 = cfg_len is fixed) *)
      destruct P as (ra' & t0' & t1' & t2' & s0' & s1' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & s2' & s3' & s11' & t3' & t4' & t5' & t6' & FR' & fc' & m' & E & F0 & [c' MI'] & REST).
      exists ra', t0', t1', t2', s0', s1', b0, b1, b2, b3, b4, b5, b6, b7, s2', s3', s11', t3', t4', t5', t6', FR', fc', m'.
      split; [exact E|]. split; [exact F0|]. split; [exists c'; exact (MemInvPc_closeH HA _ _ _ _ _ MI')| exact REST].
    Qed.
    Theorem arm_stmtPx_of_H : forall k, (forall HA, @arm_stmtPx rc zstepD zkill_def zkill_inf zser_def zser_inf (librepPH HA) hpP k) ->
        @arm_stmtPx rc zstepD zkill_def zkill_inf zser_def zser_inf librepP hpP k.
    Proof.
      intros k AH. unfold arm_stmtPx. intros until m. intros AOK [c MI] SC DI AR NOK NLE NSK NB Egp Etp Es3 FC EK.
      destruct (MemInvPc_openH _ _ _ _ _ MI) as [HA MIh].
      eapply implM_mono; [eapply (AH HA); try eassumption; exists c; exact MIh|].
      intros [rcv d'] s' ms' P. unfold arm_postP in P |- *.
      (* r2: arm_postP has no s10 binder (Tr2/ArmStmtP: s10 = cfg_len is fixed) *)
      destruct P as (ra' & t0' & t1' & t2' & s0' & s1' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & s2' & s3' & s11' & t3' & t4' & t5' & t6' & FR' & fc' & m' & E & F0 & [c' MI'] & REST).
      exists ra', t0', t1', t2', s0', s1', b0, b1, b2, b3, b4, b5, b6, b7, s2', s3', s11', t3', t4', t5', t6', FR', fc', m'.
      split; [exact E|]. split; [exact F0|]. split; [exists c'; exact (MemInvPc_closeH HA _ _ _ _ _ MI')| exact REST].
    Qed.
    (** C: the same at the B form (the budget premise passes through, its post rides along) *)
    Theorem arm_stmtPxB_of_H : forall k, (forall HA, @arm_stmtPxB rc zstepD zkill_def zkill_inf zser_def zser_inf (librepPH HA) hpP k) ->
        @arm_stmtPxB rc zstepD zkill_def zkill_inf zser_def zser_inf librepP hpP k.
    Proof.
      intros k AH. unfold arm_stmtPxB. intros until m. intros AOK [c MI] SC DI AR NOK NLE NSK NB Egp Etp Es3 FC EK BP.
      destruct (MemInvPc_openH _ _ _ _ _ MI) as [HA MIh].
      eapply implM_mono; [eapply (AH HA); try eassumption; exists c; exact MIh|].
      intros [rcv d'] s' ms' [P BPO]. split; [| exact BPO]. unfold arm_postP in P |- *.
      (* r2: arm_postP has no s10 binder (Tr2/ArmStmtP: s10 = cfg_len is fixed) *)
      destruct P as (ra' & t0' & t1' & t2' & s0' & s1' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & s2' & s3' & s11' & t3' & t4' & t5' & t6' & FR' & fc' & m' & E & F0 & [c' MI'] & REST).
      exists ra', t0', t1', t2', s0', s1', b0, b1, b2, b3, b4, b5, b6, b7, s2', s3', s11', t3', t4', t5', t6', FR', fc', m'.
      split; [exact E|]. split; [exact F0|]. split; [exists c'; exact (MemInvPc_closeH HA _ _ _ _ _ MI')| exact REST].
    Qed.
  End Record.
  (*           (DU twin): the UBSan-only cursor and header-map law shapes of 11-15 LibRepU (w2                               ),
     text unchanged: named laws over this Section's srep_def / srep_inf (a walk takes them as hypotheses; M2 proves them) *)
  Definition SREP_DEF_CUR : Prop := forall m L HA pv z ds, srep_def m L HA pv z ds -> exists ni ai no ao : word, zs_curw m pv ni ai no ao.
  Definition SREP_INF_CUR : Prop := forall m L HA pv z st, srep_inf m L HA pv z st -> exists ni ai no ao : word, zs_curw m pv ni ai no ao.
  Definition SREP_DEF_CUR_FRAME : Prop := forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, (fp_strm pv a /\ ~ cur_ivl pv a) \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) ->
      (exists ni ai no ao : word, zs_curw m' pv ni ai no ao) -> srep_def m' L HA pv z ds.
  Definition SREP_INF_CUR_FRAME : Prop := forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, (fp_strm pv a /\ ~ cur_ivl pv a) \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) ->
      (exists ni ai no ao : word, zs_curw m' pv ni ai no ao) -> srep_inf m' L HA pv z st.
  Definition SREP_DEF_HA : Prop := forall m L HA HA' pv z ds, srep_def m L HA pv z ds ->
      HA' (ds_gzhead ds) = HA (ds_gzhead ds) -> srep_def m L HA' pv z ds.
  Definition SREP_INF_HA : Prop := forall m L HA HA' pv z st, srep_inf m L HA pv z st ->
      HA' (is_head st) = HA (is_head st) -> srep_inf m L HA' pv z st.
End LibRepP.

(** the projections take everything from the [librepPx] hypothesis: [lux_trep LX] *)
Arguments lux_statics {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_statics40 {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_fa_ready {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_trep {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_slot_rep {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_lbl_rel {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_perm {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_strm_tfp {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_la4 {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_la3 {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_h16 {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_ps16 {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_bytes_tfp {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_slot_tfp {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.
Arguments lux_def_blk {srep_def srep_inf trep tfp m d ps LA LBL HA} LX.   (* Orig r2 (c2) *)

(** route X on P (          ): the [bytes_tfp_new] premise of [lu_replace] / [lu_same] for a stream (or empty) slot content *)
Ltac btn :=
  first [ exact I
        | apply bytes_tfp_new_lib;
          first [ reflexivity | assumption
                | match goal with E : h_p ?e = _ |- lib_payload (h_p ?e) = true => rewrite E; first [reflexivity| assumption] end ]
        | progress subst; btn ].
