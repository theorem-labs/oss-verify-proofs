(*                      (row AU_A20,              ;            's route       ): PROOF of my AU site
   D17b/DUAU/Tr2/Sites/inflate_push_siteA_r2 (edition 2) at the AU arm's instance (                 l.2 / l.52, RA-1
   edition 2): librep := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA, hp := LibRepA.hpA.
   Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflate_push_siteA_r2_proof.
   Route:          's ASan r2 call piece D17b/DUA/Tr2/Sp/A20_topCA.v p20o_callA from inflate's call on (its l.537-795: the
   contract A_infwStmt.inflate_stmtA with its premises from the opened invariant, the call's leaf kept by A_zleafA, the slot
   re-filed by A_refileIPS.refile_infPA_stmt), in the AU site form of          's sites/au/inflateSetDictionary_siteA_r2_proof
   (the scratch payloads, the slot's stream, zi_hook_preA discharged at the call sp = ac_sp F, the post).
   Section hypotheses, at that instance: HCI (as          's), the call's contract INFW and the re-file REFILE_P (as
   A20_topCA; the placed ASan                            proves its ASan twin), and the image tables a call reads through
   their shadow (GS_INF, GS_CK, GS_IT, A20_topCA's).
        the image-free lemmas of the ASan D17b/DUA/Tr2/Sp/A_ipushPA.v the proof uses are restated under their names (that
   text has no AU relabel: it Requires the ASan target_run walk A_tr_20A), over my AU relabel D17b/DUAU/Tr2/ZtLawsPfA;
   rw_cells_C8_eqA as          's (11-15 P_infO_lib.v l.85). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateHead GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef InflateCarReq InflateW0Frame InflateCarTabs InflateTabsCall.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface ABase AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit RtCellsA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU ZtKeepQ.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt A_irwStmt A_infwStmt ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA ZtSyncA ZtLawsPfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP A_ksiteA A_hsiteS A_refileIS A_refileIPS A_zleafA NoteKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import inflate_push_siteA_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Ltac zl := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(* ------------------------------------------------------------------ *)
(** **               's rw_cells_C8_eqA (11-15 P_infO_lib.v l.85) *)
(* ------------------------------------------------------------------ *)
Lemma rw_cells_C8_eqA : forall ps (m : word -> option byte) A (x y : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells ps m A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells ps m A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 y] -> x = y.
Proof.
  intros ps m A x y R1 R2.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes] in H1, H2.
  rewrite !app_nil_r in H1, H2.
  assert (E : Mem.le8 x = Mem.le8 y).
  { apply List.nth_error_ext. intros i. pose proof (Mem.length_le8 x) as Lx. pose proof (Mem.length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite (proj2 (nth_error_None (Mem.le8 x) i)) by lia. rewrite (proj2 (nth_error_None (Mem.le8 y) i)) by lia. reflexivity. }
  rewrite <- (Mem.le_bytes_to_word_le8 x), <- (Mem.le_bytes_to_word_le8 y), E. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(** **      the ASan D17b/DUA/Tr2/Sp/A_ipushPA.v lemmas this proof uses, under their names (l.59-294) *)
(* ------------------------------------------------------------------ *)
Lemma hd_lookup_In20 : forall (l : list (Z * gz_header)) id, In id (map fst l) -> In (id, hd_lookup l id) l.
Proof.
  intros l id H. destruct (ZtLawsPfA.hd_splitA l id (hd_lookup l id) H) as (pre & g0 & post & E & _ & L & _).
  rewrite L, E. apply in_or_app. right. left. reflexivity.
Qed.

Lemma pay_arena_tail20 : forall (LA0 : list ablk3) b4 b3 b2 b1, A_hsiteS.pay_arenaA (LA0 ++ [b4; b3; b2; b1]) = LA0.
Proof.
  intros LA0 b4 b3 b2 b1. unfold A_hsiteS.pay_arenaA. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 4)%nat with (length LA0) by lia.
  rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. apply app_nil_r.
Qed.

Lemma sublA_pre20 {A} : forall (l a l' : list A), ZtLawsPfA.sublA l l' -> ZtLawsPfA.sublA l (a ++ l').
Proof. intros l a l' H. exact (ZtLawsPfA.sublA_app [] a l l' (ZtLawsPfA.sublA_nil_l a) H). Qed.
Lemma sublA_post20 {A} : forall (l l' : list A), ZtLawsPfA.sublA l (l ++ l').
Proof.
  intros l l'. rewrite <- (app_nil_r l) at 1.
  exact (ZtLawsPfA.sublA_app l l [] l' (ZtLawsPfA.sublA_refl l) (ZtLawsPfA.sublA_nil_l l')).
Qed.

Section P20P.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  Lemma blk_slice20 : forall L RNG st (LBx : list ablk3) FK m (b : ablk3) P n,
    AHEAPa L RNG st (map to_ablock LBx ++ FK) m -> In b LBx ->
    ab3_addr b <= P -> P + n <= ab3_addr b + ab3_size b -> A_irwStmt.slice_okIA RNG m P n.
  Proof.
    intros L RNG st LBx FK m [[p A] k] P n HP Hb H1 H2 P' n' Q1 Q2 Q3.
    assert (IN : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A k) (map to_ablock LBx ++ FK))
      by (apply in_or_app; left; exact (in_map to_ablock _ _ Hb)).
    unfold ab3_addr, ab3_size in H1, H2. cbn [fst snd] in H1, H2.
    exact (A_ksiteA.blk_factsK AI L RNG st _ m p A k P' n' HP IN ltac:(lia) ltac:(lia) Q3).
  Qed.

  Lemma blk_apart_split20 : forall L RNG st (LP L1 L2 LS : list ablk3) FK m (b1 b2 : ablk3),
    AHEAPa L RNG st (map to_ablock (LP ++ L1 ++ L2 ++ LS) ++ FK) m -> In b1 L1 -> In b2 L2 ->
    ab3_addr b1 + ab3_size b1 <= ab3_addr b2 \/ ab3_addr b2 + ab3_size b2 <= ab3_addr b1.
  Proof.
    intros L RNG st LP L1 L2 LS FK m b1 b2 HP H1 H2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (NE : to_ablock b1 <> to_ablock b2).
    { intros E. apply NoDup_app_remove_r in ND. rewrite !map_app in ND.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.nodup_app_lA in ND.
      rewrite app_assoc in ND. apply NoDup_app_remove_r in ND.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.nodup_app_disjA _ _ (to_ablock b1) ND);
        [apply in_map; exact H1| rewrite E; apply in_map; exact H2]. }
    assert (I1 : In (to_ablock b1) (map to_ablock (LP ++ L1 ++ L2 ++ LS) ++ FK)).
    { apply in_or_app; left. apply in_map. apply in_or_app; right. apply in_or_app; left. exact H1. }
    assert (I2 : In (to_ablock b2) (map to_ablock (LP ++ L1 ++ L2 ++ LS) ++ FK)).
    { apply in_or_app; left. apply in_map. apply in_or_app; right. apply in_or_app; right. apply in_or_app; left.
      exact H2. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP I1 I2 NE) as D.
    destruct b1 as [[p1 A1] n1], b2 as [[p2 A2] n2]. unfold ab3_addr, ab3_size. cbn in D |- *. lia.
  Qed.
End P20P.

Section P20Q.
  Context {rc : runConstT}.

  Lemma arena_chain_cellA20 : forall m head ar LA b A sz, arena_chain psegs m head ar LA -> In (b, A, sz) LA ->
    exists nx, rw_cells psegs m A [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 sz)].
  Proof.
    intros m head ar. revert head. induction ar as [|[b0 t] ar IH]; intros head [|[[b' A'] sz'] LA] b A sz CH Hin;
      cbn in CH, Hin; try contradiction.
    destruct CH as (Eb & Es & Eh & A0 & T & nx & CELLS & CH'). destruct Hin as [E|Hin].
    - injection E as E1 E2 E3. subst. exists nx. exact CELLS.
    - exact (IH nx LA b A sz CH' Hin).
  Qed.

  Lemma pad0_20 : forall m A nx, rw_cells psegs m A [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 8208)] ->
    bytes_at psegs m (A + 16 - 4) (to_bytes [0; 0; 0; 0]).
  Proof.
    intros m A nx CC.
    pose proof (proj1 (Startup_kit.rw_cells_app psegs m A [C8 (Z_to_bv 64 nx)] [C8 (Z_to_bv 64 8208)]) CC) as [_ CS2].
    change (Z.of_nat (cells_size [C8 (Z_to_bv 64 nx)])) with 8 in CS2.
    pose proof (SysStep.rw_cells_bytes_at _ _ _ _ CS2) as ZB2.
    replace (cells_bytes [C8 (Z_to_bv 64 8208)]) with (to_bytes [16; 32; 0; 0] ++ to_bytes [0; 0; 0; 0]) in ZB2
      by (vm_compute; repeat first [apply bv_eq; vm_compute; reflexivity | f_equal]).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app in ZB2. destruct ZB2 as [_ ZB2].
    replace (A + 8 + Z.of_nat (length (to_bytes [16; 32; 0; 0]))) with (A + 16 - 4) in ZB2 by (cbn; clear; lia).
    exact ZB2.
  Qed.

  Lemma obuf_cells0_of20 : forall m LA HA key o, ZtRepA.obuf_cellsA m LA HA key o -> A_infwStmt.obuf_cells0A m HA key o.
  Proof.
    intros m LA HA key [l|] H; [| exact I]. destruct H as (p & E & _ & R & P0 & P1 & P2 & P3).
    exists p. split; [exact E|]. split; [exact R|]. split; [exact P0|]. split; [exact P1|]. split; [exact P2| exact P3].
  Qed.

  Lemma hrep_of_head20 : forall m LA HA id g, ZtRepA.head_repA m LA HA (id, g) -> A_infwStmt.hrepA m HA id g.
  Proof.
    intros m LA HA id g (I0 & (s & Es & _ & GC) & O1 & O2 & O3).
    split; [exact I0|]. split; [exists s; split; assumption|].
    split; [exact (obuf_cells0_of20 _ _ _ _ _ O1)|].
    split; [exact (obuf_cells0_of20 _ _ _ _ _ O2)| exact (obuf_cells0_of20 _ _ _ _ _ O3)].
  Qed.

  Lemma head_rep_lookup20 : forall m t LA HA id, ZtRepA.trepA m t LA HA -> In id (map fst (zt_heads t)) ->
    ZtRepA.head_repA m LA HA (id, hd_lookup (zt_heads t) id).
  Proof.
    intros m t LA HA id TR Hin. pose proof TR as (_ & _ & FH & _). rewrite Forall_forall in FH.
    apply FH. apply hd_lookup_In20. exact Hin.
  Qed.

  Lemma head_ranges_apart20 : forall m t LA HA id, ZtRepA.trepA m t LA HA -> In id (map fst (zt_heads t)) ->
    ZtRepA.ranges_apartA (ZtRepA.head_rangesA HA (id, hd_lookup (zt_heads t) id)).
  Proof.
    intros m t LA HA id TR Hin. pose proof TR as (_ & _ & _ & _ & _ & RA & _).
    destruct (ZtLawsPfA.hd_splitA (zt_heads t) id (hd_lookup (zt_heads t) id) Hin) as (pre & g0 & post & E & _ & L & _).
    rewrite L. unfold ZtRepA.trep_rangesA in RA. rewrite E, flat_map_app in RA. cbn [flat_map] in RA.
    eapply ZtLawsPfA.apart_sublA; [| exact RA].
    apply sublA_pre20. apply sublA_pre20. apply sublA_pre20. apply sublA_post20.
  Qed.

  Lemma head_ranges_tfp20 : forall t LA HA id r a, In id (map fst (zt_heads t)) ->
    In r (ZtRepA.head_rangesA HA (id, hd_lookup (zt_heads t) id)) -> fst r <= a < fst r + snd r -> ZtRepA.tfpA t LA HA a.
  Proof.
    intros t LA HA id r a Hin Hr Ha. right. exists r. split; [| exact Ha].
    unfold ZtRepA.trep_rangesA. apply in_or_app; right. apply in_or_app; right.
    apply in_flat_map. exists (id, hd_lookup (zt_heads t) id). split; [apply hd_lookup_In20; exact Hin| exact Hr].
  Qed.

  Lemma obuf_range_arena20 : forall m LA HA key o r, ZtRepA.obuf_cellsA m LA HA key o ->
    In r (ZtRepA.obuf_rangeA HA key o) ->
    exists b, In b (A_hsiteS.pay_arenaA LA) /\ ab3_addr b + 16 <= fst r /\ fst r + snd r <= ab3_addr b + ab3_size b
              /\ 0 <= snd r.
  Proof.
    intros m LA HA key [l|] r H Hr; [| destruct Hr].
    destruct H as (p & E & (b & Hb & Eb & Sb) & _). unfold ZtRepA.obuf_rangeA in Hr. rewrite E in Hr.
    destruct Hr as [<-|[]]. exists b. cbn [fst snd]. split; [exact Hb| lia].
  Qed.

  Lemma out_cells20 : forall m A (out : list Z) cap junk, 0 <= zlength out <= cap ->
    rw_cells psegs m A [CB (length out) (to_bytes out); CB (Z.to_nat (cap - zlength out)) junk] ->
    exists jo, rw_cells psegs m A [CB (Z.to_nat cap) jo].
  Proof.
    intros m A out cap junk R H.
    pose proof (rw_cells_merge psegs m A [] [CB (length out) (to_bytes out); CB (Z.to_nat (cap - zlength out)) junk] [] H)
      as X.
    cbn [app cells_size csize] in X. rewrite Nat.add_0_r in X. eexists.
    replace (Z.to_nat cap) with (length out + Z.to_nat (cap - zlength out))%nat; [exact X|].
    unfold zlength in R |- *. lia.
  Qed.

  Lemma head_ranges_arena20 : forall m LA HA id g r, ZtRepA.head_repA m LA HA (id, g) ->
    In r (ZtRepA.head_rangesA HA (id, g)) ->
    exists b, In b (A_hsiteS.pay_arenaA LA) /\ ab3_addr b + 16 <= fst r /\ fst r + snd r <= ab3_addr b + ab3_size b
              /\ 0 <= snd r.
  Proof.
    intros m LA HA id g r (I0 & (s & Es & (b & Hb & Eb & Sb) & _) & O1 & O2 & O3) Hr.
    unfold ZtRepA.head_rangesA in Hr. rewrite Es in Hr.
    apply in_app_or in Hr. destruct Hr as [[<-|[]]|Hr].
    - exists b. cbn [fst snd]. change (Z.of_N SIZEOF_gz_header) with 80 in *. split; [exact Hb| lia].
    - apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_range_arena20 _ _ _ _ _ _ O1 Hr)|].
      apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_range_arena20 _ _ _ _ _ _ O2 Hr)|].
      exact (obuf_range_arena20 _ _ _ _ _ _ O3 Hr).
  Qed.
End P20Q.

Section IPushSiteAProof.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation SDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA.
  #[local] Abbreviation SIA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA.
  #[local] Abbreviation LIB := (librepA SDA SIA ZtRepA.trepA ZtRepA.tfpA).
  (** the zalloc hook's client range (         's) *)
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI.
  (** the calls: inflate() (A_infwStmt) and the slot's re-file after it (A_refileIPS), as A20_topCA *)
  Hypothesis INFW : A_infwStmt.inflate_stmtA AI RESV.
  Hypothesis REFILE_P : A_refileIPS.refile_infPA_stmt SDA SIA ZtRepA.trepA ZtRepA.tfpA hpA AI glob_shzA.
  (** the image tables a call reads through their shadow (A20_topCA's GS_INF / GS_CK / GS_IT) *)
  Hypothesis GS_INF : forall m, glob_shzA m ->
    shz0 psegs m A_infwStmt.INF_LENFIX_A 2048 /\ shz0 psegs m A_infwStmt.INF_DISTFIX_A 128
    /\ shz psegs m A_infwStmt.INF_ORDER_A 38.
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.
  Hypothesis GS_IT : forall m, glob_shzA m ->
    shz psegs m AddrAU.d_inflate_table__lbase 62 /\ shz psegs m AddrAU.d_inflate_table__lext 62
    /\ shz0 psegs m AddrAU.d_inflate_table__dbase 64 /\ shz0 psegs m AddrAU.d_inflate_table__dext 64.

  Theorem inflate_push_siteA_r2_proof : inflate_push_siteA_r2_stmt RESV LIB hpA AI glob_shzA.
  Proof.
    unfold inflate_push_siteA_r2_stmt.
    intros F RNG d s m c LA LBL errv slot hnv z ist inp outp out_cap flush inb
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK SMF0 FP MO DI SLT NTH SCI BYI INB INL SCO OUTR CAPR ZC FLR ANR ARS TR2 TR1 ES1 SZW SWW X1E FRM.
    (* ---- the context, the footprint, the opened invariant ---- *)
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INBF & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB
                       & ATR).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FFK & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    destruct LR as (HA & LX).
    pose proof LX as ((STA & FRA) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    unfold ZIF_TICKS_A_r2 in ANR.
    assert (SPR : 0 <= ac_sp F < 2^64) by (unfold ARM_STACK_A in LOS; lia).
    assert (USP : bv_unsigned (wz (ac_sp F)) = ac_sp F) by (rewrite (MState.unsigned_lit (ac_sp F)) by lia; reflexivity).
    pose proof RT as (SHB0 & UAR0 & _).
    (* ---- the scratch: sc_in = A1 + 16 (8208-byte block), sc_out = A2 + 16 (16400-byte block) ---- *)
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                       & C1 & C2 & C3 & C4 & J1 & J2 & J3).
    remember [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] as TL eqn:ETL.
    assert (HiT : In (p1, A1, 8208) TL) by (rewrite ETL; right; right; right; left; reflexivity).
    assert (HoT : In (p2, A2, 16400) TL) by (rewrite ETL; right; right; left; reflexivity).
    assert (HiL : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; exact HiT).
    assert (HoL : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; exact HoT).
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP HiL) as (BKi & _ & BTi).
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP HoL) as (BKo & _ & BTo).
    unfold ab3_addr, ab3_size in BKi, BTi, BKo, BTo. cbn [fst snd] in BKi, BTi, BKo, BTo.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKi, BKo.
    assert (BKi0 : AddrAU.img_hi <= A1) by (clear - BKi; lia).
    assert (BKo0 : AddrAU.img_hi <= A2) by (clear - BKo; lia).
    assert (INR : 0 <= inp <= 2^64) by (destruct BYI as (D0 & D1 & _); lia).
    assert (EIN : inp = A1 + 16).
    { pose proof (rw_cells_C8_eqA _ _ _ _ _ SCI C1) as E. apply (f_equal bv_unsigned) in E.
      rewrite (MState.unsigned_lit (A1 + 16)) in E by (clear - BKi0 BTi AL AH; lia).
      rewrite Z_to_bv_unsigned in E. unfold bv_wrap, bv_modulus in E. change (2 ^ Z.of_N 64) with (2^64) in E.
      destruct (Z.eq_dec inp (2^64)) as [Eq|Ne].
      - subst inp. rewrite Z_mod_same_full in E. clear - E BKi0. lia.
      - rewrite Z.mod_small in E by lia. exact E. }
    assert (EOUT : outp = A2 + 16).
    { pose proof (rw_cells_C8_eqA _ _ _ _ _ SCO C2) as E. apply (f_equal bv_unsigned) in E.
      rewrite (MState.unsigned_lit (A2 + 16)) in E by (clear - BKo0 BTo AL AH; lia).
      rewrite (MState.unsigned_lit outp) in E by lia. exact E. }
    subst inp outp. clear SCI SCO.
    (* ---- the slot's stream ---- *)
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    remember (nthN slot (pws c) 0) as pv eqn:PWS.
    assert (NTHi : nth (N.to_nat slot) (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
      by (rewrite <- nthN_nth; exact NTH).
    assert (PWSi : nth (N.to_nat slot) (pws c) 0 = pv) by (rewrite <- nthN_nth; exact (eq_sym PWS)).
    pose proof (SLOTS (N.to_nat slot) SLT') as SL. rewrite NTHi, PWSi in SL.
    unfold slot_repA in SL. cbn [h_kind h_p h_n] in SL. destruct SL as (_ & PVP & ILA & SRI).
    destruct ILA as (sblk & INsblk & Epv & Hssz).
    assert (HsL : In sblk (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. apply In_lib_arenaA. apply LibRepAP.pay_arenaA_sub. exact INsblk. }
    assert (Hsb0 : In sblk LA0) by (rewrite ELA, ETL, pay_arena_tail20 in INsblk; exact INsblk).
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP HsL) as (BKs & _ & BTs).
    pose proof SRI as (st0 & SEQ0 & S0 & W0 & h0 & ZS0 & _).
    destruct ZS0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV8 & _).
    destruct sblk as [[psb Asb] ksb]. unfold ab3_addr, ab3_size in Epv, Hssz, BKs, BTs. cbn [fst snd] in Epv, Hssz, BKs, BTs.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKs.
    assert (BKs0 : AddrAU.img_hi <= Asb) by (clear - BKs; lia).
    (* ---- the table invariant: the head id, the carrier ---- *)
    pose proof ZTI as (HF4 & IBI4 & DG4 & IH4 & IV4 & FT4 & XL4 & RD4 & RI4 & WB4).
    assert (INE : In (nth (N.to_nat slot) (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite (vw_h_len _ WF); exact SLT').
    assert (HIN : is_head ist <> 0 -> In (is_head ist) (map fst (zt_heads (d_t d)))).
    { intros HN. destruct (IH4 _ z ist INE ltac:(rewrite NTHi; reflexivity)) as [X0|X0]; [contradiction| exact X0]. }
    assert (CARS0 : LibRepA.CARS ist) by exact (RI4 _ z ist INE ltac:(rewrite NTHi; reflexivity)).
    pose proof (LibRepA.cars_car _ CARS0) as CAR0.
    assert (HPP : exists hpp, A_infwStmt.head_atA HA ist hpp /\ (hpp <> 0 -> is_head ist <> 0)).
    { destruct (Z.eq_dec (is_head ist) 0) as [H0|HN].
      - exists 0. unfold A_infwStmt.head_atA. rewrite H0. cbn. split; [reflexivity| intros X0; exfalso; apply X0; reflexivity].
      - destruct (head_rep_lookup20 m (d_t d) LA HA (is_head ist) TR (HIN HN)) as (_ & (s0' & Es0 & _ & GC) & _).
        exists s0'. unfold A_infwStmt.head_atA. rewrite (proj2 (Z.eqb_neq _ _) HN). split; [exact Es0| intros _; exact HN]. }
    destruct HPP as (hpp & HAT & HPN).
    (* ---- the heap's list in the shapes blk_apart_split20 reads ---- *)
    assert (HPa : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA0 ++ TL ++ LBL) ++ ac_fk F) m).
    { pose proof HP as X0. unfold LBa in X0. rewrite ELA, <- app_assoc in X0. exact X0. }
    assert (HPb : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock ((ac_lb F ++ LA0) ++ TL ++ LBL ++ []) ++ ac_fk F) m).
    { rewrite app_nil_r, <- app_assoc. exact HPa. }
    assert (HPc : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA0 ++ (TL ++ LBL) ++ []) ++ ac_fk F) m).
    { rewrite app_nil_r. exact HPa. }
    pose proof (blk_apart_split20 AI _ _ _ _ _ _ _ _ _ _ _ HPa Hsb0 HiT) as DSI.
    pose proof (blk_apart_split20 AI _ _ _ _ _ _ _ _ _ _ _ HPa Hsb0 HoT) as DSO.
    unfold ab3_addr, ab3_size in DSI, DSO. cbn [fst snd] in DSI, DSO.
    assert (DIO : A1 + 8208 <= A2 \/ A2 + 16400 <= A1).
    { assert (NE : to_ablock (p1, A1, 8208) <> to_ablock (p2, A2, 16400)) by (intros E; injection E; clear; lia).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ HiL) (In_LBa_l _ _ _ _ HoL) NE) as D.
      cbn in D. clear - D. lia. }
    (* a stream block (in LBL) lies apart from the scratch blocks and the payload arena *)
    assert (DBT : forall b blk, bmapA (d_blocks d) LBL b = Some blk -> forall x, In x TL ->
                  ab3_addr x + ab3_size x <= ab3_addr blk \/ ab3_addr blk + ab3_size blk <= ab3_addr x).
    { intros b blk E x Hx. exact (blk_apart_split20 AI _ _ _ _ _ _ _ _ _ _ _ HPb Hx (LibRepAP.bmapA_In _ _ _ _ E)). }
    assert (DBA : forall b blk, bmapA (d_blocks d) LBL b = Some blk -> forall x, In x LA0 ->
                  ab3_addr x + ab3_size x <= ab3_addr blk \/ ab3_addr blk + ab3_size blk <= ab3_addr x).
    { intros b blk E x Hx. exact (blk_apart_split20 AI _ _ _ _ _ _ _ _ _ _ _ HPc Hx
                                    (in_or_app _ _ _ (or_intror (LibRepAP.bmapA_In _ _ _ _ E)))). }
    assert (BLB : forall b blk, bmapA (d_blocks d) LBL b = Some blk ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (ab3_addr blk) (ab3_addr blk + ab3_size blk)
                  /\ 1 <= ab3_size blk /\ ab3_addr blk + ab3_size blk <= ATOP).
    { intros b blk E. apply (blkA_range AI _ _ _ F LA LBL m _ HP).
      apply in_or_app; right; apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ E). }
    (* ---- the output's cells: out_cap bytes of sc_out's payload ---- *)
    pose proof (rw_cells_split_CB psegs m (A2 + 16) [] 16384 j2 [] [Z.to_nat out_cap; Z.to_nat (16384 - out_cap)] J2
                  ltac:(cbn [sum_nat]; rewrite Nat.add_0_r, <- Z2Nat.inj_add by lia;
                        replace (out_cap + (16384 - out_cap)) with 16384 by lia; reflexivity)) as JO.
    cbn [mk_CB_cells app] in JO.
    change (rw_cells psegs m (A2 + 16)
              ([CB (Z.to_nat out_cap) (firstn (Z.to_nat out_cap) j2)]
               ++ [CB (Z.to_nat (16384 - out_cap)) (firstn (Z.to_nat (16384 - out_cap)) (skipn (Z.to_nat out_cap) j2))]))
      in JO.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app in JO. destruct JO as [JO1 _].
    (* ---- the input's pad: the arena chain's size cell of sc_in's block ---- *)
    destruct (arena_chain_cellA20 m _ _ LA p1 A1 8208 CH ltac:(rewrite ELA; apply in_or_app; right; exact HiT))
      as (nx & CCH).
    pose proof (pad0_20 m A1 nx CCH) as PAD.
    (* ==== inflate(s, flush) (A_infwStmt.inflate_stmtA) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { (* the call's LEAF is kept (A_zleafA), for CARq / CARw across inflate() *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zleafA.implMDA_leaves.
      eapply (INFW (ac_L F) RNG d s (ac_lb F ++ LA) LBL (ac_fk F) HA m)
        with (lo := ac_lo F) (pv := pv) (inp := A1 + 16) (outp := A2 + 16) (out_cap := out_cap) (hp := hpp) (inb := inb)
             (z := z) (ist := ist) (hd := hd_lookup (zt_heads (d_t d)) (is_head ist))
             (junk := firstn (Z.to_nat out_cap) j2).
      all: try rewrite USP.
      - unfold A_irwStmt.zi_hook_preA. rewrite USP.
        repeat match goal with |- _ /\ _ => split end;
          lazymatch goal with
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ _ => rewrite <- app_assoc; exact HP
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok _ _ => exact ARS
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA _ => exact HCI
          | |- LibRepA.lbl_relA _ _ => exact LRL
          | |- aef_cells _ _ _ _ _ => exact AEF
          | |- 0 <= d_sched32 _ => exact (proj1 (vw_sched32 _ WF))
          | |- d_sched32 _ < _ => exact (proj2 (vw_sched32 _ WF))
          | |- 0 <= d_alloc_n _ => pose proof (vw_alloc_n _ WF); lia
          | |- d_alloc_n _ + 1 < _ => clear - ANR; lia
          | |- Forall _ (d_cfg _) => exact (vw_cfg _ WF)
          | |- ids_ok _ _ => exact (di_ids _ DI)
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv _ _ => exact MI
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RT
          | |- stk _ _ _ _ => exact STK
          | |- ATOP + 4096 <= _ => exact ALO
          | |- HIGHMEM_LO <= _ => unfold HIGHMEM_LO; clear - ALO AL; lia
          | |- _ + A_infwStmt.INFW_STACK_A <= _ =>
              unfold ARM_STACK_A, A_infwStmt.INFW_STACK_A in *; clear - LOS; lia
          | |- _ <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top _ => exact STOP
          | |- _ mod 16 = 0 => clear - A32; Z.div_mod_to_equations; lia
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 _ _ _ _ => exact SZW
          | |- _ = Z_to_bv 64 RATP_A => reflexivity
          | |- bv_unsigned _ mod 2 = 0 => exact X1E
          | |- frm0 _ => exact FRM
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng _ _ _ => first [exact FSTK| exact FSTKS| exact FIMG| exact FIMGS]
          | |- ?g => idtac "UNM" g; fail "UNMATCHED"
          end.
      - clear - SPAB AB47. lia.
      - exact TR2.
      - exact TR1.
      - exact UAR0.
      - exact SHB0.
      - rewrite <- app_assoc. exact (NoteKitA.sm_free_LBa F LA LBL 0 SMF0).
      - exact FFK.
      - exact FAKE.
      - exact SRI.
      - exact PV8.
      - exists (psb, Asb, ksb). split; [rewrite <- app_assoc; exact HsL|].
        unfold ab3_addr, ab3_size; cbn [fst snd]; clear - Epv Hssz; lia.
      - (* the stream lies below the arm's stack *)
        unfold A_irwStmt.zi_apartA, A_irwStmt.strm_ivlsIA. constructor.
        + right. cbn [fst snd]. clear - Epv Hssz BTs ALO. lia.
        + unfold A_irwStmt.blk_ivlsIA. apply Forall_forall. intros iv Hiv. apply in_flat_map in Hiv.
          destruct Hiv as (b & _ & Hb). destruct (bmapA (d_blocks d) LBL b) as [blk|] eqn:E; [| destruct Hb].
          destruct Hb as [<-|[]]. right. cbn [fst snd]. destruct (BLB b blk E) as (_ & _ & X0).
          clear - X0 ALO. lia.
      - (* the stream's footprint: its z_stream and its blocks, slices of live heap blocks *)
        split.
        + exact (blk_slice20 AI _ _ _ _ _ m (psb, Asb, ksb) pv 112 HP HsL
                   ltac:(unfold ab3_addr; cbn [fst snd]; clear - Epv; lia)
                   ltac:(unfold ab3_addr, ab3_size; cbn [fst snd]; clear - Epv Hssz; lia)).
        + intros b blk _ E. exact (blk_slice20 AI _ _ _ _ _ m blk (ab3_addr blk) (ab3_size blk) HP
                                     (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror (LibRepAP.bmapA_In _ _ _ _ E)))))
                                     (Z.le_refl _) (Z.le_refl _)).
      - exact CAR0.
      - exact ZC.
      (* the input, with its pad *)
      - exact BYI.
      - exact INB.
      - zl. clear - INL. lia.
      - exact PAD.
      - clear - BKi0. lia.
      - unfold amem_rng, HIGHMEM_LO, SHB. zl. clear - BKi BTi AH INL. lia.
      - exists (p1, A1, 8208). split; [rewrite <- app_assoc; exact HiL| unfold ab3_addr, ab3_size; cbn [fst snd]; zl; lia].
      - left. zl. clear - BTi ALO INL. lia.
      - exact (blk_slice20 AI _ _ _ _ _ m (p1, A1, 8208) (A1 + 16 - 4) (zlength inb + 4) HP HiL
                 ltac:(unfold ab3_addr; cbn [fst snd]; clear; lia)
                 ltac:(unfold ab3_addr, ab3_size; cbn [fst snd]; clear - INL; zl; lia)).
      - intros a Ha. split.
        + unfold LibRepA.fp_strmA. zl. clear - Ha DSI Epv Hssz INL. lia.
        + intros (b & blk & Hb & E & R). destruct (DBT b blk E (p1, A1, 8208) HiT) as [X0|X0];
            unfold ab3_addr, ab3_size in X0, R; cbn [fst snd] in X0; clear - X0 R Ha INL; zl; lia.
      (* the output: out_cap bytes of sc_out's payload *)
      - exact JO1.
      - clear - CAPR. lia.
      - clear - BKo0. lia.
      - clear - BKo0. lia.
      - left. clear - BTo ALO CAPR. lia.
      - destruct (A_ksiteA.blk_factsK AI _ _ _ _ m p2 A2 16400 (A2 + 16) 16384 HP (In_LBa_l _ _ _ _ HoL)
                    ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & RDO & _).
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RDO| lia| lia].
      - unfold amem_rng, HIGHMEM_LO, SHB. clear - BKo BTo AH CAPR. lia.
      - intros _. split; [unfold amem_rng, HIGHMEM_LO, SHB; clear - BKo BTo AH CAPR; lia|]. split.
        + exists (p2, A2, 16400). split; [rewrite <- app_assoc; exact HoL| unfold ab3_addr, ab3_size; cbn [fst snd]; lia].
        + exact (blk_slice20 AI _ _ _ _ _ m (p2, A2, 16400) (A2 + 16) out_cap HP HoL
                   ltac:(unfold ab3_addr; cbn; lia) ltac:(unfold ab3_addr, ab3_size; cbn; lia)).
      - intros a Ha. split; [| split; [| split; [| split]]].
        + unfold LibRepA.fp_strmA. clear - Ha DSO Epv Hssz CAPR. lia.
        + intros (b & blk & Hb & E & R). destruct (DBT b blk E (p2, A2, 16400) HoT) as [X0|X0];
            unfold ab3_addr, ab3_size in X0, R; cbn [fst snd] in X0; clear - X0 R Ha CAPR; lia.
        + zl. clear - Ha DIO INL CAPR. lia.
        + intros HN (r & Hr & Ra).
          destruct (head_ranges_arena20 _ _ _ _ _ _ (head_rep_lookup20 m (d_t d) LA HA (is_head ist) TR (HIN (HPN HN))) Hr)
            as (b & Hb & B1 & B2 & B3).
          rewrite ELA, ETL, pay_arena_tail20 in Hb.
          destruct (blk_apart_split20 AI _ _ _ _ _ _ _ _ _ _ _ HPa Hb HoT) as [X0|X0];
            destruct b as [[pb Ab] kb]; unfold ab3_addr, ab3_size in X0, B1, B2; cbn [fst snd] in X0, B1, B2;
            clear - X0 B1 B2 Ra Ha CAPR; lia.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK. clear - Ha BKo0. lia.
      - intros _. split; [| split].
        + clear - DSO Epv Hssz BKo0. lia.
        + zl. clear - DIO INL BKo0. lia.
        + intros (b & blk & _ & E & R). destruct (DBT b blk E (p2, A2, 16400) HoT) as [X0|X0];
            unfold ab3_addr, ab3_size in X0, R; cbn [fst snd] in X0; lia.
      - exact FLR.
      (* the header record the state names *)
      - exact HAT.
      - intros HN. exact (hrep_of_head20 _ _ _ _ _ (head_rep_lookup20 m (d_t d) LA HA (is_head ist) TR (HIN (HPN HN)))).
      - intros HN. exact (FT4 _ z ist INE ltac:(rewrite NTHi; reflexivity) HN).
      - intros HN r Hr.
        destruct (head_ranges_arena20 _ _ _ _ _ _ (head_rep_lookup20 m (d_t d) LA HA (is_head ist) TR (HIN HN)) Hr)
          as (b & Hb & B1 & B2 & B3).
        assert (HbL : In b (ac_lb F ++ LA ++ LBL))
          by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; apply LibRepAP.pay_arenaA_sub; exact Hb).
        pose proof (blkA_range AI _ _ _ F LA LBL m _ HP HbL) as (BKb & _ & BTb).
        destruct b as [[pb Ab] kb]. unfold ab3_addr, ab3_size in B1, B2, BKb, BTb. cbn [fst snd] in B1, B2, BKb, BTb.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKb.
        split; [exists (pb, Ab, kb); split; [rewrite <- app_assoc; exact HbL| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]|].
        split; [unfold amem_rng, HIGHMEM_LO, SHB; clear - BKb BTb B1 B2 B3 AH; lia|].
        split; [clear - BKb B1; lia|].
        split; [left; clear - BTb B2 ALO; lia|].
        exact (blk_slice20 AI _ _ _ _ _ m (pb, Ab, kb) (fst r) (snd r) HP HbL
                 ltac:(unfold ab3_addr; cbn; lia) ltac:(unfold ab3_addr, ab3_size; cbn; lia)).
      - intros HN. exact (head_ranges_apart20 m (d_t d) LA HA (is_head ist) TR (HIN HN)).
      - intros HN a (r & Hr & Ra).
        destruct (head_ranges_arena20 _ _ _ _ _ _ (head_rep_lookup20 m (d_t d) LA HA (is_head ist) TR (HIN HN)) Hr)
          as (b & Hb & B1 & B2 & B3).
        rewrite ELA, ETL, pay_arena_tail20 in Hb.
        split; [| split].
        + intros Fs. apply (SAP (N.to_nat slot) a SLT' ltac:(rewrite NTHi; reflexivity) ltac:(rewrite PWSi; exact Fs)).
          exact (head_ranges_tfp20 (d_t d) LA HA (is_head ist) r a (HIN HN) Hr Ra).
        + intros (b' & blk & Hb' & E & R). destruct (DBA b' blk E b Hb) as [X0|X0];
            destruct b as [[pb Ab] kb]; unfold ab3_addr, ab3_size in X0, B1, B2, R; cbn [fst snd] in X0, B1, B2;
            clear - X0 B1 B2 R Ra; lia.
        + intros Hin. destruct (blk_apart_split20 AI _ _ _ _ _ _ _ _ _ _ _ HPa Hb HiT) as [X0|X0];
            destruct b as [[pb Ab] kb]; unfold ab3_addr, ab3_size in X0, B1, B2; cbn [fst snd] in X0, B1, B2;
            clear - X0 B1 B2 Ra Hin INL; zl; lia.
      (* the tables *)
      - exact (proj1 (GS_INF m GS)).
      - exact (proj1 (proj2 (GS_INF m GS))).
      - exact (proj2 (proj2 (GS_INF m GS))).
      - exact (GS_CK m GS).
      - exact (proj1 (GS_IT m GS)).
      - exact (proj1 (proj2 (GS_IT m GS))).
      - exact (proj1 (proj2 (proj2 (GS_IT m GS)))).
      - exact (proj2 (proj2 (proj2 (GS_IT m GS)))). }
    (* ==== back from inflate: the post ==== *)
    intros [[[st' zr] hd'] d'] s' RNG' ms' [PO LEAF20]. cbv beta. cbn [fst snd].
    assert (CQW' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq st'
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARw st').
    { destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zleafA.zliftD_leafA _ _ _ _ _ _ _ _ _ LEAF20) as (g20 & EZL20).
      cbv beta in EZL20. cbn [fst] in EZL20.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtKeepQ.ihm_carq _ _ _ _ _ _ _ _ _ _ _ _ EZL20 (LibRepA.cars_carq _ CARS0))
             | (* as A20_topCA (       r3): W0 is CARw's third conjunct; ZtKeepQ.ihm_carw takes CARt s', from
                  InflateTabsCall.inflate_hm_tabs over TABS at the call (InflateCarTabs.carw_tabs / cart_tabs) *)
               exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtKeepQ.ihm_carw _ _ _ _ _ _ _ _ _ _ _ _ EZL20
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateW0Frame.w0_inflate_car _ _ _ _ _ _ _ _ _ _ _
                           EZL20 eq_refl (LibRepA.cars_car _ CARS0) (proj1 (proj2 (proj2 (LibRepA.cars_carw _ CARS0)))))
                        (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarTabs.cart_tabs _)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateTabsCall.inflate_hm_tabs _ _ _ _ _ _ _ _ _ _ _
                              EZL20 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarTabs.carw_tabs _
                                       (LibRepA.cars_carw _ CARS0))))
                        (LibRepA.cars_carw _ CARS0))]. }
    destruct PO as (FPLE' & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & nb & NL
                    & EMS & FC' & ED' & AN' & NBF & NBND & LNB & HP' & SO' & AEF' & MI' & RT' & ST' & SZ' & FRR & RCR
                    & PERM' & SR' & CUR' & OUT' & ZCR & ZOR & OUTB & HREP' & CAR' & HID' & SB').
    rewrite USP in ST', SZ', FRR.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le (ac_L F) _ _ FPLE') as FPK.
    (* ==== the slot re-filed (A_refileIPS (P)) ==== *)
    pose proof OUT' as (junk' & OUTc).
    destruct (REFILE_P F RNG RNG' d d' s s' m m' c LA LBL NL errv HA slot z (zr_strm zr) ist st'
                (hd_lookup (zt_heads (d_t d)) (is_head ist)) hd' hnv pv (ac_sp F) (A2 + 16) out_cap hpp nb
                AOK MO LX DI SLT NTH (eq_sym PWS) C2 OUTR CAPR HAT eq_refl
                ltac:(unfold ARM_STACK_A in LOS; clear - LOS; lia) ltac:(lia) FPK
                ltac:(intros a Ha AC NX; apply FRR; [exact Ha| unfold LBa in AC; rewrite <- app_assoc; exact AC| exact NX])
                ED' AN' ltac:(clear - AN' ANR; lia) NBF NBND LNB
                (out_cells20 m' (A2 + 16) (zr_output zr) out_cap junk' ltac:(zl; split; [lia| exact ZOR]) OUTc)
                ltac:(unfold LBa; rewrite <- app_assoc in HP'; exact HP') SO' AEF' MI' RT' ST' SR' PERM'
                (conj CAR' CQW') HID' ltac:(intros HN; split; [exact (HREP' HN)| exact SB']))
      as (MO5 & PR5 & DI5 & LX5).
    (* the sc_out cell at m' (MO5's scratch layer, the same block) *)
    assert (SCO' : rw_cells psegs m' AddrAU.d_sc_out [C8 (wz (A2 + 16))]).
    { pose proof MO5 as (_ & _ & _ & _ & SCR5 & _).
      destruct SCR5 as (_ & _ & _ & _ & LA0' & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & k1 & k2 & k3 & ELA' & _ & CO5 & _).
      assert (EB2 : B2 = A2).
      { rewrite ELA, ETL in ELA'. clear - ELA'. apply (f_equal (@rev ablk3)) in ELA'. rewrite !rev_app_distr in ELA'.
        cbn [rev app] in ELA'. injection ELA'. intros. lia. }
      subst B2. exact CO5. }
    (* ==== the post ==== *)
    subst pv.
    split; [exact FPK|].
    unfold ipushA_postA. cbv beta iota zeta.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m', nb, junk'.
    split; [exact EMS|]. split; [exact FC'|]. split; [exact RCR|].
    split; [exact ED'|]. split; [unfold ZIF_TICKS_A_r2; clear - AN'; lia|].
    split; [exact NBF|]. split; [exact NBND|].
    split; [apply (proj2 (MemInvAc_iff LIB hpA AI glob_shzA F RNG' _ s' m' c)); exists LA, (NL ++ LBL), errv; exact MO5|].
    split; [exact PR5|]. split; [exact SCO'|].
    split; [exact ZCR|]. split; [exact ZOR|]. split; [exact OUTB|].
    split; [exact CUR'| exact OUTc].
  Qed.
End IPushSiteAProof.
