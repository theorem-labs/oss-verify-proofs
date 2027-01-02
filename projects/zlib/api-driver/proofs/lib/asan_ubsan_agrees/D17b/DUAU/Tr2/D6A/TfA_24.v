From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout TreeMem BitsLib BuildTreeLib TreesRod BitsModel BitsModel2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel
  CompressModel TreesTab RefFlushBlk9 RefFlushBlk11.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefSendTree4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrInitApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrStoredApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_26. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_1w. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_13. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_14. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_15. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_17. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_18. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_19. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_20. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_21. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_22. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_23.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TrStored6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_5.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

Section Asm.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variable CI : list (Z * Z).
Hypothesis HFH : FrameHeapA.aheap_frame_a AHEAPa CI.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Variables (RNG : footprint) (L : ABase.alayout) (LB : list ABase.ablock) (st : AsanCtrl.astate).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 128).
Local Abbreviation TM := (p_strm p + 88).

Hypothesis HH : TFHa F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB.
Local Abbreviation FI := (TfA_1.FI F mem0 mem S p PBL sp L LB).
Local Abbreviation FIW := (TfA_1w.FIW F mem0 mem S p PBL sp L LB).
Local Abbreviation fiw_fi := (TfA_1w.fiw_fi F mem0 mem S p PBL sp L LB).
Local Abbreviation KR := (TfA_3.KR S sp bufp len last).
Local Abbreviation KRW := (TfA_16.KRW S sp last).
Local Abbreviation LPC := (TfA_16.LPC last).
Local Abbreviation AH := (AHEAPa L RNG st LB).

Hypothesis HSM : stack_malloc_run6aPFk AHEAPa 1.
Hypothesis HFR : fake_release_a AHEAPa.
Hypothesis HAM : asan_memset_run6aFk.
Hypothesis HAC : asan_memcpy_run6aFk.
Hypothesis HBT : build_tree_run6aF AHEAPa GenBitlenModel.bt_safe.
Hypothesis HCB : compress_block_run6aF.
Hypothesis HST : send_tree_run6aF.
Hypothesis HIB : init_block_run6aF.
Hypothesis HTSB : tr_stored_block_run6aF.

(* the callees from the frame (TfA_2) *)
Local Abbreviation call_ibA := (TfA_2.call_ibA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH HAM HIB).
Local Abbreviation call_stA := (TfA_2.call_stA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH HST).
Local Abbreviation call_cbA := (TfA_2.call_cbA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH HCB).
Local Abbreviation call_tsbA := (TfA_2.call_tsbA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH HAC HTSB).
Local Abbreviation call_btA :=
  (TfA_2.call_btA AHEAPa F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH HSM HFR HAM HBT).

Local Abbreviation ibgA := (TfA_16.ibgA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation ltA := (TfA_16.ltA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation d1A := (TfA_19.d1A F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation d2A := (TfA_19.d2A F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation d3A := (TfA_20.d3A F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation d4A := (TfA_20.d4A F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation lloopA := (TfA_21.lloopA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation t1A := (TfA_22.t1A F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation t2A := (TfA_22.t2A F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation t3A := (TfA_22.t3A F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation fiw_ahA := (TfA_23.fiw_ahA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH).
Local Abbreviation fiw_tmA := (TfA_23.fiw_tmA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation MIDCLOB := TfA_23.MIDCLOB.

Local Ltac frw a Hr := rewrite (a _) by (eapply reg_in_sub; [|exact Hr]; reflexivity).

(* the both image (row 40, way (A)): the two lemmas of the arm that hold a store into the frame (d3A, d4A)
   give FIS; a FIS step keeps the heap predicate and strm->data_type's cell as a FIW step does (TfA_23's fiw_ahA /
   fiw_tmA): its one more range is a slot of the function's own frame, a client range of the real stack *)
Local Abbreviation FIS := (TfA_20.FIS F mem0 mem S p PBL sp L LB).

Lemma fis_ahA : forall a m1 m1' m m' X', FIS a m1 m1' m m' X' -> SP <= a -> a + 8 <= sp -> AH m -> AH m'.
Proof using HFH HH.
  intros a m1 m1' m m' X' (_ & _ & _ & HA & HG) Ha1 Ha2 HAH.
  pose proof (TfA_1.tf_sp_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & SH2).
  pose proof (tfa_sp1 HH) as SP1. unfold TFB_FRAME6a, BT_FRAME6a in SP1.
  apply (BtA_26.heap_keep AHEAPa CI HFH L RNG st LB m m' _ HAH HA HG).
  intros r Hr. apply in_app_or in Hr. destruct Hr as [Hr|[<-|[]]].
  - exact (TfA_1w.g2_client F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH CI r Hr).
  - cbn [fst snd]. apply (BtA_26.acr_stack CI LB); lia.
Qed.

Lemma fis_tmA : forall a m1 m1' m m' X' v, FIS a m1 m1' m m' X' -> SP <= a -> a + 8 <= sp ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m TM 4 v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' TM 4 v.
Proof using HH.
  intros a m1 m1' m m' X' v (_ & _ & _ & HA & _) Ha1 Ha2 Hc.
  pose proof (TfA_1.tf_ranges _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & T1 & T2 & T3 & _).
  unfold TFB_FRAME6a, BT_FRAME6a in T3.
  pose proof (tfa_strm HH) as (_ & T0 & T0' & _).
  apply (cell_agree_out s6a_segs _ m m' _ 4 v HA); [| lia | cbn; lia | exact Hc].
  intros x Hx Hin. unfold TfA_1w.G2 in Hin. cbn [app in_franges] in Hin. cbn in Hx. unfold dsl_SIZE in *. lia.
Qed.

(* the model: send_tree keeps BINV under send_tree_safe, the bl_order loop keeps BINV and the trees *)
Lemma stl_BINVA : forall f s t mc n pl c k mx mn, (mn = 3 \/ mn = 4) -> BINV PBL s ->
  send_tree_ok PBL f s t mc n pl c k mx mn -> BINV PBL (send_tree_loop f s t mc n pl c k mx mn).
Proof using .
  induction f as [|f IH]; intros s t mc n pl c k mx mn Hmn HB Hok; [exact HB|].
  rewrite send_loop_S by lia. cbn [send_tree_ok] in Hok.
  destruct (n <=? mc); [|exact HB]. cbv zeta in Hok |- *.
  destruct ((k + 1 <? mx) && (c =? Len s t (n + 1))); [apply IH; assumption|].
  destruct (tree_counts c (Len s t (n + 1))) as [mx' mn'] eqn:E.
  destruct Hok as [Hs Hok']. apply IH; [| apply sbs_BINV; assumption | exact Hok'].
  unfold tree_counts in E. destruct (Z.eqb _ 0); [injection E; intros; lia|].
  destruct (Z.eqb _ _); injection E; intros; lia.
Qed.

Lemma st_BINVA : forall X t mc, BINV PBL X -> RefSendTree4.send_tree_safe PBL X t mc -> BINV PBL (send_tree X t mc).
Proof using .
  intros X t mc HB Hs. unfold RefSendTree4.send_tree_safe, RefSendTree4.OK, RefSendTree3.cnts0 in Hs. unfold send_tree.
  replace (Z.to_nat (mc + 1 - 0)) with (Z.to_nat (mc + 1)) in Hs by (f_equal; lia).
  destruct (Len X t 0 =? 0); cbn [fst snd] in Hs; apply stl_BINVA; auto.
Qed.

Lemma st_tree_fcA : forall X t mc t', tree_fc (send_tree X t mc) t' = tree_fc X t'.
Proof using .
  intros X t mc t'. unfold send_tree. destruct (Len X t 0 =? 0).
  - exact (proj1 (send_loop_tree_fc (Z.to_nat (mc + 1)) X t mc 0 (-1) (Len X t 0) 0 138 3 t' ltac:(lia))).
  - exact (proj1 (send_loop_tree_fc (Z.to_nat (mc + 1)) X t mc 0 (-1) (Len X t 0) 0 7 4 t' ltac:(lia))).
Qed.

Lemma sat_BINVA : forall f X b r, 0 <= r -> BINV PBL X -> sat_ok PBL f X b r -> BINV PBL (send_all_trees_loop f X b r).
Proof using .
  induction f as [|f IH]; intros X b r Hr HB Hok; [exact HB|].
  rewrite sat_loop_step. rewrite sat_ok_step in Hok. destruct (r <? b); [|exact HB].
  destruct Hok as [Hroom Hok]. apply IH; [lia| |exact Hok].
  apply send_bits_BINV; [exact HB | lia | exact Hroom].
Qed.

Lemma sat_tree_fcA : forall f X b r t', tree_fc (send_all_trees_loop f X b r) t' = tree_fc X t'.
Proof using .
  induction f as [|f IH]; intros; [reflexivity|]. rewrite sat_loop_step. destruct (r <? b); [|reflexivity].
  rewrite IH. apply sb_tree_fc.
Qed.

Lemma sat_tree_dlA : forall f X b r, ds_bl_tree_dl (send_all_trees_loop f X b r) = ds_bl_tree_dl X.
Proof using .
  induction f as [|f IH]; intros; [reflexivity|]. rewrite sat_loop_step. destruct (r <? b); [|reflexivity].
  rewrite IH. exact (sb_tree_dl_TB X _ 3).
Qed.

Lemma fc_TB : forall Y, ds_bl_tree_fc Y = tree_fc Y TB. Proof using . reflexivity. Qed.
Lemma fc_TL : forall Y, ds_dyn_ltree_fc Y = tree_fc Y TL. Proof using . reflexivity. Qed.
Lemma fc_TD : forall Y, ds_dyn_dtree_fc Y = tree_fc Y TD. Proof using . reflexivity. Qed.

(* the shadow footprint of a slice *)
Lemma shz_rng_subA : forall P n P' n', rng RNG (shadow_of P) (Z.of_nat (nshz P n)) -> 0 <= P -> P <= P' ->
  P' + n' <= P + n -> 0 < n' -> rng RNG (shadow_of P') (Z.of_nat (nshz P' n')).
Proof using .
  intros P n P' n' H HP H1 H2 Hn. unfold shadow_of, nshz, SHB in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  rewrite Z2Nat.id in H by (Z.div_mod_to_equations; lia). rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
  eapply rng_sub; [exact H | Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia].
Qed.

Lemma dyn_treesA : forall m1 m X13,
  FI m1 m X13 ->
  (forall m'' s', BR6a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrStored6u.Fmin S PB PBL SP CB_FRAME6a) m S p PBL m'' s' ->
     (forall t, tree_fc s' t = tree_fc X13 t) -> (forall t, tree_dl s' t = tree_dl X13 t) -> trees_rod_clearA m'' ->
     cells s6a_segs m'' (S + 212) 4 2 286 (arr_get (ds_dyn_ltree_fc X13))
     /\ cells s6a_segs m'' (S + 212 + 2) 4 2 286 (arr_get (ds_dyn_ltree_dl X13))
     /\ cells s6a_segs m'' (S + 2504) 4 2 30 (arr_get (ds_dyn_dtree_fc X13))
     /\ cells s6a_segs m'' (S + 2504 + 2) 4 2 30 (arr_get (ds_dyn_dtree_dl X13)))
  /\ (0 <= S + 212 /\ S + 212 + 1144 <= 2 ^ 63) /\ (0 <= S + 2504 /\ S + 2504 + 120 <= 2 ^ 63)
  /\ (0 < S + 212 /\ (S + 212) mod 2 = 0) /\ (0 < S + 2504 /\ (S + 2504) mod 2 = 0)
  /\ shz0 s6a_segs m (S + 212) 1144 /\ shz0 s6a_segs m (S + 2504) 120
  /\ amem_rng (S + 212) 1144 /\ amem_rng (S + 2504) 120
  /\ rng RNG (shadow_of (S + 212)) (Z.of_nat (nshz (S + 212) 1144))
  /\ rng RNG (shadow_of (S + 2504)) (Z.of_nat (nshz (S + 2504) 120))
  /\ rng RNG (S + 212) 1144 /\ rng RNG (S + 2504) 120.
Proof using HH.
  intros m1 m X13 HF.
  pose proof (TfA_1.tf_ranges _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as ((HS1 & HS2) & _ & _ & AS & _ & _ & _ & _ & _ & _ & _ & _ & S8 & _).
  pose proof (TfA_1.fi_shzS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH _ _ _ HF) as ZS.
  pose proof (tfa_rS HH) as RS. pose proof (tfa_rSs HH) as RSs. unfold dsl_SIZE in *.
  split.
  { intros m'' s' HB'' Hfc'' Hdl'' _.
    pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB'') as (_ & Har'' & _).
    pose proof (arrays_fc s6a_segs _ _ _ TL Har'') as T1. pose proof (arrays_dl s6a_segs _ _ _ TL Har'') as T2.
    pose proof (arrays_fc s6a_segs _ _ _ TD Har'') as T3. pose proof (arrays_dl s6a_segs _ _ _ TD Har'') as T4.
    rewrite Hfc'' in T1, T3. rewrite Hdl'' in T2, T4. cbn [toff tsize tree_fc tree_dl] in T1, T2, T3, T4.
    split; [intros i Hi; apply T1; lia|]. split; [intros i Hi; apply T2; lia|].
    split; [intros i Hi; apply T3; lia|]. intros i Hi; apply T4; lia. }
  split; [lia|]. split; [lia|].
  split; [split; [lia | Z.div_mod_to_equations; lia]|]. split; [split; [lia | Z.div_mod_to_equations; lia]|].
  split; [eapply (shz0_sub m _ _ _ _ ZS); lia|]. split; [eapply (shz0_sub m _ _ _ _ ZS); lia|].
  split; [unfold amem_rng in *; lia|]. split; [unfold amem_rng in *; lia|].
  split; [eapply (shz_rng_subA S 5968); [exact RSs | lia | lia | lia | lia]|].
  split; [eapply (shz_rng_subA S 5968); [exact RSs | lia | lia | lia | lia]|].
  split; [eapply rng_sub; [exact RS | lia | lia] | eapply rng_sub; [exact RS | lia | lia]].
Qed.

(* the dynamic arm (+0x88c) *)
Lemma dyn_armA : forall regs m1 m X mb v,
  FI m1 m X -> AH m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m TM 4 v -> KR regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5940) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5940) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mb ->
  0 <= bufp < 2 ^ 64 -> 3 <= mb <= 18 -> 256 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_l_max_code X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefFlushBlk9.dyn_ok PBL last X mb ->
  (forall i, 0 <= i < 286 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_ltree_fc X) i < 2 ^ 15) ->
  (forall i, 0 <= i < 30 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_dtree_fc X) i < 2 ^ 15) ->
  (forall c, 0 <= c < 19 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_fc X) c < 2 ^ 15) ->
  exists R m1' m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x88c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R LPC m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ FI m1' m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.init_block (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefFlushBlk9.dyn_res last X mb)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP + 8, 16)] m1 m1' /\ AH m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' TM 4 v /\ KRW R
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r MIDCLOB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HCB HFH HH HIB HST.
  intros regs m1 m X mb v HF HAH HTM HK P22 P13 P16 P15 Hbufp Hmb Hl256 HOK Hlfc Hdfc Hbfc.
  destruct HOK as ((HBI & Rm3 & Rm8 & Rm9 & Rm10 & Rsat) & Hlm & Hdm & Hty & HL & HD & HCBk).
  (* the four sends *)
  destruct (d1A regs m1 m X mb HF HK P22 P13 P16 P15 ltac:(lia) Hbufp HBI Rm3) as (R1 & ma & Hms1 & HF1 & HD1 & Hfr1).
  pose proof (send_bits_BINV PBL X (Z.shiftl DYN_TREES 1 + last) 3 HBI ltac:(lia) Rm3) as HBI7.
  assert (Hl7 : 256 <= ds_l_max_code (send_bits X (Z.shiftl DYN_TREES 1 + last) 3) < 572) by (rewrite sb_lmc; lia).
  assert (Hd7 : 0 <= ds_d_max_code (send_bits X (Z.shiftl DYN_TREES 1 + last) 3) < 60) by (rewrite sb_dmc; lia).
  assert (Hmb' : 0 <= mb <= 18) by lia.
  destruct (d2A R1 m1 ma _ mb (fiw_fi _ _ _ _ HF1) HD1 Hmb' Hbufp HBI7 Rm8 Hl7 Hd7)
    as (R2 & mb2 & Hms2 & HF2 & HD2 & Hfr2).
  rewrite ?sb_lmc, ?sb_dmc in HF2. rewrite ?sb_lmc, ?sb_dmc in HD2.
  pose proof (send_bits_BINV PBL _ (ds_l_max_code X + 1 - 257) 5 HBI7 ltac:(lia) Rm8) as HBI8.
  destruct (d3A R2 m1 mb2 _ mb _ _ (fiw_fi _ _ _ _ HF2) HD2 ltac:(lia) Hbufp HBI8 Rm9 ltac:(lia) ltac:(lia))
    as (R3' & m1a & mb3 & Hms3 & HS3 & HC3 & HD3 & Hfr3).
  pose proof HS3 as (HF3 & HA3 & _ & _ & _).
  pose proof (send_bits_BINV PBL _ (ds_d_max_code X + 1 - 1) 5 HBI8 ltac:(lia) Rm9) as HBI9.
  destruct (d4A R3' m1a mb3 _ mb _ _ HF3 HD3 Hmb Hbufp HBI9 Rm10 ltac:(lia) ltac:(lia))
    as (R4 & m1b & mb4 & Hms4 & HS4 & HL4 & Hfr4).
  (* d4A stores at SP + 8: FI over m1b; the flag's cell crosses that re-basing; m1b differs from m1 in
     [SP + 8, SP + 24) only *)
  pose proof HS4 as (HF4 & HA4 & _ & _ & _).
  pose proof (TfA_1.tf_sp_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (SH1 & SH2).
  unfold HIGHMEM_LO, TFB_FRAME6a, BT_FRAME6a in SH1.
  assert (HC4 : cell s6a_segs m1b (SP + 16) 8 0).
  { apply (cell_agree_out s6a_segs _ m1a m1b _ 8%nat 0 HA4); [| lia | cbn; lia | exact HC3].
    intros x Hx Hin. cbn [in_franges] in Hin. cbn in Hx. lia. }
  assert (HA14 : agree_out [(SP + 8, 16)] m1 m1b).
  { eapply agree_out_trans.
    - eapply agree_out_weaken; [exact HA3|]. intros x [Hx|[]]. left. lia.
    - eapply agree_out_weaken; [exact HA4|]. intros x [Hx|[]]. left. lia. }
  pose proof (send_bits_BINV PBL _ (mb + 1 - 4) 4 HBI9 ltac:(lia) Rm10) as HBI10.
  (* the bl_order loop *)
  destruct HL as (HL1 & HL2 & HL3 & HL4' & HL5).
  assert (Hbl10 : forall c, 0 <= c < 19 ->
            0 <= arr_get (ds_bl_tree_dl (send_bits (send_bits (send_bits (send_bits X (Z.shiftl DYN_TREES 1 + last) 3)
                                              (ds_l_max_code X + 1 - 257) 5) (ds_d_max_code X + 1 - 1) 5)
                                              (mb + 1 - 4) 4)) c < 16).
  { intros c Hc. pose proof (HL4' c Hc) as H. rewrite sat_tree_dlA in H. exact H. }
  destruct (lloopA mb Hmb (ds_l_max_code X) (ds_d_max_code X) ltac:(lia) ltac:(lia) (Z.to_nat (mb + 1)) 19%nat 0 R4 m1b mb4 _
              ltac:(lia) ltac:(lia)
              ltac:(lia) ltac:(lia) Hbufp HF4 HL4 HBI10 Rsat Hbl10)
    as (R5 & mb5 & Hms5 & HF5 & HL5' & Hfr5).
  pose proof (sat_BINVA 19 _ (mb + 1) 0 ltac:(lia) HBI10 Rsat) as HBI11.
  pose proof (fiw_ahA _ _ _ _ HF5 (fis_ahA _ _ _ _ _ _ HS4 ltac:(lia) ltac:(lia) (fis_ahA _ _ _ _ _ _ HS3 ltac:(lia)
                ltac:(lia) (fiw_ahA _ _ _ _ HF2 (fiw_ahA _ _ _ _ HF1 HAH))))) as HAH5.
  pose proof (fiw_tmA _ _ _ _ _ HF5 (fis_tmA _ _ _ _ _ _ _ HS4 ltac:(lia) ltac:(lia) (fis_tmA _ _ _ _ _ _ _ HS3
                ltac:(lia) ltac:(lia) (fiw_tmA _ _ _ _ _ HF2 (fiw_tmA _ _ _ _ _ HF1 HTM))))) as HTM5.
  apply fiw_fi in HF5.
  (* send_tree over dyn_ltree *)
  destruct (t1A R5 m1b mb5 _ mb _ _ HF5 HL5' Hbufp ltac:(lia) ltac:(lia))
    as (R6 & Hms6 & HK6 & B23 & B19 & B18 & B10 & B11 & B12 & B1 & Hfr6).
  assert (HbcL : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc (send_all_trees_loop 19 (send_bits (send_bits
            (send_bits (send_bits X (Z.shiftl DYN_TREES 1 + last) 3) (ds_l_max_code X + 1 - 257) 5)
            (ds_d_max_code X + 1 - 1) 5) (mb + 1 - 4) 4) (mb + 1) 0)) c < 2 ^ 15).
  { intros c Hc. rewrite fc_TB, sat_tree_fcA, !sb_tree_fc, <- fc_TB. apply Hbfc. exact Hc. }
  destruct (call_stA R6 m1b mb5 _ TL (ds_l_max_code X) ((waddr! (AddrAU.f__tr_flush_block + 0x120c)) : word) HF5 HAH5
              ltac:(apply ret_ok_even; reflexivity) ltac:(left; reflexivity) ltac:(change (tsize TL) with 573; lia)
              HL1 ltac:(change (tsize TL) with 573; exact HL2) HbcL HL4' HBI11 HL5
              B10 ltac:(cbn [toff]; exact B11) B12 ltac:(destruct HK6 as (_ & _ & Q2); exact Q2)
              ltac:(rewrite B1; apply bv_eq; reflexivity))
    as (R7 & mb6 & Hms7 & HF7 & HAH7 & HTM7 & _ & Q2a & Hfr7).
  replace (zw A6A_SEND_TREE) with ((waddr! AddrAU.f_send_tree) : word) in Hms7 by (apply bv_eq; reflexivity).
  pose proof (st_BINVA _ _ _ HBI11 HL5) as HBI12.
  assert (HK7 : KRW R7 /\ getr R7 23 = zw (S + 2047) /\ getr R7 19 = zw (ds_d_max_code X) /\ getr R7 18 = zw (S + 212)).
  { destruct HK6 as (Q8 & Q9 & Q2). unfold TfA_16.KRW.
    repeat split; rewrite Hfr7 by reflexivity; assumption. }
  destruct HK7 as (HK7 & C23 & C19 & C18).
  (* send_tree over dyn_dtree *)
  destruct (t2A R7 m1b mb6 _ _ HF7 HC4 HK7 C23 C19 C18 Hbufp ltac:(lia))
    as (R8' & Hms8 & HK8 & D18 & D20 & D10 & D11 & D12 & D1 & Hfr8).
  destruct HD as (HDd1 & HDd2 & HDd3 & HDd4 & HDd5).
  assert (HbcD : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc (send_tree (send_all_trees_loop 19 (send_bits
            (send_bits (send_bits (send_bits X (Z.shiftl DYN_TREES 1 + last) 3) (ds_l_max_code X + 1 - 257) 5)
            (ds_d_max_code X + 1 - 1) 5) (mb + 1 - 4) 4) (mb + 1) 0) TL (ds_l_max_code X))) c < 2 ^ 15).
  { intros c Hc. rewrite fc_TB, st_tree_fcA, <- fc_TB. apply HbcL. exact Hc. }
  destruct (call_stA R8' m1b mb6 _ TD (ds_d_max_code X) ((waddr! (AddrAU.f__tr_flush_block + 0x1228)) : word) HF7 HAH7
              ltac:(apply ret_ok_even; reflexivity) ltac:(right; reflexivity) ltac:(change (tsize TD) with 61; lia)
              HDd1 ltac:(change (tsize TD) with 61; exact HDd2) HbcD HDd4 HBI12 HDd5
              D10 ltac:(cbn [toff]; exact D11) D12 ltac:(destruct HK8 as (_ & _ & Q2); exact Q2)
              ltac:(rewrite D1; apply bv_eq; reflexivity))
    as (R9 & mb7 & Hms9 & HF9 & HAH9 & HTM9 & _ & Q2b & Hfr9).
  replace (zw A6A_SEND_TREE) with ((waddr! AddrAU.f_send_tree) : word) in Hms9 by (apply bv_eq; reflexivity).
  assert (HK9 : KRW R9 /\ getr R9 18 = zw (S + 212) /\ getr R9 20 = zw (S + 2504)).
  { destruct HK8 as (Q8 & Q9 & Q2). unfold TfA_16.KRW.
    repeat split; rewrite Hfr9 by reflexivity; assumption. }
  destruct HK9 as (HK9 & E18 & E20).
  (* compress_block over the dynamic trees *)
  destruct (t3A R9 m1b mb7 _ HF9 HK9 E18 E20 Hbufp) as (R10' & Hms10 & HK10 & F10 & F11 & F12 & F1 & Hfr10).
  destruct HCBk as (Hcb & _ & _ & Hsn & Hlb).
  match type of HF9 with FI _ _ ?X13 =>
    destruct (dyn_treesA m1b mb7 X13 HF9) as (HT & LB1 & LB2 & LT2 & DT2 & ZL & ZD & AL & AD & RLs & RDs & RL & RD);
    assert (Hlfc13 : forall i, 0 <= i < 286 -> 0 <= arr_get (ds_dyn_ltree_fc X13) i < 2 ^ 15)
      by (intros i Hi; rewrite fc_TL, !st_tree_fcA, sat_tree_fcA, !sb_tree_fc, <- fc_TL;
          apply Hlfc; exact Hi);
    assert (Hdfc13 : forall i, 0 <= i < 30 -> 0 <= arr_get (ds_dyn_dtree_fc X13) i < 2 ^ 15)
      by (intros i Hi; rewrite fc_TD, !st_tree_fcA, sat_tree_fcA, !sb_tree_fc, <- fc_TD;
          apply Hdfc; exact Hi)
  end.
  destruct (call_cbA R10' m1b mb7 _ (S + 212) (S + 2504) _ _ _ _ ((waddr! (AddrAU.f__tr_flush_block + 0x1238)) : word)
              HF9 HAH9 ltac:(apply ret_ok_even; reflexivity) Hcb HT LB1 LB2 Hsn Hlb LT2 DT2 Hlfc13 Hdfc13
              ZL ZD AL AD RLs RDs RL RD F10 F11 F12 ltac:(destruct HK10 as (_ & _ & Q2); exact Q2)
              ltac:(rewrite F1; apply bv_eq; reflexivity))
    as (R11 & mb8 & Hms11 & HF11 & HAH11 & HTM11 & _ & Q2c & Hfr11).
  replace (zw A6A_COMPRESS_BLOCK) with ((waddr! AddrAU.f_compress_block) : word) in Hms11 by (apply bv_eq; reflexivity).
  assert (HK11 : KRW R11).
  { destruct HK10 as (Q8 & Q9 & Q2). unfold TfA_16.KRW.
    repeat split; rewrite Hfr11 by reflexivity; assumption. }
  (* init_block, the test of last *)
  destruct (ibgA ((waddr! (AddrAU.f__tr_flush_block + 0x1238)) : word) (addr! (AddrAU.f__tr_flush_block + 0x1240)) R11 m1b mb8
              _ ltac:(right; right; split; reflexivity) HF11 HK11 Hbufp) as (R12 & Hms12 & HK12 & G10 & G1 & Hfr12).
  destruct (call_ibA R12 m1b mb8 _ ((waddr! (AddrAU.f__tr_flush_block + 0x1240)) : word) HF11 HAH11
              ltac:(apply ret_ok_even; reflexivity) G10 ltac:(rewrite G1; apply bv_eq; reflexivity)
              ltac:(destruct HK12 as (_ & _ & Q2); exact Q2))
    as (R13 & mb9 & Hms13 & HF13 & HAH13 & HTM13 & _ & Hfr13).
  replace (zw A6A_INIT_BLOCK) with ((waddr! AddrAU.f_init_block) : word) in Hms13 by (apply bv_eq; reflexivity).
  assert (HK13 : KRW R13).
  { destruct HK12 as (Q8 & Q9 & Q2). unfold TfA_16.KRW.
    repeat split; rewrite Hfr13 by reflexivity; assumption. }
  destruct (ltA ((waddr! (AddrAU.f__tr_flush_block + 0x1240)) : word) R13 m1b mb9 _ ltac:(right; right; reflexivity)
              HF13 HK13 Hbufp) as (R14 & Hms14 & HK14 & Hfr14).
  exists R14, m1b, mb9. split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
    eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5|]. eapply mstepsF_trans; [exact Hms6|].
    eapply mstepsF_trans; [exact Hms7|]. eapply mstepsF_trans; [exact Hms8|]. eapply mstepsF_trans; [exact Hms9|].
    eapply mstepsF_trans; [exact Hms10|]. eapply mstepsF_trans; [exact Hms11|]. eapply mstepsF_trans; [exact Hms12|].
    eapply mstepsF_trans; [exact Hms13 | exact Hms14]. }
  split; [unfold dyn_res; exact HF13|]. split; [exact HA14|]. split; [exact HAH13|].
  split; [exact (HTM13 _ (HTM11 _ (HTM9 _ (HTM7 _ HTM5))))|]. split; [exact HK14|].
  intros r Hr. frw Hfr14 Hr. frw Hfr13 Hr. frw Hfr12 Hr. frw Hfr11 Hr. frw Hfr10 Hr. frw Hfr9 Hr. frw Hfr8 Hr.
  frw Hfr7 Hr. frw Hfr6 Hr. frw Hfr5 Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr. reflexivity.
Qed.

End Walk.
End Asm.
End FXG.
