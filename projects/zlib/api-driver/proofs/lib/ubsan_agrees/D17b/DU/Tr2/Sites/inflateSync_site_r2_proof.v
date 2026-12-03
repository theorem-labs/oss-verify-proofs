(*                      (                                 ;             b,      ; for       ): DRAFT of the proof of
                                          (0de2233e) at          's DU representation D17b/DU/Tr2/LibRepP (fae5162c), librepP / hpP.
   Route: 11-15 w2 D17b/DP/Sp/P_syncO.v l.476-757 (the call ZSYNC and the LibRepP re-file over the freed window), without the
   inflateSyncPoint step r2 does not make, starting at the call (the site's premise MemInvPc holds there: the cursor stores are the
   arm's, carried by sites/du/LibRepCur_r2). Section hypotheses = the 11-15 sync_O ones this part uses, same names: srep_*_frame,
   srep_*_map, trep_frame, trep_fp (l.96-106), ZSYNC (l.126, the UBSan contract ZiStmt2DU.inflateSync_stmtU, 11-15
   D17b/DU/Zi/ZiStmt2DU.v l.370,     b: a premise until its discharge), SREP_INF_CUR (l.117, over LibRepP.zs_curw), SREP_INF_TIN
   (l.123's UBSan twin). NOT BUILT YET: waits for                          (         ,       's piece (d)). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateSync InflateCarrier InflateCarrier14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP RDriver_facts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require U_zleaf.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtKeepQ.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD DslMonad DslPrimD LibInvD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv PA_model PA_hnO PA_supd A_closeXP A_shrinkP ZiStmtDU ZiStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import inflateSync_site_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
Ltac zlen := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(** ** Local helpers (     small pure lemmas of unbuilt 11-15 modules, the 11-15 names; sources at each) *)
(** a little-endian word read back, and two word cells at one address name the same value mod 2^64 (11-15 A_stageO.v:61, :77) *)
Lemma bytes_le_to_Z_of_le : forall n z, bytes_le_to_Z (Z_to_le_bytes n z) = z mod 2 ^ (8 * Z.of_nat n).
Proof.
  induction n as [|n IH]; intros z.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. change (8 * Z.of_nat 0) with 0. rewrite Z.pow_0_r, Z.mod_1_r. reflexivity.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. rewrite IH.
    rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
    assert (P : 0 < 2 ^ (8 * Z.of_nat n)) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.mod_pos_bound z 256 ltac:(lia)) as M1.
    pose proof (Z.mod_pos_bound (z ≫ 8) (2 ^ (8 * Z.of_nat n)) P) as M2.
    rewrite lor_shiftl8_add by lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
    rewrite Z.rem_mul_r by lia. reflexivity.
Qed.
Lemma rw_cells_C8_eq_mod : forall m A x y, rw_cells psegs m A [C8 (Z_to_bv 64 x)] -> rw_cells psegs m A [C8 (Z_to_bv 64 y)] ->
  x mod 2^64 = y mod 2^64.
Proof.
  intros m A x y H1 H2.
  pose proof (rw_cells_bytes_at _ _ _ _ H1) as (_ & _ & B1). pose proof (rw_cells_bytes_at _ _ _ _ H2) as (_ & _ & B2).
  cbn [cells_bytes cbytes] in B1, B2. rewrite app_nil_r in B1, B2.
  assert (E : le8 (Z_to_bv 64 x) = le8 (Z_to_bv 64 y)).
  { apply nth_error_ext. intros k. destruct (Nat.lt_ge_cases k 8) as [Hk|Hk].
    - rewrite <- (B1 k ltac:(rewrite length_le8; exact Hk)), <- (B2 k ltac:(rewrite length_le8; exact Hk)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 (Z_to_bv 64 x)) k)) by (rewrite length_le8; exact Hk).
      rewrite (proj2 (nth_error_None (le8 (Z_to_bv 64 y)) k)) by (rewrite length_le8; exact Hk). reflexivity. }
  apply (f_equal bytes_le_to_Z) in E. unfold le8, word_to_le_bytes in E. rewrite !bytes_le_to_Z_of_le in E.
  change (8 * Z.of_nat 8) with 64 in E. rewrite !Z_to_bv_unsigned in E. unfold bv_wrap, bv_modulus in E.
  change (2 ^ Z.of_N 64) with (2^64) in E. rewrite !Z.mod_mod in E by lia. exact E.
Qed.
(** a library-arena block and an LBL block are apart (11-15 P_syncO.v l.160) *)
Section LaLbl.
Context {rc : runConstT}.
Lemma la_lbl_apartO : forall st (LB LA LBL : list block) m b b',
  RHEAP st (LB ++ LA ++ LBL) m -> In b LA -> In b' LBL ->
  blk_addr b + blk_size b <= blk_addr b' \/ blk_addr b' + blk_size b' <= blk_addr b.
Proof.
  intros st LB LA LBL m b b' HP Hb Hb'. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  rewrite map_app in ND. apply NoDup_app_remove_l in ND.
  pose proof (nodup_map_split blk_id _ _ b b' ND Hb Hb') as NE.
  eapply RMalloc_ifaceP.RHEAP_blocks_disjoint_proof;
    [exact HP| apply in_or_app; right; apply in_or_app; left; exact Hb| apply in_or_app; right; apply in_or_app; right; exact Hb'| exact NE].
Qed.
End LaLbl.
(** 11-15 P_syncO.v l.216-225 *)
Lemma nodup_app_r_R0 : forall {A} (l1 l2 : list A), List.NoDup (l1 ++ l2) -> List.NoDup l2.
Proof. intros A l1. induction l1 as [|x l1 IH]; intros l2 H; cbn in H; [exact H|]. inversion H; subst. apply IH; assumption. Qed.
Lemma nodup_map_inj_R0 : forall {A B} (f : A -> B) l x y, List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l. induction l as [|w l IH]; intros x y ND Hx Hy E; [destruct Hx|]. cbn in ND. inversion ND as [|w' l' NI ND']; subst.
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy]; [reflexivity| | |].
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
  - apply IH; assumption.
Qed.
(** the model's D-state after the hooked call and the re-file (11-15 P_syncO.v l.196-212, ArmGrowP.v:38; LibRepP.brem_remove /
    NoDup_brem replaced by a direct induction) *)
Lemma forall_blk_remove_R0 : forall (P : N * (bptr * Z) -> Prop) b (bl : list (N * (bptr * Z))), Forall P bl -> Forall P (blk_remove b bl).
Proof.
  intros P b bl. induction bl as [|[i pq] bl IH]; intros H; cbn; [constructor|].
  inversion H as [|x l Hx H']; subst. destruct (i =? b)%N; [exact H'| constructor; [exact Hx| apply IH; exact H']].
Qed.
Lemma blk_remove_sub : forall b (bl : list (N * (bptr * Z))) x, In x (blk_remove b bl) -> In x bl.
Proof.
  intros b bl. induction bl as [|[i pq] bl IH]; intros x H; cbn in H; [exact H|].
  destruct (i =? b)%N; [right; exact H|]. destruct H as [<-|H]; [left; reflexivity| right; apply IH; exact H].
Qed.
Lemma nodup_blk_remove : forall b (bl : list (N * (bptr * Z))), List.NoDup (map fst bl) -> List.NoDup (map fst (blk_remove b bl)).
Proof.
  intros b bl. induction bl as [|[i pq] bl IH]; intros H; cbn; [constructor|].
  inversion H as [|x l Hx H']; subst. destruct (i =? b)%N; [exact H'|]. cbn. constructor; [| apply IH; exact H'].
  intros Hin. apply Hx. apply in_map_iff in Hin. destruct Hin as (y & Ey & Hy). rewrite <- Ey. apply in_map. exact (blk_remove_sub _ _ _ Hy).
Qed.
Lemma ids_ok_blk_remove_R0 : forall b (bl : list (N * (bptr * Z))) n, ids_ok bl n -> ids_ok (blk_remove b bl) n.
Proof. intros b bl n [FA ND]. split; [apply forall_blk_remove_R0; exact FA|]. apply nodup_blk_remove. exact ND. Qed.
Lemma ids_ok_fold_R0 : forall fr (bl : list (N * (bptr * Z))) n, ids_ok bl n -> ids_ok (fold_right blk_remove bl fr) n.
Proof. induction fr as [|b fr IH]; intros bl n H; cbn [fold_right]; [exact H| apply ids_ok_blk_remove_R0; apply IH; exact H]. Qed.
Lemma dinv_hook_R0 : forall (d : DS) bl n, dinv d -> ids_ok bl n -> d_alloc_n d <= n < 2^31 -> dinv (sd_alloc_n (sd_blocks d bl) n).
Proof.
  intros d bl n [W L A H0 HB HI] IO R. pose proof (vw_alloc_n _ W) as AN.
  constructor; cbn; try assumption.
  destruct W; constructor; cbn; try assumption; lia.
Qed.
Lemma hstore_dinv : forall (d : DS) i kind (o' : zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.
(** 11-15 P_syncO.v l.264 *)
Lemma hs_rel_same_sO : forall (hp : option DslZlib.zobj -> Z -> Prop) hs cs i e e',
  hs_rel hp hs cs -> (i < length hs)%nat -> nth i hs h_empty = e ->
  h_kind e' = h_kind e -> h_n e' = h_n e -> (forall pv, hp (h_p e) pv -> hp (h_p e') pv) ->
  hs_rel hp (set_nth i hs e') cs.
Proof.
  induction hs as [|x hs IH]; intros [|y cs] [|i] e e' R Hi E EK EN EP; cbn in R, Hi |- *; try contradiction; try lia.
  - destruct R as [R1 R']. subst e. split; [| exact R']. destruct y as [[k p] n]. cbn in R1 |- *. rewrite EK, EN. intuition auto.
  - destruct R as [R1 R']. split; [exact R1|]. eapply IH; eauto. lia.
Qed.

Section ISyncSiteProof.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  (** 11-15 sync_O l.126 over the UBSan contract *)
  Hypothesis ZSYNC : inflateSync_stmtU srep_inf.
  (** 11-15 sync_O l.117 (the cursor cells of a library inflate stream), over LibRepP.zs_curw *)
  Hypothesis SREP_INF_CUR : forall m L HA pv z st, srep_inf m L HA pv z st -> exists ni ai no ao : word, zs_curw m pv ni ai no ao.
  (** 11-15 sync_O l.123 (total_in), the UBSan offsets *)
  Hypothesis SREP_INF_TIN : forall m L HA pv z st, srep_inf m L HA pv z st ->
      rw_cells psegs m (pv + AddrU.o_z_stream__total_in) [C8 (Z_to_bv 64 (zs_total_in z))] /\ 0 <= zs_total_in z < 2^64.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).
  Let LUX_APART_BLKS := lux_apart_blks srep_def srep_inf trep tfp trep_fp.
  Let LUX_APART_STRM := lux_apart_strm srep_def srep_inf trep tfp.

  (** 11-15 P_syncO.v l.291 *)
  Lemma slot_fp_dom_sO : forall m (d : DS) ps LA LBL HA j a,
    LIBX m d ps LA LBL HA -> (j < 16)%nat -> slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
    (exists b, In b LBL /\ blk_addr b <= a < blk_addr b + blk_size b) \/ (exists b, In b (lib_arena LA) /\ blk_addr b + 16 <= a < blk_addr b + blk_size b).
  Proof.
    intros m d ps LA LBL HA j a LRX Hj FP. pose proof (LibRepP.lux_slot_rep LRX) as SL. pose proof (SL j Hj) as (_ & _ & SR). unfold slot_fp in FP.
    destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z ist]|]; [| | | | destruct FP].
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia.
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia.
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. unfold fp_strm in FP. change (Z.of_N SIZEOF_z_stream) with 112 in *. lia.
      + left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (LibRepP.pay_arena_sub _ _ Hb)|]. unfold fp_strm in FP. change (Z.of_N SIZEOF_z_stream) with 112 in *. lia.
      + left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
  Qed.

  Theorem inflateSync_site_r2_proof : inflateSync_site_r2_stmt LIB hpP.
  Proof.
    unfold inflateSync_site_r2_stmt.
    intros F d st m c slot hnv z ist inp inb x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK MC DI SLT NTH SIN INBY IBY ILEN CNI CAI ALN RAE FRM.
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct LR as [HA LRX].
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    set (pv := nthN slot (pws c) 0) in *.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (NTH' : nth (N.to_nat slot) (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite <- nthN_nth; exact NTH).
    assert (PWSL : nth (N.to_nat slot) (pws c) 0 = pv) by (subst pv; rewrite nthN_nth; reflexivity).
    pose proof (LibRepP.lux_trep LRX) as TR. pose proof (LibRepP.lux_slot_rep LRX) as SL. pose proof (LibRepP.lux_lbl_rel LRX) as LBR.
    pose proof (SL (N.to_nat slot) SLT') as SR. unfold slot_rep in SR. rewrite NTH', PWSL in SR. cbn [h_kind h_p kind_of] in SR.
    destruct SR as (_ & PVP & ILA & SREP). cbn [hpP] in PVP.
    destruct ILA as (sblk & INsblk & EPV & SBSZ).
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (SB1' & SB2' & SB3' & SB4' & SB5').
    pose proof (proj2 (di_ids _ DI)) as ND.
    change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ.
    (* ---- the input: dsl.c's sc_in payload (the last block of the scratch tail) ---- *)
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC) as [SI8 _].
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    pose proof INBY as (IB0 & IBL & _).
    assert (INPE : inp = A1 + 16).
    { pose proof (rw_cells_C8_eq_mod _ _ _ _ SIN SI8) as E.
      rewrite (Z.mod_small (A1 + 16)) in E by (clear - Y1 Y4 AH; lia).
      destruct (Z.eq_dec inp (2^64)) as [E64|N64].
      - subst inp. rewrite Z_mod_same_full in E. clear - E Y1. lia.
      - rewrite Z.mod_small in E by lia. exact E. }
    subst inp. set (nst := zlength inb) in *.
    assert (NR : 0 <= nst <= 8192) by (subst nst; zlen; lia).
    assert (TL1 : In (p1, A1, 8208) (scr_tail LA)).
    { unfold scr_tail. rewrite ELA, length_app. cbn [length]. replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. cbn [app skipn].
      right. right. left. reflexivity. }
    pose proof (scr_facts_of st (ac_lb F) LA LBL [(A1 + 16, A1 + 8208)] m HP
                  ltac:(intros iv [<-|[]]; exists (p1, A1, 8208); split; [exact TL1| cbn; clear - Y1 Y4; lia])) as SF.
    assert (INAP : forall a, A1 + 16 <= a < A1 + 16 + nst -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a).
    { intros a Ha. split.
      - intros Fs. unfold fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs.
        destruct (sf_blk _ _ _ SF (A1 + 16, A1 + 8208) sblk (or_introl eq_refl) INsblkL (lib_arena_not_tail st (ac_lb F) LA LBL m sblk HP (LibRepP.pay_arena_sub _ _ INsblk))) as [X|X];
          cbn [fst snd] in X; clear - X Ha Fs EPV SBSZ NR; lia.
      - intros (b0 & blk0 & Hb0 & Hblk0 & R0).
        assert (INb : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact Hblk0).
        destruct (sf_blk _ _ _ SF (A1 + 16, A1 + 8208) blk0 (or_introl eq_refl) INb (lbl_not_tail st (ac_lb F) LA LBL m blk0 HP (bmap_In _ _ _ _ Hblk0))) as [X|X];
          cbn [fst snd] in X; clear - X Ha R0 NR; lia. }
    (* ---- the stream's other two cursor cells, and its carriers ---- *)
    destruct (SREP_INF_CUR _ _ _ _ _ _ SREP) as (ni & ai & no & ao & CNI0 & CAI0 & CNO & CAO).
    pose proof (lux_slot_ok srep_def srep_inf trep tfp m d (pws c) LA LBL HA (N.to_nat slot) LRX SLT') as ZOK0.
    pose proof (zt_slot_ok_car _ _ z ist ZOK0 ltac:(rewrite NTH'; reflexivity)) as CARs.
    pose proof (zt_slot_ok_carq _ _ z ist ZOK0 ltac:(rewrite NTH'; reflexivity)) as CQs.
    pose proof (zt_slot_ok_carw _ _ z ist ZOK0 ltac:(rewrite NTH'; reflexivity)) as CWs.
    (* ==== the call: ZSYNC (the UBSan contract), at sp = SPF ==== *)
    eapply implM_mono.
    { apply RDriver_facts.implM_leaves.
      eapply (ZSYNC d st (ac_lb F ++ LA) LBL HA m) with (lo := ac_lo F) (ab := ac_ab F) (pv := pv) (errv := errv) (z := z) (ist := ist)
        (inb := inb) (inp := A1 + 16) (no := bv_unsigned no) (ao := bv_unsigned ao).
      - unfold zi_hook_pre. rewrite !(unsigned_lit (ac_sp F)) by (clear - ALO CE AL AH AAB AB47; lia).
        split; [rewrite <- app_assoc; exact HP|]. split; [exact LBR|]. split; [exact ALLOCINJ|].
        split; [exact ERR|]. split; [exact AUX|]. split; [exact MEMI|]. split; [exact ST|].
        split; [exact CE|]. split; [unfold ZI_STACK_U; clear - ALO; lia|]. split; [clear - AAB; lia|]. split; [exact AB47|].
        split; [exact A16|]. split; [reflexivity|]. split; [exact RAE|]. split; [exact FRM|].
        split; [pose proof (vw_sched32 _ WF); lia|]. split; [pose proof (vw_alloc_n _ WF); lia|].
        split; [unfold ZI2_TICKS; unfold ZIS_TICKS_r2 in ALN; lia|]. split; [exact (vw_cfg _ WF)|].
        exact (di_ids _ DI).
      - exact SREP.
      - exact CQs.
      - exact CWs.
      - exact (proj1 (InflateCarrier.car_wcl_bits _ CARs)).
      - exact (proj2 (InflateCarrier.car_wcl_bits _ CARs)).
      - unfold ZSTRM_SIZE'. clear - EPV SB4' SBSZ CE ALO AAB. lia.
      - exists sblk. split; [apply in_or_app; right; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)|]. unfold ZSTRM_SIZE'. clear - EPV SBSZ. lia.
      - unfold zi_cursors. rewrite !Z_to_bv_bv_unsigned.
        split; [exact CNI|]. split; [exact CAI|]. split; [exact CNO| exact CAO].
      - exact INBY.
      - exact IBY.
      - clear - NR; lia.
      - exact INAP.
      - rewrite (unsigned_lit (ac_sp F)) by (clear - ALO CE AL AH AAB AB47; lia).
        right; right. exists (p1, A1, 8208). split; [apply in_or_app; right; exact (In_scr_tail _ _ TL1)| cbn; clear - NR Y1; lia].
      - clear - NR Y4 CE ALO AAB. lia. }
    cbv beta. intros [[ist' zr] d'] st' ms' [PO LEAF]. cbv beta iota in PO.
    (* the call's result is the model's: the header id kept or cleared, the carriers kept *)
    destruct (U_zleaf.zliftD_leaf _ _ _ _ _ _ _ LEAF) as (g5 & EZL5). cbv beta in EZL5. cbn [fst] in EZL5.
    pose proof (ZtKeepQ.isync14_head _ _ _ _ _ _ _ _ _ EZL5) as HD5.
    pose proof (InflateCarrier14.car_sync14 _ _ _ _ _ _ _ _ EZL5 CARs CQs CWs) as CS5.
    pose proof (InflateCarrier14.carw_sync14 _ _ _ _ _ _ _ _ EZL5 CWs) as WS5.
    clear EZL5 LEAF.
    destruct PO as (u0 & u1 & u2 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & u3 & u4 & u5 & u6 & FRR5 & fc5 & m5 & errv5 & nbl & NL & frl & LBL'
                    & -> & FRM5 & RCR & ED' & AN5 & NBF & NBND & LNB & LRL' & LFR & HP5 & SO5 & AEF5 & MI5 & ST5 & ERR5 & AUX5 & PR5 & PP5).
    destruct PP5 as (-> & EFR & PERM5 & SREP5 & CONS & CUR5 & CQ5).
    destruct NL as [|b0 NL]; [| destruct LNB]. cbn [app] in HP5, ED', SREP5.
    fold nst in CONS, CUR5.
    remember (d_alloc_n d') as n5 eqn:EN5. subst d'.
    set (bl5 := fold_right blk_remove (d_blocks d) frl) in *.
    set (d5h := sd_alloc_n (sd_blocks d bl5) n5) in *.
    rewrite (unsigned_lit (ac_sp F)) in ST5, PR5 by (clear - ALO CE AL AH AAB AB47; lia).
    set (e1 := {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}) in *.
    set (d5a := sd_h d5h (set_nthN slot (d_h d5h) e1)) in *.
    (* ---- the footprint m -> m5: the stream's state (a freed window is part of it) ---- *)
    assert (NDL : List.NoDup (map blk_id LBL)).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as X. rewrite !map_app in X.
      apply nodup_app_r_R0 in X. apply nodup_app_r_R0 in X. exact X. }
    assert (FRC2 : (frl = [] /\ LBL' = LBL) \/ (exists bw blk, frl = [bw] /\ bmap (d_blocks d) LBL bw = Some blk /\ LBL' = lb_remove (blk_id blk) LBL)).
    { clear - LFR. destruct frl as [|bw [|bw' fr']]; [left; split; [reflexivity| exact LFR]| right; destruct LFR as (blk & B1 & B2); exists bw, blk; auto| exfalso; exact LFR]. }
    assert (BL5 : bl5 = brems frl (d_blocks d)).
    { subst bl5. destruct FRC2 as [[-> _]|(bw & blk & -> & _ & _)]; cbn [fold_right brems]; [reflexivity| rewrite brem_remove; reflexivity]. }
    assert (LBL5 : LBL' = lrems frl (d_blocks d) LBL).
    { destruct FRC2 as [[-> ->]|(bw & blk & -> & B1 & ->)]; cbn [lrems]; [reflexivity|].
      symmetry. apply (lrem_lb_removeP bw (d_blocks d) LBL blk LBR B1 NDL). }
    set (XL := X_strm_state (bmap (d_blocks d) LBL) pv ist) in *.
    assert (PR05 : rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) XL m m5).
    { destruct FRC2 as [[_ ->]|(bw & blk & -> & B1 & ->)].
      - eapply rpres_weaken; [exact PR5| clear; lia| intros b Hb; rewrite <- app_assoc; exact Hb| intros a Xa; exact Xa].
      - pose proof (rpres_hook_oldP (ac_lb F ++ LA) LBL (blk_id blk) _ _ _ _ PR5) as PO.
        eapply rpres_weaken; [exact PO| clear; lia| intros b Hb; rewrite <- app_assoc; exact Hb|].
        intros a [Xa|(b & Hb & Eb & Rb)]; [exact Xa|]. right.
        assert (Hblk : In blk LBL) by (eapply bmap_In; exact B1).
        pose proof (nodup_map_inj_R0 blk_id LBL b blk NDL Hb Hblk Eb) as ->.
        exists bw, blk. split; [| split; [exact B1| exact Rb]].
        eapply Permutation_in; [symmetry; exact PERM5| left; reflexivity]. }
    assert (XDOM : libdom LA LBL XL).
    { intros a [Xs|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      - right. exists sblk. split; [exact (LibRepP.pay_arena_sub _ _ INsblk)|]. unfold fp_strm in Xs. change (Z.of_N SIZEOF_z_stream) with 112 in *. rewrite EPV in Xs. lia.
      - left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0]. }
    assert (PR05w : rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (lupX (ac_lo F) (ac_sp F) XL) m m5).
    { eapply rpres_weaken; [exact PR05| lia| intros b0 Hb0; exact Hb0| intros a Xa; right; exact Xa]. }
    assert (XFP : forall a, fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a -> fp_blks (bmap (d_blocks d) LBL) (obj_blks (h_p (nth (N.to_nat slot) (d_h d) h_empty))) a).
    { intros a Xa. rewrite NTH'. cbn [h_p obj_blks]. exact Xa. }
    assert (HLS : lib_payload (h_p (nth (N.to_nat slot) (d_h d) h_empty)) = true) by (rewrite NTH'; reflexivity).
    assert (FSS : forall a, fp_strm pv a -> fp_strm (nth (N.to_nat slot) (pws c) 0) a) by (intros a Xa; rewrite PWSL; exact Xa).
    assert (AG : forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40) \/ tfp (d_t d) LA HA a
                      \/ (exists j, (j < 16)%nat /\ j <> N.to_nat slot /\ slot_fp (bmap (d_blocks d) LBL) (nth j (pws c) 0) (nth j (d_h d) h_empty) a) ->
                 m5 (wa a) = m (wa a)).
    { intros a Ha.
      assert (J0 : exists j0, (j0 < 16)%nat /\ j0 <> N.to_nat slot) by (destruct (Nat.eq_dec (N.to_nat slot) 0); [exists 1%nat| exists 0%nat]; lia).
      destruct J0 as (j0 & Hj0 & NE0).
      assert (NX : ~ XL a).
      { intros [Xs|Xa].
        - pose proof (LUX_APART_STRM m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) a LRX HP ND SLT' HLS (FSS a Xs)) as (NS & NT & NJ).
          destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
          + apply NS. unfold PDSL_STATICS in *. lia.
          + exact (NT Ha).
          + apply (NJ j Hj NE); [| exact FPj].
            apply (lux_words_apart srep_def srep_inf trep tfp m d (pws c) LA LBL HA LRX j (N.to_nat slot) Hj SLT' NE);
              [exact (slot_fp_some _ _ _ _ FPj)| rewrite NTH'; discriminate].
        - pose proof (XFP a Xa) as Fb.
          destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
          + destruct (LUX_APART_BLKS m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) j0 a LRX HP ND SLT' Hj0 (not_eq_sym NE0) Fb) as (_ & NS & _).
            apply NS. unfold PDSL_STATICS in *. lia.
          + destruct (LUX_APART_BLKS m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) j0 a LRX HP ND SLT' Hj0 (not_eq_sym NE0) Fb) as (_ & _ & NT).
            exact (NT Ha).
          + destruct (LUX_APART_BLKS m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) j a LRX HP ND SLT' Hj (not_eq_sym NE) Fb) as (NJ & _ & _).
            exact (NJ FPj). }
      destruct Ha as [Ha|[Ha|(j & Hj & NE & FPj)]].
      - apply (pl_img (ac_lo F) (ac_sp F) _ st (ac_lb F) LA LBL m m5 HP XDOM CE ltac:(lia) PR05w); unfold PDSL_STATICS in Ha; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
      - destruct (trep_fp _ _ _ _ _ TR Ha) as [IH|(b0 & Hb0 & R0)].
        + unfold ihdr_range, PDSL_STATICS in IH.
          apply (pl_img (ac_lo F) (ac_sp F) _ st (ac_lb F) LA LBL m m5 HP XDOM CE ltac:(lia) PR05w); unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
        + assert (Hb0L : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR05; [lia| right; right; exists b0; split; [exact Hb0L| exact R0]| exact NX].
      - destruct (slot_fp_dom_sO m d (pws c) LA LBL HA j a LRX Hj FPj) as [(b0 & Hb0 & R0)|(b0 & Hb0 & R0)].
        + assert (Hb0L : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR05; [lia| right; right; exists b0; split; [exact Hb0L| exact R0]| exact NX].
        + assert (Hb0L : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb0).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (R1 & _ & _ & R4 & _).
          apply PR05; [lia| right; right; exists b0; split; [exact Hb0L| lia]| exact NX]. }
    (* ---- re-file the slot over the shrunk table (n = hnv): LIBX at m5 for d5a ---- *)
    assert (LRX5 : LIBX m5 d5a (pws c) LA LBL' HA).
    { assert (PERM' : Permutation (obj_blks (h_p (nth (N.to_nat slot) (d_h d) h_empty))) (frl ++ obj_blks (h_p e1))).
      { rewrite NTH'. subst e1. cbn [h_p obj_blks]. exact PERM5. }
      assert (SR5 : slot_rep srep_def srep_inf m5 (bmap (brems frl (d_blocks d)) (lrems frl (d_blocks d) LBL)) HA LA pv e1).
      { unfold slot_rep. subst e1. cbn [h_kind h_p h_n kind_of hpP]. split; [reflexivity|]. split; [exact PVP|].
        split; [exists sblk; split; [exact INsblk| split; [exact EPV| change (Z.of_N SIZEOF_z_stream) with 112; exact SBSZ]]|].
        rewrite <- BL5, <- LBL5. exact SREP5. }
      assert (APN : lib_payload (h_p e1) = true -> forall a, fp_strm pv a -> tfp (d_t d) LA HA a -> False).
      { intros _ a FS TF. refine (proj1 (proj2 (LUX_APART_STRM m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) a LRX HP ND SLT' _ _)) TF).
        + exact HLS.
        + rewrite PWSL. exact FS. }
      assert (NW5 : h_p e1 <> None -> forall j, (j < 16)%nat -> j <> N.to_nat slot -> h_p (nth j (d_h d) h_empty) <> None -> nth j (pws c) 0 <> pv).
      { intros _. rewrite <- PWSL. apply (lux_words_same srep_def srep_inf trep tfp m d (pws c) LA LBL HA (N.to_nat slot) LRX SLT').
        rewrite NTH'. discriminate. }
      assert (ZOK1 : zt_slot_ok (d_t d) e1).
      { eapply zt_slot_ok_inf_keep;
          [exact ZOK0 | rewrite NTH'; reflexivity| subst e1; reflexivity| exact HD5| intros _; exact CS5| intros _; exact CQ5| intros _; exact WS5]. }
      pose proof (lu_shrinkP srep_def srep_inf trep tfp srep_def_frame srep_inf_frame srep_def_map srep_inf_map trep_frame
                    m m5 d (pws c) LA LBL HA (N.to_nat slot) e1 pv frl LRX SLT' ND PERM' AG SR5 APN NW5 ZOK1
                    ltac:(LibRepP.btn) ltac:(subst e1; exact I)) as LS.
      assert (LPS : length (pws c) = 16%nat) by (exact (LibRepP.lux_ps16 LRX)).
      rewrite (set_nth_nth_error (pws c) (N.to_nat slot) pv) in LS by (rewrite <- PWSL; apply nth_error_nth'; rewrite LPS; exact SLT').
      rewrite LBL5. eapply (LibRepP.lrx_vm srep_def srep_inf trep tfp); [exact LS| | |].
      - subst d5a d5h. cbn. rewrite set_nthN_set_nth. reflexivity.
      - reflexivity.
      - subst d5a d5h. cbn. exact BL5. }
    (* ---- the D-states after the call (d5h) and after the re-file (d5a) ---- *)
    assert (DI5h : dinv d5h).
    { subst d5h. apply dinv_hook_R0; [exact DI| | pose proof (vw_alloc_n _ WF); unfold ZI2_TICKS in AN5; unfold ZIS_TICKS_r2 in ALN; lia].
      subst bl5. apply ids_ok_fold_R0. eapply ids_ok_mono; [exact (di_ids _ DI)| unfold ZI2_TICKS in AN5; lia]. }
    assert (HNR : 0 <= hnv < 2^64).
    { pose proof (vw_h _ WF) as VH. rewrite Forall_forall in VH.
      assert (Hin : In {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} (d_h d))
        by (rewrite <- NTH'; apply nth_In; rewrite (vw_h_len _ WF); exact SLT').
      destruct (VH _ Hin) as [_ HN]. exact HN. }
    assert (DI5a : dinv d5a) by (subst d5a e1; apply hstore_dinv; [exact DI5h| reflexivity| unfold K_INF; lia| exact HNR]).
    assert (WF5a : vm_wf d5a) by exact (di_wf _ DI5a).
    assert (REL5a : vm_rel hpP (ac_pay F) (ac_cfg F) d5a c).
    { pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      subst d5a. unfold vm_rel. cbn -[zlength hpP set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. eapply hs_rel_same_sO; [exact HSR| rewrite (vw_h_len _ (di_wf _ DI5h)); exact SLT'| subst d5h; cbn; exact NTH'| reflexivity| reflexivity| intros pv0 Hp; exact Hp]. }
    (* ---- V, the band at m5; the relation ---- *)
    assert (NXF : forall a, ac_lo F <= a -> ~ XL a).
    { intros a Ha X. destruct (xl_heap XL st (ac_lb F) LA LBL m HP XDOM a X) as [X1 _]. lia. }
    assert (V5 : VAT psegs m5 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rpres_rw_cells; [exact PR05| exact V| left; unfold P_V_OFF; lia|]. intros a Ha. apply NXF. unfold P_V_OFF in Ha. lia. }
    assert (BAND5 : PCONSTS_any F m5).
    { apply (pconsts_rpresO F (ac_lb F ++ LA ++ LBL) (ac_sp F) XL m m5 BAND PR05).
      1: (unfold P_BANDC_OFF; lia).
      all: intros a Ha Xa; apply (NXF a); [unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in Ha; lia| exact Xa]. }
    assert (MC5 : MemInvPc LIB hpP F d5a st' m5 c).
    { assert (PR05X : rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (lupXH (ac_lo F) (ac_sp F) XL) m m5).
      { eapply rpres_weaken; [exact PR05w| lia| intros b0 Hb0; exact Hb0| intros a X; left; exact X]. }
      eapply (minvc_close_hookX LIB hpP F d d5a st st' m m5 XL c c LA LBL LBL' errv5);
        [ exact V | exact REL | exact WF | exact CH | exact SCR | exact HP | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3
        | exact UP | exact UR | exact SO | exact AOK | exact PR05X | exact XDOM | exact MI5 | exact ST5 | exact SO5 | rewrite app_assoc; exact HP5
        | exact AEF5 | exact ERR5 | exact AUX5 | exists HA; exact LRX5 | exact V5 | exact REL5a | exact WF5a | reflexivity | | | | | exact BAND5 ];
        subst d5a d5h; reflexivity. }
    assert (PR05U : presP F (winVP F) m m5) by exact (presP_supd F st LA LBL _ m m5 HP AOK PR05w XDOM).
    (* ---- the site's post ---- *)
    destruct (SREP_INF_TIN _ _ _ _ _ _ SREP5) as (TIN5 & TINR).
    pose proof CUR5 as (_ & AI5 & _ & _).
    exists u0, u1, u2, k1, k2, k3, k4, k5, k6, k7, u3, u4, u5, u6, FRR5, fc5, m5, frl.
    split; [reflexivity|]. split; [exact FRM5|]. split; [exact RCR|].
    split; [subst d5h; reflexivity|]. split; [unfold ZIS_TICKS_r2; unfold ZI2_TICKS in AN5; subst d5h; cbn; lia|].
    split; [clear - LFR; destruct frl as [|? [|? ?]]; cbn; [lia| lia| contradiction]|].
    split; [exact MC5|]. split; [exact PR05U|]. split; [exact CONS|].
    split; [exact AI5|]. split; [exact TIN5| exact TINR].
  Qed.
End ISyncSiteProof.
