(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
Import -(notations) GzStateS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma rw_cells_mid37U : forall m A pre c post,
  rw_cells psegsUS m A (pre ++ c :: post) -> rw_cells psegsUS m (A + Z.of_nat (cells_size pre)) [c].
Proof.
  intros m A pre c post [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf as [Hwf1 Hwf2]. cbn [cells_wf] in Hwf2. destruct Hwf2 as [Hc Hpost].
  rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb as [Hb1 Hb2]. cbn [cells_bytes] in Hb2.
  apply bytes_at_app in Hb2 as [Hb2 Hb3].
  rewrite (cells_bytes_length pre Hwf1) in Hb2.
  split.
  - split; [cbn [cells_wf]; split; [exact Hc | exact I] | cbn [cells_bytes]; rewrite app_nil_r; exact Hb2].
  - eapply wr_at_sub; [exact Hw | lia |]. rewrite cells_size_app. cbn [cells_size]. lia.
Qed.

 
 
 
Lemma rw_cells_split37U : forall m A cs1 cs2,
  rw_cells psegsUS m A (cs1 ++ cs2) -> rw_cells psegsUS m A cs1 /\ rw_cells psegsUS m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2 [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf as [W1 W2]. rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb as [B1 B2].
  rewrite (cells_bytes_length cs1 W1) in B2. rewrite cells_size_app in Hw.
  split; (split; [split; assumption|]); (eapply wr_at_sub; [exact Hw | lia | lia]).
Qed.

Lemma rw_cells_join37U : forall m A cs1 cs2,
  rw_cells psegsUS m A cs1 -> rw_cells psegsUS m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells psegsUS m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 [[W1 B1] (H0 & H1 & H2)] [[W2 B2] (K0 & K1 & K2)].
  split.
  - split; [apply cells_wf_app; split; assumption|].
    rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite (cells_bytes_length cs1 W1). exact B2.
  - rewrite cells_size_app, Nat2Z.inj_add. split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z.ltb_spec i (Z.of_nat (cells_size cs1))) as [L|L].
    + apply H2. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply K2. lia.
Qed.

Lemma rw_cells_mid_set37U : forall m m' A pre c c' post W,
  rw_cells psegsUS m A (pre ++ c :: post) -> munch W m m' -> wmono psegsUS m m' ->
  disjoint_from W A (Z.of_nat (cells_size pre)) ->
  disjoint_from W (A + Z.of_nat (cells_size pre) + Z.of_nat (csize c)) (Z.of_nat (cells_size post)) ->
  rw_cells psegsUS m' (A + Z.of_nat (cells_size pre)) [c'] -> csize c' = csize c ->
  rw_cells psegsUS m' A (pre ++ c' :: post).
Proof.
  intros m m' A pre c c' post W H MU WM D1 D2 C' SZ.
  apply rw_cells_split37U in H as [H1 H2]. change (c :: post) with ([c] ++ post) in H2.
  apply rw_cells_split37U in H2 as [_ H3]. cbn [cells_size] in H3. rewrite Nat.add_0_r in H3.
  apply rw_cells_join37U; [eapply rw_cells_transport; [exact H1 | exact MU | exact WM | exact D1]|].
  change (c' :: post) with ([c'] ++ post). apply rw_cells_join37U; [exact C'|].
  cbn [cells_size]. rewrite Nat.add_0_r, SZ.
  eapply rw_cells_transport; [exact H3 | exact MU | exact WM | exact D2].
Qed.

Lemma rw_cells_merge37U : forall m A cs, rw_cells psegsUS m A cs -> rw_cells psegsUS m A [CB (cells_size cs) (cells_bytes cs)].
Proof.
  intros m A cs [[Hwf Hb] Hw]. split; [split|].
  - cbn [cells_wf cell_wf]. split; [apply cells_bytes_length; exact Hwf | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hb.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact Hw.
Qed.

Lemma disjoint_outside37U : forall W a, disjoint_from W a 1 -> outside W a.
Proof. induction W as [|[l h] W IH]; cbn; [tauto|]. intros a [D1 D2]. split; [lia | apply IH; exact D2]. Qed.

Lemma nodup_map_app37U : forall {A B : Type} (f : A -> B) (l1 l2 : list A) x y,
  List.NoDup (map f (l1 ++ l2)) -> In x l1 -> In y l2 -> f x <> f y.
Proof.
  intros A B f l1 l2 x y. induction l1 as [|a l1 IH]; cbn; [tauto|].
  intros ND [<-|Hx] Hy; inversion ND as [|b l ND1 ND2]; subst.
  - intros E. apply ND1. rewrite E. apply in_map. apply in_or_app. right. exact Hy.
  - exact (IH ND2 Hx Hy).
Qed.

 


 
Section HFrames37U.
  Context {rc : runConstT}.

  Lemma aef_cells_h37U : forall W m m' (d : DS), munch W m m' -> wmono psegsUS m m' ->
    (forall A n, AddrUS.img_lo <= A -> A + n <= AddrUS.img_hi -> 0 <= n -> disjoint_from W A n) ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d.
  Proof using.
    intros W m m' d MU WM DI (A1 & A2 & A3 & rest & LR & A4). unfold PAEF_BLOCK, PAEF_EXT in *.
    split; [| split; [| split]].
    - eapply rw_cells_transport; [exact A1| exact MU| exact WM| apply DI; cbn; lia].
    - eapply rw_cells_transport; [exact A2| exact MU| exact WM| apply DI; cbn; lia].
    - eapply rw_cells_transport; [exact A3| exact MU| exact WM| apply DI; cbn; lia].
    - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
      change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096.
      apply DI; cbn; lia.
  Qed.

  Lemma stdout_file_h37U : forall W m m' so, munch W m m' -> wmono psegsUS m m' ->
    (forall A n, AddrUS.img_lo <= A -> A + n <= AddrUS.img_hi -> 0 <= n -> disjoint_from W A n) ->
    stdout_file m so -> stdout_file m' so.
  Proof using.
    intros W m m' so MU WM DI (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
    exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
    - eapply rw_cells_transport; [exact F1| exact MU| exact WM| apply DI; cbn; lia].
    - eapply rw_cells_transport; [exact F3| exact MU| exact WM| apply DI; cbn; lia].
  Qed.

  Lemma stdout_ptr_cells_h37U : forall W m m', munch W m m' -> wmono psegsUS m m' ->
    (forall A n, AddrUS.img_lo <= A -> A + n <= AddrUS.img_hi -> 0 <= n -> disjoint_from W A n) ->
    stdout_ptr_cells m -> stdout_ptr_cells m'.
  Proof using.
    intros W m m' MU WM DI UU. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UU as [U1 U2]. split.
    - eapply rw_cells_transport; [exact U1| exact MU| exact WM| apply DI; cbn; lia].
    - eapply rw_cells_transport; [exact U2| exact MU| exact WM| apply DI; cbn; lia].
  Qed.

  Lemma prelro_cells0_h37U : forall W m m', munch W m m' ->
    (forall A n, AddrUS.img_lo <= A -> A + n <= AddrUS.img_hi -> 0 <= n -> disjoint_from W A n) ->
    prelro_cells0 m -> prelro_cells0 m'.
  Proof using.
    intros W m m' MU DI UR a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (UR a Ha).
    apply MU. unfold wz. rewrite unsigned_lit by lia. apply disjoint_outside37U. apply DI; lia.
  Qed.

  Lemma sys_cells_h37U : forall W m m' (z : SysState.sysS), munch W m m' -> wmono psegsUS m m' ->
    (forall A n, AddrUS.img_lo <= A -> A + n <= AddrUS.img_hi -> 0 <= n -> disjoint_from W A n) ->
    TrampSysStmtSU.sys_cells m z -> TrampSysStmtSU.sys_cells m' z.
  Proof using.
    intros W m m' z MU WM DI SC.
    unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
    destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WF).
    pose proof WF as (_ & _ & LF & _ & _ & LL & LP & LC & _).
    assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. }
    assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
    unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
    split; [| split; [| split; [| split; [| split]]]].
    - eapply rw_cells_transport; [exact S1| exact MU| exact WM| apply DI; cbn; lia].
    - eapply rw_cells_transport; [exact S2| exact MU| exact WM|]. apply DI;
        rewrite ?cells_size_app, ?C4L, ?CDL, ?LF, ?LL, ?LP, ?LC; unfold SysState.NFD; cbn; lia.
    - eapply rw_cells_transport; [exact S3| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 by reflexivity.
      apply DI; cbn; lia.
    - eapply rw_cells_transport; [exact S4| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 by (vm_compute; reflexivity).
      apply DI; cbn; lia.
    - exists junk. eapply rw_cells_transport; [exact S5| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 4096 junk])) with 4096 by reflexivity. apply DI; cbn; lia.
    - exact WF.
  Qed.

  Lemma sbufs_cellsS_h37U : forall W m m', munch W m m' -> wmono psegsUS m m' ->
    (forall A n, AddrUS.img_lo <= A -> A + n <= AddrUS.img_hi -> 0 <= n -> disjoint_from W A n) ->
    sbufs_cellsSU m -> sbufs_cellsSU m'.
  Proof using.
    intros W m m' MU WM DI ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)).
    unfold sbufs_cellsSU. unfold SU_SC_IO, SU_SC_FILE, SU_SC_ASTR, SU_SER_WIN in *.
    split; [| split; [| split]].
    - exists io. eapply rw_cells_transport; [exact B1| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 by (vm_compute; reflexivity). apply DI; cbn; lia.
    - exists fb. eapply rw_cells_transport; [exact B2| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 by (vm_compute; reflexivity). apply DI; cbn; lia.
    - exists sa. eapply rw_cells_transport; [exact B3| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity). apply DI; cbn; lia.
    - exists sw. eapply rw_cells_transport; [exact B4| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 by (vm_compute; reflexivity). apply DI; cbn; lia.
  Qed.

   
  Lemma arena_chain_h37U : forall W m m' head ar LA, arena_chain psegsUS m head ar LA -> munch W m m' -> wmono psegsUS m m' ->
    (forall b, In b LA -> 16 <= blk_size b -> disjoint_from W (blk_addr b) 16) -> arena_chain psegsUS m' head ar LA.
  Proof using.
    intros W m m' head ar LA CH MU WM HD. revert head LA CH HD.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH HD; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
    exists next. split.
    - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|].
      exact (HD (b', A, sz) (or_introl eq_refl) ltac:(cbn; lia)).
    - apply IH; [exact CH'|]. intros b0 Hb0. apply HD. right. exact Hb0.
  Qed.

   
  Lemma scratch_ok_h37U : forall W m m' (d d' : DS) LA, scratch_ok m d LA -> d_t d' = d_t d -> munch W m m' -> wmono psegsUS m m' ->
    disjoint_from W (PDSL_STATICS + 8) 32 ->
    (forall b, In b LA -> forall A n, blk_addr b <= A -> A + n <= blk_addr b + blk_size b -> 0 <= n -> disjoint_from W A n) ->
    scratch_ok m' d' LA.
  Proof using.
    intros W m m' d d' LA (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SC & J1 & J2 & J3)
      ET MU WM DST HB.
    unfold scratch_ok. rewrite ET. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
    exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
    assert (I1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (I2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (I3 : In (p3, A3, 32784) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    split; [eapply rw_cells_transport; [exact SC| exact MU| exact WM| exact DST]|].
    split. { eapply rw_cells_transport; [exact J1| exact MU| exact WM|]. rewrite PA_fr_lib.cells_size_CB1, PA_fr_lib.Z_of_nat_8192.
             apply (HB _ I1); cbn; lia. }
    split. { eapply rw_cells_transport; [exact J2| exact MU| exact WM|]. rewrite PA_fr_lib.cells_size_CB1, PA_fr_lib.Z_of_nat_16384.
             apply (HB _ I2); cbn; lia. }
    eapply rw_cells_transport; [exact J3| exact MU| exact WM|]. rewrite PA_fr_lib.cells_size_CB1, PA_fr_lib.Z_of_nat_32768.
    apply (HB _ I3); cbn; lia.
  Qed.
End HFrames37U.

 


 
Section HStore37U.
  Context {rc : runConstT}.
  Lemma minvnl_hstore37U : forall hp F (d : DS) hs s m m' c LA LBL errv W,
    suactx_ok F -> MemInvSUcNL hp F d s m c LA LBL errv ->
    munch W m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
    Forall (fun iv : Z * Z => exists k, In k LBL /\ blk_addr k <= fst iv /\ snd iv <= blk_addr k + blk_size k) W ->
    vm_rel hp (ac_pay F) (ac_cfg F) (sd_h d hs) c -> vm_wf (sd_h d hs) ->
     
    (forall i g, (i < 16)%N -> h_p (nthN i hs h_empty) = Some (ZO_gz g) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps d) g) ->
    MemInvSUcNL hp F (sd_h d hs) s m' c LA LBL errv.
  Proof using.
    intros hp F d hs s m m' c LA LBL errv W AOK
      (V & REL & WF & CH & SCR & HP & CB & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MI & ST & AUX
       & LASTC) MU WM MI' FW REL' WF' GZB'.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (KB : forall k, In k LBL -> 0 < blk_addr k /\ blk_addr k + blk_size k <= ATOP
                   /\ (blk_addr k + blk_size k <= AddrUS.img_lo \/ AddrUS.img_hi <= blk_addr k)).
    { intros k Hk. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                                 ltac:(apply in_or_app; right; apply in_or_app; right; exact Hk)) as (R1 & _ & R3 & R4 & R5).
      lia. }
    assert (DJ : forall A n, (forall k, In k LBL -> A + n <= blk_addr k \/ blk_addr k + blk_size k <= A) -> disjoint_from W A n).
    { intros A n HA. clear - FW HA. induction W as [|[l h] W IH]; cbn; [exact I|].
      inversion FW as [|iv W' F1 F2]; subst. destruct F1 as (k & Hk & K1 & K2). cbn in K1, K2.
      split; [destruct (HA k Hk); lia | apply IH; exact F2]. }
    assert (DI : forall A n, AddrUS.img_lo <= A -> A + n <= AddrUS.img_hi -> 0 <= n -> disjoint_from W A n).
    { intros A n H1 H2 H3. apply DJ. intros k Hk. destruct (KB k Hk) as (K1 & K2 & [K3|K3]); lia. }
    assert (DS : forall A n, ATOP <= A -> disjoint_from W A n).
    { intros A n H1. apply DJ. intros k Hk. destruct (KB k Hk) as (K1 & K2 & _). right. lia. }
    assert (DB : forall b A n, In b (ac_lb F ++ LA) -> blk_addr b <= A -> A + n <= blk_addr b + blk_size b -> 0 <= n ->
                 disjoint_from W A n).
    { intros b A n Hb H1 H2 H3. apply DJ. intros k Hk.
      assert (NE : blk_id b <> blk_id k).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite app_assoc in ND.
        exact (nodup_map_app37U blk_id _ _ b k ND Hb Hk). }
      destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ b k HP
                  ltac:(rewrite app_assoc; apply in_or_app; left; exact Hb)
                  ltac:(apply in_or_app; right; apply in_or_app; right; exact Hk) NE); lia. }
    split.
    { unfold VAT in *. eapply rw_cells_transport; [exact V | exact MU | exact WM |]. rewrite vcells_size. apply DS.
      unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *. lia. }
    split; [exact REL'|]. split; [exact WF'|].
    split.
    { change (d_arena (sd_h d hs)) with (d_arena d). eapply arena_chain_h37U; [exact CH | exact MU | exact WM |].
      intros b Hb HS. apply (DB b); [apply in_or_app; right; exact Hb | lia | lia | lia]. }
    split.
    { eapply scratch_ok_h37U; [exact SCR | reflexivity | exact MU | exact WM | apply DI; unfold PDSL_STATICS; cbn; lia |].
      intros b Hb A n H1 H2 H3. exact (DB b A n ltac:(apply in_or_app; right; exact Hb) H1 H2 H3). }
    split.
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP | exact MU | exact WM |].
      eapply Forall_impl; [| exact FW]. intros [l h] (k & Hk & K1 & K2). right. right. exists k.
      split; [apply in_or_app; right; apply in_or_app; right; exact Hk | cbn in *; lia]. }
    split; [exact CB|].
    split; [exact (aef_cells_h37U W m m' d MU WM DI AEF)|].
    split; [exact (stdout_file_h37U W m m' _ MU WM DI SO)|].
    split.
    { change (d_prog (sd_h d hs)) with (d_prog d). eapply bytes_at_transport; [exact PAY | exact MU |].
      apply (DB (ac_buf F)); [apply in_or_app; left; exact INB | unfold zlength in *; lia
                             | rewrite PA_fr_lib.to_bytes_length; unfold zlength in *; lia | lia]. }
    split.
    { change (d_cfg (sd_h d hs)) with (d_cfg d). eapply bytes_at_transport; [exact CFG | exact MU |].
      apply (DB (ac_buf F)); [apply in_or_app; left; exact INB | exact IB1
                             | rewrite PA_fr_lib.to_bytes_length; unfold zlength in *; lia | lia]. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply rw_cells_transport; [exact ERR | exact MU | exact WM | apply DI; unfold RERRNO, RATP; cbn; lia]|].
    split; [exact (stdout_ptr_cells_h37U W m m' MU WM DI UP)|].
    split; [exact (prelro_cells0_h37U W m m' MU DI UR)|].
    split; [change (d_t (sd_h d hs)) with (d_t d); exact (sys_cells_h37U W m m' _ MU WM DI SYS)|].
    split; [exact (sbufs_cellsS_h37U W m m' MU WM DI SB)|].
    split; [exact MI'|].
    split; [eapply stk_transport_disjoint; [exact ST | exact MU | exact WM | apply DS; lia]|].
    

    split; [| lazymatch goal with
              | |- _ /\ _ =>
                  split; [exact GZB' |
                    (destruct LASTC as (_ & (sa0 & RA & AK)); exists sa0; split; [| exact AK];
                     eapply rw_cells_transport; [exact RA | exact MU | exact WM |];
                     replace (Z.of_nat (cells_size [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 40001 sa0])) with 40001
                       by (vm_compute; reflexivity);
                     apply DI; unfold SU_SC_ASTR; cbn; lia)]
              | _ => exact GZB'
              end].
    eapply rauxv_ok_frame; [exact AUX | exact MU | exact WM |].
    pose proof AUX as (av & vs & r & rnd & _ & _ & _ & AB & _).
    eapply Forall_impl; [| exact FW]. intros [l h] (k & Hk & K1 & K2). cbn in *.
    destruct (KB k Hk) as (K3 & K4 & [K5|K5]); unfold RAUXV_CELL; split; lia.
  Qed.
End HStore37U.

 


 
Section GzWant37U.
  Context {rc : runConstT}.
  Variable gd : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gi : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.

  Lemma gzrep_cells37U : forall m L p g, GzStateP.gzrep psegsUS gd gi m L p g ->
    rw_cells psegsUS m (p + 24) [GzStateP.c4 (gz_mode g)] /\ rw_cells psegsUS m (p + 40) [GzStateP.c4 (gz_size g)]
    /\ rw_cells psegsUS m (p + 44) [GzStateP.c4 (gz_want g)] /\ rw_cells psegsUS m (p + 120) [GzStateP.c4 (gz_err g)]
    /\ (exists ma, rw_cells psegsUS m (p + 128) [GzStateP.c8 ma])
    /\ GzStateP.blk_is L (gz_self g) p 248 /\ 0 <= p /\ p + 248 <= 2^64 /\ gz_ranges g
    /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE).
  Proof using.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    pose proof (rw_cells_bound psegsUS _ _ _ Hc) as [B0 B1].
    cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in B1.
    unfold GzStateP.gz_cells in Hc.
    split; [exact (rw_cells_mid37U m p [_; _; _; _] _ _ Hc)|].
    split; [exact (rw_cells_mid37U m p [_; _; _; _; _; _; _] _ _ Hc)|].
    split; [exact (rw_cells_mid37U m p [_; _; _; _; _; _; _; _] _ _ Hc)|].
    split; [exact (rw_cells_mid37U m p [_; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _] _ _ Hc)|].
    split; [exists ma; exact (rw_cells_mid37U m p [_; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _]
                                _ _ Hc)|].
    split; [exact Hs|]. split; [exact B0|]. split; [lia|]. split; [exact Hr | exact Hm].
  Qed.

  Lemma gzrep_set_want_munch37U : forall m m' L p g v,
    GzStateP.GZ_DEFREP_HEAP_FRAME psegsUS gd -> GzStateP.GZ_INFREP_HEAP_FRAME psegsUS gi ->
    GzStateP.gzrep psegsUS gd gi m L p g -> gz_u32 v ->
    (forall b k, In b (gz_blks g) -> L b = Some k -> 0 <= blk_addr k /\ blk_addr k + blk_size k <= 2^64) ->
    munch [(p + 44, p + 48)] m m' -> wmono psegsUS m m' -> rw_cells psegsUS m' (p + 44) [GzStateP.c4 v] ->
    GzStateP.gzrep psegsUS gd gi m' L p (gz_set_want v g).
  Proof using.
    intros m m' L p g v FDH FIH
      (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
       Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) Hv HR MU WM HW.
    pose proof (rw_cells_bound psegsUS _ _ _ Hc) as [B0 B1].
    cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in B1.
    assert (AG : forall a, 0 <= a < 2^64 -> ~ (p + 44 <= a < p + 48) -> m' (wa a) = m (wa a)).
    { intros a R N. apply MU. rewrite wa_unsigned by lia. cbn. split; [exact N | exact I]. }
    assert (EB : forall b0, In b0 (GzStateP.gz_owned g) -> In b0 (gz_blks g)).
    { intros b0 H0. change (gz_blks g) with (gz_self g :: GzStateP.gz_owned g). right. exact H0. }
    assert (AW : forall b0 k a, In b0 (GzStateP.gz_owned g) -> L b0 = Some k ->
                 blk_addr k <= a < blk_addr k + blk_size k -> m' (wa a) = m (wa a)).
    { intros b0 k a H0 Hk Hr2. pose proof (Hap b0 k H0 Hk) as HA. pose proof (HR b0 k (EB b0 H0) Hk) as [R1 R2].
      apply AG; lia. }
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|].
    split.
    {  
      change (GzStateP.gz_cells (gz_set_want v g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
        with (firstn 8 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
              ++ GzStateP.c4 v :: skipn 9 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
      change (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
        with (firstn 8 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
              ++ GzStateP.c4 (gz_want g) :: skipn 9 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
        in Hc.
      eapply rw_cells_mid_set37U; [exact Hc | exact MU | exact WM | | | exact HW | reflexivity].
      - cbn [firstn GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ
             disjoint_from]. split; [lia | exact I].
      - cbn [skipn firstn GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8 Nat.add Z.of_nat Pos.of_succ_nat
             Pos.succ disjoint_from]. split; [lia | exact I]. }
    do 4 (split; [assumption|]).
    split. { revert Hr Hv. unfold gz_ranges. cbn -[gz_u32 gz_s32 gz_s64]. tauto. }
    split.
    { change (GzStateP.gzrest psegsUS gd gi m' L p (gz_set_want v g) pa ma ia oa)
        with (GzStateP.gzrest psegsUS gd gi m' L p g pa ma ia oa).
      destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
      split; [exact Hpb|].
      split.
      { destruct Hpb as (k & Hk & HA & Hn). apply (GzStateP.rw_cells_agree psegsUS m m' pa _ Hpc WM). intros a Hr2.
        apply (AW _ k a (GzStateP.in_owned_path g) Hk). cbn [cells_size csize] in Hr2. lia. }
      split.
      { unfold GzStateP.msg_ok in *. destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|].
        destruct Hmsg as (He & (k & Hk & HA & Hn) & Hc2). split; [exact He|]. split; [exists k; auto|].
        apply (GzStateP.rw_cells_agree psegsUS m m' ma _ Hc2 WM). intros a Hr2.
        apply (AW b k a (GzStateP.in_owned_msg g b s Em) Hk). cbn [cells_size csize] in Hr2. lia. }
      split.
      { intros Hb2. destruct (Hbuf Hb2) as [Hi Ho]. split.
        - apply (GzStateP.buf_ok_agree psegsUS m m' L _ _ _ _ Hi WM). intros b s k a E Hk Hr2.
          exact (AW b k a (GzStateP.in_owned_in g b s E) Hk Hr2).
        - apply (GzStateP.buf_ok_agree psegsUS m m' L _ _ _ _ Ho WM). intros b s k a E Hk Hr2.
          exact (AW b k a (GzStateP.in_owned_out g b s E) Hk Hr2). }
      { unfold GzStateP.gz_strm_ok in *. destruct (gz_strm g) as [|z ds|z st0] eqn:Es; [exact I| |].
        - destruct Hst as [Hd Hk0]. split; [|exact Hk0].
          apply (FDH m m' L L (p + 136) z ds Hd); [intros; reflexivity | exact WM |].
          intros a [Hz|(b0 & k & Hb0 & Hk2 & Hr2)].
          + apply AG; unfold GzStateP.gz_zs_kept in Hz; lia.
          + assert (Ho : In b0 (GzStateP.gz_owned g)) by (apply GzStateP.in_owned_strm; rewrite Es; exact Hb0).
            exact (AW b0 k a Ho Hk2 Hr2).
        - apply (FIH m m' L L (p + 136) z st0 Hst); [intros; reflexivity | exact WM |].
          intros a [Hz|(b0 & k & Hb0 & Hk2 & Hr2)].
          + apply AG; unfold GzStateP.gz_zs_kept in Hz; lia.
          + assert (Ho : In b0 (GzStateP.gz_owned g)) by (apply GzStateP.in_owned_strm; rewrite Es; exact Hb0).
            exact (AW b0 k a Ho Hk2 Hr2). } }
    split; [exact Hb|]. split; [exact Hm|]. exact Hap.
  Qed.
End GzWant37U.

 
 
 

Lemma In_set_nth37U : forall {A : Type} (l : list A) n v x, In x (set_nth n l v) -> x = v \/ In x l.
Proof.
  intros A l. induction l as [|a l IH]; intros [|n] v x H; cbn in H |- *; try tauto.
  - destruct H as [<-|H]; [left; reflexivity | right; right; exact H].
  - destruct H as [<-|H]; [right; left; reflexivity|].
    destruct (IH n v x H) as [E|E]; [left; exact E | right; right; exact E].
Qed.

 
Lemma ztinv_refile37U : forall (d d' : DS) i e', ZtInvU.ztinv d -> d_t d' = d_t d -> d_h d' = set_nthN i (d_h d) e' ->
  (forall z ds, h_p e' <> Some (ZO_def z ds)) -> (forall z st, h_p e' <> Some (ZO_inf z st)) ->
  (forall g0, h_p e' = Some (ZO_gz g0) -> (gz_mode g0 = GZ_READ /\ h_n e' = DslZlibS.GZ_R)
                                          \/ (gz_mode g0 = GZ_WRITE /\ h_n e' = DslZlibS.GZ_W)) ->
  ZtInvU.ztinv d'.
Proof.
  intros d d' i e' (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z13) ET EH ND NI NG.
  assert (IN : forall e, In e (d_h d') -> e = e' \/ In e (d_h d)).
  { intros e He. rewrite EH, set_nthN_set_nth in He. exact (In_set_nth37U _ _ _ _ He). }
  destruct Z1 as [Z1a Z1b]. destruct Z8 as [Z8a Z8b]. destruct Z10 as [Z10a Z10b].
  unfold ZtInvU.ztinv, ZtInvU.HDR_IDS_FRESH, ZtInvU.IBUF_IDS, ZtInvU.DEF_GZHEAD_NUL, ZtInvU.INF_HEAD_IDS, ZtInvU.IHDR_VIEW,
    ZtInvU.INF_HEAD_FIT, ZtInvU.DEF_GZHEAD_XLEN, ZtInvU.HEAD_ROLES, ZtInvU.INF_CAR, ZtInvU.WIN_BYTES, ZtInvU.DEF_HDRP,
    ZtInvU.GZ_SLOT_MODE, ZtInvU.ZT_ERRNO_RANGE in *.
  destruct Z13 as [Z13a Z13b].
  rewrite ET.
  repeat match goal with |- _ /\ _ => split end.
  all: first [ assumption
             | (intros e g0 He Hp; destruct (IN e He) as [->|He']; [exact (NG g0 Hp) | exact (Z12 e g0 He' Hp)])
             | intros e z x He Hp; destruct (IN e He) as [->|He'];
               [ exfalso; first [exact (ND z x Hp) | exact (NI z x Hp)]
               | first [ exact (Z3 e z x He' Hp) | exact (Z4 e z x He' Hp) | exact (Z6 e z x He' Hp)
                       | exact (Z7 e z x He' Hp) | exact (Z8a e z x He' Hp) | exact (Z8b e z x He' Hp)
                       | exact (Z9 e z x He' Hp) | exact (Z11 e z x He' Hp) ] ] ].
Qed.

Lemma hs_rel_set_nth37U : forall (hp : option DslZlibS.zobj -> Z -> Prop) (hs : list (handle DslZlibS.zobj)) cs i e' e0,
  hs_rel hp hs cs -> (forall c, h_rel hp (nth i hs e0) c -> h_rel hp e' c) -> hs_rel hp (set_nth i hs e') cs.
Proof.
  intros hp hs. induction hs as [|e hs IH]; intros [|c cs] [|i] e' e0 R K; cbn in R |- *; try tauto.
  - destruct R as [R1 R2]. split; [apply K; exact R1 | exact R2].
  - destruct R as [R1 R2]. split; [exact R1 | exact (IH cs i e' e0 R2 K)].
Qed.

Lemma vm_wf_sd_h37U : forall (d : DS) hs, vm_wf d -> length hs = 16%nat ->
  Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> vm_wf (sd_h d hs).
Proof. intros d hs W L F. destruct d. destruct W. constructor; cbn in *; assumption. Qed.

Lemma mf_sd_pc_h37U : forall (d : DS) x hs, d_pc d <= x <= d_fe d -> mf 0 d (sd_h (sd_pc d x) hs).
Proof. intros d x hs R. destruct d. constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.

Lemma mf_sd_pc37U : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d. constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.

Lemma zt_eta37U : forall t, DslZlibS.zt_set_errno (DslZlibS.zt_set_sys t (DslZlibS.zt_sys t)) (DslZlibS.zt_errno t) = t.
Proof. intros t. destruct t. reflexivity. Qed.

Lemma vm_rel_sd_h37U : forall hp PAY CFG (d : DS) hs c,
  vm_rel hp PAY CFG d c -> hs_rel hp hs (mv_h c) -> vm_rel hp PAY CFG (sd_h d hs) c.
Proof. intros hp PAY CFG d hs c R H. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.

Lemma nodup_app_r37U : forall {A : Type} (l1 l2 : list A), List.NoDup (l1 ++ l2) -> List.NoDup l2.
Proof. intros A l1 l2. induction l1 as [|a l1 IH]; cbn; intros H; [exact H | inversion H; subst; apply IH; assumption]. Qed.

Lemma mod64_mod32_37U : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. apply Z.mod_mod_divide. exists (2^32). reflexivity. Qed.

Lemma lrem_incl37U : forall b bl LBL x, In x (LibBlkMap.lrem b bl LBL) -> In x LBL.
Proof.
  intros b bl. induction bl as [|[i pn] bl IH]; intros [|blk LBL] x H; cbn in H; try exact H.
  destruct (i =? b)%N; [right; exact H|]. destruct H as [<-|H]; [left; reflexivity | right; exact (IH LBL x H)].
Qed.

Lemma lrems_incl37U : forall F bl LBL x, In x (LibBlkMap.lrems F bl LBL) -> In x LBL.
Proof. induction F as [|b F IH]; intros bl LBL x H; cbn in H; [exact H|]. exact (lrem_incl37U _ _ _ _ (IH _ _ _ H)). Qed.

Lemma nodup_lrem37U : forall b bl LBL, LibBlkMap.lbl_rel bl LBL -> List.NoDup (map blk_id LBL) ->
  List.NoDup (map blk_id (LibBlkMap.lrem b bl LBL)).
Proof.
  intros b bl LBL Hr ND. destruct (LibBlkMap.bmap bl LBL b) as [k|] eqn:E.
  - pose proof (LibBlkMap.lrem_perm b bl LBL k Hr E) as P.
    apply (Permutation_map blk_id) in P. pose proof (Permutation_NoDup (Permutation_sym P) ND) as ND2.
    inversion ND2; assumption.
  - rewrite (LibBlkMap.lrem_none b bl LBL Hr E). exact ND.
Qed.

 
Lemma lrems_apart37U : forall F bl LBL b k k', LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) ->
  List.NoDup (map blk_id LBL) -> In b F -> LibBlkMap.bmap bl LBL b = Some k ->
  In k' (LibBlkMap.lrems F bl LBL) -> blk_id k' <> blk_id k.
Proof.
  induction F as [|b0 F IH]; intros bl LBL b k k' Hr ND NB HF Hm Hk'; [destruct HF|]. cbn in Hk'.
  destruct (N.eq_dec b b0) as [->|NE].
  - pose proof (LibBlkMap.lrem_perm b0 bl LBL k Hr Hm) as P.
    apply (Permutation_map blk_id) in P. pose proof (Permutation_NoDup (Permutation_sym P) NB) as ND2. cbn in ND2.
    inversion ND2 as [|x l NI ND3]; subst.
    intros E. apply NI. rewrite <- E. apply in_map. exact (lrems_incl37U _ _ _ _ Hk').
  - destruct HF as [E|HF]; [exfalso; apply NE; symmetry; exact E|].
    eapply (IH (LibBlkMap.brem b0 bl) (LibBlkMap.lrem b0 bl LBL) b k k');
      [apply LibBlkMap.lrem_brem_rel; exact Hr | apply LibBlkMap.NoDup_brem; exact ND | apply nodup_lrem37U; assumption
      | exact HF | | exact Hk'].
    rewrite LibBlkMap.brem_remove. rewrite LibBlkMap.bmap_rem; [exact Hm | exact ND | exact NE | exact Hr].
Qed.

 
 
 
Section Pres37b.
  Context {rc : runConstT}.
  Lemma presS_heap37U : forall F (Wn : Z -> Prop) s L LBL m m' W,
    RHEAP s (ac_lb F ++ L ++ LBL) m -> suactx_ok F -> munch W m m' -> wmono psegsUS m m' ->
    Forall (fun iv : Z * Z => exists k, In k LBL /\ blk_addr k <= fst iv /\ snd iv <= blk_addr k + blk_size k) W ->
    presSU F Wn m m'.
  Proof using.
    intros F Wn s L LBL m m' W HP AOK MU WM FW a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    assert (KO : forall k, In k LBL -> ~ (blk_addr k <= a < blk_addr k + blk_size k)).
    { intros k Hk Hr.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                    ltac:(apply in_or_app; right; apply in_or_app; right; exact Hk)) as (R1 & _ & R3 & R4 & R5).
      unfold pclientSU, PRELRO_LO, GLOBALS_TOP, ARM_STACK_SU, SU_DS_FRAME in *.
      destruct HC as [[H1 H2]|[(b & Hb & Hr2)|[H3 H4]]]; [lia| |lia].
      assert (NE : blk_id b <> blk_id k).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
        exact (nodup_map_app37U blk_id _ _ b k ND Hb ltac:(apply in_or_app; right; exact Hk)). }
      destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ b k HP ltac:(apply in_or_app; left; exact Hb)
                  ltac:(apply in_or_app; right; apply in_or_app; right; exact Hk) NE); lia. }
    clear - FW KO. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst.
    destruct F1 as (k & Hk & K1 & K2). cbn in K1, K2. split; [intros R; apply (KO k Hk); lia | apply IH; exact F2].
  Qed.

  Lemma presS_win37U : forall F (Wn : Z -> Prop) st L (Wl : list (Z * Z)) m m',
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_sp F - SU_DS_FRAME ->
    munch Wl m m' -> wmono psegsUS m m' ->
    Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> Wn a /\ ac_sp F - SU_DS_FRAME <= a) Wl ->
    presSU F Wn m m'.
  Proof using.
    intros F Wn st L Wl m m' HP SPA MU WM FW a Ha HC. pose proof ATOP_lo as AL.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_sp F - SU_DS_FRAME \/ ~ Wn x) -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst.
      cbn in F1. split; [| apply IH; exact F2]. intros R. destruct (F1 x R) as [F3 F4].
      destruct Hx as [Hx|Hx]; [lia | exact (Hx F3)]. }
    apply OUT. unfold pclientSU, PRELRO_LO, GLOBALS_TOP, SU_DS_FRAME in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [right; exact H2| |].
    - left. destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
      lia.
    - left. lia.
  Qed.

   
  Lemma rw_cells_presS37U : forall F (W : Z -> Prop) (m m' : mem) A cs,
    rw_cells psegsUS m A cs -> presSU F W m m' -> ac_sp F - SU_DS_FRAME <= A ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ W a) -> rw_cells psegsUS m' A cs.
  Proof using.
    intros F W m m' A cs [[Hwf HB] HW0] PR LoA NW. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2'. exact Hi.
  Qed.

  Lemma rw_cells_nil37U : forall m A, 0 <= A <= 2^64 -> rw_cells psegsUS m A [].
  Proof using.
    intros m A HA. split.
    - split; [exact I| apply bytes_at_nil; lia].
    - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
  Qed.
End Pres37b.
