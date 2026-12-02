(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a CalleeF6a GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA ShadowKitA BlkFactsKA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdDeflRepA ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Lemma bmapA_InDS : forall bl (LBL : list ablk3) b blk,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL b = Some blk -> In blk LBL.
Proof.
  induction bl as [|[b' x] bl IH]; intros LBL b blk E; [discriminate E|].
  destruct LBL as [|blk0 LBL]; [discriminate E|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA] in E.
  destruct (N.eqb b' b); [injection E as <-; left; reflexivity| right; exact (IH _ _ _ E)].
Qed.
Lemma blk_ivlsDS : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (ab3_addr blk, ab3_addr blk + ab3_size blk)) ->
  Forall P (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.blk_ivlsA L ids).
Proof.
  intros L ids P. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.blk_ivlsA.
  induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [exact (H b blk (or_introl eq_refl) E)| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. exact (H b' blk' (or_intror Hb') E').
Qed.
 
Lemma nodup_app_neqDS {T} : forall (l1 l2 : list T) x y, List.NoDup (l1 ++ l2) -> In x l1 -> In y l2 -> x <> y.
Proof.
  induction l1 as [|z l1 IH]; intros l2 x y ND H1 H2 E; [destruct H1|].
  cbn [app] in ND. apply NoDup_cons_iff in ND as [NI ND].
  destruct H1 as [<-|H1].
  - subst y. apply NI. apply in_or_app. right. exact H2.
  - exact (IH l2 x y ND H1 H2 E).
Qed.
 
Lemma ck_tabs_of_globSA {rc : runConstT} : forall m,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.glob_shz_tabA m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.ck_tabs_shz0 m.
Proof.
  intros m G. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.ck_tabs_shz0.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS.
  repeat match goal with |- _ /\ _ => split end;
    (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.glob_shz0A;
       [exact G
       | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.row_in_of_existsb; vm_compute; reflexivity
       | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.relro_globA; lia
       | reflexivity]).
Qed.
 
Lemma adler_of_srepSA {rc : runConstT} : forall m L HA pv z ds,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA m L HA pv z ds ->
  rw_cells psegsAUS m (pv + AddrAUS.o_z_stream__adler) [C8 (wz (zs_adler z))] /\ 0 <= zs_adler z < 2^64.
Proof.
  intros m L HA pv z ds SR.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_hz,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA0_hz,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_at_hz in SR.
  destruct SR as (ds' & _ & (S & p & gh & ZS & _) & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.zsrepA in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & ADL & _ & _ & _ & _ & ADR & _).
  split; [exact ADL| exact ADR].
Qed.
Section DsdPreSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation LBa := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa.
   
  Lemma slc_blkDS : forall F RNG st LA LBL m b, AHEAPa (ac_L F) RNG st (LBa F LA LBL) m ->
    In b (ac_lb F ++ LA ++ LBL) -> forall P n, ab3_addr b <= P -> P + n <= ab3_addr b + ab3_size b -> 0 < n ->
    shz psegsAUS m P n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P n
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P n
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P n.
  Proof.
    intros F RNG st LA LBL m [[pb Ab] kb] HP Hb P n X1 X2 X3. unfold ab3_addr, ab3_size in X1, X2. cbn [fst snd] in X1, X2.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.BlkFactsKA.blk_factsK AI _ _ _ _ m pb Ab kb P n HP
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_LBa_l _ _ _ _ Hb) X1 X2 X3).
  Qed.
   
  Lemma dsd_callpreSA : forall F RNG (d : DS) s m c LA LBL errv (pv : Z) (ds : deflate_state) (bi : ablk3) lo sp
      (ra : word) (fc : bv 32),
    actx_siteA F -> fpA F RNG ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo librep hp AI F RNG d s m c LA LBL errv ->
    In bi (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) ->
    ab3_addr bi + 16 <= pv -> pv + 112 <= ab3_addr bi + ab3_size bi ->
    ac_lo F + 4096 = lo -> sp <= ac_sp F - 32 -> sp mod 16 = 0 -> ac_sp F - ARM_STACK_A + 16384 <= sp ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.zd_preA m lo (wz sp) ra fc
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.SD_STACK_A
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.stk_apartA
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL) pv ds lo (wz sp)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.zd_fpA RNG m
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL) pv ds (wz sp)
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.SD_STACK_A.
  Proof.
    intros F RNG d s m c LA LBL errv pv ds bi lo sp ra fc AOK FP MO INB BLO BHI LO1 SPT SP16 SPD RA FC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LRp & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN & _).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB0 & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HbiL : In bi (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left.
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_lib_arenaA _ _ INB). }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m bi HP HbiL) as (BR1 & BR2 & BR3).
    assert (BLB : forall b blk, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA ds) ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL b = Some blk ->
                  In blk (ac_lb F ++ LA ++ LBL)).
    { intros b blk Hb E. apply in_or_app; right; apply in_or_app; right. exact (bmapA_InDS _ _ _ _ E). }
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.zd_preA. rewrite MState.unsigned_lit by (unfold ARM_STACK_A in *; lia).
      split; [exact MI|]. split; [exact RT|].
      split.
      { destruct (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) STK0 ltac:(unfold ARM_STACK_A in *; lia)) as [X _].
        exact (proj2 (stk_split psegsAUS m (ac_lo F) lo sp X ltac:(unfold ARM_STACK_A in *; lia))). }
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.SD_STACK_A, ARM_STACK_A in *; lia|].
      split; [lia|]. split; [unfold HIGHMEM_LO in *; lia|]. split; [unfold ARM_STACK_A in *; lia|]. split; [exact SP16|].
      split; [| split; [exact RA| exact FC]].
      unfold stk_shz0 in *.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (ac_sp F - ARM_STACK_A) ARM_STACK_A);
        [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.SD_STACK_A, ARM_STACK_A in *; lia ..| exact SZS]. }
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.stk_apartA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA.
      rewrite MState.unsigned_lit by (unfold ARM_STACK_A in *; lia). constructor.
      - cbn [fst snd]. right. unfold ab3_addr, ab3_size in *. lia.
      - apply blk_ivlsDS. intros b blk Hb E. cbn [fst snd]. right.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m blk HP (BLB b blk Hb E)) as (_ & _ & X).
        lia. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.zd_fpA. rewrite MState.unsigned_lit by (unfold ARM_STACK_A in *; lia).
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMG6A_RLO,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMG6A_RLEN; exact FIMG|].
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMGSH6A_RLO,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMGSH6A_RLEN; exact FIMGS|].
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub;
              [exact FSTK| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.SD_STACK_A, ARM_STACK_A in *; lia
              | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.SD_STACK_A, ARM_STACK_A in *; lia]|].
    split.
    - intros P n X1 X2 X3. apply (slc_blkDS F RNG (psa_m s) LA LBL m bi HP HbiL P n); [lia| lia| exact X3].
    - intros b blk Hb E P n X1 X2 X3. apply (slc_blkDS F RNG (psa_m s) LA LBL m blk HP (BLB b blk Hb E) P n X1 X2 X3).
  Qed.
  

  Lemma dsd_dictSA : forall F RNG st m LA LBL (b3 bi : ablk3) (dp n pv lo sp : Z) (L : N -> option ablk3) (ds : deflate_state),
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> actx_siteA F ->
    In b3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.scr_tailA LA) -> dp = ab3_addr b3 + 16 ->
    0 <= n -> 16 + Z.max 1 n <= ab3_size b3 ->
    In bi (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) ->
    ab3_addr bi + 16 <= pv -> pv + 112 <= ab3_addr bi + ab3_size bi ->
    (forall b blk, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA ds) -> L b = Some blk -> In blk LBL) ->
    ac_lo F + 4096 <= lo ->
    0 < dp /\ (dp + n <= lo \/ sp <= dp)
    /\ (forall a, dp - 1 <= a < dp + n -> ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA pv a
                                         /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA L
                                                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA ds) a)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.slice_okA RNG m dp (Z.max 1 n).
  Proof.
    intros F RNG st m LA LBL b3 bi dp n pv lo sp L ds HP AOK IN3 EDP N0 N3 INB BLO BHI BLB LO.
    pose proof AOK as (A32 & ALO & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (IN3L : In b3 (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left.
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_scr_tailA _ _ IN3). }
    assert (INBL : In bi (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left.
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_lib_arenaA _ _ INB). }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m b3 HP IN3L) as (R31 & R32 & R33).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    unfold LBa, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa in ND.
    apply NoDup_app_remove_r in ND. rewrite map_app in ND. apply NoDup_app_remove_l in ND.
     
    assert (DIS : forall b, In b (LA ++ LBL) -> b <> b3 -> In b (ac_lb F ++ LA ++ LBL) ->
                  ab3_addr b + ab3_size b <= ab3_addr b3 \/ ab3_addr b3 + ab3_size b3 <= ab3_addr b).
    { intros b Hb NE HbL.
      assert (NEa : to_ablock b <> to_ablock b3).
      { intros E. apply NE. destruct b as [[pb Ab] kb], b3 as [[p3 A3] k3]. unfold to_ablock in E.
        injection E as E1 E2 E3. subst. reflexivity. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_LBa_l _ _ _ _ HbL)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_LBa_l _ _ _ _ IN3L) NEa) as DJ.
      destruct b as [[pb Ab] kb], b3 as [[p3 A3] k3]. cbn in DJ. unfold ab3_addr, ab3_size. cbn [fst snd]. exact DJ. }
    assert (NEI : bi <> b3).
    { intros E. subst bi.
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_scr_tailA LA) in ND.
      rewrite <- app_assoc, !map_app in ND.
      exact (nodup_app_neqDS _ _ _ _ ND (in_map _ _ _ INB)
               (in_or_app _ _ _ (or_introl (in_map _ _ _ IN3))) eq_refl). }
    assert (NEL : forall blk, In blk LBL -> blk <> b3).
    { intros blk Hb E. subst blk.
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_scr_tailA LA) in ND.
      rewrite <- app_assoc, !map_app, app_assoc in ND.
      exact (nodup_app_neqDS _ _ _ _ ND (in_or_app _ _ _ (or_intror (in_map _ _ _ IN3))) (in_map _ _ _ Hb) eq_refl). }
    pose proof (DIS bi (in_or_app _ _ _ (or_introl (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_lib_arenaA _ _ INB))) NEI INBL) as DB.
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ R31) as (_ & R3P & _).
    split; [unfold ab3_addr in *; lia|].
    split; [left; unfold ab3_addr, ab3_size in *; lia|].
    split.
    { intros a Ha. split.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA. intros Pa. unfold ab3_addr, ab3_size in *. lia.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA. intros (b & blk & Hb & E & Pa).
        pose proof (BLB b blk Hb E) as HbL.
        assert (HbL' : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact HbL).
        pose proof (DIS blk (in_or_app _ _ _ (or_intror HbL)) (NEL blk HbL) HbL') as D2.
        unfold ab3_addr, ab3_size in *. lia. }
    intros P k X1 X2 X3.
    apply (slc_blkDS F RNG st LA LBL m b3 HP IN3L P k); [| | exact X3]; unfold ab3_addr, ab3_size in *; lia.
  Qed.
End DsdPreSA.
