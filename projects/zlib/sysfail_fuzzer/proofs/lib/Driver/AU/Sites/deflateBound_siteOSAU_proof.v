(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState PropExec FP Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA StdioFilesA ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_hsiteS LibRepA ShadowKitA A_u32 ASpKitSAU ASpPresSAU A_zallocA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdDeflRepA ZdStmtA A_dbStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import deflateBound_siteOSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Lemma pay_arena_InSAU : forall (b : ablk3) LA, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA LA) -> In b LA.
Proof.
  intros b LA H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA in H.
  rewrite <- (firstn_skipn (length LA - 4) LA). apply in_or_app. left. exact H.
Qed.

Lemma bmapA_InSAU : forall bl (LBL : list ablk3) b blk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL b = Some blk -> In blk LBL.
Proof.
  induction bl as [|[b' x] bl IH]; intros LBL b blk E; [discriminate E|].
  destruct LBL as [|blk0 LBL]; [discriminate E|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA] in E.
  destruct (N.eqb b' b); [injection E as <-; left; reflexivity| right; exact (IH _ _ _ E)].
Qed.

Lemma blk_ivlsSAU : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (ab3_addr blk, ab3_addr blk + ab3_size blk)) ->
  Forall P (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.blk_ivlsA L ids).
Proof.
  intros L ids P. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.blk_ivlsA.
  induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [exact (H b blk (or_introl eq_refl) E)| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. exact (H b' blk' (or_intror Hb') E').
Qed.

Section DBoundSiteSAUProof.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable gz_defrepA : mem -> (N -> option ablk3) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrepA : mem -> (N -> option ablk3) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinvA : mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA).

   
  Hypothesis BOUND : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dbStmt.deflateBound_stmtA.
  Hypothesis SREP_DA : forall m L HA pv z ds,
    srep_defA m L HA pv z ds <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA m L HA pv z ds.
  Hypothesis TREP_A : forall m t LA HA, trepA m t LA HA <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.trepA m t LA HA.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lib_lawsA LIB hp.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.


   
  Lemma blk_factsSAU : forall L RNG st LB m p A k P n,
    AHEAPa L RNG st LB m -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A k) LB ->
    A <= P -> P + n <= A + k -> 0 < n ->
    shz psegsAUS m P n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P n
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P n
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P n.
  Proof.
    intros L RNG st LB m p A k P n HA IN H1 H2 H3.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as (KQ & (BK & B0 & BT & BM) & BRNG & _ & ABS & _ & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRW & WRW)).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX in KQ.
    split; [| split; [| split]].
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShzHeapA.shz_of_ablock_any;
        [exact ABS| lia| lia| Z.div_mod_to_equations; lia| lia| lia| lia].
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win. split; [unfold amem_rng, SHB, HIGHMEM_LO; lia|].
      split; [lia|]. exists RLO, RHI. split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [lia|]. split; [lia|]. unfold shw. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS.
      replace (shadow_of RLO) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad RLO)
        by (unfold shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB; lia).
      replace (Z.of_nat (nshz RLO (RHI - RLO))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (RHI - RLO));
        [exact WRW|].
      unfold nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen. rewrite !Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact BRNG| lia| lia].
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.win_shad_rng_blk; [exact HA| exact IN| lia| lia| lia].
  Qed.

  Lemma blk_belowSAU : forall F RNG m s LA LBL b,
    AHEAPa (ac_L F) RNG (psa_m s) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa F LA LBL) m -> In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b + ab3_size b <= ATOP.
  Proof.
    intros F RNG m s LA LBL b HP Hb. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m b HP Hb) as (_ & _ & R3). exact R3.
  Qed.

   
  Lemma callpreSAU : forall F RNG (d : DS) s m c LA LBL errv HA (slot : N) z ds hn pv lo sp (ra : word) (fc : bv 32),
    actx_siteA F -> fpA F RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo LIB hp AI F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepAx srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA m d (pws c) LA LBL HA ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    ac_lo F + 4096 = lo -> ac_sp F = sp + SAU_DS_FRAME ->
    bv_unsigned ra mod 2 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL) HA pv z ds
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.zd_preA m lo (wz sp) ra fc 16 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.stk_apartA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL) pv ds lo (wz sp)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.zd_fpA RNG m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL) pv ds (wz sp) 16.
  Proof.
    intros F RNG d s m c LA LBL errv HA slot z ds hn pv lo sp ra fc AOK FP MO LX SLT NTH PWS LO1 SPS RA FC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LRp & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN & _).
    fold (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A, SAU_DS_FRAME in *.
    assert (SP16 : sp mod 16 = 0) by (clear - A32 SPS; Z.div_mod_to_equations; lia).
    pose proof LX as (_ & (_ & SLOTS) & _).
    assert (HI : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SLOTS (N.to_nat slot) HI) as SR. rewrite <- !nthN_nth, NTH, PWS in SR.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_repA in SR. cbn [h_kind h_p h_n OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.kind_ofA] in SR. destruct SR as (_ & _ & ILA & SRD).
    pose proof ILA as (bi & Hbi & Epv & Hni).
    assert (HbiL : In bi (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply pay_arena_InSAU; exact Hbi).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m bi HP HbiL) as (BR1 & BR2 & BR3).
    assert (BLB : forall b blk, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA ds) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL b = Some blk ->
                  In blk (ac_lb F ++ LA ++ LBL)).
    { intros b blk Hb E. apply in_or_app; right; apply in_or_app; right. exact (bmapA_InSAU _ _ _ _ E). }
    assert (SLC : forall b, In b (ac_lb F ++ LA ++ LBL) -> forall P n, ab3_addr b <= P -> P + n <= ab3_addr b + ab3_size b ->
                  0 < n ->
                  shz psegsAUS m P n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P n
                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P n
                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P n).
    { intros [[pb Ab] kb] Hb P n X1 X2 X3. unfold ab3_addr, ab3_size in X1, X2. cbn [fst snd] in X1, X2.
      exact (blk_factsSAU _ _ _ _ m pb Ab kb P n HP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_LBa_l _ _ _ _ Hb) X1 X2 X3). }
    split; [exact (proj1 (SREP_DA _ _ _ _ _ _) SRD)|].
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.zd_preA. rewrite unsigned_lit by lia.
      split; [exact MI|]. split; [exact RT|].
      split.
      { destruct (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) STK0 ltac:(lia)) as [X _].
        exact (proj2 (stk_split psegsAUS m (ac_lo F) lo sp X ltac:(lia))). }
      split; [lia|]. split; [lia|]. split; [unfold HIGHMEM_LO in *; lia|]. split; [lia|]. split; [exact SP16|].
      split; [| split; [exact RA| exact FC]].
      unfold stk_shz0 in *. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (ac_sp F - 131072) 131072);
        [lia| lia| lia| lia| lia| exact SZS]. }
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.stk_apartA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA.
      rewrite unsigned_lit by lia. constructor.
      - cbn [fst snd]. right. unfold ab3_addr, ab3_size in *. lia.
      - apply blk_ivlsSAU. intros b blk Hb E. cbn [fst snd]. right.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m blk HP (BLB b blk Hb E)) as (_ & _ & X). lia. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.zd_fpA. rewrite unsigned_lit by lia.
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMG6A_RLO,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMG6A_RLEN; exact FIMG|].
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMGSH6A_RLO,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMGSH6A_RLEN; exact FIMGS|].
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
    split.
    - intros P n X1 X2 X3. apply (SLC bi HbiL P n); [unfold ab3_addr, ab3_size in *; lia| unfold ab3_addr, ab3_size in *; lia| exact X3].
    - intros b blk Hb E P n X1 X2 X3. apply (SLC blk (BLB b blk Hb E) P n X1 X2 X3).
  Qed.

   
  Lemma pres_stkSAU : forall L RNG st F LA LBL m m' lo sp,
    AHEAPa L RNG st (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa F LA LBL) m -> actx_siteA F -> ac_lo F + 4096 <= lo -> sp <= ac_sp F ->
    munch [(lo, sp)] m m' -> wmono psegsAUS m m' -> presFA AI F (fun _ => False) m m'.
  Proof.
    intros L RNG st F LA LBL m m' lo sp HP AOK LO SP MU WM a Ha HC.
    split; [| intros Y; apply WM; exact Y].
    apply MU. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by lia.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    cbn [outside app]. unfold aclientA in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NX)|[[(iv & Hiv & Hr) _]|(a' & Ha' & NX & ->)]]]].
    - refine (conj _ I); clear - H1 ALO ALS SP; lia.
    - assert (HbA : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m _ HP HbA) as (_ & _ & D3).
      refine (conj _ I); clear - Hr D3 ALO LO; lia.
    - pose proof (FKA _ Hb) as FK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FK.
      refine (conj _ I); clear - Hr FK AL ALO LO; lia.
    - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI1.
      refine (conj _ I); clear - Hr HI1 AL ALO LO; lia.
    - assert (A'0 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [H1|(b & Hb & Hr)]; [clear - H1 ALS ALO AL; lia|].
        pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FK.
        clear - Hr FK AL AH. lia. }
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div. unfold SHB.
      assert (DV : 0 <= a' / 8 < 2 ^ 44) by (clear - A'0; Z.div_mod_to_equations; lia).
      unfold HIGHMEM_LO in *.
      refine (conj _ I); clear - DV ALO AL LO; lia.
  Qed.

  Theorem deflateBound_siteOSAU_proof : deflateBound_siteOSAU_stmt LIB hp AI.
  Proof.
    intros F RNG d s m c frame slot z ds hnv slen
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK ES1 FP MC FRM FSZ SLT NTH NUL SLR RA FC.
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LIB hp AI F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LRp & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN & ERRV & SYS & SBUF & GZ).
    fold (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa F LA LBL) in HP.
    destruct LRp as (HA & LX).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    set (pv := nthN slot (pws c) 0).
    set (sp := ac_s1 F).
    assert (ESP : ac_sp F = sp + SAU_DS_FRAME) by exact ES1.
    destruct (callpreSAU F RNG d s m c LA LBL errv HA slot z ds hnv pv (ac_lo F + 4096) sp x1 fc AOK FP MO LX SLT NTH eq_refl
                eq_refl ESP RA FC) as (SR & ZP & SA & ZF).
    unfold ARM_STACK_A, SAU_DS_FRAME in *.
    pose proof LX as (_ & (TR & _) & _ & _ & _ & _ & HL & _ & _ & ZTI & _).
    pose proof ZTI as (_ & _ & GZN & _).
    assert (IN : In (nth (N.to_nat slot) (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite HL; lia).
    assert (EP : h_p (nth (N.to_nat slot) (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite <- nthN_nth, NTH; reflexivity).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    { eapply (BOUND RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL) HA LA (d_t d) m FR fc)
        with (lo := ac_lo F + 4096) (pv := pv) (slen := slen) (z := z) (ds := ds).
      - exact SR.
      - exact (proj1 (TREP_A _ _ _ _) TR).
      - intros NZ. destruct (GZN _ _ _ IN EP) as [E0|(IH & N1 & N2)]; [contradiction| exact (conj IH (conj N1 N2))].
      - exact ZP.
      - exact SA.
      - exact ZF.
      - intros [[bp bA] bn] Hb.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_LBa_l F LA LBL (bp, bA, bn) ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as INLA.
        unfold to_ablock in INLA. cbn [fst snd] in INLA |- *.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.slice_okA. intros P0 n0 H1 H2 H3.
        eapply (blk_factsSAU _ _ _ _ m bp bA bn P0 n0 HP INLA); lia.
      - intros [[bp bA] bn] Hb. left.
        pose proof (blk_belowSAU F RNG m s LA LBL (bp, bA, bn) HP
                      ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as BB.
        unfold ab3_addr, ab3_size in BB. cbn [fst snd] in BB |- *. clear - BB ALO AL. lia.
      - exact SLR. }
    cbv beta.
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & -> & FRM' & BDR
                & MU & WM & MI' & RT' & ST' & SZ').
    assert (USP : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
    rewrite USP in MU, ST', SZ'.
    assert (DJ : forall A n, 0 <= n -> A + n <= ac_lo F + 4096 \/ sp <= A -> disjoint_from [(ac_lo F + 4096, sp)] A n)
      by (intros A n N0 H; cbn [disjoint_from]; refine (conj _ I); lia).
    assert (STK' : stk psegsAUS m' (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) STK0 ltac:(lia)) as [SB SU].
      destruct (stk_split psegsAUS m (ac_lo F) (ac_lo F + 4096) sp SB ltac:(lia)) as [SB0 _].
      apply (stk_merge psegsAUS m' (ac_lo F) sp (ac_sp F)); [| | lia].
      - apply (stk_merge psegsAUS m' (ac_lo F) (ac_lo F + 4096) sp); [| exact ST' | lia].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.stk_munchA; [exact SB0| exact MU| exact WM| apply DJ; lia].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.stk_munchA; [exact SU| exact MU| exact WM| apply DJ; lia]. }
    assert (IMG : forall A n, 0 <= n -> A + n <= AddrAUS.img_hi -> disjoint_from [(ac_lo F + 4096, sp)] A n).
    { intros A n N0 H. apply DJ; [exact N0| left].
      unfold HIGHMEM_LO in *. lia. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.stdout_file_munchA; [exact SO| exact MU| |];
        apply IMG; [lia| | lia| ]; (intro X; vm_compute in X; discriminate X). }
    assert (SZS' : stk_shz0 psegsAUS m' (ac_sp F) 131072).
    { unfold stk_shz0 in *.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS _ m m'); [| | | | exact SZS| exact MU].
      - lia.
      - lia.
      - lia.
      - intros x Hx. unfold SHB, HIGHMEM_LO in *.
        cbn [outside]. refine (conj _ I); lia. }
    assert (V' : VAT psegsAUS m' (V_A F) c).
    { destruct VLOC as (cf & INF & FS).
      pose proof (FKA _ INF) as FB. cbn in FB.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FB.
      unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size.
      cbn [disjoint_from]. unfold V_A, SAU_V_OFF, SAU_V_SIZE, VSIZE in *. refine (conj _ I); lia. }
    assert (BLKD : forall b, In b LA -> disjoint_from [(ac_lo F + 4096, sp)] (ab3_addr b) (ab3_size b)).
    { intros b Hb. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m b HP
                    ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (_ & B1 & BB).
      apply DJ; lia. }
    assert (SCR' : scratch_okA m' d LA).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.scratch_okA_munchD _ m m' d d LA SCR eq_refl MU);
        [apply IMG; [lia| intro X; vm_compute in X; discriminate X] .. | exact BLKD]. }
    assert (SYS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (zt_sys (d_t d))).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.sys_cells_imgSAU; [exact SYS| exact MU|].
      apply IMG; [intro X; vm_compute in X; discriminate X| lia]. }
    assert (SBUF' : sbufs_cellsA m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.sbufs_cellsA_img; [exact SBUF| exact MU|].
      apply IMG; [intro X; vm_compute in X; discriminate X| lia]. }
    assert (MC' : MemInvAc LIB hp AI F RNG d s m' c).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.minvc_close_armA LIB hp AI (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_frameA _ _ LAWS) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_vmA _ _ LAWS) GS_FRAME ACI_FILE ACI_BUF
                F RNG d d s s m m' _ [] c c LA LBL errv);
        [exact MO| exact AOK| exact MU| exact WM| | | exact MI'| exact STK'| exact SO'| reflexivity| exact SZS'
        | exact SCR'| exact V'| exact REL| exact WF| reflexivity .. | exact SYS'| exact SBUF'| exact GZ].
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmA_cons_stk; [lia| lia| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmA_nil].
      - intros iv []. }
    assert (FRK : rw_cells psegsAUS m' sp frame).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact FRM| exact MU| apply DJ; lia]. }
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact BDR|]. split; [exact MC'|].
    split; [exact (pres_stkSAU _ _ _ F LA LBL m m' (ac_lo F + 4096) sp HP AOK ltac:(lia) ltac:(lia) MU WM)| exact FRK].
  Qed.
End DBoundSiteSAUProof.
