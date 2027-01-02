(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrImageAU DriverAstrSerializationFrameAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA ShadowKitA A_u32 ASpKitSAU ASpPresSAU ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA ZdStmt2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import deflatePending_siteOSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateBound_siteOSAU_proof deflatePending_siteOSAU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import deflateGetDictionary_siteOSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmtF.
Import A_minvA A_hsiteS LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation FAKESZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ.

Section DgdSiteSAUProof.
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
  Hypothesis GETD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmt2A.deflateGetDictionary_stmtA.
  Hypothesis SREP_DA : forall m L HA pv z ds,
    srep_defA m L HA pv z ds <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA m L HA pv z ds.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lib_lawsA LIB hp.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Lemma callpreG : forall F RNG (d : DS) s m c LA LBL errv HA (slot : N) z ds hn pv lo sp STK (ra : word) (fc : bv 32),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.actx_siteA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.fpA F RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo LIB hp AI F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepAx srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA m d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.pws c) LA LBL HA ->
    (slot < 16)%N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty = {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p := Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def z ds); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n := hn |} ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.pws c) 0 = pv ->
    ac_lo F <= lo -> 16 <= STK -> lo + STK <= sp -> ac_sp F - ARM_STACK_A + STK <= sp ->
    sp <= ac_sp F - 32 -> sp mod 16 = 0 ->
    bv_unsigned ra mod 2 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) HA pv z ds
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.zd_preA m lo (wz sp) ra fc STK
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.stk_apartA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) pv ds lo (wz sp)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.zd_fpA RNG m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) pv ds (wz sp) STK
    /\ (exists bi, In bi (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA LA) /\ pv = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bi + 16 /\ 16 + 112 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size bi).
  Proof.
    intros F RNG d s m c LA LBL errv HA slot z ds hn pv lo sp STK ra fc AOK FP MO LX SLT NTH PWS LO1 S16 LSP SPW SPS SP16 RA FC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof LX as (_ & (_ & SLOTS) & _).
    assert (HI : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SLOTS (N.to_nat slot) HI) as SR. rewrite <- !nthN_nth, NTH, PWS in SR.
    unfold slot_repA in SR. cbn [h_kind h_p h_n kind_ofA] in SR. destruct SR as (_ & _ & ILA & SRD).
    pose proof ILA as (bi & Hbi & Epv & Hni).
    assert (HbiL : In bi (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply deflateBound_siteOSAU_proof.pay_arena_InSAU; exact Hbi).
    pose proof (blkA_range AI _ _ _ F LA LBL m bi HP HbiL) as (BR1 & BR2 & BR3).
    assert (BLB : forall b blk, In b (def_blksA ds) -> bmapA (d_blocks d) LBL b = Some blk ->
                  In blk (ac_lb F ++ LA ++ LBL)).
    { intros b blk Hb E. apply in_or_app; right; apply in_or_app; right.
      exact (deflateBound_siteOSAU_proof.bmapA_InSAU _ _ _ _ E). }
    assert (SLC : forall b, In b (ac_lb F ++ LA ++ LBL) -> forall P n, ab3_addr b <= P -> P + n <= ab3_addr b + ab3_size b ->
                  0 < n ->
                  shz psegsAUS m P n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P n
                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P n
                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P n).
    { intros [[pb Ab] kb] Hb P n X1 X2 X3. unfold ab3_addr, ab3_size in X1, X2. cbn [fst snd] in X1, X2.
      exact (deflateBound_siteOSAU_proof.blk_factsSAU AI _ _ _ _ m pb Ab kb P n HP (In_LBa_l _ _ _ _ Hb) X1 X2 X3). }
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
      - apply deflateBound_siteOSAU_proof.blk_ivlsSAU. intros b blk Hb E. cbn [fst snd]. right.
        pose proof (blkA_range AI _ _ _ F LA LBL m blk HP (BLB b blk Hb E)) as (_ & _ & X). lia. }
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.zd_fpA. rewrite unsigned_lit by lia.
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMG6A_RLO,
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMG6A_RLEN; exact FIMG|].
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMGSH6A_RLO,
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMGSH6A_RLEN; exact FIMGS|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
      split.
      - intros P n X1 X2 X3. apply (SLC bi HbiL P n); [unfold ab3_addr, ab3_size in *; lia| unfold ab3_addr, ab3_size in *; lia| exact X3].
      - intros b blk Hb E P n X1 X2 X3. apply (SLC blk (BLB b blk Hb E) P n X1 X2 X3). }
    exact ILA.
  Qed.
   
  Lemma rw_cells_C8_eqG : forall m A (x y : word), rw_cells psegsAUS m A [C8 x] -> rw_cells psegsAUS m A [C8 y] -> x = y.
  Proof.
    intros m A x y R1 R2.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
    cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
    assert (E : Mem.le8 x = Mem.le8 y).
    { apply List.nth_error_ext. intros i. pose proof (Mem.length_le8 x) as Lx. pose proof (Mem.length_le8 y) as Ly.
      destruct (Nat.lt_ge_cases i 8) as [LT|GE].
      - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
      - rewrite !(proj2 (nth_error_None _ _)) by lia. reflexivity. }
    rewrite <- (Mem.le_bytes_to_word_le8 x), <- (Mem.le_bytes_to_word_le8 y), E. reflexivity.
  Qed.
  Lemma rw_cells_CB2G : forall (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) A a b (x y : list byte),
    rw_cells psegsAUS m A [CB a x; CB b y] -> rw_cells psegsAUS m A [CB (a + b) (x ++ y)].
  Proof.
    intros m A a b x y [[WF BA] WR].
    cbn [cells_wf cell_wf] in WF. destruct WF as (Lx & Ly & _).
    cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
    cbn [cells_size csize] in WR. rewrite Nat.add_0_r in WR.
    split; [split|].
    - cbn [cells_wf cell_wf]. split; [rewrite length_app; lia| exact I].
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact BA.
    - cbn [cells_size csize]. rewrite Nat.add_0_r. exact WR.
  Qed.

   
  Lemma pres_dgdG : forall L RNG st F LA LBL m m' FB p3 A3 (X : Z -> Prop),
    AHEAPa L RNG st (LBa F LA LBL) m -> actx_siteA F -> ac_s1 F <= ac_sp F -> In (ds_fkblkA FB) (ac_fk F) -> scr_ivsA LA [(A3 + 16, A3 + 16 + 32768)] ->
    In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL) ->
    (forall a, FB + 448 <= a < FB + 448 + 4 -> X a) ->
    munch ([(A3 + 16, A3 + 16 + 32768); (FB + 448, FB + 448 + 4)]
           ++ [(ac_lo F + 4096, ac_s1 F)]) m m' ->
    wmono psegsAUS m m' -> presFA AI F X m m'.
  Proof.
    intros L RNG st F LA LBL m m' FB p3 A3 X HP AOK ES FBI SIV IN3 XD MU WM a Ha HC.
    split; [| intros Y; apply WM; exact Y].
    apply MU. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by lia.
    pose proof (scr_factsA_of AI _ _ _ F LA LBL m _ HP SIV) as [_ SFB _ SFK].
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    pose proof (FKA _ FBI) as FBL. unfold ds_fkblkA in FBL. cbn [ABase.ab_addr ABase.ab_size] in FBL. change (AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in FBL.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP IN3) as (B3a & _ & B3c).
    unfold ab3_addr, ab3_size in B3a, B3c. cbn [fst snd] in B3a, B3c.
    unfold ARM_STACK_A in *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in B3a, FBL.
    cbn [outside app]. unfold aclientA in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NX)|[[(iv & Hiv & Hr) _]|(a' & Ha' & NX & ->)]]]].
    -  
      refine (conj _ (conj (fun D => H2 (XD a D)) (conj _ I))); clear - H1 ALO ALS B3c ES; lia.
    -  
      assert (HbL : In b (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      assert (HbA : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (SFB _ b (or_introl eq_refl) HbL) as D1. cbn [fst snd] in D1.
      pose proof (deflatePending_siteOSAU_proof.fbk_apartSAU AI _ _ _ F LA LBL m FB b HP FBI HbA) as D2.
      pose proof (blkA_range AI _ _ _ F LA LBL m _ HP HbA) as (_ & _ & D3).
      refine (conj _ (conj _ (conj _ I))); clear - Hr D1 D2 D3 ES ALO; lia.
    -  
      pose proof (SFK _ b (or_introl eq_refl) Hb) as D1. cbn [fst snd] in D1.
      pose proof (FKA _ Hb) as FK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FK.
      refine (conj _ (conj (fun D => NX (XD a D)) (conj _ I))); clear - Hr D1 FK ES AL ALO; lia.
    -  
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI1.
      refine (conj _ (conj _ (conj _ I))); clear - Hr HI1 B3a FBL ES AL ALO; lia.
    -  
      assert (A'0 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [H1|(b & Hb & Hr)]; [clear - H1 ALS ALO AL; lia|].
        pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FK.
        clear - Hr FK AL AH. lia. }
      rewrite ShzArithA.shadow_of_div. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB.
      assert (DV : 0 <= a' / 8 < 2 ^ 44) by (clear - A'0; Z.div_mod_to_equations; lia).
      refine (conj _ (conj _ (conj _ I))); clear - DV B3a FBL ES AL ALO; lia.
  Qed.
  Theorem deflateGetDictionary_siteOSAU_proof : deflateGetDictionary_siteOSAU_stmt (DriverAstrSerializationFrameAU.with_string LIB) hp AI.
  Proof.
    intros F FB RNG d s m c frame slot z ds hnv sdict jl x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK ES1 FP MC FBI FB32 FBN FRM FSZ SLT NTH W13 SDC SDR JL SH4 SHW RA FC.
    apply DriverAstrStreamLawsAU.closed in MC as [MC buffer].
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LIB hp AI F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LRp & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN & ERRV & SYS & SBUF & GZ).
    fold (LBa F LA LBL) in HP.
    destruct LRp as (HA & LX).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & _).
    pose proof FP as (_ & _ & _ & _ & (RFK & RFKS & _) & _).
    destruct (deflatePending_siteOSAU_proof.fb_factsSAU AI F RNG (psa_m s) LA LBL m FB HP AOK FBI FBN) as (FZ1 & FZ2 & IMGF & FTOP & FAM & FV).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    set (pv := nthN slot (pws c) 0).
    set (sp := ac_s1 F).
    assert (ESP : ac_sp F = sp + SAU_DS_FRAME) by exact ES1.
    unfold ARM_STACK_A, SAU_DS_FRAME in ALS, ESP.
    destruct (callpreG F RNG d s m c LA LBL errv HA slot z ds hnv pv (ac_lo F + 4096) sp ZdStmt2A.GETDICT_STACK_A x1 fc AOK FP MO LX SLT NTH eq_refl) as (SR & ZP & SA & ZF & bi & Hbi & Epv & Hni);
      [lia | unfold ZdStmt2A.GETDICT_STACK_A; lia | unfold ZdStmt2A.GETDICT_STACK_A; lia | unfold ZdStmt2A.GETDICT_STACK_A, ARM_STACK_A; lia | lia | clear - A32 ESP; Z.div_mod_to_equations; lia | exact RA | exact FC | ].
    pose proof (FKA _ FBI) as FBL. unfold ds_fkblkA in FBL. cbn [ABase.ab_addr ABase.ab_size] in FBL. change (AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in FBL.
     
    pose proof SCR as (ZI & ZO & ZD & ZW & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3
                       & ELA & SCI & SCO & SCD & SCW & SJ1 & SJ2 & SJ3).
    assert (IN3 : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; left; reflexivity).
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP IN3) as (B3a & B3b & B3c).
    unfold ab3_addr, ab3_size in B3a, B3b, B3c. cbn [fst snd] in B3a, B3b, B3c.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in B3a, FBL.
    assert (ESD : sdict = A3 + 16).
    { pose proof (rw_cells_C8_eqG _ _ _ _ SDC SCD) as E. apply (f_equal bv_unsigned) in E.
      rewrite (unsigned_lit sdict) in E by lia. rewrite (unsigned_lit (A3 + 16)) in E by lia. exact E. }
    subst sdict.
    assert (IN3T : In (p3, A3, 32784) (scr_tailA LA)).
    { unfold scr_tailA. rewrite ELA, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (S (length LA0)) by lia.
      rewrite skipn_app, (skipn_all2 LA0) by lia. replace (S (length LA0) - length LA0)%nat with 1%nat by lia.
      cbn [app skipn]. left. reflexivity. }
    assert (SIV : scr_ivsA LA [(A3 + 16, A3 + 16 + 32768)]).
    { intros iv [<- | []]. exists (p3, A3, 32784). unfold ab3_addr, ab3_size. cbn [fst snd].
      split; [exact IN3T|]. lia. }
    pose proof (scr_factsA_of AI _ _ _ F LA LBL m _ HP SIV) as SF.
    assert (GE : ds_strstart ds + ds_lookahead ds <= ds_high_water ds)
      by (pose proof W13 as X; unfold dslp_win13 in X; apply Z.ltb_ge in X; exact X).
     
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    { eapply (GETD RNG (bmapA (d_blocks d) LBL) HA m FR fc) with (lo := ac_lo F + 4096) (pv := pv) (z := z) (ds := ds)
        (dp := A3 + 16) (lp := FB + 448) (dcap := 32768) (junk := j3) (jl := jl).
      1: exact SR. 1: exact ZP. 1: exact SA. 1: exact ZF. 1: exact SJ3. 1: lia. 1: lia. 1: exact JL.
      1: clear - FB32; Z.div_mod_to_equations; lia.
      1: clear - B3a; lia. 1: clear - IMGF FZ1; lia.
      1: left; clear - B3c ALO; lia. 1: left; clear - FTOP ALO; lia.
      1: { pose proof SF as [_ SFB _ _].
           assert (HbL : In bi (ac_lb F ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA ++ LBL))
             by (apply in_or_app; right; apply in_or_app; left;
                 exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.pay_arenaA_sub LA bi Hbi)).
           assert (HbA : In bi (ac_lb F ++ LA ++ LBL))
             by (apply in_or_app; right; apply in_or_app; left; exact (deflateBound_siteOSAU_proof.pay_arena_InSAU bi LA Hbi)).
           assert (DFK : forall b, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b + ab3_size b <= FB \/ FB + 1024 <= ab3_addr b)
             by (intros b Hb; exact (deflatePending_siteOSAU_proof.fbk_apartSAU AI _ _ _ F LA LBL m FB b HP FBI Hb)).
           intros a Ha. split.
           - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA. intros Pa.
             pose proof (SFB _ bi (or_introl eq_refl) HbL) as D1. pose proof (DFK bi HbA) as D2. cbn [fst snd] in D1.
             clear - Pa Ha D1 D2 Epv Hni . lia.
           - intros (b & blk & Hb & E & Pa).
             pose proof (deflateBound_siteOSAU_proof.bmapA_InSAU _ _ _ _ E) as INL.
             assert (HbL2 : In blk (ac_lb F ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA ++ LBL))
               by (apply in_or_app; right; apply in_or_app; right; exact INL).
             assert (HbA2 : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact INL).
             pose proof (SFB _ blk (or_introl eq_refl) HbL2) as D1. pose proof (DFK blk HbA2) as D2. cbn [fst snd] in D1.
             clear - Pa Ha D1 D2 . lia. }
      1: { pose proof (deflatePending_siteOSAU_proof.fbk_apartSAU AI _ _ _ F LA LBL m FB _ HP FBI IN3) as D. unfold ab3_addr, ab3_size in D. cbn [fst snd] in D. clear - D; lia. }
      1: { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.slice_okA. intros P n X1 X2 X3.
           apply (deflateBound_siteOSAU_proof.blk_factsSAU AI _ _ _ _ m p3 A3 32784 P n HP (In_LBa_l _ _ _ _ IN3));
             [clear - X1; lia| clear - X2; lia| exact X3]. }
      1: { eapply deflatePending_siteOSAU_proof.cell_sliceSAU with (FB := FB); [exact RFK | exact RFKS | | exact FZ1 | exact FZ2 | exact FB32 | exact FAM | unfold SAU_DS_LOC; lia | unfold SAU_DS_FKN; lia | clear - FB32; Z.div_mod_to_equations; lia | | exact SHW].
           - clear - IMGF; lia.
           - exists 4. split.
             + unfold shz_last_ok. right. split; [lia|]. clear - FB32; Z.div_mod_to_equations; lia.
             + unfold shz_bytes. assert (E8 : (FB+448+4-1)/8 = (FB+448)/8) by (clear - FB32; Z.div_mod_to_equations; lia).
               assert (N4 : nshz (FB+448) 4 = 1%nat) by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; rewrite E8; replace ((FB+448)/8-(FB+448)/8+1) with 1 by lia; reflexivity).
               rewrite N4. cbn [Nat.pred repeat app]. replace (shadow_of (FB+448)) with (shadow_of FB+56) by (rewrite !ShzArithA.shadow_of_div; clear - FB32; Z.div_mod_to_equations; lia).
               destruct SH4 as [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. }
      1: exact GE. }
    intros ms'. unfold dgd_postSAU.
    destruct (DeflateApi2.deflateGetDictionary_m ds) as [rcv dd] eqn:EGD.
    intros POST. cbv beta iota in POST |- *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.zd_retA in POST.
    destruct POST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fc' & m' & EMS & FC' & RCV
                      & MU & WM & MI' & RT' & STK' & SZ' & SR' & DL' & ZL & FB' & junk' & DJ').
    assert (USP : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; clear - ALO ALS ESP AAB AB47 AL; lia).
    rewrite USP in MU, STK', SZ'.
    pose proof (@ATOP_hi rc) as TOPHI.
    assert (DJ : forall A n, 0 <= n -> A+n <= A3+16 \/ A3+16+32768 <= A -> A+n <= FB \/ FB+1024 <= A -> A+n <= ac_lo F+4096 \/ sp <= A -> disjoint_from ([(A3+16,A3+16+32768);(FB+448,FB+448+4)] ++ [(ac_lo F+4096,sp)]) A n).
    { intros A n H1 H2 H3 H4. cbn [disjoint_from app]. refine (conj _ (conj _ (conj _ I))); clear - H1 H2 H3 H4; lia. }
    assert (IMG : forall A n, 0 <= n -> A+n <= AddrAUS.img_hi -> disjoint_from ([(A3+16,A3+16+32768);(FB+448,FB+448+4)] ++ [(ac_lo F+4096,sp)]) A n).
    { intros A n N H. apply DJ; [exact N | left; clear - H B3a; lia | left; clear - H FZ1 IMGF; lia | left; clear - H ALO AL; unfold HIGHMEM_LO in *; lia]. }
    assert (STACK : stk psegsAUS m' (ac_lo F) (ac_sp F)).
    { assert (B1 : ac_lo F <= sp <= ac_sp F) by (clear - ALO ALS ESP; lia).
      assert (B2 : ac_lo F <= ac_lo F + 4096 <= sp) by (clear - ALO ALS ESP; lia).
      assert (B3 : FB + 1024 <= ac_lo F) by (clear - FTOP ALO; lia).
      destruct (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) STK0 ltac:(clear - B1; lia)) as [SB SU].
      destruct (stk_split psegsAUS m (ac_lo F) (ac_lo F + 4096) sp SB ltac:(clear - B2; lia)) as [SB0 _].
      apply (stk_merge psegsAUS m' (ac_lo F) sp (ac_sp F)); [| | clear - B1; lia].
      - apply (stk_merge psegsAUS m' (ac_lo F) (ac_lo F + 4096) sp); [| exact STK' | clear - B2; lia].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.stk_munchA; [exact SB0| exact MU| exact WM|].
        apply DJ; clear - B2 B3 B3c ALO; lia.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.stk_munchA; [exact SU| exact MU| exact WM|].
        apply DJ; clear - B1 B3 B3c ALO; lia. }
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
        cbn [outside app]. refine (conj _ (conj _ (conj _ I))); lia. }
    assert (V' : VAT psegsAUS m' (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size.
      destruct VLOC as (cf & INF & FS). pose proof (FKA _ INF) as B. cbn in B.
      pose proof SF as [_ _ _ SFK]. pose proof (SFK _ _ (or_introl eq_refl) INF) as D.
      cbn [fst snd ABase.ab_addr ABase.ab_size] in D.
      unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in B. apply DJ; unfold V_A, SAU_V_SIZE, SAU_V_OFF, VSIZE in *; clear - B D FS FV ALO; lia. }
    assert (SCR' : scratch_okA m' d LA).
    { assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; right; left; reflexivity).
      assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; left; reflexivity).
      pose proof (blkA_range AI _ _ _ F LA LBL m _ HP IN1) as (_ & _ & B1c).
      pose proof (blkA_range AI _ _ _ F LA LBL m _ HP IN2) as (_ & _ & B2c).
      unfold ab3_addr, ab3_size in B1c, B2c. cbn [fst snd] in B1c, B2c.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ IN1) (In_LBa_l _ _ _ _ IN3) ltac:(unfold to_ablock; discriminate)) as D13.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ IN2) (In_LBa_l _ _ _ _ IN3) ltac:(unfold to_ablock; discriminate)) as D23.
      unfold to_ablock in D13, D23.
      cbn [fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in D13, D23.
      assert (E32 : (length dd + Z.to_nat (32768 - ZIface.zlength dd))%nat = 32768%nat).
      { apply Nat2Z.inj. rewrite Nat2Z.inj_add, Z2Nat.id by (clear - ZL; lia).
        unfold ZIface.zlength. change (Z.of_nat 32768) with 32768. ring. }
      pose proof (rw_cells_CB2G _ _ _ _ _ _ DJ') as DJ2. rewrite E32 in DJ2.
      split; [exact ZI|]. split; [exact ZO|]. split; [exact ZD|]. split; [exact ZW|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, (to_bytes dd ++ junk'). split; [exact ELA|].
      split; [eapply rw_cells_transport; [exact SCI|exact MU|exact WM|]; apply IMG; [cbn; lia|intro X; vm_compute in X; discriminate X]|].
      split; [eapply rw_cells_transport; [exact SCO|exact MU|exact WM|]; apply IMG; [cbn; lia|intro X; vm_compute in X; discriminate X]|].
      split; [eapply rw_cells_transport; [exact SCD|exact MU|exact WM|]; apply IMG; [cbn; lia|intro X; vm_compute in X; discriminate X]|].
      split; [eapply rw_cells_transport; [exact SCW|exact MU|exact WM|]; apply IMG; [cbn; lia|intro X; vm_compute in X; discriminate X]|].
      pose proof (deflatePending_siteOSAU_proof.fbk_apartSAU AI _ _ _ F LA LBL m FB _ HP FBI IN1) as DF1.
      pose proof (deflatePending_siteOSAU_proof.fbk_apartSAU AI _ _ _ F LA LBL m FB _ HP FBI IN2) as DF2.
      unfold ab3_addr, ab3_size in DF1,DF2. cbn [fst snd] in DF1,DF2.
      split; [eapply rw_cells_transport; [exact SJ1|exact MU|exact WM|]; apply DJ; change (Z.of_nat (cells_size [CB 8192 j1])) with 8192; clear - D13 DF1 B1c ALO; lia|].
      split; [eapply rw_cells_transport; [exact SJ2|exact MU|exact WM|]; apply DJ; change (Z.of_nat (cells_size [CB 16384 j2])) with 16384; clear - D23 DF2 B2c ALO; lia|].
      exact DJ2. }
    assert (SYS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (zt_sys (d_t d))).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.sys_cells_imgSAU; [exact SYS| exact MU|].
      apply IMG; [intro X; vm_compute in X; discriminate X| lia]. }
    assert (SBUF' : sbufs_cellsA m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.sbufs_cellsA_img; [exact SBUF| exact MU|].
      apply IMG; [intro X; vm_compute in X; discriminate X| lia]. }
    assert (MC' : MemInvAc LIB hp AI F RNG d s m' c).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.minvc_close_armLA LIB hp AI
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_frameA _ _ LAWS)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_vmA _ _ LAWS) GS_FRAME ACI_FILE ACI_BUF
                F FB RNG d d s s m m' _ [(A3+16,A3+16+32768)] c c LA LBL errv);
        [exact MO| exact AOK| exact FBI| exact FB32| exact FBN| exact MU| exact WM| | | exact MI'| exact STACK| exact SO'
        | reflexivity| exact SZS'| exact SCR'| exact V'| exact REL| exact WF| reflexivity .. | exact SYS'| exact SBUF'| exact GZ].
      - cbn [app]. apply warmLA_cons_scr; [left; reflexivity|]. apply warmLA_cons_loc; [unfold SAU_DS_LOC; lia|unfold SAU_DS_FKN; lia|]. apply warmLA_cons_stk; [lia|lia| apply warmLA_nil].
      - exact SIV. }
    exists t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fc',m'.
    split; [exact EMS|]. split; [exact FC'|]. split; [exact RCV|]. split.
    { apply DriverAstrStreamLawsAU.closed. split;[exact MC'|].
      eapply DriverAstrImageAU.preserved;[exact MU|exact WM|apply IMG;lia|exact buffer]. }
    split; [exact DL'|].
    split.
    { eapply rw_cells_transport; [exact SH4|exact MU|exact WM|]. cbn [disjoint_from app cells_size csize Nat.add].
      rewrite ShzArithA.shadow_of_div. unfold SHB. assert (DV : 0 <= FB/8 < 2^44 - 2^20) by (clear - FZ1 IMGF FTOP TOPHI; Z.div_mod_to_equations; lia).
      refine (conj _ (conj _ (conj _ I))); clear - DV B3a FBL ALO AL; lia. }
    split; [exact ZL|]. split; [exact FB'|]. split.
    { eapply rw_cells_transport; [exact SCD|exact MU|exact WM|]. apply IMG; [cbn; lia|intro X; vm_compute in X; discriminate X]. }
    split.
    { destruct DJ' as [[_ (BA0 & BA1 & BA)] _]. cbn [cells_bytes cbytes] in BA1, BA.
      split; [exact BA0|]. split; [rewrite !length_app in BA1; clear - BA1; lia|].
      intros i Hi. rewrite (BA i ltac:(rewrite !length_app; clear - Hi; lia)). rewrite nth_error_app1 by exact Hi. reflexivity. }
    split.
    { exact (pres_dgdG _ _ _ F LA LBL m m' FB p3 A3 _ HP AOK ltac:(unfold sp in ESP; lia) FBI SIV IN3 (fun a Ha => Ha) MU WM). }
    eapply ASpPresSAU.rw_cells_munchD; [exact FRM|exact MU|]. apply DJ; fold sp; clear - FSZ FTOP B3c ALO ESP ALS; lia.
  Qed.
End DgdSiteSAUProof.
