(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BoundedSimA BoundedRunA ModelFrameA SA_A26_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKit25SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZChecksum DeflateState InflateState.
Import -(notations) ZIface ZChecksum DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzBoundS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslLemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_zfmts.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Common.PrintfL Require Import Printf_zconvs Printf_zlines26.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require Import CkTables CkModel CkXt CkMathCrc CkMathAdler CkMultmodp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import CkZAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_a26SU H_u16 H_bounded.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_u16_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require Import CkAIface CkAShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import ck_call_siteSA ck_call_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require CkBridgeSA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS A_u16f A_vop_libA A_hsiteSA SAU_s0win.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA ArmFrameEntSA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU A_minvA ASpKitSAU SpillFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require stage_siteSA_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmReadA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import ChecksumControlAU ChecksumFrameAU ChecksumNotesAU BoundedReadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ChecksumSitesAU ChecksumBandAU LiteralDataAU LiteralNoteAU PlanMemoryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).

Module NS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module K25 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.
Module KIT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.
Module BRA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.BoundedRunA.
Module BSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.BoundedSimA.
Module P15 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmReadA.
Module PAU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_a26SU.
Module CKB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.CkBridgeSA.
Module C26 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ChecksumSitesAU.
Module STG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module PLM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.

Tactic Notation "show26p" string(tag) := idtac tag; match goal with |- ?G => idtac G end; fail 1.

#[local] Abbreviation vnote_dA_pcfe26 := SA_A26_proof.vnote_dA_pcfe26.

#[local] Abbreviation boundedDA_prstep26 := SA_A26_proof.boundedDA_prstep26.

#[local] Abbreviation stage_prstep26 := SA_A26_proof.stage_prstep26.

#[local] Abbreviation prstep_fields26 := SA_A26_proof.prstep_fields26.

#[local] Abbreviation to_bytes_length26 := SA_A26_proof.to_bytes_length26.

#[local] Abbreviation cells_size_mapC8_26 := SA_A26_proof.cells_size_mapC8_26.

Definition frm26 (S1 : Z) (l16 : list byte) (ws : list word) (FB : Z) (mid : list byte) (sv : list word) (m : mem) : Prop :=
  rw_cells psegsAUS m S1 [CB 16 l16] /\ rw_cells psegsAUS m (S1 + 16) (map C8 ws)
  /\ rw_cells psegsAUS m (S1 + 96) (C8 (wz FB) :: CB 16 mid :: map C8 sv).

Lemma frm26_munch : forall S1 l16 ws FB mid sv W (m m' : mem),
  frm26 S1 l16 ws FB mid sv m -> length ws = 10%nat -> length sv = 13%nat ->
  munch W m m' -> disjoint_from W S1 224 -> frm26 S1 l16 ws FB mid sv m'.
Proof.
  intros S1 l16 ws FB mid sv W m m' (H1 & H2 & H3) L9 L13 MU DJ.
  split; [| split].
  - eapply rw_cells_munchD; [exact H1| exact MU|]. cbn [cells_size csize Nat.add].
    eapply disjoint_from_sub; [exact DJ| lia| lia].
  - eapply rw_cells_munchD; [exact H2| exact MU|]. rewrite cells_size_mapC8_26, L9.
    eapply disjoint_from_sub; [exact DJ| lia| lia].
  - eapply rw_cells_munchD; [exact H3| exact MU|]. cbn [cells_size csize]. rewrite cells_size_mapC8_26, L13.
    eapply disjoint_from_sub; [exact DJ| lia| lia].
Qed.

Local Ltac liam26 := first [lia | (Z.div_mod_to_equations; lia)].

Ltac dif26 :=
  match goal with |- context [if (?x <? ?y) then _ else _] =>
    lazymatch y with context [if _ then _ else _] => fail | _ =>
    lazymatch x with context [if _ then _ else _] => fail | _ => destruct (Z.ltb_spec x y) end end end.

#[local] Abbreviation arm_frame26 := SA_A26_proof.arm_frame26.

#[local] Abbreviation l26_1_len := SA_A26_proof.l26_1_len.
#[local] Abbreviation l26_2_len := SA_A26_proof.l26_2_len.
#[local] Abbreviation l26_3_len := SA_A26_proof.l26_3_len.

Local Ltac lu26 H := split; [clear - H; lia| rewrite unsigned_lit by (clear - H; lia); reflexivity].

Local Ltac retlit := first [ (split; [apply Z.leb_le| apply Z.ltb_lt]; vm_compute; reflexivity)
                           | (apply Z.leb_le; vm_compute; reflexivity) | (apply Z.ltb_lt; vm_compute; reflexivity)
                           | (vm_compute; reflexivity) | (idtac "RETLIT"; fail 1) ].

Section Arm26SA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : mem -> Prop.

  Hypothesis Z26S : zstepS 26%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_checksum psa_so set_so_psa.
  
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  
  Hypothesis STAGE : STG.stage_siteSA_stmt librep hp AI.
  Hypothesis NOTE : LiteralNoteAU.note_site_literal librep hp AI.

  Lemma implMDA_bindD26 : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_prefix26 : forall {A} RNG (c : Monad.M PStateA A) s Q ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'.
  Qed.

  Lemma minvc_mem_inv26 : forall F RNG d s m c, MemInvAc librep hp AI F RNG d s m c -> mem_inv psegsAUS m.
  Proof.
    intros F RNG d s m c (LA & LBL & errv & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    exact MEMI.
  Qed.

  Lemma blk_facts26 : forall L RNG st LB (m : mem) p A n P len,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    In (AB.mkABlock (AB.ABHeap p) A n) LB -> A <= P -> P + len <= A + n -> 0 < len ->
    shz psegsAUS m P len /\ amem_rng P len /\ rng RNG P len /\ rng RNG (shadow_of P) (Z.of_nat (nshz P len)).
  Proof.
    intros L RNG st LB m p A n P len HP IN L1 L2 L0.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI L RNG st LB m p A n HP IN)
      as (N1 & AR & RA & RSA & ASH & _).
    destruct AR as (AB0 & N0 & AT & A16).
    pose proof (AB.ablk_lin _ _ AB0) as (AL1 & AL2 & AL3 & AL4).
    split; [| split; [| split]].
    - first [ (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShzHeapA.shz_of_ablock_any psegsAUS m A n);
               [exact ASH| liam26| liam26| liam26| liam26| liam26| liam26])
            | (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShzHeapA.shz_of_ablock_any
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m A n);
               [exact ASH| liam26| liam26| liam26| liam26| liam26| liam26])
            | show26p "BLKSHZ" ].
    - 
      pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
      pose proof AB0 as AB0'. unfold AB.ablk, AB.AIMG_HI, AB.KLS in AB0'.
      first [ (unfold amem_rng, SHB, HIGHMEM_LO; lia)
            | (unfold amem_rng, SHB, HIGHMEM_LO; unfold KHIGH in *; lia)
            | (unfold amem_rng, SHB, HIGHMEM_LO; unfold KLOW, KHIGH in *; lia)
            | (unfold amem_rng, SHB, HIGHMEM_LO; unfold ATOP_MAX, ATOP_MIN in *; lia)
            | (unfold amem_rng, SHB, HIGHMEM_LO; unfold KLOW, KHIGH, ATOP_MAX, ATOP_MIN in *; lia)
            | (idtac "BLKAMEM-CTX"; let t := type of AB0' in idtac t; let t4 := type of AL4 in idtac t4; fail)
            | show26p "BLKAMEM" ].
    - eapply rng_sub; [exact RA| lia| lia].
    - assert (SR : CkAShadow.shrng RNG A (A + n)).
      { eapply CkAShadow.shrng_of_block; [| liam26| liam26].
        first [ exact RSA | (eapply rng_sub; [exact RSA| lia| rewrite nshad_div; liam26]) | show26p "BLKSHLEN" ]. }
      pose proof (CkAShadow.shrng_sub RNG A (A + n) P (P + len) SR ltac:(lia) ltac:(lia)) as SR2.
      unfold CkAShadow.shrng in SR2. specialize (SR2 ltac:(lia)).
      rewrite AFpZoneSAU.shadow_of_shad. rewrite nshz_val by lia.
      first [ (replace ((P + len - 1) / 8 - P / 8 + 1) with (shad (P + len - 1) + 1 - shad P)
                 by (first [ (rewrite <- !AFpZoneSAU.shadow_of_shad, !shadow_of_div; lia) | (rewrite !shad_div; lia) ]);
               exact SR2)
            | (eapply rng_sub; [exact SR2| lia|];
               rewrite <- ?AFpZoneSAU.shadow_of_shad; rewrite ?shadow_of_div; lia)
            | show26p "BLKSH" ].
  Qed.

  Theorem sa26_core :
    arm_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI 26%N.
  Proof using rc RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA
              Z26S LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF STAGE NOTE.
    unfold arm_stmtSAU.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6e s7 s8 s9 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM _ GZR.
    destruct (KIT.arm_site_ofSA F FB AOK BK) as (AOKs & SMF0 & SMF3 & INFB).
    destruct MI as [c MC]. destruct MC as (LA & LBL & errv & MO0).
    assert (MO : MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv) by exact MO0. clear MO0.
    destruct (KIT.arm_fb_apartSA librep hp AI F FB RNG d s m c LA LBL errv AOK MO) as (FBN & FBV).
    pose proof AOKs as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1
                        & RV & VIM & VAB & _).
    cbn [arm_ctxA push_fkA ac_sp ac_s1 ac_fr ac_lo ac_ab ac_L ac_lb ac_buf ac_fk ac_pay ac_cfg ac_gp] in A32, ALO, ALS, AAB, AB47, FR32, TOP.
    change (V_A (arm_ctxA F FB)) with (V_A F) in RV, VIM, VAB.
    cbn [arm_ctxA push_fkA ac_ab] in VAB.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RMa & PL0).
    unfold SAU_DS_FRAME in ESP.
    set (S1 := ac_s1 F) in *.
    assert (S1LO : ac_lo F + 130848 <= S1) by (unfold ARM_STACK_A in *; lia).
    assert (S1A : S1 mod 16 = 0) by (clear - A32 ESP; Z.div_mod_to_equations; lia).
    assert (S1P : 0 <= S1) by (clear - S1LO ALO AL; lia).
    assert (S1H : S1 + 224 <= 2^47) by (clear - ESP AAB AB47; lia).
    assert (S1A8 : S1 mod 8 = 0) by (clear - S1A; Z.div_mod_to_equations; lia).
    pose proof MO as (V0 & REL0 & WF0 & CH0 & SCR0 & HP0 & LR0 & AEF0 & SO0 & PAY0 & CFG0 & IB10 & IB20 & IB30 & ERR0 & SPC0
                      & MEMI0 & STK0 & AUX0 & RTC0 & SZ00 & SW0 & SHZV0 & GLOB0 & _).
    pose proof SCR0 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                        & SCI & SCO & SCD & SCW & J1 & J2 & J3).
    assert (IN1 : In (p1, A1, 8208) (ac_lb (arm_ctxA F FB) ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (blkA_range AI (ac_L (arm_ctxA F FB)) RNG (psa_m s) (arm_ctxA F FB) LA LBL m (p1, A1, 8208) HP0 IN1)
      as (BK1 & B11 & B12).
    cbn [ab3_addr ab3_size fst snd] in BK1, B11, B12. unfold AB.ablk, AB.AIMG_HI, AB.KLS in BK1.
    set (D := A1 + 16) in *.
    
    change (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf
                        zkill_gz zser_def zser_inf zser_gz zser_fd) 26%N d) with (zstepS 26%N d).
    rewrite Z26S.
    first [ change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_checksum psa_so set_so_psa)
              with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.opD_checksum (ptr:=aptrA) psa_so set_so_psa)
          | show26p "CHG26" ].
    rewrite (PAU.opD_checksum_split psa_so set_so_psa).
    rewrite <- entry_arm.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_run_bind RNG DslPrimD.tget (fun d0 : DS => (d_t d0, d0)));
      [intros s0; first [reflexivity | show26p "TGET"]|].
    cbn [fst snd]. rewrite T1. cbn [negb].
    
    apply implMDA_prefix26. unfold arm_regsSAU.
    eapply (entry_stage _ RNG (V_A F) D m FR fc);
      [lia| exact MEMI0| exact SCI| exact (proj1 (proj2 (proj2 FPA)))| |].
    { intros D0. exfalso. lia. }
    intros _. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    
    eapply implMDA_bindD26.
    { eapply (STAGE (arm_ctxA F FB) RNG d s m c LA LBL errv S1 D 0%nat _ FR fc).
      all: first [ exact AOKs | exact FPA | exact MO | exact DI | exact PL0 | exact SCI | lia | (cbn; lia)
                 | (left; reflexivity) | (unfold STG.STAGE_DEPTH_A, ARM_STACK_A; cbn [arm_ctxA push_fkA ac_sp]; lia)
                 | (cbn [arm_ctxA push_fkA ac_sp]; unfold SAU_DS_FRAME; lia) | exact S1A | show26p "STGP" ]. }
    cbv beta. intros inb d2 s2 RNG2 ms2 PO2. unfold STG.stageA_post in PO2. cbv beta iota in PO2.
    destruct PO2 as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m2 & c2 & -> & -> & FL2
                     & MO2 & EH2 & EA2 & ED2 & PC2 & DI2 & ILEN & IBY & INB2 & MU2 & WM2 & PR2).
    rewrite (ret_pc_even stage_ret) by retlit.
    change (Z.of_N (STG.scr_capA 0)) with 8192 in ILEN, MU2.
    
    pose proof MO2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & SPC2
                       & MEMI2 & STK2 & AUX2 & RTC2 & SZ02 & SW2 & SHZV2 & GLOB2 & _).
    assert (PS02 : K25.prstep d d2) by (eapply stage_prstep26; [exact ED2| lia| exact DI2]).
    destruct (prstep_fields26 _ _ PS02) as (F2A & F2H & F2T & F2B & F2P & F2C & F2S & F2N & F2ST & F2OB & F2FE).
    assert (MC2 : MemInvAc librep hp AI (arm_ctxA F FB) RNG2 d2 s m2 c2) by (exists LA, LBL, errv; exact MO2).
    destruct (P15.rd_pre_ofA librep hp AI (arm_ctxA F FB) RNG2 d2 s m2 c2 AOKs MC2 ltac:(rewrite F2P; exact PL0))
      as (WFC2 & PRE2 & URO2 & USH2 & UV2 & UP2 & URV2 & URP2 & UVI2 & UPP2).
    pose proof REL2 as (E21 & E22 & E23 & E24 & E25 & _).
    assert (FPA2 : fpA (arm_ctxA F FB) RNG2)
      by (first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.fpA_mono (arm_ctxA F FB) RNG RNG2 FL2 FPA)
                | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.fpA_mono; [exact FL2| exact FPA]) | show26p "FPA2" ]).
    pose proof FPA2 as (FS2 & FSS2 & FI2 & FIS2 & FK2 & FV2 & FVS2 & FFR2 & FFRS2).
    cbn [arm_ctxA push_fkA ac_lo ac_L ac_fr] in FS2, FSS2, FK2, FFR2, FFRS2.
    change (V_A (arm_ctxA F FB)) with (V_A F) in FV2, FVS2.
    assert (VLO : V_A F + SAU_V_SIZE <= ac_lo F).
    { pose proof (FKA _ INF) as FKF. cbn [AB.ab_addr AB.ab_size] in FKF. unfold AB.ablk, AB.KLS, AB.AIMG_HI in FKF.
      cbn [arm_ctxA push_fkA ac_fr] in FKF. unfold V_A, SAU_V_OFF, SAU_V_SIZE in *. lia. }
    destruct (stk_split psegsAUS m2 (ac_lo F) S1 (ac_sp F) STK2 ltac:(unfold ARM_STACK_A in *; lia)) as [STL2 STH2].
    
    assert (PF2 : shz psegsAUS m2 (mv_prog c2) (mv_prog_len c2) /\ amem_rng (mv_prog c2) (mv_prog_len c2)
                  /\ rng RNG2 (mv_prog c2) (mv_prog_len c2)
                  /\ rng RNG2 (shadow_of (mv_prog c2)) (Z.of_nat (nshz (mv_prog c2) (mv_prog_len c2)))).
    { rewrite E21, E22. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INBL : In (ac_buf (arm_ctxA F FB)) (ac_lb (arm_ctxA F FB) ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
      pose proof (In_LBa_l (arm_ctxA F FB) LA LBL _ INBL) as INBB.
      cbn [arm_ctxA push_fkA ac_buf] in INBB, IB12, IB32. rewrite EB in INBB, IB12, IB32.
      cbn [ab3_addr ab3_size fst snd] in IB12, IB32.
      pose proof (blk_facts26 _ _ _ _ _ pb Ab nb (ac_pay F) (Z.of_nat (length (d_prog d2))) HP2 INBB) as BF.
      cbn [arm_ctxA push_fkA ac_pay ac_cfg] in IB12, IB22, IB32 |- *.
      apply BF; [clear - IB12 IB22; unfold zlength in *; lia|clear - IB12 IB22 IB32; unfold zlength in *; lia|rewrite F2P; unfold zlength in *; lia]. }
    destruct PF2 as (SZP2 & RP2 & FP2 & FPS2).
    
    cbv beta.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_run_bind RNG2 (DslPrimD.dsl_bounded DslZlib.Lz (lengthN inb)) (BRA.boundedDA (lengthN inb)));
      [intros s0; apply BRA.dsl_bounded_evalSA|].
    pose proof (BRA.bounded_simA hp (ac_pay (arm_ctxA F FB)) (ac_cfg (arm_ctxA F FB)) (lengthN inb) d2 c2 REL2 WF2)
      as (BB & REL3 & WF3 & K23).
    pose proof (boundedDA_prstep26 (lengthN inb) d2) as PS23.
    destruct (BRA.boundedDA (lengthN inb) d2) as [ct d3] eqn:EBD.
    cbn [fst snd] in BB, REL3, WF3, K23, PS23 |- *.
    destruct (prstep_fields26 _ _ PS23) as (F3A & F3H & F3T & F3B & F3P & F3C & F3S & F3N & F3ST & F3OB & F3FE).
    assert (PS03 : K25.prstep d d3) by exact (K25.prstep_trans _ _ _ PS02 PS23).
    set (P := to_bytes (d_prog d2)) in *.
    set (c3 := set_pc c2 (H_u16.u16_pc c2 P)) in *.
    assert (ENZ : Z.of_N (lengthN inb) = zlength inb)
      by (rewrite DslLemmas.lengthN_length; apply nat_N_Z).
    rewrite ENZ in BB |- *.
    set (n := zlength inb) in *.
    set (cut := Z.of_N ct) in *.
    assert (N0 : 0 <= n) by (subst n; unfold zlength; lia).
    assert (NB : n <= 8192) by exact ILEN.
    assert (LN : Z.of_nat (length inb) = n) by (subst n; reflexivity).
    pose proof (vw_cur _ WF2) as CUR2.
    pose proof (H_u16.u16_bounds (mv_frame_end c2) P (mv_pc c2) ltac:(rewrite E23, E25; lia)) as [UB _].
    fold (H_u16.u16_val c2 P) in UB.
    assert (ECUT : H_u16.u16_val c2 P mod (n + 1) = cut).
    { subst cut. rewrite BB. unfold H_bounded.bounded_val.
      first [ (rewrite U_u16_SU_proof.cap_clamp_lt by lia; reflexivity) | show26p "ECUT" ]. }
    assert (CUTR : 0 <= cut <= n).
    { rewrite <- ECUT. pose proof (Z.mod_pos_bound (H_u16.u16_val c2 P) (n + 1) ltac:(lia)) as X. lia. }
    
    apply implMDA_prefix26.
     
    assert (FRM0 : frm26 S1 (firstn 16 lo) (spill0_26 lo) FB mid sv m) by exact (dframe_open26 F FB lo mid sv m DF).
    assert (FRM2 : frm26 S1 (firstn 16 lo) (spill0_26 lo) FB mid sv m2).
    { eapply frm26_munch; [exact FRM0|reflexivity|exact LSV|exact MU2|].
      unfold STG.stageWA. change (V_A (arm_ctxA F FB)) with (V_A F). cbn [disjoint_from].
      unfold SAU_V_SIZE in *. repeat split; try exact I; lia. }
    eapply (stage_bounded _ RNG2 m2 FR fc S1 n (V_A F) (spw26 lo 16%nat) (spw26 lo 24%nat) (spw26 lo 32%nat) (spw26 lo 40%nat) (spw26 lo 48%nat) (spw26 lo 56%nat) (spw26 lo 64%nat) (spw26 lo 72%nat) (spw26 lo 80%nat) (spw26 lo 88%nat)); [exact S1P|exact S1H|exact S1A8|exact MEMI2|exact (proj1 (proj2 FRM2))| |].
    { eapply rng_sub; [exact FS2|lia|unfold ARM_STACK_A in *; lia]. }
    intros m2w MUS WMS MIS SP2w.
    assert (RWV : VAT psegsAUS m2w (V_A F) c2).
    { unfold VAT in *. eapply rw_cells_munchD; [exact V2|exact MUS|]. rewrite vcells_size.
      cbn [disjoint_from]. unfold VSIZE, SAU_V_SIZE in *. repeat split; try exact I; lia. }
     
    assert (CLW : MemInvAo librep hp AI (arm_ctxA F FB) RNG2 d2 s m2w c2 LA LBL errv /\ presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m2 m2w).
    { eapply (SpillFrameAU.arm_close_warmSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF (arm_ctxA F FB) RNG2 d2 d2 s m2 m2w c2 c2 LA LBL errv [(S1 + 16,S1 + 96)] S1).
      all: first [assumption | reflexivity | unfold win_vs; cbn [arm_ctxA push_fkA ac_sp]; constructor; [right; cbn; lia|constructor]
        | cbn [arm_ctxA push_fkA ac_lo ac_sp]; unfold ARM_STACK_A in *; lia]. }
    destruct CLW as (MO2w & PR2w).
    pose proof (ArmReadA.rd_pre_ofA librep hp AI (arm_ctxA F FB) RNG2 d2 s m2w c2 AOKs (ex_intro _ LA (ex_intro _ LBL (ex_intro _ errv MO2w))) ltac:(rewrite F2P; exact PL0))
      as (_ & _ & ROw & SHw & VZw & PZw & _).
    pose proof (PlanMemoryAU.prog_belowA librep hp AI (arm_ctxA F FB) RNG2 d2 s m2 c2 AOKs MC2) as PBL.
    change (mv_prog c2 + mv_prog_len c2 <= ac_lo F) in PBL.
    assert (STw : stk psegsAUS m2w (ac_lo F) S1).
    { eapply SAU_s0win.stk_wmono_hiS; [exact STL2|exact WMS|lia]. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut.
    { eapply (BoundedReadAU.bounded_read RNG2 S1 (V_A F) n c2 P (ac_lo F) m2w FR fc).
      all: first [assumption |exact UV2 |exact URV2 |exact URP2 |exact UVI2 |exact UPP2 | lia | unfold ARM_STACK_A, VSIZE, SAU_V_SIZE in *; lia
                 | rewrite E21, E22; unfold zlength in *; lia | eapply rng_sub; [exact FS2|lia|unfold ARM_STACK_A in *; lia] | show26p "BD"] . }
    intros ms3 (z1 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3 & ST3 & SHB3 & SZV3 & SZP3).
    rewrite (ret_pc_even (addr! (AddrAUS.f_dsl_step + 0x2b28))) by retlit.
    
    assert (CL1 : MemInvAo librep hp AI (arm_ctxA F FB) RNG2 d3 s m3 c3 LA LBL errv
                  /\ presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m2w m3).
    { eapply (arm_close_warmSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF (arm_ctxA F FB) RNG2 d2 d3 s m2w m3 c2 c3
                LA LBL errv [(V_A F + 16, V_A F + 24); (S1 - 48, S1)] (S1 - 48)).
      all: first [ exact AOKs | exact MO2w | exact MU3 | exact WM3 | exact MI3 | exact V3 | exact REL3 | exact WF3
                 | reflexivity | assumption
                 | (unfold win_vs; change (V_A (arm_ctxA F FB)) with (V_A F); cbn [arm_ctxA push_fkA ac_sp];
                    repeat (apply Forall_cons; [cbn [fst snd]; first [ (left; unfold SAU_V_SIZE; lia) | (right; lia) ] |]);
                    apply Forall_nil)
                 | (cbn [arm_ctxA push_fkA ac_lo ac_sp]; unfold ARM_STACK_A in *; lia) | show26p "CL1" ]. }
    destruct CL1 as (MO3 & PR23).
    pose proof MO3 as (V3' & REL3' & WF3' & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & SPC3
                       & MEMI3 & STK3 & AUX3 & RTC3 & SZ03 & SW3 & SHZV3 & GLOB3 & _).
    
    assert (FRM2w : frm26 S1 (firstn 16 lo) [spw26 lo 16%nat; spw26 lo 24%nat; spw26 lo 32%nat; spw26 lo 40%nat; spw26 lo 48%nat; spw26 lo 56%nat; spw26 lo 64%nat; spw26 lo 72%nat; spw26 lo 80%nat; wz (V_A F)] FB mid sv m2w).
    { destruct FRM2 as (H & _ & T). split; [|split; [exact SP2w|]]; eapply rw_cells_munchD; [exact H|exact MUS| |exact T|exact MUS|];
        cbn [cells_size csize Nat.add disjoint_from]; rewrite ?cells_size_mapC8_26, ?LSV; repeat split; try exact I; lia. }
    assert (FRM3 : frm26 S1 (firstn 16 lo) [spw26 lo 16%nat; spw26 lo 24%nat; spw26 lo 32%nat; spw26 lo 40%nat; spw26 lo 48%nat; spw26 lo 56%nat; spw26 lo 64%nat; spw26 lo 72%nat; spw26 lo 80%nat; wz (V_A F)] FB mid sv m3).
    { eapply frm26_munch; [exact FRM2w|reflexivity|exact LSV|exact MU3|]. cbn [disjoint_from]. unfold SAU_V_SIZE in *. repeat split; try exact I; lia. }
    
    assert (IN1b : In (AB.mkABlock (AB.ABHeap p1) A1 8208) (map to_ablock (ac_lb (arm_ctxA F FB) ++ LA ++ LBL) ++ ac_fk (arm_ctxA F FB)))
      by exact (In_LBa_l (arm_ctxA F FB) LA LBL _ IN1).
    pose proof (V_apart_blk AI (arm_ctxA F FB) 0 RNG s LA LBL m HP0 AOKs (p1, A1, 8208) IN1) as VB1.
    cbn [ab3_addr ab3_size fst snd] in VB1. change (V_A (arm_ctxA F FB)) with (V_A F) in VB1.
    assert (BY3 : bytes_at psegsAUS m3 D (to_bytes inb)).
    { eapply bytes_at_munchD; [| exact MU3|].
      { eapply bytes_at_munchD; [exact INB2|exact MUS|]. rewrite to_bytes_length26. cbn [disjoint_from]. repeat split; try exact I; lia. } rewrite to_bytes_length26.
      cbn [disjoint_from]; unfold SAU_V_SIZE in *; repeat split; try exact I; first [lia | show26p "BY3"]. }
    assert (SC3 : rw_cells psegsAUS m3 AddrAUS.d_sc_in [C8 (wz D)]).
    { eapply rw_cells_munchD; [| exact MU3| cbn [cells_size csize Nat.add disjoint_from]; repeat split; try exact I;
                                             first [lia | show26p "SC3"]].
      eapply rw_cells_munchD; [|exact MUS|cbn [cells_size csize Nat.add disjoint_from]; repeat split; try exact I; lia].
      eapply rw_cells_munchD; [exact SCI| exact MU2|]. unfold STG.stageWA. change (V_A (arm_ctxA F FB)) with (V_A F).
      cbn [cells_size csize Nat.add disjoint_from]; repeat split; try exact I; first [unfold STG.STAGE_DEPTH_A; lia | show26p "SC2"]. }
    assert (ENV3 : CKB.ck_envA RNG2 m3 D inb).
    { eapply (CKB.ckb_envA_of AI); [exact RTC3| exact GLOB3| exact HP3| exact IN1b| lia| rewrite LN; lia| |exact IBY].
      first [ exact BY3 | (unfold zb, to_bytes in *; exact BY3) | (unfold CkAShadow.zb, to_bytes in *; exact BY3) | show26p "ZB" ]. }
    
    assert (KH : KHIGH <= ac_lo F) by exact (CKB.ckb_khighA (arm_ctxA F FB) AOKs).
    destruct (CKB.ckb_imgA (arm_ctxA F FB) RNG2 FPA2) as (RIa & RIS).
    assert (K26 : C26.K26 RNG2 (ac_lo F) S1 D inb).
    { unfold C26.K26. rewrite LN.
      do 14 (split; [ first [ exact KH | exact RIa | exact RIS | exact FI2 | exact S1A
                          | (eapply rng_sub; [exact FS2| lia| unfold ARM_STACK_A in *; lia])
                          | (unfold ARM_STACK_A, SAU_V_SIZE in *; lia) | show26p "K26" ] | ]). exact IBY. }
    assert (CS3 : C26.cs26 RNG2 (ac_lo F) S1 D inb m3 m3
                    [spw26 lo 16%nat; spw26 lo 24%nat; spw26 lo 32%nat; spw26 lo 40%nat; spw26 lo 48%nat; spw26 lo 56%nat; spw26 lo 64%nat;
                     spw26 lo 72%nat; spw26 lo 80%nat; wz (V_A F)]).
    { destruct FRM3 as (_ & FS3 & _).
      constructor; [exact MI3| exact ST3| exact ENV3| exact SC3| exact FS3| reflexivity
                   | apply munch_refl| apply wmono_refl]. }
    
    rewrite ECUT.
     
    eapply (ChecksumBandAU.checksum_calls _ RNG2 (ac_lo F) S1 D n cut inb m3 m3 (spw26 lo 16%nat) (spw26 lo 24%nat) (spw26 lo 32%nat) (spw26 lo 40%nat) (spw26 lo 48%nat) (spw26 lo 56%nat) (spw26 lo 64%nat) (spw26 lo 72%nat) (spw26 lo 80%nat) (wz (V_A F))); [exact K26|exact LN|exact CUTR|exact CS3|].
    intros m4a q0 q1 q2 b1 b2 b3 b4 b5 b6 b7 q3 q4 q5 q6 C4.
    destruct C4 as [MI4a ST4 ENV4 SC4 SP4a LEN4 MU4a WM4a].
    destruct (C26.ranges26 D n cut inb IBY LN NB CUTR) as (Ra & Rc & Ra1 & Ra2 & Rc1 & Rc2 & Rg & Gnz & Rac & Rcc & Rcg).
    eapply (ChecksumNotesAU.note_1 _ RNG2 m4a FR fc S1 (C26.a26 inb) (C26.a1_26 cut inb) (C26.ac26 n cut inb)
       (C26.a26 inb) (C26.c26 D inb) (C26.cc26 D n cut inb) (C26.cg26 D n cut inb) cut (C26.c26 D inb) n (V_A F)
       (spw26 lo 24%nat) (wz (C26.cc26 D n cut inb)) (wz (C26.gen26 n cut)) (wz (C26.a2_26 cut inb))).
    1: exact S1P. 1: exact S1H. 1: exact S1A8. 1: exact MI4a. 1: exact SP4a.
    1: eapply rng_sub; [exact FS2|lia|unfold ARM_STACK_A in *; lia].
    1-7: clear - Ra Rc Rac Rcc Rcg; lia.
    intros m4 MUST WMST MI4 SP4.
     
    assert (MU4 : munch [(S1 - 176,S1);(S1 + 16,S1 + 96)] m3 m4).
    { eapply munch_trans; [exact MU4a|]. eapply munch_weaken; [|exact MUST]. intros a H; exact (proj2 H). }
    assert (WM4 : wmono psegsAUS m3 m4) by (eapply wmono_trans; eassumption).
    
    assert (V4 : VAT psegsAUS m4 (V_A F) c3).
    { unfold VAT in *. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.rw_cells_munch psegsAUS);
        [exact V3| exact MU4|]. intros x Hx. rewrite vcells_size in Hx.
      unfold VSIZE in Hx. cbn [outside]. repeat split; try exact I; unfold SAU_V_SIZE in *; lia. }
    assert (CL2 : MemInvAo librep hp AI (arm_ctxA F FB) RNG2 d3 s m4 c3 LA LBL errv
                  /\ presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m3 m4).
    { eapply (arm_close_warmSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF (arm_ctxA F FB) RNG2 d3 d3 s m3 m4 c3 c3
                LA LBL errv [(S1 - 176, S1); (S1 + 16, S1 + 96)] (S1 - 176)).
      all: first [ exact AOKs | exact MO3 | exact MU4 | exact WM4 | exact MI4 | exact V4 | exact REL3 | exact WF3
                 | reflexivity
                 | (unfold win_vs; cbn [arm_ctxA push_fkA ac_sp];
                    repeat (apply Forall_cons; [cbn [fst snd]; right; lia |]); apply Forall_nil)
                 | (cbn [arm_ctxA push_fkA ac_lo ac_sp]; unfold ARM_STACK_A in *; lia) | show26p "CL2" ]. }
    destruct CL2 as (MO4 & PR34).
    
    assert (FRM4 : frm26 S1 (firstn 16 lo) (ChecksumBandAU.checksum_spill D n cut inb (wz (C26.a1_26 cut inb)) (wz (V_A F))) FB mid sv m4).
    { destruct FRM3 as (FA3 & _ & FT3). split; [| split].
      - eapply rw_cells_munchD; [exact FA3| exact MU4|].
        cbn [cells_size csize Nat.add disjoint_from]; repeat split; try exact I; first [lia | show26p "FA4"].
      - exact SP4.
      - eapply rw_cells_munchD; [exact FT3| exact MU4|]. cbn [cells_size csize]. rewrite cells_size_mapC8_26, LSV.
        cbn [disjoint_from]; repeat split; try exact I; first [lia | show26p "FT4"]. }
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    
    assert (EF1 : zfirstn cut inb = firstn (Z.to_nat cut) inb) by (first [reflexivity | show26p "ZF"]).
    assert (EF2 : zskipn cut inb = skipn (Z.to_nat cut) inb) by (first [reflexivity | show26p "ZS"]).
    assert (FB1 : Forall (fun b => 0 <= b < 256) (firstn (Z.to_nat cut) inb)) by (apply C26.Forall_firstn26; exact IBY).
    assert (FB2 : Forall (fun b => 0 <= b < 256) (skipn (Z.to_nat cut) inb)) by (apply C26.Forall_skipn26; exact IBY).
    assert (EQa : C26.a26 inb = adler32_m (adler32_m 0 None) (Some inb)) by (apply PAU.adler26_agree; exact IBY).
    assert (EQc : C26.c26 D inb = crc32_m (crc32_m 0 None) (Some inb)) by (apply PAU.crc26_agree; exact IBY).
    assert (EQa1 : C26.a1_26 cut inb = adler32_m (adler32_m 0 None) (Some (zfirstn cut inb)))
      by (rewrite EF1; apply PAU.adler26_agree; exact FB1).
    assert (EQa2 : C26.a2_26 cut inb = adler32_m (adler32_m 0 None) (Some (zskipn cut inb)))
      by (rewrite EF2; apply PAU.adler26_agree; exact FB2).
    assert (EQc1 : C26.c1_26 D cut inb = crc32_m (crc32_m 0 None) (Some (zfirstn cut inb)))
      by (rewrite EF1; apply PAU.crc26_agree; exact FB1).
    assert (EQc2 : C26.c2_26 D cut inb = crc32_m (crc32_m 0 None) (Some (zskipn cut inb)))
      by (rewrite EF2; apply PAU.crc26_agree; exact FB2).
    assert (EQac : C26.ac26 n cut inb
                   = adler32_combine_m (adler32_m (adler32_m 0 None) (Some (zfirstn cut inb)))
                       (adler32_m (adler32_m 0 None) (Some (zskipn cut inb))) (n - cut))
      by (unfold C26.ac26; rewrite adler32_combine_agree, EQa1, EQa2; reflexivity).
    assert (Egen : C26.gen26 n cut = crc32_combine_gen_m (n - cut))
      by (unfold C26.gen26; apply crc32_combine_gen_agree).
    assert (Ecc : C26.cc26 D n cut inb
                  = crc32_combine_m (crc32_m (crc32_m 0 None) (Some (zfirstn cut inb)))
                      (crc32_m (crc32_m 0 None) (Some (zskipn cut inb))) (n - cut))
      by (unfold C26.cc26; rewrite <- EQc1, <- EQc2; apply crc32_combine_agree; exact Rc1).
    assert (Ecg : C26.cg26 D n cut inb
                  = crc32_combine_op_m (crc32_m (crc32_m 0 None) (Some (zfirstn cut inb)))
                      (crc32_m (crc32_m 0 None) (Some (zskipn cut inb))) (crc32_combine_gen_m (n - cut)))
      by (unfold C26.cg26; rewrite <- EQc1, <- EQc2, <- Egen; apply crc32_combine_op_agree; [exact Rc1| lia]).
    rewrite <- Ecg, <- Ecc, <- Egen, <- EQac, <- EQa1, <- EQa2, <- EQc1, <- EQc2, <- EQa, <- EQc.
    unfold PAU.tail26. cbv zeta.
    
    assert (DJN : disjoint_from (NS.noteWA (arm_ctxA F FB) S1) S1 224).
    { unfold NS.noteWA. change (V_A (arm_ctxA F FB)) with (V_A F).
      cbn [disjoint_from arm_ctxA push_fkA ac_lo ac_L]. rewrite !shadow_of_div.
      pose proof FKR as FKR'. unfold AB.ablk, AB.KLS, AB.AIMG_HI in FKR'. cbn [arm_ctxA push_fkA ac_L] in FKR'.
      unfold SHB, AFake_iface.FAKESZ, SAU_V_SIZE in *.
      repeat split; try exact I; first [lia | (Z.div_mod_to_equations; lia) | show26p "DJN"]. }
    assert (LD : d_pc d <= d_fe d) by lia.
    destruct RMa as (RM1 & RM2 & RM3).
    assert (OBall : d_out_bytes d + 717 < 2^63)
      by (unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; first [lia | show26p "OBALL"]).
    assert (OB3 : d_out_bytes d3 + 717 < 2^63) by (rewrite F3OB, F2OB; lia).
    assert (Ra0 : 0 <= n < 2^64) by (clear - N0 NB; lia).
    assert (Rcut0 : 0 <= cut < 2^64) by (clear - CUTR NB; lia).
    
    eapply implMDA_bindD26.
    { eapply (NOTE (arm_ctxA F FB) RNG2 d3 s m4 c3 ZF_checksum_n _
                [PLM.PA_lu n; PLM.PA_lu cut; PLM.PA_lu (C26.a26 inb); PLM.PA_lu (C26.c26 D inb);
                 PLM.PA_i (if ((C26.a26 inb =? C26.a26 inb) && (C26.c26 D inb =? C26.c26 D inb)
                                && (C26.a26 inb =? C26.ac26 n cut inb) && (C26.c26 D inb =? C26.cc26 D n cut inb)
                                && (C26.c26 D inb =? C26.cg26 D n cut inb))%bool then 1 else 0)]
                AddrAUS.d___str__75 S1 []).
      - exact AOKs.
      - exact FPA2.
      - exact (ex_intro _ LA (ex_intro _ LBL (ex_intro _ errv MO4))).
      - exact SMF0.
      - exact SMF3.
      - cbn [arm_ctxA push_fkA ac_sp]. unfold NS.NOTE_STACK_A, ARM_STACK_A. clear - ESP. lia.
      - cbn [arm_ctxA push_fkA ac_sp]. unfold zlength. cbn [length Z.of_nat]. clear - ESP. lia.
      - exact S1A.
      - first [ (cbn [u64s]; apply bytes_at_nil; clear - S1P S1H; lia)
              | (cbn; split; [unfold ARM_STACK_A in *; lia| split; [cbn [length Z.of_nat]; unfold ARM_STACK_A in *; lia
                                                                  | intros i Hi; exfalso; cbn in Hi; exact (Nat.nlt_0_r i Hi)]])
              | show26p "STW" ].
      - split; [|split; vm_compute; reflexivity]. eapply LiteralDataAU.literal_checked; [vm_compute; reflexivity| | |].
        + exact (minvc_mem_inv26 _ _ _ _ _ _ (ex_intro _ LA (ex_intro _ LBL (ex_intro _ errv MO4)))).
        + pose proof MO4 as MM. apply (fun H : glob_shzSAU m4 => proj1 H). destruct MM as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G & _); exact G.
        + exact (proj1 (proj2 (proj2 (proj2 FPA2)))).
      - cbn [NS.args_staticA NS.arg_staticA app].
        split; [lu26 Ra0|]. split; [lu26 Rcut0|]. split; [lu26 Ra|]. split; [lu26 Rc|].
        destruct ((C26.a26 inb =? C26.a26 inb) && (C26.c26 D inb =? C26.c26 D inb) && (C26.a26 inb =? C26.ac26 n cut inb)
                  && (C26.c26 D inb =? C26.cc26 D n cut inb) && (C26.c26 D inb =? C26.cg26 D n cut inb))%bool;
          cbn; repeat split; first [lia | reflexivity | exact I | (vm_compute; reflexivity) | show26p "ARGS1"].
      - first [ (apply zline_checksum; [lia| lia| lia| lia|];
                 destruct ((C26.a26 inb =? C26.a26 inb) && (C26.c26 D inb =? C26.c26 D inb) && (C26.a26 inb =? C26.ac26 n cut inb)
                           && (C26.c26 D inb =? C26.cc26 D n cut inb) && (C26.c26 D inb =? C26.cg26 D n cut inb))%bool; cbn; lia)
              | show26p "REN1" ].
      - first [ (vm_compute; reflexivity) | show26p "FPC1" ].
      - apply l26_1_len.
      - PAU.line_bytes.
      - lia.
      - exact FRM. }
    cbv beta. intros [] d5' s5 RNG5 ms5 (FK5 & PO5). unfold NS.note_postA in PO5.
    destruct PO5 as (o0 & o1 & o2 & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & o3 & o4 & o5 & o6 & FR5 & fc5 & m5 & -> & FC5 & Ed5
                     & MC5 & PR5 & MU5 & WM5 & UP5).
    cbn [snd] in Ed5. subst d5'.
    rewrite (ret_pc_even (addr! (AddrAUS.f_dsl_step + 0x2d24))) by retlit.
    match goal with |- context [NS.vnote_dA true ?l _] => set (l1 := l) in * end.
    assert (LL1 : 1 <= zlength l1 <= 239) by (first [ (unfold l1; apply l26_1_len) | show26p "LL1" ]).
    pose proof (vnote_dA_pcfe26 true l1 d3) as (PC5 & FE5 & OB5e).
    assert (DI3 : dinv d3) by (eapply K25.prstep_dinv; [exact PS23| lia| exact DI2]).
    assert (FPA5 : fpA (arm_ctxA F FB) RNG5)
      by (eapply (AFpZoneSAU.fpA_fpk_minvc AI librep hp); [exact AOKs| exact MC5| exact FK5| exact FPA2]).
    assert (FRM5 : frm26 S1 (firstn 16 lo) (ChecksumBandAU.checksum_spill D n cut inb (wz (C26.a1_26 cut inb)) (wz (V_A F))) FB mid sv m5)
      by (eapply frm26_munch; [exact FRM4| reflexivity| exact LSV| exact MU5| exact DJN]).
    
    apply implMDA_prefix26.
    eapply (ChecksumNotesAU.note_2 _ RNG5 m5 FR5 fc5 S1 (C26.a1_26 cut inb) (C26.a2_26 cut inb) (C26.ac26 n cut inb) (C26.a26 inb) (V_A F)
              (wz (C26.ac26 n cut inb)) (wz (C26.cc26 D n cut inb)) (wz (C26.gen26 n cut)) (wz (C26.c26 D inb)) (wz (C26.c26 D inb)) (wz (C26.a26 inb)) (wz (C26.a26 inb)) (wz (V_A F)));
      [exact S1P| exact S1H|exact S1A8| exact (minvc_mem_inv26 _ _ _ _ _ _ MC5)| exact (proj1 (proj2 FRM5))
      | destruct FPA5 as (FS5 & _); cbn [arm_ctxA push_fkA ac_lo ac_L] in FS5; eapply rng_sub; [exact FS5| lia| unfold ARM_STACK_A in *; lia] |].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD26.
    { eapply (NOTE (arm_ctxA F FB) RNG5 (NS.vnote_dA true l1 d3) s5 m5 _ ZF_adler_z _
                [PLM.PA_lu (C26.a26 inb); PLM.PA_lu (C26.a1_26 cut inb); PLM.PA_lu (C26.a2_26 cut inb);
                 PLM.PA_lu (C26.ac26 n cut inb)] AddrAUS.d___str__76 S1 []).
      - exact AOKs.
      - exact FPA5.
      - exact MC5.
      - exact SMF0.
      - exact SMF3.
      - cbn [arm_ctxA push_fkA ac_sp]. unfold NS.NOTE_STACK_A, ARM_STACK_A. clear - ESP. lia.
      - cbn [arm_ctxA push_fkA ac_sp]. unfold zlength. cbn [length Z.of_nat]. clear - ESP. lia.
      - exact S1A.
      - first [ (cbn [u64s]; apply bytes_at_nil; clear - S1P S1H; lia)
              | (cbn; split; [unfold ARM_STACK_A in *; lia| split; [cbn [length Z.of_nat]; unfold ARM_STACK_A in *; lia
                                                                  | intros i Hi; exfalso; cbn in Hi; exact (Nat.nlt_0_r i Hi)]])
              | show26p "STW" ].
      - split; [|split; vm_compute; reflexivity]. eapply LiteralDataAU.literal_checked; [vm_compute; reflexivity| | |].
        + exact (minvc_mem_inv26 _ _ _ _ _ _ MC5).
        + pose proof MC5 as (xx & yy & zz & MM). apply (fun H : glob_shzSAU m5 => proj1 H). destruct MM as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G & _); exact G.
        + exact (proj1 (proj2 (proj2 (proj2 FPA5)))).
      - cbn [NS.args_staticA NS.arg_staticA app].
        split; [lu26 Ra|]. split; [lu26 Ra1|]. split; [lu26 Ra2|]. split; [lu26 Rac| try exact I].
      - first [ (apply zline_adler_z; lia) | (apply zline_adler_z; assumption) | show26p "REN2" ].
      - first [ (vm_compute; reflexivity) | show26p "FPC2" ].
      - apply l26_2_len.
      - PAU.line_bytes.
      - rewrite OB5e. clear - OB3 LL1. unfold zlength in *; lia.
      - exact FC5. }
    cbv beta. intros [] d6' s6 RNG6 ms6 (FK6 & PO6). unfold NS.note_postA in PO6.
    destruct PO6 as (o0' & o1' & o2' & r0' & r1' & r2' & r3' & r4' & r5' & r6' & r7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & ->
                     & FC6 & Ed6 & MC6 & PR6 & MU6 & WM6 & UP6).
    cbn [snd] in Ed6. subst d6'.
    rewrite (ret_pc_even (addr! (AddrAUS.f_dsl_step + 0x2d44))) by retlit.
    match goal with |- context [NS.vnote_dA true ?l (NS.vnote_dA true l1 d3)] => set (l2 := l) in * end.
    assert (LL2 : 1 <= zlength l2 <= 239) by (first [ (unfold l2; apply l26_2_len) | show26p "LL2" ]).
    pose proof (vnote_dA_pcfe26 true l2 (NS.vnote_dA true l1 d3)) as (PC6 & FE6 & OB6e).
    assert (FPA6 : fpA (arm_ctxA F FB) RNG6)
      by (eapply (AFpZoneSAU.fpA_fpk_minvc AI librep hp); [exact AOKs| exact MC6| exact FK6| exact FPA5]).
    assert (FRM6 : frm26 S1 (firstn 16 lo) (ChecksumBandAU.checksum_spill D n cut inb (wz (C26.a1_26 cut inb)) (wz (V_A F))) FB mid sv m6)
      by (eapply frm26_munch; [exact FRM5| reflexivity| exact LSV| exact MU6| exact DJN]).
    
    apply implMDA_prefix26.
    eapply (ChecksumNotesAU.note_3 _ RNG6 m6 FR6 fc6 S1 (C26.c1_26 D cut inb) (C26.c2_26 D cut inb) (C26.cc26 D n cut inb) (C26.cg26 D n cut inb) (C26.c26 D inb) (C26.gen26 n cut) (V_A F)
              (wz (C26.ac26 n cut inb)) (wz (C26.a1_26 cut inb)) (wz (C26.a2_26 cut inb)) (wz (C26.c26 D inb)) (wz (C26.c26 D inb)) (wz (C26.a26 inb)) (wz (C26.a26 inb)) (wz (V_A F)));
      [exact S1P| exact S1H|exact S1A8| exact (minvc_mem_inv26 _ _ _ _ _ _ MC6)| exact (proj1 (proj2 FRM6))
      | destruct FPA6 as (FS6 & _); cbn [arm_ctxA push_fkA ac_lo ac_L] in FS6; eapply rng_sub; [exact FS6| lia| unfold ARM_STACK_A in *; lia] |].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD26.
    { eapply (NOTE (arm_ctxA F FB) RNG6 (NS.vnote_dA true l2 (NS.vnote_dA true l1 d3)) s6 m6 _ ZF_crc_z _
                [PLM.PA_lu (C26.c26 D inb); PLM.PA_lu (C26.c1_26 D cut inb); PLM.PA_lu (C26.c2_26 D cut inb);
                 PLM.PA_lu (C26.cc26 D n cut inb); PLM.PA_lu (C26.gen26 n cut); PLM.PA_lu (C26.cg26 D n cut inb)]
                AddrAUS.d___str__77 S1 []).
      - exact AOKs.
      - exact FPA6.
      - exact MC6.
      - exact SMF0.
      - exact SMF3.
      - cbn [arm_ctxA push_fkA ac_sp]. unfold NS.NOTE_STACK_A, ARM_STACK_A. clear - ESP. lia.
      - cbn [arm_ctxA push_fkA ac_sp]. unfold zlength. cbn [length Z.of_nat]. clear - ESP. lia.
      - exact S1A.
      - first [ (cbn [u64s]; apply bytes_at_nil; clear - S1P S1H; lia)
              | (cbn; split; [unfold ARM_STACK_A in *; lia| split; [cbn [length Z.of_nat]; unfold ARM_STACK_A in *; lia
                                                                  | intros i Hi; exfalso; cbn in Hi; exact (Nat.nlt_0_r i Hi)]])
              | show26p "STW" ].
      - split; [|split; vm_compute; reflexivity]. eapply LiteralDataAU.literal_checked; [vm_compute; reflexivity| | |].
        + exact (minvc_mem_inv26 _ _ _ _ _ _ MC6).
        + pose proof MC6 as (xx & yy & zz & MM). apply (fun H : glob_shzSAU m6 => proj1 H). destruct MM as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G & _); exact G.
        + exact (proj1 (proj2 (proj2 (proj2 FPA6)))).
      - cbn [NS.args_staticA NS.arg_staticA app].
        split; [lu26 Rc|]. split; [lu26 Rc1|]. split; [lu26 Rc2|]. split; [lu26 Rcc|]. split; [lu26 Rg|].
        split; [lu26 Rcg| try exact I].
      - first [ (apply zline_crc_z; lia) | (apply zline_crc_z; try assumption; lia) | show26p "REN3" ].
      - first [ (vm_compute; reflexivity) | show26p "FPC3" ].
      - apply l26_3_len.
      - PAU.line_bytes.
      - rewrite OB6e, OB5e. clear - OB3 LL1 LL2. unfold zlength in *; lia.
      - exact FC6. }
    cbv beta. intros [] d7' st7 RNG7 ms7 (FK7 & PO7). unfold NS.note_postA in PO7.
    destruct PO7 as (o0'' & o1'' & o2'' & r0'' & r1'' & r2'' & r3'' & r4'' & r5'' & r6'' & r7'' & o3'' & o4'' & o5'' & o6''
                     & FR7 & fc7 & m7 & -> & FC7 & Ed7 & MC7 & PR7 & MU7 & WM7 & UP7).
    cbn [snd] in Ed7. subst d7'.
    rewrite (ret_pc_even (addr! (AddrAUS.f_dsl_step + 0x2d6c))) by retlit.
    match goal with |- context [NS.vnote_dA true ?l (NS.vnote_dA true l2 (NS.vnote_dA true l1 d3))] => set (l3 := l) in * end.
    assert (LL3 : 1 <= zlength l3 <= 239) by (first [ (unfold l3; apply l26_3_len) | show26p "LL3" ]).
    assert (FRM7 : frm26 S1 (firstn 16 lo) (ChecksumBandAU.checksum_spill D n cut inb (wz (C26.a1_26 cut inb)) (wz (V_A F))) FB mid sv m7)
      by (eapply frm26_munch; [exact FRM6| reflexivity| exact LSV| exact MU7| exact DJN]).
    
    apply implMDA_prefix26.
    eapply (ChecksumControlAU.finish _ RNG7 m7 FR7 fc7).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    first [ apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_retD' RNG7) | show26p "RETD" ].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
    
    assert (PRA : presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m7).
    { eapply presFA_trans; [exact PR2|]. eapply presFA_trans; [exact PR2w|]. eapply presFA_trans; [exact PR23|]. eapply presFA_trans; [exact PR34|].
      eapply presFA_trans; [exact PR5|]. eapply presFA_trans; [exact PR6| exact PR7]. }
    assert (DK7 : dfkA FB m7) by (eapply (dfkA_presSA AI F FB m m7); [exact FBV| clear - BK; unfold AB.ablk, AB.AIMG_HI, AB.KLS in BK; lia| exact DK| exact PRA]).
    assert (L88 : length lo = 96%nat) by (pose proof DF as [[WF _] _]; clear - WF; cbn [cells_wf cell_wf] in WF; tauto).
    assert (DF7 : dframeA F FB (firstn 16 lo ++ concat (map Mem.le8 (ChecksumBandAU.checksum_spill D n cut inb (wz (C26.a1_26 cut inb)) (wz (V_A F))))) mid sv m7).
    { destruct FRM7 as (FA7 & FS7 & FT7).
      eapply dframe_close26; [rewrite length_firstn, L88; reflexivity| reflexivity| exact FA7| exact FS7| exact FT7]. }
    assert (AF7 : arm_frame d (NS.vnote_dA true l3 (NS.vnote_dA true l2 (NS.vnote_dA true l1 d3))))
      by (apply arm_frame26; [exact PS03| exact LD| unfold zlength in *; lia| unfold zlength in *; lia
                              | unfold zlength in *; lia]).
    split.
    - eapply AFpZone.fpk_le_l; [exact FL2|]. eapply AFpZone.fpk_trans; [exact FK5|].
      eapply AFpZone.fpk_trans; [exact FK6| exact FK7].
    - eapply (KIT.arm_exitSA librep hp AI F FB 26%N d _ m m7 sv _ _ DSL_OK st7 RNG7 _ mid).
      + exact FC7.
      + unfold DSL_OK. lia.
      + exact (ex_intro _ _ MC7).
      + exact DF7.
      + exact DK7.
      + first [ (eapply presFA_weaken; [exact PRA| intros a Ha; unfold winArmSAU; right; exact Ha])
              | (eapply presFA_weaken; [| exact PRA]; intros a Ha; unfold winArmSAU; right; exact Ha)
              | show26p "PRW" ].
      + exact AF7.
  Qed.

  Theorem SAU_A26_proof :
    arm_stmtSAUx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 26%N.
  Proof using rc RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA
              Z26S LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF STAGE NOTE.
    exact (arm_stmtSAUx_of RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA
             26%N sa26_core).
  Qed.
End Arm26SA.
