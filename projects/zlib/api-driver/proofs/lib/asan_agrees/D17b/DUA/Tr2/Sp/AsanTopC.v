(*        (                ),             EDITION s7-r1, over my s7-r0                                   THE PLAIN-ONLY CUT
   (            's word after       ;           's split of the closing): the plain machine's records now stand in the
   NEW plain-only text Orig/DP/DslClosedPlainO.v be5617949f28ae2ec7a4474ec75d812d (the plain half of the closing r2,
   word for word), so this text Requires THAT text and no longer the closing Orig/DslZlibClosed (through which the
   whole UBSan proof stood in the ASan top's cone). FOUR lines change, by the qualifier only: the Require line, and
   `DslZlibClosed.` reads `DslClosedPlainO.` in HOLE_O_arm13's type (librepP) and in PIMPLZ's two lines (AMP, MUTP).
   NO statement changes: [zc_dsl_asan_closed] prints as before but for that qualifier inside HOLE_O_arm13's type.
   Where the head below says `DslZlibClosed`, read: the closing r2, whose plain half DslClosedPlainO now is. *)
(*        (                ),             EDITION s7-r0 of Orig/DUA/Sp/AsanTopC.v AT THE NO-PATCH ASan IMAGE, over the
   book's bytes                                  (seat P's form-A twin of             's r4 text; its own line and
   head are kept below: "A DRAFT, NEVER COMPILED" is said of         , not of this edition), to stand with my
   AsanTopT s7-r0,       's AsanTopI s8-r3 5aeadd46 and           's closing r2 Orig/DslZlibClosed.v c863e8fe.
   Made by tool (                     , spec                                  ).
   WHAT THIS EDITION SAYS: AT THE NO-PATCH IMAGE [zc_dsl_asan_closed] CANNOT BE CLOSED WITH NO PREMISE: ARM 13
   (deflateResetKeep's guard) HAS NO TOP THERE, on either side: the model's test for it is not in the no-patch code
   (            's ruling: "owed at the delivered image"). So the top is stated UNDER TWO NAMED HYPOTHESES, each in
   the exact words of the text that leaves it open, in a Section [ClosedA]:
     HOLE_O_arm13 : plain arm 13 in the B form: the closing r2's hypothesis of the same name (DslZlibClosed.v
                             l.596), word for word (its ZSTEP / ZKD / ZKI / ZSD / ZSI are ZArmsModel's; its librepP
                    is DslZlibClosed.librepP; its hpP is LibRepP.hpP). DslZlibClosed.AMP stands under it;
     A13B         : ASan arm 13 at the instance in the record's form: AsanTopT.arm13_instA (AsanTopI s8-r3's
                    Section hypothesis A13B with RESV free).
   At the delivered image both are filled by hand rows and the Section's two hypotheses go.
   THE CHANGES against 6531e565, all of them: (1) the Require line 30 no longer names ASpMachI4a; ONE Require line
   is added (ArmStmtP, LibRepP: the hole's words); (2) the head's last sentence and the comment above the top say
   "under the two arm 13 hypotheses"; (3) PIMPLZ and the top stand inside Section ClosedA after the two
   hypotheses; PIMPLZ's four lines are unchanged (its `eapply DslZlibClosed.AMP; assumption` now meets the hole);
   (4) the top's proof ends with one more bullet, `exact A13B` (zc_dsl_asanT2's new last premise).
   The top's STATEMENT (the line after `Theorem zc_dsl_asan_closed :`) is unchanged, word for word. *)
(*        patch rows, the delivered ASan image: BOTH ARM 13 HYPOTHESES ARE OUT: the moved plain-only text's AMP (DslClosedPlainO) takes no premise (its own patch rows fill plain arm 13) and the instance has ASan arm 13's top (      's rows): Section ClosedA states no hypothesis and [zc_dsl_asan_closed] HAS NO PREMISE *)
(* seat P (           , on loan to             )             AN ORIG TWIN, A DRAFT, NEVER COMPILED: the 2 hunks of the staged form-A edition                            carried by tool onto the Orig text         ; names re-pathed in the new lines: 2 *)
(*              (the ASan top at THE instance,           ; r4           ): AsanTopT.zc_dsl_asanT2 applied at the plain instance
   (ZArmsModel's ZSTEP / ZKD / ZKI / ZSD / ZSI) with the UBSan top's own records for the plain side:
   - AM / AR / LIBINV_OKH: ZArmsModel's at OIdef.OI_D, with ZArmsAll's arms (as DslZlibClosed.zc_dsl_ubsan_closed);
   - PIMPL: DslClosedP.plainD_impl_closed with DslZlibClosed's AMP / MUTP and BudConc.bud_keep_mut;
   - MOKP: ModelOKD.model_okD_P;
   - J3_A: g-residue's J3AsanC.j3_asanC (LIBINV_CAP from the model record's li_facts);
   - MOK1_A / ROOM_A (r2):          's MODEL-OK splice, MokSpliceA.mok_splice / room_splice (no hypotheses);
   - FSTEP2 (r3): [fstep2_S] below, MokA.fstepS2 within AProto.fstepS, by NodesA's DONTNEED step (          's       );
   - GSN_PP / GSN_PA_A (r4): check C' (the narrow check at deflateParams): GSN_PP is proved inside
     DslZlibClosed (ZdParamsP.gsn_okP); GSN_PA_A is no longer a premise of AsanTopT r3 (ZdParamsA14 proves arm 4's
     guard fact itself,        ).
   [zc_dsl_asan_closed] is the ASan top at SanitizerBudgets, under the two arm 13 hypotheses of Section ClosedA
   (edition s7-r0; at the delivered image: with no premise). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad PState Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import TopLevelGenU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AProto AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg PlainImplInst. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Pf Require P_C_inst1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_j2pBase A_j2pMain AsanTopDefs AsanTopT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J3 Require J3AsanC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokA MokSpliceA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require SpinAlgU2.   (*              zc_dsl_asan_srz_closed *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require ZdParamsP.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim MSafe MSafeP MPaths STree Malloc Stdio Driver
  StepB KLink KEv KEvP ModelInv EquivShared EquivProg RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ProgD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ZTopDsl. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import EquivD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsModel. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsAll. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ModelOKD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require BudConc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require BlkConc.   (*         blk_keep_mut (the dsk_blk carrier) *)
(*        patch row, the delivered ASan image: this Require line served HOLE_O_arm13's words only and is OUT: From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ArmStmtP LibRepP. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

(** THE plain instance's library invariant (the UBSan top's: LibInvD.libinvD at OI_D) and its records *)
#[local] Definition LIBZ : dstate bptr zt zobj -> Prop := ZArmsModel.libinv OIdef.OI_D.
#[local] Definition AMZ : arm_model ZArmsModel.ZSTEP ZArmsModel.ZKD ZArmsModel.ZKI LIBZ :=
  ZArmsModel.AM OIdef.OI_D OIdef.OI_D_def OIdef.OI_D_inf (ZArmsAll.ARMS_P_of ZArmsAll.ARMS_P_none)
    (ZArmsAll.ARMS_L_of ZArmsAll.ARMS_L_none).
#[local] Definition ARZ : arm_rsim ZArmsModel.ZSTEP ZArmsModel.ZKD ZArmsModel.ZKI :=
  ZArmsModel.AR (ZArmsAll.ARMS_R_of ZArmsAll.ARMS_R_none).
#[local] Definition OKHZ : forall d, LIBZ d -> OKH (d_h d) := ZArmsModel.LIBINV_OKH OIdef.OI_D (fun _ H => H).
(** J3's block cap: the model record's li_facts (lf_count) *)
Lemma CAPZ : forall d, dinv d -> LIBZ d -> Z.of_nat (length (d_blocks d)) <= CapsD.LIB_CAP.
Proof. intros d Hd Hl. destruct (li_facts _ _ _ _ AMZ d Hd Hl). assumption. Qed.
#[local] Definition MOKPZ :=
  ModelOKD.model_okD_P ZArmsModel.ZSTEP ZArmsModel.ZKD ZArmsModel.ZKI ZArmsModel.ZSD ZArmsModel.ZSI LIBZ AMZ.

(** FSTEP2: MokA's footprint step is within AProto.fstepS. At a DONTNEED it is NodesA.fstepA's NMadvise clause (the
    range drop,       ) and fstepS asks nothing more; every other node steps as AProto.fstepS itself *)
Lemma fstep2_S : forall n rsp R R', MokA.fstepS2 n rsp R R' -> AProto.fstepS n rsp R R'.
Proof.
  intros n rsp R R' H. destruct n; try exact H.
  unfold MokA.fstepS2 in H.
  lazymatch type of H with
  | (if ?b then _ else _) => destruct b; [split; [exact H | constructor] | exact H]
  end.
Qed.

Section ClosedA.
  (** s7-r0: PLAIN ARM 13 IN THE B FORM: the closing r2's hypothesis HOLE_O_arm13 (Orig/DslZlibClosed.v c863e8fe
      l.596), word for word. Owed at the delivered image: plain arm 13 has no O top at the no-patch image *)
  (*        patch row, the delivered ASan image: the Section hypothesis stood here (plain arm 13, B form); the moved plain-only text's AMP (DslClosedPlainO) takes no premise; a comment opens here and closes after its third line: Hypothesis HOLE_O_arm13 : forall rc : runConstT,
    @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ArmStmtP.arm_stmtPxB rc ZArmsModel.ZSTEP ZArmsModel.ZKD ZArmsModel.ZKI
      ZArmsModel.ZSD ZArmsModel.ZSI DslClosedPlainO.librepP OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.LibRepP.hpP 13%N. *)
  (** s7-r0: ASan ARM 13 AT THE INSTANCE in the record's form (AsanTopT.arm13_instA = AsanTopI's A13B, RESV free).
      Owed at the delivered image: ASan arm 13 has no top at the no-patch image *)
  (*        patch row, the delivered ASan image: the Section hypothesis `A13B : AsanTopT.arm13_instA` stood here: AsanTopT.zc_dsl_asanT2 has no arm premise at this image *)

(** the plain machine obligation, as zc_dsl_ubsan_closed's (r4: DslZlibClosed's AMP / MUTP take no guard fact now) *)
Lemma PIMPLZ : plainD_impl_stmt ZArmsModel.ZSTEP ZArmsModel.ZKD ZArmsModel.ZKI ZArmsModel.ZSD ZArmsModel.ZSI.
Proof.
  exact (PlainImplInst.plainD_impl_instP (fun rc => @P_C_inst1.target_run_instP1 rc)).
Qed.

(** THE ASan TOP at SanitizerBudgets, at the instance: no premise (       patch row, the delivered ASan image) *)
Theorem zc_dsl_asan_closed :
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    (mkImage DPImg.psegs DPImg.p_init_pc DPImg.p_phdrs) (mkImage AImg.asegs AImg.a_init_pc AImg.a_phdrs).
Proof.
  apply (AsanTopT.zc_dsl_asanT2 ZArmsModel.ZSTEP ZArmsModel.ZKD ZArmsModel.ZKI ZArmsModel.ZSD ZArmsModel.ZSI LIBZ
           AMZ ARZ OKHZ PIMPLZ MOKPZ (fun rc => @MokSpliceA.mok_splice rc) fstep2_S).
  - intros rc. exact (@J3AsanC.j3_asanC rc LIBZ AMZ CAPZ OKHZ (@MokSpliceA.room_splice rc)).
  (*        patch row, the delivered ASan image: the bullet `exact A13B` stood here: zc_dsl_asanT2 leaves ONE goal (J3_A) at this image *)
Qed.

(**                        (              (b),          's halts form 0(b)): NEW. THE ASan HALTS TOP at the instance,
    closed, no premise: the ASan run from the launch over the run's segment list at target_alloc_limit realizes the
    traces of a tree / model family (here the plain tree TP and its model at the plain entry canP, AsanTopT.TA), the
    premise of LibA/TopLevelGenU2.side_ok_of_srealizes_run. By AsanTopT.zc_dsl_asanT2_srz with zc_dsl_asan_closed's
    instance terms. *)
Theorem zc_dsl_asan_srz_closed :
  exists (R : Type) (t : ProcInput -> ExecEntry -> itree node R) (mo : ProcInput -> ExecEntry -> Model),
    forall (en : ExecEntry) (inp : ProcInput),
      valid_entry (mkImage AImg.asegs AImg.a_init_pc AImg.a_phdrs) en inp -> valid_input_either inp ->
      SpinAlgU2.srealizes (run_segments AImg.asegs inp (en_sp en) (en_mmap_base en))
        (init_config (run_segments AImg.asegs inp (en_sp en) (en_mmap_base en)) AImg.a_init_pc AImg.a_phdrs
           (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) target_alloc_limit inp)
        (tree_traces (t inp en) (mo inp en)).
Proof.
  eexists. eexists. eexists. intros en inp Hv Hi.
  exact (AsanTopT.zc_dsl_asanT2_srz ZArmsModel.ZSTEP ZArmsModel.ZKD ZArmsModel.ZKI ZArmsModel.ZSD ZArmsModel.ZSI
           PIMPLZ MOKPZ (fun rc => @MokSpliceA.mok_splice rc) fstep2_S
           (fun rc => @J3AsanC.j3_asanC rc LIBZ AMZ CAPZ OKHZ (@MokSpliceA.room_splice rc)) en inp Hv Hi).
Qed.
End ClosedA.
