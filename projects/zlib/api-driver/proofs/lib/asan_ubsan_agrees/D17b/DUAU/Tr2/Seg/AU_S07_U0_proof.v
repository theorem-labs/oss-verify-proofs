(*                         (                ,            ): the proof of the FIXED statement                     (md5         ;
   ASpFrags.frag_U0_stmtA, AU vocabulary in      ). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S07_U0_proof
   (beside the statement, as the placed AU_S09_E_proof).
   Port of the 11-15 ASan+UBSan proof D17b/Both/DUA/Sp/A_fr_U0.v frag_U0_proofA with its pure part A_fr_U0p.v (           ,
   replay 0) over the AU r2 walk D17b/DUAU/Tr2/Sp/A_tr_U0 (mine). r2 changes, forced by the r2 AU code and vocabulary:
   - the free registers of the AU loop file are x18 x19 x20 x22 x25 (s2 s3 s4 s6 s9; 11-15: x20 x21 x24); the count is in s2 and
     the shadow base in s3, which the head loads from the slot ta_shoff (s1 + 392, the 4th word of sprivA's 4th slot run; its
     value SHB from slots_invA's slots_ctxA);
   - lregsA unfolds to A_tr_J.lregs0 (ac_sp F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (           's AU_S05_J form);
   - the header functions are the r2 DU site's _r2 names and the pure parts of D17b/DU/Tr2/Pf/U_S07_U0_proof (ucnt, ubody_vmc,
     uloopv, utail_vmc, uloopv_facts, lor8_cases: the same bodies); udecZ's length from the DU Tr2 PA_model (   );
   - the FAIL line's dsl_vnote is the AU site vnote_siteA_r2 (a Section hypothesis), so the 11-15 callee contracts VSN FWR FREL
     RTMS HSM0 HSM FFLAG GS_SHO and ACI_DSLC / ERRNO / GOTSTD / STDC / AUXV (used only by the 11-15 vnote call) are not here.
   Section hypotheses (                  ): LR_FRAME, LR_VM (the 11-15 text at DUAU paths, = ASpClose's Section Close ones);
   LAWS : Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA (GS_FRAME, ACI_FILE, ACI_BUF for frag_closeA); A_frame_hdrF_spec_r2
   (sites/au         , for the walk's dsl_frame_hdr call); vnote_siteA_r2 (sites/au         ). Symbol + offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Strings.String Strings.Ascii.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed Gap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_frame_hdr_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf Require Import U_S07_U0_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpClose.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_tr_J A_tr_U0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require A_frame_hdrF_spec_r2 note_siteA_r2 vnote_siteA_r2 AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA DslPrimD DslRunD DslRunDFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_SegBase AU_S07_U0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.

(* ===================================================================== *)
(** ** 11-15 A_fr_U0p.v (pure): the monad steps, the walk against the model *)
(* ===================================================================== *)
Section Pure.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  (** a pure MD step evaluated: continue with its value (A_fr_U0p.v l.74) *)
  Lemma implMDA_bind_evalA : forall {A B} RNG (m0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj A)
      (k : A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj B) (d : DS) (a : A) (d' : DS) st Q ms,
    m0 d st = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.mret (a, d') st -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (k a d') st Q ms -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD m0 k d) st Q ms.
  Proof.
    intros A B RNG m0 k d a d' st Q ms E H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA, bindD, Monad.mbind in *. rewrite E.
    cbn [Monad.mret ebind fst snd]. exact H.
  Qed.

  (** a modify step, then the rest (A_fr_U0p.v l.83) *)
  Lemma implMDA_modify_bindU0 : forall {B} RNG (f : DS -> DS) (k : unit -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj B)
      (d : DS) s Q ms,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (k tt (f d)) s Q ms -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify f) k d) s Q ms.
  Proof.
    intros B RNG f k d s Q ms H.
    unfold bindD, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.modifyD.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret. apply ExecF.evtF_done. auto.
    - intros p s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.

  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.

  (** one header step, machine (ubody_vmc / ucnt) vs model (ustep_fun) (A_fr_U0p.v l.97) *)
  Lemma ustep_simA : forall PAY CFG (d : DS) (c : vmc),
    vm_rel hp PAY CFG d c -> vm_wf d -> 0 <= d_pc d < zlength (d_prog d) ->
    let '(hit, d1) := ustep_fun d in
    let c1 := ubody_vmc c (to_bytes (d_prog d)) in
    vm_rel hp PAY CFG d1 c1 /\ vm_wf d1
    /\ ucnt (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = (if hit then 1 else 0)
    /\ hdr_fe_r2 (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = d_pc d1
    /\ mv_pc c1 = d_pc d1 /\ mv_prog_len c1 = zlength (d_prog d1) /\ d_prog d1 = d_prog d /\ mv_prog_len c = zlength (d_prog d).
  Proof.
    intros PAY CFG d c REL WF PC.
    pose proof REL as (E1 & E2 & E3 & Erest).
    pose proof (vw_prog _ WF) as FB.
    pose proof (frame_hdr_fun_hdrZA (d_prog d) (d_pc d) FB ltac:(lia)) as HF.
    pose proof (hdrZ_pc (d_prog d) (d_pc d) PC FB) as HPc.
    unfold ustep_fun. destruct (hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe'] eqn:EH.
    destruct HPc as (HP1 & HP2 & HP3).
    assert (EFE : hdr_fe_r2 (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = fe') by (unfold hdr_fe_r2; rewrite E2, E3, HF; reflexivity).
    assert (EPC : hdr_pc_r2 (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = pc') by (unfold hdr_pc_r2; rewrite E2, E3, HF; reflexivity).
    assert (ERAW : hdr_raw_r2 (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = raw) by (unfold hdr_raw_r2; rewrite E2, E3, HF; reflexivity).
    dvcbnA. split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
    - unfold ubody_vmc, hdr_post_vmc_r2. rewrite EPC, EFE. vm_rel_fromA REL.
    - destruct WF; constructor; dvcbnA; try assumption; try lia.
    - unfold ucnt. unfold hdr_raw_r2, hdr_pc_r2, hdr_fe_r2 in ERAW, EPC, EFE.
      destruct (frame_hdr_fun_r2 (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c)) as [[raw0 pc0] fe0]. subst raw0 pc0 fe0.
      unfold DSL_OP_VM, DSL_VOP_SNAP, DSL_VOP_ALLOCS.
      destruct (raw =? 255); [| reflexivity]. cbn [andb].
      destruct (Z.eqb_spec fe' pc') as [->|NE]; [reflexivity|]. cbn [orb].
      rewrite (zbyte_at_to_bytesA (d_prog d) pc') by (try exact FB; lia).
      rewrite lor8_cases by (apply znth_range; exact FB).
      destruct ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth (d_prog d) pc' =? 0)
                || (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth (d_prog d) pc' =? 8))%bool; reflexivity.
    - exact EFE.
    - unfold ubody_vmc, hdr_post_vmc_r2. dvcbnA. exact EFE.
    - unfold ubody_vmc, hdr_post_vmc_r2. dvcbnA. exact E2.
    - reflexivity.
    - exact E2.
  Qed.

  (** the whole walk: the model's closed form [uloop_fun] against the machine's [uloopv] (A_fr_U0p.v l.136) *)
  Lemma uloop_simA : forall fuel n (d : DS) (c : vmc) PAY CFG n' d',
    vm_rel hp PAY CFG d c -> vm_wf d -> 0 <= d_pc d < zlength (d_prog d) -> 0 <= n ->
    uloop_fun fuel n d = Some (n', d') ->
    exists c', uloopv fuel c (to_bytes (d_prog d)) n = (n', c') /\ vm_rel hp PAY CFG d' c' /\ vm_wf d'.
  Proof.
    induction fuel as [|f IH]; intros n d c PAY CFG n' d' REL WF PC N0 E; cbn [uloop_fun] in E.
    - replace (d_pc d <? zlength (d_prog d)) with true in E by (symmetry; apply Z.ltb_lt; lia). discriminate.
    - replace (d_pc d <? zlength (d_prog d)) with true in E by (symmetry; apply Z.ltb_lt; lia).
      pose proof (ustep_simA PAY CFG d c REL WF PC) as S. pose proof (ustep_fun_pc d ltac:(lia) (vw_prog _ WF)) as SP.
      destruct (ustep_fun d) as [hit d1]. destruct S as (REL1 & WF1 & UC & HFE & MPC & MPL & PRG & PL0). destruct SP as (SP1 & SP2 & SP3).
      cbn [uloopv]. rewrite UC, HFE, PL0.
      replace (n + (if hit then 1 else 0)) with (if hit then n + 1 else n) by (destruct hit; lia).
      destruct (Z.ltb_spec (d_pc d1) (zlength (d_prog d))) as [LT|GE].
      + edestruct (IH (if hit then n + 1 else n) d1 (ubody_vmc c (to_bytes (d_prog d))) PAY CFG n' d' REL1 WF1) as (c' & UV & R' & W');
          [rewrite PRG; clear -SP1 LT PC; lia| clear -N0; destruct hit; lia| exact E|].
        rewrite PRG in UV. exists c'. split; [exact UV|]. split; [exact R'| exact W'].
      + assert (E' : Some ((if hit then n + 1 else n), d1) = Some (n', d')).
        { rewrite <- E. destruct f; cbn [uloop_fun]; rewrite PRG; replace (d_pc d1 <? zlength (d_prog d)) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity. }
        inversion E'; subst. exists (ubody_vmc c (to_bytes (d_prog d))). split; [reflexivity|]. split; [exact REL1| exact WF1].
  Qed.
End Pure.

(* ===================================================================== *)
(** ** frag_U0 (11-15 A_fr_U0.v l.55-276) *)
(* ===================================================================== *)
Section FrU0A.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable librep : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  (** the librep frame laws (11-15 A_fr_U0.v l.70-77 = AU ASpClose's Section Close hypotheses) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI)
        \/ (exists a', (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a' \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a') /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d -> librep m d' ps LA LBL.
  (** the ASan layer's laws, ONE record (           's AsanLawsA_r2): frag_closeA takes GS_FRAME, ACI_FILE, ACI_BUF *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Let GS_FRAME := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS.
  Let ACI_FILE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS.
  Let ACI_BUF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS.
  (** dsl_frame_hdr's AU contract (the walk's call, target_run+0x3a2c) *)
  Hypothesis A_frame_hdrF_spec_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_frame_hdrF_spec_r2.A_frame_hdrF_spec_r2_stmt.
  (** dsl_vnote's AU contract (the FAIL line, target_run+0x3adc; 11-15 A_vsiteA.vnote_siteA, called at A_fr_U0.v l.233) *)
  Hypothesis vnote_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.vnote_siteA_r2.vnote_siteA_r2_stmt librep hp AI glob_shzA.

  #[local] Ltac afrag_open F SPE SP FP MI := afrag_openA librep hp AI glob_shzA F SPE SP FP MI.

  Lemma frag_U0_proofA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_U0_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA.
  Proof.
    unfold frag_U0_stmtA.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC PCLT ROOM FRM.
    afrag_open F SPE SP FP MI.
    pose proof SP as (_ & _ & _ & _ & _ & _ & _ & _ & BUF1 & BUF2 & BUF3 & BSZ & BM8 & FB1 & FB2 & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E18 & E19 & _).
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_n_chk _ WF) as RCHK.
    pose proof (vw_n_fail _ WF) as RFAIL. pose proof (vw_step_max _ WF) as RSM. pose proof (vw_out_bytes _ WF) as ROB.
    destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    pose proof PCLT as PCLTu.
    (* the shadow-offset slot the head loads (s1 + 392): its cell in run 4 of sprivA's slots, its value from slots_ctxA *)
    pose proof SPR as ((_ & _ & _ & SLC4) & _).
    assert (ESH : ta_shoff s = SHB).
    { clear - SINV. destruct SINV as (SCX & _). unfold slots_ctxA in SCX. cbv zeta in SCX. decompose [and] SCX. assumption. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Gap.page_round_up_Z_bounds (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_sp0 (ac_L F) - 0xa0)) as PRU.
    assert (TOPS : SPE - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)).
    { clear - PRU SP0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top. lia. }
    (* the input buffer's block: range, footprint, whole-granule zero shadow (A_fr_loop's L0) *)
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    pose proof (V_apart_blk AI F RNG st LA LBL m HP (actx_okA_site F AOK) (ac_buf F) HbL) as VBUF.
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk Ab (Ab + nb) /\ Ab + nb <= ATOP /\ Ab mod 16 = 0
                   /\ ExecF.rng RNG Ab nb
                   /\ ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad Ab)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (nb + 7))
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m Ab nb).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                       (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH)
        as (NB & (ABK & N0 & ATP & A16) & BRNG & BSRNG & ASH & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl (conj ABK (conj ATP (conj A16 (conj BRNG (conj BSRNG ASH))))))). }
    destruct BUFF as (Ab & nb & EAb & Enb & ABK & ATP & A16 & BRNG & BSRNG & ASH).
    rewrite EAb in BUF1, BUF3, IB1, IB3, VBUF. rewrite Enb in BUF3, BSZ, BM8, IB3, VBUF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
    unfold Prelim.zlength in CUR, PLEN, PCLTu, BUF2, BUF3, IB2, IB3, E2.
    assert (PB : u8ro psegs m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    assert (PRE : fetch_pre_r2 (V_A F) c (to_bytes (d_prog d))).
    { unfold fetch_pre_r2. rewrite E1, E2, E3. unfold VSIZE, to_bytes. rewrite length_map.
      split; [exact WFC|]. split; [clear - FR32; unfold V_A, A_V_OFF; Z.div_mod_to_equations; lia|].
      (* one sentence per conjunct, each on the facts it needs (     the 11-15 `repeat split; <all facts>; lia` took 4.1 s u) *)
      split; [first [ (clear - VF; unfold V_A, A_V_OFF in *; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ]|].
      split; [first [ (clear - VF ALS AAB AB47; unfold ARM_STACK_A in *; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ]|].
      split; [first [ reflexivity | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ]|].
      split; [first [ (clear - CUR PCLTu; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ]|].
      split; [first [ (clear - ABK IB1 BUF1 IB2 BUF2; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ]|].
      first [ (clear - VBUF IB1 BUF1 IB2 BUF2 IB3 BUF3; unfold A_V_SIZE in *; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ]. }
    assert (SZP : shz0 psegs m (mv_prog c) (mv_prog_len c)).
    { rewrite E1, E2. eapply (shz0_of_ablock_full psegs m Ab nb); [exact ASH| | | | exact BM8| | |].
      - first [ (clear - ABK; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ].
      - first [ (clear - ATP AH; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ].
      - clear - A16. Z.div_mod_to_equations. lia.
      - first [ (clear - IB1 BUF1 IB2 BUF2; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ].
      - first [ (clear - IB3 BUF3; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ].
      - first [ (clear - CUR PCLTu; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ]. }
    assert (BSR : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
    { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BSRNG|].
      rewrite nshz_val by first [ (clear - ABK IB1 BUF1 IB2 BUF2 CUR PCLTu; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ]. rewrite shadow_of_div.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen, SHB.
      clear - ABK A16 BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP PLEN BSZ BM8 CUR PCLTu.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    (* the model: the walk is pure and total *)
    unfold dsl_unreachedD. apply A_zallocA.implMDA_getD.
    replace (zlength (d_prog d) <=? d_pc d) with false by (symmetry; apply Z.leb_gt; exact PCLT).
    destruct (uloop_fun_total (length (d_prog d)) 0 d (vw_prog _ WF) ltac:(first [ (clear - CUR; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ])
                ltac:(unfold Prelim.zlength; first [ (clear - CUR; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ])) as [[n' d'] UL].
    destruct (uloop_fun_frame _ _ _ _ _ (vw_prog _ WF) ltac:(first [ (clear - CUR; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ]) UL) as ([UE UPC UCR] & NB & PCE).
    destruct (uloop_simA hp (length (d_prog d)) 0 d c (ac_pay F) (ac_cfg F) n' d' REL WF
                ltac:(unfold Prelim.zlength; first [ (clear - CUR PCLTu; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ]) ltac:(apply Z.le_refl) UL)
      as (c' & UV & REL' & WF').
    pose proof (uloopv_facts (length (d_prog d)) c (to_bytes (d_prog d)) 0 WFC
                  ltac:(rewrite E2, E3; first [ (clear - CUR PCLTu; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ]) ltac:(apply Z.le_refl)
                  ltac:(rewrite E2, E3; first [ (clear - CUR; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ])) as UF.
    rewrite UV in UF. cbn [fst snd] in UF. destruct UF as (UF1 & WFC' & UF3 & UF4 & UF5 & UF6 & UF7 & UF8 & UF9 & UF10 & UF11).
    eapply (implMDA_bind_evalA RNG _ _ d n' d' st); [rewrite unreached_loopD_eq, UL; reflexivity|].
    (* facts of the walk's end state *)
    assert (EQS : d_n_chk d' = d_n_chk d /\ d_n_fail d' = d_n_fail d /\ d_step_max d' = d_step_max d /\ d_out_bytes d' = d_out_bytes d
                  /\ d_arena d' = d_arena d /\ d_h d' = d_h d /\ d_t d' = d_t d /\ d_blocks d' = d_blocks d /\ d_prog d' = d_prog d
                  /\ d_cfg d' = d_cfg d /\ d_sched32 d' = d_sched32 d /\ d_alloc_n d' = d_alloc_n d /\ d_repeats d' = d_repeats d
                  /\ d_terse d' = d_terse d).
    { rewrite UE. dvcbnA. repeat split; reflexivity. }
    destruct EQS as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14).
    (* the machine: li s2,0 ; ld s3,392(s1) ; the walk ; the tail *)
    apply A_zallocA.implMDA_prefix.
    change (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
      with (lregs0 (ac_sp F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31).
    change (Z_to_bv 64 A_TR_UNR) with (Z_to_bv 64 A_TR_UNR0).
    eapply (A_tr_U0_head RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) s m FR fc).
    { clear - ES1 ESP TS ALS ALO AL. unfold ARM_STACK_A in *. lia. }
    { clear - ES1 ESP TS SAB AB47. lia. }
    { exact SLC4. }
    { exact ESH. }
    { eapply ExecF.rng_sub'; [exact FP1|]. clear - ES1 ESP TS TOPS ALS. unfold A_SLOT_RUN4, ARM_STACK_A in *. lia. }
    eapply (A_tr_U0_loop A_frame_hdrF_spec_r2 (length (d_prog d)) RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              (ac_lo F) 0 c (to_bytes (d_prog d)) m FR fc).
    all: try (first [exact V| exact PB| exact MEMI| exact PRE| exact STK| exact SZP| exact SHZV| exact RV| exact VIM
                    | exact FP3| exact FP6| exact FP7| exact BSR| exact (proj1 RTC)]).
    (* the remaining side goals by shape, each on the facts it needs (     the 11-15 single `all:` sentence took 8.1 s u) *)
    all: try (lazymatch goal with |- amem_rng _ _ => unfold amem_rng, SHB, HIGHMEM_LO; rewrite E1, E2;
                first [ (clear - ABK ATP IB1 BUF1 IB2 BUF2 IB3 BUF3 AL AH; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ] end).
    all: try (lazymatch goal with |- ExecF.rng _ (mv_prog _) _ => rewrite E1, E2; eapply ExecF.rng_sub'; [exact BRNG|
                first [ (clear - IB1 BUF1 IB2 BUF2 IB3 BUF3; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ]] end).
    all: try (lazymatch goal with |- ExecF.rng _ _ _ => eapply ExecF.rng_sub'; [exact FP1|
                first [ (clear - TOP ALS; unfold ARM_STACK_A in *; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ]] end).
    all: try (lazymatch goal with |- forall _, _ => fail | |- _ => rewrite ?E1, ?E2, ?E3;
                first [ (clear - ALS ALO VF ATP IB3 BUF3 CUR PCLTu PLEN; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A in *; lia)
                      | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ] end).
    intros m' y1 y5 y6 y10 y11 y12 y13 y14 y15 y16 y17. rewrite UV. intros V' ST' MU' WM' MI'.
    pose proof REL' as (E1' & E2' & E3' & E4' & E5' & E6' & E7' & E8' & E9' & E10' & E11' & E12' & E13' & E14' & E15' & E16' & E17'
                        & E18' & E19' & Erest').
    eapply (A_tr_U0_tail RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) n' c' m' FR fc);
      [exact VIM| | | | | exact V'| exact WFC'| exact MI'| exact FP6| |].
    1: first [ (clear - VF ALS AAB AB47; unfold VSIZE, ARM_STACK_A in *; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ].
    1: first [ (clear - NB; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ].
    1: rewrite UF7, E18; first [ (clear - NB PLEN RCHK; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ].
    1: rewrite UF8, E19; first [ (clear - NB PLEN RFAIL; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ].
    - (* n' = 0: nothing to report *)
      intros N0. apply ExecF.evtF_done. rewrite N0. cbv beta iota. rewrite Z.eqb_refl. cbv iota. apply A_zallocA.implMDA_retD.
      apply ExecF.evtF_done. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl|].
      assert (CL : MemInvA librep hp AI glob_shzA F RNG d' st m' /\ sprivA F SPE s sv m' /\ presFA AI F (winFA F SPE) m m').
      { eapply (frag_closeA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d' st m m' s sv
                  c c' LA LBL errv _ (ac_sp F - 80) SP MO SPR MU' WM' MI' ST');
          [ constructor; [left; cbn; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)| constructor; [right; cbn; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)| constructor]]
          | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) | exact V' | exact REL' | exact WF' | exact UF10 | exact UF6
          | exact Q5 | exact Q6 | exact Q7 | exact Q8 | exact Q9 | exact Q10 | exact Q11 | exact Q12 ]. }
      destruct CL as (CL1 & CL2 & CL3).
      exists y1, y5, y6, x7, y10, y11, y12, y13, y14, y15, y16, y17, (Z_to_bv 64 0), (Z_to_bv 64 SHB), x20, x22, x25, x28, x29, x30, x31,
        FR, fc, m', s.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact CL1|]. split; [exact CL2|]. split; [exact SINV|].
      split; [exact CL3|]. split; [intros af H; exact H| reflexivity].
    - (* n' <> 0: the counters, failed, the FAIL line *)
      intros m'' NZ V'' MU'' WM'' MI''. apply ExecF.evtF_done. cbv beta.
      replace (n' =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). cbv iota.
      apply implMDA_modify_bindU0. cbv beta. apply A_zallocA.implMDA_getD. cbv beta.
      set (d2 := sd_failed (sd_n_fail (sd_n_chk d' (d_n_chk d' + n')) (d_n_fail d' + n')) true).
      assert (MUall : munch [(V_A F + 16, V_A F + 40); (ac_sp F - 80, ac_sp F); (V_A F + 120, V_A F + 140)] m m'').
      { eapply munch_trans; [eapply munch_weaken; [| exact MU']| eapply munch_weaken; [| exact MU'']];
          unfold sub_fp; cbn [outside]; intros x Hx; clear - Hx; lia. }
      assert (WMall : wmono psegs m m'') by (eapply wmono_trans; [exact WM'| exact WM'']).
      assert (ST'' : stk psegs m'' (ac_lo F) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact ST'| exact MU''| exact WM''|]. cbn [disjoint_from]. split; [| exact I].
        (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia). }
      assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (utail_vmc c' n')).
      { clear - REL'. subst d2. unfold utail_vmc. vm_rel_fromA REL'. }
      assert (WF2 : vm_wf d2).
      { assert (C1 : 0 <= d_n_chk d' + n' < 2^63) by (rewrite Q1; first [ (clear - NB PLEN RCHK RM1; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ]).
        assert (C2 : 0 <= d_n_fail d' + n' < 2^63) by (rewrite Q2; first [ (clear - NB PLEN RFAIL RM2; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ]).
        clear - WF' C1 C2. subst d2. destruct WF'; constructor; dvcbnA; try assumption; lia. }
      assert (CL : MemInvA librep hp AI glob_shzA F RNG d2 st m'' /\ sprivA F SPE s sv m'' /\ presFA AI F (winFA F SPE) m m'').
      { eapply (frag_closeA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d2 st m m'' s sv
                  c (utail_vmc c' n') LA LBL errv _ (ac_sp F - 80) SP MO SPR MUall WMall MI'' ST'');
          [ constructor; [left; cbn; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)| constructor; [right; cbn; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)| constructor; [left; cbn; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)| constructor]]]
          | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) | exact V'' | exact REL2 | exact WF2
          | unfold utail_vmc; cbn [mv_arena]; exact UF10 | unfold utail_vmc; cbn [mv_h]; exact UF6
          | subst d2; dvcbnA; first [exact Q5| exact Q6| exact Q7| exact Q8| exact Q9| exact Q10| exact Q11| exact Q12]..]. }
      destruct CL as ((c3 & MC3) & SPR2 & PR2).
      assert (SMX : d_step_max d2 = d_step_max d) by (subst d2; dvcbnA; exact Q3).
      assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (subst d2; dvcbnA; rewrite Q4; clear - RM3; lia).
      pose proof (PA_model.udecZ_length n') as LN1. pose proof (PA_model.udecZ_length (d_step_max d2)) as LN2.
      unfold lregs0.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (vnote_siteA_r2 F RNG d2 st m'' c3
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_unreached _
                  [PL.PA_lu n'; PL.PA_lu (d_step_max d2)] AddrAU.d___str__36 (ac_sp F) []).
        - exact (actx_okA_site F AOK).
        - exact FP.
        - exact MC3.
        - exact SMF0.
        - exact SMF3.
        - clear. unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A. lia.
        - clear. unfold zlength. cbn [length]. lia.
        - clear - A32. Z.div_mod_to_equations. lia.
        - cbn [u64s]. split; [first [ (clear - AL ALO ALS; unfold ARM_STACK_A in *; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ]|].
          split; [cbn [length Z.of_nat]; first [ (clear - ALS AAB AB47; unfold ARM_STACK_A in *; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ]|].
          intros i Hi. cbn in Hi. clear - Hi. lia.
        - vm_compute. reflexivity.
        - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA app].
          rewrite !unsigned_lit by (pose proof (wf_step_max c' WFC') as R; unfold zu64 in R; clear - R NB PLEN; lia).
          rewrite UF9, E10, SMX. clear - NB PLEN RSM. repeat split; try exact I; lia.
        - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.line_expect_unreached; [clear - NB PLEN; lia|].
          rewrite SMX. clear - RSM. lia.
        - vm_compute. reflexivity.
        - unfold zlength. rewrite !length_app. cbn [length DslBytes.s String.length Ascii.N_of_ascii]. clear - LN1 LN2. lia.
        - repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [clear - LN1; lia|]| apply bytes_ok_nil].
        - exact OB2.
        - exact FRM. }
      cbv beta. intros [[] d3] st3 RNG3 ms3 (LE3 & PO).
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & EMS & FRM3 & ED3
                      & MI3 & PR3 & MUN3 & WMN3 & KP3).
      cbn [snd] in MI3, ED3.
      replace (ret_pc (Z_to_bv 64 A_TR_TD0)) with (Z_to_bv 64 A_TR_TD0) in EMS
        by (symmetry; apply ret_pc_even; clear; unfold A_TR_TD0; lia).
      split; [exact LE3|].
      exists (Z_to_bv 64 A_TR_TD0), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, (Z_to_bv 64 n'), (Z_to_bv 64 SHB), x20, x22, x25,
        t3, t4, t5, t6, FR3, fc3, m3, s.
      split; [rewrite EMS; reflexivity|]. split; [exact FRM3|].
      split; [eexists; exact MI3|].
      split.
      { eapply (sprivA_presFA AI F SPE s sv m'' m3 SPR2 PR3 FK5 FR32);
          clear - VF ALO ALS AL ES1 A32 ESP TS SAB AB47; unfold V_A, A_V_OFF, ARM_STACK_A, TR_STACK_A, A_TR_FRAME, A_TR_REAL in *; lia. }
      split; [exact SINV|].
      split; [| split; [intros af H; exact H| reflexivity]].
      eapply presFA_trans; [exact PR2|]. eapply presFA_weaken; [exact PR3|].
      intros a Ha. unfold winFA. right. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Ha.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. clear - Ha. lia.
  Qed.

  (** the fixed statement (                   ) *)
  Theorem AU_S07_U0_proof : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S07_U0.AU_S07_U0_stmt rc RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA.
  Proof. exact frag_U0_proofA. Qed.
End FrU0A.
