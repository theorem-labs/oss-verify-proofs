(* PROOF of the AU site statement inflateSync_siteA_r2_stmt (arm 22, OP_INF_SYNC) at the AU instance
   librep := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA, hp := LibRepA.hpA.
   Route (the layout of the AU inflateReset site proof): the slot's stream out of the opened invariant; the call through
   ZSYNC (A_isyncStmt.inflateSync_stmtA, the callee contract) with its leaf kept (A_zleafA.implMDA_leaves); the slot
   re-filed by A_refileIF.refile_infFA (the freed ids are A_irwStmt.ir2_frA, at most the window's); closed into MemInvAc.
   The model facts the contract takes come from the slot's carriers (LibRepA.CARS of the table invariant): WCL and
   is_bits <= 39 from InflateCarDef.CAR, the sync tie from InflateCarReq.CARw. The input is the sc_in scratch block of
   ArmStmtA.scratch_okA (the last block of the arena list, A_minvA.scr_tailA), apart from every other block by
   A_minvA.scr_factsA_of; the site's own bytes_at premise bounds the pointer (Mem.bytes_at_bound), so the cell's word is
   the block's payload address.
   ZSYNC is discharged in the wiring by @A_isyncA.isync_okA rc AI RESV (@A_irwA.irw_cur_A rc AI RESV).
   Section hypotheses, as the AU inflateReset site proof's, with the callee contract in place of the reset's:
   - RL : LibRepA.rep_lawsA at the instance;
   - LAWS : AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA, projected inside;
   - ACI_GOTSTD / ACI_STDC : RelroLawsA's;
   - HCI : A_hookStmt.hook_ciA CI;
   - ZSYNC : A_isyncStmt.inflateSync_stmtA AI RESV.
   New pure lemmas: resetH_headA, isync_headA (the model's head after a 1.4 inflateSync), srep_infA_curA, srep_infA_totalA
   (cells of the instance's stream representation), ir2_frA_lenA, scr_tail_lastA. Local restates (the same names and
   statements as in the AU inflateReset site proof): ir2_fr_inclR, hpA_infR. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState InflateState Inflate InflateSync InflateCarDef InflateCarReq InflateCarrier InflateCarrier14 InflateInvW.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface ABase AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo StackA ShadowWrA ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit RtCellsA CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt A_irStmt A_irwStmt A_isyncStmt ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP A_hsiteS A_hsiteA A_ksiteA A_refileIS A_refileIF A_zleafA RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import inflateSync_siteA_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.

(* ===================================================================== *)
(** ** The model: a 1.4 inflateSync leaves the stream's header id kept or cleared *)
(* ===================================================================== *)

(** the hooked 1.4 inflateReset: the pure reset clears the header id, or (a bad state) keeps the state *)
Lemma resetH_headA : forall iv St (hooks : zhooks St) x z2 st s3 z3 rc3 st3,
  InflateSync.inflateResetH iv hooks x z2 st = Prog.MRet ((s3, z3, rc3), st3) ->
  is_head s3 = 0 \/ is_head s3 = is_head x.
Proof.
  intros iv St hooks x z2 st s3 z3 rc3 st3 E.
  assert (PR : forall t z, is_head (fst (fst (Inflate.inflateReset iv t z))) = 0
                         \/ is_head (fst (fst (Inflate.inflateReset iv t z))) = is_head t).
  { intros t z. unfold Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbv zeta.
    change (Inflate.inflateStateCheck (iset_wnext (iset_whave (iset_wsize t 0) 0) 0)) with (Inflate.inflateStateCheck t).
    destruct (Inflate.inflateStateCheck t); [right; reflexivity|].
    left. destruct (iv_aux iv); reflexivity. }
  unfold InflateSync.inflateResetH in E.
  destruct (Inflate.inflateStateCheck x).
  { unfold sret in E. injection E as <- _ _ _. right. reflexivity. }
  unfold sbind in E.
  assert (FIN : forall t st1, is_head t = is_head x ->
            sret (Inflate.inflateReset iv (iset_wrap t (is_reqwrap t)) z2) st1 = Prog.MRet (s3, z3, rc3, st3) ->
            is_head s3 = 0 \/ is_head s3 = is_head x).
  { intros t st1 HT E1. unfold sret in E1. injection E1 as E1 _.
    pose proof (PR (iset_wrap t (is_reqwrap t)) z2) as P. rewrite E1 in P. cbn [fst] in P.
    rewrite <- HT. exact P. }
  destruct (negb (is_wbits x =? is_reqbits x)).
  - destruct (is_window_blk x) as [b|] eqn:EB.
    + destruct (zfree hooks b st) as [[u st4]| | |] eqn:EZ; cbn [Prog.mbind fst snd] in E; try discriminate E.
      unfold sret in E. cbn [Prog.mbind fst snd] in E.
      eapply FIN; [| exact E]. reflexivity.
    + unfold sret in E. cbn [Prog.mbind fst snd] in E.
      eapply FIN; [| exact E]. reflexivity.
  - unfold sret in E. cbn [Prog.mbind fst snd] in E.
    eapply FIN; [| exact E]. reflexivity.
Qed.

(** 1.4's inflateSync: the state untouched, the searched state, or the reset's state with flags / wrap / wbits / mode *)
Lemma isync_headA : forall iv St (hooks : zhooks St) s zc st s' r st',
  InflateSync.V14.inflateSync_m iv hooks s zc st = Prog.MRet ((s', r), st') ->
  is_head s' = 0 \/ is_head s' = is_head s.
Proof.
  intros iv St hooks s zc st s' r st' E.
  assert (DH : forall f t acc, is_head (fst (InflateSync.sync_drain f t acc)) = is_head t).
  { induction f as [|f IH]; intros t acc; cbn [InflateSync.sync_drain]; [reflexivity|].
    destruct (8 <=? is_bits t); [| reflexivity]. cbv zeta.
    match goal with |- context [InflateSync.sync_drain f ?t1 ?a1] => rewrite (IH t1 a1) end. reflexivity. }
  assert (PH : is_head (InflateCarrier.sync_pre s) = is_head s).
  { unfold InflateCarrier.sync_pre. destruct (negb (is_mode s =? SYNC)); [| reflexivity]. cbv zeta.
    match goal with |- context [InflateSync.sync_drain ?f ?t []] =>
      pose proof (DH f t []) as A; destruct (InflateSync.sync_drain f t []) as [d buf] eqn:ED end.
    rewrite ?ED in A. cbn [fst] in A.
    match goal with |- context [InflateSync.syncsearch ?h buf] => destruct (InflateSync.syncsearch h buf) as [g1 n1] end.
    exact A. }
  destruct (InflateCarrier14.sync14_cases iv St hooks s zc st s' r st' E)
    as [->| (_ & g & _ & [->| (z2 & s3 & z3 & rc3 & st3 & w & X & ER & _ & HX & ->)])].
  - right. reflexivity.
  - right. exact PH.
  - destruct (resetH_headA iv St hooks _ z2 st s3 z3 rc3 st3 ER) as [H0|H0];
      [left| right; rewrite <- PH].
    + destruct HX as [(_ & ->)|[(_ & _ & ->)|(_ & _ & ->)]]; exact H0.
    + destruct HX as [(_ & ->)|[(_ & _ & ->)|(_ & _ & ->)]]; exact H0.
Qed.

(* ===================================================================== *)
(** ** The instance's stream representation: the cursor and counter cells *)
(* ===================================================================== *)

Lemma srep_infA_curA : forall m L HA pv z st, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA m L HA pv z st ->
  exists no ao : Z,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AddrAUo.o_z_stream__next_out) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz no)]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AddrAUo.o_z_stream__avail_out) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz ao)].
Proof.
  intros m L HA pv z st H.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_hz,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_x_hz,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_at_hz,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.zsrepA in H.
  destruct H as (s2 & _ & S & W & h & ZR & _).
  destruct ZR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & _ & _ & NO & AO & _) & _).
  exists (bv_unsigned no), (bv_unsigned ao). rewrite !Z_to_bv_bv_unsigned. split; assumption.
Qed.

Lemma srep_infA_totalA : forall m L HA pv z st, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA m L HA pv z st ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AddrAUo.o_z_stream__total_in)
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (zs_total_in z))]
  /\ 0 <= zs_total_in z < 2^64.
Proof.
  intros m L HA pv z st H.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_hz,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_x_hz,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_at_hz,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.zsrepA in H.
  destruct H as (s2 & _ & S & W & h & ZR & _).
  destruct ZR as (_ & _ & _ & _ & TI & _ & _ & _ & _ & _ & TIR & _).
  split; assumption.
Qed.

(* ===================================================================== *)
(** ** The freed ids, the scratch tail *)
(* ===================================================================== *)

(** the ids inflateSync frees: at most the window's *)
Lemma ir2_frA_lenA : forall st st', (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.ir2_frA st st') <= 1)%nat.
Proof.
  intros st st'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.ir2_frA.
  destruct (is_window_blk st), (is_window_blk st'); cbn [length]; lia.
Qed.

(** ArmStmtA.scratch_okA's sc_in block, last in the arena list, is a scratch block *)
Lemma scr_tail_lastA : forall (LA0 : list ablk3) (b4 b3 b2 b1 : ablk3),
  In b1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.scr_tailA (LA0 ++ [b4; b3; b2; b1])).
Proof.
  intros LA0 b4 b3 b2 b1. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.scr_tailA.
  rewrite length_app. cbn [length].
  rewrite skipn_app. rewrite (skipn_all2 LA0) by lia.
  replace (length LA0 + 4 - 3 - length LA0)%nat with 1%nat by lia.
  cbn. right; right; left; reflexivity.
Qed.

(** as the AU inflateReset site proof's lemma of the same name: the ids inflateReset / inflateSync free are the stream's *)
Local Lemma ir2_fr_inclR : forall st st', incl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.ir2_frA st st') (inf_blksA st).
Proof.
  intros st st' x. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.ir2_frA.
  destruct (is_window_blk st) as [bw|] eqn:E; destruct (is_window_blk st'); intros H; try destruct H as [<-|[]];
    try destruct H.
  unfold inf_blksA. rewrite E. cbn. right; left; reflexivity.
Qed.

(** as the AU inflateReset site proof's lemma of the same name: hpA does not look into an inflate stream *)
Local Lemma hpA_infR : forall z st z' st' pv, HPA (Some (ZO_inf z st)) pv -> HPA (Some (ZO_inf z' st')) pv.
Proof. intros z st z' st' pv H. exact H. Qed.

Section ISyncSiteAProof.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  (** the laws (as the AU inflateReset site proof's) *)
  Hypothesis RL : rep_lawsA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI.
  (** inflateSync's whole call: the callee contract *)
  Hypothesis ZSYNC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isyncStmt.inflateSync_stmtA AI RESV.

  Theorem inflateSync_siteA_r2_proof : inflateSync_siteA_r2_stmt RESV LIBA HPA AI glob_shzA.
  Proof using RL LAWS ACI_GOTSTD ACI_STDC HCI ZSYNC.
    unfold inflateSync_siteA_r2_stmt.
    intros F RNG d s m c LA LBL errv slot hnv z ist inp inb
           x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MO DI ARS ANR S1SP SZI SWI TRZ TRS SLT NTH SCI INB INBR INL NIC AIC X1E FRM.
    (* ---- the laws ---- *)
    pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TAR & TCE & TBE & TTT).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS) as GS_ACI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS) as ACI_DSLC.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_errno _ _ LAWS) as ACI_ERRNO.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWS) as ACI_AUXV.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS) as ACI_FILE.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS) as ACI_BUF.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_ssp _ _ LAWS) as ACI_SSP.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_bufh _ _ LAWS) as ACI_BUFH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_rseg _ _ LAWS) as ACI_RSEG.
    (* ---- the context, the footprint, the opened invariant ---- *)
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INBF & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB & ATR).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FFK & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    destruct LR as (HA & LX).
    pose proof LX as (_ & (_ & SLR) & LRL & _ & _ & LAL & _ & _ & _ & ZTI & _).
    assert (SPR : 0 <= ac_sp F < 2^64) by (unfold ARM_STACK_A in LOS; lia).
    (* ---- the slot's stream ---- *)
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    remember (nthN slot (pws c) 0) as pv eqn:PWS.
    pose proof (SLR (N.to_nat slot) SLT') as SL.
    rewrite <- !nthN_nth, <- PWS, NTH in SL.
    unfold slot_repA in SL. cbn [h_kind h_p h_n] in SL. destruct SL as (_ & PVP & ILA & SREP).
    destruct ILA as (sblk & INsblk & EPV & SBSZ).
    assert (INsL : In sblk (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. apply In_lib_arenaA. apply LibRepAP.pay_arenaA_sub. exact INsblk. }
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP INsL) as (SB1 & SB2 & SB3).
    assert (INsB : In (to_ablock sblk) (LBa F LA LBL)) by (apply In_LBa_l; exact INsL).
    (* the slot's carriers: the table invariant's INF_CAR *)
    assert (CARS0 : LibRepA.CARS ist).
    { pose proof ZTI as (_ & _ & _ & _ & _ & _ & _ & _ & ICAR & _).
      apply (ICAR {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} z ist); [| reflexivity].
      rewrite <- NTH, nthN_nth. apply nth_In. rewrite (vw_h_len _ WF). exact SLT'. }
    pose proof (LibRepA.cars_car _ CARS0) as ((_ & _ & B39 & _) & WCL0 & _).
    pose proof (LibRepA.cars_carw _ CARS0) as (_ & _ & TIE & _).
    (* ---- the input: sc_in's scratch block (ArmStmtA.scratch_okA), the last block of the arena list ---- *)
    destruct SCR as (_ & _ & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCIN & _ & _ & _
                     & CB1 & _ & _).
    pose proof (Mem.bytes_at_bound _ _ _ _ INB) as (INP0 & INP1).
    rewrite LibRepAP.length_to_bytesA in INP1.
    assert (B1T : In (p1, A1, 8208) (A_minvA.scr_tailA LA)) by (rewrite ELA; apply scr_tail_lastA).
    assert (B1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. apply In_scr_tailA. exact B1T. }
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP B1L) as (BR1 & BR2 & BR3).
    unfold ab3_addr, ab3_size in BR1, BR2, BR3. cbn [fst snd] in BR1, BR2, BR3.
    assert (EIN : inp = A1 + 16).
    { pose proof (A_hsiteA.rw_cells_C8_eqHA _ _ _ _ SCI SCIN) as E. apply (f_equal bv_unsigned) in E.
      rewrite !Z_to_bv_unsigned in E.
      unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in BR1.
      unfold bv_wrap, bv_modulus in E. change (2 ^ Z.of_N 64) with (2 ^ 64) in E.
      assert (I64 : inp < 2 ^ 64).
      { destruct (Z.eq_dec inp (2 ^ 64)) as [EQ|NE]; [| lia].
        rewrite EQ, Z_mod_same_full in E. rewrite Z.mod_small in E by lia. lia. }
      rewrite (Z.mod_small inp) in E by lia. rewrite (Z.mod_small (A1 + 16)) in E by lia. exact E. }
    subst inp.
    assert (ZL1 : ZIface.zlength inb = Z.of_nat (length inb)) by reflexivity.
    assert (ZL2 : Prelim.zlength inb = Z.of_nat (length inb)) by reflexivity.
    assert (INL' : Z.of_nat (length inb) <= 8192) by (first [rewrite <- ZL1; exact INL| rewrite <- ZL2; exact INL]).
    unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in BR1.
    assert (INLB : In (ABase.mkABlock (ABase.ABHeap p1) A1 8208) (LBa F LA LBL)).
    { change (ABase.mkABlock (ABase.ABHeap p1) A1 8208) with (to_ablock (p1, A1, 8208)). apply In_LBa_l. exact B1L. }
    (* the input interval, a scratch interval: apart from every block of the caller, the arena and the library *)
    assert (SIV : A_minvA.scr_ivsA LA [(A1 + 16, A1 + 16 + Z.of_nat (length inb))]).
    { intros iv [<-|[]]. exists (p1, A1, 8208). unfold ab3_addr, ab3_size. cbn [fst snd].
      split; [exact B1T|]. Show. lia. }
    pose proof (A_minvA.scr_factsA_of AI _ _ _ F LA LBL m _ HP SIV) as SF.
    assert (SAP : forall b', In b' (ac_lb F ++ A_minvA.lib_arenaA LA ++ LBL) ->
              A1 + 16 + Z.of_nat (length inb) <= ab3_addr b' \/ ab3_addr b' + ab3_size b' <= A1 + 16).
    { intros b' Hb'. exact (A_minvA.sfa_blk _ _ _ _ SF _ b' (or_introl eq_refl) Hb'). }
    (* the stream's next_out / avail_out cells *)
    destruct (srep_infA_curA _ _ _ _ _ _ SREP) as (no & ao & NOC & AOC).
    (* ==== inflateSync (ZSYNC, at sp = ac_sp F; the reset's free and the wbits = 0 free inside) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zleafA.implMDA_leaves.
      eapply ZSYNC with (L := ac_L F) (RNG := RNG) (d := d) (s := s) (LB := ac_lb F ++ LA) (LBL := LBL) (FK := ac_fk F)
                        (HA := HA) (lo := ac_lo F) (inp := A1 + 16) (no := no) (ao := ao).
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_hook_preA.
        rewrite (MState.unsigned_lit (ac_sp F)) by lia.
        pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateSync_siteA_r2.ISYNC_STACK_A_room as ROOM.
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
          | |- d_alloc_n _ + 1 < _ => exact ANR
          | |- Forall _ (d_cfg _) => exact (vw_cfg _ WF)
          | |- ids_ok _ _ => exact (di_ids _ DI)
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv _ _ => exact MI
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RT
          | |- stk _ _ _ _ => exact STK
          | |- ATOP + 4096 <= _ => exact ALO
          | |- HIGHMEM_LO <= _ => unfold HIGHMEM_LO; lia
          | |- _ + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isyncStmt.ISYNC_STACK_A <= _ => lia
          | |- _ <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top _ => exact STOP
          | |- _ mod 16 = 0 => clear - A32; Z.div_mod_to_equations; lia
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 _ _ _ _ => exact SZI
          | |- _ = Z_to_bv 64 RATP_A => reflexivity
          | |- bv_unsigned _ mod 2 = 0 => exact X1E
          | |- frm0 _ => exact FRM
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng _ _ _ => first [exact FSTK| exact FSTKS| exact FIMG| exact FIMGS]
          | |- ?g => idtac "UNM" g; fail "UNMATCHED"
          end.
      - exact TRZ.
      - exact TRS.
      - exact SREP.
      - exact (LibRepA.cars_carq _ CARS0).
      - exact (LibRepA.cars_carw _ CARS0).
      - (* the ISYNC-TIE: CARw's wrap / flags conjunct *)
        intros W0. apply TIE. rewrite W0. reflexivity.
      - exists sblk. split; [| unfold ab3_addr, ab3_size in *; lia].
        apply in_or_app; right. apply In_lib_arenaA. apply LibRepAP.pay_arenaA_sub. exact INsblk.
      - (* the stream lies below the arm's stack *)
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_apartA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.strm_ivlsIA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.blk_ivlsIA.
        constructor; [right; cbn [snd]; unfold ab3_addr, ab3_size in *; lia|].
        apply Forall_forall. intros iv Hiv. apply in_flat_map in Hiv. destruct Hiv as (b & Hb & Hiv).
        destruct (bmapA (d_blocks d) LBL b) as [blk|] eqn:EB; [| destruct Hiv].
        destruct Hiv as [<-|[]]. right. cbn [fst snd].
        assert (INBk : In blk (ac_lb F ++ LA ++ LBL)).
        { apply in_or_app; right; apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ EB). }
        pose proof (blkA_range AI _ _ _ F LA LBL m _ HP INBk) as (_ & _ & BT). lia.
      - (* the stream's footprint: its z_stream and its blocks, slices of live heap blocks *)
        split.
        + intros P' n' H1 H2 H3.
          destruct sblk as [[ps As] ns]. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
          apply (A_ksiteA.blk_factsK AI _ _ _ _ _ ps As ns P' n' HP); [| lia| lia| lia].
          change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap ps) As ns)
            with (to_ablock (ps, As, ns)). exact INsB.
        + intros b blk Hb EB P' n' H1 H2 H3.
          assert (INBk : In blk (ac_lb F ++ LA ++ LBL)).
          { apply in_or_app; right; apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ EB). }
          destruct blk as [[pb' Ab'] nb']. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
          apply (A_ksiteA.blk_factsK AI _ _ _ _ _ pb' Ab' nb' P' n' HP); [| lia| lia| lia].
          change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb') Ab' nb')
            with (to_ablock (pb', Ab', nb')). apply In_LBa_l. exact INBk.
      - exact WCL0.
      - cbn [is_bits iset_head] in B39. lia.
      - (* the four cursor cells *)
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isyncStmt.zi_cursorsA.
        refine (conj NIC (conj _ (conj NOC AOC))). rewrite ZL1. exact AIC.
      - exact INB.
      - exact INBR.
      - rewrite ZL1. lia.
      - (* the input in client memory: a slice of a heap block *)
        unfold amem_rng, HIGHMEM_LO, SHB in *. rewrite ZL1. lia.
      - left. rewrite ZL1. lia.
      - intros NZ. rewrite ZL1 in *. split.
        + apply (proj1 (A_ksiteA.blk_factsK AI _ _ _ _ _ p1 A1 8208 (A1 + 16) (Z.of_nat (length inb)) HP INLB
                          ltac:(lia) ltac:(lia) NZ)).
        + exists (ABase.mkABlock (ABase.ABHeap p1) A1 8208). cbn [ABase.ab_addr ABase.ab_size].
          split; [| lia]. unfold LBa in INLB. rewrite <- app_assoc. exact INLB.
      - (* the input apart from the stream (its z_stream and its blocks) *)
        intros a Ha. rewrite ZL1 in Ha.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isyncStmt.isyncX, fp_strmA, fp_blksA.
        intros [Hs|(b & blk & Hb & EB & Hr)].
        + assert (INsA : In sblk (ac_lb F ++ A_minvA.lib_arenaA LA ++ LBL)).
          { apply in_or_app; right; apply in_or_app; left. apply LibRepAP.pay_arenaA_sub. exact INsblk. }
          pose proof (SAP sblk INsA). unfold ab3_addr, ab3_size in *. lia.
        + assert (INBk : In blk (ac_lb F ++ A_minvA.lib_arenaA LA ++ LBL)).
          { apply in_or_app; right; apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ EB). }
          pose proof (SAP blk INBk). lia.
      - intros NZ. rewrite ZL1 in *.
        exact (A_hsiteA.blk_rng_subA AI _ _ _ _ _ p1 A1 8208 (A1 + 16) (Z.of_nat (length inb)) HP INLB
                 ltac:(lia) ltac:(lia) NZ). }
    cbv beta. intros [[ist' zr] d'] s' RNG' ms' [PO LEAF].
    (* the model's row at the call's leaf: CARw kept (InflateCarrier14.carw_sync14), the header id kept or cleared *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zleafA.zliftD_leafA _ _ _ _ _ _ _ _ _ LEAF) as (g & EZL).
    cbv beta in EZL. cbn [fst] in EZL.
    assert (WS : InflateCarReq.CARw ist -> InflateCarReq.CARw ist')
      by exact (InflateCarrier14.carw_sync14 _ _ _ _ _ _ _ _ EZL).
    pose proof (isync_headA _ _ _ _ _ _ _ _ _ EZL) as HDH.
    cbv beta iota delta [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isyncStmt.isync_postA] in PO.
    destruct PO as (FPK & i0 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & i8 & i9 & i10 & i11 & i12 & i13 & FR' & fc' & m'
                    & -> & FRM' & ED & HP' & SOE & AEF' & MI' & RT' & STK' & SZS' & FRK & RCR & CNS & PERM & SREP' & CUR'
                    & CAR' & CQ').
    subst d'.
    rewrite (MState.unsigned_lit (ac_sp F)) in STK', SZS', FRK by lia.
    set (fr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.ir2_frA ist ist') in *.
    (* ==== the slot re-filed (A_refileIF.refile_infFA, the block-freed form) ==== *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIF.refile_infFA
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA
                  AI TFP ACI_DSLC HPA glob_shzA RL hpA_infR GS_ACI ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                  ACI_SSP ACI_BUFH ACI_RSEG) as RF.
    destruct (RF F RNG RNG' d s s' m m' c LA LBL errv HA slot z (zr_strm zr) ist ist' hnv pv (ac_sp F) fr
                AOK MO LX DI SLT NTH (eq_sym PWS) ltac:(unfold ARM_STACK_A in LOS; lia) ltac:(lia) FPK
                ltac:(intros a H1 H2 H3; apply FRK; [exact H1| unfold LBa in H2; rewrite <- app_assoc; exact H2| exact H3])
                (ir2_fr_inclR ist ist')
                ltac:(unfold LBa; rewrite <- app_assoc in HP'; exact HP') SOE AEF' MI' RT' STK'
                SREP' PERM (LibRepA.cars_step _ _ CAR' (fun _ => CQ') WS) HDH)
      as (MOR & PRR & DIR & LXR).
    (* ==== the post ==== *)
    split; [exact FPK|].
    unfold isyncA_postA. cbv beta iota.
    exists i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, FR', fc', m', fr.
    pose proof (srep_infA_totalA _ _ _ _ _ _ SREP') as (TIC & TIR).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isyncStmt.zi_cursorsA in CUR'.
    destruct CUR' as (NIC' & AIC' & _ & _).
    rewrite <- PWS.
    refine (conj eq_refl (conj FRM' (conj RCR (conj eq_refl (conj (ir2_frA_lenA ist ist')
              (conj _ (conj PRR (conj CNS (conj NIC' (conj AIC' (conj TIC TIR))))))))))).
    apply (proj2 (MemInvAc_iff LIBA HPA AI glob_shzA F RNG' _ s' m' c)).
    exists LA, (lremsA fr (d_blocks d) LBL), errv. exact MOR.
  Qed.
End ISyncSiteAProof.
