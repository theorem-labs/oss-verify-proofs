(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS GzqS GzqM GzqLeaf SysState ZHooksS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmt TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdArmsS GzRdDinvS GzRdRunW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzErrorS GzReadM GzReadFuel GzRdOpsM GzReadRun GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS GzRdSFuel GzBoundS GzBoundS_proof SysAbsentOk GzArmRdF2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model PA_lib PA_stageS P_u16_u64 P_aflag PA_mut.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqRun GzRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzqStmtPS GzCallP GzCallConcP SchedRepS ZliftSRefileP ZliftSExitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzRepsC GzReadP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsCWQ GzRdRunWC ZliftSExitErrnoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdStepPf GzRdErrno GzEAKeepLoad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzArmCallP GzArmCallPf GzRefileMachS HStoreKitS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzInHeapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsCFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP GzqLocalsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From Stdlib Require Import Permutation.
From stdpp Require base.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzqArmLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hget0_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_Agzq_walk S_Agzq_walk2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A42_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A42.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
 
Definition FMT_gz_ungetcS : list Z := str "gz_ungetc c=%d rc=%d err=%d" ++ [10; 0].
Definition ung_lineS (c r e : Z) : list Z := s"gz_ungetc c=" ++ sdecZ c ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ e ++ nl.
Lemma line_gz_ungetcS : forall c r e, -2^31 <= c < 2^31 -> -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
  renders FMT_gz_ungetcS [PA_i c; PA_i r; PA_i e] (ung_lineS c r e).
Proof. intros c r e R1 R2 R3. unfold FMT_gz_ungetcS, ung_lineS, nl. pp_line. Qed.
Lemma ung_lineS_len : forall c r e, 1 <= zlength (ung_lineS c r e) <= 239.
Proof.
  intros c r e. unfold ung_lineS, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length c) as L1. pose proof (PA_model.sdecZ_length r) as L2.
  pose proof (PA_model.sdecZ_length e) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (sdecZ c). generalize dependent (sdecZ r). generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma ung_lineS_bytes : forall c r e, Forall (fun ch => 0 <= ch < 256) (ung_lineS c r e).
Proof.
  intros. unfold ung_lineS, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

 
Local Lemma stk_store4_42 : forall (m m' : word -> option byte) lo hi q w, stk psegsS m lo hi -> munch [(q, q + 4)] m m' ->
  wmono psegsS m m' -> rw_cells psegsS m' q [C4 w] -> 0 <= q -> stk psegsS m' lo hi.
Proof.
  intros m m' lo hi q w (L0 & H0 & HS) MU WM [[_ HB] _] Q0. split; [exact L0|]. split; [exact H0|].
  intros a Ha. destruct (HS a Ha) as [W [b B]]. split; [apply WM; exact W|].
  destruct HB as (B0 & B1 & HB). cbn [cells_bytes cbytes app] in HB, B1.
  destruct (Z_lt_ge_dec a q) as [L|L]; [| destruct (Z_lt_ge_dec a (q + 4)) as [L2|L2]].
  - exists b. unfold mrd in *. rewrite MU; [exact B|]. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
  - assert (I4 : (Z.to_nat (a - q) < length (le4 w ++ []))%nat) by (rewrite app_nil_r, length_le4; lia).
    pose proof (HB _ I4) as HBi.
    destruct (nth_error (le4 w ++ []) (Z.to_nat (a - q))) as [x|] eqn:NE; [| apply nth_error_None in NE; lia].
    exists x. replace (wa a) with (wa (q + Z.of_nat (Z.to_nat (a - q)))) by (f_equal; lia). exact HBi.
  - exists b. unfold mrd in *. rewrite MU; [exact B|]. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
Qed.

 
Local Lemma presS_of_munch_out42 : forall F (Wn : Z -> Prop) W (m m' : word -> option byte), munch W m m' -> wmono psegsS m m' ->
  (forall a, 0 <= a < 2^64 -> pclientS F Wn a -> outside W a) -> presS F Wn m m'.
Proof.
  intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
Qed.



Lemma mf_zexit_h42 : forall (d d' : DS) hs k, ZliftSExitP.zexit_shape d d' ->
  d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k -> 0 <= k -> d_pc d <= d_fe d -> mf k d (sd_h d' hs).
Proof.
  intros d d' hs k ZX A K P. unfold ZliftSExitP.zexit_shape in ZX. rewrite ZX. destruct d.
  constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

 
Lemma ztinv_t42 : forall (d : DS) s e, ZtInvU.ztinv d -> - 2 ^ 31 <= e < 2 ^ 31 ->
  ZtInvU.ztinv (sd_t d (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s) e)).
Proof.
  intros d s e H HE. destruct d as [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ?]; destruct d_t;
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & _);
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
          (conj H12 HE)
          ))))))))))).
Qed.

 
Lemma opnd_pre_of_u8_42 : forall vA v payload, P_aflag.u8_pre vA v payload -> P_u16_u64.opnd_pre vA v payload.
Proof.
  intros vA v payload (W & _ & P0 & VB & L & LE & FE & PP & SEP).
  unfold P_u16_u64.opnd_pre. refine (conj W (conj _ (conj VB (conj L (conj LE (conj FE (conj _ SEP))))))); lia.
Qed.



Lemma zliftS_ext42 : forall {A} (garb : Z -> Z -> Z) (m1 m2 : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (d : DS),
  m1 (ZHooksS.hooksS garb) (ZHooksS.gs0 d) = m2 (ZHooksS.hooksS garb) (ZHooksS.gs0 d) ->
  @ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m1 d = @ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m2 d.
Proof.
  intros A garb m1 m2 d E. unfold ZHooksS.zliftS.
  match goal with |- bindD _ ?K1 d = bindD _ ?K2 d => change (K1 d d = K2 d d) end.
  cbv beta. rewrite E. reflexivity.
Qed.



Lemma zliftS_exit_nolog42 : forall (segs : list Segment) {A} (garb : Z -> Z -> Z)
    (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (d0 : DS) (a : A) (g : ZHooksS.zgS) (s0 : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  m (ZHooksS.hooksS garb) (ZHooksS.gs0 d0) = Prog.MRet (a, g) -> ZHooksS.gs_log g = [] ->
  implM segs (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m d0) s0 Q ms ->
  implM segs (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m d0) s0
    (fun r s' ms' => Q r s' ms' /\ d_blocks (snd r) = d_blocks d0) ms.
Proof.
  intros segs A garb m d0 a g s0 Q ms E L H.
  pose proof (ZliftSExitP.implMD_tallP segs _ (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m) d0 s0 _ Q ms H
                (ZliftSExitP.zliftS_exit A garb m d0 a g s0 E)) as H2.
  eapply implM_mono; [exact H2|]. intros [a' d'] s' ms' [HQ (_ & (ps & _ & Ed) & _)]. cbn [fst snd] in *.
  split; [exact HQ|]. rewrite Ed, L. reflexivity.
Qed.

 
Lemma sbind_ret42 : forall {St A B : Type} (m : ZIface.SM St A) (k : A -> ZIface.SM St B) (s : St) x,
  ZIface.sbind m k s = Prog.MRet x -> exists a s1, m s = Prog.MRet (a, s1) /\ k a s1 = Prog.MRet x.
Proof.
  intros St A B m k s x H. unfold ZIface.sbind in H.
  destruct (m s) as [[a s1]| | |]; cbn in H; [exists a, s1; split; [reflexivity| exact H]| discriminate..].
Qed.

 
Lemma gzungetc_m_rc42 : forall strerror_m gz_error_h gz_look_m gz_decomp_m (G : Type) (hk : ZHooksS.gzhooks G)
    (sf ff : nat) (c : Z) (g : GzStateS.gzst) (gh : G) (r : Z) (g' : GzStateS.gzst) (gh' : G),
  @GzRdOpsM.gzungetc_m strerror_m gz_error_h gz_look_m gz_decomp_m G hk sf ff c g gh = Prog.MRet ((r, g'), gh') ->
  r = -1 \/ r = c.
Proof.
  intros strerror_m gz_error_h gz_look_m gz_decomp_m G hk sf ff c g gh r g' gh' H. unfold GzRdOpsM.gzungetc_m in H.
  repeat (cbv zeta beta in H; first
    [ match type of H with (if ?b then _ else _) _ = _ => destruct b end
    | apply sbind_ret42 in H; destruct H as (? & ? & _ & H)
    | match type of H with ZIface.sret _ _ = _ => unfold ZIface.sret in H end ]).
  all: injection H; intros; subst; auto.
Qed.

 
Lemma runU_set42 : forall (hs : list (handle DslZlibS.zobj)) (slot : N) (he : handle DslZlibS.zobj) (s : Z),
  (forall i g, (i < 16)%N -> h_p (nthN i hs h_empty) = Some (DslZlibS.ZO_gz g) -> GzBoundS.gz_runU s g) ->
  (forall g, h_p he = Some (DslZlibS.ZO_gz g) -> GzBoundS.gz_runU s g) ->
  forall i g, (i < 16)%N -> h_p (nthN i (set_nthN slot hs he) h_empty) = Some (DslZlibS.ZO_gz g) -> GzBoundS.gz_runU s g.
Proof.
  intros hs slot he s H Hhe i g Hi Hg.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.nthN_set_nthN_cases hs slot i he h_empty) as [E|E];
    rewrite E in Hg; [exact (Hhe g Hg)| exact (H i g Hi Hg)].
Qed.

Section Run42.
  Context {rc : runConstT}.
   
  Lemma minvc_runU42 : forall librep hp F d st m c, MemInvSc librep hp F d st m c ->
    forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (DslZlibS.ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g.
  Proof.
    intros librep hp F d st m c MC.
    destruct MC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                    _ & _ & _ & _ & _ & G23).
     
    lazymatch type of G23 with _ /\ _ => exact (proj1 G23) | _ => exact G23 end.
  Qed.
End Run42.

Section Post42.
  Context {rc : runConstT}.
  

  Lemma gz_call_post_nobuf42 : forall sp tp LB LBL (X : Z -> Prop) lo m st' d' m' LBL' fc' B,
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP PSpPres.rpres LibBlkMap.lbl_rel
      (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS rauxv_ok sp tp LB LBL
      (fun a => X a \/ GzReadP.no_buf a) lo m st' d' m' LBL' fc' B ->
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP PSpPres.rpres LibBlkMap.lbl_rel
      (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS rauxv_ok sp tp LB LBL X lo m st' d' m' LBL' fc' B.
  Proof.
    intros sp tp LB LBL X lo m st' d' m' LBL' fc' B ((MI & STK & AUX & HP & LBR & RP & SYSC & ERR & SCH & KL) & XP & ND & IDS).
    refine (conj (conj MI (conj STK (conj AUX (conj HP (conj LBR (conj _ (conj SYSC (conj ERR (conj SCH _)))))))))
                 (conj XP (conj ND IDS))).
    - eapply PSpPres.rpres_weaken; [exact RP| lia| intros b Hb; exact Hb|].
      intros a [[Xa|[]]|Ya]; [left; exact Xa| right; exact Ya].
    - intros k Hk. destruct (KL k Hk) as [K|K]; [left; exact K|].
      right. intros a Ha. destruct (K a Ha) as [Xa|[]]. exact Xa.
  Qed.
End Post42.

 
Lemma errno_rng42 : forall (d : DS), ZtInvU.ztinv d -> - 2 ^ 31 <= DslZlibS.zt_errno (d_t d) < 2 ^ 31.
Proof. intros d (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ER). exact ER. Qed.

Section Arm42S.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
   
  Variable GZUNGETC_DEPTH_S : Z.

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
   
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis note_siteGS : note_siteGS.note_siteGS_stmt.
  Hypothesis hget0_siteS : hget0_siteS.hget0_siteS_stmt.
   
  Hypothesis Z42S : zstepS 42%N = @GzRdArmsS.op_gz_ungetc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m
                      (@GzErrorS.gz_error_h) (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
                      (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G).
  Hypothesis BK42S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 42%N.
  Hypothesis BKK42S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 42%N.
   
  Hypothesis GZUD_LE : 0 <= GZUNGETC_DEPTH_S <= ArmStmtS.ARM_STACK_S.
  Hypothesis GZU : @GzRdOpsP.gzungetc_stmtWRK rc DPSImg.psegsS AddrPS.d_fabsent RHEAP PSpPres.rpres LibBlkMap.lbl_rel
                     (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS rauxv_ok RATP prelro_cells0
                     LibBlkMap.bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gzungetc GZUNGETC_DEPTH_S.
  Hypothesis GZUNR : @GzRdOpsP.gzungetc_nr_stmtPK rc DPSImg.psegsS AddrPS.d_fabsent RHEAP PSpPres.rpres LibBlkMap.lbl_rel
                     (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS rauxv_ok RATP prelro_cells0
                     LibBlkMap.bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gzungetc GZUNGETC_DEPTH_S.
  Hypothesis GZE : GzqStmtPS.gzerror_stmtPS.
   
  Hypothesis GZOK : forall m L p g,
    GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m L p g ->
    List.NoDup (GzStateS.gz_blks g) -> GzCloseRunS.gzclose_ok g.

  Lemma arm42_read_br :
    forall (F :
        actxS)
      (d :
        dstate bptr zt zobj)
      (st :
        PState)
      (t0 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t1 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t2 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a4 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a7 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s3 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s4 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s5 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s6 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s7 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s8 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s9 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s10 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s11 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t3 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t4 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t5 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t6 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (sv :
        list (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
      (loc :
        list (bv (Npos (xO (xO (xO xH))))))
      (FR :
        bvmap (Npos (xI (xO xH))) (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
      (fc :
        bv (Npos (xO (xO (xO (xO (xO xH)))))))
      (m :
        forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH))))))
      (AOK :
        @sactx_ok rc F)
      (c :
        vmc)
      (DI :
        dinv d)
      (NB0 :
        @eq Z (@d_nbits bptr zt zobj d) Z0)
      (LSV :
        @eq nat (@Datatypes.length (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) sv) (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))
      (FRM :
        frm0 fc)
      (FSZ :
        forall _ : N.le (Npos (xO (xO (xI (xI xH))))) (Npos (xO (xI (xO (xI (xO xH)))))), and (Z.le (SysState.sysm_file_size (zt_sys (@d_t bptr zt zobj d))) SysState.FILE_MAX) (SysAbsentOk.sys_absent_ok (zt_sys (@d_t bptr zt zobj d))))
      (GRM :
        gz_roomS d)
      (A16 :
        @eq Z (Z.modulo (ac_sp F) (Zpos (xO (xO (xO (xO xH)))))) Z0)
      (ALO :
        Z.le (@ATOP rc) (ac_lo F))
      (ARS :
        Z.le (Z.add (ac_lo F) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))) (Z.sub (ac_sp F) (Zpos (xO (xO (xO (xO (xI (xO (xI (xO xH)))))))))))
      (ATR :
        Z.le (Z.add (ac_sp F) (Zpos (xO (xO (xO (xO (xI (xO (xI (xI (xO (xO xH)))))))))))) (ac_ab F))
      (AB47 :
        Z.le (ac_ab F) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xO xH))))))))
      (PKC :
        @eq Z (pk_cfg (ac_k F)) (ac_cfg F))
      (AL :
        Z.le RunConst.ATOP_MIN (@ATOP rc))
      (RM1 :
        Z.le (@d_pc bptr zt zobj d) (@d_fe bptr zt zobj d))
      (RM2 :
        Z.lt (Z.add (@d_alloc_n bptr zt zobj d) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH)))))))
      (RM3 :
        Z.lt (Z.add (@d_out_bytes bptr zt zobj d) (Z.mul (Zpos (xI (xI (xI (xI (xO (xI (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO xH))))))))) (Z.pow (Zpos (xO xH)) (Zpos (xO (xI (xI (xI (xI xH))))))))
      (FS42 :
        Z.le (SysState.sysm_file_size (zt_sys (@d_t bptr zt zobj d))) SysState.FILE_MAX)
      (SAO42 :
        SysAbsentOk.sys_absent_ok (zt_sys (@d_t bptr zt zobj d)))
      (SPD16 :
        @eq Z (Z.modulo (Z.sub (ac_sp F) (Zpos (xO (xO (xO (xO (xI (xO (xI (xO xH)))))))))) (Zpos (xO (xO (xO (xO xH)))))) Z0)
      (slot :
        N)
      (e :
        handle zobj)
      (y15 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (y16 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (m2 :
        forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH))))))
      (d2 :
        dstate bptr zt zobj :=
        @sd_pc bptr zt zobj d (hget0_siteS.hget0_pcS d))
      (c2 :
        vmc :=
        set_pc c (hget0_siteS.hget0_pcS d))
      (pv :
        Z :=
        hget0_siteS.hget0_a0S c (@Some (prod N (handle zobj)) (@pair N (handle zobj) slot e)))
      (A0R :
        and (Z.le Z0 pv) (Z.lt pv (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH))))))))))
      (SL :
        N.lt slot (Npos (xO (xO (xO (xO xH))))))
      (EE :
        @eq (handle zobj) e (@nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj)))
      (HK :
        @eq Z (@h_kind zobj e) K_GZ)
      (HPN :
        not (@eq (option zobj) (@h_p zobj e) (@None zobj)))
      (P0 :
        Z.lt Z0 pv)
      (PCB :
        and (Z.le (@d_pc bptr zt zobj d) (hget0_siteS.hget0_pcS d)) (Z.le (hget0_siteS.hget0_pcS d) (@d_fe bptr zt zobj d)))
      (DH2 :
        @eq (list (handle zobj)) (@d_h bptr zt zobj d2) (@d_h bptr zt zobj d))
      (PC2 :
        Z.le (@d_pc bptr zt zobj d2) (@d_fe bptr zt zobj d2))
      (BRK2 :
        not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried))
      (P :
        list (bv (Npos (xO (xO (xO xH))))) :=
        to_bytes (@d_prog bptr zt zobj d2))
      (IB12 :
        Z.le (blk_addr (ac_buf F)) (ac_cfg F))
      (IB22 :
        Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d2))) (ac_pay F))
      (IB32 :
        Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d2))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F))))
      (PPOS2 :
        Z.lt Z0 (ac_pay F))
      (PTOP2 :
        Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d2))) (@ATOP rc))
      (b0 :
        N)
      (d3 :
        dstate bptr zt zobj)
      (EBD :
        @eq (prod N (dstate bptr zt zobj)) (A26D.boundedD (Npos (xI (xO (xO (xO (xO (xO (xO (xO xH))))))))) d2) (@pair N (dstate bptr zt zobj) b0 d3))
      (BB :
        @eq Z (Z.of_N b0) (PA_stageS.bounded_val c2 P (Z.of_N (Npos (xI (xO (xO (xO (xO (xO (xO (xO xH))))))))))))
      (z13 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (z14 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (m3 :
        forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH))))))
      (c3 :
        vmc :=
        set_pc c2 (@snd Z Z (P_u16_u64.u16_fun (mv_frame_end c2) P (mv_pc c2))))
      (PLE :
        Z.le (mv_pc c2) (mv_frame_end c2))
      (u :
        Z :=
        @fst Z Z (P_u16_u64.u16_fun (mv_frame_end c2) P (mv_pc c2)))
      (UB :
        and (Z.le Z0 u) (Z.lt u (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))
      (B0E :
        @eq Z (Z.of_N b0) (Z.modulo u (Zpos (xO (xI (xO (xO (xO (xO (xO (xO xH)))))))))))
      (E3P :
        @eq (list Z) (@d_prog bptr zt zobj d3) (@d_prog bptr zt zobj d2))
      (E3C :
        @eq (list Z) (@d_cfg bptr zt zobj d3) (@d_cfg bptr zt zobj d2))
      (E3F :
        @eq Z (@d_fe bptr zt zobj d3) (@d_fe bptr zt zobj d2))
      (E3H :
        @eq (list (handle zobj)) (@d_h bptr zt zobj d3) (@d_h bptr zt zobj d2))
      (E3T :
        @eq zt (@d_t bptr zt zobj d3) (@d_t bptr zt zobj d2))
      (E3A :
        @eq (list (prod bptr Z)) (@d_arena bptr zt zobj d3) (@d_arena bptr zt zobj d2))
      (E3B :
        @eq (list (prod N (prod bptr Z))) (@d_blocks bptr zt zobj d3) (@d_blocks bptr zt zobj d2))
      (E3S :
        @eq Z (@d_sched32 bptr zt zobj d3) (@d_sched32 bptr zt zobj d2))
      (E3N :
        @eq Z (@d_alloc_n bptr zt zobj d3) (@d_alloc_n bptr zt zobj d2))
      (E3OB :
        @eq Z (@d_out_bytes bptr zt zobj d3) (@d_out_bytes bptr zt zobj d2))
      (E3OW :
        @eq Z (@d_out_written bptr zt zobj d3) (@d_out_written bptr zt zobj d2))
      (E3DG :
        @eq Z (@d_digest bptr zt zobj d3) (@d_digest bptr zt zobj d2))
      (E3TE :
        @eq bool (@d_terse bptr zt zobj d3) (@d_terse bptr zt zobj d2))
      (MC3 :
        @MemInvSc rc librep hp F d3 st m3 c3)
      (MF3 :
        mf Z0 d d3)
      (PC3 :
        Z.le (@d_pc bptr zt zobj d3) (@d_fe bptr zt zobj d3))
      (SV3 :
        rw_cells psegsS m3 (Z.add (Z.sub (ac_sp F) (Zpos (xO (xO (xO (xO (xI (xO (xI (xO xH)))))))))) S_DS_SAVES_OFF) (@map (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) cell C8 sv))
      (LOC3 :
        rw_cells psegsS m3 (Z.sub (ac_sp F) (Zpos (xO (xO (xO (xO (xI (xO (xI (xO xH)))))))))) (@cons cell (CB (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) loc) (@nil cell)))
      (PRA3 :
        presS F (winArmS F) m m3)
      (LA3 :
        list block)
      (LBL3 :
        list block)
      (NL3 :
        @MemInvScNL rc hp F d3 st m3 c3 LA3 LBL3 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (zt_errno (@d_t bptr zt zobj d3))))
      (LR3 :
        librep m3 d3 (pws c3) LA3 LBL3)
      (HP3 :
        @RHEAP rc st (@app block (ac_lb F) (@app block LA3 LBL3)) m3)
      (BRK3 :
        not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried))
      (IB13 :
        Z.le (blk_addr (ac_buf F)) (ac_cfg F))
      (IB23 :
        Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d3))) (ac_pay F))
      (IB33 :
        Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d3))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F))))
      (WHL3 :
        @eq nat (@Datatypes.length (handle zobj) (@d_h bptr zt zobj d3)) (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))
      (KE :
        forall (e : handle zobj) (_ : @In (handle zobj) e (@d_h bptr zt zobj d3)), and (iff (@eq Z (@h_kind zobj e) K_DEF) (@ex zstrm (fun z : zstrm => @ex deflate_state (fun ds : deflate_state => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_def z ds)))))) (and (iff (@eq Z (@h_kind zobj e) K_INF) (@ex zstrm (fun z : zstrm => @ex inflate_state (fun st : inflate_state => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_inf z st)))))) (and (forall _ : @eq Z (@h_kind zobj e) Z0, @eq (option zobj) (@h_p zobj e) (@None zobj)) (and (@ex Z (fun pv : Z => and (hp (@h_p zobj e) pv) (and (Z.le Z0 pv) (Z.lt pv (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))))) (and (iff (@eq Z (@h_kind zobj e) K_RAW) (@ex (list Z) (fun bs : list Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_raw bs))))) (and (iff (@eq Z (@h_kind zobj e) K_ZBUF) (@ex (list Z) (fun bs : list Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_zbuf bs))))) (and (iff (@eq Z (@h_kind zobj e) K_GZ) (@ex GzStateS.gzst (fun g : GzStateS.gzst => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g))))) (iff (@eq Z (@h_kind zobj e) K_FD) (@ex Z (fun fd : Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_fd fd))))))))))))
      (KG :
        forall (i : N) (g : GzStateS.gzst) (_ : N.lt i (Npos (xO (xO (xO (xO xH)))))) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d3) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m3 (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL3) (@nthN Z i (pws c3) Z0) g)
      (DH3 :
        @eq (list (handle zobj)) (@d_h bptr zt zobj d3) (@d_h bptr zt zobj d))
      (DT3 :
        @eq zt (@d_t bptr zt zobj d3) (@d_t bptr zt zobj d))
      (EN :
        @eq (handle zobj) (@nthN (handle zobj) slot (@d_h bptr zt zobj d3) (@h_empty zobj)) e)
      (EIN :
        @In (handle zobj) e (@d_h bptr zt zobj d3))
      (KGZ :
        iff (@eq Z (@h_kind zobj e) K_GZ) (@ex GzStateS.gzst (fun g : GzStateS.gzst => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g)))))
      (g :
        GzStateS.gzst)
      (HPG :
        @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g)))
      (HPG3 :
        @eq (option zobj) (@h_p zobj (@nthN (handle zobj) slot (@d_h bptr zt zobj d3) (@h_empty zobj))) (@Some zobj (ZO_gz g)))
      (GHI :
        GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m3 (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL3) pv g)
      (cz :
        Z :=
        Z.sub (Z.modulo u (Zpos (xO (xI (xO (xO (xO (xO (xO (xO xH)))))))))) (Zpos xH))
      (CR :
        and (Z.le (Zneg (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))) cz) (Z.lt cz (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))))
      (PNZ :
        not (@eq Z pv Z0))
      (HREP :
        GzStateP.gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL3) pv g)
      (HHI :
        forall _ : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_READ, GzRepsC.gz_rhinvC m3 (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL3) pv g)
      (HIH :
        forall _ : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_WRITE, and (@eq Z (GzStateS.gz_have g) Z0) (GzRepsC.gz_whinvC m3 (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL3) pv g))
      (PBK3 :
        @Permutation N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d3)) (Spec.DslSpec.LibInvD.slots_blks (@d_h bptr zt zobj d3)))
      (LBR3 :
        LibBlkMap.lbl_rel (@d_blocks bptr zt zobj d3) LBL3)
      (DI3 :
        dinv d3)
      (ND3 :
        @List.NoDup N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d3)))
      (GIH :
        GzStateP.gz_in_heap (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL3) g (@app block (@app block (ac_lb F) LA3) LBL3))
      (SW3 :
        SysState.sys_wf (zt_sys (@d_t bptr zt zobj d3)))
      (LOC3X :
        GzLocaleP.LOCALE_OK psegsS m3 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) RATP))
      (RAE :
        @eq Z (Z.modulo (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) S42_RET_UNG)) (Zpos (xO xH))) Z0)
      (WA3 :
        and (Z.le Z0 (@d_alloc_n bptr zt zobj d3)) (Z.lt (@d_alloc_n bptr zt zobj d3) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH))))))))
      (AN3 :
        @eq Z (@d_alloc_n bptr zt zobj d3) (@d_alloc_n bptr zt zobj d))
      (j :
        Z)
      (RUN :
        @GzRunFacts.gz_runL (prod Z GzStateS.gzst) GzRdDinvS.GZUNGETC_RUN_TICKS j ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (fun G : Type => @GzReadFuel.rd_look StrError.strerror_m G) (fun G : Type => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G) ZHooksS.zgS hk (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL cz g) (GzStateS.gz_blks g) (fun (r : prod Z GzStateS.gzst) (kept : list N) => @Permutation N (GzStateS.gz_blks (@snd Z GzStateS.gzst r)) kept))
      (ga1 :
        prod Z GzStateS.gzst)
      (gs1 :
        ZHooksS.zgS)
      (es1 :
        list ZHooksD.zev)
      (RR1 :
        @eq (Prog.M (prod (prod Z GzStateS.gzst) ZHooksS.zgS)) (@GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (fun G : Type => @GzReadFuel.rd_look StrError.strerror_m G) (fun G : Type => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G) ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL cz g (@ZHooksS.gs0 bptr d3)) (@Prog.MRet (prod (prod Z GzStateS.gzst) ZHooksS.zgS) (@pair (prod Z GzStateS.gzst) ZHooksS.zgS ga1 gs1)))
      (LG1 :
        @eq (list ZHooksD.zev) (ZHooksS.gs_log gs1) (@app ZHooksD.zev (@rev ZHooksD.zev es1) (ZHooksS.gs_log (@ZHooksS.gs0 bptr d3))))
      (SC1 :
        @eq Z (ZHooksS.gs_sched32 gs1) (ZHooksS.gs_sched32 (@ZHooksS.gs0 bptr d3)))
      (CF1 :
        @eq (list Z) (ZHooksS.gs_cfg gs1) (ZHooksS.gs_cfg (@ZHooksS.gs0 bptr d3)))
      (TK1 :
        @eq Z (ZHooksS.gs_tick gs1) (GzRunFacts.gz_tick_end (ZHooksS.gs_tick (@ZHooksS.gs0 bptr d3)) es1))
      (NT1 :
        Z.le (Z.of_nat (GzRunS.gz_ntick es1)) GzRdDinvS.GZUNGETC_RUN_TICKS)
      (PK1 :
        Z.le (GzRunS.gz_peak Z0 es1) j)
      (GMOK :
        @eq bool (GzqLeaf.gz_mode_ok (GzStateS.gz_mode g)) true)
      (MR :
        @eq Z (GzStateS.gz_mode g) GzStateS.GZ_READ),
    @implM PState psegsS (prod Z (dstate bptr zt zobj)) (@bindD PState bptr zt zobj (prod Z GzStateS.gzst) Z (@ZHooksS.zliftS PState bptr raw_malloc raw_free (prod Z GzStateS.gzst) ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (fun G : Type => @GzReadFuel.rd_look StrError.strerror_m G) (fun G : Type => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G) ZHooksS.zgS hk (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL cz g)) (fun res : prod Z GzStateS.gzst => match res return MD PState bptr zt zobj Z with
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            | @pair _ _ r g' => @bindD PState bptr zt zobj unit Z (@ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g') (@h_n zobj e)) (fun _ : unit => @bindD PState bptr zt zobj unit Z (@znote PState bptr ps_so set_so_ps (@app Z (s (String (Ascii.Ascii true true true false false true true false) (String (Ascii.Ascii false true false true true true true false) (String (Ascii.Ascii true true true true true false true false) (String (Ascii.Ascii true false true false true true true false) (String (Ascii.Ascii false true true true false true true false) (String (Ascii.Ascii true true true false false true true false) (String (Ascii.Ascii true false true false false true true false) (String (Ascii.Ascii false false true false true true true false) (String (Ascii.Ascii true true false false false true true false) (String (Ascii.Ascii false false false false false true false false) (String (Ascii.Ascii true true false false false true true false) (String (Ascii.Ascii true false true true true true false false) EmptyString))))))))))))) (@app Z (sdecZ cz) (@app Z (s (String (Ascii.Ascii false false false false false true false false) (String (Ascii.Ascii false true false false true true true false) (String (Ascii.Ascii true true false false false true true false) (String (Ascii.Ascii true false true true true true false false) EmptyString))))) (@app Z (sdecZ r) (@app Z (s (String (Ascii.Ascii false false false false false true false false) (String (Ascii.Ascii true false true false false true true false) (String (Ascii.Ascii false true false false true true true false) (String (Ascii.Ascii false true false false true true true false) (String (Ascii.Ascii true false true true true true false false) EmptyString)))))) (@app Z (sdecZ (GzRdArmsS.gz_errS g')) (@cons Z (Zpos (xO (xI (xO xH)))) (@nil Z))))))))) (fun _ : unit => @ret PState bptr zt zobj Z match Z.ltb r Z0 return Z with
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            | true => DSL_LIBERR
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            | false => DSL_OK
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            end))
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            end) d3) st (@arm_postS rc librep hp F (Npos (xO (xI (xO (xI (xO xH)))))) d m sv (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (ac_gp F)) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) RATP)) (MS (mkR (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) S42_RET_UNG) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.sub (ac_sp F) (Zpos (xO (xO (xO (xO (xI (xO (xI (xO xH))))))))))) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (ac_gp F)) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) RATP) t0 t1 t2 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.add (ac_sp F) S_V_OFF)) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) cz) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) cz) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) pv) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Zpos (xI (xI (xI (xI (xI (xI (xI (xI (xI (xI (xI (xI (xI (xI (xI xH))))))))))))))))) z13 z14 y15 y16 a7 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) S_GQ_UNG) fc (@None (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))) m3 (seg_rom psegsS)).
  Proof.
    intros F d st t0 t1 t2 a4 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c DI NB0 LSV FRM FSZ GRM A16 ALO ARS ATR AB47 PKC AL RM1 RM2 RM3 FS42 SAO42 SPD16 slot e y15 y16 m2 d2 c2 pv A0R SL EE HK HPN P0 PCB DH2 PC2 BRK2 P IB12 IB22 IB32 PPOS2 PTOP2 b0 d3 EBD BB z13 z14 m3 c3 PLE u UB B0E E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE MC3 MF3 PC3 SV3 LOC3 PRA3 LA3 LBL3 NL3 LR3 HP3 BRK3 IB13 IB23 IB33 WHL3 KE KG DH3 DT3 EN EIN KGZ g HPG HPG3 GHI cz CR PNZ HREP HHI HIH PBK3 LBR3 DI3 ND3 GIH SW3 LOC3X RAE WA3 AN3 j RUN ga1 gs1 es1 RR1 LG1 SC1 CF1 TK1 NT1 PK1 GMOK MR.
    unfold RunConst.ATOP_MIN in AL.
         
        destruct (HHI MR) as (RH & RWQ & RUI & RWB & RCP0 & _).
        

        assert (BND : GzBoundS.gz_bndU g).
        { assert (STP : 0 <= d_steps d - 1 <= GzBoundS.GZ_STEPS_MAX).
          { pose proof (di_wf _ DI) as WFd. pose proof (vw_steps _ WFd) as STV1. pose proof (vw_budget _ WFd) as STV2.
            pose proof (vw_step_max _ WFd) as STV3. pose proof GRM as (STV0 & _).
            unfold GzBoundS.GZ_STEPS_MAX. clear - STV0 STV1 STV2 STV3. lia. }
          pose proof GRM as (_ & GSR).
          assert (HPGd : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite <- DH3; exact HPG3).
          exact (GzBoundS_proof.gz_runU_bnd _ g STP (GSR slot g SL HPGd)). }
         
        assert (RDF3 : SysState.desc_of (zt_sys (d_t d3)) (GzStateS.gz_fd g) <> None ->
                       SysState.s_size (zt_sys (d_t d3)) <= GzReadM.GZ_RD_FILE_MAX).
        { intros D. rewrite DT3 in D |- *.
          exact (GzArmRdF2.rd_f2_of_guard _ (GzStateS.gz_fd g) FS42 SAO42 D). }
        assert (RDW : GzReadRun.gz_rdW g) by exact (conj RWB (conj RWQ RUI)).
        assert (MSGOK : GzReadRun.gz_msgok g).
        { intros EM. destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            _ & _ & _ & _ & _ & _ & _ & (_ & _ & MOK & _) & _).
          unfold GzStateP.msg_ok in MOK. destruct (GzStateS.gz_msg g) as [|b s]; [reflexivity|].
          destruct MOK as (NE & _). contradiction (NE EM). }
        assert (RB : GzReadFuel.rd_bounded g (ZHooksS.gs0 d3)).
        { pose proof (GzReadM.gz_rhinv_want g RH) as (W1 & W2).
          split; [exact RH|]. split; [unfold GzReadM.GZ_RD_BUF_MAX; lia|]. split; [unfold GzReadM.GZ_RD_BUF_MAX; lia|].
          cbn [ZHooksS.gs_sys ZHooksS.gs0]. rewrite DT3. unfold GzReadM.GZ_RD_FILE_MAX. unfold SysState.FILE_MAX in FS42. lia. }
         
        pose proof (GZU pv g cz GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) CR (le_n _) (le_n _)) as CT.
        unfold GzRdOpsP.rdo_contractKD, GzRdOpsP.rdo_contractXD in CT.
        assert (RMT : d_alloc_n d3 + GzRdOpsP.GZUNGETC_TICKS_W < 2^31).
        { unfold GzRdOpsP.GZUNGETC_TICKS_W. rewrite AN3. lia. }
        pose proof (@GzArmCallP.minv_gz_call_pre_room rc librep hp F d3 st m3 c3 LA3 LBL3 (ac_sp F - 336)
                      GZUNGETC_DEPTH_S GzRdOpsP.GZUNGETC_TICKS_W (Z_to_bv 64 S42_RET_UNG) fc
                      AOK NL3 LR3 LR_BLKS DI3 RMT) as PRE0.
        eapply implMD_bind.
        { eapply (ZliftSRefileP.zliftS_refile raw_malloc raw_free psegsS _ ZHooksD.G0 _ snd
                    (fun r kept => Permutation (GzStateS.gz_blks (snd r)) kept) GzRdDinvS.GZUNGETC_RUN_TICKS j d3 slot g st).
          - exact RUN.
          - intros a kept PK. exact PK.
          - exact SW3.
          - exact HPG3.
          - exact PBK3.
          - exact ND3.
          - pose proof (di_ids _ DI3) as [X _]. exact X.
          - lia.
          - unfold GzRdDinvS.GZUNGETC_RUN_TICKS. lia.
          - eapply (ZliftSExitErrnoP.zliftS_exit_implM_errno psegsS _ ZHooksD.G0 _ d3 ga1 gs1 st); [exact RR1|].
            match goal with |- implM _ (ZHooksS.zliftS _ _ _ ?M _) _ _ _ =>
              rewrite (zliftS_ext42 ZHooksD.G0 M (fun hk => GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h)
                         (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) hk
                         (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL cz g) d3)
            end.
             
            2: { reflexivity. }
            assert (TKW : 0 <= GzRdOpsP.GZUNGETC_TICKS_W <= ARM_TICKS_MAX)
              by (unfold GzRdOpsP.GZUNGETC_TICKS_W, ARM_TICKS_MAX; lia).
            assert (DLO : ac_lo F + GZUNGETC_DEPTH_S <= ac_sp F - 336) by (clear - GZUD_LE ARS; unfold ARM_STACK_S in *; lia).
            assert (DHI : ac_sp F - 336 <= GzArmCallP.gzarm_sp F) by (unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia).
            eapply CT;
              [ split; [reflexivity| split; [rewrite unsigned_lit; [reflexivity| lia]| lia]]
              | apply PRE0; [ exact (proj1 GZUD_LE) | exact DLO | exact DHI | exact SPD16 | exact TKW | exact RAE | exact FRM
                            | exact LOC3X ]
              | exact HREP | exact GIH
              | exact (conj RH (conj RDW (conj MSGOK (conj RCP0
                                                          (conj (GzRepsCWQ.GZEA_inst _ _ _ _ GHI MR)
                                                                (conj (GzRepsCWQ.GZSZ0_inst _ _ _ _ GHI MR) BND))))))
              | exact (conj RDF3 (conj SW3 (errno_rng42 d3 (LR_ZTINV _ _ _ _ _ LR3)))) | exact I | intros ? [] ]. }
        cbv beta. intros [r1 g1] d4 st4 ms4 ((POST & ER1 & ZX & TK & SO & EZ4) & RF).
        destruct POST as (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & FR4 & fc4 & m4 & LBL4 & -> &
                          GPOST & LK4 & (GREP4 & GRH4 & GRW4 & GCP4) & GSZ4).
        cbn [fst snd] in ER1, ZX, TK, SO, EZ4, RF, GREP4, GRH4, GRW4, GCP4, GSZ4. subst ga1.
        cbv beta in RR1.
        pose proof (gzungetc_m_rc42 _ _ _ _ _ _ _ _ _ _ _ _ _ _ RR1) as RC1.
        assert (R1R : - 2 ^ 31 <= r1 < 2 ^ 31).
        { pose proof (Z.mod_pos_bound u 258 ltac:(lia)) as MB. unfold cz in RC1. clear - RC1 MB. lia. }
        pose proof (gz_call_post_nobuf42 _ _ _ _ _ _ _ _ _ _ _ _ _ GPOST) as GPOSTX.
        assert (NTB : 0 <= Z.of_nat (GzRunS.gz_ntick es1) <= 12) by (unfold GzRdDinvS.GZUNGETC_RUN_TICKS in NT1; lia).
        assert (TKE : d_alloc_n d4 = d_alloc_n d3 + Z.of_nat (GzRunS.gz_ntick es1)).
        { rewrite TK, TK1. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq; clear - WA3 AN3 RM2 NTB; lia. }
        assert (TKR : 0 <= d_alloc_n d4 < 2^31) by (rewrite TKE; clear - WA3 AN3 RM2 NTB; lia).
        assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d3) LBL3) pv g a -> in_block LBL3 a).
        { intros a [Ha|(b & k & _ & _ & Hk & Hr)].
          - destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                              (k & Hk & HA & Hn) & _).
            exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| clear - Ha HA Hn; lia].
          - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact Hr]. }
        pose proof (@GzArmCallPf.minv_of_gz_call_post rc hp F d3 d4 st st4 m3 m4 c3 LA3 LBL3 LBL4 _ (ac_sp F - 336) _
                      AOK ltac:(unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia) NL3 GPOSTX XIN ZX TKR SO)
          as (NL4 & PRA4 & MAG4 & FC4 & ND4 & IDS4).
         
        unfold ZArmsGen.hstore.
        apply PA_fr_lib.implMD_modify_bind. cbv beta.
        set (HE5 := {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n e |} : handle DslZlibS.zobj).
        set (d5 := sd_h d4 (set_nthN slot (d_h d4) HE5)).
        pose proof RF as (Fr & nb & INC & DB & DH4 & PERM4 & ND4' & NBF).
        pose proof GPOSTX as (DP4 & XP4 & NDB4 & IDB4).
        pose proof DP4 as (MI4 & STK4 & RAUX4 & RH4 & LBR4 & RP4 & SYS4 & ERR4 & SCH4 & KL4).
        assert (NB4 : List.NoDup (map blk_id LBL4)).
        { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH4) as NDA. rewrite !map_app in NDA.
          exact (NoDup_app_remove_l _ _ NDA). }
        destruct (ZliftSRefileP.refile_lbl d3 d4 Fr nb LBL3 LBL4 DB LBR3 LBR4 ND3 NDB4 NB4 LK4) as (NL & ELBL & LRNL).
        assert (SELF3 : GzStateP.blk_is (LibBlkMap.bmap (d_blocks d3) LBL3) (GzStateS.gz_self g) pv 248).
        { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            SB & _). exact SB. }
        destruct (@GzRefileMachS.refile_mach rc hp F d3 d4 st st4 m3 m4 c3 LA3 LBL3 LBL4 (ac_sp F - 336) fc4 slot g g1
                    GzRdDinvS.GZUNGETC_RUN_TICKS AOK ltac:(unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia) NL3 GPOSTX SL HPG3
                    SELF3 PBK3 ND3 LBR3 RF) as (M2 & M3).
         
        assert (GM1 : GzStateS.gz_mode g1 = GzStateS.gz_mode g) by (destruct GRH4 as (M1 & _); rewrite M1, MR; reflexivity).
        assert (HINV5 : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC
                          GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (d_blocks d5) LBL4) pv g1).
        { change (d_blocks d5) with (d_blocks d4).
          split; [exact GREP4|]. split.
          - intros _.
             
            pose proof (GzEAKeepLoad.gzungetc_m_ear GzStateS.GZ_READ StrError.strerror_m GzReadM.GZ_RD_FUEL
                          (ZHooksS.hooksS ZHooksD.G0) (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL cz g _ _ _
                          (fun _ => GzRepsCWQ.GZEA_inst _ _ _ _ GHI MR) RR1 (proj1 GRH4)) as EA1.
            cbn [snd] in EA1.
            split; [exact GRH4| exact (conj (proj1 (proj2 GRW4)) (conj (proj2 (proj2 GRW4)) (conj (proj1 GRW4)
                                         (conj GCP4 (conj GSZ4 EA1)))))].
          - intros MW. exfalso. rewrite GM1, MR in MW. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in MW. lia. }
        pose proof (f_equal d_t ZX) as DT4. pose proof (f_equal d_arena ZX) as DA4. pose proof (f_equal d_h ZX) as DHX.
        cbn in DT4, DA4, DHX.
         
        assert (ZT5 : ZtInvU.ztinv d5).
        { pose proof (LR_ZTINV _ _ _ _ _ LR3) as Z3.
           
          assert (ER4 : - 2 ^ 31 <= zt_errno (d_t d4) < 2 ^ 31).
          { rewrite EZ4. refine (GzRdErrno.gzungetc_errno ZHooksD.G0 _ _ _ cz g (ZHooksS.gs0 d3) _ gs1 _ RR1).
            exact (errno_rng42 d3 Z3). }
          pose proof (ztinv_t42 d3 (zt_sys (d_t d4)) (zt_errno (d_t d4)) Z3 ER4) as Z3t.
          apply (HStoreKitS.ztinv_refile37 _ d5 slot HE5 Z3t).
          - unfold d5. cbn [d_t sd_h sd_t]. exact DT4.
          - unfold d5. cbn [d_h sd_h sd_t]. rewrite DHX. reflexivity.
          - intros z ds H. discriminate H.
          - intros z st0 H. discriminate H.
          - intros g0 Hp. unfold HE5 in Hp |- *. cbn [h_p h_n] in Hp |- *. injection Hp as Eg0. subst g0.
            rewrite GM1.
            pose proof Z3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
            destruct (ZSM e g EIN HPG) as [[M N]|[M N]]; [left | right]; (split; [exact M | exact N]). }
         
        assert (LR5 : librep m4 d5 (pws c3) LA3 LBL4).
        { refine (LR_REFILE_GZ m3 m4 d3 d5 (pws c3) LA3 LBL3 LBL4 slot g g1 (zt_sys (d_t d4)) (zt_errno (d_t d4)) Fr nb NL
                    LR3 SL _ _ _ _ INC DB ELBL LRNL ND3 NDB4 _ ZT5 HINV5 M2 M3).
          - exact HPG3.
          - unfold d5. cbn [d_h sd_h]. rewrite DHX, EN. reflexivity.
          - unfold d5. cbn [d_t sd_h]. exact DT4.
          - unfold d5. cbn [d_arena sd_h]. exact DA4.
          - unfold d5. cbn [d_h d_blocks sd_h]. rewrite DHX.
            unfold ZliftSRefileP.gz_refile_h in PERM4. rewrite EN in PERM4. exact PERM4. }
         
        pose proof NL4 as (V4 & REL4 & WF4 & _).
        pose proof WF4 as WF40. destruct WF40 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL4 WH4 _ _ _ _].
        assert (EIN4 : In e (d_h d4)) by (rewrite DHX; exact EIN).
        assert (HSR4 : hs_rel hp (d_h d4) (mv_h c3)).
        { pose proof REL4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                              & _ & _ & H & _). exact H. }
        set (HS5 := set_nthN slot (d_h d4) HE5).
        assert (HSR5 : hs_rel hp HS5 (mv_h c3)).
        { unfold HS5. rewrite set_nthN_set_nth. apply (HStoreKitS.hs_rel_set_nth37 hp _ _ _ HE5 h_empty HSR4).
          intros [[k p] n] HR. rewrite <- nthN_nth, DHX, EN in HR. unfold HE5. cbn in HR |- *.
          destruct HR as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ4.
          split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; clear - PNZ4 Hp; lia|]. split; [exact Hp | exact Hn]. }
        assert (WF5 : vm_wf (sd_h d4 HS5)).
        { apply HStoreKitS.vm_wf_sd_h37; [exact WF4 | unfold HS5; rewrite length_set_nthN; exact WHL4 |].
          unfold HS5. rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact WH4 |].
          pose proof (proj1 (Forall_forall _ _) WH4 e EIN4) as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE5.
          cbn [h_kind h_n]. rewrite <- HK. split; [exact W1 | exact W2]. }
        

        assert (GR5 : forall i g0, (i < 16)%N -> h_p (nthN i HS5 h_empty) = Some (ZO_gz g0) ->
                        GzBoundS.gz_runU (d_steps (sd_h d4 HS5)) g0).
        { assert (ST5 : d_steps (sd_h d4 HS5) = d_steps d3).
          { cbn [d_steps sd_h]. pose proof (f_equal d_steps ZX) as SX. cbn in SX. clear - SX; lia. }
          rewrite ST5. unfold HS5. rewrite DHX.
          apply (runU_set42 (d_h d3) slot HE5 (d_steps d3) (minvc_runU42 _ _ _ _ _ _ _ MC3)).
          intros g0 Hp. unfold HE5 in Hp. cbn [h_p] in Hp. injection Hp as <-.
          destruct GRM as (GS1 & GSR).
          assert (HPGd : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite <- DH3; exact HPG3).
          destruct (GzRdStepPf.gzungetc_rstep g (ZHooksS.gs0 d3) cz GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) (r1, g1) gs1
                      (conj (conj RH MSGOK) (conj RDW (conj RCP0 (conj BND (conj SW3 RDF3))))) (le_n _) (le_n _) RR1)
            as (LW1 & SM1).
          pose proof (GzBoundS_proof.gz_runU_step (d_steps d - 1) g g1 ltac:(lia) (GSR slot g SL HPGd) LW1 SM1) as RU.
          rewrite (mf_steps _ _ _ MF3). replace (d_steps d) with (d_steps d - 1 + 1) by lia. exact RU. }
        pose proof (HStoreKitS.minvnl_hstore37 hp F d4 HS5 st4 m4 m4 c3 LA3 LBL4 _ [] AOK NL4 (munch_refl [] m4)
                      (wmono_refl psegsS m4) MI4 (Forall_nil _) (HStoreKitS.vm_rel_sd_h37 _ _ _ _ _ _ REL4 HSR5) WF5 GR5) as NL5.
        change (sd_h d4 HS5) with d5 in NL5.
        assert (MC5 : MemInvSc librep hp F d5 st4 m4 c3)
          by (apply MemInvSc_NL; exists LA3, LBL4; split; [exact NL5 | exact LR5]).
         
        rewrite (ret_pc_even S42_RET_UNG) by (unfold S42_RET_UNG; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
        pose proof (GzqRepCellsP.gzrep_bounds psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m4 _ pv g1 GREP4) as (_ & _ & GR4).
        destruct (GzqLocalsP.gzrep_gzerror_cells psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m4 _ pv g1 GREP4 P0) as (ma & GE).
        assert (LOC4 : rw_cells psegsS m4 (ac_sp F - 336) [CB 232 loc]).
        { apply (GzRepsCFrame.rw_cells_agree_pw m3 m4 _ _ LOC3). intros a Ha. cbn [cells_size csize] in Ha.
          apply MAG4; clear - Ha AL ALO ARS ATR AB47; lia. }
        destruct (GzqLocalsP.locals_split112 psegsS m4 (ac_sp F - 336) loc LOC4) as (l1 & w & l2 & LS4).
        pose proof (GzqLocalsP.locals_e_cell psegsS m4 (ac_sp F - 336) l1 w l2 LS4) as EC4.
        apply PA_fr_lib.implM_prefix'.
        eapply (s42_s3 _ _ (ac_sp F - 336) w m4 FR4 fc4); [exact EC4| exact MI4|].
        intros m5 CQ5 MU5 WM5 MI5.
         
        assert (PVR : pv + 248 <= ATOP /\ (pv + 248 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv)).
        { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            (k & Hk & HA & Hn) & _).
          pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KIN.
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3
                        ltac:(apply in_or_app; right; apply in_or_app; right; exact KIN)) as (_ & _ & _ & R4 & R5).
          clear - HA Hn R4 R5. lia. }
        assert (TRH5 : forall A cs, rw_cells psegsS m4 A cs -> A + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsS m5 A cs).
        { intros A cs RC HA1. eapply (rw_cells_transport psegsS); [exact RC| exact MU5| exact WM5|].
          cbn [disjoint_from]. split; [clear - HA1 AL ALO ARS; lia| exact I]. }
        assert (VALID1 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g1) = true) by (rewrite GM1; exact GMOK).
        destruct GE as (GE1 & GE2 & GE3 & GE4 & GE5 & GE6 & GE7 & GE8).
        unfold S_GQ_ERR.
        eapply (GZE _ pv (ac_sp F - 336 + 112) (GzStateS.gz_mode g1) (GzStateS.gz_err g1) ma m5 FR4 fc4).
        { exact MI5. }
        { right. split; [exact GE1|]. split; [exact GE2|]. split; [exact GE3|]. split; [exact GE4|]. split; [exact GE5|].
          split; [apply TRH5; [exact GE6| cbn [cells_size csize]; clear - PVR; lia]|].
          split; [apply TRH5; [exact GE7| cbn [cells_size csize]; clear - PVR; lia]|].
          apply TRH5; [exact GE8| cbn [cells_size csize]; clear - PVR; lia]. }
        { right. split; [clear - PVR AL ALO ARS ATR AB47; lia|]. split; [clear - PVR AL ALO ARS ATR AB47; lia|].
          split; [exists (Z_to_bv 64 0); exact CQ5|]. right. clear - PVR AL ALO ARS ATR AB47. lia. }
        { intros y11'' y12'' y13'' NS. exfalso. unfold GzqLeaf.gzerror_stores in NS.
          rewrite VALID1, (proj2 (Z.eqb_neq pv 0)), (proj2 (Z.eqb_neq (ac_sp F - 336 + 112) 0)) in NS
            by (clear - P0 AL ALO ARS ATR AB47; lia).
          discriminate. }
        intros m6 y11'' y12'' y13'' STO CQ6 MU6 WM6 MI6.
        rewrite (ret_pc_even S42_RET_ERR) by (unfold S42_RET_ERR; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
         
        assert (ER1' : - 2 ^ 31 <= GzStateS.gz_err g1 < 2 ^ 31) by (unfold GzStateS.gz_s32 in GE4; clear - GE4; lia).
        eapply (s42_s4 _ _ (ac_sp F - 336) (GzStateS.gz_err g1) m6 FR4 fc4); [exact ER1'| exact CQ6|].
        apply evt_done.
        change (s"gz_ungetc c=" ++ sdecZ cz ++ s" rc=" ++ sdecZ r1 ++ s" err=" ++ sdecZ (GzRdArmsS.gz_errS g1) ++ [10])
          with (ung_lineS cz r1 (GzStateS.gz_err g1)).
        pose proof (f_equal d_out_bytes ZX) as OBX. pose proof (f_equal d_pc ZX) as PCX. pose proof (f_equal d_fe ZX) as FEX.
        cbn in OBX, PCX, FEX.
        assert (OB5 : d_out_bytes d5 = d_out_bytes d)
          by (unfold d5; cbn [d_out_bytes sd_h]; rewrite OBX, E3OB; unfold d2; destruct d; reflexivity).
        assert (PC5 : d_pc d5 <= d_fe d5) by (unfold d5; cbn [d_pc d_fe sd_h]; rewrite PCX, FEX; exact PC3).
         
        pose proof NL4 as (_ & _ & _ & _ & _ & HP4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST4 & _).
        assert (MU46 : munch [(ac_sp F - 336 + 112, ac_sp F - 336 + 116)] m4 m6).
        { intros x Hx. rewrite (MU6 x).
          - apply MU5. exact Hx.
          - cbn [outside] in *. replace (ac_sp F - 336 + 112 + 4) with (ac_sp F - 336 + 116) by lia. exact Hx. }
        assert (WM46 : wmono psegsS m4 m6) by exact (wmono_trans psegsS m4 m5 m6 WM5 WM6).
        assert (ST6 : stk psegsS m6 (ac_lo F) (ac_sp F)).
        { apply (stk_store4_42 m4 m6 (ac_lo F) (ac_sp F) (ac_sp F - 336 + 112) (Z_to_bv 64 (GzStateS.gz_err g1)) ST4);
            [| exact WM46| exact CQ6| clear - AL ALO ARS; lia].
          replace (ac_sp F - 336 + 112 + 4) with (ac_sp F - 336 + 116) by lia. exact MU46. }
        assert (V6 : VAT psegsS m6 (ac_sp F + S_V_OFF) c3).
        { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V4| exact MU46| exact WM46|].
          cbn [disjoint_from]. unfold S_V_OFF. split; [lia| exact I]. }
        pose proof (HStoreKitS.vm_rel_sd_h37 _ _ _ _ _ _ REL4 HSR5) as REL5. change (sd_h d4 HS5) with d5 in REL5, WF5.
        assert (MC6 : MemInvSc librep hp F d5 st4 m6 c3).
        { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d5 d5 st4 m4 m6 _ c3 c3 AOK MC5 MU46 WM46); try reflexivity;
            try apply Z.le_refl.
          - unfold PA_fr_lib.wbelow. repeat constructor; cbn [fst snd]; unfold S_V_OFF; clear - AL ALO ARS ATR AB47; lia.
          - exact MI6.
          - exact ST6.
          - exact V6.
          - exact REL5.
          - exact WF5. }
        assert (CRR : - 2 ^ 31 <= cz < 2 ^ 31) by (clear - CR; lia).
        assert (FRM4 : frm0 fc4) by exact (proj1 XP4).
        assert (ND : S_VNOTE_DEPTH <= 65536) by (apply Z.leb_le; vm_compute; reflexivity).
        eapply implMD_bind.
        { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d5 st4 m6 c3 FMT_gz_ungetcS
                    (ung_lineS cz r1 (GzStateS.gz_err g1)) [PA_i cz; PA_i r1; PA_i (GzStateS.gz_err g1)] S_FMT_GZ_UNGETC [] []).
          - exact AOK.
          - exact MC6.
          - apply rw_cells_nilG; clear - AL ALO ARS ATR AB47; lia.
          - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
          - exact SPD16.
          - unfold S_DS_FRAME; lia.
          - clear - ND ARS AL ALO; lia.
          - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nilG;
            clear - AL ALO ARS ATR AB47; lia.
          - vm_compute; reflexivity.
          - cbn [Pf_iface.args_static Pf_iface.arg_static app].
            split; [split; [exact CRR| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                            change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]|].
            split; [split; [exact R1R| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                            change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]|].
            split; [split; [exact ER1'| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                            change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]| exact I].
          - apply line_gz_ungetcS; [exact CRR| exact R1R| exact ER1'].
          - vm_compute; reflexivity.
          - apply ung_lineS_len.
          - apply ung_lineS_bytes.
          - change (zlength (@nil word)) with 0. unfold S_V_OFF. lia.
          - rewrite OB5. clear - RM3. lia.
          - exact FRM4. }
        cbv beta. intros [] d7 st7 ms7 PO7.
        destruct PO7 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR7 & fc7 & m7 & -> & FRM7 & Ed7
                         & MC7 & FC7 & PR7 & MU7 & WM7).
        cbn [snd] in Ed7, MC7. subst d7.
        apply implMD_ret.
        rewrite (ret_pc_even S42_RET_NOTE) by (unfold S42_RET_NOTE; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
        apply (s42_s5 _ r1 m7 FR7 fc7); [exact R1R|].
        apply evt_done.
        pose proof (ung_lineS_len cz r1 (GzStateS.gz_err g1)) as LL.
         
        assert (SV4 : rw_cells psegsS m4 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
        { apply (GzRepsCFrame.rw_cells_agree_pw m3 m4 _ _ SV3). intros a Ha. rewrite cells_size_map_C8G, LSV in Ha.
          apply MAG4; unfold S_DS_SAVES_OFF in Ha |- *; clear - Ha AL ALO ARS ATR AB47; lia. }
        assert (SV6 : rw_cells psegsS m6 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
        { eapply (rw_cells_transport psegsS); [exact SV4| exact MU46| exact WM46|].
          cbn [disjoint_from]. unfold S_DS_SAVES_OFF. split; [lia| exact I]. }
        assert (LOC6 : exists loc', rw_cells psegsS m6 (ac_sp F - 336) [CB 232 loc']).
        { pose proof (GzqRepCellsP.rw_cells_slice psegsS m4 _ _ 0 1 LS4) as P1. cbn in P1. rewrite Z.add_0_r in P1.
          pose proof (GzqRepCellsP.rw_cells_slice psegsS m4 _ _ 2 1 LS4) as P3. cbn in P3.
          assert (P1' : rw_cells psegsS m6 (ac_sp F - 336) [CB 112 l1]).
          { eapply (rw_cells_transport psegsS); [exact P1| exact MU46| exact WM46|]. cbn [disjoint_from]. split; [cbn; lia| exact I]. }
          assert (P3' : rw_cells psegsS m6 (ac_sp F - 336 + 116) [CB 116 l2]).
          { eapply (rw_cells_transport psegsS); [exact P3| exact MU46| exact WM46|]. cbn [disjoint_from]. split; [lia| exact I]. }
          assert (J : rw_cells psegsS m6 (ac_sp F - 336) [CB 112 l1; C4 (Z_to_bv 64 (GzStateS.gz_err g1)); CB 116 l2]).
          { apply (GzqLocalsP.rw_cells_app2 psegsS m6 _ [CB 112 l1] [C4 (Z_to_bv 64 (GzStateS.gz_err g1)); CB 116 l2]); [exact P1'|].
            replace (ac_sp F - 336 + Z.of_nat (cells_size [CB 112 l1])) with (ac_sp F - 336 + 112) by reflexivity.
            apply (GzqLocalsP.rw_cells_app2 psegsS m6 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g1))] [CB 116 l2]); [exact CQ6|].
            replace (ac_sp F - 336 + 112 + Z.of_nat (cells_size [C4 (Z_to_bv 64 (GzStateS.gz_err g1))])) with (ac_sp F - 336 + 116)
              by (cbn; lia).
            exact P3'. }
          exact (GzqLocalsP.locals_merge112 psegsS m6 _ _ _ _ J). }
        destruct LOC6 as (loc6 & LOC6).
        assert (SV7 : rw_cells psegsS m7 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
        { eapply (rw_cells_presSG F (winVS F)); [exact SV6| exact PR7| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
          intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *. clear - Hq X; lia. }
        assert (LOC7 : rw_cells psegsS m7 (ac_sp F - 336) [CB 232 loc6]).
        { eapply (rw_cells_presSG F (winVS F)); [exact LOC6| exact PR7| unfold S_DS_FRAME; lia|].
          intros q Hq X. cbn in Hq. unfold winVS, S_V_OFF in *. clear - Hq X; lia. }
         
        assert (PR46 : presS F (winArmS F) m4 m6).
        { apply (presS_of_munch_out42 F _ _ m4 m6 MU46 WM46). intros a Ha HC.
          unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
          - cbn [outside]. split; [| exact I]. intros X. apply H2. right. unfold winDS, S_DS_SAVES_OFF, S_DS_FRAME. lia.
          - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
            cbn [outside]. split; [clear - R1 R4 R5 Hr AL ALO ARS; lia| exact I].
          - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1. split; [clear - H1 AL ALO ARS ATR AB47; lia| exact I]. }
        assert (PRA7 : presS F (winArmS F) m m7).
        { eapply PA_fr_lib.presS_trans; [exact PRA3|]. eapply PA_fr_lib.presS_trans; [exact PRA4|].
          eapply PA_fr_lib.presS_trans; [exact PR46|]. eapply presS_monoG; [exact PR7| intros q X; left; exact X]. }
         
        assert (MF5 : mf 12 d d5).
        { change 12 with (0 + 12). eapply mf_trans; [exact MF3| | lia| lia].
          apply mf_zexit_h42; [exact ZX| rewrite TKE; clear - NTB; lia| lia| exact PC3]. }
        assert (MF7 : mf (12 + 1) d (PA_model.vnote_d true (ung_lineS cz r1 (GzStateS.gz_err g1)) d5)).
        { eapply mf_trans; [exact MF5| apply PA_model.vnote_d_mf; [lia| exact PC5]| lia| lia]. }
        unfold arm_postS.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM7|]. split; [destruct (r1 <? 0); unfold DSL_LIBERR, DSL_OK; lia|].
        split; [eexists; exact MC7|].
        split; [exact SV7|]. split; [exact LOC7|]. split; [exact PRA7|].
        eapply mf_arm_frame; [exact MF7| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

  Lemma arm42_nonread_br :
    forall (F :
        actxS)
      (d :
        dstate bptr zt zobj)
      (st :
        PState)
      (t0 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t1 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t2 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a4 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a7 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s3 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s4 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s5 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s6 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s7 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s8 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s9 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s10 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s11 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t3 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t4 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t5 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t6 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (sv :
        list (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
      (loc :
        list (bv (Npos (xO (xO (xO xH))))))
      (FR :
        bvmap (Npos (xI (xO xH))) (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
      (fc :
        bv (Npos (xO (xO (xO (xO (xO xH)))))))
      (m :
        forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH))))))
      (AOK :
        @sactx_ok rc F)
      (c :
        vmc)
      (NB0 :
        @eq Z (@d_nbits bptr zt zobj d) Z0)
      (LSV :
        @eq nat (@Datatypes.length (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) sv) (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))
      (FRM :
        frm0 fc)
      (FSZ :
        forall _ : N.le (Npos (xO (xO (xI (xI xH))))) (Npos (xO (xI (xO (xI (xO xH)))))), and (Z.le (SysState.sysm_file_size (zt_sys (@d_t bptr zt zobj d))) SysState.FILE_MAX) (SysAbsentOk.sys_absent_ok (zt_sys (@d_t bptr zt zobj d))))
      (A16 :
        @eq Z (Z.modulo (ac_sp F) (Zpos (xO (xO (xO (xO xH)))))) Z0)
      (ALO :
        Z.le (@ATOP rc) (ac_lo F))
      (ARS :
        Z.le (Z.add (ac_lo F) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))) (Z.sub (ac_sp F) (Zpos (xO (xO (xO (xO (xI (xO (xI (xO xH)))))))))))
      (ATR :
        Z.le (Z.add (ac_sp F) (Zpos (xO (xO (xO (xO (xI (xO (xI (xI (xO (xO xH)))))))))))) (ac_ab F))
      (AB47 :
        Z.le (ac_ab F) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xO xH))))))))
      (PKC :
        @eq Z (pk_cfg (ac_k F)) (ac_cfg F))
      (AL :
        Z.le RunConst.ATOP_MIN (@ATOP rc))
      (RM1 :
        Z.le (@d_pc bptr zt zobj d) (@d_fe bptr zt zobj d))
      (RM2 :
        Z.lt (Z.add (@d_alloc_n bptr zt zobj d) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH)))))))
      (RM3 :
        Z.lt (Z.add (@d_out_bytes bptr zt zobj d) (Z.mul (Zpos (xI (xI (xI (xI (xO (xI (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO xH))))))))) (Z.pow (Zpos (xO xH)) (Zpos (xO (xI (xI (xI (xI xH))))))))
      (FS42 :
        Z.le (SysState.sysm_file_size (zt_sys (@d_t bptr zt zobj d))) SysState.FILE_MAX)
      (SPD16 :
        @eq Z (Z.modulo (Z.sub (ac_sp F) (Zpos (xO (xO (xO (xO (xI (xO (xI (xO xH)))))))))) (Zpos (xO (xO (xO (xO xH)))))) Z0)
      (slot :
        N)
      (e :
        handle zobj)
      (y15 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (y16 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (m2 :
        forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH))))))
      (d2 :
        dstate bptr zt zobj :=
        @sd_pc bptr zt zobj d (hget0_siteS.hget0_pcS d))
      (c2 :
        vmc :=
        set_pc c (hget0_siteS.hget0_pcS d))
      (pv :
        Z :=
        hget0_siteS.hget0_a0S c (@Some (prod N (handle zobj)) (@pair N (handle zobj) slot e)))
      (A0R :
        and (Z.le Z0 pv) (Z.lt pv (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH))))))))))
      (SL :
        N.lt slot (Npos (xO (xO (xO (xO xH))))))
      (EE :
        @eq (handle zobj) e (@nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj)))
      (HK :
        @eq Z (@h_kind zobj e) K_GZ)
      (HPN :
        not (@eq (option zobj) (@h_p zobj e) (@None zobj)))
      (P0 :
        Z.lt Z0 pv)
      (PCB :
        and (Z.le (@d_pc bptr zt zobj d) (hget0_siteS.hget0_pcS d)) (Z.le (hget0_siteS.hget0_pcS d) (@d_fe bptr zt zobj d)))
      (DH2 :
        @eq (list (handle zobj)) (@d_h bptr zt zobj d2) (@d_h bptr zt zobj d))
      (PC2 :
        Z.le (@d_pc bptr zt zobj d2) (@d_fe bptr zt zobj d2))
      (BRK2 :
        not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried))
      (P :
        list (bv (Npos (xO (xO (xO xH))))) :=
        to_bytes (@d_prog bptr zt zobj d2))
      (IB12 :
        Z.le (blk_addr (ac_buf F)) (ac_cfg F))
      (IB22 :
        Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d2))) (ac_pay F))
      (IB32 :
        Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d2))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F))))
      (PPOS2 :
        Z.lt Z0 (ac_pay F))
      (PTOP2 :
        Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d2))) (@ATOP rc))
      (b0 :
        N)
      (d3 :
        dstate bptr zt zobj)
      (EBD :
        @eq (prod N (dstate bptr zt zobj)) (A26D.boundedD (Npos (xI (xO (xO (xO (xO (xO (xO (xO xH))))))))) d2) (@pair N (dstate bptr zt zobj) b0 d3))
      (BB :
        @eq Z (Z.of_N b0) (PA_stageS.bounded_val c2 P (Z.of_N (Npos (xI (xO (xO (xO (xO (xO (xO (xO xH))))))))))))
      (z13 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (z14 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (m3 :
        forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH))))))
      (c3 :
        vmc :=
        set_pc c2 (@snd Z Z (P_u16_u64.u16_fun (mv_frame_end c2) P (mv_pc c2))))
      (PLE :
        Z.le (mv_pc c2) (mv_frame_end c2))
      (u :
        Z :=
        @fst Z Z (P_u16_u64.u16_fun (mv_frame_end c2) P (mv_pc c2)))
      (UB :
        and (Z.le Z0 u) (Z.lt u (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))
      (B0E :
        @eq Z (Z.of_N b0) (Z.modulo u (Zpos (xO (xI (xO (xO (xO (xO (xO (xO xH)))))))))))
      (E3P :
        @eq (list Z) (@d_prog bptr zt zobj d3) (@d_prog bptr zt zobj d2))
      (E3C :
        @eq (list Z) (@d_cfg bptr zt zobj d3) (@d_cfg bptr zt zobj d2))
      (E3F :
        @eq Z (@d_fe bptr zt zobj d3) (@d_fe bptr zt zobj d2))
      (E3H :
        @eq (list (handle zobj)) (@d_h bptr zt zobj d3) (@d_h bptr zt zobj d2))
      (E3T :
        @eq zt (@d_t bptr zt zobj d3) (@d_t bptr zt zobj d2))
      (E3A :
        @eq (list (prod bptr Z)) (@d_arena bptr zt zobj d3) (@d_arena bptr zt zobj d2))
      (E3B :
        @eq (list (prod N (prod bptr Z))) (@d_blocks bptr zt zobj d3) (@d_blocks bptr zt zobj d2))
      (E3S :
        @eq Z (@d_sched32 bptr zt zobj d3) (@d_sched32 bptr zt zobj d2))
      (E3N :
        @eq Z (@d_alloc_n bptr zt zobj d3) (@d_alloc_n bptr zt zobj d2))
      (E3OB :
        @eq Z (@d_out_bytes bptr zt zobj d3) (@d_out_bytes bptr zt zobj d2))
      (E3OW :
        @eq Z (@d_out_written bptr zt zobj d3) (@d_out_written bptr zt zobj d2))
      (E3DG :
        @eq Z (@d_digest bptr zt zobj d3) (@d_digest bptr zt zobj d2))
      (E3TE :
        @eq bool (@d_terse bptr zt zobj d3) (@d_terse bptr zt zobj d2))
      (MC3 :
        @MemInvSc rc librep hp F d3 st m3 c3)
      (MF3 :
        mf Z0 d d3)
      (PC3 :
        Z.le (@d_pc bptr zt zobj d3) (@d_fe bptr zt zobj d3))
      (SV3 :
        rw_cells psegsS m3 (Z.add (Z.sub (ac_sp F) (Zpos (xO (xO (xO (xO (xI (xO (xI (xO xH)))))))))) S_DS_SAVES_OFF) (@map (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) cell C8 sv))
      (LOC3 :
        rw_cells psegsS m3 (Z.sub (ac_sp F) (Zpos (xO (xO (xO (xO (xI (xO (xI (xO xH)))))))))) (@cons cell (CB (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) loc) (@nil cell)))
      (PRA3 :
        presS F (winArmS F) m m3)
      (LA3 :
        list block)
      (LBL3 :
        list block)
      (NL3 :
        @MemInvScNL rc hp F d3 st m3 c3 LA3 LBL3 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (zt_errno (@d_t bptr zt zobj d3))))
      (LR3 :
        librep m3 d3 (pws c3) LA3 LBL3)
      (HP3 :
        @RHEAP rc st (@app block (ac_lb F) (@app block LA3 LBL3)) m3)
      (BRK3 :
        not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried))
      (IB13 :
        Z.le (blk_addr (ac_buf F)) (ac_cfg F))
      (IB23 :
        Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d3))) (ac_pay F))
      (IB33 :
        Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d3))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F))))
      (WHL3 :
        @eq nat (@Datatypes.length (handle zobj) (@d_h bptr zt zobj d3)) (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))
      (KE :
        forall (e : handle zobj) (_ : @In (handle zobj) e (@d_h bptr zt zobj d3)), and (iff (@eq Z (@h_kind zobj e) K_DEF) (@ex zstrm (fun z : zstrm => @ex deflate_state (fun ds : deflate_state => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_def z ds)))))) (and (iff (@eq Z (@h_kind zobj e) K_INF) (@ex zstrm (fun z : zstrm => @ex inflate_state (fun st : inflate_state => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_inf z st)))))) (and (forall _ : @eq Z (@h_kind zobj e) Z0, @eq (option zobj) (@h_p zobj e) (@None zobj)) (and (@ex Z (fun pv : Z => and (hp (@h_p zobj e) pv) (and (Z.le Z0 pv) (Z.lt pv (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))))) (and (iff (@eq Z (@h_kind zobj e) K_RAW) (@ex (list Z) (fun bs : list Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_raw bs))))) (and (iff (@eq Z (@h_kind zobj e) K_ZBUF) (@ex (list Z) (fun bs : list Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_zbuf bs))))) (and (iff (@eq Z (@h_kind zobj e) K_GZ) (@ex GzStateS.gzst (fun g : GzStateS.gzst => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g))))) (iff (@eq Z (@h_kind zobj e) K_FD) (@ex Z (fun fd : Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_fd fd))))))))))))
      (KG :
        forall (i : N) (g : GzStateS.gzst) (_ : N.lt i (Npos (xO (xO (xO (xO xH)))))) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d3) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m3 (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL3) (@nthN Z i (pws c3) Z0) g)
      (DH3 :
        @eq (list (handle zobj)) (@d_h bptr zt zobj d3) (@d_h bptr zt zobj d))
      (DT3 :
        @eq zt (@d_t bptr zt zobj d3) (@d_t bptr zt zobj d))
      (EN :
        @eq (handle zobj) (@nthN (handle zobj) slot (@d_h bptr zt zobj d3) (@h_empty zobj)) e)
      (EIN :
        @In (handle zobj) e (@d_h bptr zt zobj d3))
      (KGZ :
        iff (@eq Z (@h_kind zobj e) K_GZ) (@ex GzStateS.gzst (fun g : GzStateS.gzst => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g)))))
      (g :
        GzStateS.gzst)
      (HPG :
        @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g)))
      (HPG3 :
        @eq (option zobj) (@h_p zobj (@nthN (handle zobj) slot (@d_h bptr zt zobj d3) (@h_empty zobj))) (@Some zobj (ZO_gz g)))
      (cz :
        Z :=
        Z.sub (Z.modulo u (Zpos (xO (xI (xO (xO (xO (xO (xO (xO xH)))))))))) (Zpos xH))
      (CR :
        and (Z.le (Zneg (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))) cz) (Z.lt cz (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))))
      (PNZ :
        not (@eq Z pv Z0))
      (HREP :
        GzStateP.gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL3) pv g)
      (HHI :
        forall _ : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_READ, GzRepsC.gz_rhinvC m3 (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL3) pv g)
      (HIH :
        forall _ : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_WRITE, and (@eq Z (GzStateS.gz_have g) Z0) (GzRepsC.gz_whinvC m3 (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL3) pv g))
      (PBK3 :
        @Permutation N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d3)) (Spec.DslSpec.LibInvD.slots_blks (@d_h bptr zt zobj d3)))
      (LBR3 :
        LibBlkMap.lbl_rel (@d_blocks bptr zt zobj d3) LBL3)
      (DI3 :
        dinv d3)
      (ND3 :
        @List.NoDup N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d3)))
      (GIH :
        GzStateP.gz_in_heap (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL3) g (@app block (@app block (ac_lb F) LA3) LBL3))
      (SW3 :
        SysState.sys_wf (zt_sys (@d_t bptr zt zobj d3)))
      (LOC3X :
        GzLocaleP.LOCALE_OK psegsS m3 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) RATP))
      (RAE :
        @eq Z (Z.modulo (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) S42_RET_UNG)) (Zpos (xO xH))) Z0)
      (WA3 :
        and (Z.le Z0 (@d_alloc_n bptr zt zobj d3)) (Z.lt (@d_alloc_n bptr zt zobj d3) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH))))))))
      (AN3 :
        @eq Z (@d_alloc_n bptr zt zobj d3) (@d_alloc_n bptr zt zobj d))
      (j :
        Z)
      (RUN :
        @GzRunFacts.gz_runL (prod Z GzStateS.gzst) GzRdDinvS.GZUNGETC_RUN_TICKS j ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (fun G : Type => @GzReadFuel.rd_look StrError.strerror_m G) (fun G : Type => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G) ZHooksS.zgS hk (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL cz g) (GzStateS.gz_blks g) (fun (r : prod Z GzStateS.gzst) (kept : list N) => @Permutation N (GzStateS.gz_blks (@snd Z GzStateS.gzst r)) kept))
      (ga1 :
        prod Z GzStateS.gzst)
      (gs1 :
        ZHooksS.zgS)
      (es1 :
        list ZHooksD.zev)
      (RR1 :
        @eq (Prog.M (prod (prod Z GzStateS.gzst) ZHooksS.zgS)) (@GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (fun G : Type => @GzReadFuel.rd_look StrError.strerror_m G) (fun G : Type => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G) ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL cz g (@ZHooksS.gs0 bptr d3)) (@Prog.MRet (prod (prod Z GzStateS.gzst) ZHooksS.zgS) (@pair (prod Z GzStateS.gzst) ZHooksS.zgS ga1 gs1)))
      (LG1 :
        @eq (list ZHooksD.zev) (ZHooksS.gs_log gs1) (@app ZHooksD.zev (@rev ZHooksD.zev es1) (ZHooksS.gs_log (@ZHooksS.gs0 bptr d3))))
      (SC1 :
        @eq Z (ZHooksS.gs_sched32 gs1) (ZHooksS.gs_sched32 (@ZHooksS.gs0 bptr d3)))
      (CF1 :
        @eq (list Z) (ZHooksS.gs_cfg gs1) (ZHooksS.gs_cfg (@ZHooksS.gs0 bptr d3)))
      (TK1 :
        @eq Z (ZHooksS.gs_tick gs1) (GzRunFacts.gz_tick_end (ZHooksS.gs_tick (@ZHooksS.gs0 bptr d3)) es1))
      (NT1 :
        Z.le (Z.of_nat (GzRunS.gz_ntick es1)) GzRdDinvS.GZUNGETC_RUN_TICKS)
      (PK1 :
        Z.le (GzRunS.gz_peak Z0 es1) j)
      (GMOK :
        @eq bool (GzqLeaf.gz_mode_ok (GzStateS.gz_mode g)) true)
      (MNR :
        not (@eq Z (GzStateS.gz_mode g) GzStateS.GZ_READ)),
    @implM PState psegsS (prod Z (dstate bptr zt zobj)) (@bindD PState bptr zt zobj (prod Z GzStateS.gzst) Z (@ZHooksS.zliftS PState bptr raw_malloc raw_free (prod Z GzStateS.gzst) ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (fun G : Type => @GzReadFuel.rd_look StrError.strerror_m G) (fun G : Type => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G) ZHooksS.zgS hk (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL cz g)) (fun res : prod Z GzStateS.gzst => match res return MD PState bptr zt zobj Z with
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            | @pair _ _ r g' => @bindD PState bptr zt zobj unit Z (@ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g') (@h_n zobj e)) (fun _ : unit => @bindD PState bptr zt zobj unit Z (@znote PState bptr ps_so set_so_ps (@app Z (s (String (Ascii.Ascii true true true false false true true false) (String (Ascii.Ascii false true false true true true true false) (String (Ascii.Ascii true true true true true false true false) (String (Ascii.Ascii true false true false true true true false) (String (Ascii.Ascii false true true true false true true false) (String (Ascii.Ascii true true true false false true true false) (String (Ascii.Ascii true false true false false true true false) (String (Ascii.Ascii false false true false true true true false) (String (Ascii.Ascii true true false false false true true false) (String (Ascii.Ascii false false false false false true false false) (String (Ascii.Ascii true true false false false true true false) (String (Ascii.Ascii true false true true true true false false) EmptyString))))))))))))) (@app Z (sdecZ cz) (@app Z (s (String (Ascii.Ascii false false false false false true false false) (String (Ascii.Ascii false true false false true true true false) (String (Ascii.Ascii true true false false false true true false) (String (Ascii.Ascii true false true true true true false false) EmptyString))))) (@app Z (sdecZ r) (@app Z (s (String (Ascii.Ascii false false false false false true false false) (String (Ascii.Ascii true false true false false true true false) (String (Ascii.Ascii false true false false true true true false) (String (Ascii.Ascii false true false false true true true false) (String (Ascii.Ascii true false true true true true false false) EmptyString)))))) (@app Z (sdecZ (GzRdArmsS.gz_errS g')) (@cons Z (Zpos (xO (xI (xO xH)))) (@nil Z))))))))) (fun _ : unit => @ret PState bptr zt zobj Z match Z.ltb r Z0 return Z with
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            | true => DSL_LIBERR
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            | false => DSL_OK
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            end))
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            end) d3) st (@arm_postS rc librep hp F (Npos (xO (xI (xO (xI (xO xH)))))) d m sv (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (ac_gp F)) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) RATP)) (MS (mkR (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) S42_RET_UNG) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.sub (ac_sp F) (Zpos (xO (xO (xO (xO (xI (xO (xI (xO xH))))))))))) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (ac_gp F)) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) RATP) t0 t1 t2 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.add (ac_sp F) S_V_OFF)) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) cz) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) cz) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) pv) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Zpos (xI (xI (xI (xI (xI (xI (xI (xI (xI (xI (xI (xI (xI (xI (xI xH))))))))))))))))) z13 z14 y15 y16 a7 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) S_GQ_UNG) fc (@None (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))) m3 (seg_rom psegsS)).
  Proof.
    intros F d st t0 t1 t2 a4 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c NB0 LSV FRM FSZ A16 ALO ARS ATR AB47 PKC AL RM1 RM2 RM3 FS42 SPD16 slot e y15 y16 m2 d2 c2 pv A0R SL EE HK HPN P0 PCB DH2 PC2 BRK2 P IB12 IB22 IB32 PPOS2 PTOP2 b0 d3 EBD BB z13 z14 m3 c3 PLE u UB B0E E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE MC3 MF3 PC3 SV3 LOC3 PRA3 LA3 LBL3 NL3 LR3 HP3 BRK3 IB13 IB23 IB33 WHL3 KE KG DH3 DT3 EN EIN KGZ g HPG HPG3 cz CR PNZ HREP HHI HIH PBK3 LBR3 DI3 ND3 GIH SW3 LOC3X RAE WA3 AN3 j RUN ga1 gs1 es1 RR1 LG1 SC1 CF1 TK1 NT1 PK1 GMOK MNR.
    unfold RunConst.ATOP_MIN in AL.
        assert (MNRb : (GzStateS.gz_mode g =? GzStateS.GZ_READ) = false) by (apply Z.eqb_neq; exact MNR).
        assert (RNR : ga1 = (-1, g) /\ gs1 = ZHooksS.gs0 d3).
        { cbv beta in RR1. unfold GzRdOpsM.gzungetc_m in RR1. rewrite MNRb in RR1. cbn [negb] in RR1.
          unfold ZIface.sret in RR1. injection RR1 as E1 E2. split; symmetry; assumption. }
        destruct RNR as [-> ->].
        pose proof (GZUNR pv g cz CR) as CTN.
        unfold GzRdOpsP.rdo_contractX in CTN.
        assert (RMT0 : d_alloc_n d3 + 0 < 2^31) by (clear - WA3 AN3 RM2; lia).
        pose proof (@GzArmCallP.minv_gz_call_pre_room rc librep hp F d3 st m3 c3 LA3 LBL3 (ac_sp F - 336)
                      GZUNGETC_DEPTH_S 0 (Z_to_bv 64 S42_RET_UNG) fc AOK NL3 LR3 LR_BLKS DI3 RMT0) as PRE0.
        assert (DLO : ac_lo F + GZUNGETC_DEPTH_S <= ac_sp F - 336) by (clear - GZUD_LE ARS; unfold ARM_STACK_S in *; lia).
        assert (DHI : ac_sp F - 336 <= GzArmCallP.gzarm_sp F) by (unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia).
        assert (TK0 : 0 <= 0 <= ARM_TICKS_MAX) by (unfold ARM_TICKS_MAX; lia).
        eapply implMD_bind.
        { eapply (ZliftSRefileP.zliftS_refile raw_malloc raw_free psegsS _ ZHooksD.G0 _ snd
                    (fun r kept => Permutation (GzStateS.gz_blks (snd r)) kept) GzRdDinvS.GZUNGETC_RUN_TICKS j d3 slot g st).
          - exact RUN.
          - intros a kept PK. exact PK.
          - exact SW3.
          - exact HPG3.
          - exact PBK3.
          - exact ND3.
          - pose proof (di_ids _ DI3) as [X _]. exact X.
          - lia.
          - unfold GzRdDinvS.GZUNGETC_RUN_TICKS. lia.
          - eapply (ZliftSExitErrnoP.zliftS_exit_implM_errno psegsS _ ZHooksD.G0 _ d3 (-1, g) (ZHooksS.gs0 d3) st); [exact RR1|].
            eapply (zliftS_exit_nolog42 psegsS ZHooksD.G0 _ d3 (-1, g) (ZHooksS.gs0 d3) st); [exact RR1| reflexivity|].
            match goal with |- implM _ (ZHooksS.zliftS _ _ _ ?M _) _ _ _ =>
              rewrite (zliftS_ext42 ZHooksD.G0 M (fun hk => GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h)
                         (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m 0) hk 0 0 cz g) d3)
            end.
            2: { cbv beta. unfold GzRdOpsM.gzungetc_m. rewrite MNRb. reflexivity. }
            eapply CTN;
              [ split; [reflexivity| rewrite unsigned_lit; [reflexivity| lia]]
              | apply PRE0; [ exact (proj1 GZUD_LE) | exact DLO | exact DHI | exact SPD16 | exact TK0 | exact RAE | exact FRM
                            | exact LOC3X ]
              | exact HREP | exact GIH | exact MNR | exact I | intros ? [] ]. }
        cbv beta. intros [r1 g1] d4 st4 ms4 (((POST & DB0) & ER1 & ZX & TK & SO & EZ4) & RF).
        destruct POST as (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & FR4 & fc4 & m4 & LBL4 & -> &
                          GPOST & ELB4 & EQR & EQG & GREP4 & WK4).
        cbn [fst snd] in ER1, ZX, TK, SO, EZ4, RF, DB0, EQR, EQG, GREP4, WK4.
        injection ER1 as ER1a ER1b.
        rewrite <- ER1b in GREP4.
        assert (R1R : - 2 ^ 31 <= r1 < 2 ^ 31) by (rewrite ER1a; lia).
        pose proof (gz_call_post_nobuf42 _ _ _ _ _ _ _ _ _ _ _ _ _ GPOST) as GPOSTX.
        assert (NTB : 0 <= 0 <= 12) by lia.
        assert (TKE : d_alloc_n d4 = d_alloc_n d3 + 0) by (rewrite TK; cbn [ZHooksS.gs_tick ZHooksS.gs0]; lia).
        assert (TKR : 0 <= d_alloc_n d4 < 2^31) by (rewrite TKE; clear - WA3 AN3 RM2; lia).
        assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d3) LBL3) pv g a -> in_block LBL3 a).
        { intros a [Ha|(b & k & _ & _ & Hk & Hr)].
          - destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                              (k & Hk & HA & Hn) & _).
            exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| clear - Ha HA Hn; lia].
          - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact Hr]. }
        pose proof (@GzArmCallPf.minv_of_gz_call_post rc hp F d3 d4 st st4 m3 m4 c3 LA3 LBL3 LBL4 _ (ac_sp F - 336) _
                      AOK ltac:(unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia) NL3 GPOSTX XIN ZX TKR SO)
          as (NL4 & PRA4 & MAG4 & FC4 & ND4 & IDS4).
         
        unfold ZArmsGen.hstore.
        apply PA_fr_lib.implMD_modify_bind. cbv beta.
        set (HE5 := {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n e |} : handle DslZlibS.zobj).
        set (d5 := sd_h d4 (set_nthN slot (d_h d4) HE5)).
        pose proof RF as (Fr & nb & INC & DB & DH4 & PERM4 & ND4' & NBF).
        pose proof GPOSTX as (DP4 & XP4 & NDB4 & IDB4).
        pose proof DP4 as (MI4 & STK4 & RAUX4 & RH4 & LBR4 & RP4 & SYS4 & ERR4 & SCH4 & KL4).
        assert (SELF3 : GzStateP.blk_is (LibBlkMap.bmap (d_blocks d3) LBL3) (GzStateS.gz_self g) pv 248).
        { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            SB & _). exact SB. }
        destruct (@GzRefileMachS.refile_mach rc hp F d3 d4 st st4 m3 m4 c3 LA3 LBL3 LBL4 (ac_sp F - 336) fc4 slot g g1
                    GzRdDinvS.GZUNGETC_RUN_TICKS AOK ltac:(unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia) NL3 GPOSTX SL HPG3
                    SELF3 PBK3 ND3 LBR3 RF) as (M2 & M3).
        

        assert (GM1 : GzStateS.gz_mode g1 = GzStateS.gz_mode g) by (rewrite ER1b; reflexivity).
        assert (MW : GzStateS.gz_mode g = GzStateS.GZ_WRITE).
        { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            _ & _ & _ & _ & _ & _ & _ & _ & _ & GM & _).
          destruct GM as [GR|GW]; [exfalso; exact (MNR GR)| exact GW]. }
        assert (HINV5 : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC
                          GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (d_blocks d5) LBL4) pv g1).
        { change (d_blocks d5) with (d_blocks d4). rewrite ER1b.
          split; [rewrite <- ER1b; exact GREP4|]. split.
          - intros MR'. exfalso. exact (MNR MR').
          - intros _. destruct (HIH MW) as (HV0 & WH3). split; [exact HV0| exact (WK4 WH3)]. }
        pose proof (f_equal d_t ZX) as DT4. pose proof (f_equal d_arena ZX) as DA4. pose proof (f_equal d_h ZX) as DHX.
        cbn in DT4, DA4, DHX.
        assert (ZT5 : ZtInvU.ztinv d5).
        { pose proof (LR_ZTINV _ _ _ _ _ LR3) as Z3.
           
          assert (ER4 : - 2 ^ 31 <= zt_errno (d_t d4) < 2 ^ 31) by (rewrite EZ4; exact (errno_rng42 d3 Z3)).
          pose proof (ztinv_t42 d3 (zt_sys (d_t d4)) (zt_errno (d_t d4)) Z3 ER4) as Z3t.
          apply (HStoreKitS.ztinv_refile37 _ d5 slot HE5 Z3t).
          - unfold d5. cbn [d_t sd_h sd_t]. exact DT4.
          - unfold d5. cbn [d_h sd_h sd_t]. rewrite DHX. reflexivity.
          - intros z ds H. discriminate H.
          - intros z st0 H. discriminate H.
          - intros g0 Hp. unfold HE5 in Hp |- *. cbn [h_p h_n] in Hp |- *. injection Hp as Eg0. subst g0.
            rewrite GM1.
            pose proof Z3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
            destruct (ZSM e g EIN HPG) as [[M N]|[M N]]; [left | right]; (split; [exact M | exact N]). }
         
        assert (LR5 : librep m4 d5 (pws c3) LA3 LBL4).
        { refine (LR_REFILE_GZ m3 m4 d3 d5 (pws c3) LA3 LBL3 LBL4 slot g g1 (zt_sys (d_t d4)) (zt_errno (d_t d4)) [] [] []
                    LR3 SL _ _ _ _ _ _ _ _ ND3 NDB4 _ ZT5 HINV5 M2 M3).
          - exact HPG3.
          - unfold d5. cbn [d_h sd_h]. rewrite DHX, EN. reflexivity.
          - unfold d5. cbn [d_t sd_h]. exact DT4.
          - unfold d5. cbn [d_arena sd_h]. exact DA4.
          - intros ? [].
          - unfold d5. cbn [d_blocks sd_h app]. rewrite DB0. reflexivity.
          - rewrite ELB4. reflexivity.
          - first [exact I | constructor | reflexivity].
          - unfold d5. cbn [d_h d_blocks sd_h]. rewrite DHX.
            unfold ZliftSRefileP.gz_refile_h in PERM4. rewrite EN in PERM4. exact PERM4. }
         
        pose proof NL4 as (V4 & REL4 & WF4 & _).
        pose proof WF4 as WF40. destruct WF40 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL4 WH4 _ _ _ _].
        assert (EIN4 : In e (d_h d4)) by (rewrite DHX; exact EIN).
        assert (HSR4 : hs_rel hp (d_h d4) (mv_h c3)).
        { pose proof REL4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                              & _ & _ & H & _). exact H. }
        set (HS5 := set_nthN slot (d_h d4) HE5).
        assert (HSR5 : hs_rel hp HS5 (mv_h c3)).
        { unfold HS5. rewrite set_nthN_set_nth. apply (HStoreKitS.hs_rel_set_nth37 hp _ _ _ HE5 h_empty HSR4).
          intros [[k p] n] HR. rewrite <- nthN_nth, DHX, EN in HR. unfold HE5. cbn in HR |- *.
          destruct HR as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ4.
          split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; clear - PNZ4 Hp; lia|]. split; [exact Hp | exact Hn]. }
        assert (WF5 : vm_wf (sd_h d4 HS5)).
        { apply HStoreKitS.vm_wf_sd_h37; [exact WF4 | unfold HS5; rewrite length_set_nthN; exact WHL4 |].
          unfold HS5. rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact WH4 |].
          pose proof (proj1 (Forall_forall _ _) WH4 e EIN4) as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE5.
          cbn [h_kind h_n]. rewrite <- HK. split; [exact W1 | exact W2]. }
         
        assert (GR5 : forall i g0, (i < 16)%N -> h_p (nthN i HS5 h_empty) = Some (ZO_gz g0) ->
                        GzBoundS.gz_runU (d_steps (sd_h d4 HS5)) g0).
        { assert (ST5 : d_steps (sd_h d4 HS5) = d_steps d3).
          { cbn [d_steps sd_h]. pose proof (f_equal d_steps ZX) as SX. cbn in SX. clear - SX; lia. }
          rewrite ST5. unfold HS5. rewrite DHX.
          apply (runU_set42 (d_h d3) slot HE5 (d_steps d3) (minvc_runU42 _ _ _ _ _ _ _ MC3)).
          intros g0 Hp. unfold HE5 in Hp. cbn [h_p] in Hp. injection Hp as <-.
          assert (G1G : g1 = g) by (first [exact ER1b | exact (eq_sym ER1b)]).
          rewrite G1G. exact (minvc_runU42 _ _ _ _ _ _ _ MC3 slot g SL HPG3). }
        pose proof (HStoreKitS.minvnl_hstore37 hp F d4 HS5 st4 m4 m4 c3 LA3 LBL4 _ [] AOK NL4 (munch_refl [] m4)
                      (wmono_refl psegsS m4) MI4 (Forall_nil _) (HStoreKitS.vm_rel_sd_h37 _ _ _ _ _ _ REL4 HSR5) WF5 GR5) as NL5.
        change (sd_h d4 HS5) with d5 in NL5.
        assert (MC5 : MemInvSc librep hp F d5 st4 m4 c3)
          by (apply MemInvSc_NL; exists LA3, LBL4; split; [exact NL5 | exact LR5]).
         
        rewrite (ret_pc_even S42_RET_UNG) by (unfold S42_RET_UNG; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
        pose proof (GzqRepCellsP.gzrep_bounds psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m4 _ pv g1 GREP4) as (_ & _ & GR4).
        destruct (GzqLocalsP.gzrep_gzerror_cells psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m4 _ pv g1 GREP4 P0) as (ma & GE).
        assert (LOC4 : rw_cells psegsS m4 (ac_sp F - 336) [CB 232 loc]).
        { apply (GzRepsCFrame.rw_cells_agree_pw m3 m4 _ _ LOC3). intros a Ha. cbn [cells_size csize] in Ha.
          apply MAG4; clear - Ha AL ALO ARS ATR AB47; lia. }
        destruct (GzqLocalsP.locals_split112 psegsS m4 (ac_sp F - 336) loc LOC4) as (l1 & w & l2 & LS4).
        pose proof (GzqLocalsP.locals_e_cell psegsS m4 (ac_sp F - 336) l1 w l2 LS4) as EC4.
        apply PA_fr_lib.implM_prefix'.
        eapply (s42_s3 _ _ (ac_sp F - 336) w m4 FR4 fc4); [exact EC4| exact MI4|].
        intros m5 CQ5 MU5 WM5 MI5.
         
        assert (PVR : pv + 248 <= ATOP /\ (pv + 248 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv)).
        { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            (k & Hk & HA & Hn) & _).
          pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KIN.
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3
                        ltac:(apply in_or_app; right; apply in_or_app; right; exact KIN)) as (_ & _ & _ & R4 & R5).
          clear - HA Hn R4 R5. lia. }
        assert (TRH5 : forall A cs, rw_cells psegsS m4 A cs -> A + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsS m5 A cs).
        { intros A cs RC HA1. eapply (rw_cells_transport psegsS); [exact RC| exact MU5| exact WM5|].
          cbn [disjoint_from]. split; [clear - HA1 AL ALO ARS; lia| exact I]. }
        assert (VALID1 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g1) = true) by (rewrite GM1; exact GMOK).
        destruct GE as (GE1 & GE2 & GE3 & GE4 & GE5 & GE6 & GE7 & GE8).
        unfold S_GQ_ERR.
        eapply (GZE _ pv (ac_sp F - 336 + 112) (GzStateS.gz_mode g1) (GzStateS.gz_err g1) ma m5 FR4 fc4).
        { exact MI5. }
        { right. split; [exact GE1|]. split; [exact GE2|]. split; [exact GE3|]. split; [exact GE4|]. split; [exact GE5|].
          split; [apply TRH5; [exact GE6| cbn [cells_size csize]; clear - PVR; lia]|].
          split; [apply TRH5; [exact GE7| cbn [cells_size csize]; clear - PVR; lia]|].
          apply TRH5; [exact GE8| cbn [cells_size csize]; clear - PVR; lia]. }
        { right. split; [clear - PVR AL ALO ARS ATR AB47; lia|]. split; [clear - PVR AL ALO ARS ATR AB47; lia|].
          split; [exists (Z_to_bv 64 0); exact CQ5|]. right. clear - PVR AL ALO ARS ATR AB47. lia. }
        { intros y11'' y12'' y13'' NS. exfalso. unfold GzqLeaf.gzerror_stores in NS.
          rewrite VALID1, (proj2 (Z.eqb_neq pv 0)), (proj2 (Z.eqb_neq (ac_sp F - 336 + 112) 0)) in NS
            by (clear - P0 AL ALO ARS ATR AB47; lia).
          discriminate. }
        intros m6 y11'' y12'' y13'' STO CQ6 MU6 WM6 MI6.
        rewrite (ret_pc_even S42_RET_ERR) by (unfold S42_RET_ERR; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
         
        assert (ER1' : - 2 ^ 31 <= GzStateS.gz_err g1 < 2 ^ 31) by (unfold GzStateS.gz_s32 in GE4; clear - GE4; lia).
        eapply (s42_s4 _ _ (ac_sp F - 336) (GzStateS.gz_err g1) m6 FR4 fc4); [exact ER1'| exact CQ6|].
        apply evt_done.
        change (s"gz_ungetc c=" ++ sdecZ cz ++ s" rc=" ++ sdecZ r1 ++ s" err=" ++ sdecZ (GzRdArmsS.gz_errS g1) ++ [10])
          with (ung_lineS cz r1 (GzStateS.gz_err g1)).
        pose proof (f_equal d_out_bytes ZX) as OBX. pose proof (f_equal d_pc ZX) as PCX. pose proof (f_equal d_fe ZX) as FEX.
        cbn in OBX, PCX, FEX.
        assert (OB5 : d_out_bytes d5 = d_out_bytes d)
          by (unfold d5; cbn [d_out_bytes sd_h]; rewrite OBX, E3OB; unfold d2; destruct d; reflexivity).
        assert (PC5 : d_pc d5 <= d_fe d5) by (unfold d5; cbn [d_pc d_fe sd_h]; rewrite PCX, FEX; exact PC3).
         
        pose proof NL4 as (_ & _ & _ & _ & _ & HP4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST4 & _).
        assert (MU46 : munch [(ac_sp F - 336 + 112, ac_sp F - 336 + 116)] m4 m6).
        { intros x Hx. rewrite (MU6 x).
          - apply MU5. exact Hx.
          - cbn [outside] in *. replace (ac_sp F - 336 + 112 + 4) with (ac_sp F - 336 + 116) by lia. exact Hx. }
        assert (WM46 : wmono psegsS m4 m6) by exact (wmono_trans psegsS m4 m5 m6 WM5 WM6).
        assert (ST6 : stk psegsS m6 (ac_lo F) (ac_sp F)).
        { apply (stk_store4_42 m4 m6 (ac_lo F) (ac_sp F) (ac_sp F - 336 + 112) (Z_to_bv 64 (GzStateS.gz_err g1)) ST4);
            [| exact WM46| exact CQ6| clear - AL ALO ARS; lia].
          replace (ac_sp F - 336 + 112 + 4) with (ac_sp F - 336 + 116) by lia. exact MU46. }
        assert (V6 : VAT psegsS m6 (ac_sp F + S_V_OFF) c3).
        { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V4| exact MU46| exact WM46|].
          cbn [disjoint_from]. unfold S_V_OFF. split; [lia| exact I]. }
        pose proof (HStoreKitS.vm_rel_sd_h37 _ _ _ _ _ _ REL4 HSR5) as REL5. change (sd_h d4 HS5) with d5 in REL5, WF5.
        assert (MC6 : MemInvSc librep hp F d5 st4 m6 c3).
        { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d5 d5 st4 m4 m6 _ c3 c3 AOK MC5 MU46 WM46); try reflexivity;
            try apply Z.le_refl.
          - unfold PA_fr_lib.wbelow. repeat constructor; cbn [fst snd]; unfold S_V_OFF; clear - AL ALO ARS ATR AB47; lia.
          - exact MI6.
          - exact ST6.
          - exact V6.
          - exact REL5.
          - exact WF5. }
        assert (CRR : - 2 ^ 31 <= cz < 2 ^ 31) by (clear - CR; lia).
        assert (FRM4 : frm0 fc4) by exact (proj1 XP4).
        assert (ND : S_VNOTE_DEPTH <= 65536) by (apply Z.leb_le; vm_compute; reflexivity).
        eapply implMD_bind.
        { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d5 st4 m6 c3 FMT_gz_ungetcS
                    (ung_lineS cz r1 (GzStateS.gz_err g1)) [PA_i cz; PA_i r1; PA_i (GzStateS.gz_err g1)] S_FMT_GZ_UNGETC [] []).
          - exact AOK.
          - exact MC6.
          - apply rw_cells_nilG; clear - AL ALO ARS ATR AB47; lia.
          - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
          - exact SPD16.
          - unfold S_DS_FRAME; lia.
          - clear - ND ARS AL ALO; lia.
          - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nilG;
            clear - AL ALO ARS ATR AB47; lia.
          - vm_compute; reflexivity.
          - cbn [Pf_iface.args_static Pf_iface.arg_static app].
            split; [split; [exact CRR| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                            change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]|].
            split; [split; [exact R1R| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                            change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]|].
            split; [split; [exact ER1'| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                            change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]| exact I].
          - apply line_gz_ungetcS; [exact CRR| exact R1R| exact ER1'].
          - vm_compute; reflexivity.
          - apply ung_lineS_len.
          - apply ung_lineS_bytes.
          - change (zlength (@nil word)) with 0. unfold S_V_OFF. lia.
          - rewrite OB5. clear - RM3. lia.
          - exact FRM4. }
        cbv beta. intros [] d7 st7 ms7 PO7.
        destruct PO7 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR7 & fc7 & m7 & -> & FRM7 & Ed7
                         & MC7 & FC7 & PR7 & MU7 & WM7).
        cbn [snd] in Ed7, MC7. subst d7.
        apply implMD_ret.
        rewrite (ret_pc_even S42_RET_NOTE) by (unfold S42_RET_NOTE; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
        apply (s42_s5 _ r1 m7 FR7 fc7); [exact R1R|].
        apply evt_done.
        pose proof (ung_lineS_len cz r1 (GzStateS.gz_err g1)) as LL.
         
        assert (SV4 : rw_cells psegsS m4 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
        { apply (GzRepsCFrame.rw_cells_agree_pw m3 m4 _ _ SV3). intros a Ha. rewrite cells_size_map_C8G, LSV in Ha.
          apply MAG4; unfold S_DS_SAVES_OFF in Ha |- *; clear - Ha AL ALO ARS ATR AB47; lia. }
        assert (SV6 : rw_cells psegsS m6 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
        { eapply (rw_cells_transport psegsS); [exact SV4| exact MU46| exact WM46|].
          cbn [disjoint_from]. unfold S_DS_SAVES_OFF. split; [lia| exact I]. }
        assert (LOC6 : exists loc', rw_cells psegsS m6 (ac_sp F - 336) [CB 232 loc']).
        { pose proof (GzqRepCellsP.rw_cells_slice psegsS m4 _ _ 0 1 LS4) as P1. cbn in P1. rewrite Z.add_0_r in P1.
          pose proof (GzqRepCellsP.rw_cells_slice psegsS m4 _ _ 2 1 LS4) as P3. cbn in P3.
          assert (P1' : rw_cells psegsS m6 (ac_sp F - 336) [CB 112 l1]).
          { eapply (rw_cells_transport psegsS); [exact P1| exact MU46| exact WM46|]. cbn [disjoint_from]. split; [cbn; lia| exact I]. }
          assert (P3' : rw_cells psegsS m6 (ac_sp F - 336 + 116) [CB 116 l2]).
          { eapply (rw_cells_transport psegsS); [exact P3| exact MU46| exact WM46|]. cbn [disjoint_from]. split; [lia| exact I]. }
          assert (J : rw_cells psegsS m6 (ac_sp F - 336) [CB 112 l1; C4 (Z_to_bv 64 (GzStateS.gz_err g1)); CB 116 l2]).
          { apply (GzqLocalsP.rw_cells_app2 psegsS m6 _ [CB 112 l1] [C4 (Z_to_bv 64 (GzStateS.gz_err g1)); CB 116 l2]); [exact P1'|].
            replace (ac_sp F - 336 + Z.of_nat (cells_size [CB 112 l1])) with (ac_sp F - 336 + 112) by reflexivity.
            apply (GzqLocalsP.rw_cells_app2 psegsS m6 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g1))] [CB 116 l2]); [exact CQ6|].
            replace (ac_sp F - 336 + 112 + Z.of_nat (cells_size [C4 (Z_to_bv 64 (GzStateS.gz_err g1))])) with (ac_sp F - 336 + 116)
              by (cbn; lia).
            exact P3'. }
          exact (GzqLocalsP.locals_merge112 psegsS m6 _ _ _ _ J). }
        destruct LOC6 as (loc6 & LOC6).
        assert (SV7 : rw_cells psegsS m7 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
        { eapply (rw_cells_presSG F (winVS F)); [exact SV6| exact PR7| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
          intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *. clear - Hq X; lia. }
        assert (LOC7 : rw_cells psegsS m7 (ac_sp F - 336) [CB 232 loc6]).
        { eapply (rw_cells_presSG F (winVS F)); [exact LOC6| exact PR7| unfold S_DS_FRAME; lia|].
          intros q Hq X. cbn in Hq. unfold winVS, S_V_OFF in *. clear - Hq X; lia. }
         
        assert (PR46 : presS F (winArmS F) m4 m6).
        { apply (presS_of_munch_out42 F _ _ m4 m6 MU46 WM46). intros a Ha HC.
          unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
          - cbn [outside]. split; [| exact I]. intros X. apply H2. right. unfold winDS, S_DS_SAVES_OFF, S_DS_FRAME. lia.
          - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
            cbn [outside]. split; [clear - R1 R4 R5 Hr AL ALO ARS; lia| exact I].
          - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1. split; [clear - H1 AL ALO ARS ATR AB47; lia| exact I]. }
        assert (PRA7 : presS F (winArmS F) m m7).
        { eapply PA_fr_lib.presS_trans; [exact PRA3|]. eapply PA_fr_lib.presS_trans; [exact PRA4|].
          eapply PA_fr_lib.presS_trans; [exact PR46|]. eapply presS_monoG; [exact PR7| intros q X; left; exact X]. }
         
        assert (MF5 : mf 12 d d5).
        { change 12 with (0 + 12). eapply mf_trans; [exact MF3| | lia| lia].
          apply mf_zexit_h42; [exact ZX| rewrite TKE; clear - NTB; lia| lia| exact PC3]. }
        assert (MF7 : mf (12 + 1) d (PA_model.vnote_d true (ung_lineS cz r1 (GzStateS.gz_err g1)) d5)).
        { eapply mf_trans; [exact MF5| apply PA_model.vnote_d_mf; [lia| exact PC5]| lia| lia]. }
        unfold arm_postS.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM7|]. split; [destruct (r1 <? 0); unfold DSL_LIBERR, DSL_OK; lia|].
        split; [eexists; exact MC7|].
        split; [exact SV7|]. split; [exact LOC7|]. split; [exact PRA7|].
        eapply mf_arm_frame; [exact MF7| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

  Theorem arm42_x : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 42%N.
  Proof.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GRM EXK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((42 =? 27)%N) with false. change ((28 <=? 42)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    pose proof (FSZ ltac:(lia)) as (FS42 & SAO42).
    rewrite (proj2 (Z.ltb_ge _ _) FS42).
    rewrite Z42S. unfold GzRdArmsS.op_gz_ungetc.
    rewrite <- S42_ENTRY_arm. unfold wz in *.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
     
    apply PA_fr_lib.implM_prefix'. apply s42_s0. apply evt_done.
    eapply implMD_bind.
    { eapply (hget0_siteS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM
                LR_KINDS LR_HP_NZ F d st m c K_GZ);
        first [ exact AOK| exact MC| (cbn; tauto)
              | (match goal with |- ?G => idtac "S42_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y13 & y14 & y15 & y16 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2.
    rewrite (ret_pc_even S42_RET_HGET) by (unfold S42_RET_HGET; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
    unfold wz in *.
    assert (PCB : d_pc d <= hget0_siteS.hget0_pcS d <= d_fe d).
    { unfold hget0_siteS.hget0_pcS. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    set (d2 := sd_pc d (hget0_siteS.hget0_pcS d)) in *.
    set (c2 := set_pc c (hget0_siteS.hget0_pcS d)) in *.
    set (pv := hget0_siteS.hget0_a0S c w) in *.
    assert (DH2 : d_h d2 = d_h d) by (unfold d2; destruct d; reflexivity).
    assert (PC2 : d_pc d2 <= d_fe d2) by (unfold d2; destruct d; cbn in *; lia).
    assert (MF2 : mf 0 d d2) by (apply mf_sd_pcG; exact PCB).
     
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & BRK2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22
                       & IB32 & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2).
    pose proof (PA_lib.u8_pre_ofA hp F d2 st m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    eapply (PA_lib.implMD_run_bind (DslPrimD.dsl_bounded Lz 257) (A26D.boundedD 257));
      [intros st0; apply A26D.dsl_bounded_run|].
    pose proof (PA_stageS.bounded_sim hp (ac_pay F) (ac_cfg F) 257 d2 c2 REL2 WF2) as (BB & REL3 & WF3 & K23).
    pose proof (PA_stageS.boundedD_prstep 257 d2) as PS3.
    destruct (A26D.boundedD 257 d2) as [b0 d3] eqn:EBD. cbn [fst snd] in BB, REL3, WF3, K23, PS3 |- *.
    set (P := to_bytes (d_prog d2)) in *.
    assert (PB2 : u8ro psegsS m2 (mv_prog c2) P) by (pose proof REL2 as (E21 & _); rewrite E21; unfold u8ro; exact PAY2).
    apply PA_fr_lib.implM_prefix'.
    eapply (s42_s1 _ pv m2 FR fc).
    eapply evt_cut; [eapply (P_u16_u64.P_dsl_u16_spec (ac_sp F + S_V_OFF) c2 P);
                     [exact V2| exact PB2| exact MEMI2| apply opnd_pre_of_u8_42; exact PRE2]|].
    intros ms3 (z11 & z12 & z13 & z14 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3).
    rewrite (ret_pc_even S42_RET_U16) by (unfold S42_RET_U16; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
    pose proof PRE2 as (PW & _ & _ & _ & _ & PLE & _ & _ & _).
    pose proof (P_u16_u64.u16_bounds (mv_frame_end c2) P (mv_pc c2) PLE) as [UB _].
    set (u := fst (P_u16_u64.u16_fun (mv_frame_end c2) P (mv_pc c2))) in *.
    assert (B0E : Z.of_N b0 = u mod 258).
    { rewrite BB. unfold PA_stageS.bounded_val, PA_stageS.cap_clamp, PA_stageS.DSL_BUF_MAX. reflexivity. }
    set (c3 := set_pc c2 (snd (P_u16_u64.u16_fun (mv_frame_end c2) P (mv_pc c2)))) in *.
    pose proof K23 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
    assert (MC3 : MemInvSc librep hp F d3 st m3 c3).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d3 st m2 m3 [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] c2 c3);
        first [ exact AOK | exact MC2 | exact MU3 | exact WM3 | exact MI3 | exact V3 | exact REL3 | exact WF3 | reflexivity
              | exact E3A | exact E3H | exact E3T | exact E3B | exact E3P | exact E3C | exact E3S | exact E3N
              | (rewrite (mf_steps _ _ _ (PA_model.prstep_mf _ _ PS3 PC2)); apply Z.le_refl)
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold S_V_OFF in *; lia)
              | (eapply (stk_transport_disjoint psegsS); [exact ST2 | exact MU3 | exact WM3 |];
                 eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
                 [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia | unfold S_V_OFF; lia])
              | (match goal with |- ?G => idtac "S42_MC3_LEFT" G end; fail 1) ]. }
    pose proof (PA_model.prstep_mf _ _ PS3 PC2) as MF23.
    assert (MF3 : mf 0 d d3) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF2| exact MF23| lia| lia]).
    pose proof (PA_model.mf_pcfe _ _ _ MF3) as PC3.
     
    assert (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsS); [exact SV| exact MU2| exact WM2|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| rewrite cells_size_map_C8G, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; lia]. }
    assert (LOC2 : rw_cells psegsS m2 (ac_sp F - 336) [CB 232 loc]).
    { eapply (rw_cells_transport psegsS); [exact LOC| exact MU2| exact WM2|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| cbn; unfold S_V_OFF; lia]. }
    assert (SV3 : rw_cells psegsS m3 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsS); [exact SV2| exact MU3| exact WM3|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| rewrite cells_size_map_C8G, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; lia]. }
    assert (LOC3 : rw_cells psegsS m3 (ac_sp F - 336) [CB 232 loc]).
    { eapply (rw_cells_transport psegsS); [exact LOC2| exact MU3| exact WM3|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| cbn; unfold S_V_OFF; lia]. }
    assert (PRA3 : presS F (winArmS F) m m3).
    { eapply PA_fr_lib.presS_trans; [eapply presS_monoG; [exact PR2| intros q X; left; exact X]|].
      eapply presS_monoG; [| intros q X; left; exact X].
      intros q Hq HC. split; [| intros X; apply WM3; exact X].
      apply MU3. rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I].
      unfold pclientS, winVS, S_V_OFF in *.
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - intros X. apply H2. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        unfold PRELRO_LO, GLOBALS_TOP in *. lia.
      - unfold PRELRO_LO, GLOBALS_TOP in *. lia. }
     
    destruct w as [[slot e]|].
    -  
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0).
      destruct (proj1 (MemInvSc_NL librep hp F d3 st m3 c3) MC3) as (LA3 & LBL3 & NL3 & LR3).
      pose proof NL3 as (V3' & REL3' & WF3' & CH3 & SCR3 & HP3 & BRK3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                         & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3).
      pose proof WF3 as WF30. destruct WF30 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL3 _ _ _ _ _].
      destruct (LR_KINDS m3 d3 (pws c3) LA3 LBL3 LR3) as (KE & KG & _).
      assert (DH3 : d_h d3 = d_h d) by (rewrite E3H; exact DH2).
      assert (DT3 : d_t d3 = d_t d) by (rewrite E3T; unfold d2; destruct d; reflexivity).
      assert (EN : nthN slot (d_h d3) h_empty = e) by (rewrite DH3; symmetry; exact EE).
      assert (EIN : In e (d_h d3)) by (rewrite <- EN, nthN_nth; apply nth_In; rewrite WHL3; lia).
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      assert (HPG3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite EN; exact HPG).
      pose proof (KG slot g SL HPG3) as GHI.
      change (nthN slot (pws c3) 0) with pv in GHI.
       
      cbn [GzRdArmsS.gz_of]. rewrite HPG. cbv zeta iota. rewrite B0E.
      set (cz := u mod 258 - 1) in *.
      assert (CR : -2147483648 <= cz < 2147483648) by (unfold cz; pose proof (Z.mod_pos_bound u 258 ltac:(lia)); lia).
       
      eapply (s42_s2 _ pv u m3 FR fc); [lia| exact UB| intros PZ; exfalso; lia |].
      intros PNZ. fold cz. apply evt_done.
       
      pose proof GHI as (HREP & HHI & HIH).
      pose proof (LR_BLKS m3 _ (pws c3) LA3 LBL3 LR3) as (PBK3 & LBR3).
      assert (DI2 : dinv d2) by (unfold d2; destruct d; destruct DI; constructor; cbn in *; assumption).
      pose proof (PA_model.prstep_dinv _ _ PS3 PC2 DI2) as DI3.
      assert (ND3 : List.NoDup (map fst (d_blocks d3))) by (pose proof (di_ids _ DI3) as [_ X]; exact X).
      assert (NB3 : List.NoDup (map blk_id LBL3)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as NDA. rewrite !map_app in NDA.
        exact (NoDup_app_remove_l _ _ (NoDup_app_remove_l _ _ NDA)). }
      pose proof (GzInHeapS.gz_in_heap_slotS d3 (ac_lb F ++ LA3) LBL3 slot g HPG3 ND3 PBK3 LBR3 NB3) as GIH.
      assert (GND : List.NoDup (GzStateS.gz_blks g)) by (destruct GIH as [X _]; exact (proj1 (stdpp.base.NoDup_ListNoDup _) X)).
      assert (SW3 : SysState.sys_wf (zt_sys (d_t d3))) by exact (SysCellsP.sys_cells_wf _ _ _ _ SYS3).
      assert (LOC3X : GzLocaleP.LOCALE_OK psegsS m3 (Z_to_bv 64 RATP)).
      { assert (EXK2 : ExitKitP.exit_kitP m2).
        { eapply ExitKitP.exit_kitP_munch; [exact MU2| exact WM2| | exact EXK].
          intros a Ha. destruct (ExitKitP.exit_kit_cells_imgP a Ha) as (H1 & _).
          cbn [outside]. unfold S_V_OFF, ATOP_MIN in *. split; [lia| exact I]. }
        assert (EXK3 : ExitKitP.exit_kitP m3).
        { eapply ExitKitP.exit_kitP_munch; [exact MU3| exact WM3| | exact EXK2].
          intros a Ha. destruct (ExitKitP.exit_kit_cells_imgP a Ha) as (H1 & _).
          cbn [outside]. unfold S_V_OFF, ATOP_MIN in *. split; [lia| exact I]. }
        exact (proj2 (proj2 EXK3)). }
      assert (RAE : bv_unsigned (Z_to_bv 64 S42_RET_UNG) mod 2 = 0) by (unfold S42_RET_UNG; vm_compute; reflexivity).
      pose proof (vw_alloc_n _ WF3) as WA3.
      assert (AN3 : d_alloc_n d3 = d_alloc_n d) by (rewrite E3N; unfold d2; destruct d; reflexivity).
      assert (ENT : GzRdDinvS.rd_entry g).
      { split; [exact (GZOK _ _ _ _ GHI GND)|]. intros MR.
        destruct (HHI MR) as (_ & RWQ & RUI0 & RWB0 & _). exact (conj RWQ (conj RUI0 RWB0)). }    
      destruct (GzRdRunWC.gzungetc_runK g cz ENT) as [j RUN].
      destruct (RUN (ZHooksS.gs0 d3) SW3) as (ga1 & gs1 & es1 & RR1 & LG1 & SC1 & CF1 & EV1 & TK1 & NT1 & RQ1 & PK1 & SW1 & REL1).
      assert (GMOK : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g) = true).
      { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          _ & _ & _ & _ & _ & _ & _ & _ & _ & GM & _).
        destruct GM as [E|E]; rewrite E; reflexivity. }
      destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_READ) as [MR|MNR].
      +  
        exact (arm42_read_br F d st t0 t1 t2 a4 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c DI NB0 LSV FRM FSZ GRM A16 ALO ARS ATR AB47 PKC AL RM1 RM2 RM3 FS42 SAO42 SPD16 slot e y15 y16 m2 A0R SL EE HK HPN P0 PCB DH2 PC2 BRK2 IB12 IB22 IB32 PPOS2 PTOP2 b0 d3 EBD BB z13 z14 m3 PLE UB B0E E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE MC3 MF3 PC3 SV3 LOC3 PRA3 LA3 LBL3 NL3 LR3 HP3 BRK3 IB13 IB23 IB33 WHL3 KE KG DH3 DT3 EN EIN KGZ g HPG HPG3 GHI CR PNZ HREP HHI HIH PBK3 LBR3 DI3 ND3 GIH SW3 LOC3X RAE WA3 AN3 j RUN ga1 gs1 es1 RR1 LG1 SC1 CF1 TK1 NT1 PK1 GMOK MR).
      +  
        exact (arm42_nonread_br F d st t0 t1 t2 a4 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c NB0 LSV FRM FSZ A16 ALO ARS ATR AB47 PKC AL RM1 RM2 RM3 FS42 SPD16 slot e y15 y16 m2 A0R SL EE HK HPN P0 PCB DH2 PC2 BRK2 IB12 IB22 IB32 PPOS2 PTOP2 b0 d3 EBD BB z13 z14 m3 PLE UB B0E E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE MC3 MF3 PC3 SV3 LOC3 PRA3 LA3 LBL3 NL3 LR3 HP3 BRK3 IB13 IB23 IB33 WHL3 KE KG DH3 DT3 EN EIN KGZ g HPG HPG3 CR PNZ HREP HHI HIH PBK3 LBR3 DI3 ND3 GIH SW3 LOC3X RAE WA3 AN3 j RUN ga1 gs1 es1 RR1 LG1 SC1 CF1 TK1 NT1 PK1 GMOK MNR).
    -  
      cbn [GzRdArmsS.gz_of]. cbv zeta iota.
      eapply (s42_s2 _ 0 u m3 FR fc); [lia| exact UB| |intros X; exfalso; apply X; reflexivity].
      intros _. apply evt_done. apply implMD_ret. apply evt_done.
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM|]. split; [unfold DSL_SKIP; lia|]. split; [exists c3; exact MC3|].
      split; [exact SV3|]. split; [exact LOC3|]. split; [exact PRA3|].
      eapply mf_arm_frame; [exact MF3| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

   
  Theorem S_A42_proof : S_A42.S_A42_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold S_A42.S_A42_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 42%N
             arm42_x BK42S BKK42S).
  Qed.
End Arm42S.
