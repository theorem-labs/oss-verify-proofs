(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS GzqS GzqLeaf SysState ZHooksS LibBlkMap.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseHinvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzArmRdF2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzErrorS GzReadM GzReadFuel GzReadRun GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS GzRdSFuel GzGetsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdDinvS GzGetsDinv43S GzGetsArmS GzGetsRunSF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBytesS GzBoundS GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model PA_lib PA_stageS P_u16_u64 P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzqStmtPS SysCellsP GzLocaleP GzRepsC ZliftSExitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzInHeapS ExitKitP ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsCWQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require HStoreKitS GzqRepCellsP GzqLocalsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From Stdlib Require Import Permutation.
From stdpp Require base.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzqArmLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hget0_siteS report_siteGPS strlen_spec_r2 strlen_spec_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require gzgets_siteP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_TAIL_REPORT S_TAIL_REPORT_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_Agzq_walk S_Agzq_walk2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A43_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A43.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma zliftS_exitK43 : forall (segs : list Segment) {A} (garb : Z -> Z -> Z)
    (M : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (d0 : DS) (s0 : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  implM segs (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb M d0) s0 Q ms ->
  implM segs (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb M d0) s0
    (fun r s' ms' => Q r s' ms' /\
       forall a g, M (ZHooksS.hooksS garb) (ZHooksS.gs0 d0) = Prog.MRet (a, g) ->
         fst r = a /\ ZliftSExitP.zexit_shape d0 (snd r) /\ d_alloc_n (snd r) = ZHooksS.gs_tick g) ms.
Proof.
  intros segs A garb M d0 s0 Q ms H.
  destruct (M (ZHooksS.hooksS garb) (ZHooksS.gs0 d0)) eqn:E.
  all: try (eapply implM_mono; [exact H|]; intros r s' ms' HQ; split; [exact HQ|];
            intros a g E'; try rewrite E in E'; discriminate E').
  match type of E with _ = Prog.MRet ?p => destruct p as [a g] end.
  eapply implM_mono; [exact (ZliftSExitP.zliftS_exit_implM segs A garb M d0 a g s0 Q ms E H)|].
  intros r s' ms' (HQ & E1 & E2 & E3 & _). split; [exact HQ|].
  intros a' g' E'. try rewrite E in E'. injection E' as <- <-. exact (conj E1 (conj E2 E3)).
Qed.

 
Lemma mf_zexit43 : forall (d d' : DS) hs k, ZliftSExitP.zexit_shape d d' ->
  d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k -> 0 <= k -> d_pc d <= d_fe d -> mf k d (sd_h d' hs).
Proof.
  intros d d' hs k ZX A K P. unfold ZliftSExitP.zexit_shape in ZX. rewrite ZX. destruct d.
  constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

 
Lemma rw_cells_of_stk43 : forall m lo hi A (n : nat), stk psegsS m lo hi -> lo <= A -> A + Z.of_nat n <= hi ->
  exists bs, rw_cells psegsS m A [CB n bs].
Proof.
  intros m lo hi A n (S0 & S1 & S2) L1 L2.
  exists (map (fun i => match mrd psegsS m (wa (A + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end) (seq 0 n)).
  split; [split|].
  - cbn. split; [rewrite length_map, length_seq; reflexivity| exact I].
  - cbn. rewrite app_nil_r. split; [lia|]. rewrite length_map, length_seq. split; [lia|].
    intros i Hi. rewrite nth_error_map, (nth_error_nth' (seq 0 n) 0%nat) by (rewrite length_seq; exact Hi).
    rewrite seq_nth by exact Hi. cbn.
    destruct (S2 (A + Z.of_nat i) ltac:(lia)) as [_ (b & Hb)]. rewrite Hb. reflexivity.
  - cbn. split; [lia|]. split; [lia|]. intros i Hi.
    destruct (S2 (A + i) ltac:(lia)) as [Hw _]. exact Hw.
Qed.

 
Lemma bytes_at_prefix43 : forall m a (l1 l2 : list byte), bytes_at psegsS m a l1 -> bytes_at psegsS m a l2 ->
  (length l1 <= length l2)%nat -> l2 = l1 ++ skipn (length l1) l2.
Proof.
  intros m a l1 l2 (_ & _ & H1) (_ & _ & H2) LE.
  rewrite <- (firstn_skipn (length l1) l2) at 1. f_equal.
  apply nth_error_ext. intros i.
  destruct (Nat.lt_ge_cases i (length l1)) as [Li|Li].
  - rewrite nth_error_firstn. destruct (Nat.ltb_spec i (length l1)); [|lia].
    rewrite <- (H2 i ltac:(lia)), <- (H1 i Li). reflexivity.
  - rewrite (proj2 (nth_error_None l1 i) Li). apply nth_error_None. rewrite length_firstn. lia.
Qed.

 
Lemma zstrlen_split43 : forall bs, Forall (fun b => 0 <= b < 256) bs ->
  bs ++ [0%Z] = firstn (DeflateApi2.zstrlen (bs ++ [0%Z])) (bs ++ [0%Z]) ++ 0%Z :: skipn (S (DeflateApi2.zstrlen (bs ++ [0%Z]))) (bs ++ [0%Z])
  /\ (DeflateApi2.zstrlen (bs ++ [0%Z]) <= length bs)%nat
  /\ Forall (fun b => 0 < b < 256) (firstn (DeflateApi2.zstrlen (bs ++ [0%Z])) (bs ++ [0%Z])).
Proof.
  induction bs as [|b bs IH]; intros FB.
  - cbn. split; [reflexivity|]. split; [lia| constructor].
  - inversion FB as [|b0 bs0 Hb Hbs]; subst. destruct (IH Hbs) as (E & L & NZ).
    cbn [app DeflateApi2.zstrlen]. destruct (Z.eqb_spec b 0) as [B0|B0].
    + subst b. cbn. split; [reflexivity|]. split; [lia| constructor].
    + cbn [firstn skipn length]. split; [rewrite E at 1; reflexivity|]. split; [lia|].
      constructor; [lia| exact NZ].
Qed.

 
Lemma to_bytes_nz43 : forall p, Forall (fun b => 0 < b < 256) p -> ~ In (Z_to_bv 8 0) (to_bytes p).
Proof.
  intros p FP HIn. unfold to_bytes in HIn. apply in_map_iff in HIn as (x & Ex & Hx).
  pose proof (proj1 (Forall_forall _ _) FP x Hx) as Rx. cbv beta in Rx.
  apply (f_equal bv_unsigned) in Ex. rewrite !Z_to_bv_unsigned in Ex. unfold bv_wrap, bv_modulus in Ex.
  change (2 ^ Z.of_N 8) with 256 in Ex. rewrite !Z.mod_small in Ex by lia. lia.
Qed.

 
Lemma minv_runU43 : forall {rc : runConstT} librep hp F (d : DS) st m c, MemInvSc librep hp F d st m c ->
  forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g.
Proof.
  intros rc librep hp F d st m c (LA & LBL & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
    & _ & G). lazymatch type of G with _ /\ _ => exact (proj1 G) | _ => exact G end.
Qed.

Lemma nthN_set_nthN_same43 : forall {A} i (l : list A) v dflt, (N.to_nat i < length l)%nat -> nthN i (set_nthN i l v) dflt = v.
Proof. intros A i l v dflt H. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. exact H. Qed.

 
Definition FMT_gz_getsS : list Z := str "gz_gets len=%u null=%d err=%d eof=%d" ++ [10; 0].
Definition gets_lineS (n z e f : Z) : list Z :=
  s"gz_gets len=" ++ udecZ n ++ s" null=" ++ sdecZ z ++ s" err=" ++ sdecZ e ++ s" eof=" ++ sdecZ f ++ nl.
Lemma line_gz_getsS : forall n z e f, 0 <= n < 2^32 -> -2^31 <= z < 2^31 -> -2^31 <= e < 2^31 -> -2^31 <= f < 2^31 ->
  renders FMT_gz_getsS [PA_u n; PA_i z; PA_i e; PA_i f] (gets_lineS n z e f).
Proof. intros n z e f R0 R1 R2 R3. unfold FMT_gz_getsS, gets_lineS, nl. pp_line. Qed.
Lemma gets_lineS_len : forall n z e f, 1 <= zlength (gets_lineS n z e f) <= 239.
Proof.
  intros n z e f. unfold gets_lineS, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.udecZ_length n) as L0. pose proof (PA_model.sdecZ_length z) as L1.
  pose proof (PA_model.sdecZ_length e) as L2. pose proof (PA_model.sdecZ_length f) as L3.
  cbv delta [DslBytes.byte] in L0, L1, L2, L3.
  generalize dependent (udecZ n). generalize dependent (sdecZ z). generalize dependent (sdecZ e).
  generalize dependent (sdecZ f). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma gets_lineS_bytes : forall n z e f, Forall (fun ch => 0 <= ch < 256) (gets_lineS n z e f).
Proof.
  intros. unfold gets_lineS, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

 
Lemma opnd_pre_of_u8_43 : forall vA v payload, P_aflag.u8_pre vA v payload -> P_u16_u64.opnd_pre vA v payload.
Proof.
  intros vA v payload (W & _ & P0 & VB & L & LE & FE & PP & SEP).
  unfold P_u16_u64.opnd_pre. refine (conj W (conj _ (conj VB (conj L (conj LE (conj FE (conj _ SEP))))))); lia.
Qed.

Section Arm43S.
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

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
   
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis NOTE : note_siteGS.note_siteGS_stmt.
  Hypothesis HG0 : hget0_siteS.hget0_siteS_stmt.
  Hypothesis REPORT : report_siteGPS.report_siteGPS_stmt.
  Hypothesis GZE : GzqStmtPS.gzerror_stmtPS.
  Hypothesis GZEOF : GzqStmtPS.gzeof_stmtPS.
   
  Hypothesis GZS : gzgets_siteP.gzgets_siteP_stmt.
   
  Hypothesis Z43S : zstepS 43%N = @GzGetsArmS.op_gz_gets PState bptr raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK43S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 43%N.
  Hypothesis BKK43S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 43%N.
  

   
  

   
  Lemma GZEA : forall m L p g,
    GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m L p g ->
    GzStateS.gz_mode g = GzStateS.GZ_READ ->
    (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0).
  Proof using (). exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCWQ.GZEA_inst. Qed.
   
  Lemma GZSZ0 : forall m L p g,
    GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m L p g ->
    GzStateS.gz_mode g = GzStateS.GZ_READ ->
    GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0.
  Proof using (). exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCWQ.GZSZ0_inst. Qed.
   
  Hypothesis ERRNO_R : forall m (d : DS) ps LA LBL, librep m d ps LA LBL -> - 2 ^ 31 <= zt_errno (d_t d) < 2 ^ 31.
  


  Local Open Scope dmd_scope.

   
  Local Ltac natlit := rewrite ?Nat.add_0_r; repeat match goal with |- context [Z.of_nat (Init.Nat.of_num_uint ?x)] =>
    let v := eval vm_compute in (Z.of_nat (Init.Nat.of_num_uint x)) in change (Z.of_nat (Init.Nat.of_num_uint x)) with v end.
  Local Ltac fr_lia := unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME, S_V_OFF, S_DS_SAVES_OFF, S_VNOTE_DEPTH in *; lia.

   
  Lemma sc_io_facts43 : S_SC_IO mod 8 = 0 /\ 0 < S_SC_IO /\ S_SC_IO + 32769 < ATOP_MIN
    /\ (S_SC_IO + 32769 <= AddrPS.d___stdout_FILE \/ AddrPS.d___stdout_FILE + 232 <= S_SC_IO)
    /\ (S_SC_IO + 32769 <= (addr! (AddrPS.d_stdout__buf + 0x8)) \/ (addr! (AddrPS.d_stdout__buf + 0x8)) + 1024 <= S_SC_IO).
  Proof using.
    unfold S_SC_IO, ATOP_MIN. split; [reflexivity|]. split; [lia|]. split; [lia|].
    split; first [left; lia | right; lia].
  Qed.

  

  Lemma tail43 : forall F (d : DS) m sv fc FR st (d6 : DS) m3 c (pv len k : Z) (g' : GzStateS.gzst) (out : option (list Z))
      (x9 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word),
    sactx_ok F -> frm0 fc -> length sv = 13%nat -> arm_room d ->
    MemInvSc librep hp F d6 st m3 c ->
    (exists L, GzStateP.gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 L pv g') ->
    0 < pv -> pv + 248 <= ATOP ->
    rw_cells psegsS m3 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
    presS F (winArmS F) m m3 ->
    mf k d d6 -> 0 <= k <= 8 -> 0 <= len <= 32768 ->
    (forall l, out = Some l ->
       (exists bs, l = bs ++ [0%Z] /\ Forall (fun b => 0 <= b < 256) bs /\ Z.of_nat (length l) <= len)
       /\ bytes_at psegsS m3 S_SC_IO (to_bytes l)) ->
    implM psegsS
      ((znote ps_so set_so_ps
          (s"gz_gets len=" ++ udecZ len ++ s" null=" ++ sdecZ (match out with Some _ => 0 | None => 1 end)
           ++ s" err=" ++ sdecZ (GzqS.gz_errnum g') ++ s" eof=" ++ sdecZ (GzqS.gzeof_m g') ++ [10]) ;;;
        match out with
        | Some l => zreport ps_so set_so_ps (s"  line") 0 (firstn (DeflateApi2.zstrlen l) l) ;;; ret DSL_OK
        | None => ret DSL_LIBERR
        end) d6) st
      (arm_postS librep hp F 43 d m sv (wz (ac_gp F)) (wz RATP))
      (MS (mkR (Z_to_bv 64 S43_RET_GETS) (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) (wz (ac_gp F)) (wz RATP) t0 t1 t2
               (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9 (Z_to_bv 64 (match out with Some _ => S_SC_IO | None => 0 end))
               a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 pv) (Z_to_bv 64 len) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
          FR (Z_to_bv 64 S43_RET_GETS) fc None m3 (seg_rom psegsS)).
  Proof using LR_FRAME LR_VM TW NOTE REPORT GZE GZEOF.
    intros F d m sv fc FR st d6 m3 c pv len k g' out x9 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27
      t3 t4 t5 t6 AOK FC LSV AR MC3 [L3 GR3] POS PVA SV3 PRA3 MF6 KB LENR OUTB.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof ATOP_lo as AL.
    pose proof AR as (RM1 & RM2 & RM3).
    unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    pose proof sc_io_facts43 as (SC8 & SC0 & SCA & SCF & SCB).
    pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & BRK3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23
                       & IB33 & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3).
    assert (SPA : ATOP <= ac_sp F - S_DS_FRAME) by fr_lia.
    assert (SPH : ac_sp F + S_TR_FRAME <= 2^47) by (clear - ATR AB47; lia).
    pose proof (PA_model.mf_pcfe _ _ _ MF6) as PC6.
     
    destruct (rw_cells_of_stk43 m3 (ac_lo F) (ac_sp F) (ac_sp F - S_DS_FRAME) 232 ST3 ltac:(fr_lia) ltac:(fr_lia))
      as (loc & LOC3).
    destruct (GzqLocalsP.locals_split112 psegsS m3 (ac_sp F - S_DS_FRAME) loc LOC3) as (l1 & w & l2 & LS3).
    pose proof (GzqLocalsP.locals_e_cell psegsS m3 (ac_sp F - S_DS_FRAME) l1 w l2 LS3) as EC3.
     
    destruct SB3 as ((io3 & IO3) & _).
    remember (match out with Some _ => S_SC_IO | None => 0 end) as r eqn:ER.
    assert (RR : 0 <= r < 2^64) by (destruct out; subst r; unfold S_SC_IO; lia).
     
    pose proof (HStoreKitS.gzrep_cells37 GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 _ pv g' GR3)
      as (CM' & CS' & CW' & CE' & (ma' & CMSG') & BIS' & P0' & P248' & GRG' & GMODE').
    pose proof GRG' as (_ & _ & RMODE' & _ & _ & _ & _ & _ & _ & _ & _ & _ & RPAST' & _ & _ & _ & _ & _ & RERR'
                        & _ & _ & _ & _).
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s43_s3 _ r (ac_sp F - S_DS_FRAME) w m3 FR fc); [exact RR| exact EC3| exact MEMI3|].
    intros m4 C112 MU4 WM4 MI4.
    assert (TRH : forall A cs, rw_cells psegsS m3 A cs -> A + Z.of_nat (cells_size cs) <= pv + 248 -> rw_cells psegsS m4 A cs).
    { intros A cs HC HB. eapply rw_cells_transport; [exact HC | exact MU4 | exact WM4 |].
      cbn [disjoint_from]. split; [| exact I]. left. clear - HB PVA SPA. lia. }
    assert (STT : GzqLeaf.gzerror_stores pv (GzStateS.gz_mode g') (ac_sp F - S_DS_FRAME + 112) = true).
    { unfold GzqLeaf.gzerror_stores, GzqLeaf.gz_mode_ok.
      rewrite (proj2 (Z.eqb_neq pv 0)) by (clear - POS; lia).
      rewrite (proj2 (Z.eqb_neq (ac_sp F - S_DS_FRAME + 112) 0)) by (clear - SPA AL; lia).
      destruct GMODE' as [E0|E0]; rewrite E0; reflexivity. }
    eapply (GZE _ pv (ac_sp F - S_DS_FRAME + 112) (GzStateS.gz_mode g') (GzStateS.gz_err g') (ma' mod 2^64) m4).
    { exact MI4. }
    { right. unfold GzqLeaf.gzerror_cells.
      split; [clear - POS; lia|]. split; [exact P248'|]. split; [exact RMODE'|]. split; [exact RERR'|].
      split; [apply Z.mod_pos_bound; lia|].
      split; [exact (TRH _ _ CM' ltac:(cbn [cells_size csize GzStateP.c4 GzStateP.c8]; clear - P0'; lia))|].
      split; [exact (TRH _ _ CE' ltac:(cbn [cells_size csize GzStateP.c4 GzStateP.c8]; clear - P0'; lia))|].
      rewrite Z_to_bv_mod64.
      exact (TRH _ _ CMSG' ltac:(cbn [cells_size csize GzStateP.c4 GzStateP.c8]; clear - P0'; lia)). }
    { right. split; [clear - SPA AL; lia|].
      split; [clear - SPH; unfold S_TR_FRAME, S_DS_FRAME in *; lia|].
      split; [exists (Z_to_bv 64 0); exact C112|]. right. clear - PVA SPA. lia. }
    { intros w14 w15 w16 HNS. exfalso. rewrite STT in HNS. discriminate HNS. }
    intros m5 w14 w15 w16 HS CQ MU5 WM5 MI5.
     
    rewrite (ret_pc_even S43_RET_ERR) by (unfold S43_RET_ERR; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
    eapply (s43_s4 _ _ (ac_sp F - S_DS_FRAME) (GzStateS.gz_err g') m5); [exact RERR'| exact CQ|].
    assert (MU45 : munch [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 116)] m4 m5).
    { intros x [Hx _]. apply MU5. split; [clear - Hx; lia | exact I]. }
    pose proof (munch_trans _ _ _ _ MU4 MU45) as MU35.
    pose proof (wmono_trans psegsS _ _ _ WM4 WM5) as WM35.
    assert (TR35 : forall A cs, rw_cells psegsS m3 A cs -> A + Z.of_nat (cells_size cs) <= pv + 248 ->
                   rw_cells psegsS m5 A cs).
    { intros A cs HC HB. eapply rw_cells_transport; [exact HC | exact MU35 | exact WM35 |].
      cbn [disjoint_from]. split; [| exact I]. left. clear - HB PVA SPA. lia. }
    pose proof (GzqRepCellsP.gzrep_gzeof_cells psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 _ pv g' GR3
                  ltac:(clear - POS; lia)) as (EF1 & EF2 & EF3 & EF4 & EF5 & EF6).
    eapply (GZEOF _ pv (GzStateS.gz_mode g') (GzStateS.gz_past g') m5).
    { exact MI5. }
    { right. unfold GzqLeaf.gzeof_cells. split; [exact EF1|]. split; [exact EF2|]. split; [exact EF3|].
      split; [exact EF4|].
      split; [exact (TR35 _ _ EF5 ltac:(cbn [cells_size csize]; lia)) | exact (TR35 _ _ EF6 ltac:(cbn [cells_size csize]; lia))]. }
    intros y11 y12.
     
    rewrite (ret_pc_even S43_RET_EOF) by (unfold S43_RET_EOF; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
    eapply s43_s5. apply evt_done. cbv beta.
    set (vf := GzqS.gzeof_m g').
    assert (EVF : GzqLeaf.gzeof_val pv (GzStateS.gz_mode g') (GzStateS.gz_past g') = vf).
    { unfold GzqLeaf.gzeof_val, vf, GzqS.gzeof_m. rewrite (proj2 (Z.eqb_neq pv 0)) by (clear - POS; lia). reflexivity. }
    rewrite EVF.
    assert (VFR : -2^31 <= vf < 2^31).
    { unfold vf, GzqS.gzeof_m. destruct (GzStateS.gz_mode g' =? GzStateS.GZ_READ); [exact EF4 | lia]. }
    assert (GV1 : GzqS.gz_valid g' = true) by (unfold GzqS.gz_valid; destruct GMODE' as [E0|E0]; rewrite E0; reflexivity).
    assert (ERRN : GzqS.gz_errnum g' = GzStateS.gz_err g') by (unfold GzqS.gz_errnum; rewrite GV1; reflexivity).
    rewrite ERRN.
    set (nullv := match out with Some _ => 0 | None => 1 end).
    assert (NULLE : (if r =? 0 then 1 else 0) = nullv) by (unfold nullv; destruct out; subst r; reflexivity).
    rewrite NULLE.
    change (s"gz_gets len=" ++ udecZ len ++ s" null=" ++ sdecZ nullv ++ s" err=" ++ sdecZ (GzStateS.gz_err g') ++ s" eof="
            ++ sdecZ vf ++ [10])
      with (gets_lineS len nullv (GzStateS.gz_err g') vf).
    assert (NR : -2^31 <= nullv < 2^31) by (unfold nullv; destruct out; lia).
     
    assert (V5 : VAT psegsS m5 (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V3 | exact MU35 | exact WM35 |]. rewrite vcells_size.
      cbn [disjoint_from]. split; [| exact I]. right. clear - A16. unfold S_V_OFF, S_DS_FRAME. lia. }
    assert (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsS m3 _ (ac_sp F - S_DS_FRAME + 112) _ ST3 ltac:(fr_lia)) as [SA SBC].
      destruct (stk_split psegsS m3 _ (ac_sp F - S_DS_FRAME + 116) _ SBC ltac:(fr_lia)) as [_ SC].
      pose proof (stk_of_rw_cells psegsS m5 _ _ CQ) as SB5.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SB5.
      replace (ac_sp F - S_DS_FRAME + 112 + 4) with (ac_sp F - S_DS_FRAME + 116) in SB5 by (clear; lia).
      eapply (stk_merge psegsS m5 _ (ac_sp F - S_DS_FRAME + 112)); [| | fr_lia].
      - eapply stk_transport_disjoint; [exact SA | exact MU35 | exact WM35 |].
        cbn [disjoint_from]. split; [| exact I]. left. clear; lia.
      - eapply (stk_merge psegsS m5 _ (ac_sp F - S_DS_FRAME + 116)); [exact SB5 | | fr_lia].
        eapply stk_transport_disjoint; [exact SC | exact MU35 | exact WM35 |].
        cbn [disjoint_from]. split; [| exact I]. right. clear; lia. }
    assert (MC5 : MemInvSc librep hp F d6 st m5 c).
    { refine (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F _ _ st m3 m5
                [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 116)] c c
                AOK MC3 MU35 WM35 _ MI5 ST5 V5 REL3 WF3
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (Z.le_refl _)).
      unfold PA_fr_lib.wbelow. apply Forall_cons; [| apply Forall_nil]. cbn. fr_lia. }
    assert (FR5 : rw_cells psegsS m5 (ac_sp F - S_DS_FRAME) [CB 112 l1; C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 116 l2]).
    { apply (HStoreKitS.rw_cells_mid_set37 m3 m5 _ [CB 112 l1] (C4 w) (C4 (Z_to_bv 64 (GzStateS.gz_err g'))) [CB 116 l2]
               [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 116)]);
        [exact LS3 | exact MU35 | exact WM35 | | | exact CQ | reflexivity];
        cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; split; try exact I;
        clear; lia. }
     
    pose proof (gets_lineS_len len nullv (GzStateS.gz_err g') vf) as LL.
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - S_DS_FRAME) _ st m5 c FMT_gz_getsS
                (gets_lineS len nullv (GzStateS.gz_err g') vf)
                [PA_u len; PA_i nullv; PA_i (GzStateS.gz_err g'); PA_i vf] AddrPS.a_dsl_step_5 []
                [CB 112 l1; C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 116 l2]);
        first [ exact AOK | exact MC5 | exact FR5 | exact FC
              | (cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold S_DS_FRAME; clear; lia)
              | (unfold S_DS_FRAME; rewrite Zminus_mod, A16; reflexivity)
              | (clear; lia)
              | fr_lia
              | (apply bytes_at_nil; clear - SPA SPH AL; unfold S_TR_FRAME, S_DS_FRAME in *; lia)
              | (match goal with |- note_siteGS.fmt_static_S _ _ = true => vm_compute; reflexivity end)
              | (match goal with |- note_siteGS.args_static_S _ _ => idtac end;
                 cbn [note_siteGS.args_static_S Pf_iface.args_static Pf_iface.arg_static app];
                 split; [split; [clear - LENR; lia| rewrite unsigned_lit by (clear - LENR; lia); apply Z.mod_small; clear - LENR; lia]|];
                 split; [split; [exact NR| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                                 change (2 ^ Z.of_N 64) with (2 ^ 64); apply HStoreKitS.mod64_mod32_37]|];
                 split; [split; [exact RERR'| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                                 change (2 ^ Z.of_N 64) with (2 ^ 64); apply HStoreKitS.mod64_mod32_37]|];
                 split; [split; [exact VFR| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                                 change (2 ^ Z.of_N 64) with (2 ^ 64); apply HStoreKitS.mod64_mod32_37]| exact I])
              | (apply line_gz_getsS; [clear - LENR; lia| exact NR| exact RERR'| exact VFR])
              | (match goal with |- fp_calls _ _ _ = [] => vm_compute; reflexivity end)
              | exact LL
              | apply gets_lineS_bytes
              | (match goal with |- context [zlength ?l] => change (zlength l) with 0 end; fr_lia)
              | (pose proof (mf_out_bytes _ _ _ MF6) as OBX; clear - OBX RM3 KB; lia)
              | (match goal with |- ?G => idtac "S43_NOTE_LEFT" G end; fail 1) ]. }
    cbv beta. intros [] d7 st7 ms7 PO7.
    destruct PO7 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR7 & fc7 & m7 & -> & FRM7
                     & Ed7 & MC7 & FC7 & PR7 & MU7 & WM7).
    cbn [snd] in Ed7. subst d7.
    rewrite (ret_pc_even S43_RET_NOTE) by (unfold S43_RET_NOTE; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
     
    assert (SV5 : rw_cells psegsS m5 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [exact SV3 | exact MU35 | exact WM35 |].
      cbn [disjoint_from]. split; [| exact I]. right. clear. unfold S_DS_SAVES_OFF. lia. }
    assert (SV7 : rw_cells psegsS m7 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (HStoreKitS.rw_cells_presS37 F (winVS F)); [exact SV5 | exact PR7 | unfold S_DS_SAVES_OFF; clear; lia |].
      intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF, S_DS_FRAME in *.
      clear - Hq X; lia. }
    pose proof (HStoreKitS.rw_cells_merge37 _ _ _ FC7) as LOC7. cbn [cells_size csize Nat.add] in LOC7.
    assert (PRA7 : presS F (winArmS F) m m7).
    { apply (PA_fr_lib.presS_trans F (winArmS F) m m3 m7); [exact PRA3|].
      apply (PA_fr_lib.presS_trans F (winArmS F) m3 m5 m7).
      + eapply (HStoreKitS.presS_win37 F (winArmS F) st (LA3 ++ LBL3) _ m3 m5); [exact HP3 | exact SPA | exact MU35 | exact WM35 |].
        apply Forall_cons; [| apply Forall_nil]. cbn. intros a Ha.
        split; [right; unfold winDS, S_DS_SAVES_OFF; clear - Ha; lia | clear - Ha; lia].
      + eapply presS_monoG; [exact PR7 | intros a Ha; left; exact Ha]. }
    assert (MF7 : mf (k + 1) d (PA_model.vnote_d true (gets_lineS len nullv (GzStateS.gz_err g') vf) d6)).
    { eapply mf_trans; [exact MF6| apply PA_model.vnote_d_mf; [clear - LL; lia| exact PC6]| lia| lia]. }
    destruct out as [l|].
    2: {  
      cbv iota in ER |- *. subst r. apply implMD_ret.
      apply (s43_s6 _ 0 m7 FR7 fc7); [lia| intros _ | intros X; exfalso; apply X; reflexivity].
      apply evt_done.
      unfold arm_postS. do 31 eexists.
      split; [reflexivity|]. split; [exact FRM7|]. split; [unfold DSL_LIBERR; lia|].
      split; [eexists; exact MC7|]. split; [exact SV7|]. split; [exact LOC7|]. split; [exact PRA7|].
      exact (mf_arm_frame _ _ _ MF7 ltac:(unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear - KB; lia)). }
     
    cbv iota in ER |- *. subst r.
    destruct (OUTB l eq_refl) as ((bs & LE & BSB & LLEN) & BYL3).
    subst l. destruct (zstrlen_split43 bs BSB) as (LSPLIT & KLE & NZ).
    set (l := bs ++ [0%Z]) in *.
    set (kk := DeflateApi2.zstrlen l) in *.
    set (p := firstn kk l) in *.
    assert (LLB : length l = S (length bs)) by (unfold l; rewrite length_app; cbn; lia).
    assert (LIO : Z.of_nat (length io3) = 32769) by (destruct IO3 as [[[W0 _] _] _]; rewrite W0; reflexivity).
    pose proof (rw_cells_bytes_at _ _ _ _ IO3) as BIO3. cbn [cells_bytes cbytes] in BIO3. rewrite app_nil_r in BIO3.
    assert (LTB : length (to_bytes l) = length l) by (unfold to_bytes; apply length_map).
    assert (LTI : (length (to_bytes l) <= length io3)%nat).
    { rewrite LTB. clear - LIO LLEN LENR. lia. }
    pose proof (bytes_at_prefix43 m3 S_SC_IO (to_bytes l) io3 BYL3 BIO3 LTI) as IOP.
    assert (TBL : to_bytes l = to_bytes p ++ Z_to_bv 8 0 :: to_bytes (skipn (S kk) l)).
    { unfold to_bytes. transitivity (map (Z_to_bv 8) (p ++ 0%Z :: skipn (S kk) l)); [f_equal; exact LSPLIT|].
      rewrite map_app. reflexivity. }
    assert (IOE : io3 = to_bytes p ++ Z_to_bv 8 0 :: (to_bytes (skipn (S kk) l) ++ skipn (length (to_bytes l)) io3)).
    { rewrite IOP at 1. rewrite TBL at 1. rewrite <- app_assoc. reflexivity. }
     
    assert (IO7 : rw_cells psegsS m7 S_SC_IO [CB 32769 io3]).
    { eapply rw_cells_transport; [| exact MU7 | exact WM7 |].
      - eapply rw_cells_transport; [exact IO3 | exact MU35 | exact WM35 |].
        cbn [disjoint_from cells_size csize]. split; [| exact I]. natlit. left. clear - SCA AL SPA. unfold ATOP_MIN in *. lia.
      - unfold note_siteGS.noteW_GS. cbn [disjoint_from cells_size csize]. natlit.
        unfold S_V_OFF in *. repeat split; try exact I; clear - SCA SCF SCB AL SPA ALO A16 ARS; unfold ATOP_MIN, ARM_STACK_S, S_DS_FRAME in *; lia. }
    pose proof (rw_cells_bytes_at _ _ _ _ IO7) as BIO7. cbn [cells_bytes cbytes] in BIO7. rewrite app_nil_r, IOE in BIO7.
    cbn [snd] in MC7.
    set (d7 := PA_model.vnote_d true (gets_lineS len nullv (GzStateS.gz_err g') vf) d6) in *.
    match type of MC7 with MemInvSc _ _ _ _ _ _ ?cx => set (c7 := cx) in * end.
    pose proof MC7 as (LA7 & LBL7 & V7 & REL7 & WF7 & _ & _ & HP7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                       & MEMI7 & ST7 & _).
     
    apply PA_fr_lib.implM_prefix'.
    apply (s43_s6 _ S_SC_IO m7 FR7 fc7); [unfold S_SC_IO; lia| intros X; exfalso; unfold S_SC_IO in X; lia| intros _].
    eapply evt_cut.
    { apply (strlen_spec_r2_proof.strlen_spec_r2) with (str := to_bytes p)
        (slack := to_bytes (skipn (S kk) l) ++ skipn (length (to_bytes l)) io3).
      - rewrite unsigned_lit by (unfold S_SC_IO; lia). exact BIO7.
      - apply to_bytes_nz43. exact NZ.
      - rewrite unsigned_lit by (unfold S_SC_IO; lia). unfold to_bytes.
        repeat rewrite ?length_app, ?length_map, ?length_skipn.
        assert (LPK : length p = kk) by (unfold p; rewrite length_firstn; lia).
        rewrite LPK. clear - KLE LLEN LENR LLB LIO SC8. lia.
      - exact MEMI7. }
    intros ms8 (z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & z8 & z9 & z10 & z11 & z12 & z13 & m8 & -> & MU8 & WM8 & MI8 & BY8).
    rewrite (ret_pc_even S43_RET_STRLEN) by (unfold S43_RET_STRLEN; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
     
    apply (s43_s7 _ _ m8 FR7 fc7).
    apply evt_done.
    assert (ST8 : stk psegsS m8 (ac_lo F) (ac_sp F))
      by (eapply stk_transport_disjoint; [exact ST7| exact MU8| exact WM8| exact I]).
    assert (V8 : VAT psegsS m8 (ac_sp F + S_V_OFF) c7)
      by (unfold VAT in *; eapply rw_cells_transport; [exact V7| exact MU8| exact WM8| exact I]).
    assert (MC8 : MemInvSc librep hp F d7 st7 m8 c7).
    { refine (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F _ _ st7 m7 m8 [] c7 c7
                AOK MC7 MU8 WM8 (Forall_nil _) MI8 ST8 V8 REL7 WF7
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (Z.le_refl _)). }
    replace (Z_to_bv 64 S43_TAIL_E1) with (wz S_TAIL_REPORT.S_TAIL_E1)
      by (unfold S43_TAIL_E1, S_TAIL_REPORT.S_TAIL_E1, wz; f_equal; try (vm_compute; reflexivity)).
    replace (Z_to_bv 64 (Z.of_nat (length (to_bytes p)))) with (wz (zlength p))
      by (unfold wz, zlength, to_bytes; rewrite length_map; reflexivity).
    assert (LP : Z.of_nat (length p) <= 32767).
    { unfold p. rewrite length_firstn. rewrite LLB in LLEN. clear - KLE LLEN LENR. lia. }
    assert (OB7 : d_out_bytes d7 + 239 < 2^63).
    { pose proof (mf_out_bytes _ _ _ MF7) as OBX. clear - OBX RM3 KB. lia. }
    eapply implMD_bind.
    { eapply (S_TAIL_REPORT_proof.S_TAIL_REPORT_E1_proof librep hp LR_FRAME LR_VM TW REPORT F d7 st7 m8 c7 S_STR_LINE43 0
                S_SC_IO (s"  line") p).
      - exact AOK.
      - exact MC8.
      - cbv zeta. unfold S_DS_FRAME. rewrite Zminus_mod, A16. reflexivity.
      - cbv zeta. fr_lia.
      - vm_compute; reflexivity.
      - cbn; lia.
      - lia.
      - eapply Forall_impl; [| exact NZ]. cbv beta. intros a Ha. lia.
      - unfold u8ro. rewrite unsigned_lit in BY8 by (unfold S_SC_IO; lia).
        exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) BY8)).
      - unfold S_SC_IO; lia.
      - unfold zlength, S_SC_IO. clear - LP. lia.
      - exact OB7.
      - exact FRM7. }
    cbv beta. intros [] d9 st9 ms9 PO9.
    destruct PO9 as (p0 & p1 & p2 & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & p3 & p4 & p5 & p6 & FR9 & fc9 & m9 & -> & FRM9
                     & Ed9 & MC9 & PR9 & MU9 & WM9).
    cbn [snd] in Ed9. subst d9.
    apply implMD_ret. apply evt_done.
    set (rl := firstn 239 (report_line (s"  line") 0 p)) in *.
    assert (LRL : zlength rl <= 239) by (unfold rl, zlength; rewrite length_firstn; lia).
    assert (MF9 : mf (k + 1 + 1) d (PA_model.vnote_d true rl d7)).
    { eapply mf_trans; [exact MF7| apply PA_model.vnote_d_mf; [exact LRL| exact (PA_model.mf_pcfe _ _ _ MF7)]| lia| lia]. }
    assert (SV8 : rw_cells psegsS m8 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv))
      by (eapply rw_cells_transport; [exact SV7| exact MU8| exact WM8| exact I]).
    assert (SV9 : rw_cells psegsS m9 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (HStoreKitS.rw_cells_presS37 F (winVS F)); [exact SV8 | exact PR9 | unfold S_DS_SAVES_OFF; clear; lia |].
      intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF, S_DS_FRAME in *.
      clear - Hq X; lia. }
    assert (LOC8 : rw_cells psegsS m8 (ac_sp F - S_DS_FRAME)
                     [CB 232 (cells_bytes [CB 112 l1; C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 116 l2])])
      by (eapply rw_cells_transport; [exact LOC7| exact MU8| exact WM8| exact I]).
    assert (LOC9 : rw_cells psegsS m9 (ac_sp F - S_DS_FRAME)
                     [CB 232 (cells_bytes [CB 112 l1; C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 116 l2])]).
    { eapply (HStoreKitS.rw_cells_presS37 F (winVS F)); [exact LOC8 | exact PR9 | clear; lia |].
      intros q Hq X. cbn [cells_size csize Nat.add] in Hq. unfold winVS, S_V_OFF, S_DS_FRAME in *. clear - Hq X; lia. }
    assert (PRA9 : presS F (winArmS F) m m9).
    { apply (PA_fr_lib.presS_trans F (winArmS F) m m7 m9); [exact PRA7|].
      apply (PA_fr_lib.presS_trans F (winArmS F) m7 m8 m9).
      + eapply (HStoreKitS.presS_win37 F (winArmS F) st7 (LA7 ++ LBL7) [] m7 m8);
          [exact HP7 | exact SPA | exact MU8 | exact WM8 | apply Forall_nil].
      + eapply presS_monoG; [exact PR9 | intros a Ha; left; exact Ha]. }
    unfold arm_postS. do 31 eexists.
    split; [reflexivity|]. split; [exact FRM9|]. split; [unfold DSL_OK; lia|].
    split; [eexists; exact MC9|]. split; [exact SV9|]. split; [exact LOC9|]. split; [exact PRA9|].
    exact (mf_arm_frame _ _ _ MF9 ltac:(unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear - KB; lia)).
  Qed.

  Theorem arm43_x : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 43%N.
  Proof using LR_FRAME LR_VM LR_KINDS LR_HP_NZ LR_REFILE_GZ LR_ZTINV LR_BLKS TW NOTE HG0 REPORT GZE GZEOF GZS Z43S LR_HP_SOME ERRNO_R.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ ROOMS EXK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((43 =? 27)%N) with false. change ((28 <=? 43)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    pose proof (FSZ ltac:(lia)) as [FS43 SA43].
    rewrite (proj2 (Z.ltb_ge _ _) FS43).
    rewrite Z43S. unfold GzGetsArmS.op_gz_gets.
    rewrite <- S43_ENTRY_arm. unfold wz in *.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
     
    apply PA_fr_lib.implM_prefix'. apply s43_s0. apply evt_done.
    eapply implMD_bind.
    { eapply (HG0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM
                LR_KINDS LR_HP_NZ F d st m c K_GZ);
        first [ exact AOK| exact MC| (cbn; tauto) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y13 & y14 & y15 & y16 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2.
    rewrite (ret_pc_even S43_RET_HGET) by (unfold S43_RET_HGET; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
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
    eapply (PA_lib.implMD_run_bind (DslPrimD.dsl_bounded Lz SC_IO) (A26D.boundedD SC_IO));
      [intros st0; apply A26D.dsl_bounded_run|].
    pose proof (PA_stageS.bounded_sim hp (ac_pay F) (ac_cfg F) SC_IO d2 c2 REL2 WF2) as (BB & REL3 & WF3 & K23).
    pose proof (PA_stageS.boundedD_prstep SC_IO d2) as PS3.
    destruct (A26D.boundedD SC_IO d2) as [b0 d3] eqn:EBD. cbn [fst snd] in BB, REL3, WF3, K23, PS3 |- *.
    set (P := to_bytes (d_prog d2)) in *.
    assert (PB2 : u8ro psegsS m2 (mv_prog c2) P) by (pose proof REL2 as (E21 & _); rewrite E21; unfold u8ro; exact PAY2).
    apply PA_fr_lib.implM_prefix'.
    eapply (s43_s1 _ pv m2 FR fc).
    eapply evt_cut; [eapply (P_u16_u64.P_dsl_u16_spec (ac_sp F + S_V_OFF) c2 P);
                     [exact V2| exact PB2| exact MEMI2| apply opnd_pre_of_u8_43; exact PRE2]|].
    intros ms3 (z11 & z12 & z13 & z14 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3).
    rewrite (ret_pc_even S43_RET_U16) by (unfold S43_RET_U16; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
    pose proof PRE2 as (PW & _ & _ & _ & _ & PLE & _ & _ & _).
    pose proof (P_u16_u64.u16_bounds (mv_frame_end c2) P (mv_pc c2) PLE) as [UB _].
    set (u := fst (P_u16_u64.u16_fun (mv_frame_end c2) P (mv_pc c2))) in *.
    assert (B0E : Z.of_N b0 = u mod 32769).
    { rewrite BB. unfold PA_stageS.bounded_val, PA_stageS.cap_clamp, PA_stageS.DSL_BUF_MAX. reflexivity. }
    set (c3 := set_pc c2 (snd (P_u16_u64.u16_fun (mv_frame_end c2) P (mv_pc c2)))) in *.
    pose proof K23 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
    assert (MC3 : MemInvSc librep hp F d3 st m3 c3).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d3 st m2 m3 [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] c2 c3);
        first [ exact AOK | exact MC2 | exact MU3 | exact WM3 | exact MI3 | exact V3 | exact REL3 | exact WF3 | reflexivity
              | exact E3A | exact E3H | exact E3T | exact E3B | exact E3P | exact E3C | exact E3S | exact E3N
              | (pose proof (PA_model.prstep_mf _ _ PS3 PC2) as MFx; rewrite (mf_steps _ _ _ MFx); lia)
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold S_V_OFF in *; lia)
              | (eapply (stk_transport_disjoint psegsS); [exact ST2 | exact MU3 | exact WM3 |];
                 eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
                 [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia | unfold S_V_OFF; lia]) ]. }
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
    2: {  
      cbv zeta iota.
      eapply (s43_s2 _ 0 u m3 FR fc); [lia| exact UB| |intros X; exfalso; apply X; reflexivity].
      intros _. apply evt_done. apply implMD_ret. apply evt_done.
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM|]. split; [unfold DSL_SKIP; lia|]. split; [exists c3; exact MC3|].
      split; [exact SV3|]. split; [exact LOC3|]. split; [exact PRA3|].
      eapply mf_arm_frame; [exact MF3| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]. }
     
    destruct FOUND as (SL & EE & HK & HPN & HPA & P0).
    eapply (s43_s2 _ pv u m3 FR fc); [lia| exact UB| intros PZ; exfalso; lia |].
    intros PNZ. apply evt_done.
    destruct (proj1 (MemInvSc_NL librep hp F d3 st m3 c3) MC3) as (LA3 & LBL3 & NL3 & LR3).
    pose proof NL3 as (V3n & REL3n & WF3n & CH3 & SCR3 & HP3 & BRK3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                       & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3).
    pose proof WF3 as WF30. destruct WF30 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL3 _ _ _ _ _].
    destruct (LR_KINDS m3 d3 (pws c3) LA3 LBL3 LR3) as (KE & KG & _).
    assert (DT3 : d_t d3 = d_t d) by (rewrite E3T; unfold d2; destruct d; reflexivity).
    assert (DH3 : d_h d3 = d_h d) by (rewrite E3H; exact DH2).
    assert (EN : nthN slot (d_h d3) h_empty = e) by (rewrite DH3; symmetry; exact EE).
    assert (EIN : In e (d_h d3)) by (rewrite <- EN, nthN_nth; apply nth_In; rewrite WHL3; lia).
    pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
    destruct (proj1 KGZ HK) as (g & HPG).
    assert (HPG3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite EN; exact HPG).
    pose proof (KG slot g SL HPG3) as GHI.
    change (nthN slot (pws c3) 0) with pv in GHI.
     
    rewrite HPG. cbv zeta iota. rewrite B0E.
    set (len := u mod 32769) in *.
    assert (LENR : 0 <= len <= 32768) by (unfold len; pose proof (Z.mod_pos_bound u 32769 ltac:(lia)); lia).
    clearbody len.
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
    assert (RDF3 : SysState.desc_of (zt_sys (d_t d3)) (GzStateS.gz_fd g) <> None ->
                   SysState.s_size (zt_sys (d_t d3)) <= GzReadM.GZ_RD_FILE_MAX)
      by (rewrite DT3; exact (GzArmRdF2.rd_f2_of_guard _ (GzStateS.gz_fd g) FS43 SA43)).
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
    pose proof (vw_alloc_n _ WF3) as WA3.
    assert (AN3 : d_alloc_n d3 = d_alloc_n d) by (rewrite E3N; unfold d2; destruct d; reflexivity).
    assert (OB3 : d_out_bytes d3 = d_out_bytes d) by (rewrite E3OB; unfold d2; destruct d; reflexivity).
    assert (AR3 : arm_room d3).
    { unfold arm_room. rewrite AN3, OB3. unfold ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX. lia. }
    assert (ENT : GzRdDinvS.rd_entry g).
    { split; [exact (GzCloseHinvP.GZ_HINV_CLOSEOK_C _ _ _ _ GHI GND)|]. intros MR.
      destruct (HHI MR) as (_ & RWQ & RUI & RWB & _). exact (conj RWQ (conj RUI RWB)). }
     
    assert (SLB : GzStateS.gz_mode g = GzStateS.GZ_READ ->
      GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
      /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
      /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 ->
          GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)).
    { intros MR. destruct (HHI MR) as (RH0 & RWQ0 & RUI0 & RWB0 & RCP0 & _).
      assert (MSG0 : GzReadRun.gz_msgok g).
      { intros EM. destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1
                                    & zr2 & _ & _ & _ & _ & _ & _ & _ & (_ & _ & MOK & _) & _).
        unfold GzStateP.msg_ok in MOK. destruct (GzStateS.gz_msg g) as [|b s]; [reflexivity|].
        destruct MOK as (NE & _). contradiction (NE EM). }
      exact (conj RH0 (conj RWQ0 (conj RUI0 (conj MSG0 (conj RWB0 (conj RCP0 (GZEA _ _ _ _ GHI MR))))))). }
    assert (EREC : e = {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := h_n e |})
      by (clear - HK HPG; destruct e; cbn in *; subst; reflexivity).
    assert (BNDU : GzBoundS.gz_bndU g).
    { apply (GzBoundS_proof.gz_runU_bnd (d_steps d3)); [| exact (minv_runU43 librep hp F d3 st m3 c3 MC3 slot g SL HPG3)].
      pose proof (vw_steps _ WF3) as S1. pose proof (vw_budget _ WF3) as S2. pose proof (vw_step_max _ WF3) as S3.
      unfold GzBoundS.GZ_STEPS_MAX. clear - S1 S2 S3. lia. }
    assert (RUNU1 : GzBoundS.gz_runU (d_steps d3 - 1) g).
    { rewrite (mf_steps _ _ _ MF3). destruct ROOMS as (_ & RU). apply (RU slot g SL). rewrite <- DH3. exact HPG3. }
    pose proof (GZSZ0 _ _ _ _ GHI) as SZ0.
    pose proof (ERRNO_R _ _ _ _ _ LR3) as ERRR.
    destruct SB3 as ((io & IO3) & _).
     
    eapply implMD_bind.
    { apply zliftS_exitK43.
      eapply (GZS librep hp LR_FRAME LR_KINDS LR_HP_NZ LR_HP_SOME LR_REFILE_GZ LR_ZTINV LR_BLKS F d3 st m3 c3 slot (h_n e) g len io).
      all: first [ exact AOK | exact MC3 | exact DI3 | exact AR3 | exact SL | exact IO3 | exact FRM | exact LOC3X
                 | exact SW3 | exact RDF3 | exact BNDU | exact RUNU1 | exact SZ0 | exact SLB | exact ERRR | (rewrite EN; exact EREC) | apply le_n
                 | (cbv zeta; unfold gzgets_siteP.GZGETS_STACK_S, S_DS_FRAME; lia) | lia
                 | (match goal with |- ?G => idtac "S43_SITE_LEFT" G end; fail 1) ]. }
     
    assert (PVA : pv + 248 <= ATOP).
    { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        (k & Hk & HA & Hn) & _).
      pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KIN.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3
                    ltac:(apply in_or_app; right; apply in_or_app; right; exact KIN)) as (_ & _ & _ & R4 & R5).
      clear - HA Hn R4 R5. lia. }
     
    assert (GBO : GzStateS.gz_bytes_ok g).
    { pose proof (HStoreKitS.gzrep_cells37 GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 _ pv g HREP) as (_ & _ & _ & _ & _ & _ & _ & _ & GRG & _).
      exact (GzBytesS.gz_ranges_bytes g GRG). }
    destruct (GzGetsRunSF.gzgets_runSF_closed g len (GzRdSFuel.GZ_RD_SFUEL g) ENT GBO ltac:(lia)) as [j RUN].
    destruct (RUN (ZHooksS.gs0 d3) SW3) as (ga & gh' & es & RR & _ & _ & _ & _ & TK & NT & _ & _ & _ & HR).
    unfold GzGetsDinv43S.GZGETS_TICKS_S in NT.
     
    cbv beta. intros [out g'] d' s' ms' (POST & EXF).
    destruct (EXF ga gh' RR) as (FA & ZX & TKD). cbn [fst snd] in FA, ZX, TKD. subst ga.
    cbv beta iota in POST.
    destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                      & io' & -> & FRM' & A0' & MC6 & PR6 & IO6 & BYT).
     
    unfold ZArmsGen.hstore.
    apply PA_fr_lib.implMD_modify_bind. cbv beta.
    set (d6 := sd_h d' (set_nthN slot (d_h d') {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})) in *.
    assert (TKR : d_alloc_n d3 <= d_alloc_n d' <= d_alloc_n d3 + 8).
    { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by (clear - WA3 AN3 RM2 NT; lia). clear - NT; lia. }
    assert (MF6 : mf 8 d d6).
    { change 8 with (0 + 8). eapply mf_trans; [exact MF3| | lia| lia].
      apply mf_zexit43; [exact ZX| exact TKR| lia| exact PC3]. }
     
    destruct (proj1 (MemInvSc_NL librep hp F d6 s' m' c3) MC6) as (LA6 & LBL6 & NL6 & LR6).
    destruct (LR_KINDS m' d6 (pws c3) LA6 LBL6 LR6) as (_ & KG6 & _).
    assert (HPG6 : h_p (nthN slot (d_h d6) h_empty) = Some (ZO_gz g')).
    { unfold d6. cbn [d_h sd_h]. rewrite nthN_set_nthN_same43; [reflexivity|].
      pose proof (f_equal d_h ZX) as DHX. cbn in DHX. rewrite DHX, WHL3. lia. }
    pose proof (KG6 slot g' SL HPG6) as (GREP6 & _).
    change (nthN slot (pws c3) 0) with pv in GREP6.
     
    assert (SV6 : rw_cells psegsS m' (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (HStoreKitS.rw_cells_presS37 F (winArmS F)); [exact SV3 | exact PR6 | unfold S_DS_SAVES_OFF, S_DS_FRAME; lia |].
      intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winArmS, winVS, winDS, S_V_OFF, S_DS_SAVES_OFF, S_DS_FRAME in *.
      clear - Hq X; lia. }
    assert (PRA6 : presS F (winArmS F) m m') by (eapply PA_fr_lib.presS_trans; [exact PRA3| exact PR6]).
    assert (A0E : a0' = Z_to_bv 64 (match out with Some _ => S_SC_IO | None => 0 end)) by (destruct out; exact A0').
    subst a0'. rewrite A0E. unfold wz.
    rewrite (ret_pc_even S43_RET_GETS) by (unfold S43_RET_GETS; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
     
    eapply (tail43 F d m sv fc' FR' s' d6 m' c3 pv len 8 g' out);
      [ exact AOK | exact FRM' | exact LSV | exact ROOM | exact MC6 | exists (LibBlkMap.bmap (d_blocks d6) LBL6); exact GREP6
      | lia | exact PVA | exact SV6 | exact PRA6 | exact MF6 | lia | lia | ].
    intros l El. subst out. split; [exact (HR l eq_refl) | exact BYT].
  Qed.

   
  Theorem S_A43_proof : S_A43.S_A43_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using LR_FRAME LR_VM LR_KINDS LR_HP_NZ LR_REFILE_GZ LR_ZTINV LR_BLKS TW NOTE HG0 REPORT GZE GZEOF GZS Z43S LR_HP_SOME ERRNO_R BK43S BKK43S.
    unfold S_A43.S_A43_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 43%N
             arm43_x BK43S BKK43S).
  Qed.
End Arm43S.
