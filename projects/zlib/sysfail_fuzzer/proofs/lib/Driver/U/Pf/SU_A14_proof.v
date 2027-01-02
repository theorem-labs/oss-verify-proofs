(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM HdropModelS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require U_zlines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model U_u8 ZiStmtDU ZRepU LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU hput_siteSU ExitKitUS ArmBudKSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2 new_stream_siteA_r2 dsl_zalloc_spec_r2 zalloc_siteA_r2
     LibRepGrant_r2 inflateInit2_siteOSU inflateInit__siteOSU note_siteGSU note_msg_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib SU_A14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A14_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac bnd := try unfold SU_DS_FRAME in *; try unfold SU_DS_SAVES_OFF in *;
  try unfold ARM_STACK_SU in *; try unfold SU_TR_FRAME in *; lia.
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.
Local Notation PAi14 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_i.
Local Notation ZF14 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_inf_new_wb.

 
 
 
Local Lemma cs_mapC8_14U : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.

 
Local Definition fr14U (loc : list byte) (sv : list word) : list cell := CB 248 loc :: map C8 sv.

Local Lemma fr14U_size : forall loc (sv : list word), length sv = 13%nat -> Z.of_nat (cells_size (fr14U loc sv)) = SU_DS_FRAME.
Proof. intros loc sv L. unfold fr14U, SU_DS_FRAME. cbn [cells_size csize]. rewrite cs_mapC8_14U, L. reflexivity. Qed.

 
 
 
Local Lemma mf_plus0_14U : forall k (d d1 d2 : DS), mf k d d1 -> mf 0 d1 d2 -> 0 <= k -> mf k d d2.
Proof. intros k d d1 d2 M1 M2 K0. replace k with (k + 0) by lia. eapply mf_trans; [exact M1| exact M2| exact K0| lia]. Qed.

Local Lemma upd_pr_upd14U : forall (d : DS) p1 r1 p2 r2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.upd_pr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.upd_pr d p1 r1) p2 r2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.upd_pr d p2 r2.
Proof. intros; destruct d; reflexivity. Qed.
Local Lemma upd_pr_pc14U : forall (d : DS) p r, d_pc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Local Lemma upd_pr_rng14U : forall (d : DS) p r, d_rng (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Local Lemma upd_pr_fe14U : forall (d : DS) p r, d_fe (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Local Lemma prstep_trans14U : forall d1 d2 d3, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d1 d2 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d2 d3 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_upd14U.
  rewrite upd_pr_pc14U, upd_pr_fe14U in B2. rewrite upd_pr_rng14U in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.

 
Local Lemma choice_u8_14U : forall n (d : DS), n <> 0%N ->
  A26D.choiceD n d = ((Z.to_N (fst (A26D.u8D d)) mod n)%N, snd (A26D.u8D d)).
Proof.
  intros n d NZ. unfold A26D.choiceD. destruct (A26D.u8D d) as [b d1]. cbn [fst snd].
  destruct (N.eqb_spec n 0) as [E|_]; [contradiction| reflexivity].
Qed.

 
Local Lemma wb_eq14U : forall u1 u2, 0 <= u1 -> 0 <= u2 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.iwb_of (8 + Z.of_N ((Z.to_N u1 mod 8)%N)) ((Z.to_N u2 mod 5)%N) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.iwb_of (8 + u1 mod 8) (Z.to_N (u2 mod 5)).
Proof.
  intros u1 u2 U1 U2. rewrite N2Z.inj_mod, Z2N.id by lia. change (Z.of_N 8) with 8.
  rewrite Z2N.inj_mod by lia. reflexivity.
Qed.
Local Lemma wb_range14U : forall k md, 0 <= k < 8 -> -15 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.iwb_of (8 + k) md <= 47.
Proof.
  intros k md K. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.iwb_of.
  destruct (md =? 0)%N; [lia|]. destruct (md =? 1)%N; [lia|]. destruct (md =? 2)%N; [lia|]. destruct (md =? 3)%N; lia.
Qed.

 
Local Lemma zgrant_mf14U : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant d p t).
Proof.
  intros d p t LE. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant. destruct d; cbn in *.
  constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.
Local Lemma zgrant_dinv14U : forall (d : DS) p t, dinv d -> vm_wf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant d p t) -> 16 <= t <= 16 + 65536 ->
  dinv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant d p t).
Proof.
  intros d p t [W L A H0 HB HI] W' T.
  constructor; [exact W'| | | exact H0| exact HB| exact HI].
  - change (d_live (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant d p t)) with (d_live d + t).
    change (d_arena (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant d p t)) with ((p, t) :: d_arena d). rewrite L.
    change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)). cbn [snd]. lia.
  - change (d_arena (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant d p t)) with ((p, t) :: d_arena d). constructor; [cbn; lia| exact A].
Qed.

 
Local Lemma vm_wf_init14U : forall (d : DS) bl a, vm_wf d -> d_alloc_n d <= a -> a < 2^31 -> vm_wf (sd_alloc_n (sd_blocks d bl) a).
Proof. intros d bl a W L H. destruct W; constructor; cbn; try assumption; lia. Qed.

Local Lemma mf_init14U : forall (d : DS) bl a, d_pc d <= d_fe d ->
  d_alloc_n d <= a <= d_alloc_n d + ZiStmtDU.ZI_TICKS -> mf ZiStmtDU.ZI_TICKS d (sd_alloc_n (sd_blocks d bl) a).
Proof.
  intros d bl a PF A. unfold ZiStmtDU.ZI_TICKS in *.
  constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).
Qed.

Local Lemma nodup_app14U {X} (l1 l2 : list X) : List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> In x l2 -> False) -> List.NoDup (l1 ++ l2).
Proof.
  revert l2. induction l1 as [|a l IH]; intros l2 N1 N2 D; [exact N2|]. inversion N1 as [|? ? Hn N1']; subst. cbn [app]. constructor.
  - intros Hin. apply in_app_or in Hin as [Hin|Hin]; [exact (Hn Hin)| exact (D a (or_introl eq_refl) Hin)].
  - apply IH; [exact N1'| exact N2|]. intros x Hx Hy. exact (D x (or_intror Hx) Hy).
Qed.

Local Lemma dinv_init14U : forall (d : DS) nb a, dinv d -> d_alloc_n d <= a -> a < 2^31 ->
  (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < a) -> List.NoDup (map fst nb) ->
  dinv (sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) a).
Proof.
  intros d nb a DI LA HA NB ND5.
  assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b).
  { intros b x Hb Hx E. pose proof (NB b Hb) as Rb. destruct (di_ids _ DI) as [FI _].
    pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
  destruct DI as [W L Ar H0 HB [FI ND]]. constructor; cbn; try assumption.
  - apply vm_wf_init14U; [exact W| exact LA| exact HA].
  - split.
    + apply Forall_app. split; [apply Forall_forall; intros x Hx; pose proof (NB (fst x) (in_map _ _ _ Hx)); lia|].
      eapply Forall_impl; [| exact FI]. cbn. intros x Hx. lia.
    + rewrite map_app. apply nodup_app14U; [exact ND5| exact ND|].
      intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FRS b x Hb Hx Ex).
Qed.

 
Local Lemma mf_hput14U : forall (dA dk : DS) slot X, kill_frame_gz (hclr slot (snd (HdropModelS.u8DS dA))) dk -> d_pc dA <= d_fe dA ->
  mf GZCLOSE_TICKS_S dA (sd_h dk X).
Proof.
  intros dA dk slot X [E _ T] PC.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep dA) PC) as M.
  replace GZCLOSE_TICKS_S with (0 + GZCLOSE_TICKS_S) by reflexivity.
  eapply mf_trans; [exact M| | lia| unfold GZCLOSE_TICKS_S; lia].
  change (HdropModelS.u8DS dA) with (A26D.u8D dA) in E, T.
  destruct M. rewrite E. unfold hclr in *. cbn in T |- *.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

 
 
 


Local Lemma presSU_w14U {rc : runConstT} : forall F st (L : list block) (m m' : mem),
  suactx_ok F -> RHEAP st (ac_lb F ++ L) m ->
  munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F + SU_V_OFF + 576, ac_sp F + SU_V_OFF + 584);
         (ac_sp F - SU_DS_FRAME - 16, ac_sp F - SU_DS_FRAME)] m m' ->
  wmono psegsUS m m' -> presSU F (winArmSU F) m m'.
Proof.
  intros F st L m m' AOK HP MU WM a Ha HC.
  pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  unfold ARM_STACK_SU, SU_DS_FRAME in *. pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
  assert (IMGT : AddrUS.img_hi <= ATOP) by (clear - AL; cbn; lia).
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. cbn [outside].
  unfold pclientSU, GLOBALS_TOP, PRELRO_LO, SU_DS_FRAME in HC.
  destruct HC as [[H1 H2]|[HC|[HC _]]].
  - assert (NV : ~ (ac_sp F + SU_V_OFF <= a < ac_sp F + SU_V_OFF + 648)) by (intros X; apply H2; left; exact X).
    split; [lia| split; [lia| split; [lia| exact I]]].
  - destruct HC as (b & Hb & Hr).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
    split; [lia| split; [lia| split; [lia| exact I]]].
  - split; [lia| split; [lia| split; [lia| exact I]]].
Qed.

 
 
 
Local Definition s14U_line (wb pl rcv : Z) : list Z :=
  s "inf_new wb=" ++ sdecZ wb ++ s " plain=" ++ sdecZ pl ++ s " rc=" ++ sdecZ rcv ++ nl.
Local Lemma s14U_line_len : forall a b c, 1 <= zlength (s14U_line a b c) <= 239.
Proof.
  intros a b c. unfold s14U_line, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length a) as L1. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length b) as L2. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length c) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (sdecZ a). generalize dependent (sdecZ b). generalize dependent (sdecZ c). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Local Lemma s14U_line_bytes : forall a b c, Forall (fun ch => 0 <= ch < 256) (s14U_line a b c).
Proof.
  intros a b c. unfold s14U_line, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Local Lemma s14U_fmt_static : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.fmt_static SU14_FMT ZF14 = true.
Proof. vm_compute. reflexivity. Qed.
Local Lemma s14U_fp_calls : forall a b c,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.fp_calls (length ZF14) ZF14 [PAi14 a; PAi14 b; PAi14 c] = [].
Proof. intros a b c. vm_compute. reflexivity. Qed.

Section ArmSU14.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
   
  Variable GZCLOSE_STACK_SU : Z.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME    : LR_FRAME_lawSU librep.
  Hypothesis LR_VM       : LR_VM_lawSU librep.
  Hypothesis LR_ARENA    : LR_ARENA_lawSU librep.
  Hypothesis LR_FA_READY : LR_FA_READY_lawSU librep.
   
  Hypothesis MALLOC      : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocE.rmalloc_stmt_e.
   
  Hypothesis DSL_FLAG    : dsl_flag_spec_r2.dsl_flag_spec_stmt_r2.
  Hypothesis NEW_STREAM  : new_stream_siteA_r2.new_stream_siteA_r2_stmt librep hp.
  Hypothesis INIT2       : inflateInit2_siteOSU.inflateInit2_siteOSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis INIT_       : inflateInit__siteOSU.inflateInit__siteOSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis TW          : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.towrite_stmt.
  Hypothesis NOTE_G      : note_siteGSU.note_siteGSU_stmt.
  Hypothesis NOTE_MSG    : note_msg_siteOSU.note_msg_siteOSU_stmt.
  Hypothesis KILL        : kill_stmtSU.KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU.
  Hypothesis HPUT        : hput_siteSU.hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis GZS_LE      : 0 <= GZCLOSE_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
   
  Hypothesis Z14S        : zstepS 14%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_new raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK14S       : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 14%N.
  Hypothesis BKK14S      : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 14%N.

   
  Lemma exit14U : forall F (d d' : DS) (m m' : mem) (sv : list word) (gp tp : word) (st' : PState) (rcv : Z) (loc : list byte)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32),
    frm0 fc' -> 0 <= rcv <= 2 -> MemInvSU librep hp F d' st' m' ->
    rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME) (fr14U loc sv) ->
    presSU F (winArmSU F) m m' -> arm_frame d d' ->
    arm_postSU librep hp F 14%N d m sv gp tp (rcv, d') st'
      (MS (mkR ra (wz (ac_sp F - SU_DS_FRAME)) gp tp t0 t1 t2 s0 (wz rcv) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6) FR' (wz SU_DEPI) fc' None m' (seg_rom psegsUS)).
  Proof using.
    intros until fc'. intros FC RR MS FRM PR AF.
    unfold fr14U in FRM. change (CB 248 loc :: map C8 sv) with ([CB 248 loc] ++ map C8 sv) in FRM.
    pose proof (proj1 (rw_cells_app psegsUS _ _ _ _) FRM) as [B1 SV].
    unfold arm_postSU. cbv beta iota.
    exists ra, t0, t1, t2, s0, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FR', fc', m', loc.
    split; [reflexivity|]. split; [exact FC|]. split; [exact RR|]. split; [exact MS|].
    split; [exact SV|]. split; [exact B1|]. split; [exact PR| exact AF].
  Qed.

   
   
   
  

  Lemma mid14U : forall (F : actxSU) (d : DS) (m : mem) (sv : list word)
      (d5 : DS) (st5 : PState) (m5 : mem) (c5 : vmc) (loc5 : list byte)
      (wb plz pv : Z) (os : option inflate_state) (zr : ZRet)
      (t0 t1 t2 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> arm_room d -> dinv d5 -> length sv = 13%nat -> frm0 fc ->
    rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) (fr14U loc5 sv) ->
    presSU F (winArmSU F) m m5 ->
    ExitKitUS.exit_kitSU m ->
    mf ZiStmtDU.ZI_TICKS d d5 ->
    -15 <= wb <= 47 -> (plz = 0 \/ plz = 1) -> 0 < pv < 2^64 ->
    (exists A : Z, pv = A + 16 /\ rblock_range A (16 + 112)) ->
    -2^31 <= zr_rc zr < 2^31 ->
    match os with
    | Some ist =>
        zr_rc zr = Z_OK /\ is_head ist = 0
        /\ exists P : mem -> DS -> list Z -> list block -> list block -> Prop,
             hput_siteSU.pend_lawsSU KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU P K_INF
               (ZO_inf (zr_strm zr) ist) pv (wb + WB_BIAS)
             /\ MemInvSUc P hp F d5 st5 m5 c5
    | None =>
        zr_rc zr <> Z_OK /\ MemInvSUc librep hp F d5 st5 m5 c5
        /\ exists ma : Z, ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some ma
                          /\ rw_cells psegsUS m5 (pv + AddrUS.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]
    end ->
    implM psegsUS
      ((znote ps_so set_so_ps (s "inf_new wb=" ++ sdecZ wb ++ s " plain=" ++ sdecZ plz ++ s " rc=" ++ sdecZ (zr_rc zr) ++ nl);;;
        match os with
        | Some st0 =>
            if zr_rc zr =? Z_OK
            then dsl_hput DslZlib.Lz (DslZlibDS.z_killS KD KI KG) K_INF (Some (ZO_inf (zr_strm zr) st0)) (wb + WB_BIAS);;; ret DSL_OK
            else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr);;; ret DSL_LIBERR
        | None => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr);;; ret DSL_LIBERR
        end) d5)
      st5 (arm_postSU librep hp F 14 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR (Z_to_bv 64 SU14_RET_NOTE) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2
               (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (zr_rc zr)) (Z_to_bv 64 (ac_sp F + SU_V_OFF))
               (Z_to_bv 64 SU14_FMT) (Z_to_bv 64 wb) (Z_to_bv 64 plz) (Z_to_bv 64 (zr_rc zr)) a5 a6 a7
               (Z_to_bv 64 plz) (Z_to_bv 64 wb) (Z_to_bv 64 pv) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 SU14_NOTE) fc None m5 (seg_rom psegsUS)).
  Proof using GZS_LE HPUT LR_FRAME LR_VM NOTE_G NOTE_MSG TW.
    intros F d m sv d5 st5 m5 c5 loc5 wb plz pv os zr t0 t1 t2 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           AOK ROOM DI5 LSV FC FRM5 PR05 XK MF05 WBR PLR PVR PVA RCR OS.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    pose proof (fr14U_size loc5 sv LSV) as FSZ.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    assert (SPD16 : (ac_sp F - 352) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (SPDB : 0 <= (ac_sp F - 352) <= 2^64) by (clear - ALO ALS AL AAB AB47; lia).
    assert (ND0 : (SU_VNOTE_DEPTH <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND0.
    assert (HDD : hput_siteSU.HPUT_DEPTH_SU GZCLOSE_STACK_SU <= 20528).
    { pose proof GZS_LE as G. unfold GzCloseS.GZCLOSE_STACK_S in G. unfold hput_siteSU.HPUT_DEPTH_SU, kill_stmtSU.KILL_STACK_SU. lia. }
    assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (vw_cur _ (di_wf _ DI5)) as (_ & X & _); exact X).
    assert (OB5 : d_out_bytes d5 + 239 < 2^63).
    { pose proof (mf_out_bytes _ _ _ MF05) as X. unfold ZiStmtDU.ZI_TICKS in X. clear - X RM3. lia. }
    assert (WBI : -2^31 <= wb < 2^31) by (clear - WBR; lia).
    assert (PLI : -2^31 <= plz < 2^31) by (clear - PLR; lia).
    pose proof (proj2 (proj2 XK)) as LOC0.
    destruct os as [ist|].
    -  
      destruct OS as (RC0 & HD0 & PP & PL & MP5).
      pose proof PL as [PLV PLF PLVM PLK PLC PLKILL PLFILE].
      cbv beta iota.
       
      unfold SU14_NOTE. change AddrUS.f_dsl_note with note_siteGSU.P_DSL_NOTE_SU.
      eapply implMD_bind.
      { eapply (NOTE_G PP hp PLF PLVM TW F (ac_sp F - 352) d5 st5 m5 c5 ZF14 _ [PAi14 wb; PAi14 plz; PAi14 (zr_rc zr)]
                  SU14_FMT [] (fr14U loc5 sv)).
        - exact AOK.
        - exact MP5.
        - exact FRM5.
        - rewrite FSZ; bnd.
        - exact SPD16.
        - bnd.
        - bnd.
        - cbn [u64s map app]. apply bytes_at_nil. exact SPDB.
        - exact s14U_fmt_static.
        - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.args_static app].
          split; [apply SU_A15_lib.arg_i_ofSU; exact WBI|]. split; [apply SU_A15_lib.arg_i_ofSU; exact PLI|].
          split; [apply SU_A15_lib.arg_i_ofSU; exact RCR| exact I].
        - try unfold DslZlib.nl; try unfold nl.
          apply U_zlines.zline_inf_new; [exact WBI| exact PLI| exact RCR].
        - apply s14U_fp_calls.
        - apply s14U_line_len.
        - apply s14U_line_bytes.
        - unfold zlength. cbn [Datatypes.length Z.of_nat]. bnd.
        - exact OB5.
        - exact FC. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FR6 & fc6 & m6 & -> & FC6 & Ed6
                       & MP6 & FRM6 & PR56 & MU56 & WM56).
      cbn [snd] in Ed6, MP6. subst d6.
      set (l1 := s "inf_new wb=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply s14U_line_len).
      assert (DI6 : dinv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5)) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_dinv; [clear - LL1; lia| exact OB5| exact DI5]).
      assert (MF56 : mf 1 d5 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5)) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [clear - LL1; lia| exact PC5]).
      assert (MF06 : mf (ZiStmtDU.ZI_TICKS + 1) d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5)).
      { eapply mf_trans; [exact MF05| exact MF56| unfold ZiStmtDU.ZI_TICKS; clear; lia| clear; lia]. }
       
      rewrite RC0, Z.eqb_refl. cbv beta iota.
      rewrite (ret_pc_even SU14_RET_NOTE) by (unfold SU14_RET_NOTE; cbn; lia).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (su14_w_ok _ wb); [clear - WBI; lia|].
      apply evt_done.
      change (Z_to_bv 64 (wb + 64)) with (Z_to_bv 64 (wb + WB_BIAS)).
      unfold SU14_HPUT. change AddrUS.f_dsl_hput with hput_siteSU.SU_DSL_HPUT.
      eapply implMD_bind.
      { eapply (HPUT PP F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5) st6 m6 _ K_INF (ZO_inf (zr_strm zr) ist) pv (wb + WB_BIAS)
                  (ac_sp F - 352) (fr14U loc5 sv)).
        - exact PL.
        - exact AOK.
        - exact MP6.
        - exact DI6.
        - exact FRM6.
        - rewrite FSZ; bnd.
        - exact SPD16.
        - bnd.
        - bnd.
        - reflexivity.
        - intros g Hg; discriminate Hg.
        - unfold WB_BIAS; clear - WBR; lia.
        - unfold SU14_RET_HPUT; vm_compute; reflexivity.
        - exact FC6.
        - intros bs [E|E]; discriminate E.
        -  
          exact (LocalePresSU.LOCALE_OK_presSU F _ m5 m6 PR56 (LocalePresSU.LOCALE_OK_presSU F _ m m5 PR05 LOC0)).
        -  
          pose proof (mf_alloc_n _ _ _ MF06) as X.
          unfold ZiStmtDU.ZI_TICKS in X. unfold GzCloseM.GZCLOSE_TICKS_S.
          clear - X RM2. lia. }
      cbv beta. intros slot d7 st7 ms7 PO7.
      destruct PO7 as (ra7 & h0 & h1 & h2 & ha0 & ha1 & ha2 & ha3 & ha4 & ha5 & ha6 & ha7 & h3 & h4 & h5 & h6 & FR7 & fc7 & m7 & dk & c7
                        & -> & FC7 & MC7 & FRM7 & PR67 & Eslot & KF7 & DK7 & Ed7 & DI7 & SL16 & PW7).
      rewrite (ret_pc_even SU14_RET_HPUT) by (unfold SU14_RET_HPUT; cbn; lia).
      assert (MF07 : mf (ZiStmtDU.ZI_TICKS + 1 + GZCLOSE_TICKS_S) d d7).
      { rewrite Ed7. eapply mf_trans; [exact MF06| eapply mf_hput14U; [exact KF7|]
                                     | unfold ZiStmtDU.ZI_TICKS; clear; lia| unfold GZCLOSE_TICKS_S; clear; lia].
        pose proof (vw_cur _ (di_wf _ DI6)) as (_ & X & _). exact X. }
       
      apply implMD_ret. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix' || idtac.
      eapply su14_w_putback.
      apply evt_done. cbn [fst snd].
      eapply (exit14U F d d7 m m7 sv _ _ st7 DSL_OK loc5);
        [exact FC7| unfold DSL_OK; lia| eexists; exact MC7| exact FRM7| |].
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR05|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans.
        * eapply SU_A15_lib.presSU_mono; [| exact PR56]. intros a X. left. exact X.
        * eapply SU_A15_lib.presSU_mono; [| exact PR67]. intros a X. left. exact X.
      + eapply mf_arm_frame; [exact MF07| unfold ARM_OUT_MAX, ARM_NOTES_MAX, ZiStmtDU.ZI_TICKS; gzt; lia].
    -  
      destruct OS as (RCN & MC5 & (ma & MSGP & MSGC)).
      destruct PVA as (A & -> & RBR). pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5).
      cbv beta iota.
       
      unfold SU14_NOTE. change AddrUS.f_dsl_note with note_siteGSU.P_DSL_NOTE_SU.
      eapply implMD_bind.
      { eapply (NOTE_G librep hp LR_FRAME LR_VM TW F (ac_sp F - 352) d5 st5 m5 c5 ZF14 _ [PAi14 wb; PAi14 plz; PAi14 (zr_rc zr)]
                  SU14_FMT [] (fr14U loc5 sv)).
        - exact AOK.
        - exact MC5.
        - exact FRM5.
        - rewrite FSZ; bnd.
        - exact SPD16.
        - bnd.
        - bnd.
        - cbn [u64s map app]. apply bytes_at_nil. exact SPDB.
        - exact s14U_fmt_static.
        - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.args_static app].
          split; [apply SU_A15_lib.arg_i_ofSU; exact WBI|]. split; [apply SU_A15_lib.arg_i_ofSU; exact PLI|].
          split; [apply SU_A15_lib.arg_i_ofSU; exact RCR| exact I].
        - try unfold DslZlib.nl; try unfold nl.
          apply U_zlines.zline_inf_new; [exact WBI| exact PLI| exact RCR].
        - apply s14U_fp_calls.
        - apply s14U_line_len.
        - apply s14U_line_bytes.
        - unfold zlength. cbn [Datatypes.length Z.of_nat]. bnd.
        - exact OB5.
        - exact FC. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FR6 & fc6 & m6 & -> & FC6 & Ed6
                       & MC6 & FRM6 & PR56 & MU56 & WM56).
      cbn [snd] in Ed6, MC6. subst d6.
      set (l1 := s "inf_new wb=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply s14U_line_len).
      assert (DI6 : dinv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5)) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_dinv; [clear - LL1; lia| exact OB5| exact DI5]).
      assert (MF56 : mf 1 d5 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5)) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [clear - LL1; lia| exact PC5]).
      assert (MF06 : mf (ZiStmtDU.ZI_TICKS + 1) d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5)).
      { eapply mf_trans; [exact MF05| exact MF56| unfold ZiStmtDU.ZI_TICKS; clear; lia| clear; lia]. }
      assert (OB6 : d_out_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5) + 239 < 2^63).
      { pose proof (mf_out_bytes _ _ _ MF06) as X. unfold ZiStmtDU.ZI_TICKS in X. clear - X RM3. lia. }
      assert (MSG6 : rw_cells psegsUS m6 (A + 16 + AddrUS.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]).
      { assert (MO : (AddrUS.o_z_stream__msg <=? 104) = true) by (vm_compute; reflexivity). apply Z.leb_le in MO.
        assert (MO0 : (0 <=? AddrUS.o_z_stream__msg) = true) by (vm_compute; reflexivity). apply Z.leb_le in MO0.
        assert (FST : ((addr! (AddrUS.d_stdout__buf + 0x8)) + 1024 <=? AddrUS.img_hi) = true) by (vm_compute; reflexivity). apply Z.leb_le in FST.
        assert (FST2 : (AddrUS.img_lo <=? AddrUS.d___stdout_FILE) = true) by (vm_compute; reflexivity). apply Z.leb_le in FST2.
        assert (FST3 : (AddrUS.img_lo <=? (addr! (AddrUS.d_stdout__buf + 0x8))) = true) by (vm_compute; reflexivity). apply Z.leb_le in FST3.
        assert (FST4 : (AddrUS.d___stdout_FILE + 232 <=? AddrUS.img_hi) = true) by (vm_compute; reflexivity). apply Z.leb_le in FST4.
        assert (IMGT : AddrUS.img_hi <= ATOP) by (clear - AL; cbn; lia).
        eapply rw_cells_transport; [exact MSGC| exact MU56| exact WM56|].
        unfold note_siteGSU.noteW_GSU. cbn [disjoint_from cells_size csize Z.of_nat].
        clear - ALO ALS AL AH BA1 BA2 BA3 BA4 BA5 MO MO0 FST FST2 FST3 FST4 IMGT EVO.
        repeat split; try exact I; lia. }
       
      assert (RCNZ : zr_rc zr <> 0) by (unfold Z_OK in RCN; exact RCN).
      rewrite (ret_pc_even SU14_RET_NOTE) by (unfold SU14_RET_NOTE; cbn; lia).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (su14_w_err _ (Z_to_bv 64 (zr_rc zr))).
      { rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
        clear - RCR RCNZ. Z.div_mod_to_equations. lia. }
      apply evt_done.
      unfold SU14_NOTE_MSG. change AddrUS.f_note_msg with note_msg_siteOSU.P_NOTE_MSG_SU.
      eapply implMD_bind.
      { eapply (NOTE_MSG librep hp LR_FRAME LR_VM TW F (ac_sp F - 352) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5) st6 m6 _ (zr_strm zr) (A + 16) ma
                  (fr14U loc5 sv)).
        - exact AOK.
        - exact MC6.
        - exact FRM6.
        - rewrite FSZ; bnd.
        - exact SPD16.
        - bnd.
        - bnd.
        - exact MSGP.
        - exact MSG6.
        - clear - BA2; Z.div_mod_to_equations; lia.
        - clear - BA1; lia.
        - clear - ALO BA4; lia.
        - exact OB6.
        - exact FC6. }
      cbv beta. intros [] d8 st8 ms8 PO8.
      destruct PO8 as (j0 & j1 & j2 & ja0 & ja1 & ja2 & ja3 & ja4 & ja5 & ja6 & ja7 & j3 & j4 & j5 & j6 & FR8 & fc8 & m8 & -> & FC8 & Ed8
                        & MC8 & FRM8 & PR68 & MU68 & WM68).
      cbn [snd] in Ed8, MC8. subst d8.
      set (l2 := note_msg_siteOSU.nm_linePSU (zr_strm zr)) in *.
      rewrite (ret_pc_even SU14_RET_MSG) by (unfold SU14_RET_MSG; cbn; lia).
      assert (LL2 : zlength l2 <= 239).
      { subst l2. unfold note_msg_siteOSU.nm_linePSU. destruct (zs_msg (zr_strm zr) =? _); [unfold zlength; cbn; clear; lia|].
        unfold zlength. rewrite length_firstn. clear; lia. }
      assert (MF08 : mf (ZiStmtDU.ZI_TICKS + 1 + 1) d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5))).
      { eapply mf_trans; [exact MF06| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [exact LL2|]
                         | unfold ZiStmtDU.ZI_TICKS; clear; lia| clear; lia].
        pose proof (vw_cur _ (di_wf _ DI6)) as (_ & X & _). exact X. }
       
      apply implMD_ret. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix' || idtac.
      eapply su14_w_msgback.
      apply evt_done. cbn [fst snd].
      eapply (exit14U F d _ m m8 sv _ _ st8 DSL_LIBERR loc5);
        [exact FC8| unfold DSL_LIBERR; lia| eexists; exact MC8| exact FRM8| |].
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR05|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans.
        * eapply SU_A15_lib.presSU_mono; [| exact PR56]. intros a X. left. exact X.
        * eapply SU_A15_lib.presSU_mono; [| exact PR68]. intros a X. left. exact X.
      + eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX, ZiStmtDU.ZI_TICKS; lia].
  Qed.

   
   
   
  Theorem inf_new_coreSU : ArmBudKSU.arm_stmtSUxK zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 14%N.
  Proof using DSL_FLAG GZS_LE HPUT INIT2 INIT_ KILL LR_ARENA LR_FA_READY LR_FRAME LR_VM MALLOC NEW_STREAM NOTE_G NOTE_MSG TW Z14S.
    unfold ArmBudKSU.arm_stmtSUxK.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SVC LOC -> -> FC _ GZR XK BLK.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
    assert (IMGT : AddrUS.img_hi <= ATOP) by (clear - AL; cbn; lia).
    pose proof (fr14U_size loc sv LSV) as FSZ.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    assert (SPD16 : (ac_sp F - 352) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (SPDB : 0 <= (ac_sp F - 352) <= 2^64) by (clear - ALO ALS AL AAB AB47; lia).
    assert (FRM : rw_cells psegsUS m (ac_sp F - 352) (fr14U loc sv)).
    { unfold fr14U. change (CB 248 loc :: map C8 sv) with ([CB 248 loc] ++ map C8 sv).
      apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact LOC| exact SVC]. }
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 14%N d) with (zstepS 14%N d).
    rewrite Z14S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_new.
    rewrite <- su14_entry_arm. unfold wz in *.
    pose proof MC as (LA & LBL & V0 & REL & WF & CH & SCR & HP & C6B & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    destruct (SU_A15_lib.u8_pre_ofSU hp F d st m c LA LBL AOK V0 REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (F1 & F2 & Frest).
    assert (PB : u8ro psegsUS m (mv_prog c) (to_bytes (d_prog d))) by (rewrite F1; unfold u8ro; exact PAY).
    assert (PLEN : mv_prog c + mv_prog_len c <= ac_lo F).
    { rewrite F1, F2. unfold zlength in *. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length. lia. }
    destruct (stk_split psegsUS m (ac_lo F) (ac_sp F - 352) (ac_sp F) ST ltac:(bnd)) as [STL STU].
     
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (EV1 & REL1 & WF1 & K1).
    pose proof K1 as (KP1 & _).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp (ac_pay F) (ac_cfg F) (snd (A26D.u8D d)) (set_pc c (U_u8.u8_pc c)) REL1 WF1) as (EV2 & REL2 & WF2 & K2).
    rewrite KP1 in EV2.
    pose proof K2 as (KP2 & _).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flag_sim hp (ac_pay F) (ac_cfg F) (snd (A26D.u8D (snd (A26D.u8D d))))
                (set_pc (set_pc c (U_u8.u8_pc c)) (U_u8.u8_pc (set_pc c (U_u8.u8_pc c)))) REL2 WF2) as (FV & REL3 & WF3 & K3).
    rewrite KP2, KP1 in FV, REL3.
    pose proof (U_u8.u8_val_range c (to_bytes (d_prog d))) as U8R1.
    pose proof (U_u8.u8_val_range (set_pc c (U_u8.u8_pc c)) (to_bytes (d_prog d))) as U8R2.
    eapply (SU_A15_lib.implMD_run_bindSU (DslPrimD.dsl_choice 8) (A26D.choiceD 8)); [intros st0; apply A26D.dsl_choice_run|].
    rewrite choice_u8_14U by discriminate. cbn [fst snd]. cbv beta.
    eapply (SU_A15_lib.implMD_run_bindSU (DslPrimD.dsl_choice 5) (A26D.choiceD 5)); [intros st0; apply A26D.dsl_choice_run|].
    rewrite choice_u8_14U by discriminate. cbn [fst snd]. cbv beta zeta.
    eapply (SU_A15_lib.implMD_run_bindSU DslPrimD.dsl_flag OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD); [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dsl_flag_run|].
    cbv beta.
    rewrite EV1, EV2.
    set (u1 := U_u8.u8_val c (to_bytes (d_prog d))) in *.
    set (c1 := set_pc c (U_u8.u8_pc c)) in *.
    set (u2 := U_u8.u8_val c1 (to_bytes (d_prog d))) in *.
    set (d1 := snd (A26D.u8D d)) in *.
    set (d2 := snd (A26D.u8D d1)) in *.
    set (c2 := set_pc c1 (U_u8.u8_pc c1)) in *.
    set (pl := fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD d2)) in *.
    set (d3 := snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD d2)) in *.
    set (c3 := dsl_flag_spec_r2.flag_vmc c2 (to_bytes (d_prog d))) in *.
    rewrite (wb_eq14U u1 u2 ltac:(lia) ltac:(lia)).
     
    assert (PS2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d d2) by (eapply prstep_trans14U; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d)| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d1)]).
    assert (MF2 : mf 0 d d2) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf d d2 PS2 RM1).
    assert (MF3 : mf 0 d2 d3) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD_mf d2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF2)).
    assert (MF03 : mf (0 + 0) d d3) by (eapply mf_trans; [exact MF2| exact MF3| lia..]).
    assert (DST3 : d_steps d3 = d_steps d)
      by exact (af_steps _ _ (mf_arm_frame (0 + 0) d d3 MF03 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    assert (DI3 : dinv d3) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD_dinv d2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv d d2 PS2 RM1 DI)).
    assert (KD3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d d3) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep_trans; [exact K1| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep_trans; [exact K2| exact K3]]).
    pose proof KD3 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply su14_w_entry. unfold SU14_U8. change AddrUS.f_dsl_u8 with U_u8.U_DSL_U8.
    eapply evt_cut; [eapply U_u8.dsl_u8_spec; [exact V0| exact PB| exact MEMI| exact PRE]|].
    cbv beta. intros ms1 (z11 & z12 & z13 & m1 & -> & MU1 & WM1 & MI1 & VA1 & PB1).
    rewrite (ret_pc_even SU14_RET_B1) by (unfold SU14_RET_B1; cbn; lia).
     
    eapply (su14_w_b1 _ u1); [exact U8R1|].
    pose proof (U_u8.u8_pre_next _ _ _ PRE) as PRE1.
    eapply evt_cut; [eapply U_u8.dsl_u8_spec; [exact VA1| exact PB1| exact MI1| exact PRE1]|].
    cbv beta. intros ms2 (y11 & y12 & y13 & m2 & -> & MU2 & WM2 & MI2 & VA2 & PB2).
    rewrite (ret_pc_even SU14_RET_B2) by (unfold SU14_RET_B2; cbn; lia).
     
    eapply (su14_w_b2 _ u2); [exact U8R2|].
    intros w11 w12.
    unfold SU14_FLAG. change AddrUS.f_dsl_flag with dsl_flag_spec_r2.U_DSL_FLAG.
    pose proof (U_u8.u8_pre_next _ _ _ PRE1) as PRE2.
    assert (FOK : dsl_flag_spec_r2.flag_ok c2).
    { pose proof REL2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                          & EB2 & ENB2).
      pose proof (vw_bits _ WF2) as RB. pose proof (vw_nbits _ WF2) as RNB. unfold dsl_flag_spec_r2.flag_ok. rewrite EB2, ENB2. lia. }
    set (W := [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F + SU_V_OFF + 576, ac_sp F + SU_V_OFF + 584);
               (ac_sp F - 352 - 16, ac_sp F - 352)]) in *.
    assert (MU02 : munch W m m2).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
        unfold sub_fp, W; cbn [outside]; intros x Hx; tauto. }
    assert (WM02 : wmono psegsUS m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
    assert (STL1 : stk psegsUS m1 (ac_lo F) (ac_sp F - 352)).
    { eapply stk_transport_disjoint; [exact STL| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [bnd| exact I]. }
    assert (STL2 : stk psegsUS m2 (ac_lo F) (ac_sp F - 352)).
    { eapply stk_transport_disjoint; [exact STL1| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [bnd| exact I]. }
    eapply evt_cut.
    { eapply (DSL_FLAG (ac_sp F - 352) (ac_sp F + SU_V_OFF) c2 (to_bytes (d_prog d)) (ac_lo F) m2 FR fc);
        [exact VA2| exact PB2| exact MI2| exact PRE2| exact FOK| exact STL2| bnd| bnd| exact PLEN]. }
    cbv beta. intros ms3 (x1' & x11' & x12' & x13' & m3 & -> & MU3 & WM3 & MI3 & VA3 & PB3 & STL3).
    rewrite (ret_pc_even SU14_RET_FL) by (unfold SU14_RET_FL; cbn; lia).
    rewrite <- FV.
     
    assert (MU03 : munch W m m3) by (eapply munch_trans; [exact MU02| exact MU3]).
    assert (WM03 : wmono psegsUS m m3) by (eapply wmono_trans; [exact WM02| exact WM3]).
    assert (WB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow, W. repeat constructor; cbn [fst snd]; bnd. }
    assert (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F)).
    { eapply stk_merge; [exact STL3| | bnd].
      eapply stk_transport_disjoint; [exact STU| exact MU03| exact WM03|]. unfold W. cbn [disjoint_from].
      split; [bnd| split; [bnd| split; [bnd| exact I]]]. }
    assert (MC3 : MemInvSUc librep hp F d3 st m3 c3).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d3 st m m3 W c c3 AOK MC MU03 WM03 WB MI3 ST3 VA3 REL3 WF3);
        try first [ reflexivity | exact KA | exact KH | exact KT | exact KB | exact KP | exact KC | exact KS | exact KN
                  | (rewrite DST3; apply Z.le_refl) ]. }
    assert (PR03 : presSU F (winArmSU F) m m3) by exact (presSU_w14U F st (LA ++ LBL) m m3 AOK HP MU03 WM03).
    assert (FRM3 : rw_cells psegsUS m3 (ac_sp F - 352) (fr14U loc sv)).
    { eapply rw_cells_transport; [exact FRM| exact MU03| exact WM03|]. rewrite FSZ. unfold W. cbn [disjoint_from].
      split; [bnd| split; [bnd| split; [bnd| exact I]]]. }
     
    eapply (su14_w_mode _ (u1 mod 8) (u2 mod 5) (Z_to_bv 64 (Z.b2z pl)));
      [pose proof (Z.mod_pos_bound u1 8 eq_refl); lia| pose proof (Z.mod_pos_bound u2 5 eq_refl); lia|].
    intros z11' z12'.
    apply evt_done.
     
    assert (FAR : rw_cells psegsUS m3 (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]]).
    { pose proof MC3 as (LA3 & LBL3 & _ & _ & _ & _ & _ & _ & _ & LR3 & _). exact (LR_FA_READY _ _ _ _ _ LR3). }
    assert (NSD : (16 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.ZALLOC_STACK <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in NSD.
    unfold SU14_NEW_STREAM. change AddrUS.f_new_stream with new_stream_siteA_r2.U_NEW_STREAM.
    eapply implMD_bind.
    { eapply (NEW_STREAM LR_FRAME LR_VM LR_ARENA MALLOC TW F d3 st m3 c3 (ac_sp F - 352) FR fc).
      - exact AOK.
      - exact MC3.
      - exact DI3.
      - exact FAR.
      - bnd.
      - bnd.
      - exact SPD16.
      - unfold SU14_RET_NS; vm_compute; reflexivity.
      - exact FC. }
    cbv beta. intros ok d4 st4 ms4 PO4.
    destruct PO4 as (q0 & q1 & q2 & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & q3 & q4 & q5 & q6 & m4 & -> & SO4 & KEEP4 & PR4 & RES4).
    rewrite (ret_pc_even SU14_RET_NS) by (unfold SU14_RET_NS; cbn; lia).
    assert (FRM4 : rw_cells psegsUS m4 (ac_sp F - 352) (fr14U loc sv)) by (apply KEEP4; [exact FRM3| lia| rewrite FSZ; bnd]).
    assert (PR04 : presSU F (winArmSU F) m m4).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR03|]. eapply SU_A15_lib.presSU_mono; [| exact PR4]. intros a X. left. exact X. }
    destruct ok.
    2: {  
      destruct RES4 as (ED4 & A0 & MC4). subst d4. rewrite A0. cbn [negb].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply su14_w_null.
      apply evt_done. cbn beta iota zeta.
      apply implMD_ret. apply evt_done.
      eapply (exit14U F d d3 m m4 sv _ _ st4 DSL_SKIP loc);
        [exact FC| unfold DSL_SKIP; lia| exists c3; exact MC4| exact FRM4| exact PR04|].
      eapply mf_arm_frame; [exact MF03| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]. }
     
    destruct RES4 as (p & A & ED4 & A0 & RB & LIVE & MC4 & FZ). rewrite A0. cbn [negb].
    pose proof MC4 as (LA4 & LBL4 & V4 & REL4 & WF4 & _).
    assert (DI4 : dinv d4) by (rewrite ED4; apply zgrant_dinv14U; [exact DI3| rewrite <- ED4; exact WF4| lia]).
    assert (EAN4 : d_alloc_n d4 = d_alloc_n d3) by (rewrite ED4; reflexivity).
    assert (I2D : (inflateInit2_siteOSU.INFLATEINIT2_DEPTH_SU <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in I2D.
    assert (I1D : (inflateInit__siteOSU.INFLATEINIT__DEPTH_SU <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in I1D.
    assert (AN0 : 0 <= d_alloc_n d4) by exact (proj1 (vw_alloc_n _ (di_wf _ DI4))).
    assert (ANB : d_alloc_n d4 + ZiStmtDU.ZI_TICKS < 2^31) by (unfold ZiStmtDU.ZI_TICKS in *; rewrite EAN4, KN; lia).
    assert (EA4' : exists (pp : bptr) (tl : list (bptr * Z)), d_arena d4 = (pp, 128) :: tl) by (exists p, (d_arena d3); rewrite ED4; reflexivity).
    assert (PVA : A + 16 = mv_arena (zalloc_siteA_r2.zgrow_c c3 A (16 + 112)) + 16) by reflexivity.
    assert (PVR : 0 <= A + 16 < 2^64) by (clear - RB AH; unfold rblock_range in RB; lia).
    assert (PVN : A + 16 <> 0) by (clear - RB; unfold rblock_range in RB; lia).
    assert (PC3 : d_pc d3 <= d_fe d3) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF3).
    assert (MF34 : mf 0 d3 d4) by (rewrite ED4; apply zgrant_mf14U; exact PC3).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    destruct pl eqn:PLE.
    +  
      eapply (su14_w_i1 _ (A + 16)); [exact PVR| exact PVN| vm_compute; congruence|].
      apply evt_done. cbn beta iota zeta.
      unfold SU14_INIT_. change AddrUS.f_inflateInit_ with inflateInit__siteOSU.U_INFLATEINIT__SU.
      eapply implMD_bind.
      { eapply (INIT_ F d4 st4 m4 (zalloc_siteA_r2.zgrow_c c3 A (16 + 112)) (A + 16) (ac_sp F - 352) (fr14U loc sv)).
        - exact AOK.
        - exact MC4.
        - exact DI4.
        - exact FRM4.
        - rewrite FSZ; bnd.
        - exact SPD16.
        - bnd.
        - bnd.
        - exact (vw_sched32 _ (di_wf _ DI4)).
        - exact AN0.
        - exact ANB.
        - exact (vw_cfg _ (di_wf _ DI4)).
        - exact (di_ids _ DI4).
        - exact EA4'.
        - exact PVA.
        - exact FZ.
        - unfold SU14_RET_I1; vm_compute; reflexivity.
        - exact FC.
        - reflexivity.
        - apply f_equal. unfold SU14_ZVER. vm_compute. reflexivity.
        - reflexivity. }
      cbv beta. intros [os zr] d5 st5 ms5 PO5.
      destruct PO5 as (u0 & u3 & u4 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u5 & u6 & u7 & u8 & FR5 & fc5 & m5 & nb & -> & FC5 & RC5
                       & ED5 & AN5 & NB5 & ND5 & PR5 & FRM5 & OS5).
      rewrite (ret_pc_even SU14_RET_I1) by (unfold SU14_RET_I1; cbn; lia).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (su14_w_n1 _ (Z_to_bv 64 (zr_rc zr))).
      apply evt_done.
       
      pose proof ANB as ANB'. unfold ZiStmtDU.ZI_TICKS in AN5, ANB'.
      assert (DI5 : dinv d5)
        by (rewrite ED5; apply dinv_init14U; [exact DI4| clear - AN5; lia| clear - AN5 ANB'; lia| exact NB5| exact ND5]).
      assert (PRA5 : presSU F (winArmSU F) m m5).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR04|]. eapply SU_A15_lib.presSU_mono; [| exact PR5]. intros a []. }
      assert (MF45 : mf ZiStmtDU.ZI_TICKS d4 d5).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF34) as PCFE4. rewrite ED5. apply mf_init14U; [exact PCFE4|].
        unfold ZiStmtDU.ZI_TICKS. clear - AN5. lia. }
      assert (MF05 : mf ZiStmtDU.ZI_TICKS d d5).
      { eapply mf_mono; [eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF34| lia..]| exact MF45| ..]| ];
          unfold ZiStmtDU.ZI_TICKS; lia. }
      change (Z.b2z true) with 1.
      eapply (mid14U F d m sv d5 st5 m5 _ loc 15 1 (A + 16) os zr);
        first [ exact AOK| exact ROOM| exact DI5| exact LSV| exact FC5| exact FRM5| exact PRA5| exact XK| exact MF05| exact RC5
              | exact OS5
              | (destruct os as [ist|]; [exact OS5| destruct OS5 as (RN & _ & MN & XN); split; [exact RN| split; [exact MN| exact XN]]])
              | (clear; lia)
              | (right; reflexivity)
              | (exists A; split; [reflexivity| exact RB])
              | (clear - RB AH; unfold rblock_range in RB; lia)
              ].
    +  
      eapply (su14_w_i2 _ (A + 16)); [exact PVR| exact PVN| vm_compute; reflexivity|].
      apply evt_done. cbn beta iota zeta.
      set (wbm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.iwb_of (8 + u1 mod 8) (Z.to_N (u2 mod 5))) in *.
      assert (WBR : -15 <= wbm <= 47) by (apply wb_range14U; pose proof (Z.mod_pos_bound u1 8 eq_refl); lia).
      assert (WBR2 : -2^31 <= wbm < 2^31) by (clear - WBR; lia).
      unfold SU14_INIT2. change AddrUS.f_inflateInit2_ with ZiStmtDU.U_INFLATEINIT2_.
      eapply implMD_bind.
      { eapply (INIT2 F d4 st4 m4 (zalloc_siteA_r2.zgrow_c c3 A (16 + 112)) (A + 16) wbm (ac_sp F - 352) (fr14U loc sv)).
        - exact AOK.
        - exact MC4.
        - exact DI4.
        - exact FRM4.
        - rewrite FSZ; bnd.
        - exact SPD16.
        - bnd.
        - bnd.
        - exact (vw_sched32 _ (di_wf _ DI4)).
        - exact AN0.
        - exact ANB.
        - exact (vw_cfg _ (di_wf _ DI4)).
        - exact (di_ids _ DI4).
        - exact EA4'.
        - exact PVA.
        - exact FZ.
        - exact WBR2.
        - unfold SU14_RET_I2; vm_compute; reflexivity.
        - exact FC.
        - reflexivity.
        - reflexivity.
        - apply f_equal. unfold SU14_ZVER. vm_compute. reflexivity.
        - reflexivity. }
      cbv beta. intros [os zr] d5 st5 ms5 PO5.
      destruct PO5 as (u0 & u3 & u4 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u5 & u6 & u7 & u8 & FR5 & fc5 & m5 & nb & -> & FC5 & RC5
                       & ED5 & AN5 & NB5 & ND5 & PR5 & FRM5 & OS5).
      rewrite (ret_pc_even SU14_RET_I2) by (unfold SU14_RET_I2; cbn; lia).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (su14_w_n2 _ (Z_to_bv 64 (zr_rc zr))).
      apply evt_done.
       
      pose proof ANB as ANB'. unfold ZiStmtDU.ZI_TICKS in AN5, ANB'.
      assert (DI5 : dinv d5)
        by (rewrite ED5; apply dinv_init14U; [exact DI4| clear - AN5; lia| clear - AN5 ANB'; lia| exact NB5| exact ND5]).
      assert (PRA5 : presSU F (winArmSU F) m m5).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR04|]. eapply SU_A15_lib.presSU_mono; [| exact PR5]. intros a []. }
      assert (MF45 : mf ZiStmtDU.ZI_TICKS d4 d5).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF34) as PCFE4. rewrite ED5. apply mf_init14U; [exact PCFE4|].
        unfold ZiStmtDU.ZI_TICKS. clear - AN5. lia. }
      assert (MF05 : mf ZiStmtDU.ZI_TICKS d d5).
      { eapply mf_mono; [eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF34| lia..]| exact MF45| ..]| ];
          unfold ZiStmtDU.ZI_TICKS; lia. }
      change (Z.b2z false) with 0.
      eapply (mid14U F d m sv d5 st5 m5 _ loc wbm 0 (A + 16) os zr);
        first [ exact AOK| exact ROOM| exact DI5| exact LSV| exact FC5| exact FRM5| exact PRA5| exact XK| exact MF05| exact RC5
              | exact WBR
              | exact OS5
              | (destruct os as [ist|]; [exact OS5| destruct OS5 as (RN & _ & MN & XN); split; [exact RN| split; [exact MN| exact XN]]])
              | (left; reflexivity)
              | (exists A; split; [reflexivity| exact RB])
              | (clear - RB AH; unfold rblock_range in RB; lia)
              ].
  Qed.

   
  Theorem SU_A14_proof : SU_A14.SU_A14_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK14S BKK14S DSL_FLAG GZS_LE HPUT INIT2 INIT_ KILL LR_ARENA LR_FA_READY LR_FRAME LR_VM MALLOC NEW_STREAM NOTE_G
              NOTE_MSG TW Z14S.
    unfold SU_A14.SU_A14_stmt.
    exact (ArmBudKSU.arm_stmtSUxB_ofK0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 14%N
             inf_new_coreSU BK14S BKK14S).
  Qed.
End ArmSU14.
