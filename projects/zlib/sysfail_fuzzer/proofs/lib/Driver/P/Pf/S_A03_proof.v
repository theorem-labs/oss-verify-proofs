(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require U_zlinesD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface P_fr_lib Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_hnO PA_model PA_lib ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require zinl_mallocO_r2 zinl_grantO_r2 LibRepGrant_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require flag_siteS new_stream_siteS kill_stmtS hput_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require zalloc_siteAS deflateInit2_siteOS note_siteGS note_msg_siteOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A03_rows.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A15_lib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A03.       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS.                                                      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 


Section ExitKitPres3.
  Context {rc : runConstT}.
  Lemma exit_kitP_presS3 : forall F (W : Z -> Prop) (m m' : word -> option byte),
    presS F W m m' -> ExitKitP.exit_kitP m -> ExitKitP.exit_kitP m'.
  Proof using.
    intros F W m m' PR K. apply (ExitKitP.exit_kitP_frame m m' K).
    intros a Ha HC. apply PR; [exact Ha|].
    destruct (ExitKitP.exit_kit_cells_imgP a HC) as (H1 & H2 & H3 & H4 & H5).
    unfold pclientS. right; right. split; [unfold GLOBALS_TOP; lia|].
    unfold plib_wS. intros [X|[X|[X|X]]]; contradiction.
  Qed.
End ExitKitPres3.

Lemma s3_entry_arm : S3_ENTRY = S_ARM_ENTRY 3.
Proof. vm_compute. reflexivity. Qed.
Lemma s3_exit_depi : S3_EXIT = S_DEPI.
Proof. vm_compute. reflexivity. Qed.

 
Lemma rw_cells_nil3S : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
Lemma cells_size_map_C8_3S : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. lia. Qed.

 
Lemma s3_set_pc2 : forall v a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros v a b. destruct v; reflexivity. Qed.
Lemma s3_u8_val0 : forall v P, u8_val v P = s3_byte v P 0.
Proof. intros v P. unfold u8_val, s3_byte. rewrite Z.add_0_r. reflexivity. Qed.
Lemma s3_u8_pc0 : forall v, mv_pc v <= mv_frame_end v -> u8_pc v = s3_pc v 1.
Proof. intros v H. unfold u8_pc, s3_pc. destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)); lia. Qed.
Lemma s3_u8_val : forall v P k, 0 <= k -> mv_pc v <= mv_frame_end v -> u8_val (set_pc v (s3_pc v k)) P = s3_byte v P k.
Proof.
  intros v P k K0 H. unfold u8_val, s3_byte, s3_pc. vmcbn.
  destruct (Z.ltb_spec (mv_pc v + k) (mv_frame_end v)) as [LT|GE].
  - rewrite Z.min_l by lia. replace (mv_pc v + k <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
  - rewrite Z.min_r by lia. rewrite Z.ltb_irrefl. reflexivity.
Qed.
Lemma s3_u8_pc : forall v k, 0 <= k -> mv_pc v <= mv_frame_end v -> u8_pc (set_pc v (s3_pc v k)) = s3_pc v (k + 1).
Proof.
  intros v k K0 H. unfold u8_pc, s3_pc. vmcbn.
  destruct (Z.ltb_spec (Z.min (mv_pc v + k) (mv_frame_end v)) (mv_frame_end v)); lia.
Qed.
Lemma s3_pre_next : forall vA v P n, 0 <= n -> u8_pre vA v P -> u8_pre vA (set_pc v (s3_pc v n)) P.
Proof.
  intros vA v P n N0 (WF & AL & VP & VB & PL & LE & FE & PP & SEP).
  assert (R : mv_pc v <= s3_pc v n <= mv_frame_end v) by (unfold s3_pc; lia).
  split. { destruct WF; split; cbn; try assumption. unfold zu64 in *. lia. }
  cbn. repeat split; try assumption; lia.
Qed.
 
Lemma s3_nodup_app3 {X} (l1 l2 : list X) : List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> In x l2 -> False) -> List.NoDup (l1 ++ l2).
Proof.
  revert l2. induction l1 as [|a l IH]; intros l2 N1 N2 D; [exact N2|]. inversion N1 as [|? ? Hn N1']; subst. cbn [app]. constructor.
  - intros Hin. apply in_app_or in Hin as [Hin|Hin]; [exact (Hn Hin)| exact (D a (or_introl eq_refl) Hin)].
  - apply IH; [exact N1'| exact N2|]. intros x Hx Hy. exact (D x (or_intror Hx) Hy).
Qed.
Lemma s3_if_b2z : forall (k : bool) (T : Type) (a b : T), (if Z.b2z k =? 0 then a else b) = (if k then b else a).
Proof. intros [|] T a b; reflexivity. Qed.
Lemma s3_land7 : forall b, 0 <= b -> Z.land b 7 = b mod 8.
Proof. intros b H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma s3_wb_eq : forall b3 b4 : Z, 0 <= b3 < 256 -> 0 <= b4 < 256 ->
  ZArmsGen.wb_of (8 + b3 mod 8) (Z.to_N b4 mod 3)%N
  = (if b4 mod 3 =? 0 then Z.land b3 7 + 8 else if b4 mod 3 =? 1 then -8 + - Z.land b3 7 else Z.land b3 7 + 24).
Proof.
  intros b3 b4 R3 R4. rewrite (s3_land7 b3) by lia. unfold ZArmsGen.wb_of.
  replace (Z.to_N b4 mod 3)%N with (Z.to_N (b4 mod 3)) by (rewrite Z2N.inj_mod by lia; reflexivity).
  pose proof (Z.mod_pos_bound b4 3 eq_refl) as M3.
  remember (b4 mod 3) as w eqn:Ew. clear Ew. remember (b3 mod 8) as b eqn:Eb. clear Eb.
  assert (W : w = 0 \/ w = 1 \/ w = 2) by lia. destruct W as [E|[E|E]]; subst w; cbn; lia.
Qed.
Lemma s3_ranges : forall v P, -2 <= s3_level v P <= 9 /\ -15 <= s3_wb v P <= 31 /\ 0 <= s3_ml v P <= 10 /\ 0 <= s3_st v P <= 5.
Proof.
  intros v P.
  assert (BR : forall k, 0 <= s3_byte v P k < 256).
  { intros k. unfold s3_byte. destruct (mv_pc v + k <? mv_frame_end v); [apply zbyte_at_range| lia]. }
  pose proof (BR 0) as B0. pose proof (BR 1) as B1. pose proof (BR 2) as B2. pose proof (BR 3) as B3.
  unfold s3_level, s3_wb, s3_ml, s3_st, s3_bs, s3_wrap.
  rewrite (s3_land7 (s3_byte v P 3)) by lia.
  pose proof (Z.mod_pos_bound (s3_byte v P 0) 12 eq_refl). pose proof (Z.mod_pos_bound (s3_byte v P 1) 11 eq_refl).
  pose proof (Z.mod_pos_bound (s3_byte v P 2) 6 eq_refl). pose proof (Z.mod_pos_bound (s3_byte v P 3) 8 eq_refl).
  split; [lia|]. split; [| split; lia].
  destruct (s3_byte v P 4 mod 3 =? 0); [lia|]. destruct (s3_byte v P 4 mod 3 =? 1); lia.
Qed.
Lemma s3_init_eq : forall (plain : bool) level wb0 ml st0,
  ZHooksD.zliftD raw_malloc raw_free (T:=DslZlibS.zt) (H:=DslZlibS.zobj) ZHooksD.req_fa ZHooksD.G0
    (fun hk => if plain then Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY
               else Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED (if plain then 15 else wb0) ml st0)
  = ZHooksD.zliftD raw_malloc raw_free (T:=DslZlibS.zt) (H:=DslZlibS.zobj) ZHooksD.req_fa ZHooksD.G0
    (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED
                 (if plain then 15 else wb0) (if plain then 8 else ml) (if plain then 0 else st0)).
Proof. intros [|] level wb0 ml st0; reflexivity. Qed.

 
Definition s3_line (level wb ml st0 pl rcv : Z) : list Z :=
  s"def_new lvl=" ++ sdecZ level ++ s" wb=" ++ sdecZ wb ++ s" ml=" ++ sdecZ ml ++ s" st=" ++ sdecZ st0
  ++ s" plain=" ++ sdecZ pl ++ s" rc=" ++ sdecZ rcv ++ nl.
Lemma s3_line_len : forall a b c e f g, 1 <= zlength (s3_line a b c e f g) <= 239.
Proof.
  intros a b c e f g. unfold s3_line, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length a) as L1. pose proof (PA_model.sdecZ_length b) as L2. pose proof (PA_model.sdecZ_length c) as L3.
  pose proof (PA_model.sdecZ_length e) as L4. pose proof (PA_model.sdecZ_length f) as L5. pose proof (PA_model.sdecZ_length g) as L6.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6.
  generalize dependent (sdecZ a). generalize dependent (sdecZ b). generalize dependent (sdecZ c). generalize dependent (sdecZ e).
  generalize dependent (sdecZ f). generalize dependent (sdecZ g). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma s3_line_bytes : forall a b c e f g, Forall (fun ch => 0 <= ch < 256) (s3_line a b c e f g).
Proof.
  intros a b c e f g. unfold s3_line, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma s3_fmt_static : Pf_iface.fmt_static S3_FMT ZF_def_new_lvl = true.
Proof. vm_compute. reflexivity. Qed.
Lemma s3_fp_calls : forall a b c e f g, fp_calls (length ZF_def_new_lvl) ZF_def_new_lvl [PA_i a; PA_i b; PA_i c; PA_i e; PA_i f; PA_i g] = [].
Proof. intros a b c e f g. vm_compute. reflexivity. Qed.

 
Lemma upd_pr_upd3S : forall (d : DS) p1 r1 p2 r2, PA_model.upd_pr (PA_model.upd_pr d p1 r1) p2 r2 = PA_model.upd_pr d p2 r2.
Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_pc3S : forall (d : DS) p r, d_pc (PA_model.upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rng3S : forall (d : DS) p r, d_rng (PA_model.upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_fe3S : forall (d : DS) p r, d_fe (PA_model.upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma prstep_trans3S : forall d1 d2 d3, PA_model.prstep d1 d2 -> PA_model.prstep d2 d3 -> PA_model.prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_upd3S.
  rewrite upd_pr_pc3S, upd_pr_fe3S in B2. rewrite upd_pr_rng3S in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.

 
Lemma zgrant_mf3S : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (zinl_mallocO_r2.zgrant d p t).
Proof.
  intros d p t LE. unfold zinl_mallocO_r2.zgrant. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.
Lemma zgrow_wf3S : forall (d : DS) p t, vm_wf d -> 0 <= t -> d_live d + t <= 4194304 -> vm_wf (zinl_mallocO_r2.zgrant d p t).
Proof. intros d p t WF T0 TL. destruct WF; constructor; unfold zinl_mallocO_r2.zgrant; PA_fr_lib.dvcbn; try assumption. lia. Qed.
Lemma zgrant_fields3S : forall (d : DS) p t,
  d_arena (zinl_mallocO_r2.zgrant d p t) = (p, t) :: d_arena d /\ d_h (zinl_mallocO_r2.zgrant d p t) = d_h d
  /\ d_t (zinl_mallocO_r2.zgrant d p t) = d_t d /\ d_blocks (zinl_mallocO_r2.zgrant d p t) = d_blocks d
  /\ d_prog (zinl_mallocO_r2.zgrant d p t) = d_prog d /\ d_cfg (zinl_mallocO_r2.zgrant d p t) = d_cfg d
  /\ d_sched32 (zinl_mallocO_r2.zgrant d p t) = d_sched32 d /\ d_alloc_n (zinl_mallocO_r2.zgrant d p t) = d_alloc_n d
  /\ d_live (zinl_mallocO_r2.zgrant d p t) = d_live d + t /\ d_pc (zinl_mallocO_r2.zgrant d p t) = d_pc d
  /\ d_fe (zinl_mallocO_r2.zgrant d p t) = d_fe d /\ d_out_bytes (zinl_mallocO_r2.zgrant d p t) = d_out_bytes d.
Proof. intros d p t. unfold zinl_mallocO_r2.zgrant. PA_fr_lib.dvcbn. repeat split; reflexivity. Qed.
Lemma zgrant_dinv3S : forall (d : DS) p t, dinv d -> 16 <= t <= 16 + 65536 -> d_live d + t <= 4194304 -> dinv (zinl_mallocO_r2.zgrant d p t).
Proof.
  intros d p t [W L A H0 HB HI] T TL. pose proof (vw_live _ W) as RL.
  constructor; unfold zinl_mallocO_r2.zgrant; PA_fr_lib.dvcbn; try assumption.
  - apply zgrow_wf3S; [exact W| lia| exact TL].
  - rewrite L. change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)). cbn [snd]. lia.
  - constructor; [cbn; lia| exact A].
Qed.
Lemma s3_wf_init : forall (d : DS) bl a, vm_wf d -> 0 <= a < 2^31 -> vm_wf (sd_alloc_n (sd_blocks d bl) a).
Proof. intros d bl a W A0. destruct W; constructor; cbn; assumption. Qed.
Lemma s3_mf_init : forall (d : DS) bl a, vm_wf d -> d_alloc_n d <= a <= d_alloc_n d + 5 -> mf 5 d (sd_alloc_n (sd_blocks d bl) a).
Proof.
  intros d bl a W A0. pose proof (vw_cur _ W) as C. pose proof (vw_out_written _ W) as O.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.


Lemma s3_mf_hput : forall (dA dk : DS) slot X, kill_frame_gz (hclr slot (snd (HdropModelS.u8DS dA))) dk -> d_pc dA <= d_fe dA ->
  mf GZCLOSE_TICKS_S dA (sd_h dk X).
Proof.
  intros dA dk slot X [E _ T] PC.
  pose proof (PA_model.prstep_mf _ _ (PA_model.u8D_prstep dA) PC) as M.
  replace GZCLOSE_TICKS_S with (0 + GZCLOSE_TICKS_S) by reflexivity.
  eapply mf_trans; [exact M| | lia| unfold GZCLOSE_TICKS_S; lia].
  change (HdropModelS.u8DS dA) with (u8D dA) in E, T.
  destruct M. rewrite E. unfold hclr in *. cbn in T |- *.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

Section Arm3S.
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
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_FA_READY : LR_FA_READY_lawS librep.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis FLAG : flag_siteS.P_dsl_flag_S_stmt.                                                               
  Hypothesis ZALLOC : zalloc_siteAS.zalloc_siteAS_stmt librep hp.                                                    
  Hypothesis NEW_STREAM : new_stream_siteS.new_stream_siteS_stmt librep hp.                                           
  Hypothesis DINIT2 : deflateInit2_siteOS.deflateInit2_siteOS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.    
  Hypothesis NOTE : note_siteGS.note_siteGS_stmt.                                                                    
  Hypothesis MSG : note_msg_siteOS.note_msg_siteOS_stmt.                                 
  Hypothesis HPUT_S : hput_siteS.hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.                                 
  Hypothesis Z3S : zstepS 3%N = ZArmsGen.op_def_new raw_malloc raw_free ps_so set_so_ps.                             
  Hypothesis BK3S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 3%N.
  Hypothesis BKK3S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 3%N.

   
  Lemma s3_choices_sim : forall (PAY CFG : Z) (d : DS) (c : vmc), vm_rel hp PAY CFG d c -> vm_wf d -> mv_pc c <= mv_frame_end c ->
    let P := to_bytes (d_prog d) in
    let d5 := snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d))))))))) in
    vm_rel hp PAY CFG d5 (set_pc c (s3_pc c 5)) /\ vm_wf d5 /\ PA_model.dkeep d d5 /\ PA_model.prstep d d5
    /\ -2 + Z.of_N (fst (choiceD 12 d)) = s3_level c P
    /\ Z.of_N (fst (choiceD 11 (snd (choiceD 12 d)))) = s3_ml c P
    /\ Z.of_N (fst (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d)))))) = s3_st c P
    /\ ZArmsGen.wb_of (8 + Z.of_N (fst (choiceD 8 (snd (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d)))))))))
                      (fst (choiceD 3 (snd (choiceD 8 (snd (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d)))))))))) = s3_wb c P.
  Proof using.
    intros PAY CFG d c REL WF PCFE P. cbv zeta.
    assert (STEP : forall (n : N) (dd : DS) cc, vm_rel hp PAY CFG dd cc -> vm_wf dd -> d_prog dd = d_prog d -> (n =? 0)%N = false ->
              fst (choiceD n dd) = (Z.to_N (u8_val cc P) mod n)%N /\ vm_rel hp PAY CFG (snd (choiceD n dd)) (set_pc cc (u8_pc cc))
              /\ vm_wf (snd (choiceD n dd)) /\ PA_model.dkeep dd (snd (choiceD n dd)) /\ PA_model.prstep dd (snd (choiceD n dd))
              /\ d_prog (snd (choiceD n dd)) = d_prog d).
    { intros n dd cc R W EP Hn. pose proof (PA_model.u8_sim hp PAY CFG dd cc R W) as (A & R1 & W1 & K1). pose proof (PA_model.u8D_prstep dd) as PS.
      unfold choiceD. destruct (u8D dd) as [b d1]. cbn [fst snd] in *. rewrite Hn. subst P. rewrite <- EP, A.
      split; [reflexivity|]. split; [exact R1|]. split; [exact W1|]. split; [exact K1|]. split; [exact PS|]. destruct K1 as [X _]. congruence. }
    destruct (STEP 12%N d c REL WF eq_refl eq_refl) as (F1 & R1 & W1 & K1 & S1 & E1).
    rewrite (s3_u8_pc0 c PCFE) in R1. rewrite (s3_u8_val0 c P) in F1.
    destruct (STEP 11%N _ _ R1 W1 E1 eq_refl) as (F2 & R2 & W2 & K2 & S2 & E2).
    rewrite s3_set_pc2, (s3_u8_pc c 1) in R2 by lia. rewrite (s3_u8_val c P 1) in F2 by lia. change (1 + 1) with 2 in R2.
    destruct (STEP 6%N _ _ R2 W2 E2 eq_refl) as (F3 & R3 & W3' & K3 & S3 & E3).
    rewrite s3_set_pc2, (s3_u8_pc c 2) in R3 by lia. rewrite (s3_u8_val c P 2) in F3 by lia. change (2 + 1) with 3 in R3.
    destruct (STEP 8%N _ _ R3 W3' E3 eq_refl) as (F4 & R4 & W4 & K4 & S4 & E4).
    rewrite s3_set_pc2, (s3_u8_pc c 3) in R4 by lia. rewrite (s3_u8_val c P 3) in F4 by lia. change (3 + 1) with 4 in R4.
    destruct (STEP 3%N _ _ R4 W4 E4 eq_refl) as (F5 & R5 & W5 & K5 & S5 & E5).
    rewrite s3_set_pc2, (s3_u8_pc c 4) in R5 by lia. rewrite (s3_u8_val c P 4) in F5 by lia. change (4 + 1) with 5 in R5.
    rewrite F1, F2, F3, F4, F5.
    assert (BR : forall k, 0 <= s3_byte c P k < 256).
    { intros k. unfold s3_byte. destruct (mv_pc c + k <? mv_frame_end c); [apply zbyte_at_range| lia]. }
    pose proof (BR 0) as B0. pose proof (BR 1) as B1. pose proof (BR 2) as B2. pose proof (BR 3) as B3. pose proof (BR 4) as B4.
    split; [exact R5|]. split; [exact W5|].
    split; [eapply PA_model.dkeep_trans; [exact K1| eapply PA_model.dkeep_trans; [exact K2| eapply PA_model.dkeep_trans; [exact K3| eapply PA_model.dkeep_trans; [exact K4| exact K5]]]]|].
    split; [eapply prstep_trans3S; [exact S1| eapply prstep_trans3S; [exact S2| eapply prstep_trans3S; [exact S3| eapply prstep_trans3S; [exact S4| exact S5]]]]|].
    rewrite !N2Z.inj_mod, !Z2N.id by lia. cbn [Z.of_N].
    unfold s3_level, s3_ml, s3_st, s3_wb, s3_bs, s3_wrap.
    split; [rewrite Z.add_comm; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    apply s3_wb_eq; [exact B3| exact B4].
  Qed.

   
  Theorem s3_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 3%N.
  Proof using LR_FRAME LR_VM LR_FA_READY TW FLAG ZALLOC NEW_STREAM DINIT2 NOTE MSG HPUT_S Z3S.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM _ GR EXK.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in ALO, AAB.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 3%N d) with (zstepS 3%N d).
    rewrite Z3S. unfold ZArmsGen.op_def_new.
    rewrite <- s3_entry_arm. unfold wz in *.
    pose proof PA_fr_lib.S_V_OFF_val as EVO.
    assert (SPD16 : (ac_sp F - S_DS_FRAME) mod 16 = 0) by (unfold S_DS_FRAME; rewrite Zminus_mod, A16; reflexivity).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof (PA_lib.u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & Erest).
    set (P := to_bytes (d_prog d)) in *.
    assert (PB : u8ro psegsS m (mv_prog c) P) by (rewrite E1; exact PAY).
    assert (PCFE : mv_pc c <= mv_frame_end c) by (destruct PRE as (_ & _ & _ & _ & _ & X & _); exact X).
     
    eapply (PA_lib.implMD_run_bind (DslPrimD.dsl_choice 12) (choiceD 12)); [intros st0; apply dsl_choice_run|]. cbv beta.
    eapply (PA_lib.implMD_run_bind (DslPrimD.dsl_choice 11) (choiceD 11)); [intros st0; apply dsl_choice_run|]. cbv beta.
    eapply (PA_lib.implMD_run_bind (DslPrimD.dsl_choice 6) (choiceD 6)); [intros st0; apply dsl_choice_run|]. cbv beta.
    eapply (PA_lib.implMD_run_bind (DslPrimD.dsl_choice 8) (choiceD 8)); [intros st0; apply dsl_choice_run|]. cbv beta.
    eapply (PA_lib.implMD_run_bind (DslPrimD.dsl_choice 3) (choiceD 3)); [intros st0; apply dsl_choice_run|]. cbv beta zeta.
    pose proof (s3_choices_sim (ac_pay F) (ac_cfg F) d c REL WF PCFE) as CS. cbv zeta in CS. fold P in CS.
    destruct CS as (REL5 & WF5 & K05 & PS05 & EQL & EQM & EQS & EQW).
    remember (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d)))))))))) as d5 eqn:ED5.
    set (lvlM := -2 + Z.of_N (fst (choiceD 12 d))) in *.
    set (mlM := Z.of_N (fst (choiceD 11 (snd (choiceD 12 d))))) in *.
    set (stM := Z.of_N (fst (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d))))))) in *.
    set (wbM := ZArmsGen.wb_of (8 + Z.of_N (fst (choiceD 8 (snd (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d)))))))))
                               (fst (choiceD 3 (snd (choiceD 8 (snd (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d))))))))))) in *.
    set (c5 := set_pc c (s3_pc c 5)) in *.
    assert (PRE5 : u8_pre (ac_sp F + S_V_OFF) c5 P) by (subst c5; apply s3_pre_next; [lia| exact PRE]).
    pose proof REL5 as (_ & _ & EPC5 & _ & EFE5 & _).
    assert (PC5 : d_pc d5 <= d_fe d5).
    { rewrite <- EPC5, <- EFE5. destruct PRE5 as (_ & _ & _ & _ & _ & X & _). exact X. }
    assert (DI5 : dinv d5) by (eapply PA_model.prstep_dinv; [exact PS05| exact RM1| exact DI]).
    assert (MF05 : mf 0 d d5) by (apply PA_model.prstep_mf; [exact PS05| exact RM1]).
     
    pose proof K05 as (K5P & _).
    eapply (PA_lib.implMD_run_bind DslPrimD.dsl_flag PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|].
    pose proof (PA_model.flag_sim hp (ac_pay F) (ac_cfg F) d5 c5 REL5 WF5) as (KF6 & REL6 & WF6 & K6). rewrite K5P in KF6, REL6. fold P in KF6, REL6.
    assert (FOK5 : flag_ok c5).
    { pose proof REL5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
      pose proof (vw_bits _ WF5) as RB. pose proof (vw_nbits _ WF5) as RNB. unfold flag_ok. rewrite EB, ENB. lia. }
    pose proof (PA_model.flagD_mf d5 PC5) as MF6. pose proof (PA_model.flagD_dinv d5 DI5) as DI6.
    destruct (PA_model.flagD d5) as [kpl d6] eqn:EF6. cbn [fst snd] in KF6, REL6, WF6, K6, MF6, DI6 |- *.
    set (c6 := flag_vmc c5 P) in *.
    assert (MF06 : mf 0 d d6) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF05| exact MF6| lia| lia]).
    assert (K06 : PA_model.dkeep d d6) by (eapply PA_model.dkeep_trans; [exact K05| exact K6]).
    pose proof K06 as (E6P & E6C & E6F & E6H & E6T & E6A & E6B & E6S & E6N & E6OB & E6OW & E6DG & E6TE).
    assert (EHV6 : mv_h c6 = mv_h c /\ mv_arena c6 = mv_arena c) by (subst c6 c5; unfold flag_vmc; vmcbn; split; reflexivity).
    destruct EHV6 as (EHV6 & EAR6).
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s3_s0 _ (ac_sp F + S_V_OFF) c P m FR fc); [exact V| exact PB| exact MEMI| exact PRE|].
    intros m1 z11 z12 z13 z14 V1 PB1 MI1 MU1 WM1.
    fold c5 in V1.
    eapply evt_cut.
    { eapply (FLAG (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) c5 P m1 FR fc); [exact V1| exact PB1| exact MI1| exact PRE5| exact FOK5]. }
    cbv beta. intros ms2 (y1 & y11 & y12 & y13 & y14 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
    rewrite (ret_pc_even S3_RET_FLAG) by (unfold S3_RET_FLAG; cbn; lia).
    rewrite <- KF6.
    eapply (s3_s1 _ (ac_sp F + S_V_OFF) (Z_to_bv 64 (Z.b2z kpl)) m2 FR fc).
    apply evt_done.
     
    assert (WM02 : wmono psegsS m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
    assert (MU02 : munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (ac_sp F + S_V_OFF + 576, ac_sp F + S_V_OFF + 584)] m m2).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| exact MU2]. unfold sub_fp; cbn [outside]; clear; intros; lia. }
    assert (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU02| exact WM02| cbn; unfold S_V_OFF in *; lia]).
     
    assert (DST6 : d_steps d6 = d_steps d)
      by exact (af_steps _ _ (mf_arm_frame 0 d d6 MF06 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    assert (MC6 : MemInvSc librep hp F d6 st m2 c6).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d6 st m m2 _ c c6 AOK MC MU02 WM02);
        try first [exact MI2| exact ST2| exact V2| exact REL6| exact WF6| exact EAR6| exact EHV6| exact E6A| exact E6H| exact E6T| exact E6B
                  | exact E6P| exact E6C| exact E6S| exact E6N| exact DST6| (rewrite DST6; apply Z.le_refl)].
      unfold PA_fr_lib.wbelow.
      apply Forall_cons; [cbn [fst snd]; unfold S_V_OFF in *; lia|].
      apply Forall_cons; [cbn [fst snd]; unfold S_V_OFF in *; lia|].
      apply Forall_nil. }
    assert (PR02 : presS F (winVS F) m m2).
    { eapply (PA_hnO.presS_storeO F st (LA ++ LBL) m m2 (winVS F) (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 584));
        [exact HP| exact AOK| unfold S_DS_FRAME, S_V_OFF; lia| | exact WM02| intros a Ha; unfold winVS; lia].
      eapply munch_weaken; [| exact MU02]. unfold sub_fp; cbn [outside]; clear; intros; lia. }
     
    pose proof MC6 as (LA6 & LBL6 & _ & _ & _ & _ & _ & _ & _ & LR6 & _).
    pose proof (LR_FA_READY _ _ _ _ _ LR6) as FAR6.
    assert (NSD : (new_stream_siteS.NEW_STREAM_DEPTH_S <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in NSD.
    eapply implMD_bind.
    { eapply (NEW_STREAM ZALLOC F d6 st m2 c6 (ac_sp F - S_DS_FRAME) FR fc);
        [ exact AOK| exact MC6| exact DI6| exact FAR6| unfold S_DS_FRAME; lia| lia| exact SPD16
        | unfold S3_RET_NS; vm_compute; reflexivity| exact FRM ]. }
    cbv beta. intros ok d7 st7 ms7 PO7.
    destruct PO7 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & m7 & -> & SO7 & KEEP7 & PR27 & CASE7).
    rewrite (ret_pc_even S3_RET_NS) by (unfold S3_RET_NS; cbn; lia).
    assert (PR07 : presS F (winVS F) m m7) by (eapply PA_fr_lib.presS_trans; [exact PR02| exact PR27]).
    pose proof (s3_ranges c P) as (LVR & WBR & MLR & STR).
    destruct ok.
    2: {  
      destruct CASE7 as (-> & -> & MC7). cbn [negb]. apply implMD_ret.
      apply PA_fr_lib.implM_prefix' || idtac.
      eapply (s3_s2 _ 0 (Z.b2z kpl) (s3_wb c P) (s3_ml c P) (s3_st c P) m7 FR fc); [lia| destruct kpl; cbn; lia| | intros X; exfalso; exact (X eq_refl)].
      intros _. apply evt_done.
      unfold arm_postS. rewrite s3_exit_depi.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM|]. split; [unfold DSL_SKIP; lia|]. split; [exists c6; exact MC7|].
      split.
      { eapply PA_hnO.rw_cells_presS_keepO; [exact SV| exact PR07| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia| |].
        - rewrite cells_size_map_C8_3S, LSV. unfold S_DS_SAVES_OFF, S_DS_FRAME. lia.
        - intros a Ha X. unfold winVS, S_V_OFF in X. rewrite cells_size_map_C8_3S, LSV in Ha. unfold S_DS_SAVES_OFF, S_DS_FRAME in Ha. lia. }
      split.
      { eapply PA_hnO.rw_cells_presS_keepO; [exact LOC| exact PR07| lia| cbn; unfold S_DS_FRAME; lia|].
        intros a Ha X. unfold winVS, S_V_OFF in X. cbn in Ha. unfold S_DS_FRAME in Ha. lia. }
      split; [eapply P_fr_lib.presS_mono; [| exact PR07]; intros a X; left; exact X|].
      eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]. }
     
    destruct CASE7 as (p & A & Ed7 & Ea0 & RBR & LIVE & MG & ZS). subst d7 b0.
    pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5).
    cbn [negb]. cbv zeta.
    rewrite (s3_init_eq kpl lvlM wbM mlM stM).
    set (d7 := zinl_mallocO_r2.zgrant d6 p (16 + 112)) in *.
    set (c7 := zinl_grantO_r2.zgrow_c c6 A (16 + 112)) in *.
    pose proof (zgrant_fields3S d6 p (16 + 112)) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & G_lv & G_pc & G_fe & G_ob).
    fold d7 in G_ar, G_h, G_t, G_bl, G_pg, G_cf, G_sc, G_an, G_lv, G_pc, G_fe, G_ob.
    assert (EAR7 : mv_arena c7 = A) by (subst c7; unfold zinl_grantO_r2.zgrow_c; vmcbn; reflexivity).
    assert (DI7 : dinv d7) by (subst d7; apply zgrant_dinv3S; [exact DI6| clear; lia| exact LIVE]).
    pose proof MG as (LAg & LBLg & Vg & RELg & WFg & _).
    assert (LVRm : -2 <= lvlM <= 9) by (rewrite EQL; exact LVR).
    assert (WBRm : -15 <= wbM <= 31) by (rewrite EQW; exact WBR).
    assert (MLRm : 0 <= mlM <= 10) by (rewrite EQM; exact MLR).
    assert (STRm : 0 <= stM <= 5) by (rewrite EQS; exact STR).
    assert (ZDD : (deflateInit2_siteOS.DEFLATEINIT2_DEPTH_S <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ZDD.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s3_s2 _ (A + 16) (Z.b2z kpl) (s3_wb c P) (s3_ml c P) (s3_st c P) m7 FR fc);
      [clear - BA1 BA4 AL AH; lia| destruct kpl; cbn; lia| intros X; exfalso; clear - X BA1; lia|].
    intros _. apply evt_done.
    rewrite !s3_if_b2z.
     
    eapply implMD_bind.
    { eapply (DINIT2 F d7 st7 m7 c7 (A + 16) lvlM (if kpl then 15 else wbM) (if kpl then 8 else mlM) (if kpl then 0 else stM)
                (ac_sp F - S_DS_FRAME) []).
      - exact AOK.
      - exact MG.
      - exact DI7.
      - apply rw_cells_nil3S; unfold S_DS_FRAME; lia.
      - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
      - exact SPD16.
      - lia.
      - unfold deflateInit2_siteOS.DEFLATEINIT2_DEPTH_S in *; unfold S_DS_FRAME; lia.
      - exact (vw_sched32 _ WFg).
      - pose proof (vw_alloc_n _ WFg) as X; clear - X; lia.
      - unfold ZdStmtDP.ZD_TICKS; rewrite G_an, E6N; clear - RM1 RM2 RM3; lia.
      - exact (vw_cfg _ WFg).
      - exact (di_ids _ DI7).
      - exists p, (d_arena d6); exact G_ar.
      - rewrite EAR7; reflexivity.
      - exact ZS.
      - clear - LVRm; lia.
      - destruct kpl; clear - WBRm; lia.
      - destruct kpl; clear - MLRm; lia.
      - destruct kpl; clear - STRm; lia.
      - destruct kpl; vm_compute; reflexivity.
      - exact FRM.
      - reflexivity.
      - rewrite EQL; reflexivity.
      - reflexivity.
      - destruct kpl; [reflexivity| rewrite EQW; reflexivity].
      - destruct kpl; [reflexivity| rewrite EQM; reflexivity].
      - destruct kpl; [reflexivity| rewrite EQS; reflexivity].
      - reflexivity.
      - reflexivity. }
    cbv beta. intros [os zr] d8 st8 ms8 PO8.
    destruct PO8 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m8 & nb & -> & FRM01
                     & RCR & ED1 & AN1 & IDS1 & NDnb & PR78 & FRC8 & OS).
    unfold ZdStmtDP.ZD_TICKS in AN1.
    pose proof (vw_alloc_n _ WFg) as RAN7.
     
    assert (E8 : d_h d8 = d_h d7 /\ d_t d8 = d_t d7 /\ d_blocks d8 = nb ++ d_blocks d7 /\ d_arena d8 = d_arena d7 /\ d_prog d8 = d_prog d7
                 /\ d_cfg d8 = d_cfg d7 /\ d_pc d8 = d_pc d7 /\ d_fe d8 = d_fe d7 /\ d_out_bytes d8 = d_out_bytes d7) by (rewrite ED1; repeat split; reflexivity).
    destruct E8 as (Eh1 & Et1 & Eb1 & Ea1 & Ep1 & Ec1 & Epc1 & Efe1 & Eob1).
    assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks d7) -> fst x <> b).
    { intros b x Hb Hx E. pose proof (IDS1 b Hb) as Rb. destruct (di_ids _ DI7) as [FI _].
      pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
    assert (DI8 : dinv d8).
    { assert (AN8 : 0 <= d_alloc_n d8 < 2^31) by (clear - AN1 RAN7 G_an E6N RM2; lia).
      rewrite ED1. destruct DI7 as [W7 L7 Ar7 H07 HB7 [FI ND]]. constructor; cbn; try assumption.
      - apply s3_wf_init; [exact W7| exact AN8].
      - split.
        + apply Forall_app. split; [apply Forall_forall; intros x Hx; pose proof (IDS1 (fst x) (in_map _ _ _ Hx)); lia|].
          eapply Forall_impl; [| exact FI]. cbn. intros x Hx. lia.
        + rewrite map_app. apply s3_nodup_app3; [exact NDnb| exact ND|].
          intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FRS b x Hb Hx Ex). }
    assert (MF78 : mf 5 d7 d8).
    { assert (AN78 : d_alloc_n d7 <= d_alloc_n d8 <= d_alloc_n d7 + 5) by (clear - AN1; lia).
      rewrite ED1. apply s3_mf_init; [exact WFg| exact AN78]. }
    replace (ret_pc (Z_to_bv 64 (if kpl then S3_RET_INIT1 else S3_RET_INIT2))) with (Z_to_bv 64 (if kpl then S3_RET_INIT1 else S3_RET_INIT2))
      by (destruct kpl; apply bv_eq; vm_compute; reflexivity).
    cbv beta iota.
     
    assert (PC6 : d_pc d6 <= d_fe d6) by (pose proof (vw_cur _ WF6) as (_ & X & _); exact X).
    assert (PC7 : d_pc d7 <= d_fe d7) by (pose proof (vw_cur _ WFg) as (_ & X & _); exact X).
    assert (MF07 : mf 0 d d7).
    { replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact MF06| exact (zgrant_mf3S d6 p (16 + 112) PC6)| clear; lia| clear; lia]. }
    assert (OBD : d_out_bytes d8 = d_out_bytes d) by (rewrite Eob1, G_ob, E6OB; reflexivity).
    assert (OB8 : d_out_bytes d8 + 239 < 2^63) by (rewrite OBD; clear - RM3; lia).
    assert (WBP : -15 <= (if kpl then 15 else s3_wb c P) <= 31) by (clear - WBR; destruct kpl; lia).
    assert (PLR : -2^31 <= (if kpl then 1 else 0) < 2^31) by (clear; destruct kpl; lia).
    assert (PR08 : presS F (winVS F) m m8).
    { eapply PA_fr_lib.presS_trans; [exact PR07| eapply P_fr_lib.presS_mono; [| exact PR78]]. intros a X; destruct X. }
     
    rewrite <- (s3_if_b2z kpl Z S3_RET_INIT2 S3_RET_INIT1).
    apply PA_fr_lib.implM_prefix'.
    eapply (s3_r _ (Z.b2z kpl) (s3_wb c P) (Z_to_bv 64 (zr_rc zr)) m8 FR1 fc1).
    eapply (s3_note _ m8 FR1 fc1).
    apply evt_done.
    rewrite !s3_if_b2z.
    assert (ND0 : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND0.
    destruct os as [ds|].
    -  
      destruct OS as (RC0 & GZ0 & PP & PL & MP1).
      pose proof PL as [PLV PLF PLVM PLK PLC PLKILL PLFILE].
       
      eapply implMD_bind.
      { eapply (NOTE PP hp PLF PLVM TW F (ac_sp F - S_DS_FRAME) d8 st8 m8 c7 ZF_def_new_lvl _
                  [PA_i lvlM; PA_i (if kpl then 15 else wbM); PA_i mlM; PA_i stM; PA_i (if kpl then 1 else 0); PA_i (zr_rc zr)]
                  S3_FMT [] []).
        - exact AOK.
        - exact MP1.
        - apply rw_cells_nil3S; unfold S_DS_FRAME; lia.
        - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
        - exact SPD16.
        - lia.
        - unfold S_DS_FRAME; lia.
        - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nil3S; unfold S_DS_FRAME; lia.
        - exact s3_fmt_static.
        - cbn [Pf_iface.args_static app].
          split; [rewrite EQL; apply S_A15_lib.arg_i_ofS; clear - LVR; lia|].
          split; [destruct kpl; [apply S_A15_lib.arg_i_ofS; lia| rewrite EQW; apply S_A15_lib.arg_i_ofS; clear - WBR; lia]|].
          split; [rewrite EQM; apply S_A15_lib.arg_i_ofS; clear - MLR; lia|].
          split; [rewrite EQS; apply S_A15_lib.arg_i_ofS; clear - STR; lia|].
          split; [destruct kpl; apply S_A15_lib.arg_i_ofS; lia|].
          split; [apply S_A15_lib.arg_i_ofS; exact RCR| exact I].
        - try unfold DslZlib.nl; try unfold nl.
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.U_zlinesD.zline_def_new; [clear - LVRm; lia| clear - WBRm; destruct kpl; lia| clear - MLRm; lia| clear - STRm; lia
                                         | exact PLR| exact RCR].
        - apply s3_fp_calls.
        - apply s3_line_len.
        - apply s3_line_bytes.
        - unfold zlength; cbn [length Z.of_nat]; unfold S_DS_FRAME, S_V_OFF; lia.
        - exact OB8.
        - exact FRM01. }
      cbv beta. intros [] d9 st9 ms9 PO9.
      destruct PO9 as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FR9 & fc9 & m9 & -> & FRM9 & Ed9
                       & MP9 & FRc9 & PR89 & MU89 & WM89).
      cbn [snd] in Ed9, MP9. subst d9.
      set (l1 := s"def_new lvl=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply s3_line_len).
      assert (DI9 : dinv (PA_model.vnote_d true l1 d8)) by (apply PA_model.vnote_d_dinv; [clear - LL1; lia| exact OB8| exact DI8]).
      assert (MF09 : mf 6 d (PA_model.vnote_d true l1 d8)).
      { replace 6 with (0 + (5 + 1)) by reflexivity.
        eapply mf_trans; [exact MF07| eapply mf_trans; [exact MF78| apply PA_model.vnote_d_mf; [clear - LL1; lia| rewrite Epc1, Efe1; exact PC7]| clear; lia| clear; lia]
                         | clear; lia| clear; lia]. }
       
      rewrite RC0, Z.eqb_refl.
      rewrite (ret_pc_even S3_RET_NOTE) by (unfold S3_RET_NOTE; cbn; lia).
      apply PA_fr_lib.implM_prefix'.
      eapply (s3_t _ 0 (if kpl then 15 else s3_wb c P) m9 FR9 fc9); [clear; lia| intros _| intros X; exfalso; exact (X eq_refl)].
      apply evt_done.
      assert (HDD : (hput_siteS.HPUT_DEPTH_S <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in HDD.
      replace (Z_to_bv 64 ((if kpl then 15 else s3_wb c P) + 64)) with (Z_to_bv 64 ((if kpl then 15 else wbM) + WB_BIAS))
        by (rewrite EQW; reflexivity).
      eapply implMD_bind.
      { eapply (HPUT_S PP F (PA_model.vnote_d true l1 d8) st9 m9 _ K_DEF (ZO_def (zr_strm zr) ds) (A + 16) ((if kpl then 15 else wbM) + WB_BIAS)
                  (ac_sp F - S_DS_FRAME) []).
        - exact PL.
        - exact AOK.
        - exact MP9.
        - exact DI9.
        - apply rw_cells_nil3S; unfold S_DS_FRAME; lia.
        - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
        - exact SPD16.
        - lia.
        - unfold S_DS_FRAME; lia.
        - reflexivity.
        - intros g Hg; discriminate Hg.
        - unfold WB_BIAS; clear - WBRm; destruct kpl; lia.
        - unfold S3_RET_HPUT; vm_compute; reflexivity.
        - exact FRM9.
        - intros bs [E|E]; discriminate E.
        -  
          assert (EXK9 : ExitKitP.exit_kitP m9).
          { apply (exit_kitP_presS3 F (winVS F) m m9); [| exact EXK].
            eapply PA_fr_lib.presS_trans; [exact PR08| exact PR89]. }
          exact (proj2 (proj2 EXK9)).
        -  
          pose proof (mf_alloc_n _ _ _ MF09) as TK9.
          try unfold GzCloseM.GZCLOSE_TICKS_S; try unfold ArmSpec.GZCLOSE_TICKS_S; try unfold ARM_TICKS_MAX in RM2.
          clear - TK9 RM2. lia. }
      cbv beta. intros slot d10 st10 ms10 PO10.
      destruct PO10 as (ra10 & h0 & h1 & h2 & ha0 & ha1 & ha2 & ha3 & ha4 & ha5 & ha6 & ha7 & h3 & h4 & h5 & h6 & FR10 & fc10 & m10 & dk & c10
                        & -> & FRM10 & MC10 & FRc10 & PR910 & Eslot & KF10 & DK10 & Ed10 & DI10 & SL16 & PW10).
      rewrite (ret_pc_even S3_RET_HPUT) by (unfold S3_RET_HPUT; cbn; lia).
      assert (MF10 : mf (6 + GZCLOSE_TICKS_S) d d10).
      { rewrite Ed10. eapply mf_trans; [exact MF09| eapply s3_mf_hput; [exact KF10|]| clear; lia| unfold GZCLOSE_TICKS_S; clear; lia].
        pose proof (vw_cur _ (di_wf _ DI9)) as (_ & X & _). exact X. }
      assert (PR010 : presS F (winVS F) m m10).
      { eapply PA_fr_lib.presS_trans; [exact PR08|]. eapply PA_fr_lib.presS_trans; [exact PR89| exact PR910]. }
       
      apply implMD_ret. apply PA_fr_lib.implM_prefix' || idtac.
      eapply (s3_x0 _ m10 FR10 fc10).
      apply evt_done. cbn [fst snd].
      unfold arm_postS. rewrite s3_exit_depi.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM10|]. split; [unfold DSL_OK; lia|]. split; [eexists; exact MC10|].
      split.
      { eapply PA_hnO.rw_cells_presS_keepO; [exact SV| exact PR010| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia| |].
        - rewrite cells_size_map_C8_3S, LSV. unfold S_DS_SAVES_OFF, S_DS_FRAME. lia.
        - intros a Ha X. unfold winVS, S_V_OFF in X. rewrite cells_size_map_C8_3S, LSV in Ha. unfold S_DS_SAVES_OFF, S_DS_FRAME in Ha. lia. }
      split.
      { eapply PA_hnO.rw_cells_presS_keepO; [exact LOC| exact PR010| lia| cbn; unfold S_DS_FRAME; lia|].
        intros a Ha X. unfold winVS, S_V_OFF in X. cbn in Ha. unfold S_DS_FRAME in Ha. lia. }
      split; [eapply P_fr_lib.presS_mono; [| exact PR010]; intros a X; left; exact X|].
      eapply mf_arm_frame; [exact MF10| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
    -  
      destruct OS as (RCN & -> & MC8 & (ma & MSGP & MSGC)).
       
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - S_DS_FRAME) d8 st8 m8 c7 ZF_def_new_lvl _
                  [PA_i lvlM; PA_i (if kpl then 15 else wbM); PA_i mlM; PA_i stM; PA_i (if kpl then 1 else 0); PA_i (zr_rc zr)]
                  S3_FMT [] []).
        - exact AOK.
        - exact MC8.
        - apply rw_cells_nil3S; unfold S_DS_FRAME; lia.
        - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
        - exact SPD16.
        - lia.
        - unfold S_DS_FRAME; lia.
        - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nil3S; unfold S_DS_FRAME; lia.
        - exact s3_fmt_static.
        - cbn [Pf_iface.args_static app].
          split; [rewrite EQL; apply S_A15_lib.arg_i_ofS; clear - LVR; lia|].
          split; [destruct kpl; [apply S_A15_lib.arg_i_ofS; lia| rewrite EQW; apply S_A15_lib.arg_i_ofS; clear - WBR; lia]|].
          split; [rewrite EQM; apply S_A15_lib.arg_i_ofS; clear - MLR; lia|].
          split; [rewrite EQS; apply S_A15_lib.arg_i_ofS; clear - STR; lia|].
          split; [destruct kpl; apply S_A15_lib.arg_i_ofS; lia|].
          split; [apply S_A15_lib.arg_i_ofS; exact RCR| exact I].
        - try unfold DslZlib.nl; try unfold nl.
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.U_zlinesD.zline_def_new; [clear - LVRm; lia| clear - WBRm; destruct kpl; lia| clear - MLRm; lia| clear - STRm; lia
                                         | exact PLR| exact RCR].
        - apply s3_fp_calls.
        - apply s3_line_len.
        - apply s3_line_bytes.
        - unfold zlength; cbn [length Z.of_nat]; unfold S_DS_FRAME, S_V_OFF; lia.
        - exact OB8.
        - exact FRM01. }
      cbv beta. intros [] d9 st9 ms9 PO9.
      destruct PO9 as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FR9 & fc9 & m9 & -> & FRM9 & Ed9
                       & MC9 & FRc9 & PR89 & MU89 & WM89).
      cbn [snd] in Ed9, MC9. subst d9.
      set (l1 := s"def_new lvl=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply s3_line_len).
      assert (DI9 : dinv (PA_model.vnote_d true l1 d8)) by (apply PA_model.vnote_d_dinv; [clear - LL1; lia| exact OB8| exact DI8]).
      assert (MF89 : mf 1 d8 (PA_model.vnote_d true l1 d8)) by (apply PA_model.vnote_d_mf; [clear - LL1; lia| rewrite Epc1, Efe1; exact PC7]).
      assert (MF09 : mf 6 d (PA_model.vnote_d true l1 d8)).
      { replace 6 with (0 + (5 + 1)) by reflexivity.
        eapply mf_trans; [exact MF07| eapply mf_trans; [exact MF78| exact MF89| clear; lia| clear; lia]| clear; lia| clear; lia]. }
      assert (OB9 : d_out_bytes (PA_model.vnote_d true l1 d8) + 239 < 2^63).
      { pose proof (mf_out_bytes _ _ _ MF89) as X. rewrite OBD in X. clear - X RM3. lia. }
      assert (MSG9 : rw_cells psegsS m9 (A + 16 + AddrPS.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]).
      { pose proof (rw_cells_bound _ _ _ _ MSGC) as MB. cbn [cells_size csize] in MB.
        eapply rw_cells_transport; [exact MSGC| exact MU89| exact WM89|].
        unfold note_siteGS.noteW_GS; cbn [outside cells_size csize Z.of_nat].
        assert (MO : (AddrPS.o_z_stream__msg <=? 104) = true) by (vm_compute; reflexivity). apply Z.leb_le in MO.
        assert (MO0 : (0 <=? AddrPS.o_z_stream__msg) = true) by (vm_compute; reflexivity). apply Z.leb_le in MO0.
        assert (FST : ((addr! (AddrPS.d_stdout__buf + 0x8)) + 1024 <=? AddrPS.img_hi) = true) by (vm_compute; reflexivity). apply Z.leb_le in FST.
        assert (FST2 : (AddrPS.img_lo <=? AddrPS.d___stdout_FILE) = true) by (vm_compute; reflexivity). apply Z.leb_le in FST2.
        assert (FST3 : (AddrPS.img_lo <=? (addr! (AddrPS.d_stdout__buf + 0x8))) = true) by (vm_compute; reflexivity). apply Z.leb_le in FST3.
        assert (FST4 : (AddrPS.d___stdout_FILE + 232 <=? AddrPS.img_hi) = true) by (vm_compute; reflexivity). apply Z.leb_le in FST4.
        unfold S_V_OFF, S_DS_FRAME in *. clear - CE AL AH ALO BA1 BA2 BA3 BA4 BA5 MO MO0 FST FST2 FST3 FST4 MB. repeat split; lia. }
       
      assert (RCNZ : zr_rc zr <> 0) by (unfold Z_OK in RCN; exact RCN).
      rewrite (ret_pc_even S3_RET_NOTE) by (unfold S3_RET_NOTE; cbn; lia).
      apply PA_fr_lib.implM_prefix'.
      eapply (s3_t _ (zr_rc zr) (if kpl then 15 else s3_wb c P) m9 FR9 fc9); [exact RCR| intros X; exfalso; exact (RCNZ X)| intros _].
      apply evt_done.
      eapply implMD_bind.
      { eapply (MSG librep hp LR_FRAME LR_VM TW F (ac_sp F - S_DS_FRAME) (PA_model.vnote_d true l1 d8) st9 m9 _ (zr_strm zr) (A + 16) ma []).
        - exact AOK.
        - exact MC9.
        - apply rw_cells_nil3S; unfold S_DS_FRAME; lia.
        - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
        - exact SPD16.
        - lia.
        - unfold S_DS_FRAME; lia.
        - exact MSGP.
        - exact MSG9.
        - clear - BA2; Z.div_mod_to_equations; lia.
        - clear - BA1; lia.
        - clear - CE BA4; lia.
        - exact OB9.
        - exact FRM9. }
      cbv beta. intros [] d11 st11 ms11 PO11.
      destruct PO11 as (j0 & j1 & j2 & ja0 & ja1 & ja2 & ja3 & ja4 & ja5 & ja6 & ja7 & j3 & j4 & j5 & j6 & FR11 & fc11 & m11 & -> & FRM11 & Ed11
                        & MC11 & FRc11 & PR911 & MU911 & WM911).
      cbn [snd] in Ed11, MC11. subst d11.
      set (l2 := note_msg_siteOS.nm_linePS (zr_strm zr)) in *.
      rewrite (ret_pc_even S3_RET_MSG) by (unfold S3_RET_MSG; cbn; lia).
      assert (LL2 : zlength l2 <= 239).
      { subst l2. unfold note_msg_siteOS.nm_linePS. destruct (zs_msg (zr_strm zr) =? _); [unfold zlength; cbn; clear; lia|].
        unfold zlength. rewrite length_firstn. clear; lia. }
      assert (MF011 : mf 7 d (PA_model.vnote_d true l2 (PA_model.vnote_d true l1 d8))).
      { replace 7 with (6 + 1) by reflexivity. eapply mf_trans; [exact MF09| apply PA_model.vnote_d_mf; [exact LL2|]| clear; lia| clear; lia].
        pose proof (vw_cur _ (di_wf _ DI9)) as (_ & X & _). exact X. }
      assert (PR011 : presS F (winVS F) m m11).
      { eapply PA_fr_lib.presS_trans; [exact PR08|]. eapply PA_fr_lib.presS_trans; [exact PR89| exact PR911]. }
       
      apply implMD_ret.
      eapply (s3_x1 _ m11 FR11 fc11).
      apply evt_done. cbn [fst snd].
      unfold arm_postS. rewrite s3_exit_depi.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM11|]. split; [unfold DSL_LIBERR; lia|]. split; [eexists; exact MC11|].
      split.
      { eapply PA_hnO.rw_cells_presS_keepO; [exact SV| exact PR011| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia| |].
        - rewrite cells_size_map_C8_3S, LSV. unfold S_DS_SAVES_OFF, S_DS_FRAME. lia.
        - intros a Ha X. unfold winVS, S_V_OFF in X. rewrite cells_size_map_C8_3S, LSV in Ha. unfold S_DS_SAVES_OFF, S_DS_FRAME in Ha. lia. }
      split.
      { eapply PA_hnO.rw_cells_presS_keepO; [exact LOC| exact PR011| lia| cbn; unfold S_DS_FRAME; lia|].
        intros a Ha X. unfold winVS, S_V_OFF in X. cbn in Ha. unfold S_DS_FRAME in Ha. lia. }
      split; [eapply P_fr_lib.presS_mono; [| exact PR011]; intros a X; left; exact X|].
      eapply mf_arm_frame; [exact MF011| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

   
  Theorem S_A03_proof : S_A03.S_A03_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using LR_FRAME LR_VM LR_FA_READY TW FLAG ZALLOC NEW_STREAM DINIT2 NOTE MSG HPUT_S Z3S BK3S BKK3S.
    unfold S_A03.S_A03_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 3%N
             s3_core BK3S BKK3S).
  Qed.
End Arm3S.
