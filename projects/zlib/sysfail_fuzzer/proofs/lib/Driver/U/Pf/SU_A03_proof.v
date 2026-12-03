(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RMallocE RF_mallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM HdropModelS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require U_zlinesD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model U_u8 ZdStmtDU ZRepU LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU hput_siteSU ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2 new_stream_siteA_r2 dsl_zalloc_spec_r2 zalloc_siteA_r2
     LibRepGrant_r2 deflateInit2_siteOSU note_siteGSU note_msg_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib SU_A03.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A03_walk.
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
Local Notation PAi3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_i.
Local Notation ZF3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_def_new_lvl.

 
Local Lemma cs_mapC8_3U : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.

 
Local Definition fr3U (loc : list byte) (sv : list word) : list cell := CB 248 loc :: map C8 sv.

Local Lemma fr3U_size : forall loc (sv : list word), length sv = 13%nat -> Z.of_nat (cells_size (fr3U loc sv)) = SU_DS_FRAME.
Proof. intros loc sv L. unfold fr3U, SU_DS_FRAME. cbn [cells_size csize]. rewrite cs_mapC8_3U, L. reflexivity. Qed.

 
Local Lemma upd_pr_upd3U : forall (d : DS) p1 r1 p2 r2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.upd_pr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.upd_pr d p1 r1) p2 r2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.upd_pr d p2 r2.
Proof. intros; destruct d; reflexivity. Qed.
Local Lemma upd_pr_pc3U : forall (d : DS) p r, d_pc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Local Lemma upd_pr_rng3U : forall (d : DS) p r, d_rng (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Local Lemma upd_pr_fe3U : forall (d : DS) p r, d_fe (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Local Lemma prstep_trans3U : forall d1 d2 d3, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d1 d2 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d2 d3 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_upd3U.
  rewrite upd_pr_pc3U, upd_pr_fe3U in B2. rewrite upd_pr_rng3U in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.

 
Local Lemma choice_u8_3U : forall n (d : DS), n <> 0%N ->
  A26D.choiceD n d = ((Z.to_N (fst (A26D.u8D d)) mod n)%N, snd (A26D.u8D d)).
Proof.
  intros n d NZ. unfold A26D.choiceD. destruct (A26D.u8D d) as [b d1]. cbn [fst snd].
  destruct (N.eqb_spec n 0) as [E|_]; [contradiction| reflexivity].
Qed.

Local Lemma choice_val3U : forall (u : Z) (n : N), 0 <= u -> n <> 0%N -> Z.of_N ((Z.to_N u mod n)%N) = u mod Z.of_N n.
Proof. intros u n U N0. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

 
Local Lemma wb_eq3U : forall u4 u5, 0 <= u4 < 256 -> 0 <= u5 < 256 ->
  ZArmsGen.wb_of (8 + Z.of_N ((Z.to_N u4 mod 8)%N)) ((Z.to_N u5 mod 3)%N) = su3_wb u4 u5.
Proof.
  intros u4 u5 U4 U5.
  assert (L7 : Z.land u4 7 = u4 mod 8).
  { pose proof (Z.land_ones u4 3 ltac:(lia)) as HL. change (Z.ones 3) with 7 in HL. rewrite HL. reflexivity. }
  assert (E8 : Z.of_N ((Z.to_N u4 mod 8)%N) = u4 mod 8) by (rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity).
  rewrite E8. unfold su3_wb. rewrite L7.
  assert (E3 : (Z.to_N u5 mod 3)%N = Z.to_N (u5 mod 3)) by (rewrite Z2N.inj_mod by lia; reflexivity).
  rewrite E3. pose proof (Z.mod_pos_bound u5 3 ltac:(lia)) as M3.
  unfold ZArmsGen.wb_of.
  destruct (Z.eq_dec (u5 mod 3) 0) as [M0|M0]; [rewrite M0; cbn; ring|].
  destruct (Z.eq_dec (u5 mod 3) 1) as [M1|M1]; [rewrite M1; cbn; ring|].
  assert (M2 : u5 mod 3 = 2) by lia. rewrite M2. cbn. ring.
Qed.

Local Lemma wb_range3U : forall u4 u5, -16 <= su3_wb u4 u5 <= 31.
Proof.
  intros u4 u5. unfold su3_wb.
  pose proof (Z.land_ones u4 3 ltac:(lia)) as HL. change (Z.ones 3) with 7 in HL. rewrite HL.
  pose proof (Z.mod_pos_bound u4 8 ltac:(lia)).
  destruct (u5 mod 3 =? 0); [lia|]. destruct (u5 mod 3 =? 1); lia.
Qed.

 
Local Lemma zgrant_mf3U : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant d p t).
Proof.
  intros d p t LE. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant. destruct d; cbn in *.
  constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.
Local Lemma zgrant_dinv3U : forall (d : DS) p t, dinv d -> vm_wf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant d p t) -> 16 <= t <= 16 + 65536 ->
  dinv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant d p t).
Proof.
  intros d p t [W L A H0 HB HI] W' T.
  constructor; [exact W'| | | exact H0| exact HB| exact HI].
  - change (d_live (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant d p t)) with (d_live d + t).
    change (d_arena (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant d p t)) with ((p, t) :: d_arena d). rewrite L.
    change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)). cbn [snd]. lia.
  - change (d_arena (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant d p t)) with ((p, t) :: d_arena d). constructor; [cbn; lia| exact A].
Qed.

 
Local Lemma vm_wf_init3U : forall (d : DS) bl a, vm_wf d -> d_alloc_n d <= a -> a < 2^31 -> vm_wf (sd_alloc_n (sd_blocks d bl) a).
Proof. intros d bl a W L H. destruct W; constructor; cbn; try assumption; lia. Qed.

Local Lemma mf_init3U : forall (d : DS) bl a, d_pc d <= d_fe d ->
  d_alloc_n d <= a <= d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS -> mf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS d (sd_alloc_n (sd_blocks d bl) a).
Proof.
  intros d bl a PF A. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS in *.
  constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).
Qed.

Local Lemma nodup_app3U {X} (l1 l2 : list X) : List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> In x l2 -> False) -> List.NoDup (l1 ++ l2).
Proof.
  revert l2. induction l1 as [|a l IH]; intros l2 N1 N2 D; [exact N2|]. inversion N1 as [|? ? Hn N1']; subst. cbn [app]. constructor.
  - intros Hin. apply in_app_or in Hin as [Hin|Hin]; [exact (Hn Hin)| exact (D a (or_introl eq_refl) Hin)].
  - apply IH; [exact N1'| exact N2|]. intros x Hx Hy. exact (D x (or_intror Hx) Hy).
Qed.

Local Lemma dinv_init3U : forall (d : DS) nb a, dinv d -> d_alloc_n d <= a -> a < 2^31 ->
  (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < a) -> List.NoDup (map fst nb) ->
  dinv (sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) a).
Proof.
  intros d nb a DI LA HA NB ND5.
  assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b).
  { intros b x Hb Hx E. pose proof (NB b Hb) as Rb. destruct (di_ids _ DI) as [FI _].
    pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
  destruct DI as [W L Ar H0 HB [FI ND]]. constructor; cbn; try assumption.
  - apply vm_wf_init3U; [exact W| exact LA| exact HA].
  - split.
    + apply Forall_app. split; [apply Forall_forall; intros x Hx; pose proof (NB (fst x) (in_map _ _ _ Hx)); lia|].
      eapply Forall_impl; [| exact FI]. cbn. intros x Hx. lia.
    + rewrite map_app. apply nodup_app3U; [exact ND5| exact ND|].
      intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FRS b x Hb Hx Ex).
Qed.

 
Local Lemma mf_hput3U : forall (dA dk : DS) slot X, kill_frame_gz (hclr slot (snd (HdropModelS.u8DS dA))) dk -> d_pc dA <= d_fe dA ->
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



Local Lemma presSU_w3U {rc : runConstT} : forall F st (L : list block) (m m' : mem),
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

 
Local Definition s3U_line (lv wb ml st pl rcv : Z) : list Z :=
  s "def_new lvl=" ++ sdecZ lv ++ s " wb=" ++ sdecZ wb ++ s " ml=" ++ sdecZ ml ++ s " st=" ++ sdecZ st
  ++ s " plain=" ++ sdecZ pl ++ s " rc=" ++ sdecZ rcv ++ nl.
Local Lemma s3U_line_len : forall a b c e f g, 1 <= zlength (s3U_line a b c e f g) <= 239.
Proof.
  intros a b c e f g. unfold s3U_line, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length a) as L1. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length b) as L2. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length c) as L3.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length e) as L4. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length f) as L5. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length g) as L6.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6.
  generalize dependent (sdecZ a). generalize dependent (sdecZ b). generalize dependent (sdecZ c).
  generalize dependent (sdecZ e). generalize dependent (sdecZ f). generalize dependent (sdecZ g). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Local Lemma s3U_line_bytes : forall a b c e f g, Forall (fun ch => 0 <= ch < 256) (s3U_line a b c e f g).
Proof.
  intros a b c e f g. unfold s3U_line, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Local Lemma s3U_fmt_static : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.fmt_static SU3_FMT ZF3 = true.
Proof. vm_compute. reflexivity. Qed.
Local Lemma s3U_fp_calls : forall a b c e f g,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.fp_calls (length ZF3) ZF3
    [PAi3 a; PAi3 b; PAi3 c; PAi3 e; PAi3 f; PAi3 g] = [].
Proof. intros a b c e f g. vm_compute. reflexivity. Qed.

Section Arm3SU.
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

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_ARENA : LR_ARENA_lawSU librep.
  Hypothesis LR_FA_READY : LR_FA_READY_lawSU librep.
  Hypothesis TW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.towrite_stmt.
  Hypothesis FLAG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_flag_spec_r2.dsl_flag_spec_stmt_r2.
  Hypothesis NEW_STREAM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.new_stream_siteA_r2.new_stream_siteA_r2_stmt librep hp.
  Hypothesis DINIT2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.deflateInit2_siteOSU.deflateInit2_siteOSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp
                        GZCLOSE_STACK_SU.
  Hypothesis NOTE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_siteGSU.note_siteGSU_stmt.
  Hypothesis MSG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_msg_siteOSU.note_msg_siteOSU_stmt.
  Hypothesis HPUT_SU : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.hput_siteSU.hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis GZS_LE : 0 <= GZCLOSE_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis Z3S : zstepS 3%N = ZArmsGen.op_def_new raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK3S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 3%N.
  Hypothesis BKK3S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 3%N.

   
  Lemma exit3U : forall F (d d' : DS) (m m' : mem) (sv : list word) (gp tp : word) (st' : PState) (rcv : Z) (loc : list byte)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32),
    frm0 fc' -> 0 <= rcv <= 2 -> MemInvSU librep hp F d' st' m' ->
    rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME) (fr3U loc sv) ->
    presSU F (winArmSU F) m m' -> arm_frame d d' ->
    arm_postSU librep hp F 3%N d m sv gp tp (rcv, d') st'
      (MS (mkR ra (wz (ac_sp F - SU_DS_FRAME)) gp tp t0 t1 t2 s0 (wz rcv) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6) FR' (wz SU_DEPI) fc' None m' (seg_rom psegsUS)).
  Proof using.
    intros until fc'. intros FC RR MS FRM PR AF.
    unfold fr3U in FRM. change (CB 248 loc :: map C8 sv) with ([CB 248 loc] ++ map C8 sv) in FRM.
    pose proof (proj1 (rw_cells_app psegsUS _ _ _ _) FRM) as [B1 SV].
    unfold arm_postSU. cbv beta iota.
    exists ra, t0, t1, t2, s0, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FR', fc', m', loc.
    split; [reflexivity|]. split; [exact FC|]. split; [exact RR|]. split; [exact MS|].
    split; [exact SV|]. split; [exact B1|]. split; [exact PR| exact AF].
  Qed.

  

  Lemma mid3U : forall (F : actxSU) (d : DS) (m : mem) (sv : list word)
      (d5 : DS) (st5 : PState) (m5 : mem) (c5 : vmc) (loc5 : list byte)
      (lv wb ml st plz pv : Z) (os : option deflate_state) (zr : ZRet)
      (t0 t1 t2 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> arm_room d -> dinv d5 -> length sv = 13%nat -> frm0 fc ->
    rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) (fr3U loc5 sv) ->
    presSU F (winArmSU F) m m5 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ExitKitUS.exit_kitSU m ->
    mf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS d d5 ->
    -2 <= lv <= 9 -> -16 <= wb <= 31 -> 0 <= ml <= 10 -> 0 <= st <= 5 -> (plz = 0 \/ plz = 1) -> 0 < pv < 2^64 ->
    (exists A : Z, pv = A + 16 /\ rblock_range A (16 + 112)) ->
    -2^31 <= zr_rc zr < 2^31 ->
    match os with
    | Some ds =>
        zr_rc zr = Z_OK /\ ds_gzhead ds = 0
        /\ exists P : mem -> DS -> list Z -> list block -> list block -> Prop,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.hput_siteSU.pend_lawsSU KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU P K_DEF
               (ZO_def (zr_strm zr) ds) pv (wb + WB_BIAS)
             /\ MemInvSUc P hp F d5 st5 m5 c5
    | None =>
        zr_rc zr <> Z_OK /\ MemInvSUc librep hp F d5 st5 m5 c5
        /\ exists ma : Z, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some ma
                          /\ rw_cells psegsUS m5 (pv + AddrUS.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]
    end ->
    implM psegsUS
      ((znote ps_so set_so_ps (s "def_new lvl=" ++ sdecZ lv ++ s " wb=" ++ sdecZ wb ++ s " ml=" ++ sdecZ ml ++ s " st=" ++ sdecZ st
                               ++ s " plain=" ++ sdecZ plz ++ s " rc=" ++ sdecZ (zr_rc zr) ++ nl);;;
        match os with
        | Some ds0 =>
            if zr_rc zr =? Z_OK
            then dsl_hput DslZlib.Lz (DslZlibDS.z_killS KD KI KG) K_DEF (Some (ZO_def (zr_strm zr) ds0)) (wb + WB_BIAS);;; ret DSL_OK
            else ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr);;; ret DSL_LIBERR
        | None => ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr);;; ret DSL_LIBERR
        end) d5)
      st5 (arm_postSU librep hp F 3 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR (Z_to_bv 64 SU3_RET_NOTE) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2
               (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 lv) (Z_to_bv 64 (ac_sp F + SU_V_OFF))
               (Z_to_bv 64 SU3_FMT) (Z_to_bv 64 lv) (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 st) (Z_to_bv 64 plz)
               (Z_to_bv 64 (zr_rc zr))
               (Z_to_bv 64 wb) (Z_to_bv 64 pv) (Z_to_bv 64 plz) (Z_to_bv 64 ml) (Z_to_bv 64 st) (Z_to_bv 64 (zr_rc zr))
               s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 SU3_NOTE) fc None m5 (seg_rom psegsUS)).
  Proof using GZS_LE HPUT_SU LR_FRAME LR_VM NOTE MSG TW.
    intros F d m sv d5 st5 m5 c5 loc5 lv wb ml st plz pv os zr t0 t1 t2 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           AOK ROOM DI5 LSV FC FRM5 PR05 XK MF05 LVR WBR MLR STR PLR PVR PVA RCR OS.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    pose proof (fr3U_size loc5 sv LSV) as FSZ.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    assert (SPD16 : (ac_sp F - 352) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (SPDB : 0 <= (ac_sp F - 352) <= 2^64) by (clear - ALO ALS AL AAB AB47; lia).
    assert (ND0 : (SU_VNOTE_DEPTH <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND0.
    assert (HDD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.hput_siteSU.HPUT_DEPTH_SU GZCLOSE_STACK_SU <= 20528).
    { pose proof GZS_LE as G. unfold GzCloseS.GZCLOSE_STACK_S in G. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.hput_siteSU.HPUT_DEPTH_SU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.kill_stmtSU.KILL_STACK_SU. lia. }
    assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (vw_cur _ (di_wf _ DI5)) as (_ & X & _); exact X).
    assert (OB5 : d_out_bytes d5 + 239 < 2^63).
    { pose proof (mf_out_bytes _ _ _ MF05) as X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS in X. clear - X RM3. lia. }
    assert (LVI : -2^31 <= lv < 2^31) by (clear - LVR; lia).
    assert (WBI : -2^31 <= wb < 2^31) by (clear - WBR; lia).
    assert (MLI : -2^31 <= ml < 2^31) by (clear - MLR; lia).
    assert (STI : -2^31 <= st < 2^31) by (clear - STR; lia).
    assert (PLI : -2^31 <= plz < 2^31) by (clear - PLR; lia).
    pose proof (proj2 (proj2 XK)) as LOC0.
    destruct os as [ds|].
    -  
      destruct OS as (RC0 & HD0 & PP & PL & MP5).
      pose proof PL as [PLV PLF PLVM PLK PLC PLKILL PLFILE].
      cbv beta iota.
      unfold SU3_NOTE. change AddrUS.f_dsl_note with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_siteGSU.P_DSL_NOTE_SU.
      eapply implMD_bind.
      { eapply (NOTE PP hp PLF PLVM TW F (ac_sp F - 352) d5 st5 m5 c5 ZF3 _
                  [PAi3 lv; PAi3 wb; PAi3 ml; PAi3 st; PAi3 plz; PAi3 (zr_rc zr)] SU3_FMT [] (fr3U loc5 sv)).
        - exact AOK.
        - exact MP5.
        - exact FRM5.
        - rewrite FSZ; bnd.
        - exact SPD16.
        - bnd.
        - bnd.
        - cbn [u64s map app]. apply bytes_at_nil. exact SPDB.
        - exact s3U_fmt_static.
        - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.args_static app].
          split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.arg_i_ofSU; exact LVI|]. split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.arg_i_ofSU; exact WBI|].
          split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.arg_i_ofSU; exact MLI|]. split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.arg_i_ofSU; exact STI|].
          split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.arg_i_ofSU; exact PLI|].
          split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.arg_i_ofSU; exact RCR| exact I].
        - try unfold DslZlib.nl; try unfold nl.
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp.U_zlinesD.zline_def_new; [exact LVI| exact WBI| exact MLI| exact STI| exact PLI| exact RCR].
        - apply s3U_fp_calls.
        - apply s3U_line_len.
        - apply s3U_line_bytes.
        - unfold zlength. cbn [Datatypes.length Z.of_nat]. bnd.
        - exact OB5.
        - exact FC. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FR6 & fc6 & m6 & -> & FC6 & Ed6
                       & MP6 & FRM6 & PR56 & MU56 & WM56).
      cbn [snd] in Ed6, MP6. subst d6.
      set (l1 := s "def_new lvl=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply s3U_line_len).
      assert (DI6 : dinv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5)) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_dinv; [clear - LL1; lia| exact OB5| exact DI5]).
      assert (MF56 : mf 1 d5 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5)) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [clear - LL1; lia| exact PC5]).
      assert (MF06 : mf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS + 1) d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5)).
      { eapply mf_trans; [exact MF05| exact MF56| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS; clear; lia| clear; lia]. }
       
      rewrite RC0, Z.eqb_refl. cbv beta iota.
      rewrite (ret_pc_even SU3_RET_NOTE) by (unfold SU3_RET_NOTE; cbn; lia).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (su3_s10 _ 0 wb); [exact WBR| clear; lia| intros _| intros X; exfalso; exact (X eq_refl)].
      apply evt_done.
      change (Z_to_bv 64 (wb + 64)) with (Z_to_bv 64 (wb + WB_BIAS)).
      unfold SU3_HPUT. change AddrUS.f_dsl_hput with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.hput_siteSU.SU_DSL_HPUT.
      eapply implMD_bind.
      { eapply (HPUT_SU PP F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5) st6 m6 _ K_DEF (ZO_def (zr_strm zr) ds) pv (wb + WB_BIAS)
                  (ac_sp F - 352) (fr3U loc5 sv)).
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
        - unfold SU3_RET_HPUT; vm_compute; reflexivity.
        - exact FC6.
        - intros bs [E|E]; discriminate E.
        - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.LocalePresSU.LOCALE_OK_presSU F _ m5 m6 PR56 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.LocalePresSU.LOCALE_OK_presSU F _ m m5 PR05 LOC0)).
        - pose proof (mf_alloc_n _ _ _ MF06) as X.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS in X. unfold GzCloseM.GZCLOSE_TICKS_S.
          clear - X RM2. lia. }
      cbv beta. intros slot d7 st7 ms7 PO7.
      destruct PO7 as (ra7 & h0 & h1 & h2 & ha0 & ha1 & ha2 & ha3 & ha4 & ha5 & ha6 & ha7 & h3 & h4 & h5 & h6 & FR7 & fc7 & m7 & dk & c7
                        & -> & FC7 & MC7 & FRM7 & PR67 & Eslot & KF7 & DK7 & Ed7 & DI7 & SL16 & PW7).
      rewrite (ret_pc_even SU3_RET_HPUT) by (unfold SU3_RET_HPUT; cbn; lia).
      assert (MF07 : mf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS + 1 + GZCLOSE_TICKS_S) d d7).
      { rewrite Ed7. eapply mf_trans; [exact MF06| eapply mf_hput3U; [exact KF7|]
                                     | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS; clear; lia| unfold GZCLOSE_TICKS_S; clear; lia].
        pose proof (vw_cur _ (di_wf _ DI6)) as (_ & X & _). exact X. }
       
      apply implMD_ret. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix' || idtac.
      eapply su3_s11.
      apply evt_done. cbn [fst snd].
      eapply (exit3U F d d7 m m7 sv _ _ st7 DSL_OK loc5);
        [exact FC7| unfold DSL_OK; lia| eexists; exact MC7| exact FRM7| |].
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR05|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans.
        * eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono; [| exact PR56]. intros a X. left. exact X.
        * eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono; [| exact PR67]. intros a X. left. exact X.
      + eapply mf_arm_frame; [exact MF07| unfold ARM_OUT_MAX, ARM_NOTES_MAX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS; gzt; lia].
    -  
      destruct OS as (RCN & MC5 & (ma & MSGP & MSGC)).
      destruct PVA as (A & -> & RBR). pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5).
      cbv beta iota.
      unfold SU3_NOTE. change AddrUS.f_dsl_note with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_siteGSU.P_DSL_NOTE_SU.
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - 352) d5 st5 m5 c5 ZF3 _
                  [PAi3 lv; PAi3 wb; PAi3 ml; PAi3 st; PAi3 plz; PAi3 (zr_rc zr)] SU3_FMT [] (fr3U loc5 sv)).
        - exact AOK.
        - exact MC5.
        - exact FRM5.
        - rewrite FSZ; bnd.
        - exact SPD16.
        - bnd.
        - bnd.
        - cbn [u64s map app]. apply bytes_at_nil. exact SPDB.
        - exact s3U_fmt_static.
        - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.args_static app].
          split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.arg_i_ofSU; exact LVI|]. split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.arg_i_ofSU; exact WBI|].
          split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.arg_i_ofSU; exact MLI|]. split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.arg_i_ofSU; exact STI|].
          split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.arg_i_ofSU; exact PLI|].
          split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.arg_i_ofSU; exact RCR| exact I].
        - try unfold DslZlib.nl; try unfold nl.
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp.U_zlinesD.zline_def_new; [exact LVI| exact WBI| exact MLI| exact STI| exact PLI| exact RCR].
        - apply s3U_fp_calls.
        - apply s3U_line_len.
        - apply s3U_line_bytes.
        - unfold zlength. cbn [Datatypes.length Z.of_nat]. bnd.
        - exact OB5.
        - exact FC. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FR6 & fc6 & m6 & -> & FC6 & Ed6
                       & MC6 & FRM6 & PR56 & MU56 & WM56).
      cbn [snd] in Ed6, MC6. subst d6.
      set (l1 := s "def_new lvl=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply s3U_line_len).
      assert (DI6 : dinv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5)) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_dinv; [clear - LL1; lia| exact OB5| exact DI5]).
      assert (MF56 : mf 1 d5 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5)) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [clear - LL1; lia| exact PC5]).
      assert (MF06 : mf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS + 1) d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5)).
      { eapply mf_trans; [exact MF05| exact MF56| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS; clear; lia| clear; lia]. }
      assert (OB6 : d_out_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5) + 239 < 2^63).
      { pose proof (mf_out_bytes _ _ _ MF06) as X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS in X. clear - X RM3. lia. }
      assert (MSG6 : rw_cells psegsUS m6 (A + 16 + AddrUS.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]).
      { assert (MO : (AddrUS.o_z_stream__msg <=? 104) = true) by (vm_compute; reflexivity). apply Z.leb_le in MO.
        assert (MO0 : (0 <=? AddrUS.o_z_stream__msg) = true) by (vm_compute; reflexivity). apply Z.leb_le in MO0.
        assert (FST : ((addr! (AddrUS.d_stdout__buf + 0x8)) + 1024 <=? AddrUS.img_hi) = true) by (vm_compute; reflexivity). apply Z.leb_le in FST.
        assert (FST2 : (AddrUS.img_lo <=? AddrUS.d___stdout_FILE) = true) by (vm_compute; reflexivity). apply Z.leb_le in FST2.
        assert (FST3 : (AddrUS.img_lo <=? (addr! (AddrUS.d_stdout__buf + 0x8))) = true) by (vm_compute; reflexivity). apply Z.leb_le in FST3.
        assert (FST4 : (AddrUS.d___stdout_FILE + 232 <=? AddrUS.img_hi) = true) by (vm_compute; reflexivity). apply Z.leb_le in FST4.
        assert (IMGT : AddrUS.img_hi <= ATOP) by (clear - AL; cbn; lia).
        eapply rw_cells_transport; [exact MSGC| exact MU56| exact WM56|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_siteGSU.noteW_GSU. cbn [disjoint_from cells_size csize Z.of_nat].
        clear - ALO ALS AL AH BA1 BA2 BA3 BA4 BA5 MO MO0 FST FST2 FST3 FST4 IMGT EVO.
        repeat split; try exact I; lia. }
       
      assert (RCNZ : zr_rc zr <> 0) by (unfold Z_OK in RCN; exact RCN).
      rewrite (ret_pc_even SU3_RET_NOTE) by (unfold SU3_RET_NOTE; cbn; lia).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (su3_s10 _ (zr_rc zr) wb); [exact WBR| exact RCR| intros X; exfalso; exact (RCNZ X)| intros _].
      apply evt_done.
      unfold SU3_NMSG. change AddrUS.f_note_msg with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_msg_siteOSU.P_NOTE_MSG_SU.
      eapply implMD_bind.
      { eapply (MSG librep hp LR_FRAME LR_VM TW F (ac_sp F - 352) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5) st6 m6 _ (zr_strm zr) (A + 16) ma
                  (fr3U loc5 sv)).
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
      set (l2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_msg_siteOSU.nm_linePSU (zr_strm zr)) in *.
      rewrite (ret_pc_even SU3_RET_MSG) by (unfold SU3_RET_MSG; cbn; lia).
      assert (LL2 : zlength l2 <= 239).
      { subst l2. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_msg_siteOSU.nm_linePSU. destruct (zs_msg (zr_strm zr) =? _); [unfold zlength; cbn; clear; lia|].
        unfold zlength. rewrite length_firstn. clear; lia. }
      assert (MF08 : mf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS + 1 + 1) d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5))).
      { eapply mf_trans; [exact MF06| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [exact LL2|]
                         | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS; clear; lia| clear; lia].
        pose proof (vw_cur _ (di_wf _ DI6)) as (_ & X & _). exact X. }
       
      apply implMD_ret. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix' || idtac.
      eapply su3_s12.
      apply evt_done. cbn [fst snd].
      eapply (exit3U F d _ m m8 sv _ _ st8 DSL_LIBERR loc5);
        [exact FC8| unfold DSL_LIBERR; lia| eexists; exact MC8| exact FRM8| |].
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR05|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans.
        * eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono; [| exact PR56]. intros a X. left. exact X.
        * eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono; [| exact PR68]. intros a X. left. exact X.
      + eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS; lia].
  Qed.

   
  Theorem su3_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 3%N.
  Proof using DINIT2 FLAG GZS_LE HPUT_SU LR_ARENA LR_FA_READY LR_FRAME LR_VM MSG NEW_STREAM NOTE TW Z3S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SVC LOC -> -> FC _ GZR XK.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
    assert (IMGT : AddrUS.img_hi <= ATOP) by (clear - AL; cbn; lia).
    pose proof (fr3U_size loc sv LSV) as FSZ.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    assert (SPD16 : (ac_sp F - 352) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (SPDB : 0 <= (ac_sp F - 352) <= 2^64) by (clear - ALO ALS AL AAB AB47; lia).
    assert (FRM : rw_cells psegsUS m (ac_sp F - 352) (fr3U loc sv)).
    { unfold fr3U. change (CB 248 loc :: map C8 sv) with ([CB 248 loc] ++ map C8 sv).
      apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact LOC| exact SVC]. }
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 3%N d) with (zstepS 3%N d).
    rewrite Z3S. unfold ZArmsGen.op_def_new.
    rewrite <- su3_entry_arm. unfold wz in *.
    pose proof MC as (LA & LBL & V0 & REL & WF & CH & SCR & HP & C6B & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.u8_pre_ofSU hp F d st m c LA LBL AOK V0 REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (F1 & F2 & Frest).
    assert (PB : u8ro psegsUS m (mv_prog c) (to_bytes (d_prog d))) by (rewrite F1; unfold u8ro; exact PAY).
    assert (PLEN : mv_prog c + mv_prog_len c <= ac_lo F).
    { rewrite F1, F2. unfold zlength in *. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length. lia. }
    destruct (stk_split psegsUS m (ac_lo F) (ac_sp F - 352) (ac_sp F) ST ltac:(bnd)) as [STL STU].
    set (P := to_bytes (d_prog d)) in *.
    

    set (c1 := set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c)) in *.
    set (c2 := set_pc c1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c1)) in *.
    set (c3 := set_pc c2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c2)) in *.
    set (c4 := set_pc c3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c3)) in *.
    set (c5 := set_pc c4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c4)) in *.
    set (d1 := snd (A26D.u8D d)) in *.
    set (d2 := snd (A26D.u8D d1)) in *.
    set (d3 := snd (A26D.u8D d2)) in *.
    set (d4 := snd (A26D.u8D d3)) in *.
    set (d5 := snd (A26D.u8D d4)) in *.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (EV1 & REL1 & WF1 & K1).
    pose proof K1 as (KP1 & _).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d1 c1 REL1 WF1) as (EV2 & REL2 & WF2 & K2).
    pose proof K2 as (KP2 & _).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (EV3 & REL3 & WF3 & K3).
    pose proof K3 as (KP3 & _).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3) as (EV4 & REL4 & WF4 & K4).
    pose proof K4 as (KP4 & _).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d4 c4 REL4 WF4) as (EV5 & REL5 & WF5 & K5).
    pose proof K5 as (KP5 & _).
    assert (EP1 : d_prog d1 = d_prog d) by exact KP1.
    assert (EP2 : d_prog d2 = d_prog d) by (rewrite KP2; exact EP1).
    assert (EP3 : d_prog d3 = d_prog d) by (rewrite KP3; exact EP2).
    assert (EP4 : d_prog d4 = d_prog d) by (rewrite KP4; exact EP3).
    assert (EP5 : d_prog d5 = d_prog d) by (rewrite KP5; exact EP4).
    rewrite EP1 in EV2. rewrite EP2 in EV3. rewrite EP3 in EV4. rewrite EP4 in EV5.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flag_sim hp (ac_pay F) (ac_cfg F) d5 c5 REL5 WF5) as (FV & REL6 & WF6 & K6).
    rewrite EP5 in FV, REL6.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val_range c P) as U8R1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val_range c1 P) as U8R2.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val_range c2 P) as U8R3.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val_range c3 P) as U8R4.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val_range c4 P) as U8R5.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.implMD_run_bindSU (DslPrimD.dsl_choice 12) (A26D.choiceD 12)); [intros st0; apply A26D.dsl_choice_run|].
    rewrite choice_u8_3U by discriminate. cbn [fst snd]. cbv beta.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.implMD_run_bindSU (DslPrimD.dsl_choice 11) (A26D.choiceD 11)); [intros st0; apply A26D.dsl_choice_run|].
    rewrite choice_u8_3U by discriminate. cbn [fst snd]. cbv beta.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.implMD_run_bindSU (DslPrimD.dsl_choice 6) (A26D.choiceD 6)); [intros st0; apply A26D.dsl_choice_run|].
    rewrite choice_u8_3U by discriminate. cbn [fst snd]. cbv beta.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.implMD_run_bindSU (DslPrimD.dsl_choice 8) (A26D.choiceD 8)); [intros st0; apply A26D.dsl_choice_run|].
    rewrite choice_u8_3U by discriminate. cbn [fst snd]. cbv beta.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.implMD_run_bindSU (DslPrimD.dsl_choice 3) (A26D.choiceD 3)); [intros st0; apply A26D.dsl_choice_run|].
    rewrite choice_u8_3U by discriminate. cbn [fst snd]. cbv beta zeta.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.implMD_run_bindSU DslPrimD.dsl_flag OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD); [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dsl_flag_run|].
    cbv beta.
    fold d1 d2 d3 d4 d5. rewrite EV1, EV2, EV3, EV4, EV5.
    set (u1 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c P) in *.
    set (u2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c1 P) in *.
    set (u3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c2 P) in *.
    set (u4 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c3 P) in *.
    set (u5 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c4 P) in *.
    set (pl := fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD d5)) in *.
    set (d6 := snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD d5)) in *.
    set (c6 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_flag_spec_r2.flag_vmc c5 P) in *.
    rewrite (wb_eq3U u4 u5 U8R4 U8R5).
    rewrite (choice_val3U u1 12 ltac:(lia) ltac:(discriminate)), (choice_val3U u2 11 ltac:(lia) ltac:(discriminate)),
            (choice_val3U u3 6 ltac:(lia) ltac:(discriminate)).
    change (Z.of_N 12) with 12. change (Z.of_N 11) with 11. change (Z.of_N 6) with 6.
     
    assert (PS5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d d5).
    { eapply prstep_trans3U; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d)|].
      eapply prstep_trans3U; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d1)|].
      eapply prstep_trans3U; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d2)|].
      eapply prstep_trans3U; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d3)| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d4)]. }
    assert (MF5 : mf 0 d d5) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf d d5 PS5 RM1).
    assert (MF56 : mf 0 d5 d6) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD_mf d5 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF5)).
    assert (MF06 : mf (0 + 0) d d6) by (eapply mf_trans; [exact MF5| exact MF56| lia..]).
    assert (DST6 : d_steps d6 = d_steps d)
      by exact (af_steps _ _ (mf_arm_frame (0 + 0) d d6 MF06 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    assert (DI6 : dinv d6) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD_dinv d5 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv d d5 PS5 RM1 DI)).
    assert (KD6 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d d6).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep_trans; [exact K1|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep_trans; [exact K2|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep_trans; [exact K3|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep_trans; [exact K4|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep_trans; [exact K5| exact K6]. }
    pose proof KD6 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply su3_s0. unfold SU3_U8. change AddrUS.f_dsl_u8 with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.U_DSL_U8.
    eapply evt_cut; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.dsl_u8_spec; [exact V0| exact PB| exact MEMI| exact PRE]|].
    cbv beta. intros ms1 (z11 & z12 & z13 & m1 & -> & MU1 & WM1 & MI1 & VA1 & PB1).
    rewrite (ret_pc_even SU3_RET_U1) by (unfold SU3_RET_U1; cbn; lia).
    eapply su3_s1. unfold SU3_U8. change AddrUS.f_dsl_u8 with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.U_DSL_U8.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pre_next _ _ _ PRE) as PRE1. fold c1 in PRE1.
    eapply evt_cut; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.dsl_u8_spec; [exact VA1| exact PB1| exact MI1| exact PRE1]|].
    cbv beta. intros ms2 (y11 & y12 & y13 & m2 & -> & MU2 & WM2 & MI2 & VA2 & PB2).
    rewrite (ret_pc_even SU3_RET_U2) by (unfold SU3_RET_U2; cbn; lia).
    eapply su3_s2. unfold SU3_U8. change AddrUS.f_dsl_u8 with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.U_DSL_U8.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pre_next _ _ _ PRE1) as PRE2. fold c2 in PRE2.
    eapply evt_cut; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.dsl_u8_spec; [exact VA2| exact PB2| exact MI2| exact PRE2]|].
    cbv beta. intros ms3 (w11 & w12 & w13 & m3 & -> & MU3 & WM3 & MI3 & VA3 & PB3).
    rewrite (ret_pc_even SU3_RET_U3) by (unfold SU3_RET_U3; cbn; lia).
    eapply su3_s3. unfold SU3_U8. change AddrUS.f_dsl_u8 with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.U_DSL_U8.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pre_next _ _ _ PRE2) as PRE3. fold c3 in PRE3.
    eapply evt_cut; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.dsl_u8_spec; [exact VA3| exact PB3| exact MI3| exact PRE3]|].
    cbv beta. intros ms4 (v11 & v12 & v13 & m4 & -> & MU4 & WM4 & MI4 & VA4 & PB4).
    rewrite (ret_pc_even SU3_RET_U4) by (unfold SU3_RET_U4; cbn; lia).
    eapply (su3_s4 _ u4); [exact U8R4|]. unfold SU3_U8. change AddrUS.f_dsl_u8 with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.U_DSL_U8.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pre_next _ _ _ PRE3) as PRE4. fold c4 in PRE4.
    eapply evt_cut; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.dsl_u8_spec; [exact VA4| exact PB4| exact MI4| exact PRE4]|].
    cbv beta. intros ms5 (q11 & q12 & q13 & m5 & -> & MU5 & WM5 & MI5 & VA5 & PB5).
    rewrite (ret_pc_even SU3_RET_U5) by (unfold SU3_RET_U5; cbn; lia).
     
    eapply (su3_s5 _ u4 u5); [exact U8R5|].
    intros f11 f12.
    unfold SU3_FLAG. change AddrUS.f_dsl_flag with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_flag_spec_r2.U_DSL_FLAG.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pre_next _ _ _ PRE4) as PRE5. fold c5 in PRE5.
    assert (FOK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_flag_spec_r2.flag_ok c5).
    { pose proof REL5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                          & EB5 & ENB5).
      pose proof (vw_bits _ WF5) as RB. pose proof (vw_nbits _ WF5) as RNB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_flag_spec_r2.flag_ok. rewrite EB5, ENB5. lia. }
    set (W := [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F + SU_V_OFF + 576, ac_sp F + SU_V_OFF + 584);
               (ac_sp F - 352 - 16, ac_sp F - 352)]) in *.
    assert (MU05 : munch W m m5).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU1]|].
      { unfold sub_fp, W; cbn [outside]; intros x Hx; tauto. }
      eapply munch_trans; [eapply munch_weaken; [| exact MU2]|].
      { unfold sub_fp, W; cbn [outside]; intros x Hx; tauto. }
      eapply munch_trans; [eapply munch_weaken; [| exact MU3]|].
      { unfold sub_fp, W; cbn [outside]; intros x Hx; tauto. }
      eapply munch_trans; [eapply munch_weaken; [| exact MU4]| eapply munch_weaken; [| exact MU5]];
        unfold sub_fp, W; cbn [outside]; intros x Hx; tauto. }
    assert (WM05 : wmono psegsUS m m5).
    { eapply wmono_trans; [exact WM1|]. eapply wmono_trans; [exact WM2|]. eapply wmono_trans; [exact WM3|].
      eapply wmono_trans; [exact WM4| exact WM5]. }
    assert (STL1 : stk psegsUS m1 (ac_lo F) (ac_sp F - 352)).
    { eapply stk_transport_disjoint; [exact STL| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [bnd| exact I]. }
    assert (STL2 : stk psegsUS m2 (ac_lo F) (ac_sp F - 352)).
    { eapply stk_transport_disjoint; [exact STL1| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [bnd| exact I]. }
    assert (STL3 : stk psegsUS m3 (ac_lo F) (ac_sp F - 352)).
    { eapply stk_transport_disjoint; [exact STL2| exact MU3| exact WM3|]. cbn [disjoint_from]. split; [bnd| exact I]. }
    assert (STL4 : stk psegsUS m4 (ac_lo F) (ac_sp F - 352)).
    { eapply stk_transport_disjoint; [exact STL3| exact MU4| exact WM4|]. cbn [disjoint_from]. split; [bnd| exact I]. }
    assert (STL5 : stk psegsUS m5 (ac_lo F) (ac_sp F - 352)).
    { eapply stk_transport_disjoint; [exact STL4| exact MU5| exact WM5|]. cbn [disjoint_from]. split; [bnd| exact I]. }
    eapply evt_cut.
    { eapply (FLAG (ac_sp F - 352) (ac_sp F + SU_V_OFF) c5 P (ac_lo F) m5 FR fc);
        [exact VA5| exact PB5| exact MI5| exact PRE5| exact FOK| exact STL5| bnd| bnd| exact PLEN]. }
    cbv beta. intros ms6 (x1' & x11' & x12' & x13' & m6 & -> & MU6 & WM6 & MI6 & VA6 & PB6 & STL6).
    rewrite (ret_pc_even SU3_RET_FLAG) by (unfold SU3_RET_FLAG; cbn; lia).
    rewrite <- FV.
     
    assert (MU06 : munch W m m6) by (eapply munch_trans; [exact MU05| exact MU6]).
    assert (WM06 : wmono psegsUS m m6) by (eapply wmono_trans; [exact WM05| exact WM6]).
    assert (WB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow, W. repeat constructor; cbn [fst snd]; bnd. }
    assert (ST6 : stk psegsUS m6 (ac_lo F) (ac_sp F)).
    { eapply stk_merge; [exact STL6| | bnd].
      eapply stk_transport_disjoint; [exact STU| exact MU06| exact WM06|]. unfold W. cbn [disjoint_from].
      split; [bnd| split; [bnd| split; [bnd| exact I]]]. }
    assert (MC6 : MemInvSUc librep hp F d6 st m6 c6).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d6 st m m6 W c c6 AOK MC MU06 WM06 WB MI6 ST6 VA6 REL6 WF6);
        try first [ reflexivity | exact KA | exact KH | exact KT | exact KB | exact KP | exact KC | exact KS | exact KN
                  | (rewrite DST6; apply Z.le_refl) ]. }
    assert (PR06 : presSU F (winArmSU F) m m6) by exact (presSU_w3U F st (LA ++ LBL) m m6 AOK HP MU06 WM06).
    assert (FRM6 : rw_cells psegsUS m6 (ac_sp F - 352) (fr3U loc sv)).
    { eapply rw_cells_transport; [exact FRM| exact MU06| exact WM06|]. rewrite FSZ. unfold W. cbn [disjoint_from].
      split; [bnd| split; [bnd| split; [bnd| exact I]]]. }
     
    eapply su3_s6.
    apply evt_done.
    assert (FAR : rw_cells psegsUS m6 (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]]).
    { pose proof MC6 as (LA6 & LBL6 & _ & _ & _ & _ & _ & _ & _ & LR6 & _). exact (LR_FA_READY _ _ _ _ _ LR6). }
    assert (NSD : (16 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.ZALLOC_STACK <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in NSD.
    unfold SU3_NEW. change AddrUS.f_new_stream with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.new_stream_siteA_r2.U_NEW_STREAM.
    eapply implMD_bind.
    { eapply (NEW_STREAM LR_FRAME LR_VM LR_ARENA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e TW F d6 st m6 c6 (ac_sp F - 352) FR fc).
      - exact AOK.
      - exact MC6.
      - exact DI6.
      - exact FAR.
      - bnd.
      - bnd.
      - exact SPD16.
      - unfold SU3_RET_NEW; vm_compute; reflexivity.
      - exact FC. }
    cbv beta. intros ok d7 st7 ms7 PO7.
    destruct PO7 as (q0 & q1 & q2 & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & q3 & q4 & q5 & q6 & m7 & -> & SO7 & KEEP7 & PR7 & RES7).
    rewrite (ret_pc_even SU3_RET_NEW) by (unfold SU3_RET_NEW; cbn; lia).
    assert (FRM7 : rw_cells psegsUS m7 (ac_sp F - 352) (fr3U loc sv)) by (apply KEEP7; [exact FRM6| lia| rewrite FSZ; bnd]).
    assert (PR07 : presSU F (winArmSU F) m m7).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR06|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono; [| exact PR7]. intros a X. left. exact X. }
    replace (-2 + u1 mod 12) with (u1 mod 12 - 2) by ring.
    pose proof (Z.mod_pos_bound u1 12 ltac:(lia)) as M12. pose proof (Z.mod_pos_bound u2 11 ltac:(lia)) as M11.
    pose proof (Z.mod_pos_bound u3 6 ltac:(lia)) as M6.
    pose proof (wb_range3U u4 u5) as WBR.
    destruct ok.
    2: {  
      destruct RES7 as (ED7 & A0 & MC7). subst d7. rewrite A0. cbn [negb].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (su3_s7 _ 0 u1 u2 u3 (Z.b2z pl));
        [lia| exact U8R1| exact U8R2| exact U8R3| destruct pl; cbn; [right| left]; reflexivity| |
         intros X; exfalso; exact (X eq_refl)| intros X; exfalso; exact (X eq_refl)].
      intros _. apply evt_done. cbv beta iota zeta.
      apply implMD_ret. apply evt_done.
      eapply (exit3U F d d6 m m7 sv _ _ st7 DSL_SKIP loc);
        [exact FC| unfold DSL_SKIP; lia| exists c6; exact MC7| exact FRM7| exact PR07|].
      eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]. }
     
    destruct RES7 as (p & A & ED7 & A0 & RB & LIVE & MC7 & FZ). rewrite A0. cbn [negb].
    pose proof MC7 as (LA7 & LBL7 & V7 & REL7 & WF7 & _).
    assert (DI7 : dinv d7) by (rewrite ED7; apply zgrant_dinv3U; [exact DI6| rewrite <- ED7; exact WF7| lia]).
    assert (EAN7 : d_alloc_n d7 = d_alloc_n d6) by (rewrite ED7; reflexivity).
    assert (D2D : (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.deflateInit2_siteOSU.DEFLATEINIT2_DEPTH_SU <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in D2D.
    assert (AN0 : 0 <= d_alloc_n d7) by exact (proj1 (vw_alloc_n _ (di_wf _ DI7))).
    assert (ANB : d_alloc_n d7 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS < 2^31) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS in *; rewrite EAN7, KN; lia).
    assert (EA7' : exists (pp : bptr) (tl : list (bptr * Z)), d_arena d7 = (pp, 128) :: tl) by (exists p, (d_arena d6); rewrite ED7; reflexivity).
    assert (PVA : A + 16 = mv_arena (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zalloc_siteA_r2.zgrow_c c6 A (16 + 112)) + 16) by reflexivity.
    assert (PVR : 0 <= A + 16 < 2^64) by (clear - RB AH; unfold rblock_range in RB; lia).
    assert (PVN : A + 16 <> 0) by (clear - RB; unfold rblock_range in RB; lia).
    assert (PC6 : d_pc d6 <= d_fe d6) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF56).
    assert (MF67 : mf 0 d6 d7) by (rewrite ED7; apply zgrant_mf3U; exact PC6).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    destruct pl eqn:PLE.
    +  
      eapply (su3_s7 _ (A + 16) u1 u2 u3 1);
        [exact PVR| exact U8R1| exact U8R2| exact U8R3| right; reflexivity| intros X; exfalso; exact (PVN X)|
         intros _ X; discriminate X|].
      intros _ _ y14.
      eapply su3_di.
      apply evt_done. cbn beta iota zeta.
      unfold SU3_DINIT2. change AddrUS.f_deflateInit2_ with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.U_DEFLATEINIT2_.
      eapply implMD_bind.
      { eapply (DINIT2 F d7 st7 m7 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zalloc_siteA_r2.zgrow_c c6 A (16 + 112)) (A + 16) (u1 mod 12 - 2) MAX_WBITS DEF_MEM_LEVEL
                  Z_DEFAULT_STRATEGY (ac_sp F - 352) (fr3U loc sv)).
        - exact AOK.
        - exact MC7.
        - exact DI7.
        - exact FRM7.
        - rewrite FSZ; bnd.
        - exact SPD16.
        - bnd.
        - bnd.
        - exact (vw_sched32 _ (di_wf _ DI7)).
        - exact AN0.
        - exact ANB.
        - exact (vw_cfg _ (di_wf _ DI7)).
        - exact (di_ids _ DI7).
        - exact EA7'.
        - exact PVA.
        - exact FZ.
        - clear - M12; lia.
        - try unfold MAX_WBITS; lia.
        - try unfold DEF_MEM_LEVEL; lia.
        - try unfold Z_DEFAULT_STRATEGY; lia.
        - unfold SU3_RET_DI; vm_compute; reflexivity.
        - exact FC.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - apply f_equal. unfold SU3_VER. vm_compute. reflexivity.
        - reflexivity. }
      cbv beta. intros [os zr] d8 st8 ms8 PO8.
      destruct PO8 as (u0' & u3' & u4' & b1' & b2' & b3' & b4' & b5' & b6' & b7' & u5' & u6' & u7' & u8' & FR8 & fc8 & m8 & nb & -> & FC8
                       & RC8 & ED8 & AN8 & NB8 & ND8 & PR8 & FRM8 & OS8).
      rewrite (ret_pc_even SU3_RET_DI) by (unfold SU3_RET_DI; cbn; lia).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply su3_s8a.
      apply evt_done.
      pose proof ANB as ANB'. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS in AN8, ANB'.
      assert (DI8 : dinv d8)
        by (rewrite ED8; apply dinv_init3U; [exact DI7| clear - AN8; lia| clear - AN8 ANB'; lia| exact NB8| exact ND8]).
      assert (PRA8 : presSU F (winArmSU F) m m8).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR07|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono; [| exact PR8]. intros a []. }
      assert (MF78 : mf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS d7 d8).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF67) as PCFE7. rewrite ED8. apply mf_init3U; [exact PCFE7|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS. clear - AN8. lia. }
      assert (MF08 : mf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS d d8).
      { eapply mf_mono; [eapply mf_trans; [eapply mf_trans; [exact MF06| exact MF67| lia..]| exact MF78| ..]| ];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS; lia. }
      change (Z.b2z true) with 1. try change MAX_WBITS with 15.
      eapply (mid3U F d m sv d8 st8 m8 _ loc (u1 mod 12 - 2) 15 (u2 mod 11) (u3 mod 6) 1 (A + 16) os zr);
        first [ exact AOK| exact ROOM| exact DI8| exact LSV| exact FC8| exact FRM8| exact PRA8| exact XK| exact MF08| exact RC8
              | exact OS8
              | (destruct os as [dsx|]; [exact OS8| destruct OS8 as (RN & _ & MN & XN); split; [exact RN| split; [exact MN| exact XN]]])
              | (clear - M12; lia) | (clear - M11; lia) | (clear - M6; lia) | (clear; lia)
              | (right; reflexivity)
              | (exists A; split; [reflexivity| exact RB])
              | (clear - RB AH; unfold rblock_range in RB; lia)
              ].
    +  
      eapply (su3_s7 _ (A + 16) u1 u2 u3 0);
        [exact PVR| exact U8R1| exact U8R2| exact U8R3| left; reflexivity| intros X; exfalso; exact (PVN X)| |
         intros _ X; discriminate X].
      intros _ _ ? ? ? ? ?.
      eapply su3_s8b.
      apply evt_done. cbn beta iota zeta.
      unfold SU3_DINIT2. change AddrUS.f_deflateInit2_ with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.U_DEFLATEINIT2_.
      eapply implMD_bind.
      { eapply (DINIT2 F d7 st7 m7 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zalloc_siteA_r2.zgrow_c c6 A (16 + 112)) (A + 16) (u1 mod 12 - 2) (su3_wb u4 u5) (u2 mod 11)
                  (u3 mod 6) (ac_sp F - 352) (fr3U loc sv)).
        - exact AOK.
        - exact MC7.
        - exact DI7.
        - exact FRM7.
        - rewrite FSZ; bnd.
        - exact SPD16.
        - bnd.
        - bnd.
        - exact (vw_sched32 _ (di_wf _ DI7)).
        - exact AN0.
        - exact ANB.
        - exact (vw_cfg _ (di_wf _ DI7)).
        - exact (di_ids _ DI7).
        - exact EA7'.
        - exact PVA.
        - exact FZ.
        - clear - M12; lia.
        - clear - WBR; lia.
        - clear - M11; lia.
        - clear - M6; lia.
        - unfold SU3_RET_DI2; vm_compute; reflexivity.
        - exact FC.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - apply f_equal. unfold SU3_VER. vm_compute. reflexivity.
        - reflexivity. }
      cbv beta. intros [os zr] d8 st8 ms8 PO8.
      destruct PO8 as (u0' & u3' & u4' & b1' & b2' & b3' & b4' & b5' & b6' & b7' & u5' & u6' & u7' & u8' & FR8 & fc8 & m8 & nb & -> & FC8
                       & RC8 & ED8 & AN8 & NB8 & ND8 & PR8 & FRM8 & OS8).
      rewrite (ret_pc_even SU3_RET_DI2) by (unfold SU3_RET_DI2; cbn; lia).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply su3_s9.
      apply evt_done.
      pose proof ANB as ANB'. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS in AN8, ANB'.
      assert (DI8 : dinv d8)
        by (rewrite ED8; apply dinv_init3U; [exact DI7| clear - AN8; lia| clear - AN8 ANB'; lia| exact NB8| exact ND8]).
      assert (PRA8 : presSU F (winArmSU F) m m8).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR07|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono; [| exact PR8]. intros a []. }
      assert (MF78 : mf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS d7 d8).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF67) as PCFE7. rewrite ED8. apply mf_init3U; [exact PCFE7|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS. clear - AN8. lia. }
      assert (MF08 : mf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS d d8).
      { eapply mf_mono; [eapply mf_trans; [eapply mf_trans; [exact MF06| exact MF67| lia..]| exact MF78| ..]| ];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_TICKS; lia. }
      change (Z.b2z false) with 0.
      eapply (mid3U F d m sv d8 st8 m8 _ loc (u1 mod 12 - 2) (su3_wb u4 u5) (u2 mod 11) (u3 mod 6) 0 (A + 16) os zr);
        first [ exact AOK| exact ROOM| exact DI8| exact LSV| exact FC8| exact FRM8| exact PRA8| exact XK| exact MF08| exact RC8
              | exact WBR
              | exact OS8
              | (destruct os as [dsx|]; [exact OS8| destruct OS8 as (RN & _ & MN & XN); split; [exact RN| split; [exact MN| exact XN]]])
              | (clear - M12; lia) | (clear - M11; lia) | (clear - M6; lia)
              | (left; reflexivity)
              | (exists A; split; [reflexivity| exact RB])
              | (clear - RB AH; unfold rblock_range in RB; lia)
              ].
  Qed.

  Lemma SU_A03_of_core :
    arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 3%N ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A03.SU_A03_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK3S BKK3S.
    intros CORE. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A03.SU_A03_stmt.
    exact (arm_stmtSUxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 3%N CORE BK3S BKK3S).
  Qed.

   
  Theorem SU_A03_proof : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A03.SU_A03_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK3S BKK3S DINIT2 FLAG GZS_LE HPUT_SU LR_ARENA LR_FA_READY LR_FRAME LR_VM MSG NEW_STREAM NOTE TW Z3S.
    exact (SU_A03_of_core su3_core).
  Qed.
End Arm3SU.
