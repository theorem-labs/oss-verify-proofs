(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require InspectPlain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS GzqS GzqLeaf SysState ZHooksS LibBlkMap GzBytesS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzqStmtPS GzLocaleP GzRheapLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP GzqLocalsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzqArmLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hget0_siteS strlen_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_Agzq_walk S_Agzq_walk2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_TAIL_REPORT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A57.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition FMT_gz_errorS : list Z := str "gz_error err=%d" ++ [10; 0].
Definition error_lineS (e : Z) : list Z := s"gz_error err=" ++ sdecZ e ++ nl.
Lemma line_gz_errorS : forall e, -2^31 <= e < 2^31 -> renders FMT_gz_errorS [PA_i e] (error_lineS e).
Proof. intros e R. unfold FMT_gz_errorS, error_lineS, nl. pp_lineG. Qed.
Lemma error_lineS_len : forall e, 1 <= zlength (error_lineS e) <= 239.
Proof.
  intros e. unfold error_lineS, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length e) as L2. cbv delta [DslBytes.byte] in L2.
  generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma error_lineS_bytes : forall e, Forall (fun ch => 0 <= ch < 256) (error_lineS e).
Proof.
  intros. unfold error_lineS, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma unsigned_small57 : forall z, 0 <= z < 2^64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z H. rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply Z.mod_small. exact H. Qed.

 
Lemma rw_cells_C8_eq57 : forall m A (x y : word), rw_cells psegsS m A [C8 x] -> rw_cells psegsS m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.

 
Lemma gzrep_err57 : forall segs gz_defrep gz_infrep (m : word -> option byte) L p g,
  GzStateP.gzrep segs gz_defrep gz_infrep m L p g -> 0 < p ->
  exists ma, GzqLeaf.gzerror_cells segs m p (GzStateS.gz_mode g) (GzStateS.gz_err g) (bv_unsigned (Z_to_bv 64 ma))
             /\ GzStateP.msg_ok segs m L g ma /\ rw_cells segs m (p + 128) [C8 (Z_to_bv 64 ma)].
Proof.
  intros segs gz_defrep gz_infrep m L p g HR P0.
  pose proof (GzqRepCellsP.gzrep_bounds segs gz_defrep gz_infrep m L p g HR) as (B0 & B1 & Hr).
  destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                  Hs & Hc & L1 & L2 & L3 & L4 & _ & Hrest & _).
  destruct Hrest as (_ & _ & HM & _).
  unfold GzStateS.gz_ranges in Hr. exists ma.
  pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 25 1 Hc) as X; cbn in X.
  split; [| split; [exact HM | exact X]].
  unfold GzqLeaf.gzerror_cells.
  split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|].
  split; [pose proof (bv_unsigned_in_range 64 (Z_to_bv 64 ma)) as R; unfold bv_modulus in R; exact R|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 4 1 Hc) as Y; cbn in Y; exact Y|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 23 1 Hc) as Y; cbn in Y; exact Y|].
  rewrite Z_to_bv_bv_unsigned. exact X.
Qed.

 
Lemma nonul57 : forall s, Forall (fun c => 0 < c < 256) s -> ~ In (Z_to_bv 8 0) (map (Z_to_bv 8) s).
Proof.
  intros s F H. apply in_map_iff in H as (c & E & I). pose proof (proj1 (Forall_forall _ _) F c I) as R.
  assert (U : forall z, 0 <= z < 256 -> bv_unsigned (Z_to_bv 8 z) = z).
  { intros z Hz. rewrite Z_to_bv_unsigned. change (bv_modulus 8) with 256. apply Z.mod_small. exact Hz. }
  cbv beta in R. apply (f_equal bv_unsigned) in E. rewrite (U c), (U 0) in E by lia. lia.
Qed.

 
Lemma str_static_slack57 : forall m a s, Pf_iface.str_static a s = true -> mem_inv psegsS m ->
  GzLocaleP.STRSLACK_OK psegsS m a (map (Z_to_bv 8) s) /\ 0 < a /\ a + zlength s + 1 <= 2^64.
Proof.
  intros m a s H MI. unfold Pf_iface.str_static in H.
  destruct (image_bytes psegsS (a + zlength s + 1) (Z.to_nat (Pf_iface.str_pad a s))) as [sl|] eqn:EI; [|discriminate H].
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H3. apply Z.leb_le in H4.
  pose proof (image_bytes_length _ _ _ _ EI) as LS.
  assert (SP : 0 <= Pf_iface.str_pad a s < 8) by (unfold Pf_iface.str_pad; apply Z.mod_pos_bound; lia).
  assert (SS : a + zlength s + 1 + Pf_iface.str_pad a s < 2^64).
  { match type of H4 with _ <= ?X => assert (X < 2^64) by (vm_compute; reflexivity) end. lia. }
  assert (ZL : zlength s = Z.of_nat (length s)) by reflexivity.
  split; [| split; lia].
  exists sl. split.
  - apply ro_bytes_at; [exact MI | lia | |].
    + rewrite length_app, length_map. cbn [length]. rewrite LS. lia.
    + apply ro_bytes_b_sound. exact H1.
  - rewrite LS. rewrite Z2Nat.id by lia. unfold Pf_iface.str_pad in *. rewrite length_map, <- ZL. lia.
Qed.

 
Lemma stk_store4_57 : forall (m m' : word -> option byte) lo hi q w, stk psegsS m lo hi -> munch [(q, q + 4)] m m' ->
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

 
Lemma presS_of_munch_out57 : forall F (Wn : Z -> Prop) W (m m' : word -> option byte), munch W m m' -> wmono psegsS m m' ->
  (forall a, 0 <= a < 2^64 -> pclientS F Wn a -> outside W a) -> presS F Wn m m'.
Proof.
  intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
Qed.

Section Arm57S.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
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

  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis note_siteGS : note_siteGS.note_siteGS_stmt.
  Hypothesis hget0_siteS : hget0_siteS.hget0_siteS_stmt.
  Hypothesis strlen_spec_r2 : strlen_spec_r2.strlen_spec_r2_stmt.
  Hypothesis S_TAIL_REPORT_E1 : S_TAIL_REPORT_E1_stmt librep hp.
  Hypothesis Z57S : zstepS 57%N = ArmsGzqS.op_gz_error ps_so set_so_ps.
  Hypothesis BK57S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 57%N.
  Hypothesis BKK57S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 57%N.

   
  Lemma msgstr57 : forall st LB (m : mem) (L : N -> option block) g ma p,
    GzStateP.msg_ok psegsS m L g ma -> GzStateS.gz_ranges g -> RHEAP st LB m ->
    (forall b k, L b = Some k -> In k LB) -> mem_inv psegsS m -> p <> 0 ->
    GzqLeaf.gz_mode_ok (GzStateS.gz_mode g) = true ->
    let r := GzqLeaf.gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p (GzStateS.gz_mode g) (GzStateS.gz_err g)
               (bv_unsigned (Z_to_bv 64 ma)) in
    exists bs, GzqS.gz_msgstr g = Some bs /\ 0 < r /\ r + zlength bs + 1 <= 2^64
               /\ Forall (fun c => 0 < c < 256) bs /\ GzLocaleP.STRSLACK_OK psegsS m r (map (Z_to_bv 8) bs).
  Proof using.
    intros st LB m L g ma p HM HR HP HL MI PNZ MO r.
    assert (VAL : GzqS.gz_valid g = true) by exact MO.
    subst r. unfold GzqLeaf.gzerror_ret, GzqS.gz_msgstr. rewrite VAL, MO. rewrite (proj2 (Z.eqb_neq p 0) PNZ).
    cbn [negb]. change Z_MEM_ERROR with (-4).
    destruct (Z.eqb_spec (GzStateS.gz_err g) (-4)) as [E4|E4].
    - exists GzqS.gz_oom_bytes. split; [reflexivity|].
      assert (S1 : Pf_iface.str_static AddrPS.a_gzerror_1 GzqS.gz_oom_bytes = true) by (vm_compute; reflexivity).
      destruct (str_static_slack57 m _ _ S1 MI) as (SLK & A0 & A1).
      split; [exact A0|]. split; [exact A1|]. split; [vm_compute; repeat constructor; discriminate|]. exact SLK.
    - unfold GzStateP.msg_ok in HM. pose proof (GzBytesS.gz_bytes_ok_msg g (GzBytesS.gz_ranges_bytes g HR)) as MB.
      unfold GzBytesS.msg_bytes_ok in MB.
      destruct (GzStateS.gz_msg g) as [|b s] eqn:EM.
      + subst ma. change (bv_unsigned (Z_to_bv 64 0)) with 0. cbn [Z.eqb].
        exists []. split; [reflexivity|].
        assert (S2 : Pf_iface.str_static AddrPS.a_gzerror_2 [] = true) by (vm_compute; reflexivity).
        destruct (str_static_slack57 m _ _ S2 MI) as (SLK & A0 & A1).
        split; [exact A0|]. split; [exact A1|]. split; [constructor| exact SLK].
      + destruct HM as (_ & (k & Hk & HA & Hn) & HC).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (HL b k Hk)) as (R1 & R2 & R3 & R4 & R5).
        pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
        assert (MR : 0 < ma < 2^64) by (rewrite <- HA; lia).
        rewrite (unsigned_small57 ma) by lia. rewrite (proj2 (Z.eqb_neq ma 0)) by lia.
        exists s. split; [reflexivity|].
        assert (ZL : zlength s = Z.of_nat (length s)) by reflexivity.
        split; [lia|]. split; [rewrite ZL; rewrite <- HA; lia|]. split; [exact MB|].
        pose proof (rw_cells_bytes_at _ _ _ _ HC) as BS. cbn [cells_bytes cbytes] in BS. rewrite app_nil_r in BS.
        unfold GzStateP.zbytes in BS. rewrite map_app in BS. cbn [map] in BS.
        eapply (GzRheapLawsP.gz_rheap_slack_P st LB m k); [exact HP | exact (HL b k Hk) | exact BS | lia |].
        rewrite length_map. lia.
  Qed.

  Theorem gzerror_S_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 57%N.
  Proof using LR_FRAME LR_HP_NZ LR_KINDS LR_VM S_TAIL_REPORT_E1 TW Z57S hget0_siteS note_siteGS strlen_spec_r2.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR _.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((57 =? 27)%N) with false. change ((28 <=? 57)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia)))).
    rewrite Z57S. unfold ArmsGzqS.op_gz_error, ArmsGzqS.gzq_handle.
    rewrite <- S57_ENTRY_arm. unfold wz in *.
    set (SPD := ac_sp F - S_DS_FRAME) in *.
    assert (SPA : ATOP <= SPD) by (unfold SPD, ARM_STACK_S, S_DS_FRAME in *; lia).
    assert (SPD16 : SPD mod 16 = 0) by (unfold SPD, S_DS_FRAME; rewrite Zminus_mod, A16; reflexivity).
     
    apply PA_fr_lib.implM_prefix'. apply s57_s0. apply evt_done.
    apply ZcLift.implMD_assoc_l.
    eapply implMD_bind.
    { eapply (hget0_siteS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_FRAME LR_VM LR_KINDS LR_HP_NZ F d st m c K_GZ);
        first [ exact AOK| exact MC| (cbn; tauto)
              | (match goal with |- ?G => idtac "S57_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y13 & y14 & y15 & y16 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2.
    rewrite (ret_pc_even S57_RET_HGET) by (unfold S57_RET_HGET; cbn; lia).
    unfold wz in *.
    assert (CUR0 : d_pc d <= d_fe d) by (pose proof MC as (LA0 & LBL0 & _ & _ & WF0 & _); pose proof (vw_cur _ WF0); lia).
    assert (PCB : d_pc d <= hget0_siteS.hget0_pcS d <= d_fe d).
    { unfold hget0_siteS.hget0_pcS. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    set (d2 := sd_pc d (hget0_siteS.hget0_pcS d)) in *.
    set (c2 := set_pc c (hget0_siteS.hget0_pcS d)) in *.
    set (pv := hget0_siteS.hget0_a0S c w) in *.
    assert (MF2 : mf 0 d d2) by (apply mf_sd_pcG; exact PCB).
    assert (PRA2 : presS F (winArmS F) m m2) by (eapply presS_monoG; [exact PR2| intros q X; left; exact X]).
     
    assert (SV2 : rw_cells psegsS m2 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsS); [exact SV| exact MU2| exact WM2|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold SPD, S_DS_FRAME, S_V_OFF; lia
        | rewrite cells_size_map_C8G, LSV; unfold SPD, S_DS_SAVES_OFF, S_DS_FRAME, S_V_OFF; lia]. }
    assert (LOC2 : rw_cells psegsS m2 SPD [CB 232 loc]).
    { eapply (rw_cells_transport psegsS); [exact LOC| exact MU2| exact WM2|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold SPD, S_DS_FRAME, S_V_OFF; lia
        | cbn; unfold SPD, S_DS_FRAME, S_V_OFF; lia]. }
    destruct (GzqLocalsP.locals_split112 psegsS m2 SPD loc LOC2) as (lx & lw & ly & SPL2).
    pose proof (GzqLocalsP.locals_e_cell psegsS m2 SPD lx lw ly SPL2) as CW2.
    pose proof (GzqRepCellsP.rw_cells_slice psegsS m2 _ _ 0 1 SPL2) as LX2. cbn in LX2. rewrite ?Z.add_0_r in LX2.
    pose proof (GzqRepCellsP.rw_cells_slice psegsS m2 _ _ 2 1 SPL2) as LY2. cbn in LY2.
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & BRK2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22
                       & IB32 & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZ2).
     
    assert (MCE : forall (mA mB : mem) (dA : DS) (cA : vmc) (wv : word),
               MemInvSc librep hp F dA st mA cA ->
               munch [(SPD + 112, SPD + 116)] mA mB -> wmono psegsS mA mB -> rw_cells psegsS mB (SPD + 112) [C4 wv] ->
               mem_inv psegsS mB -> MemInvSc librep hp F dA st mB cA).
    { intros mA mB dA cA wv MCA MU WM CQ MI.
      pose proof MCA as (LAa & LBLa & VA & RELA & WFA & CHa & SCRa & HPa & BRKa & LRa & AEFa & SOa & PAYa & CFGa & IB1a & IB2a
                         & IB3a & ERRa & UPa & URa & SYSa & SBa & MEMIa & STA & AUXa & GZa).
      assert (STB : stk psegsS mB (ac_lo F) (ac_sp F)).
      { apply (stk_store4_57 mA mB (ac_lo F) (ac_sp F) (SPD + 112) wv STA); [| exact WM| exact CQ| unfold SPD, S_DS_FRAME in *; lia].
        replace (SPD + 112 + 4) with (SPD + 116) by lia. exact MU. }
      assert (VB : VAT psegsS mB (ac_sp F + S_V_OFF) cA).
      { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact VA| exact MU| exact WM|].
        cbn [disjoint_from]. unfold SPD, S_DS_FRAME, S_V_OFF. split; [lia| exact I]. }
      eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F dA dA st mA mB _ cA cA);
        first [ exact AOK| exact MCA| exact MU| exact WM| exact MI| exact STB| exact VB| exact RELA| exact WFA
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd];
                 unfold SPD, ARM_STACK_S, S_TR_FRAME, S_DS_FRAME, S_V_OFF in *; lia)
              | reflexivity | apply Z.le_refl
              | (match goal with |- ?G => idtac "S57_MCE_LEFT" G end; fail 1) ]. }
    assert (KB : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < SPD).
    { intros b a Hb Hr. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_or_app _ _ _ (or_introl Hb)))
        as (_ & _ & _ & R4 & _). clear - R4 Hr SPA. lia. }
    assert (GT : GLOBALS_TOP <= SPD) by (clear - SPA AL; unfold GLOBALS_TOP in *; lia).
     
    assert (FRAME_ST : forall (mA mB : mem),
               munch [(SPD + 112, SPD + 116)] mA mB -> wmono psegsS mA mB ->
               rw_cells psegsS mA SPD [CB 112 lx] -> rw_cells psegsS mA (SPD + 116) [CB 116 ly] ->
               rw_cells psegsS mA (SPD + S_DS_SAVES_OFF) (map C8 sv) ->
               rw_cells psegsS mB SPD [CB 112 lx] /\ rw_cells psegsS mB (SPD + 116) [CB 116 ly]
               /\ rw_cells psegsS mB (SPD + S_DS_SAVES_OFF) (map C8 sv)
               /\ presS F (winArmS F) mA mB).
    { intros mA mB MU WM X1 X2 X3.
      split; [eapply (rw_cells_transport psegsS); [exact X1| exact MU| exact WM| cbn [cells_size csize disjoint_from]; split; [lia| exact I]]|].
      split; [eapply (rw_cells_transport psegsS); [exact X2| exact MU| exact WM| cbn [cells_size csize disjoint_from]; split; [lia| exact I]]|].
      split; [eapply (rw_cells_transport psegsS); [exact X3| exact MU| exact WM|];
              rewrite cells_size_map_C8G, LSV; cbn [disjoint_from]; unfold S_DS_SAVES_OFF; split; [lia| exact I]|].
      eapply presS_of_munch_out57; [exact MU| exact WM|].
      intros a Ha HC. cbn [outside]. split; [| exact I].
      intros Hq. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      + apply H2. unfold winArmS. right. unfold winDS, SPD, S_DS_SAVES_OFF in *. lia.
      + pose proof (KB b a Hb Hr). lia.
      + lia. }
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s57_s1 _ pv SPD lw m2 FR fc); [exact A0R| exact CW2| exact MEMI2|].
    intros m3 CW3 MU3 WM3 MI3.
    destruct (FRAME_ST m2 m3 MU3 WM3 LX2 LY2 SV2) as (LX3 & LY3 & SV3 & PR23).
    assert (MC3 : MemInvSc librep hp F d2 st m3 c2) by exact (MCE m2 m3 d2 c2 _ MC2 MU3 WM3 CW3 MI3).
    split.
    -  
      intros PZ. apply evt_done.
      destruct w as [[slot e]|].
      + exfalso. destruct FOUND as (_ & _ & _ & _ & _ & P0). unfold pv in PZ. lia.
      + cbv iota. rewrite bindD_retD. cbv iota. apply implMD_ret. apply evt_done.
        assert (J3 : rw_cells psegsS m3 SPD [CB 112 lx; C4 (Z_to_bv 64 0); CB 116 ly]).
        { apply (GzqLocalsP.rw_cells_app2 psegsS m3 _ [CB 112 lx] [C4 (Z_to_bv 64 0); CB 116 ly]); [exact LX3|].
          replace (SPD + Z.of_nat (cells_size [CB 112 lx])) with (SPD + 112) by reflexivity.
          apply (GzqLocalsP.rw_cells_app2 psegsS m3 _ [C4 (Z_to_bv 64 0)] [CB 116 ly]); [exact CW3|].
          replace (SPD + 112 + Z.of_nat (cells_size [C4 (Z_to_bv 64 0)])) with (SPD + 116) by (cbn; lia).
          exact LY3. }
        destruct (GzqLocalsP.locals_merge112 psegsS m3 _ _ _ _ J3) as (loc3 & LOC3).
        unfold arm_postS.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM|]. split; [unfold DSL_SKIP; lia|]. split; [exists c2; exact MC3|].
        split; [exact SV3|]. split; [exact LOC3|].
        split; [eapply PA_fr_lib.presS_trans; [exact PRA2| exact PR23]|].
        eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
    -  
      intros PNZ.
      destruct w as [[slot e]|]; [| exfalso; apply PNZ; reflexivity].
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0).
       
      destruct (LR_KINDS m2 d2 (pws c2) LA2 LBL2 LR2) as (KE & KG & _).
      assert (DH2 : d_h d2 = d_h d) by (unfold d2; destruct d; reflexivity).
      assert (EN0 : nthN slot (d_h d2) h_empty = e) by (rewrite DH2; symmetry; exact EE).
      pose proof WF2 as WF20. destruct WF20 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL2 _ _ _ _ _].
      assert (EIN : In e (d_h d2)).
      { rewrite <- EN0. rewrite nthN_nth. apply nth_In. rewrite WHL2. lia. }
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      pose proof (KG slot g SL ltac:(rewrite EN0; exact HPG)) as (HREP & _ & _).
      change (pws c2) with (pws c) in HREP.
      change (nthN slot (pws c) 0) with pv in HREP.
      pose proof (GzqRepCellsP.gzrep_bounds _ _ _ _ _ _ _ HREP) as (_ & PB & GRG).
      pose proof HREP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                          & _ & GMODE & _).
      destruct (gzrep_err57 psegsS _ _ m2 _ pv g HREP ltac:(lia)) as (ma & GEC2 & HM2 & CMA2).
      pose proof HREP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (k0 & Hk0 & HA0 & Hn0) & _).
      assert (K0F : In k0 (ac_lb F ++ LA2 ++ LBL2)).
      { apply in_or_app; right; apply in_or_app; right. exact (LibBlkMap.bmap_In _ _ _ _ Hk0). }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 K0F) as (KR1 & KR2 & KR3 & KR4 & KR5).
      assert (PVA : pv + 248 <= ATOP) by lia.
      assert (MODE : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g) = true).
      { unfold GzqLeaf.gz_mode_ok. destruct GMODE as [-> | ->]; [reflexivity| apply orb_true_r]. }
       
      apply evt_done.
      cbv iota. rewrite HPG. rewrite bindD_retD. cbv iota zeta.
      assert (EN : GzqS.gz_errnum g = GzStateS.gz_err g).
      { unfold GzqS.gz_errnum. change (GzqS.gz_valid g) with (GzqLeaf.gz_mode_ok (GzStateS.gz_mode g)). rewrite MODE. reflexivity. }
      rewrite EN.
      apply PA_fr_lib.implM_prefix'.
      assert (GEC3 : GzqLeaf.gzerror_cells psegsS m3 pv (GzStateS.gz_mode g) (GzStateS.gz_err g) (bv_unsigned (Z_to_bv 64 ma))).
      { destruct GEC2 as (G1 & G2 & G3 & G4 & G5 & C1 & C2 & C3).
        split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|]. split; [exact G5|].
        split; [eapply (rw_cells_transport psegsS); [exact C1| exact MU3| exact WM3| cbn [disjoint_from cells_size csize]; lia]|].
        split; [eapply (rw_cells_transport psegsS); [exact C2| exact MU3| exact WM3| cbn [disjoint_from cells_size csize]; lia]|].
        eapply (rw_cells_transport psegsS); [exact C3| exact MU3| exact WM3| cbn [disjoint_from cells_size csize]; lia]. }
       
      unfold S_GQ_ERR.
      eapply (InspectPlain.error _ pv (SPD + 112) (GzStateS.gz_mode g) (GzStateS.gz_err g)
                (bv_unsigned (Z_to_bv 64 ma)) m3 FR fc).
      { exact MI3. }
      { right. exact GEC3. }
      { right. split; [unfold SPD, S_DS_FRAME in *; lia|].
        split; [unfold SPD, S_DS_FRAME, S_TR_FRAME in *; lia|].
        split; [exists (Z_to_bv 64 0); exact CW3| right; lia]. }
      { intros z11 z12 z13 NS. exfalso. unfold GzqLeaf.gzerror_stores in NS. rewrite MODE in NS.
        rewrite (proj2 (Z.eqb_neq pv 0)) in NS by lia.
        rewrite (proj2 (Z.eqb_neq (SPD + 112) 0)) in NS by lia.
        cbn in NS. discriminate NS. }
      intros m4 z11 z12 z13 STO CE4 MU4 WM4 MI4.
      replace (SPD + 112 + 4) with (SPD + 116) in MU4 by lia.
      rewrite (ret_pc_even S57_RET_ERR) by (unfold S57_RET_ERR; cbn; lia).
      set (r := GzqLeaf.gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 pv (GzStateS.gz_mode g) (GzStateS.gz_err g)
                  (bv_unsigned (Z_to_bv 64 ma))) in *.
      pose proof GEC3 as (_ & _ & _ & ER3 & _). unfold GzStateS.gz_s32 in ER3.
      destruct (FRAME_ST m3 m4 MU4 WM4 LX3 LY3 SV3) as (LX4 & LY4 & SV4 & PR34).
      assert (MC4 : MemInvSc librep hp F d2 st m4 c2) by exact (MCE m3 m4 d2 c2 _ MC3 MU4 WM4 CE4 MI4).
       
      eapply (s57_s2 _ _ SPD (GzStateS.gz_err g)); [exact ER3| exact CE4|].
      apply evt_done.
      change (s"gz_error err=" ++ sdecZ (GzStateS.gz_err g) ++ nl) with (error_lineS (GzStateS.gz_err g)).
      assert (OB2 : d_out_bytes d2 = d_out_bytes d) by (unfold d2; destruct d; reflexivity).
      assert (PC2 : d_pc d2 <= d_fe d2) by (unfold d2; destruct d; cbn in *; lia).
      eapply implMD_bind.
      { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F SPD d2 st m4 c2 FMT_gz_errorS
                  (error_lineS (GzStateS.gz_err g)) [PA_i (GzStateS.gz_err g)] S_FMT_GZ_ERROR [] []);
          first [ exact AOK| exact MC4| exact FRM| exact SPD16
                | (apply rw_cells_nilG; unfold SPD, ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *; lia)
                | (apply line_gz_errorS; exact ER3)
                | apply error_lineS_len | apply error_lineS_bytes
                | (cbn [Pf_iface.args_static Pf_iface.arg_static app]; split; [| exact I]; split; [exact ER3|];
                   rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 64) with (2 ^ 64);
                   apply mod64_mod32G)
                | (match goal with |- Pf_iface.fmt_static _ _ = true => vm_compute; reflexivity end)
                | (match goal with |- fp_calls _ _ _ = [] => vm_compute; reflexivity end)
                | (change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nilG;
                   unfold SPD, S_DS_FRAME in *; lia)
                | (unfold SPD, S_DS_FRAME; cbn [cells_size Z.of_nat]; lia) | (unfold SPD, S_DS_FRAME in *; lia)
                | (match goal with |- context [zlength ?l] => change (zlength l) with 0 end;
                   unfold SPD, S_DS_FRAME, S_V_OFF in *; lia)
                | (rewrite OB2; pose proof ROOM as (_ & _ & RM3); unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; lia)
                | (unfold SPD, S_VNOTE_DEPTH, ARM_STACK_S, S_DS_FRAME in *; lia)
                | lia
                | (match goal with |- ?G => idtac "S57_NOTE_LEFT" G end; fail 1) ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6
                       & MC6 & FC6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6, MC6. subst d6.
      set (l1 := error_lineS (GzStateS.gz_err g)) in *.
      set (d6 := note_siteGS.vnote_d_S true l1 d2) in *.
      match type of MC6 with MemInvSc _ _ _ _ _ _ ?cx => set (c6 := cx) in * end.
      rewrite (ret_pc_even S57_RET_NOTE) by (unfold S57_RET_NOTE; cbn; lia).
       
      assert (SV6 : rw_cells psegsS m6 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_presSG F (winVS F)); [exact SV4| exact PR6| unfold SPD, S_DS_SAVES_OFF, S_DS_FRAME; lia|].
        intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold SPD, winVS, S_V_OFF, S_DS_SAVES_OFF, S_DS_FRAME in *. lia. }
      assert (LX6 : rw_cells psegsS m6 SPD [CB 112 lx]).
      { eapply (rw_cells_presSG F (winVS F)); [exact LX4| exact PR6| unfold SPD; lia|].
        intros q Hq X. cbn in Hq. unfold SPD, winVS, S_V_OFF, S_DS_FRAME in *. lia. }
      assert (LY6 : rw_cells psegsS m6 (SPD + 116) [CB 116 ly]).
      { eapply (rw_cells_presSG F (winVS F)); [exact LY4| exact PR6| unfold SPD; lia|].
        intros q Hq X. cbn in Hq. unfold SPD, winVS, S_V_OFF, S_DS_FRAME in *. lia. }
      assert (CE6 : rw_cells psegsS m6 (SPD + 112) [C4 (Z_to_bv 64 (GzStateS.gz_err g))]).
      { eapply (rw_cells_presSG F (winVS F)); [exact CE4| exact PR6| unfold SPD; lia|].
        intros q Hq X. cbn in Hq. unfold SPD, winVS, S_V_OFF, S_DS_FRAME in *. lia. }
       
      pose proof MC6 as (LA6 & LBL6 & V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & BRK6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26
                         & IB36 & ERR6 & UP6 & UR6 & SYS6 & SB6 & MEMI6 & ST6 & AUX6 & GZ6).
      destruct (PA_model.vnote_d_same true l1 d2) as (_ & DH6 & _).
      destruct (LR_KINDS m6 d6 (pws c6) LA6 LBL6 LR6) as (_ & KG6 & _).
      assert (HPG6 : h_p (nthN slot (d_h d6) h_empty) = Some (ZO_gz g)).
      { unfold d6. rewrite DH6. rewrite EN0. exact HPG. }
      pose proof (KG6 slot g SL HPG6) as (GRP6 & _ & _).
      assert (PW6 : nthN slot (pws c6) 0 = pv) by (unfold c6, pv; destruct c; reflexivity).
      rewrite PW6 in GRP6.
      destruct (gzrep_err57 psegsS _ _ m6 _ pv g GRP6 ltac:(lia)) as (ma6 & _ & HM6 & CMA6).
      assert (CMA26 : rw_cells psegsS m6 (pv + 128) [C8 (Z_to_bv 64 ma)]).
      { eapply (rw_cells_transport psegsS); [| exact MU6| exact WM6|].
        - eapply (rw_cells_transport psegsS); [| exact MU4| exact WM4| cbn [disjoint_from cells_size csize]; lia].
          eapply (rw_cells_transport psegsS); [exact CMA2| exact MU3| exact WM3| cbn [disjoint_from cells_size csize]; lia].
        - unfold note_siteGS.noteW_GS. cbn [disjoint_from cells_size csize].
          assert (IMG : AddrPS.img_lo <= AddrPS.d___stdout_FILE /\ AddrPS.d___stdout_FILE + 232 <= AddrPS.img_hi
                        /\ AddrPS.img_lo <= addr! (AddrPS.d_stdout__buf + 0x8)
                        /\ addr! (AddrPS.d_stdout__buf + 0x8) + 1024 <= AddrPS.img_hi) by (vm_compute; repeat split; discriminate).
          clear - KR1 KR2 KR4 KR5 HA0 Hn0 PVA ALO ARS IMG. try unfold SPD in *. unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME in *.
          first [ lia | (match goal with |- ?G => idtac "S57_CMA_LEFT" G end; fail 1) ]. }
      pose proof (rw_cells_C8_eq57 _ _ _ _ CMA26 CMA6) as EMA.
      assert (BL6 : forall b k, LibBlkMap.bmap (d_blocks d6) LBL6 b = Some k -> In k (ac_lb F ++ LA6 ++ LBL6)).
      { intros b k Hk. apply in_or_app; right; apply in_or_app; right. exact (LibBlkMap.bmap_In _ _ _ _ Hk). }
      pose proof (GzqRepCellsP.gzrep_bounds _ _ _ _ _ _ _ GRP6) as (_ & _ & GRG6).
      destruct (msgstr57 st6 _ m6 _ g ma6 pv HM6 GRG6 HP6 BL6 MEMI6 ltac:(lia) MODE) as (bs & EBS & R0 & R1 & RB & SLK).
      rewrite <- EMA in R0, R1, SLK. fold r in R0, R1, SLK.
      rewrite EBS.
      assert (ZLB : 0 <= zlength bs) by (unfold zlength; lia).
      assert (RR : 0 <= r < 2^64) by lia.
       
      apply PA_fr_lib.implM_prefix'.
      eapply (s57_s3 _ r SPD (GzStateS.gz_err g) m6); [exact RR| exact ER3| exact CE6| intros RZ; lia|].
      intros _.
      destruct SLK as (slack & BSL & SLB).
      unfold S_GQ_STRLEN.
      eapply evt_mono.
      { apply (strlen_spec_r2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m6 (map (Z_to_bv 8) bs) slack);
          [ rewrite unsigned_small57 by lia; exact BSL
          | exact (nonul57 bs RB)
          | rewrite unsigned_small57 by lia; exact SLB
          | exact MEMI6 ]. }
      intros ms9 (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & m9 & -> & MU9 & WM9 & MI9 & BS9).
      rewrite (ret_pc_even S57_RET_STRLEN) by (unfold S57_RET_STRLEN; cbn; lia).
      apply PA_fr_lib.implM_prefix'. apply s57_s4.
       
      assert (TR9 : forall A cs, rw_cells psegsS m6 A cs -> rw_cells psegsS m9 A cs)
        by (intros A cs H; eapply (rw_cells_transport psegsS); [exact H| exact MU9| exact WM9| cbn; exact I]).
      assert (MC9 : MemInvSc librep hp F d6 st6 m9 c6).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d6 d6 st6 m6 m9 [] c6 c6);
          first [ exact AOK | exact MC6 | exact MU9 | exact WM9 | exact MI9 | exact REL6 | exact WF6 | reflexivity
                | apply Z.le_refl | apply N.le_refl | apply Nat.le_refl
                | (eapply (stk_transport_disjoint psegsS); [exact ST6| exact MU9| exact WM9| cbn; exact I])
                | (unfold VAT in *; apply TR9; exact V6)
                | (unfold PA_fr_lib.wbelow; repeat constructor)
                | (match goal with |- ?G => idtac "S57_MC9_LEFT" G end; fail 1) ]. }
      assert (BSP : bytes_at psegsS m9 r (map (Z_to_bv 8) bs)).
      { rewrite unsigned_small57 in BS9 by lia. apply bytes_at_app in BS9. exact (proj1 BS9). }
      assert (LL1 : zlength l1 <= 239) by (pose proof (error_lineS_len (GzStateS.gz_err g)) as X; fold l1 in X; lia).
      assert (MF26 : mf 1 d2 d6) by (unfold d6; apply PA_model.vnote_d_mf; [exact LL1| exact PC2]).
      assert (OB6 : d_out_bytes d6 + 239 < 2^63).
      { pose proof (mf_out_bytes _ _ _ MF26) as O6. pose proof ROOM as (_ & _ & RM3).
        unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. clear - RM3 O6 OB2. lia. }
       
      replace (Z_to_bv 64 S57_E1) with (wz S_TAIL_E1) by (unfold S57_E1, S_TAIL_E1; f_equal; vm_compute; reflexivity).
      replace (Z_to_bv 64 (Z.of_nat (length (map (Z_to_bv 8) bs)))) with (wz (zlength bs))
        by (rewrite length_map; reflexivity).
      apply evt_done.
      eapply implMD_bind.
      { eapply (S_TAIL_REPORT_E1 F d6 st6 m9 c6 S_LBL_MSG (GzStateS.gz_err g) r (s"  msg") bs).
        -   exact AOK.
        -   exact MC9.
        -   cbv zeta. unfold S_DS_FRAME. rewrite Zminus_mod, A16. reflexivity.
        -   cbv zeta. unfold ARM_STACK_S, S_VNOTE_DEPTH, S_DS_FRAME in *. lia.
        -   vm_compute; reflexivity.
        -   cbn; lia.
        -   exact ER3.
        -   eapply Forall_impl; [| exact RB]; cbv beta; intros; lia.
        -   unfold u8ro, F_fmt_fp_lib.zb. exact BSP.
        -   lia.
        -   lia.
        -   exact OB6.
        -   exact FRM6. }
      cbv beta. intros [] d8' st8 ms8 PO8.
      destruct PO8 as (p0 & p1 & p2 & n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & p3 & p4 & p5 & p6 & FR8 & fc8 & m8 & -> & FRM8
                       & Ed8 & MC8 & PR8 & MU8 & WM8).
      cbn [snd] in Ed8. subst d8'.
      set (l2 := firstn 239 (report_line (s"  msg") (GzStateS.gz_err g) bs)) in *.
      set (d8 := note_siteGS.vnote_d_S true l2 d6) in *.
       
      apply implMD_ret. apply evt_done.
      assert (LL2 : zlength l2 <= 239) by (subst l2; unfold zlength; rewrite length_firstn; lia).
      assert (PC6 : d_pc d6 <= d_fe d6) by (pose proof (mf_pc _ _ _ MF26); pose proof (mf_fe _ _ _ MF26); lia).
      assert (MF68 : mf 1 d6 d8) by (unfold d8; apply PA_model.vnote_d_mf; [exact LL2| exact PC6]).
      assert (MF08 : mf (0 + 1 + 1) d d8).
      { eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF26| lia| lia]| exact MF68| lia| lia]. }
       
      assert (SV8 : rw_cells psegsS m8 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_presSG F (winVS F)); [apply TR9; exact SV6| exact PR8| unfold SPD, S_DS_SAVES_OFF, S_DS_FRAME; lia|].
        intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold SPD, winVS, S_V_OFF, S_DS_SAVES_OFF, S_DS_FRAME in *. lia. }
      assert (J8 : rw_cells psegsS m8 SPD [CB 112 lx; C4 (Z_to_bv 64 (GzStateS.gz_err g)); CB 116 ly]).
      { assert (LX8 : rw_cells psegsS m8 SPD [CB 112 lx]).
        { eapply (rw_cells_presSG F (winVS F)); [apply TR9; exact LX6| exact PR8| unfold SPD; lia|].
          intros q Hq X. cbn in Hq. unfold SPD, winVS, S_V_OFF, S_DS_FRAME in *. lia. }
        assert (LY8 : rw_cells psegsS m8 (SPD + 116) [CB 116 ly]).
        { eapply (rw_cells_presSG F (winVS F)); [apply TR9; exact LY6| exact PR8| unfold SPD; lia|].
          intros q Hq X. cbn in Hq. unfold SPD, winVS, S_V_OFF, S_DS_FRAME in *. lia. }
        assert (CE8 : rw_cells psegsS m8 (SPD + 112) [C4 (Z_to_bv 64 (GzStateS.gz_err g))]).
        { eapply (rw_cells_presSG F (winVS F)); [apply TR9; exact CE6| exact PR8| unfold SPD; lia|].
          intros q Hq X. cbn in Hq. unfold SPD, winVS, S_V_OFF, S_DS_FRAME in *. lia. }
        apply (GzqLocalsP.rw_cells_app2 psegsS m8 _ [CB 112 lx] [C4 (Z_to_bv 64 (GzStateS.gz_err g)); CB 116 ly]); [exact LX8|].
        replace (SPD + Z.of_nat (cells_size [CB 112 lx])) with (SPD + 112) by reflexivity.
        apply (GzqLocalsP.rw_cells_app2 psegsS m8 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g))] [CB 116 ly]); [exact CE8|].
        replace (SPD + 112 + Z.of_nat (cells_size [C4 (Z_to_bv 64 (GzStateS.gz_err g))])) with (SPD + 116) by (cbn; lia).
        exact LY8. }
      destruct (GzqLocalsP.locals_merge112 psegsS m8 _ _ _ _ J8) as (loc8 & LOC8).
      assert (PR69 : presS F (winArmS F) m6 m9).
      { apply (presS_of_munch_out57 F _ _ m6 m9 MU9 WM9). intros a Ha HC. cbn [outside]. exact I. }
      assert (PRA8 : presS F (winArmS F) m m8).
      { eapply PA_fr_lib.presS_trans; [exact PRA2|]. eapply PA_fr_lib.presS_trans; [exact PR23|].
        eapply PA_fr_lib.presS_trans; [exact PR34|].
        eapply PA_fr_lib.presS_trans; [eapply presS_monoG; [exact PR6| intros q X; left; exact X]|].
        eapply PA_fr_lib.presS_trans; [exact PR69|].
        eapply presS_monoG; [exact PR8| intros q X; left; exact X]. }
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM8|]. split; [unfold DSL_OK; lia|].
      split; [eexists; exact MC8|]. split; [exact SV8|]. split; [exact LOC8|]. split; [exact PRA8|].
      eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

   
  Theorem S_A57_proof : S_A57.S_A57_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK57S BKK57S LR_FRAME LR_HP_NZ LR_KINDS LR_VM S_TAIL_REPORT_E1 TW Z57S hget0_siteS note_siteGS strlen_spec_r2.
    unfold S_A57.S_A57_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 57%N
             gzerror_S_core BK57S BKK57S).
  Qed.
End Arm57S.
