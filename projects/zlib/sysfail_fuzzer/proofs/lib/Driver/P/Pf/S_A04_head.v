(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Api14.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsD BudLift BlkLift BlkDef BlkWantS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_hnO PA_model PA_lib H_hsetS LocalePresS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require kill_stmtS hput_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require want_def_site_stmtOS minvc_reframe_hS LibRepDef2_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudKS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A04_mid S_A04_hw S_A04_hl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Lemma rw_cells_nil4S : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

Lemma cells_size_map_C8_4S : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. lia. Qed.

Lemma junk4_C4S4 : forall bs : list byte, length bs = 4%nat -> cells_bytes [C4 (Z_to_bv 64 (bytes_le_to_Z bs))] = bs.
Proof.
  intros bs L. cbn [cells_bytes cbytes app]. rewrite app_nil_r. unfold le4.
  assert (R : 0 <= bytes_le_to_Z bs < 2^64).
  { pose proof (bytes_le_to_Z_nonneg bs) as N. rewrite bytes_le_to_Z_le_val in *.
    pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R. rewrite length_map, L in R. cbn in R. lia. }
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. rewrite <- L. apply Z_to_le_bytes_to_Z.
Qed.
Lemma cb4_c4S4 : forall m A (bs : list byte), rw_cells psegsS m A [CB 4 bs] -> rw_cells psegsS m A [C4 (Z_to_bv 64 (bytes_le_to_Z bs))].
Proof.
  intros m A bs H.
  assert (L : length bs = 4%nat) by (destruct H as [[W _] _]; cbn in W; destruct W as [W _]; exact W).
  eapply rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  rewrite (junk4_C4S4 bs L). cbn [cells_bytes cbytes app]. rewrite app_nil_r. reflexivity.
Qed.

 
Lemma locals6_join4S : forall m A l0 w1 l1 w l2 w2,
  rw_cells psegsS m A [CB 64 l0] -> rw_cells psegsS m (A + 64) [C4 w1] -> rw_cells psegsS m (A + 68) [CB 44 l1] ->
  rw_cells psegsS m (A + 112) [C8 w] -> rw_cells psegsS m (A + 120) [CB 108 l2] -> rw_cells psegsS m (A + 228) [C4 w2] ->
  rw_cells psegsS m A [CB 64 l0; C4 w1; CB 44 l1; C8 w; CB 108 l2; C4 w2].
Proof.
  intros m A l0 w1 l1 w l2 w2 H0 H1 H2 H3 H4 H5.
  assert (H45 : rw_cells psegsS m (A + 120) ([CB 108 l2] ++ [C4 w2])).
  { apply (proj2 (rw_cells_app psegsS m (A + 120) [CB 108 l2] [C4 w2])). split; [exact H4|].
    cbn [cells_size csize]. replace (A + 120 + Z.of_nat 108) with (A + 228) by lia. exact H5. }
  assert (H345 : rw_cells psegsS m (A + 112) ([C8 w] ++ [CB 108 l2] ++ [C4 w2])).
  { apply (proj2 (rw_cells_app psegsS m (A + 112) [C8 w] _)). split; [exact H3|].
    cbn [cells_size csize]. replace (A + 112 + Z.of_nat 8) with (A + 120) by lia. exact H45. }
  assert (H2345 : rw_cells psegsS m (A + 68) ([CB 44 l1] ++ [C8 w] ++ [CB 108 l2] ++ [C4 w2])).
  { apply (proj2 (rw_cells_app psegsS m (A + 68) [CB 44 l1] _)). split; [exact H2|].
    cbn [cells_size csize]. replace (A + 68 + Z.of_nat 44) with (A + 112) by lia. exact H345. }
  assert (H12345 : rw_cells psegsS m (A + 64) ([C4 w1] ++ [CB 44 l1] ++ [C8 w] ++ [CB 108 l2] ++ [C4 w2])).
  { apply (proj2 (rw_cells_app psegsS m (A + 64) [C4 w1] _)). split; [exact H1|].
    cbn [cells_size csize]. replace (A + 64 + Z.of_nat 4) with (A + 68) by lia. exact H2345. }
  assert (H012345 : rw_cells psegsS m A ([CB 64 l0] ++ [C4 w1] ++ [CB 44 l1] ++ [C8 w] ++ [CB 108 l2] ++ [C4 w2])).
  { apply (proj2 (rw_cells_app psegsS m A [CB 64 l0] _)). split; [exact H0|].
    cbn [cells_size csize]. replace (A + Z.of_nat 64) with (A + 64) by lia. exact H12345. }
  exact H012345.
Qed.

Lemma locals_close4S : forall m A l0 w1 l1 w l2 w2,
  rw_cells psegsS m A [CB 64 l0] -> rw_cells psegsS m (A + 64) [C4 w1] -> rw_cells psegsS m (A + 68) [CB 44 l1] ->
  rw_cells psegsS m (A + 112) [C8 w] -> rw_cells psegsS m (A + 120) [CB 108 l2] -> rw_cells psegsS m (A + 228) [C4 w2] ->
  exists loc', rw_cells psegsS m A [CB 232 loc'].
Proof.
  intros m A l0 w1 l1 w l2 w2 H0 H1 H2 H3 H4 H5.
  pose proof (locals6_join4S m A l0 w1 l1 w l2 w2 H0 H1 H2 H3 H4 H5) as J.
  destruct (rw_cells_forget psegsS m A _ J) as (junk & X). exists junk. exact X.
Qed.

Lemma lor_u64S4 : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> 0 <= Z.lor a b < 2^64.
Proof.
  intros a b Ha Hb.
  assert (NN : 0 <= Z.lor a b) by (apply (proj2 (Z.lor_nonneg a b)); lia).
  split; [exact NN|].
  destruct (Z.eq_dec (Z.lor a b) 0) as [E|NE]; [rewrite E; lia|].
  assert (P : 0 < Z.lor a b) by lia.
  apply (proj2 (Z.log2_lt_pow2 _ _ P)). rewrite Z.log2_lor by lia. apply Z.max_lub_lt.
  - destruct (Z.eq_dec a 0) as [->|NA]; [cbn; lia| apply (proj1 (Z.log2_lt_pow2 a 64 ltac:(lia))); lia].
  - destruct (Z.eq_dec b 0) as [->|NB]; [cbn; lia| apply (proj1 (Z.log2_lt_pow2 b 64 ltac:(lia))); lia].
Qed.

Lemma lvl11S4 : forall b, 0 <= b < 256 -> -1 + Z.of_N (Z.to_N b mod 11) = b mod 11 - 1.
Proof. intros b Hb. rewrite N2Z.inj_mod, Z2N.id by lia. change (Z.of_N 11) with 11. lia. Qed.
Lemma strat5S4 : forall b, 0 <= b < 256 -> Z.of_N (Z.to_N b mod 5) = b mod 5.
Proof. intros b Hb. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.
Lemma choice_eqS4 : forall n (d : DS), (n <> 0)%N -> A26D.choiceD n d = ((Z.to_N (fst (A26D.u8D d)) mod n)%N, snd (A26D.u8D d)).
Proof.
  intros n d Hn. unfold A26D.choiceD. destruct (A26D.u8D d) as [b dd]. cbn [fst snd].
  destruct (N.eqb_spec n 0) as [E|_]; [contradiction| reflexivity].
Qed.

Lemma d_h_sd_hS4 : forall (d : DS) h, d_h (sd_h d h) = h.
Proof. intros [] h. reflexivity. Qed.
Lemma nthN_set_nthN_sameS4 : forall {A} i (l : list A) v dflt, (N.to_nat i < length l)%nat -> nthN i (set_nthN i l v) dflt = v.
Proof. intros A i l v dflt H. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. exact H. Qed.

Definition al16S4 (x : Z) : Prop := x mod 16 = 0.
Definition al8S4 (x : Z) : Prop := x mod 8 = 0.

Lemma s4_entry_arm : S4_ENTRY_W = S_ARM_ENTRY 4.
Proof. vm_compute. reflexivity. Qed.
Lemma s4_exit_depi : S4_EXIT = S_DEPI.
Proof. vm_compute. reflexivity. Qed.

Section ArmS4H.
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
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawS librep.
  Hypothesis LR_DEF_HN_SET : LibRepDef2_r2.LR_DEF_HN_SET_stmt librep.
  Hypothesis LR_WORDS_APART : LibRepDef_r2.LR_WORDS_APART_stmt librep.
  Hypothesis Z4S : zstepS 4%N = ZArmsGen.op_def_params_r2 raw_malloc raw_free ps_so set_so_ps.
  Hypothesis KILL_S : kill_stmtS.KILL_S_stmt KD KI KG librep hp.
  Hypothesis HPUT_S : hput_siteS.hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis want_def_site_stmtOS : want_def_site_stmtOS.want_def_site_stmtOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis RFH : minvc_reframe_hS.minvc_reframe_hS_stmt librep hp.

   
  Lemma exit4S : forall F (d d' : DS) (m m' : mem) (sv : list word) (gp tp : word) (st' : PState) (rcv : Z)
      (l0 l1 l2 : list byte) (jp hw jb : word)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32),
    frm0 fc' -> 0 <= rcv <= 2 -> MemInvS librep hp F d' st' m' ->
    rw_cells psegsS m' (ac_sp F - S_DS_FRAME) [CB 64 l0] -> rw_cells psegsS m' (ac_sp F - S_DS_FRAME + 64) [C4 jp] ->
    rw_cells psegsS m' (ac_sp F - S_DS_FRAME + 68) [CB 44 l1] -> rw_cells psegsS m' (ac_sp F - S_DS_FRAME + 112) [C8 hw] ->
    rw_cells psegsS m' (ac_sp F - S_DS_FRAME + 120) [CB 108 l2] -> rw_cells psegsS m' (ac_sp F - S_DS_FRAME + 228) [C4 jb] ->
    rw_cells psegsS m' (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
    presS F (winArmS F) m m' -> arm_frame d d' ->
    arm_postS librep hp F 4%N d m sv gp tp (rcv, d') st'
      (MS (mkR ra (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) gp tp t0 t1 t2 s0 (Z_to_bv 64 rcv) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6) FR' (Z_to_bv 64 S_DEPI) fc' None m' (seg_rom psegsS)).
  Proof using.
    intros until fc'. intros FC RR MS L0 P64 L1 HN L2 P228 SV PR AF.
    destruct (locals_close4S m' (ac_sp F - S_DS_FRAME) l0 jp l1 hw l2 jb L0 P64 L1 HN L2 P228) as (loc' & LOC).
    unfold arm_postS. cbv beta iota.
    exists ra, t0, t1, t2, s0, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FR', fc', m', loc'.
    split; [reflexivity|]. split; [exact FC|]. split; [exact RR|]. split; [exact MS|].
    split; [exact SV|]. split; [exact LOC|]. split; [exact PR| exact AF].
  Qed.

   
  Theorem s4_head :
    s4_body_stmt librep hp -> ArmBudKS.arm_stmtSxK zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 4%N.
  Proof using LR_FRAME LR_VM LR_KINDS LR_HP_SOME LR_HP_NZ LR_FA_READY LR_DEF_HN_SET LR_WORDS_APART Z4S KILL_S HPUT_S
              want_def_site_stmtOS RFH.
    intros BODY. unfold ArmBudKS.arm_stmtSxK.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM _ GZROOM XK BLK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_S, S_TR_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 4%N d) with (zstepS 4%N d).
    rewrite Z4S, s4_split.
    change (ZArmsGen.want_def raw_malloc raw_free ps_so set_so_ps) with want_def_site_stmtOS.want_def_mPS.
    rewrite <- s4_entry_arm. unfold wz in *.
    pose proof PA_fr_lib.S_V_OFF_val as EVO.
    assert (SCA : AddrPS.img_lo <= AddrPS.d_sc_out /\ AddrPS.d_sc_out + 8 <= AddrPS.img_hi) by (cbn; lia).
    assert (IMGT : AddrPS.img_hi <= ATOP) by (clear - AL; cbn; lia).
    assert (EDS : S_DS_FRAME = 336) by reflexivity.
    assert (WD : (want_def_site_stmtOS.WD_DEPTH_S <=? 32768) = true) by (vm_compute; reflexivity). apply Z.leb_le in WD.
    assert (SPD16 : al16S4 (ac_sp F - S_DS_FRAME)) by (unfold al16S4; rewrite EDS, Zminus_mod, A16; reflexivity).
    assert (SPD8 : al8S4 (ac_sp F - S_DS_FRAME)) by (unfold al8S4; rewrite EDS; clear - A16; Z.div_mod_to_equations; lia).
    assert (HN8 : al8S4 (ac_sp F - S_DS_FRAME + 112)) by (unfold al8S4; rewrite EDS; clear - A16; Z.div_mod_to_equations; lia).
    clear A16.
    pose proof MC as (LA & LBL & V0 & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZ).
    set (SPD := ac_sp F - S_DS_FRAME) in *.
    assert (SPDV : SPD = ac_sp F - 336) by (subst SPD; rewrite EDS; reflexivity).
     
    pose proof (rw_cells_split_CB psegsS m SPD [] 232 loc [] [64; 4; 44; 8; 108; 4]%nat LOC eq_refl) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (CB 64 ?a :: CB 4 ?b :: CB 44 ?c :: CB 8 ?e :: CB 108 ?f :: CB 4 ?g :: _) =>
      set (l0 := a) in LS; set (lp := b) in LS; set (l1 := c) in LS; set (lh := e) in LS; set (l2 := f) in LS; set (lb := g) in LS end.
    pose proof (rw_cells_cb_wordsS m SPD [CB 64 l0; CB 4 lp; CB 44 l1] 1 lh [CB 108 l2; CB 4 lb] LS) as LW.
    cbn [zcells zjunks app map firstn skipn] in LW.
    set (w112 := zjunk _) in LW.
    pose proof (proj1 (rw_cells_app psegsS _ _ [CB 64 l0] _) LW) as [LC0 LW1]. cbn [cells_size csize Nat.add] in LW1.
    pose proof (proj1 (rw_cells_app psegsS _ _ [CB 4 lp] _) LW1) as [P64 LW2]. cbn [cells_size csize Nat.add] in P64, LW2.
    pose proof (proj1 (rw_cells_app psegsS _ _ [CB 44 l1] _) LW2) as [LC1 LW3]. cbn [cells_size csize Nat.add] in LC1, LW3.
    pose proof (proj1 (rw_cells_app psegsS _ _ [C8 (Z_to_bv 64 w112)] _) LW3) as [N0 LW4]. cbn [cells_size csize Nat.add] in N0, LW4.
    pose proof (proj1 (rw_cells_app psegsS _ _ [CB 108 l2] _) LW4) as [LC2 P228]. cbn [cells_size csize Nat.add] in LC2, P228.
    change (Z.of_nat 64) with 64 in P64, LC1, N0, LC2, P228.
    change (Z.of_nat 4) with 4 in LC1, N0, LC2, P228.
    change (Z.of_nat 44) with 44 in N0, LC2, P228.
    change (Z.of_nat 8) with 8 in LC2, P228.
    change (Z.of_nat 108) with 108 in P228.
    replace (SPD + 64 + 4) with (SPD + 68) in LC1 by lia.
    replace (SPD + 64 + 4 + 44) with (SPD + 112) in N0 by lia.
    replace (SPD + 64 + 4 + 44 + 8) with (SPD + 120) in LC2 by lia.
    replace (SPD + 64 + 4 + 44 + 8 + 108) with (SPD + 228) in P228 by lia.
    apply cb4_c4S4 in P64. apply cb4_c4S4 in P228.
    clear LS LW LW1 LW2 LW3 LW4.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s4_s0 _ SPD (Z_to_bv 64 w112) m FR fc); [lia| lia| exact SPD8| exact MEMI| exact N0|].
    intros m1 MU1 WM1 MI1 N1. apply evt_done.
    assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F)).
    { eapply (S_A15_lib.stk_store_cellS m m1 (ac_lo F) (ac_sp F) (SPD + 112) [C8 (Z_to_bv 64 0)]
                [(SPD + 112, SPD + 120)]);
        [exact ST| lia| cbn; lia| exact MU1| exact WM1| cbn; split; [lia| exact I]| cbn; split; [lia| exact I]| exact N1]. }
    assert (V1 : VAT psegsS m1 (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V0| exact MU1| exact WM1| rewrite vcells_size; cbn; split; [lia| exact I]]. }
    destruct (S_A15_lib.s15_minv_store librep hp LR_FRAME LR_VM F d d st m m1 c c (SPD + 112) (SPD + 120)
                AOK MC MU1 WM1 MI1 ST1 ltac:(lia) ltac:(lia) V1 REL WF eq_refl eq_refl
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as [MC1 PR01].
    assert (T1 : forall A cs, rw_cells psegsS m A cs -> (A + Z.of_nat (cells_size cs) <= SPD + 112 \/ SPD + 120 <= A) ->
                   rw_cells psegsS m1 A cs).
    { intros A cs H HD. eapply rw_cells_transport; [exact H| exact MU1| exact WM1| cbn; split; [lia| exact I]]. }
    pose proof (T1 _ _ LC0 ltac:(cbn; lia)) as LC01. pose proof (T1 _ _ P64 ltac:(cbn; lia)) as P641.
    pose proof (T1 _ _ LC1 ltac:(cbn; lia)) as LC11. pose proof (T1 _ _ LC2 ltac:(cbn; lia)) as LC21.
    pose proof (T1 _ _ P228 ltac:(cbn; lia)) as P2281.
    pose proof (T1 _ _ SV ltac:(rewrite cells_size_map_C8_4S, LSV; unfold S_DS_SAVES_OFF; lia)) as SV1.
    clear T1.
     
    eapply implMD_bind.
    { eapply (BudLift.implM_tall_and psegsS _ _ _
                (fun p : (option ZArmsGen.defh * DS) * PState => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk (snd (fst p)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkWantS.WK (fst (fst p)))).
      - eapply (want_def_site_stmtOS LR_FRAME LR_VM LR_KINDS LR_HP_NZ LR_FA_READY KILL_S HPUT_S F SPD [] d st m1 c (SPD + 112)).
        + exact AOK.
        + exact MC1.
        + apply rw_cells_nil4S; lia.
        + cbn [cells_size Z.of_nat]; lia.
        + exact SPD16.
        + lia.
        + lia.
        + exact DI.
        + lia.
        + unfold want_def_site_stmtOS.ZD_TICKS_S; lia.
        + lia.
        + right. unfold S_DS_SAVES_OFF. cbn [cells_size Z.of_nat].
          split; [lia|]. split; [lia|]. split; [lia|]. split; [exact HN8|]. eexists; exact N1.
        + exact FRM.
        +  
          exact (LocalePresS.LOCALE_OK_presS F _ m m1 PR01 (proj2 (proj2 XK))).
        +  
          gzt; lia.
      - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkWantS.dT_want_def_blk raw_malloc raw_free ps_so set_so_ps d st BLK). }
    cbv beta. intros w d2 st2 ms2 [PO2 [BLK2 WK2]]. cbn [fst snd] in BLK2, WK2.
    destruct PO2 as (q0 & q1 & q2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & c2 & pv
                     & -> & FRM2 & MC2 & FC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even S4_RET_WD) by (unfold S4_RET_WD; cbn; lia).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    destruct (HNC ltac:(lia)) as (w' & N2 & W'E). clear HNC.
    assert (KEEP2 : forall A cs, rw_cells psegsS m1 A cs -> SPD <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
                      (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ want_def_site_stmtOS.hnWinOS F (SPD + 112) a) ->
                      rw_cells psegsS m2 A cs).
    { intros A cs H HA HB HW. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR2| lia| exact HB| exact HW]. }
    assert (LC02 : rw_cells psegsS m2 SPD [CB 64 l0]).
    { apply KEEP2; [exact LC01| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVS in X; lia. }
    assert (P642 : rw_cells psegsS m2 (SPD + 64) [C4 (Z_to_bv 64 (bytes_le_to_Z lp))]).
    { apply KEEP2; [exact P641| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVS in X; lia. }
    assert (LC12 : rw_cells psegsS m2 (SPD + 68) [CB 44 l1]).
    { apply KEEP2; [exact LC11| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVS in X; lia. }
    assert (LC22 : rw_cells psegsS m2 (SPD + 120) [CB 108 l2]).
    { apply KEEP2; [exact LC21| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVS in X; lia. }
    assert (P2282 : rw_cells psegsS m2 (SPD + 228) [C4 (Z_to_bv 64 (bytes_le_to_Z lb))]).
    { apply KEEP2; [exact P2281| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVS in X; lia. }
    assert (SV2 : rw_cells psegsS m2 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
    { apply KEEP2; [exact SV1| unfold S_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_4S, LSV; unfold S_DS_SAVES_OFF; lia|].
      intros a Ha [X|[_ X]]; rewrite cells_size_map_C8_4S, LSV in Ha; unfold S_DS_SAVES_OFF in Ha; unfold winVS in X; lia. }
    assert (PR02 : presS F (winArmS F) m m2).
    { eapply PA_fr_lib.presS_trans.
      - eapply P_fr_lib.presS_mono; [| exact PR01]. intros a Ha. right. unfold winDS, S_DS_SAVES_OFF. cbv beta in Ha. lia.
      - eapply P_fr_lib.presS_mono; [| exact PR2]. intros a [X|[_ X]]; [left; exact X| right; unfold winDS, S_DS_SAVES_OFF; lia]. }
    clear LC01 P641 LC11 LC21 P2281 SV1 KEEP2.
     
    eapply (S_A15_lib.implMD_run_bindS (DslPrimD.dsl_choice 11) (A26D.choiceD 11)); [intros st0; apply A26D.dsl_choice_run|].
    cbv beta.
    eapply (S_A15_lib.implMD_run_bindS (DslPrimD.dsl_choice 5) (A26D.choiceD 5)); [intros st0; apply A26D.dsl_choice_run|].
    cbv beta.
    rewrite (choice_eqS4 11 d2) by discriminate. cbn [fst snd].
    rewrite (choice_eqS4 5 (snd (A26D.u8D d2))) by discriminate. cbn [fst snd].
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                       & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZ2).
    pose proof (PA_lib.u8_pre_ofA hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    pose proof REL2 as (FP1 & FP2 & _).
    pose proof (mf_prog _ _ _ MF2) as EP2. rewrite EP2 in PRE2.
    set (P := to_bytes (d_prog d)) in *.
    assert (PB2 : u8ro psegsS m2 (mv_prog c2) P) by (rewrite FP1; unfold u8ro; subst P; rewrite <- EP2; exact PAY2).
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s4_ch11 _ (ac_sp F + S_V_OFF) pv c2 P m2 FR2 fc2); [exact V2| exact PB2| exact MEMI2| exact PRE2| exact PVR|].
    intros m3 z10 z13 z14 V3 MI3 MU3 WM3.
    pose proof (PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (UB3 & REL3 & WF3 & K3).
    rewrite EP2 in UB3. fold P in UB3.
    pose proof (PA_model.u8D_prstep d2) as PS3.
    pose proof (S_A15_lib.u8D_stepsS d2) as EST3.
    assert (PC2 : d_pc d2 <= d_fe d2) by exact (PA_model.mf_pcfe _ _ _ MF2).
    pose proof (PA_model.prstep_mf _ _ PS3 PC2) as MF3.
    pose proof (PA_model.prstep_dinv _ _ PS3 PC2 DI2) as DI3.
    pose proof K3 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
    set (d3 := snd (A26D.u8D d2)) in *.
    set (c3 := set_pc c2 (u8_pc c2)) in *.
    assert (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; split; [lia| exact I]]. }
    destruct (S_A15_lib.s15_minv_store librep hp LR_FRAME LR_VM F d2 d3 st2 m2 m3 c2 c3
                (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24) AOK MC2 MU3 WM3 MI3 ST3
                ltac:(lia) ltac:(lia) V3 REL3 WF3 eq_refl eq_refl
                E3A E3H E3T E3B E3P E3C E3S E3N EST3) as [MC3 PR23].
     
    pose proof MC3 as (LA3 & LBL3 & V3' & REL3' & WF3' & CH3 & SCR3 & HP3 & CB3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                       & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3' & AUX3 & GZ3).
    pose proof (PA_lib.u8_pre_ofA hp F d3 st2 m3 c3 LA3 LBL3 AOK V3' REL3' WF3' CH3 HP3 IB13 IB23 IB33) as (WFC3 & PRE3 & _ & _).
    assert (EP3 : d_prog d3 = d_prog d) by (rewrite E3P; exact EP2).
    rewrite EP3 in PRE3. fold P in PRE3.
    pose proof REL3' as (FP13 & _).
    assert (PB3 : u8ro psegsS m3 (mv_prog c3) P) by (rewrite FP13; unfold u8ro; subst P; rewrite <- EP3; exact PAY3).
    eapply (s4_ch5 _ (ac_sp F + S_V_OFF) c3 P m3 FR2 fc2); [exact V3| exact PB3| exact MI3| exact PRE3|].
    intros m4 y10 y11 y12 V4 MI4 MU4 WM4.
    pose proof (PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3) as (UB4 & REL4 & WF4 & K4).
    rewrite EP3 in UB4. fold P in UB4.
    pose proof (PA_model.u8D_prstep d3) as PS4.
    pose proof (S_A15_lib.u8D_stepsS d3) as EST4.
    assert (PC3 : d_pc d3 <= d_fe d3) by exact (PA_model.mf_pcfe _ _ _ MF3).
    pose proof (PA_model.prstep_mf _ _ PS4 PC3) as MF4.
    pose proof (PA_model.prstep_dinv _ _ PS4 PC3 DI3) as DI4.
    pose proof K4 as (E4P & E4C & E4F & E4H & E4T & E4A & E4B & E4S & E4N & E4OB & E4OW & E4DG & E4TE).
    set (d4 := snd (A26D.u8D d3)) in *.
    set (c4 := set_pc c3 (u8_pc c3)) in *.
    assert (ST4 : stk psegsS m4 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; split; [lia| exact I]]. }
    destruct (S_A15_lib.s15_minv_store librep hp LR_FRAME LR_VM F d3 d4 st2 m3 m4 c3 c4
                (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24) AOK MC3 MU4 WM4 MI4 ST4
                ltac:(lia) ltac:(lia) V4 REL4 WF4 eq_refl eq_refl
                E4A E4H E4T E4B E4P E4C E4S E4N EST4) as [MC4 PR34].
    pose proof (mf_trans _ _ _ _ _ MF2 MF3 ltac:(gzt; lia) ltac:(lia)) as MF03.
    pose proof (mf_trans _ _ _ _ _ MF03 MF4 ltac:(gzt; lia) ltac:(lia)) as MF04.
    rewrite !Z.add_0_r in MF04. clear MF03.
    assert (T4 : forall A cs, rw_cells psegsS m2 A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF + 16 ->
                   rw_cells psegsS m4 A cs).
    { intros A cs H HD. eapply rw_cells_transport; [eapply rw_cells_transport; [exact H| exact MU3| exact WM3| cbn; split; [lia| exact I]]
        | exact MU4| exact WM4| cbn; split; [lia| exact I]]. }
    pose proof (T4 _ _ LC02 ltac:(cbn; lia)) as LC04. pose proof (T4 _ _ P642 ltac:(cbn; lia)) as P644.
    pose proof (T4 _ _ LC12 ltac:(cbn; lia)) as LC14. pose proof (T4 _ _ N2 ltac:(cbn; lia)) as N4.
    pose proof (T4 _ _ LC22 ltac:(cbn; lia)) as LC24. pose proof (T4 _ _ P2282 ltac:(cbn; lia)) as P2284.
    pose proof (T4 _ _ SV2 ltac:(rewrite cells_size_map_C8_4S, LSV; unfold S_DS_SAVES_OFF; lia)) as SV4.
    clear T4.
    assert (PR04 : presS F (winArmS F) m m4).
    { eapply PA_fr_lib.presS_trans; [exact PR02|].
      eapply PA_fr_lib.presS_trans; [eapply P_fr_lib.presS_mono; [| exact PR23]| eapply P_fr_lib.presS_mono; [| exact PR34]];
        intros a Ha; left; unfold winVS in *; lia. }
    clear PR02 PR23 PR34.
    pose proof (u8_val_range c2 P) as B0R. pose proof (u8_val_range c3 P) as B1R.
    rewrite UB3, UB4.
    rewrite (lvl11S4 _ B0R), (strat5S4 _ B1R).
    pose proof MC4 as (LA4 & LBL4 & V4' & REL4' & WF4' & CH4 & SCR4 & HP4 & CB4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34
                       & ERR4 & UP4 & UR4 & SYS4 & SB4 & MEMI4 & ST4' & AUX4 & GZ4).
     
    eapply (s4_pb _ SPD _ _ m4); [lia| lia| exact SPD8| exact MI4| exact P644| exact P2284|].
    intros m5 MU5 WM5 MI5 P645 P2285.
    assert (T5 : forall A cs, rw_cells psegsS m4 A cs -> (A + Z.of_nat (cells_size cs) <= SPD + 64 \/
                   (SPD + 68 <= A /\ A + Z.of_nat (cells_size cs) <= SPD + 228) \/ SPD + 232 <= A) ->
                   rw_cells psegsS m5 A cs).
    { intros A cs H HD. eapply rw_cells_transport; [exact H| exact MU5| exact WM5| cbn; split; [lia| split; [lia| exact I]]]. }
    pose proof (T5 _ _ LC04 ltac:(cbn; lia)) as LC05. pose proof (T5 _ _ LC14 ltac:(cbn; lia)) as LC15.
    pose proof (T5 _ _ N4 ltac:(cbn; lia)) as N5. pose proof (T5 _ _ LC24 ltac:(cbn; lia)) as LC25.
    pose proof (T5 _ _ SV4 ltac:(unfold S_DS_SAVES_OFF; lia)) as SV5.
    assert (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
    { destruct (locals_close4S m5 SPD l0 _ l1 _ l2 _ LC05 P645 LC15 N5 LC25 P2285) as (loc5 & LOC5).
      destruct (stk_split psegsS m4 (ac_lo F) SPD (ac_sp F) ST4 ltac:(lia)) as [XSA XSB].
      destruct (stk_split psegsS m4 SPD (SPD + 232) (ac_sp F) XSB ltac:(lia)) as [_ XSC].
      eapply stk_merge; [eapply stk_transport_disjoint; [exact XSA| exact MU5| exact WM5| cbn; split; [lia| split; [lia| exact I]]]| |lia].
      eapply stk_merge; [apply stk_of_rw_cells; exact LOC5| eapply stk_transport_disjoint; [exact XSC| exact MU5| exact WM5| cbn; split; [lia| split; [lia| exact I]]]| cbn; lia]. }
    assert (V5 : VAT psegsS m5 (ac_sp F + S_V_OFF) c4).
    { unfold VAT in *. eapply rw_cells_transport; [exact V4| exact MU5| exact WM5| rewrite vcells_size; cbn; split; [lia| split; [lia| exact I]]]. }
    assert (MU5h : munch [(SPD + 64, SPD + 232)] m4 m5).
    { eapply munch_weaken; [| exact MU5]. unfold sub_fp. intros a Ha. cbn [outside] in Ha |- *. lia. }
    destruct (S_A15_lib.s15_minv_store librep hp LR_FRAME LR_VM F d4 d4 st2 m4 m5 c4 c4 (SPD + 64) (SPD + 232)
                AOK MC4 MU5h WM5 MI5 ST5 ltac:(lia) ltac:(lia) V5 REL4 WF4 eq_refl eq_refl
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as [MC5 PR45].
    assert (PR05 : presS F (winArmS F) m m5).
    { eapply PA_fr_lib.presS_trans; [exact PR04|]. eapply P_fr_lib.presS_mono; [| exact PR45].
      intros a Ha. right. unfold winDS, S_DS_SAVES_OFF. cbv beta in Ha. lia. }
    clear PR45 MU5h.
     
    destruct SCR4 as (ZI4 & ZO4 & ZD4 & ZW4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC) as [_ SCC2']. cbn [cells_size csize Nat.add] in SCC2'.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC2') as [SO16 _]. cbn [cells_size csize Nat.add] in SO16.
    change (Z.of_nat 8) with 8 in SO16. replace (PDSL_STATICS + 8 + 8) with AddrPS.d_sc_out in SO16 by reflexivity. clear SCC2'.
    assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA4 ++ LBL4)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 IN2) as (Y1 & Y2 & Y3 & Y4 & Y5).
    cbn [blk_addr blk_size fst snd] in Y1, Y2, Y3, Y4, Y5.
    pose proof (T5 _ _ SO16 ltac:(cbn in SCA |- *; lia)) as SO5.
    clear T5.
     
    pose proof (zr_word w') as WR.
    pose proof N5 as N5'. rewrite <- (MState.Z_to_bv_bv_unsigned w') in N5'.
     
    eapply (s4_s1 _ SPD (ac_sp F + S_V_OFF) pv (A2 + 16) (bv_unsigned w') m5);
      [lia| lia| exact SPD8| lia| lia| exact PVR| lia| exact WR| exact MI5| exact N5'| exact SO5| | |].
    -  
      intros PZ.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply evt_done.
      unfold DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn beta iota zeta.
      apply implMD_ret. apply evt_done. rewrite s4_exit_depi.
      eapply exit4S; [exact FRM2| unfold DSL_SKIP; lia| exists c4; exact MC5| exact LC05| exact P645| exact LC15| exact N5| exact LC25
        | exact P2285| exact SV5| exact PR05|].
      eapply mf_arm_frame; [exact MF04| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
    -  
      intros _ X. exfalso. lia.
    -  
      intros PNZ _.
      destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbv beta iota in W'E. unfold wz in W'E. subst w'.
      assert (HU : bv_unsigned (Z_to_bv 64 hnv) = hnv).
      { rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64). apply Z.mod_small. lia. }
      rewrite HU.
      pose proof WK2 as DBK. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkWantS.WK] in DBK.
      apply evt_done.
      unfold DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. cbv beta iota zeta.
      rewrite ZO4. cbn [negb]. cbv beta iota zeta.
       
      unfold ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind. cbn beta.
      set (e4 := {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor hnv DEF_USED |}).
      set (old := nthN slot (pws c4) 0).
      assert (PWS4 : old = pv) by (subst old; rewrite PWSL; reflexivity).
      assert (NTH4 : nthN slot (d_h d4) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |})
        by (subst d4 d3; rewrite E4H, E3H; exact NTH).
      assert (N4R : 0 <= Z.lor hnv DEF_USED < 2^64) by (apply lor_u64S4; [exact HNR| unfold DEF_USED; lia]).
      pose proof (PA_lib.u8_pre_ofA hp F d4 st2 m4 c4 LA4 LBL4 AOK V4' REL4' WF4' CH4 HP4 IB14 IB24 IB34) as (WFC4 & _ & _ & _).
      assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d4) h_empty) = h_kind e4 -> nthN j (pws c4) 0 <> old).
      { intros j Hj Kj.
        assert (HPj : h_p (nthN j (d_h d4) h_empty) <> None).
        { assert (INj : In (nthN j (d_h d4) h_empty) (d_h d4)).
          { rewrite nthN_nth. apply nth_In. rewrite (vw_h_len _ WF4'). lia. }
          pose proof (proj1 (LR_KINDS m4 d4 (pws c4) LA4 LBL4 LR4) _ INj) as ((KDj & _) & _).
          destruct (KDj Kj) as (zj & dsj & Ej). rewrite Ej. discriminate. }
        assert (HPs : h_p (nthN slot (d_h d4) h_empty) <> None) by (rewrite NTH4; discriminate).
        pose proof (LR_WORDS_APART m4 d4 (pws c4) LA4 LBL4 j slot LR4 ltac:(lia) SLT ltac:(lia) HPj HPs) as WA.
        lazymatch type of WA with
        | ~ _ -> _ => refine (WA _); intros (_ & fd & Efd); rewrite NTH4 in Efd; cbn in Efd; discriminate Efd
        | _ => exact WA
        end. }
      destruct (H_hsetS.hsetS_rel hp (ac_pay F) (ac_cfg F) d4 c4 slot e4 old (Z.lor hnv DEF_USED) REL4' WF4' WFC4 SLT eq_refl
                  ltac:(rewrite NTH4; reflexivity) FIRST eq_refl ltac:(apply LR_HP_SOME; lia) ltac:(lia) N4R
                  ltac:(unfold e4; cbn; unfold K_DEF; lia)) as (EHS & REL6 & WFC6 & PWS6).
      change (h_kind e4) with 3 in EHS, REL6, WFC6, PWS6.
      set (c6 := H_hsetS.hset_cS c4 slot 3 old (Z.lor hnv DEF_USED)) in *.
      assert (PWS6' : pws c6 = pws c4) by exact PWS6. clear PWS6. rename PWS6' into PWS6.
      destruct (proj1 (VAT_hsplit psegsS m5 (ac_sp F + S_V_OFF) c4 (wf_h_len c4 WFC4)) V5) as (VLO & VH & VHI).
      replace (ac_sp F + S_V_OFF + 208) with (ac_sp F + S_V_OFF + 208 + 24 * Z.of_nat 0) by lia.
      change (Z_to_bv 64 16) with (Z_to_bv 64 (16 - Z.of_nat 0)).
      rewrite <- PWS4.
      apply PA_fr_lib.implM_prefix'.
      eapply (s4_hset_loop 16 0 _ (ac_sp F + S_V_OFF) c4 old (Z.lor hnv DEF_USED) m5 FR2 fc2);
        [reflexivity| lia| exact WFC4| reflexivity| exact VLO| exact VH| exact VHI| exact MI5| lia| exact N4R| lia| unfold VSIZE; lia|].
      intros y11' y13' y15' m6 MU6 WM6 MEMI6 V6.
      rewrite EHS in V6.
      set (d5 := sd_h d4 (set_nthN slot (d_h d4) e4)) in *.
      assert (HL4 : length (d_h d4) = 16%nat) by exact (vw_h_len _ (di_wf _ DI4)).
      pose proof MC5 as (LA5 & LBL5 & V5x & REL5 & WF5 & CH5 & SCR5 & HP5 & CB5 & LR5 & AEF5 & SO5x & PAY5 & CFG5 & IB15 & IB25 & IB35
                         & ERR5 & UP5 & UR5 & SYS5 & SB5 & MEMI5 & ST5x & AUX5 & GZ5).
      lazymatch type of GZ5 with
      | _ /\ _ => destruct GZ5 as [GZ5 AST5]
      | _ => idtac
      end.
      assert (LR5' : librep m5 d5 (pws c6) LA5 LBL5).
      { rewrite PWS6. exact (LR_DEF_HN_SET m5 d4 (pws c4) LA5 LBL5 slot z ds hnv st2 (ac_lb F) LR5 HP5 (proj2 (di_ids _ DI4)) SLT NTH4). }
      assert (DI5 : dinv d5) by (unfold d5, e4; apply S_A15_lib.hstore_dinvS; [exact DI4| reflexivity| unfold K_DEF; lia| exact N4R]).
      assert (ST6 : stk psegsS m6 (ac_lo F) (ac_sp F))
        by (eapply stk_transport_disjoint; [exact ST5| exact MU6| exact WM6| cbn; split; [lia| exact I]]).
      assert (GZ6 : forall i g, (i < 16)%N -> h_p (nthN i (d_h d5) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d5) g).
      { unfold d5. rewrite d_h_sd_hS4. intros i g Hi Hg.
        change (d_steps (sd_h d4 (set_nthN slot (d_h d4) e4))) with (d_steps d4).
        rewrite nthN_nth, set_nthN_set_nth in Hg.
        destruct (Nat.eq_dec (N.to_nat i) (N.to_nat slot)) as [EQ|NE].
        - rewrite EQ in Hg. rewrite nth_set_nth_same in Hg by (rewrite HL4; lia). unfold e4 in Hg. cbn in Hg. discriminate.
        - rewrite nth_set_nth_other in Hg by exact NE. rewrite <- nthN_nth in Hg. exact (GZ5 i g Hi Hg). }
      assert (MC6 : MemInvSc librep hp F d5 st2 m6 c6).
      { eapply (RFH LR_FRAME LR_VM F d4 d5 st2 m5 m6 [(ac_sp F + S_V_OFF + 192, ac_sp F + S_V_OFF + 576)] c4 c6 LA5 LBL5);
          try first [exact V5x| exact REL5| exact WF5| exact CH5| exact SCR5| exact HP5| exact CB5| exact LR5'| exact AEF5| exact SO5x
                    | exact PAY5| exact CFG5| exact IB15| exact IB25| exact IB35| exact ERR5| exact UP5| exact UR5| exact SYS5| exact SB5
                    | exact AUX5| exact GZ6| exact AOK| exact MU6| exact WM6| exact MEMI6| exact ST6| exact V6| exact REL6
                    | exact (di_wf _ DI5)| reflexivity].
        all: lazymatch goal with
             | |- (forall _ _, _) /\ _ => exact (conj GZ6 AST5)
             | |- _ => idtac
             end.
        all: try (repeat constructor; cbn; lia). }
      assert (T6 : forall A cs, rw_cells psegsS m5 A cs -> (A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF + 192 \/ ac_sp F + S_V_OFF + 576 <= A) ->
                     rw_cells psegsS m6 A cs).
      { intros A cs H HD. eapply rw_cells_transport; [exact H| exact MU6| exact WM6| cbn; split; [lia| exact I]]. }
      pose proof (T6 _ _ LC05 ltac:(cbn; lia)) as LC06. pose proof (T6 _ _ P645 ltac:(cbn; lia)) as P646.
      pose proof (T6 _ _ LC15 ltac:(cbn; lia)) as LC16. pose proof (T6 _ _ N5 ltac:(cbn; lia)) as N6.
      pose proof (T6 _ _ LC25 ltac:(cbn; lia)) as LC26. pose proof (T6 _ _ P2285 ltac:(cbn; lia)) as P2286.
      pose proof (T6 _ _ SV5 ltac:(rewrite cells_size_map_C8_4S, LSV; unfold S_DS_SAVES_OFF; lia)) as SV6.
      pose proof (T6 _ _ SO5 ltac:(cbn; lia)) as SO6.
      clear T6.
      assert (PR06 : presS F (winArmS F) m m6).
      { eapply PA_fr_lib.presS_trans; [exact PR05|].
        eapply P_fr_lib.presS_mono; [| eapply (PA_hnO.presS_storeO F st2 (LA5 ++ LBL5) m5 m6 (winVS F) (ac_sp F + S_V_OFF + 192) (ac_sp F + S_V_OFF + 576));
          [exact HP5| exact AOK| lia| exact MU6| exact WM6| intros a Ha; unfold winVS; lia]].
        intros a X; left; exact X. }
      pose proof (mf_trans _ _ _ _ _ MF04 (S_A15_lib.hstore_mf0S _ _ _ (set_nthN slot (d_h d4) e4) MF04) ltac:(gzt; lia) ltac:(lia))
        as MF05.
      rewrite Z.add_0_r in MF05. fold d5 in MF05.
      assert (BLK4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk d4).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk_eqh; [exact BLK2| subst d4 d3; rewrite E4H, E3H; reflexivity]. }
      assert (BLK5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk d5).
      { unfold d5. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkWantS.dblk_set; [exact BLK4|].
        unfold e4. cbn. intros z0 ds0 E0. injection E0 as _ <-. exact DBK. }
      assert (NTH5 : nthN slot (d_h d5) h_empty = e4) by (unfold d5; rewrite d_h_sd_hS4; apply nthN_set_nthN_sameS4; rewrite HL4; lia).
      assert (PWS6' : pv = nthN slot (pws c6) 0) by (rewrite PWS6; symmetry; exact PWS4).
       
      apply evt_done.
      rewrite PWS4.
      eapply (BODY F d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) d5 st2 m6 c6 slot hnv z ds
                (u8_val c2 P mod 11 - 1) (u8_val c3 P mod 5) pv (A2 + 16) l0 l1 l2);
        [ exact AOK| exact ROOM| exact NB0| exact LSV| reflexivity| reflexivity| exact FRM2| exact MC6| exact DI5| exact BLK5| exact MF05
        | exact SLT| exact NTH5| exact HNR| exact PWS6'| lia| pose proof (Z.mod_pos_bound (u8_val c2 P) 11 ltac:(lia)); lia
        | pose proof (Z.mod_pos_bound (u8_val c3 P) 5 ltac:(lia)); lia| exact SO6| lia
        | apply locals6_join4S; [exact LC06| exact P646| exact LC16| exact N6| exact LC26| exact P2286]| exact SV6| exact PR06].
  Qed.
End ArmS4H.
