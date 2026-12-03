(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zlines12.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp Require PSpMD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require LawTsysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import kill_stmtS hput_siteS keep_capS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import stage_consts_S stage_siteS_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require flag_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_lib PA_model P_u16_u64 P_stage P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require zc_minvcS PSpPres LocalePresS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A01_walk S_A02_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A02.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require zc_libDPS zc_libDPS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_siteGS report_siteGPS keep_siteOS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma cs_mapC8_2 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn [map cells_size csize]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.

 
Lemma rw_cells_presS_keep2 : forall {rc : runConstT} F (Wn : Z -> Prop) m m' A cs,
  rw_cells psegsS m A cs -> presS F Wn m m' -> ac_sp F - S_DS_FRAME <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegsS m' A cs.
Proof.
  intros rc F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
    rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
    destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
  - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
Qed.

 
Lemma presS_mono2 : forall {rc : runConstT} F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presS F W m m' -> presS F W' m m'.
Proof.
  intros rc F W W' m m' HW P a Ha HC. apply P; [exact Ha|].
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply HW; exact X]| right; exact HC].
Qed.

 
Lemma presS_store2 : forall {rc : runConstT} F st (L : list block) m0 m m' (W : Z -> Prop) l h,
  RHEAP st (ac_lb F ++ L) m0 -> sactx_ok F -> ac_sp F - S_DS_FRAME <= l ->
  munch [(l, h)] m m' -> wmono psegsS m m' -> (forall a, l <= a < h -> W a) ->
  presS F W m m'.
Proof.
  intros rc F st L m0 m m' W l h HP AOK SPL MU WM HW a Ha HC.
  pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. unfold ARM_STACK_S in ALS.
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I]. intros Hin.
  unfold pclientS, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
  - exact (H2 (HW a Hin)).
  - destruct HC as (b & Hb & Hr).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
  - lia.
Qed.

 
Lemma rw_cells_C8_eq2 : forall m A (x y : word), rw_cells psegsS m A [C8 x] -> rw_cells psegsS m A [C8 y] -> x = y.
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
Lemma rw_cells_C8_lit_eq2 : forall m A x y, rw_cells psegsS m A [C8 (Z_to_bv 64 x)] -> rw_cells psegsS m A [C8 (Z_to_bv 64 y)] ->
  0 <= x < 2^64 -> 0 <= y < 2^64 -> x = y.
Proof.
  intros m A x y R1 R2 X Y. pose proof (rw_cells_C8_eq2 _ _ _ _ R1 R2) as E. apply (f_equal bv_unsigned) in E.
  rewrite !unsigned_lit in E by lia. exact E.
Qed.

Lemma set_pc_pc2 : forall (v : vmc) x, mv_pc (set_pc v x) = x.
Proof. intros [] x. reflexivity. Qed.
Lemma set_pc_set_pc2 : forall (v : vmc) a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros [] a b. reflexivity. Qed.

 
Lemma obyte_u8_2 : forall (v : vmc) P, P_u16_u64.obyte (mv_frame_end v) P (mv_pc v) = (P_aflag.u8_val v P, P_aflag.u8_pc v).
Proof. intros v P. unfold P_aflag.u8_val, P_aflag.u8_pc, P_u16_u64.obyte. destruct (mv_pc v <? mv_frame_end v); reflexivity. Qed.
Lemma u16_u8_2 : forall (c : vmc) P,
  P_u16_u64.u16_fun (mv_frame_end c) P (mv_pc c)
  = (P_aflag.u8_val c P + 256 * P_aflag.u8_val (set_pc c (P_aflag.u8_pc c)) P,
     P_aflag.u8_pc (set_pc c (P_aflag.u8_pc c))).
Proof.
  intros c P. unfold P_u16_u64.u16_fun. rewrite obyte_u8_2.
  set (c1 := set_pc c (P_aflag.u8_pc c)).
  change (P_u16_u64.obyte (mv_frame_end c) P (P_aflag.u8_pc c)) with (P_u16_u64.obyte (mv_frame_end c1) P (mv_pc c1)).
  rewrite obyte_u8_2. reflexivity.
Qed.
Lemma bounded_sim2 : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
  Z.of_N (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT d))
    = fst (P_u16_u64.u16_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c)) mod 16385
  /\ vm_rel hp PAY CFG (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT d))
       (set_pc c (snd (P_u16_u64.u16_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))))
  /\ vm_wf (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT d))
  /\ PA_model.dkeep d (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT d)).
Proof.
  intros hp PAY CFG d c R WF. rewrite u16_u8_2.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u8D d) as [a0 d1] eqn:E1.
  pose proof (PA_model.u8_sim hp PAY CFG d c R WF) as S1. rewrite E1 in S1. cbn [fst snd] in S1. destruct S1 as (A1 & R1 & W1 & K1).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u8D d1) as [a1 d2] eqn:E2.
  pose proof (PA_model.u8_sim hp PAY CFG d1 _ R1 W1) as S2. rewrite E2 in S2. cbn [fst snd] in S2. destruct S2 as (A2 & R2 & W2 & K2).
  assert (EB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT d = ((Z.to_N (a0 + 256 * a1) mod 16385)%N, d2)).
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u16D.
    rewrite E1. cbv beta iota. rewrite E2. reflexivity. }
  rewrite EB. cbn [fst snd].
  assert (P1 : d_prog d1 = d_prog d) by (destruct K1 as (X & _); exact X).
  rewrite P1 in A2.
  pose proof (P_aflag.u8_val_range c (to_bytes (d_prog d))) as G0.
  pose proof (P_aflag.u8_val_range (set_pc c (P_aflag.u8_pc c)) (to_bytes (d_prog d))) as G1.
  rewrite <- A1, <- A2 in *.
  split; [rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity|].
  split; [rewrite set_pc_set_pc2 in R2; exact R2|].
  split; [exact W2|].
  eapply PA_model.dkeep_trans; [exact K1| exact K2].
Qed.
Lemma prstep_trans2 : forall d1 d2 d3, PA_model.prstep d1 d2 -> PA_model.prstep d2 d3 -> PA_model.prstep d1 d3.
Proof.
  intros d1 d2 d3 (p & r & -> & B1 & R1) (q & s & -> & B2 & R2).
  exists q, s. split; [destruct d1; reflexivity|]. destruct d1; cbn in *.
  pose proof (Z.max_spec d_pc d_fe). pose proof (Z.max_spec p d_fe). split; [lia| tauto].
Qed.
Lemma bounded_prstep2 : forall cap (d : DS),
  PA_model.prstep d (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD cap d)).
Proof.
  intros cap d.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u8D d) as [a0 d1] eqn:E1.
  pose proof (PA_model.u8D_prstep d) as P1. rewrite E1 in P1. cbn [snd] in P1.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u8D d1) as [a1 d2] eqn:E2.
  pose proof (PA_model.u8D_prstep d1) as P2. rewrite E2 in P2. cbn [snd] in P2.
  assert (EB : snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD cap d) = d2).
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u16D.
    rewrite E1. cbv beta iota. rewrite E2. reflexivity. }
  rewrite EB. eapply prstep_trans2; [exact P1| exact P2].
Qed.
Lemma prstep_steps2 : forall (d1 d2 : DS), PA_model.prstep d1 d2 -> d_steps d2 = d_steps d1.
Proof. intros d1 d2 (p & r & -> & _). destruct d1; reflexivity. Qed.

 
Definition unc_line2 (two n used rcv : Z) : list Z :=
  s"uncompress two=" ++ sdecZ two ++ s" in=" ++ udecZ n ++ s" used=" ++ udecZ used ++ s" rc=" ++ sdecZ rcv ++ nl.
Lemma unc_line2_len : forall two n used rcv, 1 <= zlength (unc_line2 two n used rcv) <= 239.
Proof.
  intros two n used rcv. unfold unc_line2, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length two) as L1. pose proof (PA_model.udecZ_length n) as L2.
  pose proof (PA_model.udecZ_length used) as L3. pose proof (PA_model.sdecZ_length rcv) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (sdecZ two). generalize dependent (udecZ n). generalize dependent (udecZ used).
  generalize dependent (sdecZ rcv). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma unc_line2_bytes : forall two n used rcv, Forall (fun ch => 0 <= ch < 256) (unc_line2 two n used rcv).
Proof.
  intros two n used rcv. unfold unc_line2, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

 
Lemma mod64_mod32_2 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Ltac li2 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_2].
Ltac llu2 H := split; [clear - H; lia| rewrite unsigned_lit by (clear - H; lia); reflexivity].

Lemma rw_cells_nil2 : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.



Lemma dinv_sd_t2 : forall (d : DS) t, dinv d -> dinv (sd_t d t).
Proof. intros d t [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn; assumption. Qed.
Lemma tick_dinv2 : forall (d : DS) n, dinv d -> d_alloc_n d <= n < 2^31 -> dinv (sd_alloc_n d n).
Proof.
  intros d n [W L A H0 HB HI] Hn. constructor; try (destruct d; cbn in *; assumption).
  - destruct W; destruct d; constructor; cbn in *; try assumption. lia.
  - destruct d; cbn in *. eapply ids_ok_mono; [exact HI| lia].
Qed.
Lemma mf_zc2 : forall (d : DS) z n, d_pc d <= d_fe d -> d_alloc_n d <= n <= d_alloc_n d + 5 -> mf 5 d (sd_alloc_n (sd_t d z) n).
Proof. intros d z n Hpc Hn. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

Section Arm2S.
  Context {rc : runConstT}.
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : (word -> option byte) -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : (word -> option byte) -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : (word -> option byte) -> dstate bptr DslZlibS.zt DslZlibS.zobj -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
   
  Hypothesis LR_TSYS : LawTsysS.LR_TSYS_lawS librep.
   
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
   
  Hypothesis TW : towrite_stmt.
   
  Hypothesis KILL : KILL_S_stmt KD KI KG librep hp.
  Hypothesis HPUT : hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis KEEPFILE : forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
    pend_lawsS KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp (keep_viewS librep bs pv)
      kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs)).
   
  Hypothesis Z2S : zstepS 2%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_uncompress raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK2S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 2%N.
  Hypothesis BKK2S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 2%N.
   
  Hypothesis STAGE : stage_siteS_stmt librep hp.
  Hypothesis FLAG : flag_siteS.P_dsl_flag_S_stmt.
  Hypothesis NOTE : note_siteGS_stmt.
  Hypothesis REPORT : report_siteGPS_stmt.
  Hypothesis KEEP : keep_siteOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.

   
  Lemma ztr02 : forall m d ps LA LBL, librep m d ps LA LBL -> - 2 ^ 31 <= DslZlibS.zt_errno (d_t d) < 2 ^ 31.
  Proof.
    intros m d ps LA LBL LR. pose proof (LR_ZTINV m d ps LA LBL LR) as ZT.
    unfold ZtInvU.ztinv in ZT. destruct ZT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZER).
    unfold ZtInvU.ZT_ERRNO_RANGE in ZER. exact ZER.
  Qed.

   
  Lemma S_A02_of_core :
    arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 2%N ->
    S_A02.S_A02_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    intros CORE. unfold S_A02.S_A02_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 2%N
             CORE BK2S BKK2S).
  Qed.

  Lemma implMD_bind_assoc2 : forall {A B C} (m0 : MD PState bptr DslZlibS.zt DslZlibS.zobj A)
      (g : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (f : B -> MD PState bptr DslZlibS.zt DslZlibS.zobj C)
      (d : dstate bptr DslZlibS.zt DslZlibS.zobj) st Q ms,
    implM psegsS (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegsS (bindD (bindD m0 g) f d) st Q ms.
  Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply MonadX.implM_bind_assoc. exact H. Qed.

  

  Lemma arm_post_of2 : forall F (d dF : DS) (m mF : mem) (stF : PState) (cF : vmc) (sv : list word) (gp tp : word) (rv : Z)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32),
    sactx_ok F -> MemInvSc librep hp F dF stF mF cF -> presS F (winArmS F) m mF ->
    length sv = 13%nat -> rw_cells psegsS m (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
    arm_frame d dF -> frm0 fc' -> 0 <= rv <= 2 ->
    arm_postS librep hp F 2 d m sv gp tp (rv, dF) stF
      (MS (mkR ra (wz (ac_sp F - S_DS_FRAME)) gp tp t0 t1 t2 s0 (wz rv) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR' (wz S_DEPI) fc' None mF (seg_rom psegsS)).
  Proof.
    intros F d dF m mF stF cF sv gp tp rv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR' fc'
           AOK MC PR LSV SVC AF FCF RVR.
    pose proof MC as (LA & LBL & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST & _ & _).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
    unfold ARM_STACK_S, S_TR_FRAME in ALO, AAB.
    destruct (stk_split psegsS mF (ac_lo F) (ac_sp F - S_DS_FRAME) (ac_sp F) ST ltac:(unfold S_DS_FRAME in *; lia)) as [_ SR].
    destruct (stk_split psegsS mF (ac_sp F - S_DS_FRAME) (ac_sp F - S_DS_FRAME + 232) (ac_sp F) SR
                ltac:(unfold S_DS_FRAME in *; lia)) as [SL _].
    destruct (stk_carve psegsS mF (ac_sp F - S_DS_FRAME) (ac_sp F - S_DS_FRAME + 232) 232 SL ltac:(lia)) as [_ (junk & JK)].
    replace (ac_sp F - S_DS_FRAME + 232 - Z.of_nat 232) with (ac_sp F - S_DS_FRAME) in JK by lia.
    unfold arm_postS.
    exists ra, t0, t1, t2, s0, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FR', fc', mF, junk.
    split; [reflexivity|]. split; [exact FCF|]. split; [exact RVR|]. split; [exists cF; exact MC|].
    split.
    { eapply (rw_cells_presS_keep2 F (winArmS F) m mF); [exact SVC| exact PR| unfold S_DS_SAVES_OFF; lia
        | rewrite cs_mapC8_2, LSV; unfold S_DS_SAVES_OFF, S_DS_FRAME in *; lia|].
      intros a Ha [X|X]; rewrite cs_mapC8_2, LSV in Ha; unfold winVS, winDS, S_V_OFF, S_DS_SAVES_OFF, S_DS_FRAME in *; lia. }
    split; [exact JK|]. split; [exact PR| exact AF].
  Qed.

  

  Lemma tail2 : forall (F : actxS) (d d6 : DS) (m m8 : mem) (c c5 : vmc) (sv : list word) (inb out l1 : list Z)
      (rcv dl dlen' A2 : Z) (w3 s5 s6 s7 s8 s9 s10 s11 : word),
    sactx_ok F ->
    ac_sp F mod 16 = 0 ->
    ac_sp F + S_TR_FRAME <= ac_ab F ->
    ac_ab F <= 2 ^ 47 ->
    ATOP <= 140737479966720 ->
    140735332483072 <= ATOP ->
    ac_lo F + ARM_STACK_S <= ac_sp F - S_DS_FRAME ->
    ATOP <= ac_lo F ->
    dinv d6 ->
    rw_cells psegsS m8 (ac_sp F - S_DS_FRAME + 112) [C8 (Z_to_bv 64 dlen')] ->
    (rcv = 0 -> dlen' = zlength out) ->
    0 <= dl <= 16384 ->
    0 <= dlen' <= dl ->
    length sv = 13%nat ->
    mf 5 d d6 ->
    d_out_bytes d6 + 239 * 2 < 2 ^ 63 ->
    Forall (fun b : Z => 0 <= b < 256) out ->
    zlength out <= dl ->
    bytes_at psegsS m8 (A2 + 16) (to_bytes out) ->
    d_pc d6 <= d_fe d6 ->
    presS F (winArmS F) m m8 ->
    - 2 ^ 31 <= rcv < 2 ^ 31 ->
    d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31 ->
    rw_cells psegsS m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))] ->
    rw_cells psegsS m (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
    VAT psegsS m (ac_sp F + S_V_OFF) c ->
    ExitKitP.exit_kitP m ->
    0 < A2 ->
    A2 + 16400 <= ATOP ->
    A2 + 16400 <= 65536 \/ 1667072 <= A2 ->
    1 <= zlength l1 <= 239 ->
    forall (a : unit) (d' : DS) (s' : PState) (ms' : machine_state),
      noteG_postS librep hp F (ac_sp F - S_DS_FRAME) d6 c5 l1 m8 [] (Z_to_bv 64 S2P_RET_NOTE) (Z_to_bv 64 (ac_sp F + S_V_OFF))
        (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 rcv) w3 (Z_to_bv 64 PDSL_STATICS) s5 s6 s7 s8 s9 s10 s11 (a, d') s' ms' ->
      implM psegsS (((if (rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT)
                      then zreport ps_so set_so_ps (s"  out") rcv out;;; ZArmsD.keepD raw_malloc raw_free K_RAW out
                      else ret tt);;; ret (ZArmsD.rc_okZ rcv)) d') s'
        (arm_postS librep hp F 2 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'.
  Proof.
    intros F d d6 m m8 c c5 sv inb out l1 rcv dl dlen' A2 w3 s5 s6 s7 s8 s9 s10 s11 AOK A16 AAB AB47 AH AL ALO CE DI6 DLC8 DLEQ8 DLR DLR8 LSV MF06 OB6 OB8 OL8 OUTB8 PC6 PR08 RCR8 RM2 SOUT8 SVC V XK Z1 Z4 Z5 LL1.
    set (SPD := ac_sp F - S_DS_FRAME) in *.
    cbv beta. intros [] d9 st9 ms9 PO9.
    destruct PO9 as (o0 & o1 & o2 & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & o3 & o4 & o5 & o6 & FR9 & fc9 & m9 & -> & FC9 & Ed9 & MC9
                     & FRM9 & PR89 & MU9 & WM9).
    cbn [snd] in Ed9. subst d9. cbn [snd] in MC9.
    assert (DI9 : dinv (PA_model.vnote_d true l1 d6)) by (apply PA_model.vnote_d_dinv; [lia| lia| exact DI6]).
    assert (MF69 : mf 1 d6 (PA_model.vnote_d true l1 d6)) by (apply PA_model.vnote_d_mf; [lia| exact PC6]).
    set (d9 := PA_model.vnote_d true l1 d6) in *.
    rewrite (ret_pc_even S2P_RET_NOTE) by (unfold S2P_RET_NOTE; cbn; lia).
    assert (PR09 : presS F (winArmS F) m m9).
    { eapply PA_fr_lib.presS_trans; [exact PR08|]. eapply presS_mono2; [| exact PR89]. intros a X; left; exact X. }
    assert (MF09 : mf 6 d d9) by (replace 6 with (5 + 1) by reflexivity; eapply mf_trans; [exact MF06| exact MF69| lia| lia]).
    assert (PC9 : d_pc d9 <= d_fe d9) by (clear - MF69 PC6; pose proof (mf_pc _ _ _ MF69); pose proof (mf_fe _ _ _ MF69); lia).
    assert (OB9 : d_out_bytes d9 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF69) as O9; clear - O9 OB6; lia).
     
    assert (DL9 : rw_cells psegsS m9 (SPD + 112) [C8 (Z_to_bv 64 dlen')]).
    { eapply rw_cells_transport; [exact DLC8| exact MU9| exact WM9|]. unfold noteW_GS. cbn.
      clear - AL ALO CE; unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia. }
    assert (SOUT9 : rw_cells psegsS m9 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact SOUT8| exact MU9| exact WM9|]. unfold noteW_GS, PDSL_STATICS. cbn.
      clear - AL ALO CE; unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia. }
    assert (OUTB9 : bytes_at psegsS m9 (A2 + 16) (to_bytes out)).
    { eapply bytes_at_transport; [exact OUTB8| exact MU9|]. unfold noteW_GS. rewrite PA_fr_lib.to_bytes_length.
      cbn [disjoint_from fst snd]. clear - OL8 DLR Z1 Z4 Z5 AL ALO CE; unfold zlength in *; unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia. }
    pose proof MC9 as (LA9 & LBL9 & V9 & REL9 & WF9 & CH9 & SCR9 & HP9 & C6B9 & LR9 & AEF9 & SO9 & PAY9 & CFG9 & IB19 & IB29 & IB39
                       & ERR9 & UP9 & UR9 & SYS9 & SB9 & MEMI9 & ST9 & AUX9 & GZ9).
     
    apply PA_fr_lib.implM_prefix'.
    eapply (ps2_s5 _ SPD rcv dlen' (A2 + 16) m9 FR9 fc9);
      [ clear - AL CE ALO; unfold SPD, S_DS_FRAME, ARM_STACK_S in *; lia
      | clear - AAB AB47; unfold SPD, S_DS_FRAME, S_TR_FRAME in *; lia
      | exact RCR8 | clear - DLR8 DLR; lia | clear - Z1 Z4 AH; lia | exact MEMI9 | exact DL9 | exact SOUT9 | | | ].
    *  
      intros NRZ.
      destruct ((rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
      { exfalso. apply andb_prop in CND. destruct CND as [CN1 _]. apply Z.eqb_eq in CN1. exact (NRZ CN1). }
      apply evt_done. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp.PSpMD.implMD_ret_bind. apply implMD_ret.
      eapply (ps1_stub _ SPD rcv m9 FR9 fc9); [exact RCR8|].
      replace (if rcv =? 0 then 0 else 1) with (ZArmsD.rc_okZ rcv) by (unfold ZArmsD.rc_okZ; reflexivity).
      apply evt_done.
      eapply (arm_post_of2 F d d9 m m9 st9 _ sv _ _ (ZArmsD.rc_okZ rcv)); [exact AOK| exact MC9| exact PR09| exact LSV| exact SVC
        | eapply mf_arm_frame; [exact MF09| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]| exact FC9
        | unfold ZArmsD.rc_okZ; destruct (rcv =? Z_OK); cbv [DSL_OK DSL_LIBERR]; lia].
    *  
      intros R0 DGT.
      destruct ((rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
      { exfalso. apply andb_prop in CND. destruct CND as [_ CN2]. apply Z.leb_le in CN2.
        change (Z.of_N SC_OUT) with 16384 in CN2. clear - CN2 DGT. lia. }
      apply evt_done. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp.PSpMD.implMD_ret_bind. apply implMD_ret.
      eapply (ps1_stub _ SPD rcv m9 FR9 fc9); [exact RCR8|].
      replace (if rcv =? 0 then 0 else 1) with (ZArmsD.rc_okZ rcv) by (unfold ZArmsD.rc_okZ; reflexivity).
      apply evt_done.
      eapply (arm_post_of2 F d d9 m m9 st9 _ sv _ _ (ZArmsD.rc_okZ rcv)); [exact AOK| exact MC9| exact PR09| exact LSV| exact SVC
        | eapply mf_arm_frame; [exact MF09| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]| exact FC9
        | unfold ZArmsD.rc_okZ; destruct (rcv =? Z_OK); cbv [DSL_OK DSL_LIBERR]; lia].
    *  
      intros R0 DLE. subst rcv.
      destruct ((0 =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
      2:{ exfalso. unfold Z_OK in CND. rewrite Z.eqb_refl in CND. cbn [andb] in CND. apply Z.leb_gt in CND.
          change (Z.of_N SC_OUT) with 16384 in CND. clear - CND DLE. lia. }
      apply evt_done.
      specialize (DLEQ8 eq_refl). subst dlen'.
      assert (OLR : 0 <= zlength out <= 16384) by (pose proof (zlength_nonneg' out) as NN; clear - NN DLE; lia).
      apply implMD_bind_assoc2.
      eapply implMD_bind.
      { eapply (REPORT librep hp LR_FRAME LR_VM TW F SPD d9 st9 m9 _ (s"  out") out S2P_OUT (A2 + 16) 0 []);
          [ exact AOK | exact MC9
          | apply rw_cells_nil2; clear - AL ALO CE AAB AB47; unfold SPD, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia
          | cbn [cells_size]; unfold SPD, S_DS_FRAME in *; lia
          | unfold SPD, S_DS_FRAME; clear - A16; lia
          | unfold SPD; first [apply Z.le_refl | lia]
          | unfold S_VNOTE_DEPTH, ARM_STACK_S in *; clear - ALO; unfold SPD in *; lia
          | vm_compute; reflexivity
          | cbn; lia
          | lia
          | exact OB8
          | exact OUTB9
          | clear - Z1; lia
          | clear - Z1 Z4 AH OLR; unfold zlength in *; lia
          | exact OB9
          | exact FC9 ]. }
      cbv beta. intros [] d10 st10 ms10 PO10.
      destruct PO10 as (n0 & n1 & n2 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & n3 & n4 & n5 & n6 & FR10 & fc10 & m10 & -> & FC10 & Ed10
                        & MC10 & FRM10 & PR910 & MU10 & WM10).
      cbn [snd] in Ed10. subst d10. cbn [snd] in MC10.
      rewrite (ret_pc_even S2P_RET_REPORT) by (unfold S2P_RET_REPORT; cbn; lia).
      set (l2 := firstn 239 (report_line (s"  out") 0 out)) in *.
      assert (LL2 : zlength l2 <= 239) by (subst l2; unfold zlength; rewrite length_firstn; clear; lia).
      assert (MF910 : mf 1 d9 (PA_model.vnote_d true l2 d9)) by (apply PA_model.vnote_d_mf; [exact LL2| exact PC9]).
      assert (DI10 : dinv (PA_model.vnote_d true l2 d9)) by (apply PA_model.vnote_d_dinv; [exact LL2| exact OB9| exact DI9]).
      set (d10 := PA_model.vnote_d true l2 d9) in *.
      assert (PC10 : d_pc d10 <= d_fe d10) by (clear - MF910 PC9; pose proof (mf_pc _ _ _ MF910); pose proof (mf_fe _ _ _ MF910); lia).
      assert (PR010 : presS F (winArmS F) m m10).
      { eapply PA_fr_lib.presS_trans; [exact PR09|]. eapply presS_mono2; [| exact PR910]. intros a X; left; exact X. }
      assert (DL10 : rw_cells psegsS m10 (SPD + 112) [C8 (Z_to_bv 64 (zlength out))]).
      { eapply rw_cells_transport; [exact DL9| exact MU10| exact WM10|]. unfold noteW_GS. cbn.
        clear - AL ALO CE; unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia. }
      assert (SOUT10 : rw_cells psegsS m10 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [exact SOUT9| exact MU10| exact WM10|]. unfold noteW_GS, PDSL_STATICS. cbn.
        clear - AL ALO CE; unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia. }
      assert (OUTB10 : bytes_at psegsS m10 (A2 + 16) (to_bytes out)).
      { eapply bytes_at_transport; [exact OUTB9| exact MU10|]. unfold noteW_GS. rewrite PA_fr_lib.to_bytes_length.
        cbn [disjoint_from fst snd]. clear - OLR Z1 Z4 Z5 AL ALO CE; unfold zlength in *; unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia. }
      pose proof MC10 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI10 & _ & _ & _).
       
      apply PA_fr_lib.implM_prefix'.
      eapply (ps2_s6 _ SPD (zlength out) (A2 + 16) m10 FR10 fc10);
        [ clear - AL CE ALO; unfold SPD, S_DS_FRAME, ARM_STACK_S in *; lia
        | clear - AAB AB47; unfold SPD, S_DS_FRAME, S_TR_FRAME in *; lia
        | clear - OLR; lia | clear - Z1 Z4 AH; lia | exact MEMI10 | exact DL10 | exact SOUT10 |].
      eapply (ps1_keep _ SPD m10 FR10 fc10).
      apply evt_done.
       
      destruct (proj1 (MemInvSc_NL librep hp F d10 st10 m10 _) MC10) as (LA10 & LBL10 & NL10 & LR10).
      pose proof NL10 as (_ & _ & _ & _ & SCR10 & HP10 & _).
      pose proof SCR10 as (_ & _ & _ & _ & LA010 & pp1 & pp2 & pp3 & pp4 & A1'' & A2'' & A3'' & A4'' & _ & _ & _ & ELA10 & SCC10 & _ & _ & _).
      pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC10) as [_ SCC10r]. cbn [cells_size csize Nat.add] in SCC10r.
      pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC10r) as [SO10' _].
      replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO10' by lia.
      assert (IN2L10 : In (pp2, A2'', 16400) (ac_lb F ++ LA10 ++ LBL10)).
      { apply in_or_app; right; apply in_or_app; left; rewrite ELA10; apply in_or_app; right; do 2 apply in_cons; apply in_eq. }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP10 IN2L10) as (W1 & W2 & W3 & W4 & W5). cbn in W1, W2, W3, W4, W5.
      assert (EA2 : A2'' = A2).
      { pose proof (rw_cells_C8_lit_eq2 _ _ _ _ SO10' SOUT10 ltac:(clear - W1 W4 AH; lia) ltac:(clear - Z1 Z4 AH; lia)) as EQA2. clear - EQA2. lia. }
      subst A2''.
      eapply implMD_bind.
      { assert (KDP : KEEP_DEPTH_S <= ARM_STACK_S) by (vm_compute; discriminate).
        eapply (KEEP KILL HPUT KEEPFILE LR_FRAME F SPD [] d10 st10 m10 _ LA10 LBL10 K_RAW out (A2 + 16) (pp2, A2, 16400));
          [ exact AOK | exact NL10 | exact LR10
          | apply rw_cells_nil2; clear - AL ALO CE AAB AB47; unfold SPD, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia
          | cbn [cells_size]; unfold SPD, S_DS_FRAME in *; lia
          | unfold SPD, S_DS_FRAME; clear - A16; lia
          | unfold SPD; apply Z.le_refl
          | unfold ARM_STACK_S in *; clear - ALO KDP; unfold SPD in *; lia
          | exact DI10 | exact PC10
          | left; reflexivity
          | exact OB8
          | unfold zlength in *; clear - OLR; lia
          | exact OUTB10 | exact IN2L10
          | cbn [blk_addr blk_size fst snd]; lia
          | cbn [blk_addr blk_size fst snd]; unfold zlength in *; clear - OLR; lia
          | unfold S1P_RET_KEEP; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity
          | exact FC10
          |  
            exact (LocalePresS.LOCALE_OK_presS F (winArmS F) m m10 PR010 (proj2 (proj2 XK)))
          |  
            pose proof (mf_alloc_n _ _ _ MF09) as TK9; pose proof (mf_alloc_n _ _ _ MF910) as TK10;
            clear - TK9 TK10 RM2; try unfold GzCloseM.GZCLOSE_TICKS_S; try unfold ArmSpec.GZCLOSE_TICKS_S;
            unfold ARM_TICKS_MAX in RM2; lia ]. }
      cbv beta. intros [] d11 st11 ms11 PO11.
      destruct PO11 as (ra11 & v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR11 & fc11 & m11 & c11 & -> & FC11
                        & MC11 & FRc11 & PR1011 & DI11 & MF11).
      cbn [snd] in MC11, DI11, MF11.
      apply implMD_ret.
      rewrite (ret_pc_even S1P_RET_KEEP) by (unfold S1P_RET_KEEP; cbn; lia).
      eapply (ps1_s10 _ SPD 0 m11 FR11 fc11); [lia|].
      replace (if 0 =? 0 then 0 else 1) with (ZArmsD.rc_okZ 0) by (unfold ZArmsD.rc_okZ; reflexivity).
      apply evt_done.
      assert (MF011 : mf (6 + 1 + GzCloseM.GZCLOSE_TICKS_S) d d11).
      { eapply mf_trans; [eapply mf_trans; [exact MF09| exact MF910| lia| lia]| exact MF11| lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia]. }
      apply (arm_post_of2 F d d11 m m11 st11 c11 sv _ _ (ZArmsD.rc_okZ 0)); [exact AOK| exact MC11| | exact LSV| exact SVC
        | eapply mf_arm_frame; [exact MF011| unfold ARM_OUT_MAX, ARM_NOTES_MAX, GzCloseM.GZCLOSE_TICKS_S; lia]| exact FC11
        | unfold ZArmsD.rc_okZ; cbv [Z_OK DSL_OK]; cbn; lia].
      eapply PA_fr_lib.presS_trans; [exact PR010|]. eapply presS_mono2; [| exact PR1011]. intros a X; left; exact X.
  Qed.

   
  Theorem uncompress2_S : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 2%N.
  Proof.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB0 LSV SVC LOC -> -> FC FS GR XK.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & C6B & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    set (SPD := ac_sp F - S_DS_FRAME) in *.
    assert (ESPD : SPD + S_DS_FRAME = ac_sp F) by (subst SPD; lia).
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 2%N d) with (zstepS 2%N d).
    rewrite Z2S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_uncompress.
    rewrite <- S2P_ENTRY_arm. unfold wz in *.
     
    pose proof (rw_cells_split_CB psegsS m SPD [] 232 loc [] [64; 8; 40; 8; 112]%nat LOC ltac:(reflexivity)) as FS0.
    cbn [mk_CB_cells app] in FS0.
    lazymatch type of FS0 with rw_cells _ _ _ (CB 64 ?b1 :: CB 8 ?b2 :: CB 40 ?b3 :: CB 8 ?b4 :: CB 112 ?b5 :: _) =>
      set (lo0 := b1) in FS0; set (jsl := b2) in FS0; set (mid0 := b3) in FS0; set (jdl := b4) in FS0; set (hi0 := b5) in FS0 end.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) FS0) as [FLO R1]. cbn [cells_size csize Nat.add] in R1.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R1) as [FSL R2]. cbn [cells_size csize Nat.add] in R2.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R2) as [FMID R3]. cbn [cells_size csize Nat.add] in R3.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R3) as [FDL FHI]. cbn [cells_size csize Nat.add] in FHI.
    clear FS0 R1 R2 R3.
    replace (SPD + Z.of_nat 64) with (SPD + 64) in FSL by lia.
    replace (SPD + Z.of_nat 64 + Z.of_nat 8) with (SPD + 72) in FMID by lia.
    replace (SPD + Z.of_nat 64 + Z.of_nat 8 + Z.of_nat 40) with (SPD + 112) in FDL by lia.
    replace (SPD + Z.of_nat 64 + Z.of_nat 8 + Z.of_nat 40 + Z.of_nat 8) with (SPD + 120) in FHI by lia.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_stage.rw_cells_CB8_C8 m (SPD + 64) jsl FSL) as FSL8.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_stage.rw_cells_CB8_C8 m (SPD + 112) jdl FDL) as FDL8.
     
    pose proof SCR as (TIN & TOUT & TDI & TWI & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC) as [SIN SCC2]. cbn [cells_size csize Nat.add] in SCC2.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC2) as [SOUT _].
    replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SOUT by lia.
    clear SCC2.
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; repeat first [apply in_eq | apply in_cons]. }
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; repeat first [apply in_eq | apply in_cons]. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
     
    unfold DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite TIN, TOUT. cbn [andb negb].
     
    apply PA_fr_lib.implM_prefix'.
    eapply (ps2_s0 _ (A1 + 16) (A2 + 16) m FR fc);
      [clear - Y1 Y4 AH; lia| clear - Z1 Z4 AH; lia| exact MEMI| exact SIN| exact SOUT| | |].
    - intros Z0. exfalso. clear - Z0 Y1. lia.
    - intros _ Z0. exfalso. clear - Z0 Z1. lia.
    - intros _ _. apply evt_done.
      eapply implMD_bind.
      { eapply (STAGE F d st m c SPD (A1 + 16) 0%nat K_ZBUF FR fc).
        all: first [ exact AOK | exact MI | exact DI | (right; reflexivity) | lia
                   | exact SIN
                   | (clear - Y1 Y4 AH; lia)
                   | (unfold SPD, S_DS_FRAME; clear - A16; lia)
                   | (unfold SPD; lia)
                   | (unfold STAGE_DEPTHP, ARM_STACK_S in *; clear - ALO; unfold SPD in *; lia) ]. }
      cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_post in PO3. cbv beta iota in PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m4 & c4 & -> & -> & MC4 & EH4
                       & EA4 & K34 & MF34 & DI4 & ILEN & IBY & INB4 & MU4 & WM4 & PR34).
      rewrite (ret_pc_even S2P_RET_STAGE) by (unfold S2P_RET_STAGE; cbn; lia).
      change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU4.
      unfold STAGE_DEPTHP in MU4.
      unfold wz in *.
       
      pose proof MC4 as (LA4 & LBL4 & V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & C6B4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34 & ERR4
                         & UP4 & UR4 & SYS4 & SB4 & MEMI4 & ST4 & AUX4 & GZ4).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PA_lib.u8_pre_ofA hp F d3 st m4 c4 LA4 LBL4 AOK V4 REL4 WF4 CH4 HP4 IB14 IB24 IB34) as (WFC4 & PRE4 & PPOS4 & PTOP4).
      pose proof REL4 as (G1 & G2 & G3 & G4 & G5 & Grest).
      apply PA_fr_lib.implM_prefix'.
      eapply (ps2_s1 _ (Z_to_bv 64 (zlength inb)) m4 FR fc).
      eapply evt_cut; [eapply (P_u16_u64.P_dsl_u16_spec (ac_sp F + S_V_OFF) c4 (to_bytes (d_prog d3)) m4);
                       [exact V4| rewrite G1; unfold u8ro; exact PAY4| exact MEMI4| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_stage.opnd_of_u8_pre' _ _ _ PRE4)]|].
      intros ms5 PO5. unfold P_u16_u64.P_dsl_u16_post in PO5.
      destruct PO5 as (w11 & w12 & w13 & w14 & m5 & -> & MU5 & WM5 & MI5 & V5 & PB5).
      rewrite (ret_pc_even S2P_RET_U16) by (unfold S2P_RET_U16; cbn; lia).
      set (u16v := fst (P_u16_u64.u16_fun (mv_frame_end c4) (to_bytes (d_prog d3)) (mv_pc c4))) in *.
      set (u16p := snd (P_u16_u64.u16_fun (mv_frame_end c4) (to_bytes (d_prog d3)) (mv_pc c4))) in *.
      pose proof PRE4 as (_ & _ & _ & _ & PL4 & PCFE4 & FEPL4 & _ & _).
      pose proof (P_u16_u64.u16_bounds (mv_frame_end c4) (to_bytes (d_prog d3)) (mv_pc c4) PCFE4) as [U16R PC1R].
      fold u16v in U16R. fold u16p in PC1R.
       
      apply evt_done.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PA_lib.implMD_run_bind _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT));
        [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.dsl_bounded_run|].
      cbv beta zeta.
      pose proof (bounded_sim2 hp (ac_pay F) (ac_cfg F) d3 c4 REL4 WF4) as (OCV & RELb & WFb & Kb).
      fold u16v in OCV. fold u16p in RELb.
      set (d4 := snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT d3)) in *.
      pose proof Kb as (KbP & KbC & KbF & KbH & KbT & KbA & KbB & KbS & KbN & KbO & KbW & KbD & KbTE).
      assert (PC3 : d_pc d3 <= d_fe d3) by (clear - MF34; pose proof (mf_pc _ _ _ MF34); pose proof (mf_fe _ _ _ MF34); lia).
      pose proof (bounded_prstep2 SC_OUT d3) as PS34. fold d4 in PS34.
      pose proof (PA_model.prstep_dinv _ _ PS34 PC3 DI4) as DI4b.
      pose proof (PA_model.prstep_mf _ _ PS34 PC3) as MF34b.
      assert (PC4 : d_pc d4 <= d_fe d4) by (clear - MF34b PC3; pose proof (mf_pc _ _ _ MF34b); pose proof (mf_fe _ _ _ MF34b); lia).
       
      assert (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact ST4| exact MU5| exact WM5|]. cbn. unfold S_V_OFF in *. lia. }
      assert (MC5 : MemInvSc librep hp F d4 st m5 (set_pc c4 u16p)).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d3 d4 st m4 m5
                  [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] c4 (set_pc c4 u16p));
          first [ exact AOK | exact MC4 | exact MU5 | exact WM5 | exact MI5 | exact ST5 | exact V5 | exact RELb | exact WFb
                | (apply Z.eq_le_incl; symmetry; apply prstep_steps2; exact PS34)
                | (destruct c4; reflexivity)
                | assumption
                | (repeat constructor; cbn; unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME in *; lia) ]. }
       
      assert (SL5 : rw_cells psegsS m5 (SPD + 64) [C8 (le_bytes_to_word jsl)]).
      { eapply rw_cells_transport; [eapply rw_cells_transport; [exact FSL8| exact MU4| exact WM4|]| exact MU5| exact WM5|].
        all: cbn; clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO CE A16; unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia. }
      assert (DL5 : rw_cells psegsS m5 (SPD + 112) [C8 (le_bytes_to_word jdl)]).
      { eapply rw_cells_transport; [eapply rw_cells_transport; [exact FDL8| exact MU4| exact WM4|]| exact MU5| exact WM5|].
        all: cbn; clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO CE A16; unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia. }
      assert (SIN5 : rw_cells psegsS m5 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [eapply rw_cells_transport; [exact SIN| exact MU4| exact WM4|]| exact MU5| exact WM5|].
        all: cbn; clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO CE A16; unfold PDSL_STATICS, SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia. }
      assert (SOUT5 : rw_cells psegsS m5 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [eapply rw_cells_transport; [exact SOUT| exact MU4| exact WM4|]| exact MU5| exact WM5|].
        all: cbn; clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO CE A16; unfold PDSL_STATICS, SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia. }
       
      apply PA_fr_lib.implM_prefix'.
      eapply (ps2_s2 _ SPD u16v (zlength inb) (le_bytes_to_word jdl) (le_bytes_to_word jsl) m5 FR fc);
        [ clear - AL CE ALO; unfold SPD, S_DS_FRAME, ARM_STACK_S in *; lia
        | clear - AAB AB47; unfold SPD, S_DS_FRAME, S_TR_FRAME in *; lia
        | exact U16R
        | clear - ILEN; pose proof (zlength_nonneg' inb); lia
        | exact MI5 | exact DL5 | exact SL5 | ].
      intros m6 v11 v12 MI6 DL6 SL6 MU6 WM6.
       
      assert (VAT6 : VAT psegsS m6 (ac_sp F + S_V_OFF) (set_pc c4 u16p)).
      { unfold VAT in *. eapply rw_cells_transport; [exact V5| exact MU6| exact WM6|].
        rewrite vcells_size. cbn. unfold SPD, VSIZE, S_V_OFF, S_DS_FRAME in *. lia. }
      assert (ST6 : stk psegsS m6 (ac_lo F) (ac_sp F)).
      { assert (SR : ac_lo F <= SPD + 64 /\ SPD + 120 <= ac_sp F) by (clear - ALO; unfold SPD, S_DS_FRAME, ARM_STACK_S in *; lia).
        destruct (stk_split psegsS m5 (ac_lo F) (SPD + 64) (ac_sp F) ST5 ltac:(lia)) as [S0 Sr].
        destruct (stk_split psegsS m5 (SPD + 64) (SPD + 72) (ac_sp F) Sr ltac:(lia)) as [_ Sr2].
        destruct (stk_split psegsS m5 (SPD + 72) (SPD + 112) (ac_sp F) Sr2 ltac:(lia)) as [S2 Sr3].
        destruct (stk_split psegsS m5 (SPD + 112) (SPD + 120) (ac_sp F) Sr3 ltac:(lia)) as [_ S4].
        assert (T0 : stk psegsS m6 (ac_lo F) (SPD + 64)) by (eapply stk_transport_disjoint; [exact S0| exact MU6| exact WM6| cbn; lia]).
        assert (T1 : stk psegsS m6 (SPD + 64) (SPD + 72)).
        { pose proof (stk_of_rw_cells psegsS m6 _ _ SL6) as X. cbn [cells_size csize Nat.add] in X.
          replace (SPD + 72) with (SPD + 64 + Z.of_nat 8) by lia. exact X. }
        assert (T2 : stk psegsS m6 (SPD + 72) (SPD + 112)) by (eapply stk_transport_disjoint; [exact S2| exact MU6| exact WM6| cbn; lia]).
        assert (T3 : stk psegsS m6 (SPD + 112) (SPD + 120)).
        { pose proof (stk_of_rw_cells psegsS m6 _ _ DL6) as X. cbn [cells_size csize Nat.add] in X.
          replace (SPD + 120) with (SPD + 112 + Z.of_nat 8) by lia. exact X. }
        assert (T4 : stk psegsS m6 (SPD + 120) (ac_sp F)) by (eapply stk_transport_disjoint; [exact S4| exact MU6| exact WM6| cbn; lia]).
        eapply (stk_merge psegsS m6 _ (SPD + 64)); [exact T0| | lia].
        eapply (stk_merge psegsS m6 _ (SPD + 72)); [exact T1| | lia].
        eapply (stk_merge psegsS m6 _ (SPD + 112)); [exact T2| | lia].
        eapply (stk_merge psegsS m6 _ (SPD + 120)); [exact T3| exact T4| lia]. }
      assert (MC6 : MemInvSc librep hp F d4 st m6 (set_pc c4 u16p)).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d4 d4 st m5 m6 [(SPD + 112, SPD + 120); (SPD + 64, SPD + 72)]
                  (set_pc c4 u16p) (set_pc c4 u16p));
          first [ exact AOK | exact MC5 | exact MU6 | exact WM6 | exact MI6 | exact ST6 | exact VAT6 | exact RELb | exact WFb
                | reflexivity | apply Z.le_refl
                | (repeat constructor; cbn; clear - ALO; unfold SPD, S_V_OFF, ARM_STACK_S, S_DS_FRAME in *; lia) ]. }
      assert (SIN6 : rw_cells psegsS m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SIN5| exact MU6| exact WM6|]. cbn.
        clear - AL ALO CE; unfold PDSL_STATICS, SPD, S_DS_FRAME, ARM_STACK_S in *; lia. }
      assert (SOUT6 : rw_cells psegsS m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [exact SOUT5| exact MU6| exact WM6|]. cbn.
        clear - AL ALO CE; unfold PDSL_STATICS, SPD, S_DS_FRAME, ARM_STACK_S in *; lia. }
      assert (PB6 : u8ro psegsS m6 (mv_prog c4) (to_bytes (d_prog d3))).
      { unfold u8ro in *. eapply bytes_at_transport; [exact PB5| exact MU6|]. rewrite G1, PA_fr_lib.to_bytes_length.
        cbn. unfold zlength in PTOP4. clear - PTOP4 AL ALO CE; unfold SPD, S_DS_FRAME, ARM_STACK_S in *; lia. }
      assert (FOK5 : P_aflag.flag_ok (set_pc c4 u16p)).
      { pose proof RELb as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
        pose proof (vw_bits _ WFb) as RB. pose proof (vw_nbits _ WFb) as RNB. unfold P_aflag.flag_ok. rewrite EB, ENB. lia. }
      assert (PRE5 : P_aflag.u8_pre (ac_sp F + S_V_OFF) (set_pc c4 u16p) (to_bytes (d_prog d3))).
      { pose proof (P_aflag.u8_pre_next _ _ _ (P_aflag.u8_pre_next _ _ _ PRE4)) as X. rewrite set_pc_set_pc2 in X.
        replace u16p with (P_aflag.u8_pc (set_pc c4 (P_aflag.u8_pc c4))); [exact X|].
        unfold u16p. rewrite u16_u8_2. reflexivity. }
       
      apply evt_done.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PA_lib.implMD_run_bind DslPrimD.dsl_flag PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|].
      pose proof (PA_model.flag_sim hp (ac_pay F) (ac_cfg F) d4 (set_pc c4 u16p) RELb WFb) as (KF5 & REL5 & WF5 & K45).
      rewrite KbP in KF5, REL5.
      pose proof (PA_model.flagD_mf d4 PC4) as MF45. pose proof (PA_model.flagD_dinv d4 DI4b) as DI5.
      destruct (PA_model.flagD d4) as [two d5] eqn:EF5. cbn [fst snd] in KF5, REL5, WF5, K45, MF45, DI5 |- *.
      set (P := to_bytes (d_prog d3)) in *.
      set (c5 := P_aflag.flag_vmc (set_pc c4 u16p) P) in *.
       
      apply PA_fr_lib.implM_prefix'.
      eapply evt_cut.
      { eapply (FLAG SPD (ac_sp F + S_V_OFF) (set_pc c4 u16p) P m6 FR fc); [exact VAT6| exact PB6| exact MI6| exact PRE5| exact FOK5]. }
      cbv beta. intros ms7 (y1 & y11 & y12 & y13 & y14 & m7 & -> & MU7 & WM7 & MI7 & V7 & PB7).
      rewrite (ret_pc_even S2P_RET_FLAG) by (unfold S2P_RET_FLAG; cbn; lia).
      fold c5 in V7.
       
      pose proof K45 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
      assert (DST5 : d_steps d5 = d_steps d4)
        by exact (af_steps _ _ (mf_arm_frame 0 d4 d5 MF45 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
      assert (ST7 : stk psegsS m7 (ac_lo F) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact ST6| exact MU7| exact WM7|]. cbn. unfold S_V_OFF in *. lia. }
      assert (EHV7 : mv_h c5 = mv_h (set_pc c4 u16p) /\ mv_arena c5 = mv_arena (set_pc c4 u16p))
        by (subst c5; destruct c4; split; reflexivity).
      assert (MC7 : MemInvSc librep hp F d5 st m7 c5).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d4 d5 st m6 m7
                  [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (ac_sp F + S_V_OFF + 576, ac_sp F + S_V_OFF + 584)]
                  (set_pc c4 u16p) c5);
          first [ exact AOK | exact MC6 | exact MU7 | exact WM7 | exact MI7 | exact ST7 | exact V7 | exact REL5 | exact WF5
                | exact (proj1 EHV7) | exact (proj2 EHV7) | exact E5A | exact E5H | exact E5T | exact E5B | exact E5P | exact E5C
                | exact E5S | exact E5N | exact DST5 | (rewrite DST5; apply Z.le_refl)
                | (repeat constructor; cbn; unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME in *; lia) ]. }
      assert (SIN7 : rw_cells psegsS m7 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SIN6| exact MU7| exact WM7|]. cbn.
        clear - AL ALO CE; unfold PDSL_STATICS, SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia. }
      assert (SOUT7 : rw_cells psegsS m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [exact SOUT6| exact MU7| exact WM7|]. cbn.
        clear - AL ALO CE; unfold PDSL_STATICS, SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia. }
       
      assert (FVR : 0 <= P_aflag.flag_val (set_pc c4 u16p) P < 2^64) by (rewrite <- KF5; destruct two; cbn; lia).
      eapply (ps2_s3 _ SPD (P_aflag.flag_val (set_pc c4 u16p) P) (A1 + 16) (A2 + 16) (Z_to_bv 64 (zlength inb)) m7 FR fc);
        [ clear - AL CE ALO; unfold SPD, S_DS_FRAME, ARM_STACK_S in *; lia
        | clear - AAB AB47; unfold SPD, S_DS_FRAME, S_TR_FRAME in *; lia
        | exact FVR | clear - Y1 Y4 AH; lia | clear - Z1 Z4 AH; lia | exact MI7 | exact SIN7 | exact SOUT7 | | ].
      +  
        intros FV0.
        assert (TW0 : two = false).
        { destruct two; [| reflexivity]. exfalso. rewrite FV0 in KF5. cbv [Z.b2z] in KF5. discriminate KF5. }
        subst two.
        apply evt_done. cbv beta iota zeta.
         
        destruct (zc_minvcS.zc_preS librep hp F d5 st m7 c5 AOK MC7)
          as (LA7 & LBL7 & NL7 & LR7 & HP7 & AEF7 & ERR7 & BRK7 & AUX7 & MEMI7 & STK7 & CE7 & ZST7 & SAB7 & AB477 & SP167
              & SCH7 & ALN7 & CFGB7 & PRE7).
        pose proof NL7 as (_ & _ & _ & CH7 & SCR7 & _).
        pose proof SCR7 as (_ & _ & _ & _ & LA07 & q1 & q2 & q3 & q4 & B1' & B2' & B3' & B4' & k1 & k2 & k3 & ELA7 & SCC7 & K1 & K2 & K3).
        pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC7) as [SI7' SCC7r]. cbn [cells_size csize Nat.add] in SCC7r.
        pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC7r) as [SO7' _].
        replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO7' by lia. clear SCC7r.
        assert (IN1A7 : In (q1, B1', 8208) LA7) by (rewrite ELA7; apply in_or_app; right; repeat first [apply in_eq | apply in_cons]).
        assert (IN2A7 : In (q2, B2', 16400) LA7) by (rewrite ELA7; apply in_or_app; right; repeat first [apply in_eq | apply in_cons]).
        assert (IN1L7 : In (q1, B1', 8208) (ac_lb F ++ LA7 ++ LBL7)) by (apply in_or_app; right; apply in_or_app; left; exact IN1A7).
        assert (IN2L7 : In (q2, B2', 16400) (ac_lb F ++ LA7 ++ LBL7)) by (apply in_or_app; right; apply in_or_app; left; exact IN2A7).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP7 IN1L7) as (X11 & X12 & X13 & X14 & X15). cbn in X11, X12, X13, X14, X15.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP7 IN2L7) as (X21 & X22 & X23 & X24 & X25). cbn in X21, X22, X23, X24, X25.
        assert (EB1 : B1' = A1).
        { pose proof (rw_cells_C8_lit_eq2 _ _ _ _ SI7' SIN7 ltac:(clear - X11 X14 AH; lia) ltac:(clear - Y1 Y4 AH; lia)) as EQA1. clear - EQA1. lia. }
        assert (EB2 : B2' = A2).
        { pose proof (rw_cells_C8_lit_eq2 _ _ _ _ SO7' SOUT7 ltac:(clear - X21 X24 AH; lia) ltac:(clear - Z1 Z4 AH; lia)) as EQA2. clear - EQA2. lia. }
        subst B1' B2'.
        destruct (zc_minvcS.scr_apartS st (ac_lb F) LA7 LBL7 LA07 m7 _ _ _ _ HP7 ELA7) as [SEP12 _].
        cbn [blk_addr blk_size fst snd] in SEP12.
         
        assert (SRC7 : bytes_at psegsS m7 (A1 + 16) (to_bytes inb)).
        { eapply bytes_at_transport; [eapply bytes_at_transport; [eapply bytes_at_transport; [exact INB4| exact MU5|]| exact MU6|]| exact MU7|];
            rewrite PA_fr_lib.to_bytes_length; cbn; clear - ILEN Y1 Y4 AL ALO CE AH; unfold zlength in ILEN;
            unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia. }
        pose proof (zc_minvcS.zc_pad0S m7 _ _ LA7 q1 A1 CH7 IN1A7) as PAD7.
         
        set (dl := Z.of_N (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT d3))) in *.
        assert (DLV : dl = u16v mod 16385) by exact OCV.
        assert (DLR : 0 <= dl <= 16384) by (rewrite DLV; pose proof (Z.mod_pos_bound u16v 16385 ltac:(lia)); lia).
        assert (KD : (Z.to_nat dl <= Z.to_nat 16384)%nat) by (clear - DLR; lia).
        assert (ESUM : sum_nat [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] = 16384%nat).
        { cbn [sum_nat]. transitivity (Z.to_nat 16384); [clear - KD; lia| exact zc_minvcS.n16384S]. }
        pose proof (rw_cells_split_CB psegsS m7 (A2 + 16) [] 16384 k2 [] [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] K2 ESUM) as DSTs.
        cbn [mk_CB_cells app] in DSTs.
        pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) DSTs) as [DSTlo _]. clear DSTs.
        assert (DL7 : rw_cells psegsS m7 (SPD + 112) [C8 (Z_to_bv 64 dl)]).
        { rewrite DLV. eapply rw_cells_transport; [exact DL6| exact MU7| exact WM7|]. cbn. unfold SPD, S_V_OFF, S_DS_FRAME in *. lia. }
        pose proof K34 as (K3P & K3C & K3F & K3H & K3T & K3A & K3B & K3S & K3N & K3OB & K3OW & K3DG & K3TE).
        assert (ALNd : d_alloc_n d5 = d_alloc_n d) by (rewrite E5N, KbN, K3N; reflexivity).
         
        eapply implMD_bind.
        { eapply ((zc_libDPS.zc_uncompress zc_libDPS_proof.zc_libDPS_closed) d5 st (ac_lb F ++ LA7 ++ LBL7) m7
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc (ac_lo F) (ac_ab F)
                    (A2 + 16) (SPD + 112) (A1 + 16) dl inb (firstn (Z.to_nat dl) k2) (Z_to_bv 64 (DslZlibS.zt_errno (d_t d5))));
            rewrite ?unsigned_lit by (clear - AL ALO CE AAB AB47; unfold SPD, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia);
            first [ exact HP7 | exact AEF7 | exact ERR7 | reflexivity | exact BRK7 | exact AUX7 | exact MEMI7 | exact STK7 | exact CE7
                  | exact ZST7 | exact SAB7 | exact AB477 | exact SP167 | exact FC | exact SCH7 | exact (proj1 ALN7) | exact CFGB7
                  | exact SRC7 | exact IBY | exact DSTlo | exact DL7 | exact PRE7 | exact PAD7 | idtac ].
          all: try (unfold zc_libDPS.ZC_TICKS; rewrite ALNd; clear - RM2; unfold ARM_TICKS_MAX in RM2; lia).
          all: try (unfold rclient_range; right; right; exists (q1, A1, 8208); split; [exact IN1L7|];
                    cbn [blk_addr blk_size fst snd]; clear - ILEN; unfold zlength in *; lia).
          all: try (unfold rclient_range; right; right; exists (q2, A2, 16400); split; [exact IN2L7|];
                    cbn [blk_addr blk_size fst snd]; clear - DLR; lia).
          all: try (unfold rclient_range; left; clear - AL ALO CE AAB AB47 A16 AH; unfold SPD, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia).
          all: try (clear - ILEN DLR Y1 Y4 Y5 Z1 Z4 Z5 SEP12 AL ALO CE AAB AB47 A16 AH; unfold zlength in *;
                    unfold SPD, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia).
          all: fail "zcall". }
        cbv beta. intros [[[rcv out] dlen'] slen'] d6 st6 ms6 PO. cbv beta iota in PO. unfold zc_libDPS.zc_postu in PO.
        destruct PO as (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & FR8 & fc8 & m8 & junk8 & -> & FC8
                        & HP8 & BRK8 & SO8 & ED8 & EDJ8 & ALB8 & AEF8 & MI8 & STK8 & ERR8 & AUX8 & OL8 & OB8 & DST8 & DLC8 & SLC8 & RP8
                        & RCR8 & DLEQ8 & DLR8 & SLR8).
        rewrite (ret_pc_even S2P_RET_UNC) by (unfold S2P_RET_UNC; cbn; lia).
        rewrite unsigned_lit in STK8, RP8 by (clear - AL ALO CE AAB AB47; unfold SPD, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia).
         
        pose proof (zc_minvcS.zc_closeS librep hp LR_FRAME_S LR_TSYS F d5 d6 st st6 m7 m8 c5 LA7 LBL7
                      (DslZlibS.zt_errno (d_t d6)) (d_alloc_n d6) dl (SPD + 112) 0 (length out) (Z.to_nat (dl - zlength out))
                      (to_bytes out) junk8 LA07 q1 q2 q3 q4 A1 A2 B3' B4' (Z_to_bv 64 dlen') (Z_to_bv 64 slen')
                      AOK NL7 LR7 ELA7 DLR ltac:(unfold SPD; lia) ltac:(unfold SPD, S_DS_SAVES_OFF; lia) (or_introl eq_refl)
                      RP8 HP8 BRK8 SO8 ED8
                      ltac:(unfold zc_libDPS.ZC_TICKS in ALB8; rewrite ALNd in ALB8; pose proof (vw_alloc_n _ WF) as WA;
                            clear - ALB8 RM2 WA; unfold ARM_TICKS_MAX in RM2; lia)
                      AEF8 MI8 STK8 ERR8 AUX8 DST8 ltac:(clear - OL8 DLR; unfold zlength in *; lia) DLC8 SLC8
                      ltac:(destruct EDJ8 as [EJ|EJ]; rewrite EJ; [exact (ztr02 _ _ _ _ _ LR7) | unfold DslZlibS.ENOMEM; lia]))
          as [MC8 PR78].
         
        apply PA_fr_lib.implM_prefix'.
        eapply (ps2_s4u _ (Z_to_bv 64 rcv) m8 FR8 fc8).
        apply evt_done. rewrite FV0.
         
        assert (PC5 : d_pc d5 <= d_fe d5) by (clear - MF45 PC4; pose proof (mf_pc _ _ _ MF45); pose proof (mf_fe _ _ _ MF45); lia).
        assert (ALB6 : d_alloc_n d5 <= d_alloc_n d6 <= d_alloc_n d5 + 5) by (clear - ALB8; unfold zc_libDPS.ZC_TICKS in ALB8; lia).
        assert (ALR6 : d_alloc_n d6 < 2^31) by (clear - ALB6 ALNd RM2; unfold ARM_TICKS_MAX in RM2; lia).
        assert (DI6 : dinv d6).
        { rewrite ED8. apply tick_dinv2; [apply dinv_sd_t2; exact DI5| cbn; clear - ALB6 ALR6; lia]. }
        assert (MF56 : mf 5 d5 d6) by (rewrite ED8; apply mf_zc2; [exact PC5| cbn; clear - ALB6; lia]).
        assert (OBd6 : d_out_bytes d6 = d_out_bytes d) by (rewrite ED8; cbn; rewrite E5OB, KbO, K3OB; reflexivity).
        assert (OB6 : d_out_bytes d6 + 239 * 2 < 2^63) by (rewrite OBd6; clear - RM3; unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; lia).
        assert (PC6 : d_pc d6 <= d_fe d6) by (rewrite ED8; cbn; exact PC5).
        assert (NR64 : 0 <= zlength inb < 2^64) by (pose proof (zlength_nonneg' inb) as NN; clear - ILEN NN; lia).
        assert (R00 : -2^31 <= 0 < 2^31) by lia.
         
        assert (PR04 : presS F (winArmS F) m m4) by (eapply presS_mono2; [| exact PR34]; intros a X; left; exact X).
        assert (PR45 : presS F (winArmS F) m4 m5).
        { eapply (presS_store2 F st (LA4 ++ LBL4) m4 m4 m5 (winArmS F) (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
            [exact HP4| exact AOK| unfold S_V_OFF, S_DS_FRAME; lia| exact MU5| exact WM5|].
          intros a Ha. left. unfold winVS. lia. }
        assert (PR56 : presS F (winArmS F) m5 m6).
        { eapply (presS_store2 F st (LA4 ++ LBL4) m4 m5 m6 (winArmS F) (SPD + 64) (SPD + 120)); [exact HP4| exact AOK| unfold SPD; lia| | exact WM6|].
          - eapply munch_weaken; [| exact MU6]. unfold sub_fp; cbn [outside]; clear; intros; lia.
          - intros a Ha. right. unfold winDS, S_DS_SAVES_OFF. subst SPD. lia. }
        assert (PR67 : presS F (winArmS F) m6 m7).
        { eapply (presS_store2 F st (LA4 ++ LBL4) m4 m6 m7 (winArmS F) (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 584));
            [exact HP4| exact AOK| unfold S_V_OFF, S_DS_FRAME; lia| | exact WM7|].
          - eapply munch_weaken; [| exact MU7]. unfold sub_fp; cbn [outside]; clear; intros; lia.
          - intros a Ha. left. unfold winVS. lia. }
        assert (PR08 : presS F (winArmS F) m m8).
        { eapply PA_fr_lib.presS_trans; [exact PR04|]. eapply PA_fr_lib.presS_trans; [exact PR45|].
          eapply PA_fr_lib.presS_trans; [exact PR56|]. eapply PA_fr_lib.presS_trans; [exact PR67| exact PR78]. }
        assert (MF06 : mf 5 d d6).
        { replace 5 with (0 + 5) by reflexivity. eapply mf_trans; [| exact MF56| lia| lia].
          replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [| exact MF45| lia| lia].
          replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact MF34| exact MF34b| lia| lia]. }
         
        assert (SOUT8 : rw_cells psegsS m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
        { eapply PSpPres.rpres_rw_cells; [exact RP8| exact SOUT7| |].
          - unfold rclient_range. right. left. unfold PDSL_STATICS, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. cbn. lia.
          - intros a Ha X. unfold zc_libDPS.zcX, PAEF_BLOCK, PDSL_STATICS in *. cbn in Ha.
            destruct X as [X|[X|[X|X]]]; clear - Ha X Z1 Z5 DLR AL ALO CE; unfold SPD, S_DS_FRAME, ARM_STACK_S in *; lia. }
        assert (OUTB8 : bytes_at psegsS m8 (A2 + 16) (to_bytes out)).
        { pose proof (rw_cells_bytes_at _ _ _ _ DST8) as X. cbn [cells_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cbytes] in X.
          apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [X _]. exact X. }
         
        eapply implMD_bind.
        { eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD d6 st6 m8 c5 ZF_uncompress_two (unc_line2 0 (zlength inb) (zlength inb) rcv)
                    [PA_i 0; PA_lu (zlength inb); PA_lu (zlength inb); PA_i rcv] AddrPS.a_dsl_step_68 [] []);
            [ exact AOK | exact MC8
            | apply rw_cells_nil2; clear - AL ALO CE AAB AB47; unfold SPD, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia
            | cbn [cells_size]; unfold SPD, S_DS_FRAME in *; lia
            | unfold SPD, S_DS_FRAME; clear - A16; lia
            | unfold SPD; first [apply Z.le_refl | lia]
            | unfold S_VNOTE_DEPTH, ARM_STACK_S in *; clear - ALO; unfold SPD in *; lia
            | cbn [u64s map app concat]; apply bytes_at_nil; clear - AL ALO CE AAB AB47; unfold SPD, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia
            | vm_compute; reflexivity
            | cbn [Pf_iface.args_static Pf_iface.arg_static app]; split; [li2 R00|]; split; [llu2 NR64|]; split; [llu2 NR64|];
              split; [li2 RCR8| exact I]
            | unfold unc_line2, nl; apply zline_uncompress; first [clear - NR64 R00 RCR8 ILEN; lia | lia]
            | vm_compute; reflexivity
            | apply unc_line2_len
            | apply unc_line2_bytes
            | unfold zlength; cbn [length Z.of_nat];
              first [clear - AL ALO CE AAB AB47 A16 AH; unfold SPD, S_V_OFF, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia
                    | unfold SPD, S_V_OFF, S_DS_FRAME; lia]
            | clear - OB6; lia
            | exact FC8 ]. }
        refine (tail2 F d d6 m m8 c c5 sv inb out _ rcv dl dlen' A2 _ s5 s6 s7 s8 s9 s10 s11
                  AOK A16 AAB AB47 AH AL ALO CE DI6 DLC8 DLEQ8 DLR DLR8 LSV MF06 OB6 OB8 OL8 OUTB8 PC6 PR08 RCR8 RM2 SOUT8 SVC V XK Z1 Z4 Z5 _).
        apply unc_line2_len.
      +  
        intros FV1.
        assert (TW1 : two = true).
        { destruct two; [reflexivity|]. exfalso. apply FV1. rewrite <- KF5. reflexivity. }
        subst two.
        apply evt_done. cbv beta iota zeta.
         
        destruct (zc_minvcS.zc_preS librep hp F d5 st m7 c5 AOK MC7)
          as (LA7 & LBL7 & NL7 & LR7 & HP7 & AEF7 & ERR7 & BRK7 & AUX7 & MEMI7 & STK7 & CE7 & ZST7 & SAB7 & AB477 & SP167
              & SCH7 & ALN7 & CFGB7 & PRE7).
        pose proof NL7 as (_ & _ & _ & CH7 & SCR7 & _).
        pose proof SCR7 as (_ & _ & _ & _ & LA07 & q1 & q2 & q3 & q4 & B1' & B2' & B3' & B4' & k1 & k2 & k3 & ELA7 & SCC7 & K1 & K2 & K3).
        pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC7) as [SI7' SCC7r]. cbn [cells_size csize Nat.add] in SCC7r.
        pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC7r) as [SO7' _].
        replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO7' by lia. clear SCC7r.
        assert (IN1A7 : In (q1, B1', 8208) LA7) by (rewrite ELA7; apply in_or_app; right; repeat first [apply in_eq | apply in_cons]).
        assert (IN2A7 : In (q2, B2', 16400) LA7) by (rewrite ELA7; apply in_or_app; right; repeat first [apply in_eq | apply in_cons]).
        assert (IN1L7 : In (q1, B1', 8208) (ac_lb F ++ LA7 ++ LBL7)) by (apply in_or_app; right; apply in_or_app; left; exact IN1A7).
        assert (IN2L7 : In (q2, B2', 16400) (ac_lb F ++ LA7 ++ LBL7)) by (apply in_or_app; right; apply in_or_app; left; exact IN2A7).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP7 IN1L7) as (X11 & X12 & X13 & X14 & X15). cbn in X11, X12, X13, X14, X15.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP7 IN2L7) as (X21 & X22 & X23 & X24 & X25). cbn in X21, X22, X23, X24, X25.
        assert (EB1 : B1' = A1).
        { pose proof (rw_cells_C8_lit_eq2 _ _ _ _ SI7' SIN7 ltac:(clear - X11 X14 AH; lia) ltac:(clear - Y1 Y4 AH; lia)) as EQA1. clear - EQA1. lia. }
        assert (EB2 : B2' = A2).
        { pose proof (rw_cells_C8_lit_eq2 _ _ _ _ SO7' SOUT7 ltac:(clear - X21 X24 AH; lia) ltac:(clear - Z1 Z4 AH; lia)) as EQA2. clear - EQA2. lia. }
        subst B1' B2'.
        destruct (zc_minvcS.scr_apartS st (ac_lb F) LA7 LBL7 LA07 m7 _ _ _ _ HP7 ELA7) as [SEP12 _].
        cbn [blk_addr blk_size fst snd] in SEP12.
         
        assert (SRC7 : bytes_at psegsS m7 (A1 + 16) (to_bytes inb)).
        { eapply bytes_at_transport; [eapply bytes_at_transport; [eapply bytes_at_transport; [exact INB4| exact MU5|]| exact MU6|]| exact MU7|];
            rewrite PA_fr_lib.to_bytes_length; cbn; clear - ILEN Y1 Y4 AL ALO CE AH; unfold zlength in ILEN;
            unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia. }
        pose proof (zc_minvcS.zc_pad0S m7 _ _ LA7 q1 A1 CH7 IN1A7) as PAD7.
         
        set (dl := Z.of_N (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT d3))) in *.
        assert (DLV : dl = u16v mod 16385) by exact OCV.
        assert (DLR : 0 <= dl <= 16384) by (rewrite DLV; pose proof (Z.mod_pos_bound u16v 16385 ltac:(lia)); lia).
        assert (KD : (Z.to_nat dl <= Z.to_nat 16384)%nat) by (clear - DLR; lia).
        assert (ESUM : sum_nat [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] = 16384%nat).
        { cbn [sum_nat]. transitivity (Z.to_nat 16384); [clear - KD; lia| exact zc_minvcS.n16384S]. }
        pose proof (rw_cells_split_CB psegsS m7 (A2 + 16) [] 16384 k2 [] [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] K2 ESUM) as DSTs.
        cbn [mk_CB_cells app] in DSTs.
        pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) DSTs) as [DSTlo _]. clear DSTs.
        assert (DL7 : rw_cells psegsS m7 (SPD + 112) [C8 (Z_to_bv 64 dl)]).
        { rewrite DLV. eapply rw_cells_transport; [exact DL6| exact MU7| exact WM7|]. cbn. unfold SPD, S_V_OFF, S_DS_FRAME in *. lia. }
        assert (SL7 : rw_cells psegsS m7 (SPD + 64) [C8 (Z_to_bv 64 (zlength inb))]).
        { eapply rw_cells_transport; [exact SL6| exact MU7| exact WM7|]. cbn. unfold SPD, S_V_OFF, S_DS_FRAME in *. lia. }
        pose proof K34 as (K3P & K3C & K3F & K3H & K3T & K3A & K3B & K3S & K3N & K3OB & K3OW & K3DG & K3TE).
        assert (ALNd : d_alloc_n d5 = d_alloc_n d) by (rewrite E5N, KbN, K3N; reflexivity).
         
        eapply implMD_bind.
        { eapply ((zc_libDPS.zc_uncompress2 zc_libDPS_proof.zc_libDPS_closed) d5 st (ac_lb F ++ LA7 ++ LBL7) m7
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc (ac_lo F) (ac_ab F)
                    (A2 + 16) (SPD + 112) (A1 + 16) (SPD + 64) dl inb (firstn (Z.to_nat dl) k2) (Z_to_bv 64 (DslZlibS.zt_errno (d_t d5))));
            rewrite ?unsigned_lit by (clear - AL ALO CE AAB AB47; unfold SPD, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia);
            first [ exact HP7 | exact AEF7 | exact ERR7 | reflexivity | exact BRK7 | exact AUX7 | exact MEMI7 | exact STK7 | exact CE7
                  | exact ZST7 | exact SAB7 | exact AB477 | exact SP167 | exact FC | exact SCH7 | exact (proj1 ALN7) | exact CFGB7
                  | exact SRC7 | exact IBY | exact DSTlo | exact DL7 | exact SL7 | exact PRE7 | exact PAD7 | idtac ].
          all: try (unfold zc_libDPS.ZC_TICKS; rewrite ALNd; clear - RM2; unfold ARM_TICKS_MAX in RM2; lia).
          all: try (unfold rclient_range; right; right; exists (q1, A1, 8208); split; [exact IN1L7|];
                    cbn [blk_addr blk_size fst snd]; clear - ILEN; unfold zlength in *; lia).
          all: try (unfold rclient_range; right; right; exists (q2, A2, 16400); split; [exact IN2L7|];
                    cbn [blk_addr blk_size fst snd]; clear - DLR; lia).
          all: try (unfold rclient_range; left; clear - AL ALO CE AAB AB47 A16 AH; unfold SPD, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia).
          all: try (clear - ILEN DLR Y1 Y4 Y5 Z1 Z4 Z5 SEP12 AL ALO CE AAB AB47 A16 AH; unfold zlength in *;
                    unfold SPD, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia).
          all: fail "zcall". }
        cbv beta. intros [[[rcv out] dlen'] slen'] d6 st6 ms6 PO. cbv beta iota in PO. unfold zc_libDPS.zc_postu in PO.
        destruct PO as (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & FR8 & fc8 & m8 & junk8 & -> & FC8
                        & HP8 & BRK8 & SO8 & ED8 & EDJ8 & ALB8 & AEF8 & MI8 & STK8 & ERR8 & AUX8 & OL8 & OB8 & DST8 & DLC8 & SLC8 & RP8
                        & RCR8 & DLEQ8 & DLR8 & SLR8).
        rewrite (ret_pc_even S2P_RET_UNC2) by (unfold S2P_RET_UNC2; cbn; lia).
        rewrite unsigned_lit in STK8, RP8 by (clear - AL ALO CE AAB AB47; unfold SPD, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia).
         
        pose proof (zc_minvcS.zc_closeS librep hp LR_FRAME_S LR_TSYS F d5 d6 st st6 m7 m8 c5 LA7 LBL7
                      (DslZlibS.zt_errno (d_t d6)) (d_alloc_n d6) dl (SPD + 112) (SPD + 64) (length out) (Z.to_nat (dl - zlength out))
                      (to_bytes out) junk8 LA07 q1 q2 q3 q4 A1 A2 B3' B4' (Z_to_bv 64 dlen') (Z_to_bv 64 slen')
                      AOK NL7 LR7 ELA7 DLR ltac:(unfold SPD; lia) ltac:(unfold SPD, S_DS_SAVES_OFF; lia) ltac:(right; unfold SPD, S_DS_SAVES_OFF; split; lia)
                      RP8 HP8 BRK8 SO8 ED8
                      ltac:(unfold zc_libDPS.ZC_TICKS in ALB8; rewrite ALNd in ALB8; pose proof (vw_alloc_n _ WF) as WA;
                            clear - ALB8 RM2 WA; unfold ARM_TICKS_MAX in RM2; lia)
                      AEF8 MI8 STK8 ERR8 AUX8 DST8 ltac:(clear - OL8 DLR; unfold zlength in *; lia) DLC8 SLC8
                      ltac:(destruct EDJ8 as [EJ|EJ]; rewrite EJ; [exact (ztr02 _ _ _ _ _ LR7) | unfold DslZlibS.ENOMEM; lia]))
          as [MC8 PR78].
         
        apply PA_fr_lib.implM_prefix'.
        eapply (ps2_s4u2 _ SPD slen' (Z_to_bv 64 rcv) m8 FR8 fc8);
          [ clear - AL CE ALO; unfold SPD, S_DS_FRAME, ARM_STACK_S in *; lia
          | clear - AAB AB47; unfold SPD, S_DS_FRAME, S_TR_FRAME in *; lia
          | exact SLR8 | exact MI8
          | exact (SLC8 ltac:(clear - AL ALO CE; unfold SPD, S_DS_FRAME, ARM_STACK_S in *; lia)) |].
        apply evt_done. rewrite <- KF5. cbn [Z.b2z].
         
        assert (PC5 : d_pc d5 <= d_fe d5) by (clear - MF45 PC4; pose proof (mf_pc _ _ _ MF45); pose proof (mf_fe _ _ _ MF45); lia).
        assert (ALB6 : d_alloc_n d5 <= d_alloc_n d6 <= d_alloc_n d5 + 5) by (clear - ALB8; unfold zc_libDPS.ZC_TICKS in ALB8; lia).
        assert (ALR6 : d_alloc_n d6 < 2^31) by (clear - ALB6 ALNd RM2; unfold ARM_TICKS_MAX in RM2; lia).
        assert (DI6 : dinv d6).
        { rewrite ED8. apply tick_dinv2; [apply dinv_sd_t2; exact DI5| cbn; clear - ALB6 ALR6; lia]. }
        assert (MF56 : mf 5 d5 d6) by (rewrite ED8; apply mf_zc2; [exact PC5| cbn; clear - ALB6; lia]).
        assert (OBd6 : d_out_bytes d6 = d_out_bytes d) by (rewrite ED8; cbn; rewrite E5OB, KbO, K3OB; reflexivity).
        assert (OB6 : d_out_bytes d6 + 239 * 2 < 2^63) by (rewrite OBd6; clear - RM3; unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; lia).
        assert (PC6 : d_pc d6 <= d_fe d6) by (rewrite ED8; cbn; exact PC5).
        assert (NR64 : 0 <= zlength inb < 2^64) by (pose proof (zlength_nonneg' inb) as NN; clear - ILEN NN; lia).
        assert (R01 : -2^31 <= 1 < 2^31) by lia.
         
        assert (PR04 : presS F (winArmS F) m m4) by (eapply presS_mono2; [| exact PR34]; intros a X; left; exact X).
        assert (PR45 : presS F (winArmS F) m4 m5).
        { eapply (presS_store2 F st (LA4 ++ LBL4) m4 m4 m5 (winArmS F) (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
            [exact HP4| exact AOK| unfold S_V_OFF, S_DS_FRAME; lia| exact MU5| exact WM5|].
          intros a Ha. left. unfold winVS. lia. }
        assert (PR56 : presS F (winArmS F) m5 m6).
        { eapply (presS_store2 F st (LA4 ++ LBL4) m4 m5 m6 (winArmS F) (SPD + 64) (SPD + 120)); [exact HP4| exact AOK| unfold SPD; lia| | exact WM6|].
          - eapply munch_weaken; [| exact MU6]. unfold sub_fp; cbn [outside]; clear; intros; lia.
          - intros a Ha. right. unfold winDS, S_DS_SAVES_OFF. subst SPD. lia. }
        assert (PR67 : presS F (winArmS F) m6 m7).
        { eapply (presS_store2 F st (LA4 ++ LBL4) m4 m6 m7 (winArmS F) (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 584));
            [exact HP4| exact AOK| unfold S_V_OFF, S_DS_FRAME; lia| | exact WM7|].
          - eapply munch_weaken; [| exact MU7]. unfold sub_fp; cbn [outside]; clear; intros; lia.
          - intros a Ha. left. unfold winVS. lia. }
        assert (PR08 : presS F (winArmS F) m m8).
        { eapply PA_fr_lib.presS_trans; [exact PR04|]. eapply PA_fr_lib.presS_trans; [exact PR45|].
          eapply PA_fr_lib.presS_trans; [exact PR56|]. eapply PA_fr_lib.presS_trans; [exact PR67| exact PR78]. }
        assert (MF06 : mf 5 d d6).
        { replace 5 with (0 + 5) by reflexivity. eapply mf_trans; [| exact MF56| lia| lia].
          replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [| exact MF45| lia| lia].
          replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact MF34| exact MF34b| lia| lia]. }
         
        assert (SOUT8 : rw_cells psegsS m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
        { eapply PSpPres.rpres_rw_cells; [exact RP8| exact SOUT7| |].
          - unfold rclient_range. right. left. unfold PDSL_STATICS, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. cbn. lia.
          - intros a Ha X. unfold zc_libDPS.zcX, PAEF_BLOCK, PDSL_STATICS in *. cbn in Ha.
            destruct X as [X|[X|[X|X]]]; clear - Ha X Z1 Z5 DLR AL ALO CE; unfold SPD, S_DS_FRAME, ARM_STACK_S in *; lia. }
        assert (OUTB8 : bytes_at psegsS m8 (A2 + 16) (to_bytes out)).
        { pose proof (rw_cells_bytes_at _ _ _ _ DST8) as X. cbn [cells_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cbytes] in X.
          apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [X _]. exact X. }
         
        eapply implMD_bind.
        { eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD d6 st6 m8 c5 ZF_uncompress_two (unc_line2 1 (zlength inb) slen' rcv)
                    [PA_i 1; PA_lu (zlength inb); PA_lu slen'; PA_i rcv] AddrPS.a_dsl_step_68 [] []);
            [ exact AOK | exact MC8
            | apply rw_cells_nil2; clear - AL ALO CE AAB AB47; unfold SPD, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia
            | cbn [cells_size]; unfold SPD, S_DS_FRAME in *; lia
            | unfold SPD, S_DS_FRAME; clear - A16; lia
            | unfold SPD; first [apply Z.le_refl | lia]
            | unfold S_VNOTE_DEPTH, ARM_STACK_S in *; clear - ALO; unfold SPD in *; lia
            | cbn [u64s map app concat]; apply bytes_at_nil; clear - AL ALO CE AAB AB47; unfold SPD, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia
            | vm_compute; reflexivity
            | cbn [Pf_iface.args_static Pf_iface.arg_static app]; split; [li2 R01|]; split; [llu2 NR64|]; split; [llu2 SLR8|];
              split; [li2 RCR8| exact I]
            | unfold unc_line2, nl; apply zline_uncompress; first [clear - NR64 R00 RCR8 ILEN; lia | lia]
            | vm_compute; reflexivity
            | apply unc_line2_len
            | apply unc_line2_bytes
            | unfold zlength; cbn [length Z.of_nat];
              first [clear - AL ALO CE AAB AB47 A16 AH; unfold SPD, S_V_OFF, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia
                    | unfold SPD, S_V_OFF, S_DS_FRAME; lia]
            | clear - OB6; lia
            | exact FC8 ]. }
        refine (tail2 F d d6 m m8 c c5 sv inb out _ rcv dl dlen' A2 _ s5 s6 s7 s8 s9 s10 s11
                  AOK A16 AAB AB47 AH AL ALO CE DI6 DLC8 DLEQ8 DLR DLR8 LSV MF06 OB6 OB8 OL8 OUTB8 PC6 PR08 RCR8 RM2 SOUT8 SVC V XK Z1 Z4 Z5 _).
        apply unc_line2_len.
    Optimize Proof.
  Qed.

   
  Theorem S_A02_proof : S_A02.S_A02_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof. exact (S_A02_of_core uncompress2_S). Qed.
End Arm2S.
