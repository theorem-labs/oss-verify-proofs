(*                          (api r2          UBSAN, pin                     , lps         ): PROOF of the fixed statement
   D17b/DU/Tr2/Seg/U_V_stmts.v V_check_stmt 1 (the VM check "digest", entry target_run+0x4f0 = P_V_DIGEST, exit P_JOIN
   target_run+0x29a4). Tree path D17b/DU/Tr2/Pf/U_V2_SUB0_proof.v.
   Route: 11-15 D17b/DP/Sp/P_fr_vchk.v V_digest_proof (l.85-172) with its walk P_tr_Vc.v tr_V1, same steps on the r2 UBSan code
   (dsl_vop_u64 = two out-of-line dsl_u32 calls, D17b/DU/Sp/U_u32.dsl_u32_spec, built):
     target_run+0x4f0  ld a0,520(sp) [V.pc] ; ld a1,536(sp) [V.frame_end] ; sub a1,a1,a0 ; li a0,7 ; bgeu a0,a1 -> +0x508
     target_run+0x504  j +0x1ed8
     target_run+0x508  a1 = "expect digest short FAIL\n" (auipc/add) ; j +0x1d08: a0 = V ; jal dsl_vnote (ra +0x1d10: j +0x1f3c)
     target_run+0x1ed8 ld s0,664(sp) [V.digest] ; a0 = V ; jal dsl_u32 ; mv s1,a0 ; a0 = V ; jal dsl_u32 ; sll a0,a0,32 ;
                       or s1,a0,s1 ; beq s1,s0 -> +0x2608 (a4 = "pass") else a4 = "FAIL" ; +0x2610 a1 = the want/got format ;
                       j +0x26cc: a0 = V ; a2 = s1 ; a3 = s0 ; jal dsl_vnote (ra +0x26dc: U_Vchk_lib.tr_Rwg)
   R4: r2 dsl.h l.1315-1322 (DSL_VOP_DIGEST) = the 11-15 model vop_checkD sub 1.
   Section hypotheses = the 11-15 proof's (P_fr_vchk.v:47-48) carried to r2, plus the R3 site its NOTE abbreviation names:
     AMP : arm_machP (DU Tr2/ArmStmtP; 11-15 P_fr_vchk.v:47), TW : towrite_stmt (P_fr_vchk.v:48),
     note_siteP_r2 : note_siteP_r2_stmt (sites/du/note_siteP_r2.v 2a5536ac; 11-15 P_fr_note.v:423, used at P_fr_vchk.v:53).
   Shared pieces: D17b/DU/Tr2/Pf/U_Vchk_lib (c996146c: chk_finish, tr_Rwg, readers, minv_machine ...),       's built DU
   Tr2/Sp/PA_fr_lib (minv_reframe),              's D17b/DU/Tr2/Pf/U_S06_VOP_wH (tr_F_stub). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2 note_siteP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U_S06_VOP_wH U_Vchk_lib U_Vchk_lib2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_V_stmts.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** ** the digest arm's format strings, pass/FAIL words and return points (r2 UBSan, by AddrU name) *)
Definition P_FMT_DIGEST_SHORT : Z := AddrU.a_target_run_15.   (** "expect digest short FAIL\n" *)
Definition P_FMT_DIGEST : Z := AddrU.a_target_run_74.         (** "expect digest want=%016llx got=%016llx %s\n" *)
Definition P_STR_PASS : Z := AddrU.a_target_run_73.           Definition P_STR_FAIL : Z := AddrU.a_target_run_60.
Definition pf_str (ok : bool) : Z := if ok then P_STR_PASS else P_STR_FAIL.
Definition P_R_SHORT : Z := (addr! (AddrU.f_target_run + 0x1d10)).   (** after the short line: j P_T_FAIL (U_S06_VOP_wH.tr_F_stub) *)

Local Ltac unf := unfold plregs, P_FNV_BASIS, P_JOIN, P_DSL_VNOTE, P_V_DIGEST, P_T_FAIL, P_R_SHORT, P_R_WG,
                         P_FMT_DIGEST_SHORT, P_FMT_DIGEST, P_STR_PASS, P_STR_FAIL, P_VH_OFF, P_VH_END in *.

(** ** "lo | hi << 32" as zstep leaves it (land_ones64: 11-15 P_tr_Vc.v:196,    ; lor_pow2: built DU/Sp/USpTac) *)
Lemma land_ones64 : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.
Lemma lor_shl32 : forall lo hi, 0 <= lo < 2^32 -> 0 <= hi < 2^32 ->
  Z.lor (Z.land (Z.shiftl (Z.land hi 18446744073709551615) 32) 18446744073709551615) (Z.land lo 18446744073709551615) = lo + 4294967296 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite !land_ones64. rewrite (Z.mod_small hi), (Z.mod_small lo) by lia.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by lia. rewrite (USpTac.lor_pow2 32 lo hi) by lia. lia.
Qed.

(** the two dsl_u32 reads of dsl_vop_u64 against U_Vchk_lib.u64_fun *)
Lemma u64_fun_val : forall v payload,
  fst (u64_fun (mv_frame_end v) payload (mv_pc v)) = u32_val v payload + 4294967296 * u32_val (set_pc v (u32_pc v payload)) payload
  /\ snd (u64_fun (mv_frame_end v) payload (mv_pc v)) = u32_pc (set_pc v (u32_pc v payload)) payload.
Proof.
  intros v payload. unfold u64_fun, u32_val, u32_pc. cbn [mv_frame_end mv_pc set_pc].
  destruct (u32_fun (mv_frame_end v) payload (mv_pc v)) as [lo p1]. cbn [fst snd].
  destruct (u32_fun (mv_frame_end v) payload p1) as [hi p2]. cbn [fst snd]. split; reflexivity.
Qed.

(** ** V_digest, target_run+0x4f0 (11-15 P_tr_Vc.v tr_V1): "if (avail < 8) short-line else { want = dsl_vop_u64(V); ok = want == digest;
    line(want, digest, ok) }" *)
Lemma tr_V1 : forall (Q : machine_state -> Prop) (SPF c cl lo : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= lo -> lo + 32 <= SPF -> SPF + P_TR_FRAME <= 2^64 -> mv_prog v + mv_prog_len v <= lo ->
  rd_ok SPF lo v payload m ->
  (* exit 1: fewer than 8 operand bytes *)
  (forall (y12 : word), mv_frame_end v - mv_pc v < 8 ->
     evt psegs Q (MS (plregs SPF c cl (Z_to_bv 64 P_R_SHORT) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + P_V_OFF)) (Z_to_bv 64 P_FMT_DIGEST_SHORT)
                          y12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs))) ->
  (* exit 2: at the want/got note with want = the u64 operand, got = digest *)
  (forall (m' : word -> option byte), 8 <= mv_frame_end v - mv_pc v ->
     let want := fst (u64_fun (mv_frame_end v) payload (mv_pc v)) in
     rd_ok SPF lo (set_pc v (snd (u64_fun (mv_frame_end v) payload (mv_pc v)))) payload m' ->
     munch (rdW SPF) m m' -> wmono psegs m m' ->
     evt psegs Q (MS (plregs SPF c cl (Z_to_bv 64 P_R_WG) x3 x4 x5 x6 x7 (Z_to_bv 64 (mv_digest v)) (Z_to_bv 64 want) (Z_to_bv 64 (SPF + P_V_OFF))
                          (Z_to_bv 64 P_FMT_DIGEST) (Z_to_bv 64 want) (Z_to_bv 64 (mv_digest v)) (Z_to_bv 64 (pf_str (want =? mv_digest v)))
                          x15 x16 x17 x18 x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_DIGEST) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros LO0 LO SPB PLO (V & WF & MI & PB & PRE & ST) K1 K2. unf. unfold P_V_OFF, P_TR_FRAME, rdW in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_digest v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof PRE as (_ & _ & _ & _ & PL & LE & FE & _).
  vat_open V.
  (* ld pc ; ld fe ; sub avail ; li 7 ; bgeu 7,avail -> short *)
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 8) as [LT|GE].
  { br_t Br. clear Br. (* auipc ; add a1 fmt ; j ; add a0 ; jal *) zstep. zstep. zstep. zstep. zstep. apply (K1 _ LT). }
  br_f Br. clear Br.
  (* j ; ld s0 digest ; add a0 ; jal u32 *)
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V0 : VAT psegs mx (SPF + 504) v) by (vat_close; exact V) end. clear V.
  eapply evt_cut; [eapply (dsl_u32_spec SPF (SPF + 504) v payload lo); [exact V0| exact PB| exact MI| exact PRE| exact ST| lia| lia| lia]|].
  cbv beta. intros ms1 (z1 & y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & ST1).
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x1ee4))) by (cbn; lia).
  pose proof (u32_bounds (mv_frame_end v) payload (mv_pc v) ltac:(lia)) as [WR1 WP1].
  pose proof (u32_pre_next _ _ _ PRE) as PRE1.
  (* mv s1,a0 ; add a0 ; jal u32 *)
  zstep. zstep. zstep.
  eapply evt_cut; [eapply (dsl_u32_spec SPF (SPF + 504) (set_pc v (u32_pc v payload)) payload lo); [exact V1| exact PB1| exact MI1| exact PRE1| exact ST1| lia| lia| cbn; lia]|].
  cbv beta. intros ms2 (z2 & y11' & y12' & y13' & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2).
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x1ef0))) by (cbn; lia).
  (* sll a0,a0,32 ; or s1,a0,s1: s1 = lo + 2^32 * hi = want *)
  zstep. zstep.
  pose proof (u32_bounds (mv_frame_end v) payload (u32_pc v payload) ltac:(unfold u32_pc; lia)) as [WR2 WP2].
  assert (RLO : 0 <= u32_val v payload < 2^32) by (unfold u32_val; exact WR1).
  assert (RHI : 0 <= u32_val (set_pc v (u32_pc v payload)) payload < 2^32) by exact WR2.
  rewrite (lor_shl32 _ _ RLO RHI).
  destruct (u64_fun_val v payload) as [EW EP]. rewrite <- EW.
  pose proof (u64_bounds (mv_frame_end v) payload (mv_pc v) ltac:(lia)) as [WR WP].
  pose proof (u32_pre_next _ _ _ PRE1) as PRE2.
  assert (RD2 : rd_ok SPF lo (set_pc v (snd (u64_fun (mv_frame_end v) payload (mv_pc v)))) payload m2).
  { rewrite EP. split; [exact V2|]. split; [exact (proj1 PRE2)|]. split; [exact MI2|]. split; [exact PB2|]. split; [exact PRE2| exact ST2]. }
  assert (MU : munch [(SPF + 504 + 16, SPF + 504 + 24); (SPF - 32, SPF)] m m2) by (eapply munch_trans; [exact MU1| exact MU2]).
  assert (WM : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
  specialize (K2 m2 GE). cbv zeta in K2. specialize (K2 RD2 MU WM).
  (* beq s1,s0 -> +0x2608 (a4 = "pass") ; else a4 = "FAIL", j +0x2610 ; a1 = fmt ; j +0x26cc ; a0 = V ; a2 = s1 ; a3 = s0 ; jal dsl_vnote *)
  zstep.
  destruct (Z.eqb_spec (fst (u64_fun (mv_frame_end v) payload (mv_pc v))) (mv_digest v)) as [E|NE].
  - br_t Br. clear Br.
    unfold pf_str in K2.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    exact K2.
  - br_f Br. clear Br.
    unfold pf_str in K2.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    exact K2.
Qed.

(* ===================================================================== *)
(** ** sub 1: digest (11-15 P_fr_vchk.v:85 V_digest_proof) *)
(* ===================================================================== *)
Section VDigest.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** 11-15 P_fr_vchk.v:47, carried to r2 (D17b/DU/Tr2/ArmStmtP.arm_machP) *)
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  (** 11-15 P_fr_vchk.v:48 (D17b/DU/Pf/F_printf_iface.towrite_stmt) *)
  Hypothesis TW : towrite_stmt.
  (** the R3 site of the 11-15 NOTE abbreviation (P_fr_vchk.v:53 = P_fr_note.v:423 note_siteP):                                  *)
  Hypothesis note_siteP_r2 : note_siteP_r2_stmt.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation LRF := (lr_frame _ _ _ _ _ _ _ AMP).
  #[local] Abbreviation LRV := (lr_vm _ _ _ _ _ _ _ AMP).
  #[local] Abbreviation NOTE := (note_siteP_r2 librep hp LRF LRV TW (dtD_limits TGT) eq_refl eq_refl).

  Lemma V_digest_proof : V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp 1.
  Proof.
    unfold V_check_stmt. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x21 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (l0_rd hp F K d st m c LA LBL SP DC V REL WF CH HP PAY MEMI ST) as RD.
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM). pose proof ATOP_lo as AL.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_digest _ WF) as RDG. pose proof (vw_out_bytes _ WF) as ROB.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    (* the model up to the midpoint, then the shared tail (U_Vchk_lib.chk_finish) *)
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => chk_mid librep hp F s sv m r st' ms' /\ dconst K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (chk_finish librep hp LRF LRV F K s sv m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd]. unfold DSL_VOP_DIGEST. cbn [Z.eqb Pos.eqb].
    apply implM_prefix. change (P_V_ENTRY 1) with P_V_DIGEST.
    unfold lregsP, wz.
    eapply (tr_V1 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ac_lo F) c (to_bytes (d_prog d)) m FR fc);
      [lia| lia| unfold P_TR_FRAME; lia| rewrite E1, E2; unfold zlength in *; lia| exact RD| |].
    - (* fewer than 8 bytes: the short FAIL line, ret false *)
      intros y12' LT. rewrite E5, E3 in LT.
      replace (8 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_digest_short _ [] P_FMT_DIGEST_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC | note_side line_expect_digest_short .. | exact OB | exact FRM ]. }
      unfold P_R_SHORT. close_mid (addr! (AddrU.f_target_run + 0x1d10)) ED3.
      eapply tr_F_stub. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      rewrite ED3, vnote_d_n_fail. lia.
    - (* want = dsl_vop_u64; the want/got line; ret (want =? digest) *)
      intros m' GE. cbv zeta. intros RD' MU' WM'. rewrite E5, E3 in GE, RD' |- *.
      replace (8 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      set (uf := u64_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)) in *.
      pose proof (u64_bounds (d_fe d) (to_bytes (d_prog d)) (d_pc d) ltac:(lia)) as [WR WP]. fold uf in WR, WP.
      set (d2 := sd_pc d (snd uf)).
      eapply (implMD_bind_eval _ _ d (fst uf) d2 st).
      { rewrite dsl_u64_eval, (u64D_fun d (vw_prog _ WF)) by lia. subst uf d2. reflexivity. }
      apply implM_getD.
      destruct RD' as (V' & WFC' & MI' & PB' & PRE' & ST').
      destruct (minv_advance librep hp LRF LRV F K d st m m' s sv c LA LBL errv (snd uf) (rdW (ac_sp F)) SP SPR DC V REL WF BANDA CH SC HP LR ALLOCINJ SO PAY CFG
                  IB1 IB2 IB3 ERR UP UR MEMI ST AUX ltac:(lia) V' MU' WM'
                  ltac:(unfold wbelow, rdW, P_V_OFF; repeat constructor; cbn; lia) ltac:(unfold rdW, P_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      fold d2 in MINV2, DC2, WF2.
      assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (subst d2; dvcbn; lia).
      assert (DG2 : d_digest d2 = mv_digest c) by (subst d2; dvcbn; symmetry; exact E24).
      rewrite DG2.
      set (ok := fst uf =? mv_digest c).
      pose proof (hex16_length (fst uf)) as LN1. pose proof (hex16_length (mv_digest c)) as LN2.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      rewrite <- E24 in RDG.
      eapply implMD_bind.
      { eapply (NOTE F K d2 st m' s sv FMT_expect_digest _ [PA_lu (fst uf); PA_lu (mv_digest c); PA_s (pass_fail ok)] P_FMT_DIGEST []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia;
            split; [lia| split; [lia| split; [unfold pf_str; destruct ok; vm_compute; reflexivity| exact I]]]
          | unfold pass_fail; apply line_expect_digest; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app, LN1, LN2, LPF; cbn [length DslBytes.s]; lia
          | unfold pass_fail; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_hex16| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      unfold P_R_WG. close_mid (addr! (AddrU.f_target_run + 0x26dc)) ED3.
      eapply (tr_Rwg _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (fst uf) (mv_digest c)); [lia| lia|]. fold ok. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presP_trans; [exact PR2| eassumption]|].
      rewrite ED3, vnote_d_n_fail. subst d2. dvcbn. lia.
  Qed.
End VDigest.
