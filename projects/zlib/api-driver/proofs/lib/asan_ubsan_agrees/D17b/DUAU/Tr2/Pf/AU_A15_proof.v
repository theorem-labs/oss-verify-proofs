(*                        (              owner2;         R3,    ,     ,    ,     ): the PROOF of the AU row AU_A15 = ARM 15
   (inf_reset) on the r2 ASAN+UBSAN pin, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A15_proof.
   Theorem reset_AU15 : ArmStmtA.arm_stmtA .. 15 at the free librep / hp (AU_A25_top.end_A's shape), then AU_A15_proof :
   Seg.AU_A15.AU_A15_stmt at the AU instance by ArmBudA.arm_stmtAxB_of0. Machine: Pf.AU_A15_walk (the 11-15 Both arm-15
   pieces carried to r2, dsl_u8 by the placed Sites.dsl_u8_specA_r2_proof); callees by their AU sites (want_inf ED.3 form,
   inflateReset(2)_siteA_r2 ED.2, hset_siteA_r2, note_siteA_r2); the hn word s1 + 504 by Sp/A_hnslotA (         ) and
   Pf.AU_A15_hn; the join by Pf.AU_A15_exit.exit_hnA over acct_tailK_r2_proof.tail_clamp (+0x35e4).
   The four paths: no stream (want_inf NULL: rc 2); which 0 (inflateReset; the note; rc_okZ); which 1 with rc <> Z_OK
   (base, mode, inflateReset2; the note); which 1 with Z_OK (the same, then dsl_hset files n := nwb + 64; the note).
   Section hypotheses at the AU instance (Section ArmAU15I; the 11-15 Both DUA/Sp/A_resetA.v route carried to r2 as
               directed: AU arm-level sites in place of 11-15's IR / IR2 / REFILE_S / REFILE_F / HSET pairs):
     Z15 : zstepD 15 = Op15_r2.op_inf_reset_r2 (amallocD RESV) afreeD psa_so set_so_psa (11-15 Z15, R4);
     RL : LibRepA.rep_lawsA at the instance (RA-2 form, as AU_A25; gives LR_FRAMEc / LR_VM / LR_HP_SOME by LibRepAP's
       LIB_LAWS_A_ok and the two lemmas lr_hni_A / lr_swa_A below);
     LAWS : Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA (11-15 GS_FRAME / ACI_FILE / ACI_BUF);
     WISITE : Sites.want_inf_siteA_r2.want_inf_siteA_r2_stmt3 (ED.3 2c37b5b8; 11-15 WSITE);
     IRSITE / IR2SITE : Sites.inflateReset(2)_siteA_r2 ED.2 (7a3c56e8 / 4c0233dc; 11-15 IR + REFILE_F, IR2 + REFILE_F);
     HSSITE : Sites.hset_siteA_r2 (         ; 11-15 the inlined dsl_hset / A_hsetFW.dsl_hset_specA);
     NSITE : Sites.note_siteA_r2 (11-15 NOTE);
     BK15 / BKK15 : ArmBudA.bud_keepA / blk_keepA at 15 (   ).
   dsl_u8 by the placed Sites.dsl_u8_specA_r2_proof; the accounting tail by the placed acct_tailK_r2_proof.tail_clamp.
   Symbol + offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateSync.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem SysStep MState Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen ZHooksD DslRunD DslZlibD DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA A_hsiteS A_hsiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA ArmReadA ShadowKitA AFpZoneA A_hnslotA A_cstrWA A_ksiteS ArmKit25A ArmKitM2A ASpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmTopKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2 dsl_u8_specA_r2_proof want_inf_siteA_r2 note_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require inflateReset_siteA_r2 inflateReset2_siteA_r2 hset_siteA_r2 deflate_push_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require acct_tailK_r2 acct_tailK_r2_proof AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Op15_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A15_walk AU_A15_lib AU_A15_hn AU_A15_exit.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP.   (* RA-1 ed.2: the AU instance *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A15.   (* the row statement, RA-1 ed.2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST of the vocabulary *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Module W15 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A15_walk.
Module L15 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A15_lib.
Module H15 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A15_hn.
Module E15 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A15_exit.
Module WI3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.   (* ED.3 2c37b5b8: stmt3 / wiA_postA3 *)
Module TK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.
Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.
Module HN := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.

Lemma AU15_ENTRY_arm : W15.AU15_ENTRY = A_ARM_ENTRY 15.
Proof. vm_compute. reflexivity. Qed.
(** the note's three register arguments (which %u, wb %d, rc %d) as the site's args_staticA wants them *)
Lemma args_reset_staticA : forall (w : N) b r (x5 x6 x7 : word),
  Z.of_N w < 2^32 -> -2^31 <= b < 2^31 -> -2^31 <= r < 2^31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA
    ([wz (Z.of_N w); wz b; wz r; x5; x6; x7] ++ [])
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_u (Z.of_N w);
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i b;
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i r].
Proof.
  intros w b r x5 x6 x7 W B R.
  cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA].
  rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  split; [split; [lia| rewrite (Z.mod_small (Z.of_N w)) by lia; apply Z.mod_small; lia]|].
  split; [split; [lia| clear - B; Z.div_mod_to_equations; lia]|].
  split; [split; [lia| clear - R; Z.div_mod_to_equations; lia]| exact I].
Qed.

(** the window bits the walk computes from hn's low byte *)
Lemma wb_of_lowA : forall n, 0 <= n -> DslZlib.WB_OF n = n mod 256 - 64.
Proof. intros n H. unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

(** the accounting rc of the r2 op (rc_okZ) is the walk's snez of the 64-bit rc word *)
Lemma rc_ok_snezA : forall r, -2^31 <= r < 2^31 -> rc_okZ r = (if r mod 2^64 =? 0 then 0 else 1).
Proof.
  intros r R. unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR.
  destruct (Z.eqb_spec r 0) as [->|NE]; [reflexivity|].
  destruct (Z.eqb_spec (r mod 2^64) 0) as [E|E]; [exfalso; clear - R NE E; Z.div_mod_to_equations; lia| reflexivity].
Qed.

Section ArmAU15P.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  Hypothesis Z15 : zstepD 15%N = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op15_r2.op_inf_reset_r2 (amallocD RESV) afreeD psa_so set_so_psa.
  (** the librep laws (A_minvA's LR_FRAME / LR_VM texts; the instance's ll_frameA / ll_vmA) *)
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  (** two more librep facts the Reset2 path's dsl_hset needs (the instance proves both from LibRepA.librepAx) *)
  Hypothesis LR_HNI : forall m (d : DS) ps LA LBL slot z st n n', librep m d ps LA LBL -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n |} ->
    librep m (sd_h d (set_nthN slot (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n' |})) ps LA LBL.
  Hypothesis LR_SWA : forall m (d : DS) ps LA LBL i j, librep m d ps LA LBL -> (i < 16)%N -> (j < 16)%N -> i <> j ->
    h_kind (nthN i (d_h d) h_empty) <> 0 -> h_kind (nthN j (d_h d) h_empty) <> 0 -> nthN i ps 0 <> nthN j ps 0.
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.   (* the instance's ll_hp_someA *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (** the callee sites *)
  Hypothesis WISITE : WI3.want_inf_siteA_r2_stmt3 RESV librep hp AI glob_shzA.
  Hypothesis IRSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateReset_siteA_r2.inflateReset_siteA_r2_stmt librep hp AI glob_shzA RESV.
  Hypothesis IR2SITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateReset2_siteA_r2.inflateReset2_siteA_r2_stmt librep hp AI glob_shzA RESV.
  Hypothesis HSSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2.hset_siteA_r2_stmt librep hp AI glob_shzA.
  Hypothesis NSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt librep hp AI glob_shzA.

  (** the arm's last stretch, shared by its three stream paths: from `jal dsl_note` (+0x3424 .. +0x3430) with the note's
      arguments which (%u), wb (%d), rc (%d) in a2 / a3 / a4 and rc in s6, through +0x3430 (snez s4,s6 ; ld s5,368(s1) ;
      mv s6,s9) and the clamp tail +0x35e4, to the join; the model's note and ret (rc_okZ rc), then the accounting *)
  Lemma note_tailA : forall (F : actxA) RNG (d : DS) (m : mem) (s0 : word)
      RNG2 (d5 : DS) st2 (m4 : mem) c5 (w : N) (wbv rcv k : Z) (wv : word)
      (x5 x6 x7 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 : word) (FR4 : bvmap 5 word) (fc4 : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
    ac_s1 F + 536 <= 2^47 -> fpA F RNG -> pslotsA F m -> pscratchA F m -> arm_roomA d ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG2 ->
    MemInvAc librep hp AI glob_shzA F RNG2 d5 st2 m4 c5 ->
    presFA AI F (H15.winHnA F) m m4 -> H15.bkeepA m m4 (shadow_of (ac_s1 F + 504)) ->
    rw_cells psegs m4 (ac_s1 F + 504) [C8 wv] ->
    A_ksiteS.mfA k d d5 -> 0 <= k <= 63 -> dinv d5 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc4 ->
    Z.of_N w < 2^32 -> -2^31 <= wbv < 2^31 -> -2^31 <= rcv < 2^31 ->
    ImplA.implMDA RNG2
      (bindD (DslZlibD.znote psa_so set_so_psa (L15.reset_line_r2A w wbv rcv)) (fun _ => ret (rc_okZ rcv)) d5) st2
      (fun r s' RNG' ms' => ImplA.implMDA RNG' (DslRunD.accountD (Z.of_N 15) (fst r) (snd r)) s'
          (fun r0 s'0 RNG'0 ms'2 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'0
                                    /\ arm_postA librep hp AI glob_shzA F 15 d m (wz (ac_gp F)) (wz RATP_A) s0 r0 s'0 RNG'0 ms'2) ms')
      (MS (mkR (wz W15.AU15_RET_NOTE) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) (wz (V_A F))
               (wz W15.AU15_FMT) (wz (Z.of_N w)) (wz wbv) (wz rcv) x15 x16 x17 x18 x19 x20 x21 (wz rcv)
               (wz (shadow_of (ac_fr F))) (wz 1) (wz (Z.of_N 15)) (wz (V_A F)) (wz (V_A F + 576)) x28 x29 x30 x31)
          FR4 (wz AddrAU.f_dsl_note) fc4 None m4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG d m s0 RNG2 d5 st2 m4 c5 w wbv rcv k wv x5 x6 x7 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 FR4 fc4
           AOK S1SP SLT SLT47 FP PSL PSC ROOM NOK NLE NSK FPK2 MC4 PRw04 KS04 HW4 MF05 KR DI5 FRM4 WHR WBR RCR.
    pose proof (actx_okA_site F AOK) as AS.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV0 & VIM & VAB
                       & SMF0 & SMF2 & ATR).
    pose proof (@ATOP_lo rc) as AL. unfold ARM_STACK_A in ALS.
    destruct ROOM as [RM PLP].
    apply A_hsiteA.implMDA_bindD_cps.
    pose proof (AFpZoneA.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNG2 RNG2 d5 st2 m4 c5 AS MC4 FPK2 FP) as FP2'.
    eapply ImplAKit.implMDA_mono.
    { eapply (NSITE F RNG2 d5 st2 m4 c5 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_reset_which
                (L15.reset_line_r2A w wbv rcv)
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_u (Z.of_N w);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i wbv;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i rcv]
                W15.AU15_FMT (ac_sp F) []).
      - exact AS.
      - exact FP2'.
      - exact MC4.
      - exact SMF0.
      - exact SMF3.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A, ARM_STACK_A. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength. cbn [List.length Z.of_nat]. lia.
      - clear - A32. Z.div_mod_to_equations. lia.
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil. lia.
      - exact L15.fmt_static_inf_resetA.
      - apply (args_reset_staticA w wbv rcv); [exact WHR| exact WBR| exact RCR].
      - apply L15.line_inf_resetA; [exact WHR| exact WBR| exact RCR].
      - apply L15.fp_calls_inf_resetA.
      - apply L15.reset_line_lenR.
      - apply L15.reset_line_bytesR.
      - pose proof (A_ksiteS.mfa_out_bytes _ _ _ MF05). destruct RM as (_ & _ & RMo).
        unfold ARM_OUT_MAX, ARM_NOTES_MAX in RMo. nia.
      - exact FRM4. }
    cbv beta. intros [[] d6] st3 RNG3 ms5 [FPK3 PO5].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA in PO5.
    destruct PO5 as (r0 & r1 & r2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & r3 & r4 & r5 & r6 & FR5 & fc5 & m5
                     & -> & FRM5 & Ed6 & MC5 & PR45 & MU5 & WM5 & KP5).
    cbn [snd] in Ed6, MC5. subst d6.
    set (ln := L15.reset_line_r2A w wbv rcv) in *.
    set (d6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true ln d5) in *.
    apply A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
    rewrite (rc_ok_snezA rcv RCR).
    set (rcz := if rcv mod 2^64 =? 0 then 0 else 1) in *.
    assert (RZ : 0 <= rcz <= 1) by (unfold rcz; destruct (rcv mod 2^64 =? 0); lia).
    pose proof (L15.reset_line_lenR w wbv rcv) as LL. fold ln in LL.
    assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (A_ksiteS.mfa_pc _ _ _ MF05); pose proof (A_ksiteS.mfa_fe _ _ _ MF05); lia).
    assert (MF56 : A_ksiteS.mfA 1 d5 d6) by (apply L15.vnote_dA_mf; [lia| exact PC5]).
    assert (MF06 : A_ksiteS.mfA (k + 1) d d6) by (eapply L15.mfA_trans15; [lia| lia| exact MF05| exact MF56]).
    assert (DI6 : dinv d6).
    { apply L15.vnote_dA_dinv; [lia| | exact DI5].
      pose proof (A_ksiteS.mfa_out_bytes _ _ _ MF05). destruct RM as (_ & _ & RMo). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RMo. nia. }
    assert (PLP6 : 0 < Z.of_nat (length (d_prog d6))) by (rewrite (A_ksiteS.mfa_prog _ _ _ MF06); unfold zlength in PLP; exact PLP).
    assert (FPK03 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG3)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK2| exact FPK3]).
    pose proof (AFpZoneA.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNG3 RNG3 d6 st3 m5 _ AS MC5 FPK03 FP) as FP3.
    pose proof FP3 as (FSTK3 & _).
    assert (PRw05 : presFA AI F (H15.winHnA F) m m5).
    { eapply (ASpPres.presFA_trans AI); [exact PRw04|].
      eapply (ASpPres.presFA_weaken AI F _ (H15.winHnA F) m4 m5 PR45). intros x X. left. exact X. }
    assert (KS05 : H15.bkeepA m m5 (shadow_of (ac_s1 F + 504)))
      by (eapply H15.bkeepA_trans; [exact KS04| exact (H15.hnsh_presF AI F m4 m5 AOK S1SP SLT47 PR45)]).
    assert (HW5 : rw_cells psegs m5 (ac_s1 F + 504) [C8 wv]) by (exact (H15.hn_cell_presF AI F m4 m5 _ AOK S1SP SLT47 PR45 HW4)).
    pose proof (H15.pslotsA_presF15 AI F m m5 AOK S1SP SLT47 PRw05 PSL) as PSL5.
    destruct (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG3 d6 st3 m5 _) MC5) as (LA5 & LBL5 & errv5 & MO5).
    pose proof MO5 as (V5 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI5 & _).
    pose proof (ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG3 d6 st3 m5 _ AS MC5 PLP6) as (WFC6 & _).
    replace (wz rcv) with (wz (rcv mod 2^64))
      by (apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); rewrite Z.mod_mod by lia; reflexivity).
    eapply (W15.au15_post _ RNG3 (ac_s1 F) (rcv mod 2^64) (wz (ac_fr F + 160)) m5 FR5 fc5);
      [pose proof (Z.mod_pos_bound rcv (2^64)); lia| exact (H15.slot368A F m5 PSL5)| exact MI5| lia| lia
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK3| lia| lia]|].
    fold rcz.
    replace (wz W15.AU15_TAIL) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP)
      by (apply bv_eq; vm_compute; reflexivity).
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_clamp _ F RNG3 _ FR5 fc5 WFC6 m5 (Z.of_N 15) rcz);
      [lia| lia| | exact V5| exact MI5| ].
    - split; [exact AOK|]. split; [exact S1SP|]. split; [exact SLT|]. split; [exact FP3| exact PSL5].
    - replace (Z.min rcz 2) with rcz by lia.
      eapply (E15.exit_hnA librep hp AI glob_shzA LR_FRAMEc LR_VM LAWS 15%N F RNG RNG3 d d6 st3 m m5 _ rcz);
        [ exact AOK | exact S1SP | exact SLT47 | exact FRM5 | lia | exact NOK | exact NLE | exact NSK | exact FPK03 | exact MC5
        | exact PSL5
        | exact (H15.pscratchA_hnA AI F m m5 wv AOK S1SP SLT47 PRw05 HW5 KS05 PSC)
        | exact (ASpPres.presFA_weaken AI F (H15.winHnA F) (winArmA F) m m5 PRw05 (H15.winHnA_arm F))
        | exact DI6
        | exact (L15.mfA_arm_frame15 (k + 1) d d6 ltac:(lia) MF06) ].
  Qed.

  Theorem reset_AU15 : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA 15%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK S1SP SLT FP [c MC] PSL PSC DI ROOM RV NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof (actx_okA_site F AOK) as AS.
    pose proof LAWS as [_ _ GSF _ _ _ _ _ _ _ _ _ _].
    destruct (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV0 & VIM & VAB
                       & SMF0 & SMF2 & ATR).
    pose proof (@ATOP_lo rc) as AL.
    assert (TOP47 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) <= 2^47)
      by (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & X & _); exact X).
    assert (SLT47 : ac_s1 F + 536 <= 2^47) by lia.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK S1SP) as VS.
    unfold ARM_STACK_A in ALS.
    destruct ROOM as [RM PLP].
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    (* ---- the accounting after the op; the op = op_inf_reset_r2; want_inf first ---- *)
    apply A_hsiteA.implMDA_bindD_cps.
    change (DslRunD.dtD_step (DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 15%N d) with (zstepD 15%N d).
    rewrite Z15. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op15_r2.op_inf_reset_r2.
    apply A_hsiteA.implMDA_bindD_cps.
    (* ==== the machine: +0x1210 sd zero,504(s1) ; add a1,s1,504 ; mv a0,s10 ; jal want_inf ==== *)
    apply A_zallocA.implMDA_prefix.
    unfold arm_regsA. rewrite <- AU15_ENTRY_arm.
    pose proof PSC as (_ & _ & _ & (j4 & P4) & _ & _ & _ & _ & _ & _ & _ & _ & Z4 & W4).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_split_CB psegs m (ac_s1 F + AF.A_SCR4) [] 32 j4 [] [8%nat; 24%nat] P4 eq_refl) as SP4.
    cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.mk_CB_cells] in SP4.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_T0.rw_cells_app_inv m (ac_s1 F + AF.A_SCR4)
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (firstn 8 j4)]
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 (firstn 24 (skipn 8 j4))] SP4) as (HC0 & _).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.rw_cells_CB8_C8A in HC0.
    eapply (W15.au15_entry _ RNG (ac_s1 F) (V_A F) _ m FR fc);
      [exact HC0| exact MI| lia| lia| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
    intros m1 HC1 MI1 MU1 WM1.
    replace (ac_s1 F + 512) with (ac_s1 F + 504 + 8) in MU1 by lia.
    set (hn := ac_s1 F + 504) in *.
    assert (MC1 : MemInvAc librep hp AI glob_shzA F RNG d s m1 c)
      by (apply (HN.minvc_hnA librep hp AI glob_shzA LR_FRAMEc GSF F RNG d s m m1 c hn AS MC MU1 WM1 MI1); unfold hn; lia).
    destruct (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG d s m1 c) MC1) as (LA1 & LBL1 & errv1 & MO1).
    pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ01 & SW1 & _).
    (* hn's zero shadow at m1: pscratchA's SCR4 shadow at m, the store misses the shadow band *)
    assert (HSZ1 : shz0 psegs m1 hn 8).
    { assert (HSZ : shz0 psegs m hn 8).
      { eapply (ShadowKitA.shz0_sub psegs m (ac_s1 F + AF.A_SCR4) 32 hn 8); [unfold AF.A_SCR4; lia| unfold hn, AF.A_SCR4; lia| lia
                                                                     | unfold hn, AF.A_SCR4; lia| unfold AF.A_SCR4; lia| exact Z4]. }
      unfold shz0, u8ro in *. eapply Frame.bytes_at_transport; [exact HSZ| exact MU1|].
      rewrite repeat_length. cbn [disjoint_from]. split; [| exact I].
      rewrite A_minvA.nshz_val by (unfold hn; lia). rewrite A_minvA.shadow_of_div. unfold SHB, hn.
      clear - ALO ALS AL S1SP SLT47. Z.div_mod_to_equations. lia. }
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    (* ==== want_inf(V, hn) (the ED.3 site) ==== *)
    eapply ImplAKit.implMDA_mono.
    { eapply (WISITE F RNG d s m1 c LA1 LBL1 errv1 hn).
      - exact AS.
      - exact FP.
      - exact MO1.
      - exact DI.
      - exact SMF0.
      - exact SMF3.
      - apply atraces_inA; [exact ATR| left; reflexivity].
      - exact PLP.
      - exact RM.
      - exact RV.
      - exact S1SP.
      - unfold StackA.stk_shz0 in *.
        eapply (ShadowKitA.shz0_sub _ _ (ac_sp F - 131072) 131072); [| | | | | exact SZ01];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.WI_STACK_A, KILL_STACK_A in *; lia.
      - unfold ShadowWrA.stk_shw in *.
        eapply (ShadowKitA.shw_sub _ _ (ac_sp F - 131072) 131072); [| | | | | exact SW1];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.WI_STACK_A, KILL_STACK_A in *; lia.
      - right. split; [reflexivity|]. split; [exists (wz 0); exact HC1|]. split; [exact HSZ1|]. unfold hn. split; lia.
      - unfold W15.AU15_RET_WI. vm_compute. reflexivity.
      - exact FRM. }
    cbv beta. intros [w d1] st1 RNG1 ms1 [FPK1 PO1].
    unfold WI3.wiA_postA3 in PO1. cbv beta iota in PO1.
    destruct PO1 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR1 & fc1 & m2 & c1 & pv
                     & -> & FRM1 & MC2 & PR12 & DI1 & MF1 & BW1 & HNC2 & HNSH2 & WRES).
    cbn [fst snd]. cbv beta.
    assert (PVR : 0 <= pv < 2^64) by (destruct w as [[[[? ?] ?] ?]|]; [destruct WRES as (X & _); lia| lia]).
    (* ---- the frame facts so far: presFA over winHnA, hn's shadow byte, from m ---- *)
    pose proof (HN.presFA_hnA AI F RNG s LA LBL m m m1 hn AS HP MU1 WM1 ltac:(unfold hn; lia) ltac:(unfold hn; lia)) as PR01.
    assert (PRw02 : presFA AI F (H15.winHnA F) m m2).
    { eapply (ASpPres.presFA_trans AI).
      - eapply (ASpPres.presFA_weaken AI F _ (H15.winHnA F) m m1 PR01). intros x X. apply (H15.hnwin_hnA F hn x); [reflexivity| exact X].
      - eapply (ASpPres.presFA_weaken AI F _ (H15.winHnA F) m1 m2 PR12). intros x X. apply (H15.hnwin_hnA F hn x); [reflexivity| exact X]. }
    assert (KS02 : H15.bkeepA m m2 (shadow_of hn)).
    { eapply H15.bkeepA_trans; [eapply (H15.bkeepA_storeA m m1 hn MU1 WM1); unfold hn; lia|].
      exact (HNSH2 ltac:(unfold hn; lia)). }
    (* ==== which <- dsl_choice 2: the byte by dsl_u8 (+0x1220 mv s3,a0 ; mv a0,s10 ; jal dsl_u8) ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG1 (DslPrimD.dsl_choice 2) (A_hsiteA.choiceDA 2)); [intros st0; apply A_hsiteA.dsl_choice_runA|].
    apply A_zallocA.implMDA_prefix.
    pose proof (AFpZoneA.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNG1 RNG1 d1 st1 m2 c1 AS MC2 FPK1 FP) as FP1.
    pose proof FP1 as (FSTK1 & _).
    assert (PLP1 : 0 < Z.of_nat (length (d_prog d1))) by (rewrite (A_ksiteS.mfa_prog _ _ _ MF1); unfold zlength in PLP; exact PLP).
    pose proof (TK.entry_sitesA librep hp AI glob_shzA F RNG1 d1 st1 m2 c1 AOK FP1 MC2 PLP1) as ES2. cbv zeta in ES2.
    destruct ES2 as (V2 & PB2 & MI2 & PRE2 & FOK2 & ST2 & LS2 & AT2 & VL2 & PL2 & PL2' & SHB2 & SZV2 & SZP2 & RV2 & RP2 & VIM2
                     & FS2 & FI2 & FV2 & FVS2 & FP2 & FPS2).
    eapply (W15.au15_wback OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof
              _ RNG1 (ac_sp F) (V_A F) (ac_lo F) pv c1 (to_bytes (d_prog d1)) m2 FR1 fc1);
      [ exact PVR | exact V2 | exact PB2 | exact MI2 | exact PRE2 | exact ST2 | lia | exact AT2 | right; lia | exact PL2
      | exact PL2' | exact SHB2 | exact SZV2 | exact SZP2 | exact RV2 | exact RP2 | exact VIM2 | exact FS2 | exact FI2 | exact FV2
      | exact FVS2 | exact FP2 | exact FPS2 | ].
    intros m3 y1 y11 y12 y13 y14 y15 V3 PB3 MI3 ST3 SHB3 SZV3 SZP3 MU3 WM3.
    pose proof (E15.u8_closeA librep hp AI glob_shzA LR_FRAMEc LR_VM LAWS F RNG1 d1 st1 m2 m3 c1 MC2 AOK V3 MI3 ST3 MU3 WM3)
      as (UB3 & MC3 & PR23).
    pose proof (U_u8.u8_val_range c1 (to_bytes (d_prog d1))) as BR3. rewrite <- UB3 in BR3.
    pose proof (ArmKit25A.u8D_prstep d1) as PS3.
    assert (PC1 : d_pc d1 <= d_fe d1) by (pose proof (A_ksiteS.mfa_pc _ _ _ MF1); pose proof (A_ksiteS.mfa_fe _ _ _ MF1); lia).
    pose proof (ArmKit25A.prstep_dinv _ _ PS3 PC1 DI1) as DI3.
    pose proof (H15.mf_mfA _ _ _ (ArmKit25A.prstep_mf _ _ PS3 PC1)) as MF13.
    set (c3 := set_pc c1 (U_u8.u8_pc c1)) in *.
    assert (PRw03 : presFA AI F (H15.winHnA F) m m3).
    { eapply (ASpPres.presFA_trans AI); [exact PRw02|].
      eapply (ASpPres.presFA_weaken AI F _ (H15.winHnA F) m2 m3 PR23). intros x X. left. exact X. }
    assert (KS03 : H15.bkeepA m m3 (shadow_of hn))
      by (eapply H15.bkeepA_trans; [exact KS02| exact (H15.hnsh_presF AI F m2 m3 AOK S1SP SLT47 PR23)]).
    assert (HC3 : forall w', rw_cells psegs m2 hn [C8 w'] -> rw_cells psegs m3 hn [C8 w']).
    { intros w' HW. eapply Frame.rw_cells_transport; [exact HW| exact MU3| exact WM3|].
      change (Z.of_nat (cells_size [C8 w'])) with 8. cbn [disjoint_from]. unfold hn, A_V_SIZE in *. repeat split; lia. }
    unfold A_hsiteA.choiceDA. destruct (A_hsiteS.u8DA d1) as [b d3] eqn:EU3.
    cbn [fst snd] in UB3, MC3, BR3, DI3, MF13.
    cbn [fst snd N.eqb]. rewrite <- UB3.
    assert (PLP3 : 0 < Z.of_nat (length (d_prog d3))) by (rewrite (A_ksiteS.mfa_prog _ _ _ MF13); exact PLP1).
    assert (MF03 : A_ksiteS.mfA (1 + 0) d d3) by (eapply L15.mfA_trans15; [lia| lia| exact MF1| exact MF13]).
    destruct w as [[[[slot hnv] z] ist]|].
    2: { (* ===== NULL: no stream; ret DSL_SKIP; +0x122c bnez s3 falls to `li s4,2` and the clamp tail ===== *)
      subst pv.
      destruct (HNC2 ltac:(unfold hn; lia)) as (w' & HW2 & _).
      pose proof (bv_unsigned_in_range 64 w') as WR'. change (bv_modulus 64) with (2^64) in WR'.
      eapply (W15.au15_pick _ RNG1 (ac_s1 F) 0 (bv_unsigned w') b m3 FR1 fc1);
        [lia| exact WR'| lia| rewrite Z_to_bv_bv_unsigned; exact (HC3 _ HW2)| exact MI3| lia| lia
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| lia| lia]
        | | intros X; exfalso; apply X; reflexivity| intros X; exfalso; apply X; reflexivity].
      intros _.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. apply A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
      change DSL_SKIP with 2.
      replace (wz W15.AU15_TAIL) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP)
        by (apply bv_eq; vm_compute; reflexivity).
      pose proof (ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG1 d3 st1 m3 c3 AS MC3 PLP3) as (WFC3 & _).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_clamp _ F RNG1 c3 FR1 fc1 WFC3 m3 (Z.of_N 15) 2);
        [lia| lia| | exact V3| exact MI3| ].
      - split; [exact AOK|]. split; [exact S1SP|]. split; [exact SLT|]. split; [exact FP1|].
        exact (H15.pslotsA_presF15 AI F m m3 AOK S1SP SLT47 PRw03 PSL).
      - change (Z.min 2 2) with 2.
        eapply (E15.exit_hnA librep hp AI glob_shzA LR_FRAMEc LR_VM LAWS 15%N F RNG RNG1 d d3 st1 m m3 c3 2);
          [ exact AOK | exact S1SP | exact SLT47 | exact FRM1 | lia | exact NOK | exact NLE | exact NSK | exact FPK1 | exact MC3
          | exact (H15.pslotsA_presF15 AI F m m3 AOK S1SP SLT47 PRw03 PSL)
          | exact (H15.pscratchA_hnA AI F m m3 w' AOK S1SP SLT47 PRw03 (HC3 _ HW2) KS03 PSC)
          | exact (ASpPres.presFA_weaken AI F (H15.winHnA F) (winArmA F) m m3 PRw03 (H15.winHnA_arm F))
          | exact DI3
          | exact (L15.mfA_arm_frame15 (1 + 0) d d3 ltac:(lia) MF03) ]. }
    (* ===== a stream: slot [slot] holds (z, ist) with n = hnv; the hn cell holds hnv ===== *)
    destruct WRES as (PVP & SLT' & HNR & NTH1 & PWS1).
    destruct (HNC2 ltac:(unfold hn; lia)) as (w' & HW2 & ->).
    pose proof (HC3 _ HW2) as HW3.
    assert (EH3 : d_h d3 = d_h d1).
    { unfold A_hsiteS.u8DA in EU3. destruct (d_fe d1 <=? d_pc d1); inversion EU3; reflexivity. }
    assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
      by (rewrite EH3; exact NTH1).
    assert (PWS3 : nthN slot (pws c3) 0 = pv) by exact PWS1.
    pose proof (L15.choice_zR b 2 ltac:(lia) ltac:(lia)) as CZ. cbn [Z.of_N] in CZ.
    eapply (W15.au15_pick _ RNG1 (ac_s1 F) pv hnv b m3 FR1 fc1);
      [lia| lia| lia| exact HW3| exact MI3| lia| lia
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| lia| lia]
      | intros PZ; lia| | ].
    - (* ===== which 0: inflateReset (+0x1248 .. jal inflateReset), the note, the clamp tail ===== *)
      intros _ W0.
      assert (WN : (Z.to_N b mod 2 =? 0)%N = true) by (apply N.eqb_eq; apply N2Z.inj; rewrite CZ, W0; reflexivity).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta iota zeta. rewrite WN. cbv iota.
      apply A_hsiteA.implMDA_bindD_cps. apply A_hsiteA.implMDA_bindD_cps.
      rewrite <- PWS3.
      eapply ImplAKit.implMDA_mono.
      { eapply (IRSITE F RNG1 d3 st1 m3 c3 slot hnv z ist).
        - exact AOK.
        - exact S1SP.
        - exact FP1.
        - exact MC3.
        - exact DI3.
        - pose proof (A_ksiteS.mfa_pc _ _ _ MF03). pose proof (A_ksiteS.mfa_fe _ _ _ MF03). lia.
        - pose proof (A_ksiteS.mfa_alloc_n _ _ _ MF03). destruct RM as (_ & RMa & _). unfold ARM_TICKS_MAX in RMa. lia.
        - exact RV.
        - exact SLT'.
        - exact NTH3.
        - unfold W15.AU15_RET_R0. vm_compute. reflexivity.
        - exact FRM1. }
      cbv beta. intros [[[ist' z'] rcv] d4] st2 RNG2 ms4 [FPK2 PO4]. cbn [fst snd] in PO4.
      destruct PO4 as (u0 & u1 & u2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & u3 & u4 & u5 & u6 & FR4 & fc4 & m4
                       & -> & FRM4 & RCR & DI4 & MF34 & MC4 & PR34).
      cbn [fst snd]. cbv beta iota.
      apply A_hsiteA.implMDA_retD'. cbv beta iota. cbn [fst snd].
      (* +0x1254 mv s6,a0 ; j +0x3414 ; the note's arguments ; jal dsl_note *)
      eapply (W15.au15_r0back _ RNG2 (V_A F) (wz rcv) m4 FR4 fc4).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta.
      set (d5 := sd_h d4 (set_nthN slot (d_h d4) {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |})) in *.
      assert (EWB : DslZlib.WB_OF hnv = hnv mod 256 - 64) by (apply wb_of_lowA; lia).
      rewrite <- CZ, <- EWB.
      eapply (note_tailA F RNG d m s0 RNG2 d5 st2 m4 c3 (Z.to_N b mod 2) (DslZlib.WB_OF hnv) rcv (1 + 0 + 2 + 0) (wz hnv));
        [ exact AOK | exact S1SP | exact SLT | exact SLT47 | exact FP | exact PSL | exact PSC | exact (conj RM PLP)
        | exact NOK | exact NLE | exact NSK
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK1| exact FPK2]
        | exact MC4
        | eapply (ASpPres.presFA_trans AI); [exact PRw03|];
          eapply (ASpPres.presFA_weaken AI F _ (H15.winHnA F) m3 m4 PR34); intros x X; left; exact X
        | eapply H15.bkeepA_trans; [exact KS03| exact (H15.hnsh_presF AI F m3 m4 AOK S1SP SLT47 PR34)]
        | exact (H15.hn_cell_presF AI F m3 m4 _ AOK S1SP SLT47 PR34 HW3)
        | eapply L15.mfA_trans15; [lia| lia| eapply L15.mfA_trans15; [lia| lia| exact MF03| exact MF34]|];
          apply L15.mfA_sd_h15; pose proof (A_ksiteS.mfa_pc _ _ _ MF34); pose proof (A_ksiteS.mfa_fe _ _ _ MF34); lia
        | lia
        | apply ArmKitM2A.hstore_dinv; [exact DI4| reflexivity| unfold K_INF; lia| lia]
        | exact FRM4
        | rewrite CZ; pose proof (Z.mod_pos_bound b 2); lia
        | rewrite EWB; pose proof (Z.mod_pos_bound hnv 256); lia
        | exact RCR ].
    - (* ===== which 1: the Reset2 path: base, mode, inflateReset2, on Z_OK dsl_hset, the note, the clamp tail ===== *)
      intros _ W1.
      assert (WN : (Z.to_N b mod 2 =? 0)%N = false).
      { apply N.eqb_neq. intros X. apply (f_equal Z.of_N) in X. rewrite CZ in X. cbn in X. lia. }
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta iota zeta. rewrite WN. cbv iota.
      apply A_hsiteA.implMDA_bindD_cps.
      (* ---- bs <- dsl_choice 8: +0x2664 mv a0,s10 ; jal dsl_u8 ; and s5,a0,7 ---- *)
      apply (A_hsiteA.implMDA_run_bind RNG1 (DslPrimD.dsl_choice 8) (A_hsiteA.choiceDA 8)); [intros st0; apply A_hsiteA.dsl_choice_runA|].
      apply A_zallocA.implMDA_prefix.
      pose proof (TK.entry_sitesA librep hp AI glob_shzA F RNG1 d3 st1 m3 c3 AOK FP1 MC3 PLP3) as ES3. cbv zeta in ES3.
      destruct ES3 as (V3' & PB3' & MI3' & PRE3 & FOK3 & ST3' & LS3 & AT3 & VL3 & PL3 & PL3' & SHB3' & SZV3' & SZP3' & RV3 & RP3 & VIM3
                       & FS3 & FI3 & FV3 & FVS3 & FP3' & FPS3).
      eapply (W15.au15_r2a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof
                _ RNG1 (ac_sp F) (V_A F) (ac_lo F) c3 (to_bytes (d_prog d3)) m3 FR1 fc1);
        [ exact V3' | exact PB3' | exact MI3' | exact PRE3 | exact ST3' | lia | exact AT3 | right; lia | exact PL3
        | exact PL3' | exact SHB3' | exact SZV3' | exact SZP3' | exact RV3 | exact RP3 | exact VIM3 | exact FS3 | exact FI3 | exact FV3
        | exact FVS3 | exact FP3' | exact FPS3 | ].
      intros m4 z1 z11 z12 z13 z14 z15 V4 PB4 MI4 ST4 SHB4 SZV4 SZP4 MU4 WM4.
      pose proof (E15.u8_closeA librep hp AI glob_shzA LR_FRAMEc LR_VM LAWS F RNG1 d3 st1 m3 m4 c3 MC3 AOK V4 MI4 ST4 MU4 WM4)
        as (UB4 & MC4 & PR34).
      pose proof (U_u8.u8_val_range c3 (to_bytes (d_prog d3))) as BR4. rewrite <- UB4 in BR4.
      pose proof (ArmKit25A.u8D_prstep d3) as PS4.
      assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (A_ksiteS.mfa_pc _ _ _ MF03); pose proof (A_ksiteS.mfa_fe _ _ _ MF03); lia).
      pose proof (ArmKit25A.prstep_dinv _ _ PS4 PC3 DI3) as DI4.
      pose proof (H15.mf_mfA _ _ _ (ArmKit25A.prstep_mf _ _ PS4 PC3)) as MF34.
      set (c4 := set_pc c3 (U_u8.u8_pc c3)) in *.
      assert (PRw04 : presFA AI F (H15.winHnA F) m m4).
      { eapply (ASpPres.presFA_trans AI); [exact PRw03|].
        eapply (ASpPres.presFA_weaken AI F _ (H15.winHnA F) m3 m4 PR34). intros x X. left. exact X. }
      assert (KS04 : H15.bkeepA m m4 (shadow_of hn))
        by (eapply H15.bkeepA_trans; [exact KS03| exact (H15.hnsh_presF AI F m3 m4 AOK S1SP SLT47 PR34)]).
      assert (HW4 : rw_cells psegs m4 hn [C8 (wz hnv)]) by (exact (H15.hn_cell_presF AI F m3 m4 _ AOK S1SP SLT47 PR34 HW3)).
      unfold A_hsiteA.choiceDA. destruct (A_hsiteS.u8DA d3) as [b4 d4] eqn:EU4.
      cbn [fst snd] in UB4, MC4, BR4, DI4, MF34. cbn [fst snd N.eqb]. rewrite <- UB4.
      assert (EH4 : d_h d4 = d_h d3) by (unfold A_hsiteS.u8DA in EU4; destruct (d_fe d3 <=? d_pc d3); inversion EU4; reflexivity).
      assert (PLP4 : 0 < Z.of_nat (length (d_prog d4))) by (rewrite (A_ksiteS.mfa_prog _ _ _ MF34); exact PLP3).
      assert (MF04 : A_ksiteS.mfA (1 + 0 + 0) d d4) by (eapply L15.mfA_trans15; [lia| lia| exact MF03| exact MF34]).
      pose proof (L15.choice_zR b4 8 ltac:(lia) ltac:(lia)) as CZ4. cbn [Z.of_N] in CZ4.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      (* ---- md <- dsl_choice 5: +0x2670 mv a0,s10 ; jal dsl_u8 ; the byte mod 5 ---- *)
      apply (A_hsiteA.implMDA_run_bind RNG1 (DslPrimD.dsl_choice 5) (A_hsiteA.choiceDA 5)); [intros st0; apply A_hsiteA.dsl_choice_runA|].
      apply A_zallocA.implMDA_prefix.
      pose proof (TK.entry_sitesA librep hp AI glob_shzA F RNG1 d4 st1 m4 c4 AOK FP1 MC4 PLP4) as ES4. cbv zeta in ES4.
      destruct ES4 as (V4' & PB4' & MI4' & PRE4 & FOK4 & ST4' & LS4 & AT4 & VL4 & PL4 & PL4' & SHB4' & SZV4' & SZP4' & RV4 & RP4 & VIM4
                       & FS4 & FI4 & FV4 & FVS4 & FP4' & FPS4).
      eapply (W15.au15_r2b OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof
                _ RNG1 (ac_sp F) (V_A F) (ac_lo F) (b4 mod 8) c4 (to_bytes (d_prog d4)) m4 FR1 fc1);
        [ exact V4' | exact PB4' | exact MI4' | exact PRE4 | exact ST4' | lia | exact AT4 | right; lia | exact PL4
        | exact PL4' | exact SHB4' | exact SZV4' | exact SZP4' | exact RV4 | exact RP4 | exact VIM4 | exact FS4 | exact FI4 | exact FV4
        | exact FVS4 | exact FP4' | exact FPS4 | ].
      intros m5 v1 v11 v12 v13 v14 v15 V5 PB5 MI5 ST5 SHB5 SZV5 SZP5 MU5 WM5.
      pose proof (E15.u8_closeA librep hp AI glob_shzA LR_FRAMEc LR_VM LAWS F RNG1 d4 st1 m4 m5 c4 MC4 AOK V5 MI5 ST5 MU5 WM5)
        as (UB5 & MC5 & PR45).
      pose proof (U_u8.u8_val_range c4 (to_bytes (d_prog d4))) as BR5. rewrite <- UB5 in BR5.
      pose proof (ArmKit25A.u8D_prstep d4) as PS5.
      assert (PC4 : d_pc d4 <= d_fe d4) by (pose proof (A_ksiteS.mfa_pc _ _ _ MF04); pose proof (A_ksiteS.mfa_fe _ _ _ MF04); lia).
      pose proof (ArmKit25A.prstep_dinv _ _ PS5 PC4 DI4) as DI5.
      pose proof (H15.mf_mfA _ _ _ (ArmKit25A.prstep_mf _ _ PS5 PC4)) as MF45.
      set (c5 := set_pc c4 (U_u8.u8_pc c4)) in *.
      assert (PRw05 : presFA AI F (H15.winHnA F) m m5).
      { eapply (ASpPres.presFA_trans AI); [exact PRw04|].
        eapply (ASpPres.presFA_weaken AI F _ (H15.winHnA F) m4 m5 PR45). intros x X. left. exact X. }
      assert (KS05 : H15.bkeepA m m5 (shadow_of hn))
        by (eapply H15.bkeepA_trans; [exact KS04| exact (H15.hnsh_presF AI F m4 m5 AOK S1SP SLT47 PR45)]).
      assert (HW5 : rw_cells psegs m5 hn [C8 (wz hnv)]) by (exact (H15.hn_cell_presF AI F m4 m5 _ AOK S1SP SLT47 PR45 HW4)).
      unfold A_hsiteA.choiceDA. destruct (A_hsiteS.u8DA d4) as [b5 d5] eqn:EU5.
      cbn [fst snd] in UB5, MC5, BR5, DI5, MF45. cbn [fst snd N.eqb]. rewrite <- UB5.
      assert (EH5 : d_h d5 = d_h d4) by (unfold A_hsiteS.u8DA in EU5; destruct (d_fe d4 <=? d_pc d4); inversion EU5; reflexivity).
      assert (MF05 : A_ksiteS.mfA (1 + 0 + 0 + 0) d d5) by (eapply L15.mfA_trans15; [lia| lia| exact MF04| exact MF45]).
      pose proof (L15.choice_zR b5 5 ltac:(lia) ltac:(lia)) as CZ5. cbn [Z.of_N] in CZ5.
      set (nwb := W15.r2_wbA (b4 mod 8) (b5 mod 5)).
      assert (ENWB : ZArmsGen.iwb_of (8 + Z.of_N (Z.to_N b4 mod 8)) (Z.to_N b5 mod 5) = nwb).
      { unfold nwb, W15.r2_wbA. rewrite CZ4. rewrite <- CZ5, N2Z.id. reflexivity. }
      assert (NWR : -15 <= nwb <= 47).
      { pose proof (Z.mod_pos_bound b4 8 ltac:(lia)). unfold nwb, W15.r2_wbA, ZArmsGen.iwb_of.
        destruct (Z.to_N (b5 mod 5) =? 0)%N; [lia|]. destruct (Z.to_N (b5 mod 5) =? 1)%N; [lia|].
        destruct (Z.to_N (b5 mod 5) =? 2)%N; [lia|]. destruct (Z.to_N (b5 mod 5) =? 3)%N; lia. }
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta zeta. rewrite ENWB.
      (* ---- x <- inflateReset2(s, nwb): +0x2698 the mode switch, +0x33e0 jal inflateReset2 ---- *)
      apply A_hsiteA.implMDA_bindD_cps.
      apply A_zallocA.implMDA_prefix.
      eapply (W15.au15_r2c _ RNG1 pv (b4 mod 8) (b5 mod 5) m5 FR1 fc1);
        [pose proof (Z.mod_pos_bound b4 8); lia| pose proof (Z.mod_pos_bound b5 5); lia|].
      fold nwb.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      assert (PWS5 : nthN slot (pws c5) 0 = pv) by exact PWS1.
      assert (NTH5 : nthN slot (d_h d5) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
        by (rewrite EH5, EH4; exact NTH3).
      rewrite <- PWS5.
      eapply ImplAKit.implMDA_mono.
      { eapply (IR2SITE F RNG1 d5 st1 m5 c5 slot hnv z ist nwb).
        - exact AOK.
        - exact S1SP.
        - exact FP1.
        - exact MC5.
        - exact DI5.
        - pose proof (A_ksiteS.mfa_pc _ _ _ MF05). pose proof (A_ksiteS.mfa_fe _ _ _ MF05). lia.
        - pose proof (A_ksiteS.mfa_alloc_n _ _ _ MF05). destruct RM as (_ & RMa & _). unfold ARM_TICKS_MAX in RMa. lia.
        - exact RV.
        - lia.
        - exact SLT'.
        - exact NTH5.
        - unfold W15.AU15_RET_R2. vm_compute. reflexivity.
        - exact FRM1. }
      cbv beta. intros [[[ist' z'] rcv] d6] st2 RNG2 ms6 [FPK2 PO6]. cbn [fst snd] in PO6.
      destruct PO6 as (u0 & u1 & u2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & u3 & u4 & u5 & u6 & FR6 & fc6 & m6
                       & -> & FRM6 & RCR & DI6 & MF56 & MC6 & PR56).
      cbn [fst snd]. cbv beta iota.
      assert (MF06 : A_ksiteS.mfA (1 + 0 + 0 + 0 + 2) d d6) by (eapply L15.mfA_trans15; [lia| lia| exact MF05| exact MF56]).
      assert (PRw06 : presFA AI F (H15.winHnA F) m m6).
      { eapply (ASpPres.presFA_trans AI); [exact PRw05|].
        eapply (ASpPres.presFA_weaken AI F _ (H15.winHnA F) m5 m6 PR56). intros x X. left. exact X. }
      assert (KS06 : H15.bkeepA m m6 (shadow_of hn))
        by (eapply H15.bkeepA_trans; [exact KS05| exact (H15.hnsh_presF AI F m5 m6 AOK S1SP SLT47 PR56)]).
      assert (HW6 : rw_cells psegs m6 hn [C8 (wz hnv)]) by (exact (H15.hn_cell_presF AI F m5 m6 _ AOK S1SP SLT47 PR56 HW5)).
      replace (wz rcv) with (wz (rcv mod 2^64))
        by (apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); rewrite Z.mod_mod by lia; reflexivity).
      destruct (Z.eqb_spec rcv Z_OK) as [R0|R0].
      + (* ---- rc = Z_OK: ret (st', z', 0, nwb, nwb + 64); +0x33ec .. jal dsl_hset(V, K_INF, s, s, nwb + 64) ---- *)
        assert (R00 : rcv = 0) by exact R0. subst rcv.
        replace (0 =? Z_OK) with true by reflexivity. cbv iota.
        apply A_hsiteA.implMDA_retD'. cbv beta iota. cbn [fst snd].
        rewrite PWS5.
        eapply (W15.au15_r2back _ RNG2 (0 mod 2^64) nwb (V_A F) (wz pv) m6 FR6 fc6);
          [ pose proof (Z.mod_pos_bound 0 (2^64) ltac:(lia)); lia | intros NZ; exfalso; apply NZ; reflexivity | intros _ ].
        set (d6r := sd_h d6 (set_nthN slot (d_h d6) {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |})) in *.
        set (eN := {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := nwb + 64 |}).
        assert (FPK02 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG2)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK1| exact FPK2]).
        pose proof (AFpZoneA.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNG2 RNG2 d6r st2 m6 c5 AS MC6 FPK02 FP) as FP2'.
        destruct (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG2 d6r st2 m6 c5) MC6) as (LA6 & LBL6 & errv6 & MO6).
        pose proof MO6 as (_ & _ & WF6 & _ & _ & _ & LR6 & _).
        assert (NTH6 : nthN slot (d_h d6r) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |}).
        { pose proof (vw_h_len _ WF6) as HL6. unfold d6r in HL6 |- *. cbn [d_h sd_h] in HL6 |- *.
          rewrite KitFacts.length_set_nthN in HL6. apply A_hsiteA.nthN_set_nthN_sameA. lia. }
        assert (MCR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflate_push_siteA_r2.MemInvAcR librep hp AI glob_shzA
                        (sd_h d6r (set_nthN slot (d_h d6r) eN)) F RNG2 d6r st2 m6 c5).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflate_push_siteA_r2.MemInvAcR.
          apply (proj2 (MemInvAc_iff (fun m0 _ ps LA0 LBL0 => librep m0 (sd_h d6r (set_nthN slot (d_h d6r) eN)) ps LA0 LBL0)
                          hp AI glob_shzA F RNG2 d6r st2 m6 c5)).
          exists LA6, LBL6, errv6. unfold MemInvAo in MO6 |- *.
          destruct MO6 as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8).
          refine (conj X1 (conj X2 (conj X3 (conj X4 (conj X5 (conj X6 (conj _ X8))))))).
          cbv beta. eapply LR_HNI; [exact X7| exact SLT'| exact NTH6]. }
        assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d6r) h_empty) = h_kind eN -> nthN j (pws c5) 0 <> pv).
        { intros j Hj Hk. rewrite <- PWS5.
          apply (LR_SWA m6 d6r (pws c5) LA6 LBL6 j slot LR6); [lia| exact SLT'| lia| rewrite Hk; unfold eN, K_INF; cbn; lia|].
          rewrite NTH6. cbn. unfold K_INF. lia. }
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
        { eapply (HSSITE F RNG2 d6r st2 m6 c5 slot eN pv).
          - exact AS.
          - exact FP2'.
          - exact MCR.
          - exact SLT'.
          - exact PWS5.
          - rewrite NTH6. reflexivity.
          - exact FIRST.
          - exact (LR_HP_SOME _ pv PVP).
          - lia.
          - unfold eN. cbn. lia.
          - unfold eN, K_INF. cbn. lia.
          - unfold W15.AU15_RET_HS. vm_compute. reflexivity.
          - exact FRM6. }
        intros ms7 PO7. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2.hset_postA_r2 in PO7. cbv zeta in PO7.
        destruct PO7 as (g1 & g5 & g6 & g7 & g10 & g11 & g15 & g16 & g17 & g28 & g29 & m7 & -> & MC7 & PWS7 & PR67).
        (* +0x340c li s6,0 ; mv s4,s5 ; the note's arguments ; jal dsl_note *)
        eapply W15.au15_hsback. apply W15.au15_note.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta.
        assert (ED7 : sd_h d6r (set_nthN slot (d_h d6r) eN)
                      = sd_h d6 (set_nthN slot (d_h d6) {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := nwb + DslZlib.WB_BIAS |})).
        { unfold d6r, eN, DslZlib.WB_BIAS. cbn [d_h sd_h]. rewrite A_hsiteA.set_nthN_twiceA. destruct d6; reflexivity. }
        rewrite <- ED7.
        set (d7 := sd_h d6r (set_nthN slot (d_h d6r) eN)) in *.
        rewrite <- CZ.
        eapply (note_tailA F RNG d m s0 RNG2 d7 st2 m7 _ (Z.to_N b mod 2) nwb 0 (1 + 0 + 0 + 0 + 2 + 0) (wz hnv));
          [ exact AOK | exact S1SP | exact SLT | exact SLT47 | exact FP | exact PSL | exact PSC | exact (conj RM PLP)
          | exact NOK | exact NLE | exact NSK
          | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK1| exact FPK2]
          | exact MC7
          | eapply (ASpPres.presFA_trans AI); [exact PRw06|];
            eapply (ASpPres.presFA_weaken AI F _ (H15.winHnA F) m6 m7 PR67); intros x X; left; exact X
          | eapply H15.bkeepA_trans; [exact KS06| exact (H15.hnsh_presF AI F m6 m7 AOK S1SP SLT47 PR67)]
          | exact (H15.hn_cell_presF AI F m6 m7 _ AOK S1SP SLT47 PR67 HW6)
          | rewrite ED7; eapply L15.mfA_trans15; [lia| lia| exact MF06|];
            apply L15.mfA_sd_h15; pose proof (A_ksiteS.mfa_pc _ _ _ MF06); pose proof (A_ksiteS.mfa_fe _ _ _ MF06); lia
          | lia
          | rewrite ED7; apply ArmKitM2A.hstore_dinv; [exact DI6| reflexivity| unfold K_INF; lia| unfold DslZlib.WB_BIAS; lia]
          | exact FRM6
          | rewrite CZ; pose proof (Z.mod_pos_bound b 2); lia
          | lia
          | lia ].
      + (* ---- rc <> Z_OK: ret (st', z', rc, wb, hn); +0x33ec bnez a0 -> the note ---- *)
        replace (rcv =? Z_OK) with false by (symmetry; apply Z.eqb_neq; exact R0). cbv iota.
        apply A_hsiteA.implMDA_retD'. cbv beta iota. cbn [fst snd].
        rewrite PWS5.
        eapply (W15.au15_r2back _ RNG2 (rcv mod 2^64) nwb (V_A F) (wz pv) m6 FR6 fc6);
          [ pose proof (Z.mod_pos_bound rcv (2^64)); lia
          | intros NZ
          | intros Z0; exfalso; apply R0; unfold Z_OK; clear - RCR Z0; Z.div_mod_to_equations; lia ].
        apply W15.au15_note.
        replace (wz (rcv mod 2^64)) with (wz rcv)
          by (apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); rewrite Z.mod_mod by lia; reflexivity).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta.
        set (d7 := sd_h d6 (set_nthN slot (d_h d6) {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |})) in *.
        assert (EWB : DslZlib.WB_OF hnv = hnv mod 256 - 64) by (apply wb_of_lowA; lia).
        rewrite <- CZ, <- EWB.
        eapply (note_tailA F RNG d m s0 RNG2 d7 st2 m6 c5 (Z.to_N b mod 2) (DslZlib.WB_OF hnv) rcv (1 + 0 + 0 + 0 + 2 + 0) (wz hnv));
          [ exact AOK | exact S1SP | exact SLT | exact SLT47 | exact FP | exact PSL | exact PSC | exact (conj RM PLP)
          | exact NOK | exact NLE | exact NSK
          | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK1| exact FPK2]
          | exact MC6
          | exact PRw06
          | exact KS06
          | exact HW6
          | eapply L15.mfA_trans15; [lia| lia| exact MF06|];
            apply L15.mfA_sd_h15; pose proof (A_ksiteS.mfa_pc _ _ _ MF06); pose proof (A_ksiteS.mfa_fe _ _ _ MF06); lia
          | lia
          | apply ArmKitM2A.hstore_dinv; [exact DI6| reflexivity| unfold K_INF; lia| lia]
          | exact FRM6
          | rewrite CZ; pose proof (Z.mod_pos_bound b 2); lia
          | rewrite EWB; pose proof (Z.mod_pos_bound hnv 256); lia
          | exact RCR ].
  Qed.
End ArmAU15P.

(* ====================================================================== *)
(** ** the two librep facts at the AU instance LibRepA.librepA (from librepAx; LU_SAME_A_ok under rep_lawsA) *)
(* ====================================================================== *)
(** an inflate slot's table facts hold for any n (zt_slot_okA reads h_n only for a deflate slot);     of 11-15 Both
    DUA/Sp/A_resetA.zt_slot_ok_reR at the same object *)
Lemma zt_slot_ok_sameA : forall (d : DS) e z st n', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.ztinv d -> In e (d_h d) ->
  h_p e = Some (ZO_inf z st) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.zt_slot_okA (d_t d) {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n' |}.
Proof.
  intros d e z st n' H Hin Hp.
  pose proof H as (_ & _ & _ & _ & _ & IF & _ & (_ & RI) & IC & _).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.zt_slot_okA. cbn [h_p]. split; [| exact (IC e z st Hin Hp)].
  destruct (Z.eq_dec (is_head st) 0) as [H0|H0]; [left; exact H0| right].
  destruct (RI e z st Hin Hp) as [X|X]; [contradiction|]. split; [exact X| exact (IF e z st Hin Hp H0)].
Qed.

(** occupied slots hold distinct words (librepAx's slot_words_apartA; a nonzero kind means an object, slot_repA) *)
Lemma lr_swa_A : forall sd si tr tf (m : mem) (d : DS) ps LA LBL i j,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA sd si tr tf m d ps LA LBL -> (i < 16)%N -> (j < 16)%N -> i <> j ->
  h_kind (nthN i (d_h d) h_empty) <> 0 -> h_kind (nthN j (d_h d) h_empty) <> 0 -> nthN i ps 0 <> nthN j ps 0.
Proof.
  intros sd si tr tf m d ps LA LBL i j [HA LX] Hi Hj Hij Ki Kj.
  pose proof LX as (_ & (_ & SLOTS) & _ & _ & _ & _ & _ & _ & SWA & _).
  rewrite !KitFacts.nthN_nth in *.
  assert (NN : forall k, (k < 16)%nat -> h_kind (nth k (d_h d) h_empty) <> 0 -> h_p (nth k (d_h d) h_empty) <> None).
  { intros k Hk K E. pose proof (SLOTS k Hk) as (KK & _). rewrite KK, E in K. apply K. reflexivity. }
  apply SWA; [lia| lia| intros X; apply Hij; apply N2Nat.inj; exact X| apply NN; [lia| exact Ki]| apply NN; [lia| exact Kj]].
Qed.

(** an inflate slot re-filed with another n (the same object): LU_SAME_A at the slot's own word *)
Lemma lr_hni_A : forall sd si tr tf, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.rep_lawsA sd si tr tf ->
  forall (m : mem) (d : DS) ps LA LBL slot z st n n',
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA sd si tr tf m d ps LA LBL -> (slot < 16)%N ->
  nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n |} ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA sd si tr tf m
    (sd_h d (set_nthN slot (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n' |})) ps LA LBL.
Proof.
  intros sd si tr tf RL m d ps LA LBL slot z st n n' [HA LX] SLT NTH.
  exists HA.
  pose proof LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
  assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
  rewrite KitFacts.nthN_nth in NTH.
  pose proof (SLOTS (N.to_nat slot) SLT') as SRi. rewrite NTH in SRi.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slot_repA in SRi. cbn [h_kind h_p h_n] in SRi.
  destruct SRi as (KK & HPV & ILA & SRP).
  set (eN := {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n' |}).
  assert (LS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepAx sd si tr tf m
                 (sd_h d (KitFacts.set_nth (N.to_nat slot) (d_h d) eN))
                 (KitFacts.set_nth (N.to_nat slot) ps (nth (N.to_nat slot) ps 0)) LA LBL HA).
  { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LU_SAME_A_ok sd si tr tf RL
             m m d ps LA LBL HA (N.to_nat slot) eN (nth (N.to_nat slot) ps 0) LX SLT').
    - rewrite NTH. unfold eN. cbn [h_p]. apply Permutation_refl.
    - intros a Ha HPa. split; [reflexivity| exact (fun X => X)].
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slot_repA, eN. cbn [h_kind h_p h_n].
      split; [exact KK|]. split; [exact HPV|]. split; [exact ILA| exact SRP].
    - intros _ a FS TF. apply (SAP (N.to_nat slot) a SLT'); [rewrite NTH; reflexivity| exact FS| exact TF].
    - intros _ j Hj NE Oj. apply (SWA j (N.to_nat slot) Hj SLT' NE Oj). rewrite NTH. discriminate.
    - apply (zt_slot_ok_sameA d (nth (N.to_nat slot) (d_h d) h_empty) z st n' ZTI); [apply nth_In; lia| rewrite NTH; reflexivity].
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bytes_tfp_newA, eN. cbn [h_p]. exact I. }
  rewrite (A_hsiteA.set_nth_nth_errorA ps (N.to_nat slot) (nth (N.to_nat slot) ps 0)) in LS
    by (apply nth_error_nth'; lia).
  rewrite <- KitFacts.set_nthN_set_nth in LS. exact LS.
Qed.

(* ====================================================================== *)
(** ** the row statement Seg.AU_A15.AU_A15_stmt (RA-1 EDITION 2: taken AT THE AU INSTANCE librep := LibRepA.librepA
    ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA, hp := LibRepA.hpA); reset_AU15 there, its librep laws from
    the representation laws RL (LibRepAP.LIB_LAWS_A_ok,           's RA-2 form) and the two lemmas above; every site
    hypothesis is its published statement taken at that instance; lifted by ArmBudA.arm_stmtAxB_of0 *)
(* ====================================================================== *)
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.

Section ArmAU15I.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.

  Hypothesis Z15 : zstepD 15%N = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op15_r2.op_inf_reset_r2 (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis RL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.rep_lawsA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis WISITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_inf_siteA_r2_stmt3 RESV LIBA HPA AI glob_shzA.
  Hypothesis IRSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateReset_siteA_r2.inflateReset_siteA_r2_stmt LIBA HPA AI glob_shzA RESV.
  Hypothesis IR2SITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateReset2_siteA_r2.inflateReset2_siteA_r2_stmt LIBA HPA AI glob_shzA RESV.
  Hypothesis HSSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2.hset_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis NSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis BK15 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 15%N.
  Hypothesis BKK15 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 15%N.

  Theorem AU_A15_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A15.AU_A15_stmt
                           RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LIB_LAWS_A_ok _ _ _ _ RL) as LL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A15.AU_A15_stmt.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_of0; [exact BK15| exact BKK15|].
    eapply (reset_AU15 RESV zstepD zkill_def zkill_inf zser_def zser_inf LIBA HPA AI glob_shzA);
      first [ exact Z15 | exact LAWS | exact WISITE | exact IRSITE | exact IR2SITE | exact HSSITE | exact NSITE
            | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_frameA _ _ LL)
            | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_vmA _ _ LL)
            | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_hp_someA _ _ LL)
            | exact (lr_hni_A _ _ _ _ RL)
            | exact (lr_swa_A _ _ _ _) ].
  Qed.
End ArmAU15I.
