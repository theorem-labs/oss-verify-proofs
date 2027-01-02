(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg DUSImgFacts RMallocRep RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RDriver_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ExitKitUS TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec BudDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DispatchSU D_TAIL_SU.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_op_name_SU U_op_name_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require FileCapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require P_vnote PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad DslPrimD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma fsize_valSU : forall (b : bool) (sz : Z),
  Z_to_bv 64 (Z.land ((bv_unsigned (Z_to_bv 8 (SysState.b2z b)) + -1) mod 18446744073709551616) (sz mod 18446744073709551616))
  = Z_to_bv 64 (if b then 0 else sz).
Proof.
  intros [|] sz.
  - replace ((bv_unsigned (Z_to_bv 8 (SysState.b2z true)) + -1) mod 18446744073709551616) with 0 by (vm_compute; reflexivity).
    rewrite Z.land_0_l. reflexivity.
  - replace ((bv_unsigned (Z_to_bv 8 (SysState.b2z false)) + -1) mod 18446744073709551616) with (Z.ones 64) by (vm_compute; reflexivity).
    rewrite Z.land_comm, Z.land_ones by lia. change 18446744073709551616 with (2 ^ 64). rewrite Z.mod_mod by lia.
    apply Z_to_bv_mod64.
Qed.

 
Lemma fsize_valSU2 : forall (b : bool) (sz : Z),
  Z_to_bv 64 (Z.land (Z.land (bv_unsigned (Z_to_bv 8 (SysState.b2z b)) + -1) 18446744073709551615)
                     (Z.land sz 18446744073709551615))
  = Z_to_bv 64 (if b then 0 else sz).
Proof.
  intros [|] sz.
  - replace (Z.land (bv_unsigned (Z_to_bv 8 (SysState.b2z true)) + -1) 18446744073709551615) with 0 by (vm_compute; reflexivity).
    rewrite Z.land_0_l. reflexivity.
  - replace (Z.land (bv_unsigned (Z_to_bv 8 (SysState.b2z false)) + -1) 18446744073709551615) with (Z.ones 64)
      by (vm_compute; reflexivity).
    change 18446744073709551615 with (Z.ones 64).
    rewrite (Z.land_comm (Z.ones 64) (Z.land sz (Z.ones 64))), <- Z.land_assoc, Z.land_diag, Z.land_ones by lia.
    apply Z_to_bv_mod64.
Qed.



Definition G_FSIZE_stmtSU : Prop :=
  forall (Q : machine_state -> Prop) (s : SysState.sysS)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
    TrampSysStmtSU.sys_cells m s -> mem_inv psegsUS m -> bv_and ra (bv_not (Z_to_bv 64 1)) = ra ->
    (forall y1 : word, evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (SysState.sysm_file_size s)) y1 a2 a3 a4 a5 a6 a7
                                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR ra fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     FR (wz AddrUS.f_tramp_sysm_file_size) fc None m (seg_rom psegsUS)).

Lemma G_FSIZE_SU : G_FSIZE_stmtSU.
Proof.
  unfold G_FSIZE_stmtSU. intros until m. intros SC MI EV K. unfold wz in *.
  pose proof SC as SC'. unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in SC'.
  destruct SC' as (C1 & C2 & _ & _ & _ & _). cbn [app] in C2.
  match type of C2 with rw_cells _ _ (?x + 8) _ => let v := eval vm_compute in (x + 8) in change (x + 8) with v in C2 end.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  unfold ret_pc. rewrite EV.
  match goal with |- context [Z_to_bv 64 (Z.land ?A ?B)] =>
    assert (E : Z_to_bv 64 (Z.land A B) = Z_to_bv 64 (if SysState.s_absent s then 0 else SysState.s_size s))
      by (first [apply fsize_valSU| apply fsize_valSU2]); rewrite E end.
  unfold SysState.sysm_file_size in K. apply K.
Qed.

 
Lemma presSU_weakH : forall (F : actxSU) (W W' : Z -> Prop) (m m' : mem),
  (forall a, W a -> W' a) -> presSU F W m m' -> presSU F W' m m'.
Proof.
  intros F W W' m m' HW H a Ha Hc. apply H; [exact Ha|]. unfold pclientSU in *.
  destruct Hc as [[H1 H2]|[H1|H1]].
  - left. split; [exact H1|]. intros Hw. apply H2, HW, Hw.
  - right; left; exact H1.
  - right; right; exact H1.
Qed.

 
Lemma presSU_savesSU {rc : runConstT} : forall (F : actxSU) (st : PState) (LA LBL : list block) (m m' : mem),
  RHEAP st (ac_lb F ++ LA ++ LBL) m -> suactx_ok F ->
  munch [(ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF, ac_sp F)] m m' -> wmono psegsUS m m' ->
  presSU F (fun a => ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF <= a < ac_sp F) m m'.
Proof.
  intros F st LA LBL m m' HP AOK MU WM a Ha HC.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
  unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME, SU_DS_SAVES_OFF in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I].
  unfold pclientSU in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
  - exact H2.
  - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & _). lia.
  - unfold RDriver_iface.PRELRO_LO, StdioFiles.GLOBALS_TOP in HC. lia.
Qed.

 
Lemma implM_walkSU : forall {St A : Type} (segs : list Segment) (c : M St A) (s : St) Q (ms : machine_state),
  evt segs (fun ms1 => implM segs c s Q ms1) ms -> implM segs c s Q ms.
Proof. intros St A segs c s Q ms H. eapply implM_evt; [exact H| intros ms' H'; exact H']. Qed.

 
Lemma implM_tgetSU : forall (f : DslZlibS.zt -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z) (d : DS) (s : PState)
    (Q : Z * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  implM psegsUS (f (d_t d) d) s Q ms -> implM psegsUS (DslMonad.bindD DslPrimD.tget f d) s Q ms.
Proof. intros f d s Q ms H. exact H. Qed.

Lemma bv_unsigned_Z_to_bv64SU : forall x, 0 <= x < 2^64 -> bv_unsigned (Z_to_bv 64 x) = x.
Proof. intros x Hx. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. cbn. lia. Qed.

 
Lemma arm_frame_vnoteSU : forall (l : list Z) (d : DS), zlength l <= 239 -> 0 <= zlength l -> d_pc d <= d_fe d ->
  arm_frame d (PA_model.vnote_d true l d).
Proof.
  intros l d HL HL0 HPC. unfold PA_model.vnote_d.
  destruct (d_terse d) eqn:ET; [| destruct (262144 <? d_out_written d + zlength l) eqn:EW];
    (constructor; cbn; try reflexivity; try (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia); try lia).
  all: try (exists []; reflexivity).
  all: try (apply Z.ltb_ge in EW; lia).
  all: try (exists [l]; reflexivity).
  all: unfold ARM_TICKS_MAX; lia.
Qed.

Lemma bud_post_vnoteSU : forall (l : list Z) (d : DS), bud_pre d -> bud_post (PA_model.vnote_d true l d).
Proof.
  intros l d (S1 & B & K). unfold PA_model.vnote_d.
  destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)];
    (split; [eapply dbud_eqh; [eapply dbud_mono; [exact B| unfold BUD_W; cbn; lia]| reflexivity] | exact K]).
Qed.

Section DHeadSU.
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
   
  Hypothesis LRF : LR_FRAME_lawSU librep.
  Hypothesis LRV : LR_VM_lawSU librep.

  Lemma D_HEAD_UU : forall k, (k < 59)%N ->
    forall (F : actxSU) (d : DS) (s : PState)
           (gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      dsl_call_preSU librep hp F k d s gp tp fc m ->
      ((k < 28)%N \/ SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)) <= SysState.FILE_MAX) ->
      evt psegsUS (fun ms' => exists (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
                                    (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (loc : list byte),
                    ms' = MS (mkR ra' (wz (ac_sp F - SU_DS_FRAME)) gp tp t0' t1' t2' (wz (ac_sp F + SU_V_OFF)) (wz 2)
                                  a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                             FR' (wz (SU_ARM_ENTRY k)) fc' None m' (seg_rom psegsUS)
                    /\ frm0 fc' /\ MemInvSU librep hp F d s m' /\ ExitKitUS.exit_kitSU m'
                    /\ rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF)
                                (map C8 (dsl_savesSU (wz SU_DRET) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))
                    /\ rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME) [CB 248 loc]
                    /\ presSU F (fun a => ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF <= a < ac_sp F) m m')
                 (dsl_entry_msSU F k gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).
  Proof using LRF LRV.
    intros k Hk F d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m Hpre Hcap.
    destruct Hpre as (_ & SA & (c & HMC) & Hdi & Hroom & Hnb & (fr & FRM) & Hgp & Htp & Hfc & HEK & Hbud).
    pose proof HMC as (LA & LBL & V & REL & WF & _ & _ & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & ST & _).
    pose proof SA as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in CE, ALO, AAB.
    unfold dsl_entry_msSU, SU_DENTRY in *. unfold wz in *.
    zstep.
    replace (ac_sp F - SU_DS_FRAME) with (ac_sp F + -352) in FRM by (unfold SU_DS_FRAME; lia).
    remember (ac_sp F + -352) as SPD eqn:ESPD.
    pose proof (munch_refl [(SPD + 248, SPD + 352)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    pose proof (rw_cells_split_CB psegsUS m SPD [] 352 fr [] [248%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat;
                  8%nat; 8%nat; 8%nat; 8%nat; 8%nat] FRM eq_refl) as FR2.
    cbn [app mk_CB_cells] in FR2. clear FRM.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep.
     
    assert (HMC0 : MemInvSUc librep hp F d s m0 c).
    { refine (PA_fr_lib.minvc_step librep hp LRF LRV F d d s m m0 [(SPD + 248, SPD + 352)] c c SA HMC MU WM _ MEMI ST _ REL WF
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                ltac:(first [exact eq_refl| apply Z.le_refl])).
      - constructor; [cbn; unfold SU_V_OFF, SU_DS_FRAME in *; lia| constructor].
      - unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU| exact WM|].
        cbn. split; [right; unfold SU_V_OFF; lia| exact I]. }
    pose proof (proj1 (rw_cells_app psegsUS m0 SPD [CB 248 (firstn 248 fr)] _) FR2) as [FL FS].
     
    match goal with |- evt _ ?P _ =>
      assert (POSTm0 : forall ra' y0 y1 : word,
        P (MS (mkR ra' (Z_to_bv 64 SPD) gp tp t0 t1 t2 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 2) y0 y1 a2 a3 a4 a5 a6 a7
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 (SU_ARM_ENTRY k)) fc None m0 (seg_rom psegsUS))) end.
    { intros ra' y0 y1.
      exists ra', t0, t1, t2, y0, y1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR, fc, m0, (firstn 248 fr).
      split. { rewrite ESPD. unfold SU_DS_FRAME. replace (ac_sp F - 352) with (ac_sp F + -352) by lia. reflexivity. }
      split; [exact Hfc|]. split; [exists c; exact HMC0|].
      split.
      { eapply ExitKitUS.exit_kitSU_munch; [exact MU| exact WM| | exact HEK].
        intros a Ha. pose proof (ExitKitUS.exit_kit_cells_imgSU a Ha) as (I1 & _).
        cbn. split; [| exact I]. unfold SU_DS_FRAME in ALO. lia. }
      split.
      { replace (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) with (SPD + Z.of_nat (cells_size [CB 248 (firstn 248 fr)]))
          by (cbn [cells_size csize]; unfold SU_DS_FRAME, SU_DS_SAVES_OFF; lia).
        exact FS. }
      split.
      { replace (ac_sp F - SU_DS_FRAME) with SPD by (unfold SU_DS_FRAME; lia). exact FL. }
      assert (EW : [(SPD + 248, SPD + 352)] = [(ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF, ac_sp F)])
        by (rewrite ESPD; unfold SU_DS_FRAME, SU_DS_SAVES_OFF; f_equal; f_equal; lia).
      rewrite EW in MU. exact (presSU_savesSU F s LA LBL m m0 HP SA MU WM). }
    destruct (N.lt_ge_cases k 28) as [Hlt|Hge].
    -  
      zstep. br_t Br. clear Br.
      eapply (D_TAIL_SU k Hk); [exact MEMI|]. intros y0 y1. apply POSTm0.
    -  
      zstep. br_f Br. clear Br.
      zstep.
      pose proof HMC0 as (LA0 & LBL0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SYS0 & _ & _ & _ & _).
      assert (SZB : 0 <= SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)) < 2 ^ 64).
      { pose proof SYS0 as SC. unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in SC.
        destruct SC as (_ & _ & _ & _ & _ & SW). destruct SW as (_ & _ & _ & _ & _ & _ & _ & _ & SZ & _).
        unfold SysState.sysm_file_size. destruct (SysState.s_absent _); lia. }
      assert (HSZ : SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)) <= 1048576)
        by (destruct Hcap as [Hc|Hc]; [lia| unfold SysState.FILE_MAX in Hc; exact Hc]).
      eapply (G_FSIZE_SU _ (DslZlibS.zt_sys (d_t d))); [exact SYS0| exact MEMI| apply bv_eq; vm_compute; reflexivity|].
      intros y1. unfold wz.
      zstep. zstep. zstep. br_t Br. clear Br.
      eapply (D_TAIL_SU k Hk); [exact MEMI|]. intros y0 y2. apply POSTm0.
  Qed.

   
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis TW : F_printf_iface.towrite_stmt.

  Lemma D_HEAD_OU : forall k, (k < 59)%N ->
    forall (F : actxSU) (d : DS) (s : PState)
           (gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      dsl_call_preSU librep hp F k d s gp tp fc m ->
      (28 <= k)%N -> SysState.FILE_MAX < SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)) ->
      implM psegsUS (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) k d) s
            (fun r s' ms' => exists m1 : mem,
               presSU F (fun a => ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF <= a < ac_sp F) m m1
               /\ arm_postSU librep hp F k d m1 (dsl_savesSU (wz SU_DRET) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) gp tp r s' ms'
               /\ bud_post (snd r))
            (dsl_entry_msSU F k gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).
  Proof using LRF LRV NOTE TW.
    intros k Hk F d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m Hpre H28 Hsz.
    destruct Hpre as (_ & SA & (c & HMC) & Hdi & Hroom & Hnb & (fr & FRM) & Hgp & Htp & Hfc & HEK & Hbud).
    subst gp tp.
    pose proof HMC as (LA & LBL & V & REL & WF & _ & _ & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & ST & _).
    pose proof SA as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in CE, ALO, AAB.
    apply implM_walkSU.
    unfold dsl_entry_msSU, SU_DENTRY in *. unfold wz in *.
    zstep.
    replace (ac_sp F - SU_DS_FRAME) with (ac_sp F + -352) in FRM by (unfold SU_DS_FRAME; lia).
    remember (ac_sp F + -352) as SPD eqn:ESPD.
    pose proof (munch_refl [(SPD + 248, SPD + 352)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    pose proof (rw_cells_split_CB psegsUS m SPD [] 352 fr [] [248%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat;
                  8%nat; 8%nat; 8%nat; 8%nat; 8%nat] FRM eq_refl) as FR2.
    cbn [app mk_CB_cells] in FR2. clear FRM.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep.
    assert (HMC0 : MemInvSUc librep hp F d s m0 c).
    { refine (PA_fr_lib.minvc_step librep hp LRF LRV F d d s m m0 [(SPD + 248, SPD + 352)] c c SA HMC MU WM _ MEMI ST _ REL WF
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                ltac:(first [exact eq_refl| apply Z.le_refl])).
      - constructor; [cbn; unfold SU_V_OFF, SU_DS_FRAME in *; lia| constructor].
      - unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU| exact WM|].
        cbn. split; [right; unfold SU_V_OFF; lia| exact I]. }
    pose proof HMC0 as (LA0 & LBL0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SYS0 & _ & _ & _ & _).
    assert (SZB : 0 <= SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)) < 2 ^ 64).
    { pose proof SYS0 as SC. unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in SC.
      destruct SC as (_ & _ & _ & _ & _ & SW). destruct SW as (_ & _ & _ & _ & _ & _ & _ & _ & SZ & _).
      unfold SysState.sysm_file_size. destruct (SysState.s_absent _); lia. }
    unfold SysState.FILE_MAX in Hsz.
     
    zstep. br_f Br. clear Br.
    zstep.
    eapply (G_FSIZE_SU _ (DslZlibS.zt_sys (d_t d))); [exact SYS0| exact MEMI| apply bv_eq; vm_compute; reflexivity|].
    intros y1. unfold wz.
    zstep. zstep. zstep. br_f Br. clear Br.
    zstep.
    eapply (G_FSIZE_SU _ (DslZlibS.zt_sys (d_t d))); [exact SYS0| exact MEMI| apply bv_eq; vm_compute; reflexivity|].
    intros y2. unfold wz.
     
    zstep. zstep. zstep.
    eapply evt_cut; [eapply (U_op_name_SU_proof.U_dsl_op_name_SU_proof k); [lia| exact MEMI]|].
    intros ms' (x11 & A & -> & HA0 & HRO & HSTR).
    unfold ret_pc.
    match goal with |- context [bv_and (Z_to_bv 64 ?x) (bv_not (Z_to_bv 64 1))] =>
      replace (bv_and (Z_to_bv 64 x) (bv_not (Z_to_bv 64 1))) with (Z_to_bv 64 x) by (apply bv_eq; vm_compute; reflexivity) end.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done.
     
    cbn [dtD_step zlib_targetSP DslZlibDS.zlib_targetS DslZlibDS.zlib_targetS_e].
    unfold DslZlibDS.z_stepS.
    replace (k =? 27)%N with false by (symmetry; apply N.eqb_neq; lia).
    replace (28 <=? k)%N with true by (symmetry; apply N.leb_le; lia).
    apply implM_tgetSU. cbv beta.
    replace (SysState.FILE_MAX <? SysState.sysm_file_size (DslZlibS.zt_sys (d_t d))) with true
      by (symmetry; apply Z.ltb_lt; unfold SysState.FILE_MAX; exact Hsz).
    cbv iota. unfold DslMonad.bindD.
    assert (AB : A < 2 ^ 64).
    { pose proof HSTR as HS'. unfold Pf_iface.str_static in HS'.
      destruct (image_bytes psegsUS _ _); [|discriminate].
      apply andb_prop in HS' as [_ HS']. apply Z.leb_le in HS'.
      assert (0 <= zlength (DslZlibDS.op_nameS k)) by (unfold zlength; lia). unfold Pf_iface.str_pad in HS'.
      pose proof (Z.mod_pos_bound (- (A + zlength (DslZlibDS.op_nameS k) + 1)) 8 ltac:(lia)).
      unfold F_printf_iface.STATIC_SPLIT in HS'. lia. }
    destruct Hroom as (HPC & HAN & HOB). unfold ARM_OUT_MAX, ARM_NOTES_MAX in HOB.
    eapply implM_bind.
    { eapply (NOTE librep hp LRF LRV TW F SPD d s m0 c FileCapS.FMT_file_capS _
                [Printf_model.PA_lu (SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)));
                 Printf_model.PA_s (DslZlibDS.op_nameS k); Printf_model.PA_u SysState.FILE_MAX] _ []).
      - exact SA.
      - exact HMC0.
      - exact FR2.
      - cbn [cells_size csize]. unfold SU_DS_FRAME. lia.
      - rewrite ESPD. lia.
      - unfold SU_DS_FRAME. lia.
      - unfold SU_VNOTE_DEPTH. lia.
      - cbn [u64s]. apply bytes_at_nil. lia.
      - vm_compute. reflexivity.
      - cbn [Pf_iface.args_static app]. split; [| split; [| split; [| exact I]]].
        + cbn [Pf_iface.arg_static]. split; [exact SZB| apply bv_unsigned_Z_to_bv64SU; exact SZB].
        + cbn [Pf_iface.arg_static]. rewrite bv_unsigned_Z_to_bv64SU by lia. exact HSTR.
        + cbn [Pf_iface.arg_static]. unfold SysState.FILE_MAX. split; [lia| vm_compute; reflexivity].
      - apply FileCapS.line_file_capS. exact SZB.
      - vm_compute. reflexivity.
      - exact (FileCapS.file_cap_line_lenS _ k).
      - exact (FileCapS.file_cap_line_bytesS _ k).
      - change (zlength (@nil word)) with 0. unfold SU_V_OFF. lia.
      - lia.
      - exact Hfc. }
     
    intros [u d'] s' ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                          & -> & Hfc' & Ed' & HMC' & HFR' & HPV & HMU & HWM).
    cbn [fst snd] in Ed', HMC' |- *.
    unfold DslPrimD.ret, DslMonad.retD. apply implM_ret.
    unfold ret_pc. unfold wz.
    match goal with |- context [bv_and (Z_to_bv 64 ?x) (bv_not (Z_to_bv 64 1))] =>
      replace (bv_and (Z_to_bv 64 x) (bv_not (Z_to_bv 64 1))) with (Z_to_bv 64 x) by (apply bv_eq; vm_compute; reflexivity) end.
    zstep. zstep.
    apply evt_done.
    pose proof (FileCapS.file_cap_line_lenS (SysState.sysm_file_size (DslZlibS.zt_sys (d_t d))) k) as LL.
    pose proof (proj1 (rw_cells_app psegsUS m' SPD [CB 248 (firstn 248 fr)] _) HFR') as [FL' FS'].
    exists m0. split.
    { assert (EW : [(SPD + 248, SPD + 352)] = [(ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF, ac_sp F)])
        by (rewrite ESPD; unfold SU_DS_FRAME, SU_DS_SAVES_OFF; f_equal; f_equal; lia).
      rewrite EW in MU. exact (presSU_savesSU F s LA LBL m m0 HP SA MU WM). }
    split.
    - unfold arm_postSU. do 31 eexists.
      split. { rewrite ESPD. unfold SU_DS_FRAME. replace (ac_sp F - 352) with (ac_sp F + -352) by lia. reflexivity. }
      split; [exact Hfc'|]. split; [unfold DSL_SKIP; lia|]. split; [eexists; exact HMC'|].
      split.
      { replace (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) with (SPD + Z.of_nat (cells_size [CB 248 (firstn 248 fr)]))
          by (cbn [cells_size csize]; unfold SU_DS_FRAME, SU_DS_SAVES_OFF; lia).
        exact FS'. }
      split.
      { replace (ac_sp F - SU_DS_FRAME) with SPD by (unfold SU_DS_FRAME; lia). exact FL'. }
      split.
      { eapply presSU_weakH; [| exact HPV]. intros a Ha. left. exact Ha. }
      rewrite Ed'. apply arm_frame_vnoteSU; [exact (proj2 LL)| exact (Z.le_trans 0 1 _ ltac:(lia) (proj1 LL))| exact HPC].
    - cbn [snd]. rewrite Ed'. apply bud_post_vnoteSU. exact Hbud.
  Qed.

   
  Theorem D_HEAD_SU : forall k, (k < 59)%N ->
    D_HEAD_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp k.
  Proof using LRF LRV NOTE TW.
    intros k Hk. unfold D_HEAD_stmtSU.
    intros F d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m Hpre.
    split.
    - intros Hc. exact (D_HEAD_UU k Hk F d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                                 FR fc m Hpre Hc).
    - intros H28 Hsz. exact (D_HEAD_OU k Hk F d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                                      FR fc m Hpre H28 Hsz).
  Qed.
End DHeadSU.
