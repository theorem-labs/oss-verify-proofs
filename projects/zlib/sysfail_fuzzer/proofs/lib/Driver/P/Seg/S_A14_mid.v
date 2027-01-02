(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require kill_stmtS hput_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS note_msg_siteOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmtDP ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A14_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require U_zlines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require HdropModelS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require P_fr_lib Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_hnO PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.
Local Notation PAi14 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_i.
Local Notation ZF14 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_inf_new_wb.

 
Local Lemma rw_cells_nil14S : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
Local Lemma cells_size_map_C8_14S : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. lia. Qed.

 
Local Lemma mod64_mod32_14S : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Local Lemma arg_i_of14S : forall i, -2^31 <= i < 2^31 -> Pf_iface.arg_static (Z_to_bv 64 i) (PAi14 i).
Proof. intros i R. split; [exact R|]. rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_14S. Qed.

 
Local Definition s14_line (wb pl rcv : Z) : list Z :=
  s "inf_new wb=" ++ sdecZ wb ++ s " plain=" ++ sdecZ pl ++ s " rc=" ++ sdecZ rcv ++ nl.
Local Lemma s14_line_len : forall a b c, 1 <= zlength (s14_line a b c) <= 239.
Proof.
  intros a b c. unfold s14_line, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length a) as L1. pose proof (PA_model.sdecZ_length b) as L2. pose proof (PA_model.sdecZ_length c) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (sdecZ a). generalize dependent (sdecZ b). generalize dependent (sdecZ c). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Local Lemma s14_line_bytes : forall a b c, Forall (fun ch => 0 <= ch < 256) (s14_line a b c).
Proof.
  intros a b c. unfold s14_line, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Local Lemma s14_fmt_static : Pf_iface.fmt_static S_A14_m.S_N14_FMT ZF14 = true.
Proof. vm_compute. reflexivity. Qed.
Local Lemma s14_fp_calls : forall a b c,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.fp_calls (length ZF14) ZF14 [PAi14 a; PAi14 b; PAi14 c] = [].
Proof. intros a b c. vm_compute. reflexivity. Qed.

 
Local Lemma s14_mf_hput : forall (dA dk : DS) slot X, kill_frame_gz (hclr slot (snd (HdropModelS.u8DS dA))) dk -> d_pc dA <= d_fe dA ->
  mf GZCLOSE_TICKS_S dA (sd_h dk X).
Proof.
  intros dA dk slot X [E _ T] PC.
  pose proof (PA_model.prstep_mf _ _ (PA_model.u8D_prstep dA) PC) as M.
  replace GZCLOSE_TICKS_S with (0 + GZCLOSE_TICKS_S) by reflexivity.
  eapply mf_trans; [exact M| | lia| unfold GZCLOSE_TICKS_S; lia].
  change (HdropModelS.u8DS dA) with (A26D.u8D dA) in E, T.
  destruct M. rewrite E. unfold hclr in *. cbn in T |- *.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.




Local Lemma exit_kit_presS14 : forall (F : actxS) (m m5 m6 : mem) (W1 W2 : Z -> Prop),
  ExitKitP.exit_kitP m -> presS F W1 m m5 -> presS F W2 m5 m6 -> ExitKitP.exit_kitP m6.
Proof.
  intros F m m5 m6 W1 W2 EXK P1 P2. apply (ExitKitP.exit_kitP_frame m m6 EXK).
  intros a Ha HC. pose proof (ExitKitP.exit_kit_cells_imgP a HC) as (I1 & I2 & I3 & I4 & I5).
  assert (PC : forall W, pclientS F W a).
  { intros W. right. right. split; [unfold GLOBALS_TOP; exact I1|].
    unfold plib_wS. intros [X|[X|[X|X]]]; [exact (I2 X)| exact (I3 X)| exact (I4 X)| exact (I5 X)]. }
  destruct (P1 a Ha (PC W1)) as [E1 V1]. destruct (P2 a Ha (PC W2)) as [E2 V2].
  split; [rewrite E2; exact E1| intros N; exact (V2 (V1 N))].
Qed.

Section ArmS14.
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
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis NOTE_G : note_siteGS.note_siteGS_stmt.
  Hypothesis NOTE_MSG : note_msg_siteOS.note_msg_siteOS_stmt.
  Hypothesis KILL_S : kill_stmtS.KILL_S_stmt KD KI KG librep hp.
  Hypothesis HPUT_S : hput_siteS.hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.

  Lemma S_A14_mid : forall (F : actxS) (d : DS) (m : mem) (sv : list word)
      (d5 : DS) (st5 : PState) (m5 : mem) (c5 : vmc) (loc5 : list byte)
      (wb plz pv : Z) (os : option inflate_state) (zr : ZRet)
      (t0 t1 t2 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    sactx_ok F -> arm_room d -> dinv d5 -> length sv = 13%nat -> frm0 fc ->
    rw_cells psegsS m5 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
    rw_cells psegsS m5 (ac_sp F - S_DS_FRAME) [CB 232 loc5] ->
    presS F (winArmS F) m m5 ->
    ExitKitP.exit_kitP m ->
    mf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS d d5 ->
    -15 <= wb <= 47 -> (plz = 0 \/ plz = 1) -> 0 < pv < 2^64 ->
    (exists A : Z, pv = A + 16 /\ rblock_range A (16 + 112)) ->
    -2^31 <= zr_rc zr < 2^31 ->
    match os with
    | Some ist =>
        zr_rc zr = Z_OK /\ is_head ist = 0
        /\ exists P : mem -> DS -> list Z -> list block -> list block -> Prop,
             hput_siteS.pend_lawsS KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp P K_INF (ZO_inf (zr_strm zr) ist) pv
               (wb + WB_BIAS)
             /\ MemInvSc P hp F d5 st5 m5 c5
    | None =>
        zr_rc zr <> Z_OK /\ MemInvSc librep hp F d5 st5 m5 c5
        /\ exists ma : Z, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma
                          /\ rw_cells psegsS m5 (pv + AddrPS.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]
    end ->
    implM psegsS
      ((znote ps_so set_so_ps (s "inf_new wb=" ++ sdecZ wb ++ s " plain=" ++ sdecZ plz ++ s " rc=" ++ sdecZ (zr_rc zr) ++ nl);;;
        match os with
        | Some st0 =>
            if zr_rc zr =? Z_OK
            then dsl_hput Lz (z_killS KD KI KG) K_INF (Some (ZO_inf (zr_strm zr) st0)) (wb + WB_BIAS);;; ret DSL_OK
            else ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr);;; ret DSL_LIBERR
        | None => ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr);;; ret DSL_LIBERR
        end) d5)
      st5 (arm_postS librep hp F 14 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR (Z_to_bv 64 S_A14_m.S_N14_RET_NOTE) (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) (wz (ac_gp F)) (wz RATP) t0 t1 t2
               (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 (zr_rc zr)) (Z_to_bv 64 (ac_sp F + S_V_OFF))
               (Z_to_bv 64 S_A14_m.S_N14_FMT) (Z_to_bv 64 wb) (Z_to_bv 64 plz) (Z_to_bv 64 (zr_rc zr)) a5 a6 a7
               (Z_to_bv 64 plz) (Z_to_bv 64 wb) (Z_to_bv 64 pv) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 S_A14_m.S_N14_NOTE) fc None m5 (seg_rom psegsS)).
  Proof using LR_FRAME LR_VM TW NOTE_G NOTE_MSG KILL_S HPUT_S.
    intros F d m sv d5 st5 m5 c5 loc5 wb plz pv os zr t0 t1 t2 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           AOK ROOM DI5 LSV FRM0 SV5 LOC5 PR05 EXK MF05 WBR PLR PVR PVA RCR OS.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in ALO, AAB.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    assert (SPD16 : (ac_sp F - S_DS_FRAME) mod 16 = 0) by (unfold S_DS_FRAME; rewrite Zminus_mod, A16; reflexivity).
    assert (ND0 : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND0.
    assert (HDD : (hput_siteS.HPUT_DEPTH_S <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in HDD.
    assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (vw_cur _ (di_wf _ DI5)) as (_ & X & _); exact X).
    assert (OB5 : d_out_bytes d5 + 239 < 2^63).
    { pose proof (mf_out_bytes _ _ _ MF05) as X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS in X. clear - X RM3. lia. }
    assert (WBI : -2^31 <= wb < 2^31) by (clear - WBR; lia).
    assert (PLI : -2^31 <= plz < 2^31) by (clear - PLR; lia).
    destruct os as [ist|].
    -  
      destruct OS as (RC0 & HD0 & PP & PL & MP5).
      pose proof PL as [PLV PLF PLVM PLK PLC PLKILL PLFILE].
      cbv beta iota.
       
      eapply implMD_bind.
      { eapply (NOTE_G PP hp PLF PLVM TW F (ac_sp F - S_DS_FRAME) d5 st5 m5 c5 ZF14 _ [PAi14 wb; PAi14 plz; PAi14 (zr_rc zr)]
                  S_A14_m.S_N14_FMT [] []).
        - exact AOK.
        - exact MP5.
        - apply rw_cells_nil14S; unfold S_DS_FRAME; lia.
        - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
        - exact SPD16.
        - lia.
        - unfold S_DS_FRAME; lia.
        - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nil14S; unfold S_DS_FRAME; lia.
        - exact s14_fmt_static.
        - cbn [Pf_iface.args_static app].
          split; [apply arg_i_of14S; exact WBI|]. split; [apply arg_i_of14S; exact PLI|].
          split; [apply arg_i_of14S; exact RCR| exact I].
        - try unfold DslZlib.nl; try unfold nl.
          apply U_zlines.zline_inf_new; [exact WBI| exact PLI| exact RCR].
        - apply s14_fp_calls.
        - apply s14_line_len.
        - apply s14_line_bytes.
        - unfold zlength; cbn [length Z.of_nat]; unfold S_DS_FRAME, S_V_OFF; lia.
        - exact OB5.
        - exact FRM0. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6
                       & MP6 & FRc6 & PR56 & MU56 & WM56).
      cbn [snd] in Ed6, MP6. subst d6.
      set (l1 := s "inf_new wb=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply s14_line_len).
      assert (DI6 : dinv (PA_model.vnote_d true l1 d5)) by (apply PA_model.vnote_d_dinv; [clear - LL1; lia| exact OB5| exact DI5]).
      assert (MF56 : mf 1 d5 (PA_model.vnote_d true l1 d5)) by (apply PA_model.vnote_d_mf; [clear - LL1; lia| exact PC5]).
      assert (MF06 : mf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS + 1) d (PA_model.vnote_d true l1 d5)).
      { eapply mf_trans; [exact MF05| exact MF56| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS; clear; lia| clear; lia]. }
       
      rewrite RC0, Z.eqb_refl. cbv beta iota.
      rewrite (ret_pc_even S_A14_m.S_N14_RET_NOTE) by (unfold S_A14_m.S_N14_RET_NOTE; cbn; lia).
      apply PA_fr_lib.implM_prefix'.
      eapply (S_A14_m.n14_s4 _ (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) 0 wb pv (Z_to_bv 64 plz) m6 FR6 fc6);
        [clear; lia| intros _| intros X; exfalso; exact (X eq_refl)].
      apply evt_done.
      change (Z_to_bv 64 (wb + 64)) with (Z_to_bv 64 (wb + WB_BIAS)).
      eapply implMD_bind.
      { eapply (HPUT_S PP F (PA_model.vnote_d true l1 d5) st6 m6 _ K_INF (ZO_inf (zr_strm zr) ist) pv (wb + WB_BIAS)
                  (ac_sp F - S_DS_FRAME) []).
        - exact PL.
        - exact AOK.
        - exact MP6.
        - exact DI6.
        - apply rw_cells_nil14S; unfold S_DS_FRAME; lia.
        - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
        - exact SPD16.
        - lia.
        - unfold S_DS_FRAME; lia.
        - reflexivity.
        - intros g Hg; discriminate Hg.
        - unfold WB_BIAS; clear - WBR; lia.
        - unfold S_A14_m.S_N14_RET_HPUT; vm_compute; reflexivity.
        - exact FRM6.
        - intros bs [E|E]; discriminate E.
        -  
          exact (proj2 (proj2 (exit_kit_presS14 F m m5 m6 _ _ EXK PR05 PR56))).
        -  
          pose proof (mf_alloc_n _ _ _ MF06) as X.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS in X. unfold GzCloseM.GZCLOSE_TICKS_S.
          clear - X RM2. lia. }
      cbv beta. intros slot d7 st7 ms7 PO7.
      destruct PO7 as (ra7 & h0 & h1 & h2 & ha0 & ha1 & ha2 & ha3 & ha4 & ha5 & ha6 & ha7 & h3 & h4 & h5 & h6 & FR7 & fc7 & m7 & dk & c7
                        & -> & FRM7 & MC7 & FRc7 & PR67 & Eslot & KF7 & DK7 & Ed7 & DI7 & SL16 & PW7).
      rewrite (ret_pc_even S_A14_m.S_N14_RET_HPUT) by (unfold S_A14_m.S_N14_RET_HPUT; cbn; lia).
      assert (MF07 : mf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS + 1 + GZCLOSE_TICKS_S) d d7).
      { rewrite Ed7. eapply mf_trans; [exact MF06| eapply s14_mf_hput; [exact KF7|]
                                     | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS; clear; lia| unfold GZCLOSE_TICKS_S; clear; lia].
        pose proof (vw_cur _ (di_wf _ DI6)) as (_ & X & _). exact X. }
      assert (PR57 : presS F (winVS F) m5 m7) by (eapply PA_fr_lib.presS_trans; [exact PR56| exact PR67]).
       
      apply implMD_ret. apply PA_fr_lib.implM_prefix' || idtac.
      eapply (S_A14_m.n14_s6 _ m7 FR7 fc7).
      apply evt_done. cbn [fst snd].
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM7|]. split; [unfold DSL_OK; lia|]. split; [eexists; exact MC7|].
      split.
      { eapply PA_hnO.rw_cells_presS_keepO; [exact SV5| exact PR57| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia| |].
        - rewrite cells_size_map_C8_14S, LSV. unfold S_DS_SAVES_OFF, S_DS_FRAME. lia.
        - intros a Ha X. unfold winVS, S_V_OFF in X. rewrite cells_size_map_C8_14S, LSV in Ha. unfold S_DS_SAVES_OFF, S_DS_FRAME in Ha. lia. }
      split.
      { eapply PA_hnO.rw_cells_presS_keepO; [exact LOC5| exact PR57| lia| cbn; unfold S_DS_FRAME; lia|].
        intros a Ha X. unfold winVS, S_V_OFF in X. cbn in Ha. unfold S_DS_FRAME in Ha. lia. }
      split.
      { eapply PA_fr_lib.presS_trans; [exact PR05|]. eapply P_fr_lib.presS_mono; [| exact PR57]. intros a X. left. exact X. }
      eapply mf_arm_frame; [exact MF07| unfold ARM_OUT_MAX, ARM_NOTES_MAX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS; gzt; lia].
    -  
      destruct OS as (RCN & MC5 & (ma & MSGP & MSGC)).
      destruct PVA as (A & -> & RBR). pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5).
      cbv beta iota.
       
      eapply implMD_bind.
      { eapply (NOTE_G librep hp LR_FRAME LR_VM TW F (ac_sp F - S_DS_FRAME) d5 st5 m5 c5 ZF14 _ [PAi14 wb; PAi14 plz; PAi14 (zr_rc zr)]
                  S_A14_m.S_N14_FMT [] []).
        - exact AOK.
        - exact MC5.
        - apply rw_cells_nil14S; unfold S_DS_FRAME; lia.
        - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
        - exact SPD16.
        - lia.
        - unfold S_DS_FRAME; lia.
        - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nil14S; unfold S_DS_FRAME; lia.
        - exact s14_fmt_static.
        - cbn [Pf_iface.args_static app].
          split; [apply arg_i_of14S; exact WBI|]. split; [apply arg_i_of14S; exact PLI|].
          split; [apply arg_i_of14S; exact RCR| exact I].
        - try unfold DslZlib.nl; try unfold nl.
          apply U_zlines.zline_inf_new; [exact WBI| exact PLI| exact RCR].
        - apply s14_fp_calls.
        - apply s14_line_len.
        - apply s14_line_bytes.
        - unfold zlength; cbn [length Z.of_nat]; unfold S_DS_FRAME, S_V_OFF; lia.
        - exact OB5.
        - exact FRM0. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6
                       & MC6 & FRc6 & PR56 & MU56 & WM56).
      cbn [snd] in Ed6, MC6. subst d6.
      set (l1 := s "inf_new wb=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply s14_line_len).
      assert (DI6 : dinv (PA_model.vnote_d true l1 d5)) by (apply PA_model.vnote_d_dinv; [clear - LL1; lia| exact OB5| exact DI5]).
      assert (MF56 : mf 1 d5 (PA_model.vnote_d true l1 d5)) by (apply PA_model.vnote_d_mf; [clear - LL1; lia| exact PC5]).
      assert (MF06 : mf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS + 1) d (PA_model.vnote_d true l1 d5)).
      { eapply mf_trans; [exact MF05| exact MF56| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS; clear; lia| clear; lia]. }
      assert (OB6 : d_out_bytes (PA_model.vnote_d true l1 d5) + 239 < 2^63).
      { pose proof (mf_out_bytes _ _ _ MF06) as X. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS in X. clear - X RM3. lia. }
      assert (MSG6 : rw_cells psegsS m6 (A + 16 + AddrPS.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]).
      { pose proof (rw_cells_bound _ _ _ _ MSGC) as MB. cbn [cells_size csize] in MB.
        eapply rw_cells_transport; [exact MSGC| exact MU56| exact WM56|].
        unfold note_siteGS.noteW_GS; cbn [outside cells_size csize Z.of_nat].
        assert (MO : (AddrPS.o_z_stream__msg <=? 104) = true) by (vm_compute; reflexivity). apply Z.leb_le in MO.
        assert (MO0 : (0 <=? AddrPS.o_z_stream__msg) = true) by (vm_compute; reflexivity). apply Z.leb_le in MO0.
        assert (FST : ((addr! (AddrPS.d_stdout__buf + 0x8)) + 1024 <=? AddrPS.img_hi) = true) by (vm_compute; reflexivity). apply Z.leb_le in FST.
        assert (FST2 : (AddrPS.img_lo <=? AddrPS.d___stdout_FILE) = true) by (vm_compute; reflexivity). apply Z.leb_le in FST2.
        assert (FST3 : (AddrPS.img_lo <=? (addr! (AddrPS.d_stdout__buf + 0x8))) = true) by (vm_compute; reflexivity). apply Z.leb_le in FST3.
        assert (FST4 : (AddrPS.d___stdout_FILE + 232 <=? AddrPS.img_hi) = true) by (vm_compute; reflexivity). apply Z.leb_le in FST4.
        unfold S_V_OFF, S_DS_FRAME in *. clear - CE AL AH ALO BA1 BA2 BA3 BA4 BA5 MO MO0 FST FST2 FST3 FST4 MB. repeat split; lia. }
       
      assert (RCNZ : zr_rc zr <> 0) by (unfold Z_OK in RCN; exact RCN).
      rewrite (ret_pc_even S_A14_m.S_N14_RET_NOTE) by (unfold S_A14_m.S_N14_RET_NOTE; cbn; lia).
      apply PA_fr_lib.implM_prefix'.
      eapply (S_A14_m.n14_s4 _ (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) (zr_rc zr) wb (A + 16) (Z_to_bv 64 plz) m6 FR6 fc6);
        [exact RCR| intros X; exfalso; exact (RCNZ X)| intros _].
      apply evt_done.
      eapply implMD_bind.
      { eapply (NOTE_MSG librep hp LR_FRAME LR_VM TW F (ac_sp F - S_DS_FRAME) (PA_model.vnote_d true l1 d5) st6 m6 _ (zr_strm zr) (A + 16) ma []).
        - exact AOK.
        - exact MC6.
        - apply rw_cells_nil14S; unfold S_DS_FRAME; lia.
        - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
        - exact SPD16.
        - lia.
        - unfold S_DS_FRAME; lia.
        - exact MSGP.
        - exact MSG6.
        - clear - BA2; Z.div_mod_to_equations; lia.
        - clear - BA1; lia.
        - clear - CE BA4; lia.
        - exact OB6.
        - exact FRM6. }
      cbv beta. intros [] d8 st8 ms8 PO8.
      destruct PO8 as (j0 & j1 & j2 & ja0 & ja1 & ja2 & ja3 & ja4 & ja5 & ja6 & ja7 & j3 & j4 & j5 & j6 & FR8 & fc8 & m8 & -> & FRM8 & Ed8
                        & MC8 & FRc8 & PR68 & MU68 & WM68).
      cbn [snd] in Ed8, MC8. subst d8.
      set (l2 := note_msg_siteOS.nm_linePS (zr_strm zr)) in *.
      rewrite (ret_pc_even S_A14_m.S_N14_RET_MSG) by (unfold S_A14_m.S_N14_RET_MSG; cbn; lia).
      assert (LL2 : zlength l2 <= 239).
      { subst l2. unfold note_msg_siteOS.nm_linePS. destruct (zs_msg (zr_strm zr) =? _); [unfold zlength; cbn; clear; lia|].
        unfold zlength. rewrite length_firstn. clear; lia. }
      assert (MF08 : mf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS + 1 + 1) d (PA_model.vnote_d true l2 (PA_model.vnote_d true l1 d5))).
      { eapply mf_trans; [exact MF06| apply PA_model.vnote_d_mf; [exact LL2|]
                         | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS; clear; lia| clear; lia].
        pose proof (vw_cur _ (di_wf _ DI6)) as (_ & X & _). exact X. }
      assert (PR58 : presS F (winVS F) m5 m8) by (eapply PA_fr_lib.presS_trans; [exact PR56| exact PR68]).
       
      apply implMD_ret. apply PA_fr_lib.implM_prefix' || idtac.
      eapply (S_A14_m.n14_s5 _ m8 FR8 fc8).
      apply evt_done. cbn [fst snd].
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM8|]. split; [unfold DSL_LIBERR; lia|]. split; [eexists; exact MC8|].
      split.
      { eapply PA_hnO.rw_cells_presS_keepO; [exact SV5| exact PR58| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia| |].
        - rewrite cells_size_map_C8_14S, LSV. unfold S_DS_SAVES_OFF, S_DS_FRAME. lia.
        - intros a Ha X. unfold winVS, S_V_OFF in X. rewrite cells_size_map_C8_14S, LSV in Ha. unfold S_DS_SAVES_OFF, S_DS_FRAME in Ha. lia. }
      split.
      { eapply PA_hnO.rw_cells_presS_keepO; [exact LOC5| exact PR58| lia| cbn; unfold S_DS_FRAME; lia|].
        intros a Ha X. unfold winVS, S_V_OFF in X. cbn in Ha. unfold S_DS_FRAME in Ha. lia. }
      split.
      { eapply PA_fr_lib.presS_trans; [exact PR05|]. eapply P_fr_lib.presS_mono; [| exact PR58]. intros a X. left. exact X. }
      eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS; lia].
  Qed.
End ArmS14.
