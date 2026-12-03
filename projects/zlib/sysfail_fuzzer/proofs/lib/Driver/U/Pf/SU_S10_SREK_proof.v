(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes Frame Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib SFModel Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_fmts Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles Stdio_kit F_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_kit RDriver_iface RDriver_ctx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_pop_arg F_snfile F_vsnprintf F_snprintf Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import F_fwrite_so F_fwrite_so_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import towrite_proof_r2 towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DriverD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU SUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_fr_lib P_fr_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S10_SRE SU_S10_SRE_S0_proof SU_S10_SRE_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S10_SREK.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma astr_imgK : SU_SC_ASTR + 40001 <= AddrUS.img_hi.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma astr_disjK : forall a b, (Z.leb (SU_SC_ASTR + 40001) a || Z.leb b SU_SC_ASTR)%bool = true ->
  SU_SC_ASTR + 40001 <= a \/ b <= SU_SC_ASTR.
Proof. intros a b H. apply orb_true_iff in H. destruct H as [H|H]; apply Z.leb_le in H; lia. Qed.
Lemma DSTD1K : (Z.leb (SU_SC_ASTR + 40001) RSTDOUT || Z.leb (RSTDOUT + 232) SU_SC_ASTR)%bool = true.
Proof. vm_compute. reflexivity. Qed.
Lemma DSTD2K : (Z.leb (SU_SC_ASTR + 40001) RSTDOUT_BUF || Z.leb (RSTDOUT_BUF + 1024) SU_SC_ASTR)%bool = true.
Proof. vm_compute. reflexivity. Qed.

Section FragsSREKSUproof.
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
   

  #[local] Abbreviation TGT := (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).


  Theorem frag_S0_keep_proofSU : frag_S0_keep_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp.
  Proof using zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp.
    unfold frag_S0_keep_stmtSU. intros F K d st m s sv rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 FR fc
      SP FP SPR SL DC DI RR FRM.
    destruct FP as (c & V & REL & WF & ARR & HP & S0 & BASE).
    pose proof BASE as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & BRK & MEMI & ST & AUX).
    pose proof SP as (AOK & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    assert (GT : AddrUS.img_hi <= ac_lo F) by (clear - AL CE; cbn in *; lia).
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in AAB, ALO.
    pose proof SL as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
    pose proof SPR as ((scr & SCR) & BD & (line & LINE) & SAV).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (RHEAP_ssp _ _ _ HP) as SSP.
    unfold SU_S_OFF, SU_SAVES_OFF in SAV, LINE.
    unfold lregsSU.
     
    unfold summaryD. apply implMD_modify_bind. apply implM_getD. unfold emit_raw. apply implMD_modify_bind. unfold emitD.
    set (d2 := sd_live (sd_arena d []) 0).
     
    pose proof (s0_boundsSU d WF) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
    assert (B0 : 0 <= rep < 2^32) by (clear - RR KR; lia).
    assert (VR : s0_rangesSU c) by (unfold s0_rangesSU; rewrite E12, E13, E14, E15, E18, E19, E22, E24; repeat split; lia).
    pose proof (line_summary (DslBytes.s "zlib-sysfail"%string) rep (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_n_chk d) (d_n_fail d) (d_out_bytes d) (d_digest d)
                  ltac:(cbn; discriminate) B0 B1 B2 B3 B4 B5 B6 B7 B8) as [ps [PP CAT]].
    assert (SLD : summary_lineD TGT rep d2 = firstn 239 (concat ps)).
    { unfold summary_lineD. subst d2. dvcbn. rewrite KitFacts.ltakeN_firstn. rewrite CAT. reflexivity. }
    rewrite SLD.
    pose proof (printf_pieces_length _ _ _ _ PP) as ER. rewrite CAT in ER.
    assert (LNZ : 1 <= zlength (concat ps) < 2^31).
    { rewrite CAT. pose proof (udecZ_length rep). pose proof (udecZ_length (d_steps d)). pose proof (udecZ_length (d_n_ok d)). pose proof (udecZ_length (d_n_liberr d)).
      pose proof (udecZ_length (d_n_skip d)). pose proof (udecZ_length (d_n_chk d)). pose proof (udecZ_length (d_n_fail d)). pose proof (udecZ_length (d_out_bytes d)).
      pose proof (hex16_length (d_digest d)). unfold zlength. rewrite !length_app. cbn [length DslBytes.s]. lia. }
    assert (BYc : Forall (fun c => 0 <= c < 256) (concat ps)).
    { rewrite CAT. repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_hex16| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]. }
    eapply implMD_liftP.
    { eapply implM_keeps with (f := ps_heap); [| apply stdout_fwritex_k; intros; reflexivity].
      eapply (tr_S0SU (ac_sp F) (ac_lo F) (ps_af s) rep (ac_k F) c st CAN scr line ps _ m FR fc);
        [ exact GT | lia | unfold SU_TR_FRAME; lia | exact A16 | exact V | exact VR | exact B0
        | exact SCR | exact BD | exact LINE
        | unfold s0_argsSU; rewrite E12, E13, E14, E15, E18, E19, E22, E24; exact PP
        | exact LNZ | exact BYc | exact ST | exact SO | exact SSP | exact UP | exact MEMI | exact FRM ]. }
    cbv beta. intros [] st2 ms2 [PO HEQ].
    destruct PO as (y1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & scr' & line' & m' & -> & FRM' & MU & WM & MI' & ST' & V' & SCR' & BD' & LINE' & SO' & SSP' & UP').
    apply evt_done.
    exists y1, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [rewrite N2; reflexivity|]. split; [exact FRM'|].
    assert (WN : wnote [(ac_lo F, ac_sp F); (ac_sp F, ac_sp F + 40); (ac_sp F + 192, ac_sp F + 432); (ac_sp F + 608, ac_sp F + 624); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]
                        (ac_lo F) (ac_sp F + 1184)) by (apply wnote_s0SU; clear - ALO; lia).
    split; [| split; [| split]].
    -  
      split; [| subst d2; dvcbn; split; reflexivity].
      eapply (freed_reframe_noteSU hp F d _ st st2 m m' _ c (s0_vmcSU c));
        try first [exact V| exact REL| exact WF| exact HP| exact S0| exact BASE| exact AOK| exact MU| exact WM| exact WN| exact MI'| exact ST'| exact SO'| exact HEQ| exact V'].
      + subst d2. pose proof REL as RL. unfold vm_rel, s0_vmcSU in RL |- *. dvcbn_in RL. dvcbn.
        repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity.
      + subst d2. destruct WF; constructor; dvcbn; try assumption; try lia.
      + unfold s0_vmcSU. dvcbn. lia.
      + subst d2. reflexivity.
      + subst d2. reflexivity.
      + subst d2. reflexivity.
      + subst d2. reflexivity.
      + subst d2. reflexivity.
    -  
      unfold sprivSU, SU_S_OFF, SU_SAVES_OFF.
      split; [exists scr'; exact SCR'|].
      split; [exact BD'|].
      split; [exists line'; exact LINE'|].
      eapply rw_cells_transport; [exact SAV| exact MU| exact WM| cbn; lia].
    - refine (presSU_of_munch_note F st [] m m' _ _ CE _ MU WM _); [rewrite app_nil_r; exact HP| clear - ALO; lia|].
      apply wnote_s0SU; unfold SU_TR_FRAME; clear - ALO; lia.
    -  
      intros (saK & CK & AOKK). exists saK. split; [| exact AOKK].
      pose proof astr_imgK as AIK. pose proof (astr_disjK _ _ DSTD1K) as D1. pose proof (astr_disjK _ _ DSTD2K) as D2.
      assert (SZ : Z.of_nat (cells_size [CB 40001 saK]) = 40001) by (vm_compute; reflexivity).
      set (SA := SU_SC_ASTR) in *. clearbody SA.
      eapply rw_cells_transport; [exact CK| exact MU| exact WM|]. rewrite SZ. cbn.
      clear - AIK D1 D2 GT ALO. lia.
  Qed.


  Theorem frag_RE_keep_proofSU : frag_RE_keep_stmtSU hp.
  Proof using hp.
    unfold frag_RE_keep_stmtSU. intros F K d st m s sv rep any_failed x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 FR fc
      SP SU SPR SL FL DC RR.
    destruct SU as ((c & V & REL & WF & ARR & HP & S0 & BASE) & DA & DL).
    pose proof SP as (AOK & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof stdout_belowRE as SB.
     
    assert (GT : AddrUS.img_hi <= ac_lo F) by (clear -AL CE; cbn in *; lia).
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in ALO, AAB |- *.
    pose proof SL as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
    pose proof SPR as ((scr & SCR) & BD & (line & LINE) & SAV).
     
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EF & _).
    assert (FW : zi31 (mv_failed c)) by (rewrite EF; unfold zi31, zb; destruct (d_failed d); lia).
    assert (RK : k_repeats K = Z.land (pk_c0 (ac_k F)) 3 + 1) by (rewrite <- N6; reflexivity).
    assert (CB : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      by (destruct BASE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CB & _); exact CB).
     
    assert (POST : forall (m' : mem),
      SUCONSTS m' (ac_sp F) (ac_k F) (flag_orRE (mv_failed c) (ps_af s)) ->
      munch [(ac_sp F + 72, ac_sp F + 80)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
      RepHeadPSU F d st m' /\ sprivSU F (PSLSU (flag_orRE (mv_failed c) (ps_af s))) sv m'
      /\ slots_invSU F K (PSLSU (flag_orRE (mv_failed c) (ps_af s)))
      /\ flags_slotsSU (PSLSU (flag_orRE (mv_failed c) (ps_af s))) (any_failed || d_failed d) /\ presSU F (winSpSU F) m m'
      /\ (astr_okSU m -> astr_okSU m')).
    { intros m' BD' MU WM MI'.
      assert (WN : wnote [(ac_sp F + 72, ac_sp F + 80)] (ac_lo F) (ac_sp F + 1184)) by (unfold wnote; repeat constructor; cbn; lia).
      assert (TR : forall A cs, rw_cells psegsUS m A cs -> (A + Z.of_nat (cells_size cs) <= ac_sp F + 72 \/ ac_sp F + 80 <= A) -> rw_cells psegsUS m' A cs)
        by (intros A cs H D; eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; lia]).
      assert (ST' : stk psegsUS m' (ac_lo F) (ac_sp F)).
      { destruct BASE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST & _).
        eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]. }
      assert (SO' : stdout_file m' (ps_so st)).
      { destruct BASE as (_ & SO & _). destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
        exists flags, mode, tail, bufbytes. split; [apply TR; [exact F1| cbn; lia]|]. split; [exact F2|]. split; [apply TR; [exact F3| cbn; lia]| auto]. }
      split; [| split; [| split; [| split; [| split]]]].
      - split; [| split; [| split]].
        + exists (vcells c). split.
          * unfold VAT in V. apply TR; [exact V| rewrite vcells_size; unfold VSIZE, SU_V_OFF; lia].
          * apply Nat2Z.inj. rewrite vcells_size. reflexivity.
        + eapply statics0SU_frame_note; [exact S0| exact MU| exact WM| exact WN| exact GT].
        + eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor; [left; cbn; lia| constructor].
        + eapply BasePSU_frame_note; [exact AOK| exact BASE| exact HP| exact MU| exact WM| exact WN| exact MI'| exact ST'| exact SO'| exact CB].
      - split; [exists scr; apply TR; [exact SCR| cbn; lia]|].
        split; [exact BD'|].
        split; [exists line; apply TR; [exact LINE| cbn; unfold SU_S_OFF; lia]|].
        apply TR; [exact SAV| unfold SU_SAVES_OFF; lia].
      - exact SL.
      - unfold flags_slotsSU, flag_orRE in *. cbn [ps_af]. rewrite EF, FL.
        destruct (d_failed d); destruct any_failed; reflexivity.
      - eapply (presSU_of_munch_note F st []); [rewrite app_nil_r; exact HP| lia| lia| exact MU| exact WM| unfold SU_TR_FRAME; exact WN].
      -  
        intros (saK & CK & AOKK). exists saK. split; [| exact AOKK].
        pose proof astr_imgK as AIK.
        apply TR; [exact CK|]. replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity).
        left. clear - AIK GT ALO. lia. }
    unfold lregsSU, hregsSU, KLink.wz.
    assert (MEMI : mem_inv psegsUS m) by (destruct BASE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _); exact MEMI).
    assert (RR3 : 0 <= rep <= 3) by lia.
    assert (SPB : ac_sp F + SU_TR_FRAME <= 2^64) by (unfold SU_TR_FRAME; lia).
    assert (IMG : AddrUS.img_hi <= ac_sp F) by lia.
    apply (tr_RESU _ (ac_sp F) (ps_af s) rep (ac_k F) c m FR fc
             _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ IMG SPB RR3 N1 V FW BD MEMI).
    all: intros m' HR BD' MU WM MI'; apply evt_done.
    all: destruct (POST m' BD' MU WM MI') as (P1 & P2 & P3 & P4 & P5 & P6).
    all: exists m', (PSLSU (flag_orRE (mv_failed c) (ps_af s))).
    all: refine (conj _ (conj P1 (conj P2 (conj P3 (conj P4 (conj P5 P6)))))).
    - replace (Z.land (pk_c0 (ac_k F)) 3) with (k_repeats K - 1) by lia.
      destruct (Z.eqb_spec (rep + 1) (k_repeats K)) as [E|E]; [lia| reflexivity].
    - replace (Z.land (pk_c0 (ac_k F)) 3) with (k_repeats K - 1) by lia.
      destruct (Z.eqb_spec (rep + 1) (k_repeats K)) as [E|E]; [reflexivity| lia].
  Qed.
End FragsSREKSUproof.
