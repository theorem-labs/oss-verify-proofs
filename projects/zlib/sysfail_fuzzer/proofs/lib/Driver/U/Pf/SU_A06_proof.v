(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift BlkDef BlkWantS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A6_line.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmBudKSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import stage_consts_r2 stage_sitePSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require towrite_proof_r2 towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A06_walk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A06.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import want_def_site_stmtOSU deflateSetDictionary_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_siteGSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma S6_ENTRY_arm : S6_ENTRY = SU_ARM_ENTRY 6.
Proof. vm_compute. reflexivity. Qed.
Lemma S6_EXIT_depi : S6_EXIT = SU_DEPI.
Proof. reflexivity. Qed.
Lemma sc_dict_statics6 : AddrUS.d_sc_dict = PDSL_STATICS + 24.
Proof. vm_compute. reflexivity. Qed.

 
Lemma cs_mapC8_6 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.
Lemma presSU_mono6 : forall {rc : runConstT} F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presSU F W m m' -> presSU F W' m m'.
Proof.
  intros rc F W W' m m' HW P a Ha HC. apply P; [exact Ha|].
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply HW; exact X]| right; exact HC].
Qed.
Lemma hstore_mf0_6 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma mod64_mod32_6 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Ltac li6 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_6].

 
Definition sdict_line6 (n rcx adler : Z) : list Z :=
  s"def_setdict n=" ++ udecZ n ++ s" rc=" ++ sdecZ rcx ++ s" adler=" ++ DslZlib.hex8 adler ++ nl.
 
Lemma hexdigits_aux_length6 : forall f v acc, (length (DslZlib.hexdigits_aux f v acc) <= f + length acc)%nat.
Proof. induction f as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [lia|]. destruct (v =? 0); [lia|]. etransitivity; [apply IH|]. cbn. lia. Qed.
Lemma bytes_ok_hexdigits_aux6 : forall f v acc, KitFacts.bytes_ok acc -> KitFacts.bytes_ok (DslZlib.hexdigits_aux f v acc).
Proof.
  induction f as [|f IH]; intros v acc H; cbn [DslZlib.hexdigits_aux]; [exact H|]. destruct (v =? 0); [exact H|].
  apply IH. constructor; [apply hexdigit_range; apply land15_range| exact H].
Qed.
Lemma hexw_length6 : forall w v, (w <= 20)%nat -> (w <= length (DslZlib.hexw w v) <= 20)%nat.
Proof.
  intros w v Hw. unfold DslZlib.hexw. cbv zeta. rewrite length_app, repeatN_repeat, repeat_length, Nnat.Nat2N.id.
  pose proof (hexdigits_aux_length6 20 v []) as L. cbn [length Nat.add] in L. lia.
Qed.
Lemma bytes_ok_hexw6 : forall w v, KitFacts.bytes_ok (DslZlib.hexw w v).
Proof.
  intros w v. unfold DslZlib.hexw. cbv zeta. apply bytes_ok_app; [| apply bytes_ok_hexdigits_aux6; apply bytes_ok_nil].
  rewrite repeatN_repeat. apply ByteFacts.bytes_ok_repeat. lia.
Qed.
Lemma sdict_line6_len : forall n rcx adler, 1 <= zlength (sdict_line6 n rcx adler) <= 239.
Proof.
  intros n rcx adler. unfold sdict_line6, zlength, nl, DslZlib.hex8. cbv delta [DslBytes.byte].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.udecZ_length n) as L1. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length rcx) as L2. pose proof (hexw_length6 8 adler ltac:(lia)) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (udecZ n). generalize dependent (sdecZ rcx). generalize dependent (DslZlib.hexw 8 adler). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma sdict_line6_bytes : forall n rcx adler, Forall (fun ch => 0 <= ch < 256) (sdict_line6 n rcx adler).
Proof.
  intros. unfold sdict_line6, nl, DslZlib.hex8.
  repeat first [apply bytes_ok_hexw6| apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.



Lemma implMD_bind_and : forall {A B} (mm : DslMonad.MD PState bptr DslZlibS.zt DslZlibS.zobj A)
    (f : A -> DslMonad.MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q1 (P : A * DS -> Prop) Q ms,
  implM psegsUS (mm d) st Q1 ms ->
  tall (fun p : (A * DS) * PState => P (fst p)) (mm d st) ->
  (forall a d' s' ms', Q1 (a, d') s' ms' -> P (a, d') -> implM psegsUS (f a d') s' Q ms') ->
  implM psegsUS (bindD mm f d) st Q ms.
Proof.
  intros A B mm f d st Q1 P Q ms H T K.
  eapply implMD_bind; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.implM_tall_and psegsUS _ st Q1 (fun p => P (fst p)) ms H T)|].
  intros a d' s' ms' [H1 H2]. exact (K a d' s' ms' H1 H2).
Qed.

Section Arm6SU.
  Context {rc : runConstT}.
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable GZCLOSE_STACK_SU : Z.    
   
  Variable PS6 : DS -> Prop.
  #[local] Abbreviation KD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
   
  Hypothesis KILL : KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU.
  Hypothesis HPUT : hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawSU librep.
   
  Hypothesis GZS_LE : 0 <= GZCLOSE_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
   
  Hypothesis Z6S : zstepS 6%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_setdict raw_malloc raw_free ps_so set_so_ps.
  Hypothesis MPS6 : forall F d s m, MemInvSU librep hp F d s m -> PS6 d.
  Hypothesis BK6S : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd PS6 6%N.
  Hypothesis BKK6S : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd PS6 6%N.
   
  Hypothesis WD : want_def_site_stmtOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis STAGE : stage_sitePSU_stmt librep hp.
  Hypothesis DSD : deflateSetDictionary_siteOSU_body librep hp.
  Hypothesis NOTE : note_siteGSU_stmt.

  

  Theorem setdict6_SU_A : ArmBudKSU.arm_stmtSUxK zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 6%N.
  Proof using rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv gz_whinv
    librep hp GZCLOSE_STACK_SU LR_FRAME LR_VM KILL HPUT LR_HP_NZ LR_FA_READY GZS_LE Z6S WD STAGE DSD NOTE.
    unfold ArmBudKSU.arm_stmtSUxK.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB0 LSV SVC LOC -> -> FC FS GZR XK KD0.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & C6B & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZB).
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL.
    pose proof ROOM as (RM1 & RM2 & RM3).
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (ESPD : SPD + SU_DS_FRAME = ac_sp F) by (subst SPD; lia).
    set (frame := CB 248 loc :: map C8 sv).
    assert (FRM : rw_cells psegsUS m SPD frame).
    { subst frame. change (CB 248 loc :: map C8 sv) with ([CB 248 loc] ++ map C8 sv).
      apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact LOC|]. exact SVC. }
    assert (FRS : Z.of_nat (cells_size frame) = SU_DS_FRAME).
    { subst frame. cbn [cells_size csize]. rewrite cs_mapC8_6, LSV. reflexivity. }
     
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 6%N d) with (zstepS 6%N d).
    rewrite Z6S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_setdict.
    rewrite <- S6_ENTRY_arm. unfold wz in *.
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (ss6_s0 _ SPD m FR fc).
    apply evt_done.
    eapply (implMD_bind_and _ _ _ _ _ (fun r => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk (snd r) /\ BlkWantS.WK (fst r))).
    { assert (WDD : WD_DEPTH_SU GZCLOSE_STACK_SU <= 65536).    
      { pose proof GZS_LE as G. unfold GzCloseS.GZCLOSE_STACK_S in G.
        unfold WD_DEPTH_SU, WD_FRAME_SU, HPUT_DEPTH_SU, KILL_STACK_SU.
        lazymatch goal with |- context [Z.max SU_VNOTE_DEPTH ?e] =>
          assert (CV : (Z.max SU_VNOTE_DEPTH e <=? 16384) = true) by (vm_compute; reflexivity) end.
        apply Z.leb_le in CV. lia. }
      eapply (WD KILL HPUT LR_HP_NZ LR_FA_READY F SPD frame d st m c 0).
      all: first [ exact AOK | exact MI | exact FRM | exact DI | exact FC | exact RM1
                 | exact (proj2 (proj2 XK))
                 | (unfold GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; clear - RM2; lia)
                 | (left; reflexivity)
                 | (rewrite FRS; unfold SU_DS_FRAME in *; lia)
                 | (unfold SPD, SU_DS_FRAME; clear - A16; lia)
                 | (unfold SPD; lia)
                 | (unfold ARM_STACK_SU in *; lia)
                 | (unfold ZD_TICKS_SU, ARM_TICKS_MAX in *; lia)
                 | (unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia)
                 | (idtac "UNSOLVED-WD"; match goal with |- ?G => idtac G end; fail 1) ]. }
    {  
      exact (BlkWantS.dT_want_def_blk raw_malloc raw_free ps_so set_so_ps d st KD0). }
    cbv beta. intros w d2 st2 ms2 PO2 [KD2 WK2]. cbn [fst snd] in KD2, WK2.
    destruct PO2 as (u0 & u1 & u2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & c2 & pv & -> & FC2 & MC2 & FRM2
                     & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even S6_RET_WD) by (unfold S6_RET_WD; cbn; lia).
     
    unfold DslPrimD.tget. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    unfold wz in *.
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & C6B2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2
                       & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZB2).
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_; _] _) SCC) as [_ SCC34]. cbn [cells_size csize Nat.add] in SCC34.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC34) as [SD24 _]. cbn [cells_size csize Nat.add] in SD24.
    replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24 by lia.
    clear SCC34.
    lazymatch type of ELA with _ = _ ++ [_; (p3, A3, ?t3); _; _] => set (T3S := t3) in ELA end.
    assert (IN3L : In (p3, A3, T3S) (ac_lb F ++ LA2 ++ LBL2)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN3L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    pose proof (@ATOP_hi rc) as AH.
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (SDD : rw_cells psegsUS m2 AddrUS.d_sc_dict [C8 (Z_to_bv 64 (A3 + 16))]) by (rewrite sc_dict_statics6; exact SD24).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (ss6_s1 _ SPD pv (A3 + 16) m2 FR2 fc2); [exact PVR| clear - Y1 Y4 AH; lia| exact MEMI2| exact SDD| | |].
    -  
      intros PV0.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; clear - X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done.
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) FRM2) as [LO2 SV2]. cbn [cells_size csize Nat.add] in SV2.
      replace (SPD + Z.of_nat 248) with (SPD + SU_DS_SAVES_OFF) in SV2 by (unfold SU_DS_SAVES_OFF; lia).
      assert (PR02 : presSU F (winArmSU F) m m2).
      { eapply presSU_mono6; [| exact PR2]. intros a [X|[X _]]; [left; exact X| exfalso; apply X; reflexivity]. }
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| vm_compute; discriminate]).
      unfold arm_postSU. cbv beta iota.
      do 30 eexists. eexists.
      split; [reflexivity|].
      split; [exact FC2|].
      split; [unfold DSL_SKIP; lia|].
      split; [exists c2; exact MC2|].
      split; [exact SV2|].
      split; [exact LO2|].
      split; [exact PR02|].
      exact AF2.
    -  
      intros _ SZ. exfalso. clear - SZ Y1. lia.
    -  
      intros PNZ _.
      destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      rewrite T3. cbn [negb].
       
      eapply implMD_bind.
      { eapply (STAGE F d2 st2 m2 c2 SPD (A3 + 16) 2%nat K_RAW FR2 fc2).
        all: first [ exact AOK | exact MC2 | exact DI2
                   | (replace (PDSL_STATICS + 8 + 8 * Z.of_nat 2) with (PDSL_STATICS + 24) by lia; exact SD24)
                   | (left; reflexivity)
                   | (clear - Y1 Y4 AH; lia)
                   | lia
                   | (unfold STAGE_DEPTHP, ARM_STACK_SU in *; lia)
                   | (unfold SPD; lia)
                   | (unfold SPD, SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia)
                   | (idtac "UNSOLVED-STAGE"; match goal with |- ?G => idtac G end; fail 1) ]. }
      cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_postSU in PO3. cbv beta iota in PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3 & EH3 & EA3
                       & K23 & MF23 & DI3 & ILEN & IBY & DICTB3 & MU3 & WM3 & PR23).
      rewrite (ret_pc_even S6_RET_STAGE) by (unfold S6_RET_STAGE; cbn; lia).
      change (Z.of_N (scr_cap 2)) with 32768 in ILEN, MU3.
      assert (PWS3 : pws c3 = pws c2) by (unfold pws; rewrite EH3; reflexivity).
      pose proof K23 as (J3P & J3C & J3F & J3H & J3T & J3A & J3B & J3S & J3N & J3OB & J3OW & J3DG & J3TE).
      set (nst := zlength inb) in *.
      assert (NR : 0 <= nst <= 32768) by (subst nst; pose proof (zlength_nonneg' inb); lia).
      assert (FRM3 : rw_cells psegsUS m3 SPD frame).
      { eapply rw_cells_transport; [exact FRM2| exact MU3| exact WM3|]. rewrite FRS. cbn [disjoint_from].
        unfold STAGE_DEPTHP, SU_V_OFF in *. unfold SPD in *. clear - Y1 Y4 AH ALO ALS AL. unfold SU_DS_FRAME, ARM_STACK_SU in *. lia. }
      assert (SDm3 : rw_cells psegsUS m3 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
      { eapply rw_cells_transport; [exact SD24| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize].
        unfold STAGE_DEPTHP, SU_V_OFF, PDSL_STATICS in *. unfold SPD in *. clear - Y1 Y2 Y3 Y4 Y5 AH ALO ALS AL.
        unfold SU_DS_FRAME, ARM_STACK_SU in *. lia. }
      assert (SDDm3 : rw_cells psegsUS m3 AddrUS.d_sc_dict [C8 (Z_to_bv 64 (A3 + 16))]) by (rewrite sc_dict_statics6; exact SDm3).
      pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & C6B3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3
                         & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GZB3).
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}) by (rewrite J3H; exact NTH).
      assert (PWSL3 : nthN slot (pws c3) 0 = pv) by (rewrite PWS3; exact PWSL).
      assert (KD3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk d3) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk_eqh d2 d3 KD2 J3H).
      assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF23); pose proof (mf_fe _ _ _ MF23); lia).
       
      lazymatch goal with |- context [Api14.deflateSetDictionary14_m ?a ?b ?cc] =>
        destruct (Api14.deflateSetDictionary14_m a b cc) as [ds' zr] eqn:ER end.
       
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (ss6_s2 _ SPD pv (A3 + 16) nst m3 FR2 fc2); [exact PVR| clear - Y1 Y4 AH; lia| exact NR| exact MEMI3| exact SDDm3|].
      rewrite <- PWSL3.
      eapply evt_cut.
      { subst nst.
        eapply (DSD F SPD d3 st2 m3 c3 slot hnv z ds (A3 + 16) inb frame).
        all: first [ exact AOK | exact MC3 | exact DI3 | exact KD3 | exact FRM3 | exact SLT | exact NTH3 | exact SDm3 | exact DICTB3
                   | exact IBY | exact FC2
                   | (rewrite FRS; unfold SU_DS_FRAME in *; lia)
                   | (unfold SPD, SU_DS_FRAME; clear - A16; lia)
                   | (unfold SPD; lia)
                   | (unfold DSD_DEPTH_SU, ARM_STACK_SU in *; lia)
                   | (unfold S6_RET_DSD; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity)
                   | lia
                   | (idtac "UNSOLVED-DSD"; match goal with |- ?G => idtac G end; fail 1) ]. }
      intros ms4 PO4. rewrite ER in PO4. cbv beta iota in PO4. unfold dsetdict_postOSU in PO4.
      destruct PO4 as (w0 & w1 & w2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & w3 & w4 & w5 & w6 & FR4 & fc4 & m4
                       & -> & FC4 & RCR & MC4 & FRM4 & PR34 & ADL & ADR & PV8).
      set (rcv := zr_rc zr) in *.
      rewrite PWSL3 in ADL, PV8 |- *.
      apply evt_done. cbv beta iota.
      rewrite (ret_pc_even S6_RET_DSD) by (unfold S6_RET_DSD; cbn; lia).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_modify_bind.
      set (e' := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |}) in *.
      set (d5 := sd_h d3 (set_nthN slot (d_h d3) e')) in *.
      assert (MF05 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0) d d5).
      { eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF23| |]| subst d5; eapply hstore_mf0_6; exact MF23| |].
        all: first [lia | (unfold GzCloseM.GZCLOSE_TICKS_S; lia)]. }
      assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF05); pose proof (mf_fe _ _ _ MF05); lia).
      assert (OB5 : d_out_bytes d5 + 239 * 2 < 2^63).
      { pose proof (mf_out_bytes _ _ _ MF05) as OBX. unfold ARM_OUT_MAX, ARM_NOTES_MAX, GzCloseM.GZCLOSE_TICKS_S in *. lia. }
       
      pose proof MC4 as (LA4 & LBL4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI4 & _ & _ & _).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (ss6_s3 _ SPD pv (Z_to_bv 64 nst) (Z_to_bv 64 rcv) (Z_to_bv 64 (zs_adler (zr_strm zr))) m4 FR4 fc4);
        [exact PVR| exact PV8| exact MEMI4| exact ADL|].
      apply evt_done.
      assert (NRU : 0 <= nst < 2^64) by lia.
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.towrite_proof_r2_proof.towrite_proof_r2 F SPD d5 st2 m4 c3 ZF_def_setdict_n
                  (sdict_line6 nst rcv (zs_adler (zr_strm zr))) [PA_lu nst; PA_i rcv; PA_lu (zs_adler (zr_strm zr))] AddrUS.a_dsl_step_38 [] frame);
          [ exact AOK
          | exact MC4
          | exact FRM4
          | rewrite FRS; unfold SU_DS_FRAME in *; lia
          | unfold SPD, SU_DS_FRAME; clear - A16; lia
          | unfold SPD; lia
          | unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia
          | cbn [u64s map app concat]; apply bytes_at_nil; unfold SPD, SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; split; [split; [exact NRU| apply unsigned_lit; exact NRU]|];
            split; [li6 RCR|]; split; [split; [exact ADR| apply unsigned_lit; exact ADR]| exact I]
          | unfold sdict_line6, nl; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp.A6_line.zline_def_setdict; [exact NRU| exact RCR| exact ADR]
          | vm_compute; reflexivity
          | apply sdict_line6_len
          | apply sdict_line6_bytes
          | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SPD, SU_DS_FRAME; lia
          | lia
          | exact FC4 ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0 & o1 & o2 & p0 & p1' & p2' & p3' & p4' & p5' & p6' & p7' & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FC6 & Ed6
                       & MC6 & FRM6 & PR46 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
      set (l1 := sdict_line6 nst rcv (zs_adler (zr_strm zr))) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply sdict_line6_len).
      assert (MF56 : mf 1 d5 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5)) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [lia| exact PC5]).
      set (d6 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d5) in *.
      rewrite (ret_pc_even S6_RET_NOTE) by (unfold S6_RET_NOTE; cbn; lia).
       
      assert (PR06 : presSU F (winArmSU F) m m6).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| eapply presSU_mono6; [| exact PR46]; intros a X; left; exact X].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| eapply presSU_mono6; [| exact PR34]; intros a X; left; exact X].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| eapply presSU_mono6; [| exact PR23]; intros a X; left; exact X].
        eapply presSU_mono6; [| exact PR2]. intros a [X|[X _]]; [left; exact X| exfalso; apply X; reflexivity]. }
      assert (MF06 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0 + 1) d d6).
      { eapply mf_trans; [exact MF05| exact MF56| |]. all: first [lia | (unfold GzCloseM.GZCLOSE_TICKS_S; lia)]. }
      assert (AF6 : arm_frame d d6) by (eapply mf_arm_frame; [exact MF06| vm_compute; discriminate]).
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) FRM6) as [LO6 SV6]. cbn [cells_size csize Nat.add] in SV6.
      replace (SPD + Z.of_nat 248) with (SPD + SU_DS_SAVES_OFF) in SV6 by (unfold SU_DS_SAVES_OFF; lia).
       
      apply implMD_ret.
      eapply (ss6_s4 _ SPD rcv m6 FR6 fc6); [exact RCR|].
      replace (if rcv =? 0 then 0 else 1) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ; reflexivity).
      apply evt_done.
      unfold arm_postSU. cbv beta iota.
      do 30 eexists. eexists.
      split; [reflexivity|].
      split; [exact FC6|].
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ; destruct (rcv =? Z_OK); cbv [DSL_OK DSL_LIBERR]; lia|].
      split; [eexists; exact MC6|].
      split; [exact SV6|].
      split; [exact LO6|].
      split; [exact PR06|].
      exact AF6.
  Qed.

   
  Theorem SU_A06_proof : SU_A06.SU_A06_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv gz_whinv
    librep hp GZCLOSE_STACK_SU PS6 LR_FRAME LR_VM KILL HPUT LR_HP_NZ LR_FA_READY GZS_LE Z6S MPS6 BK6S BKK6S WD STAGE DSD NOTE.
    unfold SU_A06.SU_A06_stmt.
    exact (ArmBudKSU.arm_stmtSUxB_ofK zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp PS6 6%N MPS6
             setdict6_SU_A BK6S BKK6S).
  Qed.
End Arm6SU.
