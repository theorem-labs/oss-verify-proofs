(* SPDX-License-Identifier: MIT *)
From Stdlib Require String.
Import (notations) String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA DslZlibDS HdropModelS GzBoundS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DispatchSA kill_stmtSA GzFreeRouteKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA A_nsiteS A_rkzsiteS RuntimeInsertionA RuntimeRawBufferA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA BlkFactsKA AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A27_H SU_A27_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A27_s2_stmt SA_A27_s7_stmt SA_A27_s8_stmt SA_A27_s7 SA_A27_s8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ModelFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A27_lib SA_A27_tail_stmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Notation wz z := (Z_to_bv 64 z).

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_zfmts.
Definition fmt27A : list Z := Printf_zfmts.ZF_mutate_kind.

Section TailPf27.
  Context {rc : runConstT}.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable GZCLOSE_STACK_SA : Z.
  Variable RESV : list (Z * Z).
  Variable exit_kitA : mem -> Prop.

   
   
  Hypothesis NOTEG : SA_A27_tail_stmt.NOTEG27 hp AI.
  Hypothesis REPG : SA_A27_tail_stmt.REPG27 hp AI.
  Hypothesis HINSG : SA_A27_tail_stmt.HINS27 zkill_def zkill_inf zkill_gz librep hp AI GZCLOSE_STACK_SA RESV exit_kitA.
   
  Hypothesis LIBL : LibRepA.lib_lawsA librep hp.
  Hypothesis LRFILE : LibRepA.lr_file_stmtA librep.
  Hypothesis KVIEW : RuntimeRawBufferA.KILL_VIEW_A exit_kitA zkill_def zkill_inf zkill_gz librep hp AI GZCLOSE_STACK_SA RESV.
   
  Hypothesis ROOM27 : Z.max kill_stmtSA.KILL_STACK_SA GZCLOSE_STACK_SA + 64 <= ARM_STACK_A - SA_DS_FRAME.
  

  Hypothesis XKKEEP27 : DispatchSA.EXIT_KIT_KEEP_lawA AI exit_kitA.
  Hypothesis XKLOC27 : forall m : mem, exit_kitA m -> kill_stmtSA.LOCALE_OK_SA m.

   
  Lemma implMDA_bindD27 : forall {X Y} RNG (ma : MD PStateA aptrA zt zobj X) (f : X -> MD PStateA aptrA zt zobj Y) (d : DS) s
      (Q1 : X * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof using Type.
    clear NOTEG REPG HINSG LIBL LRFILE KVIEW ROOM27 XKKEEP27 XKLOC27 GZCLOSE_STACK_SA.
    intros X Y RNG ma f d s Q1 Q ms H K. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.

   
   
  Lemma presFA_mono27 : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) ->
    presFA AI F W m m' -> presFA AI F W' m m'.
  Proof using Type.
    clear NOTEG REPG HINSG LIBL LRFILE KVIEW ROOM27 XKKEEP27 XKLOC27 GZCLOSE_STACK_SA.
    intros F W W' m m' HW P. unfold presFA in *. intros a Ha HC. apply P; [exact Ha|]. unfold aclientA in *.
    first [ solve [ destruct HC as [[H1 H2]|[H|[(b & Hb & Hr & H2)|[[H1 H2]|(a' & H1 & H2 & H3)]]]];
                    [ left; split; [exact H1| intros X; apply H2, HW, X]
                    | right; left; exact H
                    | right; right; left; exists b; split; [exact Hb|]; split; [exact Hr| intros X; apply H2, HW, X]
                    | right; right; right; left; split; [exact H1| exact H2]
                    | right; right; right; right; exists a'; split; [exact H1|]; split; [intros X; apply H2, HW, X| exact H3] ] ] ].
  Qed.

   
  Lemma rw_cells_above27 : forall (m m' : mem) (sp A0 : Z) cs,
    (forall a, sp <= a < 2^64 -> m' (Mem.wa a) = m (Mem.wa a)) -> wmono psegsAS m m' -> 0 <= sp -> sp <= A0 ->
    rw_cells psegsAS m A0 cs -> rw_cells psegsAS m' A0 cs.
  Proof using Type.
    clear NOTEG REPG HINSG LIBL LRFILE KVIEW ROOM27 XKKEEP27 XKLOC27 GZCLOSE_STACK_SA.
    intros m m' sp A0 cs SAME WM S0 SA RW.
    first [ solve [ eapply (rw_cells_transport psegsAS [(0, sp)] m m' A0 cs RW); [| exact WM| cbn; split; [lia| exact I]];
                    intros x Hx; cbn in Hx; destruct Hx as [Hx _];
                    pose proof (bv_unsigned_in_range _ x) as R; unfold bv_modulus in R; cbn in R;
                    specialize (SAME (bv_unsigned x) ltac:(lia));
                    (unfold Mem.wa in SAME; rewrite Z_to_bv_bv_unsigned in SAME; exact SAME) ] ].
  Qed.

   
  Lemma vnote_mf27 : forall (l : list Z) (d : DS), 1 <= zlength l <= 239 -> d_pc d <= d_fe d ->
    ArmKitPA.mfSA 1 d (A_nsiteS.vnote_dA true l d).
  Proof using Type. intros l d L P. apply ModelFrameA.vnote_dA_mfA; [exact (proj2 L)|exact P]. Qed.

  Lemma vnote_dinv27 : forall (l : list Z) (d : DS), dinv d -> vm_wf (A_nsiteS.vnote_dA true l d) ->
    dinv (A_nsiteS.vnote_dA true l d).
  Proof using Type.
    clear NOTEG REPG HINSG LIBL LRFILE KVIEW ROOM27 XKKEEP27 XKLOC27 GZCLOSE_STACK_SA.
    intros l d [W L Ar H0 By Id]. unfold A_nsiteS.vnote_dA. cbv zeta.
    first [ solve [ destruct (d_terse d);
                    [| match goal with |- context [if ?c then _ else _] => destruct c end];
                    intros W'; constructor; cbn; assumption ]
          | solve [ destruct d; cbn in *; destruct d_terse;
                    [| match goal with |- context [if ?c then _ else _] => destruct c end];
                    intros W'; constructor; cbn; assumption ] ].
  Qed.

  Lemma u8_mf27 : forall d : DS, d_pc d <= d_fe d -> ArmKitPA.mfSA 0 d (snd (A_hsiteS.u8DA d)).
  Proof using Type.
    clear NOTEG REPG HINSG LIBL LRFILE KVIEW ROOM27 XKKEEP27 XKLOC27 GZCLOSE_STACK_SA.
    intros d P. unfold A_hsiteS.u8DA.
    first [ solve [ destruct (d_fe d <=? d_pc d) eqn:E; cbn [snd];
                    [ apply ArmKitPA.mf_reflA; lia
                    | apply Z.leb_gt in E; constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity) ] ]
          | solve [ destruct d; cbn in *; destruct (_ <=? _) eqn:E; cbn [snd];
                    [ apply ArmKitPA.mf_reflA; cbn; lia
                    | apply Z.leb_gt in E; constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity) ] ] ].
  Qed.

  Lemma sdh_mf27 : forall (d : DS) h, d_pc d <= d_fe d -> ArmKitPA.mfSA 0 d (sd_h d h).
  Proof using Type.
    clear NOTEG REPG HINSG LIBL LRFILE KVIEW ROOM27 XKKEEP27 XKLOC27 GZCLOSE_STACK_SA.
    intros d h P.
    first [ solve [ constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity) ]
          | solve [ destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity) ] ].
  Qed.

  Lemma killgz_mf27 : forall d dk : DS, kill_frame_gz d dk -> d_pc d <= d_fe d -> ArmKitPA.mfSA GZCLOSE_TICKS_S d dk.
  Proof using Type.
    clear NOTEG REPG HINSG LIBL LRFILE KVIEW ROOM27 XKKEEP27 XKLOC27 GZCLOSE_STACK_SA.
    intros d dk [EQ SUB TK] P.
    first [ solve [ rewrite EQ; constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity) ]
          | solve [ rewrite EQ; destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity) ] ].
  Qed.

  Lemma mf_arm_frameK27 : forall k (d d' : DS), ArmKitPA.mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
  Proof using Type. exact ModelFrameA.mf_arm_frameA. Qed.

   
  Lemma mut_args_static27A : forall (kf : bool) (mode sn off lenS mask : Z),
    0 <= mode < 3 -> 0 < sn < 2^64 -> 0 <= off < sn -> 0 <= lenS < 2^64 -> 1 <= mask <= 255 ->
    A_nsiteS.args_staticA
      ([wz (SA_A27_s7_stmt.sa27_kstr (Z.b2z kf)); wz mode; wz sn; wz off; wz (SA_A27_s7_stmt.sa27_m5 mode lenS); wz mask] ++ [])
      (SU_A27_H.mut_args27U kf mode sn off lenS mask).
  Proof using Type.
    clear NOTEG REPG HINSG LIBL LRFILE KVIEW ROOM27 XKKEEP27 XKLOC27 GZCLOSE_STACK_SA.
  intros kf mode sn off lenS mask M SN OF LS MK.
  unfold SU_A27_H.mut_args27U, SU_A27_walk.su27_m5, SA_A27_s7_stmt.sa27_m5. cbn [app A_nsiteS.args_staticA A_nsiteS.arg_staticA].
  split; [destruct kf; vm_compute; reflexivity|].
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  destruct (mode =? 2).
  all: split; [split; [lia| rewrite (Z.mod_small mode) by lia; apply Z.mod_small; lia]|].
  all: split; [split; [lia| apply Z.mod_small; lia]|].
  all: split; [split; [lia| apply Z.mod_small; lia]|].
  all: split; [split; [lia| apply Z.mod_small; lia]|].
  all: split; [split; [lia| rewrite (Z.mod_small mask) by lia; apply Z.mod_small; lia]| exact I].
Qed.

   
  Theorem tail27A : SA_A27_tail_stmt.tail27A_stmt zkill_def zkill_inf zkill_gz librep hp AI RESV exit_kitA.
  Proof.
    unfold SA_A27_tail_stmt.tail27A_stmt.
    intros F FB d m0 sv gp RNG0 dM sM mM cM RNG LA0 LBL errv p A k lo mid copy' kf mode sn off lenr lenS mask
           x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x22 x23 x25 x27 x28 x29 x30 x31 FR fc.
    intros AOK SPF BK LSV GP FPA FPK0 MO DI MF0 ROOM DFR DFK PRA C40 C64 C72 C112 XK RSV BYT LEN
           MDR SNR OFR LSR MKR LMD FC.
    subst gp.
    set (F' := arm_ctxA F FB) in *.
    set (Pv := RuntimeRawBufferA.keep_viewA librep copy' (A + 16)) in *.
    set (kindv := if kf then DslZlib.K_ZBUF else DslZlib.K_RAW) in *.
    set (line := SU_A27_H.mut_line27U kf (Z.to_N mode) sn off lenr mask).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH.
    pose proof AOK as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17
                       & A18 & A19 & A20).
    pose proof MO as (VATo & VRo & VWo & ACo & SCo & AHo & LRo & AEo & SOo & BPo & BCo & B1o & B2o & B3o & ERo & ASPo
                      & MIo & STo & RAo & RTo & SZo & SWo & SVo & GSo & _).
     
    assert (FR224 : SA_DS_FRAME = 224)
      by first [ reflexivity | (vm_compute; reflexivity) ].
    assert (RMN : A_nsiteS.NOTE_STACK_A + SA_DS_FRAME <= ARM_STACK_A)
      by first [ (apply Z.leb_le; vm_compute; reflexivity) ].
    assert (SP16 : (ac_s1 F) mod 16 = 0)
      by first [ (rewrite FR224 in SPF; Z.div_mod_to_equations; lia) ].
    assert (S1POS : 0 <= ac_s1 F)
      by first [ (rewrite FR224 in SPF; unfold ARM_STACK_A in *; lia) ].
    assert (HM : HIGHMEM_LO <= ac_s1 F)
      by first [ (unfold HIGHMEM_LO in *; rewrite FR224 in SPF; unfold ARM_STACK_A in *; lia)
               | (unfold HIGHMEM_LO, ATOP in *; rewrite FR224 in SPF; unfold ARM_STACK_A in *; lia) ].
    assert (B120 : ac_s1 F + 120 <= 2^64) by first [ (rewrite FR224 in SPF; lia) ].
     
    assert (AS : actx_siteA F')
      by first [ (unfold F', arm_ctxA, ds_fkblkA; eapply actx_site_pushA; [exact AOK| exact BK]) ].
    assert (NE04 : 0 <> SA_DS_FKC) by first [ (unfold SA_DS_FKC; lia) | (vm_compute; congruence) ].
    assert (NE34 : 3 <> SA_DS_FKC) by first [ (unfold SA_DS_FKC; lia) | (vm_compute; congruence) ].
    assert (SM0 : FrameOccA.sm_free (ac_L F) (ac_fk F') 0)
      by first [ exact (push_sm_free_neqA F FB 0 SA_DS_FKC NE04 A18) ].
    assert (SM3 : FrameOccA.sm_free (ac_L F) (ac_fk F') 3).
    { first [ solve [ destruct A19 as (pos1 & pos2 & P1 & P2 & P12 & N1 & N2);
                      apply (push_sm_free_neqA F FB 3 SA_DS_FKC NE34); exists pos1; split; [exact P1| exact N1] ] ]. }
    assert (RS40 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ac_s1 F + 40) 80).
    { first [ solve [ destruct FPA as (FSTK & _); eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| |];
                      unfold F', arm_ctxA, push_fkA in *; cbn [ac_lo ac_L] in *; rewrite FR224 in SPF; unfold ARM_STACK_A in *; lia ] ]. }
    assert (MC0 : MemInvAc Pv hp AI F' RNG dM sM mM cM)
      by (apply A_minvA.MemInvAc_iff; exists ((p, A, k) :: LA0), LBL, errv; exact MO).
     
    assert (BR0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk A (A + k) /\ 1 <= k /\ A + k <= ATOP).
    { first [ solve [ pose proof (A_minvA.blkA_range AI _ _ _ _ _ _ _ (p, A, k) AHo
                        ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity)) as X;
                      unfold ab3_addr, ab3_size in X; cbn in X; exact X ]
            | solve [ epose proof (A_minvA.blkA_range _ _ _ _ _ _ _ _ _ AHo) as X; unfold ab3_addr, ab3_size in X; cbn in X;
                      apply X; apply in_or_app; right; apply in_or_app; left; left; reflexivity ] ]. }
    destruct BR0 as (BLOCK & BK1 & BK2).
    assert (PV : 0 < A + 16 < 2^64).
    { pose proof (@ATOP_hi rc) as HI. unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in BLOCK. lia. }
     
    assert (KK : kindv = DslZlib.K_RAW \/ kindv = DslZlib.K_ZBUF) by (unfold kindv; destruct kf; [right| left]; reflexivity).
    assert (PL : RuntimeInsertionA.pend_lawsA exit_kitA zkill_def zkill_inf zkill_gz librep hp AI GZCLOSE_STACK_SA RESV Pv kindv
                   (DslZlibS.obj_of_kind kindv copy') (A + 16) (zlength copy')).
    { first [ (eapply RuntimeRawBufferA.keep_viewA_pend_laws_kind; [exact LIBL| exact LRFILE| exact KVIEW| exact KK| exact PV| reflexivity]) ]. }
    assert (RF : SA_A27_tail_stmt.rel_frame27 Pv)
      by first [ exact (RuntimeInsertionA.pla_frame PL) | exact (RuntimeInsertionA.pla_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ PL) ].
    assert (RV : SA_A27_tail_stmt.rel_vm27 Pv)
      by first [ exact (RuntimeInsertionA.pla_vm PL) | exact (RuntimeInsertionA.pla_vm _ _ _ _ _ _ _ _ _ _ _ _ _ _ PL) ].
     
    assert (PCM : d_pc dM <= d_fe dM)
      by first [ (pose proof (ArmKitPA.mf_pcA _ _ _ MF0); pose proof (ArmKitPA.mf_feA _ _ _ MF0); lia)
               | (let X := fresh in pose proof MF0 as X; destruct X; lia) ].
    assert (OBM : d_out_bytes dM <= d_out_bytes d)
      by first [ (pose proof (ArmKitPA.mf_out_bytesA _ _ _ MF0); lia)
               | (let X := fresh in pose proof MF0 as X; destruct X; lia) ].
    assert (ALM : d_alloc_n dM <= d_alloc_n d)
      by first [ (pose proof (ArmKitPA.mf_alloc_nA _ _ _ MF0); lia)
               | (let X := fresh in pose proof MF0 as X; destruct X; lia) ].
    assert (PRGM : d_prog dM = d_prog d)
      by first [ exact (ArmKitPA.mf_progA _ _ _ MF0) | (let X := fresh in pose proof MF0 as X; destruct X; congruence) ].
    destruct ROOM as (ROOMd & RPROG).
    pose proof ROOMd as (RM1 & RM2 & RM3).
    unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    pose proof (SU_A27_H.mut_line_len27U kf (Z.to_N mode) sn off lenr mask) as LLN.

     
    unfold SA_A27_tail_stmt.tail_model27A.
    apply GzFreeRouteKitA.implMDA_prefixA.
    first [ eapply (SA_A27_s7.sa27_s7 _ RNG (ac_s1 F) (ac_s1 F) (V_A F') (Z.b2z kf) kindv sn mode off lenS mask mM FR fc);
            [ (destruct kf; cbn; lia)
            | first [ (unfold kindv; destruct kf; cbn; lia) | (unfold kindv; destruct kf; unfold DslZlib.K_ZBUF, DslZlib.K_RAW; lia) ]
            | lia | lia | lia | lia | lia
            | exact MIo | exact C72 | exact C112 | exact HM | exact B120 | exact RS40 | ] ].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.

     
    eapply implMDA_bindD27.
    { first [ eapply (NOTEG Pv RF RV F' RNG dM sM mM cM fmt27A line (SU_A27_H.mut_args27U kf mode sn off lenS mask)
                AddrAS.d___str__77 (ac_s1 F) []);
              [ exact AS | exact FPA | exact MC0 | exact SM0 | exact SM3
              | (unfold F', arm_ctxA, push_fkA; cbn [ac_sp]; lia)
              | (unfold F', arm_ctxA, push_fkA; cbn [ac_sp]; unfold zlength; cbn [length Z.of_nat]; rewrite FR224 in SPF; lia)
              | exact SP16
              | first [ (cbn; apply bytes_at_nil; lia) | (cbn; exact I) | (cbn; constructor) | (cbn; split; [lia| intros; lia]) ]
              | first [ (unfold fmt27A; vm_compute; reflexivity) ]
              | first [ exact (mut_args_static27A kf mode sn off lenS mask MDR SNR OFR LSR MKR) ]
              | first [ (unfold line, fmt27A; rewrite (SU_A27_H.mut_line_lenr27U kf mode sn off lenr lenS mask ltac:(lia) LMD);
                         apply SU_A27_H.mut_renders27U; lia) ]
              | first [ (unfold fmt27A; apply SU_A27_H.mut_fp_calls27U) ]
              | exact LLN
              | first [ (unfold line; apply SU_A27_H.mut_line_bytes27U) ]
              | lia
              | exact FC ] ]. }
    cbv beta. intros [] dN sN RNGN msN [FKN PON].
    destruct PON as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FRN & fcN & mN
                     & -> & FCN & EDN & MCN & PRN & MUN & WMN & KPN).
    cbn [snd] in EDN, MCN. subst dN.
    set (dN := A_nsiteS.vnote_dA true line dM) in *.
    assert (MFN : ArmKitPA.mfSA 1 dM dN) by first [ (apply vnote_mf27; [exact LLN| exact PCM]) ].
    pose proof MCN as (LAn & LBLn & errvn & MOn).
    pose proof MOn as (_ & _ & VWn & _ & _ & AHn & LRn & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIn & _ & _ & _ & _ & _ & _ & GSn
                       & _).
    assert (DIN : dinv dN) by first [ (apply vnote_dinv27; [exact DI| exact VWn]) ].
    assert (FPAN : fpA F' RNGN)
      by first [ (eapply AFpZoneSA.fpA_fpk_minvc; [exact AS| exact MCN| exact FKN| exact FPA]) ].
    assert (C40N : rw_cells psegsAS mN (ac_s1 F + 40) [C8 (wz (A + 16)); C8 (wz (zlength copy'))])
      by first [ (eapply rw_cells_above27; [exact KPN| exact WMN| lia| lia| exact C40]) ].
    assert (DFRN : dframeA F FB lo mid sv mN)
      by first [ (unfold dframeA in *; eapply rw_cells_above27; [exact KPN| exact WMN| lia| lia| exact DFR]) ].
    assert (PCN : d_pc dN <= d_fe dN)
      by first [ (pose proof (ArmKitPA.mf_pcA _ _ _ MFN); pose proof (ArmKitPA.mf_feA _ _ _ MFN); lia) ].
    assert (OBN : d_out_bytes dN <= d_out_bytes dM + 239)
      by first [ (pose proof (ArmKitPA.mf_out_bytesA _ _ _ MFN); lia) ].
     
    pose proof LRn as (pN & AN & kN & LA0N & bN & HLAN & _ & _ & _ & _ & _ & INPN & PVN & KNN & BYN & _ & _).
    assert (EAN : AN = A) by lia. subst AN.
    assert (INBN : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pN) A kN)
                      (map to_ablock (ac_lb F' ++ LAn ++ LBLn) ++ ac_fk F')).
    { first [ solve [ apply in_or_app; left;
                      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pN) A kN) with (to_ablock (pN, A, kN));
                      apply in_map; apply in_or_app; right; apply in_or_app; left; rewrite HLAN; left; reflexivity ] ]. }
    assert (BRN : A + kN <= ATOP).
    { first [ solve [ pose proof (A_minvA.blkA_range AI _ _ _ _ _ _ _ (pN, A, kN) AHn
                        ltac:(apply in_or_app; right; apply in_or_app; left; rewrite HLAN; left; reflexivity)) as (_ & _ & X);
                      unfold ab3_addr, ab3_size in X; cbn in X; exact X ] ]. }

     
    assert (PCNOTE : ret_pc (wz SA_A27_s7_stmt.SA27_RET_NOTE) = wz SA_A27_s7_stmt.SA27_RET_NOTE).
    { apply ret_pc_even; unfold SA_A27_s7_stmt.SA27_RET_NOTE; first [lia|reflexivity]. }
    rewrite PCNOTE.
    apply GzFreeRouteKitA.implMDA_prefixA.
    eapply (SA_A27_s8.sa27_s8 _ RNGN (ac_s1 F) (ac_s1 F) (V_A F') (A + 16) (zlength copy') mN FRN fcN).
    all: try first [exact MIn|exact C40N|exact HM|exact B120|lia].
    all: try solve [ destruct FPAN as (FSTK & _); eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| |];
                      unfold F', arm_ctxA, push_fkA in *; cbn [ac_lo ac_L] in *; rewrite FR224 in SPF; unfold ARM_STACK_A in *; lia ].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.

     
    assert (BFN : shz psegsAS mN (A + 16) (zlength copy')
                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mN (A + 16) (zlength copy')
                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNGN (A + 16) (zlength copy')
                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNGN (A + 16) (zlength copy')).
    { first [ (eapply BlkFactsKA.blk_factsK; [exact AHn| exact INBN| lia| lia| lia]) ]. }
    destruct BFN as (SHZN & _ & RNGP & _).
    assert (RSHN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNGN (A + 16) (zlength copy')
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNGN (shadow_of (A + 16)) (Z.of_nat (nshz (A + 16) (zlength copy')))).
    { first [ (eapply A_hsiteSA.blk_rng_subA; [exact AHn| exact INBN| lia| lia| lia]) ]. }
    destruct RSHN as (_ & RNGSH).
    eapply implMDA_bindD27.
    { first [ eapply (REPG Pv RF RV F' RNGN dN sN mN _ (DslBytes.s "  out"%string) copy' AddrAS.d___str__40 (A + 16) 0 (ac_s1 F));
              [ exact AS | exact FPAN | exact MCN | exact SM0 | exact SM3
              | (unfold F', arm_ctxA, push_fkA; cbn [ac_sp]; lia)
              | (unfold F', arm_ctxA, push_fkA; cbn [ac_sp]; rewrite FR224 in SPF; lia)
              | exact SP16
              | first [ (vm_compute; reflexivity) ]
              | (cbn; lia)
              | lia
              | exact BYT
              | exact BYN
              | lia
              | lia
              | first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk in *; lia) ]
              | first [ (left; unfold F', arm_ctxA, push_fkA; cbn [ac_lo]; lia) ]
              | (intros _; exact RNGP)
              | (intros _; exact RNGSH)
              | (intros _; exact SHZN)
              | lia
              | exact FCN ] ]. }
    cbv beta. intros [] dR sR RNGR msR [FKR POR].
    destruct POR as (r0 & r1 & r2 & ra0 & ra1 & ra2 & ra3 & ra4 & ra5 & ra6 & ra7 & r3 & r4 & r5 & r6 & FRR & fcR & mR
                     & -> & FCR & EDR & MCR & PRR & MUR & WMR & KPR).
    cbn [snd] in EDR, MCR. subst dR.
    lazymatch type of MCR with
    | context [A_nsiteS.vnote_dA true ?l dN] => set (lineR := l) in *
    end.
    set (dR := A_nsiteS.vnote_dA true lineR dN) in *.
    assert (MFR : ArmKitPA.mfSA 1 dN dR).
    { apply ModelFrameA.vnote_dA_mfA; [| exact PCN]. unfold lineR, zlength. rewrite length_firstn. lia. }
    pose proof MCR as (LAr & LBLr & errvr & MOr).
    pose proof MOr as (_ & _ & VWr & _ & _ & AHr & LRr & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIr & _ & _ & _ & _ & _ & _ & GSr
                       & _).
    assert (DIR : dinv dR) by first [ (apply vnote_dinv27; [exact DIN| exact VWr]) ].
    assert (FPAR : fpA F' RNGR)
      by first [ (eapply AFpZoneSA.fpA_fpk_minvc; [exact AS| exact MCR| exact FKR| exact FPAN]) ].
    assert (DFRR : dframeA F FB lo mid sv mR)
      by first [ (unfold dframeA in *; eapply rw_cells_above27; [exact KPR| exact WMR| lia| lia| exact DFRN]) ].
    assert (PCR : d_pc dR <= d_fe dR)
      by first [ (pose proof (ArmKitPA.mf_pcA _ _ _ MFR); pose proof (ArmKitPA.mf_feA _ _ _ MFR); lia) ].
    assert (ALR : d_alloc_n dR <= d_alloc_n d + 2)
      by first [ (pose proof (ArmKitPA.mf_alloc_nA _ _ _ MFN); pose proof (ArmKitPA.mf_alloc_nA _ _ _ MFR); lia) ].
    assert (PRGR : d_prog dR = d_prog d)
      by first [ (rewrite (ArmKitPA.mf_progA _ _ _ MFR), (ArmKitPA.mf_progA _ _ _ MFN); exact PRGM) ].
     
    assert (PRAR : presFA AI F' (winArmSA F FB) m0 mR).
    { first [ (eapply A_hsiteSA.presFA_transA; [exact PRA|]; eapply A_hsiteSA.presFA_transA;
               [ eapply presFA_mono27; [| exact PRN]; intros a X; right; exact X
               | eapply presFA_mono27; [| exact PRR]; intros a X; right; exact X ]) ]. }
    assert (LOCR : kill_stmtSA.LOCALE_OK_SA mR)
      by first [ exact (XKLOC27 mR (XKKEEP27 F' (winArmSA F FB) m0 mR XK PRAR GSr)) ].

     
    assert (PCREP : ret_pc (wz SA_A27_s8_stmt.SA27_RET_REP) = wz SA_A27_s8_stmt.SA27_RET_REP).
    { apply ret_pc_even; unfold SA_A27_s8_stmt.SA27_RET_REP; first [lia|reflexivity]. }
    rewrite PCREP.
    apply GzFreeRouteKitA.implMDA_prefixA.
    first [ eapply (SA_A27_s8.sa27_s9 _ RNGR (ac_s1 F) (ac_s1 F) (V_A F') (A + 16) (zlength copy') kindv mR FRR fcR) ].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.

     
    eapply implMDA_bindD27.
    { first [ eapply (HINSG Pv F' RNGR dR sR mR _ LAr LBLr errvr kindv (DslZlibS.obj_of_kind kindv copy') (A + 16) (zlength copy')
                (ac_s1 F) (CB 88 lo :: C8 (wz FB) :: C8 (wz FB) :: CB 16 mid :: map C8 sv));
              [ exact PL | exact AS | exact FPAR | exact MOr | exact DIR
              | (rewrite PRGR; exact RPROG)
              | exact DFRR
              | first [ (cbn [cells_size csize]; rewrite SA_A27_lib.cs_map_C8_27A, LSV;
                         unfold F', arm_ctxA, push_fkA; cbn [ac_sp]; rewrite FR224 in SPF; lia) ]
              | (unfold F', arm_ctxA, push_fkA; cbn [ac_sp]; rewrite FR224 in SPF; lia)
              | exact SP16
              | first [ (unfold F', arm_ctxA, push_fkA; cbn [ac_sp]; lia) ]
              | first [ (unfold kindv; destruct kf; unfold DslZlibS.obj_of_kind; cbn; reflexivity)
                      | (unfold kindv; destruct kf; unfold DslZlibS.obj_of_kind, HdropModelS.kind_okS; cbn;
                         first [ reflexivity | tauto | (split; reflexivity) | (left; reflexivity) | (right; reflexivity) ]) ]
              | first [ (intros g Eg; unfold kindv in Eg; destruct kf; unfold DslZlibS.obj_of_kind in Eg; cbn in Eg; discriminate Eg) ]
              | lia
              | first [ (intros bs [E|E]; cbn in E; unfold kindv in E; destruct kf; unfold DslZlibS.obj_of_kind in E; cbn in E;
                         first [ (injection E; intros HE; subst; exact BYT) | discriminate E ]) ]
              | exact LOCR
              | exact (XKKEEP27 F' (winArmSA F FB) m0 mR XK PRAR GSr)
              | exact RSV
              | first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S; lia)
                      | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S, GZCLOSE_TICKS_S; lia)
                      | (vm_compute in RM2; lia) ]
              | first [ (unfold SA_A27_s8_stmt.SA27_RET_HPUT; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity)
                      | (vm_compute; reflexivity) ]
              | exact FCR ] ]. }
    cbv beta. intros slot7 d7 s7' RNG7 ms7 [FK7 PO7].
    unfold RuntimeInsertionA.hinsA_postA in PO7. cbv beta iota zeta in PO7.
    destruct PO7 as (ret7 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR7 & fc7 & m7 & dk & c7
                     & -> & FC7 & MC7 & FRM7 & PR7 & SLE & KFG & DIK & ED7 & DI7 & WV7 & SLT7 & PW7).

     
    assert (PCHPUT : ret_pc (wz SA_A27_s8_stmt.SA27_RET_HPUT) = wz SA_A27_s8_stmt.SA27_RET_HPUT).
    { apply ret_pc_even; unfold SA_A27_s8_stmt.SA27_RET_HPUT; first [lia|reflexivity]. }
    rewrite PCHPUT.
    apply A_hsiteSA.implMDA_retD'.
    first [ eapply (SA_A27_s8.sa27_s10 _ RNG7 m7 FR7 fc7) ].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
     
    set (d1u := snd (A_hsiteS.u8DA dR)) in *.
    assert (M2 : ArmKitPA.mfSA 0 dR d1u) by first [ (apply u8_mf27; exact PCR) ].
    assert (PC1 : d_pc d1u <= d_fe d1u)
      by first [ (pose proof (ArmKitPA.mf_pcA _ _ _ M2); pose proof (ArmKitPA.mf_feA _ _ _ M2); lia) ].
    assert (M3 : ArmKitPA.mfSA 0 d1u (hclr slot7 d1u))
      by first [ (unfold hclr; apply sdh_mf27; exact PC1) ].
    assert (PC2 : d_pc (hclr slot7 d1u) <= d_fe (hclr slot7 d1u))
      by first [ (pose proof (ArmKitPA.mf_pcA _ _ _ M3); pose proof (ArmKitPA.mf_feA _ _ _ M3); lia) ].
    assert (M4 : ArmKitPA.mfSA GZCLOSE_TICKS_S (hclr slot7 d1u) dk)
      by first [ (apply killgz_mf27; [exact KFG| exact PC2]) | (subst slot7; apply killgz_mf27; [exact KFG| exact PC2]) ].
    assert (PC3 : d_pc dk <= d_fe dk)
      by first [ (pose proof (ArmKitPA.mf_pcA _ _ _ M4); pose proof (ArmKitPA.mf_feA _ _ _ M4); lia) ].
    assert (M5 : ArmKitPA.mfSA 0 dk d7) by first [ (rewrite ED7; apply sdh_mf27; exact PC3) ].
    assert (MT : ArmKitPA.mfSA (0 + 1 + 1 + 0 + 0 + GZCLOSE_TICKS_S + 0) d d7).
    { first [ solve [ eapply ArmKitPA.mf_transA; [eapply ArmKitPA.mf_transA; [eapply ArmKitPA.mf_transA;
                        [eapply ArmKitPA.mf_transA; [eapply ArmKitPA.mf_transA; [eapply ArmKitPA.mf_transA;
                        [exact MF0| exact MFN| lia| lia]| exact MFR| lia| lia]| exact M2| lia| lia]| exact M3| lia| lia]
                        | exact M4| lia| unfold GZCLOSE_TICKS_S; lia]| exact M5| unfold GZCLOSE_TICKS_S; lia| lia] ] ]. }
    assert (AFR : arm_frame d d7)
      by first [ (eapply mf_arm_frameK27; [exact MT| unfold GZCLOSE_TICKS_S; lia]) ].
     
    assert (DFK7 : dfkA FB m7).
    { first [ solve [ eapply (SA_A27_lib.dfk_presVA27A AI F FB RNG (psa_m sM) (map to_ablock (ac_lb F' ++ ((p, A, k) :: LA0) ++ LBL)) mM mR m7);
                      [exact AOK| exact AHo| exact PR7|];
                      eapply (SA_A27_lib.dfk_presVA27A AI F FB RNG (psa_m sM) (map to_ablock (ac_lb F' ++ ((p, A, k) :: LA0) ++ LBL)) mM mN mR);
                      [exact AOK| exact AHo| exact PRR|];
                      eapply (SA_A27_lib.dfk_presVA27A AI F FB RNG (psa_m sM) (map to_ablock (ac_lb F' ++ ((p, A, k) :: LA0) ++ LBL)) mM mM mN);
                      [exact AOK| exact AHo| exact PRN| exact DFK] ] ]. }
    assert (PRA7 : presFA AI F' (winArmSA F FB) m0 m7).
    { first [ (eapply A_hsiteSA.presFA_transA; [exact PRAR|]; eapply presFA_mono27; [| exact PR7]; intros a X; right; exact X) ]. }
    split.
    - first [ solve [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans; [exact FPK0|];
                      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans; [exact FKN|];
                      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans; [exact FKR| exact FK7] ] ].
    - first [ solve [ change SA_A27_s2_stmt.SA27_DEPI with SA_DEPI;
                      eapply (SA_A27_lib.exit27A librep hp AI F FB d d7 m0 m7 sv _ _ s7' RNG7 DSL_OK lo mid);
                      [ exact FC7 | (unfold DSL_OK; lia) | (exists c7; exact MC7) | exact FRM7 | exact DFK7 | exact PRA7 | exact AFR ] ]
            | solve [ eapply (SA_A27_lib.exit27A librep hp AI F FB d d7 m0 m7 sv _ _ s7' RNG7 DSL_OK lo mid);
                      [ exact FC7 | (unfold DSL_OK; lia) | (exists c7; exact MC7) | exact FRM7 | exact DFK7 | exact PRA7 | exact AFR ] ] ].
  Qed.
End TailPf27.
