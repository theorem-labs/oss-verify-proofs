(*                     (            ;        RA-1 / RA-2;                  ): THE r2 PORT, D17b/DUA/Tr2/Sp/A6_setdictA.v,
   from           's relabel e12 base (        ; = e11 for this text). The theorem setdict6_A keeps its name and its
   statement form (ArmStmtA.arm_stmtA .. LIB hp .. 6 at the concrete instance); r2 changes, all of mine:
   (1) the walk is my r2 D17b/DUA/Tr2/Sp/A6_segA (        ): r2 stores NO op index at the entry (A38_kitA r2 dropped
       st496_closeA; the op is in s4), so the 11-15 names m1 / XK / MC1 / AF1 / AK1 / P01 are the entry's own facts;
       sc_dict is read as [[s1 + 464] + 52] (frame word 58 = ASpFrame.A_SCD_BASE by AFrameWA.aframe_wordA, and
       ASpFrame.sc_bases: A_SCD_BASE + 52 = AddrA.d_sc_dict); the shadow base is frame word 456 (r2 aframe_slots38A);
       the arm ends at the tail target_run+0x566c with s8 = (rc != 0) (A_tr_tailA.A_T_TAIL).
   (2) the two exits s == NULL / sc_dict == NULL go to r2's shared SKIP entry target_run+0x2ba0 (A_A16_walk.A16_SKIP),
       closed by          's A_tr_skipA (arm_skipQA / _introA / _closeA); r2 has no rc-2 tail (             ).
   (3) the tail close is A_tr_closeA e2's arm_tailQA / _introA / _closeA (no s10 parameter); arm_stmtA's r2 binders
       have no s6 / s10 (arm_regsA fixes s6 .. s11).
   (4) RA-2: the three image-range laws are Section Lets projected from the placed bundle
       Hypothesis LAWS : AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA (al_gs_frame / al_aci_file / al_aci_buf); the
       concrete representation's frame / VM laws stay A8_tailA's (= LibRepFullA.lib_lawsA_full, through A_libfullA);
       A8_tailA is kept (five of its A8T lemmas are used;            +            ).
   (5) the note line is D17b/DUA/Tr2/Sp/A6_lineA (                row 14; was the UBSan D17b.DU.Sp.A6).
   (6) the stack bound        is written 2^17 - 704 (ARM_STACK_A less the frame: a length; addr-audit).
   (7)     , proof only: the want_def call's trace memberships by a list walk (was tauto over the context) and two
       of its lias on the facts they need (2.92 -> < 0.8 s u).
   The 11-15 headers follow. *)
(* r1 = r0          OVER THE CONTRACT SET r4 (          ): NO STATEMENT CHANGED; the want_def site's out-slot
   bullet (the frame's low part is 568 bytes) right after the frame's equation.
   r0 (      ,                 ,           ; G2, the ASan ORIGINAL image, zlib 1.4). UNREAD. Nothing is called proved.
   THE TOP OF ARM 6 (OP_DEF_SETDICT) OF THE ORIGINAL target_run: THE CONTRACT's STATEMENT `arm_stmtA .. 6`
   (Orig/DslSpec/ArmStmtA r3         ), word for word, at the concrete library representation (as the patched
                     's statement,        's). It replaces the mover's twin          (red: it names the patched
   dsl_step entry and exit).
   THE MODEL IS THE PATCHED ARM's (ZArmsGen.op_def_setdict: no driver check, no refusal).
   THE PATH (over my Orig/DUA/Sp/A6_segA         ):
   - a6A_s1: THE FIRST INSTRUCTION STORES THE OP INDEX IN THE FRAME WORD 496; the invariant is closed over that
     word by A38_kitA.st496_closeA (the frame's scratch record becomes ascr_set496 X 6);
   - want_def(V, NULL) (WSITE, hn = 0); s == NULL: a6A_s2 to THE rc 2 ENTRY + 0x2fa8 (      's arm_rc2QA: the frame
     word 496 holds the op index);
   - sc_dict (the scratch layer has it) and stage_bytes(V, sc_dict, 32768, K_RAW) (a6A_s2; THE STAGE SITE IS A
     Section HYPOTHESIS here, [STAGE], at A_stageSo's statement: the patched top proved it from A_stageA, whose
     Orig twin is red);
   - deflateSetDictionary(s, sc_dict, n) (a6A_s3; SDICT, the library statement, a hypothesis as in the patched
     top), the slot re-filed at the same n (REFILE, as arm 4; the patched A8_tailA.refile_defA_zok is not needed);
   - strm->adler behind its shadow check and the note (a6A_s4; NOTE; the line is the Orig U arm's A6.sdict_line);
   - a6A_x: s6 = (rc != 0), s5 = the frame word 496, THE TAIL ENTRY + 0x58f4 (      's arm_tailQA).
   THE WALK's POST IS THE DISJUNCTION of       's two entry predicates (arm_tailQA \/ arm_rc2QA); each has its
   close (arm_tailQ_closeA, arm_rc2Q_closeA).
   The arm has no local: the contract's afkA rides through every site by ASpKitS.afk_keepVA (each site and each
   close here preserves outside V's window).
   LOCAL: [adler_of6A] (the patched top's own lemma, byte for byte under the Orig module paths). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 DeflInvBk.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdStmtA A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameA FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU ZtKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_deffU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A6_bk.   (* setdict keeps bk *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A6_lineA.   (*          r2: the note line (                row 14; was the UBSan D17b.DU.Sp.A6) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdHdrpApiU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_pieces Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA A_ksiteS LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_hsiteS A_hsiteA A_zallocA A_refileA A_refileS A8_tailA A8_axA A_nsiteS A_wdsiteS A_stageSo A_ksiteA ShadowKitA ArmKitM1A ArmKitM2A A_tr_tailA A_tr_closeA AFrameWA ASpPres AFpZoneA ATopKitA ASpKitS A4_ubA A38_kitA A6_segA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require AsanLawsA_r2.   (*          r2: RA-2's LAWS bundle *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ASpFrame.   (*          r2: A_SCD_BASE + 52 = sc_dict *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_tr_skipA.   (*          r2: the SKIP close (         ,         ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A16_walk.   (* A16_SKIP = target_run+0x2ba0 *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation evt_done := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
Local Notation rng_sub := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub.
Local Notation im_prefix := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
Local Notation im_mono := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
Local Notation HBa p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).
(* the two zlength definitions in scope (Prelim's, the model's ZIface's), both unfolded for lia *)
Local Ltac zlenS := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(* VERBATIM: the patched A6_setdictA.v l.73-93 (module paths with an Orig twin gain `Orig.`) *)
(** a deflate stream's adler cell and its shadow byte, from the concrete representation (A13_resetA.adler_ofA) *)
Lemma adler_of6A : forall m L HA pv z ds, ZdRepA.srep_defA m L HA pv z ds -> pv + 112 <= 2^47 ->
  rw_cells psegs m (pv + AddrA.o_z_stream__adler) [C8 (wz (zs_adler z))]
  /\ u8ro psegs m (Z.shiftr (pv + 96) 3 + SHB) [Z_to_bv 8 0]
  /\ 0 <= zs_adler z < 2^64 /\ 0 < pv /\ pv mod 8 = 0.
Proof.
  intros m L HA pv z ds H PVT.
  destruct H as (ds' & _ & (S & p & gh & ZS & EP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                            & SH) & _).
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & AD & _ & _ & _ & _ & ADR & _ & PV0 & PV8 & PVH).
  split; [exact AD|]. split; [| split; [exact ADR| split; [exact PV0| exact PV8]]].
  destruct SH as (SZ & _). rewrite EP in SZ.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m pv 112 (pv + 96) 8
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ) as S8.
  unfold shz0 in S8.
  assert (N1 : nshz (pv + 96) 8 = 1%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace ((pv + 96 + 8 - 1) / 8 - (pv + 96) / 8 + 1) with 1 by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
    reflexivity. }
  rewrite N1 in S8. cbn [repeat] in S8. unfold shadow_of in S8. exact S8.
Qed.

Section SetDict6A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  (* the concrete representation's frame / VM laws (proved for LibRepFullA:       's A_libfullA) *)
  #[local] Abbreviation LR_FRAMEc := A8_tailA.lr_frame_full.
  #[local] Abbreviation LR_VM := A8_tailA.lr_vm_full.
  #[local] Abbreviation srep_defA := ZdRepA.srep_defA.
  #[local] Abbreviation srep_infA := ZiRepA.srep_infA.
  #[local] Abbreviation trepA := ZtRepA.trepA.
  #[local] Abbreviation tfpA := ZtRepA.tfpA.

  (** the arm family has op_def_setdict at index 6: THE SAME MODEL as the patched arm's *)
  Hypothesis Z6 : zstepD 6%N = ZArmsGen.op_def_setdict (amallocD RESV) afreeD psa_so set_so_psa.
  (**          r2 (       RA-2,                  ): the ASan laws are the placed bundle; the image ranges the closes read
      (11-15: three Section hypotheses of these very types) are its projections *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Let GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'
    := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_gs_frame AI glob_shzA LAWS.
  Let ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv
    := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_file AI glob_shzA LAWS.
  Let ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv
    := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_buf AI glob_shzA LAWS.
  (** the sites: want_def, the stage (stage_bytes), the note *)
  Hypothesis WSITE : A_wdsiteS.want_def_siteA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis STAGE : A_stageSo.stage_siteAo_stmt LIB hp AI glob_shzA.
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  (** deflateSetDictionary's whole call; the re-file *)
  Hypothesis SDICT : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.deflateSetDictionary_stmtA.
  Hypothesis REFILE : A_refileS.refile_defA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA.
  (** the checksum tables' zero shadow, from the globals' shadow *)
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.

  (** THE STATEMENT: the contract's arm_stmtA at k = 6, word for word *)
  Theorem setdict6_A : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 6%N.
  Proof.
    unfold arm_stmtA.
    (* r2 (        ): arm_regsA fixes s6 .. s11 (s6 = SHB, s10 = V): no s6 / s10 binders *)
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] BOK BLE BSK NB0 ARS -> -> -> FRM.
    (* ==== the split: the walk to the tail entry +0x566c or (r2) to the SKIP entry +0x2ba0, then the closes
            (A_tr_closeA e2's tail close;          's A_tr_skipA; r2 has no rc-2 tail,              ) ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (fun p s' RNG' ms' =>
                 A_tr_closeA.arm_tailQA LIB hp AI glob_shzA F RNG 6%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
                   p s' RNG' ms'
                 \/ A_tr_skipA.arm_skipQA LIB hp AI glob_shzA F RNG 6%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
                      p s' RNG' ms')).
    2: { intros a d' s' RNG' ms' HQ. cbv beta in HQ. destruct HQ as [HQ|HQ].
         - exact (A_tr_closeA.arm_tailQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                    F RNG 6%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 AOK ESP eq_refl BOK BLE BSK
                    a d' s' RNG' ms' HQ).
         - exact (A_tr_skipA.arm_skipQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                    F RNG 6%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 AOK ESP eq_refl BOK BLE BSK
                    a d' s' RNG' ms' HQ). }
    (* ---- open the invariant ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    destruct VFK as (cf & INF & VSZ).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    (* ---- where target_run's fake frame and its real frame lie ---- *)
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (FWIN : (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= 2147446784)
                   \/ (17594333495296 <= ac_fr F /\ ac_fr F + 1128 <= ATOP)).
    { clear - FKF FS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF. lia. }
    assert (FBL : AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP) by (clear - FWIN AL; lia).
    clear FWIN FKF.
    (* r2: the arm stack ARM_STACK_A = 2^17 (ArmStmtA l.328) less target_run's 704-byte frame; a length, not an address *)
    assert (S1R : ac_lo F + (2^17 - 704) <= ac_s1 F /\ ac_s1 F + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F /\ 0 <= ac_s1 F)
      by (unfold ARM_STACK_A in ALS; clear - ALO ALS AAB AB47 ESPn AL; lia).
    assert (VLO : V_A F + 568 <= ac_lo F) by (unfold V_A, A_V_OFF; clear - FBL S1R; lia).
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 6%N d) with (zstepD 6%N d).
    rewrite Z6. unfold ZArmsGen.op_def_setdict.
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo0 & RIMG0).
    (* ==== a6A_s1 (r2): a0 = V ; a1 = NULL ; jal want_def. r2 stores no op index at the entry (A38_kitA r2 dropped
            st496_closeA; the op arrives in s4), so the memory, the scratch record and the invariant are the entry's: the
            11-15 names m1 / XK / MC1 / AF1 / AK1 / P01 below stand for m / X / MC / AF / AK / presFA_refl ==== *)
    apply im_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 6%N) with A6_segA.A6_ENTRY.
    eapply (A6_segA.a6A_s1 FR fc _ RNG m).
    set (m1 := m) in *. set (XK := X) in *.
    pose proof MC as MC1. pose proof AF as AF1. pose proof AK as AK1.
    pose proof (ASpPres.presFA_refl AI F (winVA F) m1) as P01.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m1 c) MC1) as (LA1 & LBL1 & errv1 & MO1).
    (* ---- target_run's frame, split at the out slot (the form want_def's site takes) ---- *)
    pose proof AF1 as AF1c. unfold aframeA, aframe_cells in AF1c.
    set (flo := aflo_cells (ac_fr F) T XK) in *.
    set (fhi := afhi_cells sn st h2 fsv) in *.
    assert (FSZw : forall w, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704).
    { intros w. change (flo ++ C8 w :: fhi) with (aframe_cells (ac_fr F) T XK w sn st h2 fsv).
      rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV). reflexivity. }
    (* ==== w <- want_def (WSITE, hn = 0) ==== *)
    apply evt_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    { eapply (WSITE F RNG d s m1 c LA1 LBL1 errv1 0 (ac_s1 F) flo fhi hv);
        [ exact AOKs | exact FP | exact MO1 | exact DI | exact SMF0 | exact SMF3
        | apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity]
        | unfold A_d2wStmt.D2W_FREE_RAS;
          (*          r2 (    , proof only): each trace's membership by walking the list's disjunction, not tauto over
             the whole context *)
          repeat (apply Forall_cons; [apply atraces_inA; [exact ATR| unfold ATRACES_A; cbn [In];
                                                          repeat first [left; reflexivity | right]]|]); apply Forall_nil
        | exact PLP | exact ROOM | exact ARS | exact AF1c
        | rewrite (FSZw hv); first [ solve [clear - ESPn S1R; lia] | lia ]
        | assert (FLO : Z.of_nat (cells_size flo) = 568) by reflexivity; clear - FLO ESPn; lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | unfold ARM_STACK_A, A_wdsiteS.WD_STACK_A, KILL_STACK_A; first [ solve [clear - ESPn ALS S1R; lia] | lia ]
        | left; reflexivity
        | unfold A6_segA.A6_RET_WD; rewrite unsigned_lit by (cbn; lia); reflexivity
        | exact FRM ]. }
    cbv beta. intros [w d1] s1' RNG1 ms1 (FPLE1 & PO1).
    cbv beta iota delta [A_wdsiteS.wdA_postA] in PO1.
    destruct PO1 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR1 & fc1 & m3 & c1 & pv & hv'
                     & -> & FRM1 & MC3 & FRC3 & PR13 & DI1 & MF1 & WV13 & WR).
    cbn [fst snd]. cbv beta iota.
    pose proof (ATopKitA.mf_of_mfA _ _ _ MF1) as MF1'.
    assert (FP1 : fpA F RNG1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG1 RNG _ _ m AOKs HP FPLE1 FP).
    destruct (A38_kitA.frame_rngs38A F RNG1 AOK ESP FP1) as (RSo1 & RIMG1).
    assert (HV0 : hv' = hv) by (destruct w as [[[[slot hnv] z] ds]|];
                                 [destruct WR as (_ & _ & _ & _ & _ & Xh); cbn [Z.eqb] in Xh; exact Xh
                                 | destruct WR as (_ & Xh); exact (Xh eq_refl)]).
    subst hv'.
    (* ---- at m3: the frame, the locals (the site keeps the callers' frames), the preservation ---- *)
    assert (AF3 : aframeA F T XK hv sn st h2 fsv m3) by exact FRC3.
    assert (AK3 : afkA F m3) by exact (ASpKitS.afk_keepVA AI F m1 m3 AOK PR13 AK1).
    assert (PR03 : presFA AI F (winVA F) m m3) by exact (ASpPres.presFA_trans AI F _ _ _ _ P01 PR13).
    (* r2: sc_dict is read as [[s1 + 464] + 52]; the frame word 464 holds A_SCD_BASE (ArmStmtA.aflo_cells word 58) and
       A_SCD_BASE + 52 = AddrA.d_sc_dict (ASpFrame.sc_bases); the 11-15 arm read it through the auipc base 440(s1) *)
    assert (C464_3 : rw_cells psegs m3 (ac_s1 F + 464) [C8 (wz ASpFrame.A_SCD_BASE)])
      by exact (AFrameWA.aframe_wordA F T XK hv sn st h2 fsv m3 58 ltac:(lia) AF3).
    pose proof ASpFrame.sc_bases as (_ & _ & SCD52 & _).
    assert (SCDR : 0 <= ASpFrame.A_SCD_BASE /\ ASpFrame.A_SCD_BASE + 60 <= 2^64
                   /\ AddrA.img_lo <= AddrA.d_sc_dict /\ AddrA.d_sc_dict + 8 <= AddrA.img_hi).
    { unfold ASpFrame.A_SCD_BASE. repeat split; apply Z.leb_le; vm_compute; reflexivity. }
    (* ==== t <- zget ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG1 _ (fun d0 => (d_t d0, d0))); [intros s0'; reflexivity|].
    cbn [fst snd].
    (* the sc_dict cell at m3 *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1) MC3) as (LA3 & LBL3 & errv3 & MO3).
    pose proof MO3 as (V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & SPC3
                       & MI3 & STK3 & AUX3 & RT3 & SZS3 & SW3 & SZV3 & GLOB3 & VH3 & PEN3).
    fold (LBa F LA3 LBL3) in HP3.
    pose proof SCR3 as (T13 & T23 & T33 & T43 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA3
                        & C13 & C23 & C33 & C43 & J13 & J23 & J33).
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA3 ++ LBL3)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; cbn; tauto. }
    pose proof (blkA_range AI _ _ _ F LA3 LBL3 m3 _ HP3 IN3L) as (Y1 & _ & Y3).
    unfold ab3_addr, ab3_size in Y1, Y3. cbn [fst snd] in Y1, Y3.
    assert (B3L : AddrA.img_hi <= A3 /\ A3 + 32784 <= ATOP).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in Y1. clear - Y1 Y3. lia. }
    clear Y1 Y3.
    destruct w as [[[[slot hnv] z] ds]|].
    2: { (* ======== no stream: SKIP, by r2's shared SKIP entry +0x2ba0 (A_A16_walk.A16_SKIP; s4 = the op) ======== *)
      destruct WR as (-> & _).
      apply A_hsiteA.implMDA_retD'.
      eapply (A6_segA.a6A_s2 FR1 fc1 _ RNG1 m3 (ac_s1 F) ASpFrame.A_SCD_BASE 0 (A3 + 16));
        [ clear - S1R; lia | clear - S1R; lia | exact (proj1 SCDR) | exact (proj1 (proj2 SCDR)) | lia
        | clear - B3L AH; lia | exact MI3 | exact C464_3 | rewrite SCD52; exact C33
        | exact (RSo1 464 ltac:(lia) ltac:(lia))
        | rewrite SCD52; eapply rng_sub; [exact RIMG1| clear - SCDR; lia| clear - SCDR; lia]
        | intros _ | intros X0; exfalso; apply X0; reflexivity | intros X0; exfalso; apply X0; reflexivity ].
      apply evt_done. cbv beta. right.
      change (wz A6_segA.A6_RC2) with (wz A_A16_walk.A16_SKIP).
      eapply (A_tr_skipA.arm_skipQ_introA LIB hp AI glob_shzA F RNG RNG1 6%N d d1 s1' T XK hv sn st h2 fsv m m3).
      eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG1 d d1 s1' m m3 c1 T XK hv sn st h2 fsv 6);
        [ exact FPLE1 | exact FP1 | exact ESP | exact AOK | exact MC3 | exact FRC3 | exact AK3
        | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR03| exact WVA]
        | exact DI1 | exact MF1' | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM1 ]. }
    (* ======== a stream: the dictionary's buffer is staged ======== *)
    destruct WR as (PVR & SLT & HNR & NTH1 & PWS1 & _).
    rewrite T33. cbn [negb]. cbv beta iota.
    apply im_prefix.
    eapply (A6_segA.a6A_s2 FR1 fc1 _ RNG1 m3 (ac_s1 F) ASpFrame.A_SCD_BASE pv (A3 + 16));
      [ clear - S1R; lia | clear - S1R; lia | exact (proj1 SCDR) | exact (proj1 (proj2 SCDR)) | lia
      | clear - B3L AH; lia | exact MI3 | exact C464_3 | rewrite SCD52; exact C33
      | exact (RSo1 464 ltac:(lia) ltac:(lia))
      | rewrite SCD52; eapply rng_sub; [exact RIMG1| clear - SCDR; lia| clear - SCDR; lia]
      | intros X0; exfalso; clear - X0 PVR; lia
      | intros _ X0; exfalso; clear - X0 B3L; lia
      | intros _ _ ].
    apply evt_done.
    (* ==== d <- stage SC_DICT K_RAW (STAGE, at sp = s1) ==== *)
    assert (PLP1 : 0 < zlength (d_prog d1)) by (rewrite (mfa_prog _ _ _ MF1); exact PLP).
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    { eapply (STAGE F RNG1 d1 s1' m3 c1 LA3 LBL3 errv3 2%nat (A3 + 16) K_RAW (ac_s1 F));
        [ exact AOKs | exact FP1 | exact MO3 | exact DI1 | exact PLP1 | lia
        | exact C33 | clear - B3L AH; lia | left; reflexivity
        | unfold ARM_STACK_A, A_stageSo.STAGE_STACK_A; clear - ESPn; lia
        | clear - ESPn; lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | unfold A6_segA.A6_RET_STAGE; rewrite unsigned_lit by (cbn; lia); reflexivity
        | exact FRM1 ]. }
    cbv beta. intros [inb d2] s2' RNG2 ms2 (FPLE2 & ES2 & PO2). subst s2'.
    unfold A_stageSo.stage_postAo in PO2.
    destruct PO2 as (v0 & v1 & v2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 & FR2 & fc2 & m4 & c2 & -> & FRM2
                     & MO4 & EH4 & EA4 & DK4 & MF24 & DI2 & ILEN & IBY & DICTB4 & PR34 & MU4 & WM4).
    cbn [fst snd]. cbv beta.
    change (Z.of_N (A_stageSo.scr_capA 2)) with 32768 in ILEN, MU4.
    unfold A_stageSo.STAGE_STACK_A in MU4.
    pose proof DK4 as (KP4 & KC4 & KF4 & KH4 & KT4 & KA4 & KB4 & KS4 & KN4 & _).
    assert (FPK12 : fpk (ac_L F) RNG1 RNG2)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le (ac_L F) RNG1 RNG2 FPLE2).
    assert (FPLE02 : fpk (ac_L F) RNG RNG2)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE1| exact FPK12]).
    assert (FP2 : fpA F RNG2)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG1 RNG2 RNG _ _ m AOKs HP FPK12 FP1).
    destruct (A38_kitA.frame_rngs38A F RNG2 AOK ESP FP2) as (RSo2 & RIMG2).
    (* ---- the stage's writes: V's two words, sc_dict's payload, its stack window below s1; apart from the frame and
            sc_dict's cell ---- *)
    match type of MU4 with munch ?W0 _ _ => set (W4 := W0) in MU4 end.
    assert (DW4 : forall A0 n0, (A0 + n0 <= V_A F + 16 \/ V_A F + 176 <= A0) ->
                    (A0 + n0 <= A3 + 16 \/ A3 + 16 + 32768 <= A0) ->
                    (A0 + n0 <= ac_s1 F - 4144 \/ ac_s1 F <= A0) -> disjoint_from W4 A0 n0).
    { intros A0 n0 H1 H2 H3. subst W4. cbn [disjoint_from]. clear - H1 H2 H3. repeat split; try exact I; lia. }
    assert (C34 : rw_cells psegs m4 AddrA.d_sc_dict [C8 (wz (A3 + 16))]).
    { eapply rw_cells_transport; [exact C33| exact MU4| exact WM4|].
      change (Z.of_nat (cells_size [C8 (wz (A3 + 16))])) with 8.
      apply DW4; unfold V_A, A_V_OFF; clear - B3L FBL S1R AL; lia. }
    assert (AF4 : aframeA F T XK hv sn st h2 fsv m4).
    { apply (A4_ubA.aframe_keep4A F T XK hv sn st h2 fsv W4 m3 m4 FSV AF3 MU4 WM4).
      apply DW4; clear - VLO B3L S1R; lia. }
    assert (AK4 : afkA F m4) by exact (ASpKitS.afk_keepVA AI F m3 m4 AOK PR34 AK3).
    assert (C464_4 : rw_cells psegs m4 (ac_s1 F + 464) [C8 (wz ASpFrame.A_SCD_BASE)])   (* r2: word 58, as C464_3 *)
      by exact (AFrameWA.aframe_wordA F T XK hv sn st h2 fsv m4 58 ltac:(lia) AF4).
    (* ---- the invariant at m4, the slot's stream ---- *)
    pose proof MO4 as (V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34 & ERR4 & SPC4
                       & MI4 & STK4 & AUX4 & RT4 & SZS4 & SW4 & SZV4 & GLOB4 & VH4 & PEN4).
    fold (LBa F LA3 LBL3) in HP4.
    destruct LR4 as (HA & LX4).
    pose proof LX4 as (_ & (_ & SLR4) & LRL4 & _).
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (NTH2 : nthN slot (d_h d2) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |})
      by (rewrite KH4; exact NTH1).
    assert (PWS2 : nthN slot (pws c2) 0 = pv) by (unfold pws; rewrite EH4; exact PWS1).
    pose proof (SLR4 (N.to_nat slot) SLT') as SL4.
    rewrite <- !nthN_nth, PWS2, NTH2 in SL4.
    unfold slot_repA in SL4. cbn [h_kind h_p h_n] in SL4. destruct SL4 as (_ & _ & ILA4 & SREP4).
    destruct ILA4 as (sblk & INsblk & EPV & SBSZ).
    assert (INsL : In sblk (ac_lb F ++ LA3 ++ LBL3)).
    { apply in_or_app; right; apply in_or_app; left. apply In_lib_arenaA. apply LibRepAP.pay_arenaA_sub. exact INsblk. }
    pose proof (blkA_range AI _ _ _ F LA3 LBL3 m4 _ HP4 INsL) as (SB1 & _ & SB3).
    assert (SBL : AddrA.img_hi <= ab3_addr sblk /\ ab3_addr sblk + ab3_size sblk <= ATOP).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in SB1. clear - SB1 SB3. lia. }
    clear SB1 SB3.
    (* sc_dict's whole block (header included: SDICT reads dp - 1's shadow) lies apart from every block of the library
       and the caller (scr_factsA_of's argument, on the block rather than its payload) *)
    assert (TLE3 : scr_tailA LA3 = [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]).
    { unfold scr_tailA. rewrite ELA3, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. reflexivity. }
    assert (SCD : forall b', In b' (ac_lb F ++ lib_arenaA LA3 ++ LBL3) ->
                    A3 + 32784 <= ab3_addr b' \/ ab3_addr b' + ab3_size b' <= A3).
    { intros b' Hb'.
      assert (INs : In (p3, A3, 32784) (scr_tailA LA3)) by (rewrite TLE3; cbn; tauto).
      assert (NE : to_ablock (p3, A3, 32784) <> to_ablock b').
      { eapply (scr_neqA AI); [exact HP4| exact INs|]. apply in_or_app. left. apply in_map. exact Hb'. }
      assert (Hb'L : In b' (ac_lb F ++ LA3 ++ LBL3)).
      { rewrite (lib_scr_tailA LA3). apply in_app_or in Hb'. destruct Hb' as [Xb|Xb]; apply in_or_app; [left; exact Xb| right].
        apply in_app_or in Xb. rewrite <- app_assoc. apply in_or_app.
        destruct Xb as [Xb|Xb]; [left; exact Xb| right; apply in_or_app; right; exact Xb]. }
      pose proof (blkA_disjoint AI _ _ _ _ _ _ _ _ _ HP4 (In_LBa_l F _ _ _ IN3L) (In_LBa_l F _ _ _ Hb'L) NE) as D3.
      destruct b' as [[p' A'] n']. unfold to_ablock in D3.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size fst snd] in D3.
      unfold ab3_addr, ab3_size. cbn [fst snd]. clear - D3. lia. }
    assert (IN3B : In (HBa p3 A3 32784) (LBa F LA3 LBL3)).
    { change (HBa p3 A3 32784) with (to_ablock (p3, A3, 32784)). apply In_LBa_l. exact IN3L. }
    (* ---- the model's deflateSetDictionary step; the stream's block ---- *)
    (* zlib 1.4 (      ,           ; as U's A6): the arm and the statement are on Api14.deflateSetDictionary14_m. 1.4's
       extra refusal (wrap = 0 with strstart <> block_start) returns the state with only its z_stream set; otherwise
       the 1.3.1 row. Either way the block ids, the gzhead and the header key are kept *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Api14.deflateSetDictionary14_m ds (mkZCall [] 0 z) inb) as [dsr zr] eqn:ER.
    assert (K14 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflInvBk.bk dsr
                  = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflInvBk.bk ds
                  /\ ds_gzhead dsr = ds_gzhead ds
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflateHpk.hpk dsr
                     = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflateHpk.hpk ds).
    { clear - ER. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Api14.deflateSetDictionary14_m in ER.
      revert ER. lazymatch goal with |- (if ?cnd then _ else _) = _ -> _ => destruct cnd end; intros ER.
      - injection ER as <- _. split; [first [reflexivity| destruct ds; reflexivity]|]. split; [reflexivity|].
        exact (ZdHdrpApiU.hpk_set_strm ds _).
      - split; [exact (A6_bk.setdict_bk _ _ _ _ _ ER)|]. split; [exact (ZtKeepD.dsetdict_gzhead _ _ _ _ _ ER)|].
        pose proof (ZdHdrpApiU.hpk_setdict ds (mkZCall [] 0 z) inb) as W. rewrite ER in W. exact W. }
    set (L4 := bmapA (d_blocks d2) LBL3) in *.
    assert (INsB : In (to_ablock sblk) (LBa F LA3 LBL3)) by (apply In_LBa_l; exact INsL).
    destruct sblk as [[ps As] ns]. unfold ab3_addr, ab3_size in EPV, SBSZ, SBL. unfold to_ablock in INsB.
    cbn [fst snd] in EPV, SBSZ, SBL, INsB.
    assert (PVT : pv + 112 <= 2^47) by (clear - EPV SBSZ SBL AH; lia).
    (* SDICT's premises at the slot's stream (A8_tailA.a8A_callpreA), from sp = s1 *)
    pose proof (A8_tailA.a8A_callpreA AI glob_shzA F RNG2 d2 s1' m4 c2 LA3 LBL3 errv3 HA slot z ds hnv pv
                  (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.SD_STACK_A (wz A6_segA.A6_RET_SD) fc2
                  AOKs FP2 MO4 LX4 SLT NTH2 PWS2
                  ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.SD_STACK_A; lia)
                  ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.SD_STACK_A; clear - ESPn; lia)
                  ltac:(clear - ESPn; lia)
                  ltac:(clear - A32 ESPn; Z.div_mod_to_equations; lia) ltac:(vm_compute; reflexivity) FRM2)
      as (SR1 & ZP1 & SA1 & ZF1).
    (* ==== a6A_s3: s3 = n ; jal deflateSetDictionary(s, sc_dict, n) (SDICT) ==== *)
    apply im_prefix.
    eapply (A6_segA.a6A_s3 FR2 fc2 _ RNG2 m4 (ac_s1 F) ASpFrame.A_SCD_BASE pv (A3 + 16) (zlength inb));
      [ clear - S1R; lia | clear - S1R; lia | exact (proj1 SCDR) | exact (proj1 (proj2 SCDR)) | clear - EPV SBSZ SBL AH; lia
      | clear - B3L AH; lia | zlenS; lia | exact MI4 | exact C464_4 | rewrite SCD52; exact C34
      | exact (RSo2 464 ltac:(lia) ltac:(lia))
      | rewrite SCD52; eapply rng_sub; [exact RIMG2| clear - SCDR; lia| clear - SCDR; lia]
      | ].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (SDICT RNG2 L4 HA m4 FR2 fc2) with (lo := ac_lo F) (pv := pv) (dp := A3 + 16) (d := inb) (z := z) (ds := ds);
        [ exact SR1 | exact ZP1 | exact SA1 | exact ZF1 | exact (GS_CK m4 GLOB4) | exact DICTB4 | exact IBY | zlenS; lia
        | clear - B3L; lia | left; zlenS; clear - ILEN B3L S1R; lia
        | (* the dictionary (from one byte below sc_dict's payload) lies apart from the stream (SCD) *)
          intros a Ha; split;
          [ intros Hs; unfold fp_strmA in Hs;
            destruct (SCD (ps, As, ns)
                        ltac:(apply in_or_app; right; apply in_or_app; left; apply LibRepAP.pay_arenaA_sub; exact INsblk))
              as [Xq|Xq]; unfold ab3_addr, ab3_size in Xq; cbn [fst snd] in Xq; zlenS; clear - Ha Hs Xq EPV SBSZ ILEN; lia
          | intros (b & blk & Hb & EB & Hr);
            destruct (SCD blk ltac:(apply in_or_app; right; apply in_or_app; right; exact (LibRepAP.bmapA_In _ _ _ _ EB)))
              as [Xq|Xq]; unfold ab3_addr, ab3_size in Hr, Xq; zlenS; clear - Ha Hr Xq ILEN; lia ]
        | (* the dictionary's slice of sc_dict's block *)
          intros P' n' H1 H2 H3; apply (A_ksiteA.blk_factsK AI _ _ _ _ _ p3 A3 32784 P' n' HP4 IN3B); zlenS; lia ]. }
    cbv beta. intros ms5 PO5. rewrite ER in PO5. cbv beta iota in PO5.
    destruct PO5 as (t0' & t1' & t2' & q1 & q2 & q3 & q4 & q5 & q6 & q7 & t3' & t4' & t5' & t6' & fc5 & m5 & -> & FRM5
                     & RCR & MU45 & WM45 & MI5 & RT5 & ST5 & SZ5 & SREP5).
    rewrite (unsigned_lit (ac_s1 F)) in MU45, ST5 by (clear - S1R; lia).
    apply evt_done.
    (* ---- the call's write set: the stream's z_stream and blocks, the free stack below s1 ---- *)
    assert (FW1 : Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> A_refileS.strm_XA L4 pv ds a)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.strm_ivlsA L4 pv ds)).
    { constructor.
      - intros a Ha. left. unfold LibRepA.fp_strmA. cbn [fst snd] in Ha. lia.
      - apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E a Ha. right. exists b, blk. cbn [fst snd] in Ha.
        split; [exact Hb|]. split; [exact E| exact Ha]. }
    assert (BLK1 : forall b blk, In b (LibRepA.def_blksA ds) -> L4 b = Some blk -> In blk LBL3)
      by (intros b blk _ E; exact (LibRepAP.bmapA_In _ _ _ _ E)).
    assert (FWB : Forall (fun iv : Z * Z => exists b, In b (LA3 ++ LBL3) /\ ab3_addr b <= fst iv
                                             /\ snd iv <= ab3_addr b + ab3_size b)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.strm_ivlsA L4 pv ds)).
    { constructor.
      - exists (ps, As, ns). split; [apply in_or_app; left; apply In_lib_arenaA; apply LibRepAP.pay_arenaA_sub; exact INsblk|].
        unfold ab3_addr, ab3_size. cbn [fst snd]. clear - EPV SBSZ. lia.
      - apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E. exists blk.
        split; [apply in_or_app; right; exact (BLK1 b blk Hb E)| cbn [fst snd]; lia]. }
    assert (FWL : Forall (fun iv : Z * Z => snd iv <= ATOP /\ AddrA.img_hi <= fst iv)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.strm_ivlsA L4 pv ds)).
    { constructor.
      - cbn [fst snd]. clear - EPV SBSZ SBL. lia.
      - apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E. cbn [fst snd].
        pose proof (blkA_range AI _ _ _ F LA3 LBL3 m4 blk HP4
                      ltac:(apply in_or_app; right; apply in_or_app; right; exact (BLK1 b blk Hb E))) as (Xa & _ & Xb).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in Xa. clear - Xa Xb. lia. }
    pose proof (A8_tailA.call_frame_okA AI F RNG2 s1' LA3 LBL3 m4 m5 _ _ (ac_s1 F) AOKs HP4 MU45 WM45 FW1
                  ltac:(clear - ESPn; lia)) as ZPC.
    pose proof (A8_tailA.call_heapA AI F RNG2 s1' LA3 LBL3 m4 m5 _ (ac_s1 F) AOKs HP4 MU45 WM45 FWB
                  ltac:(clear - S1R ESPn; lia)) as HP5.
    assert (AEF5 : aef_cells psegs PAEF_BLOCK PAEF_EXT m5 d2).
    { eapply (ATopKitA.aef_cells_munchNA _ m4 m5 d2 AEF4 MU45 WM45).
      apply Forall_app. split; [eapply Forall_impl; [| exact FWL]; intros iv Xa; exact (proj2 Xa)|].
      constructor; [cbn [fst snd]; clear - S1R AL; lia| constructor]. }
    (* ---- the slot re-filed at the same n (REFILE; the header facts by U's A6's hpk_setdict) ---- *)
    assert (EBLK : LibRepA.def_blksA dsr = LibRepA.def_blksA ds).
    { pose proof (proj1 K14) as B.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflInvBk.bk in B. injection B as E1' E2' E3' E4' E5' _ _ _.
      unfold LibRepA.def_blksA. rewrite E1', E2', E3', E4', E5'. reflexivity. }
    assert (EGZ : ds_gzhead dsr = ds_gzhead ds) by exact (proj1 (proj2 K14)).
    assert (DSH : ZtInvU.def_hdr_ok (d_t d2) hnv ds -> ZtInvU.def_hdr_ok (d_t d2) hnv dsr).
    { intros Dh. apply (A_deffU.dho_hpk _ _ ds dsr); [| exact Dh]. exact (proj2 (proj2 K14)). }
    destruct (REFILE F RNG2 d2 s1' m4 m5 c2 LA3 LBL3 errv3 HA slot z (zr_strm zr) ds dsr hnv hnv pv (ac_s1 F)
                AOKs MO4 LX4 DI2 SLT NTH2 PWS2 ltac:(clear - S1R; lia) ltac:(clear - ESPn; lia)
                ZPC HP5 AEF5 MI5 RT5 ST5 SREP5 EBLK (or_introl EGZ) DSH)
      as (MO5 & PR45 & DIR & LXR).
    set (dR := A_refileS.refile_dA d2 slot (zr_strm zr) dsr hnv) in *.
    pose proof (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG2 dR s1' m5 c2)
                  (ex_intro _ LA3 (ex_intro _ LBL3 (ex_intro _ errv3 MO5)))) as MCR.
    (* ---- what the call kept: target_run's frame, the locals ---- *)
    assert (AF5 : aframeA F T XK hv sn st h2 fsv m5).
    { apply (A4_ubA.aframe_keep4A F T XK hv sn st h2 fsv _ m4 m5 FSV AF4 MU45 WM45).
      apply A8_axA.disjoint_from_ForallA. apply Forall_app. split.
      - eapply Forall_impl; [| exact FWL]. intros iv (Xa & Xb). right. clear - Xa S1R. lia.
      - constructor; [cbn [fst snd]; right; lia| constructor]. }
    assert (AK5 : afkA F m5) by exact (ASpKitS.afk_keepVA AI F m4 m5 AOK PR45 AK4).
    destruct (A38_kitA.aframe_slots38A F T XK hv sn st h2 fsv m5 AF5) as (C456_5 & _).   (* r2: SHB at 456 (11-15: 512) *)
    (* ==== hstore slot K_DEF (zr_strm zr, dsr) hn ==== *)
    unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta.
    (* ---- the meter ---- *)
    pose proof (ATopKitA.mf_of_mfA _ _ _ MF24) as MF12.
    assert (MF0R : mf 6 d dR).
    { replace 6 with (6 + 0 + 0) by reflexivity.
      eapply mf_trans; [eapply mf_trans; [exact MF1'| exact MF12| lia| lia]| exact (ArmKitM2A.hstore_mf0 _ _ _ _ MF12)| lia| lia]. }
    assert (PCR : d_pc dR <= d_fe dR)
      by (pose proof (mf_pc _ _ _ MF0R) as Xa; pose proof (mf_fe _ _ _ MF0R) as Xb; clear - Xa Xb RM1 RM2 RM3; lia).
    assert (OBR : d_out_bytes dR + 239 < 2^63)
      by (pose proof (mf_out_bytes _ _ _ MF0R) as Xa; unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; clear - Xa RM3; lia).
    (* ---- strm->adler and its shadow byte, in the footprint ---- *)
    destruct (adler_of6A m5 L4 HA pv (zr_strm zr) dsr SREP5 PVT) as (CAD5 & SAD5 & ADR & PV0 & PV8).
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ _ ps As ns (pv + 96) 8 HP4 INsB ltac:(clear - EPV; lia)
                ltac:(clear - EPV SBSZ; lia) ltac:(lia)) as (_ & _ & RQ96 & RQS96).
    assert (RS96 : rngF RNG2 (Z.shiftr (pv + 96) 3 + SHB) 1).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in RQS96.
      eapply rng_sub; [exact RQS96| |];
        unfold SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PV0 PV8;
        Z.div_mod_to_equations; lia. }
    (* ==== a6A_s4: strm->adler behind its shadow check ; s2 = rc ; jal dsl_note ==== *)
    apply im_prefix.
    eapply (A6_segA.a6A_s4 FR2 fc5 _ RNG2 m5 (ac_s1 F) SHB pv (wz (zlength inb)) _ (wz (zs_adler (zr_strm zr))));
      [ exact (wz 0)   (* the walk's s2 binder: overwritten by `mv s2,a0` before the call, so no goal fixes it *)
      | clear - S1R; lia | clear - S1R; lia | unfold SHB; lia | clear - PV0; lia | clear - PVT; lia
      | rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB; clear - PVT PV0; Z.div_mod_to_equations; lia
      | exact MI5 | exact C456_5 | exact SAD5 | exact CAD5
      | exact (RSo2 456 ltac:(lia) ltac:(lia)) | exact RS96 | exact RQ96 | ].
    apply evt_done.
    (* ==== dsl_note(V, "def_setdict n=%lu rc=%d adler=%08lx\n", n, rc, adler) (NOTE) ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    { eapply (NOTE F RNG2 dR s1' m5 c2 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_setdict_n
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A6_lineA.sdict_line (zlength inb) (zr_rc zr) (zs_adler (zr_strm zr)))
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_lu (zlength inb);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i (zr_rc zr);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_lu (zs_adler (zr_strm zr))]
                A6_segA.A_FMT_def_setdictA (ac_s1 F) []);
        [ exact AOKs | exact FP2 | exact MCR | exact SMF0 | exact SMF3
        | unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A in *; clear - ESPn; lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; clear - ESPn; lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; clear - S1R; lia
        | vm_compute; reflexivity
        | cbn [A_nsiteS.args_staticA app];
          split; [cbn [A_nsiteS.arg_staticA]; split; [zlenS; lia| rewrite unsigned_lit by (zlenS; lia); reflexivity]|];
          split; [apply A8_tailA.arg_iA; [exact RCR| reflexivity]|];
          split; [cbn [A_nsiteS.arg_staticA]; split; [exact ADR| rewrite unsigned_lit by (clear - ADR; lia); reflexivity]| exact I]
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A6_lineA.zline_def_setdict' (zlength inb) (zr_rc zr)
                   (zs_adler (zr_strm zr)) ltac:(zlenS; lia) RCR ADR)
        | vm_compute; reflexivity
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A6_lineA.sdict_line_len _ _ _ ADR)
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A6_lineA.sdict_line_bytes _ _ _)
        | exact OBR | exact FRM5 ]. }
    cbv beta. intros [[] d6] s6' RNG6 ms6 (FPLE6 & PO6).
    destruct PO6 as (n0 & n1 & n2 & o0 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & n3 & n4 & n5 & n6 & FR6 & fc6 & m6 & -> & FRM6
                     & Ed6 & MC6 & PR56 & MU6 & WM6 & KP6).
    cbn [fst snd] in Ed6, MC6 |- *. subst d6. cbv beta.
    set (l1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A6_lineA.sdict_line (zlength inb) (zr_rc zr) (zs_adler (zr_strm zr))) in *.
    change (A_nsiteS.vnote_dA true l1 dR) with (vnote_d true l1 dR) in *.
    assert (LL1 : 1 <= zlength l1 <= 239) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A6_lineA.sdict_line_len _ _ _ ADR).
    assert (DI6 : dinv (vnote_d true l1 dR)) by (apply vnote_d_dinv; [clear - LL1; lia| exact OBR| exact DIR]).
    assert (MF06 : mf 7 d (vnote_d true l1 dR)).
    { replace 7 with (6 + 1) by reflexivity.
      eapply mf_trans; [exact MF0R| apply vnote_d_mf; [clear - LL1; lia| exact PCR]| lia| lia]. }
    assert (FPLE06 : fpk (ac_L F) RNG RNG6)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE02| exact FPLE6]).
    assert (FP6 : fpA F RNG6)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG2 RNG6 RNG _ _ m AOKs HP FPLE6 FP2).
    destruct (A38_kitA.frame_rngs38A F RNG6 AOK ESP FP6) as (RSo6 & RIMG6).
    (* ---- at m6: target_run's frame (at or above sp: the note keeps it), the locals, the preservation ---- *)
    assert (AF6 : aframeA F T XK hv sn st h2 fsv m6).
    { pose proof AF5 as AF5c. unfold aframeA in AF5c |- *.
      eapply A_hsiteA.rw_cells_agreeA; [exact AF5c|]. intros a Ha.
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T XK hv sn st h2 fsv FSV) in Ha. apply KP6. clear - Ha S1R. lia. }
    assert (AK6 : afkA F m6) by exact (ASpKitS.afk_keepVA AI F m5 m6 AOK PR56 AK5).
    assert (PR06 : presFA AI F (winVA F) m m6).
    { eapply (ASpPres.presFA_trans AI F); [exact PR03|].
      eapply (ASpPres.presFA_trans AI F); [exact PR34|].
      eapply (ASpPres.presFA_trans AI F); [exact PR45| exact PR56]. }
    assert (RCV : 0 <= rc_okZ (zr_rc zr) <= 2)
      by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (zr_rc zr =? 0); lia).
    (* ==== ret (rc_okZ rc): a6A_x (r2: s8 = (rc != 0); the op stays in s4, no reload) and the tail entry +0x566c ==== *)
    apply A_hsiteA.implMDA_retD'.
    eapply (A6_segA.a6A_x FR6 fc6 _ RNG6 m6 (zr_rc zr)); [ exact RCR | ].
    replace (wz (if zr_rc zr =? 0 then 0 else 1)) with (wz (rc_okZ (zr_rc zr)))
      by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; reflexivity).
    apply evt_done. cbv beta. left.
    change (wz A6_segA.A6_TAIL) with (Z_to_bv 64 A_tr_tailA.A_T_TAIL).   (* both target_run+0x566c *)
    eapply (A_tr_closeA.arm_tailQ_introA LIB hp AI glob_shzA F RNG RNG6 6%N (rc_okZ (zr_rc zr)) d (vnote_d true l1 dR) s6'
              T XK hv sn st h2 fsv m m6);
      [ exact RCV | ].
    eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG6 d (vnote_d true l1 dR) s6' m m6 _ T XK hv sn st h2 fsv 7);
      [ exact FPLE06 | exact FP6 | exact ESP | exact AOK | exact MC6 | exact AF6 | exact AK6
      | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR06| exact WVA]
      | exact DI6 | exact MF06 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM6 ].
  Qed.

  (** the two forms the machine record asks, by the contract's own lifts *)
  Theorem setdict6_Ax : arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 6%N.
  Proof. apply arm_stmtAx_of. exact setdict6_A. Qed.
  Theorem setdict6_AxT : arm_stmtAxT RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 6%N.
  Proof. apply arm_stmtAxT_of. exact setdict6_Ax. Qed.
End SetDict6A.
