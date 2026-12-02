(*                      (                     , row A_A05;        RA-1 / RA-2;                  ): THE r2 PORT,
   D17b/DUA/Tr2/Sp/A5_tuneA.v, from           's relabel e12 base (                                                   
   A5_tuneA.v). The theorem tune_A keeps its name and its statement form (ArmStmtA.arm_stmtA .. LIB hp .. 5 at the
   concrete instance); r2 changes, all mine, as         's r2 A6_setdictA (its header (1)-(7)):
   (1) the walk is my r2 D17b/DUA/Tr2/Seg/A_A05_head (        ) for the e12 A5_segA: the same segment names; r2 has NO
       a5A_s7a (r2 holds the op index in s8 across the arm and writes no frame word; A38_kitA r2 has no st496_closeA), so
       the 11-15 names m10 / XK / MC10 / AF10 / AK10 / PR10 stand for the read-6 state; a5A_s7 sets s8 = (rc != 0) and
       takes the shadow base back from the frame word 456 (r2 aframe_slots38A) to the tail +0x566c (A_tr_tailA.A_T_TAIL).
   (2) r7's s == NULL exit goes to r2's shared SKIP entry target_run+0x2ba0 (A_A16_walk.A16_SKIP), closed by          's
       A_tr_skipA (arm_skipQA / _introA / _closeA); r2 has no rc-2 tail (             ); my walk's a5A_null is unused.
   (3) the tail close is A_tr_closeA e2's arm_tailQA / _introA / _closeA (no s10 parameter); arm_stmtA's r2 binders have
       no s6 / s10 (arm_regsA fixes s6 .. s11).
   (4) RA-2: Hypothesis LAWS : AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA; the three image-range laws GS_ACI / ACI_FILE /
       ACI_BUF are Section Lets projected from it (al_gs_frame / al_aci_file / al_aci_buf).
   (5) r2's layout38A states the stack bound by ARM_STACK_A (= 2^17): unfolded once for lia.
   (6)     , proof only: the want_def call's trace memberships by a list walk (was tauto over the context) and two of its
       lias on the facts they need (        's A6 fix).
   The 11-15 headers follow. *)
(* r1 = r0          OVER THE CONTRACT SET r4 (          ): NO STATEMENT CHANGED; the want_def site's out-slot
   bullet (the frame's low part is 568 bytes) right after the frame's equation.
   r0 (      ,                 ,           ; G2, the ASan ORIGINAL image, zlib 1.4). UNREAD. Nothing is called proved.
   THE TOP OF ARM 5 (OP_DEF_TUNE) OF THE ORIGINAL target_run: THE CONTRACT's STATEMENT `arm_stmtA .. 5`
   (Orig/DslSpec/ArmStmtA r3         ), word for word, AT THE CONCRETE LIBRARY REPRESENTATION. It replaces the
   mover's twin (red: it names the patched dsl_step entry and exit and the dsl_u16 calls).
   THE PATCHED TOP (       's DUA/Sp/A5_tuneA) stated the arm over Section representation variables with three laws
   as hypotheses (LR_FRAMEc, LR_VM, SREP_DA); the only reader of the arm (ASpMachI4a.arm5_I) takes it at the concrete
   representation, where the three hold (      's A_libfullA). This top is stated there directly, as arms 4 and 6:
   the theorem keeps its name [tune_A]; the three laws are no hypotheses any more.
   THE MODEL IS THE PATCHED ARM's (ZArmsGen.op_def_tune: no driver check, no refusal).
   THE PATH (over my Orig/DUA/Sp/A5_segA         ):
   - a5A_s1: want_def(V, NULL) (WSITE, hn = 0);
   - SEVEN INLINED PROGRAM BYTE READS (a5A_r1 .. a5A_r7; the patched arm called dsl_u16 three times and read one
     byte inline): the model's three bounded reads are two byte reads each (A38_kitA.bounded_snd38, ArmKitM1A's
     bounded_sim and u16_two_u8), its choice one byte read; EACH READ IS CLOSED by A38_kitA.rd8_closeA (the
     invariant at the model's byte read; the frame, the locals, the preservation, dinv and the meter ride along);
   - a5A_s7a, between reads 6 and 7: THE OP INDEX IS STORED IN THE FRAME WORD 496 (the arm overwrites s5 with the
     chain operand): closed by A38_kitA.st496_closeA;
   - a5A_r7's end: s == NULL goes to THE rc 2 ENTRY + 0x2fa8 (      's arm_rc2QA); else a5A_sJ (the operands:
     three "mod 259" and "mod 128 + 1") and deflateTune(s, good, lazy, nice, chain) (TUNE, the library statement,
     a hypothesis as in the patched top), the slot re-filed at the same n (REFILE);
   - a5A_s6 and the note (NOTE), a5A_s7: s6 = (rc != 0), s8 and s5 reloaded from the frame, THE TAIL ENTRY + 0x58f4
     (      's arm_tailQA).
   THE WALK's POST IS THE DISJUNCTION arm_tailQA \/ arm_rc2QA, as arm 6's.
   The arm has no local: afkA rides through every step.
   LOCAL: [dtune_blks5] and the note line's five lemmas (the patched top's l.71-114, byte for byte under the Orig
   module paths), [bounded258_5] (the patched top's), [bnd258_5] (the model's bounded 258 as the machine's two
   bytes). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameA FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_bounded.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require U_zlinesD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA A_hsiteS A_hsiteA ArmKit25A ArmFrameA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA ShadowKitA A_nsiteS ArmKitM1A ArmKitM2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wdsiteS A_ksiteS A_ksiteA LibRepAP A_refileS A_refileA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A8_tailA A8_axA A_inlrdPA A_tr_tailA A_tr_closeA AFrameWA ASpPres AFpZoneA ATopKitA ASpKitS A4_ubA A38_kitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A05_head.   (*           r2: the arm's walk (        ), for the e12 A5_segA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_tr_skipA.   (*           r2: the SKIP close (         ,         ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A16_walk.   (* A16_SKIP = target_run+0x2ba0 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_d2wStmt ZdRepA ZdDeflRepA ZdStmtA ZdStmt2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU ZtKeepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdHdrpApiU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require AsanLawsA_r2.   (*           r2: RA-2's LAWS bundle *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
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
Local Notation im_prefix := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
Local Notation im_mono := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
Local Notation PAi := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i.

(* VERBATIM: the patched A5_tuneA.v l.71-114 (module paths with an Orig twin gain `Orig.`) *)
(** deflateTune keeps the stream's blocks (U's A5.dtune_blks, restated) *)
Lemma dtune_blks5 : forall ds g l n c ds' rc, DeflateApi2.deflateTune_m ds g l n c = (ds', rc) ->
  def_blksA ds' = def_blksA ds.
Proof.
  intros ds g l n c ds' rc E. unfold DeflateApi2.deflateTune_m in E.
  destruct (Deflate.deflateStateCheck ds); injection E as <- _; [reflexivity| destruct ds; reflexivity].
Qed.

(** the note's line, dsl.c's "def_tune g=%d l=%d n=%d c=%d rc=%d\n" (A19_iprimeA's renderer lengths, restated) *)
Lemma udigits_aux_length5 : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length5 : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length5 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length5 : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length5 (- v)). pose proof (udecZ_length5 v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma tune_line_len5 : forall g l n c r,
  1 <= zlength (DslBytes.s "def_tune g="%string ++ sdecZ g ++ DslBytes.s " l="%string ++ sdecZ l
                ++ DslBytes.s " n="%string ++ sdecZ n ++ DslBytes.s " c="%string ++ sdecZ c
                ++ DslBytes.s " rc="%string ++ sdecZ r ++ DslZlib.nl) <= 239.
Proof.
  intros g l n c r. unfold zlength, DslZlib.nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length5 g) as L1. pose proof (sdecZ_length5 l) as L2. pose proof (sdecZ_length5 n) as L3.
  pose proof (sdecZ_length5 c) as L4. pose proof (sdecZ_length5 r) as L5.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ g). generalize dependent (sdecZ l). generalize dependent (sdecZ n).
  generalize dependent (sdecZ c). generalize dependent (sdecZ r). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add String.length]. lia.
Qed.
Lemma tune_line_bytes5 : forall g l n c r,
  Forall (fun ch => 0 <= ch < 256) (DslBytes.s "def_tune g="%string ++ sdecZ g ++ DslBytes.s " l="%string ++ sdecZ l
                                    ++ DslBytes.s " n="%string ++ sdecZ n ++ DslBytes.s " c="%string ++ sdecZ c
                                    ++ DslBytes.s " rc="%string ++ sdecZ r ++ DslZlib.nl).
Proof.
  intros g l n c r. unfold DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

(** the model's operands as the machine computes them (the patched top's bounded258_5) *)
Lemma bounded258_5 : forall c P, bounded_val c P 258 = u16_val c P mod 259.
Proof. intros c P. unfold bounded_val, cap_clamp. reflexivity. Qed.

(** the model's bounded read at 258 from the machine's two bytes: the low byte at [c], the high byte at the record
    after it (the original reads the two bytes inline; the patched arm called dsl_u16) *)
Lemma bnd258_5 : forall (hp' : option zobj -> Z -> Prop) (PAY CFG : Z) (d : DS) (c : vmc),
  vm_rel hp' PAY CFG d c -> vm_wf d ->
  Z.of_N (fst (ArmKitM1A.boundedDA TUNE_LEN_MAX d))
  = (u8_val (set_pc c (u8_pc c)) (to_bytes (d_prog d)) * 256 + u8_val c (to_bytes (d_prog d))) mod 259.
Proof.
  intros hp' PAY CFG d c R WF.
  rewrite (proj1 (ArmKitM1A.bounded_sim hp' PAY CFG TUNE_LEN_MAX d c R WF)).
  rewrite bounded258_5. rewrite (proj1 (ArmKitM1A.u16_two_u8 c (to_bytes (d_prog d)))). f_equal. lia.
Qed.

Section TuneA.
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

  (** the arm family has op_def_tune at index 5: THE SAME MODEL as the patched arm's *)
  Hypothesis Z5 : zstepD 5%N = ZArmsGen.op_def_tune (amallocD RESV) afreeD psa_so set_so_psa.
  (**           r2 (       RA-2, as         's r2 A6_setdictA): the ASan laws are the placed bundle, a Section
      HYPOTHESIS; the image ranges the closes read (11-15: three Section hypotheses of these very types) are its
      projections *)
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
  (** the sites: want_def, the note; the slot's re-file after an in-place call *)
  Hypothesis WSITE : A_wdsiteS.want_def_siteA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  Hypothesis REFILE : A_refileS.refile_defA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA hp AI glob_shzA.
  (** the call (ZdStmt2A's deflateTune_stmtA) *)
  Hypothesis TUNE : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflateTune_stmtA.

  (** THE STATEMENT: the contract's arm_stmtA at k = 5, word for word *)
  Theorem tune_A : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 5%N.
  Proof.
    unfold arm_stmtA.
    (* r2 (as         's A6_setdictA): arm_regsA fixes s6 .. s11 (s6 = SHB, s10 = V): no s6 / s10 binders *)
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] BOK BLE BSK NB0 ARS -> -> -> FRM.
    (* ==== the split: the walk to the tail entry or (r2) to the SKIP entry +0x2ba0, then the closes (A_tr_closeA e2's
            tail close;          's A_tr_skipA; r2 has no rc-2 tail,              ) ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (fun p s' RNG' ms' =>
                 A_tr_closeA.arm_tailQA LIB hp AI glob_shzA F RNG 5%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
                   p s' RNG' ms'
                 \/ A_tr_skipA.arm_skipQA LIB hp AI glob_shzA F RNG 5%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
                      p s' RNG' ms')).
    2: { intros a d' s' RNG' ms' HQ. cbv beta in HQ. destruct HQ as [HQ|HQ].
         - exact (A_tr_closeA.arm_tailQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                    F RNG 5%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 AOK ESP eq_refl BOK BLE BSK
                    a d' s' RNG' ms' HQ).
         - exact (A_tr_skipA.arm_skipQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                    F RNG 5%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 AOK ESP eq_refl BOK BLE BSK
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
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO). unfold VSIZE in VLO.
    (* r2: layout38A states the stack bound by ARM_STACK_A (= 2^17, ArmStmtA l.328), a Definition lia cannot read *)
    unfold ARM_STACK_A in S1R.
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 5%N d) with (zstepD 5%N d).
    rewrite Z5. unfold ZArmsGen.op_def_tune.
    (* ---- target_run's frame, split at the out slot (the form want_def's site takes) ---- *)
    pose proof AF as AF0c. unfold aframeA, aframe_cells in AF0c.
    set (flo := aflo_cells (ac_fr F) T X) in *.
    set (fhi := afhi_cells sn st h2 fsv) in *.
    assert (FSZw : forall w, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704).
    { intros w. change (flo ++ C8 w :: fhi) with (aframe_cells (ac_fr F) T X w sn st h2 fsv).
      rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV). reflexivity. }
    (* ==== a5A_s1: a0 = V ; a1 = NULL ; jal want_def ==== *)
    apply im_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 5%N) with A_A05_head.A5_ENTRY.
    eapply (A_A05_head.a5A_s1 FR fc (ac_s1 F) (V_A F) _ RNG m).
    apply evt_done.
    (* ==== w <- want_def (WSITE, hn = 0) ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    { eapply (WSITE F RNG d s m c LA LBL errv 0 (ac_s1 F) flo fhi hv);
        [ exact AOKs | exact FP | exact MO0 | exact DI | exact SMF0 | exact SMF3
        | apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity]
        | unfold A_d2wStmt.D2W_FREE_RAS;
          (* r2 (    , proof only, as         's r2 A6_setdictA): each trace's membership by walking the list's
             disjunction, not tauto over the whole context *)
          repeat (apply Forall_cons; [apply atraces_inA; [exact ATR| unfold ATRACES_A; cbn [In];
                                                          repeat first [left; reflexivity | right]]|]); apply Forall_nil
        | exact PLP | exact ROOM | exact ARS | exact AF0c
        | rewrite (FSZw hv); first [ solve [clear - ESPn S1R; lia] | lia ]
        | assert (FLO : Z.of_nat (cells_size flo) = 568) by reflexivity; clear - FLO ESPn; lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | unfold ARM_STACK_A, A_wdsiteS.WD_STACK_A, KILL_STACK_A; first [ solve [clear - ESPn ALS S1R; lia] | lia ]
        | left; reflexivity
        | unfold A_A05_head.A5_RET_WD; rewrite unsigned_lit by (cbn; lia); reflexivity
        | exact FRM ]. }
    cbv beta. intros [w d1] s1' RNG1 ms1 (FPLE1 & PO1).
    cbv beta iota delta [A_wdsiteS.wdA_postA] in PO1.
    destruct PO1 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR1 & fc1 & m3 & c1 & pv & hv'
                     & -> & FRM1 & MC3 & FRC3 & PR3 & DI1 & MF1 & WV13 & WR).
    cbn [fst snd].
    pose proof (ATopKitA.mf_of_mfA _ _ _ MF1) as MF1'.
    assert (FP1 : fpA F RNG1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG1 RNG _ _ m AOKs HP FPLE1 FP).
    destruct (A38_kitA.frame_rngs38A F RNG1 AOK ESP FP1) as (RSo1 & RIMG1).
    assert (HV0 : hv' = hv) by (destruct w as [[[[slot0 hn0] z0] ds0]|];
                                 [destruct WR as (_ & _ & _ & _ & _ & Xh); cbn [Z.eqb] in Xh; exact Xh
                                 | destruct WR as (_ & Xh); exact (Xh eq_refl)]).
    subst hv'.
    assert (PVR : 0 <= pv < 2^64)
      by (destruct w as [[[[slot0 hn0] z0] ds0]|]; [destruct WR as (Xh & _); lia| destruct WR as [-> _]; lia]).
    assert (AF3 : aframeA F T X hv sn st h2 fsv m3) by exact FRC3.
    assert (AK3 : afkA F m3) by exact (ASpKitS.afk_keepVA AI F m m3 AOK PR3 AK).
    (* ==== the model: good, lazy, nice <- dsl_bounded 258 (three 16-bit reads) ; c <- dsl_choice 128 ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG1 (DslPrimD.dsl_bounded Lz TUNE_LEN_MAX) (ArmKitM1A.boundedDA TUNE_LEN_MAX));
      [intros st0; apply ArmKitM1A.dsl_bounded_runA|].
    set (d2 := snd (ArmKitM1A.boundedDA TUNE_LEN_MAX d1)) in *.
    apply (A_hsiteA.implMDA_run_bind RNG1 (DslPrimD.dsl_bounded Lz TUNE_LEN_MAX) (ArmKitM1A.boundedDA TUNE_LEN_MAX));
      [intros st0; apply ArmKitM1A.dsl_bounded_runA|].
    set (d3 := snd (ArmKitM1A.boundedDA TUNE_LEN_MAX d2)) in *.
    apply (A_hsiteA.implMDA_run_bind RNG1 (DslPrimD.dsl_bounded Lz TUNE_LEN_MAX) (ArmKitM1A.boundedDA TUNE_LEN_MAX));
      [intros st0; apply ArmKitM1A.dsl_bounded_runA|].
    set (d4 := snd (ArmKitM1A.boundedDA TUNE_LEN_MAX d3)) in *.
    apply (A_hsiteA.implMDA_run_bind RNG1 (DslPrimD.dsl_choice TUNE_CHAIN_MAX) (A_hsiteA.choiceDA TUNE_CHAIN_MAX));
      [intros st0; apply A_hsiteA.dsl_choice_runA|].
    assert (ECH : A_hsiteA.choiceDA TUNE_CHAIN_MAX d4
                  = ((Z.to_N (fst (A_hsiteS.u8DA d4)) mod TUNE_CHAIN_MAX)%N, snd (A_hsiteS.u8DA d4)))
      by (unfold A_hsiteA.choiceDA; destruct (A_hsiteS.u8DA d4); reflexivity).
    rewrite ECH. cbn [fst snd].
    set (d5 := snd (A_hsiteS.u8DA d4)) in *.
    (* the D-states between the byte reads: d1 -> da -> d2 -> db -> d3 -> dc -> d4 -> d5 *)
    set (da := snd (A_hsiteS.u8DA d1)) in *.
    set (db := snd (A_hsiteS.u8DA d2)) in *.
    set (dc := snd (A_hsiteS.u8DA d3)) in *.
    assert (ED2 : d2 = snd (A_hsiteS.u8DA da)) by exact (A38_kitA.bounded_snd38 TUNE_LEN_MAX d1).
    assert (ED3 : d3 = snd (A_hsiteS.u8DA db)) by exact (A38_kitA.bounded_snd38 TUNE_LEN_MAX d2).
    assert (ED4 : d4 = snd (A_hsiteS.u8DA dc)) by exact (A38_kitA.bounded_snd38 TUNE_LEN_MAX d3).
    pose proof (A_ksiteS.mfa_prog _ _ _ MF1) as EPG1.
    assert (PLP1 : 0 < zlength (d_prog d1)) by (rewrite EPG1; exact PLP).
    set (P := to_bytes (d_prog d1)).
    (* ==== read 1 (a5A_r1), at d1 / c1 / m3 ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1) MC3) as (LA3 & LBL3 & errv3 & MO3).
    pose proof MO3 as (_ & REL3 & WF3 & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1 LA3 LBL3 errv3 AOKs FP1 MO3 PLP1)
      as (V3 & PB3 & MI3 & PRE3 & PL3 & SZP3 & RV3 & RP3 & FV3 & FP3 & FPS3 & _).
    apply im_prefix.
    eapply (A_A05_head.a5A_r1 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m3 c1 P);
      [ exact V3 | exact PB3 | exact MI3 | exact PRE3 | exact PL3 | exact SZP3 | exact RV3 | exact RP3 | exact FV3
      | exact FP3 | exact FPS3 | ].
    intros m4 ya1 yb1 V4 _ MI4 _ MU34 WM34.
    destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG1 m d 6 d1 da s1' m3 m4 c1 LA3 LBL3 errv3
                T X hv sn st h2 fsv AOK ESP MO3 eq_refl DI1 MF1' ltac:(lia) FSV AF3 AK3 PR3 V4 MI4 MU34 WM34)
      as (UB1 & MC4 & AF4 & AK4 & PR4 & DIa & MFa & KDa).
    set (ca := set_pc c1 (u8_pc c1)) in *.
    pose proof (proj1 KDa) as EPa.
    assert (PLPa : 0 < zlength (d_prog da)) by (rewrite EPa; exact PLP1).
    (* ==== read 2 (a5A_r2), at da / ca / m4 ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 da s1' m4 ca) MC4) as (LA4 & LBL4 & errv4 & MO4).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG1 da s1' m4 ca LA4 LBL4 errv4 AOKs FP1 MO4 PLPa)
      as (V4' & PB4 & MI4' & PRE4 & PL4 & SZP4 & RV4 & RP4 & FV4 & FP4 & FPS4 & _).
    rewrite EPa in PB4, PRE4.
    change (wz (mv_frame_end c1)) with (wz (mv_frame_end ca)).
    eapply (A_A05_head.a5A_r2 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m4 ca P);
      [ exact V4' | exact PB4 | exact MI4' | exact PRE4 | exact PL4 | exact SZP4 | exact RV4 | exact RP4 | exact FV4
      | exact FP4 | exact FPS4 | ].
    intros m5 ya2 yb2 V5 _ MI5 _ MU45 WM45.
    destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG1 m d 6 da d2 s1' m4 m5 ca LA4 LBL4 errv4
                T X hv sn st h2 fsv AOK ESP MO4 ED2 DIa MFa ltac:(lia) FSV AF4 AK4 PR4 V5 MI5 MU45 WM45)
      as (UB2 & MC5 & AF5 & AK5 & PR5 & DI2 & MF2 & Ka2).
    set (cb := set_pc ca (u8_pc ca)) in *.
    assert (KD2 : A_hsiteA.dkeepA d1 d2) by exact (dkeepA_trans _ _ _ KDa Ka2).
    pose proof (proj1 KD2) as EP2.
    assert (PLP2 : 0 < zlength (d_prog d2)) by (rewrite EP2; exact PLP1).
    (* ==== read 3 (a5A_r3), at d2 / cb / m5 ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d2 s1' m5 cb) MC5) as (LA5 & LBL5 & errv5 & MO5).
    pose proof MO5 as (_ & REL5 & WF5 & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG1 d2 s1' m5 cb LA5 LBL5 errv5 AOKs FP1 MO5 PLP2)
      as (V5' & PB5 & MI5' & PRE5 & PL5 & SZP5 & RV5 & RP5 & FV5 & FP5 & FPS5 & _).
    rewrite EP2 in PB5, PRE5.
    change (wz (mv_frame_end ca)) with (wz (mv_frame_end cb)).
    eapply (A_A05_head.a5A_r3 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m5 cb P);
      [ exact V5' | exact PB5 | exact MI5' | exact PRE5 | exact PL5 | exact SZP5 | exact RV5 | exact RP5 | exact FV5
      | exact FP5 | exact FPS5 | ].
    intros m6 ya3 yb3 V6 _ MI6 _ MU56 WM56.
    destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG1 m d 6 d2 db s1' m5 m6 cb LA5 LBL5 errv5
                T X hv sn st h2 fsv AOK ESP MO5 eq_refl DI2 MF2 ltac:(lia) FSV AF5 AK5 PR5 V6 MI6 MU56 WM56)
      as (UB3 & MC6 & AF6 & AK6 & PR6 & DIb & MFb & K2b).
    set (cc := set_pc cb (u8_pc cb)) in *.
    assert (KDb : A_hsiteA.dkeepA d1 db) by exact (dkeepA_trans _ _ _ KD2 K2b).
    pose proof (proj1 KDb) as EPb.
    assert (PLPb : 0 < zlength (d_prog db)) by (rewrite EPb; exact PLP1).
    (* ==== read 4 (a5A_r4), at db / cc / m6 ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 db s1' m6 cc) MC6) as (LA6 & LBL6 & errv6 & MO6).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG1 db s1' m6 cc LA6 LBL6 errv6 AOKs FP1 MO6 PLPb)
      as (V6' & PB6 & MI6' & PRE6 & PL6 & SZP6 & RV6 & RP6 & FV6 & FP6 & FPS6 & _).
    rewrite EPb in PB6, PRE6.
    change (wz (mv_frame_end cb)) with (wz (mv_frame_end cc)).
    eapply (A_A05_head.a5A_r4 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m6 cc P);
      [ exact V6' | exact PB6 | exact MI6' | exact PRE6 | exact PL6 | exact SZP6 | exact RV6 | exact RP6 | exact FV6
      | exact FP6 | exact FPS6 | ].
    intros m7 ya4 yb4 V7 _ MI7 _ MU67 WM67.
    destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG1 m d 6 db d3 s1' m6 m7 cc LA6 LBL6 errv6
                T X hv sn st h2 fsv AOK ESP MO6 ED3 DIb MFb ltac:(lia) FSV AF6 AK6 PR6 V7 MI7 MU67 WM67)
      as (UB4 & MC7 & AF7 & AK7 & PR7 & DI3 & MF3 & Kb3).
    set (cd := set_pc cc (u8_pc cc)) in *.
    assert (KD3 : A_hsiteA.dkeepA d1 d3) by exact (dkeepA_trans _ _ _ KDb Kb3).
    pose proof (proj1 KD3) as EP3.
    assert (PLP3 : 0 < zlength (d_prog d3)) by (rewrite EP3; exact PLP1).
    (* ==== read 5 (a5A_r5), at d3 / cd / m7 ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d3 s1' m7 cd) MC7) as (LA7 & LBL7 & errv7 & MO7).
    pose proof MO7 as (_ & REL7 & WF7 & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG1 d3 s1' m7 cd LA7 LBL7 errv7 AOKs FP1 MO7 PLP3)
      as (V7' & PB7 & MI7' & PRE7 & PL7 & SZP7 & RV7 & RP7 & FV7 & FP7 & FPS7 & _).
    rewrite EP3 in PB7, PRE7.
    change (wz (mv_frame_end cc)) with (wz (mv_frame_end cd)).
    eapply (A_A05_head.a5A_r5 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m7 cd P);
      [ exact V7' | exact PB7 | exact MI7' | exact PRE7 | exact PL7 | exact SZP7 | exact RV7 | exact RP7 | exact FV7
      | exact FP7 | exact FPS7 | ].
    intros m8 ya5 yb5 V8 _ MI8 _ MU78 WM78.
    destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG1 m d 6 d3 dc s1' m7 m8 cd LA7 LBL7 errv7
                T X hv sn st h2 fsv AOK ESP MO7 eq_refl DI3 MF3 ltac:(lia) FSV AF7 AK7 PR7 V8 MI8 MU78 WM78)
      as (UB5 & MC8 & AF8 & AK8 & PR8 & DIc & MFc & K3c).
    set (ce := set_pc cd (u8_pc cd)) in *.
    assert (KDc : A_hsiteA.dkeepA d1 dc) by exact (dkeepA_trans _ _ _ KD3 K3c).
    pose proof (proj1 KDc) as EPc.
    assert (PLPc : 0 < zlength (d_prog dc)) by (rewrite EPc; exact PLP1).
    (* ==== read 6 (a5A_r6), at dc / ce / m8 ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 dc s1' m8 ce) MC8) as (LA8 & LBL8 & errv8 & MO8).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG1 dc s1' m8 ce LA8 LBL8 errv8 AOKs FP1 MO8 PLPc)
      as (V8' & PB8 & MI8' & PRE8 & PL8 & SZP8 & RV8 & RP8 & FV8 & FP8 & FPS8 & _).
    rewrite EPc in PB8, PRE8.
    change (wz (mv_frame_end cd)) with (wz (mv_frame_end ce)).
    eapply (A_A05_head.a5A_r6 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m8 ce P);
      [ exact V8' | exact PB8 | exact MI8' | exact PRE8 | exact PL8 | exact SZP8 | exact RV8 | exact RP8 | exact FV8
      | exact FP8 | exact FPS8 | ].
    intros m9 ya6 yb6 V9 _ MI9 _ MU89 WM89.
    destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG1 m d 6 dc d4 s1' m8 m9 ce LA8 LBL8 errv8
                T X hv sn st h2 fsv AOK ESP MO8 ED4 DIc MFc ltac:(lia) FSV AF8 AK8 PR8 V9 MI9 MU89 WM89)
      as (UB6 & MC9 & AF9 & AK9 & PR9 & DI4 & MF4 & Kc4).
    set (cg := set_pc ce (u8_pc ce)) in *.
    assert (KD4 : A_hsiteA.dkeepA d1 d4) by exact (dkeepA_trans _ _ _ KDc Kc4).
    pose proof (proj1 KD4) as EP4.
    assert (PLP4 : 0 < zlength (d_prog d4)) by (rewrite EP4; exact PLP1).
    (* ==== r2 (         ): NO a5A_s7a. r2 holds the op index in s8 across the arm and writes no frame word (my walk
            Seg/A_A05_head; A38_kitA r2 has no st496_closeA), so the 11-15 names m10 / XK / MC10 / AF10 / AK10 / PR10 below
            stand for the read-6 state m9 / X / MC9 / AF9 / AK9 / PR9 (as         's r2 A6_setdictA does at its entry) ==== *)
    set (m10 := m9) in *. set (XK := X) in *.
    pose proof MC9 as MC10. pose proof AF9 as AF10. pose proof AK9 as AK10. pose proof PR9 as PR10.
    (* ---- the model's operands from the machine's bytes (bnd258_5 at d1 / d2 / d3) ---- *)
    set (good := (u8_val ca P * 256 + u8_val c1 P) mod 259).
    set (lazy := (u8_val cc P * 256 + u8_val cb P) mod 259).
    set (nice := (u8_val ce P * 256 + u8_val cd P) mod 259).
    set (chain := u8_val cg P mod 128 + 1).
    assert (GV1 : Z.of_N (fst (ArmKitM1A.boundedDA TUNE_LEN_MAX d1)) = good)
      by exact (bnd258_5 hp (ac_pay F) (ac_cfg F) d1 c1 REL3 WF3).
    assert (GV2 : Z.of_N (fst (ArmKitM1A.boundedDA TUNE_LEN_MAX d2)) = lazy)
      by (rewrite (bnd258_5 hp (ac_pay F) (ac_cfg F) d2 cb REL5 WF5), EP2; reflexivity).
    assert (GV3 : Z.of_N (fst (ArmKitM1A.boundedDA TUNE_LEN_MAX d3)) = nice)
      by (rewrite (bnd258_5 hp (ac_pay F) (ac_cfg F) d3 cd REL7 WF7), EP3; reflexivity).
    assert (GDR : 0 <= good < 259) by (subst good; apply Z.mod_pos_bound; lia).
    assert (LZR : 0 <= lazy < 259) by (subst lazy; apply Z.mod_pos_bound; lia).
    assert (NCR : 0 <= nice < 259) by (subst nice; apply Z.mod_pos_bound; lia).
    assert (CHR : 1 <= chain <= 128)
      by (subst chain; pose proof (Z.mod_pos_bound (u8_val cg P) 128 ltac:(lia)) as Xm; clear - Xm; lia).
    (* ==== read 7 (a5A_r7), at d4 / cg / m10 ; then s == NULL -> the rc 2 entry | the arithmetic block ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d4 s1' m10 cg) MC10) as (LA10 & LBL10 & errv10 & MO10).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG1 d4 s1' m10 cg LA10 LBL10 errv10 AOKs FP1 MO10 PLP4)
      as (V10' & PB10 & MI10' & PRE10 & PL10 & SZP10 & RV10 & RP10 & FV10 & FP10 & FPS10 & _).
    rewrite EP4 in PB10, PRE10.
    change (wz (mv_frame_end ce)) with (wz (mv_frame_end cg)).
    eapply (A_A05_head.a5A_r7 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m10 pv cg P);
      [ exact V10' | exact PB10 | exact MI10' | exact PRE10 | exact PL10 | exact SZP10 | exact RV10 | exact RP10
      | exact FV10 | exact FP10 | exact FPS10 | exact PVR | | ].
    - (* ===== want_def gave NULL: SKIP, by r2's shared SKIP entry +0x2ba0 (A_A16_walk.A16_SKIP; s8 = the op), closed by
                        's A_tr_skipA (                   never walk it again; my walk's a5A_null stays unused) ===== *)
      intros m11 ya7 yb7 yc7 PZ V11 _ MI11 _ MU1011 WM1011.
      destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG1 m d 6 d4 d5 s1' m10 m11 cg LA10 LBL10
                  errv10 T XK hv sn st h2 fsv AOK ESP MO10 eq_refl DI4 MF4 ltac:(lia) FSV AF10 AK10 PR10 V11 MI11
                  MU1011 WM1011)
        as (UB7 & MC11 & AF11 & AK11 & PR11 & DI5 & MF5 & K45).
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WR as (Xp & _); exfalso; clear - Xp PZ; lia|].
      apply evt_done. cbv beta iota zeta.
      apply A_hsiteA.implMDA_retD'.
      apply evt_done. cbv beta. right.
      change (wz A_A05_head.A5_NULL) with (wz A_A16_walk.A16_SKIP).
      eapply (A_tr_skipA.arm_skipQ_introA LIB hp AI glob_shzA F RNG RNG1 5%N d d5 s1' T XK hv sn st h2 fsv m m11).
      eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG1 d d5 s1' m m11 _ T XK hv sn st h2 fsv 6);
        [ exact FPLE1 | exact FP1 | exact ESP | exact AOK | exact MC11 | exact AF11 | exact AK11
        | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR11| exact WVA]
        | exact DI5 | exact MF5 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM1 ].
    - (* ===== want_def gave the stream at pv: deflateTune ===== *)
      intros m11 ya7 yc7 PNZ V11 _ MI11 _ MU1011 WM1011.
      destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG1 m d 6 d4 d5 s1' m10 m11 cg LA10 LBL10
                  errv10 T XK hv sn st h2 fsv AOK ESP MO10 eq_refl DI4 MF4 ltac:(lia) FSV AF10 AK10 PR10 V11 MI11
                  MU1011 WM1011)
        as (UB7 & MC11 & AF11 & AK11 & PR11 & DI5 & MF5 & K45).
      set (ch := set_pc cg (u8_pc cg)) in *.
      destruct w as [[[[slot hnv] z] ds]|]; [| destruct WR as [PV0 _]; exfalso; exact (PNZ PV0)].
      destruct WR as (PVP & SLT & HNR & NTH & PWSL & _).
      assert (KD5 : A_hsiteA.dkeepA d1 d5) by exact (dkeepA_trans _ _ _ KD4 K45).
      pose proof KD5 as (_ & _ & _ & KH15 & _).
      assert (NTH5 : nthN slot (d_h d5) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |})
        by (rewrite KH15; exact NTH).
      assert (PWS5 : nthN slot (pws ch) 0 = pv) by exact PWSL.
      assert (CHN : 1 + Z.of_N (Z.to_N (fst (A_hsiteS.u8DA d4)) mod TUNE_CHAIN_MAX) = chain).
      { rewrite UB7, EP4. fold P. subst chain.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range cg P) as BR8.
        unfold TUNE_CHAIN_MAX. rewrite N2Z.inj_mod, Z2N.id by lia. change (Z.of_N 128) with 128. lia. }
      apply evt_done.
      (* ---- the model: its pure part, then the slot's re-file (hstore) ---- *)
      cbv beta iota zeta.
      rewrite GV1, GV2, GV3, CHN.
      destruct (DeflateApi2.deflateTune_m ds good lazy nice chain) as [ds' rcv] eqn:ETU.
      cbv beta iota.
      unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta.
      set (Dp := A_refileS.refile_dA d5 slot z ds' hnv).
      change (sd_h d5 (set_nthN slot (d_h d5) {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := hnv |})) with Dp.
      (* ---- the slot's stream at m11, and what the call asks of it (A8_tailA.a8A_callpreA, from sp = s1) ---- *)
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d5 s1' m11 ch) MC11) as (LAt & LBLt & errvt & MOt).
      pose proof MOt as (Vt & RELt & WFt & CHt & SCRt & HPt & LRt & AEFt & SOt & PAYt & CFGt & IB1t & IB2t & IB3t & ERRt
                         & SPCt & MIt & STKt & AUXt & RTt & SZSt & SWt & SZVt & GSt & VHt & PENt).
      fold (LBa F LAt LBLt) in HPt.
      destruct LRt as (HAt & LXt).
      pose proof (A8_tailA.a8A_callpreA AI glob_shzA F RNG1 d5 s1' m11 ch LAt LBLt errvt HAt slot z ds hnv pv
                    (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.TUNE_STACK_A
                    (wz A_A05_head.A5_RET_TUNE) fc1 AOKs FP1 MOt LXt SLT NTH5 PWS5
                    ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.TUNE_STACK_A; lia)
                    ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.TUNE_STACK_A;
                          clear - ESPn; lia)
                    ltac:(clear - ESPn; lia)
                    ltac:(clear - A32 ESPn; Z.div_mod_to_equations; lia) ltac:(vm_compute; reflexivity) FRM1)
        as (SRt & ZPt & SAt & ZFt).
      (* ==== a5A_sJ: the operands ; deflateTune(s, good, lazy, nice, chain) (TUNE) ==== *)
      apply im_prefix.
      eapply (A_A05_head.a5A_sJ FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m11 pv (u8_val c1 P) (u8_val ca P) (u8_val cb P)
                (u8_val cc P) (u8_val cd P) (u8_val ce P) (u8_val cg P));
        [ exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range c1 P)
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range ca P)
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range cb P)
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range cc P)
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range cd P)
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range ce P)
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range cg P) | ].
      intros yt0 yt5 yt6 yt7.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
      { eapply (TUNE RNG1 (bmapA (d_blocks d5) LBLt) HAt m11 FR1 fc1) with (lo := ac_lo F) (pv := pv) (z := z)
          (ds := ds) (good := good) (lazy := lazy) (nice := nice) (chain := chain);
          [ exact SRt | exact ZPt | exact SAt | exact ZFt | clear - GDR; lia | clear - LZR; lia | clear - NCR; lia
          | clear - CHR; lia
          | split; [clear - GDR; lia| split; [clear - LZR; lia| split; [clear - NCR; lia| split; [clear - CHR; lia
            | intros _; clear - CHR; lia]]]] ]. }
      cbv beta. intros ms9 PO9. rewrite ETU in PO9. cbv beta iota in PO9.
      destruct PO9 as (t0p & t1p & t2p & a1p & a2p & a3p & a4p & a5p & a6p & a7p & t3p & t4p & t5p & t6p & fc9 & m12
                       & -> & FRM9 & RCR9 & MUK9 & WMK9 & MI12 & RT12 & ST12 & SZ12 & SREP12).
      rewrite (unsigned_lit (ac_s1 F)) in MUK9, ST12 by (clear - S1R; lia).
      set (LK := bmapA (d_blocks d5) LBLt) in *.
      (* ---- the call's write set: the stream's blocks, the free stack below s1 ---- *)
      assert (BLKK : forall b blk, In b (def_blksA ds) -> LK b = Some blk -> In blk LBLt)
        by (intros b blk _ E; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E)).
      assert (FWP : Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> A_refileS.strm_XA LK pv ds a)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdDeflRepA.blk_ivlsA LK (def_blksA ds))).
      { apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E a Ha. right. exists b, blk. cbn [fst snd] in Ha.
        split; [exact Hb|]. split; [exact E| exact Ha]. }
      assert (FWBP : Forall (fun iv : Z * Z => exists b, In b (LAt ++ LBLt) /\ ab3_addr b <= fst iv
                                               /\ snd iv <= ab3_addr b + ab3_size b)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdDeflRepA.blk_ivlsA LK (def_blksA ds))).
      { apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E. exists blk.
        split; [apply in_or_app; right; exact (BLKK b blk Hb E)| cbn [fst snd]; lia]. }
      assert (FWLP : Forall (fun iv : Z * Z => snd iv <= ATOP /\ AddrA.img_hi <= fst iv)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdDeflRepA.blk_ivlsA LK (def_blksA ds))).
      { apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E. cbn [fst snd].
        pose proof (blkA_range AI _ _ _ F LAt LBLt m11 blk HPt
                      ltac:(apply in_or_app; right; apply in_or_app; right; exact (BLKK b blk Hb E))) as (Xa & _ & Xb).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in Xa. clear - Xa Xb. lia. }
      pose proof (A8_tailA.call_frame_okA AI F RNG1 s1' LAt LBLt m11 m12 _ _ (ac_s1 F) AOKs HPt MUK9 WMK9 FWP
                    ltac:(clear - ESPn; lia)) as ZPC9.
      pose proof (A8_tailA.call_heapA AI F RNG1 s1' LAt LBLt m11 m12 _ (ac_s1 F) AOKs HPt MUK9 WMK9 FWBP
                    ltac:(clear - S1R ESPn; lia)) as HP12.
      assert (AEF12 : aef_cells psegs PAEF_BLOCK PAEF_EXT m12 d5).
      { eapply (ATopKitA.aef_cells_munchNA _ m11 m12 d5 AEFt MUK9 WMK9).
        apply Forall_app. split; [eapply Forall_impl; [| exact FWLP]; intros iv Xa; exact (proj2 Xa)|].
        constructor; [cbn [fst snd]; clear - S1R AL; lia| constructor]. }
      (* ---- the slot re-filed at hnv (REFILE) ---- *)
      assert (DSH : ZtInvU.def_hdr_ok (d_t d5) hnv ds -> ZtInvU.def_hdr_ok (d_t d5) hnv ds').
      { intros Dh. apply (A_deffU.dho_hpk _ _ ds ds'); [| exact Dh].
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd.ZdHdrpApiU.hpk_tune ds good lazy nice chain) as Xh.
        rewrite ETU in Xh. exact Xh. }
      destruct (REFILE F RNG1 d5 s1' m11 m12 ch LAt LBLt errvt HAt slot z z ds ds' hnv hnv pv (ac_s1 F)
                  AOKs MOt LXt DI5 SLT NTH5 PWS5 ltac:(clear - S1R; lia) ltac:(clear - ESPn; lia)
                  ZPC9 HP12 AEF12 MI12 RT12 ST12 SREP12
                  (dtune_blks5 _ _ _ _ _ _ _ ETU) (or_introl (ZtKeepU.dtune_gzhead _ _ _ _ _ _ _ ETU)) DSH)
        as (MO12p & PRK9 & DI12 & LX12).
      assert (MO12 : MemInvAo LIB hp AI glob_shzA F RNG1 Dp s1' m12 ch LAt LBLt errvt) by exact MO12p.
      clear MO12p.
      pose proof (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 Dp s1' m12 ch)
                    (ex_intro _ LAt (ex_intro _ LBLt (ex_intro _ errvt MO12)))) as MC12.
      (* ---- what the call kept: target_run's frame, the locals ---- *)
      assert (AF12 : aframeA F T XK hv sn st h2 fsv m12).
      { apply (A4_ubA.aframe_keep4A F T XK hv sn st h2 fsv _ m11 m12 FSV AF11 MUK9 WMK9).
        apply A8_axA.disjoint_from_ForallA. apply Forall_app. split.
        - eapply Forall_impl; [| exact FWLP]. intros iv (Xa & Xb). right. clear - Xa S1R. lia.
        - constructor; [cbn [fst snd]; right; lia| constructor]. }
      assert (AK12 : afkA F m12) by exact (ASpKitS.afk_keepVA AI F m11 m12 AOK PRK9 AK11).
      assert (PR12 : presFA AI F (winVA F) m m12) by exact (ASpPres.presFA_trans AI F _ _ _ _ PR11 PRK9).
      (* ---- the meter at Dp ---- *)
      assert (MFp : mf 6 d Dp).
      { replace 6 with (6 + 0) by reflexivity.
        eapply mf_trans; [exact MF5| exact (ArmKitM2A.hstore_mf0 _ _ _ _ MF5)| lia| lia]. }
      pose proof (mf_pcfe _ _ _ MFp) as PCp.
      assert (OB : d_out_bytes Dp + 239 < 2^63)
        by (pose proof (mf_out_bytes _ _ _ MFp) as Xa; unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; clear - Xa RM3; lia).
      (* ==== a5A_s6: s6 = rc ; the note "def_tune g=%d l=%d n=%d c=%d rc=%d" (NOTE) ==== *)
      eapply (A_A05_head.a5A_s6 FR1 fc9 (ac_s1 F) (V_A F) _ RNG1 m12 (wz rcv)).
      apply evt_done.
      apply A_hsiteA.implMDA_bindD_cps.
      eapply im_mono.
      { eapply (NOTE F RNG1 Dp s1' m12 ch OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_tune_g _
                  [PAi good; PAi lazy; PAi nice; PAi chain; PAi rcv] A_A05_head.A_FMT_def_tuneA (ac_s1 F) []);
          [ exact AOKs | exact FP1 | exact MC12 | exact SMF0 | exact SMF3
          | unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A in *; clear - ESPn; lia
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; clear - ESPn; lia
          | clear - A32 ESPn; Z.div_mod_to_equations; lia
          | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; clear - S1R; lia
          | vm_compute; reflexivity
          | cbn [A_nsiteS.args_staticA app];
            split; [apply A8_tailA.arg_iA; [clear - GDR; lia| reflexivity]|];
            split; [apply A8_tailA.arg_iA; [clear - LZR; lia| reflexivity]|];
            split; [apply A8_tailA.arg_iA; [clear - NCR; lia| reflexivity]|];
            split; [apply A8_tailA.arg_iA; [clear - CHR; lia| reflexivity]|];
            split; [apply A8_tailA.arg_iA; [exact RCR9| reflexivity]| exact I]
          | unfold DslZlib.nl; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.U_zlinesD.zline_def_tune;
              [clear - GDR; lia| clear - LZR; lia| clear - NCR; lia| clear - CHR; lia| exact RCR9]
          | vm_compute; reflexivity
          | apply tune_line_len5 | apply tune_line_bytes5 | exact OB | exact FRM9 ]. }
      cbv beta. intros [[] dN] sN RNGN msN (FPLEN & PON).
      destruct PON as (n0 & n1 & n2 & o0 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & n3 & n4 & n5 & n6 & FRN & fcN & mN & -> & FRMN
                       & EdN & MCN & PR9N & MUN & WMN & KPN).
      cbn [fst snd] in EdN, MCN |- *. subst dN. cbv beta.
      match type of MCN with context [A_nsiteS.vnote_dA true ?l _] => set (l1 := l) in * end.
      change (A_nsiteS.vnote_dA true l1 Dp) with (vnote_d true l1 Dp) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply tune_line_len5).
      assert (DIN : dinv (vnote_d true l1 Dp)) by (apply vnote_d_dinv; [clear - LL1; lia| exact OB| exact DI12]).
      assert (MFN : mf 7 d (vnote_d true l1 Dp)).
      { replace 7 with (6 + 1) by reflexivity.
        eapply mf_trans; [exact MFp| apply vnote_d_mf; [clear - LL1; lia| exact PCp]| lia| lia]. }
      assert (FPLE0N : fpk (ac_L F) RNG RNGN)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE1| exact FPLEN]).
      assert (FPN : fpA F RNGN)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG1 RNGN RNG _ _ m AOKs HP FPLEN FP1).
      destruct (A38_kitA.frame_rngs38A F RNGN AOK ESP FPN) as (RSoN & RIMGN).
      (* ---- at mN: target_run's frame (at or above sp: the note keeps it), the locals, the preservation ---- *)
      assert (AFN : aframeA F T XK hv sn st h2 fsv mN).
      { pose proof AF12 as AF12c. unfold aframeA in AF12c |- *.
        eapply A_hsiteA.rw_cells_agreeA; [exact AF12c|]. intros a Ha.
        rewrite (AFrameWA.aframe_sizeA (ac_fr F) T XK hv sn st h2 fsv FSV) in Ha. apply KPN. clear - Ha S1R. lia. }
      assert (AKN : afkA F mN) by exact (ASpKitS.afk_keepVA AI F m12 mN AOK PR9N AK12).
      destruct (A38_kitA.aframe_slots38A F T XK hv sn st h2 fsv mN AFN) as (C456_N & _).   (* r2: SHB at 456 (11-15: 512) *)
      assert (PRN : presFA AI F (winVA F) m mN) by exact (ASpPres.presFA_trans AI F _ _ _ _ PR12 PR9N).
      assert (RCV : 0 <= rc_okZ rcv <= 2)
        by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
      (* ==== ret (rc_okZ rc): a5A_s7 (r2: s8 = (rc != 0); s6 = SHB back from the frame word 456; the op stays in s4,
              no reload) and the tail entry +0x566c (A_tr_tailA.A_T_TAIL) ==== *)
      apply A_hsiteA.implMDA_retD'.
      eapply (A_A05_head.a5A_s7 FRN fcN (ac_s1 F) (V_A F) _ RNGN mN rcv);
        [ exact RCR9 | clear - S1R; lia | clear - S1R; lia | exact C456_N
        | exact (RSoN 456 ltac:(lia) ltac:(lia)) | ].
      replace (wz (if rcv =? 0 then 0 else 1)) with (wz (rc_okZ rcv))
        by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; reflexivity).
      apply evt_done. cbv beta. left.
      eapply (A_tr_closeA.arm_tailQ_introA LIB hp AI glob_shzA F RNG RNGN 5%N (rc_okZ rcv) d (vnote_d true l1 Dp) sN
                T XK hv sn st h2 fsv m mN);
        [ exact RCV | ].
      eapply (A38_kitA.endR38 AI glob_shzA F RNG RNGN d (vnote_d true l1 Dp) sN m mN _ T XK hv sn st h2 fsv 7);
        [ exact FPLE0N | exact FPN | exact ESP | exact AOK | exact MCN | exact AFN | exact AKN
        | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PRN| exact WVA]
        | exact DIN | exact MFN | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRMN ].
  Qed.

  (** the two forms the machine record asks, by the contract's own lifts *)
  Theorem tune_Ax : arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 5%N.
  Proof. apply arm_stmtAx_of. exact tune_A. Qed.
  Theorem tune_AxT : arm_stmtAxT RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 5%N.
  Proof. apply arm_stmtAxT_of. exact tune_Ax. Qed.
End TuneA.
