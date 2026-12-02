(*                      (row A_A19, claim       ): r2 port of         D17b/DUA/Sp/A19_topA.v (replay count 0) to
   D17b/DUA/Tr2/Sp/A19_topA.v for the r2 ASan pin         , from           's e11 base (relabel + repath,             the two
   LIST items at l.232 are 131072, the 2^17-byte stack-shadow window, a size) via                   ; statements and
   proofs are the 11-15 text, with three r2 changes: (1) the r2 register file (ArmStmtA.arm_regsA fixes s6 = SHB and
   s10 = V, so arm_stmtA binds neither: they leave the intros); (2) r2 A_tr_closeA's arm_tailQA / arm_rc2QA and their
   closes take gp tp s0 only (no s10); (3) RULING RA-2: the laws GS_ACI / ACI_FILE / ACI_BUF are the fields of ONE
   bundle LAWS : AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA (ed. 3, same text), no RL (the top uses no librep law);
   (4) the NULL-stream exit is the r2 SKIP tail target_run+0x2ba0 (Sp/A_tr_skipA: arm_skipQA / arm_skipQ_introA /
   arm_skipQ_closeA, over the placed                       ) in place of the 11-15 rc-2 entry (arm_rc2Q*, no r2 code);
   (5) r2 has no op-index park (11-15 a19A_s2c0 / A38_kitA.st496_closeA: r2 keeps the op in s5), so that block goes,
   the third read runs at m5 and the frame scratch stays X (11-15 XK := ascr_set496 X 19); (6) the r2 exit a19A_s4
   takes the slot 456 (= SHB, A_tr_skipA.aframe_skip_slotA) and its footprint, and the op from s5; (7) the note
   format is the placed r2 A19_segA's A19_FMT (= AddrA.d___str__60 by content; the 11-15 name was A_FMT61).
   The top is at RULING RA-1's instance (LIB / hp = LibRepA.librepA .. / LibRepA.hpA). *)
(* r0 (      ,                ,           ;             's lane, the base rows' driver: the ASan ORIGINAL (no-patch)
   image, zlib 1.4). UNREAD. Nothing is called proved.
   THE TOP OF ARM 19 (OP_INF_PRIME) OF THE ORIGINAL target_run: THE CONTRACT's STATEMENT `arm_stmtA .. 19`
   (Orig/DslSpec/ArmStmtA), word for word, at the concrete library representation, as       's A5_tuneA / A6_setdictA
   tops. A NEW rel (as       's A12_topA): the mover's twin                         (behind A_tr_CA) is left alone; the
   theorem keeps the patched name [iprime_A].
   THE MODEL IS THE PATCHED ARM's (ZArmsGen.op_inf_prime: want_inf ; dsl_choice 19 ; dsl_u16 ; inflatePrime).
   THE PATH (over       's Orig/DUA/Sp/A19_segA r0, built in round o12):
   - a19A_s1: want_inf(V, NULL) (WSITE, hn = 0);
   - a19A_s2a: the first inlined byte read (s2 = b % 19 - 1): the model's dsl_choice 19 (one u8);
   - a19A_s2b: the second (a3 = b0): dsl_u16's first u8;
   - a19A_s2c0: THE OP INDEX PARKED IN THE FRAME WORD 496: A38_kitA.st496_closeA;
   - a19A_s2c: the third (b1; s3 = b1 * 256 + b0): dsl_u16's second u8; EACH READ IS CLOSED by A38_kitA.rd8_closeA;
     then s == NULL goes to THE rc 2 ENTRY + 0x2fa8 (      's arm_rc2QA); else inflatePrime(s, bits, value) (PRIME,
     the library statement, a hypothesis as in the patched top), the slot re-filed in place (REFILE_S);
   - a19A_s3: the note (NOTE); a19A_s4: s6 = (rc != 0), s8 and s5 back from the frame, THE TAIL ENTRY + 0x58f4
     (      's arm_tailQA).
   THE WALK's POST IS THE DISJUNCTION arm_tailQA \/ arm_rc2QA, as arms 5 and 6.
   LOCAL: the patched top's prime_factsP and note-line lemmas (byte for byte); [u16_split19], [bits19]; [callpreI19]
   (A8_tailA.a8A_callpreA's form for a K_INF slot: the stream, zi_preA, zi_apartA, zi_fpA). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InflateCarDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateCarrier.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_irwStmt A_iprwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameA FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsInf1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtKeepQ.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require U_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA A_hsiteS A_hsiteA ArmKit25A ArmFrameA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA ShadowKitA A_nsiteS ArmKitM1A ArmKitM2A ASegKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wisiteS A_ksiteS A_ksiteA LibRepAP A_refileIS A_refileA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A8_tailA A8_axA A_inlrdPA A_tr_tailA A_tr_closeA AFrameWA ASpPres AFpZoneA ATopKitA ASpKitS A4_ubA A38_kitA A19_segA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require AsanLawsA_r2.   (* RA-2: the laws bundle *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_tr_skipA.      (* r2: the SKIP tail's close *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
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
Local Notation rng_sub := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub.
Local Notation im_prefix := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
Local Notation im_mono := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
Local Notation HBa p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).

(* VERBATIM: the patched DUA/Sp/A19_iprimeA.v l.74-82 *)
Lemma prime_factsP : forall st bits value st' rc, InflateApi2.inflatePrime_m st bits value = (st', rc) ->
  inf_blksA st' = inf_blksA st /\ is_head st' = is_head st.
Proof.
  intros st bits value st' rc E. unfold InflateApi2.inflatePrime_m in E.
  destruct (Inflate.inflateStateCheck st); [injection E as <- _; split; reflexivity|].
  destruct (bits =? 0); [injection E as <- _; split; reflexivity|].
  destruct (bits <? 0); [injection E as <- _; destruct st; split; reflexivity|].
  destruct ((16 <? bits) || (32 <? is_bits st + bits))%bool; [injection E as <- _; split; reflexivity|].
  injection E as <- _. destruct st; split; reflexivity.
Qed.

(* VERBATIM: the patched A19_iprimeA.v l.85-118 (the note's line, dsl.c's "inf_prime bits=%d val=%d rc=%d\n") *)
Lemma udigits_aux_lengthP : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lengthP : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_lengthP 23 (v / 10)). lia.
Qed.
Lemma sdecZ_lengthP : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_lengthP (- v)). pose proof (udecZ_lengthP v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma prime_line_lenP : forall b v r,
  1 <= zlength (DslBytes.s "inf_prime bits="%string ++ sdecZ b ++ DslBytes.s " val="%string ++ sdecZ v
                ++ DslBytes.s " rc="%string ++ sdecZ r ++ DslZlib.nl) <= 239.
Proof.
  intros b v r. unfold zlength, DslZlib.nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_lengthP b) as L1. pose proof (sdecZ_lengthP v) as L2.
  pose proof (sdecZ_lengthP r) as L3. cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (sdecZ b). generalize dependent (sdecZ v). generalize dependent (sdecZ r). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add String.length]. lia.
Qed.
Lemma prime_line_bytesP : forall b v r,
  Forall (fun ch => 0 <= ch < 256) (DslBytes.s "inf_prime bits="%string ++ sdecZ b ++ DslBytes.s " val="%string ++ sdecZ v
                                    ++ DslBytes.s " rc="%string ++ sdecZ r ++ DslZlib.nl).
Proof.
  intros b v r. unfold DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

(** the model's dsl_u16 as its two byte reads (ArmKitM1A.u16DA: the first byte low) *)
Lemma u16_split19 : forall d : DS,
  ArmKitM1A.u16DA d = (fst (A_hsiteS.u8DA d) + 256 * fst (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d))),
                       snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d)))).
Proof.
  intros d. unfold ArmKitM1A.u16DA. destruct (A_hsiteS.u8DA d) as [a d1]. cbn [fst snd].
  destruct (A_hsiteS.u8DA d1) as [b d2]. reflexivity.
Qed.

(** the model's choice of 19 as the machine's remainder *)
Lemma bits19 : forall x, 0 <= x -> Z.of_N (Z.to_N x mod 19) = x mod 19.
Proof. intros x Hx. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

(** A8_tailA.blk_ivlsA_forall at the inflate side's list *)
Lemma blk_ivlsIA_forall19 : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (ab3_addr blk, ab3_addr blk + ab3_size blk)) ->
  Forall P (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.blk_ivlsIA L ids).
Proof.
  intros L ids P. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.blk_ivlsIA.
  induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [exact (H b blk (or_introl eq_refl) E)| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. exact (H b' blk' (or_intror Hb') E').
Qed.

Section IprimeA.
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
  #[local] Abbreviation LIBX := (LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  (* the concrete representation's frame / VM laws (proved for LibRepFullA:       's A_libfullA) *)
  #[local] Abbreviation LR_FRAMEc := A8_tailA.lr_frame_full.
  #[local] Abbreviation LR_VM := A8_tailA.lr_vm_full.

  (** the arm family has op_inf_prime at index 19: THE SAME MODEL as the patched arm's *)
  Hypothesis Z19 : zstepD 19%N = ZArmsGen.op_inf_prime (amallocD RESV) afreeD psa_so set_so_psa.
  (** the image ranges the closes read *)
  (** RULING RA-2: the ASan laws as ONE bundle (sites/asan/AsanLawsA_r2 ed. 3); the 11-15 laws are its fields *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (* transparent (Defined): inlined when the Section closes, so the closed theorems take LAWS, not three laws *)
  Let GS_ACI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.gs_frame_lawA_r2 AI glob_shzA.
  Proof. destruct LAWS; assumption. Defined.
  Let ACI_FILE : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.aci_file_lawA_r2 AI.
  Proof. destruct LAWS; assumption. Defined.
  Let ACI_BUF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.aci_buf_lawA_r2 AI.
  Proof. destruct LAWS; assumption. Defined.
  (** the sites: want_inf, the note; the slot's re-file after an in-place call *)
  Hypothesis WSITE : A_wisiteS.want_inf_siteA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  Hypothesis REFILE_S : A_refileIS.refile_infSA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA hp AI
                          glob_shzA.
  (** the call (Orig/DUA/Zi/A_iprwStmt: inflatePrime's whole call) *)
  Hypothesis PRIME : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_iprwStmt.inflatePrime_stmtA.

  (** a whole library call on a K_INF slot from sp (A8_tailA.a8A_callpreA's form): the stream, the PRE, the stream apart
      from the free stack, the footprint *)
  Lemma callpreI19 : forall F RNG d s m c LA LBL errv HA (slot : N) z st hn pv sp STK (ra : word) (fc : bv 32),
    actx_siteA F -> fpA F RNG -> MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA LBL errv ->
    LIBX m d (pws c) LA LBL HA ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    16 <= STK -> ac_sp F - ARM_STACK_A + STK <= sp -> sp <= ac_sp F - 32 -> sp mod 16 = 0 ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d) LBL) HA pv z st
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_preA m (ac_lo F) (wz sp) ra fc STK
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv st (ac_lo F) (wz sp)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv st (wz sp) STK.
  Proof.
    intros F RNG d s m c LA LBL errv HA slot z st hn pv sp STK ra fc AOK FP MO LX SLT NTH PWS S16 SPW SPS SP16 RA FC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof LX as (_ & (_ & SLOTS) & _).
    assert (HI : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SLOTS (N.to_nat slot) HI) as SR. rewrite <- !nthN_nth, NTH, PWS in SR.
    unfold LibRepA.slot_repA in SR. cbn [h_kind h_p h_n LibRepA.kind_ofA] in SR. destruct SR as (_ & _ & ILA & SRI).
    destruct ILA as (bi & Hbi & Epv & Hni).
    assert (HbiL : In bi (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply A_refileA.pay_arena_InA; exact Hbi).
    pose proof (blkA_range AI _ _ _ F LA LBL m bi HP HbiL) as (BR1 & BR2 & BR3).
    assert (BLB : forall b blk, In b (LibRepA.inf_blksA st) -> LibRepA.bmapA (d_blocks d) LBL b = Some blk ->
                  In blk (ac_lb F ++ LA ++ LBL)).
    { intros b blk Hb E. apply in_or_app; right; apply in_or_app; right.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E). }
    assert (SLC : forall b, In b (ac_lb F ++ LA ++ LBL) -> forall P n, ab3_addr b <= P -> P + n <= ab3_addr b + ab3_size b ->
                  0 < n ->
                  shz psegs m P n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m P n
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG P n
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n).
    { intros [[pb Ab] kb] Hb P n X1 X2 X3. unfold ab3_addr, ab3_size in X1, X2. cbn [fst snd] in X1, X2.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m pb Ab kb P n HP
               (In_LBa_l _ _ _ _ Hb) X1 X2 X3). }
    split; [exact SRI|].
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_preA. rewrite unsigned_lit by lia.
      split; [exact MI|]. split; [exact RT|].
      split; [exact (proj1 (stk_split psegs m (ac_lo F) sp (ac_sp F) STK0 ltac:(lia)))|].
      split; [lia|]. split; [lia|]. split; [unfold HIGHMEM_LO in *; lia|]. split; [lia|]. split; [exact SP16|].
      split; [| split; [exact RA| exact FC]].
      unfold stk_shz0 in *. eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - 131072) 131072);
        [lia| lia| lia| lia| lia| exact SZS]. }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_apartA,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.strm_ivlsIA. rewrite unsigned_lit by lia. constructor.
      - cbn [fst snd]. right. unfold ab3_addr, ab3_size in *. lia.
      - apply blk_ivlsIA_forall19. intros b blk Hb E. cbn [fst snd]. right.
        pose proof (blkA_range AI _ _ _ F LA LBL m blk HP (BLB b blk Hb E)) as (_ & _ & X). lia. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_fpA. rewrite unsigned_lit by lia.
    split; [exact FIMG|].
    split; [exact FIMGS|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_strm_fpA,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA.
    split.
    - intros P n X1 X2 X3. apply (SLC bi HbiL P n); [unfold ab3_addr, ab3_size in *; lia| unfold ab3_addr, ab3_size in *; lia| exact X3].
    - intros b blk Hb E P n X1 X2 X3. apply (SLC blk (BLB b blk Hb E) P n X1 X2 X3).
  Qed.

  (** THE STATEMENT: the contract's arm_stmtA at k = 19, word for word *)
  Theorem iprime_A : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 19%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] BOK BLE BSK NB0 ARS -> -> -> FRM.
    (* ==== the split: the walk to the tail entry or to the rc 2 entry, then       's closes ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (fun p s' RNG' ms' =>
                 A_tr_closeA.arm_tailQA LIB hp AI glob_shzA F RNG 19%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
                   p s' RNG' ms'
                 \/ A_tr_skipA.arm_skipQA LIB hp AI glob_shzA F RNG 19%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
                      p s' RNG' ms')).
    2: { intros a d' s' RNG' ms' HQ. cbv beta in HQ. destruct HQ as [HQ|HQ].
         - exact (A_tr_closeA.arm_tailQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                    F RNG 19%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 AOK ESP eq_refl BOK BLE BSK
                    a d' s' RNG' ms' HQ).
         - exact (A_tr_skipA.arm_skipQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                    F RNG 19%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 AOK ESP eq_refl BOK BLE BSK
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
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO). unfold VSIZE in VLO. unfold ARM_STACK_A in S1R.
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 19%N d) with (zstepD 19%N d).
    rewrite Z19. unfold ZArmsGen.op_inf_prime.
    (* ---- target_run's frame, split at the out slot (the form want_inf's site takes) ---- *)
    pose proof AF as AF0c. unfold aframeA, aframe_cells in AF0c.
    set (flo := aflo_cells (ac_fr F) T X) in *.
    set (fhi := afhi_cells sn st h2 fsv) in *.
    assert (FSZw : forall w, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704).
    { intros w. change (flo ++ C8 w :: fhi) with (aframe_cells (ac_fr F) T X w sn st h2 fsv).
      rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV). reflexivity. }
    assert (FLO8 : Z.of_nat (cells_size flo) mod 8 = 0) by (subst flo; rewrite aflo_cells_size; reflexivity).
    assert (FLO : Z.of_nat (cells_size flo) = 568) by (subst flo; rewrite aflo_cells_size; reflexivity).
    (* ==== a19A_s1: a0 = V ; a1 = NULL ; jal want_inf ==== *)
    apply im_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 19%N) with A19_segA.A19_ENTRY.
    eapply (A19_segA.a19A_s1 FR fc (ac_s1 F) (V_A F) _ RNG m).
    apply evt_done.
    (* ==== w <- want_inf (WSITE, hn = 0) ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    { eapply (WSITE F RNG d s m c LA LBL errv 0 (ac_s1 F) flo fhi hv);
        [ exact AOKs | exact FP | exact MO0 | exact DI | exact SMF0 | exact SMF3
        | apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity]
        | exact PLP | exact ROOM | exact ARS | exact AF0c
        | rewrite (FSZw hv); lia
        | clear - FLO ESPn; lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | unfold ARM_STACK_A, A_wisiteS.WI_STACK_A, KILL_STACK_A; lia
        | left; reflexivity
        | exact FLO8
        | unfold A19_segA.A19_RET_WI; rewrite unsigned_lit by (cbn; lia); reflexivity
        | exact FRM ]. }
    cbv beta. intros [w d1] s1' RNG1 ms1 (FPLE1 & PO1).
    cbv beta iota delta [A_wisiteS.wiA_postA] in PO1.
    destruct PO1 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR1 & fc1 & m3 & c1 & pv & hv'
                     & -> & FRM1 & MC3 & FRC3 & PR3 & DI1 & MF1 & WV13 & WR).
    cbn [fst snd].
    pose proof (ATopKitA.mf_of_mfA _ _ _ MF1) as MF1'.
    assert (FP1 : fpA F RNG1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG1 RNG _ _ m AOKs HP FPLE1 FP).
    destruct (A38_kitA.frame_rngs38A F RNG1 AOK ESP FP1) as (RSo1 & RIMG1).
    assert (HV0 : hv' = hv) by (destruct w as [[[[slot0 hn0] z0] st0]|];
                                 [destruct WR as (_ & _ & _ & _ & _ & Xh); cbn [Z.eqb] in Xh; exact Xh
                                 | destruct WR as (_ & Xh); exact (Xh eq_refl)]).
    subst hv'.
    assert (PVR : 0 <= pv < 2^64)
      by (destruct w as [[[[slot0 hn0] z0] st0]|]; [destruct WR as (Xh & _); lia| destruct WR as [-> _]; lia]).
    assert (AF3 : aframeA F T X hv sn st h2 fsv m3) by exact FRC3.
    assert (AK3 : afkA F m3) by exact (ASpKitS.afk_keepVA AI F m m3 AOK PR3 AK).
    (* ==== the model: b <- dsl_choice 19 ; value <- dsl_u16 (two byte reads) ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG1 (DslPrimD.dsl_choice 19) (A_hsiteA.choiceDA 19));
      [intros st0; apply A_hsiteA.dsl_choice_runA|].
    assert (ECH : A_hsiteA.choiceDA 19 d1 = ((Z.to_N (fst (A_hsiteS.u8DA d1)) mod 19)%N, snd (A_hsiteS.u8DA d1)))
      by (unfold A_hsiteA.choiceDA; destruct (A_hsiteS.u8DA d1); reflexivity).
    rewrite ECH. cbn [fst snd].
    set (da := snd (A_hsiteS.u8DA d1)) in *.
    apply (A_hsiteA.implMDA_run_bind RNG1 DslPrimD.dsl_u16 ArmKitM1A.u16DA); [intros st0; apply ArmKitM1A.dsl_u16_runA|].
    rewrite (u16_split19 da). cbn [fst snd].
    set (d2 := snd (A_hsiteS.u8DA da)) in *.
    set (d3 := snd (A_hsiteS.u8DA d2)) in *.
    pose proof (A_ksiteS.mfa_prog _ _ _ MF1) as EPG1.
    assert (PLP1 : 0 < zlength (d_prog d1)) by (rewrite EPG1; exact PLP).
    set (P := to_bytes (d_prog d1)).
    (* ==== read 1 (a19A_s2a: bits = b % 19 - 1), at d1 / c1 / m3 ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1) MC3) as (LA3 & LBL3 & errv3 & MO3).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1 LA3 LBL3 errv3 AOKs FP1 MO3 PLP1)
      as (V3 & PB3 & MI3 & PRE3 & PL3 & SZP3 & RV3 & RP3 & FV3 & FP3 & FPS3 & _).
    apply im_prefix.
    eapply (A19_segA.a19A_s2a FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m3 (wz pv) c1 P);
      [ exact V3 | exact PB3 | exact MI3 | exact PRE3 | exact PL3 | exact SZP3 | exact RV3 | exact RP3 | exact FV3
      | exact FP3 | exact FPS3 | ].
    intros m4 ya1 yb1 yc1 V4 _ MI4 _ MU34 WM34.
    destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG1 m d 1 d1 da s1' m3 m4 c1 LA3 LBL3 errv3
                T X hv sn st h2 fsv AOK ESP MO3 eq_refl DI1 MF1' ltac:(lia) FSV AF3 AK3 PR3 V4 MI4 MU34 WM34)
      as (UB1 & MC4 & AF4 & AK4 & PR4 & DIa & MFa & KDa).
    set (ca := set_pc c1 (u8_pc c1)) in *.
    pose proof (proj1 KDa) as EPa.
    assert (PLPa : 0 < zlength (d_prog da)) by (rewrite EPa; exact PLP1).
    (* ==== read 2 (a19A_s2b: b0, dsl_u16's low byte), at da / ca / m4 ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 da s1' m4 ca) MC4) as (LA4 & LBL4 & errv4 & MO4).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG1 da s1' m4 ca LA4 LBL4 errv4 AOKs FP1 MO4 PLPa)
      as (V4' & PB4 & MI4' & PRE4 & PL4 & SZP4 & RV4 & RP4 & FV4 & FP4 & FPS4 & _).
    rewrite EPa in PB4, PRE4.
    change (wz (mv_frame_end c1)) with (wz (mv_frame_end ca)).
    eapply (A19_segA.a19A_s2b FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m4 (wz pv) ca P);
      [ exact V4' | exact PB4 | exact MI4' | exact PRE4 | exact PL4 | exact SZP4 | exact RV4 | exact RP4 | exact FV4
      | exact FP4 | exact FPS4 | ].
    intros m5 ya2 yb2 V5 _ MI5 _ MU45 WM45.
    destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG1 m d 1 da d2 s1' m4 m5 ca LA4 LBL4 errv4
                T X hv sn st h2 fsv AOK ESP MO4 eq_refl DIa MFa ltac:(lia) FSV AF4 AK4 PR4 V5 MI5 MU45 WM45)
      as (UB2 & MC5 & AF5 & AK5 & PR5 & DI2 & MF2 & Ka2).
    set (cb := set_pc ca (u8_pc ca)) in *.
    assert (KD2 : A_hsiteA.dkeepA d1 d2) by exact (dkeepA_trans _ _ _ KDa Ka2).
    pose proof (proj1 KD2) as EP2.
    assert (PLP2 : 0 < zlength (d_prog d2)) by (rewrite EP2; exact PLP1).
    (* ==== read 3 (a19A_s2c: b1, dsl_u16's high byte), at d2 / cb / m6 ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d2 s1' m5 cb) MC5) as (LA6 & LBL6 & errv6 & MO6).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG1 d2 s1' m5 cb LA6 LBL6 errv6 AOKs FP1 MO6 PLP2)
      as (V6' & PB6 & MI6' & PRE6 & PL6 & SZP6 & RV6 & RP6 & FV6 & FP6 & FPS6 & _).
    rewrite EP2 in PB6, PRE6.
    change (wz (mv_frame_end c1)) with (wz (mv_frame_end cb)).
    pose proof (U_u8.u8_val_range ca P) as B0R.
    eapply (A19_segA.a19A_s2c FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m5 pv (u8_val ca P) cb P);
      [ exact V6' | exact PB6 | exact MI6' | exact PRE6 | exact PL6 | exact SZP6 | exact RV6 | exact RP6 | exact FV6
      | exact FP6 | exact FPS6 | exact PVR | lia | | ].
    - (* ======== pv = 0: no stream: SKIP, by the r2 SKIP tail +0x2ba0 (A_tr_skipA; the op stays in s4) ======== *)
      intros m7 y11 y12 y14 PV0 V7 _ MI7 _ MU67 WM67.
      destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG1 m d 1 d2 d3 s1' m5 m7 cb LA6 LBL6 errv6
                  T X hv sn st h2 fsv AOK ESP MO6 eq_refl DI2 MF2 ltac:(lia) FSV AF5 AK5 PR5 V7 MI7 MU67 WM67)
        as (_ & MC7 & AF7 & AK7 & PR7 & DI3 & MF3 & _).
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WR as (Xh & _); exfalso; lia|].
      apply evt_done. cbv beta iota.
      apply A_hsiteA.implMDA_retD'.
      apply evt_done. cbv beta. right.
      eapply (A_tr_skipA.arm_skipQ_introA LIB hp AI glob_shzA F RNG RNG1 19%N d d3 s1' T X hv sn st h2 fsv m m7).
      eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG1 d d3 s1' m m7 _ T X hv sn st h2 fsv 1);
        [ exact FPLE1 | exact FP1 | exact ESP | exact AOK | exact MC7 | exact AF7 | exact AK7
        | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR7| exact WVA]
        | exact DI3 | exact MF3 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM1 ].
    - (* ======== pv <> 0: the stream: inflatePrime(s, bits, value) ======== *)
      intros m7 y14 PN V7 _ MI7 _ MU67 WM67.
      destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG1 m d 1 d2 d3 s1' m5 m7 cb LA6 LBL6 errv6
                  T X hv sn st h2 fsv AOK ESP MO6 eq_refl DI2 MF2 ltac:(lia) FSV AF5 AK5 PR5 V7 MI7 MU67 WM67)
        as (UB3 & MC7 & AF7 & AK7 & PR7 & DI3 & MF3 & Ka3).
      set (cc := set_pc cb (u8_pc cb)) in *.
      assert (KD3 : A_hsiteA.dkeepA d1 d3) by exact (dkeepA_trans _ _ _ KD2 Ka3).
      destruct w as [[[[slot hnv] z] ist]|]; [| destruct WR as [PV0 _]; exfalso; lia].
      destruct WR as (PVP & SLT & HNR & NTH1 & PWS1 & _).
      apply evt_done.
      (* ---- the operands, the model's and the machine's ---- *)
      rewrite UB1 in *. rewrite EPa in UB2. rewrite EP2 in UB3. fold P in UB2, UB3.
      rewrite UB2, UB3.
      pose proof (U_u8.u8_val_range c1 P) as BR1.
      rewrite (bits19 (u8_val c1 (to_bytes (d_prog d1)))) by (fold P; lia).
      fold P.
      replace (-1 + u8_val c1 P mod 19) with (u8_val c1 P mod 19 - 1) by lia.
      replace (u8_val ca P + 256 * u8_val cb P) with (u8_val cb P * 256 + u8_val ca P) by lia.
      pose proof (U_u8.u8_val_range cb P) as BR3.
      pose proof (Z.mod_pos_bound (u8_val c1 P) 19 ltac:(lia)) as M19.
      destruct (InflateApi2.inflatePrime_m ist (u8_val c1 P mod 19 - 1) (u8_val cb P * 256 + u8_val ca P))
        as [ist' rcv] eqn:EPR.
      cbv beta iota.
      unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta.
      (* ---- the slot at d3 / cc ---- *)
      pose proof KD3 as (KP3 & KC3 & KF3 & KH3 & KT3 & KA3 & KB3 & KS3 & KN3 & _).
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
        by (rewrite KH3; exact NTH1).
      assert (PWS3 : nthN slot (pws cc) 0 = pv) by (unfold cc, cb, ca; destruct c1; exact PWS1).
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d3 s1' m7 cc) MC7) as (LA7 & LBL7 & errv7 & MO7).
      pose proof MO7 as (_ & _ & _ & _ & _ & HP7 & LR7 & AEF7 & _).
      fold (LBa F LA7 LBL7) in HP7.
      destruct LR7 as (HA & LX7).
      destruct (callpreI19 F RNG1 d3 s1' m7 cc LA7 LBL7 errv7 HA slot z ist hnv pv (ac_s1 F)
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_iprwStmt.IPR_STACK_A (wz A19_segA.A19_RET_PRIME) fc1
                  AOKs FP1 MO7 LX7 SLT NTH3 PWS3
                  ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_iprwStmt.IPR_STACK_A; lia)
                  ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_iprwStmt.IPR_STACK_A; clear - ESPn; lia)
                  ltac:(clear - ESPn; lia)
                  ltac:(clear - A32 ESPn; Z.div_mod_to_equations; lia)
                  ltac:(unfold A19_segA.A19_RET_PRIME; rewrite unsigned_lit by (cbn; lia); reflexivity) FRM1)
        as (SR1 & ZP1 & SA1 & ZF1).
      (* ==== inflatePrime(s, bits, value) (PRIME) ==== *)
      apply im_prefix.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
      { eapply (PRIME RNG1 m7 (LibRepA.bmapA (d_blocks d3) LBL7) HA FR1 fc1);
          [ exact SR1 | exact ZP1 | exact SA1 | exact ZF1 | lia | lia ]. }
      cbv beta. intros ms8 PO8. rewrite EPR in PO8. cbv beta iota in PO8.
      destruct PO8 as (i0 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & i8 & i9 & i10 & i11 & i12 & i13 & fc8 & m8 & -> & FRM8 & RCR
                       & MU78 & WM78 & MI8 & RT8 & STK8 & SZS8 & SREP8).
      rewrite (unsigned_lit (ac_s1 F)) in MU78, STK8 by (clear - S1R; lia).
      apply evt_done.
      destruct (prime_factsP ist (u8_val c1 P mod 19 - 1) (u8_val cb P * 256 + u8_val ca P) ist' rcv EPR) as (BLK8 & HD8).
      (* ---- the call's write set: the stream's footprint and the free stack below s1 ---- *)
      set (L7 := LibRepA.bmapA (d_blocks d3) LBL7) in *.
      assert (FW1 : Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv ->
                              A_refileIS.strm_XIA L7 pv ist a)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.strm_ivlsIA L7 pv ist)).
      { constructor.
        - intros a Ha. left. unfold LibRepA.fp_strmA. cbn [fst snd] in Ha. lia.
        - apply blk_ivlsIA_forall19. intros b blk Hb E a Ha. right. exists b, blk. cbn [fst snd] in Ha.
          split; [exact Hb|]. split; [exact E| exact Ha]. }
      pose proof (A8_tailA.call_frame_okA AI F RNG1 s1' LA7 LBL7 m7 m8 _ _ (ac_s1 F) AOKs HP7 MU78 WM78 FW1
                    ltac:(clear - ESPn; lia)) as ZPC.
      assert (FWB : Forall (fun iv : Z * Z => exists b, In b (LA7 ++ LBL7) /\ ab3_addr b <= fst iv
                                               /\ snd iv <= ab3_addr b + ab3_size b)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.strm_ivlsIA L7 pv ist)).
      { pose proof LX7 as (_ & (_ & SLR7) & _).
        assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
        pose proof (SLR7 (N.to_nat slot) SLT') as SL7.
        rewrite <- !nthN_nth, PWS3, NTH3 in SL7.
        unfold slot_repA in SL7. cbn [h_kind h_p h_n] in SL7. destruct SL7 as (_ & _ & ILA7 & _).
        destruct ILA7 as (sblk & INsblk & EPV & SBSZ).
        constructor.
        - exists sblk. split; [apply in_or_app; left; apply In_lib_arenaA; apply LibRepAP.pay_arenaA_sub; exact INsblk|].
          cbn [fst snd]. clear - EPV SBSZ. lia.
        - apply blk_ivlsIA_forall19. intros b blk Hb E. exists blk.
          split; [apply in_or_app; right; exact (LibRepAP.bmapA_In _ _ _ _ E)| cbn [fst snd]; lia]. }
      pose proof (A8_tailA.call_heapA AI F RNG1 s1' LA7 LBL7 m7 m8 _ (ac_s1 F) AOKs HP7 MU78 WM78 FWB
                    ltac:(clear - S1R ESPn; lia)) as HP8.
      assert (FWL : Forall (fun iv : Z * Z => snd iv <= ATOP /\ AddrA.img_hi <= fst iv)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.strm_ivlsIA L7 pv ist)).
      { eapply Forall_impl; [| exact FWB]. intros iv (b & Hb & X1 & X2).
        assert (HbL : In b (ac_lb F ++ LA7 ++ LBL7)) by (apply in_or_app; right; exact Hb).
        pose proof (blkA_range AI _ _ _ F LA7 LBL7 m7 b HP7 HbL) as (Xa & _ & Xb).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in Xa. clear - Xa Xb X1 X2. lia. }
      assert (AEF8 : aef_cells psegs PAEF_BLOCK PAEF_EXT m8 d3).
      { eapply (ATopKitA.aef_cells_munchNA _ m7 m8 d3 AEF7 MU78 WM78).
        apply Forall_app. split; [eapply Forall_impl; [| exact FWL]; intros iv Xa; exact (proj2 Xa)|].
        constructor; [cbn [fst snd]; clear - S1R AL; lia| constructor]. }
      (* ---- the slot re-filed in place (REFILE_S) ---- *)
      destruct (REFILE_S F RNG1 d3 s1' m7 m8 cc LA7 LBL7 errv7 HA slot z z ist ist' hnv pv (ac_s1 F)
                  AOKs MO7 LX7 DI3 SLT NTH3 PWS3 ltac:(clear - S1R; lia) ltac:(clear - ESPn; lia)
                  ZPC HP8 AEF8 MI8 RT8 STK8 SREP8 BLK8
                  (LibRepA.cars_step _ _ (InflateCarrier.car_prime _ _ _ _ _ EPR)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.OIdef.CARq_rqk _ _
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsInf1.iprime_rq _ _ _ _ _ EPR))
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtKeepQ.iprime_carw _ _ _ _ _ EPR))
                  (or_intror HD8))
        as (MO8 & PR78 & DIR & LXR).
      set (dR := A_refileIS.refile_iA d3 slot z ist' hnv) in *.
      pose proof (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 dR s1' m8 cc)
                    (ex_intro _ LA7 (ex_intro _ LBL7 (ex_intro _ errv7 MO8)))) as MCR.
      (* ---- what the call kept: target_run's frame, the locals ---- *)
      assert (AF8 : aframeA F T X hv sn st h2 fsv m8).
      { apply (A4_ubA.aframe_keep4A F T X hv sn st h2 fsv _ m7 m8 FSV AF7 MU78 WM78).
        apply A8_axA.disjoint_from_ForallA. apply Forall_app. split.
        - eapply Forall_impl; [| exact FWL]. intros iv (Xa & Xb). right. clear - Xa S1R. lia.
        - constructor; [cbn [fst snd]; right; lia| constructor]. }
      assert (AK8 : afkA F m8) by exact (ASpKitS.afk_keepVA AI F m7 m8 AOK PR78 AK7).
      (* ---- the meter ---- *)
      assert (MF0R : mf 1 d dR).
      { replace 1 with (1 + 0) by reflexivity.
        eapply mf_trans; [exact MF3| exact (ArmKitM2A.hstore_mf0 _ _ _ _ MF3)| lia| lia]. }
      assert (PCR : d_pc dR <= d_fe dR)
        by (pose proof (mf_pc _ _ _ MF0R) as Xa; pose proof (mf_fe _ _ _ MF0R) as Xb; clear - Xa Xb RM1 RM2 RM3; lia).
      assert (OBR : d_out_bytes dR + 239 < 2^63)
        by (pose proof (mf_out_bytes _ _ _ MF0R) as Xa; unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; clear - Xa RM3; lia).
      (* ==== a19A_s3: s4 = rc ; dsl_note(V, .str.61, bits, value, rc) (NOTE) ==== *)
      apply im_prefix.
      eapply (A19_segA.a19A_s3 FR1 fc8 (ac_s1 F) (V_A F) _ RNG1 m8 (wz rcv)).
      apply evt_done.
      apply A_hsiteA.implMDA_bindD_cps.
      eapply im_mono.
      { eapply (NOTE F RNG1 dR s1' m8 cc OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_prime_bits _
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i (u8_val c1 P mod 19 - 1);
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i (u8_val cb P * 256 + u8_val ca P);
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i rcv]
                  A19_segA.A19_FMT (ac_s1 F) []);
          [ exact AOKs | exact FP1 | exact MCR | exact SMF0 | exact SMF3
          | unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A in *; clear - ESPn; lia
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; clear - ESPn; lia
          | clear - A32 ESPn; Z.div_mod_to_equations; lia
          | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; clear - S1R; lia
          | vm_compute; reflexivity
          | cbn [A_nsiteS.args_staticA app];
            split; [apply A8_tailA.arg_iA; [lia| reflexivity]|];
            split; [apply A8_tailA.arg_iA; [lia| reflexivity]|];
            split; [apply A8_tailA.arg_iA; [exact RCR| reflexivity]| exact I]
          | unfold DslZlib.nl; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.U_zlines.zline_inf_prime; [lia| lia| exact RCR]
          | vm_compute; reflexivity
          | apply prime_line_lenP | apply prime_line_bytesP | exact OBR | exact FRM8 ]. }
      cbv beta. intros [[] d9] s9' RNG9 ms9 (FPLE9 & PO9).
      destruct PO9 as (n0 & n1 & n2 & o0 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & n3 & n4 & n5 & n6 & FR9 & fc9 & m9 & -> & FRM9
                       & Ed9 & MC9 & PR89 & MU9 & WM9 & KP9).
      cbn [fst snd] in Ed9, MC9 |- *. subst d9. cbv beta.
      match type of MC9 with context [A_nsiteS.vnote_dA true ?l _] => set (l1 := l) in * end.
      change (A_nsiteS.vnote_dA true l1 dR) with (vnote_d true l1 dR) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply prime_line_lenP).
      assert (DI9 : dinv (vnote_d true l1 dR)) by (apply vnote_d_dinv; [clear - LL1; lia| exact OBR| exact DIR]).
      assert (MF09 : mf 2 d (vnote_d true l1 dR)).
      { replace 2 with (1 + 1) by reflexivity.
        eapply mf_trans; [exact MF0R| apply vnote_d_mf; [clear - LL1; lia| exact PCR]| lia| lia]. }
      assert (FPLE19 : fpk (ac_L F) RNG1 RNG9)
        by exact FPLE9.
      assert (FPLE09 : fpk (ac_L F) RNG RNG9)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE1| exact FPLE19]).
      assert (FP9 : fpA F RNG9)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG1 RNG9 RNG _ _ m AOKs HP FPLE19 FP1).
      destruct (A38_kitA.frame_rngs38A F RNG9 AOK ESP FP9) as (RSo9 & RIMG9).
      (* ---- at m9: target_run's frame (at or above sp: the note keeps it), the locals, the preservation ---- *)
      assert (AF9 : aframeA F T X hv sn st h2 fsv m9).
      { pose proof AF8 as AF8c. unfold aframeA in AF8c |- *.
        eapply A_hsiteA.rw_cells_agreeA; [exact AF8c|]. intros a Ha.
        rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X hv sn st h2 fsv FSV) in Ha. apply KP9. clear - Ha S1R. lia. }
      assert (AK9 : afkA F m9) by exact (ASpKitS.afk_keepVA AI F m8 m9 AOK PR89 AK8).
      pose proof (A_tr_skipA.aframe_skip_slotA F T X hv sn st h2 fsv m9 AF9) as C456_9.
      assert (PR09 : presFA AI F (winVA F) m m9).
      { eapply (ASpPres.presFA_trans AI F); [exact PR7|].
        eapply (ASpPres.presFA_trans AI F); [exact PR78| exact PR89]. }
      assert (RCV : 0 <= rc_okZ rcv <= 2)
        by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
      (* ==== ret (rc_okZ rc): a19A_s4 (s6 = (rc != 0) ; s8, s5 from the frame) and the tail entry ==== *)
      apply A_hsiteA.implMDA_retD'.
      eapply (A19_segA.a19A_s4 FR9 fc9 (ac_s1 F) (V_A F) _ RNG9 m9 rcv (wz SHB) _);
        [ exact RCR | clear - S1R; lia | clear - S1R; lia | exact C456_9
        | exact (RSo9 456 ltac:(lia) ltac:(lia)) | ].
      replace (wz (if rcv =? 0 then 0 else 1)) with (wz (rc_okZ rcv))
        by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; reflexivity).
      apply evt_done. cbv beta. left.
      eapply (A_tr_closeA.arm_tailQ_introA LIB hp AI glob_shzA F RNG RNG9 19%N (rc_okZ rcv) d (vnote_d true l1 dR) s9'
                T X hv sn st h2 fsv m m9);
        [ exact RCV | ].
      eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG9 d (vnote_d true l1 dR) s9' m m9 _ T X hv sn st h2 fsv 2);
        [ exact FPLE09 | exact FP9 | exact ESP | exact AOK | exact MC9 | exact AF9 | exact AK9
        | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR09| exact WVA]
        | exact DI9 | exact MF09 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM9 ].
  Qed.

  (** the two forms the machine record asks, by the contract's own lifts *)
  Theorem iprime_Ax : arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 19%N.
  Proof. apply arm_stmtAx_of. exact iprime_A. Qed.
  Theorem iprime_AxT : arm_stmtAxT RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 19%N.
  Proof. apply arm_stmtAxT_of. exact iprime_Ax. Qed.
End IprimeA.
