(*                          (                 ; api r2          ASAN+UBSAN, lps         ): the PROOF of row AU_V1_HEAD,
   AVStmts.V_snap_stmtA (statement                      bc5267b8), module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V1_HEAD_proof. Route: the 11-15 ASan+UBSan proof D17b/Both/DUA/Sp/
   A_fr_V2A.v (      Both, 0 replay lines) l.1469-2223: T_note_snapA, slot_postP, snap_iter9, snap_loop9 and the      part of
   V_snapA (after the VOP head, which the r2 statement leaves to AU_S06_VOP: it starts at AVStmts.A_V_SNAP with a0 = 0).
   The machine walk is my AU_V1_HEAD_wF (        ); the shared helpers are AVser_lib (        ), the real-frame closes
   A_okitA (              ), the VM-frame pieces AVfr_lib (        ,              ).
   r2 changes against the 11-15 proof (counted, nothing else):
   - module paths: the AU vocabulary (D17b/DUAU/..., ASpFrags.spctx_okA, AVStmts.vpostA); the walk lemmas of AU_V1_HEAD_wF
     over AU_S06_VOP_wH.aur for the 11-15 A_tr_V4A ones over A_tr_J.lregs0; the slot loop in s2 (index) / s3 (address);
   - the notes by AVfr_lib.sp_vnoteA (the AU vnote site as its Section hypothesis vnote_siteA_r2), for the 11-15 A_spvnA
     one (its callee contracts VSN .. FFLAG replaced by the site statement, as AVfr_lib);
   - the real frame (S at s1 + 504 in pscratchA's A_SCR4): the walk's own S writes close by A_okitA.minvc_rfA /
     sprivA_rfA / ASpKitB.presFA_rf (11-15: close_rfA, which also took the slot temporaries the AU frame does not have);
     after dsl_serialize A_okitA.sprivA_presVSA; S's 20 bytes from A_SCR4 by A_okitA.scr4_splitA + S_cellsA_of; S's
     shadow from pscratchA's A_SCR4 shadow facts (sprivA_S_shA here; 11-15 SprivSA); the FNV basis / prime from the slot
     run 4 cells s1 + 472 / s1 + 464 (11-15 s1 + 312 / 304); the state line's format by the walk (11-15 a frame cell);
   - the header note's window [sp - 16, sp) closes by ASpClose.frag_closeA (below sp);
   - local helpers, not in 11-15: close_SA (the S-only close above, one lemma for both S writes), sprivA_S_shA, run4_snapA
     (the slot run 4 cells s1 + 456 / 464 / 472), slots_ctx_snapA (slots_ctxA's last three facts); the line-length
     lemmas udecZ_lenU0 / hex16_lenV / sdecZ_lenV                 ASan A_Vchk_lib (the AU tree does not import it).
   Section hypotheses (R1, the 11-15 proof's as the r2 pieces take them): LR_FRAME, LR_VM (A_fr_V0A l.140-147), LAWS
   (sites/au AsanLawsA_r2: GS_FRAME / ACI_FILE / ACI_BUF Let-bound, as AVfr_lib), vnote_siteA_r2 (AVfr_lib's), SER_DEF /
   SER_INF / SER_RAW / SER_ZBUF / SER_REF / SER_NONE (ArmStmtA's own statements, 11-15 l.259-264), LR_KINDS (l.266-271),
   EKP (l.273-274). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Strings.Ascii.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame ITree Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpClose.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKitB ASpKitW ASpKitTD ShadowKitA A_zallocA A_hsiteA AFpZoneA ASpMach.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA DslPrimD DslRunD DslRunDFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslZlibD DslZlibDA DriverDFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA ArmStmtA ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AVStmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 vnote_siteA_r2 AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require AVfr_lib AVser_lib A_okitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_S06_VOP_wH AU_V1_HEAD_wF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Module WH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_S06_VOP_wH.
Module W := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V1_HEAD_wF.
Module SL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AVser_lib.
Module OK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_okitA.
Module VF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AVfr_lib.
Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.
Module IA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.
Module IK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.
Module AZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.
Module MSP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.

(* ------------------------------------------------------------------ *)
(** ** pure helpers (11-15 A_fr_V1A.v l.112-115; the line lengths as the ASan A_Vchk_lib's, which the AU tree does not
    import; 11-15 A_fr_V2A.v l.1493-1544 the      lines) *)
(* ------------------------------------------------------------------ *)
Lemma fst_pairV : forall {A B} (a : A) (b : B), fst (a, b) = a.
Proof. reflexivity. Qed.
Lemma snd_pairV : forall {A B} (a : A) (b : B), snd (a, b) = b.
Proof. reflexivity. Qed.

Lemma udigits_aux_lenU0 : forall f v, (Datatypes.length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux Datatypes.length]; [lia|].
  destruct (v =? 0); cbn [Datatypes.length]; [lia|]. rewrite length_app. cbn [Datatypes.length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lenU0 : forall v, (1 <= Datatypes.length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [Datatypes.length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [Datatypes.length]. pose proof (udigits_aux_lenU0 23 (v / 10)). lia.
Qed.
Lemma hex_aux_lenV : forall k v acc, Datatypes.length (hex_aux k v acc) = (k + Datatypes.length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [Datatypes.length]. lia. Qed.
Lemma hex16_lenV : forall v, Datatypes.length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_lenV. reflexivity. Qed.
Lemma sdecZ_lenV : forall v, (1 <= Datatypes.length (sdecZ v) <= 25)%nat.
Proof.
  intros v. unfold sdecZ. pose proof (udecZ_lenU0 (- v)). pose proof (udecZ_lenU0 v).
  destruct (v <? 0); cbn [Datatypes.length]; lia.
Qed.

Lemma snap_line_lenA : forall (i : N) kd (nN : N) h (trb : bool),
  1 <= zlength (s "snap slot=" ++ udecN i ++ s " kind=" ++ sdecZ kd ++ s " ser=" ++ udecN nN ++ s "/" ++ hex16 h
                ++ (if trb then s " trunc" else []) ++ [10]) <= 239.
Proof.
  intros. pose proof (udecZ_lenU0 (Z.of_N i)); pose proof (sdecZ_lenV kd); pose proof (udecZ_lenU0 (Z.of_N nN));
  pose proof (hex16_lenV h). unfold udecN.
  destruct trb; unfold zlength; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add];
    repeat (rewrite length_app; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add]); lia.
Qed.
Lemma snap_line_bytesA : forall (i : N) kd (nN : N) h (trb : bool),
  Forall (fun c => 0 <= c < 256) (s "snap slot=" ++ udecN i ++ s " kind=" ++ sdecZ kd ++ s " ser=" ++ udecN nN ++ s "/"
                                  ++ hex16 h ++ (if trb then s " trunc" else []) ++ [10]).
Proof.
  intros. destruct trb;
  repeat first [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DriverDFacts.bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ
               | apply bytes_ok_sdecZ| apply bytes_ok_udecN| apply bytes_ok_hex16| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil].
Qed.
Lemma snap_noser_lenA : forall (i : N) kd,
  1 <= zlength (s "snap slot=" ++ udecN i ++ s " kind=" ++ sdecZ kd ++ s " ser=-" ++ [10]) <= 239.
Proof.
  intros. pose proof (udecZ_lenU0 (Z.of_N i)); pose proof (sdecZ_lenV kd). unfold udecN.
  unfold zlength; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add];
    repeat (rewrite length_app; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add]); lia.
Qed.
Lemma snap_dg_lenA : forall dg st ok err skip last (live : N),
  1 <= zlength (s "snap digest=" ++ hex16 dg ++ s " steps=" ++ udecZ st ++ s " ok=" ++ udecZ ok ++ s " err=" ++ udecZ err
                ++ s " skip=" ++ udecZ skip ++ s " last=" ++ sdecZ last ++ s " live=" ++ udecN live ++ [10]) <= 239.
Proof.
  intros. pose proof (hex16_lenV dg); pose proof (udecZ_lenU0 st); pose proof (udecZ_lenU0 ok); pose proof (udecZ_lenU0 err);
  pose proof (udecZ_lenU0 skip); pose proof (sdecZ_lenV last); pose proof (udecZ_lenU0 (Z.of_N live)). unfold udecN.
  unfold zlength; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add];
    repeat (rewrite length_app; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add]); lia.
Qed.
Lemma fpc_snapV : forall a b c e sx,
  PL.fp_calls (Datatypes.length OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_slot)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_slot
    [PL.PA_i a; PL.PA_i b; PL.PA_lu c; PL.PA_lu e; PL.PA_s sx] = [].
Proof. intros. vm_compute. reflexivity. Qed.
Lemma fpc_snap_noserV : forall a b,
  PL.fp_calls (Datatypes.length OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_slot_noser)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_slot_noser [PL.PA_i a; PL.PA_i b] = [].
Proof. intros. vm_compute. reflexivity. Qed.
Lemma fpc_snap_dgV : forall a b c e f g h,
  PL.fp_calls (Datatypes.length OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_digest)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_digest
    [PL.PA_lu a; PL.PA_lu b; PL.PA_lu c; PL.PA_lu e; PL.PA_lu f; PL.PA_i g; PL.PA_u h] = [].
Proof. intros. vm_compute. reflexivity. Qed.

(** the ser= line's suffix argument: its slot holds .str.28 ("") / .str.27 (" trunc") (11-15 l.159-162) *)
Lemma sfx_staticV : forall b : bool,
  NS.strs_hasA (bv_unsigned (wz (W.au_sfx_str (if b then 0 else 1)))) (if negb b then s " trunc" else []) = true.
Proof. intros [|]; vm_compute; reflexivity. Qed.

(** the three slot facts the      reads (slots_ctxA's last conjuncts) *)
Lemma slots_ctx_snapA : forall F s, slots_ctxA F s ->
  ta_vh s = V_A F + 192 /\ ta_fnvp s = A_FNV_PRIME /\ ta_fnvb s = A_FNV_BASIS.
Proof.
  intros F s H. unfold slots_ctxA in H. cbv zeta in H.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E1 & E2 & E3). split; [exact E1| split; [exact E2| exact E3]].
Qed.

(** S's shadow from pscratchA's A_SCR4 facts (11-15 SprivSA.sprivA_S_shA's role) *)
Lemma sprivA_S_shA : forall `{rc : runConstT} F SPE s sv m, sprivA F SPE s sv m -> 0 <= ac_s1 F -> ac_s1 F + 536 <= 2^60 ->
  shz0 psegs m (S_A F) 20 /\ shw psegs m (S_A F) 20.
Proof.
  intros rc F SPE s sv m (_ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Z4 & W4) & _) H0 H1.
  unfold S_A, A_S_OFF. unfold A_SCR4 in Z4, W4. split.
  - apply (ShadowKitA.shz0_sub _ _ (ac_s1 F + 504) 32); [lia| lia| lia| lia| lia| exact Z4].
  - apply (ShadowKitA.shw_sub _ _ (ac_s1 F + 504) 32); [lia| lia| lia| lia| lia| exact W4].
Qed.

(** the slot run 4 cells the      reads: s1 + 456 (&V.h[0]), s1 + 464 (the prime), s1 + 472 (the basis) *)
Lemma run4_snapA : forall `{rc : runConstT} m S1 s, rw_cells psegs m (S1 + A_SLOT_RUN4) (wcells (slotsA_run4 s)) ->
  rw_cells psegs m (S1 + 456) [C8 (wz (ta_vh s))] /\ rw_cells psegs m (S1 + 464) [C8 (wz (ta_fnvp s))]
  /\ rw_cells psegs m (S1 + 472) [C8 (wz (ta_fnvb s))].
Proof.
  intros rc m S1 s H.
  pose proof (SL.rw_cells_takeV m _ _ 1 (SL.rw_cells_skipV m _ _ 11 H)) as H1.
  pose proof (SL.rw_cells_takeV m _ _ 1 (SL.rw_cells_skipV m _ _ 12 H)) as H2.
  pose proof (SL.rw_cells_takeV m _ _ 1 (SL.rw_cells_skipV m _ _ 13 H)) as H3.
  unfold wcells, slotsA_run4, A_SLOT_RUN4 in H1, H2, H3.
  cbn [map firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1, H2, H3.
  replace (S1 + 368 + 88) with (S1 + 456) in H1 by lia. replace (S1 + 368 + 96) with (S1 + 464) in H2 by lia.
  replace (S1 + 368 + 104) with (S1 + 472) in H3 by lia.
  split; [exact H1| split; [exact H2| exact H3]].
Qed.

Section FrV1HA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation TGT := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvA librep hp AI glob_shzA).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFA F SPE)).
  #[local] Abbreviation VPOST := (AVStmts.vpostA librep hp AI glob_shzA).
  #[local] Abbreviation XAo := (SL.XAobj exit_kitA).

  (** the frame laws (11-15 A_fr_V0A.v l.140-147), word for word over the AU vocabulary *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  (** the image laws as ONE hypothesis (           's method; AVfr_lib's), its frame fields Let-bound *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Let GS_FRAME := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame AI glob_shzA LAWS.
  Let ACI_FILE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file AI glob_shzA LAWS.
  Let ACI_BUF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf AI glob_shzA LAWS.
  (** the AU dsl_vnote site (AVfr_lib's Section hypothesis) *)
  Hypothesis vnote_siteA_r2 :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.vnote_siteA_r2.vnote_siteA_r2_stmt librep hp AI glob_shzA.
  (** the serializer side (11-15 A_fr_V2A.v l.255-274): ArmStmtA's own statements, ASpMach's streams *)
  Hypothesis SER_DEF : ser_stmtA librep hp AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF (MSP.ser_def_streamfA zser_def).
  Hypothesis SER_INF : ser_stmtA librep hp AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_INF (MSP.ser_inf_streamfA zser_inf).
  Hypothesis SER_RAW : ser_stmtA librep hp AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW MSP.ser_bytes_streamfA.
  Hypothesis SER_ZBUF : ser_stmtA librep hp AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF MSP.ser_bytes_streamfA.
  Hypothesis SER_REF : ser_refuse_stmtA librep hp AI glob_shzA exit_kitA.
  Hypothesis SER_NONE : ser_none_stmtA librep hp AI glob_shzA.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF <-> exists z ds, h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds))
      /\ (h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_INF <-> exists z st, h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW <-> exists bs, h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_raw bs))
      /\ (h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF <-> exists bs, h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_zbuf bs)).
  Hypothesis EKP : forall F W m m', presFA AI F W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m' ->
    glob_shzA m' -> exit_kitA m -> exit_kitA m'.

  (** the D-level steps (11-15 A_fr_U0p.v l.74-80, A_fr_V0A.v l.84-92) *)
  Lemma implMDA_bind_evalA : forall {A B} RNG (m0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj A)
      (k : A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj B) (d : DS) (a : A) (d' : DS) st Q ms,
    m0 d st = mret (a, d') st -> IA.implMDA RNG (k a d') st Q ms -> IA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD m0 k d) st Q ms.
  Proof.
    intros A B RNG m0 k d a d' st Q ms E H. unfold IA.implMDA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD, Monad.mbind in *. rewrite E.
    cbn [Monad.mret ebind fst snd]. exact H.
  Qed.
  Lemma implMDA_post_evtV : forall {A} RNG (c : M PStateA A) s (Q Q' : A -> PStateA -> footprint -> machine_state -> Prop) ms,
    IA.implMDA RNG c s Q' ms ->
    (forall a s' RNG' ms', Q' a s' RNG' ms' -> ExecF.evtF psegs RNG' (Q a s' RNG') ms') ->
    IA.implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q Q' ms H HQ. unfold IA.implMDA in *.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.SysStepF.implF_epost_evtF; [exact H|].
    intros [a s'] RNG' ms' Hp. cbn in *. apply HQ. exact Hp.
  Qed.

  (** the per-slot post (11-15 l.1562-1573): at [pc] (the loop step +0x848, or +0x7f4 before its j), the loop registers
      s2 = i and s3 = &h[i] intact *)
  Definition slot_postP (pc : Z) (F : actxA) (SPE : Z) (RNG0 : footprint) (s : trslotsA) (sv : svregs) (m0 : mem) (i ob : Z)
      (r : unit * DS) (st' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG'
    /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y22 y25 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (WH.aur (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F)
                       y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz i) (wz (V_A F + 192 + 24 * i)) y20 y22 y25 y28 y29 y30 y31)
               FR' (wz pc) fc' None m' (seg_rom psegs)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ sprivA F SPE s sv m' /\ PRES F SPE m0 m'
      /\ XAo F (snd r) m' /\ d_out_bytes (snd r) <= ob + 239.

  (** a slot line's note (no stacked words; s2 = i, s3 = &h[i]), ra +0x848 or +0x7f4 (11-15 l.1575-1618) *)
  Lemma T_note_snapA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m0 m : mem)
      (s : trslotsA) (sv : svregs) (c : vmc) (fmt line : list Z) (args : list PL.parg) (A ra i : Z)
      (x5 x6 x7 x12 x13 x14 x15 x16 x17 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d st m c -> sprivA F SPE s sv m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> PRES F SPE m0 m -> XAo F d m -> (ra = W.AU_TR_VSNX \/ ra = W.AU_TR_VSNU) ->
    NS.fmt_staticA A fmt = true -> NS.args_staticA [x12; x13; x14; x15; x16; x17] args ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.renders fmt args line ->
    PL.fp_calls (Datatypes.length fmt) fmt args = [] ->
    1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
    d_out_bytes d + 239 < 2^63 ->
    IA.implMDA RNG (dsl_vnote psa_so set_so_psa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz line d) st
      (slot_postP ra F SPE RNG s sv m0 i (d_out_bytes d))
      (MS (WH.aur (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F)
                  (wz ra) x5 x6 x7 (wz (V_A F)) (wz A) x12 x13 x14 x15 x16 x17 (wz i) (wz (V_A F + 192 + 24 * i)) x20 x22 x25
                  x28 x29 x30 x31)
          FR (wz AddrAU.f_dsl_vnote) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m0 m s sv c fmt line args A ra i x5 x6 x7 x12 x13 x14 x15 x16 x17 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MC SPR FRM PR0 XA ER FMTS ARGS REN FPC LL BY OBR.
    pose proof SP as (AOK & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    unfold WH.aur.
    eapply IK.implMDA_mono.
    { eapply (VF.sp_vnoteA librep hp AI glob_shzA vnote_siteA_r2 F K SPE RNG d st m s sv c fmt line args A (ac_sp F) []
                (wz ra) x5 x6 x7 x12 x13 x14 x15 x16 x17 (wz i) (wz (V_A F + 192 + 24 * i)) x20 x22 x25 x28 x29 x30 x31 FR fc);
        [ exact SP | exact FP | exact MC | exact SPR
        | clear - A32; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia
        | clear - A32; unfold zlength; cbn [Datatypes.length]; lia
        | clear - A32; Z.div_mod_to_equations; lia
        | cbn [u64s]; split; [clear - ALS ALO; pose proof (@ATOP_lo rc); unfold ARM_STACK_A in *; lia|];
          split; [cbn [Datatypes.length Z.of_nat]; clear - AAB AB47; lia|]; intros j Hj; cbn in Hj; clear - Hj; lia
        | exact FMTS | rewrite app_nil_r; exact ARGS | exact REN | exact FPC | exact LL | exact BY | exact OBR | exact FRM ]. }
    intros r st3 RNG3 ms3 (LE3 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
                           & FR3 & fc3 & m3 & EMS & FRM3 & ED3 & MI3 & SPR3 & PR3).
    subst ms3.
    replace (MState.ret_pc (Z_to_bv 64 ra)) with (Z_to_bv 64 ra)
      by (symmetry; apply MState.ret_pc_even; clear - ER; destruct ER as [-> | ->]; unfold W.AU_TR_VSNX, W.AU_TR_VSNU; lia).
    split; [exact LE3|].
    exists (wz ra), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, x20, x22, x25, t3, t4, t5, t6, FR3, fc3, m3.
    split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|].
    split; [eapply presFA_trans; [exact PR0| exact PR3]|].
    rewrite ED3. split.
    - eapply (SL.XAobj_noteA librep hp AI glob_shzA exit_kitA EKP); [exact XA| exact PR3| rewrite <- ED3; exact MI3| reflexivity ..].
    - rewrite SL.vnote_out_bytesA. clear - LL. lia.
  Qed.

  (** the walk's own S writes (a window in S only, [s1 + 504, s1 + 504 + k)): MemInvAc, sprivA and PRES kept
      (11-15 close_rfA's real-frame part; A_okitA.minvc_rfA / sprivA_rfA, ASpKitB.presFA_rf) *)
  Lemma close_SA : forall F K SPE RNG (d : DS) st m m' s sv c LA LBL errv (W : list (Z * Z)),
    spctx_okA F K SPE -> A_minvA.MemInvAo librep hp AI glob_shzA F RNG d st m c LA LBL errv -> sprivA F SPE s sv m ->
    munch W m m' -> wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' -> OK.win_SA F W ->
    (exists S, rw_cells psegs m' (ac_s1 F + A_S_OFF) [CB 20 S]) ->
    A_minvA.MemInvAo librep hp AI glob_shzA F RNG d st m' c LA LBL errv /\ sprivA F SPE s sv m' /\ PRES F SPE m m'.
  Proof.
    intros F K SPE RNG d st m m' s sv c LA LBL errv W SP MO SPR MU WM MI' HW SS'.
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF3b & _).
    pose proof MO as (V & REL & WF & CH & SCR & HP & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF in *; lia).
    pose proof (OK.win_SA_in _ _ HW) as HI. unfold A_S_OFF in HI.
    assert (HRF : ASpKitB.win_rf (ac_s1 F + 504) (ac_s1 F + 524) W)
      by (replace (ac_s1 F + 524) with (ac_s1 F + 504 + 20) by lia; exact HI).
    split; [| split].
    - eapply (OK.minvc_rfA librep hp AI glob_shzA LR_FRAME GS_FRAME F RNG d st m m' c LA LBL errv W (ac_s1 F + 504) (ac_s1 F + 524)
                MO AOK MU WM MI' HRF);
        unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *; lia.
    - eapply (OK.sprivA_rfA F SPE s sv m m' W SPR MU WM HW SS' ES1);
        unfold HIGHMEM_LO, ARM_STACK_A in *; lia.
    - eapply (ASpKitB.presFA_rf AI F SPE m m' W (ac_s1 F + 504) (ac_s1 F + 524) RNG (psa_m st) (ac_lb F ++ LA ++ LBL) HP);
        [ apply incl_appl, incl_refl | exact MU | exact WM | exact HRF | lia | lia
        | unfold HIGHMEM_LO, ARM_STACK_A in *; lia | unfold ARM_STACK_A in *; lia | exact FKA ].
  Qed.

  (** one slot (11-15 l.1620-1995): the dead slot, or dsl_serialize and the slot line *)
  Lemma snap_iter9 : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m0 m : mem)
      (s : trslotsA) (sv : svregs) (i : Z)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivA F SPE s sv m -> slots_invA F K s ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    PRES F SPE m0 m -> XAo F d m -> 0 <= i < 16 -> d_out_bytes d + 239 < 2^63 ->
    IA.implMDA RNG (snap_slotD psa_so set_so_psa TGT (Z.to_N i) d) st
      (slot_postP W.AU_TR_VSNX F SPE RNG s sv m0 i (d_out_bytes d))
      (MS (WH.aur (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F)
                  x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) (wz (V_A F + 192 + 24 * i)) x20 x22 x25 x28 x29 x30 x31)
          FR (wz W.AU_TR_VSNI) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m0 m s sv i x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV FRM PR0 XA IR OB.
    pose proof MI as MI0. pose proof SPR as SPR0. pose proof XA as (DI & EKm & SM2 & SM1).
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d st m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c)); exists LA, LBL, errv; exact MO).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    pose proof (vw_h_len _ WF) as DHL.
    (* the frame: slot run 4 (s1 + 472, the FNV basis) and S's bytes (pscratchA's A_SCR4) *)
    pose proof SPR as ((_ & _ & _ & RUN4) & _ & _ & (_ & _ & _ & (k4 & Q4) & _) & _).
    unfold A_SCR4 in Q4.
    destruct (OK.scr4_splitA m _ k4 Q4) as (Q4a & _).
    destruct (OK.S_cellsA_of m _ _ Q4a) as (u0 & u1 & u2 & SS0).
    pose proof SINV as (SCTX & _). destruct (slots_ctx_snapA F s SCTX) as (EVH & EFNVP & EFNVB).
    destruct (run4_snapA m (ac_s1 F) s RUN4) as (_ & _ & SFB). rewrite EFNVB in SFB.
    assert (TOP3 : ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top, page_round_up_Z, page_size. rewrite <- SP0.
      clear - TS ESP ES1 SPE16. Z.div_mod_to_equations. lia. }
    assert (WVF : forall a, winVSA F a -> winFA F SPE a).
    { intros a [Ha|Ha]; unfold winFA.
      - right. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Ha.
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. lia.
      - left. unfold S_A, A_S_OFF in Ha. clear - Ha ES1 TS ESP. lia. }
    set (bFK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake A_TR_FKC) (ac_fr F)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)).
    assert (FKB1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bFK <= ac_fr F) by (subst bFK; cbn; lia).
    assert (FKB2 : ac_fr F + 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bFK
                                     + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size bFK)
      by (subst bFK; cbn; change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048; lia).
    (* the model: the slot's entry *)
    unfold DslRunD.snap_slotD, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at.
    apply ASpKitTD.implMDA_pure_bindA. cbv beta zeta.
    rewrite (fst_pairV (nthN (Z.to_N i) (d_h d) h_empty) d), (snd_pairV (nthN (Z.to_N i) (d_h d) h_empty) d).
    assert (IN : In (nthN (Z.to_N i) (d_h d) h_empty) (d_h d)).
    { rewrite nthN_nth, A_hsiteA.Z_nat_NA by (clear - IR; lia). apply nth_In. rewrite DHL. clear - IR. lia. }
    set (e := nthN (Z.to_N i) (d_h d) h_empty) in *.
    assert (Ee : nthN (Z.to_N i) (d_h d) h_empty = e) by reflexivity. clearbody e.
    apply AZ.implMDA_prefix.
    pose proof (fun Q =>
      W.AU_tr_VSNI RNG Q (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F) i A_FNV_BASIS c m FR fc
        u0 u1 u2 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x25 x28 x29 x30 x31
        VIM ltac:(clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia) IR
        ltac:(unfold A_FNV_BASIS; clear; lia) V WFC MEMI
        ltac:(clear - VF ALS ES1; unfold VSIZE, ARM_STACK_A in *; lia)
        ltac:(clear - TS ESP ES1 SAB AB47; lia) SFB SS0 FP6
        ltac:(eapply ExecF.rng_sub'; [exact FP1| clear - TOP3 ALS ES1 AL ALO; unfold ARM_STACK_A in *; lia])
        ltac:(eapply ExecF.rng_sub'; [exact FP1| clear - TOP3 ALS ES1 AL ALO; unfold ARM_STACK_A in *; lia])) as WALKI.
    apply WALKI.
    - (* a dead slot: nothing *)
      intros p n NTH. apply ExecF.evtF_done.
      pose proof (A_hsiteA.hs_rel_nth_errorA hp _ _ _ _ _ _ HS NTH) as (EK & _).
      rewrite <- (A_hsiteA.Z_nat_NA i) in EK by (clear - IR; lia). rewrite <- nthN_nth in EK. rewrite Ee in EK.
      rewrite <- EK. cbn [Z.eqb]. cbv iota.
      apply AZ.implMDA_retD. apply ExecF.evtF_done.
      split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl|].
      exists x1, x5, x6, x7, (wz 0), x11, x12, x13, x14, x15, x16, x17, x20, x22, x25, x28, x29, x30, x31, FR, fc, m.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact MI0|]. split; [exact SPR0|]. split; [exact PR0|].
      split; [exact XA| cbn [snd]; clear; lia].
    - (* a live slot: the serializer *)
      intros m3 kd p n NTH K0 MU3 WM3 MI3 V3 SC3.
      pose proof (proj1 (Forall_forall _ _) (wf_h c WFC) _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
      (* the close after S := (basis, 0, 0): S alone in the real frame *)
      assert (CL3 : A_minvA.MemInvAo librep hp AI glob_shzA F RNG d st m3 c LA LBL errv /\ sprivA F SPE s sv m3 /\ PRES F SPE m m3).
      { eapply (close_SA F K SPE RNG d st m m3 s sv c LA LBL errv _ SP MO SPR MU3 WM3 MI3).
        - constructor; [unfold A_S_OFF; cbn; clear; lia| constructor].
        - eexists. unfold A_S_OFF. apply ASpKitW.rw_cells_as_CB; [exact SC3| reflexivity]. }
      destruct CL3 as (MO3 & SPR3 & PR3).
      assert (MC3 : MemInvAc librep hp AI glob_shzA F RNG d st m3 c)
        by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m3 c)); exists LA, LBL, errv; exact MO3).
      assert (PR03 : PRES F SPE m0 m3) by (eapply presFA_trans; [exact PR0| exact PR3]).
      pose proof MO3 as (_ & _ & _ & _ & _ & HP3 & LR3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI3 & STK3 & _).
      pose proof MO3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GLOB3 & _).
      assert (S03 : S_cells0A m3 F) by (unfold S_cells0A, S_A, A_S_OFF; exact SC3).
      assert (PWS : nthN (Z.to_N i) (pws c) 0 = p) by (apply (SL.pws_nthA c i kd p n NTH); clear - IR; lia).
      pose proof (A_hsiteA.hs_rel_nth_errorA hp _ _ _ _ _ _ HS NTH) as (EK & EPp & _ & EN).
      rewrite <- (A_hsiteA.Z_nat_NA i) in EK, EPp, EN by (clear - IR; lia). rewrite <- nthN_nth in EK, EPp, EN.
      rewrite Ee in EK, EPp, EN.
      pose proof (LR_KINDS m3 d (pws c) LA LBL e LR3 IN) as (KD & KI & _ & _ & KRW & KZB).
      assert (EK3 : exit_kitA m3).
      { eapply (EKP F (winFA F SPE) m m3 PR3); [| exact GLOB3| exact EKm].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_rtcells. exact HP3. }
      (* the model: a live slot, the serializer *)
      apply ExecF.evtF_done.
      rewrite <- EK. replace (kd =? 0) with false by (symmetry; apply Z.eqb_neq; exact K0). cbv iota.
      rewrite <- EN.
      assert (EE : e = {| h_kind := kd; h_p := h_p e; h_n := n |}) by (rewrite EK, EN; destruct e; reflexivity).
      assert (SSH3 : shz0 psegs m3 (S_A F) 20 /\ shw psegs m3 (S_A F) 20)
        by (apply (sprivA_S_shA F SPE s sv m3 SPR3); clear - ES1 TS ESP SAB AB47 SPA; lia).
      assert (SLA : S_A F + 20 <= ac_ab F) by (unfold S_A, A_S_OFF; clear - ES1 TS ESP SAB; lia).
      assert (SLT : S_A F + 20 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F))
        by (unfold S_A, A_S_OFF; clear - TOP3; lia).
      destruct (h_p e) as [o|] eqn:EPo.
      + (* a payload *)
        destruct (SL.ser_refusesA o) eqn:RFS.
        { (* patch 13x: the run ends *)
          destruct o as [bs|bs|z ds|z ist]; cbn [SL.ser_refusesA] in RFS; try discriminate RFS.
          assert (K3 : kd = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF)
            by (rewrite EK; apply (proj2 KD); exists z, ds; first [exact EPo| reflexivity]).
          eapply VF.implMDA_bindDV with (Q1 := fun _ _ _ _ => False); [| intros a d' s' RNG' ms' []].
          eapply SL.z_serD_refuseA; [exact RFS|].
          unfold WH.aur.
          eapply (SER_REF F RNG d st c (Z.to_N i) z ds n);
            [ exact AOK | exact SM2 | exact SM1 | exact FP | exact MC3 | exact DI | exact S03 | exact ES1 | exact SLA | exact SLT
            | exact (proj1 SSH3) | exact (proj2 SSH3) | clear - IR; lia
            | rewrite Ee, EE; try rewrite EPo; rewrite K3; reflexivity | exact RFS | reflexivity | reflexivity | reflexivity
            | left; reflexivity | rewrite K3; reflexivity | rewrite PWS; reflexivity | reflexivity
            | unfold S_A, A_S_OFF; reflexivity | exact FRM | exact EK3 ]. }
        destruct (SL.z_serD_evalA RESV zstepD zkill_def zkill_inf zser_def zser_inf kd o n d st RFS) as (stream & EVAL & SCASES).
        eapply (implMDA_bind_evalA RNG _ _ d (Some stream) d st); [exact EVAL|]. cbv iota beta zeta.
        change (dtD_limits TGT) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz.
        apply AZ.implMDA_prefix.
        unfold WH.aur.
        eapply ExecF.evtF_cut.
        { destruct SCASES as [(bs & -> & SF)|[(bs & -> & SF)|[(z & ds & -> & SF)|(z & ist & -> & SF)]]].
          - assert (K1 : kd = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW)
              by (rewrite EK; apply (proj2 KRW); exists bs; first [exact EPo| reflexivity]).
            eapply (SER_RAW F RNG d st c (Z.to_N i) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_raw bs) n stream);
              [ exact AOK | exact SM2 | exact SM1 | exact FP | exact MC3 | exact DI | exact S03 | exact ES1 | exact SLA | exact SLT
              | exact (proj1 SSH3) | exact (proj2 SSH3) | clear - IR; lia
              | rewrite Ee, EE; try rewrite EPo; rewrite K1; reflexivity | exact SF | reflexivity | reflexivity | reflexivity
              | left; reflexivity | rewrite K1; reflexivity | rewrite PWS; reflexivity | reflexivity
              | unfold S_A, A_S_OFF; reflexivity | exact FRM ].
          - assert (K2 : kd = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF)
              by (rewrite EK; apply (proj2 KZB); exists bs; first [exact EPo| reflexivity]).
            eapply (SER_ZBUF F RNG d st c (Z.to_N i) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_zbuf bs) n stream);
              [ exact AOK | exact SM2 | exact SM1 | exact FP | exact MC3 | exact DI | exact S03 | exact ES1 | exact SLA | exact SLT
              | exact (proj1 SSH3) | exact (proj2 SSH3) | clear - IR; lia
              | rewrite Ee, EE; try rewrite EPo; rewrite K2; reflexivity | exact SF | reflexivity | reflexivity | reflexivity
              | left; reflexivity | rewrite K2; reflexivity | rewrite PWS; reflexivity | reflexivity
              | unfold S_A, A_S_OFF; reflexivity | exact FRM ].
          - assert (K3 : kd = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF)
              by (rewrite EK; apply (proj2 KD); exists z, ds; first [exact EPo| reflexivity]).
            eapply (SER_DEF F RNG d st c (Z.to_N i) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds) n stream);
              [ exact AOK | exact SM2 | exact SM1 | exact FP | exact MC3 | exact DI | exact S03 | exact ES1 | exact SLA | exact SLT
              | exact (proj1 SSH3) | exact (proj2 SSH3) | clear - IR; lia
              | rewrite Ee, EE; try rewrite EPo; rewrite K3; reflexivity | exact SF | reflexivity | reflexivity | reflexivity
              | left; reflexivity | rewrite K3; reflexivity | rewrite PWS; reflexivity | reflexivity
              | unfold S_A, A_S_OFF; reflexivity | exact FRM ].
          - assert (K4 : kd = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_INF)
              by (rewrite EK; apply (proj2 KI); exists z, ist; first [exact EPo| reflexivity]).
            eapply (SER_INF F RNG d st c (Z.to_N i) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf z ist) n stream);
              [ exact AOK | exact SM2 | exact SM1 | exact FP | exact MC3 | exact DI | exact S03 | exact ES1 | exact SLA | exact SLT
              | exact (proj1 SSH3) | exact (proj2 SSH3) | clear - IR; lia
              | rewrite Ee, EE; try rewrite EPo; rewrite K4; reflexivity | exact SF | reflexivity | reflexivity | reflexivity
              | left; reflexivity | rewrite K4; reflexivity | rewrite PWS; reflexivity | reflexivity
              | unfold S_A, A_S_OFF; reflexivity | exact FRM ]. }
        intros ms9 (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR9 & fc9 & m9 & -> & FRM9 & MI9 & SC9
                    & PR39 & SHZ9 & SHW9).
        replace (MState.ret_pc (Z_to_bv 64 W.AU_TR_VSNS)) with (Z_to_bv 64 W.AU_TR_VSNS)
          by (symmetry; apply MState.ret_pc_even; clear; unfold W.AU_TR_VSNS; lia).
        assert (SPR9 : sprivA F SPE s sv m9).
        { eapply (OK.sprivA_presVSA AI F SPE s sv m3 m9 bFK SPR3 PR39);
            [ unfold S_cellsNA in SC9; cbv zeta in SC9; eexists; apply ASpKitW.rw_cells_as_CB; [exact SC9| reflexivity]
            | exact SHZ9 | exact SHW9 | exact FK5 | exact FKB1 | exact FKB2 | exact ES1 | exact A32
            | clear - TS ESP; lia | exact SPE16 | clear - SAB AB47; lia | clear - VF; lia | exact FR32
            | clear - VF ALS; unfold ARM_STACK_A in *; lia ]. }
        assert (PR9 : PRES F SPE m m9) by (eapply presFA_trans; [exact PR3| eapply presFA_weaken; [exact PR39| exact WVF]]).
        destruct MI9 as (c9 & MC9).
        pose proof (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m9 c9) MC9) as (LA9 & LBL9 & errv9 & MO9).
        pose proof MO9 as (V9 & REL9 & WF9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI9 & STK9 & _).
        pose proof (minv_wfcA librep hp AI glob_shzA _ _ _ _ _ c9 LA9 LBL9 errv9 AOK MO9) as WFC9.
        pose proof REL9 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                            & HS9 & _).
        pose proof (wf_h_len c9 WFC9) as HL9.
        destruct (nth_error (mv_h c9) (Z.to_nat i)) as [[[k9 p9] n9]|] eqn:NTH9.
        2:{ exfalso. apply nth_error_None in NTH9. unfold NHANDLES in HL9. clear - NTH9 HL9 IR. lia. }
        pose proof (A_hsiteA.hs_rel_nth_errorA hp _ _ _ _ _ _ HS9 NTH9) as (EK9 & _).
        rewrite <- (A_hsiteA.Z_nat_NA i) in EK9 by (clear - IR; lia). rewrite <- nthN_nth in EK9. rewrite Ee in EK9.
        assert (Ek9 : k9 = kd) by (rewrite EK9, EK; reflexivity). rewrite Ek9 in NTH9. clear EK9 Ek9.
        pose proof SPR9 as ((_ & _ & _ & RUN49) & _).
        destruct (run4_snapA m9 (ac_s1 F) s RUN49) as (_ & TP9 & _). rewrite EFNVP in TP9. unfold A_FNV_PRIME in TP9.
        pose proof (SL.ser_close_eqA stream) as (En & Eh & Etr). pose proof (SL.ser_acc_lengthA stream) as [AL1 AL2].
        rewrite En, Eh, Etr.
        unfold S_cellsNA in SC9. cbv zeta in SC9.
        change (if zlength stream <=? 4194304 then 0 else 1) with (SL.ser_trA stream) in SC9. unfold S_A, A_S_OFF in SC9.
        pose proof (SL.fnv64_rangeA (@firstn Z (Z.to_nat 4194304) stream)) as HR.
        set (acc := @firstn Z (Z.to_nat 4194304) stream) in *. clearbody acc.
        assert (TB : SL.ser_trA stream = (if zlength stream <=? 4194304 then 0 else 1)) by reflexivity.
        set (bt := zlength stream <=? 4194304) in *. set (tr := SL.ser_trA stream) in *. clearbody tr bt.
        assert (TR : tr = 0 \/ tr = 1) by (rewrite TB; destruct bt; lia).
        assert (NL : Z.of_N (lengthN acc) = zlength acc) by (rewrite lengthN_length; unfold zlength; lia).
        assert (ACR : 0 <= zlength acc) by (unfold zlength; lia).
        set (hh := SL.obj_closeA (fnv64 acc) tr).
        assert (HHR : 0 <= hh < 2^64) by (unfold hh, SL.obj_closeA; apply Z.mod_pos_bound; clear; lia).
        pose proof (fun Q =>
          W.AU_tr_VSNA RNG Q (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F)
            i kd (fnv64 acc) (zlength acc) tr 0 c9 m9 FR9 fc9 (wz W.AU_TR_VSNS) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x22 x25 t3 t4 t5 t6
            VIM ltac:(clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia) IR V9 WFC9
            (ex_intro _ p9 (ex_intro _ n9 NTH9)) HR ltac:(clear - AL1 ACR; lia) TR ltac:(clear; lia)
            TP9 SC9 ltac:(clear - VF ALS ES1; unfold VSIZE, ARM_STACK_A in *; lia)
            ltac:(clear - TS ESP ES1 SAB AB47; lia) MEMI9 FP6
            ltac:(eapply ExecF.rng_sub'; [exact FP1| clear - TOP3 ALS ES1 AL ALO; unfold ARM_STACK_A in *; lia])
            ltac:(eapply ExecF.rng_sub'; [exact FP1| clear - TOP3 ALS ES1 AL ALO; unfold ARM_STACK_A in *; lia])) as WALKA.
        cbv zeta in WALKA. fold hh in WALKA. unfold WH.aur in WALKA.
        apply WALKA.
        * intros NZ. exfalso. apply NZ. reflexivity.
        * intros m10 _ MU10 WM10 MI10 V10 SC10. apply ExecF.evtF_done.
          assert (CL10 : A_minvA.MemInvAo librep hp AI glob_shzA F RNG d st m10 c9 LA9 LBL9 errv9 /\ sprivA F SPE s sv m10
                         /\ PRES F SPE m9 m10).
          { eapply (close_SA F K SPE RNG d st m9 m10 s sv c9 LA9 LBL9 errv9 _ SP MO9 SPR9 MU10 WM10 MI10).
            - constructor; [unfold A_S_OFF; cbn; clear; lia| constructor].
            - eexists. unfold A_S_OFF. apply ASpKitW.rw_cells_as_CB; [exact SC10| reflexivity]. }
          destruct CL10 as (MO10 & SPR10 & PR10).
          assert (MC10 : MemInvAc librep hp AI glob_shzA F RNG d st m10 c9)
            by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m10 c9)); exists LA9, LBL9, errv9; exact MO10).
          assert (PRm10 : PRES F SPE m m10) by (eapply presFA_trans; [exact PR9| exact PR10]).
          assert (XA10 : XAo F d m10)
            by (eapply (SL.XAobj_step librep hp AI glob_shzA exit_kitA EKP); [exact XA| exact PRm10| exists c9; exact MC10| reflexivity ..]).
          eapply (T_note_snapA F K SPE RNG d st m0 m10 s sv c9
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_slot _
                    [PL.PA_i (Z.of_N (Z.to_N i)); PL.PA_i kd; PL.PA_lu (Z.of_N (lengthN acc)); PL.PA_lu hh;
                     PL.PA_s (if negb bt then DslBytes.s " trunc" else [])]
                    AddrAU.d___str__34 W.AU_TR_VSNX i);
            [ exact SP | exact FP | exact MC10 | exact SPR10 | exact FRM9
            | eapply presFA_trans; [exact PR0| exact PRm10] | exact XA10 | left; reflexivity
            | vm_compute; reflexivity
            | cbn [NS.args_staticA NS.arg_staticA];
              split; [rewrite Z2N.id by (clear - IR; lia);
                      split; [clear - IR; lia| rewrite MState.unsigned_lit by (clear - IR; lia); reflexivity]|];
              split; [split; [clear - EWF; lia| rewrite MState.unsigned_lit by (clear - EWF; lia); reflexivity]|];
              split; [split; [clear - NL AL1 ACR; lia| rewrite MState.unsigned_lit by (clear - AL1 ACR; lia); clear - NL; lia]|];
              split; [split; [clear - HHR; lia| rewrite MState.unsigned_lit by (clear - HHR; lia); reflexivity]|];
              split; [rewrite TB; apply sfx_staticV| exact I]
            | apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.line_snap_slot (Z.to_N i) kd (lengthN acc) hh
                       (if negb bt then DslBytes.s " trunc" else []));
              [clear - IR; lia| clear - EWF; lia| clear - NL AL1; lia| exact HHR| destruct bt; cbv; discriminate]
            | apply fpc_snapV
            | apply snap_line_lenA
            | apply snap_line_bytesA
            | exact OB ].
      + (* no payload: dsl_serialize's default case, a0 = 1, the ser=- line *)
        eapply (implMDA_bind_evalA RNG _ _ d (@None (list Z)) d st); [reflexivity|]. cbv iota beta.
        change (dtD_limits TGT) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz.
        apply AZ.implMDA_prefix.
        unfold WH.aur.
        eapply ExecF.evtF_cut.
        { eapply (SER_NONE F RNG d st c (Z.to_N i) kd n);
            [ exact AOK | exact SM2 | exact SM1 | exact FP | exact MC3 | exact DI | exact S03 | exact ES1 | exact SLA | exact SLT
            | exact (proj1 SSH3) | exact (proj2 SSH3) | clear - IR; lia
            | rewrite Ee, EE; try rewrite EPo; reflexivity | exact K0 | reflexivity | reflexivity | reflexivity
            | left; reflexivity | reflexivity | rewrite PWS; reflexivity | reflexivity
            | unfold S_A, A_S_OFF; reflexivity | exact FRM ]. }
        intros ms9 (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR9 & fc9 & m9 & -> & FRM9 & MI9 & SC9
                    & PR39 & SHZ9 & SHW9).
        replace (MState.ret_pc (Z_to_bv 64 W.AU_TR_VSNS)) with (Z_to_bv 64 W.AU_TR_VSNS)
          by (symmetry; apply MState.ret_pc_even; clear; unfold W.AU_TR_VSNS; lia).
        assert (SPR9 : sprivA F SPE s sv m9).
        { eapply (OK.sprivA_presVSA AI F SPE s sv m3 m9 bFK SPR3 PR39);
            [ unfold S_cells0A in SC9; eexists; apply ASpKitW.rw_cells_as_CB; [exact SC9| reflexivity]
            | exact SHZ9 | exact SHW9 | exact FK5 | exact FKB1 | exact FKB2 | exact ES1 | exact A32
            | clear - TS ESP; lia | exact SPE16 | clear - SAB AB47; lia | clear - VF; lia | exact FR32
            | clear - VF ALS; unfold ARM_STACK_A in *; lia ]. }
        assert (PR9 : PRES F SPE m m9) by (eapply presFA_trans; [exact PR3| eapply presFA_weaken; [exact PR39| exact WVF]]).
        destruct MI9 as (c9 & MC9).
        pose proof (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m9 c9) MC9) as (LA9 & LBL9 & errv9 & MO9).
        pose proof MO9 as (V9 & REL9 & WF9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI9 & STK9 & _).
        pose proof (minv_wfcA librep hp AI glob_shzA _ _ _ _ _ c9 LA9 LBL9 errv9 AOK MO9) as WFC9.
        pose proof REL9 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                            & HS9 & _).
        pose proof (wf_h_len c9 WFC9) as HL9.
        destruct (nth_error (mv_h c9) (Z.to_nat i)) as [[[k9 p9] n9]|] eqn:NTH9.
        2:{ exfalso. apply nth_error_None in NTH9. unfold NHANDLES in HL9. clear - NTH9 HL9 IR. lia. }
        pose proof (A_hsiteA.hs_rel_nth_errorA hp _ _ _ _ _ _ HS9 NTH9) as (EK9 & _).
        rewrite <- (A_hsiteA.Z_nat_NA i) in EK9 by (clear - IR; lia). rewrite <- nthN_nth in EK9. rewrite Ee in EK9.
        assert (Ek9 : k9 = kd) by (rewrite EK9, EK; reflexivity). rewrite Ek9 in NTH9. clear EK9 Ek9.
        pose proof SPR9 as ((_ & _ & _ & RUN49) & _).
        destruct (run4_snapA m9 (ac_s1 F) s RUN49) as (_ & TP9 & _). rewrite EFNVP in TP9. unfold A_FNV_PRIME in TP9.
        unfold S_cells0A, S_A, A_S_OFF in SC9.
        assert (XA9 : XAo F d m9)
          by (eapply (SL.XAobj_step librep hp AI glob_shzA exit_kitA EKP); [exact XA| exact PR9| exists c9; exact MC9| reflexivity ..]).
        pose proof (fun Q =>
          W.AU_tr_VSNA RNG Q (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F)
            i kd fnv_basis 0 0 1 c9 m9 FR9 fc9 (wz W.AU_TR_VSNS) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x22 x25 t3 t4 t5 t6
            VIM ltac:(clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia) IR V9 WFC9
            (ex_intro _ p9 (ex_intro _ n9 NTH9)) ltac:(unfold fnv_basis; clear; lia) ltac:(clear; lia) ltac:(left; reflexivity)
            ltac:(clear; lia)
            TP9 SC9 ltac:(clear - VF ALS ES1; unfold VSIZE, ARM_STACK_A in *; lia)
            ltac:(clear - TS ESP ES1 SAB AB47; lia) MEMI9 FP6
            ltac:(eapply ExecF.rng_sub'; [exact FP1| clear - TOP3 ALS ES1 AL ALO; unfold ARM_STACK_A in *; lia])
            ltac:(eapply ExecF.rng_sub'; [exact FP1| clear - TOP3 ALS ES1 AL ALO; unfold ARM_STACK_A in *; lia])) as WALKA.
        cbv zeta in WALKA. unfold WH.aur in WALKA.
        apply WALKA.
        * intros _. apply ExecF.evtF_done.
          eapply implMDA_post_evtV.
          { eapply (T_note_snapA F K SPE RNG d st m0 m9 s sv c9
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_slot_noser _
                      [PL.PA_i (Z.of_N (Z.to_N i)); PL.PA_i kd] AddrAU.d___str__33 W.AU_TR_VSNU i);
              [ exact SP | exact FP | exact MC9 | exact SPR9 | exact FRM9
              | eapply presFA_trans; [exact PR0| exact PR9] | exact XA9 | right; reflexivity
              | vm_compute; reflexivity
              | cbn [NS.args_staticA NS.arg_staticA];
                split; [rewrite Z2N.id by (clear - IR; lia);
                        split; [clear - IR; lia| rewrite MState.unsigned_lit by (clear - IR; lia); reflexivity]|];
                split; [split; [clear - EWF; lia| rewrite MState.unsigned_lit by (clear - EWF; lia); reflexivity]| exact I]
              | apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.line_snap_slot_noser (Z.to_N i) kd);
                [clear - IR; lia| clear - EWF; lia]
              | apply fpc_snap_noserV
              | apply snap_noser_lenA
              | repeat first [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DriverDFacts.bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ
                             | apply bytes_ok_sdecZ| apply bytes_ok_udecN| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
              | exact OB ]. }
          intros r st' RNG' ms' (LE & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y20 & y22 & y25
                                 & y28 & y29 & y30 & y31 & FR' & fc' & m' & EMS & HR').
          subst ms'.
          apply (W.AU_tr_VSNJ RNG' _ _ FR' fc' m').
          apply ExecF.evtF_done.
          split; [exact LE|].
          exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y20, y22, y25, y28, y29, y30, y31, FR', fc', m'.
          split; [reflexivity| exact HR'].
        * intros m' E. discriminate E.
  Qed.

  (** the slot loop: slots i .. 15 ([cnt] = 16 - i iterations of [mrep_aux]), ending at the join (11-15 l.1997-2048) *)
  Lemma snap_loop9 : forall (cnt : nat) (F : actxA) (K : spconst) (SPE : Z) (sv : svregs) (m0 : mem) (i : Z) (acc : list unit)
      (RNG : footprint) (d : DS) (st : PStateA) (s : trslotsA)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem),
    spctx_okA F K SPE -> fpA F RNG -> (1 <= cnt)%nat -> Z.of_nat cnt + i = 16 -> 0 <= i ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> MINV F RNG d st m -> sprivA F SPE s sv m -> slots_invA F K s ->
    PRES F SPE m0 m -> XAo F d m ->
    d_out_bytes d + 239 * Z.of_nat cnt < 2^63 ->
    IA.implMDA RNG (mrep_aux cnt (Z.to_N i) (snap_slotD psa_so set_so_psa TGT) acc d) st
      (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
         /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y22 y25 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32)
                   (m' : mem),
           ms' = MS (WH.aur (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F)
                            y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz 16) (wz (V_A F + 576)) y20 y22 y25 y28 y29 y30 y31)
                    FR' (wz A_TR_JOIN) fc' None m' (seg_rom psegs)
           /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ sprivA F SPE s sv m'
           /\ PRES F SPE m0 m' /\ XAo F (snd r) m')
      (MS (WH.aur (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F)
                  x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) (wz (V_A F + 192 + 24 * i)) x20 x22 x25 x28 x29 x30 x31)
          FR (wz W.AU_TR_VSNI) fc None m (seg_rom psegs)).
  Proof.
    induction cnt as [|cnt IH]; intros F K SPE sv m0 i acc RNG d st s x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x25
      x28 x29 x30 x31 FR fc m SP FP Hcnt Hsum Hi FRM MI SPR SINV PR XA OB; [lia|].
    pose proof MI as MIc.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MIc.
    cbn [mrep_aux]. eapply VF.implMDA_bindDV.
    { exact (snap_iter9 F K SPE RNG d st m0 m s sv i x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x25 x28 x29 x30 x31 FR fc
               SP FP MI SPR SINV FRM PR XA ltac:(clear - Hsum Hi Hcnt; lia) ltac:(clear - OB; lia)). }
    intros u d1 st1 RNG1 ms1 (LE1 & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y20 & y22 & y25
                              & y28 & y29 & y30 & y31 & FR1 & fc1 & m1 & EMS & FRM1 & MI1 & SPR1 & PR1 & XA1 & OB1).
    subst ms1. cbn [snd] in MI1, XA1, OB1. cbv beta.
    assert (FPn : fpA F RNG1)
      by (eapply (AFpZoneA.fpA_fpk_minv AI librep hp glob_shzA); [exact AOK| exact MI1| exact LE1| exact FP]).
    replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia.
    apply AZ.implMDA_prefix.
    apply (W.AU_tr_VSNX RNG1 _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F) i m1 FR1 fc1
             y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y22 y25 y28 y29 y30 y31
             VIM ltac:(clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia) ltac:(clear - Hsum Hi; lia)).
    - intros LT. apply ExecF.evtF_done.
      destruct cnt as [|cnt']; [exfalso; clear - Hsum LT; lia|].
      eapply IK.implMDA_mono.
      { exact (IH F K SPE sv m0 (i + 1) (u :: acc) RNG1 d1 st1 s y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y22 y25
                 y28 y29 y30 y31 FR1 fc1 m1 SP FPn ltac:(lia) ltac:(clear - Hsum; lia) ltac:(clear - Hi; lia)
                 FRM1 MI1 SPR1 SINV PR1 XA1 ltac:(clear - OB OB1; lia)). }
      intros r st' RNG' ms' (LE' & H).
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact LE1| exact LE']| exact H].
    - intros EQ. apply ExecF.evtF_done.
      destruct cnt as [|cnt']; [| exfalso; clear - Hsum EQ; lia].
      cbn [mrep_aux]. apply AZ.implMDA_retD. apply ExecF.evtF_done.
      split; [exact LE1|].
      exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y20, y22, y25, y28, y29, y30, y31, FR1, fc1, m1.
      split; [reflexivity|]. split; [exact FRM1|]. split; [exact MI1|]. split; [exact SPR1|]. split; [exact PR1| exact XA1].
  Qed.

  (** ** the row: AVStmts.V_snap_stmtA (the      part of 11-15 V_snapA, l.2073-2222): the live count, the state line with
      the count as one stacked word at sp - 16, the slot loop, the join *)
  Lemma V_snap_proofA : AVStmts.V_snap_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA.
  Proof.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM EKm SM2 SM1.
    assert (XA : XAo F d m) by (split; [exact DI| split; [exact EKm| split; [exact SM2| exact SM1]]]).
    unfold DslRunD.dsl_snapD. apply AZ.implMDA_getD. cbv beta.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R12 & R13 & R14 & R15 & _ & R17 & _ & _ & _ & _ & _ & _ & R24
                       & _ & _ & HS & _).
    pose proof (SL.liveA0_rel hp (d_h d) (mv_h c) HS) as LV.
    pose proof (wf_h_len c WFC) as HLc. pose proof (SL.liveA_count_range 0 (mv_h c)) as LCR. rewrite HLc in LCR.
    unfold NHANDLES in LCR.
    pose proof (vw_digest _ WF) as RDG. pose proof (vw_steps _ WF) as RST. pose proof (vw_budget _ WF) as RBU.
    pose proof (vw_step_max _ WF) as RSM. pose proof (vw_n_ok _ WF) as ROK. pose proof (vw_n_liberr _ WF) as RLE.
    pose proof (vw_n_skip _ WF) as RSK. pose proof (vw_last_rc _ WF) as RLR.
    destruct ROOM as (RM1 & RM2 & RM3).
    pose proof SPR as ((_ & _ & _ & RUN4) & _).
    pose proof SINV as (SCTX & _). destruct (slots_ctx_snapA F s SCTX) as (EVH & _ & _).
    destruct (run4_snapA m (ac_s1 F) s RUN4) as (SL456 & _ & _). rewrite EVH in SL456.
    assert (TOP3 : ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top, page_round_up_Z, page_size. rewrite <- SP0.
      clear - TS ESP ES1 SPE16. Z.div_mod_to_equations. lia. }
    rewrite (WH.lregsA_aur F SPE).
    apply AZ.implMDA_prefix.
    eapply (W.AU_tr_VSNH RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F) (ac_lo F)
              c m FR fc x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31);
      [ exact VIM | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia | exact V | exact WFC
      | exact MEMI | exact STK | clear - ALS; unfold ARM_STACK_A in *; lia
      | left; clear - VF; unfold VSIZE; lia
      | clear - ES1; lia | clear - TS ESP ES1 SAB AB47; lia | exact SL456 | exact FP6
      | eapply ExecF.rng_sub'; [exact FP1| clear - TOP3 ALS ES1 AL ALO; unfold ARM_STACK_A in *; lia]
      | eapply ExecF.rng_sub'; [exact FP1| clear - TOP3 ALS ES1 AL ALO; unfold ARM_STACK_A in *; lia]
      | ].
    intros m2 cs MU2 WM2 MI2 SW2 ST2 CS8. apply ExecF.evtF_done.
    assert (ST2' : stk psegs m2 (ac_lo F) (ac_sp F)).
    { pose proof (SL.stk_rw_joinA m2 _ _ _ ST2 SW2) as J. cbn [cells_size csize] in J. rewrite CS8 in J.
      replace (ac_sp F - 16 + Z.of_nat (8 + 8)) with (ac_sp F) in J by lia. exact J. }
    assert (V2 : VAT psegs m2 (V_A F) c).
    { unfold VAT in V |- *. eapply rw_cells_munchD; [exact V| exact MU2|]. rewrite vcells_size. cbn [disjoint_from].
      clear - VF ALS. unfold VSIZE, ARM_STACK_A in *. split; [lia| exact I]. }
    assert (CL2 : MINV F RNG d st m2 /\ sprivA F SPE s sv m2 /\ PRES F SPE m m2).
    { eapply (frag_closeA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d st m m2 s sv c c LA LBL errv
                [(ac_sp F - 16, ac_sp F)] (ac_sp F - 16) SP MO SPR MU2 WM2 MI2 ST2');
        [ constructor; [right; cbn; clear; lia| constructor]
        | clear - ALS; unfold ARM_STACK_A in *; lia | clear; lia | exact V2 | exact REL | exact WF | reflexivity .. ]. }
    destruct CL2 as ((c2 & MC2) & SPR2 & PR2).
    (* the state line *)
    change (dtD_limits TGT) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz.
    lazymatch goal with |- IA.implMDA _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (dsl_vnote _ _ _ ?l) _ _) _ _ _ =>
      set (LINE := l) end.
    assert (LL : 1 <= zlength LINE <= 239) by (unfold LINE; apply snap_dg_lenA).
    eapply VF.implMDA_bindDV.
    { unfold WH.aur.
      eapply (VF.sp_vnoteA librep hp AI glob_shzA vnote_siteA_r2 F K SPE RNG d st m2 s sv c2
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.FMT_snap_digest LINE
                [PL.PA_lu (d_digest d); PL.PA_lu (d_steps d); PL.PA_lu (d_n_ok d); PL.PA_lu (d_n_liberr d);
                 PL.PA_lu (d_n_skip d); PL.PA_i (d_last_rc d); PL.PA_u (Z.of_N (count_live (d_h d)))]
                AddrAU.d___str__32 (ac_sp F - 16) [wz (SL.liveA_count 0 (mv_h c))]);
        [ exact SP | exact FP | exact MC2 | exact SPR2
        | clear - A32; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia
        | clear - A32; unfold zlength; cbn [Datatypes.length Z.of_nat]; lia
        | clear - A32; Z.div_mod_to_equations; lia
        | exact (SL.stk1_bytesA m2 _ _ _ SW2)
        | vm_compute; reflexivity
        | cbn [NS.args_staticA NS.arg_staticA app];
          rewrite R24, R12, R13, R14, R15, R17;
          split; [split; [clear - RDG; lia| rewrite MState.unsigned_lit by (clear - RDG; lia); reflexivity]|];
          split; [split; [clear - RST RBU RSM; lia| rewrite MState.unsigned_lit by (clear - RST RBU RSM; lia); reflexivity]|];
          split; [split; [clear - ROK RBU RSM; lia| rewrite MState.unsigned_lit by (clear - ROK RBU RSM; lia); reflexivity]|];
          split; [split; [clear - RLE RBU RSM; lia| rewrite MState.unsigned_lit by (clear - RLE RBU RSM; lia); reflexivity]|];
          split; [split; [clear - RSK RBU RSM; lia| rewrite MState.unsigned_lit by (clear - RSK RBU RSM; lia); reflexivity]|];
          split; [split; [clear - RLR; lia| rewrite MState.unsigned_lit by (clear - RLR; lia); reflexivity]|];
          split; [rewrite LV; split; [clear - LCR; lia| rewrite MState.unsigned_lit by (clear - LCR; lia); apply Z.mod_small; clear - LCR; lia]
                 | exact I]
        | unfold LINE; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.line_snap_digest
                                (d_digest d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_last_rc d)
                                (count_live (d_h d)));
          [ clear - RDG; lia | clear - RST RBU RSM; lia | clear - ROK RBU RSM; lia | clear - RLE RBU RSM; lia
          | clear - RSK RBU RSM; lia | clear - RLR; lia | rewrite LV; clear - LCR; lia ]
        | apply fpc_snap_dgV
        | exact LL
        | unfold LINE; repeat first [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DriverDFacts.bytes_ok_app| apply bytes_ok_s
                                    | apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_udecN| apply bytes_ok_hex16
                                    | apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
        | clear - RM2; lia
        | exact FRM ]. }
    intros [] d3 st3 RNG3 ms3 (LE3 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
                               & FR3 & fc3 & m3 & EMS & FRM3 & ED3 & MI3 & SPR3 & PR3).
    subst ms3. cbn [snd] in ED3, MI3. subst d3.
    replace (MState.ret_pc (Z_to_bv 64 W.AU_TR_VSNR)) with (Z_to_bv 64 W.AU_TR_VSNR)
      by (symmetry; apply MState.ret_pc_even; clear; unfold W.AU_TR_VSNR; lia).
    cbv beta.
    assert (FP3' : fpA F RNG3)
      by (eapply (AFpZoneA.fpA_fpk_minv AI librep hp glob_shzA); [exact AOK| exact MI3| exact LE3| exact FP]).
    assert (PRm3 : PRES F SPE m m3) by (eapply presFA_trans; [exact PR2| exact PR3]).
    assert (XA3 : XAo F (NS.vnote_dA false LINE d) m3)
      by (eapply (SL.XAobj_noteA librep hp AI glob_shzA exit_kitA EKP); [exact XA| exact PRm3| exact MI3| reflexivity ..]).
    assert (OB3 : d_out_bytes (NS.vnote_dA false LINE d) + 239 * Z.of_nat 16 < 2^63).
    { rewrite SL.vnote_out_bytesA. change (Z.of_nat 16) with 16. clear - RM2 LL. lia. }
    apply AZ.implMDA_prefix.
    apply (W.AU_tr_VSNR RNG3 _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F) m3 FR3 fc3
             (wz W.AU_TR_VSNR) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x20 x22 x25 t3 t4 t5 t6).
    apply ExecF.evtF_done.
    eapply VF.implMDA_bindDV.
    { unfold mrep. change (N.to_nat (DSL_HANDLES OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz)) with 16%nat.
      exact (snap_loop9 16 F K SPE sv m 0 [] RNG3 _ st3 s (wz W.AU_TR_VSNR) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x22 x25
               t3 t4 t5 t6 FR3 fc3 m3 SP FP3' ltac:(lia) ltac:(lia) ltac:(lia) FRM3 MI3 SPR3 SINV PRm3 XA3 OB3). }
    intros l d4 st4 RNG4 ms4 (LE4 & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y20 & y22 & y25
                              & y28 & y29 & y30 & y31 & FR4 & fc4 & m4 & EMS4 & FRM4 & MI4 & SPR4 & PR4 & XA4).
    subst ms4. cbv beta.
    apply AZ.implMDA_retD. apply ExecF.evtF_done.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact LE3| exact LE4]|].
    exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, (wz 16), (wz (V_A F + 576)), y20, y22, y25,
      y28, y29, y30, y31, FR4, fc4, m4, s.
    split; [rewrite (WH.lregsA_aur F SPE); reflexivity|]. split; [exact FRM4|]. split; [exact MI4|]. split; [exact SPR4|].
    split; [exact SINV|]. split; [exact PR4|]. split; [intros af H; exact H| reflexivity].
  Qed.
End FrV1HA.
