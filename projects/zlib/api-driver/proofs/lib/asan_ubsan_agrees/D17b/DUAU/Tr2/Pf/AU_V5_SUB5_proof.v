(*                          (                 ; api r2          ASAN+UBSAN, pin                     , lps         ): the
   PROOF of row AU_V5_SUB5 = AVStmts.V_check_stmtA 6 (the VM check "obj", entry AVStmts.A_V_OBJ = target_run+0x250c;
   statement                      AU_V5_SUB5_obj_stmt). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V5_SUB5_proof.
   close_SrfA is row-local, the same shape as AU_V1_HEAD_proof.close_SA (                      one home in A_okitA later).
   Route: the 11-15 ASan+UBSan Both text D17b/Both/DUA/Sp/A_fr_V2A.v C_objA / obj_tailA (     , replay 0) in the r2 AU form:
   - the machine walks: my D17b/DUAU/Tr2/Pf/AU_V5_SUB5_wO EDITION 2 (the kind line's a4 = kd; AVser_lib's obj_closeA /
     wz_modV,    );
   - the five operand reads: one call each of the placed sites dsl_u8_specA_r2 (x2) / dsl_u32_specA_r2 (x3), each closed
     by AVfr_lib.vpc_closeA (as              's AU_V2_SUB0_proof): rd_u8A / rd_u32A;
   - the lines: AVfr_lib v4's T_noteXA (T_noteA with s5 free: the AU obj arm keeps kind in s5 at every dsl_vnote call; the
     restore ld s5,368(s1) comes after) and T_shortA; the ways from each line's return address are way_* below;
   - the serializer helpers:              's D17b/DUAU/Tr2/Sp/AVser_lib (   ); the serializer's statements are the laid
     ArmStmtA ser_stmtA x4 / ser_refuse_stmtA / ser_none_stmtA (Section hypotheses, as the 11-15 Both C_objA);
   - S lies in target_run's REAL frame (s1 + 504, above sp): the closes across the walk's S writes (close_S0A, spriv_serA,
     close_S1A, s_cellsA) over              's AU A_okitA (munch_hybA, minvc_rfA, sprivA_rfA, sprivA_presVSA, S_cellsA_of,
     scr4_splitA;                   ) and ASpKitB.presFA_rf / ASpClose.frag_closeA.
   Section hypotheses: AVfr_lib's (LR_FRAME, LR_VM, LAWS, vnote_siteA_r2), the placed sites dsl_u8_specA_r2 / dsl_u32_specA_r2,
   the six serializer statements, LR_KINDS (ASpMach.arm_machA's lr_kindsA) and EKP (ASpFrags.ekit_presA). Nothing else.
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require ArmKitM2A.   (* FIRST: the ASan kit by its full name only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Pf Require A_Vchk_lib.   (* udecZ_lenU0 / hex16_lenV / sdecZ_lenV (image-free) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Strings.String Strings.Ascii.
Import (notations) Stdlib.Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpClose.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA DslPrimD DslRunD DslRunDFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslZlibDA DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA ArmStmtA ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AVStmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA AFpZoneA A_hsiteA A_hsiteS ASpMach ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 vnote_siteA_r2 AsanLawsA_r2 dsl_u8_specA_r2 dsl_u32_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_S06_VOP_wH AU_V5_SUB5_wO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require AVser_lib.
(*              's AU A_okitA (dc85750c), the real-frame kit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_okitA ASpKitB ASpKitW.
(* LAST: the shared VM-frame pieces, edition v4 (        ,                       v2 + sp_vnoteXA / T_noteXA, s5 free, +
   implMDA_bind_evalAU / implMDA_pure_bindAU), placed l0bm *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require AVfr_lib.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation MDA B := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj B).
Module U8 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.
Module U32 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.
Module PF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.
Module PLN := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.
Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.
Module IA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.
Module IK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.
Module KM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp.ArmKitM2A.
Module VC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Pf.A_Vchk_lib.
Module WO := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V5_SUB5_wO.
Module WH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_S06_VOP_wH.
Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AVfr_lib.
Module AS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AVser_lib.
Module ZA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.
Module HA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.
Module MA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.
Module SK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.
Module OK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_okitA.
Module KB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.
Module KW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitW.

(* ------------------------------------------------------------------ *)
(** ** image-free helpers *)
(* ------------------------------------------------------------------ *)
(** the model's u8 read, its D-state shape (by cases on its defining test; no conversion through nested reads) *)
Lemma u8f_shapeA : forall (d : DS) v d', KM.u8f d = (v, d') -> d' = sd_pc d (d_pc d').
Proof.
  intros d v d' E. unfold KM.u8f in E.
  destruct (d_fe d <=? d_pc d); injection E as Ev Ed; subst v d'.
  - symmetry. apply KM.sd_pc_eta.
  - destruct d. reflexivity.
Qed.

(** the obj line: its length and bytes (11-15 A_fr_V2A.v l.128-150) *)
Lemma obj_line_lenA : forall slot kind wn wh (nN : N) h (trb okb : bool),
  1 <= zlength (DslBytes.s "expect obj slot=" ++ udecZ slot ++ DslBytes.s " kind=" ++ udecZ kind
                ++ DslBytes.s " want=" ++ udecZ wn ++ DslBytes.s "/" ++ hex16 wh
                ++ DslBytes.s " got=" ++ udecN nN ++ DslBytes.s "/" ++ hex16 h
                ++ (if trb then DslBytes.s " trunc" else [])
                ++ DslBytes.s " " ++ (if okb then DslBytes.s "pass" else DslBytes.s "FAIL") ++ [10]) <= 239.
Proof.
  intros. pose proof (VC.udecZ_lenU0 slot); pose proof (VC.udecZ_lenU0 kind); pose proof (VC.udecZ_lenU0 wn);
  pose proof (VC.hex16_lenV wh); pose proof (VC.udecZ_lenU0 (Z.of_N nN)); pose proof (VC.hex16_lenV h). unfold udecN.
  destruct trb; destruct okb; unfold zlength; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add];
    repeat (rewrite length_app; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add]); lia.
Qed.
Lemma obj_line_bytesA : forall slot kind wn wh (nN : N) h (trb okb : bool),
  Forall (fun c => 0 <= c < 256) (DslBytes.s "expect obj slot=" ++ udecZ slot ++ DslBytes.s " kind=" ++ udecZ kind
                ++ DslBytes.s " want=" ++ udecZ wn ++ DslBytes.s "/" ++ hex16 wh
                ++ DslBytes.s " got=" ++ udecN nN ++ DslBytes.s "/" ++ hex16 h
                ++ (if trb then DslBytes.s " trunc" else [])
                ++ DslBytes.s " " ++ (if okb then DslBytes.s "pass" else DslBytes.s "FAIL") ++ [10]).
Proof.
  intros. destruct trb; destruct okb;
  repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_udecN| apply bytes_ok_hex16
               | apply bytes_ok_cons; [lia|]| apply bytes_ok_nil].
Qed.

Lemma fpc_objV : forall a b c e f g s1 s2,
  PL.fp_calls (Datatypes.length PF.FMT_expect_obj) PF.FMT_expect_obj
    [PL.PA_u a; PL.PA_u b; PL.PA_lu c; PL.PA_lu e; PL.PA_lu f; PL.PA_lu g; PL.PA_s s1; PL.PA_s s2] = [].
Proof. intros. vm_compute. reflexivity. Qed.
Lemma fpc_obj_rangeV : forall a,
  PL.fp_calls (Datatypes.length PF.FMT_expect_obj_range) PF.FMT_expect_obj_range [PL.PA_u a] = [].
Proof. intros a. vm_compute. reflexivity. Qed.
Lemma fpc_obj_deadV : forall a,
  PL.fp_calls (Datatypes.length PF.FMT_expect_obj_dead) PF.FMT_expect_obj_dead [PL.PA_u a] = [].
Proof. intros a. vm_compute. reflexivity. Qed.
Lemma fpc_obj_kindV : forall a b c,
  PL.fp_calls (Datatypes.length PF.FMT_expect_obj_kind) PF.FMT_expect_obj_kind [PL.PA_u a; PL.PA_u b; PL.PA_i c] = [].
Proof. intros a b c. vm_compute. reflexivity. Qed.
Lemma fpc_obj_unsuppV : forall a b,
  PL.fp_calls (Datatypes.length PF.FMT_expect_obj_unsupported) PF.FMT_expect_obj_unsupported [PL.PA_u a; PL.PA_u b] = [].
Proof. intros a b. vm_compute. reflexivity. Qed.

(** the static string arguments of the obj line on AU: the suffix slot holds .str.28 ("") / .str.27 (" trunc"), the
    pass / FAIL slot .str.7 / .str.8 (AU_V5_SUB5_wO.AU_tr_VOB3's stacked words) *)
Lemma sfx_staticAU : forall b : bool,
  NS.strs_hasA (bv_unsigned (Z_to_bv 64 (if (if b then 0 else 1) =? 0 then AddrAU.d___str__28 else AddrAU.d___str__27)))
    (if negb b then DslBytes.s " trunc" else []) = true.
Proof. intros [|]; vm_compute; reflexivity. Qed.
Lemma pf_staticAU : forall ok : bool,
  NS.strs_hasA (bv_unsigned (Z_to_bv 64 (if ok then AddrAU.d_dsl____str__7 else AddrAU.d_dsl____str__8)))
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail ok) = true.
Proof. intros [|]; vm_compute; reflexivity. Qed.

Section ProofAU.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MDA Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> MDA unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> MDA unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation TGT := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvA librep hp AI glob_shzA).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFA F SPE)).
  #[local] Abbreviation VPOST := (AVStmts.vpostA librep hp AI glob_shzA).
  #[local] Abbreviation KOK := (fun ok : bool => if ok then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret tt
                                                  else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_fail).
  (* AVfr_lib's Section hypotheses, word for word *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis vnote_siteA_r2 :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.vnote_siteA_r2.vnote_siteA_r2_stmt librep hp AI glob_shzA.
  (* the placed AU sites of the operand reads (          /          ), named as the sites say *)
  Hypothesis dsl_u8_specA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.dsl_u8_specA_r2_stmt.
  Hypothesis dsl_u32_specA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u32_specA_r2.dsl_u32_specA_r2_stmt.
  (* the serializer side: the laid AU ArmStmtA statements themselves (four ser_stmtA, the refusing one, the no-case one),
     a live slot's kind / payload agreement (ASpMach.arm_machA's lr_kindsA) and the exit cells' transport (ASpFrags.ekit_presA),
     as the 11-15 Both A_fr_V2A.v l.259-274 *)
  Hypothesis SER_DEF : ser_stmtA librep hp AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF (MA.ser_def_streamfA zser_def).
  Hypothesis SER_INF : ser_stmtA librep hp AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_INF (MA.ser_inf_streamfA zser_inf).
  Hypothesis SER_RAW : ser_stmtA librep hp AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW MA.ser_bytes_streamfA.
  Hypothesis SER_ZBUF : ser_stmtA librep hp AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF MA.ser_bytes_streamfA.
  Hypothesis SER_REF : ser_refuse_stmtA librep hp AI glob_shzA exit_kitA.
  Hypothesis SER_NONE : ser_none_stmtA librep hp AI glob_shzA.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF <-> exists z ds, h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds))
      /\ (h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_INF <-> exists z st, h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW <-> exists bs, h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_raw bs))
      /\ (h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF <-> exists bs, h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_zbuf bs)).
  Hypothesis EKP : ekit_presA AI glob_shzA exit_kitA.

  (* AVfr_lib's v2 laws, Let-bound under their 11-15 names (frag_closeA's arguments) *)
  Let GS_FRAME := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame AI glob_shzA LAWS.
  Let ACI_FILE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file AI glob_shzA LAWS.
  Let ACI_BUF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf AI glob_shzA LAWS.

  (* ------------------------------------------------------------------ *)
  (** ** S in target_run's REAL frame (s1 + 504, above sp): the closes across the walk's S writes, over              's AU
      A_okitA (munch_hybA, minvc_rfA, sprivA_rfA, sprivA_presVSA, S_cellsA_of, scr4_splitA;                   ) and
      ASpKitB.presFA_rf / ASpClose.frag_closeA *)
  (* ------------------------------------------------------------------ *)
  (** S's cells out of pscratchA's A_SCR4 bytes *)
  Lemma s_cellsA : forall F SPE sl sv m, sprivA F SPE sl sv m ->
    exists u0 u1 u2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 504)
                       [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 u0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 u1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 u2].
  Proof.
    intros F SPE sl sv m SPR. pose proof SPR as (_ & _ & _ & (_ & _ & _ & (j & J4) & _) & _).
    unfold A_SCR4 in J4. destruct (OK.scr4_splitA m _ j J4) as (J20 & _). exact (OK.S_cellsA_of m _ _ J20).
  Qed.

  (** a munch of S only: MemInvAo, sprivA and PRES kept (the shape of              's close_SA in its row proof) *)
  Lemma close_SrfA : forall F K SPE RNG (d : DS) st m m' sl sv c LA LBL errv (W : list (Z * Z)),
    spctx_okA F K SPE -> MemInvAo librep hp AI glob_shzA F RNG d st m c LA LBL errv -> sprivA F SPE sl sv m ->
    munch W m m' -> wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' -> OK.win_SA F W ->
    (exists S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (ac_s1 F + A_S_OFF)
                 [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 20 S]) ->
    MemInvAo librep hp AI glob_shzA F RNG d st m' c LA LBL errv /\ sprivA F SPE sl sv m' /\ PRES F SPE m m'.
  Proof.
    intros F K SPE RNG d st m m' sl sv c LA LBL errv W SP MO SPR MU WM MI' HW SS'.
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
    assert (HRF : KB.win_rf (ac_s1 F + 504) (ac_s1 F + 524) W)
      by (replace (ac_s1 F + 524) with (ac_s1 F + 504 + 20) by lia; exact HI).
    split; [| split].
    - eapply (OK.minvc_rfA librep hp AI glob_shzA LR_FRAME GS_FRAME F RNG d st m m' c LA LBL errv W (ac_s1 F + 504) (ac_s1 F + 524)
                MO AOK MU WM MI' HRF);
        unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *; lia.
    - eapply (OK.sprivA_rfA F SPE sl sv m m' W SPR MU WM HW SS' ES1);
        unfold HIGHMEM_LO, ARM_STACK_A in *; lia.
    - eapply (KB.presFA_rf AI F SPE m m' W (ac_s1 F + 504) (ac_s1 F + 524) RNG (psa_m st) (ac_lb F ++ LA ++ LBL) HP);
        [ apply incl_appl, incl_refl | exact MU | exact WM | exact HRF | lia | lia
        | unfold HIGHMEM_LO, ARM_STACK_A in *; lia | unfold ARM_STACK_A in *; lia | exact FKA ].
  Qed.

  (** S := (basis, 0, 0) before dsl_serialize (AU_tr_VOB2's munch, S only) *)
  Lemma close_S0A : forall F K SPE RNG d st m m' sl sv c,
    spctx_okA F K SPE -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d st m c -> sprivA F SPE sl sv m ->
    munch [(ac_s1 F + 504, ac_s1 F + 524)] m m' -> wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
    VAT psegs m' (V_A F) c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (ac_s1 F + 504)
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz 1469598103934665603); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz 0)] ->
    MemInvAc librep hp AI glob_shzA F RNG d st m' c /\ sprivA F SPE sl sv m' /\ PRES F SPE m m'.
  Proof.
    intros F K SPE RNG d st m m' sl sv c SP FP MC SPR MU WM MI' V' SC'.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    destruct (close_SrfA F K SPE RNG d st m m' sl sv c LA LBL errv _ SP MO SPR MU WM MI') as (MO' & SPR' & PR').
    - constructor; [cbn; unfold A_S_OFF; lia| constructor].
    - eexists. unfold A_S_OFF. apply KW.rw_cells_as_CB; [exact SC'| reflexivity].
    - split; [apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m' c)); exists LA, LBL, errv; exact MO'|].
      split; [exact SPR'| exact PR'].
  Qed.

  (** sprivA after dsl_serialize (ser_postA's presFA over V + S, S's cells and shadow) *)
  Lemma spriv_serA : forall F K SPE sl sv m m' (w0 w1 w2 : word),
    spctx_okA F K SPE -> sprivA F SPE sl sv m -> presFA AI F (winVSA F) m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (S_A F)
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 w2] ->
    shz0 psegs m' (S_A F) 20 -> shw psegs m' (S_A F) 20 -> sprivA F SPE sl sv m'.
  Proof.
    intros F K SPE sl sv m m' w0 w1 w2 SP SPR PR SC SZ SW'.
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F) by lia.
    unfold ARM_STACK_A in ALS.
    eapply (OK.sprivA_presVSA AI F SPE sl sv m m' _ SPR PR);
      [ eexists; apply KW.rw_cells_as_CB; [exact SC| reflexivity]
      | exact SZ | exact SW' | exact FK5 | cbn; lia
      | cbn; change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048; lia
      | exact ES1 | exact A32 | clear - TS ESP; lia | exact SPE16 | clear - SAB AB47; lia | clear - VF; lia | exact FR32
      | clear - VF ALS; lia ].
  Qed.

  (** h' to S.h and the two stacked words (AU_tr_VOB3's munch: S.h in the real frame, (sp - 16, sp) below sp): the S part
      first through a hybrid memory (munch_hybA), then frag_closeA (the Both obj_tailA CLOSE) *)
  Lemma close_S1A : forall F K SPE RNG d st m m' sl sv c (h n t w0 w1 : Z),
    spctx_okA F K SPE -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d st m c -> sprivA F SPE sl sv m ->
    munch [(ac_s1 F + 504, ac_s1 F + 512); (ac_sp F - 16, ac_sp F)] m m' -> wmono psegs m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (ac_s1 F + 504)
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz h); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz n); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz t)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (ac_sp F - 16)
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz w0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz w1)] ->
    stk psegs m' (ac_lo F) (ac_sp F - 16) ->
    MINV F RNG d st m' /\ sprivA F SPE sl sv m' /\ PRES F SPE m m'.
  Proof.
    intros F K SPE RNG d st m m' sl sv c h n t w0 w1 SP FP MC SPR MU WM MI' SC STW ST'.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (VF : V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF in *; lia).
    unfold ARM_STACK_A in ALS.
    destruct (OK.munch_hybA _ [(ac_sp F - 16, ac_sp F)] [(ac_s1 F + 504, ac_s1 F + 512)] m m' MU WM MEMI MI')
      as (mi & MUa & WMa & MIi & MUb & WMb & _).
    { intros x O1 O2. cbn [outside] in O1, O2 |- *. exact (conj (proj1 O2) (conj (proj1 O1) I)). }
    assert (SCi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mi (ac_s1 F + 504)
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz h); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz n);
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz t)]).
    { eapply rw_cells_munchD; [exact SC| exact (OK.munch_symA _ _ _ MUb)|].
      cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. clear - ES1. lia. }
    destruct (close_SrfA F K SPE RNG d st m mi sl sv c LA LBL errv _ SP MO SPR MUa WMa MIi) as (MOi & SPRi & PRi).
    { constructor; [cbn; unfold A_S_OFF; lia| constructor]. }
    { eexists. unfold A_S_OFF. apply KW.rw_cells_as_CB; [exact SCi| reflexivity]. }
    assert (V' : VAT psegs m' (V_A F) c).
    { unfold VAT in *. eapply rw_cells_munchD; [exact V| exact MU|]. rewrite vcells_size. cbn [disjoint_from].
      clear - VF ALS ES1. unfold VSIZE in *. lia. }
    assert (ST'' : stk psegs m' (ac_lo F) (ac_sp F)).
    { pose proof (AS.stk_rw_joinA m' _ _ _ ST' STW) as J.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in J.
      replace (ac_sp F - 16 + 16) with (ac_sp F) in J by lia. exact J. }
    assert (CL : MINV F RNG d st m' /\ sprivA F SPE sl sv m' /\ PRES F SPE mi m').
    { eapply (frag_closeA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d st mi m' sl sv c c
                LA LBL errv _ (ac_sp F - 16) SP MOi SPRi MUb WMb MI' ST'');
        [ constructor; [right; cbn; lia| constructor] | clear - ALS; lia | lia | exact V' | exact REL | exact WF | reflexivity.. ]. }
    destruct CL as (MIo & SPRo & PRo).
    split; [exact MIo|]. split; [exact SPRo|]. eapply presFA_trans; [exact PRi| exact PRo].
  Qed.
  Local Notation vrd_factsAU := (AF.vrd_factsA librep hp AI glob_shzA).
  Local Notation vpc_closeAU := (AF.vpc_closeA librep hp AI glob_shzA LR_FRAME LR_VM LAWS).
  Local Notation T_failAU := (AF.T_failA librep hp AI glob_shzA LR_FRAME LR_VM LAWS).
  Local Notation vpost_earlierAU := (AF.vpost_earlierA librep hp AI glob_shzA).
  Local Notation T_noteXAU := (AF.T_noteXA librep hp AI glob_shzA LR_FRAME LR_VM LAWS vnote_siteA_r2).

  (* ------------------------------------------------------------------ *)
  (** ** the operand reads: one site call each, closed by AVfr_lib.vpc_closeA (window 16 for dsl_u8, 48 for dsl_u32) *)
  (* ------------------------------------------------------------------ *)
  Lemma rd_u8A : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (sl : trslotsA) (sv : svregs) (v : Z) (d' : DS) (Q : machine_state -> Prop) (ra : word)
      (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivA F SPE sl sv m -> 0 < zlength (d_prog d) ->
    KM.u8f d = (v, d') ->
    (forall (m' : mem) (y1 y11 y12 y13 y14 y15 : word),
       MINV F RNG d' st m' -> sprivA F SPE sl sv m' -> PRES F SPE m m' -> 0 <= v < 256 ->
       d' = sd_pc d (d_pc d') -> d_pc d <= d_pc d' <= d_fe d ->
       ExecF.evtF psegs RNG Q (MS (mkR y1 (wz (ac_sp F)) x3 x4 x5 x6 x7 x8 x9 (wz v) y11 y12 y13 y14 y15 x16 x17 x18 x19 x20
                                     x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc ra) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (mkR ra (wz (ac_sp F)) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                                  x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m sl sv v d' Q ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
      x26 x27 x28 x29 x30 x31 FR fc SP FP MI SPR PLP E KC.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d st m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c)); exists LA, LBL, errv; exact MO).
    pose proof (vrd_factsAU F K SPE RNG d st m c SP FP MC PLP)
      as (_ & PRE & PB & SHB0 & SZV & SZP & RVA & RPA & _ & PL0 & PLO & RPG & RPS & _).
    pose proof (vw_cur _ WF) as CUR.
    pose proof (HA.u8_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (V1 & R1 & _ & _).
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d) with (KM.u8f d) in V1, R1.
    rewrite E in V1, R1. cbn [fst snd] in V1, R1.
    assert (EPC : U8.u8_pc c = d_pc d') by (pose proof R1 as (_ & _ & EP & _); exact EP).
    assert (MPC : mv_pc c <= mv_frame_end c) by (rewrite E3, E5; clear - CUR; lia).
    pose proof (U8.u8_pc_mono c MPC) as PCM. rewrite EPC, E3, E5 in PCM.
    pose proof (u8f_shapeA d v d' E) as ESH.
    eapply ExecF.evtF_cut.
    { apply (dsl_u8_specA_r2 RNG (ac_sp F) (V_A F) c (to_bytes (d_prog d)) (ac_lo F) m FR fc ra
               x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
        [ exact V | exact PB | exact MEMI | exact PRE | exact STK
        | clear - ALS; unfold ARM_STACK_A in *; lia
        | clear - ALO; lia
        | right; clear - VF ALS; unfold VSIZE, ARM_STACK_A in *; lia
        | exact PLO | exact PL0 | exact SHB0 | exact SZV | exact SZP | exact RVA | exact RPA | exact VIM
        | eapply ExecF.rng_sub'; [exact FP1| clear - TOP; lia]
        | exact FP3 | exact FP6 | exact FP7 | exact RPG | exact RPS ]. }
    intros ms2 (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & SHB2 & SZV2 & SZP2).
    rewrite EPC in V2.
    assert (CL : MINV F RNG (sd_pc d (d_pc d')) st m2 /\ sprivA F SPE sl sv m2 /\ PRES F SPE m m2).
    { eapply (vpc_closeAU F K SPE RNG d st m m2 sl sv c LA LBL errv (d_pc d') 16 SP MO SPR);
        [ exact PCM | lia | exact V2 | exact MU2 | exact WM2 | exact MI2 | exact ST2 ]. }
    rewrite <- ESH in CL. destruct CL as (MI' & SPR' & PR').
    rewrite <- V1.
    apply KC; [exact MI' | exact SPR' | exact PR' | rewrite V1; apply U8.u8_val_range | exact ESH | exact PCM].
  Qed.

  Lemma rd_u32A : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (sl : trslotsA) (sv : svregs) (v : Z) (d' : DS) (Q : machine_state -> Prop) (ra : word)
      (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivA F SPE sl sv m -> 0 < zlength (d_prog d) ->
    KM.u32f d = (v, d') ->
    (forall (m' : mem) (y1 y11 y12 y13 y14 y15 y16 y17 : word),
       MINV F RNG d' st m' -> sprivA F SPE sl sv m' -> PRES F SPE m m' -> 0 <= v < 2^32 ->
       d' = sd_pc d (d_pc d') -> d_pc d <= d_pc d' <= d_fe d ->
       ExecF.evtF psegs RNG Q (MS (mkR y1 (wz (ac_sp F)) x3 x4 x5 x6 x7 x8 x9 (wz v) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20
                                     x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc ra) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (mkR ra (wz (ac_sp F)) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                                  x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAU.f_dsl_u32) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m sl sv v d' Q ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
      x26 x27 x28 x29 x30 x31 FR fc SP FP MI SPR PLP E KC.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d st m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c)); exists LA, LBL, errv; exact MO).
    pose proof (vrd_factsAU F K SPE RNG d st m c SP FP MC PLP)
      as (_ & PRE & PB & SHB0 & SZV & SZP & RVA & RPA & _ & PL0 & PLO & RPG & RPS & _).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
    pose proof (KM.u32_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (V1 & R1 & _ & _ & _ & B1).
    pose proof (KM.u32f_range d FB ltac:(clear - CUR; lia)) as (_ & PCR & ES).
    rewrite E in V1, R1, B1, PCR, ES. cbn [fst snd] in V1, R1, B1, PCR, ES.
    assert (EPC : U32.u32_pc c (to_bytes (d_prog d)) = d_pc d') by (pose proof R1 as (_ & _ & EP & _); exact EP).
    eapply ExecF.evtF_cut.
    { apply (dsl_u32_specA_r2 RNG (ac_sp F) (V_A F) c (to_bytes (d_prog d)) (ac_lo F) m FR fc ra
               x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
        [ exact V | exact PB | exact MEMI | exact PRE | exact STK
        | clear - ALS; unfold ARM_STACK_A in *; lia
        | clear - ALO; lia
        | right; clear - VF ALS; unfold VSIZE, ARM_STACK_A in *; lia
        | exact PLO | exact PL0 | exact SHB0 | exact SZV | exact SZP | exact RVA | exact RPA | exact VIM
        | eapply ExecF.rng_sub'; [exact FP1| clear - TOP; lia]
        | exact FP3 | exact FP6 | exact FP7 | exact RPG | exact RPS ]. }
    intros ms2 (y1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & SHB2 & SZV2 & SZP2).
    rewrite EPC in V2.
    assert (CL : MINV F RNG (sd_pc d (d_pc d')) st m2 /\ sprivA F SPE sl sv m2 /\ PRES F SPE m m2).
    { eapply (vpc_closeAU F K SPE RNG d st m m2 sl sv c LA LBL errv (d_pc d') 48 SP MO SPR);
        [ exact PCR | lia | exact V2 | exact MU2 | exact WM2 | exact MI2 | exact ST2 ]. }
    rewrite <- ES in CL. destruct CL as (MI' & SPR' & PR').
    rewrite <- V1.
    apply KC; [exact MI' | exact SPR' | exact PR' | exact B1 | exact ES | exact PCR].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** the frame facts the obj walks take *)
  (* ------------------------------------------------------------------ *)
  (** the five spine slots the obj arm reads (slots_ctxA's 29th, 32nd, 39th, 40th, 41st conjuncts) *)
  Lemma slots_ctx_objA : forall F s, slots_ctxA F s ->
    ta_dlen223 s = ac_fr F + 160 /\ ta_shoff s = SHB /\ ta_vh s = V_A F + 192 /\ ta_fnvp s = A_FNV_PRIME
    /\ ta_fnvb s = A_FNV_BASIS.
  Proof. intros F s H. unfold slots_ctxA in H. cbv zeta in H. decompose [and] H. repeat split; assumption. Qed.

  (** their cells, out of the fourth slot run (s1 + 368: dlen223, line, fmt3, shoff, ..., vh, fnvp, fnvb) *)
  Lemma slots_objA : forall F SPE s sv m, sprivA F SPE s sv m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 368) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (ta_dlen223 s))]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 392) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (ta_shoff s))]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 456) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (ta_vh s))]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 464) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (ta_fnvp s))]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 472) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (ta_fnvb s))].
  Proof.
    intros F SPE s sv m SPR. pose proof SPR as ((_ & _ & _ & R4) & _).
    unfold A_SLOT_RUN4 in R4.
    pose proof (AS.rw_cells_takeV m _ _ 1 R4) as W0. cbn [wcells slotsA_run4 map firstn] in W0.
    pose proof (AS.rw_cells_takeV m _ _ 1 (AS.rw_cells_skipV m _ _ 3 R4)) as W3.
    cbn [wcells slotsA_run4 map firstn skipn] in W3.
    lazymatch type of W3 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?a _ =>
      replace a with (ac_s1 F + 392) in W3 by (cbn; lia) end.
    pose proof (AS.rw_cells_takeV m _ _ 1 (AS.rw_cells_skipV m _ _ 11 R4)) as W11.
    cbn [wcells slotsA_run4 map firstn skipn] in W11.
    lazymatch type of W11 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?a _ =>
      replace a with (ac_s1 F + 456) in W11 by (cbn; lia) end.
    pose proof (AS.rw_cells_takeV m _ _ 1 (AS.rw_cells_skipV m _ _ 12 R4)) as W12.
    cbn [wcells slotsA_run4 map firstn skipn] in W12.
    lazymatch type of W12 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?a _ =>
      replace a with (ac_s1 F + 464) in W12 by (cbn; lia) end.
    pose proof (AS.rw_cells_takeV m _ _ 1 (AS.rw_cells_skipV m _ _ 13 R4)) as W13.
    cbn [wcells slotsA_run4 map firstn skipn] in W13.
    lazymatch type of W13 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?a _ =>
      replace a with (ac_s1 F + 472) in W13 by (cbn; lia) end.
    exact (conj W0 (conj W3 (conj W11 (conj W12 W13)))).
  Qed.

  (** target_run's real frame as the obj walks need it: s1 = sp, the 536 bytes of slots + scratch in the footprint and
      the application range, V below them, sp - 16 in the footprint *)
  Lemma frame_factsA : forall F K SPE RNG, spctx_okA F K SPE -> fpA F RNG ->
    ac_s1 F = ac_sp F /\ 0 <= ac_s1 F /\ ac_s1 F + 536 <= 2^47 /\ AddrAU.img_hi <= ac_s1 F /\ amem_rng (ac_s1 F) 536
    /\ V_A F + VSIZE <= ac_s1 F /\ ac_lo F + 4096 <= ac_sp F
    /\ ExecF.rng RNG (ac_s1 F) 536 /\ ExecF.rng RNG (ac_sp F - 16) 16.
  Proof.
    intros F K SPE RNG SP FP.
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    pose proof FP as (FP1 & _).
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & TS32).
    assert (VF : V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF in *; lia).
    assert (TOP3 : ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0.
      clear - TS ESP ES1 SPE16. Z.div_mod_to_equations. lia. }
    unfold ARM_STACK_A in ALS.
    split; [exact ES1|]. split; [clear - ES1 ALO ALS AL; lia|]. split; [clear - TS ESP ES1 SAB AB47; lia|].
    split; [clear - ALO ALS AL ES1; unfold HIGHMEM_LO in *; lia|].
    split; [clear - ALO ALS AL ES1 SAB AB47 TS ESP; unfold amem_rng, HIGHMEM_LO in *; lia|].
    split; [clear - VF ALS ES1; unfold VSIZE in *; lia|].
    split; [clear - ALS; lia|].
    split; [eapply ExecF.rng_sub'; [exact FP1| clear - TOP3 ALS ES1 AL ALO; lia]|].
    eapply ExecF.rng_sub'; [exact FP1| clear - TOP ALS AL ALO; lia].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** the ways from a line's return address to the join / the fail tail (T_noteXA's WAY) *)
  (* ------------------------------------------------------------------ *)
  (** + 0x3670: the restore ld s5,368(s1) ; j the fail tail *)
  Lemma way_vobxA : forall F K SPE (RNG : footprint) (sl : trslotsA) (sv : svregs) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (Q : machine_state -> Prop)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31 : word),
    spctx_okA F K SPE -> fpA F RNG -> sprivA F SPE sl sv m -> slots_invA F K sl ->
    (forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31 : word),
       Q (MS (lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31)
             FR (wz AVStmts.A_V_TFAIL) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (WO.aurx (ac_sp F) (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (V_A F)
                                  x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31)
                              FR (wz WO.AU_TR_VOBX) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG sl sv m FR fc Q x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31
      SP FP SPR SINV HQ.
    pose proof (frame_factsA F K SPE RNG SP FP) as (ES1 & S1L & S1B & _ & _ & _ & _ & RS1 & _).
    pose proof (slots_objA F SPE sl sv m SPR) as (S368 & _).
    pose proof SINV as (SCTX & _). pose proof (slots_ctx_objA F sl SCTX) as (E368 & _). rewrite E368 in S368.
    apply (WO.AU_tr_VOBX RNG Q (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F) m FR fc
             x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31 S1L S1B S368 RS1).
    apply ExecF.evtF_done.
    exact (HQ x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31).
  Qed.

  (** a FAIL line's return: + 0x3670 itself (range, dead), or + 0x307c (unsupported) / + 0x3690 (kind): j + 0x3670 *)
  Lemma way_failXA : forall F K SPE (RNG : footprint) (sl : trslotsA) (sv : svregs) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (Q : machine_state -> Prop) (rt : Z)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31 : word),
    spctx_okA F K SPE -> fpA F RNG -> sprivA F SPE sl sv m -> slots_invA F K sl ->
    (rt = WO.AU_TR_VOBX \/ rt = WO.AU_TR_VOBU \/ rt = WO.AU_TR_VOBJ) ->
    (forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31 : word),
       Q (MS (lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31)
             FR (wz AVStmts.A_V_TFAIL) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (WO.aurx (ac_sp F) (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (V_A F)
                                  x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31)
                              FR (wz rt) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG sl sv m FR fc Q rt x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31
      SP FP SPR SINV ER HQ.
    destruct ER as [-> | ER].
    - exact (way_vobxA F K SPE RNG sl sv m FR fc Q x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29
               x30 x31 SP FP SPR SINV HQ).
    - apply (WO.AU_tr_VOBj RNG Q (ac_sp F) (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (V_A F) rt m FR fc
               x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31 ER).
      exact (way_vobxA F K SPE RNG sl sv m FR fc Q x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29
               x30 x31 SP FP SPR SINV HQ).
  Qed.

  (** + 0x3738 (the obj line, want_n differs): add sp,16 ; j + 0x3670 *)
  Lemma way_objFA : forall F K SPE (RNG : footprint) (sl : trslotsA) (sv : svregs) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (Q : machine_state -> Prop)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31 : word),
    spctx_okA F K SPE -> fpA F RNG -> sprivA F SPE sl sv m -> slots_invA F K sl ->
    (forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31 : word),
       Q (MS (lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31)
             FR (wz AVStmts.A_V_TFAIL) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (WO.aurx (ac_sp F - 16) (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (V_A F)
                                  x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31)
                              FR (wz WO.AU_TR_VOBF) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG sl sv m FR fc Q x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31
      SP FP SPR SINV HQ.
    apply (WO.AU_tr_VOBf RNG Q (ac_sp F) (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (V_A F) m FR fc
             x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31).
    exact (way_vobxA F K SPE RNG sl sv m FR fc Q x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29
             x30 x31 SP FP SPR SINV HQ).
  Qed.

  (** + 0x377c (the obj line, want_n agrees): add sp,16 ; the restore ; beq s6 (h'), s3 (want_h) -> the join, else the
      fail tail; the line's ok is (want_h =? h') *)
  Lemma way_objEA : forall F K SPE (RNG : footprint) (sl : trslotsA) (sv : svregs) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (Q : machine_state -> Prop) (want hh : Z)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x25 x28 x29 x30 x31 : word),
    spctx_okA F K SPE -> fpA F RNG -> sprivA F SPE sl sv m -> slots_invA F K sl ->
    0 <= want < 2^64 -> 0 <= hh < 2^64 ->
    (forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31 : word),
       Q (MS (lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31)
             FR (wz (if want =? hh then A_TR_JOIN else AVStmts.A_V_TFAIL)) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (WO.aurx (ac_sp F - 16) (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (V_A F)
                                  x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz want) x20 x21 (wz hh) x25 x28 x29 x30 x31)
                              FR (wz WO.AU_TR_VOBE) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG sl sv m FR fc Q want hh x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x25 x28 x29 x30 x31
      SP FP SPR SINV WR HR HQ.
    pose proof (frame_factsA F K SPE RNG SP FP) as (ES1 & S1L & S1B & _ & _ & _ & _ & RS1 & _).
    pose proof (slots_objA F SPE sl sv m SPR) as (S368 & _).
    pose proof SINV as (SCTX & _). pose proof (slots_ctx_objA F sl SCTX) as (E368 & _). rewrite E368 in S368.
    apply (WO.AU_tr_VOBe RNG Q (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F) want hh m FR fc
             x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x25 x28 x29 x30 x31 WR HR S1L S1B S368 RS1).
    apply ExecF.evtF_done.
    rewrite (Z.eqb_sym hh want). specialize (HQ x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz want) x20 (wz hh) x25
                                               x28 x29 x30 x31).
    destruct (want =? hh); exact HQ.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** the lines, over AVfr_lib.T_noteXA (s5 = kind) and the ways above *)
  (* ------------------------------------------------------------------ *)
  (** a FAIL line at target_run's sp (range, dead: ra + 0x3670; unsupported: + 0x307c; kind: + 0x3690) *)
  Lemma note_failXA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (sl : trslotsA) (sv : svregs) (c : vmc) (fmt line : list Z) (args : list PL.parg) (A rt : Z)
      (x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d st m c -> sprivA F SPE sl sv m ->
    slots_invA F K sl -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    (rt = WO.AU_TR_VOBX \/ rt = WO.AU_TR_VOBU \/ rt = WO.AU_TR_VOBJ) ->
    NS.fmt_staticA A fmt = true -> NS.args_staticA [x12; x13; x14; x15; x16; x17] args ->
    PLN.renders fmt args line -> PL.fp_calls (length fmt) fmt args = [] ->
    1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
    d_out_bytes d + 239 < 2^63 -> d_n_fail d + 1 < 2^63 ->
    IA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote psa_so set_so_psa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz line)
            (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret false))
         KOK d) st
      (VPOST F K SPE RNG sl sv m)
      (MS (WO.aurx (ac_sp F) (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (V_A F) (wz rt) x5 x6 x7 (wz (V_A F)) (wz A)
               x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31)
          FR (wz AddrAU.f_dsl_vnote) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m sl sv c fmt line args A rt x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30
      x31 FR fc SP FP MC SPR SINV FRM ER FMTS ARGS REN FPC LL BY OBR NF.
    pose proof SP as (AOK & _). pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    unfold WO.aurx.
    eapply (T_noteXAU F K SPE RNG d st m sl sv c fmt line args A (ac_sp F) rt [] false
              x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31 FR fc);
      [ exact SP | exact FP | exact MC | exact SPR | exact SINV | exact FRM
      | clear - A32; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia
      | clear - A32; unfold zlength; cbn [length]; lia
      | clear - A32; Z.div_mod_to_equations; lia
      | cbn [u64s]; split; [clear - ALS ALO; pose proof (@ATOP_lo rc); unfold ARM_STACK_A in *; lia|];
        split; [cbn [length Z.of_nat]; clear - AAB AB47; lia|]; intros i Hi; cbn in Hi; clear - Hi; lia
      | exact FMTS | rewrite app_nil_r; exact ARGS | exact REN | exact FPC | exact LL | exact BY | exact OBR | exact NF
      | clear - ER; destruct ER as [-> | [-> | ->]]; apply ret_pc_even;
        unfold WO.AU_TR_VOBX, WO.AU_TR_VOBU, WO.AU_TR_VOBJ; cbn; lia
      | ].
    intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
    exact (way_failXA F K SPE RNG' sl sv m' FR' fc' Q' rt (wz rt) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x25
             t3 t4 t5 t6 SP FP' SPR' SINV ER HQ).
  Qed.

  (** the obj line at sp - 16 (two stacked words), want_n agrees: ra + 0x377c, ok = (want_h =? h') *)
  Lemma note_objEA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (sl : trslotsA) (sv : svregs) (c : vmc) (fmt line : list Z) (args : list PL.parg) (A want hh w0 w1 : Z)
      (x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x20 x21 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d st m c -> sprivA F SPE sl sv m ->
    slots_invA F K sl -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> 0 <= want < 2^64 -> 0 <= hh < 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_sp F - 16)
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz w0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz w1)] ->
    NS.fmt_staticA A fmt = true -> NS.args_staticA ([x12; x13; x14; x15; x16; x17] ++ [wz w0; wz w1]) args ->
    PLN.renders fmt args line -> PL.fp_calls (length fmt) fmt args = [] ->
    1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
    d_out_bytes d + 239 < 2^63 -> d_n_fail d + 1 < 2^63 ->
    IA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote psa_so set_so_psa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz line)
            (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (want =? hh)))
         KOK d) st
      (VPOST F K SPE RNG sl sv m)
      (MS (WO.aurx (ac_sp F - 16) (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (V_A F) (wz WO.AU_TR_VOBE) x5 x6 x7
               (wz (V_A F)) (wz A) x12 x13 x14 x15 x16 x17 x18 (wz want) x20 x21 (wz hh) x25 x28 x29 x30 x31)
          FR (wz AddrAU.f_dsl_vnote) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m sl sv c fmt line args A want hh w0 w1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x20 x21 x25 x28 x29
      x30 x31 FR fc SP FP MC SPR SINV FRM WR HR STW FMTS ARGS REN FPC LL BY OBR NF.
    pose proof SP as (AOK & _). pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    unfold WO.aurx.
    eapply (T_noteXAU F K SPE RNG d st m sl sv c fmt line args A (ac_sp F - 16) WO.AU_TR_VOBE [wz w0; wz w1] (want =? hh)
              x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 (wz want) x20 x21 (wz hh) x25 x28 x29 x30 x31 FR fc);
      [ exact SP | exact FP | exact MC | exact SPR | exact SINV | exact FRM
      | clear - A32; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia
      | clear - A32; unfold zlength; cbn [length Z.of_nat]; lia
      | clear - A32; Z.div_mod_to_equations; lia
      | apply AS.stk2_bytesA; exact STW
      | exact FMTS | exact ARGS | exact REN | exact FPC | exact LL | exact BY | exact OBR | exact NF
      | apply ret_pc_even; clear; unfold WO.AU_TR_VOBE; cbn; lia
      | ].
    intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
    exact (way_objEA F K SPE RNG' sl sv m' FR' fc' Q' want hh (wz WO.AU_TR_VOBE) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x20 x21
             x25 t3 t4 t5 t6 SP FP' SPR' SINV WR HR HQ).
  Qed.

  (** the obj line at sp - 16, want_n differs: ra + 0x3738, FAIL *)
  Lemma note_objFA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (sl : trslotsA) (sv : svregs) (c : vmc) (fmt line : list Z) (args : list PL.parg) (A w0 w1 : Z)
      (x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d st m c -> sprivA F SPE sl sv m ->
    slots_invA F K sl -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_sp F - 16)
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz w0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz w1)] ->
    NS.fmt_staticA A fmt = true -> NS.args_staticA ([x12; x13; x14; x15; x16; x17] ++ [wz w0; wz w1]) args ->
    PLN.renders fmt args line -> PL.fp_calls (length fmt) fmt args = [] ->
    1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
    d_out_bytes d + 239 < 2^63 -> d_n_fail d + 1 < 2^63 ->
    IA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote psa_so set_so_psa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz line)
            (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret false))
         KOK d) st
      (VPOST F K SPE RNG sl sv m)
      (MS (WO.aurx (ac_sp F - 16) (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (V_A F) (wz WO.AU_TR_VOBF) x5 x6 x7
               (wz (V_A F)) (wz A) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31)
          FR (wz AddrAU.f_dsl_vnote) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m sl sv c fmt line args A w0 w1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29
      x30 x31 FR fc SP FP MC SPR SINV FRM STW FMTS ARGS REN FPC LL BY OBR NF.
    pose proof SP as (AOK & _). pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    unfold WO.aurx.
    eapply (T_noteXAU F K SPE RNG d st m sl sv c fmt line args A (ac_sp F - 16) WO.AU_TR_VOBF [wz w0; wz w1] false
              x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31 FR fc);
      [ exact SP | exact FP | exact MC | exact SPR | exact SINV | exact FRM
      | clear - A32; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia
      | clear - A32; unfold zlength; cbn [length Z.of_nat]; lia
      | clear - A32; Z.div_mod_to_equations; lia
      | apply AS.stk2_bytesA; exact STW
      | exact FMTS | exact ARGS | exact REN | exact FPC | exact LL | exact BY | exact OBR | exact NF
      | apply ret_pc_even; clear; unfold WO.AU_TR_VOBF; cbn; lia
      | ].
    intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
    exact (way_objFA F K SPE RNG' sl sv m' FR' fc' Q' (wz WO.AU_TR_VOBF) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22
             x25 t3 t4 t5 t6 SP FP' SPR' SINV HQ).
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** obj_tailAU: back from a stream-returning dsl_serialize (+ 0x3060, a0 = 0, S = the stream closed): want_h, S.h's
      close stored, the stacked line, the compare (11-15 Both A_fr_V2A.v obj_tailA, the AU walk AU_tr_VOB3) *)
  (* ------------------------------------------------------------------ *)
  Lemma obj_tailAU : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m0 m9 : mem)
      (sl : trslotsA) (sv : svregs) (stream : list Z) (slot kind lo hi wn : Z)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m9 -> sprivA F SPE sl sv m9 -> slots_invA F K sl ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> PRES F SPE m0 m9 -> S_cellsNA m9 F stream ->
    0 <= slot < 16 -> 0 <= kind < 256 -> 0 <= lo < 2^32 -> 0 <= hi < 2^32 -> 0 <= wn < 2^32 ->
    d_out_bytes d + 239 < 2^63 -> d_n_fail d + 1 < 2^63 ->
    let want := lo + 4294967296 * hi in
    let sr := ser_close OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz stream in
    let ok := ((Z.to_N wn =? sr_n sr)%N && (want =? sr_h sr))%bool in
    IA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote psa_so set_so_psa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz
               (DslBytes.s "expect obj slot="%string ++ udecZ slot ++ DslBytes.s " kind="%string ++ udecZ kind
                ++ DslBytes.s " want="%string ++ udecZ wn ++ DslBytes.s "/"%string ++ hex16 want
                ++ DslBytes.s " got="%string ++ udecN (sr_n sr) ++ DslBytes.s "/"%string ++ hex16 (sr_h sr)
                ++ (if sr_trunc sr then DslBytes.s " trunc"%string else [])
                ++ DslBytes.s " "%string ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail ok ++ [10]))
            (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret ok))
         KOK d) st
      (VPOST F K SPE RNG sl sv m0)
      (MS (WO.aurx (ac_sp F) (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (V_A F) x1 x5 x6 x7 (wz 0) x11 x12 x13 x14 x15 x16
               x17 (wz slot) (wz lo) (wz 16) (wz kind) (wz hi) (wz wn) x28 x29 x30 x31)
          FR (wz WO.AU_TR_VOBS) fc None m9 (seg_rom psegs)).
  Proof.
    intros until fc. intros SP FP MI SPR SINV FRM PR09 SC9 SR KR WLR WHR WNR OBR NFR. cbv zeta.
    pose proof SPR as SPR9.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC9 : MemInvAc librep hp AI glob_shzA F RNG d st m9 c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m9 c)); exists LA, LBL, errv; exact MO).
    pose proof (frame_factsA F K SPE RNG SP FP) as (ES1' & S1L & S1B & _ & _ & _ & LO4 & RS1 & RSP).
    pose proof (slots_objA F SPE sl sv m9 SPR9) as (_ & _ & _ & S464 & _).
    pose proof SINV as (SCTX & _). pose proof (slots_ctx_objA F sl SCTX) as (_ & _ & _ & EFP & _).
    rewrite EFP in S464. unfold A_FNV_PRIME in S464.
    assert (WR : 0 <= lo + 4294967296 * hi < 2^64) by (clear - WLR WHR; lia).
    set (want := lo + 4294967296 * hi) in *.
    pose proof (AS.ser_close_eqA stream) as (En & Eh & Etr). pose proof (AS.ser_acc_lengthA stream) as [AL1 AL2].
    rewrite En, Eh, Etr.
    unfold S_cellsNA in SC9. cbv zeta in SC9.
    change (if zlength stream <=? 4194304 then 0 else 1) with (AS.ser_trA stream) in SC9. unfold S_A, A_S_OFF in SC9.
    pose proof (AS.fnv64_rangeA (@firstn Z (Z.to_nat 4194304) stream)) as HR.
    set (acc := @firstn Z (Z.to_nat 4194304) stream) in *. clearbody acc.
    assert (TB : AS.ser_trA stream = (if zlength stream <=? 4194304 then 0 else 1)) by reflexivity.
    set (bt := zlength stream <=? 4194304) in *. set (tr := AS.ser_trA stream) in *. clearbody tr bt.
    assert (TR : tr = 0 \/ tr = 1) by (rewrite TB; destruct bt; lia).
    assert (NL : Z.of_N (lengthN acc) = zlength acc) by (rewrite lengthN_length; unfold zlength; lia).
    assert (ACR : 0 <= zlength acc) by (unfold zlength; lia).
    set (hh := AS.obj_closeA (fnv64 acc) tr).
    assert (HHR : 0 <= hh < 2^64) by (unfold hh, AS.obj_closeA; apply Z.mod_pos_bound; clear; lia).
    apply ZA.implMDA_prefix.
    pose proof (fun Q =>
      WO.AU_tr_VOB3 RNG Q (ac_sp F) (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (V_A F) (ac_lo F)
        slot kind wn lo hi (fnv64 acc) (zlength acc) tr 0 m9 FR fc
        x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31
        ltac:(clear - SR; lia) ltac:(clear - KR; lia) ltac:(clear - WNR; lia) ltac:(clear - WLR; lia) ltac:(clear - WHR; lia)
        HR ltac:(clear - AL1 ACR; lia) TR ltac:(clear; lia) S1L S1B S464 SC9 STK
        ltac:(clear - LO4; lia) ltac:(clear - ES1'; lia) MEMI RS1 RSP) as WALK.
    cbv zeta in WALK.
    change (lo + 4294967296 * hi) with want in WALK.
    fold hh in WALK.
    apply WALK.
    - intros NZ. exfalso. apply NZ. reflexivity.
    - (* n = want_n: the line, pass / FAIL by S.h *)
      intros m10 _ EN MU WM MI10 SC10 STW ST10. apply ExecF.evtF_done.
      destruct (close_S1A F K SPE RNG d st m9 m10 sl sv c hh (zlength acc) tr _ _ SP FP MC9 SPR9 MU WM MI10 SC10 STW ST10)
        as ((c10 & MC10) & SPR10 & PR10).
      replace ((Z.to_N wn =? lengthN acc)%N) with true by (symmetry; apply N.eqb_eq; clear - EN NL; lia). cbn [andb].
      eapply IK.implMDA_mono;
        [| intros r st' RNG' ms' PO; eapply vpost_earlierAU; [eapply presFA_trans; [exact PR09| exact PR10]| exact PO]].
      eapply (note_objEA F K SPE RNG d st m10 sl sv c10 PF.FMT_expect_obj _
                [PL.PA_u slot; PL.PA_u kind; PL.PA_lu wn; PL.PA_lu want; PL.PA_lu (Z.of_N (lengthN acc)); PL.PA_lu hh;
                 PL.PA_s (if negb bt then DslBytes.s " trunc"%string else []);
                 PL.PA_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail (want =? hh))]
                AddrAU.d___str__26 want hh);
        [ exact SP | exact FP | exact MC10 | exact SPR10 | exact SINV | exact FRM | exact WR | exact HHR
        | exact STW
        | vm_compute; reflexivity
        | cbn [NS.args_staticA NS.arg_staticA app];
          split; [split; [clear - SR; lia| rewrite unsigned_lit by (clear - SR; lia); apply Z.mod_small; clear - SR; lia]|];
          split; [split; [clear - KR; lia| rewrite unsigned_lit by (clear - KR; lia); apply Z.mod_small; clear - KR; lia]|];
          split; [split; [clear - WNR; lia| rewrite unsigned_lit by (clear - WNR; lia); reflexivity]|];
          split; [split; [clear - WR; lia| rewrite unsigned_lit by (clear - WR; lia); reflexivity]|];
          split; [split; [clear - NL AL1 ACR; lia| rewrite unsigned_lit by (clear - WNR; lia); clear - EN NL; lia]|];
          split; [split; [clear - HHR; lia| rewrite unsigned_lit by (clear - HHR; lia); reflexivity]|];
          split; [rewrite TB; apply sfx_staticAU|];
          split; [rewrite (Z.eqb_sym hh want); apply pf_staticAU| exact I]
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail;
          apply (PLN.line_expect_obj slot kind wn want (lengthN acc) hh (if negb bt then DslBytes.s " trunc"%string else [])
                   (want =? hh));
          [clear - SR; lia| clear - KR; lia| clear - WNR; lia| clear - WR; lia| clear - NL AL1; lia| clear - HHR; lia
          | destruct bt; cbv; discriminate]
        | apply fpc_objV
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail;
          apply (obj_line_lenA slot kind wn want (lengthN acc) hh (negb bt) (want =? hh))
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail;
          apply (obj_line_bytesA slot kind wn want (lengthN acc) hh (negb bt) (want =? hh))
        | exact OBR | exact NFR ].
    - (* n <> want_n: the line, FAIL *)
      intros m10 _ NN MU WM MI10 SC10 STW ST10. apply ExecF.evtF_done.
      destruct (close_S1A F K SPE RNG d st m9 m10 sl sv c hh (zlength acc) tr _ _ SP FP MC9 SPR9 MU WM MI10 SC10 STW ST10)
        as ((c10 & MC10) & SPR10 & PR10).
      replace ((Z.to_N wn =? lengthN acc)%N) with false by (symmetry; apply N.eqb_neq; clear - NN NL WNR; lia). cbn [andb].
      eapply IK.implMDA_mono;
        [| intros r st' RNG' ms' PO; eapply vpost_earlierAU; [eapply presFA_trans; [exact PR09| exact PR10]| exact PO]].
      eapply (note_objFA F K SPE RNG d st m10 sl sv c10 PF.FMT_expect_obj _
                [PL.PA_u slot; PL.PA_u kind; PL.PA_lu wn; PL.PA_lu want; PL.PA_lu (Z.of_N (lengthN acc)); PL.PA_lu hh;
                 PL.PA_s (if negb bt then DslBytes.s " trunc"%string else []);
                 PL.PA_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail false)]
                AddrAU.d___str__26);
        [ exact SP | exact FP | exact MC10 | exact SPR10 | exact SINV | exact FRM
        | exact STW
        | vm_compute; reflexivity
        | cbn [NS.args_staticA NS.arg_staticA app];
          split; [split; [clear - SR; lia| rewrite unsigned_lit by (clear - SR; lia); apply Z.mod_small; clear - SR; lia]|];
          split; [split; [clear - KR; lia| rewrite unsigned_lit by (clear - KR; lia); apply Z.mod_small; clear - KR; lia]|];
          split; [split; [clear - WNR; lia| rewrite unsigned_lit by (clear - WNR; lia); reflexivity]|];
          split; [split; [clear - WR; lia| rewrite unsigned_lit by (clear - WR; lia); reflexivity]|];
          split; [split; [clear - NL AL1 ACR; lia| rewrite unsigned_lit by (clear - AL1 ACR; lia); clear - NL; lia]|];
          split; [split; [clear - HHR; lia| rewrite unsigned_lit by (clear - HHR; lia); reflexivity]|];
          split; [rewrite TB; apply sfx_staticAU|];
          split; [exact (pf_staticAU false)| exact I]
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail;
          apply (PLN.line_expect_obj slot kind wn want (lengthN acc) hh (if negb bt then DslBytes.s " trunc"%string else []) false);
          [clear - SR; lia| clear - KR; lia| clear - WNR; lia| clear - WR; lia| clear - NL AL1; lia| clear - HHR; lia
          | destruct bt; cbv; discriminate]
        | apply fpc_objV
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail;
          apply (obj_line_lenA slot kind wn want (lengthN acc) hh (negb bt) false)
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail;
          apply (obj_line_bytesA slot kind wn want (lengthN acc) hh (negb bt) false)
        | exact OBR | exact NFR ].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** S's bounds and shadow; the model's u64 read; the entry facts *)
  (* ------------------------------------------------------------------ *)
  Lemma S_boundsA : forall F K SPE, spctx_okA F K SPE ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) /\ ac_s1 F + 536 <= SPE
    /\ SPE <= ac_ab F /\ 0 <= ac_sp F /\ SPE <= 2^47.
  Proof.
    intros F K SPE SP.
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL.
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & TS32).
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0.
      clear - TS ESP ES1 SPE16. Z.div_mod_to_equations. lia. }
    unfold ARM_STACK_A in ALS.
    split; [clear - TS ESP ES1; lia|]. split; [exact SAB|]. split; [clear - ALO ALS AL; lia| clear - SAB AB47; lia].
  Qed.

  Lemma S_shA : forall F K SPE sl sv m, spctx_okA F K SPE -> sprivA F SPE sl sv m ->
    shz0 psegs m (S_A F) 20 /\ shw psegs m (S_A F) 20.
  Proof.
    intros F K SPE sl sv m SP SPR.
    pose proof (S_boundsA F K SPE SP) as (_ & S536 & _ & SP0 & S47).
    pose proof SP as (_ & _ & ES1 & _).
    pose proof SPR as (_ & _ & _ & _ & _ & _ & SZ & _ & SW).
    unfold S_A, A_S_OFF.
    split.
    - eapply (SK.shz0_sub psegs m (ac_sp F) (SPE - ac_sp F)); [| | | | | exact SZ]; clear - ES1 S536 SP0 S47; lia.
    - eapply (SK.shw_sub psegs m (ac_sp F) (SPE - ac_sp F)); [| | | | | exact SW]; clear - ES1 S536 SP0 S47; lia.
  Qed.

  (** the model's u64 read as the two u32 reads the machine makes (by rewriting, no conversion through the reads) *)
  Lemma u64f_ofA : forall (d d1 d2 : DS) lo hi, KM.u32f d = (lo, d1) -> KM.u32f d1 = (hi, d2) ->
    KM.u64f d = (lo + 4294967296 * hi, d2).
  Proof. intros d d1 d2 lo hi E1 E2. unfold KM.u64f. rewrite E1. cbn [fst snd]. rewrite E2. cbn [fst snd]. reflexivity. Qed.

  Lemma entry_factsA : forall F K SPE RNG (d : DS) st m, spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> 1 <= d_pc d ->
    exists c, MemInvAc librep hp AI glob_shzA F RNG d st m c /\ VAT psegs m (V_A F) c /\ vmc_wf c
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m /\ mv_pc c = d_pc d /\ mv_frame_end c = d_fe d
      /\ AddrAU.img_hi <= V_A F /\ V_A F + VSIZE <= 2^64 /\ ExecF.rng RNG (V_A F) VSIZE
      /\ d_pc d <= d_fe d /\ 0 < zlength (d_prog d).
  Proof.
    intros F K SPE RNG d st m SP FP MI PC1.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    pose proof (vw_cur _ WF) as CUR.
    exists c.
    split; [apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c)); exists LA, LBL, errv; exact MO|].
    split; [exact V|]. split; [exact WFC|]. split; [exact MEMI|]. split; [exact E3|]. split; [exact E5|].
    split; [exact VIM|]. split; [clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia|].
    split; [exact FP6|]. split; [clear - CUR; lia| clear - CUR PC1; unfold Prelim.zlength in *; lia].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** obj_unsuppAU: dsl_serialize's default case (a0 = 1, S as it was set): the unsupported line, ra + 0x307c *)
  (* ------------------------------------------------------------------ *)
  Lemma obj_unsuppAU : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m9 : mem)
      (sl : trslotsA) (sv : svregs) (slot kind lo hi wn : Z)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m9 -> sprivA F SPE sl sv m9 -> slots_invA F K sl ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> S_cells0A m9 F ->
    0 <= slot < 16 -> 0 <= kind < 256 -> 0 <= lo < 2^32 -> 0 <= hi < 2^32 -> 0 <= wn < 2^32 ->
    d_out_bytes d + 239 < 2^63 -> d_n_fail d + 1 < 2^63 ->
    IA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote psa_so set_so_psa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz
               (DslBytes.s "expect obj slot="%string ++ udecZ slot ++ DslBytes.s " kind="%string ++ udecZ kind
                ++ DslBytes.s " unsupported FAIL"%string ++ [10]))
            (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret false))
         KOK d) st
      (VPOST F K SPE RNG sl sv m9)
      (MS (WO.aurx (ac_sp F) (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (V_A F) x1 x5 x6 x7 (wz 1) x11 x12 x13 x14 x15 x16
               x17 (wz slot) (wz lo) (wz 16) (wz kind) (wz hi) (wz wn) x28 x29 x30 x31)
          FR (wz WO.AU_TR_VOBS) fc None m9 (seg_rom psegs)).
  Proof.
    intros until fc. intros SP FP MI SPR SINV FRM SC9 SR KR WLR WHR WNR OBR NFR.
    pose proof SPR as SPR9.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC9 : MemInvAc librep hp AI glob_shzA F RNG d st m9 c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m9 c)); exists LA, LBL, errv; exact MO).
    pose proof (frame_factsA F K SPE RNG SP FP) as (ES1' & S1L & S1B & _ & _ & _ & LO4 & RS1 & RSP).
    pose proof (slots_objA F SPE sl sv m9 SPR9) as (_ & _ & _ & S464 & _).
    pose proof SINV as (SCTX & _). pose proof (slots_ctx_objA F sl SCTX) as (_ & _ & _ & EFP & _).
    rewrite EFP in S464. unfold A_FNV_PRIME in S464.
    unfold S_cells0A, S_A, A_S_OFF in SC9.
    apply ZA.implMDA_prefix.
    pose proof (fun Q =>
      WO.AU_tr_VOB3 RNG Q (ac_sp F) (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (V_A F) (ac_lo F)
        slot kind wn lo hi fnv_basis 0 0 1 m9 FR fc
        x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31
        ltac:(clear - SR; lia) ltac:(clear - KR; lia) ltac:(clear - WNR; lia) ltac:(clear - WLR; lia) ltac:(clear - WHR; lia)
        ltac:(unfold fnv_basis; clear; lia) ltac:(clear; lia) ltac:(left; reflexivity) ltac:(clear; lia)
        S1L S1B S464 SC9 STK ltac:(clear - LO4; lia) ltac:(clear - ES1'; lia) MEMI RS1 RSP) as WALK.
    cbv zeta in WALK. apply WALK.
    - intros _. apply ExecF.evtF_done.
      pose proof (VC.udecZ_lenU0 slot) as LN0. pose proof (VC.udecZ_lenU0 kind) as LN1.
      eapply (note_failXA F K SPE RNG d st m9 sl sv c PF.FMT_expect_obj_unsupported _ [PL.PA_u slot; PL.PA_u kind]
                AddrAU.d___str__25 WO.AU_TR_VOBU);
        [ exact SP | exact FP | exact MC9 | exact SPR9 | exact SINV | exact FRM | right; left; reflexivity
        | vm_compute; reflexivity
        | cbn [NS.args_staticA NS.arg_staticA];
          split; [split; [clear - SR; lia| rewrite unsigned_lit by (clear - SR; lia); apply Z.mod_small; clear - SR; lia]|];
          split; [split; [clear - KR; lia| rewrite unsigned_lit by (clear - KR; lia); apply Z.mod_small; clear - KR; lia]| exact I]
        | apply (PLN.line_expect_obj_unsupported slot kind); [clear - SR; lia| clear - KR; lia]
        | apply fpc_obj_unsuppV
        | unfold zlength; rewrite !length_app; cbn [Datatypes.length DslBytes.s String.length Ascii.N_of_ascii];
          clear - LN0 LN1; lia
        | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
        | exact OBR | exact NFR ].
    - intros m' E. discriminate E.
    - intros m' E. discriminate E.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** the row: V_check_stmtA 6 (11-15 Both A_fr_V2A.v C_objA): the short line | the five reads, then slot >= 16 -> the
      range line; a dead slot -> the dead line; the kind differs -> the kind line; else S := (basis, 0, 0) and
      dsl_serialize: a refused K_DEF stream ends the run, no payload -> the unsupported line, else obj_tailAU *)
  (* ------------------------------------------------------------------ *)
  Theorem AU_V5_SUB5_obj_proof :
    AVStmts.V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 6.
  Proof.
    unfold AVStmts.V_check_stmtA.
    intros F K SPE RNG d st m sl sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM XK SM2 SM1 PC1 SUB.
    destruct ROOM as (RM1 & RM2 & RM3).
    destruct (entry_factsA F K SPE RNG d st m SP FP MI PC1)
      as (c0 & MC0 & V0 & WF0 & MEM0 & EPC0 & EFE0 & VIM0 & VB0 & RV0 & PCFE & PLP).
    (* the model: vop_checkD's obj branch *)
    unfold vop_checkD, fr_avail. apply AF.implMDA_bind_assocV. apply AF.implMDA_pure_bindAU. cbv beta zeta. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT, DSL_VOP_OBJ. cbn [Z.eqb Pos.eqb]. cbv iota.
    change (AVStmts.A_V_ENTRY 6) with WO.AU_TR_VOB0.
    rewrite (WH.lregsA_aur F SPE).
    destruct (Z.le_gt_cases (d_fe d - d_pc d) 13) as [LE13|GT13].
    - (* short: the "expect obj short FAIL" line *)
      replace ((14 <=? Z.to_N (d_fe d - d_pc d))%N) with false by (symmetry; apply N.leb_gt; clear - LE13 PCFE; lia).
      cbn [negb]. cbv iota.
      apply ZA.implMDA_prefix.
      apply (WO.AU_tr_VOB0 RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F) c0 m FR fc
               x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz 16) x22 x25 x28 x29 x30 x31);
        [ exact VIM0 | exact VB0 | exact V0 | exact WF0 | exact MEM0 | exact RV0 | rewrite EPC0, EFE0; exact PCFE | | ].
      + intros y10 _. apply ExecF.evtF_done. cbv beta.
        rewrite <- (WH.lregsA_aur F SPE).
        change (wz WO.AU_TR_VOSN) with (wz AVStmts.A_V_NOTE_FAIL).
        eapply (AF.T_shortA librep hp AI glob_shzA LR_FRAME LR_VM LAWS vnote_siteA_r2 F K SPE RNG d st m sl sv c0
                  PF.FMT_expect_obj_short _ AddrAU.d___str__21 x1 x5 x6 x7 y10 x12 x13 x14 x15 x16 x17 x18 x19 (wz 16) x22 x25
                  x28 x29 x30 x31 FR fc);
          [ exact SP | exact FP | exact MC0 | exact SPR | exact SINV | exact FRM
          | vm_compute; reflexivity
          | apply PLN.line_expect_obj_short
          | vm_compute; reflexivity
          | unfold zlength; rewrite ?length_app; cbn [Datatypes.length DslBytes.s String.length Ascii.N_of_ascii]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | clear - RM2; lia | clear - RM1; lia ].
      + intros y11 GT. exfalso. rewrite EPC0, EFE0 in GT. clear - GT LE13. lia.
    - (* the reads: slot, kind (dsl_u8), want_n, want_h low, want_h high (dsl_u32) *)
      replace ((14 <=? Z.to_N (d_fe d - d_pc d))%N) with true by (symmetry; apply N.leb_le; clear - GT13 PCFE; lia).
      cbn [negb]. cbv iota.
      apply AF.implMDA_bind_assocV.
      destruct (KM.u8f d) as [slot d1] eqn:ER1.
      eapply (AF.implMDA_bind_evalAU RNG _ _ d slot d1 st); [rewrite KM.dsl_u8_eval, ER1; reflexivity|]. cbv beta.
      apply AF.implMDA_bind_assocV.
      destruct (KM.u8f d1) as [kind d2] eqn:ER2.
      eapply (AF.implMDA_bind_evalAU RNG _ _ d1 kind d2 st); [rewrite KM.dsl_u8_eval, ER2; reflexivity|]. cbv beta.
      apply AF.implMDA_bind_assocV.
      destruct (KM.u32f d2) as [wn d3] eqn:ER3.
      eapply (AF.implMDA_bind_evalAU RNG _ _ d2 wn d3 st); [rewrite KM.dsl_u32_eval, ER3; reflexivity|]. cbv beta.
      apply AF.implMDA_bind_assocV.
      destruct (KM.u32f d3) as [lo d4] eqn:ER4. destruct (KM.u32f d4) as [hi d5] eqn:ER5.
      eapply (AF.implMDA_bind_evalAU RNG _ _ d3 (lo + 4294967296 * hi) d5 st);
        [rewrite KM.dsl_u64_eval, (u64f_ofA d3 d4 d5 lo hi ER4 ER5); reflexivity|]. cbv beta.
      (* the machine: the entry, then each read: one site call, its return, the walk to the next call *)
      apply ZA.implMDA_prefix.
      apply (WO.AU_tr_VOB0 RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F) c0 m FR fc
               x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz 16) x22 x25 x28 x29 x30 x31);
        [ exact VIM0 | exact VB0 | exact V0 | exact WF0 | exact MEM0 | exact RV0 | rewrite EPC0, EFE0; exact PCFE
        | intros y10 LE; exfalso; rewrite EPC0, EFE0 in LE; clear - LE GT13; lia | ].
      intros y11 _.
      unfold WH.aur.
      eapply (rd_u8A F K SPE RNG d st m sl sv slot d1); [exact SP | exact FP | exact MI | exact SPR | exact PLP | exact ER1 |].
      intros m1 z1 z11 z12 z13 z14 z15 MI1 SPR1 PR1 SLR ESH1 PCR1.
      replace (ret_pc (wz WO.AU_TR_VOR1)) with (wz WO.AU_TR_VOR1)
        by (symmetry; apply ret_pc_even; unfold WO.AU_TR_VOR1; cbn; lia).
      apply (WO.AU_tr_VOR1 RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F) m1 FR fc
               z1 x5 x6 x7 (wz slot) z11 z12 z13 z14 z15 x16 x17 x18 x19 (wz 16) x22 x25 x28 x29 x30 x31).
      unfold WH.aur.
      assert (PLP1 : 0 < zlength (d_prog d1)) by (rewrite ESH1; exact PLP).
      eapply (rd_u8A F K SPE RNG d1 st m1 sl sv kind d2); [exact SP | exact FP | exact MI1 | exact SPR1 | exact PLP1 | exact ER2 |].
      intros m2 q1 q11 q12 q13 q14 q15 MI2 SPR2 PR2 KLR ESH2 PCR2.
      replace (ret_pc (wz WO.AU_TR_VOR2)) with (wz WO.AU_TR_VOR2)
        by (symmetry; apply ret_pc_even; unfold WO.AU_TR_VOR2; cbn; lia).
      apply (WO.AU_tr_VOR2 RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F) m2 FR fc
               q1 x5 x6 x7 (wz kind) q11 q12 q13 q14 q15 x16 x17 (wz slot) x19 (wz 16) x22 x25 x28 x29 x30 x31).
      unfold WO.aurx.
      assert (PLP2 : 0 < zlength (d_prog d2)) by (rewrite ESH2; exact PLP1).
      eapply (rd_u32A F K SPE RNG d2 st m2 sl sv wn d3); [exact SP | exact FP | exact MI2 | exact SPR2 | exact PLP2 | exact ER3 |].
      intros m3 w1 w11 w12 w13 w14 w15 w16 w17 MI3 SPR3 PR3 WNR ESH3 PCR3.
      replace (ret_pc (wz WO.AU_TR_VOR3)) with (wz WO.AU_TR_VOR3)
        by (symmetry; apply ret_pc_even; unfold WO.AU_TR_VOR3; cbn; lia).
      apply (WO.AU_tr_VOR3 RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (V_A F) m3 FR fc
               w1 x5 x6 x7 (wz wn) w11 w12 w13 w14 w15 w16 w17 (wz slot) x19 (wz 16) (wz kind) x22 x25 x28 x29 x30 x31).
      unfold WO.aurx.
      assert (PLP3 : 0 < zlength (d_prog d3)) by (rewrite ESH3; exact PLP2).
      eapply (rd_u32A F K SPE RNG d3 st m3 sl sv lo d4); [exact SP | exact FP | exact MI3 | exact SPR3 | exact PLP3 | exact ER4 |].
      intros m4 u1 u11 u12 u13 u14 u15 u16 u17 MI4 SPR4 PR4 LOR ESH4 PCR4.
      replace (ret_pc (wz WO.AU_TR_VOR4)) with (wz WO.AU_TR_VOR4)
        by (symmetry; apply ret_pc_even; unfold WO.AU_TR_VOR4; cbn; lia).
      apply (WO.AU_tr_VOR4 RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (V_A F) m4 FR fc
               u1 x5 x6 x7 (wz lo) u11 u12 u13 u14 u15 u16 u17 (wz slot) x19 (wz 16) (wz kind) x22 (wz wn) x28 x29 x30 x31).
      unfold WO.aurx.
      assert (PLP4 : 0 < zlength (d_prog d4)) by (rewrite ESH4; exact PLP3).
      eapply (rd_u32A F K SPE RNG d4 st m4 sl sv hi d5); [exact SP | exact FP | exact MI4 | exact SPR4 | exact PLP4 | exact ER5 |].
      intros m5 v1 v11 v12 v13 v14 v15 v16 v17 MI5 SPR5 PR5 HIR ESH5 PCR5.
      replace (ret_pc (wz WO.AU_TR_VOB2)) with (wz WO.AU_TR_VOB2)
        by (symmetry; apply ret_pc_even; unfold WO.AU_TR_VOB2; cbn; lia).
      (* the D-state after the reads: d with a new pc *)
      assert (FE1 : d_fe d1 = d_fe d) by (rewrite ESH1; reflexivity).
      assert (FE2 : d_fe d2 = d_fe d) by (rewrite ESH2; exact FE1).
      assert (FE3 : d_fe d3 = d_fe d) by (rewrite ESH3; exact FE2).
      assert (FE4 : d_fe d4 = d_fe d) by (rewrite ESH4; exact FE3).
      rewrite FE1 in PCR2. rewrite FE2 in PCR3. rewrite FE3 in PCR4. rewrite FE4 in PCR5.
      assert (PC5 : d_pc d <= d_pc d5 <= d_fe d) by (clear - PCR1 PCR2 PCR3 PCR4 PCR5; lia).
      assert (D5 : d5 = sd_pc d (d_pc d5)).
      { rewrite ESH5 at 1. rewrite ESH4 at 1. rewrite ESH3 at 1. rewrite ESH2 at 1. rewrite ESH1 at 1.
        rewrite !KM.sd_pc_sd_pc. reflexivity. }
      assert (PLP5 : 0 < zlength (d_prog d5)) by (rewrite ESH5; exact PLP4).
      assert (DI5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d5) by (rewrite D5; apply AS.dinv_set_pcA; [exact DI| exact PC5]).
      assert (OB5 : d_out_bytes d5 + 239 < 2^63) by (rewrite D5; cbn [d_out_bytes sd_pc]; clear - RM2; lia).
      assert (NF5 : d_n_fail d5 + 1 < 2^63) by (rewrite D5; cbn [d_n_fail sd_pc]; clear - RM1; lia).
      assert (PR05 : PRES F SPE m m5).
      { eapply presFA_trans; [exact PR1|]. eapply presFA_trans; [exact PR2|]. eapply presFA_trans; [exact PR3|].
        eapply presFA_trans; [exact PR4| exact PR5]. }
      assert (XK5 : exit_kitA m5) by (eapply ekit_MemInvA; [exact EKP| exact PR05| exact MI5| exact XK]).
      clear ESH1 ESH2 ESH3 ESH4 PCR1 PCR2 PCR3 PCR4 PCR5 PLP1 PLP2 PLP3 PLP4.
      (* the invariant after the reads, opened *)
      pose proof MI5 as MI5o. pose proof SPR5 as SPR5o.
      afrag_openA librep hp AI glob_shzA F SPE SP FP MI5o.
      assert (MC5 : MemInvAc librep hp AI glob_shzA F RNG d5 st m5 c)
        by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d5 st m5 c)); exists LA, LBL, errv; exact MO).
      pose proof (vrd_factsAU F K SPE RNG d5 st m5 c SP FP MC5 PLP5)
        as (_ & PRE & PB & SHB0 & SZV & SZP & RVA & RPA & _ & PL0 & PLO & RPG & RPS & _).
      pose proof PRE as (_ & V8 & _).
      pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                         & HS5 & _).
      pose proof (frame_factsA F K SPE RNG SP FP) as (ES1' & S1L & S1B & S1I & SAM & VS1 & LO4 & RS1 & RSP).
      pose proof (S_boundsA F K SPE SP) as (STOP & S536 & SABb & _ & _).
      pose proof (slots_objA F SPE sl sv m5 SPR5o) as (_ & S392 & S456 & _ & S472).
      pose proof SINV as (SCTX & _). pose proof (slots_ctx_objA F sl SCTX) as (_ & ESHB & EVH & _ & EFB).
      rewrite ESHB in S392. rewrite EVH in S456. rewrite EFB in S472. unfold A_FNV_BASIS in S472.
      destruct (s_cellsA F SPE sl sv m5 SPR5o) as (u0 & u1' & u2 & S504).
      lazymatch goal with |- context [Z.of_N (DSL_HANDLES ?L)] =>
        replace (Z.of_N (DSL_HANDLES L)) with 16 by reflexivity end.
      apply (WO.AU_tr_VOB2 RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (shadow_of (ac_fr F)) (V_A F) slot kind c m5 FR fc u0 u1' u2
               v1 x5 x6 x7 (wz hi) v11 v12 v13 v14 v15 v16 v17 (wz lo) x22 (wz wn) x28 x29 x30 x31);
        [ exact VIM | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia | exact V8
        | clear - SLR; lia | clear - KLR; lia | exact V | exact WFC | exact MEMI | exact SZV | exact RVA
        | left; exact VS1 | exact S1I | exact S1B | exact SAM | exact S456 | exact S392 | exact S472 | exact S504
        | exact FP6 | exact FP7 | exact RS1 | | | | ].
      + (* slot out of range: the range line *)
        intros GE16. apply ExecF.evtF_done.
        replace (16 <=? slot) with true by (symmetry; apply Z.leb_le; exact GE16). cbv iota.
        eapply IK.implMDA_mono; [| intros r st' RNG' ms' PO; eapply vpost_earlierAU; [exact PR05| exact PO]].
        pose proof (VC.udecZ_lenU0 slot) as LN0.
        eapply (note_failXA F K SPE RNG d5 st m5 sl sv c PF.FMT_expect_obj_range _ [PL.PA_u slot] AddrAU.d___str__22
                  WO.AU_TR_VOBX);
          [ exact SP | exact FP | exact MC5 | exact SPR5 | exact SINV | exact FRM | left; reflexivity
          | vm_compute; reflexivity
          | cbn [NS.args_staticA NS.arg_staticA]; rewrite unsigned_lit by (clear - SLR; lia);
            split; [split; [clear - SLR; lia| apply Z.mod_small; clear - SLR; lia]| exact I]
          | apply PLN.line_expect_obj_range; clear - SLR; lia
          | apply fpc_obj_rangeV
          | unfold zlength; rewrite !length_app; cbn [Datatypes.length DslBytes.s String.length Ascii.N_of_ascii];
            clear - LN0; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | exact OB5 | exact NF5 ].
      + (* a dead slot *)
        intros p n y14 LT16 NTH. apply ExecF.evtF_done.
        replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; exact LT16). cbv iota.
        apply AF.implMDA_bind_assocV. unfold handle_at. apply AF.implMDA_pure_bindAU. cbv beta zeta. cbn [fst snd].
        pose proof (HA.hs_rel_nth_errorA hp _ _ _ _ _ _ HS5 NTH) as (EK & _).
        rewrite <- (HA.Z_nat_NA slot) in EK by (clear - SLR; lia). rewrite <- nthN_nth in EK.
        rewrite <- EK. cbn [Z.eqb]. cbv iota.
        eapply IK.implMDA_mono; [| intros r st' RNG' ms' PO; eapply vpost_earlierAU; [exact PR05| exact PO]].
        pose proof (VC.udecZ_lenU0 slot) as LN0.
        eapply (note_failXA F K SPE RNG d5 st m5 sl sv c PF.FMT_expect_obj_dead _ [PL.PA_u slot] AddrAU.d___str__23
                  WO.AU_TR_VOBX);
          [ exact SP | exact FP | exact MC5 | exact SPR5 | exact SINV | exact FRM | left; reflexivity
          | vm_compute; reflexivity
          | cbn [NS.args_staticA NS.arg_staticA]; rewrite unsigned_lit by (clear - SLR; lia);
            split; [split; [clear - SLR; lia| apply Z.mod_small; clear - SLR; lia]| exact I]
          | apply PLN.line_expect_obj_dead; clear - SLR; lia
          | apply fpc_obj_deadV
          | unfold zlength; rewrite !length_app; cbn [Datatypes.length DslBytes.s String.length Ascii.N_of_ascii];
            clear - LN0; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | exact OB5 | exact NF5 ].
      + (* the kind differs: the kind line *)
        intros kd p n LT16 NTH KD0 NK. apply ExecF.evtF_done.
        replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; exact LT16). cbv iota.
        apply AF.implMDA_bind_assocV. unfold handle_at. apply AF.implMDA_pure_bindAU. cbv beta zeta. cbn [fst snd].
        pose proof (HA.hs_rel_nth_errorA hp _ _ _ _ _ _ HS5 NTH) as (EK & _).
        rewrite <- (HA.Z_nat_NA slot) in EK by (clear - SLR; lia). rewrite <- nthN_nth in EK.
        pose proof (proj1 (Forall_forall _ _) (wf_h c WFC) _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
        rewrite <- EK. replace (kd =? 0) with false by (symmetry; apply Z.eqb_neq; exact KD0). cbv iota.
        unfold kind_matches_u, m32, ones32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
        rewrite (Z.mod_small kd) by (clear - EWF; lia).
        replace (kd =? kind) with false by (symmetry; apply Z.eqb_neq; exact NK). cbn [negb]. cbv iota.
        eapply IK.implMDA_mono; [| intros r st' RNG' ms' PO; eapply vpost_earlierAU; [exact PR05| exact PO]].
        pose proof (VC.udecZ_lenU0 slot) as LN0. pose proof (VC.udecZ_lenU0 kind) as LN1. pose proof (VC.sdecZ_lenV kd) as LN2.
        eapply (note_failXA F K SPE RNG d5 st m5 sl sv c PF.FMT_expect_obj_kind _ [PL.PA_u slot; PL.PA_u kind; PL.PA_i kd]
                  AddrAU.d___str__24 WO.AU_TR_VOBJ);
          [ exact SP | exact FP | exact MC5 | exact SPR5 | exact SINV | exact FRM | right; right; reflexivity
          | vm_compute; reflexivity
          | cbn [NS.args_staticA NS.arg_staticA];
            split; [split; [clear - SLR; lia| rewrite unsigned_lit by (clear - SLR; lia); apply Z.mod_small; clear - SLR; lia]|];
            split; [split; [clear - KLR; lia| rewrite unsigned_lit by (clear - KLR; lia); apply Z.mod_small; clear - KLR; lia]|];
            split; [split; [clear - EWF; lia| rewrite unsigned_lit by (clear - EWF; lia); rewrite !Z.mod_small by (clear - EWF; lia);
                            reflexivity]| exact I]
          | apply PLN.line_expect_obj_kind; [clear - SLR; lia| clear - KLR; lia| clear - EWF; lia]
          | apply fpc_obj_kindV
          | unfold zlength; rewrite !length_app; cbn [Datatypes.length DslBytes.s String.length Ascii.N_of_ascii];
            clear - LN0 LN1 LN2; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ
                         | apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | exact OB5 | exact NF5 ].
      + (* the serializer *)
        intros m6 p n y14 LT16 NTH KN0 MU6 WM6 MI6 V6 SC6.
        destruct (close_S0A F K SPE RNG d5 st m5 m6 sl sv c SP FP MC5 SPR5 MU6 WM6 MI6 V6 SC6) as (MC6 & SPR6 & PR56).
        assert (PR06 : PRES F SPE m m6) by (eapply presFA_trans; [exact PR05| exact PR56]).
        assert (S06 : S_cells0A m6 F) by (unfold S_cells0A, S_A, A_S_OFF; exact SC6).
        assert (PWS : nthN (Z.to_N slot) (pws c) 0 = p) by (apply (AS.pws_nthA c slot kind p n NTH); clear - SLR; lia).
        assert (MI6' : MINV F RNG d5 st m6) by (exists c; exact MC6).
        assert (XK6 : exit_kitA m6) by (eapply ekit_MemInvA; [exact EKP| exact PR06| exact MI6'| exact XK]).
        pose proof (S_shA F K SPE sl sv m6 SP SPR6) as (SHZ6 & SHW6).
        assert (WVF : forall a, winVSA F a -> winFA F SPE a).
        { intros a [Ha|Ha]; unfold winFA.
          - right. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Ha.
            change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. lia.
          - left. unfold S_A, A_S_OFF in Ha. clear - Ha ES1 S536. lia. }
        assert (SAB20 : S_A F + 20 <= ac_ab F) by (unfold S_A, A_S_OFF; clear - S536 SABb; lia).
        assert (STOP20 : S_A F + 20 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F))
          by (unfold S_A, A_S_OFF; clear - STOP; lia).
        apply ExecF.evtF_done.
        replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; exact LT16). cbv iota.
        apply AF.implMDA_bind_assocV. unfold handle_at. apply AF.implMDA_pure_bindAU. cbv beta zeta. cbn [fst snd].
        pose proof (vw_h_len _ WF) as DHL.
        assert (IN : In (nthN (Z.to_N slot) (d_h d5) h_empty) (d_h d5)).
        { rewrite nthN_nth, HA.Z_nat_NA by (clear - SLR; lia). apply nth_In. rewrite DHL. clear - LT16 SLR. lia. }
        pose proof (HA.hs_rel_nth_errorA hp _ _ _ _ _ _ HS5 NTH) as (EK & EPp & _ & EN).
        rewrite <- (HA.Z_nat_NA slot) in EK, EPp, EN by (clear - SLR; lia). rewrite <- nthN_nth in EK, EPp, EN.
        set (e := nthN (Z.to_N slot) (d_h d5) h_empty) in *.
        assert (Ee : nthN (Z.to_N slot) (d_h d5) h_empty = e) by reflexivity. clearbody e.
        pose proof (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG d5 st m6 c) MC6) as (LA6 & LBL6 & errv6 & MO6).
        pose proof MO6 as (_ & _ & _ & _ & _ & HP6 & LR6 & _).
        pose proof (LR_KINDS m6 d5 (pws c) LA6 LBL6 e LR6 IN) as (KD & KI & _ & _ & KRW & KZB).
        rewrite <- EK. replace (kind =? 0) with false by (symmetry; apply Z.eqb_neq; exact KN0). cbv iota.
        unfold kind_matches_u, m32, ones32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
        rewrite (Z.mod_small kind) by (clear - KLR; lia). rewrite Z.eqb_refl. cbn [negb]. cbv iota.
        rewrite <- EN.
        assert (EE : e = {| h_kind := kind; h_p := h_p e; h_n := n |}) by (rewrite EK, EN; destruct e; reflexivity).
        apply AF.implMDA_bind_assocV.
        destruct (h_p e) as [o|] eqn:EPo.
        * (* a payload *)
          destruct (AS.ser_refusesA o) eqn:RFS.
          { (* patch 13x: a K_DEF stream whose window read would pass the written bytes: the run ends *)
            destruct o as [bs|bs|z ds|z ist]; cbn [AS.ser_refusesA] in RFS; try discriminate RFS.
            assert (K3 : kind = DslZlib.K_DEF) by (rewrite EK; apply (proj2 KD); exists z, ds; first [exact EPo| reflexivity]).
            eapply AF.implMDA_bindDV with (Q1 := fun _ _ _ _ => False); [| intros a d' s' RNG' ms' []].
            eapply (AS.z_serD_refuseA RESV zstepD zkill_def zkill_inf zser_def zser_inf); [exact RFS|].
            unfold WO.aurx.
            eapply (SER_REF F RNG d5 st c (Z.to_N slot) z ds n);
              [ exact AOK | exact SM2 | exact SM1 | exact FP | exact MC6 | exact DI5 | exact S06 | exact ES1 | exact SAB20
              | exact STOP20 | exact SHZ6 | exact SHW6 | clear - LT16 SLR; lia
              | rewrite Ee, EE; try rewrite EPo; rewrite K3; reflexivity | exact RFS | reflexivity | reflexivity | reflexivity
              | right; reflexivity | rewrite K3; reflexivity | rewrite PWS; reflexivity | reflexivity
              | unfold S_A, A_S_OFF; reflexivity | exact FRM | exact XK6 ]. }
          destruct (AS.z_serD_evalA RESV zstepD zkill_def zkill_inf zser_def zser_inf kind o n d5 st RFS) as (stream & EVAL & SCASES).
          eapply (AF.implMDA_bind_evalAU RNG _ _ d5 (Some stream) d5 st); [exact EVAL|]. cbv iota beta zeta.
          change (dtD_limits TGT) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz.
          apply ZA.implMDA_prefix.
          unfold WO.aurx.
          eapply ExecF.evtF_cut.
          { destruct SCASES as [(bs & -> & SF)|[(bs & -> & SF)|[(z & ds & -> & SF)|(z & ist & -> & SF)]]].
            - assert (K1 : kind = DslZlib.K_RAW) by (rewrite EK; apply (proj2 KRW); exists bs; first [exact EPo| reflexivity]).
              eapply (SER_RAW F RNG d5 st c (Z.to_N slot) (DslZlib.ZO_raw bs) n stream);
                [ exact AOK | exact SM2 | exact SM1 | exact FP | exact MC6 | exact DI5 | exact S06 | exact ES1 | exact SAB20
                | exact STOP20 | exact SHZ6 | exact SHW6 | clear - LT16 SLR; lia
                | rewrite Ee, EE; try rewrite EPo; rewrite K1; reflexivity | exact SF | reflexivity | reflexivity | reflexivity
                | right; reflexivity | rewrite K1; reflexivity | rewrite PWS; reflexivity | reflexivity
                | unfold S_A, A_S_OFF; reflexivity | exact FRM ].
            - assert (K2 : kind = DslZlib.K_ZBUF) by (rewrite EK; apply (proj2 KZB); exists bs; first [exact EPo| reflexivity]).
              eapply (SER_ZBUF F RNG d5 st c (Z.to_N slot) (DslZlib.ZO_zbuf bs) n stream);
                [ exact AOK | exact SM2 | exact SM1 | exact FP | exact MC6 | exact DI5 | exact S06 | exact ES1 | exact SAB20
                | exact STOP20 | exact SHZ6 | exact SHW6 | clear - LT16 SLR; lia
                | rewrite Ee, EE; try rewrite EPo; rewrite K2; reflexivity | exact SF | reflexivity | reflexivity | reflexivity
                | right; reflexivity | rewrite K2; reflexivity | rewrite PWS; reflexivity | reflexivity
                | unfold S_A, A_S_OFF; reflexivity | exact FRM ].
            - assert (K3 : kind = DslZlib.K_DEF) by (rewrite EK; apply (proj2 KD); exists z, ds; first [exact EPo| reflexivity]).
              eapply (SER_DEF F RNG d5 st c (Z.to_N slot) (DslZlib.ZO_def z ds) n stream);
                [ exact AOK | exact SM2 | exact SM1 | exact FP | exact MC6 | exact DI5 | exact S06 | exact ES1 | exact SAB20
                | exact STOP20 | exact SHZ6 | exact SHW6 | clear - LT16 SLR; lia
                | rewrite Ee, EE; try rewrite EPo; rewrite K3; reflexivity | exact SF | reflexivity | reflexivity | reflexivity
                | right; reflexivity | rewrite K3; reflexivity | rewrite PWS; reflexivity | reflexivity
                | unfold S_A, A_S_OFF; reflexivity | exact FRM ].
            - assert (K4 : kind = DslZlib.K_INF) by (rewrite EK; apply (proj2 KI); exists z, ist; first [exact EPo| reflexivity]).
              eapply (SER_INF F RNG d5 st c (Z.to_N slot) (DslZlib.ZO_inf z ist) n stream);
                [ exact AOK | exact SM2 | exact SM1 | exact FP | exact MC6 | exact DI5 | exact S06 | exact ES1 | exact SAB20
                | exact STOP20 | exact SHZ6 | exact SHW6 | clear - LT16 SLR; lia
                | rewrite Ee, EE; try rewrite EPo; rewrite K4; reflexivity | exact SF | reflexivity | reflexivity | reflexivity
                | right; reflexivity | rewrite K4; reflexivity | rewrite PWS; reflexivity | reflexivity
                | unfold S_A, A_S_OFF; reflexivity | exact FRM ]. }
          intros ms9 (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR9 & fc9 & m9 & -> & FRM9 & MI9 & SC9
                      & PR69 & SHZ9 & SHW9).
          replace (ret_pc (wz WO.AU_TR_VOBS)) with (wz WO.AU_TR_VOBS)
            by (symmetry; apply ret_pc_even; unfold WO.AU_TR_VOBS; cbn; lia).
          apply ExecF.evtF_done.
          assert (SPR9 : sprivA F SPE sl sv m9).
          { pose proof SC9 as SC9'. unfold S_cellsNA in SC9'. cbv zeta in SC9'.
            exact (spriv_serA F K SPE sl sv m6 m9 _ _ _ SP SPR6 PR69 SC9' SHZ9 SHW9). }
          assert (PR09 : PRES F SPE m m9) by (eapply presFA_trans; [exact PR06| eapply presFA_weaken; [exact PR69| exact WVF]]).
          eapply (obj_tailAU F K SPE RNG d5 st m m9 sl sv stream slot kind lo hi wn
                    (wz WO.AU_TR_VOBS) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR9 fc9);
            [ exact SP | exact FP | exact MI9 | exact SPR9 | exact SINV | exact FRM9 | exact PR09 | exact SC9
            | clear - LT16 SLR; lia | clear - KLR; lia | exact LOR | exact HIR | exact WNR | exact OB5 | exact NF5 ].
        * (* no payload: dsl_serialize's default case, a0 = 1, the unsupported line *)
          eapply (AF.implMDA_bind_evalAU RNG _ _ d5 (@None (list Z)) d5 st); [reflexivity|]. cbv iota beta.
          change (dtD_limits TGT) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz.
          apply ZA.implMDA_prefix.
          unfold WO.aurx.
          eapply ExecF.evtF_cut.
          { eapply (SER_NONE F RNG d5 st c (Z.to_N slot) kind n);
              [ exact AOK | exact SM2 | exact SM1 | exact FP | exact MC6 | exact DI5 | exact S06 | exact ES1 | exact SAB20
              | exact STOP20 | exact SHZ6 | exact SHW6 | clear - LT16 SLR; lia
              | rewrite Ee, EE; try rewrite EPo; reflexivity | exact KN0 | reflexivity | reflexivity | reflexivity
              | right; reflexivity | reflexivity | rewrite PWS; reflexivity | reflexivity
              | unfold S_A, A_S_OFF; reflexivity | exact FRM ]. }
          intros ms9 (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR9 & fc9 & m9 & -> & FRM9 & MI9 & SC9
                      & PR69 & SHZ9 & SHW9).
          replace (ret_pc (wz WO.AU_TR_VOBS)) with (wz WO.AU_TR_VOBS)
            by (symmetry; apply ret_pc_even; unfold WO.AU_TR_VOBS; cbn; lia).
          apply ExecF.evtF_done.
          assert (SPR9 : sprivA F SPE sl sv m9).
          { pose proof SC9 as SC9'. unfold S_cells0A in SC9'.
            exact (spriv_serA F K SPE sl sv m6 m9 _ _ _ SP SPR6 PR69 SC9' SHZ9 SHW9). }
          assert (PR09 : PRES F SPE m m9) by (eapply presFA_trans; [exact PR06| eapply presFA_weaken; [exact PR69| exact WVF]]).
          eapply IK.implMDA_mono; [| intros r st' RNG' ms' PO; eapply vpost_earlierAU; [exact PR09| exact PO]].
          eapply (obj_unsuppAU F K SPE RNG d5 st m9 sl sv slot kind lo hi wn
                    (wz WO.AU_TR_VOBS) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR9 fc9);
            [ exact SP | exact FP | exact MI9 | exact SPR9 | exact SINV | exact FRM9 | exact SC9
            | clear - LT16 SLR; lia | clear - KLR; lia | exact LOR | exact HIR | exact WNR | exact OB5 | exact NF5 ].
  Qed.
End ProofAU.
