(*                          (                 ,            's assignment of       ; api r2          ASAN+UBSAN, pin            
   82286177, lps         ): D17b/DUAU/Tr2/Sp/AVfr_lib.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AVfr_lib = the ONE
   shared home of the AU VM frame's proof pieces for the six AU_V rows (AU_V1_HEAD .. AU_V6_SUB6) and AU_S06_VOP, under their
   11-15 names, from the 11-15 ASan+UBSan texts (      Both, replay 0): D17b/Both/DUA/Sp/A_fr_V0A.v and A_fr_V1A.v (the Both
   twin edition: the frame record s : trslotsA and sprivA, the closes by ASpClose.frag_closeA in place), template               's
   ASan D17b/DUA/Tr2/Pf/A_Vfr_lib. Each piece is marked with its 11-15 file and lines.
   v1 (this edition; v0          had the first four): vpost_earlierA (A_fr_V0A l.181-189), T_failA (l.413-459), vrd_factsA
   (A_fr_V1A l.370-425), vpc_closeA (l.430-457); the note pieces over             's AU site sites/au/vnote_siteA_r2
   (bdefc16d, the 11-15 A_vsiteA Section VnoteSiteS statement) as the Section hypothesis vnote_siteA_r2: sp_vnoteA (11-15
   Both A_spvnA.v l.88-145, the AU callee-saved words), T_noteA (the 11-15 Orig A_fr_V0A.v T_noteA's WAY form, as
                 's ASan A_Vfr_lib: the Both T_note_failA / T_note_cmpA are its instances, with the way from the note's return
   address to the join / the fail tail as the premise WAY), T_shortA (Both l.523-588, from AVStmts.A_V_NOTE_FAIL
   target_run+0x254c; its two machine steps and +0x2554's j are walked inside); the D-level bind helpers implMDA_bindDV /
   implMDA_bind_retV / implMDA_bind_assocV over the AU ImplA (Both l.71-121). A_spvnA's fpAk / fptr are
   AFpZoneA.fpA_fpk_minv / AFpZone.fpk_trans; sprivA_presFA's AU side conditions use ASpClose.afrag_openA's VF fact.
   r2 changes (counted, nothing else):
   - module paths: the r2 AU vocabulary D17b/DUAU/{AddrAU, DAUImg} and D17b/DUAU/Tr2/{ArmStmtA, ASpFrame, ASpInv, ASpFrags,
     SpineStmtA, ShadowA, StackA, ShadowWrA, LayoutA, StdioFilesA, RTlsA, AsanW, D6A}, the kits D17b/DUAU/Tr2/Sp/{ASpPres,
     A_minvA, ASpKit, ASpClose, ArmReadA}, D17b/DU/Tr2/{PSpFrame, PSpInv} for D17b/DU/Sp/{USpFrame, USpInv};
   - NOT restated (   ), imported: vpostA = AVStmts.vpostA (the AU_V rows' own post: the AU register file lregsA with s2 s3 s4
     s6 s9 free, the flags without a status argument); the fail tail's walk =              's AU_S06_VOP_wH.AU_tr_VF
     (D17b/DUAU/Tr2/Pf, e45c5c0a; over its aur file, ASpInv.lregsA by lregsA_aur);
   - T_failA's register file is the AU lregsA (11-15 Both: x20 x21 x24 free), its fail tail AVStmts.A_V_TFAIL
     (target_run+0x2788, = AU_S06_VOP_wH.AU_TR_VF);
   - AFpkTacA's fprf (no AU twin) is AsanW.AFpZone.fpk_refl;
   - Section hypotheses: ONLY those the pieces use (frag_closeA's: LR_FRAME, LR_VM, the 11-15 A_fr_V0A.v l.140-147 librep
     laws, and v2: LAWS : sites/au/AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA, whose fields al_gs_frame / al_aci_file /
     al_aci_buf are the 11-15 GS_FRAME / ACI_FILE / ACI_BUF of l.148-159, Let-bound under those names); the callee contracts (VSN, FWR, FREL, RTMS, HSM0, HSM, FFLAG, GS_SHO and
     the other ACI hypotheses) were A_vsiteA's proof's, which the AU vnote site statement replaces.
   v3 (ADDITIVE,                    after the     's                  ; supersedes v2         , every v2 statement and
   proof unchanged): sp_vnoteXA / T_noteXA, the s5-free forms of sp_vnoteA / T_noteA (statement by               for
   the AU obj arm; see their comment).
   v4 (ADDITIVE,                   ,     one home; supersedes v3         , every v3 statement and proof unchanged):
   implMDA_bind_evalAU / implMDA_pure_bindAU in Section PureV, the AU-ImplA pure-bind evaluators the AU_V rows cite.
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpClose.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmReadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA DslPrimD DslRunD DslRunDFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA ArmStmtA ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AVStmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA AFpZoneA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 vnote_siteA_r2.   (* v1: the AU vnote site *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.   (* v2: LAWS *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_S06_VOP_wH.   (* AU_tr_VF, lregsA_aur, vfail_vmc *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint zstep (T_shortA's two steps) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Module UU8 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.
Module WH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_S06_VOP_wH.
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.
Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.
Module IA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.
Module IK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.
#[local] Abbreviation MDA B := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj B).

(* ------------------------------------------------------------------ *)
(** ** v1: the D-level bind helpers over the AU ImplA (11-15 Both A_fr_V0A.v l.71-121's implMDA_bindDV / implMDA_bind_retV /
    implMDA_bind_assocV, carried; the ASan copies, A_Vchk_lib's, are over the ASan ImplA) *)
(* ------------------------------------------------------------------ *)
Section PureV.
  Context {rc : runConstT}.
  Lemma implMDA_bindDV : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    IA.implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> IA.implMDA RNG' (f a d') s' Q ms') ->
    IA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD.
    eapply IK.implMDA_bind; [exact H|]. intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma implMDA_bind_retV : forall {A B} RNG (a : A) (k : A -> MDA B) (d : DS) s Q ms,
    IA.implMDA RNG (k a d) s Q ms ->
    IA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a) k d) s Q ms.
  Proof. intros A B RNG a k d s Q ms H. exact H. Qed.
  Lemma implMDA_bind_assocV : forall {A B C} RNG (m0 : MDA A) (g : A -> MDA B) (f : B -> MDA C) (d : DS) s Q ms,
    IA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD m0
                      (fun a => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (g a) f) d) s Q ms ->
    IA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD m0 g) f d) s Q ms.
  Proof.
    intros A B C RNG m0 g f d s Q ms H.
    unfold IA.implMDA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD, Monad.mbind, ebind in *.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.MonadF.implF_bind_assoc.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.MonadF.implF_bind_cong; [| exact H].
    intros [|[[a d'] s']] RNG' ms'; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ITree.bind fst snd]; intros H'; exact H'.
  Qed.
  (** v4 (                  ,     one home; ADDITIVE): a pure MD step evaluated pointwise, and a pure head, over the AU
      ImplA (the ASan A_Vchk_lib's implMDA_bind_evalA / implMDA_pure_bindV, same proofs; first written in my
      AU_V2_SUB0_proof         , copied by          's AU_V6_SUB6). No functional extensionality *)
  Lemma implMDA_bind_evalAU : forall {A B} RNG (m0 : MDA A) (k : A -> MDA B) (d : DS) (a : A) (d' : DS) st Q ms,
    m0 d st = Monad.mret (a, d') st -> IA.implMDA RNG (k a d') st Q ms ->
    IA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD m0 k d) st Q ms.
  Proof.
    intros A B RNG m0 k d a d' st Q ms E H.
    unfold IA.implMDA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD, Monad.mbind in *. rewrite E.
    cbn [Monad.mret ebind fst snd]. exact H.
  Qed.
  Lemma implMDA_pure_bindAU : forall {A B} RNG (f : DS -> A * DS) (k : A -> MDA B) (d : DS) s Q ms,
    IA.implMDA RNG (k (fst (f d)) (snd (f d))) s Q ms ->
    IA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.pureD f) k d) s Q ms.
  Proof.
    intros A B RNG f k d s Q ms H.
    eapply (implMDA_bind_evalAU RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.pureD f) k d (fst (f d)) (snd (f d)) s); [| exact H].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.pureD, Monad.mret. destruct (f d) as [a d']. reflexivity.
  Qed.
End PureV.

Section FrVAU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation MINV := (MemInvA librep hp AI glob_shzA).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFA F SPE)).
  #[local] Abbreviation VPOST := (AVStmts.vpostA librep hp AI glob_shzA).
  (* frag_closeA's frame laws (11-15 A_fr_V0A.v l.140-152, l.158-159), word for word over the AU vocabulary *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  (* v2 (                  ): the image laws as ONE hypothesis, the AU LAWS record (sites/au/AsanLawsA_r2; its fields
     al_gs_frame / al_aci_file / al_aci_buf are the 11-15 GS_FRAME / ACI_FILE / ACI_BUF, word for word); the old names are
     Let-bound so the proofs read as before *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Let GS_FRAME := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame AI glob_shzA LAWS.
  Let ACI_FILE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file AI glob_shzA LAWS.
  Let ACI_BUF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf AI glob_shzA LAWS.

  (* ------------------------------------------------------------------ *)
  (** ** vpost_earlierA (11-15 A_fr_V0A.v l.181-189) *)
  (* ------------------------------------------------------------------ *)
  Lemma vpost_earlierA : forall F K SPE RNG s sv m0 m r st' RNG' ms',
    PRES F SPE m0 m -> VPOST F K SPE RNG s sv m r st' RNG' ms' -> VPOST F K SPE RNG s sv m0 r st' RNG' ms'.
  Proof.
    intros F K SPE RNG s sv m0 m r st' RNG' ms' PR (LE & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18
      & y19 & y20 & y22 & y25 & y28 & y29 & y30 & y31 & FR' & fc' & m' & s' & E & H1 & H2 & H3 & H4 & H5 & H6 & H7).
    split; [exact LE|].
    exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y22, y25, y28, y29, y30, y31, FR', fc', m', s'.
    repeat (split; [assumption|]). split; [eapply presFA_trans; [exact PR| exact H5]|]. split; [exact H6| exact H7].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** T_failA (11-15 A_fr_V0A.v l.413-459): chk_fail on the fail tail target_run+0x2788, then the join *)
  (* ------------------------------------------------------------------ *)
  Lemma T_failA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (s : trslotsA) (sv : svregs)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivA F SPE s sv m -> slots_invA F K s ->
    d_n_fail d + 1 < 2^63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_fail d) st
      (VPOST F K SPE RNG s sv m)
      (MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31) FR (wz AVStmts.A_V_TFAIL)
          fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV NF FRM.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E18 & E19 & _).
    pose proof (vw_n_fail _ WF) as RFAIL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_fail, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.modifyD.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret.
    rewrite (WH.lregsA_aur F SPE).
    change (wz AVStmts.A_V_TFAIL) with (wz WH.AU_TR_VF).
    eapply (WH.AU_tr_VF RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F) c m FR fc);
      [ exact VIM
      | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
      | rewrite E19; clear - NF; lia
      | exact V | exact WFC | exact MEMI | exact FP6 | ].
    intros m1 y10 V1 MU1 WM1 MI1. apply ExecF.evtF_done.
    set (d2 := sd_failed (sd_n_fail d (d_n_fail d + 1)) true).
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [| exact I].
      clear - VF. unfold V_A, A_V_OFF in *. lia. }
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (WH.vfail_vmc c)).
    { clear - REL. subst d2. unfold WH.vfail_vmc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U_S06_VOP_wH.fail_vmc.
      vm_rel_fromA REL. }
    assert (WF2 : vm_wf d2).
    { assert (C2 : 0 <= d_n_fail d + 1 < 2^63) by (clear - RFAIL NF; lia).
      clear - WF C2. subst d2. destruct WF; constructor; dvcbnA; try assumption; lia. }
    assert (CL : MINV F RNG d2 st m1 /\ sprivA F SPE s sv m1 /\ PRES F SPE m m1).
    { eapply (frag_closeA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d2 st m m1 s sv
                c (WH.vfail_vmc c) LA LBL errv _ (ac_sp F) SP MO SPR MU1 WM1 MI1 ST1);
        [ constructor; [left; cbn; clear - VF; unfold A_V_SIZE; lia| constructor]
        | clear - ALS; unfold ARM_STACK_A in *; lia | clear - ES1; lia | exact V1 | exact REL2 | exact WF2
        | reflexivity | reflexivity
        | subst d2; dvcbnA; reflexivity.. ]. }
    destruct CL as (CL1 & CL2 & CL3).
    split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl|].
    exists x1, x5, x6, x7, y10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x22, x25, x28, x29, x30, x31, FR, fc, m1, s.
    split; [rewrite (WH.lregsA_aur F SPE); reflexivity|]. split; [exact FRM|]. split; [exact CL1|]. split; [exact CL2|].
    split; [exact SINV|]. split; [exact CL3|]. split; [intros af H; exact H| reflexivity].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** vrd_factsA (11-15 A_fr_V1A.v l.370-425): a VM read's premises from the invariant *)
  (* ------------------------------------------------------------------ *)
  Lemma vrd_factsA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) (c : vmc),
    spctx_okA F K SPE -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d st m c -> 0 < zlength (d_prog d) ->
    vmc_wf c /\ UU8.u8_pre (V_A F) c (to_bytes (d_prog d)) /\ u8ro psegs m (mv_prog c) (to_bytes (d_prog d))
    /\ shbase_ok psegs m /\ shz0 psegs m (V_A F) VSIZE /\ shz psegs m (mv_prog c) (mv_prog_len c)
    /\ amem_rng (V_A F) VSIZE /\ amem_rng (mv_prog c) (mv_prog_len c) /\ AddrAU.img_hi <= V_A F /\ 0 < mv_prog_len c
    /\ mv_prog c + mv_prog_len c <= ac_lo F
    /\ ExecF.rng RNG (mv_prog c) (mv_prog_len c)
    /\ ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))
    /\ shz0 psegs m (mv_prog c) (mv_prog_len c).
  Proof.
    intros F K SPE RNG d st m c SP FP MC PLP.
    pose proof SP as (AOK & _).
    pose proof (ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG d st m c (actx_okA_site F AOK) MC PLP)
      as (WFC & PRE & PB & SHB0 & SZV & SZP & RV & RP & VIM & PL).
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof SP as (_ & _ & _ & _ & _ & _ & _ & _ & BUF1 & BUF2 & BUF3 & BSZ & BM8 & FB1 & FB2 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & _).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & _).
    pose proof REL as (E1 & E2 & _).
    pose proof (@ATOP_lo _) as AL. pose proof (@ATOP_hi _) as AH.
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN.
    (* the input buffer's block *)
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk Ab (Ab + nb) /\ Ab + nb <= ATOP /\ Ab mod 16 = 0
                   /\ ExecF.rng RNG Ab nb
                   /\ ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad Ab)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (nb + 7))
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m Ab nb).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                       (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH)
        as (NB & (ABK & N0 & ATP & A16) & BRNG & BSRNG & ASH & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl (conj ABK (conj ATP (conj A16 (conj BRNG (conj BSRNG ASH))))))). }
    destruct BUFF as (Ab & nb & EAb & Enb & ABK & ATP & A16 & BRNG & BSRNG & ASH).
    rewrite EAb in BUF1, BUF3, IB1, IB3. rewrite Enb in BUF3, BSZ, BM8, IB3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
    unfold Prelim.zlength in CUR, PLEN, BUF2, BUF3, IB2, IB3, E2, PLP.
    split; [exact WFC|]. split; [exact PRE|]. split; [exact PB|]. split; [exact SHB0|]. split; [exact SZV|].
    split; [exact SZP|]. split; [exact RV|]. split; [exact RP|]. split; [exact VIM|]. split; [exact PL|].
    split; [rewrite E1, E2; clear - BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK ALO AL AH; lia|].
    split.
    { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BRNG| clear - BUF1 BUF2 BUF3 IB1 IB2 IB3 PLEN; lia]. }
    split.
    { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BSRNG|].
      clear - ABK A16 BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP PLEN BSZ BM8 CUR PLP.
      rewrite nshz_val by lia. rewrite shadow_of_div.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    rewrite E1, E2. clear - ASH ABK A16 BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP PLEN BSZ BM8 CUR PLP AL AH.
    eapply (shz0_of_ablock_full psegs m Ab nb); [exact ASH| lia| lia| Z.div_mod_to_equations; lia| exact BM8| lia| lia| lia].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** vpc_closeA (11-15 A_fr_V1A.v l.430-457): the invariant after a walk that moved V.pc and wrote below sp *)
  (* ------------------------------------------------------------------ *)
  Lemma vpc_closeA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m m' : mem)
      (s : trslotsA) (sv : svregs) (c : vmc) LA LBL errv (p' W : Z),
    spctx_okA F K SPE -> MemInvAo librep hp AI glob_shzA F RNG d st m c LA LBL errv -> sprivA F SPE s sv m ->
    d_pc d <= p' <= d_fe d -> 0 <= W <= 65536 ->
    VAT psegs m' (V_A F) (set_pc c p') -> munch [(V_A F + 16, V_A F + 24); (ac_sp F - W, ac_sp F)] m m' ->
    wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    MINV F RNG (sd_pc d p') st m' /\ sprivA F SPE s sv m' /\ PRES F SPE m m'.
  Proof.
    intros F K SPE RNG d st m m' s sv c LA LBL errv p' W SP MO SPR PP WB V1 MU1 WM1 MI1 ST1.
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & _).
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF in *; lia).
    eapply (frag_closeA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d _ st m m' s sv
              c (set_pc c p') LA LBL errv _ (ac_sp F - W) SP MO SPR MU1 WM1 MI1 ST1);
      [ constructor; [left; cbn; clear - VF; unfold A_V_SIZE; lia| constructor; [right; cbn; clear - WB; lia| constructor]]
      | clear - ALS WB; unfold ARM_STACK_A in *; lia | clear - WB; lia | exact V1
      | clear - REL; vm_rel_fromA REL
      | clear - WF PP; destruct WF; constructor; dvcbnA; try assumption; lia
      | reflexivity.. ].
  Qed.

  (* ================================================================== *)
  (** ** v1: the note pieces, over the AU dsl_vnote site (            's sites/au/vnote_siteA_r2          = the 11-15 Both
      A_vsiteA.v Section VnoteSiteS statement), a Section hypothesis named as the site says *)
  (* ================================================================== *)
  Hypothesis vnote_siteA_r2 :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.vnote_siteA_r2.vnote_siteA_r2_stmt librep hp AI glob_shzA.

  (** sp_vnoteA (11-15 Both A_spvnA.v l.88-145): dsl_vnote called from target_run at [sp], its callee-saved registers the
      AU lregsA's (s5 = the fake frame + 160, s7 = its shadow, s8 = 1, s10 = V, s11 = V + 576; s2 s3 s4 s6 s9 free) *)
  Lemma sp_vnoteA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint)
      (d : DS) (st : PStateA) (m : mem) (s : trslotsA) (sv : svregs) (c : vmc) (fmt line : list Z) (args : list PL.parg)
      (A sp : Z) (stw : list word)
      (x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d st m c -> sprivA F SPE s sv m ->
    ac_sp F - ARM_STACK_A + NS.NOTE_STACK_A <= sp -> sp + 8 * zlength stw <= ac_sp F -> sp mod 16 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m sp (u64s stw) ->
    NS.fmt_staticA A fmt = true -> NS.args_staticA ([x12; x13; x14; x15; x16; x17] ++ stw) args ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.renders fmt args line ->
    PL.fp_calls (length fmt) fmt args = [] ->
    1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
    d_out_bytes d + 239 < 2^63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    IA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote psa_so set_so_psa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz line d) st
      (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
         /\ exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
              ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz SPE) (wz (ac_s1 F)) a0 a1 a2 a3 a4 a5 a6 a7
                            x18 x19 x20 (wz (ac_fr F + 160)) x22 (wz (shadow_of (ac_fr F))) (wz 1) x25 (wz (V_A F))
                            (wz (V_A F + 576)) t3 t4 t5 t6)
                       FR' (ret_pc x1) fc' None m' (seg_rom psegs)
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' /\ snd r = NS.vnote_dA false line d
              /\ MINV F RNG' (snd r) st' m' /\ sprivA F SPE s sv m' /\ PRES F SPE m m')
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz SPE) (wz (ac_s1 F)) (wz (V_A F)) (wz A)
               x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (ac_fr F + 160)) x22 (wz (shadow_of (ac_fr F))) (wz 1) x25
               (wz (V_A F)) (wz (V_A F + 576)) x28 x29 x30 x31)
          FR (wz AddrAU.f_dsl_vnote) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m s sv c fmt line args A sp stw x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30
      x31 FR fc SP FP MC SPR SPL SPH SP16 BYS FMTS ARGS REN FPC LL BY OBR FRM.
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF3b & _).
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & TS32).
    (* AU: the fake frame below the run's stack (ASpClose.afrag_openA's VF) *)
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF in *; lia).
    eapply IK.implMDA_mono.
    { exact (vnote_siteA_r2 F RNG d st m c fmt line args A sp stw
               x1 x5 x6 x7 (wz SPE) (wz (ac_s1 F)) x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (ac_fr F + 160)) x22
               (wz (shadow_of (ac_fr F))) (wz 1) x25 (wz (V_A F)) (wz (V_A F + 576)) x28 x29 x30 x31 FR fc
               (actx_okA_site F AOK) FP MC SMF0 SMF3 SPL SPH SP16 BYS FMTS ARGS REN FPC LL BY OBR FRM). }
    cbv beta. intros [[] d3] st3 RNG3 ms3 (LE3 & PO).
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & EMS & FRM3 & ED3
                    & MI3 & PR3 & MUN3 & WMN3 & KP3).
    split; [exact LE3|].
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR3, fc3, m3.
    split; [exact EMS|]. split; [exact FRM3|]. split; [exact ED3|]. split; [eexists; exact MI3|].
    split.
    - clear - SPR PR3 FK5 FR32 FKF ALO ALS ES1 A32 ESP TS TS32 SAB AB47 AL VF.
      eapply (sprivA_presFA AI F SPE s sv m m3 SPR PR3 FK5 FR32); unfold A_TR_REAL, ARM_STACK_A in *; lia.
    - eapply presFA_weaken; [exact PR3|]. intros a Ha. unfold winFA. right. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Ha.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. lia.
  Qed.

  (** T_noteA (the 11-15 Orig A_fr_V0A.v T_noteA's WAY form, as               's ASan A_Vfr_lib; the Both edition splits it
      into T_note_failA / T_note_cmpA by its five compare sites, which the AU code does not share): a line by dsl_vnote at
      [sp] with [stw] stacked words and return address [rt]; then "ok -> the join, else chk_fail". The way from [rt] to the
      join (ok) or the fail tail (not ok) is the premise [WAY] (an arm's compare site, or the short line's j the fail tail) *)
  Lemma T_noteA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (s : trslotsA) (sv : svregs) (c : vmc) (fmt line : list Z) (args : list PL.parg) (A sp rt : Z) (stw : list word) (ok : bool)
      (x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d st m c -> sprivA F SPE s sv m ->
    slots_invA F K s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    ac_sp F - ARM_STACK_A + NS.NOTE_STACK_A <= sp -> sp + 8 * zlength stw <= ac_sp F -> sp mod 16 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m sp (u64s stw) ->
    NS.fmt_staticA A fmt = true -> NS.args_staticA ([x12; x13; x14; x15; x16; x17] ++ stw) args ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.renders fmt args line ->
    PL.fp_calls (length fmt) fmt args = [] ->
    1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
    d_out_bytes d + 239 < 2^63 -> d_n_fail d + 1 < 2^63 ->
    ret_pc (wz rt) = wz rt ->
    (forall (RNG' : footprint) (m' : mem) (FR' : bvmap 5 word) (fc' : bv 32)
            (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Q' : machine_state -> Prop),
       fpA F RNG' -> sprivA F SPE s sv m' ->
       (forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31 : word),
          Q' (MS (lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31)
                 FR' (wz (if ok then A_TR_JOIN else AVStmts.A_V_TFAIL)) fc' None m' (seg_rom psegs))) ->
       ExecF.evtF psegs RNG' Q'
         (MS (mkR (wz rt) (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz SPE) (wz (ac_s1 F)) a0 a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 (wz (ac_fr F + 160)) x22 (wz (shadow_of (ac_fr F))) (wz 1) x25 (wz (V_A F)) (wz (V_A F + 576))
                  t3 t4 t5 t6)
             FR' (wz rt) fc' None m' (seg_rom psegs))) ->
    IA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote psa_so set_so_psa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz line)
            (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret ok))
         (fun ok : bool => if ok then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret tt
                           else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_fail) d) st
      (VPOST F K SPE RNG s sv m)
      (MS (mkR (wz rt) (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz SPE) (wz (ac_s1 F)) (wz (V_A F)) (wz A)
               x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (ac_fr F + 160)) x22 (wz (shadow_of (ac_fr F))) (wz 1) x25
               (wz (V_A F)) (wz (V_A F + 576)) x28 x29 x30 x31)
          FR (wz AddrAU.f_dsl_vnote) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m s sv c fmt line args A sp rt stw ok
      x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MC SPR SINV FRM SPL SPH SP16 BYS FMTS ARGS REN FPC LL BY OBR NF RTE WAY.
    pose proof SP as (AOK & _).
    apply implMDA_bind_assocV.
    eapply implMDA_bindDV.
    { exact (sp_vnoteA F K SPE RNG d st m s sv c fmt line args A sp stw
               (wz rt) x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
               SP FP MC SPR SPL SPH SP16 BYS FMTS ARGS REN FPC LL BY OBR FRM). }
    cbv beta. intros [] d3 st3 RNG3 ms3 (LE3 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
                                         & FR3 & fc3 & m3 & EMS & FRM3 & ED3 & MI3 & SPR3 & PR3).
    subst ms3. cbn [snd] in ED3, MI3. subst d3.
    rewrite RTE.
    cbv beta. apply implMDA_bind_retV.
    assert (FP3' : fpA F RNG3)
      by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minv AI librep hp glob_shzA);
          [exact AOK| exact MI3| exact LE3| exact FP]).
    destruct ok; cbv beta iota.
    - (* ok: the join *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_retD.
      eapply ExecF.evtF_mono.
      { eapply (WAY RNG3 m3 FR3 fc3 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                  (fun ms => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31 : word),
                     ms = MS (lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31)
                             FR3 (wz A_TR_JOIN) fc3 None m3 (seg_rom psegs)));
          [exact FP3'| exact SPR3|].
        intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31.
        exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y22, y25, y28, y29, y30, y31. reflexivity. }
      cbv beta. intros ms (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y20 & y22 & y25
                           & y28 & y29 & y30 & y31 & ->).
      split; [exact LE3|].
      exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y22, y25, y28, y29, y30, y31, FR3, fc3, m3, s.
      split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. split; [exact SINV|].
      split; [exact PR3|]. split; [intros af H; exact H| reflexivity].
    - (* not ok: the fail tail *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply ExecF.evtF_mono.
      { eapply (WAY RNG3 m3 FR3 fc3 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                  (fun ms => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31 : word),
                     ms = MS (lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31)
                             FR3 (wz AVStmts.A_V_TFAIL) fc3 None m3 (seg_rom psegs)));
          [exact FP3'| exact SPR3|].
        intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31.
        exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y22, y25, y28, y29, y30, y31. reflexivity. }
      cbv beta. intros ms (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y20 & y22 & y25
                           & y28 & y29 & y30 & y31 & ->).
      eapply IK.implMDA_mono.
      { eapply (T_failA F K SPE RNG3 _ st3 m3 s sv y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31
                  FR3 fc3).
        - exact SP.
        - exact FP3'.
        - exact MI3.
        - exact SPR3.
        - exact SINV.
        - unfold NS.vnote_dA. destruct (d_terse d); [| destruct (262144 <? _)]; cbn; exact NF.
        - exact FRM3. }
      intros r s' RNG'' ms' PO. destruct PO as (LE' & PO).
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact LE3| exact LE']|].
      destruct PO as (z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z19 & z20 & z22 & z25 & z28 & z29
                      & z30 & z31 & FR' & fc' & m' & s'' & E & H1 & H2 & H3 & H4 & H5 & H6 & H7).
      exists z1, z5, z6, z7, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z22, z25, z28, z29, z30, z31, FR', fc', m', s''.
      repeat (split; [assumption|]). split; [eapply presFA_trans; [exact PR3| exact H5]|]. split; [exact H6| exact H7].
  Qed.

  (* ================================================================== *)
  (** ** v3 (                   after the     's            of       ; ADDITIVE; statement by                     ):
      sp_vnoteXA / T_noteXA = sp_vnoteA / T_noteA with s5 FREE: one more word x21 (between x20 and x22) in place of
      (wz (ac_fr F + 160)) in the call state and in the post's (sp_vnoteXA) / the way's (T_noteXA) start state. The AU
      obj arm keeps the object kind in s5 across dsl_vnote and restores s5 later (ld s5,368(s1)). The AU note site leaves
      x21 free. sp_vnoteA / T_noteA are these at x21 := wz (ac_fr F + 160); no earlier statement changes *)
  (* ================================================================== *)
  Lemma sp_vnoteXA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint)
      (d : DS) (st : PStateA) (m : mem) (s : trslotsA) (sv : svregs) (c : vmc) (fmt line : list Z) (args : list PL.parg)
      (A sp : Z) (stw : list word)
      (x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d st m c -> sprivA F SPE s sv m ->
    ac_sp F - ARM_STACK_A + NS.NOTE_STACK_A <= sp -> sp + 8 * zlength stw <= ac_sp F -> sp mod 16 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m sp (u64s stw) ->
    NS.fmt_staticA A fmt = true -> NS.args_staticA ([x12; x13; x14; x15; x16; x17] ++ stw) args ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.renders fmt args line ->
    PL.fp_calls (length fmt) fmt args = [] ->
    1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
    d_out_bytes d + 239 < 2^63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    IA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote psa_so set_so_psa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz line d) st
      (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
         /\ exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
              ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz SPE) (wz (ac_s1 F)) a0 a1 a2 a3 a4 a5 a6 a7
                            x18 x19 x20 x21 x22 (wz (shadow_of (ac_fr F))) (wz 1) x25 (wz (V_A F))
                            (wz (V_A F + 576)) t3 t4 t5 t6)
                       FR' (ret_pc x1) fc' None m' (seg_rom psegs)
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' /\ snd r = NS.vnote_dA false line d
              /\ MINV F RNG' (snd r) st' m' /\ sprivA F SPE s sv m' /\ PRES F SPE m m')
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz SPE) (wz (ac_s1 F)) (wz (V_A F)) (wz A)
               x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz (shadow_of (ac_fr F))) (wz 1) x25
               (wz (V_A F)) (wz (V_A F + 576)) x28 x29 x30 x31)
          FR (wz AddrAU.f_dsl_vnote) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m s sv c fmt line args A sp stw x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29
      x30 x31 FR fc SP FP MC SPR SPL SPH SP16 BYS FMTS ARGS REN FPC LL BY OBR FRM.
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF3b & _).
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & TS32).
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF in *; lia).
    eapply IK.implMDA_mono.
    { exact (vnote_siteA_r2 F RNG d st m c fmt line args A sp stw
               x1 x5 x6 x7 (wz SPE) (wz (ac_s1 F)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
               (wz (shadow_of (ac_fr F))) (wz 1) x25 (wz (V_A F)) (wz (V_A F + 576)) x28 x29 x30 x31 FR fc
               (actx_okA_site F AOK) FP MC SMF0 SMF3 SPL SPH SP16 BYS FMTS ARGS REN FPC LL BY OBR FRM). }
    cbv beta. intros [[] d3] st3 RNG3 ms3 (LE3 & PO).
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & EMS & FRM3 & ED3
                    & MI3 & PR3 & MUN3 & WMN3 & KP3).
    split; [exact LE3|].
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR3, fc3, m3.
    split; [exact EMS|]. split; [exact FRM3|]. split; [exact ED3|]. split; [eexists; exact MI3|].
    split.
    - clear - SPR PR3 FK5 FR32 FKF ALO ALS ES1 A32 ESP TS TS32 SAB AB47 AL VF.
      eapply (sprivA_presFA AI F SPE s sv m m3 SPR PR3 FK5 FR32); unfold A_TR_REAL, ARM_STACK_A in *; lia.
    - eapply presFA_weaken; [exact PR3|]. intros a Ha. unfold winFA. right. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Ha.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. lia.
  Qed.

  Lemma T_noteXA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (s : trslotsA) (sv : svregs) (c : vmc) (fmt line : list Z) (args : list PL.parg) (A sp rt : Z) (stw : list word) (ok : bool)
      (x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d st m c -> sprivA F SPE s sv m ->
    slots_invA F K s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    ac_sp F - ARM_STACK_A + NS.NOTE_STACK_A <= sp -> sp + 8 * zlength stw <= ac_sp F -> sp mod 16 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m sp (u64s stw) ->
    NS.fmt_staticA A fmt = true -> NS.args_staticA ([x12; x13; x14; x15; x16; x17] ++ stw) args ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.renders fmt args line ->
    PL.fp_calls (length fmt) fmt args = [] ->
    1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
    d_out_bytes d + 239 < 2^63 -> d_n_fail d + 1 < 2^63 ->
    ret_pc (wz rt) = wz rt ->
    (forall (RNG' : footprint) (m' : mem) (FR' : bvmap 5 word) (fc' : bv 32)
            (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Q' : machine_state -> Prop),
       fpA F RNG' -> sprivA F SPE s sv m' ->
       (forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31 : word),
          Q' (MS (lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31)
                 FR' (wz (if ok then A_TR_JOIN else AVStmts.A_V_TFAIL)) fc' None m' (seg_rom psegs))) ->
       ExecF.evtF psegs RNG' Q'
         (MS (mkR (wz rt) (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz SPE) (wz (ac_s1 F)) a0 a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 (wz (shadow_of (ac_fr F))) (wz 1) x25 (wz (V_A F)) (wz (V_A F + 576))
                  t3 t4 t5 t6)
             FR' (wz rt) fc' None m' (seg_rom psegs))) ->
    IA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote psa_so set_so_psa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz line)
            (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret ok))
         (fun ok : bool => if ok then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret tt
                           else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_fail) d) st
      (VPOST F K SPE RNG s sv m)
      (MS (mkR (wz rt) (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz SPE) (wz (ac_s1 F)) (wz (V_A F)) (wz A)
               x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz (shadow_of (ac_fr F))) (wz 1) x25
               (wz (V_A F)) (wz (V_A F + 576)) x28 x29 x30 x31)
          FR (wz AddrAU.f_dsl_vnote) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m s sv c fmt line args A sp rt stw ok
      x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MC SPR SINV FRM SPL SPH SP16 BYS FMTS ARGS REN FPC LL BY OBR NF RTE WAY.
    pose proof SP as (AOK & _).
    apply implMDA_bind_assocV.
    eapply implMDA_bindDV.
    { exact (sp_vnoteXA F K SPE RNG d st m s sv c fmt line args A sp stw
               (wz rt) x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x28 x29 x30 x31 FR fc
               SP FP MC SPR SPL SPH SP16 BYS FMTS ARGS REN FPC LL BY OBR FRM). }
    cbv beta. intros [] d3 st3 RNG3 ms3 (LE3 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
                                         & FR3 & fc3 & m3 & EMS & FRM3 & ED3 & MI3 & SPR3 & PR3).
    subst ms3. cbn [snd] in ED3, MI3. subst d3.
    rewrite RTE.
    cbv beta. apply implMDA_bind_retV.
    assert (FP3' : fpA F RNG3)
      by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minv AI librep hp glob_shzA);
          [exact AOK| exact MI3| exact LE3| exact FP]).
    destruct ok; cbv beta iota.
    - (* ok: the join *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_retD.
      eapply ExecF.evtF_mono.
      { eapply (WAY RNG3 m3 FR3 fc3 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                  (fun ms => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31 : word),
                     ms = MS (lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31)
                             FR3 (wz A_TR_JOIN) fc3 None m3 (seg_rom psegs)));
          [exact FP3'| exact SPR3|].
        intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31.
        exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y22, y25, y28, y29, y30, y31. reflexivity. }
      cbv beta. intros ms (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y20 & y22 & y25
                           & y28 & y29 & y30 & y31 & ->).
      split; [exact LE3|].
      exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y22, y25, y28, y29, y30, y31, FR3, fc3, m3, s.
      split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. split; [exact SINV|].
      split; [exact PR3|]. split; [intros af H; exact H| reflexivity].
    - (* not ok: the fail tail *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply ExecF.evtF_mono.
      { eapply (WAY RNG3 m3 FR3 fc3 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                  (fun ms => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31 : word),
                     ms = MS (lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31)
                             FR3 (wz AVStmts.A_V_TFAIL) fc3 None m3 (seg_rom psegs)));
          [exact FP3'| exact SPR3|].
        intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31.
        exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y22, y25, y28, y29, y30, y31. reflexivity. }
      cbv beta. intros ms (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y20 & y22 & y25
                           & y28 & y29 & y30 & y31 & ->).
      eapply IK.implMDA_mono.
      { eapply (T_failA F K SPE RNG3 _ st3 m3 s sv y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31
                  FR3 fc3).
        - exact SP.
        - exact FP3'.
        - exact MI3.
        - exact SPR3.
        - exact SINV.
        - unfold NS.vnote_dA. destruct (d_terse d); [| destruct (262144 <? _)]; cbn; exact NF.
        - exact FRM3. }
      intros r s' RNG'' ms' PO. destruct PO as (LE' & PO).
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact LE3| exact LE']|].
      destruct PO as (z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z19 & z20 & z22 & z25 & z28 & z29
                      & z30 & z31 & FR' & fc' & m' & s'' & E & H1 & H2 & H3 & H4 & H5 & H6 & H7).
      exists z1, z5, z6, z7, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z22, z25, z28, z29, z30, z31, FR', fc', m', s''.
      repeat (split; [assumption|]). split; [eapply presFA_trans; [exact PR3| exact H5]|]. split; [exact H6| exact H7].
  Qed.

  (** T_shortA (11-15 Both A_fr_V0A.v l.523-588): an "expect .. short FAIL" line from the shared short tail
      AVStmts.A_V_NOTE_FAIL (target_run+0x254c: mv a0,s10 ; jal dsl_vnote, ra +0x2554; a1 = the format), then
      +0x2554 j the fail tail and chk_fail. The two steps are walked here (no separate walk lemma) *)
  Lemma T_shortA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (s : trslotsA) (sv : svregs) (c : vmc) (fmt line : list Z) (A : Z)
      (x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d st m c -> sprivA F SPE s sv m ->
    slots_invA F K s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    NS.fmt_staticA A fmt = true ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.renders fmt [] line ->
    PL.fp_calls (length fmt) fmt [] = [] ->
    1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
    d_out_bytes d + 239 < 2^63 -> d_n_fail d + 1 < 2^63 ->
    IA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote psa_so set_so_psa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz line)
            (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret false))
         (fun ok : bool => if ok then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret tt
                           else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_fail) d) st
      (VPOST F K SPE RNG s sv m)
      (MS (lregsA F SPE x1 x5 x6 x7 x10 (wz A) x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
          FR (wz AVStmts.A_V_NOTE_FAIL) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m s sv c fmt line A x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MC SPR SINV FRM FMTS REN FPC LL BY OBR NF.
    pose proof SP as (AOK & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    (* the machine: + 0x254c mv a0,s10 ; jal dsl_vnote (ra + 0x2554) *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    unfold lregsA, AVStmts.A_V_NOTE_FAIL. zstep. zstep. apply ExecF.evtF_done.
    eapply (T_noteA F K SPE RNG d st m s sv c fmt line [] A (ac_sp F) (AddrAU.f_target_run + 0x2554) [] false
              x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc);
      [ exact SP | exact FP | exact MC | exact SPR | exact SINV | exact FRM
      | clear - A32; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia
      | clear - A32; unfold zlength; cbn [length]; lia
      | clear - A32; Z.div_mod_to_equations; lia
      | cbn [u64s]; split; [clear - ALS ALO; pose proof (@ATOP_lo rc); unfold ARM_STACK_A in *; lia|];
        split; [cbn [length Z.of_nat]; clear - AAB AB47; lia|]; intros i Hi; cbn in Hi; clear - Hi; lia
      | exact FMTS | exact I | exact REN | exact FPC | exact LL | exact BY | exact OBR | exact NF
      | apply ret_pc_even; clear; cbn; lia
      | ].
    (* the way: + 0x2554 j the fail tail *)
    intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
    zstep. apply ExecF.evtF_done. unfold AVStmts.A_V_TFAIL.
    exact (HQ (wz (AddrAU.f_target_run + 0x2554)) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x22 x25 t3 t4 t5 t6).
  Qed.
End FrVAU.
