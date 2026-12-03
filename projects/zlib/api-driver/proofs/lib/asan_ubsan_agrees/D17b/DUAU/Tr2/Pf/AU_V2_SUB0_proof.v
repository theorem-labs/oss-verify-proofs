(*                          (                 ; api r2          ASAN+UBSAN, pin                     , lps         ): the PROOF of
   row AU_V2_SUB0 = AVStmts.V_check_stmtA 1 (the VM check "digest", entry AVStmts.A_V_DIGEST = target_run+0x8ac; statement
                        e14c777e). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V2_SUB0_proof.
   Route: the 11-15 ASan+UBSan Both text D17b/Both/DUA/Sp/A_fr_V1A.v C_digestA (     , replay 0), in the r2 AU form:
   - the machine walks: my D17b/DUAU/Tr2/Pf/AU_V2_SUB0_wF (AU_tr_VDG +0x8ac, AU_tr_VSJ +0x2554, AU_tr_VDG1 +0x2738,
     AU_tr_VDG2 +0x2744, AU_tr_VCMP1 +0x30a0); the AU arm reads want by TWO calls of dsl_u32 (no dsl_vop_u64 on AU), each
     over the placed site                           (a Section hypothesis named as the site says);
   - the VM frame pieces: D17b/DUAU/Tr2/Sp/AVfr_lib (                 ,         ): vrd_factsA (the read's premises),
     vpc_closeA (the invariant after each read, window 48), T_noteA (the want/got line and the short line, WAY = the
     compare site / the short line's j), vpost_earlierA, implMDA_bind_assocV;
   - the model's u64 read pointwise by the placed DUA ArmKitM2A (        ) KM.dsl_u64_eval and the value / record of each
     u32 read by KM.u32_simA / KM.u32f_range (image-free; the AU model has the same D-state and PStateA): no function
     equality, so no functional_extensionality;
   - the split: digest_tailAU (from the first read's return, + 0x2738, to the end) and the row theorem (the model's branch,
     the short line, the first read).
   Section hypotheses: AVfr_lib's (LR_FRAME, LR_VM: the 11-15 A_fr_V0A.v l.140-147 librep laws; LAWS: the placed
                         record; vnote_siteA_r2: the AU note site) and the placed site dsl_u32_specA_r2. Nothing else.
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require ArmKitM2A.   (* FIRST: the ASan kit by its full name only *)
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
Import (notations) Stdlib.Strings.String.   (* the string literals of digest_tailAU's line, nothing else *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA ArmStmtA ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AVStmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 vnote_siteA_r2 AsanLawsA_r2 dsl_u32_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_V2_SUB0_wF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require AVfr_lib.   (* LAST: the shared VM-frame pieces *)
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
Module U32 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.
Module PF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.
Module PLN := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.
Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.
Module IA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.
Module IK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.
Module KM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp.ArmKitM2A.
Module VW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V2_SUB0_wF.
Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AVfr_lib.
Module ZA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.

(* ------------------------------------------------------------------ *)
(** ** image-free helpers (11-15 A_fr_V1A.v l.77-133, the digest arm's) *)
(* ------------------------------------------------------------------ *)
Lemma hex_aux_lenAU : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_lenAU : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_lenAU. reflexivity. Qed.

(** the pass / FAIL argument of the want/got line: its slot holds .str.7 / .str.8 (AU_V2_SUB0_wF.au_pf_str) *)
Lemma pf_staticAU : forall ok : bool,
  NS.strs_hasA (bv_unsigned (Z_to_bv 64 (VW.au_pf_str ok))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail ok) = true.
Proof. intros [|]; vm_compute; reflexivity. Qed.

(** the want/got line calls no float conversion, whatever the values *)
Lemma fpc_digestAU : forall (a b : Z) (str : list Z),
  PL.fp_calls (length PF.FMT_expect_digest) PF.FMT_expect_digest [PL.PA_lu a; PL.PA_lu b; PL.PA_s str] = [].
Proof. intros a b str. vm_compute. reflexivity. Qed.

(** the model's u8 / u16 / u32 / u64 reads keep the digest field. Proved by REWRITING with the reads' defining
    equations and the pair projections (no conversion through the nested reads: a [cbn [snd]] there made the kernel
    unfold u32f / u16f / u8f against each other at Qed, 492 s user in build aup1) *)
Lemma fst_pairAU : forall {A B} (a : A) (b : B), fst (a, b) = a.
Proof. reflexivity. Qed.
Lemma snd_pairAU : forall {A B} (a : A) (b : B), snd (a, b) = b.
Proof. reflexivity. Qed.
Lemma u16f_eqAU : forall d : DS,
  KM.u16f d = (fst (KM.u8f d) + 256 * fst (KM.u8f (snd (KM.u8f d))), snd (KM.u8f (snd (KM.u8f d)))).
Proof. intros d. reflexivity. Qed.
Lemma u32f_eqAU : forall d : DS,
  KM.u32f d = (fst (KM.u16f d) + 65536 * fst (KM.u16f (snd (KM.u16f d))), snd (KM.u16f (snd (KM.u16f d)))).
Proof. intros d. reflexivity. Qed.
Lemma u64f_eqAU : forall d : DS,
  KM.u64f d = (fst (KM.u32f d) + 4294967296 * fst (KM.u32f (snd (KM.u32f d))), snd (KM.u32f (snd (KM.u32f d)))).
Proof. intros d. reflexivity. Qed.
Lemma u8f_digestAU : forall d : DS, d_digest (snd (KM.u8f d)) = d_digest d.
Proof. intros d. unfold KM.u8f. destruct (d_fe d <=? d_pc d); reflexivity. Qed.
Lemma u16f_digestAU : forall d : DS, d_digest (snd (KM.u16f d)) = d_digest d.
Proof. intros d. rewrite (u16f_eqAU d), snd_pairAU, !u8f_digestAU. reflexivity. Qed.
Lemma u32f_digestAU : forall d : DS, d_digest (snd (KM.u32f d)) = d_digest d.
Proof. intros d. rewrite (u32f_eqAU d), snd_pairAU, !u16f_digestAU. reflexivity. Qed.
Lemma u64f_digestAU : forall d : DS, d_digest (snd (KM.u64f d)) = d_digest d.
Proof. intros d. rewrite (u64f_eqAU d), snd_pairAU, !u32f_digestAU. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(** ** the D-level helpers over the AU ImplA (the ASan A_Vchk_lib's implMDA_bind_evalA / implMDA_pure_bindV, over
    the AU ImplA, whose implMDA is the same text) *)
(* ------------------------------------------------------------------ *)
Section PureAU.
  Context {rc : runConstT}.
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
End PureAU.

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
  (** the exit path's cells: a Variable of V_check_stmtA, unused by this arm *)
  Variable exit_kitA : mem -> Prop.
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
  (* the placed AU site of dsl_u32 (         ), named as the site says *)
  Hypothesis dsl_u32_specA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u32_specA_r2.dsl_u32_specA_r2_stmt.

  #[local] Abbreviation vrd_factsAU := (AF.vrd_factsA librep hp AI glob_shzA).
  #[local] Abbreviation vpc_closeAU := (AF.vpc_closeA librep hp AI glob_shzA LR_FRAME LR_VM LAWS).
  #[local] Abbreviation T_noteAU := (AF.T_noteA librep hp AI glob_shzA LR_FRAME LR_VM LAWS vnote_siteA_r2).
  #[local] Abbreviation vpost_earlierAU := (AF.vpost_earlierA librep hp AI glob_shzA).

  (** an empty stacked-word list at [ac_sp F] (T_noteA's bytes_at premise, as AVfr_lib.T_shortA proves it) *)
  Local Ltac bys0 ALS ALO AAB AB47 :=
    cbn [u64s]; split; [clear - ALS ALO; pose proof (@ATOP_lo rc); unfold ARM_STACK_A in *; lia|];
    split; [cbn [length Z.of_nat]; clear - AAB AB47; lia|]; intros i Hi; cbn in Hi; clear - Hi; lia.

  (* ------------------------------------------------------------------ *)
  (** ** digest_tailAU: from the first read's return (+ 0x2738, a0 = lo) to the end: the second dsl_u32 (hi), the close,
      the want/got line at dsl_vnote (ra + 0x30a0), the compare (11-15 C_digestA's second half) *)
  (* ------------------------------------------------------------------ *)
  Lemma digest_tailAU : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d1 : DS) (st : PStateA) (m1 : mem)
      (sl : trslotsA) (sv : svregs) (lo want : Z) (d2 : DS)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d1 st m1 -> sprivA F SPE sl sv m1 -> slots_invA F K sl ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    0 <= lo < 2^32 -> 0 < zlength (d_prog d1) ->
    d_out_bytes d1 + 239 < 2^63 -> d_n_fail d1 + 1 < 2^63 ->
    want = lo + 4294967296 * fst (KM.u32f d1) -> d2 = snd (KM.u32f d1) ->
    IA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote psa_so set_so_psa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz
               (DslBytes.s "expect digest want="%string ++ hex16 want ++ DslBytes.s " got="%string ++ hex16 (d_digest d2)
                ++ DslBytes.s " "%string
                ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail (want =? d_digest d2) ++ [10]))
            (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (want =? d_digest d2)))
         KOK d2) st
      (VPOST F K SPE RNG sl sv m1)
      (MS (lregsA F SPE x1 x5 x6 x7 (wz lo) x11 x12 x13 x14 x15 x16 x17 (wz (d_digest d2)) x19 (wz 16) x22 x25 x28 x29 x30 x31)
          FR (wz VW.AU_TR_VDGR1) fc None m1 (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d1 st m1 sl sv lo want d2 x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV FRM RL PLP OB NF EW ED2.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d1 st m1 c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d1 st m1 c)); exists LA, LBL, errv; exact MO).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
    pose proof (vrd_factsAU F K SPE RNG d1 st m1 c SP FP MC PLP)
      as (_ & PRE & PB & SHB0 & SZV & SZP & RVA & RPA & _ & PL0 & PLO & RPG & RPS & _).
    pose proof (KM.u32_simA hp (ac_pay F) (ac_cfg F) d1 c REL WF) as (V1 & R1 & W1 & _ & _ & B1).
    pose proof (KM.u32f_range d1 FB ltac:(clear - CUR; lia)) as (_ & PCR & ES).
    rewrite <- ED2 in R1, W1, PCR, ES.
    assert (EPC : U32.u32_pc c (to_bytes (d_prog d1)) = d_pc d2) by (pose proof R1 as (_ & _ & EP & _); exact EP).
    pose proof (vw_digest _ W1) as GR0.
    assert (WR : 0 <= want < 2^64) by (rewrite EW; clear - RL B1; lia).
    remember (d_digest d2) as got eqn:EGOT.
    assert (GR : 0 <= got < 2^64) by (subst got; exact GR0).
    (* the machine: + 0x2738 mv s3,a0 ; mv a0,s10 ; jal dsl_u32 (ra + 0x2744) *)
    apply ZA.implMDA_prefix.
    apply (VW.AU_tr_VDG1 RNG _ F SPE m1 FR fc).
    eapply ExecF.evtF_cut.
    { unfold lregsA.
      apply (dsl_u32_specA_r2 RNG (ac_sp F) (V_A F) c (to_bytes (d_prog d1)) (ac_lo F) m1 FR fc);
        [ exact V | exact PB | exact MEMI | exact PRE | exact STK
        | clear - ALS; unfold ARM_STACK_A in *; lia
        | clear - ALO; lia
        | right; clear - VF ALS; unfold VSIZE, ARM_STACK_A in *; lia
        | exact PLO | exact PL0 | exact SHB0 | exact SZV | exact SZP | exact RVA | exact RPA | exact VIM
        | eapply ExecF.rng_sub'; [exact FP1| clear - TOP; lia]
        | exact FP3 | exact FP6 | exact FP7 | exact RPG | exact RPS ]. }
    intros ms3 (z1 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3 & ST3 & SHB3 & SZV3 & SZP3).
    rewrite EPC in V3.
    replace (ret_pc (Z_to_bv 64 VW.AU_TR_VDGR2)) with (Z_to_bv 64 VW.AU_TR_VDGR2)
      by (symmetry; apply ret_pc_even; clear; unfold VW.AU_TR_VDGR2; cbn; lia).
    rewrite <- V1.
    (* + 0x2744: want = lo + 2^32 hi; the line's registers; jal dsl_vnote (ra + 0x30a0) *)
    apply (VW.AU_tr_VDG2 RNG _ F SPE lo (fst (KM.u32f d1)) got m3 FR fc); [exact RL| exact B1| exact GR|].
    cbv zeta. rewrite <- EW.
    apply ExecF.evtF_done. cbv beta.
    (* the invariant after the second read *)
    assert (CL : MINV F RNG (sd_pc d1 (d_pc d2)) st m3 /\ sprivA F SPE sl sv m3 /\ PRES F SPE m1 m3).
    { eapply (vpc_closeAU F K SPE RNG d1 st m1 m3 sl sv c LA LBL errv (d_pc d2) 48 SP MO SPR);
        [ clear - PCR; lia | lia | exact V3 | exact MU3 | exact WM3 | exact MI3 | exact ST3 ]. }
    rewrite <- ES in CL. destruct CL as ((c2 & MC2) & SPR3 & PR3).
    assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (rewrite ES; cbn [d_out_bytes sd_pc]; exact OB).
    assert (NF2 : d_n_fail d2 + 1 < 2^63) by (rewrite ES; cbn [d_n_fail sd_pc]; exact NF).
    (* the want/got line, then the compare site + 0x30a0 (s2 = got, s3 = want) *)
    unfold lregsA.
    eapply IK.implMDA_mono.
    { eapply (T_noteAU F K SPE RNG d2 st m3 sl sv c2 PF.FMT_expect_digest _
                [PL.PA_lu want; PL.PA_lu got; PL.PA_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail (want =? got))]
                AddrAU.d_dsl____str__6 (ac_sp F) VW.AU_TR_VCMP1 [] (want =? got)
                x5 x6 x7 (wz want) (wz got) (wz (VW.au_pf_str (want =? got))) z15 z16 z17 (wz got) (wz want) (wz 16)
                x22 x25 x28 x29 x30 x31 FR fc);
        [ exact SP | exact FP | exact MC2 | exact SPR3 | exact SINV | exact FRM
        | clear; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia
        | unfold zlength; cbn [length]; lia
        | clear - A32; Z.div_mod_to_equations; lia
        | bys0 ALS ALO AAB AB47
        | vm_compute; reflexivity
        | cbn [NS.args_staticA NS.arg_staticA app];
          split; [split; [exact WR| apply unsigned_lit; exact WR]|];
          split; [split; [exact GR| apply unsigned_lit; exact GR]|];
          split; [apply pf_staticAU| exact I]
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail;
          apply PLN.line_expect_digest; [exact WR| exact GR]
        | apply fpc_digestAU
        | unfold zlength; rewrite !length_app, !hex16_lenAU;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail;
          destruct (want =? got); cbn [length DslBytes.s]; lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail; destruct (want =? got);
          repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_hex16| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
        | exact OB2 | exact NF2
        | apply ret_pc_even; clear; unfold VW.AU_TR_VCMP1; cbn; lia
        | ].
      intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
      apply (VW.AU_tr_VCMP1 RNG' Q' F SPE want got m' FR' fc' (wz VW.AU_TR_VCMP1) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
               (wz 16) x22 x25 t3 t4 t5 t6); [exact WR| exact GR|].
      apply ExecF.evtF_done.
      exact (HQ (wz VW.AU_TR_VCMP1) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz got) (wz want) (wz 16) x22 x25 t3 t4 t5 t6). }
    intros r s' RNG' ms' PO. eapply vpost_earlierAU; [exact PR3| exact PO].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** the row: V_check_stmtA 1 (11-15 C_digestA's first half: the branch on avail, the short line, the first read) *)
  (* ------------------------------------------------------------------ *)
  Theorem AU_V2_SUB0_proof :
    AVStmts.V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 1.
  Proof.
    unfold AVStmts.V_check_stmtA.
    intros F K SPE RNG d st m sl sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM XK SM2 SM1 PC1 SUB.
    destruct ROOM as (RM1 & RM2 & RM3).
    change (AVStmts.A_V_ENTRY 1) with AVStmts.A_V_DIGEST.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d st m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c)); exists LA, LBL, errv; exact MO).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E24 & _).
    pose proof (vw_cur _ WF) as CUR.
    (* the model: vop_checkD's digest branch *)
    unfold vop_checkD, fr_avail. apply AF.implMDA_bind_assocV. apply implMDA_pure_bindAU. cbv beta zeta. cbn [fst snd].
    unfold DSL_VOP_DIGEST. cbn [Z.eqb Pos.eqb]. cbv iota.
    destruct (Z.le_gt_cases (d_fe d - d_pc d) 7) as [LE7|GT7].
    - (* short: the "expect digest short FAIL" line *)
      replace ((8 <=? Z.to_N (d_fe d - d_pc d))%N) with false by (symmetry; apply N.leb_gt; clear - LE7 CUR; lia).
      cbn [negb]. cbv iota.
      apply ZA.implMDA_prefix.
      apply (VW.AU_tr_VDG RNG _ F SPE c m FR fc);
        [ exact VIM
        | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
        | exact V | exact WFC | rewrite E3, E5; clear - CUR; lia | exact FP6 | | ].
      2:{ intros GT. exfalso. rewrite E3, E5 in GT. clear - LE7 GT. lia. }
      intros _. apply ExecF.evtF_done. cbv beta.
      unfold lregsA.
      eapply (T_noteAU F K SPE RNG d st m sl sv c PF.FMT_expect_digest_short _ [] AddrAU.d_dsl____str__5 (ac_sp F)
                VW.AU_TR_VSJ [] false x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 (wz 16) x22 x25 x28 x29 x30 x31 FR fc);
        [ exact SP | exact FP | exact MC | exact SPR | exact SINV | exact FRM
        | clear; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia
        | unfold zlength; cbn [length]; lia
        | clear - A32; Z.div_mod_to_equations; lia
        | bys0 ALS ALO AAB AB47
        | vm_compute; reflexivity
        | exact I
        | apply PLN.line_expect_digest_short
        | vm_compute; reflexivity
        | unfold zlength; rewrite length_app; cbn [length DslBytes.s]; lia
        | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
        | clear - RM2; lia
        | clear - RM1; lia
        | apply ret_pc_even; clear; unfold VW.AU_TR_VSJ; cbn; lia
        | ].
      (* the way: + 0x2554 j the fail tail *)
      intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
      apply VW.AU_tr_VSJ. apply ExecF.evtF_done.
      exact (HQ (wz VW.AU_TR_VSJ) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 (wz 16) x22 x25 t3 t4 t5 t6).
    - (* the u64 want (two u32 reads), V.digest, the line, the compare *)
      replace ((8 <=? Z.to_N (d_fe d - d_pc d))%N) with true by (symmetry; apply N.leb_le; clear - GT7 CUR; lia).
      cbn [negb]. cbv iota.
      apply AF.implMDA_bind_assocV.
      (* r2: the u64 read pointwise (no function equality) *)
      eapply (implMDA_bind_evalAU RNG _ _ d (fst (KM.u64f d)) (snd (KM.u64f d)) st);
        [ rewrite KM.dsl_u64_eval; destruct (KM.u64f d); reflexivity | ].
      cbv beta.
      apply AF.implMDA_bind_assocV. apply ZA.implMDA_getD. cbv beta zeta.
      assert (PLP : 0 < zlength (d_prog d)) by (clear - CUR GT7; unfold Prelim.zlength in *; lia).
      pose proof (vrd_factsAU F K SPE RNG d st m c SP FP MC PLP)
        as (_ & PRE & PB & SHB0 & SZV & SZP & RVA & RPA & _ & PL0 & PLO & RPG & RPS & _).
      pose proof (KM.u32_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (V1 & R1 & W1 & _ & _ & B1).
      pose proof (vw_prog _ WF) as FB.
      pose proof (KM.u32f_range d FB ltac:(clear - CUR; lia)) as (_ & PCR & EU1).
      assert (EPC1 : U32.u32_pc c (to_bytes (d_prog d)) = d_pc (snd (KM.u32f d)))
        by (pose proof R1 as (_ & _ & EP & _); exact EP).
      assert (EG : mv_digest c = d_digest (snd (KM.u64f d))) by (rewrite u64f_digestAU; exact E24).
      (* the machine: the arm's entry, the first dsl_u32 (lo) *)
      apply ZA.implMDA_prefix.
      apply (VW.AU_tr_VDG RNG _ F SPE c m FR fc);
        [ exact VIM
        | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
        | exact V | exact WFC | rewrite E3, E5; clear - CUR; lia | exact FP6
        | intros LE; exfalso; rewrite E3, E5 in LE; clear - LE GT7; lia | ].
      intros _.
      eapply ExecF.evtF_cut.
      { unfold lregsA.
        apply (dsl_u32_specA_r2 RNG (ac_sp F) (V_A F) c (to_bytes (d_prog d)) (ac_lo F) m FR fc);
          [ exact V | exact PB | exact MEMI | exact PRE | exact STK
          | clear - ALS; unfold ARM_STACK_A in *; lia
          | clear - ALO; lia
          | right; clear - VF ALS; unfold VSIZE, ARM_STACK_A in *; lia
          | exact PLO | exact PL0 | exact SHB0 | exact SZV | exact SZP | exact RVA | exact RPA | exact VIM
          | eapply ExecF.rng_sub'; [exact FP1| clear - TOP; lia]
          | exact FP3 | exact FP6 | exact FP7 | exact RPG | exact RPS ]. }
      intros ms2 (y1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & SHB2 & SZV2 & SZP2).
      rewrite EPC1 in V2.
      (* the invariant after the first read *)
      assert (CL1 : MINV F RNG (sd_pc d (d_pc (snd (KM.u32f d)))) st m2 /\ sprivA F SPE sl sv m2 /\ PRES F SPE m m2).
      { eapply (vpc_closeAU F K SPE RNG d st m m2 sl sv c LA LBL errv (d_pc (snd (KM.u32f d))) 48 SP MO SPR);
          [ clear - PCR; lia | lia | exact V2 | exact MU2 | exact WM2 | exact MI2 | exact ST2 ]. }
      rewrite <- EU1 in CL1. destruct CL1 as (MI1 & SPR1 & PR1).
      replace (ret_pc (Z_to_bv 64 VW.AU_TR_VDGR1)) with (Z_to_bv 64 VW.AU_TR_VDGR1)
        by (symmetry; apply ret_pc_even; clear; unfold VW.AU_TR_VDGR1; cbn; lia).
      rewrite <- V1, EG.
      apply ExecF.evtF_done. cbv beta.
      eapply IK.implMDA_mono.
      { eapply (digest_tailAU F K SPE RNG (snd (KM.u32f d)) st m2 sl sv (fst (KM.u32f d)) (fst (KM.u64f d)) (snd (KM.u64f d)));
          [ exact SP | exact FP | exact MI1 | exact SPR1 | exact SINV | exact FRM | exact B1
          | rewrite EU1; cbn [d_prog sd_pc]; exact PLP
          | rewrite EU1; cbn [d_out_bytes sd_pc]; clear - RM2; lia
          | rewrite EU1; cbn [d_n_fail sd_pc]; clear - RM1; lia
          | rewrite (u64f_eqAU d), fst_pairAU; reflexivity
          | rewrite (u64f_eqAU d), snd_pairAU; reflexivity ]. }
      intros r s' RNG' ms' PO. eapply vpost_earlierAU; [exact PR1| exact PO].
  Qed.
End ProofAU.
