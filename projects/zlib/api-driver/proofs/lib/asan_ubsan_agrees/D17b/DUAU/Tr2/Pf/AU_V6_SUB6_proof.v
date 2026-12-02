(*                      (                 ; api r2          ASAN+UBSAN, pin                     , lps         ): the proof of
   row AU_V6_SUB6 = AVStmts.V_check_stmtA 7 (the VM check "alloc", entry AVStmts.A_V_ALLOC = target_run+0x252c; statement
                        947a826a). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V6_SUB6_proof.
   Route: the UBSan twin              's U_V6_SUB6_proof (        ; 11-15 P_fr_vchk.v V_alloc_proof l.330) and the ASan
   twin              's P_V6_SUB6_proof (        ), in the AU form of              's AU_V2_SUB0_proof (        , the
   digest check: the same frame pieces, the same order of steps):
   - the machine walks: my D17b/DUAU/Tr2/Pf/AU_V6_SUB6_wF (AU_tr_V7 +0x252c jal tramp_alloc_count, AU_tr_V7c +0x2530 the
     avail test: short -> AVStmts.A_V_NOTE_FAIL, long -> jal dsl_u32, AU_tr_V7u +0x27fc the want/got registers, jal
     dsl_vnote) and              's D17b/DUAU/Tr2/Pf/AU_V2_SUB0_wF.AU_tr_VCMP1 (+0x30a0 the compare);
   - the callees: the placed sites                              (tramp_alloc_count) and                           (Section
     hypotheses named as the sites say);
   - the VM frame pieces: D17b/DUAU/Tr2/Sp/AVfr_lib (7a7b56dd): T_shortA (the short line + the fail tail), vrd_factsA,
     vpc_closeA (window 48), T_noteA (the want/got line; WAY = AU_tr_VCMP1), vpost_earlierA, the bind helpers;
   - the model's u32 read pointwise by the placed DUA kit                           (c35f78b4: KM.dsl_u32_eval proved
     pointwise, no functional_extensionality; the DUAU twin's dsl_u32_eval rests on it), KM.u32_simA, KM.u32f_range;
     got = alloc_this_repeat d = (d_alloc_n d - mv_alloc_base c) mod 2^32 (vm_rel's alloc_base field, DslBytes.m32_mod).
   Section hypotheses: AVfr_lib's (LR_FRAME, LR_VM, LAWS, vnote_siteA_r2, word for word) and the two placed sites
                      , dsl_u32_specA_r2. Nothing else. Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require ArmKitM2A.   (* FIRST: the pointwise kit, by its full name only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Strings.String Strings.Ascii.
Import (notations) Stdlib.Strings.String.   (* the string literals of alloc_tailV6's line, nothing else *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA ArmStmtA ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AVStmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 vnote_siteA_r2 AsanLawsA_r2 A_allocinj_count_spec_r2 dsl_u32_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require AVfr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_V2_SUB0_wF AU_V6_SUB6_wF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* AVfr_lib's abbreviations (l.76-87), word for word *)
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
Module AW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V6_SUB6_wF.
Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AVfr_lib.
Module ZA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.

(* ------------------------------------------------------------------ *)
(** ** image-free helpers (    local copies) *)
(* ------------------------------------------------------------------ *)
(** the length of "%lu" (D17b/DUAU/Tr2/Sp/A_rsiteA.v l.50-60 rpt_udigits_aux_length / rpt_udecZ_length) *)
Lemma udigits_aux_lengthV6 : forall f v, (length (DslBytes.udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [DslBytes.udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lengthV6 : forall v, (1 <= length (DslBytes.udecZ v) <= 24)%nat.
Proof.
  intros v. unfold DslBytes.udecZ, DslBytes.dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (DslBytes.udigits_aux v 24) with (if v =? 0 then [] else DslBytes.udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_lengthV6 23 (v / 10)). lia.
Qed.

(** the pass / FAIL argument of the want/got line: its slot holds .str.7 / .str.8 (AU_V6_SUB6_wF.au7_pf_str) *)
Lemma pf_staticV6 : forall ok : bool,
  NS.strs_hasA (bv_unsigned (Z_to_bv 64 (AW.au7_pf_str ok))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail ok) = true.
Proof. intros [|]; vm_compute; reflexivity. Qed.

(** the want/got line calls no float conversion, whatever the values *)
Lemma fpc_allocV6 : forall (a b : Z) (str : list Z),
  PL.fp_calls (length PF.FMT_expect_alloc) PF.FMT_expect_alloc [PL.PA_lu a; PL.PA_lu b; PL.PA_s str] = [].
Proof. intros a b str. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(** ** the D-level helpers over the AU ImplA (AU_V2_SUB0_proof's implMDA_bind_evalAU / implMDA_pure_bindAU;    ) *)
(* ------------------------------------------------------------------ *)
Section PureV6.
  Context {rc : runConstT}.
  Lemma implMDA_bind_evalV6 : forall {A B} RNG (m0 : MDA A) (k : A -> MDA B) (d : DS) (a : A) (d' : DS) st Q ms,
    m0 d st = Monad.mret (a, d') st -> IA.implMDA RNG (k a d') st Q ms ->
    IA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD m0 k d) st Q ms.
  Proof.
    intros A B RNG m0 k d a d' st Q ms E H.
    unfold IA.implMDA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD, Monad.mbind in *. rewrite E.
    cbn [Monad.mret ebind fst snd]. exact H.
  Qed.
  Lemma implMDA_pure_bindV6 : forall {A B} RNG (f : DS -> A * DS) (k : A -> MDA B) (d : DS) s Q ms,
    IA.implMDA RNG (k (fst (f d)) (snd (f d))) s Q ms ->
    IA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.pureD f) k d) s Q ms.
  Proof.
    intros A B RNG f k d s Q ms H.
    eapply (implMDA_bind_evalV6 RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.pureD f) k d (fst (f d)) (snd (f d)) s); [| exact H].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.pureD, Monad.mret. destruct (f d) as [a d']. reflexivity.
  Qed.
End PureV6.

Section AUV6.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA AsanCtrl.aptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : ZIface.zstrm -> DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA AsanCtrl.aptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : ZIface.zstrm -> InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA AsanCtrl.aptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> ZIface.zstrm -> InflateState.inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  (** the exit path's cells: a Variable of V_check_stmtA, unused by this arm *)
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation MINV := (MemInvA librep hp AI glob_shzA).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFA F SPE)).
  #[local] Abbreviation VPOST := (AVStmts.vpostA librep hp AI glob_shzA).
  #[local] Abbreviation KOK := (fun ok : bool => if ok then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret tt
                                                  else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_fail).

  (** AVfr_lib's four Section hypotheses (word for word) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LAWS : AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis vnote_siteA_r2 : vnote_siteA_r2.vnote_siteA_r2_stmt librep hp AI glob_shzA.
  (** the two callees of the alloc check: tramp_alloc_count (target_run+0x252c) and dsl_u32 (target_run+0x27f8) *)
  Hypothesis A_aef_count_spec_r2 : A_allocinj_count_spec_r2.A_aef_count_spec_r2_stmt.
  Hypothesis dsl_u32_specA_r2 : dsl_u32_specA_r2.dsl_u32_specA_r2_stmt.

  #[local] Abbreviation vrd_factsAU := (AF.vrd_factsA librep hp AI glob_shzA).
  #[local] Abbreviation vpc_closeAU := (AF.vpc_closeA librep hp AI glob_shzA LR_FRAME LR_VM LAWS).
  #[local] Abbreviation T_noteAU := (AF.T_noteA librep hp AI glob_shzA LR_FRAME LR_VM LAWS vnote_siteA_r2).
  #[local] Abbreviation T_shortAU := (AF.T_shortA librep hp AI glob_shzA LR_FRAME LR_VM LAWS vnote_siteA_r2).
  #[local] Abbreviation vpost_earlierAU := (AF.vpost_earlierA librep hp AI glob_shzA).

  (** an empty stacked-word list at [ac_sp F] (T_noteA's bytes_at premise; AU_V2_SUB0_proof's bys0) *)
  Local Ltac bys0 ALS ALO AAB AB47 :=
    cbn [u64s]; split; [clear - ALS ALO; pose proof (@ATOP_lo rc); unfold ARM_STACK_A in *; lia|];
    split; [cbn [length Z.of_nat]; clear - AAB AB47; lia|]; intros i Hi; cbn in Hi; clear - Hi; lia.

  (* ------------------------------------------------------------------ *)
  (** ** alloc_tailV6: from the dsl_u32 return (+ 0x27fc, a0 = want, s2 = got) to the end: the want/got registers, the
      line at dsl_vnote (ra + 0x30a0), the compare (11-15 V_alloc_proof's second half) *)
  (* ------------------------------------------------------------------ *)
  Lemma alloc_tailV6 : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d2 : DS) (st : PStateA) (m2 : mem)
      (sl : trslotsA) (sv : svregs) (want got : Z)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d2 st m2 -> sprivA F SPE sl sv m2 -> slots_invA F K sl ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    0 <= want < 2^32 -> 0 <= got < 2^32 ->
    d_out_bytes d2 + 239 < 2^63 -> d_n_fail d2 + 1 < 2^63 ->
    IA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote psa_so set_so_psa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz
               (DslBytes.s "expect alloc want="%string ++ DslBytes.udecZ want ++ DslBytes.s " got="%string
                ++ DslBytes.udecZ got ++ DslBytes.s " "%string
                ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail (want =? got) ++ [10]))
            (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (want =? got)))
         KOK d2) st
      (VPOST F K SPE RNG sl sv m2)
      (MS (lregsA F SPE x1 x5 x6 x7 (wz want) x11 x12 x13 x14 x15 x16 x17 (wz got) x19 (wz 16) x22 x25 x28 x29 x30 x31)
          FR (wz AW.AU_TR_V7U) fc None m2 (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d2 st m2 sl sv want got x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV FRM WR0 GR0 OB NF.
    destruct MI as (c2 & MC2).
    pose proof SP as (AOK & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    assert (WR : 0 <= want < 2^64) by (clear - WR0; lia).
    assert (GR : 0 <= got < 2^64) by (clear - GR0; lia).
    (* the machine: + 0x27fc the line's registers (a1 = .str.30, a2 = want, a3 = got, a4 = pass/FAIL; s3 = want); jal
       dsl_vnote (ra + 0x30a0) *)
    apply ZA.implMDA_prefix.
    apply (AW.AU_tr_V7u RNG _ F SPE want got m2 FR fc); [exact WR| exact GR|].
    apply ExecF.evtF_done. cbv beta.
    (* the want/got line, then the compare site + 0x30a0 (s2 = got, s3 = want) *)
    unfold lregsA.
    eapply (T_noteAU F K SPE RNG d2 st m2 sl sv c2 PF.FMT_expect_alloc _
              [PL.PA_lu want; PL.PA_lu got; PL.PA_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail (want =? got))]
              AddrAU.d___str__30 (ac_sp F) AW.AU_TR_V7CMP [] (want =? got)
              x5 x6 x7 (wz want) (wz got) (wz (AW.au7_pf_str (want =? got))) x15 x16 x17 (wz got) (wz want) (wz 16)
              x22 x25 x28 x29 x30 x31 FR fc);
      [ exact SP | exact FP | exact MC2 | exact SPR | exact SINV | exact FRM
      | clear; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia
      | unfold zlength; cbn [length]; lia
      | clear - A32; Z.div_mod_to_equations; lia
      | bys0 ALS ALO AAB AB47
      | vm_compute; reflexivity
      | cbn [NS.args_staticA NS.arg_staticA app];
        split; [split; [exact WR| apply unsigned_lit; exact WR]|];
        split; [split; [exact GR| apply unsigned_lit; exact GR]|];
        split; [apply pf_staticV6| exact I]
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail;
        apply PLN.line_expect_alloc; [exact WR| exact GR]
      | apply fpc_allocV6
      | unfold zlength; rewrite !length_app;
        pose proof (udecZ_lengthV6 want) as LW; pose proof (udecZ_lengthV6 got) as LG;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail;
        destruct (want =? got); cbn [length DslBytes.s]; lia
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail; destruct (want =? got);
        repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
      | exact OB | exact NF
      | apply ret_pc_even; clear; unfold AW.AU_TR_V7CMP; cbn; lia
      | ].
    intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
    change (Z_to_bv 64 AW.AU_TR_V7CMP) with (Z_to_bv 64 VW.AU_TR_VCMP1).
    apply (VW.AU_tr_VCMP1 RNG' Q' F SPE want got m' FR' fc' (wz VW.AU_TR_VCMP1) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
             (wz 16) x22 x25 t3 t4 t5 t6); [exact WR| exact GR|].
    apply ExecF.evtF_done.
    exact (HQ (wz VW.AU_TR_VCMP1) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz got) (wz want) (wz 16) x22 x25 t3 t4 t5 t6).
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** the row: V_check_stmtA 7 (11-15 V_alloc_proof: the count, the branch on avail, the short line, the read) *)
  (* ------------------------------------------------------------------ *)
  Theorem AU_V6_SUB6_proof : AVStmts.V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 7.
  Proof.
    unfold AVStmts.V_check_stmtA.
    intros F K SPE RNG d st m sl sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM XK SM2 SM1 PC1 SUB.
    destruct ROOM as (RM1 & RM2 & RM3).
    change (AVStmts.A_V_ENTRY 7) with AVStmts.A_V_ALLOC.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d st m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c)); exists LA, LBL, errv; exact MO).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E21 & _).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_alloc_n _ WF) as RAN.
    pose proof AEF as (_ & AEFN & _).
    assert (GOT : alloc_this_repeat d = (d_alloc_n d - mv_alloc_base c) mod 2^32)
      by (unfold alloc_this_repeat; rewrite E21, DslBytes.m32_mod; reflexivity).
    assert (GOTR : 0 <= alloc_this_repeat d < 2^32) by (rewrite GOT; apply Z.mod_pos_bound; lia).
    (* ==== the model: vop_checkD 7 = avail <- fr_avail ;; d0 <- getD ;; (the alloc branch) ==== *)
    unfold vop_checkD.
    cbv [DslRun.DSL_VOP_DIGEST DslRun.DSL_VOP_COUNT DslRun.DSL_VOP_LAST DslRun.DSL_VOP_LIVE DslRun.DSL_VOP_SLOT
         DslRun.DSL_VOP_OBJ DslRun.DSL_VOP_ALLOC].
    cbn [Z.eqb Pos.eqb].
    apply AF.implMDA_bind_assocV.
    unfold fr_avail. apply implMDA_pure_bindV6. cbv beta. cbn [fst snd].
    apply AF.implMDA_bind_assocV. apply ZA.implMDA_getD. cbv beta.
    (* ==== the machine: + 0x252c jal tramp_alloc_count (ra + 0x2530) ==== *)
    apply ZA.implMDA_prefix.
    apply (AW.AU_tr_V7 RNG _ F SPE m FR fc).
    eapply ExecF.evtF_cut.
    { unfold lregsA. eapply (A_aef_count_spec_r2 RNG); [exact AEFN| exact RAN| exact FP3]. }
    intros ms1 ->.
    replace (ret_pc (Z_to_bv 64 AW.AU_TR_V7R)) with (Z_to_bv 64 AW.AU_TR_V7R)
      by (symmetry; apply ret_pc_even; clear; unfold AW.AU_TR_V7R; cbn; lia).
    (* + 0x2530: got = n - alloc_base; the avail test *)
    eapply (AW.AU_tr_V7c RNG _ F SPE (d_alloc_n d) c m FR fc);
      [ exact VIM
      | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
      | exact V | exact WFC | rewrite E3, E5; clear - CUR; lia | exact FP6 | exact RAN | | ].
    - (* short: the "expect alloc short FAIL" line, then the fail tail (AVfr_lib.T_shortA) *)
      intros LE y10. rewrite E3, E5 in LE.
      apply ExecF.evtF_done. cbv beta.
      replace ((4 <=? Z.to_N (d_fe d - d_pc d))%N) with false by (symmetry; apply N.leb_gt; clear - LE CUR; lia).
      cbn [negb]. cbv iota.
      eapply (T_shortAU F K SPE RNG d st m sl sv c PF.FMT_expect_alloc_short _ AddrAU.d___str__29);
        [ exact SP | exact FP | exact MC | exact SPR | exact SINV | exact FRM
        | vm_compute; reflexivity
        | apply PLN.line_expect_alloc_short
        | vm_compute; reflexivity
        | unfold zlength; rewrite length_app; cbn [length DslBytes.s]; lia
        | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
        | clear - RM2; lia
        | clear - RM1; lia ].
    - (* long: want = dsl_u32 (ra + 0x27fc), then alloc_tailV6 *)
      intros GT y11. rewrite E3, E5 in GT.
      assert (PLP : 0 < zlength (d_prog d)) by (clear - CUR GT; unfold Prelim.zlength in *; lia).
      pose proof (vrd_factsAU F K SPE RNG d st m c SP FP MC PLP)
        as (_ & PRE & PB & SHB0 & SZV & SZP & RVA & RPA & _ & PL0 & PLO & RPG & RPS & _).
      pose proof (KM.u32_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (V1 & R1 & W1 & _ & _ & B1).
      pose proof (vw_prog _ WF) as FB.
      pose proof (KM.u32f_range d FB ltac:(clear - CUR; lia)) as (_ & PCR & EU1).
      assert (EPC1 : U32.u32_pc c (to_bytes (d_prog d)) = d_pc (snd (KM.u32f d)))
        by (pose proof R1 as (_ & _ & EP & _); exact EP).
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
      intros ms2 (z1 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & SHB2 & SZV2 & SZP2).
      rewrite EPC1 in V2.
      (* the invariant after the read *)
      assert (CL1 : MINV F RNG (sd_pc d (d_pc (snd (KM.u32f d)))) st m2 /\ sprivA F SPE sl sv m2 /\ PRES F SPE m m2).
      { eapply (vpc_closeAU F K SPE RNG d st m m2 sl sv c LA LBL errv (d_pc (snd (KM.u32f d))) 48 SP MO SPR);
          [ clear - PCR; lia | lia | exact V2 | exact MU2 | exact WM2 | exact MI2 | exact ST2 ]. }
      rewrite <- EU1 in CL1. destruct CL1 as (MI1 & SPR1 & PR1).
      replace (ret_pc (Z_to_bv 64 AW.AU_TR_V7U)) with (Z_to_bv 64 AW.AU_TR_V7U)
        by (symmetry; apply ret_pc_even; clear; unfold AW.AU_TR_V7U; cbn; lia).
      rewrite <- V1, <- GOT.
      apply ExecF.evtF_done. cbv beta.
      (* the model: the long branch, the u32 read pointwise *)
      replace ((4 <=? Z.to_N (d_fe d - d_pc d))%N) with true by (symmetry; apply N.leb_le; clear - GT CUR; lia).
      cbn [negb]. cbv iota.
      apply AF.implMDA_bind_assocV.
      eapply (implMDA_bind_evalV6 RNG _ _ d (fst (KM.u32f d)) (snd (KM.u32f d)) st);
        [ rewrite KM.dsl_u32_eval; destruct (KM.u32f d); reflexivity | ].
      cbv beta.
      eapply IK.implMDA_mono.
      { eapply (alloc_tailV6 F K SPE RNG (snd (KM.u32f d)) st m2 sl sv (fst (KM.u32f d)) (alloc_this_repeat d));
          [ exact SP | exact FP | exact MI1 | exact SPR1 | exact SINV | exact FRM | exact B1 | exact GOTR
          | rewrite EU1; cbn [d_out_bytes sd_pc]; clear - RM2; lia
          | rewrite EU1; cbn [d_n_fail sd_pc]; clear - RM1; lia ]. }
      intros r s' RNG' ms' PO. eapply vpost_earlierAU; [exact PR1| exact PO].
  Qed.
End AUV6.
