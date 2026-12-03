(*                           (                  ; api r2          ASAN+UBSAN, pin                     , lps         ): the
   PROOF of row AU_V4_SUB14 = AVStmts.V_check_stmtA 2 (the VM check "count", entry AVStmts.A_V_COUNT = target_run+0x24ec)
   and AVStmts.V_check_stmtA 5 (the VM check "slot", entry AVStmts.A_V_SLOT = target_run+0x248c); statement
                         06771c19 (AU_V4_SUB14_count_stmt / AU_V4_SUB14_slot_stmt). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V4_SUB14_proof.
   Route: the 11-15 ASan+UBSan Both text D17b/Both/DUA/Sp/A_fr_V1A.v C_countA / C_slotA (     , replay 0), in the r2 AU
   form of              's AU_V2_SUB0_proof (        , the shape copied: Section, notations, the read-then-tail split):
   - the machine walks: my D17b/DUAU/Tr2/Pf/AU_V4_SUB14_wF (AU_tr_VCN +0x24ec, AU_tr_VCN1 +0x2764, AU_tr_VCN2 +0x2770,
     AU_tr_VCMP2 +0x3390; AU_tr_VSL +0x248c, AU_tr_VSL1 +0x26c4, AU_tr_VSL2 +0x26d0, AU_tr_VCMP5 +0x33bc); each dsl_u8 /
     dsl_u32 call over the placed sites                          / dsl_u32_specA_r2 (Section hypotheses named as the
     sites say);
   - the VM frame pieces: D17b/DUAU/Tr2/Sp/AVfr_lib (                 ): vrd_factsA, vpc_closeA (window 16 after a
     dsl_u8 read, 48 after a dsl_u32 read), T_noteA (the want/got and unknown / range lines; WAY = the compare site or
     the fail tail itself), T_shortA (the short lines), vpost_earlierA, implMDA_bind_assocV;
   - the model's reads pointwise by the placed DUA ArmKitM2A KM.dsl_u8_eval / KM.dsl_u32_eval (no function equality),
     the value / record of each read by the DUA A_hsiteA HA.u8_simA and KM.u32_simA / KM.u32f_range;
   - the split per arm: count_tailAU / slot_tailAU from the first read's return (the second read, the close, the line,
     the compare) and the row theorems (the model's branch, the short line, the first read).
   Section hypotheses: AVfr_lib's (LR_FRAME, LR_VM, LAWS, vnote_siteA_r2) and the placed sites dsl_u8_specA_r2,
   dsl_u32_specA_r2. Nothing else. Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require ArmKitM2A A_hsiteS A_hsiteA.   (* FIRST: the ASan kits by their full names only *)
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
Import (notations) Stdlib.Strings.String.   (* the string literals of the tail lemmas' lines, nothing else *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Step Cells.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA ArmStmtA ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AVStmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 vnote_siteA_r2 AsanLawsA_r2 dsl_u8_specA_r2 dsl_u32_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_V4_SUB14_wF.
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
Module U8 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.
Module U32 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.
Module PF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.
Module PLN := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.
Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.
Module IA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.
Module IK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.
Module KM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp.ArmKitM2A.
Module HS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp.A_hsiteS.
Module HA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.
Module VW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V4_SUB14_wF.
Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AVfr_lib.
Module ZA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.

(* ------------------------------------------------------------------ *)
(** ** image-free helpers *)
(* ------------------------------------------------------------------ *)
(** the decimal fields' lengths (the DUA A_Vchk_lib's udigits_aux_lenU0 / udecZ_lenU0 / sdecZ_lenV, copied) *)
Lemma udigits_aux_lenAU : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lenAU : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_lenAU 23 (v / 10)). lia.
Qed.
Lemma sdecZ_lenAU : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof.
  intros v. unfold sdecZ. pose proof (udecZ_lenAU (- v)). pose proof (udecZ_lenAU v).
  destruct (v <? 0); cbn [length]; lia.
Qed.

(** the pass / FAIL argument of a want/got line: its slot holds dsl.c's .str.7 / .str.8 *)
Lemma pf_staticAU : forall ok : bool,
  NS.strs_hasA (bv_unsigned (Z_to_bv 64 (if ok then AddrAU.d_dsl____str__7 else AddrAU.d_dsl____str__8)))
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail ok) = true.
Proof. intros [|]; vm_compute; reflexivity. Qed.

(** the four lines call no float conversion, whatever the values *)
Lemma fpc_count_unkAU : forall a : Z,
  PL.fp_calls (length PF.FMT_expect_count_unknown) PF.FMT_expect_count_unknown [PL.PA_u a] = [].
Proof. intros a. vm_compute. reflexivity. Qed.
Lemma fpc_countAU : forall (a b c : Z) (str : list Z),
  PL.fp_calls (length PF.FMT_expect_count) PF.FMT_expect_count [PL.PA_u a; PL.PA_lu b; PL.PA_lu c; PL.PA_s str] = [].
Proof. intros a b c str. vm_compute. reflexivity. Qed.
Lemma fpc_slot_rangeAU : forall a : Z,
  PL.fp_calls (length PF.FMT_expect_slot_range) PF.FMT_expect_slot_range [PL.PA_u a] = [].
Proof. intros a. vm_compute. reflexivity. Qed.
Lemma fpc_slotAU : forall (a b c : Z) (str : list Z),
  PL.fp_calls (length PF.FMT_expect_slot) PF.FMT_expect_slot [PL.PA_u a; PL.PA_u b; PL.PA_i c; PL.PA_s str] = [].
Proof. intros a b c str. vm_compute. reflexivity. Qed.

(** "(unsigned)kind": a small kind is its own low word *)
Lemma m32_smallAU : forall x, 0 <= x < 2^32 -> m32 x = x.
Proof. intros x H. rewrite m32_mod. apply Z.mod_small. unfold DslBytes.two32. lia. Qed.   (* not ZIface.two32 *)

Lemma ZN_natAU : forall z : Z, N.to_nat (Z.to_N z) = Z.to_nat z.
Proof. intros [|p|p]; reflexivity. Qed.

(** the model's handle at [slot] against V.h[slot] (VmRepA.hs_rel) *)
Lemma hkind_relAU : forall (hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop) hs cs slot kd p n,
  hs_rel hp hs cs -> 0 <= slot -> (Z.to_nat slot < length hs)%nat ->
  nth_error cs (Z.to_nat slot) = Some (kd, p, n) ->
  h_kind (nthN (Z.to_N slot) hs h_empty) = kd.
Proof.
  intros hp hs cs slot kd p n R S0 LT NTH.
  rewrite nthN_nth, ZN_natAU.
  pose proof (hs_rel_nth hp hs cs (Z.to_nat slot) h_empty (0, 0, 0) R LT) as HR.
  assert (EN : nth (Z.to_nat slot) cs (0, 0, 0) = (kd, p, n)) by (apply nth_error_nth; exact NTH).
  rewrite EN in HR. unfold h_rel in HR. cbv beta iota in HR. destruct HR as (EK & _). symmetry. exact EK.
Qed.

(** dsl_u8's run on the D-state: the new state is the old one at V's new pc (U_u8.u8_pc) *)
Lemma u8f_sndAU : forall (d : DS) (c : vmc), mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  snd (KM.u8f d) = sd_pc d (U8.u8_pc c).
Proof.
  intros d c E3 E5. unfold KM.u8f, U8.u8_pc. rewrite E3, E5.
  destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|LT].
  - replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia). cbn [snd]. symmetry. apply KM.sd_pc_eta.
  - replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia). cbn [snd]. reflexivity.
Qed.
Lemma u8_pc_rangeAU : forall (d : DS) (c : vmc), mv_pc c = d_pc d -> mv_frame_end c = d_fe d -> d_pc d <= d_fe d ->
  d_pc d <= U8.u8_pc c <= d_fe d.
Proof. intros d c E3 E5 LE. pose proof (U8.u8_pc_mono c ltac:(rewrite E3, E5; exact LE)) as H. rewrite E3, E5 in H. exact H. Qed.

(* ------------------------------------------------------------------ *)
(** ** the D-level helpers over the AU ImplA (             's AU_V2_SUB0_proof PureAU, copied) *)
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

(* ------------------------------------------------------------------ *)
(** ** the slot words the two arms read (ASpInv.sprivA's slots_cellsA runs, valued by slots_invA's slots_ctxA);
    the take / skip pieces are the AU twins of the DUA A_Vchk_lib rw_cells_takeV / rw_cells_skipV *)
(* ------------------------------------------------------------------ *)
Section CellsAU.
  Context {rc : runConstT}.
  Lemma rw_cells_skipAU : forall m A cs k, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A cs ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m
      (A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size (firstn k cs))) (skipn k cs).
  Proof.
    intros m A cs k H. rewrite <- (firstn_skipn k cs) in H.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app in H. exact (proj2 H).
  Qed.
  Lemma rw_cells_takeAU : forall m A cs k, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A cs ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A (firstn k cs).
  Proof.
    intros m A cs k H. rewrite <- (firstn_skipn k cs) in H.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app in H. exact (proj1 H).
  Qed.
  Lemma rw_cells_atAU : forall m A A' cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A cs -> A = A' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A' cs.
  Proof. intros m A A' cs H E. subst A'. exact H. Qed.

  Lemma au_v4_cellsA : forall (F : actxA) (K : spconst) (SPE : Z) (s : trslotsA) (sv : svregs) (m : mem),
    sprivA F SPE s sv m -> slots_invA F K s ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F)
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (V_A F + 96))]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 8)
         [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (18446744073709551615 - (V_A F + 192)))]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 344)
         [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (V_A F + 104)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (V_A F + 88))]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 368)
         [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (ac_fr F + 160))]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 392)
         [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz SHB)]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 448)
         [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (V_A F + 80)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (V_A F + 192))].
  Proof.
    intros F K SPE s sv m SPR SINV.
    unfold sprivA, slots_cellsA in SPR. destruct SPR as ((R1 & _ & R3 & R4) & _).
    unfold slots_invA, slots_ctxA in SINV. cbv zeta in SINV.
    destruct SINV as ((E96 & ENVH & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                       & E104 & E88 & E223 & _ & _ & ESH & _ & _ & _ & _ & _ & E80 & EVH & _ & _) & _).
    change (2 ^ 64 - 1) with 18446744073709551615 in ENVH.
    unfold wcells, slotsA_run1, slotsA_run3, slotsA_run4, A_SLOT_RUN1, A_SLOT_RUN3, A_SLOT_RUN4 in R1, R3, R4.
    cbn [map] in R1, R3, R4.
    split; [| split; [| split; [| split; [| split]]]].
    - pose proof (rw_cells_takeAU m _ _ 1 R1) as H. cbn [firstn] in H. rewrite E96 in H.
      eapply rw_cells_atAU; [exact H| lia].
    - pose proof (rw_cells_takeAU m _ _ 1 (rw_cells_skipAU m _ _ 1 R1)) as H.
      cbn [firstn skipn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in H.
      rewrite ENVH in H. eapply rw_cells_atAU; [exact H| lia].
    - pose proof (rw_cells_takeAU m _ _ 2 (rw_cells_skipAU m _ _ 13 R3)) as H.
      cbn [firstn skipn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in H.
      rewrite E104, E88 in H. eapply rw_cells_atAU; [exact H| lia].
    - pose proof (rw_cells_takeAU m _ _ 1 R4) as H. cbn [firstn] in H. rewrite E223 in H.
      eapply rw_cells_atAU; [exact H| lia].
    - pose proof (rw_cells_takeAU m _ _ 1 (rw_cells_skipAU m _ _ 3 R4)) as H.
      cbn [firstn skipn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in H.
      rewrite ESH in H. eapply rw_cells_atAU; [exact H| lia].
    - pose proof (rw_cells_takeAU m _ _ 2 (rw_cells_skipAU m _ _ 10 R4)) as H.
      cbn [firstn skipn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in H.
      rewrite E80, EVH in H. eapply rw_cells_atAU; [exact H| lia].
  Qed.
End CellsAU.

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
  (** the exit path's cells: a Variable of V_check_stmtA, unused by these arms *)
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
  (* the placed AU sites of dsl_u8 and dsl_u32, named as the sites say *)
  Hypothesis dsl_u8_specA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.dsl_u8_specA_r2_stmt.
  Hypothesis dsl_u32_specA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u32_specA_r2.dsl_u32_specA_r2_stmt.

  Local Notation vrd_factsAU := (AF.vrd_factsA librep hp AI glob_shzA).
  Local Notation vpc_closeAU := (AF.vpc_closeA librep hp AI glob_shzA LR_FRAME LR_VM LAWS).
  Local Notation T_noteAU := (AF.T_noteA librep hp AI glob_shzA LR_FRAME LR_VM LAWS vnote_siteA_r2).
  Local Notation T_shortAU := (AF.T_shortA librep hp AI glob_shzA LR_FRAME LR_VM LAWS vnote_siteA_r2).
  Local Notation vpost_earlierAU := (AF.vpost_earlierA librep hp AI glob_shzA).

  (** an empty stacked-word list at [ac_sp F] (T_noteA's bytes_at premise, as AVfr_lib.T_shortA proves it) *)
  Local Ltac bys0 ALS ALO AAB AB47 :=
    cbn [u64s]; split; [clear - ALS ALO; pose proof (@ATOP_lo rc); unfold ARM_STACK_A in *; lia|];
    split; [cbn [length Z.of_nat]; clear - AAB AB47; lia|]; intros i Hi; cbn in Hi; clear - Hi; lia.

  (* ------------------------------------------------------------------ *)
  (** ** count_tailAU: from the first read's return (+ 0x2764, a0 = sel) to the end: dsl_u32 (want), the close, the
      unknown line (sel > 3, ra = the fail tail) or the counter, the want/got line (ra + 0x3390) and the compare *)
  (* ------------------------------------------------------------------ *)
  Lemma count_tailAU : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d1 : DS) (st : PStateA) (m1 : mem)
      (sl : trslotsA) (sv : svregs) (sel want : Z) (d2 : DS)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d1 st m1 -> sprivA F SPE sl sv m1 -> slots_invA F K sl ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    0 <= sel < 256 -> 0 < zlength (d_prog d1) ->
    d_out_bytes d1 + 239 < 2^63 -> d_n_fail d1 + 1 < 2^63 ->
    want = fst (KM.u32f d1) -> d2 = snd (KM.u32f d1) ->
    IA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
         (if 3 <? sel then
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote psa_so set_so_psa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz
                 (DslBytes.s "expect count sel="%string ++ udecZ sel ++ DslBytes.s " unknown FAIL"%string ++ [10]))
              (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret false)
          else
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote psa_so set_so_psa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz
                 (DslBytes.s "expect count sel="%string ++ udecZ sel ++ DslBytes.s " want="%string ++ udecZ want
                  ++ DslBytes.s " got="%string
                  ++ udecZ (if sel =? 0 then d_steps d2 else if sel =? 1 then d_n_ok d2
                            else if sel =? 2 then d_n_liberr d2 else d_n_skip d2)
                  ++ DslBytes.s " "%string
                  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail
                       (want =? (if sel =? 0 then d_steps d2 else if sel =? 1 then d_n_ok d2
                                 else if sel =? 2 then d_n_liberr d2 else d_n_skip d2))
                  ++ [10]))
              (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret
                          (want =? (if sel =? 0 then d_steps d2 else if sel =? 1 then d_n_ok d2
                                    else if sel =? 2 then d_n_liberr d2 else d_n_skip d2))))
         KOK d2) st
      (VPOST F K SPE RNG sl sv m1)
      (MS (lregsA F SPE x1 x5 x6 x7 (wz sel) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz 4) x22 x25 x28 x29 x30 x31)
          FR (wz VW.AU_TR_VCNR1) fc None m1 (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d1 st m1 sl sv sel want d2 x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV FRM SR PLP OB NF EW ED2.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d1 st m1 c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d1 st m1 c)); exists LA, LBL, errv; exact MO).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
    pose proof (vrd_factsAU F K SPE RNG d1 st m1 c SP FP MC PLP)
      as (_ & PRE & PB & SHB0 & SZV & SZP & RVA & RPA & _ & PL0 & PLO & RPG & RPS & _).
    pose proof (KM.u32_simA hp (ac_pay F) (ac_cfg F) d1 c REL WF) as (V1 & R1 & W1 & _ & _ & B1).
    pose proof (KM.u32f_range d1 FB ltac:(clear - CUR; lia)) as (_ & PCR & ES).
    rewrite <- EW in V1, B1. rewrite <- ED2 in R1, W1, PCR, ES.
    assert (EPC : U32.u32_pc c (to_bytes (d_prog d1)) = d_pc d2) by (pose proof R1 as (_ & _ & EP & _); exact EP).
    pose proof (U32.u32_wf c (to_bytes (d_prog d1)) WFC ltac:(rewrite E3, E5; clear - CUR; lia)) as WFv.
    rewrite EPC in R1, WFv.
    pose proof R1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G0 & G1 & G2 & G3 & _).
    pose proof PRE as (_ & V8 & _).
    assert (WR : 0 <= want < 2^64) by (clear - B1; lia).
    remember (if sel =? 0 then d_steps d2 else if sel =? 1 then d_n_ok d2 else if sel =? 2 then d_n_liberr d2 else d_n_skip d2)
      as got eqn:EG0.
    assert (GR : 0 <= got < 2^64).
    { pose proof (vw_steps _ W1) as Q0. pose proof (vw_n_ok _ W1) as Q1. pose proof (vw_n_liberr _ W1) as Q2.
      pose proof (vw_n_skip _ W1) as Q3. pose proof (vw_budget _ W1) as QB.
      assert (QM : d_step_max d2 <= 65536) by (destruct (vw_step_max _ W1) as [X|[X|[X|X]]]; rewrite X; clear; lia).
      subst got. clear - Q0 Q1 Q2 Q3 QB QM.
      destruct (sel =? 0); [lia|]. destruct (sel =? 1); [lia|]. destruct (sel =? 2); lia. }
    assert (EGOT : VW.au_count_got sel (set_pc c (d_pc d2)) = got)
      by (rewrite EG0; unfold VW.au_count_got; rewrite G0, G1, G2, G3; reflexivity).
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0.
      clear. Z.div_mod_to_equations. lia. }
    assert (S1B : 0 <= ac_s1 F /\ ac_s1 F + 480 <= 2^64)
      by (clear - ES1 ALS ALO AAB AB47 AL; unfold ARM_STACK_A in *; lia).
    assert (RS1 : ExecF.rng RNG (ac_s1 F) 480)
      by (eapply ExecF.rng_sub'; [exact FP1| clear - ES1 ESP TS TOPB ALS ALO; unfold ARM_STACK_A in *; lia]).
    (* the machine: + 0x2764 mv s2,a0 ; mv a0,s10 ; jal dsl_u32 (ra + 0x2770) *)
    apply ZA.implMDA_prefix.
    apply (VW.AU_tr_VCN1 RNG _ F SPE m1 FR fc).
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
    replace (ret_pc (Z_to_bv 64 VW.AU_TR_VCNR2)) with (Z_to_bv 64 VW.AU_TR_VCNR2)
      by (symmetry; apply ret_pc_even; clear; unfold VW.AU_TR_VCNR2; cbn; lia).
    rewrite <- V1.
    (* the invariant after the second read *)
    assert (CL : MINV F RNG (sd_pc d1 (d_pc d2)) st m3 /\ sprivA F SPE sl sv m3 /\ PRES F SPE m1 m3).
    { eapply (vpc_closeAU F K SPE RNG d1 st m1 m3 sl sv c LA LBL errv (d_pc d2) 48 SP MO SPR);
        [ clear - PCR; lia | clear; lia | exact V3 | exact MU3 | exact WM3 | exact MI3 | exact ST3 ]. }
    rewrite <- ES in CL. destruct CL as ((c2 & MC2) & SPR3 & PR3).
    pose proof (au_v4_cellsA F K SPE sl sv m3 SPR3 SINV) as (C0 & _ & C344 & _ & C392 & C448).
    assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (rewrite ES; cbn [d_out_bytes sd_pc]; exact OB).
    assert (NF2 : d_n_fail d2 + 1 < 2^63) by (rewrite ES; cbn [d_n_fail sd_pc]; exact NF).
    (* + 0x2770: sel > 3 -> the unknown line ; else the counter, the want/got line *)
    apply (VW.AU_tr_VCN2 RNG _ F SPE sel want (set_pc c (d_pc d2)) m3 FR fc);
      [ exact RVA | exact VIM | exact V8 | exact V3 | exact WFv | exact SZV3 | exact FP6 | exact FP7
      | exact (proj1 S1B) | exact (proj2 S1B) | exact RS1 | exact C0 | exact C344 | exact C392 | exact C448
      | exact SR | exact WR | | ].
    - (* the unknown line, then the fail tail (the line's return address) *)
      intros GE4. apply ExecF.evtF_done. cbv beta.
      replace (3 <? sel) with true by (symmetry; apply Z.ltb_lt; clear - GE4; lia). cbv iota.
      unfold lregsA.
      eapply IK.implMDA_mono.
      { eapply (T_noteAU F K SPE RNG d2 st m3 sl sv c2 PF.FMT_expect_count_unknown _ [PL.PA_u sel]
                  AddrAU.d_dsl____str__10 (ac_sp F) AVStmts.A_V_TFAIL [] false
                  x5 x6 x7 (wz sel) z13 z14 z15 z16 z17 (wz sel) x19 (wz 4) x22 x25 x28 x29 x30 x31 FR fc);
          [ exact SP | exact FP | exact MC2 | exact SPR3 | exact SINV | exact FRM
          | clear; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia
          | unfold zlength; cbn [length]; lia
          | clear - A32; Z.div_mod_to_equations; lia
          | bys0 ALS ALO AAB AB47
          | vm_compute; reflexivity
          | cbn [NS.args_staticA NS.arg_staticA app];
            split; [split; [clear - SR; lia| rewrite unsigned_lit by (clear - SR; lia); apply Z.mod_small; clear - SR; lia]| exact I]
          | apply PLN.line_expect_count_unknown; clear - SR; lia
          | apply fpc_count_unkAU
          | unfold zlength; rewrite !length_app; pose proof (udecZ_lenAU sel) as UL; cbn [length DslBytes.s]; clear - UL; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | exact OB2 | exact NF2
          | apply ret_pc_even; clear; unfold AVStmts.A_V_TFAIL; cbn; lia
          | ].
        intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
        apply ExecF.evtF_done.
        exact (HQ (wz AVStmts.A_V_TFAIL) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz sel) x19 (wz 4) x22 x25 t3 t4 t5 t6). }
      intros r s' RNG' ms' PO. eapply vpost_earlierAU; [exact PR3| exact PO].
    - (* the want/got line, then the compare site + 0x3390 (s3 = want, s4 = got) *)
      intros LT4. cbv zeta. rewrite EGOT. apply ExecF.evtF_done. cbv beta.
      replace (3 <? sel) with false by (symmetry; apply Z.ltb_ge; clear - LT4; lia). cbv iota.
      unfold lregsA.
      eapply IK.implMDA_mono.
      { eapply (T_noteAU F K SPE RNG d2 st m3 sl sv c2 PF.FMT_expect_count _
                  [PL.PA_u sel; PL.PA_lu want; PL.PA_lu got;
                   PL.PA_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail (want =? got))]
                  AddrAU.d_dsl____str__11 (ac_sp F) VW.AU_TR_VCMP2 [] (want =? got)
                  x5 x6 x7 (wz sel) (wz want) (wz got)
                  (wz (if want =? got then AddrAU.d_dsl____str__7 else AddrAU.d_dsl____str__8)) z16 z17
                  (wz sel) (wz want) (wz got) x22 x25 x28 x29 x30 x31 FR fc);
          [ exact SP | exact FP | exact MC2 | exact SPR3 | exact SINV | exact FRM
          | clear; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia
          | unfold zlength; cbn [length]; lia
          | clear - A32; Z.div_mod_to_equations; lia
          | bys0 ALS ALO AAB AB47
          | vm_compute; reflexivity
          | cbn [NS.args_staticA NS.arg_staticA app];
            split; [split; [clear - SR; lia| rewrite unsigned_lit by (clear - SR; lia); apply Z.mod_small; clear - SR; lia]|];
            split; [split; [exact WR| apply unsigned_lit; exact WR]|];
            split; [split; [exact GR| apply unsigned_lit; exact GR]|];
            split; [apply pf_staticAU| exact I]
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail;
            apply PLN.line_expect_count; [clear - SR; lia| exact WR| exact GR]
          | apply fpc_countAU
          | unfold zlength; rewrite !length_app;
            pose proof (udecZ_lenAU sel) as UL1; pose proof (udecZ_lenAU want) as UL2; pose proof (udecZ_lenAU got) as UL3;
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail;
            destruct (want =? got); cbn [length DslBytes.s]; clear - UL1 UL2 UL3; lia
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail; destruct (want =? got);
            repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | exact OB2 | exact NF2
          | apply ret_pc_even; clear; unfold VW.AU_TR_VCMP2; cbn; lia
          | ].
        intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
        apply (VW.AU_tr_VCMP2 RNG' Q' F SPE want got m' FR' fc' (wz VW.AU_TR_VCMP2) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                 (wz sel) x22 x25 t3 t4 t5 t6); [exact WR| exact GR|].
        apply ExecF.evtF_done.
        exact (HQ (wz VW.AU_TR_VCMP2) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz sel) (wz want) (wz got) x22 x25 t3 t4 t5 t6). }
      intros r s' RNG' ms' PO. eapply vpost_earlierAU; [exact PR3| exact PO].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** the row, part 1: V_check_stmtA 2 (count: the branch on avail, the short line, the first read) *)
  (* ------------------------------------------------------------------ *)
  Theorem AU_V4_SUB14_count :
    AVStmts.V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 2.
  Proof.
    unfold AVStmts.V_check_stmtA.
    intros F K SPE RNG d st m sl sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM XK SM2 SM1 PC1 SUB.
    destruct ROOM as (RM1 & RM2 & RM3).
    change (AVStmts.A_V_ENTRY 2) with AVStmts.A_V_COUNT.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d st m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c)); exists LA, LBL, errv; exact MO).
    pose proof (vw_cur _ WF) as CUR.
    (* the model: vop_checkD's count branch *)
    unfold vop_checkD, fr_avail. apply AF.implMDA_bind_assocV. apply implMDA_pure_bindAU. cbv beta zeta. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT. cbn [Z.eqb Pos.eqb]. cbv iota.
    destruct (Z.le_gt_cases (d_fe d - d_pc d) 4) as [LE4|GT4].
    - (* short: the "expect count short FAIL" line *)
      replace ((5 <=? Z.to_N (d_fe d - d_pc d))%N) with false by (symmetry; apply N.leb_gt; clear - LE4 CUR; lia).
      cbn [negb]. cbv iota.
      apply ZA.implMDA_prefix.
      apply (VW.AU_tr_VCN RNG _ F SPE c m FR fc);
        [ exact VIM
        | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
        | exact V | exact WFC | rewrite E3, E5; clear - CUR; lia | exact FP6 | | ].
      2:{ intros GT. exfalso. rewrite E3, E5 in GT. clear - LE4 GT. lia. }
      intros y10 _. apply ExecF.evtF_done. cbv beta.
      eapply (T_shortAU F K SPE RNG d st m sl sv c PF.FMT_expect_count_short _ AddrAU.d_dsl____str__9
                x1 x5 x6 x7 y10 x12 x13 x14 x15 x16 x17 x18 x19 (wz 4) x22 x25 x28 x29 x30 x31 FR fc);
        [ exact SP | exact FP | exact MC | exact SPR | exact SINV | exact FRM
        | vm_compute; reflexivity
        | apply PLN.line_expect_count_short
        | vm_compute; reflexivity
        | unfold zlength; rewrite length_app; cbn [length DslBytes.s]; lia
        | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
        | clear - RM2; lia
        | clear - RM1; lia ].
    - (* sel (dsl_u8), want (dsl_u32), the line, the compare *)
      replace ((5 <=? Z.to_N (d_fe d - d_pc d))%N) with true by (symmetry; apply N.leb_le; clear - GT4 CUR; lia).
      cbn [negb]. cbv iota.
      apply AF.implMDA_bind_assocV.
      eapply (implMDA_bind_evalAU RNG _ _ d (fst (KM.u8f d)) (snd (KM.u8f d)) st);
        [ rewrite KM.dsl_u8_eval; destruct (KM.u8f d); reflexivity | ].
      cbv beta.
      apply AF.implMDA_bind_assocV.
      eapply (implMDA_bind_evalAU RNG _ _ (snd (KM.u8f d)) (fst (KM.u32f (snd (KM.u8f d))))
                (snd (KM.u32f (snd (KM.u8f d)))) st);
        [ rewrite KM.dsl_u32_eval; destruct (KM.u32f (snd (KM.u8f d))); reflexivity | ].
      cbv beta.
      apply AF.implMDA_bind_assocV. apply ZA.implMDA_getD. cbv beta zeta.
      assert (PLP : 0 < zlength (d_prog d)) by (clear - CUR GT4; unfold Prelim.zlength in *; lia).
      pose proof (vrd_factsAU F K SPE RNG d st m c SP FP MC PLP)
        as (_ & PRE & PB & SHB0 & SZV & SZP & RVA & RPA & _ & PL0 & PLO & RPG & RPS & _).
      pose proof (HA.u8_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (U1 & _ & _ & _).
      change (HS.u8DA d) with (KM.u8f d) in U1.
      assert (SR : 0 <= fst (KM.u8f d) < 256) by (rewrite U1; apply U8.u8_val_range).
      pose proof (u8f_sndAU d c E3 E5) as ES1u.
      pose proof (u8_pc_rangeAU d c E3 E5 ltac:(clear - CUR; lia)) as PCR1.
      assert (PLP1 : 0 < zlength (d_prog (snd (KM.u8f d)))) by (rewrite ES1u; cbn [d_prog sd_pc]; exact PLP).
      (* the machine: the arm's entry, dsl_u8 (sel) *)
      apply ZA.implMDA_prefix.
      apply (VW.AU_tr_VCN RNG _ F SPE c m FR fc);
        [ exact VIM
        | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
        | exact V | exact WFC | rewrite E3, E5; clear - CUR; lia | exact FP6
        | intros y10 LE; exfalso; rewrite E3, E5 in LE; clear - LE GT4; lia | ].
      intros _.
      eapply ExecF.evtF_cut.
      { unfold lregsA.
        apply (dsl_u8_specA_r2 RNG (ac_sp F) (V_A F) c (to_bytes (d_prog d)) (ac_lo F) m FR fc);
          [ exact V | exact PB | exact MEMI | exact PRE | exact STK
          | clear - ALS; unfold ARM_STACK_A in *; lia
          | clear - ALO; lia
          | right; clear - VF ALS; unfold VSIZE, ARM_STACK_A in *; lia
          | exact PLO | exact PL0 | exact SHB0 | exact SZV | exact SZP | exact RVA | exact RPA | exact VIM
          | eapply ExecF.rng_sub'; [exact FP1| clear - TOP; lia]
          | exact FP3 | exact FP6 | exact FP7 | exact RPG | exact RPS ]. }
      intros ms2 (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & SHB2 & SZV2 & SZP2).
      (* the invariant after the first read (the site munches 16 bytes below sp) *)
      assert (CL1 : MINV F RNG (sd_pc d (U8.u8_pc c)) st m2 /\ sprivA F SPE sl sv m2 /\ PRES F SPE m m2).
      { eapply (vpc_closeAU F K SPE RNG d st m m2 sl sv c LA LBL errv (U8.u8_pc c) 16 SP MO SPR);
          [ exact PCR1 | clear; lia | exact V2 | exact MU2 | exact WM2 | exact MI2 | exact ST2 ]. }
      rewrite <- ES1u in CL1. destruct CL1 as (MI1 & SPR1 & PR1).
      replace (ret_pc (Z_to_bv 64 VW.AU_TR_VCNR1)) with (Z_to_bv 64 VW.AU_TR_VCNR1)
        by (symmetry; apply ret_pc_even; clear; unfold VW.AU_TR_VCNR1; cbn; lia).
      rewrite <- U1.
      apply ExecF.evtF_done. cbv beta.
      eapply IK.implMDA_mono.
      { eapply (count_tailAU F K SPE RNG (snd (KM.u8f d)) st m2 sl sv (fst (KM.u8f d)) (fst (KM.u32f (snd (KM.u8f d))))
                  (snd (KM.u32f (snd (KM.u8f d)))));
          [ exact SP | exact FP | exact MI1 | exact SPR1 | exact SINV | exact FRM | exact SR | exact PLP1
          | rewrite ES1u; cbn [d_out_bytes sd_pc]; clear - RM2; lia
          | rewrite ES1u; cbn [d_n_fail sd_pc]; clear - RM1; lia
          | reflexivity | reflexivity ]. }
      intros r s' RNG' ms' PO. eapply vpost_earlierAU; [exact PR1| exact PO].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** slot_tailAU: from the first read's return (+ 0x26c4, a0 = slot) to the end: dsl_u8 (kind), the close, the
      range line (slot >= 16, ra = the fail tail) or V.h[slot].kind, the want/got line (ra + 0x33bc) and the compare *)
  (* ------------------------------------------------------------------ *)
  Lemma slot_tailAU : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d1 : DS) (st : PStateA) (m1 : mem)
      (sl : trslotsA) (sv : svregs) (slot kind : Z) (d2 : DS)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d1 st m1 -> sprivA F SPE sl sv m1 -> slots_invA F K sl ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    0 <= slot < 256 -> 0 < zlength (d_prog d1) ->
    d_out_bytes d1 + 239 < 2^63 -> d_n_fail d1 + 1 < 2^63 ->
    kind = fst (KM.u8f d1) -> d2 = snd (KM.u8f d1) ->
    IA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
         (if Z.of_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.DSL_HANDLES OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz) <=? slot then
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote psa_so set_so_psa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz
                 (DslBytes.s "expect slot slot="%string ++ udecZ slot ++ DslBytes.s " range FAIL"%string ++ [10]))
              (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret false)
          else
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at (Z.to_N slot))
              (fun e =>
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote psa_so set_so_psa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz
                      (DslBytes.s "expect slot slot="%string ++ udecZ slot ++ DslBytes.s " want="%string ++ udecZ kind
                       ++ DslBytes.s " got="%string ++ sdecZ (h_kind e) ++ DslBytes.s " "%string
                       ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.kind_matches_u (h_kind e) kind)
                       ++ [10]))
                   (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.kind_matches_u (h_kind e) kind))))
         KOK d2) st
      (VPOST F K SPE RNG sl sv m1)
      (MS (lregsA F SPE x1 x5 x6 x7 (wz slot) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz 16) x22 x25 x28 x29 x30 x31)
          FR (wz VW.AU_TR_VSLR1) fc None m1 (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d1 st m1 sl sv slot kind d2 x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV FRM SR PLP OB NF EK ED2.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d1 st m1 c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d1 st m1 c)); exists LA, LBL, errv; exact MO).
    pose proof (vw_cur _ WF) as CUR.
    pose proof (vrd_factsAU F K SPE RNG d1 st m1 c SP FP MC PLP)
      as (_ & PRE & PB & SHB0 & SZV & SZP & RVA & RPA & _ & PL0 & PLO & RPG & RPS & _).
    pose proof (HA.u8_simA hp (ac_pay F) (ac_cfg F) d1 c REL WF) as (U1 & R1 & W1 & _).
    change (HS.u8DA d1) with (KM.u8f d1) in U1, R1, W1.
    rewrite <- EK in U1. rewrite <- ED2 in R1, W1.
    assert (ES2 : d2 = sd_pc d1 (U8.u8_pc c)) by (rewrite ED2; apply u8f_sndAU; [exact E3| exact E5]).
    pose proof (u8_pc_rangeAU d1 c E3 E5 ltac:(clear - CUR; lia)) as PCR2.
    assert (KR : 0 <= kind < 256) by (rewrite U1; apply U8.u8_val_range).
    pose proof R1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                      & HSR & _).
    pose proof (U8.u8_wf c WFC ltac:(rewrite E3, E5; clear - CUR; lia)) as WFv.
    pose proof PRE as (_ & V8 & _).
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0.
      clear. Z.div_mod_to_equations. lia. }
    assert (S1B : 0 <= ac_s1 F /\ ac_s1 F + 480 <= 2^64)
      by (clear - ES1 ALS ALO AAB AB47 AL; unfold ARM_STACK_A in *; lia).
    assert (RS1 : ExecF.rng RNG (ac_s1 F) 480)
      by (eapply ExecF.rng_sub'; [exact FP1| clear - ES1 ESP TS TOPB ALS ALO; unfold ARM_STACK_A in *; lia]).
    (* the machine: + 0x26c4 mv s2,a0 ; mv a0,s10 ; jal dsl_u8 (ra + 0x26d0) *)
    apply ZA.implMDA_prefix.
    apply (VW.AU_tr_VSL1 RNG _ F SPE m1 FR fc).
    eapply ExecF.evtF_cut.
    { unfold lregsA.
      apply (dsl_u8_specA_r2 RNG (ac_sp F) (V_A F) c (to_bytes (d_prog d1)) (ac_lo F) m1 FR fc);
        [ exact V | exact PB | exact MEMI | exact PRE | exact STK
        | clear - ALS; unfold ARM_STACK_A in *; lia
        | clear - ALO; lia
        | right; clear - VF ALS; unfold VSIZE, ARM_STACK_A in *; lia
        | exact PLO | exact PL0 | exact SHB0 | exact SZV | exact SZP | exact RVA | exact RPA | exact VIM
        | eapply ExecF.rng_sub'; [exact FP1| clear - TOP; lia]
        | exact FP3 | exact FP6 | exact FP7 | exact RPG | exact RPS ]. }
    intros ms3 (z1 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3 & ST3 & SHB3 & SZV3 & SZP3).
    replace (ret_pc (Z_to_bv 64 VW.AU_TR_VSLR2)) with (Z_to_bv 64 VW.AU_TR_VSLR2)
      by (symmetry; apply ret_pc_even; clear; unfold VW.AU_TR_VSLR2; cbn; lia).
    rewrite <- U1.
    (* the invariant after the second read *)
    assert (CL : MINV F RNG (sd_pc d1 (U8.u8_pc c)) st m3 /\ sprivA F SPE sl sv m3 /\ PRES F SPE m1 m3).
    { eapply (vpc_closeAU F K SPE RNG d1 st m1 m3 sl sv c LA LBL errv (U8.u8_pc c) 16 SP MO SPR);
        [ exact PCR2 | clear; lia | exact V3 | exact MU3 | exact WM3 | exact MI3 | exact ST3 ]. }
    rewrite <- ES2 in CL. destruct CL as ((c2 & MC2) & SPR3 & PR3).
    pose proof (au_v4_cellsA F K SPE sl sv m3 SPR3 SINV) as (_ & C8n & _ & C368 & C392 & C448).
    assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (rewrite ES2; cbn [d_out_bytes sd_pc]; exact OB).
    assert (NF2 : d_n_fail d2 + 1 < 2^63) by (rewrite ES2; cbn [d_n_fail sd_pc]; exact NF).
    (* + 0x26d0: slot >= 16 -> the range line ; else V.h[slot].kind, the want/got line *)
    apply (VW.AU_tr_VSL2 RNG _ F SPE slot kind (set_pc c (U8.u8_pc c)) m3 FR fc);
      [ exact RVA | exact VIM | exact V8 | exact V3 | exact WFv | exact SZV3 | exact FP6 | exact FP7
      | exact (proj1 S1B) | exact (proj2 S1B) | exact RS1 | exact C8n | exact C368 | exact C392 | exact C448
      | exact SR | exact KR | | ].
    - (* the range line, then the fail tail (the line's return address) *)
      intros GE16. apply ExecF.evtF_done. cbv beta.
      change (Z.of_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.DSL_HANDLES OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz)) with 16.
      replace (16 <=? slot) with true by (symmetry; apply Z.leb_le; clear - GE16; lia). cbv iota.
      unfold lregsA.
      eapply IK.implMDA_mono.
      { eapply (T_noteAU F K SPE RNG d2 st m3 sl sv c2 PF.FMT_expect_slot_range _ [PL.PA_u slot]
                  AddrAU.d___str__19 (ac_sp F) AVStmts.A_V_TFAIL [] false
                  x5 x6 x7 (wz slot) z13 z14 z15 x16 x17 (wz slot) x19 (wz 16) x22 x25 x28 x29 x30 x31 FR fc);
          [ exact SP | exact FP | exact MC2 | exact SPR3 | exact SINV | exact FRM
          | clear; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia
          | unfold zlength; cbn [length]; lia
          | clear - A32; Z.div_mod_to_equations; lia
          | bys0 ALS ALO AAB AB47
          | vm_compute; reflexivity
          | cbn [NS.args_staticA NS.arg_staticA app];
            split; [split; [clear - SR; lia| rewrite unsigned_lit by (clear - SR; lia); apply Z.mod_small; clear - SR; lia]| exact I]
          | apply PLN.line_expect_slot_range; clear - SR; lia
          | apply fpc_slot_rangeAU
          | unfold zlength; rewrite !length_app; pose proof (udecZ_lenAU slot) as UL; cbn [length DslBytes.s]; clear - UL; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | exact OB2 | exact NF2
          | apply ret_pc_even; clear; unfold AVStmts.A_V_TFAIL; cbn; lia
          | ].
        intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
        apply ExecF.evtF_done.
        exact (HQ (wz AVStmts.A_V_TFAIL) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz slot) x19 (wz 16) x22 x25 t3 t4 t5 t6). }
      intros r s' RNG' ms' PO. eapply vpost_earlierAU; [exact PR3| exact PO].
    - (* V.h[slot], the want/got line, then the compare site + 0x33bc (s4 = kind of the handle, s3 = want) *)
      intros kd p n LT16 NTH. apply ExecF.evtF_done. cbv beta.
      change (Z.of_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.DSL_HANDLES OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz)) with 16.
      replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; clear - LT16; lia). cbv iota.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at.
      apply AF.implMDA_bind_assocV. apply implMDA_pure_bindAU. cbv beta. cbn [fst snd].
      assert (EK2 : h_kind (nthN (Z.to_N slot) (d_h d2) h_empty) = kd).
      { eapply hkind_relAU; [exact HSR | clear - SR; lia | rewrite (vw_h_len _ W1); clear - SR LT16; lia | exact NTH]. }
      assert (KD : 0 <= kd <= 64).
      { assert (IN : In (nthN (Z.to_N slot) (d_h d2) h_empty) (d_h d2)).
        { rewrite nthN_nth, ZN_natAU. apply nth_In. rewrite (vw_h_len _ W1). clear - SR LT16; lia. }
        pose proof (proj1 (Forall_forall _ _) (vw_h _ W1) _ IN) as (KB & _). rewrite EK2 in KB. exact KB. }
      rewrite EK2.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.kind_matches_u.
      rewrite (m32_smallAU kd) by (clear - KD; lia).
      unfold lregsA.
      eapply IK.implMDA_mono.
      { eapply (T_noteAU F K SPE RNG d2 st m3 sl sv c2 PF.FMT_expect_slot _
                  [PL.PA_u slot; PL.PA_u kind; PL.PA_i kd;
                   PL.PA_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail (kd =? kind))]
                  AddrAU.d___str__20 (ac_sp F) VW.AU_TR_VCMP5 [] (kd =? kind)
                  x5 x6 x7 (wz slot) (wz kind) (wz kd)
                  (wz (if kd =? kind then AddrAU.d_dsl____str__7 else AddrAU.d_dsl____str__8)) x16 x17
                  (wz slot) (wz kind) (wz kd) x22 x25 x28 x29 x30 x31 FR fc);
          [ exact SP | exact FP | exact MC2 | exact SPR3 | exact SINV | exact FRM
          | clear; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia
          | unfold zlength; cbn [length]; lia
          | clear - A32; Z.div_mod_to_equations; lia
          | bys0 ALS ALO AAB AB47
          | vm_compute; reflexivity
          | cbn [NS.args_staticA NS.arg_staticA app];
            split; [split; [clear - SR; lia| rewrite unsigned_lit by (clear - SR; lia); apply Z.mod_small; clear - SR; lia]|];
            split; [split; [clear - KR; lia| rewrite unsigned_lit by (clear - KR; lia); apply Z.mod_small; clear - KR; lia]|];
            split; [split; [clear - KD; lia| rewrite unsigned_lit by (clear - KD; lia); reflexivity]|];
            split; [apply pf_staticAU| exact I]
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail;
            apply PLN.line_expect_slot; [clear - SR; lia| clear - KR; lia| clear - KD; lia]
          | apply fpc_slotAU
          | unfold zlength; rewrite !length_app;
            pose proof (udecZ_lenAU slot) as UL1; pose proof (udecZ_lenAU kind) as UL2; pose proof (sdecZ_lenAU kd) as UL3;
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail;
            destruct (kd =? kind); cbn [length DslBytes.s]; clear - UL1 UL2 UL3; lia
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail; destruct (kd =? kind);
            repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ
                         | apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | exact OB2 | exact NF2
          | apply ret_pc_even; clear; unfold VW.AU_TR_VCMP5; cbn; lia
          | ].
        intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
        apply (VW.AU_tr_VCMP5 RNG' Q' F SPE kd kind m' FR' fc' (wz VW.AU_TR_VCMP5) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                 (wz slot) x22 x25 t3 t4 t5 t6); [clear - KD; lia| clear - KR; lia|].
        apply ExecF.evtF_done.
        exact (HQ (wz VW.AU_TR_VCMP5) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz slot) (wz kind) (wz kd) x22 x25 t3 t4 t5 t6). }
      intros r s' RNG' ms' PO. eapply vpost_earlierAU; [exact PR3| exact PO].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** the row, part 2: V_check_stmtA 5 (slot: the branch on avail, the short line, the first read) *)
  (* ------------------------------------------------------------------ *)
  Theorem AU_V4_SUB14_slot :
    AVStmts.V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 5.
  Proof.
    unfold AVStmts.V_check_stmtA.
    intros F K SPE RNG d st m sl sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM XK SM2 SM1 PC1 SUB.
    destruct ROOM as (RM1 & RM2 & RM3).
    change (AVStmts.A_V_ENTRY 5) with AVStmts.A_V_SLOT.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d st m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c)); exists LA, LBL, errv; exact MO).
    pose proof (vw_cur _ WF) as CUR.
    (* the model: vop_checkD's slot branch *)
    unfold vop_checkD, fr_avail. apply AF.implMDA_bind_assocV. apply implMDA_pure_bindAU. cbv beta zeta. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT. cbn [Z.eqb Pos.eqb]. cbv iota.
    destruct (Z.le_gt_cases (d_fe d - d_pc d) 1) as [LE1|GT1].
    - (* short: the "expect slot short FAIL" line *)
      replace ((2 <=? Z.to_N (d_fe d - d_pc d))%N) with false by (symmetry; apply N.leb_gt; clear - LE1 CUR; lia).
      cbn [negb]. cbv iota.
      apply ZA.implMDA_prefix.
      apply (VW.AU_tr_VSL RNG _ F SPE c m FR fc);
        [ exact VIM
        | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
        | exact V | exact WFC | rewrite E3, E5; clear - CUR; lia | exact FP6 | | ].
      2:{ intros GT. exfalso. rewrite E3, E5 in GT. clear - LE1 GT. lia. }
      intros y10 _. apply ExecF.evtF_done. cbv beta.
      eapply (T_shortAU F K SPE RNG d st m sl sv c PF.FMT_expect_slot_short _ AddrAU.d_dsl____str__18
                x1 x5 x6 x7 y10 x12 x13 x14 x15 x16 x17 x18 x19 (wz 16) x22 x25 x28 x29 x30 x31 FR fc);
        [ exact SP | exact FP | exact MC | exact SPR | exact SINV | exact FRM
        | vm_compute; reflexivity
        | apply PLN.line_expect_slot_short
        | vm_compute; reflexivity
        | unfold zlength; rewrite length_app; cbn [length DslBytes.s]; lia
        | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
        | clear - RM2; lia
        | clear - RM1; lia ].
    - (* slot (dsl_u8), kind (dsl_u8), the handle, the line, the compare *)
      replace ((2 <=? Z.to_N (d_fe d - d_pc d))%N) with true by (symmetry; apply N.leb_le; clear - GT1 CUR; lia).
      cbn [negb]. cbv iota.
      apply AF.implMDA_bind_assocV.
      eapply (implMDA_bind_evalAU RNG _ _ d (fst (KM.u8f d)) (snd (KM.u8f d)) st);
        [ rewrite KM.dsl_u8_eval; destruct (KM.u8f d); reflexivity | ].
      cbv beta.
      apply AF.implMDA_bind_assocV.
      eapply (implMDA_bind_evalAU RNG _ _ (snd (KM.u8f d)) (fst (KM.u8f (snd (KM.u8f d)))) (snd (KM.u8f (snd (KM.u8f d)))) st);
        [ rewrite KM.dsl_u8_eval; destruct (KM.u8f (snd (KM.u8f d))); reflexivity | ].
      cbv beta.
      assert (PLP : 0 < zlength (d_prog d)) by (clear - CUR GT1; unfold Prelim.zlength in *; lia).
      pose proof (vrd_factsAU F K SPE RNG d st m c SP FP MC PLP)
        as (_ & PRE & PB & SHB0 & SZV & SZP & RVA & RPA & _ & PL0 & PLO & RPG & RPS & _).
      pose proof (HA.u8_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (U1 & _ & _ & _).
      change (HS.u8DA d) with (KM.u8f d) in U1.
      assert (SR : 0 <= fst (KM.u8f d) < 256) by (rewrite U1; apply U8.u8_val_range).
      pose proof (u8f_sndAU d c E3 E5) as ES1u.
      pose proof (u8_pc_rangeAU d c E3 E5 ltac:(clear - CUR; lia)) as PCR1.
      assert (PLP1 : 0 < zlength (d_prog (snd (KM.u8f d)))) by (rewrite ES1u; cbn [d_prog sd_pc]; exact PLP).
      (* the machine: the arm's entry, dsl_u8 (slot) *)
      apply ZA.implMDA_prefix.
      apply (VW.AU_tr_VSL RNG _ F SPE c m FR fc);
        [ exact VIM
        | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
        | exact V | exact WFC | rewrite E3, E5; clear - CUR; lia | exact FP6
        | intros y10 LE; exfalso; rewrite E3, E5 in LE; clear - LE GT1; lia | ].
      intros _.
      eapply ExecF.evtF_cut.
      { unfold lregsA.
        apply (dsl_u8_specA_r2 RNG (ac_sp F) (V_A F) c (to_bytes (d_prog d)) (ac_lo F) m FR fc);
          [ exact V | exact PB | exact MEMI | exact PRE | exact STK
          | clear - ALS; unfold ARM_STACK_A in *; lia
          | clear - ALO; lia
          | right; clear - VF ALS; unfold VSIZE, ARM_STACK_A in *; lia
          | exact PLO | exact PL0 | exact SHB0 | exact SZV | exact SZP | exact RVA | exact RPA | exact VIM
          | eapply ExecF.rng_sub'; [exact FP1| clear - TOP; lia]
          | exact FP3 | exact FP6 | exact FP7 | exact RPG | exact RPS ]. }
      intros ms2 (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & SHB2 & SZV2 & SZP2).
      (* the invariant after the first read *)
      assert (CL1 : MINV F RNG (sd_pc d (U8.u8_pc c)) st m2 /\ sprivA F SPE sl sv m2 /\ PRES F SPE m m2).
      { eapply (vpc_closeAU F K SPE RNG d st m m2 sl sv c LA LBL errv (U8.u8_pc c) 16 SP MO SPR);
          [ exact PCR1 | clear; lia | exact V2 | exact MU2 | exact WM2 | exact MI2 | exact ST2 ]. }
      rewrite <- ES1u in CL1. destruct CL1 as (MI1 & SPR1 & PR1).
      replace (ret_pc (Z_to_bv 64 VW.AU_TR_VSLR1)) with (Z_to_bv 64 VW.AU_TR_VSLR1)
        by (symmetry; apply ret_pc_even; clear; unfold VW.AU_TR_VSLR1; cbn; lia).
      rewrite <- U1.
      apply ExecF.evtF_done. cbv beta.
      eapply IK.implMDA_mono.
      { eapply (slot_tailAU F K SPE RNG (snd (KM.u8f d)) st m2 sl sv (fst (KM.u8f d)) (fst (KM.u8f (snd (KM.u8f d))))
                  (snd (KM.u8f (snd (KM.u8f d)))));
          [ exact SP | exact FP | exact MI1 | exact SPR1 | exact SINV | exact FRM | exact SR | exact PLP1
          | rewrite ES1u; cbn [d_out_bytes sd_pc]; clear - RM2; lia
          | rewrite ES1u; cbn [d_n_fail sd_pc]; clear - RM1; lia
          | reflexivity | reflexivity ]. }
      intros r s' RNG' ms' PO. eapply vpost_earlierAU; [exact PR1| exact PO].
  Qed.

  (** the row: both statements of                       *)
  Theorem AU_V4_SUB14_proof :
    AVStmts.V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 2
    /\ AVStmts.V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 5.
  Proof. split; [exact AU_V4_SUB14_count| exact AU_V4_SUB14_slot]. Qed.
End ProofAU.
