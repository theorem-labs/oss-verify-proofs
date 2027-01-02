(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/TargetSafe.v (lines 16-21, 25-28, 31-62),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ModelInv.v (lines 17-26, 35-53, 55-58,
   72-136, 141-182, 190-223, 252-257, 262-266, 273-286, 310-350, 357-385, 390-475, 490-491, 502-522) and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ModelOK.v (lines 17-39 and 41-51:
   prog_model_ok and its two plain instances, here prog_model_ok_mf and prog_model_ok_plain_mf, at every budget and
   without the bounds only never_forced read), all at theorem-labs/oss-verify-proofs@07c9dc0b0c67: the program's model
   invariant over the may-fail node relation, each name with the suffix _mf, mspecP and its rules read as mspec_mf,
   TargetSafe's M written Monad.M, and nstep_exit_none given its arguments in exit_model_spec_mf; prog_model_ok_fo is
   new; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof
   using lines that clear unused section variables on 8 section lemmas; it now imports
   asan_agrees_alloc_forced_only/Spec/KStep.v (for splits), which holds the kept copy; the Requires of MFNodes and
   MFSafe removed, as other Requires of this file already load them (the Imports of MFNodes and MFSafe kept);
   Spec/TargetSafe left out of the Require lines (Spec/TargetSafe.v is deleted). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: in prog_with_GI_mf each premise of the main-model lemma gets its own tactic, in
   order, instead of a search over all of them. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/PTotal.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its Require of Spec/RSim made one of ck/PATot (RSim's tglob and
   STOT, word for word), so that it does not load Spec/RSim; lia's entry points first run ZArithSel's hypothesis
   selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables on 17
   section lemmas. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/EquivPA.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: lines 97-98, 108-115, 156-157, 264-268, 280-281, 305-316, 319-327,
   334-339, 422-427, 430-433, 439 and 442-459, some renamed (PasA, AIP, P_malloc, P_free, treeA here PasM, AIM,
   M_malloc, M_free, progM) and some changed (tglob_prog, AIM_init and the Start section over any image with img_ok, at
   every budget from 2 GiB); the other lemmas are new; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); Proof using lines that clear unused section variables on 2 section
   lemmas; a duplicate definition deleted (one copy is kept in asan_agrees_alloc_forced_only/Spec/LB_Raw.v); it now
   imports asan_agrees_alloc_forced_only/Spec/LB_Raw.v (for GT), which holds the kept copy. *)
(* Modified by Theorem Labs, 2026-12: 3 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; comments that gave
   a merged file's path give its new place; lines that got too long are broken; 9 comments are reworded in the modules
   MFModel (5), PTotal (2), PAMusl (2); a new comment says what the modules hold; the proofs are the sources' own; the
   sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/ck/MFModel.v,
   sha256 75dd18729b579a294f007bffba92b75561516c0d7d98a8f899157d6f3f4e19f8;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PTotal.v,
   sha256 ab0753945ef4244ba9a37edc0ecc2b519ed3989c8136a7b8976f61172e9a1c57;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PAMusl.v,
   sha256 a6ed292178e8a030123e4e726d65b771f45cd9f542a7a36433b80822f19a19de. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/ck/ModelMayFailSafetyAndMallocngTraces.v, SHA-256
   7395ee4d0d0573d010d064b8fe0f66d90d0020dc322971f5e2741f67cb08731d and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/EquivPA.v, SHA-256
   3343b939e33d9ef3258edee5b8eff1a298ef1d5c1bd800ee9a82b6fda916fda3; the model's choices as a game; game_plain_small
   follows equiv_core_preD and equiv_PP_D; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/ModelGame.v, SHA-256
   7e766012212e2fd2a80fbfe6b35817a6d88f64f612b782b849d8233d8e63dbe3; with the module paths of this target. *)
(** * ck/ModelGame: the model's traces do not depend on the branches at its choices

    The program's model leaves one thing open: whether the library takes the window buffer in a call
    ([Spec/CRSimAnd7More.HarnessC.fuzz_one]).  [Spec/EquivPAAnd2More.EquivPA] proves that the plain and the UBSan
    program have the same traces whatever is taken on either side.  Here is the same fact over the choice trees
    ([Lib/CTreeGame.v]), for the plain program and the program on any image that meets [small_image]: a trace that one
    has for some branches, the other has for all of them ([game_plain_small]).  So each program's own traces are the
    same for all branches ([game_self]). The proofs follow [EquivPA.equiv_core_preD] and [EquivPA.equiv_PP_D]. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  RegsEquivAnd2More InitMem CTree CTreeGame.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  RegsEquivAnd2More.Image InitMem CTree CTreeGame.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require StdioAnd5More
  KStepAnd2More Prog RSimAnd8More CRSimAnd7More AsanProgDepsAnd2More KEv LB_WNtfAnd7More EquivPAAnd2More
  LB_MainAndModelOKC RSimProgAnd5More.
Import StdioAnd5More.Monad KStepAnd2More.PState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog RSimAnd8More.CMonad
  CRSimAnd7More.ProgC AsanProgDepsAnd2More.ProgA RSimAnd8More.RSim CRSimAnd7More.CRSim KEv LB_WNtfAnd7More.ModelInv
  EquivPAAnd2More.PTotal LB_MainAndModelOKC.LB_Main LB_MainAndModelOKC.ModelOKC RSimProgAnd5More.EquivProg
  EquivPAAnd2More.EquivPA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require ImgFacts
  MallocAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainU0 Require Import UImg.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** ** A program that never returns *)

Lemma angel_after_empty : forall {S R} step exit_ (c : ctree node (exc (Empty_set * S)))
    (f : Empty_set * S -> ctree node (exc R)) mo tr,
  angel step exit_ (cebind c f) mo tr Kend <-> angel step exit_ c mo tr Kend.
Proof.
  intros S R step exit_ c f mo tr. unfold cebind. rewrite angel_cbind.
  split; intros H; (eapply angel_mono; [exact H |]); intros [| [[] ?]] mo' tr' HK; exact HK.
Qed.

Lemma demon_after_empty : forall {S R} step exit_ (c : ctree node (exc (Empty_set * S)))
    (f : Empty_set * S -> ctree node (exc R)) mo tr,
  demon step exit_ (cebind c f) mo tr Kend <-> demon step exit_ c mo tr Kend.
Proof.
  intros S R step exit_ c f mo tr. unfold cebind. rewrite demon_cbind.
  split; intros H; (eapply demon_mono; [exact H |]); intros [| [[] ?]] mo' tr' HK; exact HK.
Qed.

Lemma tglob_tall : forall step Phi {R} (t : itree node R) mo,
  tglob step Phi t mo -> tall step Phi (fun _ _ => True) t mo.
Proof.
  intros step Phi R t. induction t as [r | n k IH]; intros mo H; [exact I |].
  destruct H as [Hn Hk]. split; [exact Hn |]. intros rsp mo' evs Hst. exact (IH rsp mo' (Hk _ _ _ Hst)).
Qed.

(** The nodes' fact of [Spec/EquivPAAnd2More.PTotal], from every resolution to the choice tree. *)
Lemma call_prog : forall segs rs en inp mo,
  (forall D, tglob nstep PhiP (progD D segs rs inp en) mo) ->
  call nstep PhiP (fun _ _ => True) (prog_withC rs (argv_Z (in_argv inp)) (ps_init (reservedZ segs) (entry_atop en)))
    mo.
Proof.
  intros segs rs en inp mo H.
  assert (HC : call nstep PhiP (fun _ _ => True) (progC_tree segs rs inp en) mo).
  { apply (call_of_res _ _ _ _ []). intros D. rewrite res_progC_tree. apply tglob_tall. exact (H D). }
  unfold progC_tree, cebind in HC. apply call_cbind in HC.
  exact (call_mono _ _ _ _ _ _ _ HC (fun _ _ h => h) (fun _ _ _ => I)).
Qed.

(** ** The images the model is safe on

    The bounds that [Spec/LB_MainAndModelOKC.ModelOKC.prog_model_ok_D] and
    [Spec/LB_MainAndModelOKC.LB_Main.never_forced_D] take of an image. *)
Definition small_image (segs : list Segment) : Prop :=
  0 < reserved_top (segments_reserved segs)
  /\ reserved_top (segments_reserved segs) + brk_aslr_max + 4 * MallocAnd3More.Malloc.PGSZ <= alloc_ceiling_lo
  /\ reserved_top (segments_reserved segs) + brk_aslr_max + 2 ^ 34 + 8 * MallocAnd3More.Malloc.PGSZ <=
    RSimAnd8More.Gap.FLOOR
  /\ live_bytes (segments_reserved segs) <= 2 ^ 30
  /\ reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33.

Lemma small_plain : small_image psegs.
Proof.
  exact (conj ImgFacts.top_pos_plain (conj ImgFacts.ceil_plain (conj ImgFacts.floor_plain
           (conj ImgFacts.resv_plain ImgFacts.low_plain)))).
Qed.

Lemma small_ubsan : small_image usegs.
Proof.
  exact (conj ImgFacts.top_pos_ubsan (conj ImgFacts.ceil_ubsan (conj ImgFacts.floor_ubsan
           (conj ImgFacts.resv_ubsan ImgFacts.low_ubsan)))).
Qed.

Lemma small_model_ok : forall segs pc ph lim D rs en inp, small_image segs -> 2 ^ 31 <= lim ->
  valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  leaves_unreachable_m nstep (progD D segs rs inp en) (mo0 segs lim en inp)
  /\ tsafe nstep nsafe (progD D segs rs inp en) (mo0 segs lim en inp).
Proof.
  intros segs pc ph lim D rs en inp (H1 & H2 & H3 & H4 & H5) Hlim He Hi.
  exact (prog_model_ok_D D segs rs pc ph lim en inp H1 H2 H3 H4 Hlim He Hi H5).
Qed.

Lemma small_tglob : forall segs pc ph lim D rs en inp, small_image segs -> 2 ^ 31 <= lim ->
  valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  tglob nstep PhiP (progD D segs rs inp en) (mo0 segs lim en inp).
Proof.
  intros segs pc ph lim D rs en inp HS Hlim He Hi. apply tglob_PhiP_intro.
  - exact (mo0_minv segs pc ph lim en inp He (valid_input_either_va_size _ Hi) (valid_input_either_reader _ Hi)).
  - destruct en. reflexivity.
  - exact (proj2 (small_model_ok segs pc ph lim D rs en inp HS Hlim He Hi)).
  - destruct HS as (H1 & H2 & H3 & H4 & H5).
    exact (never_forced_D D segs rs pc ph lim en inp H1 H2 H3 H4 Hlim He Hi H5).
Qed.

Lemma small_init : forall segs pc ph lim en inp, small_image segs ->
  valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  AI PasA nstep PhiP minv KP [] (ps_init (reservedZ segs) (entry_atop en)) (mo0 segs lim en inp).
Proof.
  intros segs pc ph lim en inp (Hpos & Hceil & _ & _ & Hlow) He Hi.
  pose proof (valid_input_either_reader _ Hi) as Hrd.
  destruct en as [sp brk0 mbase rnd]. rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hi) in He.
  destruct He as ((Hsp1 & Hsp2 & _) & Hbrk & (Hmb & _) & _).
  unfold mo0, entry_atop. cbn [en_brk en_mmap_base en_sp AI KP]. unfold AIP. cbn [map].
  eapply OWN_weakG; [apply (GI_init segs brk0 mbase sp lim inp _ _ Hbrk Hpos (conj Hsp1 Hsp2) eq_refl Hceil Hlow Hmb
    Hrd) |].
  intros _. exact I.
Qed.

(** ** The plain program and the same program on another small image *)

Theorem game_plain_small : forall segsX pcX phX lim limX rs rs' en en' inp,
  small_image segsX -> 2 ^ 31 <= lim -> 2 ^ 31 <= limX ->
  valid_entry (mkImage psegs p_init_pc p_phdrs) en inp -> valid_entry (mkImage segsX pcX phX) en' inp ->
  valid_input_either inp -> forall tr,
  (angel nstep nexit (progC_tree psegs rs inp en) (mo0 psegs lim en inp) tr Kend ->
   demon nstep nexit (progC_tree segsX rs' inp en') (mo0 segsX limX en' inp) tr Kend)
  /\ (angel nstep nexit (progC_tree segsX rs' inp en') (mo0 segsX limX en' inp) tr Kend ->
      demon nstep nexit (progC_tree psegs rs inp en) (mo0 psegs lim en inp) tr Kend).
Proof.
  intros segsX pcX phX lim limX rs rs' en en' inp HS Hlim HlimX He He' Hi tr. pose proof Hi as (Hargv & _).
  pose proof (prog_pairC PasA nstep PhiP minv rs rs' KP lim Hlim startup startup_startup (argv_Z (in_argv inp))
                (fun _ _ _ _ _ _ => False) (argv_Z_pieces' _ Hargv)) as HP.
  change (cmbind (clift startup) (fun _ : unit => CRSimAnd7More.ProgAC.progA_mainC PasA rs' (argv_Z (in_argv inp))))
    with (prog_withC rs' (argv_Z (in_argv inp))) in HP.
  pose proof (crsim_game _ _ _ _ _ _ _ _ _ _ _ _ (ps_init (reservedZ segsX) (entry_atop en')) (mo0 segsX limX en' inp)
    HP
                (RX_init PasA nstep PhiP minv KP lim en inp _ _ He Hi (small_init segsX pcX phX limX en' inp HS He' Hi)
                   eq_refl (m_fds_mo0 _ _ _ _) (m_fs_mo0 _ _ _ _) (Z.le_refl 0))
                (call_prog psegs rs en inp _
                   (fun D => small_tglob psegs p_init_pc p_phdrs lim D rs en inp small_plain Hlim He Hi))
                (call_prog segsX rs' en' inp _
                   (fun D => small_tglob segsX pcX phX limX D rs' en' inp HS HlimX He' Hi)) tr) as [G1 G2].
  unfold progC_tree. rewrite !angel_after_empty, !demon_after_empty. split; [exact G1 | exact G2].
Qed.

(** The program on a small image against itself: a trace for some branches is a trace for all of them. *)
Corollary game_self : forall segs pc ph lim rs en inp, small_image segs -> 2 ^ 31 <= lim ->
  valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp -> forall tr,
  angel nstep nexit (progC_tree segs rs inp en) (mo0 segs lim en inp) tr Kend ->
  demon nstep nexit (progC_tree segs rs inp en) (mo0 segs lim en inp) tr Kend.
Proof.
  intros segs pc ph lim rs en inp HS Hlim He Hi tr H.
  destruct (game_plain_small segs pc ph lim lim rs rs (toP en) en inp HS Hlim Hlim (toP_valid segs pc ph en inp He) He
    Hi tr)
    as [G1 G2].
  exact (G1 (demon_angel _ _ _ _ _ _ (G2 H))).
Qed.
