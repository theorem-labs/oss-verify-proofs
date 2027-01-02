(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: fp_bw, MAP_NORESERVE, fstepS, implS moved to
   lib/asan_agrees_alloc_forced_only/AsanW/KitCore.v (a file that loads no image, for the walks for any image), into its
   module AProto, which this file Exports; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 7 section
   lemmas. *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: postF moved to lib/asan_agrees_alloc_forced_only/AsanW/KitCore.v (a file that
   loads no image, for the walks for any image), into its module MonadF, which this file Exports; lia's entry points
   first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines
   that clear unused section variables on 33 section lemmas; 16 definitions and lemmas that only the ck/ copies used
   moved to ck/C7.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AProto.v, SHA-256
   13da81066042327f234b92a834a6b12d1f27b256a83c7c95a9261b2a3fceafa0 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/MonadF.v, SHA-256
   0507640187324494b032085398fd71986f6c61ffe855f9ca0a6ca3205830422f; 2 files joined in one, each a module with its old
   name; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/MonadFAndAProto.v, SHA-256
   6d1a4fd21088bdf6bddd87ec942ff2922e6c6227b942eb7840383a5c61c55fdc; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them MonadFAndAProto.<module>: AProto, MonadF. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC
  Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  Decode
  SysStepAndMonadX MachineSteps_MStateAndPropExec MemAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require STree AsanCtrl
  AsanEmbed Prelim StdioAnd5More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg KitCore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require
  NodesAAndSysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module AProto.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    SysStepAndMonadX.SysStep.
Import STree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl.
Export AsanEmbed.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg.
Import NodesAAndSysStepF.SysStepF.
Import STRW_memsetAndRunDraw.RunDraw.
Import KitCore_general.AProto.
Export KitCore.AProto.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1. Context {rc : runConstT}.
Lemma shad_mono : forall a b, a <= b -> shad a <= shad b.
Proof using . intros a b H. unfold shad. rewrite !Z.shiftr_div_pow2 by lia. apply
  Z.add_le_mono_l. apply Z.div_le_mono; lia. Qed.



Lemma fp_ok_bw : forall lz AL, fp_bw (fp_ok lz AL).
Proof using . ltac2:(PinC.pin_clear []).
  intros lz AL b j Hb Hj H k Hk _.
  specialize (H k Hk 0%nat ltac:(lia) ltac:(lia)). rewrite Z.add_0_r in H. exact H.
Qed.

Lemma rng_merge : forall R lo n1 n2, fp_bw R -> 0 <= n1 -> 0 <= n2 ->
  rng R lo n1 -> rng R (lo + n1) n2 -> rng R lo (n1 + n2).
Proof using . ltac2:(PinC.pin_clear []).
  intros R lo n1 n2 BW N1 N2 (A1 & A2 & A) (B1 & B2 & B). split; [exact A1|]. split; [lia|].
  intros b j Hb Hj. apply BW; [lia | lia |]. intros k Hk.
  destruct (Z_lt_le_dec (b + Z.of_nat k) (lo + n1)) as [L|G].
  - apply A; lia.
  - apply B; lia.
Qed.



Lemma fstepS_fstepA : forall n rsp R R', fstepS n rsp R R' -> fstepA n rsp R R'.
Proof using . ltac2:(PinC.pin_clear []). intros n rsp R R' [H _]; exact H. Qed.


Lemma fstepS_id : forall n rsp R,
  match n with NMmap _ _ _ _ | NMunmap _ _ | NBrk _ | NMprotect _ _ _ => False | _ => True end ->
  fstepS n rsp R R.
Proof using . ltac2:(PinC.pin_clear []). intros n rsp R H. split; [apply fstepA_id; exact H|]. destruct n; try exact I;
  destruct H. Qed.


Lemma fstepS_mmap_grant : forall addr len flags rsp R R',
  fstepS (NMmap addr len (PROT_READ + PROT_WRITE) flags) rsp R R' ->
  Z.land flags MAP_NORESERVE = 0 ->
  bv_unsigned (eff_ret rsp) mod page_size = 0 ->
  rng R' (bv_unsigned (eff_ret rsp)) (page_round_up_Z (bv_unsigned (Z_to_bv 64 len)))
  /\ rng R' (shad (bv_unsigned (eff_ret rsp))) (shlen (page_round_up_Z (bv_unsigned (Z_to_bv 64 len)))).
Proof using . ltac2:(PinC.pin_clear []).
  intros addr len flags rsp R R' [HF [HS _]] NR Hal. split.
  - eapply fstepA_mmap_grant; eauto.
  - apply HS; [exact NR | reflexivity | exact Hal].
Qed.


End CANSEC1.

Ltac fstepS_transport HF :=
  lazymatch type of HF with
  | fstepS ?n ?rsp ?RNG ?RNG' =>
      let HA := fresh "HFA" in
      destruct HF as [HA HF]; cbn [fstepS] in HF;
      first [
              lazymatch eval hnf in (fstepA n rsp RNG RNG') with RNG' = RNG => idtac end;
              let E := fresh in assert (E : RNG' = RNG) by exact HA; subst RNG'; clear HA; try clear HF
            | fstep_transport HA; try match type of HF with True => clear HF end ]
  end.
Tactic Notation "fstepS_intro" ident(rsp) ident(RNG') ident(a) ident(HF) ident(Hdec) :=
  intros rsp RNG' a HF Hdec; fstepS_transport HF.

Section CANSEC2. Context {rc : runConstT}.
Lemma implS_ret : forall RNG {R} (r : R) (Q : R -> footprint -> machine_state -> Prop) ms,
  evtF asegs RNG (Q r RNG) ms -> implS asegs RNG (aembed ATOP (SRet r)) (epostF Q) ms.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros RNG R r Q ms H. rewrite aembed_ret. apply implF_ret_ok. exact H.
  Qed.
End CANSEC2.
End AProto.

Module MonadF.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem MemAnd3More.Exec
  ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
  SysStepAndMonadX.SysStep.
Import Prelim StdioAnd5More.Monad StdioAnd5More.Stdio.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto.
Import NodesAAndSysStepF.SysStepF.
Import STRW_memsetAndRunDraw.RunDraw.
Import KitCore_general.MonadF.
Export KitCore.MonadF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1. Context {rc : runConstT}.
Section ImplFLaws.
  Context {node : Type}.
  Variable segs : list Segment.
  Variable atn : node -> footprint -> machine_state -> Prop.
  Variable fst_ : node -> resp -> footprint -> footprint -> Prop.
  Local Notation implF := (@ITreeA.implF node segs atn fst_ _).

  Lemma implF_bind_cong : forall {A B} RNG (t : itree node A) (k1 k2 : A -> itree node B) (Q : B -> footprint -> machine_state -> Prop) ms,
    (forall r RNG' ms', implF RNG' (k1 r) Q ms' -> implF RNG' (k2 r) Q ms') ->
    implF RNG (ITree.bind node t k1) Q ms -> implF RNG (ITree.bind node t k2) Q ms.
  Proof using node segs atn fst_. ltac2:(PinC.pin_clear [@node; @segs; @atn; @fst_]).
    intros A B RNG t; revert RNG. induction t as [r|n k IH]; intros RNG k1 k2 Q ms HK H; cbn [ITree.bind] in *.
    - apply HK. exact H.
    - cbn in H |- *. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp RNG' HF. eapply IH; [exact HK| apply Hk; exact HF].
  Qed.

  Lemma implF_bind_assoc : forall {A B C} RNG (t : itree node A) (g : A -> itree node B) (f : B -> itree node C) Q ms,
    implF RNG (ITree.bind node t (fun x => ITree.bind node (g x) f)) Q ms -> implF RNG (ITree.bind node (ITree.bind node t g) f) Q ms.
  Proof using node segs atn fst_. ltac2:(PinC.pin_clear [@node; @segs; @atn; @fst_]).
    intros A B C RNG t; revert RNG. induction t as [r|n k IH]; intros RNG g f Q ms H; cbn [ITree.bind] in *.
    - exact H.
    - cbn in H |- *. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp RNG' HF. apply IH. apply Hk. exact HF.
  Qed.





End ImplFLaws.

Definition rng0 (RNG : footprint) : Prop := forall b, 0 <= b <= 2^64 -> rng RNG b 0.


Lemma rng0_use : forall RNG b, rng0 RNG -> 0 <= b <= 2^64 -> rng RNG b 0.
Proof using . ltac2:(PinC.pin_clear []). intros RNG b H Hb. exact (H b Hb). Qed.


Section ImplAM.
  Context {St : Type}.
  Local Notation M := (StdioAnd5More.Monad.M St).
  Local Open Scope mspec_scope.


  Definition implAM {A} (RNG : footprint) (c : M A) (s : St) (Q : A -> St -> machine_state -> Prop) (ms : machine_state) : Prop :=
    implS asegs RNG (c s) (epostF (postF RNG Q)) ms.


  Lemma implAM_ret : forall {A} RNG (a : A) s Q ms, evtF asegs RNG (Q a s) ms -> implAM RNG (mret a) s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros A RNG a s Q ms H. unfold implAM, mret. apply implF_ret_ok. cbn.
    eapply evtF_mono; [exact H|]. intros; split; auto. Qed.



  Lemma implAM_bind : forall {A B} RNG (m : M A) (f : A -> M B) s Q1 Q ms,
    implAM RNG m s Q1 ms ->
    (forall a s' ms', Q1 a s' ms' -> implAM RNG (f a) s' Q ms') ->
    implAM RNG (mbind m f) s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    intros A B RNG m f s Q1 Q ms Hm Hf. unfold implAM, mbind in *.
    eapply implF_ebind; [exact Hm|]. intros [a s'] RNG' ms' [-> H]. cbn in *. apply Hf. exact H.
  Qed.

  Lemma implAM_mono : forall {A} RNG (m : M A) s (Q Q' : A -> St -> machine_state -> Prop) ms,
    implAM RNG m s Q ms -> (forall a s' ms', Q a s' ms' -> Q' a s' ms') -> implAM RNG m s Q' ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    intros A RNG m s Q Q' ms H HQ. unfold implAM in *. eapply implF_epost_mono; [exact H|].
    intros [a s'] RNG' ms' [E H']; split; [exact E| apply HQ; exact H'].
  Qed.

  Lemma implAM_sys : forall {A} RNG n (dec : resp -> option A) s Q ms,
    match n with NMmap _ _ _ _ | NMunmap _ _ | NBrk _ | NMprotect _ _ _ => False | _ => True end ->
    evtF asegs RNG (fun ms1 => at_nodeA asegs n RNG ms1 /\
                            forall rsp a, dec rsp = Some a -> evtF asegs RNG (Q a s) (nret ms1 rsp)) ms ->
    implAM RNG (msys n dec) s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    intros A RNG n dec s Q ms Hn H. unfold implAM, msys. apply implF_enode.
    eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp RNG' [a s'] HF E. cbn.
    assert (ER : RNG' = RNG).
    { destruct HF as [HF _]. destruct n; try destruct Hn; cbn in HF; exact HF. }
    subst RNG'. specialize (Hk rsp).
    destruct (dec rsp) as [a'|]; [|discriminate]. inversion E; subst. eapply evtF_mono; [apply Hk; reflexivity|]. intros; split; auto.
  Qed.

  Lemma implAM_upd : forall RNG f s Q ms, evtF asegs RNG (Q tt (f s)) ms -> implAM RNG (mupd f) s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros. unfold implAM, mupd. apply implF_ret_ok. eapply evtF_mono;
    [exact H|]; intros; split; auto. Qed.

  Lemma implAM_evt : forall {A} RNG (c : M A) s Q P ms,
    evtF asegs RNG P ms -> (forall ms', P ms' -> implAM RNG c s Q ms') -> implAM RNG c s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros A RNG c s Q P ms H K. unfold implAM in *. eapply implF_evtF;
    eauto. Qed.

  Lemma implAM_from_evt : forall {A} RNG (c : M A) s Q ms,
    evtF asegs RNG (fun ms' => implAM RNG c s Q ms') ms -> implAM RNG c s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros A RNG c s Q ms H. eapply implAM_evt; [exact H|]. intros ms' H';
    exact H'. Qed.

  Lemma implAM_bind_assoc : forall {A B C} RNG (m : M A) (g : A -> M B) (f : B -> M C) s Q ms,
    implAM RNG (mbind m (fun a => mbind (g a) f)) s Q ms -> implAM RNG (mbind (mbind m g) f) s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    intros A B C RNG m g f s Q ms H. unfold implAM, mbind, ebind in *.
    apply implF_bind_assoc. eapply implF_bind_cong; [| exact H].
    intros [|[a s']] RNG' ms'; cbn [ITree.bind fst snd]; intros H'; exact H'.
  Qed.

  Lemma implAM_retb : forall {A B} RNG (a : A) (f : A -> M B) (s : St) Q ms,
    implAM RNG (f a) s Q ms -> implAM RNG (mbind (mret a) f) s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros A B RNG a f s Q ms H. exact H. Qed.


  Lemma implAM_sysk : forall {A B} RNG (n : node) (dec : resp -> option A) (k : A -> M B) (s : St) Q ms,
    match n with NMmap _ _ _ _ | NMunmap _ _ | NBrk _ | NMprotect _ _ _ => False | _ => True end ->
    evtF asegs RNG (fun ms1 => at_nodeA asegs n RNG ms1 /\
                            (forall rsp a, dec rsp = Some a -> implAM RNG (k a) s Q (nret ms1 rsp))) ms ->
    implAM RNG (mbind (msys n dec) k) s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    intros A B RNG n dec k s Q ms Hn H. unfold implAM, mbind, msys, ebind, enode in *. cbn [ITree.bind ITreeA.implF].
    eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp RNG' HF.
    assert (ER : RNG' = RNG).
    { destruct HF as [HF _]. destruct n; try destruct Hn; cbn in HF; exact HF. }
    subst RNG'. destruct (dec rsp) as [a|] eqn:E; cbn [ITree.bind fst snd].
    - exact (Hk rsp a E).
    - apply implF_ret_unr.
  Qed.


  Lemma implAM_post_evt : forall {A} RNG (c : M A) s (Q Q' : A -> St -> machine_state -> Prop) ms,
    implAM RNG c s Q ms -> (forall a s' ms', Q a s' ms' -> evtF asegs RNG (Q' a s') ms') -> implAM RNG c s Q' ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    intros A RNG c s Q Q' ms H HQ. unfold implAM in *. eapply implF_epost_evtF; [exact H|].
    intros [a s'] RNG' ms' [-> H']; cbn. eapply evtF_mono; [apply HQ; exact H'|]. intros; split; auto.
  Qed.
  Lemma implAM_post_evt' : forall {A} RNG (c : M A) s (Q Q' : A -> St -> machine_state -> Prop) ms,
    implAM RNG c s Q ms -> (forall a s' ms', Q a s' ms' -> evtF asegs RNG (Q' a s') ms') -> implAM RNG c s Q' ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros. eapply implAM_post_evt; eauto. Qed.

  Section So.
    Context (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
    Lemma implAM_rdso : forall {A} RNG (f : stdout_st -> M A) (s : St) Q ms,
      implAM RNG (f (get_so s)) s Q ms -> implAM RNG (mbind (rd_so get_so) f) s Q ms.
    Proof using St get_so. ltac2:(PinC.pin_clear [@St; @get_so]). intros A RNG f s Q ms H. exact H. Qed.
    Lemma implAM_updso : forall {A} RNG (g : stdout_st -> stdout_st) (f : unit -> M A) (s : St) Q ms,
      implAM RNG (f tt) (set_so (g (get_so s)) s) Q ms -> implAM RNG (mbind (upd_so get_so set_so g) f) s Q ms.
    Proof using St get_so set_so. ltac2:(PinC.pin_clear [@St; @get_so; @set_so]). intros A RNG g f s Q ms H. exact H.
      Qed.
  End So.
End ImplAM.

End CANSEC1.
Arguments implAM {St A} RNG c s Q ms.
End MonadF.
