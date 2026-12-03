(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate Infl6p to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6S/Infl6.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateFast.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateArms.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateGarbBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateGarb.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvLoop.
From Stdlib Require Import NArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import CatExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import CatSim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import SeqExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import StoreOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvApi.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvCall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import HarnessKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import HarnessFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require Import InflWb0.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflArmLib6cp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflArmLib6dp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflDisp6p.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import UpdWin6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateRc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateCall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import AdlerModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZChecksum.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflLoop6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import Callee6ip.

Module InflLv.
 
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateGarbBase.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateGarb.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvLoop.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.
 

 
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Definition pk5 (w : iw) : Z * Z * Z * Z * Z :=
  (is_check (w_s w), is_wrap (w_s w), is_flags (w_s w), ir_out (w_r w), ir_left (w_r w)).
Definition ol (w : iw) : Z * Z := (ir_out (w_r w), ir_left (w_r w)).
Definition eqo (w : iw) : Prop := ir_out (w_r w) = ir_left (w_r w).
Definition LVR (w w' : iw) : Prop := eqo w' \/ pk5 w' = pk5 w.

 
Lemma LVR_trans : forall w1 w2 w3, LVR w1 w2 -> LVR w2 w3 -> LVR w1 w3.
Proof.
  intros w1 w2 w3 [A|A] [B|B]; try (left; exact B).
  - left. unfold eqo, pk5 in *. congruence.
  - right. congruence.
Qed.
Lemma eqo_of_ol : forall w w', ol w' = ol w -> eqo w -> eqo w'.
Proof. intros w w' E H. unfold ol, eqo in *. congruence. Qed.
Lemma LVR_eqo : forall w w', eqo w -> LVR w w' -> eqo w'.
Proof. intros w w' H [A|A]; [exact A|]. unfold eqo, pk5 in *. congruence. Qed.

 
Definition KP {A} (m : AM A) : Prop :=       
  forall w, match m w with ARun _ w' => pk5 w' = pk5 w | ALeave w' => pk5 w' = pk5 w | ARet _ _ => True end.
Definition KO {A} (m : AM A) : Prop :=       
  forall w, match m w with ARun _ w' => ol w' = ol w | ALeave w' => ol w' = ol w | ARet _ _ => True end.
Definition GD {A} (m : AM A) : Prop :=       
  forall w, match m w with ARun _ w' => LVR w w' | ALeave w' => LVR w w' | ARet _ _ => True end.
Definition GE {A} (m : AM A) : Prop :=       
  forall w, match m w with ARun _ w' => eqo w' | ALeave w' => eqo w' | ARet _ _ => True end.
Definition NL {A} (m : AM A) : Prop := forall w w', m w <> ALeave w'.                  
Definition LV {A} (m : AM A) : Prop := forall w w', m w = ALeave w' -> LVR w w'.       
Definition LE {A} (m : AM A) : Prop := forall w w', eqo w -> m w = ALeave w' -> eqo w'.   

 
 
 
Lemma KO_of_KP : forall {A} (m : AM A), KP m -> KO m.
Proof. intros A m H w. specialize (H w). unfold pk5, ol in *. destruct (m w); [congruence|congruence|exact I]. Qed.
Lemma GD_of_KP : forall {A} (m : AM A), KP m -> GD m.
Proof. intros A m H w. specialize (H w). destruct (m w); [right; exact H|right; exact H|exact I]. Qed.
Lemma GD_of_GE : forall {A} (m : AM A), GE m -> GD m.
Proof. intros A m H w. specialize (H w). destruct (m w); [left; exact H|left; exact H|exact I]. Qed.
Lemma LV_of_GD : forall {A} (m : AM A), GD m -> LV m.
Proof. intros A m H w w' E. specialize (H w). rewrite E in H. exact H. Qed.
Lemma LV_of_KP : forall {A} (m : AM A), KP m -> LV m.
Proof. intros A m H. apply LV_of_GD, GD_of_KP, H. Qed.
Lemma LV_of_NL : forall {A} (m : AM A), NL m -> LV m.
Proof. intros A m H w w' E. exfalso. exact (H w w' E). Qed.
Lemma LE_of_KO : forall {A} (m : AM A), KO m -> LE m.
Proof. intros A m H w w' He E. specialize (H w). rewrite E in H. exact (eqo_of_ol w w' H He). Qed.
Lemma LE_of_LV : forall {A} (m : AM A), LV m -> LE m.
Proof. intros A m H w w' He E. exact (LVR_eqo w w' He (H w w' E)). Qed.
Lemma LE_of_NL : forall {A} (m : AM A), NL m -> LE m.
Proof. intros A m H w w' He E. exfalso. exact (H w w' E). Qed.

 
 
 
Lemma KP_bind : forall {A B} (m : AM A) (f : A -> AM B), KP m -> (forall a, KP (f a)) -> KP (abind m f).
Proof.
  intros A B m f Hm Hf w. unfold abind. specialize (Hm w). destruct (m w) as [a w'|w'|rc w']; [| exact Hm | exact I].
  specialize (Hf a w'). destruct (f a w'); congruence.
Qed.
Lemma KO_bind : forall {A B} (m : AM A) (f : A -> AM B), KO m -> (forall a, KO (f a)) -> KO (abind m f).
Proof.
  intros A B m f Hm Hf w. unfold abind. specialize (Hm w). destruct (m w) as [a w'|w'|rc w']; [| exact Hm | exact I].
  specialize (Hf a w'). destruct (f a w'); congruence.
Qed.
Lemma GD_bind : forall {A B} (m : AM A) (f : A -> AM B), GD m -> (forall a, GD (f a)) -> GD (abind m f).
Proof.
  intros A B m f Hm Hf w. unfold abind. specialize (Hm w). destruct (m w) as [a w'|w'|rc w']; [| exact Hm | exact I].
  specialize (Hf a w'). destruct (f a w') as [b w''|w''|rc w'']; [| | exact I]; exact (LVR_trans _ _ _ Hm Hf).
Qed.
Lemma GE_bind1 : forall {A B} (m : AM A) (f : A -> AM B), GE m -> (forall a, KO (f a)) -> GE (abind m f).
Proof.
  intros A B m f Hm Hf w. unfold abind. specialize (Hm w). destruct (m w) as [a w'|w'|rc w']; [| exact Hm | exact I].
  specialize (Hf a w'). destruct (f a w') as [b w''|w''|rc w'']; [| | exact I]; exact (eqo_of_ol _ _ Hf Hm).
Qed.
Lemma GE_bind2 : forall {A B} (m : AM A) (f : A -> AM B), NL m -> (forall a, GE (f a)) -> GE (abind m f).
Proof.
  intros A B m f Hm Hf w. unfold abind. destruct (m w) as [a w'|w'|rc w'] eqn:E; [apply Hf | exact (False_ind _ (Hm w w' E)) | exact I].
Qed.
Lemma NL_bind : forall {A B} (m : AM A) (f : A -> AM B), NL m -> (forall a, NL (f a)) -> NL (abind m f).
Proof.
  intros A B m f Hm Hf w w'. unfold abind. destruct (m w) as [a w1|w1|rc w1] eqn:E; [apply Hf | intros X; exact (Hm w w1 E) | discriminate].
Qed.
 
Lemma LV_bindG : forall {A B} (m : AM A) (f : A -> AM B), GD m -> (forall a, LV (f a)) -> LV (abind m f).
Proof.
  intros A B m f Hm Hf w w' E. unfold abind in E. specialize (Hm w). destruct (m w) as [a w1|w1|rc w1]; [| | discriminate].
  - exact (LVR_trans _ _ _ Hm (Hf a w1 w' E)).
  - injection E as <-. exact Hm.
Qed.
Lemma LV_bindN : forall {A B} (m : AM A) (f : A -> AM B), LV m -> (forall a, NL (f a)) -> LV (abind m f).
Proof.
  intros A B m f Hm Hf w w' E. unfold abind in E. destruct (m w) as [a w1|w1|rc w1] eqn:Em; [| | discriminate].
  - exfalso. exact (Hf a w1 w' E).
  - injection E as <-. exact (Hm w w1 Em).
Qed.
Lemma LE_bind : forall {A B} (m : AM A) (f : A -> AM B), KO m -> (forall a, LE (f a)) -> LE (abind m f).
Proof.
  intros A B m f Hm Hf w w' He E. unfold abind in E. specialize (Hm w). destruct (m w) as [a w1|w1|rc w1]; [| | discriminate].
  - exact (Hf a w1 w' (eqo_of_ol _ _ Hm He) E).
  - injection E as <-. exact (eqo_of_ol _ _ Hm He).
Qed.
Lemma KP_if : forall {A} (b : bool) (m1 m2 : AM A), KP m1 -> KP m2 -> KP (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma KO_if : forall {A} (b : bool) (m1 m2 : AM A), KO m1 -> KO m2 -> KO (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma GD_if : forall {A} (b : bool) (m1 m2 : AM A), GD m1 -> GD m2 -> GD (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma GE_if : forall {A} (b : bool) (m1 m2 : AM A), GE m1 -> GE m2 -> GE (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma NL_if : forall {A} (b : bool) (m1 m2 : AM A), NL m1 -> NL m2 -> NL (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma LV_if : forall {A} (b : bool) (m1 m2 : AM A), LV m1 -> LV m2 -> LV (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma LE_if : forall {A} (b : bool) (m1 m2 : AM A), LE m1 -> LE m2 -> LE (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.

 
 
 
Lemma KP_aret : forall {A} (a : A), KP (aret a). Proof. intros A a w; reflexivity. Qed.
Lemma KP_gs : forall {A} (f : inflate_state -> A), KP (gs f). Proof. intros A f w; reflexivity. Qed.
Lemma KP_gc : forall {A} (f : icall -> A), KP (gc f). Proof. intros A f w; reflexivity. Qed.
Lemma KP_gr : forall {A} (f : iregs -> A), KP (gr f). Proof. intros A f w; reflexivity. Qed.
Lemma KP_agets : forall {A} (f : iw -> A), KP (agets f). Proof. intros A f w; reflexivity. Qed.
Lemma KP_aget : KP aget. Proof. intros w; reflexivity. Qed.
Lemma KP_uc : forall f, KP (uc f). Proof. intros f w; reflexivity. Qed.
Lemma KP_us : forall f,
  (forall s, is_check (f s) = is_check s /\ is_wrap (f s) = is_wrap s /\ is_flags (f s) = is_flags s) -> KP (us f).
Proof. intros f H w. unfold us, pk5. cbn. destruct (H (w_s w)) as (-> & -> & ->). reflexivity. Qed.
Lemma KP_ur : forall f, (forall r, ir_out (f r) = ir_out r /\ ir_left (f r) = ir_left r) -> KP (ur f).
Proof. intros f H w. unfold ur, pk5. cbn. destruct (H (w_r w)) as (-> & ->). reflexivity. Qed.
Lemma KP_aleave : forall {A}, KP (@aleave A). Proof. intros A w; reflexivity. Qed.
Lemma KP_areturn : forall {A} rc, KP (@areturn A rc). Proof. intros A rc w; exact I. Qed.
Lemma KP_fun_run : forall {A} (g : iw -> A), KP (fun w => ARun (g w) w). Proof. intros A g w; reflexivity. Qed.
Lemma KP_PULLBYTE : KP PULLBYTE.
Proof. intros w. unfold PULLBYTE. destruct (ir_have (w_r w) =? 0); [reflexivity|]. unfold pk5; cbn. destruct (w_r w); reflexivity. Qed.
Lemma KP_NEEDBITS_k : forall k n, KP (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply KP_aret|].
  apply KP_bind; [apply KP_gr|]. intros b. apply KP_if; [| apply KP_aret].
  apply KP_bind; [apply KP_PULLBYTE | intros ?; apply IH].
Qed.
Lemma KP_NEEDBITS : forall n, KP (NEEDBITS n). Proof. intros n. apply KP_NEEDBITS_k. Qed.
Lemma KP_BITS : forall n, KP (BITS n). Proof. intros n. apply KP_gr. Qed.
Lemma KP_HOLD : KP HOLD. Proof. apply KP_gr. Qed.
Lemma KP_DROPBITS : forall n, KP (DROPBITS n). Proof. intros n. apply KP_ur. intros []; split; reflexivity. Qed.
Lemma KP_INITBITS : KP INITBITS. Proof. apply KP_ur. intros []; split; reflexivity. Qed.
Lemma KP_BYTEBITS : KP BYTEBITS. Proof. apply KP_ur. intros []; split; reflexivity. Qed.
Lemma KP_set_mode : forall m, KP (set_mode m). Proof. intros m. apply KP_us. intros []; repeat split; reflexivity. Qed.
Lemma KP_set_msg : forall m, KP (set_msg m). Proof. intros m. apply KP_uc. Qed.
Lemma KP_go_bad : forall m, KP (go_bad m).
Proof. intros m. unfold go_bad. apply KP_bind; [apply KP_set_msg | intros ?; apply KP_set_mode]. Qed.
Lemma KP_set_lens : forall i v, KP (set_lens i v). Proof. intros i v. apply KP_us. intros []; repeat split; reflexivity. Qed.
Lemma KP_lens_repeat : forall copy len, KP (lens_repeat copy len).
Proof. intros copy len. apply KP_us. intros s. unfold lens_repeat. destruct (loopZ _ _ _) as [[lens have] x]. destruct s; repeat split; reflexivity. Qed.
Lemma KP_DECODE_k : forall k p index need, KP (DECODE_k k p index need).
Proof.
  induction k as [|k IH]; intros p index need; cbn [DECODE_k].
  - apply KP_bind; [apply KP_HOLD | intros h; apply KP_gs].
  - apply KP_bind; [apply KP_HOLD | intros h]. apply KP_bind; [apply KP_gr | intros b]. apply KP_bind; [apply KP_gs | intros here].
    apply KP_if; [apply KP_aret|]. apply KP_bind; [apply KP_PULLBYTE | intros ?; apply IH].
Qed.
Lemma KP_DECODE1 : forall p n, KP (DECODE1 p n). Proof. intros. apply KP_DECODE_k. Qed.
Lemma KP_DECODE2 : forall p l, KP (DECODE2 p l). Proof. intros. apply KP_DECODE_k. Qed.
Lemma KP_aux : forall iv f,
  (forall s, is_check (f s) = is_check s /\ is_wrap (f s) = is_wrap s /\ is_flags (f s) = is_flags s) -> KP (aux iv f).
Proof. intros iv f H. unfold aux. destruct (iv_aux iv); [apply KP_us; exact H | apply KP_aret]. Qed.
Lemma KP_set_back : forall iv v, KP (set_back iv v). Proof. intros iv v. apply KP_aux. intros []; repeat split; reflexivity. Qed.
Lemma KP_add_back : forall iv v, KP (add_back iv v). Proof. intros iv v. apply KP_aux. intros []; repeat split; reflexivity. Qed.

Lemma KO_us : forall f, KO (us f). Proof. intros f w; reflexivity. Qed.
Lemma KO_uc : forall f, KO (uc f). Proof. intros f w; reflexivity. Qed.
Lemma KO_ur : forall f, (forall r, ir_out (f r) = ir_out r /\ ir_left (f r) = ir_left r) -> KO (ur f).
Proof. intros f H w. unfold ur, ol. cbn. destruct (H (w_r w)) as (-> & ->). reflexivity. Qed.
Lemma KO_amodify : forall F, (forall w, w_r (F w) = w_r w) -> KO (amodify F).
Proof. intros F H w. unfold amodify, ol. rewrite H. reflexivity. Qed.
Lemma KO_RESTORE : KO (amodify RESTORE). Proof. apply KO_amodify. intros w; reflexivity. Qed.
Lemma KO_crc_input : forall copy, KO (crc_input copy). Proof. intros copy w; reflexivity. Qed.
Lemma KO_CRC2 : forall v, KO (CRC2 v). Proof. intros v. apply KO_us. Qed.
Lemma KO_CRC4 : forall v, KO (CRC4 v). Proof. intros v. apply KO_us. Qed.
Lemma KO_set_adler_check : forall v, KO (set_adler_check v).
Proof. intros v. unfold set_adler_check. apply KO_bind; [apply KO_us | intros ?; apply KO_uc]. Qed.
Lemma KO_aux : forall iv f, KO (aux iv f).
Proof. intros iv f. unfold aux. destruct (iv_aux iv); [apply KO_us | apply KO_of_KP, KP_aret]. Qed.

Lemma GE_outleft : GE (ur (fun r => irset_out r (ir_left r))).
Proof. intros w. unfold ur, eqo. cbn. destruct (w_r w); reflexivity. Qed.

Lemma NL_aret : forall {A} (a : A), NL (aret a). Proof. intros A a w w' X; discriminate X. Qed.
Lemma NL_gs : forall {A} (f : inflate_state -> A), NL (gs f). Proof. intros A f w w' X; discriminate X. Qed.
Lemma NL_gc : forall {A} (f : icall -> A), NL (gc f). Proof. intros A f w w' X; discriminate X. Qed.
Lemma NL_gr : forall {A} (f : iregs -> A), NL (gr f). Proof. intros A f w w' X; discriminate X. Qed.
Lemma NL_agets : forall {A} (f : iw -> A), NL (agets f). Proof. intros A f w w' X; discriminate X. Qed.
Lemma NL_aget : NL aget. Proof. intros w w' X; discriminate X. Qed.
Lemma NL_us : forall f, NL (us f). Proof. intros f w w' X; discriminate X. Qed.
Lemma NL_uc : forall f, NL (uc f). Proof. intros f w w' X; discriminate X. Qed.
Lemma NL_ur : forall f, NL (ur f). Proof. intros f w w' X; discriminate X. Qed.
Lemma NL_amodify : forall F, NL (amodify F). Proof. intros F w w' X; discriminate X. Qed.
Lemma NL_areturn : forall {A} rc, NL (@areturn A rc). Proof. intros A rc w w' X; discriminate X. Qed.
Lemma NL_set_mode : forall m, NL (set_mode m). Proof. intros m. apply NL_us. Qed.
Lemma NL_set_msg : forall m, NL (set_msg m). Proof. intros m. apply NL_uc. Qed.
Lemma NL_go_bad : forall m, NL (go_bad m).
Proof. intros m. unfold go_bad. apply NL_bind; [apply NL_set_msg | intros ?; apply NL_set_mode]. Qed.
Lemma NL_set_adler_check : forall v, NL (set_adler_check v).
Proof. intros v. unfold set_adler_check. apply NL_bind; [apply NL_us | intros ?; apply NL_uc]. Qed.
Lemma NL_DROPBITS : forall n, NL (DROPBITS n). Proof. intros n. apply NL_ur. Qed.
Lemma NL_INITBITS : NL INITBITS. Proof. apply NL_ur. Qed.
Lemma NL_BYTEBITS : NL BYTEBITS. Proof. apply NL_ur. Qed.
Lemma NL_BITS : forall n, NL (BITS n). Proof. intros n. apply NL_gr. Qed.
Lemma NL_HOLD : NL HOLD. Proof. apply NL_gr. Qed.
Lemma NL_CRC2 : forall v, NL (CRC2 v). Proof. intros v. apply NL_us. Qed.
Lemma NL_CRC4 : forall v, NL (CRC4 v). Proof. intros v. apply NL_us. Qed.
Lemma NL_aux : forall iv f, NL (aux iv f). Proof. intros iv f. unfold aux. destruct (iv_aux iv); [apply NL_us | apply NL_aret]. Qed.
Lemma NL_set_back : forall iv v, NL (set_back iv v). Proof. intros iv v. apply NL_aux. Qed.
Lemma NL_add_back : forall iv v, NL (add_back iv v). Proof. intros iv v. apply NL_aux. Qed.
Lemma NL_match_copy_step : forall from copy,
  NL (fun w => let '(ob, put, _, _) := match_copy (is_window (w_s w)) (ic_outbuf (w_c w), ir_put (w_r w), from, copy) in
               ARun tt (wset_r (wset_c w (icset_outbuf (w_c w) ob)) (irset_put (w_r w) put))).
Proof. intros from copy w w'. cbv beta. destruct (match_copy _ _) as [[[ob put] x3] x4]. intros X; discriminate X. Qed.
Lemma NL_fun_run : forall {A} (g : iw -> A), NL (fun w => ARun (g w) w).
Proof. intros A g w w' X; discriminate X. Qed.

End FXG.
Create HintDb lvdb discriminated.
#[export] Hint Resolve KP_aret KP_gs KP_gc KP_gr KP_agets KP_aget KP_uc KP_aleave KP_areturn KP_fun_run KP_PULLBYTE KP_NEEDBITS_k
  KP_NEEDBITS KP_BITS KP_HOLD KP_DROPBITS KP_INITBITS KP_BYTEBITS KP_set_mode KP_set_msg KP_go_bad KP_set_lens KP_lens_repeat
  KP_DECODE_k KP_DECODE1 KP_DECODE2 KP_set_back KP_add_back : lvdb.
#[export] Hint Resolve KO_us KO_uc KO_RESTORE KO_crc_input KO_CRC2 KO_CRC4 KO_set_adler_check KO_aux : lvdb.
#[export] Hint Resolve GE_outleft : lvdb.
#[export] Hint Resolve NL_aret NL_gs NL_gc NL_gr NL_agets NL_aget NL_us NL_uc NL_ur NL_amodify NL_areturn NL_set_mode NL_set_msg
  NL_go_bad NL_set_adler_check NL_DROPBITS NL_INITBITS NL_BYTEBITS NL_BITS NL_HOLD NL_CRC2 NL_CRC4 NL_aux NL_set_back NL_add_back
  NL_match_copy_step NL_fun_run : lvdb.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
 
 
End FXG.
Ltac kp1 :=
  lazymatch goal with
  | |- KP (abind _ _) => apply KP_bind; [ | intros ? ]
  | |- KP (if _ then _ else _) => apply KP_if
  | |- KP (match ?x with _ => _ end) => destruct x
  | |- KP (us _) => apply KP_us; intros []; repeat split; reflexivity
  | |- KP (aux _ _) => apply KP_aux; intros []; repeat split; reflexivity
  | |- KP (ur _) => apply KP_ur; intros []; split; reflexivity
  | |- KP _ => solve [auto 2 with lvdb nocore]
  end.
Ltac kpcrush := repeat kp1.
Ltac nl1 :=
  lazymatch goal with
  | |- NL (abind _ _) => apply NL_bind; [ | intros ? ]
  | |- NL (if _ then _ else _) => apply NL_if
  | |- NL (match ?x with _ => _ end) => destruct x
  | |- NL _ => solve [auto 2 with lvdb nocore]
  end.
Ltac nlcrush := repeat nl1.
Ltac ko1 :=
  lazymatch goal with
  | |- KO (abind _ _) => apply KO_bind; [ | intros ? ]
  | |- KO (if _ then _ else _) => apply KO_if
  | |- KO (match ?x with _ => _ end) => destruct x
  | |- KO (ur _) => apply KO_ur; intros []; split; reflexivity
  | |- KO _ => first [ solve [auto 2 with lvdb nocore] | apply KO_of_KP; solve [kpcrush] ]
  end.
Ltac kocrush := repeat ko1.
Ltac ge1 :=
  lazymatch goal with
  | |- GE (abind _ _) => first [ apply GE_bind1; [ solve [auto 2 with lvdb nocore] | intros ?; solve [kocrush] ]
                               | apply GE_bind2; [ solve [nlcrush] | intros ? ] ]
  | |- GE (if _ then _ else _) => apply GE_if
  | |- GE (match ?x with _ => _ end) => destruct x
  | |- GE _ => solve [auto 2 with lvdb nocore]
  end.
Ltac gecrush := repeat ge1.
Ltac gd1 :=
  lazymatch goal with
  | |- GD (abind _ _) => first [ apply GD_bind; [ solve [repeat gd1] | intros ? ] | apply GD_of_GE; solve [gecrush] ]
  | |- GD (if _ then _ else _) => apply GD_if
  | |- GD (match ?x with _ => _ end) => destruct x
  | |- GD _ => first [ apply GD_of_KP; solve [kpcrush] | apply GD_of_GE; solve [gecrush] | solve [auto 2 with lvdb nocore] ]
  end.
Ltac gdcrush := repeat gd1.
Ltac lv1 :=
  lazymatch goal with
  | |- LV (abind _ _) =>
      first [ apply LV_bindG; [ solve [gdcrush] | intros ? ]
            | apply LV_bindN; [ | intros ?; solve [nlcrush] ]
            | apply LV_of_NL; solve [nlcrush] ]
  | |- LV (if _ then _ else _) => apply LV_if
  | |- LV (match ?x with _ => _ end) => destruct x
  | |- LV _ => first [ solve [auto 2 with lvdb nocore] | apply LV_of_KP; solve [kpcrush] | apply LV_of_NL; solve [nlcrush] ]
  end.
Ltac lvcrush := repeat lv1.
Ltac le1 :=
  lazymatch goal with
  | |- LE (abind _ _) =>
      first [ apply LE_bind; [ solve [kocrush] | intros ? ]
            | apply LE_of_LV; solve [lvcrush]
            | apply LE_of_NL; solve [nlcrush] ]
  | |- LE (if _ then _ else _) => apply LE_if
  | |- LE (match ?x with _ => _ end) => destruct x
  | |- LE _ => first [ solve [auto 2 with lvdb nocore] | apply LE_of_KO; solve [kocrush] | apply LE_of_LV; solve [lvcrush]
                     | apply LE_of_NL; solve [nlcrush] ]
  end.
Ltac lecrush := repeat le1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
 
 
Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma KP_codelens_body : KP codelens_body.
  Proof. unfold codelens_body. kpcrush. Qed.
  Lemma KP_codelens_while : forall k, KP (codelens_while k).
  Proof.
    induction k as [|k IH]; cbn [codelens_while]; [apply KP_aret|].
    apply KP_bind; [apply KP_gs | intros s]. apply KP_if; [| apply KP_aret].
    apply KP_bind; [apply KP_codelens_body | intros c]. apply KP_if; [exact IH | apply KP_aret].
  Qed.
  Lemma KP_lenlens_while1 : forall k, KP (lenlens_while1 k).
  Proof.
    induction k as [|k IH]; cbn [lenlens_while1]; [apply KP_aret|].
    apply KP_bind; [apply KP_gs | intros s]. apply KP_if; [| apply KP_aret]. kpcrush.
  Qed.
  Lemma KP_lenlens_while2 : forall k, KP (lenlens_while2 k).
  Proof.
    induction k as [|k IH]; cbn [lenlens_while2]; [apply KP_aret|].
    apply KP_bind; [apply KP_gs | intros s]. apply KP_if; [| apply KP_aret]. kpcrush.
  Qed.
  Lemma KO_name_like : forall flag, KO (name_like flag).
  Proof. intros flag. unfold name_like. kocrush. Qed.
  Hint Resolve KP_codelens_body KP_codelens_while KP_lenlens_while1 KP_lenlens_while2 KO_name_like : lvdb.

   
   
   
  Lemma lv_DONE : LV (arm_DONE). Proof. unfold arm_DONE. lvcrush. Qed.
  Lemma kp_LENGTH : KP (arm_LENGTH). Proof. unfold arm_LENGTH. kpcrush. Qed.
  Hint Resolve kp_LENGTH : lvdb.
  Lemma lv_LENGTH : LV (arm_LENGTH). Proof. apply LV_of_KP. apply kp_LENGTH. Qed.
  Lemma lv_CHECK : LV arm_CHECK. Proof. unfold arm_CHECK. lvcrush. Qed.
  Lemma lv_LIT : LV (arm_LIT). Proof. unfold arm_LIT. lvcrush. Qed.
  Lemma lv_MATCH : LV (arm_MATCH iv). Proof. unfold arm_MATCH. lvcrush. Qed.
  Hint Resolve lv_MATCH : lvdb.
  Lemma lv_DISTEXT : LV (arm_DISTEXT iv). Proof. unfold arm_DISTEXT. lvcrush. Qed.
  Hint Resolve lv_DISTEXT : lvdb.
  Lemma lv_DIST : LV (arm_DIST iv). Proof. unfold arm_DIST. lvcrush. Qed.
  Hint Resolve lv_DIST : lvdb.
  Lemma lv_LENEXT : LV (arm_LENEXT iv). Proof. unfold arm_LENEXT. lvcrush. Qed.
  Hint Resolve lv_LENEXT : lvdb.
  Lemma lv_LEN : LV (arm_LEN iv). Proof. unfold arm_LEN. lvcrush. Qed.
  Hint Resolve lv_LEN : lvdb.
  Lemma lv_LEN_ : LV (arm_LEN_ iv). Proof. unfold arm_LEN_. lvcrush. Qed.
  Hint Resolve lv_LEN_ : lvdb.
  Lemma lv_CODELENS : LV (arm_CODELENS iv flush). Proof. unfold arm_CODELENS. lvcrush. Qed.
  Hint Resolve lv_CODELENS : lvdb.
  Lemma lv_LENLENS : LV (arm_LENLENS iv flush). Proof. unfold arm_LENLENS. lvcrush. Qed.
  Hint Resolve lv_LENLENS : lvdb.
  Lemma lv_TABLE : LV (arm_TABLE iv flush). Proof. unfold arm_TABLE. lvcrush. Qed.
  Lemma lv_COPY : LV (arm_COPY). Proof. unfold arm_COPY. lvcrush. Qed.
  Hint Resolve lv_COPY : lvdb.
  Lemma lv_COPY_ : LV (arm_COPY_). Proof. unfold arm_COPY_. lvcrush. Qed.
  Hint Resolve lv_COPY_ : lvdb.
  Lemma lv_STORED : LV (arm_STORED iv flush). Proof. unfold arm_STORED. lvcrush. Qed.
  Lemma kp_TYPEDO : KP (arm_TYPEDO iv flush). Proof. unfold arm_TYPEDO. kpcrush. Qed.
  Hint Resolve kp_TYPEDO : lvdb.
  Lemma kp_TYPE : KP (arm_TYPE iv flush). Proof. unfold arm_TYPE. kpcrush. Qed.
  Hint Resolve kp_TYPE : lvdb.
  Lemma lv_TYPEDO : LV (arm_TYPEDO iv flush). Proof. apply LV_of_KP, kp_TYPEDO. Qed.
  Lemma lv_TYPE : LV (arm_TYPE iv flush). Proof. apply LV_of_KP, kp_TYPE. Qed.
  Lemma lv_BAD : LV (arm_BAD). Proof. unfold arm_BAD. lvcrush. Qed.
  Lemma lv_MEM : LV (arm_MEM). Proof. unfold arm_MEM. lvcrush. Qed.
  Lemma lv_SYNC : LV (arm_SYNC). Proof. unfold arm_SYNC. lvcrush. Qed.

   
   
   
  Lemma ko_HCRC : KO (arm_HCRC). Proof. unfold arm_HCRC. kocrush. Qed.
  Hint Resolve ko_HCRC : lvdb.
  Lemma ko_COMMENT : KO (arm_COMMENT). Proof. unfold arm_COMMENT. kocrush. Qed.
  Hint Resolve ko_COMMENT : lvdb.
  Lemma ko_NAME : KO (arm_NAME). Proof. unfold arm_NAME. kocrush. Qed.
  Hint Resolve ko_NAME : lvdb.
  Lemma ko_EXTRA : KO (arm_EXTRA). Proof. unfold arm_EXTRA. kocrush. Qed.
  Hint Resolve ko_EXTRA : lvdb.
  Lemma ko_EXLEN : KO (arm_EXLEN). Proof. unfold arm_EXLEN. kocrush. Qed.
  Hint Resolve ko_EXLEN : lvdb.
  Lemma ko_OS : KO (arm_OS). Proof. unfold arm_OS. kocrush. Qed.
  Hint Resolve ko_OS : lvdb.
  Lemma ko_TIME : KO (arm_TIME). Proof. unfold arm_TIME. kocrush. Qed.
  Hint Resolve ko_TIME : lvdb.
  Lemma ko_FLAGS : KO (arm_FLAGS). Proof. unfold arm_FLAGS. kocrush. Qed.
  Hint Resolve ko_FLAGS : lvdb.
  Lemma ko_HEAD : KO (arm_HEAD iv). Proof. unfold arm_HEAD. kocrush. Qed.
  Lemma ko_DICT : KO (arm_DICT iv flush). Proof. unfold arm_DICT. kocrush. Qed.
  Hint Resolve ko_DICT : lvdb.
  Lemma ko_DICTID : KO (arm_DICTID iv flush). Proof. unfold arm_DICTID. kocrush. Qed.

   
   
   
  Hint Resolve lv_DONE lv_LENGTH lv_CHECK lv_LIT lv_TABLE lv_STORED lv_TYPEDO lv_TYPE lv_BAD lv_MEM lv_SYNC : lvdb.
  Hint Resolve ko_HEAD ko_DICTID : lvdb.

  Ltac mode_le := cbv; discriminate.

  Theorem dispatch_leave : forall w w',
    (is_mode (w_s w) <= DICT -> eqo w) ->
    dispatch iv flush w = ALeave w' -> LVR w w'.
  Proof.
    intros w w' Heq. cbn [dispatch abind gs].
    repeat lazymatch goal with
      | |- (if is_mode (w_s w) =? ?c then _ else _) w = _ -> _ => destruct (Z.eqb_spec (is_mode (w_s w)) c) as [?Em|?Nm]
      end.
    all: intros E.
    all: first [ refine ((_ : LV _) w w' E); solve [auto 2 with lvdb nocore]
               | left; refine (LE_of_KO _ (_ : KO _) w w' (Heq _) E); [solve [auto 2 with lvdb nocore] | rewrite Em; mode_le] ].
  Qed.
End Arms.

 
 
 
Section LoopCk.
  Variables (iv : ivariant) (flush NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Hypothesis DISPATCH : dispatch_okc_stmt.    
  Local Abbreviation pinv := (pinvc NI NO WN TOT0).

  Definition CKA (w : iw) : Prop :=
    ir_out (w_r w) <> ir_left (w_r w) -> Z.land (is_wrap (w_s w)) 4 <> 0 -> is_flags (w_s w) = 0 -> ck_adl (is_check (w_s w)).

  Lemma CKA_of_pinv : forall w, pinv w -> CKA w.
  Proof.
    intros w (_ & _ & _ & _ & _ & CI & _). unfold cinv in CI. destruct CI as (_ & _ & _ & H & _).
    intros A B C. apply H; [| exact B | exact C]. intros X; apply A; symmetry; exact X.
  Qed.
  Lemma eqo_of_pinv : forall w, pinv w -> is_mode (w_s w) <= DICT -> eqo w.
  Proof. intros w (_ & _ & _ & _ & _ & CI & _) Hm. unfold cinv in CI. destruct CI as (_ & H & _). exact (H Hm). Qed.
  Lemma CKA_LVR : forall w w', CKA w -> LVR w w' -> CKA w'.
  Proof.
    intros w w' H [E|E].
    - intros A; exfalso; exact (A E).
    - unfold pk5 in E. injection E as E1 E2 E3 E4 E5. unfold CKA in *. rewrite E1, E2, E3, E4, E5. exact H.
  Qed.

  Theorem inf_loop_leave : forall w w', pinv w -> inf_loop iv flush w = (SLeave, w') -> CKA w'.
  Proof.
    intros w w' PI. rewrite (inf_loop_iter iv flush). generalize (Z.to_nat (gfuel w)) as n. intros n. revert w w' PI.
    induction n as [|n IH]; intros w w' PI E.
    - cbn in E. injection E as <-. exact (CKA_of_pinv w PI).
    - rewrite iterK_gstep_S in E. destruct (DISPATCH iv flush NI NO WN TOT0 NI32 NO32 w PI) as [_ A].
      destruct (dispatch iv flush w) as [u w1|w1|rc w1] eqn:ED; cbn [apostc] in A.
      + exact (IH w1 w' (proj1 A) E).
      + injection E as <-. exact (CKA_LVR w w1 (CKA_of_pinv w PI) (dispatch_leave iv flush w w1 (eqo_of_pinv w PI) ED)).
      + discriminate E.
  Qed.
End LoopCk.
End FXG.
End InflLv.
Export InflLv.

Module Infl6A.
 
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.SeqExec.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.StoreOk.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Hoare.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.StepTac.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.RomRead.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvApi.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvCall.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessKit.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Segs6p.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Callee6p.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.IS6P.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.InflMem.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P.InflRod6p.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P.InflCtx6p.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P.InflArmLib6p.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P.InflArmLib6bp.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P.InflNeed6p.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P.InflDisp6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import L1SymSplitArm6p.
Import ListNotations.
Local Open Scope Z_scope.
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
 
Definition lia_hid_infl6p (P : Prop) : Prop := P.
Ltac hide_disj_infl6p := repeat match goal with
  | H : ?A \/ ?B |- _ => change (lia_hid_infl6p (A \/ B)) in H
   
  | H : ?A -> ?B |- _ => lazymatch type of A with Prop => lazymatch type of B with Prop => change (lia_hid_infl6p (A -> B)) in H end end
  end.
Ltac unhide_disj_infl6p := unfold lia_hid_infl6p in *.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
 

Lemma zrange : forall (P : Z -> Prop) (lo : Z) (n : nat),
  (forall i : nat, (i < n)%nat -> P (lo + Z.of_nat i)) -> forall m, lo <= m < lo + Z.of_nat n -> P m.
Proof.
  intros P lo n H m Hm. replace m with (lo + Z.of_nat (Z.to_nat (m - lo))) by lia. apply H. lia.
Qed.

 
 
 

End FXG.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.


 
 
 
Lemma saved_slots_bv : forall (P : reg -> Z -> Prop),
  P 1%bv 216 -> P 8%bv 208 -> P 9%bv 200 -> P 18%bv 192 -> P 19%bv 184 -> P 20%bv 176 -> P 21%bv 168 ->
  P 22%bv 160 -> P 23%bv 152 -> P 24%bv 144 -> P 25%bv 136 -> P 26%bv 128 -> P 27%bv 120 ->
  forall r o, In (r, o) saved_slots -> P (Z_to_bv 5 r) o.
Proof.
  intros P A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 r o Hin. cbn in Hin.
  repeat (destruct Hin as [Hin|Hin];
    [ injection Hin as <- <-;
      lazymatch goal with |- P (Z_to_bv 5 ?k) _ =>
        first [ replace (Z_to_bv 5 k : reg) with (1%bv : reg) by (apply bv_eq; reflexivity); exact A1
              | replace (Z_to_bv 5 k : reg) with (8%bv : reg) by (apply bv_eq; reflexivity); exact A2
              | replace (Z_to_bv 5 k : reg) with (9%bv : reg) by (apply bv_eq; reflexivity); exact A3
              | replace (Z_to_bv 5 k : reg) with (18%bv : reg) by (apply bv_eq; reflexivity); exact A4
              | replace (Z_to_bv 5 k : reg) with (19%bv : reg) by (apply bv_eq; reflexivity); exact A5
              | replace (Z_to_bv 5 k : reg) with (20%bv : reg) by (apply bv_eq; reflexivity); exact A6
              | replace (Z_to_bv 5 k : reg) with (21%bv : reg) by (apply bv_eq; reflexivity); exact A7
              | replace (Z_to_bv 5 k : reg) with (22%bv : reg) by (apply bv_eq; reflexivity); exact A8
              | replace (Z_to_bv 5 k : reg) with (23%bv : reg) by (apply bv_eq; reflexivity); exact A9
              | replace (Z_to_bv 5 k : reg) with (24%bv : reg) by (apply bv_eq; reflexivity); exact A10
              | replace (Z_to_bv 5 k : reg) with (25%bv : reg) by (apply bv_eq; reflexivity); exact A11
              | replace (Z_to_bv 5 k : reg) with (26%bv : reg) by (apply bv_eq; reflexivity); exact A12
              | replace (Z_to_bv 5 k : reg) with (27%bv : reg) by (apply bv_eq; reflexivity); exact A13 ]
      end
    |]).
  destruct Hin.
Qed.

 
 
 

Section Call.
  Variable v : icv.
  Hypothesis C : ictx v.

   
   
  Definition LXS (s : inflate_state) : Prop :=
    (((is_wrap s = 5 \/ is_wrap s = 1) \/ (is_wrap s = 0 /\ 8 <= is_wbits s)) \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))    
    /\ ((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD)) \/ 8 <= is_wbits s <= 23)    
    /\ live_mode (is_mode s)
    /\ (is_flags s = 0 \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD)) \/ (is_flags s = -1 /\ is_wrap s = 0)
        \/ ((is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) /\ - 2 ^ 31 <= is_flags s < 2 ^ 31))    
    /\ (is_havedict s = 0 \/ is_havedict s = 1)                              
    /\ bk_ok (is_mode s) (is_back s)
    /\ (is_mode s = FLAGS -> is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7).    

   
   
  Lemma lxs_wb_of : forall s, SRNGq s -> (((is_wrap s = 5 \/ is_wrap s = 1) \/ (is_wrap s = 0 /\ 8 <= is_wbits s)) \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7)) -> live_mode (is_mode s) ->
    ((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD)) \/ 8 <= is_wbits s <= 23) ->
    (is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD)) \/ 8 <= is_wbits s <= 23.
  Proof. intros s _ _ _ H. exact H. Qed.

  

  Lemma wcl_of : win0_stmt -> forall s, UIc s ->
    (((is_wrap s = 5 \/ is_wrap s = 1) \/ (is_wrap s = 0 /\ 8 <= is_wbits s)) \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7)) ->    
    ((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD)) \/ 8 <= is_wbits s <= 23) -> WCL s.
  Proof.
    intros W0 s U Lw Lb E.
    assert (Hw : is_wrap s <> 0) by (clear - Lw E; lia).
    split; [exact Hw|]. split; [| exact (W0 s U Hw E)].
    destruct Lb as [(_ & [M|M]) | B]; [left; exact M | right; rewrite M; lia | lia].
  Qed.

   
  Record CMEM (s : inflate_state) (c : icall) (M : word -> option byte) : Prop := CM {
    cm_rod : rod6p_clear M;
    cm_sc : is6_scalars M (cv_S v) (ISP (cv_ZP v) (cv_WB v)) (iset_head s (cv_hd v));
    cm_lens : cells DPSImg.psegsS M (cv_S v + 168) 2 2 320 (arr_get (is_lens s));
    cm_work : cells DPSImg.psegsS M (cv_S v + 808) 2 2 288 (arr_get (is_work s));
    cm_codes : cells DPSImg.psegsS M (cv_S v + 1384) 4 4 1444 (arr_get (is_codes s));
    cm_win : cv_WN v <> 0 -> cells DPSImg.psegsS M (cv_WB v) 1 1 (cv_WN v) (arr_get (is_window s));
    cm_in : cells DPSImg.psegsS M (cv_I0 v) 1 1 (cv_NI v) (arr_get (ic_input c));
    cm_out : cells DPSImg.psegsS M (cv_P0 v) 1 1 (ic_next_out c) (arr_get (ic_outbuf c));
    cm_zs : izs6p v M c;
    cm_map_f : mapped M (cv_sp v - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH);
    cm_map_Z : mapped M (cv_ZP v) 112;
    cm_map_S : mapped M (cv_S v) 7176;
    cm_map_P : mapped M (cv_P0 v) (cv_NO v);
    cm_map_W : cv_WN v <> 0 -> mapped M (cv_WB v) (cv_WN v) }.

  Lemma LMEM_of_CMEM : forall s c r M,
    CMEM s c M -> iframe6p v M -> cell DPSImg.psegsS M (cv_sp v - INF_FRAME + 80) 8 (ir_out r) ->    
    ir_put r = ic_next_out c -> LMEM v (mkW s c r) M.
  Proof.
    intros s c r M HM HF HO Hp. destruct HM. constructor; cbn [w_s w_c w_r]; rewrite ?Hp; assumption.
  Qed.
 

  Ltac open_cmem HM :=
    pose proof (cm_rod _ _ _ HM) as Mrod; pose proof (cm_sc _ _ _ HM) as Msc; pose proof (cm_lens _ _ _ HM) as Mlens;
    pose proof (cm_work _ _ _ HM) as Mwork; pose proof (cm_codes _ _ _ HM) as Mcodes; pose proof (cm_win _ _ _ HM) as Mwin;
    pose proof (cm_in _ _ _ HM) as Minp; pose proof (cm_out _ _ _ HM) as Mout; pose proof (cm_zs _ _ _ HM) as Mzs;
    pose proof (cm_map_f _ _ _ HM) as Mmap_f; pose proof (cm_map_Z _ _ _ HM) as Mmap_Z; pose proof (cm_map_S _ _ _ HM) as Mmap_S;
    pose proof (cm_map_P _ _ _ HM) as Mmap_P; pose proof (cm_map_W _ _ _ HM) as Mmap_W;
    unfold INF_FRAME, INF_SCRATCH in Mmap_f.

   
  Lemma CMEM_agree_frame : forall s c M M',
    CMEM s c M -> 0 <= ic_next_out c <= cv_NO v ->
    agree_out [(cv_sp v - INF_FRAME, INF_FRAME)] M M' -> (forall x, M x <> None -> M' x <> None) ->
    CMEM s c M'.
  Proof.
    intros s c M M' HM Hput Hag Hg.
    open_ictx C. open_cmem HM. unfold INF_FRAME in Hag.
    assert (DJ : forall a n, (cv_sp v <= a \/ a + n <= cv_sp v - 224) -> disj_franges [(cv_sp v - 224, 224)] a n).
    { intros a n Ha x Hx [Hin|Hin]; [cbn in Hin; lia | exact Hin]. }
    constructor.
    - intros x Hx. rewrite (Hag x); [exact (Mrod x Hx)|]. intros [Hin|Hin]; [| exact Hin]. unfold ROD6P_LO, ROD6P_HI in Hx. clear - Hx Hin Csp. lia.
    - unfold is6_scalars in *. eapply (fields_agree_out DPSImg.psegsS _ M M' _ is6_layout _ is6_SIZE Msc is6_layout_within Hag); [| lia | unfold is6_SIZE; lia].
      apply DJ. unfold sep in CfS. unfold is6_SIZE. clear - CfS CS. lia.
    - eapply (cells_agree_out DPSImg.psegsS _ M M'); [exact Hag | apply DJ; unfold sep in CfS; clear - CfS CS; lia | cbn; lia | lia | lia | exact Mlens].
    - eapply (cells_agree_out DPSImg.psegsS _ M M'); [exact Hag | apply DJ; unfold sep in CfS; clear - CfS CS; lia | cbn; lia | lia | lia | exact Mwork].
    - eapply (cells_agree_out DPSImg.psegsS _ M M'); [exact Hag | apply DJ; unfold sep in CfS; clear - CfS CS; lia | cbn; lia | lia | lia | exact Mcodes].
    - intros HW. eapply (cells_agree_out DPSImg.psegsS _ M M'); [exact Hag | apply DJ; unfold sep in CfW; clear - CfW CWB HW; lia | cbn; lia | lia | lia | exact (Mwin HW)].
    - destruct (Z.eq_dec (cv_NI v) 0) as [E|E].
      + intros i Hi. exfalso. lia.
      + eapply (cells_agree_out DPSImg.psegsS _ M M'); [exact Hag | apply DJ; specialize (CfI ltac:(lia)); unfold sep in CfI; clear - CfI CI0 E; lia | cbn; lia | lia | lia | exact Minp].
    - destruct (Z.eq_dec (cv_NO v) 0) as [E|E].
      + intros i Hi. exfalso. lia.
      + eapply (cells_agree_out DPSImg.psegsS _ M M'); [exact Hag | apply DJ; specialize (CfP ltac:(lia)); unfold sep in CfP; clear - CfP CP0 E Hput; lia | cbn; lia | lia | lia | exact Mout].
    - eapply (izs6p_agree v C _ M M' c Mzs Hag). apply DJ. unfold sep in CfZ. clear - CfZ CZP. lia.
    - intros x Hx. apply Hg. apply Mmap_f. exact Hx.
    - intros x Hx. apply Hg. apply Mmap_Z. exact Hx.
    - intros x Hx. apply Hg. apply Mmap_S. exact Hx.
    - intros x Hx. apply Hg. apply Mmap_P. exact Hx.
    - intros HW x Hx. apply Hg. apply (Mmap_W HW). exact Hx.
  Qed.

   
  Lemma CMEM_mode : forall s c M m,
    CMEM s c M -> 0 <= ic_next_out c <= cv_NO v ->
    CMEM (iset_mode s m) c (wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 m)).
  Proof.
    intros s c M m HM Hput. open_ictx C. open_cmem HM. unfold mapped in *.
    constructor.
    - intros x Hx. rewrite wbytes_inside; [exact (Mrod x Hx) | lia | cbn; lia |]. unfold offimg, IMG6P_TOP in CoS. unfold ROD6P_LO, ROD6P_HI in Hx. clear - Hx CoS CS. cbn. lia.
    - apply (is6p_upd_mode_h M (cv_S v) _ s m Msc); [clear - CS; lia | unfold is6_SIZE; clear - CS; lia].
    - replace (is_lens (iset_mode s m)) with (is_lens s) by (destruct s; reflexivity).
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mlens); cbn; lia.
    - replace (is_work (iset_mode s m)) with (is_work s) by (destruct s; reflexivity).
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mwork); cbn; lia.
    - replace (is_codes (iset_mode s m)) with (is_codes s) by (destruct s; reflexivity).
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mcodes); cbn; lia.
    - intros HW. replace (is_window (iset_mode s m)) with (is_window s) by (destruct s; reflexivity).
      apply (cells_write_other _ _ _ _ _ _ _ _ _ (Mwin HW)); cbn; try lia. unfold sep in CSW. clear - CSW CS CWB HW. lia.
    - destruct (Z.eq_dec (cv_NI v) 0) as [E|E]; [intros i Hi; exfalso; lia|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Minp); cbn; try lia. specialize (CSI ltac:(lia)). unfold sep in CSI. clear - CSI CS CI0. lia.
    - destruct (Z.eq_dec (cv_NO v) 0) as [E|E]; [intros i Hi; exfalso; lia|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mout); cbn; try lia. specialize (CSP ltac:(lia)). unfold sep in CSP. clear - CSP CS CP0 Hput. lia.
    - open_zs Mzs. unfold izs6p. repeat match goal with |- _ /\ _ => split end;
        (eapply cell_write_other; [eassumption | lia | cbn; lia | lia | cbn; lia | unfold sep in CZS; clear - CZS CS CZP; cbn; lia]).
    - intros x Hx. apply wbytes_grows. apply Mmap_f. exact Hx.
    - intros x Hx. apply wbytes_grows. apply Mmap_Z. exact Hx.
    - intros x Hx. apply wbytes_grows. apply Mmap_S. exact Hx.
    - intros x Hx. apply wbytes_grows. apply Mmap_P. exact Hx.
    - intros HW x Hx. apply wbytes_grows. apply (Mmap_W HW). exact Hx.
  Qed.

   
  Definition FRM : franges := [(cv_sp v - INF_FRAME, INF_FRAME)].
  Lemma agree_frame_store : forall F M M' (b : Z) bs,
    agree_out ((cv_sp v - INF_FRAME, INF_FRAME) :: F) M M' ->
    cv_sp v - INF_FRAME <= b -> b + Z.of_nat (length bs) <= cv_sp v ->
    agree_out ((cv_sp v - INF_FRAME, INF_FRAME) :: F) M (wbytes M' (zw b) bs).
  Proof.
    intros F M M' b bs Hag H1 H2. pose proof (ic_sp _ C) as Csp. unfold INF_FRAME, INF_SCRATCH, IMG6P_TOP in *.
    apply agree_out_wbytes; [exact Hag | lia | lia |]. apply sub_franges_here; lia.
  Qed.
  Lemma agree_mode_store : forall M M' bs,
    agree_out [(cv_sp v - INF_FRAME, INF_FRAME); (cv_S v + 8, 4)] M M' -> Z.of_nat (length bs) = 4 ->
    agree_out [(cv_sp v - INF_FRAME, INF_FRAME); (cv_S v + 8, 4)] M (wbytes M' (zw (cv_S v + 8)) bs).
  Proof.
    intros M M' bs Hag Hl. pose proof (ic_S _ C) as CS.
    apply agree_out_wbytes; [exact Hag | lia | lia |]. apply sub_franges_later. apply sub_franges_here; lia.
  Qed.
   
   
  Ltac agree_step :=
    rewrite ?word_le_Z;
    lazymatch goal with
    | |- agree_out _ ?a ?a => apply agree_out_refl
    | |- agree_out _ _ (wbytes _ (zw (cv_S _ + 8)) _) => apply agree_mode_store; [ | reflexivity]
    | |- agree_out _ _ (wbytes _ _ _) =>
        apply agree_frame_store; [ | unfold INF_FRAME; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia
                                   | unfold INF_FRAME; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia]
    end.
  Ltac agree_tower :=
    rewrite ?word_le_Z;
    lazymatch goal with
    | |- agree_out _ ?a ?a => apply agree_out_refl
    | |- agree_out _ _ (wbytes _ (zw (cv_S _ + 8)) _) => apply agree_mode_store; [agree_tower | reflexivity]
    | |- agree_out _ _ (wbytes _ _ _) =>
        apply agree_frame_store; [agree_tower | unfold INF_FRAME; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia
                                             | unfold INF_FRAME; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia]
    end.
  Ltac grows_loop Hx :=
    lazymatch type of Hx with ?m0 ?x <> None =>
      lazymatch goal with
      | |- m0 x <> None => exact Hx
      | |- wbytes _ _ _ x <> None => apply wbytes_grows; grows_loop Hx
      end
    end.
  Ltac grows_tower := let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; grows_loop Hx.

   
  Ltac iframe_tower :=
    unfold iframe6p, INF_FRAME; split;
    [ lazymatch goal with |- forall r o, In (r, o) saved_slots -> cell DPSImg.psegsS ?Mx (?base + o) 8 _ =>
        apply (saved_slots_bv (fun (r : reg) (o : Z) => cell DPSImg.psegsS Mx (base + o) 8 (bv_unsigned (getr (cv_R0 v) r)))) end;
      first [tower_cell | match goal with |- ?G => idtac "IFRS LEFT" G end]
    | repeat match goal with |- _ /\ _ => split end; rewrite ?Z.add_0_r; first [tower_cell | match goal with |- ?G => idtac "IFR LEFT" G end] ].
  

  Ltac ifr_cell := first [tower_cell | match goal with |- ?G => idtac "IFR LEFT" G end].
   
  Ltac ifr_head :=
    unfold iframe6p, INF_FRAME; split;
    [ lazymatch goal with |- forall r o, In (r, o) saved_slots -> cell DPSImg.psegsS ?Mx (?base + o) 8 _ =>
        apply (saved_slots_bv (fun (r : reg) (o : Z) => cell DPSImg.psegsS Mx (base + o) 8 (bv_unsigned (getr (cv_R0 v) r)))) end
    | repeat match goal with |- _ /\ _ => split end; rewrite ?Z.add_0_r ].

   
   
   

   
  Definition ilP : cfg := ilSx [(addr! (AddrPS.f_inflate + 0x174))] [].
   
  Definition pro_pins : list (Z * expr) := [(2, EAdd (EVar 32%nat) (ELit 224)); (10, EVar 34%nat); (11, EVar 35%nat)].
  Definition pro_rds : list (option expr) :=
    [RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 45%nat);
     RVal (EAdd (EVar 37%nat) (EVar 38%nat)); RVal (EAdd (EVar 43%nat) (EVar 44%nat));
     RVal (EVar 36%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat)].
  Definition W1Mp (s : inflate_state) (c : icall) : iw :=
    wset_r (W1M s c) (irset_in (w_r (W1M s c)) (ic_avail_in c + IPAD)).

   
  Local Definition l1_hide (P : Prop) : Prop := P.
  

  Lemma pro_run_T_post :
    forall (s : inflate_state)
      (c : icall)
      (M : forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH))))))
      (HM : CMEM s c M)
      (Hmode : and (Z.le (Zpos (xO (xO (xI (xO (xI (xI (xO (xO (xI (xI (xI (xI (xI xH)))))))))))))) (is_mode s)) (Z.le (is_mode s) (Zpos (xO (xI (xO (xO (xI (xO (xI (xO (xI (xI (xI (xI (xI xH))))))))))))))))
      (Hbits : and (Z.le BinNums.Z0 (is_bits s)) (Z.lt (is_bits s) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))
      (Hhold : and (Z.le BinNums.Z0 (is_hold s)) (Z.lt (is_hold s) (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH))))))))))
      (Hai : @eq Z (ic_avail_in c) (Z.sub (cv_NI v) (Zpos (xO (xO xH)))))
      (Hao : @eq Z (ic_avail_out c) (cv_NO v))
      (Hni : @eq Z (ic_next_in c) (Zpos (xO (xO xH))))
      (Hno : @eq Z (ic_next_out c) BinNums.Z0)
      (HFA : Z.lt BinNums.Z0 (cv_fa v))
      (HFF : Z.lt BinNums.Z0 (cv_ff v))
      (G2 : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO xH)) I)) (zw (cv_sp v)))
      (G10 : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO xH)))) I)) (zw (cv_ZP v)))
      (G11 : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO xH)))) I)) (zw (cv_flush v)))
      (Cret : ret_ok (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos xH) I)))
      (Csp : and (Z.le (Z.add (Z.add (addr! (AddrPS.img_hi + 0x0)) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (cv_sp v)) (and (Z.lt (cv_sp v) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xI xH)))))))) (@eq Z (Z.modulo (cv_sp v) (Zpos (xO (xO (xO (xO xH)))))) BinNums.Z0)))
      (CZP : and (Z.lt BinNums.Z0 (cv_ZP v)) (and (Z.lt (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH)))))))) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xI xH)))))))) (@eq Z (Z.modulo (cv_ZP v) (Zpos (xO (xO (xO xH))))) BinNums.Z0)))
      (CS : and (Z.lt BinNums.Z0 (cv_S v)) (and (Z.lt (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH)))))))))))))) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xI xH)))))))) (@eq Z (Z.modulo (cv_S v) (Zpos (xO (xO (xO (xO xH)))))) BinNums.Z0)))
      (CI0 : and (Z.lt BinNums.Z0 (cv_I0 v)) (and (Z.lt (Z.add (cv_I0 v) (cv_NI v)) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xI xH)))))))) (and (Z.le (Zpos (xO (xO xH))) (cv_NI v)) (Z.lt (cv_NI v) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH))))))))))
      (CP0 : and (Z.lt BinNums.Z0 (cv_P0 v)) (and (Z.lt (Z.add (cv_P0 v) (cv_NO v)) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xI xH)))))))) (and (Z.le BinNums.Z0 (cv_NO v)) (Z.lt (cv_NO v) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH))))))))))
      (CWB : and (Z.le BinNums.Z0 (cv_WB v)) (and (Z.lt (Z.add (cv_WB v) (cv_WN v)) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xI xH)))))))) (or (and (@eq Z (cv_WN v) BinNums.Z0) (@eq Z (cv_WB v) BinNums.Z0)) (and (and (Z.lt BinNums.Z0 (cv_WN v)) (Z.le (cv_WN v) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xO xH)))))))) (and (Z.lt BinNums.Z0 (cv_WB v)) (@eq Z (Z.modulo (cv_WB v) (Zpos (xO (xO (xO (xO xH)))))) BinNums.Z0))))))
      (Cflush : and (Z.le BinNums.Z0 (cv_flush v)) (Z.le (cv_flush v) (Zpos (xO (xI xH)))))
      (CTOT0 : and (Z.le BinNums.Z0 (cv_TOT0 v)) (Z.lt (cv_TOT0 v) (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH))))))))))
      (Chooks : and (and (Z.le BinNums.Z0 (cv_fa v)) (Z.lt (cv_fa v) (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))) (and (and (Z.le BinNums.Z0 (cv_ff v)) (Z.lt (cv_ff v) (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))) (and (Z.le BinNums.Z0 (cv_opq v)) (Z.lt (cv_opq v) (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH))))))))))))
      (Cnofast : True)
      (CoZ : offimg (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH))))))))
      (CoS : offimg (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))))
      (CoI : forall _ : Z.lt BinNums.Z0 (cv_NI v), offimg (cv_I0 v) (cv_NI v))
      (CoP : forall _ : Z.lt BinNums.Z0 (cv_NO v), offrod (cv_P0 v) (cv_NO v))
      (CoW : offimg (cv_WB v) (cv_WN v))
      (CfZ : sep (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (Z.add (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH))))))))
      (CfS : sep (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (Z.add (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))))
      (CfI : forall _ : Z.lt BinNums.Z0 (cv_NI v), sep (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (Z.add (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (cv_I0 v) (cv_NI v))
      (CfP : forall _ : Z.lt BinNums.Z0 (cv_NO v), sep (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (Z.add (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (cv_P0 v) (cv_NO v))
      (CfW : sep (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (Z.add (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (cv_WB v) (cv_WN v))
      (CZS : sep (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH))))))) (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))))
      (CZI : sep (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH))))))) (cv_I0 v) (cv_NI v))
      (CZO : sep (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH))))))) (cv_P0 v) (cv_NO v))
      (CZW : sep (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH))))))) (cv_WB v) (cv_WN v))
      (CSI : forall _ : Z.lt BinNums.Z0 (cv_NI v), sep (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))) (cv_I0 v) (cv_NI v))
      (CSP : forall _ : Z.lt BinNums.Z0 (cv_NO v), sep (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))) (cv_P0 v) (cv_NO v))
      (CSW : sep (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))) (cv_WB v) (cv_WN v))
      (CIP : sep (cv_I0 v) (cv_NI v) (cv_P0 v) (cv_NO v))
      (CIW : forall _ : Z.lt BinNums.Z0 (cv_NI v), sep (cv_I0 v) (cv_NI v) (cv_WB v) (cv_WN v))
      (CPW : forall _ : Z.lt BinNums.Z0 (cv_NO v), sep (cv_P0 v) (cv_NO v) (cv_WB v) (cv_WN v))
      (Csp47 : Z.le (cv_sp v) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xO xH))))))))
      (CSb : Z.le (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH)))))))))))))) (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))))
      (HM0 : CMEM s c M)
      (Mrod : rod6p_clear M)
      (Msc : is6_scalars M (cv_S v) (ISP (cv_ZP v) (cv_WB v)) (iset_head s (cv_hd v)))
      (Mlens : cells DPSImg.psegsS M (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xI (xO xH))))))))) (Zpos (xO xH)) (S (S O)) (Zpos (xO (xO (xO (xO (xO (xO (xI (xO xH))))))))) (@arr_get Z (is_lens s)))
      (Mwork : cells DPSImg.psegsS M (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xI (xO (xO (xI xH))))))))))) (Zpos (xO xH)) (S (S O)) (Zpos (xO (xO (xO (xO (xO (xI (xO (xO xH))))))))) (@arr_get Z (is_work s)))
      (Mcodes : cells DPSImg.psegsS M (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xI (xI (xO (xI (xO xH)))))))))))) (Zpos (xO (xO xH))) (S (S (S (S O)))) (Zpos (xO (xO (xI (xO (xO (xI (xO (xI (xI (xO xH))))))))))) (@arr_get Z (is_codes s)))
      (Mwin : forall _ : not (@eq Z (cv_WN v) BinNums.Z0), cells DPSImg.psegsS M (cv_WB v) (Zpos xH) (S O) (cv_WN v) (@arr_get Z (is_window s)))
      (Minp : cells DPSImg.psegsS M (cv_I0 v) (Zpos xH) (S O) (cv_NI v) (@arr_get Z (ic_input c)))
      (Mout : cells DPSImg.psegsS M (cv_P0 v) (Zpos xH) (S O) (ic_next_out c) (@arr_get Z (ic_outbuf c)))
      (Mzs : izs6p v M c)
      (Mmap_f : forall (x : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (_ : and (Z.le (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x)) (Z.lt (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x) (Z.add (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (Z.add (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH)))))))))))), not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M x) (@None (bv (Npos (xO (xO (xO xH))))))))
      (Mmap_Z : forall (x : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (_ : and (Z.le (cv_ZP v) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x)) (Z.lt (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x) (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH)))))))))), not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M x) (@None (bv (Npos (xO (xO (xO xH))))))))
      (Mmap_S : forall (x : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (_ : and (Z.le (cv_S v) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x)) (Z.lt (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x) (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH)))))))))))))))), not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M x) (@None (bv (Npos (xO (xO (xO xH))))))))
      (Mmap_P : forall (x : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (_ : and (Z.le (cv_P0 v) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x)) (Z.lt (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x) (Z.add (cv_P0 v) (cv_NO v)))), not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M x) (@None (bv (Npos (xO (xO (xO xH))))))))
      (Mmap_W : forall (_ : not (@eq Z (cv_WN v) BinNums.Z0)) (x : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (_ : and (Z.le (cv_WB v) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x)) (Z.lt (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x) (Z.add (cv_WB v) (cv_WN v)))), not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M x) (@None (bv (Npos (xO (xO (xO xH))))))))
      (Z0 : cell DPSImg.psegsS M (cv_ZP v) (S (S (S (S (S (S (S (S O)))))))) (Z.add (cv_I0 v) (ic_next_in c)))
      (Z8 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO xH))))) (S (S (S (S O)))) (ic_avail_in c))
      (Z16 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xO xH)))))) (S (S (S (S (S (S (S (S O)))))))) (ic_total_in c))
      (Z24 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xI xH)))))) (S (S (S (S (S (S (S (S O)))))))) (Z.add (cv_P0 v) (ic_next_out c)))
      (Z32 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xO (xO xH))))))) (S (S (S (S O)))) (ic_avail_out c))
      (Z40 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xI (xO xH))))))) (S (S (S (S (S (S (S (S O)))))))) (ic_total_out c))
      (Z48 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xO (xI xH))))))) (S (S (S (S (S (S (S (S O)))))))) (msg6p_addr (ic_msg c)))
      (Z56 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xI (xI xH))))))) (S (S (S (S (S (S (S (S O)))))))) (cv_S v))
      (Z64 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (cv_fa v))
      (Z72 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xI (xO (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (cv_ff v))
      (Z80 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (cv_opq v))
      (Z96 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xO (xO (xI xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (ic_adler c))
      (Z88 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xI (xI (xO xH)))))))) (S (S (S (S O)))) (ic_data_type c))
      (C0 : cell DPSImg.psegsS M (cv_S v) (S (S (S (S (S (S (S (S O)))))))) (cv_ZP v))
      (C8 : cell DPSImg.psegsS M (Z.add (cv_S v) (Zpos (xO (xO (xO xH))))) (S (S (S (S O)))) (is_mode s))
      (C80 : cell DPSImg.psegsS M (Z.add (cv_S v) (Zpos (xO (xO (xO (xO (xO (xI xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (is_hold s))
      (C88 : cell DPSImg.psegsS M (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xI xH)))))))) (S (S (S (S O)))) (is_bits s))
      (P2 : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO xH)) I)) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))))))
      (Eh : @eq Z (is_hold (s_entryM s)) (is_hold s))
      (Eb : @eq Z (is_bits (s_entryM s)) (is_bits s))
      (Ew : @eq arr (is_window (s_entryM s)) (is_window s))
      (Ewb : @eq (option blk) (is_window_blk (s_entryM s)) (is_window_blk s))
      (Ewbits : @eq Z (is_wbits (s_entryM s)) (is_wbits s))
      (Ews : @eq Z (is_wsize (s_entryM s)) (is_wsize s))
      (Hput : and (Z.le BinNums.Z0 (ic_next_out c)) (Z.le (ic_next_out c) (cv_NO v)))
      (ET : @eq Z (is_mode s) TYPE)
      (R1 : bvmap (Npos (xI (xO xH))) (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
      (HR1 : regs_ok (mkE (cv_R0 v) (@app Z (@cons Z (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (@cons Z (cv_S v) (@cons Z (cv_ZP v) (@cons Z (cv_flush v) (@cons Z (ir_have (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (cv_P0 v) (@cons Z (ir_put (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (ir_left (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (ir_hold (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (ir_bits (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (ir_out (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (cv_I0 v) (@cons Z (ir_next (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (is_mode s) (@cons Z (cv_fa v) (@cons Z (cv_ff v) (@nil Z))))))))))))))))) NoVals) F0 F0') (@cons expr (EVar O) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S O)))) (@cons expr (EVar (S (S (S (S O))))) (@cons expr (EVar (S (S (S (S (S O)))))) (@cons expr (EVar (S (S (S (S (S (S O))))))) (@cons expr (EVar (S (S (S (S (S (S (S O)))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S O)))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))) (@cons expr (ELit (Zpos (xO (xO (xO (xO (xO (xO (xI (xO (xI (xI (xI (xI (xI xH))))))))))))))) (@cons expr (ELit (addr! (AddrPS.d_crc_braid_table + 0xe6c))) (@cons expr (ELit (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))) (@cons expr (ELit (Zpos (xI (xI (xI (xI (xI (xI (xO (xO (xI (xI (xI (xI (xI xH))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))) (@cons expr (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))) (@cons expr (ELit (Zpos (xI (xO (xO (xO (xI (xO (xI (xO (xI (xI (xI (xI (xI xH))))))))))))))) (@cons expr (ELit (Zneg (xO xH))) (@cons expr (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (ELit (Zpos (xO (xO (xO (xI (xO (xI (xO xH)))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))) (@cons expr (ELit (addr! (AddrPS.a_inflate_1 + 0x0))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))) (@cons expr (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))) (@cons expr (ELit (Zpos (xO (xI (xI (xI xH)))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))) (@cons expr (ELit (Zneg (xO (xO (xI (xO (xI (xI (xO (xO (xI (xI (xI (xI (xI xH))))))))))))))) (@nil expr))))))))))))))))))))))))))))))))) R1)
      (Hfr1 : forall (r : bv (Npos (xI (xO xH)))) (_ : @eq bool (reg_in r (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos xH) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xO xH)) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xO xH)))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xI xH)))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xI xH)))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xI xH)))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xI xH)))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO (xO xH))))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO (xO xH))))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xI (xO xH))))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xI (xO xH))))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xI (xO xH))))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xI (xO xH))))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xO (xI xH))))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO (xI xH))))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO (xI xH))))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xI (xI xH))))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xI (xI xH))))) I) (@nil (bv (Npos (xI (xO xH)))))))))))))))))))))))) false), @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 r) (getr (cv_R0 v) r))
      (Hinv : inv_ok DPSImg.psegsS M (mkE (cv_R0 v) (@app Z (@cons Z (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (@cons Z (cv_S v) (@cons Z (cv_ZP v) (@cons Z (cv_flush v) (@cons Z (ir_have (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (cv_P0 v) (@cons Z (ir_put (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (ir_left (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (ir_hold (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (ir_bits (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (ir_out (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (cv_I0 v) (@cons Z (ir_next (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (is_mode s) (@cons Z (cv_fa v) (@cons Z (cv_ff v) (@nil Z))))))))))))))))) NoVals) F0 F0') (SS (ELit (addr! (AddrPS.f_inflate + 0x174))) (@cons expr (EVar O) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S O)))) (@cons expr (EVar (S (S (S (S O))))) (@cons expr (EVar (S (S (S (S (S O)))))) (@cons expr (EVar (S (S (S (S (S (S O))))))) (@cons expr (EVar (S (S (S (S (S (S (S O)))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S O)))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))) (@cons expr (ELit (Zpos (xO (xO (xO (xO (xO (xO (xI (xO (xI (xI (xI (xI (xI xH))))))))))))))) (@cons expr (ELit (addr! (AddrPS.d_crc_braid_table + 0xe6c))) (@cons expr (ELit (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))) (@cons expr (ELit (Zpos (xI (xI (xI (xI (xI (xI (xO (xO (xI (xI (xI (xI (xI xH))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))) (@cons expr (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))) (@cons expr (ELit (Zpos (xI (xO (xO (xO (xI (xO (xI (xO (xI (xI (xI (xI (xI xH))))))))))))))) (@cons expr (ELit (Zneg (xO xH))) (@cons expr (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (ELit (Zpos (xO (xO (xO (xI (xO (xI (xO xH)))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))) (@cons expr (ELit (addr! (AddrPS.a_inflate_1 + 0x0))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))) (@cons expr (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))) (@cons expr (ELit (Zpos (xO (xI (xI (xI xH)))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))) (@cons expr (ELit (Zneg (xO (xO (xI (xO (xI (xI (xO (xO (xI (xI (xI (xI (xI xH))))))))))))))) (@nil expr))))))))))))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xO xH))))))) (S (S (S (S (S (S (S (S O)))))))) (ELit (Zneg (xO (xO (xI (xO (xI (xI (xO (xO (xI (xI (xI (xI (xI xH)))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xO xH))))))) (S (S (S (S (S (S (S (S O)))))))) (ELit (Zpos (xI (xO (xO (xO (xI (xO (xI (xO (xI (xI (xI (xI (xI xH)))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xI xH))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xI xH))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xO xH))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI xH)))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO xH)))))) (S (S (S (S (S (S (S (S O)))))))) (ESx (Zpos (xO (xO (xO (xO (xO xH)))))) (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))) (ELit (Zneg (xI (xO xH))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) BinNums.Z0 (S (S (S (S (S (S (S (S O)))))))) (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (ELit (Zpos (xO (xO (xI (xI (xO (xO (xO xH))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI xH))))) (S (S (S (S (S (S (S (S O)))))))) (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (ELit (Zpos (xO (xO (xO (xI (xO (xI (xO (xO (xI xH))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO xH)))) (S (S (S (S (S (S (S (S O)))))))) (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (ELit (Zpos (xO (xO (xO (xI (xO (xO (xO xH))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO xH)))))) (S (S (S (S (S (S (S (S O)))))))) (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (ELit (Zpos (xO (xO (xO (xO (xO (xI (xO xH))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S O)))))))) (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (ELit (Zpos (xO (xO (xO (xI (xO (xI (xI (xO (xI (xO xH)))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI xH)))))) (S (S (S (S (S (S (S (S O)))))))) (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (ELit (Zpos (xO (xO (xO (xI (xI (xI (xI (xI (xI (xI (xO (xI xH)))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO xH))))))) (S (S (S (S (S (S (S (S O)))))))) (ELit BinNums.Z0)) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO xH)))) (S (S (S (S O)))) (ELit (Zpos (xO (xO (xO (xO (xO (xO (xI (xO (xI (xI (xI (xI (xI xH)))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xI xH))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xI (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xI (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xI (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xI (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xI xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S O))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xI xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S O)))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xI xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S O))) (@nil sentry))))))))))))))))))))))))))))) (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) (Zpos (xI (xI xH)))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))))))) (Zpos (xI (xI (xO (xO (xI (xO (xI (xO (xI (xI (xI (xI (xI xH))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z O (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S O) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S O)) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S O))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S O)))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S O))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S O)))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S O))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S O)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S O))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S O)))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S O))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@nil (prod nat Z)))))))))))))))))))))))))))))))))))))))))))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) BinNums.Z0 (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) BinNums.Z0 (Zpos (xO (xO (xO (xO (xI (xO xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) BinNums.Z0 (Zpos (xO (xO (xI (xI (xO (xI xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xI xH)))))))) (Zpos (xO (xO (xO (xI (xI (xO (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xI xH)))))))) (Zpos (xO (xO (xO (xO (xI (xO (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH)))))))) (Zpos (xO (xO (xO (xI (xO (xO (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xI (xO xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xI (xO xH)))))))) (Zpos (xO (xO (xO (xI (xI (xI (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xI (xO xH)))))))) (Zpos (xO (xO (xO (xO (xI (xI (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xI (xO xH)))))))) (Zpos (xO (xO (xO (xI (xO (xI (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xO xH)))))))) (Zpos (xO (xO (xO (xO (xO (xI (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xO xH)))))))) (Zpos (xO (xO (xO (xI (xI (xO (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xO xH)))))))) (Zpos (xO (xO (xO (xO (xI (xO (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO xH)))))))) (Zpos (xO (xO (xO (xI (xO (xO (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xI xH))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO xH)))) (Zpos (xO (xO (xI xH))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO xH))))))) (Zpos (xO (xO (xO (xI (xO (xO xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI xH)))))) (Zpos (xO (xO (xO (xI (xI xH))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO xH))))) (Zpos (xO (xO (xO (xI xH)))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO xH)))))) (Zpos (xO (xO (xO (xI (xO xH))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO xH)))) (Zpos (xO (xO (xO (xO xH)))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI xH))))) (Zpos (xO (xO (xO (xO (xO xH))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) BinNums.Z0 (Zpos (xO (xO (xO xH))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO xH)))))) (Zpos (xO (xO (xO (xO (xI xH))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI xH)))))) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xO xH))))))) (Zpos (xO (xO (xO (xI (xI (xO xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xI xH))))))) (Zpos (xO (xO (xO (xI (xO (xI xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xI xH))))))) (Zpos (xO (xO (xO (xO (xI (xI xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xO xH))))))) (Zpos (xO (xO (xO (xO (xI (xO xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xO xH))))))) (Zpos (xO (xO (xO (xO (xO (xI xH)))))))) (@nil region)))))))))))))))))))))))))))))))) (@cons (prod region region) (@pair region region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) BinNums.Z0 (Zpos (xO (xO (xO (xO (xI (xO xH)))))))) (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) BinNums.Z0 (Zpos (xO (xO (xI (xI (xO (xI xH))))))))) (@cons (prod region region) (@pair region region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) BinNums.Z0 (Zpos (xO (xO (xI (xI (xO (xI xH)))))))) (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) BinNums.Z0 (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))))) (@cons (prod region region) (@pair region region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) BinNums.Z0 (Zpos (xO (xO (xO (xO (xI (xO xH)))))))) (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) BinNums.Z0 (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))))) (@nil (prod region region))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xI xH)))))))) (Zpos (xO (xO (xO (xI (xI (xO (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xI xH)))))))) (Zpos (xO (xO (xO (xO (xI (xO (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH)))))))) (Zpos (xO (xO (xO (xI (xO (xO (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xI (xO xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xI (xO xH)))))))) (Zpos (xO (xO (xO (xI (xI (xI (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xI (xO xH)))))))) (Zpos (xO (xO (xO (xO (xI (xI (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xI (xO xH)))))))) (Zpos (xO (xO (xO (xI (xO (xI (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xO xH)))))))) (Zpos (xO (xO (xO (xO (xO (xI (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xO xH)))))))) (Zpos (xO (xO (xO (xI (xI (xO (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xO xH)))))))) (Zpos (xO (xO (xO (xO (xI (xO (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO xH)))))))) (Zpos (xO (xO (xO (xI (xO (xO (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xI xH))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO xH)))) (Zpos (xO (xO (xI xH))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO xH))))))) (Zpos (xO (xO (xO (xI (xO (xO xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI xH)))))) (Zpos (xO (xO (xO (xI (xI xH))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO xH))))) (Zpos (xO (xO (xO (xI xH)))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO xH)))))) (Zpos (xO (xO (xO (xI (xO xH))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO xH)))) (Zpos (xO (xO (xO (xO xH)))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI xH))))) (Zpos (xO (xO (xO (xO (xO xH))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) BinNums.Z0 (Zpos (xO (xO (xO xH))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO xH)))))) (Zpos (xO (xO (xO (xO (xI xH))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI xH)))))) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xO xH))))))) (Zpos (xO (xO (xO (xI (xI (xO xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xI xH))))))) (Zpos (xO (xO (xO (xI (xO (xI xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xI xH))))))) (Zpos (xO (xO (xO (xO (xI (xI xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xO xH))))))) (Zpos (xO (xO (xO (xO (xI (xO xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xO xH))))))) (Zpos (xO (xO (xO (xO (xO (xI xH)))))))) (@nil region))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xI xH)))))))) (S (S (S (S O))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xI xH)))))))) (S (S (S (S (S (S (S (S O))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO xH))))))) (S (S (S (S O))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO xH))))) (S (S (S (S O))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) BinNums.Z0) (S (S (S (S (S (S (S (S O))))))))) (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI xH)))))) (S (S (S (S (S (S (S (S O))))))))) (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO xH))))) (S (S (S (S O))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) BinNums.Z0) (S (S (S (S (S (S (S (S O))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI xH))))))) (S (S (S (S (S (S (S (S O))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xO xH)))))))) (S (S (S (S (S (S (S (S O))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))) (S (S (S (S (S (S (S (S O))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))))) (@nil (prod (prod (prod expr Z) nat) expr)))))))))))))))
      (M1 : forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH))))))
      (EM1 : M1 = wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos xH) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xO xH)))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO xH)))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xI xH))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO (xI xH))))) I))))) (zw (Z.add (cv_S v) (Zpos (xO (xO (xO xH)))))) (Z_to_le_bytes (S (S (S (S O)))) (Zpos (xO (xO (xO (xO (xO (xO (xI (xO (xI (xI (xI (xI (xI xH)))))))))))))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO xH))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) BinNums.Z0)) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI xH)))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xI (xI (xI (xI (xI (xI (xO (xI xH)))))))))))))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO xH))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xI (xI (xO (xI (xO xH)))))))))))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO xH)))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (Z.add (cv_S v) (Zpos (xO (xO (xO (xO (xO (xI (xO xH))))))))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO xH)))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO xH))))))))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI xH))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xI (xO (xO (xI xH))))))))))))) (zw (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (Z.add (cv_S v) (Zpos (xO (xO (xI (xI (xO (xO (xO xH))))))))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO xH)))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (szwrap (Zpos (xO (xO (xO (xO (xO xH)))))) (Z.add (cv_flush v) (Zneg (xI (xO xH))))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI xH)))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (ir_have (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xO xH))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (ir_left (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xI xH))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (cv_ZP v))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xI xH))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (cv_flush v))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xO xH))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (Zpos (xI (xO (xO (xO (xI (xO (xI (xO (xI (xI (xI (xI (xI xH)))))))))))))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xO xH))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (Zneg (xO (xO (xI (xO (xI (xI (xO (xO (xI (xI (xI (xI (xI xH))))))))))))))))
      (Hms1 : msteps DPSImg.psegsS (@mkst fx (cv_R0 v) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) pc6p_inflate) M s6p_rom) (@mkst fx R1 (@BV (Npos (xO (xO (xO (xO (xO (xO xH))))))) (addr! (AddrPS.f_inflate + 0x174)) I) M1 s6p_rom))
      (A1 : agree_out (@cons (prod Z Z) (@pair Z Z (Z.sub (cv_sp v) INF_FRAME) INF_FRAME) (@nil (prod Z Z))) M (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos xH) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xO xH)))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO xH)))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xI xH))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO (xI xH))))) I))))))
      (Gr1 : forall (x : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (_ : not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M x) (@None (bv (Npos (xO (xO (xO xH)))))))), not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos xH) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xO xH)))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO xH)))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xI xH))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO (xI xH))))) I)))) x) (@None (bv (Npos (xO (xO (xO xH))))))))
      (HMb : CMEM (iset_mode s TYPEDO) c (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos xH) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xO xH)))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO xH)))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xI xH))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO (xI xH))))) I))))) (zw (Z.add (cv_S v) (Zpos (xO (xO (xO xH)))))) (Z_to_le_bytes (S (S (S (S O)))) (Zpos (xO (xO (xO (xO (xO (xO (xI (xO (xI (xI (xI (xI (xI xH)))))))))))))))))
      (A2 : agree_out (@cons (prod Z Z) (@pair Z Z (Z.sub (cv_sp v) INF_FRAME) INF_FRAME) (@nil (prod Z Z))) (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos xH) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xO xH)))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO xH)))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xI xH))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO (xI xH))))) I))))) (zw (Z.add (cv_S v) (Zpos (xO (xO (xO xH)))))) (Z_to_le_bytes (S (S (S (S O)))) (Zpos (xO (xO (xO (xO (xO (xO (xI (xO (xI (xI (xI (xI (xI xH)))))))))))))))) M1)
      (Gr2 : forall (x : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (_ : not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos xH) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xO xH)))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO xH)))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xI xH))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO (xI xH))))) I))))) (zw (Z.add (cv_S v) (Zpos (xO (xO (xO xH)))))) (Z_to_le_bytes (S (S (S (S O)))) (Zpos (xO (xO (xO (xO (xO (xO (xI (xO (xI (xI (xI (xI (xI xH))))))))))))))) x) (@None (bv (Npos (xO (xO (xO xH)))))))), not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M1 x) (@None (bv (Npos (xO (xO (xO xH))))))))
      (HM1 : CMEM (iset_mode s TYPEDO) c M1)
      (Q12 : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xI xH)))) (I <: BvWf (Npos (xI (xO xH))) (Zpos (xO (xO (xI xH))))) : bv (Npos (xI (xO xH))))) (zw (Zpos (xO (xO (xO (xO (xO (xO (xI (xO (xI (xI (xI (xI (xI xH))))))))))))))))
      (R2 : bvmap (Npos (xI (xO xH))) (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
      (Hms2 : msteps DPSImg.psegsS (@mkst fx R1 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (addr! (AddrPS.f_inflate + 0x174))) M1 s6p_rom) (@mkst fx R2 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (arm6p_pc TYPEDO)) M1 s6p_rom))
      (Q9 : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R2 (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO xH)))) I)) (zw (Zneg (xI xH))))
      (Hfr2 : forall (rg : bv (Npos (xI (xO xH)))) (_ : @eq bool (reg_in rg (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO xH)))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xI xH)))) I) (@nil (bv (Npos (xI (xO xH)))))))) false), @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R2 rg) (getr R1 rg)),
    @ex (bvmap (Npos (xI (xO xH))) (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))) (fun R0 : bvmap (Npos (xI (xO xH))) (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) => @ex (forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH)))))) (fun M0 : forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH))))) => and (msteps DPSImg.psegsS (@mkst fx (cv_R0 v) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) pc6p_inflate) M s6p_rom) (@mkst fx R0 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (arm6p_pc (is_mode (s_entryM s)))) M0 s6p_rom)) (and (LMEM v (W1Mp s c) M0) (and (RETC v (W1Mp s c) M0) (and (LFIX v R0) (and (LVARS v (W1Mp s c) R0) (and (@eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R0 (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO xH)))) I)) (zw (Zneg (xI xH)))) (and (agree_out (@cons (prod Z Z) (@pair Z Z (Z.sub (cv_sp v) INF_FRAME) INF_FRAME) (@cons (prod Z Z) (@pair Z Z (Z.add (cv_S v) (Zpos (xO (xO (xO xH))))) (Zpos (xO (xO xH)))) (@nil (prod Z Z)))) M M0) (forall (x : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (_ : not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M x) (@None (bv (Npos (xO (xO (xO xH)))))))), not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M0 x) (@None (bv (Npos (xO (xO (xO xH)))))))))))))))).
  Proof.
    intros s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb HM0 Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Z0 Z8 Z16 Z24 Z32 Z40 Z48 Z56 Z64 Z72 Z80 Z96 Z88 C0 C8 C80 C88 P2 Eh Eb Ew Ewb Ewbits Ews Hput ET R1 HR1 Hfr1 Hinv M1 EM1 Hms1 A1 Gr1 HMb A2 Gr2 HM1 Q12 R2 Hms2 Q9 Hfr2.
      exists R2, M1.
      assert (Em : is_mode (s_entryM s) = TYPEDO) by (unfold s_entryM; rewrite (proj2 (Z.eqb_eq _ _) ET); destruct s; reflexivity).
      rewrite Em.
      split; [eapply msteps_trans; [| exact Hms2]; subst M1; by_run Hms1|].
      assert (Es : s_entryM s = iset_mode s TYPEDO) by (unfold s_entryM; rewrite (proj2 (Z.eqb_eq _ _) ET); reflexivity).
      split.
      { unfold W1Mp, W1M. rewrite Es. apply (LMEM_of_CMEM _ c _ M1 HM1); [| | reflexivity]; subst M1.
        - rewrite ?szwrap32_small by (clear - Cflush; lia). rewrite Hai. clear - CS Csp CfS. unfold sep in CfS. ifr_head.
          25: ifr_cell. 24: ifr_cell. 23: ifr_cell. 22: ifr_cell. 21: ifr_cell. 20: ifr_cell. 19: ifr_cell.
          18: ifr_cell. 17: ifr_cell. 16: ifr_cell. 15: ifr_cell. 14: ifr_cell. 13: ifr_cell.
          12: ifr_cell. 11: ifr_cell. 10: ifr_cell. 9: ifr_cell. 8: ifr_cell. 7: ifr_cell.
          6: ifr_cell. 5: ifr_cell. 4: ifr_cell. 3: ifr_cell. 2: ifr_cell. 1: ifr_cell.
        - cbn [ir_out]. rewrite Hao. unfold INF_FRAME. clear - CS Csp CfS CP0. unfold sep in CfS. tower_cell. }
      split. { unfold RETC, W1Mp, W1M, INF_FRAME. cbn [w_r ir_ret]. subst M1. unfold Z_OK. tower_cell. }
      split.
      { unfold LFIX, INF_FRAME, A6P_JTAB. repeat match goal with |- _ /\ _ => split end;
          (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr2 n eq_refl) end;
           first [ lazymatch goal with |- getr _ ?n = _ => symex_reg HR1 n as Q; rewrite Q; first [reflexivity | f_equal; lia] end
                 | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); first [assumption | reflexivity] end
                 | match goal with |- ?G => idtac "LFIX LEFT" G end ]). }
      split.
      { unfold LVARS, W1Mp, W1M. cbn [w_r ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next]. rewrite Eh, Eb.
        repeat match goal with |- _ /\ _ => split end;
          (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr2 n eq_refl) end;
           first [ lazymatch goal with |- getr _ ?n = _ => symex_reg HR1 n as Q; rewrite Q; first [reflexivity | f_equal; lia] end
                 | match goal with |- ?G => idtac "LVARS LEFT" G end ]). }
      split; [exact Q9|].
      split; [subst M1; unfold INF_FRAME; agree_tower | subst M1; grows_tower].
  Qed.
  

  Lemma pro_run_T : forall s (c : icall) M,
    CMEM s c M ->
    HEAD <= is_mode s <= MEM -> 0 <= is_bits s < 64 -> 0 <= is_hold s < 2 ^ 64 ->
    ic_avail_in c = cv_NI v - IPAD -> ic_avail_out c = cv_NO v -> ic_next_in c = IPAD -> ic_next_out c = 0 ->
    0 < cv_fa v -> 0 < cv_ff v ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    is_mode s = TYPE ->
    let s1 := s_entryM s in
    let w1 := W1Mp s c in
    exists R1 M1,
      msteps DPSImg.psegsS (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) (mkst R1 (Z_to_bv 64 (arm6p_pc (is_mode s1))) M1 s6p_rom)
      /\ LMEM v w1 M1 /\ RETC v w1 M1 /\ LFIX v R1 /\ LVARS v w1 R1 /\ getr R1 9 = zw (-3)
      /\ agree_out [(cv_sp v - INF_FRAME, INF_FRAME); (cv_S v + 8, 4)] M M1
      /\ (forall x, M x <> None -> M1 x <> None).
  Proof.
    intros s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11 L1E0. match type of L1E0 with ?T => change (l1_hide T) in L1E0 end. cbv zeta.
    open_ictx C. pose proof HM as HM0. open_cmem HM. open_zs Mzs. unfold mapped in *.
    pose proof (is6p_strm_h _ _ _ _ Msc) as C0. cbn [q_strm] in C0. rewrite Z.add_0_r in C0. rewrite Z.add_0_r in Z0.
    unfold HEAD, MEM in Hmode.
    pose proof (is6p_mode_h _ _ _ _ Msc) as C8. pose proof (is6p_hold_h _ _ _ _ Msc) as C80. pose proof (is6p_bits_h _ _ _ _ Msc) as C88.
    assert (P2 : getr (cv_R0 v) 2 = zw (cv_sp v - 224 + 224)) by (rewrite G2; f_equal; lia).
    pose proof (s_entryM_fields s) as (Eh & Eb & Ew & Ewb & Ewbits & Ews).
    assert (Hput : 0 <= ic_next_out c <= cv_NO v) by (clear - Hno CP0; lia).
     
    destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; [clear L1E0 | exfalso; exact (NT L1E0)].
    -  
      hide_disj_infl6p. l1sx_armP pro_pins ilP 80%nat [true; true; true; true; true; true; true; false; false] pro_rds
        (@nil (Z * expr)) [(45%nat, 16211); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64)] v
        (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (ic_avail_in c + IPAD) (ic_avail_out c) Z_OK)
        [is_mode s; cv_fa v; cv_ff v] NoVals F0
        (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) R1 HR1 Hfr1 Hms1.
        5: l1sx_cut_sok.
        22-35: l1sx_go.
        8-21: l1sx_go.
        5-7: l1sx_go.
        4: l1sx_ob_fb.
        3: l1sx_ob_vb.
        2: l1sx_ob_pins.
        1: l1sx_ob_sc.
      all: unhide_disj_infl6p.
      all: cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
      all: try arm_side.
      all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFTP1" G end.
      lazymatch type of Hms1 with msteps _ _ (mkst _ _ ?Mx _) =>
        lazymatch Mx with context [wbytes ?Mm (zw (cv_S v + 8)) ?bsm] =>
          assert (A1 : agree_out [(cv_sp v - INF_FRAME, INF_FRAME)] M Mm) by (unfold INF_FRAME; agree_tower);
          assert (Gr1 : forall x, M x <> None -> Mm x <> None) by grows_tower;
          pose proof (CMEM_mode _ c Mm TYPEDO (CMEM_agree_frame s c M Mm HM0 Hput A1 Gr1) Hput) as HMb;
          change (Z_to_le_bytes 4 TYPEDO) with bsm in HMb;
          assert (A2 : agree_out [(cv_sp v - INF_FRAME, INF_FRAME)] (wbytes Mm (zw (cv_S v + 8)) bsm) Mx) by (unfold INF_FRAME; agree_tower);
          assert (Gr2 : forall x, wbytes Mm (zw (cv_S v + 8)) bsm x <> None -> Mx x <> None) by grows_tower;
          pose proof (CMEM_agree_frame _ c _ Mx HMb Hput A2 Gr2) as HM1;
          set (M1 := Mx) in *
        end
      end.
      symex_reg HR1 (12%bv : reg) as Q12.
      destruct (disp_run TYPEDO ltac:(unfold HEAD, TYPEDO, MEM; lia) R1 M1 (cm_rod _ _ _ HM1) Q12
                  ltac:(symex_reg HR1 (31%bv : reg) as Q; exact Q)
                  ltac:(symex_reg HR1 (29%bv : reg) as Q; exact Q) ltac:(symex_reg HR1 (25%bv : reg) as Q; exact Q))
        as (R2 & Hms2 & Q9 & Hfr2).
      exact (pro_run_T_post s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb HM0 Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Z0 Z8 Z16 Z24 Z32 Z40 Z48 Z56 Z64 Z72 Z80 Z96 Z88 C0 C8 C80 C88 P2 Eh Eb Ew Ewb Ewbits Ews Hput ET R1 HR1 Hfr1 Hinv M1 eq_refl Hms1 A1 Gr1 HMb A2 Gr2 HM1 Q12 R2 Hms2 Q9 Hfr2).
  Qed.
  

  Lemma pro_run_N_post :
    forall (s : inflate_state)
      (c : icall)
      (M : forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH))))))
      (HM : CMEM s c M)
      (Hmode : and (Z.le (Zpos (xO (xO (xI (xO (xI (xI (xO (xO (xI (xI (xI (xI (xI xH)))))))))))))) (is_mode s)) (Z.le (is_mode s) (Zpos (xO (xI (xO (xO (xI (xO (xI (xO (xI (xI (xI (xI (xI xH))))))))))))))))
      (Hbits : and (Z.le BinNums.Z0 (is_bits s)) (Z.lt (is_bits s) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))
      (Hhold : and (Z.le BinNums.Z0 (is_hold s)) (Z.lt (is_hold s) (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH))))))))))
      (Hai : @eq Z (ic_avail_in c) (Z.sub (cv_NI v) (Zpos (xO (xO xH)))))
      (Hao : @eq Z (ic_avail_out c) (cv_NO v))
      (Hni : @eq Z (ic_next_in c) (Zpos (xO (xO xH))))
      (Hno : @eq Z (ic_next_out c) BinNums.Z0)
      (HFA : Z.lt BinNums.Z0 (cv_fa v))
      (HFF : Z.lt BinNums.Z0 (cv_ff v))
      (G2 : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO xH)) I)) (zw (cv_sp v)))
      (G10 : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO xH)))) I)) (zw (cv_ZP v)))
      (G11 : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO xH)))) I)) (zw (cv_flush v)))
      (Cret : ret_ok (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos xH) I)))
      (Csp : and (Z.le (Z.add (Z.add (addr! (AddrPS.img_hi + 0x0)) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (cv_sp v)) (and (Z.lt (cv_sp v) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xI xH)))))))) (@eq Z (Z.modulo (cv_sp v) (Zpos (xO (xO (xO (xO xH)))))) BinNums.Z0)))
      (CZP : and (Z.lt BinNums.Z0 (cv_ZP v)) (and (Z.lt (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH)))))))) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xI xH)))))))) (@eq Z (Z.modulo (cv_ZP v) (Zpos (xO (xO (xO xH))))) BinNums.Z0)))
      (CS : and (Z.lt BinNums.Z0 (cv_S v)) (and (Z.lt (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH)))))))))))))) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xI xH)))))))) (@eq Z (Z.modulo (cv_S v) (Zpos (xO (xO (xO (xO xH)))))) BinNums.Z0)))
      (CI0 : and (Z.lt BinNums.Z0 (cv_I0 v)) (and (Z.lt (Z.add (cv_I0 v) (cv_NI v)) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xI xH)))))))) (and (Z.le (Zpos (xO (xO xH))) (cv_NI v)) (Z.lt (cv_NI v) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH))))))))))
      (CP0 : and (Z.lt BinNums.Z0 (cv_P0 v)) (and (Z.lt (Z.add (cv_P0 v) (cv_NO v)) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xI xH)))))))) (and (Z.le BinNums.Z0 (cv_NO v)) (Z.lt (cv_NO v) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH))))))))))
      (CWB : and (Z.le BinNums.Z0 (cv_WB v)) (and (Z.lt (Z.add (cv_WB v) (cv_WN v)) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xI xH)))))))) (or (and (@eq Z (cv_WN v) BinNums.Z0) (@eq Z (cv_WB v) BinNums.Z0)) (and (and (Z.lt BinNums.Z0 (cv_WN v)) (Z.le (cv_WN v) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xO xH)))))))) (and (Z.lt BinNums.Z0 (cv_WB v)) (@eq Z (Z.modulo (cv_WB v) (Zpos (xO (xO (xO (xO xH)))))) BinNums.Z0))))))
      (Cflush : and (Z.le BinNums.Z0 (cv_flush v)) (Z.le (cv_flush v) (Zpos (xO (xI xH)))))
      (CTOT0 : and (Z.le BinNums.Z0 (cv_TOT0 v)) (Z.lt (cv_TOT0 v) (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH))))))))))
      (Chooks : and (and (Z.le BinNums.Z0 (cv_fa v)) (Z.lt (cv_fa v) (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))) (and (and (Z.le BinNums.Z0 (cv_ff v)) (Z.lt (cv_ff v) (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))) (and (Z.le BinNums.Z0 (cv_opq v)) (Z.lt (cv_opq v) (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH))))))))))))
      (Cnofast : True)
      (CoZ : offimg (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH))))))))
      (CoS : offimg (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))))
      (CoI : forall _ : Z.lt BinNums.Z0 (cv_NI v), offimg (cv_I0 v) (cv_NI v))
      (CoP : forall _ : Z.lt BinNums.Z0 (cv_NO v), offrod (cv_P0 v) (cv_NO v))
      (CoW : offimg (cv_WB v) (cv_WN v))
      (CfZ : sep (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (Z.add (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH))))))))
      (CfS : sep (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (Z.add (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))))
      (CfI : forall _ : Z.lt BinNums.Z0 (cv_NI v), sep (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (Z.add (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (cv_I0 v) (cv_NI v))
      (CfP : forall _ : Z.lt BinNums.Z0 (cv_NO v), sep (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (Z.add (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (cv_P0 v) (cv_NO v))
      (CfW : sep (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (Z.add (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (cv_WB v) (cv_WN v))
      (CZS : sep (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH))))))) (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))))
      (CZI : sep (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH))))))) (cv_I0 v) (cv_NI v))
      (CZO : sep (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH))))))) (cv_P0 v) (cv_NO v))
      (CZW : sep (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH))))))) (cv_WB v) (cv_WN v))
      (CSI : forall _ : Z.lt BinNums.Z0 (cv_NI v), sep (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))) (cv_I0 v) (cv_NI v))
      (CSP : forall _ : Z.lt BinNums.Z0 (cv_NO v), sep (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))) (cv_P0 v) (cv_NO v))
      (CSW : sep (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))) (cv_WB v) (cv_WN v))
      (CIP : sep (cv_I0 v) (cv_NI v) (cv_P0 v) (cv_NO v))
      (CIW : forall _ : Z.lt BinNums.Z0 (cv_NI v), sep (cv_I0 v) (cv_NI v) (cv_WB v) (cv_WN v))
      (CPW : forall _ : Z.lt BinNums.Z0 (cv_NO v), sep (cv_P0 v) (cv_NO v) (cv_WB v) (cv_WN v))
      (Csp47 : Z.le (cv_sp v) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xO xH))))))))
      (CSb : Z.le (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH)))))))))))))) (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))))
      (HM0 : CMEM s c M)
      (Mrod : rod6p_clear M)
      (Msc : is6_scalars M (cv_S v) (ISP (cv_ZP v) (cv_WB v)) (iset_head s (cv_hd v)))
      (Mlens : cells DPSImg.psegsS M (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xI (xO xH))))))))) (Zpos (xO xH)) (S (S O)) (Zpos (xO (xO (xO (xO (xO (xO (xI (xO xH))))))))) (@arr_get Z (is_lens s)))
      (Mwork : cells DPSImg.psegsS M (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xI (xO (xO (xI xH))))))))))) (Zpos (xO xH)) (S (S O)) (Zpos (xO (xO (xO (xO (xO (xI (xO (xO xH))))))))) (@arr_get Z (is_work s)))
      (Mcodes : cells DPSImg.psegsS M (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xI (xI (xO (xI (xO xH)))))))))))) (Zpos (xO (xO xH))) (S (S (S (S O)))) (Zpos (xO (xO (xI (xO (xO (xI (xO (xI (xI (xO xH))))))))))) (@arr_get Z (is_codes s)))
      (Mwin : forall _ : not (@eq Z (cv_WN v) BinNums.Z0), cells DPSImg.psegsS M (cv_WB v) (Zpos xH) (S O) (cv_WN v) (@arr_get Z (is_window s)))
      (Minp : cells DPSImg.psegsS M (cv_I0 v) (Zpos xH) (S O) (cv_NI v) (@arr_get Z (ic_input c)))
      (Mout : cells DPSImg.psegsS M (cv_P0 v) (Zpos xH) (S O) (ic_next_out c) (@arr_get Z (ic_outbuf c)))
      (Mzs : izs6p v M c)
      (Mmap_f : forall (x : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (_ : and (Z.le (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x)) (Z.lt (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x) (Z.add (Z.sub (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (Z.add (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH)))))))))))), not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M x) (@None (bv (Npos (xO (xO (xO xH))))))))
      (Mmap_Z : forall (x : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (_ : and (Z.le (cv_ZP v) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x)) (Z.lt (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x) (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xI xH)))))))))), not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M x) (@None (bv (Npos (xO (xO (xO xH))))))))
      (Mmap_S : forall (x : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (_ : and (Z.le (cv_S v) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x)) (Z.lt (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x) (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH)))))))))))))))), not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M x) (@None (bv (Npos (xO (xO (xO xH))))))))
      (Mmap_P : forall (x : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (_ : and (Z.le (cv_P0 v) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x)) (Z.lt (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x) (Z.add (cv_P0 v) (cv_NO v)))), not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M x) (@None (bv (Npos (xO (xO (xO xH))))))))
      (Mmap_W : forall (_ : not (@eq Z (cv_WN v) BinNums.Z0)) (x : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (_ : and (Z.le (cv_WB v) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x)) (Z.lt (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) x) (Z.add (cv_WB v) (cv_WN v)))), not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M x) (@None (bv (Npos (xO (xO (xO xH))))))))
      (Z0 : cell DPSImg.psegsS M (cv_ZP v) (S (S (S (S (S (S (S (S O)))))))) (Z.add (cv_I0 v) (ic_next_in c)))
      (Z8 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO xH))))) (S (S (S (S O)))) (ic_avail_in c))
      (Z16 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xO xH)))))) (S (S (S (S (S (S (S (S O)))))))) (ic_total_in c))
      (Z24 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xI xH)))))) (S (S (S (S (S (S (S (S O)))))))) (Z.add (cv_P0 v) (ic_next_out c)))
      (Z32 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xO (xO xH))))))) (S (S (S (S O)))) (ic_avail_out c))
      (Z40 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xI (xO xH))))))) (S (S (S (S (S (S (S (S O)))))))) (ic_total_out c))
      (Z48 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xO (xI xH))))))) (S (S (S (S (S (S (S (S O)))))))) (msg6p_addr (ic_msg c)))
      (Z56 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xI (xI xH))))))) (S (S (S (S (S (S (S (S O)))))))) (cv_S v))
      (Z64 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (cv_fa v))
      (Z72 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xI (xO (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (cv_ff v))
      (Z80 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xO (xI (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (cv_opq v))
      (Z96 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xO (xO (xI xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (ic_adler c))
      (Z88 : cell DPSImg.psegsS M (Z.add (cv_ZP v) (Zpos (xO (xO (xO (xI (xI (xO xH)))))))) (S (S (S (S O)))) (ic_data_type c))
      (C0 : cell DPSImg.psegsS M (cv_S v) (S (S (S (S (S (S (S (S O)))))))) (cv_ZP v))
      (C8 : cell DPSImg.psegsS M (Z.add (cv_S v) (Zpos (xO (xO (xO xH))))) (S (S (S (S O)))) (is_mode s))
      (C80 : cell DPSImg.psegsS M (Z.add (cv_S v) (Zpos (xO (xO (xO (xO (xO (xI xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (is_hold s))
      (C88 : cell DPSImg.psegsS M (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xI xH)))))))) (S (S (S (S O)))) (is_bits s))
      (P2 : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO xH)) I)) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))))))
      (Eh : @eq Z (is_hold (s_entryM s)) (is_hold s))
      (Eb : @eq Z (is_bits (s_entryM s)) (is_bits s))
      (Ew : @eq arr (is_window (s_entryM s)) (is_window s))
      (Ewb : @eq (option blk) (is_window_blk (s_entryM s)) (is_window_blk s))
      (Ewbits : @eq Z (is_wbits (s_entryM s)) (is_wbits s))
      (Ews : @eq Z (is_wsize (s_entryM s)) (is_wsize s))
      (Hput : and (Z.le BinNums.Z0 (ic_next_out c)) (Z.le (ic_next_out c) (cv_NO v)))
      (NT : not (@eq Z (is_mode s) TYPE))
      (R1 : bvmap (Npos (xI (xO xH))) (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
      (HR1 : regs_ok (mkE (cv_R0 v) (@app Z (@cons Z (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (@cons Z (cv_S v) (@cons Z (cv_ZP v) (@cons Z (cv_flush v) (@cons Z (ir_have (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (cv_P0 v) (@cons Z (ir_put (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (ir_left (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (ir_hold (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (ir_bits (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (ir_out (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (cv_I0 v) (@cons Z (ir_next (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (is_mode s) (@cons Z (cv_fa v) (@cons Z (cv_ff v) (@nil Z))))))))))))))))) NoVals) F0 F0') (@cons expr (EVar O) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S O)))) (@cons expr (EVar (S (S (S (S O))))) (@cons expr (EVar (S (S (S (S (S O)))))) (@cons expr (EVar (S (S (S (S (S (S O))))))) (@cons expr (EVar (S (S (S (S (S (S (S O)))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S O)))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))) (@cons expr (ELit (addr! (AddrPS.d_crc_braid_table + 0xe6c))) (@cons expr (ELit (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))) (@cons expr (ELit (Zpos (xI (xI (xI (xI (xI (xI (xO (xO (xI (xI (xI (xI (xI xH))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))) (@cons expr (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))) (@cons expr (ELit (Zpos (xI (xO (xO (xO (xI (xO (xI (xO (xI (xI (xI (xI (xI xH))))))))))))))) (@cons expr (ELit (Zneg (xO xH))) (@cons expr (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (ELit (Zpos (xO (xO (xO (xI (xO (xI (xO xH)))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))) (@cons expr (ELit (addr! (AddrPS.a_inflate_1 + 0x0))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))) (@cons expr (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))) (@cons expr (ELit (Zpos (xO (xI (xI (xI xH)))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))) (@cons expr (ELit (Zneg (xO (xO (xI (xO (xI (xI (xO (xO (xI (xI (xI (xI (xI xH))))))))))))))) (@nil expr))))))))))))))))))))))))))))))))) R1)
      (Hfr1 : forall (r : bv (Npos (xI (xO xH)))) (_ : @eq bool (reg_in r (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos xH) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xO xH)) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xO xH)))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xI xH)))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xI xH)))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xI xH)))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xI xH)))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO (xO xH))))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO (xO xH))))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xI (xO xH))))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xI (xO xH))))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xI (xO xH))))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xI (xO xH))))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xO (xI xH))))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO (xI xH))))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO (xI xH))))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xI (xI xH))))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xI (xI xH))))) I) (@nil (bv (Npos (xI (xO xH)))))))))))))))))))))))) false), @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 r) (getr (cv_R0 v) r))
      (Hinv : inv_ok DPSImg.psegsS M (mkE (cv_R0 v) (@app Z (@cons Z (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (@cons Z (cv_S v) (@cons Z (cv_ZP v) (@cons Z (cv_flush v) (@cons Z (ir_have (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (cv_P0 v) (@cons Z (ir_put (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (ir_left (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (ir_hold (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (ir_bits (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (ir_out (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (cv_I0 v) (@cons Z (ir_next (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)) (@cons Z (is_mode s) (@cons Z (cv_fa v) (@cons Z (cv_ff v) (@nil Z))))))))))))))))) NoVals) F0 F0') (SS (ELit (addr! (AddrPS.f_inflate + 0x174))) (@cons expr (EVar O) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S O)))) (@cons expr (EVar (S (S (S (S O))))) (@cons expr (EVar (S (S (S (S (S O)))))) (@cons expr (EVar (S (S (S (S (S (S O))))))) (@cons expr (EVar (S (S (S (S (S (S (S O)))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S O)))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))) (@cons expr (ELit (addr! (AddrPS.d_crc_braid_table + 0xe6c))) (@cons expr (ELit (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))) (@cons expr (ELit (Zpos (xI (xI (xI (xI (xI (xI (xO (xO (xI (xI (xI (xI (xI xH))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))) (@cons expr (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))) (@cons expr (ELit (Zpos (xI (xO (xO (xO (xI (xO (xI (xO (xI (xI (xI (xI (xI xH))))))))))))))) (@cons expr (ELit (Zneg (xO xH))) (@cons expr (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (ELit (Zpos (xO (xO (xO (xI (xO (xI (xO xH)))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))) (@cons expr (ELit (addr! (AddrPS.a_inflate_1 + 0x0))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))) (@cons expr (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))) (@cons expr (ELit (Zpos (xO (xI (xI (xI xH)))))) (@cons expr (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))) (@cons expr (ELit (Zneg (xO (xO (xI (xO (xI (xI (xO (xO (xI (xI (xI (xI (xI xH))))))))))))))) (@nil expr))))))))))))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xO xH))))))) (S (S (S (S (S (S (S (S O)))))))) (ELit (Zneg (xO (xO (xI (xO (xI (xI (xO (xO (xI (xI (xI (xI (xI xH)))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xO xH))))))) (S (S (S (S (S (S (S (S O)))))))) (ELit (Zpos (xI (xO (xO (xO (xI (xO (xI (xO (xI (xI (xI (xI (xI xH)))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xI xH))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xI xH))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xO xH))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI xH)))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO xH)))))) (S (S (S (S (S (S (S (S O)))))))) (ESx (Zpos (xO (xO (xO (xO (xO xH)))))) (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))) (ELit (Zneg (xI (xO xH))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) BinNums.Z0 (S (S (S (S (S (S (S (S O)))))))) (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (ELit (Zpos (xO (xO (xI (xI (xO (xO (xO xH))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI xH))))) (S (S (S (S (S (S (S (S O)))))))) (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (ELit (Zpos (xO (xO (xO (xI (xO (xI (xO (xO (xI xH))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO xH)))) (S (S (S (S (S (S (S (S O)))))))) (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (ELit (Zpos (xO (xO (xO (xI (xO (xO (xO xH))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO xH)))))) (S (S (S (S (S (S (S (S O)))))))) (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (ELit (Zpos (xO (xO (xO (xO (xO (xI (xO xH))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO xH))))) (S (S (S (S (S (S (S (S O)))))))) (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (ELit (Zpos (xO (xO (xO (xI (xO (xI (xI (xO (xI (xO xH)))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI xH)))))) (S (S (S (S (S (S (S (S O)))))))) (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (ELit (Zpos (xO (xO (xO (xI (xI (xI (xI (xI (xI (xI (xO (xI xH)))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO xH))))))) (S (S (S (S (S (S (S (S O)))))))) (ELit BinNums.Z0)) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xI xH))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xI (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xI (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xI (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xI (xO xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xI xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S (S O))))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xI xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S (S (S (S (S (S (S (S O)))))))))) (@cons sentry (SE (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xI xH)))))))) (S (S (S (S (S (S (S (S O)))))))) (EVar (S O))) (@nil sentry)))))))))))))))))))))))))))) (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) (Zpos (xI (xI xH)))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))))))) (Zpos (xI (xI (xO (xO (xI (xO (xI (xO (xI (xI (xI (xI (xI xH))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z O (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S O) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S O)) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S O))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S O)))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S O))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S O)))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S O))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S O)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S O))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S O)))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S O))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod nat Z) (@pair nat Z (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@nil (prod nat Z)))))))))))))))))))))))))))))))))))))))))))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) BinNums.Z0 (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) BinNums.Z0 (Zpos (xO (xO (xO (xO (xI (xO xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) BinNums.Z0 (Zpos (xO (xO (xI (xI (xO (xI xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xI xH)))))))) (Zpos (xO (xO (xO (xI (xI (xO (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xI xH)))))))) (Zpos (xO (xO (xO (xO (xI (xO (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH)))))))) (Zpos (xO (xO (xO (xI (xO (xO (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xI (xO xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xI (xO xH)))))))) (Zpos (xO (xO (xO (xI (xI (xI (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xI (xO xH)))))))) (Zpos (xO (xO (xO (xO (xI (xI (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xI (xO xH)))))))) (Zpos (xO (xO (xO (xI (xO (xI (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xO xH)))))))) (Zpos (xO (xO (xO (xO (xO (xI (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xO xH)))))))) (Zpos (xO (xO (xO (xI (xI (xO (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xO xH)))))))) (Zpos (xO (xO (xO (xO (xI (xO (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO xH)))))))) (Zpos (xO (xO (xO (xI (xO (xO (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xI xH))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO xH))))))) (Zpos (xO (xO (xO (xI (xO (xO xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI xH)))))) (Zpos (xO (xO (xO (xI (xI xH))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO xH))))) (Zpos (xO (xO (xO (xI xH)))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO xH)))))) (Zpos (xO (xO (xO (xI (xO xH))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO xH)))) (Zpos (xO (xO (xO (xO xH)))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI xH))))) (Zpos (xO (xO (xO (xO (xO xH))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) BinNums.Z0 (Zpos (xO (xO (xO xH))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO xH)))))) (Zpos (xO (xO (xO (xO (xI xH))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI xH)))))) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xO xH))))))) (Zpos (xO (xO (xO (xI (xI (xO xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xI xH))))))) (Zpos (xO (xO (xO (xI (xO (xI xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xI xH))))))) (Zpos (xO (xO (xO (xO (xI (xI xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xO xH))))))) (Zpos (xO (xO (xO (xO (xI (xO xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xO xH))))))) (Zpos (xO (xO (xO (xO (xO (xI xH)))))))) (@nil region))))))))))))))))))))))))))))))) (@cons (prod region region) (@pair region region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) BinNums.Z0 (Zpos (xO (xO (xI (xI (xO (xI xH)))))))) (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) BinNums.Z0 (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))))) (@cons (prod region region) (@pair region region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) BinNums.Z0 (Zpos (xO (xO (xO (xO (xI (xO xH)))))))) (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) BinNums.Z0 (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))))) (@nil (prod region region)))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xI xH)))))))) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xI xH)))))))) (Zpos (xO (xO (xO (xI (xI (xO (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xI xH)))))))) (Zpos (xO (xO (xO (xO (xI (xO (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH)))))))) (Zpos (xO (xO (xO (xI (xO (xO (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xI (xO xH)))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xI (xO xH)))))))) (Zpos (xO (xO (xO (xI (xI (xI (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xI (xO xH)))))))) (Zpos (xO (xO (xO (xO (xI (xI (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xI (xO xH)))))))) (Zpos (xO (xO (xO (xI (xO (xI (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xO xH)))))))) (Zpos (xO (xO (xO (xO (xO (xI (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xO xH)))))))) (Zpos (xO (xO (xO (xI (xI (xO (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xO xH)))))))) (Zpos (xO (xO (xO (xO (xI (xO (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO xH)))))))) (Zpos (xO (xO (xO (xI (xO (xO (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xI xH))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO xH))))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO xH))))))) (Zpos (xO (xO (xO (xI (xO (xO xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI xH)))))) (Zpos (xO (xO (xO (xI (xI xH))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO xH))))) (Zpos (xO (xO (xO (xI xH)))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO xH)))))) (Zpos (xO (xO (xO (xI (xO xH))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO xH)))) (Zpos (xO (xO (xO (xO xH)))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI xH))))) (Zpos (xO (xO (xO (xO (xO xH))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) BinNums.Z0 (Zpos (xO (xO (xO xH))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO xH)))))) (Zpos (xO (xO (xO (xO (xI xH))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI xH)))))) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xI (xO xH))))))) (Zpos (xO (xO (xO (xI (xI (xO xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xI xH))))))) (Zpos (xO (xO (xO (xI (xO (xI xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xI xH))))))) (Zpos (xO (xO (xO (xO (xI (xI xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xO xH))))))) (Zpos (xO (xO (xO (xO (xI (xO xH)))))))) (@cons region (RG (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI (xO xH))))))) (Zpos (xO (xO (xO (xO (xO (xI xH)))))))) (@nil region)))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xI xH)))))))) (S (S (S (S O))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xI xH)))))))) (S (S (S (S (S (S (S (S O))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO xH))))))) (S (S (S (S O))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO xH))))) (S (S (S (S O))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) BinNums.Z0) (S (S (S (S (S (S (S (S O))))))))) (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI xH)))))) (S (S (S (S (S (S (S (S O))))))))) (EAdd (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO xH))))) (S (S (S (S O))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))) BinNums.Z0) (S (S (S (S (S (S (S (S O))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xI xH))))))) (S (S (S (S (S (S (S (S O))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xI (xO (xO xH)))))))) (S (S (S (S (S (S (S (S O))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))))))))))))))))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))))))))))))))))))))))) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))) (S (S (S (S (S (S (S (S O))))))))) (EVar (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))))) (@nil (prod (prod (prod expr Z) nat) expr)))))))))))))))
      (M1 : forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH))))))
      (EM1 : M1 = wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos xH) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xO xH)))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO xH)))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xI (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xI (xO xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO (xO xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xO (xI (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xI xH))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) (getr (cv_R0 v) (@BV (Npos (xI (xO xH))) (Zpos (xI (xI (xO (xI xH))))) I))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xO xH))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) BinNums.Z0)) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI xH)))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xI (xI (xI (xI (xI (xI (xO (xI xH)))))))))))))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO xH))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xI (xI (xO (xI (xO xH)))))))))))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO xH)))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (Z.add (cv_S v) (Zpos (xO (xO (xO (xO (xO (xI (xO xH))))))))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO xH)))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xO (xO xH))))))))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI xH))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (Z.add (cv_S v) (Zpos (xO (xO (xO (xI (xO (xI (xO (xO (xI xH))))))))))))) (zw (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH)))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (Z.add (cv_S v) (Zpos (xO (xO (xI (xI (xO (xO (xO xH))))))))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO xH)))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (szwrap (Zpos (xO (xO (xO (xO (xO xH)))))) (Z.add (cv_flush v) (Zneg (xI (xO xH))))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI xH)))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (ir_have (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xI (xO xH))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (ir_left (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (Z.add (ic_avail_in c) (Zpos (xO (xO xH)))) (ic_avail_out c) Z_OK)))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xO (xO (xI xH))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (cv_ZP v))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xI xH))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (cv_flush v))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xO (xO xH))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (Zpos (xI (xO (xO (xO (xI (xO (xI (xO (xI (xI (xI (xI (xI xH)))))))))))))))) (zw (Z.add (Z.sub (cv_sp v) (Zpos (xO (xO (xO (xO (xO (xI (xI xH))))))))) (Zpos (xO (xO (xO (xI (xI (xO xH))))))))) (Z_to_le_bytes (S (S (S (S (S (S (S (S O)))))))) (Zneg (xO (xO (xI (xO (xI (xI (xO (xO (xI (xI (xI (xI (xI xH))))))))))))))))
      (Hms1 : msteps DPSImg.psegsS (@mkst fx (cv_R0 v) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) pc6p_inflate) M s6p_rom) (@mkst fx R1 (@BV (Npos (xO (xO (xO (xO (xO (xO xH))))))) (addr! (AddrPS.f_inflate + 0x174)) I) M1 s6p_rom))
      (A1 : agree_out (@cons (prod Z Z) (@pair Z Z (Z.sub (cv_sp v) INF_FRAME) INF_FRAME) (@nil (prod Z Z))) M M1)
      (Gr1 : forall (x : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (_ : not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M x) (@None (bv (Npos (xO (xO (xO xH)))))))), not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M1 x) (@None (bv (Npos (xO (xO (xO xH))))))))
      (HM1 : CMEM s c M1)
      (Q12 : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R1 (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xI xH)))) (I <: BvWf (Npos (xI (xO xH))) (Zpos (xO (xO (xI xH))))) : bv (Npos (xI (xO xH))))) (zw (is_mode s)))
      (R2 : bvmap (Npos (xI (xO xH))) (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
      (Hms2 : msteps DPSImg.psegsS (@mkst fx R1 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (addr! (AddrPS.f_inflate + 0x174))) M1 s6p_rom) (@mkst fx R2 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (arm6p_pc (is_mode s))) M1 s6p_rom))
      (Q9 : @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R2 (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO xH)))) I)) (zw (Zneg (xI xH))))
      (Hfr2 : forall (rg : bv (Npos (xI (xO xH)))) (_ : @eq bool (reg_in rg (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO xH)))) I) (@cons (bv (Npos (xI (xO xH)))) (@BV (Npos (xI (xO xH))) (Zpos (xO (xO (xI xH)))) I) (@nil (bv (Npos (xI (xO xH)))))))) false), @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R2 rg) (getr R1 rg)),
    @ex (bvmap (Npos (xI (xO xH))) (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))) (fun R0 : bvmap (Npos (xI (xO xH))) (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) => @ex (forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH)))))) (fun M0 : forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH))))) => and (msteps DPSImg.psegsS (@mkst fx (cv_R0 v) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) pc6p_inflate) M s6p_rom) (@mkst fx R0 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (arm6p_pc (is_mode (s_entryM s)))) M0 s6p_rom)) (and (LMEM v (W1Mp s c) M0) (and (RETC v (W1Mp s c) M0) (and (LFIX v R0) (and (LVARS v (W1Mp s c) R0) (and (@eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (getr R0 (@BV (Npos (xI (xO xH))) (Zpos (xI (xO (xO xH)))) I)) (zw (Zneg (xI xH)))) (and (agree_out (@cons (prod Z Z) (@pair Z Z (Z.sub (cv_sp v) INF_FRAME) INF_FRAME) (@cons (prod Z Z) (@pair Z Z (Z.add (cv_S v) (Zpos (xO (xO (xO xH))))) (Zpos (xO (xO xH)))) (@nil (prod Z Z)))) M M0) (forall (x : bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) (_ : not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M x) (@None (bv (Npos (xO (xO (xO xH)))))))), not (@eq (option (bv (Npos (xO (xO (xO xH)))))) (M0 x) (@None (bv (Npos (xO (xO (xO xH)))))))))))))))).
  Proof.
    intros s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb HM0 Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Z0 Z8 Z16 Z24 Z32 Z40 Z48 Z56 Z64 Z72 Z80 Z96 Z88 C0 C8 C80 C88 P2 Eh Eb Ew Ewb Ewbits Ews Hput NT R1 HR1 Hfr1 Hinv M1 EM1 Hms1 A1 Gr1 HM1 Q12 R2 Hms2 Q9 Hfr2.
      exists R2, M1.
      assert (Es : s_entryM s = s) by (unfold s_entryM; rewrite (proj2 (Z.eqb_neq _ _) NT); reflexivity).
      rewrite Es.
      split; [eapply msteps_trans; [| exact Hms2]; subst M1; by_run Hms1|].
      split.
      { unfold W1Mp, W1M. rewrite Es. apply (LMEM_of_CMEM _ c _ M1 HM1); [| | reflexivity]; subst M1.
        - rewrite ?szwrap32_small by (clear - Cflush; lia). rewrite Hai. clear - CS Csp CfS. unfold sep in CfS. ifr_head.
          25: ifr_cell. 24: ifr_cell. 23: ifr_cell. 22: ifr_cell. 21: ifr_cell. 20: ifr_cell. 19: ifr_cell.
          18: ifr_cell. 17: ifr_cell. 16: ifr_cell. 15: ifr_cell. 14: ifr_cell. 13: ifr_cell.
          12: ifr_cell. 11: ifr_cell. 10: ifr_cell. 9: ifr_cell. 8: ifr_cell. 7: ifr_cell.
          6: ifr_cell. 5: ifr_cell. 4: ifr_cell. 3: ifr_cell. 2: ifr_cell. 1: ifr_cell.
        - cbn [ir_out]. rewrite Hao. unfold INF_FRAME. clear - CS Csp CfS CP0. unfold sep in CfS. tower_cell. }
      split. { unfold RETC, W1Mp, W1M, INF_FRAME. cbn [w_r ir_ret]. subst M1. unfold Z_OK. tower_cell. }
      split.
      { unfold LFIX, INF_FRAME, A6P_JTAB. repeat match goal with |- _ /\ _ => split end;
          (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr2 n eq_refl) end;
           first [ lazymatch goal with |- getr _ ?n = _ => symex_reg HR1 n as Q; rewrite Q; first [reflexivity | f_equal; lia] end
                 | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); first [assumption | reflexivity] end
                 | match goal with |- ?G => idtac "LFIX LEFT" G end ]). }
      split.
      { unfold LVARS, W1Mp, W1M. cbn [w_r ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next]. rewrite Es.
        repeat match goal with |- _ /\ _ => split end;
          (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr2 n eq_refl) end;
           first [ lazymatch goal with |- getr _ ?n = _ => symex_reg HR1 n as Q; rewrite Q; first [reflexivity | f_equal; lia] end
                 | match goal with |- ?G => idtac "LVARS LEFT" G end ]). }
      split; [exact Q9|].
      split; [subst M1; unfold INF_FRAME | subst M1; grows_tower].
       
       
      apply (agree_out_weaken [(cv_sp v - INF_FRAME, INF_FRAME)]).
      2: intros x Hx; cbn [in_franges] in Hx |- *; tauto.
      1: do 8 agree_step.
      all: agree_tower.
  Qed.
  

  Lemma pro_run_N : forall s (c : icall) M,
    CMEM s c M ->
    HEAD <= is_mode s <= MEM -> 0 <= is_bits s < 64 -> 0 <= is_hold s < 2 ^ 64 ->
    ic_avail_in c = cv_NI v - IPAD -> ic_avail_out c = cv_NO v -> ic_next_in c = IPAD -> ic_next_out c = 0 ->
    0 < cv_fa v -> 0 < cv_ff v ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    is_mode s <> TYPE ->
    let s1 := s_entryM s in
    let w1 := W1Mp s c in
    exists R1 M1,
      msteps DPSImg.psegsS (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) (mkst R1 (Z_to_bv 64 (arm6p_pc (is_mode s1))) M1 s6p_rom)
      /\ LMEM v w1 M1 /\ RETC v w1 M1 /\ LFIX v R1 /\ LVARS v w1 R1 /\ getr R1 9 = zw (-3)
      /\ agree_out [(cv_sp v - INF_FRAME, INF_FRAME); (cv_S v + 8, 4)] M M1
      /\ (forall x, M x <> None -> M1 x <> None).
  Proof.
    intros s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11 L1E0. match type of L1E0 with ?T => change (l1_hide T) in L1E0 end. cbv zeta.
    open_ictx C. pose proof HM as HM0. open_cmem HM. open_zs Mzs. unfold mapped in *.
    pose proof (is6p_strm_h _ _ _ _ Msc) as C0. cbn [q_strm] in C0. rewrite Z.add_0_r in C0. rewrite Z.add_0_r in Z0.
    unfold HEAD, MEM in Hmode.
    pose proof (is6p_mode_h _ _ _ _ Msc) as C8. pose proof (is6p_hold_h _ _ _ _ Msc) as C80. pose proof (is6p_bits_h _ _ _ _ Msc) as C88.
    assert (P2 : getr (cv_R0 v) 2 = zw (cv_sp v - 224 + 224)) by (rewrite G2; f_equal; lia).
    pose proof (s_entryM_fields s) as (Eh & Eb & Ew & Ewb & Ewbits & Ews).
    assert (Hput : 0 <= ic_next_out c <= cv_NO v) by (clear - Hno CP0; lia).
     
    destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; [exfalso; exact (L1E0 ET) | clear L1E0].
    -  
      hide_disj_infl6p. l1sx_armP pro_pins ilP 80%nat [true; true; true; true; true; true; true; false; true] pro_rds
        (@nil (Z * expr)) [(45%nat, 16211); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64)] v
        (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (ic_avail_in c + IPAD) (ic_avail_out c) Z_OK)
        [is_mode s; cv_fa v; cv_ff v] NoVals F0
        (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) R1 HR1 Hfr1 Hms1.
        5: l1sx_cut_sok.
        22-34: l1sx_go.
        9-21: l1sx_go.
        5-8: l1sx_go.
        4: l1sx_ob_fb.
        3: l1sx_ob_vb.
        2: l1sx_ob_pins.
        1: l1sx_ob_sc.
      all: unhide_disj_infl6p.
      all: cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
      all: try arm_side.
      all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFTP2" G end.
      lazymatch type of Hms1 with msteps _ _ (mkst _ _ ?Mx _) =>
        assert (A1 : agree_out [(cv_sp v - INF_FRAME, INF_FRAME)] M Mx) by (unfold INF_FRAME; agree_tower);
        assert (Gr1 : forall x, M x <> None -> Mx x <> None) by grows_tower;
        pose proof (CMEM_agree_frame s c M Mx HM0 Hput A1 Gr1) as HM1;
        set (M1 := Mx) in *
      end.
      symex_reg HR1 (12%bv : reg) as Q12.
      destruct (disp_run (is_mode s) ltac:(unfold HEAD, MEM; lia) R1 M1 (cm_rod _ _ _ HM1) Q12
                  ltac:(symex_reg HR1 (31%bv : reg) as Q; exact Q)
                  ltac:(symex_reg HR1 (29%bv : reg) as Q; exact Q) ltac:(symex_reg HR1 (25%bv : reg) as Q; exact Q))
        as (R2 & Hms2 & Q9 & Hfr2).
      exact (pro_run_N_post s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb HM0 Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Z0 Z8 Z16 Z24 Z32 Z40 Z48 Z56 Z64 Z72 Z80 Z96 Z88 C0 C8 C80 C88 P2 Eh Eb Ew Ewb Ewbits Ews Hput NT R1 HR1 Hfr1 Hinv M1 eq_refl Hms1 A1 Gr1 HM1 Q12 R2 Hms2 Q9 Hfr2).
  Qed.
  Lemma pro_run : forall s (c : icall) M,
    CMEM s c M ->
    HEAD <= is_mode s <= MEM -> 0 <= is_bits s < 64 -> 0 <= is_hold s < 2 ^ 64 ->
    ic_avail_in c = cv_NI v - IPAD -> ic_avail_out c = cv_NO v -> ic_next_in c = IPAD -> ic_next_out c = 0 ->
    0 < cv_fa v -> 0 < cv_ff v ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    let s1 := s_entryM s in
    let w1 := W1Mp s c in
    exists R1 M1,
      msteps DPSImg.psegsS (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) (mkst R1 (Z_to_bv 64 (arm6p_pc (is_mode s1))) M1 s6p_rom)
      /\ LMEM v w1 M1 /\ RETC v w1 M1 /\ LFIX v R1 /\ LVARS v w1 R1 /\ getr R1 9 = zw (-3)
      /\ agree_out [(cv_sp v - INF_FRAME, INF_FRAME); (cv_S v + 8, 4)] M M1
      /\ (forall x, M x <> None -> M1 x <> None).
  Proof.
    intros s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11.
    destruct (Z.eq_dec (is_mode s) TYPE) as [ET|NT];
      [exact (pro_run_T s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11 ET) | exact (pro_run_N s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11 NT)].
  Qed.

   
   
   

   
  Lemma iframe6p_slots : forall M, iframe6p v M ->
    cell DPSImg.psegsS M (cv_sp v - 224 + 216) 8 (bv_unsigned (getr (cv_R0 v) 1))
    /\ cell DPSImg.psegsS M (cv_sp v - 224 + 208) 8 (bv_unsigned (getr (cv_R0 v) 8))
    /\ cell DPSImg.psegsS M (cv_sp v - 224 + 200) 8 (bv_unsigned (getr (cv_R0 v) 9))
    /\ cell DPSImg.psegsS M (cv_sp v - 224 + 192) 8 (bv_unsigned (getr (cv_R0 v) 18))
    /\ cell DPSImg.psegsS M (cv_sp v - 224 + 184) 8 (bv_unsigned (getr (cv_R0 v) 19))
    /\ cell DPSImg.psegsS M (cv_sp v - 224 + 176) 8 (bv_unsigned (getr (cv_R0 v) 20))
    /\ cell DPSImg.psegsS M (cv_sp v - 224 + 168) 8 (bv_unsigned (getr (cv_R0 v) 21))
    /\ cell DPSImg.psegsS M (cv_sp v - 224 + 160) 8 (bv_unsigned (getr (cv_R0 v) 22))
    /\ cell DPSImg.psegsS M (cv_sp v - 224 + 152) 8 (bv_unsigned (getr (cv_R0 v) 23))
    /\ cell DPSImg.psegsS M (cv_sp v - 224 + 144) 8 (bv_unsigned (getr (cv_R0 v) 24))
    /\ cell DPSImg.psegsS M (cv_sp v - 224 + 136) 8 (bv_unsigned (getr (cv_R0 v) 25))
    /\ cell DPSImg.psegsS M (cv_sp v - 224 + 128) 8 (bv_unsigned (getr (cv_R0 v) 26))
    /\ cell DPSImg.psegsS M (cv_sp v - 224 + 120) 8 (bv_unsigned (getr (cv_R0 v) 27)).
  Proof.
    intros M HF. unfold iframe6p, INF_FRAME in HF. destruct HF as [Fsv _].
    repeat match goal with |- _ /\ _ => split end;
      lazymatch goal with |- cell _ _ (_ + ?o) 8 (bv_unsigned (getr _ ?r)) =>
        let X := fresh in let k := eval vm_compute in (bv_unsigned r) in
        pose proof (Fsv k o) as X;
        replace (Z_to_bv 5 k : reg) with r in X by (apply bv_eq; reflexivity);
        apply X; cbn; tauto
      end.
  Qed.

   
  Definition epi_rds : list (option expr) :=
    [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat);
     RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat)].
  Lemma epi_run : forall R M (rc : Z),
    iframe6p v M -> getr R 2 = zw (cv_sp v - INF_FRAME) -> getr R 21 = zw rc ->
    exists R',
      msteps DPSImg.psegsS (mkst R (Z_to_bv 64 pc6p_ret) M s6p_rom) (mkst R' (getr (cv_R0 v) 1) M s6p_rom)
      /\ getr R' 10 = zw rc /\ getr R' 2 = zw (cv_sp v)
      /\ (forall r : reg, In r [1; 9; 18; 19; 20; 21; 22; 23; 24; 25; 8; 27; 26]%bv -> getr R' r = getr (cv_R0 v) r)
      /\ getr R' 3 = getr R 3 /\ getr R' 4 = getr R 4.
  Proof.
    intros R M rc HF G2 G20. open_ictx C. unfold INF_FRAME in G2.
    pose proof (iframe6p_slots M HF) as (F232 & F224 & F216 & F208 & F200 & F192 & F184 & F176 & F168 & F160 & F152 & F144 & F136).
    pose proof (fun r : reg => u64_range (getr (cv_R0 v) r)) as Hrr.
    pose proof (Hrr 1%bv) as B1. pose proof (Hrr 8%bv) as B8. pose proof (Hrr 9%bv) as B9. pose proof (Hrr 18%bv) as B18.
    pose proof (Hrr 19%bv) as B19. pose proof (Hrr 20%bv) as B20. pose proof (Hrr 21%bv) as B21. pose proof (Hrr 22%bv) as B22.
    pose proof (Hrr 23%bv) as B23. pose proof (Hrr 24%bv) as B24. pose proof (Hrr 25%bv) as B25. pose proof (Hrr 26%bv) as B26.
    pose proof (Hrr 27%bv) as B27.
    assert (G20' : getr R 21 = zw (rc mod 2 ^ 64)) by (rewrite zw_mod; exact G20).
    symex DPSImg.psegsS (CFG [] [] [EVar 33%nat] [] []) 20%nat (@nil bool) epi_rds
      [(2, EVar 32%nat); (21, EVar 46%nat)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 64); (34%nat, 2 ^ 64); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64);
       (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64)]
      NoRegions
      [cv_sp v - 224; bv_unsigned (getr (cv_R0 v) 1); bv_unsigned (getr (cv_R0 v) 8); bv_unsigned (getr (cv_R0 v) 9);
       bv_unsigned (getr (cv_R0 v) 18); bv_unsigned (getr (cv_R0 v) 19); bv_unsigned (getr (cv_R0 v) 20); bv_unsigned (getr (cv_R0 v) 21);
       bv_unsigned (getr (cv_R0 v) 22); bv_unsigned (getr (cv_R0 v) 23); bv_unsigned (getr (cv_R0 v) 24); bv_unsigned (getr (cv_R0 v) 25);
       bv_unsigned (getr (cv_R0 v) 26); bv_unsigned (getr (cv_R0 v) 27); rc mod 2 ^ 64]
      NoVals F0 F0'
      (mkst R (Z_to_bv 64 pc6p_ret) M s6p_rom) R' HR' Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTE" G end.
    exists R'. split; [by_run Hms|].
    split; [symex_reg HR' (10%bv : reg) as Q10; rewrite Q10; first [apply zw_mod | reflexivity]|].
    split; [symex_reg HR' (2%bv : reg) as Q2; rewrite Q2; f_equal; lia|].
    split.
    { intros r Hr. cbn in Hr.
      repeat (destruct Hr as [<-|Hr]; [lazymatch goal with |- getr _ ?n = _ => symex_reg HR' n as Q; rewrite Q; first [reflexivity | apply zw_u] end|]).
      destruct Hr. }
    split; [rewrite (Hfr (3%bv : reg) eq_refl); reflexivity | rewrite (Hfr (4%bv : reg) eq_refl); reflexivity].
  Qed.
End Call.
End FXG.
End Infl6A.
