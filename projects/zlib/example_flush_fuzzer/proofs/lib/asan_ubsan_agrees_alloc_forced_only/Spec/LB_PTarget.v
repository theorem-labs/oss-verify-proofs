(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/Spec/LB_PTarget.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 for the binaries of zlib/example_flush_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Decode.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe Stdio ZApi ZHarness ZTarget ZApiC ZApiF ZHarnessF ZInstF ZApiOkF ZTargetF Target Driver LB_Logic.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_LB_PTarget () := "C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec7ZApiOkF9zfo_sizesI47Corelib5Lists7ListDef6Forall00I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec5ZApiF9zf_dstateC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec5ZApiF7zf_dwinC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec5ZApiF8zf_dprevC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec5ZApiF8zf_dheadC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec5ZApiF8zf_dpendC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec5ZApiF8zf_isizeC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec5ZApiF8zf_wsizeK47Corelib4Init9Datatypes4list01I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4list00C47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic4True00I47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indC47Corelib4Init5Logic7f_equalC47Corelib4Init5Logic8eq_ind_rK47Corelib4Init5Logic3and01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega;ZifyClasses7rew_iffI47Corelib4Init5Peano2le00C47Corelib4Init3Nat3addC47Corelib4Init9Datatypes6lengthI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec:LB_PTarget7nonnegXC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec:LB_PTarget5szsumC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec:LB_PTarget2UFC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec:LB_PTarget6SUMMAXC56Stdlib6ZArith6BinInt1Z6of_natK47Corelib7Numbers7BinNums8positive01C46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses5mkrelI47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC47Corelib4Init5Logic8iff_reflC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z3mulC47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec6Prelim7zlengthC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec5ZApiF6ZF_MINC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec5ZApiF6ZF_MAXC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec8LB_Logic6mspecLC:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec:LB_PTarget7TargetL5lownLC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec5Monad1MC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec7ZTarget3retC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec7ZTarget4bindI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec7ZTarget:lib_mallocC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec9ZHarnessF5CLENFC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec8ZTargetF;test_flushMC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec8ZHarness5norm8C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec8ZTargetF:test_syncMC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec7ZTarget8lib_freeK47Corelib4Init9Datatypes6option01I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00C:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec:LB_PTarget7TargetL>mspecL_ret_opsC:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec:LB_PTarget7TargetL<lownL_weakenC46Stdlib9micromega;ZifyClasses;rew_iff_revK46Stdlib9micromega6VarMap1t03K47Corelib4Init9Datatypes4bool02C46Stdlib4Bool4Bool=orb_false_iffC56Stdlib6ZArith6BinInt1Z6ltb_geC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec7ZApiOkF9zfo_boundC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec5ZApiF8zf_boundC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec7ZApiOkF7ZBF_MAXK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec6Driver9MAX_INPUTC47Corelib4Init3Nat3subC56Stdlib6ZArith6BinInt1Z3subK47Corelib5Lists7ListDef6Forall01C47Corelib4Init9Datatypes3sndC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega=RingMicromega3Op201C;9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec:LB_PTarget7TargetL4Call3inbC:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec:LB_PTarget7TargetL?mspecL_bind_opsC47Corelib4Init9Datatypes3appC:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec:LB_PTarget7TargetL4optzC;9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec:LB_PTarget7TargetL4Call9malloc_inK47Corelib4Init9Datatypes4prod01K47Corelib5Lists7ListDef6Forall02C;9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec:LB_PTarget7TargetL4Call<test_flush_LC;9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec:LB_PTarget7TargetL4Call;test_sync_LC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec8LB_Logic:mspecL_preC:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec:LB_PTarget7TargetL6free_LC:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec:LB_PTarget7TargetL:lownL_permK46Stdlib7Sorting;Permutation;Permutation03C:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec:LB_PTarget7TargetL:free_opt_LC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec8ZTargetF9fuzz_oneF".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition szsum {ptr : Type} (X : list (ptr * Z)) : Z := fold_right (fun xb a => snd xb + a) 0 X.
Definition nonnegX {ptr : Type} (X : list (ptr * Z)) : Prop := Forall (fun xb => 0 <= snd xb) X.

Lemma szsum_app {ptr : Type} (X Y : list (ptr * Z)) : szsum (X ++ Y) = szsum X + szsum Y.
Proof. unfold szsum. induction X as [|a X IH]; cbn [app fold_right]; [lia| rewrite IH; lia]. Qed.
Lemma nonnegX_app {ptr : Type} (X Y : list (ptr * Z)) : nonnegX X -> nonnegX Y -> nonnegX (X ++ Y).
Proof. intros HX HY. unfold nonnegX in *. apply Forall_app. split; assumption. Qed.

(* One harness call allocates at most: compr (100 + 2 * compressBound), uncompr (the input size), and seven
   zlib blocks of at most 65536. *)
Definition UF : Z := (100 + 2 * (2 * ZF_MAX)) + ZF_MAX + 7 * 65536.

Definition SUMMAX : Z := 2 * (MAX_INPUT + 1) + 4 * UF.

Section TargetL.
Context {St ptr : Type}.
Variable B : Z.
Variable za : zapiF.
Hypothesis ZOK : zapiF_ok za.
Variable raw_malloc : Z -> Monad.M St (option ptr).
Variable raw_free : ptr -> Monad.M St unit.
Variable get_so : St -> stdout_st.
Variable set_so : stdout_st -> St -> St.
Variable own : list (ptr * Z) -> assn St.
Variable mal_ok : list (ptr * Z) -> Z -> Prop.

Hypothesis Hdm : forall X n, 0 <= n ->
  mspecL B (fun s mo => own X s mo /\ mal_ok X n) (raw_malloc n)
         (fun r s mo => match r with Some p => own ((p, n) :: X) s mo /\ n < 2^63 | None => own X s mo end).
Hypothesis Hdf : forall X p n, mspecL B (own ((p, n) :: X)) (raw_free p) (fun _ => own X).
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.
Hypothesis Herr : forall X ps, mspecL B (own X) (stderr_fprintf (St:=St) ps) (fun _ => own X).
Hypothesis Hfw : forall X bs, mspecL B (own X) (stderr_fwrite (St:=St) bs) (fun _ => own X).
Hypothesis Hout : forall X ps, mspecL B (own X) (stdout_vprintf get_so set_so ps) (fun _ => own X).

Hypothesis OK_tgt : forall X n, (length X <= 31)%nat -> nonnegX X -> szsum X <= SUMMAX -> 0 <= n <= MAX_INPUT + 1 -> mal_ok X n.

Let ops : target_ops (Monad.M St) ptr := Target.ops raw_malloc raw_free get_so set_so.
Ltac red_ops := cbn [ret bind unreachable lib_malloc lib_free out_stderr out_stdout msg_store out_stderr_fw ops Target.ops lib_free_opt].
Ltac difL := match goal with |- mspecL _ _ (if ?b then _ else _) _ => destruct b end; cbv beta iota.

(* [Y]: blocks left allocated by earlier CHECK_ERR returns: at most [c] of them, [w] bytes in all. *)
Definition lownL (c : nat) (w : Z) (X : list (ptr * Z)) : assn St :=
  fun s mo => exists Y, own (Y ++ X) s mo /\ (length Y <= c)%nat /\ szsum Y <= w /\ nonnegX Y.

Definition fits (c : nat) (w : Z) (X : list (ptr * Z)) : Prop :=
  (length X + c <= 31)%nat /\ nonnegX X /\ szsum X + w <= SUMMAX.

Definition optz (r : option ptr) (n : Z) : list (ptr * Z) := match r with Some p => [(p, n)] | None => [] end.

Lemma optz_facts : forall r n, 0 <= n -> (length (optz r n) <= 1)%nat /\ nonnegX (optz r n) /\ szsum (optz r n) <= n.
Proof.
  intros [p|] n Hn; cbn [optz length szsum fold_right snd].
  - split; [lia|]. split; [repeat constructor; cbn [snd]; lia| lia].
  - split; [lia|]. split; [constructor| lia].
Qed.

Lemma lownL_perm : forall c w X X' s mo, Permutation X X' -> lownL c w X s mo -> lownL c w X' s mo.
Proof. intros c w X X' s mo HP (Y & H & R). exists Y. split; [|exact R]. eapply Hperm; [|exact H]. apply Permutation_app_head. exact HP. Qed.

Lemma lownL_weaken : forall c w c' w' X s mo, (c <= c')%nat -> w <= w' -> lownL c w X s mo -> lownL c' w' X s mo.
Proof.
  intros c w c' w' X s mo Hc Hw (Y & H & R1 & R2 & R3). exists Y.
  split; [exact H|]. split; [lia|]. split; [lia| exact R3].
Qed.

(* a CHECK_ERR return: the blocks [L] stay allocated and are no longer tracked *)
Lemma lownL_leak_list : forall L c w X s mo, nonnegX L ->
  lownL c w (L ++ X) s mo -> lownL (c + length L) (w + szsum L) X s mo.
Proof.
  intros L c w X s mo HL (Y & H & R1 & R2 & R3). exists (Y ++ L).
  split; [rewrite <- app_assoc; exact H|]. split; [rewrite length_app; lia|].
  split; [rewrite szsum_app; lia| apply nonnegX_app; assumption].
Qed.

Lemma lownL_frame {A} (m : Monad.M St A) : (forall X, mspecL B (own X) m (fun _ => own X)) ->
  forall c w X, mspecL B (lownL c w X) m (fun _ => lownL c w X).
Proof.
  intros H c w X. unfold lownL. apply mspecL_exI. intros Y. apply mspecL_pure. intros R.
  eapply mspecL_post; [apply H|]. intros a s mo Ho. exists Y. split; [exact Ho| exact R].
Qed.

Lemma malloc_L : forall c w X n, fits c w X -> 0 <= n <= MAX_INPUT + 1 ->
  mspecL B (lownL c w X) (lib_malloc ops n) (fun r => lownL c w (optz r n ++ X)).
Proof.
  intros c w X n (F1 & F2 & F3) Hn. red_ops. unfold lownL. apply mspecL_exI. intros Y. apply mspecL_pure. intros (R1 & R2 & R3).
  eapply mspecL_conseq; [apply (Hdm (Y ++ X) n); lia| |].
  - intros s mo H. split; [exact H|]. apply OK_tgt; [rewrite length_app; lia| apply nonnegX_app; assumption| rewrite szsum_app; lia| exact Hn].
  - intros [p|] s mo H; cbn [optz app].
    + exists Y. split; [|auto]. eapply Hperm; [|exact (proj1 H)]. apply Permutation_middle.
    + exists Y. auto.
Qed.

Lemma free_L : forall c w X p n, mspecL B (lownL c w ((p, n) :: X)) (lib_free ops (Some p)) (fun _ => lownL c w X).
Proof.
  intros c w X p n. red_ops. unfold lownL. apply mspecL_exI. intros Y. apply mspecL_pure. intros R.
  eapply mspecL_conseq; [apply (Hdf (Y ++ X) p n)| |].
  - intros s mo H. eapply Hperm; [|exact H]. apply Permutation_sym, Permutation_middle.
  - intros a s mo H. exists Y. auto.
Qed.

Lemma free_opt_L : forall c w X r n, mspecL B (lownL c w (optz r n ++ X)) (lib_free ops r) (fun _ => lownL c w X).
Proof. intros c w X [p|] n; cbn [optz app]; [apply free_L|]. red_ops. apply mspecL_ret. auto. Qed.

Lemma mspecL_ret_ops {A} (a : A) (P : assn St) (Q : A -> assn St) :
  (forall s mo, P s mo -> Q a s mo) -> mspecL B P (ret ops a) Q.
Proof. intros H. red_ops. apply mspecL_ret. exact H. Qed.
Lemma mspecL_bind_ops {A C} (m : Monad.M St A) (f : A -> Monad.M St C) P Q1 Q :
  mspecL B P m Q1 -> (forall a, mspecL B (Q1 a) (f a) Q) -> mspecL B P (bind ops m f) Q.
Proof. intros H1 H2. red_ops. eapply mspecL_bind; eauto. Qed.

(* the harness's stderr lines *)
Lemma err_L : forall c w X bs, mspecL B (lownL c w X) (out_stderr ops bs) (fun _ => lownL c w X).
Proof. intros c w X bs. red_ops. apply (lownL_frame _ (fun X' => Herr X' _)). Qed.
Lemma fw_L : forall c w X bs, mspecL B (lownL c w X) (out_stderr_fw ops bs) (fun _ => lownL c w X).
Proof. intros c w X bs. red_ops. apply (lownL_frame _ (fun X' => Hfw X' _)). Qed.

Lemma zsizesL : 0 < zf_dstate za <= 65536 /\ 0 < zf_dwin za <= 65536 /\ 0 < zf_dprev za <= 65536 /\ 0 < zf_dhead za <= 65536
                /\ 0 < zf_dpend za <= 65536 /\ 0 < zf_isize za <= 65536 /\ 0 < zf_wsize za <= 65536.
Proof.
  ltac2:(KReplay.run1 (kr_t_LB_PTarget ()) [] "p%1p%2p'2g0000p,2zap,3ZOKO2g001\S10g002=S11Q11g002[S12g0036S13g003RS14f0O2S15g0040S16f0g004Lg004jS17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17g005OS18O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S19O2S1:O2i201npB0120S1;g0064S1<Q11g006TS1=p,2zaO1Q1<Q11g008>S1>p,2zaO1Q1<Q11g009fS1?p,2zaO1Q1<Q11g00;OS1@p,2zaO1Q1<Q11g00=8S1Ap,2zaO1Q1<Q11g00>aS1Bp,2zaO1Q1<Q11g00@JS1Cp,2zaO1g00B3S1DQ11O1O3S1EO3S1FO3S1GO3S1HO3S1IO3S1JO3S1KO3Q10Q11Q1;g00BSS1Lg00BmS1MQ11O1f1Q1KO3Q12Q12Q13Q14Q1=p,2zaO1O2S1NQ16Q1=p,2zaO1Q19O2S1OO2S1PQ12Q12Q13Q14Q1>p,2zaO1O2S1QQ16Q1>p,2zaO1Q19O2S1RO2S1SQ12Q12Q13Q14Q1?p,2zaO1O2S1TQ16Q1?p,2zaO1Q19O2S1UO2S1VQ12Q12Q13Q14Q1@p,2zaO1O2S1WQ16Q1@p,2zaO1Q19O2S1XO2S1YQ12Q12Q13Q14Q1Ap,2zaO1O2S1ZQ16Q1Ap,2zaO1Q19O2S1[O2S1\Q12Q12Q13Q14Q1Bp,2zaO1O2S1]Q16Q1Bp,2zaO1Q19O2S1^O2S1_Q12Q13Q14Q1Cp,2zaO1O2S1`Q16Q1Cp,2zaO1Q19O2S1aO2S1bO2S1cO2S1dO2S1eO2S1fO2S1gO2S1hpB1000f0Q1LQ1MQ11O1Q1DQ11O1Q1KO3S1iQ1ig00CMS1jQ1MQ11O1Q1DQ11O1Q1MQ11O1Q1MQ11p-0f0g00Cig00DES1ki211ln10112100020020000000i221epB0122S1lg00DbS1mQ1Kf0O6Q1kg00E>Q1hf0O2S1ni232H1pB2123i242H0pB0124f0O1pB0124Q11Q1MQ11O1Q12Q13Q14f1O2S1oQ16f1Q19O2S1pO2S1qQ10Q11Q1;f1O3S1rQ1LQ1MQ11O1Q1<Q11f3f2O3S1sQ1KO3Q1LQ1MQ11O1Q1<Q11f4f3O3S1tQ1KO3g00E]S1uQ1MQ11O1Q1MQ11O1Q1MQ11O1Q1MQ11Q1MQ11O1f0f5f0i251zn10112100020020125121pB0122S1vQ1<Q11f5f4O3S1wQ1Kf0O6Q1LQ1MQ11O1f4Q1JO3Q1uQ1MQ11O1Q11Q1MQ11O1Q1MQ11Q11f0f7f1n10112100020020125121pB0122S1xQ1<Q11f6f5O3S1yQ1Kf1O6Q1LQ11f6Q1=p,2zaO1O3Q1LQ11f7Q1=p,2zaO1O3f0Q1LQ11f8Q1=p,2zaO1O3g00F:S1zQ11Q1=p,2zaO1Q11Q1LQ1MQ11O1f9Q1JO3S1{Q1qQ10Q11Q1;f;O3Q1hi262HbpB1126S1|i272HapB1127pB1000pB0125Q1LQ1MQ11O1f8Q1JO3f0Q1{Q1zQ1MQ11O1Q1JQ1MQ11O1Q1PQ1rQ1hpB1126S1}pB1127pB0121Q1PQ10Q11Q1;Q1JO3Q10Q11Q1;Q1LQ1MQ11O1f1Q1JO3Q1hpB1000f0Q1LQ1MQ11O1Q1DQ11O1Q1JO3S1~Q1~Q1jQ1MQ11O1Q1DQ11O1Q1lQ1mQ1Jf0O6Q1kQ1npB2123pB0124f0O1pB0124Q11Q1MQ11O1Q1qQ1rQ1LQ1MQ11O1Q1sQ1JO3Q1LQ1MQ11O1Q1tQ1JO3Q1uQ1MQ11O1Q1MQ11O1Q1vQ1wQ1Jf0O6Q1LQ1MQ11O1f4Q1IO3Q1uQ1MQ11O1Q11Q1xQ1yQ1Jf1O6Q1LQ11f6Q1>p,2zaO1O3Q1LQ11f7Q1>p,2zaO1O3f0Q1LQ11f8Q1>p,2zaO1O3Q1zQ11Q1>p,2zaO1Q11Q1LQ1MQ11O1f9Q1IO3S20Q1qQ1|i283Ha0pB1128pB1000pB0125Q1LQ1MQ11O1f8Q1IO3f0Q20Q1zQ1MQ11O1Q1IQ1MQ11O1Q1SQ1}pB1128pB0121Q1SQ10Q11Q1;Q1IO3Q10Q11Q1;Q1LQ1MQ11O1f1Q1IO3Q1hpB1000f0Q1LQ1MQ11O1Q1DQ11O1Q1IO3S21Q21Q1jQ1MQ11O1Q1DQ11O1Q1lQ1mQ1If0O6Q1kQ1npB2123pB0124f0O1pB0124Q11Q1MQ11O1Q1qQ1rQ1LQ1MQ11O1Q1sQ1IO3Q1LQ1MQ11O1Q1tQ1IO3Q1uQ1MQ11O1Q1MQ11O1Q1vQ1wQ1If0O6Q1LQ1MQ11O1f4Q1HO3Q1uQ1MQ11O1Q11Q1xQ1yQ1If1O6Q1LQ11f6Q1?p,2zaO1O3Q1LQ11f7Q1?p,2zaO1O3f0Q1LQ11f8Q1?p,2zaO1O3Q1zQ11Q1?p,2zaO1Q11Q1LQ1MQ11O1f9Q1HO3S22Q1qQ1|i293Ha1pB1129pB1000pB0125Q1LQ1MQ11O1f8Q1HO3f0Q22Q1zQ1MQ11O1Q1HQ1MQ11O1Q1VQ1}pB1129pB0121Q1VQ10Q11Q1;Q1HO3Q10Q11Q1;Q1LQ1MQ11O1f1Q1HO3Q1hpB1000f0Q1LQ1MQ11O1Q1DQ11O1Q1HO3S23Q23Q1jQ1MQ11O1Q1DQ11O1Q1lQ1mQ1Hf0O6Q1kQ1npB2123pB0124f0O1pB0124Q11Q1MQ11O1Q1qQ1rQ1LQ1MQ11O1Q1sQ1HO3Q1LQ1MQ11O1Q1tQ1HO3Q1uQ1MQ11O1Q1MQ11O1Q1vQ1wQ1Hf0O6Q1LQ1MQ11O1f4Q1GO3Q1uQ1MQ11O1Q11Q1xQ1yQ1Hf1O6Q1LQ11f6Q1@p,2zaO1O3Q1LQ11f7Q1@p,2zaO1O3f0Q1LQ11f8Q1@p,2zaO1O3Q1zQ11Q1@p,2zaO1Q11Q1LQ1MQ11O1f9Q1GO3S24Q1qQ1|i2:3Ha2pB112:pB1000pB0125Q1LQ1MQ11O1f8Q1GO3f0Q24Q1zQ1MQ11O1Q1GQ1MQ11O1Q1YQ1}pB112:pB0121Q1YQ10Q11Q1;Q1GO3Q10Q11Q1;Q1LQ1MQ11O1f1Q1GO3Q1hpB1000f0Q1LQ1MQ11O1Q1DQ11O1Q1GO3S25Q25Q1jQ1MQ11O1Q1DQ11O1Q1lQ1mQ1Gf0O6Q1kQ1npB2123pB0124f0O1pB0124Q11Q1MQ11O1Q1qQ1rQ1LQ1MQ11O1Q1sQ1GO3Q1LQ1MQ11O1Q1tQ1GO3Q1uQ1MQ11O1Q1MQ11O1Q1vQ1wQ1Gf0O6Q1LQ1MQ11O1f4Q1FO3Q1uQ1MQ11O1Q11Q1xQ1yQ1Gf1O6Q1LQ11f6Q1Ap,2zaO1O3Q1LQ11f7Q1Ap,2zaO1O3f0Q1LQ11f8Q1Ap,2zaO1O3Q1zQ11Q1Ap,2zaO1Q11Q1LQ1MQ11O1f9Q1FO3S26Q1qQ1|i2;3Ha3pB112;pB1000pB0125Q1LQ1MQ11O1f8Q1FO3f0Q26Q1zQ1MQ11O1Q1FQ1MQ11O1Q1\Q1}pB112;pB0121Q1\Q10Q11Q1;Q1FO3Q10Q11Q1;Q1LQ1MQ11O1f1Q1FO3Q1hpB1000f0Q1LQ1MQ11O1Q1DQ11O1Q1FO3S27Q27Q1jQ1MQ11O1Q1DQ11O1Q1lQ1mQ1Ff0O6Q1kQ1npB2123pB0124f0O1pB0124Q11Q1MQ11O1Q1qQ1rQ1LQ1MQ11O1Q1sQ1FO3Q1LQ1MQ11O1Q1tQ1FO3Q1uQ1MQ11O1Q1MQ11O1Q1vQ1wQ1Ff0O6Q1LQ1MQ11O1f4Q1EO3Q1uQ1MQ11O1Q11Q1xQ1yQ1Ff1O6Q1LQ11f6Q1Bp,2zaO1O3Q1LQ11f7Q1Bp,2zaO1O3f0Q1LQ11f8Q1Bp,2zaO1O3Q1zQ11Q1Bp,2zaO1Q11Q1LQ1MQ11O1f9Q1EO3S28Q1qQ1|i2<3Ha4pB112<pB1000pB0125Q1LQ1MQ11O1f8Q1EO3f0Q28Q1zQ1MQ11O1Q1EQ1MQ11O1Q1_Q1}pB112<pB0121Q1_Q10Q11Q1;Q1EO3Q10Q11Q1;Q1LQ1MQ11O1f1Q1EO3Q1hpB1000f0Q1LQ1MQ11O1Q1DQ11O1Q1EO3S29Q29Q1jQ1MQ11O1Q1DQ11O1Q1lQ1mQ1Ef0O6Q1kQ1npB2123pB0124f0O1pB0124Q11Q1MQ11O1Q1qQ1rQ1LQ1MQ11O1Q1sQ1EO3Q1LQ1MQ11O1Q1tQ1EO3Q1uQ1MQ11O1Q1MQ11O1Q1vQ1wQ1Ef0O6Q1LQ1MQ11O1f4Q1DQ11O1O3Q1uQ1MQ11O1Q11Q1xQ1yQ1Ef1O6Q1LQ11f6Q1Cp,2zaO1O3Q1LQ11f7Q1Cp,2zaO1O3f0Q1LQ11f8Q1Cp,2zaO1O3Q1zQ11Q1Cp,2zaO1Q11Q1LQ1MQ11O1f9Q1DQ11O1O3S2:Q1qQ1|i2=3Ha5pB112=pB1000pB0125Q1LQ1MQ11O1f8Q1DQ11O1O3f0Q2:Q1zQ1MQ11O1Q1DQ11O1Q1MQ11O1Q1bQ1}pB112=pB0121Q1bQ10Q11Q1;Q1DQ11O1O3g00FXS2;Q1PQ1gQ2;Q1NQ1Op-0Q11Q1Dg00G3S2<O1Q1MQ2<O1g00G_Q11f1O2S2=g00H=S2>Q11O1g00H[S2?g00I?S2@Q11O1g00IjS2Ag00JIS2BQ2Bg00JiS2Cg00KIS2DQ2@Q11O1Q2AQ2BQ2BQ2Cg00KmS2EQ2@Q11O1Q2AQ2BQ2BQ2Cg00LQS2FQ11g00M<S2GQ11Q14O2g00M_g00NFQ11Q18O2S2HO4g00NiS2IO7S2Jg00OIQ2@Q11O1Q2AQ2BQ2BQ2Cf3O6S2KO7g00OmS2LQ2BO1Q2JO8g00POQ2@Q11O1Q2CO2S2Mg00Q1f0f2g00QcS2Ng00R=S2Og00R]S2PO2Q1LQ2Og00S=f0f2O2Q2PO3dg00SiQ11Q14f1O3O4S2Qi2>4__ffpB212>i2?8__varmappB212?i2@5__witpB212@i2A4__x1pB012Ai2B4__p1pB012BS2Rp-0Q11Q12Q15f1O2Q1opB1000pB112ApB112BS2Sf0Q1OQ1=p,2zaO1p+01_O3i2C7__arithpB212Cp-0Q11Q1DQ2<O1Q1MQ2<O1Q2=Q2>Q11O1Q2?Q2@Q11O1Q2AQ2BQ2BQ2CQ2DQ2@Q11O1Q2AQ2BQ2BQ2CQ2KQ2EQ2@Q11O1Q2AQ2BQ2BQ2CQ2FQ11Q2Hg00THQ2GQ11Q19O2O4Q2IO7S2TO7Q2LQ2BO1Q2TO8Q2MQ2QpB212>pB212?pB212@pB012ApB012BS2Up-0Q11Q12f1Q1:O2Q1ppB1000pB112ApB112BS2Vf0Q1NQ1=p,2zaO1p+01_O3pB212CO4Q2;Q1SQ1fQ2;Q1QQ1RQ2RQ2Sf0Q1RQ1>p,2zaO1p+01MO3pB212CQ2UQ2Vf0Q1QQ1>p,2zaO1p+01MO3pB212CO4Q2;Q1VQ1eQ2;Q1TQ1UQ2RQ2Sf0Q1UQ1?p,2zaO1fzO3pB212CQ2UQ2Vf0Q1TQ1?p,2zaO1fzO3pB212CO4Q2;Q1YQ1dQ2;Q1WQ1XQ2RQ2Sf0Q1XQ1@p,2zaO1fhO3pB212CQ2UQ2Vf0Q1WQ1@p,2zaO1fhO3pB212CO4Q2;Q1\Q1cQ2;Q1ZQ1[Q2RQ2Sf0Q1[Q1Ap,2zaO1fVO3pB212CQ2UQ2Vf0Q1ZQ1Ap,2zaO1fVO3pB212CO4Q2;Q1_Q1bQ2;Q1]Q1^Q2RQ2Sf0Q1^Q1Bp,2zaO1fDO3pB212CQ2UQ2Vf0Q1]Q1Bp,2zaO1fDO3pB212CO4Q2;Q1`Q1aQ2RQ2Sf0Q1aQ1Cp,2zaO1f2O3pB212CQ2UQ2Vf0Q1`Q1Cp,2zaO1f2O3pB212CO4O4O4O4O4O4O4pB0126pB012=f:f0O6i2D2H2pB212DpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB012=pB0121i2E1xpB012Ef3f2f1f0O4n20021210000102014112E121000000Q1MQ11O1Q1LQ1MQ11O1f0Q1EO3Q1hpB1000pB0121Q1EO1f0Q2NQ1MQ11O1Q1EO2O1pB2124pB0126pB012<f:f0O6pB212DpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB012<pB0121pB012Ef3f2f1f0O4n20021210000102014112E121000000Q1MQ11O1Q1LQ1MQ11O1f0Q1FO3Q1hpB1000pB0121Q1FO1f0Q2NQ1MQ11O1Q1FO2O1pB2124pB0126pB012;f:f0O6pB212DpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB012;pB0121pB012Ef3f2f1f0O4n20021210000102014112E121000000Q1MQ11O1Q1LQ1MQ11O1f0Q1GO3Q1hpB1000pB0121Q1GO1f0Q2NQ1MQ11O1Q1GO2O1pB2124pB0126pB012:f:f0O6pB212DpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB012:pB0121pB012Ef3f2f1f0O4n20021210000102014112E121000000Q1MQ11O1Q1LQ1MQ11O1f0Q1HO3Q1hpB1000pB0121Q1HO1f0Q2NQ1MQ11O1Q1HO2O1pB2124pB0126pB0129f:f0O6pB212DpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB0129pB0121pB012Ef3f2f1f0O4n20021210000102014112E121000000Q1MQ11O1Q1LQ1MQ11O1f0Q1IO3Q1hpB1000pB0121Q1IO1f0Q2NQ1MQ11O1Q1IO2O1pB2124pB0126pB0128f:f0O6pB212DpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB0128pB0121pB012Ef3f2f1f0O4n20021210000102014112E121000000Q1MQ11O1Q1LQ1MQ11O1f0Q1JO3Q1hpB1000pB0121Q1JO1f0Q2NQ1MQ11O1Q1JO2O1pB2124pB0126pB0127f:f0O6pB212DpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB0127pB0121pB012Ef3f2f1f0O4n20021210000102014112E121000000Q1MQ11O1Q1LQ1MQ11O1f0Q1KO3Q1hpB1000pB0121Q1KO1f0Q2NQ1MQ11O1Q1KO2O1pB2124i2F1HpB212Fo").
Qed.

Definition blk5z (b : ptr * ptr * ptr * ptr * ptr) : list (ptr * Z) :=
  let '(sp, wp, pp, hp, bp) := b in
  [(bp, zf_dpend za); (hp, zf_dhead za); (pp, zf_dprev za); (wp, zf_dwin za); (sp, zf_dstate za)].

Lemma blk5z_facts : forall b, length (blk5z b) = 5%nat /\ nonnegX (blk5z b) /\ szsum (blk5z b) <= 5 * 65536.
Proof.
  intros [[[[sp wp] pp] hp] bp]. destruct zsizesL as (H1 & H2 & H3 & H4 & H5 & _). unfold blk5z.
  split; [reflexivity|]. split; [repeat constructor; cbn [snd]; lia| cbn [szsum fold_right snd]; lia].
Qed.

(* One harness call.  [X]: the blocks owned outside it; [c0], [w0]: what earlier calls left behind. *)
Section Call.
Variable X : list (ptr * Z).
Variables (c0 : nat) (w0 : Z).

Hypothesis FX : (length X + c0 + 8 <= 31)%nat /\ nonnegX X /\ szsum X + w0 + UF <= SUMMAX.

(* inside the call: [L] is live and tracked, ([c] - [c0], [w] - [w0]) was left behind by this call so far;
   together at most [K] blocks and [V] bytes *)
Definition inb (c : nat) (w : Z) (L : list (ptr * Z)) (K : nat) (V : Z) : Prop :=
  (c0 <= c)%nat /\ w0 <= w /\ nonnegX L /\ (length L + (c - c0) <= K)%nat /\ szsum L + (w - w0) <= V.

Lemma inb_mono : forall c w L K V K' V', inb c w L K V -> (K <= K')%nat -> V <= V' -> inb c w L K' V'.
Proof. intros c w L K V K' V' (I1 & I2 & I3 & I4 & I5) HK HV. unfold inb. split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; lia. Qed.

Lemma inb_cons : forall c w L K V r n, inb c w L K V -> 0 <= n -> inb c w (optz r n ++ L) (S K) (V + n).
Proof.
  intros c w L K V r n (I1 & I2 & I3 & I4 & I5) Hn. unfold inb. rewrite length_app, szsum_app.
  destruct (optz_facts r n Hn) as (O1 & O2 & O3).
  split; [exact I1|]. split; [exact I2|]. split; [apply nonnegX_app; assumption|]. split; lia.
Qed.

Lemma fits_in : forall c w L K V, inb c w L K V -> (K <= 8)%nat -> V <= UF -> fits c w (L ++ X).
Proof.
  intros c w L K V (I1 & I2 & I3 & I4 & I5) HK HV. destruct FX as (F1 & F2 & F3). unfold fits. rewrite length_app, szsum_app.
  split; [lia|]. split; [apply nonnegX_app; assumption| lia].
Qed.

Lemma malloc_in : forall c w L n K V, inb c w L K V -> (K <= 8)%nat -> V <= UF -> 0 <= n <= MAX_INPUT + 1 ->
  mspecL B (lownL c w (L ++ X)) (lib_malloc ops n) (fun r => lownL c w ((optz r n ++ L) ++ X)).
Proof.
  intros c w L n K V IB HK HV Hn. eapply mspecL_post; [apply malloc_L; [eapply fits_in; eassumption| exact Hn]|].
  intros r s mo H. rewrite <- app_assoc. exact H.
Qed.

(* leave [Lk] behind and go on at larger counters *)
Lemma leak_ret : forall {A} (m : Monad.M St A) c w c' w' Lk Zl L,
  Zl = Lk ++ (L ++ X) -> nonnegX Lk -> (c + length Lk <= c')%nat -> w + szsum Lk <= w' ->
  mspecL B (lownL c' w' (L ++ X)) m (fun _ => lownL c' w' (L ++ X)) ->
  mspecL B (lownL c w Zl) m (fun _ => lownL c' w' (L ++ X)).
Proof.
  intros A m c w c' w' Lk Zl L -> HN HC HW H. eapply mspecL_pre; [exact H|]. intros s mo Ho.
  apply (lownL_leak_list Lk) in Ho; [|exact HN]. eapply lownL_weaken; [| |exact Ho]; lia.
Qed.

Lemma deflate_init_L : forall c w L V, inb c w L 3 V -> V + 5 * 65536 <= UF ->
  mspecL B (lownL c w (L ++ X)) (deflate_initF ops za)
         (fun r => match r with Some b => lownL c w ((blk5z b ++ L) ++ X) | None => lownL c w (L ++ X) end).
Proof.
  intros c w L V IB HV. destruct zsizesL as (H1 & H2 & H3 & H4 & H5 & _). unfold deflate_initF.
  assert (MX : 65536 <= MAX_INPUT + 1) by (unfold MAX_INPUT; lia).
  eapply mspecL_bind_ops; [apply (malloc_in c w L (zf_dstate za) 3 V IB); lia|].
  intros [sp|]; cbv beta iota; [|cbn [optz app]; apply mspecL_ret_ops; auto].
  pose proof (inb_cons c w L 3 V (Some sp) (zf_dstate za) IB ltac:(lia)) as I1.
  set (E1 := optz (Some sp) (zf_dstate za) ++ L) in *.
  eapply mspecL_bind_ops; [apply (malloc_in c w E1 (zf_dwin za) _ _ I1); lia|]. intros wr. cbv beta iota.
  pose proof (inb_cons c w E1 _ _ wr (zf_dwin za) I1 ltac:(lia)) as I2.
  set (E2 := optz wr (zf_dwin za) ++ E1) in *.
  eapply mspecL_bind_ops; [apply (malloc_in c w E2 (zf_dprev za) _ _ I2); lia|]. intros pr. cbv beta iota.
  pose proof (inb_cons c w E2 _ _ pr (zf_dprev za) I2 ltac:(lia)) as I3.
  set (E3 := optz pr (zf_dprev za) ++ E2) in *.
  eapply mspecL_bind_ops; [apply (malloc_in c w E3 (zf_dhead za) _ _ I3); lia|]. intros hr. cbv beta iota.
  pose proof (inb_cons c w E3 _ _ hr (zf_dhead za) I3 ltac:(lia)) as I4.
  set (E4 := optz hr (zf_dhead za) ++ E3) in *.
  eapply mspecL_bind_ops; [apply (malloc_in c w E4 (zf_dpend za) _ _ I4); lia|]. intros br. cbv beta iota.
  subst E4 E3 E2 E1. rewrite <- !app_assoc.
  assert (FAIL : mspecL B (lownL c w (optz br (zf_dpend za) ++ optz hr (zf_dhead za) ++ optz pr (zf_dprev za) ++ optz wr (zf_dwin za) ++ optz (Some sp) (zf_dstate za) ++ L ++ X))
                        (bind ops (lib_free ops br) (fun _ => bind ops (lib_free ops hr) (fun _ => bind ops (lib_free ops pr) (fun _ =>
                         bind ops (lib_free ops wr) (fun _ => bind ops (lib_free ops (Some sp)) (fun _ => ret ops None))))))
                        (fun r => match r with Some b => lownL c w ((blk5z b ++ L) ++ X) | None => lownL c w (L ++ X) end)).
  { eapply mspecL_bind_ops; [apply free_opt_L|]. intro.
    eapply mspecL_bind_ops; [apply free_opt_L|]. intro.
    eapply mspecL_bind_ops; [apply free_opt_L|]. intro.
    eapply mspecL_bind_ops; [apply free_opt_L|]. intro.
    eapply mspecL_bind_ops; [apply free_opt_L|]. intro. apply mspecL_ret_ops. auto. }
  destruct wr as [wp|]; [|exact FAIL]. destruct pr as [pp|]; [|exact FAIL]. destruct hr as [hp|]; [|exact FAIL].
  destruct br as [bp|]; [|exact FAIL].
  apply mspecL_ret_ops. intros s mo H. exact H.
Qed.

Lemma deflate_end_L : forall c w L b, mspecL B (lownL c w ((blk5z b ++ L) ++ X)) (deflate_endF ops b) (fun _ => lownL c w (L ++ X)).
Proof.
  intros c w L [[[[sp wp] pp] hp] bp]. unfold deflate_endF, blk5z. cbn [app].
  eapply mspecL_bind_ops; [apply free_L|]. intro. eapply mspecL_bind_ops; [apply free_L|]. intro.
  eapply mspecL_bind_ops; [apply free_L|]. intro. eapply mspecL_bind_ops; [apply free_L|]. intro. apply free_L.
Qed.

(* test_flush: a CHECK_ERR return after deflateInit leaves deflate's five blocks. *)
Lemma test_flush_L : forall c w L V d8 cl, inb c w L 3 V -> V + 5 * 65536 <= UF ->
  mspecL B (lownL c w (L ++ X)) (test_flushM ops za d8 cl) (fun _ => lownL (c + 5) (w + 5 * 65536) (L ++ X)).
Proof.
  intros c w L V d8 cl IB HV. unfold test_flushM.
  eapply mspecL_bind_ops; [apply (deflate_init_L c w L V IB HV)|].
  intros [blk|]; cbv beta iota zeta.
  2:{ eapply mspecL_bind_ops; [apply err_L|]. intro. apply mspecL_ret_ops. intros s mo H. eapply lownL_weaken; [| |exact H]; lia. }
  destruct (blk5z_facts blk) as (BL & BN & BS).
  assert (LK : forall (A : Type) (m : Monad.M St A),
             mspecL B (lownL (c + 5) (w + 5 * 65536) (L ++ X)) m (fun _ => lownL (c + 5) (w + 5 * 65536) (L ++ X)) ->
             mspecL B (lownL c w ((blk5z blk ++ L) ++ X)) m (fun _ => lownL (c + 5) (w + 5 * 65536) (L ++ X))).
  { intros A m H. apply (leak_ret m c w _ _ (blk5z blk) _ L); [rewrite <- app_assoc; reflexivity| exact BN| lia| lia| exact H]. }
  match goal with |- context [df_deflate ?a ?b ?c' ?d ?e ?f] =>
    destruct (df_deflate a b c' d e f) as [[[[ds1 ai1] ao1] bs1] rc1] end. cbv beta iota.
  difL.
  { apply LK. eapply mspecL_bind_ops; [apply err_L|]. intro. apply mspecL_ret_ops. auto. }
  match goal with |- context [df_deflate ?a ?b ?c' ?d ?e ?f] =>
    destruct (df_deflate a b c' d e f) as [[[[ds2 ai2] ao2] bs2] rc2] end. cbv beta iota.
  difL.
  { apply LK. eapply mspecL_bind_ops; [apply err_L|]. intro. apply mspecL_ret_ops. auto. }
  eapply mspecL_bind_ops; [apply deflate_end_L|]. intro. cbv beta iota.
  difL.
  - eapply mspecL_bind_ops; [apply err_L|]. intro. apply mspecL_ret_ops. intros s mo H. eapply lownL_weaken; [| |exact H]; lia.
  - apply mspecL_ret_ops. intros s mo H. eapply lownL_weaken; [| |exact H]; lia.
Qed.

(* test_sync: an early return leaves inflate's state and at most one window. *)
Lemma test_sync_L : forall c w L V comp clen ulen, inb c w L 7 V -> V + 2 * 65536 <= UF ->
  mspecL B (lownL c w (L ++ X)) (test_syncM ops za comp clen ulen) (fun _ => lownL (c + 2) (w + 2 * 65536) (L ++ X)).
Proof.
  intros c w L V comp clen ulen IB HV. destruct zsizesL as (_ & _ & _ & _ & _ & HI & HW). unfold test_syncM.
  assert (MX : 65536 <= MAX_INPUT + 1) by (unfold MAX_INPUT; lia).
  eapply mspecL_bind_ops; [apply (malloc_in c w L (zf_isize za) 7 V IB); lia|].
  intros [sp|]; cbv beta iota zeta.
  2:{ cbn [optz app]. eapply mspecL_post; [apply err_L|]. intros u s mo H. eapply lownL_weaken; [| |exact H]; lia. }
  pose proof (inb_cons c w L 7 V (Some sp) (zf_isize za) IB ltac:(lia)) as I1. cbn [optz app] in I1. cbn [optz app].
  set (ws := zf_wsize za) in *. set (isz := zf_isize za) in *.
  (* leaving the state and whatever window there is: at most two blocks *)
  assert (LKW : forall (r1 r2 : option ptr) (A : Type) (m : Monad.M St A), r1 = None \/ r2 = None ->
             mspecL B (lownL (c + 2) (w + 2 * 65536) (L ++ X)) m (fun _ => lownL (c + 2) (w + 2 * 65536) (L ++ X)) ->
             mspecL B (lownL c w ((optz r2 ws ++ optz r1 ws ++ (sp, isz) :: L) ++ X)) m (fun _ => lownL (c + 2) (w + 2 * 65536) (L ++ X))).
  { intros r1 r2 A m W12 H. destruct r1 as [p1|], r2 as [p2|]; cbn [optz app].
    - exfalso. destruct W12 as [W|W]; discriminate W.
    - apply (leak_ret m c w _ _ [(p1, ws); (sp, isz)] _ L eq_refl); [repeat constructor; cbn [snd]; lia| cbn [length]; lia| cbn [szsum fold_right snd]; lia| exact H].
    - apply (leak_ret m c w _ _ [(p2, ws); (sp, isz)] _ L eq_refl); [repeat constructor; cbn [snd]; lia| cbn [length]; lia| cbn [szsum fold_right snd]; lia| exact H].
    - apply (leak_ret m c w _ _ [(sp, isz)] _ L eq_refl); [repeat constructor; cbn [snd]; lia| cbn [length]; lia| cbn [szsum fold_right snd]; lia| exact H]. }
  (* the first inflate's window *)
  eapply mspecL_bind_ops with (Q1 := fun r1 => lownL c w ((optz r1 ws ++ (sp, isz) :: L) ++ X)).
  { difL.
    - apply (malloc_in c w ((sp, isz) :: L) ws 8 _ I1); lia.
    - apply mspecL_ret_ops. intros s mo H. exact H. }
  intros r1. cbv beta iota.
  match goal with |- context [if_inflate ?a ?b ?c' ?d ?e ?f ?g] =>
    destruct (if_inflate a b c' d e f g) as [[[[is1 ai1] ao1] bs1] rc1] end. cbv beta iota.
  difL.
  { apply (LKW r1 None _ _ (or_intror eq_refl)). apply err_L. }
  match goal with |- context [if_sync ?a ?b ?c' ?d] => destruct (if_sync a b c' d) as [[is2 ai2] rc2] end. cbv beta iota.
  difL.
  { apply (LKW r1 None _ _ (or_intror eq_refl)). apply err_L. }
  (* the second inflate's window: asked for only when the first call got none *)
  eapply mspecL_bind_ops with (Q1 := fun r2 s mo => lownL c w ((optz r2 ws ++ optz r1 ws ++ (sp, isz) :: L) ++ X) s mo /\ (r1 = None \/ r2 = None)).
  { match goal with |- mspecL _ _ (if ?b then _ else _) _ => destruct b eqn:W2 end; cbv beta iota.
    - apply andb_true_iff in W2. destruct W2 as [_ W2]. destruct r1 as [q|]; [cbv in W2; discriminate W2|]. cbn [optz app].
      eapply mspecL_post; [apply (malloc_in c w ((sp, isz) :: L) ws 8 _ I1); lia|].
      intros r s mo H. split; [exact H| left; reflexivity].
    - apply mspecL_ret_ops. intros s mo H. split; [exact H| right; reflexivity]. }
  intros r2. apply mspecL_pure. intros W12. cbv beta iota.
  match goal with |- context [if_inflate ?a ?b ?c' ?d ?e ?f ?g] =>
    destruct (if_inflate a b c' d e f g) as [[[[is3 ai3] ao3] bs3] rc3] end. cbv beta iota.
  difL.
  { apply (LKW r1 r2 _ _ W12). apply fw_L. }
  (* inflateEnd frees the window it finds and the state; a window it does not find stays *)
  assert (TAIL : forall ro, mspecL B (lownL c w ((optz ro ws ++ (sp, isz) :: L) ++ X))
            (bind ops (lib_free ops (Some sp)) (fun _ => if if_end za is3 =? Z_OK then ret ops tt
                                                         else out_stderr ops (msg_err NF_inflateEnd (if_end za is3))))
            (fun _ => lownL (c + 2) (w + 2 * 65536) (L ++ X))).
  { intros ro. destruct (optz_facts ro ws ltac:(lia)) as (O1 & O2 & O3).
    eapply mspecL_bind_ops; [eapply mspecL_pre; [apply (free_L c w (optz ro ws ++ L ++ X) sp isz)|]|].
    { intros s mo H. eapply lownL_perm; [|exact H]. rewrite <- app_assoc. cbn [app]. apply Permutation_sym, Permutation_middle. }
    intro. cbv beta iota.
    apply (leak_ret _ c w _ _ (optz ro ws) _ L eq_refl); [exact O2| lia| lia|].
    difL; [apply mspecL_ret_ops; auto| apply err_L]. }
  match goal with |- context [lib_free ops (if ?b then _ else _)] => destruct b end; cbv beta iota.
  - eapply mspecL_bind_ops; [rewrite <- app_assoc; apply free_opt_L|]. intro. exact (TAIL r1).
  - eapply mspecL_bind_ops; [eapply mspecL_pre; [apply (free_opt_L c w ((optz r2 ws ++ (sp, isz) :: L) ++ X) r1 ws)|]|].
    { intros s mo H. eapply lownL_perm; [|exact H]. rewrite <- !app_assoc. apply Permutation_app_swap_app. }
    intro. exact (TAIL r2).
Qed.

(* One harness call: at most 7 more blocks and [UF] more bytes are left behind. *)
Lemma fuzz_one_L : forall d,
  mspecL B (lownL c0 w0 X) (fuzz_oneF ops za d) (fun rc s mo => lownL (c0 + 7) (w0 + UF) X s mo /\ rc = 0).
Proof.
  ltac2:(KReplay.run1 (kr_t_LB_PTarget ()) [] "p%1p%2p%3p%4p%5p%6p%7p'2g00BmS10g002=S11O1g00Tog002[S12g00UVS13g00V0S14Q14g00VGS15g00VgS16p,3ptrQ11O2S17p,1XO2S18p,2c0O2S19g00WGS1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:g00WfS1;O1O1S1<O1S1=O1S1>O1S1?O1O1S1@O1S1AO2S1BQ1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1AO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1CO2S1DQ12g00XES1Ep,3ptrp,1XO2g0040S1Fg00Z2S1GQ1Gg00ZOS1Hp,3ptrp,1XO2p,2w0O2g00\:S1IO2g00]bO2O2S1JO2Q12Q1FQ1GQ1Gg00_NS1KQ18O1S1LQ1Kp,2c0O1O2S1Mg004LS1Ng004jS1OQ1OQ1Og005OS1PO1O1S1QO1S1RO1S1SO2S1TQ1Ng00_nS1UQ1UQ1UQ1UQ1PO1O1S1VO1O1O1S1WO2S1XQ1JO2S1Yg00`SQ1DQ1JQ1XQ1Jg00a<S1Zg00aaS1[Q11Q13Q1KQ1Fg00b@S1\Q1BQ1Tg00bbS1]Q1[Q1[Q1[Q11Q11Q11g00cHS1^Q1KQ1KQ1KQ1Gg00chS1_Q19Q1MQ1]Q1[Q1[Q1[Q11Q11Q11Q1^Q1KQ1KQ1KQ1GQ1_Q18Q1Lg00QcS1`Q11Q1LO2p,2c0Q1Kp,2c0O1Q1`Q11Q1Kp,2c0O1O2S1aOBQ1AQ1SQ1`Q11Q1SO2S1bOBQ1CQ1WQ1`Q11Q1WO2O<g00dKQ1JO1O6p,2FXO4S1cQ1Yg00diS1dp,2c0O1Q1Fg003RS1eQ1Kp,2c0O1O2S1fQ1dQ18O1S1gQ1FQ1eQ1LO2S1hg00B3S1ig00G3S1jO1Q10Q1jO1g00eNS1kQ11O1g00H=S1lQ11O1g00KmS1mg00I?S1nQ11O1g00IjS1og00JIS1pQ1pg00JiS1qg00LQS1rQ11g00M<S1sQ11Q1eO2S1tg00THS1ug00elS1vQ11Q1vQ11Q1vQ11Q1sQ11Q1NQ1OQ1OQ1UQ1OQ1OQ1UQ1PO1O1S1wO1O1O1O1O1S1xO2S1yg00fOS1zQ11Q1sQ11Q1NQ1OQ1PO1O1S1{O2S1|Q1zQ11Q1|Q1sQ11Q1NQ1OQ1OQ1OQ1OQ1OQ1OQ1OQ1OQ1OQ1OQ1OQ1OQ1OQ1OQ1OQ1OQ1OQ1RO1O1O1O1O1O1O1O1O1O1O1O1O1S1}O1O1O1O1S1~O1S20O2S21O3S22O3O3S23Q21O3Q1zQ11Q1sQ11Q1NQ1VO1S24O2S25Q1sQ11Q1NQ1}O1S26O2S27O3O3S28O4g00NiS29O7g00POQ1nQ11O1Q1qO2S2:g00Q1f0f2Q1`g00R=S2;g00R]S2<O2g00BSS2=Q2;g00S=f0f2O2Q2<O3dg00SiQ11Q1ef1O3O4S2>i204__ffpB2120i218__varmappB2121i225__witpB2122Q1FQ1eQ1GQ1GQ1GQ1xg00g2S2?Q1{Q2?Q1{Q20O2S2@O2O2S2AQ20O2Q2?Q24Q26O2S2BO2S2CO2f0i237__arithpB2123i245cstr0pB2124i254cstrpB2125i263FX0pB2126S2DQ1FQ1eQ1IO2S2EeQ2Eg00gOS2Fg00glS2Gg00hIS2HQ11f1O2S2Ig00j2S2JO2Q2Gg00kYS2KQ2IO2O2Q2;Q1`Q2;f0O2Q2=Q2;Q2FQ2GQ2HQ11f2O2S2LQ2JO2Q2GQ2KQ2LO2O2f0O3Q2;Q2=Q2;Q2FQ2GQ2HQ11f4O2S2MQ2JO2Q2GQ2KQ2MO2O2f0O3g00m@S2Np,2Stp,1BQ11g00njS2Op,2c0p,2w0p,1XO3S2PQ2;g010]S2Qp,2StQ11O2S2Rf1g012?Q2Qp,2StO1p,3ptrp,3opsQ11Q1eO5S2Sg013eS2TQ2Qp,2StO1p,3ptrp,3opsg015LS2Up,3ptrO1Q11g015nS2VQ2Qp,2StO1p,3ptrp,3opsg017[S2Wp,2zaQ2HQ11f5O2S2XO2O4Q2Up,3ptrO1Q2TQ2Qp,2StO1p,3ptrp,3opsQ2Up,3ptrO1Q11Q2VQ2Qp,2StO1p,3ptrp,3opsQ2HQ11f6O2S2YO4Q2Up,3ptrO1Q2Up,3ptrQ2Rf1Q2Up,3ptrQ2Rf1Q2TQ2Qp,2StO1p,3ptrp,3opsQ16Q11Q10Q11O1O2S2ZQ11g019ES2[Q2Qp,2StO1p,3ptrp,3opsp,2zag01;4S2\f9O1Q2Wp,2zaQ2HQ11f9O2S2]O2O6Q2ZQ16Q11Q10Q11O1Q2Rf0Q2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11g01<]S2^Q2Qp,2StO1p,3ptrp,3opsp,2zaf0f1Q2HQ11f<O2O7Q1pQ2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11g01>KS2_Q2Qp,2StO1p,3ptrp,3opsg01@6S2`p,3ptrf5O2O4S2aQ1pQ2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2aQ1pQ2SpB0000S2bO7pB0000S2cO7pB0000S2dO7i271ri284cleni294compn2001127000121128129pB0127O7Q2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2_Q2Qp,2StO1p,3ptrp,3opsf2O4S2eQ1pQ2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2eQ2bO7pB0000O7S2fi2:1ui2;2upn10112:00021112;00Q2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2_Q2Qp,2StO1p,3ptrp,3opsf1O4S2gQ1pQ2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2gQ2bO7pB0000S2hO7S2ii2<1ci2=2cpn10112<00021112=00pB012:O7pB012<O7n0100000020001Q11p,2Stg01@XS2jQ12Q2OQ14p,2c0Q1@O2S2kQ1Gp,2w0Q1IO2S2lp,1Xf1f0O5Q2=Q11f2Q1eO3O2i2>2mopB012>i2?1spB012?i2@2rcpB012@S2mO6i2A2ERpB112Af1Q2=Q2;Q2FQ2GQ2HQ11f3O2S2nQ2JO2Q2GQ2KQ2nO2O2S2oQ2<O3g01ANS2pQ11Q1eQ2PQ2mp,2StQ2jQ2Op,2c0p,2w0p,1Xf1f0O5S2qg00FXS2rQ2OQ2kQ2lp,1Xf2f1O5S2sQ2=Q11Q1eQ1eO3S2tg01CJS2up,2c0p,2w0Q2kQ2lp,1Xf2f1g01EDS2vQ13p,2c0Q2kO2Q1FQ1Kp,2c0O1Q1GQ1Kp,2c0O1Q24O2S2wO2Q1ZQ1[Q11Q13Q1KQ1FQ1\p,2c0Q1Kp,2c0O1Q1aQ2kQ2wQ1]Q1[Q1[Q1[Q11Q11Q11Q1^Q1KQ1KQ1KQ1GQ1_p,2c0Q1Kp,2c0O1Q1aQ1@Q24Q1`Q11Q24O2S2xOBS2yO<Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ11Q1iQ1jO1Q10Q1jO1g00G_S2zQ11f1O2S2{Q1lQ11O1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11g00NFS2|Q11Q1PO2S2}Q1uQ1vQ11Q2}Q25O3S2~O4Q29O7Q2:Q2>pB2120pB2121pB2122i2B4__x1pB012BQ11Q1Ff0Q1Gf0Q24O2S30O2pB112Bf0Q1Kp,2c0O1O1S31pB2123pB2124pB2125pB2126O4S32Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ11Q11Q1iQ1jO1Q10Q1jO1g01EoS33Q11Q2zQ11f2O2S34f1Q1kQ11O1O4S35Q1lQ11O1g00H[S36Q1nQ11O1Q1oQ1pQ1pQ1qQ1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q1tQ1uQ2|Q11Q1OQ1PO1O2S37O4Q29O7g00OmS38Q1pO1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q2}Q1uQ1vQ11Q2}Q37O3S39O4Q29O7O8Q2:Q2>pB2120pB2121pB2122pB012Bi2C4__x2pB012CS3:Q11Q11Q1FQ1ef1O2S3;Q1Ff1Q1Gf1f2O2O2pB1000pB112BpB112CS3<f0Q1Ip,2w0f:O3pB2123pB2124pB2125pB2126f0O:Q1`Q11Q1eO2S3=O4i2D1HpB012DpB012>pB012?O5pB012AQ2=Q2;Q2og01FMS3>O3Q2;Q2;Q12Q2=Q2;Q2Ff1f0O2Q3>O3Q12Q2=Q2;f2Q3>O3S3?Q2=Q2;f1Q3>O3S3@O2pB1000S3AQ12Q3@Q2=Q2;f0Q3>O3O2Q2=Q2;Q2Ff2f1O2Q3>O3S3BpB1000Q3BQ12Q2=Q2;f3Q3>O3Q3?O2pB1000g01Fmf1f0O2f1n2001000000120000000i2E2b2pB012Ei2F2b1pB012FQ2;Q2;Q3ApB112EpB112Ff0Q2GQ2XQ2JO2S3CQ2GQ2KQ2XO2S3Df1O3Q12Q2=Q2;Q3CQ3>O3Q2=Q2;Q3DQ3>O3O2Q12Q2=Q2;Q2GQ2YQ2JO2Q3>O3Q2=Q2;Q2GQ2KQ2YO2Q3>O3Q2Np,2Stp,1BQ11Q2PQ2TQ2Qp,2StO1p,3ptrp,3opsQ2Up,3ptrO1Q11Q2VQ2Qp,2StO1p,3ptrp,3opsQ2Wp,2zaQ2HQ11f7O2S3EO2O4Q2Up,3ptrO1Q2TQ2Qp,2StO1p,3ptrp,3opsQ2Up,3ptrO1Q11Q2VQ2Qp,2StO1p,3ptrp,3opsQ2HQ11f8O2S3FO4Q2Up,3ptrO1Q2Up,3ptrQ2Rf1Q2Up,3ptrQ2Rf1Q2TQ2Qp,2StO1p,3ptrp,3opsQ2ZQ11Q2[Q2Qp,2StO1p,3ptrp,3opsp,2zaQ2\f;O1Q2Wp,2zaQ2HQ11f;O2S3GO2O6Q2ZQ16Q11Q10Q11O1Q2Rf0Q2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2^Q2Qp,2StO1p,3ptrp,3opsp,2zaf0f1Q2HQ11f>O2S3HO7Q2dO7n2001127000121128129pB0127O7Q2fn10112:00021112;00Q2in10112<00021112=00pB012:O7pB012<O7Q2mO6f0Q2=Q2;Q2GQ3FQ2JO2Q3>O3Q2=Q2;Q2GQ2KQ2]O2Q3>O3Q11Q11Q12Q2=Q2;Q2Gf1f0O2Q3>O3Q1Ff1f2O2pB1000S3IQ1Ff0f1O2S3JQ2=Q2;Q2Gf2f1O2Q3>O3S3KpB1000Q3KQ1Ff2f3O2S3LpB1000g01GNf1f0O2f1n2001000000120000000i2G1ypB012Gi2H1xpB012HS3MQ11Q11Q3IpB112GpB112HS3Nf0Q3GQ2Jf2O3Q1FQ2JQ3GO2Q3MQ3Nf0Q2KQ2HQ11f=O2S3Of3O3Q1FQ3OQ2KO2g01Gnp,2zap,3ZOKQ3HQ1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ11Q11Q1iQ1jO1Q10Q1jO1Q35Q1lQ11O1Q36Q1nQ11O1Q1oQ1pQ1pQ1qQ1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q2}Q1uQ37O4Q29O7S3PQ38Q1pO1Q36Q1nQ11O1Q1oQ1pQ1pQ1qQ1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q1sQ11Q1NQ1QO1S3QO2S3RQ1uQ2}O4Q29O7S3SQ38Q1pO1g00KIS3TQ1nQ11O1Q1oQ1pQ1pQ1qQ1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q1sQ11Q1NQ1PO1O2S3UQ1uQ2}O4Q29O7Q3PO7O8O8Q2:Q2>pB2120pB2121pB2122pB012BpB012CQ11Q11Q3JQ1FQ3Qf1O2S3VQ12Q1FQ1NQ1PO1f2O2Q3LO2pB1000pB1000pB112BpB112Cf0Q2KQ2HQ11fBO2S3Wf4f6O4pB2123pB2124pB2125pB2126O4Q12g0036S3XQ3Hg01IZS3Yp,2zaQ3HO2S3ZO2Q1FQ3Zg01KCO2O2Q2Wp,2zaQ2HQ11f?O2O2Q11Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ11Q11g0064S3[Q1jg01LmS3\g01MYS3]Q11Q1;O2S3^g01NBS3_g01NnS3`Q11Q3^Q3`Q11Q3]Q11Q1>O2Q3]Q11Q1<O2S3aO3O3g01OWS3bO2O2Q3[Q1jQ3\Q3^Q3_Q3`Q11Q3^Q3]Q11Q1=O2S3cO3Q3bO2O2Q1iQ1jO1O3O3Q10Q1jO1Q33Q11Q1kQ11O1f1Q34O4Q1lQ11O1Q36Q1nQ11O1Q1oQ1pQ1pQ1qQ3TQ1nQ11O1Q1oQ1pQ1pQ1qQ1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q2|Q11Q1UQ1PO1O2S3dg00M_S3eQ2}O4Q29O7Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q2}Q1uQ22O4Q29O7O7Q38Q1pO1Q36Q1nQ11O1Q1oQ1pQ1pQ1qQ1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q3RQ1uQ3dO4Q29O7Q38Q1pO1Q3TQ1nQ11O1Q1oQ1pQ1pQ1qQ1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q1tQ1uQ1vQ11Q1yQ1zQ11Q1|Q2}O3O3S3fO4Q29O7Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q3fQ1uQ23O4Q29O7O7O8O8Q2:Q2>pB2120pB2121pB2122pB012BpB012CQ11Q11Q12Q3Xf1f0O2Q1Ff0Q2@O2O2Q1FQ3Qf2O2Q12Q1FQ1eQ1GQ1xQ2?Q1{f2O2S3gO2S3hO2Q1FQ3hQ2AO2O2pB1000pB1000pB112BpB112Cf0Q2HQ11fDO2S3iQ3Yp,2zaQ3iO2f5f8O4pB2123pB2124pB2125pB2126Q12Q1FQ1eQ1GQ1xQ2?Q1{Q3Yp,2zaQ2HQ11f@O2S3jO2O2O2S3kO2Q1FQ3kQ1GQ1xQ2?Q1{Q2?Q1{Q2KO2O2O2S3lO2O2eQ12Q1FQ1eQ2Wp,2zaQ3jO2S3mO2Q1FQ3mQ3lO2O2eQ12Q1FQ1ef0O2S3nQ1Ff0Q3lO2O2Q1`Q11Q2Wp,2zaQ2HQ11fAO2S3oO2S3pO2Q2=Q11f1Q3pO3S3qeQ3qQ1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ11Q11Q1iQ1jO1Q10Q1jO1Q35Q1lQ11O1Q36Q1nQ11O1Q1oQ1pQ1pQ1qQ3PQ38Q1pO1Q36Q1nQ11O1Q1oQ1pQ1pQ1qQ3SQ38Q1pO1Q3TQ1nQ11O1Q1oQ1pQ1pQ1qQ1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q1tQ1uQ2}O4Q29O7S3rQ3PO7O8O8Q2:Q2>pB2120pB2121pB2122pB012BpB012CQ11Q11Q3JQ3VQ12Q1FQ1ef2O2S3sQ3LO2pB1000pB1000pB112BpB112Cf0Q2KQ2HQ11fFO2S3tf8f:O4pB2123pB2124pB2125pB2126i2I6heq_clpB212IQ12Q1FQ1eQ3oO2Q1FQ3oQ2KO2O2S3ueQ3uQ1`Q11Q2Wp,2zaQ3WO2S3vO2Q2=Q11f2Q3vO3S3weQ3wQ1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ1iQ1jO1Q10Q1jO1Q1kQ11O1Q1lQ11O1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q23Q1uQ1vQ11Q1sQ11Q1NQ1OQ1OQ1OQ1OQ1OQ1OQ1~O1O1O1O1O1O1O1S3xO2Q3UO3O4Q29O7Q2:Q2>pB2120pB2121pB2122Q1FQ2AQ1GQ3xQ1NQ1PO1O2O2f0pB2123pB2124pB2125pB2126pB212IQ1FQ3lQ1Gg01PCS3yQ1NQ1PO1O2S3zO2S3{eQ3{Q2rQ13p,2c0p,2c0O2S3|Q12Q1Fp,2w0p,2w0O2S3}Q12Q1Ep,3ptrQ1iQ17O1S3~O2S40Q12Q13Q14Q15Q17Q3~O2g01QnS41p,2c0p,2c0O2S42O2Q1;O2S43Q1FQ1GQ1Hp,3ptrQ3~O2g01RES44p,2w0p,2w0O2S45O2Q1eO2S46O2S47O2S48O2Q1`Q11Q2Wp,2zaQ2HQ11fCO2O2S49O2Q2=Q11f3Q49O3S4:eS4;Q4:Q2vQ3|Q1FQ1Kp,2c0O1Q1Kp,2c0O1O2Q1ZQ1[Q11Q13Q1KQ1FQ1\p,2c0Q1Kp,2c0O1Q1ap,2c0Q1Kp,2c0O1Q1aO<Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ11Q1iQ1jO1Q10Q1jO1Q2{Q1lQ11O1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q2}Q1uQ2}O4Q29O7Q2:Q2>pB2120pB2121pB2122pB012BS4<Q11Q1Ff0f0O2pB112BS4=Q31pB2123pB2124pB2125pB2126O4S4>pB212IQ2rQ3}Q48Q4;Q4:Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ4<Q4=f0p,2w0O1pB2123pB2124pB2125pB2126S4?pB212IQ2rQ40Q47g01RbQ17Q17Q1FQ1eg01SCS4@p,3ptrQ11f0O3O2i2J2xbpB012JS4AO2S4BQ2rQ43Q46Q4;Q4:Q2vQ13Q14Q1;Q42O2S4CQ1;O2Q1FQ1GQ1eg01S`S4DQ1eQ44Q1Kp,2c0O1Q1Kp,2c0O1O2S4EO2S4FO2S4GQ1eO2Q1ZQ1[Q11Q13Q1KQ1FQ1\Q4CQ4GQ1]Q1[Q1[Q1[Q11Q11Q11Q1^Q1KQ1KQ1KQ1GQ1_Q1;Q1eQ3=Q42Q4FQ1]Q1[Q1[Q1[Q11Q11Q11g01T=S4HQ1KQ1KQ1KQ11Q11Q4DQ1eQ44f1f0O2O2i2K1mpB012Ki2L1npB012LS4Ig01T]S4Jp,2c0Q1Kp,2c0O1Q1ap,2c0Q1Kp,2c0O1Q1aOBS4KOBQ1;Q1eQ3=O<Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hg01UDS4LQ1eQ4EO2S4Mg01UfS4NQ12Q3XQ1eQ4EO2Q2=Q11Q4FQ4EO3O2Q12Q1FQ4EQ1eO2S4OQ2=Q11Q4FQ1eO3O2O2S4PQ4FQ11p-0p-0Q11Q11Q1iQ1jO1Q10Q1jO1Q33Q11Q1kQ11O1f1Q33Q11Q1kQ11O1f2Q33Q11Q34f2Q1kQ11O1O4O4O4S4QQ1lQ11O1Q36Q1nQ11O1Q1oQ1pQ1pQ1qg01V@S4RQ1nQ11O1Q1oQ1pQ1pQ1qQ3TQ1nQ11O1Q1oQ1pQ1pQ1qQ1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q1tQ3eg01VdS4SQ11Q2|Q11Q1UQ1UQ1OQ1PO1O1S4TO1O2S4UQ4UO3O4Q29O7g00OIS4VQ1nQ11O1Q1oQ1pQ1pQ1qf4O6S4WO7Q3TQ1nQ11O1Q1oQ1pQ1pQ1qQ4VQ1nQ11O1Q1oQ1pQ1pQ1qf5O6S4XQ1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q2}g01WGS4YQ1tO4Q29O7O7O7S4ZQ38Q1pO1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q1vQ11Q1tQ2}O3Q1uQ1tO4Q29O7O8Q2:Q2>pB2120pB2121pB2122pB012BpB012Ci2M4__p1pB012Mi2N4__p2pB012Np-0p-0Q11Q11Q4NQ12Q3XQ1eQ44f1f1O2S4[O2f2O2Q12f3Q2=Q11f0Q1eO3O2O2S4\Q1FQ1GQ1ef1O2Q1eO2pB1000pB112BpB112CpB112MpB112Nf0Q4OQ2=Q11f1Q4EO3Q1Kp,2c0O1f1f2O5S4]pB2123i2O2z3pB212Oi2P2H3pB212PpB2124pB2125pB2126O4pB212IQ43eQ4;Q4:Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ11Q1iQ1jO1Q10Q1jO1Q2{Q1lQ11O1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q1vQ11Q1tQ4SQ11Q2}Q2}O3O3Q1uQ1tO4Q29O7Q2:Q2>pB2120pB2121pB2122pB012BQ11Q1FQ1GQ1eQ44f0f0O2O2Q1eO2pB112Bf0p,2w0O1pB2123pB2124pB2125pB2126pB212IQ46eO4O4O4O4g01WnS4^p,2c0p,2w0Q3~Q1;Q1eO5S4_eQ4_g01YdS4`Q2Up,3ptrO1Q11Q2VQ2Qp,2StO1p,3ptrp,3opsf4O4Q2Up,3ptrO1Q2TQ2Qp,2StO1p,3ptrp,3opsQ2Up,3ptrO1Q11Q2VQ2Qp,2StO1p,3ptrp,3opsQ2HQ11fEO2S4aO4S4bQ2Up,3ptrO1Q2Up,3ptrQ2Rf1Q2Up,3ptrQ2Rf1Q2TQ2Qp,2StO1p,3ptrp,3opsQ2ZQ11Q2[Q2Qp,2StO1p,3ptrp,3opsp,2zaQ2\fHO1f8O6Q2ZQ16Q11Q10Q11O1Q2Rf0Q2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2^Q2Qp,2StO1p,3ptrp,3opsp,2zaf0f1Q2HQ11fKO2S4cO7Q2dO7n2001127000121128129pB0127O7Q2fn10112:00021112;00Q2in10112<00021112=00pB012:O7pB012<Q2PQ2Up,3ptrO1Q2Op,2c0p,2w0g01[aS4dQ17Q4dQ17g01\>S4ef0f5O2Q3~O3p,1XO3O3pB0127Q2mg01^0S4fp,2c0p,2w0Q3~f4Q1;Q1ef0Q1`Q11Q2Wp,2zaQ3iO2S4gO2Q2=Q11f4Q4gO3S4heS4iQ4hQ2vQ13Q1;Q1AO2S4jQ1FQ1eQ1SO2S4kQ1ZQ1[Q11Q13Q1KQ1FQ1\Q1;Q1eQ3=Q1AQ1SQ1bO<Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ1iQ1jO1Q10Q1jO1Q1kQ11O1Q1lQ11O1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q1tQ1uQ1sQ11Q1SO2S4lO4Q29O7Q2:Q2>pB2120pB2121pB2122Q4kf0pB2123pB2124pB2125pB2126O4S4mpB212IQ4iQ4hQ1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ11Q1iQ1jO1Q10Q1jO1Q2{Q1lQ11O1Q36Q1nQ11O1Q1oQ1pQ1pQ1qQ3rQ38Q1pO1Q3rO8Q2:Q2>pB2120pB2121pB2122pB012BQ11Q3nQ3;pB1000pB112Bf0Q1IfHO2pB2123pB2124pB2125pB2126pB212IQ4iQ4hQ1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ11Q11Q11Q3[Q1jQ3_Q3`Q11Q3cQ3`Q11Q3]Q11Q1:Q1;O1O2Q3^O3S4nO3Q3bO2Q1iQ1jO1O3S4oQ10Q1jO1Q33Q11Q33Q11Q1kQ11O1f2Q2zQ11f3O2S4pO4f1Q1kQ11O1O4Q1lQ11O1Q36Q1nQ11O1Q1oQ1pQ1pQ1qQ1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q1vQ11Q1yQ1zQ11Q1|Q1zQ11Q1|Q2|Q11Q1wO2O3O3O3S4qQ1uQ1vQ11Q37Q3UO3S4rO4Q29O7Q38Q1pO1Q36Q1nQ11O1Q1oQ1pQ1pQ1qQ3TQ1nQ11O1Q1oQ1pQ1pQ1qQ3rQ1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q2}Q1uQ4qO4Q29O7O7Q38Q1pO1Q3TQ1nQ11O1Q1oQ1pQ1pQ1qQ3rQ1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q2}Q1uQ4rO4Q29O7O7S4sO8O8Q2:Q2>pB2120pB2121pB2122pB012BpB012Ci2Q4__x3pB012QQ11Q11Q11Q1FQ1GQ1xQ2?Q1{Q3gO2O2Q1Gf1Q1NQ1PO1O2S4tO2Q12Q3;Q1Ff1Q1GQ1xQ2?Q1{Q2?Q1{f3O2O2O2O2O2Q12Q3sQ1Ff2Q1Gf3Q1NQ1PO1O2O2O2S4upB1000pB1000pB112BpB112CpB112Qf0Q2KQ3yf9f6f8O5pB2123pB2124pB2125pB2126pB212IO:Q2Up,3ptrO1Q2Up,3ptrQ2Np,2Stp,1BQ11Q2Op,2c0p,2w0Q4dQ17Q4dQ17Q4ef0f6O2Q3~O3p,1XO3O3Q2TQ2Qp,2StO1p,3ptrp,3opsQ2Up,3ptrO1Q11Q2VQ2Qp,2StO1p,3ptrp,3opsQ3tO4Q2Up,3ptrO1Q2Up,3ptrQ2Rf1Q2Up,3ptrQ2Rf1Q2TQ2Qp,2StO1p,3ptrp,3opsQ2ZQ11Q2[Q2Qp,2StO1p,3ptrp,3opsp,2zaQ2\fIO1f9O6S4vQ2ZQ16Q11Q10Q11O1Q2Rf0Q2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2^Q2Qp,2StO1p,3ptrp,3opsp,2zaf0f1Q2HQ11fLO2S4wO7S4xQ2dO7n2001127000121128129pB0127O7Q2fn10112:00021112;00Q2in10112<00021112=00pB012:O7Q2mO6f0p,3ptrQ2rQ3|Q12Q3}Q12Q1Ep,3ptrQ3[Q17g01_lS4yp,3ptrQ11f0f7O4S4zQ3~O3S4{O2S4|Q12Q13Q14Q15Q17Q4{O2Q42O2Q1:Q1;O1O2S4}Q1FQ1GQ1Hp,3ptrQ4{O2Q45O2f7O2S4~O2S50O2S51O2Q1`Q11Q2Wp,2zaQ2HQ11fGO2S52O2S53O2Q2=Q11f7Q53O3S54eS55Q54Q4>pB212IQ2rQ3}Q51Q55Q54Q4?pB212IQ2rQ4|Q50g01`LS56Q17Q4AQ4zQ3~Q55Q54Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hp-0Q11Q1iQ1jO1Q10Q1jO1Q2{Q1lQ11O1Q36Q1nQ11O1Q1oQ1pQ1pQ1qQ3TQ1nQ11O1Q1oQ1pQ1pQ1qQ3rQ4VQ1nQ11O1Q1oQ1pQ1pQ1qf3O6S57O7Q38Q1pO1Q3rO8Q2:Q2>pB2120pB2121pB2122pB012BpB012MS58p-0Q11Q12Q3nf1O2Q3;pB1000pB112BpB112MS59f0Q1Ff<Q3lO2f<f;O3pB2123pB2124pB2125pB2126pB212IQ1FQ1eQ4@p,3ptrQ11Q4zO3O2eQ4BO6Q2rQ4}Q4~Q55Q54Q2vQ13Q14Q1:Q1;O1Q42O2S5:Q1:Q1;O1O2Q1FQ1GQ1NQ1PO1Q4FO2S5;Q1NQ1PO1O2Q1ZQ1[Q11Q13Q1KQ1FQ1\Q5:Q5;Q1]Q1[Q1[Q1[Q11Q11Q11Q1^Q1KQ1KQ1KQ1GQ1_Q1:Q1;O1Q1NQ1PO1Q1`Q11Q1NQ1PO1O2S5<Q42Q4FQ4KOBQ1:Q1;O1Q1NQ1PO1Q5<O<Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ4MQ4PQ4FQ11p-0p-0Q11Q11Q1iQ1jO1Q10Q1jO1Q4QQ1lQ11O1Q36Q1nQ11O1Q1oQ1pQ1pQ1qQ4ZQ38Q1pO1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q1vQ11Q3UQ2}O3Q1uQ3UO4Q29O7O8Q2:Q2>pB2120pB2121pB2122pB012BpB012CpB012MpB012Np-0p-0Q11Q11Q4\Q1FQ1GQ1NQ1PO1f1O2Q1NQ1PO1O2pB1000pB112BpB112CpB112MpB112NQ4]pB2123pB212OpB212PpB2124pB2125pB2126O4pB212IQ4}eQ55Q54Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ11Q11Q1iQ1jO1Q10Q1jO1Q35Q1lQ11O1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q1vQ11Q1vQ11Q2}Q1tO3Q4SQ11Q37Q37O3O3Q1uQ2}O4Q29O7Q2:Q2>pB2120pB2121pB2122pB012BpB012CQ11Q11Q1FQ1GQ1Gf0Q1eO2Q4[O2f0O2pB112BpB112Cf0p,2w0f<O2pB2123pB2124pB2125pB2126pB212IQ4~eO4O4O4O4Q4^p,2c0p,2w0Q4{Q1:Q1;O1f7O5S5=eQ5=Q4`Q2Up,3ptrO1Q11Q2VQ2Qp,2StO1p,3ptrp,3opsQ2HQ11fHO2S5>O4Q2Up,3ptrO1Q2Up,3ptrQ2Rf0Q2TQ2Qp,2StO1p,3ptrp,3opsQ2ZQ11Q2[Q2Qp,2StO1p,3ptrp,3opsp,2zaQ2\fJO1f:O6Q2ZQ16Q11Q10Q11O1Q2Rf0Q2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2^Q2Qp,2StO1p,3ptrp,3opsp,2zaf0f1Q2HQ11fMO2S5?O7Q1pQ2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2_Q2Qp,2StO1p,3ptrp,3opsQ2`p,3ptrf7O2O4Q2cO7pB0000O7n2001127000121128129pB0127O7Q2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2_Q2Qp,2StO1p,3ptrp,3opsQ2`p,3ptrf2O2O4S5@Q2hO7n10112:00021112;00pB012:Q2Op,2c0p,2w0Q3[Q17Q4yp,3ptrQ11f1f8O4S5Ap,1XO3O3Q2Up,3ptrO1Q2Op,2c0p,2w0Q4dQ17Q4dQ17Q4ef0Q2HQ11fIO2S5BO2Q3[Q17Q4yp,3ptrQ11f2f9O4S5CQ3~O3S5DO3p,1XO3O3pB0127Q2mQ4fp,2c0p,2w0Q3[Q17Q5AQ3~O3Q5>Q1:Q1;O1f8f0Q1`Q11Q2Wp,2zaQ5>O2S5EO2Q2=Q11f8Q5EO3S5FeS5GQ5FQ2vQ13Q1:Q1;O1Q1AO2S5HQ1FQ1NQ1PO1Q1SO2S5IQ1ZQ1[Q11Q13Q1KQ1FQ1\Q1:Q1;O1Q1NQ1PO1Q5<Q1AQ1SQ1bO<Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ1iQ1jO1Q10Q1jO1Q1kQ11O1Q1lQ11O1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q3UQ1uQ4lO4Q29O7Q2:Q2>pB2120pB2121pB2122Q5If0pB2123pB2124pB2125pB2126O4pB212IQ5HeQ5HeQ5GQ5FQ1cQ1YQ1dp,2c0O1Q1fQ1gQ1hp-0Q11Q1iQ1jO1Q10Q1jO1Q2{Q1lQ11O1Q36Q1nQ11O1Q1oQ1pQ1pQ1qQ3TQ1nQ11O1Q1oQ1pQ1pQ1qQ57Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q2}Q1uQ23O4Q29O7S5JO7Q38Q1pO1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q2}Q1uQ28O4Q29O7O8Q2:Q2>pB2120pB2121pB2122pB012BpB012Mp-0Q11Q12f1Q1Ff0Q2AO2O2Q1Ff1Q2CO2pB1000pB112BpB112Mf0Q1FQ1ef=O2f=f<O3pB2123pB2124pB2125pB2126pB212IQ1Ff8Q1GQ1GQ3lQ2KO2Q2BO2S5KO2eQ1Ff8Q1IO2eQ5GQ5FQ1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ11Q11Q4oQ10Q1jO1Q35Q1lQ11O1Q36Q1nQ11O1Q1oQ1pQ1pQ1qQ1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q23Q1uQ4rO4Q29O7Q38Q1pO1Q36Q1nQ11O1Q1oQ1pQ1pQ1qQ3TQ1nQ11O1Q1oQ1pQ1pQ1qQ3rQ1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q2}Q1uQ21O4Q29O7O7Q38Q1pO1Q4sO8O8Q2:Q2>pB2120pB2121pB2122pB012BpB012CS5LQ11Q11Q1FQ2AQ4tO2Q12Q3;Q1Ff1Q20O2S5MO2Q4upB1000pB1000pB112BpB112CS5Nf0Q3yQ5?f:f;O4pB2123pB2124pB2125pB2126pB212IQ12Q1FQ1eQ5>O2Q1FQ5>Q3zO2O2S5OeQ5OeO:Q2Up,3ptrO1Q2Up,3ptrQ2Np,2Stp,1BQ11Q2Op,2c0p,2w0Q4dQ17Q4dQ17Q4ef0Q2HQ11fJO2S5PO2Q3[Q17Q4yp,3ptrQ11f3f:O4Q3~O3O3p,1XO3O3Q2Up,3ptrQ2Rf0Q2TQ2Qp,2StO1p,3ptrp,3opsQ2ZQ11Q2[Q2Qp,2StO1p,3ptrp,3opsp,2zaQ2\fKO1f;O6Q2ZQ16Q11Q10Q11O1Q2Rf0Q2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2^Q2Qp,2StO1p,3ptrp,3opsp,2zaf0f1Q2HQ11fNO2S5QO7Q1pQ2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2_Q2Qp,2StO1p,3ptrp,3opsQ2`p,3ptrf8O2O4S5RQ2cO7pB0000O7n2001127000121128129pB0127O7S5SQ2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2_Q2Qp,2StO1p,3ptrp,3opsQ2`p,3ptrf3O2O4Q2hO7n10112:00021112;00Q2mO6f0p,3ptrQ3[Q17Q4yp,3ptrQ11f0Q4cO4Q3[Q17Q4yp,3ptrQ11f4f;O4Q3~O3S5TO3Q10Q17O1Q2rQ3|Q12Q3}Q12Q1Ep,3ptrQ3[Q17Q4yp,3ptrQ11f1Q4wO4S5UQ3[Q17Q4yp,3ptrQ11f5f<O4S5VQ3~O3S5WO3S5XO2S5YQ12Q13Q14Q15Q17Q5XO2Q42O2Q1=O2S5ZQ1FQ1GQ1Hp,3ptrQ5XO2Q45O2Q1Gf<Q4wO2S5[O2S5\O2S5]O2S5^O2Q1`Q11Q2Wp,2zaQ4wO2S5_O2Q2=Q11f<Q5_O3S5`eS5aQ5`Q4>pB212IQ2rQ3}Q5^Q5aQ5`Q4?pB212IQ2rQ5YQ5]Q56Q17Q4AQ5UQ5WQ5aQ5`Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ58Q59f0Q1FQ2HQ11fQO2S5bQ2KO2Q5bf?O3pB2123pB2124pB2125pB2126pB212IQ1FQ1eQ4@p,3ptrQ11Q5UO3O2eQ56Q17Q4AQ5VQ3~Q5aQ5`Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ58Q59f0Q1FfAQ3lO2fAf@O3pB2123pB2124pB2125pB2126pB212IQ1FQ1eQ4@p,3ptrQ11Q5VO3O2eQ4BO6O6Q2rQ5ZQ5\Q5aQ5`Q2vQ13Q14Q1<Q42O2S5cQ1=O2Q1FQ1GQ1{Q4FO2S5dQ1NQ1UQ1PO1O1S5eO2Q1ZQ1[Q11Q13Q1KQ1FQ1\Q5cQ5dQ1]Q1[Q1[Q1[Q11Q11Q11Q1^Q1KQ1KQ1KQ1GQ1_Q1<Q1{Q1`Q11Q1{O2S5fQ42Q4FQ4KOBQ1=Q5eQ1`Q11Q5eO2O<Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ4MQ4PQ4FQ11p-0p-0Q11Q11Q1iQ1jO1Q10Q1jO1Q4QQ1lQ11O1Q36Q1nQ11O1Q1oQ1pQ1pQ1qQ4ZQ38Q1pO1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q1vQ11Q1|Q2}O3S5gQ1uQ1sQ11Q5eO2O4Q29O7O8Q2:Q2>pB2120pB2121pB2122pB012BpB012CpB012MpB012Np-0p-0Q11Q11Q4\Q1FQ1GQ1{f1O2S5hQ5eO2pB1000pB112BpB112CpB112MpB112NQ4]pB2123pB212OpB212PpB2124pB2125pB2126O4pB212IQ5ZeQ5aQ5`Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ11Q11Q11Q1iQ1jO1Q10Q1jO1Q33Q11Q34f1Q4pO4S5iQ1lQ11O1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q1vQ11Q1vQ11Q2}Q1vQ11Q37Q1tO3O3S5jQ4SQ11Q3dQ3dO3O3Q1uQ1vQ11Q37Q2}O3S5kO4Q29O7Q2:Q2>pB2120pB2121pB2122pB012BpB012CpB012QQ11Q11Q11Q1FQ1GQ1Gf0Q1Gf1Q1eO2O2S5lQ44f2f2O2O2Q1Gf1f0O2S5mO2pB112BpB112CpB112Qf0p,2w0fAQ5bO3pB2123pB2124pB2125pB2126pB212IQ5\eO4O4O4O4Q4^p,2c0p,2w0f0Q1=Q5[O5S5neQ5nQ2rQ13p,2c0Q14p,2c0Q1?O2S5oO2S5pQ12Q1Fp,2w0Q1Gp,2w0Q2?Q1NQ4TO1S5qQ26O2S5rO2S5sO2S5tQ12Q1Ep,3ptrQ3[Q17Q4yp,3ptrQ11f2Q5?O4S5uQ3[Q17Q4yp,3ptrQ11f6f=O4S5vQ3~O3S5wO3S5xO2S5yQ12Q13Q14Q15Q17Q5xO2Q41Q5op,2c0O2S5zO2Q1@O2S5{Q1FQ1GQ1Hp,3ptrQ5xO2Q44Q5sp,2w0O2O2Q1GQ1Gf=Q5?O2Q5rO2S5|O2S5}O2S5~O2S60O2Q1`Q11Q2Wp,2zaQ5?O2S61O2Q2=Q11f=Q61O3S62eS63Q62Q2vQ5pQ1FQ1Kp,2c0O1Q1GQ1Kp,2c0O1Q5qO2S64O2Q1ZQ1[Q11Q13Q1KQ1FQ1\p,2c0Q1Kp,2c0O1Q1aQ5oQ64Q1]Q1[Q1[Q1[Q11Q11Q11Q1^Q1KQ1KQ1KQ1GQ1_p,2c0Q1Kp,2c0O1Q1aQ1?Q5qQ1`Q11Q5qO2OBS65O<Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ11Q1iQ1jO1Q10Q1jO1Q2{Q1lQ11O1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q2}Q1uQ1vQ11Q2}Q1sQ11Q5qO2S66O3S67O4Q29O7Q2:Q2>pB2120pB2121pB2122pB012BQ11Q1Ff0Q1Gf0Q5qO2S68O2pB112BQ31pB2123pB2124pB2125pB2126O4pB212IQ2rQ5tQ60Q63Q62Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ11Q1iQ1jO1Q10Q1jO1Q2{Q1lQ11O1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q2}Q1uQ1vQ11Q2}Q1zQ11Q66Q27O3S69O3S6:O4Q29O7Q2:Q2>pB2120pB2121pB2122pB012BQ11Q1Ff0Q1Gf0Q5rO2S6;O2pB112Bf0p,2w0O1pB2123pB2124pB2125pB2126pB212IQ2rQ5yQ5~Q56Q17Q4AQ5uQ5wQ63Q62Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ58Q59f0Q1FQ2HQ11fRO2S6<Q2KO2Q6<f@O3pB2123pB2124pB2125pB2126pB212IQ1FQ1eQ4@p,3ptrQ11Q5uO3O2eQ56Q17Q4AQ5vQ3~Q63Q62Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ58Q59f0Q1FfBQ3lO2fBfAO3pB2123pB2124pB2125pB2126pB212IQ1FQ1eQ4@p,3ptrQ11Q5vO3O2eQ4BO6O6Q2rQ5{Q5}Q63Q62Q2vQ13Q14Q1<Q5zO2S6=Q1@O2Q1FQ1GQ1{Q4DQ1eQ44Q64Q1Kp,2c0O1O2S6>O2S6?O2S6@Q24O2Q1ZQ1[Q11Q13Q1KQ1FQ1\Q6=Q6@Q1]Q1[Q1[Q1[Q11Q11Q11Q1^Q1KQ1KQ1KQ1GQ1_Q1<Q1{Q5fQ5zQ6?Q1]Q1[Q1[Q1[Q11Q11Q11Q4HQ1KQ1KQ1KQ4IQ4JQ5oQ64Q65p,2c0Q1Kp,2c0O1Q1aOBOBQ1@Q24Q2xO<Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ4LQ1eQ6>O2Q4NQ12Q3XQ1eQ6>O2S6AQ2=Q11Q6?Q6>O3O2Q12Q1FQ6>Q1eO2Q2=Q11Q6?Q1eO3O2O2Q6?Q11p-0p-0Q11Q11Q1iQ1jO1Q10Q1jO1Q4QQ1lQ11O1Q36Q1nQ11O1Q1oQ1pQ1pQ1qQ4RQ1nQ11O1Q1oQ1pQ1pQ1qQ3TQ1nQ11O1Q1oQ1pQ1pQ1qQ4WQ1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q2}Q4YQ4SQ11Q1vQ11Q4UQ66O3Q4UO3S6BO4Q29O7O7Q3TQ1nQ11O1Q1oQ1pQ1pQ1qQ1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q6BQ1uQ1tO4Q29O7Q4XO7O7Q38Q1pO1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q5gQ1uQ25O4Q29O7O8Q2:Q2>pB2120pB2121pB2122pB012BpB012CpB012MpB012Np-0p-0Q11Q11Q4NQ12f2Q2=Q11f0Q44Q1Gf1Q5qO2f1O2S6CO3O2Q12Q1FQ6CQ1eO2f3O2O2Q1FQ5hQ24O2pB1000pB112BpB112CpB112MpB112Nf0Q2=Q11f1Q1eO3Q6AQ1Kp,2c0O1f1f2O5pB2123pB212OpB212PpB2124pB2125pB2126O4pB212IQ5{eQ63Q62Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ11Q11Q11Q1iQ1jO1Q10Q1jO1Q5iQ1lQ11O1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q1vQ11Q5jQ4SQ11Q1vQ11Q3dQ69O3Q3dO3O3Q1uQ1vQ11Q5kQ69O3O4Q29O7Q2:Q2>pB2120pB2121pB2122pB012BpB012CpB012QQ11Q11Q11Q1FQ1GQ5lQ44Q1Gf2Q5rO2f2O2O2Q1GQ5mQ5rO2O2pB112BpB112CpB112Qf0p,2w0fBQ6<O3pB2123pB2124pB2125pB2126pB212IQ5}eO4O4O4O4Q4^Q5oQ5sf1Q1@Q5|O5S6DeQ6DQ4`Q2ZQ11Q2[Q2Qp,2StO1p,3ptrp,3opsp,2zaQ2\fNO1f>O6Q2ZQ16Q11Q10Q11O1Q2Rf0Q2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2^Q2Qp,2StO1p,3ptrp,3opsp,2zaf0f1Q5bO7Q1pQ2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2_Q2Qp,2StO1p,3ptrp,3opsQ2`p,3ptrf;O2O4Q1pQ2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q5RQ2bO7pB0000O7pB0000O7n2001127000121128129pB0127Q2Op,2c0p,2w0Q4dQ17f2p,1XO3O3Q2ZQ2OQ5oQ5sQ4dQ17f3p,1XO3O3pB0000Q2mg01`mp,2c0p,2w0f2Q1Gf>Q5QO2S6EQ2\fNO1f>f1Q1`Q11Q2Wp,2zaQ5QO2S6FO2Q2=Q11f>Q6FO3S6GeS6HQ6GQ1cQ1YQ1dp,2c0O1Q1fQ1gQ1hp-0p-0Q11Q11Q3[Q1jQ3_Q3`Q11Q3aQ4nO3Q3bO2Q1iQ1jO1O3S6IQ10Q1jO1Q35Q1lQ11O1Q36Q1nQ11O1Q1oQ1pQ1pQ1qQ3TQ1nQ11O1Q1oQ1pQ1pQ1qQ4WQ1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q37Q1uQ21O4Q29O7O7S6JQ38Q1pO1Q36Q1nQ11O1Q1oQ1pQ1pQ1qQ3TQ1nQ11O1Q1oQ1pQ1pQ1qQ4XQ5JO7S6KQ38Q1pO1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q1vQ11Q39Q69O3S6LQ1uQ28O4Q29O7O8O8Q2:Q2>pB2120pB2121pB2122pB012BpB012CpB012MpB012Np-0p-0Q11Q11Q12f2Q5MO2S6MQ12f4Q1Ff1Q2AO2O2S6NQ1FQ1GQ1Gf2f3O2Q5rO2S6OQ2CO2pB1000pB1000pB112BpB112CpB112MpB112Nf0Q1FQ1efCO2Q1FQ1eQ2HQ11fSO2S6PO2Q6PfCfAfBO6pB2123pB2124pB2125pB2126pB212IQ1FQ1GQ6EQ5rO2S6QQ5KO2eQ1FQ6QQ1IO2eO8Q2ZQ16Q11Q10Q11O1Q2Np,2Stp,1BQ11Q2OQ5oQ5sQ4dQ17f4p,1XO3O3Q16Q11Q10Q11O1Q2Rf0Q2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2^Q2Qp,2StO1p,3ptrp,3opsp,2zaf0f1Q6<O7Q1pQ2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2_Q2Qp,2StO1p,3ptrp,3opsQ2`p,3ptrf<O2O4Q1pQ2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2_Q2Qp,2StO1p,3ptrp,3opsQ2`p,3ptrf9O2O4Q2bO7pB0000O7pB0000O7n2001127000121128129Q2mO6f0Q11Q10Q11O1Q4`Q1pQ11Q2^Q2Qp,2StO1p,3ptrp,3opsp,2zaf0f1Q6PO7S6RQ1pQ2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2_Q2Qp,2StO1p,3ptrp,3opsQ2`p,3ptrf=O2O4S6SQ1pQ2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2_Q2Qp,2StO1p,3ptrp,3opsQ2`p,3ptrf:O2O4S6TQ2bO7pB0000S6UO7S6VpB0000S6WQ2OQ5oQ5sQ4dQ17f7p,1XO3O3S6XQ1pQ2OQ14Q5oQ1<O2S6YQ1GQ5sQ2?Q1{Q26O2S6ZO2S6[Q4dQ17f8p,1XO3O3pB0000Q2mg01blQ5oQ5sf7Q1GQ1GfCQ6PO2Q5rO2S6\f0f1Q6Pf5Q1`Q11Q2Wp,2zaQ6PO2S6]O2Q2=Q11fCQ6]O3S6^eQ6^Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hp-0p-0Q11Q11Q6IQ10Q1jO1Q35Q1lQ11O1Q36Q1nQ11O1Q1oQ1pQ1pQ1qQ6JQ38Q1pO1Q36Q1nQ11O1Q1oQ1pQ1pQ1qQ6KQ38Q1pO1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q1vQ11Q6LQ1zQ11Q1|Q27O3S6_O3Q1uQ28O4Q29O7O8O8Q2:Q2>pB2120pB2121pB2122pB012BpB012CpB012MpB012Np-0p-0Q11Q11Q6MQ6NQ1FQ1GQ6OQ6ZO2Q2CO2pB1000pB1000pB112BpB112CpB112MpB112Nf0Q1FQ1efHO2Q1FQ1eQ2HQ11fXO2S6`O2Q6`fHfFfGO6pB2123pB2124pB2125pB2126pB212IQ1FQ1GQ6\Q6ZO2S6aQ5KO2eQ1FQ6aQ1IO2eO9Q1pQ4`Q1pQ11Q6SQ6UQ2OQ6YQ6[Q3[Q17Q4yp,3ptrQ11f9Q2HQ11fTO2O4S6bQ3[Q17Q4yp,3ptrQ11f=fDO4S6cp,1XO3O3O3S6dQ1pQ2OQ6YQ6[Q3[Q17Q4yp,3ptrQ11f:Q2HQ11fUO2S6eO4S6fp,1XO3O3S6gpB0000S6hQ2mg01djp,2Stp,1BQ1pQ6SQ2OQ6YQ6[Q3[Q17Q6cQ3[Q17Q6bp,1XO3S6iO3O3Q6dQ6hg01fXS6jQ6YQ6[Q6if=fDO5p,2StQ2jQ2OQ6YQ6[Q3[Q17Q4yp,3ptrQ11f;Q2HQ11fVO2O4Q3[Q17Q4yp,3ptrQ11f?fFO4p,1XO3O3f1f0O5g01hLQ6YQ6[Q3[Q17Q4yp,3ptrQ11f<Q2HQ11fWO2O4S6kQ3[Q17Q4yp,3ptrQ11f@fGO4S6lp,1XO3O3Q3[Q17Q6lQ3[Q17Q6kp,1XO3O3f2f1g01jDQ17Q6lQ6kp,1XO4f0O8pB012DpB012>pB012?O9Q1pQ4`Q1pQ11Q6TQ2bQ6gQ1pQ2OQ6YQ6[p,1XO3S6mpB0000Q2mQ6jQ6YQ6[p,1Xf:Q6eO5Q1pQ2pQ11Q1eQ6mQ2mp,2StQ2jQ2OQ6YQ6[p,1Xf1f0O5Q2rQ2sQ2tQ2uQ6YQ6[Q2kQ2lp,1Xf2f1Q1`Q11Q2Wp,2zaQ2HQ11fYO2O2S6nO2Q2=Q11fIQ6nO3S6oeS6pQ6oQ2vQ13Q6YQ2kO2Q1FQ1GQ64Q1{O2S6qQ2wO2Q1ZQ1[Q11Q13Q1KQ1FQ1\Q6YQ6qQ1]Q1[Q1[Q1[Q11Q11Q11Q1^Q1KQ1KQ1KQ1GQ1_Q5oQ64Q65Q1<Q1{Q5fOBQ2kQ2wQ2yO<Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ11Q1iQ1jO1Q10Q1jO1Q2{Q1lQ11O1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q1vQ11Q67Q1|O3Q1uQ2~O4Q29O7Q2:Q2>pB2120pB2121pB2122pB012BQ11Q1FQ1GQ68Q1{O2Q30O2pB112BQ31pB2123pB2124pB2125pB2126O4pB212IQ6pQ6oQ1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ11Q1iQ1jO1Q10Q1jO1Q2{Q1lQ11O1Q1mQ1nQ11O1Q1oQ1pQ1pQ1qQ1rQ11Q1vQ11Q6:Q6_O3Q1uQ1vQ11Q2}Q28O3O4Q29O7Q2:Q2>pB2120pB2121pB2122pB012BQ11Q1FQ1GQ6;Q6ZO2Q1Gf0Q2CO2O2pB112Bf0p,2w0O1pB2123pB2124pB2125pB2126pB212IQ1FQ6[Q1Gp,2w0Q5KO2O2eQ1FQ6[Q2lO2ef0O:Q3=O4pB012DpB012>pB012?O5i2R2a1pB012RO9i2S2a0pB012SO9Q2Np,2Stp,1BQ11Q1pQ2OQ6YQ6[Q4dQ17Q3[Q17Q6fQ3[Q17Q4yp,3ptrQ11f>fEO4Q3~O3O3p,1XO3O3pB0000f0O1Q6VQ2mO6ei2T1apB012TO9Q2Np,2Stp,1BQ11Q6XQ2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q6RQ6WO7Q2mO6epB0129pB0128f1f0O2i2U1pi2V1zi2W1ln200112U01012112V12WpB012TO9i2X2I3pB212Xi2Y2I2pB212Yi2Z2L2pB212ZQ2Np,2Stp,1BQ11Q2Op,2c0p,2w0Q4dQ17Q4dQ17Q4eQ2`p,3ptrf0O2S6rQ4cO2Q5TO3p,1XO3O3Q5SQ2mO6S6seQ6sepB012;f0O1Q4`Q1pQ11Q5@Q1pQ2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2_Q2Qp,2StO1p,3ptrp,3opsQ38p,3ptrO1O4S6tQ2bO7pB0000S6uQ2Op,2c0p,2w0Q3[Q17Q5Cp,1XO3O3Q1pQ2PpB0000S6vQ2mQ6jp,2c0p,2w0p,1Xf2f9O5Q1pQ4`Q1pQ11Q6tQ2bQ2PQ6vQ2mg01joS6wp,2c0p,2w0p,1XQ38p,3ptrO1Q5PO5Q1pQ2pQ11Q1eQ2PQ2mp,2StQ2jQ2qQ2rQ2sQ2tQ2up,2c0p,2w0Q2kQ2lp,1Xf2f1Q6HQ6GQ32pB212IQ6HQ6GQ1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ3:Q3<f0Q1Ip,2w0fRO3pB2123pB2124pB2125pB2126pB212If0O:Q3=O4pB012DpB012>pB012?O5pB012SO9pB012TO9Q2Np,2Stp,1BQ11Q2Op,2c0p,2w0Q4dQ17Q4dQ17Q4eQ38p,3ptrO1Q5BO2Q5DO3p,1XO3O3Q2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q5@Q6uO7Q2mO6S6xeQ6xei2[1on10112[01021112U01pB012TO9i2\2I1pB212\Q2Np,2Stp,1BQ11Q2Op,2c0p,2w0Q4dQ17Q4dQ17Q4eQ6rf7O2Q3~O3p,1XO3O3Q2TQ2Qp,2StO1p,3ptrp,3opsQ2Up,3ptrO1Q11Q2VQ2Qp,2StO1p,3ptrp,3opsQ52O4Q2Up,3ptrO1Q2Up,3ptrQ2Rf0Q2TQ2Qp,2StO1p,3ptrp,3opsQ2ZQ11Q4vQ2ZQ16Q11Q10Q11O1Q2Rf0Q2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q4xQ1pQ2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2_Q2Qp,2StO1p,3ptrp,3opsQ2`p,3ptrf6O2O4Q2cO7pB0000O7n2001127000121128129pB0127O7Q2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2_Q2Qp,2StO1p,3ptrp,3opsQ2`p,3ptrf1O2O4S6yQ2hO7n10112:00021112;00pB012:O7Q2mO6S6zeQ6zepB012=f0O1Q4`Q2Up,3ptrO1Q11Q4bQ2Up,3ptrO1Q2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q6tQ2hO7S6{pB012:S6|Q2PQ2Up,3ptrO1Q2Op,2c0p,2w0Q4dQ17Q4dQ17Q4ef0Q3tO2Q3~O3p,1XO3O3pB0127Q2mQ4fp,2c0p,2w0Q3~Q4aQ1;Q1ef1Q1`Q11Q2Wp,2zaQ4aO2S6}O2Q2=Q11f5Q6}O3S6~eS70Q6~Q4mpB212IQ4jeQ4jeQ70Q6~Q2DpB212IQ1FQ1eQ5KO2eQ2EeQ70Q6~Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ5LQ5Nf0Q3yQ5Pf7f8O4pB2123pB2124pB2125pB2126pB212IQ12Q1FQ1eQ4aO2Q1FQ4aQ3zO2O2S71eQ71eO:Q2Up,3ptrO1Q2Up,3ptrQ2Np,2Stp,1BQ11Q2Op,2c0p,2w0Q4dQ17Q4dQ17Q4ef0Q52O2Q3~O3p,1XO3O3Q6{Q2mO6f0p,3ptrQ4`Q1pQ11Q6tQ1pQ2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q6yQ2bO7pB0000S72Q2Op,2c0p,2w0Q3[Q17Q4yp,3ptrQ11f0Q5>O4p,1XO3S73O3Q1pQ2Op,2c0p,2w0Q3[Q17Q4yp,3ptrQ11f1Q5BO4p,1XO3O3S74pB0000Q2mQ6wp,2c0p,2w0Q73Q38p,3ptrO1f8O5Q1pQ4`Q1pQ11Q6yQ2bQ74Q6vQ2mQ6jp,2c0p,2w0p,1Xf1Q5BO5Q1pQ2pQ11Q1eQ2PQ2mp,2StQ2jQ2qQ2rQ2sQ2tQ2up,2c0p,2w0Q2kQ2lp,1Xf2f1Q63Q62Q32pB212IQ63Q62Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ3:Q3<f0Q1Ip,2w0fQO3pB2123pB2124pB2125pB2126pB212If0O:Q3=O4pB012DpB012>pB012?O5pB012SO9pB012TO9Q2Np,2Stp,1BQ11Q2Op,2c0p,2w0Q4dQ17Q4dQ17Q4eQ6rQ5>O2Q3~O3p,1XO3O3Q2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q6tQ72O7Q2mO6S75eQ75epB012;f0O1Q4`Q1pQ11Q6tQ6uQ2PQ6vQ2mQ6wp,2c0p,2w0p,1XQ38p,3ptrO1f6O5Q1pQ4`Q1pQ11Q6tQ2bQ2PQ6vQ2mQ6wp,2c0p,2w0p,1XQ38p,3ptrO1Q52O5Q1pQ2pQ11Q1eQ2PQ2mp,2StQ2jQ2qQ2rQ2sQ2tQ2up,2c0p,2w0Q2kQ2lp,1Xf2f1Q1`Q11Q2Wp,2zaQ4cO2S76O2Q2=Q11f;Q76O3S77eS78Q77Q32pB212IQ78Q77Q1cQ1YQ1dp,2c0O1Q1fQ1gQ1hQ3:Q3<f0Q1Ip,2w0fOO3pB2123pB2124pB2125pB2126pB212If0O:Q3=O4pB012DpB012>pB012?O5pB012SO9pB012TO9Q2Np,2Stp,1BQ11Q2Op,2c0p,2w0Q4dQ17Q4dQ17Q4eQ38p,3ptrO1Q3tO2Q3~O3p,1XO3O3Q2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q6tQ6uO7Q2mO6S79eQ79en10112[01021112U01pB012TO9Q2Np,2Stp,1BQ11Q2Op,2c0p,2w0Q4dQ17Q4dQ17Q4eQ38p,3ptrO1f5O2Q3~O3p,1XO3O3Q2TQ2Qp,2StO1p,3ptrp,3opsQ2Up,3ptrO1Q11Q4bQ6|O7Q2mO6S7:eQ7:en10112[01021112U01pB012TO9i2]2I0pB212]i2^2MXpB212^i2_2HnpB212_i2`3HclpB212`i2a2clpB212ai2b2HBpB212bi2c2E2pB212cpB212Di2d2E1pB212dpB212DpB012cpB012df1f0O2n2001000010121000000pB212ApB212DpB012Ai2e1bn0112e01020101f0O1pB212ApB212ei2f2UPpB212fQ2Np,2Stp,1BQ11Q2PQ2;Q2RQ2FQ2GQ2HQ11f0O2S7;Q2JO2Q2GQ2KQ7;O2O2Q2SQ2TQ2Qp,2StO1p,3ptrp,3opsQ2Up,3ptrO1Q11Q2VQ2Qp,2StO1p,3ptrp,3opsQ2Wp,2zaQ7;O2O4Q2Up,3ptrO1Q2TQ2Qp,2StO1p,3ptrp,3opsQ2Up,3ptrO1Q11Q2VQ2Qp,2StO1p,3ptrp,3opsQ2IO4Q2Up,3ptrO1Q2Up,3ptrQ2Rf1Q2Up,3ptrQ2Rf1Q2TQ2Qp,2StO1p,3ptrp,3opsQ2ZQ11Q2[Q2Qp,2StO1p,3ptrp,3opsp,2zaQ2\f4O1Q2Wp,2zaQ2MO2O6Q2ZQ16Q11Q10Q11O1Q2Rf0Q2TQ2Qp,2StO1p,3ptrp,3opsQ1pQ11Q2^Q2Qp,2StO1p,3ptrp,3opsp,2zaf0f1Q3EO7Q2dO7n2001127000121128129pB0127O7Q2fn10112:00021112;00Q2in10112<00021112=00pB012:O7pB012<O7n0100000020001Q2mO6eQ2Np,2Stp,1BQ11Q2Pg01lgQ2Qp,2StO1p,3ptrp,3opsp,2zaf0O5Q2mO6ei2g1dpB012go").
Qed.
End Call.

(* [j] calls done, [n] to go: each leaves at most 7 blocks and [UF] bytes. *)
Lemma run_calls_L : forall X d n j rc, (length X <= 2)%nat -> nonnegX X -> szsum X <= 2 * (MAX_INPUT + 1) ->
  (j + n <= 4)%nat -> rc = 0 ->
  mspecL B (lownL (7 * j) (Z.of_nat j * UF) X) (run_callsF ops za d n rc)
         (fun rc' s mo => lownL (7 * (j + n)) (Z.of_nat (j + n) * UF) X s mo /\ rc' = 0).
Proof.
  intros X d n. induction n as [|n IH]; intros j rc HX1 HX2 HX3 Hj Hrc; cbn [run_callsF].
  - apply mspecL_ret_ops. intros s mo H. rewrite Nat.add_0_r. auto.
  - assert (UP : 0 <= UF) by (unfold UF, ZF_MAX; lia).
    assert (HU : Z.of_nat j * UF <= 3 * UF) by (apply Z.mul_le_mono_nonneg_r; lia).
    eapply mspecL_bind_ops.
    { apply (fuzz_one_L X (7 * j)%nat (Z.of_nat j * UF)). split; [lia|]. split; [exact HX2|]. unfold SUMMAX. lia. }
    intros rc'. apply mspecL_pure. intros ->.
    eapply mspecL_bind_ops; [red_ops; apply (lownL_frame _ (fun X' => Hout X' _))|]. intro.
    eapply mspecL_conseq; [apply (IH (S j) 0 HX1 HX2 HX3 ltac:(lia) eq_refl)| |].
    + intros s mo H. eapply lownL_weaken; [| |exact H]; [lia| rewrite Nat2Z.inj_succ; lia].
    + intros rc2 s mo [H ->]. split; [|reflexivity]. replace (j + S n)%nat with (S j + n)%nat by lia. exact H.
Qed.
End TargetL.

Theorem target_run_L {St ptr : Type} (B : Z)
  (raw_malloc : Z -> Monad.M St (option ptr)) (raw_free : ptr -> Monad.M St unit)
  (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St)
  (own : list (ptr * Z) -> assn St) (mal_ok : list (ptr * Z) -> Z -> Prop) :
  (forall X n, 0 <= n ->
     mspecL B (fun s mo => own X s mo /\ mal_ok X n) (raw_malloc n)
            (fun r s mo => match r with Some p => own ((p, n) :: X) s mo /\ n < 2^63 | None => own X s mo end)) ->
  (forall X p n, mspecL B (own ((p, n) :: X)) (raw_free p) (fun _ => own X)) ->
  (forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo) ->
  (forall X ps, mspecL B (own X) (stderr_fprintf (St:=St) ps) (fun _ => own X)) ->
  (forall X bs, mspecL B (own X) (stderr_fwrite (St:=St) bs) (fun _ => own X)) ->
  (forall X ps, mspecL B (own X) (stdout_vprintf get_so set_so ps) (fun _ => own X)) ->
  (forall X n, (length X <= 31)%nat -> nonnegX X -> szsum X <= SUMMAX -> 0 <= n <= MAX_INPUT + 1 -> mal_ok X n) ->
  forall X0 cfg payload, (length X0 <= 1)%nat -> nonnegX X0 -> szsum X0 <= MAX_INPUT + 1 -> zlength payload <= MAX_INPUT ->
  mspecL B (own X0) (Target.target_run raw_malloc raw_free get_so set_so cfg payload) (fun _ s mo => exists Y, own (Y ++ X0) s mo).
Proof.
  intros Hdm Hdf Hperm Herr Hfw Hout OK X0 cfg payload HX1 HX2 HX3 Hpl.
  unfold Target.target_run, ZTargetF.target_runF.
  pose proof (@run_calls_L St ptr B the_zapiF the_zapiF_ok raw_malloc raw_free get_so set_so own mal_ok Hdm Hdf Hperm Herr Hfw Hout OK) as RC.
  assert (Hpl0 : 0 <= zlength payload) by (unfold zlength; lia).
  assert (UP : 0 <= UF) by (unfold UF, ZF_MAX; lia).
  assert (Hc : (0 + Z.to_nat (Z.land cfg 3 + 1) <= 4)%nat).
  { change 3 with (Z.ones 2). rewrite Z.land_ones by lia.
    pose proof (Z.mod_pos_bound cfg (2^2) ltac:(lia)) as H. change (2^2) with 4 in *. lia. }
  set (lo := @lownL St ptr own).
  assert (IN : forall X s mo, own X s mo -> lo 0%nat 0 X s mo) by (intros X s mo H; exists []; repeat split; [exact H| cbn; lia| cbn; lia| constructor]).
  assert (OUT : forall c w X s mo, lo c w X s mo -> exists Y, own (Y ++ X) s mo) by (intros c w X s mo (Y & H & _); exists Y; exact H).
  eapply mspecL_bind with (Q1 := fun a s mo => match a with
                                                | None => own X0 s mo
                                                | Some None => own X0 s mo
                                                | Some (Some p) => own ((p, zlength payload) :: X0) s mo
                                                end).
  - destruct (zlength payload =? 0).
    + cbn. apply mspecL_ret. auto.
    + cbn. eapply mspecL_bind.
      * eapply mspecL_conseq; [apply (Hdm X0 (zlength payload) Hpl0)| |intros r s mo H; exact H].
        intros s mo H. split; [exact H|]. apply OK; [lia| exact HX2| unfold SUMMAX, MAX_INPUT in *; lia| unfold MAX_INPUT in *; lia].
      * intros [p|]; apply mspecL_ret; intros s mo H; [exact (proj1 H)| exact H].
  - intros [[p|]|]; [| |cbn; apply mspecL_ret; intros s mo H; exists []; exact H].
    + cbn -[run_callsF MAX_INPUT].
      eapply mspecL_bind.
      { eapply mspecL_conseq; [apply (RC ((p, zlength payload) :: X0) payload (Z.to_nat (Z.land cfg 3 + 1)) 0%nat 0)| |intros r s mo H; exact H].
        - cbn [length]; lia. - constructor; [cbn; lia| exact HX2]. - cbn [szsum fold_right snd]. fold (@szsum ptr X0). lia.
        - exact Hc. - reflexivity.
        - intros s mo H. apply IN. exact H. }
      intros rc. apply mspecL_pure. intros _.
      eapply mspecL_bind; [eapply (free_L B raw_malloc raw_free get_so set_so own Hdf Hperm)|].
      intros u. apply mspecL_ret. intros s mo H. eapply OUT. exact H.
    + cbn -[run_callsF MAX_INPUT].
      eapply mspecL_bind.
      { eapply mspecL_conseq; [apply (RC X0 payload (Z.to_nat (Z.land cfg 3 + 1)) 0%nat 0)| |intros r s mo H; exact H].
        - lia. - exact HX2. - lia. - exact Hc. - reflexivity.
        - intros s mo H. apply IN. exact H. }
      intros rc. apply mspecL_pure. intros _.
      eapply (mspecL_bind B _ _ _ (fun _ => @lownL St ptr own _ _ X0)); [apply mspecL_ret; intros s mo H; exact H|].
      intros u. apply mspecL_ret. intros s mo H. eapply OUT. exact H.
Qed.
