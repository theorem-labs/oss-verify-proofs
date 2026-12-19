(* SPDX-License-Identifier: MIT *)
(** * TargetSafeR — compress_fuzzer's target model never reaches a leaf on a run where no allocation fails

    The issued binary is built without harness patch 02, so a failed check of [fuzz_oneC] is an [unreachable]
    leaf of the model ([ZTargetC.check_failM]) rather than a print and an exit.  The target is then no longer
    safe on EVERY run ([TargetSafe]'s logic): a refused allocation inside compress2 or uncompress2 breaks the
    round trip and the check fires.  It is safe on the runs [MSafeR] admits, where no [mmap] or [mprotect]
    answers -ENOMEM and so every allocation the model makes succeeds ([HdmR]), under the one hypothesis [NoCk]:
    the harness's checks never fail on the pure model ([ZHarnessC.harness_outC], the shape the round-trip proof's
    [harness_no_ckfail_all] delivers).  On those runs the model's compress2 and uncompress2 compute exactly
    [c2_pure] and [u2_pure], the values [harness_outC] inspects, so a fired check would make
    [harness_outC d = HC_exit k].

    The shape follows the [TargetSafe] proofs for the ownership bookkeeping and
    the [mspecR] form, and [ProgDetTarget] for tracking the computed values. *)

From Stdlib Require Import ZArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim Monad MSafe MSafeR Stdio ZApi ZHarness ZTarget ZApiL ZHarnessL ZApiC ZHarnessC ZInstC ZTargetC Target TargetSafe.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_TargetSafeR () := "C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec9ZHarnessC9zo_sizesCI47Corelib5Lists7ListDef6Forall00I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5ZApiC9zc_dstateC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5ZApiC7zc_dwinC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5ZApiC8zc_dprevC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5ZApiC8zc_dheadC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5ZApiC8zc_dpendC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5ZApiC8zc_isizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5ZApiC8zc_wsizeK47Corelib4Init9Datatypes4list01I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4list00C56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums8positive01C47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic4True00I47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indC47Corelib4Init5Logic7f_equalC47Corelib4Init5Logic8eq_ind_rK47Corelib4Init5Logic3and01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegI47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec;TargetSafeR4NMAX".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** The one hypothesis: the pure harness never exits through a failed check. *)
Definition NoCkFail : Prop := forall d k, harness_outC ZApiInstC.zinstC d <> HC_exit k.

(** Allocations below this size cannot overflow the allocator's size arithmetic. *)
Definition NMAX : Z := 2 ^ 62.

Section LeakR.
Context {St ptr : Type}.
Variable own : list ptr -> assn St.
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.

Lemma lown_frameR {A} (m : Monad.M St A) :
  (forall X, mspecR (own X) m (fun _ => own X)) -> forall X, mspecR (lown own X) m (fun _ => lown own X).
Proof.
  intros H X. unfold lown. apply mspecR_exI. intros Y. eapply mspecR_post; [apply H|].
  intros a s mo Ho. exists Y. exact Ho.
Qed.

Lemma lown_mallocR (raw_malloc : Z -> Monad.M St (option ptr)) :
  (forall X n, 0 <= n -> mspecR (own X) (raw_malloc n)
     (fun r s mo => match r with Some p => own (p :: X) s mo | None => NMAX <= n /\ own X s mo end)) ->
  forall X n, 0 <= n -> mspecR (lown own X) (raw_malloc n)
     (fun r s mo => match r with Some p => lown own (p :: X) s mo | None => NMAX <= n /\ lown own X s mo end).
Proof.
  intros H X n Hn. unfold lown. apply mspecR_exI. intros Y. eapply mspecR_post; [apply (H (Y ++ X) n Hn)|].
  intros [p|] s mo Ho.
  - exists Y. eapply Hperm; [|exact Ho]. apply Permutation_middle.
  - destruct Ho as [Hge Ho]. split; [exact Hge|]. exists Y. exact Ho.
Qed.

Lemma lown_freeR (raw_free : ptr -> Monad.M St unit) :
  (forall X p, mspecR (own (p :: X)) (raw_free p) (fun _ => own X)) ->
  forall X p, mspecR (lown own (p :: X)) (raw_free p) (fun _ => lown own X).
Proof.
  intros H X p. unfold lown. apply mspecR_exI. intros Y.
  eapply mspecR_conseq; [apply (H (Y ++ X) p)| |].
  - intros s mo Ho. eapply Hperm; [|exact Ho]. apply Permutation_sym, Permutation_middle.
  - intros a s mo Ho. exists Y. exact Ho.
Qed.
End LeakR.

Section TargetSafeR.
Context {St ptr : Type}.
Variable za : zapiC.
Hypothesis ZOK : zapiC_ok za.
Hypothesis NoCk : forall d k, harness_outC za d <> HC_exit k.
Variable raw_malloc : Z -> Monad.M St (option ptr).
Variable raw_free : ptr -> Monad.M St unit.
Variable get_so : St -> stdout_st.
Variable set_so : stdout_st -> St -> St.

Variable own : list ptr -> assn St.

Hypothesis HdmR : forall X n, 0 <= n ->
  mspecR (own X) (raw_malloc n)
         (fun r s mo => match r with Some p => own (p :: X) s mo | None => NMAX <= n /\ own X s mo end).
Hypothesis Hdf : forall X p, mspecR (own (p :: X)) (raw_free p) (fun _ => own X).
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.
Hypothesis Hout : forall X, mspecR (own X) (stdout_vprintf get_so set_so pieces_emit_0) (fun _ => own X).

Let ops : target_ops (Monad.M St) ptr := Target.ops raw_malloc raw_free get_so set_so.
Let errp : list (list Z) -> Monad.M St unit := Target.err_pieces.
Let cbx : forall A : Type, Monad.M St A := Target.cb_exit get_so set_so.

Ltac red_ops := cbn [ret bind unreachable lib_malloc lib_free out_stderr out_stdout msg_store out_stderr_fw ops Target.ops lib_free_opt].

Lemma mspecR_ret_ops {A} (a : A) (P : assn St) (Q : A -> assn St) :
  (forall s mo, P s mo -> Q a s mo) -> mspecR P (ret ops a) Q.
Proof. intros H. red_ops. apply mspecR_ret. exact H. Qed.

Lemma mspecR_bind_ops {A B} (m : Monad.M St A) (f : A -> Monad.M St B) P Q1 Q :
  mspecR P m Q1 -> (forall a, mspecR (Q1 a) (f a) Q) -> mspecR P (bind ops m f) Q.
Proof. intros H1 H2. red_ops. eapply mspecR_bind; eauto. Qed.

(** On these runs an allocation below [NMAX] always succeeds. *)
Lemma malloc_opsR : forall X n, 0 <= n < NMAX ->
  mspecR (own X) (lib_malloc ops n) (fun r s mo => match r with Some _ => own (optl r ++ X) s mo | None => False end).
Proof.
  intros X n Hn. red_ops. eapply mspecR_post; [apply (HdmR X n (proj1 Hn))|].
  intros [p|] s mo H; cbn [optl app]; [exact H | destruct H as [H _]; lia].
Qed.

Lemma free_opsR : forall X p, mspecR (own (optl p ++ X)) (lib_free ops p) (fun _ => own X).
Proof. intros X [p|]; red_ops; cbn [optl app]; [apply Hdf| apply mspecR_ret; auto]. Qed.

Lemma zsizesR : 0 <= zc_dstate za < NMAX /\ 0 <= zc_dwin za < NMAX /\ 0 <= zc_dprev za < NMAX
                /\ 0 <= zc_dhead za < NMAX /\ 0 <= zc_dpend za < NMAX /\ 0 <= zc_isize za < NMAX
                /\ 0 <= zc_wsize za < NMAX.
Proof.
  ltac2:(KReplay.run1 (kr_t_TargetSafeR ()) [] "p%1p%2p'2g0000p,2zap,3ZOKO2g001IS10g001jS11Q11g002HS12g002cS13g003?S14f0O2S15g003]S16f0g0049S17g004WS18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18g005<S19O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1:O2S1;O2i201npB0120S1<g005aS1=Q11g006AS1>p,2zaO1Q1=Q11g007VS1?p,2zaO1Q1=Q11g008iS1@p,2zaO1Q1=Q11g00:=S1Ap,2zaO1Q1=Q11g00;QS1Bp,2zaO1Q1=Q11g00<eS1Cp,2zaO1Q1=Q11g00>9S1Dp,2zaO1g00?MS1EQ11O1O3S1FO3S1GO3S1HO3S1IO3S1JO3S1KO3S1LO3Q10Q11Q1<g00?mS1Mg00@GS1NQ11O1f1Q1LO3Q12Q12Q16Q14Q1>p,2zaO1O2S1OQ13Q1>p,2zaO1g00@gQ17Q18Q19O1O1S1PQ17Q18g00ADS1QQ1QQ1QQ1QQ19O1O1O1O1O1S1RO1S1SO2S1TO2S1UO2S1VQ12Q12Q16Q14Q1?p,2zaO1O2S1WQ13Q1?p,2zaO1Q1TO2S1XO2S1YQ12Q12Q16Q14Q1@p,2zaO1O2S1ZQ13Q1@p,2zaO1Q1TO2S1[O2S1\Q12Q12Q16Q14Q1Ap,2zaO1O2S1]Q13Q1Ap,2zaO1Q1TO2S1^O2S1_Q12Q12Q16Q14Q1Bp,2zaO1O2S1`Q13Q1Bp,2zaO1Q1TO2S1aO2S1bQ12Q12Q16Q14Q1Cp,2zaO1O2S1cQ13Q1Cp,2zaO1Q1TO2S1dO2S1eQ12Q16Q14Q1Dp,2zaO1O2S1fQ13Q1Dp,2zaO1Q1TO2S1gO2S1hO2S1iO2S1jO2S1kO2S1lO2S1mO2S1npB1000f0Q1MQ1NQ11O1Q1EQ11O1Q1LO3S1oQ1og00AiS1pQ1NQ11O1Q1EQ11O1Q1NQ11O1Q1NQ11p-0f0g00BES1qg00BaS1ri211ln10112100020020000000i221epB0122S1sg00C>S1tQ1Lf0O6Q1rg00CZQ1nf0O2S1ui232H1pB2123i242H0pB0124f0O1pB0124Q11Q1NQ11O1Q12Q13Q14f1O2Q16f1Q1:O2O2S1vQ10Q11Q1<f1O3S1wQ1MQ1NQ11O1Q1=Q11f3f2O3S1xQ1LO3Q1MQ1NQ11O1Q1=Q11f4f3O3S1yQ1LO3g00D9S1zQ1NQ11O1Q1NQ11O1Q1NQ11O1Q1NQ11Q1NQ11O1f0f5f0i251zn10112100020020125121pB0122S1{Q1=Q11f5f4O3S1|Q1Lf0O6Q1MQ1NQ11O1f4Q1KO3Q1zQ1NQ11O1Q11Q1NQ11O1Q1NQ11Q11f0f7f1n10112100020020125121pB0122S1}Q1=Q11f6f5O3S1~Q1Lf1O6Q1MQ11f6Q1>p,2zaO1O3Q1MQ11f7Q1>p,2zaO1O3f0Q1MQ11f8Q1>p,2zaO1O3g00DVS20Q11Q1>p,2zaO1Q11Q1MQ1NQ11O1f9Q1KO3S21Q1vQ10Q11Q1<f;O3Q1ni262HbpB1126S22i272HapB1127pB1000pB0125Q1MQ1NQ11O1f8Q1KO3f0Q21Q20Q1NQ11O1Q1KQ1NQ11O1Q12Q13Q14Q1>p,2zaO1O2S23Q16Q1>p,2zaO1Q1:O2S24O2S25Q1wQ1npB1126S26pB1127pB0121Q25Q10Q11Q1<Q1KO3Q10Q11Q1<Q1MQ1NQ11O1f1Q1KO3Q1npB1000f0Q1MQ1NQ11O1Q1EQ11O1Q1KO3S27Q27Q1pQ1NQ11O1Q1EQ11O1Q1sQ1tQ1Kf0O6Q1rQ1upB2123pB0124f0O1pB0124Q11Q1NQ11O1Q1vQ1wQ1MQ1NQ11O1Q1xQ1KO3Q1MQ1NQ11O1Q1yQ1KO3Q1zQ1NQ11O1Q1NQ11O1Q1{Q1|Q1Kf0O6Q1MQ1NQ11O1f4Q1JO3Q1zQ1NQ11O1Q11Q1}Q1~Q1Kf1O6Q1MQ11f6Q1?p,2zaO1O3Q1MQ11f7Q1?p,2zaO1O3f0Q1MQ11f8Q1?p,2zaO1O3Q20Q11Q1?p,2zaO1Q11Q1MQ1NQ11O1f9Q1JO3S28Q1vQ22i283Ha0pB1128pB1000pB0125Q1MQ1NQ11O1f8Q1JO3f0Q28Q20Q1NQ11O1Q1JQ1NQ11O1Q12Q13Q14Q1?p,2zaO1O2S29Q16Q1?p,2zaO1Q1:O2S2:O2S2;Q26pB1128pB0121Q2;Q10Q11Q1<Q1JO3Q10Q11Q1<Q1MQ1NQ11O1f1Q1JO3Q1npB1000f0Q1MQ1NQ11O1Q1EQ11O1Q1JO3S2<Q2<Q1pQ1NQ11O1Q1EQ11O1Q1sQ1tQ1Jf0O6Q1rQ1upB2123pB0124f0O1pB0124Q11Q1NQ11O1Q1vQ1wQ1MQ1NQ11O1Q1xQ1JO3Q1MQ1NQ11O1Q1yQ1JO3Q1zQ1NQ11O1Q1NQ11O1Q1{Q1|Q1Jf0O6Q1MQ1NQ11O1f4Q1IO3Q1zQ1NQ11O1Q11Q1}Q1~Q1Jf1O6Q1MQ11f6Q1@p,2zaO1O3Q1MQ11f7Q1@p,2zaO1O3f0Q1MQ11f8Q1@p,2zaO1O3Q20Q11Q1@p,2zaO1Q11Q1MQ1NQ11O1f9Q1IO3S2=Q1vQ22i293Ha1pB1129pB1000pB0125Q1MQ1NQ11O1f8Q1IO3f0Q2=Q20Q1NQ11O1Q1IQ1NQ11O1Q12Q13Q14Q1@p,2zaO1O2S2>Q16Q1@p,2zaO1Q1:O2S2?O2S2@Q26pB1129pB0121Q2@Q10Q11Q1<Q1IO3Q10Q11Q1<Q1MQ1NQ11O1f1Q1IO3Q1npB1000f0Q1MQ1NQ11O1Q1EQ11O1Q1IO3S2AQ2AQ1pQ1NQ11O1Q1EQ11O1Q1sQ1tQ1If0O6Q1rQ1upB2123pB0124f0O1pB0124Q11Q1NQ11O1Q1vQ1wQ1MQ1NQ11O1Q1xQ1IO3Q1MQ1NQ11O1Q1yQ1IO3Q1zQ1NQ11O1Q1NQ11O1Q1{Q1|Q1If0O6Q1MQ1NQ11O1f4Q1HO3Q1zQ1NQ11O1Q11Q1}Q1~Q1If1O6Q1MQ11f6Q1Ap,2zaO1O3Q1MQ11f7Q1Ap,2zaO1O3f0Q1MQ11f8Q1Ap,2zaO1O3Q20Q11Q1Ap,2zaO1Q11Q1MQ1NQ11O1f9Q1HO3S2BQ1vQ22i2:3Ha2pB112:pB1000pB0125Q1MQ1NQ11O1f8Q1HO3f0Q2BQ20Q1NQ11O1Q1HQ1NQ11O1Q12Q13Q14Q1Ap,2zaO1O2S2CQ16Q1Ap,2zaO1Q1:O2S2DO2S2EQ26pB112:pB0121Q2EQ10Q11Q1<Q1HO3Q10Q11Q1<Q1MQ1NQ11O1f1Q1HO3Q1npB1000f0Q1MQ1NQ11O1Q1EQ11O1Q1HO3S2FQ2FQ1pQ1NQ11O1Q1EQ11O1Q1sQ1tQ1Hf0O6Q1rQ1upB2123pB0124f0O1pB0124Q11Q1NQ11O1Q1vQ1wQ1MQ1NQ11O1Q1xQ1HO3Q1MQ1NQ11O1Q1yQ1HO3Q1zQ1NQ11O1Q1NQ11O1Q1{Q1|Q1Hf0O6Q1MQ1NQ11O1f4Q1GO3Q1zQ1NQ11O1Q11Q1}Q1~Q1Hf1O6Q1MQ11f6Q1Bp,2zaO1O3Q1MQ11f7Q1Bp,2zaO1O3f0Q1MQ11f8Q1Bp,2zaO1O3Q20Q11Q1Bp,2zaO1Q11Q1MQ1NQ11O1f9Q1GO3S2GQ1vQ22i2;3Ha3pB112;pB1000pB0125Q1MQ1NQ11O1f8Q1GO3f0Q2GQ20Q1NQ11O1Q1GQ1NQ11O1Q12Q13Q14Q1Bp,2zaO1O2S2HQ16Q1Bp,2zaO1Q1:O2S2IO2S2JQ26pB112;pB0121Q2JQ10Q11Q1<Q1GO3Q10Q11Q1<Q1MQ1NQ11O1f1Q1GO3Q1npB1000f0Q1MQ1NQ11O1Q1EQ11O1Q1GO3S2KQ2KQ1pQ1NQ11O1Q1EQ11O1Q1sQ1tQ1Gf0O6Q1rQ1upB2123pB0124f0O1pB0124Q11Q1NQ11O1Q1vQ1wQ1MQ1NQ11O1Q1xQ1GO3Q1MQ1NQ11O1Q1yQ1GO3Q1zQ1NQ11O1Q1NQ11O1Q1{Q1|Q1Gf0O6Q1MQ1NQ11O1f4Q1FO3Q1zQ1NQ11O1Q11Q1}Q1~Q1Gf1O6Q1MQ11f6Q1Cp,2zaO1O3Q1MQ11f7Q1Cp,2zaO1O3f0Q1MQ11f8Q1Cp,2zaO1O3Q20Q11Q1Cp,2zaO1Q11Q1MQ1NQ11O1f9Q1FO3S2LQ1vQ22i2<3Ha4pB112<pB1000pB0125Q1MQ1NQ11O1f8Q1FO3f0Q2LQ20Q1NQ11O1Q1FQ1NQ11O1Q12Q13Q14Q1Cp,2zaO1O2S2MQ16Q1Cp,2zaO1Q1:O2S2NO2S2OQ26pB112<pB0121Q2OQ10Q11Q1<Q1FO3Q10Q11Q1<Q1MQ1NQ11O1f1Q1FO3Q1npB1000f0Q1MQ1NQ11O1Q1EQ11O1Q1FO3S2PQ2PQ1pQ1NQ11O1Q1EQ11O1Q1sQ1tQ1Ff0O6Q1rQ1upB2123pB0124f0O1pB0124Q11Q1NQ11O1Q1vQ1wQ1MQ1NQ11O1Q1xQ1FO3Q1MQ1NQ11O1Q1yQ1FO3Q1zQ1NQ11O1Q1NQ11O1Q1{Q1|Q1Ff0O6Q1MQ1NQ11O1f4Q1EQ11O1O3Q1zQ1NQ11O1Q11Q1}Q1~Q1Ff1O6Q1MQ11f6Q1Dp,2zaO1O3Q1MQ11f7Q1Dp,2zaO1O3f0Q1MQ11f8Q1Dp,2zaO1O3Q20Q11Q1Dp,2zaO1Q11Q1MQ1NQ11O1f9Q1EQ11O1O3S2QQ1vQ22i2=3Ha5pB112=pB1000pB0125Q1MQ1NQ11O1f8Q1EQ11O1O3f0Q2QQ20Q1NQ11O1Q1EQ11O1Q1NQ11O1Q12Q13Q14Q1Dp,2zaO1O2S2RQ16Q1Dp,2zaO1Q1:O2S2SO2S2TQ26pB112=pB0121Q2TQ10Q11Q1<Q1EQ11O1O3g00E4S2UQ1VQ1mQ2UQ1OQ1Up-0Q11Q1Eg00EOS2VO1Q1NQ2VO1g00F;Q11f1O2S2Wg00FYS2XQ11O1g00G7S2Yg00G[S2ZQ11O1g00HFS2[g00HeS2\Q2\g00IES2]g00IeS2^Q2ZQ11O1Q2[Q2\Q2\Q2]g00JIS2_Q2ZQ11O1Q2[Q2\Q2\Q2]g00JmS2`Q11g00KXS2aQ11Q14O2S2bg00L;S2cg00LbQ11Q19O2S2dO4g00MES2eO7g00MeQ2ZQ11O1Q2[Q2\Q2\Q2]f3O6S2fO7g00NIS2gQ2\O1Q2_Q2ZQ11O1Q2[Q2\Q2\Q2]Q2`Q11Q2bg00NkS2hQ2dO4Q2eO7O8g00ORQ2ZQ11O1Q2]O2S2ig00P4f0f2g00PfS2jg00Q@S2kg00Q`S2lO2Q1MQ2kg00R@f0f2O2Q2lO3dg00RlQ11Q14f1O3O4S2mi2>4__ffpB212>i2?8__varmappB212?i2@5__witpB212@i2A4__x1pB012Ai2B4__p1pB012BS2np-0Q11Q12Q15f1O2Q16Q14f1O2pB1000pB112ApB112BS2of0Q24Q1>p,2zaO1p+01_O3i2C7__arithpB212Cg00SKQ1PQ1SO2S2pQ13Q14Q1PO2S2qQ16Q14Q1SO2Q13Q14Q1TO2pB1000S2rpB1000S2sQ16Q14Q1PO2S2tQ1qg00T3Q1PQ1Sf1O3pB0000pB0127S2uQ2tQ1qQ16Q14Q1TO2pB1000pB1127S2vf1Q2jg00TWg00U=Q14Q1PO2O2Q2qeO1S2wQ2rp-0Q11Q1EQ2VO1Q1NQ2VO1Q2WQ2XQ11O1Q2YQ2ZQ11O1Q2[Q2\Q2\Q2]Q2^Q2ZQ11O1Q2[Q2\Q2\Q2]Q2fQ2_Q2ZQ11O1Q2[Q2\Q2\Q2]Q2`Q11Q2dQ2hQ2aQ11Q1:O2O4Q2eO7O7Q2gQ2\O1Q2_Q2ZQ11O1Q2[Q2\Q2\Q2]Q2`Q11Q2dQ2cg00U^Q11Q2aQ11Q1PO2g00VAQ1RO1O3O4Q2eO7O8Q2iQ2mpB212>pB212?pB212@pB012ApB012BS2xp-0Q11Q12f1Q1;O2Q13f1Q1TO2pB1000pB112ApB112BS2yf0Q23Q1>p,2zaO1p+01bO3pB212Ci2D6__sat7pB212Di2E6__sat6pB212EpB212DO4Q2UQ1YQ1lQ2UQ1WQ1XQ2nQ2of0Q2:Q1?p,2zaO1p+01MO3pB212CQ2pQ2sQ2uQ2vQ2wQ2rQ2xQ2yf0Q29Q1?p,2zaO1p+01PO3pB212CpB212DpB212EpB212DO4Q2UQ1\Q1kQ2UQ1ZQ1[Q2nQ2of0Q2?Q1@p,2zaO1fzO3pB212CQ2pQ2sQ2uQ2vQ2wQ2rQ2xQ2yf0Q2>Q1@p,2zaO1f}O3pB212CpB212DpB212EpB212DO4Q2UQ1_Q1jQ2UQ1]Q1^Q2nQ2of0Q2DQ1Ap,2zaO1fhO3pB212CQ2pQ2sQ2uQ2vQ2wQ2rQ2xQ2yf0Q2CQ1Ap,2zaO1fkO3pB212CpB212DpB212EpB212DO4Q2UQ1bQ1iQ2UQ1`Q1aQ2nQ2of0Q2IQ1Bp,2zaO1fVO3pB212CQ2pQ2sQ2uQ2vQ2wQ2rQ2xQ2yf0Q2HQ1Bp,2zaO1fYO3pB212CpB212DpB212EpB212DO4Q2UQ1eQ1hQ2UQ1cQ1dQ2nQ2of0Q2NQ1Cp,2zaO1fDO3pB212CQ2pQ2sQ2uQ2vQ2wQ2rQ2xQ2yf0Q2MQ1Cp,2zaO1fGO3pB212CpB212DpB212EpB212DO4Q2UQ1fQ1gQ2nQ2of0Q2SQ1Dp,2zaO1f2O3pB212CQ2pQ2sQ2uQ2vQ2wQ2rQ2xQ2yf0Q2RQ1Dp,2zaO1f5O3pB212CpB212DpB212EpB212DO4O4O4O4O4O4O4pB0126pB012=f:f0O6i2F2H2pB212FpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB012=pB0121i2G1xpB012Gf3f2f1f0O4n20021210000102014112G121000000Q1NQ11O1Q1MQ1NQ11O1f0Q1FO3Q1npB1000pB0121Q1FO1f0Q2jQ1NQ11O1Q1FO2O1pB2124pB0126pB012<f:f0O6pB212FpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB012<pB0121pB012Gf3f2f1f0O4n20021210000102014112G121000000Q1NQ11O1Q1MQ1NQ11O1f0Q1GO3Q1npB1000pB0121Q1GO1f0Q2jQ1NQ11O1Q1GO2O1pB2124pB0126pB012;f:f0O6pB212FpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB012;pB0121pB012Gf3f2f1f0O4n20021210000102014112G121000000Q1NQ11O1Q1MQ1NQ11O1f0Q1HO3Q1npB1000pB0121Q1HO1f0Q2jQ1NQ11O1Q1HO2O1pB2124pB0126pB012:f:f0O6pB212FpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB012:pB0121pB012Gf3f2f1f0O4n20021210000102014112G121000000Q1NQ11O1Q1MQ1NQ11O1f0Q1IO3Q1npB1000pB0121Q1IO1f0Q2jQ1NQ11O1Q1IO2O1pB2124pB0126pB0129f:f0O6pB212FpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB0129pB0121pB012Gf3f2f1f0O4n20021210000102014112G121000000Q1NQ11O1Q1MQ1NQ11O1f0Q1JO3Q1npB1000pB0121Q1JO1f0Q2jQ1NQ11O1Q1JO2O1pB2124pB0126pB0128f:f0O6pB212FpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB0128pB0121pB012Gf3f2f1f0O4n20021210000102014112G121000000Q1NQ11O1Q1MQ1NQ11O1f0Q1KO3Q1npB1000pB0121Q1KO1f0Q2jQ1NQ11O1Q1KO2O1pB2124pB0126pB0127f:f0O6pB212FpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB0127pB0121pB012Gf3f2f1f0O4n20021210000102014112G121000000Q1NQ11O1Q1MQ1NQ11O1f0Q1LO3Q1npB1000pB0121Q1LO1f0Q2jQ1NQ11O1Q1LO2O1pB2124Q12Q12Q1OQ13Q1>p,2zaO1g00V_S2zO2O2Q12Q12Q1WQ13Q1?p,2zaO1Q2zO2O2Q12Q12Q1ZQ13Q1@p,2zaO1Q2zO2O2Q12Q12Q1]Q13Q1Ap,2zaO1Q2zO2O2Q12Q12Q1`Q13Q1Bp,2zaO1Q2zO2O2Q12Q12Q1cQ13Q1Cp,2zaO1Q2zO2O2Q12Q1fQ13Q1Dp,2zaO1Q2zO2O2O2O2O2O2O2O2ei2H1HpB212Ho").
Qed.

Lemma deflate_init_R : forall X,
  mspecR (own X) (deflate_initC ops za)
         (fun r => match r with Some b => own (blk5 b ++ X) | None => fun _ _ => False end).
Proof.
  intros X. destruct zsizesR as (H1 & H2 & H3 & H4 & H5 & _). unfold deflate_initC.
  eapply mspecR_bind_ops; [apply malloc_opsR; exact H1|]. intros [sp|]; cbn [optl app];
    [| intros s mo []].
  eapply mspecR_bind_ops; [apply malloc_opsR; exact H2|]. intros [wp|];
    [| intros s mo []].
  eapply mspecR_bind_ops; [apply malloc_opsR; exact H3|]. intros [pp|];
    [| intros s mo []].
  eapply mspecR_bind_ops; [apply malloc_opsR; exact H4|]. intros [hp|];
    [| intros s mo []].
  eapply mspecR_bind_ops; [apply malloc_opsR; exact H5|]. intros [bp|];
    [| intros s mo []].
  apply mspecR_ret_ops. intros s mo H. exact H.
Qed.

Lemma deflate_end_R : forall X b, mspecR (own (blk5 b ++ X)) (deflate_endC ops b) (fun _ => own X).
Proof.
  intros X [[[[sp wp] pp] hp] bp]. unfold deflate_endC, blk5.
  eapply mspecR_bind_ops; [apply (free_opsR _ (Some bp))|]. intro.
  eapply mspecR_bind_ops; [apply (free_opsR _ (Some hp))|]. intro.
  eapply mspecR_bind_ops; [apply (free_opsR _ (Some pp))|]. intro.
  eapply mspecR_bind_ops; [apply (free_opsR _ (Some wp))|]. intro.
  apply (free_opsR X (Some sp)).
Qed.

(** compress2 computes [c2_pure]. *)
Lemma compress2_R : forall X N src level, 0 <= N <= ZBC_MAX -> zlength src <= ZBC_MAX ->
  Forall (fun b => 0 <= b < 256) src -> 0 <= level <= 9 ->
  mspecR (own X) (compress2M ops za N src level)
         (fun r s mo => own X s mo /\ c2_pure za N src level = Some r).
Proof.
  intros X N src level HN Hs Hb Hl. unfold compress2M.
  eapply mspecR_bind_ops; [apply deflate_init_R|]. intros [b|]; [| intros s mo []].
  pose proof (zo_c2C za ZOK N src level HN Hs Hb Hl) as NS.
  destruct (c2_pure za N src level) as [[[out tout] rc]|] eqn:EC; [| exfalso; exact (NS eq_refl)].
  eapply mspecR_bind_ops; [apply deflate_end_R|]. intro.
  apply mspecR_ret_ops. intros s mo H. split; [exact H| reflexivity].
Qed.

(** The inflate loop runs [u2_stepP true] (the window allocation never fails) until [u2_after] answers. *)
Lemma u2_loop_R : forall n x w X, u2_after za n x <> None ->
  mspecR (own (optl w ++ X)) (u2_loopM ops za n x w)
         (fun r s mo => own (optl (snd r) ++ X) s mo /\ u2_after za n x = Some (fst r)).
Proof.
  destruct zsizesR as (_ & _ & _ & _ & _ & _ & HW).
  induction n as [|f IH]; intros x w X NS; [exfalso; apply NS; reflexivity|].
  rewrite u2_after_S in NS. cbn [u2_loopM].
  assert (GRANTED : forall w0, mspecR (own (optl w0 ++ X))
             match u2_stepP za true x with
             | inl x' => u2_loopM ops za f x' w0
             | inr (Some (x', err)) => ret ops (x', err, w0)
             | inr None => unreachable ops
             end
             (fun r s mo => own (optl (snd r) ++ X) s mo
                            /\ match u2_stepP za true x with inl x' => u2_after za f x' | inr r => r end = Some (fst r))).
  { intros w0. destruct (u2_stepP za true x) as [x'|[[x' err]|]].
    - apply IH. exact NS.
    - apply mspecR_ret_ops. intros s mo H. split; [exact H| reflexivity].
    - exfalso. exact (NS eq_refl). }
  rewrite u2_after_S.
  destruct (u2_wants za x && match w with Some _ => false | None => true end) eqn:EW.
  - apply andb_true_iff in EW. destruct EW as [_ Ew]. destruct w as [q|]; [discriminate Ew|]. cbn [optl app].
    eapply mspecR_bind_ops; [apply malloc_opsR; exact HW|].
    intros [p|]; [| intros s mo []].
    exact (GRANTED (Some p)).
  - apply (mspecR_bind_ops _ _ _ (fun _ => own (optl w ++ X))); [apply mspecR_ret_ops; intros s mo H; exact H|].
    intros r. exact (GRANTED w).
Qed.

(** uncompress2 computes [u2_pure]. *)
Lemma uncompress2_R : forall X dlen src, 0 < dlen <= ZBC_MAX -> zlength src <= ZBC_MAX ->
  Forall (fun b => 0 <= b < 256) src ->
  mspecR (own X) (uncompress2M ops za dlen src)
         (fun r s mo => own X s mo /\ u2_pure za dlen src = Some r).
Proof.
  intros X dlen src Hd Hs Hb. destruct zsizesR as (_ & _ & _ & _ & _ & HI & _). unfold uncompress2M.
  eapply mspecR_bind_ops; [apply malloc_opsR; exact HI|].
  intros [sp|]; [| intros s mo []]. cbn [optl app].
  pose proof (zo_u2C za ZOK dlen src Hd Hs Hb) as NS. unfold u2_pure in NS |- *. rewrite u2_loop_after in NS |- *.
  eapply mspecR_bind_ops.
  { apply (u2_loop_R _ _ None (sp :: X)). intros E. rewrite E in NS. exact (NS eq_refl). }
  intros [[x err] w]. apply mspecR_pure. cbn [fst snd]. intros EA. rewrite EA.
  destruct (u2_result za dlen x err) as [[out tout] rc] eqn:ER.
  eapply mspecR_bind_ops; [apply free_opsR|]. intro.
  eapply mspecR_bind_ops; [apply (free_opsR X (Some sp))|]. intro.
  apply mspecR_ret_ops. intros s mo H. split; [exact H| reflexivity].
Qed.

Lemma check_decompress_R : forall X data n cl cm flags, 0 < cl <= ZBC_MAX -> 0 <= n -> n + 2 <= ZBC_MAX ->
  zlength data = n -> Forall (fun b => 0 <= b < 256) data ->
  mspecR (own X) (check_decompressM ops za data n cl cm flags) (fun _ => own X).
Proof.
  intros X data n cl cm flags Hcl Hn Hn2 Hlen Hb. unfold check_decompressM.
  eapply mspecR_bind_ops; [apply malloc_opsR; unfold ZBC_MAX, ZC_MAX, NMAX in *; lia|].
  intros [kp|]; [| intros s mo []]. cbn [optl app].
  destruct (zhdr_bytes_ok cm flags) as [HB2 HL2].
  eapply mspecR_bind_ops.
  { eapply mspecR_post; [apply (uncompress2_R (kp :: X) cl _ Hcl)|].
    - unfold zlength in *. rewrite length_app. unfold zlength in HL2. lia.
    - apply Forall_app. split; [exact HB2| exact Hb].
    - intros r s mo [H _]. exact H. }
  intro. apply (free_opsR X (Some kp)).
Qed.

(** The two failed checks are exactly the inputs on which the pure harness exits. *)
Lemma harness_outC_ck1 : forall d cout clen rc1 uout ulen rc2,
  (zlength d <? ZC_MIN) || (ZC_MAX <? zlength d) = false ->
  c2_pure za (zc_bound za (zlength d - 3)) (zdrop 3 (norm8 d)) (sel_level (norm8 d)) = Some (cout, clen, rc1) ->
  u2_pure za (zlength d - 3) (norm8 cout) = Some (uout, ulen, rc2) ->
  negb (zlength d - 3 =? ulen) = true ->
  harness_outC za d = HC_exit CK1.
Proof.
  intros d cout clen rc1 uout ulen rc2 ER EC EU B1.
  unfold harness_outC, check_level_pure. cbv beta zeta. rewrite ER, EC. cbv beta iota. rewrite EU. cbv beta iota.
  rewrite B1. reflexivity.
Qed.

Lemma harness_outC_ck2 : forall d cout clen rc1 uout ulen rc2,
  (zlength d <? ZC_MIN) || (ZC_MAX <? zlength d) = false ->
  c2_pure za (zc_bound za (zlength d - 3)) (zdrop 3 (norm8 d)) (sel_level (norm8 d)) = Some (cout, clen, rc1) ->
  u2_pure za (zlength d - 3) (norm8 cout) = Some (uout, ulen, rc2) ->
  negb (zlength d - 3 =? ulen) = false ->
  negb (zlist_eqb (zdrop 3 (norm8 d)) (norm8 (bufC uout (zlength d - 3)))) = true ->
  harness_outC za d = HC_exit CK2.
Proof.
  intros d cout clen rc1 uout ulen rc2 ER EC EU B1 B2.
  unfold harness_outC, check_level_pure. cbv beta zeta. rewrite ER, EC. cbv beta iota. rewrite EU. cbv beta iota.
  rewrite B1, B2. reflexivity.
Qed.

(** One harness call: the two checks never fire, because the values they test are [harness_outC]'s. *)
Lemma fuzz_one_R : forall d X,
  mspecR (own X) (fuzz_oneC ops errp cbx za d) (fun r s mo => own X s mo /\ r = 0).
Proof.
  intros d X. unfold fuzz_oneC.
  destruct ((zlength d <? ZC_MIN) || (ZC_MAX <? zlength d)) eqn:ER; [apply mspecR_ret_ops; auto|].
  pose proof ER as ER0.
  apply orb_false_iff in ER. destruct ER as [E1 E2]. apply Z.ltb_ge in E1, E2. unfold ZC_MIN, ZC_MAX in E1, E2.
  set (d8 := norm8 d). set (data := zdrop 3 d8). set (n := zlength d - 3). set (cl := zc_bound za n).
  assert (Hn : 1 <= n <= ZC_MAX) by (unfold ZC_MAX; lia).
  pose proof (zo_boundC za ZOK n Hn) as HB. fold cl in HB.
  assert (Hdata : zlength data = n) by (subst data d8 n; rewrite zlength_zdrop; [rewrite norm8_length; reflexivity | rewrite norm8_length; lia]).
  assert (Hbytes : Forall (fun b => 0 <= b < 256) data) by (subst data; unfold zdrop; apply Forall_skipn_Z; apply norm8_bytes).
  unfold ZBC_MAX in *. unfold ZC_MAX in *.
  eapply mspecR_bind_ops; [apply malloc_opsR; unfold NMAX; lia|].
  intros [cp|]; [| intros s mo []]. cbn [optl app].
  eapply mspecR_bind_ops; [apply malloc_opsR; unfold NMAX; lia|].
  intros [up|]; [| intros s mo []]. cbn [optl app].
  eapply mspecR_bind_ops; [apply (compress2_R _ cl data (sel_level d8)); [unfold ZBC_MAX, ZC_MAX; lia | unfold ZBC_MAX, ZC_MAX; lia | exact Hbytes | apply sel_level_range]|].
  intros [[cout clen] crc]. apply mspecR_pure. cbn [fst snd]. intros EC.
  destruct (c2_pure_post za cl data (sel_level d8) cout clen crc EC) as [Hcl1 Hcl2].
  (* oss-fuzz #16582: on Z_MEM_ERROR from compress2 or uncompress the harness goes straight to check_decompress; the
     same tail ends the path where both checks pass. *)
  lazymatch goal with |- mspecR ?P (if _ then ?TL else _) ?Q => assert (TAIL : mspecR P TL Q) end.
  { eapply mspecR_bind_ops; [apply (check_decompress_R _ data n cl); [unfold ZBC_MAX, ZC_MAX; lia | lia | unfold ZBC_MAX, ZC_MAX; lia | exact Hdata | exact Hbytes]|]. intro.
    eapply mspecR_bind_ops; [eapply mspecR_pre; [apply (free_opsR (up :: X) (Some cp))|]|].
    { intros s mo H. cbn [optl app]. eapply Hperm; [apply perm_swap| exact H]. }
    intro. eapply mspecR_bind_ops; [apply (free_opsR X (Some up))|]. intro.
    apply mspecR_ret_ops. auto. }
  destruct (crc =? Z_MEM_ERROR); [exact TAIL|].
  eapply mspecR_bind_ops; [apply (uncompress2_R _ n (norm8 cout)); [unfold ZBC_MAX, ZC_MAX; lia | rewrite norm8_length; unfold ZBC_MAX, ZC_MAX; lia | apply norm8_bytes]|].
  intros [[uout ulen] urc]. apply mspecR_pure. cbn [fst snd]. intros EU.
  destruct (urc =? Z_MEM_ERROR); [exact TAIL|].
  destruct (negb (n =? ulen)) eqn:B1.
  { exfalso. exact (NoCk d CK1 (harness_outC_ck1 d cout clen crc uout ulen urc ER0 EC EU B1)). }
  destruct (negb (zlist_eqb data (norm8 (bufC uout n)))) eqn:B2.
  { exfalso. exact (NoCk d CK2 (harness_outC_ck2 d cout clen crc uout ulen urc ER0 EC EU B1 B2)). }
  exact TAIL.
Qed.

Lemma run_calls_R : forall d X n rc, rc = 0 ->
  mspecR (own X) (run_callsC ops errp cbx za d n rc) (fun rc' s mo => own X s mo /\ rc' = 0).
Proof.
  intros d X n. induction n as [|n IH]; intros rc Hrc; cbn [run_callsC].
  - apply mspecR_ret_ops. intros s mo H. auto.
  - apply (mspecR_bind_ops _ _ _ (fun r s mo => own X s mo /\ r = 0)); [apply fuzz_one_R|].
    intros rc'. apply mspecR_pure. intros ->.
    apply (mspecR_bind_ops _ _ _ (fun _ => own X)).
    + red_ops. change (pieces_emit_of (Zdecimal 0 ++ [10])) with pieces_emit_0. apply Hout.
    + intro. apply IH. reflexivity.
Qed.

End TargetSafeR.

Theorem target_run_mspecR {St ptr : Type}
  (raw_malloc : Z -> Monad.M St (option ptr)) (raw_free : ptr -> Monad.M St unit)
  (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St) (own : list ptr -> assn St) :
  NoCkFail ->
  (forall X n, 0 <= n -> mspecR (own X) (raw_malloc n)
     (fun r s mo => match r with Some p => own (p :: X) s mo | None => NMAX <= n /\ own X s mo end)) ->
  (forall X p, mspecR (own (p :: X)) (raw_free p) (fun _ => own X)) ->
  (forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo) ->
  (forall X, mspecR (own X) (stdout_vprintf get_so set_so pieces_emit_0) (fun _ => own X)) ->
  forall X cfg payload,
  mspecR (own X) (Target.target_run raw_malloc raw_free get_so set_so cfg payload) (fun _ => own X).
Proof.
  intros NoCk Hdm Hdf Hperm Hout X cfg payload. unfold Target.target_run, ZTargetC.target_runC.
  set (ops := Target.ops raw_malloc raw_free get_so set_so).
  assert (NoCk' : forall d k, harness_outC the_zapiC d <> HC_exit k) by exact NoCk.
  pose proof (@run_calls_R St ptr the_zapiC the_zapiC_ok NoCk' raw_malloc raw_free get_so set_so own Hdm Hdf Hperm Hout) as RC.
  assert (zlen0 : 0 <= zlength payload) by (unfold zlength; lia).
  eapply mspecR_bind with (Q1 := fun a s mo => match a with
                                                | None => own X s mo
                                                | Some None => own X s mo
                                                | Some (Some p) => own (p :: X) s mo
                                                end).
  - destruct (zlength payload =? 0).
    + cbn. apply mspecR_ret. auto.
    + cbn. eapply mspecR_bind; [apply (Hdm X _ zlen0)|].
      intros [p|]; apply mspecR_ret; intros s mo H; [exact H| exact (proj2 H)].
  - intros [[p|]|]; [| |cbn; apply mspecR_ret; auto].
    + cbn -[run_callsC]. eapply mspecR_bind; [apply (RC payload (p :: X)); reflexivity|].
      intros rc. apply (mspecR_bind _ _ _ (fun _ => own X)); [eapply mspecR_pre; [apply Hdf|]; intros s mo H; exact (proj1 H)|].
      intros u. apply mspecR_ret. auto.
    + cbn -[run_callsC]. eapply mspecR_bind; [apply (RC payload X); reflexivity|].
      intros rc. apply (mspecR_bind _ _ _ (fun _ => own X)); [apply mspecR_ret; intros s mo H; exact (proj1 H)|].
      intros u. apply mspecR_ret. auto.
Qed.
