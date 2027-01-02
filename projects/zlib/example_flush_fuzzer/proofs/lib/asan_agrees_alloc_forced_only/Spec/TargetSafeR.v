(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe MSafeR Stdio ZApi ZHarness ZTarget ZApiC ZApiF ZHarnessF ZInstF ZApiOkF ZTargetF Target TargetSafe.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_TargetSafeR () := "C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only4Spec7ZApiOkF9zfo_sizesI47Corelib5Lists7ListDef6Forall00I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only4Spec5ZApiF9zf_dstateC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only4Spec5ZApiF7zf_dwinC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only4Spec5ZApiF8zf_dprevC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only4Spec5ZApiF8zf_dheadC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only4Spec5ZApiF8zf_dpendC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only4Spec5ZApiF8zf_isizeC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only4Spec5ZApiF8zf_wsizeK47Corelib4Init9Datatypes4list01I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4list00C56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums8positive01C47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic4True00I47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indC47Corelib4Init5Logic7f_equalC47Corelib4Init5Logic8eq_ind_rK47Corelib4Init5Logic3and01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegI47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only4Spec;TargetSafeR4NMAX".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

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

(** The stderr lines CHECK_ERR prints are short (large's Spec/ProgDetTarget, the same three lemmas). *)
Lemma zlen_appF {A} (l1 l2 : list A) : zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. unfold zlength. rewrite length_app. lia. Qed.

Lemma dec_digits_n_len' : forall fuel n acc, zlength (dec_digits_n fuel n acc) <= Z.of_nat fuel + zlength acc.
Proof.
  induction fuel as [|f IH]; intros n acc; cbn [dec_digits_n]; [lia|].
  destruct (n <? 10); [unfold zlength; cbn [length]; lia|].
  etransitivity; [apply IH|]. unfold zlength. cbn [length]. lia.
Qed.

Lemma Zdecimal_short : forall n, zlength (Zdecimal n) <= 64.
Proof. intros n. unfold Zdecimal. pose proof (dec_digits_n_len' 64 n []) as L. unfold zlength in *. cbn [length] in *. lia. Qed.

Lemma msg_err_short : forall what rc, zlength what < 2^32 -> zlength (msg_err what rc) < 2^61.
Proof.
  intros what rc Hw. unfold msg_err. rewrite !zlen_appF. unfold Zsdecimal.
  assert (zlength (if rc <? 0 then 45 :: Zdecimal (- rc) else Zdecimal rc) <= 65).
  { destruct (rc <? 0); [pose proof (Zdecimal_short (- rc)); unfold zlength in *; cbn [length]; lia| pose proof (Zdecimal_short rc); lia]. }
  change (zlength (str " error: "%string)) with 8. change (zlength [10]) with 1. lia.
Qed.

(** The names CHECK_ERR prints, and the constant line, are short. *)
Ltac wshort := vm_compute; reflexivity.

Section TargetSafeRF.
Context {St ptr : Type}.
Variable za : zapiF.
Hypothesis ZOK : zapiF_ok za.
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
(* flush's three: a block may be dropped (a CHECK_ERR return skips frees), and the harness prints on stderr *)
Hypothesis Hleak : forall p X s mo, own (p :: X) s mo -> own X s mo.
Hypothesis HerrR : forall X bs, zlength bs < 2^62 -> mspecR (own X) (stderr_fprintf (St:=St) [bs]) (fun _ => own X).
Hypothesis HfwR : forall X bs, zlength bs < 2^62 -> mspecR (own X) (stderr_fwrite (St:=St) bs) (fun _ => own X).
Hypothesis Hout : forall X, mspecR (own X) (stdout_vprintf get_so set_so pieces_emit_0) (fun _ => own X).

Let ops : target_ops (Monad.M St) ptr := Target.ops raw_malloc raw_free get_so set_so.

Ltac red_ops := cbn [ret bind unreachable lib_malloc lib_free out_stderr out_stdout msg_store out_stderr_fw ops Target.ops lib_free_opt].
Ltac simp := cbv beta iota.
Ltac dif := match goal with |- mspecR _ (if ?b then _ else _) _ => destruct b end; simp.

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

(** Dropping blocks: a CHECK_ERR return leaves them allocated. *)
Lemma own_leak_list : forall L X s mo, own (L ++ X) s mo -> own X s mo.
Proof. induction L as [|p L IH]; intros X s mo H; [exact H|]. apply IH. eapply Hleak. exact H. Qed.

Lemma leak_pre {A} (m : Monad.M St A) (L X : list ptr) (Q : A -> assn St) :
  mspecR (own X) m Q -> mspecR (own (L ++ X)) m Q.
Proof. intros H. eapply mspecR_pre; [exact H|]. intros s mo Ho. exact (own_leak_list L X s mo Ho). Qed.

Lemma err_R : forall X what rc, zlength what < 2^32 ->
  mspecR (own X) (out_stderr ops (msg_err what rc)) (fun _ => own X).
Proof. intros X what rc Hw. red_ops. apply HerrR. pose proof (msg_err_short what rc Hw). lia. Qed.

Lemma fw_R : forall X bs, zlength bs < 2^62 -> mspecR (own X) (out_stderr_fw ops bs) (fun _ => own X).
Proof. intros X bs Hb. red_ops. apply HfwR. exact Hb. Qed.

Lemma zsizesR : 0 <= zf_dstate za < NMAX /\ 0 <= zf_dwin za < NMAX /\ 0 <= zf_dprev za < NMAX
                /\ 0 <= zf_dhead za < NMAX /\ 0 <= zf_dpend za < NMAX /\ 0 <= zf_isize za < NMAX
                /\ 0 <= zf_wsize za < NMAX.
Proof.
  ltac2:(KReplay.run1 (kr_t_TargetSafeR ()) [] "p%1p%2p'2g0000p,2zap,3ZOKO2g001VS10g0027S11Q11g002US12g0030S13g003LS14f0O2S15g003jS16f0g004FS17g004dS18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18g005IS19O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1:O2S1;O2i201npB0120S1<g005nS1=Q11g006NS1>p,2zaO1Q1=Q11g0082S1?p,2zaO1Q1=Q11g009TS1@p,2zaO1Q1=Q11g00;7S1Ap,2zaO1Q1=Q11g00<ZS1Bp,2zaO1Q1=Q11g00>=S1Cp,2zaO1Q1=Q11g00?`S1Dp,2zaO1g00ACS1EQ11O1O3S1FO3S1GO3S1HO3S1IO3S1JO3S1KO3S1LO3Q10Q11Q1<g00AcS1Mg00B=S1NQ11O1f1Q1LO3Q12Q12Q16Q14Q1>p,2zaO1O2S1OQ13Q1>p,2zaO1g00B]Q17Q18Q19O1O1S1PQ17Q18g00C:S1QQ1QQ1QQ1QQ19O1O1O1O1O1S1RO1S1SO2S1TO2S1UO2S1VQ12Q12Q16Q14Q1?p,2zaO1O2S1WQ13Q1?p,2zaO1Q1TO2S1XO2S1YQ12Q12Q16Q14Q1@p,2zaO1O2S1ZQ13Q1@p,2zaO1Q1TO2S1[O2S1\Q12Q12Q16Q14Q1Ap,2zaO1O2S1]Q13Q1Ap,2zaO1Q1TO2S1^O2S1_Q12Q12Q16Q14Q1Bp,2zaO1O2S1`Q13Q1Bp,2zaO1Q1TO2S1aO2S1bQ12Q12Q16Q14Q1Cp,2zaO1O2S1cQ13Q1Cp,2zaO1Q1TO2S1dO2S1eQ12Q16Q14Q1Dp,2zaO1O2S1fQ13Q1Dp,2zaO1Q1TO2S1gO2S1hO2S1iO2S1jO2S1kO2S1lO2S1mO2S1npB1000f0Q1MQ1NQ11O1Q1EQ11O1Q1LO3S1oQ1og00C_S1pQ1NQ11O1Q1EQ11O1Q1NQ11O1Q1NQ11p-0f0g00D;S1qg00DWS1ri211ln10112100020020000000i221epB0122S1sg00E4S1tQ1Lf0O6Q1rg00EPQ1nf0O2S1ui232H1pB2123i242H0pB0124f0O1pB0124Q11Q1NQ11O1Q12Q13Q14f1O2Q16f1Q1:O2O2S1vQ10Q11Q1<f1O3S1wQ1MQ1NQ11O1Q1=Q11f3f2O3S1xQ1LO3Q1MQ1NQ11O1Q1=Q11f4f3O3S1yQ1LO3g00EoS1zQ1NQ11O1Q1NQ11O1Q1NQ11O1Q1NQ11Q1NQ11O1f0f5f0i251zn10112100020020125121pB0122S1{Q1=Q11f5f4O3S1|Q1Lf0O6Q1MQ1NQ11O1f4Q1KO3Q1zQ1NQ11O1Q11Q1NQ11O1Q1NQ11Q11f0f7f1n10112100020020125121pB0122S1}Q1=Q11f6f5O3S1~Q1Lf1O6Q1MQ11f6Q1>p,2zaO1O3Q1MQ11f7Q1>p,2zaO1O3f0Q1MQ11f8Q1>p,2zaO1O3g00FLS20Q11Q1>p,2zaO1Q11Q1MQ1NQ11O1f9Q1KO3S21Q1vQ10Q11Q1<f;O3Q1ni262HbpB1126S22i272HapB1127pB1000pB0125Q1MQ1NQ11O1f8Q1KO3f0Q21Q20Q1NQ11O1Q1KQ1NQ11O1Q12Q13Q14Q1>p,2zaO1O2S23Q16Q1>p,2zaO1Q1:O2S24O2S25Q1wQ1npB1126S26pB1127pB0121Q25Q10Q11Q1<Q1KO3Q10Q11Q1<Q1MQ1NQ11O1f1Q1KO3Q1npB1000f0Q1MQ1NQ11O1Q1EQ11O1Q1KO3S27Q27Q1pQ1NQ11O1Q1EQ11O1Q1sQ1tQ1Kf0O6Q1rQ1upB2123pB0124f0O1pB0124Q11Q1NQ11O1Q1vQ1wQ1MQ1NQ11O1Q1xQ1KO3Q1MQ1NQ11O1Q1yQ1KO3Q1zQ1NQ11O1Q1NQ11O1Q1{Q1|Q1Kf0O6Q1MQ1NQ11O1f4Q1JO3Q1zQ1NQ11O1Q11Q1}Q1~Q1Kf1O6Q1MQ11f6Q1?p,2zaO1O3Q1MQ11f7Q1?p,2zaO1O3f0Q1MQ11f8Q1?p,2zaO1O3Q20Q11Q1?p,2zaO1Q11Q1MQ1NQ11O1f9Q1JO3S28Q1vQ22i283Ha0pB1128pB1000pB0125Q1MQ1NQ11O1f8Q1JO3f0Q28Q20Q1NQ11O1Q1JQ1NQ11O1Q12Q13Q14Q1?p,2zaO1O2S29Q16Q1?p,2zaO1Q1:O2S2:O2S2;Q26pB1128pB0121Q2;Q10Q11Q1<Q1JO3Q10Q11Q1<Q1MQ1NQ11O1f1Q1JO3Q1npB1000f0Q1MQ1NQ11O1Q1EQ11O1Q1JO3S2<Q2<Q1pQ1NQ11O1Q1EQ11O1Q1sQ1tQ1Jf0O6Q1rQ1upB2123pB0124f0O1pB0124Q11Q1NQ11O1Q1vQ1wQ1MQ1NQ11O1Q1xQ1JO3Q1MQ1NQ11O1Q1yQ1JO3Q1zQ1NQ11O1Q1NQ11O1Q1{Q1|Q1Jf0O6Q1MQ1NQ11O1f4Q1IO3Q1zQ1NQ11O1Q11Q1}Q1~Q1Jf1O6Q1MQ11f6Q1@p,2zaO1O3Q1MQ11f7Q1@p,2zaO1O3f0Q1MQ11f8Q1@p,2zaO1O3Q20Q11Q1@p,2zaO1Q11Q1MQ1NQ11O1f9Q1IO3S2=Q1vQ22i293Ha1pB1129pB1000pB0125Q1MQ1NQ11O1f8Q1IO3f0Q2=Q20Q1NQ11O1Q1IQ1NQ11O1Q12Q13Q14Q1@p,2zaO1O2S2>Q16Q1@p,2zaO1Q1:O2S2?O2S2@Q26pB1129pB0121Q2@Q10Q11Q1<Q1IO3Q10Q11Q1<Q1MQ1NQ11O1f1Q1IO3Q1npB1000f0Q1MQ1NQ11O1Q1EQ11O1Q1IO3S2AQ2AQ1pQ1NQ11O1Q1EQ11O1Q1sQ1tQ1If0O6Q1rQ1upB2123pB0124f0O1pB0124Q11Q1NQ11O1Q1vQ1wQ1MQ1NQ11O1Q1xQ1IO3Q1MQ1NQ11O1Q1yQ1IO3Q1zQ1NQ11O1Q1NQ11O1Q1{Q1|Q1If0O6Q1MQ1NQ11O1f4Q1HO3Q1zQ1NQ11O1Q11Q1}Q1~Q1If1O6Q1MQ11f6Q1Ap,2zaO1O3Q1MQ11f7Q1Ap,2zaO1O3f0Q1MQ11f8Q1Ap,2zaO1O3Q20Q11Q1Ap,2zaO1Q11Q1MQ1NQ11O1f9Q1HO3S2BQ1vQ22i2:3Ha2pB112:pB1000pB0125Q1MQ1NQ11O1f8Q1HO3f0Q2BQ20Q1NQ11O1Q1HQ1NQ11O1Q12Q13Q14Q1Ap,2zaO1O2S2CQ16Q1Ap,2zaO1Q1:O2S2DO2S2EQ26pB112:pB0121Q2EQ10Q11Q1<Q1HO3Q10Q11Q1<Q1MQ1NQ11O1f1Q1HO3Q1npB1000f0Q1MQ1NQ11O1Q1EQ11O1Q1HO3S2FQ2FQ1pQ1NQ11O1Q1EQ11O1Q1sQ1tQ1Hf0O6Q1rQ1upB2123pB0124f0O1pB0124Q11Q1NQ11O1Q1vQ1wQ1MQ1NQ11O1Q1xQ1HO3Q1MQ1NQ11O1Q1yQ1HO3Q1zQ1NQ11O1Q1NQ11O1Q1{Q1|Q1Hf0O6Q1MQ1NQ11O1f4Q1GO3Q1zQ1NQ11O1Q11Q1}Q1~Q1Hf1O6Q1MQ11f6Q1Bp,2zaO1O3Q1MQ11f7Q1Bp,2zaO1O3f0Q1MQ11f8Q1Bp,2zaO1O3Q20Q11Q1Bp,2zaO1Q11Q1MQ1NQ11O1f9Q1GO3S2GQ1vQ22i2;3Ha3pB112;pB1000pB0125Q1MQ1NQ11O1f8Q1GO3f0Q2GQ20Q1NQ11O1Q1GQ1NQ11O1Q12Q13Q14Q1Bp,2zaO1O2S2HQ16Q1Bp,2zaO1Q1:O2S2IO2S2JQ26pB112;pB0121Q2JQ10Q11Q1<Q1GO3Q10Q11Q1<Q1MQ1NQ11O1f1Q1GO3Q1npB1000f0Q1MQ1NQ11O1Q1EQ11O1Q1GO3S2KQ2KQ1pQ1NQ11O1Q1EQ11O1Q1sQ1tQ1Gf0O6Q1rQ1upB2123pB0124f0O1pB0124Q11Q1NQ11O1Q1vQ1wQ1MQ1NQ11O1Q1xQ1GO3Q1MQ1NQ11O1Q1yQ1GO3Q1zQ1NQ11O1Q1NQ11O1Q1{Q1|Q1Gf0O6Q1MQ1NQ11O1f4Q1FO3Q1zQ1NQ11O1Q11Q1}Q1~Q1Gf1O6Q1MQ11f6Q1Cp,2zaO1O3Q1MQ11f7Q1Cp,2zaO1O3f0Q1MQ11f8Q1Cp,2zaO1O3Q20Q11Q1Cp,2zaO1Q11Q1MQ1NQ11O1f9Q1FO3S2LQ1vQ22i2<3Ha4pB112<pB1000pB0125Q1MQ1NQ11O1f8Q1FO3f0Q2LQ20Q1NQ11O1Q1FQ1NQ11O1Q12Q13Q14Q1Cp,2zaO1O2S2MQ16Q1Cp,2zaO1Q1:O2S2NO2S2OQ26pB112<pB0121Q2OQ10Q11Q1<Q1FO3Q10Q11Q1<Q1MQ1NQ11O1f1Q1FO3Q1npB1000f0Q1MQ1NQ11O1Q1EQ11O1Q1FO3S2PQ2PQ1pQ1NQ11O1Q1EQ11O1Q1sQ1tQ1Ff0O6Q1rQ1upB2123pB0124f0O1pB0124Q11Q1NQ11O1Q1vQ1wQ1MQ1NQ11O1Q1xQ1FO3Q1MQ1NQ11O1Q1yQ1FO3Q1zQ1NQ11O1Q1NQ11O1Q1{Q1|Q1Ff0O6Q1MQ1NQ11O1f4Q1EQ11O1O3Q1zQ1NQ11O1Q11Q1}Q1~Q1Ff1O6Q1MQ11f6Q1Dp,2zaO1O3Q1MQ11f7Q1Dp,2zaO1O3f0Q1MQ11f8Q1Dp,2zaO1O3Q20Q11Q1Dp,2zaO1Q11Q1MQ1NQ11O1f9Q1EQ11O1O3S2QQ1vQ22i2=3Ha5pB112=pB1000pB0125Q1MQ1NQ11O1f8Q1EQ11O1O3f0Q2QQ20Q1NQ11O1Q1EQ11O1Q1NQ11O1Q12Q13Q14Q1Dp,2zaO1O2S2RQ16Q1Dp,2zaO1Q1:O2S2SO2S2TQ26pB112=pB0121Q2TQ10Q11Q1<Q1EQ11O1O3g00FjS2UQ1VQ1mQ2UQ1OQ1Up-0Q11Q1Eg00GES2VO1Q1NQ2VO1g00H1Q11f1O2S2Wg00HOS2XQ11O1g00HmS2Yg00IQS2ZQ11O1g00J<S2[g00J[S2\Q2\g00K;S2]g00K[S2^Q2ZQ11O1Q2[Q2\Q2\Q2]g00L?S2_Q2ZQ11O1Q2[Q2\Q2\Q2]g00LcS2`Q11g00MNS2aQ11Q14O2S2bg00N1S2cg00NXQ11Q19O2S2dO4g00O;S2eO7g00O[Q2ZQ11O1Q2[Q2\Q2\Q2]f3O6S2fO7g00P?S2gQ2\O1Q2_Q2ZQ11O1Q2[Q2\Q2\Q2]Q2`Q11Q2bg00PaS2hQ2dO4Q2eO7O8g00QHQ2ZQ11O1Q2]O2S2ig00Qjf0f2g00R\S2jg00S6S2kg00SVS2lO2Q1MQ2kg00T6f0f2O2Q2lO3dg00TbQ11Q14f1O3O4S2mi2>4__ffpB212>i2?8__varmappB212?i2@5__witpB212@i2A4__x1pB012Ai2B4__p1pB012BS2np-0Q11Q12Q15f1O2Q16Q14f1O2pB1000pB112ApB112BS2of0Q24Q1>p,2zaO1p+01_O3i2C7__arithpB212Cg00UAQ1PQ1SO2S2pQ13Q14Q1PO2S2qQ16Q14Q1SO2Q13Q14Q1TO2pB1000S2rpB1000S2sQ16Q14Q1PO2S2tQ1qg00UiQ1PQ1Sf1O3pB0000pB0127S2uQ2tQ1qQ16Q14Q1TO2pB1000pB1127S2vf1Q2jg00VMg00W3Q14Q1PO2O2Q2qeO1S2wQ2rp-0Q11Q1EQ2VO1Q1NQ2VO1Q2WQ2XQ11O1Q2YQ2ZQ11O1Q2[Q2\Q2\Q2]Q2^Q2ZQ11O1Q2[Q2\Q2\Q2]Q2fQ2_Q2ZQ11O1Q2[Q2\Q2\Q2]Q2`Q11Q2dQ2hQ2aQ11Q1:O2O4Q2eO7O7Q2gQ2\O1Q2_Q2ZQ11O1Q2[Q2\Q2\Q2]Q2`Q11Q2dQ2cg00WTQ11Q2aQ11Q1PO2g00X7Q1RO1O3O4Q2eO7O8Q2iQ2mpB212>pB212?pB212@pB012ApB012BS2xp-0Q11Q12f1Q1;O2Q13f1Q1TO2pB1000pB112ApB112BS2yf0Q23Q1>p,2zaO1p+01bO3pB212Ci2D6__sat7pB212Di2E6__sat6pB212EpB212DO4Q2UQ1YQ1lQ2UQ1WQ1XQ2nQ2of0Q2:Q1?p,2zaO1p+01MO3pB212CQ2pQ2sQ2uQ2vQ2wQ2rQ2xQ2yf0Q29Q1?p,2zaO1p+01PO3pB212CpB212DpB212EpB212DO4Q2UQ1\Q1kQ2UQ1ZQ1[Q2nQ2of0Q2?Q1@p,2zaO1fzO3pB212CQ2pQ2sQ2uQ2vQ2wQ2rQ2xQ2yf0Q2>Q1@p,2zaO1f}O3pB212CpB212DpB212EpB212DO4Q2UQ1_Q1jQ2UQ1]Q1^Q2nQ2of0Q2DQ1Ap,2zaO1fhO3pB212CQ2pQ2sQ2uQ2vQ2wQ2rQ2xQ2yf0Q2CQ1Ap,2zaO1fkO3pB212CpB212DpB212EpB212DO4Q2UQ1bQ1iQ2UQ1`Q1aQ2nQ2of0Q2IQ1Bp,2zaO1fVO3pB212CQ2pQ2sQ2uQ2vQ2wQ2rQ2xQ2yf0Q2HQ1Bp,2zaO1fYO3pB212CpB212DpB212EpB212DO4Q2UQ1eQ1hQ2UQ1cQ1dQ2nQ2of0Q2NQ1Cp,2zaO1fDO3pB212CQ2pQ2sQ2uQ2vQ2wQ2rQ2xQ2yf0Q2MQ1Cp,2zaO1fGO3pB212CpB212DpB212EpB212DO4Q2UQ1fQ1gQ2nQ2of0Q2SQ1Dp,2zaO1f2O3pB212CQ2pQ2sQ2uQ2vQ2wQ2rQ2xQ2yf0Q2RQ1Dp,2zaO1f5O3pB212CpB212DpB212EpB212DO4O4O4O4O4O4O4pB0126pB012=f:f0O6i2F2H2pB212FpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB012=pB0121i2G1xpB012Gf3f2f1f0O4n20021210000102014112G121000000Q1NQ11O1Q1MQ1NQ11O1f0Q1FO3Q1npB1000pB0121Q1FO1f0Q2jQ1NQ11O1Q1FO2O1pB2124pB0126pB012<f:f0O6pB212FpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB012<pB0121pB012Gf3f2f1f0O4n20021210000102014112G121000000Q1NQ11O1Q1MQ1NQ11O1f0Q1GO3Q1npB1000pB0121Q1GO1f0Q2jQ1NQ11O1Q1GO2O1pB2124pB0126pB012;f:f0O6pB212FpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB012;pB0121pB012Gf3f2f1f0O4n20021210000102014112G121000000Q1NQ11O1Q1MQ1NQ11O1f0Q1HO3Q1npB1000pB0121Q1HO1f0Q2jQ1NQ11O1Q1HO2O1pB2124pB0126pB012:f:f0O6pB212FpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB012:pB0121pB012Gf3f2f1f0O4n20021210000102014112G121000000Q1NQ11O1Q1MQ1NQ11O1f0Q1IO3Q1npB1000pB0121Q1IO1f0Q2jQ1NQ11O1Q1IO2O1pB2124pB0126pB0129f:f0O6pB212FpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB0129pB0121pB012Gf3f2f1f0O4n20021210000102014112G121000000Q1NQ11O1Q1MQ1NQ11O1f0Q1JO3Q1npB1000pB0121Q1JO1f0Q2jQ1NQ11O1Q1JO2O1pB2124pB0126pB0128f:f0O6pB212FpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB0128pB0121pB012Gf3f2f1f0O4n20021210000102014112G121000000Q1NQ11O1Q1MQ1NQ11O1f0Q1KO3Q1npB1000pB0121Q1KO1f0Q2jQ1NQ11O1Q1KO2O1pB2124pB0126pB0127f:f0O6pB212FpB0123f9f0O6pB2123pB0124f0O1pB2123f0O1pB2123pB0124f0f2f1O3pB0124pB0126pB0127pB0121pB012Gf3f2f1f0O4n20021210000102014112G121000000Q1NQ11O1Q1MQ1NQ11O1f0Q1LO3Q1npB1000pB0121Q1LO1f0Q2jQ1NQ11O1Q1LO2O1pB2124Q12Q12Q1OQ13Q1>p,2zaO1g00XUS2zO2O2Q12Q12Q1WQ13Q1?p,2zaO1Q2zO2O2Q12Q12Q1ZQ13Q1@p,2zaO1Q2zO2O2Q12Q12Q1]Q13Q1Ap,2zaO1Q2zO2O2Q12Q12Q1`Q13Q1Bp,2zaO1Q2zO2O2Q12Q12Q1cQ13Q1Cp,2zaO1Q2zO2O2Q12Q1fQ13Q1Dp,2zaO1Q2zO2O2O2O2O2O2O2O2ei2H1HpB212Ho").
Qed.

Lemma deflate_init_R : forall X,
  mspecR (own X) (deflate_initF ops za)
         (fun r => match r with Some b => own (blk5 b ++ X) | None => fun _ _ => False end).
Proof.
  intros X. destruct zsizesR as (H1 & H2 & H3 & H4 & H5 & _). unfold deflate_initF.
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

Lemma deflate_end_R : forall X b, mspecR (own (blk5 b ++ X)) (deflate_endF ops b) (fun _ => own X).
Proof.
  intros X [[[[sp wp] pp] hp] bp]. unfold deflate_endF, blk5.
  eapply mspecR_bind_ops; [apply (free_opsR _ (Some bp))|]. intro.
  eapply mspecR_bind_ops; [apply (free_opsR _ (Some hp))|]. intro.
  eapply mspecR_bind_ops; [apply (free_opsR _ (Some pp))|]. intro.
  eapply mspecR_bind_ops; [apply (free_opsR _ (Some wp))|]. intro.
  apply (free_opsR X (Some sp)).
Qed.

(** test_flush: every CHECK_ERR return leaves deflate's five blocks behind; the last arm frees them. *)
Lemma test_flush_R : forall X d8 cl, mspecR (own X) (test_flushM ops za d8 cl) (fun _ => own X).
Proof.
  intros X d8 cl. unfold test_flushM.
  eapply mspecR_bind_ops; [apply deflate_init_R|].
  intros [blk|]; [| intros s mo []]. cbv beta iota zeta.
  match goal with |- context [df_deflate ?a ?b ?c ?d ?e ?f] =>
    destruct (df_deflate a b c d e f) as [[[[ds1 ai1] ao1] bs1] rc1] end. simp.
  dif.
  { apply leak_pre. eapply mspecR_bind_ops; [apply err_R; wshort|]. intro. apply mspecR_ret_ops. auto. }
  match goal with |- context [df_deflate ?a ?b ?c ?d ?e ?f] =>
    destruct (df_deflate a b c d e f) as [[[[ds2 ai2] ao2] bs2] rc2] end. simp.
  dif.
  { apply leak_pre. eapply mspecR_bind_ops; [apply err_R; wshort|]. intro. apply mspecR_ret_ops. auto. }
  eapply mspecR_bind_ops; [apply deflate_end_R|]. intro. simp.
  dif.
  - eapply mspecR_bind_ops; [apply err_R; wshort|]. intro. apply mspecR_ret_ops. auto.
  - apply mspecR_ret_ops. auto.
Qed.

(** test_sync: an early return leaves inflate's state and, if one was allocated, its window. *)
Lemma test_sync_R : forall X comp clen ulen, mspecR (own X) (test_syncM ops za comp clen ulen) (fun _ => own X).
Proof.
  intros X comp clen ulen. destruct zsizesR as (_ & _ & _ & _ & _ & HI & HW). unfold test_syncM.
  eapply mspecR_bind_ops; [apply malloc_opsR; exact HI|].
  intros [sp|]; [| intros s mo []]. cbn [optl app]. cbv beta iota zeta.
  (* the first inflate's window, if it wants one *)
  eapply mspecR_bind_ops with (Q1 := fun r1 => own (optl r1 ++ sp :: X)).
  { dif.
    - eapply mspecR_post; [apply (malloc_opsR (sp :: X)); exact HW|]. intros [p|] s mo H; [exact H| destruct H].
    - apply mspecR_ret_ops. intros s mo H. exact H. }
  intros r1. simp.
  match goal with |- context [if_inflate ?a ?b ?c ?d ?e ?f ?g] =>
    destruct (if_inflate a b c d e f g) as [[[[is1 ai1] ao1] bs1] rc1] end. simp.
  dif.
  { apply (leak_pre _ (optl r1) (sp :: X)). apply (leak_pre _ [sp] X). apply err_R; wshort. }
  match goal with |- context [if_sync ?a ?b ?c ?d] => destruct (if_sync a b c d) as [[is2 ai2] rc2] end. simp.
  dif.
  { apply (leak_pre _ (optl r1) (sp :: X)). apply (leak_pre _ [sp] X). apply err_R; wshort. }
  (* the second inflate's window, if it wants one and none was allocated *)
  eapply mspecR_bind_ops with (Q1 := fun r2 => own (optl r2 ++ optl r1 ++ sp :: X)).
  { dif.
    - eapply mspecR_post; [apply (malloc_opsR (optl r1 ++ sp :: X)); exact HW|]. intros [p|] s mo H; [exact H| destruct H].
    - apply mspecR_ret_ops. intros s mo H. exact H. }
  intros r2. simp.
  match goal with |- context [if_inflate ?a ?b ?c ?d ?e ?f ?g] =>
    destruct (if_inflate a b c d e f g) as [[[[is3 ai3] ao3] bs3] rc3] end. simp.
  dif.
  { apply (leak_pre _ (optl r2) (optl r1 ++ sp :: X)). apply (leak_pre _ (optl r1) (sp :: X)).
    apply (leak_pre _ [sp] X). apply fw_R. wshort. }
  (* inflateEnd: the window (whichever call allocated it), then the state *)
  eapply mspecR_bind_ops with (Q1 := fun _ => own (sp :: X)).
  { match goal with |- context [lib_free ops (if ?b then _ else _)] => destruct b end; simp.
    - eapply mspecR_post; [apply (free_opsR (optl r1 ++ sp :: X) r2)|].
      intros u s mo H. exact (own_leak_list (optl r1) (sp :: X) s mo H).
    - apply (leak_pre _ (optl r2) (optl r1 ++ sp :: X)). apply (free_opsR (sp :: X) r1). }
  intro. eapply mspecR_bind_ops; [apply (free_opsR X (Some sp))|]. intro. simp.
  dif.
  - apply mspecR_ret_ops. auto.
  - apply err_R; wshort.
Qed.

(** One harness call keeps the blocks it was given (up to the leaks [Hleak] absorbs) and returns 0. *)
Lemma fuzz_one_R : forall d X,
  mspecR (own X) (fuzz_oneF ops za d) (fun r s mo => own X s mo /\ r = 0).
Proof.
  intros d X. unfold fuzz_oneF. cbv zeta.
  destruct ((zlength d <? ZF_MIN) || (ZF_MAX <? zlength d)) eqn:ER; [apply mspecR_ret_ops; auto|].
  apply orb_false_iff in ER. destruct ER as [E1 E2]. apply Z.ltb_ge in E1, E2.
  pose proof (zfo_bound za ZOK (zlength d) ltac:(unfold ZF_MIN in E1; lia)) as HB. unfold ZBF_MAX in HB.
  eapply mspecR_bind_ops; [apply malloc_opsR; unfold CLENF, NMAX; unfold ZF_MIN, ZF_MAX in *; lia|].
  intros [cp|]; [| intros s mo []]. cbn [optl app].
  eapply mspecR_bind_ops; [apply malloc_opsR; unfold NMAX; unfold ZF_MIN, ZF_MAX in *; lia|].
  intros [up|]; [| intros s mo []]. cbn [optl app].
  eapply mspecR_bind_ops; [apply (test_flush_R (up :: cp :: X))|]. intros [clen comp]. simp.
  eapply mspecR_bind_ops; [apply (test_sync_R (up :: cp :: X))|]. intro.
  eapply mspecR_bind_ops; [eapply mspecR_pre; [apply (free_opsR (up :: X) (Some cp))|]|].
  { intros s mo H. cbn [optl app]. eapply Hperm; [apply perm_swap| exact H]. }
  intro. eapply mspecR_bind_ops; [apply (free_opsR X (Some up))|]. intro.
  apply mspecR_ret_ops. auto.
Qed.

Lemma run_calls_R : forall d X n rc, rc = 0 ->
  mspecR (own X) (run_callsF ops za d n rc) (fun rc' s mo => own X s mo /\ rc' = 0).
Proof.
  intros d X n. induction n as [|n IH]; intros rc Hrc; cbn [run_callsF].
  - apply mspecR_ret_ops. intros s mo H. auto.
  - apply (mspecR_bind_ops _ _ _ (fun r s mo => own X s mo /\ r = 0)); [apply fuzz_one_R|].
    intros rc'. apply mspecR_pure. intros ->.
    apply (mspecR_bind_ops _ _ _ (fun _ => own X)).
    + red_ops. change (pieces_emit_of (Zdecimal 0 ++ [10])) with pieces_emit_0. apply Hout.
    + intro. apply IH. reflexivity.
Qed.

End TargetSafeRF.

(** The target run of flush's program: no hypothesis about the harness's checks (it has none that can fail to
    a leaf); three more about the monad than compress's (leak, stderr fprintf, stderr fwrite). *)
Theorem target_run_mspecR {St ptr : Type}
  (raw_malloc : Z -> Monad.M St (option ptr)) (raw_free : ptr -> Monad.M St unit)
  (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St) (own : list ptr -> assn St) :
  (forall X n, 0 <= n -> mspecR (own X) (raw_malloc n)
     (fun r s mo => match r with Some p => own (p :: X) s mo | None => NMAX <= n /\ own X s mo end)) ->
  (forall X p, mspecR (own (p :: X)) (raw_free p) (fun _ => own X)) ->
  (forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo) ->
  (forall p X s mo, own (p :: X) s mo -> own X s mo) ->
  (forall X bs, zlength bs < 2^62 -> mspecR (own X) (stderr_fprintf (St:=St) [bs]) (fun _ => own X)) ->
  (forall X bs, zlength bs < 2^62 -> mspecR (own X) (stderr_fwrite (St:=St) bs) (fun _ => own X)) ->
  (forall X, mspecR (own X) (stdout_vprintf get_so set_so pieces_emit_0) (fun _ => own X)) ->
  forall X cfg payload,
  mspecR (own X) (Target.target_run raw_malloc raw_free get_so set_so cfg payload) (fun _ => own X).
Proof.
  intros Hdm Hdf Hperm Hleak Herr Hfw Hout X cfg payload. unfold Target.target_run, ZTargetF.target_runF.
  set (ops := Target.ops raw_malloc raw_free get_so set_so).
  pose proof (@run_calls_R St ptr the_zapiF the_zapiF_ok raw_malloc raw_free get_so set_so own Hdm Hdf Hperm Hleak Herr Hfw Hout) as RC.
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
    + cbn -[run_callsF]. eapply mspecR_bind; [apply (RC payload (p :: X)); reflexivity|].
      intros rc. apply (mspecR_bind _ _ _ (fun _ => own X)); [eapply mspecR_pre; [apply Hdf|]; intros s mo H; exact (proj1 H)|].
      intros u. apply mspecR_ret. auto.
    + cbn -[run_callsF]. eapply mspecR_bind; [apply (RC payload X); reflexivity|].
      intros rc. apply (mspecR_bind _ _ _ (fun _ => own X)); [apply mspecR_ret; intros s mo H; exact (proj1 H)|].
      intros u. apply mspecR_ret. auto.
Qed.
