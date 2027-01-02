(*                      r2 PORT (                  ;                C1, the spine glue's tall facts; api r2         , ASan
   pin         , lps         ):         D17b/DUA/Sp/ASpTall.v (replay 0) through           's               (no address
   rows) and              (2 From lines: D17b/AsanW/AProto -> D17b/DUA/Tr2/AsanW, D17b/D6A/ImplA -> D17b/DUA/Tr2/D6A).
   No other line changed: the text is image-free but for DAImg's psegs, which r2's DAImg supplies. *)
(*            ((e) the ASan spine, glue layer, r0 DRAFT,           ): the tall logic over the ASan D-monad
   (MD PStateA aptr zt zobj), the twin of                    pure facts about a model action's normal results, and the
   bridge [implMDA_tall] that conjoins them to a footprint-form refinement (ImplA.implMDA). The VM-frame facts
   ([dsl_vopD_vfTA]), the summary's result, the unreached walk's and the repeat prologue's, over the ASan driver model
   (DslZlibDA.zlib_targetDA RESV). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslPrimDFacts DslRunDFacts VmRepA ArmSpecA DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import ASpPure ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ASpTall () := KReplay.lz_vm "##R5I47Corelib7Numbers7BinNums1N00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees7DslSpec8DslMonad2MDI!ss[3DUA6ModelA7PStateA!ti^4!tf$AsanCtrl4aptrI8!u]^Zlib2zt00!sld4zobj00I!w;c6D!vC$6dstate00C56Stdlib6NArith6BinNat1N2ltC<!ve[D17b4DUAU3Tr22Sp7ASpTall7dspecTA!t$u4at!s}xstTA!vB<4succK!|4?1C4!sb&9micromega;ZifyClasses;rew_iff_rev!|},4Init5Logic2eq!wk>3add!sC<6of_nat!sF=to_nat!~D>Z!tI/Z!sd+Int1Z3add!uq>Z01!sa<4of_N!v7B5mkrelC!v177iff_sym!t-34Znat3N2Z7inj_iff!t1B6mkapp2!smA!u\0!w^21!u:Eapp!xE29Datatypes3nat!w#>!x,'4!tm67nat_N_Z!sC9N_nat_Z!uO<9is_nonneg!tK<2leK!u-;4list01I!us5:ZM!u~,!sw$!};$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE!slF2!}}=8positive!t98!u/13Op201K!v>A1!v}<8B!uo&C!yn@CZ!sT$Checker_sou!wZ?bool00K!sFA1!t@A=!t@0C!zJ<4find!#4_+7!~c&9MorphismsNReflexive_partial_app_m!sF&!#:[t6tassnA!tb?:respectfu!#6j,7Program6Basics4flip!sD=impl!t1?@r!um,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;&!#GZfPrimD8mrep_aux!t~E<eq!uUO8symmetry!t$IS!sT%ic!z~u=!uZ'_stTA!#AU73and!#FC?e!#;%=t!#;h;6inj_lt!#=vA7!#CC%!sMB9and!~D%!t>Be!#;M?3!sD@1!#;ME8!sJF5!sJF!#8ZI5!#9NF2!#7C;6option02!|Cm4mrep".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MDA := (MD PStateA aptrA DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** ** The tall logic over [MDA] *)
(* ===================================================================== *)
Definition tassnA : Type := DS -> PStateA -> Prop.
Definition dspecTA {A} (P : tassnA) (m : MDA A) (Q : A -> tassnA) : Prop :=
  forall d s, P d s -> tall (fun p => Q (fst (fst p)) (snd (fst p)) (snd p)) (m d s).

Definition atTA (d0 : DS) : tassnA := fun d _ => d = d0.
Definition resTA {A} (a1 : A) (d1 : DS) : A -> tassnA := fun a d _ => a = a1 /\ d = d1.
Definition stTA {A} (K : DS -> Prop) : A -> tassnA := fun _ d _ => K d.
Definition stTvA {A} (K : A -> DS -> Prop) : A -> tassnA := fun a d _ => K a d.

Lemma tall_trueA : forall {R} (t : itree node (exc R)), tall (fun _ => True) t.
Proof. induction t as [[|r]|n k IH]; cbn; auto. Qed.
Lemma tall_emptyA : forall {S} (P : Empty_set * S -> Prop) (t : itree node (exc (Empty_set * S))), tall P t.
Proof. intros S P t. induction t as [[|[e s]]|n k IH]; cbn; [exact I| destruct e| intros rsp; apply IH]. Qed.

Lemma dspecTA_post : forall {A} (m : MDA A) P (Q Q' : A -> tassnA),
  dspecTA P m Q -> (forall a d s, Q a d s -> Q' a d s) -> dspecTA P m Q'.
Proof. intros A m P Q Q' Hm HQ d s HP. eapply tall_mono; [exact (Hm d s HP)|]. intros [[a d'] s'] H; cbn in *; auto. Qed.
Lemma dspecTA_bind : forall {A B} (m : MDA A) (f : A -> MDA B) P (Q1 : A -> tassnA) (Q : B -> tassnA),
  dspecTA P m Q1 -> (forall a, dspecTA (Q1 a) (f a) Q) -> dspecTA P (bindD m f) Q.
Proof.
  intros A B m f P Q1 Q Hm Hf d s HP. unfold bindD, Monad.mbind. eapply tall_ebind; [exact (Hm d s HP)|].
  intros [[a d'] s'] H1. cbn in H1 |- *. exact (Hf a d' s' H1).
Qed.
Lemma bind_TA : forall {A B} (m : MDA A) (f : A -> MDA B) (P : tassnA) (a1 : A) (d1 : DS) (Q : B -> tassnA),
  dspecTA P m (resTA a1 d1) -> dspecTA (atTA d1) (f a1) Q -> dspecTA P (bindD m f) Q.
Proof.
  intros A B m f P a1 d1 Q Hm Hf. eapply dspecTA_bind; [exact Hm|]. intros a d s (-> & ->). apply Hf. reflexivity.
Qed.
Lemma conseq_TA : forall {A} (m : MDA A) (d0 : DS) (a1 a2 : A) (d1 d2 : DS),
  dspecTA (atTA d0) m (resTA a1 d1) -> a1 = a2 -> d1 = d2 -> dspecTA (atTA d0) m (resTA a2 d2).
Proof. intros A m d0 a1 a2 d1 d2 Hm -> ->. exact Hm. Qed.
Lemma pure_TA : forall {A} (f : DS -> A * DS) (d0 : DS), dspecTA (atTA d0) (pureD f) (resTA (fst (f d0)) (snd (f d0))).
Proof. intros A f d0 d s ->. unfold pureD, Monad.mret. cbn -[fst snd]. unfold resTA. destruct (f d0) as [a d1]. cbn. split; reflexivity. Qed.
Lemma modify_TA : forall (f : DS -> DS) (d0 : DS), dspecTA (atTA d0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify f) (resTA tt (f d0)).
Proof. intros f d0 d s ->. cbn -[resTA]. split; reflexivity. Qed.
Lemma ret_TA : forall {A} (a : A) (d0 : DS), dspecTA (atTA d0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a) (resTA a d0).
Proof. intros A a d0 d s ->. cbn -[resTA]. split; reflexivity. Qed.
Lemma getD_TA : forall (d0 : DS), dspecTA (atTA d0) getD (resTA d0 d0).
Proof. intros d0 d s ->. cbn -[resTA]. split; reflexivity. Qed.
Lemma put_TA : forall (d0 d1 : DS), dspecTA (atTA d0) (putD d1) (resTA tt d1).
Proof. intros d0 d1 d s ->. cbn -[resTA]. split; reflexivity. Qed.
(** every effect-only action keeps the D-state, whatever the kernel answers *)
Lemma liftP_TA : forall {A} (ma : Monad.M PStateA A) (d0 : DS), dspecTA (atTA d0) (liftP ma) (stTvA (fun _ d => d = d0)).
Proof.
  intros A ma d0 d s ->. unfold liftP, Monad.mbind. eapply tall_ebind; [apply tall_trueA|]. intros [a s'] _. cbn. reflexivity.
Qed.
Lemma emitD_TA : forall (d0 : DS) bs, dspecTA (atTA d0) (emitD psa_so set_so_psa bs) (resTA tt d0).
Proof. intros d0 bs. eapply dspecTA_post; [apply liftP_TA|]. intros [] d s ->. split; reflexivity. Qed.
Lemma unr_TA : forall {A} (P : tassnA) (Q : A -> tassnA), dspecTA P (unrD (A:=A)) Q.
Proof. intros A P Q d s _. exact I. Qed.

Lemma bind_stTA : forall {A B} (m : MDA A) (f : A -> MDA B) (P : tassnA) (K : DS -> Prop) (Q : B -> tassnA),
  dspecTA P m (stTA K) -> (forall a d1, K d1 -> dspecTA (atTA d1) (f a) Q) -> dspecTA P (bindD m f) Q.
Proof. intros A B m f P K Q Hm Hf. eapply dspecTA_bind; [exact Hm|]. intros a d s HK. apply (Hf a d HK). reflexivity. Qed.
Lemma bind_stTvA : forall {A B} (m : MDA A) (f : A -> MDA B) (P : tassnA) (K : A -> DS -> Prop) (Q : B -> tassnA),
  dspecTA P m (stTvA K) -> (forall a d1, K a d1 -> dspecTA (atTA d1) (f a) Q) -> dspecTA P (bindD m f) Q.
Proof. intros A B m f P K Q Hm Hf. eapply dspecTA_bind; [exact Hm|]. intros a d s HK. apply (Hf a d HK). reflexivity. Qed.
Lemma resTA_stTA : forall {A} (m : MDA A) P (a1 : A) (d1 : DS) (K : DS -> Prop),
  dspecTA P m (resTA a1 d1) -> K d1 -> dspecTA P m (stTA K).
Proof. intros A m P a1 d1 K Hm HK. eapply dspecTA_post; [exact Hm|]. intros a d s (-> & ->). exact HK. Qed.
Lemma stTA_weaken : forall {A} (m : MDA A) P (K K' : DS -> Prop),
  dspecTA P m (stTA K) -> (forall d, K d -> K' d) -> dspecTA P m (stTA (A:=A) K').
Proof. intros A m P K K' Hm HK. eapply dspecTA_post; [exact Hm|]. intros a d s H. apply HK. exact H. Qed.

Lemma mrep_aux_stTA : forall {A} (f : N -> MDA A) (Inv : N -> DS -> Prop) k i acc (d0 : DS),
  (forall j d, (i <= j < i + N.of_nat k)%N -> Inv j d -> dspecTA (atTA d) (f j) (stTA (Inv (N.succ j)))) ->
  Inv i d0 -> dspecTA (atTA d0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep_aux k i f acc) (stTA (Inv (i + N.of_nat k)%N)).
Proof.
  intros A f Inv k. induction k as [|k IH]; intros i acc d0 Hf H0; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep_aux].
  - eapply resTA_stTA; [apply ret_TA|]. rewrite N.add_0_r. exact H0.
  - eapply bind_stTA; [apply Hf; [lia| exact H0]|]. intros y d1 H1.
    replace (i + N.of_nat (S k))%N with (N.succ i + N.of_nat k)%N by lia.
    apply IH; [| exact H1]. intros j d Hj. apply Hf. lia.
Qed.
Lemma mrep_stTA : forall {A} (f : N -> MDA A) (Inv : N -> DS -> Prop) n (d0 : DS),
  (forall j d, (j < n)%N -> Inv j d -> dspecTA (atTA d) (f j) (stTA (Inv (N.succ j)))) ->
  Inv 0%N d0 -> dspecTA (atTA d0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep n f) (stTA (Inv n)).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_ASpTall ()) [] "##Mcp%1p%2p'2p200g0000S1!s-$NS11g001[S12g002iS13g0045S14g005;S15f1O5pB1000Q!s[$6CQ13Q14Q15O3S16p-0!sE%S17!s/'8Q10Q16!s+%g007TS19f1f3O2f5f2f1O2g0080S1:f8g009JS1;f2O1f7f3O1g00:aS1<f8f6g00<8f3O1O1O2O4!t0%!s+%i201dpB1120i211j!s1$1f3g00<VS1=!t5&=4S1>g00=_S1?!u:%>9S1@Q1=g00>VS1Ag00?6S1B!t6%S1CO2S1Df3O3S1EQ1?g00?VS1Fg00@4S1Gg00@QS1Hg00@oS1I!s^$2S1JQ!s2&3g00AMS1K!uy$FQ!tG$O1Q1I!s1$FO1!s?$0g00B2!s9%Q1If1!sI$f0O1O3!sZ%f1f0!st$BO!s1$2O3i221ypB0122i231x!s1$3Q1DQ1Jg00C0S1L!t+%!tK'!s%%@!tL$!s%%Gg00CVS1MQ1=Q!u>$D7S1N!sN$HO2S1OQ1C!uC&g00DQS1Pg00E6S1Q!s|-Ag00EUS1R!s{$Ff0!tZ%g00F5S1SQ!vp%!sn&Q1P!sa$Q!sd'B!s\$R!s_2RS1Tf3!sZ+!tb%!w$+UO<O<OB!sG-UO<g00FoS1V!t|&GRS1WQ1H!s]-XQ!x'$GnS1Yg00HNS1Z!sR$I:S1[Q!s3'ZS1\Q1F!yO&J8S1]!ws$g00JVS1^g00K:S1_!s;'KeS1`g00LDS1aQ1ag00LdS1bg00MDS1c!tD%MoS1d!s1%NR!w%,eg00O5S1f!sA%OXS1gO2S1h!x^$P=Q1hO4g00PdS1iO7g00QDQ!tJ&Q1bO2S1jg00Qff0f2Q1Ng00RXS1kg00S8S1lO!yo%!s6$Xf0f2O2Q1lO3dg00TD!tV%f1O3O4S1mi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!w}$7!{H'FQ1GQ1Hf0O2f0O3!}F$7f0Q1If5O1O1i287__arith!sm$8i294cstr!s4$9O4Q!||$!y<$@!zX$AQ1Bf4!~[%f4!v7$TcS1nQ11Q12!#47'Q1[f8O1O5S1o!s2&g00U^S1p!#4A&qp-0i2:1Q!td$:S1r!t8$oO1S1sg00W7S1tQ!sM$!s?$qO1S1ug00W^p-0!s%%g00X<S1vO4S1wO4S1xQ1:!t>&Q1;!tw$2Q1nQ1pQ!tW%9O1Q!tR,y!#6&$12:!s8'z!t:$pO1Q1t!sY$rQ1sQ1xO4S1{!t',O1S1|g00XZS1}!t+$!uu49O1O!s/$:!tA-!t>2!tD'~!t<$pQ!tM/{O4S20g00YGS21Q1~Q!s4$Z=S22!sR'{Q22!tt'x!s2$!vM%wg00[4!s1$vg00[eO3O4!s$$3Q1|O4!v:&g00\VS23!su$!vL&O8g00]B!uD/f8Q1Bf5O1Q1=f7Q1Y!ux$9S24Q23Q1oQ24O2Q1<!v:&f6!ys$!s80!yU0!z9$O2S25O1S26O2Q1}Q17Q1yi2;1K!v?$;S27!v3$7Q1q!v3$7O1S28Q1uO4S29Q21Q27Q29!ul$!sK%ug00^US2:!yC$!uc%!tQ'!te'Q26!t<$8!t'$0!sa$!#8Y%28O4S2;Q21Q18Q2;!t$$!sH$28Q2:!tP$O4O3f6f5Q25g00_D!sG$!sf%g00_o!sp&5f5f0O6O7O7O;i2<5lemma!}R$<f0g00`^f7!sn$!|\%!v:$Yf7O1f3!#=:'b>S2<g00bYS2=Q!#<+$Q19f1!vk06!#<w%2!#=`&Q1>Q19f2f7O2g00c5S2>Q1If2!#8F$7!wa%!#;N'9Q1IQ2>g00cQS2?f2!sR+!#87&2!ws%@f7!sf&!sA,!ss$S2AO<g00d1Q2<Q!ty%2O2S2B!tV$!t|07!|I$2CO2S2DO2S2EO2Q2<Q!#8m'!t;&FQ!u'-G!sB&7!u_'S2Gg00dXQ2BQ2EQ!sT7!#:`'!s10I!tO'HO1S2IO2S2J!v+/2=Q1IQ1Wg00eA!#<x$Q1O!v2,2@O<!vZ5Q!vU/2@Q2DQ2JQ!#>2EQ!#>,&Q1OQ2CQ2IQ1PQ!#=g0Q!#=b2Q!#=]$7O1Q2H!#=YEQ1T!x$,2A!#=E$O<O6f0O4Q2GQ!#==$Q1XQ1V!#5v$!wS'9O1O2p-!t[+YQ1ZO1Q!#=6+ea!s>$\Q1Ff2O2f1g00f!#B,$O4Q!#=B+f]!#;n+`Q1a!s%$bg00gA!s?;e!s?7f4O6Q1^!sA7Q1c!tZ$hg00hIS2KQ1d!s7$eQ!#=g&i0Q1g!yv%LO3O4Q1iO7O7g00iUQ1aO1!t%CQ2KQ2L!s_'8Q1jQ1m!#=7$!#='$!#<z$!#<r$i2=4__x2!s4$=i2>4__p!#=6$>!vr,2<f2Q2>f0!#=@%!{H&Q2>f1f2O2!#8v'127!s+$=!s+$!sW$!wm'6!~1%If;!~A%6O1f3O4!#=h&?5cstr0!s5$?!#=o$i2@3Hj!s9%@O4O3i2A2Hj!tk$A!s+$!yS%1f1O9O2i2B1H!sS$B!#;I%6O1Q!#J?$g00j7!#8|/6f3f5O7!#6z%6O1f4!#C|$O4ei2C2H!t&%Ci2D2Hf!s2$Di2E2d!s>%Ei2F1n!s1$Fi2G3Inv!s3$Gi2H1!sU%Hi2I1!tv%Io").
Qed.

(* ===================================================================== *)
(** ** The bridge to the machine (footprint form) *)
(* ===================================================================== *)
Section Bridge. Context {rc : runConstT}.
  Lemma implF_tallA : forall RNG {R} (t : itree node (exc R)) (P : R -> Prop) (Q : R -> footprint -> machine_state -> Prop) ms,
    implS psegs RNG t (epostF Q) ms -> tall P t -> implS psegs RNG t (epostF (fun r RNG' ms' => Q r RNG' ms' /\ P r)) ms.
  Proof.
    intros RNG R t. revert RNG. induction t as [[|r]|n k IH]; intros RNG P Q ms H HP.
    - exact H.
    - cbn in H |- *. eapply evtF_mono; [exact H|]. cbn. intros ms' HQ. split; [exact HQ| exact HP].
    - cbn in H |- *. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp RNG' HF. apply IH; [apply Hk; exact HF| apply HP].
  Qed.

  (** a refinement of [m d] is strengthened by a tall fact about [m] at [d] *)
  Lemma implMDA_tall : forall {A} RNG (m : MDA A) (d : DS) (s : PStateA) (K : A -> DS -> Prop)
      (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop) ms,
    implMDA RNG (m d) s Q ms -> dspecTA (atTA d) m (stTvA K) ->
    implMDA RNG (m d) s (fun r s' RNG' ms' => Q r s' RNG' ms' /\ K (fst r) (snd r)) ms.
  Proof.
    intros A RNG m d s K Q ms Hm HT. unfold implMDA in *.
    eapply implF_epost_mono; [eapply implF_tallA; [exact Hm| exact (HT d s eq_refl)]|].
    intros [[a d'] s'] RNG' ms' [HQ HK]. cbn in *. auto.
  Qed.
  Lemma implMDA_tallR : forall {A} RNG (m : MDA A) (d : DS) (s : PStateA) (a1 : A) (d1 : DS)
      (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop) ms,
    implMDA RNG (m d) s Q ms -> dspecTA (atTA d) m (resTA a1 d1) ->
    implMDA RNG (m d) s (fun r s' RNG' ms' => Q r s' RNG' ms' /\ (fst r = a1 /\ snd r = d1)) ms.
  Proof. intros A RNG m d s a1 d1 Q ms Hm HT. apply (implMDA_tall RNG m d s (fun a d' => a = a1 /\ d' = d1) Q ms Hm). exact HT. Qed.
  Lemma implMDA_tallS : forall {A} RNG (m : MDA A) (d : DS) (s : PStateA) (K : DS -> Prop)
      (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop) ms,
    implMDA RNG (m d) s Q ms -> dspecTA (atTA d) m (stTA K) ->
    implMDA RNG (m d) s (fun r s' RNG' ms' => Q r s' RNG' ms' /\ K (snd r)) ms.
  Proof. intros A RNG m d s K Q ms Hm HT. apply (implMDA_tall RNG m d s (fun _ d' => K d') Q ms Hm). exact HT. Qed.
End Bridge.

(* ===================================================================== *)
(** ** Notes and the arena *)
(* ===================================================================== *)
Lemma dsl_vnote_v_TA : forall L (d0 : DS) fold line,
  dspecTA (atTA d0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote_v psa_so set_so_psa L fold line) (resTA tt (vnote_updA L fold line d0)).
Proof.
  intros L d0 fold line. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote_v.
  eapply bind_TA; [apply getD_TA|].
  eapply bind_TA; [apply modify_TA|].
  unfold vnote_updA. destruct (d_terse d0) eqn:Et.
  - apply ret_TA.
  - destruct (Z.of_N (DSL_OUT_MAX L) <? d_out_written d0 + zlength (note_clip L line)) eqn:Ec.
    + apply ret_TA.
    + eapply bind_TA; [apply modify_TA|]. cbn [d_out_written d_out d_digest d_out_bytes sd_out_bytes sd_digest].
      eapply conseq_TA; [apply emitD_TA| reflexivity|]. destruct d0; reflexivity.
Qed.

Section Z. Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Lemma dsl_zalloc_TA : forall L (d0 : DS) n,
    dspecTA (atTA d0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (amallocD RESV) L n)
           (fun b d s => (b = false /\ zalloc_okA L n d0 = false /\ d = d0)
                         \/ (b = true /\ zalloc_okA L n d0 = true /\ exists p, d = zalloc_pushA L n p d0)).
  Proof.
    intros L d0 n. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc, zalloc_okA.
    eapply bind_TA; [apply getD_TA|].
    destruct (DSL_BUF_MAX L <? n)%N eqn:E1.
    { eapply dspecTA_post; [apply ret_TA|]. intros b d s [-> ->]. left. auto. }
    destruct (DSL_LIVE_MAX L <? Z.to_N (d_live d0) + (DSL_ARENA_HDR L + n))%N eqn:E2.
    { eapply dspecTA_post; [apply ret_TA|]. intros b d s [-> ->]. left. auto. }
    eapply bind_stTvA; [apply liftP_TA|]. intros [p|] d1 ->.
    - eapply bind_TA; [apply modify_TA|]. eapply dspecTA_post; [apply ret_TA|]. intros b d s [-> ->]. right.
      split; [reflexivity|]. split; [reflexivity|]. exists p. reflexivity.
    - apply unr_TA.
  Qed.
End Z.

(* ===================================================================== *)
(** ** VM steps as [vfA] triples *)
(* ===================================================================== *)
#[local] Abbreviation VF k c f d0 := (stTA (vfA k c f d0)).

Lemma bind_vfTA : forall {A B} (m : MDA A) (g : A -> MDA B) k1 c1 f1 k2 c2 f2 (d0 : DS),
  dspecTA (atTA d0) m (VF k1 c1 f1 d0) ->
  (forall a d1, vfA k1 c1 f1 d0 d1 -> dspecTA (atTA d1) (g a) (VF k2 c2 f2 d1)) ->
  0 <= k1 -> 0 <= c1 -> 0 <= f1 ->
  dspecTA (atTA d0) (bindD m g) (VF (k1 + k2) (c1 + c2) (f1 + f2) d0).
Proof.
  intros A B m g k1 c1 f1 k2 c2 f2 d0 Hm Hg Hk Hc Hf. eapply bind_stTA; [exact Hm|]. intros a d1 V1.
  eapply stTA_weaken; [apply Hg; exact V1|]. intros d V2. eapply vfA_trans; eauto.
Qed.
Lemma weaken_vfTA : forall {A} (m : MDA A) k c f k' c' f' (d0 : DS),
  dspecTA (atTA d0) m (VF k c f d0) -> k <= k' -> c <= c' -> f <= f' -> dspecTA (atTA d0) m (VF k' c' f' d0).
Proof. intros A m k c f k' c' f' d0 Hm Hk Hc Hf. eapply stTA_weaken; [exact Hm|]. intros d V. eapply vfA_mono; eauto. Qed.
Lemma pure_vfTA : forall {A} (g : DS -> A * DS) (d0 : DS), vfA 0 0 0 d0 (snd (g d0)) -> dspecTA (atTA d0) (pureD g) (VF 0 0 0 d0).
Proof. intros A g d0 V. eapply resTA_stTA; [apply pure_TA| exact V]. Qed.
Lemma same_vfTA : forall {A} (m : MDA A) (a : A) (d0 : DS), dspecTA (atTA d0) m (resTA a d0) -> dspecTA (atTA d0) m (VF 0 0 0 d0).
Proof. intros A m a d0 Hm. eapply resTA_stTA; [exact Hm| apply vfA_refl; lia]. Qed.
Lemma ret_vfTA : forall {A} (a : A) (d0 : DS), dspecTA (atTA d0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a) (VF 0 0 0 d0).
Proof. intros A a d0. eapply same_vfTA. apply ret_TA. Qed.
Lemma getD_vfTA : forall (d0 : DS), dspecTA (atTA d0) getD (VF 0 0 0 d0).
Proof. intros d0. eapply same_vfTA. apply getD_TA. Qed.

Ltac vfTA_by_cases d0 := destruct d0; cbn; constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).

Lemma dsl_u8_vfTA : forall (d0 : DS), dspecTA (atTA d0) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8 PStateA aptrA DslZlib.zt DslZlib.zobj) (VF 0 0 0 d0).
Proof.
  intros d0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8. apply pure_vfTA. cbn [snd].
  destruct (d_fe d0 <=? d_pc d0) eqn:E; [apply vfA_refl; lia|]. apply Z.leb_gt in E. destruct d0; cbn in E |- *.
  constructor; cbn; try reflexivity; try lia. exists []; reflexivity.
Qed.

Ltac vatomTA_basic :=
  idtac;
  lazymatch goal with
  | |- dspecTA _ (pureD _) _ => fail
  | |- dspecTA _ (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8 _ _ _ _) _ => apply dsl_u8_vfTA
  | |- dspecTA _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret _) _ => apply ret_vfTA
  | |- dspecTA _ (retD _) _ => apply ret_vfTA
  | |- dspecTA _ getD _ => apply getD_vfTA
  end.
Ltac vchainTA_with atom :=
  cbv beta;
  lazymatch goal with
  | |- dspecTA _ (bindD _ _) _ => eapply bind_vfTA; [ atom | intros; vchainTA_with atom | lia | lia | lia ]
  | |- _ => atom
  end.
Ltac vsolveTA_with atom := eapply weaken_vfTA; [ vchainTA_with atom | cbn; lia | cbn; lia | cbn; lia ].

Lemma dsl_u16_vfTA : forall (d0 : DS), dspecTA (atTA d0) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u16 PStateA aptrA DslZlib.zt DslZlib.zobj) (VF 0 0 0 d0).
Proof. intros d0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u16. vsolveTA_with vatomTA_basic. Qed.
Ltac vatomTA2 := idtac; lazymatch goal with |- dspecTA _ (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u16 _ _ _ _) _ => apply dsl_u16_vfTA | |- _ => vatomTA_basic end.
Lemma dsl_u32_vfTA : forall (d0 : DS), dspecTA (atTA d0) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32 PStateA aptrA DslZlib.zt DslZlib.zobj) (VF 0 0 0 d0).
Proof. intros d0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32. vsolveTA_with vatomTA2. Qed.
Ltac vatomTA3 := idtac; lazymatch goal with |- dspecTA _ (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32 _ _ _ _) _ => apply dsl_u32_vfTA | |- _ => vatomTA2 end.
Lemma dsl_u64_vfTA : forall (d0 : DS), dspecTA (atTA d0) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u64 PStateA aptrA DslZlib.zt DslZlib.zobj) (VF 0 0 0 d0).
Proof. intros d0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u64. vsolveTA_with vatomTA3. Qed.
Lemma fr_avail_vfTA : forall (d0 : DS), dspecTA (atTA d0) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.fr_avail PStateA aptrA DslZlib.zt DslZlib.zobj) (VF 0 0 0 d0).
Proof. intros d0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.fr_avail. apply pure_vfTA. cbn [snd]. apply vfA_refl; lia. Qed.
Lemma handle_at_vfTA : forall (d0 : DS) i, dspecTA (atTA d0) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at PStateA aptrA DslZlib.zt DslZlib.zobj i) (VF 0 0 0 d0).
Proof. intros d0 i. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at. apply pure_vfTA. cbn [snd]. apply vfA_refl; lia. Qed.
Lemma tget_vfTA : forall (d0 : DS), dspecTA (atTA d0) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget PStateA aptrA DslZlib.zt DslZlib.zobj) (VF 0 0 0 d0).
Proof. intros d0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget. apply pure_vfTA. cbn [snd]. apply vfA_refl; lia. Qed.
Lemma chk_enter_vfTA : forall (d0 : DS), dspecTA (atTA d0) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_enter PStateA aptrA DslZlib.zt DslZlib.zobj) (VF 0 1 0 d0).
Proof. intros d0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_enter. eapply resTA_stTA; [apply modify_TA|]. vfTA_by_cases d0. Qed.
Lemma chk_fail_vfTA : forall (d0 : DS), dspecTA (atTA d0) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_fail PStateA aptrA DslZlib.zt DslZlib.zobj) (VF 0 0 1 d0).
Proof. intros d0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_fail. eapply resTA_stTA; [apply modify_TA|]. vfTA_by_cases d0. Qed.
Lemma dsl_vnote_vfTA : forall (d0 : DS) line, dspecTA (atTA d0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote psa_so set_so_psa Lz line) (VF 1 0 0 d0).
Proof.
  intros d0 line. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote. eapply resTA_stTA; [apply dsl_vnote_v_TA|]. apply vnote_updA_vf; [apply Lz_line_239A| apply Lz_out_maxA].
Qed.
Lemma if_vfTA : forall {A} (b : bool) (m1 m2 : MDA A) k1 c1 f1 k2 c2 f2 (d0 : DS) P,
  dspecTA P m1 (VF k1 c1 f1 d0) -> dspecTA P m2 (VF k2 c2 f2 d0) ->
  dspecTA P (if b then m1 else m2) (VF (Z.max k1 k2) (Z.max c1 c2) (Z.max f1 f2) d0).
Proof.
  intros A b m1 m2 k1 c1 f1 k2 c2 f2 d0 P H1 H2. destruct b.
  - eapply stTA_weaken; [exact H1|]. intros d V. eapply vfA_mono; [exact V| lia| lia| lia].
  - eapply stTA_weaken; [exact H2|]. intros d V. eapply vfA_mono; [exact V| lia| lia| lia].
Qed.

(** the driver's refusal never returns *)
Lemma refuseD_tallA : forall {A} (Q : A * DS * PStateA -> Prop) (d : DS) (s : PStateA),
  tall Q (@refuseD PStateA aptrA psa_so set_so_psa A d s).
Proof.
  intros A Q d s. unfold refuseD, bindD, liftP, mbind. cbv beta.
  apply (tall_ebind (fun _ => False)); [| intros _ []].
  apply (tall_ebind (fun _ => False)); [apply tall_emptyA| intros _ []].
Qed.

Section T. Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MDA Z.
  Variable zkill_def : zstrm -> deflate_state -> MDA unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDA unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  #[local] Abbreviation TGT := (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).

  Lemma z_serD_vfTA : forall (d0 : DS) kind p n,
    dspecTA (atTA d0) (@z_serD PStateA aptrA psa_so set_so_psa zser_def zser_inf kind p n) (VF 0 0 0 d0).
  Proof.
    intros d0 kind p n. unfold z_serD. destruct p as [[bs|bs|z ds|z st]|]; try apply ret_vfTA.
    - destruct (dslp_win13 ds).
      { intros d s _. apply refuseD_tallA. }
      vsolveTA_with ltac:(idtac; lazymatch goal with |- dspecTA _ (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget _ _ _ _) _ => apply tget_vfTA | |- _ => vatomTA_basic end).
    - vsolveTA_with ltac:(idtac; lazymatch goal with |- dspecTA _ (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget _ _ _ _) _ => apply tget_vfTA | |- _ => vatomTA_basic end).
  Qed.

  Ltac vatomTA_gen self :=
    idtac;
    lazymatch goal with
    | |- dspecTA _ (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8 _ _ _ _) _ => apply dsl_u8_vfTA
    | |- dspecTA _ (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u16 _ _ _ _) _ => apply dsl_u16_vfTA
    | |- dspecTA _ (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32 _ _ _ _) _ => apply dsl_u32_vfTA
    | |- dspecTA _ (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u64 _ _ _ _) _ => apply dsl_u64_vfTA
    | |- dspecTA _ (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.fr_avail _ _ _ _) _ => apply fr_avail_vfTA
    | |- dspecTA _ (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at _ _ _ _ _) _ => apply handle_at_vfTA
    | |- dspecTA _ (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget _ _ _ _) _ => apply tget_vfTA
    | |- dspecTA _ (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_enter _ _ _ _) _ => apply chk_enter_vfTA
    | |- dspecTA _ (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_fail _ _ _ _) _ => apply chk_fail_vfTA
    | |- dspecTA _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote _ _ _ _) _ => apply dsl_vnote_vfTA
    | |- dspecTA _ (@z_serD _ _ _ _ _ _ _ _ _) _ => apply z_serD_vfTA
    | |- dspecTA _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret _) _ => apply ret_vfTA
    | |- dspecTA _ (retD _) _ => apply ret_vfTA
    | |- dspecTA _ getD _ => apply getD_vfTA
    | |- dspecTA _ (if _ then _ else _) _ => eapply if_vfTA; [vchainTA_with self | vchainTA_with self]
    | |- dspecTA _ (match ?x with _ => _ end) _ => destruct x; vchainTA_with self
    end.
  Ltac vatomTA := idtac; vatomTA_gen vatomTA.
  Ltac vsolveTA := vsolveTA_with vatomTA.

  Lemma vop_checkD_vfTA : forall (d0 : DS) sub, dspecTA (atTA d0) (vop_checkD psa_so set_so_psa TGT sub) (VF 1 0 0 d0).
  Proof. intros d0 sub. unfold vop_checkD. cbn [dtD_serialize zlib_targetDA zlib_targetD dtD_limits]. vsolveTA. Qed.

  Lemma snap_slotD_vfTA : forall (d0 : DS) i, dspecTA (atTA d0) (snap_slotD psa_so set_so_psa TGT i) (VF 1 0 0 d0).
  Proof. intros d0 i. unfold snap_slotD. cbn [dtD_serialize zlib_targetDA zlib_targetD dtD_limits]. vsolveTA. Qed.

  Lemma snap_slots_vfTA : forall (d0 : DS), dspecTA (atTA d0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep 16 (snap_slotD psa_so set_so_psa TGT)) (VF 16 0 0 d0).
  Proof.
    intros d0. eapply stTA_weaken.
    - apply (mrep_stTA _ (fun j d => vfA (Z.of_N j) 0 0 d0 d)); [| apply vfA_refl; lia].
      intros j d Hj Vj. eapply stTA_weaken; [apply snap_slotD_vfTA|]. intros d' V'.
      replace (Z.of_N (N.succ j)) with (Z.of_N j + 1) by lia. replace 0 with (0 + 0) by lia.
      eapply vfA_trans; [exact Vj| exact V'| lia| lia| lia].
    - intros d V. exact V.
  Qed.

  Ltac vatomTA_snap := idtac; lazymatch goal with |- dspecTA _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep _ _) _ => apply snap_slots_vfTA | |- _ => vatomTA_gen vatomTA_snap end.
  Lemma dsl_snapD_vfTA : forall (d0 : DS), dspecTA (atTA d0) (dsl_snapD psa_so set_so_psa TGT) (VF 17 0 0 d0).
  Proof. intros d0. unfold dsl_snapD. cbn [dtD_limits zlib_targetDA zlib_targetD]. vsolveTA_with vatomTA_snap. Qed.

  Ltac vatomTA_vop := idtac; lazymatch goal with
                      | |- dspecTA _ (dsl_snapD _ _ _) _ => apply dsl_snapD_vfTA
                      | |- dspecTA _ (vop_checkD _ _ _ _) _ => apply vop_checkD_vfTA
                      | |- _ => vatomTA_gen vatomTA_vop end.
  (** THE tall fact of a VM frame: at most 17 lines, 1 check, 1 failure; cursor within the frame; VM-private fields kept *)
  Theorem dsl_vopD_vfTA : forall (d0 : DS), dspecTA (atTA d0) (dsl_vopD psa_so set_so_psa TGT) (VF 17 1 1 d0).
  Proof. intros d0. unfold dsl_vopD. cbn [dtD_limits zlib_targetDA zlib_targetD]. vsolveTA_with vatomTA_vop. Qed.

  (** the summary: arena := [], live := 0, the line consed (and emitted) *)
  Lemma summaryD_TA : forall (d0 : DS) rep,
    dspecTA (atTA d0) (summaryD psa_so set_so_psa TGT rep)
            (resTA tt (summary_stateA RESV zstepD zkill_def zkill_inf zser_def zser_inf rep d0)).
  Proof.
    intros d0 rep. unfold summaryD, summary_stateA.
    eapply bind_TA; [apply modify_TA|]. eapply bind_TA; [apply getD_TA|]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.emit_raw.
    eapply bind_TA; [apply modify_TA|]. eapply conseq_TA; [apply emitD_TA| reflexivity| reflexivity].
  Qed.

  (** what the VM's own post-loop code keeps *)
  Record ukeepA (d0 d' : DS) : Prop := mkUkeepA {
    uk_alloc_n : d_alloc_n d' = d_alloc_n d0;  uk_arena : d_arena d' = d_arena d0;  uk_blocks : d_blocks d' = d_blocks d0;
    uk_h : d_h d' = d_h d0;  uk_t : d_t d' = d_t d0;  uk_prog : d_prog d' = d_prog d0;  uk_cfg : d_cfg d' = d_cfg d0;
    uk_repeats : d_repeats d' = d_repeats d0;  uk_terse : d_terse d' = d_terse d0;  uk_step_max : d_step_max d' = d_step_max d0;
    uk_sched32 : d_sched32 d' = d_sched32 d0;  uk_live : d_live d' = d_live d0 }.
  Lemma ukeepA_refl : forall d, ukeepA d d.  Proof. intros d. constructor; reflexivity. Qed.

  (** the unreached walk: the pure walk then at most one line *)
  Theorem dsl_unreachedD_TA : forall nb (d0 : DS), LInvA nb d0 -> loop_live d0 = false ->
    dspecTA (atTA d0) (dsl_unreachedD psa_so set_so_psa TGT) (stTA (fun d' => dinv d' /\ ukeepA d0 d')).
  Proof.
    intros nb d0 HLI Hdead. destruct HLI as [Hd Hnb Hsm Han Hob Hnc Hnf]. pose proof (di_wf _ Hd) as W.
    unfold dsl_unreachedD. cbn [dtD_limits zlib_targetDA zlib_targetD].
    eapply bind_TA; [apply getD_TA|].
    destruct (Z.leb_spec (zlength (d_prog d0)) (d_pc d0)) as [Hge|Hlt].
    - eapply resTA_stTA; [apply ret_TA|]. split; [exact Hd| apply ukeepA_refl].
    - pose proof (vw_cur _ W) as Hcur. pose proof (vw_prog _ W) as HB.
      destruct (uloop_fun_total (length (d_prog d0)) 0 d0 HB ltac:(lia) ltac:(unfold zlength; lia)) as [[n d1] E1].
      pose proof (uloop_fun_frame _ _ _ _ _ HB ltac:(lia) E1) as ([Ueq Upc Ucur] & Un & Uend).
      assert (Hc1 : 0 <= d_op_off d1 <= d_pc d1 /\ d_pc d1 <= d_fe d1 <= zlength (d_prog d0)).
      { destruct Ucur as [E|C]; [rewrite E; lia| lia]. }
      eapply bind_TA.
      { intros d s ->. rewrite unreached_loopD_eq, E1. cbn -[resTA]. split; reflexivity. }
      destruct (Z.eqb_spec n 0) as [->|Hn].
      + eapply resTA_stTA; [apply ret_TA|]. rewrite Ueq. split; [| constructor; reflexivity].
        destruct Hd as [W' L A H00]. destruct W'; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
      + set (g := fun d : DS => sd_failed (sd_n_fail (sd_n_chk d (d_n_chk d + n)) (d_n_fail d + n)) true).
        assert (Hd2 : dinv (g d1)).
        { subst g. rewrite Ueq. pose proof (vw_prog_len _ W). pose proof (vw_budget _ W).
          destruct Hd as [W' L A H00]. destruct W'; constructor; [constructor| | | | |]; cbn in *; try assumption; unfold zlength in *; try lia. }
        eapply bind_TA; [apply (modify_TA g)|].
        eapply bind_TA; [apply getD_TA|].
        eapply resTA_stTA; [apply dsl_vnote_v_TA|].
        match goal with |- context [vnote_updA Lz false ?l (g d1)] => pose proof (vnote_updA_vf Lz l (g d1) Lz_line_239A Lz_out_maxA) as V end.
        split.
        * eapply (dinv_vfA 1 0 0 (g d1)); [exact Hd2| exact V| lia| lia| lia| | |];
            subst g; rewrite Ueq; cbn; pose proof (vw_prog_len _ W); pose proof (vw_budget _ W); unfold FRAME_OUT_A, zlength in *; lia.
        * destruct V. subst g. rewrite Ueq in *. cbn in *. constructor; cbn; congruence.
  Qed.

  (** the repeat prologue: what [rinitD]'s result satisfies plus which fields carry over from the previous repeat *)
  Theorem rinitD_TA : forall nb (d0 : DS) config payload repeats terse step_max,
    inputs_okA config payload -> 1 <= repeats <= 4 -> step_max_okA step_max ->
    ginvA nb d0 -> d_arena d0 = [] -> d_blocks d0 = [] ->
    dspecTA (atTA d0) (rinitD TGT config payload repeats terse step_max)
           (stTA (fun d' => rinit_postA (d_alloc_n d0) config payload repeats terse step_max d'
                            /\ d_pc d' = 0 /\ d_sched32 d' = d_sched32 d0 /\ d_blocks d' = d_blocks d0 /\ d_out_written d' = 0 /\ d_failed d' = false
                            /\ d_saw_liberr d' = false /\ slots_emptyA d'
                            /\ (zt_heads (d_t d') = [] /\ zt_ibufs (d_t d') = [] /\ zt_ihdr (d_t d') = 0 /\ 1 <= zt_next_hid (d_t d'))
                            /\ (zt_in_ok (d_t d') = true /\ zt_out_ok (d_t d') = true /\ zt_dict_ok (d_t d') = true /\ zt_win_ok (d_t d') = true)
                            /\ (exists ar, d_arena d' = ar /\ (length ar <= 4)%nat)
                            /\ zt_win (d_t d') = arr_make (Z.of_N SC_WIN) 0)).
  Proof.
    intros nb d0 config payload repeats terse step_max IO Hr Hs G Har Hbl0. unfold step_max_okA in Hs. unfold rinitD.
    eapply bind_TA; [apply getD_TA|].
    cbn [dtD_begin dtD_limits zlib_targetDA zlib_targetD].
    set (d1 := fresh_dstate _ config payload repeats terse step_max (d_out d0) (d_sched32 d0) (d_alloc_n d0) (d_arena_calls d0) (d_blocks d0) (d_t d0)).
    assert (Hd1 : dinv d1) by (subst d1; eapply (dinv_freshA RESV zstepD zkill_def zkill_inf zser_def zser_inf); eauto).
    eapply bind_TA; [apply put_TA|].
    unfold z_beginD.
    set (Q := fun (k : nat) (d : DS) => d_budget d = 0 /\ d_step_max d = step_max /\ d_prog d = payload /\ d_cfg d = config /\ d_repeats d = repeats
                          /\ d_terse d = terse /\ d_alloc_n d = d_alloc_n d0 /\ d_out_bytes d = 0 /\ d_n_chk d = 0 /\ d_n_fail d = 0 /\ d_pc d = 0
                          /\ slots_emptyA d /\ d_sched32 d = d_sched32 d0 /\ d_blocks d = d_blocks d0 /\ d_out_written d = 0 /\ d_failed d = false
                          /\ d_saw_liberr d = false /\ exists ar, d_arena d = ar /\ (length ar <= k)%nat).
    assert (HQ1 : Q 0%nat d1).
    { subst Q d1. cbv beta. repeat (split; [reflexivity|]). exists []. split; reflexivity. }
    assert (QZ : forall k d n p, Q k d -> Q (S k) (zalloc_pushA Lz n p d)).
    { intros k d n p. subst Q. cbv beta. intros (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & QE & Q12 & Q13 & Q14 & Q15 & Q16 & (ar & Ear & Lar)).
      unfold zalloc_pushA, slots_emptyA in *. destruct d; cbn -[Z.add Z.of_N N.add N.succ] in *.
      repeat (split; [assumption|]). exists ((p, Z.of_N (DSL_ARENA_HDR Lz + n)) :: ar). subst. split; [reflexivity| cbn; lia]. }
    assert (QT : forall k d t, Q k d -> Q k (sd_t d t)).
    { intros k d t. subst Q. cbv beta. intros (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & QE & Q12 & Q13 & Q14 & Q15 & Q16 & Har').
      unfold slots_emptyA in *. destruct d; cbn in *. repeat (split; [assumption|]). exact Har'. }
    (* every one of the four grants succeeds (live = 0, 8208, 24608, 57392 < the caps): the exact state is kept *)
    assert (STEP : forall k (d : DS) n, dinv d -> Q k d -> zalloc_okA Lz n d = true ->
      dspecTA (atTA d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (amallocD RESV) Lz n) (stTvA (fun b d' => b = true /\ exists p, d' = zalloc_pushA Lz n p d))).
    { intros k d n Hd HQ Hok. eapply dspecTA_post; [apply dsl_zalloc_TA|].
      intros b d' s [(-> & Hok' & ->)|(-> & _ & p & ->)]; [rewrite Hok in Hok'; discriminate|]. split; [reflexivity| exists p; reflexivity]. }
    eapply bind_stTvA; [apply (STEP 0%nat); [exact Hd1| exact HQ1| subst d1; reflexivity]|]. intros a d2 (-> & p1 & ->).
    pose proof (dinv_zalloc_pushA _ SC_IN p1 Hd1 ltac:(subst d1; reflexivity)) as Hd2. pose proof (QZ _ _ SC_IN p1 HQ1) as HQ2.
    eapply bind_stTvA; [apply (STEP 1%nat); [exact Hd2| exact HQ2| subst d1; reflexivity]|]. intros b d3 (-> & p2 & ->).
    pose proof (dinv_zalloc_pushA _ SC_OUT p2 Hd2 ltac:(subst d1; reflexivity)) as Hd3. pose proof (QZ _ _ SC_OUT p2 HQ2) as HQ3.
    eapply bind_stTvA; [apply (STEP 2%nat); [exact Hd3| exact HQ3| subst d1; reflexivity]|]. intros c d4 (-> & p3 & ->).
    pose proof (dinv_zalloc_pushA _ SC_DICT p3 Hd3 ltac:(subst d1; reflexivity)) as Hd4. pose proof (QZ _ _ SC_DICT p3 HQ3) as HQ4.
    eapply bind_stTvA; [apply (STEP 3%nat); [exact Hd4| exact HQ4| subst d1; reflexivity]|]. intros w d5 (-> & p4 & ->).
    pose proof (dinv_zalloc_pushA _ SC_WIN p4 Hd4 ltac:(subst d1; reflexivity)) as Hd5. pose proof (QZ _ _ SC_WIN p4 HQ4) as HQ5.
    set (d5 := zalloc_pushA Lz SC_WIN p4 _) in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput. eapply resTA_stTA; [apply modify_TA|].
    match goal with |- _ (sd_t d5 ?t) /\ _ => pose proof (QT _ d5 t HQ5) as HQ6; set (d6 := sd_t d5 t) in * end.
    assert (Hd6 : dinv d6) by (subst d6; apply dinv_sd_tA; exact Hd5).
    assert (HT6 : (zt_heads (d_t d6) = [] /\ zt_ibufs (d_t d6) = [] /\ zt_ihdr (d_t d6) = 0 /\ 1 <= zt_next_hid (d_t d6))
                  /\ (zt_in_ok (d_t d6) = true /\ zt_out_ok (d_t d6) = true /\ zt_dict_ok (d_t d6) = true /\ zt_win_ok (d_t d6) = true))
      by (subst d6; cbn; repeat split; try reflexivity; lia).
    assert (HW6 : zt_win (d_t d6) = arr_make (Z.of_N SC_WIN) 0) by (subst d6; reflexivity).
    clearbody d6. subst Q. cbv beta in HQ6. destruct HQ6 as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & HE6 & E12 & E13 & E14 & E15 & E16 & E17).
    destruct G as [GH GS GA GNB].
    destruct HT6 as [HT6a HT6b].
    split; [| split; [exact E11|]; repeat (split; [assumption|]); exact HW6].
    unfold rinit_postA. rewrite E1, E2, E3, E4, E5, E6.
    split; [| repeat apply conj; try reflexivity].
    - constructor; try assumption; try exact I; rewrite ?E1, ?E2, ?E7, ?E8, ?E9, ?E10; unfold ARM_TICKS_MAX, FRAME_OUT_A, NB_MAX_A in *; try lia.
    - unfold loop_live. rewrite E11, E3, E1, E2. reflexivity.
  Qed.
End T.
