(* [comment removed for export]







 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv ModelInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts DslLogic VmRep CapsD ArmSpec DslPrimDFacts DslRunDFacts SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require RefuseDFacts.   (*             patch 13x's serializer refusal *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_SpineTall () := KReplay.lz_vm "#$iZI47Corelib7Numbers7BinNums1N00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec8DslMonad2MDI!snV4Spec6PState!s,&!t_Y6Malloc8ProgDeps4bptrI8!uPYZlib2zt00!sg_4zobj00I!v|^6D!v7%ds!v7&56Stdlib6NArith6BinNat1N2lt!x4_9SpineTall6dspecT!ssi3at!spkstT!us<4succK!{I?1C4!sb&9micromega;ZifyClasses;rew_iff_rev!|:,4Init5Logic2eq!wD>3add!sC<6of_nat!sF=to_nat!}Y>Z!tI/Z!sd+Int1Z3add!uq>Z01!sa<4of_N!v7B5mkrelC!v177iff_sym!t-34Znat3N2Z7inj_iff!t1B6mkapp2!smA!u\0!w^21!u:Eapp!xE29Datatypes3nat!w#>!x,'4!tm67nat_N_Z!sC9N_nat_Z!uO<9is_nonneg!tK<2leK!u-;4list01I!us5:ZM!u~,!sw$!}-$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE!slF2!}}=8positive!t98!u/13Op201K!v>A1!v}<8B!uo&C!yn@CZ!sT$Checker_sou!wZ?bool00K!sFA1!t@A=!t@0C!zJ<4find!#4_+7!~c&9MorphismsNReflexive_partial_app_m!sF&!#:Nh5tassn!tU?:respectfu!#6],7Program6Basics4flip!sD=impl!t1?@r!u`,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;&!#FbaPrimD8mrep_aux!tyE<eq!uPO8symmetry!t$IS!sT%ic!zli<!uN'_stT!#A673and!#EU?e!#:b=t!#;I;6inj_lt!#=WA7!#B|%!sMB9and!}}%!t>Be!#;-?3!sD@1!#;-E8!sJF5!sJF!#8;I5!#9/F2!#6|;6option02!|1h4mrepI!zTdPure2LI!#@A3!zL%4True!#Qn`7DslRunD9loop_live!#:=A2!t<g>dsl_unreachedDC!#S7a5ps_so!slc9set_so_ps!xpcZlibD=zlib_targetDP!xy_7ArmSpec4dinv00I:!#5Bf1T5ukeep!yUa!zd,6NB_MAXC!#U<d:d_step_max!#O8?2!t:f9d_alloc_n!#Ph<mulC!x+f=ARM_TICKS!vFj8d_budget!srf;d_out_bytes!x~i9FRAME_OUT!tmf7d_n_chk!vTin_fai!xBh5di_wf!~:_5VmRep5vm_wf!}AgTall6bind_T!#4tbMonad4getD!|&=leb!#6u]relim7zlength!xJf6d_prog!spf4d_pc!v_cPrimD3r!}Wa!wP+5bin!#;qX!zt+!#<l%?!#<h'_loopDC!#AI;!w`&!xm<eqb!vCh6modify!x#f9sd!~<$ed!ssj!#33d!#4#&s!#4se!vP+9dsl_vnoteC!#lJ^Lz!xk<3appC!#?QU6Common3Dsl8DslBytes1s!#I9'7Strings6!s-%6s!s,$02!sG45Ascii5ascii!#K5,!sf:1!tyk5udecZ!#bLA!#]:G1!#7tigetD_T!};<8leb_spec!#\f;8Boo!s{$!#9Wj8resT_s!#o;j5ret_TK!#Sv;!xJX!t551T:ukeep_ref!~/`!#=J$6vw_cur!~xgd_op_off!#:Whfe!uSe7vw_prog!yj,5Lists7ListDef6Forall!yga<!#:-%Facts?uloop_fun_totalK!#d4?!#l>/2!#UvC5Psatz06!sOK!#U|<3nat!sEC1!u2N1!#X&H3!#UV2Peano2le!#qh>!#vO$!#=T<sub!#Ld=ax!#\,75Nat!#\/'!#\x58ZifyInst@!#s7$_!tT%_eq!su>!#raE8max!#5=6!#uV%or!#q1G!xp7!#n>14!#{?9x!#s>>prod!sF>!#\J&!|=m9!|=+!#]gC!#ok=!u,$1!}zwframeI!t#k2u!#M3a!#5t%5s!#5ub!#DH,!#7Zk5sd_pc!$#C78eq_ind_r!viW3Lib5ITree5itree!$0RX!sl$Nodes4node!#\nX!tY,3Exc3ex!#?rY!#C8%5Keeps4tall!#?ih4resT!#G1<fst!sC=sn!#K2W4Spec5Monad1M!sgb4m!#PtY!sj0unr!~ilB!#Pr1!#8N5!#8%+eq!#F@A7reflect!~ch6d_liv!#A[e;arena!#@=$!tff7d_!sw$I!#L8d!u^%handle00C!swl_kind!suk7h_empt!#ULf3d_!#\-_!#`^&9hbytes_ok!stg6id!sqc!#J@+blocks!#9dfd_cf!#BF<3pow!#;gfd_repeats!|$isteps!~[in!wZi:d_n_liber!#Ojin_skip!wBilast_rc!ssf<!#p0&bas!#Apf=!#n$$written!vXidigest!|&irng!#57j3h_n!zqibi!|Vkn!sqj9d_sched32K!#6$e!#zx$1!sq_!#pW/1K!#{jp1!vPf3d_t!x2iterse!#JM73no!t2`!#@f%!#[C%_l!}Wa!st%9vw!#zF&!#UW<!$LR'!#:5:>pow_po!#U}C:pow!sJ&!#D|;:comparison!#Y5=7!sL%e!#V0D7!$$5=N!#]47!#W=27!#Vr75False!#f3k!#pr$!#xf`=!#n>&!#W'$vnote_upd!tqi=!#o;'_v_!#h'ePure<!tr+_vf!syi;Lz_line_239!sxi:Lz_out_max!$8Bivf!$1Oj7dinv_vf!#djJ5!sOK7!|hE5!#6/e<d_saw!#C0l=!#Ne%_call!#H_iout!#7v76!#[E$!#4R+!$^o2!$3bb!#Ta%:dtD_limits".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

(* ===================================================================== *)
(** ** The tall logic over [MD] *)
(* ===================================================================== *)
Definition tassn : Type := DS -> PState -> Prop.
Definition dspecT {A} (P : tassn) (m : MDP A) (Q : A -> tassn) : Prop :=
  forall d s, P d s -> tall (fun p => Q (fst (fst p)) (snd (fst p)) (snd p)) (m d s).

Definition atT (d0 : DS) : tassn := fun d _ => d = d0.
Definition resT {A} (a1 : A) (d1 : DS) : A -> tassn := fun a d _ => a = a1 /\ d = d1.
Definition stT {A} (K : DS -> Prop) : A -> tassn := fun _ d _ => K d.
Definition stTv {A} (K : A -> DS -> Prop) : A -> tassn := fun a d _ => K a d.

Lemma tall_true' : forall {R} (t : itree node (exc R)), tall (fun _ => True) t.
Proof. induction t as [[|r]|n k IH]; cbn; auto. Qed.

Lemma dspecT_post : forall {A} (m : MDP A) P (Q Q' : A -> tassn),
  dspecT P m Q -> (forall a d s, Q a d s -> Q' a d s) -> dspecT P m Q'.
Proof. intros A m P Q Q' Hm HQ d s HP. eapply tall_mono; [exact (Hm d s HP)|]. intros [[a d'] s'] H; cbn in *; auto. Qed.
Lemma dspecT_pre : forall {A} (m : MDP A) (P P' : tassn) (Q : A -> tassn),
  dspecT P m Q -> (forall d s, P' d s -> P d s) -> dspecT P' m Q.
Proof. intros A m P P' Q Hm HP d s H. apply Hm. apply HP. exact H. Qed.
Lemma dspecT_bind : forall {A B} (m : MDP A) (f : A -> MDP B) P (Q1 : A -> tassn) (Q : B -> tassn),
  dspecT P m Q1 -> (forall a, dspecT (Q1 a) (f a) Q) -> dspecT P (bindD m f) Q.
Proof.
  intros A B m f P Q1 Q Hm Hf d s HP. unfold bindD, Monad.mbind. eapply tall_ebind; [exact (Hm d s HP)|].
  intros [[a d'] s'] H1. cbn in H1 |- *. exact (Hf a d' s' H1).
Qed.
Lemma dspecT_pointwise : forall {A} (P : tassn) (m : MDP A) (Q : A -> tassn),
  (forall d s, P d s -> dspecT (fun d' s' => d' = d /\ s' = s) m Q) -> dspecT P m Q.
Proof. intros A P m Q H d s HP. apply (H d s HP). auto. Qed.

Lemma bind_T : forall {A B} (m : MDP A) (f : A -> MDP B) (P : tassn) (a1 : A) (d1 : DS) (Q : B -> tassn),
  dspecT P m (resT a1 d1) -> dspecT (atT d1) (f a1) Q -> dspecT P (bindD m f) Q.
Proof.
  intros A B m f P a1 d1 Q Hm Hf. eapply dspecT_bind; [exact Hm|]. intros a d s (-> & ->). apply Hf. reflexivity.
Qed.
Lemma conseq_T : forall {A} (m : MDP A) (d0 : DS) (a1 a2 : A) (d1 d2 : DS),
  dspecT (atT d0) m (resT a1 d1) -> a1 = a2 -> d1 = d2 -> dspecT (atT d0) m (resT a2 d2).
Proof. intros A m d0 a1 a2 d1 d2 Hm -> ->. exact Hm. Qed.
Lemma pure_T : forall {A} (f : DS -> A * DS) (d0 : DS), dspecT (atT d0) (pureD f) (resT (fst (f d0)) (snd (f d0))).
Proof. intros A f d0 d s ->. unfold pureD, Monad.mret. cbn -[fst snd]. unfold resT. destruct (f d0) as [a d1]. cbn. split; reflexivity. Qed.
Lemma modify_T : forall (f : DS -> DS) (d0 : DS), dspecT (atT d0) (modify f) (resT tt (f d0)).
Proof. intros f d0 d s ->. cbn -[resT]. split; reflexivity. Qed.
Lemma ret_T : forall {A} (a : A) (d0 : DS), dspecT (atT d0) (ret a) (resT a d0).
Proof. intros A a d0 d s ->. cbn -[resT]. split; reflexivity. Qed.
Lemma getD_T : forall (d0 : DS), dspecT (atT d0) getD (resT d0 d0).
Proof. intros d0 d s ->. cbn -[resT]. split; reflexivity. Qed.
Lemma put_T : forall (d0 d1 : DS), dspecT (atT d0) (putD d1) (resT tt d1).
Proof. intros d0 d1 d s ->. cbn -[resT]. split; reflexivity. Qed.
(** every effect-only action keeps the D-state, whatever the kernel answers *)
Lemma liftP_T : forall {A} (ma : Monad.M PState A) (d0 : DS), dspecT (atT d0) (liftP ma) (stTv (fun _ d => d = d0)).
Proof.
  intros A ma d0 d s ->. unfold liftP, Monad.mbind. eapply tall_ebind; [apply tall_true'|]. intros [a s'] _. cbn. reflexivity.
Qed.
Lemma emitD_T : forall (d0 : DS) bs, dspecT (atT d0) (emitD ps_so set_so_ps bs) (resT tt d0).
Proof. intros d0 bs. eapply dspecT_post; [apply liftP_T|]. intros [] d s ->. split; reflexivity. Qed.
Lemma unr_T : forall {A} (P : tassn) (Q : A -> tassn), dspecT P (unrD (A:=A)) Q.
Proof. intros A P Q d s _. exact I. Qed.

Lemma bind_stT : forall {A B} (m : MDP A) (f : A -> MDP B) (P : tassn) (K : DS -> Prop) (Q : B -> tassn),
  dspecT P m (stT K) -> (forall a d1, K d1 -> dspecT (atT d1) (f a) Q) -> dspecT P (bindD m f) Q.
Proof. intros A B m f P K Q Hm Hf. eapply dspecT_bind; [exact Hm|]. intros a d s HK. apply (Hf a d HK). reflexivity. Qed.
Lemma bind_stTv : forall {A B} (m : MDP A) (f : A -> MDP B) (P : tassn) (K : A -> DS -> Prop) (Q : B -> tassn),
  dspecT P m (stTv K) -> (forall a d1, K a d1 -> dspecT (atT d1) (f a) Q) -> dspecT P (bindD m f) Q.
Proof. intros A B m f P K Q Hm Hf. eapply dspecT_bind; [exact Hm|]. intros a d s HK. apply (Hf a d HK). reflexivity. Qed.
Lemma resT_stT : forall {A} (m : MDP A) P (a1 : A) (d1 : DS) (K : DS -> Prop),
  dspecT P m (resT a1 d1) -> K d1 -> dspecT P m (stT K).
Proof. intros A m P a1 d1 K Hm HK. eapply dspecT_post; [exact Hm|]. intros a d s (-> & ->). exact HK. Qed.
Lemma resT_stTv : forall {A} (m : MDP A) P (a1 : A) (d1 : DS) (K : A -> DS -> Prop),
  dspecT P m (resT a1 d1) -> K a1 d1 -> dspecT P m (stTv K).
Proof. intros A m P a1 d1 K Hm HK. eapply dspecT_post; [exact Hm|]. intros a d s (-> & ->). exact HK. Qed.
Lemma stT_weaken : forall {A} (m : MDP A) P (K K' : DS -> Prop),
  dspecT P m (stT K) -> (forall d, K d -> K' d) -> dspecT P m (stT (A:=A) K').
Proof. intros A m P K K' Hm HK. eapply dspecT_post; [exact Hm|]. intros a d s H. apply HK. exact H. Qed.
Lemma stTv_weaken : forall {A} (m : MDP A) P (K K' : A -> DS -> Prop),
  dspecT P m (stTv K) -> (forall a d, K a d -> K' a d) -> dspecT P m (stTv K').
Proof. intros A m P K K' Hm HK. eapply dspecT_post; [exact Hm|]. intros a d s H. apply HK. exact H. Qed.

Lemma mrep_aux_stT : forall {A} (f : N -> MDP A) (Inv : N -> DS -> Prop) k i acc (d0 : DS),
  (forall j d, (i <= j < i + N.of_nat k)%N -> Inv j d -> dspecT (atT d) (f j) (stT (Inv (N.succ j)))) ->
  Inv i d0 -> dspecT (atT d0) (mrep_aux k i f acc) (stT (Inv (i + N.of_nat k)%N)).
Proof.
  intros A f Inv k. induction k as [|k IH]; intros i acc d0 Hf H0; cbn [mrep_aux].
  - eapply resT_stT; [apply ret_T|]. rewrite N.add_0_r. exact H0.
  - eapply bind_stT; [apply Hf; [lia| exact H0]|]. intros y d1 H1.
    replace (i + N.of_nat (S k))%N with (N.succ i + N.of_nat k)%N by lia.
    apply IH; [| exact H1]. intros j d Hj. apply Hf. lia.
Qed.
Lemma mrep_stT : forall {A} (f : N -> MDP A) (Inv : N -> DS -> Prop) n (d0 : DS),
  (forall j d, (j < n)%N -> Inv j d -> dspecT (atT d) (f j) (stT (Inv (N.succ j)))) ->
  Inv 0%N d0 -> dspecT (atT d0) (mrep n f) (stT (Inv n)).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_SpineTall ()) [] "##Mcp%1p%2p'2p200g0000S1!s-$NS11g001VS12g002_S13g003hS14g004iS15f1O5pB1000Q!s[$5lQ13Q14Q15O3S16p-0!sE%S17!s/'8Q10Q16!s+%g0078S19f1f3O2f5f2f1O2g007TS1:f8g008aS1;f2O1f7f3O1g009kS1<f8f6g00;5f3O1O1O2O4!t0%!s+%i201dpB1120i211j!s1$1f3g00;SS1=!t5&<1S1>g00<\S1?!u:%=6S1@Q1=g00=SS1Ag00>3S1B!t6%S1CO2S1Df3O3S1EQ1?g00>SS1Fg00?1S1Gg00?NS1Hg00?lS1I!s^$2S1JQ!s2&3g00@JS1K!uy$FQ!tG$O1Q1I!s1$FO1!s?$0g00@o!s9%Q1If1!sI$f0O1O3!sZ%f1f0!st$AL!s1$2O3i221ypB0122i231x!s1$3Q1DQ1Jg00AmS1L!t+%!tK'!s%%@!tL$!s%%Gg00BSS1MQ1=Q!u>$C4S1N!sN$HO2S1OQ1C!uC&g00CNS1Pg00D3S1Q!s|-Ag00DRS1R!s{$Ff0!tZ%g00E2S1SQ!vp%!sn&Q1P!sa$Q!sd'B!s\$R!s_2OS1Tf3!sZ+!tb%!w$+UO<O<OB!sG-UO<g00ElS1V!t|&FOS1WQ1H!s]-XQ!x'$FkS1Yg00GKS1Z!sR$H7S1[Q!s3'WS1\Q1F!yO&I5S1]!ws$g00ISS1^g00J7S1_!s;'JbS1`g00KAS1aQ1ag00KaS1bg00LAS1c!tD%LlS1d!s1%MO!w%,eg00N2S1f!sA%NUS1gO2S1h!x^$O:Q1hO4g00OaS1iO7g00PAQ!tJ&Q1bO2S1jg00Pcf0f2Q1Ng00QUS1kg00R5S1lO2!yY$!s6$Uf0f2O2Q1lO3dg00SA!tV%f1O3O4S1mi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!w}$7!{H'FQ1GQ1Hf0O2f0O3!}F$7f0Q1If5O1O1i287__arith!sm$8i294cstr!s4$9O4Q!||$!y<$@!zX$AQ1Bf4!~[%f4!v7$S`S1nQ11Q12!#47'Q1[f8O1O5S1o!s2&g00T[S1p!#4A&qp-0i2:1Q!td$:S1r!t8$oO1S1sg00UgS1tQ!sM$!s?$qO1S1ug00VNp-0!s%%g00VlS1vO4S1wO4S1xQ1:!t>&Q1;!tw$2Q1nQ1pQ!tW%9O1Q!tR,y!#6&$12:!s8'z!t:$pO1Q1t!sY$rQ1sQ1xO4S1{!t',O1S1|g00WJS1}!t+$!uu49O1O!s/$:!tA-!t>2!tD'~!t<$pQ!tM/{O4S20g00X7S21Q1~Q!s4%mS22!sR'{Q22!tt'x!s2$!vM%wg00Yd!s1$vg00ZUO3O4!s$$3Q1|O4!v:&g00[FS23!su$!vL&O8g00\2!uD/f8Q1Bf5O1Q1=f7Q1Y!ux$9S24Q23Q1oQ24O2Q1<!v:&f6!ys$!s80!yU0!z9$O2S25O1S26O2Q1}Q17Q1yi2;1K!v?$;S27!v3$7Q1q!v3$7O1S28Q1uO4S29Q21Q27Q29!ul$!sK%ug00]@S2:!yC$!uc%!tQ'!te'Q26!t<$8!t'$0!sa$!#8Y%28O4S2;Q21Q18Q2;!t$$!sH$28Q2:!tP$O4O3f6f5Q25g00]o!sG$!sf%g00^Z!sp&5f5f0O6O7O7O;i2<5lemma!}R$<f0g00_If7!sn$!|\%!v:$Yf7O1f3!#=:'`\S2<g00a7S2=Q!#<+$Q19f1!vk06!#<w%2!#=`&Q1>Q19f2f7O2g00aSS2>Q1If2!#8F$7!wa%!#;N'9Q1IQ2>g00aoS2?f2!sR+!#87&2!ws%@f7!sf&!sA,!ss$S2AO<g00bOQ2<Q!ty%2O2S2B!tV$!t|07!|I$2CO2S2DO2S2EO2Q2<Q!#8m'!t;&FQ!u'-G!sB&7!u_'S2Gg00c6Q2BQ2EQ!sT7!#:`'!s10I!tO'HO1S2IO2S2J!v+/2=Q1IQ1Wg00c_!#<x$Q1O!v2,2@O<!vZ5Q!vU/2@Q2DQ2JQ!#>2EQ!#>,&Q1OQ2CQ2IQ1PQ!#=g0Q!#=b2Q!#=]$7O1Q2H!#=YEQ1T!x$,2A!#=E$O<O6f0O4Q2GQ!#==$Q1XQ1V!#5v$!wS'9O1O2p-!t[+YQ1ZO1Q!#=6+d!#9Z$\Q1Ff2O2f!s:$!#=8$O4Q!#=B+e;!#;n+`Q1a!s%$bg00e_!s?:fC!s?7f4O6Q1^!sA7Q1c!tZ$hg00fgS2KQ1d!s7$eQ!#=g&gNQ1g!yv%LO3O4Q1iO7O7g00h3Q1aO1!t%CQ2KQ2L!s_'8Q1jQ1m!#=7$!#='$!#<z$!#<r$i2=4__x2!s4$=i2>4__p!#=6$>!vr,2<f2Q2>f0!#=@%!{H&Q2>f1f2O2!#8v'127!s+$=!s+$!sW$!wm'6!~1%If;!~A%6O1f3O4!#=h&?5cstr0!s5$?!#=o$i2@3Hj!s9%@O4O3i2A2Hj!tk$A!s+$!yS%1f1O9O2i2B1H!sS$B!#;I%6O1Q!#J?$g00hU!#8|/6f3f5O7!#6z%6O1f4!#C|$O4ei2C2H!t&%Ci2D2Hf!s2$Di2E2d!s>%Ei2F1n!s1$Fi2G3Inv!s3$Gi2H1!sU%Hi2I1!tv%Io").
Qed.

(** the bridge to the machine: a refinement of [m d] is strengthened by a tall fact about [m] at [d] *)
Lemma implMD_tall : forall segs {A} (m : MDP A) (d : DS) (s : PState) (K : A -> DS -> Prop)
    (Q : A * DS -> PState -> machine_state -> Prop) ms,
  implM segs (m d) s Q ms -> dspecT (atT d) m (stTv K) ->
  implM segs (m d) s (fun r s' ms' => Q r s' ms' /\ K (fst r) (snd r)) ms.
Proof.
  intros segs A m d s K Q ms Hm HT. unfold implM in *.
  eapply impl_epost_mono; [eapply impl_tall; [exact Hm| exact (HT d s eq_refl)]|].
  intros [[a d'] s'] ms' [HQ HK]. cbn in *. auto.
Qed.

Lemma implMD_tallR : forall segs {A} (m : MDP A) (d : DS) (s : PState) (a1 : A) (d1 : DS)
    (Q : A * DS -> PState -> machine_state -> Prop) ms,
  implM segs (m d) s Q ms -> dspecT (atT d) m (resT a1 d1) ->
  implM segs (m d) s (fun r s' ms' => Q r s' ms' /\ (fst r = a1 /\ snd r = d1)) ms.
Proof. intros segs A m d s a1 d1 Q ms Hm HT. apply (implMD_tall segs m d s (fun a d' => a = a1 /\ d' = d1) Q ms Hm). exact HT. Qed.

Lemma implMD_tallS : forall segs {A} (m : MDP A) (d : DS) (s : PState) (K : DS -> Prop)
    (Q : A * DS -> PState -> machine_state -> Prop) ms,
  implM segs (m d) s Q ms -> dspecT (atT d) m (stT K) ->
  implM segs (m d) s (fun r s' ms' => Q r s' ms' /\ K (snd r)) ms.
Proof. intros segs A m d s K Q ms Hm HT. apply (implMD_tall segs m d s (fun _ d' => K d') Q ms Hm). exact HT. Qed.

(* ===================================================================== *)
(* [comment removed for export] *)
(* ===================================================================== *)
Lemma dsl_vnote_v_T : forall L (d0 : DS) fold line,
  dspecT (atT d0) (dsl_vnote_v ps_so set_so_ps L fold line) (resT tt (vnote_upd L fold line d0)).
Proof.
  intros L d0 fold line. unfold dsl_vnote_v.
  eapply bind_T; [apply getD_T|].
  eapply bind_T; [apply modify_T|].
  unfold vnote_upd. destruct (d_terse d0) eqn:Et.
  - apply ret_T.
  - destruct (Z.of_N (DSL_OUT_MAX L) <? d_out_written d0 + zlength (note_clip L line)) eqn:Ec.
    + apply ret_T.
    + eapply bind_T; [apply modify_T|]. cbn [d_out_written d_out d_digest d_out_bytes sd_out_bytes sd_digest].
      eapply conseq_T; [apply emitD_T| reflexivity|]. destruct d0; reflexivity.
Qed.

Lemma dsl_zalloc_T : forall L (d0 : DS) n,
  dspecT (atT d0) (dsl_zalloc raw_malloc L n)
         (fun b d s => (b = false /\ zalloc_ok L n d0 = false /\ d = d0) \/ (b = true /\ zalloc_ok L n d0 = true /\ exists p, d = zalloc_push L n p d0)).
Proof.
  intros L d0 n. unfold dsl_zalloc, zalloc_ok.
  eapply bind_T; [apply getD_T|].
  destruct (DSL_BUF_MAX L <? n)%N eqn:E1.
  { eapply dspecT_post; [apply ret_T|]. intros b d s [-> ->]. left. auto. }
  destruct (DSL_LIVE_MAX L <? Z.to_N (d_live d0) + (DSL_ARENA_HDR L + n))%N eqn:E2.
  { eapply dspecT_post; [apply ret_T|]. intros b d s [-> ->]. left. auto. }
  eapply bind_stTv; [apply liftP_T|]. intros [p|] d1 ->.
  - eapply bind_T; [apply modify_T|]. eapply dspecT_post; [apply ret_T|]. intros b d s [-> ->]. right.
    split; [reflexivity|]. split; [reflexivity|]. exists p. reflexivity.
  - apply unr_T.
Qed.

(* ===================================================================== *)
(** ** VM steps as [vf] triples (cf. SpineFactsP) *)
(* ===================================================================== *)
#[local] Abbreviation VF k c f d0 := (stT (vf k c f d0)).

Lemma bind_vfT : forall {A B} (m : MDP A) (g : A -> MDP B) k1 c1 f1 k2 c2 f2 (d0 : DS),
  dspecT (atT d0) m (VF k1 c1 f1 d0) ->
  (forall a d1, vf k1 c1 f1 d0 d1 -> dspecT (atT d1) (g a) (VF k2 c2 f2 d1)) ->
  0 <= k1 -> 0 <= c1 -> 0 <= f1 ->
  dspecT (atT d0) (bindD m g) (VF (k1 + k2) (c1 + c2) (f1 + f2) d0).
Proof.
  intros A B m g k1 c1 f1 k2 c2 f2 d0 Hm Hg Hk Hc Hf. eapply bind_stT; [exact Hm|]. intros a d1 V1.
  eapply stT_weaken; [apply Hg; exact V1|]. intros d V2. eapply vf_trans; eauto.
Qed.
Lemma weaken_vfT : forall {A} (m : MDP A) k c f k' c' f' (d0 : DS),
  dspecT (atT d0) m (VF k c f d0) -> k <= k' -> c <= c' -> f <= f' -> dspecT (atT d0) m (VF k' c' f' d0).
Proof. intros A m k c f k' c' f' d0 Hm Hk Hc Hf. eapply stT_weaken; [exact Hm|]. intros d V. eapply vf_mono; eauto. Qed.
Lemma pure_vfT : forall {A} (g : DS -> A * DS) (d0 : DS), vf 0 0 0 d0 (snd (g d0)) -> dspecT (atT d0) (pureD g) (VF 0 0 0 d0).
Proof. intros A g d0 V. eapply resT_stT; [apply pure_T| exact V]. Qed.
Lemma same_vfT : forall {A} (m : MDP A) (a : A) (d0 : DS), dspecT (atT d0) m (resT a d0) -> dspecT (atT d0) m (VF 0 0 0 d0).
Proof. intros A m a d0 Hm. eapply resT_stT; [exact Hm| apply vf_refl; lia]. Qed.
Lemma ret_vfT : forall {A} (a : A) (d0 : DS), dspecT (atT d0) (ret a) (VF 0 0 0 d0).
Proof. intros A a d0. eapply same_vfT. apply ret_T. Qed.
Lemma getD_vfT : forall (d0 : DS), dspecT (atT d0) getD (VF 0 0 0 d0).
Proof. intros d0. eapply same_vfT. apply getD_T. Qed.

Ltac vfT_by_cases d0 := destruct d0; cbn; constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).

Lemma dsl_u8_vfT : forall (d0 : DS), dspecT (atT d0) (@dsl_u8 PState bptr zt zobj) (VF 0 0 0 d0).
Proof.
  intros d0. unfold dsl_u8. apply pure_vfT. cbn [snd].
  destruct (d_fe d0 <=? d_pc d0) eqn:E; [apply vf_refl; lia|]. apply Z.leb_gt in E. destruct d0; cbn in E |- *.
  constructor; cbn; try reflexivity; try lia. exists []; reflexivity.
Qed.

Ltac vatomT_basic :=
  idtac;
  lazymatch goal with
  | |- dspecT _ (pureD _) _ => fail
  | |- dspecT _ (@dsl_u8 _ _ _ _) _ => apply dsl_u8_vfT
  | |- dspecT _ (ret _) _ => apply ret_vfT
  | |- dspecT _ (retD _) _ => apply ret_vfT
  | |- dspecT _ getD _ => apply getD_vfT
  end.
Ltac vchainT_with atom :=
  cbv beta;
  lazymatch goal with
  | |- dspecT _ (bindD _ _) _ => eapply bind_vfT; [ atom | intros; vchainT_with atom | lia | lia | lia ]
  | |- _ => atom
  end.
Ltac vsolveT_with atom := eapply weaken_vfT; [ vchainT_with atom | cbn; lia | cbn; lia | cbn; lia ].

Lemma dsl_u16_vfT : forall (d0 : DS), dspecT (atT d0) (@dsl_u16 PState bptr zt zobj) (VF 0 0 0 d0).
Proof. intros d0. unfold dsl_u16. vsolveT_with vatomT_basic. Qed.
Ltac vatomT2 := idtac; lazymatch goal with |- dspecT _ (@dsl_u16 _ _ _ _) _ => apply dsl_u16_vfT | |- _ => vatomT_basic end.
Lemma dsl_u32_vfT : forall (d0 : DS), dspecT (atT d0) (@dsl_u32 PState bptr zt zobj) (VF 0 0 0 d0).
Proof. intros d0. unfold dsl_u32. vsolveT_with vatomT2. Qed.
Ltac vatomT3 := idtac; lazymatch goal with |- dspecT _ (@dsl_u32 _ _ _ _) _ => apply dsl_u32_vfT | |- _ => vatomT2 end.
Lemma dsl_u64_vfT : forall (d0 : DS), dspecT (atT d0) (@dsl_u64 PState bptr zt zobj) (VF 0 0 0 d0).
Proof. intros d0. unfold dsl_u64. vsolveT_with vatomT3. Qed.
Lemma fr_avail_vfT : forall (d0 : DS), dspecT (atT d0) (@fr_avail PState bptr zt zobj) (VF 0 0 0 d0).
Proof. intros d0. unfold fr_avail. apply pure_vfT. cbn [snd]. apply vf_refl; lia. Qed.
Lemma handle_at_vfT : forall (d0 : DS) i, dspecT (atT d0) (@handle_at PState bptr zt zobj i) (VF 0 0 0 d0).
Proof. intros d0 i. unfold handle_at. apply pure_vfT. cbn [snd]. apply vf_refl; lia. Qed.
Lemma tget_vfT : forall (d0 : DS), dspecT (atT d0) (@tget PState bptr zt zobj) (VF 0 0 0 d0).
Proof. intros d0. unfold tget. apply pure_vfT. cbn [snd]. apply vf_refl; lia. Qed.
Lemma chk_enter_vfT : forall (d0 : DS), dspecT (atT d0) (@chk_enter PState bptr zt zobj) (VF 0 1 0 d0).
Proof. intros d0. unfold chk_enter. eapply resT_stT; [apply modify_T|]. vfT_by_cases d0. Qed.
Lemma chk_fail_vfT : forall (d0 : DS), dspecT (atT d0) (@chk_fail PState bptr zt zobj) (VF 0 0 1 d0).
Proof. intros d0. unfold chk_fail. eapply resT_stT; [apply modify_T|]. vfT_by_cases d0. Qed.
Lemma dsl_vnote_vfT : forall (d0 : DS) line, dspecT (atT d0) (dsl_vnote ps_so set_so_ps Lz line) (VF 1 0 0 d0).
Proof.
  intros d0 line. unfold dsl_vnote. eapply resT_stT; [apply dsl_vnote_v_T|]. apply vnote_upd_vf; [apply Lz_line_239| apply Lz_out_max].
Qed.
Lemma if_vfT : forall {A} (b : bool) (m1 m2 : MDP A) k1 c1 f1 k2 c2 f2 (d0 : DS) P,
  dspecT P m1 (VF k1 c1 f1 d0) -> dspecT P m2 (VF k2 c2 f2 d0) ->
  dspecT P (if b then m1 else m2) (VF (Z.max k1 k2) (Z.max c1 c2) (Z.max f1 f2) d0).
Proof.
  intros A b m1 m2 k1 c1 f1 k2 c2 f2 d0 P H1 H2. destruct b.
  - eapply stT_weaken; [exact H1|]. intros d V. eapply vf_mono; [exact V| lia| lia| lia].
  - eapply stT_weaken; [exact H2|]. intros d V. eapply vf_mono; [exact V| lia| lia| lia].
Qed.

Section T.
  Variable zstepD : N -> MDP Z.
  Variable zkill_def : zstrm -> deflate_state -> MDP unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDP unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).

  Lemma z_serD_vfT : forall (d0 : DS) kind p n,
    dspecT (atT d0) (@z_serD PState bptr ps_so set_so_ps zser_def zser_inf kind p n) (VF 0 0 0 d0).
  Proof.
    intros d0 kind p n. unfold z_serD. destruct p as [[bs|bs|z ds|z st]|]; try apply ret_vfT.
    - destruct (dslp_win13 ds).   (*           , patch 13x: the refusal never returns *)
      { intros d s _. apply RefuseDFacts.refuseD_tall. }
      vsolveT_with ltac:(idtac; lazymatch goal with |- dspecT _ (@tget _ _ _ _) _ => apply tget_vfT | |- _ => vatomT_basic end).
    - vsolveT_with ltac:(idtac; lazymatch goal with |- dspecT _ (@tget _ _ _ _) _ => apply tget_vfT | |- _ => vatomT_basic end).
  Qed.

  Ltac vatomT_gen self :=
    idtac;
    lazymatch goal with
    | |- dspecT _ (@dsl_u8 _ _ _ _) _ => apply dsl_u8_vfT
    | |- dspecT _ (@dsl_u16 _ _ _ _) _ => apply dsl_u16_vfT
    | |- dspecT _ (@dsl_u32 _ _ _ _) _ => apply dsl_u32_vfT
    | |- dspecT _ (@dsl_u64 _ _ _ _) _ => apply dsl_u64_vfT
    | |- dspecT _ (@fr_avail _ _ _ _) _ => apply fr_avail_vfT
    | |- dspecT _ (@handle_at _ _ _ _ _) _ => apply handle_at_vfT
    | |- dspecT _ (@tget _ _ _ _) _ => apply tget_vfT
    | |- dspecT _ (@chk_enter _ _ _ _) _ => apply chk_enter_vfT
    | |- dspecT _ (@chk_fail _ _ _ _) _ => apply chk_fail_vfT
    | |- dspecT _ (dsl_vnote _ _ _ _) _ => apply dsl_vnote_vfT
    | |- dspecT _ (@z_serD _ _ _ _ _ _ _ _ _) _ => apply z_serD_vfT
    | |- dspecT _ (ret _) _ => apply ret_vfT
    | |- dspecT _ (retD _) _ => apply ret_vfT
    | |- dspecT _ getD _ => apply getD_vfT
    | |- dspecT _ (if _ then _ else _) _ => eapply if_vfT; [vchainT_with self | vchainT_with self]
    | |- dspecT _ (match ?x with _ => _ end) _ => destruct x; vchainT_with self
    end.
  Ltac vatomT := idtac; vatomT_gen vatomT.
  Ltac vsolveT := vsolveT_with vatomT.

  Lemma vop_checkD_vfT : forall (d0 : DS) sub, dspecT (atT d0) (vop_checkD ps_so set_so_ps TGT sub) (VF 1 0 0 d0).
  Proof. intros d0 sub. unfold vop_checkD. cbn [dtD_serialize zlib_targetDP zlib_targetD dtD_limits]. vsolveT. Qed.

  Lemma snap_slotD_vfT : forall (d0 : DS) i, dspecT (atT d0) (snap_slotD ps_so set_so_ps TGT i) (VF 1 0 0 d0).
  Proof. intros d0 i. unfold snap_slotD. cbn [dtD_serialize zlib_targetDP zlib_targetD dtD_limits]. vsolveT. Qed.

  Lemma snap_slots_vfT : forall (d0 : DS), dspecT (atT d0) (mrep 16 (snap_slotD ps_so set_so_ps TGT)) (VF 16 0 0 d0).
  Proof.
    intros d0. eapply stT_weaken.
    - apply (mrep_stT _ (fun j d => vf (Z.of_N j) 0 0 d0 d)); [| apply vf_refl; lia].
      intros j d Hj Vj. eapply stT_weaken; [apply snap_slotD_vfT|]. intros d' V'.
      replace (Z.of_N (N.succ j)) with (Z.of_N j + 1) by lia. replace 0 with (0 + 0) by lia. eapply vf_trans; [exact Vj| exact V'| lia| lia| lia].
    - intros d V. exact V.
  Qed.

  Ltac vatomT_snap := idtac; lazymatch goal with |- dspecT _ (mrep _ _) _ => apply snap_slots_vfT | |- _ => vatomT_gen vatomT_snap end.
  Lemma dsl_snapD_vfT : forall (d0 : DS), dspecT (atT d0) (dsl_snapD ps_so set_so_ps TGT) (VF 17 0 0 d0).
  Proof. intros d0. unfold dsl_snapD. cbn [dtD_limits zlib_targetDP zlib_targetD]. vsolveT_with vatomT_snap. Qed.

  Ltac vatomT_vop := idtac; lazymatch goal with
                     | |- dspecT _ (dsl_snapD _ _ _) _ => apply dsl_snapD_vfT
                     | |- dspecT _ (vop_checkD _ _ _ _) _ => apply vop_checkD_vfT
                     | |- _ => vatomT_gen vatomT_vop end.
  (** THE tall fact of a VM frame: at most 17 lines, 1 check, 1 failure; cursor within the frame; VM-private fields kept *)
  Theorem dsl_vopD_vfT : forall (d0 : DS), dspecT (atT d0) (dsl_vopD ps_so set_so_ps TGT) (VF 17 1 1 d0).
  Proof. intros d0. unfold dsl_vopD. cbn [dtD_limits zlib_targetDP zlib_targetD]. vsolveT_with vatomT_vop. Qed.

  (** the summary: arena := [], live := 0, the line consed (and emitted) *)
  Lemma summaryD_T : forall (d0 : DS) rep,
    dspecT (atT d0) (summaryD ps_so set_so_ps TGT rep) (resT tt (summary_state zstepD zkill_def zkill_inf zser_def zser_inf rep d0)).
  Proof.
    intros d0 rep. unfold summaryD, summary_state.
    eapply bind_T; [apply modify_T|]. eapply bind_T; [apply getD_T|]. unfold emit_raw.
    eapply bind_T; [apply modify_T|]. eapply conseq_T; [apply emitD_T| reflexivity| reflexivity].
  Qed.

  (** what the VM's own post-loop code keeps: everything the glue's bookkeeping reads later *)
  Record ukeep (d0 d' : DS) : Prop := mkUkeep {
    uk_alloc_n : d_alloc_n d' = d_alloc_n d0;  uk_arena : d_arena d' = d_arena d0;  uk_blocks : d_blocks d' = d_blocks d0;
    uk_h : d_h d' = d_h d0;  uk_t : d_t d' = d_t d0;  uk_prog : d_prog d' = d_prog d0;  uk_cfg : d_cfg d' = d_cfg d0;
    uk_repeats : d_repeats d' = d_repeats d0;  uk_terse : d_terse d' = d_terse d0;  uk_step_max : d_step_max d' = d_step_max d0;
    uk_sched32 : d_sched32 d' = d_sched32 d0;  uk_live : d_live d' = d_live d0 }.
  Lemma ukeep_refl : forall d, ukeep d d.  Proof. intros d. constructor; reflexivity. Qed.

  #[local] Abbreviation libT := (fun _ : DS => True).

  (** the unreached walk: the pure walk then at most one line *)
  Theorem dsl_unreachedD_T : forall nb (d0 : DS), LI libT nb d0 -> loop_live d0 = false ->
    dspecT (atT d0) (dsl_unreachedD ps_so set_so_ps TGT) (stT (fun d' => dinv d' /\ ukeep d0 d')).
  Proof.
    ltac2:(KReplay.run1z_chk (kr_t_SpineTall ()) [] "#/-Dp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3p'4g00>SS10g005lg002_S11g003hS12g004iS13O3S14g00i_S15Q!s1$jjS16pB0000S17f1f0O3g00<\S18g00QUS19g00kFQ11Q12Q13f1O4g00lTS1:O3Q15Q17f3f2g007TS1;g00KAS1<g008aS1=f3O1g00m4g001VS1>!sp+g00nGS1?g00oMS1@g010Wp,6zstepDp,9zkill_def!s2+infp,8zser!s=%!s1%infO5S1AO7S1Bg009kS1CQ1<!uY%`\S1Dg011jS1Ef0O1g0135S1Ff4f0O2O2i202d'pB0120O2O4f1Q1Ef:O1Q16Q1Dg00FOS1Gg00?NS1Hf=O2S1IQ1Gf=g014EO2O2Q1Gg015RS1J!vH,=O4g016`S1Kg00gNS1LQ!s%Og00NUS1MO1O1S1NO1S1OO1S1PO1S1QO1S1R!sA%S!s,%T!s,%U!s,%V!s,%WO1S1X!tp'7>S1Y!tp,>!x:$?1S1Zf?g018KS1[g018hg01::S1\!sR0O2!ub,;FS1]!sD,?O4Q!sa$<UQ!s\/?!s\%!sZ%=eS1^!sB,@O4!sR0@O4!sP'?0S1_!s@,A!sP2AO4O2g01@<fBf7!s1$AFS1`!sE&BO3g01BPS1aQ14Q1<g01C]Q!z:-O4S1b!sB$9g000N!sB/Q1<O5S1cg01DgS1dg01EDS1eQ10g01FLS1f!tX,0O4S1g!tP$GVS1h!s@2iO2S1jg01H^!t12g00OaS1kO6S1lg01IgS1m!sJ10!u0%K2S1n!s@/g01LFS1o!sH$gO2Q1HO6S1p!s6$9Q!u0$LfS1qf0Q1HO2S1rQ1lQ!t,3<!t,%MCS1s!s@14g01NOS1t!tA/O\S1u!s7/PiS1v!uf-Q1ZQ!xM/!uw$wf1O2O5!sB$_!sB2x!sB%g00R5S1yO5i211d!}?$1O5S1z!tr$!u+24!s;$b!ts%R5S1{!sF1?Q1@g01SDS1|g01TCS1}!x$%T`S1~g01UjS20g01VKS21Q1yQ1:!s+'!s/%yQ1:O8S22Q20Q21!s@'!sC+!sI+!sF4:!sF6!sl+y!t4-!t713!so1y!so4S24!t:7!u-,O8S25!t7-!sl:6!sl-!s@,!sI07!sI1!uKF!ut5!sL'3!v_7:!sr<:!tC7!tc$!sO%!uW%7!u]4!u@/:O8g01VjS29O2S2:!#4a$!s$B1S2;Q!y='WKS2<f2O1!s8%Q1~!tK-!v62!uB4!w#%8!tq-y!uH7!un-4Q!ts41S2=!tK&2<Q!#9H-0O4!tfB!ti2!zc-!wp2!sF=y!sF9:!t14!sF'9!u2/g01XYS2>!tq$KQ1Lg01Y9S2?Q1LQ!#:j%2@O1S2AO1g00FkS2BQ10O1O3S2CO3S2DO3O3S2E!s,%FO8!~q&8!#@7$O8n010!s#$20001i221n!sI$2S2G!sD3!sb%Q1=fCO1fCfCQ!#>Z&Q1DQ!#>P$Q1FfD!#>K$!#>E&S2Hg01Y^S2IfC!uL$ZkQ1e!uL$!#8M,CO4O2S2JQ!#8H-CO4S2KO2g01[MS2LQ1GQ2JQ!s9%0aSS2MQ2KQ2JO2Q1d!sA'O3Q1d!t16D!#;\$h!s849Q!t%%!sY5E!td%N!s\0EO4S2OO2Q2MQ2OQ2NO2Q1;!v%$=fGO1!#91$f1!#8y60!sM$!#9{/Q!#9v%!tE-GO4S2P!#:-%Q!wQ5!w@:H!w@/S2Q!#Bb&!uP7F!uP%R!uP0FO4S2S!w6$\1S2T!t3$l!uM+kfGQ2Qg01]@!s@$kfGO3S2Ug01^LS2VQ1E!sO%FfGfGO2f<g01^gfGO1O4O8i233Hge!tm$3!u&$2MQ2SQ2R!t@$`:!ut'f4O!uP%D!u2$Hg01aCS2W!v?2!#Bj$Q2X!u:0!sA$YO2O2!sf&2Yg01bOS2Z!sK2[!sf&[!v=&2P!}3'g01cW!sQ&Hf5O4g01daS2\!vd$0!tg+f!{F$]Q2Mf!}Z%SO1S2^O2O2i241b!ua$4S2_!wA0HO4O3g01eB!xr?IO4S2`O2S2aQ1HfIf0p-!tK%0Q2>g00GKS2bg01f[S2cg01gGS2d!#6x$h0S2!#BD%hYS2fQ2fg01i8S2g!#3=$hO2S2iQ!sV$Q!sQ$Q2fQ!sD$2S2j!s9'gO2S2kO3S2lO3S2mg01iWS2nO2Q2BQ2bO1O3g00H7S2o!s5$g00d?S2p!tJ$0d]S2qQ10O1f1Q!s;$!s+'!s<&2g00HWS2rQ10f2O2S2sO4f2!sF'O4O4g00I5S2t!s7$g00e;S2ug00J7S2v!s;'JbS2w!#Bf&0KaS2xg00e_S2yQ!sL&Q!sG'Q2xQ!s=9g00ISS2z!sB:LAS2{!uO%MOS2|!wR$HO2S2}g01jCS2~g00N2S3!wj%?Q1L!s+$!#7Q$3!s'$2O2S33O4Q1kO7Q!t:9Q!t5$Q33Q2~Q!ss%1MO2S34!s^&O7g00fCS35!se7f4O6!sH$h3S36Q1<O1!t7A2}!t7$!t+'S37O8g00PA!sZ,xO2S3!s;$cf0!w}$C4S39Q19Q1yO2Q18!#Iv$RUf!x7$Q1yO3dg00SA!vE%f1O3O4S3:i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#9s$8i294__x!#58$9i2:4__p!sB%:S3;!|/,!#3C,f1O2S3<Q1Gf1!#5v$!to$3<pB1000pB1128!s+$9!s+$:S3=f!~A+!#3_,JO4S3>Q!#3M-!s9$?!#3M$3?!#6d5!sG$@!#3[$Q!#4o-JO4Q3>f2O4i2;7__arith!ui$;g00<1g01jjS3Ag01kDS3Bg01kdS3Cg00DRS3DQ2aO1S3E!tp0IO4S3FO2S3GO1S3HQ2a!#Om&lAS3IQ1HQ3GO2S3JQ3EO2g00@JS3Kg00D3S3L!z4$AQ3D!sZ&^Q3HQ3Jg00CN!sB$L!v}&3BQ10f0i2<1x!wD$<!s[$0Q!t2$f0!#9z%<g01m@Q3G!s%$9!sG$GO2O<Q2aQ3E!s9'EO2O!sQ$mS3M!uO$!x$%!tr&1nRS3N!s6$C!t5$o!s\$@O2S3OO1Q3>O2S3P!sQ$o4S3QQ1DQ2M!sW$P!zZ&!th&!s7$S3RQ3PO3!#8o'3P!}~$!sO'RQ1HO3!wx$!s[&!tE-!xK/KO4O2S3SO1!wL0K!#TW&0p-!s%&!zT'!#7c%Q2bQ2c!#6|3fQ2hO1S3TO1S3UO2S3V!sJ03TO2S3WQ2kO3O3Q!#7,$!ss13VQ2mO3S3XQ!#7L0O3Q!#7I%!#7%&s!#7:94Q!#75$3O2S3YO4f4!sG:!us$ZO4O4O4Q!#7G%Q2u!#6<81oNS3[!#73MQ!#5396O6!#65A4g00O:S3\g0202!s9$!wA%!#G\%2S3]Q33O!#7+&O7!tQR7!tQEQ3\Q2}!t/+O7Q!#70'!v?8!#7GG]!#7G'^!suD!#;>N!tKH!#:r&!s%%!#:r&_O1S3`O2S3a!#:rHa!ss$!wA-!w&:8O6S3b!vV/!w7B!v?1cO8O8O8Q38Q3:!#9a$!#9U$!#9L$!#9D$!#9<&=4__x3!s4$=i2>4__x4!s4$>!#9P$i2?4__p!#5&$?i2@4__p!sV%@!~A93QQ1Df4!#3X$f0Q3Cf1f2O2!#3{%f5!s@+!#3q'!#:J$2O2S3d!#:]/5!sC$f5!|~%eO2f8!s8%3!s8%f!#:f'!s+/!#:r0=!s+$>!#:~$!s+$?!s+$@!#;/7MO4S3g!#;//!s9$h!#;/%h!#;/5!sG$i!#;/%1G!#7Q0iO2O1S3jQ3gO2S3k!#6m$!#7I%k!#;`1MO4Q3gQ3jf1f2f3f5O!x/%;i2A2z1!s2$Ai2B2H!s2%Bi2C4cstr!s4$CO4Q3AQ3BQ3C!#IM&`O2Q3FO2O1Q2aO2eO9g020US3lg020oS3m!uD$!vl$nQ3nQ18g021OS3oQ3nO1S3pg0221S3q!#I#+3OQ1HfJO6g023DS3rQ3nf0O2S3sO3i2D1r!y7$DO2Q3lQ!s~'Q3pQ!sl0SQ1HfKO6Q3sO!yi%D!#PZ+KO1!#POG!sl$!#P7%!#P%9L!#TC0O4f0!tc$!uq&!ti6!#;64N!#S4$HfN!t~&!tx,O!txJ!s{5O!s{&!u5AP!u53!{O%f0!u5NQ!u5'QO6Q!wv$g023fS3t!sk%f1f0O4O2O3g024F!sq?RO4S3uO2S3vQ1HfRf2f1f9Q3;Q!#Dj9SO4S3w!|a0!s9$x!|<&x!|a6!sG$yO2S3z!#Dm3SO4Q3wf;O4!|&%f0O;Q1Dg025_S3{!tx-f1O5!#3V%3dQ1Gf2Q1Z!}/$DQ3vO1!}i,!tP%3uO!#Xr01!#nl+DQ!t%/Sf2!t%+!#4Y$3!#4G%!t0,!~_&yO2!t8/3z!t002!#Ag&!yd'T!yd\T!ydHU!{s7!uP-Uf4O5!s80Vf!u`17O2S3|Q1Gf7!uc3!t]/WO4S3}!us1!w,&}!w,26!u{3X!u{\X!u{HY!|a=8Q14f8g026mS3~!t#+g0286S40!s7/9CS41!tI,Y!uJ08O4O5!zv0!s8&Z!s82O3!|B6ZO4S4!vC19O4S4!y|%Q43Q3IQ42!|H6Z!zq'O2Q3Q!uF&:f[!t5&!x3&!tg0:O4S44!#:4$44!tC0!sA$5!{h'!#JC$4!u;1!sI$6O3!tf$6!t`6[!t`,!sm&!y`'<!|B%<!y]?\O4S47!y]747!y]2;!y]'!t1%!#|K$!t&?]O4S48!t&88!t&2<!yn%!z_'^!z_\^!z_H_!}\6!vU+!#S{$f?!uQ?_!v&$!uN4!sI/`O!#g92?!s8$!yL+@fa!yL>@O4S49O2S4:!yO$9!sq0!sD$;!yO2;!yO0!sI$<!yO&<!to6a!x>%S4=!yP3!tW0AO4S4>O2S4?!sq$>!tW0!sD$@!sg+GQ4@!tT0!sF$A!vB%4A!tT6bO4S4B!tW%CO2O2!#F@%4fAfbO3g02:LS4DQ14fc!x6'!tu70O4S4EO2S4F!t:$EQ1i!s|%G!sW'i!th0!sW$HO2S4I!sW$H!tk6dO4O2S4J!xV%i2E2d!#[Y$EQ3M!y,6c!sV%KO1S4!#le$!yV$4KO1O2S4MQ3!#l]0dO4S4NQ4JO2S4OQ!#V^'!s:&!#V^+!sK+PQ4J!#V^,4JQ4N!sO+4PQ4N!#Ik$S4QQ3I!t;0eO4!uY6eO4S4R!sY%S!sC$!#VN-!#U:$!#U62!s+$3Z!#d|-f1Q3YO4S4T!#T^A!#PNQ37Q3c!#SM<!#Ny@]!#Pm/!#TP%4U!#P]G4U!#dQ,NO2S4V!#Oi&4WO7O7S4X!#PP'4X!#OwH!#Oo$!#Og$!w21!{<$2]Q1Gf0f1!|^,!#OC$S4YQ1Gf2f3O2S4Z!}f-3<Q4Y!s4%4ZQ3f!x7%[!#Nk@f0!xw6gO4S4\O2S4]!|60gO!#:R0gO4!}/0gO4fOO5!#M_&F2z2!s2$Fi2G2H!s2%G!#MW$fBf0O6i2H1E!uz$H!#76$!u?$4?!{_$>Q!#3T,!{;%@Q4AO3Q!~|%Q4LQ4MQ4OQ4QQ!zoE!zMv!#[hDfgS4^!#V1+!z|]3\Q!zl,!z4%!z1v2M!z108Q10!z4$3Q!z$&!yeF!yJ2FO4S4_Q2S!y@0!s<$`f4!yC'!y=%!y7/i2I1C!tz$If0O1n20!#z:'11000!s'$!yG':Q1GQ49Q!#;N,GQ4;Q4<O2Q!#:s&a!ua$!#>w94BO!$6V%4aQ2GQ1=fbO1fBfA!#>v9c!#>v0!sF$>Q1=fd!$B4$Q1=fef2f!#tj$S`S4bQ3mQ3nQ1>O2S4cp-!#Y>%S4dg02:jg02<0g02=5Q4c!#4N$ep-0i2J1t!v|$JS4fQ18Q4dO1S4gg00UgS4hQ!sM$!s?$eO1S4ig00VN!#[y'g00VlS4jO4S4kO4S4lg02>=S4m!t5$S4ng00WJS4oQ4dQ4!#[/%S4pQ4h!s8%Q4gQ4lO4S4qg00X7S4rQ4pQ!s4%mS4s!sM'lQ4s!t\&4kg00Yd!s1$jg00ZUO3O4O4O3Q4nO4Q4cg02?CS4tQ10fGfFg02@NS4u!wk$4Q4u!vI%f0O3S4vO3S4wg02@kS4x!sI'!s<$yQ4x!sQ/zO6i2K1p!w_$KS4{g00[FS4|!ts${O2!#DgDf!#=Q$}Q1Hf3f2O8!sY3!sA%f!sA$4b!t]%g02AHQ1>Q3nO2!vb'~!|R%O1Q4h!y8&4e!sC&5!#Lq%!sC&>Q4e!s7$>O1Q4iO4S51O4S5!t~44}O5Q4b!#p5%4~!su'3Q18Q3L!su&0Q!tK-52O4S54!sp2O4S55Q4oQ3LQ53!sm'6Q4h!s8%!sv+54O4S57Q4rQ56Q57Q4s!sH&54Q4s!t;&52!s2$4Q50Q51!s2$!uJ$!zN$]@!z[$!#l5$!xt$55O4Q4}Q4|Q3LQ4}O!w-$HQ4!#{8'f3fff0f2f2!s;$>f2O2O>O;i2L5lemma!xQ$Lf0Q4DQ4eQ3oQ3n!s/$!#Z?34RO2S58Q1HfeO6S59g02BIS5:!ww%f0f2O4g02CMS5;!s:&1O3n10112<00021012D00!uG$mQ4cQ4{f0O3i2M1i!tV$MQ4DQ3p!#[9$Q!#[4'EfDO4S5<O2Q3p!sa+!tz+f0Q!tS-3O4Q!tN+2!tN7O3i2N1o!t@$NQ2V!#7J%EfEO3!#GR%DfDO3!#uK$fEO2!s0$4fDO2O4!tN'cQ!},%FfEQ4wQ4yQ4zO6!|@%!t^+Q5<f1O4O3eQ59fCO6!zG3!vn&f1O8g02DQ!sC;O6O2i2O1H!t/$Oi2P1s!s1$P!s+$1Q1;!vK$=fbO1Q4a!tk&BfAO3O4eg02EmfB!y%$g02FOS5=!um&!s;$3Q1q!sE&O2Q1qfC!#vf%9Q!sO+D!sO&!#Pc&EO!$5U?<!s%$!$GK2Q!$GF,Q!$GA,Q!$G<4wfG!$G+'x!s2'yO5!ug%S5>O5!t1$!$Fj;Q!$Fe6Q1|!$>e&;!$>n'fHO1Q!$<&$!$<#B!#:h9g!#R`31!ym'!vU$S5?Q4D!}L%!s+$!#d494\O2S5@Q1Hfg!#d&&!{o,0!$7r$!#RE$!$%_%!#S]>hO4S5A!#S`-!x''HO!w{%!uC8j!uC3i2Q2UnpB112Qi2R2E1!s2$R!sH$2!uC6!#8'%!u84Q1H!$<W$!#\5+H!z$$S5B!s4'!uE'5@!u,+!$:=7!u+3i!u+%S5!#A$$0S5DQ2U!w<$4Q!#^Z,Q!#^U,Q!#^P-hQ2YO5Q2XO5Q2[O5S5EQ14Q!sv&EQ2VQ1EQ5!{^$FfhQ5EO2Q1EfhQ1E!t/Hi!#Io/H!#_Y3H!#_Y3!s8$S5FO1f]Q!$TY'n!#4V%0g02G2S5G!sW,oO4g02H<S5Hg02IJS5I!sC0O1O3Q2\Q3m!s=$0O2S5JQ5J!wT'KQ1PO1S5KQ4x!sH%f0O3S5LO2Q1GQ5LQ1ZQ5KQ1X!wa%i2S2bt!v?$SS5MQ!t=/pO4S5N!t>$g02JUS5OQ13O1Q!s-'!u:'Kf!~T$O2S5P!#3k%8!sK'f1g02M5!s2$O!#<O%i2T1!$?B$TS5Qg02NES5R!tG,qO4!u\%!sj&g02OLS5SQ!sK/rO4S5TO3g02PZS5Ug02QeS5V!sH,sO4Q!$[?-s!#\p$!wL't!xeKu!xe0T!xe4T!xe4!s8$O1f5Q!$?n$!$?<0p+01P!uY'!sD$g02S1S5W!sI0Q!sI%M!#QR4p+01RO4O2g02T:S5X!$K;$!#~i&5YQ1KQ2?Q32O1S5ZO1S5[O2S5\!#xY%!sv$!t<2S!v;$!sI$1!#\A8p+01TO4S5]!yb&]!v6/!sD+^!#KD,5^!v5/!sI+_!sg&_!uQ9T!#f@+!{=-M!xv$TWS5`!sT0UO4S5!$6;$Q5a!sQ$NO1S5b!sf$!#b<%0!$P`-p+01VO4S5c!sT$TO1S5dO3!sR,!s?&UO1S5e!s?6VO1S5f!}{'!s<$X!#\U$!u$,H!$`J-p+01WO4S5g!tv&g!t^3!sD$h!sg0g02UdS5i!sN0XO4S5j!sl&j!t23!sD$k!sl3VoS5l!sN0YO4S5m!sl&m!sl3!sD$n!sl3X9S5o!sN0ZO4S5p!sl&p!sl3!sD$q!sl3YGS5r!sN0[O4S5s!sl&s!sl3!sD$t!sl3ZSS5u!sN0\O4S5v!sl&v!{f&!{v'w!w_2^!sa0]O4S5x!|%%5xQ5XQ!|O+2?Q3`O1S5yO1S5zO1S5{O2S5|!sw2_!sw0^O4S5}!sw&}Q!sT2g02[`S5~!sY0_O4S60!sY%60!tR,1QO1S61O2S6!yt3]!sg0`O4S63!sg&3!tB6]0S64!sY0aO4S6!$-q$Q65!#3I&LQ1W!vT$66O1S67!sn3^AS68!sn0bO4S69!tI&9!u2-RO1S6:O2S6;!sl3_MS6<!sl0cO4S6=!sl&=Q!sY2Q!#;j,p+01dO4S6>!u2&>!u2-!s%$66O1!s$'S6?!sp%8Q3LQ1o!#:['!#9B,p+01eO4O2!$=r&!s%@3UO1S6@O1S6AO1S6BO1S6CO1S6D!tE,!tI%E!#:e/!#;~+!#6_,5P!zs&PQ6:!vE3`V!#<G&6F!v9&F!v9&!#Ce%TS6G!uA3fO4S6H!#C$,g02abS6I!sL0gO4S6J!s|&JQ2^!tK3blS6K!sY0hO4S6!#?0%6L!w<$OO1S6M!sa3d7S6N!sa0iO4S6!$Z#%6OQ!{44Y!sT0jO4S6P!sT&P!yi,!}>$6QO2S6RO2O2g02eDS6S!#=]Fp+01k!#:P2J!#=c2!s;-Z!s;5S6Tg02fOS6U!t/&6Tp+01R!#=~7Q6TO4S6VO3efI!sH,!#<g,!sH&WO3efH!#=1+6VO2S6XQ5\O2efG!s?-W!#=:%efx!y\02!sz4Y!wm&!#~e/!sB&!#jO+GQ6Z!u`/!sG&!$Ye%6[Q6!#DV%efE!t<'!#<z$Q!#<u,!s\&\!s\&\Q!#<k$efD!#<n7!sU&]Q!#<d06]Q!#<\06]Q!#<T,6]!#<T,efC!yS-\!t%3^!tX&^Q6]!sU%B!}$-i!sU3!#?v%6_Q6!{l$efA!sU-l!sU3`!sU&`!sU+@!sU-o!sU3!#@&%6a!sU+?!sU-r!sU3b!sU&b!sU+>!sU-u!sU3c!sU&cQ!#;,$ef=!v8-^!sU3d!|c&d!#8q%ef<!sU-_!sU3e!sU&e!sU+;!t[-~!sU3f!sU&f!~?&ef:!t+-]!sU3g!sU&g!t++9!sU,!#:L,!sU&!$@c%6hQ!#:5$ef8!sU-8!sU3i!t+&i!#60%ef7!sU-<!sU3j!sU&j!sU+6!ua-G!sU3k!t[&kQ!#9W$e!#}>$!#9Z;!s]&lO2Q6EO3ef4!#8h-6GQ6lO3ef!#S],!#7V,!sc&m!tq&m!#7T%ef!#6A,!#7R,!sU&n!tq&nQ!#7H$ef1!sU-N!sU3o!t+&o!x'+!$+3+!#7G-!sU&p!sU&pQ!#72$eONfj!}b'kQ5H!#PZ-!sZ&qO1O3efi!uq$JQ5MQ6qO3efh!#;l/Q!v&&g!s<0S!s<&fQ5UQ!#OM,!t%$Q6pO2eO7i2U:vw_alloc_!$p-$Ui2V:vw_sched3!#;|$Vi2W8vw_nbit!#_m$Wi2X7vw_!s7+Xi2Y4vw_h!s4$Yi2Z8vw_h_le!s}%Zi2[7vw_liv!#R%$[i2\6vw_rng!s6$\i2]9vw_diges!#Sh$]i2^>vw_out_writt!sr&^i2_<!s>&byte!tP%_i2`=!uC+bas!t6%`i2a9vw_n_fail!s9$ai2b!uE$_chk!s8$bi2c:vw_last_rc!s:$ci2d!s_%ski!#m1$di2e;!s9$liber!$G-$ei2f7!s;$o!ss%fi2g8vw_step!ti%gi2h9vw_budge!uR%hi2i;!sK&_ma!$\Z$ii2j:vw_repea!vw&ji2k6vw_cu!t=%ki2l:vw_cfg!v{+li2m;vw_pro!s;,mi2n!s_$f!w#%ni2o7!sK&!s7$ofJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OKn30!#vW'1K112o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V!z@$p6di_id!ux%pi2q8di!xY-qi2r3H00!s3$ri2s1A!s1$si2t1L!s1$ti2u2W!%6p$u!u506i2v5di_wfi2w7di!zQ$i2x8di_arenai2y5di_h0n1!u\+6112v12w12x12y12q12pg02gYS6rfhQ5!$a$&!#Y6-h!$6n$9Q2oQ5JO1S6s!#[v/!sF/3mg0000S6tQ5JO2O1S6u!}l/!ss1!~B%O1S6v!#[&/!sK+12g02hiS6w!sh9!#r@$A!s62W!sp70!#@H-!s>-9g02j0S6x!s[9!%#x-hO4S6y!sA+!#6I,!t61G!s>2O>O4fGf>O6!#ht%Q!s+$RfFf0fDf!s<'T!%<_$2k;Q5?O1Q5>Q14Q14pB1121!#d?MgQ2SO5Q4`O5Q4_O5!sm$E!#l1OH!#l1,H!#l1'O!$7\%g02kTS6z!t>'fTO4Q2MQ4]Q5\O2g02lbS6{!uz'fUO4!#9I,\!vp2|!#:N%|Q6yO2O2Q1Efi!u#J!v-HjQ3F!#`J1I!#`J3!s8$S6}!%7@1Q6}O4fJ!%7>5!s@0!v;$f^!#bD+o!#[m+!x}-pO4Q5HQ5N!#fN&!#;T$!|\/!#d32Q5QQ5T!s92!#dA0s!#yK$!#;e/ft!#d41t!#d40u!w#ov!#dX/U!#dX3U!w44!s8$S6~!w44~O4fV!w48!s@-y!#e<AQ!#e</!#cy2R!#e7?!#d?,!#db:T!#dbGUO4S70!{B%70!#Q82!sD$!$:?,Q71!#Q12!sI$2!sg&2!t|9U!#db:Q!#d]1VO4S7!$NV%73Q!#dU25h!#NT15h!#NT15h!#NT-5h!#d&75!#GE%5k!#co2XO4!sQ2!#cg0YO4S74!tn&4Q!#bf1Q!#cO1ZO4S7!#]Z%75Q!#bN1Q!#c71[O4S76!sT&6Q!#b61Q!#bw1\O4S77!sT&7!#bw2\!u>4!#bo0]O4S7!$f}$Q78Q!#bbA^O4S7!#_&%79Q!#b?A_O4S7:!sT&:!sT4!#b:1`O4S7;!sT&;Q!#b#AaO4S7<!sT&<!t&4!#az1bO4S7=!u\&=Q!#ae1Q!#a`1cO4S7>!t&&>!#`r3!#aH1dO4S7?!sT&?!#aHBeO4S7@!tX&@Q!#a+:6H!#N?%!#N<1!#_%1g!~y$!th,!#^y0hO4S7A!th&A!#^y2Q!#^t1iO4S7B!th&BQ!#^l1Q!#^g1jO4S7C!t&&C!#^gBkO4S7D!sT&D!#NH%Q6S!#7xjp+01l!#4a2K!#^s6K!#^s6!s;$S7E!#8+27EO4p+01L!#8/6!sC2yO5S7FQ!#_X'7Fp+01S!#_X87FO4S7G!#_X=!sH%HO3efs!#8#+7GO2S7I!#_X47H!#_X'y!wL$!wO'2!sz4J!xQ&!%@f/!sB&K!x4-7K!#_X/!sG%!#e+%7LQ7IO!#_XE!s\%M!s\&M!#_XB!sU%N!#8&17N!#8&17N!#8&-7N!#_X/r!zD-\!t%3O!tX&OQ7N!sU%!#_X9!sU%!#ik%7PQ7O!sU%!#_X9!sU%Q!sU&Q!sU+!#_X9!sU%R!sU&R!sU+!#_X9!sU%S!sU&S!sU+!#_X9!sU%T!sU&T!#_X&g00bOQ!#mwBlO4O2S7U!#4+$!w$%3DQ7UO1S7VQ5KO3S7WQ3K!%12&!$>w%3!$Jb%O1Q3LQ3Lg00@o!sf+f1!sI$f0O1!s|%3L!%bo&2mn!%5]%3i2z1ypB012z!s+$<Q7UQ7V!#Kn%7VO2Q6EQ5K!#L#&KO2O<f5O4S7XQ7W!$Z;%!uO:m!uO%YO1S7Z!vT&3DQ7YO1O2S7[!$Zy+!#Au1n!s_%\O1S7]!s_-\!s_%^!$[Z7p+01o!s_%_O1S7`!s_-_!s_%a!$[]1p+020O4S7b!$5|7!sE&O2O1S7cO2S7d!$\$+7bQ7cO!$\$,!s7&S7eQ7c!$\$,7cQ7b!sO+7eQ7b!$\$%7f!$\$1p+021O4S7g!t^<!$r$$!uD$h!$02$nQS7iQ5YQ5{O2S7jQ!$}&$5YO2S7k!zk'{!#F+%HQ5|!$Gh'7l!s/'m!sN'!s\$nQ16g02o9S7o!t$%f1O3!$;=$i2{2H!$DK${S7pQ!sS$!sd'|O2S7q!$Q{,{S7rQ!tm%6!u'$sQ!tb+61!tb+62!tb,t!s/'u!t&&!tR%61!tR,!tL'v!tL06!vr$w!tL1x!tL'QO2S7y!tL-Q!tL,R!tL,z!s/'{!tL1Q!tL5|!tL1RO2S7}!tL1~!tL':O2S80!tL-:!tL,;!tL+81!s/'2!tL1:!tL483!tL1;O2S84!tL085!tL&5[O2S86!tL,5[!x|,\!tL,7!s/'8!tL05[!tL59!xf1\O2S8:!tL1;!|M$!sm$nf2!$XH$i2|1!yR%|S8<Q7nQ!s\$!s5$=f3Q39g02o]g030C!zM'O2Q7keS8>O1S8?Q87p+023!s~&7!s~%!sy'@!sy$4!sy'Af8Q!s^%BQ81p+026!s^&<!s^1CQ7nQ!x'$!s5$Df=!s^&EQ7zp+029!s^&A!s^1F!s^$w!s^'GfB!s^&HQ7tp+02<!s^&F!s^1I!s^$q!s^'JfG!s^&KQ7l!%3R5!s%%!%>s76BO2S8L!s:'i!%>X-S8M!s[:DO2!s71CO2S8N!s:1@!sK+3WQ2lO3!s$%!t%&O!t%&!t2+!s8,!sA>M!%?u-!s$/!$iq7!%P2'!s6'rQ10f6O2S8Pf4!$j3+S8QO4!%@Z2!sR$5O2S8Rf6!sR/Sf3!%Pl-!$c?Y3b!$b5A!wz%AO2S8T!$j>0NO1S8UO2S8V!%;K,!%>[]4UQ4^g030dS8W!t4$|Q10!#7t$8Xg031GS8YQ5ZO1O3S8Z!$cq&!tBAg031eS8[!$e%Z!%A3+6S8\!%@=Y3^!$n:Eg00LlS8]!uq$}Q4U!%C_-!vw_!wz%31O2Q4^!$gJ,!sz`4Q2~Q8T!srK!$qf<!%Am89O6S8^!t#E3!xGV8V!xG$!yt%dO2!u:+!srce!srnf!sr,!s[L1XO2S8_!yL+!yP1!%GY[!zQ%34Q3]O3S8`!tfI`Q4^Q!~#%8XQ8YQ5z!}o%a!tn,8!s$1!$n`Ri2}4__x!$Y&$}i2~4__x!$];$~!s+$:!s+$?S8b!#:-;1Df6Q3!$+8$f3!#cu%8Q10f3Q1HO3g032IS8c!#?=&d!#MS'f4O2S8eQ1Gf4!$U-$f5!#P\$Q2Mf7f!#_q$f5f:!#X1,f6O2f=!#br,f;!#Qm0f;!#Ql0f;!#Qk,f;!$Gr8Zf8f9O2S8!$,y%8f!#]q%!#@\'!s+M!%H?<!#?A$~!s+$!%HK%S8gf0Q2M!#a$12LO4S8h!tS$!tr'\!sG5iO2S8jQ8i!#du1!sD%!$:,2!s<%l!#Jt;L!#LT%8m!#Zv$8hp+01Sp+01Tp+01Vp+01\p+025p+02;f]fdO@!$z$%307__sat43pB2130i31!s7&2!s7$1i322zh!s2$2i33!sC&1!s7$3i34!s7&0!s7$4!sN'5!s=%39!s7$5i36!s7&8!s7$6!sN'7!s=&7!s7$7i38!s7&!sH%8!sN'9!s=&!|,$39i3:!s7&!t@%!|J$32!s2-9!sf-7!tB-!sg%!s\%!ui%!uA%0i3;3z!s9&;i3<3H!s3&<i3=5cstr!sO%=i3>!s5$!uh%>p!$w9$3?9!$+w&!s?%!#WB,!#^e0!#V4%!#^J%S8n!zy&n!$5E&!s_-^!#WL18!$1D%8o!sS+!#Ty$7ZQ7[Q7]Q7^Q7`Q7aQ7dQ7fQ7hQ10Q7jQ7mQ7pQ7rQ7sQ7uQ7vQ7xQ7yQ7{Q7|Q7~Q80Q82Q83Q85Q86Q88Q89Q!#I~,8<Q8=Q!#I:08@Q8AQ!#Hn08CQ8DQ!#HJ08FQ8GQ!#G~08IQ8JQ8KQ7lQ8bQ!|^+_!{a5p!|^%!|@%8kQ8lQ!{R+p!{R@:f\!{R,!xV%!xb-2!xt-4!s8-!y:%6!s8-!yX%8!s8-!yv%!z6f!s+$!tj%<!s+$=!s+$!yn&!s2$!ya2_!ya<q!y4&q!ya6_!ya3r!sS&r!$=[B!sU%s!sU&s!$=[B!sU%t!sU&t!$=[B!sU%u!#6-$8u!$=[B!sU%v!t+&v!$=[B!sU%w!sU&w!$=[B!sU%!%O:%8x!$=[J!s]%y!$=[;8y!$=[=!sc%z!tq&z!$=[B!sU%{!tq&{!$=[B!sU%|!t+&|!$=[B!sU%!$WL%8}!$=[58x!$=[2!sZ%~!$=[38~!$=[6!v&%!$=[2!s<%!$=[37FO4Q8}O2eO!#AC$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#Wn$!%}u$!$;N$!&;s$!$<;$f!s+$!$95$!$>$$!$zg$j!s+$!$;E$!$<R$m!s+$!$:$$!$9_e1!$9_w!tl$!$=q$q!s+$!$<Q$!$9[$!$=>$!$921!$8a&1!$8a8i3@2H!#4h$!#6Z$OfFf=O6Q1Ef0fFO1O1Q1a!#G@%!$x{0!%Wt$!$x-iJO!$x-:!$sY,1!s/%CQ1<Q5DO2S90g032f!s?$!%4j$!tKXI!tK4Q1=!t<%O1S91!s1%!tM&90Q2I!sC'!$uO&!$zfO!s3&!&:l9!t$%4O1Q!&8A$O3O3S92O8Q91Q1kg0345S93!t9'|Q1:Q92!s]&6S94Q5Dg035IQ1|!vP':Q92O4g036]Q1|!sU+g0380g039BO5g03:SS95!#t{'1HQ1H!uj'4O5!$v\%!tH2!vk9!uXA2fH!uX4!s;&6S96!$x{%Q96O2g03;^!ta2!sP$Q96f1f!%H?5!#\>$!#\:+!#P&D!#Q/%K!%Fn&97!#R`'!#O28!#6k&!sX'f!|N$2;!t[h}!tKC5B!t>'S98Q98!$>m%5FQ14Q2MQ1Z!#=Z/!$>JN!$;C+x!$;5,S99O4Q1[!$jQ+!%s~%LQ3_!$d=/9:!ve/;O2!#oK%012EQ!$?''ifVO4S9<Q!$7?6fi!$6q'S9=Q!$?A'jfWO4S9!#xF,!$?D-jO4S9!&+&%9?!z'0j!$1}$S9@!%Q88kO4O2S9AO1S9!%$p&3DQ9A!u;%C!%Q82lO4S9D!%'T8l!#N}%9EO2S9F!#tS+9DQ9E!#tS-!s7&S9GQ9E!#tS,9EQ9D!sO+9GQ9D!#tS%9H!%QU2mO4!tU9m!#tJ'9IQ!#JR1!#J-,ff!#J'1fi!#J$&JQ8B!#ixLg03<lS9J!s1%=U!|]&!yB/!&Fg%L!s508UO1S9K!$jr0!s$+2S9L!#ix&AO2O3!#jy,!s/$!t?$Q9LQ2jO3!#k5%!#j4%!#iS+!#iE8sf6!s1&8Q!#hb-!#i3-!#ii%!sO+R!#h|0!#h~~10Q3_O2S9MQ2~Q4!#hkL!#gJW!t>$9KO2S9N!#gU1!&$iZ!#5>D9N!#5>&!#dQF!#`5@TQ4^!&%K,@!yS%O!#gJkg03>>S9P!vF$!s+$!#9%$9:O2S9Q!#97+!{L,A!#5j+R!zz$9M!#j%'!#mx`VQ2~Q!#dO'!&&qH!#d+'!u:&QQ97!|:$4^Q!#cR+!#cL]!s+$}!s+$!#c</!#c9@1Gf2!%SN&8Q10f6!%2z$!#c0&Q1DQ3|f!$Al$f6f!$C1$f!#:&$[Q9:Q9RO2f6!sh%Gf6Q1X!#L]$1Zf6Q!#9w,!#altf0Q1GfYQ!%=2=y!#8\&S!to&!#:T2yO4S9TO2S9UfYQ9S!#8+/!sC$VQ9T!#:l/!s<$W!#=w-fyO4f>fCfIfbfifkO!#Vm$;i3A6__sat!#Wa$Ai3B!s6%!#Wk$B!s+$2i3C!s<%!#W{$Ci3D!s6%!#X,$D!sL%!s2-C!sd-Ai3E2z!#XQ$Ei3F2H!s2%!%WH$C!#?s4fkO4!w],ep!#K<,!#@HXQ5F!$?`25FO4fI!$?]6!s@/yO5S9X!t\0fHf?O6!#B+6!t+-!#AA$H!#@h09<Q9=Q9>Q9@Q9BQ9CQ9FQ9HQ!#<ldQ!#<iBQ!#~j'8LQ3X!#;GK!%h_&6Q8P!&Nd0!#;G'3Yf6Q8S!#;0~!uJ%OO2S9Y!#}0,@O2S9Z!#;;K!t2GLQ3!#?:%[Q4^Q!#|hJQ!#{u~!#tE'2}Q9[!#{pj9OQ4^Q9[!#;DkQ9Y!srg9Z!#:W[8`Q2}!#:L=!#:NfS9\!#:H@3f!#un'6!#va$!#vF$!#v<08O!sL+8f9!#v<&!&={%8!#:>,Q1Zf7!s?%H!#:EP!#:KOS9]f0Q9UQ9SQ!#9D$9WfY!&t?/!#96$?!#98%h!#98+!#82$!#8>,2!#8P,!#8hA!s+$Ep!#8\5!&ud0kO4fK!u{/!#8c7!#7#-X!#7#-!#7[=_!#7[~!#7[<Q9\Q!w::_!w:;g!w:~!w:'_!w:S_!w:BO=Q!#[s3!#Z8&Q1Ffj!#[pDJ!#[pC3fI!#[p4!s;%6O2!&55$!$rk&!$U|-!tIDj!tIDSfi!tI5!s;%6O4!#Co/!sQ'3!t]/!$W9-!t]Dk!t]DTfj!t]5!s;%6O4!$u`/!sQ'!$Q:&2!tXOl!tXDUfk!tX5!s;%6!%{01!sQ'!tX+Z!tXNm!tXDVfl!tX5!s;%!tX$Z!sQ5!$iL'`!tXNn!tXDWfm!tX5!s;%!wd$`!sQ5!tX%9Q!$z,,!tXEo!tXDXfn!tX5!s;%6O4!t</!sQ+!v2'!$\=-!tXDp!tXDYfoO1O4S9^!t[1!s>%6O4Q9^!tJ,\!tJNq!tJDZfp!u|5!s;%!}s$\!sQ5!y0+i!tXNr!tXD[fq!tX5!s;%!y0$i!sQ5!tX+l!tXNs!tXD\fr!tX5!s;%!tX$l!sQ5!tX+o!tXNt!tXD]fs!tX5!s;%!tX$o!sQ5!tX+r!tXNu!tXD^ft!tX5!s;%!tX$r!sQ5!}n&g03>aS9_!t]Nv!t]D_fu!t]5!s;%!|>$_!sQ5!v7+u!tXNw!tXD`fv!tX5!s;%!v7$u!sQ5!tX+~!tXNx!tXDafw!tX5!s;%!tX$~!sQ5!tX'!$,C-!tXDy!tXDbfx!tX5!s;%6O4!t</!sQ+!tX+<!tXNz!tXDcfy!tX5!s;%!tX$<!sQ5!tX$!%750!tXE{!tXDdfz!tX5!s;%!wd$I!sQ5!y>+G!tXN|!tXDef{!tX5!s;%!tX$G!sQ5!v2%tg03@1S9!#>PN}!t]Dff|!t]5!s;%!~%$`!sQ5!t]%!%:~/!tXE~!tXDgf}!tX5!s;%!v7$R!sQ5!tX%!%<}/!tXDp+01@!t[Dhf~!t[5!s;%!t[$V!sQ5!|R+I!t[QA!t[Di!u&&!t^3!s>+!|[$I!sW8!td+K!tdQB!tdDj!u3&!td3!s>+!td$K!sW8!td+N!tdQC!tdDk!u3&!td3!s>+!td$N!sW8!td'!$9T-!tdGD!tdDl!u3&!td3!s>+6O!%:z0!sW-!td%2Q!%D`,!tdHE!tdDm!u3&!td3!s>+!vJ$w!sW8!&^{6n!tE&O4S9a!%#b/!t~GF!t~D!t-,!t~1!s>+6O4S9!%\e%9bQ3IQ9a!#Mu/!sh-!$TF/!#[0,o!tZ&O4S9c!#Zq0!u;FG!u;D!t-,!u;1!s>+!u;$d!u;&dQ1ZQ9c!&4~%!u#,!#B@,p!tF&O4S9e!#X^0!u#F!$7ND!t-,!u#1!s>+!u#$f!u#&f!u#$e!u#4!#pk,q!tF&O4S9g!#pX/!u#G!$6uD!t-,!u#1!s>+!u#$!%_j%9h!u#$gQ9;!u#0!$If,fr!tF&O4S9i!$J$/!u#G!#\+D!t-,!u#1!s>+!u#$!%{r%9j!{>$i!$K<%O2Q3lQ2o!#Zn&O1S9kQ9kQ18Q9kg03ABS9l!u$QL!u$Dtp+01K!u$5!s>+6O4Q1}!tc'f0Q!tR-!sd/3O3i3G3newpB013GO2!#dR%7EQ14Q1Fp+01m!u+HM!u+C!$8qN!sw%!$8t'!s5-yO5S9m!uo2Q9mO6!#f1&g03BKS9nQ14!u_$Q14Q3lQ!w]-Q!wXSN!uRh1!#iL21!$T7$N!#y|5!sB2!ul$o!ul4o!xW@Q!sX$3!'#J$3G!v>'f0Q7Ep+01BO6!v7c!xch!%>~Jm!%>~2L!%>~6L!%>~6!s;$S9p!#m=3p!w,%M!#~G6!sC2!wJ$q!wJ4qO6S9r!wM@q!wM1Q!zZ+LQ!&?b%!#5G/!|7SN!|71!yI/sO4S9t!#62S!{VE9s!v#4s!#5~$!$Z6%9uQ3IQ9t!#5~'!z;&2Q9pp+01CO6!up69qO4S9v!s:1rO4S9w!s}&w!s}$v!#6}+!vk+M!vk,!$EoYp+01O!vk1O!vk-xO4S9y!#;xSO!vkEx!vk4x!vk%z!ul&zQ1ZQ9y!#;l'!vk&4!|IKn!|I3M!|I7M!|I7!s;$S9{p+01D!w{+!$0OR9{!}14{!#5T<!sC3!wE$|O4S9}!wET!{2F|!wE4|!wE%~!wE&~!wE$}!#@3+!z3+N!z3-_!v1P!z3/P!z31P!ul,:0O4S:1!#E-SP!ulD:0!ul3:0!ul$:!$9<%:2Q1ZQ:1!#Dz'!z3&6!z3Ko!z33N!z37N!z37!s;$S:!s2$E!z3,!w$QQ:3!z33:3!yn%O!z37!sC2!wE$4O4S:5!wET!~RE:4!wE44!wE%!%\F%:6!wE$5!#IA+!z3+O!z3-^!v1P!z3/Q!z31Q!ul-7O4S:8!#N<SQ!ulE7!ul47!ul%!$/'$Q:9!ul$8!z338!z3J2!%dF3O!z37O!z37!s;$S::p+01F!z3,!w$QQ::!z34:!yn%P!z38!sC1!wE$;O4S:<!wET!~RF;!wE4;!wE%!%_a%:=!wE$<!z36P!z3-h!v1P!z3/R!z31R!ul->O4S:?!#W^SR!ulE>!ul4>!ul%!%`u%:@Q3IQ:?!$#_/:!+0A'!zA&:!zAK1!zA3P!zA7P!zA7!s;$S:Ap+01G!zA,!w6QQ:A!zA4A!y|%Q!zA8!sC1!wS$BO4S:C!wST!~`FB!wS4B!wS%D!wS&D!wS$C!wS1B!#[y'!zO+Q!zO$!#`&WS!#QbrS!{=1S!vh-E!uf4EO!#`g1Q!sK$!'O1$Ef<!y~K2!y~3Q!y~7Q!y~7!s;$S:Fp+01HO6!veZR!#Odg:!$Mr3:F!zO%R!zl8!sC1!w&$G!w&4G!w&5GO4O3!yU,R!yU'!#h?TT!yUsT!yU1T!uQ-H!uQ4HO!#h|1Q!sK$!yU'>!yUK3!yU3R!yU7R!yU7!s;$S:Ip+01I!yU&!veU!}<hQ:I!yU4I!y8%S!yU8!sC1!w&$J!w&4J!w&5J!yU1S!yU,!#pTRU!yUsU!yU1U!uQ-K!uQ4KO!#q91Q!sK$!yU'@!yUK4!yU3S!yU7S!yU7!s;$S:Lp+01J!yU+!veS!}<hQ:L!yU4L!y8%T!yU8!sC1!w&$M!w&4M!w&5M!yU1T!yU-!#xiQV!yUsV!yU1!&/9+S:N!uQ4NO!#yN1Q!sK$!yU'B!yUK5Q5^O5Q5]O5Q5_O5S:Op+01K!x},!v5R!|dhQ:O!x}4O!x`%U!x}8!sC1!vR$P!vR4P!vR5P!x}1U!x}-!$$NQW!x}sW!x}1W!uQ-Q!uQ4QO!$%31Q!sK$!x}'D!x}K6Q71O5Q70O5Q72O5S:Rp+01L!x},!v5R!|4hQ:R!x}4R!x`%!&8a7!sC2!vR$S!vR4S!vR5S!x}1V!x}&!$0&UX!x}sX!x}1X!uQ-T!uQ4T!uQ$!u&/!sK$!x}'F!x}K7!#9S2V!#9S6V!#9S6!s;$S:Up+01M!yU%!veV!|dhQ:U!yU4U!y8%W!yU8!sC1!w&$V!w&4V!w&5V!yU1W!yU'!$83Pp+01Y!yUsY!yU1Y!uQ-W!uQ4W!uQ%!u&-!sK$!yU'H!yUK8!yU3W!yU7W!yU7!s;$S:Xp+01N!yU&!veU!}<hQ:X!yU4X!y8%X!yU8!sC1!w&$Y!w&4Y!w&5Y!yU1X!yU'tQ!$@<Np+01Z!yUsZ!yU1Z!uQ-Z!uQ4Z!uQ$!u&/!sK$!yU'J!yUK9!yU3X!yU7X!yU7!s;$S:[p+01O!yU&!veU!}<hQ:[!yU4[!y8%Y!yU8!sC1!w&$\!w&4\!w&5\!yU1Y!#@Z+!$HJNp+01[!yUs[!yU1[!uQ-]!uQ4]!|$%!u&-!sK$!yU'L!yUK:!yU3Y!yU7Y!yU7!s;$S:^p+01P!#A2'!veS!}<hQ:^!yU4^!y8%Z!yU8!sC1!w&$_!w&4_!w&5_!yU1Z!#4+&!$PSPp+01\!yUs\!yU1\!uQ-`!uQ4`!uQ%!#C]-`!yU-N!yUK;!yU3Z!yU7Z!yU7!s;$S:ap+01Q!#4+%!veU!}<hQ:a!yU4a!y8%[!yU8!sC1!w&$b!w&4b!w&5b!yU1[!#M`,<!unQ]!yUs]!yU1]!uQ-c!uQ4c!#J4$!u&-!sK$!yU'P!yUK<!yU3[!yU7[!yU7!s;$S:dp+01R!#N8+!veR!}<hQ:d!yU4d!y8%\!yU8!sC1!w&$e!w&4e!w&5e!yU1\!yU-8!unQ^!yUs^!yU1^!uQ-f!uQ4f!uQ%!u&-!sK$!yU'R!yUK=!yU3\!yU7\!yU7!s;$S:gp+01S!yU,!veR!}<hQ:g!yU4g!y8%]!yU8!sC1!w&$h!w&4h!w&5h!yU1]!#A2,~!unQ_!yUs_!yU1_!uQ-i!uQ4i!#6W$!u&-!sK$!yU'T!yUK>!yU3]!yU7]!yU7!s;$S:jp+01T!#A2+!veR!}<hQ:j!yU4j!y8%^!yU8!sC1!w&$k!w&4k!w&5k!yU1^!yU-u!unQ`!yUs`!yU1`!uQ-l!uQ4l!uQ%!s|-!sK$!yU'V!yUK?!yU3^!yU7^!yU7!s;$S:mp+01U!yU,!veR!}<hQ:m!yU4m!y8%_!yU8!sC1!w&$n!w&4n!w&5n!yU1_!yU'9Q!$y$Np+01a!yUsa!yU1a!uQ-!$Q>3:!$Q>$!u&/!sK$!yU'X!yUK@!yU3_!yU7_!yU7!s;$S:pp+01V!yU&!veU!}<hQ:!$Pv3:!$PY%`!yU8!sC1!w&$!$Pv3:q!w&5q!yU1`!#4+,r!unQb!yUsb!yU1b!uQ-r!uQ4r!|$%!u&-!sK$!yU'Z!yUKA!yU3`!yU7`!yU7!s;$S:sp+01W!#4++!veR!}<hQ:s!yU4s!y8%a!yU8!sC1!w&$t!w&4t!w&5t!yU1a!yU-o!unQc!yUsc!yU1c!uQ-u!uQ4u!uQ%!u&-!sK$!yU'\!yUKB!yU3a!yU7a!yU7!s;$S:vp+01X!yU,!veR!}<hQ:v!yU4v!y8%b!yU8!sC1!w&$w!w&4w!w&5w!yU1b!yU-!$a|Qd!yUsd!yU1d!uQ-!$Ya3:x!uQ%!u&-!sK$!yU'^!yUKC!yU3b!yU7b!yU7!s;$S:yp+01Y!yU,!veR!}<hQ:y!yU4y!y8%c!yU8!sC1!w&$z!w&4z!w&5z!yU1c!yU-i!unQe!yUse!yU1e!uQ-{!uQ4{!uQ%!u&-!sK$!yU'`!yUKD!yU3c!yU7c!yU7!s;$S:|p+01Z!yU,!veR!}<hQ:|!yU4|!y8%d!yU8!sC1!w&$}!w&4}!w&5}!yU1d!yU,!%IZNp+01f!yUsf!yU1f!uQ-~!uQ4~!uQ$!u&/!sK$!yU'b!yUKE!yU3d!yU7d!yU7!s;$S;0p+01[!yU+!veS!}<hQ;0!yU3;0!y8%e!yU7!sC2yO5S;!${\2Q;1!w&4!sK$!yU-e!yU-J!unQg!yUsg!yU1g!uQ-2O4S;3!uT22!uT$;3!yJ+d!yJKF!yJ3e!yJ7e!yJ7!s;$S;!v[$\!yJ,!vZR!}1hQ;4!yJ44!y,%f!yJ8!sC1!vw$5O4S;6!vw25!vw%6!y?/f!#TQ+!%YHNp+01h!y?sh!y?1h!uF-!$e=3;7!uC$!u&/!sK$!yJ'f!yJKG!yJ3f!yJ7f!yJ7!s;$S;8p+01]!#TQ'!veS!|~hQ;8!yJ48!y,%g!yJ8!sC1!w&$9!w&49!w&59!#3n0g!#@t,!$,&Qi!yUsi!yU1i!uQ-:!uQ4:!#<p$!u&-!sK$!yU'h!yUKH!yU3g!yU7g!yU7!s;$S;;p+01^!#@t+!veR!}<hQ;;!yU4;!y8%h!yU8!sC1!w&$<!w&4<!w&5<!yU1h!yU,!v;-!unHj!yUsj!yU1j!uQ-=!uQ4=!uQ$!u&/!sK$!yU'j!yUK!':]21h!yU7h!yU7!s;$S;>p+01_!yU+!veS!}<hQ;>!yU4>!y8%i!yU8!sC1!w&$?!w&4?!w&5?!yU1i!yU-W!unQk!yUsk!yU1k!uQ-@!uQ4@!uQ%!u&-!sK$!yU'l!yUKJ!yU3i!yU7i!yU7!s;$S;Ap+01`!yU,!veR!}<hQ;!$r>3;!$qy%j!yU8!sC1!w&$!$q<3;B!w&5B!yU1j!yU&!%yqVp+01l!yZsl!yZ1l!uV-C!uV4C!#6\$!uV/C!yZ-n!yZKK!yZ3j!yZ7j!yZ7!s;$S;Dp+01a!yZ%!vj[!}FhQ;D!y_4D!yB%k!y_8!sC1!w/$!$u53;E!w/5E!y_1k!y_2!&&1Np+01m!y_sm!y_1m!uV-F!uV4F!#P\$!u&-!sK$!y_'p!y_KL!y_3k!y_7k!y_7!s;$S;Gp+01b!y_1!vjS!}KhQ;G!y_4G!yB%l!y_8!sC1!w/$!$u?3;H!w/5H!y_1l!y_$E!x]Sn!x]1n!tT+!'yE&p+01U!x6KM!x63l!x67l!x67!s;$S;Ip+01cO6!'uXJ;!$uI3;!$u+%m!w48!sC1!u^$!vb,m!vb$DQ!,5e$!,5J<p+02OO4O2S;J!%/>-p+01!#pqK!'X]21m!vJ7m!vJ7!s;$S;Kp+01dO!%/A$!%/D$!'d20;KO4S;!'cM%;!|s0!sB&!'in-;M!#Ah0!sG$N!sc&N!u|9NO!'u9+!ve+n!ve$G!sX9P!vV%OQ1i!vU/!#mqKO!vU3n!vU7n!vU7!s;$S;Pp+01eO6!uN$!'g?0;!tl$!u@,oQ14!':r&4f0p+02Q!%gV%DQ4FQ2M!,<3+!s<$!#[A$iQ4HO3!yT?Q!u|%Q!v['!v#,!#]HKP!v#3o!v#7o!v#7!s;$S;Rp+01fO6!uX+Q!s9$2PO!,BQ;Q;RO4S;S!&G:$;!&XN/!sB&T!v'1;T!yl1!sJ$U!v<%;UQ;O!yV42!+nS$!%7U2p+02!sc$V!w7$!sD$iQ3IQ;V!w&9!sS$W!w$5!#Z~KQQ7b!vp420!vp6!s;%S;Xp+01gO6!u49QO4S;!+Nz0;XO4S;Z!|s&Z!uE$YQ!y-'!v1,1!#>e%!,Y\Bp+02SO4S;[O2Q1H!s5%!+rO2p+023!,Yc&!v6+20!v6KRQ7g!v651!v67!s;$S;\p+01h!#=4$!u98;W!t~+R!t~82Q;!'}t$3Q6r!uM$!#=i22>!,~[$?lS;]g00=6S;^Q8Y!+h4%3BgS;_!s6$!+js';`Q;^g00;SS;aQ;_Q!s7$!sZ'!s7,!sC/!sO@!s`>a!xA%S;b!s,%c!s,%d!s,%e!s,%!,@%$;g!s,%hO2O1S;i!uQ%Q;]!tZ?!tfI!t=&j!{|'!s$&1!t1T;aQ!sl%S;k!s,%l!sr3!u-1!vJI!uw&m!s,%n!uw%o!tlH!sv+k!uM'S;p!sg%q!uUX!vxH;aQ!x@%!t?%rO2!s$41S;s!v%9!tm&t!tm<!vSE!s7+!yX&u!tG1v!t%E!w~S;aQ!wf%!sZ/o!w$L!to0!tA9;aQ!{b'w!s?'!v`+v!tlE!v\V!w~:x!#J>-23!u#,s!u#4n!uF/!x@+w!t|A!s7+g!v0<!zz+x!#KY7!#8?'y!tk?!v0M!x%?c!v9'S;z!s,%{O!x;6]!t#H!sa^!u34!t\&|!sy<!shD!sa2C!#N8&!s$_!#L-G!#<aIS!#?222!#Cs5!s;'Z!s;5S;!+Fz2!yO&!{>%!#M@4!sE5yO5O6S;~fO!#Fe&!%CY,;~!%Cj0!se&O3efGQ!$kA4!sU$5I!sU7KQ!%,|4!sU%V!sU7JQ!%#|4!sU%R!sU7P!u2$!%N]0!sU$!s7-!sU-!#VM;!sZ$;[O3ef7!#]R:!tU%W!s~7:Q!#qh4!sU%`!sU7;Q!#xn4!u+%x!sU7<!wg'J!u#3yO3efN!sE&!%B2-!st%N!st7H!tz'G!tz3G!sU6O>!&$x$!#B~4!#Yi623!#Yih!+O?3;}!{A=!sC3yO5S<!%l03<0O6!&e>%2Ri3H3UpcpB213Hi3I4Ucur!s4$Ii3J4Uend!s4$Ji3K3Hc!'Us$Ki3L3Hd!&f{$Li3M7vf!+]o%213Mi3N6vf!+^8$213Ni3O9vf_op_o!-B=$3Oi3P5vf_f!&fl$Pi3Q:vf!+__+213Qi3R8vf_ters!sL%Ri3S;vf!+`B,213Si3T9vf!+`j'213Ti3U8!sN&!sr%Ui3V7vf!+aZ%213Vi3W;!s7$!+b$&213Wi3X9!s;$!+bP$213Xi3Y6vf_saw!s6$Yi3Z:vf!+c/+213Zi3[=vf!+d#/213[i3\9vf!+e#'213\i3]6vf!+eJ$213]i3^8vf!+^5$!s8$^i3_7vf!+e}%213_i3`>!sI'_call!uH%`i3a4vf_!'d/$ai3b!u{$lock!sG%bi3c7vf!+gH%213ci3d8vf!+gk&213di3e:vf!+h9+213ei3f:!uC+n!s:$fi3g4vf_!u;%gi3h5vf_!yJ&hi3i!s}$!+fK$213ii3j!ve%!+fp$213ji3k<vf!+gX-213ki3l>!s<&!+h-'213li3m6!s>%!s6$mp+01Kp!&,b$pB013m!s+$l!s+$k!s+$j!s+$i!s+$h!s+$g!s+$f!s+$e!s+$d!s+$c!s+$b!s+$a!s+$`!s+$_!s+$^!s+$]!s+$\!s+$[!s+$Z!s+$Y!s+$X!s+$W!s+$V!s+$U!s+$T!s+$S!s+$R!s+$Q!s+$P!s+$O!s+$N!s+$MfPfOfNfMfLfK!'TLYQn50!,^R&0101Q113M13N13O13P13Q13R13S13T13U13V13W13X13Y13Z13[13\13]13^13_13`13a13b13c13d13e13f13g13h13i13j13k13l13mO4i3n1V!w]$nO8O:!-5Y$3Li3o1!{;%oi3p2Hn!u^$pf0O1n10212412D01021112T1112!,gA$!-,<$D!sm&K!s\$JpB012Q!+>L$!,a;'1012!s/$0!+2N$!vn%I!s+$Hi3q3Ueq!s3$q!v?&3i3r5uf_eqi3s5uf_pci3t6uf_cur!v[%!t$+3113r13s13!'Vu$O!tK?2!tK&!,Jo%!,iC$!tB%2i3u1z!s]$12K!s]%13u12!#hA$<!s}7!,UD$!s}$Ti3v2H!&v@$vi3w4H!#73&wi3x3Hl!tl$3x!,dL&2124!sn%!,dO,i3y2b!'XS$y!w&%O:!,M`+CO1!'X2?9Q1cQ1j!-aX<p!s/$!sM%!-sz;Q!-r7B!'Vc7g03CD!s=1AO5Q!-gED!wH%!-g=8O8Q2HO4e!uy2B!s<%i3z1W!vJ$zi3{3Hn!#37${i3|3Hn!#32$|i3}3Ho!#39$}i3~3Ha!{F%~i403HsmpB0140i413Hn!sM$41i422Hl!s2$2i432Hd!s2$3!}~48i447li_dinvi456li_libi465li_nbi47;li!#;:'i48:li!#7E&i49<li!#6U+i4:8li!#72$i4;9!s2$fail!+s9/8114414514614714814914:14;i4<5Hdea!tz%<i4=3HL!|q$4=i4>2d!}1$4>i4?2!u_&?o").
Qed.

  (** the repeat prologue: what [rinitD]'s result satisfies (SpinePure.rinit_post at the trivial library invariant) plus which
      fields carry over from the previous repeat *)
  Theorem rinitD_T : forall nb (d0 : DS) config payload repeats terse step_max,
    inputs_ok config payload -> 1 <= repeats <= 4 -> step_max_ok step_max ->
    ginv libT nb d0 -> d_arena d0 = [] -> d_blocks d0 = [] ->
    dspecT (atT d0) (rinitD TGT config payload repeats terse step_max)
           (stT (fun d' => rinit_post libT (d_alloc_n d0) config payload repeats terse step_max d'
                           /\ d_pc d' = 0 /\ d_sched32 d' = d_sched32 d0 /\ d_blocks d' = d_blocks d0 /\ d_out_written d' = 0 /\ d_failed d' = false
                           /\ d_saw_liberr d' = false /\ slots_empty d'
                           /\ (zt_heads (d_t d') = [] /\ zt_ibufs (d_t d') = [] /\ zt_ihdr (d_t d') = 0 /\ 1 <= zt_next_hid (d_t d'))   (* next id: LibRepU revision 3 (          ) *)
                           /\ (zt_in_ok (d_t d') = true /\ zt_out_ok (d_t d') = true /\ zt_dict_ok (d_t d') = true /\ zt_win_ok (d_t d') = true)
                           /\ (exists ar, d_arena d' = ar /\ (length ar <= 4)%nat)
                           /\ zt_win (d_t d') = arr_make (Z.of_N SC_WIN) 0)).   (* last conjunct added            for the revised lr_begin *)
  Proof.
    intros nb d0 config payload repeats terse step_max IO Hr Hs G Har Hbl0. unfold step_max_ok in Hs. unfold rinitD.
    eapply bind_T; [apply getD_T|].
    cbn [dtD_begin dtD_limits zlib_targetDP zlib_targetD].
    set (d1 := fresh_dstate _ config payload repeats terse step_max (d_out d0) (d_sched32 d0) (d_alloc_n d0) (d_arena_calls d0) (d_blocks d0) (d_t d0)).
    assert (Hd1 : dinv d1) by (subst d1; eapply (dinv_fresh zstepD zkill_def zkill_inf zser_def zser_inf); eauto).  (* Hbl0 by eauto *)
    eapply bind_T; [apply put_T|].
    unfold z_beginD.
    set (Q := fun (k : nat) (d : DS) => d_budget d = 0 /\ d_step_max d = step_max /\ d_prog d = payload /\ d_cfg d = config /\ d_repeats d = repeats
                          /\ d_terse d = terse /\ d_alloc_n d = d_alloc_n d0 /\ d_out_bytes d = 0 /\ d_n_chk d = 0 /\ d_n_fail d = 0 /\ d_pc d = 0
                          /\ slots_empty d /\ d_sched32 d = d_sched32 d0 /\ d_blocks d = d_blocks d0 /\ d_out_written d = 0 /\ d_failed d = false
                          /\ d_saw_liberr d = false /\ exists ar, d_arena d = ar /\ (length ar <= k)%nat).
    assert (HQ1 : Q 0%nat d1).
    { subst Q d1. cbv beta. repeat (split; [reflexivity|]). exists []. split; reflexivity. }
    assert (QZ : forall k d n p, Q k d -> Q (S k) (zalloc_push Lz n p d)).
    { intros k d n p. subst Q. cbv beta. intros (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & QE & Q12 & Q13 & Q14 & Q15 & Q16 & (ar & Ear & Lar)).
      unfold zalloc_push, slots_empty in *. destruct d; cbn -[Z.add Z.of_N N.add N.succ] in *.
      repeat (split; [assumption|]). exists ((p, Z.of_N (DSL_ARENA_HDR Lz + n)) :: ar). subst. split; [reflexivity| cbn; lia]. }
    assert (QT : forall k d t, Q k d -> Q k (sd_t d t)).
    { intros k d t. subst Q. cbv beta. intros (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & QE & Q12 & Q13 & Q14 & Q15 & Q16 & Har').
      unfold slots_empty in *. destruct d; cbn in *. repeat (split; [assumption|]). exact Har'. }
    assert (QW : forall k k' d, Q k d -> (k <= k')%nat -> Q k' d).
    { intros k k' d. subst Q. cbv beta. intros (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & QE & Q12 & Q13 & Q14 & Q15 & Q16 & (ar & Ear & Lar)) Hk.
      repeat (split; [assumption|]). exists ar. split; [assumption| lia]. }
    (* every one of the four grants succeeds (live = 0, 8208, 24608, 57392 < the caps): the exact state is kept *)
    assert (STEP : forall k (d : DS) n, dinv d -> Q k d -> zalloc_ok Lz n d = true ->
      dspecT (atT d) (dsl_zalloc raw_malloc Lz n) (stTv (fun b d' => b = true /\ exists p, d' = zalloc_push Lz n p d))).
    { intros k d n Hd HQ Hok. eapply dspecT_post; [apply dsl_zalloc_T|].
      intros b d' s [(-> & Hok' & ->)|(-> & _ & p & ->)]; [rewrite Hok in Hok'; discriminate|]. split; [reflexivity| exists p; reflexivity]. }
    eapply bind_stTv; [apply (STEP 0%nat); [exact Hd1| exact HQ1| subst d1; reflexivity]|]. intros a d2 (-> & p1 & ->).
    pose proof (dinv_zalloc_push _ SC_IN p1 Hd1 ltac:(subst d1; reflexivity)) as Hd2. pose proof (QZ _ _ SC_IN p1 HQ1) as HQ2.
    eapply bind_stTv; [apply (STEP 1%nat); [exact Hd2| exact HQ2| subst d1; reflexivity]|]. intros b d3 (-> & p2 & ->).
    pose proof (dinv_zalloc_push _ SC_OUT p2 Hd2 ltac:(subst d1; reflexivity)) as Hd3. pose proof (QZ _ _ SC_OUT p2 HQ2) as HQ3.
    eapply bind_stTv; [apply (STEP 2%nat); [exact Hd3| exact HQ3| subst d1; reflexivity]|]. intros c d4 (-> & p3 & ->).
    pose proof (dinv_zalloc_push _ SC_DICT p3 Hd3 ltac:(subst d1; reflexivity)) as Hd4. pose proof (QZ _ _ SC_DICT p3 HQ3) as HQ4.
    eapply bind_stTv; [apply (STEP 3%nat); [exact Hd4| exact HQ4| subst d1; reflexivity]|]. intros w d5 (-> & p4 & ->).
    pose proof (dinv_zalloc_push _ SC_WIN p4 Hd4 ltac:(subst d1; reflexivity)) as Hd5. pose proof (QZ _ _ SC_WIN p4 HQ4) as HQ5.
    set (d5 := zalloc_push Lz SC_WIN p4 _) in *.
    unfold tput. eapply resT_stT; [apply modify_T|].
    match goal with |- _ (sd_t d5 ?t) /\ _ => pose proof (QT _ d5 t HQ5) as HQ6; set (d6 := sd_t d5 t) in * end.
    assert (Hd6 : dinv d6) by (subst d6; destruct Hd5 as [W L A H00 HBY HID]; destruct W; constructor; [constructor| | | | |]; cbn; assumption).
    assert (HT6 : (zt_heads (d_t d6) = [] /\ zt_ibufs (d_t d6) = [] /\ zt_ihdr (d_t d6) = 0 /\ 1 <= zt_next_hid (d_t d6))
                  /\ (zt_in_ok (d_t d6) = true /\ zt_out_ok (d_t d6) = true /\ zt_dict_ok (d_t d6) = true /\ zt_win_ok (d_t d6) = true))
      by (subst d6; cbn; repeat split; try reflexivity; lia).
    assert (HW6 : zt_win (d_t d6) = arr_make (Z.of_N SC_WIN) 0) by (subst d6; reflexivity).
    clearbody d6. subst Q. cbv beta in HQ6. destruct HQ6 as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & HE6 & E12 & E13 & E14 & E15 & E16 & E17).
    destruct G as [GL GH GS GA GNB].
    destruct HT6 as [HT6a HT6b].
    split; [| split; [exact E11|]; repeat (split; [assumption|]); exact HW6].
    unfold rinit_post. rewrite E1, E2, E3, E4, E5, E6.
    split; [| repeat apply conj; try reflexivity].
    - constructor; try assumption; try exact I; rewrite ?E1, ?E2, ?E7, ?E8, ?E9, ?E10; unfold ARM_TICKS_MAX, FRAME_OUT, NB_MAX in *; try lia.
    - unfold loop_live. rewrite E11, E3, E1, E2. reflexivity.
  Qed.
End T.
