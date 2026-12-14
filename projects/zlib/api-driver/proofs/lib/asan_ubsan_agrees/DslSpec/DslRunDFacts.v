(* [comment removed for export]

 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KLink KEv KEvP ModelInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslLogic DslPrimDFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslRunD.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DslRunDFacts () := KReplay.lz_vm "##PCI47Corelib7Numbers7BinNums1N00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees7DslSpec8DslMonad2MDI!ss[4Spec6PState!s,&!ti^6Malloc8ProgDeps4bptr!u},4Init9Datatypes4list00I!v#c6D!u5%ds!u5&56Stdlib6NArith6BinNat1N2lt!w<hLogic6dspecP!swd=DslPrimDFacts3atGC:!syb<DslRun!sx%4Inst3stG!v5<4succK!zk?1C4!sb&9micromega;ZifyClasses;rew_iff_rev!x]25!vK$2eq!w^>3add!sC<6of_nat!sF=to_nat!|{>Z!tI/Z!sd+Int1Z3add!uq>Z01!sa<4of_N!v7B5mkrelC!v177iff_sym!t-34Znat3N2Z7inj_iff!t1B6mkapp2!smA!u\0!w^21!u:Eapp!}|<3nat!w#>!x,'4!tm67nat_N_Z!sC9N_nat_Z!uO<9is_nonneg!tK<2leK!#4+@1I!us5:ZM!u~,!sw$!};$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#6r<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE!slF2!}]=8positive!t98!u/13Op201K!v>A1!v}<8B!uo&C!yN@CZ!sT$Checker_sou!wZ?bool00K!sFA1!t@A=!t@0C!zJ<4find!#4?+7!~C&9MorphismsNReflexive_partial_app_m!sF&!#</l5dassn!tY?:respectfu!#6A,7Program6Basics4flip!sD=impl!t1?@r!ud,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;&!xIgPrimD8mrep_aux!t~E<eq!uUO8symmetry!t$IS!sT%ic!#B2u<!u['_stG!#A+73and!#Ee?e!#:X=t!#;?;6inj_lt!#=MA7!#Br%!sMB9and!~;%!t>Be!#;D?3!sD@1!#;DE8!sJF5!sJF!#8QI5!#9EF2!#7:;6option02!|Cm4mrep".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(** ** The unreached walk is pure: its closed form ([uloop_fun]) and its fuel      *)
(* ------------------------------------------------------------------------- *)
Section UnreachedPure.
  Context {St ptr T H : Type}.
  #[local] Abbreviation DS := (dstate ptr T H).
  Implicit Types (d : DS).

  (** one header step of dsl_unreached: (is it a missed check?, the D-state with pc = frame_end) *)
  Definition ustep_fun d : bool * DS :=
    let '(raw, pc', fe') := hdrZ (d_prog d) (d_pc d) in
    let d1 := sd_fe (sd_pc (sd_op_off d (d_pc d)) pc') fe' in
    let b := znth (d_prog d1) (d_pc d1) in
    let hit := (raw =? DSL_OP_VM) && ((d_fe d1 =? d_pc d1) || negb ((b =? DSL_VOP_SNAP) || (b =? DSL_VOP_ALLOCS))) in
    (hit, sd_pc d1 (d_fe d1)).

  Fixpoint uloop_fun (fuel : nat) (n : Z) d : option (Z * DS) :=
    if d_pc d <? zlength (d_prog d) then
      match fuel with
      | O => None
      | S f => let '(hit, d1) := ustep_fun d in uloop_fun f (if hit then n + 1 else n) d1
      end
    else Some (n, d).

  (** (stated pointwise in the program state [s]: the monad's laws hold up to it) *)
  Lemma unreached_stepD_eq : forall d s, @unreached_stepD St ptr T H d s = Monad.mret (ustep_fun d) s.
  Proof.
    intros d s. unfold unreached_stepD, ustep_fun, frame_hdrD, bindD, pureD, getD, modify, modifyD, ret, retD.
    rewrite Monad.mbind_mret. cbn [fst snd]. destruct (hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe'].
    rewrite !Monad.mbind_mret. cbn [fst snd]. reflexivity.
  Qed.

  Lemma unreached_loopD_eq : forall fuel n d s,
    @unreached_loopD St ptr T H fuel n d s = match uloop_fun fuel n d with Some r => Monad.mret r s | None => Monad.munr s end.
  Proof.
    induction fuel as [|f IH]; intros n d s; cbn [unreached_loopD uloop_fun].
    - unfold bindD, getD. rewrite Monad.mbind_mret. cbn [fst snd]. destruct (d_pc d <? zlength (d_prog d)); reflexivity.
    - unfold bindD at 1. unfold getD. rewrite Monad.mbind_mret. cbn [fst snd]. destruct (d_pc d <? zlength (d_prog d)); [| reflexivity].
      unfold bindD at 1. unfold Monad.mbind. rewrite unreached_stepD_eq. unfold Monad.mret at 1. cbn [ebind fst snd].
      destruct (ustep_fun d) as [hit d1]. cbn [fst snd]. apply IH.
  Qed.

  (** every step moves pc forward by at least the op byte, and never past the end (bytes are bytes: a length byte is >= 0) *)
  Lemma znth_range : forall l i, Forall (fun b => 0 <= b < 256) l -> 0 <= znth l i < 256.
  Proof.
    intros l i Hl. unfold znth. destruct (i <? 0); [lia|].
    destruct (nth_in_or_default (Z.to_nat i) l 0) as [Hin| ->]; [| lia].
    rewrite Forall_forall in Hl. apply Hl. exact Hin.
  Qed.

  Lemma fetchZ_pc : forall prog pc, 0 <= pc -> Forall (fun b => 0 <= b < 256) prog ->
    let '(b, p) := fetchZ prog pc in pc <= p <= Z.max pc (zlength prog) /\ (pc < zlength prog -> p = pc + 1) /\ 0 <= b < 256.
  Proof.
    intros prog pc Hpc HB. unfold fetchZ. destruct (Z.ltb_spec pc (zlength prog)).
    - pose proof (znth_range prog pc HB). repeat split; lia.
    - repeat split; lia.
  Qed.

  Lemma hdrZ_pc : forall prog pc, 0 <= pc < zlength prog -> Forall (fun b => 0 <= b < 256) prog ->
    let '(raw, p, fe) := hdrZ prog pc in pc + 1 <= p /\ p <= fe <= zlength prog /\ 0 <= raw < 256.
  Proof.
    intros prog pc Hpc HB. unfold hdrZ.
    pose proof (fetchZ_pc prog pc ltac:(lia) HB) as F1. destruct (fetchZ prog pc) as [raw p1]. destruct F1 as (F1a & F1b & F1c). specialize (F1b ltac:(lia)).
    pose proof (fetchZ_pc prog p1 ltac:(lia) HB) as F2. destruct (fetchZ prog p1) as [lenb p2]. destruct F2 as (F2a & _ & F2c).
    destruct (lenb =? 255).
    - pose proof (fetchZ_pc prog p2 ltac:(lia) HB) as F3. destruct (fetchZ prog p2) as [lo p3]. destruct F3 as (F3a & _ & F3c).
      pose proof (fetchZ_pc prog p3 ltac:(lia) HB) as F4. destruct (fetchZ prog p3) as [hi p4]. destruct F4 as (F4a & _ & F4c).
      destruct (Z.leb_spec (lo + 256 * hi) (zlength prog - p4)); repeat split; lia.
    - destruct (Z.leb_spec lenb (zlength prog - p2)); repeat split; lia.
  Qed.

  Lemma ustep_fun_pc : forall d, 0 <= d_pc d < zlength (d_prog d) -> Forall (fun b => 0 <= b < 256) (d_prog d) ->
    let '(hit, d1) := ustep_fun d in
    d_pc d + 1 <= d_pc d1 <= zlength (d_prog d) /\ d_prog d1 = d_prog d /\ (0 <= d_op_off d1 < d_pc d1 /\ d_pc d1 = d_fe d1).
  Proof.
    intros d Hpc HB. unfold ustep_fun. pose proof (hdrZ_pc (d_prog d) (d_pc d) Hpc HB) as Hh.
    destruct (hdrZ (d_prog d) (d_pc d)) as [[raw p] fe]. destruct d; cbn in *. split; [lia|]. split; [reflexivity| lia].
  Qed.

  (** [length prog] steps suffice from any pc >= 0 (each step eats at least one byte) *)
  Lemma uloop_fun_total : forall fuel n d, Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
    (Z.to_nat (zlength (d_prog d) - d_pc d) <= fuel)%nat -> exists r, uloop_fun fuel n d = Some r.
  Proof.
    induction fuel as [|f IH]; intros n d HB Hpc Hf; cbn [uloop_fun].
    - destruct (Z.ltb_spec (d_pc d) (zlength (d_prog d))); [exfalso; lia| eexists; reflexivity].
    - destruct (Z.ltb_spec (d_pc d) (zlength (d_prog d))); [| eexists; reflexivity].
      pose proof (ustep_fun_pc d ltac:(lia) HB) as Hs. destruct (ustep_fun d) as [hit d1]. destruct Hs as (Hs & Hp & _).
      apply IH; [rewrite Hp; exact HB| lia| rewrite Hp; lia].
  Qed.

  (** what the walk does NOT change, and where the cursor ends *)
  Record uf (d d' : DS) : Prop := mkUf {
    uf_eq : d' = sd_fe (sd_op_off (sd_pc d (d_pc d')) (d_op_off d')) (d_fe d');
    uf_pc : d_pc d <= d_pc d' <= Z.max (d_pc d) (zlength (d_prog d));
    uf_cur : d' = d \/ (0 <= d_op_off d' < d_pc d' /\ d_pc d' = d_fe d' /\ d_fe d' <= zlength (d_prog d)) }.
  Lemma uloop_fun_frame : forall fuel n d n' d', Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
    uloop_fun fuel n d = Some (n', d') -> uf d d' /\ n <= n' <= n + Z.of_nat fuel /\ zlength (d_prog d) <= d_pc d' .
  Proof.
    induction fuel as [|f IH]; intros n d n' d' HB Hpc E; cbn [uloop_fun] in E.
    - destruct (Z.ltb_spec (d_pc d) (zlength (d_prog d))); [discriminate|]. inversion E; subst. split; [| lia].
      constructor; [destruct d'; reflexivity| lia| left; reflexivity].
    - destruct (Z.ltb_spec (d_pc d) (zlength (d_prog d))).
      + pose proof (ustep_fun_pc d ltac:(lia) HB) as Hs. destruct (ustep_fun d) as [hit d1] eqn:Eu. destruct Hs as (Hs & Hp & Hc).
        destruct (IH _ _ _ _ ltac:(rewrite Hp; exact HB) ltac:(lia) E) as ([E1 P1 C1] & N1 & L1).
        rewrite Hp in P1, L1, C1. split; [| destruct hit; lia].
        constructor; [| lia|].
        * rewrite E1. unfold ustep_fun in Eu. destruct (hdrZ (d_prog d) (d_pc d)) as [[raw p] fe]. inversion Eu; subst. destruct d; reflexivity.
        * right. destruct C1 as [->|C1]; lia.
      + inversion E; subst. split; [| lia]. constructor; [destruct d'; reflexivity| lia| left; reflexivity].
  Qed.
End UnreachedPure.

Section Inst.
  Context {T H : Type}.
  #[local] Abbreviation DS := (dstate bptr T H).
  #[local] Abbreviation MDP := (DslMonad.MD PState bptr T H).
  Implicit Types (d : DS).

  (* ----------------------------------------------------------------- *)
  (** *** releasing blocks *)
  (* ----------------------------------------------------------------- *)
  Lemma free_blocksD_G : forall (bs : list (bptr * Z)) Y (d0 : DS),
    dspecP (fun d s mo => d = d0 /\ GI (map fst bs ++ Y) s mo) (free_blocksD raw_free bs) (fun _ d s mo => d = d0 /\ GI Y s mo).
  Proof.
    induction bs as [|[p t] bs IH]; intros Y d0; cbn [free_blocksD map fst app].
    - unfold ret, retD. apply dspecP_ret. intros d s mo [-> HG]. auto.
    - eapply dspecP_bind.
      + apply dspecP_liftP_pt. apply (raw_free_specP (map fst bs ++ Y) Gso p frame_ok_Gso).
      + intros [] d. apply mspecP_pointwise. intros s mo [-> HG]. eapply mspecP_pre; [exact (IH Y d0 d0)|]. intros s' mo' [-> ->]. auto.
  Qed.

  (** after the free loop the D-state still lists the (freed) arena blocks; the ownership assertion no longer has them:
      this is the one place the two are out of step, until [summaryD]'s first [modify] clears [d_arena] *)
  Lemma arena_releaseD_G : forall X (d0 : DS),
    dspecP (atG X d0) (arena_releaseD raw_free)
           (fun _ d s mo => d = d0 /\ GI (map (fun b => fst (snd b)) (d_blocks d0) ++ X) s mo).
  Proof.
    intros X d0. unfold arena_releaseD. eapply bind_G; [apply getD_G|].
    eapply dspecP_pre; [apply (free_blocksD_G (d_arena d0) (map (fun b => fst (snd b)) (d_blocks d0) ++ X) d0)|].
    intros d s mo [-> HG]. split; [reflexivity|]. rewrite dheld_app, <- app_assoc in HG. exact HG.
  Qed.

  Lemma summary_clear_G : forall X (d0 : DS),
    dspecP (fun d s mo => d = d0 /\ GI (map (fun b => fst (snd b)) (d_blocks d0) ++ X) s mo)
           (modify (fun d => sd_live (sd_arena d []) 0)) (resG X tt (sd_live (sd_arena d0 []) 0)).
  Proof.
    intros X d0. unfold modify. apply dspecP_modify. intros d s mo [-> HG]. split; [reflexivity|]. split; [reflexivity|].
    rewrite dheld_app. destruct d0; cbn. exact HG.
  Qed.

  (* ----------------------------------------------------------------- *)
  (** *** predicate-style posts and loop combinators *)
  (* ----------------------------------------------------------------- *)
  (** "some D-state satisfying K, owning its blocks" *)
  Definition stG {A} (X : list bptr) (K : DS -> Prop) : A -> dassn PState bptr T H :=
    fun _ d s mo => K d /\ GI (dheld d ++ X) s mo.

  Lemma bind_stG : forall {A B} (m : MDP A) (f : A -> MDP B) X (P : dassn PState bptr T H) (K : DS -> Prop) (Q : B -> dassn PState bptr T H),
    dspecP P m (stG X K) -> (forall a d1, K d1 -> dspecP (atG X d1) (f a) Q) -> dspecP P (bindD m f) Q.
  Proof.
    intros A B m f X P K Q Hm Hf. eapply dspecP_bind; [exact Hm|].
    intros a d. apply mspecP_pointwise. intros s mo [HK HG].
    eapply mspecP_pre; [exact (Hf a d HK d)|]. intros s' mo' (-> & ->). split; [reflexivity| exact HG].
  Qed.

  Lemma resG_stG : forall {A} (m : MDP A) X P (a1 : A) (d1 : DS) (K : DS -> Prop),
    dspecP P m (resG X a1 d1) -> K d1 -> dspecP P m (stG X K).
  Proof. intros A m X P a1 d1 K Hm HK. eapply dspecP_post; [exact Hm|]. intros a d s mo (-> & -> & HG). split; [exact HK| exact HG]. Qed.

  Lemma stG_weaken : forall {A} (m : MDP A) X P (K K' : DS -> Prop),
    dspecP P m (stG X K) -> (forall d, K d -> K' d) -> dspecP P m (stG (A:=A) X K').
  Proof. intros A m X P K K' Hm HK. eapply dspecP_post; [exact Hm|]. intros a d s mo [H1 H2]. split; [apply HK; exact H1| exact H2]. Qed.

  (** [mrep n f] with an index-dependent invariant *)
  Lemma mrep_aux_stG : forall {A} (f : N -> MDP A) X (Inv : N -> DS -> Prop) k i acc (d0 : DS),
    (forall j d, (i <= j < i + N.of_nat k)%N -> Inv j d -> dspecP (atG X d) (f j) (stG X (Inv (N.succ j)))) ->
    Inv i d0 -> dspecP (atG X d0) (mrep_aux k i f acc) (stG X (Inv (i + N.of_nat k)%N)).
  Proof.
    intros A f X Inv k. induction k as [|k IH]; intros i acc d0 Hf H0; cbn [mrep_aux].
    - eapply resG_stG; [apply ret_G|]. rewrite N.add_0_r. exact H0.
    - eapply bind_stG; [apply Hf; [lia| exact H0]|]. intros y d1 H1.
      replace (i + N.of_nat (S k))%N with (N.succ i + N.of_nat k)%N by lia.
      apply IH; [| exact H1]. intros j d Hj. apply Hf. lia.
  Qed.

  Lemma mrep_stG : forall {A} (f : N -> MDP A) X (Inv : N -> DS -> Prop) n (d0 : DS),
    (forall j d, (j < n)%N -> Inv j d -> dspecP (atG X d) (f j) (stG X (Inv (N.succ j)))) ->
    Inv 0%N d0 -> dspecP (atG X d0) (mrep n f) (stG X (Inv n)).
  Proof.
    ltac2:(KReplay.run1z_chk (kr_t_DslRunDFacts ()) [] "##PZp%1p%2p'2p200g0000S1!s-$NS11g001[S12g002iS13p,1Tp,1Hf1O5pB10!sX$47S14Q13O1Q!s`$4WQ!sP,O3S15p-0!sT%S16!s/'7Q10Q15!s+%g005hS18f1f3O2f5f2f1O2g006DS19Q12!sx-f9g007US1:!s8+7f2O4f8f3O1g008hS1;f9f7f6g00:?f3O1O1O3O8!tJ%!s+%i201dpB1120i211j!s1$1f3g00:]S1<!tO&;;S1=g00;fS1>!uV%<@S1?Q1<g00<]S1@g00==S1A!t6%S1BO2S1Cf3O3S1DQ1>g00=]S1Eg00>;S1Fg00>XS1Gg00?6S1H!s^$2S1IQ!s2&3g00?TS1J!v;$EQ!tG$O1Q1H!s1$E!w/$!tZ%@9!s9%Q!wZ$1Q1Hf0O1O3!sZ%f1f0!st$@V!s1$2O3i221ypB0122i231x!s1$3Q1CQ1Ig00A7S1K!t+%!tK'!s%%?!tL$!s%%Fg00A]S1LQ1<Q!u>$B>S1M!sN$GO2S1NQ1B!uC&g00BXS1Og00C=S1P!s|-@g00C\S1Q!s{$Ef0!tZ%g00D<S1RQ!vp%!sn&Q1O!sa$P!sd'A!s\$Q!s_2YS1Sf3!sZ+!tb%!w$+TO<O<OB!sG-TO<g00E6S1U!t|&EYS1VQ1G!s]-WQ!x'$F5S1Xg00FUS1YO1Q14Q1Y!sZ$GAS1ZQ1E!yJ&G_S1[!wn$g00H=S1\g00HaS1]!s;'ILS1^g00IkS1_Q1_g00JKS1`g00JkS1a!t?%KVS1b!s1%L9!v|,cg00L\S1d!sA%M?S1eO2S1f!xY$MdQ1fO4g00NKS1gO7g00NkQ!tJ&Q1`O2S1hg00OMf0f2Q1Mg00P?S1ig00P_S1jO2!yT$ig00Q?f0f2O2Q1jO3dg00Qk!tV%f1O3O4S1ki244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!wx$7!{C'EQ1FQ1Gf0O2f0O3!}A$7f0Q1Hf5O1O1i287__arith!sm$8i294cstr!s4$9O4Q!|w$!y7$?!zS$@Q1Af4!~V$2f4!v7$RJS1lQ11!#3T0Q14f9O1O5S1m!s2&g00SE!sL1O4S1n!#4h&op-0i2:1Q!tv$:S1p!tJ$mO1S1qg00TUS1rQ!sM$!s?$oO1S1sg00U<p-0!s%%g00UZS1tO4S1uO4S1vQ!#5>2!t\&Q!#5>/4O4S1wO6Q1lQ1nQ!u&%:O1Q!tm,x!#6l$12:!s8'y!tU$nO1S1zQ1r!s\$pQ1qQ1vO4S1{!tI;O5S1|g00V8S1}!t=$!v[6:O1O5Q14f;!tT0~!tT2!s>&20!tO$nQ1yQ1zQ1{O4S21g00VeS22Q20Q!s4$W[S23!sM'{Q23!u&'v!s2$!vy%ug00XR!s1$tg00YCO3O4!s$$3Q1|O4Q1wg00Z4S24!sq$wO2O8g00Z`!#9G2Q1Af5O1Q1<f8Q1X!ur$9S25Q24Q1mQ25O2Q1;!v4&f7f6!zU$3!s:1!z90!zu$O2S26O1S27O3!ww$!#;l&6Q1xi2;1K!v@$;S28!wh$!sE%O1S29!vD$6Q1o!s?$!sk$:Q1sO4S2;!tE,O1S2<Q1}!t$0~!s{%!w7'=!sq$!sF&28Q29Q2;O4S2>Q22Q2=Q2>!vr$!sH-;!s7$!tL%sg00\3S2?!{-$!v|&2<O4f7!v<$!s]%f7O2!v4%Q27!t_$7!tE$0!sm$!#:]%2:O4S2@Q22Q17Q2@!t4$!sH$2:Q2?!u]$O4O3f6f5Q26g00\b!sG$!sf%g00]M!sp&6f5f0O6O7O;O;i2<5lemmapB012<f0g00^<f8!wo%!~g&!wa$Xf8O1f3!#?Z'_\S2Ag00`7S2BQ!#>2$Q18f1!x:06!x:%O2!#@$&Q1=Q18f2f7O2g00`SS2CQ1Hf2!#:L$7O!sm$!#=T'8Q1HQ2Cg00`oS2Df2!sR+!#:=&2!yB%Ef7!sf&!sA,!ss$S2FO<g00aOQ2AQ!ty%2O2S2G!tV$!t|07!y,%HO2S2IO2S2JO2Q2AQ!#:s'!t;&KQ!u'-F!sB&7!u_'S2Lg00b6Q2GQ2JQ!sT7!#<f'!s10H!tO'MO1S2NO2S2O!v+/2BQ1HQ1Vg00b_!#>~$Q1N!v2,2EO<!vZ5Q!vU/2EQ2IQ2OQ!#@8EQ!#@3&Q1NQ2HQ2NQ1OQ!#?m0Q!#?h2Q!#?c$7O1Q2M!#?_EQ1S!x$,2F!#?K$O<O6f0O4Q2LQ!#?C$Q1WQ1U!#7z$!wS'9O1O2p-!t[+XQ!#?A1c?!s>$ZQ1Ef2O2f!s:$!#=b$O4Q!#?M+d;!#=y+^Q1_!s%$`g00d_!s?:eC!s?7f4O6Q1\!sA7Q1a!tZ$fg00egS2PQ1b!s7$cQ!#?r&fNQ1e!yv%QO3O4Q1gO7O7g00g3Q1_O1!t%CQ2PQ2Q!s_'8Q1hQ1k!#?B$!#?6$!#?,$!#>}$i2=4__x2!s4$=i2>4__p!#?A$>!vr,2Af2Q2Cf0!#?K%!{H&Q2Cf1f2O2!#:>'127!s+$=!s+$>f0!wm,6!~1%H!#;'$!s6$f3O4!#?s&?5cstr0!s5$?!#?z$i2@3Hj!s9%@O4O3i2A2Hj!tk$A!s+$!yS%1f1O:O2i2B2H1!sT$B!#<}7!~s$!#>H+5f2O4g00gU!#:j17f3f6O7!#8r%7O1f5f4!#Jt$O8ei2C2H!tG%Ci2D2Hf!s2$Di2E2d!s>%Ei2F1n!s1$Fi2G3Inv!s3$Gi2H1X!s1$Hi2I1!s`%Ii2J1!uF%Jo").
Qed.
End Inst.
