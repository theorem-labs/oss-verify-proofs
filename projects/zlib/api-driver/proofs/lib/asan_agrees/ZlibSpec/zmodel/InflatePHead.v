(* pc-inflate            (                           (A)): the plain model never reads or writes is_head, so
   HarnessFacts.inflate_p commutes with iset_head: the state part carries the head through, the return value and the
   window request are unchanged. Users: arm 20's postc on the head-erased state (UIc's SRNGq pins is_head = 0, and
   inflateGetHeader sets it), zi2_inflate's TWF, and InflateHmBridge's u32 exit fact.
   Proved by rewriting, never by one big conversion: a checksum update over a literal byte list (CRC2 / CRC4) commutes
   only by rewriting (the kernel otherwise evaluates icrc32_upd on symbolic bytes). *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflatePHead () := KReplay.lz_vm "#$\?I47Corelib4Init9Datatypes3nat00C!sE;7nat_indI:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel;InflateFast3ffx00!s{f<!s{&State=i!s3%_state00!uk,7Numbers7BinNums1Z!tLh!uI2s!tA/!vg$5Logic2eq!t=t5fstep00C!s}q6dodistC!w`r9iset_headK!v?;1K!za@1C!s_78eq_ind_r!u#s7code_a!v#t;is_distcodeC56Stdlib6ZArith6BinInt1Z3add!tGs8!uG$val!tD<4land!yesf_hol!s|s5fdrop!zbt!v@$bits!t}szmask!z`yop!#8$;4bool!#8%=4negb!zB=eqbK!#6>>2!sD=8positive!sKI3!t6@1!tq=ltb!vtf6ZIface6wrap32!t<=sub!{-t_out!s{r9fset_!#7ki!~&2bits!x@G1!vGtpull!uFu!vDv5x_beg!}'=and!y]s7x_whave!v>sx_saneK!x9sstep02!uzs!{\$!#8ct3BAD!#@#;6option!{Uh!#44%QMSG_invalid!z]$ance_too_far_back!wVy!}hs9copy_tai!}ls;!t#$while3!|Vvnex!~ps4f!zVi!#834from!x}r7fromptr!y#t7x_wsiz!#4Sr5f_len!tzs!yz$!w{t8!w{$len!wz{!#6Sr8!u~$do3!#56lI!#567code!#7`mPHead<!#O$%!#Q+6!#Pj12!tJs;hob_amodify!#X3r2iw!#ULg!s{04LOAD!yTr<!#Z+&fa!#VOt7RESTORE!x$s3whd!szs@hob_!v'r!|]&3arr!stm8arr_bli!#[Ev_window!t$s8is!#9Nk!t#0:iset!#G~k!t%7!#?Qi!t%7!v/j!y,&5shl32!x$x!#Ydi!t#5!v{$!#V7<eb!tDs;!w@%!{K}!zHr!#:F$!y@$!|Ot!t&0!{Mr!t&0!v2w<!t&&!x8s!u/&hav!u/|!t&%!u/~!x<y:!t&%hea!#<is=!#8m&!t+}!u2|;!w3$!w9y<!y<%!~Xy!t'+!~Yy!v4%!|Py!u/&!t'w:!u/%!y@y!u-%!{J|!u0|>!#DG'!t,x:!~Z~!#@M&!t+x<!{L&!#7rw=!{M'!t+lHarnessFacts7uw_core!#RVr5icall!$+ct5iregs!#SYt8is_total!#wG<prod!uGh!#Hw%4ZRet!u@u7is_wra!#jzs!#Ks$!vB$C!uzl6wrap64!tzs6ir!#wRi!s}0<ic_avail_outK!y?A1!wFychec!$$'f!#[A&ArmsBUPDATE_CHECK_byte!#OLw!u1k!yQ&9arr_slic!#UHs9ic_outbuf!t$s?ic!|S+!z_w>!t-/in!t,s;ic!t&|5ir!u$z!}h%!t&u<!v++!x8v;ic_next!t&zset_adle!$<8s=zret_of_ica!$+2g!|N7data_typ!~Xt7is_!#]{v7is_l!#jvvis_m!#qDp!s~$4TYPE!$/<;3or!#_ws4LEN_!#3ZsCOPY!s|g!#k8&Z_FINISH!tws6ir_re!#n$m4Z_OK!sum;Z_BUF_ERROR!y,=fst!sC=snd!#H%<lis!#G0p!#NU$!~+&!#OZx!~1&!t'|mod!#Rjx:check!u-|wrap!#Tr{!u1}8ucb!w5y!#>b$!v0{!t+q!#Uq-:leave_tail".
Local Open Scope Z_scope.

(** the state with another header pointer *)
Definition whd (w : iw) (h : Z) : iw := mkW (iset_head (w_s w) h) (w_c w) (w_r w).

Definition amap {A} (f : iw -> iw) (r : ares A) : ares A :=
  match r with
  | ARun a w => ARun a (f w)
  | ALeave w => ALeave (f w)
  | ARet rc w => ARet rc (f w)
  end.

(** a head-oblivious action *)
Definition hob {A} (m : AM A) : Prop := forall w h, m (whd w h) = amap (fun w' => whd w' h) (m w).

(** ** iterZ / iterK_nat: extensional in the step, and related runs stay related *)
Lemma iterK_nat_ext : forall {A B} n (f g : A -> A + B) a, (forall y, f y = g y) -> iterK_nat n f a = iterK_nat n g a.
Proof.
  intros A B n. induction n as [|n IH]; intros f g a E; [reflexivity|].
  cbn [iterK_nat]. rewrite E. destruct (g a); [apply IH; exact E| reflexivity].
Qed.
Lemma iterZ_ext : forall {A B} n (f g : A -> A + B) (d : A -> B) a, (forall y, f y = g y) -> iterZ n f d a = iterZ n g d a.
Proof. intros A B n f g d a E. rewrite !iterZ_nat. rewrite (iterK_nat_ext _ f g a E). reflexivity. Qed.

Lemma iterK_nat_rel : forall {A A' B B'} (R : A -> A' -> Prop) (Q : B -> B' -> Prop) n (f : A -> A + B) (g : A' -> A' + B') a a',
  (forall a a', R a a' -> match f a, g a' with inl x, inl x' => R x x' | inr b, inr b' => Q b b' | _, _ => False end) ->
  R a a' -> match iterK_nat n f a, iterK_nat n g a' with inl x, inl x' => R x x' | inr b, inr b' => Q b b' | _, _ => False end.
Proof.
  intros A A' B B' R Q n. induction n as [|n IH]; intros f g a a' H Ra; cbn [iterK_nat]; [exact Ra|].
  pose proof (H a a' Ra) as Ha. destruct (f a), (g a'); try contradiction; [apply IH; assumption| exact Ha].
Qed.
Lemma iterZ_rel : forall {A A' B B'} (R : A -> A' -> Prop) (Q : B -> B' -> Prop) n (f : A -> A + B) (g : A' -> A' + B')
                         (d : A -> B) (d' : A' -> B') a a',
  (forall a a', R a a' -> match f a, g a' with inl x, inl x' => R x x' | inr b, inr b' => Q b b' | _, _ => False end) ->
  (forall a a', R a a' -> Q (d a) (d' a')) -> R a a' -> Q (iterZ n f d a) (iterZ n g d' a').
Proof.
  intros A A' B B' R Q n f g d d' a a' H Hd Ra. rewrite !iterZ_nat.
  pose proof (iterK_nat_rel R Q (Z.to_nat n) f g a a' H Ra) as X.
  destruct (iterK_nat _ f a), (iterK_nat _ g a'); try contradiction; [apply Hd; exact X| exact X].
Qed.

(** ** inflate_fast reads the state through its tables, window and bit buffer: never the head *)
Lemma code_at_head : forall s h p i, code_at (iset_head s h) p i = code_at s p i.
Proof. intros s h [o| |] i; reflexivity. Qed.
Lemma dodist_head : forall k x s h here f, dodist k x (iset_head s h) here f = dodist k x s here f.
Proof.
  ltac2:(KReplay.run1z (kr_t_InflatePHead ()) [] "##Q'p%1p%2p'2g0000S10g000OQ!s-$10S11g002ES12g003eS13Q13g004CS14g005XS15g0062S16g007IS17f5f4g008_S18f3f2O2S19f1f0O5Q!sD%f3!s5%O3i201fpB1120i214here!s4$1i221h!s1$2i231s!s1$3i241x!s1$4S1:i251kpB0125Q11Q12Q!tn$Q!ti$:9S1;Q16Q17g00:S!tD-2!sZ$0!s+$1!s+$!s8%3!s+$4Q10Q1:!sx5;2S1<!uv%;PS1=f3g00<hS1>Q19O1S1?g00>DS1@g00>aS1Af1O1g00@:S1Bg00@XS1Cg00AnS1Df0g00CCS1Ef1O1O2S1F!sS$D]S1Gg00F2S1H!sA$1O!va$IO3S1J!t\$5Q!w4$GJS1K!s1&jS1Lg00HHS1MQ1BQ1Hf2!sv$HeS1Ng00ICS1OQ!s%'g00IhS1P!t,$1O1S1QO1S1RO2g00JMS1SO2O1S1TQ!t0'JkS1Ug00KHS1Vg00LYS1Wg00M6S1XQ1Dg00NKS1Y!sW$4Q!sR$OdS1ZQ1YQ1Df1Q1Ef2!u`%[Q1A!s2'\O1!t~,Q!ty$Q:S1]Q!s%&!tq-^O2S1_O2!t1+Q1Zg00Q_S1`f5Q1\O2S1aO1Q!sK%!s:$aO2Q1an010!s#$20000Q1\!s7-100S1bQ1VQ!x#$S4S1cQ1b!te&VQ1C!s4$O1Q1GQ1_!wU%O1O2!t5$S1dO1S1eg00TJS1ff5!sG$1S1gQ1cQ!sD%h!u&&6g00U_S1i!v=%V=S1jf5O1!t5$WQ1hQ1g!sc%kO2Q1LQ1Mg00WTS1l!sM%!w\$!wj$XjS1mg00ZAS1nQ1dQ1kO2S1og00[XS1pg00\lS1q!zn%]NO2S1rO3g00_:S1sg00`QS1tf5g00ajS1uf5!vu'Mg00cES1v!tB+!xB/d\S1wg00f0S1xQ!t?$gIS1yQ!x|$hbS1z!s^%wQ1oO1S1{!u&%S1|O1S1}g00j9S1~Q!s6$20O2Q1xg00kNS21!t]$leS22Q1|!v4&20Q1}!sj%O2S23g00n=S24!vP$XQ23O1Q1c!s-$!w^'|!xM01!yF-!uJ&{!y[0wQ1nQ!uC$Q!u>$Q1@Q!u<'!sW$O2Q!u=+25!wt'wQ2!sI/!sD%6O1S27Q1~Q!s1%8!t80!tM&~Q1xQ21f5Q22Q26!u_'8Q27!u_'!tX$S!sz%9!tP%!sY,1nQ29!tG+S2:!ta'~Q2:!wB%2:!tb'O2S2;Q!vN,;!vN&;!vN+29!vN226!v_<w!vG1!vn,!tX%<O1S2=!tW$!s1$>!u/12<!ub'>Q2=!tn,?!tn-?!tn&?!tn,<!t]1!s4?!}S%!u53sQ!{Q&oVS2@f5!u;$d!tC'eQ1h!tZ'!sd5S2A!}s%Q!#6X-Q1N!#6K&Q!#4N%2BO2!|=$S2CQ17f7f5Q18f4f3O2f0Q1[O5Q1mQ1[Q1pQ!}P&10nO2S2DO3S2E!#4T0!#4Q0!tQ'TQ!t]+!t4+f4Q1=f4Q1>f4O1!z|$A!tr%BQ1CQ1[O!#4j$!u/$!u]&3!t^%!tC@1S2FO3i261zpB0126Q1<!#<@$f6f4f3Q1JQ1FO5!s:$!s+%!ts6f0!t4A0Q2FO!#<i$0Q!#=I%!sm%L!w8,1O1Q1R!v~&O1S2G!sK'U!{b'XQ1DQ!#9v,Q!#9q%FQ!#<w$O2S2H!v3&!sw&^O2S2I!}X0ZQ1`f4Q2HO2S2JO1Q!sF%!s:$JO2Q2J!#9B12H!#9B12K!#9B$!{'$KO!#9=,2K!#9=&2IO!#9=+2IO2S2LO1S2MQ1ff4!{_%S2N!si$!s?$O!#98&Q1i!tv$j!xY%!|[%OQ2N!sY%P!#9-&Q1l!sH%!#9%%!z8$nQ2LQ2PO2S2Q!zC$rO3!|'&4Q1uf4!#8Q'Q1v!se+!~\32Q!~\'z!sJ%wQ2QO1S2R!~d'SO1S2T!~d$!s1$U!~d+4!~d$S!u/'UQ2T!~d,V!~d-V!~d&V!~d,S!#7|=4O1Q2R!#7|7!t},@!u$+!sW$O2Q!u%,W!#7|,W!sI-!sD%XO1S2Y!uG$!s1$Z!#7|1!s{$~!uZ0X!uZ'ZQ2YO!#7|5[O1!v511nQ2[!tG+S2\!#7|,\!w-&\O!#7|,]!vN-]!vN&]!vN,[!#7|2X!#7|@!vG,!vn,!tX%^O1S2_!tW$!s1$`!x>2^!ub'`Q2_!tn,a!tn-a!tn&a!tn,^!#7|g4Q2@f4!t]$L!t>&2MQ2OO!#7w=b!#7w21O1Q!#7e,c!#59,=f3Q1>f3O1Q1IO3!#5G%mQ1FQ1pQ!#7`$d!#6C@eO2!sw&Q19!#63&!#Lv%2!s6'O6Q1=!sF$?!t7$S2fg012R!sJ%!s:$4O!#6f02GQ!uA+!u&+Q19Q2f!tu%!tgAQ2eO3e!sx'7g013oS2gf6O1!sm$!#Nq'Q!s;'!#Nv+e!#MY@i272IH!s2$7!#N_$f0O4!s0%o").
Qed.
Lemma dolen_head : forall k x s h here f, dolen k x (iset_head s h) here f = dolen k x s here f.
Proof.
  induction k as [|k IH]; intros x s h here f; [reflexivity|].
  cbn [dolen]. cbv zeta. rewrite ?code_at_head, ?dodist_head, ?IH. reflexivity.
Qed.
Lemma fast_trip_head : forall x s h f, fast_trip x (iset_head s h) f = fast_trip x s f.
Proof. intros x s h f. unfold fast_trip. cbv zeta. rewrite code_at_head, dolen_head. reflexivity. Qed.

Lemma hob_inflate_fast : forall w h, inflate_fast (whd w h) = whd (inflate_fast w) h.
Proof.
  intros [s c r] h. unfold inflate_fast, whd. cbn [w_s w_c w_r].
  erewrite iterZ_ext; [| intros y; rewrite fast_trip_head; reflexivity].
  destruct s. cbn [InflateState.iset_head InflateState.is_wsize InflateState.is_whave InflateState.is_wnext InflateState.is_window
                  InflateState.is_lenbits InflateState.is_distbits InflateState.is_sane InflateState.is_hold InflateState.is_bits].
  destruct (iterZ _ _ _ _) as [f [[mode [msg|]]|]]; reflexivity.
Qed.

(** ** the step framework *)
Lemma hob_ret : forall {A} (a : A), hob (aret a).
Proof. intros A a w h. reflexivity. Qed.
Lemma hob_leave : forall {A}, hob (@aleave A).
Proof. intros A w h. reflexivity. Qed.
Lemma hob_return : forall {A} rc, hob (@areturn A rc).
Proof. intros A rc w h. reflexivity. Qed.
Lemma hob_bind : forall {A B} (m : AM A) (k : A -> AM B), hob m -> (forall a, hob (k a)) -> hob (abind m k).
Proof.
  intros A B m k Hm Hk w h. unfold abind. rewrite Hm.
  destruct (m w) as [a w'|w'|rc w']; cbn [amap]; [apply Hk| reflexivity| reflexivity].
Qed.
Lemma hob_if : forall {A} (b : bool) (m1 m2 : AM A), hob m1 -> hob m2 -> hob (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma hob_gs_id : forall {B} (k : inflate_state -> AM B),
  (forall s h, k (iset_head s h) = k s) -> (forall s, hob (k s)) -> hob (abind (gs (fun s => s)) k).
Proof. intros B k Hk Hs [s c r] h. unfold abind, gs. cbn [w_s whd]. rewrite Hk. exact (Hs s (mkW s c r) h). Qed.
Lemma hob_gs : forall {A} (f : inflate_state -> A), (forall s h, f (iset_head s h) = f s) -> hob (gs f).
Proof. intros A f Hf [s c r] h. unfold gs. cbn [w_s whd amap]. rewrite Hf. reflexivity. Qed.
Lemma hob_gr : forall {A} (f : iregs -> A), hob (gr f).
Proof. intros A f w h. reflexivity. Qed.
Lemma hob_ur : forall f, hob (ur f).
Proof. intros f [s c r] h. reflexivity. Qed.
Lemma hob_uc : forall f, hob (uc f).
Proof. intros f [s c r] h. reflexivity. Qed.
Lemma hob_us : forall f, (forall s h, f (iset_head s h) = iset_head (f s) h) -> hob (us f).
Proof. intros f Hf [s c r] h. unfold us, wset_s. cbn [w_s w_c w_r whd amap]. rewrite Hf. reflexivity. Qed.
Lemma hob_aget : forall {B} (k : iw -> AM B), (forall w h, k (whd w h) = k w) -> (forall w, hob (k w)) -> hob (abind aget k).
Proof. intros B k Hk Hw w h. unfold abind, aget. rewrite Hk. apply Hw. Qed.
Lemma hob_amodify : forall f, (forall w h, f (whd w h) = whd (f w) h) -> hob (amodify f).
Proof. intros f Hf w h. unfold amodify. cbn [amap]. rewrite Hf. reflexivity. Qed.
Lemma hob_PULLBYTE : hob PULLBYTE.
Proof. intros [s c r] h. unfold PULLBYTE. cbn [w_r w_c whd]. destruct (ir_have r =? 0); reflexivity. Qed.
Lemma hob_NEEDBITS_k : forall k n, hob (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply hob_ret|].
  apply hob_bind; [apply hob_gr| intros b; apply hob_if; [apply hob_bind; [apply hob_PULLBYTE| intros _; apply IH]| apply hob_ret]].
Qed.
Lemma hob_DECODE_k : forall k p idx need, hob (DECODE_k k p idx need).
Proof.
  induction k as [|k IH]; intros p idx need; cbn [DECODE_k].
  - apply hob_bind; [apply hob_gr| intros hd; apply hob_gs; intros s h; apply code_at_head].
  - apply hob_bind; [apply hob_gr| intros hd]. apply hob_bind; [apply hob_gr| intros b].
    apply hob_bind; [apply hob_gs; intros s h; apply code_at_head| intros here].
    apply hob_if; [apply hob_ret| apply hob_bind; [apply hob_PULLBYTE| intros _; apply IH]].
Qed.
Lemma hob_crc_input : forall n, hob (crc_input n).
Proof. intros n [s c r] h. reflexivity. Qed.
Lemma hob_fast : hob (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof. ltac2:(KReplay.run1z (kr_t_InflatePHead ()) [] "##%ip%1p'2g014Ng015jS10g017?S11g018TS12g01:0S13f0O1O1O1i201wpB0120Q10g003eg00;2!s3$1;HS14Q12Q13f!sU$S15f0O!sD%05XQ10Q11f0O1Q14Q11!sQ&2!t&%f1O2O3i211i!t0$1g00:9!sZ$!sS%5O1f0O2O2!s^$4!t4&!s9$1g01<\!s8/6i221h!so$2!u#%O2o").
Qed.

(** a checksum update commutes by rewriting *)
Lemma is_check_head : forall s h, is_check (iset_head s h) = is_check s.
Proof. reflexivity. Qed.
Lemma check_head : forall s h v, iset_check (iset_head s h) v = iset_head (iset_check s v) h.
Proof. reflexivity. Qed.
Lemma is_window_head : forall s h, is_window (iset_head s h) = is_window s.
Proof. reflexivity. Qed.
Ltac us_comm_h := let s := fresh "s" in let h := fresh "h" in intros s h;
  first [(cbv beta; rewrite is_check_head, check_head; reflexivity)
        | reflexivity
        | (destruct s; cbn -[loopZ iterZ icrc32_upd iadler32_upd]; cbv beta zeta;
           repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end; reflexivity)].

Ltac hob_t := first [assumption | hob_t0]
with hob_t0 :=
  lazymatch goal with
  | |- hob (abind (gs (fun s => s)) _) => apply hob_gs_id; [intros ? ?; reflexivity| intros ?; hob_t]
  | |- hob (abind aget _) => apply hob_aget; [intros ? ?; reflexivity| intros ?; hob_t]
  | |- hob (abind _ _) => apply hob_bind; [hob_t| intros ?; hob_t]
  | |- hob (if _ then _ else _) => apply hob_if; hob_t
  | |- hob (match ?e with pair _ _ => _ end) => destruct e; hob_t
  | |- hob (match ?e with Some _ => _ | None => _ end) => destruct e; hob_t
  | |- hob (aret _) => apply hob_ret
  | |- hob aleave => apply hob_leave
  | |- hob (areturn _) => apply hob_return
  | |- hob (gr _) => apply hob_gr
  | |- hob (ur _) => apply hob_ur
  | |- hob (uc _) => apply hob_uc
  | |- hob (gs _) => apply hob_gs; intros ? ?; reflexivity
  | |- hob (us _) => apply hob_us; us_comm_h
  | |- hob PULLBYTE => apply hob_PULLBYTE
  | |- hob (NEEDBITS_k _ _) => apply hob_NEEDBITS_k
  | |- hob (DECODE_k _ _ _ _) => apply hob_DECODE_k
  | |- hob (crc_input _) => apply hob_crc_input
  | |- hob (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => exact hob_fast
  | |- hob (amodify RESTORE) => apply hob_amodify; intros ? ?; reflexivity
  | |- hob (fun w => _) => let h := fresh "h" in intros [? ? ?] h; cbv beta; unfold whd; cbn [w_s w_c w_r];
                            rewrite ?is_window_head;
                            repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
                                     lazymatch e with pair _ _ => fail | _ => destruct e end end;
                            reflexivity
  | |- hob _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                  set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; hob_t
  | |- hob _ => progress cbv zeta; hob_t
  end.

Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma hob_lenlens_while1 : forall k, hob (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; hob_t. Qed.
  Lemma hob_lenlens_while2 : forall k, hob (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; hob_t. Qed.
  Lemma hob_codelens_body : hob codelens_body.
  Proof. unfold codelens_body. hob_t. Qed.
  Lemma hob_codelens_while : forall k, hob (codelens_while k).
  Proof. pose proof hob_codelens_body. induction k as [|k IH]; cbn [codelens_while]; hob_t. Qed.

  Lemma hob_dispatch : hob (dispatch iv flush).
  Proof.
    pose proof (hob_lenlens_while1 19) as W1. pose proof (hob_lenlens_while2 19) as W2.
    pose proof (hob_codelens_while 321) as W3.
    unfold dispatch. apply hob_gs_id; [intros ? ?; reflexivity| intros s]. cbv zeta.
    repeat apply hob_if.
    all: unfold arm_HEAD, arm_FLAGS, arm_TIME, arm_OS, arm_EXLEN, arm_EXTRA, arm_NAME, arm_COMMENT, arm_HCRC, name_like,
           arm_DICTID, arm_DICT, arm_TYPE, arm_TYPEDO, arm_STORED, arm_COPY_, arm_COPY, arm_TABLE, arm_LENLENS, arm_CODELENS,
           arm_LEN_, arm_LEN, arm_LENEXT, arm_DIST, arm_DISTEXT, arm_MATCH, arm_LIT, arm_CHECK, arm_LENGTH, arm_DONE,
           arm_BAD, arm_MEM, arm_SYNC.
    all: hob_t.
  Qed.

  (** the loop: same fuel (the icall is untouched), and every step commutes *)
  Lemma inf_loop_head : forall w h,
    inf_loop iv flush (whd w h) = (fst (inf_loop iv flush w), whd (snd (inf_loop iv flush w)) h).
  Proof.
    intros w h. unfold inf_loop. change (w_c (whd w h)) with (w_c w).
    apply (iterZ_rel (fun x y => x = whd y h) (fun a b => a = (fst b, whd (snd b) h))); [| | reflexivity].
    - intros x y ->. cbv beta. rewrite hob_dispatch. destruct (dispatch iv flush y); reflexivity.
    - intros x y ->. reflexivity.
  Qed.
End Arms.

(* ======================================================================== *)
(** ** The leave and the call *)
(* ======================================================================== *)

(** the window fields through the window setters (uw_core's reads) *)
Section WinFields.
  Variables (s : inflate_state) (v : Z) (a : arr).
  Lemma wsize_wsize : is_wsize (iset_wsize s v) = v. Proof. reflexivity. Qed.
  Lemma wsize_whave : is_wsize (iset_whave s v) = is_wsize s. Proof. reflexivity. Qed.
  Lemma wsize_wnext : is_wsize (iset_wnext s v) = is_wsize s. Proof. reflexivity. Qed.
  Lemma wsize_window : is_wsize (iset_window s a) = is_wsize s. Proof. reflexivity. Qed.
  Lemma whave_wsize : is_whave (iset_wsize s v) = is_whave s. Proof. reflexivity. Qed.
  Lemma whave_whave : is_whave (iset_whave s v) = v. Proof. reflexivity. Qed.
  Lemma whave_wnext : is_whave (iset_wnext s v) = is_whave s. Proof. reflexivity. Qed.
  Lemma whave_window : is_whave (iset_window s a) = is_whave s. Proof. reflexivity. Qed.
  Lemma wnext_wsize : is_wnext (iset_wsize s v) = is_wnext s. Proof. reflexivity. Qed.
  Lemma wnext_whave : is_wnext (iset_whave s v) = is_wnext s. Proof. reflexivity. Qed.
  Lemma wnext_wnext : is_wnext (iset_wnext s v) = v. Proof. reflexivity. Qed.
  Lemma wnext_window : is_wnext (iset_window s a) = is_wnext s. Proof. reflexivity. Qed.
  Lemma window_wsize : is_window (iset_wsize s v) = is_window s. Proof. reflexivity. Qed.
  Lemma window_whave : is_window (iset_whave s v) = is_window s. Proof. reflexivity. Qed.
  Lemma window_wnext : is_window (iset_wnext s v) = is_window s. Proof. reflexivity. Qed.
  Lemma window_window : is_window (iset_window s a) = a. Proof. reflexivity. Qed.
  Lemma wbits_wsize : is_wbits (iset_wsize s v) = is_wbits s. Proof. reflexivity. Qed.
  Lemma wbits_whave : is_wbits (iset_whave s v) = is_wbits s. Proof. reflexivity. Qed.
  Lemma wbits_wnext : is_wbits (iset_wnext s v) = is_wbits s. Proof. reflexivity. Qed.
  Lemma wbits_window : is_wbits (iset_window s a) = is_wbits s. Proof. reflexivity. Qed.
End WinFields.

(** iset_head moves out of the other setters, and the other fields read through it *)
Section HeadFields.
  Variables (s : inflate_state) (h v : Z) (a : arr).
  Lemma wsize_head : iset_wsize (iset_head s h) v = iset_head (iset_wsize s v) h. Proof. reflexivity. Qed.
  Lemma whave_head : iset_whave (iset_head s h) v = iset_head (iset_whave s v) h. Proof. reflexivity. Qed.
  Lemma wnext_head : iset_wnext (iset_head s h) v = iset_head (iset_wnext s v) h. Proof. reflexivity. Qed.
  Lemma window_head : iset_window (iset_head s h) a = iset_head (iset_window s a) h. Proof. reflexivity. Qed.
  Lemma total_head : iset_total (iset_head s h) v = iset_head (iset_total s v) h. Proof. reflexivity. Qed.
  Lemma mode_head : iset_mode (iset_head s h) v = iset_head (iset_mode s v) h. Proof. reflexivity. Qed.
  Lemma hold_head : iset_hold (iset_head s h) v = iset_head (iset_hold s v) h. Proof. reflexivity. Qed.
  Lemma bits_head : iset_bits (iset_head s h) v = iset_head (iset_bits s v) h. Proof. reflexivity. Qed.
  Lemma is_wsize_head : is_wsize (iset_head s h) = is_wsize s. Proof. reflexivity. Qed.
  Lemma is_whave_head : is_whave (iset_head s h) = is_whave s. Proof. reflexivity. Qed.
  Lemma is_wnext_head : is_wnext (iset_head s h) = is_wnext s. Proof. reflexivity. Qed.
  Lemma is_wbits_head : is_wbits (iset_head s h) = is_wbits s. Proof. reflexivity. Qed.
  Lemma is_window_blk_head : is_window_blk (iset_head s h) = is_window_blk s. Proof. reflexivity. Qed.
  Lemma is_total_head : is_total (iset_head s h) = is_total s. Proof. reflexivity. Qed.
  Lemma is_wrap_head : is_wrap (iset_head s h) = is_wrap s. Proof. reflexivity. Qed.
  Lemma is_bits_head : is_bits (iset_head s h) = is_bits s. Proof. reflexivity. Qed.
  Lemma is_last_head : is_last (iset_head s h) = is_last s. Proof. reflexivity. Qed.
  Lemma is_mode_head : is_mode (iset_head s h) = is_mode s. Proof. reflexivity. Qed.
  Lemma ucb_head : UPDATE_CHECK_bytes (iset_head s h) = UPDATE_CHECK_bytes s. Proof. reflexivity. Qed.
  Lemma leave_need_head : forall flush c r, leave_need flush (iset_head s h) c r = leave_need flush s c r.
  Proof. reflexivity. Qed.
  Lemma uw_fresh_head : forall b g, uw_fresh (iset_head s h) b g = iset_head (uw_fresh s b g) h.
  Proof. reflexivity. Qed.
End HeadFields.
#[local] Hint Rewrite wsize_head whave_head wnext_head window_head total_head mode_head hold_head bits_head check_head
  is_wsize_head is_whave_head is_wnext_head is_window_head is_wbits_head is_window_blk_head is_total_head is_wrap_head
  is_check_head is_bits_head is_last_head is_mode_head ucb_head leave_need_head uw_fresh_head
  wsize_wsize wsize_whave wsize_wnext wsize_window whave_wsize whave_whave whave_wnext whave_window wnext_wsize
  wnext_whave wnext_wnext wnext_window window_wsize window_whave window_wnext window_window wbits_wsize wbits_whave
  wbits_wnext wbits_window : headdb.

Lemma uw_core_head : forall s h src e cp, uw_core (iset_head s h) src e cp = iset_head (uw_core s src e cp) h.
Proof.
  ltac2:(KReplay.run1z (kr_t_InflatePHead ()) [] "#,yPp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2g002ES10g003eS11g01>=S12Q11Q11g00;2S13Q12g01?KS14!s<$1@^S15g00GJS16Q!se$HHS17g01B8S18g008_S19f4f3O2S1:O1S1;g00JMS1<O2g01CQS1=g01DlS1>g01FGS1?Q1:g01GbS1@g00HeS1Ag00IhS1BO1g01I2S1CQ!su%DO2O2Q1<!s'+:n010!s#$20000S1EO1S1Fg01JKS1GQ!s6%Hf2g00LYS1If1f0O2S1JQ16!ud%JkS1Kf0g00KHS1LQ1IQ18!s_&MQ1HO2O1S1NO2f0Q1N!t>01S1OO6S1P!vK$05XS1QQ10Q!v>&1KdS1R!st$6!s=$7!s2$9f5f4O2S1SO1S1T!u@$S1UQ1=Q1>Q1?Q1SQ1@Q1AQ1BO1Q1CQ1SO1!up3S!up3VO1S1Wf1O2S1X!ss%g01LAS1YQ1VQ!x5$Q15Q!sO%ZQ1<f3Q1If2Q1WO!s'$6O2S1[!t^&\!tz$[O!sv$]!uI'0GjS1^!u@$LQ1If1!ve%Q1Kf1!s9%Q1WQ1G!t4&_!v[%`O2f1Q1`!v[3a!sE%b!tA$O1S1c!u{'YQ!u+0ZQ1_!t|&!uW%dQ1aO6S1eO2S1f!sM%f0!uJ/bO2S1gQ1b!uM%h!s8$!uJ$hO1O2!wY'Kg01M]S1i!wj-G!tQ$fQ1Lg00>DS1j!s:$fO1Q!u%%O2S1kO1!st$k!st%>Q1k!w`&k!u]-101S1lO1S1m!sT$l!sT%=Q1l!vM$jQ1m!s{+Q1l!sa3n!s71!s41Q19!u+'!y|3f5O1!x7&o!yo+f5!yn1f5!uA%pO2S1q!sU&r!s-&sf5!yx3tO1S1u!wG%v!wp-t!ys-!sJ$w!wO/uO!s'$!wL$x!t'&y!t}$x!tM%z!u/'!ynBu!wL$!t/${!yE%|!yn%|!tw3}!sE%~!yn'20!yn1!u#+wQ1{f3Q1dQ1}O6S21O2S22!uE,22!ve$!uB+~O2S23Q1~!uE$24!s8$Q18Q24!yk0Q!yf522!x_'G!s}&}!ya&2!wr$8Q25!ya'25!ya%25!x~226O1S27!sT$6!ya'26!t$&27!s{+Q26!sa38!ya?f4O2O3i201apB0120Q13Q1!v$-!yr/4!yr'29!yr,4!yr2!v/$S2:O2S2;!sU&<!s-&=f4!wy22>O1S2?!v;$!s1$@f2Q!#7K&Q1Kf0!xt'8!sG&AQ2@!xK%BO2f0Q2B!sy3CO6S2D!u<$!#7<+Q1XQ!#4}&Q!#3v/!#3L%Q1e!x`&!#3C'2E!#3U$2F!tM$E!uP%GQ!}TLvQ!{K+!zI/!z$'!#4g&!yp-H!yp,H!x>%!x,F!x$-1Q1H!s+$!up=2G!zm?1f!yk%f0!#5J+2I!zg&I!zg+I!zg&I!z+3JO1S2K!sT$J!zg+J!zg'K!#5J+2J!uO?!vq[Q21!vr4L!}v&M!td$L!uI%N!vxHi211z!v}$1!v}&2@!v}hQ1_!v%&S2OO2S2P!w%&PO1S2Q!w+&P!|F&RQ2P!w/3SO1S2T!sZ$S!w/+S!w/'T!w/-S!w/f2N!uL?!#5:&f0!#54,U!uH&U!yK+U!yK&U!uB3VO1S2W!sT$V!uB+V!uB'W!#54,V!uBM!|&-!x''!wA&HQ1O!wA%X!x;Yf0Q!wj$!w_8YO1S2Z!uC$Y!uC+Y!uC'Z!w_-Y!w_~!w_1Q1{!vc&S2[O2S2\!wc&\O1S2]!wf&\!z,&^Q2\!uL3_O1S2`!sZ$_!uL+_!uL'`!wi-_!wif2@Q2C!t}%a!|~Z2O!wj>bO1S2c!uD$b!uD+b!tK'c!wj-b!sa3d!s73e!wpaf0Q!wG$!w<8fO1S2g!tv$f!tv+!#3I&2g!w<-f!w<aM!w+7=Q1\f0O2Q!uZcQ2[!u[>hO1S2i!u[$h!u[+h!u['i!u[-h!sa3j!s73k!ua5S2l!ud38Q1YQ1EQ1PO2S2mO1S2n!uw;Q1WO2S2o!z0,1=Q2F!v6%d!w-?Q!tG,S2p!w0,!s2+2A!tC6!t84!tO&q!t<BS2r!w]1=Q1y!tt%k!xnE!v0$2>Q2DO2S2sO1S2t!tk,!t%7Q1uO2S2u!xk,1=Q2M!t@%j!z>KS2v!v',!s2,n!v7B2q!y~:O!tN%!~R7wO1S2x!y}$w!y}+w!y}'x!~R-w!|ZM!v60!v'4!vB&y!v/N!ux't!ux\!x;$!#34$!u~8zO1S2{!u~$z!u~+z!u~'{!u~-z!u~f2y!tv:[!wp%!~o7|O1S2}!tp$|!tp+|!tp'}!~o-|!tpM!~i%~!{_3C!#LD$!w22!#S]-!#Z?:f0!#Z9B30O1S31f!u9&!#F$$30!#Ms+!sG%2!#Px,31O!s'$6!s{'!s7$!tX&!#S-@31Q1G!sy&3O2O1S34O2f1Q3!#N301S35!sE%6!#S-%Q!#S'-!tn+32Q33!#S'$35O6S37O2S38!sD'7!u+/6O!s'$!s,&!u+1!#?~1!x3$33Q!tS'9Q18Q38!xV%>Q1>Q38Q39O2S3:!uy&:!y723;O1S3<!s_$;!y7'3;!t&'<!t&&O2Q3;!{%~2[!za$!zI&!{/63=O1S3>!tv$=!tv+=!tv'>!{/,3=!{/R3?!#7h3!{/D7f0!zg&!{6/p!{&B@O1S3A!{&2@!{&-!sG$B!x|/AO!s'$!{&,A!{&LA!{&$!sy$!#D-$3D!{&%D!{&3E!sE%F!{&8!tn'3BQ3C!{&&EO6S3GO2S3H!sD'G!u+/FO!s'$!z}$F!u+2!{&8CQ!tS'I!xQ$H!{&/HQ3IO2S3J!uy&!#RL1S3KO1S3L!s_$K!y2+K!t&'L!t&&O2Q3K!{&N!y-20Q19Q2;f3O2S3M!s6$!y4;!#ae%!y:&S3N!y#;OO1S3P!y#2O!y#-!sG$Q!vy/PO!s'$!y#,P!y#LP!y#$!sy$R!w3%S!y#%!tf4T!sE%U!y#8!tn'3QQ3R!y#&TO6S3VO2S3W!sD'V!u+/UO!s'$!y#$U!u+2!y#8RQ!tS'X!xF$W!y#/WQ3XO2S3Y!uy&!#Oc1S3ZO1S3[!s_$Z!y#+Z!t&'[!t&&O2Q3Z!y#Ri221i!y+$2!#Cv,!#55$!#`X&3M!xf&!#Ok$!#pp43]O1S3^!#3h?!#hA'9Q1qf4O!#3`@_O1S3`f1O2S3a!yb-_!yb-!sJ$b!w\/`O!s'$!yb,`O2S3c!yeJ`!ye$!s|$d!wq%e!ye%e!#3f2f!sE%g!ye&S3h!yh1!tt'3bQ3d!yh&fO6S3iO2S3j!sD'i!u2/gO!s'$!yh$g!u2+k!yk@!s}$!tO$lf0!ye,jQ3lO2S3m!w}&nQ3m!yh3oO1S3p!yh$o!yh+o!t#'p!t#&O2Q3o!#3i\!#L563aQ!wX+3hQ!uX;3l!x=&!u37qO1S3r!u3$q!u3+q!u3'r!u3-q!u3N!#D/1!#5v$<!#5v$s!s6$!{B?!#</'!{24tO1S3u!#5k1!#p-,!sG%v!x{/uO!s'$!{/,u!#5kKu!{+$!sy$w!y2%x!{+%x!tf3y!sE%z!#5k7!tn'3vQ3w!{%&yO6S3{O2S3|!sD'{!u+/zO!s'$!{%$z!u+2!z~8wQ!tS'}!sS&!{#%|Q3}O2S3!#qc$Q3~!xo240O1S41Q18Q40!xo'4!#l}$jQ41!s}&O2Q40!xoN!#CkVu!#Cf942O1S43!tq$2!tq+!#_Y&43!#Cf+42!tqMf4O2S44!zf&2!zf-=f3O2!zcAf0!z[545O1S46!z[145!z[,!sG%!#IG-46O!s'$!z[+!s7$!z[H46Q1G!sy&8!xg$49!z[$49!tf3:!sE%;!z[7!tn+47Q48!z[%4:O6S4<O2S4=!sD'<!u+/;O!s'$!u3$;!u+2!z[748Q!tS'>!sS&!z[$4=Q4>O2S4?!ut&?!xh3@O1S4A!xh$@!xh+@!s}'A!s}&O2Q4@!z[N!xd-2!zf%6!xZ;f!y%$!#I@&f6!#w+16O1O2S4BO2S4C!#8q$4D!s-&Ef5O2S4FQ19f6!s2%G!wa3HO1S4If2!yI0H!yI-!sG$JQ1<f4Q1If3Q4IO2Q4I!yI-I!yI82!yI,2!yI'I!yI$!sy$K!wU%LO2f2Q4L!tf01S4M!sE%N!yI8!tn'4JQ4K!tf&f2O2S4OQ4MO6S4PO2S4Q!sM'P!u5/NO2Q4N!yR%N!u52!yR8KQ!t\'R!sS&!yR%QQ4RO2S4S!u}&!#q51S4TO1S4U!yR$T!yR+T!s}'U!s}&O2Q4T!#5/W!y;04Ef6!xK3VO1S4W!xK2!$2H,!sG%X!v</WO2Q4W!xK-W!xKLW!xK$!sy$Y!vN%Z!xK%Z!tf3[!sE%\!xK8!tn'4XQ4Yf4Q4OQ4[O6S4]O2S4^!sD']!u+/\O2Q4\!xB%\!u+2!xB8YQ!tS'_!sS&!xB%^Q4_O2S4`!ut&`!xB3aO1S4b!xB$a!xB+a!s}'b!s}&O2Q4a!xBMf5O2O3f!$&r'5Q1rO1S4c!$$j3!xa$4FO1S4d!{X%e!xI-F!xI-!sJ$f!vC/dO2S4gQ4d!xL-d!xLLd!xL$!s|$h!vX%i!xL%i!xL3j!sE%!$5D$O1S4l!xO1!tt'4fQ4h!xO&jO6S4mO2S4n!sD'm!u2/kO2S4oQ4k!xR%k!u22!xR8hQ!tY'p!us&q!xU'nQ4pO2S4!$4z$Q4r!xU3sO1S4t!w3$s!xU+s!t$'t!t$&O2Q4s!xUMS4u!}t34EO1S4v!x9%w!x9-E!u}%!$+h$!u|'vO2S4xQ4v!x0-!s:$y!x3Jv!x3$!tB$z!v9%{!x3%{!x33|!sE%}!x3+~!x31!tn,4z!x2&|O6S50O2S51!x2&5!u40}O2S52Q4}!x2%}!u4'53!x5@zQ!t[&54!sV&5!x5&51Q54O2S5!#cf$S57Q5!$5+258O1S59Q18Q5!#bZ%=Q58!t'&59!t'&O2Q58!}gSpB!$0]-G!}k%5:Q!#M;'!x^/!xL7!}_$DO1S5;!vG%!xK75<!xKKf0!vF%=!xB$5=!xB25>!sE%?!xB'5@!xB8Q5;f0!xB%5>O6S5AO2S5B!sC'A!xB-5?O2Q5?!u$$!s2$!u$%C!x?>f0Q!tW'D!sU&E!x>'BQ5DO2S5!#`z$S5GQ5F!x>3HO1S5I!x>$H!x>+H!x>'I!t'&O2Q5H!x>X!#v$-!x>$J!x>91Rf0!}m$5K!xG6!x?'1If3f!{z$Lf0!xG+!s8%M!xFHf0!}j$!y<$N!vV%O!xN%O!xN3P!sE%Q!xN+R!xN;Q5N!xO&PO6S5SO2S5T!sD'S!xO/QO2Q5Q!xO%Q!u0'U!}g?5NQ!tX'V!sU%W!xN'TQ5VO2S5X!xN&YQ5X!xN3ZO1S5[!xN$!#^\'5!#^\&5[!t&&O2Q5!#^\J0!xN6!#<S$sO1S5\!#<S2!#<A6!#7-&!#<-<!#;+9f0!#;'05]O2S5!#@T&5!#@T%!#:yH!#:^'5^!#:^$5_!tU%5!$0Y1S5`O1S5a!vd$`!vd+`!vd'a!#:^+5`!|4M!#:[3!zS$b!{l%c!{lBQ5bO2S5dQ5b!v^,!s:%e!#57H5bQ!{h'f!{h%f!{h3g!sE%h!{h+i!{hEgO6S5jO2S5k!sD'j!u,/hO2S5lQ5h!{k%h!u,+m!{lC!t\&n!sV&o!x+'kQ5nO2S5p!{m&qQ5p!x/3rO1S5s!x/$r!x/+r!t''s!t'&O2Q5r!#5=PS5t!#:X5!{p$u!#5@+!{p=Q15!#?$$5v!{yC!#E%C!#:O&w!x=%w!x=3x!sE%y!x=&!|o8Q5v!#:L'xO6S5zO2S5{!sC'z!x9/yO2Q5y!x6%y!#DqDf0Q!tQ'|!sR&!x/%{Q5|O2S5!#AT$Q5}!x+3~O1S60!x+$~!x++~!x+&6!s}'O2Q5~!}5N!x$+!#:B-sO1S6!#x^3!#:3/!vH,!v'%!#:&3!wvHf0Q!#Dc%62!wv$62!wv26!$#t$64!wvB!#Da'63O6S65O2S66!sD&65!ww-64O2Q64!tz$64!tz1!#DZ9!tR'7!#jb,66Q67O2S68!wv%6!#Cp1S69O1S6:Q18Q69!wv'69!wv':!s|&O2Q69!wvJ0!wv5!#Zg$YQ1s!v$'\Q!#]j+6!t,$1O6S6;O2S6<f4O2S6=!s^$!}J/wQ1=Q3NQ4v!#9r+~!w1D4|O6S6>O2S6?!w1'>!x}&!#Hb$S6@!#He-!w-6!#HG'6?!#HG$6A!vo&A!vo3BO1S6C!vo$B!vo+B!vo'C!#HD+6B!voW2!vo<5u!#ay$1!#c5261Q5u!y2%!$#P$6D!z}3EO6S6FO2S6G!wC%H!wC91!#uO$!#9F-v!#I61S6If5O!#I=-6J!ws5f0Q!w;Lf0!w:&K!w:&!#~l1S6LO1S6M!w:$L!w:+L!w:'M!w:-L!#3{V!w:16G!y\'F!{'-!#3/$1Q6!$%f$6NO2Q6NO6S6OO2S6P!vu%Q!vu6!v=4f0!zJI!wP+!{C%R!w=$!vH%!#`#%6!#`#26TO1S6U!vH$!#`#'6!#`#&6U!vH-!#`#1S6V!vKU>Q6!$]n%6W!uw%X!yn8f0!y@&Y!y@4!w9%R!yD$S6Z!uZ$!v<,!tc>0!tc>PQ6NO2S6[!tc%\!tc8!sS'!$Zf$S6]!tJ%!tv$^!tv,6Y!tT10!v9LG!#@b&u!yL+_O2S6`!td%a!td6!tG/!tp,Z!#V`$6b!tp-c!yP93Nf0!~[3dO1S6e!y&$d!y&+d!y&'e!y&-d!|Lc>Q6!#b>$S6f!$%s$!uY@!u<:f!ss+R!{V&gf5O2S6h!wN1S6iO1S6j!uQ$i!uQ+i!uQ'j!uQ-i!uQc=Q6WQ61O2S6k!uQ9f0!uPD!uN'!$&q$!x=$6!$O826lO1S6m!uK$!$pB'6!$pB&6m!uK-!$pB26n!|=U=Q6[!uN&o!wy:!sM&]!z9$!wP%p!ua+f0Q!tE0!|-D!#QW$qO1S6q!#QW3wQ!t%-!tG'b!tG+Q6!$hFI!#Ns6!#RH&!#Nh66r!s_'!#Mn8f0!#Mm06sO2S6!$#d&6s!t$&!#Mc56u!xx7!#MH&6t!#MH$6v!|E&wQ6v!xD3xO1S6y!y#$x!y#+x!y#'y!#MH+6x!{LM!x6%z!#MH/2Q!#k_4!xn%4y!#>3$!w`-53!s9-!{M557!sE%9Q56f5O!#~|1S6{O1S6|!uK${!uK+{!uK'|!{L-{!}qN!xo@Q15Q4CO1S6}!xx<!xuAQ6}!xv2~O2S7!$JN&6~!xv<!xs?70!xs%7!$sb$Q7!uL2S72O1S73Q18Q72!vK'7!$'+&73!xp,72!xpQ!xm215!$|+$!xq75<!yI$74!}V31!#W'6!#Hl/7!s_$!#Lw&75!#Hl/!#>/-!yh@!vK&6!#8b$77!#6B+19Q77!y{678O1S79!vV$!#jA'7!#jA&7!#jA,7!#jAMS7:Q!|G21Q1<Q!#Q_'7:!zFDf6O1!#4<<7;!u{'!#[~B!#Vf%7<O2f2Q7<!tx-000S7=!sE%>!#Qn%S7?!wx9!t`%!#Vm&7=O6S7@O2S7A!w{'@!#Qt,7>O2Q7>!u+$!s2$!u+%B!x%6!#Vp,!t['C!sU&D!x@'AQ7CO2S7E!#5Z$7FQ7E!w93GO1S7H!x8$G!x8+!#B@&7H!t'&O2Q7G!{hX!#Vw&!#oK-!{d+!{Z+5@!{p$C!zf;E!sE$G!#5P'F!zS7IO1S7J!uA$I!uA+I!uA'J!#lV+7I!uAM!z00!yVM!y-+K!yW%K!yW3L!sE%!$GA$!#XG2!{674OQ7LO6S7NO2S7!$K;&7N!yU/MO2Q7M!yU%M!#5w<!#XL'1<Q!tW'P!sS&!yP%OQ7PO2S7!#m/$Q7Q!w23RO1S7S!w2$R!w2+R!w2'S!s}&O2Q7R!yM`18!#@a$7T!yU?!#zcD!#g,%7U!wU%U!wU3V!sE%W!wU+!#7$<!#:F&7VO6S7XO2S7Y!wT'!$/?-7WO2Q7!$/?$!s2$!#7/=!#g'-!tZ'Z!#R#%!#7G'YQ7ZO2S7[!#7G0[!{r7\O1S7]!wf$\!wf+\!wf']!t3&O2Q7\!{rXK!#6|BLf0O6S7^O!#tn,7_!wvH!$G1%O1S7`!wu%`!wu3!%$m$7!|u,c!|OIaO6S7dO2S7e!wy'd!wy/bO2Q7!#9+$7b!u+'f!|QC!t\&g!sU%h!wv'eQ7gO2S7i!#6}%jQ7!#MD1S7kO1S7l!wn$k!wn+k!wn'l!t&&O2Q7k!wnJ!#tj%S7m!#7$2J!|Q35KQ19Q5M!zS-5R!s9$U!#7/:W!sE$Y!#7/'X!z;7nO1S7o!uK$n!uK+n!uK'o!#w7+7n!uKM!z;,!#sQ%CO1S7p!$9a1!xg7!xI%pO2Q7p!#>O+!s7$!#3EG7p!y}+q!zN%q!zN3r!sE%s!#7tOrO6S7tO2S7u!zK't!u$/sO2Q7s!zK%s!u$2!zI;!tW&v!sS&!zG%uQ7vO2S7w!up&!$t31S7xO1S7y!ww$!#Lw'7!#Lw&7y!s}&O2Q7!#LwQ!#7t2p!zA4c!y]$e!zA/i!s9$m!zA;o!sE$q!zA+p!zA7zO1S7{!uH$!$t8'7!$t8&7{!#IO,!$t8N!|b22Q!#Sp4!uG%6r!uG46u!uG@6w!uG'6v!uG7|O1S7}!uG$!$tg'7!$tg&7}!uG-!$tgM!|b04B!|ZK4BO2Q4B!|Z,4BO2S7~!|]I4B!|]'80O2S81f2Q8!#_C282!sH%3!sR+4!|cH82O6S85O2S8!#M,&8!#r~-83O2Q83!u1$!s2$!u1$87!|fB!t]'8!sV&!#=&&86Q88O2S8!$sV$S8;Q8!$sY28<O1S8=Q18Q8<!x%'8<!t'&8=!t'&O2Q8<!ws?S8>!vC0!#85$8!$^q&0S8@!#P|0!s6&!#MZ0!zd/7;!zQ-7?!s9$B!zd:7D!sE$F!zd'7E!zd68AO1S8B!ua$A!ua+A!ua'B!#Jl+8A!zdN8!$aM2!#D<4!#:i$7_!uG/!uZ%f!uG;h!sE$j!uG+i!uG7CO1S8D!uG$C!uG+C!uG'D!#=6+8C!uGJ0!uG0S8E!#5r+8EQ1RQ1p!$YE$!$TQ2!$TE/Y!s/'?f7!$TN17O1O2S8F!}S'!zW%G!|>,7!|>%5Q1If4Q!sO$8F!~',8FO2S8Hf6O!#;f63!~/,3!~/&8!$v#&S8IO2f3Q8I!~+3J!sE%K!sO+L!uB1YQ!to<f3O2S8MQ8JO6S8NO2S8!#Lk&8N!u>/KO2Q8K!~8%K!u>+P!u>/!~<;!tm&Q!sZ&RQ!#HC'8OQ8QO2S8!#rx$S8T!sv%9Q8Sf6!yF5UO1S8V!yF$U!yF+U!yF'V!t9&O2Q8U!yFN!#7M&f0Q8H!u7&8LQ8P!uO68RQ8TQ8!#tp28WO1S8X!th$W!th+W!th'X!th-W!thMf6!$PU$g00:9S8Y!t[$9Q7~!#4J$ZO!#;c&8ZQ8ZO3eQ81!{@5!yw0!#O:$!#Y%$!yv%!{E18!{E%[!ya+\!z'3]!s>%^!sH+_!z'3!|J+8Q8[!|61`!zE,8!zE%6Q1I!%dM%8aQ8]O6S8bO2S8c!zE'b!sM,Q8^O2Q8^!zE%!s2$[O2S8df7!zEE!u/&e!sZ&f!zE-cQ8eO2S8!#oG$S8h!sv%9Q8gf7!zE5iO1S8j!x[$!#qv'8!#qv&8j!t9&O2Q8!#qv?!z7+Q8_Q8d!z+7fQ8hQ8g!tO3kO1S8l!tO$!#LF'8!#LF&8l!tO-!#LF?f7!$WM&!#41-f!$1$$8m!xP+n!yk5!#6,2!xd-9!yi29!yi%oO2S8!$;h%8!%bZ%8r!x~,9!x~%7Q1I!$cc%8sf5O6S8tO2S8!#I;&8t!sL,!u$&5f!%3X$8vO2S8wQ8!$N0$8vO2Q!tE%xf8!y6C!sj'y!sY&z!y5-uQ8yO2S8{!u+&|f8O2S8}!y8${!s3%~!|6290O1S91Q18Q9!$ol'9!$ol&9!#I6$1O2Q90!y:Hf0Q8x!y97zQ8|Q8!$UF292O1S93!tM$2!tM+!#kB&93!tM,!#kA?f8!y8&!#4''!#9L/!~,78af4O6S94O2S9!$lz&94!}{-!#48%f4!w8$96O2S97Q9!$ns$96!~4&f7O2S98!#5:'98Q98O3e!w{0!si&9!~2%9:!zg5!vK/!#}8'!#=z1:!zp2:!zp$9;O2S9!$+X%9=!s-&>!ui,:!ui%8Q1If7f!u=$?f!u<$S9@!tr,6!tr%AO2S9!#Hk$S9Cf9O2S9DQ19Q9B!s3%E!x13FO1S9G!x1$F!x1+F!x1'G!t#%O2Q9F!#3^:!ur19CQ9!%db29HO1S9I!t3$!$T,'9!$T,&9I!t3,!$T+1f9!$ci,1Q1iQ8{O1S9!#XU3!tR%9DO1S9K!t6$!s1$L!t9&D!t9'K!t9,!$7o-100S9M!uI/f0!sl$CO1S9NO2S9O!so$!#De%f0!w7'PO2S9QQ9C!ui1!u/%!#DN%9R!u6-uO1S9SQ!s:,8!uJ&!#G6,!tY1!uP$@O1S9Uf0O2S9V!tY/Q9U!tZ'WO2S9X!tZ11!tZ3Y!tF-!tZ$ZQ!s:,iQ8|O1S9[!v~5f0Q!vm-9P!va3000!u'09U!v_$!u-$\O2S9]Q!tj:S9^!#gX4!tV%_!xV:!w]$`!$C3$!xM/`!v%'a!xP6Q!t62!#3p&8!#T1&9[!#7F%9bO2S9c!#7v$!$|>1KQ9`Q!y%%df0!uz5!t3+2!vs-rO1S9e!uC39d!tP&9CQ9aO2f9!u+7!zS1!vj%fQ!z2:S9g!vj2!|:59O!~o$Q!sV%h!x5A1iQ9>O1S9i!tI&j!z;1i!w8'kO2!z8Bl!t`'SQ!s2+!#R54!yQ%9N!#AQ$9X!tt%m!}f6nQ!uc418!w2&o!|[-n!uG1<!|S%p!w?'AO2S9q!vl:r!vl3!#Ql39VQ!tl6!tA2!{q$>!#8?$sQ!t<:!vH,t!t<'ZQ!s2+18Q8qO1S9!$Sv39]!tP8!u25!z?5fQ!xnD!u2%=!u2%v!u2;S9w!u5,x!xK,!s2+!wX/!tK&p!xO$q!se%y!tU4S9zQ!s|,!u|-pO1S9{!su4sQ!sk6!u|6!v^-9z!ub7<!ub%|!wnC!sw&8!uP5v!tYJ{!tY?!#>X$}!yDE~!tW,9~!sc&8oO2S:!t_%!#Gy<!#@/0;!#@/1;!u~$:1O!#Ms-:!%}S+f;!#@%$9Q1If8f7O2S:3f7!#W+$!#?~&7!~|$:4O2S:!&#e$S:6Q!s6%7f:!~D%:6f:O2!zD:f0Q:7Q:!%$51f:!#Db/9y!#CI+yQ9yO3e!s@'D!s@,DQ9DO3ei231bn0112301!#?O$pB2123Q9{g01O6S:8f9!vb&9O6Q9ug01PRS::Q!#J{&:;O6Q9{Q!sF%og01QnS:<Q!#K;&:=!s^$Q!sN%Zg01SJS:>Q8rQ8tO2S:?O6Q9eg01Tg!s[,@O6Q9Sg01VCS:A!sS,B!t3$Q!s{%TQ::!#JM':CO6Q9_!s9$!#JX%:D!tA$Q!t1&Q!s|%Jg01W`S:E!sa,FO6Q9[Q:E!sa,G!tO$Q!t?$1=Q8}Q9bO2g01Y<S:HQ8|f8Q9bO3O6!}A$}O1S:Ig01ZWS:J!sE$O2O6Q1i!sB&Kg01\5S:L!sB,9TQ!u'+!tx$JQ!tX+GO!#G}3:KQ:I!#=~$8}!yn&:K!#Jx'8}!#6w=9[Q9_O2Q9cQ8!#jq00!#K:$e!#:1+1!#?O7EO1S:M!~u$!s1$N!#?X%E!tX'M!#E#+!$0f00S:OQ!#E#4BO1S:PO2S:Q!so$BQ9!s4$R!#G\3!#3q59Z!tu,!t+/!#D@%BQ9WO2S:S!sr11!sr9!#Gj5f0Q!uX-!#Cj$E!#8k:9]Q!t8:S:T!#;}C!v~&!v,$U!#CO'!vu+!#FR&:V!vx6Q!t-2!#CO'!$@q&9J!#CO%:!v-$X!#CO9:UQ!wQ%Yf0!u_5!t3+2!#<-;:Y!tH&9BQ:V!#CG&E!zP;9fQ!xV:S:Z!vP3!zP4:QQ19Q:R!sV%[!w`?j!x}'kO2!xzG!#Bd::P!#7F%S!tC%\!{K6]Q!u25!#;X,:]!tf-p!tf'AO2S:^!v%:_!{\>!{V+!tZ6!t7-sQ!t+:!#>K=!{<,!t%6!tc5!#B'6!w\Av!tc;S:`!#=d':a!wZ,!s2+!#As::^!se%b!tE4S:cQ!s|,!#?V5!vG,!sc5!ud6!vF-:c!uJ-|!w/J!#A[7!tII{!tI:}!tICS:d!tL,:dQ!#AE?:5!#?{%e!#?{'5!#?{AeQ:!&Eb1!#?{1:b!#?a':bQ:b!#?{,E!#?{+EQ9EO3e!#?v9!#?G%!#?/&!#?W'Q!#?G1!#>+1!#=Y%!#>r-C!sN7!#<j&!#>1,~Q:WO2Q:HQ8{f8Q:W!#>+'~O1S:fQ:J!#bn%!#>#%!s=$gQ:L!s=,!t>+!t-&!#6w2gQ:f!#=j%!$u6&:g!#=j+~!~7;1KQ9JQ9TO2Q:X!#bn0!#=j+!vh8!tP2!#c`'9!$Jn$>Q1>Q95Q9!|^$!$~H$S:i!#kh&:h!#kh1!|q$jO1S:kQ18Q:j!#]l&:j!uF'k!#an$O2Q:!%}51!uF0!tX/:iQ:h!t43lO1S:m!t4$!$]I':!$]I&:m!t4,!$]H1!#k>$!v+E8!#R~$!#wnB8Mf3O6S:nO2S:o!sG&:n!#wd-mO2S:pQ8m!#j8$m!#wg&:q!#wgD!#l~%:r!sY&s!w],:oQ:rO2S:t!w]&u!#wf&:t!#wf1!vO$vO1S:w!vO$v!vO+v!vO'wf!$w<&:!$[S1!wk;8nQ:!&%E6:sQ:uQ:t!tN3xO1S:y!tN$!$6H':!$6H&:y!tN,!$6G?!#w=$e!#}O18I!vE%!%_X&S:{!#5'=!x@,!#oi68!%E0$IQ8o!st+|O6S:}O2S:~!xQ'}!#oq4Q:!%AR$;0O2Q;!$~T$!s2$8oO2S;1!#ooD!sh+!sZ'3!x^-~Q;2O2S;!$~P$S;5f8O2S;6Q19Q;4!s3%7!vL1S;8O1S;9Q18Q;!$W5';!$W5&;9!t?&O2Q;8!xeHf0Q;1!u;6;3Q;5Q;4!tN3:O1S;;!tN$:!tN+:!tN';!tN-:!xe@!#orVQ8\O6S;!vK$!%]Q&;<!#os4Q8\!w<%>O2Q;!$Vb$!s2$!#oq';?!#:7';?Q;?!#oq1!sg+@!#or$;A!z<5!vL/!#or1!#o>79?!zE&9!%`8&S;BO6O2S;C!tG,;B!s@%DO2S;!$Ws%;Ff9O2S;G!y/$E!s3%!#mX1S;IO1S;J!w_$!$Ui';!$Ui&;J!t$&O2Q;I!#7MEf0Q;FQ;!$Y:2;KO1S;L!t4$!%|^';!%|^&;L!t4-!$|p1f!#oI3;4O1S;!&A%4!tS$;GO1S;N!t7$!s1$O!t:&!$ZN&;N!t:-!$ZN1S;P!uK/!#QI$;FO1S;QO2S;R!sp$!#r[%f0!w;+SO2S;TQ;F!u17!#BK%;U!u8,:~O1S;VQ!s:,8!uL&W!uL,!tZ1!uR$CO1S;Xf0O2S;Y!tZ/Q;X!t[+ZO2S;[!t[B\!tG,!t[%]Q!s:,iQ;5O1S;!%yd4Kf0Q!vp-;S!vc6!u+0;X!uR$!u/$_O2S;`Q!tj:S;a!#N428!tV&b!xY:!w_$c!#R{&!xP,c!v&+d!tn7!t72!#3K&;5!sf'^!#6|'eO2S;f!#R}9;cQ!y,%gf0!t410!t4/!#R}<;g!tI'FQ;d!#R}%!vm?f0Q!vd%hQ!z,:S;i!vd2!|75;R!~n$T!sV%j!x/A9i!tA&k!z-09i!w&+lO2!z'Bm!tY'VQ!s2+!#SY7;X!vp$!tm$[!tm%n!}[6oQ!u\4!#Oh-;o!u8,!#SY$;FQ!#5o$p!vS:q!vS3W!vS4YQ!tZ6!t7-sQ!t+:!u~,r!t+']Q!s2+!#Sh4;`!t88!tr4!yf6hQ!x=@9v!tr;S;s!tu,!#p`'<Q!s2+!#Sh:;p!se%u!wm6vQ!s|,!sm'!#Sh6!sc6!ud6!vF-;v!uJ-|!w>C!sg&!#Sh7!tII{!tI:}!xaEw!tL,;wQ!#n/H!#mY7:!$Dx&:1!#>D'x!#ma/Q;!%G<$;yO2S;!#G#$S;{Q!s6%|!#Te&;{!#Te1!#C[2|Q;!${<1!#Te1;u!#A:+uQ;u!#Te+;G!s@,GQ;G!#Teb;]Q!#m%$:}O2S;}!#TH,;VQ!#lo$!sA%~!sd-;WQ::!#GL'<0O6Q;bQ::Q!#GW&<1!t&%!sw1MQ:E!s\,2O6Q;^Q:E!s\,3!tE%!t:$1=Q;6Q;e!#U_$;5f8Q;e!#U_&;6O1S<4Q:J!s@$!#U_&!s=%5Q:L!s=,;WQ!to'!td%MQ!tI'!t>$!#5w1<5Q<4!#;5%!&sE&<5!#Gb,6!#7q=;^Q;bO2Q;fQ;!&tP1!#l\0;VQ!#<_8HO1S<!uY%!s1$7!tY&!$3p&<6!#B:,!#E?2<8Q!#B:4EO1S<9O2S<:!sp$EQ;SO2S<;!#Dq3!~16;]!tv,!t+/!#AR%EQ;ZO2S<<!srH!#D~5f0Q!uY-!#@{$H!w#;;`Q!t8:S<=!#9UC!w#&!v,$>!#@`'!vv+>!#<\&<?!tS7!t/2!#@`'4!#@`&M!#@`&<@O2S<A!#@`9<>Q!wS%Bf0!t410!t4/!#@`<<B!tI'EQ<?!#@`&!vR=hQ!xX:S<C!vR3!zS4<:Q19Q<;!sV%D!t6?k!y#'lO2!x|G!#@+:<9!#6C$<<!tC%E!{M6FQ!u24!#<+-<FQ!#@+2E!#@+$<G!v%:H!{^>!{X+!tZ6!t7-sQ!t+:!#<U=!{>,!t%6!tc4!#?u7!w\@9v!tc;S<I!#<1'<J!wZ,!s2+!#?u:<G!se%K!w^6LQ!s|,!#=p5!vG,K!udG!vF-<L!uJ-|!w/J!#?u7!tII{!tI:}!tICS<M!tL,<M!#?u@;z!#>x$<N!#>x'z!#>x@<NQ;!$m@1!#>x1<K!#>^'<KQ<K!#>x,H!#>x+HQ;H!#>xe!#>m2!#>b2!#<f$!#>D4!#<n$!#=~,7Q<@!#=~%4f8Q<@!#=~'7O1S<OQ:J!#_]%!#=~%!s=$PQ:L!s=,!t>+!t-&!#6w2PQ<!#S]&!#\<&<P!#=n,7!|S;1KQ;MQ;WO2Q<A!#_]3!#l`V;A!t+$>Q1>Q;=Q;@O2S<!%-c$S<R!#l`&<Q!$YJ5<SO1S<TQ18Q<!'$d'<!'$d&<T!#^]%O2Q<S!uG>!tY/<RQ<!%0$2<UO1S<V!t5$!$ax'<!$ax&<V!t5-!$ax1!#lbJ:{!{l&!#lbBQ8IO6S<WO2S<X!sH&<W!#lc,:zO2Q:!&H@$!s2$8FO2S<Y!#l`D!#iB&<Z!sZ&[!w^,<XQ<ZO2S<!&~2%<]!#la&<\f!$eI4<^O1S<_!vO$^!vO+^!vO'_!t9&O2Q<^!sa1!wl;:{Q<Y!u66<[Q<]Q<!&H92<`O1S<a!tO$!%uP'<!%uP&<a!tO-!%uP?!#lc%!#qjD4Q19Q87!$o>989!sE$!$r9%9Q8:!$o>5<bO1S<c!u&$!'#L'<!'#L&<c!$tB+<b!vSC8>f5!u0=7TQ:8f5Q1pO2S<dO6Q5JQ::Q!'B{&<eO6Q5:g01]SS<f!s>,gO6Q6qg01^o!se+hO6Q4cg01`L!sO,iO6Q7TQ!t&$61Q:<Q!'Cw&<j!t=%!t2%ug01ai!sC,k!tG$Q!t7&Q!t'$5\g01cE!sK,l!t@$Q!t3$1=Q6\!%jT$:HQ6[f4Q61!#6-$=Q6X!s@,W!s@->Q6a!sr$g01dbS<mQ6`f4Q1<!sE+HQ6_O2Q<mQ6Gf4Q6_!s@+QQ6N!s@&Pf4Q6N!s@+!$[2$!s@$<!st-Y!st$O!t;$f=S<n!sy&O!sE'19Q1sf4O2S<oQ6FO2Q<n!s8$Q6F!sJ'<oQ6;!s@/;!#8b&<oO1S<pQ:J!sl&O6Q1G!s=&qg01gYS<r!sB-5!sB&sg01i7S<t!sB,61Q!we%uQ!wP%\Q!w3$!#7`/RQ<p!&P&0<!#yt&<sQ!%g'+<pO!s'$6O!$EE%<!%1S8!&Oz5<pQ<q!#4:$uO2f1Q<u!{I-000S<v!sE%!%/d$O!%1S0!t^/<q!%lw$<vO6S<xO2S<y!sD'x!t|/wO!s'$6O!s2'!%1OA<qQ!tS'z!sS&!#6$$yQ<zO2S<!$B`$Q<!#X&1S<|O1S<}!x&$!%+d'<!$WY&<}!s}&O2Q<!%+dZ6!&y:$6k!w506!&Lt'6o!uP96_!%t-%fQ6!&F12<~O1S=0!u,$!%zk'<!$+[&=0!%f5%O2Q<!%zkM!z7$!#U^%!%SX:!%8i%GO1S=1f2O2S=!z;-4!#;n%f!&>c-=1O2S=!s-$!z=+=1!z=82!z=,!%/3&=1Q1G!t?&!$gQ$=5O2f2Q=!'Qa2=!$@c$=7!zE7!th-=4!%/0$=6O6S=8O2S=9!zD&=8!u-/7O2Q=!$N0$!s2%1!zDA=4Q!tR':!sS&!zD$=9Q=:O2S=!#wi$Q=!&zw1S=<O1S==Q18Q=!%/#'=!%/#&==!s}&O2Q=<!x=J!%=f4f6O!ww&>!v8+f6!#@f+!%400!sV%O2!s/'6O2S=!&?L$S=@!sE+S=A!x5I!sW%Q1G!s^%O1S=BO2S=Cf2Q=!$iH2=D!sH%!#zh$O1S=F!x;/!u+4!s{$!xC&DO6S=GO2S=!&VP&=G!xC/EO2Q=EO6S=IO2S=J!s8$S=K!uI-L!xS?!t;%Q!tq'M!s^-N!x^'HQ=MO2S=O!vN&PQ=O!xa3QO1S=!|[$=Q!xa+Q!xa'R!t/&O2Q=Q!xa?S=!&ah0!%4b$=!$H+&!&2n+!~'%!#Q'0!}q7!xy0!}l^!%Z~%=!%Ov$=!%Ov2=!%NB$=W!}c?Q!%Z{0=VO6S=XO2S=!%Ov&=!%Ov-=WO2Q=!%Ov$!s2%!}gAf0Q!tU'Z!}f0YQ=ZO2S=!%%y$Q=[!w:3\O1S=]!x'$!%Oc'=!%Oc&=]!s}&O2Q=\!}fN=!$O?2!'`a&!w|1!%P%/GQ!%Oh/!wdHf0!}>0^!wh%^!wh3!'fF$=`!whF!}91_O6S=aO2S=b!wm'a!wm/`O2Q=!&xT$=`!&2`D!}$'!t^&c!&2d,=bQ=cO2S=d!wp&!'Ho2=eO1S=f!wp$e!wp+e!wp'f!s|&O2Q=e!wp]!#Y+$Yf!&k]+!'ea%!&&b'!x7$O!s/+6S=gO2S=hf4O2S=i!si$!}O/>Q!&2o$!#7,+!s>%F!wL3!#5A$jQ=I!#5-$2!sY3!vq/!#4P+j!#4P%!'i5%=!'i52=lO1S=m!vV$!$AN'=!$AN&=m!#4M,l!vVW2!vV@Gf5O1!&2R9!{z'!sJ$!y$%nO2f1Q=n!{#3oO6S=pO2S=q!w-%r!w-91>Q19Q=?!#Ow$<!vb-S=s!w@5f0!w4Qf0!w3&!$B@$Q=!$@b2=uO1S=v!w3$u!w3+u!w3'v!w3-u!w3dQ=q!}K'pQ!&2D4=o!vr%wO2Q=wO6S=xO2S=y!v_%z!v_6!vA4f0!zGM19Q=H!w>$!vA%!#Hv%=!#Hv2=|O1S=}!vA$!#Hv'=!#Hv&=}!vA-!#Hv1S=!%1M0!vDH>Q=!$Kl%>0!up$>1!yQ8f0!yA,>!}[59Q=J!uS%!v-0=~!w~U>Q=yQ=wO2S>3!t`%4!t`8!tC$@!{0%!th+5!th,>!tM2!v/Mq!#75+5O!y?+>6O2S>7!ta%8!ta6!tK/!tm&K!tm29!y89!&205>:O1S>;Q18Q>!$D6'>!$D6&>;!xu,>!$D600!w8W>!#Jh$S><f!&,55!uR2!u<:!#jp$=Of5O2S>!&`M01S>>O1S>?!uF$>!uF+>!uF'?!uF->!~Xc=Q>0!#:#'S>@!uJ9f0!uID!uG$P!x2$>!'F91S>AO1S>B!uG$!%QV'>!%QV&>B!uG-!&E62>C!uJX3!uJ-D!wn:19Q=A!wH%E!uU+f0Q!tA0!{pAR!t5&f!t7$F!sl$!$O}=f7!#:q+!%Ot018!%PN$!s/'!#H''!s?'S>G!#gE-!%P$@!s[%Q1G!sb%O1S>HO2f3Q>H!|I3!#gv$>J!#Mj&>KQ!#i\0!u&4!s{$!#i_$>IO6S>LO2S>M!sL&>L!uL->JO2Q>J!uD$!s2$!uD,N!#icC!t6$Q!to'O!sb-!$FC$>!}C$MQ>OO2S>!#nK%>R!#ik&>Q!#ik5>SO1S>T!zG$!#nK'>!#nK&>T!t=&O2Q>S!|hN1!#uG+>!'hJ&>KQ>!'d%6>PQ>RQ>!#n~2>UO1S>V!th$!#n~'>!#n~&>V!th-!%QxM!#j:$!#vj'>!$d1+>EQ>EO3eQ=C!zt5!%P#B8!$Rg$G!%O{$O1S>W!yn3X!s>%Y!yn+Z!yn38!yn,!st,!$Sa$>XO6S>[O2S>\!yn'[Q!$Sa+>YO2Q>Y!yn%Y!yn%!%QV$>]!%OWC!t6$Q!to'^!sb-_!yn-\Q>^O2S>!&CE%>a!#u;&>`!$bu5>bO1S>c!x+$!#m-'>!#m-&>c!t=&O2Q>!#m-C!y=&ZQ>]!yU7_Q>aQ>!%w@2>dO1S>e!tO$!&FS'>!&FS&>e!tO-!&FS?!%O_'!%OAGf9!x2,9!x2%9O1f7Q!%N_%>fO2S>g!x1'fQ!$^B$!%NG018!%Oo%>h!$]ZC!t-%!$y^$>i!sa-j!x%-gQ>iO2S>!#L4$S>lf8O2S>m!x+$k!s3%!#J42>oO1S>p!v^$!'G?'>!'G?&>p!$jF'>o!x-Hf0Q>h!x,7jQ>lQ>k!tM3qO1S>r!tM$!'FY'>!#B:&>r!tM,!'FX?!$]_?!}#>f4O6S>sO2S>!&CI&>s!|~%!%N>1!|;'f7O2S>!$C;+>uQ>u!$]O0!t,%!#es$>v!|u-w!yp5!vB/!$]V0f:!u+,:!u+%:O1f8Q!%Mh'>x!t@,:O1!%+J&S>!&gs$S>zf9O2S>{!xn$y!s3%!+862>}O1S>~!wG$}!wG+!%-z&>~!%,H'>}!}h;!u91>zQ>y!t32?0O1S?1Q18Q?!%UP'?!%UP&?!u1+Q?!#Eo0!$v`%!$]F->kO1S?!+H6$!ve4>{O1S?3!uC$!s1$!$Ce%>!%'2&?3!uF,!$r-1S?5!uI/!$B1$>zO1S?6O2S?7!so$z!%/h$?8Q>z!u[1!$2z/?9!u$-gO1S?:Q!s:,8!u<&;!u<,!tK1!s]$xO1S?!%D-$?=!tK&!u<&!%SH&?>O2S??!tZB@!tF-!tZ$AQ!s:,iQ>lO1S?B!vp5f0Q!v_-9P!vS3!%B\2?<!t1$!u-$CO2S?DQ!tj:S?E!#`i3!tV&F!xH:!wO$G!$CS&!x?,!%UJ%S?H!xB6Q!t62!#GL'!#ZX&?B!#6R%?IO2S?J!$CQ9?GQ!xs%Kf0!uz5!t3+!%M[+!#8c$!u?1?!#E7&>zQ?H!$CU%!u$4!zA1!vf%LQ!z-B!tF&!{}5?7Q19Q?8!w;%M!x-A1if:O1!tB&N!z00!sA%!w1'OO2S?P!z4BQ!tc':Q!s2+!#:U$!xP6?<!w#$!t{$?!t{%R!t{G!|+%SQ!t\B!tY';!v>4=Q!t7IQ18!%^B%?T!t<;S?U!uu,V!tB'AQ!s2+!y-:LQ!w`7!ss,!v[@?S!vS$P!tO%W!snAK!tQ+!#>~&?X!sn$!$Y;@f;!#:%+;!#:%$;O1f9Q!%Gh2!s>%7!#9~%?!#G&$S?Z!y\,!sF+S?[O2S?\!$AF&?Z!%/#@?\Q?!'GK1!$AF1?W!#=''?WQ?W!$AF+>{!#=E+{Q>{!$3A:?AQ:>f9Q>fO2S?]O6Q?:Q:A!s8+^O6Q?;Q::!#BI'?_O6Q?F!s9$!#BT%?`O6!xd$!sf$2Q:E!sT,aO6Q?B!s9$!sT'b!t4%!t&$1=Q>mQ?I!$24$>lf8Q?I!$/r&>mO1S?cQ:J!s@$!$AV&!s=%dQ:L!s=,?;Q!tg'!t\%2Q!tI'!t>$!}33dQ?c!#6V%m!#5o&d!#BX+m!#4Q<!sy$FO2Q?JQ>!#ip0!%F31?:Q!#8#8|O1S?!#I6$!s1$!%0y%>!#cS&?e!#=I+!%G=1S?g!#=I5yO1S?hO2S?i!so$y!#=I%j!#?~3!#3%6!'f>,!t+/!#<p%yQ!#<a$k!srH!#@45f0Q!uX-!#<B$|!#4+:?DQ!t8:S?l!#52C!v~&!v,$m!#<#'!vu+m!#7t&n!vx6Q!t-2!#<#'!%vP&?2!#<#&oO2S?p!#<#:mQ!wQ%qf0!u_5!t3+!#<#Aq!tL'yQ?n!#<#&|!zT;?LQ!xZJ!zQ4?iQ19Q?j!w%%r!wa?N!t_'OO2S?s!t>G!#;D?h!#5]%k!tJ%t!tJ?SQ!t?I?!'nK3?=Q!t%AT!t%;S?u!uE3!#:l;!vW6!sd5!#:l>s!t@%v!sn@!#:Y??YQ!#9W$w!#9W'Y!#9WAwQ?Y!un2!#9W1v!#9W+vQ?v!#9W,|!#9W+|Q>|!#9W=!#9M&!#9C&!#7O$!#8}+!#7O$!#8_,nQ?o!#8_%kf8Q?o!#8_'nO1S?xQ:J!#U3%!#8_%!s=$yQ:L!s=,!t6+!t-&!z>3yQ?x!~~&!&Ld&?y!#8O+n!|y;1K!sy$;O2Q?p!#U30!%@pY>!&sk$!#Wv$tQ>vO2S?!$q5%?{!#\y&?z!#\y5?|O1S?}Q18Q?!#uj'?!#5F'}!%?b'?!#ui1!uF0!tX/?{Q?!#Cn1S?~O1S@0!t4$!$>i'?!$>i&@0!t4,!#u+1!%@p[!#hV=f3O6S@1O2S@!$u=&@!#j{%!%@i1!#gj'@3!#hNH!%@q%@!#kh+S@!&kC,@2Q@4O2S@!'VV%@7!#hM&@6f!%@u4@8O1S@9Q18Q@!%;7'@!%;7&@9!%?M'@!%;6HQ8nQ@!'Xb6@5Q@7Q@!'fe2@:O1S@;!tN$!#v#'@!#v#&@;!tN,!%;6@!%@u7>!+u5$@<!#fq&@=!#4H=!#ayE!t$%!#5y'!s?$!t#%>O6S@?O2S@!+7<&@?Q!%A$4@!'V<$@AO2Q@!+93$!s2$!#Im'@B!#bPH!sp+C!sb-D!xu-@Q@CO2S@!%;'%@Ff8O2S@G!xx$E!s3%!#q12@IO1S@J!wS$!%;''@!%;'&@J!tC&O2Q@I!x|Hf0Q@!&n16@DQ@FQ@!%Vl2@KO1S@L!tN$!%;E'@!%;E&@L!tN-!+8}?!#bSZQ>WO6S@MO2S@N!x5'MQ!%A74>W!wC%OO2Q@O!x5%OO!#bj1@P!#9r'@PQ@P!#bj5!so+Q!#bk+@R!zb5Q!#`X01!#bkG!zk,!s?,!t<%SO6O2S@T!tZ,:O1Q@S!v{%S@!+9T$S@Vf9O2S@W!yJ$U!s3%X!wz3YO1S@Z!wz$!+a@'@!+a@&@Z!s}+Q@Y!#8+Ef0Q@VQ@!$A|2@[O1S@\!t4$[!t4+[!t4'\!t4-!$@R1f!#c/3@EO1S@]Q!#Hd7@WO1S@^!t7$!s1$_!t:&!&F^&@^!t:-!&F^00S@`!uK/!#Le$@VO1S@aO2S@b!sp$!+fq%f0!so&S@cO2S@dQ@!';Q0!#ZU0@e!u8-@O1S@fQ!s:,8!uL&g!uL,!tZ1!s]$TO1S@hf0O2S@i!tZ/Q@h!t[+jO2S@k!t[Bl!tG-!t[$mQ!s:,iQ@FO1S@!+X-4Kf0Q!vp-@c!vc6!u+0@h!t1$!u/$oO2S@pQ!tj:S@!%4?218!tV&r!xY:!w_$s!#N?&!xP,s!v&+t!tn7!t72!#3f&@!%>3&@n!#7C'uO2S@v!#NA9@sQ!y,%wf0!t410!t4/!#NA@@!'7b&@VQ@t!#NA%!vq?f0Q!vh%xQ!z1B!tF&!|85@b!~o$d!w=%y!x0A!#`4%!tB%z!z30!sA'!w3&{O2S@|!z7B}!td'fQ!s2+!#N};@h!w$$!t|$!#N}$@~!t|>?SQ!tNB!tK'g!v14iQ!t%AT!t%;SA0!uT+A!t/+mQA!#O4@@xQ!w@7!ss,!#O4E@|!tO%2!sn@!#bgb!#9}+!s?,!x_$A3!#c$3QA!#Cu%SA!%9E%A5!yC,!sG,SA6O2SA!&+$'A!%k'21!#PQ0A7QA!%7r0!#PQ2A2!#=C'A2QA2!#PQ+@!#cD+@WQ@W!#JI:@m!#c&$@?O2SA8O6Q@f!#c&$!s8%9O6Q@gQ::!#Bz'A:O6Q@r!s9$!#C,%A;O6!xl$!sf$]Q:E!sT,<O6Q@n!s9$!sT'=!t4%!t&$1=Q@GQ@u!#QI$@Ff8Q@u!#QI&@GO1SA>Q:J!s@$!#QI&!s=%?Q:L!s=,@gQ!tg'!t\%]Q!tI'!t>$!|r2A?QA>!#6@%!%Pi&A?!#C0,G!#8,>nQ@rO2Q@vQ@!%DO0!#c'1@fQ!#7j8XO1SA@!uY$!s1$A!tY&X!tY'@!#=E,!'qf00SAB!#=E5UO1SA!w7$D!sp$UQ@cO2SAE!#?|3!~x7m!tv,!t+/!#<]%UQ@jO2SAF!sr1!#6wJ!tr$!uY-!#<-$X!w#;@pQ!t8:SAG!#5%C!w#&!v,$H!#;k'!vv+H!#7^&AI!tS7!t/2!#;k'!&&y&@]!#;k&AJO2SAK!#;k9AHQ!wS%Lf0Q!#ES2!t4,!#;k@A!&gJ&@UQAI!#;k&!vV=xQ!x\J!zT4ADQ19QA!%a{$AM!t3?z!y$'{O2SAN!y$G!#;/>AC!#5a%!%cT$AO!tJ>?SQ!t?I!{5/!{/+!t%AT!t%;SAP!uE3!#:x:!vW7!sd5!#:x=AN!t@%Q!sn@!#:x?A4Q!#9[$R!#9['4!#9[ARQA!%3_0!#9[3Q!#9[+QQAQ!#9[,X!#9[+XQ@X!#9[=!#9Q&!#9G&!#7S$!#9%+!#7S$!#8c,HQAJ!#8c%Ef8QAJ!#8c'HO1SASQ:J!#Uh%!#8c%!s=$TQ:L!s=,!t6+!t-&!}\3TQAS!#3$%!%H\&AT!#8S,H!yF;1K!~i$gO2QAK!#Uh0!#c/Y@!&q&,@NQ@QO2SA!#R0%AV!#c/&AU!#c/5AWO1SAXQ18QA!&o@'A!#J6&AX!#T]%O2QA!&o@1!uG0!tY/AVQA!#R'2AYO1SAZ!t5$!#S9'A!#S9&AZ!t5-!#S91!#c1J@!'b7$!$LaIHO6SA[O2SA!$Eq&A[!$La,@<O2Q@<!#X4$!$O#/A]!#c9H!#_o&A^!sb-!$Eq,A\QA^O2SA!$Eq%Aa!#c:&A`!#c:5AbO1SAc!v^$!$Eq'A!$Eq&Ac!t=&O2QA!$EqI@=QA!$Eq6A_QAaQA!$Eq2AdO1SAe!tO$!$Eq'A!$Eq&Ae!tO-!$Eq@!%7NI=FQ19Q=L!$W1$C!u<5=Sf!%67=1=Q>4Q!$ka':HQ>3f!s7+!%3|%>1!sH10!sH2>Q>!'yx%<mQ>7!%4#/=rQ>6!s@%=qf4Q>6!s@+zQ=w!s@&yf4Q=w!s@+i!st+=h!%4#/=rQ=x!%3<$!st$=x!%3z'SQ=p!s@$f5f4Q=p!s?/g!s?-g!s?%TQ:J!&vn$O6Q1GQ1SO1SAfQ<r!s<,5!s<&gQ<t!s<,!#3b-RQ1T!%3A01S!|6'g!$h$-TO!s'$!zy$!|6$TO!$X+6!,Tl6TQA!+iv$AhO2f1QA!&162Ai!sE%j!#iA%!~;/!t^0Af!$mf$AiO6SAkO2SAl!sD'k!t|-AjO!s'$6!s,%!t|1!~%7AfQ!tS'm!sS&!}s%lQAmO2SAn!ul%A!'B$1SAoO1SAp!|<$!$KO'A!$KO&Ap!s}&O2QA!+khJ!%'{/>FQ>@!w-0=!%6_'>D!uI9>6!{T,><Q>!&+62AqO1SAr!u&$!$L+'A!$L+&Ar!$g<%O2QAq!u&M!%3>%!}[;3!'C;$Q:HQ2!wn$!{y%3\Q<mQ2;!s8,2tQ:>!,:#'As!#=e$1YQ3]!#85'Q3]O1Q1G!s-$SAtf!,V083^QAt!xD%uO2f0QA!%:S01O6SAv!vj$:>Q3]Q!s3$6Q1?Q1:Q2:O2g01jVf4f3Q2:!},%;Q:J!'0<$O6Q1Dg01l1!s6,8Q1>Q2sQ2aO2SAwO1Q::!s6'!sF,mQ2XO2SAx!sF&!s6%!ur%!ug-2!+%t&2DQ1<f2!|n&!$~;%!,GD%AyO2SAzQAyO6SA{!uC'2sQ!s3$!sr+!&,,&2?!sr-2AO2Q2AO6SA|O2SA}O1SA~!wF&A|!tb%nQ:>!,Aa&!sv,m!wS'P!tj6!,Ms%B0O2SB1QB0O6SB2!tj+mQ!s3$!sr'1!'?K'F!sr/MO2Q1MO6SB3O2SB4O1SB5!tZ&B!w6&GQ!w'$<f!w'/GQ!vx$<f!vx-1GQ2sO1SB6g01mOSB7!yy'!sC&mO1SB8QB7!ua/5!s[&9g01nlSB:!s[/5!s[&;QB:!s[/!#6]1M!#Pm&1>QB!#[?$QB5!#6;1B0!#5Q3!w$+B;!v4%!vg&O2SB<QB!s{$8QB!%8x%!#517!,Og$!$;c&B8!w^&O2SB=O1!se$!,4C%>QB!%GR%B!$l{2B>O1SB?!sT$!$oD'B!$oD&B?!s{+QB!$oDJ!%AS22A!vB-A!+<j%A~!vB2A!+>l4!|0+B9!vB%!{o&O2SB@QAy!vB&@!vBD!+[G&B6!|f&O2SBA!vB&A!vB+!+5l%B!$o\2BBO1SBC!sT$!+5l'B!+5l&BC!s{+QBB!vBMf3!#[l%QQ10g020JSBDQ1:f2f1f0O4Q19QBDf4!s6'!sV&i242cppB0124i251e!s1$5i263src!s3$6i271h!s1$7i281s!s1$8o").
Qed.
#[local] Hint Rewrite uw_core_head : headdb.

Lemma leave_tail_head : forall flush s h c r,
  leave_tail flush (iset_head s h) c r = (iset_head (fst (leave_tail flush s c r)) h, snd (leave_tail flush s c r)).
Proof.
  ltac2:(KReplay.run1z (kr_t_InflatePHead ()) [] "##mgp%1p%2p%3p'2g003eS10g002ES11Q10g021bS12g023:g00;2S13!s>%4RS14f3O!sM%05XS15g025kS16Q11g026KS17O2S18Q!s9$Q12Q18g00GJS19!s:+O2S1:g00U_S1;g00GjS1<g00HHS1=g00@:S1>g027\S1?g0294S1@g008_S1Af4f3O2g02:OS1Bg00>DS1Cf0g00KHS1Dg00LYS1Eg02;`S1Ff1O1g02=7S1Gf2O1O2O1S1HO!s1$S1IO1g00HeS1Jg00ICS1KQ1Kg00IhO1O1S1LO1S1MO2g00JMS1NO2O1Q1<Q1=Q1HQ1NO2S1OO1S1P!td$>TS1Q!u]%g02?4S1RQ1Ig02@OS1S!s1%B1S1TQ!tI%2CJS1U!w#%D^S1Vg02F8S1Wg02GXS1Xf2Q1BQ1Cg02I7S1Yf!tN$DQ!uX$JSS1Z!uX&KiS1[!uX,\!uX']!sf+MES1^Q1]O1Q!uw,_O1!sr%NbS1`Q!s6%HO2Q1HO4S1aO3S1b!uQ$P>S1cQ1_Q1bO2O4Q!u^'Q1IQ1_O4n010!s#$20101!sE'7f1g02QZS1dg02S8S1ef0Q1C!s%%g02TXS1ff1O1Q19Q10!vz%g02V0S1g!s>%!w;&JQ!wc$!s%'LO1!s$%S1hO1S1iQ1N!tR-000O2!sz'=g02WHS1j!vK&X`S1kO2!sz'!sf$lO1S1m!sk<g02Z5S1n!xh$!sn'ZRS1oO2!s:0[gS1pO2!t+,l!ts%q!t%6O2S1r!ts';Q1n!s+$=!xO%Q1Z!|}%[f4!xE%!v%$!sF-F!sF%G!sF0!sH$f7g02]=S1s!s7&g02^PS1tf3!ts$_gS1uO2!xG$a6S1vQ!sA%!to44S1wi201xi211si221cn20011!sG$121!s%$2!x]+Q1Ag02bLS1x!s7'!~i,!u`$:!uZ$!|P%>Q1?Q1@f4!zc%Q14f4!z]0yO1Q1MO2!xs+PO2S1z!z;-RQ1yQ1S!s+$TQ!sW%!zt${O2S1|Q!zr&!s4$}!zu0y!zu8w!uU7S1~O3!#4#%biS20!uR'~O3O4S21O3i231zpB0123Q13!sF$AQ1@f3!uQ,3!}q'Q1Ff0!x$%1!}g&22!s,%3O2S24f2O2S25!sl$5Q!#6N0!vc8!su%!vG2!vD/f0Q1Sf0Q1T!sQ%aO3S26O2!v>&26!~20f0!v:50!v::Q!ut%41i!ut$4Q!#9#&cFQ1!t:$0i255bytespB1125i265check!s5$6S27Q1SQ24O1Q27!ugJ!v|$yf!vM$8!y;729!y;028!us$Q!sS%aO2S2:!ut,:!#5$028!uu$S2;!y4H!ux$!xi-!t7%4O1S2<!s4$!uH:!tq4!{-%f0!we&=!to,=!to$!t^]?!t^&>!t^?!w$-f0!yd@!tz${O2Q!|a$!teZ!|0%RQ24!xm%Q2<Q1U!to$VQ1WQ1Xf1!|K'Y!#8X$!#5m&!ym$[!|K'!#33%2?!sT'^Q2?O1Q!|b%O2S2@O1!s`$`Q!s1$22O2Q22O4S2AO3S2BO2S2Cf2O2!}$@z!|-0!upX4!{,02>!w+1!s>$2!s6'S2DO2S2E!tM$9!te;f0!w_-!vn$1@f5!#3{+5!#3{-!t4$Gf3!#3{&F!v?'G!wI$G!zw$GO1!wN3!#4s'Y!#4s-Z!sv%[!sv,!#7^&2I!wQ-IO1Q!t8,J!wQ,J!s?&Q2FO4O3S2KO2S2Lf4O2S2MQ1cQ2JQ!s;%N!#7`/AQ2G!sL%OQ2J!#?a=Q1dQ!#<O@4!u8%5!#<O:!sF$G!sF0!#<O$8Q!#<J'Q1t!sN%u!s7%v!s7&!#<;52P!#<+BQ!#<#<!xY/2LQ!v312G!v%7!t>9S2QO3f4O2Q!#:h'2QO3O4O3f0!#39&jQ1|O1S2R!#39,!tu'2M!vx$eQ2N!#CR'Q1fQ2MO1S2S!#CQ-Q1g!s=$!{K+!#C-?f0Q!#Bw$!#Bg4S2T!sO,n!sR&!#B[$f0Q!#BQ&!#BD4S2U!sA%!xs42H!x^+2F!xI-6!xI12!xI32!xI3S2V!#97-!v>>LO1!v;4L!v;@S2W!v>-Q1j!sW$S2X!vG>Y!vG1Q2X!vH'!s1$!vI>Z!sA$!uE%S2[!#9=2g!y&&\!y&K!xz1f0!u_@]O2Q!u2$!tU0Q!tU5f!tU&^!tUJf0Q!vd$!t'@g00:9S2_!st01AQ1|!#?L$`!s~&1}!uU-^!x<02\!{LIQ2R!x+<!x%3R!x%,R!x%>!{I:1!t`%Q1O!{A%5!{A11!{A31!{A5aO2S2bO4O2!{$$`O1S2cg02cfS2d!v<&O6!{0$!sB$eg02eCS2f!sB-j!sB&gg02f`S2h!sB-!x,2!w,8c!w,1e!w,Kg!w,Lg!w,,g!w,C2a!~L1!#7[/!s;+|Q2bO4S2i!#JX$!#6i,i!#6i$e!#6h,yO1S2j!{57O!{5'J!#3P0OO1S2k!#3S3O!#6hB2TO2Q!#5i%!#4e3!t;;G!#4e5G!#4eAlO!#4e1GO1S2m!#4e=n!w[3m!w[,m!#4e?o!#4e/p!#4e5!w#$q!w#K2kQ!#4<$nO2Q!t+0Q!t+5f!t+&r!t+Jf0Q!v;$!t'A!#47128!{~'_!tu-r!{~1q!{~Kj!{~Lj!wI,j!{~GS2s!#31'8O1S2tQ2d!#Nh%!#3+%!s=$uQ2f!s=-j!s=&vQ2h!s=-5!uzFt!uz1u!uzKv!uzLv!uz,v!~ziyQ2sO4S2w!~z4w!~z&i271bn0112701!#CS$pB2127Q1RQ25Q2BO2g02h=Q24f2Q2BO3O6Q1?Q25O1g02iX!s?$!ve%T!s<'k5!s<-S!s<'lS!s<-@Q1Af3!#W#$xQ2!#XB$mlf3f2Q23!t4%4Q2xO1S2yg02oG!sT%!wu,!#[6DQ2x!#J>%2y!#Nd,zO!#Tv02DO!#Q+1z!u+$z!uH$zO1Q!#N}${O2Q1cQ2@Q2{!#Tw1zQ2@!#J>D!#3?&|!#Hk]Q2E!tF-C!t_'B!t_24!t_7!tG9S2}O!vy$!y5-}!#91'5Q18g030eS2~f4Q2xf1f0!z8;2~f4f3!sH%S30!s}330!z4+81rpB0128!s+$2i291h!s1$9!s+$1i2:5flus!s;%:o").
Qed.

Lemma inf_leave_p_head : forall ans flush w h,
  inf_leave_p ans flush (whd w h) = let '((s', z), a) := inf_leave_p ans flush w in ((iset_head s' h, z), a).
Proof.
  intros ans flush [s c r] h. unfold inf_leave_p, whd, RESTORE. cbn [w_s w_c w_r]. cbv zeta. autorewrite with headdb.
  destruct (leave_need flush _ _ _); [| rewrite leave_tail_head; destruct (leave_tail _ _ _ _); reflexivity].
  destruct (is_window_blk _); [rewrite leave_tail_head; destruct (leave_tail _ _ _ _); reflexivity|].
  destruct ans as [[b g]|]; autorewrite with headdb; [rewrite leave_tail_head; destruct (leave_tail _ _ _ _)|]; reflexivity.
Qed.

(** the call: the entry state, then the loop, then the leave *)
Definition sent (s : inflate_state) : inflate_state := if is_mode s =? TYPE then iset_mode s TYPEDO else s.
Definition wentry (s : inflate_state) (c : icall) : iw :=
  let w := LOAD (mkW s c (mkIR 0 0 0 0 0 0 0 0 Z_OK)) in
  wset_r w (irset_ret (irset_out (irset_in (w_r w) (ir_have (w_r w))) (ir_left (w_r w))) Z_OK).

Lemma inflate_p_entry : forall iv ans s zc flush, inflateStateCheck s = false ->
  inflate_p iv ans s zc flush =
    let '(stop, w) := inf_loop iv flush (wentry (sent s) (icall_of_zcall zc)) in
    match stop with SRet rc => ((w_s w, zret_of_icall (w_c w) rc), None) | SLeave => inf_leave_p ans flush w end.
Proof. intros iv ans s zc flush Hc. unfold inflate_p. rewrite Hc. reflexivity. Qed.

Lemma sent_head : forall s h, sent (iset_head s h) = iset_head (sent s) h.
Proof. intros s h. unfold sent. rewrite is_mode_head. destruct (is_mode s =? TYPE); reflexivity. Qed.
Lemma wentry_head : forall s h c, wentry (iset_head s h) c = whd (wentry s c) h.
Proof. reflexivity. Qed.

Theorem inflate_p_head : forall iv ans s zc flush h,
  inflate_p iv ans (iset_head s h) zc flush = let '((s', z), a) := inflate_p iv ans s zc flush in ((iset_head s' h, z), a).
Proof.
  intros iv ans s zc flush h. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p. change (inflateStateCheck (iset_head s h)) with (inflateStateCheck s). rewrite Hc. reflexivity.
  - rewrite (inflate_p_entry iv ans (iset_head s h) zc flush) by exact Hc. rewrite (inflate_p_entry iv ans s zc flush Hc).
    rewrite sent_head, wentry_head, inf_loop_head.
    destruct (inf_loop iv flush (wentry (sent s) (icall_of_zcall zc))) as [[|rc] w]; cbn [fst snd];
      [rewrite inf_leave_p_head; reflexivity| reflexivity].
Qed.

(** the loop's exit, from the head-erased call entry *)
Lemma inf_loop_entry_head : forall iv flush s h c,
  inf_loop iv flush (wentry (sent (iset_head s h)) c)
  = (fst (inf_loop iv flush (wentry (sent s) c)), whd (snd (inf_loop iv flush (wentry (sent s) c))) h).
Proof. intros iv flush s h c. rewrite sent_head, wentry_head. apply inf_loop_head. Qed.
