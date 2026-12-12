(*                           (round B of the 1.4 top, the DICT total_in ripple,           s3): rt14 REPLACE; zlib 1.4's
   DICT arm writes total_in before it returns Z_NEED_DICT (InflateTin.tinR, InflatePad.inf_loop_pad_ex).  Edits marked [14]. *)
(* pc-inflate            (INFLATE_HM_BRIDGE,          ; shape ruled by                     and       ): InflateHead.inflate_hm
   (any hooks, when it returns) against HarnessFacts.inflate_p with the hooks' window answer. Its state equals the plain
   one up to is_length, with is_length equal wherever InflateIeq.live_length holds (and a u32 otherwise); its return
   value is equal. One exception, the denied window grant: inf_leave_h (the binary's order) has stored totals / check /
   adler / data_type before updatewindow, inf_leave_p has not; both return Z_MEM_ERROR in mode MEM (lv_denied).
   - The only state difference in the loop comes from hname_like (NAME / COMMENT with a header buffer counts
     state->length); every other header arm differs in the header record only.
   - Final theorem inflate_hm_bridge takes InfcCall.postc's entry premises on the head-erased state; they give the plain
     exit's u32 out / left, where the two leaves' window tests agree (InflatePHead carries E9z's invariant past is_head).
   Proved by rewriting, never by one big conversion: a conversion through inflate_fast unfolds the static code tables,
   and one through a checksum update over literal bytes evaluates icrc32_upd. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms GzHeader InflateHead Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflateIeq InflatePHead InflateInv InflateInvApi InflateInvCall InflateInvC
  InflateInvW InflatePad InfcLoop InfcCall.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_InflateHmBridge () := KReplay.lz_vm "#%LyI47Corelib4Init9Datatypes3nat00C!sE;7nat_indI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel;InflateFast3ffx00!s|g<!s|&State=i!s3%_state00!um,7Numbers7BinNums1Z!tMi!uK2s!tB/!vj$5Logic2eq!t>u5fstep00C!s~r6dodistC!wds;iset_lengthK!vD;1K!zi@1C!s_78eq_ind_r!u&t7code_a!v'x_distcodeC56Stdlib6ZArith6BinInt1Z3add!tHt8!uI$val!tE<4land!yltf_hol!s}t5fdrop!vCt9!vC$bits!u#tzmask!zgzop!#88;4bool!#89=4negb!zH=eqbK!#6L>2!sD=8positive!sKI3!t6@1!tq=ltb!vug6ZIface6wrap32!t==sub!{3u_out!s|s9fset_!#7yj!~22bits!xDG1!vJupull!uHv!vGw5x_beg!}2=and!yct7x_whave!vAtx_saneK!x>tstep02!u}t!{d$!#8qu3BAD!#@;;6option!{]i!#4@%QMSG_invalid!zd$ance_too_far_back!wZz!}rt9copy_tai!}vt;!t$$while3!|_wnex!~{t4f!z]j!#8C4from!y's7fromptr!y,u7x_wsiz!#4`s5f_len!t|t!z%$!x$u8f!#M=%!x#|!#6bs8!v%$do3!#5DmI!#5D7code!#V5s7codeptr!#SQh?!t%&HmBridge<!#OM&!zCk!t/3;!#QZ%!yJ$!#SD?2I!#:NB0!#Sf76!#Sf$!#X%74True!#XE95False00K!s_=!#U#89!s_$_ind!sE87f_equal!|0s3ffs!#5,t4f_i!#4+s6f_from!#:&v!#M\s64!#M\;6shiftr!t@n5shl64!swn7arr_get!#;4uinp!#OUz!#Ybj!u{&3ar!wko8arr_bli!#_>t9is_window!t%t8is!#@-l!t$0:iset!#Nll!t&7!#F7j!t&7!v2k!}x-32!x,y!#``j!t$5!w#$!#]2<eb!tEt!#jn$!{S~!zOl!#@@3!yI$!yOm!t-;!{[k!t-;!v>{<!t-&!xIl!u75hav!u7~<!t-&!u7~!u7%!xP{9!t-%!#I$y<!#9@&!t/~_!u8~ge;!w@$!wF}<!yQ%!#3%|!t/+!#3&|!v@%!|q}!u7&!t/{9!u7%!yWz:!u5&!{g~!u6~ge=!#E>'!t0{9!#3$~!#3$$bits!t/|!{f&!#8Q{=!{g'!#A7lHarnessFacts7uw_cor!#H_ztotal!yMyhave_tot!yM|!zV$!t/~!u8~!#5,'!t+z!#5,&!v<~!u6~!#5,/!wF|!yU~!yU%bits!t/k!}q6check!}q~chk!}q~z!t/~!}q'!t/z!}q&!t+z!}q'!v<~!u6~!}q0!wF|!yU~!yU%!}q$chk!#me73and!#qZh!#X93!#<}k!t$4!#34k!#ta0is_wrap!u%xflags!u%x!#_ew7is_la!$K7u7is_mod!#D1t9is!$L6>!{N$1!#{,s2iw!#wN3!$9:,pro!|lj4Prog3bl!#3,w2RG!#xb73n!#?8x5lv_so!$7OC2!#7ywlv_pre_fields!$>=;3fst!yDt5icall!$%Ix6!uN%!|ft3w_!#3euRESTORE!t#t!#=G,!|:j!#3k1c_outbuf!yO=snd!wKwc!s{t;ic_next_ou!{Qh!#sq%4ZRet!{J}f!$'~h!#W>/;inf_leave_p!t't:!t#%nee!y-xr!w/{!$RTi!v&08uw_freshK!#;y@1!vHt6ir!uHl!s~/<ic_avail!t+k!#}G&mu!#}Gj!zK6!$I]j!#B`2et!#Ccx3MEM!#8ztzret_of_ica!$W\h!x&&;Z_MEM_ERROR!$=R;sym!}p{re!#[Nx!yR,_U!t/w=!#gE%!#fG|!t0+!#\^{>!t0'!#E6%!t1v7lv!#9Dk!t&3:!t&&_eq!t,w2wl!#G{uregs!#Wju!#4~$!$=Kj!#F~0ir!t#y!u&%!#Uiyr!t#y>icset!#<4%!#Cdi!#86/!t-%next!t,w?!u5/!#?Iv>!u6-!t-w6ir_p!s~v7ir_lef!t#yn!$Arv!}M$!$keqArmsBUPDATE_CHECK_byte!|Th!#?U%9arr_slice!{B{tota!{B~!t/'!}Sv;ic!t'}5ir!u&{!#5c{<!v/+!x=w;!#5b%dler!zK{data_typ!{Tu4TYPE!#Zw<or!$JNt4LEN_!zWuCOPY_!#he<lis!#Z@y;!#nO%!$@r{!#nV%!t-~_m!$g>}9check!u4~_wrap!$:?~!u7~ge7ucb!wA|!#5M$!v9~!t/~ge8!|e~e8hold_!$u6i!#49/2iw!#`\h!#Q`6pr!}_$".
Local Open Scope Z_scope.

(** the state at length l *)
Definition wl (w : iw) (l : Z) : iw := mkW (iset_length (w_s w) l) (w_c w) (w_r w).

Definition rmap {A} (f : iw -> iw) (r : ares A) : ares A :=
  match r with
  | ARun a w => ARun a (f w)
  | ALeave w => ALeave (f w)
  | ARet rc w => ARet rc (f w)
  end.

(** a length-oblivious action: run at any length, it ends where it ends at the original length, with that length *)
Definition lob {A} (m : AM A) : Prop := forall w l, m (wl w l) = rmap (fun w' => wl w' l) (m w).

(** ** iterZ / iterK_nat are extensional in the step *)
Lemma iterK_nat_ext : forall {A B} n (f g : A -> A + B) a, (forall y, f y = g y) -> iterK_nat n f a = iterK_nat n g a.
Proof.
  intros A B n. induction n as [|n IH]; intros f g a E; [reflexivity|].
  cbn [iterK_nat]. rewrite E. destruct (g a); [apply IH; exact E| reflexivity].
Qed.

Lemma iterZ_ext : forall {A B} n (f g : A -> A + B) (d : A -> B) a, (forall y, f y = g y) -> iterZ n f d a = iterZ n g d a.
Proof. intros A B n f g d a E. rewrite !iterZ_nat. rewrite (iterK_nat_ext _ f g a E). reflexivity. Qed.

(** ** inflate_fast reads the state only through its code tables, window and bit buffer: never length *)
Lemma code_at_len : forall s l p i, code_at (iset_length s l) p i = code_at s p i.
Proof. intros s l [o| |] i; reflexivity. Qed.
Lemma lencode_len : forall s l, is_lencode (iset_length s l) = is_lencode s.
Proof. reflexivity. Qed.
Lemma distcode_len : forall s l, is_distcode (iset_length s l) = is_distcode s.
Proof. reflexivity. Qed.

Lemma dodist_len : forall k x s l here f, dodist k x (iset_length s l) here f = dodist k x s here f.
Proof.
  ltac2:(KReplay.run1z (kr_t_InflateHmBridge ()) [] "##RXp%1p%2p'2g0000S10g000OQ!s-$10S11g002FS12g003gS13Q13g004ES14g005[S15g0065S16g007MS17f5f4g008dS18f3f2O2S19f1f0O5Q!sD%f3!s5%O3i201fpB1120i214here!s4$1i221l!s1$2i231s!s1$3i241x!s1$4S1:i251kpB0125Q11Q12Q!tn$Q!ti$:AS1;Q16Q17g00:[!tD-2!sZ$0!s+$1!s+$!s8%3!s+$4Q10Q1:!sx5;:S1<!uv%;XS1=f3g00=1S1>Q19O1S1?g00>NS1@g00>kS1Af1O1g00@ES1Bg00@cS1Cg00B:S1Df0g00CPS1Ef1O1O2S1F!sS$DkS1Gg00FAS1H!sA$1O!va$IO!tY%5Q!w1$GZS1J!s1%H:S1Kg00HXS1LQ1BQ1Hf2!ss$I5S1Mg00ISS1NQ!s%'g00J8S1O!t&$1O1S1PO1S1QO2g00J]S1RO2O1S1SQ!t0'K;S1Tg00KXS1Ug00LjS1Vg00MGS1WQ1Dg00N]S1X!sW$4Q!sR$P7S1YQ1XQ1Df1Q1Ef2!u]%ZQ1A!s2'[O1!t~,Q!ty$QNS1\Q!s%&!tq-]O2S1^O2!t1+Q1Yg00R3S1_f5Q1[O2S1`O1Q!sK%!s:$`O2Q1`n010!s#$20000Q1[!s7-100S1aQ1UQ!w|$SIS1bQ1a!te&UQ1C!s4$O1Q1GQ1^!wR%O1O2!t5$S1cO1S1dg00T`S1ef5!sG$1S1fQ1bQ!sD%g!u&&6g00V6S1h!v=%VTS1if5O1!t5$VQ1gQ1f!sc%jO2Q1KQ1Lg00WlS1k!sM%!w\$!wj$YCS1lg00Z[S1mQ1cQ1jO2S1ng00\3S1og00]HS1p!zk%]!sC$qO3g00_WS1rg00`oS1sf5g00bIS1tf5!vu'Lg00ceS1u!tB+!xB/e=S1vg00fRS1wQ!t?$glS1xQ!x|$iFS1y!s^%vQ1nO1S1z!u&%S1{O1S1|g00j^S1}Q!s6%~O2Q1wg00l4S20!t]$mLS21Q1{!v4'~Q1|!sj%O2S22g00neS23!sB$WQ2!yM$b!s-$!w^'{!xM01!yF-!uJ&z!y[0vQ1mQ!uC$Q!u>$Q1@Q!u<'!sW$O2Q!u=+24!tf'vQ24!sI-!sD%5O1S26Q1}Q!s1%7!t80!tM&}Q1wQ20f5Q21Q25!sw&27Q26!u_'!tX$R!sz%8!tP%!sY,1mQ28!tG+S29!ta'}Q29!wB%29!tb'O2S2:Q!vN,:!vN&:!vN+28!vN225!v_<v!vG1!vn,!tX%;O1S2<!tW$!s1$=!u/12;!ub'=Q2<!tn,>!tn->!tn&>!tn,;!t]1!s4?!}S%!u53rQ!{Q%10?S2?f5!u;$c!tC'dQ1g!tZ'!sd5S2@!}s%Q!#6X-Q1M!#6K&P!#4N%2AO2!|=$S2BQ17f7f5Q18f4f3O2S2Cf0Q1ZO5Q1lQ1ZQ1oQ!}S&11XO2S2DO3S2E!#4W0!#4T0!tT'SQ!t`+!t7+f4Q1=f4Q1>f!zR$@!#6`%!u#$CQ1ZO!#4m$!u2$!w<'FO3!ta%!tF@1S2GO3i261zpB0126Q1<g013=S2HQ1>f3O1Q2H!#:3$!tq?Q2C!tr$f0Q!tHKQ!tH%71c!tH$7Q1<!#=e$f6f4f3Q1=f3!tQ'1IO3S2IQ1FO5S2!tU%!ta<f0!tHA0!tH$!#>b$Q!#?&%!sm%K!xt,1O1Q1Q!xb&O1S2K!sK'T!}F'WQ1DQ!#;Z,Q!#;U%FQ!#>X$O2S2L!wl&!sw&]O2S2M!#3</YQ1_f4Q2LO2S2NO1Q!sF%!s:$NO2Q2N!uA1Q2L!uD1S2O!#:~$!|g$OO!#:y,2O!#:y&2MO!#:y+2MO2S2PO1S2QQ1ef4!}C%S2R!si$!s?$S!#:t&Q1h!tv$i!z:%!~?%SQ2!v5&T!#:j&Q1k!sH%!#:e%!{q$mQ2PQ2TO2S2U!{|$qO3!}g&4Q1tf4!v#'LQ1u!se+!#4@22U!#4@&y!sJ%vQ2UO1S2V!#4H&WO1S2XQ1}Q!s1%Y!#4H'4Q21Q2W!u/'YQ2X!#4H+Z!#4H,Z!#4H%Z!#4H+W!#6#;!tz%2V!#9`7!t},@!u$+!sW$O2Q!u%,[!#9`,[!sI-!sD%\O1S2]!uG$!s1$!#AO0!vI&}!uZ0\!uZ'^Q2]O!#9`5_O1!v511mQ2_!tG+S2`!#9`,`!w-&`O!#9`,a!vN-a!vN&a!vN,_!~?3\!v_<!xF2!vn,!tX%bO1S2c!tW$!s1$d!x>2b!ub'dQ2c!tn,e!tn-e!tn&e!tn,b!t]1!s4?!#9`=4Q2?f4!t]$P!t>&2QQ2SO!#9[=f!|Z'!#3e-!#9I,gQ2J!|?$FQ1oQ!#8}$h!#7]@iO2!#6&%Q19Q!#5r%!#N;%2!s6'O6Q1?g014X!#Ng$O6Q1=Q19Q1?!#6R%jg0169!sZ$!s:%4O!#6Z02KQ!u5+2g!tA/j!t1$Q!twAQ2iO3e!sx'7g017YS2kf6O1!sm$!#PF'Q!s;'!#PK+e!#O-@i282IH!s2$8!#P4$f0O4!s0%o").
Qed.

Lemma dolen_len : forall k x s l here f, dolen k x (iset_length s l) here f = dolen k x s here f.
Proof.
  induction k as [|k IH]; intros x s l here f; [reflexivity|].
  cbn [dolen]. cbv zeta. rewrite ?code_at_len, ?lencode_len, ?distcode_len, ?dodist_len, ?IH. reflexivity.
Qed.

Lemma fast_trip_len : forall x s l f, fast_trip x (iset_length s l) f = fast_trip x s f.
Proof. intros x s l f. unfold fast_trip. cbv zeta. rewrite code_at_len, lencode_len, dolen_len. reflexivity. Qed.

Lemma lob_inflate_fast : forall w l, inflate_fast (wl w l) = wl (inflate_fast w) l.
Proof.
  intros [s c r] l. unfold inflate_fast, wl. cbn [w_s w_c w_r].
  erewrite iterZ_ext; [| intros y; rewrite fast_trip_len; reflexivity].
  destruct s. cbn [InflateState.iset_length InflateState.is_wsize InflateState.is_whave InflateState.is_wnext InflateState.is_window
                  InflateState.is_lenbits InflateState.is_distbits InflateState.is_sane InflateState.is_hold InflateState.is_bits].
  destruct (iterZ _ _ _ _) as [f [[mode [msg|]]|]]; reflexivity.
Qed.

(** ** The step framework.
    [dead w]: the mode is none of live_length's modes (EXTRA counted live whatever the flags), so live_length is false
    and stays false under a flags write; the two sides may disagree on length there.
    [lobP m]: from a dead state, m commutes with any length and stays dead (whatever it returns).
    [lokP m]: from a dead state, m either commutes with the length and ends dead, or its result does not depend on
    the starting length (it wrote length before anything read it). [lokP] is the per-step fact the loop needs. *)
Definition live_mode (m : Z) : bool :=
  (m =? COPY_) || (m =? COPY) || (m =? LIT) || (m =? LENEXT) || (m =? DIST) || (m =? DISTEXT) || (m =? MATCH) || (m =? EXTRA).
(* F1 (SEQ_HLEN,                    ): at head 0, NAME / COMMENT are not dead: the hooked scan stores nothing there, so
   the two sides keep one length, which SEQ now ties (InflateIeq.hlen_live) *)
Definition deads (s : inflate_state) : Prop :=
  live_mode (is_mode s) = false /\ (is_head s = 0 -> InflateIeq.hlen_live (is_mode s) = false).
Definition dead (w : iw) : Prop := deads (w_s w).

Lemma dead_live : forall s, live_mode (is_mode s) = false -> InflateIeq.live_length s = false.
Proof.
  intros s H. unfold live_mode in H. unfold InflateIeq.live_length. cbv zeta.
  destruct (is_mode s =? COPY_), (is_mode s =? COPY), (is_mode s =? LIT), (is_mode s =? LENEXT), (is_mode s =? DIST),
    (is_mode s =? DISTEXT), (is_mode s =? MATCH), (is_mode s =? EXTRA); try discriminate H; reflexivity.
Qed.
Definition rstate {A} (r : ares A) : iw := match r with ARun _ w | ALeave w | ARet _ w => w end.

Definition lobP {A} (m : AM A) : Prop :=
  forall w l, dead w -> m (wl w l) = rmap (fun w' => wl w' l) (m w) /\ dead (rstate (m w)).
Definition lokP {A} (m : AM A) : Prop :=
  forall w l, dead w -> (m (wl w l) = rmap (fun w' => wl w' l) (m w) /\ dead (rstate (m w))) \/ m (wl w l) = m w.

Lemma wl_wl : forall w l l', wl (wl w l) l' = wl w l'.
Proof. intros [s c r] l l'. destruct s. reflexivity. Qed.
Lemma dead_wl : forall w l, dead (wl w l) <-> dead w.
Proof. intros [s c r] l. destruct s. unfold dead, deads. reflexivity. Qed.

Lemma lobP_lokP : forall {A} (m : AM A), lobP m -> lokP m.
Proof. intros A m H w l D. left. exact (H w l D). Qed.

Lemma lobP_ret : forall {A} (a : A), lobP (aret a).
Proof. intros A a w l D. split; [reflexivity| exact D]. Qed.
Lemma lobP_leave : forall {A}, lobP (@aleave A).
Proof. intros A w l D. split; [reflexivity| exact D]. Qed.
Lemma lobP_return : forall {A} rc, lobP (@areturn A rc).
Proof. intros A rc w l D. split; [reflexivity| exact D]. Qed.

Lemma lobP_bind : forall {A B} (m : AM A) (k : A -> AM B), lobP m -> (forall a, lobP (k a)) -> lobP (abind m k).
Proof.
  intros A B m k Hm Hk w l D. unfold abind. destruct (Hm w l D) as [E Dm]. rewrite E.
  destruct (m w) as [a w'|w'|rc w']; cbn [rmap rstate] in *; [apply Hk; exact Dm| split; [reflexivity| exact Dm]..].
Qed.

Lemma lokP_bind : forall {A B} (m : AM A) (k : A -> AM B), lobP m -> (forall a, lokP (k a)) -> lokP (abind m k).
Proof.
  intros A B m k Hm Hk w l D. unfold abind. destruct (Hm w l D) as [E Dm]. rewrite E.
  destruct (m w) as [a w'|w'|rc w']; cbn [rmap rstate] in *; [apply Hk; exact Dm| left; split; [reflexivity| exact Dm]..].
Qed.

(** a length write: whatever the starting length, the same result *)
Definition lwr {A} (m : AM A) : Prop := forall w l, m (wl w l) = m w.
Lemma lokP_bind_lwr : forall {A B} (m : AM A) (k : A -> AM B), lwr m -> lokP (abind m k).
Proof. intros A B m k Hm w l D. right. unfold abind. rewrite Hm. reflexivity. Qed.
Lemma lokP_lwr : forall {A} (m : AM A), lwr m -> lokP m.
Proof. intros A m Hm w l D. right. apply Hm. Qed.

Lemma lobP_if : forall {A} (b : bool) (m1 m2 : AM A), lobP m1 -> lobP m2 -> lobP (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma lokP_if : forall {A} (b : bool) (m1 m2 : AM A), lokP m1 -> lokP m2 -> lokP (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.

(** reading the whole state: the continuation must not read length (checked by conversion, per arm) *)
Lemma lobP_gs_id : forall {B} (k : inflate_state -> AM B),
  (forall s l, k (iset_length s l) = k s) -> (forall s, lobP (k s)) -> lobP (abind (gs (fun s => s)) k).
Proof.
  intros B k Hk Hs [s c r] l D. unfold abind, gs. cbn [w_s wl]. rewrite Hk. exact (Hs s (mkW s c r) l D).
Qed.
Lemma lokP_gs_id : forall {B} (k : inflate_state -> AM B),
  (forall s l, k (iset_length s l) = k s) -> (forall s, lokP (k s)) -> lokP (abind (gs (fun s => s)) k).
Proof.
  intros B k Hk Hs [s c r] l D. unfold abind, gs. cbn [w_s wl]. rewrite Hk. exact (Hs s (mkW s c r) l D).
Qed.

(** register / icall actions, and state reads that miss length *)
Lemma lobP_gr : forall {A} (f : iregs -> A), lobP (gr f).
Proof. intros A f w l D. split; [reflexivity| exact D]. Qed.
Lemma lobP_ur : forall f, lobP (ur f).
Proof. intros f [s c r] l D. split; [reflexivity| exact D]. Qed.
Lemma lobP_uc : forall f, lobP (uc f).
Proof. intros f [s c r] l D. split; [reflexivity| exact D]. Qed.
Lemma lobP_gs : forall {A} (f : inflate_state -> A), (forall s l, f (iset_length s l) = f s) -> lobP (gs f).
Proof. intros A f Hf [s c r] l D. unfold gs. cbn [w_s wl rmap rstate]. rewrite Hf. split; [reflexivity| exact D]. Qed.
(** a state update that commutes with length and keeps the state dead *)
Lemma lobP_us : forall f, (forall s l, f (iset_length s l) = iset_length (f s) l) ->
  (forall s, deads s -> deads (f s)) -> lobP (us f).
Proof. intros f Hf Hd [s c r] l D. unfold us, wset_s. cbn [w_s w_c w_r wl rmap rstate]. rewrite Hf. split; [reflexivity| apply Hd; exact D]. Qed.
(** a length write *)
Lemma lwr_us : forall f, (forall s l, f (iset_length s l) = f s) -> lwr (us f).
Proof. intros f Hf [s c r] l. unfold us, wset_s. cbn [w_s w_c w_r wl]. rewrite Hf. reflexivity. Qed.

Lemma lobP_PULLBYTE : lobP PULLBYTE.
Proof. intros [s c r] l D. unfold PULLBYTE. cbn [w_r w_c wl]. destruct (ir_have r =? 0); split; try reflexivity; exact D. Qed.
Lemma lobP_NEEDBITS_k : forall k n, lobP (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply lobP_ret|].
  apply lobP_bind; [apply lobP_gr| intros b; apply lobP_if; [apply lobP_bind; [apply lobP_PULLBYTE| intros _; apply IH]| apply lobP_ret]].
Qed.

Lemma lobP_amodify : forall f, (forall w l, f (wl w l) = wl (f w) l) -> (forall w, dead w -> dead (f w)) -> lobP (amodify f).
Proof. intros f Hf Hd w l D. unfold amodify. cbn [rmap rstate]. rewrite Hf. split; [reflexivity| apply Hd; exact D]. Qed.
Lemma lob_RESTORE : forall w l, RESTORE (wl w l) = wl (RESTORE w) l.
Proof. intros [s c r] l. reflexivity. Qed.
Lemma lob_LOAD : forall w l, LOAD (wl w l) = wl (LOAD w) l.
Proof. intros [s c r] l. reflexivity. Qed.
Lemma dead_RESTORE : forall w, dead w -> dead (RESTORE w).
Proof. intros [s c r] D. exact D. Qed.
Lemma dead_LOAD : forall w, dead w -> dead (LOAD w).
Proof. intros [s c r] D. exact D. Qed.

Lemma lobP_crc_input : forall n, lobP (crc_input n).
Proof. intros n [s c r] l D. split; [reflexivity| exact D]. Qed.

(** a raw action reading only the registers / icall *)
Lemma lobP_raw : forall {A} (f : icall -> iregs -> A), lobP (fun w => ARun (f (w_c w) (w_r w)) w).
Proof. intros A f [s c r] l D. split; [reflexivity| exact D]. Qed.

Lemma lobP_DECODE_k : forall k p idx need, lobP (DECODE_k k p idx need).
Proof.
  induction k as [|k IH]; intros p idx need; cbn [DECODE_k].
  - apply lobP_bind; [apply lobP_gr| intros h; apply lobP_gs; intros s l; apply code_at_len].
  - apply lobP_bind; [apply lobP_gr| intros h]. apply lobP_bind; [apply lobP_gr| intros b].
    apply lobP_bind; [apply lobP_gs; intros s l; apply code_at_len| intros here].
    apply lobP_if; [apply lobP_ret| apply lobP_bind; [apply lobP_PULLBYTE| intros _; apply IH]].
Qed.

(** ** inflate_fast stops only in TYPE or BAD (or where it started), so a dead state stays dead *)
Lemma iterK_nat_inv : forall {A B} (P : B -> Prop) n (f : A -> A + B) a b,
  (forall a b, f a = inr b -> P b) -> iterK_nat n f a = inr b -> P b.
Proof.
  intros A B P n. induction n as [|n IH]; intros f a b Hf E; cbn [iterK_nat] in E; [discriminate|].
  destruct (f a) eqn:Ef; [eapply IH; eassumption| injection E as <-; exact (Hf _ _ Ef)].
Qed.
Lemma iterZ_inv : forall {A B} (P : B -> Prop) n (f : A -> A + B) d a,
  (forall a, P (d a)) -> (forall a b, f a = inr b -> P b) -> P (iterZ n f d a).
Proof.
  intros A B P n f d a Hd Hf. rewrite iterZ_nat. destruct (iterK_nat _ f a) eqn:E; [apply Hd| eapply iterK_nat_inv; eassumption].
Qed.

Lemma dodist_brk : forall k x s here f f' m msg, dodist k x s here f = FBreak f' m msg -> m = BAD.
Proof.
  ltac2:(KReplay.run1z (kr_t_InflateHmBridge ()) [] "#'38p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10g000OQ!s-$10S11g002FS12g003gS13g004ES14Q14Q13g0188S15Q13O1g005[S16g0065S17g007MS18f7f6f5f4f3O5g00YCS19f2f1f0O3S1:O3Q16Q13f2g00\3S1;O3pB1000i203msgpB1120i211m!s1$1i222f'!s2$2i231f!s1$3i244here!s4$4i251s!s1$5i261x!s1$6S1<i271kpB0127Q11Q12Q13Q!uG'Q!uB&!ta$7Q18g00:[!u6,Q1:O!ul$ZS1=Q!uZ$_WS1>f4O1!sW$7p-0f0g0196g019RS1?i284moden0112300021012330123128!uR$91e!ta$9S1@g019oS1AQ19f3f2f1O3f0O6Q1?g01:KS1B!vO&3Q1;!sB$2i2:1HpB212:i2;1E!sr$;!s+$0!s+$1!s+$2!s+$3!s+$4!s+$5!s+$6Q10Q1<!v,H17Yf8O1!v140H:S1Cg00HXS1Dg00@ES1Eg00FAS1Ff5!y6$I5S1Gg00ISS1HQ!s%'g00J8S1IO1O1O1S1JO1S1KO1O2g00J]S1LO2!se$GZS1MQ1M!t]'MQ17f0!s-%g00K;S1Ng00KXS1Og00LjS1Pg00MGS1Qg00B:S1Rg00N]S1S!s\$4Q!sW$P7S1TQ1SQ1Rf6g00CPS1Uf7O1O2S1Vg00>kS1W!s7'XO1Q1EQ1Ff7O1Q!uF$QNS1YQ!s%&!u>+ZO1S1[O2S1\O2!t>+Q1Tg00R3S1]f9Q1XO2S1^O1Q!sK%!s:$^O2Q1^n010!s#$20000Q1X!s7-100S1_Q!u]$>NS1`g00SIS1aQ1_!tm&Og00@cS1b!s9$!v^$DkS1cQ1\O1O2O2O1O2!tD$S1dO1S1eg00T`S1ff9!sG$1S1gQ1aQ!sD%hO2S1i!w2+V6S1j!v\%VTS1kf9O1Q1OQ1PQ1hQ1g!sf%lO2Q1CQ!x~$WlS1m!sM%L!tK'9g00Z[S1nQ1dQ1lO2S1oQ1;g00]HS1pQ13g00]jO2S1qO3Q1>g00`oS1rf9g00bIS1sf9!vx'Dg00ceS1t!t3+!xR/e=S1ug00fRS1vQ1og00glS1wQ!y9$iFS1x!s^%uQ1oO1S1y!ts%S1zO1S1{g00j^S1|Q!s6%}O2Q1vg00l4S1~!t]$mLS20Q1z!u}'}Q1{!sj%O2S21g00neS22!sB$QQ21O1Q1a!s-$!v,'z!xP01!yI-!uJ&y!y^0uQ1nQ!uC$Q!u>$Q1`Q!u<'!sW$O2Q!u=+23!tf'uQ23!sI-!sD%4O1S25Q1|Q!s1%6!t80!tM&|!t<$~f9Q20Q24!sw&26Q25!u_'!tX$L!sz%!|>$!sY/1nQ27!tG+S28!ta'|Q28!wB%28!tb'O2S29Q!vN,9!vN&!u'+Q27!vN224!v_<u!vG1!vn,!tX%:O1S2;!tW$!s1$<!u/12:!ub'<Q2;!tn,=!tn-=!tn&=!tn,:!t]1!s4?!}G%!u53>Q!{Q%10?S2>f9!tb$d!tC'eQ1h!tZ'!sd7MQ17Q1D!#4[/!#6s&K!#4S%2?O2!|:$S2@Q18f;f9f8g00;XS2A!s0$=1S2Bf!we$`Q!#5\$!sx$bQ1VO1Q1c!t'&!tV&3Q1VO5Q19Q1VQ1;Q!}|&11XO2S2CO3!#5,0!u&39!#9M%3!#>U'5Q!#>P%12;f0!#8I-!xG$!yW%QQ1RQ!#7{,Q!#7v'5Q1Uf6!xT%DQ1W!s2'E!u=&Ff6O1Q1[O2S2F!#7M0Q1]f8Q2EO2S2GO1Q!sF%!s:$GO2Q2G!#7H12E!#7H12H!tn$`!y-$H!t?&OQ1b!s4$!v[%2FO!#74+2FO2S2IO1S2JQ1ff!{s&S2K!si$!s?$!#5-&7Q1j!tv$k!wc%!z^%LQ2K!sY%M!#6z&Q1m!sH%!#6u+!}@$IQ2MO2S2N!wm$!#6^$Q1rf8Q1sf8!#6T'Q1t!se+!|_32N!|_'xf!}w'NO1S2O!|g'PO1S2Q!|g$!s1$R!|g+8!|g$P!u/'RQ2Q!|g,S!|g-S!|g&S!|g,P!#6#=8O1Q2O!#6#7!t},`!u$+!sW$O2Q!u%,T!#6#,T!sI-!sD%UO1S2V!uG$!s1$W!#6#1!s{$|!uZ0U!uZ'WQ2VO!#6#5XO1!v511nQ2X!tG+S2Y!#6#,Y!w-&YO!#6#,Z!vN-Z!vN&Z!vN,X!#6#2U!#6#@!vG,!vn,!tX%[O1S2\!tW$!s1$]!x>2[!ub']Q2\!tn,^!tn-^!tn&^!tn,[!#6#g8Q2>f8!u6$I!t>&2JQ2!{]&!s_99f4f3f2O3S2_O3Q!#@p%!#E87!|~,;!|~+1a!#4#;8Q1U!#;/&`Q1W!s2'a!#4#'9!#4#'bO2S2c!#4&2;Q2aO2S2dO1Q2b!#4&$;Q2dO2Q2d!#4&2a!#4&2e!#4&,e!#4&/e!#4&'bO!#4&,!tS$fO1S2g!#6U+!s7%hQ1ff;!z/+1S2i!#3d-;!#3d,S2j!#3g&fQ2iO2S2k!#3g1;Q1sf;!#3g/;!#3g:k!#3g+;!{_&kO1S2l!t<'mO1S2n!zO$!s1$o!zO+;!zO$m!zO'oQ2n!zO,p!zO-p!zO&p!zO,m!#3g=;O1Q2l!#3g8k!#3g/!u$$!sW$O2Q!u%,q!#3g,q!sI-!sD%rO1S2s!uG$!s1$t!#3g1;!#3g-!uZ%r!uZ'tQ2sO!#3g5uO1!v511nQ2u!tG+S2v!#3g,v!w-&vO!#3g,w!vN-w!vN&w!vN,u!#3g2r!#3gA!vG+!vn,!tX%xO1S2y!tW$!s1$z!x>2x!ub'zQ2y!tn,{!tn-{!tn&{!tn,x!#3gg;Q2>f;!u6$f!#3g&hQ2gO!#3g?7f6f5O3S2|!#@b'7Q1;O3S2}!#@e8!#3n&:!#3nF7Q1U!#8v&~Q1W!s2&30!#3n'8!#3n&31O!#@o3:Q30O2S32O1Q!sF%!s:$2O2Q32!#3k13!#C500S33!#3k+33!#3k-33!#3k&3!#DH&1O2!t0$S34O1S35!#3k+!s7%6Q1ff:!z3+1S37!#3k-:O!#@Q334Q37O2S38!#3h1:Q1sf:!#3h/:!#3h938!#3h+!sJ$uQ38O1S39!zP&3:O1S3;Q1|Q!s1%!#J:+:Q20Q3!#J:&3<Q3!#J:+3!#J:,3!#J:%3!#J:+3:!#3h=:O1Q39!#3h7!t},`!u$+!sW$O2Q!u%,>!#3h+3>!sI-!sD%?O1S3@!uG$!s1$A!#3h1:!#3h-!uZ%?!uZ'AQ3@O!#3h43BO1!v511nQ3B!tG+S3C!#3h+3C!w-&C!x[+2S3D!vN-D!vN&D!vN,B!vN23?!#3h@!vG,!vn,!tX%EO1S3F!tW$!s1$G!x>2E!ub'GQ3F!tn,H!tn-H!tn&H!tn,E!#3hb9!#_9$O3S3IO3Q2j!uH$!#?p3!{_$!~j;:Q1U!#7y%3JQ1W!s2'K!~j+;!~j+LO2S3M!~m3=Q3KO2S3NO1Q!sI%O!s=&NO2Q3N!~p1S3PQ3K!~s3Q!~s-Q!~s0Q!~s+LO1S3R!~v,!t9$S!#5D+3SO1!#3#,!s4$ff!|N+!uM%T!~U2=Q1sf=!~U0=!~U&S3U!y84T!~X,=!zP&TO1S3!#Hr%S3WO1S3X!y@$!s1$Y!y@+=!y@$W!y@'YQ3X!y@,!#H[,3!#H[%3!#H[+3W!~X>=O1Q3V!~X9T!~X0!u$$!sW$O2Q!u%,[!~X-[!sI-!sD%\O1S3]!uG$!s1$^!~X2=!~X/!uZ%\!uZ'^Q3]!~X7_O1!v511nQ3_!tG+S3`!~X-`!w-&`O!~X-a!vN-a!vN&a!vN,_!~X3\!~XB!vG+!vn,!tX%bO1S3c!tW$!s1$d!x>2b!ub'dQ3c!tn,e!tn-e!tn&e!tn,b!~Xe9f8f7O3S3f!#>a'9!#>a$3g!#>a2!~_@9Q1U!#6p&hQ1W!s2'i!~_+:!~_+jO!#>K3<Q3iO2S3kO1Q!sF%!s:$kO2Q3k!~Y3lQ3i!~Y3m!~Y-m!~Y0m!~Y+jO1S3n!~Y,jO2S3o!~Y-o!~Y0!s4$ff<O!~Y0p!~Y,!v[$f6O3S3qO3Q!#5&%M!vN;!#O5%!ul-?!v[&<Q1U!|_&1W!z|'rO2S3s!v]+=!v]+tO2S3u!sf%3sO2S3vQ3s!vC3wQ3r!vC3x!vC-x!vC0x!vC+tO1S3y!vC,!t<$z!vC-z!vC0!s4$ff?!vC/!v@/;f:f9O3S3{!yw+;!yw&|!ywK]f>!vG&;Q1U!wW%S3}Q1W!s2'~O2S4!#EN+<!vJ'4!t\$]f>Q40O2S42Q40!vG24!#Dx,4!#Dx/4!#Dx'41O1S44!v3+41O2S4!#Dv'aQ45!v3/!s4%ff>!v3;:f9f8O3S46O3Q3u!yME]fA!s'&!u}$>Q1U!w9%Q1W!s/%S47O2S48O2S49Q48!u\3:!u\-:!u\0:!u\'!vZ%?!vZ+;O1S4<!uk,;O2S4=!uk-=!uk0!s4$ffA!uk;=f<f;O3S4>!xx+=!xx%4?!xx?]f@!s'&!ur$=Q1U!vx%Q1W!s/%S4@O2S4AO2S4B!u^-B!u^0B!u^1>!u^+CO1S4D!u^,CO2S4E!u^-E!u^0!s4$ff@!u^;<f;f:O3S4FO3g01:jS4G!uK$!#zp&7!s4-f0Q1qf0!#}8<!#}3%4H!v3049!u]-9!u]09!u]$!w~4I!uF-I!uF0I!w~?4>!#~@$6!u5,q!x4%JQ!uM&3!uH'3f0Q1GQ1Y!#|N'!s2'!s++YQ1Z!#ln$!s$3f1!uzEK!y/3B!s'&!y/$?Q1U!w\%Q1W!s/%S4LO2S4MO2S4N!vP-N!vP0N!y/1@!y/+OO1S4P!vg,OO2S4Q!vg-Q!vg0!s4$ffB!y/;>f=f<O3S4Rf1!vr&3Q1;f=O3S4S!vm'4!vm'4f0g01;GS4Tg01<]S4U!up,E!s'&!up$BQ1UfC!up'!s/$S4VO2S4WO2S4X!up-X!up0X!up1C!up+YO1S4Z!up,YO2S4[O1!u^$[O1S4\!sg$!s9$T!s-&|!s-&a!sI&]!v:&!s/,\Q1ffE!v>,S4^g01>2S4_!sZ$g01?IS4`!s3$O9f2!y&-1!y&7!y#3C!s'&!v5$@Q1U!{=%Q1W!s/%S4aO2S4bO2S4c!v5-c!v50c!v51A!v5+dO1S4e!v5,dO2S4f!y#-f!y#0!s4$ffC!y#;?f>!xk%gf2!y#&4!~B-!to+!u3$!tn%g01@^S4hQ1`Q!s+$g01B0S4iQ1b!zx%!ui&g01BPS4jg01CaS4k!#ub$E4S4l!xV$4!|:%!#}2'T!sd0O1S4m!u^%S4nQ4jQ!sh$Q!sc&1`!sf&!~N$I!sX$!#<5&4m!s;$JO1S4o!un&2!#4B$!vX&S4p!v[&!y-'p!vS+!s{%!vR+S4q!si%f?!#9'%4!x^0D!s'&!x^$AQ1U!}4%Q1W!s/%S4rO2S4sO2S4t!vm,!#8g+!vh-Q!vc%!w1$!sn'!uo/D!vT%A!vT1!sU/O1S4u!uZ'v!sc4!vT%A!vT9uQ!vL2!z=+B!z=+wO1S4x!t/'yO2Q4w!vc,y!vc,!t2$ff!#Wk%S4z!vc&@!#<h&Q1;!s3%=!s3%!s+$!#82/A!#=;'1!#=;%{!$:z$!$7<$!sT2@O3g00:A!st%O2S4|i2<3_H!sU%<fAf0O6!s2$:S4}i2=2_H!s5$=f0O1!$8O$!s07!$8^$!#>U54A!}u-!|,+!}u$A!z+%!#=h2~!}^-~O!}^/!s4$!#=h:4FO3Q!#=X0!#<{28!tY-8!tY08O!#<{650!tY,50!tY/!s4%!#<{A!#<i-!#;Z14M!tY-M!tY0M!tY%!#:m15!#ff,51!tY0!s4$!#:m:!#:b%!#:U8Q4TQ!#:K'4W!ta-W!ta0W!ta%!#9^152O1!tO$2O1S53Q1b!s1$Q1T!s-&|!s-&a!sI&!$2,&!s/,3!#9^255Q4_!s]%4`!s-$!#9TS4b!u>-b!u>0b!#55/!#8g&56!vy-6!vy0!s4$!#8g:!#8\9!tM+!#8\,Q4n!#6V-57!#6V057Q!#6>>4s!sy,!#5h,vO1Q!#3l'58!#3l058Q!#3T/4}!}|Mi2>1b!w:$>01!#W%$f1!sI&>!~G<3~!w>,3~!w>/3~!w>%!#NV159!w>-9!w>0!s4$!#NV:46!~GC3r!tY-r!tY0r!tY$!#S>25:!tY-:!tY0!s4$!#S>:3{!#HD59!tm,!~V5@!th,4@!z[0@!#5d75;!th-;!th0!s4$!#5d<!#F:0;!tc,!~`=a!tk-a!tk0a!|H9<O!~`%<O1S5=!~`$!s9$T!s-&|!s-&a!sI&!#n4&!s/,=!|n2S5?!~`$<!~`&<!~`W7!u>-7!u>07!#868@!w'-@!w'0!#@u%!#86;!~`7!tM+W!#TS$!}e%iQ1b!#R'$!#Ui%!tW-S5A!tZ&!v6'A!tR+!sZ%!tQ2f=!#3,5L!tF,@!tF2!tV$!#N4%!#9T,S5B!#9W%!tF'B!tF,!sZ$!#9N1f>!#@$->!#@$??O3Q!#?s?>O3Q4|!#?_%?!#?_+!#4XL!#4SH>Q1rf<Q1sf<!#lh/!zY$!#x?6p!#le+!sJ$uQ3pO1S5C!u{%S5DO1S5E!{F$!s1$FO!#gM&<Q20Q5D!vm'FQ5E!v\&2S5G!#gM+5G!{~&G!yl+5D!#le=<O1Q5CO!#le7p!#le/!u$$!sW$O2Q!u%,H!xG'uQ5H!sI-!sD%IO1S5J!uG$!s1$K!t80!vI&|!uZ0!#WO&5KQ5J!uZ'!#le,5!s,$!sY/1nQ5L!tG+S5M!ta'|Q5M!w-%5M!z++2S5N!vN-N!vN&N!vN,L!vN25I!#leA!vG+!vn,!tX%OO1S5!tW%!s1$Q!x>2O!ub'QQ5P!tn,R!tn-R!tn&R!tn,O!#leRQ!#hm$U!#bF0!z}$?Q1sf?!#hn5!$K=$!#N%'!#ee,3rO1Q3tO2Q!#h265S!#34&aQ5SO!#5{,5S!#;j8!$@D'aQ5TO!#5{-!s4$!#;j1S5U!|T,?!xL&UO1S5!#p{&5WO1S5X!w<$!s1$YO2S5Z!w?&?!w?$!#v>&5YQ5!#v>+5[!w?-!#Wq%5[!w?,!#v>>?O1Q5VO2S5\!|Z6!u',`!u-+t!#f@%!u/,]!|Z-]!sI-!sD%^O1S5_!uM$!s1$`!|Z2?!|Z/!u]%^!u]'`Q5_!|Z7aO!|Z,?!|Z'a!tG+S5b!|Z-b!w4&bO!|Z-c!vQ-c!vQ&c!vQ,a!|Z3^!|ZA!vG,!vq,!tX%dO1S5e!tW$!s1$f!u/15d!ub'fQ5e!tn,g!tn-g!tn&g!tn,d!|ZU{O3Q!#nz4!|\$>Q1sf>!|TI~O1Q41O2Q43Q3~!|T3h!|T-h!|T0h!#Fs8i!|T-i!|T0!s4$!#Fs1S5j!|T,>!xF&jO1S5k!sG'lO1S5m!w6$!s1$n!w6+>!w6$l!w6'nQ5m!w6,o!w6-o!w6&o!w6,l!vr846O3Q5Z!#4N5AQ1sfA!#4N+!tO$A!zh$!vw:47O1!#B]%p!s?18!s?&Q!#p/5Q47!wI3q!wI-q!wI0q!#Ct8r!wI-r!wI0!s4$!#BI1S5s!wI,A!wI&sO1S5t!sG'u!}3-u!sH&uO!}3-v!w3-v!w3&!$A3'Q5u!w39>O3Q!#q%4!w5$@Q1sf@!w,&@!w,@@O1Q4!#>x0T!#Z$$!s<$4BQ4A!w&3@!w&3w!w&-w!w&0w!#K}8x!w&-x!w&0!s4$!#K}1S5y!w&,@!v`&yO1S5!#Qz%S5{!w&-{!sH&{!w&/|!w&-|!w&&|!sG,!vq%FO3Q!z,&!z~1CQ1sfC!vo&C!vo8!#~U14bO1!#Lu%}Q4cQ4b!vd1S5~Q4!$MJ260!vg,60!vg/60!#My76!#[>,6!#[>/!s4%!#WC1S62!vg,!$;K%6!sD-!#d?'|Q63!sE&3!vd-64!vd,64!vd%64!vd3g!#bR'?!#bR$65!zd8BQ1sfB!vs&B!zd@MO1!#KN$4NQ4M!vh266!vT-6!vT06!#^l767!vT-7!vT0!s4$!#LD1S6!$C%,B!v5&!$Z0+69!vT-!$l0%69!vT/:!vT-:!vT&:!vT3RO3Q5}!z:6EQ1sfE!vE&E!z:;4XQ4W!v73;!v7-;!v70;!#`B76<!v7-<!v70!s4$!#_t/O2S6=!v7,E!up&!$8<+6>!v7-!#:<%6>!v7/?!v7-?!v7&?!v7219fAf@f?O3S6!#io'fA!yp&A!yp8DQ1sfD!vQ&D!vQ3!#mY+aQ4t!v5/4t!v5%x!v5,wO2S6B!v5-B!v50!s4$!#ki'!uo'C!v5,D!un&!}>+S6D!v5-!sE'D!v5/E!v5-E!v5&E!v55@f?f>O3S6F!#So%!yHC4[Q4^O2S6G!w}5!#Pw'S6H!tn-H!sE&H!tn/I!tn-I!tn&I!tn3@Q1AQ6@!$~x%Q1BQ6Af0O2S6J!#m&6!w~Gs!w~-s!w~0s!w~9K!w~-K!w~0K!w~8L!w~5L!sD,!#QG,6!#QG%6!#QG-6!#QG,6!#QG%6N!v62!wsL52Q55O2S6O!ws5O!tc,P!tc-P!sE&P!tc/Q!tc-Q!tc&Q!wsB!wi1!#Y=M!#7y@!#\q+aQ4L!x/0L!#7O8R!x/-R!x/0!s4$!#7O3S!#7O4!$k|'S6T!vJ-T!sE&T!vJ/U!vJ-U!vJ&U!vJ24R!x/2!#>Z:5<Q5?O2S6V!#<b4V!tc,W!tc-W!sE&W!tc/X!tc-X!tc&X!x/84g!||/5!||%Y!x9Z!#Dr%5{!un'!#ASB63!sP'gO3Q!#>2@69!vl/!#;=>6>!|G'@O3Q!#8>@6D!|sB6H!{WH!t&8M!t&CP!|[z6T!z8B6W!xt:!xjO!tfN!#R}3tf>O1Q5k!#b^7!#QY+`!#Q\'t!$=P%!#Q]'6Z!{l'uQ6Z!sI-!sD%[O1S6\!|1$!s1$]!#Y&1!s{$!#Y&&>Q20Q6!$Q>&6]Q6!$rf'!#Y&,6^O1!#Ri01nQ6^!tG+S6_!}O-_!}O&_!}O/`!}O-`!}O&!$Pf'Q6!#Xq26[!#Y&A!vG+!vn,!tX%aO1S6b!tW$!s1$c!u/16a!ub'cQ6b!tn,d!tn-d!tn&d!tn,a!#XtE!#U$$\!}U6!#U$2!xf5s!xf0A!xC%!$7-$!#Rz'6e!xf-e!sI-!sD%fO1S6g!uo$!s1$hO2S6i!xi0A!xi/A!v,$!$70&6hQ6g!xi7j!xi-A!xi'j!tJ+S6k!xi-k!xi&k!xi/l!vy-l!vy&l!vy,j!xi3f!xiB!vJ+!uG%!v>,mO1S6n!tW$!s1$oO2S6p!ue0!$sg&6oQ6!$sg+6q!tq-q!tq&q!tq,m!xlG!#VaE!xf5y!xf0@!xC%!$Bo$!#T^'6r!xf-r!sI-!sD%sO1S6t!ul$!s1$u!~N2@!xc/@!u|$s!u|'uQ6t!xc7v!xc-@!xc'v!tG+S6w!xc-w!xc&w!xc/x!vp-x!vp&x!vp,v!xc3s!vs9FO3Q6i!#<6<!|a5t!#>v$|!#?J/!%<$$!#S47aO!#Vy%6yQ!#Ve7!$Tv$!#O~$zO!#O~-z!#Ve8!#YU'aQ6{O!#Bf-!s4$!#Ve3|!xr0!u4$t!$Eq&uQ6|O1S6}!sS'~!xz-~!sQ-!sD$7!$5{'|Q70!w]%70!w],!xQ-71!s,%2!vF27!sy,S7!#X1,7!#X1%7!#X1-7!#X1,7!#X1%7!#X1'Q7!$^{270!xT9!#A:D!xN/B!xN/B!xNCLO!#X\%66Q4!#u=00S75!xK,75!xK/75!#H377!$4O,7!$4O/!s4%!#H3277!xK0!u1$t!$BO&uQ77O1S78!sS'!#Xk'uQ79!sQ-!sD%:!wT-!$uS%7!#Xh,!xK/!%$S$!v@17;!sv+S7<!sr-!#}-%7!$`C+2S7!$ug,7!$ug%7!$ug+7;!x79RO3Q72!}e6!#Nw&M!#iJ-E!x&-!s41!x88VO1!#Yp$7>!s?1W!s?+?!#Zy77@Q4V!xh3!$AB,7!$AB/7A!#[577!#W~,7!#W~/!s4%!#[527C!xh0E!x=%!sJ$S7D!w7$!}o-E!xh-!sQ/!sD%F!wt-F!wt&FO!xh8G!t4-!#WB,7!#WB%7!#WB-7!#WB,7!#WB%7!#WB'Q7G!xS8!#JzE!x?%D!xM0D!xMCrO1!$;|%!s</s!s<'4tQ4!$f/27JQ4!#|{27K!xG-K!xG0K!#XG77L!xG-L!xG0!s4$!#XG27M!xG0D!wt%!sJ$S7N!w'$!#X7'S7O!xG-O!sQ-!sD%!#W7,7!#W7%7!#W7,!xG/Q!t4-R!s]-R!s]&!$%c'O2S7!%B0,7!%B0%7!#U2'O!#NZ,!|Y&!}c1GQ1sfG!w~&G!x40G!x4;f!$ko3G!sB$RfDQ1U!zP%Q1W!zY'TO2S7U!wd&F!|+%[O2S7VO2S7W!sf%7UO2S7XQ7U!xf1Q7T!xc3Y!xc-Y!xc0Y!xc$1cQ7VO1S7!~4,!t9%[!xk-[!xk0!s4$ff!#`z'!u/%\!xk0G!x@%!sJ$S7]!wO$\!sS,^!xk-^!sQ-!sD%!#MJ,7!#MJ%7!#MJ,!xk/`!t4-a!s]-a!s]&!$w#'O2S7b!xk-b!xk&!$$N,!xk$19fCfBfAO3S7c!#gO'C!#gO$7d!~;8FQ1sfF!xw&F!y,0F!~;B1]fF!x}&CQ1U!{-%Q1W!{7'eO2S7f!x}+D!x}+gO2!sc%7fO2S7hQ7f!~b3i!xi-i!xi0i!xi+gO1S7j!xi,gO2S7k!xi-k!xi0!s4$ff!#6a+!ts$l!xi0F!x>%!sJ$S7m!wM$!#LD'S7n!xi-n!sQ-!sD%o!x2-o!x2&!#~p'!xi1p!t4-q!s]-q!s]&!#Km'O2S7r!xi-r!xi&rO!xi4BfAf@O3S7sO3Q7W!~a6IQ1sfI!xL&I!xZ0I!~a?]fI!s'&!x[$FQ1U!zv%Q1W!{b&2S7tO2S7uQ7t!x:3v!x:-v!x:0v!x:'!y8%G!y8+wO1S7!#7y+7wO2S7y!xI-y!xI0!s4$ff!#kH+!vw$z!xI0I!wv%!sJ$S7{!w,$z!sS,|!xI-|!sQ-!sD%}!wj-}!wj&}O!xI8~!t4,8!#I0,8!#I0%8!#I0,S81!xI,8!v%$a!s-$!xI3EfDfCO3S82!~4+E!~4%83!~48HQ1sfH!xJ&H!xX0H!xX7]fH!s'&!xP$EQ1U!z]%Q1W!{I&2S84O2S8!#H',8!#H'/85!x<1F!x<'86O1S87!x<+86O2S8!%ap'aQ88!x</!s4%ff!#@c+!vj$9!x<0!$B@%!sJ$S8:!vx$!%d:+8!$O;'uQ8;!sQ-!sD%!#GN,8!#GN%8!#GN,!x<-8=!t4-!#ws,8!#ws%8!#ws-8!#ws,8!#ws%8!#ws5DfCfBO3S8@!#cT1!}VR7u!|g-u!wQ/7u!wQ$!|P38A!w:-A!w:0!$dW%!|P18B!w:&!|=%8!#K}+8C!w#-!#R;%!|=,8!#x-,8!#sM%8D!w#9E!|=-!#G8,8!#G8%8!#G8,S8!$IV,8!$IV%8G!w#3@Q1AQ82!#lw,83f0O2S8H!#iY;!|>R84!{k-4!w@/84!w@$!{T4!$yl,8!$yl/!s4%!{T4J!w@&!{A&J!s@,K!w@-K!{A4L!va-L!va&L!w@9M!{A-N!s]-N!s]&!#w^,S8O!w@-O!w@&O!w@2!{6d!$#|,7!$#|/7t!{69P!vt-P!vt0P!{68Q!{61!#xS'S8R!vt-R!{64S!v=-S!v=&S!vt9T!{6-U!s]-U!s]&!#vK,S8V!vt-V!vt&V!vt2!{63!{+1!#nsM!#CpQ7!%\l,7!%\l/7!%\l$!#BY28W!wT-W!wT0!s4$!#BY28X!wT'm!v8$!#wx'S8Y!wT-YO!#BF18Z!vu-Z!vu&Z!wT9[!#BF+8\!s]-\!s]&\!wT/]!wT-]!wT&]!wT27s!{J2!#MmQ7T!vt-T!vt0T!vt%!#L:18^!vt-^!vt0!s4$!#L:28_!vt']!uX$!#KB'S8`!vt-`O!#L#18!#KH,8!#KH%8a!vt9b!sa+S8c!s]-c!s]&c!vt/!#q:,8!#q:%8d!vt2!{J%7c!#7Z,7d!#7Z$e!{TZ!#W[%7Q!t1&!#RwC7`!xQ'cO3Q!#MD@7p!x}/!#H:>7~!sP&82O3Q!#C4@8=O!#6G@8E!~rH!t&8M!t&CTO!#3vx8[!|IB8b!xt:!xjO!$#;T7:!tE&4RO3Q6y!x26!#cf&!#M,8!#b_68f!~=,8f!~=/8f!#b_78g!~=-g!~=0!s4$!#b_28h!~='D!|y$hO1S8i!sC'j!~@-jO!#bO0!{n'!#`wE!#4a1J!#4a,J!#4a/J!#_b78!#T2,8!#T2/!s4%!#_b28!#T2&!#_O$8lO1S8!$SP%S8!#Sz,8!#Sz%D!uJ3!~:$?!#^3=!x0:!#\t4S8o!x0-o!x00o!#7G8p!ud-p!ud0!s4$!#7G3q!#7G0qO1S8r!sC's!ud-sO!#7J0!|V'!#4ND!x03!$Y;,7!$Y;/7h!#=a8t!uJ-t!uJ0!s4$!#=a3u!#=a0uO1S8v!sC'w!uJ-wO!#=d0!~zB!u?3!%<p,7!%<p/7X!wc9!$S,,8!$S,/!s4%!wc4y!wc1yO1S8!#}I&8{!u?-{!wc9!#4r@!wrG!#3H,7!#3H/7f!wr9|!uY-|!uY0|!wr8}!wr1}O1S8~!sC&9!#WX'uQ90!wraU!u?-U!u?0U!wr89!u1+aQ91!u?/!s4%!wr392!wr092O1S93!sC'4!u?-4!wrW!#?RT!uw24!%%[,4!%%[/4r!#6679!%Rf,9!%Rf/!s4%!#66296!#66/96O1S97!sC'8!uw-!&/M%!#667!$Gp6!u?2V!u?-V!u?0V!#:s79!%,O,9!%,O/!s4%!#:s29:!#:s/9:O1S9!%q>%S9<!u?-!$vz%E!x88!$>oX!$CWT!#iz+!$4%$!$1e'!$0e$!$1Y'9=O1S9>Q1|Q!s1%?O!$0M/9!%UY&9?Q9>!uG'S9@!#GX+9@O1!vd$!$29'Q9=!#}<8FO3Q6!$_`>!#}</!$H4&!$,~+!$01$!$,j'9!#[r'|Q9!$el%9!$f6+2S9B!tu-B!tu&!#[h'Q9A!$+D[!to$!$Li&!$&J+!$+R$!$&6'9!%t=,9!$J4%9!%t=-9!%t=,9!%t=%9!{i3!#D'D!t\$!$Pd&!#B]'!zC%Q!#BY'9E!t\-!$Ps%9!ze-S9F!t\-F!t\&!#6Y2!#|tQvQ!#Aq'!~<%Q!#Am'9G!t^-G!t^&!#5W,S9!%uc,9!%uc%9H!t^3!#B7C!#RG,vQ!#@i'!#6k$Q!#@e'9I!t\-I!t\&!$X>,S9J!t\-J!t\&J!t\2!#A/F!#Wu,vQ!#?}'!#:d$Q!#?y'9K!t^-K!t^&K!t^/L!t^-L!t^&L!t^3!#UbEvQ8y!v32!~}+!$X\,9!$X\%9!$X\-9!$X\,9!$X\%9!$X\2!#?WU!vB1}!vB2!#>I'O!tm-O!tm&!#a%,S9P!tm-P!tm&P!vBX!#=a'!vB&!#=]+Q!tS-Q!tS&!$Yr,S9!%+Q,9!%+Q%9R!vBP!#>#U!}:0!#<u'!}:&!#<q+!#am,9!#am%9!#am,S9T!u3-T!u3&T!u32!$^,H!#<1'!#4G%!#<,+!#bc,9!#bc%9!#bc-9!#bc,9!#bc%9!#bc8!$T@l9C!t#&!#6~C9!#XB&!#5rE9G!vR/!#4f>9IO!#3ZK9K!{2B9MO!}B[9O!t&CQ!{&z9S!yvB9U!xjf!sD~!sD@!uh0:Q2>f:Q1vQ3!$Eq&36Q35!{H0!&1$$c!yI6=Q2>f=!|~$!#V</!&/_69!%TR,9!%TR/9!%TR$!&/W29!$bz,9!$bz%9!$bz23fO3Q!&#,4!tl$<Q2>f<!tl,3l!tP,3l!tP/3l!tP%!%}N19Y!tP-Y!tP&Y!tP3qO3Q3O!v<6?Q2>f?!v<6!%|959Z!v<-Z!v<0Z!tj%!%:q19!%9>,9!%9>%9[!tj3!%3N?2>f>!tl,42!tP,42!tP/42!#L9$!%2m19\!tP-\!tP&\!tP246!|Q2!v333!$/%,3!$/%/3v!uo9!#nJ,9!#nJ%9]!#7;7!%RA&?Q1BQ3|f0O2S9^!#4#;!v04!%%g,4!%%g/40!v09_!ti-_!ti&_!v0T!$t8,3!$t8/3s!v09!$ab,9!$ab%9`!v0B!u~1!#39M!|d4!$9F,3!$9F/3i!|d9!&5$,9!&5$%9aO!|d6!vD/!#3q23!$F5,3!$F5/3K!#3U8!$=},9!$=}%9b!vD9f!yN/gf0O2!#7~j!vi'!&hL06O1Q!&h:'Q18f:f8f7Q2Af7Q2B!&g{$`Q!&eu$!sY$bQ2DO!$2o$!sd$!u9&3Q2D!&h,$2DQ1;Q!&gx4Q2_O3Q2@!#4]0!&Au&8f=f;f:Q2Af:Q2B!&5e$!&Z=&!tG'`!tG+9!tG,S9cQ2`!tJ&`!tJ'S9!&Z$3|O3Q!&O@48f<f:f9Q2Af9Q2B!t=%!tG$8!tG,~!tG+8!uh/~O5Q3IO3!&%K$Q!tW$!'&4%0O8!w=19Q2~!tk'!#:v$!&%n@2C!&%nDQ9dQ2|!yH%!%Uz+2Cf5!%_343h!tL,q!%]|07!%]|>g01FLf<!%X`%<O1Q!&73&O2S9eO1!{<$!s-$b!s-&!#FX$T!sS11Q1|!sF&a!s-&u!s-%4_!s-&`!s-$!%]OJ3J!uG,f!%\@,3Jf9O!%[,&3}f!'-G'Q1;!s3%!%Yr82C!%`}$!%Yr;2C!se$!%Yr';f!%Yrs!sDA!s+$!'+fGi2?2I!%t0$?!s+$7f0O!sH%7o").
Qed.
Lemma dolen_brk : forall k x s here f f' m msg, dolen k x s here f = FBreak f' m msg -> m = TYPE \/ m = BAD.
Proof.
  induction k as [|k IH]; intros x s here f f' m msg E; cbn [dolen] in E; [discriminate|]. cbv zeta in E.
  repeat match type of E with context [if ?b then _ else _] => destruct b end;
    first [discriminate | (injection E as _ <- _; first [left; reflexivity| right; reflexivity])
          | (right; eapply dodist_brk; exact E) | (eapply IH; exact E)].
Qed.

Lemma fast_dead : forall w, dead w -> dead (inflate_fast w).
Proof.
  intros [s c r] D. unfold inflate_fast. cbn [w_s w_c w_r].
  destruct (iterZ _ _ _ _) as [f0 mm] eqn:EI.
  assert (INV : mm = None \/ exists mode msg, mm = Some (mode, msg) /\ (mode = TYPE \/ mode = BAD)).
  { change mm with (snd (f0, mm)). rewrite <- EI. apply iterZ_inv.
    - intros a. left. reflexivity.
    - intros a b E. destruct (fast_trip _ _ a) as [f'|f' mode msg] eqn:F.
      + destruct (_ && _); [discriminate| injection E as <-; left; reflexivity].
      + injection E as <-. right. exists mode, msg. split; [reflexivity|]. unfold fast_trip in F. eapply dolen_brk. exact F. }
  destruct INV as [->|(mode & msg & -> & [->| ->])]; [exact D| (destruct msg; (split; [reflexivity| intros _; reflexivity]))..].
Qed.

Lemma lobP_fast : lobP (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof.
  apply lobP_amodify.
  - intros w l. rewrite lob_RESTORE, lob_inflate_fast, lob_LOAD. reflexivity.
  - intros w D. apply dead_LOAD, fast_dead, dead_RESTORE, D.
Qed.

(** state updates commute with the length setter: rebuild both records (through a pair destructuring if any) *)
(** A checksum update over a literal byte list (CRC2 / CRC4) commutes by rewriting, never by conversion: the kernel
    then evaluates icrc32_upd on the symbolic bytes and does not come back (Qed of a with_strategy-opaque reflexivity
    hung). *)
Lemma is_check_len : forall s l, is_check (iset_length s l) = is_check s.
Proof. reflexivity. Qed.
Lemma check_len : forall s l v, iset_check (iset_length s l) v = iset_length (iset_check s v) l.
Proof. reflexivity. Qed.
Ltac us_comm := let s := fresh "s" in let l := fresh "l" in intros s l;
  first [(cbv beta; rewrite is_check_len, check_len; reflexivity)
        | reflexivity
        | (destruct s; cbn -[loopZ iterZ icrc32_upd iadler32_upd]; cbv beta zeta;
           repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end; reflexivity)].
Ltac us_dead1 H1 H2 := split; [first [exact H1 | reflexivity] | first [exact H2 | intros _; reflexivity]].
Ltac us_dead := let s := fresh "s" in let H := fresh "H" in intros s H;
  first [ exact H
        | (let H1 := fresh "H1" in let H2 := fresh "H2" in destruct H as [H1 H2]; first [us_dead1 H1 H2 | (cbv beta zeta;
            repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end;
            repeat match goal with |- context [if ?b then _ else _] => destruct b end; us_dead1 H1 H2)]) ].

Ltac lob_t := first [assumption | lob_t0]
with lob_t0 :=
  lazymatch goal with
  | |- lobP (abind (gs (fun s => s)) _) => apply lobP_gs_id; [intros ? ?; reflexivity| intros ?; lob_t]
  | |- lobP (abind _ _) => apply lobP_bind; [lob_t| intros ?; lob_t]
  | |- lobP (if _ then _ else _) => apply lobP_if; lob_t
  | |- lobP (match ?e with pair _ _ => _ end) => destruct e; lob_t
  | |- lobP (match ?e with Some _ => _ | None => _ end) => destruct e; lob_t
  | |- lobP (aret _) => apply lobP_ret
  | |- lobP aleave => apply lobP_leave
  | |- lobP (areturn _) => apply lobP_return
  | |- lobP (gr _) => apply lobP_gr
  | |- lobP (ur _) => apply lobP_ur
  | |- lobP (uc _) => apply lobP_uc
  | |- lobP (gs _) => apply lobP_gs; intros ? ?; reflexivity
  | |- lobP (us _) => apply lobP_us; [us_comm| us_dead]
  | |- lobP PULLBYTE => apply lobP_PULLBYTE
  | |- lobP (NEEDBITS_k _ _) => apply lobP_NEEDBITS_k
  | |- lobP (DECODE_k _ _ _ _) => apply lobP_DECODE_k
  | |- lobP (crc_input _) => apply lobP_crc_input
  | |- lobP (amodify RESTORE) => apply lobP_amodify; [exact lob_RESTORE| exact dead_RESTORE]
  | |- lobP (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => exact lobP_fast
  | |- lobP (fun w => ARun _ w) => let l := fresh "l" in let D := fresh "D" in
                                   intros [? ? ?] l D; split; [reflexivity| exact D]
  | |- lobP _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                   set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; lob_t
  end.

Ltac lok_t := first [assumption | lok_t0]
with lok_t0 :=
  lazymatch goal with
  | |- lokP (abind (gs (fun s => s)) _) => apply lokP_gs_id; [intros ? ?; reflexivity| intros ?; lok_t]
  | |- lokP (abind (us _) _) => first [apply lokP_bind_lwr; apply lwr_us; intros ? ?; reflexivity
                                       | apply lokP_bind; [lob_t| intros ?; lok_t]]
  | |- lokP (abind _ _) => apply lokP_bind; [lob_t| intros ?; lok_t]
  | |- lokP (if _ then _ else _) => apply lokP_if; lok_t
  | |- lokP (match ?e with pair _ _ => _ end) => destruct e; lok_t
  | |- lokP (match ?e with Some _ => _ | None => _ end) => destruct e; lok_t
  | |- lokP (us _) => first [apply lokP_lwr; apply lwr_us; intros ? ?; reflexivity | apply lobP_lokP; lob_t]
  | |- lokP _ => first [apply lobP_lokP; lob_t
                       | progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                           set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; lok_t]
  end.

Section DeadArms.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma lok_DONE : lokP arm_DONE.
  Proof. unfold arm_DONE. lok_t. Qed.
  Lemma lok_LENGTH : lokP arm_LENGTH.
  Proof. unfold arm_LENGTH, arm_DONE. lok_t. Qed.
  Lemma lok_CHECK : lokP arm_CHECK.
  Proof. unfold arm_CHECK, arm_LENGTH, arm_DONE. lok_t. Qed.
  Lemma lok_BAD : lokP arm_BAD.
  Proof. unfold arm_BAD. lok_t. Qed.
  Lemma lok_MEM : lokP arm_MEM.
  Proof. unfold arm_MEM. lok_t. Qed.
  Lemma lok_SYNC : lokP arm_SYNC.
  Proof. unfold arm_SYNC. lok_t. Qed.

  Lemma lob_TYPEDO : lobP (arm_TYPEDO iv flush).
  Proof. unfold arm_TYPEDO. lob_t. Qed.
  Lemma lok_TYPE : lokP (arm_TYPE iv flush).
  Proof. unfold arm_TYPE. apply lobP_lokP. apply lobP_if; [lob_t| exact lob_TYPEDO]. Qed.
  Lemma lok_DICT : lokP (arm_DICT iv flush).
  Proof.
    unfold arm_DICT. apply lobP_lokP. apply lobP_gs_id; [intros ? ?; reflexivity| intros s].
    apply lobP_if; [lob_t| apply lobP_bind; [lob_t| intros _; apply lobP_bind; [lob_t| intros _; unfold arm_TYPE; apply lobP_if; [lob_t| exact lob_TYPEDO]]]].
  Qed.
  Lemma lok_DICTID : lokP (arm_DICTID iv flush).
  Proof.
    unfold arm_DICTID. apply lokP_bind; [lob_t| intros _]. apply lokP_bind; [lob_t| intros h].
    apply lokP_bind; [lob_t| intros _]. apply lokP_bind; [lob_t| intros _]. apply lokP_bind; [lob_t| intros _]. exact lok_DICT.
  Qed.

  (** the stored path writes length before COPY_ reads it *)
  Lemma lok_STORED : lokP (arm_STORED iv flush).
  Proof. unfold arm_STORED. lok_t. Qed.

  (** the dynamic-table chain: TABLE -> LENLENS -> CODELENS -> LEN_ -> LEN; LEN writes length (or runs inflate_fast) *)
  Lemma lok_LEN : lokP (arm_LEN iv).
  Proof. unfold arm_LEN. lok_t. Qed.
  Lemma lok_LEN_ : lokP (arm_LEN_ iv).
  Proof. unfold arm_LEN_. apply lokP_bind; [lob_t| intros _; exact lok_LEN]. Qed.

  Lemma lob_lenlens_while1 : forall k, lobP (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; lob_t. Qed.
  Lemma lob_lenlens_while2 : forall k, lobP (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; lob_t. Qed.
  Lemma lob_codelens_body : lobP codelens_body.
  Proof. unfold codelens_body. lob_t. Qed.
  Lemma lob_codelens_while : forall k, lobP (codelens_while k).
  Proof. pose proof lob_codelens_body. induction k as [|k IH]; cbn [codelens_while]; lob_t. Qed.

  Lemma lok_CODELENS : lokP (arm_CODELENS iv flush).
  Proof. pose proof (lob_codelens_while 321) as W. pose proof lok_LEN_ as L. unfold arm_CODELENS. lok_t. Qed.
  Lemma lok_LENLENS : lokP (arm_LENLENS iv flush).
  Proof.
    pose proof (lob_lenlens_while1 19) as W1. pose proof (lob_lenlens_while2 19) as W2. pose proof lok_CODELENS as C.
    unfold arm_LENLENS. lok_t.
  Qed.
  Lemma lok_TABLE : lokP (arm_TABLE iv flush).
  Proof. pose proof lok_LENLENS as L. unfold arm_TABLE. lok_t. Qed.
End DeadArms.

(** ** Header arms: harm_X on (w1, hd) against arm_X on w2, where w1 is w2, or w2 at another (u32) length with w2 dead *)
Definition srel (w1 w2 : iw) : Prop := w1 = w2 \/ (exists l, w1 = wl w2 l /\ dead w2 /\ 0 <= l < 2 ^ 32).
Definition hrel {A} (rh : hres A) (rp : ares A) : Prop :=
  match rh, rp with
  | HRun a x, ARun a' w2 => a = a' /\ srel (fst x) w2
  | HLeave x, ALeave w2 => srel (fst x) w2
  | HRet rc x, ARet rc' w2 => rc = rc' /\ srel (fst x) w2
  | _, _ => False
  end.
Definition hsim {A} (mh : AMH A) (m : AM A) : Prop := forall w1 w2 hd, srel w1 w2 -> hrel (mh (w1, hd)) (m w2).

Lemma srel_refl : forall w, srel w w.
Proof. intros w. left. reflexivity. Qed.
Lemma srel_off : forall w l, dead w -> 0 <= l < 2 ^ 32 -> srel (wl w l) w.
Proof. intros w l D L. right. exists l. split; [reflexivity| split; assumption]. Qed.
Lemma wl_self : forall w, wl w (is_length (w_s w)) = w.
Proof. intros [[] c r]. reflexivity. Qed.
(** the header side at length L: L is the plain length (then the two are equal) or a u32 *)
Lemma srel_len_r : forall L w1 w, w1 = wl w L -> (L = is_length (w_s w) \/ 0 <= L < 2 ^ 32) -> dead w -> srel w1 w.
Proof. intros L w1 w -> [->| R] D; [rewrite wl_self; apply srel_refl| apply srel_off; assumption]. Qed.
Lemma hrel_refl : forall {A} (m : AM A) w hd,
  hrel (match m w with ARun a w' => HRun a (w', hd) | ALeave w' => HLeave (w', hd) | ARet rc w' => HRet rc (w', hd) end) (m w).
Proof. intros A m w hd. destruct (m w); cbn [hrel fst]; repeat split; apply srel_refl. Qed.

Lemma hsim_lift : forall {A} (m : AM A), lobP m -> hsim (hlift m) m.
Proof.
  intros A m H w1 w2 hd [<-|(l & -> & D & L)]; unfold hlift; [apply hrel_refl|].
  destruct (H w2 l D) as [E Dr]. rewrite E.
  destruct (m w2) as [a w'|w'|rc w']; cbn [rmap rstate hrel fst] in *; repeat split; apply srel_off; assumption.
Qed.
Lemma hsim_lift_lwr : forall {A} (m : AM A), lwr m -> hsim (hlift m) m.
Proof. intros A m H w1 w2 hd [<-|(l & -> & D)]; unfold hlift; [| rewrite H]; apply hrel_refl. Qed.

Lemma hsim_bind : forall {A B} (mh : AMH A) (m : AM A) (kh : A -> AMH B) (k : A -> AM B),
  hsim mh m -> (forall a, hsim (kh a) (k a)) -> hsim (hbind mh kh) (abind m k).
Proof.
  intros A B mh m kh k H K w1 w2 hd S. unfold hbind, abind. pose proof (H w1 w2 hd S) as R.
  destruct (mh (w1, hd)) as [a [w1' hd']|[w1' hd']|rc [w1' hd']]; destruct (m w2) as [a' w2'|w2'|rc' w2'];
    cbn [hrel fst] in R; try contradiction.
  - destruct R as [<- S']. apply K. exact S'.
  - exact R.
  - destruct R as [<- S']. split; [reflexivity| exact S'].
Qed.

Lemma hsim_head : forall {B} f (kh : AMH B) (k : AM B), hsim kh k -> hsim (hbind (head_upd f) (fun _ => kh)) k.
Proof. intros B f kh k H w1 w2 hd S. unfold hbind, head_upd. destruct (is_head (w_s w1) =? 0); apply H; exact S. Qed.
Lemma hsim_hgh : forall {B} (kh : gz_header -> AMH B) (k : AM B), (forall h, hsim (kh h) k) -> hsim (hbind hgh kh) k.
Proof. intros B kh k H w1 w2 hd S. unfold hbind, hgh. apply H. exact S. Qed.
Lemma hsim_ret : forall {A} (a : A), hsim (hret a) (aret a).
Proof. intros A a w1 w2 hd S. cbn. split; [reflexivity| exact S]. Qed.
Lemma hsim_leave : forall {A}, hsim (@hleave A) (@aleave A).
Proof. intros A w1 w2 hd S. exact S. Qed.
Lemma hsim_if : forall {A} (b : bool) mh1 mh2 (m1 m2 : AM A), hsim mh1 m1 -> hsim mh2 m2 ->
  hsim (if b then mh1 else mh2) (if b then m1 else m2).
Proof. intros A [|] mh1 mh2 m1 m2 H1 H2; assumption. Qed.

Lemma srel_s : forall w1 w2, srel w1 w2 -> w_s w1 = w_s w2 \/ exists l, w_s w1 = iset_length (w_s w2) l.
Proof. intros w1 w2 [<-|(l & -> & _)]; [left; reflexivity| right; exists l; reflexivity]. Qed.

Lemma hsim_hgs_id : forall {B} (kh : inflate_state -> AMH B) (k : inflate_state -> AM B),
  (forall s l, kh (iset_length s l) = kh s) -> (forall s, hsim (kh s) (k s)) ->
  hsim (hbind (hgs (fun s => s)) kh) (abind (gs (fun s => s)) k).
Proof.
  intros B kh k Hk H w1 w2 hd S. unfold hbind, abind, hgs, gs. cbn [fst].
  destruct (srel_s _ _ S) as [E|(l & E)]; rewrite E; [| rewrite Hk]; apply H; exact S.
Qed.
Lemma hsim_hgr : forall {B} (kh : iregs -> AMH B) (k : iregs -> AM B), (forall r, hsim (kh r) (k r)) ->
  hsim (hbind (hgr (fun r => r)) kh) (abind (gr (fun r => r)) k).
Proof.
  intros B kh k H w1 w2 hd S. unfold hbind, abind, hgr, gr. cbn [fst].
  destruct S as [<-|(l & -> & D)]; [apply H; left; reflexivity| apply H; right; exists l; split; [reflexivity| exact D]].
Qed.
(** (D above is dead /\ the range: the conjunction is rebuilt whole) *)
Lemma hsim_hgw : forall {B} (kh : iw -> AMH B) (k : iw -> AM B),
  (forall w l, kh (wl w l) = kh w) -> (forall w, hsim (kh w) (k w)) -> hsim (hbind hgw kh) (abind aget k).
Proof.
  intros B kh k Hk H w1 w2 hd S. unfold hbind, abind, hgw, aget. cbn [fst].
  destruct S as [<-|(l & -> & D)]; [apply H; left; reflexivity| rewrite Hk; apply H; right; exists l; split; [reflexivity| exact D]].
Qed.

(** header-side-only steps: reads of the state / world / header, and header stores *)
Lemma hsim_hgs_any : forall {A B} (f : inflate_state -> A) (kh : A -> AMH B) (k : AM B),
  (forall a, hsim (kh a) k) -> hsim (hbind (hgs f) kh) k.
Proof. intros A B f kh k H w1 w2 hd S. unfold hbind, hgs. apply H. exact S. Qed.
Lemma hsim_hgw_any : forall {B} (kh : iw -> AMH B) (k : AM B), (forall w, hsim (kh w) k) -> hsim (hbind hgw kh) k.
Proof. intros B kh k H w1 w2 hd S. unfold hbind, hgw. apply H. exact S. Qed.
Definition hnop (mh : AMH unit) : Prop := forall x, exists hd', mh x = HRun tt (fst x, hd').
Lemma hnop_ret : hnop (hret tt).
Proof. intros [w hd]. exists hd. reflexivity. Qed.
Lemma hnop_head : forall f, hnop (head_upd f).
Proof. intros f [w hd]. unfold head_upd. destruct (is_head (w_s w) =? 0); eexists; reflexivity. Qed.
Lemma hsim_hnop : forall {B} (mh : AMH unit) (kh : AMH B) (k : AM B), hnop mh -> hsim kh k -> hsim (hbind mh (fun _ => kh)) k.
Proof. intros B mh kh k N H w1 w2 hd S. unfold hbind. destruct (N (w1, hd)) as [hd' E]. rewrite E. apply H. exact S. Qed.
Lemma hnop_if : forall (b : bool) m1 m2, hnop m1 -> hnop m2 -> hnop (if b then m1 else m2).
Proof. intros [|] m1 m2 H1 H2; assumption. Qed.
Ltac hnop_t := first [exact hnop_ret | apply hnop_head
  | lazymatch goal with
    | |- hnop (if _ then _ else _) => apply hnop_if; hnop_t
    | |- hnop (match ?e with Some _ => _ | None => _ end) => destruct e; hnop_t
    | |- hnop _ => progress cbv zeta; hnop_t
    end].

(** the mode is known: after set_mode M, M dead *)
Definition hsimM {A} (M : Z) (mh : AMH A) (m : AM A) : Prop :=
  forall w1 w2 hd, srel w1 w2 -> is_mode (w_s w2) = M -> hrel (mh (w1, hd)) (m w2).
Lemma hsim_setmode : forall {B} M (kh : AMH B) (k : AM B),
  live_mode M = false -> InflateIeq.hlen_live M = false -> hsimM M kh k ->
  hsim (hbind (hlift (set_mode M)) (fun _ => kh)) (abind (set_mode M) (fun _ => k)).
Proof.
  intros B M kh k HM HL H w1 w2 hd S. unfold hbind, abind, hlift, set_mode, us, wset_s. cbn [w_s w_c w_r].
  destruct S as [<-|(l & -> & D & L)]; apply H; try reflexivity; [left; reflexivity|].
  right. exists l. split; [reflexivity| split; [split; [exact HM| intros _; exact HL]| exact L]].
Qed.

(** ** From EQUAL states: [heqv] (the results are equal too) and [hsimE] (the results are related) *)
Definition hrelE {A} (rh : hres A) (rp : ares A) : Prop :=
  match rh, rp with
  | HRun a x, ARun a' w2 => a = a' /\ fst x = w2
  | HLeave x, ALeave w2 => fst x = w2
  | HRet rc x, ARet rc' w2 => rc = rc' /\ fst x = w2
  | _, _ => False
  end.
Definition heqv {A} (mh : AMH A) (m : AM A) : Prop := forall w hd, hrelE (mh (w, hd)) (m w).
Definition hsimE {A} (mh : AMH A) (m : AM A) : Prop := forall w hd, hrel (mh (w, hd)) (m w).

Lemma hsim_at : forall {A} (mh : AMH A) (m : AM A) w1 w2 hd, hsim mh m -> srel w1 w2 -> hrel (mh (w1, hd)) (m w2).
Proof. intros A mh m w1 w2 hd H S. apply H. exact S. Qed.
Lemma hsimE_at : forall {A} (mh : AMH A) (m : AM A) w hd, hsimE mh m -> hrel (mh (w, hd)) (m w).
Proof. intros A mh m w hd H. apply H. Qed.
Lemma hsim_hsimE : forall {A} (mh : AMH A) (m : AM A), hsim mh m -> hsimE mh m.
Proof. intros A mh m H w hd. apply H. apply srel_refl. Qed.

Lemma heqv_lift : forall {A} (m : AM A), heqv (hlift m) m.
Proof. intros A m w hd. unfold hlift. destruct (m w); cbn [hrelE fst]; repeat split. Qed.
Lemma heqv_bind : forall {A B} (mh : AMH A) (m : AM A) (kh : A -> AMH B) (k : A -> AM B),
  heqv mh m -> (forall a, heqv (kh a) (k a)) -> heqv (hbind mh kh) (abind m k).
Proof.
  intros A B mh m kh k H K w hd. unfold hbind, abind. pose proof (H w hd) as R.
  destruct (mh (w, hd)) as [a [w1 hd1]|[w1 hd1]|rc [w1 hd1]]; destruct (m w) as [a' w2|w2|rc' w2];
    cbn [hrelE fst] in R |- *; try contradiction.
  - destruct R as [<- <-]. apply K.
  - exact R.
  - destruct R as [<- <-]. split; reflexivity.
Qed.
Lemma hsimE_bind : forall {A B} (mh : AMH A) (m : AM A) (kh : A -> AMH B) (k : A -> AM B),
  heqv mh m -> (forall a, hsimE (kh a) (k a)) -> hsimE (hbind mh kh) (abind m k).
Proof.
  intros A B mh m kh k H K w hd. unfold hbind, abind. pose proof (H w hd) as R.
  destruct (mh (w, hd)) as [a [w1 hd1]|[w1 hd1]|rc [w1 hd1]]; destruct (m w) as [a' w2|w2|rc' w2];
    cbn [hrelE hrel fst] in R |- *; try contradiction.
  - destruct R as [<- <-]. apply K.
  - subst. apply srel_refl.
  - destruct R as [<- <-]. split; [reflexivity| apply srel_refl].
Qed.
Lemma heqv_hgs : forall {A B} (f : inflate_state -> A) (kh : A -> AMH B) (k : A -> AM B),
  (forall a, heqv (kh a) (k a)) -> heqv (hbind (hgs f) kh) (abind (gs f) k).
Proof. intros A B f kh k H w hd. apply H. Qed.
Lemma heqv_hgr : forall {A B} (f : iregs -> A) (kh : A -> AMH B) (k : A -> AM B),
  (forall a, heqv (kh a) (k a)) -> heqv (hbind (hgr f) kh) (abind (gr f) k).
Proof. intros A B f kh k H w hd. apply H. Qed.
Lemma heqv_hgw : forall {B} (kh : iw -> AMH B) (k : iw -> AM B), (forall w, heqv (kh w) (k w)) -> heqv (hbind hgw kh) (abind aget k).
Proof. intros B kh k H w hd. apply H. Qed.
Lemma heqv_hgh : forall {B} (kh : gz_header -> AMH B) (k : AM B), (forall h, heqv (kh h) k) -> heqv (hbind hgh kh) k.
Proof. intros B kh k H w hd. apply H. Qed.
Lemma heqv_hgs_any : forall {A B} (f : inflate_state -> A) (kh : A -> AMH B) (k : AM B),
  (forall a, heqv (kh a) k) -> heqv (hbind (hgs f) kh) k.
Proof. intros A B f kh k H w hd. apply H. Qed.
Lemma heqv_hgw_any : forall {B} (kh : iw -> AMH B) (k : AM B), (forall w, heqv (kh w) k) -> heqv (hbind hgw kh) k.
Proof. intros B kh k H w hd. apply H. Qed.
Lemma heqv_hnop : forall {B} (mh : AMH unit) (kh : AMH B) (k : AM B), hnop mh -> heqv kh k -> heqv (hbind mh (fun _ => kh)) k.
Proof. intros B mh kh k N H w hd. unfold hbind. destruct (N (w, hd)) as [hd' E]. rewrite E. apply H. Qed.
Lemma hsimE_hnop : forall {B} (mh : AMH unit) (kh : AMH B) (k : AM B), hnop mh -> hsimE kh k -> hsimE (hbind mh (fun _ => kh)) k.
Proof. intros B mh kh k N H w hd. unfold hbind. destruct (N (w, hd)) as [hd' E]. rewrite E. apply H. Qed.
Lemma heqv_ret : forall {A} (a : A), heqv (hret a) (aret a).
Proof. intros A a w hd. split; reflexivity. Qed.
Lemma heqv_leave : forall {A}, heqv (@hleave A) (@aleave A).
Proof. intros A w hd. reflexivity. Qed.
Lemma heqv_if : forall {A} (b : bool) mh1 mh2 (m1 m2 : AM A), heqv mh1 m1 -> heqv mh2 m2 ->
  heqv (if b then mh1 else mh2) (if b then m1 else m2).
Proof. intros A [|] mh1 mh2 m1 m2 H1 H2; assumption. Qed.
Lemma hsimE_if : forall {A} (b : bool) mh1 mh2 (m1 m2 : AM A), hsimE mh1 m1 -> hsimE mh2 m2 ->
  hsimE (if b then mh1 else mh2) (if b then m1 else m2).
Proof. intros A [|] mh1 mh2 m1 m2 H1 H2; assumption. Qed.
Lemma hsimE_setmode : forall {B} M (kh : AMH B) (k : AM B), hsimM M kh k ->
  hsimE (hbind (hlift (set_mode M)) (fun _ => kh)) (abind (set_mode M) (fun _ => k)).
Proof.
  intros B M kh k H w hd. unfold hbind, abind, hlift, set_mode, us, wset_s. cbn [w_s w_c w_r].
  apply H; [apply srel_refl| reflexivity].
Qed.

(** monad associativity, one side at a time *)
Lemma hbind_assoc : forall {A B C} (mh : AMH A) (kh1 : A -> AMH B) (kh2 : B -> AMH C) x,
  hbind (hbind mh kh1) kh2 x = hbind mh (fun a => hbind (kh1 a) kh2) x.
Proof. intros A B C mh kh1 kh2 x. unfold hbind. destruct (mh x); reflexivity. Qed.
Lemma abind_assoc : forall {A B C} (m : AM A) (k1 : A -> AM B) (k2 : B -> AM C) w,
  abind (abind m k1) k2 w = abind m (fun a => abind (k1 a) k2) w.
Proof. intros A B C m k1 k2 w. unfold abind. destruct (m w); reflexivity. Qed.
Lemma hsim_assoc_l : forall {A B C} (mh : AMH A) (kh1 : A -> AMH B) (kh2 : B -> AMH C) (m : AM C),
  hsim (hbind mh (fun a => hbind (kh1 a) kh2)) m -> hsim (hbind (hbind mh kh1) kh2) m.
Proof. intros A B C mh kh1 kh2 m H w1 w2 hd S. rewrite hbind_assoc. apply H. exact S. Qed.
Lemma hsim_assoc_r : forall {A B C} (mh : AMH C) (m : AM A) (k1 : A -> AM B) (k2 : B -> AM C),
  hsim mh (abind m (fun a => abind (k1 a) k2)) -> hsim mh (abind (abind m k1) k2).
Proof. intros A B C mh m k1 k2 H w1 w2 hd S. rewrite abind_assoc. apply H. exact S. Qed.
Lemma hsimE_assoc_l : forall {A B C} (mh : AMH A) (kh1 : A -> AMH B) (kh2 : B -> AMH C) (m : AM C),
  hsimE (hbind mh (fun a => hbind (kh1 a) kh2)) m -> hsimE (hbind (hbind mh kh1) kh2) m.
Proof. intros A B C mh kh1 kh2 m H w hd. rewrite hbind_assoc. apply H. Qed.
Lemma hsimE_assoc_r : forall {A B C} (mh : AMH C) (m : AM A) (k1 : A -> AM B) (k2 : B -> AM C),
  hsimE mh (abind m (fun a => abind (k1 a) k2)) -> hsimE mh (abind (abind m k1) k2).
Proof. intros A B C mh m k1 k2 H w hd. rewrite abind_assoc. apply H. Qed.
Lemma hsimE_hgs : forall {A B} (f : inflate_state -> A) (kh : A -> AMH B) (k : A -> AM B),
  (forall a, hsimE (kh a) (k a)) -> hsimE (hbind (hgs f) kh) (abind (gs f) k).
Proof. intros A B f kh k H w hd. apply H. Qed.

(** a length write on both sides: whatever the offset, the states are equal after it *)
Lemma hrel_lwr_bind : forall {A B} (m : AM A) (kh : A -> AMH B) (k : A -> AM B) w l hd,
  lwr m -> (forall a, hsimE (kh a) (k a)) -> hrel (hbind (hlift m) kh (wl w l, hd)) (abind m k w).
Proof.
  intros A B m kh k w l hd L K. unfold hbind, abind, hlift. cbv beta iota. rewrite L.
  destruct (m w) as [a w'|w'|rc w']; cbn [hrel fst]; [apply K| apply srel_refl| split; [reflexivity| apply srel_refl]].
Qed.
Lemma hsim_lwr_bind : forall {A B} (m : AM A) (kh : A -> AMH B) (k : A -> AM B),
  lwr m -> (forall a, hsimE (kh a) (k a)) -> hsim (hbind (hlift m) kh) (abind m k).
Proof.
  intros A B m kh k L K w1 w2 hd [->|(l & -> & _)]; [| apply hrel_lwr_bind; assumption].
  unfold hbind, abind, hlift. cbv beta iota.
  destruct (m w2) as [a w'|w'|rc w']; cbn [hrel fst]; [apply K| apply srel_refl| split; [reflexivity| apply srel_refl]].
Qed.

Ltac heqv_t := first [assumption | heqv_t0]
with heqv_t0 :=
  lazymatch goal with
  | |- heqv (hbind (hgs ?f) _) (abind (gs ?f) _) => apply heqv_hgs; intros ?; heqv_t
  | |- heqv (hbind (hgs _) _) _ => apply heqv_hgs_any; intros ?; heqv_t
  | |- heqv (hbind (hgr ?f) _) (abind (gr ?f) _) => apply heqv_hgr; intros ?; heqv_t
  | |- heqv (hbind hgh _) _ => apply heqv_hgh; intros ?; heqv_t
  | |- heqv (hbind hgw _) (abind aget _) => apply heqv_hgw; intros ?; heqv_t
  | |- heqv (hbind hgw _) _ => apply heqv_hgw_any; intros ?; heqv_t
  | |- heqv (hbind ?mh (fun _ => _)) (abind _ _) => first [apply heqv_bind; [heqv_t| intros ?; heqv_t]
                                                          | apply heqv_hnop; [hnop_t| heqv_t]]
  | |- heqv (hbind ?mh (fun _ => _)) _ => apply heqv_hnop; [hnop_t| heqv_t]
  | |- heqv (hbind _ _) (abind _ _) => apply heqv_bind; [heqv_t| intros ?; heqv_t]
  | |- heqv (if _ then _ else _) (if _ then _ else _) => apply heqv_if; heqv_t
  | |- heqv (match ?e with pair _ _ => _ end) _ => destruct e; heqv_t
  | |- heqv _ (match ?e with pair _ _ => _ end) => destruct e; heqv_t
  | |- heqv (hret _) (aret _) => apply heqv_ret
  | |- heqv hleave aleave => apply heqv_leave
  | |- heqv (hlift _) _ => apply heqv_lift
  | |- heqv (hus _) _ => unfold hus; apply heqv_lift
  | |- heqv (hur _) _ => unfold hur; apply heqv_lift
  | |- heqv _ _ => progress cbv zeta; heqv_t
  end.

Ltac hlob := first [apply hsim_lift; lob_t | apply hsim_lift_lwr; apply lwr_us; intros ? ?; reflexivity].
Ltac hsim_t := first [assumption | hsim_t0]
with hsim_t0 :=
  lazymatch goal with
  | |- hsim (hbind (hbind _ _) _) _ => apply hsim_assoc_l; cbv beta; hsim_t
  | |- hsim _ (abind (abind _ _) _) => apply hsim_assoc_r; cbv beta; hsim_t
  | |- hsim (hbind (hgs (fun s => s)) _) (abind (gs (fun s => s)) _) => apply hsim_hgs_id; [intros ? ?; reflexivity| intros ?; hsim_t]
  | |- hsim (hbind (hgs _) _) (abind (gs _) _) => apply hsim_bind; [hlob| intros ?; hsim_t]
  | |- hsim (hbind (hgs _) _) _ => apply hsim_hgs_any; intros ?; hsim_t
  | |- hsim (hbind (hgr (fun r => r)) _) (abind (gr (fun r => r)) _) => apply hsim_hgr; intros ?; hsim_t
  | |- hsim (hbind hgh _) _ => apply hsim_hgh; intros ?; hsim_t
  | |- hsim (hbind hgw _) (abind aget _) => apply hsim_hgw; [intros ? ?; reflexivity| intros ?; hsim_t]
  | |- hsim (hbind hgw _) _ => apply hsim_hgw_any; intros ?; hsim_t
  | |- hsim (hbind (hlift (set_mode ?M)) (fun _ => _)) (abind (set_mode ?M) (fun _ => _)) =>
      first [apply hsim_bind; [hlob| intros ?; hsim_t] | apply hsim_setmode; [reflexivity| reflexivity| hsim_t]]
  | |- hsim (hbind (hus _) _) (abind (us _) _) =>
      first [apply hsim_bind; [hsim_t| intros ?; hsim_t]
            | unfold hus; apply hsim_lwr_bind; [apply lwr_us; intros ? ?; reflexivity| intros ?; hsimE_t]]
  | |- hsim (hbind ?mh (fun _ => _)) (abind _ _) => first [apply hsim_bind; [hsim_t| intros ?; hsim_t]
                                                          | apply hsim_hnop; [hnop_t| hsim_t]]
  | |- hsim (hbind ?mh (fun _ => _)) _ => apply hsim_hnop; [hnop_t| hsim_t]
  | |- hsim (hbind _ _) (abind _ _) => apply hsim_bind; [hsim_t| intros ?; hsim_t]
  | |- hsim (if _ then _ else _) (if _ then _ else _) => apply hsim_if; hsim_t
  | |- hsim (match ?e with pair _ _ => _ end) _ => destruct e; hsim_t
  | |- hsim _ (match ?e with pair _ _ => _ end) => destruct e; hsim_t
  | |- hsim (hret _) (aret _) => apply hsim_ret
  | |- hsim hleave aleave => apply hsim_leave
  | |- hsim (hlift _) _ => hlob
  | |- hsim (hus _) _ => unfold hus; hlob
  | |- hsim (hur _) _ => unfold hur; hlob
  end
with hsimE_t := first [assumption | hsimE_t0 | apply hsim_hsimE; hsim_t]
with hsimE_t0 :=
  lazymatch goal with
  | |- hsimE (hbind (hbind _ _) _) _ => apply hsimE_assoc_l; cbv beta; hsimE_t
  | |- hsimE _ (abind (abind _ _) _) => apply hsimE_assoc_r; cbv beta; hsimE_t
  | |- hsimE (hbind (hgs ?f) _) (abind (gs ?f) _) => apply hsimE_hgs; intros ?; hsimE_t
  | |- hsimE (hbind (hlift (set_mode ?M)) (fun _ => _)) (abind (set_mode ?M) (fun _ => _)) => apply hsimE_setmode; hsim_t
  | |- hsimE (hbind ?mh (fun _ => _)) (abind _ _) => first [apply hsimE_bind; [heqv_t| intros ?; hsimE_t]
                                                           | apply hsimE_hnop; [hnop_t| hsimE_t]]
  | |- hsimE (hbind ?mh (fun _ => _)) _ => apply hsimE_hnop; [hnop_t| hsimE_t]
  | |- hsimE (hbind _ _) (abind _ _) => apply hsimE_bind; [heqv_t| intros ?; hsimE_t]
  | |- hsimE (if _ then _ else _) (if _ then _ else _) => apply hsimE_if; hsimE_t
  end.

(** reads of the length-free fields through the length setter *)
Lemma is_flags_len : forall s l, is_flags (iset_length s l) = is_flags s.
Proof. reflexivity. Qed.
Lemma is_head_len : forall s l, is_head (iset_length s l) = is_head s.
Proof. reflexivity. Qed.
Lemma is_mode_len : forall s l, is_mode (iset_length s l) = is_mode s.
Proof. reflexivity. Qed.
Lemma is_length_len : forall s l, is_length (iset_length s l) = l.
Proof. reflexivity. Qed.
Lemma hcrc_on_len : forall s l, hcrc_on (iset_length s l) = hcrc_on s.
Proof. reflexivity. Qed.

(** in a dead state, the related header-side state is the plain one at some length *)
Lemma srel_dead : forall w1 w2, srel w1 w2 -> exists l, w1 = wl w2 l /\ (l = is_length (w_s w2) \/ 0 <= l < 2 ^ 32).
Proof.
  intros w1 w2 [->|(l & -> & _ & L)]; [| exists l; split; [reflexivity| right; exact L]].
  exists (is_length (w_s w2)). split; [symmetry; apply wl_self| left; reflexivity].
Qed.

(** scan_store's length is the one it started from, or a u32 it stored *)
Lemma loopZ_inv : forall {A} (P : A -> Prop) n (f : A -> bool * A) a,
  P a -> (forall a, P a -> P (snd (f a))) -> P (loopZ n f a).
Proof.
  intros A P n f a Pa Hf. unfold loopZ. rewrite iterZ_nat. revert a Pa.
  induction (Z.to_nat n) as [|k IH]; intros a Pa; cbn [iterK_nat]; [exact Pa|].
  specialize (Hf a Pa). destruct (f a) as [[|] a']; cbv beta iota; cbn [snd] in Hf; [apply IH|]; exact Hf.
Qed.
Lemma scan_store_len : forall input next have dostore length buf max,
  snd (fst (scan_store input next have dostore length buf max)) = length
  \/ 0 <= snd (fst (scan_store input next have dostore length buf max)) < 2 ^ 32.
Proof.
  intros input next have dostore length buf max. unfold scan_store.
  apply (loopZ_inv (fun st : Z * Z * Z * option (list Z) => snd (fst st) = length \/ 0 <= snd (fst st) < 2 ^ 32));
    [left; reflexivity|].
  intros [[[copy x] len0] buf0] H. cbn [fst snd] in H.
  destruct dostore, buf0 as [l0|]; try destruct (len0 <? max); cbn [fst snd]; first [exact H| right; apply wrap32_range].
Qed.

(** ** NAME / COMMENT: scan_store's (copy, len) is scan_zero's *)
Lemma iterK_nat_map : forall {A A' B B'} n (f : A -> A + B) (g : A' -> A' + B') (p : A -> A') (q : B -> B') a,
  (forall a, g (p a) = match f a with inl a' => inl (p a') | inr b => inr (q b) end) ->
  iterK_nat n g (p a) = match iterK_nat n f a with inl a' => inl (p a') | inr b => inr (q b) end.
Proof.
  intros A A' B B' n. induction n as [|n IH]; intros f g p q a H; [reflexivity|].
  cbn [iterK_nat]. rewrite H. destruct (f a) as [a'|b]; [apply IH; exact H| reflexivity].
Qed.

Lemma loopZ_map : forall {A A'} n (f : A -> bool * A) (g : A' -> bool * A') (p : A -> A') a,
  (forall a, g (p a) = (fst (f a), p (snd (f a)))) -> loopZ n g (p a) = p (loopZ n f a).
Proof.
  intros A A' n f g p a H. unfold loopZ. rewrite !iterZ_nat.
  rewrite (iterK_nat_map _ (fun a => let '(c, a') := f a in if c then inl a' else inr a')
                          (fun a => let '(c, a') := g a in if c then inl a' else inr a') p p a).
  - destruct (iterK_nat _ _ a); reflexivity.
  - intros a0. rewrite H. destruct (f a0) as [[|] a']; reflexivity.
Qed.

Lemma scan_store_proj : forall input next have dostore length buf max,
  fst (fst (scan_store input next have dostore length buf max)) = scan_zero input next have.
Proof.
  intros input next have dostore length buf max. unfold scan_store, scan_zero. symmetry.
  apply (loopZ_map have _ _ (fun st : Z * Z * Z * option (list Z) => fst (fst st)) (0, 0, length, buf)).
  intros [[[copy x] len0] buf0]. destruct dostore, buf0 as [l0|]; try destruct (len0 <? max); reflexivity.
Qed.

(** NAME / COMMENT's scan, in a mode where length is dead: hname_like may count length, name_like does not *)
Lemma hsimM_bind : forall {A B} M (mh : AMH A) (m : AM A) (kh : A -> AMH B) (k : A -> AM B),
  hsimM M mh m -> (forall a, hsim (kh a) (k a)) -> hsimM M (hbind mh kh) (abind m k).
Proof.
  intros A B M mh m kh k H K w1 w2 hd S EM. unfold hbind, abind. pose proof (H w1 w2 hd S EM) as R.
  destruct (mh (w1, hd)) as [a [w1' hd']|[w1' hd']|rc [w1' hd']]; destruct (m w2) as [a' w2'|w2'|rc' w2'];
    cbn [hrel fst] in R; try contradiction.
  - destruct R as [<- S']. apply K. exact S'.
  - exact R.
  - destruct R as [<- S']. split; [reflexivity| exact S'].
Qed.
Lemma hsim_hsimM : forall {A} M (mh : AMH A) (m : AM A), hsim mh m -> hsimM M mh m.
Proof. intros A M mh m H w1 w2 hd S _. apply H. exact S. Qed.

(** one-step evaluation of the monad plumbing (cbv: cbn refolds a constant whose unfolding is stuck on a match) *)
Ltac red_h := cbv beta iota zeta delta [hbind abind hgs gs hgr gr hgw aget hgh hret aret hleave aleave hlift hus hur
                                        us ur head_upd wset_s wset_r wl w_s w_c w_r fst snd crc_input]; cbn [negb andb orb].
(** close [hrel] of two results whose states differ in length only, the plain one dead (D) *)
(** R: the header-side length is the plain one or a u32 (Rl: after a store, the stored-to length is the start or a u32) *)
Ltac hfin R D := cbn [hrel fst]; first [refine (conj eq_refl _) | idtac];
  eapply srel_len_r; [reflexivity
                     | first [exact R | match goal with Rl : _ = _ \/ _ |- _ =>
                                          destruct Rl as [Rl|Rl]; [rewrite Rl; exact R| right; exact Rl] end]
                     | exact D].

Lemma name_like_dead : forall flag getb getmax setb w1 w2 hd, srel w1 w2 -> dead w2 ->
  hrel (hname_like flag getb getmax setb (w1, hd)) (name_like flag w2).
Proof.
  intros flag getb getmax setb w1 w2 hd S D.
  destruct (srel_dead _ _ S) as (l & -> & R). clear S.
  destruct w2 as [s c r]. unfold dead in D. cbn [w_s] in D, R.
  unfold hname_like, name_like. red_h. rewrite ?is_flags_len.
  destruct (negb (Z.land (is_flags s) flag =? 0)).
  2: { rewrite ?is_head_len. destruct (is_head s =? 0); red_h; cbn [hrel]; hfin R D. }
  destruct (ir_have r =? 0).
  1: { red_h. hfin R D. }
  rewrite ?is_head_len, ?is_length_len, ?hcrc_on_len.
  rewrite <- (scan_store_proj (ic_input c) (ir_next r) (ir_have r) (negb (is_head s =? 0)) l (getb hd) (getmax hd)).
  pose proof (scan_store_len (ic_input c) (ir_next r) (ir_have r) (negb (is_head s =? 0)) l (getb hd) (getmax hd)) as Rl.
  revert Rl. destruct (scan_store _ _ _ _ _ _ _) as [[[copy len] length'] buf']. intros Rl. cbn [fst snd] in Rl. red_h.
  destruct (is_head s =? 0) eqn:EH; red_h; rewrite ?is_head_len, ?EH, ?hcrc_on_len; red_h;
    destruct (hcrc_on s); red_h; destruct (negb (len =? 0)); red_h; cbn [hrel];
    hfin R D.
Qed.
(** F1: at head 0, from equal states, the hooked scan stores nothing (dostore false): the same state *)
Lemma name_like_h0 : forall flag getb getmax setb w hd, is_head (w_s w) = 0 ->
  hrel (hname_like flag getb getmax setb (w, hd)) (name_like flag w).
Proof.
  intros flag getb getmax setb [s c r] hd H0. cbn [w_s] in H0.
  unfold hname_like, name_like. red_h.
  destruct (negb (Z.land (is_flags s) flag =? 0)).
  2: { rewrite H0. red_h. cbn [hrel fst]. repeat split; apply srel_refl. }
  destruct (ir_have r =? 0).
  1: { red_h. cbn [hrel fst]. repeat split; apply srel_refl. }
  rewrite <- (scan_store_proj (ic_input c) (ir_next r) (ir_have r) (negb (is_head s =? 0)) (is_length s) (getb hd) (getmax hd)).
  destruct (scan_store _ _ _ _ _ _ _) as [[[copy len] length'] buf']. cbn [fst snd]. red_h.
  rewrite H0. cbn [Z.eqb negb]. red_h.
  destruct (hcrc_on s); red_h; destruct (negb (len =? 0)); red_h; cbn [hrel fst]; repeat split; apply srel_refl.
Qed.
Lemma hsimM_name_like : forall M flag getb getmax setb,
  live_mode M = false -> hsimM M (hname_like flag getb getmax setb) (name_like flag).
Proof.
  intros M flag getb getmax setb HM w1 w2 hd S EM.
  destruct (Z.eq_dec (is_head (w_s w2)) 0) as [H0|Hn].
  - destruct S as [<- | (l & E & D & L)].
    + exact (name_like_h0 flag getb getmax setb w1 hd H0).
    + apply name_like_dead; [right; exists l; split; [exact E| split; [exact D| exact L]]| exact D].
  - apply name_like_dead; [exact S|].
    split; [rewrite EM; exact HM| intros X; exfalso; exact (Hn X)].
Qed.

(** pointwise steps (all by conversion) *)
Lemma hrel_hgs : forall {B} (kh : inflate_state -> AMH B) (k : inflate_state -> AM B) w1 w2 hd,
  hrel (kh (w_s w1) (w1, hd)) (k (w_s w2) w2) -> hrel (hbind (hgs (fun s => s)) kh (w1, hd)) (abind (gs (fun s => s)) k w2).
Proof. intros B kh k w1 w2 hd H. exact H. Qed.
Lemma hrel_hret : forall {A B} (a : A) (kh : A -> AMH B) (k : A -> AM B) w1 w2 hd,
  hrel (kh a (w1, hd)) (k a w2) -> hrel (hbind (hret a) kh (w1, hd)) (abind (aret a) k w2).
Proof. intros A B a kh k w1 w2 hd H. exact H. Qed.
Lemma hrel_hnop_l : forall {B} (mh : AMH unit) (kh : AMH B) (r : ares B) w hd,
  hnop mh -> (forall hd', hrel (kh (w, hd')) r) -> hrel (hbind mh (fun _ => kh) (w, hd)) r.
Proof. intros B mh kh r w hd N H. unfold hbind. destruct (N (w, hd)) as [hd' E]. rewrite E. apply H. Qed.
Lemma hrel_aret_r : forall {A B} (rh : hres B) (a : A) (k : A -> AM B) w, hrel rh (k a w) -> hrel rh (abind (aret a) k w).
Proof. intros A B rh a k w H. exact H. Qed.
Lemma hrel_setmode_pt : forall {B} M (kh : AMH B) (k : AM B) w l hd,
  hrel (kh (wl (wset_s w (iset_mode (w_s w) M)) l, hd)) (k (wset_s w (iset_mode (w_s w) M))) ->
  hrel (hbind (hlift (set_mode M)) (fun _ => kh) (wl w l, hd)) (abind (set_mode M) (fun _ => k) w).
Proof. intros B M kh k w l hd H. exact H. Qed.

Section HeadArms.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma hsim_HCRC : hsim harm_HCRC arm_HCRC.
  Proof. unfold harm_HCRC, arm_HCRC. hsim_t. Qed.

  Lemma hsimM_COMMENT : hsimM COMMENT harm_COMMENT arm_COMMENT.
  Proof.
    pose proof hsim_HCRC as HC. unfold harm_COMMENT, arm_COMMENT.
    apply hsimM_bind; [apply hsimM_name_like; reflexivity| intros ok; hsim_t].
  Qed.
  Lemma hsimM_NAME : hsimM NAME harm_NAME arm_NAME.
  Proof.
    pose proof hsimM_COMMENT as HC. unfold harm_NAME, arm_NAME.
    apply hsimM_bind; [apply hsimM_name_like; reflexivity| intros ok; hsim_t].
  Qed.

  (** EXTRA is a live mode, so the two states are equal there; the head store is header-side only *)
  Lemma hsimM_EXTRA : hsimM EXTRA harm_EXTRA arm_EXTRA.
  Proof.
    pose proof hsimM_NAME as HN.
    intros w1 w2 hd S EM. destruct S as [-> | (l & -> & D & _)]; [| destruct D as [D _]; rewrite EM in D; discriminate D].
    apply hsimE_at. unfold harm_EXTRA, arm_EXTRA.
    apply hsimE_hgs. intros s. apply hsimE_bind; [heqv_t| intros ok; hsimE_t].
  Qed.

  (** EXTRA entered from an offset state with FEXTRA clear: the arm writes length 0 before anything reads it *)
  Lemma hrel_EXTRA_clear : forall w l hd, Z.land (is_flags (w_s w)) 1024 = 0 ->
    hrel (harm_EXTRA (wl w l, hd)) (arm_EXTRA w).
  Proof.
    pose proof hsimM_NAME as HN.
    intros w l hd EF. unfold harm_EXTRA, arm_EXTRA. apply hrel_hgs. cbv beta.
    change (w_s (wl w l)) with (iset_length (w_s w) l). rewrite is_flags_len, EF. cbn [negb Z.eqb].
    apply hrel_hret. cbv beta iota. unfold hus. apply hrel_lwr_bind; [apply lwr_us; intros ? ?; reflexivity| intros ?; hsimE_t].
  Qed.

  Lemma hsimM_EXLEN : hsimM EXLEN harm_EXLEN arm_EXLEN.
  Proof.
    pose proof hsimM_EXTRA as HX.
    intros w1 w2 hd S EM. unfold harm_EXLEN, arm_EXLEN. apply hrel_hgs. cbv beta.
    assert (D : dead w2) by (split; [rewrite EM; reflexivity| intros _; rewrite EM; reflexivity]).
    destruct (srel_dead _ _ S) as (l & -> & R). clear S.
    change (w_s (wl w2 l)) with (iset_length (w_s w2) l). rewrite ?is_flags_len, ?hcrc_on_len.
    destruct (Z.land (is_flags (w_s w2)) 1024 =? 0) eqn:EF; cbn [negb].
    - apply hrel_hnop_l; [hnop_t| intros hd']. apply hrel_aret_r. apply hrel_setmode_pt.
      apply hrel_EXTRA_clear. cbn [w_s wset_s]. apply Z.eqb_eq. exact EF.
    - (* FEXTRA set: NEEDBITS and HOLD keep the offset, the length write ends it, the rest runs from equal states *)
      eapply hsim_at; [| eapply srel_len_r; [reflexivity| exact R| exact D]].
      apply hsim_assoc_l. cbv beta. apply hsim_assoc_r. cbv beta.
      apply hsim_bind; [hlob| intros _].
      apply hsim_assoc_l. cbv beta. apply hsim_assoc_r. cbv beta.
      apply hsim_bind; [hlob| intros hold].
      apply hsim_assoc_l. cbv beta. apply hsim_assoc_r. cbv beta.
      unfold hus at 1. apply hsim_lwr_bind; [apply lwr_us; intros ? ?; reflexivity| intros _].
      apply hsimE_assoc_l. cbv beta. apply hsimE_assoc_r. cbv beta.
      apply hsimE_hnop; [hnop_t|].
      apply hsimE_assoc_l. cbv beta.
      apply hsimE_bind; [apply heqv_if; [apply heqv_lift| apply heqv_ret]| intros _].
      apply hsimE_bind; [apply heqv_lift| intros _].
      apply hsimE_setmode. exact HX.
  Qed.

  Lemma hsim_OS : hsim harm_OS arm_OS.
  Proof. pose proof hsimM_EXLEN as HE. unfold harm_OS, arm_OS. hsim_t. Qed.
  Lemma hsim_TIME : hsim harm_TIME arm_TIME.
  Proof. pose proof hsim_OS as HO. unfold harm_TIME, arm_TIME. hsim_t. Qed.
  Lemma hsim_FLAGS : hsim harm_FLAGS arm_FLAGS.
  Proof. pose proof hsim_TIME as HT. unfold harm_FLAGS, arm_FLAGS. hsim_t. Qed.
  Lemma hsim_HEAD : hsim (harm_HEAD iv) (arm_HEAD iv).
  Proof. unfold harm_HEAD, arm_HEAD. hsim_t. Qed.
End HeadArms.

(* ======================================================================== *)
(** ** The step (dispatch_h against dispatch) and the loop *)
(* ======================================================================== *)

Definition is_hdr (m : Z) : bool :=
  (m =? HEAD) || (m =? FLAGS) || (m =? TIME) || (m =? OS) || (m =? EXLEN) || (m =? EXTRA) || (m =? NAME) || (m =? COMMENT)
  || (m =? HCRC).

(** a lokP-shaped step, lifted *)
Lemma hrel_lok : forall (m : AM unit) w l hd, 0 <= l < 2 ^ 32 ->
  ((m (wl w l) = rmap (fun w' => wl w' l) (m w) /\ dead (rstate (m w))) \/ m (wl w l) = m w) ->
  hrel (hlift m (wl w l, hd)) (m w).
Proof.
  intros m w l hd L [[E Dr]|E]; unfold hlift; cbv beta iota; rewrite E; [| apply hrel_refl].
  destruct (m w) as [a w'|w'|rc w']; cbn [rmap rstate hrel fst] in *; repeat split; apply srel_off; assumption.
Qed.

Section Step.
  Variable iv : ivariant.
  Variable flush : Z.

  Ltac lok_arm X D :=
    lazymatch X with
    | DICTID => apply lok_DICTID | DICT => apply lok_DICT | TYPE => apply lok_TYPE
    | TYPEDO => apply (lobP_lokP _ (lob_TYPEDO iv flush)) | STORED => apply lok_STORED | TABLE => apply lok_TABLE
    | LENLENS => apply lok_LENLENS | CODELENS => apply lok_CODELENS | LEN_ => apply lok_LEN_ | LEN => apply lok_LEN
    | CHECK => apply lok_CHECK | LENGTH => apply lok_LENGTH | DONE => apply lok_DONE | BAD => apply lok_BAD
    | MEM => apply lok_MEM
    end; exact D.

  (** a non-header mode where length is dead: InflateArms.dispatch is lokP there *)
  Lemma lok_dispatch : forall w l, dead w -> is_hdr (is_mode (w_s w)) = false ->
    (dispatch iv flush (wl w l) = rmap (fun w' => wl w' l) (dispatch iv flush w) /\ dead (rstate (dispatch iv flush w)))
    \/ dispatch iv flush (wl w l) = dispatch iv flush w.
  Proof.
    intros w l D Hh. unfold dispatch, abind, gs. cbv beta iota zeta.
    change (is_mode (w_s (wl w l))) with (is_mode (w_s w)).
    repeat (lazymatch goal with
            | |- context [if is_mode (w_s w) =? ?X then _ else _] =>
                let E := fresh "E" in destruct (is_mode (w_s w) =? X) eqn:E; cbv beta iota;
                [ apply Z.eqb_eq in E;
                  first [ exfalso; unfold is_hdr in Hh; rewrite E in Hh; discriminate Hh
                        | exfalso; destruct D as [D0 _]; rewrite E in D0; discriminate D0
                        | lok_arm X D ]
                | ]
            end).
    apply lok_SYNC. exact D.
  Qed.

  Ltac hdr_case X E S Hh w1 w2 hd :=
    lazymatch X with
    | HEAD => exact (hsim_HEAD iv w1 w2 hd S)
    | FLAGS => exact (hsim_FLAGS w1 w2 hd S)
    | TIME => exact (hsim_TIME w1 w2 hd S)
    | OS => exact (hsim_OS w1 w2 hd S)
    | EXLEN => exact (hsimM_EXLEN w1 w2 hd S E)
    | EXTRA => exact (hsimM_EXTRA w1 w2 hd S E)
    | NAME => exact (hsimM_NAME w1 w2 hd S E)
    | COMMENT => exact (hsimM_COMMENT w1 w2 hd S E)
    | HCRC => exact (hsim_HCRC w1 w2 hd S)
    | _ => exfalso; rewrite E in Hh; discriminate Hh
    end.

  Lemma hsim_dispatch : hsim (dispatch_h iv flush) (dispatch iv flush).
  Proof.
    intros w1 w2 hd S.
    assert (EM : is_mode (w_s w1) = is_mode (w_s w2)) by (destruct S as [->|(l & -> & _)]; reflexivity).
    destruct (is_hdr (is_mode (w_s w2))) eqn:Hh.
    - unfold dispatch_h. apply hrel_hgs. cbv beta zeta. rewrite EM.
      unfold dispatch, abind, gs. cbv beta iota zeta.
      repeat (lazymatch goal with
              | |- context [if is_mode (w_s w2) =? ?X then _ else _] =>
                  let E := fresh "E" in destruct (is_mode (w_s w2) =? X) eqn:E; cbv beta iota;
                  [ apply Z.eqb_eq in E; hdr_case X E S Hh w1 w2 hd | ]
              end).
      exfalso. unfold is_hdr in Hh.
      repeat (match goal with E : (_ =? _) = false |- _ => rewrite E in Hh; clear E end). discriminate Hh.
    - (* a non-header mode: dispatch_h is hlift dispatch; the p side stays folded *)
      assert (Eh : dispatch_h iv flush (w1, hd) = hlift (dispatch iv flush) (w1, hd)).
      { pose proof Hh as Hh0. unfold is_hdr in Hh0. repeat rewrite Bool.orb_false_iff in Hh0.
        destruct Hh0 as ((((((((E1 & E2) & E3) & E4) & E5) & E6) & E7) & E8) & E9).
        unfold dispatch_h, hbind, hgs. cbv beta iota zeta delta [fst snd]. rewrite EM.
        rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9. reflexivity. }
      rewrite Eh. destruct S as [-> | (l & -> & D & L)].
      + unfold hlift. cbv beta iota. apply hrel_refl.
      + apply hrel_lok; [exact L|]. apply lok_dispatch; assumption.
  Qed.
End Step.

(** iterZ relates two runs whose steps are related *)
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

Definition lrel (r1 : istop * hw) (r2 : istop * iw) : Prop := fst r1 = fst r2 /\ srel (fst (snd r1)) (snd r2).

Lemma hsim_loop : forall iv flush w1 w2 hd, srel w1 w2 -> lrel (inf_loop_h iv flush (w1, hd)) (inf_loop iv flush w2).
Proof.
  intros iv flush w1 w2 hd S. unfold inf_loop_h, inf_loop. cbn [fst].
  assert (Ec : w_c w1 = w_c w2) by (destruct S as [->|(l & -> & _)]; reflexivity).
  rewrite Ec.
  apply (iterZ_rel (fun x w => srel (fst x) w) lrel); [| | exact S].
  - intros [x1 h1] x2 Sx. cbn [fst] in Sx. cbv beta. pose proof (hsim_dispatch iv flush x1 x2 h1 Sx) as R.
    destruct (dispatch_h iv flush (x1, h1)) as [a [y1 g1]|[y1 g1]|rc [y1 g1]];
      destruct (dispatch iv flush x2) as [a' y2|y2|rc' y2]; cbn [hrel fst snd lrel] in R |- *; try contradiction.
    + exact (proj2 R).
    + split; [reflexivity| exact R].
    + destruct R as [<- R]. split; [reflexivity| exact R].
  - intros x w Sx. split; [reflexivity| exact Sx].
Qed.

(* ======================================================================== *)
(** ** The leave: inf_leave_h (the binary's order: totals, check and data_type before updatewindow; any hooks) against
       HarnessFacts.inf_leave_p (zlib's source order) *)
(* ======================================================================== *)

(** iset_length moves out of the other setters, and the other fields read through it (all by conversion over
    abstract values; rewriting keeps the checksum terms syntactically equal, so no conversion evaluates them) *)
Lemma hold_len : forall s l v, iset_hold (iset_length s l) v = iset_length (iset_hold s v) l.
Proof. reflexivity. Qed.
Lemma bits_len : forall s l v, iset_bits (iset_length s l) v = iset_length (iset_bits s v) l.
Proof. reflexivity. Qed.
Lemma total_len : forall s l v, iset_total (iset_length s l) v = iset_length (iset_total s v) l.
Proof. reflexivity. Qed.
Lemma mode_len : forall s l v, iset_mode (iset_length s l) v = iset_length (iset_mode s v) l.
Proof. reflexivity. Qed.
Lemma is_total_len : forall s l, is_total (iset_length s l) = is_total s.
Proof. reflexivity. Qed.
Lemma is_wrap_len : forall s l, is_wrap (iset_length s l) = is_wrap s.
Proof. reflexivity. Qed.
Lemma is_bits_len : forall s l, is_bits (iset_length s l) = is_bits s.
Proof. reflexivity. Qed.
Lemma is_last_len : forall s l, is_last (iset_length s l) = is_last s.
Proof. reflexivity. Qed.
Lemma is_wsize_len : forall s l, is_wsize (iset_length s l) = is_wsize s.
Proof. reflexivity. Qed.
Lemma is_wbits_len : forall s l, is_wbits (iset_length s l) = is_wbits s.
Proof. reflexivity. Qed.
Lemma is_window_blk_len : forall s l, is_window_blk (iset_length s l) = is_window_blk s.
Proof. reflexivity. Qed.
Lemma ucb_len : forall s l, UPDATE_CHECK_bytes (iset_length s l) = UPDATE_CHECK_bytes s.
Proof. reflexivity. Qed.
Lemma uw_fresh_len : forall s l b g, uw_fresh (iset_length s l) b g = iset_length (uw_fresh s b g) l.
Proof. reflexivity. Qed.
Lemma wsize_len : forall s l v, iset_wsize (iset_length s l) v = iset_length (iset_wsize s v) l.
Proof. reflexivity. Qed.
Lemma whave_len : forall s l v, iset_whave (iset_length s l) v = iset_length (iset_whave s v) l.
Proof. reflexivity. Qed.
Lemma wnext_len : forall s l v, iset_wnext (iset_length s l) v = iset_length (iset_wnext s v) l.
Proof. reflexivity. Qed.
Lemma window_len : forall s l v, iset_window (iset_length s l) v = iset_length (iset_window s v) l.
Proof. reflexivity. Qed.
Lemma is_whave_len : forall s l, is_whave (iset_length s l) = is_whave s.
Proof. reflexivity. Qed.
Lemma is_wnext_len : forall s l, is_wnext (iset_length s l) = is_wnext s.
Proof. reflexivity. Qed.
Lemma is_window_len : forall s l, is_window (iset_length s l) = is_window s.
Proof. reflexivity. Qed.
#[local] Hint Rewrite hold_len bits_len total_len check_len mode_len wsize_len whave_len wnext_len window_len
  is_total_len is_wrap_len is_check_len is_flags_len is_bits_len is_last_len is_mode_len is_wsize_len is_whave_len
  is_wnext_len is_window_len is_wbits_len is_window_blk_len is_length_len ucb_len uw_fresh_len : lendb.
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
#[local] Hint Rewrite wsize_wsize wsize_whave wsize_wnext wsize_window whave_wsize whave_whave whave_wnext whave_window
  wnext_wsize wnext_whave wnext_wnext wnext_window window_wsize window_whave window_wnext window_window wbits_wsize
  wbits_whave wbits_wnext wbits_window : lendb.
Lemma uw_core_len : forall s l src e cp, uw_core (iset_length s l) src e cp = iset_length (uw_core s src e cp) l.
Proof.
  ltac2:(KReplay.run1z (kr_t_InflateHmBridge ()) [] "#,yPp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2g002FS10g003gS11g01GfS12Q11Q11g00;:S13Q12g01I5S14!s<$1JIS15g00GZS16Q!se$HXS17g01KdS18g008dS19f4f3O2S1:O1S1;g00J]S1<O2g01M>S1=g01NZS1>g01P6S1?Q1:g01QRS1@g00I5S1Ag00J8S1BO1g01RcS1CQ!su%DO2O2Q1<!s'+:n010!s#$20000S1EO1S1Fg01T=S1GQ!s6%Hf2g00LjS1If1f0O2S1JQ16!ud%K;S1Kf0g00KXS1LQ1IQ18!s_&MQ1HO2O1S1NO2f0Q1N!t>01S1OO6S1P!vK$05[S1QQ10Q!v>&1UWS1R!st$6!s=$7!s2$9f5f4O2S1SO1S1T!u@$S1UQ1=Q1>Q1?Q1SQ1@Q1AQ1BO1Q1CQ1SO1!up3S!up3VO1S1Wf1O2S1X!ss%g01V4S1YQ1VQ!x5$Q15Q!sO%ZQ1<f3Q1If2Q1WO!s'$6O2S1[!t^&\!tz$[O!sv$]!uI'0H:S1^!u@$LQ1If1!ve%Q1Kf1!s9%Q1WQ1G!t4&_!v[%`O2f1Q1`!v[3a!sE%b!tA$O1S1c!u{'YQ!u+0ZQ1_!t|&!uW%dQ1aO6S1eO2S1f!sM%f0!uJ/bO2S1gQ1b!uM%h!s8$!uJ$hO1O2!wY'Kg01WQS1i!wj-G!tQ$fQ1Lg00>NS1j!s:$fO1Q!u%%O2S1kO1!st$k!st%>Q1k!w`&k!u]-101S1lO1S1m!sT$l!sT%=Q1l!vM$jQ1m!s{+Q1l!sa3n!s71!s41Q19!u+'!y|3f5O1!x7&o!yo+f5!yn1f5!uA%pO2S1q!sU&r!s-&sf5!yx3tO1S1u!wG%v!wp-t!ys-!sJ$w!wO/uO!s'$!wL$x!t'&y!t}$x!tM%z!u/'!ynBu!wL$!t/${!yE%|!yn%|!tw3}!sE%~!yn'20!yn1!u#+wQ1{f3Q1dQ1}O6S21O2S22!uE,22!ve$!uB+~O2S23Q1~!uE$24!s8$Q18Q24!yk0Q!yf522!x_'G!s}&}!ya&2!wr$8Q25!ya'25!ya%25!x~226O1S27!sT$6!ya'26!t$&27!s{+Q26!sa38!ya?f4O2O3i201apB0120Q13Q1!v$-!yr/4!yr'29!yr,4!yr2!v/$S2:O2S2;!sU&<!s-&=f4!wy22>O1S2?!v;$!s1$@f2Q!#7K&Q1Kf0!xt'8!sG&AQ2@!xK%BO2f0Q2B!sy3CO6S2D!u<$!#7<+Q1XQ!#4}&Q!#3v/!#3L%Q1e!x`&!#3C'2E!#3U$2F!tM$E!uP%GQ!}TLvQ!{K+!zI/!z$'!#4g&!yp-H!yp,H!x>%!x,F!x$-1Q1H!s+$!up=2G!zm?1f!yk%f0!#5J+2I!zg&I!zg+I!zg&I!z+3JO1S2K!sT$J!zg+J!zg'K!#5J+2J!uO?!vq[Q21!vr4L!}v&M!td$L!uI%N!vxHi211z!v}$1!v}&2@!v}hQ1_!v%&S2OO2S2P!w%&PO1S2Q!w+&P!|F&RQ2P!w/3SO1S2T!sZ$S!w/+S!w/'T!w/-S!w/f2N!uL?!#5:&f0!#54,U!uH&U!yK+U!yK&U!uB3VO1S2W!sT$V!uB+V!uB'W!#54,V!uBM!|&-!x''!wA&HQ1O!wA%X!x;Yf0Q!wj$!w_8YO1S2Z!uC$Y!uC+Y!uC'Z!w_-Y!w_~!w_1Q1{!vc&S2[O2S2\!wc&\O1S2]!wf&\!z,&^Q2\!uL3_O1S2`!sZ$_!uL+_!uL'`!wi-_!wif2@Q2C!t}%a!|~Z2O!wj>bO1S2c!uD$b!uD+b!tK'c!wj-b!sa3d!s73e!wpaf0Q!wG$!w<8fO1S2g!tv$f!tv+!#3I&2g!w<-f!w<aM!w+7=Q1\f0O2Q!uZcQ2[!u[>hO1S2i!u[$h!u[+h!u['i!u[-h!sa3j!s73k!ua5S2l!ud38Q1YQ1EQ1PO2S2mO1S2n!uw;Q1WO2S2o!z0,1=Q2F!v6%d!w-?Q!tG,S2p!w0,!s2+2A!tC6!t84!tO&q!t<BS2r!w]1=Q1y!tt%k!xnE!v0$2>Q2DO2S2sO1S2t!tk,!t%7Q1uO2S2u!xk,1=Q2M!t@%j!z>KS2v!v',!s2,n!v7B2q!y~:O!tN%!~R7wO1S2x!y}$w!y}+w!y}'x!~R-w!|ZM!v60!v'4!vB&y!v/N!ux't!ux\!x;$!#34$!u~8zO1S2{!u~$z!u~+z!u~'{!u~-z!u~f2y!tv:[!wp%!~o7|O1S2}!tp$|!tp+|!tp'}!~o-|!tpM!~i%~!{_3C!#LD$!w22!#S]-!#Z?:f0!#Z9B30O1S31f!u9&!#F$$30!#Ms+!sG%2!#Px,31O!s'$6!s{'!s7$!tX&!#S-@31Q1G!sy&3O2O1S34O2f1Q3!#N301S35!sE%6!#S-%Q!#S'-!tn+32Q33!#S'$35O6S37O2S38!sD'7!u+/6O!s'$!s,&!u+1!#?~1!x3$33Q!tS'9Q18Q38!xV%>Q1>Q38Q39O2S3:!uy&:!y723;O1S3<!s_$;!y7'3;!t&'<!t&&O2Q3;!{%~2[!za$!zI&!{/63=O1S3>!tv$=!tv+=!tv'>!{/,3=!{/R3?!#7h3!{/D7f0!zg&!{6/p!{&B@O1S3A!{&2@!{&-!sG$B!x|/AO!s'$!{&,A!{&LA!{&$!sy$!#D-$3D!{&%D!{&3E!sE%F!{&8!tn'3BQ3C!{&&EO6S3GO2S3H!sD'G!u+/FO!s'$!z}$F!u+2!{&8CQ!tS'I!xQ$H!{&/HQ3IO2S3J!uy&!#RL1S3KO1S3L!s_$K!y2+K!t&'L!t&&O2Q3K!{&N!y-20Q19Q2;f3O2S3M!s6$!y4;!#ae%!y:&S3N!y#;OO1S3P!y#2O!y#-!sG$Q!vy/PO!s'$!y#,P!y#LP!y#$!sy$R!w3%S!y#%!tf4T!sE%U!y#8!tn'3QQ3R!y#&TO6S3VO2S3W!sD'V!u+/UO!s'$!y#$U!u+2!y#8RQ!tS'X!xF$W!y#/WQ3XO2S3Y!uy&!#Oc1S3ZO1S3[!s_$Z!y#+Z!t&'[!t&&O2Q3Z!y#Ri221i!y+$2!#Cv,!#55$!#`X&3M!xf&!#Ok$!#pp43]O1S3^!#3h?!#hA'9Q1qf4O!#3`@_O1S3`f1O2S3a!yb-_!yb-!sJ$b!w\/`O!s'$!yb,`O2S3c!yeJ`!ye$!s|$d!wq%e!ye%e!#3f2f!sE%g!ye&S3h!yh1!tt'3bQ3d!yh&fO6S3iO2S3j!sD'i!u2/gO!s'$!yh$g!u2+k!yk@!s}$!tO$lf0!ye,jQ3lO2S3m!w}&nQ3m!yh3oO1S3p!yh$o!yh+o!t#'p!t#&O2Q3o!#3i\!#L563aQ!wX+3hQ!uX;3l!x=&!u37qO1S3r!u3$q!u3+q!u3'r!u3-q!u3N!#D/1!#5v$<!#5v$s!s6$!{B?!#</'!{24tO1S3u!#5k1!#p-,!sG%v!x{/uO!s'$!{/,u!#5kKu!{+$!sy$w!y2%x!{+%x!tf3y!sE%z!#5k7!tn'3vQ3w!{%&yO6S3{O2S3|!sD'{!u+/zO!s'$!{%$z!u+2!z~8wQ!tS'}!sS&!{#%|Q3}O2S3!#qc$Q3~!xo240O1S41Q18Q40!xo'4!#l}$jQ41!s}&O2Q40!xoN!#CkVu!#Cf942O1S43!tq$2!tq+!#_Y&43!#Cf+42!tqMf4O2S44!zf&2!zf-=f3O2!zcAf0!z[545O1S46!z[145!z[,!sG%!#IG-46O!s'$!z[+!s7$!z[H46Q1G!sy&8!xg$49!z[$49!tf3:!sE%;!z[7!tn+47Q48!z[%4:O6S4<O2S4=!sD'<!u+/;O!s'$!u3$;!u+2!z[748Q!tS'>!sS&!z[$4=Q4>O2S4?!ut&?!xh3@O1S4A!xh$@!xh+@!s}'A!s}&O2Q4@!z[N!xd-2!zf%6!xZ;f!y%$!#I@&f6!#w+16O1O2S4BO2S4C!#8q$4D!s-&Ef5O2S4FQ19f6!s2%G!wa3HO1S4If2!yI0H!yI-!sG$JQ1<f4Q1If3Q4IO2Q4I!yI-I!yI82!yI,2!yI'I!yI$!sy$K!wU%LO2f2Q4L!tf01S4M!sE%N!yI8!tn'4JQ4K!tf&f2O2S4OQ4MO6S4PO2S4Q!sM'P!u5/NO2Q4N!yR%N!u52!yR8KQ!t\'R!sS&!yR%QQ4RO2S4S!u}&!#q51S4TO1S4U!yR$T!yR+T!s}'U!s}&O2Q4T!#5/W!y;04Ef6!xK3VO1S4W!xK2!$2H,!sG%X!v</WO2Q4W!xK-W!xKLW!xK$!sy$Y!vN%Z!xK%Z!tf3[!sE%\!xK8!tn'4XQ4Yf4Q4OQ4[O6S4]O2S4^!sD']!u+/\O2Q4\!xB%\!u+2!xB8YQ!tS'_!sS&!xB%^Q4_O2S4`!ut&`!xB3aO1S4b!xB$a!xB+a!s}'b!s}&O2Q4a!xBMf5O2O3f!$&r'5Q1rO1S4c!$$j3!xa$4FO1S4d!{X%e!xI-F!xI-!sJ$f!vC/dO2S4gQ4d!xL-d!xLLd!xL$!s|$h!vX%i!xL%i!xL3j!sE%!$5D$O1S4l!xO1!tt'4fQ4h!xO&jO6S4mO2S4n!sD'm!u2/kO2S4oQ4k!xR%k!u22!xR8hQ!tY'p!us&q!xU'nQ4pO2S4!$4z$Q4r!xU3sO1S4t!w3$s!xU+s!t$'t!t$&O2Q4s!xUMS4u!}t34EO1S4v!x9%w!x9-E!u}%!$+h$!u|'vO2S4xQ4v!x0-!s:$y!x3Jv!x3$!tB$z!v9%{!x3%{!x33|!sE%}!x3+~!x31!tn,4z!x2&|O6S50O2S51!x2&5!u40}O2S52Q4}!x2%}!u4'53!x5@zQ!t[&54!sV&5!x5&51Q54O2S5!#cf$S57Q5!$5+258O1S59Q18Q5!#bZ%=Q58!t'&59!t'&O2Q58!}gSpB!$0]-G!}k%5:Q!#M;'!x^/!xL7!}_$DO1S5;!vG%!xK75<!xKKf0!vF%=!xB$5=!xB25>!sE%?!xB'5@!xB8Q5;f0!xB%5>O6S5AO2S5B!sC'A!xB-5?O2Q5?!u$$!s2$!u$%C!x?>f0Q!tW'D!sU&E!x>'BQ5DO2S5!#`z$S5GQ5F!x>3HO1S5I!x>$H!x>+H!x>'I!t'&O2Q5H!x>X!#v$-!x>$J!x>91Rf0!}m$5K!xG6!x?'1If3f!{z$Lf0!xG+!s8%M!xFHf0!}j$!y<$N!vV%O!xN%O!xN3P!sE%Q!xN+R!xN;Q5N!xO&PO6S5SO2S5T!sD'S!xO/QO2Q5Q!xO%Q!u0'U!}g?5NQ!tX'V!sU%W!xN'TQ5VO2S5X!xN&YQ5X!xN3ZO1S5[!xN$!#^\'5!#^\&5[!t&&O2Q5!#^\J0!xN6!#<S$sO1S5\!#<S2!#<A6!#7-&!#<-<!#;+9f0!#;'05]O2S5!#@T&5!#@T%!#:yH!#:^'5^!#:^$5_!tU%5!$0Y1S5`O1S5a!vd$`!vd+`!vd'a!#:^+5`!|4M!#:[3!zS$b!{l%c!{lBQ5bO2S5dQ5b!v^,!s:%e!#57H5bQ!{h'f!{h%f!{h3g!sE%h!{h+i!{hEgO6S5jO2S5k!sD'j!u,/hO2S5lQ5h!{k%h!u,+m!{lC!t\&n!sV&o!x+'kQ5nO2S5p!{m&qQ5p!x/3rO1S5s!x/$r!x/+r!t''s!t'&O2Q5r!#5=PS5t!#:X5!{p$u!#5@+!{p=Q15!#?$$5v!{yC!#E%C!#:O&w!x=%w!x=3x!sE%y!x=&!|o8Q5v!#:L'xO6S5zO2S5{!sC'z!x9/yO2Q5y!x6%y!#DqDf0Q!tQ'|!sR&!x/%{Q5|O2S5!#AT$Q5}!x+3~O1S60!x+$~!x++~!x+&6!s}'O2Q5~!}5N!x$+!#:B-sO1S6!#x^3!#:3/!vH,!v'%!#:&3!wvHf0Q!#Dc%62!wv$62!wv26!$#t$64!wvB!#Da'63O6S65O2S66!sD&65!ww-64O2Q64!tz$64!tz1!#DZ9!tR'7!#jb,66Q67O2S68!wv%6!#Cp1S69O1S6:Q18Q69!wv'69!wv':!s|&O2Q69!wvJ0!wv5!#Zg$YQ1s!v$'\Q!#]j+6!t,$1O6S6;O2S6<f4O2S6=!s^$!}J/wQ1=Q3NQ4v!#9r+~!w1D4|O6S6>O2S6?!w1'>!x}&!#Hb$S6@!#He-!w-6!#HG'6?!#HG$6A!vo&A!vo3BO1S6C!vo$B!vo+B!vo'C!#HD+6B!voW2!vo<5u!#ay$1!#c5261Q5u!y2%!$#P$6D!z}3EO6S6FO2S6G!wC%H!wC91!#uO$!#9F-v!#I61S6If5O!#I=-6J!ws5f0Q!w;Lf0!w:&K!w:&!#~l1S6LO1S6M!w:$L!w:+L!w:'M!w:-L!#3{V!w:16G!y\'F!{'-!#3/$1Q6!$%f$6NO2Q6NO6S6OO2S6P!vu%Q!vu6!v=4f0!zJI!wP+!{C%R!w=$!vH%!#`#%6!#`#26TO1S6U!vH$!#`#'6!#`#&6U!vH-!#`#1S6V!vKU>Q6!$]n%6W!uw%X!yn8f0!y@&Y!y@4!w9%R!yD$S6Z!uZ$!v<,!tc>0!tc>PQ6NO2S6[!tc%\!tc8!sS'!$Zf$S6]!tJ%!tv$^!tv,6Y!tT10!v9LG!#@b&u!yL+_O2S6`!td%a!td6!tG/!tp,Z!#V`$6b!tp-c!yP93Nf0!~[3dO1S6e!y&$d!y&+d!y&'e!y&-d!|Lc>Q6!#b>$S6f!$%s$!uY@!u<:f!ss+R!{V&gf5O2S6h!wN1S6iO1S6j!uQ$i!uQ+i!uQ'j!uQ-i!uQc=Q6WQ61O2S6k!uQ9f0!uPD!uN'!$&q$!x=$6!$O826lO1S6m!uK$!$pB'6!$pB&6m!uK-!$pB26n!|=U=Q6[!uN&o!wy:!sM&]!z9$!wP%p!ua+f0Q!tE0!|-D!#QW$qO1S6q!#QW3wQ!t%-!tG'b!tG+Q6!$hFI!#Ns6!#RH&!#Nh66r!s_'!#Mn8f0!#Mm06sO2S6!$#d&6s!t$&!#Mc56u!xx7!#MH&6t!#MH$6v!|E&wQ6v!xD3xO1S6y!y#$x!y#+x!y#'y!#MH+6x!{LM!x6%z!#MH/2Q!#k_4!xn%4y!#>3$!w`-53!s9-!{M557!sE%9Q56f5O!#~|1S6{O1S6|!uK${!uK+{!uK'|!{L-{!}qN!xo@Q15Q4CO1S6}!xx<!xuAQ6}!xv2~O2S7!$JN&6~!xv<!xs?70!xs%7!$sb$Q7!uL2S72O1S73Q18Q72!vK'7!$'+&73!xp,72!xpQ!xm215!$|+$!xq75<!yI$74!}V31!#W'6!#Hl/7!s_$!#Lw&75!#Hl/!#>/-!yh@!vK&6!#8b$77!#6B+19Q77!y{678O1S79!vV$!#jA'7!#jA&7!#jA,7!#jAMS7:Q!|G21Q1<Q!#Q_'7:!zFDf6O1!#4<<7;!u{'!#[~B!#Vf%7<O2f2Q7<!tx-000S7=!sE%>!#Qn%S7?!wx9!t`%!#Vm&7=O6S7@O2S7A!w{'@!#Qt,7>O2Q7>!u+$!s2$!u+%B!x%6!#Vp,!t['C!sU&D!x@'AQ7CO2S7E!#5Z$7FQ7E!w93GO1S7H!x8$G!x8+!#B@&7H!t'&O2Q7G!{hX!#Vw&!#oK-!{d+!{Z+5@!{p$C!zf;E!sE$G!#5P'F!zS7IO1S7J!uA$I!uA+I!uA'J!#lV+7I!uAM!z00!yVM!y-+K!yW%K!yW3L!sE%!$GA$!#XG2!{674OQ7LO6S7NO2S7!$K;&7N!yU/MO2Q7M!yU%M!#5w<!#XL'1<Q!tW'P!sS&!yP%OQ7PO2S7!#m/$Q7Q!w23RO1S7S!w2$R!w2+R!w2'S!s}&O2Q7R!yM`18!#@a$7T!yU?!#zcD!#g,%7U!wU%U!wU3V!sE%W!wU+!#7$<!#:F&7VO6S7XO2S7Y!wT'!$/?-7WO2Q7!$/?$!s2$!#7/=!#g'-!tZ'Z!#R#%!#7G'YQ7ZO2S7[!#7G0[!{r7\O1S7]!wf$\!wf+\!wf']!t3&O2Q7\!{rXK!#6|BLf0O6S7^O!#tn,7_!wvH!$G1%O1S7`!wu%`!wu3!%$m$7!|u,c!|OIaO6S7dO2S7e!wy'd!wy/bO2Q7!#9+$7b!u+'f!|QC!t\&g!sU%h!wv'eQ7gO2S7i!#6}%jQ7!#MD1S7kO1S7l!wn$k!wn+k!wn'l!t&&O2Q7k!wnJ!#tj%S7m!#7$2J!|Q35KQ19Q5M!zS-5R!s9$U!#7/:W!sE$Y!#7/'X!z;7nO1S7o!uK$n!uK+n!uK'o!#w7+7n!uKM!z;,!#sQ%CO1S7p!$9a1!xg7!xI%pO2Q7p!#>O+!s7$!#3EG7p!y}+q!zN%q!zN3r!sE%s!#7tOrO6S7tO2S7u!zK't!u$/sO2Q7s!zK%s!u$2!zI;!tW&v!sS&!zG%uQ7vO2S7w!up&!$t31S7xO1S7y!ww$!#Lw'7!#Lw&7y!s}&O2Q7!#LwQ!#7t2p!zA4c!y]$e!zA/i!s9$m!zA;o!sE$q!zA+p!zA7zO1S7{!uH$!$t8'7!$t8&7{!#IO,!$t8N!|b22Q!#Sp4!uG%6r!uG46u!uG@6w!uG'6v!uG7|O1S7}!uG$!$tg'7!$tg&7}!uG-!$tgM!|b04B!|ZK4BO2Q4B!|Z,4BO2S7~!|]I4B!|]'80O2S81f2Q8!#_C282!sH%3!sR+4!|cH82O6S85O2S8!#M,&8!#r~-83O2Q83!u1$!s2$!u1$87!|fB!t]'8!sV&!#=&&86Q88O2S8!$sV$S8;Q8!$sY28<O1S8=Q18Q8<!x%'8<!t'&8=!t'&O2Q8<!ws?S8>!vC0!#85$8!$^q&0S8@!#P|0!s6&!#MZ0!zd/7;!zQ-7?!s9$B!zd:7D!sE$F!zd'7E!zd68AO1S8B!ua$A!ua+A!ua'B!#Jl+8A!zdN8!$aM2!#D<4!#:i$7_!uG/!uZ%f!uG;h!sE$j!uG+i!uG7CO1S8D!uG$C!uG+C!uG'D!#=6+8C!uGJ0!uG0S8E!#5r+8EQ1RQ1p!$YE$!$TQ2!$TE/Y!s/'?f7!$TN17O1O2S8F!}S'!zW%G!|>,7!|>%5Q1If4Q!sO$8F!~',8FO2S8Hf6O!#;f63!~/,3!~/&8!$v#&S8IO2f3Q8I!~+3J!sE%K!sO+L!uB1YQ!to<f3O2S8MQ8JO6S8NO2S8!#Lk&8N!u>/KO2Q8K!~8%K!u>+P!u>/!~<;!tm&Q!sZ&RQ!#HC'8OQ8QO2S8!#rx$S8T!sv%9Q8Sf6!yF5UO1S8V!yF$U!yF+U!yF'V!t9&O2Q8U!yFN!#7M&f0Q8H!u7&8LQ8P!uO68RQ8TQ8!#tp28WO1S8X!th$W!th+W!th'X!th-W!thMf6!$PU$g00:AS8Y!t[$9Q7~!#4J$ZO!#;c&8ZQ8ZO3eQ81!{@5!yw0!#O:$!#Y%$!yv%!{E18!{E%[!ya+\!z'3]!s>%^!sH+_!z'3!|J+8Q8[!|61`!zE,8!zE%6Q1I!%dM%8aQ8]O6S8bO2S8c!zE'b!sM,Q8^O2Q8^!zE%!s2$[O2S8df7!zEE!u/&e!sZ&f!zE-cQ8eO2S8!#oG$S8h!sv%9Q8gf7!zE5iO1S8j!x[$!#qv'8!#qv&8j!t9&O2Q8!#qv?!z7+Q8_Q8d!z+7fQ8hQ8g!tO3kO1S8l!tO$!#LF'8!#LF&8l!tO-!#LF?f7!$WM&!#41-f!$1$$8m!xP+n!yk5!#6,2!xd-9!yi29!yi%oO2S8!$;h%8!%bZ%8r!x~,9!x~%7Q1I!$cc%8sf5O6S8tO2S8!#I;&8t!sL,!u$&5f!%3X$8vO2S8wQ8!$N0$8vO2Q!tE%xf8!y6C!sj'y!sY&z!y5-uQ8yO2S8{!u+&|f8O2S8}!y8${!s3%~!|6290O1S91Q18Q9!$ol'9!$ol&9!#I6$1O2Q90!y:Hf0Q8x!y97zQ8|Q8!$UF292O1S93!tM$2!tM+!#kB&93!tM,!#kA?f8!y8&!#4''!#9L/!~,78af4O6S94O2S9!$lz&94!}{-!#48%f4!w8$96O2S97Q9!$ns$96!~4&f7O2S98!#5:'98Q98O3e!w{0!si&9!~2%9:!zg5!vK/!#}8'!#=z1:!zp2:!zp$9;O2S9!$+X%9=!s-&>!ui,:!ui%8Q1If7f!u=$?f!u<$S9@!tr,6!tr%AO2S9!#Hk$S9Cf9O2S9DQ19Q9B!s3%E!x13FO1S9G!x1$F!x1+F!x1'G!t#%O2Q9F!#3^:!ur19CQ9!%db29HO1S9I!t3$!$T,'9!$T,&9I!t3,!$T+1f9!$ci,1Q1iQ8{O1S9!#XU3!tR%9DO1S9K!t6$!s1$L!t9&D!t9'K!t9,!$7o-100S9M!uI/f0!sl$CO1S9NO2S9O!so$!#De%f0!w7'PO2S9QQ9C!ui1!u/%!#DN%9R!u6-uO1S9SQ!s:,8!uJ&!#G6,!tY1!uP$@O1S9Uf0O2S9V!tY/Q9U!tZ'WO2S9X!tZ11!tZ3Y!tF-!tZ$ZQ!s:,iQ8|O1S9[!v~5f0Q!vm-9P!va3000!u'09U!v_$!u-$\O2S9]Q!tj:S9^!#gX4!tV%_!xV:!w]$`!$C3$!xM/`!v%'a!xP6Q!t62!#3p&8!#T1&9[!#7F%9bO2S9c!#7v$!$|>1KQ9`Q!y%%df0!uz5!t3+2!vs-rO1S9e!uC39d!tP&9CQ9aO2f9!u+7!zS1!vj%fQ!z2:S9g!vj2!|:59O!~o$Q!sV%h!x5A1iQ9>O1S9i!tI&j!z;1i!w8'kO2!z8Bl!t`'SQ!s2+!#R54!yQ%9N!#AQ$9X!tt%m!}f6nQ!uc418!w2&o!|[-n!uG1<!|S%p!w?'AO2S9q!vl:r!vl3!#Ql39VQ!tl6!tA2!{q$>!#8?$sQ!t<:!vH,t!t<'ZQ!s2+18Q8qO1S9!$Sv39]!tP8!u25!z?5fQ!xnD!u2%=!u2%v!u2;S9w!u5,x!xK,!s2+!wX/!tK&p!xO$q!se%y!tU4S9zQ!s|,!u|-pO1S9{!su4sQ!sk6!u|6!v^-9z!ub7<!ub%|!wnC!sw&8!uP5v!tYJ{!tY?!#>X$}!yDE~!tW,9~!sc&8oO2S:!t_%!#Gy<!#@/0;!#@/1;!u~$:1O!#Ms-:!%}S+f;!#@%$9Q1If8f7O2S:3f7!#W+$!#?~&7!~|$:4O2S:!&#e$S:6Q!s6%7f:!~D%:6f:O2!zD:f0Q:7Q:!%$51f:!#Db/9y!#CI+yQ9yO3e!s@'D!s@,DQ9DO3ei231bn0112301!#?O$pB2123Q9{g01XkS:8f9!vb&9O6Q9ug01ZKS::Q!#J{&:;O6Q9{Q!sF%og01[kS:<Q!#K;&:=!s^$Q!sN%Zg01]KS:>Q8rQ8tO2S:?O6Q9eg01^l!s[,@O6Q9Sg01`LS:A!sS,B!t3$Q!s{%TQ::!#JM':CO6Q9_!s9$!#JX%:D!tA$Q!t1&Q!s|%Jg01amS:E!sa,FO6Q9[Q:E!sa,G!tO$Q!t?$1=Q8}Q9bO2g01cMS:HQ8|f8Q9bO3O6!}A$}O1S:Ig01dkS:J!sE$O2O6Q1i!sB&Kg01fLS:L!sB,9TQ!u'+!tx$JQ!tX+GO!#G}3:KQ:I!#=~$8}!yn&:K!#Jx'8}!#6w=9[Q9_O2Q9cQ8!#jq00!#K:$e!#:1+1!#?O7EO1S:M!~u$!s1$N!#?X%E!tX'M!#E#+!$0f00S:OQ!#E#4BO1S:PO2S:Q!so$BQ9!s4$R!#G\3!#3q59Z!tu,!t+/!#D@%BQ9WO2S:S!sr11!sr9!#Gj5f0Q!uX-!#Cj$E!#8k:9]Q!t8:S:T!#;}C!v~&!v,$U!#CO'!vu+!#FR&:V!vx6Q!t-2!#CO'!$@q&9J!#CO%:!v-$X!#CO9:UQ!wQ%Yf0!u_5!t3+2!#<-;:Y!tH&9BQ:V!#CG&E!zP;9fQ!xV:S:Z!vP3!zP4:QQ19Q:R!sV%[!w`?j!x}'kO2!xzG!#Bd::P!#7F%S!tC%\!{K6]Q!u25!#;X,:]!tf-p!tf'AO2S:^!v%:_!{\>!{V+!tZ6!t7-sQ!t+:!#>K=!{<,!t%6!tc5!#B'6!w\Av!tc;S:`!#=d':a!wZ,!s2+!#As::^!se%b!tE4S:cQ!s|,!#?V5!vG,!sc5!ud6!vF-:c!uJ-|!w/J!#A[7!tII{!tI:}!tICS:d!tL,:dQ!#AE?:5!#?{%e!#?{'5!#?{AeQ:!&Eb1!#?{1:b!#?a':bQ:b!#?{,E!#?{+EQ9EO3e!#?v9!#?G%!#?/&!#?W'Q!#?G1!#>+1!#=Y%!#>r-C!sN7!#<j&!#>1,~Q:WO2Q:HQ8{f8Q:W!#>+'~O1S:fQ:J!#bn%!#>#%!s=$gQ:L!s=,!t>+!t-&!#6w2gQ:f!#=j%!$u6&:g!#=j+~!~7;1KQ9JQ9TO2Q:X!#bn0!#=j+!vh8!tP2!#c`'9!$Jn$>Q1>Q95Q9!|^$!$~H$S:i!#kh&:h!#kh1!|q$jO1S:kQ18Q:j!#]l&:j!uF'k!#an$O2Q:!%}51!uF0!tX/:iQ:h!t43lO1S:m!t4$!$]I':!$]I&:m!t4,!$]H1!#k>$!v+E8!#R~$!#wnB8Mf3O6S:nO2S:o!sG&:n!#wd-mO2S:pQ8m!#j8$m!#wg&:q!#wgD!#l~%:r!sY&s!w],:oQ:rO2S:t!w]&u!#wf&:t!#wf1!vO$vO1S:w!vO$v!vO+v!vO'wf!$w<&:!$[S1!wk;8nQ:!&%E6:sQ:uQ:t!tN3xO1S:y!tN$!$6H':!$6H&:y!tN,!$6G?!#w=$e!#}O18I!vE%!%_X&S:{!#5'=!x@,!#oi68!%E0$IQ8o!st+|O6S:}O2S:~!xQ'}!#oq4Q:!%AR$;0O2Q;!$~T$!s2$8oO2S;1!#ooD!sh+!sZ'3!x^-~Q;2O2S;!$~P$S;5f8O2S;6Q19Q;4!s3%7!vL1S;8O1S;9Q18Q;!$W5';!$W5&;9!t?&O2Q;8!xeHf0Q;1!u;6;3Q;5Q;4!tN3:O1S;;!tN$:!tN+:!tN';!tN-:!xe@!#orVQ8\O6S;!vK$!%]Q&;<!#os4Q8\!w<%>O2Q;!$Vb$!s2$!#oq';?!#:7';?Q;?!#oq1!sg+@!#or$;A!z<5!vL/!#or1!#o>79?!zE&9!%`8&S;BO6O2S;C!tG,;B!s@%DO2S;!$Ws%;Ff9O2S;G!y/$E!s3%!#mX1S;IO1S;J!w_$!$Ui';!$Ui&;J!t$&O2Q;I!#7MEf0Q;FQ;!$Y:2;KO1S;L!t4$!%|^';!%|^&;L!t4-!$|p1f!#oI3;4O1S;!&A%4!tS$;GO1S;N!t7$!s1$O!t:&!$ZN&;N!t:-!$ZN1S;P!uK/!#QI$;FO1S;QO2S;R!sp$!#r[%f0!w;+SO2S;TQ;F!u17!#BK%;U!u8,:~O1S;VQ!s:,8!uL&W!uL,!tZ1!uR$CO1S;Xf0O2S;Y!tZ/Q;X!t[+ZO2S;[!t[B\!tG,!t[%]Q!s:,iQ;5O1S;!%yd4Kf0Q!vp-;S!vc6!u+0;X!uR$!u/$_O2S;`Q!tj:S;a!#N428!tV&b!xY:!w_$c!#R{&!xP,c!v&+d!tn7!t72!#3K&;5!sf'^!#6|'eO2S;f!#R}9;cQ!y,%gf0!t410!t4/!#R}<;g!tI'FQ;d!#R}%!vm?f0Q!vd%hQ!z,:S;i!vd2!|75;R!~n$T!sV%j!x/A9i!tA&k!z-09i!w&+lO2!z'Bm!tY'VQ!s2+!#SY7;X!vp$!tm$[!tm%n!}[6oQ!u\4!#Oh-;o!u8,!#SY$;FQ!#5o$p!vS:q!vS3W!vS4YQ!tZ6!t7-sQ!t+:!u~,r!t+']Q!s2+!#Sh4;`!t88!tr4!yf6hQ!x=@9v!tr;S;s!tu,!#p`'<Q!s2+!#Sh:;p!se%u!wm6vQ!s|,!sm'!#Sh6!sc6!ud6!vF-;v!uJ-|!w>C!sg&!#Sh7!tII{!tI:}!xaEw!tL,;wQ!#n/H!#mY7:!$Dx&:1!#>D'x!#ma/Q;!%G<$;yO2S;!#G#$S;{Q!s6%|!#Te&;{!#Te1!#C[2|Q;!${<1!#Te1;u!#A:+uQ;u!#Te+;G!s@,GQ;G!#Teb;]Q!#m%$:}O2S;}!#TH,;VQ!#lo$!sA%~!sd-;WQ::!#GL'<0O6Q;bQ::Q!#GW&<1!t&%!sw1MQ:E!s\,2O6Q;^Q:E!s\,3!tE%!t:$1=Q;6Q;e!#U_$;5f8Q;e!#U_&;6O1S<4Q:J!s@$!#U_&!s=%5Q:L!s=,;WQ!to'!td%MQ!tI'!t>$!#5w1<5Q<4!#;5%!&sE&<5!#Gb,6!#7q=;^Q;bO2Q;fQ;!&tP1!#l\0;VQ!#<_8HO1S<!uY%!s1$7!tY&!$3p&<6!#B:,!#E?2<8Q!#B:4EO1S<9O2S<:!sp$EQ;SO2S<;!#Dq3!~16;]!tv,!t+/!#AR%EQ;ZO2S<<!srH!#D~5f0Q!uY-!#@{$H!w#;;`Q!t8:S<=!#9UC!w#&!v,$>!#@`'!vv+>!#<\&<?!tS7!t/2!#@`'4!#@`&M!#@`&<@O2S<A!#@`9<>Q!wS%Bf0!t410!t4/!#@`<<B!tI'EQ<?!#@`&!vR=hQ!xX:S<C!vR3!zS4<:Q19Q<;!sV%D!t6?k!y#'lO2!x|G!#@+:<9!#6C$<<!tC%E!{M6FQ!u24!#<+-<FQ!#@+2E!#@+$<G!v%:H!{^>!{X+!tZ6!t7-sQ!t+:!#<U=!{>,!t%6!tc4!#?u7!w\@9v!tc;S<I!#<1'<J!wZ,!s2+!#?u:<G!se%K!w^6LQ!s|,!#=p5!vG,K!udG!vF-<L!uJ-|!w/J!#?u7!tII{!tI:}!tICS<M!tL,<M!#?u@;z!#>x$<N!#>x'z!#>x@<NQ;!$m@1!#>x1<K!#>^'<KQ<K!#>x,H!#>x+HQ;H!#>xe!#>m2!#>b2!#<f$!#>D4!#<n$!#=~,7Q<@!#=~%4f8Q<@!#=~'7O1S<OQ:J!#_]%!#=~%!s=$PQ:L!s=,!t>+!t-&!#6w2PQ<!#S]&!#\<&<P!#=n,7!|S;1KQ;MQ;WO2Q<A!#_]3!#l`V;A!t+$>Q1>Q;=Q;@O2S<!%-c$S<R!#l`&<Q!$YJ5<SO1S<TQ18Q<!'$d'<!'$d&<T!#^]%O2Q<S!uG>!tY/<RQ<!%0$2<UO1S<V!t5$!$ax'<!$ax&<V!t5-!$ax1!#lbJ:{!{l&!#lbBQ8IO6S<WO2S<X!sH&<W!#lc,:zO2Q:!&H@$!s2$8FO2S<Y!#l`D!#iB&<Z!sZ&[!w^,<XQ<ZO2S<!&~2%<]!#la&<\f!$eI4<^O1S<_!vO$^!vO+^!vO'_!t9&O2Q<^!sa1!wl;:{Q<Y!u66<[Q<]Q<!&H92<`O1S<a!tO$!%uP'<!%uP&<a!tO-!%uP?!#lc%!#qjD4Q19Q87!$o>989!sE$!$r9%9Q8:!$o>5<bO1S<c!u&$!'#L'<!'#L&<c!$tB+<b!vSC8>f5!u0=7TQ:8f5Q1pO2S<dO6Q5JQ::Q!'B{&<eO6Q5:g01gmS<f!s>,gO6Q6qg01iM!se+hO6Q4cg01jn!sO,iO6Q7TQ!t&$61Q:<Q!'Cw&<j!t=%!t2%ug01lO!sC,k!tG$Q!t7&Q!t'$5\g01mo!sK,l!t@$Q!t3$1=Q6\!%jT$:HQ6[f4Q61!#6-$=Q6X!s@,W!s@->Q6a!sr$g01oPS<mQ6`f4Q1<!sE+HQ6_O2Q<mQ6Gf4Q6_!s@+QQ6N!s@&Pf4Q6N!s@+!$[2$!s@$<!st-Y!st$OO2g020nS<n!sy&O!sE'19Q1sf4O2S<oQ6FO2Q<n!s8$Q6F!sJ'<oQ6;!s@/;!#8b&<oO1S<pQ:J!sl&O6Q1G!s=&qg022MS<r!sB-5!sB&sg023nS<t!sB,61Q!we%uQ!wP%\Q!w3$!#7`/RQ<p!&P&0<!#yt&<sQ!%g'+<pO!s'$6O!$EE%<!%1S8!&Oz5<pQ<q!#4:$uO2f1Q<u!{I-000S<v!sE%!%/d$O!%1S0!t^/<q!%lw$<vO6S<xO2S<y!sD'x!t|/wO!s'$6O!s2'!%1OA<qQ!tS'z!sS&!#6$$yQ<zO2S<!$B`$Q<!#X&1S<|O1S<}!x&$!%+d'<!$WY&<}!s}&O2Q<!%+dZ6!&y:$6k!w506!&Lt'6o!uP96_!%t-%fQ6!&F12<~O1S=0!u,$!%zk'<!$+[&=0!%f5%O2Q<!%zkM!z7$!#U^%!%SX:!%8i%GO1S=1f2O2S=!z;-4!#;n%f!&>c-=1O2S=!s-$!z=+=1!z=82!z=,!%/3&=1Q1G!t?&!$gQ$=5O2f2Q=!'Qa2=!$@c$=7!zE7!th-=4!%/0$=6O6S=8O2S=9!zD&=8!u-/7O2Q=!$N0$!s2%1!zDA=4Q!tR':!sS&!zD$=9Q=:O2S=!#wi$Q=!&zw1S=<O1S==Q18Q=!%/#'=!%/#&==!s}&O2Q=<!x=J!%=f4f6O!ww&>!v8+f6!#@f+!%400!sV%O2!s/'6O2S=!&?L$S=@!sE+S=A!x5I!sW%Q1G!s^%O1S=BO2S=Cf2Q=!$iH2=D!sH%!#zh$O1S=F!x;/!u+4!s{$!xC&DO6S=GO2S=!&VP&=G!xC/EO2Q=EO6S=IO2S=J!s8$S=K!uI-L!xS?!t;%Q!tq'M!s^-N!x^'HQ=MO2S=O!vN&PQ=O!xa3QO1S=!|[$=Q!xa+Q!xa'R!t/&O2Q=Q!xa?S=!&ah0!%4b$=!$H+&!&2n+!~'%!#Q'0!}q7!xy0!}l^!%Z~%=!%Ov$=!%Ov2=!%NB$=W!}c?Q!%Z{0=VO6S=XO2S=!%Ov&=!%Ov-=WO2Q=!%Ov$!s2%!}gAf0Q!tU'Z!}f0YQ=ZO2S=!%%y$Q=[!w:3\O1S=]!x'$!%Oc'=!%Oc&=]!s}&O2Q=\!}fN=!$O?2!'`a&!w|1!%P%/GQ!%Oh/!wdHf0!}>0^!wh%^!wh3!'fF$=`!whF!}91_O6S=aO2S=b!wm'a!wm/`O2Q=!&xT$=`!&2`D!}$'!t^&c!&2d,=bQ=cO2S=d!wp&!'Ho2=eO1S=f!wp$e!wp+e!wp'f!s|&O2Q=e!wp]!#Y+$Yf!&k]+!'ea%!&&b'!x7$O!s/+6S=gO2S=hf4O2S=i!si$!}O/>Q!&2o$!#7,+!s>%F!wL3!#5A$jQ=I!#5-$2!sY3!vq/!#4P+j!#4P%!'i5%=!'i52=lO1S=m!vV$!$AN'=!$AN&=m!#4M,l!vVW2!vV@Gf5O1!&2R9!{z'!sJ$!y$%nO2f1Q=n!{#3oO6S=pO2S=q!w-%r!w-91>Q19Q=?!#Ow$<!vb-S=s!w@5f0!w4Qf0!w3&!$B@$Q=!$@b2=uO1S=v!w3$u!w3+u!w3'v!w3-u!w3dQ=q!}K'pQ!&2D4=o!vr%wO2Q=wO6S=xO2S=y!v_%z!v_6!vA4f0!zGM19Q=H!w>$!vA%!#Hv%=!#Hv2=|O1S=}!vA$!#Hv'=!#Hv&=}!vA-!#Hv1S=!%1M0!vDH>Q=!$Kl%>0!up$>1!yQ8f0!yA,>!}[59Q=J!uS%!v-0=~!w~U>Q=yQ=wO2S>3!t`%4!t`8!tC$@!{0%!th+5!th,>!tM2!v/Mq!#75+5O!y?+>6O2S>7!ta%8!ta6!tK/!tm&K!tm29!y89!&205>:O1S>;Q18Q>!$D6'>!$D6&>;!xu,>!$D600!w8W>!#Jh$S><f!&,55!uR2!u<:!#jp$=Of5O2S>!&`M01S>>O1S>?!uF$>!uF+>!uF'?!uF->!~Xc=Q>0!#:#'S>@!uJ9f0!uID!uG$P!x2$>!'F91S>AO1S>B!uG$!%QV'>!%QV&>B!uG-!&E62>C!uJX3!uJ-D!wn:19Q=A!wH%E!uU+f0Q!tA0!{pAR!t5&f!t7$F!sl$!$O}=f7!#:q+!%Ot018!%PN$!s/'!#H''!s?'S>G!#gE-!%P$@!s[%Q1G!sb%O1S>HO2f3Q>H!|I3!#gv$>J!#Mj&>KQ!#i\0!u&4!s{$!#i_$>IO6S>LO2S>M!sL&>L!uL->JO2Q>J!uD$!s2$!uD,N!#icC!t6$Q!to'O!sb-!$FC$>!}C$MQ>OO2S>!#nK%>R!#ik&>Q!#ik5>SO1S>T!zG$!#nK'>!#nK&>T!t=&O2Q>S!|hN1!#uG+>!'hJ&>KQ>!'d%6>PQ>RQ>!#n~2>UO1S>V!th$!#n~'>!#n~&>V!th-!%QxM!#j:$!#vj'>!$d1+>EQ>EO3eQ=C!zt5!%P#B8!$Rg$G!%O{$O1S>W!yn3X!s>%Y!yn+Z!yn38!yn,!st,!$Sa$>XO6S>[O2S>\!yn'[Q!$Sa+>YO2Q>Y!yn%Y!yn%!%QV$>]!%OWC!t6$Q!to'^!sb-_!yn-\Q>^O2S>!&CE%>a!#u;&>`!$bu5>bO1S>c!x+$!#m-'>!#m-&>c!t=&O2Q>!#m-C!y=&ZQ>]!yU7_Q>aQ>!%w@2>dO1S>e!tO$!&FS'>!&FS&>e!tO-!&FS?!%O_'!%OAGf9!x2,9!x2%9O1f7Q!%N_%>fO2S>g!x1'fQ!$^B$!%NG018!%Oo%>h!$]ZC!t-%!$y^$>i!sa-j!x%-gQ>iO2S>!#L4$S>lf8O2S>m!x+$k!s3%!#J42>oO1S>p!v^$!'G?'>!'G?&>p!$jF'>o!x-Hf0Q>h!x,7jQ>lQ>k!tM3qO1S>r!tM$!'FY'>!#B:&>r!tM,!'FX?!$]_?!}#>f4O6S>sO2S>!&CI&>s!|~%!%N>1!|;'f7O2S>!$C;+>uQ>u!$]O0!t,%!#es$>v!|u-w!yp5!vB/!$]V0f:!u+,:!u+%:O1f8Q!%Mh'>x!t@,:O1!%+J&S>!&gs$S>zf9O2S>{!xn$y!s3%!+862>}O1S>~!wG$}!wG+!%-z&>~!%,H'>}!}h;!u91>zQ>y!t32?0O1S?1Q18Q?!%UP'?!%UP&?!u1+Q?!#Eo0!$v`%!$]F->kO1S?!+H6$!ve4>{O1S?3!uC$!s1$!$Ce%>!%'2&?3!uF,!$r-1S?5!uI/!$B1$>zO1S?6O2S?7!so$z!%/h$?8Q>z!u[1!$2z/?9!u$-gO1S?:Q!s:,8!u<&;!u<,!tK1!s]$xO1S?!%D-$?=!tK&!u<&!%SH&?>O2S??!tZB@!tF-!tZ$AQ!s:,iQ>lO1S?B!vp5f0Q!v_-9P!vS3!%B\2?<!t1$!u-$CO2S?DQ!tj:S?E!#`i3!tV&F!xH:!wO$G!$CS&!x?,!%UJ%S?H!xB6Q!t62!#GL'!#ZX&?B!#6R%?IO2S?J!$CQ9?GQ!xs%Kf0!uz5!t3+!%M[+!#8c$!u?1?!#E7&>zQ?H!$CU%!u$4!zA1!vf%LQ!z-B!tF&!{}5?7Q19Q?8!w;%M!x-A1if:O1!tB&N!z00!sA%!w1'OO2S?P!z4BQ!tc':Q!s2+!#:U$!xP6?<!w#$!t{$?!t{%R!t{G!|+%SQ!t\B!tY';!v>4=Q!t7IQ18!%^B%?T!t<;S?U!uu,V!tB'AQ!s2+!y-:LQ!w`7!ss,!v[@?S!vS$P!tO%W!snAK!tQ+!#>~&?X!sn$!$Y;@f;!#:%+;!#:%$;O1f9Q!%Gh2!s>%7!#9~%?!#G&$S?Z!y\,!sF+S?[O2S?\!$AF&?Z!%/#@?\Q?!'GK1!$AF1?W!#=''?WQ?W!$AF+>{!#=E+{Q>{!$3A:?AQ:>f9Q>fO2S?]O6Q?:Q:A!s8+^O6Q?;Q::!#BI'?_O6Q?F!s9$!#BT%?`O6!xd$!sf$2Q:E!sT,aO6Q?B!s9$!sT'b!t4%!t&$1=Q>mQ?I!$24$>lf8Q?I!$/r&>mO1S?cQ:J!s@$!$AV&!s=%dQ:L!s=,?;Q!tg'!t\%2Q!tI'!t>$!}33dQ?c!#6V%m!#5o&d!#BX+m!#4Q<!sy$FO2Q?JQ>!#ip0!%F31?:Q!#8#8|O1S?!#I6$!s1$!%0y%>!#cS&?e!#=I+!%G=1S?g!#=I5yO1S?hO2S?i!so$y!#=I%j!#?~3!#3%6!'f>,!t+/!#<p%yQ!#<a$k!srH!#@45f0Q!uX-!#<B$|!#4+:?DQ!t8:S?l!#52C!v~&!v,$m!#<#'!vu+m!#7t&n!vx6Q!t-2!#<#'!%vP&?2!#<#&oO2S?p!#<#:mQ!wQ%qf0!u_5!t3+!#<#Aq!tL'yQ?n!#<#&|!zT;?LQ!xZJ!zQ4?iQ19Q?j!w%%r!wa?N!t_'OO2S?s!t>G!#;D?h!#5]%k!tJ%t!tJ?SQ!t?I?!'nK3?=Q!t%AT!t%;S?u!uE3!#:l;!vW6!sd5!#:l>s!t@%v!sn@!#:Y??YQ!#9W$w!#9W'Y!#9WAwQ?Y!un2!#9W1v!#9W+vQ?v!#9W,|!#9W+|Q>|!#9W=!#9M&!#9C&!#7O$!#8}+!#7O$!#8_,nQ?o!#8_%kf8Q?o!#8_'nO1S?xQ:J!#U3%!#8_%!s=$yQ:L!s=,!t6+!t-&!z>3yQ?x!~~&!&Ld&?y!#8O+n!|y;1K!sy$;O2Q?p!#U30!%@pY>!&sk$!#Wv$tQ>vO2S?!$q5%?{!#\y&?z!#\y5?|O1S?}Q18Q?!#uj'?!#5F'}!%?b'?!#ui1!uF0!tX/?{Q?!#Cn1S?~O1S@0!t4$!$>i'?!$>i&@0!t4,!#u+1!%@p[!#hV=f3O6S@1O2S@!$u=&@!#j{%!%@i1!#gj'@3!#hNH!%@q%@!#kh+S@!&kC,@2Q@4O2S@!'VV%@7!#hM&@6f!%@u4@8O1S@9Q18Q@!%;7'@!%;7&@9!%?M'@!%;6HQ8nQ@!'Xb6@5Q@7Q@!'fe2@:O1S@;!tN$!#v#'@!#v#&@;!tN,!%;6@!%@u7>!+u5$@<!#fq&@=!#4H=!#ayE!t$%!#5y'!s?$!t#%>O6S@?O2S@!+7<&@?Q!%A$4@!'V<$@AO2Q@!+93$!s2$!#Im'@B!#bPH!sp+C!sb-D!xu-@Q@CO2S@!%;'%@Ff8O2S@G!xx$E!s3%!#q12@IO1S@J!wS$!%;''@!%;'&@J!tC&O2Q@I!x|Hf0Q@!&n16@DQ@FQ@!%Vl2@KO1S@L!tN$!%;E'@!%;E&@L!tN-!+8}?!#bSZQ>WO6S@MO2S@N!x5'MQ!%A74>W!wC%OO2Q@O!x5%OO!#bj1@P!#9r'@PQ@P!#bj5!so+Q!#bk+@R!zb5Q!#`X01!#bkG!zk,!s?,!t<%SO6O2S@T!tZ,:O1Q@S!v{%S@!+9T$S@Vf9O2S@W!yJ$U!s3%X!wz3YO1S@Z!wz$!+a@'@!+a@&@Z!s}+Q@Y!#8+Ef0Q@VQ@!$A|2@[O1S@\!t4$[!t4+[!t4'\!t4-!$@R1f!#c/3@EO1S@]Q!#Hd7@WO1S@^!t7$!s1$_!t:&!&F^&@^!t:-!&F^00S@`!uK/!#Le$@VO1S@aO2S@b!sp$!+fq%f0!so&S@cO2S@dQ@!';Q0!#ZU0@e!u8-@O1S@fQ!s:,8!uL&g!uL,!tZ1!s]$TO1S@hf0O2S@i!tZ/Q@h!t[+jO2S@k!t[Bl!tG-!t[$mQ!s:,iQ@FO1S@!+X-4Kf0Q!vp-@c!vc6!u+0@h!t1$!u/$oO2S@pQ!tj:S@!%4?218!tV&r!xY:!w_$s!#N?&!xP,s!v&+t!tn7!t72!#3f&@!%>3&@n!#7C'uO2S@v!#NA9@sQ!y,%wf0!t410!t4/!#NA@@!'7b&@VQ@t!#NA%!vq?f0Q!vh%xQ!z1B!tF&!|85@b!~o$d!w=%y!x0A!#`4%!tB%z!z30!sA'!w3&{O2S@|!z7B}!td'fQ!s2+!#N};@h!w$$!t|$!#N}$@~!t|>?SQ!tNB!tK'g!v14iQ!t%AT!t%;SA0!uT+A!t/+mQA!#O4@@xQ!w@7!ss,!#O4E@|!tO%2!sn@!#bgb!#9}+!s?,!x_$A3!#c$3QA!#Cu%SA!%9E%A5!yC,!sG,SA6O2SA!&+$'A!%k'21!#PQ0A7QA!%7r0!#PQ2A2!#=C'A2QA2!#PQ+@!#cD+@WQ@W!#JI:@m!#c&$@?O2SA8O6Q@f!#c&$!s8%9O6Q@gQ::!#Bz'A:O6Q@r!s9$!#C,%A;O6!xl$!sf$]Q:E!sT,<O6Q@n!s9$!sT'=!t4%!t&$1=Q@GQ@u!#QI$@Ff8Q@u!#QI&@GO1SA>Q:J!s@$!#QI&!s=%?Q:L!s=,@gQ!tg'!t\%]Q!tI'!t>$!|r2A?QA>!#6@%!%Pi&A?!#C0,G!#8,>nQ@rO2Q@vQ@!%DO0!#c'1@fQ!#7j8XO1SA@!uY$!s1$A!tY&X!tY'@!#=E,!'qf00SAB!#=E5UO1SA!w7$D!sp$UQ@cO2SAE!#?|3!~x7m!tv,!t+/!#<]%UQ@jO2SAF!sr1!#6wJ!tr$!uY-!#<-$X!w#;@pQ!t8:SAG!#5%C!w#&!v,$H!#;k'!vv+H!#7^&AI!tS7!t/2!#;k'!&&y&@]!#;k&AJO2SAK!#;k9AHQ!wS%Lf0Q!#ES2!t4,!#;k@A!&gJ&@UQAI!#;k&!vV=xQ!x\J!zT4ADQ19QA!%a{$AM!t3?z!y$'{O2SAN!y$G!#;/>AC!#5a%!%cT$AO!tJ>?SQ!t?I!{5/!{/+!t%AT!t%;SAP!uE3!#:x:!vW7!sd5!#:x=AN!t@%Q!sn@!#:x?A4Q!#9[$R!#9['4!#9[ARQA!%3_0!#9[3Q!#9[+QQAQ!#9[,X!#9[+XQ@X!#9[=!#9Q&!#9G&!#7S$!#9%+!#7S$!#8c,HQAJ!#8c%Ef8QAJ!#8c'HO1SASQ:J!#Uh%!#8c%!s=$TQ:L!s=,!t6+!t-&!}\3TQAS!#3$%!%H\&AT!#8S,H!yF;1K!~i$gO2QAK!#Uh0!#c/Y@!&q&,@NQ@QO2SA!#R0%AV!#c/&AU!#c/5AWO1SAXQ18QA!&o@'A!#J6&AX!#T]%O2QA!&o@1!uG0!tY/AVQA!#R'2AYO1SAZ!t5$!#S9'A!#S9&AZ!t5-!#S91!#c1J@!'b7$!$LaIHO6SA[O2SA!$Eq&A[!$La,@<O2Q@<!#X4$!$O#/A]!#c9H!#_o&A^!sb-!$Eq,A\QA^O2SA!$Eq%Aa!#c:&A`!#c:5AbO1SAc!v^$!$Eq'A!$Eq&Ac!t=&O2QA!$EqI@=QA!$Eq6A_QAaQA!$Eq2AdO1SAe!tO$!$Eq'A!$Eq&Ae!tO-!$Eq@!%7NI=FQ19Q=L!$W1$C!u<5=Sf!%67=1=Q>4Q!$ka':HQ>3f!s7+!%3|%>1!sH10!sH2>Q>!'yx%<mQ>7!%4#/=rQ>6!s@%=qf4Q>6!s@+zQ=w!s@&yf4Q=w!s@+i!st+=h!%4#/=rQ=x!%3<$!st$=x!%3z'SQ=p!s@$f5f4Q=p!s?/g!s?-g!s?%TQ:J!&vn$O6Q1GQ1SO1SAfQ<r!s<,5!s<&gQ<t!s<,!#3b-RQ1T!%3A01S!|6'g!$h$-TO!s'$!zy$!|6$TO!$X+6!,Tl6TQA!+iv$AhO2f1QA!&162Ai!sE%j!#iA%!~;/!t^0Af!$mf$AiO6SAkO2SAl!sD'k!t|-AjO!s'$6!s,%!t|1!~%7AfQ!tS'm!sS&!}s%lQAmO2SAn!ul%A!'B$1SAoO1SAp!|<$!$KO'A!$KO&Ap!s}&O2QA!+khJ!%'{/>FQ>@!w-0=!%6_'>D!uI9>6!{T,><Q>!&+62AqO1SAr!u&$!$L+'A!$L+&Ar!$g<%O2QAq!u&M!%3>%!}[;3!'C;$Q:HQ2!wn$!{y%3\Q<mQ2;!s8,2tQ:>!,:#'As!#=e$1YQ3]!#85'Q3]O1Q1G!s-$SAtf!,V083^QAt!xD%uO2f0QA!%:S01O6SAv!vj$:>Q3]Q!s3$6Q1?Q1:Q2:O2g025Pf4f3Q2:!},%;Q:J!'0<$O6Q1Dg026n!s6,8Q1>Q2sQ2aO2SAwO1Q::!s6'!sF,mQ2XO2SAx!sF&!s6%!ur%!ug-2!+%t&2DQ1<f2!|n&!$~;%!,GD%AyO2SAzQAyO6SA{!uC'2sQ!s3$!sr+!&,,&2?!sr-2AO2Q2AO6SA|O2SA}O1SA~!wF&A|!tb%nQ:>!,Aa&!sv,m!wS'P!tj6!,Ms%B0O2SB1QB0O6SB2!tj+mQ!s3$!sr'1!'?K'F!sr/MO2Q1MO6SB3O2SB4O1SB5!tZ&B!w6&GQ!w'$<f!w'/GQ!vx$<f!vx-1GQ2sO1SB6g028OSB7!yy'!sC&mO1SB8QB7!ua/5!s[&9g02:0SB:!s[/5!s[&;QB:!s[/!#6]1M!#Pm&1>QB!#[?$QB5!#6;1B0!#5Q3!w$+B;!v4%!vg&O2SB<QB!s{$8QB!%8x%!#517!,Og$!$;c&B8!w^&O2SB=O1!se$!,4C%>QB!%GR%B!$l{2B>O1SB?!sT$!$oD'B!$oD&B?!s{+QB!$oDJ!%AS22A!vB-A!+<j%A~!vB2A!+>l4!|0+B9!vB%!{o&O2SB@QAy!vB&@!vBD!+[G&B6!|f&O2SBA!vB&A!vB+!+5l%B!$o\2BBO1SBC!sT$!+5l'B!+5l&BC!s{+QBB!vBMf3!#[l%QQ10g02;RSBDQ1:f2f1f0O4Q19QBDf4!s6'!sV&i242cppB0124i251e!s1$5i263src!s3$6i271l!s1$7i281s!s1$8o").
Qed.
#[local] Hint Rewrite uw_core_len : lendb.

(** the leave's pieces, in inf_leave_h's text *)
Definition lv_in (w : iw) : Z := let w := RESTORE w in wrap32 (ir_in (w_r w) - ic_avail_in (w_c w)).
Definition lv_out (w : iw) : Z := let w := RESTORE w in wrap32 (ir_out (w_r w) - ic_avail_out (w_c w)).
Definition lv_pre (w : iw) : inflate_state * icall :=
  let w := RESTORE w in
  let s := w_s w in let c := w_c w in let r := w_r w in
  let in_ := wrap32 (ir_in r - ic_avail_in c) in
  let out := wrap32 (ir_out r - ic_avail_out c) in
  let c := icset_total_in c (wrap64 (ic_total_in c + in_)) in
  let c := icset_total_out c (wrap64 (ic_total_out c + out)) in
  let s := iset_total s (wrap64 (is_total s + out)) in
  let '(s, c) :=
    if negb (Z.land (is_wrap s) 4 =? 0) && negb (out =? 0) then
      let v := UPDATE_CHECK_bytes s (is_check s)
                 (arr_slice (ic_outbuf c) (ic_next_out c - out) out) in
      (iset_check s v, icset_adler c v)
    else (s, c) in
  let c := icset_data_type c
             (is_bits s + (if negb (is_last s =? 0) then 64 else 0) +
              (if is_mode s =? TYPE then 128 else 0) +
              (if (is_mode s =? LEN_) || (is_mode s =? COPY_) then 256 else 0)) in
  (s, c).
Definition lv_need (flush : Z) (w : iw) : bool :=
  let s := fst (lv_pre w) in
  negb (is_wsize s =? 0) || (negb (lv_out w =? 0) && (is_mode s <? BAD) && ((is_mode s <? CHECK) || negb (flush =? Z_FINISH))).
Definition lv_ret (flush : Z) (w : iw) : Z :=
  if (((lv_in w =? 0) && (lv_out w =? 0)) || (flush =? Z_FINISH)) && (ir_ret (w_r w) =? Z_OK)
  then Z_BUF_ERROR else ir_ret (w_r w).
(** the window step, with [a] the hooks' zalloc answer (asked only when there is no window yet) *)
Definition lv_so (flush : Z) (w : iw) (a : option (blk * (Z -> Z))) : option inflate_state :=
  if lv_need flush w then
    match is_window_blk (fst (lv_pre w)) with
    | Some _ => Some (uw_core (fst (lv_pre w)) (ic_outbuf (snd (lv_pre w))) (ic_next_out (snd (lv_pre w))) (lv_out w))
    | None => match a with
              | Some (b, g) => Some (uw_core (uw_fresh (fst (lv_pre w)) b g) (ic_outbuf (snd (lv_pre w)))
                                             (ic_next_out (snd (lv_pre w))) (lv_out w))
              | None => None
              end
    end
  else Some (fst (lv_pre w)).
Definition lv_fin (flush : Z) (w : iw) (so : option inflate_state) : inflate_state * ZRet :=
  match so with
  | None => (iset_mode (fst (lv_pre w)) MEM, zret_of_icall (snd (lv_pre w)) Z_MEM_ERROR)
  | Some s' => (s', zret_of_icall (snd (lv_pre w)) (lv_ret flush w))
  end.

Lemma sbind_ret : forall {St A B} (m : SM St A) (k : A -> SM St B) st a st',
  m st = MRet (a, st') -> sbind m k st = k a st'.
Proof. intros St A B m k st a st' H. unfold sbind. rewrite H. reflexivity. Qed.

(** updatewindow under any hooks, when it returns *)
Lemma updatewindow_ret : forall {St} (hooks : zhooks St) s src e cp st x st',
  updatewindow hooks s src e cp st = MRet (x, st') ->
  exists a, x = match is_window_blk s with
                | Some _ => Some (uw_core s src e cp)
                | None => match a with
                          | Some (b, g) => Some (uw_core (uw_fresh s b g) src e cp)
                          | None => None
                          end
                end.
Proof.
  intros St hooks s src e cp st x st' H. destruct (is_window_blk s) as [b0|] eqn:W.
  - assert (E : updatewindow hooks s src e cp st = MRet (Some (uw_core s src e cp), st)).
    { unfold updatewindow. rewrite W. rewrite (sbind_ret _ _ st (Some s) st) by reflexivity. apply uw_core_run. }
    rewrite E in H. injection H as <- _. exists None. reflexivity.
  - destruct (zalloc hooks (shl32 1 (is_wbits s)) 1 st) as [[a st1]| bs k | code | k] eqn:Z.
    + exists a.
      assert (E : updatewindow hooks s src e cp st
                  = MRet (match a with Some (b, g) => Some (uw_core (uw_fresh s b g) src e cp) | None => None end, st1)).
      { unfold updatewindow. rewrite W.
        rewrite (sbind_ret _ _ st (match a with Some (b, g) => Some (uw_fresh s b g) | None => None end) st1).
        - destruct a as [[b g]|]; [apply uw_core_run| reflexivity].
        - unfold sbind. rewrite Z. reflexivity. }
      rewrite E in H. injection H as <- _. reflexivity.
    + exfalso. unfold updatewindow, sbind in H. rewrite W in H. cbn beta in H. rewrite Z in H. cbn [mbind] in H. discriminate H.
    + exfalso. unfold updatewindow, sbind in H. rewrite W in H. cbn beta in H. rewrite Z in H. cbn [mbind] in H. discriminate H.
    + exfalso. unfold updatewindow, sbind in H. rewrite W in H. cbn beta in H. rewrite Z in H. cbn [mbind] in H. discriminate H.
Qed.

(** inf_leave_h, when it returns: its window step answered by the hooks' zalloc *)
Lemma inf_leave_h_ret : forall {St} (hooks : zhooks St) flush w st x st',
  inf_leave_h hooks flush w st = MRet (x, st') -> exists a, x = lv_fin flush w (lv_so flush w a).
Proof.
  intros St hooks flush w st x st' H. unfold inf_leave_h in H. unfold lv_fin, lv_so, lv_need, lv_ret, lv_out, lv_in, lv_pre.
  cbv zeta in H |- *.
  match type of H with context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end;
    cbv beta iota delta [fst snd] in H |- *.
  all: match type of H with context [if ?b then updatewindow _ _ _ _ _ else _] => destruct b end.
  - unfold sbind in H. destruct (updatewindow hooks _ _ _ _ st) as [[so st1]| | |] eqn:U; cbn [mbind fst snd] in H;
      try discriminate H.
    destruct (updatewindow_ret _ _ _ _ _ _ _ _ U) as [a Ea]. exists a. rewrite <- Ea.
    destruct so; cbn in H; injection H as <- _; reflexivity.
  - exists None. unfold sbind, sret in H. cbn [mbind fst snd] in H. injection H as <- _. reflexivity.
  - unfold sbind in H. destruct (updatewindow hooks _ _ _ _ st) as [[so st1]| | |] eqn:U; cbn [mbind fst snd] in H;
      try discriminate H.
    destruct (updatewindow_ret _ _ _ _ _ _ _ _ U) as [a Ea]. exists a. rewrite <- Ea.
    destruct so; cbn in H; injection H as <- _; reflexivity.
  - exists None. unfold sbind, sret in H. cbn [mbind fst snd] in H. injection H as <- _. reflexivity.
Qed.

(** uw_core touches only the window fields: it commutes with the totals / check setters and keeps the other fields *)
Section TotChk.
  Variables (s : inflate_state) (t v : Z) (a : arr).
  Lemma wsize_tot : iset_wsize (iset_total s t) v = iset_total (iset_wsize s v) t. Proof. reflexivity. Qed.
  Lemma whave_tot : iset_whave (iset_total s t) v = iset_total (iset_whave s v) t. Proof. reflexivity. Qed.
  Lemma wnext_tot : iset_wnext (iset_total s t) v = iset_total (iset_wnext s v) t. Proof. reflexivity. Qed.
  Lemma window_tot : iset_window (iset_total s t) a = iset_total (iset_window s a) t. Proof. reflexivity. Qed.
  Lemma wsize_chk : iset_wsize (iset_check s t) v = iset_check (iset_wsize s v) t. Proof. reflexivity. Qed.
  Lemma whave_chk : iset_whave (iset_check s t) v = iset_check (iset_whave s v) t. Proof. reflexivity. Qed.
  Lemma wnext_chk : iset_wnext (iset_check s t) v = iset_check (iset_wnext s v) t. Proof. reflexivity. Qed.
  Lemma window_chk : iset_window (iset_check s t) a = iset_check (iset_window s a) t. Proof. reflexivity. Qed.
  Lemma is_wsize_tot : is_wsize (iset_total s t) = is_wsize s. Proof. reflexivity. Qed.
  Lemma is_whave_tot : is_whave (iset_total s t) = is_whave s. Proof. reflexivity. Qed.
  Lemma is_wnext_tot : is_wnext (iset_total s t) = is_wnext s. Proof. reflexivity. Qed.
  Lemma is_window_tot : is_window (iset_total s t) = is_window s. Proof. reflexivity. Qed.
  Lemma is_wbits_tot : is_wbits (iset_total s t) = is_wbits s. Proof. reflexivity. Qed.
  Lemma is_wsize_chk : is_wsize (iset_check s t) = is_wsize s. Proof. reflexivity. Qed.
  Lemma is_whave_chk : is_whave (iset_check s t) = is_whave s. Proof. reflexivity. Qed.
  Lemma is_wnext_chk : is_wnext (iset_check s t) = is_wnext s. Proof. reflexivity. Qed.
  Lemma is_window_chk : is_window (iset_check s t) = is_window s. Proof. reflexivity. Qed.
  Lemma is_wbits_chk : is_wbits (iset_check s t) = is_wbits s. Proof. reflexivity. Qed.
End TotChk.
#[local] Hint Rewrite wsize_tot whave_tot wnext_tot window_tot is_wsize_tot is_whave_tot is_wnext_tot is_window_tot
  is_wbits_tot wsize_wsize wsize_whave wsize_wnext wsize_window whave_wsize whave_whave whave_wnext whave_window
  wnext_wsize wnext_whave wnext_wnext wnext_window window_wsize window_whave window_wnext window_window wbits_wsize
  wbits_whave wbits_wnext wbits_window : totdb.
#[local] Hint Rewrite wsize_chk whave_chk wnext_chk window_chk is_wsize_chk is_whave_chk is_wnext_chk is_window_chk
  is_wbits_chk wsize_wsize wsize_whave wsize_wnext wsize_window whave_wsize whave_whave whave_wnext whave_window
  wnext_wsize wnext_whave wnext_wnext wnext_window window_wsize window_whave window_wnext window_window wbits_wsize
  wbits_whave wbits_wnext wbits_window : chkdb.

Lemma uw_core_total : forall s t src e cp, uw_core (iset_total s t) src e cp = iset_total (uw_core s src e cp) t.
Proof.
  ltac2:(KReplay.run1z (kr_t_InflateHmBridge ()) [] "#,yPp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2g002FS10g003gS11g01GfS12Q11Q11g00;:S13Q12g01I5S14!s<$1JIS15g00GZS16Q!se$HXS17g01KdS18g02<kS19f4f3O2S1:O1S1;g00J]S1<O2g01M>S1=g01NZS1>g01P6S1?Q1:g01QRS1@g00I5S1Ag00J8S1BO1g01RcS1CQ!su%DO2O2Q1<!s'+:n010!s#$20000S1EO1S1Fg01T=S1GQ!s6%Hf2g00LjS1If1f0O2S1JQ16!ud%K;S1Kf0g00KXS1LQ1IQ18!s_&MQ1HO2O1S1NO2f0Q1N!t>01S1OO6S1P!vK$05[S1QQ10Q!v>&1UWS1R!st$6!s=$7!s2$9f5f4O2S1SO1S1T!u@$S1UQ1=Q1>Q1?Q1SQ1@Q1AQ1BO1Q1CQ1SO1!up3S!up3VO1S1Wf1O2S1X!ss%g01V4S1YQ1VQ!x5$Q15Q!sO%ZQ1<f3Q1If2Q1WO!s'$6O2S1[!t^&\!tz$[O!sv$]!uI'0H:S1^!u@$LQ1If1!ve%Q1Kf1!s9%Q1WQ1G!t4&_!v[%`O2f1Q1`!v[3a!sE%b!tA$O1S1c!u{'YQ!u+0ZQ1_!t|&!uW%dQ1aO6S1eO2S1f!sM%f0!uJ/bO2S1gQ1b!uM%h!s8$!uJ$hO1O2!wY'Kg01WQS1i!wj-G!tQ$fQ1Lg00>NS1j!s:$fO1Q!u%%O2S1kO1!st$k!st%>Q1k!w`&k!u]-101S1lO1S1m!sT$l!sT%=Q1l!vM$jQ1m!s{+Q1l!sa3n!s71!s41Q19!u+'!y|3f5O1!x7&o!yo+f5!yn1f5!uA%pO2S1q!sU&r!s-&sf5!yx3tO1S1u!wG%v!wp-t!ys-!sJ$w!wO/uO!s'$!wL$x!t'&y!t}$x!tM%z!u/'!ynBu!wL$!t/${!yE%|!yn%|!tw3}!sE%~!yn'20!yn1!u#+wQ1{f3Q1dQ1}O6S21O2S22!uE,22!ve$!uB+~O2S23Q1~!uE$24!s8$Q18Q24!yk0Q!yf522!x_'G!s}&}!ya&2!wr$8Q25!ya'25!ya%25!x~226O1S27!sT$6!ya'26!t$&27!s{+Q26!sa38!ya?f4O2O3i201apB0120Q13Q1!v$-!yr/4!yr'29!yr,4!yr2!v/$S2:O2S2;!sU&<!s-&=f4!wy22>O1S2?!v;$!s1$@f2Q!#7K&Q1Kf0!xt'8!sG&AQ2@!xK%BO2f0Q2B!sy3CO6S2D!u<$!#7<+Q1XQ!#4}&Q!#3v/!#3L%Q1e!x`&!#3C'2E!#3U$2F!tM$E!uP%GQ!}TLvQ!{K+!zI/!z$'!#4g&!yp-H!yp,H!x>%!x,F!x$-1Q1H!s+$!up=2G!zm?1f!yk%f0!#5J+2I!zg&I!zg+I!zg&I!z+3JO1S2K!sT$J!zg+J!zg'K!#5J+2J!uO?!vq[Q21!vr4L!}v&M!td$L!uI%N!vxHi211z!v}$1!v}&2@!v}hQ1_!v%&S2OO2S2P!w%&PO1S2Q!w+&P!|F&RQ2P!w/3SO1S2T!sZ$S!w/+S!w/'T!w/-S!w/f2N!uL?!#5:&f0!#54,U!uH&U!yK+U!yK&U!uB3VO1S2W!sT$V!uB+V!uB'W!#54,V!uBM!|&-!x''!wA&HQ1O!wA%X!x;Yf0Q!wj$!w_8YO1S2Z!uC$Y!uC+Y!uC'Z!w_-Y!w_~!w_1Q1{!vc&S2[O2S2\!wc&\O1S2]!wf&\!z,&^Q2\!uL3_O1S2`!sZ$_!uL+_!uL'`!wi-_!wif2@Q2C!t}%a!|~Z2O!wj>bO1S2c!uD$b!uD+b!tK'c!wj-b!sa3d!s73e!wpaf0Q!wG$!w<8fO1S2g!tv$f!tv+!#3I&2g!w<-f!w<aM!w+7=Q1\f0O2Q!uZcQ2[!u[>hO1S2i!u[$h!u[+h!u['i!u[-h!sa3j!s73k!ua5S2l!ud38Q1YQ1EQ1PO2S2mO1S2n!uw;Q1WO2S2o!z0,1=Q2F!v6%d!w-?Q!tG,S2p!w0,!s2+2A!tC6!t84!tO&q!t<BS2r!w]1=Q1y!tt%k!xnE!v0$2>Q2DO2S2sO1S2t!tk,!t%7Q1uO2S2u!xk,1=Q2M!t@%j!z>KS2v!v',!s2,n!v7B2q!y~:O!tN%!~R7wO1S2x!y}$w!y}+w!y}'x!~R-w!|ZM!v60!v'4!vB&y!v/N!ux't!ux\!x;$!#34$!u~8zO1S2{!u~$z!u~+z!u~'{!u~-z!u~f2y!tv:[!wp%!~o7|O1S2}!tp$|!tp+|!tp'}!~o-|!tpM!~i%~!{_3C!#LD$!w22!#S]-!#Z?:f0!#Z9B30O1S31f!u9&!#F$$30!#Ms+!sG%2!#Px,31O!s'$6!s{'!s7$!tX&!#S-@31Q1G!sy&3O2O1S34O2f1Q3!#N301S35!sE%6!#S-%Q!#S'-!tn+32Q33!#S'$35O6S37O2S38!sD'7!u+/6O!s'$!s,&!u+1!#?~1!x3$33Q!tS'9Q18Q38!xV%>Q1>Q38Q39O2S3:!uy&:!y723;O1S3<!s_$;!y7'3;!t&'<!t&&O2Q3;!{%~2[!za$!zI&!{/63=O1S3>!tv$=!tv+=!tv'>!{/,3=!{/R3?!#7h3!{/D7f0!zg&!{6/p!{&B@O1S3A!{&2@!{&-!sG$B!x|/AO!s'$!{&,A!{&LA!{&$!sy$!#D-$3D!{&%D!{&3E!sE%F!{&8!tn'3BQ3C!{&&EO6S3GO2S3H!sD'G!u+/FO!s'$!z}$F!u+2!{&8CQ!tS'I!xQ$H!{&/HQ3IO2S3J!uy&!#RL1S3KO1S3L!s_$K!y2+K!t&'L!t&&O2Q3K!{&N!y-20Q19Q2;f3O2S3M!s6$!y4;!#ae%!y:&S3N!y#;OO1S3P!y#2O!y#-!sG$Q!vy/PO!s'$!y#,P!y#LP!y#$!sy$R!w3%S!y#%!tf4T!sE%U!y#8!tn'3QQ3R!y#&TO6S3VO2S3W!sD'V!u+/UO!s'$!y#$U!u+2!y#8RQ!tS'X!xF$W!y#/WQ3XO2S3Y!uy&!#Oc1S3ZO1S3[!s_$Z!y#+Z!t&'[!t&&O2Q3Z!y#Ri221i!y+$2!#Cv,!#55$!#`X&3M!xf&!#Ok$!#pp43]O1S3^!#3h?!#hA'9Q1qf4O!#3`@_O1S3`f1O2S3a!yb-_!yb-!sJ$b!w\/`O!s'$!yb,`O2S3c!yeJ`!ye$!s|$d!wq%e!ye%e!#3f2f!sE%g!ye&S3h!yh1!tt'3bQ3d!yh&fO6S3iO2S3j!sD'i!u2/gO!s'$!yh$g!u2+k!yk@!s}$!tO$lf0!ye,jQ3lO2S3m!w}&nQ3m!yh3oO1S3p!yh$o!yh+o!t#'p!t#&O2Q3o!#3i\!#L563aQ!wX+3hQ!uX;3l!x=&!u37qO1S3r!u3$q!u3+q!u3'r!u3-q!u3N!#D/1!#5v$<!#5v$s!s6$!{B?!#</'!{24tO1S3u!#5k1!#p-,!sG%v!x{/uO!s'$!{/,u!#5kKu!{+$!sy$w!y2%x!{+%x!tf3y!sE%z!#5k7!tn'3vQ3w!{%&yO6S3{O2S3|!sD'{!u+/zO!s'$!{%$z!u+2!z~8wQ!tS'}!sS&!{#%|Q3}O2S3!#qc$Q3~!xo240O1S41Q18Q40!xo'4!#l}$jQ41!s}&O2Q40!xoN!#CkVu!#Cf942O1S43!tq$2!tq+!#_Y&43!#Cf+42!tqMf4O2S44!zf&2!zf-=f3O2!zcAf0!z[545O1S46!z[145!z[,!sG%!#IG-46O!s'$!z[+!s7$!z[H46Q1G!sy&8!xg$49!z[$49!tf3:!sE%;!z[7!tn+47Q48!z[%4:O6S4<O2S4=!sD'<!u+/;O!s'$!u3$;!u+2!z[748Q!tS'>!sS&!z[$4=Q4>O2S4?!ut&?!xh3@O1S4A!xh$@!xh+@!s}'A!s}&O2Q4@!z[N!xd-2!zf%6!xZ;f!y%$!#I@&f6!#w+16O1O2S4BO2S4C!#8q$4D!s-&Ef5O2S4FQ19f6!s2%G!wa3HO1S4If2!yI0H!yI-!sG$JQ1<f4Q1If3Q4IO2Q4I!yI-I!yI82!yI,2!yI'I!yI$!sy$K!wU%LO2f2Q4L!tf01S4M!sE%N!yI8!tn'4JQ4K!tf&f2O2S4OQ4MO6S4PO2S4Q!sM'P!u5/NO2Q4N!yR%N!u52!yR8KQ!t\'R!sS&!yR%QQ4RO2S4S!u}&!#q51S4TO1S4U!yR$T!yR+T!s}'U!s}&O2Q4T!#5/W!y;04Ef6!xK3VO1S4W!xK2!$2H,!sG%X!v</WO2Q4W!xK-W!xKLW!xK$!sy$Y!vN%Z!xK%Z!tf3[!sE%\!xK8!tn'4XQ4Yf4Q4OQ4[O6S4]O2S4^!sD']!u+/\O2Q4\!xB%\!u+2!xB8YQ!tS'_!sS&!xB%^Q4_O2S4`!ut&`!xB3aO1S4b!xB$a!xB+a!s}'b!s}&O2Q4a!xBMf5O2O3f!$&r'5Q1rO1S4c!$$j3!xa$4FO1S4d!{X%e!xI-F!xI-!sJ$f!vC/dO2S4gQ4d!xL-d!xLLd!xL$!s|$h!vX%i!xL%i!xL3j!sE%!$5D$O1S4l!xO1!tt'4fQ4h!xO&jO6S4mO2S4n!sD'm!u2/kO2S4oQ4k!xR%k!u22!xR8hQ!tY'p!us&q!xU'nQ4pO2S4!$4z$Q4r!xU3sO1S4t!w3$s!xU+s!t$'t!t$&O2Q4s!xUMS4u!}t34EO1S4v!x9%w!x9-E!u}%!$+h$!u|'vO2S4xQ4v!x0-!s:$y!x3Jv!x3$!tB$z!v9%{!x3%{!x33|!sE%}!x3+~!x31!tn,4z!x2&|O6S50O2S51!x2&5!u40}O2S52Q4}!x2%}!u4'53!x5@zQ!t[&54!sV&5!x5&51Q54O2S5!#cf$S57Q5!$5+258O1S59Q18Q5!#bZ%=Q58!t'&59!t'&O2Q58!}gSpB!$0]-G!}k%5:Q!#M;'!x^/!xL7!}_$DO1S5;!vG%!xK75<!xKKf0!vF%=!xB$5=!xB25>!sE%?!xB'5@!xB8Q5;f0!xB%5>O6S5AO2S5B!sC'A!xB-5?O2Q5?!u$$!s2$!u$%C!x?>f0Q!tW'D!sU&E!x>'BQ5DO2S5!#`z$S5GQ5F!x>3HO1S5I!x>$H!x>+H!x>'I!t'&O2Q5H!x>X!#v$-!x>$J!x>91Rf0!}m$5K!xG6!x?'1If3f!{z$Lf0!xG+!s8%M!xFHf0!}j$!y<$N!vV%O!xN%O!xN3P!sE%Q!xN+R!xN;Q5N!xO&PO6S5SO2S5T!sD'S!xO/QO2Q5Q!xO%Q!u0'U!}g?5NQ!tX'V!sU%W!xN'TQ5VO2S5X!xN&YQ5X!xN3ZO1S5[!xN$!#^\'5!#^\&5[!t&&O2Q5!#^\J0!xN6!#<S$sO1S5\!#<S2!#<A6!#7-&!#<-<!#;+9f0!#;'05]O2S5!#@T&5!#@T%!#:yH!#:^'5^!#:^$5_!tU%5!$0Y1S5`O1S5a!vd$`!vd+`!vd'a!#:^+5`!|4M!#:[3!zS$b!{l%c!{lBQ5bO2S5dQ5b!v^,!s:%e!#57H5bQ!{h'f!{h%f!{h3g!sE%h!{h+i!{hEgO6S5jO2S5k!sD'j!u,/hO2S5lQ5h!{k%h!u,+m!{lC!t\&n!sV&o!x+'kQ5nO2S5p!{m&qQ5p!x/3rO1S5s!x/$r!x/+r!t''s!t'&O2Q5r!#5=PS5t!#:X5!{p$u!#5@+!{p=Q15!#?$$5v!{yC!#E%C!#:O&w!x=%w!x=3x!sE%y!x=&!|o8Q5v!#:L'xO6S5zO2S5{!sC'z!x9/yO2Q5y!x6%y!#DqDf0Q!tQ'|!sR&!x/%{Q5|O2S5!#AT$Q5}!x+3~O1S60!x+$~!x++~!x+&6!s}'O2Q5~!}5N!x$+!#:B-sO1S6!#x^3!#:3/!vH,!v'%!#:&3!wvHf0Q!#Dc%62!wv$62!wv26!$#t$64!wvB!#Da'63O6S65O2S66!sD&65!ww-64O2Q64!tz$64!tz1!#DZ9!tR'7!#jb,66Q67O2S68!wv%6!#Cp1S69O1S6:Q18Q69!wv'69!wv':!s|&O2Q69!wvJ0!wv5!#Zg$YQ1s!v$'\Q!#]j+6!t,$1O6S6;O2S6<f4O2S6=!s^$!}J/wQ1=Q3NQ4v!#9r+~!w1D4|O6S6>O2S6?!w1'>!x}&!#Hb$S6@!#He-!w-6!#HG'6?!#HG$6A!vo&A!vo3BO1S6C!vo$B!vo+B!vo'C!#HD+6B!voW2!vo<5u!#ay$1!#c5261Q5u!y2%!$#P$6D!z}3EO6S6FO2S6G!wC%H!wC91!#uO$!#9F-v!#I61S6If5O!#I=-6J!ws5f0Q!w;Lf0!w:&K!w:&!#~l1S6LO1S6M!w:$L!w:+L!w:'M!w:-L!#3{V!w:16G!y\'F!{'-!#3/$1Q6!$%f$6NO2Q6NO6S6OO2S6P!vu%Q!vu6!v=4f0!zJI!wP+!{C%R!w=$!vH%!#`#%6!#`#26TO1S6U!vH$!#`#'6!#`#&6U!vH-!#`#1S6V!vKU>Q6!$]n%6W!uw%X!yn8f0!y@&Y!y@4!w9%R!yD$S6Z!uZ$!v<,!tc>0!tc>PQ6NO2S6[!tc%\!tc8!sS'!$Zf$S6]!tJ%!tv$^!tv,6Y!tT10!v9LG!#@b&u!yL+_O2S6`!td%a!td6!tG/!tp,Z!#V`$6b!tp-c!yP93Nf0!~[3dO1S6e!y&$d!y&+d!y&'e!y&-d!|Lc>Q6!#b>$S6f!$%s$!uY@!u<:f!ss+R!{V&gf5O2S6h!wN1S6iO1S6j!uQ$i!uQ+i!uQ'j!uQ-i!uQc=Q6WQ61O2S6k!uQ9f0!uPD!uN'!$&q$!x=$6!$O826lO1S6m!uK$!$pB'6!$pB&6m!uK-!$pB26n!|=U=Q6[!uN&o!wy:!sM&]!z9$!wP%p!ua+f0Q!tE0!|-D!#QW$qO1S6q!#QW3wQ!t%-!tG'b!tG+Q6!$hFI!#Ns6!#RH&!#Nh66r!s_'!#Mn8f0!#Mm06sO2S6!$#d&6s!t$&!#Mc56u!xx7!#MH&6t!#MH$6v!|E&wQ6v!xD3xO1S6y!y#$x!y#+x!y#'y!#MH+6x!{LM!x6%z!#MH/2Q!#k_4!xn%4y!#>3$!w`-53!s9-!{M557!sE%9Q56f5O!#~|1S6{O1S6|!uK${!uK+{!uK'|!{L-{!}qN!xo@Q15Q4CO1S6}!xx<!xuAQ6}!xv2~O2S7!$JN&6~!xv<!xs?70!xs%7!$sb$Q7!uL2S72O1S73Q18Q72!vK'7!$'+&73!xp,72!xpQ!xm215!$|+$!xq75<!yI$74!}V31!#W'6!#Hl/7!s_$!#Lw&75!#Hl/!#>/-!yh@!vK&6!#8b$77!#6B+19Q77!y{678O1S79!vV$!#jA'7!#jA&7!#jA,7!#jAMS7:Q!|G21Q1<Q!#Q_'7:!zFDf6O1!#4<<7;!u{'!#[~B!#Vf%7<O2f2Q7<!tx-000S7=!sE%>!#Qn%S7?!wx9!t`%!#Vm&7=O6S7@O2S7A!w{'@!#Qt,7>O2Q7>!u+$!s2$!u+%B!x%6!#Vp,!t['C!sU&D!x@'AQ7CO2S7E!#5Z$7FQ7E!w93GO1S7H!x8$G!x8+!#B@&7H!t'&O2Q7G!{hX!#Vw&!#oK-!{d+!{Z+5@!{p$C!zf;E!sE$G!#5P'F!zS7IO1S7J!uA$I!uA+I!uA'J!#lV+7I!uAM!z00!yVM!y-+K!yW%K!yW3L!sE%!$GA$!#XG2!{674OQ7LO6S7NO2S7!$K;&7N!yU/MO2Q7M!yU%M!#5w<!#XL'1<Q!tW'P!sS&!yP%OQ7PO2S7!#m/$Q7Q!w23RO1S7S!w2$R!w2+R!w2'S!s}&O2Q7R!yM`18!#@a$7T!yU?!#zcD!#g,%7U!wU%U!wU3V!sE%W!wU+!#7$<!#:F&7VO6S7XO2S7Y!wT'!$/?-7WO2Q7!$/?$!s2$!#7/=!#g'-!tZ'Z!#R#%!#7G'YQ7ZO2S7[!#7G0[!{r7\O1S7]!wf$\!wf+\!wf']!t3&O2Q7\!{rXK!#6|BLf0O6S7^O!#tn,7_!wvH!$G1%O1S7`!wu%`!wu3!%$m$7!|u,c!|OIaO6S7dO2S7e!wy'd!wy/bO2Q7!#9+$7b!u+'f!|QC!t\&g!sU%h!wv'eQ7gO2S7i!#6}%jQ7!#MD1S7kO1S7l!wn$k!wn+k!wn'l!t&&O2Q7k!wnJ!#tj%S7m!#7$2J!|Q35KQ19Q5M!zS-5R!s9$U!#7/:W!sE$Y!#7/'X!z;7nO1S7o!uK$n!uK+n!uK'o!#w7+7n!uKM!z;,!#sQ%CO1S7p!$9a1!xg7!xI%pO2Q7p!#>O+!s7$!#3EG7p!y}+q!zN%q!zN3r!sE%s!#7tOrO6S7tO2S7u!zK't!u$/sO2Q7s!zK%s!u$2!zI;!tW&v!sS&!zG%uQ7vO2S7w!up&!$t31S7xO1S7y!ww$!#Lw'7!#Lw&7y!s}&O2Q7!#LwQ!#7t2p!zA4c!y]$e!zA/i!s9$m!zA;o!sE$q!zA+p!zA7zO1S7{!uH$!$t8'7!$t8&7{!#IO,!$t8N!|b22Q!#Sp4!uG%6r!uG46u!uG@6w!uG'6v!uG7|O1S7}!uG$!$tg'7!$tg&7}!uG-!$tgM!|b04B!|ZK4BO2Q4B!|Z,4BO2S7~!|]I4B!|]'80O2S81f2Q8!#_C282!sH%3!sR+4!|cH82O6S85O2S8!#M,&8!#r~-83O2Q83!u1$!s2$!u1$87!|fB!t]'8!sV&!#=&&86Q88O2S8!$sV$S8;Q8!$sY28<O1S8=Q18Q8<!x%'8<!t'&8=!t'&O2Q8<!ws?S8>!vC0!#85$8!$^q&0S8@!#P|0!s6&!#MZ0!zd/7;!zQ-7?!s9$B!zd:7D!sE$F!zd'7E!zd68AO1S8B!ua$A!ua+A!ua'B!#Jl+8A!zdN8!$aM2!#D<4!#:i$7_!uG/!uZ%f!uG;h!sE$j!uG+i!uG7CO1S8D!uG$C!uG+C!uG'D!#=6+8C!uGJ0!uG0S8E!#5r+8EQ1RQ1p!$YE$!$TQ2!$TE/Y!s/'?f7!$TN17O1O2S8F!}S'!zW%G!|>,7!|>%5Q1If4Q!sO$8F!~',8FO2S8Hf6O!#;f63!~/,3!~/&8!$v#&S8IO2f3Q8I!~+3J!sE%K!sO+L!uB1YQ!to<f3O2S8MQ8JO6S8NO2S8!#Lk&8N!u>/KO2Q8K!~8%K!u>+P!u>/!~<;!tm&Q!sZ&RQ!#HC'8OQ8QO2S8!#rx$S8T!sv%9Q8Sf6!yF5UO1S8V!yF$U!yF+U!yF'V!t9&O2Q8U!yFN!#7M&f0Q8H!u7&8LQ8P!uO68RQ8TQ8!#tp28WO1S8X!th$W!th+W!th'X!th-W!thMf6!$PU$g00:AS8Y!t[$9Q7~!#4J$ZO!#;c&8ZQ8ZO3eQ81!{@5!yw0!#O:$!#Y%$!yv%!{E18!{E%[!ya+\!z'3]!s>%^!sH+_!z'3!|J+8Q8[!|61`!zE,8!zE%6Q1I!%dM%8aQ8]O6S8bO2S8c!zE'b!sM,Q8^O2Q8^!zE%!s2$[O2S8df7!zEE!u/&e!sZ&f!zE-cQ8eO2S8!#oG$S8h!sv%9Q8gf7!zE5iO1S8j!x[$!#qv'8!#qv&8j!t9&O2Q8!#qv?!z7+Q8_Q8d!z+7fQ8hQ8g!tO3kO1S8l!tO$!#LF'8!#LF&8l!tO-!#LF?f7!$WM&!#41-f!$1$$8m!xP+n!yk5!#6,2!xd-9!yi29!yi%oO2S8!$;h%8!%bZ%8r!x~,9!x~%7Q1I!$cc%8sf5O6S8tO2S8!#I;&8t!sL,!u$&5f!%3X$8vO2S8wQ8!$N0$8vO2Q!tE%xf8!y6C!sj'y!sY&z!y5-uQ8yO2S8{!u+&|f8O2S8}!y8${!s3%~!|6290O1S91Q18Q9!$ol'9!$ol&9!#I6$1O2Q90!y:Hf0Q8x!y97zQ8|Q8!$UF292O1S93!tM$2!tM+!#kB&93!tM,!#kA?f8!y8&!#4''!#9L/!~,78af4O6S94O2S9!$lz&94!}{-!#48%f4!w8$96O2S97Q9!$ns$96!~4&f7O2S98!#5:'98Q98O3e!w{0!si&9!~2%9:!zg5!vK/!#}8'!#=z1:!zp2:!zp$9;O2S9!$+X%9=!s-&>!ui,:!ui%8Q1If7f!u=$?f!u<$S9@!tr,6!tr%AO2S9!#Hk$S9Cf9O2S9DQ19Q9B!s3%E!x13FO1S9G!x1$F!x1+F!x1'G!t#%O2Q9F!#3^:!ur19CQ9!%db29HO1S9I!t3$!$T,'9!$T,&9I!t3,!$T+1f9!$ci,1Q1iQ8{O1S9!#XU3!tR%9DO1S9K!t6$!s1$L!t9&D!t9'K!t9,!$7o-100S9M!uI/f0!sl$CO1S9NO2S9O!so$!#De%f0!w7'PO2S9QQ9C!ui1!u/%!#DN%9R!u6-uO1S9SQ!s:,8!uJ&!#G6,!tY1!uP$@O1S9Uf0O2S9V!tY/Q9U!tZ'WO2S9X!tZ11!tZ3Y!tF-!tZ$ZQ!s:,iQ8|O1S9[!v~5f0Q!vm-9P!va3000!u'09U!v_$!u-$\O2S9]Q!tj:S9^!#gX4!tV%_!xV:!w]$`!$C3$!xM/`!v%'a!xP6Q!t62!#3p&8!#T1&9[!#7F%9bO2S9c!#7v$!$|>1KQ9`Q!y%%df0!uz5!t3+2!vs-rO1S9e!uC39d!tP&9CQ9aO2f9!u+7!zS1!vj%fQ!z2:S9g!vj2!|:59O!~o$Q!sV%h!x5A1iQ9>O1S9i!tI&j!z;1i!w8'kO2!z8Bl!t`'SQ!s2+!#R54!yQ%9N!#AQ$9X!tt%m!}f6nQ!uc418!w2&o!|[-n!uG1<!|S%p!w?'AO2S9q!vl:r!vl3!#Ql39VQ!tl6!tA2!{q$>!#8?$sQ!t<:!vH,t!t<'ZQ!s2+18Q8qO1S9!$Sv39]!tP8!u25!z?5fQ!xnD!u2%=!u2%v!u2;S9w!u5,x!xK,!s2+!wX/!tK&p!xO$q!se%y!tU4S9zQ!s|,!u|-pO1S9{!su4sQ!sk6!u|6!v^-9z!ub7<!ub%|!wnC!sw&8!uP5v!tYJ{!tY?!#>X$}!yDE~!tW,9~!sc&8oO2S:!t_%!#Gy<!#@/0;!#@/1;!u~$:1O!#Ms-:!%}S+f;!#@%$9Q1If8f7O2S:3f7!#W+$!#?~&7!~|$:4O2S:!&#e$S:6Q!s6%7f:!~D%:6f:O2!zD:f0Q:7Q:!%$51f:!#Db/9y!#CI+yQ9yO3e!s@'D!s@,DQ9DO3ei231bn0112301!#?O$pB2123Q9{g01XkS:8f9!vb&9O6Q9ug01ZKS::Q!#J{&:;O6Q9{Q!sF%og01[kS:<Q!#K;&:=!s^$Q!sN%Zg01]KS:>Q8rQ8tO2S:?O6Q9eg01^l!s[,@O6Q9Sg01`LS:A!sS,B!t3$Q!s{%TQ::!#JM':CO6Q9_!s9$!#JX%:D!tA$Q!t1&Q!s|%Jg01amS:E!sa,FO6Q9[Q:E!sa,G!tO$Q!t?$1=Q8}Q9bO2g02>GS:HQ8|f8Q9bO3O6!}A$}O1S:Ig02?eS:J!sE$O2O6Q1i!sB&Kg02AFS:L!sB,9TQ!u'+!tx$JQ!tX+GO!#G}3:KQ:I!#=~$8}!yn&:K!#Jx'8}!#6w=9[Q9_O2Q9cQ8!#jq00!#K:$e!#:1+1!#?O7EO1S:M!~u$!s1$N!#?X%E!tX'M!#E#+!$0f00S:OQ!#E#4BO1S:PO2S:Q!so$BQ9!s4$R!#G\3!#3q59Z!tu,!t+/!#D@%BQ9WO2S:S!sr11!sr9!#Gj5f0Q!uX-!#Cj$E!#8k:9]Q!t8:S:T!#;}C!v~&!v,$U!#CO'!vu+!#FR&:V!vx6Q!t-2!#CO'!$@q&9J!#CO%:!v-$X!#CO9:UQ!wQ%Yf0!u_5!t3+2!#<-;:Y!tH&9BQ:V!#CG&E!zP;9fQ!xV:S:Z!vP3!zP4:QQ19Q:R!sV%[!w`?j!x}'kO2!xzG!#Bd::P!#7F%S!tC%\!{K6]Q!u25!#;X,:]!tf-p!tf'AO2S:^!v%:_!{\>!{V+!tZ6!t7-sQ!t+:!#>K=!{<,!t%6!tc5!#B'6!w\Av!tc;S:`!#=d':a!wZ,!s2+!#As::^!se%b!tE4S:cQ!s|,!#?V5!vG,!sc5!ud6!vF-:c!uJ-|!w/J!#A[7!tII{!tI:}!tICS:d!tL,:dQ!#AE?:5!#?{%e!#?{'5!#?{AeQ:!&Eb1!#?{1:b!#?a':bQ:b!#?{,E!#?{+EQ9EO3e!#?v9!#?G%!#?/&!#?W'Q!#?G1!#>+1!#=Y%!#>r-C!sN7!#<j&!#>1,~Q:WO2Q:HQ8{f8Q:W!#>+'~O1S:fQ:J!#bn%!#>#%!s=$gQ:L!s=,!t>+!t-&!#6w2gQ:f!#=j%!$u6&:g!#=j+~!~7;1KQ9JQ9TO2Q:X!#bn0!#=j+!vh8!tP2!#c`'9!$Jn$>Q1>Q95Q9!|^$!$~H$S:i!#kh&:h!#kh1!|q$jO1S:kQ18Q:j!#]l&:j!uF'k!#an$O2Q:!%}51!uF0!tX/:iQ:h!t43lO1S:m!t4$!$]I':!$]I&:m!t4,!$]H1!#k>$!v+E8!#R~$!#wnB8Mf3O6S:nO2S:o!sG&:n!#wd-mO2S:pQ8m!#j8$m!#wg&:q!#wgD!#l~%:r!sY&s!w],:oQ:rO2S:t!w]&u!#wf&:t!#wf1!vO$vO1S:w!vO$v!vO+v!vO'wf!$w<&:!$[S1!wk;8nQ:!&%E6:sQ:uQ:t!tN3xO1S:y!tN$!$6H':!$6H&:y!tN,!$6G?!#w=$e!#}O18I!vE%!%_X&S:{!#5'=!x@,!#oi68!%E0$IQ8o!st+|O6S:}O2S:~!xQ'}!#oq4Q:!%AR$;0O2Q;!$~T$!s2$8oO2S;1!#ooD!sh+!sZ'3!x^-~Q;2O2S;!$~P$S;5f8O2S;6Q19Q;4!s3%7!vL1S;8O1S;9Q18Q;!$W5';!$W5&;9!t?&O2Q;8!xeHf0Q;1!u;6;3Q;5Q;4!tN3:O1S;;!tN$:!tN+:!tN';!tN-:!xe@!#orVQ8\O6S;!vK$!%]Q&;<!#os4Q8\!w<%>O2Q;!$Vb$!s2$!#oq';?!#:7';?Q;?!#oq1!sg+@!#or$;A!z<5!vL/!#or1!#o>79?!zE&9!%`8&S;BO6O2S;C!tG,;B!s@%DO2S;!$Ws%;Ff9O2S;G!y/$E!s3%!#mX1S;IO1S;J!w_$!$Ui';!$Ui&;J!t$&O2Q;I!#7MEf0Q;FQ;!$Y:2;KO1S;L!t4$!%|^';!%|^&;L!t4-!$|p1f!#oI3;4O1S;!&A%4!tS$;GO1S;N!t7$!s1$O!t:&!$ZN&;N!t:-!$ZN1S;P!uK/!#QI$;FO1S;QO2S;R!sp$!#r[%f0!w;+SO2S;TQ;F!u17!#BK%;U!u8,:~O1S;VQ!s:,8!uL&W!uL,!tZ1!uR$CO1S;Xf0O2S;Y!tZ/Q;X!t[+ZO2S;[!t[B\!tG,!t[%]Q!s:,iQ;5O1S;!%yd4Kf0Q!vp-;S!vc6!u+0;X!uR$!u/$_O2S;`Q!tj:S;a!#N428!tV&b!xY:!w_$c!#R{&!xP,c!v&+d!tn7!t72!#3K&;5!sf'^!#6|'eO2S;f!#R}9;cQ!y,%gf0!t410!t4/!#R}<;g!tI'FQ;d!#R}%!vm?f0Q!vd%hQ!z,:S;i!vd2!|75;R!~n$T!sV%j!x/A9i!tA&k!z-09i!w&+lO2!z'Bm!tY'VQ!s2+!#SY7;X!vp$!tm$[!tm%n!}[6oQ!u\4!#Oh-;o!u8,!#SY$;FQ!#5o$p!vS:q!vS3W!vS4YQ!tZ6!t7-sQ!t+:!u~,r!t+']Q!s2+!#Sh4;`!t88!tr4!yf6hQ!x=@9v!tr;S;s!tu,!#p`'<Q!s2+!#Sh:;p!se%u!wm6vQ!s|,!sm'!#Sh6!sc6!ud6!vF-;v!uJ-|!w>C!sg&!#Sh7!tII{!tI:}!xaEw!tL,;wQ!#n/H!#mY7:!$Dx&:1!#>D'x!#ma/Q;!%G<$;yO2S;!#G#$S;{Q!s6%|!#Te&;{!#Te1!#C[2|Q;!${<1!#Te1;u!#A:+uQ;u!#Te+;G!s@,GQ;G!#Teb;]Q!#m%$:}O2S;}!#TH,;VQ!#lo$!sA%~!sd-;WQ::!#GL'<0O6Q;bQ::Q!#GW&<1!t&%!sw1MQ:E!s\,2O6Q;^Q:E!s\,3!tE%!t:$1=Q;6Q;e!#U_$;5f8Q;e!#U_&;6O1S<4Q:J!s@$!#U_&!s=%5Q:L!s=,;WQ!to'!td%MQ!tI'!t>$!#5w1<5Q<4!#;5%!&sE&<5!#Gb,6!#7q=;^Q;bO2Q;fQ;!&tP1!#l\0;VQ!#<_8HO1S<!uY%!s1$7!tY&!$3p&<6!#B:,!#E?2<8Q!#B:4EO1S<9O2S<:!sp$EQ;SO2S<;!#Dq3!~16;]!tv,!t+/!#AR%EQ;ZO2S<<!srH!#D~5f0Q!uY-!#@{$H!w#;;`Q!t8:S<=!#9UC!w#&!v,$>!#@`'!vv+>!#<\&<?!tS7!t/2!#@`'4!#@`&M!#@`&<@O2S<A!#@`9<>Q!wS%Bf0!t410!t4/!#@`<<B!tI'EQ<?!#@`&!vR=hQ!xX:S<C!vR3!zS4<:Q19Q<;!sV%D!t6?k!y#'lO2!x|G!#@+:<9!#6C$<<!tC%E!{M6FQ!u24!#<+-<FQ!#@+2E!#@+$<G!v%:H!{^>!{X+!tZ6!t7-sQ!t+:!#<U=!{>,!t%6!tc4!#?u7!w\@9v!tc;S<I!#<1'<J!wZ,!s2+!#?u:<G!se%K!w^6LQ!s|,!#=p5!vG,K!udG!vF-<L!uJ-|!w/J!#?u7!tII{!tI:}!tICS<M!tL,<M!#?u@;z!#>x$<N!#>x'z!#>x@<NQ;!$m@1!#>x1<K!#>^'<KQ<K!#>x,H!#>x+HQ;H!#>xe!#>m2!#>b2!#<f$!#>D4!#<n$!#=~,7Q<@!#=~%4f8Q<@!#=~'7O1S<OQ:J!#_]%!#=~%!s=$PQ:L!s=,!t>+!t-&!#6w2PQ<!#S]&!#\<&<P!#=n,7!|S;1KQ;MQ;WO2Q<A!#_]3!#l`V;A!t+$>Q1>Q;=Q;@O2S<!%-c$S<R!#l`&<Q!$YJ5<SO1S<TQ18Q<!'$d'<!'$d&<T!#^]%O2Q<S!uG>!tY/<RQ<!%0$2<UO1S<V!t5$!$ax'<!$ax&<V!t5-!$ax1!#lbJ:{!{l&!#lbBQ8IO6S<WO2S<X!sH&<W!#lc,:zO2Q:!&H@$!s2$8FO2S<Y!#l`D!#iB&<Z!sZ&[!w^,<XQ<ZO2S<!&~2%<]!#la&<\f!$eI4<^O1S<_!vO$^!vO+^!vO'_!t9&O2Q<^!sa1!wl;:{Q<Y!u66<[Q<]Q<!&H92<`O1S<a!tO$!%uP'<!%uP&<a!tO-!%uP?!#lc%!#qjD4Q19Q87!$o>989!sE$!$r9%9Q8:!$o>5<bO1S<c!u&$!'#L'<!'#L&<c!$tB+<b!vSC8>f5!u0=7TQ:8f5Q1pO2S<dO6Q5JQ::Q!'B{&<eO6Q5:g01gmS<f!s>,gO6Q6qg01iM!se+hO6Q4cg01jn!sO,iO6Q7TQ!t&$61Q:<Q!'Cw&<j!t=%!t2%ug01lO!sC,k!tG$Q!t7&Q!t'$5\g01mo!sK,l!t@$Q!t3$1=Q6\!%jT$:HQ6[f4Q61!#6-$=Q6X!s@,W!s@->Q6a!sr$g02BgS<mQ6`f4Q1<!sE+HQ6_O2Q<mQ6Gf4Q6_!s@+QQ6N!s@&Pf4Q6N!s@+!$[2$!s@$<!st-Y!st$O!t;$DES<n!sy&O!sE'19Q1sf4O2S<oQ6FO2Q<n!s8$Q6F!sJ'<oQ6;!s@/;!#8b&<oO1S<pQ:J!sl&O6Q1G!s=&qg02EdS<r!sB-5!sB&sg02GES<t!sB,61Q!we%uQ!wP%\Q!w3$!#7`/RQ<p!&P&0<!#yt&<sQ!%g'+<pO!s'$6O!$EE%<!%1S8!&Oz5<pQ<q!#4:$uO2f1Q<u!{I-000S<v!sE%!%/d$O!%1S0!t^/<q!%lw$<vO6S<xO2S<y!sD'x!t|/wO!s'$6O!s2'!%1OA<qQ!tS'z!sS&!#6$$yQ<zO2S<!$B`$Q<!#X&1S<|O1S<}!x&$!%+d'<!$WY&<}!s}&O2Q<!%+dZ6!&y:$6k!w506!&Lt'6o!uP96_!%t-%fQ6!&F12<~O1S=0!u,$!%zk'<!$+[&=0!%f5%O2Q<!%zkM!z7$!#U^%!%SX:!%8i%GO1S=1f2O2S=!z;-4!#;n%f!&>c-=1O2S=!s-$!z=+=1!z=82!z=,!%/3&=1Q1G!t?&!$gQ$=5O2f2Q=!'Qa2=!$@c$=7!zE7!th-=4!%/0$=6O6S=8O2S=9!zD&=8!u-/7O2Q=!$N0$!s2%1!zDA=4Q!tR':!sS&!zD$=9Q=:O2S=!#wi$Q=!&zw1S=<O1S==Q18Q=!%/#'=!%/#&==!s}&O2Q=<!x=J!%=f4f6O!ww&>!v8+f6!#@f+!%400!sV%O2!s/'6O2S=!&?L$S=@!sE+S=A!x5I!sW%Q1G!s^%O1S=BO2S=Cf2Q=!$iH2=D!sH%!#zh$O1S=F!x;/!u+4!s{$!xC&DO6S=GO2S=!&VP&=G!xC/EO2Q=EO6S=IO2S=J!s8$S=K!uI-L!xS?!t;%Q!tq'M!s^-N!x^'HQ=MO2S=O!vN&PQ=O!xa3QO1S=!|[$=Q!xa+Q!xa'R!t/&O2Q=Q!xa?S=!&ah0!%4b$=!$H+&!&2n+!~'%!#Q'0!}q7!xy0!}l^!%Z~%=!%Ov$=!%Ov2=!%NB$=W!}c?Q!%Z{0=VO6S=XO2S=!%Ov&=!%Ov-=WO2Q=!%Ov$!s2%!}gAf0Q!tU'Z!}f0YQ=ZO2S=!%%y$Q=[!w:3\O1S=]!x'$!%Oc'=!%Oc&=]!s}&O2Q=\!}fN=!$O?2!'`a&!w|1!%P%/GQ!%Oh/!wdHf0!}>0^!wh%^!wh3!'fF$=`!whF!}91_O6S=aO2S=b!wm'a!wm/`O2Q=!&xT$=`!&2`D!}$'!t^&c!&2d,=bQ=cO2S=d!wp&!'Ho2=eO1S=f!wp$e!wp+e!wp'f!s|&O2Q=e!wp]!#Y+$Yf!&k]+!'ea%!&&b'!x7$O!s/+6S=gO2S=hf4O2S=i!si$!}O/>Q!&2o$!#7,+!s>%F!wL3!#5A$jQ=I!#5-$2!sY3!vq/!#4P+j!#4P%!'i5%=!'i52=lO1S=m!vV$!$AN'=!$AN&=m!#4M,l!vVW2!vV@Gf5O1!&2R9!{z'!sJ$!y$%nO2f1Q=n!{#3oO6S=pO2S=q!w-%r!w-91>Q19Q=?!#Ow$<!vb-S=s!w@5f0!w4Qf0!w3&!$B@$Q=!$@b2=uO1S=v!w3$u!w3+u!w3'v!w3-u!w3dQ=q!}K'pQ!&2D4=o!vr%wO2Q=wO6S=xO2S=y!v_%z!v_6!vA4f0!zGM19Q=H!w>$!vA%!#Hv%=!#Hv2=|O1S=}!vA$!#Hv'=!#Hv&=}!vA-!#Hv1S=!%1M0!vDH>Q=!$Kl%>0!up$>1!yQ8f0!yA,>!}[59Q=J!uS%!v-0=~!w~U>Q=yQ=wO2S>3!t`%4!t`8!tC$@!{0%!th+5!th,>!tM2!v/Mq!#75+5O!y?+>6O2S>7!ta%8!ta6!tK/!tm&K!tm29!y89!&205>:O1S>;Q18Q>!$D6'>!$D6&>;!xu,>!$D600!w8W>!#Jh$S><f!&,55!uR2!u<:!#jp$=Of5O2S>!&`M01S>>O1S>?!uF$>!uF+>!uF'?!uF->!~Xc=Q>0!#:#'S>@!uJ9f0!uID!uG$P!x2$>!'F91S>AO1S>B!uG$!%QV'>!%QV&>B!uG-!&E62>C!uJX3!uJ-D!wn:19Q=A!wH%E!uU+f0Q!tA0!{pAR!t5&f!t7$F!sl$!$O}=f7!#:q+!%Ot018!%PN$!s/'!#H''!s?'S>G!#gE-!%P$@!s[%Q1G!sb%O1S>HO2f3Q>H!|I3!#gv$>J!#Mj&>KQ!#i\0!u&4!s{$!#i_$>IO6S>LO2S>M!sL&>L!uL->JO2Q>J!uD$!s2$!uD,N!#icC!t6$Q!to'O!sb-!$FC$>!}C$MQ>OO2S>!#nK%>R!#ik&>Q!#ik5>SO1S>T!zG$!#nK'>!#nK&>T!t=&O2Q>S!|hN1!#uG+>!'hJ&>KQ>!'d%6>PQ>RQ>!#n~2>UO1S>V!th$!#n~'>!#n~&>V!th-!%QxM!#j:$!#vj'>!$d1+>EQ>EO3eQ=C!zt5!%P#B8!$Rg$G!%O{$O1S>W!yn3X!s>%Y!yn+Z!yn38!yn,!st,!$Sa$>XO6S>[O2S>\!yn'[Q!$Sa+>YO2Q>Y!yn%Y!yn%!%QV$>]!%OWC!t6$Q!to'^!sb-_!yn-\Q>^O2S>!&CE%>a!#u;&>`!$bu5>bO1S>c!x+$!#m-'>!#m-&>c!t=&O2Q>!#m-C!y=&ZQ>]!yU7_Q>aQ>!%w@2>dO1S>e!tO$!&FS'>!&FS&>e!tO-!&FS?!%O_'!%OAGf9!x2,9!x2%9O1f7Q!%N_%>fO2S>g!x1'fQ!$^B$!%NG018!%Oo%>h!$]ZC!t-%!$y^$>i!sa-j!x%-gQ>iO2S>!#L4$S>lf8O2S>m!x+$k!s3%!#J42>oO1S>p!v^$!'G?'>!'G?&>p!$jF'>o!x-Hf0Q>h!x,7jQ>lQ>k!tM3qO1S>r!tM$!'FY'>!#B:&>r!tM,!'FX?!$]_?!}#>f4O6S>sO2S>!&CI&>s!|~%!%N>1!|;'f7O2S>!$C;+>uQ>u!$]O0!t,%!#es$>v!|u-w!yp5!vB/!$]V0f:!u+,:!u+%:O1f8Q!%Mh'>x!t@,:O1!%+J&S>!&gs$S>zf9O2S>{!xn$y!s3%!+862>}O1S>~!wG$}!wG+!%-z&>~!%,H'>}!}h;!u91>zQ>y!t32?0O1S?1Q18Q?!%UP'?!%UP&?!u1+Q?!#Eo0!$v`%!$]F->kO1S?!+H6$!ve4>{O1S?3!uC$!s1$!$Ce%>!%'2&?3!uF,!$r-1S?5!uI/!$B1$>zO1S?6O2S?7!so$z!%/h$?8Q>z!u[1!$2z/?9!u$-gO1S?:Q!s:,8!u<&;!u<,!tK1!s]$xO1S?!%D-$?=!tK&!u<&!%SH&?>O2S??!tZB@!tF-!tZ$AQ!s:,iQ>lO1S?B!vp5f0Q!v_-9P!vS3!%B\2?<!t1$!u-$CO2S?DQ!tj:S?E!#`i3!tV&F!xH:!wO$G!$CS&!x?,!%UJ%S?H!xB6Q!t62!#GL'!#ZX&?B!#6R%?IO2S?J!$CQ9?GQ!xs%Kf0!uz5!t3+!%M[+!#8c$!u?1?!#E7&>zQ?H!$CU%!u$4!zA1!vf%LQ!z-B!tF&!{}5?7Q19Q?8!w;%M!x-A1if:O1!tB&N!z00!sA%!w1'OO2S?P!z4BQ!tc':Q!s2+!#:U$!xP6?<!w#$!t{$?!t{%R!t{G!|+%SQ!t\B!tY';!v>4=Q!t7IQ18!%^B%?T!t<;S?U!uu,V!tB'AQ!s2+!y-:LQ!w`7!ss,!v[@?S!vS$P!tO%W!snAK!tQ+!#>~&?X!sn$!$Y;@f;!#:%+;!#:%$;O1f9Q!%Gh2!s>%7!#9~%?!#G&$S?Z!y\,!sF+S?[O2S?\!$AF&?Z!%/#@?\Q?!'GK1!$AF1?W!#=''?WQ?W!$AF+>{!#=E+{Q>{!$3A:?AQ:>f9Q>fO2S?]O6Q?:Q:A!s8+^O6Q?;Q::!#BI'?_O6Q?F!s9$!#BT%?`O6!xd$!sf$2Q:E!sT,aO6Q?B!s9$!sT'b!t4%!t&$1=Q>mQ?I!$24$>lf8Q?I!$/r&>mO1S?cQ:J!s@$!$AV&!s=%dQ:L!s=,?;Q!tg'!t\%2Q!tI'!t>$!}33dQ?c!#6V%m!#5o&d!#BX+m!#4Q<!sy$FO2Q?JQ>!#ip0!%F31?:Q!#8#8|O1S?!#I6$!s1$!%0y%>!#cS&?e!#=I+!%G=1S?g!#=I5yO1S?hO2S?i!so$y!#=I%j!#?~3!#3%6!'f>,!t+/!#<p%yQ!#<a$k!srH!#@45f0Q!uX-!#<B$|!#4+:?DQ!t8:S?l!#52C!v~&!v,$m!#<#'!vu+m!#7t&n!vx6Q!t-2!#<#'!%vP&?2!#<#&oO2S?p!#<#:mQ!wQ%qf0!u_5!t3+!#<#Aq!tL'yQ?n!#<#&|!zT;?LQ!xZJ!zQ4?iQ19Q?j!w%%r!wa?N!t_'OO2S?s!t>G!#;D?h!#5]%k!tJ%t!tJ?SQ!t?I?!'nK3?=Q!t%AT!t%;S?u!uE3!#:l;!vW6!sd5!#:l>s!t@%v!sn@!#:Y??YQ!#9W$w!#9W'Y!#9WAwQ?Y!un2!#9W1v!#9W+vQ?v!#9W,|!#9W+|Q>|!#9W=!#9M&!#9C&!#7O$!#8}+!#7O$!#8_,nQ?o!#8_%kf8Q?o!#8_'nO1S?xQ:J!#U3%!#8_%!s=$yQ:L!s=,!t6+!t-&!z>3yQ?x!~~&!&Ld&?y!#8O+n!|y;1K!sy$;O2Q?p!#U30!%@pY>!&sk$!#Wv$tQ>vO2S?!$q5%?{!#\y&?z!#\y5?|O1S?}Q18Q?!#uj'?!#5F'}!%?b'?!#ui1!uF0!tX/?{Q?!#Cn1S?~O1S@0!t4$!$>i'?!$>i&@0!t4,!#u+1!%@p[!#hV=f3O6S@1O2S@!$u=&@!#j{%!%@i1!#gj'@3!#hNH!%@q%@!#kh+S@!&kC,@2Q@4O2S@!'VV%@7!#hM&@6f!%@u4@8O1S@9Q18Q@!%;7'@!%;7&@9!%?M'@!%;6HQ8nQ@!'Xb6@5Q@7Q@!'fe2@:O1S@;!tN$!#v#'@!#v#&@;!tN,!%;6@!%@u7>!+u5$@<!#fq&@=!#4H=!#ayE!t$%!#5y'!s?$!t#%>O6S@?O2S@!+7<&@?Q!%A$4@!'V<$@AO2Q@!+93$!s2$!#Im'@B!#bPH!sp+C!sb-D!xu-@Q@CO2S@!%;'%@Ff8O2S@G!xx$E!s3%!#q12@IO1S@J!wS$!%;''@!%;'&@J!tC&O2Q@I!x|Hf0Q@!&n16@DQ@FQ@!%Vl2@KO1S@L!tN$!%;E'@!%;E&@L!tN-!+8}?!#bSZQ>WO6S@MO2S@N!x5'MQ!%A74>W!wC%OO2Q@O!x5%OO!#bj1@P!#9r'@PQ@P!#bj5!so+Q!#bk+@R!zb5Q!#`X01!#bkG!zk,!s?,!t<%SO6O2S@T!tZ,:O1Q@S!v{%S@!+9T$S@Vf9O2S@W!yJ$U!s3%X!wz3YO1S@Z!wz$!+a@'@!+a@&@Z!s}+Q@Y!#8+Ef0Q@VQ@!$A|2@[O1S@\!t4$[!t4+[!t4'\!t4-!$@R1f!#c/3@EO1S@]Q!#Hd7@WO1S@^!t7$!s1$_!t:&!&F^&@^!t:-!&F^00S@`!uK/!#Le$@VO1S@aO2S@b!sp$!+fq%f0!so&S@cO2S@dQ@!';Q0!#ZU0@e!u8-@O1S@fQ!s:,8!uL&g!uL,!tZ1!s]$TO1S@hf0O2S@i!tZ/Q@h!t[+jO2S@k!t[Bl!tG-!t[$mQ!s:,iQ@FO1S@!+X-4Kf0Q!vp-@c!vc6!u+0@h!t1$!u/$oO2S@pQ!tj:S@!%4?218!tV&r!xY:!w_$s!#N?&!xP,s!v&+t!tn7!t72!#3f&@!%>3&@n!#7C'uO2S@v!#NA9@sQ!y,%wf0!t410!t4/!#NA@@!'7b&@VQ@t!#NA%!vq?f0Q!vh%xQ!z1B!tF&!|85@b!~o$d!w=%y!x0A!#`4%!tB%z!z30!sA'!w3&{O2S@|!z7B}!td'fQ!s2+!#N};@h!w$$!t|$!#N}$@~!t|>?SQ!tNB!tK'g!v14iQ!t%AT!t%;SA0!uT+A!t/+mQA!#O4@@xQ!w@7!ss,!#O4E@|!tO%2!sn@!#bgb!#9}+!s?,!x_$A3!#c$3QA!#Cu%SA!%9E%A5!yC,!sG,SA6O2SA!&+$'A!%k'21!#PQ0A7QA!%7r0!#PQ2A2!#=C'A2QA2!#PQ+@!#cD+@WQ@W!#JI:@m!#c&$@?O2SA8O6Q@f!#c&$!s8%9O6Q@gQ::!#Bz'A:O6Q@r!s9$!#C,%A;O6!xl$!sf$]Q:E!sT,<O6Q@n!s9$!sT'=!t4%!t&$1=Q@GQ@u!#QI$@Ff8Q@u!#QI&@GO1SA>Q:J!s@$!#QI&!s=%?Q:L!s=,@gQ!tg'!t\%]Q!tI'!t>$!|r2A?QA>!#6@%!%Pi&A?!#C0,G!#8,>nQ@rO2Q@vQ@!%DO0!#c'1@fQ!#7j8XO1SA@!uY$!s1$A!tY&X!tY'@!#=E,!'qf00SAB!#=E5UO1SA!w7$D!sp$UQ@cO2SAE!#?|3!~x7m!tv,!t+/!#<]%UQ@jO2SAF!sr1!#6wJ!tr$!uY-!#<-$X!w#;@pQ!t8:SAG!#5%C!w#&!v,$H!#;k'!vv+H!#7^&AI!tS7!t/2!#;k'!&&y&@]!#;k&AJO2SAK!#;k9AHQ!wS%Lf0Q!#ES2!t4,!#;k@A!&gJ&@UQAI!#;k&!vV=xQ!x\J!zT4ADQ19QA!%a{$AM!t3?z!y$'{O2SAN!y$G!#;/>AC!#5a%!%cT$AO!tJ>?SQ!t?I!{5/!{/+!t%AT!t%;SAP!uE3!#:x:!vW7!sd5!#:x=AN!t@%Q!sn@!#:x?A4Q!#9[$R!#9['4!#9[ARQA!%3_0!#9[3Q!#9[+QQAQ!#9[,X!#9[+XQ@X!#9[=!#9Q&!#9G&!#7S$!#9%+!#7S$!#8c,HQAJ!#8c%Ef8QAJ!#8c'HO1SASQ:J!#Uh%!#8c%!s=$TQ:L!s=,!t6+!t-&!}\3TQAS!#3$%!%H\&AT!#8S,H!yF;1K!~i$gO2QAK!#Uh0!#c/Y@!&q&,@NQ@QO2SA!#R0%AV!#c/&AU!#c/5AWO1SAXQ18QA!&o@'A!#J6&AX!#T]%O2QA!&o@1!uG0!tY/AVQA!#R'2AYO1SAZ!t5$!#S9'A!#S9&AZ!t5-!#S91!#c1J@!'b7$!$LaIHO6SA[O2SA!$Eq&A[!$La,@<O2Q@<!#X4$!$O#/A]!#c9H!#_o&A^!sb-!$Eq,A\QA^O2SA!$Eq%Aa!#c:&A`!#c:5AbO1SAc!v^$!$Eq'A!$Eq&Ac!t=&O2QA!$EqI@=QA!$Eq6A_QAaQA!$Eq2AdO1SAe!tO$!$Eq'A!$Eq&Ae!tO-!$Eq@!%7NI=FQ19Q=L!$W1$C!u<5=Sf!%67=1=Q>4Q!$ka':HQ>3f!s7+!%3|%>1!sH10!sH2>Q>!'yx%<mQ>7!%4#/=rQ>6!s@%=qf4Q>6!s@+zQ=w!s@&yf4Q=w!s@+i!st+=h!%4#/=rQ=x!%3<$!st$=x!%3z'SQ=p!s@$f5f4Q=p!s?/g!s?-g!s?%TQ:J!&vn$O6Q1GQ1SO1SAfQ<r!s<,5!s<&gQ<t!s<,!#3b-RQ1T!%3A01S!|6'g!$h$-TO!s'$!zy$!|6$TO!$X+6!,Tl6TQA!+iv$AhO2f1QA!&162Ai!sE%j!#iA%!~;/!t^0Af!$mf$AiO6SAkO2SAl!sD'k!t|-AjO!s'$6!s,%!t|1!~%7AfQ!tS'm!sS&!}s%lQAmO2SAn!ul%A!'B$1SAoO1SAp!|<$!$KO'A!$KO&Ap!s}&O2QA!+khJ!%'{/>FQ>@!w-0=!%6_'>D!uI9>6!{T,><Q>!&+62AqO1SAr!u&$!$L+'A!$L+&Ar!$g<%O2QAq!u&M!%3>%!}[;3!'C;$Q:HQ2!wn$!{y%3\Q<mQ2;!s8,2tQ:>!,:#'As!#=e$1YQ3]!#85'Q3]O1Q1G!s-$SAtf!,V083^QAt!xD%uO2f0QA!%:S01O6SAv!vj$:>Q3]Q!s3$6Q1?Q1:Q2:O2g02Hgf4f3Q2:!},%;Q:J!'0<$O6Q1Dg02JE!s6,8Q1>Q2sQ2aO2SAwO1Q::!s6'!sF,mQ2XO2SAx!sF&!s6%!ur%!ug-2!+%t&2DQ1<f2!|n&!$~;%!,GD%AyO2SAzQAyO6SA{!uC'2sQ!s3$!sr+!&,,&2?!sr-2AO2Q2AO6SA|O2SA}O1SA~!wF&A|!tb%nQ:>!,Aa&!sv,m!wS'P!tj6!,Ms%B0O2SB1QB0O6SB2!tj+mQ!s3$!sr'1!'?K'F!sr/MO2Q1MO6SB3O2SB4O1SB5!tZ&B!w6&GQ!w'$<f!w'/GQ!vx$<f!vx-1GQ2sO1SB6g028OSB7!yy'!sC&mO1SB8QB7!ua/5!s[&9g02:0SB:!s[/5!s[&;QB:!s[/!#6]1M!#Pm&1>QB!#[?$QB5!#6;1B0!#5Q3!w$+B;!v4%!vg&O2SB<QB!s{$8QB!%8x%!#517!,Og$!$;c&B8!w^&O2SB=O1!se$!,4C%>QB!%GR%B!$l{2B>O1SB?!sT$!$oD'B!$oD&B?!s{+QB!$oDJ!%AS22A!vB-A!+<j%A~!vB2A!+>l4!|0+B9!vB%!{o&O2SB@QAy!vB&@!vBD!+[G&B6!|f&O2SBA!vB&A!vB+!+5l%B!$o\2BBO1SBC!sT$!+5l'B!+5l&BC!s{+QBB!vBMf3!#[l%QQ10g02;RSBDQ1:f2f1f0O4Q19QBDf4!s6'!sV&i242cppB0124i251e!s1$5i263src!s3$6i271t!s1$7i281s!s1$8o").
Qed.
Lemma uw_core_check : forall s t src e cp, uw_core (iset_check s t) src e cp = iset_check (uw_core s src e cp) t.
Proof.
  ltac2:(KReplay.run1z (kr_t_InflateHmBridge ()) [] "#,yPp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2g002FS10g003gS11g01GfS12Q11Q11g00;:S13Q12g01I5S14!s<$1JIS15g00GZS16Q!se$HXS17g01KdS18g02KfS19f4f3O2S1:O1S1;g00J]S1<O2g01M>S1=g01NZS1>g01P6S1?Q1:g01QRS1@g00I5S1Ag00J8S1BO1g01RcS1CQ!su%DO2O2Q1<!s'+:n010!s#$20000S1EO1S1Fg01T=S1GQ!s6%Hf2g00LjS1If1f0O2S1JQ16!ud%K;S1Kf0g00KXS1LQ1IQ18!s_&MQ1HO2O1S1NO2f0Q1N!t>01S1OO6S1P!vK$05[S1QQ10Q!v>&1UWS1R!st$6!s=$7!s2$9f5f4O2S1SO1S1T!u@$S1UQ1=Q1>Q1?Q1SQ1@Q1AQ1BO1Q1CQ1SO1!up3S!up3VO1S1Wf1O2S1X!ss%g01V4S1YQ1VQ!x5$Q15Q!sO%ZQ1<f3Q1If2Q1WO!s'$6O2S1[!t^&\!tz$[O!sv$]!uI'0H:S1^!u@$LQ1If1!ve%Q1Kf1!s9%Q1WQ1G!t4&_!v[%`O2f1Q1`!v[3a!sE%b!tA$O1S1c!u{'YQ!u+0ZQ1_!t|&!uW%dQ1aO6S1eO2S1f!sM%f0!uJ/bO2S1gQ1b!uM%h!s8$!uJ$hO1O2!wY'Kg01WQS1i!wj-G!tQ$fQ1Lg00>NS1j!s:$fO1Q!u%%O2S1kO1!st$k!st%>Q1k!w`&k!u]-101S1lO1S1m!sT$l!sT%=Q1l!vM$jQ1m!s{+Q1l!sa3n!s71!s41Q19!u+'!y|3f5O1!x7&o!yo+f5!yn1f5!uA%pO2S1q!sU&r!s-&sf5!yx3tO1S1u!wG%v!wp-t!ys-!sJ$w!wO/uO!s'$!wL$x!t'&y!t}$x!tM%z!u/'!ynBu!wL$!t/${!yE%|!yn%|!tw3}!sE%~!yn'20!yn1!u#+wQ1{f3Q1dQ1}O6S21O2S22!uE,22!ve$!uB+~O2S23Q1~!uE$24!s8$Q18Q24!yk0Q!yf522!x_'G!s}&}!ya&2!wr$8Q25!ya'25!ya%25!x~226O1S27!sT$6!ya'26!t$&27!s{+Q26!sa38!ya?f4O2O3i201apB0120Q13Q1!v$-!yr/4!yr'29!yr,4!yr2!v/$S2:O2S2;!sU&<!s-&=f4!wy22>O1S2?!v;$!s1$@f2Q!#7K&Q1Kf0!xt'8!sG&AQ2@!xK%BO2f0Q2B!sy3CO6S2D!u<$!#7<+Q1XQ!#4}&Q!#3v/!#3L%Q1e!x`&!#3C'2E!#3U$2F!tM$E!uP%GQ!}TLvQ!{K+!zI/!z$'!#4g&!yp-H!yp,H!x>%!x,F!x$-1Q1H!s+$!up=2G!zm?1f!yk%f0!#5J+2I!zg&I!zg+I!zg&I!z+3JO1S2K!sT$J!zg+J!zg'K!#5J+2J!uO?!vq[Q21!vr4L!}v&M!td$L!uI%N!vxHi211z!v}$1!v}&2@!v}hQ1_!v%&S2OO2S2P!w%&PO1S2Q!w+&P!|F&RQ2P!w/3SO1S2T!sZ$S!w/+S!w/'T!w/-S!w/f2N!uL?!#5:&f0!#54,U!uH&U!yK+U!yK&U!uB3VO1S2W!sT$V!uB+V!uB'W!#54,V!uBM!|&-!x''!wA&HQ1O!wA%X!x;Yf0Q!wj$!w_8YO1S2Z!uC$Y!uC+Y!uC'Z!w_-Y!w_~!w_1Q1{!vc&S2[O2S2\!wc&\O1S2]!wf&\!z,&^Q2\!uL3_O1S2`!sZ$_!uL+_!uL'`!wi-_!wif2@Q2C!t}%a!|~Z2O!wj>bO1S2c!uD$b!uD+b!tK'c!wj-b!sa3d!s73e!wpaf0Q!wG$!w<8fO1S2g!tv$f!tv+!#3I&2g!w<-f!w<aM!w+7=Q1\f0O2Q!uZcQ2[!u[>hO1S2i!u[$h!u[+h!u['i!u[-h!sa3j!s73k!ua5S2l!ud38Q1YQ1EQ1PO2S2mO1S2n!uw;Q1WO2S2o!z0,1=Q2F!v6%d!w-?Q!tG,S2p!w0,!s2+2A!tC6!t84!tO&q!t<BS2r!w]1=Q1y!tt%k!xnE!v0$2>Q2DO2S2sO1S2t!tk,!t%7Q1uO2S2u!xk,1=Q2M!t@%j!z>KS2v!v',!s2,n!v7B2q!y~:O!tN%!~R7wO1S2x!y}$w!y}+w!y}'x!~R-w!|ZM!v60!v'4!vB&y!v/N!ux't!ux\!x;$!#34$!u~8zO1S2{!u~$z!u~+z!u~'{!u~-z!u~f2y!tv:[!wp%!~o7|O1S2}!tp$|!tp+|!tp'}!~o-|!tpM!~i%~!{_3C!#LD$!w22!#S]-!#Z?:f0!#Z9B30O1S31f!u9&!#F$$30!#Ms+!sG%2!#Px,31O!s'$6!s{'!s7$!tX&!#S-@31Q1G!sy&3O2O1S34O2f1Q3!#N301S35!sE%6!#S-%Q!#S'-!tn+32Q33!#S'$35O6S37O2S38!sD'7!u+/6O!s'$!s,&!u+1!#?~1!x3$33Q!tS'9Q18Q38!xV%>Q1>Q38Q39O2S3:!uy&:!y723;O1S3<!s_$;!y7'3;!t&'<!t&&O2Q3;!{%~2[!za$!zI&!{/63=O1S3>!tv$=!tv+=!tv'>!{/,3=!{/R3?!#7h3!{/D7f0!zg&!{6/p!{&B@O1S3A!{&2@!{&-!sG$B!x|/AO!s'$!{&,A!{&LA!{&$!sy$!#D-$3D!{&%D!{&3E!sE%F!{&8!tn'3BQ3C!{&&EO6S3GO2S3H!sD'G!u+/FO!s'$!z}$F!u+2!{&8CQ!tS'I!xQ$H!{&/HQ3IO2S3J!uy&!#RL1S3KO1S3L!s_$K!y2+K!t&'L!t&&O2Q3K!{&N!y-20Q19Q2;f3O2S3M!s6$!y4;!#ae%!y:&S3N!y#;OO1S3P!y#2O!y#-!sG$Q!vy/PO!s'$!y#,P!y#LP!y#$!sy$R!w3%S!y#%!tf4T!sE%U!y#8!tn'3QQ3R!y#&TO6S3VO2S3W!sD'V!u+/UO!s'$!y#$U!u+2!y#8RQ!tS'X!xF$W!y#/WQ3XO2S3Y!uy&!#Oc1S3ZO1S3[!s_$Z!y#+Z!t&'[!t&&O2Q3Z!y#Ri221i!y+$2!#Cv,!#55$!#`X&3M!xf&!#Ok$!#pp43]O1S3^!#3h?!#hA'9Q1qf4O!#3`@_O1S3`f1O2S3a!yb-_!yb-!sJ$b!w\/`O!s'$!yb,`O2S3c!yeJ`!ye$!s|$d!wq%e!ye%e!#3f2f!sE%g!ye&S3h!yh1!tt'3bQ3d!yh&fO6S3iO2S3j!sD'i!u2/gO!s'$!yh$g!u2+k!yk@!s}$!tO$lf0!ye,jQ3lO2S3m!w}&nQ3m!yh3oO1S3p!yh$o!yh+o!t#'p!t#&O2Q3o!#3i\!#L563aQ!wX+3hQ!uX;3l!x=&!u37qO1S3r!u3$q!u3+q!u3'r!u3-q!u3N!#D/1!#5v$<!#5v$s!s6$!{B?!#</'!{24tO1S3u!#5k1!#p-,!sG%v!x{/uO!s'$!{/,u!#5kKu!{+$!sy$w!y2%x!{+%x!tf3y!sE%z!#5k7!tn'3vQ3w!{%&yO6S3{O2S3|!sD'{!u+/zO!s'$!{%$z!u+2!z~8wQ!tS'}!sS&!{#%|Q3}O2S3!#qc$Q3~!xo240O1S41Q18Q40!xo'4!#l}$jQ41!s}&O2Q40!xoN!#CkVu!#Cf942O1S43!tq$2!tq+!#_Y&43!#Cf+42!tqMf4O2S44!zf&2!zf-=f3O2!zcAf0!z[545O1S46!z[145!z[,!sG%!#IG-46O!s'$!z[+!s7$!z[H46Q1G!sy&8!xg$49!z[$49!tf3:!sE%;!z[7!tn+47Q48!z[%4:O6S4<O2S4=!sD'<!u+/;O!s'$!u3$;!u+2!z[748Q!tS'>!sS&!z[$4=Q4>O2S4?!ut&?!xh3@O1S4A!xh$@!xh+@!s}'A!s}&O2Q4@!z[N!xd-2!zf%6!xZ;f!y%$!#I@&f6!#w+16O1O2S4BO2S4C!#8q$4D!s-&Ef5O2S4FQ19f6!s2%G!wa3HO1S4If2!yI0H!yI-!sG$JQ1<f4Q1If3Q4IO2Q4I!yI-I!yI82!yI,2!yI'I!yI$!sy$K!wU%LO2f2Q4L!tf01S4M!sE%N!yI8!tn'4JQ4K!tf&f2O2S4OQ4MO6S4PO2S4Q!sM'P!u5/NO2Q4N!yR%N!u52!yR8KQ!t\'R!sS&!yR%QQ4RO2S4S!u}&!#q51S4TO1S4U!yR$T!yR+T!s}'U!s}&O2Q4T!#5/W!y;04Ef6!xK3VO1S4W!xK2!$2H,!sG%X!v</WO2Q4W!xK-W!xKLW!xK$!sy$Y!vN%Z!xK%Z!tf3[!sE%\!xK8!tn'4XQ4Yf4Q4OQ4[O6S4]O2S4^!sD']!u+/\O2Q4\!xB%\!u+2!xB8YQ!tS'_!sS&!xB%^Q4_O2S4`!ut&`!xB3aO1S4b!xB$a!xB+a!s}'b!s}&O2Q4a!xBMf5O2O3f!$&r'5Q1rO1S4c!$$j3!xa$4FO1S4d!{X%e!xI-F!xI-!sJ$f!vC/dO2S4gQ4d!xL-d!xLLd!xL$!s|$h!vX%i!xL%i!xL3j!sE%!$5D$O1S4l!xO1!tt'4fQ4h!xO&jO6S4mO2S4n!sD'm!u2/kO2S4oQ4k!xR%k!u22!xR8hQ!tY'p!us&q!xU'nQ4pO2S4!$4z$Q4r!xU3sO1S4t!w3$s!xU+s!t$'t!t$&O2Q4s!xUMS4u!}t34EO1S4v!x9%w!x9-E!u}%!$+h$!u|'vO2S4xQ4v!x0-!s:$y!x3Jv!x3$!tB$z!v9%{!x3%{!x33|!sE%}!x3+~!x31!tn,4z!x2&|O6S50O2S51!x2&5!u40}O2S52Q4}!x2%}!u4'53!x5@zQ!t[&54!sV&5!x5&51Q54O2S5!#cf$S57Q5!$5+258O1S59Q18Q5!#bZ%=Q58!t'&59!t'&O2Q58!}gSpB!$0]-G!}k%5:Q!#M;'!x^/!xL7!}_$DO1S5;!vG%!xK75<!xKKf0!vF%=!xB$5=!xB25>!sE%?!xB'5@!xB8Q5;f0!xB%5>O6S5AO2S5B!sC'A!xB-5?O2Q5?!u$$!s2$!u$%C!x?>f0Q!tW'D!sU&E!x>'BQ5DO2S5!#`z$S5GQ5F!x>3HO1S5I!x>$H!x>+H!x>'I!t'&O2Q5H!x>X!#v$-!x>$J!x>91Rf0!}m$5K!xG6!x?'1If3f!{z$Lf0!xG+!s8%M!xFHf0!}j$!y<$N!vV%O!xN%O!xN3P!sE%Q!xN+R!xN;Q5N!xO&PO6S5SO2S5T!sD'S!xO/QO2Q5Q!xO%Q!u0'U!}g?5NQ!tX'V!sU%W!xN'TQ5VO2S5X!xN&YQ5X!xN3ZO1S5[!xN$!#^\'5!#^\&5[!t&&O2Q5!#^\J0!xN6!#<S$sO1S5\!#<S2!#<A6!#7-&!#<-<!#;+9f0!#;'05]O2S5!#@T&5!#@T%!#:yH!#:^'5^!#:^$5_!tU%5!$0Y1S5`O1S5a!vd$`!vd+`!vd'a!#:^+5`!|4M!#:[3!zS$b!{l%c!{lBQ5bO2S5dQ5b!v^,!s:%e!#57H5bQ!{h'f!{h%f!{h3g!sE%h!{h+i!{hEgO6S5jO2S5k!sD'j!u,/hO2S5lQ5h!{k%h!u,+m!{lC!t\&n!sV&o!x+'kQ5nO2S5p!{m&qQ5p!x/3rO1S5s!x/$r!x/+r!t''s!t'&O2Q5r!#5=PS5t!#:X5!{p$u!#5@+!{p=Q15!#?$$5v!{yC!#E%C!#:O&w!x=%w!x=3x!sE%y!x=&!|o8Q5v!#:L'xO6S5zO2S5{!sC'z!x9/yO2Q5y!x6%y!#DqDf0Q!tQ'|!sR&!x/%{Q5|O2S5!#AT$Q5}!x+3~O1S60!x+$~!x++~!x+&6!s}'O2Q5~!}5N!x$+!#:B-sO1S6!#x^3!#:3/!vH,!v'%!#:&3!wvHf0Q!#Dc%62!wv$62!wv26!$#t$64!wvB!#Da'63O6S65O2S66!sD&65!ww-64O2Q64!tz$64!tz1!#DZ9!tR'7!#jb,66Q67O2S68!wv%6!#Cp1S69O1S6:Q18Q69!wv'69!wv':!s|&O2Q69!wvJ0!wv5!#Zg$YQ1s!v$'\Q!#]j+6!t,$1O6S6;O2S6<f4O2S6=!s^$!}J/wQ1=Q3NQ4v!#9r+~!w1D4|O6S6>O2S6?!w1'>!x}&!#Hb$S6@!#He-!w-6!#HG'6?!#HG$6A!vo&A!vo3BO1S6C!vo$B!vo+B!vo'C!#HD+6B!voW2!vo<5u!#ay$1!#c5261Q5u!y2%!$#P$6D!z}3EO6S6FO2S6G!wC%H!wC91!#uO$!#9F-v!#I61S6If5O!#I=-6J!ws5f0Q!w;Lf0!w:&K!w:&!#~l1S6LO1S6M!w:$L!w:+L!w:'M!w:-L!#3{V!w:16G!y\'F!{'-!#3/$1Q6!$%f$6NO2Q6NO6S6OO2S6P!vu%Q!vu6!v=4f0!zJI!wP+!{C%R!w=$!vH%!#`#%6!#`#26TO1S6U!vH$!#`#'6!#`#&6U!vH-!#`#1S6V!vKU>Q6!$]n%6W!uw%X!yn8f0!y@&Y!y@4!w9%R!yD$S6Z!uZ$!v<,!tc>0!tc>PQ6NO2S6[!tc%\!tc8!sS'!$Zf$S6]!tJ%!tv$^!tv,6Y!tT10!v9LG!#@b&u!yL+_O2S6`!td%a!td6!tG/!tp,Z!#V`$6b!tp-c!yP93Nf0!~[3dO1S6e!y&$d!y&+d!y&'e!y&-d!|Lc>Q6!#b>$S6f!$%s$!uY@!u<:f!ss+R!{V&gf5O2S6h!wN1S6iO1S6j!uQ$i!uQ+i!uQ'j!uQ-i!uQc=Q6WQ61O2S6k!uQ9f0!uPD!uN'!$&q$!x=$6!$O826lO1S6m!uK$!$pB'6!$pB&6m!uK-!$pB26n!|=U=Q6[!uN&o!wy:!sM&]!z9$!wP%p!ua+f0Q!tE0!|-D!#QW$qO1S6q!#QW3wQ!t%-!tG'b!tG+Q6!$hFI!#Ns6!#RH&!#Nh66r!s_'!#Mn8f0!#Mm06sO2S6!$#d&6s!t$&!#Mc56u!xx7!#MH&6t!#MH$6v!|E&wQ6v!xD3xO1S6y!y#$x!y#+x!y#'y!#MH+6x!{LM!x6%z!#MH/2Q!#k_4!xn%4y!#>3$!w`-53!s9-!{M557!sE%9Q56f5O!#~|1S6{O1S6|!uK${!uK+{!uK'|!{L-{!}qN!xo@Q15Q4CO1S6}!xx<!xuAQ6}!xv2~O2S7!$JN&6~!xv<!xs?70!xs%7!$sb$Q7!uL2S72O1S73Q18Q72!vK'7!$'+&73!xp,72!xpQ!xm215!$|+$!xq75<!yI$74!}V31!#W'6!#Hl/7!s_$!#Lw&75!#Hl/!#>/-!yh@!vK&6!#8b$77!#6B+19Q77!y{678O1S79!vV$!#jA'7!#jA&7!#jA,7!#jAMS7:Q!|G21Q1<Q!#Q_'7:!zFDf6O1!#4<<7;!u{'!#[~B!#Vf%7<O2f2Q7<!tx-000S7=!sE%>!#Qn%S7?!wx9!t`%!#Vm&7=O6S7@O2S7A!w{'@!#Qt,7>O2Q7>!u+$!s2$!u+%B!x%6!#Vp,!t['C!sU&D!x@'AQ7CO2S7E!#5Z$7FQ7E!w93GO1S7H!x8$G!x8+!#B@&7H!t'&O2Q7G!{hX!#Vw&!#oK-!{d+!{Z+5@!{p$C!zf;E!sE$G!#5P'F!zS7IO1S7J!uA$I!uA+I!uA'J!#lV+7I!uAM!z00!yVM!y-+K!yW%K!yW3L!sE%!$GA$!#XG2!{674OQ7LO6S7NO2S7!$K;&7N!yU/MO2Q7M!yU%M!#5w<!#XL'1<Q!tW'P!sS&!yP%OQ7PO2S7!#m/$Q7Q!w23RO1S7S!w2$R!w2+R!w2'S!s}&O2Q7R!yM`18!#@a$7T!yU?!#zcD!#g,%7U!wU%U!wU3V!sE%W!wU+!#7$<!#:F&7VO6S7XO2S7Y!wT'!$/?-7WO2Q7!$/?$!s2$!#7/=!#g'-!tZ'Z!#R#%!#7G'YQ7ZO2S7[!#7G0[!{r7\O1S7]!wf$\!wf+\!wf']!t3&O2Q7\!{rXK!#6|BLf0O6S7^O!#tn,7_!wvH!$G1%O1S7`!wu%`!wu3!%$m$7!|u,c!|OIaO6S7dO2S7e!wy'd!wy/bO2Q7!#9+$7b!u+'f!|QC!t\&g!sU%h!wv'eQ7gO2S7i!#6}%jQ7!#MD1S7kO1S7l!wn$k!wn+k!wn'l!t&&O2Q7k!wnJ!#tj%S7m!#7$2J!|Q35KQ19Q5M!zS-5R!s9$U!#7/:W!sE$Y!#7/'X!z;7nO1S7o!uK$n!uK+n!uK'o!#w7+7n!uKM!z;,!#sQ%CO1S7p!$9a1!xg7!xI%pO2Q7p!#>O+!s7$!#3EG7p!y}+q!zN%q!zN3r!sE%s!#7tOrO6S7tO2S7u!zK't!u$/sO2Q7s!zK%s!u$2!zI;!tW&v!sS&!zG%uQ7vO2S7w!up&!$t31S7xO1S7y!ww$!#Lw'7!#Lw&7y!s}&O2Q7!#LwQ!#7t2p!zA4c!y]$e!zA/i!s9$m!zA;o!sE$q!zA+p!zA7zO1S7{!uH$!$t8'7!$t8&7{!#IO,!$t8N!|b22Q!#Sp4!uG%6r!uG46u!uG@6w!uG'6v!uG7|O1S7}!uG$!$tg'7!$tg&7}!uG-!$tgM!|b04B!|ZK4BO2Q4B!|Z,4BO2S7~!|]I4B!|]'80O2S81f2Q8!#_C282!sH%3!sR+4!|cH82O6S85O2S8!#M,&8!#r~-83O2Q83!u1$!s2$!u1$87!|fB!t]'8!sV&!#=&&86Q88O2S8!$sV$S8;Q8!$sY28<O1S8=Q18Q8<!x%'8<!t'&8=!t'&O2Q8<!ws?S8>!vC0!#85$8!$^q&0S8@!#P|0!s6&!#MZ0!zd/7;!zQ-7?!s9$B!zd:7D!sE$F!zd'7E!zd68AO1S8B!ua$A!ua+A!ua'B!#Jl+8A!zdN8!$aM2!#D<4!#:i$7_!uG/!uZ%f!uG;h!sE$j!uG+i!uG7CO1S8D!uG$C!uG+C!uG'D!#=6+8C!uGJ0!uG0S8E!#5r+8EQ1RQ1p!$YE$!$TQ2!$TE/Y!s/'?f7!$TN17O1O2S8F!}S'!zW%G!|>,7!|>%5Q1If4Q!sO$8F!~',8FO2S8Hf6O!#;f63!~/,3!~/&8!$v#&S8IO2f3Q8I!~+3J!sE%K!sO+L!uB1YQ!to<f3O2S8MQ8JO6S8NO2S8!#Lk&8N!u>/KO2Q8K!~8%K!u>+P!u>/!~<;!tm&Q!sZ&RQ!#HC'8OQ8QO2S8!#rx$S8T!sv%9Q8Sf6!yF5UO1S8V!yF$U!yF+U!yF'V!t9&O2Q8U!yFN!#7M&f0Q8H!u7&8LQ8P!uO68RQ8TQ8!#tp28WO1S8X!th$W!th+W!th'X!th-W!thMf6!$PU$g00:AS8Y!t[$9Q7~!#4J$ZO!#;c&8ZQ8ZO3eQ81!{@5!yw0!#O:$!#Y%$!yv%!{E18!{E%[!ya+\!z'3]!s>%^!sH+_!z'3!|J+8Q8[!|61`!zE,8!zE%6Q1I!%dM%8aQ8]O6S8bO2S8c!zE'b!sM,Q8^O2Q8^!zE%!s2$[O2S8df7!zEE!u/&e!sZ&f!zE-cQ8eO2S8!#oG$S8h!sv%9Q8gf7!zE5iO1S8j!x[$!#qv'8!#qv&8j!t9&O2Q8!#qv?!z7+Q8_Q8d!z+7fQ8hQ8g!tO3kO1S8l!tO$!#LF'8!#LF&8l!tO-!#LF?f7!$WM&!#41-f!$1$$8m!xP+n!yk5!#6,2!xd-9!yi29!yi%oO2S8!$;h%8!%bZ%8r!x~,9!x~%7Q1I!$cc%8sf5O6S8tO2S8!#I;&8t!sL,!u$&5f!%3X$8vO2S8wQ8!$N0$8vO2Q!tE%xf8!y6C!sj'y!sY&z!y5-uQ8yO2S8{!u+&|f8O2S8}!y8${!s3%~!|6290O1S91Q18Q9!$ol'9!$ol&9!#I6$1O2Q90!y:Hf0Q8x!y97zQ8|Q8!$UF292O1S93!tM$2!tM+!#kB&93!tM,!#kA?f8!y8&!#4''!#9L/!~,78af4O6S94O2S9!$lz&94!}{-!#48%f4!w8$96O2S97Q9!$ns$96!~4&f7O2S98!#5:'98Q98O3e!w{0!si&9!~2%9:!zg5!vK/!#}8'!#=z1:!zp2:!zp$9;O2S9!$+X%9=!s-&>!ui,:!ui%8Q1If7f!u=$?f!u<$S9@!tr,6!tr%AO2S9!#Hk$S9Cf9O2S9DQ19Q9B!s3%E!x13FO1S9G!x1$F!x1+F!x1'G!t#%O2Q9F!#3^:!ur19CQ9!%db29HO1S9I!t3$!$T,'9!$T,&9I!t3,!$T+1f9!$ci,1Q1iQ8{O1S9!#XU3!tR%9DO1S9K!t6$!s1$L!t9&D!t9'K!t9,!$7o-100S9M!uI/f0!sl$CO1S9NO2S9O!so$!#De%f0!w7'PO2S9QQ9C!ui1!u/%!#DN%9R!u6-uO1S9SQ!s:,8!uJ&!#G6,!tY1!uP$@O1S9Uf0O2S9V!tY/Q9U!tZ'WO2S9X!tZ11!tZ3Y!tF-!tZ$ZQ!s:,iQ8|O1S9[!v~5f0Q!vm-9P!va3000!u'09U!v_$!u-$\O2S9]Q!tj:S9^!#gX4!tV%_!xV:!w]$`!$C3$!xM/`!v%'a!xP6Q!t62!#3p&8!#T1&9[!#7F%9bO2S9c!#7v$!$|>1KQ9`Q!y%%df0!uz5!t3+2!vs-rO1S9e!uC39d!tP&9CQ9aO2f9!u+7!zS1!vj%fQ!z2:S9g!vj2!|:59O!~o$Q!sV%h!x5A1iQ9>O1S9i!tI&j!z;1i!w8'kO2!z8Bl!t`'SQ!s2+!#R54!yQ%9N!#AQ$9X!tt%m!}f6nQ!uc418!w2&o!|[-n!uG1<!|S%p!w?'AO2S9q!vl:r!vl3!#Ql39VQ!tl6!tA2!{q$>!#8?$sQ!t<:!vH,t!t<'ZQ!s2+18Q8qO1S9!$Sv39]!tP8!u25!z?5fQ!xnD!u2%=!u2%v!u2;S9w!u5,x!xK,!s2+!wX/!tK&p!xO$q!se%y!tU4S9zQ!s|,!u|-pO1S9{!su4sQ!sk6!u|6!v^-9z!ub7<!ub%|!wnC!sw&8!uP5v!tYJ{!tY?!#>X$}!yDE~!tW,9~!sc&8oO2S:!t_%!#Gy<!#@/0;!#@/1;!u~$:1O!#Ms-:!%}S+f;!#@%$9Q1If8f7O2S:3f7!#W+$!#?~&7!~|$:4O2S:!&#e$S:6Q!s6%7f:!~D%:6f:O2!zD:f0Q:7Q:!%$51f:!#Db/9y!#CI+yQ9yO3e!s@'D!s@,DQ9DO3ei231bn0112301!#?O$pB2123Q9{g01XkS:8f9!vb&9O6Q9ug01ZKS::Q!#J{&:;O6Q9{Q!sF%og01[kS:<Q!#K;&:=!s^$Q!sN%Zg01]KS:>Q8rQ8tO2S:?O6Q9eg01^l!s[,@O6Q9Sg01`LS:A!sS,B!t3$Q!s{%TQ::!#JM':CO6Q9_!s9$!#JX%:D!tA$Q!t1&Q!s|%Jg01amS:E!sa,FO6Q9[Q:E!sa,G!tO$Q!t?$1=Q8}Q9bO2g02MBS:HQ8|f8Q9bO3O6!}A$}O1S:Ig02N`S:J!sE$O2O6Q1i!sB&Kg02PAS:L!sB,9TQ!u'+!tx$JQ!tX+GO!#G}3:KQ:I!#=~$8}!yn&:K!#Jx'8}!#6w=9[Q9_O2Q9cQ8!#jq00!#K:$e!#:1+1!#?O7EO1S:M!~u$!s1$N!#?X%E!tX'M!#E#+!$0f00S:OQ!#E#4BO1S:PO2S:Q!so$BQ9!s4$R!#G\3!#3q59Z!tu,!t+/!#D@%BQ9WO2S:S!sr11!sr9!#Gj5f0Q!uX-!#Cj$E!#8k:9]Q!t8:S:T!#;}C!v~&!v,$U!#CO'!vu+!#FR&:V!vx6Q!t-2!#CO'!$@q&9J!#CO%:!v-$X!#CO9:UQ!wQ%Yf0!u_5!t3+2!#<-;:Y!tH&9BQ:V!#CG&E!zP;9fQ!xV:S:Z!vP3!zP4:QQ19Q:R!sV%[!w`?j!x}'kO2!xzG!#Bd::P!#7F%S!tC%\!{K6]Q!u25!#;X,:]!tf-p!tf'AO2S:^!v%:_!{\>!{V+!tZ6!t7-sQ!t+:!#>K=!{<,!t%6!tc5!#B'6!w\Av!tc;S:`!#=d':a!wZ,!s2+!#As::^!se%b!tE4S:cQ!s|,!#?V5!vG,!sc5!ud6!vF-:c!uJ-|!w/J!#A[7!tII{!tI:}!tICS:d!tL,:dQ!#AE?:5!#?{%e!#?{'5!#?{AeQ:!&Eb1!#?{1:b!#?a':bQ:b!#?{,E!#?{+EQ9EO3e!#?v9!#?G%!#?/&!#?W'Q!#?G1!#>+1!#=Y%!#>r-C!sN7!#<j&!#>1,~Q:WO2Q:HQ8{f8Q:W!#>+'~O1S:fQ:J!#bn%!#>#%!s=$gQ:L!s=,!t>+!t-&!#6w2gQ:f!#=j%!$u6&:g!#=j+~!~7;1KQ9JQ9TO2Q:X!#bn0!#=j+!vh8!tP2!#c`'9!$Jn$>Q1>Q95Q9!|^$!$~H$S:i!#kh&:h!#kh1!|q$jO1S:kQ18Q:j!#]l&:j!uF'k!#an$O2Q:!%}51!uF0!tX/:iQ:h!t43lO1S:m!t4$!$]I':!$]I&:m!t4,!$]H1!#k>$!v+E8!#R~$!#wnB8Mf3O6S:nO2S:o!sG&:n!#wd-mO2S:pQ8m!#j8$m!#wg&:q!#wgD!#l~%:r!sY&s!w],:oQ:rO2S:t!w]&u!#wf&:t!#wf1!vO$vO1S:w!vO$v!vO+v!vO'wf!$w<&:!$[S1!wk;8nQ:!&%E6:sQ:uQ:t!tN3xO1S:y!tN$!$6H':!$6H&:y!tN,!$6G?!#w=$e!#}O18I!vE%!%_X&S:{!#5'=!x@,!#oi68!%E0$IQ8o!st+|O6S:}O2S:~!xQ'}!#oq4Q:!%AR$;0O2Q;!$~T$!s2$8oO2S;1!#ooD!sh+!sZ'3!x^-~Q;2O2S;!$~P$S;5f8O2S;6Q19Q;4!s3%7!vL1S;8O1S;9Q18Q;!$W5';!$W5&;9!t?&O2Q;8!xeHf0Q;1!u;6;3Q;5Q;4!tN3:O1S;;!tN$:!tN+:!tN';!tN-:!xe@!#orVQ8\O6S;!vK$!%]Q&;<!#os4Q8\!w<%>O2Q;!$Vb$!s2$!#oq';?!#:7';?Q;?!#oq1!sg+@!#or$;A!z<5!vL/!#or1!#o>79?!zE&9!%`8&S;BO6O2S;C!tG,;B!s@%DO2S;!$Ws%;Ff9O2S;G!y/$E!s3%!#mX1S;IO1S;J!w_$!$Ui';!$Ui&;J!t$&O2Q;I!#7MEf0Q;FQ;!$Y:2;KO1S;L!t4$!%|^';!%|^&;L!t4-!$|p1f!#oI3;4O1S;!&A%4!tS$;GO1S;N!t7$!s1$O!t:&!$ZN&;N!t:-!$ZN1S;P!uK/!#QI$;FO1S;QO2S;R!sp$!#r[%f0!w;+SO2S;TQ;F!u17!#BK%;U!u8,:~O1S;VQ!s:,8!uL&W!uL,!tZ1!uR$CO1S;Xf0O2S;Y!tZ/Q;X!t[+ZO2S;[!t[B\!tG,!t[%]Q!s:,iQ;5O1S;!%yd4Kf0Q!vp-;S!vc6!u+0;X!uR$!u/$_O2S;`Q!tj:S;a!#N428!tV&b!xY:!w_$c!#R{&!xP,c!v&+d!tn7!t72!#3K&;5!sf'^!#6|'eO2S;f!#R}9;cQ!y,%gf0!t410!t4/!#R}<;g!tI'FQ;d!#R}%!vm?f0Q!vd%hQ!z,:S;i!vd2!|75;R!~n$T!sV%j!x/A9i!tA&k!z-09i!w&+lO2!z'Bm!tY'VQ!s2+!#SY7;X!vp$!tm$[!tm%n!}[6oQ!u\4!#Oh-;o!u8,!#SY$;FQ!#5o$p!vS:q!vS3W!vS4YQ!tZ6!t7-sQ!t+:!u~,r!t+']Q!s2+!#Sh4;`!t88!tr4!yf6hQ!x=@9v!tr;S;s!tu,!#p`'<Q!s2+!#Sh:;p!se%u!wm6vQ!s|,!sm'!#Sh6!sc6!ud6!vF-;v!uJ-|!w>C!sg&!#Sh7!tII{!tI:}!xaEw!tL,;wQ!#n/H!#mY7:!$Dx&:1!#>D'x!#ma/Q;!%G<$;yO2S;!#G#$S;{Q!s6%|!#Te&;{!#Te1!#C[2|Q;!${<1!#Te1;u!#A:+uQ;u!#Te+;G!s@,GQ;G!#Teb;]Q!#m%$:}O2S;}!#TH,;VQ!#lo$!sA%~!sd-;WQ::!#GL'<0O6Q;bQ::Q!#GW&<1!t&%!sw1MQ:E!s\,2O6Q;^Q:E!s\,3!tE%!t:$1=Q;6Q;e!#U_$;5f8Q;e!#U_&;6O1S<4Q:J!s@$!#U_&!s=%5Q:L!s=,;WQ!to'!td%MQ!tI'!t>$!#5w1<5Q<4!#;5%!&sE&<5!#Gb,6!#7q=;^Q;bO2Q;fQ;!&tP1!#l\0;VQ!#<_8HO1S<!uY%!s1$7!tY&!$3p&<6!#B:,!#E?2<8Q!#B:4EO1S<9O2S<:!sp$EQ;SO2S<;!#Dq3!~16;]!tv,!t+/!#AR%EQ;ZO2S<<!srH!#D~5f0Q!uY-!#@{$H!w#;;`Q!t8:S<=!#9UC!w#&!v,$>!#@`'!vv+>!#<\&<?!tS7!t/2!#@`'4!#@`&M!#@`&<@O2S<A!#@`9<>Q!wS%Bf0!t410!t4/!#@`<<B!tI'EQ<?!#@`&!vR=hQ!xX:S<C!vR3!zS4<:Q19Q<;!sV%D!t6?k!y#'lO2!x|G!#@+:<9!#6C$<<!tC%E!{M6FQ!u24!#<+-<FQ!#@+2E!#@+$<G!v%:H!{^>!{X+!tZ6!t7-sQ!t+:!#<U=!{>,!t%6!tc4!#?u7!w\@9v!tc;S<I!#<1'<J!wZ,!s2+!#?u:<G!se%K!w^6LQ!s|,!#=p5!vG,K!udG!vF-<L!uJ-|!w/J!#?u7!tII{!tI:}!tICS<M!tL,<M!#?u@;z!#>x$<N!#>x'z!#>x@<NQ;!$m@1!#>x1<K!#>^'<KQ<K!#>x,H!#>x+HQ;H!#>xe!#>m2!#>b2!#<f$!#>D4!#<n$!#=~,7Q<@!#=~%4f8Q<@!#=~'7O1S<OQ:J!#_]%!#=~%!s=$PQ:L!s=,!t>+!t-&!#6w2PQ<!#S]&!#\<&<P!#=n,7!|S;1KQ;MQ;WO2Q<A!#_]3!#l`V;A!t+$>Q1>Q;=Q;@O2S<!%-c$S<R!#l`&<Q!$YJ5<SO1S<TQ18Q<!'$d'<!'$d&<T!#^]%O2Q<S!uG>!tY/<RQ<!%0$2<UO1S<V!t5$!$ax'<!$ax&<V!t5-!$ax1!#lbJ:{!{l&!#lbBQ8IO6S<WO2S<X!sH&<W!#lc,:zO2Q:!&H@$!s2$8FO2S<Y!#l`D!#iB&<Z!sZ&[!w^,<XQ<ZO2S<!&~2%<]!#la&<\f!$eI4<^O1S<_!vO$^!vO+^!vO'_!t9&O2Q<^!sa1!wl;:{Q<Y!u66<[Q<]Q<!&H92<`O1S<a!tO$!%uP'<!%uP&<a!tO-!%uP?!#lc%!#qjD4Q19Q87!$o>989!sE$!$r9%9Q8:!$o>5<bO1S<c!u&$!'#L'<!'#L&<c!$tB+<b!vSC8>f5!u0=7TQ:8f5Q1pO2S<dO6Q5JQ::Q!'B{&<eO6Q5:g01gmS<f!s>,gO6Q6qg01iM!se+hO6Q4cg01jn!sO,iO6Q7TQ!t&$61Q:<Q!'Cw&<j!t=%!t2%ug01lO!sC,k!tG$Q!t7&Q!t'$5\g01mo!sK,l!t@$Q!t3$1=Q6\!%jT$:HQ6[f4Q61!#6-$=Q6X!s@,W!s@->Q6a!sr$g02QbS<mQ6`f4Q1<!sE+HQ6_O2Q<mQ6Gf4Q6_!s@+QQ6N!s@&Pf4Q6N!s@+!$[2$!s@$<!st-Y!st$O!t;$S@S<n!sy&O!sE'19Q1sf4O2S<oQ6FO2Q<n!s8$Q6F!sJ'<oQ6;!s@/;!#8b&<oO1S<pQ:J!sl&O6Q1G!s=&qg02T_S<r!sB-5!sB&sg02V@S<t!sB,61Q!we%uQ!wP%\Q!w3$!#7`/RQ<p!&P&0<!#yt&<sQ!%g'+<pO!s'$6O!$EE%<!%1S8!&Oz5<pQ<q!#4:$uO2f1Q<u!{I-000S<v!sE%!%/d$O!%1S0!t^/<q!%lw$<vO6S<xO2S<y!sD'x!t|/wO!s'$6O!s2'!%1OA<qQ!tS'z!sS&!#6$$yQ<zO2S<!$B`$Q<!#X&1S<|O1S<}!x&$!%+d'<!$WY&<}!s}&O2Q<!%+dZ6!&y:$6k!w506!&Lt'6o!uP96_!%t-%fQ6!&F12<~O1S=0!u,$!%zk'<!$+[&=0!%f5%O2Q<!%zkM!z7$!#U^%!%SX:!%8i%GO1S=1f2O2S=!z;-4!#;n%f!&>c-=1O2S=!s-$!z=+=1!z=82!z=,!%/3&=1Q1G!t?&!$gQ$=5O2f2Q=!'Qa2=!$@c$=7!zE7!th-=4!%/0$=6O6S=8O2S=9!zD&=8!u-/7O2Q=!$N0$!s2%1!zDA=4Q!tR':!sS&!zD$=9Q=:O2S=!#wi$Q=!&zw1S=<O1S==Q18Q=!%/#'=!%/#&==!s}&O2Q=<!x=J!%=f4f6O!ww&>!v8+f6!#@f+!%400!sV%O2!s/'6O2S=!&?L$S=@!sE+S=A!x5I!sW%Q1G!s^%O1S=BO2S=Cf2Q=!$iH2=D!sH%!#zh$O1S=F!x;/!u+4!s{$!xC&DO6S=GO2S=!&VP&=G!xC/EO2Q=EO6S=IO2S=J!s8$S=K!uI-L!xS?!t;%Q!tq'M!s^-N!x^'HQ=MO2S=O!vN&PQ=O!xa3QO1S=!|[$=Q!xa+Q!xa'R!t/&O2Q=Q!xa?S=!&ah0!%4b$=!$H+&!&2n+!~'%!#Q'0!}q7!xy0!}l^!%Z~%=!%Ov$=!%Ov2=!%NB$=W!}c?Q!%Z{0=VO6S=XO2S=!%Ov&=!%Ov-=WO2Q=!%Ov$!s2%!}gAf0Q!tU'Z!}f0YQ=ZO2S=!%%y$Q=[!w:3\O1S=]!x'$!%Oc'=!%Oc&=]!s}&O2Q=\!}fN=!$O?2!'`a&!w|1!%P%/GQ!%Oh/!wdHf0!}>0^!wh%^!wh3!'fF$=`!whF!}91_O6S=aO2S=b!wm'a!wm/`O2Q=!&xT$=`!&2`D!}$'!t^&c!&2d,=bQ=cO2S=d!wp&!'Ho2=eO1S=f!wp$e!wp+e!wp'f!s|&O2Q=e!wp]!#Y+$Yf!&k]+!'ea%!&&b'!x7$O!s/+6S=gO2S=hf4O2S=i!si$!}O/>Q!&2o$!#7,+!s>%F!wL3!#5A$jQ=I!#5-$2!sY3!vq/!#4P+j!#4P%!'i5%=!'i52=lO1S=m!vV$!$AN'=!$AN&=m!#4M,l!vVW2!vV@Gf5O1!&2R9!{z'!sJ$!y$%nO2f1Q=n!{#3oO6S=pO2S=q!w-%r!w-91>Q19Q=?!#Ow$<!vb-S=s!w@5f0!w4Qf0!w3&!$B@$Q=!$@b2=uO1S=v!w3$u!w3+u!w3'v!w3-u!w3dQ=q!}K'pQ!&2D4=o!vr%wO2Q=wO6S=xO2S=y!v_%z!v_6!vA4f0!zGM19Q=H!w>$!vA%!#Hv%=!#Hv2=|O1S=}!vA$!#Hv'=!#Hv&=}!vA-!#Hv1S=!%1M0!vDH>Q=!$Kl%>0!up$>1!yQ8f0!yA,>!}[59Q=J!uS%!v-0=~!w~U>Q=yQ=wO2S>3!t`%4!t`8!tC$@!{0%!th+5!th,>!tM2!v/Mq!#75+5O!y?+>6O2S>7!ta%8!ta6!tK/!tm&K!tm29!y89!&205>:O1S>;Q18Q>!$D6'>!$D6&>;!xu,>!$D600!w8W>!#Jh$S><f!&,55!uR2!u<:!#jp$=Of5O2S>!&`M01S>>O1S>?!uF$>!uF+>!uF'?!uF->!~Xc=Q>0!#:#'S>@!uJ9f0!uID!uG$P!x2$>!'F91S>AO1S>B!uG$!%QV'>!%QV&>B!uG-!&E62>C!uJX3!uJ-D!wn:19Q=A!wH%E!uU+f0Q!tA0!{pAR!t5&f!t7$F!sl$!$O}=f7!#:q+!%Ot018!%PN$!s/'!#H''!s?'S>G!#gE-!%P$@!s[%Q1G!sb%O1S>HO2f3Q>H!|I3!#gv$>J!#Mj&>KQ!#i\0!u&4!s{$!#i_$>IO6S>LO2S>M!sL&>L!uL->JO2Q>J!uD$!s2$!uD,N!#icC!t6$Q!to'O!sb-!$FC$>!}C$MQ>OO2S>!#nK%>R!#ik&>Q!#ik5>SO1S>T!zG$!#nK'>!#nK&>T!t=&O2Q>S!|hN1!#uG+>!'hJ&>KQ>!'d%6>PQ>RQ>!#n~2>UO1S>V!th$!#n~'>!#n~&>V!th-!%QxM!#j:$!#vj'>!$d1+>EQ>EO3eQ=C!zt5!%P#B8!$Rg$G!%O{$O1S>W!yn3X!s>%Y!yn+Z!yn38!yn,!st,!$Sa$>XO6S>[O2S>\!yn'[Q!$Sa+>YO2Q>Y!yn%Y!yn%!%QV$>]!%OWC!t6$Q!to'^!sb-_!yn-\Q>^O2S>!&CE%>a!#u;&>`!$bu5>bO1S>c!x+$!#m-'>!#m-&>c!t=&O2Q>!#m-C!y=&ZQ>]!yU7_Q>aQ>!%w@2>dO1S>e!tO$!&FS'>!&FS&>e!tO-!&FS?!%O_'!%OAGf9!x2,9!x2%9O1f7Q!%N_%>fO2S>g!x1'fQ!$^B$!%NG018!%Oo%>h!$]ZC!t-%!$y^$>i!sa-j!x%-gQ>iO2S>!#L4$S>lf8O2S>m!x+$k!s3%!#J42>oO1S>p!v^$!'G?'>!'G?&>p!$jF'>o!x-Hf0Q>h!x,7jQ>lQ>k!tM3qO1S>r!tM$!'FY'>!#B:&>r!tM,!'FX?!$]_?!}#>f4O6S>sO2S>!&CI&>s!|~%!%N>1!|;'f7O2S>!$C;+>uQ>u!$]O0!t,%!#es$>v!|u-w!yp5!vB/!$]V0f:!u+,:!u+%:O1f8Q!%Mh'>x!t@,:O1!%+J&S>!&gs$S>zf9O2S>{!xn$y!s3%!+862>}O1S>~!wG$}!wG+!%-z&>~!%,H'>}!}h;!u91>zQ>y!t32?0O1S?1Q18Q?!%UP'?!%UP&?!u1+Q?!#Eo0!$v`%!$]F->kO1S?!+H6$!ve4>{O1S?3!uC$!s1$!$Ce%>!%'2&?3!uF,!$r-1S?5!uI/!$B1$>zO1S?6O2S?7!so$z!%/h$?8Q>z!u[1!$2z/?9!u$-gO1S?:Q!s:,8!u<&;!u<,!tK1!s]$xO1S?!%D-$?=!tK&!u<&!%SH&?>O2S??!tZB@!tF-!tZ$AQ!s:,iQ>lO1S?B!vp5f0Q!v_-9P!vS3!%B\2?<!t1$!u-$CO2S?DQ!tj:S?E!#`i3!tV&F!xH:!wO$G!$CS&!x?,!%UJ%S?H!xB6Q!t62!#GL'!#ZX&?B!#6R%?IO2S?J!$CQ9?GQ!xs%Kf0!uz5!t3+!%M[+!#8c$!u?1?!#E7&>zQ?H!$CU%!u$4!zA1!vf%LQ!z-B!tF&!{}5?7Q19Q?8!w;%M!x-A1if:O1!tB&N!z00!sA%!w1'OO2S?P!z4BQ!tc':Q!s2+!#:U$!xP6?<!w#$!t{$?!t{%R!t{G!|+%SQ!t\B!tY';!v>4=Q!t7IQ18!%^B%?T!t<;S?U!uu,V!tB'AQ!s2+!y-:LQ!w`7!ss,!v[@?S!vS$P!tO%W!snAK!tQ+!#>~&?X!sn$!$Y;@f;!#:%+;!#:%$;O1f9Q!%Gh2!s>%7!#9~%?!#G&$S?Z!y\,!sF+S?[O2S?\!$AF&?Z!%/#@?\Q?!'GK1!$AF1?W!#=''?WQ?W!$AF+>{!#=E+{Q>{!$3A:?AQ:>f9Q>fO2S?]O6Q?:Q:A!s8+^O6Q?;Q::!#BI'?_O6Q?F!s9$!#BT%?`O6!xd$!sf$2Q:E!sT,aO6Q?B!s9$!sT'b!t4%!t&$1=Q>mQ?I!$24$>lf8Q?I!$/r&>mO1S?cQ:J!s@$!$AV&!s=%dQ:L!s=,?;Q!tg'!t\%2Q!tI'!t>$!}33dQ?c!#6V%m!#5o&d!#BX+m!#4Q<!sy$FO2Q?JQ>!#ip0!%F31?:Q!#8#8|O1S?!#I6$!s1$!%0y%>!#cS&?e!#=I+!%G=1S?g!#=I5yO1S?hO2S?i!so$y!#=I%j!#?~3!#3%6!'f>,!t+/!#<p%yQ!#<a$k!srH!#@45f0Q!uX-!#<B$|!#4+:?DQ!t8:S?l!#52C!v~&!v,$m!#<#'!vu+m!#7t&n!vx6Q!t-2!#<#'!%vP&?2!#<#&oO2S?p!#<#:mQ!wQ%qf0!u_5!t3+!#<#Aq!tL'yQ?n!#<#&|!zT;?LQ!xZJ!zQ4?iQ19Q?j!w%%r!wa?N!t_'OO2S?s!t>G!#;D?h!#5]%k!tJ%t!tJ?SQ!t?I?!'nK3?=Q!t%AT!t%;S?u!uE3!#:l;!vW6!sd5!#:l>s!t@%v!sn@!#:Y??YQ!#9W$w!#9W'Y!#9WAwQ?Y!un2!#9W1v!#9W+vQ?v!#9W,|!#9W+|Q>|!#9W=!#9M&!#9C&!#7O$!#8}+!#7O$!#8_,nQ?o!#8_%kf8Q?o!#8_'nO1S?xQ:J!#U3%!#8_%!s=$yQ:L!s=,!t6+!t-&!z>3yQ?x!~~&!&Ld&?y!#8O+n!|y;1K!sy$;O2Q?p!#U30!%@pY>!&sk$!#Wv$tQ>vO2S?!$q5%?{!#\y&?z!#\y5?|O1S?}Q18Q?!#uj'?!#5F'}!%?b'?!#ui1!uF0!tX/?{Q?!#Cn1S?~O1S@0!t4$!$>i'?!$>i&@0!t4,!#u+1!%@p[!#hV=f3O6S@1O2S@!$u=&@!#j{%!%@i1!#gj'@3!#hNH!%@q%@!#kh+S@!&kC,@2Q@4O2S@!'VV%@7!#hM&@6f!%@u4@8O1S@9Q18Q@!%;7'@!%;7&@9!%?M'@!%;6HQ8nQ@!'Xb6@5Q@7Q@!'fe2@:O1S@;!tN$!#v#'@!#v#&@;!tN,!%;6@!%@u7>!+u5$@<!#fq&@=!#4H=!#ayE!t$%!#5y'!s?$!t#%>O6S@?O2S@!+7<&@?Q!%A$4@!'V<$@AO2Q@!+93$!s2$!#Im'@B!#bPH!sp+C!sb-D!xu-@Q@CO2S@!%;'%@Ff8O2S@G!xx$E!s3%!#q12@IO1S@J!wS$!%;''@!%;'&@J!tC&O2Q@I!x|Hf0Q@!&n16@DQ@FQ@!%Vl2@KO1S@L!tN$!%;E'@!%;E&@L!tN-!+8}?!#bSZQ>WO6S@MO2S@N!x5'MQ!%A74>W!wC%OO2Q@O!x5%OO!#bj1@P!#9r'@PQ@P!#bj5!so+Q!#bk+@R!zb5Q!#`X01!#bkG!zk,!s?,!t<%SO6O2S@T!tZ,:O1Q@S!v{%S@!+9T$S@Vf9O2S@W!yJ$U!s3%X!wz3YO1S@Z!wz$!+a@'@!+a@&@Z!s}+Q@Y!#8+Ef0Q@VQ@!$A|2@[O1S@\!t4$[!t4+[!t4'\!t4-!$@R1f!#c/3@EO1S@]Q!#Hd7@WO1S@^!t7$!s1$_!t:&!&F^&@^!t:-!&F^00S@`!uK/!#Le$@VO1S@aO2S@b!sp$!+fq%f0!so&S@cO2S@dQ@!';Q0!#ZU0@e!u8-@O1S@fQ!s:,8!uL&g!uL,!tZ1!s]$TO1S@hf0O2S@i!tZ/Q@h!t[+jO2S@k!t[Bl!tG-!t[$mQ!s:,iQ@FO1S@!+X-4Kf0Q!vp-@c!vc6!u+0@h!t1$!u/$oO2S@pQ!tj:S@!%4?218!tV&r!xY:!w_$s!#N?&!xP,s!v&+t!tn7!t72!#3f&@!%>3&@n!#7C'uO2S@v!#NA9@sQ!y,%wf0!t410!t4/!#NA@@!'7b&@VQ@t!#NA%!vq?f0Q!vh%xQ!z1B!tF&!|85@b!~o$d!w=%y!x0A!#`4%!tB%z!z30!sA'!w3&{O2S@|!z7B}!td'fQ!s2+!#N};@h!w$$!t|$!#N}$@~!t|>?SQ!tNB!tK'g!v14iQ!t%AT!t%;SA0!uT+A!t/+mQA!#O4@@xQ!w@7!ss,!#O4E@|!tO%2!sn@!#bgb!#9}+!s?,!x_$A3!#c$3QA!#Cu%SA!%9E%A5!yC,!sG,SA6O2SA!&+$'A!%k'21!#PQ0A7QA!%7r0!#PQ2A2!#=C'A2QA2!#PQ+@!#cD+@WQ@W!#JI:@m!#c&$@?O2SA8O6Q@f!#c&$!s8%9O6Q@gQ::!#Bz'A:O6Q@r!s9$!#C,%A;O6!xl$!sf$]Q:E!sT,<O6Q@n!s9$!sT'=!t4%!t&$1=Q@GQ@u!#QI$@Ff8Q@u!#QI&@GO1SA>Q:J!s@$!#QI&!s=%?Q:L!s=,@gQ!tg'!t\%]Q!tI'!t>$!|r2A?QA>!#6@%!%Pi&A?!#C0,G!#8,>nQ@rO2Q@vQ@!%DO0!#c'1@fQ!#7j8XO1SA@!uY$!s1$A!tY&X!tY'@!#=E,!'qf00SAB!#=E5UO1SA!w7$D!sp$UQ@cO2SAE!#?|3!~x7m!tv,!t+/!#<]%UQ@jO2SAF!sr1!#6wJ!tr$!uY-!#<-$X!w#;@pQ!t8:SAG!#5%C!w#&!v,$H!#;k'!vv+H!#7^&AI!tS7!t/2!#;k'!&&y&@]!#;k&AJO2SAK!#;k9AHQ!wS%Lf0Q!#ES2!t4,!#;k@A!&gJ&@UQAI!#;k&!vV=xQ!x\J!zT4ADQ19QA!%a{$AM!t3?z!y$'{O2SAN!y$G!#;/>AC!#5a%!%cT$AO!tJ>?SQ!t?I!{5/!{/+!t%AT!t%;SAP!uE3!#:x:!vW7!sd5!#:x=AN!t@%Q!sn@!#:x?A4Q!#9[$R!#9['4!#9[ARQA!%3_0!#9[3Q!#9[+QQAQ!#9[,X!#9[+XQ@X!#9[=!#9Q&!#9G&!#7S$!#9%+!#7S$!#8c,HQAJ!#8c%Ef8QAJ!#8c'HO1SASQ:J!#Uh%!#8c%!s=$TQ:L!s=,!t6+!t-&!}\3TQAS!#3$%!%H\&AT!#8S,H!yF;1K!~i$gO2QAK!#Uh0!#c/Y@!&q&,@NQ@QO2SA!#R0%AV!#c/&AU!#c/5AWO1SAXQ18QA!&o@'A!#J6&AX!#T]%O2QA!&o@1!uG0!tY/AVQA!#R'2AYO1SAZ!t5$!#S9'A!#S9&AZ!t5-!#S91!#c1J@!'b7$!$LaIHO6SA[O2SA!$Eq&A[!$La,@<O2Q@<!#X4$!$O#/A]!#c9H!#_o&A^!sb-!$Eq,A\QA^O2SA!$Eq%Aa!#c:&A`!#c:5AbO1SAc!v^$!$Eq'A!$Eq&Ac!t=&O2QA!$EqI@=QA!$Eq6A_QAaQA!$Eq2AdO1SAe!tO$!$Eq'A!$Eq&Ae!tO-!$Eq@!%7NI=FQ19Q=L!$W1$C!u<5=Sf!%67=1=Q>4Q!$ka':HQ>3f!s7+!%3|%>1!sH10!sH2>Q>!'yx%<mQ>7!%4#/=rQ>6!s@%=qf4Q>6!s@+zQ=w!s@&yf4Q=w!s@+i!st+=h!%4#/=rQ=x!%3<$!st$=x!%3z'SQ=p!s@$f5f4Q=p!s?/g!s?-g!s?%TQ:J!&vn$O6Q1GQ1SO1SAfQ<r!s<,5!s<&gQ<t!s<,!#3b-RQ1T!%3A01S!|6'g!$h$-TO!s'$!zy$!|6$TO!$X+6!,Tl6TQA!+iv$AhO2f1QA!&162Ai!sE%j!#iA%!~;/!t^0Af!$mf$AiO6SAkO2SAl!sD'k!t|-AjO!s'$6!s,%!t|1!~%7AfQ!tS'm!sS&!}s%lQAmO2SAn!ul%A!'B$1SAoO1SAp!|<$!$KO'A!$KO&Ap!s}&O2QA!+khJ!%'{/>FQ>@!w-0=!%6_'>D!uI9>6!{T,><Q>!&+62AqO1SAr!u&$!$L+'A!$L+&Ar!$g<%O2QAq!u&M!%3>%!}[;3!'C;$Q:HQ2!wn$!{y%3\Q<mQ2;!s8,2tQ:>!,:#'As!#=e$1YQ3]!#85'Q3]O1Q1G!s-$SAtf!,V083^QAt!xD%uO2f0QA!%:S01O6SAv!vj$:>Q3]Q!s3$6Q1?Q1:Q2:O2g02Wbf4f3Q2:!},%;Q:J!'0<$O6Q1Dg02Y@!s6,8Q1>Q2sQ2aO2SAwO1Q::!s6'!sF,mQ2XO2SAx!sF&!s6%!ur%!ug-2!+%t&2DQ1<f2!|n&!$~;%!,GD%AyO2SAzQAyO6SA{!uC'2sQ!s3$!sr+!&,,&2?!sr-2AO2Q2AO6SA|O2SA}O1SA~!wF&A|!tb%nQ:>!,Aa&!sv,m!wS'P!tj6!,Ms%B0O2SB1QB0O6SB2!tj+mQ!s3$!sr'1!'?K'F!sr/MO2Q1MO6SB3O2SB4O1SB5!tZ&B!w6&GQ!w'$<f!w'/GQ!vx$<f!vx-1GQ2sO1SB6g028OSB7!yy'!sC&mO1SB8QB7!ua/5!s[&9g02:0SB:!s[/5!s[&;QB:!s[/!#6]1M!#Pm&1>QB!#[?$QB5!#6;1B0!#5Q3!w$+B;!v4%!vg&O2SB<QB!s{$8QB!%8x%!#517!,Og$!$;c&B8!w^&O2SB=O1!se$!,4C%>QB!%GR%B!$l{2B>O1SB?!sT$!$oD'B!$oD&B?!s{+QB!$oDJ!%AS22A!vB-A!+<j%A~!vB2A!+>l4!|0+B9!vB%!{o&O2SB@QAy!vB&@!vBD!+[G&B6!|f&O2SBA!vB&A!vB+!+5l%B!$o\2BBO1SBC!sT$!+5l'B!+5l&BC!s{+QBB!vBMf3!#[l%QQ10g02;RSBDQ1:f2f1f0O4Q19QBDf4!s6'!sV&i242cppB0124i251e!s1$5i263src!s3$6i271t!s1$7i281s!s1$8o").
Qed.
Lemma uw_core_fields : forall s src e cp,
  is_total (uw_core s src e cp) = is_total s /\ is_check (uw_core s src e cp) = is_check s
  /\ is_wrap (uw_core s src e cp) = is_wrap s /\ is_flags (uw_core s src e cp) = is_flags s
  /\ is_bits (uw_core s src e cp) = is_bits s /\ is_last (uw_core s src e cp) = is_last s
  /\ is_mode (uw_core s src e cp) = is_mode s /\ is_length (uw_core s src e cp) = is_length s.
Proof.
  ltac2:(KReplay.run1z (kr_t_InflateHmBridge ()) [] "#&mHp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g002FS10g01Gfg003gS11Q11g00HXS12g01KdS13f3O1g00J]S14O2S15g00GZS16Q16g02ZaS17g005[S18!se$2[<S19Q16Q!t'$UWS1:Q13!s7%f0g01M>S1;g01NZS1<g01P6S1=f5g01QRS1>g00I5S1?g00J8S1@O1g01RcS1Af5O1O2O2Q14!s'&S1Bf5n010!s#$20000S1CO1S1Df!sO$;Q!t1$V4S1EQ1Cg01I5S1F!tx$1JIS1GQ!sV%HQ14f4g00LjS1If3Q1DO2Q1DO6O2S1J!tA&3Q1JO1O2!uU'0H:S1KQ12g00KXS1LQ1If!sD%1g00K;S1Mf2Q!s>$Q1Dg01T=S1N!tB&OO2O1S1PO2f2Q1P!u>3Q!sE%R!tJ$O1!uC%Q1E!s%$CQ!u<$Q1HQ1Of4Q1If3f2O2S1SQ1Q!u+%T!sJ'GQ1TO1!uX$!sO$Q1RO2Q1R!sM%U!s5&3Q1U!uS,Q1Mg01WQS1V!s7'2Q1N!tQ$TQ1Lg00>NS1W!s:$!t+$!t~$O2S1XO1!st$X!st%<Q1X!v^&X!uZ-101S1YO1S1Z!sT$Y!sT%;Q1Y!vO$WQ1Z!s{+Q1Y!sa1!s4?S1[O1Q19!yF$3Q17Q!zZ'\VS1\Q!sE%\!sE5^0S1]!sE&]!sE5_IS1^!sE&^!sE5`cS1_!sE&_!sE5b<S1`!sE&`!sE5cUS1a!sE&a!sE'!sB&dnS1b!sB&b!sB%O2!s$/f0Q!|t&!y:%=f4Q1>Q1?Q1@O1Q1Af4!|I5cO1S1df!wy$e!xR$6!t_+Q!}y'f0!z6-!t''6!t'26!t'5f!z:-fO1S1gQ14f5Q1If4!tw$!s;$hO2Q1h!zE%i!|r,i!zE/K!z7$L!zw&6!s{$Mf3!|c'h!z?$!st$j!|?%kO2f3Q1k!|^3l!sE%m!|^8!t~+gQ1j!tv&f3O2S1nQ1l!tp%o!uJ-o!|^%!uG'mO2Q1m!sM%p!s5&3Q1p!|^0Q!|Y6o!{R'N!sz&l!|T'q!|T&q!|T+q!v@&q!{U3rO1S1s!sT$r!|T+r!t$'s!s{+Q1r!|TOt!|T%6!zi0Q1\Q!s@%\!s@4]!s@&]!s@4^!s@&^!s@4_!s@&_!s@4`!s@&`!s@4a!s@&a!s@'!s=%b!s=&b!s=%!|13g02fIS1u!{H-!xp+B!xI-BO1S1v!#6+-3!s;&wO2Q1w!xT%x!zm,x!ww%yO!#3{+S1z!vP1!sC$!#3y%S1{!vS1!sC$!#3w%S1|!vV1!sC$!#3u%S1}!vY1!sC$!#3s%S1~!v\1!sC$!#3q%S20!v_1!sC$!#3o%S21!vb-!s@$!#3m%S22O2S23O2S24O2S25O2S26O2S27O2S28g00:AS29!vp%!s[$2S2:Q1uQ1{Q27Q!sA&\!sA';!sA$|Q26!sA']!sA'<!sA$}Q25!sA'^!sA'=!sA$~Q24!sA'_!sA'>Q1uQ20Q23!sA'`!sA'?!sA$1Q22!sA'a!sA'@!s8'b!s8'AO4!s$/!vL$zQ28O2eQ!#=\-w!}b$BO1S2BO2O1S2CO2S2D!#6@:!#4p/4!#4p$f0f4!sv'!#7[,7!#6V17!#6V32EO1Q1NQ2EO1S2F!tN%G!#5@12H!s>%I!#5@62E!{Q,!sl%JQ2Ff6Q1If5f!t2$KQ2H!{K$2L!sR-LO1Q14!sO&Q2IO2Q2I!sM%M!s5%13Q2M!#5HB2L!#5H+!sz$!t|%O2S2NO1!sj$N!#5H&2N!uq%2N!#4I12OO1S2P!sT$O!#5H&2O!t$&2P!s{+Q2O!#5:?2Q!}k%7!#5:3!s@%\!s@4]!s@&]!s@4^!s@&^!s@4_!s@&_!s@4`!s@&`!s@4a!s@&a!s@'!}V'!s=%b!s=%!#>E4!#;u-f3!xw%!#Dq&S2S!#=~G!#>%,8!zQ28!zQ5!#E=,2TO1S2U!xJ$!s1$Vf7Q1If6f5O2S2Wf5!yG%X!sY-X!yn%!sN%!u0&5f5!t~%YO2S2ZQ2Y!s^%[Q2Y!z#&[!z#DX!z#-XO1!sy%O2S2\!y~&\O1S2]!z%&\!uD&^Q2\!y;3_O1S2`!sZ$_!z++_!z+'`!t$'Q2_!z'Aa!z'%8!z'5!s@$\!s@4]!s@&]!s@4^!s@&^!s@4_!s@&_!s@4`!s@&`!s@4a!s@&a!s@'!z'+!s=$b!s=%!z'5!#<:7!#3j,!#3b&2Kf4!x0%b!xh-bO!#3X-!#5w%f!zh&cO2S2dQ2c!s^%eQ2c!xh&e!x4%fO!}p,S2g!vn1!sC$!}s&S2h!vq1!sC$!}v&S2i!vt1!sC$!}y&S2j!vw1!sC$!}|&S2k!vz1!sC$!~#&S2l!v}1!sC$!~&&S2m!w$-!s@$!~,&S2nO2S2oO2S2pO2S2qO2S2rO2S2sO2S2t!#:T&!un%2S2uQ1uQ2hQ2s!#<X+!sA&v!sA$iQ2r!#<X+!sA&w!sA$jQ2q!#<X+!sA&x!sA$kQ2p!#<X+!sA&y!sA$lQ2o!#<X+!sA&z!sA$mQ2n!#<X+!sA&{!#<X+!s8&|!#<X42gQ2tO2e!}u-b!}u-bO1!y-%O2S2}O!}u%}!s5%~!#<g<!~u,f0!z\$!#L509!#5219!#52330!zm,30O1S31Q1N!s1&2f8Q1If7f6O2S33f6!zh$34!u-,34O1f6!u-&35!sz&6Q35!~x237O1S38Q13Q37!#3h&37!sp&38!sk'Q37!s`39!{m%9!#3Z3!s@%\!s@4]!s@&]!s@4^!s@&^!s@4_!s@&_!s@4`!s@&`!s@4a!s@&a!s@'!{X'!s=%b!s=%!#3Z4!w{$2^O1S3:!xV$^!v]%;!#:YD!xM1:!xM2:!xM5<!xM-<O1S3=!w}$!s1$>f9Q1If8f7O2S3?f7!xM%@!xM-@O1f7!xM'A!sz&B!sG'VQ3B!sG,Q3B!x%3C!x%%:!x%5!s@$\!s@4]!s@&]!s@4^!s@&^!s@4_!s@&_!s@4`!s@&`!s@4a!s@&a!s@'!x%+!s=$b!s=%!#8]B36!v$-6!{p/DO!zr,S3E!ur1!sC$!zu&S3F!uu1!sC$!zx&S3G!ux1!sC$!z{&S3H!u{1!sC$!z~&S3I!u~1!sC$!{%&S3J!v%1!sC$!{+&S3K!v+-!s@$!{/&S3LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3R!#7a+9!u|%SQ1uQ3FQ3Q!#7a+!sA&T!sA$GQ3P!#7a+!sA&U!sA$HQ3O!#7a+!sA&V!sA$IQ3N!#7a+!sA&W!sA$JQ3M!#7a+!sA&X!sA$KQ3L!#7a+!sA&Y!#7a+!s8&Z!#7a43EQ3RO2e!xm036!xQ0[!xQ16!xQ0\!xQ16!xQ0]!xQ16!xQ0^!xQ16!xQ0_!xQ16!xQ0`!xQ16!xQ0a!xQ-6!xQ0bO2S3cO2S3dO2S3eO2S3fO2S3gO2S3hQ!xB&\Q3gQ!x3&]Q3fQ!w|&^Q3eQ!wm&_Q3dQ!w^&`Q3cQ!wO&aQ3bQ3YQ!w18[Q3hO2ei201bn0112001!#3T$pB21!#U9/!#;K&3;Q1;Q2^!#9B&:!#F++^!#4?2iO!#Ev9!s@%!#Ev6!s@%!#Ev6!s@%!#Ev6!s@%!#Ev6!s@%!#Ev6!s@%!#Ev3!s=%!#Ev7e!#9A&\O1S3jQ2]O2S3k!#9<@3A!#4b,A!#7d-A!vK3lO!#7d:!s@$!#7d7!s@$!#7d7!s@$!#7d7!s@$!#7d7!s@$!#7d7!s@$!#7d4!s=$!#7dJ5!v$-5!#7d-mO!~9/n!ur1!sC$!~9+o!uu1!sC$!~9+p!ux1!sC$!~9+q!u{1!sC$!~9+r!u~1!sC$!~9+s!v%1!sC$!~9+t!v+-!s@$!~9+uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{!~9'oQ3z!~9'pQ3y!~9'qQ3x!~9'rQ3w!~9'sQ3v!~9'tQ3u!~9<nQ3{!#6D35!w10|!w115!w10}!w115!w10~!w115!w1/40!w115!w1/41!w115!w1/42!w115!w1/4!z7/5!w1/44O2S45O2S46O2S47O2S48O2S49O2S4:!w1'}Q49!w1'~Q48!w1&40Q47!w1&41Q46!w1&42Q45!w1&43Q44!w1<|Q4:O2e!#6?JkQ1;Q2\!#6?&j!#6?+!#V#24;O!#6?9!s@%!#6?6!s@%!#6?6!s@%!#6?6!s@%!#6?6!s@%!#6?6!s@%!#6?3!s=%!#6?8!v?J!#Yt-2~Q1<Q2}!#`F%}!v?3<O1S4=Q13Q4<O!#LV%4<!vy&4=!#OK&Q4<!s`3>!vy%7!vy5!s@$!#`76!s@%!#`76!s@%!#`76!s@%!#`76!s@%!#`76!s@%!#`73!s=%!#`77!vyK2SQ!#tT@nf3O!|S$?!#L8+4?O!#tJ-2RO2S4@Q2!#~,$4A!s8$!wI$AO!#_&A4?!#L\+4?O1!#b/$O2S4BO1!si$B!si%<Q4B!xb%4!#LU24CO1S4D!sT$C!xb+C!xb'D!sz'Q4C!#^|?4E!xp%!#t=4!s@%!#t=6!s@%!#t=6!s@%!#t=6!s@%!#t=6!s@%!#t=6!s@%!#t=3!s=%!#t=7e!#zw2kO2O1S4F!#f%&4G!#RND!#_S$!#eV&2UQ2Vf7Q2W!s|%Q13Q2TO1Q2V!sx%!#lC$4I!yA-IO!#eS5Q4!#mW$4JO2Q4J!s\%KQ!s5$13Q4K!yMDI!yM-IO1!sw&O2S4L!yN&LO1S4M!yQ&L!#SA$4NQ4L!xd3OO1S4P!sZ$!#lX'4!#lX&4P!t%+Q4!#lX@4!#lX%!#7B5!#lX%!#7B5!#lX%!#7B5!#lX%!#7B5!#lX%!#7B5!#lX%!#7B5!#lX%!#7B2!#lX%!#7B5!#eSPQ2G!x3%R!xi-RO!#eT5Q2G!xi%SO2Q4S!s\%TQ!s5$13Q4T!x4%UO!#73+S4V!vm1!sC$!#eR&4W!vp1!sC$!#eR&4X!vs1!sC$!#eR&4Y!vv1!sC$!#eR&4Z!vy1!sC$!#eR&4[!v|1!sC$!#eR&4\!w#-!s@$!#eR&4]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4cQ!#eC$4WQ4bQ!#e4$4XQ4aQ!#d}$4YQ4`Q!#dn$4ZQ4_Q!#d_$4[Q4^Q!#dP$4\Q4]Q2{Q!#d264VQ4c!#d2/4R!|V-RO1!wd&O2S4dO!|V%d!s5%!$16;!#d3:!#c`'31Q32f8Q3!$/x'3Q30O1Q32!xx%f!xs%g!tY-gO1Q4f!tY'h!}t&iQ4h!}'3jO1S4k!tx$j!}t+j!}t'k!sl+Q4j!sa3!#Mv%9!}f5!#Mv%9!}f5!#Mv%9!}f5!#Mv%9!}f5!#Mv%9!}f5!#Mv%9!}f5!#Mv%9!}f2!#Mv%9O!#c_<4NO1S4m!v0$N!v^%n!#87D!wy%!#c4&3=Q3>f9Q3?!wy-<O1Q3>!wy%o!wy%p!wy-pO1Q4o!wy'!$2h$S4!$2B'VQ4r!sH-Q4!$2G1S4s!wU%!#RM4!s@%!#RM6!s@%!#RM6!s@%!#RM6!s@%!#RM6!s@%!#RM6!s@%!#RM3!s=%!#RMI4i!v%-i!{F0t!zG-S4u!us1t!zJ-S4v!uv1t!zM-S4w!uy1t!zP-S4x!u|1t!zS-S4y!v#1t!zV-S4z!v&1t!zY-S4{!v,-t!z\-S4|O2S4}O2S4~O2S50O2S51O2S52O2S53!#NC%4vQ52!#NC%4wQ51!#NC&xQ50!#NC&yQ4~!#NC&zQ4}!#NC&{Q4|!#NC:4uQ53!#RN24i!w1/54!w11i!w1/55!w11i!w1/56!w11i!w1/57!w11i!w1/58!w11i!w1/59!w11i!w1/5:!w1-i!w1/5;O2S5<O2S5=O2S5>O2S5?O2S5@O2S5A!w1&55Q5@!w1&56Q5?!w1&57Q5>!w1&58Q5=!w1&59Q5<!w1&5:Q5;!w1;54Q5A!#K:L4n!{v$N!#7K&m!#BA,!$0V25BO!#B39!s@%!#B36!s@%!#B36!s@%!#B36!s@%!#B36!s@%!#B36!s@%!#B33!s=%!#ah?4LO1S5CQ4MO2S5D!#7E@4q!#3?,q!#6B/!$BF25!#L0%!#6B4!s@%!#6B6!s@%!#6B6!s@%!#6B6!s@%!#6B6!s@%!#6B6!s@%!#6B3!s=%!#6BJh!v%-h!#6B-5FO!~7/G!us1!sC$!~7+H!uv1!sC$!~7+I!uy1!sC$!~7+J!u|1!sC$!~7+K!v#1!sC$!~7+L!v&1!sC$!~7+M!v,-!s@$!~7+NO2S5OO2S5PO2S5QO2S5RO2S5SO2S5T!~7'HQ5S!~7'IQ5R!~7'JQ5Q!~7'KQ5P!~7'LQ5O!~7'MQ5N!~7<GQ5T!#6B3h!w10U!w10!sC%!w1+!#I/-]!sC&!w1+!#I/-^!sC&!w1+!#I/-_!sC&!w1+!#I/-`!sC&!w1+!#I/-a!sC&!w1+[!w1,!s@%!w1+\O2S5]O2S5^O2S5_O2S5`O2S5aO2S5b!w1'VQ5a!w1'WQ5`!w1'XQ5_!w1'YQ5^!w1'ZQ5]!w1'[Q5\!w1<UQ5b!#6BL5D!{v$!$@9&5C!#6B,!#R@25cO!#6B:!s@$!#6B7!s@$!#6B7!s@$!#6B7!s@$!#6B7!s@$!#6B7!s@$!#6B4!s=$!#akk4eQ1<Q4d!#\/%d!v?3dO1S5eQ13Q5d!#Jc&5d!vz'e!#M+'Q5!sa4!$83-!vz1!$80-!vz1!$8,-!vz1!$8&-!vz1!$8#-!vz1!$7|-!vz1!$7y-!vz-!$7v-!vzY4G!#alBQ1kO6O2S5g!#Ug+5gO!#am-4FO2Q4F!sM%h!s5%13Q5hO!#[CA5!#P8,!sz%k!#8T&iO1!sj$!$Z>%<Q5!$ZS%5i!x#3jO1S5k!sT$!#PG'5!#PG&5k!s{+Q5j!#[=?5!#PU%!#al4!s@%!#al6!s@%!#al6!s@%!#al6!s@%!#al6!s@%!#al6!s@%!#al3!s=%!#al8!|lK!#b:,!$gu%Q2Df2Q2!#e:-000S5mO2O1S5n!#bV%!yP1!$W}'vQ2Bf4Q1SQ5!$]<$5!$]c,5!$]c%!$X=%5nO2Q5n!sM%p!s5%13Q5!$]cC5!$]c,!sz$!tk%O2S5!$]c%5!$]c'5!$]c%5!#BC3rO1S5s!sT$!$]c'5!#RG&5s!s{+Q5!$]c?S5!#O^%5!yP5!#O[%5!yP5!#OX%5!yP5!#OU%5!yP5!#OR%5!yP5!#OO%5!yP5!#OL%5!yP2!#OI%5!yP^e!xp-c!xR,1cO1S5uQ14f3!yl&dO!s'$!xU$v!$;\%3Q5v!xU/!zF-1!zF&1Mf1!#W^&d!xh$!t%$w!zF%xO2f1Q5x!ze3y!sE%z!ze8!tv'5uQ5w!tn&f!yN${Q5y!tp%|!zn-|!zn%!u?&5zO!s'$!sM$}!s5%13Q5}!znD|!zn-|O1Q!tt%O2S5~!zn&~!zn+~!zn&~!y}260O1S6!sT$60!zn'60!t$&6!s{,Q60!zn?!s}3!vC$9f4!z|4!s@%\!s@4]!s@&]!s@4^!s@&^!s@4_!s@&_!s@4`!s@&`!s@4a!s@&a!s@'!z|'!s=%b!s=%!z|2!$n]$f4O1!xF$6!$l8$!#p'@f6!xa+f6O!$k5/3f6!w1%!s/%6O2S64!{%+64!{%:!$mV6!sh$Q1N!sx%O1S65O2f3Q6!$yN266!sE%7!{%6!ty4!su$!#=A$6!$J6$68!{#,68!uE067O2Q6!$E6$69!s5%13Q69!{#C68!{#,!sz$6!$1[&6:!{#%6:!{#'6:!v>%6:!z$3;O1S6<!sT$;!{#+;!{#'<!s{+Q6;!{#J001S6=O!#=O9!s@%!#=O6!s@%!#=O6!s@%!#=O6!s@%!#=O6!s@%!#=O6!s@%!#=O3!s=%!$mT9Q!#qf6f5!xf,5O!$|P/3!$g~$!s/'!xJ$>!za,>!wm%?O!#:B+S6@!vF1!sC$!$mJ&6A!vI1!sC$!$mJ&6B!vL1!sC$!$mJ&6C!vO1!sC$!$mJ&6D!vR1!sC$!$mJ&6E!vU1!sC$!$mJ&6F!vX-!s@$!$mJ&6GO2S6HO2S6IO2S6JO2S6KO2S6LO2S6MQ!$m6$6AQ6LQ!$m#$6BQ6KQ!$lp$6CQ6JQ!$la$6DQ6IQ!$lR$6EQ6HQ!$lC$6FQ6GQ2@Q!$k}66@Q6M!$k}2!wM$Q1N!w]%O1S6NO2S6O!#47:!$k}Cf7!sv%7!sv'!%'G26!%'G$6!%'G6f7!yO,!sn,!#x;$6!%'E$6S!#37,SO!#x;-6RO2Q6!$+>$6T!s5%13Q6T!#37CS!#37,SO1Q6!%';&6UO!#37$U!#37'U!#37%U!#372VO1S6W!sT$V!#37'V!#37&W!s{+Q6V!#;&@XO!#OD9!s@%!#OD6!s@%!#OD6!s@%!#OD6!s@%!#OD6!s@%!#OD6!s@%!#OD3!s=%!$kC:!$j}Jf!#8Z+f8!xl%8O1f7Q!$j@'6Y!xk-Y!xk%7Q!$j$+6Z!$j$'6Z!xdDY!xd-Y!$j$,6[!xc&[O1S6\!xf&[!#sc$6]Q6[!{93^O1S6_!sZ$^!xi+!$Jz&6_!$;a'6^!xhA`O!#Y&9!s@%!#Y&6!s@%!#Y&6!s@%!#Y&6!s@%!#Y&6!s@%!#Y&6!s@%!#Y&3!s=%!$'SQ!~E>!$j/%6a!xW-a!xW%6Q!$io+6b!$io'6b!w{%!#\^%!zA$S6d!v]1!#\a%!sC&e!v`1!#\d%!sC&f!vc1!#\g%!sC&g!vf1!#\j%!sC&h!vi1!#\m%!sC&i!vl1!#\p%!sC&j!vo-!#\s%!s@&kO2S6lO2S6mO2S6nO2S6oO2S6pO2S6q!$'C%6eQ6p!$'C%6fQ6o!$'C%6gQ6n!$'C%6hQ6m!$'C%6iQ6l!$'C%6jQ6k!$'C:6dQ6q!$'C/6a!|D-a!$hO,6rO!|D%r!s5%s!#99<!$'B7f9!y',9!y'%9O1f8Q!$gj'6t!tI-t!$N:,6u!}R&vQ6u!}R3wO1S6x!th$w!}R+w!}R'x!$gj'6w!}D3!%-8%9!}D5!%-5%9!}D5!%-2%9!}D5!%-/%9!}D5!%-+%9!}D5!%-%%9!}D5!%,~%9!}D2!%,{%9O!$'1<6]O1S6z!v/$]!v]%{!#7FD!wh$:!wh,:!wh%:O1f9Q!$g,'6!#PI,6|!$g,,6!$Fy$S6~!sG'VQ6~!$VG,6!#PO00S70!wD%!#s\4!s@%!#s\6!s@%!#s\6!s@%!#s\6!s@%!#s\6!s@%!#s\6!s@%!#s\3!s=%!#s\I6v!v$-v!{3-71O!z5,S72!ur1!sC$!#oP&7!uu2!sC$!#oP&74!ux1!sC$!#oP&75!u{1!sC$!#oP&76!u~1!sC$!#oP&77!v%1!sC$!#oP&78!v+-!s@$!#oP&79O2S7:O2S7;O2S7<O2S7=O2S7>O2S7?!#oP%73Q7>!#oP%74Q7=!#oP%75Q7<!#oP%76Q7;!#oP%77Q7:!#oP%78Q79!#oP:72Q7?!#s[26v!w10!#K-1v!w10!#K-1v!w10!#K-1v!w10!#K-1v!w10!#K-1v!w10!#K-1v!w10!#K--v!w10GO2S7HO2S7IO2S7JO2S7KO2S7LO2S7M!w1'AQ7L!w1'BQ7K!w1'CQ7J!w1'DQ7I!w1'EQ7H!w1'FQ7G!w1<@Q7M!#`%L6{!{u$]!#78&z!#Ad+]!~r3NO!#AV9!s@%!#AV6!s@%!#AV6!s@%!#AV6!s@%!#AV6!s@%!#AV6!s@%!#AV3!s=%!$&v?6[O1S7OQ6\O2S7P!#72@6}!#3=,}!#6?-}!vK3!$IP%!#6?5!$IP%!#6?5!$IP%!#6?5!$IP%!#6?5!$IP%!#6?5!$IP%!#6?5!$IP%!#6?2!$IP%!#6?Hu!v$-u!#6?-RO!~4/S!ur1!sC$!~4+T!uu1!sC$!~4+U!ux1!sC$!~4+V!u{1!sC$!~4+W!u~1!sC$!~4+X!v%1!sC$!~4+Y!v+-!s@$!~4+ZO2S7[O2S7!y>$]O2S7^O2S7_O2S7`!~4'TQ7_!~4'UQ7^!~4'VQ7]!~4'WQ7\!~4'XQ7[!~4'YQ7Z!~4<SQ7`!#6?3u!w10a!w10!sC%!w1+b!w10!sC%!w1+c!w10!sC%!w1+!#IB-_!sC&!w1+!#IB-`!sC&!w1+!#IB-a!sC&!w1+g!w1,!s@%!w1+hO2S7iO2S7jO2S7kO2S7lO2S7mO2S7n!w1'bQ7m!w1'cQ7l!w1'dQ7k!w1'eQ7j!w1'fQ7i!w1'gQ7h!w1<aQ7n!#6?L7P!{u$[!{u&7O!#6?+[!~r3oO!#6?:!s@$!#6?7!s@$!#6?7!s@$!#6?7!s@$!#6?7!s@$!#6?7!s@$!#6?4!s=$!$&sk6sQ1<Q6r!#Zc%r!#JL17pO1S7qQ13Q7!#x#%;Q7!$JP&7q!$e`'7p!#JL17r!vy%!#ZT4!s@%!#ZT6!s@%!#ZT6!s@%!#ZT6!s@%!#ZT6!s@%!#ZT6!s@%!#ZT3!s=%!$e`m!#l^=!$eg%7s!#U-+7sO!#l]%!$e]+7t!$e]'7tO!#Z_A7s!#K4+7s!$e],7!~,$3Q7u!si%<Q7!#P0$Q7!#P,27vO1S7w!sT$v!x_+!#Hj&7w!$e]'7v!#ZY?7x!xm%!#lF4!s@%!#lF6!s@%!#lF6!s@%!#lF6!s@%!#lF6!s@%!#lF6!s@%!#lF3!s=%!$e]G6!%JV$7y!#f2%S7z!#PAD!#`aA!t'%Q13!s?-!t&%{!xy%!#zy,7!#zy%!$eg17{!sW%}O2Q7}!s\%~Q!s5$13Q7~!yWD!#Qe,!t1$!sw%O2S80!yX%80O1S8!y[&80!#Q{$82Q8!#zS1S83O1S84!sZ$3!y^'8!#vM$WQ84!t%+Q83!y_@8!$z{%!#7I4!s@%!#7I6!s@%!#7I6!s@%!#7I6!s@%!#7I6!s@%!#7I6!s@%!#7I3!s=%!#a:lQ6P!x:$8!#3U+Q8!#{1%!$en16P!xp$87O2Q8!#W&$88Q8!#xy%8!yi$S8!%CS%!#_9$8:!vt1!%CV%!sC&;!vw1!%CY%!sC&<!vz1!%C\%!sC&=!v}1!%C_%!sC&>!w$1!%Cb%!sC&?!w'1!%Ce%!sC&@!w--!%Ch%!s@&AO2S8BO2S8CO2S8DO2S8EO2S8FO2S8G!#aQ%8;Q8F!#aQ%8<Q8E!#aQ%8=Q8D!#aQ%8>Q8C!#aQ%8?Q8B!#aQ%8@Q8A!#aQ:8:Q8G!#aQ/8!%@$'N!wv%!wd%O2S8HO!|]%H!s5%I!#3D:!#aRT!#3M+!s?,!y&%!$qX$8K!tc-KO1Q8J!tc'!$pn%8MQ8!$ET28NO1S8O!u&$N!~,+!$US&8O!sl+Q8!$US28PO1!#am8!s@%!#am6!s@%!#am6!s@%!#am6!s@%!#am6!s@%!#am6!s@%!#am3!s=%!#am@8!vr$Q!v0$!v^&R!#8RD!#amA!x',!s?,!x'%!$pr$8T!x'-TO1Q8S!x''!#w,$S8!#v_&1VQ8V!sH-Q8!#vd1S8W!w_%!#Ro4!s@%!#Ro6!s@%!#Ro6!s@%!#Ro6!s@%!#Ro6!s@%!#Ro6!s@%!#Ro3!s=%!#RoI8M!v%-M!{P0!#yH%!#LM$8Y!us1!#yK%!sC&Z!uv1!#yN%!sC&[!uy1!#yQ%!sC&\!u|1!#yT%!sC&]!v#1!#yW%!sC&^!v&1!#yZ%!sC&_!v,-!#y]%!s@&`O2S8aO2S8bO2S8cO2S8dO2S8eO2S8f!#Ne%8ZQ8e!#Ne%8[Q8d!#Ne%8\Q8c!#Ne%8]Q8b!#Ne%8^Q8a!#Ne%8_Q8`!#Ne:8YQ8f!#Rp2!w?$!w1,!%^~0!sC%!w1+!%^~0!sC%!w1+!%^~0!sC%!w1+!%^~0!sC%!w1+!%^~0!sC%!w1+!%^~0!sC%!w1+!%^~,!s@%!w1+nO2S8oO2S8pO2S8qO2S8rO2S8sO2S8t!w1'hQ8s!w1'iQ8r!w1'jQ8q!w1'kQ8p!w1'lQ8o!w1'mQ8n!w1<gQ8t!#K\L8R!{v$2!#7U&Q!#B\,2!~t3!#Wi%!#BN5!#Wf%!#BN5!#Wc%!#BN5!#W`%!#BN5!#W]%!#BN5!#WZ%!#BN5!#WW%!#BN2!#WT%!#BN5!#b2&!#F6$vQ8!~]$w!#7O@8U!#3?,U!#6B/!$-c28!#LU%!#6B5!#LU%!#6B5!#LU%!#6B5!#LU%!#6B5!#LU%!#6B5!#LU%!#6B5!#LU%!#6B2!#LU%!#6BHL!v%-L!#6B/!#x\-S8!&#n08!#x_-S8!&#n08!#xb-S8!&#n08!#xe-S8!&#n08!#xh-S8!&#n08!#xk-S90!v&1!#xn-S9!&#n,8!#xq-S92O2S93O2S94O2S95O2S96O2S97O2S98!~7'{Q97!~7'|Q96!~7'}Q95!~7'~Q94!~7&90Q93!~7&91Q92!~7<zQ98!#6B3L!w1/99!w11L!w1/9:!w11L!w1/9;!w11L!w1/9<!w11L!w1/9=!w11L!w10>!w11L!w10?!w1-L!w10@O2S9AO2S9BO2S9CO2S9DO2S9EO2S9F!w1&9:Q9E!w1&9;Q9D!w1&9<Q9C!w1&9=Q9B!w1'>Q9A!w1'?Q9@!w1;99Q9F!#6BMw!{v$!$N0&8v!#6B,!#R[29GO!#6B9!s@%!#6B6!s@%!#6B6!s@%!#6B6!s@%!#6B6!s@%!#6B6!s@%!#6B3!s=%!#b5k8IQ1<Q8H!#\T$8H!v?3HO1S9IQ13Q9H!#Jm&9H!vz&9I!#M@'Q9!sa4J!vz%!#b64!s@%!#b66!s@%!#b66!s@%!#b66!s@%!#b66!s@%!#b66!s@%!#b63!s=%!#b6_7z!#b6IQ6!$=p$9K!#V&+9KO!$On-7yO2Q7!$X>$9L!s5%13Q9LO!#[eA9!#PI,!sz$6!$=x&9MO1!sj$!&0f%<Q9M!xi%9M!x-3NO1S9O!sT$!#PX'9!#PX&9O!s{+Q9N!#[_?9!#Pf%!#b@4!s@%!#b@6!s@%!#b@6!s@%!#b@6!s@%!#b@6!s@%!#b@6!s@%!#b@3!s=%!$f1s6Of2Q6!vL/000S9!$J6$9!$J67!$P_2Nf5O1!$f8$9!$J6$9!$J6,9!$J6%!$Q'%9RO2Q9!#ho$9T!s5%13Q9!$J6C9!$J6,!sz$9!$J6&9!$J6%9!$J6'9!$J6%9!#BQ29VO1S9W!sT$!$J6'9!#RU&9W!s{+Q9!$J6@9!#Ol%5!yW5!#Oi%5!yW5!#Of%5!yW5!#Oc%5!yW5!#O`%5!yW5!#O]%5!yW5!#OZ%5!yW2!#OW%5!yW]6!&=_'Ef4!xt,4O!$cr-!$_&$O!s/+!xX$Y!$VU'9Y!xX/!$f;A!sh$Q1N!&OB%1S9ZO2f1Q9Z!zo3[!sE%\!zo7!ty3!su$f3Q5{Q9[!tn%]!zo-]!uE09\O!s'$!sM$^!s5%13Q9^!zoD]!zo-]O1Q!tr%O2S9_!zo&_!zo+_!zo&!&6\1S9`O1S9a!sT$`!zo+`!zo'a!s{+Q9`!zo?!vM01S9b!z}%!$f94!s@%!$f96!s@%!$f96!s@%!$f96!s@%!$f96!s@%!$f96!s@%!$f93!s=%!$f98!#5VJ!&`4+Q15!y9'=f3!&&d13O!&&d1f3!z,3cO1S9df0!wW%!z$%9!$o2,!sG%eQ14f2!{C%9dO2Q9!$o2$9f!{u,f!{u:0!{u,!#Df$IQ9d!yb$!t%$g!{V%hO2f0Q9h!tn3i!sE%j!{u6!tv,9eQ9g!tn&!uA$9i!tm%k!u?-k!{t%!u<'jO2Q9j!sM%l!s5%13Q9l!{tDk!{t-kO1Q!tq%O2S9m!{t&m!{t+!&Wf$Q9m!{t3nO1S9o!sT$n!{t+n!{t'o!s{+Q9n!{tJ!s}$p!{t%3!{t5!s@$\!s@4]!s@&]!s@4^!s@&^!s@4_!s@&_!s@4`!s@&`!s@4a!s@&a!s@'!{t+!s=$b!s=%!{t2!{`/g02;Rf3f2!xP$4S9q!ua<q!ua<q!ua<q!ua<q!ua<q!ua<q!ua9q!ua=i212cppB0121i221e!s1$2i233src!s3$3i241s!s1$4o").
Qed.

(** zlib's leave tail over a state the window step U produced, against the binary's order (lv_pre first) *)
Section UCB.
  (* InflateInvKit (under the E9z modules required above) makes it Global Opaque *)
  Local Transparent UPDATE_CHECK_bytes.
  Lemma ucb_eq : forall s1 s2, is_flags s1 = is_flags s2 -> UPDATE_CHECK_bytes s1 = UPDATE_CHECK_bytes s2.
  Proof. intros s1 s2 E. unfold UPDATE_CHECK_bytes. rewrite E. reflexivity. Qed.
End UCB.
Lemma is_check_total : forall s t, is_check (iset_total s t) = is_check s.
Proof. reflexivity. Qed.

Lemma leave_tail_U : forall flush w (U : inflate_state -> inflate_state),
  (forall s t, U (iset_total s t) = iset_total (U s) t) -> (forall s t, U (iset_check s t) = iset_check (U s) t) ->
  (forall s, is_total (U s) = is_total s) -> (forall s, is_wrap (U s) = is_wrap s) ->
  (forall s, is_check (U s) = is_check s) -> (forall s, is_flags (U s) = is_flags s) ->
  (forall s, is_bits (U s) = is_bits s) -> (forall s, is_last (U s) = is_last s) -> (forall s, is_mode (U s) = is_mode s) ->
  leave_tail flush (U (w_s (RESTORE w))) (w_c (RESTORE w)) (w_r (RESTORE w))
  = (U (fst (lv_pre w)), zret_of_icall (snd (lv_pre w)) (lv_ret flush w)).
Proof.
  intros flush w U Ht Hc Pt Pw Pc Pf Pb Pl Pm. unfold leave_tail, lv_pre, lv_ret, lv_in, lv_out. cbv zeta.
  rewrite Pt, <- Ht, Pw.
  match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end;
    cbv beta iota delta [fst snd].
  - rewrite Pc, (ucb_eq _ _ (Pf _)), <- Hc, Pb, Pl, Pm. reflexivity.
  - rewrite Pb, Pl, Pm. reflexivity.
Qed.

(** the leave's fields that zlib's order reads, through lv_pre *)
Lemma lv_pre_fields : forall w,
  is_wsize (fst (lv_pre w)) = is_wsize (w_s (RESTORE w)) /\ is_mode (fst (lv_pre w)) = is_mode (w_s (RESTORE w))
  /\ is_window_blk (fst (lv_pre w)) = is_window_blk (w_s (RESTORE w)) /\ is_wbits (fst (lv_pre w)) = is_wbits (w_s (RESTORE w))
  /\ is_length (fst (lv_pre w)) = is_length (w_s (RESTORE w))
  /\ ic_outbuf (snd (lv_pre w)) = ic_outbuf (w_c (RESTORE w)) /\ ic_next_out (snd (lv_pre w)) = ic_next_out (w_c (RESTORE w)).
Proof.
  intros w. unfold lv_pre. cbv zeta.
  match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end;
    cbv beta iota delta [fst snd]; repeat split; reflexivity.
Qed.

(** the two window tests agree when the exit's out / left are u32 (the plain loop's RINV) *)
Definition RG (w : iw) : Prop := 0 <= ir_left (w_r w) /\ ir_left (w_r w) <= ir_out (w_r w) /\ ir_out (w_r w) < 2 ^ 32.

Lemma lv_out_eqb : forall w, RG w -> (lv_out w =? 0) = (ir_out (w_r (RESTORE w)) =? ic_avail_out (w_c (RESTORE w))).
Proof.
  intros w (L1 & L2 & L3). unfold lv_out. cbv zeta.
  change (ic_avail_out (w_c (RESTORE w))) with (ir_left (w_r w)). change (ir_out (w_r (RESTORE w))) with (ir_out (w_r w)).
  rewrite wrap32_id by lia.
  destruct (Z.eqb_spec (ir_out (w_r w) - ir_left (w_r w)) 0), (Z.eqb_spec (ir_out (w_r w)) (ir_left (w_r w)));
    try reflexivity; exfalso; lia.
Qed.
Lemma lv_need_eq : forall flush w, RG w ->
  lv_need flush w = leave_need flush (w_s (RESTORE w)) (w_c (RESTORE w)) (w_r (RESTORE w)).
Proof.
  intros flush w G. unfold lv_need, leave_need. destruct (lv_pre_fields w) as (E1 & E2 & _).
  rewrite E1, E2, (lv_out_eqb w G). reflexivity.
Qed.

(** leave_tail_U's side conditions for the window steps U = uw_core (uw_fresh? s) .. *)
Ltac uwU_t :=
  first [ rewrite <- uw_core_total; reflexivity
        | rewrite <- uw_core_check; reflexivity
        | let F1 := fresh in let F2 := fresh in let F3 := fresh in let F4 := fresh in
          let F5 := fresh in let F6 := fresh in let F7 := fresh in let F8 := fresh in
          edestruct uw_core_fields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8);
          first [rewrite F1 | rewrite F2 | rewrite F3 | rewrite F4 | rewrite F5 | rewrite F6 | rewrite F7 | rewrite F8];
          reflexivity ].

(** same exit state: the binary's leave is zlib's, except on the denied grant *)
Lemma leave_same : forall flush w a, RG w -> lv_so flush w a <> None ->
  lv_fin flush w (lv_so flush w a) = fst (inf_leave_p a flush w).
Proof.
  ltac2:(KReplay.run1z (kr_t_InflateHmBridge ()) [] "#&Y-p%1p%2p%3p%4p%5p%6p'2g003gS10g02fdg0188S11g02h:S12g02hZS13Q10Q10pB1000O2S14O1g02igf1!s/$k>S15g005[S16Q11g002FS17!sC%WS18f3f2f1O3g02m1S19Q17O1O3!sG$mSf!s/%ZaS1:Q16Q10g01KdS1;g02o5S1<Q17g02oRS1=g030kS1>f3O1O3S1?O1Q1;g032FS1@g033[S1A!sD$1S1BO1O3Q!s},2cUS1CQ!s\%CQ!sF11Q1!tX$354S1D!sK&DQ!sk41RcS1E!sF&E!sF52dnS1F!sF&F!sF0g01GfS1Gg036SS1Hg037nS1IQ17Q1=Q!uM,JO1Q!sE$8KS1KQ!uH,L!ss%!t8%39`S1MQ!sT%MQ!sC%O2!s$,!td+Q1;Q!vf$!t5&4!t5%N!v\$Q1@Q1A!s:$1S1O!uE0!vE$N!vM&O!vM5!v@$N!s-&!sa3E!sA&E!sA5F!sA&F!sA2GQ1HQ!v//!tx&P!v/$Q!v&%!tx&Q!v&,!uu$P!u}&Q!u}1!sH$2!yZ$3;=S1RO2S1Sg03<OS1Tf6f5Q18f6f5f4O3O3!vF$S!uV$0!x}$=jS1Uf4f6f5O3O3O3f0!vs96!tF$!vp-6O1!s$$!vm2!sY-!{n$S1V!w#&!s\$7!uT%W!w3:V!s-&W!w35V!w3&W!w35V!w3&W!w3@!t]&X!w3/!t]&Y!w32X!w3&Y!w33!u`:8!t%%Z!u`/8!t%%[!u`:Z!s-&[!u`5Z!u`&[!u`5Z!u`&[!u`@!t]&\!u`/!t]&]!u`2\!u`&]!u`/!sF$SQ1Tf:f9Q18f:f9f8!yV5Q1Uf!sC$!yQ3!v<1:O!yQ&!v9':!yQ3!v6-!s^-;!u=%^!s@&!sa$;!u=%_!vT5^!vT&_!vT5^!vT&_!vT@!t=&`!vT/!t=&a!vT2`!vT&a!vT1!uC?<!t+%b!uC/<!t+%c!uC5b!uC&c!uC5b!uC&c!uC@!t=&d!uC/!t=&e!uC2d!uC&e!uC,!xo,>f=Q18f>f=f<!xo9<f>f=!xo0!uw9>!xt'!ut'>!#3G5E!sY0?!u;%f!v'&!s\$?!u;%g!v75f!v7&g!v7@!sz&h!v7/!sz&i!v72h!v7&i!v7/!ty:@!s}%j!ty/@!s}%k!ty5j!ty&k!ty@!sz&l!ty/!sz&m!ty2l!ty&m!ty'!x0,BfAQ18fBfAf@!x09@fBfA!}y3!uU1B!x''!uR'B!x'6F!sY0C!sY'F!sY&C!sY3!ug4!sY$S1n!ug/!s\$S1o!ug2n!ug&o!ug,!tV:D!tV3D!tVD!sY$S1p!tV/!s\$S1q!tV2p!tV&!s>$!w=/FfEQ18fFfEfD!w=9DfFfE!w=3!u21F!u23F!u2DG!u2%r!u2/G!u2%s!u22r!u2&s!u2'!sy:H!sy%t!sy/H!sy%u!sy2t!sy&!s>,!v'$JfIQ18fJfIfH!v'9HfJfI!v'0!tU4J!v''!tR'J!v',!tO+!sV-K!sV'M!sV&K!sV'g00;:S1vg00GZS1wg03?GS1xfM!w,&L!uT%y!s_&!s5&zg03@cS1{!s:+O4S1|Q1wQ15!tR$1Q17O1!s7$!s1%f0!#5e$!sA,!#5k0M!vy%}O1g00]HS1~!#J,$;RS20!sP0N!sP$21!v43!s>&2!u_%22O1S23g03B8S24!sD$4O2S25!tP$4!tf+LQ12Q!#Ll0!u&/~Q17Q20g03CSS26!tX0P!t@%7f1f0O3S28!ta3!sG&9!ta&9O1S2:Q24!s?$4O2i201pi211bi221gn2001120000120121122Q!#M^%i231an101123000210!sO$S2;i241x!s@%4!s@'10!u1'1}O2S2<n010!s#$20!sB$!#N[+!zZ,OfN!ww/1!ww521O1S2=!v4+!v+0O!uc%>!u{3!s>&?!u{&?O1S2@Q24!s?$!wY$A!wY2M!wYHQ!wT2Q!t6%B!wT'C!tW3!sG&D!tW&DO1S2EQ24!s?$4O2!wE?!w@7F!w;<21O2S2G!w;1!~K7MfOfNO3O3S2HO3i252NNpB1125pB0121Q1v!wL%!|?&yO1S2I!s9,!|{:Q1xfN!}x&M!}i$2J!}x&!s5&KQ!}s%M!}s&2L!x\1f0Q25Q2;!uY6!ycWQ1xfO!t_&N!tP%!#4:&!s5&N!t_&!s5&OO4S2P!tb21Q2AQ!w=8!w262HO3!vi%i261o!vn$6!vn$!#6N$zO1!s1$!va;!v03!{f$JO1S2Q!zA-!tc$3Q!#3g+!sU$!#3dRQ28f3Q!~y0!zKQ!wmk!w93!uk$MO1S2R!t{->f2Q!}y0!uk2!}vKCf4Q!}8^!xvS!xq$3!xq$!#;i$!xq$0!xqN!xi1Q1HQ2NO1S2Sf1!xqf!#=f+P!{k%TO1S2Uf3!y,~!y,Z!x}1!u/,O!u/%VO1S2Wf2!y9f!t&,Q!t&%XO1S2Yf4!yM~!yM1i271z!yR$7Q!#@r%!#@uM!vH22WQ1MQ!v?%Z!v=g2Y!sw$!v4$[!v2~!y?:PfO!#>rA!#8C$!y/&\O1S2]!u7-7Q2U!u7$!{R$^!{P-!v02N!#>RWR!#>1$_!#>R$!yb,R!t]%`O1S2a!tN$!s1$bQ24!sB$!v_g!tb&>O2!#>FB2!vN,!s9-!sG+O2S2c!w+$!sO4O2S2d!w<+2dQ2]g03DmS2e!sz5!#C;'@!#3j,fQ2UQ2^g00KXS2gg00LjS2hg03EMS2i!#=+%!sS&jO1g03FeS2k!wx$O2O1S2l!wu%9!t`%4Q!tJ7!x:[@!wt-m!x4&2aQ2bQ2gQ2hQ!tp+!sJ&nO1Q2k!x=$!tk%o!x:Ci283ans!x/%8!xA-!tW$0g03HCS2pg01QRS2qg00I5S2rg00J8S2sO1Q1EQ2\O1O2Q2rQ2s!tH$2O4!y%41Q!w\=\!v`/!}/22e!yD01!{E$Sf1g03ITS2tfSf0Q2`Q2nO4S2u!sV$7Q1Rg03K0S2v!vd&!#6>%wg03LKS2xO2g03M`S2yQ2Xg03O?S2zO2O4S2{i292soi2:2s'!u>%9!u>':00f0O4i2;5asked!vz&4!vz'912;O3!#6;&f0Q2Q!z]%O!~{+!#^X/2>O!}S&!#6Q0!#D$1!y+,BQ2YQ!#5B/S2|!yx2O!#34WSO1O3!#312S!vU%}O1S2~Q1MQ!s1$30Q24!sB$!yu:S31!#34P!#6\6RfQ!v#22!u3-_!{p'!#4b'S3!#652P!v#XT!v#7T!v#$33O1S34Q1MQ!s1%5Q24!sB$!v#<6!v#O!#5tF2c!v4&2df2!|c>0Q2m!vB'oO4S37!#4VPP!#4VQ!v@$!vU&34Q35!#4S2!va&8!#4S$33!#4S$!vX=9!vX1!#4L4Q2pQ2q!#3~&Q1EQ2w!#482S3:!#4;;!#3]6Q2tfUf0Q33Q38O4S3;!#3X'Q!#3S'!{|%3<Q2xO2Q2yQ2}Q!#3D%3=!#388!#3/@i2<4Ewbk!s4$<f0!#3/57!xH&3f0O2!#3732|!|R/g03PVS3>Q1SQ2tfSQ37!#5y'3?!uG-0!xR$!{_%7!#>q%f1i2=1y!wZ3412=!}%2Q2y!#Va/RO1O3g03Q2S3@fSfR!#8Y$g03RMS3AfSfR!yK%f0Q2~Q!#3L,S3Bi2>1spB012>!sx$0g018ZS3C!sY%g02<kS3D!yw$2S3E!yz'!}5&S3F!s]$6!zU&3Df2f1O2S3G!}{,U!w~%HO1S3I!}{$!s1$JQ24!sB$4f0O3i2?1i!tW$?g00:AS3KQ17Q3FO2Q3DQ20f1!tJ4Lf0O2g03SnS3Mf1f0!sH15O6i2@1t!s|$@!u[/Q!uV-KfS3N!uV'O!t24P!uV1N!uV'QQ3IQ!u:2!u5%Q!u0&PO2Q3NQ!tt+UPS3R!tt8!to2g03W2S3S!wv6T!#k/'g02[<S3UQ3BO1Q3Uf0O!#l~-g02\VS3V!sE&V!sE5^0S3W!sE&W!sE5_IS3X!sE&X!sE5`cS3Y!sE&Y!sE5b<S3Z!sE&Z!sE2Q1C!s@%1C!s@'!#kD&!s=%F!s=%!#x$&!s$%S3[!sh,3UQ3L!um%1O1O3S3\!sC-V!sC&Vf!#p213W!s@&W!s@4X!s@&X!s@4Y!s@&Y!s@4Z!s@&Z!s@31C!s@%1Cf1!uW2!s=$F!s=%!uU1]!uR,20f2!yu2S3^!uf%2O1!#np,!sS%!#;w,V!|z%_O1S3`!|z$!s1$aQ24!sB$4!sl%!$2&$3b!vT020f4!sp,W!sp%cO1S3d!sp$!s1$eQ24!sB$4S3f!w+%4!w+5!s@$W!s@4X!s@&X!s@4Y!s@&Y!s@4Z!s@&Z!s@31C!s@%1C!s@'!w++!#z'$!s=%!w+1g!uh35!uh,X!uh%hO1S3i!uh$!s1$jQ24!sB$4S3k!uh%5!v]%l!uk1!sC$W!sC%!uk1!s@$X!s@4Y!s@&Y!s@4Z!s@&Z!s@31C!s@%1C!s@'!uk+!s=$F!s=%!ui/m!yB06!uf,Y!uf%nO1S3o!uf$!s1$pQ24!sB$4S3q!yE%6!z31!vW$7!so,Z!so%rO1S3s!so$!s1$tQ24!sB$!z3$V!$1y%3u!vT020f!#\s,[!sp%vO1S3w!sp$!s1$xQ24!sB$4S3y!w+%8!w+5!s@$X!s@4Y!s@&Y!s@4Z!s@&Z!s@31C!s@%1C!s@'!w++!s=$F!s=%!w+/z!uL39!uL,\!uL%{O1S3|!uL$!s1$}Q24!sB$4S3~!uL%9!vA$40!uO1!sC$X!sC%!uO1!s@$Y!s@4Z!s@&Z!s@31C!s@%1C!s@'!uO+!s=$F!s=%!uM+41!yS0:!uJ,]!uJ$42O1S43Q1MQ!s1%4Q24!sB$4S45!yS%:!yS1!v;$;!so,^!so%6O1S47!so$!s1$8Q24!sB$!yS$W!$2>%49!v8020f<!sp,_!sp%:O1S4;!sp$!s1$<Q24!sB$4S4=!vh%<!vh4!s@%Y!s@4Z!s@&Z!s@31C!s@%1C!s@'!vh'!s=%F!s=%!vh,>!u03=!u0,`!u0%?O1S4@!u0$!s1$AQ24!sB$4S4!#<w%=!u}%C!u31!#<u%=!u35!#<p%=!u35!#<p%=!u32!#<p%=!u3,S4D!xs0!#eQ,a!u-%EO1S4F!u-$!s1$GQ24!sB$4S4H!xs%>!xs1!uw$?!so,b!so%IO1S4J!so$!s1$KQ24!sB$!xs$X!$2]%4L!ut020f@!sp,c!sp%MO1S4N!sp$!s1$OQ24!sB$4S4P!vL%@!vL5!s@$Z!s@31C!s@%1C!s@'!vL+!s=$F!s=%!vL'Q!tl3A!tl,d!tl%RO1S4S!tl$!s1$TQ24!sB$4S4U!tl%A!ua%V!to1!sC$Z!sC%!to1U!to%A!to2!s=$F!s=%!tm%W!x;0B!tj,e!tj%XO1S4Y!tj$!s1$ZQ24!sB$4S4[!x;%B!x;1!u[$!#jS,f!so%\O1S4]!so$!s1$^Q24!sB$!x;$Y!$36%4_!uX020fD!sp,g!sp%`O1S4a!sp$!s1$bQ24!sB$4S4c!v0%D!v05c!v0%D!v02!s=$F!$3_%!v0$d!tP3E!tP,h!tP%eO1S4f!tP$!s1$gQ24!sB$4S4h!tP%E!uE%i!tS1h!tS%E!tS2!s=$F!s=%O2S4j!w[0F!tN,i!tN%kO1S4l!tN$!s1$mQ24!sB$4S4n!w[%F!w[1!u?$!#NC,j!so%oO1S4p!so$!s1$qQ24!sB$!w[$Z!$4/%4r!u<020fH!sp,k!sp%sO1S4t!sp$!s1$uQ24!sB$4S4v!ul%H!ul2!s=$F!s=%O2S4w!t43I!t4,l!t4%xO1S4y!t4$!s1$zQ24!sB$4S4{!t4%I!u%%|!t7-!s@$F!s@'}!v{0J!t2,m!t2%~O1S50!t2$!s1$1Q24!sB$4S52!v{%J!v{0!t{%K!so,n!so$53O1S54Q1MQ!s1%5Q24!sB$4!tx%K!t^$56!tx,20fL!sm,o!sm%7O1S58!sm$!s1$9Q24!sB$!sm$FfL!sm%:!#yL%3UfMO!#yK$6Q10f!s8$NO1!#QF%7S5;Q3K!sP,O2S5<!v'&M!tK,p!tK%=O1S5>!tK$!s1$?Q24!sB$4S5@O1fIO6i2A2H!#Qk$Ai2B2H!#{+$!$/'$!#\D$!#gq$12!s/&i2C2H7!sL$Ci2D2H4!s2$D!sX=!sR'E2H!u=%E!sR+1!sR;F2H2!s2$F!sREG2H1!s2$G!sREH2H!s2%H!sREI1H!s1$I!sQ=i2J2a0pB212J!#UJ'Q3TQ!#R@$3\Q!#Or+WQ!#O^$W!#O^'3bQ!#L3$3lQ!#IQ+WQ!#Hy$W!#Hy'3uQ!#Ej$40Q!#CL+WQ!#Bt$W!#Bt'49Q!#@%$4CQ!#>#+WQ!#=O$W!#=O'4LQ!#:x$4VQ!#9:+WQ!#8b$W!#8b'4_Q!#6O$4iQ!#5,+WQ!#4U$W!#4U'4rQ!~^%4|Q!}X,WQ!}$%W!}$+56Q!{P,W!{P4W!{P1A!{P'W!{P'B!s{$@O1fA!#Y_%A!zlC!x:%!z`I!zZI!zTI!zNI!zHI!zCC!z=IV!z=&V!z=BV!z=&V!z=BV!z=&V!z=BV!z=&V!z=BV!z=&V!z=BV!z=&V!z=BV!z=&V!z=9V!z=4V!z=1C!z='V!z='D!s{$@O1fE!z=~!z=~!z=~!z=DX!z=&X!z=BX!z=&X!z=BX!z=&X!z=BX!z=&X!z=BX!z=&X!z=BX!z=&X!z=BX!z=&X!z=9X!z=4X!z=1E!z='X!z='F!s{$@O1f=!z=~!z=~!z=~!z=DY!z=&Y!z=BY!z=&Y!z=BY!z=&Y!z=BY!z=&Y!z=BY!z=&Y!z=BY!z=&Y!z=BY!z=&Y!z=9Y!z=4Y!z=1G!z='Y!z='H!s{$@O1f9!z=~!z=~!z=~!z=DZ!z=&Z!z=BZ!z=&Z!z=BZ!z=&Z!z=BZ!z=&Z!z=BZ!z=&Z!z=BZ!z=&Z!z=BZ!z=&Z!z=9Z!z=4Z!z=1I!z='Z!z='J!s{$@O1f5!z=~!z=~!z=~!z=C1C!z=%1C!z=A1C!z=%1C!z=A1C!z=%1C!z=A1C!z=%1C!z=A1C!z=%1C!z=A1C!z=%1C!z=A1C!z=%1C!z=81C!z=31C!z=1K!z=&!sP%O2S5L!s{$@O1f1!z=~!z=~!z=~!z=&O<O4!vp$SQ1TfSfRQ32O!$6L2!$2S03?!$5e+O3O3ei2K2_!#S|$K!s+$<i2L2bw!s2$Lf0O!zA%!$1K%2=!se$3O1O3!$69&!$=[3!$6M+0Q!$;Z>!$;H@!sl,1Q!$9G>!ugB!$5<&!sz5!$6i>2uQ2{!$5'4Q3:!vU%!$@y%N!sy$!$9$4!v10!u3,!u_1TfS!$9d=1!$=A;U!|o$1!$9j$!$$u/O2S5M!$4r21122!vBL!t]K@Q!$3`&!tW1!$;C0!sG$!$;@%H!$;@@Q3;Q!$9=6!$;;:3<!$HM4!$EZ/!wY@5M!wY0!$9''W!uV0!$+<$5!$3{$3Q3`Q3a!uY3!sJ&O!u\&_!u\'Q3_Q5OO4S5P!$9q/26!$9t2VO1f1!v13412=!tE1!$,W%!$9u2V!}@$3@fWfV!u|%Q3AfWfV!ws+f0f3f2O3S5QQ3dQ!$,Y-5R!#3N$Q!$7=0Q3DQ26f1f4f3O3S5Sf0O2Q3iQ!$'S-5TQ!$7A-26Q3G!%6$$Q3oQ!$%=,!$7A35T!$9K&Q5S!s}4U!t;%MQ5Sf0!sD1!$7R4!u+1NQ!ty:V!ty4Q!tyJV!$9<$!td'R!tdI3SQ!w36WQ!#p7+UQ5RO1!s-$!%:K%!sA+V!sA&V!sA5W!sA&W!sA5X!sA&X!sA5Y!sA&Y!sA5Z!sA&Z!sA41C!sA%1C!sA+!s>%F!s>&F!s>&!#}9&!#wf%5X!u\1U!u\&SO1O3S5Y!u_1U!u_&S!u_5U!u_&S!u_5U!u_&S!u_5!#xM$!sA5Z!sA&Z!sA41C!sA%1C!sA+!u_+!#xM$!s>&!u]1Z!uZ,!|t%2!yh8S5!#xC%!$9/5Q26f3!%>{$S5\Q3sQ!$1j1UQ5\!vU%]!vU0!sa%4f7f6O3S5^Q3wQ!$1[-5_!vu&^!vu5_!vu&^!vu5_!vu&^!vu5_!vu&^!vu5_!vu&^!vu5_!vu&^!vu2_!vu&^!vu5`!u_65f8f7O3S5aQ3|Q!$1n-5b!u_&a!vE%c!ub1b!ub&a!ub5b!ub&a!ub5b!ub&a!ub5b!ub&a!ub5b!ub&a!ub2!%9h%5!%;4/O2S5d!xy36!%>f$Q43Q!$1~-5eO!$8S:Q26f7!%?%$S5fQ47Q!$1n1VQ5f!v8%!$<g-!#;'%f8f;f:O3S5hQ4;Q!$1_-5i!vX&h!vX5i!vX&h!vX5i!vX&h!vX5i!vX&h!vX5i!vX&h!vX2i!vX&h!vX3j!uB69f<f;O3S5kQ4@Q!$1q-5l!uB&k!v$%m!uE1l!uE&k!uE5l!uE&k!uE5l!uE&k!uE5l!uE&k!uE2l!uE&k!uE/S5n!xu3:!%>l$Q4FQ!$2$-5oO!$7u:Q26f;!%?/$S5pQ4JQ!$1p1WQ5p!us%q!us0!sa%<f?f>O3S5rQ4NQ!$1a-5s!v;&r!v;5s!v;&r!v;5s!v;&r!v;5s!v;&r!v;2s!v;&r!v;1t!t}6=f@f?O3S5uQ4SQ!$1r-5v!t}&u!uc%w!u$1v!u$&u!u$5v!u$&u!u$5!$&j$!sA+!u$+!$&k$!s>&!t~'x!x;3>!%>w$Q4YQ!$2$-5yO!$7=:Q26f?!%?:$S5zQ4]Q!$1p1XQ5z!uV%{!uV0!sa%@fCfBO3S5|Q4aQ!$1a-5}!uv&|!uv5}!uv&|!uv5}!uv&|!uv2}!uv&|!uv/~!t`6AfDfCO3S60Q4fQ!$1q-61!t`%60!uF$62!tc0!sD%Z!sD&!tc0!sA$1C!sA+!tc'!s>%F!s>&!ta$63!wY3B!%?;$Q4lQ!$1~-6!$NY%!$6[5Q26fC!%?V$S65Q4pQ!$1n1YQ6!$KY$66!u90!sa%DfGfFO3S67Q4tQ!$1_-68!uY&7!uY58!uY&7!uY28!uY&7!uY,9!tC6EfHfGO3S6:Q4yQ!$1n-6;!tC&:!u%%<!tF1;!tF&:!tF2;!tF&!%QF$2S6=!vw3F!%@/$Q50Q!$1z-6>O!$5w:Q26fG!%@J$S6?Q54Q!$1j03ZQ6!$?Z$6@!tt0!sa%HfKfJO3S6AQ58Q!$1^,S6!$B<$Q6!$<~1!s>%F!s>&O2S6C!s~6IfLfKO3S6DQ5>Q!$19-6E!s~&!%Fc$6F!t%-E!t%&!sA&G!v=3JfMfLO!$V&,qO1O1S6HO1Q1MQ!s-$24!s<$4S6IO!$5O:Q26fKfNfMO3S6!$6L,r!su%K!su&K!su%r!vi&1CQ6!ss$S6L!u',!st%L!%9H$S6!$4=,s!st%N!st&N!st%s!st'FQ6!%B\$6O!$5]'Q26fMfPfOO3S6PO1Q5;Q!$5@&Q6P!t&,t!t&%Q!t&&Q!t&%t!uo%R!$5;$pB!#`~[!#_>>!#`~~!#`~~3!#Pj+5WQ!#Mz$5YQ!#KL+WQ!#K/$!$4X+5]Q!#Gt$5cQ!#EC+WQ!#D~$!$4X+5gQ!#B0$5mQ!#?t+WQ!#?W$!$4X+5qQ!#<~$5wQ!#;/+WQ!#:j$!$4X+5{Q!#8V$62Q!#6|+WQ!#6_$!$4X+66Q!#4h$6<Q!#3S+WQ!#36$!$4X+6@Q!}\%6FQ!|d,WQ!|1%!$4X+6LQ!zK,WQ!z@%AQ!$40$!ym$A!ym~!ym~!ym~!ymDV!ym&V!ymBV!ym&V!ymBV!ym&V!ymBV!ym&V!ymBV!ym&V!ymBV!ym&V!ymBV!ym&V!ym9V!ym&CQ!$3`$!ym$E!ym~!ym~!ym~!ymDX!ym&X!ymBX!ym&X!ymBX!ym&X!ymBX!ym&X!ymBX!ym&X!ymBX!ym&X!ymBX!ym&X!ym9X!ym&EQ!$38$!ym$=!ym~!ym~!ym~!ymDY!ym&Y!ymBY!ym&Y!ymBY!ym&Y!ymBY!ym&Y!ymBY!ym&Y!ymBY!ym&Y!ymBY!ym&Y!ym9Y!ym&GQ!$2h$!ym$9!ym~!ym~!ym~!ymDZ!ym&Z!ymBZ!ym&Z!ymBZ!ym&Z!ymBZ!ym&Z!ymBZ!ym&Z!ymBZ!ym&Z!ymBZ!ym&Z!ym9Z!ym&IQ!$2@$!ym$5!ym~!ym~!ym~!ymC1C!ym%!$2@,!ym81C!ym%!$2@,!ym81C!ym%!$2@,!ym81C!ym%!$2@,!ym81C!ym%!$2@,!ym81C!ym%!$2@,!ym81C!ym%!$2@,!ym/1C!ym&KQ!$1p$!ym$1!ym~!ym~!ym~!ym&!$1p0WfV!$+\;V!w3$!$#16O!$+EB5P!$&\:5N!$&\8e!tl$!$2f$!$aC$1!wz-1!x#$121!s%$!$bo$0!$3$$!$2b09!s-0!%=3$1:K!ug,QfP!sD,!u:@!%?n-2f!%?b+T!%?b%!%AK;f!uX9f0Q3K!tx3O2O1O!uf%5!$-A$601021!uh%!s>$<!s>2101f?O1!xB$6!%?~2<!$,t8OQ2MQ2NQ2OO4S6S!uR,!$,$1N!$,$:!up$2Q3@fOfN!uJ%Q3A!%`I$7f!zE%!$&5'!%;M$E!uN&@!sC7O!sC5!$ia'0!v1+!s>/W!s>:V!s>:X!s>:Y!s>:Z!s>9!%:J%!s>&!|K1OfNQ2G!y]B6S!$;=1!sp$Kn0!x9%02010!x;%!%pq>!%Q&$!%`x,I!}m,1}Q1HQ2!#`N%2!#`N%M!}_%!sX$!$9s+K!%K+K2>!}6$3Q2WQ!%at/!$6B71!%Q4N!t4$!#3p-!$p#$6T!%]T2!{3/S6U!w@,NfM!%jZN2S!v8$NO1S6VQ!%j[e2UQ!%av/!v2d!%jH2O3S6W!%QSHwQ2d!ux,2dQ2Q!%Q]@MQ2SQ6V!$9F+2!$9:%2N!$9:&!%QqPL!ykMf!yk'!v_%l!v[I!%QBGJO!%^T`J!%^TUQ2tfQf0Q2TQ2j!vI&!#9&'\!#9&+V!#9&%!%QcVeQ!{`+!y%5UfL!#l@$O3S6X!sY,!&0c1!|o&YO1f0O6Q1HQ!s2$1O6Q1DQ6T!#V4$g03XUfMfLO2g03Z1fMfLfJO3O!#9]218!sA$KO3!$E68!}U$8fN!#nw$O3Q!ti-fIO1i2M3En!%{m$Mi2N3Eob!s3$N!#C-AIi2O3_!$x|%O!sSEP3_!$x}%P!sSC!s+$<!#BHAIi2Q3_!$yL%Q!sSC!#88$!#BuA!$Mg$5i2R1G!s1$!$AP$3i2S1!$Ly$Si2T5flush!s5$To").
Qed.

(** the denied grant: zlib's leave returns MEM over the restored exit, without the totals / check *)
Lemma leave_none : forall flush w a, RG w -> lv_so flush w a = None ->
  fst (inf_leave_p a flush w) = (iset_mode (w_s (RESTORE w)) MEM, zret_of_icall (w_c (RESTORE w)) Z_MEM_ERROR).
Proof.
  intros flush w a G. destruct (lv_pre_fields w) as (_ & _ & Ewbk & _).
  unfold lv_so. rewrite (lv_need_eq flush w G), Ewbk. unfold inf_leave_p. cbv zeta.
  destruct (leave_need flush _ _ _); [| intros N; discriminate N].
  destruct (is_window_blk (w_s (RESTORE w))); [intros N; discriminate N|].
  destruct a as [[b g]|]; [intros N; discriminate N| intros _; reflexivity].
Qed.

(** the binary's leave at another length: the same, at that length *)
Lemma lv_pre_len : forall w l, lv_pre (wl w l) = (iset_length (fst (lv_pre w)) l, snd (lv_pre w)).
Proof.
  ltac2:(KReplay.run1z (kr_t_InflateHmBridge ()) [] "##~$p%1p%2p%3p'2g02fdS10Q10g003gS11g005[S12g02h:S13g002FS14g02oRS15O2S16g030kS17g03[PS18f1f0O2O1g03DmS19Q14Q15g008dS1:g02o5S1;!s<%Q17f1O1O3f0O2g037nS1<!sA2O4O3i201lpB1120f0!sw'3\gQ!tr$;:S1=!s<$:g03^@S1>f3g03_[S1?!sk$2S1@f0O2S1A!sN$2Q16Q13!t8'6g00GZS1B!s1%V6S1Cg00H:S1Dg00HXS1Eg00@ES1Fg02^0S1Gg02<kS1Hg03a4S1If0g03bOS1Jf2!t@%Kg01@^S1Lg00>NS1Mg02[<S1NQ1KO1g00KXS1Og00LjS1Pg03EMS1Qf!vY%FeS1Rg03chS1Sg03eHS1Tg03fgS1Ug03hHS1V!u\$ihS1W!tB%g03k@S1X!s4+lYS1Y!s4+n2S1Z!tl'[O1O2O1S1\O!s8&]!tc$I5S1^g00ISS1_Q1_g00J8O1O1S1`O1S1aO2g00J]S1bO2O1Q1DQ1EQ1\Q!s6%S1cO2Q!xd,2KfS1dQ1]g03oKS1e!s1$2\VS1fQ!tA%40nS1!x9%36SS1hg042CS1ig043dS1jQ1[Q1LQ1Mg045DS1kQ1[O1Q1OQ1Pg046aS1l!vU%488S1mQ!uS'!uP'n!se+9US1oQ1nO1Q!uo,pO1!sp$39`S1qQ!s6%\O2Q1\O4S1rO3S1sO2g04;3S1tQ1pQ1sO2O4!u^+Q1]Q1pO4n010!s#$20101!sE+f1g04<PS1uf0Q1M!s%%g02`cS1vf1O1Q1BQ1!vj&g02b<S1w!s>%!w'&^Q!wS$!s%'`O1!s$%S1xO1S1yQ1b!tJ-000O2!sz'Eg02cUS1zf1!vA$>1S1{O2!sz'!sf$|O1S1}!sk<g04?GS1~!xX$!sn'?dS2!sH$!s:-A:S21O2!t+,|!ts$22!t%6O2O4S23i211xi221si231cn2001121000121122123!w,-:Q!#3A+!}u,!tt$6Q1C!zL'FQ1GQ1HQ1IQ1>f4Q1?!{]%Q!}T+24!y&%Q1NQ24!x}/25O1Q1aO2!wC+cO2S26!tT-dQ25Q1e!s+$fQ!sW%rO3S27O2S28Q!y:%!s4%9!y=/25!y=723!ul7S2:O3f!u'$!#5i&2:O3O4S2;O3i241ipB0124Q!#5S&!ue$@Q1J!#5J%2<f0O2S2=!#5J7!vS;f0!v8+f0!v70>!v76!v41>!v4$>!v4$>!v4+?O2!v1'?!|E12>!v-MQ2;O3!uh-1!x%$<O1S2@!s4$!uWKQ1:Q24!vx%LQ1Mf0!uZ-A!uZDA!uZ$A!uZ$A!uZ+B!uZ,B!uZ2A!uZRi251z!u_$5!xI-HQ2<!w_&2@!#5R$Q1Q!#3'$RQ1SQ1TQ1UQ1Vf2Q1W!xp%Q1X!s/'Y!s/'Z!y3'C!#8O%2D!s,%EO2S2F!yH%G!yHM!y:%!vP>f0Q1ef0Q1f!sQ%!vM$H!vM,H!vM0f0!y$^g04BQQ1!v2$1i265bytespB1126i275check!s5$7S2I!x6$FO1Q2I!ySL:Q25f!v]$J!#3+7K!yB1J!un$Q!sS%rO2S2L!uo,L!y>2J!up$S2M!usR5!{u'f!uE$S2N!{u?!tq4!#4w$f0!w`&O!to,O!to$!t^]G!t^&P!}UJf0!}1BJQ27O2Q29!te]!|[%dQ2F!xm%Q2NQ1g!to$hQ1iQ1jQ2C!#5W&kQ2CO!#?O%Q1l!|{%mQ!|I'!#3:&Q!sV'oQ2QO1Q!|`%O2S2RO1!sa$qQ!s1$2DO2Q2DO4S2SO3S2TO2S2Uf0O2!|~?!#9q,f0!usZ4!{002P!w/1!s>$2D!#CI&2VO2S2W!tM$B!te;f0!#=,0d!#<^+5Q1?f3!#<^&!s/$S2X!#<^,X!vs,Qf3!#4p44Q1W!sg'X!s/'Y!s/'Z!sy'Y!#4p&Z!w6'[!xC$[!{q$[O1!xH4Y!xH-Y!xH/3!xH&Y!xH1\!xH-\O1Q!t8,]!xH,]!s?&Q2ZO4O3S2^O2S2_f2O2S2`Q1tQ2]Q!s;%a!#Db/:Q2[!sL%bQ2]!#5KJ!#ACH!we/2_Q!tH12[!t>MS2cO3f2O!#?m-c!#NT$f0!~H'zQ28O1S2d!~H-!t;+`Q1uQ2a!#Fw'Q1vQ2`O1S2e!#Fv-Q1w!s=$!zT+!#FS?f0Q!#FD$!#F44S2f!sO,~!sR%!#F$%f0Q!#Ev%!#Ei5S2g!#El$!u2C_O1!u/4_!u/@S2h!u2-!vN$_O1S2i!u;>j!u;1Q2i!u<'!s1$!u=>k!#H'&l!#782w!wn&m!wnH!wf1f0!uW@nO2Q!u&$!tM'Q!tM5v!tM&o!tMGf0Q!vT$!s{;g00:AS2p!sl01:Q28!#=7$q!sv$9!uE-o!w|02m!z$IQ2d!wl<!wi3d!wi,d!wi>O!~S$rO4O2!v3$qO1S2sg04C1S2t!u8&O6!wv$!sB$ug04DQS2v!sB-z!sB&wg04F1S2x!sB-!vy2!v%5s!v%1u!v%Kw!v%Lw!v%,w!v%B!#5k1!#5'+!u7+8Q2rO4S2y!#M$3y!#49$e!#48,5O1S2z!yy7b!u~$]!~+1bO1S2{!~/4b!#48B2fO2Q!#395!t38[!#395[!#39A|!#392[O1S2}!#39=~!wK3}!wK,}!#39>3!#T>&31!#3955O1S32!voH2{Q!~h%~O2Q!s|'Q!s|5v!s|&3!s|Gf0Q!v'$!s{<!~c22JQ1uQ1p!te,33!wD032!{VKz!{VLz!w1,z!~YC34!~Y+JO1S35Q2t!#Jw%!~T&!s=$6Q2v!s=-z!s=&7Q2x!s=-2!urC5!ur16!urJ37!urK37!ur+37!~Jd5Q34O4S38!~J338!~J&i28!t%$12801!#@K$pB2128Q1dQ2GQ2TO2g04GQQ2Ff0Q2TO3O6Q1GQ2GO1g04Ho!s?$!v]%f!s<'JO!s<-e!s<'L0!s<-HQ2=Q2E!t+$MLQ2<f0Q2E!t+%NQ2=!sX$Nj!s?$!sX%IQ1A!#Z/'g04PKQ1@f0!s9'!s`$>Q1:f3!#I|$!#h}&39g04Qhf3f0!s;'3!x[,!#^8H39!#[Q+3:!#HM+3:!#Kj-3;O!#R#02VO!#N503;Q1e!s+$fQ!sT$2SO3S3<O2Q1tQ2RQ3<!xF13;Q2R!#FMpQ2W!y9-U!tG&2T!#6z1F!tGMS3=!#n5$!yw-=!#9C'!w-Kg032FS3>g04SES3?!#Lp$Q3>Q3?Q1:!s/%f3f2f1O3S3@O1S3A!#oS%8KS3BQ!s:%Cg03@cS3D!s6&EO3S3FO1Q1?Q3DQ3FO1S3G!#Mi%Q!s0'!#MI+Q3B!sK$Q1W!sD+X!s0+Y!s0+Z!s0'3GO3S3HO1S3I!y1-IO!#NX+!tG$!sH$JO1Q1R!t2$!s6$K!#N7%3L!y['M!y[2!#3r%L!s6&!yh3M!yh$M!yh$!sa$!#Nf03K!#Nf+3K!ta,lQ!tY%mQ!tQ'!tN'N!#Ng+3NO1Q!th,OO!#Ng&!s1$3LO2Q3LO4O3S3P!{%%3OQ3P!{%2MQ3O!{%r!}[5!y=&!yI%A!xZ$E!xR+E!xR5C!xM$E!xM+E!xM+E!xM+!s0%!yW%QO1S3R!xM-R!xM3!sH$S!xM,!s6$T!xM'U!vc'V!xM9U!xM:V!xM$V!xM$V!xM6T!xM-T!xM0S!xM&T!xM1W!xM-WO1Q!th,X!xM,X!s?&Q3U!xM%Y!xM&XQ3Y!xM2VQ3X!#3/KZ!#3/3Z!#3/17Q18Q3@!#{?$!x~:7!~9&[!st4[!st&pB0120i291r!s1$9!s+$!#@s$2f2f1f0O3i2:3w_si2;3w_ci2<3w_rn0112400013112:12;12<i2=1w!sc$=o").
Qed.
Lemma lv_need_len : forall flush w l, lv_need flush (wl w l) = lv_need flush w.
Proof.
  intros flush w l. unfold lv_need. cbv zeta. rewrite lv_pre_len. cbn [fst]. rewrite is_wsize_len, is_mode_len. reflexivity.
Qed.
Lemma lv_so_len : forall flush w l a, lv_so flush (wl w l) a = option_map (fun s => iset_length s l) (lv_so flush w a).
Proof.
  intros flush w l a. unfold lv_so. rewrite lv_need_len, lv_pre_len. cbn [fst snd]. rewrite is_window_blk_len.
  destruct (lv_need flush w); [| reflexivity].
  destruct (is_window_blk (fst (lv_pre w))); [rewrite uw_core_len; reflexivity|].
  destruct a as [[b g]|]; [rewrite uw_fresh_len, uw_core_len; reflexivity| reflexivity].
Qed.
Lemma lv_fin_len_some : forall flush w l s',
  lv_fin flush (wl w l) (Some (iset_length s' l)) = (iset_length s' l, snd (lv_fin flush w (Some s'))).
Proof. ltac2:(KReplay.run1z (kr_t_InflateHmBridge ()) [] "##,Hp%1p'2g003gS10g02fdQ10g002FS11g00;:g02h:S12Q11g02oRS13O2S14g03DmS15Q11Q13g008dS16g02o!s9+30kS17f2O1O3f1O2g037nS18!sF%Q!sA'S19O4Q14g005[S1:Q!t;&3;=S1;O2S1<Q!t6&;Q16f1f2O2S1=g03M`S1>Q!sx'f0O3g03Q2S1?f4g03[PS1@f3f2O!s$%4!sn-=!s]';!s;+f1Q!st-Q17f3O1O3Q1?f4f3!sh%O3O4O3i201ppB0120g00:AQ!tq20f1O2S1A!t260!t2$9Q1?!tg+!s{%2Q17Q1@f2!sb%BO1g04T[!s6%O6Q1:Q1<g03<OS1Cf3Q1Bg00]HS1D!t$$AO2O3!tS-!tJ/Cf3f2Q!sO$f0O2O3!u<%ei212s'!u>$1i221l!s1$2i231w!s1$3i245flush!s5$4o").
Qed.
Lemma lv_so_mode : forall flush w a s', lv_so flush w a = Some s' -> is_mode s' = is_mode (w_s w).
Proof.
  intros flush w a s' E. destruct (lv_pre_fields w) as (_ & Em & _). unfold lv_so in E.
  destruct (lv_need flush w); [| injection E as <-; exact Em].
  destruct (is_window_blk (fst (lv_pre w))).
  - injection E as <-. edestruct uw_core_fields as (_ & _ & _ & _ & _ & _ & F7 & _). rewrite F7. exact Em.
  - destruct a as [[b g]|]; [| discriminate E]. injection E as <-.
    edestruct uw_core_fields as (_ & _ & _ & _ & _ & _ & F7 & _). rewrite F7. exact Em.
Qed.

Lemma uw_core_head : forall s src e cp, is_head (uw_core s src e cp) = is_head s.
Proof.
  intros s src e cp. unfold uw_core. cbv zeta.
  repeat (match goal with |- context [if ?b then _ else _] =>
            lazymatch b with context [if _ then _ else _] => fail | _ => destruct b end end; cbv beta iota).
  all: reflexivity.
Qed.
Lemma lv_pre_head : forall w, is_head (fst (lv_pre w)) = is_head (w_s (RESTORE w)).
Proof.
  intros w. unfold lv_pre. cbv zeta.
  match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end;
    cbv beta iota delta [fst snd]; reflexivity.
Qed.
Lemma lv_so_head : forall flush w a s', lv_so flush w a = Some s' -> is_head s' = is_head (w_s w).
Proof.
  intros flush w a s' E. pose proof (lv_pre_head w) as Eh. unfold lv_so in E.
  destruct (lv_need flush w); [| injection E as <-; exact Eh].
  destruct (is_window_blk (fst (lv_pre w))).
  - injection E as <-. rewrite uw_core_head. exact Eh.
  - destruct a as [[b g]|]; [| discriminate E]. injection E as <-.
    rewrite uw_core_head. destruct (fst (lv_pre w)); exact Eh.
Qed.

(* ======================================================================== *)
(** ** The bridge *)
(* ======================================================================== *)

(** the ruled relation (                   ): equal up to is_length, length equal where live_length holds, return equal;
    and the header-side length is the plain one or a u32 *)
Definition brel (h p : inflate_state * ZRet) : Prop :=
  iset_length (fst h) 0 = iset_length (fst p) 0
  /\ (InflateIeq.live_length (fst p) = true -> is_length (fst h) = is_length (fst p))
  /\ (is_length (fst h) = is_length (fst p) \/ 0 <= is_length (fst h) < 2 ^ 32)
  /\ snd h = snd p.
Lemma brel_refl : forall x, brel x x.
Proof. intros x. split; [reflexivity| split; [intros _; reflexivity| split; [left; reflexivity| reflexivity]]]. Qed.
Lemma brel_len : forall s z l, (l = is_length s \/ (InflateIeq.live_length s = false /\ 0 <= l < 2 ^ 32)) ->
  brel (iset_length s l, z) (s, z).
Proof.
  intros s z l H. unfold brel. cbn [fst snd]. split; [reflexivity|].
  destruct H as [-> | [D L]].
  - split; [intros _; reflexivity| split; [left; reflexivity| reflexivity]].
  - split; [intros X; rewrite D in X; discriminate X| split; [right; exact L| reflexivity]].
Qed.

(** F1 (SEQ_HLEN,                    , form                       ): the head-0 length tie of a hooked result against
    the plain one at NAME / COMMENT, where the hooked scan stores nothing. Not part of brel: J6U relates head-erased
    states with brel, and there head 0 does not mean no header *)
Definition htie (h p : inflate_state * ZRet) : Prop :=
  is_head (fst p) = 0 -> InflateIeq.hlen_live (is_mode (fst p)) = true -> is_length (fst h) = is_length (fst p).
Lemma htie_refl : forall x, htie x x. Proof. intros x _ _. reflexivity. Qed.
Lemma htie_len : forall s z l, (l = is_length s \/ (is_head s = 0 -> InflateIeq.hlen_live (is_mode s) = false)) ->
  htie (iset_length s l, z) (s, z).
Proof. intros s z l [-> | H] H0 HH; cbn [fst] in *; [reflexivity| rewrite (H H0) in HH; discriminate HH]. Qed.

(** the denied window grant (the ruled second disjunct): inflate_hm's post is inf_leave_h's None branch over its exit
    wh, inflate_p's is inf_leave_p's over its exit wp *)
Definition lv_denied (flush : Z) (wh wp : iw) (a : option (blk * (Z -> Z))) (x : inflate_state * ZRet) : Prop :=
  lv_so flush wh a = None
  /\ x = (iset_mode (fst (lv_pre wh)) MEM, zret_of_icall (snd (lv_pre wh)) Z_MEM_ERROR)
  /\ fst (inf_leave_p a flush wp) = (iset_mode (w_s (RESTORE wp)) MEM, zret_of_icall (w_c (RESTORE wp)) Z_MEM_ERROR).

Lemma leave_bridge_t : forall {St} (hooks : zhooks St) flush wh wp st x st',
  srel wh wp -> RG wp -> inf_leave_h hooks flush wh st = MRet (x, st') ->
  exists a, (brel x (fst (inf_leave_p a flush wp)) /\ htie x (fst (inf_leave_p a flush wp))) \/ lv_denied flush wh wp a x.
Proof.
  intros St hooks flush wh wp st x st' S G H. destruct (inf_leave_h_ret hooks flush wh st x st' H) as [a ->]. exists a.
  unfold lv_denied. destruct S as [-> | (l & -> & D & L)].
  - destruct (lv_so flush wp a) as [s'|] eqn:SO.
    + left. rewrite <- (leave_same flush wp a G) by (rewrite SO; discriminate). rewrite SO.
      split; [apply brel_refl| apply htie_refl].
    + right. split; [reflexivity| split; [reflexivity| apply leave_none; assumption]].
  - rewrite (lv_so_len flush wp l a). destruct (lv_so flush wp a) as [s'|] eqn:SO; cbn [option_map].
    + left. rewrite lv_fin_len_some. rewrite <- (leave_same flush wp a G) by (rewrite SO; discriminate). rewrite SO.
      change (lv_fin flush wp (Some s')) with (s', snd (lv_fin flush wp (Some s'))).
      split; [apply brel_len; right; split; [apply dead_live; rewrite (lv_so_mode _ _ _ _ SO); exact (proj1 D)| exact L]|].
      apply htie_len. right. rewrite (lv_so_mode _ _ _ _ SO), (lv_so_head _ _ _ _ SO). exact (proj2 D).
    + right. split; [reflexivity| split; [reflexivity| apply leave_none; assumption]].
Qed.
Lemma leave_bridge : forall {St} (hooks : zhooks St) flush wh wp st x st',
  srel wh wp -> RG wp -> inf_leave_h hooks flush wh st = MRet (x, st') ->
  exists a, brel x (fst (inf_leave_p a flush wp)) \/ lv_denied flush wh wp a x.
Proof.
  intros St hooks flush wh wp st x st' S G H.
  destruct (leave_bridge_t hooks flush wh wp st x st' S G H) as [a [[B _]| Dn]]; exists a; [left; exact B| right; exact Dn].
Qed.

(** the call entry, as inflate_p and inflate_hm build it *)
Definition went (s : inflate_state) (zc : ZCall) : iw :=
  let c := icall_of_zcall zc in
  let s := if is_mode s =? TYPE then iset_mode s TYPEDO else s in
  let w := mkW s c (mkIR 0 0 0 0 0 0 0 0 Z_OK) in
  let w := LOAD w in
  wset_r w (irset_ret (irset_out (irset_in (w_r w) (ir_have (w_r w))) (ir_left (w_r w))) Z_OK).

Lemma inflate_p_went : forall iv ans s zc flush, inflateStateCheck s = false ->
  inflate_p iv ans s zc flush =
    let '(stop, w) := inf_loop iv flush (went s zc) in
    match stop with SRet rc => ((w_s w, zret_of_icall (w_c w) rc), None) | SLeave => inf_leave_p ans flush w end.
Proof. intros iv ans s zc flush Hc. unfold inflate_p. rewrite Hc. reflexivity. Qed.
Lemma inflate_hm_went : forall iv {St} (hooks : zhooks St) s zc flush hd, inflateStateCheck s = false ->
  inflate_hm iv hooks s zc flush hd =
    let '(stop, x) := inf_loop_h iv flush (went s zc, hd) in
    let '(w, hd) := x in
    match stop with
    | SRet rc => sret ((w_s w, zret_of_icall (w_c w) rc), hd)
    | SLeave => sbind (inf_leave_h hooks flush w) (fun r => sret (r, hd))
    end.
Proof. intros iv St hooks s zc flush hd Hc. unfold inflate_hm. rewrite Hc. reflexivity. Qed.

(** THE BRIDGE, given the plain exit's u32 out / left (RG): inflate_hm under any hooks, when it returns, against
    inflate_p with the hooks' window answer *)
Theorem inflate_hm_bridge_rg_t : forall iv {St} (hooks : zhooks St) s zc flush hd st x st',
  RG (snd (inf_loop iv flush (went s zc))) ->
  inflate_hm iv hooks s zc flush hd st = MRet (x, st') ->
  exists ans, (brel (fst x) (fst (inflate_p iv ans s zc flush)) /\ htie (fst x) (fst (inflate_p iv ans s zc flush)))
              \/ (exists wh wp, inf_loop iv flush (went s zc) = (SLeave, wp) /\ srel wh wp /\ lv_denied flush wh wp ans (fst x)).
Proof.
  intros iv St hooks s zc flush hd st x st' G H.
  destruct (inflateStateCheck s) eqn:Hc.
  - exists None. left. unfold inflate_hm in H. rewrite Hc in H. unfold sret in H. injection H as <- _.
    unfold inflate_p. rewrite Hc. split; [apply brel_refl| apply htie_refl].
  - rewrite (inflate_hm_went iv hooks s zc flush hd Hc) in H.
    pose proof (hsim_loop iv flush (went s zc) (went s zc) hd (srel_refl _)) as LR.
    revert G H LR. setoid_rewrite (inflate_p_went iv _ s zc flush Hc).
    destruct (inf_loop_h iv flush (went s zc, hd)) as [stop1 [wh hd1]].
    destruct (inf_loop iv flush (went s zc)) as [stop2 wp].
    intros G H [Est S]. cbn [fst snd] in Est, S, G. subst stop2. cbv beta iota in H |- *.
    destruct stop1 as [|rc].
    + unfold sbind in H. destruct (inf_leave_h hooks flush wh st) as [[r st1]| | |] eqn:EH; cbn [mbind] in H;
        try discriminate H.
      unfold sret in H. cbn [fst snd] in H. injection H as <- _. cbn [fst].
      destruct (leave_bridge_t hooks flush wh wp st r st1 S G EH) as [a [B | Dn]].
      * exists a. left. exact B.
      * exists a. right. exists wh, wp. split; [reflexivity| split; [exact S| exact Dn]].
    + unfold sret in H. injection H as <- _. exists None. left. cbn [fst].
      destruct S as [-> | (l & -> & D & L)]; [split; [apply brel_refl| apply htie_refl]|].
      split; [apply (brel_len (w_s wp) (zret_of_icall (w_c wp) rc) l); right; split; [apply dead_live; exact (proj1 D)| exact L]|].
      apply htie_len. right. exact (proj2 D).
Qed.
Theorem inflate_hm_bridge_rg : forall iv {St} (hooks : zhooks St) s zc flush hd st x st',
  RG (snd (inf_loop iv flush (went s zc))) ->
  inflate_hm iv hooks s zc flush hd st = MRet (x, st') ->
  exists ans, brel (fst x) (fst (inflate_p iv ans s zc flush))
              \/ (exists wh wp, inf_loop iv flush (went s zc) = (SLeave, wp) /\ srel wh wp /\ lv_denied flush wh wp ans (fst x)).
Proof.
  intros iv St hooks s zc flush hd st x st' G H.
  destruct (inflate_hm_bridge_rg_t iv hooks s zc flush hd st x st' G H) as [a [[B _]| Dn]]; exists a; [left; exact B| right; exact Dn].
Qed.

(** the plain exit's out / left are u32: E9z's loop invariant (InfcLoop.inf_loop_exit, as in InfcCall.postc) on the
    head-erased state, carried back by InflatePHead (the plain loop never reads the head) *)
Lemma went_W1M : forall s zc, went s zc = InflateInvApi.W1M s (icall_of_zcall zc).
Proof.
  intros s zc. unfold went, InflateInvApi.W1M, InflateInvApi.s_entryM, LOAD, wset_r. cbn.
  destruct (is_mode s =? TYPE); reflexivity.
Qed.

Lemma rg_exit : forall iv flush s zc,
  InflateInvC.UIc (iset_head s 0) -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateInvW.WCL s -> RG (snd (inf_loop iv flush (went s zc))).
Proof.
  intros iv flush s zc U ZC N4 WC.
  enough (G : RG (snd (inf_loop iv flush (went (iset_head s 0) zc)))).
  { change (went (iset_head s 0) zc)
      with (InflatePHead.wentry (InflatePHead.sent (iset_head s 0)) (icall_of_zcall zc)) in G.
    rewrite InflatePHead.inf_loop_entry_head in G. cbn [snd] in G. exact G. }
  pose proof (InflateInvCall.zcall_NI zc ZC) as HNI. pose proof (InflateInvCall.zcall_NO zc ZC) as HNO.
  assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
  pose proof (InfcCall.entryc (iset_head s 0) zc U ZC N4 WC) as PI.
  pose proof (InfcLoop.inf_loop_exit iv flush _ _ _ _ HNI4 HNO _ PI) as X.
  (* [14]                            InflatePad.inf_loop_pad_ex; only the registers are read *)
  match type of X with context [inf_loop iv flush (InflateInvC.wpad ?w0)] =>
    destruct (InflatePad.inf_loop_pad_ex iv flush w0) as (tq & EQ0 & _) end.
  rewrite EQ0 in X. cbv zeta in X. cbn [fst snd] in X.
  rewrite went_W1M.
  destruct (inf_loop iv flush (InflateInvApi.W1M (iset_head s 0) (icall_of_zcall zc))) as [stop [s' c' r']].
  cbn [fst snd] in X |- *. rewrite InflatePad.tin_set_eq, InflatePad.wpad_eq in X. cbn [w_s w_c w_r] in X.
  destruct X as (LR & _). apply InflateInv.LRNGq_iff in LR. destruct LR as (_ & _ & RI & _).
  unfold InflateInv.RINV in RI. destruct RI as (_ & _ & _ & _ & Rlf & _ & _ & Rout & _).
  change (ir_left (InflatePad.padr r')) with (ir_left r') in Rlf, Rout.
  change (ir_out (InflatePad.padr r')) with (ir_out r') in Rout.
  unfold RG. cbn [w_r]. lia.
Qed.

(** THE BRIDGE (INFLATE_HM_BRIDGE, ruled by                     and       ), with postc's entry premises on the
    head-erased state: inflate_hm under any hooks, when it returns, against inflate_p with the hooks' window answer —
    the ruled triple (brel), or the denied window grant (inf_leave_h's None branch over its exit against inf_leave_p's
    over the plain exit, both Z_MEM_ERROR in mode MEM) *)
Theorem inflate_hm_bridge : forall iv {St} (hooks : zhooks St) s zc flush hd st x st',
  InflateInvC.UIc (iset_head s 0) -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateInvW.WCL s ->
  inflate_hm iv hooks s zc flush hd st = MRet (x, st') ->
  exists ans, brel (fst x) (fst (inflate_p iv ans s zc flush))
              \/ (exists wh wp, inf_loop iv flush (went s zc) = (SLeave, wp) /\ srel wh wp /\ lv_denied flush wh wp ans (fst x)).
Proof.
  intros iv St hooks s zc flush hd st x st' U ZC N4 WC H.
  exact (inflate_hm_bridge_rg iv hooks s zc flush hd st x st' (rg_exit iv flush s zc U ZC N4 WC) H).
Qed.
