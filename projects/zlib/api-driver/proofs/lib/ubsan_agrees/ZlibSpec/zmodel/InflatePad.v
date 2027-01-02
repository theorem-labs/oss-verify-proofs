(*                           (round B of the 1.4 top, the DICT total_in ripple,           s3): rt14 REPLACE; zlib 1.4's
   DICT arm writes total_in before it returns Z_NEED_DICT (InflateTin.tinR, InflatePad.inf_loop_pad_ex).  Edits marked [14]. *)
(*         (E9p model part,           ): PADc, the decoder commutes with the input padding of InflateInvC.wpad (4 zero
   bytes in front of the input, next_in and next shifted by 4). A relational simulation over the AM monad: the padded run
   [m1 (wpad w)] against the plain run [m2 w], values related by RA (equal, or the padded registers / work record). *)
From Stdlib Require Import ZArith List Bool Lia.
From Stdlib Require Import FSets.FMapPositive.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms InflateInvC.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_InflatePad () := KReplay.lz_vm "#&NDI47Corelib4Init9Datatypes3nat00C!sE;7nat_indI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel;InflateFast3ffx00!s|g<!s|&State=i!s3%_state00!um,7Numbers7BinNums1Z!tMi!uK2s!tB/!vj$5Logic2eq!t>u5fstep00C!s~r6dodist!s}g:!s}&Pad5fpadx!s{wf!s{tspadK!x6;1K!x6y1K!}[@1!u\r6let_!xTi!}:09code_bits!zVs5fdrop!u#t7!u#$op!#5z;4bool!#5{=4negbC56Stdlib6ZArith6BinInt1Z3eq!sC=4lan!z$-!#4T52!sD=8positive!sKI3!t6@1!wts9fset_!#3Oj!wx08!wx$val!umG1!w`=ltb!#6:sf!{azpull!s|g6ZIface6wrap32!v:=add!v:v!x}k!s}2hol!t|t5zmask!v?=su!ySt5f_ou!v>t5x_beg!#4l<and!u@t7x_whave!xZtx_sane!#<py2!u}tfset_!#:Ru3BAD!#>m;6option!#7yh!#36%QMSG_invalid!}|$ance_too_far_back!yYwnext!#:6xfrom!y\s7fromptr!#<:t7x_wsiz!|]t4f!z[j!#4t1len!s|s8!w}$!t#v7copy_op!x||!#3\s;!u$$while3!|+t!t&$tail!x/t!t$$do3!#5cs!#I7$a!#E>t;is_distcode!#6JmI!#6J7!t3k!#OI,7letf_stC!#R%68eq_ind_r!tCr9fdrop_pad!t#r5if_!#W<s=!#Kl'!u$zp!#WDr:!#K$$!t}v!yE%!u#t9fpull!t~v:!#Io$!t$y!y%z9f_ou!t#xx_beg!t#v;!#IA%!w,w!#ID$!u'w!#HG%!v-znex!x2w8f!u%y=!#Fq'!v-zsize!|;ylen!t#v<!#D{&!v-w!#D~%!t%v?!#D#,!y=w!#D&'!w9w!#D,&_!#jz4!#i`12!#rvs5icall!#swu5ireg!#rS4!#YT,prod!sF>!#TZ&!tiu2iw!#ryh!#4O/ast_fin!s~r4padc!szv!#FZr5fh!|$j!#M0&InvC4w!{y?!yX%!#VQg!#q^0iset_m!#K<i!t%6!#i~j!t%6!#fnv!#[^$!t$}!#m,v!#b>$i!#Xbs4f_in!#iq;6shiftr!sFBl!xjvc!zq$sg!t%t?!t%%avail!#kJj!t/0>!t//!wwi!t-7next!u6x=!t--!u5v<!t,%outbuf!{4vo!#x7tx_las!#qcvendK!v~s2iw!#l}o3ar!#[~s!|&%!#Mlwin!#Nlyb!#Nl{!#X$y=!#:&'!t'v:!{z%!#Opv!{}$!#Miv!#<0%_pad_sub!#{m;3snd!sC=fstC;!tgp7ArmsPad<sim_arm_NAME!usr4sim2!#L%<unit!$>\pArms8!uCz8sim_bind!#:;s2g!#FFt5a!tyyAM!szt8is_fla!u{v2gr!szt7ir_!$,Pj!#K@2_length!{xs7hcrc_on!s~s9crc_inp!#D=u4aretK!#3@@!#Qit2u!yFu:ir!#FW&!t&{!zMx7ir!u'y2u!~Gu;is!#eF$gth!yL=bool!$Ea-!sF81!|4s8s!#XUz4!#;+j!s|06ale!ygj!#<+,6sim_!#81h!#C=-!s|$r_i!#hyt!#51&_sim!t'r7sim_ret!w%wur!{F=list01I4!#YM%9micromega:ZM!s1';!#Yb$!t\$!#hE>!sr$0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula04!sh6=Ring!ua+7!sQ'0C!su;5eKind!t<<4kind01K!t8L!sQ77EnvRing5PExpr!vT8!sI22!sIE!tbE3Op201!up<8B!u&&C!yE@CZ!sT$Checker_sound!sXA=!sX0C!xU<4fi!#M#3!$2w+trans!#Wls!#p|%1C5!tE'!$T]&6IntDef!$Q-%!sE>!#OI4!u'%7f_equa!#c;t6ir_!#B`v7ir_lef!t#y!#i|j!t#4!#m&w5ir!#brv6ir!#dyw6ir!#9T{!#=Wr<sim_!#AWn!#>[2!#@Zk!#Lg/arm_EXTRA!#Z3y>!#Z3&LENGTH!u6s:!t%q!}<2s_wrap!u&s8NEEDBITS!u$t9!#M\$!}Aw2uc!szt!#sQ%tota!#sQk!$eK-64!u%t<ic!t~q!t+0:i!v-+!t&t8is!t$%!#?Rs4ares!#pBo9arr_slic!#]2vc!#v:m!t%03w_c!s{wr!#4/r?set_adler_che!$b-pArmsBUPDATE_CHECK_bytes!{5x!u3x4HOLD!t}t7ZSWAP32!t|s6go_b!#rIh!}2&H!$Y%$correct_data!w/y8INIT!#;Mw6!#>Ol!#Cg2!#=Qn!#Ei3c!#Omucall!%-Os8sim_peek!x%t!#;H$!z-l!t&0;!$2w%dler!v/w!#3?j!s~-:sim_!~Am!{43!}8o!#Jt3CHECK!#4Gm8arr_bli!#BUt8i!#r[z!#H_%!t%w!#p@%!#X#w4TYPE!x%n4p!$4si!y{'InvC!x~$pad4!|$r=!y~'!t'l!w~2c!$=r{;ic!$A-|;!u/'!#Lhv<!u0+!t+w;!#Nt'!v6v8ic!#9Jl!v34data_typ!#Lxt6ic!$IWj!$3{3COPY!u#t7is!$D7s!u$$BYTE!#E_w5!#;Jk!#Kh/!#\&yset!v~yDROP!#I_xSTORED!u#s;fixedtabl!#Qou4LEN_!s|t>iv_flush_ex!#mOi!#=R%7Z_TREE!|'vTABL!#?LnF!%'s-block!#67k!#G_2!#38n!#Je2!s~v!u&$!}<o!#kI3TYPEDO!~?u!s~z8is_w!#v`w!#Qw$!t&y;icrc32_ini!#7Ks4CRC2!~BuFLAGS!$O3<or!%Yg<6modulo!#3#m5shl!#_ih!sw&J!#^j0head!#e&n!t4&:Z_DEFLAT!#;0h!s|&NMSG_unknown_compression_metho!$$bt5iv_16!u7nG!#8=-window_!%HHrArms3aux!v+t!#BL$dmax!#40y!$PUx=iadler!#42m!#8=0DICTI!#kDt:!#67%upd!$>RA!~|o5wrap8!zMs7s!$qOl!#>a,;!$-='sg!$+9y7sim_aux!t,zC!u8'!#u0}8arm_HEA!#K9s7DECODE1!~lw_lenc!$N4v!t&&!$|]rA!$P9&len!#4qt7is!$]L{!$W$m!#3J%M!#LB/i!$U0&_repeat!%b6C!#4}n7arr_ge!$A=vs!xY}n!%\vi!#J]3n!%p/rArms;lens!xK&!$oL~!#3t$_!#5vs5BITSv!|iz!y:k!{6/se!$9+s!#Fco5loopZ!wms=code!z%$body!$C@~!$C@%EXT!u:s:!t%-!u7y;sim_fastm!#L}u7amodify!t#t4LO!#@,pFast<!&<\&fa!&+Su7RESTOR!$f?t7iv!u$%!&,-<eb!#9mwm!#BNi!#AJ3back!&2<?3!tEs!#Eq%!$9qs8add!%z,k!wG03LIT!#7&mO!#Bb-literal!#Bf&!#G~zet_extra!t&t6!#74l!#=95!x=k!#=9&s!&4j%!}Yw!&%@r!|:$!#:3%".
Local Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(** *** the padding on each part of the work record                 *)
(* ------------------------------------------------------------------ *)
Definition padc (c : icall) : icall := icset_next_in (icset_input c (arr_pad4 (ic_input c))) (ic_next_in c + 4).
Definition padr (r : iregs) : iregs := irset_in (irset_next r (ir_next r + 4)) (ir_in r + 4).
Lemma wpad_eq : forall w, wpad w = mkW (w_s w) (padc (w_c w)) (padr (w_r w)).
Proof. reflexivity. Qed.

(** the padded input reads the plain one 4 places earlier (0 below) *)
Lemma arr_get_pad4 : forall a i, arr_get (arr_pad4 a) i = arr_get a (i - 4).
Proof.
  intros a i. unfold arr_pad4, arr_init, arr_get at 1. destruct (_ && _); [rewrite PositiveMap.gempty|]; reflexivity.
Qed.
Lemma arr_get_pad4' : forall a i, arr_get (arr_pad4 a) (i + 4) = arr_get a i.
Proof. intros a i. rewrite arr_get_pad4. f_equal. lia. Qed.
Lemma arr_slice_nat_pad4 : forall a ofs n, arr_slice_nat (arr_pad4 a) (ofs + 4) n = arr_slice_nat a ofs n.
Proof.
  intros a ofs n. revert ofs. induction n as [|n IH]; intros ofs; cbn [arr_slice_nat]; [reflexivity|].
  rewrite arr_get_pad4'. f_equal. replace (ofs + 4 + 1) with (ofs + 1 + 4) by lia. apply IH.
Qed.
Lemma arr_slice_pad4 : forall a ofs n, arr_slice (arr_pad4 a) (ofs + 4) n = arr_slice a ofs n.
Proof. intros a ofs n. unfold arr_slice. apply arr_slice_nat_pad4. Qed.

(* ------------------------------------------------------------------ *)
(** *** the relational simulation                                    *)
(* ------------------------------------------------------------------ *)
(* [14]                           (route P,           s3): zlib 1.4's DICT arm adds in - avail_in to total_in before
   returning Z_NEED_DICT (inflate.c l.709-712). padr shifts ir_in by 4, so on that one return the padded record's
   total_in differs from the plain one's; every other outcome stays exact. [tin_set] puts a given total_in in. *)
Definition tin_set (w : iw) (t : Z) : iw := wset_c w (icset_total_in (w_c w) t).

Definition ares_R {A} (RA : A -> A -> Prop) (a1 a2 : ares A) : Prop :=
  match a1, a2 with
  | ARun x1 w1, ARun x2 w2 => RA x1 x2 /\ w1 = wpad w2
  | ALeave w1, ALeave w2 => w1 = wpad w2
  | ARet rc1 w1, ARet rc2 w2 =>
      rc1 = rc2 /\ (w1 = wpad w2 \/ (rc2 = Z_NEED_DICT /\ w1 = wpad (tin_set w2 (ic_total_in (w_c w1)))))
  | _, _ => False
  end.
Definition sim2 {A} (RA : A -> A -> Prop) (m1 m2 : AM A) : Prop := forall w, ares_R RA (m1 (wpad w)) (m2 w).

Lemma sim_bind : forall {A B} (RA : A -> A -> Prop) (RB : B -> B -> Prop) (m1 m2 : AM A) (f1 f2 : A -> AM B),
  sim2 RA m1 m2 -> (forall a1 a2, RA a1 a2 -> sim2 RB (f1 a1) (f2 a2)) -> sim2 RB (abind m1 f1) (abind m2 f2).
Proof.
  intros A B RA RB m1 m2 f1 f2 H Hf w. unfold abind. specialize (H w).
  destruct (m1 (wpad w)) as [x1 w1|w1|rc1 w1]; destruct (m2 w) as [x2 w2|w2|rc2 w2]; cbn in H; try contradiction.
  - destruct H as [Hx ->]. exact (Hf _ _ Hx w2).
  - subst w1. exact eq_refl.
  - destruct H as [-> H]. split; [reflexivity | exact H].   (* [14] *)
Qed.
Lemma sim_ret : forall {A} (RA : A -> A -> Prop) a1 a2, RA a1 a2 -> sim2 RA (aret a1) (aret a2).
Proof. intros A RA a1 a2 H w. split; [exact H| reflexivity]. Qed.
Lemma sim_leave : forall {A} (RA : A -> A -> Prop), sim2 RA aleave aleave.
Proof. intros A RA w. reflexivity. Qed.
Lemma sim_return : forall {A} (RA : A -> A -> Prop) rc, sim2 RA (areturn rc) (areturn rc).
Proof. intros A RA rc w. split; [reflexivity | left; reflexivity]. Qed.   (* [14] *)
Lemma sim_gs : forall {A} (f : inflate_state -> A), sim2 eq (gs f) (gs f).
Proof. intros A f w. split; reflexivity. Qed.
Lemma sim_gr_id : sim2 (fun r1 r2 => r1 = padr r2) (gr (fun r => r)) (gr (fun r => r)).
Proof. intros w. split; reflexivity. Qed.
Lemma sim_gr : forall {A} (f : iregs -> A), (forall r, f (padr r) = f r) -> sim2 eq (gr f) (gr f).
Proof. intros A f H w. split; [exact (H (w_r w))| reflexivity]. Qed.
Lemma sim_gc : forall {A} (f : icall -> A), (forall c, f (padc c) = f c) -> sim2 eq (gc f) (gc f).
Proof. intros A f H w. split; [exact (H (w_c w))| reflexivity]. Qed.
Lemma sim_aget : sim2 (fun w1 w2 => w1 = wpad w2) aget aget.
Proof. intros w. split; reflexivity. Qed.
(** a read that does not see the input view *)
Lemma sim_peek : forall {A} (f : iw -> A), (forall w, f (wpad w) = f w) -> sim2 eq (fun w => ARun (f w) w) (fun w => ARun (f w) w).
Proof. intros A f H w. split; [exact (H w)| reflexivity]. Qed.
Lemma sim_us : forall f, sim2 eq (us f) (us f).
Proof. intros f w. split; reflexivity. Qed.
Lemma sim_ur : forall f1 f2, (forall r, f1 (padr r) = padr (f2 r)) -> sim2 eq (ur f1) (ur f2).
Proof. intros f1 f2 H w. split; [reflexivity|]. unfold ur. rewrite !wpad_eq. unfold wset_r. cbn [w_s w_c w_r]. rewrite H. reflexivity. Qed.
Lemma sim_uc : forall f1 f2, (forall c, f1 (padc c) = padc (f2 c)) -> sim2 eq (uc f1) (uc f2).
Proof. intros f1 f2 H w. split; [reflexivity|]. unfold uc. rewrite !wpad_eq. unfold wset_c. cbn [w_s w_c w_r]. rewrite H. reflexivity. Qed.
Lemma sim_weaken : forall {A} (RA RA' : A -> A -> Prop) m1 m2, sim2 RA m1 m2 -> (forall a1 a2, RA a1 a2 -> RA' a1 a2) -> sim2 RA' m1 m2.
Proof.
  intros A RA RA' m1 m2 H HR w. specialize (H w).
  destruct (m1 (wpad w)); destruct (m2 w); cbn in H |- *; try contradiction; try exact H.
  destruct H as [Hx Hw]. exact (conj (HR _ _ Hx) Hw).
Qed.

(* ------------------------------------------------------------------ *)
(** *** the bit primitives                                           *)
(* ------------------------------------------------------------------ *)
Lemma sim_PULLBYTE : sim2 eq PULLBYTE PULLBYTE.
Proof.
  intros [s c [nx hv pt lf hd bt i o rt]]. rewrite wpad_eq. unfold PULLBYTE, padr. cbn [w_s w_c w_r ir_have ir_next ir_in irset_next irset_in].
  destruct (hv =? 0); cbn [ares_R]; [reflexivity|]. split; [reflexivity|].
  rewrite wpad_eq. unfold wset_r, padr, padc. cbn [w_s w_c w_r ir_next ir_in irset_next irset_in ic_input icset_next_in icset_input].
  rewrite arr_get_pad4'. unfold irset_next, irset_in. cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
  do 2 f_equal. lia.
Qed.
Lemma sim_NEEDBITS_k : forall k n, sim2 eq (NEEDBITS_k k n) (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply sim_ret; reflexivity|].
  eapply sim_bind; [apply sim_gr; intros r; reflexivity|]. intros b1 b2 <-.
  destruct (b1 <? n); [eapply sim_bind; [exact sim_PULLBYTE| intros _ _ _; apply IH]| apply sim_ret; reflexivity].
Qed.
Lemma sim_NEEDBITS : forall n, sim2 eq (NEEDBITS n) (NEEDBITS n).
Proof. intros n. apply sim_NEEDBITS_k. Qed.
Lemma sim_BITS : forall n, sim2 eq (BITS n) (BITS n).
Proof. intros n. apply sim_gr. intros r. reflexivity. Qed.
Lemma sim_HOLD : sim2 eq HOLD HOLD.
Proof. apply sim_gr. intros r. reflexivity. Qed.
Lemma sim_DROPBITS : forall n, sim2 eq (DROPBITS n) (DROPBITS n).
Proof. intros n. apply sim_ur. intros [? ? ? ? ? ? ? ? ?]. reflexivity. Qed.
Lemma sim_INITBITS : sim2 eq INITBITS INITBITS.
Proof. apply sim_ur. intros [? ? ? ? ? ? ? ? ?]. reflexivity. Qed.
Lemma sim_BYTEBITS : sim2 eq BYTEBITS BYTEBITS.
Proof. apply sim_ur. intros [? ? ? ? ? ? ? ? ?]. reflexivity. Qed.
Lemma sim_set_mode : forall m, sim2 eq (set_mode m) (set_mode m).
Proof. intros m. apply sim_us. Qed.
Lemma sim_set_msg : forall m, sim2 eq (set_msg m) (set_msg m).
Proof. intros m. apply sim_uc. intros [? ? ? ? ? ? ? ? ? ? ?]. reflexivity. Qed.
Lemma sim_go_bad : forall m, sim2 eq (go_bad m) (go_bad m).
Proof. intros m. eapply sim_bind; [apply sim_set_msg| intros _ _ _; apply sim_set_mode]. Qed.

(* ------------------------------------------------------------------ *)
(** *** loops over the input, and the arms' input reads              *)
(* ------------------------------------------------------------------ *)
Lemma iterK_nat_ext : forall {A B} n (f g : A -> A + B) a, (forall x, f x = g x) -> iterK_nat n f a = iterK_nat n g a.
Proof. intros A B n f g. induction n as [|n IH]; intros a H; cbn [iterK_nat]; [reflexivity|]. rewrite H. destruct (g a); [apply IH; exact H| reflexivity]. Qed.
Lemma loopZ_ext : forall {A} n (f g : A -> bool * A) a, (forall x, f x = g x) -> loopZ n f a = loopZ n g a.
Proof.
  intros A n f g a H. unfold loopZ. rewrite !iterZ_nat. erewrite iterK_nat_ext; [reflexivity|].
  intros x. cbv beta. rewrite H. reflexivity.
Qed.
Lemma arr_blit_nat_pad4 : forall (dst : arr) dofs (src : arr) sofs n,
  arr_blit_nat dst dofs (arr_pad4 src) (sofs + 4) n = arr_blit_nat dst dofs src sofs n.
Proof.
  intros dst dofs src sofs n. revert dst dofs sofs. induction n as [|n IH]; intros dst dofs sofs; cbn [arr_blit_nat]; [reflexivity|].
  rewrite arr_get_pad4'. replace (sofs + 4 + 1) with (sofs + 1 + 4) by lia. apply IH.
Qed.
Lemma arr_blit_pad4 : forall (dst : arr) dofs (src : arr) sofs n, arr_blit dst dofs (arr_pad4 src) (sofs + 4) n = arr_blit dst dofs src sofs n.
Proof. intros. unfold arr_blit. apply arr_blit_nat_pad4. Qed.

Lemma crc_input_sim : forall copy, sim2 eq (crc_input copy) (crc_input copy).
Proof.
  intros copy [s c r]. rewrite wpad_eq. unfold crc_input, padr, padc. cbn [w_s w_c w_r ir_next ir_in irset_next irset_in ic_input icset_next_in icset_input ares_R].
  rewrite arr_slice_pad4. split; [reflexivity|]. rewrite wpad_eq. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(** *** inflate_fast under the padding: the input and its positions shift by 4 *)
(* ------------------------------------------------------------------ *)
Definition fpadx (x : ffx) : ffx :=
  mkFX (arr_pad4 (x_input x)) (x_last x + 4) (x_beg x) (x_end x) (x_wsize x) (x_whave x) (x_wnext x) (x_window x)
       (x_lmask x) (x_dmask x) (x_sane x).
Definition fpadf (f : ffs) : ffs := fset_in f (f_in f + 4).
Definition fspad (st : fstep) : fstep :=
  match st with FCont f => FCont (fpadf f) | FBreak f m g => FBreak (fpadf f) m g end.

(** generic iteration under a map of the state and of the result *)
Lemma iterK_nat_comm : forall {A B} (g : A -> A) (h : B -> B) (s1 s2 : A -> A + B) n a,
  (forall a, s1 (g a) = match s2 a with inl a' => inl (g a') | inr b => inr (h b) end) ->
  iterK_nat n s1 (g a) = match iterK_nat n s2 a with inl a' => inl (g a') | inr b => inr (h b) end.
Proof.
  intros A B g h s1 s2 n. induction n as [|n IH]; intros a H; cbn [iterK_nat]; [reflexivity|].
  rewrite H. destruct (s2 a) as [a'|b]; [apply IH; exact H| reflexivity].
Qed.
Lemma iterZ_comm : forall {A B} (g : A -> A) (h : B -> B) (s1 s2 : A -> A + B) (d1 d2 : A -> B) n a,
  (forall a, s1 (g a) = match s2 a with inl a' => inl (g a') | inr b => inr (h b) end) -> (forall a, d1 (g a) = h (d2 a)) ->
  iterZ n s1 d1 (g a) = h (iterZ n s2 d2 a).
Proof.
  intros A B g h s1 s2 d1 d2 n a H D. rewrite !iterZ_nat. rewrite (iterK_nat_comm g h s1 s2 _ a H).
  destruct (iterK_nat _ s2 a); [apply D| reflexivity].
Qed.
Lemma loopZ_comm : forall {A} (g : A -> A) (s1 s2 : A -> bool * A) n a,
  (forall a, s1 (g a) = (fst (s2 a), g (snd (s2 a)))) -> loopZ n s1 (g a) = g (loopZ n s2 a).
Proof.
  intros A g s1 s2 n a H. unfold loopZ. apply (iterZ_comm g g); [| reflexivity].
  intros a0. cbv beta. rewrite H. destruct (s2 a0) as [[|] a']; reflexivity.
Qed.

(** the record facts *)
Lemma f_in_pad : forall f, f_in (fpadf f) = f_in f + 4.   Proof. reflexivity. Qed.
Lemma f_out_pad : forall f, f_out (fpadf f) = f_out f.    Proof. reflexivity. Qed.
Lemma f_hold_pad : forall f, f_hold (fpadf f) = f_hold f.  Proof. reflexivity. Qed.
Lemma f_bits_pad : forall f, f_bits (fpadf f) = f_bits f.  Proof. reflexivity. Qed.
Lemma f_len_pad : forall f, f_len (fpadf f) = f_len f.    Proof. reflexivity. Qed.
Lemma f_dist_pad : forall f, f_dist (fpadf f) = f_dist f.  Proof. reflexivity. Qed.
Lemma f_op_pad : forall f, f_op (fpadf f) = f_op f.      Proof. reflexivity. Qed.
Lemma f_from_pad : forall f, f_from (fpadf f) = f_from f.  Proof. reflexivity. Qed.
Lemma f_ob_pad : forall f, f_ob (fpadf f) = f_ob f.      Proof. reflexivity. Qed.
Lemma fset_out_pad : forall f v, fset_out (fpadf f) v = fpadf (fset_out f v).     Proof. reflexivity. Qed.
Lemma fset_hold_pad : forall f v, fset_hold (fpadf f) v = fpadf (fset_hold f v).  Proof. reflexivity. Qed.
Lemma fset_bits_pad : forall f v, fset_bits (fpadf f) v = fpadf (fset_bits f v).  Proof. reflexivity. Qed.
Lemma fset_len_pad : forall f v, fset_len (fpadf f) v = fpadf (fset_len f v).     Proof. reflexivity. Qed.
Lemma fset_dist_pad : forall f v, fset_dist (fpadf f) v = fpadf (fset_dist f v).  Proof. reflexivity. Qed.
Lemma fset_op_pad : forall f v, fset_op (fpadf f) v = fpadf (fset_op f v).        Proof. reflexivity. Qed.
Lemma fset_from_pad : forall f v, fset_from (fpadf f) v = fpadf (fset_from f v).  Proof. reflexivity. Qed.
Lemma fset_ob_pad : forall f v, fset_ob (fpadf f) v = fpadf (fset_ob f v).        Proof. reflexivity. Qed.
Lemma fset_in_pad : forall f v, fset_in (fpadf f) (v + 4) = fpadf (fset_in f v).  Proof. reflexivity. Qed.
Lemma x_last_pad : forall x, x_last (fpadx x) = x_last x + 4.  Proof. reflexivity. Qed.
Lemma x_beg_pad : forall x, x_beg (fpadx x) = x_beg x.       Proof. reflexivity. Qed.
Lemma x_end_pad : forall x, x_end (fpadx x) = x_end x.       Proof. reflexivity. Qed.
Lemma x_wsize_pad : forall x, x_wsize (fpadx x) = x_wsize x.   Proof. reflexivity. Qed.
Lemma x_whave_pad : forall x, x_whave (fpadx x) = x_whave x.   Proof. reflexivity. Qed.
Lemma x_wnext_pad : forall x, x_wnext (fpadx x) = x_wnext x.   Proof. reflexivity. Qed.
Lemma x_lmask_pad : forall x, x_lmask (fpadx x) = x_lmask x.   Proof. reflexivity. Qed.
Lemma x_dmask_pad : forall x, x_dmask (fpadx x) = x_dmask x.   Proof. reflexivity. Qed.
Lemma x_sane_pad : forall x, x_sane (fpadx x) = x_sane x.     Proof. reflexivity. Qed.

(** the input read and the window / output copies *)
Lemma fpull_pad : forall x f, fpull (fpadx x) (fpadf f) = fpadf (fpull x f).
Proof.
  intros x [i o h b l d op fr ob]. unfold fpull, fpadf, fpadx, fset_in, fset_hold, fset_bits.
  cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob x_input].
  rewrite arr_get_pad4'. f_equal. lia.
Qed.
Lemma fpull2_if_pad : forall x f, fpull2_if (fpadx x) (fpadf f) = fpadf (fpull2_if x f).
Proof. intros x f. unfold fpull2_if. rewrite f_bits_pad. destruct (f_bits f <? 15); [rewrite !fpull_pad|]; reflexivity. Qed.
Lemma fdrop_pad : forall f op, fdrop (fpadf f) op = fpadf (fdrop f op).
Proof. reflexivity. Qed.
Lemma cp1_pad : forall x f, cp1 (fpadx x) (fpadf f) = fpadf (cp1 x f).
Proof. intros x [? ? ? ? ? ? ? fr ?]. destruct fr; reflexivity. Qed.
Lemma copy_op_pad : forall x f, copy_op (fpadx x) (fpadf f) = fpadf (copy_op x f).
Proof.
  intros x f. unfold copy_op. rewrite f_op_pad. apply (loopZ_comm fpadf). intros a. cbv beta zeta.
  rewrite cp1_pad, fset_op_pad, !f_op_pad. cbn [fst snd]. reflexivity.
Qed.
Lemma copy_while3_pad : forall x f, copy_while3 (fpadx x) (fpadf f) = fpadf (copy_while3 x f).
Proof.
  intros x f. unfold copy_while3. rewrite f_len_pad. apply (loopZ_comm fpadf). intros a. cbv beta zeta.
  rewrite f_len_pad. destruct (2 <? f_len a); [rewrite !cp1_pad, fset_len_pad, !f_len_pad|]; cbn [fst snd]; reflexivity.
Qed.
Lemma copy_do3_pad : forall x f, copy_do3 (fpadx x) (fpadf f) = fpadf (copy_do3 x f).
Proof.
  intros x f. unfold copy_do3. rewrite f_len_pad. apply (loopZ_comm fpadf). intros a. cbv beta zeta.
  rewrite !cp1_pad, fset_len_pad, !f_len_pad. cbn [fst snd]. reflexivity.
Qed.
Lemma copy_tail_pad : forall x f, copy_tail (fpadx x) (fpadf f) = fpadf (copy_tail x f).
Proof.
  intros x f. unfold copy_tail. cbv zeta. rewrite f_len_pad. destruct (negb (f_len f =? 0)); [| reflexivity].
  rewrite cp1_pad, f_len_pad. destruct (1 <? f_len (cp1 x f)); [rewrite cp1_pad|]; reflexivity.
Qed.

Create Rewrite HintDb fpad.
#[local] Hint Rewrite f_in_pad f_out_pad f_hold_pad f_bits_pad f_len_pad f_dist_pad f_op_pad f_from_pad f_ob_pad
  fset_out_pad fset_hold_pad fset_bits_pad fset_len_pad fset_dist_pad fset_op_pad fset_from_pad fset_ob_pad
  x_last_pad x_beg_pad x_end_pad x_wsize_pad x_whave_pad x_wnext_pad x_lmask_pad x_dmask_pad x_sane_pad
  fpull_pad fpull2_if_pad fdrop_pad cp1_pad copy_op_pad copy_while3_pad copy_do3_pad copy_tail_pad : fpad.

(** the step functions keep their [let]s: each [let] is crossed by one lemma, never inlined (inlining the [let]s of
    [dodist] multiplies its size by the reuse of each bound record) *)
Lemma let_st : forall {T} (t t' : T) (b1 b2 : T -> fstep), t = t' -> (forall y, b1 y = fspad (b2 y)) ->
  (let y := t in b1 y) = fspad (let y := t' in b2 y).
Proof. intros T t t' b1 b2 -> H. exact (H t'). Qed.
Lemma letf_st : forall (t t' : ffs) (b1 b2 : ffs -> fstep), t = fpadf t' -> (forall y, b1 (fpadf y) = fspad (b2 y)) ->
  (let y := t in b1 y) = fspad (let y := t' in b2 y).
Proof. intros t t' b1 b2 -> H. exact (H t'). Qed.
Lemma if_st : forall (b b' : bool) (l1 l2 r1 r2 : fstep), b = b' -> l1 = fspad r1 -> l2 = fspad r2 ->
  (if b then l1 else l2) = fspad (if b' then r1 else r2).
Proof. intros b b' l1 l2 r1 r2 -> H1 H2. destruct b'; assumption. Qed.
Lemma let_pf : forall {T} (t t' : T) (b1 b2 : T -> ffs), t = t' -> (forall y, b1 y = fpadf (b2 y)) ->
  (let y := t in b1 y) = fpadf (let y := t' in b2 y).
Proof. intros T t t' b1 b2 -> H. exact (H t'). Qed.
Lemma letf_pf : forall (t t' : ffs) (b1 b2 : ffs -> ffs), t = fpadf t' -> (forall y, b1 (fpadf y) = fpadf (b2 y)) ->
  (let y := t in b1 y) = fpadf (let y := t' in b2 y).
Proof. intros t t' b1 b2 -> H. exact (H t'). Qed.
Lemma if_pf : forall (b b' : bool) (l1 l2 r1 r2 : ffs), b = b' -> l1 = fpadf r1 -> l2 = fpadf r2 ->
  (if b then l1 else l2) = fpadf (if b' then r1 else r2).
Proof. intros b b' l1 l2 r1 r2 -> H1 H2. destruct b'; assumption. Qed.

Ltac padleaf := autorewrite with fpad; try reflexivity.
Ltac padsim :=
  lazymatch goal with
  | |- (let y := ?t in @?B1 y) = fspad (let y' := ?t' in @?B2 y') =>
      lazymatch type of t with
      | ffs => refine (letf_st t t' B1 B2 _ _); [padsim| let y := fresh "y" in intros y; cbv beta; padsim]
      | _ => refine (let_st t t' B1 B2 _ _); [padleaf| let y := fresh "y" in intros y; cbv beta; padsim]
      end
  | |- (let y := ?t in @?B1 y) = fpadf (let y' := ?t' in @?B2 y') =>
      lazymatch type of t with
      | ffs => refine (letf_pf t t' B1 B2 _ _); [padsim| let y := fresh "y" in intros y; cbv beta; padsim]
      | _ => refine (let_pf t t' B1 B2 _ _); [padleaf| let y := fresh "y" in intros y; cbv beta; padsim]
      end
  | |- (if ?b then _ else _) = fspad (if ?b' then _ else _) => refine (if_st b b' _ _ _ _ _ _ _); [padleaf| padsim| padsim]
  | |- (if ?b then _ else _) = fpadf (if ?b' then _ else _) => refine (if_pf b b' _ _ _ _ _ _ _); [padleaf| padsim| padsim]
  | |- _ => padleaf
  end.

Lemma dodist_pad : forall k x s here f, dodist k (fpadx x) s here (fpadf f) = fspad (dodist k x s here f).
Proof.
  ltac2:(KReplay.run1z (kr_t_InflatePad ()) [] "#$\bp%1p%2p%3p%4p%5p'2g0000S10g000OQ!s-$10S11g002FS12g003gS13g004ES14g005[S15g0065S16g007MS17f4g008dS18f3O1f2f1g00:9S19f0O1O5g00;NS1:Q17f4f3f2f1f0O5O1O3i201fpB1120i214here!s4$1i221s!s1$2i231x!s1$3S1;i241kpB0124Q11Q12Q13Q!tj$<cS1<Q16Q1:g00==S1=!tN$1O2Q15!s?$7g00>US1>Q!tz,Q!tu'Q!tp$Q1>!tq1e!t;$0!s+$1!s+$2!s+$3Q10Q1;!tS2?4S1?Q!vR$@JS1@f1O1Q!s,'3g00AeS1AQ19f1O1f0O2S1B!s`%C;S1Cf3!sN'DTS1DQ!w'$E4S1Eg00ERS1Fg00EoS1Gf0g00FMS1Hg00FkS1IQ!s%'g00GPS1J!ur$1O1S1KO1O2g00H5S1LO2O1S1Mg00HSS1N!wt$ImS1Of4O1O2S1PQ14Q1Gf1Q!t'$KGS1QQ!s%&!s{+O2S1R!um$D!u6%KlS1Sg00LIS1T!uT,Ug00M`S1VQ18f8O1f!wU$4!s]%Q1SQ1Tf0!s=%S1WQ!sN%9!sd%f0n010!s#$2!zj%XpB2120f1!s?1!sq$N!v1$O6S1Yg00PHS1Zg00PeS1[f0O1Q1GQ!s@$R<S1\!y0%g00SSS1]f!uG$O2!uM%^!su$Af0f2O2S1_!s5$Yg00TiS1`g00UFS1af0!sf$V\S1bQ18f;!w1%cO2!x1$!uW$6Q1Sf0Q1[!t/%S1dQ1YQ1`!s8&f0!wR%e!sV+g00X2S1fQ!vi$XPS1gQ18f=!t&%hf0O2Q1EQ!xu$YhS1i!sD-jQ!xJ%O2S1kg00[?S1lg00\WS1mf2!wU%ng00]oS1og00_DS1p!z+%_fO2S1qO3S1rQ1n!wg-Fg00aSS1sQ18f>!t8%t!t8$S1ug00bkS1v!w@$dES1wQ!v?$e_S1x!sW-yg00g7S1z!w=$!tr$!xr1z!vl&hLS1{!sK%S1|g00ibS1}f0!vU'!sB$Q!sn/S1~!z>%k;S20Q18f@!vw%!t%$!th%lSS21!sf$!w|$Q!y#%!sf&22!yj%S23!ys&!z4324!s?%!t~-t!tR+!t2$Q!uo$Q1ZQ1yQ1tO2S25Q!ud4m!u>,!sA$Q!vs%?!vB$26!v64|Q!uR$Q!uM%A!uM1!tA$L!u8%7!vk1!s|$C!s|%8!vR&O2!tN%28!si&!t$-E!t$,!v',9!s/':!v4;;!sH'<!s/'=!sQ6100S2>!sH'?!vh'!vS-t!vH4!w7'!sm01!s41!xc%mmS2@!vc&!v<+=g00oIS2A!x|-O1S2B!tT'C!s/'D!t64001i252op!s@$5Q1vf1Q!yS+1!yS%1!yS,E!tV$10cS2F!}B&!tV,Q!tQ%>!tQ,G!tH'H!uX60!tB%S2I!sL'J!s/'K!s/%!sG'L!ve'!#3j$FQ1Gf0Q1H!#8Q&K!#7J&!}_%2Mg012<S2Nf5g013US2Of5O1!zo$Of4!#5s%\!uV%]!wS&2O3S2PQ13Q17f9Q18f7O1f6f0f2O5!tO$1Q1lf1Q1oQ!#3N%152O2S2QO3S2R!yF1!u`9S!uW'TpB0!w6$3Q1Af!#92$2U!ve$!#;[&!ud'MQ!#:@%!#9u+Q1UQ1Vf8f!wZ$V!{u-WQ1Vf9!su%W!{&5!#9F%S2Y!#9I2S2Z!sg$!#8[$!#8R%!#3J-bf;!xu%S2[!tl-dQ!#7u,Q1f!}H$g!y-,E!wu$if=O1!#7V+2\Q!#6v3Q1sf>!sK&S2]!|A0x!s@%!#5]-2^!sc-!#3@+f@!ur%!u7$!~<,`!s/'a!v25b!sB'c!#3Z-!t@0S2d!#5N2!ta&!sN$O2S2e!tm2f!sp$!#5Y5f?!sK,g!u:9A!u:%h!s5$!#5C2fCO1!#5;'S2i!t3&!s>$O2S2j!sP$!sq'E!sq%k!v,1l!s/'m!s/'n!v65o!sB'p!s/'q!s/'r!#5I4s!sB't!s/'u!vQ0s!x16v!td$!wF+w!sz3x!#4W0S2y!sW$@f?!uL%z!ua$=Q2A!xe'{O1S2|!sw'}!s/'~!s/&3!#5Q1S31!s@$5S32Q2E!t+$Ff=!sr$33!t+,>!s8%4O1S35!sr'6!s/'7!u-238!s{'!#9K&3!#9K%S3!#9;&3<!sJ'!#9;%S3>!|R&2MQ!#45+f7!#40&S3!#9C$1S3@Q!#3t2S3A!tS3B!t/'!#8L&3D!#3z&<!t+$@!#7~$!#4w$6WS3EQ1BQ!#43$2S!#I|$Q14Q3C!s2%g017nS3F!v5$9Q2UO1S3G!s4$5Q14f0Q19Q1Af2f!xO%3!si'<!sl$GO2Q1Bg018LS3H!#5I$O6!se$?!t^$!#5N%!#5U5N!#J^%Q!#I&'3I!tt$!#8f%S3J!vZ-Nf5Q!#8>8!sm&O1S3K!#8F03L!#8F5Q19f2O1O5S3M!wA'NQ1l!t\+oQ2QO3S3O!wS3P!wS01S3Q!#8=+3B!wM1!uf$!wM'9eS3R!uj$MQ3JQ3PQ3>Q3A!sR$DQ1MO2Q3EQ3I!#8a%2L!wm-=!s2&!wh+1PO1S3S!wh3Nf2Q1!v>$!wm7SO2Q3Ig01;:S3Tf!w:,!wr0R!#:+0SQ1T!v{-U!|=%VQ!#Lt'!sC'2S3W!sX$!#:#&3X!sA&!va3Y!uV$!#>F%S3Z!v_-<!v_1R!v[$!v6$YQ!#:d$2K!v6-;!z}+<WS3[Q3VQ1UQ!tG+Q2Yf1!vS$3Q!#O/$!s0$5!uR$Sf0f!u+$\!#Ny%2!#Ny$O3i261z!t$$6!wd'UO2Q3Ug01=lS3!#Mz$6g01?FS3^Q3WQ!#=?%X!tj,2X!wz32VO1S3_!wz3Vf9f2!wu7_O2Q3Wg01@]S3`!#>P$!wp%3[!w^,0!w^%a!uB%bQ!#Q/-!sF'2S3c!s2&Q2Wf0!v1,0!v142O2!v-&1O1!tg$3!v%1WO2Q3aQ3!|r%6!uV-WO1S3d!uV5:!#3<8dO2Q3cQ3`!#@c$O!t0%4!u'-eO9!sq%!zK&3bQ!u?+!yk1!tN$XO1O3ei272y4!t9$7!sz/!#Fh$9!sn$E!#4#%!uu$YQ1ZQ1[!vk-f!#Sg$!#3]%!s;&gO1Q!#Se-S3hO2S3i!#B6%2J!zV-:!}f4Nf0Q3hO2O1!v>3Nf!tR,!za%!tJ&!}%%Q1]f2!tB'!tF%j!vh+!x6&[!x6/4!s|1f0!sw&3K!ss6Q!ss+6!ss'\!ss>!tq0!sN%!sw>!wA'Q1^O1O2Q3gg01B6S3k!yQ'fg01CPS3l!s7'iQ3T!vH'6!wq'A!wL&f2O2S3m!#FA%2I!w7-9!w74_O1S3n!w33Af1f3!zK7nO2Q3mQ3H!{i%!#5h/!#GR%!xz-oQ!#Xk$S3pQ!#GY/!#Xq$!#6-,qO2S3r!sj&3q!#MS%3s!sZ-kQ1lQ1mQ!#:1$!#6^$tQ1oQ1qO3S3uQ3t!uf$!#OH%S3v!#@x2w!#>N&xQ1v!#5R'1!u,,!t[&yQ3q!tN%zO2S3{!s}$!#N}%S3|!#?M2}!vA$!#7?$8!s2&!y;&bf;!y;,!vA'3y!u3%~!|d&!#Pv+bf<!z{&40!z-3a!z-/!sq&f0!sZ-Q!sZ-!#8f$2[O2Q3og01DjS41!yS&1cg01FCf;!s4%3Q3RQ3rQ1dQ3xQ3|Q32Q37!|A,!#8\2!#LC%Sf1Q1[!{;&!#5Q1dO2Q3qQ3l!#8O$!y6&3s!#M>%3w!vO-1!vO1!t>0!u\+!#5o$!vK'[!#9y'1!ug21e!tH3!uT$1kQ2\Q3uQ3vQ1rQ3!~o+!#NR%!uT+!#Ny%!#]]'!#c@$EQ1Ff0!#NT$4!ug$!#OK+>!sK/Q1i!#N~'O1S43O2S44!x73g!tC43\Q43O2Q!sR-!vh%2\O2Q1hg01G\f=!uH%jg01I7!s4&!}~,nO1S45!}~'6Q1lf0!|''Q1:!|J%f3f1O2S46!s@'!~?26!sP$r!#44$tg01JQS47!#b#%48O6Q3E!|u$n!|x'!#=]'~!#3`/!tX,!#3X%46!#3R345!t4$Q!s~$!#4q%!#B&$u!}U&!{W$!#MR$yQ1z!#3_+49!#6F$S4:!tK$!#\'%S4;!#Bm,tQ49O2S4<!st425Q!sh,=!sh$!#]<%S4>!tJ5t!sT-?!t>1@!#Fd14A!s73BQ!#Nq%C!vK-}!vK'[Q1uQ2]Q4;Q4AQ2cQ2x!y='!#P<%!y='42!#Uw%?!yw'!yA2]O2Q1tg01KlS4C!z~$6Q3^Q4:Q!#V#$2!#>'$0S4!vA$2b!s5'E!tA'x!tA/4!#5z,!v#$f0!wJ&!#5|$4F!v2'G!z?$vf!vO+x!ts%zf!#^t'O1S4H!{o0!zt%!#X/3!w0%S4IO!#>A1!se+!}s+z!#<o4!tR3!#9=$!#5s$H!#<^42!#<^$49g01MGS4J!#5x&!xp+4IO2g01N_S4Kf0!s5$O6Q1yg01P<S4L!w,&!#EB'49Q1{!zf-MO2S4NQ1|Q1}Q!#B#,`Q4M!ub+OO2S4!#L;$!#h^%S4Q!sT'2af!uh9!#E^$!t=&!wY&RO2S4S!#j}%!x#${!wJ%S4T!#452{!ss3!sZ&f0O2Q!sU-!#7z%|O2Q4Mg01QWS4U!vG&49Q!vS'S4V!z+$P!#Yo&3!{V-`!~{019Q1}f0Q4OO!#Cn5}f!#87'!u3$!y^4W!xwF!sk,4R!xs/W!u|@!sb2!{W$!tJ/!sf/!#C;+~!y[%MQ!v57Q4Pg01S0!ue'6S4X!yE$^!#kP%@O!#KE,4YQ!#`E+!}S%ZQ4Z!vV,2_O1S4[!vR220fA!#JZ74[O2Q4Yg01TLS4\!#[i$!zn&!}:0!#A;$3oQ3f!w'%]!wa62EO1S4^!wE3[!}>921Q3~!vV'^!w>3a!s[<!w>%[!w>1^!}s6!tv$_O2Q3oQ!#@k'3fQ!#GL'!}}-]O2S4`Q!}{%]!uz%!tG$4`Q4_O3eS4ai283y1!w?%8!sG,Y!wV'2!vv$9Q2`!#MV%93y1!#@M$9O6Q!#ND34NQ!}}+!#ND5b!sl&:3y1!$#Q$:S4bO6Q3[Q4<Q2dQ4>Q4@Q2uQ2w!#8c9!~`$4F!#QA%s!#6u/S4c!w;3!#3F3!sZ&!~Q%c!#9H2dO2!{101tQ!#9O/=Q!#fa$2?!~I-t!y31s!#9I?!#gm$!#uh'!tV%!#9N%!#7w2Z!#9N'!#gf%S4d!~z4e!ui3x!tNCf0!sw+!tI,!sn2!#:J22e!#7b'f!|63!sa+!#:FH4d!#4M-e!{M6f!t`%!wN/!{>,fO2!{;&f!#:8%Q!#:3+!wu-!#3x$!#MS$!#9z,9Q!#yz&S4gQ!#kR$2>!x<-s!x<3?!uA0m!vl+!sv%F!uC'!u\$m!#7p+!#:+%sf@!wt/h!w+6!#mE+49!#mA,S4i!w04h!w0Fm!#7s-!tM0!sf,!w4/g!w45!vS+4iO2Q47f0!s0$O6Q26Q4C!tp$!#>A&!#>&$!#=c%!#iM&4j!#=c'rf0Q!#;o2=!w6-q!s2&!#8s1AO!#8s-kQ!#o~%<!s`-p!v%-!uA%hO1S4l!vP/!#8y$B!#8y8lO2Q4kQ4\!#q2$!yK,!#G5/!$#e$4m!#qK%2;!tQ-o!tQ47O1S4!#V[3!{d'LO!tW8nO2Q4m!{=%!sM,!#BC,28Q!#B7$oQ2i!wf-28O2S4p!tZ$!#n+&4q!sD+n!#B#+!#sH%!#H&'!#Ai$sfDO!#Ai-r!#3S2!#Ai5!sZ$!#4f$r!#6>2i!#>U128Q4CfC!#6>'pQ!#tX$2:!vc-m!}$3C!}$8!#T3$!{G'!tT$!|5%s!|b52jO1S4t!wM/!sM+!w<+tO2!~~/!#vJ%!{U%!s4'!u:2!y6%!{/,9!u=-l!{/9E!{/0uQ2kQ!#@p2kO1S4vQ!zu4F!zu9vO2Q4uQ4\!#x6$!te%4ai2;3y17!sR$;!#=c+u!tk$!#=c-l!#<u%<3y16!sU$<!sU,P!uN'!sU+m!sU&=3y15!sU$=!#>:7oQ!z8+!#>:5o!sl&>3y1!#NT$>!tC,mQ!|g&!tC+p!sU&?3y1!uu%?!sU,!#zv$<!sU-qO!$?j'8!#@#:j!tk51!tk&s!se,9!t5,!#8j'!t5+t!sN,:!{8&?Q2vQ4DQ!#Pa+!#>>1!#P:4s!#P:7w!#<n?!s|&!#<r&x!#8h3w!#<rO!#A;+!#8h&w!#8h5vO!#<v=x!#<v'x!zB%!#<j,4bO6O9!#jp'!$4''!{o-yQ!#}_$2B!|Q-|!u9-!tQ%zO1S4zQ!|%2@f@!|%9zO2Q4yg01Ug!#~m$O!#Ip02{!vU,6Q!$Fy$Q1:!#~/%!#Jp&!#[h52|O1S4{O2Q!$6/'!uC-|g01WFS4}!#K5+!t/&Q4|O1Q4{!yu36Q4y!uu'!yu%:Q2}!yu1!sN&B!sN$C!sN-~!|'&@2y!#4/$@O6!{W&6Q3wQ1:Q31!sJ&A2y!#ew$AO7Q3EQ3{!$%%&H!w?,36!w?3!yB$3zO!#Qd5vf2!$8:+!sF$!#dB&!{0&~!zI3!#ch/4!sk4Q!#|`%!zN0~!#:$2a!sk>!#MU$!tS-!sf/!y1&^O2Q3yQ41!},$6!#db/3{Q4K!ug'!#`$&!$:I'!xW,50Q!$+O$2G!v[-5!v[333O1S5!#PZ3Ff>!zt851O2Q50g01Xc!$,]$!zt234!zt??!zt=35O1S52!zt+>!uC03Q4}!$-c$!zo/53O1Q52!zG'@!sB+50!up'!zG'36!zo,A!zA/}!sD$8!zA&B2y!#:4$BO7!sH'pQ13Q3!$0y$5!sT$9!sT&C2y!zL%C!tH+3!#8n$I!tH-:!sT&D2y!wE%D!sT,i!sT$J!sT-;!tv,7!sN,Z!sB$<!sp&E2y!v^%E!tt+!$$|$3Z!tt-=!sT&F2y!#S=$FO6Q3RQ2MQ2MQ3NQ3OQ3@Q2R!#AH&MO2!#l{&L!$1X%3M!s`$!{3$3!#PW$!$#q'\!{L/3Q2Nf6Q2Of6O!$-U&5O1!$@V%!#yg+!sN=Q1\!}Y%!sS-!|#03Q2PO2Q3KQ3k!{s&13!t[$!yW%?O1S54!s4$5Q16f!vn$17f:f8f7f1f3!$UU$!z7054O2Q3M!sH$!$45$4!w;,MQ54!wR'FO7!#6`,R!to$9!y\,Q!tP$B!w8&G2y!#Vx$G!wf,!$2T'3Q!wj-C!sX&H2y!#Vd$H!tM+2T!sH$D!sH&I1y!sG$I!sy,7g01Z?S55!v`%!$XO;!sG%!$XSIi2J2I!#6n$!#~J$4f0O!#A<$4o").
Qed.
#[local] Hint Rewrite dodist_pad : fpad.
Lemma dolen_pad : forall k x s here f, dolen k (fpadx x) s here (fpadf f) = fspad (dolen k x s here f).
Proof.
  induction k as [|k IH]; intros x s here f; cbn beta iota delta [dolen]; [reflexivity|].
  padsim. all: rewrite IH; reflexivity.
Qed.
#[local] Hint Rewrite dolen_pad : fpad.
Lemma fast_trip_pad : forall x s f, fast_trip (fpadx x) s (fpadf f) = fspad (fast_trip x s f).
Proof. intros x s f. unfold fast_trip. cbv zeta. autorewrite with fpad. reflexivity. Qed.

(** the main loop of [inflate_fast], named *)
Definition fstepF (x : ffx) (s : inflate_state) (f : ffs) : ffs + (ffs * option (Z * option Z)) :=
  match fast_trip x s f with
  | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f' else inr (f', None)
  | FBreak f' mode msg => inr (f', Some (mode, msg))
  end.
Definition fx_of (w : iw) : ffx :=
  let s := w_s w in let c := w_c w in let r := w_r w in
  let in_ := ic_next_in c in
  let last := in_ + wrap32 (ic_avail_in c - 5) in
  let out := ic_next_out c in
  let beg := out - wrap32 (ir_out r - ic_avail_out c) in
  let end_ := out + wrap32 (ic_avail_out c - 257) in
  mkFX (ic_input c) last beg end_ (is_wsize s) (is_whave s) (is_wnext s) (is_window s)
       (zmask (is_lenbits s)) (zmask (is_distbits s)) (is_sane s).
Definition f0_of (w : iw) : ffs :=
  mkF (ic_next_in (w_c w)) (ic_next_out (w_c w)) (is_hold (w_s w)) (is_bits (w_s w)) 0 0 0 (FOut 0) (ic_outbuf (w_c w)).
Definition fast_fin (s : inflate_state) (c : icall) (r : iregs) (x : ffx) (p : ffs * option (Z * option Z)) : iw :=
  let '(f, mm) := p in
  let len := Z.shiftr (f_bits f) 3 in
  let f := fset_in f (f_in f - len) in
  let f := fset_bits f (wrap32 (f_bits f - Z.shiftl len 3)) in
  let f := fset_hold f (Z.land (f_hold f) (zmask (f_bits f))) in
  let c := icset_outbuf c (f_ob f) in
  let c := icset_next_in c (f_in f) in
  let c := icset_next_out c (f_out f) in
  let c := icset_avail_in c (wrap32 (if f_in f <? x_last x then 5 + (x_last x - f_in f) else 5 - (f_in f - x_last x))) in
  let c := icset_avail_out c (wrap32 (if f_out f <? x_end x then 257 + (x_end x - f_out f) else 257 - (f_out f - x_end x))) in
  let s := iset_hold s (f_hold f) in
  let s := iset_bits s (f_bits f) in
  let '(s, c) := match mm with
                 | Some (mode, Some msg) => (iset_mode s mode, icset_msg c msg)
                 | Some (mode, None) => (iset_mode s mode, c)
                 | None => (s, c)
                 end in
  mkW s c r.
Lemma inflate_fast_eq : forall w, inflate_fast w =
  fast_fin (w_s w) (w_c w) (w_r w) (fx_of w)
    (iterZ (8 * ic_avail_in (w_c w) + ic_avail_out (w_c w) + 80) (fstepF (fx_of w) (w_s w)) (fun f => (f, None)) (f0_of w)).
Proof. reflexivity. Qed.

Definition fhpad (p : ffs * option (Z * option Z)) : ffs * option (Z * option Z) := (fpadf (fst p), snd p).
Lemma ltb_add4 : forall a b, (a + 4 <? b + 4) = (a <? b).
Proof. intros a b. destruct (Z.ltb_spec (a + 4) (b + 4)), (Z.ltb_spec a b); try reflexivity; lia. Qed.
Lemma fstepF_pad : forall x s f, fstepF (fpadx x) s (fpadf f) =
  match fstepF x s f with inl f' => inl (fpadf f') | inr p => inr (fhpad p) end.
Proof.
  intros x s f. unfold fstepF. rewrite fast_trip_pad. destruct (fast_trip x s f) as [f'|f' mode msg]; cbn [fspad]; [| reflexivity].
  rewrite f_in_pad, f_out_pad, x_last_pad, x_end_pad, ltb_add4. destruct (_ && _); reflexivity.
Qed.
Lemma fx_of_pad : forall w, fx_of (wpad w) = fpadx (fx_of w).
Proof.
  intros [s c r]. rewrite wpad_eq. unfold fx_of, fpadx, padc, padr.
  cbn [w_s w_c w_r icset_next_in icset_input irset_in irset_next ic_input ic_next_in ic_avail_in ic_next_out ic_avail_out
       ir_out x_input x_last x_beg x_end x_wsize x_whave x_wnext x_window x_lmask x_dmask x_sane].
  f_equal. lia.
Qed.
Lemma f0_of_pad : forall w, f0_of (wpad w) = fpadf (f0_of w).
Proof. reflexivity. Qed.
Lemma avail_pad : forall a b, (if a + 4 <? b + 4 then 5 + (b + 4 - (a + 4)) else 5 - (a + 4 - (b + 4))) =
  (if a <? b then 5 + (b - a) else 5 - (a - b)).
Proof. intros a b. rewrite ltb_add4. destruct (a <? b); lia. Qed.
Lemma fset_in_pad_sub : forall f v, fset_in (fpadf f) (f_in f + 4 - v) = fpadf (fset_in f (f_in f - v)).
Proof. intros f v. replace (f_in f + 4 - v) with (f_in f - v + 4) by lia. apply fset_in_pad. Qed.
Lemma fast_fin_pad : forall s c r x p, fast_fin s (padc c) (padr r) (fpadx x) (fhpad p) = wpad (fast_fin s c r x p).
Proof.
  ltac2:(KReplay.run1z (kr_t_InflatePad ()) [] "#&-]p%1p%2p%3p%4p%5p%6p'2g002FS10g01Z^S11g01\7g00!s8$]PS12g004ES13g01^0S14Q!s9$3gS15Q14Q15O1O2S16O1S17O2Q12Q13Q17g005[S18g01^RS19g01_hS1:f5g01a@S1;f4O1g01bTS1<f3O1g008dS1=f2!s>$chS1>f0O1O5g01e=S1?Q1:f5f4f3f2f0O5O1O3f0!t='17nS1@Q15g00LIS1Af1O1Q15Q18Q19!tf$0Q11!s2$4Q16!s8+O2S1Bf1!s6$!uJ+Q1Bf0!s3%!s1$g01fRS1C!sY%g01g2S1Dg01hMS1Eg01ihS1Ff=g00R<S1Gg01kCS1Hg01l]S1Ig01n7S1Jg00:9S1Kf6!ug$TiS1Lg01oOS1MQ!s=%O1g020dS1Nf4g00FMS1Og00KGS1Pg00GPS1QO1O1S1RO2S1SO2O2S1Tg00O6S1UQ1LQ1AQ1T!sn$1DS1VQ1SQ1RO2O2!ws%Wg00EoS1XQ1GQ1W!tX$SSS1Y!s_$WO1O1!s{%ZO1O2!s;$!s0$f2O2g021dS1[g023?S1\g024`S1]g026@S1^g027`S1_g029?S1`Q1;f<!tY$:]S1a!sp&Q1M!s0$S1bO2g00UFS1c!s8&dO2Q1Ug00DTS1e!x?%KlS1fQ1bg02<2S1gQ1=f:!u{%h!sg$PHS1iQ1OQ!vB$FkS1jQ!vE%O1S1k!v3$hQ1bO2O2!s3$!s9%bQ1hO2O2n010!s#$2010!uu$Q1UQ!tL$Q1fQ1dg02=IS1l!tG-mO2Q!tB'Q1j!s%7!wn&n!tV%!s$'S1o!tK$mQ1d!t^+!s9%dQ1m!t^9f0O2O4Q!z@'Q1DQ1EQ1Ff<!x3$HQ1IQ1JQ1Kf!z|$L!w$$!s3$O1S1pQ1Nf3!xs$S1q!xK%rQ!yC,rO1Q1VQ1q!y>0sQ!y9&sO1Q!y4&s!y4,t!y4+!s0$f!s4$\Q1]Q1^Q1_Q!xk%;O1Q1a!sJ&!td$tO1S1uO2Q1c!s3&v!w63uQ!xR%9!u5%w!w1&!w{%wQ1u!x62uQ1w!x6GvQ!x1%!s~&x!s~&!wC%xQ1v!wV2vQ1x!s~9O4i201oi213msgn10112!sG$1112101i222p0i234moden2001122000121123120!x:-!x7$9!x732!x7/2O1O1Q1Nf0!x4&y!wK%z!x4-z!x4&y!x40{!x4'{!x4,{!x4,|!x4+!s0&!x048!x0&|!x0+|O1S1}!x0&!s3$~!w03}!x0&6!w0$20!x0/20Q1}!x02}Q20!x0G~!x0&!s~&1!x0/21Q1~!x02~Q21!x0=42mm!x&%4!x&'201g02>_S22f1f0Q1<!yD$3S23i251xi261si271c!xC&5!xC$0126127Q1?!#9a6!#9VC!~76=!x~/f6!xy%f6!xt$Q1A!s0%RO2S24!x8$25!xy,2!t1$VQ24!sI&6!x|&27!x|&27!x|+27!vj%8!sm%9!y#'!s0%S2:f!s>$;Q1[!y42f<Q1a!sN$S2<!y2%!s3%=!y2%!s3%>!x222=Q1gf:O1!y&/!s8%Q2=!y-1!sR-!x25S2?!t%3>Q1l!t%-!xr%!s8$Q2>!y11!sR-!t%7@O2S2A!#6uHf5!wd&5!wd+5!wd+B!vu%C!wd-C!wd&B!sI&D!wd'E!wd'E!wd,E!wd%F!sm%G!wd+!s0$S2Hf!s,$I!wa3;!wa$GO1S2J!wa&!s3$K!wa&!s3$L!v^3KQ1gf9!wa49O1Q2K!wa2!sR,!v^7M!t%3!wO$9!wa4!t%$L!wa2!sR,!t%7NO2S2OO4!#6t4!#6f6S2P!#6i?f!tG%M!#6n$!x'$2!x'+Q!w<%R!x'-R!x'&Q!sI&S!x''T!x''T!x',T!x'%U!sm%V!x'+!s0$S2W!w|38!w|$VO1S2X!w|&!s3$Y!w|&!s3$Z!vy3YQ1gf6!w|46O1Q2Y!w|2!sR,!vy7[!t%3ZQ1l!t%-!w|'!t%$Z!w|2!sR,!t%7\O2O4S2]!#6n4Q!#6i$f9O3S2^!#6U6O1S2_O3i281zpB0128Q1@!tq$iQ1M!#I`$OQ1nO1S2`O2S2a!sC$!#Ip:!#75c!#Hy%Q1Lf4Q!#6~&b!y;-bO1Q!#6s+c!y0'c!y0,c!#<q'2d!y,+!s0$f!vt$[!#<x5<O1!y6$!sW&M!s0$S2e!y3&!s3$f!x03eQ1h!y/0hQ2e!y'2e!#G-H2fQ!#Fu'!#FB&2f!xt2f!#FBkf3Q!#6<&g!vz-gO1Q!#61+h!vz'h!vz,h!vz,i!vz+!s0$!#E{@!sT'M!s0$S2j!vw&!s3$k!v'3jQ!#Eo32j!vw2j!#EoH2kQ!#Ec32k!vw2k!#Ec=!#5aH!#EIIf0Q!#5O&l!w>-lO1Q!#5D+m!w>'m!w>,m!w>,n!w>+!s0&!#E,:!sF'M!s0$S2o!w:&!s3$p!vF3oQ!#Dy32o!w:2o!#DyH2pQ!#Dm32p!w:2p!#Dm=!#4w63!#DC72_O3!#4e,3Q1KQ1Jf!#IU%!#4m$NQ!#WY&RO2S2!#Nc$2rO1S2s!sY$!#4{xf4!xP+f4!#4c/t!xO't!xO,t!xO,u!xO+!s0$!#4cDu!xV+uO1S2v!xV&!s3$w!wb3v!#4c5v!xV2v!#4cIw!#4c5w!xV2w!#4c^f3!vb,3!#4K/x!vb'x!vb,x!vb,y!vb+!s0$!#4KAy!v_+yO1S2z!v_&!s3${!uk3z!#4K5z!v_2z!#4KI{!#4K5{!v_2{!#4K}f0!v~,0!#43/|!v~'|!v~,|!v~,}!v~+!s0&!#43;}!vz+}O1S2~!vz&}O1S30!v-3~!#435~!vz2~!#43H30!#43430!vz1!sJ&!#43fi291fpB0129!#Aw&l!#<[$!#Ad}KQ25O1S31!#9B+31!#3q'S32O2S33!x8&33!x8+33!x8+34!x8'!s0%f!s;$5!#3w?!sZ'M!s0$S36!xB%!s3%7O2S38!wQ16!#3z436!xE1!sJ&!xEE7f4!xD-f4Q37!xC2!sH$!#A\[KQ2CO1S39!vr-9!#4%'S3:O2S3;!vr';!vr,;!vr,<!vr+!s0$f1O2S3=!#4/<!sW'M!s0$S3>!vo&!s3$?O2S3@!u{1>!#4243>!vo2>!#42H3?f3!vo/3Q3?!vo2!sH$!#ATzKQ2RO1S3A!w6-A!#49'S3BO2S3C!w6'C!w6,C!w6,D!w6+!s0$S3E!#4?<!sS'M!s0$S3F!w2&!s3$GO2S3H!v>1F!#4B43F!w22F!#4BIGf0!w2/0Q3G!w22!sH$!#ALq!#O3$gf5O1Q2`O2S3I!#4Ej!#30-!~T4!}`+k!}`&!~R4!}`;!~Q2!#\i<!~[5!#\i=!~`5!}K+!|o4!{{+k!{{&!|m4!{{;!|l2!#Z:<!|v5!#Z:=!|{W!{m+!{94f!{8/f!{77f!{6I!#Wj<!{@5!#Wj=!#IkeIQ2!#q-,2sO1S3JQ1VQ2!#q1$S3K!#3W$LO2S3MO1S3N!#Itzf4!#4^$f4!#4]&f4!#4\+OO!#4\&!s0$!#IVC!sW'M!s0$S3PO!#4`$!s3$Q!wY3P!~K&:!~K+R!xZ-Q3RQ3P!x[2PQ3R!w\2000!x\5Q!}>>Q!x\2Q!}>9!s~&!#<xBf!#@C%f!#@B'f!#@A,S!v_+!s0$!#IS@!sT'M!s0$S3T!v\&!s3$U!uY3T!v\&9!v\+V!v\0VQ3T!v\2TQ3V!v\GU!~h>U!v\2U!~h9!s~&!#<eaf0!v{&0!v{+0!v{,W!v{+!s0&!#<7;W!vw+WO1S3X!vw&!s3$Y!ut3X!vw&6!vw+Z!vw0ZQ3X!vw2XQ3Z!vwGY!#43=Y!vw2Y!#438!vw2!#43O9!#43,HQ3M!#@9&N!#@9+N!v}%S3[O2S3\O1S3]!#4&wf!#ID&f!#IC'!#3a>!sU'M!s/'c!s/'!v~-!sD%Q!#3M3!s\'!wz/!sR-!w~D!t;%!#3Y<!t['!x-/!sZ2!#3aSf3!v>'!s/$!#3@?!sR'M!s/'c!s/'!v;13O1Q!#3+3!s\'!v;2!sR'!v;G3!u_%!#388!t['!v;2!sZ/!#3@rf!tt&A!s/'!~w:!sE'M!s/'cf!uV6!sD$Q!~c4!s\'!vV2!sR'!vVG0!uz%!~o9!t['!vV2!sZ/!~wpg02@5S3^Q1aQ3\O1Q3^!#?XvK!#Md%25Q!#UK$_!#44%1KQ3_O1S3`!#4<+`!#8;&O1S3a!xC&Q!s0%!#38?!#IF$M!sQ$S3b!xJ$!s3&c!wN23b!#3743!$821!sJ&!#E<Dc!#3'<3c!x:1!sR-!s~7!#?^A!ve+CQ!#U>$d!ve-dO1S3e!ve,e!ve/f!ve+!s0$!#3_<!#Jv$M!sN$S3g!vb&!s3$h!un3g!#3^43g!vb2g!#3V4!vb8h!#3R<3h!vb2hQ!#KNp!#?d-!w%+RQ!#U1$i!w%-iO1S3j!w%,j!w%/k!w%+!s0&!#4-6!#LG$M!sJ$S3l!v}&!s3$m!v13l!#4,43l!v}2l!#3}4!v}8m!#3y<3m!v}2mQ!#Lwni2:1apB012:!#UC&AQ2rO1S3n!s4$!#3t~!u{$Lf4!#oC+3o!x>-oO1S3p!x>,p!#E=+qO1S3r!xA+!s0$!#LxDq!sW%M!sW$S3s!xN&!s3$t!wZ3s!#415s!xN2s!#41It!#41=t!xN2t!#41i!vz%3!#o[+3u!vz-uO1S3v!vz,v!vz,wO1S3x!vz+!s0$!#M;Aw!vw+xO1S3y!vw&!s3$z!v'3y!#4F5y!vw2y!#4FIz!#4F=z!vw2z!#4F~!#4F+!w>%0!#os+3{!w>-{O1S3!#o{+3!#o{+3}O1S3~!w>+!s0&!#MV;!#p$'3~O1S40!w:&!s3$!vF340!#4[440!w:1!sJ&!w:D4!#AV=41!w:141Q!#ZTy5Q1A!#ZT/3nQ!#ZA$O2S42O1S43!#4n~!$BN'1K!$BF&44Q1Y!#K;&S45O1S4!vE&AQ!s0%!#4QC45!xD'46O1S47!xD%!s3%8!wP37!#4Q447!xD27!#4QH48!#4Q<48!xD28!#4Qc!$AG'1K!$A?&49Q1Y!#K]&S4:O1S4;!v]+!s0$!#44@4:!vZ+;O1S4<!vZ&!s3$=!uf3<!#4444<!vZ2<!#44H4=!#44<4=!vZ2=!#44~!vy$T!vy-!$@5$4>Q1Y!#L$&S4?O1S4@!vy+!s0&!#3o:4?!vu+@O1S4A!vu&!s3$B!v%3A!#3o5A!vu2A!#3oIB!#3o=B!vu2B!#3o~Q1HQ42!vu,!#3f$CO1S4DQ1YQ43O1S4E!v|%FO1!#4#~!#4#$44Q!$O=%4GO1S4H!|,$4!#3hFG!x=+HO1S4I!x=&!s3$J!wI3I!#3h5I!x=2I!#3hIJ!#3h=J!x=2J!#3hCS4K!#3kH49Q!$Mz%4LO1S4M!sh$3!#3TCL!vF+MO1S4N!vF&!s3$O!uR3N!#3T5N!vF2N!#3TIO!#3T=O!vF2O!#3T?S4P!#3Wk4>Q!$L\%4QO1S4R!wO'!#3@=Q!va+RO1S4S!va&!s3$T!um3S!#3@5S!va2S!#3@IT!#3@=T!va2T!#3@?S4U!#3C`GQ!~py!#YD$A!~-&!~U$!{x;!#V3$A!{9&!{]$!y/^!xb%A!xL'!v>f2O1S4V!#63y!#60%f!#6/+!#na'!s0%!#60D!#nh'1K!s3$S4XO1S4!$Ti%!s3%!$Ti24Y!#685!$Ta1!sJ&!{5EZ!#68=!$TZ1!sR-!#BzU!#62%f3!#61'[!vK+[O!#B`D[!vH/[O1S4\O1S4]!vH&!s3$^!uT3]!#6:5]!vH2]!#6:I^!#6:=^!vH2^Q!#Bh|!#64%f0!#63'_!vg+!s0&!#64;_!vc/_O1S4`O1S4a!vc&!s3$b!uo3a!#6<5a!vc2a!#6<Ib!#6<=b!vc2bQ!#BV|c!#BV+4VQ!#B>&cO1S4d!#34j!$it6!~Z'2<O2S4e!wQ&29!#Gr$f!#BG$!vQ1f!~L6f!wE2f!~LHf4!~K<!$4]$!wC+!sP-!s{0!#tx9!$gp3!}o'2JO2S4g!u]'G!u]%h!#A[$!u]1h!}a6h!u]2h!}aHf3!}`<!$50$!u],3!}^9!#tB[!$es3!}3'2XO2S4i!v#'V!v#%j!#@u&!v#/j!|}6!$[i1!sJ&!v#D0!||<f!$JN0!sP-!v#?!$=8[MQ!|j%k!$&@$4l!|r}4e!|Q$!$sH2f4!|U4!{Z-k!$=]%!#~\:2@!{[D4g!{:$!$p,2f3!{>4!zC-k!$<q%!#|g:2N!zDf4i!y{$!$lq2f!#`G4f!#`F0f0!#zy<!$ka$!y,_!{W+k!$CH%!tZ/!$CZ%4k!{_2!sR,!{c3S4m!yk~eQ1iQ2=!z}$!yt&S4nQ1U!$,m%!y7H!sj$K!sj+LO2S4oQ1U!$'D%!x[j!t4$Y!t4+ZO2S4pQ1Uf!x#e!vh%!w$=0!w$W4nQ2?!va&S4q!vd<4oQ2M!vEe4pQ2[!u~V!%'':0Q2PQ!$tP8!$tE9!%?$$6!vJ3!vu5!#K[Q>!#DM%!$z@$7!|D$Mf7O!$gO&!s0$RO2S4rO2O2S4s!~m$LQ1AQ4sO1Q1VQ4r!%1~-4!$fN&4!$fN+4!$fN+4!$fN'!s0%S4vf!s>$w!#A/8=!#E\%uO1S4!$aT&M!s6&y!zp'1c!s8&!#r<24yQ1gf;!#3/3;O1Q4!#rD1!sR-!#;l4S4!$d%24zQ1l!t%-!#;p&!t%$!#rK1!sR-!t%7|!#Lx72:f!v?$}Q4q!z{L!%2l+;O1O!zUI!yJI!wh7f=Q!w[$4yO2!uk$Q!vE$4|O2S4~!uJ34}Q2A!u@Rf;!u;9!{y'!u/-4!#7r<!{f<@!{f09!{f&9!{f+9!{f'50!z}$5!$b;,51!{f%50!{f/5!#eo&52!{f+52!{f+5!$<b&Q!s0%f3O2S54!{c9?!{c%53O1S55!{c+!s6%6!{c-!s8%7!z`256Q1gf=!{c4=O1Q5!$V|1!sR-!z`65!#rJ257Q1l!t%-!{c'!t%$!$W+1!sR-!t%79!#U]=?!we08!we&8!we+8!we+:!v|%;!we-;!we&:!we0<!we'<!we,<!we,=!we+!s0$f!s;$>!wb6>!wb&=O1S5?!wb,!s6$@!wb/!s8$A!v_3@Q1gf<!wb4<O1Q5@!wb2!sR,!v_7!#o[25AQ1l!t%-!wb'!t%$A!wb2!sR,!t%7C!#;}8!#3l,?!#3lK!}=6!{^7f?Q!{Q$56O2!ya$Q!z;$!y='S5D!y@/!wa4f>Q!wT$5@O2!ud$Q!v>$!u@Bf?!#3lAg00<cS5E!u@$?Q22Q54Q5Df>O!}|$pB0121f0O1Q!sJ/1DQ4v!#cg$~f<!sQ%!tR'1!tR%801!sc$0!s+$3f1f0O2i2;1p!t^&;01!#5k$8!sK';!t65!|;$8Q1GQ4c!{#'!s0%S5F!v@37Q1a!sN'4kO2Q4!%R%$Q4m!sb%!#;'-dQ!$qp$!yb25O1!s]$!yb/!sR-!#Pt6S5Gf6!uz8;01!t@-lQ3I!{{/3IQ4!$:#1!sJ&!t43g02AD!#If/6!#]N&cO1S5HO1g02B]S5I!uv%6!}V$!s=$1Dj!s:'4Dg01B6S5JQ42!sL%!#ve$FO1S5KO1Q5J!s3$O6Q1AQ5K!sf$=lS5L!s=-4CO1Q5L!si'3JQ5LQ2r!sE%aQ3]!t[$D5Q3\!s:%HQ3NQ3[O2g02EMQ3M!s3$O6Q1IQ2sQ3L!s@$FjQ2r!s3$O6!%L%%!%SB$5Mg02HG!s4$6!%KC%!s@&Ng02Ia!s@'JQ1K!%+/$LQ2aQ!%+0$g02K:f1!s4%!vT&f1!se%OQ5I!s2$!uN$!s>,PQ5L!s>'!#IVe!#fz3!%V$3p!#8D$!%V-'!#8I%!%2a$5!%A2,5!%A2%5Q!#8I/S!#8I&S!#8I+S!#8I+T!|H'!s0%!#kO<!#h,%!sW'M!s0$S5UO!#8>$!s3$V!#7;2U!$tS45U!#861U!$tSH5V!%%_45V!#8#1V!%%_;!#<\;;!w?34O!%U0,4O!%2^'!s5-!wH$W!v_%X!wH-X!wH&W!wH0Y!wH'Y!wH,Y!wH,!%`V'!s0%!#lL9:!wE&!%`0'5ZO1S5[!wE&!s3$\!vQ3[!|;&8!zz%]!wQ/5]Q5[!wQ2[Q5]!wQG\!|y&!s~&^!w]/5^Q5\!w]2\Q5^!s~9!#lPZ8!w|3!~:&5OQ1NQ5P!wj&_!w%%`!wj-`!wj&_!wj0a!wj'a!wj,a!wj,b!wj+!s0&!wf47!wf&b!wf+bO1S5c!wf&!s3$d!vf3cQ5M!wZ0MQ5c!wZ2!sJ%!wZEdQ5N!wN0NQ5!#:J1!sJ&!wN?!#TF0!#A#'8O1O3S5e!#UGQ!#5[L2H!#4$&2O!}aIf4!}\%!}f%N!%;i&!xf%f!w}%!%Eo,5g!xf&f!xf0!%Ew&5!%Ew+5!%Ew+5!%Ew'5!%Ew:f:!xe$!%Er'5iO1S5!%Er%!s3%!%Er25jQ1g!vq$!#G+08O1Q5!#i71!sR-!xqEkQ1l!s~-!#@E&!s~$!%F-1!sR-!}Mi5FQ5G!y\>f8!#EC:S5lO3e!#<<=g02LY!%sP$!t>$3Q17f1f0O4S5mO3!#<Ycg02M6S5n!t135f4O4O3O1S5!vi%MQ5o!#8\'!s1%!z+$p!yC%q!z+-q!z+&p!z+0r!z+'r!z+,r!z+,s!z++!s0$!#<zDs!z4+sO1S5t!z4&!s3$u!y43t!#<z5t!z+2t!#<zIu!#<z5u!yx2u!#<zdQ!w[54f3!w['v!w['v!w[,v!w[+!u>$S5x!w[-x!w[&w!w[0y!w['y!w[,y!w[,z!w[+!s0$!#=5Az!wX+zO1S5{!wX&!s3$|!vd3{Q!#=%4{!wX2{!#=%I|Q!#<u4|!wX2|!#<u~!ww25m!wk%}!wk'}!wk,}!wk+~!w&$6!%Dq+Q60!wk&~!wk/61!wk&61!wk+61!wk+62!wk'!s0'!#=6:!sF'M!s0$S63!wg%!s3%!$#8263!#=646!#tB0!sJ'!wgD64!#=646!$#20!sJ'!#=6K!#<~9!#6N/:f8!uu+<f6O1!#M9%Q1>Q5mO1O5Q!&'B$8f7f6f5Q5m!&'C$epB0124!$o,$!#TP$!#TK'!y$&9!#TK'!s+$5i2<1r!s1$<!s+$7!s+$6o").
Qed.
Lemma iterF_pad : forall n x s f, iterZ n (fstepF (fpadx x) s) (fun f => (f, None)) (fpadf f) =
  fhpad (iterZ n (fstepF x s) (fun f => (f, None)) f).
Proof. intros n x s f. apply (iterZ_comm fpadf fhpad); [apply fstepF_pad| intros a; reflexivity]. Qed.

(** PADc for [inflate_fast] *)
Lemma inflate_fast_pad : forall w, inflate_fast (wpad w) = wpad (inflate_fast w).
Proof.
  intros w. rewrite !inflate_fast_eq. rewrite fx_of_pad, f0_of_pad.
  change (w_s (wpad w)) with (w_s w). change (ic_avail_in (w_c (wpad w))) with (ic_avail_in (w_c w)).
  change (ic_avail_out (w_c (wpad w))) with (ic_avail_out (w_c w)).
  rewrite iterF_pad. change (w_c (wpad w)) with (padc (w_c w)). change (w_r (wpad w)) with (padr (w_r w)).
  apply fast_fin_pad.
Qed.

Section ArmsPad.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma scan_zero_pad4 : forall a next have, scan_zero (arr_pad4 a) (next + 4) have = scan_zero a next have.
  Proof.
    intros a next have. unfold scan_zero. apply loopZ_ext. intros [copy len]. cbv beta iota.
    replace (next + 4 + copy) with (next + copy + 4) by lia. rewrite arr_get_pad4'. reflexivity.
  Qed.

  (** one step of the simulation tactic *)
  Ltac rnorm := cbn [padr irset_next irset_in ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
                     wpad w_s w_c w_r padc icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out
                     ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in *.
  Ltac rec_eq := intros [rq1 rq2 rq3 rq4 rq5 rq6 rq7 rq8 rq9];
    first [ reflexivity
          | cbv [padr irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret];
            cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret]; f_equal; lia ].
  Ltac ic_eq := intros [cq1 cq2 cq3 cq4 cq5 cq6 cq7 cq8 cq9 cq10 cq11];
    first [ reflexivity
          | cbv [padc icset_next_in icset_input icset_avail_in icset_outbuf icset_next_out icset_avail_out icset_total_in icset_total_out
                 icset_adler icset_data_type icset_msg];
            cbn [ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg];
            try rewrite arr_blit_pad4; f_equal; lia ].
  Ltac sim_leaf :=
    first [ exact sim_PULLBYTE | apply sim_NEEDBITS | exact sim_HOLD | apply sim_BITS | apply sim_DROPBITS | exact sim_INITBITS
          | exact sim_BYTEBITS | apply sim_set_mode | apply sim_set_msg | apply sim_go_bad | apply crc_input_sim
          | apply sim_gs | apply sim_us | apply sim_leave | apply sim_return
          | apply sim_ret; reflexivity
          | apply sim_gr; intros [? ? ? ? ? ? ? ? ?]; reflexivity
          | apply sim_ur; rec_eq
          | apply sim_uc; ic_eq ].
  Ltac sim_t :=
    repeat first
      [ progress rnorm
      | eapply sim_bind; [exact sim_gr_id| let H := fresh in intros ?r1 ?r2 H; cbv beta in H; subst]
      | eapply sim_bind; [exact sim_aget| let H := fresh in intros ?w1 ?w2 H; cbv beta in H; subst]
      | eapply sim_bind; [solve [sim_leaf]| let H := fresh in intros ? ? H; subst]
      | eapply sim_bind; [solve [sim_t]| let H := fresh in intros ? ? H; subst]
      | solve [sim_leaf]
      | match goal with |- sim2 _ (if ?b then _ else _) (if ?b then _ else _) => destruct b end ].

  Lemma sim_RESTORE : sim2 eq (amodify RESTORE) (amodify RESTORE).
  Proof. intros [s [? ? ? ? ? ? ? ? ? ? ?] [? ? ? ? ? ? ? ? ?]]. split; reflexivity. Qed.
  Lemma sim_aux : forall f, sim2 eq (aux iv f) (aux iv f).
  Proof. intros f. unfold aux. destruct (iv_aux iv); [apply sim_us| apply sim_ret; reflexivity]. Qed.
  Lemma sim_set_adler_check : forall v, sim2 eq (set_adler_check v) (set_adler_check v).
  Proof. intros v. eapply sim_bind; [apply sim_us| intros _ _ _]. apply sim_uc. intros [? ? ? ? ? ? ? ? ? ? ?]. reflexivity. Qed.

  Ltac hypsim := match goal with H : sim2 eq ?a _ |- sim2 eq ?b _ => constr_eq a b; exact H end.
  Ltac sim_leaf2 := first [ hypsim | apply sim_RESTORE | apply sim_aux | apply sim_set_adler_check | sim_leaf
                          | apply sim_peek; intros [? [? ? ? ? ? ? ? ? ? ? ?] [? ? ? ? ? ? ? ? ?]]; reflexivity ].
  Ltac sim_t2 :=
    repeat first
      [ solve [hypsim]
      | progress rnorm
      | eapply sim_bind; [exact sim_gr_id| let H := fresh in intros ?r1 ?r2 H; cbv beta in H; subst]
      | eapply sim_bind; [exact sim_aget| let H := fresh in intros ?w1 ?w2 H; cbv beta in H; subst]
      | eapply (sim_bind eq); [solve [sim_leaf2]| let H := fresh in intros ? ? H; subst]
      | eapply (sim_bind eq); [solve [sim_t2]| let H := fresh in intros ? ? H; subst]
      | solve [sim_leaf2]
      | progress rewrite ?scan_zero_pad4
      | match goal with |- sim2 _ (if ?b then _ else _) (if ?b then _ else _) => destruct b end
      | match goal with |- context [scan_zero ?a ?b ?c] => destruct (scan_zero a b c) end ].

  Lemma sim_arm_DONE : sim2 eq arm_DONE arm_DONE.
  Proof. unfold arm_DONE. sim_t2. Qed.
  Lemma sim_arm_HCRC : sim2 eq arm_HCRC arm_HCRC.
  Proof. unfold arm_HCRC. sim_t2. Qed.
  Lemma sim_arm_COMMENT : sim2 eq arm_COMMENT arm_COMMENT.
  Proof. pose proof sim_arm_HCRC. unfold arm_COMMENT, name_like. sim_t2. Qed.
  Lemma sim_arm_NAME : sim2 eq arm_NAME arm_NAME.
  Proof. pose proof sim_arm_COMMENT. unfold arm_NAME, name_like. sim_t2. Qed.
  Lemma sim_arm_EXTRA : sim2 eq arm_EXTRA arm_EXTRA.
  Proof. ltac2:(KReplay.run1z (kr_t_InflatePad ()) [] "#$B$p%1p%2p%3p'2g02MSg02O7S10g02PKS11g005[S12Q11O1g02PkS13Q13O4g02RDS14g002FS15Q11Q12Q15O!s-%!sV%S\Q15Q15f0i201spB0120O2S16Q16Q15g02U0S17g00DTS18!sl$8g02VGS19Q18O1g00E4S1:g00ERS1;g00EoS1<g02W[S1=f0!sJ$FMS1>g00FkS1?Q!s%=g00GPS1@O1O1S1AO1!s$3S1BO2g00H5S1CO2O1Q17g01\7S1D!tj%Y5Q1DQ1Df0i211r!uK$1O2S1E!s>$7!u;%!s%$9!v#$Q1:Q1;!sc$03gS1Fg00KlS1Gg02ZIS1H!u:%2[bS1If1O1O2Q!s;%Q!s6%n010!s#$20000S1JQ!ti+!t;$1!t;-g02]=S1Kf!s2%^US1LQ1J!s3$_oS1MQ11g02aES1NO2S1O!t'1!ss$!s|&g02aeS1PQ1Dg02c9S1Qg02dUS1Rf0g00O6S1Sg00TiS1T!u$+8Q1FQ1GQ1Hf!tq$If3!uH'!s6,!uH3UO2O1!w>$PHS1Vg02f1S1W!sx%UO2O2!w,&!tf&gJS1X!yW%h^S1Yf0Q1SQ1TQ1I!tT43!tD%4!tT'!s6,!tT1!tQ%!zb&1pB!s:$4!s-'Q!vH01!vH,5!t;$6!s/'!zt%!xa'!t\&!wt&M!yW%j;S1ZO2S1[!s9,[S1\O2S1]!v83^!t_%S1_!tZ'S1`!s1$121O4Q!sX0!te$!z9/f0!y:-X!tr$!vJ$C!u_'S1aO1S1b!xf2k;S1cg02lTS1d!w;$Q13!v11S1eO4S1fg02mjS1g!t>$i222okn01122!u:,h!t:$2S1iO4S1j!tH'kQ1kg02oB!#3'&!~~,l!s9%!#3Y$f1f0O3S1mg017nS1n!s:$!sE$0!#3~&!y0$j!u9$8!{w-!wQ-<Q1=!z@%BO2!|O/D!sS$!}sD!yg,0!{=20!{=<o!}_>Q1K!zI%LQ1oO1Q!}@?Q!};$Q1QQ1R!{Q,!}#<5!}#25!th5p!{T%Q1VQ!|u'p!|u2!yG0!|kB6!|k26!|kd!{J+S1q!{M8iO4O4i232a1!sO$3Q14!xk'2!xh&!y/'!x{9!sA$!x{,S1r!x~`2!x~22!w<5s!x~B!sA$LQ1sO!x~p4!x~2!#5Q3S1t!x~5t!x~^5!x~25!x~m!x{6S1uQ1uQ1i!s%$r!ww'!#5b$!xz'!xr+!#5j%!xU[4!xU2!vk6v!xUB4!xU&v!xUq6!xU2!};4S1w!xU5w!xU^7!xU27!t@5x!xXryQ1yO4f0!~L$!x2%D!s%$2Q1Df1g01bTS1zf0O1O3i242r!tJ%4i252r!#31$5S1{!y/,E!s%$qQ1qg030X!sv'{f1f0O2Q1n!s5$z!#35$D!ym3!yQO6!yQ2!wg6|!yQB6O!yQ%|O!yQp8!yQ28!th5}!yQ5}!yQ^9!yQ29!#3$f!wU?w!vxJw!vx6S1~!v{W4!v{24!v{;20!v{4!s9$!v{T5!v{25!v{:S21!v~?S22!w%;!}S&5!}6$1!{q'!tq$!#6h0!{p9!s<$!#8n,!s6,!to33!#=,&24!wy;!uT$LQ23O!{s^x!{>5x!wAK2!zdSS25Q25Q1`Q1`Q24!zh'!#FE0!#I48!up07!up%1x!up^!xq'!z3/1!z3W!|H$If:!xB'!s6,!xB36!vMT7Q27!#8='1!vE0!s-'~Q1~Q22Q22!}}+!vtDLQ20!vY6S28Q28O4f0g032!xx$1g033NS29!ss0NQ1Ng00<cS2:!s?$NO2O5S2;i261bn0112601!s{%pB2126!u4/!#L?%2<!uL>!w~>6!w~56!w~,S2=O1S2>Q2>!x/K!yd$If;!x/'!s6,!v=3?!x/7S2@Q2@g034eQ2=Q2=!#=%-!u:%Q!#=$$!u?+!s6&O1Q!sy'!uD%!s>22Q1z!u{:?!u{5!sX$O1O3f0!uR$!s%:2:Q1F!#=q$2!s0$f0O3!s<&2!s<+2f2!s<'Q1Vf4Q1>Q1AO1S2AO2S2B!sO'Q2BQ2B!sg+6!sg+6f6!s<+8!s<+8f8!s<+:!s<+:f:!s<+<!s<+<f<!tQ,SQ1Tf>!w}0O!wm%S!w}'!s6,!#<84S2C!u$,CQ2CO3!v,%g036;g036[S2D!{T$7GQ!s0'g!sG%8E!v:&f1g038cQ1FO1O4g039A!s2$g039_g03:CS2E!s8':n!{B%g03;MS2Fg03;m!sw%<XS2G!tY$G!s7%=;S2H!t_$@O2S2Ig03=^!sG$!w4$JO3Q!sF&?Q1@O1O2S2KO3g03>AQ!sq-Q2IQ2KO3Q2JO3O4Q1NO7g03>hQ!tf&Q2FO2g03?Jf0f2!v{$8Q1\O2S2L!v=$8g03@<f0!xy%\O3dg03@h!tJ$Cf1O3O4i274__ff!~7$7i288__varmap!s8$8i295__wit!s5$9i2:4__x!#EQ$:i2;4__x!|Q%;!zT'!w^$1VQ1Vf0!uj$f!{B'Vf0!s2$2AO2O3pB112:!s+$;f0!x|0Q!xl%U!x|'!s6,!}{3MfAO2i2<7__arith!tu$<!tS0@!t>$!t-0P!sv%T!t-'!s6,!t-3N!u1+@Q!s3$!u2%!t/0A!xH&OQ2M!sU+A!s3%!sU1!{_$A!tY0R!tI%V!tY'!s6,!{_7PQ2P!su'fAfAO3S2QQ!s%+!{z&OQ2OO3!s:%g03AGS2RQ1Dg03AeS2Sg03C>S2TQ2TfJ!v;5Z!tP%^!t`'!s6,!v;3UO2S2VQ1!sx$]S2WfIQ2U!tx%XfHfGfFfEQ2TfD!v@&YfCfBO9Q2SQ!tM+U!vD&S2ZQ!s\/!sR&S2[Q2[g03D<S2\!tt$Di2=6ir_ret!yT$!#7J$FQ1D!s5%f0fCO1i2>1f!zX$>!t>$V!t+3O8S2]!sA$Z!sA7^Q2R!s|/Q2]Q2^!s%$\!{Q'!sA&i2?6ir_ou!t^%?S2_!s`1_f0fDO1!t\=O7S2`!tZ7O7S2aQ2RQ2_Q2`Q2a!s%$!tO$2_i2@5ir_in!t6$@S2b!sM$bf0Q2TfE!z;%!tD;O6S2c!tA4O6S2d!t>$bQ2cQ2d!s%$!t>%bi2A7ir_bits!t@$AS2e!sO$ef0fF!t8:O5S2f!t62O5S2g!t4$eQ2fQ2g!s%$!t4%ei2B7ir_hold!t4$BS2h!sO$hf0fG!t48O4S2i!t20O4S2j!t0$hQ2iQ2j!s%$!t0%hi2C7ir_lef!ww%CS2k!sO$kf0fH!t06O3S2l!t--O3S2m!t+$kQ2lQ2m!s%$!t+%ki2D6ir_p!x|&DS2n!sN$nf0fI!t'4O2S2o!t%+O2S2p!t#$nQ2oQ2p!s%$!t#%ni2E!v7$ave!t$$ES2q!sO$q!#?8$2WfJ!~$0[!}p%_!~$'!s6,!~$3rO2O1!tj1O1S2s!tg%O1S2t!td$qQ2s!s%$t!td'qi2F7ir_nex!uf%FS2u!sO$u!zE$Q2TfK!#3k$!t4%!t2-SQ2:Q2uQ2SO2O6!sx+!v:'Zf8O6O6!s@,n!tF$X!s%$:!s8$XO2!sI1kQ2pfHfH!#?g%H!sF3hQ2mfGfG!sF&G!sF3eQ2jfFf!#B8&F!sF3bQ2gfEfE!sF&E!sF3_!|>$Y!s%$!tq%Y!sI2!~w0afCfC!sr&C!sO3DQ2^fBfB!sF&B!sF%i2G2H8!vd$Gi2H2H7!s2$Hi2I2H6!s2$Ii2J2H5!s2$Ji2K2H!#RG$Ki2L2H3!s2$Li2M2H!#=Q$Mi2N2H!w`%Ni2O2H!#n}$Of0O1pB2!s0v!#Gw%2S!#GR%2S!s+'!s5&f8f7f6f5f4f3f2f1f0O9S2vO1S2w!#:R%HQ!s6%xg03DYS2y!s6&zg03F1S2{!s6&|g03GJS2}!s6&~g03HcS30!s6%31g03J<S32!s6&3g03KSS34!s6&5g03LkS36!s6&7O9S38O1Q1HQ!s-$2y!s-&{!s-&}!s-%30!s-%1VQ33!u'%34!sA&6!s-$O9S39O1S3:!}o0H!}_%L!}o'!s6,!}o23;!v#&SQ3:!#KX+39O1Q3;O2!tk&9!tk&9!tk&9!tk&!s-$2!s-&4!s-&6!s-$O9S3<!se&<!se&<!se&<!se&<!se&<!se&<!se&<O1!#={$!xA1Q1VQ2w!tf$S3=!u,&2w!u,&2x!u$&S3>Q2zQ2|Q2~Q31Q33Q35Q!w<%?!t`&?!t`&?!t`&?!t`&?!t`&?!t`&?!t`&?!uG%@O1!yR+!s3%y!s-&{!s-&}!s-%30!s-&2!s-$S3A!su$@!su&@!su%B!xr&B!sp&B!sp&B!sp&B!sp&B!xr&A!xr,B!sp&BO1O9O3e!{v&!#Po&!z$&C!xA-CO!xA'!#E:%W!s:-!#Pk+Q2vQ3>O2Q3=!#PO$ei2P3rq9!~0$Pi2Q3rq!#3E$Qi2R3rq!#3F$Ri2S3rq!#3G$Si2T3rq!#3H$Ti2U3rq!#3I$Ui2V3rq!#3J$Vi2W3rq!#3K$Wi2X3rq!#3L$X!}u7i2Y1in0112Y01019112F12E12D12C12B12A12@12?12=!sl$1O3!#VQ%2<g03NCS3D!#UXD9!|;%=!|K'!s6,!#Gx4!#UU/12Oi2Z2a!uS%Z!s+$3O:!s@'[2a!#5m$[!s@'Q2;!#Xm,1!#Xm1!#Xa%!$&%$!$2m,!~p$!$2S$_!s%$!#~_'mQ!#~N1!#kb,^!#[<&!#xH,I!#iY$!#g1%[Q!$&P2!#cf%3!sV,1!sV-!#s_C!sw5S3EQ3EO4f0Q29!s_0ZQ1Z!#Q8&ZO2O5!sG3\Q1\Q2LO5S3F!vS&0!#\B-f2f0O!z<%O!wF7!w@2!#nxU!#o^%O1S3GQ!#f6'!s2+!u`3H!#k&A!#f/%3HO!#n|gQ1zf3!tl%IQ!#t='!s2+!tl3J!#[y3!s9$!#cvRQ1zf4!tD%KQ!#lM'!s2+!|?B!#o+O25!#k:%e!xY4!#kM%O:Q!y2+!|_28!x\+!#bN$!|7$8f1!{%'!#bK,h!wn-f2Q1fQ!$1F%!$1@0!|&,!sh7hO4f1!#cX=b!s%$eQ1eQ3DQ1a!w7&!~S+!s\9cQ!$3G$!s-'!$3O+!s2/g03OY!sH,1Q2<f<!|#Kg03Q5!tK-O2!vo1!wB4!s`+!s@/i2\2a!xX%\!sF'!vD1g03RNS3LQ3LO4ei2]1H!wr$]o").
Qed.
  Lemma sim_arm_EXLEN : sim2 eq arm_EXLEN arm_EXLEN.
  Proof. pose proof sim_arm_EXTRA. unfold arm_EXLEN. sim_t2. Qed.
  Lemma sim_arm_OS : sim2 eq arm_OS arm_OS.
  Proof. pose proof sim_arm_EXLEN. unfold arm_OS. sim_t2. Qed.
  Lemma sim_arm_TIME : sim2 eq arm_TIME arm_TIME.
  Proof. pose proof sim_arm_OS. unfold arm_TIME. sim_t2. Qed.
  Lemma sim_arm_FLAGS : sim2 eq arm_FLAGS arm_FLAGS.
  Proof. pose proof sim_arm_TIME. unfold arm_FLAGS. sim_t2. Qed.
  Lemma sim_arm_BAD : sim2 eq arm_BAD arm_BAD.
  Proof. unfold arm_BAD. sim_t2. Qed.
  Lemma sim_arm_MEM : sim2 eq arm_MEM arm_MEM.
  Proof. unfold arm_MEM. sim_t2. Qed.
  Lemma sim_arm_SYNC : sim2 eq arm_SYNC arm_SYNC.
  Proof. unfold arm_SYNC. sim_t2. Qed.
  Lemma sim_arm_LENGTH : sim2 eq arm_LENGTH arm_LENGTH.
  Proof. pose proof sim_arm_DONE. unfold arm_LENGTH. sim_t2. Qed.
  Lemma sim_arm_CHECK : sim2 eq arm_CHECK arm_CHECK.
  Proof. ltac2:(KReplay.run1z (kr_t_InflatePad ()) [] "#$<np%1p%2p%3p'2g03Shg02O7S10g02PKS11g005[S12Q11O1g03UNS13Q13O4g02RDS14g002FS15Q11Q12Q15O!s-%!sV$2S\Q15Q15f0i201spB0120O2S16Q16Q15g02U0S17g00DTS18!sl$8g02VGS19Q18O1g00E4S1:g00ERS1;g03ViS1<f0!sB$H5S1=O2O1Q17!sd'3XBg00FMS1>g00FkS1?Q!s%-g00GPO1O1S1@O1!s$%S1AO1S1B!si$7g01\7S1C!tZ%Y5Q1CQ1Cf0i211r!u;$1O2S1D!s>$!tE+2aeS1EQ1Cg03Y[S1Ff0g00O6S1Gg00TiS1Hg03KSS1If!vm%F1S1Jf1O1O2O1O2!t$&1!tS%!uD+[6S1Kg01Z^S1Lg03\JS1Mf0g03]kS1Ng00PHS1Og03_=S1Pf0O1Q1GQ1HQ1If!v8$Jf!t-$O1S1Q!t9%i221c!t>$2!t>32gJS1R!wc$3`[S1Sf0Q1NQ!t/$b7S1T!t/13!t/%3!t/'U!uB-0!t&,5Q18!xb%!t9+!s%$9!yA&0X2S1VQ1:Q1;g00EoS1WQ!xT%Q1>Q1@O1S1XO2Q!x\%S1Y!sR%!tW,4!tW%4!tW'Z!sQ&O2!x@$37GS1[g003gS1\!tg$g01^RS1]g03cQS1^Q1[Q1\!w`$diS1_Q1\g03f>S1`g03gYS1af0!yD%bQ!x;$DYS1cg03hnS1d!sB'e!tb,!{t$Jf5!tb'fO2Q1fO4f0O3i231w!vE$3!tG-jCS1gg03kcS1hf1g03mFS1if1O1f0O3O1i245byte!|[%4S1j!}C$_oS1k!uJ$2aES1lO2S1mn010!s#$20000!xU/Q!zg$Q1Ff0Q1J!u0$2S1n!z@%S1oO1S1p!sW'\!zF%n`S1q!s4$!x>2!x5%8O1Q1VQ!w_,8!sR$!x?%2W[S1r!x<%!x/&sf1g0405S1tf1O1!tz3i!tc%!x-&!z['41NS1ug042eS1v!yu&k!zv%j;S1w!z8$000S1xO4S1y!sb/4IS1z!sX0[S1{O2S1|!s['}O4S1~!tZ1!{1&4S20i254hold!s9$5S21O4!s`&22!s1,3!s1$!sZ$!s9%!s-5S2!sI%1S25!s_,6O4S27Q1|!tO-100!|:1f0!uJ'1g02k;S28g045bS29!v-&3!t4,:Q1mi262okn01126!uJ'S2;!tN$6S2<O4S2=!u#%S2>Q2>g02oB!#7_&!#7Z'2?!s9%!#85$f!zM$S2@g017nS2A!s:$!sE$!z#%!#8R$Q2=!t|$!#8$%!y?,!y9%<!#4N$!#7g$!up72<O4O4i272a1!tX$7Q14!su'2!sr&!t9&!t,71!z/,2B!t07S2CQ2CQ2<!s%$B!w1'!w:%!t/'!t#+f0!sj9DQ2DO4f0!tk$1!sb'1O!ts-BQ1BQ26Q26g047:Q1A!wt&!u7&!vo'E!sj$C!sj$C!s%$2Q1Cf1g01bTS2F!{}$3i282r!#6c$8i292r!v<%9S2G!tA,DQ1DQ25Q25g030X!sv&2G!t9$2Q2A!s5$F!vC%C!uk224!#338UO2S2H!#:I6Q1KQ1LQ1M!#9#&Q!#:'&Z!#8b,!#9f1Q1R!yK$!#9\'Q!#9W&f!#9?V!#400!#7,&6O1Q1Jf6!#7,%2I!#8i-!#6{&!sr$]Q!#8U+Q1_Q1\Q1b!sl$!#7|,7!su%7!su'JO2Q2J!#7|$!#7w&jO4Q!#7#3!~xG!sH&9!ya>!wT-Q!#>t&S2KO1S2LQ2L!wZIU!wZWZ!wZef!wBX2IO2Q2I!w&hS2MQ2Mg034eS2NQ2KQ2K!|z/Q1FQ!|v%!vD$Q2FQ2HO1O3f0!tb$!s%9g00<cS2O!|b%Q1Fg03Aef8f7f6f5f4f3f2!}/$9S2P!yb,D!yb%D!#;2&O1O2i2:3rq9!u<$:i2;3rq8!s3$;i2<3rq7!s3$<i2=3rq6!s3$=i2>3rq5!s3$>i2?3rq!u}%?i2@3rq!vS%@i2A3rq!x/%Ai2B3rq!#3@$B!tx7i2C1ii2D7ir_nexti2E7ir_havei2F6ir_puti2G7ir_lefti2H!sF$oldi2I7ir_bitsi2J5ir_ini2K6ir_outi2L6ir_retn0112C00019012D12E12F12G12H12I12J12K12L!{K%O3!y?$1Q!#5|%!|,9!{X;!#3W-2S2QO1S2RQ2R!{aH2I!{ad2J!#3}`!uS$Jf8!#3}&SO2Q2S!{y`S2TQ2Tg048VS2UQ2QQ2Q!v\$L!vm$LQ1Mg01a@S2V!vb%!vo&Q!s6%!v6-Q2V!w:6!sD'!|L%g02@5S2W!|B&!s/+!s%22OQ1L!sv%g049lS2Xf:f9!z_6;S2Y!tb-YO!#K^,K!vL%K!|g/!|k%M4cq1!{\%Mi2N4cq1!#@t$Ni2O3c!}/&Oi2P3c!}/&Pi2Q3c!}/&Qi2R3c!}/&Ri2S3c!}/&Si2T3c!}/&Ti2U3c!}/&Ui2V3c!}/&Vi2W3c!}/&W!uR;i2X8ic_in!|r$Y:ic!}:$!|V$Z;ic_avail!s5$[9ic_outbufi2\;!sP'!|w$]<!sQ+!s6$^;ic_tota!sa%_<!s5+!sE$`8ic_adleri2a<ic_data_typei2b6ic_msg!}j,;112X12Y12Z12[12\12]12^12_12`12a12b!|}%!}pI!}2;S!}2/S2ZO1S2[Q2[!#9vV!y6'9!y6%9!y-%!}Pa:!sr%:!}P'\O2Q2\!}PXS2]Q2]g03NCS2^Q2Z!tV&!vX+5!vX'5!vX/6!uuS;!u%%;!uug<!sr%<!uu'_O2Q2_!uuPS2`Q2`Q!#K&'2@Q!#Jq1!#H],!uZK>!tf%>!tf'a!#J%'b!u`Z?!sx%?!sx'cO2Q2cO4S2d!uc,S2e!uf>!u5<!u2%W!#M''!#X;,2fQ!u%62e!s4,gQ1hf3Q1if3!#V#&!t[$4S2g!tX;!wB&7!}G>!tp<1!tp3h!wC3=!vI%=!yw2S2i!#C~OaO2Q2a!yb1!uk02Q1if2!uk1!uh6S2jQ2jQ23!s%$i!wF'!#Qb/1!#Sj2!y5S@!uj%@!y5'kO2Q2kO4S2l!u6<4Q1if4!u6FmQ2m!#Pr'!th-2!s4'O!#S|,e!s%$gQ2gg04;E!sW,]Q2d!tV']!s%$2!uM3`Q1ag01e=S2n!#=|$O1!uW$cQ1dQ!s:-!uV+Q2l!#GD$5!#>{&C!s~:Q2ng02>_S2of3!#RQ&pO1S2q!t52!s6&!vy'F!vy%F!vy'rO2Q2rO4!t'1p!sk2!s6%!sS+O3i2c3w_rpB112cf0Q!#?sC!#J6+!uC8Q2ofIQ2Xf<f;!#=_4O;!uW%sO1S2t!tj2t!uW1!t&$Jf\!uW'uO2Q2u!uW3s!sk2!s6%!sS+!#KjAQ2O!u>9ofZQ2XfMfLfKfJfIfHfGfFfEfDfCO;Q2PO3S2v!tJ2v!u71m!u7%m!u7'wO2Q2wO4!#=N%!#I9$K!s+$J!s+$I!s+$!#VI$G!s+$F!s+$E!s+$D!#KW6!#?`%10191!#JLB!#iU$!#?f$a!s+$`!s+$_!s+$^!s+$]!s+$\!s+$[!s+$Z!s+$Y!s+$!#EM;!tU,!#A7Ei2d3w_!t\%di2e3w_!#f:$e!su&3!su,3112e12d!u4'3O!#35,!s-'!zJ+!sd%Q2A!s7,!sL,!#500gQ1hf6Q1if6!#3q&!s;32O3S2xO1!#8e21!#8e/!s-$!#m4$4<]f0Q2x!#Bw+yO1S2zQ2!#e;$KQ1Lg04>9S2{f0Q1hf7Q1if7O1f3O3!#Vy+!#A/&|Q2|Q2^Q2yO!#A&,2UQ1LQ!sh'9Q1if9O1f5!sh,S2}Q2}!#K}/2{!#Kh%Q1hf:Q1if:O1f6O3S2~!#Kr$!sw$2~O!#Ka%Q!#K\L2{Q2YQ1hfOQ1ifOO1fKO3O!#Ew+M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!z0B001;0!#HAKi2f2H!#LI$fi2g2a!#L;$g!s+$7O:f2f0O6!sF'h2a!#LN$h!sF'g033NS3!y`1lQ1l!v'$1Q1lO2O5S31i2i1b!tq$i01!#dB$pB212i!x5,!#?J<pQ1pQ22!s%$NQ1o!s%$!#Z+8J!s0&O1!#Z5$1n!#Z5CQ!#Z0,Q2P!sj$P!#4Q$!wv&:!s+$!#j,$<!s+$!#j'$>!s+$?!s+$@!s+$A!s+$B!#4G=!#WmX\!v6'\!v6/qQ1qQ21Q21g04?V!uH'2Q1\!~W-\f1!s=$!#f:00!#M,3!#qZ?sf3Q1tf3!#q<AyQ!#p%:!#3:/!#KhA!tXB2Q1tf2!tXZS32Q32!#JeI!tWB5Q1tf5!tWT!s~22f!#ue4Q1r!#o^,!t7>2!t7?!w:,VQ!#HM+!t411!t4,4Q1tf4!t47!$#f'!sd$!#oc?!tU6S33Q33!#ocAuQ!#wS$!s-'xQ1xg04@nQ!#wk'!{t$3!tI1wQ1w!}w$8Q1wO2O!#Y\$fi2j3a!#Z`%j!u{%O:!tL>z!s%$}Q1}g04BH!t=<{Q1{!t='{!#51$!w&%f!t91!#5@,0!#5@&!#6J0k3a!#\B%k!s['!sG1l2a!#\U$l!sF'!t7-g!s:6h!sn9m2a!s2%m!sZ1i2n2a!vM%n!s@3o2a!uM%o!s@3p2a!#Kk$p!s@'!#T%;!#nB,!#D/%Q2F!zo$!#7N&!s2$!#6f,1!xW&!#nXC!sv-3!sv-3!sv,O!#nwS!sz-4!sz-4!sz6!#sr`Q2Ff5!t0-5!t0'!#YY_Q2Ff6!s|-6!s|'S35O2Q35!#YcA1!#t'I!u],2LQ2MO4O4e!z//!s+$!#?+$9!yM,q2a!{S%q!yM+34!#>M88!yd+!#:b,8f!vx%!#~w0;!w1-f2Q2:!uI%!$$S,!#5X+!sc62;O4f1!#FC<28Q29!s--1!$%o+!s2/g03OY!sH,1Q2Ef9!v'-!ui-1!ui&!tl&!vV4!sQ+!}y1r2a!z7%r!sq+!uC0g04CdS36Q36O4ei2s1H!vl$so").
Qed.
  Lemma sim_arm_COPY : sim2 eq arm_COPY arm_COPY.
  Proof. ltac2:(KReplay.run1z (kr_t_InflatePad ()) [] "#$qCp%1p%2p%3p%4p'2g02RDS10g002FS11g02PKS12g005[S13Q11O1Q13Q12O1g02S\Q11Q11f0i201spB0120O2S14Q14Q11g00DTS15g02VGS16!s^&0E4S17g00ERS18g02[bS19f0!sB$H5S1:O!t-%U0S1;g01\7S1<Q12g02Y5Q1<Q1<f0i211r!tA$1O2S1=!s>$5Q!t4&Q18Q15g003gS1>g00KlS1?g03F1S1@f0O1!sS$>Q1?g02ZIS1A!s;%9f1O1O2Q!s60n010!s#$20000S1BO2Q!sl'B!sC1Q1:O2g02mjS1C!tY&;Q12!u5$3[6S1Dg01Z^S1Eg029?S1Ff0g04E>S1GQ1>g03f>S1H!v,%3DYS1If1O1g04FRS1J!s>%2f1S1Kf1!u=-Q1@!s62A!s6%9f2!uH'!s6,!uH3L!uH%!sG$L!sC1O6O2i221c!w3$!uG$2!uJ-2aeS1MQ1<g04GlS1Ng04IGS1Og02c9S1Pg02dUS1Qf0g00O6S1Rg00TiS1S!w'+!u9-2!u92!s6$9f3!u9'!s6,!u93T!u9%!sG$T!sC3UO!u{$g00PHS1VQ1K!tH%UO2O2Q1RQ1S!x@+!sR&Q1VQ1I!sM-!z'&1!um%gJS1W!{K$2h^S1Xf0!sm'9!uK43!uK2!s6$9f4!uK'!s6,!u-3Y!uK%!sG$Y!w^2!tt$!}'&1pB!s:$4!s-'!sR01!u1&4g02k;S1Zg04JcS1[!t?0100S1\!sw%S1]Q1]g02oB!~B'!~='!s6%!~e$1f1f0O3g017nS1^!s7$!v1%O7S1_!y9$!#34$Q1\!}T07!}W$!zI$!|@$O!|5%<!sY$!~&8!vl,!v|1!}^+3!}n2!y96`!}n-`!}n6Q!}i3Q1DQ1EQ1Ff0Q!}U$Q!}P%Q!}K%Q!}F%Q!}AM4!}A2!xa6a!}A-a!}A5!}<7Q!}7$Q1NQ1OQ1PQ1Q!zL,!|qL5!|q25!ti5b!|q-b!sC3c!|E-!|l&c!|l6c!|l5c!|l2Q!|g$Q!|bX6!|b26!u<5d!|b-d!|bcS1eO4Q1ZQ!|[5O4i232a!sO%3!{Z,!u[$!{Z&5!s%$!|81!{_+f0!{{d4!{{2!z-6f!{{-f!{{~!{{=5!{{2!z86g!{{-g!sC3h!{~~!yh-!s6,!tO3i!{~-i!sC3j!{~5j!{~6j!{~5j!{~n7!{~27!u<5k!{~-k!sC3l!#9eV!{~9S1mQ1mO4f0Q10!{E'<!s%$3Q1<f1g01bTS1nf0O1O3i242r!tG%4i252r!t,%5S1o!|B,=!s%$eQ1eg030X!sv'of1f0O2Q1^!s5$n!yW%<!}$<!|dJ6!|d2!y%6p!|d-p!|d~!|d=7!|d2!x`6q!|d-q!#5`1!|a~f8!|a28!ti5r!|a-r!sC3s!|a5s!|a6s!|a5s!|an9!|a29!u<5t!|a-t!w#2!|^N!z`3j!yYU!tQ$!yY+!s4$l!xR,S1uO1S1v!xX]4!vB2!s6$!xX-!s6,!vB3w!vB%!sG$w!sC3x!xX5x!xX6x!xX5x!xXW5!u<2!s6$!xX-!s6,!tw3y!u<%!sG$y!sC3z!x[?S1{!x^3!sA$125!x[$h!x[$S1|!th$!#>l@!y#N!w6$!y#&!v{$4O1g00FMg00FkS1}Q1}g00GPS1~O1O1O1S20O2S2!vz$!~|]z!x@5z!x@6z!x@5z!x@W6!x@2!s6$9f:!x@'!s6,!w{22!tb$!sg%22!sC33!x@@24!}x>!wn^!wk$!wE&S25!wH+!t>5O4f0g03Q5!yB-O2Q10!t?'!yU'!s-'!#3@HV!#3C&!#Oo$!#3H-2!vh$vQ1{Q1{g048VQ26Q1u!s~$E!t7$EQ1Fg01a@S27!sv%!t9&Q!s6%!ug/!s9,!z/+Q27Q25O1O3f0g02@5S28!sf$>Q!s/+!s%3^g04L9S29Q1>!t?'f7Q1IfIO1f:Q1KfIO!yH1!s61A!s6%9fM!yH'!s6,!y'3:!yH%IO1Q2:!sC3;O6Q!tU+3Q1Eg049lS2<g04MIS2=f;!w$$f:!v{$S2>f9f0f7f6f5f4f3f2f1O;Q2<Q!sQ&2>f9!uG&8Q1IfJO1f;Q1KfJ!uG2!s61A!s6%9fN!uG'!s6,!u&3?!uG%JO1Q2?!#:]16!ti3O3i261p!x}$6g00<cS2@Q1>f!uD$A!uk$>f0f0O3S2BQ!sB%2O2S2C!sB&2f2O3S2D!sB&4O!zf%>f4f4O3!s<&!{a$!yf%>f6f6O3S2F!sB&8O2S2G!sB&8f8O3S2H!sB&:!st+:f:!st+<!s<+<f<!s<%!yB1>Q1IfPO1fAQ1KfP!vy2!s61A!s6%9fT!vy'!s6,!vy3I!vy%PO1Q2I!sC3JO6S2K!ti%!t]'2KQ2K!u-+@!u-+@f@!s<'Q1VfB!yT&L!sG'Q2LQ2L!uQ&8Q2=fD!tl%3!s5,!s<'3!s<,E!s<%E!s<'!t+%E!t+&MQ2M!s>'fEfEO3S2N!t|/!v[%EQ1IfWO1fHQ1KfW!v[2!s61A!s6%9f[!v['!s6,!v>3O!v[%WO1Q2O!zV3S2PQ2PO3Q2N!s%7@Q1E!|T&PO1g03C>S2QfO!uP$fN!u0&MQ1If_O1fPQ1Kf_!u02!s61A!s6%9fc!u0'!s6,!u03R!u0%_O1Q2R!|`4LfKfJfIfHfGfFO;O2i272H9!|a$7i282H8!s2$8i292H7!s2$9i2:2H6!s2$:i2;2H!#8f$;i2<2H!#?/$<i2=2H3!s2$=i2>2H!#7\$>i2?2H!#Mf$?i2@2H!#`t$@i2A1H!s1$Af0O1pB2!s0~!s0/!#7H1Q2=f:O!#9o&I!#9o%S2SQ2;O6g04Nb!#7t52;O5O6!#6d$Q2<Q1J!s+,2=!s/%f:f9f8!#4r0f0O;S2TO1S2UO1g04P?S2VQ!s8%Wg04Q[S2X!s6&YQ1H!s1&Zg04S8S2[!s6&\g04TUS2]!s6&^g04V3S2_!s6&`g03_=S2a!s6&bg04WPS2c!s6&dg04XjS2e!s6&fg04ZHS2g!s6&hO;S2i!v5%2W!#<z$2XQ!s9%H!s-%2[!s-&]!s-&_!s-&a!s-&c!s-&e!s-&g!s-$O;S2jO1S2kQ2VQ2jO1!t$$jO!#=C-!s4$!wf&kQ!wS&!t@$j!t@&j!t@&j!t@&j!t@&j!t@&j!t@&jO!#:r%!wc1Q2U!uO$Y!tC&2Z!t>+U!xS-6S2lQ2\Q2^Q2`Q2bQ2dQ2fQ!v>%m!#>{$VQ2mO1S2n!u>$m!v@&mO!v@%m!t~&m!t~&m!t~&m!t~&m!t~&m!t~&m!v@%o!wB&n!wB,o!t$&o!t$&o!t$&o!t$&o!t$&o!t$&o!t$&o!t$&oO1O;O3e!zt&1FQ27!x]&p!wA-p!wA,1J!s5%!wF&!#AV$1FQ2TQ2!#ZL$3ei2B4cq1!~@%Bi2C4cq1!~B%Ci2D3cq!#3c$Di2E3cq!#3d$Ei2F3cq!#3e$Fi2G3cq!#3f$Gi2H3cq!#3g$Hi2I3cq!#3h$Ii2J3cq!#3i$Ji2K3cq!#3j$Ki2L3cq!tQ%L!},;i2M1ii2N8ic_inputi2O:ic_next_ini2P;ic_avail!s5$Q9ic_outbufi2R;!sP'outi2S<!sQ+!s6$T;ic_tota!sa%U<!s5+!sE$V8ic_adleri2W<ic_data_typei2X6ic_msgn0112M0101;112N12O12P12Q12R12S12T12U12V12W12X!u`$2O3!#H9-!#p7$S2q!#HQ=!#MQB!#K;&!#MQ,!s9$!#MQ1!sM0I!sM-!tf$1S2rO1S2sQ2s!#MZJ7!#;51!s6$9f;!#;5&!s6,!#;52!#XN%7O1Q2!#XN1S2u!#MZ6S2vQ2vg034eQ2rQ2r!#aQ-!v</Q!#aV$!vA+!s6&O1Q!t#'!vF%!s>2!vK,!sW:I!sW5n!w\@u!w\5u!w\6u!w\5!sM$!#L>$!v{$!s%:2AQ2BQ2CQ!#G@&Q1Vf4!#;P%wO!#Cn'wQ2wO3Q2EQ2FQ2GQ!#Fy&!tW%f:!xB0M!xB2!s6$9fQ!xB'!s6,!w}3x!xB%MO1Q2x!#@Q12O1S2y!ta,yQ2y!#Et-<!tR0N!tR2!s6$9fR!tR'!s6,!tR3z!tR%NO1Q2z!tR3S2{!tP,{Q2{!tP,!v#$>!tS0O!tS2!s6$9fS!tS'!s6,!tS3|!tS%OO1Q2|!v#7}!tU,}Q2}O!#Gl$>g036;g036[S2~O1g037GQ!s0'g!sG%8EQ!#M4$f1g038cQ1>O1O4g039A!s2$g039_g03:CS30!s8':n!#3b$g03;MS31g03;m!sw%<XS32Q1>Q!s+$g03=;S3!t_%~O2S34g03=^!tz$0O2S35O3Q!sF&}Q1~O1O2S36O3g03>AQ!sq-Q34Q36O3Q35O3O4g02aEO7g03>hQ!th&Q31O2g03?Jf0f2!wR$5g02j[S37!vA&5g03@<f0f2O2Q37O3dg03@h!tN$:f1O3O4i2Y4__ffpB212Yi2Z8__varmap!s8$Zi2[5__wit!s5$[i2\4__x!#9n$\i2]4__x!#3s$]!wN%!#LE'Q1Vf0!#Iv$!}X'Vf0!s2$20O2O3pB112\!s+$]f0!yU0Q!yU2!s6$9fU!yU'!s6,!yU238!yU%QO1Q38!sC39fAO2i2^7__arith!uJ$^!u$0@!#?c%J!u%+@!s3%!u&%!sR0A!xD&:Q39!sU+A!s3%!sU1!|0$A!uY0R!uY2!s6$9fV!uY'!s6,!u<3;!uY%RO1Q3;!|063<Q3<!#Pn-!tG1S!tG2!s6$9fW!tG'!s6,!tG3=!tG%SO1Q3=!~~43>Q3>!ui@T!tH2!s6$9fX!tH'!s6,!tH3!#Y%%TO1Q3?!ui7@Q3@!#SA'AfAO3S3AQ3!#Xn%Q3:Q3:O3Q!s:$g03AGS3BQ1<g03AeS3CQ2QQ2QfJ!#_h%!u&-Z!u&2!s6$9f^!u&'!s6,!u&3D!u&%ZO1Q3D!sC3EO2S3FQ1Rg03C]S3GfIQ3E!uB%HQ2QfH!s5$S3IQ1RQ3GfG!sE+JfFfEQ2QfD!z=&KfCfBO9Q!u=-3E!zA&S3LQ3HQ3IQ!s^&!sT'S3MQ3Mg03D<S3N!uV$<i2_6ir_ret!}K$_Q1<!s?%!s5%f0fCO1i2`1f!~O$`Q3CQ3F!t-5O8S3O!sC$L!sC9PQ3B!t$/Q3OQ3P!s%$!tY%!sA,i2a6ir_ou!tb%aS3Q!s`1Qf0fDO1!t`?O7S3R!t^9O7S3SQ3BQ3QQ3RQ3S!s%$!tS$3Qi2b5ir_in!t:$bS3T!sM$Tf0Q2Q!#ZT%!tH>O6S3U!tE6O6S3V!tB$TQ3UQ3V!s%$!tB%Ti2c7ir_bits!tD$cS3W!sO$Wf0fF!t<<O5S3X!t:4O5S3Y!t8$WQ3XQ3Y!s%$!t8%Wi2d7ir_hold!t8$dS3Z!sO$Zf0fG!t8:O4S3[!t62O4S3\!t4$ZQ3[Q3\!s%$!t4%Zi2e7ir_lef!x/%eS3]!sO$]!#Cy$3GfH!}#0[!}#2!s6$9f_!}#'!s6,!|b3^!}#%[O1Q3^!sC3_O2O1!uK7O3S3`!uH/O3S3a!uE$]Q3`Q3a!s%$!uE%]i2f6ir_p!zM&fS3b!sN$b!y&%IQ!t7%!t52O2S3c!t2+O2S3d!t/$bQ3cQ3d!s%$!t/%bi2g!w\$ave!t0$gS3e!sO$e!vN+JQ!uD7O1S3f!t2%O1S3g!t/$eQ3f!s%$g!t/'ei2h7ir_nex!u9%hS3h!sO$h!u9$Q2QfK!#5]$!uA4CQ2@Q3hQ3CO2O6!sx+!u]'Lf8O6O6!s@,b!tF$HQ3!#GY&3HO2!sI1]!ur$IQ3I!sI'I!sI3Z!wF$JQ3J!sI'J!sI3WQ3\fFf!#i#&F!sF3TQ3YfEfE!sF&E!sF3Q!}8$KQ3K!t1'K!sI2!#3y/SfCfC!sr&C!sO3<Q3PfBf!#kQ&B!sF%!vd$!#Ul$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$!#aH~!#O`$3CQ1K!s+-V!s58!#VY59S3iO1S3j!#;x%AQ!s6%kQ1I!s1&lQ1@!s1&mg03GJS3n!s6&og03HcS3p!s6&qg03J<S3r!s6&sg03KSS3t!s6&ug03LkS3v!s6&wO9S3xO1!tF$!s-$I!s-&@!s-%3n!s-&p!s>&VQ3s!{<&t!sA&v!s-$O9S3yO1S3z!#44/H!#441!s6$9fL!#44&!s6,!#3o2{!#44$HO1Q3{!sC3|!vJ&CQ3z!#Sj+3yO1Q3|O2!u@&!t^$}!uC$!s1$~!uF$y!uF&!s-$r!s-&t!s-&v!s-$O9S4!#yV$Q!s-%@!s-%3n!s-&p!s-&r!s-&t!s-&v!s-$O9S41!vt%!s-%I!s-&!tw$3~!tr'3n!s>%3p!s-&r!s-&t!s-&v!s-$O9S42!su&2!wK&}!sj$!tg$!sp'2!sp&2!sp&2!sp&2!sp&2O1!#@k$!zb9!s;'3j!t%$S43!w$'j!u/'k!u/&S44Q3lQ3mQ3oQ3qQ3sQ3uQ!yd$45!uf&5!vU&5!tl&5!tl&5!tl&5!tl&5!tl&5!u^%6!u^&6!sm&6!vU,m!tL+7!sx$6!sx&6!sx&6!sx&6!sx&6!sx%8!sx&8!vX&l!uU&9!tm$8!tm&8!ss&8!ss&8!ss&8!ss&8!ss%:O!$#C&AQ!s3$1I!s-&@!s-%3n!s-&p!s-&r!s-$S4;!su$:!su&:!su%<!tj&<!sp&<!sp&<!sp&<!sp&!s>$VQ4;!}1+!sA%v!s-$O9!#ep&!#\q2!~E%4=!|1,4=O!|1'O!#\q&!s:,!#\m,!sO5I!sO1!#\e/Q3iQ44O2Q43O2Q47O2Q49O!#fd&i3r!#fH%ii2j3r!#fH%ji2k3r!#fH%ki2l3r!#fH%li2m3r!#fH%mi2n3r!#fH%ni2o3r!#fH%oi2p3r!#fH%pi2q3r!#fH%q!#6i6!#dU+9112h12g12f12e12d12c12b12a12_!sg$1!#dO'2qg03NC!#bfD9!s60A!s6%9f=!#5A&!s6,!#4|14>!#5A$9O1Q4>!#NT4!#bc/12Ai2r2a!ux%!$aY$3O:!s@'s2a!#j_$s!s@'i2t1b!uq$t01!s{$!#:Y$t!$DUJ!$E/%O1S4?!uW/!s>-@Q!$LV'!s2+!u[3AO2Q4?Q4A!s?1!$>&SQ1nf2!$0\$!$3>&!s9-!u,1!s;$S4B!u,3!s>&CQ!$Fl'!s2+!u,3DO2Q4BQ4!#Q01!$DogQ1nf3!tY%E!tq3!s>&FQ!$Fj'!s2+!tq3GO2Q4EQ4G!s?3HO!#fz2!s9$!#fz1!sM0I!sM-!{o&!$:'JQ1nf4!u+%I!uD3!s>&JQ!$Ak'!s2+!u'3KO2Q4IQ4K!{oB!$E#J|!$:-O2!yn/!s4%j!xZ^l!wH4!s9$!$>M2l!wH4!sM%!wHHx!v9OO4ef2f0!#Go%A!s+$!$Bm%O:g03OY!$R1&!#36&100!#36$!s^/i2u2a!tA%u!#3o&!#3V0g04[`S4LQ4LO4eo").
Qed.
  Lemma sim_arm_COPY_ : sim2 eq arm_COPY_ arm_COPY_.
  Proof. pose proof sim_arm_COPY. unfold arm_COPY_. sim_t2. Qed.
  Lemma sim_arm_STORED : sim2 eq (arm_STORED iv flush) (arm_STORED iv flush).
  Proof. pose proof sim_arm_COPY_. unfold arm_STORED. sim_t2. Qed.
  Lemma sim_arm_TYPEDO : sim2 eq (arm_TYPEDO iv flush) (arm_TYPEDO iv flush).
  Proof. ltac2:(KReplay.run1z (kr_t_InflatePad ()) [] "##O5p%1p%2p'2g02RDS10g002FS11g02PKS12g005[S13Q11O1Q13Q12O1g02S\Q11Q11f0i201spB0120O2S14Q14Q11g00DTS15g02VGS16!s^&0E4S17g00ERS18g04]9S19f0!sB$H5S1:O!t-%U0S1;Q12Q12g04^RS1<!s1$2k;S1=g04_kS1>O1pB0000S1?O4S1@Q!sZ,3XBg00FMS1Ag00KGg00GPS1BO1O1S1CO1S1D!sR$;g003gS1E!t9%aBS1FQ1AQ!sQ'GQ1E!s~-2gJS1H!uX$4bWS1If0f1O2!uw&1!sy%!u/+d2S1J!st/K!sG'E!s/$FQ!tm$Fk!sG+LO1S1M!tB'5!sL$5Q16Q15O1Q18f0Q1:O!t3+5Q!v+$eKS1N!tL$g02_oS1OQ!wB$j[S1PO2S1Q!vG'RO4S1S!sz5!tq&!t#/Hg04fcS1T!uM0!t@&h?S1U!s?&!sr+g00X2g04iUp,2iv!t'$p,5flushg04k5O2O2S1V!sr-JQ!ui%W!u2%mj!so$!t|'XO4S1YQ1Qn010!s#$20000!sE'ZO4!s1'[O4S1\!uN5L!vJ4lHS1]O1Q!v%%^!sD+g041NS1_g04m_S1`!sI+a!tK1!s4>1!t3$!tQ%2O1f0Q1WQ1O!uQ%aES1bO2S1ci214goonn01121!sp'S1d!y\$1S1eO4S1fi221t!s9$2S1g!ua,h!s1,iO4S1ji231v!sO$3S1k!sD,lO4S1m!tp1S1n!zj%S1oQ1og02oB!~%'!}|'!s6%!~L$1f1f0O3g017nS1p!s7$!{c$2O7S1q!vX$!~s%Q1n!uq-Q17Q18Q19f!s3$!~5$Q1@Q!t]3O4i242a1!tI$4!s\,1!s\-!vq%!t:1!w&0!s}5S1rQ1rO4f0Q10!}D%!sb,!s-'<!s%$?Q1?g04oA!sM/!ul%S1sg03OYS1tQ1>O1i251H!tx$5i262a!vO%6!u2%O:!t9>D!s%$lQ1lg047:Q1C!|I&2Q1s!s^$E!s^'E!s^/G!s%$kQ1kg050]S1u!#3S+!sZ$E!sZ%!t~'vQ1p!s5$!s@$!vQ1j!#4G'Q1H!xN$If0f3!#4j-iO4!yT$!wQ$!uC<!sc,2!sc'S1wO1S1xQ1xQ1iQ1ig03NCS1yQ1w!u`3!s{9K!s%$hQ1hg0525S1z!u`/!vHEM!s%$g!s%$uQ1L!v>,!v2?f!#6d:2!#6d%S!s>5!#6$&S1{Q!#3x32!#3x%^Q!#3=Pe!w@25!tu'5!u[/!t90!|/%S1|!tt51!#7v-\!sC5!tqVS1}Q1}Q1e!s%$|!}L-5!tv,!t6+f0!tc53!tc?3!tc$S1~!tfT20Q20!~H/5!ys0!t-$=Q!#;d$!s-'R!s%$t!s4&!ys&g033NS21!uH0PQ1Pg00<cS2!t%%PO2O5S23!~e'72a7!s2$!s+%4S!~h%{!v?F!uz34!w_JS25Q25!uiBHQ!#=N$!s-'[!s%$yQ!#=d'!}F/!vQ9U!s-/Z!s%$tQ!#>3'!sf%V!u^F!#=V4S26Q26!u8BW!s%$X!s%$z!#>d$27!wt/Q5!tB-!#48%5i282a9!s2$8!#7?'23i291bn01129!tS'pB2129!s\':2a!sV%:!s\'!s@%!xJ/O:Q1~!ugF!x/5S28Q28!zdE]!s-/!zd+]O1Q!#9W-!sb6_Q!#@?$!s-'RQ1Rg04@n!s6%24O:!ut&1!ut/!s:-101!s:40!s:'!uk'3Q15!#9b$Q1p!s2$!v&'!#6S,d!v,'2O1f2!x4$c!#@y0!#5A+!sc7dO4f1Q27Q21!sA0bQ1bQ2!xn%bO2O5!x>1f2f0O6!w|7!s@/i2;2a!s2%;!xX1i2<2a!s`%<!s@3=2a!u%%=!sz9>2a!~p%>!s`1!s+$!#>_'!vx7!sn1?2a!{-%?!sZ'!v>1g053Qp,2iv!#G}&O2S29Q29O4eo").
Qed.
  Lemma sim_arm_TYPE : sim2 eq (arm_TYPE iv flush) (arm_TYPE iv flush).
  Proof. pose proof sim_arm_TYPEDO. unfold arm_TYPE. sim_t2. Qed.
  Lemma sim_arm_DICT : sim2 eq (arm_DICT iv flush) (arm_DICT iv flush).
  Proof.
    pose proof sim_arm_TYPE. unfold arm_DICT.
    eapply (sim_bind eq); [apply sim_gs | intros s1 s2 <-].
    destruct (is_havedict s1 =? 0).
    - (* [14] the need-dictionary return: the padded total_in is the plain one plus the padded ir_in's 4 *)
      intros [s [? ? ? ? ? ? ? ? ? ? ?] [? ? ? ? ? ? ? ? ?]].
      split; [reflexivity|]. right. split; reflexivity.
    - sim_t2.
  Qed.
  Lemma sim_arm_DICTID : sim2 eq (arm_DICTID iv flush) (arm_DICTID iv flush).
  Proof. pose proof sim_arm_DICT. unfold arm_DICTID. sim_t2. Qed.
  Lemma sim_arm_HEAD : sim2 eq (arm_HEAD iv) (arm_HEAD iv).
  Proof. ltac2:(KReplay.run1z (kr_t_InflatePad ()) [] "#$%lp%1p%2p'2g02RDS10g002FS11g02PKS12g005[S13Q11O1Q13Q12O1g02S\Q11Q11f0i201spB0120O2S14Q14Q11g00DTS15g02VGS16!s^&0ERS17g03ViS18f0!s:$H5S19O2g02k;S1:g054lS1;!t6$U0S1<Q12Q12g03XBg00FMS1=g00FkS1>Q!s%'g00GPS1?O1O1S1@O1S1AO1S1BO1S1CO1S1D!sm$<g003gS1E!sx%n`S1FQ1EQ15Q!tt,X2S1Gg00E4S1HQ17g00EoS1IQ18f2O1Q1=!tC$!t;&JO2Q19O!s?$7f0Q!tl$KGS1KQ!s%0!t{+!s5+KQ1AO1!s$;S1LO2S1MO2Q!uz'!tu-!te$56DS1N!tb%9O2S1Og02gJS1P!wJ$57^S1Q!ta$!tV-?!t,'RO1S1SO2!x+%S1TO1S1Ug02_o!v<$2aES1VO2S1Wn010!s#$20000!vh%!ta'!t:%4<]S1Xf0g059:!sz,YO1S1Z!sW/g05:WS1[!u+%!s>/44IS1\!s4$:g05;lS1]O1pB0000S1^O4!s1'_!s1'!s9,`O4!sp$!xF%4aBS1a!um$!xt$bO1S1c!xV35=CS1dQ17Q!xI%3!xI&?O1!xA&Q!xm&5=`S1eg03]kS1fg00PHS1gg05>@S1hf0Q1bO2S1ig020dS1jf1!s8$O!yC'KQ1R!w:%k!yC+S1lO2g041NS1mg05?QS1nO1!u<+Q!u7&!{2$oO1S1p!u71!tk%!w8$A7S1q!t<%mg05BMS1r!sq&!vy&d2Q!sk%s!w:'!t2%p!v34D7S1tp,2iv!sh&!wl%4!s/$!tK-dg00KlS1uQ1SQ1g!ui&S1vO2Q1G!tk%Q1Nf0!z[+wO1S1xQ1u!s=+v!vB$2!u+%ENS1y!u+-!t<0w!y~%Q!{5%gf2!w#&!#4$%1Q!zb?g05G1S1z!uL$!|$%HES1{f0Q1h!xa'Q1gf3!u:&|!t%-2!sp/!{T'5I`f0!uM$!{O'}O1S1~!tD13jCS20g05K<S21!{U,!wA%!#3~$!t#+:!uf$E!vW'I!}m&>!s%1B!#3$/22!ye+g05L[S23g04JcS24!v+1!tJ&\!|E'S25i214hold!u7$1S26!|[+27!s1,8!s1,9!}+,!t'01!vG&4S2:Q2:!sB-101S2;i222b4!sK$2S2<!sw,=O4S2>!sr1S2?!sP'@O4S2A!sE1i232b8!sH$3!tU01!tU&1!ts;S2B!wq&2CQ2Cg02oB!#:b&!#:]'2D!s9%Q13Q11f1f0O3S2Eg017nS2F!s:$!xn$2O7S2G!vr$!#;Z$Q2B!#7C0!#8z'9O!xK%;!{A0D!xz7!sf-!|O+IQ18f4O1Q!#9^/!#8c<Q1N!sU%!tF$U!{~6!#6%-Q!#5l2Q!#5g-5O!#5g4l!}e$Q1nO1Q!wd3!w^GS2H!wa3O4i242a!sO%4!vZ&1!u:+5Q15Q!w31!t~,f0!v{d5!v{Q5!v{j6!v{v!{[5IQ2IO4f0g03OYS2J!vI&0!uT'!vo'!s-'DQ1DQ2HQ2Hg047:Q1CO1!sR/!{z'K!sj$E!s>'E!sj/F!w9D6!w9Q6!w9j7!w9nS2LQ2Lg04?VS2M!tC$E!v%%!vA'NQ2F!s5$Q1E!z~<!v839!v81S2O!v;C9!v;&S2P!v>7S2Q!vAO:!vA4S2R!vDW!uZ22OQ17f2Q1L!#>/$!uE'2Q!s/$!uT+!#DY/Q1[!#4z$!#Cw42S!uIC2R!vw'eQ1fQ1gQ1iQ1j!#=z%!z5%!#Bl+!uVDS2T!uY3!t[$124!x238!x21Q17f1!uo+!#4|C!xW<:O!{l?!vc@5!vc8!y'L;O!#G?8!vy34!vyY!vv3S2UQ2UO4f0!#4W<2Q!s%$S!s%$P!vuF!|$7VQ2V!#5s%NCS2WQ1TO1g033N!sn0VQ1Vg00<c!s<$VO2O5S2Xi251bn01125!sx'pB2125!u$&!#5y%!#6e8Z!wk66!wk0S2YQ2YQ2WQ1YO1!szG[!z7%!s,&_Q1_!sd$1Q!#NU%N3g03mF!#S|$5OOS2ZQ1Eg05OoS2[f9O1Q!s8$Q2[Q1jf9!x;%1g036;Q1EO1O3O3!#HB0!tcE\!s%$^Q1^g04BHS2\!s\,2JQ1]O1i261H!sz$6i272a7!s2$!s+%4O:!s@'82a6!s2$8!s@392a5!s2$9!s@3:2a!}Z%:!s@'!#:U=cQ1cQ2TQ2Tg050]S2]Q1bO1!#8%%!#7uJ!|E-=O!#6J4^!|H96!#K?$2_!|KN!#5F2!t%5h!#M=%Q!s~P!#5,+!uB-<O!~aDh!#Oi%Q1jf5!~h<!}_D!td:S2`Q2`!~s@g05Q@S2a!sg&!s-&1!#VM$0]oS2b!#VM'2cQ2cg05RXS2d!sO,!zV'!sP&126S2e!yr1!yX>pQ1pQ2@!s%$]!#Sv$2f!yVF2?!x:0H!#;q%!#U$&Q1rO1Q!#M@2!wm,H!#9X%!sV&!w$G!sw7S2gQ2g!#6uAa!sb&!s-'c!s%$d!s4%!v`&e!}]1!~|>sQ1sQ2=Q2=g0525!vQ$!wN,!w/C<!s%$!w#H;!w#0!#X,GQ!#X$%|O!#Wv$!#W_/|!#W_'Q!#WZL!#;e$S2h!#W]IQ!#WX+Q!#WS5!|r%S2i!#WS/!#TUBS2jO4S2kQ2k!#@\:!v=,!#@;F!v^B2h!v^62h!v^T2i!vTi!#6h&l!vTPO4S2mQ2m!#@72nQ2n!|@+1!vF'!#jJ,!v8$4Q2j!s%$!#V]&2EQ!#VL+!#9C@!vc%lO2S2o!vf5l!zFW7!#^z1S2p!vp_8!vp&q!vp:S2r!vs3!u[2!uP&HQ1OO1!uU&2!uULOQ!u66S2sQ!tF5!#:y/!vx%iO!#c50!#Vv&!tW+1O1!sL$O2!#:]J!tx<!t/$3!t/&!{C0q!#b#'2tO!{F`!#C=$S2u!{FJS2vQ2v!#8DDy!s-/!#8D'!ua$!#8D%i2;2a!#;m$;!#8JD2s!s%$rQ2rQ1O!vwF!vL-u!~i>S2wQ2w!uF$2WQ!vl$2X!#Hu%1!sI%!#HuL!w0@:!#@r&!x%+xO2S2yQ2yQ29Q29g05T3Q2xO!#GPG~Q1~Q28!s%$WQ1}!s\H20Q21!s-/7Q27g05URQ!#h?'!#<:AFQ1FQ26!s%$M!#<:F5!zI-!#i'32Q!#hb,Q23Q!#hXB!}I,!v8<!t341!t3CS2zO1S2{Q2{!t</!s202JQ2z!vA/2\!tX$6i2<3a1!te%<!{/'f2f0O6!sG'=3a13!s3$=!sG'!sA'>3a1!y#%>!sA3?3a1!#9F$?!sA3@3a1!#hU$@!sA1!s+$!|]+!{-01!{-%!th1A2a!#BW$A!sZ'S2|Q2|!s`-1!s`7!s+$7!tJ68!tJK!s+$9!sTP:!sT6!tl8i2B2a!w7%B!tr1i2C2a!vX%C!tJKi2D2a!wj%D!sZ'!{K1g05W=S2}!#A?&!s0+O4eo").
Qed.
  Lemma sim_arm_LIT : sim2 eq arm_LIT arm_LIT.
  Proof. unfold arm_LIT. sim_t2. Qed.
  Lemma sim_DECODE_k : forall k p index need, sim2 eq (DECODE_k k p index need) (DECODE_k k p index need).
  Proof.
    induction k as [|k IH]; intros p index need; cbn [DECODE_k].
    - eapply (sim_bind eq); [exact sim_HOLD| intros a1 a2 <-]. apply sim_gs.
    - eapply (sim_bind eq); [exact sim_HOLD| intros h1 h2 <-].
      eapply (sim_bind eq); [apply sim_gr; intros r; reflexivity| intros b1 b2 <-].
      eapply (sim_bind eq); [apply sim_gs| intros e1 e2 <-].
      destruct (need e1 <=? b1); [apply sim_ret; reflexivity|].
      eapply (sim_bind eq); [exact sim_PULLBYTE| intros _ _ _; apply IH].
  Qed.
  (** MATCH's window / output copy: no input read *)
  Lemma sim_match_copy_w : forall from copy,
    sim2 eq (fun w => let '(ob, put, _, _) := match_copy (is_window (w_s w)) (ic_outbuf (w_c w), ir_put (w_r w), from, copy) in
                      ARun tt (wset_r (wset_c w (icset_outbuf (w_c w) ob)) (irset_put (w_r w) put)))
            (fun w => let '(ob, put, _, _) := match_copy (is_window (w_s w)) (ic_outbuf (w_c w), ir_put (w_r w), from, copy) in
                      ARun tt (wset_r (wset_c w (icset_outbuf (w_c w) ob)) (irset_put (w_r w) put))).
  Proof.
    intros from copy [s [c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10] [q0 q1 q2 q3 q4 q5 q6 q7 q8]]. rewrite wpad_eq.
    cbn [w_s w_c w_r padc padr irset_next irset_in icset_next_in icset_input ic_outbuf ir_put].
    destruct (match_copy _ _) as [[[ob put] ?] ?]. split; reflexivity.
  Qed.

  (** the leaves, dispatched on the program's head symbol: no unification against an unknown head (an [apply] there would
      reduce e.g. [inflate_table CODES .. 19 ..] by unfolding) *)
  Ltac sim_leaf_h :=
    lazymatch goal with
    | |- sim2 _ PULLBYTE _ => exact sim_PULLBYTE
    | |- sim2 _ (NEEDBITS _) _ => apply sim_NEEDBITS
    | |- sim2 _ HOLD _ => exact sim_HOLD
    | |- sim2 _ (BITS _) _ => apply sim_BITS
    | |- sim2 _ (DROPBITS _) _ => apply sim_DROPBITS
    | |- sim2 _ INITBITS _ => exact sim_INITBITS
    | |- sim2 _ BYTEBITS _ => exact sim_BYTEBITS
    | |- sim2 _ (set_mode _) _ => apply sim_set_mode
    | |- sim2 _ (set_msg _) _ => apply sim_set_msg
    | |- sim2 _ (go_bad _) _ => apply sim_go_bad
    | |- sim2 _ (crc_input _) _ => apply crc_input_sim
    | |- sim2 _ (gs _) _ => apply sim_gs
    | |- sim2 _ (us _) _ => apply sim_us
    | |- sim2 _ aleave _ => apply sim_leave
    | |- sim2 _ (areturn _) _ => apply sim_return
    | |- sim2 _ (aret _) _ => apply sim_ret; reflexivity
    | |- sim2 _ (gr _) _ => apply sim_gr; intros [rq1 rq2 rq3 rq4 rq5 rq6 rq7 rq8 rq9]; reflexivity
    | |- sim2 _ (ur _) _ => apply sim_ur; rec_eq
    | |- sim2 _ (uc _) _ => apply sim_uc; ic_eq
    | |- sim2 _ (amodify RESTORE) _ => apply sim_RESTORE
    | |- sim2 _ (aux _ _) _ => apply sim_aux
    | |- sim2 _ (set_back _ _) _ => unfold set_back; apply sim_aux
    | |- sim2 _ (add_back _ _) _ => unfold add_back; apply sim_aux
    | |- sim2 _ (set_adler_check _) _ => apply sim_set_adler_check
    | |- sim2 _ (DECODE_k _ _ _ _) _ => apply sim_DECODE_k
    | |- sim2 _ (DECODE1 _ _) _ => unfold DECODE1; apply sim_DECODE_k
    | |- sim2 _ (DECODE2 _ _) _ => unfold DECODE2; apply sim_DECODE_k
    | |- sim2 _ (CRC2 _) _ => apply sim_us
    | |- sim2 _ (CRC4 _) _ => apply sim_us
    | |- sim2 _ (set_lens _ _) _ => apply sim_us
    | |- sim2 _ (lens_repeat _ _) _ => apply sim_us
    | |- sim2 _ (fun _ => match match_copy _ _ with _ => _ end) _ => apply sim_match_copy_w
    | |- sim2 _ (fun _ => ARun _ _) _ => apply sim_peek; intros [? [c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10] [q0 q1 q2 q3 q4 q5 q6 q7 q8]]; reflexivity
    | |- _ => hypsim
    end.
  Ltac sim_t3 :=
    repeat first
      [ solve [hypsim]
      | progress rnorm
      | match goal with |- context [inflate_table ?a ?b ?c ?d ?e ?f ?g ?h] =>
          destruct (inflate_table a b c d e f g h) as [[[[? ?] ?] ?] ?] end
      | progress rewrite ?scan_zero_pad4
      | match goal with |- context [scan_zero ?a ?b ?c] => destruct (scan_zero a b c) end
      | match goal with x : option (_ * _) |- _ => destruct x as [[? ?]|] end
      | match goal with |- sim2 _ (if ?b then _ else _) (if ?b then _ else _) => destruct b end
      | lazymatch goal with
        | |- sim2 _ (abind _ _) _ =>
            first [ eapply sim_bind; [exact sim_gr_id| let H := fresh in intros ?r1 ?r2 H; cbv beta in H; subst]
                  | eapply sim_bind; [exact sim_aget| let H := fresh in intros ?w1 ?w2 H; cbv beta in H; subst]
                  | eapply (sim_bind eq); [solve [sim_leaf_h]| let H := fresh in intros ? ? H; subst]
                  | eapply (sim_bind eq); [solve [sim_t3]| let H := fresh in intros ? ? H; subst] ]
        end
      | solve [sim_leaf_h] ].
  Ltac sim_t3g := repeat first [ progress sim_t3 | match goal with |- context [if ?b then _ else _] => destruct b end ].

  Lemma sim_arm_MATCH : sim2 eq (arm_MATCH iv) (arm_MATCH iv).
  Proof. unfold arm_MATCH. sim_t3g. Qed.
  Lemma sim_arm_DISTEXT : sim2 eq (arm_DISTEXT iv) (arm_DISTEXT iv).
  Proof. pose proof sim_arm_MATCH. unfold arm_DISTEXT. sim_t3. Qed.
  Lemma sim_arm_DIST : sim2 eq (arm_DIST iv) (arm_DIST iv).
  Proof. pose proof sim_arm_DISTEXT. unfold arm_DIST. sim_t3. Qed.
  Lemma sim_arm_LENEXT : sim2 eq (arm_LENEXT iv) (arm_LENEXT iv).
  Proof. pose proof sim_arm_DIST. unfold arm_LENEXT. sim_t3. Qed.
  Lemma sim_lenlens_while1 : forall k, sim2 eq (lenlens_while1 k) (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; sim_t3. Qed.
  Lemma sim_lenlens_while2 : forall k, sim2 eq (lenlens_while2 k) (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; sim_t3. Qed.
  Lemma sim_codelens_body : sim2 eq codelens_body codelens_body.
  Proof. ltac2:(KReplay.run1z (kr_t_InflatePad ()) [] "#$#Hp%1p%2p'2g02RDS10g002FS11g00DTS12g005[S13Q11O1Q13Q12O1g02S\Q11Q11f0i201spB0120O2S14Q14Q11g02U0S15g003gS16Q12g05XVS17g05YnS18f0O1g05[JS19f0O1O2Q!sN&2VGS1:!t9&0KlS1;g00ImS1<!s[%0FMS1=g00FkS1>Q!s%'g00GPS1?O1O1O1S1@!s,%AO2Q15g02PKS1B!t0$4d2S1Cg00@JS1D!tL$1Q1BQ15!uM$2!u;%!s5$!sW%5\fS1Eg05^?S1Ff0O1Q1<f2!u+%B!sO-2gJ!uu$5_XS1Gf0g00O6S1Hg00PHS1IQ!sd'=Q!tw$!si$!v]%S1JO1S1KQ1Bg02_oS1L!sy%j[S1M!sL$000S1NO4!s1'O!s1$120!s9'O4!ua$1^0S1Pg01]PS1Q!vv$6O2S1RO1S1S!uW$2Q1:Q1SO1S1Tg00ERS1UQ!w#%Q!vQ&!uJ$Sg03XBS1VQ1IQ!vJ%!u3$>!u6%1S1WO2!v\,BQ1SQ1CQ1Df!wL&X!vw-S!vw'2Q1TQ1U!v+&g00H5S1Y!tD041NS1Zg05a3S1[!t0&L!sA$5b\Q!uB%\!v5,]O4S1^!sg$6!sg%aBS1_Q1WO1S1`!s<$!to/!s=$a!s|-0_DS1bQ1Rg01fRS1c!vV%g05c>S1d!s1%dQS1ef!zX%TiS1fQ1Ff2!x?03!vH$=g00KGS1g!vF+hf1O2S1iO4O2!u,'O4i211b!x3$1O4n010!s#$20001S1j!y0'k!xb,l!xZ/!vf+<!w_+gQ!{_'m!vn-Q!x/1h!wz5!wn+6!s5$_Q1hO1S1n!vW4!s=$o!vW+Q!vR$Q!vM'Q1YQ!uZ3S1p!uX%S1q!u?,r!zs0!tu8!uE%!va'O1S1s!u/GsO1S1t!u/4!s=$u!u/@I!tB-!{H'!tG%vf1O2!uM3w!uM'x!uM,y!uM,!x=-101!s41!tO$P!tO$!#5A$f0Q!}a'!s9/!#4@12!sB'Q1;Q1Ig05ejS1z!#6K%gCS1{!#6K$S1|Q!#3u'!u2$!x{+2Q1ZQ!|a/2g02j;S1}O2S1~!u?&20O4S2!#5[/h]S22f1f!sr$N!zm20!zj&23O4i221pi233leni244copyn200112!{@$20123124S24Q1~i252lcn10112500021!sN%S25!sz$5S26!vk3S27i264here!sJ$6S28O4S29!tT':Q2:g02oB!#:G&!#:B'2;!s9%Q13Q11f1f0O3S2<g017nS2=!s:$!#:a$O7S2>!vN$!#;?$Q29!z#'2Q17Q18!~Y%9!#8X%28O4O4i272a1!t=$7Q10!sU'3Q16O!#<2'!se&1!se%1!wx$2?Q2?Q28Q28g05j9g01Z?S2@Q!s%7g00>U!z]'!s$'!sy+6g05k]f0!tj+i284hold!te$8Q1DO4Q2>!tj$!tg&!tL$O4e!zA'3Q16!v;'AQ2=!s5$Q16Q!v127!zS3<!v3%A!z/0CQ1D!tX$1S2B!}g'!#<Y5Q1E!#;i'<f4!#<O$!#;,3S2C!#3;%!#:k'!#5]&!tJ'S2D!#3\5!sD$!#:O:3!tm%EQ!#6b;!s^$!#6U8!sA$!#6U42EQ!#5?A!sX$s!s_8!#3QIS2FQ!|05!vR&7!wZ&1!wZ+!s%$!x31!x0,!#3y%!wQ$2E!woL5!wo:!wl;3!y82!v--3!wi&S2GO1S2H!wo64!wo%I!wo-S2J!wr23!wr&S2K!t4;!wu6I!wuC3!wu:I!wuL!wr6S2LQ2LO4f0Q10!v~'3Q1BO!#37+2B!s%$CQ2Cg0525S2M!|b+!sY$B!sY%!}j'N!sq$1!sq'!#I6,Q!#Ht&!x;:6!x;2S2OQ2OQ!#66'2<Q!#5}+!y`3!sx89!sx+!sG32!sG3!zu,!v#;!s_%!uF$<f8!#68$PQ2PQ1OQ1Og03NCS2Q!#HT$m3S2Rf0g05nNS2SQ16Q1e!td%!tJ$g05oaS2T!tR'1O4!#H]&!vt+!vh&!tZ9K!s%$NQ1NQ2QQ1J!s\-g033NS2U!v=0MQ1Mg00<cS2V!s?$MO2O5i291H!tE$9S2Wi2:2a6!s5$:!v'%O!s-%9i2;2a!#;[$;!s@'f2f0O6!sF'<2a!v_%<!s`3=2a3!s2$=!s@'!uM$S!tm'SO1S2X!z,,F!s%$6!s%$D!}v&2>!{R$X!|w%!#32+!|--4O!#6`=5!}o%Y!#6`<!se$!#6`8!sA$hO2S2ZO1S2[!t-02Y!}o-S2\!}r8!sh$sO2S2]O1S2^!sh4!}x+S2_!#6rB`Q2`!}h/S!y3+2XQ2H!s%$JQ2Jg047:S2aQ2G!yi6!s\0!vC%6!vC%bQ2bQ1lQ1lQ!~H%6!~H-!~<,S!~<+2X!~7'kQ1k!}e?!x1%j!w?-!}?&YO2Q!#MZ,Q!#MM2!#ME+!#Gc3d!|j&!w&$fQ1F!s0%!#M+-!#J41!zE$1S2c!#Lf2!~a,U!~H+Y!#:X/!zB1!u#a5!u#+5!u#H!#Nd32dQ2d!xx<!#H9'!s-']Q1]g04@nS2e!#HT+!xA$2U!uQ'\Q1\Q2V!sr$\O2O!~R%9!~r1!#E3&!t>%6!t>&`Q1`Q2cQ2cg050]S2fQ1WO1!um&!#CQ4!t?%!vPO7!vP+7!vP1S2g!vS4!t%H2g!}X$hf3O2S2h!sh1!#8`2!v}1a!u%H6!u%+6O!#TZ4hf2O2S2!u00S2jQ2j!}1$W!wj9!t9:8!t9+8!t984O2S2kO!s,$lQ2l!xU&2l!xU,i2>2a7!s2$>!#856!xu1n0112101!#4G$pB2121!sT4!#8}'!s:-<!s:6!#8k+2K!#8CL!|H$!#B+5b!#B+B!s_$s!s_8!#B+;S2mQ2m!#6y<[!s%$\!s%$aQ2ZO!#6tG7!#6t$nQ2nQ1rQ1r!#6t%!s>&o!sj1!}+4n!s%$qQ1qQ2fQ1h!}#Dp!v+-!#YC?!{uQo!stC!{K2pQ2p!u`$h!{KHYQ!zy'qQ2q!zy'q!#4P:!zEf!xQ8^!s%$_!s%$aQ2]!xQC!xE&yQ1yQ!x9Dt!s%$xQ1x!x9$s!x9Dw!x9-!#\MCvf3!#\62!x@Au!s{H2!s{1S2rQ2!{%%s!xGJ!sn%4!sn%S2sQ2s!xN's!xN}!#4k6!s:7!ur$!v7%S!#LP$!wR$Sf!s@$!#W915!#_@12Q24Q1~!#\P4!w@,!sV$!sm425O4f1!sq$!#`%&!sJ24Q24!#49$!vf%!#N1@23!s%$!#M_G!#YK0!#`[-!xV$Q!#`%,Q22f4f5O2S2tQ1NO4S2u!#`&0!su3IQ1z!#Cy${!#]R%!t,%2!t,/!sk3!vL,!sh'!uX${!#]U$!sh&1O1!{H$!#VgE!u825f6!#b67S2vQ2v!#R{@!#BD220!s%$!#B?6!t[-}Q1}Q!#NF%}O2O5S2w!zw7!tF=2tQ!w9$!#Of&1!y?$Qg02@5S2x!#q,$2y!y1$1g0613Q1QQ!s7$O2S2zf5Q2z!s9+!sc$2Q2zO2S2{!#g7$!sk$Q2{f!v[$2{g00E4Q1Uf2Q1Y!#<#$c!th$!tF%4L9S2|!#bI%!t2$}!s-$Q1MQ1cQ!s4$!s/$!sJ+Q2S!#`x%Q2Tf;O1O4Q1HQ1If0!#tT/!s<%ff2!s<1O4!tO&2z!vo$c!uA'c!u1%!}c$4f2O4!xF3i2?4lensi2@4have!#gG/112?12@i2A2st!s@&A!s@'212!zI%A!t>5!#U6,0O1O4f5!tr%!vh'!||%GQ2Rf4f1O2f0O2!#hi2!tH%B1xi2C1z!sD&B!sD'212C!tL$!#Uy,W!yG1!#4p,0!#Bq;!#5Z'i2D2z!#hn$D!s+$C!vS$!te,1!um%C!tG'2!uX$2wi2E1o!#5+$E01!#5+'!t8=!#DYBi2F2a!tX%F!sZ'!sF1G2a!#Xn$G!sF'!~@1g062DS2~Q2~O4eo").
Qed.
  Lemma sim_codelens_while : forall k, sim2 eq (codelens_while k) (codelens_while k).
  Proof. pose proof sim_codelens_body. induction k as [|k IH]; cbn [codelens_while]; sim_t3. Qed.


  (** the arms that reach inflate_fast *)
  Lemma sim_fastmod : sim2 eq (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
  Proof.
    intros w. split; [reflexivity|]. unfold amodify.
    assert (ER : forall w0, RESTORE (wpad w0) = wpad (RESTORE w0)) by (intros [s [c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10] [q0 q1 q2 q3 q4 q5 q6 q7 q8]]; reflexivity).
    assert (EL : forall w0, LOAD (wpad w0) = wpad (LOAD w0)) by (intros [s [c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10] [q0 q1 q2 q3 q4 q5 q6 q7 q8]]; reflexivity).
    rewrite ER, inflate_fast_pad, EL. reflexivity.
  Qed.
  Lemma sim_arm_LEN : sim2 eq (arm_LEN iv) (arm_LEN iv).
  Proof. ltac2:(KReplay.run1z (kr_t_InflatePad ()) [] "##z0p%1p%2p'2g063bg02O7S10g02PKS11g005[S12Q11O1g065HS13p,2ivO1Q!s0+O4g066cQ10Q11Q!sT,8Fg01^Rg069_g06;5g06<Rf0O1O1O1i201wpB0120O1S14Q14O4g02RDS15g01\7S16!sw$6!s%$2Q16f1g01bTS17!sl$3i212r2!sk$1i222r1!s2$2S18!tV,2Y5!sj%f0i231r!sI$3O2S19Q19Q16g00DTS1:g02VGS1;!s^&0X2S1<Q!s%$g06=kS1=!uh&g06?DS1>g00FMS1?g00FkS1@g00KGS1Ag00GPS1B!u`%S1Cg02ZIS1D!u,$2O2Q1>Q1?Q1@Q1A!s+$!s%2!s`+E!s,%FO1S1G!s;'Hg03F1S1I!su'g00KlS1Jg03HcS1Kf0O1!t-$EO1S1L!sI%2U0S1M!vp$1Q14!s+$Mg002FS1NQ11g02S\Q1NQ1Nf0i241s!vH$4O2S1O!s>$:Q!v;,ERS1Pg06?aS1Qf0O1g04JcS1RO2g06A:S1S!vK$g06BSS1T!uJ%2S1Ug02_oS1V!tA%aES1WO2S1Xn010!s#$20000S1Y!tM%S1ZO4pB!s:%[O4S1\Q!u=,!t3'0H5S1]O2S1^!uO%!u#$1Q!u0&Mg003gS1_!tC$5XVS1`g05YnS1a!u3%5[JS1b!vo%Q1_!sh$_!sh$!ul%_O1!xv$0E4S1cQ1Pg00C;S1d!w2%]O2O1!s<%EoS1eQ!s?'?!xG1A!s%'!xP+f!s/%!s3%gO2!sr%2S1h!tR'_g06C1S1iQ1af1O1f0!tq,1!sE$4d2S1jg00@JS1kf!ss&l!v$'!sK%6DIS1m!vN$Q1kf2!wU%n!sE$VQ1_f!tD$o!w1'p!w<'O4i254here!wW$5S1qO4!sY&0O2S1r!x$1!ti-1Q1jQ1k!~Q%!t\-1Q!tW-1!w9%!sC,g02gJS1sQ1Ng02h^S1tf0g00ImS1uf3O1O!~Q%4!sz&!zU+Q1PQ1df3!wW&g02k;S1vg06EbS1wO!sR1c!sU$e!sX+?Q!|u%x!wJ'!t}/U!s+$vQ1RO1!v@'yO4S1z!szCGO1S1{!sz+g041NS1|g06G7S1}!t40!ui%6HbS1~f0!so&4!so&fO1S20O2!ut2!sc+vg06J>S2!w1'!#7E&!t}&22!|U+23O4!wz1!s401!s41!xt'!s-3S24!y#&25O!s1&O4S26!}n&27!t?,8O4S29!s~1S2:!#71$S2;Q2;g030X!#8;&8f!{L$g017nS2<!s:$7f!uP$6!#9^0Q2:!wH0!#7W%Q!#7R'Q1>Q1CQ1D!{X%!#6z%HQ1I!s7,JQ1Kf!x_$L!s7%\Q!t|3!uX&2!t0@1!t031!t001!t0+S2=!u+$:!uC2!u@,f0!tT7S2>Q2>O4f0Q15!xg'!sb'!s-'4!s%$[Q1[f4!sJ/!vr$3S2?!sb$N!s>'N!sb/O!s%$ZQ1Zg02oB!#8]&!#8X'2@!s9%!s`%!sx'AQ2<!s5$!s@$!uH1Y!}W3Q!w0%RO2!|e$!#8F1O4i262a!#=_$6!sW&1!sW+!vRD!sx5S2BQ2BO4f0g05T3S2C!|t%KVS2Df0Q!#::'!|e,!t-1UQ1UO4eS2Eg033NS2F!sE0WQ1Wg00<cS2G!s?$WO2O5i271bn01127!tW'pB2127f2f0O6i282H!u[%8i292a!w%%9!um%O:!s@':2a!tf%:!s@'!xg>^Q1^Q28!s%$CQ1NQ!uV%]!uQ=^Q1^O4e!sw&!y0E27!s%$!xs'!xg?26!#<2,`Q1a!xe%b!}+%!#<Q;!#;<+Q!#;7$3!#;7&qO4Q!#9b3!#4%-!s0&6!u;$_!tZ'_!u;/`!#<1%Q1b!}R%S2HQ2H!t\M2!t\JS2IQ2Ig05j9S2Jg01Z?S2KQ!s%7g00>U!#>C+!#>I%2L!ty+_g05k]S2Mf0!v^+i2;4hold!t<$;Q1kO4!wF$_!uj+!uO$!xJ$_!s=+!}f'N!w}$_f1!s@$!y%1!u}H5!u}D!so9<!#;i&d!x|%!#Am&!#;1%!s3$!#A:+!tD72O2S2O!ww'!u7%jQ1kf3!#?J1_!#?J-4!xZ%PQ!#@e-!wp'QO4Q1o!u:6!ygF!uR91!uR61!uR1S2R!uU34O1f!|%-!uR-2!y%%S!uU;3!uU%T!uU6!#C1'1O2!#5n2UQ2UQ25!s%$R!#6Z,!y[,!uV,f0!t}36O1f3!t}84!wQ?5!~]%!tw=3O2S2V!tz3WQ2W!#;>'_!tr0!{W'O!s%$Q!s%$JQ!|O%5O!|O%0PHS2XQ!#Dn$g020dQ!|^$2X!v^&!#C9%!z5%!vp&!#66%;!sh%O6!sT/!#FS$2O1!u4,!}51OQ2O!}5,!}%5!u7-!v\16!x[%Y!v_;7!x[%Z!vb0!sP,!s_22Z!s/$!vx$4!uG$!#CK/!{I01!td'1!vu-!tc%5!tc%[Q2[!tf;6!xG%1Q2V!t41S2\Q2\g0525S2]!st+!sh$!#9k'!tJ9!t+,8!ul%^Q2^!uG,5!uG'S2_Q2_!#;<,g06M1S2`Q2Xg06NDS2a!#NN$kf9!w~%!#;[;!t2$!#;[/2F!wu-f7f7Q2GQ1_f7O2O5!#=@&<2a!#Fx$<!#=@&!s@'=2a!sL%=!s@'!#>B$!sF'>2a!wL%>!sF'!t@22f2!t@&2O2O5!#?<%10201!#?<&!y}<!uN-!y;+1Q!#3Q/1Q2T!s501sQ1NQ1tf0Q1u!}g%!vJ,!#N/5!|s$]O2Q1vQ!#M}>!sN$!#Mu-z!sP@!#MK+Q1|Q!#MA5Q!#M<,6O1Q!#M41!#LUh!|03!#BV5lQ!#Sr/1Q!#S\%!vn94!vnD4!vnJ4!vnL4!vnT5!vnyS2bQ2bQ!~e%1!~e8!w#52PQ2P!vp>6!vpD6!vpJ6!vpL6!vpT7!vpqS2cQ2c!#I_-2`Q2XQ!#5?+5!#5?BPQ2P!#It3!{I9!w608!s{,S2dO1S2eQ2e!w?88!w?J8!w?L8!w?T9!w?iS2fQ2fg03NCS2gQ2dO!zz/!ud$:!ud+!#Q^C!v,A<!v,L<!v,1S2h!v0F=!v0cS2iQ2i!#SZ$3OYS2j!uE&!th-;!u:3!v2D!u[<=O!xbS>!uX2S2kO1S2l!u^DS2mQ2m!#YXAU!s%$yQ1yQ2E!xs,2j!#aV&128i2?2a8!s2$?!#=n+h!u}F!uSD?!x,GS2nQ2n!wi%4@n!sz&!#6a;l!s%$3!s%$gQ2kO!{C/!v#<vQ2!s-/22!s%$jQ!#bc'1Q2?fS!v0'@2a!#X0$@!v0'!s@%!vD1!#@n,!}3$2127!#A&/!s:5!sN+!t8'A2a!s2%A!t86<!s:6!#Bz7!s+$>!s@7i2B2a3!s2$B!s`<9!t66!#Zf'!uH7!y,<!#bT>!#dH%O!#bY0!s<2JQ1K!s9+!#cm=!tB/2=!#d78e!u_4!#vu%O!{>2g06O]S2o!u$'!s0+O4ei2C2H!#F;$Ci2D1H!s1$Do").
Qed.
  Lemma sim_arm_LEN_ : sim2 eq (arm_LEN_ iv) (arm_LEN_ iv).
  Proof. pose proof sim_arm_LEN. unfold arm_LEN_. sim_t3. Qed.
  Lemma sim_arm_CODELENS : sim2 eq (arm_CODELENS iv flush) (arm_CODELENS iv flush).
  Proof. pose proof sim_arm_LEN_. pose proof (sim_codelens_while 321). unfold arm_CODELENS. sim_t3. Qed.
  Lemma sim_arm_LENLENS : sim2 eq (arm_LENLENS iv flush) (arm_LENLENS iv flush).
  Proof. pose proof sim_arm_CODELENS. pose proof (sim_lenlens_while1 19). pose proof (sim_lenlens_while2 19). unfold arm_LENLENS. sim_t3. Qed.
  Lemma sim_arm_TABLE : sim2 eq (arm_TABLE iv flush) (arm_TABLE iv flush).
  Proof. pose proof sim_arm_LENLENS. unfold arm_TABLE. sim_t3. Qed.

  (** the dispatch on the mode *)
  Lemma sim_dispatch : sim2 eq (dispatch iv flush) (dispatch iv flush).
  Proof.
    pose proof sim_arm_HEAD. pose proof sim_arm_FLAGS. pose proof sim_arm_TIME. pose proof sim_arm_OS. pose proof sim_arm_EXLEN.
    pose proof sim_arm_EXTRA. pose proof sim_arm_NAME. pose proof sim_arm_COMMENT. pose proof sim_arm_HCRC.
    pose proof sim_arm_DICTID. pose proof sim_arm_DICT. pose proof sim_arm_TYPE. pose proof sim_arm_TYPEDO.
    pose proof sim_arm_STORED. pose proof sim_arm_COPY_. pose proof sim_arm_COPY. pose proof sim_arm_TABLE.
    pose proof sim_arm_LENLENS. pose proof sim_arm_CODELENS. pose proof sim_arm_LEN_. pose proof sim_arm_LEN.
    pose proof sim_arm_LENEXT. pose proof sim_arm_DIST. pose proof sim_arm_DISTEXT. pose proof sim_arm_MATCH.
    pose proof sim_arm_LIT. pose proof sim_arm_CHECK. pose proof sim_arm_LENGTH. pose proof sim_arm_DONE.
    pose proof sim_arm_BAD. pose proof sim_arm_MEM. pose proof sim_arm_SYNC.
    unfold dispatch. sim_t3.
  Qed.
End ArmsPad.

(** PADc: inflate's loop commutes with the padding.
    [14]                           (route P): exactly, except when the loop stops on zlib 1.4's need-dictionary return,
    where the padded total_in differs ([PRes]); [inf_loop_pad] keeps its 1.3.1 equation under "the stop is not
    SRet Z_NEED_DICT", and [inf_loop_pad_nd] gives the other case. *)
Definition PRes (b1 b2 : istop * iw) : Prop :=
  fst b1 = fst b2 /\
  (snd b1 = wpad (snd b2)
   \/ (fst b2 = SRet Z_NEED_DICT /\ snd b1 = wpad (tin_set (snd b2) (ic_total_in (w_c (snd b1)))))).

Definition pstep (iv : ivariant) (flush : Z) (w : iw) : iw + (istop * iw) :=
  match dispatch iv flush w with
  | ARun _ w' => inl w'
  | ALeave w' => inr (SLeave, w')
  | ARet rc w' => inr (SRet rc, w')
  end.

Lemma pstep_eq : forall iv flush w, pstep iv flush w =
  match dispatch iv flush w with
  | ARun _ w' => inl w'
  | ALeave w' => inr (SLeave, w')
  | ARet rc w' => inr (SRet rc, w')
  end.
Proof. reflexivity. Qed.

Lemma inf_loop_pstep : forall iv flush w,
  inf_loop iv flush w =
  match iterK_nat (Z.to_nat (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64))) (pstep iv flush) w with
  | inl w' => (SLeave, w')
  | inr b => b
  end.
Proof. intros iv flush w. unfold inf_loop, pstep. rewrite iterZ_nat. reflexivity. Qed.

Lemma iterK_pad : forall iv flush n a,
  match iterK_nat n (pstep iv flush) (wpad a), iterK_nat n (pstep iv flush) a with
  | inl a1, inl a2 => a1 = wpad a2
  | inr b1, inr b2 => PRes b1 b2
  | _, _ => False
  end.
Proof.
  intros iv flush n. induction n as [|n IH]; intros a; cbn [iterK_nat]; [reflexivity|].
  rewrite (pstep_eq iv flush (wpad a)), (pstep_eq iv flush a).
  pose proof (sim_dispatch iv flush a) as D.
  destruct (dispatch iv flush (wpad a)) as [u1 w1|w1|rc1 w1]; destruct (dispatch iv flush a) as [u2 w2|w2|rc2 w2];
    cbn [ares_R] in D; try contradiction.
  - destruct D as [_ ->]. apply IH.
  - subst w1. unfold PRes. cbn [fst snd]. split; [reflexivity | left; reflexivity].
  - destruct D as [-> D]. unfold PRes. cbn [fst snd]. split; [reflexivity|].
    destruct D as [E|[ND E]]; [left; exact E | right; split; [rewrite ND; reflexivity | exact E]].
Qed.

Theorem inf_loop_pad_gen : forall (iv : ivariant) (flush : Z) (w : iw),
  PRes (inf_loop iv flush (wpad w)) (inf_loop iv flush w).
Proof.
  intros iv flush w. rewrite !inf_loop_pstep.
  change (ic_avail_in (w_c (wpad w))) with (ic_avail_in (w_c w)). change (ic_avail_out (w_c (wpad w))) with (ic_avail_out (w_c w)).
  pose proof (iterK_pad iv flush (Z.to_nat (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64))) w) as K.
  destruct (iterK_nat _ (pstep iv flush) (wpad w)) as [a1|b1];
    destruct (iterK_nat _ (pstep iv flush) w) as [a2|b2]; try contradiction.
  - subst a1. unfold PRes. cbn [fst snd]. split; [reflexivity | left; reflexivity].
  - exact K.
Qed.

Theorem inf_loop_pad_fst : forall (iv : ivariant) (flush : Z) (w : iw),
  fst (inf_loop iv flush (wpad w)) = fst (inf_loop iv flush w).
Proof. intros iv flush w. exact (proj1 (inf_loop_pad_gen iv flush w)). Qed.

Theorem inf_loop_pad : forall (iv : ivariant) (flush : Z) (w : iw),
  fst (inf_loop iv flush w) <> SRet Z_NEED_DICT ->
  inf_loop iv flush (wpad w) = (fst (inf_loop iv flush w), wpad (snd (inf_loop iv flush w))).
Proof.
  intros iv flush w H. destruct (inf_loop_pad_gen iv flush w) as (F & [E|[ND _]]); [|contradiction].
  destruct (inf_loop iv flush (wpad w)) as [x y]. cbn [fst snd] in F, E. subst x y. reflexivity.
Qed.

Theorem inf_loop_pad_nd : forall (iv : ivariant) (flush : Z) (w : iw),
  fst (inf_loop iv flush w) = SRet Z_NEED_DICT ->
  inf_loop iv flush (wpad w)
  = (fst (inf_loop iv flush w),
     wpad (tin_set (snd (inf_loop iv flush w)) (ic_total_in (w_c (snd (inf_loop iv flush (wpad w))))))).
Proof.
  intros iv flush w H. destruct (inf_loop_pad_gen iv flush w) as (F & [E|[_ E]]);
    destruct (inf_loop iv flush (wpad w)) as [x y]; cbn [fst snd] in F, E |- *; subst x.
  - subst y. destruct (inf_loop iv flush w) as [st [s c r]]. cbn [fst snd]. destruct c. reflexivity.
  - apply injective_projections; cbn [fst snd]; [reflexivity | exact E].
Qed.

Lemma tin_set_id : forall w, tin_set w (ic_total_in (w_c w)) = w.
Proof. intros [s [] r]. reflexivity. Qed.

Lemma tin_set_eq : forall s c r t, tin_set (mkW s c r) t = mkW s (icset_total_in c t) r.
Proof. reflexivity. Qed.

Lemma icset_total_in_id : forall c, icset_total_in c (ic_total_in c) = c.
Proof. intros []. reflexivity. Qed.

(** the readers' form: the padded run ends at the plain run's stop, at the plain final world padded with some total_in,
    which is the plain total_in unless the stop is SRet Z_NEED_DICT *)
Theorem inf_loop_pad_ex : forall (iv : ivariant) (flush : Z) (w : iw), exists t,
  inf_loop iv flush (wpad w) = (fst (inf_loop iv flush w), wpad (tin_set (snd (inf_loop iv flush w)) t)) /\
  (fst (inf_loop iv flush w) <> SRet Z_NEED_DICT -> t = ic_total_in (w_c (snd (inf_loop iv flush w)))).
Proof.
  intros iv flush w. destruct (inf_loop_pad_gen iv flush w) as (F & [E|[ND E]]).
  - exists (ic_total_in (w_c (snd (inf_loop iv flush w)))). rewrite tin_set_id. split; [| intros _; reflexivity].
    destruct (inf_loop iv flush (wpad w)) as [x y]. cbn [fst snd] in F, E. subst x y. reflexivity.
  - exists (ic_total_in (w_c (snd (inf_loop iv flush (wpad w))))). split; [| intros H; contradiction].
    destruct (inf_loop iv flush (wpad w)) as [x y]. cbn [fst snd] in F, E |- *. subst x. apply injective_projections; cbn [fst snd]; [reflexivity | exact E].
Qed.
