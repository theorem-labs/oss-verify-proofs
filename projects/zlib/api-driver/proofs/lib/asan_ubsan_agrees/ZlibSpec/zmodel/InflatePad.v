(*                           (round B of the 1.4 top, the DICT total_in ripple,           s3): rt14 REPLACE; zlib 1.4's
   DICT arm writes total_in before it returns Z_NEED_DICT (InflateTin.tinR, InflatePad.inf_loop_pad_ex).  Edits marked [14]. *)
(*         (E9p model part,           ): PADc, the decoder commutes with the input padding of InflateInvC.wpad (4 zero
   bytes in front of the input, next_in and next shifted by 4). A relational simulation over the AM monad: the padded run
   [m1 (wpad w)] against the plain run [m2 w], values related by RA (equal, or the padded registers / work record). *)
From Stdlib Require Import ZArith List Bool Lia.
From Stdlib Require Import FSets.FMapPositive.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms InflateInvC.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflatePad () := KReplay.lz_vm "#%0:C;9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel:InflatePad7ArmsPad<sim_arm_TIMEC:!t7u4sim2I47Corelib4Init9Datatypes4unit00!sF25Logic2eq00!tal;!ta&Arms8!ug~d8sim_bind!u1yNEEDBITSK!vQ+7Numbers7BinNums1Z02!sD=8positive!sKI3!u<l<!u<&State5abindI!u:?!xiy4HOLD!uJy2usI!t#x=i!s3%_state!v7n!t40:iset_flags!t/l6ZIface7swrap32!w>zgs!#3f<bool!vP{2AMC!tG<negbC56Stdlib6ZArith6BinInt1Z3eq!sC=4la!#3Cm!u$08is!xP%!~YG1!xus:Z_DEFLATED!~:x6go_bad!u,sNMSG_unknown_compression_method!#7/?!vbtL!t[/header!x@%_set!vtx7hcrc_on!#75xCRC!~uz4aretK!#?_@1!#=:xINITBITS!t+yset_mode!vUz!#ANz<sim_!#@L&!t/w8sim_HOLDC!#D|68eq_ind_r!tIw6sim_us!t%|!#=%m!~90!ya$sg!y`y3BAD!v0w;sim_!u0s!zg3!|s~!#BJ'check!t/{crc32_up!#?0}!u6$!#6`<list0!#8'l!#;G%5wrap8!#As;6shiftr!tdB1!yNw7sim_!#9j4!#R'+1!zl|!#9g~s9arm_FLAGS!#W/~>!#W/&LENGTH!u@x:!t-v!{|07is_wrap!#Onx5iregs!#L<{gr!t#zu!t#z9irset_out!#3kr6!#Qf%!#N~;sub!uJy6ir!uGp!z]2r_lef!t+z2uc!{^{cal!#Tt{?icset_total!yb|64!yb=ad!#=:y<ic!uMv!#@W5!t3$!t/y8is!t,&!#=h;andbI!#>-@0!zWy2iw00K!t%x4ares!#V=t9arr_slic!#FWy9ic_outbuf!t-y3w_c!#6w|p!|5{3w!#Q-m!#@`-?set_adler!#Jlq!t3/BUPDATE_CHECK_bytes!#:>yZSWAP3!#JRsHMSG_incorrect_data!#L'Bbool!#p0-!sF81!zIz!#Eyq!#w4-pad!#XPw9sim_gr_id!t+w!#YV$r!#6ix!#G}%1!u/}c!x9{c!|8s3ar!w+|call!w+y8sim_pee!#5UtInvC4wpad!v3y2iw!#3Kz;!#FU$adle!~Ox:!~O$!#q#p!#Vt3CHECK!#Vt~=!#Vt&COPY_!u?~!t,|8BYTEBITS!#yF=xor!#3/rP!#<A$valid_stored_block_length!#>`y;iset!t1&!t0y5!wqq!t&0>iv_flush_exit!$&EtZ_TREES!u3y6aleave!#3Rv<sim_!{-+!t/v9sim_!u5q!#b63STORE!$2yy7is_las!#Kdy5!#6e$!v8w4!x@p!#Py1!~i$!v4o!#6V/DROP!u4}6!yEr!u1/;fixedtabl!#Ngz4LEN!#5zy5TABLE!#5qrF!#:M-!#:F$typ!#4{w8sim_!#4wz<sim_!zXt!#4z3TYPEDO!{`z!t'~e8is_wb!#<Jn!t,0!#cu$!t/~;!#}N%ini!#8;z!#wp$!#X#:3or!$?@<6modulo!}Ss5shl!#[;tJ!#[;0!$;2%!$&R}5iv_16!#lV<ltb!uZsG!#5,-window_siz!#@tx3aux!vXy!#=a$dma!t-z=iadler!|f~te6DICTI!#D-y4TYPE!#Rf~7sim_aux!t2~dC!$5n&!#h~~A!$Z=&HEAD!uD~d?!#V8&DISTEXT!u@x;!t/~!t/$7DECODE!#\r{s_distc!$;O{!t0'!#=$|7code_op!wE~E!$L0y9!u1$!v9p!|u1dd_ba!}{n!#:t%I!#:t-distance_c!$B+~et_extra!zd|et_off!$Sjn!#Fv0!xY$v!$&dz7!#42&!$m`~sim_!{v%_!#w?<3nat!#w>=!sE$!$TDx5BITSv!}`z!y7$!|Zp!x-1is!t+q!#<]3DIST!$Ce~!$Ce-!#;Sz:!t--!uA~;sim_fastmo!$7_y7amodify!t+y4LOA!#]OtFast<!$ng&f!#cr{7RESTORE!|v{v!u2%!#Ok<e!$D#y7ir_h!#iWn!t+4!#BB}is!$X{p!#4M/!#6Y&!$k/?!$zFy:is_len!#@J~!t/$!wb}3LI!#6ll!#Cg%O!#Cg-literal!#w{%!#Cm}6!#91}7!#91%".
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
  induction k as [|k IH]; intros x s here f; cbn beta iota delta [dodist]; [reflexivity|].
  padsim. all: rewrite IH; reflexivity.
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
  intros s c r x [f mm]. unfold fast_fin, fhpad. cbn [fst snd]. cbv zeta.
  rewrite !f_bits_pad, !f_in_pad, fset_in_pad_sub.
  (*     speed (         ): the nine rules this goal needs, not the 35-rule autorewrite over the zeta-expanded goal (3.3 s) *)
  repeat progress (rewrite ?fset_bits_pad, ?fset_hold_pad, ?f_bits_pad, ?f_hold_pad, ?f_ob_pad, ?f_in_pad, ?f_out_pad,
                           ?x_last_pad, ?x_end_pad).
  rewrite avail_pad.
  destruct mm as [[mode [msg|]]|]; reflexivity.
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
  Proof. pose proof sim_arm_NAME. unfold arm_EXTRA. sim_t2. Qed.
  Lemma sim_arm_EXLEN : sim2 eq arm_EXLEN arm_EXLEN.
  Proof. pose proof sim_arm_EXTRA. unfold arm_EXLEN. sim_t2. Qed.
  Lemma sim_arm_OS : sim2 eq arm_OS arm_OS.
  Proof. pose proof sim_arm_EXLEN. unfold arm_OS. sim_t2. Qed.
  Lemma sim_arm_TIME : sim2 eq arm_TIME arm_TIME.
  Proof. pose proof sim_arm_OS. unfold arm_TIME. sim_t2. Qed.
  Lemma sim_arm_FLAGS : sim2 eq arm_FLAGS arm_FLAGS.
  Proof. ltac2:(KReplay.run1z (kr_t_InflatePad ()) [] "##K+p%1p'2g0000g001YS10g0032S11g003RS12Q11O!s3$lS13Q13O4g005JS14Q11!s%$!sI%Q!sQ,6gg008ES15g008cS16Q!s%'g009HS17O1O1O1S18!s,%9O1S1:Q1:Q!tG$9mS1;g00;IS1<!s9%;gS1=Q1<Q1;!tF%g00=AS1>g00>ZS1?g00@@S1@f0g00AaS1Af1O1O2i201spB0120O!t~%;Q1?!sg%C9!s1$?f0!sG&2S1BQ!sr$DRS1Cg00E2S1D!uO'FKS1Eg00FiS1Fg00GFS1Gg00GdS1Hf!t-$5g00ICS1IQ!s%6!um$S1J!ut%!uz'KO2g00IhS1LO2O1S1Mg00KCS1Ng00L_S1OO1Q1CQ!tV&Q1EQ1FQ1GQ!tB+Q!w$-!s%@!tH0!s$3S1P!tX$NNS1Q!tX%RQ!tS$NlS1SO1!wB+!t\-g00PYS1Tf0!s2$R6S1Uf2!s2$SP!w+%TkS1VO2S1Wn010!s#$20000!wS'!x<&UKS1X!s:2ViS1Yg00XGS1Z!x,&3pB0000O4!s-%S1[!s1,\O4!t21!s401!xT&!sU&O4S1]i214hold!sA$1S1^!ss,_Q1_g00YbQ19!tJ&!{L&f1f0O3S1`Q14!zR$!s>%<!{l,Q1=!s%$^Q1^g00[C!sM$<!sM%!se%g00\`S1a!s7$!sB$0!|]0]!w5->!zf$@f0Q1Af3O1O2!{87Q!z{$!yA0MQ1NQ!yW4R!s<$!x@:Q!x;%Q1Uf4O1Q!w|5!w'RO4i222a!s>%2Q!#3>:!u[22!u[,S1bO1S1cQ1c!ud~Uf3!udeS1dQ1dg00]>S1eQ1bO!yN+!yB%?!up'?!up/B!uBt5!uB]S1fQ1fg00^Y!#5t2!s6%!u6%!{'%Q1a!s2$!s=$!z~1!uBl8!uBW!#6/:2O1Q1KO2Q!#6k$!tg8!sU3PO2Q!#5h&g!u'C2!u'^!y]$!|3$!tQ-1!u$3C!s%$!w3:f0!uIC3!uI1!uFC!sU$Uf9!uF6S1h!uIDS1iQ1iO4f0Q!#>p=`4S1j!u+&!s-'1Q1Yg00aQS1kO1!|n'lQ1lg00bkS1m!sO,1Q1`g00dKS1nQ1kO1i232H!zv%3i242a5!s2$!v~&S1oO:Q1g!vjI!v;>4!v;%:O!x[HS1pQ1p!v&@!uu$S!s-/l!s%$m!s4&!u-$!sb<h!s%$\!s%$!x$&!uWDUf;!u46S1qQ1q!ty%e!#AH$elf0g00gMg00hn!#>-%jMS1rQ1<g00jmS1s!ss%rQ1<Q1sg00lCf;Q15Q18O1O!#>U$lcQ1<O1O3O3O2!#:g+g00mC!tu0VQ1Vg00n_!s<$VO2O5i251bn01125!tx'pB2125!xt+!v<>X!s%$[Q1[g00o9!sYGYQ!#?]$!s-'!#?e+!s21n!sF,1Q1`fG!z8'62a7!s2$6!z8%O:!s@'72a!s:%7!s@1!zf/O:!ub&1!#7G&2125!s:7f2f0O6!t&'82a!sh%8!tD392a!t0%9!s@'!s`1:2a!|D%:!s`3;2a!wr%;!s@'!ym1g010ZS1tQ1tO4ei2<1H!ti$<o").
Qed.
  Lemma sim_arm_BAD : sim2 eq arm_BAD arm_BAD.
  Proof. unfold arm_BAD. sim_t2. Qed.
  Lemma sim_arm_MEM : sim2 eq arm_MEM arm_MEM.
  Proof. unfold arm_MEM. sim_t2. Qed.
  Lemma sim_arm_SYNC : sim2 eq arm_SYNC arm_SYNC.
  Proof. unfold arm_SYNC. sim_t2. Qed.
  Lemma sim_arm_LENGTH : sim2 eq arm_LENGTH arm_LENGTH.
  Proof. pose proof sim_arm_DONE. unfold arm_LENGTH. sim_t2. Qed.
  Lemma sim_arm_CHECK : sim2 eq arm_CHECK arm_CHECK.
  Proof. ltac2:(KReplay.run1z (kr_t_InflatePad ()) [] "#$<np%1p%2p%3p'2g0129g001YS10g0032S11g003RS12Q11O1g013dS13Q13O4g005JS14g00>ZS15Q11Q12Q15O!s-%!sV$0C9Q15Q15f0i201spB0120O2S16Q16Q15g009mS17g00DRS18!sl$8g00E2S19Q18!sl$FKS1:g00FiS1;g015DS1<f0!sB$NNS1=O2O1Q17!sd+6gg008ES1>g008cS1?Q!s%-g009HO1O1S1@O1!s$%S1AO1S1B!si$7g016bS1C!st$18@Q1CQ1Cf0i211r!u;$1O2S1D!s>$!tE+19YS1EQ1Cg01;2S1Ff0g01<RS1Gg01=iS1Hg01>FS1If!vm%?cS1Jf1O1O2O1O2!t$&1!tS%!s}+AAS1Kg01BZS1Lg01D8S1M!t&$E^S1Ng01G5S1Og01GRS1Pf0O1Q1GQ1HQ1If!v8$Jf!t-$O1S1Q!t9%i221c!t>$2!t>30=AS1R!wc$1I5S1Sf0Q1NQ!t/$JVS1T!t/13!t/%3!t/'U!uB-0!t&,5Q18!xb%!t9+!s%$9!yq'L5S1VQ1:Q1;g00GFS1WQ!xT%Q1>Q1@O1S1XO2Q!x\%S1Y!sR%!tW,4!tW%4!tW'Z!sQ&O2!x@%LSS1[g00;IS1\!tg$g01M3S1]g01NNS1^Q1[Q1\!t\$OkS1_Q1\g01QES1`g01ReS1af0!yD%bQ!x;$T?S1cg01U\S1d!sB'e!tb,!{t$Jf5!tb'fO2Q1fO4f0O3i231w!vE$3!tG-W6S1gg01X[S1hf1g00hnS1if1O1f0O3O1i245byte!|[%4S1j!}C$SPS1k!uJ$0TkS1lO2S1mn010!s#$20000!xU/Q!zg$Q1Ff0Q1J!u0$2S1n!z@%S1oO1S1p!sW'\!y-%;gS1q!s4$!x>2!x5%8O1Q1VQ!w_,8!sR$!x?'dS1r!x<%!x/&sf1g01ZCS1tf1O1!tz3i!tc%!x-&!z[+KCS1ug01[aS1v!yu&k!|6%]JS1w!z8$000S1xO4S1y!sb/UKS1z!sX0jS1{O2S1|!s['}O4S1~!tZ1!{1&4S20i254hold!s9$5S21O4!s`&22!s1,3!s1$!sZ$!s9%!s-5S2!sI%1S25!s_,6O4S27Q1|!tO-100!|:1f0!uJ'1g00ViS28g01^JS29!v-&3!t4,:Q1mi262okn01126!uJ'S2;!tN$6S2<O4S2=!u#%S2>Q2>g00^Y!#7_&!#7Z'2?!s9%!#85$f!zM$S2@g00\`S2A!s:$!sE$!z#%!#8R$Q2=!t|$!#8$%!y?,!y9%<!#4N$!#7g$!up72<O4O4i272a1!tX$7Q14!su'2!sr&!t9&!t,71!z/,2B!t07S2CQ2CQ2<!s%$B!w1'!w:%!t/'!t#+f0!sj9DQ2DO4f0!tk$1!sb'1O!ts-BQ1BQ26Q26g00YbQ1A!wt&!u7&!vo'E!sj$C!sj$C!s%$2Q1C!|:$_gS2F!{}$3i282r!#6c$8i292r!v<%9S2G!tA,DQ1DQ25Q25g01a!#:d%Q2G!t9$2Q2A!s5$F!vC%C!uk224!#338UO2S2H!#:I6Q1KQ1LQ1M!#9#&Q!#:'&Z!#8b,!#9f1Q1R!yK$!#9\'Q!#9W&f!#9?V!#400!#7,&6O1Q1Jf6!#7,%2I!#8i-!#6{&!sr$]Q!#8U+Q1_Q1\Q1b!sl$!#7|,7!su%7!su'JO2Q2J!#7|$!#7w&jO4Q!#7#3!~xG!sH&9!ya>!wT-Q!#>t&S2KO1S2LQ2L!wZIU!wZWZ!wZef!wBX2IO2Q2I!w&hS2MQ2Mg01b^S2NQ2KQ2K!|z/Q1FQ!|v%!vD$Q2FQ2HO1O3f0!tb$!s%9g00n_S2O!|b%Q1Fg01d9f8f7f6f5f4f3f2!}/$9S2P!yb,D!yb%D!#;2&O1O2i2:3rq9!u<$:i2;3rq8!s3$;i2<3rq7!s3$<i2=3rq6!s3$=i2>3rq5!s3$>i2?3rq!u}%?i2@3rq!vS%@i2A3rq!x/%Ai2B3rq!#3@$B!tx7i2C1ii2D7ir_nexti2E7ir_havei2F6ir_puti2G7ir_lefti2H!sF$oldi2I7ir_bitsi2J5ir_ini2K6ir_outi2L6ir_retn0112C00019012D12E12F12G12H12I12J12K12L!{K%O3!y?$1Q!#5|%!|,9!{X;!#3W-2S2QO1S2RQ2R!{aH2I!{ad2J!#3}`!uS$Jf8!#3}&SO2Q2S!{y`S2TQ2Tg01eWS2UQ2QQ2Q!v\$L!vm$LQ1Mg01g2S2V!vb%!vo&Q!s6%!v6-Q2V!w:6!sD'!|L%g01hKS2W!|B&!s/+!s%22OQ1L!sv%g01i_S2Xf:f!|Y7;S2Y!tb-YO!#K^,K!vL%K!|g/!|k%M4cq1!{\%Mi2N4cq1!#@t$Ni2O3c!}/&Oi2P3c!}/&Pi2Q3c!}/&Qi2R3c!}/&Ri2S3c!}/&Si2T3c!}/&Ti2U3c!}/&Ui2V3c!}/&Vi2W3c!}/&W!uR;i2X8ic_in!|r$Y:ic!}:$!|V$Z;ic_avail!s5$[9ic_outbufi2\;!sP'!|w$]<!sQ+!s6$^;ic_tota!sa%_<!s5+!sE$`8ic_adleri2a<ic_data_typei2b6ic_msg!}j,;112X12Y12Z12[12\12]12^12_12`12a12b!|}%!}pI!}2;S!}2/S2ZO1S2[Q2[!#9vV!y6'9!y6%9!y-%!}Pa:!sr%:!}P'\O2Q2\!}PXS2]Q2]g00]>S2^Q2Z!tV&!vX+5!vX'5!vX/6!uuS;!u%%;!uug<!sr%<!uu'_O2Q2_!uuPS2`Q2`Q!#K&'2@Q!#Jq1!#H],!uZK>!tf%>!tf'a!#J%'b!u`Z?!sx%?!sx'cO2Q2cO4S2d!uc,S2e!uf>!u5<!u2%W!#M''!#X;,2fQ!u%62e!s4,gQ1hf3Q1if3!#V#&!t[$4S2g!tX;!wB&7!}G>!tp<1!tp3h!wC3=!vI%=!yw2S2i!#C~OaO2Q2a!yb1!uk02Q1if2!uk1!uh6S2jQ2jQ23!s%$i!wF'!#Qb/1!#Sj2!y5S@!uj%@!y5'kO2Q2kO4S2l!u6<4Q1if4!u6FmQ2m!#Pr'!th-2!s4'O!#S|,e!s%$gQ2gg01k=!sW,]Q2d!tV']!s%$2!uM3`Q1ag01lZS2n!#=|$O1!uW$cQ1dQ!s:-!uV+Q2l!#GD$5!#>{&C!s~:Q2ng01n4S2of3!#RQ&pO1S2q!t52!s6&!vy'F!vy%F!vy'rO2Q2rO4!t'1p!sk2!s6%!sS+O3i2c3w_rpB112cf0Q!#?sC!#J6+!uC8Q2ofIQ2Xf<f;!#=_4O;!uW%sO1S2t!tj2t!uW1!t&$Jf\!uW'uO2Q2u!uW3s!sk2!s6%!sS+!#KjAQ2O!u>9ofZQ2XfMfLfKfJfIfHfGfFfEfDfCO;Q2PO3S2v!tJ2v!u71m!u7%m!u7'wO2Q2wO4!#=N%!#I9$K!s+$J!s+$I!s+$!#VI$G!s+$F!s+$E!s+$D!#KW6!#?`%10191!#JLB!#iU$!#?f$a!s+$`!s+$_!s+$^!s+$]!s+$\!s+$[!s+$Z!s+$Y!s+$!#EM;!tU,!#A7Ei2d3w_!t\%di2e3w_!#f:$e!su&3!su,3112e12d!u4'3O!#35,!s-'!zJ+!sd%Q2A!s7,!sL,!#500gQ1hf6Q1if6!#3q&!s;32O3S2xO1!#8e21!#8e/!s-$!#m4$0elf0Q2x!#Bw+yO1S2zQ2!#e;$KQ1Lg01oOS2{f0Q1hf7Q1if7O1f3O3!#Vy+!#A/&|Q2|Q2^Q2yO!#A&,2UQ1LQ!sh'9Q1if9O1f5!sh,S2}Q2}!#K}/2{!#Kh%Q1hf:Q1if:O1f6O3S2~!#Kr$!sw$2~O!#Ka%Q!#K\L2{Q2YQ1hfOQ1ifOO1fKO3O!#Ew+M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!z0B001;0!#HAKi2f2H!#LI$fi2g2a!#L;$g!s+$7O:f2f0O6!sF'h2a!#LN$h!sF'g00mCS3!y`1lQ1l!v'$1Q1lO2O5S31i2i1b!tq$i01!#dB$pB212i!x5,!#?J<pQ1pQ22!s%$NQ1o!s%$!#Z+8J!s0&O1!#Z5$1n!#Z5CQ!#Z0,Q2P!sj$P!#4Q$!wv&:!s+$!#j,$<!s+$!#j'$>!s+$?!s+$@!s+$A!s+$B!#4G=!#WmX\!v6'\!v6/qQ1qQ21Q21g00[C!uH'2Q1\!~W-\f1!s=$!#f:00!#M,3!#qZ?sf3Q1tf3!#q<AyQ!#p%:!#3:/!#KhA!tXB2Q1tf2!tXZS32Q32!#JeI!tWB5Q1tf5!tWT!s~22f!#ue4Q1r!#o^,!t7>2!t7?!w:,VQ!#HM+!t411!t4,4Q1tf4!t47!$#f'!sd$!#oc?!tU6S33Q33!#ocAuQ!#wS$!s-'xQ1xg0211Q!#wk'!{t$3!tI1wQ1w!}w$8Q1wO2O!#Y\$fi2j3a!#Z`%j!u{%O:!tL>z!s%$}Q1}g00o9!t=<{Q1{!t='{!#51$!w&%f!t91!#5@,0!#5@&!#6J0k3a!#\B%k!s['!sG1l2a!#\U$l!sF'!t7-g!s:6h!sn9m2a!s2%m!sZ1i2n2a!vM%n!s@3o2a!uM%o!s@3p2a!#Kk$p!s@'!#T%;!#nB,!#D/%Q2F!zo$!#7N&!s2$!#6f,1!xW&!#nXC!sv-3!sv-3!sv,O!#nwS!sz-4!sz-4!sz6!#sr`Q2Ff5!t0-5!t0'!#YY_Q2Ff6!s|-6!s|'S35O2Q35!#YcA1!#t'I!u],2LQ2MO4O4e!z//!s+$!#?+$9!yM,q2a!{S%q!yM+34!#>M88!yd+!#:b,8f!vx%!#~w0;!w1-f2Q2:!uI%!$$S,!#5X+!sc62;O4f1!#FC<28Q29!s--1!$%o+!s2/g00dK!sH,1Q2Ef9!v'-!ui-1!ui&!tl&!vV4!sQ+!}y1r2a!z7%r!sq+!uC0g022PS36Q36O4ei2s1H!vl$so").
Qed.
  (*     speed (         ,        k85-k93): sim_t2 over arm_COPY met its three writes with the copy length's nested [if]
     inlined, and the Qed took 4.2 s; the register write alone, proved by cbv over the setters, kept 2-3.5 s of kernel time
     even with the length a variable. Now: the writes once, the length a variable (copy_tailP), the register write by its
     explicit record (change) and one rewrite: each Qed ~0 s. Statements of the old names unchanged. *)
  Definition copy_tailP (put next copy : Z) : AM unit :=
    (uc (fun c => icset_outbuf c (arr_blit (ic_outbuf c) put (ic_input c) next copy)) ;;
     ur (fun r => irset_put (irset_left (irset_next (irset_have r
             (wrap32 (ir_have r - copy))) (ir_next r + copy)) (wrap32 (ir_left r - copy))) (ir_put r + copy)) ;;
     us (fun s => iset_length s (wrap32 (is_length s - copy))))%am.
  Definition copy_regsP (copy : Z) (r : iregs) : iregs := irset_put (irset_left (irset_next (irset_have r
                 (wrap32 (ir_have r - copy))) (ir_next r + copy)) (wrap32 (ir_left r - copy))) (ir_put r + copy).
  Lemma sim_copy_uc : forall put next copy,
    sim2 eq (uc (fun c => icset_outbuf c (arr_blit (ic_outbuf c) put (ic_input c) (next + 4) copy)))
            (uc (fun c => icset_outbuf c (arr_blit (ic_outbuf c) put (ic_input c) next copy))).
  Proof. intros put next copy. apply sim_uc. ic_eq. Qed.
  Lemma sim_copy_ur : forall copy, sim2 eq (ur (copy_regsP copy)) (ur (copy_regsP copy)).
  Proof.
    intros copy. apply sim_ur. intros r.
    assert (A4 : forall n c : Z, n + 4 + c = n + c + 4) by (intros; lia).
    change (copy_regsP copy (padr r)) with
      (mkIR (ir_next r + 4 + copy) (wrap32 (ir_have r - copy)) (ir_put r + copy) (wrap32 (ir_left r - copy))
            (ir_hold r) (ir_bits r) (ir_in r + 4) (ir_out r) (ir_ret r)).
    change (padr (copy_regsP copy r)) with
      (mkIR (ir_next r + copy + 4) (wrap32 (ir_have r - copy)) (ir_put r + copy) (wrap32 (ir_left r - copy))
            (ir_hold r) (ir_bits r) (ir_in r + 4) (ir_out r) (ir_ret r)).
    rewrite A4. reflexivity.
  Qed.
  Lemma sim_copy_tail : forall put next copy, sim2 eq (copy_tailP put (next + 4) copy) (copy_tailP put next copy).
  Proof.
    intros put next copy. unfold copy_tailP.
    eapply (sim_bind eq); [apply sim_copy_uc| intros ? ? <-]. cbv beta.
    eapply (sim_bind eq); [exact (sim_copy_ur copy)| intros ? ? <-]. cbv beta.
    apply sim_us.
  Qed.
  Lemma sim_arm_COPY : sim2 eq arm_COPY arm_COPY.
  Proof.
    unfold arm_COPY.
    eapply (sim_bind eq); [apply sim_gs| intros s1 s2 <-]. rnorm.
    match goal with |- sim2 _ (if ?b then _ else _) (if ?b then _ else _) => destruct b end; [| apply sim_set_mode].
    eapply sim_bind; [exact sim_gr_id| intros r1 r2 Hr; cbv beta in Hr; subst r1]. rnorm.
    match goal with |- sim2 _ (if ?b then _ else _) (if ?b then _ else _) => destruct b end; [apply sim_leave|].
    refine (sim_copy_tail _ _ _).
  Qed.
  Lemma sim_arm_COPY_ : sim2 eq arm_COPY_ arm_COPY_.
  Proof. pose proof sim_arm_COPY. unfold arm_COPY_. sim_t2. Qed.
  Lemma sim_arm_STORED : sim2 eq (arm_STORED iv flush) (arm_STORED iv flush).
  Proof. ltac2:(KReplay.run1z (kr_t_InflatePad ()) [] "##;bp%1p'2g023og001YS10g0032S11g003RS12Q11O1g025YS13Q13O4g005JS14Q11!s%$!sI%Q!sQ,78S15Q15Q!sl$9mS16!sR%g006gg008ES17g008cS18Q!s%-g009HS19O1!s$%S1:!s,%;O1S1<!sl$6g00;IS1=!sw%;gS1>Q1=g00DRS1?g00E2S1@!t[&0FKS1Ag00FiS1Bg00GFS1Cf0Q!tO$ICS1DQ!s%N!th+!s$;S1EO2g028VS1Fg00lCS1G!t=$Q1:O1S1HO2Q1EO2O2!tm$KCS1Ig0294S1JO1Q!vI-=AS1Kg00>ZS1Lg02:eS1Mf0Q1Cg01<RS1Nf!w>$!ss$i201spB0120O!w]%!so,UKS1O!s:2ViS1Pg02<GS1Q!sX&?Q!vU+1L5g02=cp,2ivO1Q1Bp,5flushg02?HO2O2S1Rg02@`S1S!xo&3n010!s#$20000pB0000S1TO4!s1'U!s1,VO4!sU01S1Wi214hold!u>$1S1X!sU,Y!s1,ZQ1Zg02B=!z?/f1f0O3S1[Q!zW;Q1<!s%$YQ1Yg00YbQ1;!uo&1Q!s^&=!s^'=!s^/>!s%$XQ1Xg00[C!sM$=!sM%!tE%g00\`!s4$!s?$0!tL0W!vw-Q1AQ1BQ1Cf!xs%Q1FQ1Gf2Q!y,0Q1IQ!x{0Q1KQ1LQ!xl&Q1Nf3!xg+!xb%S1\O1S1]Q!vv5O4i222a1!sO$2!tP,1!tP/1!tP3?!s%$!u@1!u=+f0!tqF4!tq2O1!tk6S1^Q1^O4f0!w~<g00`4S1_!t>&!s-'1Q1Pg00aQS1`O1!y2'aQ1ag00bk!sL,1Q1[g00dKS1bQ1`O1i232H0!tc$3i242a4!s2$!s+%2O:!yX>]!s%$VQ1Vg00]>Q1\O!yX2!s^9O!s%$UQ1Ug00o9!sYGPQ!}N%!s-'T!s%$bQ!}d+!sf%R!wqF!}V:S1cQ1cO4f0g02C^!sf-O2fDi251bn01125!~/,2125!vW'62a6!s2$6!vW'!s@'72a!sL%7!s@1!w,1!t&&1!xw%!t&%f2f0O6!sn'82a!sZ%8!t0392a!x/%9!s@3:2a!z-%:!s@'!v91g02E<p,2iv!#5#&O2S1dQ1dO4ei2;1H!tX$;o").
Qed.
  Lemma sim_arm_TYPEDO : sim2 eq (arm_TYPEDO iv flush) (arm_TYPEDO iv flush).
  Proof. ltac2:(KReplay.run1z (kr_t_InflatePad ()) [] "##O5p%1p%2p'2g005JS10g00>ZS11g0032S12g003RS13Q11O1Q13Q12O1g00C9Q11Q11f0i201spB0120O2S14Q14Q!sf$DRS15g00E2S16!s^'FKS17g00FiS18g02F\S19f0!sB$NNS1:O!sN%9mS1;Q12Q12g0278S1<!s1$0ViS1=g02H:S1>O1pB0000S1?O4S1@Q!sZ,06gg008ES1Ag00ICg009HS1BO1O1S1CO1S1D!sR$;g00;IS1E!t9%IVS1FQ1AQ!sQ'GQ1E!s~/=AS1H!uX$2K0S1If0f1O2!uw&1!sy%!u/+LPS1J!st/K!sG'E!s/$FQ!tm$8c!sG+LO1S1M!tB'5!sL$5Q16Q15O1Q18f0Q1:O!t3+5Q!v+$MnS1N!tL$g00SPS1OQ15g01]jS1PO2S1Q!vG'RO4S1S!sz5!tq&!t#/Hg02OKS1T!uM0!t@&PlS1U!s?&!sr+g01L5g02=cp,2iv!t'$p,5flushg02?HO2O2S1V!sr-JQ!ui%W!vO%@`!so$!t|'XO4S1YQ1Qn010!s#$20000!sE'ZO4!s1'[O4S1\!uN5L!vJ4RGS1]O1Q!v%%^!sD+g00KCS1_g02ScS1`!sI+a!tK1!s4>1!t3$!tQ%2O1f0Q1WQ1O!w]%TkS1bO2S1ci214goonn01121!sp'S1d!y\$1S1eO4S1fi221t!s9$2S1g!ua,h!s1,iO4S1ji231v!sO$3S1k!sD,lO4S1m!tp1S1n!zj%S1oQ1og00^Y!~%'!}|'!s6%!~L$1f1f0O3g00\`S1p!s7$!~=%1YS1q!vX$!~s%Q1n!uq-Q17Q18Q19f!s3$!~5$Q1@Q!t]3O4i242a1!tI$4!s\,1!s\-!vq%!t:1!w&0!s}5S1rQ1rO4f0Q10!}D%!sb,!s-'<!s%$?Q1?g02B=!sM/!ul%S1sg00dKS1tQ1>O1i251H!tx$5i262a!vO%6!u2%O:!t9>D!s%$lQ1lg00YbQ1C!|I&2Q1s!s^$E!s^'E!s^/G!s%$kQ1kg02UJS1u!#3S+!sZ$E!sZ%!t~'vQ1p!s5$!s@$!vQ1j!#4G'Q1H!xN$If0f3!#4j-iO4!yT$!wQ$!uC<!sc,2!sc'S1wO1S1xQ1xQ1iQ1ig00]>S1yQ1w!u`3!s{9K!s%$hQ1hg02VgS1z!u`/!vHEM!s%$g!s%$uQ1L!v>,!v2?f!#6d:2!#6d%S!s>5!#6$&S1{Q!#3x32!#3x%^Q!#3=Pe!w@25!tu'5!u[/!t90!|/%S1|!tt51!#7v-\!sC5!tqVS1}Q1}Q1e!s%$|!}L-5!tv,!t6+f0!tc53!tc?3!tc$S1~!tfT20Q20!~H/5!ys0!t-$=Q!#;d$!s-'R!s%$t!s4&!ys&g00mCS21!uH0PQ1Pg00n_S2!t%%PO2O5S23!~e'72a7!s2$!s+%4S!~h%{!v?F!uz34!w_JS25Q25!uiBHQ!#=N$!s-'[!s%$yQ!#=d'!}F/!vQ9U!s-/Z!s%$tQ!#>3'!sf%V!u^F!#=V4S26Q26!u8BW!s%$X!s%$z!#>d$27!wt-2C^!tB-!#48%5i282a9!s2$8!#7?'23i291bn01129!tS'pB2129!s\':2a!sV%:!s\'!s@%!xJ/O:Q1~!ugF!x/5S28Q28!zdE]!s-/!zd+]O1Q!#9W-!sb6_Q!#@?$!s-'RQ1Rg0211!s6%24O:!ut&1!ut/!s:-101!s:40!s:'!uk'3Q15!#9b$Q1p!s2$!v&'!#6S,d!v,'2O1f2!x4$c!#@y0!#5A+!sc7dO4f1Q27Q21!sA0bQ1bQ2!xn%bO2O5!x>1f2f0O6!w|7!s@/i2;2a!s2%;!xX1i2<2a!s`%<!s@3=2a!u%%=!sz9>2a!~p%>!s`1!s+$!#>_'!vx7!sn1?2a!{-%?!sZ'!v>1g02XHp,2iv!#G}&O2S29Q29O4eo").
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
  Proof. ltac2:(KReplay.run1z (kr_t_InflatePad ()) [] "#$%lp%1p%2p'2g005JS10g00>ZS11g0032S12g003RS13Q11O1Q13Q12O1g00C9Q11Q11f0i201spB0120O2S14Q14Q!sf$DRS15g00E2S16!s^'FiS17g015DS18f0!s:$NNS19O2g00ViS1:g02YhS1;!sB$9mS1<Q12Q!tY$6gg008ES1=g008cS1>Q!s%'g009HS1?O1O1S1@O1S1AO1S1BO1S1CO1S1D!sm$<g00;IS1E!sx%;gS1FQ1EQ15Q!tt+1L5S1Gg00FKS1HQ17g00GFS1IQ18f2O1Q1=!tC$!t;&JO2Q19O!s?$7f0Q!tl$ICS1KQ!s%0!t{+!s5+KQ1AO1!s$;S1LO2S1MO2Q!uz'!tu-!te$2[ES1N!tb%9O2S1Og00=AS1P!wJ$2\dS1Q!ta$!tV-?!t,'RO1S1SO2!x+%S1TO1S1Ug00SP!v<%TkS1VO2S1Wn010!s#$20000!vh%!ta'!t:%0elS1Xf0g02^E!sz,YO1S1Z!sW/g00R6S1[!u+%!s>0UKS1\!s4$:g02_gS1]O1pB0000S1^O4!s1'_!s1'!s9,`O4!sp$!xF%2IVS1a!um$!xt$bO1S1c!xV32aCS1dQ17Q!xI%3!xI&?O1!xA&Q!xm&2a`S1eg01E^S1fg01G5S1gg02b@S1hf0Q1bO2S1ig00lCS1jf1!s8$O!yC'KQ1R!w:%k!yC+S1l!{[$KCS1mg02cVS1nO1!u<+Q!u7&!{2$oO1S1p!u71!tk%f0g00IhS1q!t<%mg00L_S1r!sq&!vy%2LPQ!sk%s!w:'!t2%p!v34eAS1tp,2iv!sh&!wl%4!s/$!tK-dg02f]S1uQ1SQ1g!ui&S1vO2Q1G!tk%Q1Nf0!z[+wO1S1xQ1u!s=+v!vB$2!u+$2g:S1y!u+-!t<0w!y~%Q!{5%gf2!w#&!#4$%1Q!zb?g02hbS1z!uL$!|$%j;S1{f0Q1h!xa'Q1gf3!u:&|!t%-2!sp/!{T+@@f0!uM$!{O'}O1S1~!tD11W6S20g02k[S21!{U,!wA%!#3~$!t#+:!uf$E!vW'I!}m&>!s%1B!#3$/22!ye+g02m?S23g02n\S24!v+1!tJ&\!|E'S25i214hold!u7$1S26!|[+27!s1,8!s1,9!}+,!t'01!vG&4S2:Q2:!sB-101S2;i222b4!sK$2S2<!sw,=O4S2>!sr1S2?!sP'@O4S2A!sE1i232b8!sH$3!tU01!tU&1!ts;S2B!wq&2CQ2Cg00^Y!#:b&!#:]'2D!s9%Q13Q11f1f0O3S2Eg00\`S2F!s:$!xn%1YS2G!vr$!#;Z$Q2B!#7C0!#8z'9O!xK%;!{A0D!xz7!sf-!|O+IQ18f4O1Q!#9^/!#8c<Q1N!sU%!tF$U!{~6!#6%-Q!#5l2Q!#5g-5O!#5g4l!}e$Q1nO1Q!wd3!w^GS2H!wa3O4i242a!sO%4!vZ&1!u:+5Q15Q!w31!t~,f0!v{d5!v{Q5!v{j6!v{v!{[5IQ2IO4f0g00dKS2J!vI&0!uT'!vo'!s-'DQ1DQ2HQ2Hg00YbQ1CO1!sR/!{z'K!sj$E!s>'E!sj/F!w9D6!w9Q6!w9j7!w9nS2LQ2Lg00[CS2M!tC$E!v%%!vA'NQ2F!s5$Q1E!z~<!v839!v81S2O!v;C9!v;&S2P!v>7S2Q!vAO:!vA4S2R!vDW!uZ22OQ17f2Q1L!#>/$!uE'2Q!s/$!uT+!#DY/Q1[!#4z$!#Cw42S!uIC2R!vw'eQ1fQ1gQ1iQ1j!#=z%!z5%!#Bl+!uVDS2T!uY3!t[$124!x238!x21Q17f1!uo+!#4|C!xW<:O!{l?!vc@5!vc8!y'L;O!#G?8!vy34!vyY!vv3S2UQ2UO4f0!#4W<2Q!s%$S!s%$P!vuF!|$7VQ2V!#5s%]>S2WQ1TO1g00mC!sn0VQ1Vg00n_!s<$VO2O5S2Xi251bn01125!sx'pB2125!u$&!#5y%!#6e8Z!wk66!wk0S2YQ2YQ2WQ1YO1!szG[!z7%!s,&_Q1_!sd$1Q!#NU$0gMg00hn!#S|%jMS2ZQ1Eg00jmS2[f9O1Q!s8$Q2[Q1jf9!x;%1g00lcQ1EO1O3O3!#HB0!tcE\!s%$^Q1^g00o9S2\!s\,2JQ1]O1i261H!sz$6i272a7!s2$!s+%4O:!s@'82a6!s2$8!s@392a5!s2$9!s@3:2a!}Z%:!s@'!#:U=cQ1cQ2TQ2Tg02UJS2]Q1bO1!#8%%!#7uJ!|E-=O!#6J4^!|H96!#K?$2_!|KN!#5F2!t%5h!#M=%Q!s~P!#5,+!uB-<O!~aDh!#Oi%Q1jf5!~h<!}_D!td:S2`Q2`!~s@g00`4S2a!sg&!s-&1!#VM$0aQS2b!#VM'2cQ2cg00bkS2d!sO,!zV'!sP&126S2e!yr1!yX>pQ1pQ2@!s%$]!#Sv$2f!yVF2?!x:0H!#;q%!#U$&Q1rO1Q!#M@2!wm,H!#9X%!sV&!w$G!sw7S2gQ2g!#6uAa!sb&!s-'c!s%$d!s4%!v`&e!}]1!~|>sQ1sQ2=Q2=g02Vg!vQ$!wN,!w/C<!s%$!w#H;!w#0!#X,GQ!#X$%|O!#Wv$!#W_/|!#W_'Q!#WZL!#;e$S2h!#W]IQ!#WX+Q!#WS5!|r%S2i!#WS/!#TUBS2jO4S2kQ2k!#@\:!v=,!#@;F!v^B2h!v^62h!v^T2i!vTi!#6h&l!vTPO4S2mQ2m!#@72nQ2n!|@+1!vF'!#jJ,!v8$4Q2j!s%$!#V]&2EQ!#VL+!#9C@!vc%lO2S2o!vf5l!zFW7!#^z1S2p!vp_8!vp&q!vp:S2r!vs3!u[2!uP&HQ1OO1!uU&2!uULOQ!u66S2sQ!tF5!#:y/!vx%iO!#c50!#Vv&!tW+1O1!sL$O2!#:]J!tx<!t/$3!t/&!{C0q!#b#'2tO!{F`!#C=$S2u!{FJS2vQ2v!#8DDy!s-/!#8D'!ua$!#8D%i2;2a!#;m$;!#8JD2s!s%$rQ2rQ1O!vwF!vL-u!~i>S2wQ2w!uF$2WQ!vl$2X!#Hu%1!sI%!#HuL!w0@:!#@r&!x%+xO2S2yQ2yQ29Q29g0307Q2xO!#GPG~Q1~Q28!s%$WQ1}!s\H20Q21!s-/7Q27g031[Q!#h?'!#<:AFQ1FQ26!s%$M!#<:F5!zI-!#i'32Q!#hb,Q23Q!#hXB!}I,!v8<!t341!t3CS2zO1S2{Q2{!t</!s202JQ2z!vA/2\!tX$6i2<3a1!te%<!{/'f2f0O6!sG'=3a13!s3$=!sG'!sA'>3a1!y#%>!sA3?3a1!#9F$?!sA3@3a1!#hU$@!sA1!s+$!|]+!{-01!{-%!th1A2a!#BW$A!sZ'S2|Q2|!s`-1!s`7!s+$7!tJ68!tJK!s+$9!sTP:!sT6!tl8i2B2a!w7%B!tr1i2C2a!vX%C!tJKi2D2a!wj%D!sZ'!{K1g033KS2}!#A?&!s0+O4eo").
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
  (*     speed (         , timed in       k91): on a bind whose first program is an [if] (codelens_body's
     `do lc <- if code_val here =? 16 then .. else ..`), sim_t3 first tried `exact sim_gr_id` and `exact sim_aget`; each
     failed only after 4.7 s of unfolding. sim_t3h sends such a bind straight to the cases that sim_t3 then took (the leaf,
     else sim_t3h on the [if] itself); every other goal goes the sim_t3 way. *)
  Ltac sim_t3h :=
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
        | |- sim2 _ (abind (if _ then _ else _) _) _ =>
            first [ eapply (sim_bind eq); [solve [sim_leaf_h]| let H := fresh in intros ? ? H; subst]
                  | eapply (sim_bind eq); [solve [sim_t3h]| let H := fresh in intros ? ? H; subst] ]
        | |- sim2 _ (abind _ _) _ =>
            first [ eapply sim_bind; [exact sim_gr_id| let H := fresh in intros ?r1 ?r2 H; cbv beta in H; subst]
                  | eapply sim_bind; [exact sim_aget| let H := fresh in intros ?w1 ?w2 H; cbv beta in H; subst]
                  | eapply (sim_bind eq); [solve [sim_leaf_h]| let H := fresh in intros ? ? H; subst]
                  | eapply (sim_bind eq); [solve [sim_t3h]| let H := fresh in intros ? ? H; subst] ]
        end
      | solve [sim_leaf_h] ].

  Lemma sim_arm_MATCH : sim2 eq (arm_MATCH iv) (arm_MATCH iv).
  Proof. unfold arm_MATCH. sim_t3g. Qed.
  Lemma sim_arm_DISTEXT : sim2 eq (arm_DISTEXT iv) (arm_DISTEXT iv).
  Proof. pose proof sim_arm_MATCH. unfold arm_DISTEXT. sim_t3. Qed.
  Lemma sim_arm_DIST : sim2 eq (arm_DIST iv) (arm_DIST iv).
  Proof. ltac2:(KReplay.run1z (kr_t_InflatePad ()) [] "##V&p%1p%2p'2g034ig001YS10g0032S11g003RS12Q11O1g036US13p,2ivO1Q!s0+O4g005JS14g00>ZS15Q11Q12Q15O!s-%!sd$0C9Q15Q15f0i201spB0120O2S16Q16Q15g009mS17g00;IS18Q11g0386S19g039SS1:f0!tV$;5S1;f0O1O2Q18Q17Q!sT&0DRS1<g00E2S1=Q18!tG$FiS1>g00GFS1?g03<WS1@!sq%08ES1Ag008cS1BQ!s%'g00ICS1CQ!s%$g009HS1DO1O1O1S1E!s/%!s3%FO2g00NNS1GO2S1H!t\'8g03>5S1IQ1:f1O1f0!t{,1!sE$2LPS1Jg03?RS1Kf!sv&L!sE$!sK+3A2S1M!w0$Q1Kf2O1O2S1N!ud%SPS1OQ18f2O2S1PpB0000S1QO4!s1%O4i214here!w3$1S1RO4Q!sY%!w@$Sn010!s#$20000!tn-1Q1JQ1K!w'$1!ta-1Q!t\-1!wH%1Q1<Q1=!xV'FKS1TQ1>Q1?Q1@f2O1Q1AQ!v|-!s%'D!vf,!ur%UO2Q1GO2!sm$KCS1Vg03BPS1WO!tO,g00=AS1X!yH$3D:S1Yg03E[S1Zf0g03G=S1[f3!ti%!tP$3!tP&EO1S1\O2O2!z:&!uO0g00ViS1]g03H\S1^!sD&!{L'!v{'_!v{'S1`O4!v^1!w<'!s-'S1a!w?'b!s<$121O4S1c!tN%S1dQ1dg00^Y!|$'!{{'!s6%!|S%f1f0O3g00\`S1e!s7$!sB$0!|u'!wh$c!{m+Q19Q1:!w>%;!yH%!|4/!ws'8O1Q!zm-Q!zh%3!zh'!y@$!y64!u=-O4i222a1!s6$2Q14!t,'2!t&&!th'9!{h&Q1;!yH%S1fQ1f!tbM2!tbJS1gQ1gg03J:S1hg03KcS1iQ!s%7g03LB!z=1O1S1j!ty+8g03LaS1kf0!vd+i234hold!t<$3Q1KO4!wL$8!uj,fQ1fO4e!u5'2Q18!x,%S1lQ1e!s5$!s@$!x'1!u}H5!u}D!so9!}?0F!|q&!t'72O2S1m!w^'!tv%!~c$3!~c28!~c/4!xA%nQ!#3~-!wW'oO4Q1P!ty6!sI&!yN?!u961!u9/S1p!u<34O1f1!#6f0!u9&2!xO%q!u<;3!u<%r!u<6!#61'1O2!u@1S1sQ1sQ1b!s%$p!u%$<!y%3!u=+f0!t}36O1f3!t}84!w8?5!~1%!tw=3O2S1t!tz3uQ1uO4f0!w9'8!w90!s-$m!s%$o!s%$hQ!{u%5!{u&1G5S1vQ!#6Z$g00lCQ!|+%!v^'!#6i%O2O2!vp+!#6i%3!sh%<R!sT/!#9S$2O1!u4,!vX1mQ1m!|[-!|O4!sQ-!v\16!x[%w!v_;7!x[%x!vb0!sP-!s_2x!s/$!vx$4!uG$!#83/!{001!td'1!vu/J!w|'1S1yQ1y!tf;6!#<>'t!t41S1zQ1zg02VgS1{!st+!sQ$!|@&!#3m&|!tV>!t8,8!ux%}Q1}!uS,5!uS'S1~Q1~g0307S20!#<W$N<S21f0g00AaS22Q1vg03O\S23f0!x<%9!x<%!#<L-!#5<0}Q1}!x>$!u+%|g00mCS24!x8-f7f7g00n_S25Q18f7O2O5i242H!#;a$4i252a5!s2$!s+%2O:!s@'62a!wR%6!s@'f2f0O6!sF'72a3!s2$7!sF'Q!tK12f2Q!tF%2!tF%81bn0112801020100pB2128!zP<!uc-a!xP'1Q!#3|/1Q1r!s+$!#Ai'Q!#Ad-4O1Q!#A>,Q1VQ!#A4/Q1XQ15Q1YQ1Zf0Q1[!~l'!sd$!}b$!#@p1!#@4C!{#31!yO0!s-$LQ!#En/1Q1N!u:>3!u:T4!u:-4!u:US26Q26Q!|$%1!|$/|!uK>n!s%$!u<<5!u<T6!u<-6!u<MS27Q27Q!|w$Q21f0Q!|m$Q!|h,5!|hCnQ1n!|h/!u?07!u?3!#:D'!#<[31!#:D$!u`D:!u`-:!u`GS28Q28O4f0g0211!t-&!wa<!t>39!t>-9!t>2S29O1S2:Q2:Q1`Q1`g00]>Q2!sN$!xtE]Q!#Ia$!s-'_Q1_g00dKQ!#Iy'1Q1|fF!#3L&92a!#3F$9!#4-2:2a!#3r$:!s@'!#3C,001!#3C$!sT%!s+$!#4p1!s+$!#4j7!s+$7!s@7i2;2a!#5r$;!sF9<2a!vH%<!sF'!xj1g03Q:S2;!#U-&!s0+O4ei2=1H!u,$=o").
Qed.
  Lemma sim_arm_LENEXT : sim2 eq (arm_LENEXT iv) (arm_LENEXT iv).
  Proof. pose proof sim_arm_DIST. unfold arm_LENEXT. sim_t3. Qed.
  Lemma sim_lenlens_while1 : forall k, sim2 eq (lenlens_while1 k) (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; sim_t3. Qed.
  Lemma sim_lenlens_while2 : forall k, sim2 eq (lenlens_while2 k) (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; sim_t3. Qed.
  Lemma sim_codelens_body : sim2 eq codelens_body codelens_body.
  Proof. unfold codelens_body. sim_t3h. Qed.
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
  Proof. ltac2:(KReplay.run1z (kr_t_InflatePad ()) [] "##z0p%1p%2p'2g03RXg001YS10g0032S11g003RS12Q11O1g03TCS13p,2ivO1Q!s0+O4g03UcQ10Q11Q!sT,WKg01M3g03Xig03ZDg03[ff0O1O1O1i201wpB0120O1S14Q14O4g005JS15g016bS16!sw$6!s%$2Q16f1g01_gS17!sl$3i212r2!sk$1i222r1!s2$2S18!tV,18@!sj%f0i231r!sI$3O2S19Q19Q16g00DRS1:g00E2S1;!s^'L5S1<Q!s%$g03]DS1=!uh&g03^bS1>g008ES1?g008cS1@g00ICS1Ag009HS1B!u`%S1Cg03_?S1D!u,$2O2Q1>Q1?Q1@Q1A!s+$!s%2!s`+E!s,%FO1S1G!s;'Hg01?cS1I!su'g02f]S1Jg03`]S1Kf0O1!t-$EO1S1L!sI%09mS1M!vp$1Q14!s+$Mg00>ZS1NQ!x[$C9Q1NQ1Nf0i241s!vH$4O2S1O!s>$:Q!v;+0FiS1Pg03b;S1Qf0O1g02n\S1RO2g03cYS1S!vK$g03e7S1T!uJ%2S1Ug00SPS1V!tA%TkS1WO2S1Xn010!s#$20000S1Y!tM%S1ZO4pB!s:%[O4S1\Q!u=,!t3'0NNS1]O2S1^!uO%!u#$1Q!u0&Mg00;IS1_!tC$386S1`g03eUS1a!u3%3g6S1b!vo%Q1_!sh$_!sh$!ul%_O1!xv$0FKS1cQ!ur$<WS1d!w2%]O2O1!s<$0GFS1eQ!s?'?!xG1A!s%'!xP+f!s/%!s3%gO2!sr%2S1h!tR'_g03>5S1iQ1af1O1f0!tq,1!sE$2LPS1jg03?RS1kf!ss&l!v$'!sK%3A2S1m!vN$Q1kf2!wU%n!sE$VQ1_f!tD$o!w1'p!w<'O4i254here!wW$5S1qO4!sY&0O2S1r!x$1!ti-1Q1jQ1k!~Q%!t\-1Q!tW-1!w9%!sC,g00=AS1sQ1Ng02:eS1tf0g03G=S1uf3O1O!~Q%4!sz&!zU+Q1PQ1df3!wW&g00ViS1vg03hWS1wO!sR1c!sU$e!sX+?Q!|u%x!wJ'!t}/U!s+$vQ1RO1!v@'yO4S1z!szCGO1S1{!sz+g00KCS1|g03j1S1}!t40!ui%3D:S1~f0!so&4!so&fO1S20O2!ut2!sc+vg03kaS2!w1'!#7E&!t}&22!|U+23O4!wz1!s401!s41!xt'!s-3S24!y#&25O!s1&O4S26!}n&27!t?,8O4S29!s~1S2:!#71$S2;Q2;g01a!#7O%Q18f!{L$g00\`S2<!s:$7f!uP$6!#9^0Q2:!wH0!#7W%Q!#7R'Q1>Q1CQ1D!{X%!#6z%HQ1I!s7,JQ1Kf!x_$L!s7%\Q!t|3!uX&2!t0@1!t031!t001!t0+S2=!u+$:!uC2!u@,f0!tT7S2>Q2>O4f0Q15!xg'!sb'!s-'4!s%$[Q1[f4!sJ/!vr$3S2?!sb$N!s>'N!sb/O!s%$ZQ1Zg00^Y!#8]&!#8X'2@!s9%!s`%!sx'AQ2<!s5$!s@$!uH1Y!}W3Q!w0%RO2!|e$!#8F1O4i262a!#=_$6!sW&1!sW+!vRD!sx5S2BQ2BO4f0g0307S2C!|t%N<S2Df0Q!#::'!|e,!t-1UQ1UO4eS2Eg00mCS2F!sE0WQ1Wg00n_S2G!s?$WO2O5i271bn01127!tW'pB2127f2f0O6i282H!u[%8i292a!w%%9!um%O:!s@':2a!tf%:!s@'!xg>^Q1^Q28!s%$CQ1NQ!uV%]!uQ=^Q1^O4e!sw&!y0E27!s%$!xs'!xg?26!#<2,`Q1a!xe%b!}+%!#<Q;!#;<+Q!#;7$3!#;7&qO4Q!#9b3!#4%-!s0&6!u;$_!tZ'_!u;/`!#<1%Q1b!}R%S2HQ2H!t\M2!t\JS2IQ2Ig03J:S2Jg03KcS2KQ!s%7g03LB!#>C+!#>I%2L!ty+_g03LaS2Mf0!v^+i2;4hold!t<$;Q1kO4!wF$_!uj+!uO$!xJ$_!s=+!}f'N!w}$_f1!s@$!y%1!u}H5!u}D!so9<!#;i&d!x|%!#Am&!#;1%!s3$!#A:+!tD72O2S2O!ww'!u7%jQ1kf3!#?J1_!#?J-4!xZ%PQ!#@e-!wp'QO4Q1o!u:6!ygF!uR91!uR61!uR1S2R!uU34O1f!|%-!uR-2!y%%S!uU;3!uU%T!uU6!#C1'1O2!#5n2UQ2UQ25!s%$R!#6Z,!y[,!uV,f0!t}36O1f3!t}84!wQ?5!~]%!tw=3O2S2V!tz3WQ2W!#;>'_!tr0!{W'O!s%$Q!s%$JQ!|O%5O!|O%1G5S2XQ!#Dn$g00lCQ!|^$2X!v^&!#C9%!z5%!vp&!#66%;!sh%<R!sT/!#FS$2O1!u4,!}51OQ2O!}5,!}%5!u7-!v\16!x[%Y!v_;7!x[%Z!vb0!sP,!s_22Z!s/$!vx$4!uG$!#CK/!{I01!td'1!vu-!tc%5!tc%[Q2[!tf;6!xG%1Q2V!t41S2\Q2\g02VgS2]!st+!sh$!#9k'!tJ9!t+,8!ul%^Q2^!uG,5!uG'S2_Q2_!#;<,g00AaS2`Q2Xg03O\S2a!#NN$kf9!w~%!#;[;!t2$!#;[/2F!wu-f7f7Q2GQ1_f7O2O5!#=@&<2a!#Fx$<!#=@&!s@'=2a!sL%=!s@'!#>B$!sF'>2a!wL%>!sF'!t@22f2!t@&2O2O5!#?<%10201!#?<&!y}<!uN-!y;+1Q!#3Q/1Q2T!s501sQ1NQ1tf0Q1u!}g%!vJ,!#N/5!|s$]O2Q1vQ!#M}>!sN$!#Mu-z!sP@!#MK+Q1|Q!#MA5Q!#M<,6O1Q!#M41!#LUh!|03!#BV5lQ!#Sr/1Q!#S\%!vn94!vnD4!vnJ4!vnL4!vnT5!vnyS2bQ2bQ!~e%1!~e8!w#52PQ2P!vp>6!vpD6!vpJ6!vpL6!vpT7!vpqS2cQ2c!#I_-2`Q2XQ!#5?+5!#5?BPQ2P!#It3!{I9!w608!s{,S2dO1S2eQ2e!w?88!w?J8!w?L8!w?T9!w?iS2fQ2fg00]>S2gQ2dO!zz/!ud$:!ud+!#Q^C!v,A<!v,L<!v,1S2h!v0F=!v0cS2iQ2i!#SZ$0dKS2j!uE&!th-;!u:3!v2D!u[<=O!xbS>!uX2S2kO1S2l!u^DS2mQ2m!#YXAU!s%$yQ1yQ2E!xs,2j!#aV&128i2?2a8!s2$?!#=n+h!u}F!uSD?!x,GS2nQ2n!wi%211!sz&!#6a;l!s%$3!s%$gQ2kO!{C/!v#<vQ2!s-/22!s%$jQ!#bc'1Q2?fS!v0'@2a!#X0$@!v0'!s@%!vD1!#@n,!}3$2127!#A&/!s:5!sN+!t8'A2a!s2%A!t86<!s:6!#Bz7!s+$>!s@7i2B2a3!s2$B!s`<9!t66!#Zf'!uH7!y,<!#bT>!#dH%O!#bY0!s<2JQ1K!s9+!#cm=!tB/2=!#d78e!u_4!#vu%O!{>2g03m>S2o!u$'!s0+O4ei2C2H!#F;$Ci2D1H!s1$Do").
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
