(*                           (round B of the 1.4 top, the DICT total_in ripple,           s3): rt14 REPLACE; zlib 1.4's
   DICT arm writes total_in before it returns Z_NEED_DICT (InflateTin.tinR, InflatePad.inf_loop_pad_ex).  Edits marked [14]. *)
(*         (E9p model part,           ): PADc, the decoder commutes with the input padding of InflateInvC.wpad (4 zero
   bytes in front of the input, next_in and next shifted by 4). A relational simulation over the AM monad: the padded run
   [m1 (wpad w)] against the plain run [m2 w], values related by RA (equal, or the padded registers / work record). *)
From Stdlib Require Import ZArith List Bool Lia.
From Stdlib Require Import FSets.FMapPositive.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms InflateInvC.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflatePad () := KReplay.lz_vm "#$o0I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t-s5icall!s~wregs!s~h;!s~&Fast3ffx00I47Corelib4Init9Datatypes4prod!tCws!tC>6option!sH/7Numbers7BinNums1Z!sf45Logic2eq!wBu2iw00C!s{e:!s{&Pad8fast_fin!s}q4padc!syur!syq5fpadx!szshpadC!zgmInvC4wpadC!y~78eq_ind_rC!|%q6f_bitsK!}GA1C!{Hr9iset_mode!t$ybits!t$yhold!wJu!s|v9f!t}z!t#%!w$j!t#/7!t#$!#4Qr!~[$fC56Stdlib6ZArith6BinInt1Z3sub!u>r4f_in!t?<6shiftrK!#9b>2!sD=8positive01!sKG3!uRf6ZIface6wrap32!uOBl!sF<4lan!zJs5zmask!~Hucset_msg!t$s?!t$%avail_out!t-s>!t-/!|Xh!t,7next!u4w=!t,-!u3u<!t+%outbuf!~Quo!#3Mr5f_out!#GQ<bool00!#5/<lt!t`s6x_last!tA=add!#4CF2!vHsx_endK!yFr2iw!#A/g!#6=%3arrK!#Ja:1!#;:p9!~_%!#Ewh!s~/!w/$!s~u:!yo%!u#v!|R$!s~u8f_in!s}xob!v}v!#E7$!t#xbits!t#u=!#F;'!t&{!u-y?!#FA%_pad_subC!#7d:3snd!sC=fstC;!tfo7ArmsPad>sim_arm_LENGTH!usq4sim2!#:N<unit!#W}g!#8I&Arms:!uC{8sim_bi!#F0g!#9M0g!#QPs5a!twxAM!z`<4negb!#>F<eqb!t\s7is_wrap!#MN?1!ytr8NEEDBITS!xsur!sytu!syt9ir!#GX%!t$s6ir!s}w7ir_lef!s~t2uc!sys!#Op%tota!#Opj!#TV-64!u#s<ic!t|p!w#2!#5ks:i!v~+!t%s8is!t#&!#5v;andb!#;Q<list00!#Kwr4ares!#Kyn9arr_slic!#e|uc!#T7l!t$03w_c!#4\vp!{[u3w!#l=oArms?set_adler_check!t,rBUPDATE_CHECK_bytes!|jw!u1k!|+4tK!#Et@!#>~r4HOLD!v@wfla!#Dut7ZSWAP32!u{r6go_b!#N#g!#4E%HMSG_incorrect_data!yI%K!#^j@!uOs8INITBITS!tFB!#Elss!#v:y6!#M_v6sim_!zkh!s{-<sim_!#Hkm!#[y-!t~$r_id!u~vur!#>3r!$0v%1!t{wc!t{ucall!t{y!yxr8sim_pee!#9~s!#En$!#;%w;!#r\%dle!$/hq7sim_ret!w&v!#;ii!#bt-!}x$!#9kj!#3|2!#8C&!t%v!#7~m!#8~-9arm!#C9$!z/s7is!#rp$!u#q8BYTE!#Ymv5!u|k!#Ck/!txw!$33$!vzwDROP!u$w6STORED!t}r;fixedtabl!#K1t4LEN_!s{s>iv_flush_ex!$59h!#Ft%7Z_TREE!w~ualeav!#Dzs5TABLE!uumF!#Ik$valid_block_type!#7+u!#4'm!#;22!#9-y!~1n!#G/2!y2k!#qj3TYPEDO!{3t!s}y8is_w!$DBv!#D;$!t%x;icrc32_ini!#9:r4CRC2!#37sFLAGS!#{Z<or!#sw<6modulo!#3tl5shl!#XWg!sv&J!#WY0head!#`1m!t3&:Z_DEFLAT!#<tg!s{&NMSG_unknown_compression_metho!#yks5iv_16!u5mG!#9,-window_siz!#5%r3aux!v%s!#D1$dmax!#3|x!#azw=iadler!#3~l!#8,0DICTI!#e$s4TYPE!w'u!#6~$updK!#rg@!#3nm5wrap8!t>B!#bnr7s!$L[x3BA!#Upq;!#Sl'sg!$5wx7sim_aux!t+yC!u6'!#rA|8arm_HEAD".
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
  ltac2:(KReplay.run1z (kr_t_InflatePad ()) [] "#%z,p%1p%2p%3p%4p%5p'2g0000S10g001PS11g002hg004@g005US12g0065S13g007JS14Q!s9$7lS15Q14Q15O1O2S16O1S17O2Q12Q13Q17g008JS18g008dS19g00:9S1:f5g00;PS1;f4O1g00<cS1<f3!s2$>6S1=f2!s2$?JS1>f0O1O5g00@^S1?Q1:f5f4f3f2f0O5O1O3f0!t=+B2S1@Q15g00BPS1Af1O1Q15Q18Q19!tf$0Q11!s2$4Q16!s8+O2S1Bf1!s6$!uJ+Q1Bf0!s3%!s1$g00CfS1C!sY%g00DFS1Dg00E`S1Eg00G:S1Ff=g00HTS1Gg00IjS1Hg00KCS1Ig00L\S1Jg00N3S1Kf6!u[$OGS1Lg00OdS1MQ!s=%!s?$Q8S1Nf4g00QXS1Og00R6S1Pg00R[S1QO1O1S1RO2S1SO2O2S1Tg00S@S1UQ1LQ1AQ1T!sn$TQS1VQ1SQ1RO2O2!ws%Wg00U1S1XQ1GQ1W!sO$UOS1Y!s_$WO1O1!s{%ZO1O2!s;$!s0$f2O2g00VdS1[g00X>S1\g00Y^S1]g00[=S1^g00\\S1_g00^:S1`Q1;f<!t0$_WS1a!sp&Q1M!s0$S1b!sy$`kS1c!s8&dO2Q1Ug00b@S1e!x?%b`S1fQ1bg00c=S1gQ1=f:!u{%h!sg$dSS1iQ1OQ!vB$e0S1jQ!vE%O1S1k!v3$hQ1bO2O2!s3$!s9%bQ1hO2O2n010!s#$2010!uu$Q1UQ!tL$Q1fQ1dg00eUS1l!tG-mO2Q!tB'Q1j!s%7!wn&n!tV%!s$'S1o!tK$mQ1d!t^+!s9%dQ1m!t^9f0O2O4Q!z@'Q1DQ1EQ1Ff<!x3$HQ1IQ1JQ1Kf!z|$L!w$$!s3$O1S1pQ1Nf3!xs$S1q!xK%rQ!yC,rO1Q1VQ1q!y>0sQ!y9&sO1Q!y4&s!y4,t!y4+!s0$f!s4$\Q1]Q1^Q1_Q!xk%;O1Q1a!sJ&!td$tO1S1uO2Q1c!s3&v!w63uQ!xR%9!u5%w!w1&!w{%wQ1u!x62uQ1w!x6GvQ!x1%!s~&x!s~&!wC%xQ1v!wV2vQ1x!s~9O4i201oi213msgn10112!sG$1112101i222p0i234moden2001122000121123120!x:-!x7$9!x732!x7/2O1O1Q1Nf0!x4&y!wK%z!x4-z!x4&y!x40{!x4'{!x4,{!x4,|!x4+!s0&!x048!x0&|!x0+|O1S1}!x0&!s3$~!w03}!x0&6!w0$20!x0/20Q1}!x02}Q20!x0G~!x0&!s~&1!x0/21Q1~!x02~Q21!x0=42mm!x&%4!x&'201g00fjS22f1f0Q1<!yD$3S23i251xi261si271c!xC&5!xC$0126127Q1?!#9a6!#9VC!~76=!x~/f6!xy%f6!xt$Q1A!s0%RO2S24!x8$25!xy,2!t1$VQ24!sI&6!x|&27!x|&27!x|+27!vj%8!sm%9!y#'!s0%S2:f!s>$;Q1[!y42f<Q1a!sN$S2<!y2%!s3%=!y2%!s3%>!x222=Q1gf:O1!y&/!s8%Q2=!y-1!sR-!x25S2?!t%3>Q1l!t%-!xr%!s8$Q2>!y11!sR-!t%7@O2S2A!#6uHf5!wd&5!wd+5!wd+B!vu%C!wd-C!wd&B!sI&D!wd'E!wd'E!wd,E!wd%F!sm%G!wd+!s0$S2Hf!s,$I!wa3;!wa$GO1S2J!wa&!s3$K!wa&!s3$L!v^3KQ1gf9!wa49O1Q2K!wa2!sR,!v^7M!t%3!wO$9!wa4!t%$L!wa2!sR,!t%7NO2S2OO4!#6t4!#6f6S2P!#6i?f!tG%M!#6n$!x'$2!x'+Q!w<%R!x'-R!x'&Q!sI&S!x''T!x''T!x',T!x'%U!sm%V!x'+!s0$S2W!w|38!w|$VO1S2X!w|&!s3$Y!w|&!s3$Z!vy3YQ1gf6!w|46O1Q2Y!w|2!sR,!vy7[!t%3ZQ1l!t%-!w|'!t%$Z!w|2!sR,!t%7\O2O4S2]!#6n4Q!#6i$f9O3S2^!#6U6O1S2_O3i281zpB0128Q1@!tq$iQ1M!#I`$OQ1nO1S2`O2S2a!sC$!#Ip:!#75c!#Hy%Q1Lf4Q!#6~&b!y;-bO1Q!#6s+c!y0'c!y0,c!#<q'2d!y,+!s0$f!vt$[!#<x5<O1!y6$!sW&M!s0$S2e!y3&!s3$f!x03eQ1h!y/0hQ2e!y'2e!#G-H2fQ!#Fu'!#FB&2f!xt2f!#FBkf3Q!#6<&g!vz-gO1Q!#61+h!vz'h!vz,h!vz,i!vz+!s0$!#E{@!sT'M!s0$S2j!vw&!s3$k!v'3jQ!#Eo32j!vw2j!#EoH2kQ!#Ec32k!vw2k!#Ec=!#5aH!#EIIf0Q!#5O&l!w>-lO1Q!#5D+m!w>'m!w>,m!w>,n!w>+!s0&!#E,:!sF'M!s0$S2o!w:&!s3$p!vF3oQ!#Dy32o!w:2o!#DyH2pQ!#Dm32p!w:2p!#Dm=!#4w63!#DC72_O3!#4e,3Q1KQ1Jf!#IU%!#4m$NQ!#WY&RO2S2!#Nc$2rO1S2s!sY$!#4{xf4!xP+f4!#4c/t!xO't!xO,t!xO,u!xO+!s0$!#4cDu!xV+uO1S2v!xV&!s3$w!wb3v!#4c5v!xV2v!#4cIw!#4c5w!xV2w!#4c^f3!vb,3!#4K/x!vb'x!vb,x!vb,y!vb+!s0$!#4KAy!v_+yO1S2z!v_&!s3${!uk3z!#4K5z!v_2z!#4KI{!#4K5{!v_2{!#4K}f0!v~,0!#43/|!v~'|!v~,|!v~,}!v~+!s0&!#43;}!vz+}O1S2~!vz&}O1S30!v-3~!#435~!vz2~!#43H30!#43430!vz1!sJ&!#43fi291fpB0129!#48,IQ2!#[S,2sO1S3!#Fb$!#[V$S32O2O1S33O2S34O1S35!#4Azf4!xA%f4!x@'f4!x?+3!#E_%AQ!s0%!#3{C!sW'M!s0$S37!xF%!s3%8!wR37!#3{437!xF1!sJ&!wR0000!xF58!#3{438!xF28!#3{4!sr&!#3{Bf3!vD&3!vD+3!vD,!#Tp'!s0%!#3]@!sT'M!s0$S3:!vA&!s3$;!uM3:!#3]43:!vA2:!#3]4!vA8;!#3]43;!vA2;!#3]4!sr&!#3]af0!v`&0!v`+0!v`,<!v`+!s0&!#3?:!sF'M!s0$S3!#XG%!s3%!#XG23=!#3?43!#X?1!sJ&!v\E>!#3?5!#X01!sJ&!v\?!#@LO!#3:-HQ3!}`&Q35!#6{'35!vb%S3?O2O1!#3'w!~n$2!~w'!~bD!sU'M!s/'c!s/'!vl-!sD%!~]5!s\'!wh/!sR-!wlD!t;%!~i5!tS'!wt/!sR-!~qT!~\$2!~e'!~PA!sR'M!s/'c!s/'!v/13O1!~K5!s\'!v/2!sR'!v/G!sR$!#k@3c!s~0!v/'!sR'!~_sf!th&A!s/'!~>:!sE'M!s/'cf!uJ6!sD$!~95!s\'!vJ2!sR'!vJG!sR$1O!~E1!tS'!vJ2!sR'!~Mr5Q1AQ2rO1S3!s4%!#>3tK!#Q:%!#i8&f4!#KM+3A!#n}&KQ3AO1S3B!#3t+B!#7X&O1S3C!xA&Q!s0%!#>ZD!sW&M!s0$S3D!xN$!s3&E!wR23D!#>Z5D!xJ1!sJ&!#CzDE!#>Z5E!x>1!sJ&!sr7!#>ZA!vk+!#h?%f3!#KV+3F!vk-FO1S3G!vk,G!vk/H!vk+!s0$!#?%AH!vh+HO1S3I!vh&!s3$J!ut3I!#?%5I!vh2I!#K`H3J!#?%5J!vh2J!#K`y!w/+!#gC%f0!#K_+3K!w/-KO1S3L!w/,L!w//M!w/+!s0&!#?P;M!w'+MO1S3N!w'&!s3$O!v73N!#?P5N!w'2N!#KiIO!#?P5O!w'2O!#Xvv5Q1A!#Kd/3@Q3!#zv&3PO1S3Q!#4A~!#v''1K!#u{&3RQ1Y!#=R&O1S3S!x-+!s0$!#3|DS!x5+SO1S3T!x5&!s3$U!wA3T!#3|5T!x52T!#3|IU!#3|5U!x52U!#3|_!#tm'1K!#te&3VQ1Y!#=q&O1S3W!vN+!s0$!#3_AW!vK+WO1S3X!vK&!s3$Y!uW3X!#3_5X!vK2X!#3_IY!#3_5Y!vK2Y!#3_~!#sT'1K!#sL&3ZQ1Y!#>9&O1S3[!vj+!s0&!#3B;[!vf+[O1S3\!vf&!s3$]!ur3\!#3B5\!vf2\!#3BI]!#3B5]!vf2]!#3B|HQ3P!#70,PO1S3^O1S3_Q1YQ3QO1S3`O2O2S3aO1!#3R~!#3R$3RQ!$&E%3bO1S3c!{j$4!#3>Fc!x1+cO1S3d!x1&!s3$e!w=3d!#3>5d!x12d!#3>Ie!#3>5e!x12e!#3>?S3f!#3AH3VQ!$$v%3gO1S3h!sh$3!#3,Ch!v:+hO1S3i!v:&!s3$j!uF3i!#3,5i!v:2i!#3,Ij!#3,5j!v:2j!#3,;S3k!#30k3ZQ!$#L%3lO1S3m!wC'!~t>m!vU+mO1S3n!vU&!s3$o!ua3n!~t6n!vU2n!~tJo!~t6o!vU2o!~t<S3p!~waGQ!~Lyf4O!#75$bO!#>I&!{`;f3!sQ&gO!#;L&!x{^!xV%AQ3l!w2$!v>fPO1S3q!#5gy!#5d%f4!#5c'rO!#:h&rO!#A|F1K!sP$S3s!{%+sO1S3t!{%&!s3$u!z53t!#5l5t!{%2t!#5lIu!#5l5u!{%2u!#s[\2EQ1Xf3!#5e'v!v?+vO!#AmC1K!sM$S3w!v<+wO1S3x!v<&!s3$y!uH3x!#5n5x!v<2x!#5nIy!#5n5y!v<2y!#s8{2TQ1Xf0!#5g'z!v[+!s0&!#5h:1K!sI$S3{!vW+{O1S3|!vW&!s3$}!uc3|!#5p5|!vW2|!#5pI}!#5p5}!vW2}!#Aftg00h?S3~!u{$!#Ak&3qQ!#AS%40O1S41Q3~!~mh!$D96!~;&!#6A$MQ1K!$D'$42O1S43!wF%!s3%4!vR243!~5543!wF1!sJ&!wFD44!~5544!wF1!sJ&!sr5S45!~85!$B73!}^&!#8O$!u_%GO1S46O1S4!#tN%!s3%!#tN247!}X54!#tN1!sJ&!u_E8!}X54!#tN1!sJ&!u_79!}[W!$@<3!}0&!#:\$!v%%VO1S4:O1S4;!v%&!s3$<!u53;!}&54;!v%2;!}&I4<!}&54<!v%2<!}&:S4=!},Ui2:1a!}2$:!$?m-Q!|u%>Q2`O2S4?!s?$!|}~<O1Q2<O2S4@!},$!|h3f4!|g4f4!w&0!sH&!v50!#i@&!{sOQ2JO2S4A!{{$!{^3f3!{]4f!~=1!sH&!tU9!zipQ2XO2S4B!zq$!zT3f0!zS4f0!tw10!#lh<!y_W!#C=0c!yW&C!yO}4@Q1iQ2=!za&DO2S4Ef!#783!#jK54!#jK14!#jKHf!#774f!#760f4!#v1K!z=24A!uC$K!uC&FO2S4G!#7>$!uC/F!#6t5F!uC2F!#6tGf3!#6s3!{0-o!{0&!#uEk!{'24B!ue$Y!ue&HO2S4If!$4K24H!#6X5H!ue2H!#6XGf!$4J4!{v-o!{v&1!ueA!{qYiQ1gf5O1!ub&J!{xz4EQ2>O2S4K!{f2!{y%i!#5|'!{d5!{+%!#:9A2>!#?u4!$\u6!#K+I!{f/4GQ2LO2S4L!{T2!{g%!u1'3!{R6!zr%!u1CL!#?G4!$ZE6!#Iyk!{T/4IQ2ZO2S4M!{B2f!{A/f!{@7f!#>qF2Z!#>q4!$Wt5!#c]xl!$R<$!{7u!{+4!|V&:!|V+N!v\-Q4N!#7{64N!{>H!|/+!#7i%!{<5!|/;!{;<!{04!u5&9!u5+O!u50O!#7m64O!{BH!|3+!#7[%!{@5!|3;!{?^!{44!uW&6!uW+P!uW0P!#7_64P!{FH!|7+!#7M&!{D4!|7;!{Ca!uS+>!#7h%!uH/!#7z%4>!uL2!sR,!t_3S4Q!|8|!$8U%2@!zRC!$5u%2N!xle!$3D%!$d:$!w-Y!uo%!v/=0!v/Z2?!v'&S4R!v-?2M!v&h2[!u~V!$v[:0Q2PQ!$h$8!$gu9!%2X$6!vJ3!vu5!#dOQ>!#]Y%!$mp$7!{K$Mf7O!$[#&!s0$RO2S4!%1-$4T!}o$LQ1AQ4TO1Q1VQ4!%0|/4U!#uW%4UO!$,Y&4U!$F%'4!$mj'!s0%S4Wf!s>$X!#PC8=!#^h$4VO1S4Y!}T&M!s6&ZQ2`!}R%c!s8&!$l~24ZQ1gf;!~64;O1Q4Z!~62!sR,!#3o4S4\!t%3[Q1l!t%-!#?\$!s8$Q4[!#4m0!sR-!t%7]!#ex72:f!v?$^Q4R!z{L!$~D+;O1O!zUI!yJI!wh7f=Q!w[$4ZO2!uk$Q!vE$4]O2S4_!uJ34^Q2A!u@Rf;!u;9!{y'!u/-4!#6y<!{f<@!{f09!{f&9!{f+9!{f+!#bx%a!{f-a!{f&`!{f0b!{f'b!{f,b!{f,c!{f+!#|{$3O2S4d!{c9?!{c&cO1S4e!{c,!s6$f!{c/!s8$g!z`3fQ1gf=!{c4=O1Q4f!{c2!sR,!z`7h!t%3gQ1l!t%-!{c'!t%$g!{c2!sR,!t%7i!#n]=?!we08!we&8!we+8!we+j!v|%k!we-k!we&j!we0l!we'l!we,l!we,m!we+!#zp$!s;$n!wb6>!wb&mO1S4o!wb,!s6$p!wb/!s8$q!v_3pQ1gf<!wb4<O1Q4p!wb2!sR,!v_7r!t%3qQ1l!t%-!wb'!t%$q!wb2!sR,!t%7s!#;}8!#3l,?!#3lK!#3Y6!{^6f?Q!{Q$4fO2!ya$Q!z;$!y='S4t!#3Y/!wa3f>Q!wT$4pO2!ud$Q!v>$!u@Bf?!#3lAg00iMS4u!u@$?Q22Q4dQ4tf>O3O1O2pB0121f0O1Q!sJ/1DQ4Wf1O2Q4_f<!sQ%!tR'1!tR%801!sc$0!s+$3f1f0O2i2;1p!t^&;01!#5k$8!sK';!t65!|;$8!{=$0!{#+!s0$S4v!v@37Q4!ta$>O2Q4C!yS%4Q!s]%!y]/C!#Ob%!y]25O1!s]$!y]0!sR,!#Hr6S4wf6!uu8;01!t@-?Q4J!{v/4JQ4?!{r2!sJ%!t43g00ig!#Hh/6!%<#%!%D@$4xg00k?!s4$6!%=A%!s@&yg00lW!s@'cQ1K!#c^%zO1g00n0!vh%6!~<$!s:%oHS4{!s=+a!s=&10_!s:'3_g0126S4|Q3P!sL%!$7x$aO1S4}O1Q4|!s3$O6!wq$}!sf$3OS4~!s=-3^O1Q4~!si'3!s3$2r!sE%HQ35Q3?O2g014hQ34!s3$O6Q1IQ2sQ33!s@$6DQ2r!s3$O6!${z%1O1Q1LQ2aQ!$w[$g017`f1!s4%!u\$!sK%O1S50Q4{!s2$!t^$!s>,1Q4~!s>'!#IQe!$#u3!%IS3p!#8?$!%IY'!#8D$52O2O2S5!$t~+Q53!#8D$52!#8D-5!$a2&5!$km'!s1$!zo%S5!{L&AQ!s0%!$+><!$%$%!sW'M!s0$S56O2Q1c!s3&7!|W256!#fP456!{=1!sJ&!#S0C57!#]}457!}C1!sJ&!#WsF!w?+;!w?34O!%H[,!vH$!wH,4!wH-!$/w$59!wH-9!wH&8!wH0:!wH':!wH,:!wH,;!wH+!s0$!$,G9:!wE&;!wE+;O1S5<!wE&!s3$=!vQ3<!~N&8!zz%>!wQ/5>Q5<!wQ2<Q5>!wQG=!#3h%!s~&?!w]/5?Q5=!w]2=Q5?O!#ZCi!#8@,!w|/!~:&50Q1NQ5!wj'@!w%%A!wj-A!wj&@!wj0B!wj'!$]J+5!$]J'S5!$]H'!s0'!wf47!wf&!$]A'5CO1S5!$]A%!s3%!$]A25DQ4y!wZ/4yQ5!#`w1!sJ&!wZEEQ4!|,04xQ5!$]A1!sJ&!#\:L!#@z'8O1O3S5F!#UBQ!#5[L2H!#4$&2O!}aIf4!}\%!}f%N!%/<&!xf%G!w}%H!xf-H!xf&G!xf0I!xf'I!xf,I!xf,J!xf+J!}R:f:!xe$J!xe+JO1S5!%HI%!s3%!%HI25KQ1g!vq$!#G#08O1Q5!%HI1!sR-!xqELQ1l!s~-!#@E&!s~$!#de1!sR-!}Mi4vQ4w!y\>f8!#E>:S5MO3e!#<<=g019>!%f{$!t>$3Q17f1f0O4S5NO3!#<Ycg019[S5O!t135f4O4O3O1S5P!z&%Q5P!#8\'!s1%!z+$!%<0$5!%JY,5!%JY%5Q!z+0S!z+'S!z+,S!z+,T!z++!s0$!#<zDT!z4+TO1S5U!z4&!s3$V!y43U!#<z5U!z+2U!#<zIV!#<z5V!yx2V!#<zdQ!w[54f3!w['W!w['W!w[,W!w[+X!vr%Y!w[-Y!w[&X!w[0Z!w['Z!w[,Z!w[,!$ZY'!s0%!#=5A!$Z]'5[O1S5!$Z]%!s3%!$Z]25\Q!#=%4!$Z]1!sJ&!wXE]Q!#<u4!$Z]1!sJ&!#<u~!ww,5N!wk%^!wk'^!wk,^!wk+_!w&%`!wk-`!wk&_!wk0a!wk'a!wk,a!wk,b!wk+!s0&!#=6;b!wg+bO1S5c!wg&!s3$d!vs3c!#=65c!wg2c!#=6Id!#=65!%m'1!sJ&!#=6K!#<~9!#6N/:f8!uu+<!%R$$=!#Jz$>Q5NO1O5Q!%vm$8f7f6f5Q5N!%vn$epB0124!s+$9!#TK$!#TF'!y$&9!#TF'!s+$5i2<1r!s1$<!s+$7!s+$6o").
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
  Proof. ltac2:(KReplay.run1z (kr_t_InflatePad ()) [] "#$<np%1p%2p%3p'2g01:8g01;]S10g01=0S11g008JS12Q11O1g01=PS13Q13O4g01>jS14g0000S15Q11Q12Q15O!s-%!sV%@AQ15Q15f0i201spB0120O2S16Q16Q15g01ATS17g00b@S18!sl$8g01BjS19Q18!sl$D=S1:g01D[S1;g01E8S1<f0!sB$FPS1=O2O1Q17!sd+Fng00QXS1>g00e0S1?Q!s%-g00R[O1O1S1@O1!s$%S1AO1S1B!si$7g002hS1C!st%HFQ1CQ1Cf0i211r!u;$1O2S1D!s>$!tE,IYS1EQ1Cg01JlS1Ff0g00S@S1Gg00OGS1Hg01LFS1If!v=%M]S1Jf1O1O2O1O2!t$&1!tS%!s}+O5S1Kg001PS1Lg01PHS1Mf0g01QhS1Ng00dSS1Og01S9S1Pf0O1Q1GQ1HQ1If!v8$Jf!t-$O1S1Q!t9%i221c!t>$2!t>4TVS1R!wc%UiS1Sf0Q1NQ!t/$WDS1T!t/13!t/%3!t/'U!uB-0!t&,5Q18!xb%!t9+!s%$9!yA'X]S1VQ1:Q1;g00U1S1WQ!xT%Q1>Q1@O1S1XO2Q!x\%S1Y!sR%!tW,4!tW%4!tW'Z!sQ&O2!x@$1Y;S1[g007lS1\!tg$g008dS1]g01Y[S1^Q1[Q1\!t\$[2S1_Q1\g01\FS1`g01]`S1af0!yD%bQ!x;$_4S1cg01`KS1d!sB'e!tb,!{t$Jf5!tb'fO2Q1fO4f0O3i231w!vE$3!tG-a_S1gg01c>S1hf1g01d`S1if1O1f0O3O1i245byte!|[%4S1j!}C$f9S1k!uJ$1gNS1lO2S1mn010!s#$20000!xU/Q!zg$Q1Ff0Q1J!u0$2S1n!z@%S1oO1S1p!sW'\!y-%gnS1q!s4$!x>2!x5%8O1Q1VQ!w_,8!sR$!x?%1iBS1r!x<%!x/&s!uT$j[S1tf1O1!tz3i!tc%!x-&!z[+l3S1ug01mIS1v!yu&k!sA%nlS1w!z8$000S1xO4S1y!sb/oLS1z!sX-20dS1{O2S1|!s['}O4S1~!tZ1!{1&4S20i254hold!s9$5S21O4!s`&22!s1,3!s1$!sZ$!s9%!s-5S2!sI%1S25!s_,6O4S27Q1|!tO-100!|:1f0!uJ'1g021DS28g022\S29!v-&3!t4,:Q1mi262okn01126!uJ'S2;!tN$6S2<O4S2=!u#%S2>Q2>g0243!#7_&!#7Z'2?!s9%!#85$f!zM$S2@g00B2S2A!s:$!sE$!z#%!#8R$Q2=!t|$!#8$%!y?,!y9%<!#4N$!#7g$!up72<O4O4i272a1!tX$7Q14!su'2!sr&!t9&!t,71!z/,2B!t07S2CQ2CQ2<!s%$B!w1'!w:%!t/'!t#+f0!sj9DQ2DO4f0!tk$1!sb'1O!ts-BQ1BQ26Q26g025HQ1A!wt&!u7&!vo'E!sj$C!sj$C!s%$2Q1Cf1g00<cS2F!{}$3i282r!#6c$8i292r!v<%9S2G!tA,DQ1DQ25Q25g026c!sv&2G!t9$2Q2A!s5$F!vC%C!uk224!#338UO2S2H!#:I6Q1KQ1LQ1M!#9#&Q!#:'&Z!#8b,!#9f1Q1R!yK$!#9\'Q!#9W&f!#9?V!#400!#7,&6O1Q1Jf6!#7,%2I!#8i-!#6{&!sr$]Q!#8U+Q1_Q1\Q1b!sl$!#7|,7!su%7!su'JO2Q2J!#7|$!#7w&jO4Q!#7#3!~xG!sH&9!ya>!wT-Q!#>t&S2KO1S2LQ2L!wZIU!wZWZ!wZef!wBX2IO2Q2I!w&hS2MQ2Mg028;S2NQ2KQ2K!|z/Q1FQ!|v%!vD$Q2FQ2HO1O3f0!tb$!s%9g00iMS2O!|b%Q1Fg029Pf8f7f6f5f4f3f2!}/$9S2P!yb,D!yb%D!#;2&O1O2i2:3rq9!u<$:i2;3rq8!s3$;i2<3rq7!s3$<i2=3rq6!s3$=i2>3rq5!s3$>i2?3rq!u}%?i2@3rq!vS%@i2A3rq!x/%Ai2B3rq!#3@$B!tx7i2C1ii2D7ir_nexti2E7ir_havei2F6ir_puti2G7ir_lefti2H!sF$oldi2I7ir_bitsi2J5ir_ini2K6ir_outi2L6ir_retn0112C00019012D12E12F12G12H12I12J12K12L!{K%O3!y?$1Q!#5|%!|,9!{X;!#3W-2S2QO1S2RQ2R!{aH2I!{ad2J!#3}`!uS$Jf8!#3}&SO2Q2S!{y`S2TQ2Tg02:hS2UQ2QQ2Q!v\$L!vm$LQ1Mg00;PS2V!vb%!vo&Q!s6%!v6-Q2V!w:6!sD'!|L%g00h?S2W!|B&!s/+!s%22OQ1L!sv%g02<=S2Xf:f9!z_6;S2Y!tb-YO!#K^,K!vL%K!|g/!|k%M4cq1!{\%Mi2N4cq1!#@t$Ni2O3c!}/&Oi2P3c!}/&Pi2Q3c!}/&Qi2R3c!}/&Ri2S3c!}/&Si2T3c!}/&Ti2U3c!}/&Ui2V3c!}/&Vi2W3c!}/&W!uR;i2X8ic_in!|r$Y:ic!}:$!|V$Z;ic_avail!s5$[9ic_outbufi2\;!sP'!|w$]<!sQ+!s6$^;ic_tota!sa%_<!s5+!sE$`8ic_adleri2a<ic_data_typei2b6ic_msg!}j,;112X12Y12Z12[12\12]12^12_12`12a12b!|}%!}pI!}2;S!}2/S2ZO1S2[Q2[!#9vV!y6'9!y6%9!y-%!}Pa:!sr%:!}P'\O2Q2\!}PXS2]Q2]g02=US2^Q2Z!tV&!vX+5!vX'5!vX/6!uuS;!u%%;!uug<!sr%<!uu'_O2Q2_!uuPS2`Q2`Q!#K&'2@Q!#Jq1!#H],!uZK>!tf%>!tf'a!#J%'b!u`Z?!sx%?!sx'cO2Q2cO4S2d!uc,S2e!uf>!u5<!u2%W!#M''!#X;,2fQ!u%62e!s4,gQ1hf3Q1if3!#V#&!t[$4S2g!tX;!wB&7!}G>!tp<1!tp3h!wC3=!vI%=!yw2S2i!#C~OaO2Q2a!yb1!uk02Q1if2!uk1!uh6S2jQ2jQ23!s%$i!wF'!#Qb/1!#Sj2!y5S@!uj%@!y5'kO2Q2kO4S2l!u6<4Q1if4!u6FmQ2m!#Pr'!th-2!s4'O!#S|,e!s%$gQ2gg02>j!sW,]Q2d!tV']!s%$2!uM3`Q1ag00@^S2n!#=|$O1!uW$cQ1dQ!s:-!uV+Q2l!#GD$5!#>{&C!s~:Q2ng00fjS2of3!#RQ&pO1S2q!t52!s6&!vy'F!vy%F!vy'rO2Q2rO4!t'1p!sk2!s6%!sS+O3i2c3w_rpB112cf0Q!#?sC!#J6+!uC8Q2ofIQ2Xf<f;!#=_4O;!uW%sO1S2t!tj2t!uW1!t&$Jf\!uW'uO2Q2u!uW3s!sk2!s6%!sS+!#KjAQ2O!u>9ofZQ2XfMfLfKfJfIfHfGfFfEfDfCO;Q2PO3S2v!tJ2v!u71m!u7%m!u7'wO2Q2wO4!#=N%!#I9$K!s+$J!s+$I!s+$!#VI$G!s+$F!s+$E!s+$D!#KW6!#?`%10191!#JLB!#iU$!#?f$a!s+$`!s+$_!s+$^!s+$]!s+$\!s+$[!s+$Z!s+$Y!s+$!#EM;!tU,!#A7Ei2d3w_!t\%di2e3w_!#f:$e!su&3!su,3112e12d!u4'3O!#35,!s-'!zJ+!sd%Q2A!s7,!sL,!#500gQ1hf6Q1if6!#3q&!s;32O3S2xO1!#8e21!#8e/!s-$!#m4$2@Af0Q2x!#Bw+yO1S2zQ2!#e;$KQ1Lg02A\S2{f0Q1hf7Q1if7O1f3O3!#Vy+!#A/&|Q2|Q2^Q2yO!#A&,2UQ1LQ!sh'9Q1if9O1f5!sh,S2}Q2}!#K}/2{!#Kh%Q1hf:Q1if:O1f6O3S2~!#Kr$!sw$2~O!#Ka%Q!#K\L2{Q2YQ1hfOQ1ifOO1fKO3O!#Ew+M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!z0B001;0!#HAKi2f2H!#LI$fi2g2a!#L;$g!s+$7O:f2f0O6!sF'h2a!#LN$h!sF'g02C8S3!y`1lQ1l!v'$1Q1lO2O5S31i2i1b!tq$i01!#dB$pB212i!x5,!#?J<pQ1pQ22!s%$NQ1o!s%$!#Z+8J!s0&O1!#Z5$1n!#Z5CQ!#Z0,Q2P!sj$P!#4Q$!wv&:!s+$!#j,$<!s+$!#j'$>!s+$?!s+$@!s+$A!s+$B!#4G=!#WmX\!v6'\!v6/qQ1qQ21Q21g02DN!uH'2Q1\!~W-\f1!s=$!#f:00!#M,3!#qZ?sf3Q1tf3!#q<AyQ!#p%:!#3:/!#KhA!tXB2Q1tf2!tXZS32Q32!#JeI!tWB5Q1tf5!tWT!s~22f!#ue4Q1r!#o^,!t7>2!t7?!w:,VQ!#HM+!t411!t4,4Q1tf4!t47!$#f'!sd$!#oc?!tU6S33Q33!#ocAuQ!#wS$!s-'xQ1xg02EeQ!#wk'!{t$3!tI1wQ1w!}w$8Q1wO2O!#Y\$fi2j3a!#Z`%j!u{%O:!tL>z!s%$}Q1}g02G>!t=<{Q1{!t='{!#51$!w&%f!t91!#5@,0!#5@&!#6J0k3a!#\B%k!s['!sG1l2a!#\U$l!sF'!t7-g!s:6h!sn9m2a!s2%m!sZ1i2n2a!vM%n!s@3o2a!uM%o!s@3p2a!#Kk$p!s@'!#T%;!#nB,!#D/%Q2F!zo$!#7N&!s2$!#6f,1!xW&!#nXC!sv-3!sv-3!sv,O!#nwS!sz-4!sz-4!sz6!#sr`Q2Ff5!t0-5!t0'!#YY_Q2Ff6!s|-6!s|'S35O2Q35!#YcA1!#t'I!u],2LQ2MO4O4e!z//!s+$!#?+$9!yM,q2a!{S%q!yM+34!#>M88!yd+!#:b,8f!vx%!#~w0;!w1-f2Q2:!uI%!$$S,!#5X+!sc62;O4f1!#FC<28Q29!s--1!$%o+!s2/g02HY!sH,1Q2Ef9!v'-!ui-1!ui&!tl&!vV4!sQ+!}y1r2a!z7%r!sq+!uC0g02J4S36Q36O4ei2s1H!vl$so").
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
  Proof. pose proof sim_arm_COPY_. unfold arm_STORED. sim_t2. Qed.
  Lemma sim_arm_TYPEDO : sim2 eq (arm_TYPEDO iv flush) (arm_TYPEDO iv flush).
  Proof. ltac2:(KReplay.run1z (kr_t_InflatePad ()) [] "##O5p%1p%2p'2g01>jS10g0000S11g01=0S12g008JS13Q11O1Q13Q12O1g01@AQ11Q11f0i201spB0120O2S14Q14Q11g00b@S15g01BjS16!s^'D=S17g01D[S18g02KMS19f0!sB$FPS1:O!sN%ATS1;Q12Q12g02LeS1<!s1%1DS1=g02N=S1>O1pB!u#%?O4S1@Q!sZ,1Fng00QXS1Ag00R6g00R[S1BO1O1S1CO1S1D!sR$;g007lS1E!t-%OSS1FQ1AQ!sQ'GQ1E!s~/TVS1H!uX$2PgS1If0f1O2!uw&1!sy%!u/+RAS1J!st/K!sG'E!s/$FQ!tm$e0!sG+LO1S1M!tB'5!sL$5Q16Q15O1Q18f0Q1:O!t3+5Q!v+$SYS1N!tL$g01f9S1OQ15g020dS1PO2S1Q!vG'RO4S1S!sz5!tq&!t#/Hg02U0S1T!uM0!t@&VKS1U!s?&!sr+g01X]g02W`p,2iv!t'$p,5flushg02Y?O2O2S1V!sr-JQ!ui%W!vO%ZQ!so$!t|'XO4S1YQ1Qn010!s#$20000!sE'ZO4!s1'[O4S1\!uN5L!vJ4[hS1]O1Q!v%%^!sD+g01l3S1_g02]>S1`!sI+a!tK1!s4>1!t3$!tQ%2O1f0Q1WQ1O!w]%gNS1bO2S1ci214goonn01121!sp'S1d!y\$1S1eO4S1fi221t!s9$2S1g!ua,h!s1,iO4S1ji231v!sO$3S1k!sD,lO4S1m!tp1S1n!zj%S1oQ1og0243!~%'!}|'!s6%!~L$1f1f0O3g00B2S1p!s7$!{c$1;]S1q!vX$!~s%Q1n!uq-Q17Q18Q19f!s3$!~5$Q1@Q!t]3O4i242a1!tI$4!s\,1!s\-!vq%!t:1!w&0!s}5S1rQ1rO4f0Q10!}D%!sb,!s-'<!s%$?Q1?g02^_!sM/!ul%S1sg02HYS1tQ1>O1i251H!tx$5i262a!vO%6!u2%O:!t9>D!s%$lQ1lg025HQ1C!|I&2Q1s!s^$E!s^'E!s^/G!s%$kQ1kg02`:S1u!#3S+!sZ$E!sZ%!t~'vQ1p!s5$!s@$!vQ1j!#4G'Q1H!xN$If0f3!#4j-iO4!yT$!wQ$!uC<!sc,2!sc'S1wO1S1xQ1xQ1iQ1ig02=US1yQ1w!u`3!s{9K!s%$hQ1hg02aQS1z!u`/!vHEM!s%$g!s%$uQ1L!v>,!v2?f!#6d:2!#6d%S!s>5!#6$&S1{Q!#3x32!#3x%^Q!#3=Pe!w@25!tu'5!u[/!t90!|/%S1|!tt51!#7v-\!sC5!tqVS1}Q1}Q1e!s%$|!}L-5!tv,!t6+f0!tc53!tc?3!tc$S1~!tfT20Q20!~H/5!ys0!t-$=Q!#;d$!s-'R!s%$t!s4&!ys&g02C8S21!uH0PQ1Pg00iMS2!t%%PO2O5S23!~e'72a7!s2$!s+%4S!~h%{!v?F!uz34!w_JS25Q25!uiBHQ!#=N$!s-'[!s%$yQ!#=d'!}F/!vQ9U!s-/Z!s%$tQ!#>3'!sf%V!u^F!#=V4S26Q26!u8BW!s%$X!s%$z!#>d$27!wt/bl!tB-!#48%5i282a9!s2$8!#7?'23i291bn01129!tS'pB2129!s\':2a!sV%:!s\'!s@%!xJ/O:Q1~!ugF!x/5S28Q28!zdE]!s-/!zd+]O1Q!#9W-!sb6_Q!#@?$!s-'RQ1Rg02Ee!s6%24O:!ut&1!ut/!s:-101!s:40!s:'!uk'3Q15!#9b$Q1p!s2$!v&'!#6S,d!v,'2O1f2!x4$c!#@y0!#5A+!sc7dO4f1Q27Q21!sA0bQ1bQ2!xn%bO2O5!x>1f2f0O6!w|7!s@/i2;2a!s2%;!xX1i2<2a!s`%<!s@3=2a!u%%=!sz9>2a!~p%>!s`1!s+$!#>_'!vx7!sn1?2a!{-%?!sZ'!v>1g02dDp,2iv!#G}&O2S29Q29O4eo").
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
  Proof. ltac2:(KReplay.run1z (kr_t_InflatePad ()) [] "#$%lp%1p%2p'2g01>jS10g0000S11g01=0S12g008JS13Q11O1Q13Q12O1g01@AQ11Q11f0i201spB0120O2S14Q14Q11g00b@S15g01BjS16!s^'D[S17g01E8S18f0!s:$FPS19O2g021DS1:g02e^S1;!sB$ATS1<Q12Q12g01Fng00QXS1=g00e0S1>Q!s%'g00R[S1?O1O1S1@O1S1AO1S1BO1S1CO1S1D!sm$<g007lS1E!sx%gnS1FQ1EQ15Q!tt,X]S1Gg01D=S1HQ17g00U1S1IQ18f2O1Q1=!tC$!t;&JO2Q19O!s?$7f0Q!tl$R6S1KQ!s%0!t{+!s5+KQ1AO1!s$;S1LO2S1MO2Q!uz'!tu-!te$2g5S1N!tb%9O2S1Og01TVS1P!wJ$2hNS1Q!ta$!tV-?!t,'RO1S1SO2!x+%S1TO1S1Ug01f9!v<&NS1VO2S1Wn010!s#$20000!vh%!ta'!t:&@AS1Xf0g02ii!sz,YO1S1Z!sW/g02kES1[!u+%!s>/1oLS1\!s4$:g02lYS1]O1pB!zR%^O4!s1'_!s1'!s9,`O4!sp$!xF%2OSS1a!um$!xt$bO1S1c!xV32moS1dQ17Q!xI%3!xI&?O1!xA&Q!xm&2nLS1eg01QhS1fg00dSS1gg02nlS1hf0Q1bO2S1ig00Q8S1jf1!s8$O!yC'KQ1R!w:%k!yC+S1lO2g01l3S1mg030<S1nO1!u<+Q!u7&!{2$oO1S1p!u71!tk%f0g031aS1q!t<%mg0336S1r!sq&!w9&RAQ!sk%s!w:'!t2%!sz2g034_S1tp,2iv!sh&!wl%4!s/$!tK-dg00b`S1uQ1SQ1g!ui&S1vO2Q1G!tk%Q1Nf0!z[+wO1S1xQ1u!s=+v!vB$2!u+%65S1y!u+-!t<0w!y~%Q!{5%gf2!w#&!#4$%1Q!zb?g037WS1z!uL$!zl$38jS1{f0Q1h!xa'Q1gf3!u:&|!t%-2!sp/!{T'3:Df0!uM$!{O'}O1S1~!{72a_S20g03;_S21!{U,!wA%!#3~$!t#+:!uf$E!vW'I!}m&>!s%1B!#3$/22!ye+g03==S23g03>TS24!v+1!tJ&\!|E'S25i214hold!u7$1S26!|[+27!s1,8!s1,9!}+,!t'01!vG&4S2:Q2:!sB-101S2;i222b4!sK$2S2<!sw,=O4S2>!sr1S2?!sP'@O4S2A!sE1i232b8!sH$3!tU01!tU&1!ts;S2B!wq&2CQ2Cg0243!#:b&!#:]'2D!s9%Q13Q11f1f0O3S2Eg00B2S2F!s:$!xn$1;]S2G!vr$!#;Z$Q2B!#7C0!#8z'9O!xK%;!{A0D!xz7!sf-!|O+IQ18f4O1Q!#9^/!#8c<Q1N!sU%!tF$U!{~6!#6%-Q!#5l2Q!#5g-5O!#5g4l!}e$Q1nO1Q!wd3!w^GS2H!wa3O4i242a!sO%4!vZ&1!u:+5Q15Q!w31!t~,f0!v{d5!v{Q5!v{j6!v{v!{[5IQ2IO4f0g02HYS2J!vI&0!uT'!vo'!s-'DQ1DQ2HQ2Hg025HQ1CO1!sR/!{z'K!sj$E!s>'E!sj/F!w9D6!w9Q6!w9j7!w9nS2LQ2Lg02DNS2M!tC$E!v%%!vA'NQ2F!s5$Q1E!z~<!v839!v81S2O!v;C9!v;&S2P!v>7S2Q!vAO:!vA4S2R!vDW!uZ22OQ17f2Q1L!#>/$!uE'2Q!s/$!uT+!#DY/Q1[!#4z$!#Cw42S!uIC2R!vw'eQ1fQ1gQ1iQ1j!#=z%!z5%!#Bl+!uVDS2T!uY3!t[$124!x238!x21Q17f1!uo+!#4|C!xW<:O!{l?!vc@5!vc8!y'L;O!#G?8!vy34!vyY!vv3S2UQ2UO4f0!#4W<2Q!s%$S!s%$P!vuF!|$7VQ2V!#5s%=US2WQ1TO1g02C8!sn0VQ1Vg00iM!s<$VO2O5S2Xi251bn01125!sx'pB2125!u$&!#5y%!#6e8Z!wk66!wk0S2YQ2YQ2WQ1YO1!szG[!z7%!s,&_Q1_!sd$1Q!#NU$3?ig01d`!#S|$3ADS2ZQ1Eg03AdS2[f9O1Q!s8$Q2[Q1jf9!x;%1g03C4Q1EO1O3O3!#HB0!tcE\!s%$^Q1^g02G>S2\!s\,2JQ1]O1i261H!sz$6i272a7!s2$!s+%4O:!s@'82a6!s2$8!s@392a5!s2$9!s@3:2a!}Z%:!s@'!#:U=cQ1cQ2TQ2Tg02`:S2]Q1bO1!#8%%!#7uJ!|E-=O!#6J4^!|H96!#K?$2_!|KN!#5F2!t%5h!#M=%Q!s~P!#5,+!uB-<O!~aDh!#Oi%Q1jf5!~h<!}_D!td:S2`Q2`!~s@g03CTS2a!sg&!s-&1!#VM$3DkS2b!#VM'2cQ2cg03F?S2d!sO,!zV'!sP&126S2e!yr1!yX>pQ1pQ2@!s%$]!#Sv$2f!yVF2?!x:0H!#;q%!#U$&Q1rO1Q!#M@2!wm,H!#9X%!sV&!w$G!sw7S2gQ2g!#6uAa!sb&!s-'c!s%$d!s4%!v`&e!}]1!~|>sQ1sQ2=Q2=g02aQ!vQ$!wN,!w/C<!s%$!w#H;!w#0!#X,GQ!#X$%|O!#Wv$!#W_/|!#W_'Q!#WZL!#;e$S2h!#W]IQ!#WX+Q!#WS5!|r%S2i!#WS/!#TUBS2jO4S2kQ2k!#@\:!v=,!#@;F!v^B2h!v^62h!v^T2i!vTi!#6h&l!vTPO4S2mQ2m!#@72nQ2n!|@+1!vF'!#jJ,!v8$4Q2j!s%$!#V]&2EQ!#VL+!#9C@!vc%lO2S2o!vf5l!zFW7!#^z1S2p!vp_8!vp&q!vp:S2r!vs3!u[2!uP&HQ1OO1!uU&2!uULOQ!u66S2sQ!tF5!#:y/!vx%iO!#c50!#Vv&!tW+1O1!sL$O2!#:]J!tx<!t/$3!t/&!{C0q!#b#'2tO!{F`!#C=$S2u!{FJS2vQ2v!#8DDy!s-/!#8D'!ua$!#8D%i2;2a!#;m$;!#8JD2s!s%$rQ2rQ1O!vwF!vL-u!~i>S2wQ2w!uF$2WQ!vl$2X!#Hu%1!sI%!#HuL!w0@:!#@r&!x%+xO2S2yQ2yQ29Q29g03GYQ2xO!#GPG~Q1~Q28!s%$WQ1}!s\H20Q21!s-/7Q27g03I7Q!#h?'!#<:AFQ1FQ26!s%$M!#<:F5!zI-!#i'32Q!#hb,Q23Q!#hXB!}I,!v8<!t341!t3CS2zO1S2{Q2{!t</!s202JQ2z!vA/2\!tX$6i2<3a1!te%<!{/'f2f0O6!sG'=3a13!s3$=!sG'!sA'>3a1!y#%>!sA3?3a1!#9F$?!sA3@3a1!#hU$@!sA1!s+$!|]+!{-01!{-%!th1A2a!#BW$A!sZ'S2|Q2|!s`-1!s`7!s+$7!tJ68!tJK!s+$9!sTP:!sT6!tl8i2B2a!w7%B!tr1i2C2a!vX%C!tJKi2D2a!wj%D!sZ'!{K1g03JaS2}!#A?&!s0+O4eo").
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
  Proof. pose proof sim_arm_DISTEXT. unfold arm_DIST. sim_t3. Qed.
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
  Proof. pose proof sim_arm_LENEXT. pose proof sim_fastmod. unfold arm_LEN. sim_t3. Qed.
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
