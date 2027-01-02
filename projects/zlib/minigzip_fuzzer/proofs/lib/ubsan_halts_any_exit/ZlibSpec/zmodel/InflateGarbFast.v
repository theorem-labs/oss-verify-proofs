(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateGarbBase.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_InflateGarbFast () := KReplay.lz_vm "#%AUc6ARocqVerifyHarness?AgentSubmission4spec6zmodel?InflateGarbFast8loopZ_ok!soh_okNC!soR6ZIface3arrC47Corelib4Init5Logic6eq_ind!sB88!sB%_!s`39Datatypes3fst!t`Z9iterK_na!sg`Z!sg^5!wc$!tL[!xH%le0!sgZ:!sg%step!shS;!y3&Fast7fset_ob!sj_4f_obI!xp72eq00K!s@;1I!tC^3ffs00!tD,7Numbers7BinNums1Z00!t-_7fromptr00K!ttc1!v{_5fdropC56Stdlib6ZArith6BinInt1Z6shiftr!sF<3sub!yxZ6wrap32!u3apullK!wk?2!u1=add!{A`x_inpu!~=[7arr_ge!~|\shl64!wA_64!vW=8positive02!sKG3!vf_9!x3$2_if!t9G1!x>=lt!#3+2!#8X+4bool00!tvaset_di!#9IT!sl/8!sl$len!#6Tep!uEefrom!uEeou!v2`4f_i!v-`5f!tQc6f_hold!sibbits!u>b!y0b6f!z`d4f!ypb6f!ym$!#E&b2FRC!si^Base;agree_below!t]c6cp1_ok!v7_3cp1!#@V73and00!#FE;4andb!sD<9andb_pr!~mcrom_succ!~m`x_window!#7L=eb!sC<2le!sB<6leb_!sF>2lt!sb>tb_ltK!w#<list01I!sFA0K4!t-&9micromega6VarMap1t02!sD@1!sD@3I!sD?0!sD6=RingM!s4'7Formula!tq87EnvRing5PExpr!tv8!st:1!vO<6option!ss8!t>2!up75Tauto8G!t7'5C!sJ<B!sJ&!sH6:Z!u%+=Z!sT$CheckerC!vl<4find!sqAC!sq0_sou!#Q595proj2!vA<3nat!w3F5Psatz!#BE>1Z03!w,>3Pol!w'8!t684!sOK6K!vD@;!|p%Proof02!|gB2!#7nb?!#7n,_s!#GZ[;arr_len_setK!#7-;1!#P_9x!#N#T!#Ia-lenI!t#;0!t#_!uC$!|qD4!sJF8K!#Ge@1!zc@1!}{<5eKind!#6\<uni!#6\8!se%4ki!w]6!sf31I!zoM0!{lD3Op205!sMI3!~bA1!|XN1!t@I!#:H=prod00!#;P<of_nat!#_68iff_refl!x76;ZifyClasses;rew_!sR%v!sQB3inj!sIB5mkrel!u#34Znat5Nat2Z9is_nonneg!#9cD3!sIE4K!vZA1!#BG;7nat!#bk5!x]-s!#9S7!ud2app!sKB6!sK$2I!ym@0!vQ>8inj!#CR$!t758ZifyInst7Inj_Z_Z!~SB2!#G_b7cp1_rel!snc:!#b%%_ob!sqc8copy_opG!|6=to_nat!t7c<!t7&_step!vgdf_op_o!#Ge<;le_gt_cases!#9b8or00!wNjp!wNf9cp1_shape!x@e!y{%'!sodf_out_o!wthb!snf!#l8%!#5z;Z2Nat2i!#cQ`!ze&!yp<3eq!#Q7<4neg!xyd3ok3!||iwhile3G!ssc@!ss-!}uh8f_len!|Df;!#ay&!}8i3!}8l3!}8h9!}8%len!~&gb!#_8b;!xv-!w4eopy_do!z\e=!sp'!#wHc8!sp'!tac:!so$tailG!t^_9!sm+!t_c6place!t[`7x_wsize!sjcnextK!#x|f1!v3c<!#le'!#3De5FR_eq!slc!|p%op!#DSf5!xb$!w1h!#W\S<!sl&State9code!#m#W!sm08!sm$val!sl`7!sl$!#=v=4lan!#?$_5zmas!$2eddist_pr!|~`5x_beg!}hchav!tT`6x_sane!#dpC1!zj_5fstep02!sjf1!yw`;is_distcode!zhfa!#wr`dodistI!v3e0!uB`3BAD!#`gYQMSG_invalid!vw$ance_too_far_back!t#ZI!t#8cod!#D-c7!w<%!#@hc9!sn&_S!spc;!#3T&!#V0ffdr!#RQh!$#O$!spf<!uU,ut!ssnbf!#SJj!vKg!tf$!spe5fsma!#T:dplace!#@6f?!#Pl-!svf=!#G\'!stg<!#J|'!ssf3fs!yhe!~s%!~re<!$8{'!~shpull!{Nibits!spf7len_pr!#7tc:!}y%dr!#]Wd!sq&pul!yad;!sq,2!w:fob!uWh!sp%!uVg:!sp+2!$C]Zwrap8!#F{admask!#A1_:is_len!#D=V!tZ/5do!#Z\U!tX04TYPE!vkZO!#Ac-literal_length!#Aig6!uU$G!#5selen!#Age:!#3C%!#5qg_ob!#@#f!#aD%!spf;!$EA&!uUf;!vH+!tff!w<,!#;nc:!#;n%!#?8f!#vm&twic!#J<flen!zaffast_trip!#`fbl!#WWf9!uM%rel!$Ar`!uK'I!#V,B0!sH<3sum!$QW`6x_la!$Ir`5x_endK!tr@1!sEA2!y9elo!#|`k!sq$n!ztiloopN!}Me!yB'!~Cg7f_i!#sMg!vG&_S!#=C_<ic!#7J%buf!uRefx_of'K!t`_5icall!$g1T!sk0=i!s3%_state!$fvT!t`7!skcregs!$hP`3ffx!$+|d7ff0_of!#y+c5ffue!#jD`;ic_avail_in!$%@<mul!{Jc!t4&!$\aU!sp08ic!$ghX!#Hy1c_next!$_%U!v\4!sn$!uMes!#vsX!sl5!#l3V!sl5nex!uHa9is!$W}&!sm_7is!#mj$!}kc1!tUd!$crV!sk4!#usc9ic!#8z%!$j'd!~Q>!$tr$l!$jKd!$f]b!sl%!wBd9iset_m!#qab9!#=C$msg!#<P_2iw!$Rw[5iterZ!u<`3w_c!sgcr!sgc!y+`<!#?D&fas!#Sudifast_f!#8[a6ir!#8Vc!#\2%!#3+c!#z:&!#3ue!}5n!t\d=!}5%!#=Qf>!sq-!w|c!sr&!#A~'!sr_?!sr/outI!#3nb!#F+c3c!$4]d3ff!#a%c:!#LJ%!#Nye:!#HO%!#a'gfuel!%6lU!$f-2=!#=o'_set!$j\<1!#Qni!#SPeB!#7+-_!s}$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
Definition cp1_ok (ON : Z) (f : ffs) : bool :=
  (0 <=? f_out f) && (f_out f <? ON)
  && match f_from f with FWin _ => true | FOut i => (0 <=? i) && (i <? f_out f) end.

(* [comment removed for export] *)
Fixpoint loop_okN {A} (n : nat) (step : A -> bool * A) (ok : A -> bool) (a : A) : bool :=
  match n with
  | O => true
  | S n' => ok a && (let '(c, a') := step a in if c then loop_okN n' step ok a' else true)
  end.
Definition loopZ_ok {A} (n : Z) (step : A -> bool * A) (ok : A -> bool) (a : A) : bool :=
  loop_okN (Z.to_nat n) step ok a.

Definition copy_op_step (x : ffx) (f : ffs) : bool * ffs :=
  let f := cp1 x f in let f := fset_op f (wrap32 (f_op f - 1)) in (negb (f_op f =? 0), f).
Definition copy_opG (x : ffx) (ON : Z) (f : ffs) : bool := loopZ_ok (f_op f) (copy_op_step x) (cp1_ok ON) f.

Definition ok3 (x : ffx) (ON : Z) (f : ffs) : bool := cp1_ok ON f && cp1_ok ON (cp1 x f) && cp1_ok ON (cp1 x (cp1 x f)).
Definition copy_while3_step (x : ffx) (f : ffs) : bool * ffs :=
  if 2 <? f_len f then let f := cp1 x (cp1 x (cp1 x f)) in (true, fset_len f (wrap32 (f_len f - 3))) else (false, f).
Definition copy_while3G (x : ffx) (ON : Z) (f : ffs) : bool :=
  loopZ_ok (f_len f) (copy_while3_step x) (fun f => if 2 <? f_len f then ok3 x ON f else true) f.
Definition copy_do3_step (x : ffx) (f : ffs) : bool * ffs :=
  let f := cp1 x (cp1 x (cp1 x f)) in let f := fset_len f (wrap32 (f_len f - 3)) in (2 <? f_len f, f).
Definition copy_do3G (x : ffx) (ON : Z) (f : ffs) : bool := loopZ_ok (f_len f + 1) (copy_do3_step x) (ok3 x ON) f.
Definition copy_tailG (x : ffx) (ON : Z) (f : ffs) : bool :=
  if negb (f_len f =? 0) then cp1_ok ON f && (if 1 <? f_len (cp1 x f) then cp1_ok ON (cp1 x f) else true) else true.

(* [comment removed for export] *)
Definition place (x : ffx) (f : ffs) : ffs :=
  if x_wnext x =? 0 then
    let f := fset_from f (FWin (x_wsize x - f_op f)) in
    if f_op f <? f_len f then
      let f := fset_len f (wrap32 (f_len f - f_op f)) in
      let f := copy_op x f in
      fset_from f (FOut (f_out f - f_dist f))
    else f
  else if x_wnext x <? f_op f then
    let f := fset_from f (FWin (x_wsize x + x_wnext x - f_op f)) in
    let f := fset_op f (wrap32 (f_op f - x_wnext x)) in
    if f_op f <? f_len f then
      let f := fset_len f (wrap32 (f_len f - f_op f)) in
      let f := copy_op x f in
      let f := fset_from f (FWin 0) in
      if x_wnext x <? f_len f then
        let f := fset_op f (x_wnext x) in
        let f := fset_len f (wrap32 (f_len f - f_op f)) in
        let f := copy_op x f in
        fset_from f (FOut (f_out f - f_dist f))
      else f
    else f
  else
    let f := fset_from f (FWin (x_wnext x - f_op f)) in
    if f_op f <? f_len f then
      let f := fset_len f (wrap32 (f_len f - f_op f)) in
      let f := copy_op x f in
      fset_from f (FOut (f_out f - f_dist f))
    else f.
Definition placeG (x : ffx) (ON : Z) (f : ffs) : bool :=
  if x_wnext x =? 0 then
    let f := fset_from f (FWin (x_wsize x - f_op f)) in
    if f_op f <? f_len f then copy_opG x ON (fset_len f (wrap32 (f_len f - f_op f))) else true
  else if x_wnext x <? f_op f then
    let f := fset_from f (FWin (x_wsize x + x_wnext x - f_op f)) in
    let f := fset_op f (wrap32 (f_op f - x_wnext x)) in
    if f_op f <? f_len f then
      let f := fset_len f (wrap32 (f_len f - f_op f)) in
      copy_opG x ON f &&
      let f := copy_op x f in
      let f := fset_from f (FWin 0) in
      if x_wnext x <? f_len f then
        let f := fset_op f (x_wnext x) in
        let f := fset_len f (wrap32 (f_len f - f_op f)) in
        copy_opG x ON f
      else true
    else true
  else
    let f := fset_from f (FWin (x_wnext x - f_op f)) in
    if f_op f <? f_len f then copy_opG x ON (fset_len f (wrap32 (f_len f - f_op f))) else true.

Fixpoint dodistG (x : ffx) (s : inflate_state) (ON : Z) (k : nat) (here : Z) (f : ffs) : bool :=
  match k with
  | O => true
  | S k' =>
    let op := code_bits here in
    let f := fdrop f op in
    let op := code_op here in
    if negb (Z.land op 16 =? 0) then
      let f := fset_dist f (code_val here) in
      let op := Z.land op 15 in
      let f := if f_bits f <? op then
                 let f := fpull x f in
                 if f_bits f <? op then fpull x f else f
               else f in
      let f := fset_dist f (wrap32 (f_dist f + Z.land (wrap32 (f_hold f)) (zmask op))) in
      let f := fdrop f op in
      let op := wrap32 (f_out f - x_beg x) in
      if op <? f_dist f then
        let op := wrap32 (f_dist f - op) in
        if (x_whave x <? op) && negb (x_sane x =? 0) then true
        else
          let f := fset_op f op in
          placeG x ON f &&
          let f := place x f in
          copy_while3G x ON f && copy_tailG x ON (copy_while3 x f)
      else
        let f := fset_from f (FOut (f_out f - f_dist f)) in
        copy_do3G x ON f && copy_tailG x ON (copy_do3 x f)
    else if Z.land op 64 =? 0 then
      dodistG x s ON k' (code_at s (is_distcode s) (code_val here + Z.land (f_hold f) (zmask op))) f
    else true
  end.

Fixpoint dolenG (x : ffx) (s : inflate_state) (ON : Z) (k : nat) (here : Z) (f : ffs) : bool :=
  match k with
  | O => true
  | S k' =>
    let op := code_bits here in
    let f := fdrop f op in
    let op := code_op here in
    if op =? 0 then (0 <=? f_out f) && (f_out f <? ON)
    else if negb (Z.land op 16 =? 0) then
      let f := fset_len f (code_val here) in
      let op := Z.land op 15 in
      let f := if negb (op =? 0) then
                 let f := if f_bits f <? op then fpull x f else f in
                 let f := fset_len f (wrap32 (f_len f + Z.land (wrap32 (f_hold f)) (zmask op))) in
                 fdrop f op
               else f in
      let f := fpull2_if x f in
      dodistG x s ON 4 (code_at s (is_distcode s) (Z.land (f_hold f) (x_dmask x))) f
    else if Z.land op 64 =? 0 then
      dolenG x s ON k' (code_at s (is_lencode s) (code_val here + Z.land (f_hold f) (zmask op))) f
    else true
  end.

Definition fast_tripG (x : ffx) (s : inflate_state) (ON : Z) (f : ffs) : bool :=
  let f := fpull2_if x f in
  dolenG x s ON 4 (code_at s (is_lencode s) (Z.land (f_hold f) (x_lmask x))) f.

(* [comment removed for export] *)
Fixpoint fast_loopN (x : ffx) (s : inflate_state) (ON : Z) (n : nat) (f : ffs) : bool :=
  match n with
  | O => true
  | S n' => fast_tripG x s ON f &&
            match fast_trip x s f with
            | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then fast_loopN x s ON n' f' else true
            | FBreak _ _ _ => true
            end
  end.

(* [comment removed for export] *)
Definition ffx_of' (s : inflate_state) (c : icall) (r : iregs) : ffx :=
  let in_ := ic_next_in c in
  let last := in_ + wrap32 (ic_avail_in c - 5) in
  let out := ic_next_out c in
  let beg := out - wrap32 (ir_out r - ic_avail_out c) in
  let end_ := out + wrap32 (ic_avail_out c - 257) in
  mkFX (ic_input c) last beg end_ (is_wsize s) (is_whave s) (is_wnext s) (is_window s)
       (zmask (is_lenbits s)) (zmask (is_distbits s)) (is_sane s).
Definition ff0_of' (s : inflate_state) (c : icall) : ffs :=
  mkF (ic_next_in c) (ic_next_out c) (is_hold s) (is_bits s) 0 0 0 (FOut 0) (ic_outbuf c).
Definition ffuel (c : icall) : nat := Z.to_nat (8 * ic_avail_in c + ic_avail_out c + 80).

(* [comment removed for export] *)
Definition ffG (w : iw) : bool :=
  let s := w_s w in let c := w_c w in let r := w_r w in
  fast_loopN (ffx_of' s c r) s (arr_len (ic_outbuf c)) (ffuel c) (ff0_of' s c).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section FastRel.
  Variable x : ffx.
  Variable s : inflate_state.
  Variable ON : Z.

  (* [comment removed for export] *)
  Definition FR (f : ffs) (ob' : arr) : Prop := agree_below (f_out f) (f_ob f) ob' /\ arr_len (f_ob f) = ON.

  Lemma fset_ob_ob : forall f ob, f_ob (fset_ob f ob) = ob.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##,yp'0h02obh11fi001fh26f_bitsi01!s0&h36f_disti02!s0&h46f_fromi03!s0&h56f_holdi04!s0&h64f_ini05!s-$h75f_leni06!s/%h84f_obi07!s-$h94f_opi0!s=$ph:5f_outi09!s/%p;2p;1p;3p10000p6061000R0p10019!s6+1p8g002BR2p4p70R!sV$3=p4p710p8P3P1!s+$!s2$!sB$Y!sB%R!s8+47R1!sV04p721!sE,T!sE@5U!sE8R1!sG'6V!sE,p1007S!tO&4!s8'8T!s8&3p8P1!ty$4!u#%P0!uU$9Vj23Tg00:Zj12Tg00;[j30Tg00<5j21!s/$OR0P0f1R0f0R3'3#2=023^02P3g00=QR4g00=o1123X02X82W4X94X34X74X24X54X:4W6f8f7f6f5f4f3f2P0P3O9n01!wK$0190105109104101106102108103107W1o"). Qed.
  Lemma fset_ob_twice : forall f a b, fset_ob (fset_ob f a) b = fset_ob f b.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'ap'0h01ah11bh21fi001fh36f_bitsi01!s0&h46f_disti02!s0&h56f_fromi03!s0&h66f_holdi04!s0&h74f_ini05!s-$h85f_leni06!s/%h94f_obi07!s-$h:4f_opi08!s-$h;5f_outi09!s/%p;2p;3p;9g009Vj20Tg00;[j33Tg00?5l92Tg00<5j21!s/$OR0P0g002BR1f2R2f1R3'0f0R4'01024530^11]0P4g00=QR5g00=of:f9f8R6f7R7f6R8f5R9f4R:f3R;P2M92/04,10X11X01X91W5X:5X45X85X35X65X;5W7P6P7P8P9P:P;P2P3P4O9n01100000190105109104101106102108103107W2o"). Qed.
(* [comment removed for export] *)

  Ltac ff_red := cbv beta iota zeta delta [cp1 fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob
                                            f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob].
  Ltac ff_red_in H := cbv beta iota zeta delta [cp1 fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob
                                            f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob] in H.
  Ltac ff_comm :=
    intros; repeat match goal with f : ffs |- _ => destruct f end;
    cbv beta iota zeta delta [cp1 fdrop fpull fpull2_if fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob
                             f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob];
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.

  (* [comment removed for export] *)
  Lemma fdrop_ob : forall f ob n, fdrop (fset_ob f ob) n = fset_ob (fdrop f n) ob.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##+`p'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:1nh;2obp;2p;3p;1p;9g009Vj20Tg00@7j21Tg00;[j32Tg00A9j24!s/$Yj27Tg00B6j16Tg00?5l93Tg00<5j25!s/$OR0g002BR1g00=QR2P0f0R3f2R4'0f1R5'11135/04520P4g00=of8R6f7R7f6R8fBR9'4f5R:/79#6f4R;f3R<P4P5fCR=M93,50P6P7P8P:P;P!s@$P3M93R>/0=/1911>9/0=520eX71W3X82X22X62X12X42X92X52!sh5O9n01100000190105109104101106102108103107W:W;W0o"). Qed.
  Lemma fpull_ob : forall f ob, fpull x (fset_ob f ob) = fset_ob (fpull x f) ob.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##,Mp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:2obp;2p;3p;1p;9g009Vj20Tg00C4j21Tg00;[j35Tg00D6j14!s/$Tj23Tg00E1j1<Tg00F5j3;Tg00G4j29Tg00H1j18!s/$oj12Tg00B6j17Tg00?5l96Tg00<5j2:!s/$OR0g002BR1P0p,1xR2f0R3f1R4'0'11123/04550P4g00=QR5g00=of8R6g00ITR7#4'3f7R8f6R9%<2=;56f5R:'9'3#8%27#2#2#4,3:#7f4R7f3R;f2R<P4fBR=M96,:0P6P8P9P:P7P;P<P4P3M96R>/0=,12112>/0=550eX71W3X85X25X65X15X45X95W5!sg5O9n01100000190105109104101106102108103107W:W0o"). Qed.
  Lemma fpull2_if_ob : forall f ob, fpull2_if x (fset_ob f ob) = fset_ob (fpull2_if x f) ob.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##5<p'0h01bi001bh11fi011fh26f_bitsi0!s0'h36f_disti0!s0'h46f_fromi0!s0'h56f_holdi0!s0'h64f_ini0!s-%h75f_leni0!s/&h84f_obi0!s-%h94f_opi0!s-%h:5f_outi0!s/&h;2obp;2p;3p;1p;9g009Vj23Tg00J9j27Tg00;[j3:Tg00K?j18Tg00D6j1;!s8$dj2>!s8$Tj20Tg00E1j1=Tg00F5j35Tg00G4j22Tg00H1j14!s/$oj19Tg00B6j16Tg00?5l91Tg00<5j2<!s/$OR0g002BR1P0p,1xR2f0R3f1R4'3'71723/345:0P4g00=QR5g00=oR6f5R7g00ITR8#!s$%;'>g00LAR9P9P9P0P3f:R:%;8R;'0R</0;R=f9R>f8R?%=2R@=55:f7RA'2'0#4A55@<%98#9#9#;R8,0A#6R<!sC%RB10<8#6R<f6RCP7f4RDf3REfDRFM91P:P>P?PAPCP7PDPEPFM91n010!s#$20000P0P5!td%P=P>PBP<!sS'f2R<!sj7<!sj4R:P?n011!s;$19010610:105102107103109104108!t=$:PA!sUQC!sUQ7!sUQD!sUQE!sUQ<!sUM6P:P4!sUKFM915:0P310>;RF/0;P?A55@>/2C,0A!yO%F10C8#6RF!yE%10F8#6!x6'fC!y;$,<0!xP3P!s>&!tZ$001!xU%b0!sL24P3M91RFfBR>'3,72172F/3>5:0eX81W4X95X35X75X25X55X:5W6!sj5O9!uj-1!uj>W;W1o"). Qed.
  Lemma fset_dist_ob : forall f ob v, fset_dist (fset_ob f ob) v = fset_ob (fset_dist f v) ob.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##+9p'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:2obh;1vp;2p;3p;9g009Vj21Tg00Laj20Tg00;[j33Tg00?5l92Tg00<5j24!s/$OR0g002BR1g00=QR2P0f0R3f2R4'1f1R5'01035/14530P4g00=of8R6f7R7f6R8f5R9f4R:fBR;P4P5fCR<M92,40P6P7P8P9P:f3R=P4P5P3M92R>/1</0;10>;/1<530eX71W3X82X22X62X12X42X92X52!sj,P!sh&O9n01100000190105109104101106102108103107W;W:W0o"). Qed.
  Lemma fset_len_ob : forall f ob v, fset_len (fset_ob f ob) v = fset_ob (fset_len f v) ob.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##+9p'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:2obh;1vp;2p;3p;9g009Vj21Tg00Mgj20Tg00;[j33Tg00?5l92Tg00<5j24!s/$OR0g002BR1g00=QR2P0f0R3f2R4'1f1R5'01035/14530P4g00=of8R6f7R7f6R8f5R9fBR:f3R;P4P5fCR<M92,40P6P7P8P9f4R=P!sB$P3M92R>/1</0:10>:/1<530eX71W3X82X22X62X12X42X92X52!sj'P!sh+O9n01100000190105109104101106102108103107W;W:W0o"). Qed.
  Lemma fset_op_ob : forall f ob v, fset_op (fset_ob f ob) v = fset_ob (fset_op f v) ob.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##+9p'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:2obh;1vp;2p;3p;9g009Vj21Tg00Nlj20Tg00;[j33Tg00?5l92Tg00<5j24!s/$OR0g002BR1g00=QR2P0f0R3f2R4'1f1R5'01035/14530P4g00=of8R6f7R7f6R8f5R9f4R:f3R;fBR<P5fCR=M92,40P6P7P8P9P:P;P4P5P3M92R>/1=/0<10></1=530eX71W3X82X22X62X12X42X92X52!sh5O9n01100000190105109104101106102108103107W;W:W0o"). Qed.
  Lemma fset_from_ob : forall f ob v, fset_from (fset_ob f ob) v = fset_ob (fset_from f v) ob.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##+;p'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:2obh;1vp;2p;3p;9g009Vj21Tg00P0j20Tg00;[j33Tg00?5l92Tg00<5j24!s/$OR0g002BR1g00=oR2P0f0R3f2R4'1f1R5'01035/14530P4g00=QR6f8R7f7R8f6R9f5R:f4R;f3R<P4fBR=fCR>M92,40P7P8P9P:P;P<P4P5P3M92R?/1>/0=10?=/1>530eX71X32X86X26X66X16X46X96W5!sh5O9n01100000190105109104101106102108103107W;W:W0o"). Qed.
  Lemma fset_out_ob : forall f ob v, fset_out (fset_ob f ob) v = fset_ob (fset_out f v) ob.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##+9p'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:2obh;1vp;2p;3p;9g009Vj21Tg00Q6j20Tg00;[j33Tg00?5l92Tg00<5j24!s/$OR0g002BR1g00=QR2P0f0R3f2R4'1f1R5'01035/14530P4g00=of8R6fBR7f6R8f5R9f4R:f3R;P4P5fCR<M92,40P6f7R=P8P9P:P!sB$P3M92R>/1</0710>7/1<530eX71W3X82X22X62X12X42X92X52P6P!sh2O9n01100000190105109104101106102108103107W;W:W0o"). Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
  Lemma f_in_ob : forall f ob, f_in (fset_ob f ob) = f_in f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'lp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:2obp;2p;1p;3p;9g009Vj22Tg00R;j10Tg00;[j31Tg00<5j23Tg00?5l94!s8$OR0g002BR1P0g00=QR0f0R2f1R3'2#0%0231P3g00=of8R4,30P4f7R5f6R6f5R7f4R8f3R9f2R:P3P2M94R;fB!sb%;510eX71W3X80X20X60X10X40X90X50P4P5P6P7P8P9P!sd$O9n01100000190105109104101106102108103107W:W0o"). Qed.
  Lemma f_out_ob : forall f ob, f_out (fset_ob f ob) = f_out f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'lp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:2obp;2p;1p;3p;9g009Vj22Tg00S<j10Tg00;[j31Tg00<5j23Tg00?5l94!s8$OR0g002BR1P0g00=QR0f0R2f1R3'2#0%0231P3g00=of7R4,30f8R5P4f6R6f5R7f4R8f3R9f2R:P3P2M94R;fB!sb%;510eX71W3X80X20X60X10X40X90X50P5P4P6P7P8P9P!sd$O9n01100000190105109104101106102108103107W:W0o"). Qed.
  Lemma f_hold_ob : forall f ob, f_hold (fset_ob f ob) = f_hold f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'lp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:2obp;2p;1p;3p;9g009Vj22Tg00T>j10Tg00;[j31Tg00<5j23Tg00?5l94!s8$OR0g002BR1P0g00=QR0f0R2f1R3'2#0%0231P3g00=of6R4,30f8R5f7R6P4f5R7f4R8f3R9f2R:P3P2M94R;fB!sb%;510eX71W3X80X20X60X10X40X90X50P5P6P4P7P8P9P!sd$O9n01100000190105109104101106102108103107W:W0o"). Qed.
  Lemma f_bits_ob : forall f ob, f_bits (fset_ob f ob) = f_bits f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'lp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:2obp;2p;1p;3p;9g009Vj22Tg00UAj10Tg00;[j31Tg00<5j23Tg00?5l94!s8$OR0g002BR1P0g00=QR0f0R2f1R3'2#0%0231P3g00=of5R4,30f8R5f7R6f6R7P4f4R8f3R9f2R:P3P2M94R;fB!sb%;510eX71W3X80X20X60X10X40X90X50P5P6P7P4P8P9P!sd$O9n01100000190105109104101106102108103107W:W0o"). Qed.
  Lemma f_len_ob : forall f ob, f_len (fset_ob f ob) = f_len f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'lp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:2obp;2p;1p;3p;9g009Vj22Tg00VDj10Tg00;[j31Tg00<5j23Tg00?5l94!s8$OR0g002BR1P0g00=QR0f0R2f1R3'2#0%0231P3g00=of4R4,30f8R5f7R6f6R7f5R8P4f3R9f2R:P3P2M94R;fB!sb%;510eX71W3X80X20X60X10X40X90X50P5P6P7P8P4P9P!sd$O9n01100000190105109104101106102108103107W:W0o"). Qed.
  Lemma f_dist_ob : forall f ob, f_dist (fset_ob f ob) = f_dist f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'lp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:2obp;2p;1p;3p;9g009Vj22Tg00WFj10Tg00;[j31Tg00<5j23Tg00?5l94!s8$OR0g002BR1P0g00=QR0f0R2f1R3'2#0%0231P3g00=of3R4,30f8R5f7R6f6R7f5R8f4R9P4f2R:P3P2M94R;fB!sb%;510eX71W3X80X20X60X10X40X90X50P5P6P7P8P9P4P!sd$O9n01100000190105109104101106102108103107W:W0o"). Qed.
  Lemma f_op_ob : forall f ob, f_op (fset_ob f ob) = f_op f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'lp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:2obp;2p;1p;3p;9g009Vj22Tg00XIj10Tg00;[j31Tg00<5j23Tg00?5l94!s8$OR0g002BR1P0g00=QR0f0R2f1R3'2#0%0231P3g00=of2R4,30f8R5f7R6f6R7f5R8f4R9f3R:P4P3P2M94R;fB!sb%;510eX71W3X80X20X60X10X40X90X50P5P6P7P8P9P!sd&O9n01100000190105109104101106102108103107W:W0o"). Qed.
  Lemma f_from_ob : forall f ob, f_from (fset_ob f ob) = f_from f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'mp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:2obp;2p;1p;3p;9g009Vj22Tg00YJj10Tg00;[j31Tg00<5j23Tg00?5l94!s8$OR0g002BR1P0g00=oR0f0R2f1R3'2#0%0231P3g00=QR41303f8R5f7R6f6R7f5R8f4R9f3R:f2R;P3P2M94R<fB!sc%<510eX71X30X84X24X64X14X44X94W5P5P6P7P8P9P:P!sd$O9n01100000190105109104101106102108103107W:W0o"). Qed.
  Lemma f_ob_len : forall f v, f_ob (fset_len f v) = f_ob f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'jp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:1vp;2p;1p;3p;9g00Mgj22Tg00:Zj10Tg00;[j31Tg00<5j23Tg00?5l94!s8$OR0g00=QR1P0g002BR0f0R2f1R3'2#0%0231P3g00=o1302f8R4f7R5f6R6f5R7f4R8f3R9f2R:P3P2M94R;fB!sa%;510eX70W3X81X21X61X11X41X91X51P4P5P6P7P8P9P!sd$O9n01100000190105109104101106102108103107W:W0o"). Qed.
  Lemma f_out_len : forall f v, f_out (fset_len f v) = f_out f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'ip'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:1vp;2p;1p;3p;9g00Mgj22Tg00S<j10Tg00;[j31Tg00<5j23Tg00?5l94!s8$OR0g00=QR1P0f0R0f1R2'2#0%00511P2g00=og002Bf7R3,31f8R4P3f6R5f5R6f4R7f3R8f2R9P2P0M94R:fB!sh%:511eW7W3X81X21X61X11X41X91X51P4P3P5P6P7P8P!sc$O9n01100000190105109104101106102108103107W:W0o"). Qed.
  Lemma f_out_pull : forall f, f_out (fpull x f) = f_out f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'ep'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&p;2p;1p;3p;9g00C4j22Tg00S<j10Tg00;[j31Tg00<5j23Tg00?5l94!s8$OR0P0g00=QR0p,1xR1f0R2'2#0%0231P2g00=og002Bf7R3,30f8R4P3f6R5f5R6f4R7f3R8f2R9f1R:P2M94R;,21#0%0;510eW7W3X80X20X60X10X40X90X50P4P3P5P6P7P8P9P:P2O9n01100000190105109104101106102108103107W0o"). Qed.
  Lemma f_ob_pull : forall f, f_ob (fpull x f) = f_ob f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'fp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&p;2p;1p;3p;9g00C4j22Tg00:Zj10Tg00;[j31Tg00<5j23Tg00?5l94!s8$OR0P0g002BR0p,1xR1f0R2'2#0%0231P2g00=QR3g00=o1302f8R4f7R5f6R6f5R7f4R8f3R9f2R:f1R;P2M94R<,21#0%0<510eX70W3X83X23X63X13X43X93W5P4P5P6P7P8P9P:P;P2O9n01100000190105109104101106102108103107W0o"). Qed.
  Lemma f_ob_op : forall f v, f_ob (fset_op f v) = f_ob f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'jp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:1vp;2p;1p;3p;9g00Nlj22Tg00:Zj10Tg00;[j31Tg00<5j23Tg00?5l94!s8$OR0g00=QR1P0g002BR0f0R2f1R3'2#0%0231P3g00=o1302f8R4f7R5f6R6f5R7f4R8f3R9f2R:P3P2M94R;fB!sa%;510eX70W3X81X21X61X11X41X91X51P4P5P6P7P8P9P!sd$O9n01100000190105109104101106102108103107W:W0o"). Qed.
  Lemma f_out_op : forall f v, f_out (fset_op f v) = f_out f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'ip'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:1vp;2p;1p;3p;9g00Nlj22Tg00S<j10Tg00;[j31Tg00<5j23Tg00?5l94!s8$OR0g00=QR1P0f0R0f1R2'2#0%00511P2g00=og002Bf7R3,31f8R4P3f6R5f5R6f4R7f3R8f2R9P2P0M94R:fB!sh%:511eW7W3X81X21X61X11X41X91X51P4P3P5P6P7P8P!sc$O9n01100000190105109104101106102108103107W:W0o"). Qed.
  Lemma f_ob_out : forall f v, f_ob (fset_out f v) = f_ob f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'jp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:1vp;2p;1p;3p;9g00Q6j22Tg00:Zj10Tg00;[j31Tg00<5j23Tg00?5l94!s8$OR0g00=QR1P0g002BR0f0R2f1R3'2#0%0231P3g00=o1302f8R4f7R5f6R6f5R7f4R8f3R9f2R:P3P2M94R;fB!sa%;510eX70W3X81X21X61X11X41X91X51P4P5P6P7P8P9P!sd$O9n01100000190105109104101106102108103107W:W0o"). Qed.
  Lemma f_out_out : forall f v, f_out (fset_out f v) = v.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'dp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:1vp;2p;1p;3p;9g00Q6j22Tg00S<j11Tg00;[j30Tg00<5j23Tg00?5l94!s8$OR0g00=QR1P0f0R0f1R2'2#1=012P2g00=og002BfBR3,31f8R4f7R5f6R6f5R7f4R8f3R9f2R:P2P0M94/23!se$3eW7W3X81X21X61X11X41X91X51P4P5P6P7P8P9P!s^$O9n01100000190105109104101106102108103107W:W0o"). Qed.
  Lemma f_ob_drop : forall f n, f_ob (fdrop f n) = f_ob f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'jp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:1np;2p;1p;3p;9g00@7j22Tg00:Zj10Tg00;[j31Tg00<5j23Tg00?5l94!s8$OR0g00=QR1P0g002BR0f0R2f1R3'2#0%0231P3g00=o1302f8R4f7R5f6R6f5R7f4R8f3R9f2R:P3P2M94R;fB!sa%;510eX70W3X81X21X61X11X41X91X51P4P5P6P7P8P9P!sd$O9n01100000190105109104101106102108103107W:W0o"). Qed.
  Lemma f_out_drop : forall f n, f_out (fdrop f n) = f_out f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'ip'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h84f_opi0!s-%h95f_outi0!s/&h:1np;2p;1p;3p;9g00@7j22Tg00S<j10Tg00;[j31Tg00<5j23Tg00?5l94!s8$OR0g00=QR1P0f0R0f1R2'2#0%00511P2g00=og002Bf7R3,31f8R4P3f6R5f5R6f4R7f3R8f2R9P2P0M94R:fB!sh%:511eW7W3X81X21X61X11X41X91X51P4P3P5P6P7P8P!sc$O9n01100000190105109104101106102108103107W:W0o"). Qed.
  Lemma f_ob_pull2 : forall f, f_ob (fpull2_if x f) = f_ob f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##0Sp'0h01fi001fh11bi011bh26f_bitsi0!s0'h36f_disti0!s0'h46f_fromi0!s0'h56f_holdi0!s0'h64f_ini0!s-%h75f_leni0!s/&h84f_obi0!s-%h94f_opi0!s-%h:5f_outi0!s/&p;1p;2p;3p;9g00UAj1<Tg00K?j18Tg00D6j15!s8$dj24Tg00C4j23Tg00:Zj11Tg00;[j32!sS$Tj20Tg00E1j1>Tg00F5j3;Tg00G4j2:Tg00H1j19!s/$oj16Tg00B6j1=Tg00?5l97Tg00<5j2@Tg00J9j2?!s8$OR0P0g002BR1g00LAR2P0f0R3#<g00ITR4#8!s$$5R5'4p,1xR61363'3P3n010!s#$20000#1%13R732P3g00=QR8g00=of5R9/45P2P2P0P1!s+$3f:R:%54R;'0R</0;f9R;f8R=%>6R>=;8:f7R?':'0#9A;8><%64#6#6#5R4,0?#=R>!sC%10>4#=f6R>P9f4R4f3R<f2R@M97P:P;P=P?P>P9P4P<P@M97!u$1!u8$!s7%19010610:105102107103109104108=21@P3f1R;,@1R:P:!s^$1!sn'b!uL%!t;0P;P3M97R2#</451362,36P2!vQ52521eX81W4X98X38X78X28X58X:8W6!s{5O9!u'JW01?63#1=217^00eo"). Qed.
  Lemma f_out_pull2 : forall f, f_out (fpull2_if x f) = f_out f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##0Pp'0h01fi001fh11bi011bh26f_bitsi0!s0'h36f_disti0!s0'h46f_fromi0!s0'h56f_holdi0!s0'h64f_ini0!s-%h75f_leni0!s/&h84f_obi0!s-%h94f_opi0!s-%h:5f_outi0!s/&p;1p;2p;3p;9g00UAj1<Tg00K?j18Tg00D6j15!s8$dj24Tg00C4j23Tg00S<j11Tg00;[j32!sS$Tj20Tg00E1j1>Tg00F5j3;Tg00G4j2:Tg00H1j19!s/$oj16Tg00B6j1=Tg00?5l97Tg00<5j2@Tg00J9j2?!s8$OR0P0g00=QR1g00LAR2P0f0R3#<g00ITR4#8!s$$5R5'4p,1xR61363'3P3n010!s#$20000#1%13R732P3g00=og002Bf5R8/45P2P2P0P1!s+$3f:R9%54R:'0R;/0:f9R:f8R<%>6R==;19f7R>':'0#9A;1=;%64#6#6#5R4,0>#=R=!sC%10=4#=f6R=P8f4R4f3R;f2R?M97P9P:P<P>P=P8P4P;P?M97!t~1P>n01!s7%19010610:105102107103109104108=21:P31@1<R:P:!s[$1!sk'b!uI%!t80f1R2P3M97R:#</45136:,36!sa$!vN2:521eW8W4X91X31X71X21X51X:1X61!s}1P2P3O9!u&JW01?63#1=217^00eo"). Qed.

  Lemma cp1_rel : forall f ob', FR f ob' -> cp1_ok ON (fset_ob f ob') = true ->
    exists ob1, cp1 x (fset_ob f ob') = fset_ob (cp1 x f) ob1 /\ FR (cp1 x f) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##RFp'0h03ob1h11Ch24__x1h32CFh41Hh54__x2h61mh71nh82AGh91Lh:7__arithh;4__ffh<8__varmaph=5__with>1ii001ih?2C0h@2C1hA3CF0hB3CF1hC4__x3hD5heq_vhE1zhF2HvhG1fi011fhH5fbitshI5fdisthJ5ffromi02!s/%hK5fholdhL3finhM4flenhN3fobhO3fophP4fouthQ3ob'hR1vi036f_bitsi046f_disti056f_!t#%66f_holdi074f_ini085f_leni094f_obi0:4f_opi0;5f_outi0<1xp;2p;1p;3p;9p;4p;7p;5p;8p;6g00ZMj2RTg00S<j1:Tg00:Zj1=Tg00[Pj37Tg009Vj23Tg00\\j2VTg00]cj2>Tg00^cR0j21Tg00YJj1ZTg00_>j2QTg00?5l94!s8$\j3PTg00D6j1i!s/$Tj2JTg00`?j1KTg00aEj1dTg00Kdj2;Tg00bJj2M!s/$gj2DTg00cCj2_!s/$cj29Tg00d?j2^Tg00;[j3ETg00<5j2I!sA$_j1]Tg00e?j1\!s/$_j2LTg00f=j1[!s/$[j4TTg00g9j1z!s/$Wj1yTg00hBj2STg00Hoj1x!s8$ej4CTg00iPj1wTg00j2j2v!s/$Uj7tTg00k9j2r!s/$[j2qTg00lGj3p!s/$fj4oTg00mXj5nTg00n3j1N!s/$Rj2OTg00o;j1h!s/$Yj2gTg010:j3f!s/$cj3WTg011Lj2eTg0128j3j!vP$?j1k!s8$Xj8lTg013hj4mTg003Yj6XTg014kj4UTg015Fj4c!s/$`j2YTg016_j2bTg00F5j3aTg0179j4sTg0188j7`!s/$\j8uTg00=QR1f1R2,Y1f0R33Ep=8g00LAR4g019@R57E3p=0g00<OR6?E23p=?g002BR7/b3p=Ag019`R8/M3p=5f2R91;23'Qp=6Aa123p=2P1P9P2P3Csp=<1D83p=BAE!sB$@1Y13p=HP2g01:>R:g01:]R;P;g01;=R<P3g01;]F`p=Gf3R=P:P;P;P<!sx%Gup=F1R23P0%:9%=9R>;72p,2ONR?,8>13=9,V?#0p,1xR>f5R@f4RA'3'>1>>@RB/33'?1RB3'1X07#A[P3%:A%=A;7=%=@/8?f6RB/3@!sl$P6%:3%=3f7RC37%=2/8?f9RD,39RE#:RF#5?6F?g00=oRFP4%ZEP5%53REf:RG,3=#:763n0110<000210100!s'$'Q#0f;RH,3A,>>1>>ARI!tj$%:I%=IRI;7318I?'1!tw&]1]9]8PCf8RIPCPBP@PAP=!v4%M94RJ#:%=JfHRJ37PDP!sJ2M94#=/8?PG!sB3M94fJRK'3RL#:RM#5?6M?P!uB$LP5PH!sX3M94fKRL'3#:96E!uR<%5G?6G?RMPFP4PAP5A6E3H!sT7RN;P3%0M%0N'1P0%5H?6H?#0!s_$@P5f<RN!t8;#0f>RMf=ROg00ITRP#iRQ'JRRPN!u0'%KCRSfNPFP1PC%d>RT/23RUfORV/2!s{87<OM94PMP!sl-PS!w+$'?!sn%PU12C!sc89<BORS=7R318S!x+,P3%5O?6O!uN'IP5f?RS!uN=%5SRR1;S?RW;P2%0R%0W'1P0f@RW#5#01;W?#0fCRRfBRX/JQRYfARZPWPSPMPO%KNR[fSR\!t~$NPUfT!ud<XM94PRPYP!sd+P[!ud/NPU12N!ud:HXR[=7Y318[!ud1X#01;R?#0P01M23#01D92[R[1D231M92#0RY[1D=9\Y1_23P2n20010!s#$12!s-%0X61X71RYP[^61^71R[P3P8fEROP9O3%BOP01;!t'$992[RM19231;!t'$S[19=9\S1^!t'BSPM!t'&MP3fGRWP?P=O319W?PF!ws$3!z|%KRE!wr9!vD$2PUf\R]!w+'2!sK1!sI+DR^/23R_!sK7'@]3PXAE45512T2,I1W3X>1P3O1%0E%52RE1;2LRT!|?$E%0T!|?%9#0fLR0,;9#0f^/2=fFRT/2='@P3%5A#01;@V#0PYP!v]$PC!v[%C!x[$3PDP\!ug%D\fefM#H'8%B3fUR\,93'1fg/2212V2'@[^>1P0PGg01<=RV#]RM%\VRSP11L19R[P2%[1CT%z1RY%y1REP11S1PR`g01<iRa%xP,S1RbCC,GERc%w;RdPEP11v18g01=PReP`!sC%fPdPE!#8J'fPcFtRcCFCF1rE<R<P3P91I451q39#0dAp182CoR8b;b<b=X21X511932%B2R5%B9199='1[[^21^51P3P\PHP2P=O4b:DnbBb4bAb4WBWAP2P3O!yF1!s/&b3!wU+!x+$1!x+,1100PDO1!xU$XPUfZ!xv?XPU12X!sF8'@P!sk%RPU12R!sJ8R\P01JLQR4PKfIR;PJPWPT%KOR:A<]L2M94P0P4PKP!sA&P:!~,&R:!t&$OPU12O!~/:^LR]=74318]!~/,XE1P\P1P7A<^L2R\!sG%\?'1,1:X07f[R:?<K3R\PL1JKQRQ!tJ+O%K^P\M94RT/?TA<RK3RW=7Q\RQ%HWRW/@?R\'11I6TPQP\PKPRP:PKP3PX!t{$^PUP!|<8R_,I11@3_R_eR^P_g01>7RX#NR\#N#N,O1%hP,g11O1\5f11O1X5W15W1g01>V'e=jVMPSP1P[P21L1=CTPYPEP1P`Pa%k!zg$P!zJ$!zH$!zN%1Pbg01?BP!s@+!zR$CFP<P!z:0XC119391@=A%B=19=A'1[\5!z>&^C1P3P?%HOP0PAPBPRO6b:bDP^P_PMPS1L12PY!tY$!{w'!t/01D33^21P3P0O1b:bDGlP1%HR1@3?XE1PZPW!yY$KP3CmEXCUCUCcbR!yo,:!z[93EXbFb@b4b?b4W@W?!{s>1W3W1!sF?!#<',!#>{%M94RD/30!#A#$DRD!#A#%D%=DRD;7318D!z2,eW1W9W8XN7XJFXO1XI1XM1XH1XK1XP1XL1!#@s2P3O9!}P+19110710;10610310810410:105109!sU&313IC!t]%I!#B^%1RI3!tP1!u[=W4XQ7XG6o"). Qed.

  (* [comment removed for export] *)
  Lemma loopZ_rel : forall (step : ffs -> bool * ffs) (ok : ffs -> bool),
    (forall f ob, step (fset_ob f ob) = (fst (step f), fset_ob (snd (step f)) (f_ob (snd (step (fset_ob f ob)))))) ->
    (forall f ob', FR f ob' -> ok (fset_ob f ob') = true -> FR (snd (step f)) (f_ob (snd (step (fset_ob f ob'))))) ->
    forall k f ob', FR f ob' -> loop_okN k step ok (fset_ob f ob') = true ->
    exists ob1, loopZ (Z.of_nat k) step (fset_ob f ob') = fset_ob (loopZ (Z.of_nat k) step f) ob1 /\ FR (loopZ (Z.of_nat k) step f) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##R|p'0h03ob1h11Ch21fi001fh32Esh41xi011xh54__x1h63ob'h73HF1h87__arithh94__ffh:8__varmaph;5__with<1kh=1pi021ph>1yh?2HFh@4cstrhA2C0hB1HhC6HshapehD5HstephE2IHhF1ci031chG2f1hH1mhI1nhJ2obhK2okhL4!sR$M1zi042a'i051bp;2p;3p;1p;5p;4p;6p;<p;8p;7p;Bg01?iR0j2xTg009Vj20Tg00;[j33j1uTg00ZMj2=Tg01@IR1j14Tg0019j5UTg00<5j29Tg014kj4QTg015Fj4RTg00bgR2j2@!s`$ij1ITg00d_j1_Tg00e?j1^Tg00f=j1]Tg00g9j1\!s/$Wj1[Tg00j2j2OTg00hej4BTg00k9j2Z!s/$[j2YTg00lGj3X!s/$fj4WTg01AGj4FTg007Sj5NTg003Yj6ATg00n3R3j1?Tg00_\j3wTg00^cR4j2M!sN$=j6VTg00D6j1vTg00AYR5j2>!s:$Tj2LTg01B2j4t!s/$Ul<JTg01C:j1n!uK$_j2m!u#$Bj2k!sA$_j3jTg01DBj3h!s/$ej4GTg00ccR6j2ETg00iPj1fTg018\j8iTg008Tj5PTg01EEj4eTg0047j3l!s8$fj3KTg00:Zj1dTg006Vj4cTg016_j2bTg01FCl<H!sw$8j7r!s8$hlBsTg00LAR7g00<OR8f0R93lp=<AK789#dp=5f1R:9K78/09p=:P7P8P:P9CGp=;g019@R;9379p=2!sY$p=CP8f3R<f2R=P:P9DUp=7P8P!s3$Ccp=1f4R>10<=5381=:9'Mp=8g002BR?/b9p=6A38=:/M9p=TA38:9p=Sg01GNR@g00=QRAPAPAP1P1P<P=P:g01>7RBg019`RCP9M<Hp=a!sJ$2P>P2!sL$CP:PCP!sD$Jp=`!s\$:>R2g01:]RDPDg01;=REP9g01;]Frp=DP@P@!sm$3!t;%g01Gm!u?%!t2$q!sE&!tZ$f5R1P>!t`%!sF&p!sD&!s$%5P9P:P=P5P<P>P1f6R5f7R3f8RFf9RGMBsp=o!sP$6P1P6P>!t~$!sv+Jp=g1x78R6\8P7\8P<10:9RHO1RIP<P:O1RJ#<%5I,:J';536^J?^2!w$$RJP>10=:RIO1#2P5P<O1#CP510<=RKO1#5'=[[^6?^28P<PFP3PIC7#2%41RLf:RM10><RN31A1LM>RLP9PLP9D8X0?#6[\J!s`%RLX<@P8PBP3P5PIDU#2P8PKP:%4BRB?1M1ROP9PO!s`+X28P!u=$1>?THJ!s:+?PNP>P9P>!sP&P=1SKK1=<=198KP:CQCRA1BF<!t;$FP<1@BC1@CCROP9X4ARP1@:9#IX>AX4APBPPPP%49,9AX4@RQ19ACRRCaPRD`g01<=RS#_RT%^SRS%]A%\ARU%[ARVPA1OACRWg01=PRXPWCB'D1ZVERYP9P=197;1Y9=#2dAXAC:CWRZb9b:b;POP9b8CFRODNEAA1BFK!ty&KP!s9$W1X?JX6?X28%?>PGPF!w7%PGPK!x>$0!|u$7PMPKO1P7P7P:P3f<RKf;ROP9C7P;n0110300020000n2001101000120103104RB;w9%2I%2B'MP4PMPN!xn$!t''OPN!t'+Ff=RNPK!t%K#2%?F#4R41051RB71NA14N5R4P9P4!xO+P9PKPB!tB/f>RB1035!tF+Of@R4f?RI!tHMP6PI10F3O1R[!uB+9!sv&NfBR\fAR]!svMX=6P9PIPFO1R^#<R_%5[,:^R^';PNPFP3O2EV!t,$_PMPIPBP^!t%5!{R$!t[%8P410GFR^O1R_!s8$:%?N#4R[g00ITR`#vRa'>?1\9P9!sl1Rb!tq7P:A1[\OR[P9P[!|L2!tA+PG!v-$!sg9!sL'\10OM!wB$!tc$I#4/>afDRb;1!tZ5c!sq7!}_06%<[%5_,:[';!t2+:Pc!tRAPO!tx$!sL8RcP9Pc!uZ,=6%4ORc%?ORH#4Rd/>aRe53ARf1LcaRg/>aRh93AcPAPA%uARiPPPiA3A!~^-cPc19AcRiPePhP!s#%APAg01HQ1>:9Ct,9AXHAXIAPdPg!sF$QPHPg1L9aRHX4APOPcPiCqEpRiPaPa19AaM:oM<J%nORQ1@CcRcPTPS1mA:RhPUPA1kA`R`g01?B1OAaRe9jA`Rj=hAeCB,DVPYP!#33%X5A1>Ha93A9^5AP9%4NRNO1b8b@CFPfPA%4KP7P8fCRf!~|$H#<Pf10KOO1#5,:HRO91:fPO!x,1!w6+H!x\%fERO=1<!xU4!wL8eP9Pe!wL,MAPBPMPGPFP<O4P]PMO1#CP]10MG!#94$P[P61969A36H9!tI&OPBO1=36!}Q$%<:P]fFRHPOPH10IB!u3%:!|X7%C=fGR[104I!t+&7P8%<>%4bfIRIPI10\]O1#5RM,:>Re31Pe!us:>!{Q&4HfKR0!{L6!uuF]7]1]3P:fHReP]O11;:9536P7P71;=:R]#<PbPIPe1:]M!uF71;<=#CfJR]10f\!uI'fLRfPOO11;9>!su&P:PefMR\PfP\10H!xO$R\,01R!s~8!uR$<%4]R]fO!v6%e[!vv$03!v48!sV$A1]I3P3!~K23P9P3!ui,1]3P>P0PbO1R3!s^$;P<CG536P[PfP0Pf10Ob!tn$O,0>C7#2P[P1P\P=P9O4W1W!s\$g01I5P<CG9363A37;;P?fN10[H!tu%5P5P9P5!tF&P\1SMM1=1\198MP=CQCRW1W!ty%5!u<+=P:O!ur$1;1>RM#<%4[R[1:MORM71fPM!ul61A1[f>P>!ul2!#6P0eW7W1W3XG8XF7P:P9O2!y5&2!y5$1105100P9P>P=O3b3b=b7%?K#4/>aP9EVbBP_PBPGPFO2EAA1d4GP8PdP4PG1ECd1ECgPP1E!#4J,RPdPgPiEgPQPcPTPSPhPUPVP2PDPDPEPAPWPXP`CB,DV%fDPAPWg01<iPj!s9$Gi!#3N0@C91L:a,EC[^5AP9PNP:O2!#3Q$RNDP!tc%^!tc&^P!s9$b1W1WA!uf-0!s#$12!s/&b1!#@=,XELX<@P9CeX<@WDWCWKWLo"). Qed.

  Lemma cp1_shape : forall f ob, cp1 x (fset_ob f ob) = fset_ob (cp1 x f) (f_ob (cp1 x (fset_ob f ob))).
Proof.
ltac2:(KReplay.run1 (kr_t_InflateGarbFast ()) ["FastRel"] "p'0h02obh11fi001fh25fbitsh35fdisth45ffromh55fholdh63finh74flenh83fobh93foph:4fouti016f_bitsi026f_disti036f_fromi046f_holdi054f_ini065f_leni074f_obi084f_opi095f_outp;2p;1p;3p;9g009Vj20Tg00]cj21Tg00:Zj12Tg00;[j33Tg00?5l95Tg00<5j24Tg00<OR0P0g002BR1p,1xR2f1R3f0R4'0'1R51123%25'0530]0P4g00=QR5g00=of9f8R6f7R7f6R8f5R9f4R:f3R;f2R<P3M95R=,1210=4,12#2'0,40X01X81W4X95X35X75X25X55X:5W6P6P7P8P9P:P;P<P3P4O9n01100000190105109104101106102108103107W1o"). Qed.

  Lemma cp1_rel' : forall f ob', FR f ob' -> cp1_ok ON (fset_ob f ob') = true -> FR (cp1 x f) (f_ob (cp1 x (fset_ob f ob'))).
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##,Ip'0h03ob1h11fh21Ch31Eh41Hh52HFh63HF1h71ah81eh93ob'i001xp;2p;3p;4p;1p;6g00ZMj22Tg009Vj21Tg00\\j29Tg00;[j33Tg01IUj4:Tg00]cj20Tg00^cR0j25Tg016_R1j28Tg00:Zj14Tg01J]j27Tg003Yj66Tg00<OR2g002BR3f1R4f0R5'2g00LAp,2ONf2R6/14'9g019@33f3R7P6P4P5C:p,1xR6f4R8/17'01068R9/155321295'5X03,83P1P3f5R1/18,06R91061R:!sN':!sN%%49,2:P5f7R:f6'1,06106:!sv1P0f8R0/1:!sD%0R:/14!sl%4f9R!s=$1:0,06#4'2P5f:!sT//17532f;R7,06/28P2f<R!ta$0/11R:f=!tm$%45'2X12P3P11295X73P5%4:1701E61187,06P4E6W6W3P4P5O2n20010!s#$12!s-%0W4X0!sE8!s0%b8W2W5W9W1o"). Qed.

  Lemma cp1_ok_ob : forall f ob, cp1_ok ON (fset_ob f ob) = cp1_ok ON f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'lp'0h02obh11fi001fh26f_bitsi01!s0&h36f_disti02!s0&h46f_fromi03!s0&h56f_holdi04!s0&h64f_ini05!s-$h75f_leni06!s/%h84f_obi07!s-$h94f_opi0!s=$ph:5f_outi09!s/%p;2p;3p;9g009Vj24Tg00\\j20Tg00;[j32Tg00?5l91Tg00<5j23!s/$OR0P0g002BR0g00LAR1p,2ONR2f1R3f0R4'4'0102332]0P4g00=QR5g00=of9f8R6f7R7f6R8f5R9f4R:f3R;f2R<P3M91,02,31X00X80W4X95X35X75X25X55X:5W6P6P7P8P9P:P;P<P3P4O9n01100000190105109104101106102108103107W1o"). Qed.

  Lemma copy_op_rel : forall f ob', FR f ob' -> copy_opG x ON (fset_ob f ob') = true ->
    exists ob1, copy_op x (fset_ob f ob') = fset_ob (copy_op x f) ob1 /\ FR (copy_op x f) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##B+h01fh13ob1h21zh34__x1h41ah51Ch67__arithh74__ffh88__varmaph95__with:2f0h;2C0h<2HFh=3HF0h>3HF1h?3Hgth@3HlehA1ohB2obhC3ob'hD3ob0p&0p;2p;3p;1p;5p;6p;4p;9p;7p;8g00ZMj23Tg009Vj20Tg01Khj3lTg00XIj11Tg00]cj25Tg00D6j1sTg00Nlj24Tg00^cj2:Tg01M1j1K!s/$Qj1vj2ETg00\\j1uj2rTg0019j5TTg01N^j2ITg003=j6QTg01Ofj2pTg00bgj2ATg00ccj2DTg01PKR0j2hTg00<5j2GTg014kj4eTg015Fj4dTg00d_j1cTg00e?j1b!s/$_j2aTg00g9j1`!s/$Wj1_Tg00hBj2^Tg00j2j2]!s8$ej4FTg00iPj1\Tg00k9j2[!s/$[k200Tg00lGj3~!s/$fj4}Tg007Sj5ZTg01@Ij1|Tg00:Zj12Tg01?ij2yTg00;[j36Tg01J]j2U!ul$Yj6<!uQ$ej3OTg01R0j2PTg01S:j4qTg00S<j1JTg00[Pj3X!ua$`j2RTg01TCj2oTg01ULj2nTg01VTl9mTg01W^j2kTg01X<j2STg00AYj2jTg00B6j1iTg01Y@j2H!s/$]j1VTg01Dej4YTg006Vj4wTg016_j2xTg0188j7g!s/$\j8fTg0047j3zTg01Efj3{Tg00LAR1f0R2g019@R336p=Cf1R4/j2#ip=8%1!sA$`R5'Hp=>P1g00<OR6%V4P2CYp=;P6f2R7P4P2Cwp=?A6642p==g002BR8/x2p=@P4g01:>R9g01:]R:P:g01;=R;P2g01;]Fgp=Lf3R<P9P:P:P;P!sw$Gfp=NP6f4R9P<!s9%E<p=B1H25#Vp=WP1P6P!tW&9Az162p=MA{!s-$71H25p=t1342R=p,1xR>p,2ONR?1074R@3l#Cg00=QRA%1<RB15>2RC%1Cg00ITRC#sRD'8'4RE#>/;EX06REf5RF/09RG5?4%1FRH??EFRI/02'=13I2':X18#@X2APA10<7RI#1RJP6%K2%v>RK%u?RL109<RMDT#CX2AP2PB1I<7RNEQP6%KBPKPLPIDT#C%19RB/p51AB51D5B'hP01AH51D5Hf7RH#1R0f6RB,0HRO7?ERPA?0EHRQ!t]&Q!t]'P2%1BRR/A5POf9RS#1??ESRT/02,=413T!u-+06PHf8RT,0SRU1042RV'=/:=!sD+810TH10T!t/$!s^&PB1=OO13HB1G6OPFCeCdPQP6P0PEPHg01<=RQ#cRW%bQRQ1aA4RX%`ARY%_ARZPA1^ACRCg01=PR[1]A5R\CF,LZR]%\:R:P]CN1[Z;R;P2P71G1320027#CdA~A54C}R3b7b8b9X3A1A251A45[^3AP2%1TP4O2RTb6R]DZDBPP!td&OP!s6$W@P2O11D5RPA%K0RR#|A?4EUA?4ESRS!vf&S!xE/KPL15>4RL15>VRK#2RS'0RE1y16R1%12RU/8D,42R]#>/;]RO15>7RP%1P/8D'4R^#1#WR_/9^R`#M%7`%7O#2'0'936X06PA%1L!s[$@#2R`,0P182DRP'4Ra#>/;a%2a,0^,9_561X2A18ODRO,4LRa/0SRb%tU/;2%22RU!sM,06P8PS10^`R`#>/;`10^2!sB&48%1a!t`%b,G1%2b1UaSE<14EOAOLSODB%1ERO1ILSE<18OD,4E!{y&RE19_aR_#M%7_%7E!u>%561ePK1P42DB1E>VRV1E>4RK#M%7K%7V!sL,XB8X:61r?@#C15><R@15>IR1#2RV'0RK15>9RE%1E/8DR_'4Ra%2]'3!vE&@R]15>M#2RO,0E/4P#2,3a!v2$]DR],4@RP/0VRS13aU!uz%V13a2X48!#3T&Cq13@VP8%2E15>FRU%1U!wm$#J15>G#2RG7X21RA2=6A?':X48PA%JE%2URU=X2G1RAU!sA&2AP2%Ja1oE_E<%2a1nE_E<13aOeb>%2S1UPVE<14K]AO@V]DB%1K1I@VE<P11P<7DB%>P/;P#7%11!yZ$1R1#>/;1#7#2'3e1E><#71E>I!s7&W;X==XD8X:6PRPHPBPFP<M9mP0PWPQPXPYPZPAP\g01<iPC!|b$P:PAP\P[!s5&CNP;P!|M-D521A54!|M$Tb6,k0EQW?P2O1n20010!s#$211000!s'$bAb5PJPNE<1S>M1S>9R>!|D&>!|D'eW5W<XC8X06o"). Qed.

  (* [comment removed for export] *)
  Lemma cp3_shape : forall f ob, cp1 x (cp1 x (cp1 x (fset_ob f ob))) = fset_ob (cp1 x (cp1 x (cp1 x f))) (f_ob (cp1 x (cp1 x (cp1 x (fset_ob f ob))))).
Proof.
ltac2:(KReplay.run1 (kr_t_InflateGarbFast ()) ["FastRel"] "h01fh11ah22obp;2p;1p;3p;6g00]cj20Tg009Vj21Tg00:Zj12Tg00;[j33Tg00<5j27Tg01J]j26Tg003Yj64Tg01R0j25Tg00<OR0g002BR1P0p,1xR2f1R3'0R4f0R5,13,02R6#2R7'1R81025R9,02R:f2R;,02R<,02R=,02R>%2:'1530X00P01024R:1028R8#2R?'1R@%29,1>9309X00P0102:R9102@R@#2RA'1RB%25,1>9305X00P1PA11;3,02#2,1<,02#2,1=,02#2,1>11>5530X11170B%2B169AE4P@15:?E4P81547E4P61535E4W2W0o"). Qed.
  Lemma cp3_rel' : forall f ob', FR f ob' -> ok3 x ON (fset_ob f ob') = true ->
    FR (cp1 x (cp1 x (cp1 x f))) (f_ob (cp1 x (cp1 x (cp1 x (fset_ob f ob'))))).
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##2zh01fh11Ch22C3h32C2h42C1h52HFh63HF1h73HF2h83HF3h91ah:3ob'p;2p;3p;4p;1p;6g00ZMj2>Tg009Vj21Tg01Z;j3DTg00\\j25Tg00]cj20Tg00_>j2<!s/$\j3BTg00^cR0j2ATg01S:j4@Tg00:Zj18Tg01R0j2:Tg003=j6?Tg01J]j2E!s8$Yj6;Tg00;[j3CTg00LAR1f0R2g019@R33Cp=6f2R4f1R5/02'5p==1552=C13p=21052,04p=711!s0&3%82,>5p=41052#8p=9g00<OR3g002BR11>52p,1xR6p,2ONR711453D#6f3R8/14R9,571069!s/$'<R:A=769R9;B2%6:%69'AP0f4R9/18R8!sS%!s/%'<#61068,27f5R8,069766A36899766'4P2f6!s^,A=768'<#6f7R8/1!sJ$,27f8!sI%:,57R;A=76:R:;B5%6;%6:!tK$9R0/19R9,2!tx$,27f:R9!t>,90!t>+;!sQ$,27f<R9=360,27f=R:P9P0P5C@106:A36:9'4P3f>!sl$A369:R0#8'1R;f?R<,06R=97661062R>,06'4X03P3P01272X03R?P5P;1:9:R:E?127;P3A36<9R;127>X03P8%8;,1=R=1:<9E?106=,27f@R=,06R911=<,96R<P4!tf&9A369<!tf$A!tR%9,0611<=,96R=9369R4!ts&B!w5$R@,06RA,06RB/4!tD$3P4P!tj'=R=!tj&A118<,96,1@,96R@P5P2C@A36A@,4BP3fCRB!sv1<11B8!sX-936ARB#8R!tN%D!wC&R6/42X03P1P81>62X91P2%8;1E<8E;PB1:A@E;b8b2P4P=E;b7b2b3P0P:E;b6W3W4P5P2O2n20010!s#$12!s/&b1W2W1!sF@1W5W:W0o"). Qed.

  Lemma copy_while3_rel : forall f ob', FR f ob' -> copy_while3G x ON (fset_ob f ob') = true ->
    exists ob1, copy_while3 x (fset_ob f ob') = fset_ob (copy_while3 x f) ob1 /\ FR (copy_while3 x f) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##JQp'0h01fh11zh23ob1h32C0h41ah54__x1h61Ch72OBh81Xh97__arithh:4__ffh;8__varmaph<5__with=1bi001bh>2f0h?2HFh@3HF0hA3HF1hB3HgthC3HlehD1ohE2obhF3ob'hG3ob0p&0p;2p;3p;1p;5p;6p;4p;9p;7p;8g00ZMj21Tg009Vj20Tg01[?j3sTg00VDj12Tg01?ij2{Tg00Hoj1yTg00D6j1WTg00Kdj2?!s/$?j1iTg00^cj2;Tg01M1j1VTg01\Lj1zj2JTg01Z;j3BTg0019j5\Tg01]]j2XTg003=j6TTg01Ofj2rTg00bgj2CTg00ccj2NTg01PKR0j2nTg00<5j2MTg014kj4lTg015Fj4kTg00d_j1jTg00e?j1h!s/$_j2gTg00g9j1f!s/$Wj1eTg00hBj2dTg00j2j2c!s8$ej4PTg00iPj1bTg00k9k204!s0$[k203Tg00lGk302!s0$fk40!vb$7Sj5`Tg01@Ik100Tg00;[j3!sV$:Zj1!si$AYj2ATg00Mgj2KTg01J]j2U!uy$Yj6@Tg01^fj3wTg01`2j2ZTg01a<j4vTg00S<j1STg00[Pj3Y!un$`j2^Tg01bEj2qTg01cOj2tTg01VTl9uTg01W^j2pTg01dXj2[Tg00]cj2QTg00B6j1RTg01Dej4LTg006Vj4oTg016_j2|Tg0188j7}!s/$\j8~Tg0047j3mTg01Efj3_Tg00LAR1f0R2g019@R333p=<f3R4f2R5f1R6/Q2'Q'Qp=5P1g00<OR7P3%26/A2#R,K5CLp=9P1P7g01I5P2CLp=6P7P5P6P2Cop=>A3762p==g002BR8/|2p=FP6g01:>R9g01:]R:P:g01;=R;P2g01;]F}p=OP4P9P:P:P;!su%G~p=aP7f4R9P4!s9%E@p=EAm172p=IA_!s-$7!s-$#4p=:P1P7!tW$Lp=H!u+%p=]%R2,K6p=G!sE$3!sE%81A62#Rp=xg00=QR<P!t30D1162R=p,1xR>p,2ONR?1056R@3s#<%24RAP11{17RBg00ITRC#y#WRD%22RE'?RFP>!s$$2C5RG%iC#WRH79G%62n010!s#$20000X07RGf5RI/09RJ5>6%2IRK?>GIRL/02'=11L2';X28#FX1<P<1045RL#2RMP7%V2%z>RNP1P1PFAB>?2P3!t-5F1094ROD\#<X1<P2PA1X45RPETP7%VAPNPFPLD\#<%29RQg019`RR'r1CQR1NRQ'nP01CKR1NRKf7RK#2R0f6RS,0KRT7>GRUA>0GKRV!t~&V!t~'P2%2SRW/CRPTf9RX#2?>GXRY/02,=611Y!uO+07PKf8RY,0XRZ1062R['=/;=!sD+810YKR\10Y!t1$!s`&PS1=TT11KS1M7TPIClCkPVP7P0PGPKg01<=RV#jR]%hVRV1g<6R^%f<R_%e<R`P<1d<CRCg01=PRa1c<RRbCP,O`Rc%b:R:PcCa204`;R;P2P51M1320325#<dB02<R6H01Rcb:b;b<X5<1C2R1C6R[^5<P2%2YP6O2Rdb9ReD`DEPU!tg&TP!s6$WCP2O11NRWP<%V0RW$00A>6GZA>6GXRX!vl&X!xl/NPF%26RFP1PB1?D2RN!y}&@C5RX?9XHRG%6@RZ!xs1ReP1PB%25RU,?D!sY&5C5Rf?9fHRg%65Rh!sY2i#I%7i%:e'0'H53BX1<1?DF!z%$1PBP2!sm&LC5Re?9eH%6LRi!sk2j!sQ04C5Rk1]kH'GRk#8%64!sU2l#I%7l%:j!tB&P2%4X,0f1AEH,G2RE#8%4ERE,0k#853BX07PfP7%4eP8PF1A2H,G@Re#81AUH,G5RU%4eRe'0!sT%1<1xFHRf,K6Rk/02Rj%82%42Rl,0U!sw+8P210U6#810U2!s<%48%8j,MB%4jRm1Uk2RnE@1K[fRoAw62fRpDE%2[Rq1X62RrDDb7b8PX1Z56DE%Ig%7g%:G'0'H93BGeP8P61042#693BiX481MBZ%4@1U56E@%Ih%7h%:Z!sV&Zen01!vE%20100b=PqPrDD1J>[R[1J>6RZ#I%7Z%:[!vV&eXE8X>7P1P1%2@,?DAB>?@!~y3#<PA!y_&QRQ!wj&9C5R@?9@H%69!sU27!x;$!z0'O!sO,O!sO2:'1X1<P<PM!yB$NAB>?O!tL5!#4:%PPETP1P11?DAAB>?L!tv6Q!z5&1P210SIRQ9B>?!sN61PBP6!to&KC5RD?9DH%6K!u@8!sO'TC5RB?9BH%6T!u@5]3P2AB>?J#<PSPIP9P2Cv!s`&SC5RJ!s2&QC5RT#4'1%4B,0!|s'YC5RY1]YH'G/1EX07PDP7!sB&\C5#4!zw$1UeX1<Pj11Ul!zA'1U2X48P8%46%SU?Y261^<2=3<?';X48%S6%45RU=!s?%U!s?&1<P5%Sk1q6fDD%4k1t6fE@11k2ePmPnE@PoPpDE!yX%!zd$B1ZKSDEbAA9JJH#7A9TTH#:'1eW3A3133P8PI11K!t\$9%4Q1USIE@%6S#7%6Q!sP&!za1P6O1b=b3PMPP!zg$4#71J>L!sS&X@=XG!z_$WPK!vs$4M9uP0P]PVP^P_P`P<Pbg01<iPCCP,O`P:P<PbPa!s5&CaP;P!#6w,NR21CR6[^5<Pdb9,p0ETWBP2O1n20!x@+!tp$!s'$bDb6!tj&[>O1[>9R>!#6m%>!#6m&eW6W?XF8X07o"). Qed.

  Lemma copy_do3_rel : forall f ob', FR f ob' -> copy_do3G x ON (fset_ob f ob') = true ->
    exists ob1, copy_do3 x (fset_ob f ob') = fset_ob (copy_do3 x f) ob1 /\ FR (copy_do3 x f) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##D?h01fh13ob1h21zh34__x1h41ah51Ch62OBh71Xh87__arithh94__ffh:8__varmaph;5__with<2f0h=2C0h>2HFh?3HF0h@3HF1hA3HgthB3HlehC1ohD2obhE3ob'hF3ob0p&0p;2p;3p;1p;5p;6p;4p;9p;7p;8g00ZMj23Tg009Vj20Tg01e`j3oTg00VDj12Tg00D6j1H!s/$Tj2:Tg00Hoj1nTg00K?j1gTg00^cj27Tg01M1j1PTg01fjj1yj2FTg01Z;j2xj3qTg0019j5YTg01]]j2MTg003=j6VTg01Ofj2mTg00bgj2@Tg00ccj2CTg01PKR0j2jTg00<5j2RTg014kj4hTg015Fj4fTg00d_j1eTg00e?j1d!s/$_j2cTg00g9j1b!s/$Wj1aTg00hBj2`Tg00j2j2TTg01C_j3_!sA$ej4GTg00iPj1^Tg00k9k205!s0$[k204Tg00lGk30!v[$lfk40!vJ$7Sj5\Tg01@Ij1{Tg00:Zj11Tg01?ij2zTg00AYj2DTg00;[j3!sp$Mgj2ETg01J]j2s!v2$Yj68Tg01^fj3rTg01`2j2WTg01a<j4pTg00S<j1NTg00[Pj3X!v#$`j2UTg01bEj2lTg01cOj2tTg01VTl9uTg01W^j2kTg01h8j2ZTg00]cj2ITg00B6j1K!xE$dj2STg01Dej4QTg006Vj4iTg016_j2|Tg0188j7}!s/$\j8~Tg0047k30!yZ$Efk301Tg00LAR1f0R2g019@R334p=Bf3R4f2R5f1R6/I2'I'Ip=5%26/D2#K,E5p==P1g00<OR7%26,S5P2CQp=<P7P5P6P2Cip=>A4762p=;g002BR8/|2p=?P6g01:>R9g01:]R:P:g01;=R;P2g01;]F}p=LP4P9P:P:P;!su%G~p=]P7f4R9P4!s9%E8p=A%K2,E6p=[B00172p=OB01!s/$6P1P7!tX$Qp=9%22,S6p=w1D62#Kp=vP1P71S5!sG&J1362R<p,1xR=p,2ONR>1056R?3o#Bg00=QR@%24RAg00ITRB#HRC,:6RD%nB#HREP=!s$$2C5RF%gB#HRG7=FRF;<FX07RFf5RH/09RI3>%2H/:CRJ?>FHRK/02';13K2'7X18#?X2@P@1045RK#2RLP71:2CRM#P%y=RN1x=>RO1094RPDY#BX2@P2PA1M45RQEVP71:AC#PPNPOPKDY#B%29/:CRAg019`RR'm1@AR1CRA'jP01@JR1CRJf7RJ#2/:CR0f6RA,0JRS7>FRTA>0FJRU!tr&U!tr'P2%2A/:CRV/@RPSf9RW!se$?>FWRX/02,;613X!uI+07PJf8RX,0WRY1062RZ';/7<!sD+810XJ10X!t5$!s^&PA1;SS13JA1R7SPHChCfPUP7P0PFPJg01<=RU#eR[%dURU1c@6R\%b@R]%a@R^P@1`@B1T@C5_@RCg01=PRB1T@RR_CG,L^R`%^:R:P`C]205^;R;P2P51R1320425#BdB03@R6H02R3b9b:b;X3@1@MR1@DR[^3@P2%2XP6O2RXb8R`D\DAPT!tn&SP!s6$WBP2O11CRVP@%P0RV#{A>6FYA>6FWRW!vv&W!xj/NPO!yb&6C5R!s2'ZC5RN#1'0RW1z17R1%22RF/DG,[2RY=<EYR`!sQ&5C5RS?=SGRS=<ESRS#O%6S%6`#1'0'934X07POP7!sU&?C5#1P8P@%26R`1D2G,[?!sa%A=55GRT,wERa%1SRS,0T'9541X2@1v`GRb,E6Rc/02RdAJEF2%12RF,0T,9a541X07P@%2cRe10T6Rf9JE2%1f!sF,2@P8P219af10T2!s;&48AJEed,R1%1dRe1sc2RaE8%2d1Mc2E81EZbRfAr62bRgDA%2ZRh1M62RiE8b6b7A=WWGRW=<EWRWA=OOGRO=<EORO#O%6O%6W!u~%541ePN1W62DA1F=ZRZ1F=6RN#O%6N%6Z!sL,XD8X<7Aq=>?#B!#4+&Cp!v^&4C5R?!s2&KC5R1#1'3!s6&9C5RZ!s2&P!x0'!s6&HC5RW?=WG%1Y'3X07PZ!wZ+I!wZ'P`13TSX2@Pd13TF!|9$P213T2X48P8%16%NT?X261U@2=4@>'7X48P@%N6%15RT=!sA%T!sA&2@P5%Nc1l6bE8%1c1t6bE813c2ePePaE8PfPgDAPhP!vk&PN1W94DAb@A=??GR?=<E?#6A=11GR1=<E1#6#1'3e1F=4#61F=K!s7&W=X?<XF8X<7PVPJPAPHP4M9uP0P[PUP\P]P^P@P_g01<iPC!}I$P:P@P_PB!s5&C]P;P!}1-CRM1@RD!}1$Xb8,k0EVWAP2O1n20010!s#$211000!s'$bCb5PLPQE81Z=P1Z=9R=!}$&=!}$'eW5W>XE8X07o"). Qed.

  Lemma copy_tail_rel : forall f ob', FR f ob' -> copy_tailG x ON (fset_ob f ob') = true ->
    exists ob1, copy_tail x (fset_ob f ob') = fset_ob (copy_tail x f) ob1 /\ FR (copy_tail x f) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##?hp'0h03ob1h11Ch22C2h31fh41zh51bi001bh62C1h72HFh83HF1h93HF2h:3ob'p;2p;3p;1p;6p;4g00ZMj28Tg009Vj21Tg01i=j3NTg00VDj19Tg01Y@j2;!s/$]j1:Tg00D6j1MTg00]cj20Tg00\\j22Tg00_>j2@Tg01]]j2KTg003=j6E!sA$\j3OTg00^cR0j2JTg01S:j4HTg00:Zj1>Tg01R0j2GTg00Kdj2=Tg00<5j2ATg014kj4CTg015Fj4D!t&$Yj6?Tg00;[j3<Tg01jHj2FTg016_j2LTg00LAR1f0R2g019@R33<p=3f1R4%92'=p=4g00<OR5f4R6f3R7f2R8'13<1842'Jp=5g002BR9/L2p=61142,08p=I1042#>p=7A<542p=B1842p,1xR:p,2ONR;11843N#3g00=QR<%97R=P1P5g019`R>,;4#:!s6%0IT#MR?f5R@/16RA,0:RB'4RC10:BPBn010!s#$20000PA!s621P5%9@/;>!su%10:@RD,4?10:DPD!sS2@!s61RDP2PDP2D5X09#6X4<P<1178RD#9REP1P11;2>#:1167RF,2;!s9$0:FRG,4?12;GP3!sx1'@!s83#3X4<P2P=1K78R7E!s}&=>#:12;D!sx&D!u&%2;D!sxG%96!ug'!s$%2f6R>/1@RD,2;!w-$!s{%!tu;RG!s}7P1P5P8P1P5f8RHf7RI'1RJ,0:RK!vo%KPK!vo2J!wT5!sh%10:HRJ!s]%J!sM4H!t]2JP2PJ!wN+]1P212;A!uQ$C12;B!v35#3AO=G2%3=%3G'JP011I>R0,2;!u>$110:0!uu<!ua%f9RG/1HRH,0:R=!ty%=P=!uH510:G!sG<R=P2P=!u2+!u0$H!tR%f:RH=I!sb'2;=!tV5f;R=PHPGP4CH10:=11=H,7:'8P5f<!th$AI:H=RG#>'1RB!t\$4?410:4P4!tx5f>RC,0:RA,4?RJ10:A!|>3RKP2PK!{Y,35P5PG!vP$4?212;2!{#635P4PB1GH=R=!{#&4?B!w_7#3P<f=RB!yK$#9RL!u$$=?4f?RM,0:RN11MC,7:'1RO,0:PO!w564?N10:NPN!u12NP2PN!}d3BH,7:RH,1KRN#9RP!tl$=?211CB,7:,1A,2;!}K;L1KKHRH!uJ&=?L12;N!uJ6J!|x-@!{y%N11JM,7:RM'1RL!t28!{t%fBR?!v,$fAR<,1?!us%!s9$AP?!|N710:KR8!|z3!x$2]2!z%$O#3PNPMP6P2!yX$N17:L'8!zs$<!w%$R;11<J,7:R<,1O!~-&#>R?!yg$4fC,0:,0:RCP2PC!y/09%>A,18P8P2P8!s@&P?1BBB18;?1A5BP2CCCDPK1GO<E?b9W2A<133R3P9PJPOP2PO!s^'M1BLL18NM1A5LP6CCCDW2n01!uY%20100P4O1b5b2PPPHE?b2PGP=E?b8W2W6P4P2O2n20!v2'12!s/&b1W1P9P0PIP2PI!t='@1BDD18>@1A5D!t=%X13!t>81PEP7E?1F:F1F:6R:P2P:!v#+eW1W7X:9X35o"). Qed.

  (* [comment removed for export] *)
  Ltac fobn :=
    cbn -[copy_op copy_while3 copy_do3 copy_tail cp1 place wrap32 zmask Z.sub Z.add Z.ltb Z.eqb Z.leb Z.land Z.shiftr Z.mul] in *;
    repeat first [ rewrite !fdrop_ob in * | rewrite !fpull_ob in * | rewrite !fpull2_if_ob in * | rewrite !fset_dist_ob in *
                 | rewrite !fset_len_ob in * | rewrite !fset_op_ob in * | rewrite !fset_from_ob in *
                 | rewrite !f_in_ob in * | rewrite !f_out_ob in * | rewrite !f_hold_ob in * | rewrite !f_bits_ob in *
                 | rewrite !f_len_ob in * | rewrite !f_dist_ob in * | rewrite !f_op_ob in * | rewrite !f_from_ob in * ].

  Lemma FR_eq : forall f g ob', f_out g = f_out f -> f_ob g = f_ob f -> FR f ob' -> FR g ob'.
Proof.
ltac2:(KReplay.run1 (kr_t_InflateGarbFast ()) ["FastRel"] "h02E1h12E2h22HFh31ah41fh51gh63ob'h71zp;1p;3p;2p;6g00S<j10Tg00;[j32Tg00:Zj11Tg00ZMj23Tg00[Pj37Tg015`j26Tg00^cj25Tg003Yj64Tg00<OR0g002BR1g00=QR2f1R3#0f2R4#032%14f3R5#1521f4R6/34P2f5R7#0f0R8%17R7;761627p,2ONR9522'5X72P1P7f6#0?7861628=229'5X31P8%16P3E4%06P4E41365eW2W1W0W6X50W4o"). Qed.
  (* [comment removed for export] *)
  Ltac rel_on lem HF C ob1 E1 HF1 :=
    lazymatch type of C with
    | ?g (fset_ob ?f0 ?o) = true => destruct (lem f0 o (FR_eq _ _ _ eq_refl eq_refl HF) C) as (ob1 & E1 & HF1)
    end.

  (* [comment removed for export] *)
  Lemma place_rel : forall f ob', FR f ob' -> placeG x ON (fset_ob f ob') = true ->
    exists ob1, place x (fset_ob f ob') = fset_ob (place x f) ob1 /\ FR (place x f) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "#$tPp'0h03ob1h11fh21Ch32C2h41bi001bh51Hh61eh72E1h83HF1h92C1h:2E2h;2HFh<3HF2h=3ob'h>3ob2i011xp%0p&0p;2p;3p;1p;6p;4g00ZMj2<Tg009Vj20Tg01kNj3zTg01lUk101Tg00XIj17Tg00P0j26Tg01mYj1xTg01Y@j2uTg00VDj14Tg00Kdj2!s\$DTk20!sy$n]j1VTg00Mgj28Tg01X<j22Tg00Nlj2=Tg01ocj3WTg01Khj3?Tg01^fj3fTg01Pej3pTg00AYj2@Tg00_>j2oTg00S<j1TTg00:Zj1^Tg0210j6\Tg0226j4iTg00WFj1dTg014kj4XTg00;[j3Q!sn$\j3|Tg00^cR0j2bTg023Bj2qTg00B6j1ITg024Hj1lTg016_R1j2wTg003=j6{Tg00<5j2mTg015Fj4v!sA$Yj6}Tg00LAR2f0R3g019@R43Qp=9f1R5/@3#Vp=`1@53#Ip=5f2R61853'2p=B%T5%d3'@#l,66p=31665/=3p=~f4R7f3R8/=6!sa%'8'2p=A!s3$V!sT$;g00<OR910867Q71<53'bp=>g002BR:/w3p=:18539?86p=J1=65/83p=cf6R;f5R<167!t//3?p=CA?865/o3p=GP9P7P8P6P5P3E{p=L1@78#V,6<!s[-p=P1=8!s5-a10!tA'M1@65#V,68!uK$O%I3,85p=e!s>,83p=H1865/03p=j1053,26p=Fg00=Q/m3p=_1m:3p=]10<7,2;10865Q9!ue'R%T8%d6!vb%7=Q95/b3p=S1265=Q93p=h!t_$Q96p=g!tu%,86,28p=KAQ96!sV%N!s@$lp=nAQ953p=Z1m93p=[P:!uw%Cvp=Y!v00}p=E%4!xP$Ip=t1@86#V,67/=!w,%s!vM/!sO''8,2;p=D!wS&!tU$r!td+9?78p=y1=8!sW-p=U!wo&!sk/<p=k1<53p,1xR=p,2ONR>10653z#9&01=R?%78R@'`RA,68/06RBP2P9%x=RCg019`RD'uRE!s:$7<RF%4<RG'1RH15GFRI9B=5RJ?3JJP5n010!s#$20000P2P911CFRJ!s0$5FCRK/1GRL!s5$0<7RM200?CRN/`FRO;~KRP15GKRG5B=RQ#4RR,1CP=%VDRD,6QRQPCPRPCDARR?3RRPQ!t>-100PP!s622P9PH1`CFRP,6MRM/8IRQ,2=!se&M!t}1!sc1!sB01!sq$!uy$PHA;<?FRF=B=I!so&F!un5P!uj$P!ua%6<ORO/=KRR=B=GRS#4RT!uP$16SDRSPCPT!uL$T?3TTPS!u<2R!uL86<P!su$IRS?3SS!sL0!uCBRSP3PSP3D>X0:#:X1!~x$RS/6AS!t-$2!ua$2%77RT%47RU'1RVP=P>P315UTRWCJP4!uj4211CTS!vJ$215TCRX/1URYP=P>1078RZ1`NTR['6S0215UXRU7cXR\!sU$2=\R\#4R]!v5$P>P\PDPCP]PCFC!t93CG!tK7P!to$1`CTS03,6ZP!ts6R]!vC<001#9X19P3PBAW86AS04DL!v&-48RA,1@R\!tm$B15A@RB!u~<@!u{%@CR^/1A!sY$SPNP@P^PAP^EPR^!um&^R^#4RA!um'^!um$A!umN!t^$A;SC@P!t]6!ufA167[RB/08RS!{G,%7;R@%4;R\'1RAA;;?@R^/0<R_15\@R`'8Ra,2=Rb?3bbP_!~Q8@R_!~Q%@CRb/1\Rc!s5$=5bRd15\bR\5B=Re#4Rf!{n&eDRePCPf!{n$f?3ffPe!t%2d!{n6A10;<1`C@Rd'6Re=B=`!sd9!~;JA18^`Re,2=!sm&^!~96!uR$P!uI$A;;N@R@/=bRf=B=\Rg#4Rh!uJ&gDRgPCPh!uJ$h?3hhPg!u:2f!uJ86;dRd!uB-d!~:NfP3Pf!~:/Q02!{,,PH!}E%F7PI!|-6F!sJ$J!s+$L!yo$c3KGRf!zk&fRf#4Rg!zk'f!zk$g!zkNHA?=>Q!zcN0!}K'SAW78[S05!}K/!~R%A;7?TRT/08P!#4G9Q!xR$2PY!uI%SXU!{W$212=SRS#4RU!uI'S!uI$U!uIJ!#3UA10R7RR!yt,f7R]#7RU%4]RS'1RXA;]?URY/0;RW15SURV5B=R[?3[[PW!|g8URW!|g%UCR[/1SRQ!zD%]NURg/0;/=[Rf15S[RS'8Rh,2=Ri#4Rj,1CRk16iDRiPCPjPCCaRj,2=Rl?3llPi!zUFXAB=5V!zP&5!|lXX18YVRf!td$?3iiPY!|l6!uW$P!uN$1=g[Rg=B!wl&[!#;z0[!|f$!vL%!#;z2g!u78;]CURU/8VRg,2=!#<#%U!#<#^PM!zL-AA?=>a!{_8_!s+$c!}3%@<?cb\!#;@1b!#;@0b!zAIRb!tH%!s`$3P`!#8PR!|k%RAW<7PS06!|k+!~g410O7?cKGRG!u+&GRG#4RK!u+'G!u+$K!~jO!s^$R!#466!|eCe<Re!|e-8RI#7RR%4IRH'1RK12=5RG?3GGS07A;I?RRO/0]!|_8R!#Ed%5RCRJ/1HRF!|_%INRRP/0]/=JR\15HJR@'8Rc!yM$!zI&RY!zI/CaR[!{?,!zN3\!zN6KA;ICRRS/0]Ri15HRRH5B!#Er&i!|oXK18OHRi!#Fa+O!|o6!ug$!xP$91=PJRO=B=@RR#4Rl!|o&RDRRPCPl!|o$!#3$$!#E[2O!uG718SHRH!tL,S!|i`a!|i-XA?=>3RS!y`8W!s+$Q!yf$h!s2$kA?=>j!|MFj!t+%10U;/8VS089?=>!|QWeAf^<`S09!#:>/!~p$e!~p:!}q-10d<!}sU10g;Rg!{o-9R`#7Rd%4`RA'1RbA;`?dR_15AdRe'8R^/0IRk,2=!#?t$10_I!{{8dRh!{{%dCRQ/1A!#:c$A;`NdRl/0I/=QRm15AQRA5B=Rn#4Ro!yQ&nDRnPCPo!yQ$o?3ooPn!yA2m!yQ6bQ07A;`CdRd/0I!{bXb!#Gt$?3^^!#El6!y0$9P!u@$1=lQRl/8A!#Ot$_#4R^!u6&_DR_PCP^!u6$!ss5100Pl!u6718de!#Df$_?3__!#C9OdP3Pd!#C908!y[-K!{?$iP]CM!z~4i!#7H%2P2PF!sN$c!s2$YA?=>[!#70IKPS!{YWgAfU;VS0:!{Y0X!#DI%;!t|5!}c&j!~0,g!{WSO]RO!{W-:Rg#7RX%4gRj'1RWA;g?XRf15jXRU'8RV/0`!#7=$Y?3YY10f`!{W8XRY!{W%XCRc/1jRd!s5%jcRj9B=5!y9O000!#XW6PWA;gCXR_/8URU/0`R^,2=Rm?3mm10_`!u~M!{Z-W12=VRV?3VV!#C:/!tB'!uL$P!uC$PgPNPXPcCORc=B=jRj#4RX!uI&jDRjPCPX!uI$X?3XXPj!{L2c!{\6W12=URU?3UU!uy3!{W@_P3P_!{W/P\!yX-bA?=>k!{Q4k!sC$!#8-$RP=P>183AR_!#?u%_!wi$!#I>'_!#I>O!tD$!s^$ePI!|t6e!#KhFOApP]JS0;!{u+!}S418O@!z~$212=ORO#4R@!u$'O!u$$@!u$N!~v%H!~v7!|UCQI!#JW$!|U&;RH#7RK%4HR@'1ROA;H?KRF15@KRL'8Ri/0gRP,2=!#`v$10Fg!|U8KS0<!|G%KCRJ/1@S0=P2P9%4G!#F^%16GDRG!#F^$DA!#VB%G!ss2HPNPKPJCORG/0!t86POA;HCKRK/8LRL/0gS0>!#W8'10Kg!|ZXO12=i!#CE%!#`_5Q!uQ%Q!uH%1@@J,eGS0?!v4$!x7+16JDRJ!x7%DAR@?3@@PJ!|I2G!|Y6O12=LRL?3LLPK!|YNKP3PK!#`Y0lI/8AS0@!|a-W!#8]7!#Rr%2P2Pd!zS&3Rd#4RY!zS'd!zS$Y!zS7,o!#Bk9A?=>^!#U9VQAflIAS0A!|O+!~Q4PQ!tv&Q!#gE,!s=$D!#gA$!|KHe!|,A!vR&2P2P3P2P2f<Re!#J~$eRQ'1Rh!#30%?PR15QRRkCHPH!#;4811CRS0B!s1$5RCRl/1Q!sd&NPRPlCO15Ql;jHRl!uO&lRl#4RQ!uO'l!uO$Q!~tN!tl'CPRP!th:!uuB2P9P6!~v$>Rk!uo%k!uo$lA;k?RRA!ul$^'8RWf=RY'0Rd,2!#W]%10AYR[!#N$9K!#N$'L/1QRG!t8$k!v$$LCORJ1@QL'eRL/0YS0C,2!#lr$@,1CS0D16QDRQ!|h%CaR@,2=RF?3FF!#lt210JY!|o6lA;kCRRR/8^R^/0Y!#D%$!sh$10RY!#EIQ!v>$Pl12=W!tT&A!uk5P!ug$P!u^$!~=%!#S8'16LDRL!#S8$DARK?3KKPL!u,2J!u=7!#Fd,!#laNRP3PR!#3-']!{A&POA?=>P!y73#9!}'&!{j$A?=>d!sI6!u~$f@Rd%7dRh7;?RP%4dRR/5h!y4$Jf?RL5F=!uT%10!uV0!vA'612=J!#sE%P!sF1RPP3PP!u&1=P>PYP?%7YRP%4YRF/5PS0ECHPeCM#9PWPYPkPkPY%Tk#_%^k#]PeE\P3CiP=%7LRW9;L?Ri%4LS0F/5WS0G'8RbPk12=bRbP3PbP3FR!t@$P1P:PKPJP3PJ!tU&fARJP?%7JRK%4JS0H/5KS0ICHRb=F=dRUPUPU!sq%?3bbRb/031<b3DS!sx%3P=fBRbP?%7bRU%4bR_/5US0JCHRcPJ12=cRcP3PcP3FRP0fCRcP?%7cRj%4cS0K/5jS0LCHRX/0b12=XRX/055h=1<X5fERXP?%7XRf%4XS0M/5fS0NCHRVfDRm5F=RnPnPn!#Dc+Ro!tn$o!tn,AgnV8P=fFRV%7VRn7;?%4VS0OPnCK/<7fGRoP?%7oRp%4oS0P/5pS0QCHRq,2=Rr/0<RsA3555RtfIRu%7uRv!sk$uS0R/5vS0S5B=Rw?3wwRw/03Rx1<w3Rw3N!#:a&%TrRy%dr'nRz,6rR{/0<R|AN5xw!sI'fHRw%7wRx!t%$wS0T/5xS0U5B=R}?3}}R~/0;10~3S0V1<~3R~!t-$1Z||1<{<%[|PrPrP<%_y%^r#]P3E\CX7Y<16szAWr<zDE10};R}P}P}Q0VP~!vB&eAF=qVP5DEW8W7P5P3O2n20!zy%1012!{&&W5X0:!sE71!s2$b6W2AQ244Rq10ikPiP3Pi!y|&1Z[[1<AY%[[PeCX7YYW2n011!sh$!~j%5O1b4W!}X$!#@$$2Q0=P=P>Q0?/0gR[!#9F%[R[!#sf-[!#sfSOQ0>!#XcD#9Q!#;,$!#;}+PG!t]%C!tk%DA?=>@!tCJl!#m>E!#:H-15hCRQ/1RR@!#L`%NPhPQCORO1@RQ'eRQ/0LRA,2=!v-$i,1CR~16[DR[PCPiPCCa!#^u$!yS$P[!#9I2OLR[!#74411hRRRA;dChRh!#9O%LS0D!so+10hLR}!#7M>!u:,P!u1$!#@j'!#D~&!#;<+!#D~'!$%,2!#_r6R12=^!#_m%h!tO?!#8h915PCRR/1!#VS$YPNPPPRCO15FR;jeRR!yu&RRR!#@=-R!#@=N#!#;a$!#9\,ARA!s3$~A?=>i!#X;4'o!#9}:!s+$bPNPU15UCR~CORG1@_~'eR~=F=JR_!tu+!#To'Q!vq$Q?3QQ!#[&210GJ!wn;12=~R~#4R_!su&~DR~PCP_!su$!#[D$~!#Ih@RGP3PG!#:x4LPNPW15WCRGCOQ0F/5G;jk!#k91~!#k90~!w39#9A|Ai3%9A%9i'bP0PJPNPK15KCRiCORAQ0H/5i;jdRi9?=>!vg$2!#Lq$!t3/i!t3=!wB&cPNPj15jCR~Q0KP~EPR~/0b!|]%G!vF-!#O`%!vF/!#Lx5!v}+G!v}1G!s]$G?3GG!v}3R~P3P~!vm+!yb%i!uH%PmPN%7mRi15iCR~%4mS!ts%=F=c!t6-P>P~!ua$G!ua:XPNPf15fCRGQ0MPGEPPmPXPXPm%TX#_%^X#]PcE\P5CiP=PVPNPn15nCRnQ0OPnEPRnPX12=nRnP3Pn!#?K0=PoPNPp15p!sV$P!sV&V!sV4!w8$wPNPx15x!sR$T!sR%=F=o!y5-!w4+~!vU$~?3~~!w4:nRn!w4-!#f>%!w4/!#f>1!t^'!w4+P=PuPNPv15v!t`$R!u4&w!u41P0fJRnPN%7nRG15G!wT$nS0R!yI'u!xi%!#@^&~5P2P9fLR~PN%7~R_15_CR_1t~_DsR_fKR~5F!$85-16QDR@!$811@!uj8!#[t$@!~n,R!#6a1R!#5{?P3AgQ_8P=fMR_PN%7_RQ15QCRQP_PQFD/<7fNRQPN%7QRR15RCRR1tQRDsRR,2=/0<!#Yu$%45!tS+5DRz!tS2z!#GV5=fPRzPN%7zR@15@CR@PzP@FDR@#4Rz,1CS0T16@DRr/=CRs15zCS0P5B=Rz?3zzPr!uO2z/03S0O1<z3S0M!#Bb+AF=R_S0HP2P2%43!#Sq+3!#Sq<!#Tw$`PQP!$'+%%4Q!#TRG#9P=fORRPN%7R!vi+RPQFDRQ/6D/0;!$%~%=fQ!w8'z15zCRzP_PzFDRz!#3o%RyP=P5PC!yC%CrR|?3||!#eg7y16zDS0F/=CRz/8_R|,2=R{?3{{Q0F!vF2{P3P{!#Y^0Q;/6DS0F!#@n$TP=P>1=3CQ0P!#r#4!#|X,Q;DS0C!v?,!#<'&1=R!#:2$y!sc510s]Rs!ux&R!yp2PQPRFD!#<w'R{15QCS0B9B=5!#:}$!#wx$/0!#is5P{P=PRPCQ0BCrR`?3``!{cB!ur$r]/=C!#X$%Py!y/&_!un=sApr]CS0>!un%!vM&Ps!vK:10|IR|!uf&SRsPN%7sRr15rCRrPsPrFDRr#4Rs,1CRRQ0716rDRr!#ad8RPrPCPsPCCaRs!#z;+!{p3rP3Pr!u\1zI/8_S07!u\${!#p44!uT'|AfzI_S0P!uT%PyA?=>|!{L6{!#GI,=P>P=fTR{PN%7{R|15|CR|P{P|FDR|/6DR{PCP|PCCURy!#Ze6!#A2'=fV!~r'!#5{%PzP_FDR_/6!#3\$_!sl$_=F=YRI?3II10z!#Xs66!#5r$?3__!#4+/100RzP3Pz!v>+]3!u9&sPgCM#9PyPHP|P|PH%T|#_%^|#]P;E\R|!#T&$P=fURyPN%7yRg15gCRgPyPgFDRg/6DRy!$8W$CURgPe12=gRgP3Pg!#;l0IP!#mO-P=fW!~j'I15ICRIP_PIFDRI/6DPCPI!sv$I=F=kR_P_P_12=I!uu%RI/031<I!#TF-P=fXRIPN%7I!ve+I!ve+!vc,PL!vC%!tY%FRP0P=fY!tXG/0d!tQ%!#;%&I5P=f[!tCG=F=bRIPIPI!wh,Rg!u;$g!#Tk-I_8!u@$\!t^:P!t]&Ek/<7P=f]!tKG,2=RI/0<Rg!t&$_!}F'!#7$&s!#7$$!t&$zPCEk!#9b$Rz/03Rs1<z3Rz5Nt!#U5+IRS%dI'nRr,6IRR/0<R`AN5sz!sI'!t6$^!{;'s15sCRsPzPsFDRs!t6$s!t6$s?3ssRz/0;10z3RQ!t:%!#U@%``1<R<%[`PIPIP<%_S%^I!#U@/grAWI<rDE10s;RsPsPsPQPz!#U?,_mP5DEW<W:!#U??>!sE,1!#U?5310yePyP3Py!z{&10{HRy/Zy1<{H%[yP|CX7YHX3q!#U>/1!#U>$b3Q07Q0PDEb3Q0BQ0>!s0%FQ0CDEP2P910@]R@!$Lo'16@!#AA$]PCDAR]?3]]!#AA2Q0OQ!#>0'eb3Q0H!#W{f3W9!se=b2W210AdPAP3PA!#X</OL%[[PkCX7YLX2q!#X=<11!$$x%YPCPPQ!#a3&!#5t5l!#6l+Q0D!#Wk6!#6A&A;bCURUQ0J'8R4=F=J!$4e$10UJ!#c;94R4?344!$>=2RUP3PU!#OA6CPWQ0GCHPkCM#9P^PLPdPdPL%Td#_%^d#]Pk!#c0&A;JCKRKQ0I'8RJPd!#dS$!#bf$!#5h-lP4P3P4!t=&PcPCPjQ0LCHRj=F=bRbPbPb12=jRj?3jjRj/031<j!#5M/mPCPiQ0K/5iCHRiPc!#Ok$!#\}$FRP0PXPCPfQ0NCHRf/0m!$I?$!#4r&f5PoPCPpQ0QCHRp=F=VRVPVPV12=pRp?3pp!#bD6Vp8A;wCxQ0U5B=/<7PuPCPvQ0SCHRv,2=Ru/0<RxP=%7~Rp9;~C%4~PpCK!sz&p/03R~1<p3Rp!#3c/uRt%du'nRV,6uR8/0<RoAN5~p!#3c+A;nCGQ0RPGCK!#LS$Rn/0;10n3Rp1<n3Rn!#3J%oo1<8<%[oPuPuP<%_t%^u!#3J/xVAWu<VDE10G;RGPGPGPpPn!#3J,vw!|fg210KdP!#x=-1Z}}1<hL%[}!|FC!#3[6!s<9b2Q0@Q0ADEb2P\Q0;DEb2Q08Q0:!s9$aQ09!s/$MQ06!sB%2Q05!s0%0Q04!#4>$!$Ua&ZRM9;Z?R?#7Ra%4?R\'1P=P?P\PaCKRa?3aaP?!#s67M!$9&$ZNMRN%7N/5C'=RN#7R?%4NRa'!#q?$=PNPaP?CK/6DR?#4!#5U$=?CRa%4a%7!t49100PN!#A64A;ZCMRM#7RN%4MR?!tz$MP?PNCKRN?3NN!$a&X%7TRE%4TRM!sx$TPMPECKRE?3EEPT!ut5!$P~$9%7B/5C,=BRB#7RT%4BRE!um+BPEPT!um%D!um+DCRC%4C%7CCKRC?3CCPD!u]2B!um5Q03,67R2#7RB%42RD!tt$2PDPBCKRB?3BBP2!unMR!#ay$!#5Y&e1q=Z1q=7R=P3P=!s>,W2W;X=:X19o"). Qed.

  (* [comment removed for export] *)
  Definition dist_pre (here : Z) (f : ffs) : ffs :=
    let f := fdrop f (code_bits here) in
    let f := fset_dist f (code_val here) in
    let op := Z.land (code_op here) 15 in
    let f := if f_bits f <? op then let f := fpull x f in if f_bits f <? op then fpull x f else f else f in
    let f := fset_dist f (wrap32 (f_dist f + Z.land (wrap32 (f_hold f)) (zmask op))) in
    fdrop f op.
  Lemma dist_pre_ob : forall here f ob, dist_pre here (fset_ob f ob) = fset_ob (dist_pre here f) ob.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##NDp'0h01bi001bh11fi011fh24hereh32obh46f_bitsi02!s0&h56f_disti03!s0&h66f_fromi04!s0&h76f_holdi05!s0&h84f_ini06!s-$h95f_leni07!s/%h:4f_obi08!s-$h;4f_opi09!s-$h<5f_outi0:!s/%p;2p;1p;3p;9g009Vj29Tg025Nj1>Tg00@7j25Tg026Uj1<Tg00Laj28Tg027[j1;Tg00K?j1JTg00D6j1ITg028`j2:Tg00C4j27Tg00WFj1BTg00T>j1ATg029>j1@Tg00;[j3?!sn$dj2GTg00Hoj1K!sw$Tj23Tg00A9j24Tg00E1j1OTg00F5j3FTg00G4j2E!s\$1j1DTg00?5l90Tg00<5j2HTg02:@j2LTg00UAj1NTg00B6j1C!t$$Yj2MTf1R0#Nf0R1'Gp=6f2R2%C0/:1'3#Cp=11M01#Cp=213!s/%=g00=QR3g00<OR4g002BR5P4g00LAR6P41910f3R7#>R8'5%<7R9'8R:%;7g00ITR;#J!s$$IR<':R='6P6P4p,1xR>/7:R?/6=17>?P?n010!s#$20000P:!s61R:%B:%A:%@=R:31'8/5=P6P41518/89R9/6!s6%7>9R8!s{%8P8!s{29!s{29%B9%A9;1:!sw$/905?4P0g00=oR=f5R:fDR9!uQ$2%;9/:<R?'GP!u:$P3!s+$1P6P4f7R@fFRA#>RB'2RC%K;#K#K#IRD'=RE%;A/:<RF'GRGf:RH%I;R;'3RI/3;RJf9RKf8RL/4BRB%O>RM=F3H/EC'3#DRNAF3MI/EE!s4$O1=EDRPf6RQ%<ARAf4RRP7P9M90PIPKPNPEPQPAP!s;'!uv2HPKPBPC!sI>RSPLn011!s;$19010610:105102107103109104108!uy$SP@!sUQQ!sUJRT/4F!sZ&:!sZJ/2!sX'R!tcQ7!sUJ%@FRU71T!s]&2!t4M=PSP0!sUM5PSP1!sUJM90!zL1PGPJPKPOPP!xW+2!y772!y7E!sI5RC!y7QC!y7QC!y7MB!y7'C!y7TC!y7QC!y7L?1BU!sY&!y3PC!y3M9M!#4T$1fERC#>RB,2QRG/=D%;C/:<RS!#4O2f;RT/3;RV/3;R;PHfGRW#>RX,4KAF3MT12LXRX'!#3g$TAF3MV1=XD!s9+M!s4$DP@%<WRYP:PRPCM90PVPHPTPXP@P!s;,!yB2Z!yBQZ!yBQZ!yBM[%;W/:<R<'4!sa&!yIM<!sX&!yIPZ!#3ZM<RW71[!s]&!yMPZ!#3ZPZ!#3ZY;PHPMPD!xX+7!xm77!xm5Y!xmQY!xmQY!xmMX/4!x4%Y!xfTY!xfQY!#31MXW!sY&!xbPY!xbMC!#31&PJPK14OF12PFPQA1AOU!#>>',H4PIPK14NF12E!sE%N!sE0!t=$001!xD%b0PKPL14@BRB/4S12GSP:%<C%@S71BP7P2fC!s^41!s^$6P4PLP@PQ!yG%P2P0P1M90RBfBRS'9/58%<9R9'8RC/6?!#CV%CRG/6?17>GPG!yw1PC!z/2C%BC%AC%@?RC!#DS$!sk%5B!#DS&!s{'9R6!s{%6P6!#DSJC!sw$/9S5?4eX:5W6X;3X53X93X43X73X<3X83!uY5O9!wx&10191!wx>W3W1W21901,L21L20/915?4^35^14^23eo"). Qed.
  Lemma dist_pre_out : forall here f, f_out (dist_pre here f) = f_out f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##6tp'0h01bi001bh11fi011fh24hereh36f_bitsi02!s0&h46f_disti03!s0&h56f_fromi04!s0&h66f_holdi05!s0&h74f_ini06!s-$h85f_leni07!s/%h94f_obi08!s-$h:4f_opi0!s=$ph;5f_outi0:!s/%p;1p;2p;3p;9g025Nj17Tg00@7j2>Tg026Uj1<Tg00Laj28Tg00UAj1ATg027[j1@Tg00K?j1CTg00D6j1BTg028`j23!sA$dj22Tg00C4j2;Tg00WFj1FTg00T>j1ETg00B6j11Tg029>j1I!sn$Tj20Tg00S<j16Tg00;[j35Tg00AYj2?Tg00Hoj1D!s8$9j2HTg00E1j1KTg00F5j3=Tg00G4j29!sS$1j1:Tg00?5l94Tg00<5j2GTg02:@j2JTg00=QR0g00<OR1P1g00LAR2P1f0R3f2R4#7'>%<4'8R5#A%@4g00ITR6#C!s$$BR7'3R8'2P2P1p,1xR9/;5R:#A/281;9:P:n010!s#$20000P5!s61R5%F5%E5#1%I8'3'0#1'8/>8#6%63R8550P3g00=og002Bf5R5fCR:#7R;'?#1%@:/37R<!tN$2P1P0!s+$3P2P1f7R=fER>#7R?'?#1R@%D6#D#D#BRA'0#1RB%@>/37'2f:RC%B6R6'0RD/06f9REf8RF/H?R?%K9RG==0C/9@'0#:RHA=0GD/9B'0#:10BA#1f6RI%<>R>f4RJf3RKP4M94PDPEPHPBPIP>PJP!s;%!v,2CPEP?P@!sI?=n011!s9$19010610:105102107103109104108=50EP3fDR>#7,?I#1/0A#1!uZ'!v?1f;R7/06R>/06PCfFR6#7R@,HEA=0G71?F@#1R@'9!ug$7A=0G>10@A!s;,!s4%P=%<6R6P5PJPKM94P>PCP7P@P=P!s;,!uE]CP31G0EREPE!s[$!sk+b01G0F!s:3!uQ$FP=PI!tJ%P4f1REP3M94RC/>;%<:'8!zZ%<P2P11;9:R2!s5$1;92P2!tx2!zy2R:%F:%E:#1%I<!zi,<#6%6C550eW9W5X:0X40X80X30X60X;0X70!tc1PEP3O9!u|&10191!u|>W1W21JE3#6=508^11^20eo"). Qed.
  Lemma dist_pre_obf : forall here f, f_ob (dist_pre here f) = f_ob f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##6wp'0h01bi001bh11fi011fh24hereh36f_bitsi02!s0&h46f_disti03!s0&h56f_fromi04!s0&h66f_holdi05!s0&h74f_ini06!s-$h85f_leni07!s/%h94f_obi08!s-$h:4f_opi0!s=$ph;5f_outi0:!s/%p;1p;2p;3p;9g025Nj17Tg00@7j2>Tg026Uj1<Tg00Laj28Tg00UAj1ATg027[j1@Tg00K?j1CTg00D6j1BTg028`j23!sA$dj22Tg00C4j2;Tg00WFj1FTg00T>j1ETg00B6j11Tg029>j1I!sn$Tj20Tg00:Zj16Tg00;[j35Tg00AYj2?Tg00Hoj1D!s8$9j2HTg00E1j1KTg00F5j3=Tg00G4j29!sS$1j1:Tg00?5l94Tg00<5j2GTg02:@j2JTg00=QR0g00<OR1P1g002BR2g00LAR3P1f0R4f2R5#7'>%<5'8R6#A%@5g00ITR7#C!s$$BR8'3R9'2P3P1p,1xR:/;6R;#A/291;:;P;n010!s#$20000P6!s61R6%F6%E6#1%I9'3'0#1'8/>9#6%64R935P4g00=of5R6fCR;#7R<'?#1%@;/38R=!tH$3P1P!tP$P4P3P1f7R>fER?#7R@'?#1RA%D7#D#D#BRB'0#1RC%@?/38'2f:RD%B7R7'0RE/07f9RFf8RG/H@R@%K:RH==0D/9A'0#:RIA=0HE/9C'0#:10CB#1f6RJ%<?R?f4RKf3RLP5M94PEPFPIPCPJP?PKP!s;%!v#2DPFP@PA!sI?4n011!s9$19010610:105102107103109104108=525P4fDR?#7,?J#1/0B#1!uZ'!v?1f;R8/07R?/07PDfFR7#7RA,HFA=0H81?GA#1RA'9!ug$8A=0H?10AB!s;,!s4%P>%<7R7P6PKPLM94P?PDP8PAP>P!s;,!uE]LP41G25R7P7!s[$!sk+b0f1R7,G2!s=3!uT$GP>PJ!tM%P5P7P4M94RA/><%<;'8!zU%=P3P11;:;R3!s5$1;:3P3!ty2!zt2R;%F;%E;#1%I=!zd,=#6%6A552eX92W5X:0X40X80X30X60X;0X70!tb5O9!u~&10191!u~>W1W21J74#6=529^11^20eo"). Qed.

  Lemma dodist_S : forall k here f, dodist (S k) x s here f =
    if negb (Z.land (code_op here) 16 =? 0) then
      let f1 := dist_pre here f in
      let opb := wrap32 (f_out f1 - x_beg x) in
      if opb <? f_dist f1 then
        let opw := wrap32 (f_dist f1 - opb) in
        if (x_whave x <? opw) && negb (x_sane x =? 0) then FBreak (fset_op f1 opw) BAD (Some MSG_invalid_distance_too_far_back)
        else FCont (copy_tail x (copy_while3 x (place x (fset_op f1 opw))))
      else FCont (copy_tail x (copy_do3 x (fset_from f1 (FOut (f_out f1 - f_dist f1)))))
    else if Z.land (code_op here) 64 =? 0 then
      dodist k x s (code_at s (is_distcode s) (code_val here + Z.land (f_hold (fdrop f (code_bits here))) (zmask (code_op here)))) (fdrop f (code_bits here))
    else FBreak (fdrop f (code_bits here)) BAD (Some MSG_invalid_distance_code).
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##/#h01fh12f1h24hereh31kh43opbh53opwp;1p;2p;3p;5g027[j1STg00Hoj10Tg00D6j19Tg028`j21Tg01Y@j23!s/$]j1:Tg02:@j2ITg00S<j18Tg02;Ij1ATg00AYj22Tg00B6j1<Tg00WFj1=Tg00Kdj24Tg02<Kj1RTg02=Oj1QTg00_>j2PTg00Nlj2LTg02>Rj27Tg02?4j36Tg023Bj2HTg01dXj2DTg01jHj2;Tg02@8j15Tg024Hj1CTg00P0j2BTg01h8j2ETg02A<j1FTg026Uj1GTg025Nj1@Tg00@7j2JTg00T>j1KTg029>j1?!v+$Tj2>Tg02BEj3MTg02CJj5NTg00<5j2OTg01GNg00=QR0g00<OR1g02DMR2g00LAR3P2f1R4#SR5g00IT#0!s$%R6#9'1g019`R7'3#:f0R8,I4P1%88p,1xR1#A'2#<P0P3P2%=4R9,481298!s:+R1/48%Q1/37#:'Pf2R:/L8R;g02EQR<g02FR,70361H1;,D1,;1#5n010!s#$20000b5%84/29#C,B4,E!sI84b1!t=$06#0#9,15/37P:P1p,1sR1%F1%G4%@4,J8R8#K%?5'1'>5M1P8DNg02Gk,70968<!s}1!s41'OW0W2W3o"). Qed.

  Lemma dodistG_S : forall k here f, dodistG x s ON (S k) here f =
    if negb (Z.land (code_op here) 16 =? 0) then
      let f1 := dist_pre here f in
      let opb := wrap32 (f_out f1 - x_beg x) in
      if opb <? f_dist f1 then
        let opw := wrap32 (f_dist f1 - opb) in
        if (x_whave x <? opw) && negb (x_sane x =? 0) then true
        else placeG x ON (fset_op f1 opw) && (copy_while3G x ON (place x (fset_op f1 opw)) && copy_tailG x ON (copy_while3 x (place x (fset_op f1 opw))))
      else copy_do3G x ON (fset_from f1 (FOut (f_out f1 - f_dist f1))) && copy_tailG x ON (copy_do3 x (fset_from f1 (FOut (f_out f1 - f_dist f1))))
    else if Z.land (code_op here) 64 =? 0 then
      dodistG x s ON k (code_at s (is_distcode s) (code_val here + Z.land (f_hold (fdrop f (code_bits here))) (zmask (code_op here)))) (fdrop f (code_bits here))
    else true.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##/+h01fh12f1h24hereh31kh43opbh53opwp;1p;2p;3p;6g027[j1STg00Hoj10Tg00D6j19Tg028`j23Tg01Y@j24!s/$]j1:Tg02:@j2DTg00S<j18Tg02;Ij1?Tg00AYj22Tg00B6j16Tg00WFj1;Tg00Kdj25Tg02<Kj1RTg02=Oj1QTg00_>j21Tg00Nlj2MTg01kNj3LTg023Bj2KTg01[?j3CTg01dXj2BTg01i=j37Tg024Hj1ATg00P0j2@Tg01e`j3ETg01h8j2FTg02A<j1GTg026Uj1HTg025Nj1>Tg00@7j2ITg00T>j1JTg029>j1=!v+$Tj2<Tg02BEj3NTg02I<j6OTg00<5j2PTg01GNg00=QR0g00<OR1g00LAR2P2P2f1R3#SR4g00IT#0!s$%R5#9'3g019`R6'4#:f0R7,D3P1%87p,1xR1#?'2#6P0P2P2%;3R8,571287!s:+R1/57%Q1/46#:'1g019@R0p,2ONR9f2R:/M7R;5L11K1;R;9C191B1;9719'1'1n010!s#$20000b5%83/28#A,@3R89E191F18!sS%!sQ24b1!tO$05#0#9,34/46P1p,1sR1P9P:%G1%H3%>3,I7R7#J%=4'3'<5N1P7EOP0!su1!s41'PW0W2W3o"). Qed.

  (* [comment removed for export] *)
  Definition fsmap (ob : arr) (st : fstep) : fstep :=
    match st with FCont f => FCont (fset_ob f ob) | FBreak f m g => FBreak (fset_ob f ob) m g end.
  Definition fsf (st : fstep) : ffs := match st with FCont f => f | FBreak f _ _ => f end.

  Lemma dodist_rel : forall k here f ob', FR f ob' -> dodistG x s ON k here (fset_ob f ob') = true ->
    exists ob1, dodist k x s here (fset_ob f ob') = fsmap ob1 (dodist k x s here f) /\ FR (fsf (dodist k x s here f)) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "#$MJp'0h03ob1h11Ch22f1h31fi001fh42HFh51zh62C3h71Hh81bi011bh91eh:6f_bitsi02!s0&h;6f_disti03!s0&h<6f_fromi04!s0&h=6f_holdi05!s0&h>4f_ini06!s-$h?5f_leni07!s/%h@4f_obi08!s-$hA4f_opi09!s-$hB5f_outi0:!s/%hC2C2hD4herehE1khF3ob'hG2E2hH2E3hI3HG2hJ3HG3hK3ob2hL3ob3hM3opbhN3opwhO2C1hP2E1hQ3HF1hR3HG1hS2IHi0;1xp%0p&0p;2p;6p;5p;1p;4p;3p;9g00ZMj2;Tg009Vj20Tg02I<j6VTg02CJj5?Tg02@8j1=Tg00<5j2mTg014kj4tTg015Fj4vTg00n3k107Tg027[j1STg00Hoj1sTg00D6k10CTg01Y]j1oTg02:@j2PTg02;Ik10VTg00WFj13Tg00Kdj2MTg02<Kk10OTg02=Ok10NTg00Nlj2BTg02>Rk20<Tg023Bj27Tg01dXj26Tg00S<j12Tg01h8j2!sJ$A<k10FTg026Uj1QTg025Nj1wTg00@7j2`Tg029>j1TTg01i=j3bTg02JDk30\Tg003=j6yTg00T>j1ZTg028`j2xTg02KNk30[Tg02LZk30!sC$Mck20YTg02Nmk20XTg02P:k20WTg0210j6_Tg02QGk20UTg00P0j2nTg02RPk20!tT$Pek30STg01ock30RTg01e`j3uTg00_>j2aTg01kNj3zTg00;[j3@Tg02SZj2pTg00:Zj1G!sS$\k300Tg00^cR0j2lTg01[?j3fTg02T`k40JTg02Ujk40ITg01jHj2ATg02W:k40;Tg02XHk40H!v&$Yj6qTg00?5m902Tg02YUj1rTg02ZYk30@Tg01EEk40ETg016_R1k20D!xp$@k20ATg00AYj2ETg00B6j1!v?$?4k30^Tg024Hj1{!yQ$Tk206Tg02BEk305Tg00LAR2f0R3g019@R43@p=1g02DMR5f4R6f3R7f2R8'p3@f1R9#r/;3'lp=8g002BR:00D3p=4A@589/l3p>0PA@593p=~1x9!s}$`R;+0Ap=H%29/E3#Xp=W1E9!s/$:20A3;p>0K1M89/a3p=Ig02EQ>0^93p=51A93#=p=9!sX${,n8p=>%Z9/x3-068:0567p=cf6R;f5R<;z6Af7!sp$'ap=KAu!s3%p>0]20693:0578p>0Bg00<OR=P6P7P8P9P3Eyp=k%w3,`9p=Y1x9!t/$p=jf7R>P;P<P6B05789P3EVp=i1793,68,A7#=p=F!tn+,<7p=L!s5%p>041n93,<8p>0316939b78p=NAu;<61<!s6%'ap=^!v1%,E8#Xp>0?!sB'p>0Q10!si%=]!uS'p>0M!sW-,B7p=C%r9/;3p>01g00=QR?/m3p=h1m:3p=gAf;<6!tP''ap>0=!u9&p=|1A<6#=1p785@5!sn%'lp=J!tH$78p=OAb893=@24p=d%3!x7%,B8p=}10789@=61;9!s[$D10939@=8p=e!tr&B8,77p=R%38!xs''E!u,$,76,6<p=\!t8$A8p=U1A89=@=3p>0916!s<%>0:%=9=@53p>0>P!w}/qp=[!s{%p>0G%{3,n9p>0L1<!sa'8g01GNR@1;93RAp,1xRBp,1sRCp,2ONRDP6P71089REEV#1P;PBPCP<1067RFD?P3!s8'P6D?RGPGP3D8X0:#4[[^F:^3=^D?S00XE@!sN$Dg01>7RGP7P!sw%:%=F1063#=1;6340PX0:P81078RH#=RI/~I1;781m5IP9CtCvPG!t?&!tM%G!tM:eW1X4AXF:X3=XD?Q00!tN%&07<!tK+5P2P5%S6REg00IT#s!s$%RG$0CRI'H#oRJ1P6HRKP=&0VBRL,W3RMP?!s^$39RN,M3RO1:N3RP!s<%&0OBRQ&0NB$0K#oRR7I3RS1B83RTg02FR-0<?RU'517BTRV,6BRW,9Bn010!s#$20000bN%29RX=>9NRN,<BRY!sI5MRZb2!tV$sG#s$0CRG,HER[!wW&C&0FCR\%Q6R]%w6R^,`HR_%TEREDcR`P_D?g02Gk!t]$a,5_!t,1!s41P9P3f8Rb$07!t'$;P<D?RcPc!w5+X35!vl%PJ1P67P=P!tl&P!t_+P\P]1`7^R^PEDcP^D?15^a!tE@!wd$;R^/HI#oRE10<6R],P;!t,,1H^GRcPb!t1'%Q;Rd%w;Re,`]R]%T^R^DcRfP]D?15]!t=A3P9P9!uI02!yK+;S01P6PHEV%13X82P3P2P2PJPKP=P!y$%2POP!xt%2PSP4PBPDPT!s+$VAbBDWFK!xT3!sC$NAbBDYH0]!xO4Y!uZ$2P[!tT%P;P`P_EVP4!u<?R_B0\;6HEy%1_1P<6/07R_!vi%>R`!vi%[P9!vb/`GRNf9RW!vd,>RV10;<%w>RT'`RS%T`R`DcPSD?15S!veC!xf$1P>;RS!xx-NP!t/+PV1`;TRT#ZRP/x`H0BROPTD?15T!t&@RMPM!wg-=1P<FS0!vD%EP3P=P!vR'c!vR&bPfP]!vRC#1X3=P3P_B0[<67S03DkP2P2%S<Rf!vP$P_!t&,1HfG!t+&>!vL%<1YF<RF#Z%Tf3jPFGi!t>C1`<e/06RF!w_%b!t5&R_1Pb>RM/0;RK!wh/fGRJf:Rg!wh,bRhP9%TfRfDcP9D?159!w]G_PM!wY-JP!sx+Ph1Y>bRMPfDcPMD?15M!wQAiPi!wQ/P]!zj%10S<!vJ%RS!s8$N!vJ&W!u-$Z3=jV`P3!vAE!wY%FB0Z<6eS04!wY%PE1P;</06!xZ8!t0$F=jd^!wKGP?PP!wF%WRF!wF%I1PWbR^/0>Rd!wF/FGS05f;Rc!wG,WRE%TFRF,x9H0B1YbWRe/0>R`D?15`!wRGIP^!t2,Q05P!t++PEPePFDcS06PeD?15e!wRAePe!wR,5?P?10T<Re#ZS07!vA$_PK!vO-J!vO&gPCP\Ajh3f10M;!wYF5?P3PP20YT<S08Ey!xa%P!xW3OPe!}%EP_!s\$2P2P31PgWR_/0b!ts,%SgRe/HGS09!s~%f<RO!w@%g1YWgRN#Z%Te3j10Nb!xZF2P5P81POcRN/0g!w>,%SO!t6$RGf>RS!xM,O1YcOR[%TeDcRe10[gR!#4O%S0:!xKF8PN!|w-GP!t%%eP[D?15[aRG!x?@NPN!x?+]1P3Pd!v8%!vU$=PgP3PW20Xcg20WcgPbE_1;3WP?PX!zn$:9LR_107ORY#3Rd'M!s<%d_R_=IQR1BY_R_/5UPB!s$$_CF!u:2BPYP9PdCL!#?_3!uU%%27Rd/:LR_%37RN'MR!|X$1:N_RM=IQRRf1B7MRh!t3,h!t33204dNRN:03B7!t54RJPJ!{939gRJ#2S0;P2P21:3LRK108cRF#3RE!uZ$21:EKRK=IQR!#<o$1BFKRK!s0$7B!s0&PBPKCN!#<|2PBPDA>F3E!sK,F^!{g78PX20U9gS0<!{g%1:XLRK%3JR^!tS'^!tS2J!tSPJX^R^!sK&^!tS5P?%38R^!wM%6RJ/:LRK/M9!xh&KRI=IQRf=RV,06Ri/BIRI!wM,I!xZ6iPJP9!xZ=36RI,MKRj!t0%I!uS&Rk1B6KRK!t&,K!xQ6JIRI,n6RJ,<B!xT5lPl!xT1PE!v`$M_3!xS&!zq&!vh'Y_R_!vh&!s0&!z~$!vh:Yd3Rd!sK&d!x=93P^20T8cS0=!x=%%28!{A&/M^!x=&!tS2F!tSPFd!x=@10hORh!x<%<R^!|c&<Rl'MRm!w8%l!tN&Rn159!w3'9!w3310<S204^lRl603B!x<:P!sz$Pn1B<!~bAB03B<l!wyB3=1BYMS0>P2P2Pj!s+$k!vE%P3!vA&3Rl!ut&l!vA91niIRi!sJ&i!wm63=P3PhB0S7OMS0?!#>H%P!s+$f!t<&h!t<&hRh!sp&h!t<;YNRN!sJ&N!wV7JVRJ!wV%;RN/:LRY%3;Rh'MRf!wV%hYRY!wV$P1B;YRYf?RM'0Rl/5U17BlR^,6BRo!vY41<B9!w\;!t$$PP15Y!wW'Y!wW3A>;NhS0@!|W8hPh!w\/Pi!v;$m!s+$n!zv&0_S!zvM!x,%PBP3!wW;JB0R6VIS0A!wW&!xm010KV!#5KLPJ!sF&J!t<5!u<&2P!#N3%%3>Rm%2>RJ<0?L!#4:&!}R'>Kf@RK'0Rj!tJ&j!s0%PBPj!tJ5A>>Jm/0KRJ9uBDRm!tT'H0QRJ'a!#?+8!y2$3WRj%2WRI!tS$!}U%R1BW_R_fBRQ'0Rn/5URh17BnRN,6!#Ts6A>WIjRj=]BQ!y-;!t;$PR15_URR!}a;1<Bj!y%5jPj!#?&0!|C%!|=%!}I%^AbBDo!v33#1Pk!w9-4AzBDnRn!#Qd/MRY!v=<c%3cS0B%2cS0CPLCCRNfDRk'0Ro!#3v+o!u;3!ug'15N!sJ'N!sJ3!#AN3A@244S0DP:Pg%3gS0E%2gS0F!tD&CRo'0R^/5UP315NU!sf-PQ1pQRRN,~h201RQ1m5NPWPWPQ%hI%GW#gPbE_CtCvW1!up$b%3bS0G%2bS0HPLCCfARI'0!#3Q$17B!#3[,CNFK#1B00nY3%1n%1Y'lP0AzBD^#1!sU&!#8b,K0=!s=$O%3OS0I%2OR^!u7$YfERn'0RN9|BB!}G$!~w&RYPYP3EJ!u~$P3AzBDN!t$%PV%3VS0J%2VS0K!tu$FRN5OBRY!t=&Y!t=%S%3SS0L%2SRY!sM$GRR5OBRh9fBDRU!#6B+Rh<003%1U%1h'lP0PM%3MRh%2MRU!s_$HRl5OBRP9fBD#116BP9dBDPBPI%3IS0M%2IS0N!uG$PfJRj5OBR_,6!uG,PCFRPPP!uG/fBD_#11WQL9}QQfKR_'09|BB!t$$o%3oRP%2oRf!tO$LRpPoPoPp%hf%Go#gPQE_P;H0JPk%3kS0O%2kS0P!tQ$QfMRq5OB17BQRQP3PQP3DD!tF%1P:Pn%3nRQ%2nRr!sV$sfNRt!sV%sRsP3Ps!sV&PBPN%3NS0Q%2NS0R!sT&ORu!ty%!uU+sCFRsPs!uU-PR%3RS0S%2RS0T!s_&PRv!t54P0Pl%3lS0U%2lS0V!sQ&QRw!sQ+;e91;s9PBPj%3jS0W%2jS0X!sP&SRx5OBRy!w5$!sW%,6B,9BRzPz!w7/eys7PBP_%3_S0Y%2_S0Z/:LCR/;61WpL9}ppRs,7B/0<RyPB16B9!uX$t%3tRz%2tR{!sV$R|!t/&}P}!t/+X3=fUR}9OBsS0[AfBD3!#9<$gPyP9DkAfBDy#1Pq%3qS0\%2qS0]!u9$yfVRs5OB16B39dBD!s[$17By/0;RyP8Dk16By!y,$|P>P|P|P>%2|#h%G|#gP8E_P9H0IPBPu%3uS0^%2uS0_!ty&/0b,6B16B|R|P3P|!xy1BPv%3vR|%2vRy!sX%~/0W!sX%~R~P3P~!x{,BPw%3wS0`%2wS0a!sV+g!wB%6B~,9BR~P~!xw/BfRR~%3~1W~!sU&c!t,4P0PBPx%3x1WxLCRRx/0O!sK%xRx!xm$x9!tN$}%3}1W}LCRR}/0S,6BRx!tH$}R}!tJ5Aex}7!z_%!s$$LE\/;6PBfWRs%3s1WsLCR!yE$/0<R}19B9S0b!{<%fYRxPxPxPLE\Rx,ABR~#=S0cQ0!#g9-=10sK,6BS0cAdBD3X3=S0dPWP}!xb$dBD}!ss$X!yB$}!ss$}P;!s2$;%2}#h%G}#gP9E_P3H0;AUBx>P!w=/!wo+BfZ!uU$~!sk$~=UBb1A!wj7Bf[!sO//0WP319!sP$!w_1PBf\!sy2g!sy1!w^$Bf]!sv1c!sK%/09609B1;~!wb$f_!sr2VRx#=P3!sS%#=!|<%!vX&!wb$~7PBf`!y3-:0:BB!wh$PBfa!su/,ABRx!wk$%=9S0e!#4$&fcR!x5$7}!#41'!wb,P:PBfb!xY-!t-$Rs/0;#=P3%=s!sX-P<%=xRx,p<Rs-0>}201x<1m5sP3CtCvAUB~MP9D[WJWHP9P3O2n20!#=P&12!s/&W7XL:!sE710;000b9b6Q0c!sn$IWG!sn@K!snBbCQ0[!sp$RWP!sp@0!sp@W6WC!se=b1W1WO!sFAn0110101020001P9O1b8!#?8$Q0@/0MR~!#<Y%~F^#1B00mJ3%1m%1J'lP0Q0HQ0G5>b/0I!#Ez$#11<BJ!#<P$Q0FQ0E5>gRJ/0oRm,<BP31<BJ,9B!#Y7$!~L,uBDm#1Q0CQ0B5>c=]Bk9dBDQ0I9>O^PnPOPOPn%h^%GO#gPc!#67$HQ0KQ0J5>VR^=]BN1<B^R^P3P^!}80Q0L9>SYRY=]BR1<BYRYP3PY!}/+A>MUhRU=]Bl!to$U,9BRUPU!to-%3K-0GK-0LKRUfIRh5]B1<BURUP3PU!|~%Q0NQ0M5>IRI=]Bj1<BIRI;e91;I9PBA>ofPRf=]BpRP!t5$fRf,9BRoPo!v$/ePf7PBPkQ0PQ0OCL/;6A>nrQRr,<B/0<RQQ!#5>%RQ0TQ0SCLRR,ABRn#=RkPk!|T/A]BrtRrQ0dPWPQ!#5,&QPBPNQ0RQ0QCLRNP;PNPNP;%2N#h%GN!#5%0R>PnP3Pn!#5%2lQ0VQ0UCLRl!#4}%lRlP3Pl!#4}-h%2h%3hCLRh!#4y&h!#Or$!#4y-jQ0XQ0WCLRj!#4u%jRjP3Pj!#4u'_Q0ZQ0YCLR_!#4q$_R_!#4q'_9PBPqQ0]Q0\CLR_=UBVR0!#4m%_R_#=!#K2/P3Ae0_7A>t{z:08!#4c&uQ0_Q0^CLR{,ABRz/0<RtQ!#4\%wQ0aQ0`CL,9BR_P_!#4X0A>vy|!sq$Ry!#4N'yRyPy!#4N,zRz,p<Ry-0>t201z<1m5y!#4N'{!#4NhPr!#4Me!#3[D!#3;,1!#3;&b1PiQ0AD[b1Q0>Q0?D[b1PEQ0=Eqb1Q0;Q0<EqPF!#hD%3P8!s0%RZPZ!vm+ebQb2W1P2P2Q05!#kw%cQ06P`!#kx4#1Q09!#Oo,!sT%SPePT!sS7!#Od%K!#jb+SR4%wSRT,`VR`%SS#TRSDcRZ10`ORFD?15Fa!#RT9!sl%ZP!#p\7R`P`!#R90!ti%V!tE%c1YgcR`#Z%Sc#T3j10`WGi#1PVPeP[PgPc!s+$=1;3cR!#|K&KPCP\1`9TRT#Z=j4S10TOGi#1RS1Y8MRM#2=@?d]1]4Pcg00=oRdPbP!$4m%!$0A&N902/;pRp!s|&w!t`%uPW!sR3N902R\/YuRw#Z%Su!tw%wq!tA$q%hWPg!s[3!sY$u/YvRv#2%2u5@?eW1W4X@:W<XA?X;?X??X:?X=?XB?X>?!to5O9!yr$!z0$9010610:105102107103109104108PWP3O2P=%GM%G85@:^1S^4[Pc%g8%Gv%Gu5@:eX1qX4pX@:X<d!tPzWE_P3O5W1Q0DP:1YOVRV/0c/5aP315VaRVPV!~e'gQ0:1pgGRV'~%rGRG/;g1m5VPcPG!x`$5Ta#rRT!x:$X!uE%hb15wa#rRw#2%2\5@?e!uI~O1P=%GT%G95@:!vn&9%Gw%G\!vn$!tH~1PW!#Ww&!#3f%0!#3f-!#3|:Q07Q08Eqb1P]Q04!#4-$2Q03!s0%1!{P$6P7D?B0@;67Eq!s;,H!s;&HEq!$6N0WSXE@P3H0EWEo"). Qed.

  (* [comment removed for export] *)
  Definition len_pre (here : Z) (f : ffs) : ffs :=
    let f := fdrop f (code_bits here) in
    let f := fset_len f (code_val here) in
    let op := Z.land (code_op here) 15 in
    let f := if negb (op =? 0) then
               let f := if f_bits f <? op then fpull x f else f in
               let f := fset_len f (wrap32 (f_len f + Z.land (wrap32 (f_hold f)) (zmask op))) in
               fdrop f op
             else f in
    fpull2_if x f.
  Lemma len_pre_ob : forall here f ob, len_pre here (fset_ob f ob) = fset_ob (len_pre here f) ob.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##:op'0h01fh11zh21bi001bh34hereh42obp;1p;2p;3p;6g025Nj1CTg00@7j22Tg009Vj20Tg027[j1DTg00K?j1JTg00D6j1[Tg028`j24Tg01Y@j2T!s/$]j1PTg026Uj1ATg00Mgj21Tg00UAj1=!sn$dj2@Tg00C4j28Tg029>j1ITg00J9j27Tg00VDj19Tg00T>j1:Tg00<5j2MTg02[bj2ETg02LZj3FTg01^fj3GTg02Mcj2LTg003Yj6>Tg01]]j2KTg02\oj2WTg02^8j2\Tg02_Bj2VTg00B6j13!uN$Tj2?Tg00;[j3UTf4R0f3R1#9f2R2#:#3f1R3'4'?#3'1f0R4'2p=;g00<OR51723;U4p=5%:3#3/44p=Z%93/?4p=Y%34,13p=H1234,72p=B%:4#3p=S1434,?2p=R%:2#3/43,?1#3,10/24p=Q%3!ss%X1?23#3,11!s>$O!s>%,?2#3p=NAU534p=<P5P0P1P2P3P4E>p=6g00=QR6g002B%C2R7,23R8/04R9p,1xR:g00LAR;P5%D1g00IT#J!s$$[R<'4R=g019`R>'T#PR?P;P5%A1R@,14RA#=/@=18:APAn010!s#$20000RBPBPB%I=RBP=D;!sE3P;P5P!sr%C1,22/1@R@!ss$RA18:@P@!su2CPCPCP!sr%!sB2,7:/03RC35X05%A2RD,18RE/04RF!t6-=4!ty%4P4!t&2GPGPG!t&&!sB2=5:CX05P6%=E!sr,1@4=10@3R?,8:P?!su>?!su616%D2/4</T>#PP;!s$$5P4!v'%0,21%A0'1R>#=%D0/4<RC'@R?10>2R=,8:RBP=!t@7%ICRGPCD;!sE3!t,,P?18:>R?P>!sg2HPHPHP!sd%>!v|6255:P4PA!t|,f5RA#C,20%AA'1R0/01RH,8:PH!t%2IPIPI%DA/4<R<#IRAP<D!sj&18:0R;P0!sX31ZIA,YI'H=B:</01!tK$10?2RIP4!s$$!sk$%9;RJ%S;;RA,H;!sR&RK55:!wx%9?RL10;1R;!ut$AP<DQ=5:KX16P6%:?RMP;PJ1X4ARJP<CO!sB&ANLMGRM,1?RL/02R;AB:4<RN/<KX0512LCRO/02RP17:4RQ!s=&7:!s;$R1<4!s6$M5R17:P1EO2D612;CAFL2CD611IMAG?2MD6%:I1L?2E>%9I1K?2E>PB1W>2D6P6%9>RBPHP4PH!u/%%90R?%S0!uc$0!uc'155:!uE&>R0PHP?P!uA'1!uA$B0GR0,1>RB/02RG1<N1!u;$BCRN/02R61<Q!s8$7:!s6$Q1<4!s6$M5Q17:61EN!u6$GCAFB!u6%=0AG>20D6%:=1L>!u6$=1K>2E>n01!x8%20101b21E@3!s:&1!s:$0b2%=F1\E4E>119DAG84DD61034RD/27AF347D61V2D1V23/04'<eW4X05W3o"). Qed.
  Lemma len_pre_out : forall here f, f_out (len_pre here f) = f_out f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##26p'0h01zh11bi001bh21fh34herep;1p;2p;3p;6g027[j1=Tg00K?j1CTg00D6j1JTg028`j24Tg01Y@j2M!s/$]j1LTg025Nj1<Tg00@7j23Tg026Uj1:Tg00Mgj25Tg00UAj1A!t$$dj2@Tg00C4j2?Tg00VDj19Tg00T>j18Tg00B6j11Tg029>j1B!tU$Tj27Tg00S<j10Tg00<5j2DTg02`Jj2>Tg01bEj2;Tg02aUj1ITg00J9j2FTg02b`j1GTg02_Bj2HTg00;[j3ETg003Yj6KTg00=QR0f1R1f0R23Ep=6P0f4R3f3R4f2R5P1P2EKp=2g00<OR6g00LAR7P6%=1g00IT#C!s$$JR8'4R9g019`'M#LR:P7P6%<1,32%:1'5R;#A/@9p,1xR</?;P;n010!s#$20000R=%9=%8=#1%B9'4'7#1'5/39!sN4;#0%01R9,62X00P:P7!s$$6P2!t@%4R:,35R=%:4R>'5R?#A%=4/48R@'@1?<?RAP?!sz2B%9B%8B#1%B@RB!tL,@!sP3#0%05RC'6P2%<5RD,31RE%:5RF'5RG#A%=5/48'@!tc,%<3,34%:3'5R6,?<P6!tJ26%96%86#1%=3/48R8#!tO-8#0%04R4!t?$9A%8A#1/4B'7#1R8,5AR3#0R61624X00R4%0AR7P4%0?RHP4%0=RIP4PCP41D0CPI1>5:D2PH1;=>D2R>P7%I?D2P61;A8D2133@#01>3@D2%9?%8?!t;,B,5?!t;$8P4PHP4P>P81;?B!s\1n01!uR%20101b1%0ER3162CX00RCP9PC1D09P31>1DD2%0G1;EF!s]20b11F<;#0%G;D21H12#0%02'6eW2X30o"). Qed.
  Lemma len_pre_obf : forall here f, f_ob (len_pre here f) = f_ob f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##2:p'0h01ah11bi001bh21fh34herep;1p;2p;3p;6g027[j1=Tg00K?j1CTg00D6j1JTg028`j24Tg01Y@j2M!s/$]j1LTg025Nj1<Tg00@7j23Tg026Uj1:Tg00Mgj25Tg00UAj1A!t$$dj2@Tg00C4j2?Tg00VDj19Tg00T>j18Tg00B6j11Tg029>j1B!tU$Tj27Tg00:Zj10Tg00<5j2DTg02clj2>Tg01cOj2;Tg02e6j1ITg00J9j2FTg02f@j1GTg02_Bj2HTg00;[j3ETg003Yj6KTg002BR0f1R1f0R23Ep=6P0f4R3f3R4f2R5P1P2EKp=2g00=Qg00<OR6g00LAR7P6%=1g00IT#C!s$$JR8'4R9g019`'M#LR:P7P6%<1,32%:1'5R;#A/@9p,1xR</?;P;n010!s#$20000R=%9=%8=#1%B9'4'7#1'5/39!sN4;#0%01R9,62X00P:P7!s$$6P2!t@%4R:,35R=%:4R>'5R?#A%=4/48R@'@1?<?RAP?!sz2B%9B%8B#1%B@RB!tL,@!sP3#0%05RC'6P2%<5RD,31RE%:5RF'5RG#A%=5/48'@!tc,%<3,34%:3'5R6,?<P6!tJ26%96%86#1%=3/48R8#!tO-8#0%04R4!t?$9A%8A#1/4B'7#1R8,5AR3#0R61624X00R4%0AR7P4%0?RHP4%0=RIP4PCP41D0CPI1>5:D2PH1;=>D2R>P7%I?D2P61;A8D2133@#01>3@D2%9?%8?!t;,B,5?!t;$8P4PHP4P>P81;?B!s\1n01!uR%20101b1%0ER3162CX00RCP9PC1D09P31>1DD2%0G1;EF!s]20b11F<;#0%G;D21H12#0%02'6eW2W3o"). Qed.

  Lemma dolen_S : forall k here f, dolen (S k) x s here f =
    (let f0 := fdrop f (code_bits here) in
     if code_op here =? 0 then
       FCont (fset_out (fset_ob f0 (arr_set (f_ob f0) (f_out f0) (wrap8 (code_val here)))) (f_out (fset_ob f0 (arr_set (f_ob f0) (f_out f0) (wrap8 (code_val here)))) + 1))
     else if negb (Z.land (code_op here) 16 =? 0) then
       let f1 := len_pre here f in
       dodist 4 x s (code_at s (is_distcode s) (Z.land (f_hold f1) (x_dmask x))) f1
     else if Z.land (code_op here) 64 =? 0 then
       dolen k x s (code_at s (is_lencode s) (code_val here + Z.land (f_hold f0) (zmask (code_op here)))) f0
     else if negb (Z.land (code_op here) 32 =? 0) then FBreak f0 TYPE None
     else FBreak f0 BAD (Some MSG_invalid_literal_length_code)).
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##-Oh01fh12f0h22f1h34hereh41kp;1p;2p;4p;3p;5g025Nj1NTg00@7j2MTg027[j1>Tg01Y@j23Tg00:Zj1LTg00S<j16Tg026Uj1?Tg02gKj1=Tg0179j4<Tg009Vj2;Tg00D6j14!s/$Tj25Tg00Q6j2:Tg02@8j1KTg00Hoj10Tg028`j21!tC$]j17Tg02_Bj2CTg00n3j12Tg02A<j1@Tg00T>j1ATg02hHj1BTg02BEj38Tg02CJj5DTg02iLj1ETg029>j1FTg02jTj5GTg00iPj1HTg02?4j39Tg02>Rj2ITg00<5j2JTg01GNg00=QR0g00<OR1g02DMR2f0R3f1R4#N'MP1g00LAR5P2f2R6#>R7g019`R8'3P0%L3%63%?6R9#=C<,;3R:%6:g00ITR:#4'5':#KP5P2%0:#0#0#0R:#4,17/38#71C64P1g01>7#2!s$%p,1xR1p,1sR6%@6%A3R4%B1'1586P3DDb2!st&R:#0!sp'f3P1P6%E6%F7,14,59!sT%G!sR$4:!t>'g02kV%H0593g02EQg02lX,I0593n010!s#$20000!s4Mb1'JW0W3W4o"). Qed.

  Lemma dolenG_S : forall k here f, dolenG x s ON (S k) here f =
    (let f0 := fdrop f (code_bits here) in
     if code_op here =? 0 then (0 <=? f_out f0) && (f_out f0 <? ON)
     else if negb (Z.land (code_op here) 16 =? 0) then
       let f1 := len_pre here f in
       dodistG x s ON 4 (code_at s (is_distcode s) (Z.land (f_hold f1) (x_dmask x))) f1
     else if Z.land (code_op here) 64 =? 0 then
       dolenG x s ON k (code_at s (is_lencode s) (code_val here + Z.land (f_hold f0) (zmask (code_op here)))) f0
     else true).
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##,$h01fh12f0h22f1h34hereh41kp;1p;2p;3p;6g025Nj1HTg00@7j2GTg027[j18Tg01Y@j23Tg00S<j1FTg00bJj2;Tg00Kdj2:Tg00_>j27Tg00Hoj10Tg00D6j14Tg028`j22!sn$]j16Tg02_Bj29Tg00n3j11Tg02A<j1ETg00T>j1=Tg02hHj1<Tg02BEj35Tg02I<j6>Tg02iLj1?Tg026Uj1@Tg029>j1A!tC$Tj2BTg02moj6CTg00<5j2DTg01GNg00=Qg00<OR0g00LAR1f0R2f1R3#H'GP0P1P1f2R4#8R5g019`R6'3%F2R7,;6p,2ONR8,:7'7P1P1g00IT#0!s$%R7#4,25/36#61943P0p,1xR0p,1sR3P8g01>7#1!s$%%E3%=2R9%<0'2553P2E>b2P1P1%07#0!sp'P0P3P8f3%?3%@4%A5,29'B!sV%Cg019@n010!s#$20000!s4?b1'DW0W3W4o"). Qed.

  Lemma dolen_rel : forall k here f ob', FR f ob' -> dolenG x s ON k here (fset_ob f ob') = true ->
    exists ob1, dolen k x s here (fset_ob f ob') = fsmap ob1 (dolen k x s here f) /\ FR (fsf (dolen k x s here f)) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "#$/Bp'0h03ob1h11Ch21fh31zh42f0h51bi001bh62f1h74__x1h81mh91nh:4hereh;1kh<3ob'h=2C0h>2C1h?1Hh@2HFhA7__arithhB4__ffhC8__varmaphD5__withE4__x2hF4__x3hG1ahH2AGhI3HF0hJ2IHhK1Lp%0p&0p;2p;6p;5p;1p;4p;3p;7p;8g00ZMj2JTg009Vj20Tg02moj6MTg02jTj53Tg02@8j1VTg00<5j2fTg014kj4gTg015Fj4rTg00n3j1^Tg025Nj1UTg00@7j2GTg027[j1@Tg00:Zj18Tg00S<j11Tg026Uj17Tg02gKj1PTg00D6j1l!s/$Tj26Tg00Hoj1_Tg02_Bj2>Tg02A<k10!sT$T>j19Tg02hHk10!t<$CJj5ITg02iLk10!sV$9>j1BTg028`j2?Tg00iPk10!ud$>Rk20!t,$I<j6qTg02o6k30[Tg003=j6cTg030?k306Tg02LZk305Tg02Mcj2oTg02QGj2nTg02SZj2ZTg00Kdj2bTg00_>k204!s0$\k30!sC$^cR0j2STg00bJj2m!s/$gj2YTg00cCk20!s0%cj2aTg00d?k20XTg02`Jj2|Tg02clj2{Tg0210j6kTg02YUj1yTg00Q6j2jTg00[Pj3`Tg00o;k10W!s0$Yk20!x7$nRj2wTg010:k30U!s0$ck301Tg011Lk20!tn$d_k10RTg0128k30QTg00e?k10O!s0$_j2vTg00f[k40MTg00g9k10!ye$gWk10ITg00hBj2u!v4$?k10F!s9$ej4dTg00j2k20E!s0$Uk70DTg00k9k20A!s0$[k20BTg00lGk30C!s0$fk40@!ta$Xk80?Tg013hk40HTg01J]j2~!x$$Yj6OTg031Jk20=Tg032Sk20KTg033]k30LTg034ik20<Tg0365k20;Tg037Ak60NTg00;[j3[Tg038Lk30:Tg039Zk303Tg01EEk409Tg016_k20TTg01Y@j2xTg0179k408!s9$]k10`Tg02BEj3sTg02?4k307!|L$`k20^Tg0188k70]!s0$\k80\Tg00LAR1f0R2g019@R33[p=2g02DMR4f4R5f3R6f2R7'Z3[f1R8#y/J2'Sp=Ag002BR900T2p=4A[478/S2p=QA[482p=ig019`R:,x2p=\g00=QR;P7P8P2H08,06p==1j82#Vp=51?82/x:$0`p=;1?829s67p=W!s>&p=F16!s;'Hg02kV>0782p=:g02EQ!s3&<1m:71b82+04p=N%98/?2,67p=Tf7R<f6R=f5R>P5As678P2EMp=D%U2,G8p=E!sU%p=CP<P=P!sL-qp=K1?8!sp%p%y8/J2p=hP!uD,p=L1m:2p=}1078/j2p=z1Z789[46/S2p>0220^;2p=]A[;82p=XP8g01:>S00g01:]R?P?g01;=R@P2g01;]K0]p=eP6Q00P?P?P@!t<%L0\p=tP;P5P6!s8%EOp=Rg01GNRAg00<ORB1J82RCp,1xRDp,1sREp,2ONRFP5P61078RGEM#2P=PDPEP>1056RHD3P!s8+P5D3RIPIP2DAX09#4[[^<9]2^:;S01X;A!sM$Fg01>7RIP6P!sv%9%VH1052#V1J523QX09P71067RJ#VRK/iK1J671f4KP8CgCrPI!t=&!tK%I!tK-KPK!tK+eW1X@CX<9X2BX:;Q01!tM%%^>!tI+4%U5RG,GJRKPBP1P4%@>RL#\RMP2%82RN%12RO%7>RP#PC=RQ%1Qg00ITRQ#lRR'6'5RS!s^$_QS02#_#_#_RT#lRU,;LRV1>>HRWPB%^I#^S03#^S04#^RX!tY$E&0PERY%92RZ&0GDR[CWR\P2DIS05b6!s~%TRT#_#lR],FLR^P<!s`'>ER_PP%BLR`,?ZCHRaP2D3!sZ$lTRT,;L&00;RL,:2Rbg02lX-0_;Rc,<2Rdn010!s#$20000!s41Re!sD?b4P8P2f8Rf#^!tY$=P>D3RgPg!w?+X24P41G6G!vq%PMP!vA$PV1>>5RSPBQ!uT$!t5B10>5%U=Re'GR!sp&%@<Rg#\S06P2PNPO%7<RN!w^$h%1h/6R'5S07P1P41;gURh10=>,><!t?'1P41Fg]Rif9Rj!ve%P_PN%BgRk!va%Z!va'1;gTPbP!vF@S08!u8AS09P2P8P8!v80!zD+=S0:P5PJEM%22X51P2P!zC%1PMANOOFRO!s3$VPWPB!s[%PXP\P2EqR\!uE$1P!wI%FP<PaP2EMP3!t`?!tn3RaB0[=5JEc%2aPBPWP1P1%@=RW#\Ra%1GRK?NKFP1P11;WURKP\!s2$FW]R\!tG&fPEP_%7=Rd%BWRW7TGPGGD!tVO#2X2BP210S6RSB06>56Ec!u|%1EH>RH#1RM?NMF!v'&!v#'EPY1CS[PSGK!v%2EP_ATPH`PH!tXSPBPGP1P1Q06P!wC%h!t>0><=RO/0>RG#9RH/?[PG!tL&i!sN&jPZ!wOS!uw'G>eS0;/05RZB05>5e!u}&a%1ZRa?Na!ux%K!t`1=>/05RK/C[PK!tZ&!wb0ATdZWPZ!v$T;PH!x}%fRH#\RZ1E<fRW/0=Rd#1R\?N\FR!x}%;HUR!tc1?2[1>f<Ra/0=Re!td%1FH]R`!sM%f:RP!yN%fR^%9dRS%BHRH3pPd!yRT3;P2%9ORV1oO>!vP%Q061E=</0>RM#1Rb?NbF!x;6?V!x,7!vQ$NMkPM!vQVS!vQ%jRS#\RM1EfjRk/0<RN#1Ri?Ni!|Z&SURG!x41jfRV/C[10V<GKRV!vO%S]Rb!vO&;Rg!vO%jRl%BSRS7p2PN!vKZWRm1oW=!yu&Z!~4%!yn2Ca[P!x$&P!w|&P!wz$Ap^mH!wnUP;Pi!v;%PRi#\RdAN22!v,&iU!v'1PjRm!|n&10mfR^!yX'i]!v,&<R`!v,%PRe%UPRa,GjRK#9R\%Bi3p10KfRi!v<Y1kRZ1nk<!v<&MANZZ!yT%GP!w^$P!wZ&P!wX$ATlkS!wPUPBP^!#:p$`RN#\RS10gP%U`Rl'GRk%8k%1k%7`Rb#PRVC=RG%1G/6R'5!#:;$NURGP!#?&%PY%98RZP[CWP8DI!sG$FN]RMf>RW!#;+'b%BNRn,CkCHPk!#;&&NTRN1:kL1<kc!u4M!s41P1P4PS1GglRl%8l%1lRkPVC=Ro%1o!u%+P!t}-1>`gRp#9P[CWRqPp!u&%PMP!t|-1ClnCHRrPl!tz%PN1:lL1<l!tvNRs!s62t,Z2Ru1ht2Rt3Q!#=#%BPB!zX$4PSP8%88Rv%18Rw!u9$x%1x!u990pP!u9'!u7:?ZnCHP8!u5,8L1<8!w,\?Qut!u$+H!w;&0lP!w;$RH%1l!u$$Z%1Z!u$$RZ!u&3P8!t|>!w5$!w3CRN!t~W3;P\!v~&!tb1!xi$!tv&!vZ28!t\'!t@Z%1KRn!tC&lPHP8!v;$b%1b!x=/!tI1r!t?E!uw3!tA1iS0<!tB-!{l%H168RRZ'5P!sb>RtPnPtP!u$&16kRRt,5H!sY3P2!sG&5oZP!{C3ZPZ!#E=+3;P9Pf!t[+8!t[%/5t!sy4!sw't!sw4s,Z2Ro1hs2Rs!|<'G9PB%PeRe9LfnRV,0K!sg'8!t%4?Qos!zp+dP1!s$&2%}kRd1bkFRk+04!#6X%!#8N&qPpEq!s:$M!s:&WPrPl!#B/R!td$7f=Rl/EWRrP`%1rRM%7WRp#PRqC=16MRRs!xx%%@WRo/;URN!~?->WlRt!~?%RS10t`S0=!#6[&o]RZf@RH!zp+p%Bo,CrCHS0>10r`Rp!#6`&oTRo1:pL1<p!~Y\!xe&7Pr%8rPMPqC=/5s!}_%!u$&SPt!~5&ZP!te$Q0>Pr!~+&o1:rL1<r!tO\RrPr!yr+]1P21EPgRr#1Ro?NoF#2B0Zdk2%2d%2k'SP01E`lRk#1Rd#}#21bdF#2f?Rd,EWRoPl%1oRN%7dS0?#PRsC=16NRRq'5P2Po%8oPNPsC=/5qRqPq!tG+P2%}N#2%UHRN,GdRq#1/bF#2P01m82#21Y78[Rs1Y821m78#2RM[1Y67\M20Y82P8n20!uM'1!uN$000X8;X9;Ps^8;^9;P2P:fARsfBRM'ERu#1RbP7O31Y:bP01b!t5$a78[Rb1a821b!t5$\[1a67\\20X!t5Bb!t5'fCRbfDR\'E#1RxPFP6O31axFfERx,E\PBPxP2P\fFRy#URz,|x1{xzPbEk1J2\P9%17RzfH#7#PR{5LyRy,0716zRR|'5P2%87?Lz{=z7|S0@#VR|%y|R{/J2H02X09fGS0A#7#PS0B9LxwRzPB16wRR},j8/0zR~%V2PyP|1J{yH02X2B%V~P8PvPwQ0BC=/5}R~,ZzR{'i1h~zS0B1f4{P0A`wvx%]v/XFQ0@/JyP2%16%86Q0A3`%85#]/XF%1>Ry/6RRv%8=S0A%1=RxfL!uE$w3LS0@16xRRR5z=#8R0fJ?LxwRw5`2%]0/XF'SX3;P9%8>R0fK!u|%7LyR~,0>R|#8S0CA`R2w%]2!sT%G9S0DP9P~Q0D%]0S0DQ0@=`Rw1X2!st%fIRw?Ly{RR9`v~Q0D/XFPyP0PwPyP{P8g01<=Rw&0WQ-0V;Q04,w;60U;Q03,w;1w;I601;601;g01>V+0S&0RwS0340Q&0OwS04P;1v;7P81v;6H0M&0J;S0D&0I;RwP;Q02,u;S02g01?B&0FQ!s5$@Cd,ew&00?RIPwP;1u;QRQg01<iS0EQ!sF&P!sB$20E;:g01=PS0@PQ!s@$S0FPIPw!#aF'Q0FP;PQQ0EQ02!sH$K0DCtCtCt20Aw@R@P2P71f1320B27#2dB0C;:8H0@R?bBbCbDX7;XE;XF;1X871a861Y:71Y:61a65'S[[[^7;^E;^F;P2PFQ0A#]PxP8P<PjO6bAQ03Q041v;8Q0D!t[%!t|'P@P!t3,1Y22^7;P2PxO1bAL0?P2Cg%]~P;P0PyP{H0HDRQ0C1~>~EO1j|vR~#820=|vEO%1~20K|vDR1J~ReWKWHP8P2O2!}W0!s/&Q0BeCgAz8z}B0L8z}EOCrbIb4b>b?b=b?W>W=!se=b1W1!#LL$gR}/;!#L>1gPRU/C[10Uj!#L8&}!#L8%Pl!#L6$g%B}7Tr10rj!#JiB#2!#WJ$!s$$2!t8+SQ0=!#<%%Z!s;&HQ0>Pp!#<&B!#;t&!#;C-Hd!#Ho'G10pW!#9S$%@HRr/F]R}!#=4%!u1$H%Br,CqCHRU10qWRz!#;B&rTRr1:zL1<zc!#;4U!t]%G!#F/'!tC'UPq!t0%Pr1:qL1<q!t+NR}P}!#:i/!wp1l`RY!wp$YgGK#2PXPSPtP`PlPtP`20<Wl20;WlPgEkP2J0N!xd'lR`/F!xA'd!v6%l%B`7Tk10kg!xA5#2PZ!x34MPUPz!wu5!wg+\!w;,M%@MRz#B,CuCHRZ10uHR!#O='zTRz1:kLRT1<kcRk!w5H!t'%ZPu!v{&z1:uLRz1<ucRu!vq@!#EP-!vq-sPEP_Q0?%@d#B7To10olGD#2PsPUPqPWPdPqPW1|dN1{dNPlEkP2O5W1A[133Pr!v:&4P81EMbRb/0sRM/:L1<Mc!u9881:bL1<b!sD2RbPb!#?&,P9PTP2PzPz!s;&Pd%UsRs,GHRz/0dRT/:L1:zLRL,ZdRb'i1hLdRL1f4bPHPzPd1|Hs1{HsPWEkRWPLeCgCrP9PkP2PuPu!s}+1<Tc1<zcRz,ZdRc'i1hzdRz1f4cPWPz!s]$n011!ty,b5W1!s8&1!s8$1P8O1!s<H1!s<'10iVB0:KfVEO%8iRV1~KfEO%8K?LneR8,0K#11nK8DRQ0<1nKfR8DRALVneRV,0i#11niV!sC$P8DR%9i1oKfDR%9^1omfDR10jfRm/GaB05jfaEO1>PmB06PjfEOb1!s$'Q09P2Q0;!#l#$Q06Q!#k_$PhPO!#kV%Q!#j^BROPO!x%+eb1Q0:!yr$5P6D3B03=56EO!s;,J!s;&JEO!#rX0WJX;AP2H09W;o"). Qed.

  Lemma fast_trip_rel : forall f ob', FR f ob' -> fast_tripG x s ON (fset_ob f ob') = true ->
    exists ob1, fast_trip x s (fset_ob f ob') = fsmap ob1 (fast_trip x s f) /\ FR (fsf (fast_trip x s f)) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##0=h01Ch11fh23ob1h31zh42HFh53ob'p;2p;4p;1p;5p;3p;6g00ZMj26Tg009Vj22Tg03:bj4CTg00J9j24Tg00n3j17Tg02iLj1JTg00T>j11Tg03;mj1ATg02jTj55Tg02SZj2:Tg00;[j38Tg02YUj1=Tg00^cj2<Tg016_j2;Tg02moj69Tg02[bj2KTg003=j6@Tg02Mcj2ITg02b`j1HTg02f@j1ETg0210j6BTg03=1j6D!s\$Yj6?Tg03>;j3>Tg028`j2FTg02BEj3GTg00LAf0R0g019@38p=3f3R1f2R2f1R3/F03Gp=0g00<OR4g002BR51630p,1xR6p,1sR7p,2ONR81223CC#3P41461/22R9g02DMR:g01>7#!s$&R;P6P7P7%J7R<%13%A6R=C0P3D5P!sA&P<f5R>,46R?#1P=C0R@P?D5RA,:038%=A/60'<X25,;5X14P41212,46RA!sf$8P;P7P<%10P=C0P0E9#3X14P0P91K12R2E@!sN19!sN$9E9#3g00=QR9f4R4,46RB#1RC!te,P3P=C0f6,46R3/2>!u%/%1!sC$P3D5R3,:058:%=3!tx/39P912B1R3#1RD!tQ/P!tx$12?4!tz$39P0PC1IB1RB!tz1PC!t2%E9#3P;P@P?P4P>P?P4%H>%E>P1EBP0EDb0PDPBE?b0PAP2E?12419>67A>674R4!tm'4!tm-eW0W4W5W1o"). Qed.

  (* [comment removed for export] *)
  Definition floop_step (f : ffs) : ffs + (ffs * option (Z * option Z)) :=
    match fast_trip x s f with
    | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f' else inr (f', None)
    | FBreak f' mode msg => inr (f', Some (mode, msg))
    end.
  Definition floop_n (n : nat) (f : ffs) : ffs * option (Z * option Z) :=
    match iterK_nat n floop_step f with inl f' => (f', None) | inr b => b end.

  Lemma floop_n_S : forall n f, floop_n (S n) f =
    match fast_trip x s f with
    | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then floop_n n f' else (f', None)
    | FBreak f' mode msg => (f', Some (mode, msg))
    end.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##5Zp'0h02f'i002f'h11bi011bh21fi021fh32f0h44modei03!s-$h53msgi043msgh61ni052a'i061xp;3p;1p;2p;4p;5g03>;j3ETg03?Aj19Tg01?ij26!s8$cR0j2;Tg00R;j1DTg03@Bj1ATg00Kdj27Tg00S<j1>Tg03AEj1=Tg00_>j2<Tg03BGj35Tg00iPj1:Tg01Dej42!sA$fj33Tg02>Rj2CTg00;[j31Tg00<5j24Tg03CER1j1@Tg00n3j1?Tg03DPj28Tg004Tj5B!sU$OR2f2R3f1R4P1f0R1DBp=0g01GNp,1xR5p,1s;E1R6g02DMR7P7g00=QR8%98R9'6R:#9R;,62R<P0P2P<P!s-&1;2<R=P7P=P1g00LAR>P=%D1%A5'7%>1%=5'7'<R5A52<1P2P;P1%::R?C2R@932<n010!s#$20000!sG$3P8P9P4P1C2,C:C2R:!sO&10600021010030100103104f4=0<1RAA32<1RBn20!sQ0510101P@P1!s@30!s@%7P<P1P>P<P5!uS+A!sV>@!u&2:!ti=31P1P5P>P>!vU1P=P>P=P1A52<3!uk&?C2RA!v15f7=0<1P!uMU>!uM$!tE&f6=0<3!sT>A!tD151!sc/5=0<4!sc=,4<!u:$4P?C2,4!wq%1!sq'b1X02P1O114<:X59X48X02P3P4P1O3!sR$20102111023!s0$!vZ$b3!vR3%@1A0<31R=P!xTY6!xT2=!xTiR=51<e!s|'%?4R!zP$!t'==1<=e184!td0183!tDP51<eX22W6o"). Qed.

  Lemma floop_rel : forall n f ob', FR f ob' -> fast_loopN x s ON n (fset_ob f ob') = true ->
    exists ob1, floop_n n (fset_ob f ob') = (fset_ob (fst (floop_n n f)) ob1, snd (floop_n n f)) /\ FR (fst (floop_n n f)) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##U\p'0h03ob1h11Ch21fi001fh32E1h43HF1h51zh61nh73ob'h82HFh92f'i012f'h:1ph;2C0h<1Hh=2IHh>1bi021bh?1eh@2f0i032f0hA4modei04!s-$hB3msgi05!s,%61xp;2p;5p;1p;3p;4p;6g00ZMj21Tg009Vj26Tg03EXj54Tg03?Aj1WTg01?ij2VTg03DPj20Tg00;[j3=Tg00<5j2QTg014kj4RTg015Fj4OTg00n3j1ITg03:bj4PTg03>;j35Tg00R;j1BTg03@Bj1]Tg00Kdj2>Tg00S<j1ATg03AEj1\Tg00_\j3[Tg00^cR0j2FTg00iPj1ZTg01Dej4@Tg02>Rj2NTg03Fcj4YTg02YUj1HTg02SZj2?Tg003=j6KTg02@8j1JTg03H1j2XTg02QGj2b!sJ$Yj6CTg02?4j3GTg03I9j2STg01EEj4aTg0047j3`!s8$fj3TTg016_R1j2_!t}$>j2^Tg00LAR2f0R3g019@R43=p=2g00<OR5f1R6;`3p=3f7R7f6R8P5f5R9f4R:f3R;'6f2R<=T56C@3=/F3p=9g002BR=/_3p=8P5P:16;<AT563C@p=E1>63,^<p=;166395;<p=:P5P<P6P!sH$7g02DMR>1?637=<p=<1163,F<p=M%H6/13p=DP5P;16<!sY&LA=;<6!tM$Ug01GNR?1163R@p,1xRAp,1sRBp,2ONRC!s^%RDD4#2g00=QRE%WERF'VRG#WRH,V5RI16:;RJ,09PH109:RK,3HRLP3PHPK11L3G9X0=#8[[^7=^25RLX6?PAPBPCg01>7RKP!t-$P=PI10KJPH10K:RM,3HRN!sl$M11N!sl%P<16;<RN,0K!sM$;!t;%MP<PHPKDERK5=I11M<1QIKP6CRCOW1X8@X7=X25!tC%%I:!t?&!s5$PNCPRDP>P2A5ABNP2P2%B3%]ARN'>%A3%\ARK3;RM!sU&8P3D4P4n010!s#$20000!s6$10600021010130103104105RO;[3%2D%2O'FP0!sm&JCP#2!tD'JP2P2P!t0'7!t0S#2PIf8RJ#IRO1689RD'0PH10O8RO,3HRP!vd$O11P!wR'P3!t:&D!tU'!s6$7P8C:!tZ/f:RD!t\WP>PI16J7RP95ABP2PIPMf;RO/03%ZGRQ97H3RR!sz1RSPEPF!{?%,NG97H<RT!t561!t5%PIP6PHf<RU#I/0DRV,3HRW!u`$V11W!u`'X:I!t]%!w-%SP!syA>PI!up$Df9RSC:RW!u2&=RV/03P!u%2!ss@H13H6RX!t`$611X!t`/JP7P8P6CY!t;$SPJC:A5ABSRX7<3%HX;M3!wn%1P=A5ABDR19<W3%H1!s@%!tx-OPD!wz$IPMf>R1!tt6RW!tvA!v<'OP!sO@RW,3H!uF&W!uF-!yb&UPO!u;%U!u;-!{U&VPU!sB%VR07<61D06!u8,f?R0P1C:RX!u<&BRW!u<7Y!u<I0RZP!sQ@RY,3HR[!u>$Y11[!u>,A<X;Zf@RZ95AB/D:P>fARX95AB,?9R[!u%&6!tu&FRY!tu7\!tuEfC!{|$!sP@R\,3HR]!tt$\11]!yT+2>P>!vs$XPZC:R]!}s$3!}k0ER\!}kUX2>PSP[P6EK!sy$[!sy0DR[!syUA5ABWP>!s$$21?J!tt1G!swU!s`$\P[C:?<S61D<D!wZ%1?U!{i'KR[!w\7^!w\EP:P!sL@R^,3HR_!wX$^11_!wX']4]3]1P3P>P2%J3,?S!u]0H!u]ZYP\C:%J67<D%J</DOPE%B;ROPIP2PI1>6N1691R\#A;;KfLRY/0\A7H\Q!t82HP2PI%B9/>NR_%A9;;KR^10Y9A7H9!sS2R`,3HRa!uY$`11a!z3+5EPE16;URa#BR`P2P21>3N16:VRb#ARc;;K!ue%P[PbD4Rb!ug3#2X5EP<PO1X;URUEK!sj%ON%Aa!sc+fJROPa!vL5#2PE%A:Ra!ur%%B8/>NRd?;6KfMRe1680Rf'0A7Hf!ut9A8=;dK10e8A7H8!uk3d,3HRg!uk$d11g!uk0PcP2P2A;_3!uW'YP\!tp7X5EP3Pa1b:VR\!uU%%B:/>N?;aKRaP!v06P^!y?$2!}v$!uw%N167ZR^!uy8!ur$P<fPRb16SWRW!uh$W!uh8P<10bSA7HS!uc3S!#;m+S!#;m,!{#$!uW%ePfD4#2PeP7PZP:P3O4W1A=244P=PIPHPJPXPQCLPHA7HJQRe,3HRf!sx$e11f!sx%PZA7H^Q!sJ$7QR7,3HR^PZPHP7DER75=I11^Z1QI7P:!#C+$!{w$2!tv&1P6O1b>b1PcP\ECb1P`PUEC!~L%%J:,?V!~N%10Y!#=+Q!s^$a10[:A7H:!v=3Q!#8j+Q!#8j,eW4W3W1X95P3O1P>P2AG<63!tU%!~J+PY!~JZOfIC:AG;<67<1AG:;</D0!w4&8PXPEPFP9P:C@,NGR0!wA&80R0,3HR1!t|$0DER01113R1CU!wG$PHP9PZ!sb$:P;!sb%G!sb&9GRG,3HRO!sM$GDERG!wY$OZ1QIGP3CRCO!w3%AG89:,?X!w5'b!w5Q0P!t]%!va,BFXAEX9!#L2%O3!sc$001021110031100!sc&6P;P<O3b@b1P]P6ECW4W3!s\$2n20!tS%1012!t\&W<X0=!sE7!tk%b?%IDR]/0J1SDJEC10]P1SDPECW1W;!s^20!s},b1!#Ja,X=LX6?P3CaW6o"). Qed.
End FastRel.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma ffx_of'_ob : forall s c ob r, ffx_of' s (icset_outbuf c ob) r = ffx_of' s c r.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) [] "##,yp'0h02obh11rh21ch38ic_adleri00!s2+h4;ic_avail_ini01!s5/h5<!s4+outi02!s60h6<ic_data_typei03!s60h78ic_inputi04!s2+h86ic_msgi05!s0&h9:ic_next!tR$6!s4-h:;!s3'!tP$7!s5/h;9ic_outbufi08!s3,h<;ic_tota!uL%9!s5/h=<!s4+!sz$:!s60h>1si0;1ip;2p;3p;;g03JCj24Tg03KMj30Tg00;[j32Tg03LUl;1Tg00<5j23Tg03MZg03NgR0P0g002BR0g03OlR1g03Q1R2f4R3f2R4f1R5'4f0R630A034632]1]0P6g00=QR7fIf<f;f:R8f9R9f8R:f7R;f6R<f5R=P3f3R>P4M;1;06,32X11X00X87X67X37X=7X<7X57X:7X;0X47W9X70P8P9P:P;P<P=P3P>P4P5P6O;n0110;0001;010410610110810710210910:100103105W2W>o"). Qed.
Lemma ff0_of'_ob : forall s c ob, ff0_of' s (icset_outbuf c ob) = fset_ob (ff0_of' s c) ob.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) [] "##,tp'0h02obh11ch28ic_adleri00!s2+h3;ic_avail_ini01!s5/h4<!s4+outi02!s60h5<ic_data_typei03!s60h68ic_inputi04!s2+h76ic_msgi05!s0&h8:ic_next!tR$6!s4-h9;!s3'!tP$7!s5/h:9ic_outbufi08!s3,h;;ic_tota!uL%9!s5/h<<!s4+!sz$:!s60h=1si0;1ip;2p;3p;;g03JCj25Tg03R3j20Tg009Vj21Tg00;[j32Tg03LUl;4Tg00<5j23Tg03MZg03NgR0P0g002BR0g00<OR1f3R2f1R3f0R4'5'01023/1432]0P4g00=QR5fHf;f:R6f9R7f8R8f7R9f6R:f5R;f4R<P2f2R=P3M;4'0/14,31X00X75X55X25X<5X;5X45X95X:0X35W8X60P6P7P8P9P:P;P<P2P=P3P4O;n0110;0001;010410610110810710210910:100103105W1W=o"). Qed.
Lemma ffuel_ob : forall c ob, ffuel (icset_outbuf c ob) = ffuel c.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) [] "##,Xp'0h02obh11ch28ic_adleri00!s2+h3;ic_avail_ini01!s5/h4<!s4+outi02!s60h5<ic_data_typei03!s60h68ic_inputi04!s2+h76ic_msgi05!s0&h8:ic_next!tR$6!s4-h9;!s3'!tP$7!s5/h:9ic_outbufi08!s3,h;;ic_tota!uL%9!s5/h<<!s4+!sz$:!s62;1ip;2p;1p;3p;;g03JCj24Tg03S;j10Tg00;[j32Tg03LUl;1Tg00<5j23Tg03NgR0P0g002BR0g01GNR1f1R2f0R3'4#0%0232]0P3g00=QR4f;f:R5f9R6f8R7f7R8f6R9f5R:f4R;f3R<f2R=P2M;1#0,31X00X74X54X24X<4X;4X44X94X:0X34W8X60P5P6P7P8P9P:P;P<P=P2P3O;n0110;0001;010410610110810710210910:100103105W1o"). Qed.

(* [comment removed for export] *)
Definition ifast_fin (s : inflate_state) (c : icall) (r : iregs) (fm : ffs * option (Z * option Z)) : iw :=
  let x := ffx_of' s c r in
  let '(f, mm) := fm in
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

Lemma inflate_fast_floop : forall s c r,
  inflate_fast (mkW s c r) = ifast_fin s c r (floop_n (ffx_of' s c r) s (ffuel c) (ff0_of' s c)).
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) [] "##RHp'0h01fi001fh11ci011ch21pi021ph31rh41si031si042a'i051bi062f'i072fmi082mmi094modei0:3msgi0;1oi0<1xp&0p;1p;2p;;p;3p;4p;5p;6p;9g03?AR0j1nTg01?iR1j2ZTg00Hoj16Tg00D6j1PTg03TAj1WTg03UJj2d!s/$gj15!sJ$Tj2CTg00K?j1]Tg01M1j1lTg03?cR2j2tTg03W1j1BTg03X7j1TTg03Y?j14Tg03ZHj1=Tg03[Nj1>Tg03\Tj1<Tg03]Zj1:Tg03^aj19Tg03_fl;ATg03>;j3\Tg00R;j1KTg03@Bj1J!tW$dj20Tg00S<j1VTg03AEj1ITg00_>j2[Tg03BGj3sTg00iPj1rTg01Dej4U!sA$fj3kTg02>Rj2qTg03`hj1YTg03amj1XTg024Hj1pTg03c2j1jTg004Tj5oTg00UAj13Tg00A9j2h!s/$Yj28Tg03d9j2gTg03e=j2f!s/$]j2cTg00T>j1MTg029>j1STg028`j2bTg03fcj2aTg03gij2NTg00:Zj1`Tg03i0j2_Tg03j7j3HTg00;[j3^Tg00<5k20!vQ$k9j6mTg005Uk608Tg003Yk607Tg03l6j1RTg03m7j1OTg03n8j1QTg03o9k106Tg03KMk305Tg03S;k103Tg03R3k202Tg03DPk401Tg040Bj4{Tg00B6j1LTg041Lj1zTg042Pj1yTg043Xj1|Tg00?5l9}Tg044aj2xTg045hj2~Tg03JCk200Tg046oj2wTg048:j2vTg049Fk204Tg04:Rj2uTf2R3f1R4f0R5'8#L'Cp=7%z4/85#L,83p=?%y5#Sp=@%|!s-$;%T3%W!sG%'Cp=Df5R6f4R7f3R8P3g019`R9P9P9P4P5M9}p=i1845#Lp=e1x34/~5p=G1845,C3p=2!s0$83p=120067/w8/v3%L4+04%L5'up=Fg03MZR:g03NgR;P4P5CUp=Eg03Olg00<OR<g00=QR=%n=R>'ZR?#nR@'ZRAP2P<PAPAP<PAg00ITRB#6RC#6#6RD#PRE%W4'd%54'C%]C!s?%!s$$PRF'CRG#lg02DMRH1t<ARI%B3%T3RJ%W3RK%PCRC37%43RL%53RM7?4%6D!sg&]#PRD97LM%=8%>8%<8%:8%@8%;8%98M;A?\85g00LARNPI%K5RO%B8AD88C%48RP%58RQ7?3A7PQD%=7%>7%<7%:7%@7%;7%97M;ARQ#JRP'0%V5RR%IQRS'0'[As<A5RTP<P@P5%r?CURU9k<ARVn010!s#$20000!sG$3P=P>!vr%,q?C!sO%Wn0110<0002101063010610910:X0<RX%T4%44%Y3%X3%p9R9%j4EiRYDoRZPUP5n20!sg0410105g04;_R[P1!tG$[P5P1P:P;P[P0P?1Z:;R\!s:$=P>P\P5P0P=P\P5f9R]%K6%36%]B#PRB'hR^'8,g6R_%3_1f^B'e'cR^%M^%3^#S'b'aR^#MR_%3^R`3G/N3f8Ra%`^Rb%K^Rc%V^R^PNP=%BaADaaC%4aRdf7Re%5aRf3?A7dfD%=]%>]%<]%:]%@]%;]%9]M;AR]#JRf,0cA2CfcA1Ccf!vw-101!t$$I]R],0^A2D]^A1D^]!sJ1EF/_5'E%K7%37/hBR]'8,g7Rf%3f1f]!uI%]%M]%3]!uI&]#MRf%3]Rd5Ga/N4Pe%`]Rg%K]Rh%V]R]!uH%eADeeC%4eRif6Rj%5eRk3?A7ikD%=a%>a%<a%:a%@a%;a%9aM;ARk#JRi,0hA2CihA1Chi!uH7kRk,0]A2Dk]A1D]k!uH3'En10110;!xf$110:01!xy&2000121!yZ$;%K4%34/hBRl'8,g4Rm%3m1fl!uk%l%Ml%3l!uk&l#MRB%3lRm5G6P7%`lRn%KlRo%VlRl!uh%7AD77C%47Rp%57Rq7?8A7pqD%=6%>6%<6%:6%@6%;6%96M;ARq#JRp,0oA2CpoA1Cop!ue7qRq,0lA2DqlA1Dlq!ue;8!ue'201AH456!{e-120103101Rr!s<01100108!{r+!#4V,1dEK/CM/CF#lPHPIA\Q75PNPI10Op10Rq'[PTP!~&3!}iAPJPL%Y8%X8P9%j3EiDo!}^76!}^$P!ty'7!ty/3^X2A!t~4Z!sm>!~<-P!~88AGa_`/N3PePbPcP!}H$10ciA2Ci!|f$!zD610^kA2Dk!|b$k!|b8AGefd/N4PjPgPhP!{}&jADjjC%4jRk%5jRi7?6A7kiD%=e%>e%<e%:e%@e%;e%9eM;ARi#JRk!{z%k!{z$k!y;7iRi!{z%i!{z$i!{z[AG7BmP8PnPoP!{=$10oPA2CP!z^$P!v#7lSA2DS!zZ$S!zZK7!zZ7!x]7RS-09[!xT$GPXPUX0<RUPYEm!s9,PYJ08J07!y'+<PAAH345RA#RR@#W,dE%5@'C/CF!{/$H834RH#RRF#BADFFC%4FRE%OH%5FRF3?A7EFD%QHRH#=%>H%<H%:H%@H%;H%9HM;A?\H!{p$AH783R8#RRI#BADIIC%4IRH%O8%5I!sp%HFD%Q8R8#=!#<l7RF#JRH,0O%IFRF,0R!|cD1!|c5U%T@%4@%QARU#Y%XUP9%j@EiEm!{bFHaejRa#QR\?G!{l$%RaR`!{o,%B`AD``C%4`Rb%Oa%5`R`3?A7b`D%=\%>\%<\%:\%@\%;\%9\M;AR\#JR`!#:8$`!|P$`!zr7\R\!#:8$\!|T$\!|T9Hej6Re!to%!|^$%ReRd!|a/dADddC%4dRg%Oe%5dRd3?A7gd!toAd!|c%d!|c$d!to<]A2D\!|c$\!|c]8BmPI!|c0HA2CH!|c$H!|c8FA2DF!|c$F!|cIj67#O9H45!|i>!#8C/=^[Se&06AP3P4P5B05345P3&03420234H01C{5^[eW3X1;X4:o"). Qed.

(* [comment removed for export] *)
Definition ceq (c c' : icall) : Prop :=
  c' = icset_outbuf c (ic_outbuf c') /\ agree_below (ic_next_out c) (ic_outbuf c) (ic_outbuf c').


Theorem inflate_fast_rel : forall s c c' r,
  ceq c c' -> ffG (mkW s c' r) = true ->
  w_s (inflate_fast (mkW s c' r)) = w_s (inflate_fast (mkW s c r))
  /\ w_r (inflate_fast (mkW s c' r)) = w_r (inflate_fast (mkW s c r))
  /\ ceq (w_c (inflate_fast (mkW s c r))) (w_c (inflate_fast (mkW s c' r)))
  /\ arr_len (ic_outbuf (w_c (inflate_fast (mkW s c r)))) = arr_len (ic_outbuf c).
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) [] "#$fZp'0h01Ch12E1h22AGh32L1h41fi001fh53AG1h61Hh72HFh82c'h91ii011ih:8ic_adleri02!s2+h;;ic_avail_ini03!s5/h<<!s4+outi04!s60h=<ic_data_typei05!s60h>8ic_inputi06!s2+h?6ic_msgi07!s0&h@:ic_next!tR$8!s4-hA;!s3'!tP$9!s5/hB9ic_outbufi0:!s3,hC;ic_tota!uL%;!s5/hD<!s4+!sz$<!s60hE3ob1hF1pi0=1phG1nhH2EchI1ahJ1ci0>1chK1ehL5fbitshM5fdisthN5ffromhO5fholdhP3finhQ4flenhR3fobhS3fophT4fouthU2mmi0?2mmhV4modei0@!s-$hW3!v>$A3msghX1oi0B1ohY3ob'hZ1rh[1si0C1sh\1zi0D1zi0E6f_bitsi0F6f_disti0G6f_fromi0H6f_holdi0I4f!v1$J5f_leni0K4f_obi0L4f_opi0M5f!v5%N1xp%0p&0p;2p;1p;3p;6p;4p;;p;8p;9p;5g04<ak208Tg03c2j14Tg03j7j3CTg04=ek106Tg03o9j1nTg03l6j17Tg03JCj25Tg003=j6uTg03KMj33Tg03S;j1!sx$R3j2;Tg04>ik40ATg04@4k30LTg04A?k20JTg009Vj29Tg04BHk20[Tg03n8j1lTg03m7j1kTg00:Zj1BTg03Y?j1wTg00[Pj3ZTg03LUl;LTg00<5k20TTg014kj4zTg00ZMj3gTg00bgk20bTg00cck20aTg00^cR0j2@Tg00F5k30PTg04CVk30`Tg04D1k80_Tg03?AR1k10OTg01?iR2k20!tZ$DPj4UTg016_R3k20^Tg040Bj4^Tg00K?k10?Tg00D6k10>Tg00R;j1<Tg00S<j1:Tg03@Bj1N!sU$dj22Tg00Hoj1mTg03AEj1QTg00B6j16Tg00?5l9ITg00A9j2bTg03e=j2aTg03gik20!sf$AYj2MTg044aj2oTg02>Rj2xTg01Dej4STg03i0k207Tg00iPk10G!x8$Yj6eTg04E;k30FTg00;[j3DTg015`j2hTg03EXk50WTg0047k30VTg01Efk30DTg00UAj1}Tg03d9k20U!to$]k20dTg00T>k10CTg029>k10STg028`k20RTg03fck20c!vL$Tk20!u7$6oj2~Tg048:j2{Tg049Fj2yTg04:Rj2|Tg045hk209Tg03NgR4f2R5f1R6f0R7'53Dp>0K%w5?Z67p>0Eg00LAR8g019@R97D7p>04g00=QR:/h7p=Kf3R;%75+08%46,h:=D:7'@p=fg03MZR<f4R=#l%l;3Dg03OlR>%k5%k63D/@!sO$H%47,h:p=EP=P;P5P6P7I0W=D89p=O1;56/97p=Ff6R9f5R?!sL,CUC^p=T208;51h:6!tI&>0Z%k69D>5/@7p>0Y%l69D<!s4&X%l==D<;%k5=D>6!tS&r!u3,p>0I%76-08!sX$=v%:!v,%=`!t3'p=RAD:!v@$Qg00<OR@@0V67p=GP@P=19;5B0D@67CSp=_!u#'CU=D?7p>05!s8%1967CUp>0N!sS%p>0]P@!uQ&S9D=;p>0\A3?=!uf+p>031h:6!vQ%5D:p=Wf7RAA39?=P;%8!t5$;D7p=!sq-p=t%}6/b7p==%<6/M7-0U5p=>%}51a67'M#6-0d;p=A&0C6%}7$0S+0R-0c5p=?1M67-0M5p=11M67,M5p=0%B?,59/~=/{;%65'y%66'|0077p=cP<P4&0C;,o=%}5+09002!tX&J%B=,5?/~;/{5%66'y%67'|p=V159?/5=!s@%/y6/|7p=Y!sq&5,o;%}6+09!sm%d15?=9D49%w;?Z56'@!wr$XP@P;195!t;&[P!v3,!wB&<1M67#6p=j&0S7-0R6p=i1o560097p>0;!sF%!uf%PP<P4P5207!x9%s209560027p>0115=;/~5/{6/y7p=q!sS%1|!sR%p1~=!u@->00!sF$!th%>0HAD<!xa$:AD>!s/$=AD4!s/$@P=P;20T!u<$zp=\20856P0%45RB:0K5;%4;>0E;BAC?;5$06$04AC9=;#nRCAC9?;#nRDPCPD%7D!s/&4?RD#KS00CfDH[P7%4=RC:0K=?%49>0E9Df8RD?C9?!sv%P4%4A,5DREf:RF?C7ARG#nRHf9RI=CFA#nRJPHPJ%7J!s/&EICfDHX84P4PA&06G$04X84P7PEP5EuACIE9!t&%%4Dg002BREg03Q1RGf;RJ15F7RH;3DP7f<RK15J6RL#ERM%8LRN1;KLRLDOX4GP6A3JFDROPJPFP7PDH0AEuPOPJ%EH%8H1;JHDOP@PLf=RL?3KFRHPL15K5RO#ERP%8OROP7DOX4@P7AFKJ6RQB0LKJ6EuA3KJIPKPMPNPQDOg01GNRQPOf>RO?3LJRNPO15L;#4RM#KP7AFOL;RRDOXGQP7%8KRS20JK5EuPHPLPPPSAFLK5DOPEPMf?RM?3OKRSPM%K7%8ORP1;MORH/9=RTDOXIEP7P;20[L;EuPNPO%K;%8LPRDOg04;_RRPM15O=RNPKA3MNKS01PM%8NS021;MNS03FT%l7RUf@RV?CML#nRW%k7RX%7WRY%77RZ%4Y%EMRYH0Z80YW40XX9RPRPMPOPKPSPMPPPHFTPV15M?RWPLA3VWLPV%8WR[1;VWR\FTR]PUP]PXPZP]PZPYCfDrX9RPGPSPVPWPLP7PVP[P\FTR\PVPM!sm$MLRSPV%8MRZ1;VMR]FTRX#lRUP\%kXR^%7XRX20IXYR_7v\DrX4GP@PT!sy&S!sy$7FTR[PUP[P^AvX[_DrX4@PQPP!sL-719]?!t,$WPUPW!sP$W_DrXGQ%BHRQ=`H=%EORW,RQP4%w7RQ%47R_;Z?RXfAR^?36OP^%K9%86S04AF^69DORUfBRP/;5R[%B[R[;`A]0]2POPFPIPDPAP9P!#:?,M;LRT#wS05%4TS06fJRT3ZR\fVR`!z|$!sZ4M;LRafSRb33P`fKRc#K%8aS07AF`acDORdP6fWRePK!sf7M;LRf';Rg%BgfLRg3`eW0W2X?:X=:X::XD:XC:X<:XA:XBEX;:X@:X>E!u49O;n011010001;010610810310:10910410;10<102105107PAP7O2P4%KBRB,R[^0U^2XPO%EfS08-0T:X0dX2\!t\~!t\4CzAgWH=P:%K?RWA3^VORHP^P7%8VR\1;^VRd/99DOX\:P6PY20QWYg019`00b7%wV-0a7'@B0P:A6%4^RW>0P:6+0Q[^9:<0`DEu!z-$YPZP]DOPHP^%EVP\PdP9P6P7L0_&0O:Rd-0B:R\$0ORH-0B@R]A3P^MRZPP%8^RY1;P^RS/9APHPZPPPYPSCURS,GHRYP7PHPSD_J05%KW?gY7'@XEE-0^EP3PEP]fCR3?3PVRYP3%8PRW1;3PRSPDI0NRZPHPYP3PW!sx,W/9720]HSI0\%EPRY?gW!sz%P315PDPVPZC^RZP3!|b$SC^RSPZPS%7S!s/%!~M$HP7P]fERYfDRS;3PRZPY%8SRW1;YSRX/9F!uB$YPWPXCURX!tH$!uB$X!uB%ES!tF%P0P]fFRW?3Y3RXPW%8YRZ1;WYRU/9JPHPXPWPZPUCURU,GHRZP6PHPU!sk&Y?gZ6fGRZ15WKPSA3ZWSRUPZ%8WRX1;ZWR[/9KFTRhPZPWPSPUPZPXP[FTR[PhP[%7[!s/&EW!uL+HR[?3ZYRhP[%8ZRX1;[ZRU/9LPHPhP[PX!t\+P;!tZ-[fIRUP[PWPU%8[1;U[J03,GH;g=P0PT!tI$T%8U1;TU!s@%R0%B0R0;`?1W0UPc15TVP[A3cT[R0Pc%8TRX1;cTRh/9VFTRiPcPTP[P0PcPXPh!uM$iPh%7h!s/&ET!u;&gPcPUPg%8c1;gc!t<&h%Bh;`AfMRhPgPTPh%8g1;hg!sE%#B/WgP]PHfNRT?3hcS09PT%8hS0:1;ThS0;CURi,GHPIPHPiD_fORX15TSPgP7C^R0PXPTPgA3XTgPX%8T1;XTFTRjP0Pj%7j!s/&!tr%XF]PiP]P2P@PHP]fPRiPXPhPiPXAFiXYPH1GH7PJPHP7D_G]1GH6Rj%Bj;`K1GH5#BfQS0<'WPbfRRj/5[Pi!sZ$;POPHP;D_!t`$bPjPiP;C^RkP0Pk%7k!s/&EjCfDH]3]5]1P7P]!sP&bPjAFbj[PHAtH67Rk,GH!sw$kD_G]AtH56,GHRk%Bk;`MAtH;5!vY$fTRk'WPGfUR0=3`bP2P<P4PRP1P\20B<4RlP=P2P:PdPlP7P1P:PlP7f[Rm19IWRng00ITRo$0?$0>Rp,=nRq7>nRnPnPqPpCARq??qqRqPqP5fZRn/5iPq%<qRr%:qRqP8P:%N=Rs,2r%mo!sp+t?1srA0trsn010!s#$20000!sV$Q!sV$q%mo#m!s$'!s^&o?1sqA0oq!s^37FcDJPn19DYRs1=spRq7>sRsPs!tv46fYRs/5XRr!tx%u!tx-;Rv,2uA1tvuA0tuv!tl7!sJ$qA1ov!tX$!sJ2EVDJn10110B00021110A01n200110=00012110@10BPe19?PRv1=v!t|$vRvPv!t|4`Pg%B!tv$v!tv-7Ru,2vA1tuvA0tvu!tR1#6!tx%!sL$qA1ou!tx$!sL4FYCd!tz%?!tz'=01AC67`Ru!u%&N!u%$010C10>Rq!yX/P!yS8Pm1=IpRv9>IIRwPwPv!uH$v??v!uX%5PnPv%<vRw%:vRvP8P:fXRx93mnRy#NRz,2wA1tzwA0twz!wH7yRy!ut$oyvA0ovy!xz:=DpRy9>DD!tE$y!tU$y??yyRyPyP6PsPy%<yRv%:yRyP8P:A3nseRz#NRw!v|%w!v|$w!tR7zRz,2yA1ozyA0oyz!xt^=?!tv$??!tv8`!tt5e`kR{#NR|!tt%|!tt$|!tt7{R|!tt%|!tt$!sJ2EV!xn7P!xi9uPqPu%7qRq%7uRu%4qRqPu%4uRuPq1Wu`FXDH!#GA$]P{PeP`AFe`gPHP7PPP=C[J0<%B6=`63%B5/Wx!ya2A!ya5f^R{19AURU1=UpRG7>URUPUPG!vA$G??GGRGPGP5f]RU/5bPG%<GRu%:GRG!vH%{UmRq!vH%uA1t|!~4$!vH8qRq,2GA1oqGA0oGq!yj8U199[RG1=GpRu7>!tL%u!t\$u??uuRuPuP6f\RGPj%Bu%<uRy%:uRu!t\%UGnRv#NR}!wZ$t}yA0ty}!}r9v!#48%ovuA0o!#482#6FY!yxLn19;YRu1=upRy7>!tt%!y}3r!y}%r!y}+12rwA1twrA0tr!{i612yz!{e=!#3_:sRy!yt8r!x|EP{1=ApRu9>AAR~P~!w?45PUP!w:$~!w:+12~|A1t|~A0t~!xf612uqA1oq!w&$!xb;=9!tD$99RqPq!x]5PG!tD%q!tD-q}A1t}qA0tq}!tD8v!xH;!#3@Mn1=;!th$;;RvPv!th4s!tf%v!tf-vw!#5+>12u!xA$!tf$!xAHP!x<9!ye%7rRr%7yRy%4rRrPy%4yRyPr1WysFX!#@t'=g00=oP]fhRyfgRrfePyPrAFyrUPH!#Qu59IPbPYC[G]!#Q`59IRr%Br;`k!#Q?59I#BfiRr'WP4faS0=9ZQ_fmR_fjS0>736P_%E6Q04fb9F_6DOfnR_/;5fcS045gBP]foRBP;flPBP;fd9FB;PHPMPOPL!#RZ-M9IPnPg!tq$V!sE3!tT$%KC'R!{X2T!{X5fuS0?PYPSP3PPP^!ss'M9IRCf`'9RQ1=Q!~2$QRQPQ!~245Q0>,5I!~8%Q!~8+Q0?frS0@73IRu!#<_$QA1tzQA0tQ!xe/101!#4;$uRu!#9=$u!~L$u!sJ2!|7$ftRy!tx3PKM9IRQf_S0A'9!#@y%w!#@y&w!t}$w??wwRwPwP6PDPr%Bw%<wRr%:wRwP8P:fqRv93yDRq!#68$rA1t}rA0tr}!tU1!#68&qRq,2wA1oqwA0owq!sL3!#68Mv!uA/!x0%M9IRw/9GRr1=rpR~7>rRrPrP~!uC$~??~~R~P~P?ff%B~%<~Rr%:~R~!#8P$v?_R_!#:-$rA1t|!u>$|!u>9_R_,2~A1o_~A0o~_!u>5!}H7fp9C67S0B!}O8~!z3EQ0?1=CpRr9>CCRCPCPr!uQ$r??r!ua%5PIPr%<rRC%:rRr!#3@$CzA1tzCA0tC!yY612ruA1ourA0or!yU8Py!{2$r9>Q!{3%!tD3!y4%<rRQ!tD-Q}A1t}!zw$}!tD8qA1oq!tD$!xv2!#6fMv1=w!th$!zf&!th3?!tf%w!tf-w|A1t|wA0tw|!tf8_A1o_!tf$!xF2!#6f8Q!x>:rP~Pr%7~R~!#6l$4~R~Pr!#6n$~Q00,Rr!#6i%1]7]0]2Q0>Q05Q06fvRr3Zp+01CR~p+01@S0673aP~%EaQ07fwS079F~aDOQ08p+01DRa/;ffxRf3gP]p+01ER_!#5P0!#6k&M;LRwp+01BS08P_PwfyS059F_wPHPkPbPjQ0<PiPXPTPhPgM9IPBQ0=C[G]P0!sG4M9I#B!#6c2!t9%M;L'W!{2$!t_$HRB!#6p4PAP9M;LRgP_PBPgf|S0=9FBgPHPeP`!t>2M9IQ0@P7!tY$!|:16!|:5p+01MRw1bspR|/ap,jsRq,in<0;qS0>0025S00!#7h4PKPJM;LRqQ08Q071MG|R|PmP8P:APS3tRQ,2|A1tQ|A0t|Q!#D&2S0B!sQ%^VoRQ,2mA1oQmA0om!sQ6CFYS0D;s!t{$LS0E1bxpRQ!t|$xR},is'o@01}6S0F!tv7PFM;LS0Gp+01A'5Pr1MmQRQPn!tQ%3PtRr!#97$r!}>$r!tQ5HDq!sS%VMoRr,2nA1ornA0on!sS4Rr3p!}MIp+01I1b0pR}!uB$0Ru,i`<0;uRu!#7]4PDPA!u>$If}'5fs1Mx}R}Pe!tf'tRC,2}A1tC}A0t}C!u;5J!u;'LKoRC,2eA1oCeA0oe!sS4RC!u;'!#F}2BS0K!~#8z!z'EQ0015qkP|PmQ0BQ0CI00S0C;s7Q0FQ0GPbPQPnQ0HDq;pr!vcIQ0IPiP}PeQ0JDq=puC!#4&6!u%9CPzPC%7zRz%7CRC%4zRzPC%4CRCPz%KO,RCFXDH]1Q04!uD&!}[$JRC!yz5PIPD!wf$Kp+01GRz33S0JPCQ0KQ0Kf~S0I5FCPsPx!}k2M9IRu/9yRy1x\75tHJ0<!vj+!vb'6!}g/NR}1bnpRr!yM$nRQ,im!{i$Q5RQPW!}d7M;LR|P~Pf1MUrRrP!#Pl$PYStS0F,2rQ0F=1trQ0F90t!{g6F!sV%P^oS0H,2GQ0H=1oGQ0H90oG!|?6FYS0G!xH$>0026S0>Q0D+0H!xDIAC67CS0D!w}7S00!v==15|0PrPG!yg$H!yv$H=sQ7Q0>Q0C!tNLQ!tI9RrQ00PrQ00#7S00%7r!s8$#4S00!#:S%Q00%KV!#:T&1!{c&]P}P|p+01KRrP}P|AF}|~PHPUPGPmPn!y+,M9IPf!uK$5P7CS,x\!#7n1:PlP6p+01P1bG!#7Z&GR~,iU!xq$~=R~P[PZ!xu5!z[$0P_fzS0DQ0A/M|R|P{!xG%ZWtR[!#7Y$[|A0t|[!xB5A!#8+&oR[,2{A1o[{A0o{!sQ6>FY!~7%p+01OS0F1bmpS0B!t|$mR[,iG!t|$[;S0L!t{7PLM;LRZ/5aQ05Q0B,M{R[PU!tP%WYtRW,2[A1tW[A0t[W!tP5B!#5C&3PoRW,2UA1oWUA0oU!sS4RW!#7X6AC67}S0M!xv8}!wX3Q00/5eP|P{Q0AQ0>I00R|=s~7Q!uV$`P[PUQ0BDq;pW!t:5Q!t5:WP}PW%7}R}%7WRW%4}R}PW%4WRWP}%KS,RW!y}+]Q0FPZQ0E!s-&F?FZaPHP{!y{3M9IQ05!yz$;1x:!y|,20:~~20=wwS05Q0C0076RU207|6R|Q0D'5RZ+0@RWQ0D9Z{eR{'@RS%KYRY,ReR}'@R['@P<P~Q05P[P>PwPSP}PWP{P4PZP0D\PICzD\D\AC~UwRUAC~|wR|PUP|%7URU%7|R|%4URUP|%4|R|PU1R|YFXDHeW1XW:P7O1P]PwPqPCPwPqQ089FwqPH!|V3Pk!u]$7!u]$6&0G:!u]/QQ20=rrRqQ0GQ0H/5fRw+0@R|AZG0fRf'@RG%K3RY,R0RU'@R~!uN$QPqP~P>PrPGPUP|PfP4PwPbD\PA!uM%Q0G=CQrRwQ0H!s/$QPwPQ%7wRw%7QRQ%4wRwPQ%4QRQPw1RQ!uQ'!y%'1!y%%D01XXdXV:P6P7O2!#4P'1!#4P$D10BXF\!v'&!#D[5P?M;LR]=3zaRaPzP]f{RQ9Fz]!#D\3PTM9IRi/9vRv&0G\!#9u$1bkpRY!}c$kRw,i0>0;BwRw00:w20=__RfPgQ0=Q0@1MeYRYP`!|{%MOtR|,2YA1t|YA0tY|!|{4|!sP%KJoRU,2`A1oU`A0o`U!sP4UFYRG15gXPYP`P|PUI00RUQ0@'5R|+0@RYQ0@9Z`XRg'@R~%KLRq,RXRX'@RZ!ww$wPfPZP>P_P~PXPYPgP4P|PhD\P6!zF'wG_RGACwU_RUPGPU%7GRG!zK%4GRGPU!zM%G1RUq!ws9=01P6O1!#A50!#>p+!#a6-r!za1PbPjM9IRjQ0?'9Rk1=kpRe7>kRkPkPePpCARe??eeRePeP5!#FX6PIM;LRJQ06'5Pe%<eRL%:eR!#DD$3rJBRB#NRV,2LA1tVLA0tLV!#Xn6BRB!#D?$BeA0oeB!#R?7C1=ypRe9>!#Z<%!tp36Q0KQ0I%B!tW$y!tW+Q0J#NRL!#gZ$LyA0tyL!#V06Q0J#QRy!tW%y!tW$y!#XJ]z1=v!t}$!#qm%!t}3]PQ!ty&Q!ty+%NaRv!#J'$vQA0tQv!#X%8aRa!tu%a!tu$a!#X%Hp+01F9C67Re!#8>7Q!y[H1=jpRr9>jjRjPj!#X'5J!#T}$J!#T},JVA1tVJA0tJ!xn612rBA1oBrA0or!xj<upRC9>!#eq%C!tD$C??!#YY%6Q0KPC%<CRu%:CRC!s}%uLA1tLuA0tuL!tE7CyA1oyCA0oCy!#X+[z1=ipRz9>iiRiPiPz!ti$p??ppRpPpP]Pp%<pRz%:pRp!tF%zvA1tvzA0tzv!tf7paA1oapA0opa!#X+FP!x>9ePQPe!#8H$7eRe!#8F$e%4eRePQ1We]!#3X$3W1W7!$8af101;1!$7'CQ04PnPmP5P7O5W3W5W1XREWNXS:XM:XQ:XL:XO:XT:XP:!t<69!t<$001019110I10M10H10E10J10F10L10G10K!sU&3150cRD=3`bP`P0PcPbH0AEeP`PDPbPHP=P^P;C[C^Rc!sG$bAtH=;R;C^R:#lRmPc%k:Rn%7:R:%E0-0I:R07vcDr!sj+1GH;P^!$,v';PmP;PnAv:;0Dre!uZ&UHX4@!#<@8010BP9P5P6O3bFQ09PTQ0:Q0;P3I0NP?E!sj$!sb-!y$%12!s/&W6W1!sD?XEE!sE7!yF%bKb0b7Q0220JO=EeQ03B0LM!s1%1PMPOP=PK!vR$ACMOK#nB0FMOK!s5$N!s5&NKEeb0!s$&Yb0PAP5EeW0W2WH!th@Z>X84XJ4X[<o"). Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition gFAST (w : iw) : bool := ffG (RESTORE w).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
