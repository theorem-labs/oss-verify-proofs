(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateGarbBase.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflateGarbFast () := KReplay.lz_vm "#&RFc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ub!s+#agrees8ZlibSpec6zmodel?InflateGarbFast8loopZ_ok!#$D~!tD9_okNC!#$D~6ZIface3arrC47Corelib4Init5Logic6eq_ind!sB88!sB%_!s`39Datatypes3fst!#%5~!u5'9iterK_na!#$<~!t<1Z!#$<~!t</5!z<$!#$8~!uN+!{N%le0!#$<~!t<':!t<%step!#$=~l;!|f&!|b#7fset_ob!#$?~!t?04f_obI!|K72eq00K!s@;1I!#$p~!tp/3ffs00!tq,7Numbers7BinNums1Z00!#$[~!wf2romptr00K!#$A~!uv41!#,#~!t=05fdropC56Stdlib6ZArith6BinInt1Z6shiftr!sF<3su!#-{~!}S+6wrap32!#$9~!v52pullK!zD?2!v3=add!#$x~!za1x_inpu!#8I~!wL+7arr_ge!#$:~!#9]+shl64!#$8~!yr064!x[=8positive02!sKG3!#%'~!xj09!zd$2_if!tfG1!zo=lt!#8c2!#Aj+4bool0!#<q~!uK3set_di!#C0~!tA28!tA$len!#$@~!#>76!#?P~!vt7from!#$A~!vt6o!#4I~!#@l4i!#+2~!#8r2!#%S~!t=46f_hol!#9O~!t>4bits!#$>~!vm3!#18~!uU6!#3j~!zZ7!#2M~!uT5!~J#!#Uw~!#Uw32FR!#%V~!t>0Base;!sM$_below!#%_~!u_46cp1_ok!#%c~!x;03cp1!#Nr73and00!#X<;4andb!sD<9!sD#_pr!#-T~!#9{3rom_succ!#$A~!#9{0x_window!#A3=eb!sC<2le!#M2<leb_!sF>2lt!sb>tb_ltK!x%<list01I!sFA0K4!t-&9micromega6VarMap1t02!sD@1!sD@3I!sD?0!sD6=RingM!s4'7Formula!tq87Env!sT#5PExpr!tv8!st:1!vO<6option!ss8!t>2!up75Tauto8G!t7'5C!sJ<B!sJ&!sH6:Z!u%+=Z!sT$CheckerC!vl<4f!#cT#!sq?C!sq0_s!|##!#d-75proj2!vA<3nat!w3F5Psatz!#LY>1Z03!w,>3Pol!w'8!t684!sOK6K!vD@;!|p%!#3R#02!|gB!#VG~!#:G4?!#:G,_s!#SE~!#R3+;arr_len!t>#K!#92;1!#a#9x!#\p~!#VN1lenI!tT;!#Q+~!tT1!vE$!~uD4!sJF8K!#SP@1!|g@1!#4#;5eKind!#8`<uni!#8`8!se%4ki!x_6!sf31I!|sM0!}pD3Op205!sMI3!#4f@1!~\N1!t@I!#<L=prod00!#=T<of!#p|#!zu78iff_refl!x76;ZifyClasses;rew_!sR%v!sQB3inj!sIB5mkrel!u#34Znat5Nat2Z9is_nonneg!#;gD3!sIE4K!vZA1!#EM;7nat!#wh5!x]-s!#;W7!ud2app!sKB6!sK$2I!ym@0!vQ>8inj!#F'$!t758!t7#Inst7Inj_Z_Z!~SB2!#Kg~!#Kg37cp1_rel!#$C~!tC4:!#tz%_ob!#$F~!$#~4copy_opG!}e=to!}e#!#$d~!td4<!td&!#yF#!#$H~!xk5f!tE#o!#LB<;le_gt_cases!#<h8or00!#%&~!yR;p!#,R~!tF79!|7#shape!#$E~!zq6!}V%'!#$D~!tD5!#c6#_o!#-M~!zM9b!#$C~!xF8!$'R$!#;Y;Z2Nat2i!#d{~!#l^1!~m&!#W+<eq!#ZI<4neg!#0#~!v_53ok3!#$?~!#6-9while3G!#$H~!tH4@!tH-!#7T~!}K<len!#5N~!tD7;!#uG&!#$G~!#6o93!#6o~!#6o<3!#6o~!uc:!#6o$len!#$E~!#867b!#pZ~!#543;!|Q-!#%a~!ye6!tG#do!#39~!tE6=!tE'!$>+~!w,58!tE'!#%c~!uc4:!tD$tailG!#%`~!#m?0!tB+!#%a~!ua46place!#%]~!#>T1x_wsize!#$?~!t?4next!$?t~!t?1!$A7&1!#+7~!#?44!$-l'!#;#~!tH75FR_eq!#$A~!#=c4!#Py&!#UH~!ub8!|=$!#,b~!yb9!#l+~el<!tA&State9code!$/-~!tB68!tB$val!#$A~!tA17!tA$!#Ke=4lan!#MD~!$2%1zmas!$]4~!#Ak5dist_pr!#72~!u[2x_beg!#$=~!#8I3hav!#%V~!$3I1x_sane!#}HC1!#3G~!w81fstep02!#$?~!t?7!#vJ~!~#2;is!$:5#!~-#!#$D~!#3E6!$au~!yr3do!u\#!$Zf~!x77!#z,~!vq23BAD!#$<~!#{C&QMSG_invalid!yP$ance_too_far_bac!$:E~!tT+I!tT8!yl#!#8S~!#8S37!ym%!#P[~!#Qz5!tC&_S!#$E~!#Dd4!#;7&!#GH~!#<X7!$ah#!#$D~o!#Z&8hold!#$E~!tE7<!w+,u!#t/~!tH@bf!#$H~!xO6!#m~$!#'0~!xO8!uh$!#$E~!#Lr6fsma!#gY~!u`6!#N5#!#OT~!tE8?!#jF-!#$K~!tK7=!#[W'!#$I~!|W9!#`{'!#$H~!tH73fs!#1p~!#Ls6!#:%#!#:$~!w#7!$hT'!#1s~!#4X8!tH#!#$D~!#4X9bits!#$E~!tE77len_pr!#B0~!tC5:!#8Z$dr!#~?~!tF=!xM#!#$F~!tF4;!tF,!$7Y~!yk8ob!#'-~!tE?!#',~!xM<!tE%!#aB~!$yB+wrap8!#$8~!#ZI2dmas!#N8~!#P|1:is!#zE#!#V4~!u\35do!#zB~!uZ44TYPE!#$=~!yD'O!#R'-literal!v|#gth!#R1~!|896!w+$!#R0~!#?,7!tB#!#?,~!~r7!#:~%!#<F~!ud8!$:?$!#OE~!#6w9ut!#$E~!#:~9!$}&%!#'+~!tG8!xL+!#%h~!tG@!#SM~!{67!#H[%!#K<~!tF7=!$NF&twic!#4[~!tI57!#3?#!#3>~!#?27ast_!sr#!$+#~!#=x3l!#u9~!#398!v|%re!#yO~!$1>1!vz+I!#reB0!$Y_<sum!#kA~!#tf4la!%'_~!#xV4endK!ut@1!sEA!#K1~!|?7!%Z$#!$Fi~!~|9!tF%!$AC~!~|;!tG#N!#$F~!#7+5!|H'!#8O~!w-:_i!$IO~!#4K8!xK&_S!#1/~!#J00<ic!#@\%bu!#=r~!w%7fx_of'!$#p~!ub15icall!%Y>~!t@3=i!s3%_s!s4#!%Y'~!ub:!#$@~!t@4regs!#$@~!#9'13ffx!$e:~!zr90!zr#!#$C~!tC45ffu!#@>~!$/f4c_avail_in!$_R<mu!#$a~!#4T4!ta&!%Id~!tE48ic!%Zw~!tA7:ic_next!%M[~!x`8!tC$!#&|~!v|6s!$Ny~!tA<!$=X~!tA:!v{#!#$A~!tA19!tA#!%BO$!#$B~!tB07is!$@9$!#$@~!#8L3!$>T~!uW6!%UR~!t@9!$ML~!yO7c!#D8%!#$B~!#U\0!#Y`#!#9_=!%od$!#9b~!#T]2!t_#!#'>~!tA:!#,s~!#3&7et_m!#oS~!yu7!tC$sg!#3+~!tB12iw!#3+~!#uv,!&+/#!#$8~!uO13w_!%Tp~!t<5r!#$<~!t<4!#14~!}41<!#Nb&fas!#ju~!#UF5i!#X/#f!#Cq~!vy36ir!#Cl~!t?5!#|E%!#6O~!tC5!$Tq&!#$D~!#6R:!#7n~!tB;!#%^~!tB5=!#7n$!#Km~!tF8>!tF-!#/&~!tG;!#Rs'!#$G~!tG0?!tG/ou!$ZK~!#;~5!#YR~!#5d43c!$rR~!t?7ff!$+B~!#jf6!#cx$!#g~~!tF:0!#$F~!tF;8!#]O#!&AQ~!tD3Base=!#L3'!%`v#!%H'6!%e{#!$|<~!#lJ;!#o-~!tE7B!#@k-_!tR$".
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
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##,yp'0h02obh11fi001fh26f_bitsi01!s0&h36f_disti02!s0&h46f_fromi03!s0&h56f_holdi04!s0&h64f_ini05!s-$h75f_leni06!s/%h84f_obi07!s-$h9!s,#pi0!s=$ph:5f_outi09!s/%p;2p;1p;3p10000p606!s/#R0!s6#1f!s6+1p8g003\R2p4p70R!sV$5D!s3#10p8P3P1!s+$!s2$!sB$`!sB%R!s8+6>R1!sV04p721!sE,[!sE@8I!sE8R1!sG':7!sE,!s6#;a!tO&4!s8'=O!s8&3p8P1!ty$4!u#%!s+#g00?>j23Tg00@oj12!s/#B]j30!s/#C7j21!s/$QR0P0f1R0f0R3'3#2=023^02P3g00E@R4!s,#^1123X02X82W4X94X34X74X24X54X:4W6f8f7f6f5f4f3f2P0P3O9n01!wK$01901051091041!s;#6102108103107W1o"). Qed.
  Lemma fset_ob_twice : forall f a b, fset_ob (fset_ob f a) b = fset_ob f b.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'ap'0h01ah11bh21fi001fh36f_bitsi01!s0&h46f_disti02!s0&h56f_fromi03!s0&h66f_holdi04!s0&h74f_ini05!s-$h85f_leni06!s/%h94f_obi07!s-$h:!s,#pi08!s-$h;5f_outi09!s/%p;2p;3p;9g00?>j20Tg00B]j33!s/#GQl92!s/#C7j21!s/$QR0P0g003\R1f2R2f1R3'0f0R4'01024530^11]0P4g00E@R5!s,#^f:f9f8R6f7R7f6R8f5R9f4R:f3R;P2M92/04,10X11X01X91W5X:5X45X85X35X65X;5W7P6P7P8P9P:P;P2P3P4O9n0110!s##1901051091041!s;#6102108103107W2o"). Qed.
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
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##+`p'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:1nh;2obp;2p;3p;1p;9g00?>j20Tg00I@j21!s/#B]j32!s/#Joj24!s/#KOj27!s/$lj16!s/#GQl93!s/#C7j25!s/$QR0g003\R1g00E@R2P0f0R3f2R4'0f1R5'11135/04520P4!sK#^f8R6f7R7f6R8fBR9'4f5R:/79#6f4R;f3R<P4P5fCR=M93,50P6P7P8P:P;P!s@$P3M93R>/0=/1911>9/0=520eX71W3X82X22X62X12X42X92X52!sh5O9n0110!s##1901051091041!s;#6102108103107W:W;W0o"). Qed.
  Lemma fpull_ob : forall f ob, fpull x (fset_ob f ob) = fset_ob (fpull x f) ob.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##,Mp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:2obp;2p;3p;1p;9g00?>j20Tg00MWj21!s/#B]j35!s/#OFj14!s/$dj23!s/#PAj1<!s/#R2j3;!s/#S^j29!s/#UHj18!s/#W3j12!s/#Klj17!s/#GQl96!s/#C7j2:!s/$QR0g003\R1P0p,1xR2f0R3f1R4'0'11123/04550P4g00E@R5!s,#^f8R6!t0#XR7#4'3f7R8f6R9%<2=;56f5R:'9'3#8%27#2#2#4,3:#7f4R7f3R;f2R<P4fBR=M96,:0P6P8P9P:P7P;P<P4P3M96R>/0=,12112!s0#550eX71W3X85X25X65X15X45X95W5!sg5O9n0110!s##1901051091041!s;#6102108103107W:W0o"). Qed.
  Lemma fpull2_if_ob : forall f ob, fpull2_if x (fset_ob f ob) = fset_ob (fpull2_if x f) ob.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##5<p'0h01bi001bh11fi011fh26f_bitsi0!s0'h36f_disti0!s0'h46f_fromi0!s0'h56f_holdi0!s0'h64f_ini0!s-%h75f_leni0!s/&h84f_obi0!s-%h9!s,#pi0!s-%h:5f_outi0!s/&h;2obp;2p;3p;1p;9g00?>j23Tg00X=j27!s/#B]j3:!s/#Z0j18!s/#OFj1;!s8$Uj2>!s8$dj20!s/#PAj1=!s/#R2j35!s/#S^j22!s/#UHj14!s/#W3j19!s/#Klj16!s/#GQl91!s/#C7j2<!s/$QR0g003\R1P0p,1xR2f0R3f1R4'3'71723/345:0P4g00E@R5!s,#^R6f5R7!t2#XR8#!s$%;'>g00[2R9P!s$#0P3f:R:%;8R;'0R</0;R=f9R>f8R?%=2R@=55:f7RA'2'0#4A55@<%98#9#9#;R8,0A#6R<!sC%RB10<8!s6#f6RCP7f4RDf3REfDRFM91P:P>P?PAPCP7PDPEP!s;#n010!s#$2!s'#P0P5!td%P=P>PBP<!sS'f2R<!sj7<!sj4R:P?n011!s;$19010610:105102107103109104108!t=$:PA!sUQC!sUQ7!sUQD!sUQE!sUQ<!sUM6P:P4!sUK!x9#!z>#310>;RF/0;P?!yB#>/2C!y:#!yO$F10C!y5#F!yE%10F8#6!x6'fC!y;$,<0!xP3P!s>&!tZ$001!xU%b0!sL24P3M91RFfBR>'3,72172F/3>5:0eX81W4X95X35X75X25X55X:5W6!sj5O9!uj-1!uj>W;W1o"). Qed.
  Lemma fset_dist_ob : forall f ob v, fset_dist (fset_ob f ob) v = fset_ob (fset_dist f v) ob.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##+9p'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:2obh;1vp;2p;3p;9g00?>j21Tg00[Rj20!s/#B]j33!s/#GQl92!s/#C7j24!s/$QR0g003\R1g00E@R2P0f0R3f2R4'1f1R5'01035/14530P4!sK#^f8R6f7R7f6R8f5R9f4R:fBR;P4P5fCR<M92,40P6P7P8P9P:f3R=!sB#P3M92R>/1</0;10>;/1<530eX71W3X82X22X62X12X42X92X52!sj,P!sh&O9n0110!s##1901051091041!s;#6102108103107W;W:W0o"). Qed.
  Lemma fset_len_ob : forall f ob v, fset_len (fset_ob f ob) v = fset_ob (fset_len f v) ob.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##+9p'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:2obh;1vp;2p;3p;9g00?>j21Tg00]Ej20!s/#B]j33!s/#GQl92!s/#C7j24!s/$QR0g003\R1g00E@R2P0f0R3f2R4'1f1R5'01035/14530P4!sK#^f8R6f7R7f6R8f5R9fBR:f3R;P4P5fCR<M92,40P6P7P8P9f4R=P!sB$P3M92R>/1</0:10>:/1<530eX71W3X82X22X62X12X42X92X52!sj'P!sh+O9n0110!s##1901051091041!s;#6102108103107W;W:W0o"). Qed.
  Lemma fset_op_ob : forall f ob v, fset_op (fset_ob f ob) v = fset_ob (fset_op f v) ob.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##+9p'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:2obh;1vp;2p;3p;9g00?>j21Tg00_7j20!s/#B]j33!s/#GQl92!s/#C7j24!s/$QR0g003\R1g00E@R2P0f0R3f2R4'1f1R5'01035/14530P4!sK#^f8R6f7R7f6R8f5R9f4R:f3R;fBR<P5fCR=M92,40P6P7P8P9P:P;P4P5P3M92R>/1=/0<10></1=530eX71W3X82X22X62X12X42X92X52!sh5O9n0110!s##1901051091041!s;#6102108103107W;W:W0o"). Qed.
  Lemma fset_from_ob : forall f ob v, fset_from (fset_ob f ob) v = fset_ob (fset_from f v) ob.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##+;p'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:2obh;1vp;2p;3p;9g00?>j21Tg00`hj20!s/#B]j33!s/#GQl92!s/#C7j24!s/$QR0g003\R1g00E^R2P0f0R3f2R4'1f1R5'01035/14530P4!sK#@R6f8R7f7R8f6R9f5R:f4R;f3R<P4fBR=fCR>M92,40P7P8P9P:P;P<P4P5P3M92R?/1>/0=10?=/1>530eX71X32X86X26X66X16X46X96W5!sh5O9n0110!s##1901051091041!s;#6102108103107W;W:W0o"). Qed.
  Lemma fset_out_ob : forall f ob v, fset_out (fset_ob f ob) v = fset_ob (fset_out f v) ob.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##+9p'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:2obh;1vp;2p;3p;9g00?>j21Tg00b[j20!s/#B]j33!s/#GQl92!s/#C7j24!s/$QR0g003\R1g00E@R2P0f0R3f2R4'1f1R5'01035/14530P4!sK#^f8R6fBR7f6R8f5R9f4R:f3R;P4P5fCR<M92,40P6f7R=P8P9P:P!sB$P3M92R>/1</0710>7/1<530eX71W3X82X22X62X12X42X92X52P6P!sh2O9n0110!s##1901051091041!s;#6102108103107W;W:W0o"). Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
  Lemma f_in_ob : forall f ob, f_in (fset_ob f ob) = f_in f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'lp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:2obp;2p;1p;3p;9g00?>j22Tg00dMj10!s/#B]j31!s/#C7j23!s/#GQl94!s8$QR0g003\R1P!s/#E@R0f0R2f1R3'2#0%0231P3!s@#^f8R4,30P4f7R5f6R6f5R7f4R8f3R9f2R:P3P2M94R;fB!sb%;510eX71W3X80X20X60X10X40X90X50P4P5P6P7P8P9P!sd$O9n0110!s##1901051091041!s;#6102108103107W:W0o"). Qed.
  Lemma f_out_ob : forall f ob, f_out (fset_ob f ob) = f_out f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'lp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:2obp;2p;1p;3p;9g00?>j22Tg00f;j10!s/#B]j31!s/#C7j23!s/#GQl94!s8$QR0g003\R1P!s/#E@R0f0R2f1R3'2#0%0231P3!s@#^f7R4,30f8R5P4f6R6f5R7f4R8f3R9f2R:P3P2M94R;fB!sb%;510eX71W3X80X20X60X10X40X90X50P5P4P6P7P8P9P!sd$O9n0110!s##1901051091041!s;#6102108103107W:W0o"). Qed.
  Lemma f_hold_ob : forall f ob, f_hold (fset_ob f ob) = f_hold f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'lp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:2obp;2p;1p;3p;9g00?>j22Tg00gjj10!s/#B]j31!s/#C7j23!s/#GQl94!s8$QR0g003\R1P!s/#E@R0f0R2f1R3'2#0%0231P3!s@#^f6R4,30f8R5f7R6P4f5R7f4R8f3R9f2R:P3P2M94R;fB!sb%;510eX71W3X80X20X60X10X40X90X50P5P6P4P7P8P9P!sd$O9n0110!s##1901051091041!s;#6102108103107W:W0o"). Qed.
  Lemma f_bits_ob : forall f ob, f_bits (fset_ob f ob) = f_bits f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'lp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:2obp;2p;1p;3p;9g00?>j22Tg00iZj10!s/#B]j31!s/#C7j23!s/#GQl94!s8$QR0g003\R1P!s/#E@R0f0R2f1R3'2#0%0231P3!s@#^f5R4,30f8R5f7R6f6R7P4f4R8f3R9f2R:P3P2M94R;fB!sb%;510eX71W3X80X20X60X10X40X90X50P5P6P7P4P8P9P!sd$O9n0110!s##1901051091041!s;#6102108103107W:W0o"). Qed.
  Lemma f_len_ob : forall f ob, f_len (fset_ob f ob) = f_len f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'lp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:2obp;2p;1p;3p;9g00?>j22Tg00kJj10!s/#B]j31!s/#C7j23!s/#GQl94!s8$QR0g003\R1P!s/#E@R0f0R2f1R3'2#0%0231P3!s@#^f4R4,30f8R5f7R6f6R7f5R8P4f3R9f2R:P3P2M94R;fB!sb%;510eX71W3X80X20X60X10X40X90X50P5P6P7P8P4P9P!sd$O9n0110!s##1901051091041!s;#6102108103107W:W0o"). Qed.
  Lemma f_dist_ob : forall f ob, f_dist (fset_ob f ob) = f_dist f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'lp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:2obp;2p;1p;3p;9g00?>j22Tg00m9j10!s/#B]j31!s/#C7j23!s/#GQl94!s8$QR0g003\R1P!s/#E@R0f0R2f1R3'2#0%0231P3!s@#^f3R4,30f8R5f7R6f6R7f5R8f4R9P4f2R:P3P2M94R;fB!sb%;510eX71W3X80X20X60X10X40X90X50P5P6P7P8P9P4P!sd$O9n0110!s##1901051091041!s;#6102108103107W:W0o"). Qed.
  Lemma f_op_ob : forall f ob, f_op (fset_ob f ob) = f_op f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'lp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:2obp;2p;1p;3p;9g00?>j22Tg00nij10!s/#B]j31!s/#C7j23!s/#GQl94!s8$QR0g003\R1P!s/#E@R0f0R2f1R3'2#0%0231P3!s@#^f2R4,30f8R5f7R6f6R7f5R8f4R9f3R:P4P3P2M94R;fB!sb%;510eX71W3X80X20X60X10X40X90X50P5P6P7P8P9P!sd&O9n0110!s##1901051091041!s;#6102108103107W:W0o"). Qed.
  Lemma f_from_ob : forall f ob, f_from (fset_ob f ob) = f_from f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'mp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:2obp;2p;1p;3p;9g00?>j22Tg010Wj10Tg00B]j31!s/#C7j23!s/#GQl94!s8$QR0g003\R1P!s/#E^R0f0R2f1R3'2#0%0231P3!s@#@R41303f8R5f7R6f6R7f5R8f4R9f3R:f2R;P3P2M94R<fB!sc%<510eX71X30X84X24X64X14X44X94W5P5P6P7P8P9P:P!sd$O9n0110!s##1901051091041!s;#6102108103107W:W0o"). Qed.
  Lemma f_ob_len : forall f v, f_ob (fset_len f v) = f_ob f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'jp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:1vp;2p;1p;3p;9g00]Ej22Tg00@oj10!s/#B]j31!s/#C7j23!s/#GQl94!s8$QR0g00E@R1P!s/#3\R0f0R2f1R3'2#0%0231P3!sI#^1302f8R4f7R5f6R6f5R7f4R8f3R9f2R:P3P2M94R;fB!sa%;510eX70W3X81X21X61X11X41X91X51P4P5P6P7P8P9P!sd$O9n0110!s##1901051091041!s;#6102108103107W:W0o"). Qed.
  Lemma f_out_len : forall f v, f_out (fset_len f v) = f_out f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'ip'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:1vp;2p;1p;3p;9g00]Ej22Tg00f;j10!s/#B]j31!s/#C7j23!s/#GQl94!s8$QR0g00E@R1P0f0R0f1R2'2#0%00511P2!sC#^g003\f7R3,31f8R4P3f6R5f5R6f4R7f3R8f2R9P2P0M94R:fB!sh%:511eW7W3X81X21X61X11X41X91X51P4P3P5P6P7P8P!sc$O9n0110!s##1901051091041!s;#6102108103107W:W0o"). Qed.
  Lemma f_out_pull : forall f, f_out (fpull x f) = f_out f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'ep'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&p;2p;1p;3p;9g00MWj22Tg00f;j10!s/#B]j31!s/#C7j23!s/#GQl94!s8$QR0P0g00E@R0p,1xR1f0R2'2#0%0231P2!sB#^g003\f7R3,30f8R4P3f6R5f5R6f4R7f3R8f2R9f1R:P2M94R;,21!sh#;510eW7W3X80X20X60X10X40X90X50P4P3P5P6P7P8P9P:P2O9n0110!s##1901051091041!s;#6102108103107W0o"). Qed.
  Lemma f_ob_pull : forall f, f_ob (fpull x f) = f_ob f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'fp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&p;2p;1p;3p;9g00MWj22Tg00@oj10!s/#B]j31!s/#C7j23!s/#GQl94!s8$QR0P0g003\R0p,1xR1f0R2'2#0%0231P2g00E@R3!s,#^1302f8R4f7R5f6R6f5R7f4R8f3R9f2R:f1R;P2M94R<,21!si#<510eX70W3X83X23X63X13X43X93W5P4P5P6P7P8P9P:P;P2O9n0110!s##1901051091041!s;#6102108103107W0o"). Qed.
  Lemma f_ob_op : forall f v, f_ob (fset_op f v) = f_ob f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'jp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:1vp;2p;1p;3p;9g00_7j22Tg00@oj10!s/#B]j31!s/#C7j23!s/#GQl94!s8$QR0g00E@R1P!s/#3\R0f0R2f1R3'2#0%0231P3!sI#^1302f8R4f7R5f6R6f5R7f4R8f3R9f2R:P3P2M94R;fB!sa%;510eX70W3X81X21X61X11X41X91X51P4P5P6P7P8P9P!sd$O9n0110!s##1901051091041!s;#6102108103107W:W0o"). Qed.
  Lemma f_out_op : forall f v, f_out (fset_op f v) = f_out f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'ip'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:1vp;2p;1p;3p;9g00_7j22Tg00f;j10!s/#B]j31!s/#C7j23!s/#GQl94!s8$QR0g00E@R1P0f0R0f1R2'2#0%00511P2!sC#^g003\f7R3,31f8R4P3f6R5f5R6f4R7f3R8f2R9P2P0M94R:fB!sh%:511eW7W3X81X21X61X11X41X91X51P4P3P5P6P7P8P!sc$O9n0110!s##1901051091041!s;#6102108103107W:W0o"). Qed.
  Lemma f_ob_out : forall f v, f_ob (fset_out f v) = f_ob f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'jp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:1vp;2p;1p;3p;9g00b[j22Tg00@oj10!s/#B]j31!s/#C7j23!s/#GQl94!s8$QR0g00E@R1P!s/#3\R0f0R2f1R3'2#0%0231P3!sI#^1302f8R4f7R5f6R6f5R7f4R8f3R9f2R:P3P2M94R;fB!sa%;510eX70W3X81X21X61X11X41X91X51P4P5P6P7P8P9P!sd$O9n0110!s##1901051091041!s;#6102108103107W:W0o"). Qed.
  Lemma f_out_out : forall f v, f_out (fset_out f v) = v.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'dp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:1vp;2p;1p;3p;9g00b[j22Tg00f;j11!s/#B]j30!s/#C7j23!s/#GQl94!s8$QR0g00E@R1P0f0R0f1R2'2#1=012P2!sA#^g003\fBR3,31f8R4f7R5f6R6f5R7f4R8f3R9f2R:P2P0M94/23!se$3eW7W3X81X21X61X11X41X91X51P4P5P6P7P8P9P!s^$O9n0110!s##1901051091041!s;#6102108103107W:W0o"). Qed.
  Lemma f_ob_drop : forall f n, f_ob (fdrop f n) = f_ob f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'jp'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:1np;2p;1p;3p;9g00I@j22Tg00@oj10!s/#B]j31!s/#C7j23!s/#GQl94!s8$QR0g00E@R1P!s/#3\R0f0R2f1R3'2#0%0231P3!sI#^1302f8R4f7R5f6R6f5R7f4R8f3R9f2R:P3P2M94R;fB!sa%;510eX70W3X81X21X61X11X41X91X51P4P5P6P7P8P9P!sd$O9n0110!s##1901051091041!s;#6102108103107W:W0o"). Qed.
  Lemma f_out_drop : forall f n, f_out (fdrop f n) = f_out f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'ip'0h01fi001fh16f_bitsi0!s0'h26f_disti0!s0'h36f_fromi0!s0'h46f_holdi0!s0'h54f_ini0!s-%h65f_leni0!s/&h74f_obi0!s-%h8!s,#pi0!s-%h95f_outi0!s/&h:1np;2p;1p;3p;9g00I@j22Tg00f;j10!s/#B]j31!s/#C7j23!s/#GQl94!s8$QR0g00E@R1P0f0R0f1R2'2#0%00511P2!sC#^g003\f7R3,31f8R4P3f6R5f5R6f4R7f3R8f2R9P2P0M94R:fB!sh%:511eW7W3X81X21X61X11X41X91X51P4P3P5P6P7P8P!sc$O9n0110!s##1901051091041!s;#6102108103107W:W0o"). Qed.
  Lemma f_ob_pull2 : forall f, f_ob (fpull2_if x f) = f_ob f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##0Sp'0h01fi001fh11bi011bh26f_bitsi0!s0'h36f_disti0!s0'h46f_fromi0!s0'h56f_holdi0!s0'h64f_ini0!s-%h75f_leni0!s/&h84f_obi0!s-%h9!s,#pi0!s-%h:5f_outi0!s/&p;1p;2p;3p;9g00iZj1<Tg00Z0j18!s/#OFj15!s8$Uj24!s/#MWj23!s/#@oj11!s/#B]j32!sS$dj20!s/#PAj1>!s/#R2j3;!s/#S^j2:!s/#UHj19!s/#W3j16!s/#Klj1=!s/#GQl97!s/#C7j2@!s/#X=j2?!s8$QR0P0g003\R1g00[2R2P0f0R3#<!sr#XR4#8!s$$5R5'4p,1xR61363'3P3n010!s#$2!s'##1%13R732P3g00E@R8!s,#^f5R9/45P2P2P0P1!s+$3f:R:%54R;'0R</0;f9R;f8R=%>6R>=;8:f7R?':'0#9A;8><%64#6#6#5R4,0?#=R>!sC%10>4#=f6R>P9f4R4f3R<f2R@M97P:P;P=P?P>P9P4P<P!s;#!u$1!u8$!s7%19010610:105102107103109104108=21@P3f1R;,@1R:P:!s^$1!sn'b!uL%!t;0P;P3M97R2#</451362,36P2!vQ52521eX81W4X98X38X78X28X58X:8W6!s{5O9!u'JW01?63#1=217^00eo"). Qed.
  Lemma f_out_pull2 : forall f, f_out (fpull2_if x f) = f_out f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##0Pp'0h01fi001fh11bi011bh26f_bitsi0!s0'h36f_disti0!s0'h46f_fromi0!s0'h56f_holdi0!s0'h64f_ini0!s-%h75f_leni0!s/&h84f_obi0!s-%h9!s,#pi0!s-%h:5f_outi0!s/&p;1p;2p;3p;9g00iZj1<Tg00Z0j18!s/#OFj15!s8$Uj24!s/#MWj23!s/#f;j11!s/#B]j32!sS$dj20!s/#PAj1>!s/#R2j3;!s/#S^j2:!s/#UHj19!s/#W3j16!s/#Klj1=!s/#GQl97!s/#C7j2@!s/#X=j2?!s8$QR0P0g00E@R1g00[2R2P0f0R3#<!sr#XR4#8!s$$5R5'4p,1xR61363'3P3n010!s#$2!s'##1%13R732P3!sv#^g003\f5R8/45P2P2P0P1!s+$3f:R9%54R:'0R;/0:f9R:f8R<%>6R==;19f7R>':'0#9A;1=;%64#6#6#5R4,0>#=R=!sC%10=4#=f6R=P8f4R4f3R;f2R?M97P9P:P<P>P=P8P4P;P!s;#!t~1P>n01!s7%19010610:105102107103109104108=21:P31@1<R:P:!s[$1!sk'b!uI%!t80f1R2P3M97R:#</45136:,36!sa$!vN2:521eW8W4X91X31X71X21X51X:1X61!s}1P2P3O9!u&JW01?63#1=217^00eo"). Qed.

  Lemma cp1_rel : forall f ob', FR f ob' -> cp1_ok ON (fset_ob f ob') = true ->
    exists ob1, cp1 x (fset_ob f ob') = fset_ob (cp1 x f) ob1 /\ FR (cp1 x f) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##RFp'0h03ob1h11Ch24__x1h32CFh41Hh5!s6#2h61mh71nh82AGh91Lh:7__arithh;4__ffh<8__varmaph=5__with>1ii001ih?2C0h@2C1hA3CF0hB3CF1hC!t%#3hD5heq_vhE1zhF2HvhG1fi011fhH5fbitshI5fdisthJ5ffromi02!s/%hK5fholdhL3finhM4flenhN3fobhO3fophP4fouthQ3ob'hR1vi036f_!s{#i046f_!s}#i056f_!t#%66f_!sx#i074f_ini085f_leni094f_obi0:!s-#pi0;5f_outi0<1xp;2p;1p;3p;9p;4p;7p;5p;8p;6g012Gj2RTg00f;j1:!s/#@oj1=Tg0147j37!s8#?>j23!s8#60j2V!s/#7dj2>!s/#9QR0j21!s1#0Wj1Z!s:$lj2Q!s^#GQl94!s8#:Jj3P!s8#OFj1i!s/$dj2J!sA$mj1K!s/#<`j1d!sA#ZUj2;!s8#>Rj2M!s/$oj2D!s/#?Kj2_!s/$kj29!s/#@Gj2^!s\#B]j3E!s/#C7j2I!sA$gj1]!s/#AGj1\!s/$gj2L!s/#BEj1[!s/$cj4T!s/#CAj1z!s/$_j1y!s/#DJj2S!sw#W3j1x!s8$mj4C!s/#EXj1w!s/#F:j2v!s/$]j7t!s/#GAj2r!s/$cj2q!s/#HOj3p!s/$nj4o!s/#I`j5n!s/#J;j1N!s/$Zj2O!s/#KCj1h!s/$aj2g!s/#LBj3f!s/$kj3W!s/#MTj2e!s/#N@j3j!vP$0j1k!s8$`j8l!s/#P]j4m!sA#5`j6X!s8#RMj4U!s/$hj4c!s/#SBj2Y!s/#Tnj2b!sS#R2j3a!s8#UHj4s!s/#W4j7`!s/$Xj8u!sJ#E@R1f1R2,Y1f0R33Ep=8g00[2R4g01X<R57E3p=0!wP#QR6?E23p=?g003\R7/b3p=A!sN#\R8/M3p=5f2R91;23'Qp=6Aa1!sU#2P1P9P2P3Csp=<1D83p=BAE!sB$@1Y13p=HP2g01Y:R:!s,#YR;P;g01Z9R<P3!s/#YF`p=Gf3R=P:P;P;P<!sx%Gup=F1R23P0%:9%=9R>;72p,2ONR?,8>13=9,V?#0p,1xR>f5R@f4RA'3'>1>>@RB/33'?1RB3'1X07#A[P3%:A%=A;7=%=@/8?f6!sL#@!sl$P6%:3%=3f7RC37%=2!sF#9RD,39RE#:RF#5?6F!v=#E^RFP4%ZEP5%53REf:RG,3=#:763n0110<000210100!s'$'Q#0f;RH,3A,>!tj#ARI!tj$%:I%=IRI;7318I?'1!tw&]1]9]8PCf8RIPCPBP@PAP=!v4%M94RJ#:%=JfHRJ37PDP!sJ2M94#=/8?PG!sB3M94fJRK'3RL#:RM!uG#M?P!uB$LP5PH!sX3!sV#KRL'3#:96E!uR<%5G?6G?RM!sq#PAP5A6E3H!sT7RN;P3%0M%0N'1P0%5H?6H!wB#!s_#@P5f<RN!t8;#0f>RMf=RO!~G#XRP#iRQ'JRRPN!u0'%KCRSfNPFP1PC%d>RT/23RUfORV/2!s{87<OM94PMP!sl-PS!w+$'?!sn%PU12C!sc89<BORS=7R318S!x+,P3%5O?6O!uN'IP5f?RS!uN=%5SRR1;S?RW;P2%0R%0W!v=#f@RW#5#01;W?#0fCRRfBRX/JQRYfARZPWPSPMPO%KNR[fSR\!t~$NPUfT!ud<X!ud#RPYP!sd+P[!ud/N!ud#N!ud:HXR[=7Y318[!ud1X!tr#R!uf#01M23#01D92[R[1D231M92#0RY[1D=9\Y1_23P2n2!s{#!s#$12!s-%0X61X71RYP[^61^71R[P3P8fEROP9O3%BOP01;!t'$9!t'#M19231;!t'$S[19=9\S1^!t'BSPM!t'&MP3fGRWP?P=O319W!uu#!ws#3!z|%KRE!wr9!vD$2PUf\R]!w+'2!sK1!sI+DR^!z>#_!sK7'@]3PXAE45512T2,I1W3X>1P3O1%0E%52RE1;2LRT!|?$E%0T!|?%9#0fLR0,;!s/#^/2=fF!{L#='@!wO#A!wO#@V#0PYP!v]$PC!v[%C!x[$3PDP\!ug%D\fefM#H'8%B3fUR\,93'1fg/2212V2'@[^>1P0PGg01[9RV#]RM%\VRSP11L19R[P2%[1CT%z1RY%y1REP11S1PR`!sW#eRa%xP,S1RbCC,GERc%w;RdP!sK#v18g01\LReP`!sC%fP!s@#!#8J&fPcFtRcCFCF1rE<R<P3P91I451q39#0dAp182CoR8b;b<b=X21X511932%B2R5%B9199='1[[^21^51P3P\PHP2P=O4b:DnbBb4bAb4WBWAP2P3O!yF1!s/&b3!wU+!x+$1!x+,1!xQ#DO1!xU$XPUfZ!xv?X!|_#X3!xq9P!sk%R!sJ#R!sJ8R\P01JLQR4PKfIR;PJPWPT%KOR:A<]L2!~,#0P4PKP!sA&P:!~,&R:!t&$O!t&#O!~/:^LR]=74318]!~/,XE1P\P1P7A<^L2R\!sG%\?'1,1:X07f[R:?<K3R\PL1JKQRQ!tJ+O%K^P\M94RT/?TA<RK3RW=7Q\RQ%HWRW/@?R\'11I6TPQP\PKPRP:PKP3PX!t{$^PUP!|<8R_,I11@3_R_eR^P_g01]3RX#NR\#N#N,O1%hP,g11O1\5f!s,#X5W15W1!sO#R'e=jVMPSP1P[P21L1=CTPY!zK#P`Pa%k!zg$P!zJ$!zH$!zN%1Pbg01^>P!s@+!zR$CFP<P!z:0XC!z=#91@=A%B=19=A'1[\5!z>&^C!zA#?%HOP0PAPBPRO6b:bDP^P_PMPS1L12PY!tY$!{w'!t/01D33^2!sj#0O1!s_#GlP1%HR1@3?!wq#ZPW!yY$KP3CmEXCUCUCcbR!yo,:!z[93EXbFb@b4b?b4W@W?!{s>1W3W1!sF?!#<',!#>{%!xs#D/30!#A#$D!s2#!#A##D%=DRD!#A##D!z2,eW1W9W8XN7XJFXO1XI1XM1XH1XK1XP1XL1P!#A?3O9!}P+19110710;10610310810410:105109!sU&313IC!t]%I!#B^%1RI3!tP1!u[=W4XQ7XG6o"). Qed.

  (* [comment removed for export] *)
  Lemma loopZ_rel : forall (step : ffs -> bool * ffs) (ok : ffs -> bool),
    (forall f ob, step (fset_ob f ob) = (fst (step f), fset_ob (snd (step f)) (f_ob (snd (step (fset_ob f ob)))))) ->
    (forall f ob', FR f ob' -> ok (fset_ob f ob') = true -> FR (snd (step f)) (f_ob (snd (step (fset_ob f ob'))))) ->
    forall k f ob', FR f ob' -> loop_okN k step ok (fset_ob f ob') = true ->
    exists ob1, loopZ (Z.of_nat k) step (fset_ob f ob') = fset_ob (loopZ (Z.of_nat k) step f) ob1 /\ FR (loopZ (Z.of_nat k) step f) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##R|p'0h03ob1h11Ch21fi001fh32Esh41xi011xh54__x1h63ob'h73HF1h87__arithh94__ffh:8__varmaph;5__with<1kh=1pi021ph>1yh?2HFh@4cstrhA2C0hB1HhC6HshapehD5HstephE2IHhF1ci031chG2f1hH1mhI1nhJ2obhK2okhL4!sR$M1zi042a'i051bp;2p;3p;1p;5p;4p;6p;<p;8p;7p;Bg01^eR0j2xTg00?>j20!s/#B]j33j1uTg012Gj2=!s/#_ER1j14!sF#1fj5U!s/#C7j29!sC#RMj4Q!s/$hj4R!s/#>oR2j2@!s`$ej1I!s/#@gj1_!s/#AGj1^!s/#BEj1]!s/#CAj1\!s/$_j1[!s/#F:j2O!s/#Dmj4B!s/#GAj2Z!s/$cj2Y!s/#HOj3X!s/$nj4W!s/#`Cj4F!ti#;aj5N!s/#5`j6A!sA#J;R3j1?!s1#:Jj3w!s/#9QR4j2M!sN$Dj6V!s/#OFj1v!s/#KOR5j2>!s:$dj2L!t-$nj4t!s/#aQl<J!s/#b6j1n!s/#Agj2m!u#$Jj2k!sA$[j3j!s/#c>j3h!s/$aj4G!s/#?kR6j2E!s1#EXj1f!s/#WXj8i!t<#=Oj5P!s8#dAj4e!s8#6>j3l!s8$bj3K!s8#@oj1d!s/#:7j4c!sA#Tnj2b!s/#e?l<H!sw$4j7r!s8$dlBs!sS#[2R7!w~#QR8f0R93lp=<AK789#dp=5f1R:9K78/09p=:P7P8P:P9CGp=;g01X<R;9379p=2!sY$p=CP8f3R<f2R=!sO#DUp=!sZ#!s3$Ccp=1f4R>10<=5381=:9'Mp=8g003\R?/b9p=6A38=:/M9p=TA38:9p=Sg01fJR@g00E@RAP!s$#1P1P<!s}#g01]3R!zu#X\RCP9M<Hp=a!sJ$2P>P2!sL$CP:PCP!sD$Jp=`!s\$Y:R2!s,#YRDPDg01Z9REP9!s/#YFrp=DP@P@!sm$3!t;%!tS#i!u?%!t2$q!sE&!tZ$f5R1P>!t`%!sF&p!sD&!s$%5P9P:P=P5P<P>P1f6R5f7R3f8RFf9RGMBsp=o!sP$6P1P6P>!t~$!sv+Jp=g1x78R6\8P7\8P<10:9RHO1RIP<P:O1RJ#<%5I,:J';536^J?^2!w$$RJP>10=:RIO1#2!tO#O1#CP5!wK#RKO1#5'=[[^6!sV#P<PFP3PIC7#2%41RLf:RM10><RN31A1LM>RLP9PLP9D8X0?#6[\J!s`%RLX<@P8PBP3P5PIDU#2P8PKP:%4BRB?1M1ROP9PO!s`+X28P!u=$1>?THJ!s:+?PNP>P9!s&#!sP$P=1SKK1=<=198KP:CQCRA1BF<!t;$FP<1@BC1@CC!t-#X4ARP1@:9#IX>AX4APBPPPP%49,9AX4@RQ19ACRRCaPRD`g01[9RS#_RT%^SRS%]A%\ARU%[ARVPA1OACRWg01\LRXPWCB'D1ZVERYP9P=197;1Y9=#2dAXAC:CWRZb9b:b;!uZ#b8CFRODNEA!ty#K!ty&KP!s9$W1X?JX6?X28%?>PGPF!w7%PGPK!x>$0!|u$7PM!s6#P7P7P:P3f<RKf;!u[#C7P;n0110300020000n20!s6#1000120103104RB;w9%2I%2B'MP4PMPN!xn$!t''O!s6#!t'&Ff=RNPK!t%K#2%?F#4R41051RB71NA14N5R4P9P4!xO+P9PKPB!tB/f>RB1035!tF+Of@R4f?RI!tHMP6PI10F3O1R[!uB+9!sv&NfBR\fAR]!svMX=!tw#IPFO1R^#<R_%5[,:^R^';PN!{s#O2EV!t,$_PMPIPBP^!t%5!{R$!t[%8P410GFR^O1R_!#6,$%?N#4R[g00WXR`#vRa'>?1\9P9!sl1Rb!tq7P:A1[\OR[P9P[!|L2!tA+PG!v-$!sg9!sL'\10OM!wB$!tc$I#4/>afDRb;1!tZ5c!sq7!}_06%<[%5_,:[';!t2+:Pc!tRAPO!tx$!sL8RcP9Pc!uZ,=6%4ORc%?ORH#4Rd/>aRe53ARf1LcaRg!s6#h93AcPAPA%uARiPPPiA3A!~^-cPc19AcRiPePhP!s#%APAg01gM1>:9Ct!~x#HAXIAPdPg!sF$QPHPg1L9aRH!si#OPcPiCqEpRiPaPa19AaM:oM<J%nORQ1@CcRcPTPS1mA:RhPUPA1kA`R`g01^>1OAaRe9jA`Rj=hAeCB,DVPYP!#33%X5A1>Ha93A9^5AP9%4NRNO1b8b@CFPfPA%4K!vY#fCRf!~|$H#<Pf10KOO1#5,:HRO91:fPO!x,1!w6+H!x\%fERO=1<!xU4!wL8eP9Pe!wL,MAPBPM!#4U#<O4P]PM!#96#]10MG!#94$P[P61969A36H9!tI&O!~Y#=36!}Q$%<:P]fFRHPOPH10IB!u3%:!|X7%C=fGR[104I!t+&7P8%<>%4bfIRI!~\#\]!s@#RM,:>Re31Pe!us:>!{Q&4HfKR0!{L6!uuF]7]1]3P:fHReP]O11;:9536!uL#1;=:R]#<PbPIPe1:]M!uF71;<=#CfJR]10f\!uI'fLRf!{q#1;9>!su&P:PefMR\Pf!}`#H!xO$R\,01R!s~8!uR$<%4]R]fO!v6%e[!vv$03!v48!sV$A1]I3P3!~K23P9P3!ui,!ug#>P0PbO1R3!s^$;P<CG!tv#[PfP0!z?#Ob!tn$O,0>!#:Z#[P1P\P=P9O4W1W!s\$g01h1!s_#9363A37;;P?fN10[H!tu%5!#AK#5!#=~&\1SMM1=1\198MP=CQCR!sp#!ty$5!u<+=P:O!ur$1;1>RM#<%4[R[1:MORM71fPM!ul61A1[f>P>!ul2!#6P0eW7!t=#XG8XF!wR#9O2!y5&2!y5$!tT#100!#@$#=O3b3b=b7%?K!#6D#P9EVbBP_PB!|6#O2EAA1d4GP8PdP4PG1ECd1ECgPP1E!#4J,R!#3x#iEgPQP!#3H#PhPUPVP2PDPDPEPAPWPXP`!#39#%fD!s6#g01[ePj!s9$Gi!#3N0@C91L:a,EC[!#3R#PN!vJ#!#3Q$RNDP!tc%^!tc&^P!s9$b1W1WA!uf-0!s#$12!s/&!sF#!#@='XE!#Cl#9CeX<@WDWCWKWLo"). Qed.

  Lemma cp1_shape : forall f ob, cp1 x (fset_ob f ob) = fset_ob (cp1 x f) (f_ob (cp1 x (fset_ob f ob))).
Proof.
ltac2:(KReplay.run1 (kr_t_InflateGarbFast ()) ["FastRel"] "p'0h02obh11fi001fh25fbitsh35fdisth45ffromh55fholdh63finh74flenh83fobh93foph:4fouti016f_bitsi026f_disti036f_fromi046f_holdi054f_ini065f_leni074f_obi084f_opi095f_outp;2p;1p;3p;9g00?>j20Tg017dj21Tg00@oj12Tg00B]j33Tg00GQl95Tg00C7j24Tg00CQR0P0g003\R1p,1xR2f1R3f0R4'0'1R51123%25'0530]0P4g00E@R5g00E^f9f8R6f7R7f6R8f5R9f4R:f3R;f2R<P3M95R=,1210=4,12#2'0,40X01X81W4X95X35X75X25X55X:5W6P6P7P8P9P:P;P<P3P4O9n01100000190105109104101106102108103107W1o"). Qed.

  Lemma cp1_rel' : forall f ob', FR f ob' -> cp1_ok ON (fset_ob f ob') = true -> FR (cp1 x f) (f_ob (cp1 x (fset_ob f ob'))).
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##,Ip'0h03ob1h11fh21Ch31Eh41Hh52HFh63HF1h71ah81eh93ob'i001xp;2p;3p;4p;1p;6g012Gj22Tg00?>j21Tg0160j29!s8#B]j33!s8#hQj4:!s/#7dj20!s/#9QR0j25!s1#TnR1j28!sW#@oj14!s:#jFj27!s8#5`j66!s/#CQR2g003\R3f1R4f0R5'!s7#[2p,2ONf2R6/14'9g01X<33f3R7P6P4P5C:p,1xR6f4R8/17'01068R9/155321295'5X03,83P1P3f5R1/18,06R91061R:!sN':!sN%%49,2:P5f7R:f6'1,06106:!sv1P0f8R0/1:!sD%0!sl#4!sl%4f9R!s=$1:0,06#4'2P5f:!sT//17532f;R7,06/28P2f<R!ta$0/11R:f=!tm$%45'2X12P3P1!tE#X73P5%4:1701E6118!se#P4E6W6W3!v##O2n20010!s#$12!s-%0W4X0!sE8!s0%b8W2W5W9W1o"). Qed.

  Lemma cp1_ok_ob : forall f ob, cp1_ok ON (fset_ob f ob) = cp1_ok ON f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##'lp'0h02obh11fi001fh26f_bitsi01!s0&h36f_disti02!s0&h46f_fromi03!s0&h56f_holdi04!s0&h64f_ini05!s-$h75f_leni06!s/%h84f_obi07!s-$h9!s,#pi0!s=$ph:5f_outi09!s/%p;2p;3p;9g00?>j24Tg0160j20Tg00B]j32!s/#GQl91!s/#C7j23!s/$QR0P0g003\R!s,#[2R1p,2ONR2f1R3f0R4'4'0102332]0P4g00E@R5!s,#^f9f8R6f7R7f6R8f5R9f4R:f3R;f2R<P3M91,02,31X00X80W4X95X35X75X25X55X:5W6P6P7P8P9P:P;P<P3P4O9n0110!s##1901051091041!s;#6102108103107W1o"). Qed.

  Lemma copy_op_rel : forall f ob', FR f ob' -> copy_opG x ON (fset_ob f ob') = true ->
    exists ob1, copy_op x (fset_ob f ob') = fset_ob (copy_op x f) ob1 /\ FR (copy_op x f) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##B+h01fh13ob1h21zh34__x1h41ah51Ch67__arithh74__ffh88__varmaph95__with:2f0h;2C0h<2HFh=3HF0h>3HF1h?3Hgth@3HlehA1ohB2obhC3ob'hD3ob0p&0p;2p;3p;1p;5p;6p;4p;9p;7p;8g012Gj23Tg00?>j20Tg01l>j3l!s8#nij11!s8#7dj25!s8#OFj1s!s/#_7j24!sA#9Qj2:!s/#n4j1K!s/$Tj1vj2E!s2#60j1uj2r!sY#1fj5TTg020Nj2I!s8#5Dj6Q!s8#2Cj2p!sV#>oj2A!s/#?kj2D!sA$hR0j2h!sU#C7j2G!sC#RMj4e!s/$hj4d!s/#@gj1c!s/#AGj1b!s/$gj2a!s/#CAj1`!s/$_j1_!s/#DJj2^!s/#F:j2]!s8$mj4F!s/#EXj1\!s/#GAj2[!s/$ck20!v5$HOj3~!s/$nj4}!t_#;aj5Z!s8#_Ej1|!s8#@oj12!s8#^ej2y!s8#B]j36!s8#jFj2U!ul$`j6<!uQ#3Bj3O!s/#5:j2P!s/#71j4q!sJ#f;j1J!s\#47j3X!s/#SBj2R!sJ#8gj2o!s/#:]j2n!s/#<Rl9m!s/#>Ij2k!s/$gj2S!sn#KOj2j!s/$lj1i!sA#@Xj2H!s/#A5j1V!t$#caj4Y!sJ#:7j4w!s8#Tnj2x!s/#W4j7g!s/$Xj8f!sJ#6>j3z!s8#dbj3{!s8#[2R1f0R2g01X<R336p=Cf1R4/j2#ip=8%1!sA$\R5'Hp=>P1!x8#QR6%V4P2CYp=;P6f2R7P!s5#wp=?A6642p==g003\R8/x2p=@P4g01Y:R9!s,#YR:P:g01Z9R;P!t+#ZYFgp=Lf3R<P9P:P:P;P!sw$Gfp=NP6f4R9P<!s9%E<p=B1H25#Vp=WP1P6P!tW&9Az162p=MA{!s-$7!sL#p=t1342R=p,1xR>p,2ONR?1074R@3l#Cg00E@RA%1<RB15>2RC%1!s;#WXRC#sRD'8'4RE#>/;EX06REf5RF/09RG5?4%1FRH??EFRI/02'=13I2':X18#@X2APA10<7RI#1RJP6%K2%v>RK%u?RL109<RMDT#C!sN#2PB1I<7RNEQ!sN#BPKPLPI!sD#%19RB/p51AB51D5B'hP01AH!s2#Hf7RH#1R0f6RB,0HRO7?ERPA?0EHRQ!t]&Q!t]'P2%1BRR/A5POf9RS#1??ESRT/02,=413T!u-+06PHf8RT,0SRU1042RV'=/:=!sD+810TH10T!t/$!s^&PB1=OO13HB1G6OPFCeCdPQP6P0PEPHg01[9RQ#cRW%bQRQ1aA4RX%`ARY%_ARZPA1^ACRCg01\LR[1]A5R\CF,LZR]%\:R:P]CN1[Z;!yD#P71G1320027#CdA~A54C}R3b7b8b9X3A1A251A45[^3A!ul#TP4O2RTb6R]DZDBPP!td&OP!s6$W@P2O11D5RPA%K0RR#|A?4EU!s'#SRS!vf&S!xE/KPL15>4R!s+#VRK#2RS'0RE1y16R1%12RU/8D,42R]!yL#]RO15>7RP%1P/8D'4R^#1#WR_/9^R`#M%7`%7O#2'0'936!w##A%1L!s[$@#2R`,0P182DRP'4Ra!sw#a%2a,0^,9_561X2A18ODRO,4LRa/0SRb%tU/;2%22RU!sM,!w~#PS10^`R`!sk#`10^2!sB&48%1a!t`%b,G1%2b1UaSE<14EOAOLSODB%1ERO1IL!s<#8OD,4E!{y&RE19_aR_!u>#_%7E!u>%561ePK1P42DB1E>VRV1E>4RK!sL#K%7V!sL,XB8X:61r?@#C15><R@15>IR1#!z5#0RK15>9RE%1E/8DR_!uy#%2]'3!vE&@R]15>M#2RO,0E/4P#2,3a!v2$]DR],4@RP/0VRS13aU!uz%V13a2X48!#3T&Cq13@VP8%2E15>FRU%1U!wm$#J15>G#2RG7X21RA2=6A?':!sa#A%JE%2URU=X2G1RAU!sA&!~%#%Ja1oE_E<%2a1n!s/#13aOeb>%2S1UPV!vu#K]AO@V]!vu#K1I@VE<P11P<7DB%>P/;P#7%11!yZ$1R1!w,#1#7#2'3e1E><#71E>I!s7&W;X==XD!vb#PRPHPBPFP<M9mP0PWPQPXPYPZPAP\!}8#ePC!|b$P:!s8#P[!s5&CNP;P!|M-D521A54!|M$Tb6,k0EQW?!|3#n20010!s#$21!s/#!s'$bAb5PJPNE<1S>M1S>9R>!|D&>!|D'eW5W<XC8X06o"). Qed.

  (* [comment removed for export] *)
  Lemma cp3_shape : forall f ob, cp1 x (cp1 x (cp1 x (fset_ob f ob))) = fset_ob (cp1 x (cp1 x (cp1 x f))) (f_ob (cp1 x (cp1 x (cp1 x (fset_ob f ob))))).
Proof.
ltac2:(KReplay.run1 (kr_t_InflateGarbFast ()) ["FastRel"] "h01fh11ah22obp;2p;1p;3p;6g017dj20Tg00?>j21Tg00@oj12Tg00B]j33Tg00C7j27Tg01jFj26Tg005`j64Tg025:j25Tg00CQR0g003\R1P0p,1xR2f1R3'0R4f0R5,13,02R6#2R7'1R81025R9,02R:f2R;,02R<,02R=,02R>%2:'1530X00P01024R:1028R8#2R?'1R@%29,1>9309X00P0102:R9102@R@#2RA'1RB%25,1>9305X00P1PA11;3,02#2,1<,02#2,1=,02#2,1>11>5530X11170B%2B169AE4P@15:?E4P81547E4P61535E4W2W0o"). Qed.
  Lemma cp3_rel' : forall f ob', FR f ob' -> ok3 x ON (fset_ob f ob') = true ->
    FR (cp1 x (cp1 x (cp1 x f))) (f_ob (cp1 x (cp1 x (cp1 x (fset_ob f ob'))))).
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##2zh01fh11Ch22C3h32C2h42C1h52HFh63HF1h73HF2h83HF3h91ah:3ob'p;2p;3p;4p;1p;6g012Gj2>Tg00?>j21Tg02ASj3DTg0160j25!s/#7dj20!s/#9lj2<!s/#:Jj3B!s8$QR0j2A!s^#71j4@!sp#@oj18!s8#5:j2:!s8#5Dj6?!sU#jFj2E!s8$`j6;!s/#B]j3C!s/#[2R1f0R2g01X<R33Cp=6f2R4f1R5/02'5p==1552=C13p=21052,04p=711!s0&3%82,>5p=4!sC##8p=9g00CQR3g003\R11>52p,1xR6p,2ONR711453D#6f3R8/14R9,571069!s/$'<R:A=7!s4#;B2%6:%69'AP0f4R9/18R8!sS%!s/%'<#6!s3#,27f5R8,069766A3689!s/#'4P2f6!s^,!s~#8!sZ#f7!tH#!sJ$!sa#8!sI%:,57R;!sK#:R:;B5%6;%6:!tK$9R0/1!to#2!tx$!s[#:R9!t>,90!t>+;!sQ$!sH#<R9=360!s1#=R:P9P0P5C@106:A36:9'4P3f>!sl$!sh#:R0#8'1R;f?R<,06R=!sy#1062R>,06'4X03P3P01272X03R?P5P;1:9:R:E?127;P3A36<9R;127>!sS#8%8;,1=R=1:<9E?106=!tZ#@R=!t,#911=<,96R<P4!tf&9!tV#<!tf$A!tR%!tk#11<=!sN#=9369R4!ts&B!w5$R@!s'#A!s'#B/4>!tq%4P!tj'=R=!tj&A118!t<#,1@!sr#@P5P2C@A36A@,4BP3fCRB!sv1<11B8!sX-936ARB#8R!tN%D!wC&R6/4!v-#P1P81>62X91P2%8;1E<8E;PB1:A@E;b8b2P4P=E;b7b2b3P0P:E;b6W3W4!tY#O2n20010!s#$12!s/&b1W2W1!sF@1W5W:W0o"). Qed.

  Lemma copy_while3_rel : forall f ob', FR f ob' -> copy_while3G x ON (fset_ob f ob') = true ->
    exists ob1, copy_while3 x (fset_ob f ob') = fset_ob (copy_while3 x f) ob1 /\ FR (copy_while3 x f) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##JQp'0h01fh11zh23ob1h32C0h41ah54__x1h61Ch72OBh81Xh97__arithh:4__ffh;8__varmaph<5__with=1bi001bh>2f0h?2HFh@3HF0hA3HF1hB3HgthC3HlehD1ohE2obhF3ob'hG3ob0p&0p;2p;3p;1p;5p;6p;4p;9p;7p;8g012Gj21Tg00?>j20Tg02CDj3s!s8#kJj12Tg01^ej2{!s8#W3j1y!s/#OFj1W!s/#ZUj2?!s/$0j1i!sS#9Qj2;!s/#n4j1V!sw#E>j1zj2J!s2#ASj3B!sV#1fj5\!s8#G<j2X!s8#5Dj6T!s8#2Cj2r!sh#>oj2C!s/#?kj2N!sA$hR0j2n!sU#C7j2M!sC#RMj4l!s/$hj4k!s/#@gj1j!s/#AGj1h!s/$gj2g!s/#CAj1f!s/$_j1e!s/#DJj2d!s/#F:j2c!s8$mj4P!s/#EXj1b!s/#GAk204!s0$ck203!s0#HOk30!v=$Hnk40!vb$;aj5`!s9#_Ek10!vl#0B]j3!sV#0@oj1!si#0KOj2A!s/#]Ej2K!sT#jFj2U!uy$`j6@!u^#I2j3w!s/#Jkj2Z!s/#Lbj4v!sJ#f;j1S!s\#47j3Y!s/#SBj2^!sJ#NXj2q!s/#POj2t!s/#<Rl9u!s/#>Ij2p!s/#REj2[!s\#7dj2Q!t^$lj1R!s8#caj4L!s8#:7j4o!s8#Tnj2|!s/#W4j7}!s/$Xj8~!sJ#6>j3m!s8#dbj3_!s8#[2R1f0R2g01X<R333p=<f3R4f2R5f1R6/Q2'Q'Qp=5P1!x-#QR7P3%26/A2#R,K5CLp=9P1P7g01h1P2!s6#6P7P5P6P2Cop=>A3762p==g003\R8/|2p=FP6g01Y:R9!s,#YR:P:g01Z9R;P!tX#ZYF}p=OP4P9P:P:P;!su%G~p=aP7f4R9P4!s9%E@p=EAm172p=IA_!s-$7!s-$#4p=:!tg#!tW$Lp=H!u+%p=]%R2,K6p=G!sE$3!sE%81A62#Rp=xg00E@R<P!t30D1162R=p,1xR>p,2ONR?1056R@3s#<%24RAP11{17RB!}%#XRC#y#WRD%22RE'?RFP>!s$$2C5RG%iC#WRH79G%62n010!s#$2!s'#X07RGf5RI/09RJ5>6%2IRK?>GIRL/02'=11L2';X28#FX1<P<1045RL#2RMP7%V2%z>RNP1P1PFAB>?2P3!t-5F1094ROD\#<!si#2PA1X45RPET!si#APNPFPL!sD#%29RQ!y0#\RR'r1CQR1NRQ'nP01CK!s2#Kf7RK#2R0f6RS,0KRT7>GRUA>0GKRV!t~&V!t~'P2%2SRW/CRPTf9RX#2?>GXRY/02,=611Y!uO+07PKf8RY,0XRZ1062R['=/;=!sD+810YKR\10Y!t1$!s`&PS1=TT11KS1M7TPIClCkPVP7P0PGPKg01[9RV#jR]%hVRV1g<6R^%f<R_%e<R`P<1d<CRCg01\LRa1c<RRbCP,O`Rc%b:R:PcCa204`;!ze#P51M1320325#<dB!}l#6H01Rcb:b;b<X5<1C2R1C6R[^5<!uq#YP6O2Rdb9ReD`DEPU!tg&TP!s6$WCP2O11NRWP<%V0RW$00A>6GZ!s'#XRX!vl&X!xl/NPF%26RFP1PB1?D2RN!y}&@C5RX?9XHRG%6@RZ!xs1Re!sW#%25RU,?D!sY&5C5Rf?9fHRg%65Rh!sY2i#I%7i%:e'0'H53BX1<1?DF!z%$1PBP2!sm&LC5Re?9eH%6LRi!sk2j!sQ04C5Rk1]kH'GRk#8%64!sU2l!tB#l%:j!tB&P2%4X,0f1AEH,G2RE#8%4ERE,0k#8!tb#07PfP7%4eP8PF1A2H,G@Re#81AUH,G5RU%4eRe'0!sT%1<1xFHRf,K6Rk/02Rj%82%42Rl,0U!sw+8P210U6#810U2!s<%48%8j,MB%4jRm1Uk2RnE@1K[fRoAw62fRpDE%2[Rq1X62RrDDb7b8PX1Z56DE%Ig%7g%:G!uK#93BG!t{#61042#693BiX481MBZ%4@1U56E@%Ih%7h%:Z!sV&Zen011!vD&100b=PqPrDD1J>[R[1J>6RZ!vV#Z%:[!vV&eXE8X>7!wp#%2@,?D!~y#@!~y3#<PA!y_&QRQ!wj&9C5R@?9@H%69!sU27!x;$!z0'O!sO,O!sO2:'1!#4Y#PM!yB$N!tL#O!tL5!#4:%PPET!sN#1?DA!sP#L!tv6Q!z5&1!wb#SIRQ9B>?!sN6!to#6!to&KC5RD?9DH%6K!u@8!sO'TC5RB?9BH%6T!u@5]3P2!te#J#<PSPIP9P2Cv!s`&SC5RJ!s2&QC5RT#4'1%4B,0!|s'YC5RY1]YH'G/1E!yu#DP7!sB&\C5#4!zw$1Ue!v'#j11Ul!zA'1U2X48P8%46%SU?Y261^<2=3<?';!zO#S6%45RU=!s?%U!s?&1<P5%Sk1q6fDD%4k1t6fE@11k2ePmPnE@PoPpDE!yX%!zd$B1ZKSDEbAA9JJH#7A9TTH!uo#eW3A3133P8PI11K!t\$9%4Q1USIE@%6S#7%6Q!sP&!za1P6O1b=b3PMPP!zg$4#71J>L!sS&X@=XG!z_$WPK!vs$4M9uP0P]PVP^P_P`P<Pbg01[ePC!#77#P:!s8#Pa!s5&CaP;P!#6w,NR21CR6!#6w#db9,p0ETWBP2O1n20!x@+!tp$!s'$bDb6!tj&[>O1[>9R>!#6m%>!#6m&eW6W?XF8X07o"). Qed.

  Lemma copy_do3_rel : forall f ob', FR f ob' -> copy_do3G x ON (fset_ob f ob') = true ->
    exists ob1, copy_do3 x (fset_ob f ob') = fset_ob (copy_do3 x f) ob1 /\ FR (copy_do3 x f) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##D?h01fh13ob1h21zh34__x1h41ah51Ch62OBh71Xh87__arithh94__ffh:8__varmaph;5__with<2f0h=2C0h>2HFh?3HF0h@3HF1hA3HgthB3HlehC1ohD2obhE3ob'hF3ob0p&0p;2p;3p;1p;5p;6p;4p;9p;7p;8g012Gj23Tg00?>j20Tg02T:j3o!s8#kJj12!s/#OFj1H!s/$dj2:!s/#W3j1n!s/#Z0j1gTg019Qj27!s/#n4j1P!sn#V1j1yj2F!s2#ASj2xj3q!sY#1fj5Y!s;#G<j2M!s8#5Dj6V!s8#2Cj2m!sk#>oj2@!s/#?kj2C!sA$hR0j2j!sU#C7j2R!sC#RMj4h!s/$hj4f!s/#@gj1e!s/#AGj1d!s/$gj2c!s/#CAj1b!s/$_j1a!s/#DJj2`!s/#F:j2T!s/#b[j3_!sA$mj4G!s/#EXj1^!s/#GAk205!s0$ck204!s0#HOk303!s0$nk40!vJ$;aj5\!s9#_Ej1{!s8#@oj11!s8#^ej2z!s8#KOj2D!s/#B]j3!sp#0]Ej2E!sJ#jFj2s!v2$`j68!uo#I2j3r!s/#Jkj2W!s/#Lbj4p!sJ#f;j1N!s\#47j3X!s/#SBj2U!sJ#NXj2l!s/#POj2t!s/#<Rl9u!s/#>Ij2k!s/#Wlj2Z!s\#7dj2I!tg$lj1K!xE$Uj2S!sA#caj4Q!s8#:7j4i!s8#Tnj2|!s/#W4j7}!s/$Xj8~!sJ#6>k30!yZ#1dbk30!uk#0[2R1f0R2g01X<R334p=Bf3R4f2R5f1R6/I2'I'Ip=5%26/D2#K,E5p==P1!xX#QR7%26,S5P2CQp=<P7P5P6P2Cip=>A4762p=;g003\R8/|2p=?P6g01Y:R9!s,#YR:P:g01Z9R;P!tQ#ZYF}p=LP4P9P:P:P;!su%G~p=]P7f4R9P4!s9%E8p=A%K2,E6p=[B00172p=OB01!s/$6P1P7!tX$Qp=9%22,S6p=w1D62#Kp=v!sE#1S5!sG&J1362R<p,1xR=p,2ONR>1056R?3o#Bg00E@R@%24RA!|j#XRB#HRC,:6RD%n!s2#EP=!s$$2C5RF%g!s9#G7=FRF;<FX07RFf5RH/09RI3>%2H/:CRJ?>FHRK/02';13K2'7X18#?X2@P@1045RK#2RLP71:2CRM#P%y=RN1x=>RO1094RPDY#B!sT#2PA1M45RQEV!sT#AC#PPNPOPK!sG#%29!t;#A!xL#\RR'm1@AR1CRA'jP01@J!s2#Jf7RJ#2!sN#0f6RA,0JRS7>FRTA>0FJRU!tr&U!tr'P2%2A!sU#V/@RPSf9RW!se$?>FWRX/02,;613X!uI+07PJf8RX,0WRY1062RZ';/7<!sD+810XJ10X!t5$!s^&PA1;SS13JA1R7SPHChCfPUP7P0PFPJg01[9RU#eR[%dURU1c@6R\%b@R]%a@R^P@1`@B1T@C5_@RCg01\LR!s6#RR_CG,L^R`%^:R:P`C]205^;!z>#P51R1320425#BdB03@R6H02R3b9b:b;X3@1@MR1@DR[^3@!u|#XP6O2RXb8R`D\DAPT!tn&SP!s6$WBP2O11CRVP@%P0RV#{A>6FY!s'#WRW!vv&W!xj/!x$#!yb%6C5R!s2'ZC5RN#1'0RW1z17R1%22RF/DG,[2RY=<EYR`!sQ&5C5RS?=SGRS=<ESRS#O%6S%6`!se#'934!w7#OP7!sU&?C5#1P8P@%26R`1D2G,[?!sa%A=55GRT,wERa%1SRS,0T'9541X2@1v`GRb,E6Rc/02RdAJEF2%12RF,0T,9a!sL#07!s|#cRe10T6Rf9JE2%1f!sF,2@P8P219af10T2!s;&48AJEed,R1%1dRe1sc2RaE8%2d1Mc2E81EZbRfAr62bRgDA%2ZRh1M62RiE8b6b7A=WWGRW=<EWRWA=OOGRO=<EORO!u~#O%6W!u~%541ePN1W62DA1F=ZRZ1F=6RN!sL#N%6Z!sL,XD8X<7Aq=>?#B!#4+&Cp!v^&4C5R?!s2&KC5R1#1'3!s6&9C5RZ!s2&P!x0'!s6&HC5RW?=WG%1Y'3!vJ#Z!wZ+I!wZ'P`13TS!vG#d13TF!|9$P213T2X48P8%16%NT?X261U@2=4@>'7!s?#@%N6%15RT=!sA%T!sA&2@P5%Nc1l6bE8%1c1t!s/#13c2ePePaE8PfPgDAPhP!vk&!v?#94DAb@A=??GR?=<E?#6A=11GR1=<E1#6!uf#e1F=4#61F=K!s7&W=X?<XF!vX#PVPJPAPHP4M9uP0P[PUP\P]P^P@P_!}~#ePC!}I$P:!s8#PB!s5&C]P;P!}1-CRM1@RD!}1$Xb8,k0EVWA!|o#n20010!s#$21!s/#!s'$bCb5PLPQE81Z=P1Z=9R=!}$&=!}$'eW5W>XE8X07o"). Qed.

  Lemma copy_tail_rel : forall f ob', FR f ob' -> copy_tailG x ON (fset_ob f ob') = true ->
    exists ob1, copy_tail x (fset_ob f ob') = fset_ob (copy_tail x f) ob1 /\ FR (copy_tail x f) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##?hp'0h03ob1h11Ch22C2h31fh41zh51bi001bh62C1h72HFh83HF1h93HF2h:3ob'p;2p;3p;1p;6p;4g012Gj28Tg00?>j21Tg02Y^j3N!s8#kJj19!s8#@Xj2;!s/#A5j1:!sA#OFj1MTg017dj20!s/#60j22!s/#9lj2@!sS#G<j2K!sS#5Dj6E!sA#:Jj3O!sJ$QR0j2J!sL#71j4H!sL#@oj1>!s8#5:j2G!s8#ZUj2=!s/#C7j2A!s^#RMj4C!s/$hj4D!t&$`j6?!s/#B]j3<!se#[Vj2F!sJ#Tnj2L!sA#[2R1f0R2g01X<R33<p=3f1R4%92'=p=4!t0#QR5f4R6f3R7f2R8'13<1842'Jp=5g003\R9/L2p=61142,08p=I1042#>p=7A<542p=B!sW#p,1xR:p,2ONR;11843N#3g00E@R<%97R=P1P5!tW#\R>,;4#:!s6%0WX#MR?f5R@/16RA,0:RB'4RC10:BPBn010!s#$2!s'#PA!s621P5%9@/;>!su%10:@RD,4?10:DPD!sS2@!s61RDP2PDP2D5X09#6X4<P<1178RD#9REP1P11;2>#:1167RF,2;!s9$0:FRG!t0#2;GP3!sx1'@!s83#3!s}#2P=1K78R7E!s}&=!s}#2;D!sx&D!u&%!s7#!sxF%96!ug'!s$%2f6R>/1!up#2;!w-$!s{%!tu;RG!s}7!v^#P8!s+#f8RHf7RI'1RJ!wU#K!vo%KPK!vo2J!wT5!sh%10:HRJ!s]%J!sM4H!t]2JP2PJ!wN+]1P212;A!uQ$C12;B!v35#3AO=G2%3=%3G'JP011I>R0,2;!u>$!uu#0!uu<!ua%f9RG/1HRH!uX#=!ty%=P=!uH510:G!sG<R=!xK#!u2+!u0$H!tR%f:RH=I!sb'2;=!tV5f!wt#HPGP4CH!t+#11=H,7:'8P5f<!th$AI:H=RG#>'1RB!t\$4?410:4P4!tx5f>RC!uD#A,4?RJ10:A!|>3RKP2PK!{Y,35P5PG!vP$4?!u2#2!{#635P4PB1GH=R=!{#&4?B!w_7#3P<f=RB!yK$#9RL!u$$=?4f?RM!s;#N11MC!uX#1RO,0:PO!w564?N10:NPN!u12NP2PN!}d3B!vN#RH,1KRN#9RP!tl$=?211CB,7:,1A!}n#!}K:L1KKHRH!uJ&=?L12;N!uJ6J!|x-@!{y%N11JM!tI#M'1RL!t28!{t%fBR?!v,$fAR<,1?!us%!s9$AP?!uu5P8!|x#R8!|z3!x$2]2!z%$O#3PNPMP6P2!yX$N17:L!yU#10:<!w%$R;11<J!tx#<,1O!~-&#>R?!yg$4f!yG#!s:#CP2PC!y/09%>A,18P8P2!s&#!s@$P?1BBB18;?1A5BP2CCCDPK1GO<E?b9W2A<133R3P9PJPOP2!s&#!s^%M1BLL18NM1A5LP6!s^#W2n011!uX&100P4O1b5b2PPPHE?b2PGP=E?b8W2W6P4P2O2n20!v2'12!s/&b1W1P9P0PIP2!s&#!t=%@1BDD18>@1A5D!t=%X13!t>81PEP7E?1F:F1F:6R:P2P:!v#+eW1W7X:9X35o"). Qed.

  (* [comment removed for export] *)
  Ltac fobn :=
    cbn -[copy_op copy_while3 copy_do3 copy_tail cp1 place wrap32 zmask Z.sub Z.add Z.ltb Z.eqb Z.leb Z.land Z.shiftr Z.mul] in *;
    repeat first [ rewrite !fdrop_ob in * | rewrite !fpull_ob in * | rewrite !fpull2_if_ob in * | rewrite !fset_dist_ob in *
                 | rewrite !fset_len_ob in * | rewrite !fset_op_ob in * | rewrite !fset_from_ob in *
                 | rewrite !f_in_ob in * | rewrite !f_out_ob in * | rewrite !f_hold_ob in * | rewrite !f_bits_ob in *
                 | rewrite !f_len_ob in * | rewrite !f_dist_ob in * | rewrite !f_op_ob in * | rewrite !f_from_ob in * ].

  Lemma FR_eq : forall f g ob', f_out g = f_out f -> f_ob g = f_ob f -> FR f ob' -> FR g ob'.
Proof.
ltac2:(KReplay.run1 (kr_t_InflateGarbFast ()) ["FastRel"] "h02E1h12E2h22HFh31ah41fh51gh63ob'h71zp;1p;3p;2p;6g00f;j10Tg00B]j32Tg00@oj11Tg012Gj23Tg0147j37Tg01SBj26Tg019Qj25Tg005`j64Tg00CQR0g003\R1g00E@R2f1R3#0f2R4#032%14f3R5#1521f4R6/34P2f5R7#0f0R8%17R7;761627p,2ONR9522'5X72P1P7f6#0?7861628=229'5X31P8%16P3E4%06P4E41365eW2W1W0W6X50W4o"). Qed.
  (* [comment removed for export] *)
  Ltac rel_on lem HF C ob1 E1 HF1 :=
    lazymatch type of C with
    | ?g (fset_ob ?f0 ?o) = true => destruct (lem f0 o (FR_eq _ _ _ eq_refl eq_refl HF) C) as (ob1 & E1 & HF1)
    end.

  (* [comment removed for export] *)
  Lemma place_rel : forall f ob', FR f ob' -> placeG x ON (fset_ob f ob') = true ->
    exists ob1, place x (fset_ob f ob') = fset_ob (place x f) ob1 /\ FR (place x f) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "#$tPp'0h03ob1h11fh21Ch32C2h41bi001bh51Hh61eh72E1h83HF1h92C1h:2E2h;2HFh<3HF2h=3ob'h>3ob2i011xp%0p&0p;2p;3p;1p;6p;4g012Gj2<Tg00?>j20Tg02]Ij3z!s/#_=k101!sB#nij17!s/#`hj26!sB#`nj1x!s/#@Xj2u!sA#kJj14!s/#ZUj2!s\$Odk20!sy$b_j1V!s9#]Ej28!s8#>gj22!s8#_7j2=!s8#dRj3WTg01l>j3?!s8#I2j3f!s/#3Bj3p!sS#KOj2@!sJ#9lj2o!s8#f;j1T!s/#@oj1^!sS#fLj6\!s/#h?j4i!sA#m9j1d!s\#RMj4X!s8#B]j3Q!s8#:Jj3|!sw$QR0j2b!s^#j8j2q!t<$lj1I!s8#kkj1l!sL#TnR1j2w!sC#5Dj6{!s/#C7j2m!t+$hj4v!sA$`j6}!s/#[2R2f0R3g01X<R43Qp=9f1R5/@3#Vp=`1@53#Ip=5f2R61853'2p=B%T5%d3'@#l,66p=31665/=3p=~f4R7f3R8/=6!sa%'8!sX#A!s3$V!sT$;!t`#QR910867Q71<53'bp=>g003\R:/w3p=:!t9#9?86p=J1=65/83p=cf6R;f5R<167!t//3?p=CA?865/o3p=GP9P7P8P6P5P3E{p=L1@78!tK#<!s[-p=P1=8!s5-a10!tA'M1@65!sW#8!uK$O%I3,85p=e!s>,!t^#H1!tA#03p=j!sb#,26p=Fg00E@/m3p=_1m:3p=]10<7,2;!ue#5Q9!ue'R%T8%d6!vb%7=Q95/b3p=S1265=Q93p=h!t_$Q96p=g!tu%,86,28p=KAQ96!sV%N!s@$lp=nAQ953p=Z1m!sc#[P:!uw%Cvp=Y!v00}p=E%4!xP$Ip=t1@86!uJ#7/=!w,%s!vM/!sO''8,2;p=D!wS&!tU$r!td+9?78p=y!vo#!sW,p=U!wo&!sk/<p=k!uz#p,1xR=p,2ONR>10653z#9&01=R?%78R@'`RA!w/#06RBP2P9%x=RC!zd#\RD'uRE!s:$7<RF%4<RG'1RH15GFRI9B=5RJ?3JJP5n010!s#$2!s'#!sX#11CFRJ!s0$5FCRK/1GRL!s5$0<7RM200?CRN/`FRO;~KRP15GKRG5B=RQ#4RR,1CP=%VDRD,6QRQPCPRPCDARR?3RRPQ!t>-100PP!s622P9PH1`CFRP,6MRM/8IRQ,2=!se&M!t}1!sc1!sB01!sq$E!sw%A;<?FRF=B=I!so&F!un5P!uj$P!ua%6<ORO/=KRR=B=GRS#4RT!uP$16SDRSPCPT!uL$T?3TTPS!u<2R!uL86<P!su$IRS?3SS!sL0!uCBRSP3PSP3D>X0:#:X1!~x$RS/6AS!t-$2!ua$2%77RT%47RU'1RVP=P>P315UTRWCJP4!uj4211CTS!vJ$215TCRX/1URY!s^#1078RZ1`NTR['6S0215UXRU7cXR\!sU$2=\R\#4R]!v5$P>P\PDPCP]PCFC!t93CG!tK7P!to$1`!tQ#3,6ZP!ts6R]!vC<001#9X19P3PBAW8!v$#4DL!v&-48RA,1@R\!tm$B15A@RB!u~<@!u{%@CR^/1A!sY$SPNP@P^PAP^EPR^!um&^R^#4!t$#!um%^!um$A!umN!t^$A;SC@P!t]6!ufA167[RB/08RS!{G,%7;R@%4;R\'1RAA;;?@R^/0<R_15\@R`'8Ra!|R#b?3bbP_!ta4!~Q#@R_!~Q%@CRb/1\Rc!s5$=5bRd15\bR\!~@#e#4Rf!{n&eDRePCPf!{n$f?3ffPe!t%2d!{:1!u$$A10;<1`C@Rd'6Re=B=`!sd9!sb1!v#1!~;-A18^`Re!uV#!sm%^!uV5P!uR$P!uI$A;;N@R@/=bRf=B=\Rg#4Rh!uJ&gDRgPCPh!uJ$h?3hhPg!u:2f!uJ86;dRd!uB-d!uBMRfP3Pf!~:/Q02!{,,PH!}E%F7PI!|-6F!sJ$J!s+$L!yo$c3KGRf!zk&fRf#4Rg!zk'f!zk$g!zkNHA?=>Q!zcN0!}K'SAW78[S05!}K/!~R%A;7?TRT/08P!#4G9Q!#4C$PY!uI%SXU!{W$!uI#S!#74#U!uI'S!uI$U!uIJ!#3UA10R7RR!yt,f7R]#7RU%4]RS'1RXA;]?URY/0;RW15SURV!{}#[?3[[PW!u=4!|g#URW!|g%UCR[/1SRQ!zD%]NURg/0;/=[Rf15S[RS'8Rh!{-#i#4Rj,1CRk16iDRiPCPjPCCaRj!sD#l?3llPi!zE2!zU7XAB=5V!zP&5!up<!|l?X18YVRf!td$?3iiPY!u[5P!uW$P!uN$1=g[Rg=B!wl&[!#;z0[!|f$!vL%!#;z2g!u78;]CURU/8VRg!tR#!#<#$U!uAM!#<#4PM!zL-A!{D#a!{_8_!s+$c!}3%@<?cb\!#;@1b!#;@0b!zAIRb!tH%!#=3$P`!#8PR!|k%RAW<7PS06!|k+!~g410O7?cKGRG!u+&GRG#4RK!u+'G!u+$K!~jO!s^$R!#466!u&A10e<Re!|e-8RI#7RR%4IRH'1RK12=5RG?3GGS07A;I?RRO/0]!tR4!|_#R!#Ed%5RCRJ/1H!#5Y#9A;INRRP/0]/=JR\15HJR@'8Rc!yM$!zI&RY!zI/CaR[!{?,!zN3\!s62!u3#KA;ICRRS/0]Ri15HRRH!~]#!#E%$i!uz<!|o?K18OHRi!#Fa+O!uk5!#Ej$!xP$91=PJRO=B=@RR#4Rl!|o&RDRRPCPl!|o$!#3$$!#E[2O!uG718SHRH!tL,S!u;M!|i6a!|i-X!|i#3RS!y`8W!s+$Q!yf$h!s2$k!sU#j!|MFj!t+%10U;/8VS089?=>!|QWeAf^<`S09!#:>/!~p$e!~p:!}q-10d<!}sU10g;Rg!{o-9R`#7Rd%4`RA'1RbA;`?dR_15AdRe'8R^/0IRk!wf#!#?t#10_I!y6511CdRh!{{%dCRQ/1A!#:c$A;`NdRl/0I/=QRm15AQRA!zp#n#4Ro!yQ&nDRnPCPo!yQ$o?3ooPn!yA2m!yQ6bQ!}`#`CdRd/0I!yMM!{b-b!#Gt$?3^^!#El6!y0$9PR!{]%lQRl/8A!#Ot$_#4R^!u6&_DR_PCP^!u6$!ss5!t~#l!u6718de!#Df$_?3__!#C9OdP3Pd!#C908!y[-K!{?$iP]CM!z~4i!#7H%!s+#F!sN$c!s2$Y!z7#[!#70IKPS!{YWgAfU;VS0:!{Y0X!#DI%;!t|5!}c&!}&&!tp#g!{WSO]RO!{W-:Rg#7RX%4gRj'1RWA;g?XRf15jXRU'8RV/0`!#7=$Y?3YY10f`!y0511CXRY!{W%XCRc/1jRd!s5%jcRj!#X-#!y9N!s|#!#XW5P!tk#CXR_/8URU!tf#^!tf#m?3mm10_`!u~M!{Z-W12=VRV?3VV!#C:/!tB'!uL$P!uC$PgPNPXPcCORc=B=jRj#4RX!uI&jDRjPCPX!uI$X?3XXPj!su-!{L#c!s62!tM'URU?3UU!uy3!sT1!u71R_P3P_!#8:/\!yX-b!y0#k!{Q4k!sC$!#8-$R!#63#83A!#Pv#212=_!wi$!#I>'_!#I>O!tD$!s^$ePI!|t6e!wc?!{u'OApP]JS0;!{u+!}S418O@!z~$!u$#ORO#4R@!u$'O!u$$@!u$N!~v%H!~v7!s4>!|U$QI!#JW$!|U&;RH#7RK%4HR@'1ROA;H?KRF15@KRL'8Ri/0gRP!zm#!#`v#10Fg!t^4!|U#KS0<!|G%K!#B+#@S0=!s6#%4G!#F^%16GDRG!#F^$DA!#VB%G!ss2HPNPKPJCORG/0!t86P!to#CKRK/8LRL/0gS0>!#W8'10Kg!v'M!|Z-O12=i!#CE%!#`_5Q!uQ%Q!uH%1@@J,eGS0?!v4$!x7+16JDRJ!x7%DAR@?3@@PJ!st-!|I#G!s62!tL'LRL?3LLPK!u$<!|Y5KP3PK!#`Y0lI/8AS0@!|a-W!#8]7!sA$Y!s+$d!zS&3Rd#4RY!zS'd!zS$Y!zS7,o!#Bk9!t9#^!zON!|O+QAflIAS0A!|O+!~Q4!#O}#!tv#Q!#gE,!s=$D!#gA$!|KH!~,?1#9!vR&!s$#3!s+#f<Re!#J~$eRQ'1Rh!#30%?PR15QRRkCHPH!#;4811CRS0B!s1$5RCRl/1Q!sd&NPRPlCO15Ql;jHRl!uO&lRl#4RQ!uO'l!uO$Q!~tN!tl'!v,#!th:!uuB!zM#6!~v$>Rk!uo%k!uo$lA;k?RRA!ul$^'8RWf=RY'0Rd!{k#!#T7#10AYR[!te4!#N$$KP!#N$&L/1Q!#PX#9Pk!v$$LCORJ1@QL'e!~0#YS0C!sz#Q!|g&S0D16QD!#lo#@!#N&#@!sE#F?3FF!#lt210JY!s81!t6$!u3#CRRR/8^R^/0Y!#D%$!sh$10RY!v2<!#EI86!sz%12=W!tT&A!uk5P!ug$P!u^$!~=%!#S8'16LDRL!#S8$DARK?3KKPL!u,2J!u=7!#Fd,!#laNRP3PR!#3-']!{A&PO!}d#P!y73#9!}'&!{j$!sI#d!sI6!u~$f@Rd%7dRh7;?RP%4dRR/5h!y4$Jf?RL5F=!uT%10!uV0!vA'612=J!#sE%P!sF1RPP3PP!u&1!{B#YP?%7Y!t;#YRF/5PS0ECHPeCM#9PWPYPkPkPY%Tk#_%^k#]PeE\P3CiP=%7LRW9;L?Ri%4LS0F/5WS0G'8RbPk12=bRbP3PbP3FR!t@$P1P:PKPJP3!s&#!tU$fARJ!tM#JRK%4JS0H/5KS0ICHRb=F=dRUPUPU!sq%?3bbRb/031<b3DS!sx%3P=fBRb!si#bRU%4bR_/5US0JCHRcPJ12=cRcP3Pc!tS#P0fCRc!sR#cRj%4cS0K/5jS0LCHRX/0b12=X!s/#55h=1<X5fERX!sT#XRf%4XS0M/5fS0NCHRVfDRm!wQ#nPnPn!#Dc+Ro!tn$o!tn,AgnV8P=fFRV%7VRn7;?%4VS0OPnCK/<7fGRo!t2#oRp%4oS0P/5pS0QCHRq!|^#r/0<RsA3555RtfIRu%7uRv!sk$uS0R/5vS0S5B=Rw?3wwRw/03Rx1<w3Rw3N!#:a&%TrRy%dr'nRz,6rR{!s{#|AN5xw!sI'fHRw%7wRx!t%$wS0T/5xS0U!t%#}?3}}R~/0;10~3S0V1<~3R~!t-$1Z||1<{<%[|PrPrP<%_y%^r#]P3E\CX7Y<16szAWr<zDE10};R}P}P}Q0VP~!vB&eAF=qVP5DEW8W7P5P3O2n20!zy%1012!{&&W5X0:!sE71!s2$b6W2AQ244Rq10ikPiP3!s&#!y|$1Z[[1<AY%[[Pe!td#YW2n011!sh$!~j%5O1b4W!}X$!#@$$2Q0=!|,#Q0?/0gR[!#9F%[R[!#sf-[!#sfSOQ0>!#XcD#9Q!#;,$!#;}+PG!t]%C!tk%DA?=>@!tCJl!#m>E!#:H-15h!#WP#RR@!s;$dPNPhPQCORO1@RQ'eRQ/0LRA!#:F##4Ri,1CR~16[DR[PCPi!#9I#!#^u#!yS$P[!#6J010OLR!s:2!#:t$hRRRA;dChRh!#9O%LS0D!so+10hLR}!u<<!#7{&!#9D$@!#8v%Q!#;='P=!#;<-!#D~'!$%,2!#_r6R!#8v#!#_m$h!tO?!#8h915PCRR/1F!#6q%NPPPRCO15FR;je!#[W#!yu#R!#an#!#@='R!#@=N#!#;a$!#9\,ARA!s3$~!s3#i!sV3Ri'o!#9}:!s+$bPNPU!#p%#~CORG1@_~'eR~=F=J!#P+#Q!#To0Q!vq$Q?3QQ!#[&210GJ!wn;12=~R~#4R_!su&~DR~PCP_!su$!#[D$~!sc2!#Ih1RGP3PG!#:x4LPNPW15WCRGCOQ0F/5G;jk!#k91~!w3'!#k9$~!w39#9A|Ai3%9A%9i'bP0PJPNPK!#NX#iCORAQ0H/5i;jdRi!~=#!vg$2!#Lq$!t3/i!t3=!wB&cPNPj15jCR~Q0KP~EPR~/0b!|]%G!vF-!#O`%!vF/!#Lx5!v}+G!v}1G!s]$!#lD#!v}3R~P3P~!vm+!yb%i!uH%PmPN%7mRi15iCR~%4mS!ts%=F=c!t6-P>P~!ua$G!ua:XPNPf15fCRGQ0MPGEPPmPXPXPm%TX#_%^X#]PcE\P5CiP=PVPNPn15nCRnQ0OPnEPRnPX12=nRnP3Pn!#?K0=PoPNPp15p!sV$P!sV&V!sV4!w8$wPNPx15x!sR$T!sR%=F=o!y5-!w4+~!vU$~?3~~!w4:n!#f>#!w4'!#f>%!w4/!#f>1!t^'!w4+P=PuPNPv15v!t`$R!u4&w!u41P0fJRn!wT#nRG15G!wT$nS0R!yI'u!xi%!#@^&~5!to#fLR~!sZ#~R_15_CR_1t~_DsR_fKR~5F!$85-!#6&#@!$811@!uj8!#[t$@!~n,R!#6a1!#oU1!#5{1P3AgQ_8P=fMR_!tl#_RQ15QCRQP_PQFD/<7fNRQ!s@#QRR!#L`#R1tQRDsRR,2=/0<!#Yu$%45!tS+5DRz!tS2z!zC1!xj$=fPRz!t##zR@!$0,#@PzP@FDR@#4Rz!#MA#T16@DRr/=CRs15zCS0P5B=Rz?3zzPr!uO2z/03S0O1<z3S0M!#Bb+AF=R_S0HP!$4j#3!#Sq+3!#Sq<!#Tw$`PQP!$'+%%4Q!#TRG#!uN#ORR!uN#R!vi+R!vi#RQ/6D/0;!$%~%=fQ!w8'z!uR#RzP_PzFDRz!#3o%RyP=P5PC!yC%CrR|?3||!#eg7y16zDS0F!vG#z/8_R|,2=R{?3{{Q0F!vF2{P3P{!#Y^0Q;/6!sf#!#@n$T!u[#1=3CQ0P!#r#4!#|X,Q;DS0C!v?,!#<'&1=R!#:2$y!sc510s]Rs!ux&R!yp2PQPRFD!#<w'R{!v^#S0B!#i/#!#:}#!#wx$/0!#is5P{P=!w[#Q0BCrR`?3``!{cB!ur$r]/=C!#X$%Py!y/&_!un=sApr]CS0>!un%!vM&Ps!vK:10|IR|!uf&SRs!uf#sRr15rCRrPsPrFDRr#4Rs!uf#RQ0716r!{Y#!#ad7RPrPCPs!#Cj#s,!#z;'!{p3rP3Pr!u\1zI/8_S07!u\${!#p44!uT'|AfzI_S0P!#]P%yA?=>|!{L6{!#@~+!uv$=fTR{!uS#{R|15|CR|P{P|FDR|/6DR{PCP|PCCURy!#Ze6!#A2'=fV!~r'!#5{%PzP_FDR_!sl#z!#<b$CUR_=F=YRI?3II10z!#Xs66!#5r$!#=2#z!v>2zP3Pz!#@B+3!u9&sPg!#T$#yPHP|P|PH%T|#_%^|#]P;E\R|!#T&$P=f!u=#N%7yRg15gCRgPyPgFDRg!ts#y!$8W$CURgPe12=gRgP3Pg!#;l0IP!#mO-P=fW!~j'I15ICR!sF#IFDRI/6DPCPI!sv$I=F=kR_P_P_12=I!uu%RI!#RV#I!#TF-P=fXRI!sv#I!ve+I!ve+!vc,PL!vC%!tY%FRP0P=fY!tXG/0d!tQ%!#;%&I5P=f[!tCG=F=bRIPIPI!wh,Rg!u;$g!#Tk-I_8!u@$\!t^:P!t]&Ek/<7P=f]!tKG!|B#I/0<Rg!t&$_!}F'!#7$&s!#7$$!t&$z!t&#!#9b$!#9R#Rs1<z3Rz5Nt!|f'%TIRS%dI'nRr,6IRR!t%#`AN5sz!sI'!t6$^!{;'s15sCRsPzPsFDRs!t6$s!t6$s?3ss!t6#;10z3RQ!t:%!#U@%``1<R<%[`!vU#P<%_S%^I!#U@/grAWI<rDE10s;RsP!s$#QPz!#U?,_m!#U?#<W:!#U??>!sE,1!sE,!#U?'310yePyP3!s&#!#U8$0{HRy/Zy1<{H%[yP|!ta#HX3q!#U>/1!#U>$b3Q07Q0PDE!s0#BQ0>!s0%FQ0CD!#n|#10@]!#>A#]!#?5%@!#AA$]!#?5#]?3]]!#AA2Q0OQ!#>0'e!su#H!#W{f3W9!se=b2W210AdPAP3!s&#!#X<,OL%[[Pk!u}#LX2q!#X=<11P!#QK&CPPQ!#a3&!#5t5l!#6l+Q0D!#Wk6!#6A&A;bCURUQ0J'8R4!#P?#!$4e#10UJ!#9H5612=4R4?344!$>=2RUP3PU!#OA6CPWQ0GCHPk!#6-#^PLPdPdPL%Td#_%^d#]Pk!#c0&A;JCKRKQ0I'8RJPd!#dS$!#bf$!#5h-lP4P3!s&#!#5h$cPCPjQ!#aV#j!#38#bPb!$/>#jRj?3jjRj!#38#j!#5M/mPCPiQ0K/5iCHRiPc!#Ok$!#\}$!#55#XPCPfQ!#b##f/0m!$I?$!#4r&f5PoPCPpQ!#a;#p=F=VRVPV!#L&#pRp?3pp!#bD6Vp8A;wCxQ!#`B#/<7PuPCPvQ0SCHRv,2=Ru!~u#xP=%7~Rp9;~C%4~PpCK!sz&p/03R~1<p3Rp!#3c/uRt%du'nRV,6uR8!sl#oAN5~p!#3c+A;nCGQ0RPGCK!#LS$Rn!#3J#n3Rp1<n3Rn!#3J%oo1<8<%[oPuPuP<%_t%^u!#3J/xVAWu<VDE10G;RGP!s$#pPn!#3J,vw!#acg10KdP!#x=-1Z}}1<hL%[}!|FC!#3[6!s<9b2Q0@Q0ADEb2P\Q0;!s/#Q08Q0:!s9$aQ09!s/$MQ06!sB%2Q05!s0%0Q04!#4>$!#|B$%7ZRM9;Z?R?#7Ra%4?R\'1P=P?P\PaCKRa?3aaP?!|q511CMP!$9&#ZNMRN%7N/5C'=RN#7R?%4NRa'!#q?$=PNPaP?CK/6DR?#4!#5U$=?C!t=#a%7!t49!v9#N!#A64A;ZCMRM#7RN%4MR?!tz$MP?PNCKRN?3NN!$a&X%7TRE%4TRM!sx$TPMPECKRE?3EEPT!ut5!$P~$9%7B/5C,=BRB#!$_0#BRE!um+BPEPT!um%D!um+DCRC%4C%7CCKRC?3CCPD!u]2B!um5Q03,67R2#7RB%42RD!tt$2PDPBCKRB?3BBP2!unMR!#ay$!#5Y&e1q=Z1q=7R=!#3v#!s>+W2W;X=!}H#o"). Qed.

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
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##NDp'0h01bi001bh11fi011fh24hereh32obh46f_bitsi02!s0&h56f_disti03!s0&h66f_fromi04!s0&h76f_holdi05!s0&h84f_ini06!s-$h95f_leni07!s/%h:4f_obi08!s-$h;!s,#pi09!s-$h<5f_outi0:!s/%p;2p;1p;3p;9g00?>j29Tg02m^j1>Tg00I@j25!s8#oRj1<!s8#[Rj28Tg031Ej1;!s8#Z0j1J!s/#OFj1I!sA#37j2:!s8#MWj27!s/#m9j1B!s/#gjj1A!sJ$Uj1@!s8#B]j3?!sn$Uj2G!s/#W3j1K!sw$dj23!s/#Joj24!s/#PAj1O!s/#R2j3F!s/#S^j2E!s/#UHj1D!s/#GQl90!s/#C7j2H!t:#5Dj2L!s8#iZj1N!s/#Klj1C!s/$Oj2MTf1R0#Nf0R1'Gp=6f2R2%C0/:1'3#Cp=11M01!s/#213!s/%=g00E@R3!t4#QR4g003\R5P!s/#[2R6P41910f3R7#>R8'5%<7R9'8R:%;7!uW#XR;#J!s$$IR<':R='6P6P4p,1xR>/7:R?/6=17>?P?n010!s#$2!s'#P:!s61R:%B:%A:%@=R:31'8/5=!sp#1518/89R9/6!s6%7>9R8!s{%8P8!s{29!s{29%B9%A9;1:!sw$/905?4P0!uj#^R=f5R:fDR9!uQ$2%;9/:<R?'GP!u:$P3!s+$1!s+#f7R@fFRA#>RB'2RC%K;#K#K#IRD'=RE%;A!sa#F'GRGf:RH%I;R;'3RI/3;RJf9RKf8RL/4BRB%O>RM=F3H/EC'3#DRNAF3MI/EE!s4$O1=EDRPf6RQ%<ARAf4RRP7P9M90PIPKPNPEPQPAP!s;'!uv2HPKPBPC!sI>RSPLn011!s;$19010610:105102107103109104108!uy$SP@!sUQQ!sUJRT/4F!sZ&:!sZJ/2!sX'R!tcQ7!sUJ%@FRU71T!s]&2!t4M=PSP0!sUM5PSP1!sUJ!xj#!zL0PGPJPKPOPP!xW+2!y772!y7E!sI5RC!y7QC!y7QC!y7MB!y7'C!y7TC!y7QC!y7L?1BU!sY&!y3PC!y3M!}j#5?4P1fERC#>RB,2QRG/=D%;C/:<RS!#4O2f;RT/3;RV!s'#;PHfGRW#>RX,4KAF3MT12LXRX'!#3g$T!s9#V1=XD!s9+M!s4$DP@%<WRYP:PRPC!ye#VPHPTPXP@P!s;,!yB2Z!yBQZ!yBQZ!yBM[%;W!v;#<'4!sa&!yIM<!sX&R!tjQ!#3ZL<RW71[!s]&!yMPZ!#3ZPZ!#3ZY;PHPMPD!xX+7!xm77!xm5Y!xmQY!xmQY!xmMX/4<!sZ&!xfSY!xfQY!#31MXW!sY&!xbPY!xbMC!#31&PJPK14OF12PFPQA1AOU!#>>',H4PI!sE#NF12E!sE%N!sE0!t=$001!xD%b0PKPL14@BRB/4S12GSP:%<C%@S71BP7P2fC!s^41!s^$!yd#LP@PQ!yG%P2P0P1M90RBfBRS'9/58%<9!#Do#C/6?!#CV%CRG/6?17>GPG!#:M1C!#::2%BC%AC%@?RC!#DS$!sk%5B!#DS&?!#DS'6!s{%6P6!#DSJC!sw$/9S5?4eX:5W6X;3X53X93X43X73X<3X83!uY5O9!wx&10191!wx>W3W1W2!xD#,L21L20/915?4^35^14^23eo"). Qed.
  Lemma dist_pre_out : forall here f, f_out (dist_pre here f) = f_out f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##6tp'0h01bi001bh11fi011fh24hereh36f_bitsi02!s0&h46f_disti03!s0&h56f_fromi04!s0&h66f_holdi05!s0&h74f_ini06!s-$h85f_leni07!s/%h94f_obi08!s-$h:!s,#pi0!s=$ph;5f_outi0:!s/%p;1p;2p;3p;9g02m^j17Tg00I@j2>Tg02oRj1<!s8#[Rj28!s/#iZj1ATg031Ej1@!s8#Z0j1C!s/#OFj1B!sA#37j23!sA$Uj22!s/#MWj2;!s/#m9j1F!s/#gjj1E!s/#Klj11!s\$Uj1I!sn$dj20!s/#f;j16!s/#B]j35!sS$Oj2?!s/#W3j1D!s/#Joj2H!s/#PAj1K!s/#R2j3=!s/#S^j29!s/#UHj1:!s/#GQl94!s/#C7j2G!tC#5Dj2J!s8#E@R0!s?#QR1P1!ug#2R2P1f0R3f2R4#7'>%<4'8R5#A%@4!tP#XR6#C!s$$BR7'3R8'2P2P1p,1xR9/;5R:#A/281;9:P:n010!s#$2!s'#P5!s61R5%F5%E5#1%I8'3'0#1'8/>8#6%63R8550P3!tr#^g003\f5R5fCR:#7R;'?#1%@:/37R<!tN$2P1P0!s+$3!s+#f7R=fER>#7R?!sR#R@%D6#D#D#BRA!t6#RB%@>/37'2f:RC%B6R6'0RD/06f9REf8RF/H?R?%K9RG==0C/9@'0#:RHA=0GD/9B!s4#10BA#1f6RI%<>R>f4RJf3RKP4M94PDPEPHPBPIP>PJP!s;%!v,2CPEP?P@!sI?=n011!s9$19010610:105102107103109104108=50EP3fD!ui#,?I#1/0A!vA#!uZ%!v?1f;R7/06R>/06PCfFR6#7R@,HE!uR#71?F@!vO#'9!ug$7!s;#>10@A!s;,!s4%P=%<6R6P5!u2#!uh#>PCP7P@P=P!s;,!uE]CP31G0EREPE!s[$!sk+b01G0F!s:3!uQ$FP=PI!tJ%P4f1REP3M94RC/>;%<:'8!zZ%<!sR#!z^#R2!s5$1;92P2!tx2!zy2R:%F:%E:!zi#<!zi,<!zi#C550eW9W5X:0X40X80X30X60X;0X70!tc1PEP3O9!u|&10191!u|>W1W21JE3#6=508^11^20eo"). Qed.
  Lemma dist_pre_obf : forall here f, f_ob (dist_pre here f) = f_ob f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##6wp'0h01bi001bh11fi011fh24hereh36f_bitsi02!s0&h46f_disti03!s0&h56f_fromi04!s0&h66f_holdi05!s0&h74f_ini06!s-$h85f_leni07!s/%h94f_obi08!s-$h:!s,#pi0!s=$ph;5f_outi0:!s/%p;1p;2p;3p;9g02m^j17Tg00I@j2>Tg02oRj1<!s8#[Rj28!s/#iZj1ATg031Ej1@!s8#Z0j1C!s/#OFj1B!sA#37j23!sA$Uj22!s/#MWj2;!s/#m9j1F!s/#gjj1E!s/#Klj11!s\$Uj1I!sn$dj20!s/#@oj16!s/#B]j35!sS$Oj2?!s/#W3j1D!s/#Joj2H!s/#PAj1K!s/#R2j3=!s/#S^j29!s/#UHj1:!s/#GQl94!s/#C7j2G!tC#5Dj2J!s8#E@R0!s?#QR1P1g003\R2!un#2R3P1f0R4f2R5#7'>%<5'8R6#A%@5!tW#XR7#C!s$$BR8'3R9'2P3P1p,1xR:/;6R;#A/291;:;P;n010!s#$2!s'#P6!s61R6%F6%E6#1%I9'3'0#1'8/>9#6%64R935P4!tx#^f5R6fCR;#7R<'?#1%@;/38R=!tH$3P1P!tP$P4!s+#f7R>fER?#7R@!sR#RA%D7#D#D#BRB!t0#RC%@?/38'2f:RD%B7R7'0RE/07f9RFf8RG/H@R@%K:RH==0D/9A'0#:RIA=0HE/9C!s4#10CB#1f6RJ%<?R?f4RKf3RLP5M94PEPFPIPCPJP?PKP!s;%!v#2DPFP@PA!sI?!s6#1!s9$19010610:105102107103109104108=525P4fD!ui#,?J#1/0B!vA#!uZ%!v?1f;R8/07R?/07PDfFR7#7RA,HF!uR#81?GA!vO#'9!ug$8!s;#?10AB!s;,!s4%P>%<7R7P6!u2#!uh#?PDP8PAP>P!s;,!uE]LP41G25R7P7!s[$!sk+b0f1R7,G2!s=3!uT$GP>PJ!tM%P5P7P4M94RA/><%<;'8!zU%=!sP#!zY#R3!s5$1;:3P3!ty2!zt2R;%F;%E;!zd#=!zd,=!zd#A552eX92W5X:0X40X80X30X60X;0X70!tb5O9!u~&10191!u~>W1W21J74#6=529^11^20eo"). Qed.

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
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##/#h01fh12f1h24hereh31kh43opbh53opwp;1p;2p;3p;5g031Ej1STg00W3j10!s/#OFj19Tg0337j21Tg02@Xj23!s/#A5j1:!sA#5Dj2I!sS#f;j18!s8#7:j1A!s8#KOj22!s/$lj1<!s/#m9j1=!s/#ZUj24!sS#8ij1R!s/#:Zj1QTg019lj2P!sJ#_7j2L!sA#<Jj27!s/$lj36!tL#j8j2H!s/#REj2D!s/#[Vj2;!sJ#>]j15!s8#kkj1C!sn#`hj2B!s8#Wlj2E!sJ#@Nj1F!s8#oRj1G!s/#m^j1@!sS#I@j2J!s/#gjj1K!ur$Uj1?!v+$dj2>!s8#BDj3M!s/#D6j5N!sA#C7j2O!u3#fJg00E@R0!s;#QR1g03EfR2g00[2R3P2f1R4#SR5!w+#X#0!s$%R6#9'1g01X\R7'3#:f0R8,I4P1%88p,1xR1#A'2#<P0P3P2%=4R9,481298!s:+R1/48%Q1/37#:'Pf2R:/L8R;g03GWR<g03IE,70361H1;,D1,;1#5n010!s#$2!s'#b5%84/29#C,B4,E!sI84b1!t=$06#0#9,15/37P:P1p,1sR1%F1%G4%@4,J8R8#K%?5'1'>5M1P8DNg03KK,70968<!s}1!s41'OW0W2W3o"). Qed.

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
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##/+h01fh12f1h24hereh31kh43opbh53opwp;1p;2p;3p;6g031Ej1STg00W3j10!s/#OFj19Tg0337j23Tg02@Xj24!s/#A5j1:!sA#5Dj2D!sS#f;j18!s8#7:j1?!s8#KOj22!s/$lj16!s/#m9j1;!s/#ZUj25!sS#8ij1R!s/#:Zj1QTg019lj21!sJ#_7j2M!t:#]Ij3L!s/#j8j2K!s/#CDj3C!s/#REj2B!s/#Y^j37!s/#kkj1A!se#`hj2@!s8#T:j3E!s/#Wlj2F!t:#@Nj1G!s8#oRj1H!s/#m^j1>!s\#I@j2I!s/#gjj1J!ur$Uj1=!v+$dj2<!s8#BDj3N!s/#MIj6O!sA#C7j2P!u3#fJg00E@R0!s;#QR1g00[2R2P2P2f1R3#SR4!w##X#0!s$%R5#9'3g01X\R6'4#:f0R7,D3P1%87p,1xR1#?'2#6P0!sj#%;3R8,571287!s:+R1/57%Q1/46#:'1!ss#<R0p,2ONR9f2R:/M7R;5L11K1;R;9C191B1;9719'1'1n010!s#$2!s'#b5%83/28#A,@3R89E191F18!sS%!sQ24b1!tO$05#0#9,34/46P1p,1sR1P9P:%G1%H3%>3,I7R7#J%=4'3'<5N1P7EOP0!su1!s41'PW0W2W3o"). Qed.

  (* [comment removed for export] *)
  Definition fsmap (ob : arr) (st : fstep) : fstep :=
    match st with FCont f => FCont (fset_ob f ob) | FBreak f m g => FBreak (fset_ob f ob) m g end.
  Definition fsf (st : fstep) : ffs := match st with FCont f => f | FBreak f _ _ => f end.

  Lemma dodist_rel : forall k here f ob', FR f ob' -> dodistG x s ON k here (fset_ob f ob') = true ->
    exists ob1, dodist k x s here (fset_ob f ob') = fsmap ob1 (dodist k x s here f) /\ FR (fsf (dodist k x s here f)) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "#$MJp'0h03ob1h11Ch22f1h31fi001fh42HFh51zh62C3h71Hh81bi011bh91eh:6f_bitsi02!s0&h;6f_disti03!s0&h<6f_fromi04!s0&h=6f_holdi05!s0&h>4f_ini06!s-$h?5f_leni07!s/%h@4f_obi08!s-$hA!s,#pi09!s-$hB5f_outi0:!s/%hC2C2hD4herehE1khF3ob'hG2E2hH2E3hI3HG2hJ3HG3hK3ob2hL3ob3hM3opbhN3opwhO2C1hP2E1hQ3HF1hR3HG1hS2IHi0;1xp%0p&0p;2p;6p;5p;1p;4p;3p;9g012Gj2;Tg00?>j20Tg03MIj6V!s/#D6j5?!s/#>]j1=!sJ#C7j2mTg01RMj4t!s/$hj4v!s/#J;k107!sT#1Ej1S!sT#W3j1s!s/#OFk10CTg02A5j1o!sK#5Dj2P!s/#7:k10!t=#0m9j13!s/#ZUj2M!sB#8ik10O!s0#:Zk10N!sC#_7j2B!s9#<Jk20<!s{#j8j2!tH#2REj26!sK#f;j12!s8#Wlj2!sJ#3@Nk10F!s9#oRj1Q!s/#m^j1w!sT#I@j2`!sK#3Uj1T!sA#Y^j3b!s8#O>k30\!sK#5Dj6y!s/#gjj1Z!sT$7j2x!s/#Q5k30[!s0#Rnk30!sC$Tdk20Y!s0#V[k20X!s0#XUk20W!t-#fLj6_!s9#ZOk20U!s}#`hj2n!s9#\Ek20!tT$3Bk30!vh#2dRk30R!s0#T:j3u!w6#9lj2a!s8#]Ij3z!sh#B]j3@!sh#^<j2p!s8#@oj1G!sS#:Jk300!s]$QR0j2l!s_#CDj3f!sV#_ok40J!s0#afk40I!sC#[Vj2A!s9#cck40!y7#3e^k40H!v&$`j6q!s/#GQm90!w/#3gXj1r!s/#iIk30!tU#1dAk40E!s0#TnR1k20D!t##@Xk20!t$#0KOj2E!s/$lj1!v?$<lk30^!sL#kkj1{!yQ$!vf#!xB#3BDk305!s:#[2R2f0R3g01X<R43@p=1g03EfR5f4R6f3R7f2R8'p3@f1R9#r/;3'lp=8g003\R:00D3p=4A@589/l3p>0PA@593p=~1x9!s}$\R;+0Ap=H%29/E3#Xp=W1E9!s/$:20A3;p>0K1M89/a3p=Ig03GW>0^!sk#51A93#=p=9!sX${,n8p=>%Z9/x3-068:0567p=cf6R;f5R<;z6Af7!sp$'ap=KAu!s3%p>0]20693:0578p>0B!}8#QR=P6P7P8P9P3Eyp=k%w3,`9p=Y!u3#!t/#p=jf7R>P;P<P6B!sc#!sQ#Vp=i1793,68,A7!tn#F!tn+,<7p=L!s5%p>041n93,<!tB#316939b78p=NAu;<61<!s6%!ty#^!v1%,E8#Xp>0?!sB'p>0Q10!si%=]!uS'p>0M!sW-,B7p=C%r9/;!sA#1g00E@R?/m3p=h1m:3p=gAf!t@#6!t@+>0=!u9&p=|1A<6#=1p785@5!sn%!xT#J!tH$!u##OAb893=@24p=d%3!x7%,B8p=}10789@=61;9!s[$D!s[#9@=8p=e!tr&B8,77p=R%38!xs''E!u,$,76,6<p=\!t8$A8p=U1A89=@=!u?#9!t~#!s<#>0:%=9=@5!s<#>P!w}/qp=[!s{%p>0G%{3,n9p>0L!v_#!sa%8g01fJR@!to#RAp,1xRBp,1sRCp,2ONRD!st#1089REEV#1P;PBPCP<1067RFD?P3!s8'P6D?RGPGP3D8X0:#4[[^F:^3=^D?S00XE@!sN$Dg01]3RGP7P!sw%:%=F1063#=1;6340PX0:P8!vV#RH#=RI/~I1;781m5IP9CtCvPG!t?&!tM%G!tM:eW1X4AXF:X3=XD?Q00!tN%&07<!tK+5P2P5%S6REg00WX#s!s$%RG$0CRI'H#oRJ1P6HRKP=&0VBRL,W3RMP?!s^$39RN,M3RO1:N3RP!s<%&0OBRQ&0NB$0K#oRR7I3RS1B83RTg03IE-0<?RU'517BTRV,6BRW,9Bn010!s#$2!s'#bN%29RX=>9NRN,<BRY!sI5MRZb2!tV$sG#s!u##G,HER[!wW&C&0FCR\%Q6R]%w6R^,`HR_%TEREDcR`P_D?g03KK!t]$a,5_!t,1!s41!yc#f8Rb$07!t'$;P<D?RcPc!w5+X35!vl%P!vO#7P=P!tl&P!t_+P\P]1`7^R^PEDcP^D?15^a!tE@!wd$;R^/HI#oRE10<6R],P;!t,,1H^GRcPb!t1'%Q;Rd%w;Re,`]R]%T^R^DcRfP]!t=#]!t=A3P9!u`#!uI-2!yK+;S01P6PHEV%13X82P3P!tO#JPKP=P!y$%2POPP!s0&SP4PBPDPT!s+$VAbBDWFK!xT3!sC$N!sC#YH0]!xO4Y!uZ$2P[!tT%P;P`P_EVP4!u<?R_B0\;6HEy%1_1P<6/07R_!vi%>R`!vi%[P9!vb/`GRNf9RW!vd,>RV10;<%w>RT'`RS%T`R`DcPS!ve#S!veC!xf$1P>;RS!xx-NP!t/+PV1`;TRT#ZRP/x`H0BROPT!t&#T!t&@RMPM!wg-=1P<FS0!vD%EP3P=P!vR'c!vR&bPfP]!vRC#1X3=P3P_B0[<67S03Dk!sl#%S<Rf!vP$P_!t&,1HfG!t+&>!vL%<1YF<RF#Z%Tf3jPFGi!t>C1`<e/06RF!w_%b!t5&R_1Pb>RM/0;RK!wh/fGRJf:Rg!wh,bRhP9%TfRfDcP9!vY#9!w]G_PM!wY-JP!sx+Ph1Y>bRMP!sv#M!sv#M!wQAiPi!wQ/P]!zj%10S<!vJ%RS!s8$N!vJ&W!u-$Z3=jV`P3!vAE!wY%FB0Z<6eS04!wY%PE1P;</06!xZ8!t0$F=jd^!wKGP?PP!wF%WRF!wF%I1PWbR^/0>Rd!wF/FGS05f;Rc!wG,WRE%TFRF,x9H0B1YbWRe!s^#`!vZ#`!wRGIP^!t2,Q05P!t++PEPePFDcS06Pe!sv#e!wRAePe!wR,5?P?10T<Re#ZS07!vA$_!#4V#!vO'J!vO&g!t:#Ajh3f10M;!wYF5?P3PP20YT<S08Ey!#4M%!xW3OPe!}%EP_P2!s$&31PgWR_/0b!ts,%SgRe/HGS09!s~%f<RO!w@%g1YWgRN!|}#e3j10Nb!xZF!w7#81POcRN/0g!w>,%SO!t6$RGf>RS!xM,O1YcOR[%TeDcRe10[gR!#4O%S0:!xKF8PN!|w-GP!t%%eP[!sk#[aRG!x?@NPN!x?+]1P3Pd!v8%!vU$=PgP3PW20Xcg20WcgPbE_1;3WP?PX!zn$:9LR_107ORY#3Rd'M!s<%d_R_=IQR1BY_R_/5UPB!s$$_CF!u:2BPYP9PdCL!#?_3!uU%%27Rd/:LR_%37RN'MRP!t1%N_RM!t1#Rf1B7MRh!t3,h!t33204dNRN:03B7!t54RJPJ!{939gRJ#2S0;!#7+#:3LRK108cRF#3RE!uZ$21:EKRK!tO#!#<o$1BFKRK!s0$7B!s0&PBPKCN!#<|2!s@#A>F3E!sK,F^!{g78PX20U9gS0<!{g%1:XLRK%3JR^!tS'^!tS2J!tSPJX^R^!sK&^!tS5P?%38R^!wM%6RJ!wM#K/M9!xh&KRI!tI#f=RV,06Ri/BIRI!wM,I!xZ6iPJP9!xZ=36RI,MKRj!t0%I!uS&Rk1B6KRK!t&,K!xQ6JIRI,n6RJ,<B!xT5lPl!xT1PE!v`$M_3!xS&!zq&!vh'!zw#!vh&!s0&!z~$!vh:Yd3Rd!sK&d!x=93P^20T8cS0=!x=%%28!{A&/M^!x=&!tS2F!tSPFd!x=@10hORh!x<%<R^!|c&<Rl'MRm!w8%l!tN&Rn159!w3'9!w3310<S204^lRl603B!x<:P!sz$Pn1B<!~bAB03B<l!wyB3=1BYMS0>!#7n#j!s+$k!#Fz%3!vA&3Rl!ut&l!vA91niIRi!sJ&i!wm6!#>H#hB0S7OMS0?!#>H%P!s+$f!t<&h!t<&hRh!sp&h!t<;YNRN!sJ&N!wV7JVRJ!wV%;RN!wV#Y%3;Rh'MRf!wV%hYRY!wV$P1B;YRYf?RM'0Rl/5U17BlR^,6BRo!vY41<B9!w\;!t$$PP15Y!wW'Y!wW3A>;NhS0@!|W8hPh!#Bl/i!v;$m!s+$n!zv&0_S!zvM!x,%PBP3!wW;JB0R6VIS0A!wW&!xm010KV!#5KL!#?y#!sF#J!#5F5!u<%!#>g#!}W$3>Rm%2>RJ<0?L!#4:&!}R'>Kf@RK'0Rj!tJ&j!s0%PBPj!tJ5A>>Jm/0KRJ9uBDRm!tT'H0QRJ'a!tY4!#=p$!#5k#WRj%2WRI!tS$!}U%R1BW_R_fBRQ'0Rn/5URh17BnRN!y##!#Ts4A>WIjRj=]BQ!y-;!t;$PR15_URR!}a;1<Bj!y%5jPj!#?&0!|C%!|=%!}I%^AbBDo!v33#1Pk!w9-4AzBDnRn!sX$!#Qd&MRY!v=<c%3cS0B%2cS0CPLCCRNfDRk'0Ro!#3v+o!#9~3!ug&15N!sJ'N!sJ3!#AN3A@244S0DP:Pg%3gS0E%2gS0F!tD&CRo'0R^!tD#3!s~#!sf-PQ1pQRRN,~h201RQ1m5NPWPWPQ%hI%GW#!#B4#CtCvW1!up$b%3bS0G%2bS0H!t-#fARI'0!#3Q$17B!#3[,!y~##1B00nY3%1n%1Y'lP0!ve#^#1!sU&!#8b,K0=!s=$O%3OS0I%2OR^!u7$YfERn!t1#9|BB!}G$!~w&RYPYP3EJ!u~$P3!t$#N!t$%PV%3VS0J%2VS0K!tu$FRN5OBRY!t=&Y!t=%S%3SS0L%2SRY!sM$GRR!sM#h9fBDRU!sS&hCNRh<003%1U%1h!u=#PM%3MRh%2MRU!s_$HRl!s_#P!s_##116BP9dB!sc#I%3IS0M%2IS0N!uG$PfJRj!sS#_,6!uG,PCFRPPP!uG/fBD_#11WQL9}QQfKR_'0!u{#!t$$o%3oRP%2oRf!tO$LRpPoPoPp%hf%Go#gPQE_P;H0JPk%3kS0O%2kS0P!tQ$QfMRq5OB17BQRQP3PQP3DD!tF%1P:Pn%3nRQ%2nRr!sV$sfNRt!sV%sRsP3Ps!sV&!xW#%3NS0Q%2NS0R!sT&ORu!ty%!uU+sCFRs!s]#!uU+PR%3RS0S%2RS0T!s_&PRv!t54P0Pl%3lS0U%2lS0V!sQ&QRw!sQ+;e91;s9PBPj%3jS0W%2jS0X!sP&SRx!w5#y!w5$!sW%,6B,9BRzPz!w7/eys7PBP_%3_S0Y%2_S0Z/:LCR/;61WpL9}ppRs,7B/0<RyPB16B9!uX$t%3tRz%2tR{!sV$R|!t/&}P}!t/+X3=fUR}9OBsS0[!xL#3!#9<$gPyP9Dk!s8#y#1Pq%3qS0\%2qS0]!u9$yfVRs!uc#6B3!xk#!s[$17By/0;RyP8Dk16By!y,$|P>P|!s+#%2|#h%G|#gP8E_P9H0IPBPu%3uS0^%2uS0_!ty&/0b,6!t&#|R|P3P|!xy1BPv%3vR|%2vRy!sX%~/0W!sX%~R~P3P~!x{,BPw%3wS0`%2wS0a!sV+g!wB%6B~!v4#~!sY#!xw,BfRR~%3~1W~!sU&c!t,4P0PBPx%3x1Wx!sK#x/0O!sK%xRx!xm$x9!tN$}%3}1W}!sJ#}/0S,6BRx!tH$}R}!tJ5Aex}7!z_%!s$$LE\/;6PBfWRs%3s1Ws!so#!yE#!xa#}19B9S0b!{<%fYRxP!s$#LE\Rx,ABR~#=S0cQ0c!#DJ/0sK,6BS0cAdBD3X3=S0dPWP}!xb$dBD}!ss$X!yB$}!ss$}P;!s2$;%2}!x3#}#gP9E_P3H0;AUBx>P!w=/!wo+BfZ!uU$~!sk$~=UBb1A!wj7Bf[!sO//0WP319!sP$!w_1PBf\!sy2g!sy1!w^$Bf]!sv1c!sK%/09609B1;~!wb$f_!sr2VRx#=P3!sS%#=!|<%!vX&!wb$~7PBf`!y3-:0:BB!wh$PBfa!su/!wF#x!wk$%=9S0e!#4$&fcR!x5$7}!#41'!#DP,:PBfb!xY-!t-$Rs/0;!tg#%=s!sX-P<%=xRx,p<Rs-0>}201x<1m5sP3CtCvAUB~MP9D[WJWHP9P3O2n20!#=P&12!s/&W7XL:!sE710;000b9b6!yW#!sn#IWG!sn@K!snBbCQ0[!sp$RWP!sp@0!sp@W6WC!se=b1W1WO!sFAn0110!s$#2!s@#P9O1b8!#?8$Q0@/0MR~!#<Y%~F^!#>r#mJ3%1m%1J'lP0Q0HQ0G5>b/0I!#Ez$#11<BJ!#<P$Q0FQ0E5>gRJ/0oRm,<BP3!sE#!~L#!#Y7#!~L,uBDm#1Q0CQ0B5>c=]Bk!sk#Q0I9>O^PnPOPOPn%h^%GO#gPc!#67$HQ0KQ0J5>VR^=]BN1<!#@G#3P^!}80Q0L9>SYRY=]BR1<BYRYP3PY!}/+A>MUhRU=]Bl!to$U!to#UPU!to-%3K-0GK-0LKRUfIRh5]B!sP#RUP3!sO#!|~#Q0NQ0M5>IRI=]Bj1<BIRI!#5X#I9!t3#ofPRf=]BpRP!t5$fRf!t7#oPo!#5N/Pf7PBPkQ0PQ0OCL/;6A>nrQRr,<!#5B#QQ!#5>%RQ0TQ0SCLRR!|r#n#=RkPk!|T/A]BrtRrQ!#5,#Q!#5,&QPBPNQ0RQ0QCLRNP;PNPNP;%2N#h%GN!#5%0R>PnP3!s&#!#5%0lQ0VQ0UCLRl!#4}%lRlP3!#T+#!#4}'h%2h%3hCLRh!#4y&h!#Or$!#4y-jQ0XQ0WCLRj!#4u%jRjP3!#J>#!#4u$_Q0ZQ0YCLR_!#4q$_!s/#!#4q%_9PBPqQ0]Q0\!sH#!#4m#0!#4m%_R_#=!#K2/!w%#0_7A>t{z:08!#4c&uQ0_Q0^CLR{!vk#z!w0#tQ!#4\%wQ0aQ0`!#\r#R_P_!#4X0A>vy|!sq$Ry!#4N'yRyPy!#4N,zRz,p<Ry-0>t201z<1m5y!#4N'{!#4NhPr!#4Me!#3[D!#3;,1!#3;&b1PiQ0AD[b1Q0>Q0?!s0#PEQ0=Eq!s9#;Q0<EqPF!#hD%3P8!s0%RZPZ!vm+ebQb2W1P2P2Q05!#kw%cQ06P`!#kx4#1Q09!#Oo,!sT%SPePT!sS7!#Od%K!#jb+SR4%wSRT,`VR`%SS#TRSDcRZ10`ORFD?15Fa!#RT9!sl%ZP!#p\7R`P`!#R90!ti%V!tE%c1YgcR`#Z%Sc#T3j10`WGi#1PVPeP[PgPc!s+$=1;3cR!#|K&K!sb#1`9!#z4#=j4S10TO!s\#RS1Y8MRM#2=@?d]1]4Pcg00E^RdPbP!$4m%!$0A&N902/;pRp!s|&w!t`%uPW!sR3!sP#R\/YuRw!tw#u!tw%wq!tA$q%hWPg!s[3!sY$u/YvRv#2%2u5@?eW1W4X@:W<XA?X;?X??X:?X=?XB?X>?!to5O9!yr$!s##19010610:105102107103109104108PW!z_#P=%GM%G85@:^1S^4[Pc%g8%Gv%Gu5@:eX1qX4pX@:X<d!tPzWE_P3O5W1Q0DP:1YOVRV/0c/5aP315VaRVPV!~e'gQ0:1pgGRV'~%rGRG/;g1m5VPcPG!x`$5Ta#rRT!x:$X!uE%hb15w!s<#w!vs#\!vs#!uI~O1!vq#T%G9!vq#!vn%9%Gw%G\!vn$!#$H~!vi#!#Ww$!#3f%0!#3f-!#3|:Q07Q08Eqb1P]Q04!#4-$2Q03!s0%1!{P$6P7D?B0@;67Eq!s;,H!s;&HEq!$6N0WSXE@P3H0EWEo"). Qed.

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
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##:op'0h01fh11zh21bi001bh34hereh42obp;1p;2p;3p;6g02m^j1CTg00I@j22!s/#?>j20Tg031Ej1D!s8#Z0j1J!s/#OFj1[!sA#37j24Tg02@Xj2T!s/#A5j1P!s/#oRj1A!sS#]Ej21!s/#iZj1=!sn$Uj2@!s/#MWj28!sn$Uj1I!s8#X=j27!s/#kJj19!s/#gjj1:!s/#C7j2M!sS#k?j2E!s/#Rnj3F!t:#I2j3G!s8#Tdj2L!sS#5`j6>!sA#G<j2K!sA#m9j2W!s/#noj2\Tg040fj2V!sS#Klj13!uN$dj2?!s/#B]j3UTf4R0f3R1#9f2R2#:#3f1R3'4'?#3'1f0R4'2p=;!tj#QR51723;U4p=5%:3#3/44p=Z%93/?4p=Y%34,13p=H1234,72p=B%:4#3p=S1434,?2p=R%:2!s_#3,?1#3,10/24p=Q%3!ss%X1?23!s>#1!s>$O!s>%,?2!sl#NAU534p=<P5P0P1P2P3P4E>p=6g00E@R!s,#3\%C2R7,23R8/04R9p,1xR:g00[2R;P5%D1g00WX#J!s$$[R<'4R=g01X\R>'T#PR?P!sM#A1R@,14RA#=/@=18:APAn010!s#$2!s'#RBPBPB%I=RBP=D;!sE3!sl#P!sr%C1,22/1@R@!ss$RA18:@P@!su2CP!s$#!sr%!sB2,7:/03RC35X05%A2RD,18RE!uV#F!t6-=4!ty%4P4!t&2GP!s$#!t&%!sB2=5:CX05P6%=E!sr,1@4=10@3R?,8:P?!su>?!su616%D2/4</T>#PP;!s$$5P4!v'%0,21%A0'1R>#=%D0/4<RC'@R?10>2R=,8:!vo#!t@7%ICRGPCD;!sE3!t,,P?18:>R?P>!sg2HP!s$#!sd%>!v|6255:P4PA!t|,f5RA#C,20%AA'1R0/01RH!v+#H!t%2IPIPI%DA!u?#<#IRAP<D!sj&18:0R;P0!sX31ZIA,YI'H=B:</01!tK$10?2RIP4!s$$!sk$%9;RJ%S;;RA,H;!sR&RK55:!wx%9?RL10;1R;!ut$!sZ#Q=5:KX16P6%:?RMP;PJ1X4ARJP<CO!sB&ANLMGRM,1?RL/02R;AB:4<RN/<KX0512LCRO!s>#P17:4RQ!s=&7:!s;$R1<4!s6$M5R17:P1EO2D612;CAFL2CD611IMAG?2MD6%:I1L?2E>%9I1K!s/#PB1W>2D!tm#9>RBPHP4PH!u/%%90R?%S0!uc$0!uc'!v9#!uE&>R0PHP?P!uA'1!uA$B0GR0,1>RB!tl#G1<N1!u;$BCRN!s8#61<Q1!u6%!s6$Q1<41!u6%Q17:61EN!u6$GCAFB!u6%=0AG>20!u6#=1L>!u6$=1K!s/#n011!x7&101b21E@3!s:&1!s:$0b2%=F1\E4E>119DAG84DD61034RD/27AF347D61V2D1V23/04'<eW4X05W3o"). Qed.
  Lemma len_pre_out : forall here f, f_out (len_pre here f) = f_out f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##26p'0h01zh11bi001bh21fh34herep;1p;2p;3p;6g031Ej1=Tg00Z0j1C!s/#OFj1JTg0337j24Tg02@Xj2M!s/#A5j1L!s/#m^j1<!sS#I@j23!s8#oRj1:!s8#]Ej25!s/#iZj1A!t$$Uj2@!s/#MWj2?!s/#kJj19!s/#gjj18!s/#Klj11!tC$Uj1B!tU$dj27!s/#f;j10!s/#C7j2DTg042[j2>!tC#NXj2;!s8#4Sj1I!sJ#X=j2F!s8#6Kj1G!s/#0fj2H!sA#B]j3E!s/#5`j6K!s/#E@R0f1R1f0R23Ep=6P0f4R3f3R4f2R5P1P2EKp=2!tJ#QR6g00[2R7P6%=1g00WX#C!s$$JR8'4R9g01X\'M#LR:P!sK#<1,32%:1'5R;#A/@9p,1xR</?;P;n010!s#$2!s'#R=%9=%8=#1%B9'4'7#1'5/39!sN4;#0%01R9,62X00P!t6#!s$#6P2!t@%4R:,35R=%:4R>'5R?#A%=4/48R@'@1?<?RAP?!sz2B%9B%8B!tJ#@RB!tL,@!sP3!tJ#5RC'6P2%<5RD,31RE%:5RF'5RG!t8#5/48'@!tc,%<3,34%:3'5R6,?<P6!tJ26%96%86#1%=3!tt#8#!tO-8!t?#4R4!t?$9A%8A#1/4B!sE#R8,5AR3#0R61624X00R4%0AR7P4%0?RH!s,#=RIP4PCP41D0CPI1>5:D2PH1;=>D2R>P7%I?D2P61;A8D2133@#01>3@D2%9?%8?!t;,B,5?!t;$8P4PHP4P>P81;?B!s\1n011!uQ&101b1%0ER3162C!tl#CP9PC1D09P31>1DD2%0G1;EF!s]20b11F<!xT#G;D21H12!uz#2'6eW2X30o"). Qed.
  Lemma len_pre_obf : forall here f, f_ob (len_pre here f) = f_ob f.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##2:p'0h01ah11bi001bh21fh34herep;1p;2p;3p;6g031Ej1=Tg00Z0j1C!s/#OFj1JTg0337j24Tg02@Xj2M!s/#A5j1L!s/#m^j1<!sS#I@j23!s8#oRj1:!s8#]Ej25!s/#iZj1A!t$$Uj2@!s/#MWj2?!s/#kJj19!s/#gjj18!s/#Klj11!tC$Uj1B!tU$dj27!s/#@oj10!s/#C7j2DTg048Dj2>!tC#POj2;!s8#:;j1I!sJ#X=j2F!s8#<2j1G!s/#0fj2H!sA#B]j3E!s/#5`j6K!s/#3\R0f1R1f0R23Ep=6P0f4R3f3R4f2R5P1P2EKp=2g00E@!tO#QR6g00[2R7P6%=1g00WX#C!s$$JR8'4R9g01X\'M#LR:P!sK#<1,32%:1'5R;#A/@9p,1xR</?;P;n010!s#$2!s'#R=%9=%8=#1%B9'4'7#1'5/39!sN4;#0%01R9,62X00P!t6#!s$#6P2!t@%4R:,35R=%:4R>'5R?#A%=4/48R@'@1?<?RAP?!sz2B%9B%8B!tJ#@RB!tL,@!sP3!tJ#5RC'6P2%<5RD,31RE%:5RF'5RG!t8#5/48'@!tc,%<3,34%:3'5R6,?<P6!tJ26%96%86#1%=3!tt#8#!tO-8!t?#4R4!t?$9A%8A#1/4B!sE#R8,5AR3#0R61624X00R4%0AR7P4%0?RH!s,#=RIP4PCP41D0CPI1>5:D2PH1;=>D2R>P7%I?D2P61;A8D2133@#01>3@D2%9?%8?!t;,B,5?!t;$8P4PHP4P>P81;?B!s\1n011!uQ&101b1%0ER3162C!tl#CP9PC1D09P31>1DD2%0G1;EF!s]20b11F<!xT#G;D21H12!uz#2'6eW2W3o"). Qed.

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
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##-Oh01fh12f0h22f1h34hereh41kp;1p;2p;4p;3p;5g02m^j1NTg00I@j2MTg031Ej1>Tg02@Xj23!sA#@oj1L!s/#f;j16!sA#oRj1?Tg04=jj1=Tg01UHj4<!sJ#?>j2;!s/#OFj14!s/$dj25!s/#b[j2:!t1#>]j1K!s8#W3j10!s8#37j21!t$#A5j17!t$#0fj2C!t$#J;j12!sJ#@Nj1@!s\#gjj1A!sJ#?Tj1B!sA#BDj38!s/#D6j5D!sA#AEj1E!t$$Uj1F!s8#C:j5G!sw#EXj1H!sA#<lj39!s/$Jj2I!t$#C7j2J!sJ#fJg00E@R0!s;#QR1g03EfR2f0R3f1R4#N'MP1g00[2R5P2f2R6#>R7g01X\R8'3P0%L3%63%?6R9#=C<,;3R:%6:!uj#XR:#4'5':#KP5P2%0:#0!s$#!s=#,17/38#71C64!t/#1]3#2!s$%p,1xR1p,1sR6%@6%A3R4%B1'1586P3DDb2!st&R!sv#!sp&f3P1P6%E6%F7,14,59!sT%G!sR$4:!t>'g04Di%H0593g03GWg04FX,I!s6#n010!s#$2!s'#!s4Mb1'JW0W3W4o"). Qed.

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
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##,$h01fh12f0h22f1h34hereh41kp;1p;2p;3p;6g02m^j1HTg00I@j2GTg031Ej18Tg02@Xj23!sA#f;j1FTg01>Rj2;!s8#ZUj2:!s8#9lj27!s8#W3j10!s/#OFj14!sn#37j22!sn#A5j16Tg040fj29!s\#J;j11!sJ#@Nj1E!s\#gjj1=!sJ#?Tj1<!sA#BDj35!s/#MIj6>!sA#AEj1?!sw#oRj1@!t1$Uj1A!tC$dj2B!sJ#H\j6C!s8#C7j2D!t:#fJg00E@!s9#QR0g00[2R1f0R2f1R3#H'GP0P1P1f2R4#8R5g01X\R6'3%F2R7,;6p,2ONR8,:7'7!sO#!ub#X#0!s$%R7#4,25/36#61943P0p,1xR!s+#sR3P8g01]3#1!s$%%E3%=2R9%<0'2553P2E>b2!sz#%07#0!sp'P0P3P8f3%?3%@4%A5,29'B!sV%C!tm#<n010!s#$2!s'#!s4?b1'DW0W3W4o"). Qed.

  Lemma dolen_rel : forall k here f ob', FR f ob' -> dolenG x s ON k here (fset_ob f ob') = true ->
    exists ob1, dolen k x s here (fset_ob f ob') = fsmap ob1 (dolen k x s here f) /\ FR (fsf (dolen k x s here f)) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "#$/Bp'0h03ob1h11Ch21fh31zh42f0h51bi001bh62f1h74__x1h81mh91nh:4hereh;1kh<3ob'h=2C0h>2C1h?1Hh@2HFhA7__arithhB4__ffhC8__varmaphD5__withE!s}#2hF!s,#3hG1ahH2AGhI3HF0hJ2IHhK1Lp%0p&0p;2p;6p;5p;1p;4p;3p;7p;8g012Gj2JTg00?>j20Tg04H\j6M!s/#C:j53Tg03>]j1V!sJ#C7j2fTg01RMj4g!s/$hj4r!s/#J;j1^Tg02m^j1U!sS#I@j2G!se#1Ej1@!s8#@oj18!s/#f;j11!sS#oRj17!t:#=jj1P!sA#OFj1l!s/$dj26!s/#W3j1_!sJ#0fj2>!sw#@Nk10!sT$gjj19!sB#?Tk10!t<$D6j5I!s9#AEk10!sV$3Uj1B!s/$7j2?!t|#EXk10!ud#3<Jk20!t,#3MIj6q!s_#JPk30[!t,#5Dj6c!s9#LFk30!t\#3Rnk305!s0#Tdj2o!s/#ZOj2n!s/#^<j2Z!s^#ZUj2b!t6#9lk204!s0#:Jk30Z!s:$QR0j2S!s1#>Rj2m!s/$oj2Y!s/#?Kk20!s0%kj2a!s/#@Gk20X!tT#2[j2|!s/#8Dj2{!v^#fLj6k!tI#gXj1y!tI#b[j2j!s]#47j3`!s/#KCk10W!s0$ak20V!wt$Zj2w!s/#LBk30U!s0$kk30!w[#1MTk20!tn$@gk10R!s0#N@k30Q!s0#AGk10O!s0$gj2v!s/#Bck40!yI#1CAk10J!s0$_k10!wN#1DJj2u!v4$0k10F!s9$mj4d!s/#F:k20E!s0$]k70D!s0#GAk20A!s0$ck20!x##1HOk30C!s0$nk40@!ta$`k80!x<$P]k40H!s0#jFj2~!x$$`j6!ts#4N>k20=!s0#P4k20K!s0#Q!ua#L!s0#Sdk20<!s0#U]k20;!s0#WVk60N!sk#B]j3!xv#4YNk30:!s0#[Ik30!{{#1dAk40!z:#1Tnk20T!wU#@Xj2x!s9#UHk40!{Q#2A5k10!wN#3BDj3s!z1$lk30!{\#1SBk20!|D#1W4k70]!s0$Xk80\!tM#[2R1f0R2g01X<R33[p=2g03EfR4f4R5f3R6f2R7'Z3[f1R8#y/J2'Sp=Ag003\R900T2p=4A[478/S2p=QA[482p=i!sx#\R:,x2p=\g00E@R;P7P8P2H08,06p==1j82#Vp=51?82/x:$0`p=;!s3#9s67p=W!s>&p=F16!s;'Hg04Di>07!t4#:g03GW!s3&<1m:71b82+04p=N%98/?2,!sZ#Tf7R<f6R=f5R>P5As678P2EMp=D%U2,G8p=E!sU%p=CP<P=P!sL-qp=K!tW#!sp$p%y8/J2p=hP!uD,p=L1m:2p=}1078/j2p=z1Z789[46!v3#>0220^;2p=]A[;!ty#XP8g01Y:S00!s-#YR?P?g01Z9R@P!wR#ZYK0]p=eP6Q00P?P?P@!t<%L0\p=tP;P5P6!s8%EOp=Rg01fJR!w[#CQRB1J82RCp,1xRDp,1sREp,2ONRF!s\#!tq#RGEM#2P=PDPEP>1056RHD3P!s8+P5D3RIPIP2DAX09#4[[^<9]2^:;S01X;A!sM$Fg01]!sN#6P!sv%9%VH1052#V1J523QX09P71067RJ#VRK/iK1J671f4KP8CgCrPI!t=&!tK%I!tK-KPK!tK+eW1X@CX<9X2BX:;Q01!tM%%^>!tI+4%U5RG,GJRKPBP1P4%@>RL#\RMP2%82RN%12RO%7>RP#PC=RQ%1Qg00WXRQ#lRR'6'5RS!s^$_QS02#_!s$#RT#lRU,;LRV1>>HRWPB%^I#^S03!s'#4#^RX!tY$E&0PERY%92RZ&0GDR[CWR\P2DIS05b6!s~%TRT#_#lR],FLR^P<!s`'>ER_PP%BLR`,?ZCHRaP2D3!sZ$lTRT,;L&00;RL,:2Rbg04FX-0_;Rc,<2Rdn010!s#$2!s'#!s41Re!sD?b4!yT#f8Rf#^!tY$=P>D3RgPg!w?+X24P41G6G!vq%PMP!vA$P!v+#!vM#BQ!uT$!t5B10>5%U=Re'GRG!wc'<Rg#\S06P2PNPO%7<RN!w^$h%1h/6R'5S07!sP#1;gURh10=>,><!t?'!s>#Fg]Rif9Rj!ve%P_PN%BgRk!va%Z!va'1;gTPbP!vF@S08!u8AS09P2P8!vN#!v8-!zD+=S0:P5PJEM%22X51P2P!zC%1PMANOOFRO!s3$VPWPB!s[%PXP\P2EqR\!uE$1P^!s>&<PaP2EMP3!t`?!tn3RaB0[=5JEc%2aPBPW!sy#%@=RW#\Ra%1GRK?NKF!s<#1;WURKP\!s2$FW]R\!tG&f!vb#%7=Rd%BWRW7TGPGGD!tVO#2X2BP210S6RSB06>56Ec!u|%1EH>RH#1RM?NMF!v'&!v#'EPY1CS[PSGK!v%2EP_ATPH`PH!tXSPBPG!ss#Q06P!wC%h!t>0><=RO/0>RG#9RH/?[PG!tL&i!sN&jPZ!wOS!uw'G>eS0;/05RZB05>5e!u}&a%1ZRa?Na!ux%K!t`1=>!sX#K/C[PK!tZ&!wb0ATdZWPZ!v$T;PH!x}%fRH#\RZ1E<fRW/0=Rd#1R\?N\FR!x}%;H!y1#!tc/?2[1>f<Ra!sU#e!td%1FH]R`!sM%f:RP!yN%fR^%9dRS%BHRH3pPd!yRT3;P2%9ORV1oO>!vP%Q061E=<!wn#M#1Rb?NbF!x;6?V!x,7!vQ$NMkPM!vQVS!vQ%jRS#\RM1EfjRk/0<RN#1Ri?Ni!|Z&SURG!x41jfRV/C[10V<GKRV!vO%S]Rb!vO&;Rg!vO%jRl%BSRS7p2PN!vKZWRm1oW=!yu&Z!~4%!yn2Ca[P!x$&P!w|&P!wz$Ap^mH!wnUP;Pi!v;%PRi#\RdAN22!v,&iU!v'1PjRm!|n&10mfR^!yX'i]!v,&<R`!v,%PRe%UPRa,GjRK#9R\%Bi3p10KfRi!v<Y1kRZ1nk<!#42&ANZZ!yT%GP!w^$P!wZ&Pg!yB%lkS!wPUPBP^!#:p$`RN#\RS10gP%U`Rl'GRk%8k%1k%7`Rb#PRVC=RG%1G!#:~#!#:;$N!yW#!#?&%PY%98RZP[CWP8DI!#;+$N]RMf>RW!sI&_Pb%BNRn,CkCHPk!#;&&NTRN1:kL1<kc!u4M!s41!#=p#S1GglRl%8l%1lRkP!u%#o%1o!u%+P!t}-1>`gRp#9!u$#RqPp!u&%PMP!t|-1ClnCHRrPl!tz%PN1:lL1<l!tvNRs!s62t,Z2Ru1ht2Rt!#E<##4X2BPB!zX$4PSP8%88Rv%18Rw!u9$x%1x!u990pP!u9'!u7:?ZnCHP8!u5,8L1<8!w,\?Qut!u$+H!w;&0lP!w;$RH%1l!u$$Z%1Z!u$$RZ!u&3P8!t|>!w5$!w3CRN!t~W3;!#3g#!v~#!tb1!xi$!tv&!vZ28!t\'!t@Z%1KRn!tC&lPHP8!v;$b%1b!x=/!tI1r!t?E!uw3!tA1iS0<!tB-!{l%H168RRZ'5P!sb>RtPnP!s&#!xE%6kRRt,5H!sY3P2!sG&5oZP!{C3ZPZ!#E=+3;P9Pf!t[+8!t[%/5t!sy4!sw't!sw4s!|<#o1hs2Rs!|<'G9PB%PeRe9LfnRV,0K!sg'8t!uW5os!zp+d!#68#!s$#2%}kRd1bkFRk+04!#6X%!#8N&qPpEq!#6w$!s:&W!w_#!#B/R!td$7f=Rl/EWRrP`%1rRM%7WRp#PRqC=16MRRs!xx%%@WRo/;URN!#4R-WlRt!#4R%S10t`S0=!#6[&o]RZf@RH!zp+p%Bo,CrCHS0>10r`Rp!#6`&oTRo1:pL1<p!#6`\!uE&Pr%8rPMPq!x8#s!s:$!u$'SPt!~5&ZP!te$Q0>Pr!~+&o1:rL1<r!tO\RrPr!yr+]1P21EPgRr#1Ro?NoF#2B0Zdk2%2d%2k'SP01E`lRk#1Rd#}#21bdF#2f?Rd,EWRoPl%1oRN%7dS0?#PRs!wT#NRRq'5P2Po%8oPNPs!uZ#qRqPq!tG+!yP#N#2%UHRN,GdRq#1/bF#2P01m82#21Y78[Rs1Y821m78#2RM[1Y67\M20Y82P8n20!uM'12!s-%0X8;X9;Ps^8;^9;P2P:fARsfBRM'ERu#1RbP7O31Y:bP01b!t5$a!t5#b1a821b!t5$\[1a67\\20X!t5Bb!t5'fCRbfDR\'E#1RxPFP6O31axFfERx,E\PBPxP2P\fFRy#URz,|x1{xzPbEk1J2\P9%17RzfH#7#PR{5LyRy,0716zRR|!vd#%87?Lz{=z7|S0@#VR|%y|R{/J2H02X09fGS0A!sc#S0B9LxwRzPB16wRR},j8/0zR~%V2PyP|1J{y!sY#2B%V~P8PvPwQ0B!wb#}R~,ZzR{'i1h~zS0B1f4{P0A`wvx%]v/XFQ0@/JyP2%16%86Q0A3`%85#]/XF%1>Ry/6RRv%8=S0A%1=RxfL!uE$w3LS0@16xRRR5z=#8R0fJ?!ts#w5`2%]0/XF'S!#58#%8>R0fK!u|%7LyR~,0>R|#8S0CA`R2w%]2!sT%G9S0DP9P~Q0D%]0S0DQ0@=`Rw1X2!st%fIRw?Ly{RR9`v!sM#/XFPyP0PwPyP{!#_]#[9Rw&0WQ-0V;Q04,w;60U;Q03,w;1w;I601;!s&#g01]R+0S&0RwS0340Q&0OwS04P;1v;7P81v;6H0M&0J;S0D&0I;RwP;Q02,u;S02g01^>&0FQ!s5$@Cd,ew&00?RIPwP;1u;QRQ!t]#eS0EQ!sF&P!sB$20E;:g01\!va#PQ!s@$S0F!sC#!#aF'Q0FP;PQQ!sb#2!sH$K0DCt!s$#20Aw@R@P2P71f1320B27#2dB0C;:8H0@R?bBbCbDX7;XE;XF;1X871a861Y:71Y:61a65'S[[[^7;^E;^F!|`#FQ0A#]PxP8P<PjO6bAQ03Q041v;8Q0D!t[%!t|'P@P!t3,1Y22^7!sj#xO1bAL0?P2Cg%]~P;P0!w]#H0HDRQ0C1~>~EO1j|vR~#820=|vEO%1~20K|vDR1J~ReWKWHP8P2O2!}W0!s/&Q0BeCgAz8z}B0L8z}EOCrbIb4b>b?b=b?W>W=!se=b1W1!#LL$gR}/;!#L>1gPRU!#OC#Uj!#L8&}!#L8%Pl!#L6$g%B}7Tr10rj!#JiB#2!#WJ$!#<<$!t8+SQ0=!#<%%Z!s;&HQ0>Pp!#<&B!#;t&!#;C-Hd!#Ho'G10pW!#9S$%@HRr/F]R}!#=4%!u1$H%Br,CqCHRU10qWRz!#;B&rTRr1:zL1<zc!#;4U!t]%G!#F/'!tC'UPq!#:w%r1:qL1<q!#J2N}P}!#:i/!wp1l`RY!wp$YgGK#2!vu#PtP`Pl!s+#20<Wl20;WlPgEkP2J0N!xd'lR`/F!xA'd!v6%l%B`7Tk10kg!xA5#2!#ET#!x31MPUPz!wu5!wg+\!w;,M%@MRz#B,CuCHRZ10uHR!#O='zTRz1:kLRT1<kcRk!w5H!t'%ZPu!v{&z1:uLRz1<ucRu!vq@!#EP-!vq-s!tx#Q0?%@d#B7To10olGD#2Ps!x1#PWPd!s+#1|dN1{dNPl!vq#O5W1A[133Pr!v:&4P81EMbRb/0sRM/:L1<Mc!u9881:bL1<b!#K{2bPb!#?&,P9PTP2PzPz!s;&Pd%UsRs,GHRz/0dRT!t2#:zLRL,ZdRb'i1hLdRL1f4bPHPzPd1|Hs1{HsPWEkRWPLe!#nQ#9PkP2PuPu!s}+1<Tc!{a#Rz!so#c!so#zdRz1f4cPWPz!s]$n011!ty,b5W1!s8&1!s8$1P8O1!s<H1!s<'10iVB0:KfVEO%8iRV1~Kf!s1#K?LneR8,0K#11nK8DRQ0<1nKfR8DRALVneRV,0i!sC#iV!sC$P8DR%9i1oKf!s/#^1omfDR10jfRm/GaB05jfaEO1>PmB06PjfEOb1!s$'Q09P2Q0;!#l#$Q06Q!#k_$PhPO!#kV%Q!#j^BROPO!#r++!sz#:!yr$5P6D3B03=56EO!s;,J!s;&JEO!#rX0WJX;AP2H09W;o"). Qed.

  Lemma fast_trip_rel : forall f ob', FR f ob' -> fast_tripG x s ON (fset_ob f ob') = true ->
    exists ob1, fast_trip x s (fset_ob f ob') = fsmap ob1 (fast_trip x s f) /\ FR (fsf (fast_trip x s f)) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##0=h01Ch11fh23ob1h31zh42HFh53ob'p;2p;4p;1p;5p;3p;6g012Gj26Tg00?>j22Tg04]>j4C!s8#X=j24Tg01J;j17!sA#AEj1J!sA#gjj11!s8#_6j1A!s/#C:j55Tg03^<j2:!sJ#B]j38!s8#gXj1=!sn#9Qj2<!s/#Tnj2;!s\#H\j69!sJ#k?j2K!s\#5Dj6@!s8#Tdj2I!sJ#6Kj1H!s/#<2j1ETg02fLj6B!s8#`gj6D!s\$`j6?!s8#b^j3>!se#37j2F!s/#BDj3G!sJ#[2f0R0g01X<38p=3f3R1f2R2f1R3/F03Gp=0g00CQR4g003\R51630p,1xR6p,1sR7p,2ONR81223CC#3P41461/22R9g03EfR:g01]3#7!s$%R;P6P7P7%J7R<%13%A6R=C0P3D5P!sA&P<f5R>,46R?#1P=C0R@P?D5RA,:038%=A/60'<X25,;5X14P41212!sU#A!sf$8P;!sj#%10!sb#P0E9#3!sM#0P91K12R2E@!sN19!sN$9!sN#g00E@R9f4R4!sw#B#1RC!te,P3!sP#f6!sA#3/2>!u%/%1!sC$!u>#R3,:058:%=3!tx/39P912B1R3#1RD!tQ/P!tx$12?4!tz$39P0PC1IB1RB!tz1PC!t2%!sM#P;P@P?P4P>!s+#%H>%E>P1EBP0EDb0PDPBE?b0PAP2E?12419>67A>67!uQ#!tm&4!tm-eW0W4W5W1o"). Qed.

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
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##5Zp'0h02f'i0!s+#h11bi011bh21fi021fh32f0h44modei03!s-$h53msgi04!s,#h61ni052a'i061xp;3p;1p;2p;4p;5g04b^j3ETg04dQj19Tg01^ej26!s8#e3R0j2;Tg00dMj1D!s:$Rj1A!s8#ZUj27!s/#f;j1>!sA#gBj1=!sg#9lj2<!s8#i1j35!s8#EXj1:!s/#caj42!sA$Pj33Tg03<Jj2C!sn#B]j31!s/#C7j24!sJ$oR1j1@!s^#J;j1?!s:#kgj28!sL#6[j5B!sU$QR2f2R3f1R4P1f0R1DBp=0g01fJp,1xR5p,1s;E1R6g03EfR7P7g00E@R8%98R9'6R:#9R;,62R<P0P2P<P!s-&1;2<R=P7P=P1g00[2R>P=%D1%A5'7%>1%=5'7'<R5A52<1P2P;P1%::R?C2R@932<n010!s#$2!s'#!sG$3P8P9P4P1C2,C:C2R:!sO&106!sO#1!sY#3!s'#103104f4=0<1RAA32<1RBn20!sQ05!s'#1P@P1!s@30!s@%7P<P1P>P<P5!uS+A!sV>@!u&2:!ti=31P1P5P>P>!vU1P=P>!vQ#!v4#3!uk&!v1#A!v15f7!uT#P!uMU>!uM$!tE&f6=0<3!sT>A!tD151!sc/5=0<4!sc=,4<!u:$4!u:#,4!wq%1!sq'b1X02P1O114<:X59X48!s7#3!xP#O3!sR$201021!s/#3!s0$!vZ$b3!vR3%@1A0<31R=P!xTY6!xT2=!xTiR=51<e!s|'%?4R!zP$!t'==1<=e184!td0183!tDP!tB#X22W6o"). Qed.

  Lemma floop_rel : forall n f ob', FR f ob' -> fast_loopN x s ON n (fset_ob f ob') = true ->
    exists ob1, floop_n n (fset_ob f ob') = (fset_ob (fst (floop_n n f)) ob1, snd (floop_n n f)) /\ FR (fst (floop_n n f)) ob1.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) ["FastRel"] "##U\p'0h03ob1h11Ch21fi001fh32E1h43HF1h51zh61nh73ob'h82HFh92f'i012f'h:1ph;2C0h<1Hh=2IHh>1bi021bh?1eh@2f0i032f0hA4modei04!s-$hB3msgi05!s,%61xp;2p;5p;1p;3p;4p;6g012Gj21Tg00?>j26Tg04m\j54!s/#dQj1WTg01^ej2V!s8#kgj20!sS#B]j3=!s/#C7j2Q!sJ#RMj4R!s/$hj4O!s/#J;j1I!s\#]>j4P!s/#b^j35!s\#dMj1B!s8#eRj1]!s8#ZUj2>!s/#f;j1A!sA#gBj1\!sn#:Jj3[!s/#9QR0j2F!s1#EXj1Z!s/#caj4@Tg03<Jj2N!s^#oTj4Y!s8#gXj1H!s/#^<j2?!t&#5Dj6K!s8#>]j1JTg051Oj2X!s8#ZOj2b!sJ$`j6C!sw$lj3G!sJ#3Dj2S!t:#dAj4a!sJ#6>j3`!s8$bj3T!s/#TnR1j2_!tt$lj2^!sL#[2R2f0R3g01X<R43=p=2!vP#QR5f1R6;`3p=3f7R7f6R8P5f5R9f4R:f3R;'6f2R<=T56C@3=/F3p=9g003\R=/_3p=8P5P:16;<AT563C@p=E1>63,^<p=;166395;<p=:P5P<P6P!sH$7g03EfR>1?637=<p=<1163,F<p=M%H6/13p=DP5P;16<!sY&LA=;<6!tM$Ug01fJR?!sZ#R@p,1xRAp,1sRBp,2ONRC!s^%RDD4#!u\#E@RE%WERF'VRG#WRH,V5RI16:;RJ,09PH109:RK,3HRLP3PHPK11L3G9X0=#8[[^7=^25RLX6?PAPBPCg01]3RKP!t-$P=PI10KJ!sl#K:RM!sl#N!sl$M11N!sl%P<!v>#RN,0K!sM$;!t;%MP<!t;#DERK5=I11M<1QIKP6CRCOW1X8@X7=X25!tC%%I:!t?&!s5$PNCPRDP>P2A5ABNP2P2%B3%]ARN'>%A3%\ARK3;RM!sU&8P3D4P4n010!s#$2!s'#!s6$106!s6#1010130103104105RO;[3%2D%2O'FP0!sm&JCP#2!tD'J!tD#P!t0'7!t0S#2PIf8RJ#IRO1689RD'0!v=#O8RO!v=#P!vd$O11P!wR'P3!t:&D!tU'!s6$7P8C:!tZ/f:RD!t\WP>PI16J7RP95ABP!s8#Mf;RO/03%ZGRQ97H3RR!sz1RSPEPF!{?%,NG97H<RT!t561!t5%PIP6PHf<RU#I/0DRV!u`#W!u`$V11W!u`'X:I!t]%!w-%SP!syA>PI!up$Df9RSC:RW!u2&=RV/03P!u%2!ss@H13H6RX!t`$611X!t`/J!w1#P6CY!t;$SPJC:!tn#SRX7<3%HX;M3!wn%1P=!s?#DR19<W3%H1!s@%!tx-OPD!wz$!tt#>R1!tt6RW!tvA!v<'OP!sO@RW!w$#!uF%W!uF-!yb&UPO!u;%U!u;-!{U&VPU!sB%VR07<61D06!u8,f?R0P1C:RX!u<&BRW!u<7Y!u<I0RZP!sQ@RY!u>#[!u>$Y11[!u>,A<X;Zf@RZ!zs#/D:P>fARX!s3#,?9R[!u%&6!tu&FRY!tu7\!tuEfC!{|$!sP@R\!tt#]!tt$\11]!yT+2>P>!vs$XPZC:R]!}s$3!}k0ER\!}kU!t##SP[P6EK!sy$[!sy0D!vO#!syS!wU#WP>!s$$21?J!tt1G!#3_U!s`#\P[C:?<S61D<D!#3q%?U!{i'KR[!w\7^!w\EP:P!sL@R^!wX#_!wX$^11_!wX']4]3]1P3!u[#%J3,?S!u]0H!u]ZYP\C:%J67<D%J</DOPE%B;ROPI!u`#1>6N1691R\#A;;KfL!zK#\A7H\Q!t82H!sU#%B9/>NR_%A9;;KR^10Y9A7H9!sS2R`!uY#a!uY$`11a!z3+5EPE16;URa#BR`!uV#1>3N16:VRb#ARc;;K!#9G%[PbD4Rb!ug3#2!sj#<PO1X;URUEK!sj%ON%Aa!sc+fJROPa!vL5#2PE%A:Ra!ur%%B8!uC#d?;6KfMRe1680Rf'0A7Hf!ut9A8=;dK10e8A7H8!uk3d!uk#g!uk$d11g!uk0Pc!tw#A;_3!uW'YP\!tp7!sT#3Pa1b:VR\!uU%%B:/>N?;aKRaP!v06P^!y?$2!}v$!uw%N167ZR^!uy8!ur$P<fPRb16SWRW!uh$W!uh8P<10bSA7HS!uc3S!#;m+S!#;m,!{#$!uW%ePf!#AT#eP7PZP:P3O4W1A=244P=PIPHPJPXPQCLPHA7HJQRe!sx#f!sx$e11f!#C/%ZA7H^Q!sJ$7QR7!sJ#^PZPHP7DER7!#C+#^Z1QI7P:!#C+$!{w$2!tv&1P6O1b>b1PcP\ECb1P`PUEC!~L%%J:,?V!~N%10Y!#=+Q!s^$a10[:A7H:!v=3Q!#8j+Q!#8j,eW4W3W1X95P3O1!#C=#G<63!tU%!#C@+Y!~JZOfIC:AG;<67<1AG:;</D0!w4&8PX!#AN#9P:!#AN#R0!wA&80R0!t|#1!t|$0DER01113R1CU!wG$PHP9PZ!sb$:P;!sb%G!sb&9GRG!sb#O!sM$GDERG!wY$O!wY#GP3!wY#!#Am%G89:,?X!w5'b!w5Q0P!t]%!va,BFXAE!vg#!#L2#O3!sc$001021!s/#3!s'#!sc&6P;P<O3b@b1P]P6EC!si#!s\$2n20!tS%1012!t\&W<!un#!sE6!tk%b?%IDR]/0J1SDJEC10]P1SDPECW1W;!s^20!s},b1!#Ja,X=!#L+#3CaW6o"). Qed.
End FastRel.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma ffx_of'_ob : forall s c ob r, ffx_of' s (icset_outbuf c ob) r = ffx_of' s c r.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) [] "##,yp'0h02obh11rh21ch38ic_adleri00!s2+h4;!s1#vail_ini01!s5/h5<!s4+outi02!s60h6!s5#data_typei03!s60h7!t4#inp!s`#4!s2+h86ic_msgi05!s0&h9:ic_next!tR$6!s4-h:;!s3'!tP$7!s5/h;9ic!s/#bufi08!s3,h<!sM#tota!uL%9!s5/h=<!s4+!sz$:!s60h>1si0;1ip;2p;3p;;g055;j24Tg0572j30Tg00B]j32!s8#8gl;1!s8#C7j23!s8#:Yg05<SR0P0g003\R0g05>ER1g05@7R2f4R3f2R4f1R5'4f0R630A034632]1]0P6g00E@R7fIf<f;f:R8f9R9f8R:f7R;f6R<f5R=P3f3R>P4M;1;06,32X11X00X87X67X37X=7X<7X57X:7X;0X47W9X70P8P9P:P;P<P=P3P>P4P5P6O;n0110;0001;01041061!s8#810710210910:100103105W2W>o"). Qed.
Lemma ff0_of'_ob : forall s c ob, ff0_of' s (icset_outbuf c ob) = fset_ob (ff0_of' s c) ob.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) [] "##,tp'0h02obh11ch28ic_adleri00!s2+h3;!s1#vail_ini01!s5/h4<!s4+outi02!s60h5!s5#data_typei03!s60h6!t4#inp!s`#4!s2+h76ic_msgi05!s0&h8:ic_next!tR$6!s4-h9;!s3'!tP$7!s5/h:9ic!s/#bufi08!s3,h;!sM#tota!uL%9!s5/h<<!s4+!sz$:!s60h=1si0;1ip;2p;3p;;g055;j25Tg05Afj20Tg00?>j21!s/#B]j32!sA#8gl;4!s8#C7j23!s8#:Yg05<SR0P0g003\R!s,#CQR1f3R2f1R3f0R4'5'01023/1432]0P4g00E@R5fHf;f:R6f9R7f8R8f7R9f6R:f5R;f4R<P2f2R=P3M;4'0/14,31X00X75X55X25X<5X;5X45X95X:0X35W8X60P6P7P8P9P:P;P<P2P=P3P4O;n0110;0001;01041061!s8#810710210910:100103105W1W=o"). Qed.
Lemma ffuel_ob : forall c ob, ffuel (icset_outbuf c ob) = ffuel c.
Proof.
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) [] "##,Xp'0h02obh11ch28ic_adleri00!s2+h3;!s1#vail_ini01!s5/h4<!s4+outi02!s60h5!s5#data_typei03!s60h6!t4#inp!s`#4!s2+h76ic_msgi05!s0&h8:ic_next!tR$6!s4-h9;!s3'!tP$7!s5/h:9ic!s/#bufi08!s3,h;!sM#tota!uL%9!s5/h<<!s4+!sz$:!s62;1ip;2p;1p;3p;;g055;j24Tg05C[j10Tg00B]j32!s8#8gl;1!s8#C7j23!s8#<SR0P0g003\R0g01fJR1f1R2f0R3'4#0%0232]0P3g00E@R4f;f:R5f9R6f8R7f7R8f6R9f5R:f4R;f3R<f2R=P2M;1#0,31X00X74X54X24X<4X;4X44X94X:0X34W8X60P5P6P7P8P9P:P;P<P=P2P3O;n0110;0001;01041061!s8#810710210910:100103105W1o"). Qed.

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
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) [] "##RHp'0h01fi001fh11ci011ch21pi021ph31rh41si03!s'#42a'i051bi062f'i072fmi082mmi094modei0:3msgi0;1oi0<1xp&0p;1p;2p;;p;3p;4p;5p;6p;9g04dQR0j1nTg01^eR1j2ZTg00W3j16!s/#OFj1PTg05ENj1W!s/#GDj2d!s/$aj15!sJ$dj2C!s/#Z0j1]!sp#n4j1lTg04e3R2j2t!sU#IXj1B!s/#KKj1T!s/#M@j14!s/#O6j1=!s/#Pij1>!s/#R\j1<!s/#TOj1:!s/#VCj19!s/#X5l;A!t&#b^j3\!tE#dMj1K!t<$Rj1J!tW$Uj20!s/#f;j1V!sA#gBj1I!ti#9lj2[!s8#i1j3s!s8#EXj1r!s/#caj4U!sA$Pj3kTg03<Jj2q!tC#Ydj1Y!s/#[Vj1XTg02kkj1p!s8#]Hj1j!t:#6[j5o!s/#iZj13!s/#Joj2h!s/#KOj28!sS#_<j2g!s/#`mj2f!s/#aMj2c!sJ#gjj1M!tC#3Uj1S!s/$7j2b!sJ#c@j2a!s/#e3j2N!sS#@oj1`!s8#fgj2_!s/#h[j3H!sA#B]j3^!s/#C7k20!vQ$jJj6m!s9#8Ik60!tW#05`k607!sC#l4j1R!s/#mbj1O!s/#oPj1QTg061>k10!xu#572k30!x[#5C[k10!uT#5Afk202!vN#kgk401!sX#34j4{!uh$lj1L!s8#4kj1z!s/#6\j1y!s/#8Qj1|!sJ#GQl9}!s8#:Gj2x!s/#<;j2~!t&#5;k20!x0#6=oj2w!s/#?gj2v!s/#A`k20!yN#6CYj2uTf2R3f1R4f0R5'8#L'Cp=7%z4/85#L,83p=?%y5#Sp=@%|!s-$;%T3%W!sG%!sT#Df5R6f4R7f3R8P3g01X\R9P!s$#4P5M9}p=i1845#Lp=e1x34/~5p=G!s9#,C3p=2!s0$!t8#120067/w8/v3%L4+04%L5'up=Fg05:YR:g05<SR;!s~#CUp=Eg05>E!ws#QR<g00E@R=%n=R>'ZR?#nR@'ZRAP2P<PAPA!s+#!}R#XRB#6RC#6#6RD#PRE%W4'd%54'C%]C!s?%!s$$PRF'CRG#lg03EfRH1t<ARI%B3%T3RJ%W3RK%PCRC37%43RL%53RM7?4%6D!sg&]#PRD97LM%=8%>8%<8%:8%@8%;8%98M;A?\85g00[2RNPI%K5RO%B8AD88C%48RP%58RQ7?3A7PQD%=7%>7%<7%:7%@7%;7%97M;ARQ#JRP'0%V5RR%IQRS'0'[As<A5RTP<P@P5%r?CURU9k<ARVn010!s#$2!s'#!sG$3P=P>!vr%,q?C!sO%Wn0110<!sO#101063!s'#10910:X0<RX%T4%44%Y3%X3%p9R9%j4EiRYDoRZPUP5n20!sg04!s'#5g06ESR[P1!tG$[P5P1P:P;P[P0P?1Z:;R\!s:$!t_#!s0#0P=!s-#f9R]%K6%36%]B#PRB'hR^'8,g6R_%3_1f^B'e'cR^%M^%3^#S'b'aR^#M!sE#^R`3G/N3f8Ra%`^Rb%K^Rc%V^R^PNP=%BaADaaC%4aRdf7Re%5aRf3?A7dfD%=]%>]%<]%:]%@]%;]%9]!w<#]#JRf,0cA2CfcA1Ccf!vw-101!t$$I]R],0^A2D]^A1D^]!sJ1EF/_5'E%K7%37/hBR]!uI#7Rf%3f1f]!uI%]%M]%3]!uI&]#M!sE#]Rd5Ga/N4Pe%`]Rg%K]Rh%V]R]!uH%eADeeC%4eRif6Rj%5eRk!uH#ikD%=a%>a%<a%:a%@a%;a%9a!uH#k#JRi,0hA2CihA1Chi!uH7kRk,0]A2Dk]A1D]k!uH3'En1!xf#;!xf$110:01!xy&!z/#121!yZ$;%K4%34!uk#l!uk#4Rm%3m1fl!uk%l%Ml%3l!uk&l#MRB%3lRm5G6P7%`lRn%KlRo%VlRl!uh%7AD77C%47Rp%57Rq7?8A7pqD%=6%>6%<6%:6%@6%;6%96!ue#q#JRp,0oA2CpoA1Cop!ue7qRq,0lA2DqlA1Dlq!ue;8!ue'201AH456!{e-1!sR#3101Rr!s<01100108!{r+!#4V,1dEK/CM/CF#lPHPIA\Q75PNPI10Op10Rq'[PTP!~&3!}iAPJPL%Y8%X8P9%j3EiDo!}^76!}^$P!ty'7!ty/3^X2A!t~4Z!sm>!~<-P!~88AGa_`/N3PePbPcP!}H$10ci!zD#!|f$!zD610^k!z@#!|b$k!|b8AGefd!|-#jPgPhP!{}&jADjjC%4jRk%5jRi7?6A7kiD%=e%>e%<e%:e%@e%;e%9e!y;#i#J!{V#!{z#k!{z$k!y;7i!|F#!{z#i!{z$i!{z[AG7BmP8PnPoPl!u_%oPA2CP!z^$P!v#7lSA2DS!zZ$S!zZK7!zZ7!x]7RS-09[!xT$GPXPUX0<RUPYEm!s9,PYJ08J07!y'+<PAAH345RA#RR@#W,dE%5@'C/CF!{/$H834RH#RRF#BADFFC%4FRE%OH%5FRF3?A7EFD%QHRH#=%>H%<H%:H%@H%;H%9H!#;z#H!{p$AH783R8#RRI!sp#IIC%4IRH%O8%5I!sp%H!sp#8R8!sp#!#<l5RF#JRH,0O%IFRF,0R!|cD1!|c5U%T@%4@%QARU#Y%XU!|k#@EiEm!{bFHaejRa#QR\?G!{l$%RaR`!{o,%B`AD``C%4`Rb%Oa%5`R`!uP#b`D%=\%>\%<\%:\%@\%;\%9\!uL#\#JR`!#:8$`!|P$`!zr7\R\!#:8$\!|T$\!|T9Hej6Re!to%!|^$%ReRd!|a/dADddC%4dRg%Oe%5dRd!to#gd!toAd!|c%d!|c$d!to<!|c#\!|c$\!|c]8BmPI!|c0HA2CH!|c$H!|c8FA2DF!|c$F!|cIj67#O9H45!|i>!#8C/=^[Se&06AP3P4P5B05345P3&03420234H01C{5^[eW3X1;X4:o"). Qed.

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
ltac2:(KReplay.run1z (kr_t_InflateGarbFast ()) [] "#$fZp'0h01Ch12E1h22AGh32L1h41fi001fh53AG1h61Hh72HFh82c'h91ii011ih:8ic_adleri02!s2+h;;!s1#vail_ini03!s5/h<<!s4+outi04!s60h=!s5#data_typei05!s60h>!t4#inp!s`#6!s2+h?6ic_msgi07!s0&h@:ic_next!tR$8!s4-hA;!s3'!tP$9!s5/hB9ic!s/#bufi0:!s3,hC!sM#tota!uL%;!s5/hD<!s4+!sz$<!s60hE3ob1hF1pi0=1phG1nhH2EchI1ahJ1ci0>1chK1ehL5fbitshM5fdisthN5ffromhO5fholdhP3finhQ4flenhR3fobhS3fophT4f!t7#U2mmi0?2mmhV4modei0@!s-$hW3!v>$A!s,#hX1oi0B1ohY3ob'hZ1rh[1si0C1sh\1zi0D!s'#E6f_!t\#i0F6f_!t^#i0G6f_!t`#i0H6f_!tb#i0I4f!v1$J5f_leni0K4f_obi0L!s-#pi0M5f!v5%N1xp%0p&0p;2p;1p;3p;6p;4p;;p;8p;9p;5g06GBk208Tg05]Hj14!s/#h[j3CTg06I3k106!s0#1>j1n!sB#l4j17!s/#5;j25Tg005Dj6u!s8#72j33!s/#C[j1!sx$Afj2;!se#Jdk40A!s0#L\k30L!s0#NTk20J!sh#?>j29!s9#PJk20[!s`#oPj1l!s/#mbj1k!sK#@oj1B!s8#M@j1wTg0147j3Z!s8#8gl;!sy#0C7k20T!sB#RMj4z!s/#2Gj3g!s/#>ok20b!s0#?kk20a!s0#9QR0j2@!sa#R2k30P!tS#REk30`!s0$`k80_Tg04dQR1k10O!s[#^eR2k20!tZ#4kgj4U!s;#TnR3k20^!s]#34j4!s/#0Z0k10?!s0#OFk10>!s0#dMj1<!s/#f;j1:!sj#eRj1N!sU$Uj22!s/#W3j1m!sA#gBj1Q!s8#Klj1!wN#0GQl9I!s/#Joj2!uD#5`mj2!uC#5e!tO#!sf$KOj2M!tX#:Gj2oTg03<Jj2x!tv#caj4S!sT#fgk20!x7#1EXk10G!x8$`j6e!s^#TWk30F!s9#B]j3D!sL#SBj2h!tb#m\k50W!sB#6>k30V!sC#dbk30!sM#0iZj1}!t-#_<k20!v9#5aMk20d!sC#gjk10!yo#33Uk10S!s0$!wy#R!sN#c@k20c!vL$dk20!u7$=oj2~!s/#?gj2{!s/#A`j2y!s/#CYj2|!s/#<;k20!yU#5<SR4f2R5f1R6f0R7'53Dp>0K%w5?Z67p>0Eg00[2R8g01X<R97D!s;#4g00E@R:/h7p=Kf3R;%75+08%46,h:=D:7'@p=fg05:YR<f4R=#l%l;3Dg05>ER>%k5%k63D/@!sO$H%47,h:p=EP=P;P5P6P7I0W=D89p=O1;56/97p=Ff6R9f5R?!sL,CUC^p=T208;51h:6!tI&>0Z%k69D>5/@!t~#Y%l69D<!s4&X%l==D<;%k5=D>6!tS&r!u3,p>0I%76-08!sX$=v%:!v,%=`!t3'p=RAD:!v@$Q!|U#QR@@0V!sI#GP@P=19;5B0D@67CSp=_!u#'CU=D?!sZ#5!s8%1967CUp>0N!sS%p>0]P@!uQ&S9D=;p>0\A3?=!uf+p>03!tS#!vQ%5D:p=Wf7RAA39?=P;%8!t5$;D7p=!sq-p=t%}6/b7p==%<6/M7-0U5p=>%}51a67'M#6-0d;p=A&0C6%}7$0S+0R-0c5p=?1M67-0M5p=1!s1#,!s0#0%B?,59/~=/{;%65'y%66'|0077p=cP<P4&0C;,o=%}5+09002!tX&J%B=,5?/~;/{5!sZ#y%67'|p=V159?/5=!s@%/y6/|7p=Y!sq&5,o;%}6+09!sm%d15?=9D49%w;?Z56'@!wr$XP@P;195!t;&[P!v3,!wB&<!u9##6p=j&0S7-0R6p=i1o56009!sF#;!sF%!uf%P!tL#P5207!x9%s209!sP#2!sP#115=;/~5/{6/y7p=q!sS%1|!sR%p1~=!u@->00!sF$!th%>0HAD<!xa$:AD>!s/$=AD4!s/$@!u+#20T!u<$zp=\20856P0%45RB:0K5;%4;>0E;BAC?;5$06$04AC9=;#nRCAC9?!s/#DPCPD%7D!s/&4?RD#KS00CfDH[P7%4=RC:0K=?%49>0E9Df8RD?C9?!sv%P4%4A,5DREf:RF?C7ARG#nRHf9RI=CFA#nRJPHPJ%7J!s/&EI!t%#X84P4PA&06G$04!s4#7PEP5EuACIE9!t&%%4Dg003\REg05@7RGf;RJ15F7RH;3DP7f<RK15J6RL#ERM%8LRN1;KLRLDOX4GP6A3JFDROPJPFP7PDH0AEuPO!tQ#H%8H1;JHDOP@PLf=RL?3KFRHPL15K5RO#ERP%8OROP7!sr#@P7AFKJ6RQB0LKJ6EuA3KJIPKPMPNPQDOg01fJRQPOf>RO?3LJRNPO15L;#4RM#K!se#OL;RRDOXGQP7%8KRS20JK5EuPHPLPPPSAFLK5DOPEPMf?RM?3OKRSPM%K7!tW#P1;MORH/9=RTDOXIEP7!xj#[L;EuPNPO%K;%8LPR!tY#6ESRRPM15O=RNPKA3MNKS01PM%8NS021;MNS03FT%l7RUf@RV?CML#nRW%k7RX%7WRY%77RZ%4Y%EMRYH0Z80YW40XX9RPRPMPOPKPSPMPPPHFTPV15M?RWPLA3VWLPV%8WR[1;VWR\FTR]PUP]PXPZP]PZPYCfDr!sm#GPSPVPWPLP7PVP[P!sQ#\PVPM!sm$MLRS!so#MRZ1;VMR]FTRX#lRUP\%kXR^%7XRX20IXYR_7v\Dr!x^#@PT!sy&S!sy$7FTR[PUP[P^AvX[_!sL#@PQPP!sL-719]?!t,$WPUPW!sP$W!sP#GQ%BHRQ=`H=%EORW,RQP4%w7RQ%47R_;Z?RXfAR^?36OP^%K9%86S04AF^69DORUfBRP/;5R[%B[R[;`A]0]2POPFPIPDPAP9P!#:?,M;LRT#wS05%4TS06fJRT3ZR\fVR`!z|$!sZ4!sX#afSRb33P`fKRc#K%8aS07AF`acDORdP6fWRePK!sf7!sd#f';Rg%BgfLRg3`eW0W2X?:X=:X::XD:XC:X<:XA:XBEX;:X@:X>E!u49O;n011010001;010610810310:10910410;10<102105107PAP7O2P4%KBRB,R[^0U^2XPO%EfS08-0T:X0dX2\!#$\~!t\3CzAgWH=P:%K?RWA3^VORHP^!}`#VR\1;^VRd/99DOX\:P6PY20QWYg01X\00b7%wV-0a7'@B0P:A6%4^RW>0P:6+0Q[^9:<0`DEu!z-$Y!{n#DOPHP^%EVP\PdP9!u+#L0_&0O:Rd-0B:R\$0ORH-0B@R]A3P^MRZPP%8^RY1;P^RS/9APHPZPPPYPSCURS,GHRYP7PHPSD_J05%KW?gY7'@XEE-0^EP3PEP]fCR3?3PVRYP3%8PRW1;3PRSPDI0NRZPHPYP3PW!sx,W/9720]HSI0\%EPRY?gW!sz%P315PDPVPZC^RZP3!|b$SC^RSPZPS%7S!s/%!~M$HP7P]fERYfDRS!t?#ZPY%8S!tL#YSRX/9F!uB$YPWPXCURX!tH$!uB$X!uB%ES!tF%P0P]fFRW?3Y3RXPW%8Y!~}#WYRU/9J!sV#PWPZPUCURU!sk#ZP6PHPU!sk&Y?gZ6fGRZ15WKPSA3ZWSRUPZ%8WRX1;ZWR[/9KFTRhPZ!u{#PUPZPXP[!#3K#hP[%7[!s/&EW!uL+HR[?3ZYR!s=#8Z!sn#[Z!t\#LPH!sQ#PX!t\+P;!tZ-[fIRUP[PWPU%8[1;U[J03,GH;g=P0PT!tI$T%8U1;TU!s@%R0%B0R0;`?1W0UPc15TVP[A3cT[R0Pc%8T!tK#cTRh/9VFTRiPcPTP[P0PcPXPh!uM$iPh%7h!s/&ET!u;&gPcPUPg%8c1;gc!t<&h%Bh;`AfMRhPgPTPh%8g1;hg!sE%#B/WgP]PHfNRT?3hcS09!t~#hS0:1;ThS0;CURi!ul#IPHPiD_fORX15TSPgP7C^R0PXPTPgA3XTgPX%8T1;XTFTRjP0Pj%7j!s/&!tr%XF]PiP]P2P@PHP]fPRi!uI#PiPXAFiXYPH1GH7P!xo#7D_G]1GH6Rj%Bj;`K1GH5#BfQS0<'WPbfRRj/5[Pi!sZ$;P!}>#;D_!t`$bPjPiP;C^RkP0Pk%7k!s/&Ej!tT#]3]5]1!xc#!sP&bPjAFbj[PHAtH67Rk!ue#!sw#k!tS#AtH56!vh#k%Bk;`MAtH;5!vY$fTRk'WPGfUR0=3`bP2!#Cv#RP1P\20B<4RlP=P2P:PdPlP7P1P:!s-#f[Rm19IWRng00WXRo$0?$0>Rp,=nRq7>nRnPnPqPpCARq??qqRqPqP5fZRn/5iPq%<qRr%:!s=#8P:%N=Rs,2r%mo!sp+t?1srA0trsn!#6<#0002!s'#!sV$Q!sV$q%mo#m!s$'!s^&o?1sqA0oq!s^37FcDJPn19DYRs1=sp!tv#sRsPs!tv46fYRs/5XRr!tx%u!tx-;Rv,2uA1tvuA0tuv!tl7!sJ$qA1ov!tX$!sJ2EVDJn10110B!s9#1110A01n20!s9#=00012110@10BPe19?PRv1=v!t|$vRvPv!t|4`Pg%B!tv$v!tv-7Ru,2vA1tuvA0tvu!tR1#6!tx%!sL$!tx#u!tx$!sL4FYCd!tz%?!tz'=01AC67`Ru!u%&N!u%$010C10>Rq!yX/P!yS8Pm1=IpRv9>IIRwPwPv!uH$v??v!uX%5PnPv%<vRw%:!s8#8P:fXRx93mnRy#NRz,2wA1tzwA0twz!wH7yRy!ut$oyvA0ovy!xz:=DpRy9>DD!tE$y!tU$y??yyRyPyP6PsPy%<y!vv#!s8#8P:A3nseRz#NRw!v|%w!v|$w!tR7z!tv#yA1ozyA0oyz!xt^=?!tv$??!tv8`!tt5e`kR{#NR|!tt%|!tt$|!tt7{!sJ#!tt#|!tt$|!tt3!xn7P!xi9uPqPu%7qRq%7uRu%4!zK#u%4u!s@#1Wu`FXDH!#GA$]P{PeP`AFe`gPHP7PPP=C[J0<%B6=`63%B5/Wx!ya2A!#465^R{19AURU1=UpRG7>URUPUPG!vA$G??GGRGPGP5f]RU/5bPG%<G!~-#!s=#!vH${UmRq!vH%!~4#|!~4$!vH8qRq,2GA1oqGA0oGq!yj8U199[RG1=GpRu7>!tL%u!t\$u??u!v%#uP6f\RGPj%Bu%<uRy%:!s=#!t\$UGnRv#NR}!wZ$t}yA0ty}!}r9v!#48%ovuA0o!#482!}r#!yxLn19;YRu1=upRy7>!tt%!y}3r!y}%r!y}+12r!}=#w!#7M#!{i612yz!{e=!#3_:sRy!yt8r!x|EP{1=ApRu9>AAR~P~!w?45PUP!w:$~!w:+12~|!xf#~A0t~|!u;7uq!xb#!w&$!xb;=9!tD$99!#77#!x]4!xq#!tD#q!tD-q}!xN#qA0tq}!tD8v!xH;!#3@Mn1=;!th$;;!#3@#!th3s!tf%v!tf-vw!#5+>12u!xA$!tf$!xAHP!x<9!ye%7rRr%7yRy%4rR!s7#4!yq#r1WysFX!#@t'=g00E^P]fhRyfgRrfe!zL#AFyrUPH!#Qu59IPbPYC[G]!#Q`59IRr%Br;`k!#Q?59I#BfiRr'WP4faS0=9ZQ_fmR_fjS0>736P_%E6Q04fb9F_6DOfnR_/;5fcS045gBP]foRBP;flP!s+#d9FB;PH!#WI#L!#RZ-!tq#nPg!tq$V!sE3!tT$%KC'R!{X2T!#5V5uS0?PYPS!#Lc#^!ss'!u\#Cf`'9RQ1=Q!~2$QRQPQ!~245Q0>,5I!~8%Q!~8+Q0?frS0@73IRu!#<_$QA1tzQA0tQ!xe/101!#4;$uRu!#9=$u!~L$u!sJ2!|7$ftRy!tx3PK!tz#Qf_S0A'9!#@y%w!#@y&w!t}$w??ww!#>g#6PDPr%Bw%<wRr%:!s;#8P:fqRv93yD!#7n#},2r!|h#!#4C#}!tU1!#68&!#7p#w!~4#wA0owq!sL3!#68Mv!uA/!x0%!uG#w/9GRr1=rpR~7>!{B#rP~!uC$~??~~!#4K#?ff%B~%<~!uA#!s9#!#8P#v?_R_!#:-$!u>#|!u>$|!u>9_R_,2~A1o_~A0o~_!u>5!}H7fp9C67S0B!}O8~!z3EQ0?1=CpRr9>CCRCPCPr!uQ$r??r!ua%5PIPr%<rRC%:!s8#!#3@#Cz!yY#CA0tC!yY612ru!yU#rA0or!yU8Py!{2$r9>Q!{3%!tD3!y4%<r!{/#!tD+Q!#6f#!zw$}!tD8!#8+#!tD$!xv2!#6fMv1=w!th$!zf&!th3?!tf%w!tf-w!#9l#!#F@#|!tf8_!xF#!tf$_!tf3!xD7Q!x>:!z6#r%7~R~!#6l$4!z$#r!#6n$~Q00,Rr!#6i%1]7]0]2Q0>Q05Q06fvRr3Zp+01CR~!s,#@S0673aP~%EaQ07fwS079F~aDOQ08!sG#DRa/;ffxRf3gP]!s8#ER_!#5P0!#6k&M;LRw!sH#BS08P_PwfyS059F_wPHPkPbPjQ0<Pi!#TH#hPgM9IPBQ0=!#60#0!sG4!#61#!#6c2!t9%M;L'W!{2$!t_$HRB!#6p4!sR#!t_#gP_PBPgf|S0=9FBgPHPeP`!t>2M9IQ0@P7!tY$!|:16!|:5!tB#MRw1bspR|/ap,jsRq,in<0;qS0>0025S00!#7h4!tk#!ta#qQ08Q071MG|R|Pm!#3&#PS3tRQ,2!yX#Q|A0t|Q!#<x0#6S0B!sQ%^Vo!sQ#mA1oQmA0om!sQ6CFYS0D;s!t{$LS0E1bxpRQ!t|$xR},is'o@01}6S0F!tv7PFM;LS0G!se#A'5Pr1Mm!}X#n!tQ%3PtRr!#97$r!}>$r!tQ5HDq!sS%VMo!sS#nA1ornA0on!sS4Rr3p!}MI!t^#I1b0pR}!uB$0Ru,i`<0;uRu!#7]4!#=-#!u>#If}'5fs1Mx}R}Pe!tf'tRC,2}A1tC}A0t}C!u;5J!u;'LKo!sS#eA1oCeA0oe!sS4RC!u;'!#F}2BS0K!~#8z!z'EQ0015qkP|PmQ0BQ0CI00S0C;s7Q0FQ0GPbPQPnQ!w4#;pr!vcIQ0IPiP}PeQ!uV#=puC!#4&6!u%9CPzPC%7zRz%7CRC%4zR!s7#4C!s@#%KO,RC!#4&#1Q04!uD&!}[$JRC!yz5!#AQ#!wf#K!sI#GRz33S0JPCQ0KQ0Kf~S0I5FCPsPx!}k2M9IRu/9yRy1x\75tHJ0<!vj+!vb'6!}g/NR}1bnpRr!yM$nRQ,im!{i$Q5RQPW!}d7!}b#|P~Pf1MUrRrP!#Pl$PYStS0F,2rQ0F=!{f#0F90t!{g6F!sV%P^oS0H,2GQ0H=1o!s,#90oG!|?6!}j#G!xH$>0026S0>Q0D+0H!xDI!z$#CS0D!w}7S00!v==15|0PrPG!yg$H!yv$H=sQ7!#9+#C!tNLQ!tI9RrQ00P!s'##7S00!#:P#!s3#4!tb#!#:S$Q00%KV!#:T&1!{c&]P}P|!x%#KRr!s1#AF}|~PH!#U`#mPn!y+,M9IPf!uK$5P7CS,x\!#7n1!u\#6!sp#P1bG!#7Z&GR~,iU!xq$~=R~P[!#k[#!xu2!z[$0P_fzS0DQ0A/M|R|P{!xG%ZWtR[!#7Y$[!#7Y#[!xB5A!#8+&o!sQ#{A1o[{A0o{!sQ6>!xm#C!#7Y%OS0F1bmpS0B!t|$mR[,iG!t|$[;S0L!t{7PL!zp#Z/5a!#>'#B,M{!#z<#!tP$WYtRW,2[A1tW[A0t[W!#9V5!#5C&3Po!sS#UA1oWUA0oU!sS4RW!#7X6!zA#}S0M!xv8}!wX3Q00/5eP|P{Q0AQ0>I00R|=s~7Q!uV$`P[PUQ!tc#;pW!t:5Q!t5:WP}PW%7}R}%7WRW%4}R!s7#4W!s@#%KS,RW!y}+]Q0FPZQ0E!s-&F?FZaPHP{!y{3!#>_#5!yz$;1x:!y|,20:~~20=wwS!w:#C0076RU207|6R|Q0D'5RZ+0@RWQ0D9Z{eR{'@RS%KYRY,ReR}'@R['@P<P~!t-#[P>PwPS!u8#P{P4PZP0D\PICzD\D\AC~UwRUAC~|wR|PUP|%7URU%7|R|%4UR!s7#4!z]#U1R|Y!uZ#eW1XW:P7O1P]PwPqPC!s+#Q089FwqPH!|V3Pk!u]$7!u]$6&0G:!u]/QQ20=rrRqQ0GQ0H/5fRw!uP#|AZG0fRf'@RG%K3!uN#0RU'@R~!uN$QPqP~P>PrPG!u%#PfP4PwPbD\PA!uM%Q0G=CQrRwQ0H!s/$QPwPQ%7wRw%7QRQ%4wR!s7#4Q!s@#1RQ!uQ'!y%'1!y%%D01XXdXV:!#}9#2!#4P'1!#4P$D10BXF\!v'&M!#E/6!|L#]=3zaRaPzP]f{RQ9Fz]!#D\3PTM9IRi/9vRv&0G\!#9u$1bkpRY!}c$kRw,i0>0;BwRw00:w20=__RfPgQ0=Q0@1MeYRYP`!|{%MOtR|,2YA1t|YA0tY|!|{4|!sP%KJoRU,2`A1oU`A0o`U!sP4UFYRG15gXP!t-#|PU!|c#UQ0@'5R|!wu#YQ0@9Z`XRg!wi#%KLRq,RXRX'@RZ!ww$wPfPZP>P_P~P!sl#gP4P|PhD\P6!zF'wG_RGACwU_R!|6#U%7GRG!zK%4GR!s7#!zM$G1RUq!ws9=01P6O1!#A50!#>p+!#a6-r!za1!wN#!wE#jQ0?'9Rk1=kpRe7>kRkPkPe!#Nc#e??eeRePeP5!#FX6PI!xX#JQ06'5Pe%<eRL%:!sV#!#T[#rJBRB#NRV,2LA1tVLA0tLV!#O54%QBRB!#D?$B!#D?#B!sJ2!#R?$C1=ypRe9>!#Z<%!tp36!#@z#I%B!tW$y!tW+Q0J#NRL!#gZ$L!#gZ#L!t/1!#V0$!sN#QRy!tW%y!tW$y!sN3!#XJMz!#ZK#e9>!#qm%!t}3]PQ!ty&Q!ty+%NaRv!#J'$v!#J'#v!tw7%QaRa!tu%a!tu$a!tu5!#Rc6p+01F9C67Re!#8>7Q!y[H1=j!#T{#jjRjPj!#X'5J!#T}$J!#T},JV!xn#JA0tJ!xn612rB!xj#!#T}#!xj<upRC9>!#eq%C!tD$C??!#YY%!xj#PC%<CRu%:!s9#!#ed$!z5#L!#nr#L!tE7Cy!xX#CA0oC!xX2!#X+Mz1=ipRz9>iiRiPiPz!ti$p??ppRpPpP]Pp%<pRz%:!s6#!tF$zv!xO#zA0tzv!tf7pa!xI#pA0opa!tf3!#gl7!x>9ePQPe!#8H$7eRe!#8F$e%4!z'#Q1We]!#3X$3W1W7!$8af101;1!$7'C!ym#nPmP5P7O5W3W5W1XREWNXS:XM:XQ:XL:XO:XT:XP:!t<69!t<$0!t<#9110I10M10H10E10J10F10L10G10K!sU&3150cRD!$'D#`!$01#bH0AEeP`PDPbPHP=P^P;C[C^Rc!sG$bAtH=;R;C^R:#lRmPc%k:Rn%7:R:%E0-0I:R07vcDr!sj+!$,v#^!$,v';PmP;PnAv:;0Dre!uZ&UHX4@!#<@80!y^#9!u##O3bFQ09PTQ0:Q0;P3I0NP?E!sj$!sb-!y$%12!s/&W6W1!sD?XEE!sE7!yF%bKb0b7Q0220JO=EeQ03B0LM!s1%1!#8<#=PK!vR$ACMOK#nB0FMOK!s5$N!s5&NKEeb0!s$&Yb0PAP5E!$?N#WH!th@Z>X84XJ4X[<o"). Qed.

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
