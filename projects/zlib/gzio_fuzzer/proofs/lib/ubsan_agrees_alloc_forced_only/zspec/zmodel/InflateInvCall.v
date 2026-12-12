(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/InflateInvCall.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 18 of its 135 lines of code are new or changed and 6 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb ModelRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import InflateInv InflateInvRun InflateInvTab InflateInvKit InflateInvApi InflateInvLoop InflateInvW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_InflateInvCall () := KReplay.lz_vm "##QAI47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only5zspec6zmodel<InflateState=i!s3%_state!t?~!t?'5icall!t7~!t7,regs00C!t7v:!t7&Inv5LRNGqK!uD~!uD$2iw01!yB,4Init5Logic2eq!u[y!tN07is_hold!t7~!t7'r!t7~!t70s_bits!uH~!uH,bits!x+83and!zb~!zb&SRNGq!t3~eInv4CINV!t2~!t2$R!t2~!t2'W!t2~!t2&5CROSS!t3~eInv9LRNGq_iff!t7w>!t7,Call2URK!{F<1C56Stdlib6ZArith6BinInt1Z2leK!#;G>!s`?t!s`@2!sD=8positive!sKI3!tR<3pow!~429Datatypes6option!~;y4Prog3blk!#4l~!#>_%s_window_!t=z6ZIface7arr_len!uH~!uH%9!uH+!t9~!t9%8is_w!#8J;2or!#=P~!#=P%!tR$sizeC!tR78eq_ind_r!#;M~!#;M'next!t7~!t7,have!}m=ad!#?E~!#?E$6ir_pu!ud~!ud-lef!t7~!t7&5ir_in!vV~!vV,out!x'=sub!{083iffK!#73B2!sHD1!t'85proj!sA96!|P%!~@84True00!sB85False00K!s_=!t?99!s_$_ind!u~9not!u:=2!t=82eq01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Definition UR (s : inflate_state) : Prop :=
  SRNGq s
  /\ (0 <= is_bits s < 64 /\ 0 <= is_hold s < 2 ^ is_bits s)
  /\ match is_window_blk s with
     | Some _ => arr_len (is_window s) = 2 ^ is_wbits s /\ (is_wsize s = 0 \/ is_wsize s = 2 ^ is_wbits s)
     | None => arr_len (is_window s) = 0 /\ is_wsize s = 0
     end.

Definition UI (s : inflate_state) : Prop := UR s /\ sinv s /\ binv_saved s /\ cks s.

Definition zcall_ok (zc : ZCall) : Prop :=
  Forall (fun b => 0 <= b < 256) (zc_input zc) /\ zlength (zc_input zc) < 2 ^ 32
  /\ 0 <= zc_avail_out zc < 2 ^ 32
  /\ 0 <= zs_total_in (zc_strm zc) < 2 ^ 64 /\ 0 <= zs_total_out (zc_strm zc) < 2 ^ 64
  /\ 0 <= zs_adler (zc_strm zc) < 2 ^ 64 /\ - 2 ^ 31 <= zs_data_type (zc_strm zc) < 2 ^ 31.

Definition zret_ok (z : ZRet) : Prop :=
  0 <= zr_consumed z
  /\ 0 <= zs_total_in (zr_strm z) < 2 ^ 64 /\ 0 <= zs_total_out (zr_strm z) < 2 ^ 64
  /\ 0 <= zs_adler (zr_strm z) < 2 ^ 64 /\ - 2 ^ 31 <= zs_data_type (zr_strm z) < 2 ^ 31.

Definition XPOST (NI NO WN TOT0 : Z) (w : iw) : Prop :=
  LRNGq NI NO WN TOT0 w /\ sinv (w_s w) /\ binv w /\ cks (w_s w).

Definition UIleaf {St : Type} (p : inflate_state * ZRet) (_ : St) : Prop := UI (fst p) /\ zret_ok (snd p).

Definition leave_ui_stmt : Prop :=
  forall (St : Type) (hooks : zhooks St) (flush NI NO WN TOT0 : Z) (w : iw),
    0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 -> XPOST NI NO WN TOT0 w ->
    sall (fun _ => True) UIleaf (inf_leave hooks flush w).


Lemma arr_get_of_list_In : forall l i, 0 <= i < zlength l -> In (arr_get (arr_of_list l) i) l.
Proof.
  intros l i Hi. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 i 0).
  unfold arr_inb, arr_make. rewrite arr_len_init.
  replace ((0 <=? i) && (i <? 0 + zlength l) && ((0 <=? i) && (i <? zlength l))) with true
    by (symmetry; rewrite !andb_true_iff; rewrite !Z.leb_le, !Z.ltb_lt; lia).
  rewrite Z.sub_0_r. apply nth_In. unfold zlength in Hi. lia.
Qed.

Lemma Forall_arr_of_list : forall (P : Z -> Prop) l, Forall P l -> forall i, 0 <= i < zlength l -> P (arr_get (arr_of_list l) i).
Proof. intros P l H i Hi. apply (proj1 (Forall_forall P l) H). apply arr_get_of_list_In. exact Hi. Qed.


Lemma s_entryM_fields : forall st,
  is_hold (s_entryM st) = is_hold st /\ is_bits (s_entryM st) = is_bits st /\ is_window (s_entryM st) = is_window st
  /\ is_window_blk (s_entryM st) = is_window_blk st /\ is_wbits (s_entryM st) = is_wbits st /\ is_wsize (s_entryM st) = is_wsize st.
Proof. intros st. unfold s_entryM. destruct (is_mode st =? TYPE); [destruct st|]; cbn; repeat split; reflexivity. Qed.

Lemma SRNGq_entryM : forall st, SRNGq st -> SRNGq (s_entryM st).
Proof.
  intros st H. unfold s_entryM. destruct (is_mode st =? TYPE); [| exact H].
  destruct st; unfold SRNGq in *; cbn -[Z.pow Z.le Z.lt arr_get arr_len ARRB] in *.
  destruct H as (Hm & Hrest). split; [unfold HEAD, TYPEDO, SYNC; lia | exact Hrest].
Qed.

Lemma inflate_m_W1M : forall iv {St} (hooks : zhooks St) st zc flush,
  inflateStateCheck st = false ->
  inflate_m iv hooks st zc flush =
    let '(stop, w) := inf_loop iv flush (W1M st (icall_of_zcall zc)) in
    match stop with
    | SRet rc => sret (w_s w, zret_of_icall (w_c w) rc)
    | SLeave => inf_leave hooks flush w
    end.
Proof.
  intros iv St hooks st zc flush Hc. unfold inflate_m. rewrite Hc. unfold W1M, s_entryM, LOAD, wset_r. cbn.
  destruct (is_mode st =? TYPE); reflexivity.
Qed.

Lemma zcall_NI : forall zc, zcall_ok zc -> 0 <= zlength (zc_input zc) < 2 ^ 32.
Proof. intros zc (_ & H & _). unfold zlength in *. lia. Qed.
Lemma zcall_NO : forall zc, zcall_ok zc -> 0 <= zc_avail_out zc < 2 ^ 32.
Proof. intros zc (_ & _ & H & _). exact H. Qed.

Section Call.
  Variables (st : inflate_state) (zc : ZCall).
  Let c := icall_of_zcall zc.
  Let NI := zlength (zc_input zc).
  Let NO := zc_avail_out zc.
  Let WN := arr_len (is_window st).
  Let TOT0 := zs_total_out (zc_strm zc).

  Lemma LRNGq_entry : UR st -> zcall_ok zc -> LRNGq NI NO WN TOT0 (W1M st c).
  Proof.
    intros (SR & (Hb & Hh) & WS) (Zb & Zl & Zo & Zti & Zto & Zad & Zdt).
    pose proof (s_entryM_fields st) as (Eh & Eb & Ew & Ewb & Ewbits & Ews).
    apply LRNGq_mk.
    - apply SRNGq_entryM. exact SR.
    - unfold CINV. subst c. unfold icall_of_zcall, W1M.
      cbn [w_c ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
      rewrite arr_len_of_list, arr_len_make. subst NI NO. unfold zlength in *.
      repeat match goal with |- _ /\ _ => split end; try lia.
      + intros i Hi. apply (Forall_arr_of_list _ _ Zb). unfold zlength. exact Hi.
      + intros i Hi. rewrite arr_get_make. lia.
    - unfold RINV. subst c. unfold icall_of_zcall, W1M.
      cbn [w_r ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
      rewrite Eh, Eb. subst NI NO. unfold zlength in *. repeat match goal with |- _ /\ _ => split end; lia.
    - unfold WINV, W1M. cbn [w_s]. rewrite Ew, Ewb, Ewbits, Ews. subst WN. split; [reflexivity|].
      assert (Hwb : 0 <= is_wbits st) by (destruct SR as (_ & _ & _ & _ & _ & _ & _ & _ & H & _); lia).
      assert (Hp : 0 < 2 ^ is_wbits st) by (apply Z.pow_pos_nonneg; lia).
      destruct (is_window_blk st) as [b|]; destruct WS as [L S].
      + split; [right; exact L|]. split; [| destruct S as [S|S]; [left; exact S | right; rewrite S, L; reflexivity]].
        split; [intros X; exfalso; lia | intros X; discriminate X].
      + rewrite L. split; [left; reflexivity|]. split; [split; [reflexivity | reflexivity] | left; exact S].
    - unfold CROSS. subst c TOT0. unfold icall_of_zcall, W1M. cbn [w_c w_r ic_total_out ir_out ir_left ir_put ic_avail_out ic_next_out].
      rewrite Z.sub_diag, !Z.add_0_r. reflexivity.
  Qed.

  Theorem ui_entry : UI st -> zcall_ok zc -> WCL st -> pinv NI NO WN TOT0 (W1M st c).
  Proof.
    intros (R & SI & BS & CK) ZC WC.
    apply (pinv_entry NI NO WN TOT0 (zcall_NI zc ZC) (zcall_NO zc ZC) st c (LRNGq_entry R ZC) SI BS CK); [| exact WC].
    subst c. reflexivity.
  Qed.
End Call.


Lemma UR_of_exit : forall NI NO WN TOT0 s c r,
  LRNGq NI NO WN TOT0 (mkW s c r) -> is_hold s = ir_hold r -> is_bits s = ir_bits r -> UR s.
Proof.
  ltac2:(KReplay.run1z (kr_t_InflateInvCall ()) [] "#$Hlp%1p%2p'2g0000S10Q!s%'g000NS11g002?S12g003hS13g005QS14f6f5f4f3g0076S15f2f1f0O3O5S16g008\S17!sn%96S18f3O1g00:_S19f1O1O3Q!sF'<HS1:f4!sF$>1S1;f2!sF%!t\,Q11Q12Q!tM$?ZS1<Q16Q1<g00@5S1=f3O1!s5%AZS1>f7f6f2O3!s9%C>S1?!s9$1!s9'DbS1@f5f3O2g00FFS1Af4f2f1O3O2!s$%pB1!v0$BQ1<Q1=f2!t0$Q1>!uo$!sp%Q1?!s4$0!s4&@f4f2O2Q1Af3!v+&!st&Q14!tP$5f4Q15f3!t:&5S1C!t7%Q1C!t7&4!t7+8f7f3!t7+8f7!uJ&Q1@f6f4!t7%!ss$!u,3g00Gk!wh'!w`&7f1n20010!s#$12!s-%0i201rpB0120i211c!s1$1i221s!s1$2i234TOT0!s4$3i242WN!s2$4i252NO!s2$5i262NI!s2$6!x#8Q1BpB1120!s+$1!s+$2!s+$3!s+$4!s+$5!s+$6f0f:f9!ui$!u;&O8!v=&6!v=+:f9f5!v=+:f9f4!v=+8f6!v=%7f5f4!wN/!sk$7!sk+;f:f6!sk+;f:!sy+@f9f7!sk%8f6f5!sk'g00ITS1Df8O1f0Q1=f9!st+>f=f9!st+>f=f8!st+<f:!st%;f9f8!st'!s_&?f>f:!s_+?f>!sm+@f=f;!s_%<f:f9!s_%Q1Df<!tN%>fAf@f<!sc+BfA!s4+@f@f>!sc%?f=f<!sc'!sO$CfBf=!sO+Af?!sO%@f>f=O3!t2%@!t2%?fEfDf?!sS+DfB!sS%CfAf@!sS%!s?$EfC!s?%DfBfAO3Q1DfD!sj%@fGfE!sC%GfEfDO3g00K:S1EQ1=fG!vb&<!}W%KUS1Fg00L1S1GQ1:fGO1!wA$LOS1H!s7&g00LkS1Ig00MIS1JQ!s%1g00MnS1KO1!s$/S1L!uz+FQ1GQ18!t'%Q1H!s2&g00NSS1MQ1I!sp$!sh$S1N!tV+!s$%S1Og00O0S1Pg00ORS1Qp-0g00PoS1R!uH+!#5;%R^S1S!s1%TAS1TfHO1O2S1UQ1MQ1Ng00UlS1V!s='W!v=$WVS1X!si+X0S1YfHO1Q1GO3S1Z!s@%Q!s;'W!xM-!s?%S!s+$T!u+%S1[!s_$!s\,G!sq+\O2i271xi281bn10112700021012800S1]O2f=Q1EQ1OQ1]g00YZS1^!sn$9fEO1!s0$<!vt-:!u@%!vt$!s2$Q!w?2f0O2S1_Q1Hf0!uz%!s[+!s$%i291zpB0129Q!t9&;!t92!sd'!xA39fF!uh%`!tN$!s5$!t2%f0!t,'!t$'!s[&g00Z8S1afE!u,%!s=,[aS1b!s=-!wT&]JS1cQ!sW%Q!sG'fK!|2&!sb&]gS1d!sy5_OS1e!sy2Q1cQ!sR%Q!sB'fJ!st&!tA&a8S1ffEO1!t5+!sy%!sU$g00b_S1g!s}'FQ!s2%fJ!v;,g00dGS1h!sA&!t7+Q!ts0!ve+;!s;'H!wA+!w05!sI,!xw&!x9%!sb&!s$9!t53F!t5-F!t51!x04!sV+!s$%f5!sm'a!}~'!t#+b!zB'!w%/a!zK%!sB&fN!ww-Q1d!sX-!s8%e!sj7!sM$!sB+fM!wm-Q1ffHO1!s~+!wh'!sW$g!ss'F!s2&fM!vn/h!s<&!tD-!t_/!vO-!|j,!s2$!w^7!sI,!s2$!v[,H!w^B!vZ'I!vZ7I!vZ%!sB$fO!vZ2I!vZ4!sj6!sM$!sB+!vF+!vZ'IO1!s~+!vZ'!sW$g!ss'F!s2&fN!vZ4!t$/!t_1!vZ-I!vZ-I!vZ9!sI,!s2$!vZ,I!vZ;!t33J!t3-J!t39!sI,!s2$!t3,J!t3,f0!wV,K!wV7L!wV%L!vj$R!wV2L!wV4L!wV7!sj$!sB&fQ!wV2LO1!s~+!wV'!sW$g!ss'F!s2&fQ!wV4!t$/!t_1!vI-L!vI-L!vI9!sI,!s2$!vI,L!wV@!vF-M!vF%M!uZ$S!vF2M!vF4M!vF7!sj$!sB&!v2+!vF'MO1!s~+!vF'!sW$g!ss'F!s2&fR!vF4!t$/!t_1!vF-M!vF-M!vF9!sI,!s2$!vF,M!vF9!t13N!t1-N!t19!sI,!s2$!t1,NO!zt0!wB-O!wB%O!vV$U!wB2P!wB4P!wB7P!v@%P!sj0!wB'PO1fV!wB2!sW$g!ss'F!s2&fU!wB4!t$/!t_1!v7-P!v7-P!v79!sI,!s2$!v7,P!wB>!u|'Q!u|4Q!u|7Q!tz%!sB$!uh+!u|'QO1fW!u|2!sW$g!ss'F!s2&fV!u|4!t$/!t_1!u|-Q!u|-Q!u|9!sI,!s2$!u|,Q!u|7!t/3R!t/-R!t/9!sI,!s2$!t/,RO!#645dfS!vx4T!vx7T!uv%!sB$fY!vx2TO1fZ!vx2!sW$g!ss'F!s2&fY!vx4!t$/!t8&!uo5T!uo-T!uo9!sI,!s2$!uo,T!vx<!uh'U!uh7U!tf%!sB$!uT+!uh'UO1f[!uh2!sW$g!ss'F!s2&fZ!uh4!t$/!t8&!uh5U!uh-U!uh9!sI,!s2$!uh,U!uh5!t,3V!t,-V!t,9!sI,!s2$!t,,VO!y`6efW!vd7X!ub%X!vd$]!vd2XO1f^!vd2!sW$g!sW%!vd&XO1f]!vd4!t$/!t8&!u]5X!u]-X!u]9!sI,!s2$!u],X!vd:!uT-Y!tR%Y!uT$^!uT2YO1f_!uT2!sW$g!sW%!uT&Y!u{$!uT3!t$/!t8&!uT5Y!uT-Y!uT9!sI,!s2$!uT,Y!uT3!t'3Z!t'-Z!t'9!sI,!s2$!t',ZO!#;28df[!uN%[!vP$`!vP2\O1fb!vP2\!vP%\!vP-\O1fa!vP4!sO$e!sO'd!s/'!uK1\!uK-\!uK9!sI,!s2$!uK,\!vP8!u2']O1fc!u22]!u2%]!u2-]!uY$!u23!sO$e!sO'd!s/'!u21]!u2-]!u29!sI,!s2$!u2,]!u21!t%3^!t%-^!t%9!sI,!s2$!t%,^!xZ7ff_O1fe!v-2`!v-%`!v--`!sM$!v-3!sO$e!sO'd!s/'!u'1`!u'-`!u'9!sI,!s2$!u',`!v-<efa!tt%a!tt-aO1ff!tt4!sO$e!sO'd!s/'!tt1a!tt-a!tt9!sI,!s2$!tt,a!tt/!t#3b!t#-b!t#9!sI,!s2$!t#,b!wz1!up'c!up%c!up-cO1fh!up4d!up%d!up'd!up7d!to-d!to9!sI,!s2$!to,d!up4!tI'e!tI%e!tI'e!tI7e!tI-e!tI9!sI,!s2$!tI,e!tI,!s}3f!s}-f!s}9!sI,!s2$!s},fO!#;{2!uE$g!uE%g!uE'g!uE7h!tF-h!tF9!sI,!s2$!tF,h!uE=i!s}-i!s}9!sI,!s2$!s},i!s}'!s{3j!s{-j!s{9!sI,!s2$!s{,jO!zU6!s|$k!s|-k!s|9l!s|-l!s|/l!ty,E!s{0m!s{-m!s{9!sI,!s2$!s{,m!s{'f1f0O4i2:2RhpB012:i2;2Rb!s2$;!sD$2!#s^/!s/&i2<1H!sK$<i2=3_H7!s3$=!sX=!sS'>3_H6!s3$>!sS+1!sS;?3_H5!s3$?!sSE@3_H4!s3$@!sSEA3_H3!s3$A!sSEB3_H!#gx$B!sSEC3_H1!s3$C!sSED3_H!s3%D!sSEE2_!w:%E!sR=!#o+%fBO6!#oV%fCO6!y+$!#:z$[fI!#:v%!#n9%fI!#m<%i!s6,!y>%V!#ov%!#r_$g00ddS1jQ!sO&PQ1QO1Q!#or$g00e=S1k!s:$!sW%XQ1\!tC'Y!tW$I!#um+PQ1Qp-0Q1R!#cD$!tm+!#o:&IO1O2S1l!tZ,!s8&mO3!u1+Q1Y!#`O$!#o^/!s8$m!#p<3U!sM&ZO2!#oi4f1!sM'l!#kD'!v>'L!v>&n!s6,!tb'J!v>-Q1jQ!sJ&!v9,JO1Q!v43!tv'J!u04JO1fL!#y2/!tR'M!tR&o!s6,!tR'K!tR3o!tR2K!tR>K!tR4KO1fM!v['!wm-L!wm8!#]%%!tZ'!s5$S1p!wj2M!t44!s8$p!#u$;!#aH%!sY0L!sk&!x,80!vI,O!s^-fO!t4&!v:'!s;$P!sH,!vD,N!vD>N!u64NO1fP!u5-!t%'Q!t%7O!t%>O!t%4OO1fQ!sN%!wE-P!wE8Q!wE1!s5$S1q!wE2Q!t24!s8$q!wE<P!wE6P!wEB!ux'S!ux7Q!ux>R!tl4RO1fT!sN%^Q10fU!s>$!v'-T!v'-f!#:u'V!#V8$S1r!uv2U!t04!s8$r!uv2f0!sL2T!ui>pB!#yV$RfSO1!ua,PQ1Q!v&,W!se$S1s!v,-f0!v$1!uM&f!uH-Y!uH,W!uH%t!uH2W!th&S1u!s;2t!uK3X!sO&v!sO,V!sd+w!uQ7i2F1NpB112Ff0!uF'v!u9-g00e_S1xQ1Qf0O2!uF1!u8'!t-$yg00fA!s;&Z!s;&z!sq-Q!sl%3O2S1{!so,!$5L&!sN32!t</S1|!t$&!$%0$S1}!s^%!#@c$Q1|g00f\S1~!sl,{!wq1p-0f0g00g8g00gTS20i2G1o!v2%G!v2%!s#$i2H1e!xb$Hg00h!{4+f0O6Q20g00hMS21Q20f0O2pB212<i2I1Y!s1$Ii2J1X!se$Jg00hlQ1yO1S22eQ2!{s%z!vB,!xi'!#Z_$!#Va+f[!sB,Y!y,$23O3S24!y00Y!{R4YO1Q23!y,%f:Q1}Q2!z&-\!s{,Z!s{%5O3S26!s{0Z!s{4ZO1Q25O3O2S27O2f2f0O1O2i2K1P!u^$Kf0O1Q24Q1EQ26Q27f0Q1~!t@&0!t+0[!t+4[O!$;e%!|t%f7Q25f0O6O4!t&,!#E:,!wk%11000!w@%!sL$F!s+$8!tV$!}H+V!#4L4k!s-0O3S28O2g00iEQ1sQ28!zJ&28Q1v!yv&0g00i`!si3O2O4Q1s!u]&X!u]'!}X1!uN-4f3!$/O$!w3%wQ1wO!#I\$yQ1uf1!sd'!sg-X!}p'29f0Q29f0i2L1S!su$Lf0O1S2:Q2:!v:50000O4!v<$L!vB/!{P'1021112801f2O1!sH$G!#8^+SO1O2f9O!#I-$L!sa%!#Ia11!#F-2!wq&!sLBi2M1!sw%M!sQ=O4O4i2N2CR!sP$Ni2O2W!$?5$O!#K8DP2R!sR%P!sREQ2C!sR%Q!sRER2S!t^%R!sR=i2S2LR!vn$S!~t'T2E!#Mv$Ti2U2E!#N6$U!s+$!x8%!t0%!#Jb$!yA%!#Kp$!{d%!#L~$6o").
Qed.

Lemma zret_ok_of_CINV : forall NI NO c rc, CINV NI NO c -> zret_ok (zret_of_icall c rc).
Proof.
  intros NI NO c rc CI. unfold zret_ok, zret_of_icall, zstrm_of_icall. cbn.
  destruct CI as (_ & _ & Cni & _ & _ & _ & _ & _ & _ & _ & Cti & Cto & Cad & Cdt). repeat split; lia.
Qed.

Theorem ret_ui : forall NI NO WN TOT0 w rc,
  XPOST NI NO WN TOT0 w -> is_hold (w_s w) = ir_hold (w_r w) -> is_bits (w_s w) = ir_bits (w_r w) ->
  UI (w_s w) /\ zret_ok (zret_of_icall (w_c w) rc).
Proof.
  intros NI NO WN TOT0 [s c r] rc (LR & SI & BI & CK) Eh Eb. cbn [w_s w_c w_r] in *. split.
  - split; [exact (UR_of_exit NI NO WN TOT0 s c r LR Eh Eb)|]. split; [exact SI|]. split; [| exact CK].
    exact (binv_saved_of_binv s c r BI Eh Eb).
  - apply (zret_ok_of_CINV NI NO). exact (LRNGq_C NI NO WN TOT0 s c r LR).
Qed.


Section Inflate.
  Hypothesis LEAVE : leave_ui_stmt.

End Inflate.
