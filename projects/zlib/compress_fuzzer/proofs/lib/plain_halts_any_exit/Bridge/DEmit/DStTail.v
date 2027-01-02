(** * Bridge.DEmit.DStTail — pair D13 ([deflate_stored]), part 4: the tail ([deflate.c:1757-1798]).

    When the loop stops without having written the last block, both models
    slide the window if the input would not fit ([st_slide3] / the triple [p]
    of [dst_tail]), refill it from the input ([st_fillw] / [read_buf] into the
    window, group M's [dm_read_buf_window]), update [high_water], and emit one
    more stored block from the window if enough is there ([st_final] / the
    last [if] of [dst_tail]).

    RT's [dst_tail] is a single let-tower; [rt_tail_eq] splits it at the same
    seams as S5's own [post_hw_eq] / [post_slide_eq] ([rt_t_slide],
    [rt_t_fill], [RD.dst_highwater], [rt_tail_final]), by conversion only.

    Ownership: a worker (group D).  Reviewer: a worker. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require DeflateState Trees DeflateLz DeflateBlk
  RefDeflStored5 RefDeflStored6.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields BrBits BrFlush.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.DEmit Require Import DEmitDefs BrDFlush DTrStored DZHeader
  DStKit DStTrip DStWin.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.DMatch Require Import DMatchDefs MLz.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.DMatch Require MReadBuf DMatchIface.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_DStTail () := KReplay.lz_vm "#%yzI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel5Chunk8DeflGeom00!t-d6Bridge8IRelDefl2RD3DSt00K47Corelib4Init5Logic2eq01I!s@19Datatypes4prod!tby:BlockState00!tO=bool00C!sF;3orbC56Stdlib6ZArith6BinInt1Z3lebC!u1v4zmin!tD=su!tDwCCdg_pending_buf_size!tS<6shiftr!ts=addC!{0q8ZBitsOut8bw_valid!u|vT5ts_bw!xDxd_ts!yb>t!ybx<ls_highwater!uMzl!uM>eqb!|k=snd!}P,7Numbers7BinNums1Z!#3Y3!#3?21!uGw7setD_ts!#4CuT3TSt!#3t=4andb!#7GwL!tF$!t$v=ls_windowsize!t0w;ls_strstart!#5Nv4zlen!u/w5zs_i!t$x6d_strm!v+w9dg_w_!x:{=ls_block!x<{D9ls_inse!t+y=setL!zL~RD?!t0$!vB~2RD;!t2$!}l%!t-w8win_moveK!#8'>1!xm{!uO}!vW%!yu%K!#E%@1!sFB2!tnvT:ts_matches!wA@2!sD=8positive!sKI3!u=w;set!u>'!x5w!#=x$ls!#@#<fst!|#|blit!#KV<list!#M#x5ZStrm!#>Dx8read_buf!#;4ywrap!#35w!xx$!#<:yD>setL!#HL+!|^G!#5kw:MAX_STORED!#EQ<negbC9!tKb1Z6ZIface8Z_FINISH!uFd!#Ok04Bas!t'~ase:Z_NO_FLUSHK!wRw!#W=,1!t/~!t/$!#7DvD=flush!#V%&!#8Nv?tr_stored!#A?$!#71{take!#711!#]L+!#6#xdst_tail!t'k5DEmit7DStTail=r!t+%_final!xlxdst!#VOt!u<19rt_t_fil!vDz:!t-$slideI!#5Hd<Deflate!}%$=d!s3%_s!#bWA6option!#Uc3!z>%8eq_ind_rC;!uwo9DTrS!|g$2DT9put_short!t3~9bi_windup!t3~9send_bi!#_E=!#c6$!{xvDS<!#<H$_BLOCK!#<0l6wrap16!uH<4lno!#E{uDS;set!#8+r!w{38tsb_copy!u7w:ds!#:<|DS;ds_bi!#hP$!#HvtDS!#3I2!u:w?!xR-_buf!#D#marr_bli!zYx>!xH,!#K3xDS9d!#V?'!#8iq!yN/!t&s<set!t'|:!t'&!y>i!t%09!v2%!t$v8put_byte!t#d!y;'S5FieldsI!x6-__!w?0!#6+o6DStKit=biv_!#=A+!vEr!~gt!vL3L!vL4!#3}p!|q1!#:Y-!u@sH!u@;!#@h}!#Lxz!t93:tsb_unfoldI!uDj6DMatch6MBasic2RC!$,Zu!|703sti!t%m!u5&3MLz9cfg_facts!#IF3!#H|$3and00!z/l!#:+&5bs_of!#Khe9!|2&Lz;!y\$!#?@'!zwp!#Mt&2T68st!#Q8%!v2s7dst_re!#P#y7post_ok!#@J~ing_out!#Epzsym_next!#JV;2le!#Ltwcs_avail!uS{7ds!#f#$!uO=!uk=3p!#rov!ul%tota!ul%!#Gkk7arr_!$#|zd_cf!#M/k!#5}%:!s,%Defs5rb!|PxRD7zs_done!#BEw8rel_view!#Js{!$&3yDSC!#M+0!t6|>!#M1'!t1|;d!$1b~!u9%!#;I'r!#4V{!#t]xDS;!#6c'!$2vx;z!t-&!#7jw!t-%tota!t-y!|v%!$1szDS=d!$AA$_!$ABy!#]P$!$%-q!#FF0!#44&!#IZz!$8Lt!u6-6cf_pbs!u3|!$L/7!#GIy56t_have!#YGvw!u0~2T54t_m!#~hf>RefDefl!#Q8$!s}l!#j]-32!#`Sv!#:?'!t&r!#:;2!v&l!$$a,!v-t!#:0-!t&r!#Ih'!#R`n!$$L1!u%r?set!x2r5Trees!#[O2K!#yNB1!tIf:!uQ&Blk3MINK!#W0{3!t%}1!#|N76!#|N$!#P>;8ltb_spec!#}V;8BoolSpec00!sl<>pow_pos_nonneg!#\&74True!sj>:pow!sf&K!$>3@1I4!sj&9micromega:ZM!s1';!t#%!v{$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKi!$[c-!vP3uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE4!sIE2K!v=A1!#3kC2!v?F:!sJF6!wOB2!v5I3!t9F5!sJF7!sJF!t:G!yVG2!{%<8B!sJ&!sH6!~6-CZ!sT$Checker_sound!sXA=!sX0!sR6!}f&4find!#3{A!w`7!#3{:!x4E5Psatz!x}8!sO8!{$=3nat!sEC1!t5K!|Z?3P!$T[0!$S453!vBN!~_J1!#^Bw<!$5^'3_0!t0x:!$7u'3!t-q!#ty+;tsb!#Ce&K!#qd;!#72E!tp|=!#CO%src_!#WPl!t43Dpair_!#y6~!#y6,Cbw4!t:~!t:03bw4!t&{8bw4_proj!$7?v5cs!$Y7$!#O?k3arr!v%{4set4!#`3z!$1j$!$MQ8or!vAo7arr_ge!#aGw!$5/n!t,'!$,D&O!#Uc0!$/at!t?3K!t?>!t;tJ!t;7!vhzL!t::!$6qu!$#-'tsb_biv!z3w!#Va3!#gOum_lz_step!v=y8nonlz_b!#i[vBlz_!v@z!u;1;lz_rel_same!#Vb75proj1!{5l!xq'6!tF%!s~ubw!s~x7sym!t#x8tree!t$ystr!u&%!xF<2!tCugeom!$4It6DStWin8rt_ls_ts!$]Gr!#@cm!#k/4!$4:&!t&r!$U7-!t%r!$7L2!t,~!#?\z!#uY-_!#iFr!t??out!t?~!t?&K!t?-!t;~!t;%L!{'-!t<~!t<-!$Pg1!t<~H!#qT%!t8u!{Z2!$>X0!t'v!$<o'!#UjD7!#[/=N0!#8ck7BrFlush5fp_okK!#M=:!#?Ct4room!s|t:!#vr$!t&$!#:{o8BrD!vG$Adst_!$yN~fl2DL!$zXx!uA2Fr!u@2_fram!%ADw8d_statu!%5;w;d_last!uA$!t-w:!$8Z&!$:ix8zs_adl!%Qjx;zs_d!#hZ%!%OMv4Tre!$lhwRT8ts_tre!%;_w!%>~%xcod!{Ve!%0i54z!#^nm!u-3blcoun!$A,vT7ts_he!%9xw!u1$heap!$P<x!t,+max!zL{dept!#3hvT9ts_sym!%?<x!v8$symnext!u3{opt!xE~sta!t,o!#;M1D!#;M3out!#T>73!%$Vm!tS&DZHeader>!tP%!#Q>'!uaz!u^1pb_!vu}E!t:1draine!#d4y;sti_!$d@q!t0-rip9fin_nf_s5!t-~eq!t-~!u6%!#c&w!u6-!$D;n9!$G?$_!$~fg!$I:1!$LC%".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module T5 := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.RefDeflStored5.
Module T6 := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.RefDeflStored6.

(* ------------------------------------------------------------------------- *)
(* 1.  RT's tail at its seams                                                *)
(* ------------------------------------------------------------------------- *)

Definition rt_t_slide (g : RC.DeflGeom) (s3 : RD.DSt) : RD.DSt * Z :=
  let ws := RC.dg_w_size g in
  let l3 := RD.d_ls s3 in
  let havea := RD.ls_windowsize l3 - RD.ls_strstart l3 in
  let p := if (Z.ltb havea (RC.zlen (RD.zs_in (RD.d_strm s3)))) && (Z.leb ws (RD.ls_blockstart l3))
           then let ss := RD.ls_strstart l3 - ws in
                let l4 := RD.setL_strstart ss
                            (RD.setL_blockstart (RD.ls_blockstart l3 - ws)
                              (RD.setL_window (RD.win_move 0 ws ss (RD.ls_window l3)) l3)) in
                let l5 := if Z.ltb ss (RD.ls_insert l4) then RD.setL_insert ss l4 else l4 in
                (l5, havea + ws, true)
           else (l3, havea, false) in
  let l6 := fst (fst p) in
  let haveb := snd (fst p) in
  let bumped := snd p in
  let ts6 := if bumped && Z.ltb (RT.ts_matches (RD.d_ts s3)) 2
             then RT.set_matches (RT.ts_matches (RD.d_ts s3) + 1) (RD.d_ts s3) else RD.d_ts s3 in
  (RD.setD_ts ts6 (RD.setD_ls l6 s3), haveb).

Definition rt_t_fill (g : RC.DeflGeom) (s4 : RD.DSt) (haveb : Z) : RD.DSt :=
  let ws := RC.dg_w_size g in
  let l6 := RD.d_ls s4 in
  let have := RD.zmin haveb (RC.zlen (RD.zs_in (RD.d_strm s4))) in
  if Z.eqb have 0 then s4
  else
    let r2 := RD.read_buf (RD.d_wrap s4) have (RD.d_strm s4) in
    let dat := fst r2 in
    let l7 := RD.setL_window (RD.win_blit dat (RD.ls_strstart l6) (RD.ls_window l6)) l6 in
    let l8 := RD.setL_insert (RD.ls_insert l7 + RD.zmin have (ws - RD.ls_insert l7))
                (RD.setL_strstart (RD.ls_strstart l7 + have) l7) in
    RD.setD_ls l8 (RD.setD_strm (snd r2) s4).

Definition rt_tail_final (g : RC.DeflGeom) (s6 : RD.DSt) : RD.BlockState * RD.DSt :=
  let have2a := Z.shiftr (ZBitsOut.bw_valid (RT.ts_bw (RD.d_ts s6)) + 42) 3 in
  let have2 := RD.zmin (RC.dg_pending_buf_size g - have2a) RD.MAX_STORED in
  let mb2 := RD.zmin have2 (RC.dg_w_size g) in
  let left := RD.ls_strstart (RD.d_ls s6) - RD.ls_blockstart (RD.d_ls s6) in
  if (Z.leb mb2 left)
     || ((negb (Z.eqb left 0) || Z.eqb Z_FINISH Base.Z_FINISH) && negb (Z.eqb Z_FINISH Base.Z_NO_FLUSH)
         && (Z.eqb (RC.zlen (RD.zs_in (RD.d_strm s6))) 0) && (Z.leb left have2))
  then
    let len := RD.zmin left have2 in
    let last := if (Z.eqb Z_FINISH Base.Z_FINISH) && (Z.eqb (RC.zlen (RD.zs_in (RD.d_strm s6))) 0)
                   && (Z.eqb len left) then 1 else 0 in
    let dat := RD.win_take (RD.ls_window (RD.d_ls s6)) (RD.ls_blockstart (RD.d_ls s6)) len in
    let s7 := RD.setD_ts (RT.tr_stored_block dat len last (RD.d_ts s6))
                (RD.setD_ls (RD.setL_blockstart (RD.ls_blockstart (RD.d_ls s6) + len) (RD.d_ls s6)) s6) in
    let s8 := RD.flush_pending s7 in
    (if Z.eqb last 0 then RD.NeedMore else RD.FinishStarted, s8)
  else (RD.NeedMore, s6).

Lemma rt_tail_eq : forall g s3,
  RD.dst_tail Z_FINISH g s3
  = rt_tail_final g (RD.dst_highwater (rt_t_fill g (fst (rt_t_slide g s3)) (snd (rt_t_slide g s3)))).
Proof.
  ltac2:(KReplay.run1z (kr_t_DStTail ()) [] "##:pp%1p'2g0000g001PS10g002jg003DS11g003dS12Q10O2S13g005ES14Q!s1%eS15g006BS16g006_S17Q17g0088S18g008Uf1O1g00:=g00:]S19g00;:g00<[g00>5S1:Q14Q!tG$?NS1;g00?kg00ALS1<!sA+BeS1=!t&%CBS1>!s<%C_S1?g00D=S1@Q10Q!s4%]S1AQ14g00F9g00GSS1BQ1>Q!uG$H1S1CQ1?O2S1D!t-$4Q11Q!s2$O2Q1BQ1;Q!u3$IKQ1<f0O!u8%JmS1E!s7+S1FO2S1Gg00LMS1Hg00MfS1Ig00O@S1J!sL%O1O2Q!v:$P[S1K!v&&R9S1L!sp-MO2O2Q1@!tR%!s/$CQ1?!s2$C!t\%Q1FQ!sf%O2S1Ng00S[S1Og00U9S1PQ!s9$V[S1Q!sS$M!sS+g00X?S1Rg00Y_g00[<S1S!sD&!s\%[ZS1T!t\+O4!s1'2O2O2S1U!sl&]8S1VQ1NQ1UO2Q1Un010!s#$20000Q19Q1G!tD+O4g00^XO4!uL7!t,$Q1G!sK$_8O4!sq-100S1WO3Q!xv$_XQ1:!vD'Xg00a7S1Yg00aUS1Zg00b:S1[!w,%!ts$b_!tW$XQ1YQ!s?$2!sg'!s/'!u,1g00d?S1\g00e[S1]!tq']!u''WO3S1^O3f0!wj%>!sH'^O3O4S1_O3Q1HQ1IQ1J!s]$0!sD$_O3S1`O1S1a!tl%S1bQ1SO2Q1`Q1\Q1V!tv$OQ!w_$f8Q1]g00gUS1cQ1?!y;$h5S1dg00iQg00jnQ1`O1Q1bQ1aO3S1eO3Q!zL$!s>$S1fO1Q1TQ1fO1O3Q1fO2S1gO1S1hQ17!s]$8!xc+h!xI%Q1P!tS$EQ1g!t%$O2Q1g!vg&lI!ub$!t\%Q1dQ!t@%`O2O2!wu01S1iO1S1jO1!sq$jO1S1kO2Q!vs$mgQ1kQ1jO2Q1i!s'$!sc3lO1S1mO!tg$YQ!xC$oJS1nQ1ZQ!s+&!xO%1!|^,Y!s@$!xf/ooO2S1o!z>+!ue$!v=%!t/$pO1Q1LQ1pO1S1qO2S1r!~I&!s%%5g011NS1sQ1=Q1r!wq$O1Q1=g011lS1tg013?O2S1uO2Q!sM&tg014\O2!t?%=!xv-l!tz%!sm$S1vO2Q16!s}$o!wA'@Q12!yC$4!s/$=!s/$?!t]'uQ!s[%=!x'$!s^%S1wQ1r!sd%!{C%Q1S!{41S1x!tA$g016;S1yg017\!{W319=Q1Ag01:_g01<C!yM$!v>$qQ1wO3Q1wQ1xQ1mO4!zh$Q!y;$!sB$2Q1pO2Q1l!u<$1!~<&!u>%yQ1l!~$21!tX$=`Q13g01>:Q1tf1f0O3g01?Wf1g01A;g01B]f1!|J+g01D=!sM$2S1zO3!zE$!|c%zO3O3!xa$3ei202s3pB0120i211g!s1$1o").
Qed.

Lemma cfg_slide : forall g t, RD.d_cfg (fst (rt_t_slide g t)) = RD.d_cfg t.
Proof. intros g t. reflexivity. Qed.

Lemma cfg_fill : forall g t h, RD.d_cfg (rt_t_fill g t h) = RD.d_cfg t.
Proof. intros g t h. unfold rt_t_fill. cbv zeta. destruct (_ =? 0); reflexivity. Qed.

Lemma cfg_hw : forall t, RD.d_cfg (RD.dst_highwater t) = RD.d_cfg t.
Proof. intros t. unfold RD.dst_highwater. destruct (_ <? _); reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  Small kit                                                             *)
(* ------------------------------------------------------------------------- *)

(** What the trailer pair (D9) needs after the block function. *)
Definition post_ok (s : DS.deflate_state) : Prop :=
  DS.ds_sym_next s = 0 /\ fp_ok s /\ (DS.cs_avail_out (DS.ds_strm s) <> 0 -> room s 10).

Lemma sti_post_ok : forall s t pre_out pre_in, sti s t pre_out pre_in -> post_ok s.
Proof.
  intros s t pre_out pre_in Si.
  pose proof Si as [Hrel Hp Hpo Hbv Hsn Hao Hto Hroom Hc _ _ _ _ _ _ _ _].
  destruct (rel_view _ _ _ _ Hrel Hc) as (_ & _ & Epbl & _).
  split; [exact Hsn|]. split; [unfold fp_ok; lia|]. intros _. split; [exact Hpo | lia].
Qed.

Lemma arr_rel_move : forall (a : arr) w n src cnt,
  arr_rel a w 0 n -> arr_len a = n -> 0 <= src -> 0 <= cnt -> src + cnt <= n ->
  arr_rel (arr_blit a 0 a src cnt) (RD.win_move 0 src cnt w) 0 n.
Proof.
  intros a w n src cnt H La Hs Hc Hn i Hi.
  rewrite arr_get_blit. unfold RD.win_move, arr_inb. cbv beta. rewrite La.
  replace (Z.max 0 cnt) with cnt by lia.
  destruct (Z.leb_spec 0 i); destruct (Z.ltb_spec i (0 + cnt)); destruct (Z.ltb_spec i n); cbn [andb]; try lia.
  - rewrite H by lia. f_equal. lia.
  - apply H. lia.
Qed.

Lemma rt_ts_ls_eta : forall t, RD.setD_ts (RD.d_ts t) (RD.setD_ls (RD.d_ls t) t) = t.
Proof. intros t. destruct t. reflexivity. Qed.

Lemma rt_ss_bs_win : forall a b w l,
  RD.setL_strstart a (RD.setL_blockstart b (RD.setL_window w l))
  = RD.setL_window w (RD.setL_strstart a (RD.setL_blockstart b l)).
Proof. intros a b w l. destruct l. reflexivity. Qed.

Lemma rt_ls_strm_ls : forall a z b t,
  RD.setD_ls a (RD.setD_strm z (RD.setD_ls b t)) = RD.setD_ls a (RD.setD_strm z t).
Proof. intros a z b t. destruct t. reflexivity. Qed.

Lemma lz_rel_same : forall s t l, RD.d_ls t = l -> lz_rel s t -> lz_rel s (RD.setD_ls l t).
Proof. intros s t l E H. subst l. rewrite rt_setD_ls_eta. exact H. Qed.

Lemma nonlz_ins_ss : forall X a b, nonlz_view (DS.set_insert (DS.set_strstart X a) b) = nonlz_view X.
Proof. intros. destruct X; reflexivity. Qed.

Lemma nonlz_bs : forall X b, nonlz_view (DS.set_block_start X b) = nonlz_view X.
Proof. intros. destruct X; reflexivity. Qed.

Lemma rt_read_buf_bytes : forall w n st x, In x (fst (RD.read_buf w n st)) -> 0 <= x < 256.
Proof.
  intros w n st x Hx. unfold RD.read_buf in Hx. cbv zeta in Hx.
  match type of Hx with context [if ?c then _ else _] => destruct c end.
  - cbn [fst In] in Hx. contradiction.
  - cbn [fst] in Hx. apply in_map_iff in Hx as (y & <- & _). unfold Base.u8. apply Z.mod_pos_bound. lia.
Qed.

Lemma tsb_biv : forall s buf len last, DS.ds_bi_valid (DT.tr_stored_block s buf len last) = 0.
Proof.
  ltac2:(KReplay.run1z (kr_t_DStTail ()) [] "##;ep%1p'2g01E^S10g01G>S11g00C_S12O1Q12Q12g01G`S13Q!sI$H>S14Q14g01IcS15g01KHS16f3g00:]S17g01Lmg01MMg00a7S18g00b:S19O1O2S1:f0O2Q!s<$oJQ!s<$1S1;O3O1g01NnS1<f1O1O2Q1<g01P?S1=!s7$!sd$>!tU%P]S1?g01R=S1@f0f3f2O3S1AQ!tN$S^S1BQ1AO1f2O2O2i202s4pB2120S1C!si%=`S1D!uV%U=S1Ef0O1g00[<S1FO3i211dpB0121g011Ng00Bef1Q1FO2!sN$5ES1GQ1GQ!sk$Q1EQ1?Q1Gg01V]S1Hf0Q1!v_%Hf4g01XAQ!vV$Q15Q16f6Q17Q1:f3O2Q1;O3S1IO1S1JQ1<f4!u`%KQ1<Q1=!s5$1S1LO2S1Mg01Ye!u'%[8Q1MO1Q1B!s-$g01\[!s0$f0f4O6S1NO2S1O!tE05!tE&2!tE&O1Q1<f3!w4&Q1=!s2$!tM$Pi223bufi233offn10112200021112300Q1Pn010!s#$20100S1Q!t,$BQ1QO1f3O2O!y[$FO3!v+,!vK/!v>'0Q1OQ1P!t15S1R!sx'R!sx33!sc$3!v&%^9S1SQ1OO!t3,f0!sN$i241z!x6$4S1T!sW%Q1S!vY&!s7+EQ1KO1S1U!s:1JO1S1V!s:-FQ1Tg002j!s4%O2S1WQ1Sg01_US1Xg01a2S1Y!y-$0g00?NS1Z!{S%aUS1[Q!s%&!{\$!xG%\!t]$!xm$]O2!wr$Ig01bMS1^!s>&_O2!sx%Q1Z!tR$]O2g01cgS1`Q1IQ!sG%I!wU-000!s40!zw%S1a!s-&b!yG$e@S1cQ!s;&O6!wd-b!w,&e!s:'V!s5'Ug01fkS1dQ!zl-O6!s\$!vr$dQ1KQ1L!s;%Sg01hNQ1MQ1N!|G%1in!s5+!sG&k\S1e!xr$!xZ%OO1f4O2S1f!sY&m8S1g!sG$fO2O6!x=%f0O1!x>-!{L-4!{L&1!|k+hO1S1iQ1<f2!{D%j!{U&2!wJ%kO2S1l!y$3jO1S1m!s:1iO1S1n!y$2Q!xs$Q1XQ!xi'!wo$!xH%!tJ$o!xH&hQ1^!s9&p!xC3!sJ$`!sJ$!sB$h!x>Fq!s-&rO1Q1cQ!s6&!x90r!x93n!s5'm!ws$!v5,!x4&l!x4&jQ1k!wk&Q1eQ1l!wf'l!#6V$S1s!}E%g!sB$sO2O6S1ti251o!~&%501!~&%401Q1ti261bn0112601020101pB2126!~u1@Q1>f2f1O3S1u!tB'uO1f1!~^-e!sZ-C!s:'g01nbf3f2f1f0O4g020M!s5,O6i274last!yW$7i283len!s3$8!s+$2i291s!s1$9o").
Qed.

Ltac s5_lzs := autorewrite with s5f_block_start s5f_insert s5f_strstart s5f_window s5f_matches s5f_strm.

(* ------------------------------------------------------------------------- *)
(* 3.  The slide                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma pair_t_slide : forall s t pre_out pre_in g, sti s t pre_out pre_in -> cfg_facts g ->
  let h := wrap32 (DS.ds_window_size s - DS.ds_strstart s) in
  sti (fst (T6.st_slide3 s h)) (fst (rt_t_slide g t)) pre_out pre_in
  /\ snd (T6.st_slide3 s h) = snd (rt_t_slide g t)
  /\ RD.ls_strstart (RD.d_ls (fst (rt_t_slide g t))) + snd (rt_t_slide g t) = 65536.
Proof.
  intros s t pre_out pre_in g Si Hg. cbv zeta.
  pose proof Si as [Hrel Hp Hpo Hbv Hsn Hao Hto Hroom Hc Hrb Hwsz Hbs Hss Hdone Hinl Hwin Hins].
  destruct (rel_view _ _ _ _ Hrel Hc)
    as (Ews & _ & _ & Ewsz & Ewl & Ess & Ebs & _ & Eai & _ & _ & Eins & _ & Emt & _).
  pose proof (cf_w_size _ Hg) as Cws.
  pose proof Hrel as (_ & Hlz & _). pose proof (lzr_win _ _ Hlz) as Rw. pose proof (lzr_wlen _ _ Hlz) as Lw.
  pose proof (proj1 (m_dst_split _ _ _ _) Hrel) as [_ Hnl].
  unfold T6.st_slide3, rt_t_slide. cbv zeta. rewrite Ewsz, Ess, Ews, Ebs, Eai, Cws, Hwsz.
  rewrite (wrap32_id (65536 - RD.ls_strstart (RD.d_ls t))) by lia.
  destruct ((65536 - RD.ls_strstart (RD.d_ls t) <? RC.zlen (RD.zs_in (RD.d_strm t)))
            && (32768 <=? RD.ls_blockstart (RD.d_ls t))) eqn:C.
  2: { cbn [fst snd andb]. rewrite rt_ts_ls_eta. split; [exact Si|]. split; [reflexivity|]. lia. }
  apply andb_true_iff in C as [C1 C2]. apply Z.ltb_lt in C1. apply Z.leb_le in C2.
  cbn [fst snd andb].
  match goal with |- context [DS.set_window ?A ?W] => remember (DS.set_window A W) as X3 eqn:EX3 end.
  assert (FX : DS.ds_matches X3 = RT.ts_matches (RD.d_ts t)
               /\ DS.ds_strstart X3 = RD.ls_strstart (RD.d_ls t) - 32768
               /\ DS.ds_insert X3 = RD.ls_insert (RD.d_ls t) /\ DS.ds_w_size X3 = 32768).
  { subst X3. s5_lzs. rewrite ?Ess, ?Ews. split; [exact Emt|]. split; [reflexivity|]. split; [exact Eins | reflexivity]. }
  destruct FX as (FXm & FXs & FXi & FXw).
  assert (Fr : DS.ds_pending X3 = 0 /\ DS.ds_pending_out X3 = 0 /\ DS.ds_bi_valid X3 = 0
               /\ DS.ds_sym_next X3 = 0 /\ DS.ds_strm X3 = DS.ds_strm s
               /\ arr_len (DS.ds_pending_buf X3) = arr_len (DS.ds_pending_buf s)).
  { subst X3. s5_lzs. repeat split; assumption. }
  destruct Fr as (P1 & P2 & P3 & P4 & P5 & P6).
  assert (Hlz3 : lz_rel X3 (RD.setD_ls (RD.setL_strstart (RD.ls_strstart (RD.d_ls t) - 32768)
                    (RD.setL_blockstart (RD.ls_blockstart (RD.d_ls t) - 32768)
                       (RD.setL_window (RD.win_move 0 32768 (RD.ls_strstart (RD.d_ls t) - 32768)
                          (RD.ls_window (RD.d_ls t))) (RD.d_ls t)))) t)).
  { subst X3. rewrite rt_ss_bs_win.
    apply lz_set_window.
    - apply lz_set_strstart; [|s5_lzs; rewrite ?Ess, ?Ews; reflexivity].
      apply lz_set_block_start; [rewrite rt_setD_ls_eta; exact Hlz | reflexivity].
    - rewrite arr_len_blit. s5_lzs. reflexivity.
    - s5_lzs. rewrite ?Ess, ?Ews. rt_lz. rewrite Hwsz in Rw |- *.
      apply arr_rel_move; [exact Rw | rewrite Lw; exact Hwsz | lia | lia | lia]. }
  assert (Eli : RD.ls_insert (RD.setL_strstart (RD.ls_strstart (RD.d_ls t) - 32768)
                  (RD.setL_blockstart (RD.ls_blockstart (RD.d_ls t) - 32768)
                     (RD.setL_window (RD.win_move 0 32768 (RD.ls_strstart (RD.d_ls t) - 32768)
                        (RD.ls_window (RD.d_ls t))) (RD.d_ls t))))
                = RD.ls_insert (RD.d_ls t)) by reflexivity.
  rewrite Eli. rewrite FXm.
  destruct (Z.ltb_spec (RT.ts_matches (RD.d_ts t)) 2) as [M|M]; cbv beta iota; s5_lzs; rewrite ?FXs, ?FXi;
    destruct (Z.ltb_spec (RD.ls_strstart (RD.d_ls t) - 32768) (RD.ls_insert (RD.d_ls t))) as [I|I];
    cbv beta iota; s5_lzs; rewrite ?FXw;
    (split; [|split; [rewrite wrap32_id by lia; reflexivity | rt_lz; lia]]);
    (apply mkSti;
     [ first [apply (dst_step_0 s) | apply (dst_step_m s)];
       [ exact Hrel
       | rewrite EX3; destruct s; reflexivity
       | first [ apply lz_set_insert; [apply lz_rel_matches; exact Hlz3 | reflexivity]
               | apply lz_rel_matches; exact Hlz3
               | apply lz_set_insert; [exact Hlz3 | reflexivity]
               | exact Hlz3 ] ]
     | s5_lzs; rewrite ?P5, ?P6; rt_lz;
       try first [assumption | lia | eapply rb_ok_frame; [| | | eassumption]; reflexivity
                 | intros i Hi; apply win_move_bytes; [exact Hwin | lia | lia | exact Hi]] ..]).
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The refill                                                            *)
(* ------------------------------------------------------------------------- *)

Lemma pair_fill : forall s t pre_out pre_in n, sti s t pre_out pre_in ->
  0 < n <= DS.cs_avail_in (DS.ds_strm s) -> RD.ls_strstart (RD.d_ls t) + n <= 65536 ->
  let r := RD.read_buf (RD.d_wrap t) n (RD.d_strm t) in
  let l7 := RD.setL_window (RD.win_blit (fst r) (RD.ls_strstart (RD.d_ls t)) (RD.ls_window (RD.d_ls t)))
              (RD.d_ls t) in
  let l8 := RD.setL_insert (RD.ls_insert l7 + RD.zmin n (32768 - RD.ls_insert l7))
              (RD.setL_strstart (RD.ls_strstart l7 + n) l7) in
  sti (T6.st_fillw s n) (RD.setD_ls l8 (RD.setD_strm (snd r) (RD.setD_ls l7 t))) pre_out pre_in.
Proof.
  intros s t pre_out pre_in n Si Hn Hsn. cbv zeta.
  pose proof Si as [Hrel Hp Hpo Hbv Hsn0 Hao Hto Hroom Hc Hrb Hwsz Hbs Hss Hdone Hinl Hwin Hins].
  destruct (rel_view _ _ _ _ Hrel Hc)
    as (Ews & _ & Epbl & _ & _ & Ess & _ & _ & Eai & _ & _ & Eins & _ & _ & _).
  pose proof (zlen_done_rel _ _ _ _ Hrel) as D0.
  destruct (DMatchIface.dm_read_buf_window s t pre_out pre_in (RD.ls_strstart (RD.d_ls t)) n Hrel Hrb
              ltac:(lia) ltac:(lia) ltac:(rewrite Hwsz; lia)) as (_ & A2 & A3 & _).
  pose proof (MReadBuf.m_s5_read_buf_window_eq s (RD.ls_strstart (RD.d_ls t)) n) as E5. cbv zeta in E5.
  replace (Z.min n (DS.cs_avail_in (DS.ds_strm s))) with n in E5 by lia. specialize (E5 ltac:(lia)).
  rewrite E5 in A2. cbn [fst] in A2.
  destruct (MReadBuf.m_s5_rb_strm_fields (DS.ds_strm s) (DS.ds_wrap s) n []) as (R1 & R2 & R3 & _ & R5 & _ & R7 & _).
  unfold T6.st_fillw. replace (negb (n =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; lia).
  rewrite Ess, E5. cbv beta iota zeta. s5_lzs. rewrite ?Ess, ?Ews, ?Eins.
  assert (H6 : dst_rel
     (DS.set_insert
        (DS.set_strstart (DS.set_strm (DS.set_window s (arr_upd (DS.ds_window s) (RD.ls_strstart (RD.d_ls t))
                                (arr_slice (DS.cs_input (DS.ds_strm s)) (DS.cs_next_in (DS.ds_strm s)) n)))
                          (MReadBuf.s5_rb_strm (DS.ds_strm s) (DS.ds_wrap s) n []))
           (RD.ls_strstart (RD.d_ls t) + n))
        (RD.ls_insert (RD.d_ls t) + DB.MIN n (wrap32 (32768 - RD.ls_insert (RD.d_ls t)))))
     (RD.setD_ls
        (RD.setL_insert
           (RD.ls_insert (RD.setL_window (RD.win_blit (fst (RD.read_buf (RD.d_wrap t) n (RD.d_strm t)))
                 (RD.ls_strstart (RD.d_ls t)) (RD.ls_window (RD.d_ls t))) (RD.d_ls t))
            + RD.zmin n (32768 - RD.ls_insert (RD.setL_window (RD.win_blit (fst (RD.read_buf (RD.d_wrap t) n (RD.d_strm t)))
                 (RD.ls_strstart (RD.d_ls t)) (RD.ls_window (RD.d_ls t))) (RD.d_ls t))))
           (RD.setL_strstart
              (RD.ls_strstart (RD.setL_window (RD.win_blit (fst (RD.read_buf (RD.d_wrap t) n (RD.d_strm t)))
                 (RD.ls_strstart (RD.d_ls t)) (RD.ls_window (RD.d_ls t))) (RD.d_ls t)) + n)
              (RD.setL_window (RD.win_blit (fst (RD.read_buf (RD.d_wrap t) n (RD.d_strm t)))
                 (RD.ls_strstart (RD.d_ls t)) (RD.ls_window (RD.d_ls t))) (RD.d_ls t))))
        (RD.setD_strm (snd (RD.read_buf (RD.d_wrap t) n (RD.d_strm t)))
           (RD.setD_ls (RD.setL_window (RD.win_blit (fst (RD.read_buf (RD.d_wrap t) n (RD.d_strm t)))
                 (RD.ls_strstart (RD.d_ls t)) (RD.ls_window (RD.d_ls t))) (RD.d_ls t)) t)))
     pre_out pre_in).
  { apply (m_lz_step _ _ _ _ _ _ A2); [apply nonlz_ins_ss|].
    apply lz_set_insert; [|rt_lz; unfold DB.MIN, RD.zmin; rewrite wrap32_id by lia; reflexivity].
    apply lz_set_strstart; [|rt_lz; reflexivity].
    apply lz_rel_same; [reflexivity | exact (proj1 (proj2 A2))]. }
  pose proof (zlen_done_rel _ _ _ _ H6) as D1.
  pose proof (rel_view _ _ _ _ H6) as V6. cbn [RD.d_cfg RD.setD_ls RD.setD_strm] in V6.
  specialize (V6 Hc). destruct V6 as (_ & _ & _ & _ & _ & _ & _ & _ & Eai1 & _).
  autorewrite with s5f_block_start s5f_insert s5f_strstart s5f_window s5f_matches s5f_strm in D1, Eai1.
  cbn [RD.d_strm RD.setD_ls RD.setD_strm] in D1, Eai1.
  rewrite R2 in D1. rewrite R3 in Eai1.
  apply mkSti; [exact H6 | s5_lzs; rewrite ?R5, ?R7; rt_lz; cbn [RD.d_strm RD.setD_strm RD.setD_ls];
                           try first [assumption | lia] ..].
  all: first [ eapply rb_ok_frame; [| | | exact A3]; reflexivity
             | intros i Hi; apply win_blit_bytes; [apply rt_read_buf_bytes | apply Hwin; exact Hi]
             | unfold RD.zmin; destruct (Z.ltb_spec (32768 - RD.ls_insert (RD.d_ls t)) n); lia ].
Qed.

Lemma pair_t_fill : forall s t pre_out pre_in g h, sti s t pre_out pre_in -> cfg_facts g -> 0 <= h ->
  RD.ls_strstart (RD.d_ls t) + h <= 65536 ->
  sti (T6.st_fillw s (T5.fmin h (DS.cs_avail_in (DS.ds_strm s)))) (rt_t_fill g t h) pre_out pre_in.
Proof.
  intros s t pre_out pre_in g h Si Hg Hh Hsh.
  pose proof Si as [Hrel _ _ _ _ _ _ _ Hc _ _ _ _ _ _ _ _].
  destruct (rel_view _ _ _ _ Hrel Hc) as (_ & _ & _ & _ & _ & _ & _ & _ & Eai & _).
  pose proof (cf_w_size _ Hg) as Cws.
  unfold rt_t_fill. cbv zeta. rewrite Cws, <- Eai.
  change (T5.fmin h (DS.cs_avail_in (DS.ds_strm s))) with (RD.zmin h (DS.cs_avail_in (DS.ds_strm s))).
  assert (Hn : 0 <= RD.zmin h (DS.cs_avail_in (DS.ds_strm s)) <= h
               /\ RD.zmin h (DS.cs_avail_in (DS.ds_strm s)) <= DS.cs_avail_in (DS.ds_strm s)).
  { pose proof (si_rel _ _ _ _ Si) as (_ & _ & _ & _ & _ & Hst). unfold strm_rel in Hst. cbv zeta in Hst.
    unfold RD.zmin. destruct (Z.ltb_spec (DS.cs_avail_in (DS.ds_strm s)) h); lia. }
  revert Hn. generalize (RD.zmin h (DS.cs_avail_in (DS.ds_strm s))) as n. intros n Hn.
  destruct (Z.eqb_spec n 0) as [N0|N0].
  - subst n. unfold T6.st_fillw. cbn [negb Z.eqb]. exact Si.
  - pose proof (pair_fill s t pre_out pre_in n Si ltac:(lia) ltac:(lia)) as H. cbv zeta in H.
    rewrite rt_ls_strm_ls in H. exact H.
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  The last block from the window                                        *)
(* ------------------------------------------------------------------------- *)

Lemma pair_final : forall s t pre_out pre_in g, sti s t pre_out pre_in -> cfg_facts g ->
  bs_of (snd (T6.st_final s Z_FINISH)) = fst (rt_tail_final g t)
  /\ dst_rel (fst (T6.st_final s Z_FINISH)) (snd (rt_tail_final g t)) pre_out pre_in
  /\ post_ok (fst (T6.st_final s Z_FINISH)).
Proof.
  ltac2:(KReplay.run1z (kr_t_DStTail ()) [] "#13;p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g01V]S10g001PS11g00gUS12g00C_S13O1Q12Q13O1g0220g023TS14f4f3f2f1O4g024oS15f1O1f1Q14f6f5f4f3O4Q14f7!s5%g026NS16g01=`S17g003dS18g026iS19g00CBS1:g01E^S1;g028@S1<g029[S1=f8g011lS1>O2S1?O!t^$0e[S1@Q18Q11g01?WS1Af4f7O2S1BO3O3Q16g02;=S1CQ1@Q1;Q1<Q1?O3S1DQ1:!s`%Q1BO3f6f5!uB$<VS1EQ1DO1O2O2f0Q1CfHfGfFfEO4Q17Q13g01S^S1FfI!tS$[<S1GO3!sB'2>4S1HfJO1Q!s=/1U=S1IfK!s=22?WS1JfL!s=+6g02A7S1KQ1Gg02ASS1Lg02C4S1MfMO1O1S1NO2g02DPS1OQ1Ng02DlS1Pg00a7S1Qg00aUS1Rg00b:S1S!sZ%TQ1QQ1R!s%1!sB&UO1S1VO1S1WO1S1XO1S1YO2S1ZO2O2Q!tZ'EIS1[Q1MfNO1O1O2Q1Og00:]S1\Q1\Q!sB%OO1O1Q1L!s2+!tz$FjS1]!u~%[8S1^!sA$!t&$PQ!ti,!tG$_O1S1`O2S1aO2Q15g02H<S1b!st%g02IVfPO1!v_'0IKS1cg00ALS1dfQ!tM%!ua5!s%2_!up%e!tp$!s$+S1f!s,%g!wQ$!up'0R9S1hQ1dfR!sE%i!v4&ig00JmS1j!sB+!vO+!s9$!v~$Q1g!s:/T!u=%0LMS1kg02K6S1lg00O@S1m!sD%!v{&!vs$kQ1lQ1mfU!s?%Q1kg00MfS1n!s<-O2Q1ZO2Q1!u+,f0O2S1oQ1Of0!tP$O2!uH/[ZS1pQ1dfXO1f1O2S1q!tB&q!v\$eO1S1rO2O2pB1000i201ipB1120!sm/S[S1sQ1dfW!v7%t!u`&t!sk$fO1S1uO2!xq$LRS1vfYfXfWfVf@f8O6!sp$!{n&N0S1wfYO1Q1u!wC&!s@&ONS1x!s@%g!s@-Q!yg$Q1^fY!uw%g!s]1Q6S1y!s]%c!u_&O1S1z!si4g01\[S1{!sn'z!sn1RYS1|!sn%j!sn+!sI1T9S1}!sI%h!sI:U\S1~fY!xh$jnS20!sK$!sI0W8S21Q1M!tV$1!xh$!xR$!st%!sS/!|m&!sN$g02XXS22!sP,!sN/[!sN/Z8S23!sN7g02[XS24!u9%s!u9:]6S25!u9&?kS26!sN:^XS27!sN&_XS28g00>5S29!sS,!tk%I!sK&;:S2:g00<[S2;Q!sN+1O3O2!s$=!u\-wfZ!yN3Q1x!s;%!yI9Z!yI5Q1y!sX%!yD$!vR$S2<!sd6{!sd&!sC2|!sd%j!sd+!sD0}!sD%h!sD9~!sD$20!sA$!s?-!x~%Z!x~1Y!x~;!sN%!xy%Y!xy9!sI&3!sI824!ts%s!ts825!ts%6!sD97!sD%8Q29!sD,!xV'!sA$:Q!xL%Y!xLE!s~'8Q19Q1:!#=O&=f[Q1>O2S2=O3O1Q!#>:&Q1AfWfZO2S2>!#>5%Q!#>0-2=O3S2?!#>0+2>O3fYfXO4Q1EQ2?!#>'+!yg'\!yg7]!yg=]!yg9]!yg+\!yg%@!yg8!sd%!sC2|!sd%j!sd+!yg2]!yg+!sD5~!sD$20!sA$!yg4]!yg1\!yg;]!yg-\!yg9]!yg-\!yg6]!yg+!sD55!ts%6!sD97!sD%!yg$\!yg3]!yg/\!ygM!x5$^!x5=^!x59^!x5+!uf$S2A!x58!sd%!sC2|!sd%j!sd+!x52^!x5+!sD5~!sD$20!sA$!x54^!x51]!x5;^!x5-]!x59^!x5-]!x56^!x5+!sD55!ts%6!sD97!sD%!x5$]!x53^!x5/]!x5C!s|'!~t4_!~t&B!~t4[f^O2S2C!~t8BO3S2!#I~,2CO3f]f\!~t&D!~t3xf`!yP=a!yP9a!yP+`!yP%E!yP8!sd%!sC2|!sd%j!sd+!yP2a!yP+!sD5~!sD$20!sA$!yP4a!yP1`!yP;a!yP-`!yP9a!yP-`!yP6a!yP+!sD55!ts%6!sD97!sD%!yP$`!yP3a!yP/`!yPK!wv-b!wv9b!wv+!uO$S2F!wv8!sd%!sC2|!sd%j!sd+!wv2b!wv+!sD5~!sD$20!sA$!wv4b!wv1a!wv;b!wv-a!wv9b!wv-a!wv6b!wv+!sD55!ts%6!sD97!sD%!wv$a!wv3b!wv/a!wvA!sz'!~F4c!~F&G!~F4_fbO2S2H!~F8GO3S2I!~F-HO3faf`!~F&I!~F3!y9'd!y99e!y9+d!y9%J!y98e!y9%!sC1|!sd%j!sd+!y92e!y9+!sD5~!sD$20!sA$!y94e!y91d!y9;e!y9-d!y99e!y9-d!y96e!y9+!sD55!ts%6!sD97!sD%!y9$d!y93e!y9/d!y9I!wW$f!wW+!u0$S2K!wW8f!wW%!sC1|!sd%j!sd+!wW2f!wW+!sD5~!sD$20!sA$!wW4f!wW1e!wW;f!wW-e!wW9f!wW-e!wW6f!wW+!sD55!ts%6!sD97!sD%!wW$e!wW3f!wW/e!wW?!sx'!}h4g!}h&L!}h4cffO2S2M!}h8LO3S2N!}h-MO3fefd!}h&N!}h3yfh!xr+g!vb4!xo'i!~-%!sL$h!sL4|fi!xx+!sD5}!sD%h!sD9~!sD$20!sA$!xx4i!xx1h!xx;i!xx-h!xx9i!xx-h!xx6i!xx+!sD55!ts%6!sD97!sD%!xx$h!xx3i!xx/h!xxG!w=-j!w=-i!w=6j!w=+!sD5}!sD%h!sD9~!sD$20!sA$!w=4j!w=1i!w=;j!w=-i!w=9j!w=-i!w=6j!w=+!sD55!ts%6!sD97!sD%!w=$i!w=3j!w=/i!w==!sv'!}54k!}5&O!}54gfjO2S2P!}58OO3S2Q!}5-PO3fifh!}5&Q!#;w8{fl!xX-k!xX6m!xX+l!xX6m!xX+!sD5~!sD$20!sA$!xX4m!xX1l!xX;m!xX-l!xX9m!xX-l!xX6m!xX+!sD55!ts%6!sD97!sD%!xX$l!xX3m!xX/l!xXE!vm$n!vm+m!vm6n!vm+!sD5~!sD$20!sA$!vm4n!vm1m!vm;n!vm-m!vm9n!vm-m!vm6n!vm+!sD55!ts%6!sD97!sD%!vm$m!vm3n!vm/m!vm;!st'!|E4o!|E&R!|E4kfnO2S2S!|E8RO3S2T!|E-SO3fmfl!|E&T!|E3|fp!x0+o!x06q!x0+p!x06q!x0%p!x07q!x01p!x0;q!x0-p!x09q!x0-p!x06q!x0+!sD55!ts%6!sD97!sD%!x0$p!x03q!x0/p!x0C!vM$r!vM+q!vM6r!vM%q!vM7r!vM1q!vM;r!vM-q!vM9r!vM-q!vM6r!vM+!sD55!ts%6!sD97!sD%!vM$q!vM3r!vM/q!vM9!sr'!{U4s!{U&U!{U4ofrO2S2V!{U8UO3S2W!{U-VO3fqfp!{U&W!{U3}ft!wh+s!wh6u!wh%t!wh7u!wh1t!wh;u!wh-t!wh9u!wh-t!wh6u!wh+!sD55!ts%6!sD97!sD%!wh$t!wh3u!wh/t!whA!v,$v!v,%u!v,7v!v,1u!v,;v!v,-u!v,9v!v,-u!v,6v!v,+!sD55!ts%6!sD97!sD%!v,$u!v,3v!v,/u!v,7!zm<w!zm&X!zm4sfvO2S2Y!zm8XO3S2Z!zm-YO3fuft!zm&Z!zm3~fx!wH%w!wH7y!wH1x!wH;y!wH-x!wH9y!wH-x!wH6y!wH+!sD55!sD$!wH%!sD57!sD%!wH$x!wH3y!wH/x!wH?!uj'z!uj1y!uj;z!uj-y!uj9z!uj-y!uj6z!uj+!sD55!sD$!uj%!sD57!sD%!uj$y!uj3z!uj/y!uj5!z2<{!z2&[!z24wfzO2S2\!z28[O3S2]!z2-\O3fyfx!z2&]!z22!w,%|!w,1{!w,;}!w,-|!w,9}!w,-|!w,6}!w,+!sD55!sD$!w,%!sD57!sD%!w,$|!w,3}!w,/|!w,=!u@'~!u@-}!u@9~!u@-}!u@6~!u@+!sD55!sD$!u@%!sD57!sD%!u@$}!u@3~!u@/}!u@3!yE;p+01@!yH&^!yH4{f~O2S2_!yH8^O3S2`!yH-_O3f}f|!yH&`!#4T2LQ1Mp+01A!va,!tL$!vd8p+01B!vg,!s^+!vj1!sL&!vm%!sJ95!sJ'!vs$!sJ97!sJ+8Q29!sJ0!v|&!sG+!w#&!sJ,!w&6!u9-C!u91B!u99C!u9/B!u99C!u9/B!u99C!u9/B!u96C!u92B!u91!y;?D!y;&a!y;3p+01@!t'%2S2b!yA8aO3S2c!yA-bO3!tN$!vf%!yG%c!yG3!vc'E!vc1DO1O1S2d!vf5F!vf/E!vf9F!vf/E!vf9F!vf/E!vf6F!vf2E!vf9!tf'G!tf/F!tf9G!tf/F!tf9G!tf/F!tf6G!tf2F!tf/!xL?H!xL&e!xL7D!t%%2S2f!xL8eO3S2g!xL-f!xL%F!v9%!xL%g!#972!v8$I!v8/H!v89J!v8/I!v89J!v8/I!v86J!v82I!v87!t@'K!t@/J!t@9K!t@/J!t@6K!t@2J!t@,!wP?L!wP&h!wP7H!t#%2S2i!wP8hO3S2j!wP-i!wP%J!ui%!wP%j!wP3!uj$M!uj/L!uj9N!uj/M!uj6N!uj2M!uj5!sr'O!sr/N!sr6O!sr2N!sr'!v\?P!v\&k!v\7L!s}%2S2l!v\8kO3S2m!v\-l!v\%N!uA%!v\%m!v\3!uD$Q!uD/P!uD6R!uD2Q!uD'g02`!v/%!t4%2!s]%g02aTS2n!v$'1u!sQ$c!sQ$P!v-%!sQ,dQS2o!tI&Q1gO3g01G`S2p!tO$g!s+$!sQ%05ES2q!s1%?NS2rQ1Qg00oJS2sQ!s%M!$Me%2!#P+&!s$0S2u!s1,vg0088S2wf0g00:=S2xQ1\g01^9S2yp+01VO!$L4&2s!s+,!t0'zO1S2{O1S2|!s7%}O2Q1Q!tS/~O2O2S30O2Q2vQ30n010!s#$20000!sS&!t&&!th,31O3i211zpB0121Q!vK&G!vK+Q!vF$Q2rQ2vQ2wQ1gQ!u2$f0Q!tS$2~O2S3!tI$3!tI&3!tI231O3!t,%g002jS34Q13Q31O2!y,&UO1fxO6Q1x!s4'cO6!xE+f>S35!s?&!sr$S36eQ36!tz&31!tz5g02g^S3!y=$WO1f0O2Q!s4-!v93u!tn'!uu'u!sy5f!u>$2!s,$!sf=!uQ%1uO2Q1w!xE&fhO6Q!u8%V!tZ$!uQ,i8S38!xl+uO3S39eQ39!uQ1!~G72qg003DS3!s7&O2S3;g005eS3<g006BS3=g02jVS3>p+01XO1g02kmS3?Q2wg02m>S3@!s@,nZS3A!s5&O2O1S3BO2g00GSS3CQ!s%&<g011NS3Dg00BeS3EQ3BQ1GO2O1Q3EQ1>!#4#$3FO2Q3D!s9%g0309O2S3GO1S3HO2Q3Eg031NS3Ig032jS3J!tF'1!ss$S3KO2S3LQ3=Q3Bf0!#?5$g00D=S3M!uf%g034BS3Ng035]S3Og037=S3!~r$Xg038VS3Q!vb$!uK,S3Rg0398S3S!s~&S3T!xO&!uW&FQ!tJ%UQ3EQ3TQ3B!#;`$Q!|u$Q1G!xi1S3VO4S3WQ1\Q3AQ3WO1Q3T!t~$1!t#$<!u}&3V!vE&g03:JS3Xg03;eS3Y!sv1O4Q!uW'!u+$Q3YO4S3Z!sL-100S3!#R412qQ3!#7U%O2S3\Q3<Q3=g006_S3]Q3]!x`$08US3^p+01TO1!}{%!#73/W!~q%!~5,!w:$ooS3_O2S3`g00P[S3a!sh&O2!~m$j!#;s%!sd$!#ac$!s5+S3bO2S3cO2Q!yZ-!v1'c!yP0g013?O2S3d!yR014\O2S3eO1S3f!yR$!#So'!u&/!yM%gO2S3h!yM$cQ3`!#E]%3M!vE,18Q3E!xa1dQ!s^%i!tc$]!sa'S3jQ3c!xlBk!tG$g016;S3lg017\S3m!sL1g019=S3ng00D]S3og01:_S3pg01<CS3qQ1p!vR1rQ3bQ3jO3Q3jQ3k!wd-4g00d?S3sg00V[S3t!z6$!sS$2!sj-2!s/%!zD$!yh&!uv$3l!s?%4S3u!yh3vO3S3w!#>M43[O3S3x!#>M+!sP%!#:Q$p+01U!#>P$3x!#>P$!#6F6!#4n8Q3;!zf%f0!|u$!wS$!~R&Q3!ss$S3z!x-&!tZ%NQ3OQ!~B&Q3RQ!}~$!sR$S3{!xD-!}t%{!}tE|O4S3}!}t'}O1Q3{!}t7|!zi+XQ!}j5S3~Q!}Z440!}Z$!vr740O3S41Q!vd541!vd/g03=@S4!$`t$I!xL&!vpGQ1u!vq&!v^$!tl73O3O1S44!#3K0!#3@%Q!#3;&Q!#36+3!|Y$_O2S45Q!~c/!~=+!}/'45!}/F!||-45O2S46!||D47!wL$Q3lQ!|r3Q3nQ3oQ3pQ3qQ!|O%46O3Q46Q47!|O/Q3sQ!|E+46!|E@!|2348!#GV643O3S49!|/,48!#GV$!xF09O1S4:!xI,S4;!#BI+!s2,g!xL0!wdCf0!#7l%1G!#Bj,4<!wo+=!woB=!woR=O2S4>!woE?!woP>O3Q4>Q4?!wo=>!woQ@!wo-!wa0@!wa2!wY/!#4b8!|0D1gQ!w8-A!#EA$!w04A!w0RAO2S4B!w0EC!w0PBO3Q4BQ4C!w0=B!w0QD!w0;D!w0E2wQ1|!t8&Q1}!tB+S4E!#5;I!w3%!#?@2f0!#>M$4FO1Q!#Ea$HO2Q3KO2!#9d%1!wT-!#9P:!sN&S4G!#9O24G!#Ei$!w]>HO4S4I!#9N%4IO1Q4GO!#9N44H!#9N?!#7]5J!#D#4\!#8B,!z63!u`0!z6F!uh%K!z6EL!z6PKO3Q4KQ4L!z6=K!z6Q!$Dt74JO3S4!$Dt,4M!#715N!#@7/!#<L%!zF,!#<LH!zz+X!zz+!#K%$4OO2S4P!zT5Q4O!x[&S4Q!zU5Q4O!wD&R!zYD!sR,S!zZ4SQ!tP%T!x,@UO4S4V!z^'VO1Q4S!z^7U!z^SW!#?=$X!za<2wf0Q3bO2S4Y!}s7Q4Y!tB+dO2Q!#Ik$g!vB&Y!{8Q!sV&S4ZQ4Y!{8B[!{8PZO3Q4ZQ4[!{8=Z!{8Q!#z-74WO3S4!#z-,4\!{86]O1S4^!{;5}!{;7!wb@!{;,f0O2S4_!wi9_!wi>_!wiR!sV%S4`Q4_!wiBa!wiKf0Q4`O3Q4`Q4a!wh8!sH%!wgP!#r2-!wY0b!#;12!wQ521!#q{%!#OI$4c!wYE!#3J14Q!w3-4FO2Q!#3/,!w';CQ3d!sS%!w3&!#3>&d!#3+%e!w6@f!{yL!#5X'Q4dO3S4gQ4dQ4f!|'9!sS0!wI7S4h!wL<i!wL;i!wL?2p!#^o$^XS4j!v?$!wBQ!{t%k!{Q&E!x>,!#]K,4l!w[Jf0Q!sR%!wDAm!wDF!w/&m!w/0!v\>n!v\;n!v\8i221b!va$2!va+_8S4o!vaVQ4jO2S4pQ3Df0!#;q$qQ!vRLQ4j!vSHr!vSMr!vS8S4s!vV6t!vV;t!z4=!vQ&Q!z/2!#?;7!vL/4k!#>W,!#>LC!#>A/Cf0!s]&!#>=@uO4S4v!#>=&v!#>=;u!#>=Rw!#Eu9!uV0pQ3DQ4oO1O2!xo/S4xQ!wC8yO3S4z!#;c5wO3S4{!wT-!sP$|p!#;f2{!#Cx,!w\+o!w\N4q!wTXQ4j!wUH}O4S4~!wU'~!wU<}!wUR5!#\q$!vZ750O3S51Q!vL55!#\q-2!#>[+4EO2S5!#>M7E!tf'4jO2!xK,S53!sE$!#ff$S54!#>`%E!#9{$55!xd$56!w7$4Q2qf0O2Q17!we$xf0O!#q3$!s6$!#@24Z!#HG'Z!t;%7O!tk757!tk9!#7l/Z!#7l'!tq%57!#@S'!tU$!y==f1!x|9[Q!#n<-[!t@$!y0%2rQ31!u=,[!u=+!sK$S58O2Q31Q58!y<259!yq4EQ3IQ!#pK$[!u80EQ59Q58O2S5:!z8?5;O4S5<!z8&5<O1Q59!z865;!z8B!#nr,[Q3YO4!zH3=!~w6!vZ&!#8B?!wl/!uZ0!uOB>!#@IH!#kA'!xp&!wO'Q59O3!vc$>!#8t%Z!#@R6!sP&2!sk-2!s/%!#Du'!#kB0Z!v85?!#In65=O3S5@!#51+5?!#9_$Yp+01!%9|%5@!}`%i232CfpB1123f1!|?<Y!uW+Y!z$%A!|?9A!|?FY!|?3A!|?+S5BQ4jO3!{U0!}S%1Q57!wS213!#{y$f0O2S5C!|u$3f0!wF%!#[m%!|E7\!uC+\!uC%DO2S5E!t2$D!t251!%JX$oQ1K!#[F'!s2%!sx+]!sx+]!sx%F!vz%43LENpB0124g03=\!t1%O2g03>>S5GQ1O!s9'Q1KQ5D!t,$Q5EO!us+F!~[%!sR+!tB+^!tB+^!tB%H!sk&H!sk%!u,&KQ1!#\s%f1!sf0`!sf+`!sf%I!{n3J!sw&J!uk,Q5JQ5IO2O2f1!t_3_!sw+_!sw%K!u_%bS5LQ1TQ1YO2S5MQ1OQ1GQ1TO2S5N!to&1YO2!s?'Z!%Ol&!s+%S5O!sK'!sY$Pg03?JS5Qg03?fS5R!t&%f!$+V$000i252Ha!w<$5S5SQ5PQ5Q!si'!t'/!sF$TQ!tl&`O2S5UQ!ta,`!ta,a!ta3V!s|&!tL&`!tL,!tF'W!tF1a!tF3X!wd,!$He'!%+P$5!vF$ZQ1OQ5Y!u$$S5[!x=0!xN%KQ31!w`&S5\!s6&!wT+e!wT+e!wT%]O2!#3g$F!tE3fO1!sI%^!uf$!s='g!}^%!tN$_Q2q!|[&13g03@JS5`g03@jS5aO1Q12Q5aO1g03AVS5b!sK%B4S5cQ13f!tp$df1g03BRS5eQ13O1O4g03C0S5f!%`~%3CNS5gg03D2S5h!s;'D]S5ig03E<S5jQ5jg03E\S5kg03F<S5lQ!sQ&Q5iQ!sG$Q!sB%`S5m!tU%GKS5nQ1!$2S$S5og03GnS5pg03HUS5q!sL%I8S5r!uV$SO2S5sQ!s4&!$5]%2S5tO3S5u!u,$I[S5vO7g03J;S5wQ5jO1Q5g!tZ:J]S5x!sB4g03KAS5y!s?8eS5zQ!uS8zQ!uN$Q!uI%1uO2S5{g03LES5|Q5uO4Q5vO7S5}g03LlS5~!sk9!s=Qy!s=7g03MPS60!sB:N4S61!sB7f4O6O6g03NX!sE7O5S62O7Q!t#<O<!s]9O6S63O7Q!tD:!sF$4O7S65!vyBuQ5|Q5oO4S66!vl%67O7O7Q62O6Q!x^+!vJ7k!s=<!zh8!x;1GO2S68!tK'!tH$!s^Bo!sS0!sUJ!y:'O7O8O8g03O`!s[,kO2S69g03PBf0f2!#H'$!#=e$17Q2qg03Q4f0f2O2Q4jO3dg03Q`!u5%f1O3O4S6:i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!#Jc$:i2;4__p!sB%;i2<4__p!sB%<!#4C-!#:+'f0f1O2S6;!#J-'!#gf-1f2O2S6<O2S6=!#@P1f3!#@G3f4O2S6>Q3=Q6<!#3G$6?O!ur'S6@Q16Q!#6{,f2f3O2S6AO2!#9%0pB1129!s+$:!s+$;!s+$<f0!#AR/i!#[Y+6B!s@$!#7v&i!#7v'!%3_%!sJ$C!s:,!sN,f9f?O6i2=7__arith!w+$=i2>2H!vf%>i2?2H!#:J$?f1f0O2n20!#>=$1012!#>F%i2@6__sat0!sh$@i2A!s6%1!s6$Ai2B!s6%2!s6$Bi2C!s6%3!s6$Ci2D1H!t3$Df0O1Q1KQ5K!#@q%MQ5OQ5SQ5TQ5UQ5VQ5WQ!#;[$5ZQ!#;615]!#?c%]!#?p-]Q!#:r-5^Q5_p-0!y&1!#:M%R?S6DQ5ag03R_S6Eg03SKS6F!sD%T4S6G!s1&]S6HQ!s%$g03U<S6IO1O1S6JO1S6KO2S6LQ!s^'U[S6M!s1%VD!s-&e!#8}&6NQ!s{$Q6JO2S6OO3S6P!sa%!s?'HQ!t+$2S6Q!s9'IO2S6RO3S6SO3S6TO3g03WCS6UO2Q5`Q5!%I#%!#<]$Q5b!~5$!s+/!#<K$f4Q!#<i$!z~$VO4S6Wf2!sD'O4f1!sV5!s6%!s\$!{&$Xf4!sW,S6YO4O4S6ZQ!#=G%!#;69!#40:!#6H'[Q!#;w@Q!#;r5!#9w9Q5}Q!#:~}!#9x9!#9V:6O6S6\O6Q!#:\$!#:$=7O6S6]O7S6^Q!#9P7!vxP!#8&%tg03WoS6_!#@H%2sQ2zO1S6`O2S6a!#>V&6b!t5asQ!t0+!%u3$!$Ol+6c!{4%d!t:+e!t:D!#;s8!vV8kf8O6S6f!toA6aQ5|Q!tR-gO7!#=Iv!#=>%!#BN'6hQ6[!#<oCu!#<o5!s$%Q69Q6:!#;w$!#;k$!#;b$!#;Z$!#;R&E4__x!$OV$Ei2F4__x4!s4$F!#;f$!#;^$i2G4__p!sN%G!#5k7Q1KQ6;!#Jh%!#;l&!#;X45!#;X46O2S6iQ!#;M,!#T#%3f4!s2-6O3Q16f:Q1Kf6f7!#7\$!#QI-wf5!sr%j!#7v$6j!#8',6jQ6j!#<25!s+5!#<D0E!s+$F!#<P-!s+$Gf0!#Ld&!$JC&h!zr%kO2Q6BQ6C!$Jl+!s@$Q6k!#<J:fcfgp+01EO<!#<H$!#<B$!#<<B!#<2$!#<$$!#;v$!#;l$!#;g+n2002122!s_%211000!s'$i2H2b!sg%H!s+$2f!$Tz%!vp,!#A+$lQ1Kf1!#WL,!#V\$!#ax'!#^[7]!#a70f2Q!#Wg$!#^b;!{2$!#Yg+!t%>^!t%23Q5H!t%@O3g03XVp+01_!$]<$Lmg01MM!sX'O2S6m!uc%np+01C!#e:+3Q1Fg01KHS6o!sg%6nQ2~O3S6pO1Q!$j+$_!$aO/Q!s@$2~!$dN01FQ!sh%`Q1\Q6mf!v_$!so$q!so+`!so2q!so&!sm'!#fp0!#fh7a!#fh/a!|n%f3O4S6r!#e/%6rO1f6O!#e-3f!#JN&s!$J8;6t!#dg0!#d_16s!#ciL`!#ci,a!t_$3f6f3!#cf%`!#cf6!sM%2!sg-2!s/%!#ce%S6u!#cD66tO3S6v!#cD+6u!#cD$_!ye%4Q1EQ6vO!{G$!$tW+!ww'b!ww&4!ww&!wt+b!wt2!sT$c!sT&5!sT,2~!z@$Z8!sI&d!sI&6!xp+w!#n%$!z10IcS6xQ6wO1S6yO1!u|$F!s6$!zu,!tM0!sK$G!z45x!tE&e!tE&7!tE+zO1S6{!t&,z!t&<{!t&&!zGNf!zG0f!zG$;f8O4S6|!zG'|O1f;!zG68!zG&}!zG=~!zGA}!zGMe!zG-f!t_$3f;f!$le&e!zG7!sM%2!sg-!zG$e!zG+70!zG8~O3S71!zG,70!zG%!sm$c!zG%71!zG6!x2'g!x2&9!x2'72!u4%!x/$72!x/<!sg'h!sg&:!z]+!xH&g03[Xp+01i!w~&!#P$,S73f>f;O4!z^/nbS74!sW%!sE'!tW&\!u%0i!t@&;!t@0QQ1UO1S75O2f>!tz$!$83%!s`-j!s`&<!uc+6!sc%!uO+FQ!tQ%k!u&0k!z&$@f=O4O1S77!tc%f0Q!t<$@O2!$iU&f0!vW'6!vW/S78f2O6!t33j!t30j!t3$?f<!um-78!t1%?!uG2!uD$k!uD&=!#3M,!u?4l!t20l!t2$Af>!u?%9!v|'\f0!t|,!tA$S7:fA!uO1F!v%&!&9^$!t5$!v%'!ul%!sF&!sp2!v>%!u3+!tU&!ty6m!ty0m!vW%;fBf?!v0'7:fB!tb1Gp+01R!t^,!uH,Q1G!uI4<!uI%g03]<S7=!#BL&!t>,!#@7&\!s;,fBO!%Z_%!v_'!tf$>!#4g&!&I@$!~^0l!~^-!sh%3S7?Q7?O3S7@!uY$!t5%!sH$n!$q5%!&?=$\!s<-C!~\$2S7A!#Ei+!t3+n!&?L%7!tn$OQ7BQ!&?D-!&??$S7CO2S7D!#Ws@!#k102!$uN$7EO2S7F!t%$E!#k$$7G!vP/22!#4T&S!sh3!}I$S7HO2S7I!#kv-24!s@%J!sw&K!#In56DQ5aQ6EQ6TQ6UO2S7L!s:&7L!#V]+!#V_:!#V%%!s6+df3!#Uw,7M!#VU-!s+-6X!sN/!sZ1N!s51OO4!#V]C!#UtM!#fc?{Q5|Q5!v;$!#S7'1V!z@%PQ5sO3S7Q!#e\'!#Vd~!#Vd94!#VI0\O7S7R!uKA7Q!#g61!#VXg!#UI,2{O2S7S!v5+!#U4W!#S^E!t1+S7T!#Ud:7O6S7U!tT/!#T^Es!s~+V!#S~L!#Sv$!#Sh-!#S`<!#h@32f0O2S7W!$%g$!#gr$7W!$%%'!#SH-1f2O3S7!#3?+f3O2S7Yf7O2Q7Y!#R^K!#RX6!#RU%25!#3+$Z!#RM'!s8'[!$',026!#Nx'S7\!#hY-26!#7$&!sJ$!#hY%7]!sD-7Z!sG,fLfp!#9@$9!#S4,?!#RT%!#S400!#S41Ci2I!#gx$4!s6$Ii2J!s6%5!s6$Ji2K!s6%!x&%KQ7=Q7>Q7D!#7:>7FQ!#6m%\!#6m+fG!#:&,!#7N$!#7$&7IQ7K!xW%p-0!xZ-!#6R1!#fZ1HQ6KO1S7^O1S7_O2S7`!sJ'!#gj%Q6O!s/'M!s+$NQ6QO3Q6RO3S7aO3O3O3!#7O%b!#7O&b!#7OD!#7U/5Q6VO4f2!sC1cQ13f5O2S7cf5!#7D,!s2-S7dO4f1Q6X!#7<E!~H97U!#c;B!#7'2!#b/%UO1S7!$$G$7f!#73%g!#u<,!#ghl!#8rD!tG+!#h:~!#h:Q8O6S7h!#h:F9O6S7iO7S7j!#92Ag!#92u7fQ6_!#ed+!sr`6d!to$!#{q$gO2S7k!#7s'l!#;$`!#>>'!#Jq%mQ6_Q!t,+!#9WGg03]WS7!tl$5sQ5tO3!yS$m!vn'!#fhO!#9h,Fi2L4__x5!s4$L!#9|4!#4H;16f5!#a9$2wf4!%49&!#:A55!#Fl$o!$=&3f7!#f~48O2S7pQ3=Q7o!#:d76f5O3Q1Kf6!&b&%!s<%!&:9%KQ1\!#fx$f7!#f]_L!#;177\Q7]!#<-+K!#d3$K!#d?'!#:A+[!#8<+5O1O1fK!#:R,IfLftp+01Qp+01SO=!#:YT!#:O$!#:E$!#:;,@Q7CQ34!#LK'7?O2!|8$Ap+01Gf1!#:X?IQ1OQ7H!&dn%!u\'6O2S7qQ1O!w9&!#:W$U!#JY2!#>#%r!#LC$!s=+!#>#%ZO2!#@^'!yc7!#;0@HQ7_O1S7sO1S7tO1S7uO2S7v!#:~3!s[$7^O2S7wO3S7xQ6SO3S7y!#;0'z!t797tO2S7{!s:1sO2!#<B6RO3S7|O3S7}!#<1,~!#<1&!s/+z!#<:-!#LgC6!s<07c!#|?/6!s2,!#Lv:V!sK/!s23!t>6!#==&6O2S80!t23!#='[!#7WB!#GM-!#J8C5pQ!#5J$7f!#yn,sQ6c!#T|%81O3!#=OL!#x]9!#xBA81!#?,+7PQ7fO3S82!#8k&83!#>p~!#>p6!tJ-4!#>s~!#>s:7i!#>XF:O6!xO;!uE'82!#>R/S85!#>Un!#PVL!sr@PQ6_Q!$$o'!#?I`aQ5|!#>76!#FtP!#Qi;;!w9%!$#t@7V!}+Hk!#C/+8!s$/!#?ER!#?=$i2M4__x6!s4$M!#?K4i2N4__p!$#S$N!#8wA16Q1K!#?X$!#_a&f4f!%<H&16f7!#>]$2w!s=%S86!#@$66j!#?w49!#?w4:!$U]$!#~~'!#?t07!$#|,7!$#|$Kf7!#@$%!#</&7O2S87f?!s:%87Q1O!sJ&!#@1E!#@=NM!#@C4!s+$N!#TT17O1O1S88!#TT+!s8&9!#TT18!#TT'!#TQ/8!#TQ'8!#TQ'!ue,M!#AL$M!vO&fM!sR,!sf-89Q88f:f9fKfNfrfvp+01Sp+01TOA!#AFfO2i2O2Hi!sf$O!s+$0!#:x$g03^:p+01lQ7;fBQ7?O4S8:eQ8:g03_`p+01np+0!%M^$lp!#ml3n!#9r$;fCf@!#gf/m!#gf,!#g-$3S8<p+01U!#Cu+!#fOM2!w]%=O2S8>Q1OQ8=!#eV$8?!sQ$!#kG%23!tm/23!zw$HfEO4S8@O1!&Zd'!sC+!#CI$T!t=&7JO2S8AQ1OQ7r!t-&B!#W8J!#Vu'7wQ!#VS$!#AF$8C!sP&8C!#fzK2!#@`2!#V::8D!#g4<!sZ:f5!tA85Q7c!sO1!#A2G!#6@A6_!#@F&!s+-68!#Pm&!#w=,!s8%75O2O3S8EQ!#@_,!#d-Z!#X{X!#@t%!#<{+FO7Q!#@kq!#@><7jQ!#><,S8G!#Sx`t!#ShTQ5s!uw$t!#SX1!#;7X!#;%4!#:p<7!$4U$1\Q7<f4!#}C$6Q16f6Q1Kf5!$6+,5Q2wf!$G\$8H!#:r686!#:r48!#:r49O2S8IQ3=Q86!#:u74!#SU&!#<0$!#SHm!#9T-7!#g&+8J!#9W/7!#9W'7!#6i$K!sM&L!#9Z%LO2fL!sI,!s]/!#5B,!sc$!#5|+7!#5|/!t$&MfLfIO4S8NO1f:fJfMp+01B!$<'/!#TB\!#89=8>Q!#7l%GfH!#77&8AQ!#6y,!yD0!#6C%!#v;A7N!#5p37M!#ux;8OO4S8P!#OQZ!#E8;!#Ew95O6!#JO:kf6O6S8Q!#3v~!#3v,!#e'~6]!#M6/7hO7S8R!#560S!u\+!#s0$!#s-_B012NS8T!yN91!$s#%f3!$[w$!#G-3AO2S8U!#3=26!#3=47!#G1%!$uh$S8V!#3=,!{,$2O2S8W!#3$E!#Ey5S8Xf0Q8JQ!~B$fLQ8!#_D%L!$I}%!~J5fLfJfM!#rWV!}`5f0O!$+G$C!$-R%nQ!#Cf$O4S8Y!$89%8<fCf@!$7t%mO1O!$-|$!}s%!#DV$O4Q1!$2M'HQ8YO!$;4&!s9%J!s9,!#Ku%!tA,o!#E;/!w:%DfAO4S8Z!$9c5n!#EC,oO1fDO3fDfA!tm&n!tm'n!tm%!#FJ$!tm3Z!tm5!s9'O!&,\9!$=8620!$=8-20!u1$EfBO4S8[Q!$=8$8[O1fEO!$=84!%u}$S8\!$=8;8]!$=8?8\!$=8Lo!vS,20!t_$3fEfB!vS&oO!$=84!sM&2!sg-!vo$oO!$=8&8^!$=868]O3S8_!$=8+8^!$=8$!#Jy$!$=8$8_O!$=8'!xu&21!#:E/1!vj$FfCO4!uE5!w0$1!sP,fFO3fFf!%][%!sD$!sy$0!u%&!x~%!xr1!tC%2!tC02!tC$GfDO4S8`!y:5`O!$DN5HQ!#K3$!sQ1!s9,!ycL4!yc04!tZ$IfFO4S8a!yc'aO1fI!yc6F!yc&b!yc=c!ycAb!ycL!$5D$!vQ&4!t_$3fIfF!wD&3!yc7!sM%2!sg-2!s/%!yc+d!yc8cO3S8e!yc-d!yc$2!sd$1!yc&eO!$Cu1!xL'5!xL05!vp$JfG!$<L$!wv0!sV%6!sV06!sV$KfH!sV+g03a!#CI$Q!#Aw$!#R2M;!#R2$fO2Q1OQ8f!#n+%KQ1GfQ!zf%]!sZ3=!#fm$!#mo/>!#mo'Q8TQ8X!#E31@!#Wa8@!ww+@!#D-$g!#Wd%KfUQ8g!s0'!#9i,!sX$!sb'fUfSfV!#9ihO5g03c9!ve&NO2g03dUp+028!wM&8!wM08!wM$MfJO4S8h!%<l-!}3%hO1Q1H!sP'!sC&g03f6S8iQ1M!sH&M!sH5gRS8jQ1{!sH&{!sH-!}~+!s@$J!s@+!#JR%!#3O49!u&09!u&$NfKO4S8k!to+9!&<U,!tj&k!tj+!sC0!te%k!te+9!te2k!te+9O!&E]?!#3p7:!#3p/:!t{$OfLO4S8l!#3p&lO1fO!#3p5!%ff$S8m!#3p<n!#3p@m!#3pL9!#3p,:!t_$3fOf!%g[%!sD$!#3p3!sM%2!sg-2!s/%!#3p'o!#3p7nO3S8p!#3p,o!#3p$8p+027!#3p%p!#3p:;!xm0;!vp$PfM!#3@$H!s:'!xj1!s`%<!s`0<!s`$QfNO4S8q!y2+<!y25q!y2+<!y22q!y2+<!y22!tF/=!tF0=!tF$RfOO4S8r!tF+=!tF5r!tF+=!tF2r!tF+!s@$!zPP>!zP0>!t\$SfPO4S8s!zP'sO1f!%Lt5fP!zP&t!zP=u!zPAt!zPM=!zP->!t_$3fSfP!zP&=!zP7!sM%2!sg-!zP$=!zP,v!zP8uO3S8w!zP-v!zP%<p!ye$!zP%w!zP/!xN/?!xN0?!vp$TfQ!zP%M!s:'!xK1!s`%@!s`0@!s`$UfRO4S8x!xk+@!xk2x!xk+@!xk0!t#/A!t#0A!t#$VfSO4S8y!t#+A!t#2y!t#+A!t~-!yjGB!yj0B!t=$WfTO4S8z!yj'zO1fW!yj6T!yj&{!yj=|!yjA{!yjMA!yj-B!t_$3fWfT!yj&A!yj7!sM%2!sg-!yj$A!yj,}!yj8|O3S8~!yj-}!yj%@p!y#$!yj%~!yj0!x/-C!x/0C!vp$XfU!yj%{!s:'!#B53D!s]0D!s]$YfV!s]%J!s:'!xI+0!s]&E!s]0E!s]$ZfWO4S90g03h`S91!sN%1^Q90O1S92Q1F!s1&3g03j=S94!s6$Q1I!s-$O5O!#>}-]Q13Q92O2!#^~/!t9$!sN&K!$Z`$2EO1Q9!{=$3g03k[S95!#w+%!sE$FO!%CD%!#_\'F!u40!sF$f[fXO4S96O1S97!$8I$!tX%g03l5S98!tR%!sh&G!sh0GO1O2S99f\fYO4S9:O1S9;f1O3Q!s^'!sM&f1O3O3!#W/,!t7-Q1}Q9!$JI+FO1O3f=!w=&9:Q!vp%GQ9;!vh$!t3$<Q94!s1$!vc$!s9$=!vf7!u/+H!u/0H!uq$]fZO4S9>O1S9?!w62H!w66HO1!tP$!sW$@!w>$Q!w91I!w94I!tF0!sF$f^f[O4S9AO1S9B!w9/Q!w42J!sc0J!sc$_f\O4S9CO1S9D!w14J!w1<2p!vm$!vj$I!z\$!tN$EQ9B!vj$!s4$F!vm$!s1$GO5S9HQ1!'%^,0!wj+JO1O3i2P1dpB012P!&O0&Ag03mGg01P]g01XA!t;%9EO2S9IQ9BO2S9JQ9FO2S9KO!$b^+f0!t#/!sz$1S9L!s}+Q9JO1Q!s70I!s71!v|&Q9L!&QT&!w7,!tf$1hN!t\,O1g03nf!s7-6!sK%k\Q!tw&O1g040W!s5+!sG&a2Q!u8&!sG$2D!s5+!sG&_UQ9KQ9G!sG&40!s5+6!{U-H!vi+IO1O3eQ9Af1O6i2Q2_!%:g$Qi2R1!#bA$R!#L?&11!#L?2!sy-!wd,E!#4h096!xe&F!xe$!~H$MQ97!xe$6!|Q&6!#469MO2S9N!|%0F!|%6FO1Q97!{y7G!{y'9<!{Q69?!{%4H!#34B!tg%;O!'Wj$f>!u]'>!u]&HQ9?Q9@!uU$>!uU&>!uU:E!~U2I!uR6!ym$B!uR7J!~M-!}H%O!~,?K!~,0K!~,$`f]O4S9PO1S9Q!v&4K!v&=!u?2D!u?2J!u?6!|R$O!u?7K!u?/P!$j&$!u<;L!u<0L!u<$af^O4O1S9R!u94L!u99!u41Q!x;'0!s>1R!uL2L!uL6M!#7<$!tk%M!tk0M!tk$bf_O4!uW%!un3N!#7V3N!sg0!sF$fcf`O4!v3AO!s]0O!s]$dfa!s]$!v03O!v0:!#ZVL!+0}$9SO2Q1OQ9S!#ZV%!#;>6S!tg0S!tg$hfe!v/'g!#BI$4!t03T!#[+5U!#[++!%844!$HX2L!$H|$9!$mU%9U!sH4!$I_'LO3S9VQ7a!$--&9W!sS&!s/,U!$HNH!s+%d!%D~/9X!%EJ+!$-K&!sF-!sR1Y!#wY36Y!sH1Z!s5/!$,ug!$]f%VO2S9[!$,GJ!#vxf6^Q!$C-j9[!$'mX!s[/S9\!$'n]!#w-%!zY6!#?H%f!#I|%!$''/HO2S9]Q3CQ6iQ3=Q8!%iJ$S9^O!#vO&S9_!si&3!|>$S9`Q9`!$&`Q!%T372W!#dG8!&JH'!'EC$!#dD%!s7'!sK/!#5q,!sQ&!~\1W!~\0!sI$flfi!~\%f:fmp+01b!#drhi2S3_!%UA%Si2T1!$0H$T!sp+!#@K3!t8%!#@|$!#@qC9N!&uC%45!#Js$Q!#K>&!sG'=!#j-%0F9Q1;Q1Cf0Q3of!#Fp$!#QB$H!s`$!%-p+Hf!wG&3S9a!s;'Jf2!s;+bQ!#Wi&f3O!w}'M!#P_-}f4!wu+N!s?/!wP&f5!#6h'!s@'If6!t/+c!s;'Ff7O!%&>$<ffO2!%s_'!t$%RO!&I'<!#Vg0f9Q1\f0fh!#V@5e!#V@$9d!#V@;9e!#V@?9d!#V@<f:!#Ug2SO1fhO!#Ug&RO!#Ug%!&/n$9f!#6N$g!#Uj69eO3S9h!#Uj+9!#:G%Qp+02P!#Uj$9hO!$A6$B0121Q3of9!tP3RO1fg!tP+Q!tP'Q!#=_$!&tw$!%+#%7!s0$Q9f!yz$7<S9if:!sp,TO1fi!s]%0!s]$0!s]+0f0Q9if;!sS,UO1fj!wF$3!#N6&if<!sF,VO1fkO2S9jO2S9kQ10!zl$f!}j$U!t=%4i2U2!%bz%U!sl$!uY$=!uY&9!$Ie&UO1O2S9l!s2%!vx$mQ11Q1CQ9if=!tC,WO1fl!sG%nf0!t8/S9oi2V2T!t;%VQ4!v:%sQ9l!tA$!t%&S9p!vT%9o!sO$Pg048`f<Q9kQ9pQ!tQ%Tp+02Sf;g04:=f<Q9jO2g04;\f<Q9p!u&,Q9jQ9jg04=B!s@334g00H1S9q!uY/g04>dg04??!sV$O2S9rQ16g04@Wf<!&r>$Q9p!#@F&6g04Ao!sQ&!s5%CH!s5&g04Db!s2$!u$,O4!wv$2S9sg04F<g04FW!se,Q9rQ9sO2f;O3O3O5!#Ps%9jO2O7O9Q9mg04H1Q9l!vM'3O6f3f2O6!%MW&Cf1f3!t?/!y1'n!xn+5p+02V!sf%!#~X-F!#4U$\Q1Q!%Ya$9tfnO2S9!+<x%9a!sS-I!#5&'!s;-J!s;3!#5&$1!#5&'Y!#4i61!#4i'!v;%O2O2i2W2H2pB112W!z[&1CQ9n!z{1Q2pg04IOS9vQ3Jf>O1Q9v!uH/Q9if?!z[,YO1fn!wF%wO1Q9uO3S9x!sW-HQ!s?$!#63$y!ue/!s?,!uf/!sU/z!uj+f0!ue>!sY$!uf&S9{!ui/X1c!ub$X!&'t&y!uI$!#78$!tv%!tc-f0!tG&|!s?$!tM,Q3Jf?!w91S9}Q9{O2S9~!t='!#4~%!t8$g04JgS:0!t=?Q2y!s|%GO3S:1!sD$|Q!sv<LCS:2!sv-!u%'!yc+!t$$!sn%!t-%:0!t--3!t$&S:4!t'6M^S:5!t'3Q:2!sg$!xD$:6!to&!sf38jg04O=S:7!sf$8j!tU$!+Rk+Q:5!tU+!tp,:!u&%}!x:/!#7@$!zt2Y1!&'0$YQ7=!te,!tx$\Q9tfmO2S:8!y[/!u?'!um$9!w50!s>,:!vE0!s>,;Q!xc/>!xc+X!xc$:<!z:0!ui%!z9':=O2S:>O2S:?O2S:@!#P&O!+Gw$:AO2S:BQ1OQ:A!$U^$:C!um,C!um+rO2!#<H$>!so3^!#6I$S:D!#Ol/_!#Ol'S:E!#OoEPQ6R!#O?&:F!sE&:F!#O6-S:G!$VJA9Z!%m`79Y!$U8o8EQ5t!$TbL!%>^u!$p&-!%-T$O3S:H!#M7&:I!#O1=!t3@:H!$Ui0:J!#O^5!vFK!$X7$9tO2S:K!vQ/!#N{|!#G?%!#[D$!#NO'2!{'&3O2S:L!#YG,!#NMXa!#NM'S:M!#NP/aO!#IY&a!#NP'S:N!s:,!sN,fvQ:2fGO1f?fwO8!#MpfQ7=Q:9Q:@!~e?:BQ!~@,5!~@%G!~9':DQ!}c5!}+-!$PFE!y3E68!yt+O!$\X~!$\X+!$NH0:P!tD+:O!$NH\S:Q!vH39|Q!#V7'!$Mu44!$Mu45O2Q!$Mj,S:R!zp,G!zfH!z`&S:Sf0Q:MQ!z'9Q:5!z%$EfwO7!z%l:Q:?!z%K2y!z%8:QQ!u0B2y!u0$@!u0p;Q:>!|3L0!u0Z:0!u0$D!u0p<Q:=f:!u2K!#>u'CO!#fE-!~Gg9\!}rC!|v-!#`@$!|vY!#8;3!#88&gO3Q!|?/g!|?O!x$@!vU+G!}\$A!x0k!$n$$O4O4Q:7Q3Of>!#LH+XO1!#E2$TO2S:UO1g04P\f>Q:TO2O6Q:5Q!s<&RM!s<-2!s<'T>!s<-0!s<'Uk!s<,2y!s<'WY!s<,3J!s<'YG!s<+!uW$Wf!%w{$7!#F9+1F!#^2$\Q9tfl!#pq'!sB%H!#^N'!s;-I!s;09b!#Fm+1M!sA%!#ch'!#Pe32!#Pe5!tZ03O1Q!#HZ01H!#_f$!tS3!s;6J!s;3!#`M2X!tb73!tb4!sy'!#_S;f4!#_E1!'Ff$S:V!#_E;:W!#_E?:V!#_E9f6O1O4S:X!#^k6:WO3S:Y!#^k+:X!~m%Wp+02V!#^k$:YO!$Cm1Ff5!xa+o!xa46!xL/c!v}06!v}76!v}+[!v}76!v}<!t<$7!xJ7!s;6J!s;3!tK%7!tK+\!tK77!tK2!xHE8!xH2o!xH&Z!xH=[!xHAZ!xH;:!xH%!'%O7:[O3S:!&q@,:!'%O$2[p+02Z!xH&!'|]21Hf9!vn7:!vn7:!vn7:!vn+_!vn7:!vn:!t4$;!t47;!t47;!t4+`!t47;!t40!wzE<!wz2s!wz&^!wz=_!wzA^!wz;>!wz%`!wz8_O3S:a!wz-`!wz%_p+02!&#=%:a!wz3If=!vW7>!vW7!#VL+c!vW7>!vW8!su$?!su7!#]$+d!su7?!su-!wLE@!wL2w!wL&!$`S<:!$`S@:!$`S:fB!wL%!$_K7:cO3S:!$_K,:!$_K%cp+02b!wL&!$_K3JfA!v@7B!v@+g!v@7B!v@5!s^%C!s^+h!s^7!#CC+!vvED!vv2{!vv&f!vv=g!vvAf!vv;F!vv%h!vv8gO3S:i!vv-h!vv%gp+02f!vv&iO!$O#2fE!v%+j!v%7F!v%,!#oQ'S!#r+2lO1p+01!'HK'2kO!#r/%kO2O2S:jQ11!,??$0!s<$!t=%4Q17g00h5S:kQ1m!#ik$mp+02mO1O3pB!#iA'VQ1CfGQ:j!s_$p+02iO4Q34Q!s_$!tQ&!#c:%WfIfHfEO7Q17!sF%fI!t#+k!uZ$!u@+T!u@3m!u@%C!u@+l!u@'!#qX$:l!u@&I!u@%l!s{%4!t:,!u;,n!vn&g0000S:mQ1b!#B_$bp+02oO1O3i2Z4ET2s!ua$Z!ug3HQ:l!vM2!t3%Q3ofU!u13n!u1%D!u1+m!u1'mO2O2!vz1!vZ$m!tY&n!vZ+Z!v`&JfIfFf0O8!tA$!u0$J!u0+l!vb'!yW$!sg&!s3$!#cz%g04[1S:n!'07$!s=$O!#IY+JO1O2S:o!%Wh0g04\NS:p!sZ'OQ1\Q!s5%Q:oO2Q1aO!#jU-!#l_&!'Vr+KQ1GQ:n!ta&o!#sv'!$8e%ZO2S:q!sP-p!sP/S:r!tD,r!#hv$!t?11!#fiL3!%>Q$:s!sy%:s!ua1!ts+33!ts/!uA$!tt$t!tt5!sQ%S:u!tt,uQ!%F@$!tu,+02T!tY34!$8>43!%[L$:v!$8A:!%?#5xQ9T!#gS'w!#gS&w!%>tC8D!&V277df5Q6X!#gKG!%~+{1WO2Q7PO3S:x!#^_'y!#]j:8!%|gA:x!#fG1z!%|ji!#hE$tO2S:{!$729!s}V!%A'-5t!%pn$:|Q:{O3Q5pg04]kS:}Q!#g{'1TO2S:~g04^NS;0!,Jo$3S;1!t[g!%}0%!%=m&S;2!suC7V!sH,!%SJ<~!v6VkQ5pQ!up%:~Q;0Q1!#rx$;!#n=+!s}9;2!w8G5tQ7k!w&$Q!vZ+!s$%S;4!%Tqb!s+$!#ky=3Q9_Q9`!#3H%1\f3f2!%3w&aO!$xo&4O2S;5Q;5!#45'f5O2S;6Q16Q!#4K$7q!sj%!%lO'!#6&,1!$<,4!#ljHL!#[u1!#lp,37!$<?73!%?j'3!#PY%!$<?'3!%44'3!%?X1!sQ&!#6X'!t%%!#7:'!s5$p!+2O%2Bp!#T]&Xf2!%?VE!&iq/[!&$#$!x%%[i2\!s6%!#n9$\i2]!s6%!$=;$]i2^7!&j9$!#]e$^!#Bc+!$\L$2O6Q1MfIO1f3O6g04^lS;7fIO1eQ!s-%g04`B!w`$I!#=F$QQ1VO1S;8O2g04`\S;9fJ!~&$!#:lM!#9q$;:!#9<$;:!#:l%!t4$OO1Q;8!#9r$!%n+&:v!#9f1!%mu+!zS3!%Af2!#d4D!#o$D!#d4,!%JjCp!#54%;8O2!#v%\!}$:9|Q:RQ1Of2!vA%!#dYN!{b/!%[#83!%[#'38!{b3!%Zd'!s0%IfSO1fEp+01O!#e-U[!zn%!zd%!zY%O3g04b2fJ!z2$cNfKf!#D7$p+02mfIf9f0f1O8Q1Cg04e7S;;fKO1Q3nfM!|l$!sP&O4!$'{&8Q19!#M^-p!+K4$GO2S;<!#Ma8S;=!#N:%8Q;<!#MK6S;>!#M@'3NfL!tP%N!tP%o!#F8$4S;?Q1E!sF&O1S;@O2Q;!x<+!tj3f0!#O?9!tY&f0!tX7O3f!$?D$8Q3lO2S;A!s4'mO2n01!&`A$!sQ$!w$$2Q7=Q;?Q;@f0g04fYfNO!$1o&:mQ1b!u?&O1Q1bf!$Eu%!#VN%g04hGS;B!sI,;B!sI5idS;C!sI-C!sI2Q20!sD,20!sD09qQ1d!tP-d!sb1!%zv%1nQ1m!sL+S;D!s:'!,d~%!sV4lQ!sJ%l!sJ63g04kDS;E!sJ%;E!sJ:lcS;F!sJ&F!sJ:n@S;G!sJ&G!sJ:o`S;H!}c%g051;S;IQ29!uD-JO1Q!s:$!sd4Q13!s_+2XS;KQ!sS%K!sS4g0547S;Lg055PS;M!sO&M!s|5!sJ$6oS;N!sJ&N!tH7g058KS;O!sJ&O!sJ:9jS;P!sJ&P!t::;IS;Q!sJ&Q!sJ:<fS;R!sJ&R!t::>DS;S!sJ&S!sJ:?cS;T!sJ&T!sJ:AAS;U!sJ&U!sJ0!zk%8!sB%!+^U$!sB&!#?z&!s$E!t8&!|h+!,lC%!,kJ$!xH-!|c%!sD%;B!sD4C!sD-C!sD3!|^%!sD%20!sD0!|^+!tF&d!sb1!|^3!sL$S;V!|^+O!vN1!|^-V!|^+!sJ23Q;E!sE%!|Y%!sE5F!sE&F!sE9G!sE&G!sE9!|J&Q!|E+!u'&W!|E+!sZ4!|E'Q;KQ!sN%K!sN5;LQ;M!sE&M!sE9N!sE&N!t48;O!sE&O!sE9P!sE&P!t'9Q!sE&Q!sE9R!sE&R!t'9S!sE&S!sE9T!sE&T!sE9U!sE&U!sE0!{f+W!{f+!sB&!{^E!s$%!#;E%!|D$!#aQ$!{o+!,se%b!s/$!tZ/!{o$RO!{o&R!sD2C!sD-C!sD3!{o%!sD%20!sD0!{o+!sD%!,sk%!sb+!{o3!$jM$;X!{o+R!vR1!{o-X!{o+R!vv4E!sE%!{o%!sE5F!sE&F!sE9G!sE&G!sE9!{o4!u'&Y!{o+!sZ4!{o0Y!{o+!sN1!{o&Y!{o+!sE5N!sE&N!t48;O!sE&O!sE9P!sE&P!t'9Q!sE&Q!sE9R!sE&R!t'9S!sE&S!sE9T!sE&T!sE9U!sE&U!sE0!{o+Y!{o+!sB&!{iE!s$%Q2p!#ct%SO1!s0$5f0O!':O$PS;Z!sF+!#_+%Q;Z!#Lg%!sX$!&eQ$!|F$!'-M$;[f1O6Q15Q;[O1Q1vQ;;fR!#E\$TO1!sl$p+034f6!&|z'!xp%w!sP&O!,k\4!s@-!,`$7!sF+O2!sH3y!sb-c!|x&T!tx%\O1S;]!sv6{!sv/!sH2|!sv-jQ;!,kB11}!sE-h!sE5~!sE,!~q%T!xW321Q1M!sL+S;^O!+y^+!u2-_!s^31LQ!sR$22Q;_!sA2[!sA&3!sA424!t~-s!t~425!t~-6!sE57!sE-8!~J&!to&!&}~1!sN,:Q2;Q;!,`{%!zX@!y12!yv$!y18!s@&!y1<SO!y1=!sb&!y1'U!u4%aO1S;b!y1;!sv'!sH2|!sv-jQ;a!y17!sE&h!sE5~!sE,!y1%UO!y1;!|x&c!y12!u2&!,[84LQ!sR$22Q;d!y15c!y1&d!y17!t~&s!t~4!y1%!t~&6!sE57!sE-!y1'!to&e!y14!sN&!y1%!,WJ%!y/?EQ3N!z#%!#{u+!y:$!$}m%!y:6VO!y:A!sF$!y::!sb&!y:'X!u=%fO1S;g!y:;!sv'!sH2|!sv-jQ;f!y:7!sE&h!sE5~!sE,!y:%!-+<3!y:+!sL$S;h!y:2!u2&!,Rb4LQ!sR$22Q;i!y:5h!y:&i!y:7!t~&s!t~4!y:%!t~&6!sE57!sE-!y:'!to&j!y:4!sN&!y:%jO!y:D!xm1!$z<%!xm<WO!xm=!sb&!xm'Y!tp%kO1S;l!xm;!sv'!sH2|!sv-jQ;k!xm7!sE&h!sE5~!sE,!xm%!-'%4!xm'!sL$S;m!xm2!u2&nO!xm6m!xm&n!xm5m!xm&n!xm7!t~&s!t~4!xm%!t~&6!sE57!sE-!xm'!to&o!xm4!sN&!xm%!#{0$!xm<!#3#%!ya$!#3#+!xv$!'om%!xv<ZO!xv=!'sx%!xv'!$b{$;pO1S;q!xv;!sv'!sH2|!sv-jQ;p!xv7!sE&h!sE5~!sE,!xv%!-&84!xv'!sL$S;r!xv2!u2&!,Hq4LQ!sR$22Q!sC$!xv2r!xv&s!xv7!t~&s!t~4!xv%!t~&6!sE57!sE-!xv'!to&t!xv4!sN&!xv%!,HP%!xv=!xQ7[O!xQ=!'zO%!xQ'!-+8$;uO1S;v!xQ;!sv'!sH2|!sv-jQ;u!xQ7!sE&h!sE5~!sE,!xQ%!-&T4!xQ'!sL$S;w!xQ2!u2&!,Eg4LQ!sR$22Q!sC$!xQ2w!xQ&x!xQ7!t~&s!t~4!xQ%!t~&6!sE57!sE-!xQ'!to&y!xQ4!sN&!xQ%!,Cf%!xO;!~G$!yC$!%Ae1!xZ%!vT%!xZ9!'GK%!xZ'`!t]%zO1S;{!xZ;!$m^%Q!sH2|!sv-jQ;z!xZ7!sE&h!sE5~!sE,!xZ%!-%^4!xZ'!sL$S;|!xZ2!u2&!,B64LQ!sR$22Q!sC$!xZ2|!xZ&}!xZ7!t~&s!t~4!xZ%!t~&6!sE57!sE-!xZ'!to&~!xZ4!sN&!xZ%~O!xZ@!x,1_!x,1a!t0$<0O1S<1!x,;!#ML$2Q!sH2|!sv-jQ<0!x,7!sE&h!sE5~!sE,!x,%a!x,<!-P`$<2!x,2!u2&3!x,6!sR$22Q!sC$!x,1!sA%3!sA4!x,%!t~&s!t~4!x,%!t~&6!sE57!sE-!x,'!to&4!x,4_!x,-!sE$!x,:!}_&!xu$!}_,!x6$!$ng%!x6'!&d0$!x0<bO!~/&!sV'!'}T$<5O!xA6!-/y%jQ!sE4}!sE-h!sE5~!sE,!xA%!-$u4!xA'!sL$S<6!xA2!te&7O!xA66!xA&7!xA56!xA&7!xA7!t~&s!t~4!xA%!t~&6!sE57!sE-!xA'!to&8!xA4!sN&!xA%8O!xA>!wf7c!wf3e!t6%9!wf7c!wf+9!wf7c!wf+9!wf7c!wf-e!wf<!sL$S<:!wf2!te&;!wf7:!wf&;!wf5:!wf&;!wf7c!wf+9!wf7c!wf+9!wf7c!wf1!to&<!wf4c!wf/<!wf;!}#&!xT$!#;`2!wo$e!wo3!-&2$!wl6!--c%j!sN&!'`P$<=!wx7!sQ&hQ!sE4~!sE,!wx%!-$+4!wx'!-_E$<>!wx2!tF&?O!wx6>!wx&?!wx5>!wx&?!wx7!t~&s!t~4!wx%!t~&6!sE57!sE-!wx'!to&@!wx4!sN&!wx%!,Td%!|^@!w=$g!w=1i!t+%A!w=7g!w=+A!w=7g!w=-i!w=<!sL$S<B!w=2!tF&C!w=7B!w=&C!w=5B!w=&C!w=7g!w=+A!w=7g!w=+A!w=7g!w=1!to&D!w=4g!w=/D!w=9!|5&!x%$!|5,!wF$i!wF1!-$z$!wC6!-,Y%h!sN&l!t]%E!wO7!-,9%0!sN+!wO8!sL$S<F!wO2!t#&GO!wO6F!wO&G!wO5F!wO&G!wO7!u2&sQ!t~3!wO%!t~&6!sE57!sE-!wO'!to&H!wO4!sN&!wO%!,Qb%!{d>!vt$k!vt1m!t&%I!vt7k!vt-m!vt<!sL$S<J!vt2!t#&K!vt7J!vt&K!vt5J!vt&K!vt7k!vt+I!vt7k!vt+I!vt7k!vt1!to&L!vt4k!vt/L!vt7!{C&!w^$!{C,!v}$m!v}1!#YF$!vz6n!vz-p!vz<!sL$S<M!vz2!sW$S<N!vz7M!vz&N!vz5M!vz&N!vz7!&P'%s!u/&!t1&O!w-7n!w-+O!w-7n!w-1!sp&P!w-4n!w-/P!w-9!vS1o!vS-q!vS<!$Y:$<Q!vS2!sW$S<R!vS7Q!vS&R!vS5Q!vS&R!vS7o!vS1!t1&S!vS7o!vS+S!vS7o!vS1!sp&T!vS4o!vS/T!vS5!zY&!w;$!zY,!v\$q!v\-s!v\<r!tH%U!v\2t!s=%V!v\7U!v\&V!v\5U!v\&V!v\7r!v\1!t1&W!v\7r!v\+W!v\7r!v\1!sp&X!v\4r!v\/X!v\7!v-4!vH$S<Y!v-2u!s=%Z!v-7Y!v-&Z!v-5Y!v-&Z!v-7s!v-1!t1&[!v-7s!v-+[!v-7s!v-1!sp&\!v-4s!v-/\!v-3!yb&!vl$!yb+!v7+!,W^%!v40w!s:%!v14!sX%v!tU%]!v=%!sX%x!s:%^!vI5]!vI&^!vI7v!vI1!sl&_!vI7v!vI+_!vI7v!vI1!sp&!#|S4v!vI/!#|S3!ud6!v&$S<a!ud/y!s:%b!ud5a!ud&b!ud7w!ud1!sl&c!ud7w!ud+c!ud7w!ud1!sp&d!ud4w!ud/d!ud1!y,&!vH$!#3i+!um'!,~W%!uj,!,|q6[!sS&z!sS'3!sS&|!sS5!uy%z!uy1!,_`$<e!uy7z!uy+e!uy7z!uy1!sp&f!uy4z!uy/f!uy3!uA4{!uA3}!uA;{!uA1!sN$S<g!uA7{!uA+g!uA7{!uA1!sp&h!uA4{!uA/h!uA/!x:&!u{$!x:,!uJ'}!uJ2p!,{c'!uM6~!uM0p!,z,&S<i!uP7~!uP+i!uP7~!uP0!ss-!#z]4~!uS/!#z]/Q2p!$w:'3cO1!s3$KQ1GQ22!$r9$pB0!,1Z,!$[i&!{V$!s8$!%hQ$!$p|N!#Qb%kO2Q1OQ<k!&]C,!sK,!#P:$2p+03J!sB3!u8%!$]J0!#Fv%!$]JE!$oO%Of1Q!'n<q!$nK<7RQ!$mvM!$jK,!&tx^!v#36@Q6lQ!&sRN!$]o1!#I/%!$]o2mO!$]o&!'xD%!$]o+!sA$!sK,L!so/p+02Df2!$]whQ!-,p&3c!t&'SO6!-'G+fgO!zF'!--B'!-%~$2g05B`p+01Cf!+1\&!sN,!|h&C!zq%lO1S<m!#52/\Q23Q!s?%nQ!sB%!s9$!t1%!s^&o!tC,!#Wr$2O3Q1KQ<oQ<n!#6,,!tF4!-%l$<pO1S<q!tF6!s?$rQ!sB%\Q2d!t7,D!t7/2dQ<r!#4{+!tW+f0!tC6!-#f&!t=4!sH+G!te%sO1S<tQ22Q<s!sV%!uq-!sJ&u!t`,G!uq0uQ<t!#8v1!t31H!sg%vO1S<w!t3$v!t34!sJ&x!t3,H!t30xQ<w!uk/GO!#7k/!t?1J!ss%y!#=0$<y!t<4!sG$!t9,J!w$0!sK'KO!#8]2K!vn+42!#6k'1L!#6k%!tX7!/G,$<zO1S<{!t[$z!t[,f0!tS$!#7D$!+'D'!%+\%3mO1fqO!vq:!$d_$<!#w<%<|!uX3!~@&!|Z+m!uX+!u0/M!#8u'!t['!t1-N!t1%}O1S<~!#94&!tl+nO1fr!}@%!tB+!#RB$<{O2!%m#+1J!ww&!u$$!%8V';7!s=/S=0g05DL!sZ'LQ1M!sF/!s_&O1S=1Q;9!sA&MO1Q1QQ2{O1S=!$uW'S=3!&Mq%3!&V4$!wf$13Q9|!u9&yQ1JQ;;!t++g05De!s4'6Q7=Q=0Q=!&+['!#~F%!sG'2S=!&L;$!%,&,3J!ta,O1S=!&,v%6Q!%-u1=5O1S=6O2S=7!$xY%=6!%-q7S=8!%05+!s2+22Q<}O!%rg'oQ!$xe'!sv-!$xf40!,XI+<~!u20!#33-OO!#33,!%/0%o!$yc%0!s{:!#>iK4!+-_$=9O2Q1OQ=9!%0g1!tW/!$E-$=:!tZ2!sN%3Q=:O1S=;O!%0]&=;!%0]53V!tO36O!#?Q34!'NV$=<!%0]=!s%/!%0i2!'dO&!'c_+!&Aw&7`O3S==!%1:+!s/%9VQ7|O3S=>!&Aj'6UO2S=?!'ev;7u!u+$!'J++S!s]-@!s]&!s/,?!&BsM6Vf9!%2@,!'J=080!sC09!sC'cQ13f9O2!sD/!'dd57c!sY28!sY3!sF,!sL-7!sL1!'<<-!%tEd!'zB&6!,%&$=A!%-y/!%/m_:|!%r%+=A!%2X&|O2S=B!%uTK!%0$-!#F@dI!'=3~!'=3;!'c48;O6!'c[F<O6O7Q!%vF7!wZV!&F~$=A!xNh{!sr$B!srg!y3%7eO2S=C!%8ex9[!%8]$=C!%4^1!%8:e!&L~4!%5T-!%5\eMi2_4__x7!s4$_i2`4__x!s`%`i2a4__x!sh%!&,T$!%64?!s%0Kf8f1O!&TD'\f2!s5%\f9f8O2O3Q8WQ!'|P48f9O2S=D!'Oc4<!%tU4=!'CL$=D!'cW9<O3S=EQ=E!s8&:!$>S%!%7~&:f9O2!+Qi$!%7~+;!#;q,f9!#;\3f!%2?%1\!su%!%7|O!%8<Z!'d<$_!s+$`!s+$a!#Q#<4!''$%!#Q#149!#Q#&!sG$!#Q#%!#D~&4!%0M$!#FB&!s5&!sU+!si/!#C&+!so'[!tG1L!s50!#Fe-!$QY$=!#{B%=FO1f9f:f@p+02Pp+02dp+02hp+03Dp+03Yp+03ZOD!#RJC1!#RJE!#\k&!#G0,GO1f=O6Q1LQ!s2$AO6Q=4ftO6!$E%-!#GA+2g05FKS=H!#F@+=0eQ=1g05H7p+0!uo$1C!#C2M!%K+$=IO2S=JQ1OQ=I!%LN$=K!sQ'Fp!-G;$!#BK$W!s=&=<O2S=L!#BB/!w|&!se$M!}[%!'MZ3!#B9,=>!#@j%N!#@a&N!'cgK4!&4C1!s+$9X!&\I2!#A3$W!&[{0O4S=O!&4ek:K!'bI-S=P!#6wC!'UZO!#7ME8!#8A'8QO7Q!+GR0!tR9!'aM,!+GGY!&3@/!s+$!'SE%!xf<!#5[$0Q:LO3S=Q!zK$6Q;5f5!+st$!#75+!&[Y$8IQ!&[N,!+G>N!+rv5!s+$N!#4X1:!#4X'S=R!#4[/:!#4+':!#Do$S!sM&TQ1Kp+02PQ=SO2!s3+3!%Zc%P!s\,!sp/!|Q$V!%F0$Pp+02Np+02QO;!#_+g!~L>=JQ=K!#9h&!~#'!%E1$1Z!~/'=LQ!}e-!}b9!'nX'!&h/+R!#Kd,!&h-&=U!}x8!|}E!|Es8QQ!'k>K!'\2,!%P&FsQ:~!#BJ%!&<h-!|Pg!wK9!|:'!+=|$4!'i=,4Q!,98$!|I37p!|I0!#>n$3!xf-!|X^f0Q=RQ=!%]Z%!{[$!{bX:!{b~!{b/!#;9'!-Z{&!#BI%!-[2'1QQ1WO1S=V!#VO&!{y0!wN,!&2#O!%LqP!%Xl<!%M3B!+GP&!u4$!%WP'!%M5r6Q8WQ1Kf2!t6%!%M=P!yE&!y37I!y3-H!y-%!#mpg!%'o1F!#A}%MO!#bw-!sC&H!sC9!yK&!sC/S=W!yS%=WQ1QQ2tO1S=XO!#|&4!t>'N!t>?N!t>?!#eh$=Y!t>&YQ!t6'!#dB+OO1Q=!+tB1!sc%P!tE?Q!tE?!sC$S=!#x%%=Z!tE,!so5R!so?!%+z$=[!so&[!so&!u4,S!u44!s~'T!s~?!$}g$=\!s~&\!s~'!#hS+H!t/&V!sm-!+[I$F!s@0=!uL$!#H5&!s@-O2O2f!-bC1K!#dH$!sZ7!$vv%!#eS1!#gq-V!#?%$]!sp+Q1G!sq$S=^f0!#g,+_!#g,,_!#I:M>!v2%!,\v%=`!#}1'=^Q1gO2S=ap+03`!s^3!$%$$!#dU0!'Dg%!#dR2!'v1?!#`i31O2!%mg/!s2>!sh5d!saG!#~@~!#~@,65!#~@8!#>dD!+,y'=2O2!+Uy%!+=`'!#7BL!#7<7!'s|1;!#WS42!#WS43!'sy%;!#WS1=a!#7l9!#U38C!|d'!#U30CO!#GV&C!#U3+!s7+!sK,p+02ZO5!#>9g=]f~!#S04!%/+&!#S'$VO1O6!#5o+!sC$f5O6O!+@o$Qi2b2D!}7%b!tQ?012Di2c2D!%?M$c!t}BYi2d3Hne!sS$dO4O4i2e2O!,RM$ei2f2O!,Ri$f!sH$!sN%f!tOEg2!%@v%g!tOEh4Hav!t4%hi2i3_H!yu%ii2j4Eto!#yz$j!so+!&~^9i2k4Ea!sT&k!sTEl3_H!#`]$l!sSEm3_H!&G<$m!sSEn3_H!+^[$n!sSEo3_H!xR%o!sSEp3_H!uW%p!sSEq3_H!yH%q!sSEr3_!,YA%r!sSC!s+$S!sLHQ!sL?!xl%s3Hc!z,%s!sY%i2t2G!tY%t!seCO4!&uV+!&5j<LO1Q;=O4S=b!&5A9;>Q!%_q%4S=c!&5#6=bO3S=d!&5#+=c!&5#$!%fv&Q1EQ=d!#<O$ei2u2H!uL%ui2v4Hfr!{G%vi2w4Hok!s4%wi2x4ET2c!s4$x!s+$Zi2y2Q!z&%yi2z2Q!ya%z!|W21!x25{2Q!y`%{!sRE|2Q!y_%|!w&2!sR6}2Q!y^%}!sRE~2Q!x&%~!sR=i303Fx!uy$3!x7%Wi313EX!s9%!,_r$Ui323ET!s9%!vM%VQ1}f8!%t^$i332TPpB0133i342V!tD$34i352L!s2%5i364Ebs!s4%6i374Est!s4%7i384Hsn!s4%8i394Hpo!s4%!#:u$>i3:2!,f@$3:i3;3t!so&;!']Y2G!#9`$}p!'Js%]O3f]fZ!']Y%GO1O4Q9>fFfBfAf8!&S[$fK!#Pe$34!s+$5!s+$!xc%r!s+$S!x1C!u=%!sLG!}<-!#g'8Yi3<2F!w=$3<!v/%!v#%!t+H>!t+E=4Hsr!{K$3=!s+$3!s+7!~[$3>3BW!w/%!t#F?3SB!zY$3?i3@3SB!s`%@!s`EA5HLAST!tJ$Ai3B4!s4+Bi3C2HL!s2$Ci3D4HLEN!s4$!#j}$!|q%!#@l&5BQ4oO3!%s~+3lQ3!%@#&Cp+01Zp!--$'!#HT$4S=eQ1Ep!-/J&Q;AQ7=Q!s;/p+01Ag05Id!sh7p+01UO5!#5SD!sc$!-{<$=f!#5Q9!-0Y$!sI$!'5y7=fO3S=!'5y,=!&a{$!uD+Q1EQ=!'5y%!#>^$3!%t0%1020101!%XB$212!#5g$2!u&92!->f&!-;\'!-;7$!-7;'W!#CW'S=iO2Q!-;8$!':41!,It%W!'iu-!-L|$S=jQ3S!-;v'=k!#E~%3!,U;&!s{$3EQ=kQ4E!#PX$!-5g:=lO4S=mQ!'jg$=mO1Q=kO2!';N2Q=l!t~$O!-88FW!wn&n!sL-100S=o!x#12qQ3\Q56!&Hv23!-8<3!->a$!-Qa$!ul'p!uREq!#G[%!+5uJ!%L|$=!-Qm&WO1Q=pO3Q=pQ=q!+5{%VO!,L55!sP&2!sn-2!s/%!vh$!-8>4VO4S=s!v>3t!zt8oO3S=u!zt-!-Jz%Up+01T!zt&u!zt&Q3Gg05KFO6Q3Fg05LfO6Q3eg05N!s:$dg05OfO6!$^h'!un+O1S=vfIO6!+^h'!v-'wfQO6!,_i+!s<&xfUO6Q3?Q4EO1g05QFQ4E!#SHL!-=L$S=y!#SH%y!$9h1!-66$OQ5D!s?$O2f|!sh3]!#SR4!,]j&!sq$!#jr=`Q!+uk'!sB3!$8e+wQ!+u9,!#k&7!,q$D!,lAD!,kOD!,&`E!#tv[!+lJ+!,kSF6h!#dKAu!#ki0!+VF[!x'07X!#\V$f1!+h>$Kf5!$&e%6Q;6!s6$!,_l$!yT,86!y-%86!yT&!$&hRf0!{W,!%=k'!s50!~W$`!#So&1`O1fZf^fzf{!'%9U!,hI5!&oO$!$BP&f3O6Q!/E[$SO1!&:P$!/+$&fzO6!$\b%!#4R+!|k$zf4O6Q!/>H$!/@=$!/>o&WO1!%kH$!#:_?3=Q!/={$WO1Q3?Q2wQ!/=q$!s6$!#:0+O1S={O!-Dd6={!#9-'!-o@'!#:=$=Q={g05RZS=|!so,!#;N=!#;<$={Q!sV-S=}!#8z/3F!#;C+}Q={!#8oA~O4S>0!#;C%>0O1Q=}!#;C6~!#;C@!#;03>1!#;06!vo&!//i0SO!/;y&=z!/;h-!-~v$>2!/'0%SO1O2Q2wQ=xQ=wO2S>3!w68>3!ty+!-kI+EQ=v!#?U$>!-Sr%>3Q>2!w5-!#<l<3dQ>!#<l+!s^&S>5Q>3!v{A>6!#<lH=rQ=wQ>5O3Q>5Q>6!#<V8!sI%!#<O=!#<<3>7!#<<6>1O3S>8!#<<+>7!#<<4>8!#<<&!|,8!/Rj$W!/Ei$>9!xY1!/Rj$S!tk&S>:!tT89O3S>;!tT-:!tT6;!#T1&3E3EtmpB213Ei3F3E!-2U$3Fi3G4Cpbs!s4$Gi3H3Cw!s3%Hi3I3EbvpB013IpB!#Z3/!#425!#Lr'p!sLHq!sLCi3J3Eto!tM$J!sSEK3Ea!sS%K!#Ss1!sS6L3Eai!sS$L!sSC!s+$!#[MCi3M3Ebs!sy$M!sSEN3Es!sS%N!tNH!#\Oe!tG%O4Epbl!tH$O!sTEP4Ep!uK&P!sTEQ3Ew!sS%!#^$D3R4Hin!sT%Ri3S4Hwin!s4$Si3T4Hin!ts%Ti3U5Hdo!#ek$3Ui3V3H!vY&Vi3W3H!tn&Wi3X4Hwsz!s4$Xi3Y3Hrb!s3$Yi3Z2Hc!s2$Zi3[5Hroom!s5$[i3\3H!y{&\i3]3H!y[&]i3^3Hs!tb%^i3_3H!{q&_i3`3Hp!sM%`i3a2Hp!s2$ai3b4Hre!u0%bf@f?f>f=f<f;f:f9f8!1,V&!1-+$f0OAi3c6si_reli3d7si_pendi3e!s1$outi3f6si_bivi3g6si_symi3h7si_a!sE$i7si_t!s1$j7si_roomi3k6si_cfgi3l5si_rbi3m6si_wszi3n5si_bsi3o5si_ssi3p7si_donei3q8si_inleni3r!sY$ini3s6!s<$sn4!x:$!xA&A113c13d13e13f13g13h13i13j13k13l13m13n13o13p13q13r13s!xn$Di3t2Hg!vF$ti3u2S!}C%ui3v1!s=%vi3w6pre_!y,&wi3x7pre_out!s7$xi3y1!s1%yi3z1!xu%zo").
Qed.

(* ------------------------------------------------------------------------- *)
(* 6.  The tail                                                              *)
(* ------------------------------------------------------------------------- *)

Theorem pair_tail : forall s t pre_out pre_in g, sti s t pre_out pre_in -> cfg_facts g ->
  bs_of (snd (T6.post_hw s 0 Z_FINISH)) = fst (RD.dst_tail Z_FINISH g t)
  /\ dst_rel (fst (T6.post_hw s 0 Z_FINISH)) (snd (RD.dst_tail Z_FINISH g t)) pre_out pre_in
  /\ post_ok (fst (T6.post_hw s 0 Z_FINISH)).
Proof.
  intros s t pre_out pre_in g Si Hg.
  rewrite T6.post_hw_eq, rt_tail_eq. rewrite fin_nf_s5, fin_eq_s5. cbn [negb andb Z.eqb].
  destruct (pair_t_slide s t pre_out pre_in g Si Hg) as (S4 & H4e & H4s).
  revert S4 H4e.
  destruct (T6.st_slide3 s (wrap32 (DS.ds_window_size s - DS.ds_strstart s))) as [s4 h4].
  cbn [fst snd]. intros S4 H4e.
  rewrite T6.post_slide_eq. subst h4.
  pose proof (si_ss _ _ _ _ S4) as Hss4.
  pose proof (pair_t_fill s4 (fst (rt_t_slide g t)) pre_out pre_in g (snd (rt_t_slide g t)) S4 Hg
                ltac:(lia) ltac:(lia)) as S5'.
  pose proof (pair_hw _ _ _ _ S5') as S6.
  exact (pair_final _ _ _ _ g S6 Hg).
Qed.

