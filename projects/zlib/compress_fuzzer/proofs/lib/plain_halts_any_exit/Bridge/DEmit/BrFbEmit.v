(** * Bridge.DEmit.BrFbEmit — pair D22, the block's bits: S5's [tfb_emit] against
    RT's [rt_emit_bw], one lemma per branch.

    - static: [OvKit.ov_emit_stat] turns S5's [compress_block] (reading its
      symbols from the overlaid [pending_buf]) into [sbs_run] over the
      pristine calls, and [BrCompress.br_cb_body] relates those to RT's
      [compress_block];
    - dynamic: the same with [OvKit.ov_emit_dyn], after the tree header,
      which is [send_all_trees] ([BrFbKit.hX13_sat], [BrSendAll]);
    - stored: [BrStored.br_tr_stored_block].
    Every room condition is S5's own, from [RefDeflSafeE5.emit_facts]: the
    block's final bit position ([EMIT]'s [em_W]), [dyn_ok], [sto_ok]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require DeflateState Trees TreeModel SendModel FlushBlockModel DeflateOverlay
  RefDeflSafeFB RefDeflSafeE1 RefDeflSafeE3 RefDeflSafeE5 RefFlushBlk12 RefFlushBlk13 RefSendTree4 OverlayCoreL
  TreesTab.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields BrBits.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.Risk Require OvKit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.DEmit Require Import DEmitDefs DTreeDefs BrSbs BrSendAll BrStored
  BrCompress BrFbKit BrFbPre.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_BrFbEmit () := KReplay.lz_vm "#%g|I47Corelib4Init9Datatypes6option00!sH<4list!sF/7Numbers7BinNums1Z!sd45Logic2eq00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit6Bridge5DEmit8BrStored3FBM:tfb_branch!t4q9!s+$Defs2DO5ov_X6!t/~6fb_buf!t0~6fb_lenK!x1?2!sD=8positive03!x<tFbEmit4Emit6fe_secI!t1p7BrFbKit2FB8fb_entry!zSv!u=%2E3:tree_phaseC!u?yE52OPI!u7|3TPF!v?|!xV$8em_facts!#3;73and00C:!{sqTreeDefs4trelC!#5A:3sndI!tHj8IRelDefl2RT3TSt!uJs!x~$Pre5rt_tpC!u+uD4d_ts!#4D{TM9!|9$lensC9!u4r6bw_rel!v4vT5ts_bwC56Stdlib6ZArith6BinInt1Z2le!#6e?1!s`>t!sB<3mul!#7FF1!#9;}4nsym!vpuDS;sym_buf_get!wxw9ts_symbuf!t+w:!t+%nex!u3vDS>ds_pending_ou!t1x:!t1,!}?d1Z6ZIface7arr_len!v2~!v2$!xDx!t1%lit_bufsize!}2G2!|&xds_bi_valid!#Gp}8tfb_emit!#Gn~ov_mb!#;KuKit:rt!u5$_bw!#L6<prod00!{Im3arr!#@6qBrSendAll3nbw!#E{|5tp_mb!v$f>DeflateOverlay!xQ&!u-|7tp_lmax!u0f<!u0&State=ds_l_max_code!v6yX6!u+s7L_CODES!w6~tp_d!w6zd!w6o!v61D!v6~!v6$5tp_LD!u-s3LenK!v&stree_id!#DHr!v+3DD!u0|2!u0~tp_B!u0}3!#Q|r!#<<&6ec_lbs!t,{7ec_nsym!#KU<sub!#X+{:emit!#Uw$!|pg!#7%%CoreLBo!s3%_core_proof!t1f?FlushBlockModel!#bu-!#9As!#ac&!t#xlen!#_dyE54EMIT!#B]g!w63!#F;+!t&e=Ref!t,&k137stat_ok!#88r!#J|1I!#J|E0!uSt6sto!uRi!s~026dyn_okC!#`k66eq_ind!#3B{4em_W!|&u4ov!s}h9Send!zr$4BINV!sxp6sbs!x=w8hd_calls!#8\<add!tEf!#V7-get!}&s=ds_bl_tree_dl!t+~_fc!t+s?ds_dyn_l!u4z!t-'d!t-nRefSendTree4>send!v;%safe!{^p7sbs_run!s{f5Trees9!t{+!|ZgC!sQ&!tz$A!s_+block!#9Pu!y@1!zH}d!t-m?Ref!vD'Blk1@!sa+lens!vBv;ds_sym_nex!#k8=pow!#:Ex4FB!#6T,K!$&U@2K!#]e@1!#aK}9sat!#8I%!#aL{T!||%bits!#dmv!#Zw1!t0zd!t0t!yH16hd_satI!#:Rs!s3%_state!$0x{2SM!#7J'!v=x<!t+&_cons!t1y?!#B;$!t0$_inv!vI}!#CM&!#Gd68!#Gd$_r!#;2k>!sW+block!#Hf|hX13!t+|8emit1_eq!#6KA1I4!#8<%9micromega:ZM!s1';!#8Q$!th$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#oX<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#<1=!v>$1!sF<!$@j&2!wG<8B!uI&C!yp@CZ!sT$Checker_soundK!~@72eq01!x>=bool00K!sFA1C!zZ<4f!#T's5BrSbs!#82{!#uh+7nbw_sbs!u5x!#?n&tree!u7{=!u7$!t4y!#5c&!vC$dy!$&Tw!#Jy3!t2~!t2%dl!t2~!#L1+!t2~!t2%!u>m4Risk5OvKit;ov!$%%$dyn!#[;iDeflSafe!#=F&!u'u6cb_al!#V^f!#`02nsym!s}d!u#&7IRelArr7arr!$>E|r!z:xRT8ts_tree!#MguRT4TK_L!|@w9HEAP_SIZE!w4{!#3Tv!v/%D!v/w!$$T'!t&v!#c41!w7wTK_B!y?x8BL!v7~!v7-!#9tx;!t0%coun!$F'w:ts_bl!t,zDS8MAX_BIT!wDx7ds_hea!$QCvT7t!t&{DS8ds_depth!#7uz!t'|:ts_max!#^[z>!{S%!#_f~;!yJ&!$JJx!v@%heap!$KQy!u5+max!u5~p!t,x!$Oa$opt!wC{9t!t,$!wBz=ds_static!yS~!t0$!u7z:ds_match!#Crx!~{%!t,$!$c[c4Spec8Png!$1$$ZBitsOut2BW!$c^l!u2/!#c_2!t1wsend_all!#H<|6set_bwC!wDz<!#W7&bits!#_VH!#`HE4!sIE3!#^m@=!#^m/!vwk!#t'&!$l9&7scan_okK!}Pv!$G]+!#`u73and01!#lR73notI!t`~00!uf~d!$x/r!$l^/5tsiz!#?'w3Len!$sS74True!%$+95False!#ee3!s_/!xQ99!s_$_ind!}&I5!wx~d!$bUl!|n3:bl!$'H'!#~~|!#7+2!#[Ii6BrBits<br!#5x?!#sD:3!xHD5Psatz!#n[=3nat!#6m7!tB;2!tBK6!tBA2!tBN!#sBF!#qYE5!#lC~!$,3o!#lC<!t4$!$'$q!$ng2!$:Ap!u$$!w?p:Br!$70&!$$Y$_pbl!$3h};k_!xPz!t5+8keeps_po!vH~!#v:+!wT~!$,/&!{ozB!#6$&!#71''!t9{8trel_n!#G>e!~3;tr!%,/%!t4o!#<l/!#cJq!u83;!#FZ%!vD~l>!#=v+_!$sts!#7i'!#M|y!t4%!#{}&8hX13_sat!$4o|HDRs!$^Z{3HDR!$[$g!$`b2ov_hdr!$Ggv!%#{x!$9%11!t+~X12!$B/r5cstrm!$`9kD!#}e&17nb_view!x7s9!x7%!#@%h!t$0!%2rp!$SL03PBB!#3Nx9!$$m$!#L`s!z7-6used_L!~Ju9sym_l!$|>w!#vM&!#D7r!$w-'6Len_eq!t/}!%Ml$dl_TL!#R&|O!wI-!t3}:sym_isdist!zc~sed_D!zczd!v@u!xZ9D!xZ~!xZ$!u@v!wL4E!#8CsEND_BLOCK!#G@v!t+-!wC}4ov_WK!$Fe;1t!#W[7!sD,1!#95p!#Ng,:br_cb_body!#_~rE!%&|,syms!$;4r>!$;4%_narrow!#<Px<!%BG+_1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module E3 := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.RefDeflSafeE3.
Module FB13 := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.RefFlushBlk13.

Section Emit.
Variables (s : DS.deflate_state) (t : RD.DSt) (pre_out pre_in : list Z) (last : Z).
Hypothesis Hrel : dst_rel s t pre_out pre_in.
Hypothesis Hem : em_core s.
Hypothesis Hlz : fb_lz t.
Hypothesis Hlast : 0 <= last <= 1.

Local Notation X6 := (DO.ov_X6 s).
Local Notation mb := (DO.ov_mb s).
Local Notation s2 := (snd (rt_tp (RD.d_ts t))).
Local Notation N := (DO.nsym s).

Lemma fe_sec : FB.fb_entry s last.
Proof. exact (fb_entry_of s t pre_out pre_in last Hrel Hem Hlz Hlast). Qed.

(** Facts the three branches share. *)
Lemma em_facts :
  trel X6 s2 /\ TM.tree_lens X6 /\ bw_rel X6 (RT.ts_bw s2)
  /\ (forall i, 0 <= i < 3 * N -> DS.sym_buf_get s i = RT.ts_symbuf s2 i)
  /\ RT.ts_symnext s2 = 3 * N
  /\ DS.ds_pending_out X6 = 0 /\ DS.ds_pending X6 = 0
  /\ arr_len (DS.ds_pending_buf X6) = DS.ds_lit_bufsize s * 4
  /\ 0 <= DS.ds_bi_valid X6 <= 7.
Proof.
  destruct (br_fb_trees s t pre_out pre_in last Hrel Hem Hlz Hlast) as (T6 & _ & L6 & B6 & SB & SN).
  pose proof (E5.X6n s last fe_sec) as (P1 & P2 & P3 & P4 & _ & _ & P7 & _).
  pose proof Hrel as (_ & _ & _ & (Y1 & _ & Y3 & _) & _ & _).
  split; [exact T6|]. split; [exact L6|]. split; [exact B6|].
  split; [intros i Hi; rewrite SB; apply Y3; rewrite (ec_sn _ Hem); exact Hi|].
  split; [rewrite SN, <- Y1; exact (ec_sn _ Hem)|].
  split; [exact P7|]. split; [exact P2|]. split; [rewrite P1; exact (ec_pbl _ Hem)|].
  rewrite P4. exact (ec_biv _ Hem).
Qed.

(* ------------------------------------------------------------------------- *)
(* 1.  Static trees                                                          *)
(* ------------------------------------------------------------------------- *)

Lemma br_emit_stat : forall rbuf sl mbi,
  FBM.tfb_branch X6 (DO.fb_buf s) (DO.fb_len s) = 0 ->
  bw_rel (FBM.tfb_emit 0 X6 mb (DO.fb_buf s) (DO.fb_len s) last) (rt_emit_bw 0 rbuf sl last mbi s2)
  /\ DS.ds_pending_out (FBM.tfb_emit 0 X6 mb (DO.fb_buf s) (DO.fb_len s) last) = 0
  /\ nbw (FBM.tfb_emit 0 X6 mb (DO.fb_buf s) (DO.fb_len s) last) = nbw X6.
Proof.
  intros rbuf sl mbi Hd.
  pose proof fe_sec as FE.
  destruct em_facts as (T6 & L6 & B6 & HS & SN & O6 & P6 & PL6 & V6).
  pose proof (E5.emit_facts s last FE OverlayCoreL.overlay_core_proof) as EF. cbv zeta in EF.
  rewrite Hd in EF. destruct EF as [EM _].
  pose proof (E5.em_W _ _ EM) as HW.
  pose proof (OvKit.ov_emit_stat s last FE) as OV. cbv zeta in OV.
  rewrite tfb_emit_0 in HW |- *. rewrite OV in HW |- *.
  rewrite rt_emit_bw_0, SN.
  pose proof (ec_lbs _ Hem) as Hlbs. pose proof (ec_nsym _ Hem) as RN.
  assert (BY : bw_rel (DT.send_bits X6 (Z.shiftl DS.STATIC_TREES 1 + last) 3)
                      (ZBitsOut.bw_send_bits (Z.shiftl DS.STATIC_TREES 1 + last) 3 (RT.ts_bw s2))).
  { apply br_send_bits; [exact B6 | split; [exact O6 | rewrite P6, PL6; lia]]. }
  assert (OY : DS.ds_pending_out (DT.send_bits X6 (Z.shiftl DS.STATIC_TREES 1 + last) 3) = 0)
    by (rewrite (FBM.k_send_bits _ _ _ keeps_po eq_refl); exact O6).
  assert (VY : 0 <= DS.ds_bi_valid (DT.send_bits X6 (Z.shiftl DS.STATIC_TREES 1 + last) 3) <= 16)
    by (apply E1.send_bits_biv; lia).
  assert (LY : arr_len (DS.ds_pending_buf (DT.send_bits X6 (Z.shiftl DS.STATIC_TREES 1 + last) 3))
               = DS.ds_lit_bufsize s * 4) by (rewrite SM.sb_pbl; exact PL6).
  assert (OK : SM.sbs_ok (arr_len (DS.ds_pending_buf (DT.send_bits X6 (Z.shiftl DS.STATIC_TREES 1 + last) 3)))
                 (DT.send_bits X6 (Z.shiftl DS.STATIC_TREES 1 + last) 3)
                 (OvKit.cb_all s DS.static_ltree_fc DS.static_ltree_dl DS.static_dtree_fc DS.static_dtree_dl N)).
  { apply cb_all_ok; [lia | exact VY | | | |].
    - intros j _. pose proof (TreesTab.static_ltree_dl_bound (DO.sym_lcode s j)). lia.
    - intros j _ _. pose proof (TreesTab.static_dtree_dl_bound (DO.sym_dcode s j)). lia.
    - pose proof (TreesTab.static_ltree_dl_bound DS.END_BLOCK). lia.
    - rewrite LY. lia. }
  destruct (br_cb_body _ _ s _ _ _ _ RT.static_ltree RT.static_dtree (RT.ts_symbuf s2) N BY OY ltac:(lia) HS
              (ec_syms _ Hem) (proj1 static_ltree_rel) (proj2 static_ltree_rel)
              (proj1 static_dtree_rel) (proj2 static_dtree_rel) OK) as (R1 & R2 & _).
  split; [exact R1|]. split; [exact R2|].
  rewrite nbw_sbs. apply nbw_send_bits.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  Dynamic trees                                                         *)
(* ------------------------------------------------------------------------- *)

Lemma br_emit_dyn : forall rbuf sl,
  FBM.tfb_branch X6 (DO.fb_buf s) (DO.fb_len s) = 1 ->
  bw_rel (FBM.tfb_emit 1 X6 mb (DO.fb_buf s) (DO.fb_len s) last) (rt_emit_bw 1 rbuf sl last mb s2)
  /\ DS.ds_pending_out (FBM.tfb_emit 1 X6 mb (DO.fb_buf s) (DO.fb_len s) last) = 0
  /\ nbw (FBM.tfb_emit 1 X6 mb (DO.fb_buf s) (DO.fb_len s) last) = nbw X6.
Proof.
  ltac2:(KReplay.run1z (kr_t_BrFbEmit ()) [] "#&VNp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000g000RS10g0012S11O1O1Q11g001PS12!s1&jg003PS13p,1sO1g0051S14!s4+6SS15!s4%O3S16g0085S17g008SS18O1O3g0098g00:[p,1sp,4lastO2g00<?p,1sg00=d!sA-f0O3!sE$?@!t6+@`g00BES19g00B`Q!t_-D=!tz%DZg00F4g00GPp,1tO1!tb%:O2S1;Q!s`$Hi!s`+O1S1<!s<%JNS1=!sy/KfQ1:O1S1>O2S1?Q19Q11!sR%M@S1@g00M\S1Af0O2S1Bg00N:S1Cf0g00NVS1DQ!ux$O3S1EQ!u{$1S1Fg00OXS1G!tN&2S1HO2O2Q!w3'Q8p,1sf1!ur$RXS1IQ1:f1O2O3pB1000i201ipB1120S1J!td$!sa&T6!u#&KQ1HO3S1L!sD/UUS1M!uo0NQ1AO3S1O!sM/W8!sJ0P!sJ&Q!sJ/XWS1R!s1%YiS1S!sX-O2S1TQ1Dg00[LS1U!s>%!v$%\oS1VQ1V!v'+WO1S1XO2S1YO3S1Z!t2$@Q1Ag00]T!tV0[O2!sA$[Q17Q1EQ!vq-\O1S1]O2O2S1^O2S1_O2S1`O2S1aO2S1bO2S1cO2S1dO2S1eO2!t6$;Q1e!s/$=g00_4!s~$8O1!xp/`XS1f!u8'!{U&Q!{P'!{%'6S1gg00b9S1h!sk'f6f5!sF&Q!sh,:O6!tJ&2!y`$MQ1gO1!w#$Q12g00cZS1iQ!s%:g00d:S1jQ1jO2!s'$S1k!s3,!s8&l!s82!st:1Q1!wq$m!s-&n!s-$!s',S1o!s3,O2S1pg00eHS1q!u&&q!wd0rO3O2S1sO2f0!vx-<Q1d!w%%Q1gQ!v=-:f9!v=<!sk&!sb+?Q1c!sk8>f=!skC!sb+JQ1b!sk8BfA!skC!sb+LQ1a!sk8FfE!skC!sb+OQ1`!sk8JfI!skC!sb+QQ1_!sk8NfM!skC!sb+ZQ1^!sk8RfQ!skCZQ1^g00fdp,1sfQO!{=%@!si$!~>,tg00hDS1u!y@&!}y%!s4&!sR'EQ!~f%v!sZ%wO2O2g00i\!t%$R!t%,Ag00k>S1xg00l\S1y!z>,zO2S1{Q1CQ1zg00n4!sk&oL!sk$S!sk010nS1|Q!sf/}O2S1~!sf$}g012L!sf%13!uV%T!{o$!si$BQ1@f0Q1z!#7[$!s{,5DS20!s{+g016XS21f1O3S2!sQ$@Q22!#4k&\O1S23O1S2!tx$!#8#$!#7z%25g0182!tG$U!tG5}!tG0Q!tB19RS26!tB%7!tB&7Q!t278g01:l!t2$V!t20Cf0!ts'vO1S29O1S2:!~b$2;!tE;<L!tB%<!tB&<Q!#76%2=!#:R&11x!tJ$1g01=!yk$p,3Hem!yP3!s%;WO1S2>O1S2?O1S2@O1!s$,S2AO1S2BQ!#9e&!z#&U!z#1!s%'2A!s_,CO1O2S2D!x\$?E!tf7AQ!#=C,2E!s:$G!uq+@eS2F!t918O!#62$2G!s|$ABp!#@d,Zg01BfO4g01DI!vb/EgS2H!s4+G@S2I!tD&3!#?]&1HYS2Jp,1sg01J9S2Kf!wM,!|f,!sm'Q!sh'!#:H'!xX$p-0f0g01KUQ1Dg01LnS2L!sj'XO2S2!#3I+!|1'3g01NM!s`'O2Q2M!tG,!t><5S2NQ2Ng01PJQ!s|5!u$+O4S2Oi221pi232p0n0112200031012!s'%00Q2Ni241d!sD$4000300111221012!w6$PpB2124g01QbS2Q!vU$6Q11Q2Pi251zpB0125!{G&8O1f\O6Q19Q!vr%Q2K!s?'!vsPS2RO2S2SQ2O!yK%!s1$!#6W7`f_!#6WA!sb$g01R>!ta%Rf!xn$@g01S\S2TQ2RO1Q2FQ1DQ17Q2@O1S2UQ!x/'O2!s<$!|1$VO2S2W!ta$g01U3!wz/O2S2X!s?%VES2Y!sB/g01WYS2Z!wu=3S2[O3S2\!u[$9Q1{Q1Cg01Y3S2]Q1z!{l,!#3Q&V!#C9&!s%$2>!}r/^!s,%_!|B%`!sz'~Q1CQ2]Q1}!su7!#6;$a!sa%b!sa%c!sa'1Q!#4Y,g01YPS2dQ11g01Zb!#8F,!#4c$eO2S2f!t<$eQ2V!#6&2!#5r729!u4$!tE$g!xb$!sg'!#3r$2C!th%h!st3O2S2i!ts'g!#6N,!tn&\@!tn4jO2!t&$jQ!su5S2k!tL$5!sy&!tw-!vo%!t05]^S2l!#;C-2m!t6%n!t6&n!t68o!t6$8!t66b!t69_>S2p!t60q!t6%r!t6&r!t68s!zT%`^S2tQ2Mg01b=S2u!#3t,[O2S2vQ21Q1zO4S2w!th$!sS&cRS2xQ!sE+3S2yQ26Q1}O4S2z!t&%deQ2MQ2xQ!sB+3S2{g01fHS2!#>V/2}Q2mg01ghS2~!s?/30Q2q!#3C$!y542^O1S31O2S3!v75Q2}!u|$33!u|%33!u|6!s}9aO1S34O2S35!s}530!s}%6!s}&6!s}9g01iHQ2{Q!uP$Q!u=%!yS%!|=,j!y5037!wv&]Q37Q1FO2g01lHS38Q1t!{u'3!{u'!th0L!sn09!ti&9Q!sa%2U!sW%!s$,S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3E!tC$!#6l2efd!#6l?1Q2XQ!sb%2\Q3D!sk8ifh!#7YB!sb'2`Q3C!sk8mfl!skC!sb'2cQ3B!sk8qfp!skC!sb'2iQ3A!sk8uft!skC!sb'2kQ3@!sk8yfx!skC!sb'25Q3?!sk8}f|!skC!sb'2oQ3>!sk7p+01Bp+01!#O&B!sh+28Q3=!sq;Fp+01!#O0B!sh+2sQ3<!sq;Jp+01!#O6B!sh+2wQ3;!sq;Np+01!#O<B!sh+2zQ3:!sq;Rp+01!#OBB!sh%2QQ10Q1mO1S3Fg01le!#>N>3GQ3FQ!#?-0f0O3i261lpB0126fYg01nIS3HQ1mg01n!#W+%Q2]Q1X!#B+&2S3IQ1FO4g01oIS3Jg020nS3K!tE,!sG%3S3LQ2]g022SS3!#@h,!#HR,!sF%45S3N!sF;!#QD0!#I0$4S3OO3S3Pg025W!s`+!uv+!um-QO6!ul2Q3PO3Q2QQ3FQ!v4&tQ2MQ!#:a,f0O2S3R!#:`&!v=&6Q3PQ!sw%!sW3Q3PO2S3S!sX'!t,7xQ!sx+3!#;8&!t$&3!t$3xQ!sr+!sR+Q2Qg0274S3Tg028TS3U!tN3VQ3T!si%f0!u304f1Q3UQ3LQ3OO2S3Wg02:6!wx2Q3OO4S3X!tU+3W!uF0TQ!t/-Q2x!t2+!uE1!t:$WQ!sn-2x!sq,!sR+g02;!w^2!tS&f4O6g02=?!tR$!u%$3g02>`S3YQ!us$?>S3Zg02@VS3[!#]}'!|D3O3S3\Q2|Q3\O1Q2l!s-$S3]Q2~!s1&^Q2p!s1&_O5S3`Q3T!}P%f0!}O2\p+01[!}O<!#ah+f0O!#ag$S3a!s;$pQ1q!s;%!#_j$3bO2!vG%!vt&!#LD-!uA&!t/,!#LD<!tz$@Q2T!t'$2W!s|'S3cffQ3`g02B4S3d!v><!u+$!#YI%Q!#@F$!#aK$!#SY$!vd'!#TX$!sZ+w!#>F$ffr!sR$!#Zq%Q!#B,$gQ3ffuQ11g02CVS3hg02D6S3iO1Q10Q3iO1g02DbS3jQ11f!sZ$kg02E@S3lQ11!sE$E^S3mg02FBS3n!s;'FmS3og02GLS3pQ3pg02GlS3qg02HLS3rQ!sQ&Q3oQ!sG$Q!sB$I0S3s!sB;TS3t!tz%J?S3u!x-$tO2S3vg02JbS3wg02KIS3x!sA$8O2S3y!zx$KlS3zO7Q!t&9Q!s}$Q3yQ3wQ!s~&wO2O4Q3zO7S3{O7S3|g02LLS3}Q3pO1Q!u89!t/B!t%%AO2S3~!t:$y!t2'40Q3{O7O8S41g02Ln!sm,qO2S42g02MPS43f0f2g02NBS44g02N\S45g02O<S46O2S47g02O\!t6%f1O3S48O4i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!z^$:!#G_&@Q1tf0!yu$f0!yn'4!#Ff+!y4$4:Q1@f!z5'!#GR,:S4;f0!zV+fyO2i2;7__arith!tF$;n20010!s#$12!s/&!s:7S4<!|v5O6O6!|n%Q3`!|o&Q3Y!~-%Q2xQ2u!}e,!#T:,!}x3O3S4=O2S4>Q21Q1x!#k\-4?O3S4@O1!s|$2Q1pf0Q1rO3!vH$2S4A!t@,4>O1Q!s7,rQ4AQ44!s2%O2Q1qg02P;S4B!tQ,4=O2!|K$QZS4CQ4!#v:+O2O6!sY%S:S4DQ!tk%4?O3!sV$T[S4E!s;/6!tP$DQ4@Q26Q1|!u;0FO3O1Q4E!sD&!s6$6!#5Q'!#6|$1rO3S4GeQ4Gg02VAS4HQ3\!sm+f0O3!#6C&jg02W_S4I!#7@$4JQ4I!t>0KO3S4L!sU/YCS4M!sU&NQ4!#vB/4OO3S4P!sU/ZgS4Q!sU&RQ4Q!sU0SO3S4T!sU/\KS4U!sU&VQ4U!sU0WO3S4X!#8O+3!tV%Q3!tS1YO3S4Z!sJ'N!sJ&N!sJ0[O3S4\O2S4]O2S4^O2S4_O2S4`!#9X$4LQ4!#nW&3`!#:>1_p+01^!#:>E!{4%!#u$%!wi'`!#:=+4aO2f0!t;,4PQ4_!tD;cp+01b!tD;!sq'!sh'4TQ4^!sq;gp+01f!sqC!sh'4XQ4]!sq;kp+01j!sqC!sh'4ZQ4\!sq;op+01n!sqC!sh$3YQ1jQ4KQ1j!st'ZQ3\f0Q3]Q3^Q3_O5S4b!t/123p+022!w~G4b!w~4!s9%!w~$O2i2<1apB012<Q2Q!tZ$J!tZ$@Q2T!sQ%!#>c'<fFQ4KfA!#59+ZQ3\Q4K!tz-!#5J-jQ4O!uN2Q4Kf0!uN,c!uN24!uS%!uNGc!uN5c!uN-!uI1N!uI-c!uI10Q4Of>!uI54O!uI:S!uI5Q4Of0!uI&d!uI25!uN%!uIGd!uI5d!uI<R!uI-d!uI4Sf;!uI84S!uI7W!uI8Q4Sf0O5S4e!uI26!uN%!uIGe!uI5e!uI<V!uI-e!uI4Wf8!uI;4W!uI+g02]op!#qO+!|<+4O4!#JS,Tg02_NS4ff0!#Of4Q3TQ12Q3TQ3Zf0Q2|f1O1Q2l!s,%~!s,%pf1O1O5Q2uf0g02`dS4gp,1s!sU?g02b>S4h!t7&6O2O3i2=1ypB212=i2>2X6!s2$>Q3YQ3TQ2uQ4f!#Qa>4iQ!tF'!#a1+Q!t1,S4jO2S4k!#Kj;28p+027!x<;!#K>33ZQ4i!#bF0S4lQ3cf1Q4kf0!wj+4k!x1'+02!$+l$9g02cUS4mQ4Kg02dmS4ng02fGS4oQ1:g02gdS4pO2S4qO1S4rQ1Ag02i=S4sO4S4tQ19Q4mQ4Og02j[S4uQ!sO%vQ1AQ!sJ%w!sJ'SQ4nQ!s~'l5S4xO2S4yO1S4zQ1AQ2]Q1DQ1tg02mNO2!#V#+S4{O4S4|!so'WQ4uQ!s_%}!t6$!sE$~!sE%g02nj!#=#,!tC-30LS50O2S51!{l$!t@-31fS52!tC053O4S54!s|'33C!s|0uQ!sl'!sO%5!sO+4e!sO-g036EQ1:!t?'g037d!#XR/56!s`+9A!s`1:]!s`+!vj$57!sQ+<9!sQ1=V!sQ28!~V,4Yg03?3S59Q1:Q!x=$5:O3S5;!sJ-[Q!sE&xO2S5<O3S5=!sE+g03@R!uu/!sR%50O2!#Cx+1g03B5!te1CU!te$!sK1E4!sK1FT!sK6H3!sK1IR!sK6K0!sK1L!sK,!sH&N1!sH1OP!sH&!#j+,5>O2S5?O2S5@O2S5AO2S5BO2S5CO2S5DO2S5EO2S5FO2S5GO2S5H!}r%Q4k!}s2:p+029!#71Gk!#71%S5I!#74,k!#74%S5JO2S5K!#@%$tQ!tA%4wQ5G!tJ;>p+02!$6i;!sq'!sh'4|Q5F!sq;Bp+02A!sqC!sh'4~Q5E!sq;Fp+02E!sqC!sh'54Q5D!sq;Jp+02I!sqB!sh+55Q5C!sq;Np+02M!sqC!sh'56Q5B!sq;Rp+02Q!sqC!sh'57Q5A!sq;Vp+02U!sqC!sh'58Q5@!sq;Zp+02Y!sqC!sh'5;Q5?!sq;^p+02]!sqC!sh'5=Q5>!sq;bp+02a!sqC!sh$3Yg03PoS5Lg03RLS5MQ1I!}s$S5NQ1KQ4qQ4yg03SoS5OQ2]Q5:!#6W+!s6$<!#7u-PQ2]!t@-!s?,Qg03URg03Vm!#cC%1>O3S5RQ1:O2S5SO4S5TO5Q5L!uM+f0!t}&i2?1bpB012?Q3Y!~9$H!#Xi&!uv$5MQ5Nf0!t|%Q5TO5!s`&!s[$5Q!$/e$4Y!s[5Q1H!s\'OQ2]!$/u+O2S5UQ5PQ5QQ5SO4!sy:[!syD!tE$!sz,VQ5U!sz;19Q1~Q3e!#9I'Q2FQ5V!se/WO3S5Xp+02=!sR'9Q1{Q3gQ!s=%B!s4&11Q3hQ!#b+-Q3kQ!#ap%!#_sBg03XRg03Y9S5Y!#82$Y\S5Z!sD%!#_3&!td,[O3S5\Q5[O3!#_<%Q42Q!#^p$Q47Q12Q45g03Z?f0f2O2Q46O3dQ48O4S5]!#^Y$!#^M$!#^D$!#^<$S5^!t6$2Q11f0!v&$U!tD,O3!#]s%5_f0Q4YO1!#]`$i2@2H!vp%@i2A2H!#_2$Af!#ni$5`!#]m6i2B2H0!sO$Bi2C1H!s1$C!sZ%!sW7Q5X!yl/g03ZkS5a!#;N'g03\KS5bf0!#]8%5g03]iS5cg03^DS5dQ12g03^]S5eQ5bg03`;S5fO3S5gO1S5h!xG$@Q1AQ4YO2S5!$07$CQ5Vg03aYS5jQ5b!#hB$!$AJ/4YO!$Bk03c:S5k!th+Q5bf1O3S5l!#h}$5l!$AJ65m!#=L$nQ5gQ2QQ!ts$!s+$e!$;?%3dRS5og03dnS5pQ5pi2D1tn0112D!$:-$!vw%E1e!uw$Eg03eKS5qQ5ff0O6Q5pg03egQ5p!w_%r!x-$B!w@%Q5heQ5cQ!um-Q2_O2S5sQ5!$?v&!{f$5ip+02>!{t4!s=$C!{tIm!{t840Q!#hA&40O8Q42Q!zk?!|J$1BQ4:!#eR/5u!w[$f!w$$212;!zY%!zS/!yw7!zJ%!zEEcQ!v0$!v--s!v-9s!v-d!#3;DfFS5v!~}&3!~x$w!#k+&5x!vk+!sn@5\Q!si+!x_%!#ko&!wHC!tC$!$1T%f!#4M/z!sp$!w\/!wY%!sC${!w\up+02=O4O4Q5neO4Q5Wf0O!#RA$CQ!#3',!|a$W!#H<%!#8G-[Q2FQ2]Q4[!u=/|!s3/}O3S5~!xY9~!xY/5^Q!#5x$[!#5x&!ua5S60!zB_~!#;T/!#5\0fmS61!#5\+!zo$dQ12Q5eQ61Q5fO3S62O1S63!#5H,[O2S64!~Y'|Q5jQ61!#5C6[!#5C/Q!#5>-6!$>q$65!#5>$65!#5>666O2O2S67Q62!#5>%61!#5>,Q5pQ5oQ5p!#5/2!uE$EQ!#4}-Q!#4q163eQ5cQ!u>/2bO2S68Q66!#4q-64p+02?!x63!s=%D!x6'tQ!#3Q$[f6!#3Qz!th$!tf-8!tf98!tf/!#3Qv!~a,34O2S69!#?<&!#3ITb!#yC'!#3FG5!wo$z!s^$!#372[f5!w?w!#34+67eO4Q5}!#34961Q5}!$R_&!$AD'52!{;$+02>!t2%Q2=!{w+f!|+$Cf2!sM$!|695ff3O3S6:!|6&:!$In%f1!sj&!wI$;Q1Cf5!sm,!y%+!sv77O3S6!$XN%6<!$Jf&+02F!yb3!sh;;O3S6=!sh&=!sh-K!z5`r!#>#;!$$+K]!yg,!zN-!t#e2VO2S6>!t&+S6?!zpG!#5c,!$\U$Q19Q!#~I&!vU%S6@!{12!w32?O3f=!{A'i2F2H5!t/$Fi2G2H!$3q$G!{#=i2H2H!#8-$!#G^$@!{yBA!|#%!sL?212Ci2I2Hi!sR$I!s+$0g03hK!#\Z,S6AeQ6A!#g]$g03inQ3!sF,!$;c&Q5VQ5|Q5QO4S6B!#g:-5O!sB+Q5SO4S6CO2Q3a!#f|&g03kX!sv,1>!sy%p+02XQ5cQ1OQ1@Q2]Q1PQ1tO2Q1T!zd%L!#Q^&A!s+$@!#Pi%!sI+B0125!sJ'Y!sJ+!sV$tO2S6Df0!#O}5@Q6DQ1YO2S6Ep+02@!#7A3!s=$E!s4%p-0!y{$HQ3ig03m4g03m`S6F!#Kw$nIS6GO2S6Hg03nhg03oTQ11Q6HQ!sI&40=S6IQ6IQ6GO!$LB$3g040\!y~$!}5&O3!}7e!$11E2BO2!$1-/g041H!s]7f3O6S6J!#8|K!#R4$~Q3vO3Q3wg041lS6KQ!#RJ/XO2S6L!#R='!}PCi2J4__p!#Q1$J!wO&!#5B$2Bf0O2f!$8;%6DQ1Df!t/%!#9h0!s+$Jf0Q2D!$e$'!xK$O3!#>;u1Tp+02DO6Q1Pp+02HO6O4O6Q1=g042O!|b4S6MQ5RO2g0440!}$5!#eA'6MO!#eA$Q4HQ6!$'o+!$-D/Q4I!sO%4KO3S6N!s?-M!s?&OO3S6O!s?-Q!s?&SO3S6!$-1+Q4U!s?&WO3S6!$}?+Q3!sq%S6RQ4YO3S6S!s?'N!s?&TQ4[O3S6UO2S6VO2S6WO2S6!xi$Y!#6W$6NQ6Y!#3E$Q6BQ6CO2S6Z!#h>+6BO!#h>%6[O2S6\f0!sZ,6OQ6XQ!s:%!s1$19Q6PQ6W!s:&!s1$19Q6QQ6V!s:&!s1$19Q6SQ6U!s:&!s1$!#3B%!%#_$45VS6]!#5o,!#GO%!#Y0%1Y!#HM&p+02[!s\%Q6]g0475!xI6^O1!xH$8H!sC4!$3t%!tH&Q1S!vZ$O2S6_!t5$!tf'N!tN0A!tN/d!vG$^O1g049k!vW&46Q46g04;RQ47!tD39!tD,!x~&1A!t9,!s+$2tf0g04=2S6`Q6MQ3JQ6M!#8G/aO2S6b!#N1%4!#6Y2!#^{$Y!#_:8^Q!#[|8!|jJ!#[q0Q2tQ1YQ!tY$f0!tX'p+01Z!#P706_f1!$IN$6_Q!u0,!um4Q4D!sE,3S6c!#DW%!uZ:Z!uZ9_!uZv!tg'!~K$!tc;~!zR&!#Qz6`Q!#QOn!tc1!~d$Q61!wJ1[!#HM1!wW22!wW,!w,+!wW/g04>VS6df0Q6MQ6a!{^-1YQ6_f3O6Q6d!sg$!sF%g04@9!zj$RQ1:!zp+fKg04A!$Jo+Q6MfJQ1:p+03<O5g04CE!sC1p+038O4f!{~'!#id%!|E$5VQ5U!#T1'44!s:%O2Q6Rf6O6!sX'[!sX-|!sX6|O2Q6Tf5O!#P2,1!#I7'Q!#:p$5QQ!${i%6ep+02\!#@23!s=$a!#I>_|Q!$IC_~Q3wQ5\!#Pd'!#P\A!#Hr+:!#Is,!#HlF!$H2,Q5z!v?&z!v?&!#Hc1!#pE&p+02g!#U8w!w{,@Q5V!#`0$6f!wk9f!wkd!#a$M3wQ!#a`'!#`uJ!vg$31!ve1Q!#`]v!vM%g04DkO2eg04FGS6g!}Q25bQ5WfNO6Q!sA461Q5}fMO6g04Gk!sC1fLO4f0f2f1O!#}$%g04IR!#:[2h!#?Q%!#j+$!#;Q'h!#?T'j!#=,3hO1O2Q6_O3S6kO2S6l!#@Q%iQ6l!#?0%!s1$19Q6jQ6k!s:&!s1$5cQ6ZQ6[f5f1O4i2K2_!#OA$Ki2L2R!#K`$L!vQ+1!vH$1!vw2Ci2M2R!#G&$M!sR'1!sR6212<i2N2S!s2%Ni2O2S!{g%Oi2P2S!#c?$Pi2Q2OY!s2$Qi2R2L!s2%Ri2S2YD!t6$Si2T2YL!s2$T!xA2!tn6U3_!#s2%U!sSEV3_!#sS%V!upEW3_!#sW%W!sSC!vw%!sL?!v?%X2N!ug%Xi2Y2B!s2%YQ3\g04K!%E?+!#~74!~U'3!~3$!#PC3!s=%E!~JH41!}TB!$V%/p+02K!#4yv!#Kb$9Q1=Q3\!|&&m!|#,!$Rf$!|#$n!{\&mQ6n!sX&!#}?46CO5S6oO2S6pQ5KO2S6qf0!s[%g04LWp!$AR0jO3Q19g04N5S6r!$AX+2MQ3[!$?_>6sg04OTS6t!s9&4S6u!#UR$g04PmS6v!~{'!sH'2!%-\&>O1S6wQ2MO2S6x!uM%!%,L$!$~-%4RI!tJ>!$h-+!sT&Sg!sT@!$ga$!#:F+S6y!vi&uQ6yQ!v?%uQ!uu26s!u0+!sL%!sc%f0!wc$!%Ga4ng04UEO2Q!%GX,lO2Q1oO!sV5k!sG&j!sV11O2O2g04V]S6zQ6!tI$z!$oJ,!$9`&Q2T!sD%2]Q6v!$ok-!w3,O!#nD,6v!sU$S6{!#=O$6{!#_7%!sI+g04X6!sK&|O2Q1CQ6|!$}h&!sQ$O2!#7?/6]!sT&}O2S6~Q2MO3!sq+YP!sC%70!uE$Zk!t|%11Q1@Q70f0!ss+!%$u$6}f!wp$!s3%]!uG-f1O3!%R@&!%$}%6yg04\@Q3\p,1s!$I|-!%<o'!#93+3\O1O2S7!#3B,2E!#J[7!s=%_!#\_0!#enm!#Zf/!#|tD!s+$JS72!#Yi,Bf1O2!#}+1!#YS$S73f0Q2G!ux+p+02^!#YVvf6!t\+!%-B%!%A<'O2S74g04]`p!#3k/3!tC%5!z''!#xI$!%DZ-Q21g04_@S75p!%X4%O3S76!zl%76!#uF%!#Lr%!s_1Q!sZ&!tM$7!#mk+!t7+f!$gU'!sl%S78!u[$5S79f0!%4G&4`\S7:!t#/O2S7;Q77O3S7<g04b4S7=!tH17!#VE$!uM07!#mD%7<!u+/jQ7;!$Sl&!uy-d!#VU$!u9&4!um%>!sg&>!#x5'!$Rb%2mg04c!$wg+O1S7?!tO4!%3W%m!s|'3!s|%@!s|&@!te'19Q!#or$4!x2-!#3:+!sm%4Og04e:S7A!sr$5!sr%B!sr&B!sr&f!~Y&f!wx$Cf7!sx3!#Mw0!t%'Q!s|&9!s|%C!s|&C!un'+02c!}]3!sk<=!sk%D!sk&D!sk-h!#pxu!#J#@[!#f_/!#pIM4!$rP+7EO7S7F!#qPE7E!#K3DS7GQ11Q78Q!#pd-!$#,2:S7H!{z'!vz-AO2!#pg-!sx$G!s+$H!#3VA!#3|ii2Z1X!tK$Z!s+/i2[2Hj!sc$[i2\1!s1%\!u_$4Q!$<Z%4f_!#3[&Q46O3g04h!%O8%!#4P'Bf2!tK$6!#4R>6g04ieS7I!#3v&O3S7J!z-&J!#4R=6Q!sZ&3O2S7KO3Q!#4$+Q!#3{/6O2S7LQ7KO3S7MQ!#3v/6!s=$!#3v4M!tP&M!#3v1L!#3v=I!~+/N!sg&N!#3v3qg04kA!#?g-!#3s9q!sy'!#4q%O!sy&O!#3s,!#3$$5!#3$$5!#3z>Wg04lfS7P!sy$6!sy%!#Z3%7Q!#3z&4!sx&!%?o$f8!#3zGWQ!s|&:!s|%R!s|&R!#35,d!#3zB!sk+>!sk%S!sk&S!sk-i!sb&7GQ!|a/!sa+B!|a~!|aH!|\7]3Hd'!s_$]!|c%!|^%g04nK!|@2?!#E6+!#=f:okS7TO3S7U!v>&U!|217U!{n0;Q!sT%VQ!#<U2T!{]7V!s{&V!#<UM!t-$W!s_&W!#<M4Q!#<=?!sd$X!sd&X!{@/!#:}8g051EO3S7Y!sZ&Y!$$U&7Zp+02]!y~3!s=%b!#:L^!#8~,!$&TH78Q!$&337Yf9!#RJv!z15!#f-%2MQ11Q1@g052cQ3UQ3\!$iM&!#IU6O6S7[O2O1S7\Q1DQ6wf0!x8+!$#L07\Q6xO2S7]!#Ik7!s=%_!w8,!w;5g054C!s>$jQ11f2O2f!s:$aS7^!wF$O4!$82b3wQ5!u~$!#}B%!#>I$UO2Q!%2c%!%jY%2S7_O3Q6>!$Pk+!#bvG!t1%!t'/6wO2!s7&7_Q6LO3!#~OM^4__x!w3%!$QM$1!#H,%FQ1DQ2Uf1O2!#Pn'@f1!wi%Q1Df2!#~\%!#~^5^f0!%]E'Q7\p+01D!#L-E1!zBH!sL-Q6~f4O6O>Q6dQ71Q3\Q7[O3g055?!#Yx$!z54!$Wi%N!z>+fGfF!y|,!#PG$[!#P^8`!z#'2Q!#Na6_!#Navp+02og056cp!%i-,g058CS7`!uQ$rQ1AQ4sQ1AQ31!|?01A!%8&$7a!uL8!s=%!uL'!#4N2!{x&!$YSI!%94$~O!$Xv+!z47Q7af0!vCuS7b!un03!$M{%7c!un9c!unl5w!~O$y!unDc!unw!ub&4sO2eS7dfwO9Q7`!{S$v!y'07bQ7dfs!sE&SQ!$v4$4{!sE$4Q!v]34!$u5'Q34O!$u0,O2S7e!vr9e!vrl69!vr$Z!#6C,vQ69O3!$_p2!w09e!w0|4Q4{!w0$ffo!vi&WQ!$y>&!vi,7ffkO9f0O!$o>&6`!#4H%2S7gQ6oO2S7!$^G$!#g@&7!&+R&S7i!#pA27gO1O2Q71O3S7jO2S7k!#@8$7hQ7k!#cx$!s1%19Q7iQ7j!s:&!s1$5cQ6pQ5Kf!$QZ$IQ5Jf1Q3!%>R'iO1Q4Ap+01`!s6$BQ4iQ4jO2O1Q4CQ4jQ4iO2O6O4!$#v%K!s+$L!#7aA!#mT$!#pmE_2OK!s2$_i2`3_!$C%%`i2a3_!$C&%ai2b3_!$Bi%!$jO$Ui2c4PL1!s:%c!s+$Vi2d4BV!s:&d!s+$W!u%%f7f6f5f4f3!#P%%8i2e5hd_nbi2f4hd_Wi2g5hd_bvi2h!s/$bi2i6hd_pbli2j7hd_pendi2k!s;%bi2l8hd_pristn4!uT%!uY%8112e12f12g12h12i12j12k12l!y|2!v3<m3O!u=&mi2n3R!s3&n!vm+!w;4i2o3B1!#9v$oi2p3Hbl!s3$pi2q3Hsd!s3$qi2r3Hs!s@%rQ5<f1O6Q5:!$%r$Kp+02MO6!$q-1!~7$!%e<8g059b!sJA5O6!x3's2E!#ud$s!ux?!#tV$t2E!#v+$t!sRC!y+%!sLHU!sLHV!sLH!#v=e!u`%u2A!{M%u!sREv2A!xx%v!sREw2A!#C]$w!sREx2A!#y8$x!zZBCi2y2HW!s2$yQ4lf0O6i2z2OV!s9$z!s?'Vf8!$3f%yQ4Rf;!s3,Nf>!s3,JfA!y5&W!vM2!#3\9i2{2D!vM%{!sRE|2D!vM%|!sRE}2D!vM%}!vME~2D!vM%~!vMB<i304N!}N&3!s:%y!%ZL@!&?%<Q!%Z#>4<!s`5O6O6i312HD!tM$1i323ST2!s3$2i333ST1!s3$!tm%2!s2-1i343_H8pB013!w6$32!{WG33!v\D353_H7!sS$5!sS'1!sS<63_H!y8$36!}#H`!syC!s+$a!srHb!srHU!sLH!#3[m31!srH!$'@Byi372DK!sx$7i382EM!s2$8!|:=i392EF!y7$9!s+%i3:2RN!s2$:i3;4Hlbs!s4$;i3<3HB!z8%<i3=3HD!s3%=i3>3HL!s3%>i3?3Hdm!s3$?i3@3Hl!s3%@i3A3Hmb!s3$Ai3B2V!xv%Bi3C3PL!s3%C!~7D3D2P!sR%D!sREE2!#4=$3E!sREF2SN!sR$F!{YEG2HS!sR$G!sREH2B!tR%H!sREI2!u~&I!sREJ2T!sR%J!y/B<i3K2TP!w?$Ki3L2FE!s2$Li3M2Hd!sj$Mi3N2sl!s2$Ni3O4rbuf!s4$Oo").
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  Stored                                                                *)
(* ------------------------------------------------------------------------- *)

Lemma br_emit_sto : forall mbi,
  FBM.tfb_branch X6 (DO.fb_buf s) (DO.fb_len s) = 2 ->
  bw_rel (FBM.tfb_emit 2 X6 mb (DO.fb_buf s) (DO.fb_len s) last)
    (rt_emit_bw 2 (if Z.leb 0 (RD.ls_blockstart (RD.d_ls t))
                   then Some (RD.win_take (RD.ls_window (RD.d_ls t)) (RD.ls_blockstart (RD.d_ls t))
                                (RD.ls_strstart (RD.d_ls t) - RD.ls_blockstart (RD.d_ls t)))
                   else None)
       (RD.ls_strstart (RD.d_ls t) - RD.ls_blockstart (RD.d_ls t)) last mbi s2)
  /\ DS.ds_pending_out (FBM.tfb_emit 2 X6 mb (DO.fb_buf s) (DO.fb_len s) last) = 0
  /\ nbw (FBM.tfb_emit 2 X6 mb (DO.fb_buf s) (DO.fb_len s) last) = nbw X6.
Proof.
  intros mbi Hd.
  pose proof fe_sec as FE.
  pose proof (E3.tree_phase s (E5.OP s last FE)) as TP.
  destruct em_facts as (T6 & L6 & B6 & HS & SN & O6 & P6 & PL6 & V6).
  pose proof (E5.emit_facts s last FE OverlayCoreL.overlay_core_proof) as EF. cbv zeta in EF.
  rewrite Hd in EF. destruct EF as [_ SO].
  pose proof Hrel as (_ & Hl & _).
  unfold lz_rel in Hl. cbv zeta in Hl.
  destruct Hl as (Lw & _ & _ & Rw & _ & _ & _ & _ & Lbs & _ & _ & _ & Lss & _).
  pose proof Hlz as (W1 & W2 & W3 & W4 & W5 & W6 & W7).
  pose proof (E5.X6n s last FE) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pw & _).
  assert (Elen : DO.fb_len s = RD.ls_strstart (RD.d_ls t) - RD.ls_blockstart (RD.d_ls t)).
  { unfold DO.fb_len. rewrite Lss, Lbs. apply wrap64_id. lia. }
  pose proof (E5.branch2_le X6 (DO.fb_buf s) (DO.fb_len s) (E3.tp_opt _ TP) (E3.tp_stat_range _ TP)
                ltac:(rewrite Elen; lia) Hd) as [_ NB].
  assert (Hbs : 0 <= RD.ls_blockstart (RD.d_ls t)).
  { unfold DO.fb_buf in NB. rewrite Lbs in NB.
    destruct (Z.leb_spec 0 (RD.ls_blockstart (RD.d_ls t))); [lia | exfalso; apply NB; reflexivity]. }
  assert (Ebuf : DO.fb_buf s = Some (RD.ls_blockstart (RD.d_ls t))).
  { unfold DO.fb_buf. rewrite Lbs. replace (0 <=? RD.ls_blockstart (RD.d_ls t)) with true by (symmetry; apply Z.leb_le; lia).
    rewrite wrap32_id by lia. reflexivity. }
  rewrite (rt_emit_bw_2 (0 <=? RD.ls_blockstart (RD.d_ls t))) by (apply Z.leb_le; lia).
  rewrite Ebuf, Elen in SO |- *.
  destruct SO as [SO _].
  rewrite tfb_emit_2.
  destruct (br_tr_stored_block X6 s2 (RD.ls_window (RD.d_ls t)) (RD.ls_blockstart (RD.d_ls t))
              (RD.ls_strstart (RD.d_ls t) - RD.ls_blockstart (RD.d_ls t)) last
              B6 O6 Hbs ltac:(lia)
              ltac:(intros i Hi; rewrite Pw; split; [apply Rw | apply W7]; lia)
              ltac:(rewrite PL6; exact SO)) as (R1 & R2 & _ & R4).
  split; [exact R1 | split; [exact R2 | exact R4]].
Qed.

End Emit.

Print Assumptions br_emit_stat.
Print Assumptions br_emit_dyn.
Print Assumptions br_emit_sto.
