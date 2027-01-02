(*         (Part D, FG (C),           ): the gzhead transfer of fb_safe (RefFlushBlk11), the flush block's safety.
   One congruence walk over fb_safe's 16-let body is past the file time limit, so its dynamic branch is restated in
   stages, each a conversion of the original text: fbx7 (the block the flush sends: stored, static or dynamic), fbt2
   (from X6 on: the block type choice, the send, the tail) and fb_then (the tree builds X1 .. X5 and mb, then fbt2);
   fb_safe_eq states fb_safe through them. Each stage is transferred alone. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel ScanModel SendModel CompressModel BuildTreeModel GenBitlenModel
  RefSendTree3 RefSendTree4 RefFlushBlk9 RefFlushBlk11
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdGzkTac ZdGzkBtU ZdGzkFbU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdGzkFbsU () := KReplay.lz_vm "##VhI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z!sD/4Init9Datatypes6option!sH>4bool!sF45Logic2eq00C!uVk5Trees?tr_stored_blockC!v]x:set_gzhead!u6r>compress!u5r!t+%9send_bitsC56Stdlib6ZArith6BinInt1Z3add!sC<6shiftl!vsy<STATIC_TREESK!zO?2!sD=8positive03!sKG1!uAy?static_ltree_fc!t4~!t4+dl!t4~ic_d!uB~!uB,d!uBs!|e&!{_$all_trees!u:y9DYN!z|%!t-y=ds_l_max_code!t2}d!t2~!xZ$ds_dyn!|+~!|+$!t40!|+|!t4&d!uB~!uB,!|++!#<=68eq_ind_rK!#<[:!#5DtGzSw2Dgzsw_!#<g2!#6|+Classes9MorphismsMtrans_co_!u%$v_impl_m!sE&!s`5?Relation!s6&=eq_Tran!#7k$!t8?@reflexive_proper!uxl6ZIface3arr!tO?:respectful!sM?I!tv,!u$0xy!s\?J!sR,eq_dom!sc,!vcE<eq_R!sU+!y/w1>!y/$!#?Z+!uA>?eq!wh&!umE@subr!uC&!uh$!{=yC!u4$!#Bn14!#AP%;setoid_ring>Algebra_syntax8equality!sS86Ncring;eq_not!u:$!#@z?1C5!sD+!s<&6PosDef3Pos!#C4?7pos_sub!t-@3!#D8<mul!sC=sub!sC=opp!vH9!us%_initial4Zops!vD?>!sT$plus!wN$!szG2Zr!x}x0B!x}$!#<q~!t73d!t7~!{G,!#AP~!uI'D!uI+!#>5~!t9;dl!t9~!t9'd!uL~!uL2!#GJc2DU2Zd9ZdGzkFbsU4fbx7".
Local Open Scope Z_scope.

(** the block the flush sends (fb_safe's X7) *)
Definition fbx7 (X6 : deflate_state) (buf : option Z) (len last mb : Z) (sto sta : bool) : deflate_state :=
  if sto then tr_stored_block X6 buf len last
  else if sta
  then (let s := send_bits X6 (Z.shiftl STATIC_TREES 1 + last) 3 in
        compress_block s static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl)
  else (let s := send_bits X6 (Z.shiftl DYN_TREES 1 + last) 3 in
        let s := send_all_trees s (ds_l_max_code s + 1) (ds_d_max_code s + 1) (mb + 1) in
        compress_block s (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s)).

Lemma fbx7_gz : forall X6 g buf len last mb sto sta,
  fbx7 (set_gzhead X6 g) buf len last mb sto sta = set_gzhead (fbx7 X6 buf len last mb sto sta) g.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdGzkFbsU ()) [] "##Rup%1p%2p'2g0000S10g001VS11g0024Q11O1Q1!s%&g002VS12Q!s%$g0036S13Q10!s7$0f0g003PS14g004oS15f8f7O2S16f6f5f4O4!sO&1g006PS17g007nS18Q16g009GS19g009dS1:g00:Dg00;gS1;g00<ES1<O1O2S1=f4O2S1>Q!s?%jQ!s?$1S1?O3g00=OS1@g00?5S1Ag00@[S1Bg00BAS1CO5S1DQ!tH$CgS1EQ!tK$Q19Q!tA$EEQ1;Q!t7'F!t7%GQ1?O3S1HQ!tm$FeS1IQ1HO1!sR,!s@%HIS1J!s@5f3!s{/KO4S1Lg00ImS1MQ1LO1g00KSS1N!s3'M9S1O!s3'N_S1P!s3$O5S1Qi203stan0112000020001i213sto!s;$1!s;'Q15!w_'Q14f8!wK'S1R!wN'Q17Q18f8Q1>!uZ$Q1@Q1AQ1BQ!vH%S!sG$E!sJ&!u~'T!vM$IQ1T!u_2Q1J!s;4!ue$UQ1MQ1UO1Q1N!s-&O!s-&P!s-$O5S1V!uJ1!uC1f7O2O3!yP$PE!z1$5Q14f7f5f4f3O4f6O2S1W!s@$3!uj&5Q1R!s^%i221dpB0122g00PcS1X!sP$WO2Q14Q15f7!sg%Y!sv'g00Q=!t,'f6O5O6!vS$!{U/Q1DQ1Q!u+1!w;0SQ!uK3!u=&0g00RhS1Z!t~+!xY$SbS1[!s3$!w_%Q1Y!vt$=f3O2S1\!wF&]!wm3^!tD$!x9$7Q!sM+_!sM1!uW%`Q!t0$Q1^!sW$5Q1_!s?%a!s{3bQ1`g00TRS1cQ!~v$U?S1dQ!s%,0i233ddlpB1123i243dfc!s3$4S1ei253l!sC&5S1fi263l!sF&6S1gi271s!s4$7S1hg00VSS1i!tj$g!v2'Q1i!t8$f!s7$d!s7,e!s73dQ10!tV%!s@30!s7,!s{%O4S1jO4S1kO4S1lO4S1mO4S1ng00W:S1oQ1hQ!s4$X0S1p!t`'mQ1p!t['l!s2'eQ1k!s2'!tQ/j!s;'!xM/XgS1q!tQ&!s$+3S1r!wQ$]Q1ag00YVS1s!x5'f6O4!w^$@g00[;S1t!s{$@O2!wq$AQ!s7&AO2!x#$B!s7'BO2Q1C!s%$!s7%CO2OCg00[gS1u!te-Q!xV'\TS1vQ!yK1f6O!{`&`!s%$t!s_$`O2Q!|N&`O2O:!{{'^Q1`O3eQ!{<0Q!{7/E!{:-F!{:%w!zk&x!#3Z&xO1S1y!#6/-z!#3`&!sA${!sA/|Q19f2!s8/}O4S1~Q1MQ1~O1S20Q1N!s1&!#3{$!s1$2Q1P!s1&3O5S24!|O'E!|R&!te&25!te&25O1S26!t8-27!te&!sA%8!sA/9Q!tV$2:Q1MQ2:O1S2;Q1N!s1&<Q1O!s1&=Q1P!s1&>!}X&2?!}X&24!}X&2:!s?%@Q2;Q2<Q2=Q2>O5S2AQ2?Q1c!zm%Q!y]&~Q2@!~B'~!uG$5Q2!t%&BQ27Q!tl+C!sP$c!sP$!#={'0i287blcode!}S%8i296d!s6,9S2Di2:6!sI-:S2E!~#&2F!},$0Q2E!}z01Q2Dg00^>!#?,$^k!s-%_SS2G!vX'!tT-1f1f0!s0+2!#>#$`!s<$O2S2H!|]$`RS2I!s9%i2;1yi2<2y'n0112;0003001012<!s'$!sr-2If0f1O2g00a3Q2HO1!sY9i2=1xi2>2x!sz%=!sG,>!s'$pB012;!s+$=S2Jg00aQS2Kg00anS2Lg00bKS2M!u~$1!u$$bhS2NO9O2S2O!v5&!w:$!w/%Q!s;,0!s['!#4b,2PO4S2QO4S2RO4S2SQ1oQ2FQ2SQ!#4S$2EQ2R!s2$1Q2DQ2Q!s2&!t10P!s;'!}X-!#4B13!yL$xQ2BQ!#48$w!#48%S2TQ1zQ27g00cQS2U!t8$!x-,2JQ2KQ2LQ!uk,Q2Ng00d<S2VQ1yQ26!zY$1Q1y!|d$BO1S2W!s=$!zF&!tv$2!y[&1!uv+!sv'O4S2XQ1o!sS02X!ux&1!sN+!uK$!sV$O3S2Y!#3`$Q2BQ2TO7Q1u!sQ/!tO$g00dc!|7&!#5I$!zS'!s-'t!sZ$!~C,ZO@Q1|Q29Q!v#JQ2VQ1{Q28!uz'{Q1J!uz&[!s=$c!uM32Y!#5O$!u0;[Q28g00fL!u0?!tx%}!s%$!u;%}O2O@Q!#8V0!~m$g00h5Q25!#3-'f6O5O5O6S2\Q20Q2;!u2$dQ20Q1MQ2@O1S2]!s=$!u2%d!x-1d!x-0d!x-%^!x-'!sS'2^!x-'d!sN'!x-$d!x-'_!#7v$Q2@Q2\!u|&!sQ,!tO$g00i_!#6%%!u|$21Q2<!t|'1Q1N!t|&`!s=$c!tO32_!#8w$!t2;`Q2<g00kJ!t202Q2=!t2'2Q1O!t2&a!s=$!t28O!t2>aQ2=g00m5!t203Q2>!t2'3Q1P!t2&b!s=$!t28P!t2>bQ2>g00n`!t2-OC!xz3!#9P$vQ2:!#9j-!#>M'2?!sF$tQ10Q2?!#>M'2?!#>M,24Q2?O3ei2?1bn0112?010201!#IP%!s4%00!~A&g010KS2cQ!#HQ&f2f1f0O!#;H$c!#HX'!s<&!u1$3epB0120!s+$1i2@2mb!s2$@i2A4last!s4$Ai2B3len!s3$Bi2C3buf!s3$Ci2D1g!s1$Di2E2X6!s2$Eo").
Qed.
#[export] Hint Rewrite fbx7_gz : gzk.

(** from X6 on (the text of fb_safe's dynamic branch, the trees given) *)
Definition fbt2 (PBL : Z) (ds : deflate_state) (buf : option Z) (len last : Z)
    (s0 X1 X2 X3 X4 X5 : deflate_state) (mcl mcd mb : Z) : Prop :=
  let X6 := set_opt_len X5 (wrap64 (ds_opt_len X5 + 3 * (mb + 1) + 5 + 5 + 4)) in
  let opt_lenb := Z.shiftr (wrap64 (ds_opt_len X6 + 3 + 7)) 3 in
  let static_lenb := Z.shiftr (wrap64 (ds_static_len X6 + 3 + 7)) 3 in
  let opt_lenb0 := if (static_lenb <=? opt_lenb) || (ds_strategy X6 =? Z_FIXED) then static_lenb else opt_lenb in
  let sto := (wrap64 (len + 4) <=? opt_lenb0) && match buf with Some _ => true | None => false end in
  let sta := static_lenb =? opt_lenb0 in
  let X7 := fbx7 X6 buf len last mb sto sta in
  bt_safe s0 TL /\ bt_safe X1 TD
  /\ (0 <= mcl /\ mcl + 1 < 573) /\ (forall i, 0 <= i <= mcl -> 0 <= Len X2 TL i <= 15)
  /\ (forall i, 0 <= i < 573 -> 0 <= arr_get (tree_dl X2 TL) i < 65536)
  /\ (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X2) i < 65536)
  /\ (0 <= mcd /\ mcd + 1 < 61) /\ (forall i, 0 <= i <= mcd -> 0 <= Len X3 TD i <= 15)
  /\ (forall i, 0 <= i < 61 -> 0 <= arr_get (tree_dl X3 TD) i < 65536)
  /\ (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X3) i < 65536)
  /\ bt_safe X4 TB
  /\ (forall k, 0 <= k < 39 -> 0 <= arr_get (tree_dl X5 TB) k < 65536)
  /\ (0 <= ds_opt_len X5 < 2 ^ 64) /\ (0 <= ds_static_len X5 < 2 ^ 64) /\ (0 <= ds_strategy X5 <= 4)
  /\ (if sto then sto_ok PBL ds X6 buf len last
      else if sta then stat_ok PBL X6 last
      else dyn_ok PBL last X6 mb)
  /\ RefFlushBlk11.tail_ok PBL X7 last.

(** the tree builds, then fbt2 *)
Definition fb_then (PBL : Z) (ds : deflate_state) (buf : option Z) (len last : Z) : Prop :=
  let s0 := if cs_data_type (ds_strm ds) =? Z_UNKNOWN
            then set_strm ds (cset_data_type (ds_strm ds) (detect_data_type ds)) else ds in
  let X1 := build_tree s0 TL in
  let X2 := build_tree X1 TD in
  let mcl := ds_l_max_code X2 in
  let X3 := scan_tree X2 TL mcl in
  let mcd := ds_d_max_code X3 in
  let X4 := scan_tree X3 TD mcd in
  let X5 := build_tree X4 TB in
  let mb := build_bl_tree_loop 17 X5 18 in
  fbt2 PBL ds buf len last s0 X1 X2 X3 X4 X5 mcl mcd mb.

Lemma fb_safe_eq : forall ds buf len last,
  fb_safe ds buf len last <->
  (let PBL := arr_len (ds_pending_buf ds) in
   0 <= ds_level ds < 100 /\ - 2 ^ 31 <= cs_data_type (ds_strm ds) < 2 ^ 31 /\ 0 < PBL
   /\ cs_data_type (ds_strm (tr_flush_block ds buf len last))
        = (if (0 <? ds_level ds) && (cs_data_type (ds_strm ds) =? Z_UNKNOWN) then detect_data_type ds
           else cs_data_type (ds_strm ds))
   /\ if 0 <? ds_level ds then
        (cs_data_type (ds_strm ds) = Z_UNKNOWN -> forall k, 0 <= k < 573 -> 0 <= arr_get (ds_dyn_ltree_fc ds) k < 65536)
        /\ fb_then PBL ds buf len last
      else
        match buf with
        | Some _ => sto_ok PBL ds ds buf len last /\ RefFlushBlk11.tail_ok PBL (tr_stored_block ds buf len last) last
        | None => stat_ok PBL ds last
                  /\ RefFlushBlk11.tail_ok PBL (compress_block (send_bits ds (Z.shiftl STATIC_TREES 1 + last) 3)
                                                 static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl) last
        end).
Proof. intros. split; intros H; exact H. Qed.

Lemma fbt2_gz : forall PBL ds buf len last s0 X1 X2 X3 X4 X5 mcl mcd mb g,
  fbt2 PBL (set_gzhead ds g) buf len last (set_gzhead s0 g) (set_gzhead X1 g) (set_gzhead X2 g) (set_gzhead X3 g)
       (set_gzhead X4 g) (set_gzhead X5 g) mcl mcd mb
  <-> fbt2 PBL ds buf len last s0 X1 X2 X3 X4 X5 mcl mcd mb.
Proof. intros. cbv beta delta [fbt2]. gzkf g. Qed.
#[export] Hint Rewrite fbt2_gz : gzk.

Lemma fb_then_gz : forall PBL ds buf len last g,
  fb_then PBL (set_gzhead ds g) buf len last <-> fb_then PBL ds buf len last.
Proof. intros. cbv beta delta [fb_then]. gzkf g. Qed.
#[export] Hint Rewrite fb_then_gz : gzk.

Lemma fb_safe_gz : forall ds g buf len last, fb_safe (set_gzhead ds g) buf len last <-> fb_safe ds buf len last.
Proof. intros. rewrite !fb_safe_eq. gzkf g. Qed.
