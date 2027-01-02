(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefFlushBlk13.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflFast1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflStored1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflStored4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflStored2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflStored3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflStored5.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflStored6 () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<cs_avail_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bi_validK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z3ltbI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_block_startC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;cs_avail_inC47Corelib4Init9Datatypes4negbC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init9Datatypes3orbK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees?tr_stored_blockC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_pending_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_pendingC56Stdlib6ZArith6BinInt1Z4lnotC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?set_pending_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz=flush_pendingC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7cs_emitI47Corelib4Init5Logic2eq00K47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<cs_total_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:cs_out_revC46Stdlib5Lists4List:rev_appendC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<cset_out_revI47Corelib4Init9Datatypes6option00K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z:DeflateBlkCdeflate_stored_bodyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>RefDeflStored26sb_hdrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>RefDeflStored26sb_brkc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>RefDeflStored68st_emit1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>RefDeflStored27sb_leftC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>RefDeflStored26sb_lenc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>RefDeflStored67st_copyc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>RefDeflStored66st_rdoc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>RefDeflStored68sb_lastvK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface5wrap8C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface9arr_sliceC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>cset_avail_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap64C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>cset_total_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8set_strmC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?set_block_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz8read_bufI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface8Z_FINISHK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz6rb_dst02K47Corelib4Init9Datatypes4bool02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface:Z_NO_FLUSHC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z5ZProg3blkI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState5cstrm00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z:DeflateBlkCdeflate_stored_loopI47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z:DeflateBlk>deflate_storedI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz;block_state00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>RefDeflStored69post_loopc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>RefDeflStored67post_hwc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>RefDeflStored6:post_slide".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition sb_lastv (s : deflate_state) (flush : Z) : Z :=
  if (flush =? Z_FINISH) && (sb_len s =? wrap32 (sb_left s + cs_avail_in (ds_strm s))) then 1 else 0.

Definition st_emit1 (s : deflate_state) (flush : Z) : deflate_state :=
  flush_pending (sb_patch (tr_stored_block s None 0 (sb_lastv s flush)) (sb_len s)).

Definition st_copy (s3 : deflate_state) (left len : Z) : deflate_state * Z :=
  if negb (left =? 0) then (st_lcopy s3 (lc_len left len), len - lc_len left len) else (s3, len).

Definition st_rdo (s4 : deflate_state) (n : Z) : deflate_state :=
  if negb (n =? 0) then
    let '(s, _) := read_buf s4 RB_next_out n in
    let st := ds_strm s in
    let st := cset_avail_out st (cs_avail_out st - n) in
    let st := cset_total_out st (wrap64 (cs_total_out st + n)) in
    set_strm s st
  else s4.

Ltac synrefl := lazymatch goal with |- ?a = ?b => first [constr_eq a b; exact (@eq_refl _ a) | fail "synrefl: sides differ"] end.

Lemma deflate_stored_body_eq : forall s flush mb,
  deflate_stored_body s flush mb
  = (if cs_avail_out (ds_strm s) <? sb_hdr s then (s, 0, true)
     else if sb_brk s flush mb then (s, 0, true)
     else let s3 := st_emit1 s flush in
          let '(s4, len') := st_copy s3 (sb_left s) (sb_len s) in
          (st_rdo s4 len', sb_lastv s flush, false)).
Proof.
ltac2:(KReplay.run1 (kr_t_RefDeflStored6 ()) [] "p'0h01bi001bh12s3h29ds_bi_bufi019ds_bi_bufh3;ds_bi_validi02;ds_bi_validh4;ds_bl_counti03;ds_bl_counth5>ds_bl_max_codei04>ds_bl_max_codeh6=ds_bl_tree_dli05=ds_bl_tree_dlh7=ds_bl_tree_fci06=ds_bl_tree_fch8>ds_block_starti07>ds_block_starth9=ds_d_max_codei08=ds_d_max_codeh:8ds_depthi098ds_depthh;?ds_dyn_dtree_dli0:?ds_dyn_dtree_dlh<?ds_dyn_dtree_fci0;?ds_dyn_dtree_fch=?ds_dyn_ltree_dli0<?ds_dyn_ltree_dlh>?ds_dyn_ltree_fci0=?ds_dyn_ltree_fch?=ds_good_matchi0>=ds_good_matchh@9ds_gzheadi0?9ds_gzheadhA:ds_gzindexi0@:ds_gzindexhB<ds_hash_bitsi0A<ds_hash_bitshC<ds_hash_maski0B<ds_hash_maskhD=ds_hash_shifti0C=ds_hash_shifthE<ds_hash_sizei0D<ds_hash_sizehF7ds_headi0E7ds_headhG;ds_head_blki0F;ds_head_blkhH7ds_heapi0G7ds_heaphI;ds_heap_leni0H;ds_heap_lenhJ;ds_heap_maxi0I;ds_heap_maxhK=ds_high_wateri0J=ds_high_waterhL8ds_ins_hi0K8ds_ins_hhM9ds_inserti0L9ds_inserthN=ds_l_max_codei0M=ds_l_max_codehO=ds_last_flushi0N=ds_last_flushhP8ds_leveli0O8ds_levelhQ>ds_lit_bufsizei0P>ds_lit_bufsizehR<ds_lookaheadi0Q<ds_lookaheadhSBds_match_availablei0RBds_match_availablehT?ds_match_lengthi0S?ds_match_lengthhU>ds_match_starti0T>ds_match_starthV:ds_matchesi0U:ds_matcheshWCds_max_chain_lengthi0VCds_max_chain_lengthhXAds_max_lazy_matchi0WAds_max_lazy_matchhY9ds_methodi0X9ds_methodhZ=ds_nice_matchi0Y=ds_nice_matchh[:ds_opt_leni0Z:ds_opt_lenh\:ds_pendingi0[:ds_pendingh]>ds_pending_bufi0\>ds_pending_bufh^Bds_pending_buf_blki0]Bds_pending_buf_blkh_Cds_pending_buf_sizei0^Cds_pending_buf_sizeh`>ds_pending_outi0_>ds_pending_outha7ds_previ0`7ds_prevhb;ds_prev_blki0a;ds_prev_blkhc>ds_prev_lengthi0b>ds_prev_lengthhd=ds_prev_matchi0c=ds_prev_matchhe;ds_self_blki0d;ds_self_blkhf=ds_static_leni0e=ds_static_lenhg9ds_statusi0f9ds_statushh;ds_strategyi0g;ds_strategyhi7ds_strmi0h7ds_strmhj;ds_strstarti0i;ds_strstarthk:ds_sym_endi0j:ds_sym_endhl;ds_sym_nexti0k;ds_sym_nexthm9ds_w_bitsi0l9ds_w_bitshn9ds_w_maski0m9ds_w_maskho9ds_w_sizei0n9ds_w_sizehp9ds_windowi0o9ds_windowhq=ds_window_blki0p=ds_window_blkhr>ds_window_sizei0q>ds_window_sizehs7ds_wrapi0r7ds_wrapht5flushhu4lasthv4lefthw5left0hx3leni0s3lenhy2mbhz1si0t1si0u1di0v4len'i0w2s4i0x1xi0y1zp%0p;1p;2p;4p;3p;rg0000j18Tg001Rj1PTg0039j1HTg004_j1OTg005Dj1QTg005ij1DTg006Gj22Tg006dj2CTg007Dj21Tg007aR0j2kTg008Aj1MTg009gj13Tg00;Pj20Tg00;mj14Tg00=Hj1KTg00>nj1BTg00?Lj29Tg00?jj27Tg00@Gj2GTg00@dj1nTg00AFj4YTg00Bij1XTg00DRj1WTg00F7j1UTg00FUj2TTg00H?j1STg00Idj1ITg00KHj2NTg00Ljj3<Tg00MDj2^Tg00M^j1]Tg00OEj1iTg00Pjj3hTg00QIj2gTg00S0j1|Tg00SRlr{Tg00U<j3yTg00Vhj1xTg00XKj3wTg00Ynj2vTg00[Sj1uTg00]7j1tTg00^Zj3sTg00`>j2rTg00aaj2qTg00cFj4JTg00cfj1mTg00e@j4lTg00f\j4pTg00h:j2bTg00icj1ZTg00k>j2aTg00lgj2cTg00nJj2`Tg0104j3oTg011TR1g013>R2f0R3g013\R4CJp=Vf1R5g014:R6P3g014ZCJp=R%P5/03p=A%Q3#Qp=E1734p=dg015:,73p=F1734#Bp=?P2P2f7R7f6R8f5R9'0f4R:#mClf3R;f2R<'01C53#mClp=@P2P<P5P3Cpp==%P5/03,b<p=:%]5/23#Z,a<,c;p=5P1P212<5,`;P3CJp=>P1P2P5P3CJp=_g016W=o53p=;1053,b<p=LP<P6P1P2P5P3CJg0187CJp=61253#Z,a<,c;p=j1253,`<p=f%]5/23#Zp=e1b<5/a3p=\1c<5/`3p=[1253#Zp=z%8<R=#PR>%H<g018WR?#OR@#Q#O#Q#O#DRA'2%Q?RB#DRC'CRD'1REP6P61k12RF/k6RGP6PGP3%V:,RFRHP6PGP6P2%8:RI%H:/2A/CC'ARJP6P2%M:%3:'0#4RK%KI'2RI%EB#E#E#E#E#E#E#DRB'1%4IRIPBn0100000020000RL'1PJPLn0100000020000RL/1<%dL%F;RJ#B'9g019<RM,7;'G17LIRI#B'G'9RNPHP0P1P2PGP6PF%?KROP:%n2RPP4P6P219JI%D?R?P4n0100000020000RICYRJ%XJ%WJRJ%O@RQ#DRRPLPJPCPL%OQ#DRQG@PJ%D@R@%ULRSPJP?%4SPQG@'T#SRS%8SRJ%IS%3SRTP6P211LKPLPKn0100000020000RK3='NRU?:UKRVPVPKC5RV%3VPK10LKRVC>1_SLRWn0100000020101P6P1%?3RXP0P1P2P11;53P5%85RY%PYRZ;L<R[P[P<C5n200110x00012010t10yP5n0100000020000R[P6P2%F9P6P2%88R\%H8/2A/CC'AR]P6P2%M8%38'0#4%K\'2R\/1B%4\R\PBn0100000020000R^'1P]P^n0100000020000/7\'9P?P4n010000002000056FR\n200110x00012110t10sn0100000020001n0100000020001P6PGP3PHP6PGPNPHP0P1P2PGP6PFPOPSA:UJKPJPKC5PTPKPVC>PWn0100000020101P\n200110x00012110w10vn0100000020001n01000000200013<P3%V;,RF,^GP6P2%8;R\#PRW%H;/2A/CC'0RVP6P2%M;%3;RK'0#4%K\'2RT/1B%4TRTPBn0100000020000RJ'1PVPJn0100000020000RJ/15%dJ%F<#B'917<M'G17JT#B'G'9P6P6P6PGP3%V9,RFRJP0P1P2PGP6PF%M9%39'0#4RT#?RVP9PPP4P6P2%F:RUP6P2%89RS%H9/2A/CC'AROP6P2%KS,2TRS/1B%4SRSPBn0100000020000RN'1POPNn0100000020000RN/7S'9P?P4n0100000020000CYRO%XO%WOROPRPNPOPCPNPQG@POP@%UNR^POP?%4^PQG@'T#SR^%8^RO%I^%3^R]P6P211NTPNPTn0100000020000RT3='NR_?:_TR`P`PTC5R`%3`PT10NTR`C>1_^NRNn0100000020101P6P2%F8P6P2%87Ra%H7/2A/CC'ARAP6P2%M7%37'0#4Rb%Ka'2Ra/1B%4aRaPBn0100000020000Rc'1PAPcn0100000020000/7a'9P?P4n010000002000096F[Ran200110x00012110t10sn0100000020001P6PGP3PJP0P1P2PGP6PFPVP^A:_OTPOPTC5P]PTP`C>PNn0100000020101Pan200110x00012110w10vn01000000200015<GP31^GHPLP2P6P2173S,9UP?P4n0100000020000P2P8PPP4P3CYRU%XU%WURUPRP5PUPCP5PQG@PUP@%U5RSPUP?%4SPQG@'T#SP1PbP2PXP6P6P0P1P2PGP6PFP3P;%I;RXP6P2119<P9P<n0100000020000Rb7=K,N\RS?:SbRUPUPbC5RU%3UPb109bRUC>1_;9RLn0100000020000A6F[8RHn200110x00012010t10sP0P1P2PGP6PFP3P;ALSWb%]\RSPbCjPKPbPUC>PLn0100000020000PHn200110x00012010w10v5<GP3P6P211:5P:P5n0100000020000P2P1P6P11085RH#?RLP0P1P2P1P3%83RU%I3%33Rb;=5%iU5h2'gRa?:a5RNPNP5C5RN%3N;f5RN/;HP5f8R`/0;RT9LYZR]P]PTC5RTn200110x00012010t10yPNn0100000020100=6F9P6P1PLP0P1P2P11AU51eU55\a12b55[3Rb/;HPTn200110x00012010t10yPbn0100000020000=6F95<GP;g01:[Rbg01<3RT%|TRTg01=JP6P1p+02:p+025RH'0Ra#?RUP0P1P2P1fqS00fpS01foS02fnS03fmS04flS05fkS06fjS07fiS08fhS09fgS0:ffS0;feS0<fdRLfcS0=fbS0>faS0?f`S0@f_S0Af^S0Bf]S0Cf\S0Df[RNfZS0EfYS0FfXS0GfWS0HfVS0IfUS0JfTS0KfSR]fRROfQR_fPR^fORVfNRJfMRcfLRAfKRdfJRefIRffHRgfGRhfFRifERjfDRkfCRlfBRmfARnf@Rof?Rpf>Rqf=Rrf<Rsf;Rtf:Ruf9RvP`P7P8P9P:P;P<P5P3Mr{RwA=LNH%i35h2,g31A3H1e3H3\12NH3[Rx/;aP5p+02<p+027'0Ry9LYZRz%]YS0LPyCjn200110x00012010t10yPxn0100000020000p+029Rx56F,^GP6P1PUP0P1P2P1Pw%8wR{%Iw%3wR|;=H%i{5h2'gR}?:}HR~P~PHC5R~%3~;fHR~/;aP5PzPzPyC5Ryn200110x00012010t10yP~n0100000020101=6FxP6P1PUP0P1P2P11A{H1e{H5\}12|H5[wRw/;aPyn200110x00012010t10yPwn0100000020101=6Fx5<GeWiX^TXGTXbTWqWeXK2X32X22XM2XV2Xf2X[2Xk2Xl2XQ2X:bXJ2XI2XHbX4bX52X92XN2X6bX7bX;bX<bX=bX>bXZ2X?2Xh2XP2XX2XW2Xc2XR2XU2Xj2XS2Xd2XT2X82XD2XC2XB2XE2XL2XFbXabXr2XpbXn2Xm2Xo2XO2XY2XA2X@2Xs2X\2X`2X_2W]Xg2Q00Q01Q02Q03Q04Q05Q06Q07Q08Q09Q0:Q0;Q0<PLQ0=Q0>Q0?Q0@Q0AQ0BQ0CQ0DPNQ0EQ0FQ0GQ0HQ0IQ0JQ0KP]POP_P^PVPJPcPAPdPePfPgPhPiPjPkPlPmPnPoPpPqPrPsPtPuPvP`P7P8P9P:P;P<P5P3Orn0110u0101r110f10\10^10_10[10r10?10@10X10N10n10l10m10o10q10`10E10K10D10A10B10C10710S10c10R10i10T10Q10b10V10W10O10g10>10Y10=10<10;10:10610510M10810410310G10H10I10910P10k10j10Z10e10U10L10110210J10d10p10a10F10]10hP6P11093R`#?RvP0P1P2P1P;A=XK3,N\R\?:\3RXPXP3C5RX%3X;f3RX/;`P5107<R79LYZRuPuP7C5R7n200110x00012010t10yPXn0100000020000=6F:P6P1PvP0P1P2P110W31zS35\\12K35[;RK/;`P7n200110x00012010t10yPKn0100000020000=6F:5<GebvP6P1%?:RKP0P1P2P11;<:R7P5ALYZ8RZQ0LP8Cjn200110x00012010t10yP<n0100000020000=6F;,^GP6P1PKP0P1P2P1P7P5PZPZP8C5n200110x00012010t10yP<n0100000020000=6F;R8=<G8R8eP8en0110001020101b0bwb1bubxn0110001020001b0n0110001020001b0P6PGPE%V<,RFR8P6PGP6P210>DRDP6P2%M<%3<'0#4RZ%K='2R=/1B%4=R=PBn0100000020000RB'1PDPBn0100000020000RB/13%dB%F5RD#B'9175M'G17B=R=#B'G'9RMP8P0P1P2PGP6PF%?ZR7P<PPP4P6P219D=P?P4n0100000020000CYR4%X4%W4R4PRPBP4PCPBPQG@P4P@%UBR@P4P?%4@PQG@'T#SRQ%8QR@%IQ%3QR?P6P211BZPBPZn0100000020000RZ3='NR4?:4ZRCPCPZC5RC%3CPZ10BZRCC>1_QBRBn0100000020101A6F[IR[n200110x00012110t10sn0100000020001n0100000020001P6PGPEP8P6PGPMP8P0P1P2PGP6PFP7PQA:4@ZP@PZC5P?PZPCC>PBn0100000020101P[n200110x00012110w10vn0100000020001n01000000200015<GeAy<53P6PG%x<,1>P8P6PGAw<53P81v<5P1P0P1P2PG%u;%t;5s31r531q9:56Fn200110x00012010w10vb1n0100000020000n01000000200005<GeXy2Xt2Xz1o"). Qed.

Lemma sloop_S : forall f s flush mb,
  deflate_stored_loop (S f) s flush mb
  = (let '(s1, last, broke) := deflate_stored_body s flush mb in
     if broke then (s1, last) else if last =? 0 then deflate_stored_loop f s1 flush mb else (s1, last)).
Proof.
ltac2:(KReplay.run1 (kr_t_RefDeflStored6 ()) [] "p'0h01fh15flushh22mbh31si005brokei014lasti021pi032s1i041xp;2p;3p;4g007aR0j25Tg00U<j34Tg00cFj40Tg00?jj21Tg01>lj43Tg00MDj22Tg01@Xg011TR1g013>R21512R3P0P3g014:R4P3f2R5f1R6f0R734P0P1P2P3P6P4P3P5P1P2P6P7C0R1P4P3g013\,17f7P6f5f4C3P1n0100000020000n0110000020000n2001102000120103101n2001104000120102100'2X22W1W3W0o"). Qed.

Ltac krefl := lazymatch goal with |- ?a = _ => exact_no_check (@eq_refl _ a) end.

Definition st_wupd (s : deflate_state) (used : Z) : deflate_state :=
  if negb (Z.eqb used 0) then
    let s :=
      if Z.leb (ds_w_size s) used then
        let s := set_matches s 2 in
        let st := ds_strm s in
        let s := set_window s (arr_upd (ds_window s) 0
                   (arr_slice (cs_input st) (cs_next_in st - ds_w_size s) (ds_w_size s))) in
        let s := set_strstart s (ds_w_size s) in
        set_insert s (ds_strstart s)
      else
        let s :=
          if Z.leb (ds_window_size s - ds_strstart s) used then
            let s := set_strstart s (ds_strstart s - ds_w_size s) in
            let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) (ds_w_size s) (ds_strstart s)) in
            let s := if Z.ltb (ds_matches s) 2 then set_matches s (ds_matches s + 1) else s in
            if Z.ltb (ds_strstart s) (ds_insert s) then set_insert s (ds_strstart s) else s
          else s in
        let st := ds_strm s in
        let s := set_window s (arr_upd (ds_window s) (ds_strstart s)
                   (arr_slice (cs_input st) (cs_next_in st - used) used)) in
        let s := set_strstart s (ds_strstart s + used) in
        set_insert s (ds_insert s + MIN used (wrap32 (ds_w_size s - ds_insert s))) in
    set_block_start s (ds_strstart s)
  else s.

Definition st_slide3 (s : deflate_state) (have : Z) : deflate_state * Z :=
  if Z.ltb have (cs_avail_in (ds_strm s)) && Z.leb (ds_w_size s) (ds_block_start s) then
    let s := set_block_start s (ds_block_start s - ds_w_size s) in
    let s := set_strstart s (ds_strstart s - ds_w_size s) in
    let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) (ds_w_size s) (ds_strstart s)) in
    let s := if Z.ltb (ds_matches s) 2 then set_matches s (ds_matches s + 1) else s in
    let have := wrap32 (have + ds_w_size s) in
    let s := if Z.ltb (ds_strstart s) (ds_insert s) then set_insert s (ds_strstart s) else s in
    (s, have)
  else (s, have).

Definition st_fillw (s : deflate_state) (have : Z) : deflate_state :=
  if negb (Z.eqb have 0) then
    let '(s, _) := read_buf s (RB_window (ds_strstart s)) have in
    let s := set_strstart s (ds_strstart s + have) in
    set_insert s (ds_insert s + MIN have (wrap32 (ds_w_size s - ds_insert s)))
  else s.

Definition st_final (s : deflate_state) (flush : Z) : deflate_state * block_state :=
  let have := t_have s in
  let min_block := t_mb s in
  let left := wrap32 (ds_strstart s - ds_block_start s) in
  if Z.leb min_block left
     || ((negb (Z.eqb left 0) || Z.eqb flush Z_FINISH) && negb (Z.eqb flush Z_NO_FLUSH)
         && Z.eqb (cs_avail_in (ds_strm s)) 0 && Z.leb left have)
  then
    let len := MIN left have in
    let last := if Z.eqb flush Z_FINISH && Z.eqb (cs_avail_in (ds_strm s)) 0 && Z.eqb len left
                then 1 else 0 in
    let s := tr_stored_block s (Some (ds_block_start s)) len last in
    let s := set_block_start s (ds_block_start s + len) in
    let s := flush_pending s in
    (s, if negb (Z.eqb last 0) then finish_started else need_more)
  else (s, need_more).

Definition post_slide (s : deflate_state) (have flush : Z) : deflate_state * block_state :=
    let have := if Z.ltb (cs_avail_in (ds_strm s)) have then cs_avail_in (ds_strm s) else have in
    let s :=
      if negb (Z.eqb have 0) then
        let '(s, _) := read_buf s (RB_window (ds_strstart s)) have in
        let s := set_strstart s (ds_strstart s + have) in
        set_insert s (ds_insert s + MIN have (wrap32 (ds_w_size s - ds_insert s)))
      else s in
    let s := if Z.ltb (ds_high_water s) (ds_strstart s) then set_high_water s (ds_strstart s) else s in

    let have := Z.shiftr (ds_bi_valid s + 42) 3 in
    let have := MIN (ds_pending_buf_size s - have) MAX_STORED in
    let min_block := MIN have (ds_w_size s) in
    let left := wrap32 (ds_strstart s - ds_block_start s) in
    if Z.leb min_block left
       || ((negb (Z.eqb left 0) || Z.eqb flush Z_FINISH) && negb (Z.eqb flush Z_NO_FLUSH)
           && Z.eqb (cs_avail_in (ds_strm s)) 0 && Z.leb left have)
    then
      let len := MIN left have in
      let last := if Z.eqb flush Z_FINISH && Z.eqb (cs_avail_in (ds_strm s)) 0 && Z.eqb len left
                  then 1 else 0 in
      let s := tr_stored_block s (Some (ds_block_start s)) len last in
      let s := set_block_start s (ds_block_start s + len) in
      let s := flush_pending s in
      (s, if negb (Z.eqb last 0) then finish_started else need_more)
    else (s, need_more).

Definition post_hw (s : deflate_state) (last flush : Z) : deflate_state * block_state :=
  if negb (Z.eqb last 0) then (s, finish_done)
  else if negb (Z.eqb flush Z_NO_FLUSH) && negb (Z.eqb flush Z_FINISH)
          && Z.eqb (cs_avail_in (ds_strm s)) 0 && Z.eqb (ds_strstart s) (ds_block_start s)
  then (s, block_done)
  else

    let have := wrap32 (ds_window_size s - ds_strstart s) in
    let '(s, have) :=
      if Z.ltb have (cs_avail_in (ds_strm s)) && Z.leb (ds_w_size s) (ds_block_start s) then
        let s := set_block_start s (ds_block_start s - ds_w_size s) in
        let s := set_strstart s (ds_strstart s - ds_w_size s) in
        let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) (ds_w_size s) (ds_strstart s)) in
        let s := if Z.ltb (ds_matches s) 2 then set_matches s (ds_matches s + 1) else s in
        let have := wrap32 (have + ds_w_size s) in
        let s := if Z.ltb (ds_strstart s) (ds_insert s) then set_insert s (ds_strstart s) else s in
        (s, have)
      else (s, have) in
    post_slide s have flush.

Definition post_loop (s0 : deflate_state) (flush : Z) (p : deflate_state * Z) : deflate_state * block_state :=
  let used := cs_avail_in (ds_strm s0) in
  let '(s, last) := p in

  let used := wrap32 (used - cs_avail_in (ds_strm s)) in
  let s :=
    if negb (Z.eqb used 0) then
      let s :=
        if Z.leb (ds_w_size s) used then
          let s := set_matches s 2 in

          let st := ds_strm s in
          let s := set_window s (arr_upd (ds_window s) 0
                     (arr_slice (cs_input st) (cs_next_in st - ds_w_size s) (ds_w_size s))) in
          let s := set_strstart s (ds_w_size s) in
          set_insert s (ds_strstart s)
        else
          let s :=
            if Z.leb (ds_window_size s - ds_strstart s) used then
              let s := set_strstart s (ds_strstart s - ds_w_size s) in
              let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) (ds_w_size s) (ds_strstart s)) in
              let s := if Z.ltb (ds_matches s) 2 then set_matches s (ds_matches s + 1) else s in
              if Z.ltb (ds_strstart s) (ds_insert s) then set_insert s (ds_strstart s) else s
            else s in

          let st := ds_strm s in
          let s := set_window s (arr_upd (ds_window s) (ds_strstart s)
                     (arr_slice (cs_input st) (cs_next_in st - used) used)) in
          let s := set_strstart s (ds_strstart s + used) in
          set_insert s (ds_insert s + MIN used (wrap32 (ds_w_size s - ds_insert s))) in
      set_block_start s (ds_strstart s)
    else s in
  let s := if Z.ltb (ds_high_water s) (ds_strstart s) then set_high_water s (ds_strstart s) else s in
  post_hw s last flush.

Lemma deflate_stored_eq1 : forall s flush,
  deflate_stored s flush
  = post_loop s flush (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush
                         (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s)))).
Proof.
ltac2:(KReplay.run1 (kr_t_RefDeflStored6 ()) [] "h05flushh11sp;2g007aj22Tg01A7j21Tg00MDj20Tg011TR0g013>g01B^,20f1f0'1'0W0W1o"). Qed.

Local Strategy 1000 [post_hw].

Lemma post_loop_eq : forall s0 flush s1 last,
  post_loop s0 flush (s1, last)
  = post_hw (hw_st (st_wupd s1 (wrap32 (cs_avail_in (ds_strm s0) - cs_avail_in (ds_strm s1))))) last flush.
Proof.
ltac2:(KReplay.run1 (kr_t_RefDeflStored6 ()) [] "h05flushh14lasth22s0h32s1p;2p;4p;3g007aj23Tg00cFj42Tg01DCj30Tg00MDj21Tg011TR0g013>R1g01B^,30f3f2P0P1f1f0C230'1X11X30W0W2o"). Qed.

Local Strategy transparent [post_hw].

Lemma post_hw_eq : forall s last flush,
  post_hw s last flush
  = (if negb (last =? 0) then (s, finish_done)
     else if negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH)
             && (cs_avail_in (ds_strm s) =? 0) && (ds_strstart s =? ds_block_start s) then (s, block_done)
     else let '(s4, have) := st_slide3 s (wrap32 (ds_window_size s - ds_strstart s)) in post_slide s4 have flush).
Proof.
ltac2:(KReplay.run1 (kr_t_RefDeflStored6 ()) [] "h05flushh14lasth21sp;2p;3g007aj22Tg01Eij31Tg00MDj20Tg011TR0g013>R1g01B^,20f2f1f031'0X01W1W2o"). Qed.

Lemma post_slide_eq : forall s4 have flush,
  post_slide s4 have flush = st_final (hw_st (st_fillw s4 (fmin have (cs_avail_in (ds_strm s4))))) flush.
Proof.
ltac2:(KReplay.run1 (kr_t_RefDeflStored6 ()) [] "h05flushh14haveh22s4p;2p;3g007aj22Tg01GMj31Tg00MDj20Tg011TR0g013>R1g01B^,20f2f1f031'0X01W1W2o"). Qed.
