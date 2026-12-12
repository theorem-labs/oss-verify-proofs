(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateTaintInit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 58 of its 258 lines of code are new or changed and 26 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ModelRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateInitLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_DeflateTaintInit () := KReplay.lz_vm "#$k]I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z@DeflateTaintInit6FactsG9dFg_lensG!tW,4Init5Logic3and00!sA82eq00C9!tnj6ZIface7arr_len!s~l<!un&State9ds_window!t-l>RefDeflSafeI5b3dFgK!x@?2!sD=8positive01!sKG3!sKG2!vgy7ds_prev!t+}head!t+y>ds_pending_buf!t3y?ds_dyn_ltree_fc!t4~yn_d!t4~te=ds_bl_!t2&I!t2k?!#4@-Rel3REL00C56Stdlib6ZArith6BinInt1Z2lt!|g@1!#4S75False00K!sC19Datatypes4bool02!#6f~actsG:dFg!{;$0G!uY>e!#6Nwget!s~l7!uV&9blk_bytes!uE<3mul!sC<6shiftl!tft7blk_ush!vgs8arr_fill!whxset!ve=add!sC=sub!~Ty:arr_u16_o!#5yy7L_CODES!#>%yEND_BLOCK!wws6wrap16!v3zD!v3~e8B!w:&K!#7k~01K!#9~y!s3%_state!#8?3!#7z2!#9A<3eq!|C{GZIP_STATE!t/zINIT!t/r!#58&init_u64!t#s5wrap8!#=S?3!wr=di!#E<y9MIN_MATCH!vhz3!#HKlA!#K+%ateInitLib9cfg_chain!t3~8cfg_lazy!t2~!t2$good!t2~!t2$nic!#B=tswrap3!#M|y:arr_s32!#<q{9arr_u8_of!#GF;6option01!tPl5ZProg3blk!vTzcset_adler!t/y>!t/$data_type!t3y8!t3$msg!u:~_total_out!t3y=!t3-!#4Vm!#6d&MSG_NULL!t#s9Z_UNKNOWN!t$l9!v5&Lz:crc32_init!t+v<!{]$!t-&K!#`D:1I!x]y!#B~0!#aRl!#E;24arr0!#5hyds!u5$us!t-yC!#\k0_siz!#3Gy!#]}-!~@|:!t3,!t/y7ds_wrap!x\}gz!#bI|9ds_metho!t-z=ds_last_fl!#XAn!u:4w!zf~!t-%bits!t-~_mask!|v}!#mj$!vC~8ds_ins_!xRz<ds_hash!u8~!t1+!xX}!t1+!x[}=!vG+hift!yg}block_star!t3z?ds_match_lengt!ynzB!t4+availabl!ytz;ds_str!vO~<ds_looka!#tG~!#vS$!wY~!#?g$max!#V9$!t8~teA!t8&lazy!xt%!#5r|level!yq~trategy!#3[|good!vC~!t2$nice!t2~!z~$lit_buf!#9>|!wU$ym_nex!#FR}sym_end!t/}opt!$-e|=!#L3%ic!t2}:!#8%&e!#C>}inse!#7wz9ds_bi!$+0|;!t-%vali!#It}high_wat!#^&z!|}$elf_!#`={=!#Gf+!t2|;!#<H&!t0~!$3y$!t0}B!#V81!t7|7!#;7$m!t+l!#Z]25cleanK!$>m;1C!sA78eq_ind_r!sD89False_ind!$1`<list01I4!#sp%9micromega:ZM!s1';!#t,$!ue$!$@F3!sr30K!sr56VarMap1t03!sD@1!sD@2I!sD?!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr02!stD3Op205!spE1K!urA1!#pFC2!utF5!t~I3!sqF3!x:<8B!sJ&!sH6!{g-CZ!sT$Checker_sou!|a?bool01!sxA=!sx0C!{?<4fi!#BPm!$,o3aeq!$=x74True00!#3\76!#3z$!tc|2cv!$M18or!$?Y3!s@,1!#7@}hainC!x]<and!$/_l!$:^-inb!$+0<le!sC?t!sC>max!t}s8!t}%!#qtm!$+c016!uE<8eqb_spec!#77;7reflect!{5:3not!{N<sym!s[9iff!s?,7Classes9Morphisms5flip2!sH-Program6Basics4impl!sf?Iiff_flip_impl_subrelation!#31'4Bool!s'$=andb_true_!teBB!so-_proper!sU?:respectfu!t{6>!sM+_Prop@and_iff_m!s=&!us=flip!tE?F!tt/!tQ?!sY,@!sY1f!sS@F!y#$xive!uz&_proxy!wV@!sY,!sc0!s\7?R!wq'!s6%=iff_R!s\'!t4?N!sL+_partial_app!vp,!$Im;leb_le!sF>tb_l!$G3<8max!|R$!#DUA!#=M6!#DU:!#?UD5Psatz06!sOK4!#@$=3Pol!#A;7!sp82!u^<3nat!sEC1!u|N!#CmF6!#@wH!sqG7!#CCD3!#7Ir<!$b;%!#8Nw!t'+!$P3v<!$Tu%!t'x;!t''se!$,J8!#BA$1!#Qex>!#mz'!#ll}=!#V?&!t8$!z9E4".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sm_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Ltac krefl := lazymatch goal with |- ?a = _ => exact_no_check (@eq_refl _ a) end.

Section Shape.
  Context {St : Type}.
  Variable H : zhooks St.

  Definition dinit_tail (ml lv st me : Z) (s : deflate_state) : SM St (option deflate_state * ZRet) :=
    do rw <- zalloc H (ds_w_size s) 2 ;
    let s := s_win s rw in
    do rp <- zalloc H (ds_w_size s) 2 ;
    let s := s_prv s rp in
    do rh <- zalloc H (ds_hash_size s) 2 ;
    let s := s_hd s rh in
    let s := s_lbs s ml in
    do rb <- zalloc H (ds_lit_bufsize s) LIT_BUFS ;
    let s := s_pb s rb in
    match ds_window_blk s, ds_prev_blk s, ds_head_blk s, ds_pending_buf_blk s with
    | Some _, Some _, Some _, Some _ =>
        let '(s, rc) := deflateReset (s_fin s lv st me) in
        sret (Some s, zret_of_cs (ds_strm s) rc)
    | _, _, _, _ =>
        let s := s_fail s in
        do _ <- deflateEnd_core H s ;
        sret (None, zret_of_cs (ds_strm s) Z_MEM_ERROR)
    end.

  Definition dinit_prog (zc : ZCall) (level method windowBits memLevel strategy : Z)
    : SM St (option deflate_state * ZRet) :=
    let cs := cset_msg (cstrm_of_call zc) MSG_NULL in
    let level := if Z.eqb level Z_DEFAULT_COMPRESSION then 6 else level in
    let '(wrap, windowBits, bad) :=
      if Z.ltb windowBits 0 then (0, - windowBits, Z.ltb windowBits (-15))
      else if Z.ltb 15 windowBits then (2, windowBits - 16, false)
      else (1, windowBits, false) in
    if bad then sret (None, zret_of_cs cs Z_STREAM_ERROR)
    else if (memLevel <? 1) || (MAX_MEM_LEVEL <? memLevel) || negb (method =? Z_DEFLATED)
            || (windowBits <? 8) || (15 <? windowBits) || (level <? 0) || (9 <? level)
            || (strategy <? 0) || (Z_FIXED <? strategy) || ((windowBits =? 8) && negb (wrap =? 1))
    then sret (None, zret_of_cs cs Z_STREAM_ERROR)
    else
      let windowBits := if Z.eqb windowBits 8 then 9 else windowBits in
      do r0 <- zalloc H 1 SIZEOF_deflate_state ;
      match r0 with
      | None => sret (None, zret_of_cs cs Z_MEM_ERROR)
      | Some (b0, g0) => dinit_tail memLevel level strategy method (s_setup g0 b0 cs wrap windowBits memLevel)
      end.

End Shape.

Lemma dFg_strm b0 bw bp bh bb g0 gw gp gh gb cs wrap wb9 meml lv strat method :
  ds_strm (dFg b0 bw bp bh bb g0 gw gp gh gb cs wrap wb9 meml lv strat method)
  = cset_adler (cset_data_type (cset_msg (cset_total_out (cset_total_in cs 0) 0) MSG_NULL) Z_UNKNOWN)
               (if wrap =? 2 then crc32_init else adler32_init).
Proof. reflexivity. Qed.

Definition IRAW (cs : cstrm) (wrap wb9 ml lv st me : Z) (s1 s2 : deflate_state) : Prop :=
  exists b0 bw bp bh bb g0 gw gp gh gb g0' gw' gp' gh' gb',
    s1 = dFg b0 bw bp bh bb g0 gw gp gh gb cs wrap wb9 ml lv st me
    /\ s2 = dFg b0 bw bp bh bb g0' gw' gp' gh' gb' cs wrap wb9 ml lv st me.

Definition init_cs (cs : cstrm) (wrap : Z) : cstrm :=
  cset_adler (cset_data_type (cset_msg (cset_total_out (cset_total_in cs 0) 0) MSG_NULL) Z_UNKNOWN)
             (if wrap =? 2 then crc32_init else adler32_init).

Definition IQ (OK : Prop) (cs : cstrm) (wrap wb9 ml lv st me : Z) (p1 p2 : option deflate_state * ZRet) : Prop :=
  snd p1 = snd p2
  /\ match fst p1, fst p2 with
     | Some s1, Some s2 => OK /\ IRAW cs wrap wb9 ml lv st me s1 s2 /\ snd p1 = zret_of_cs (init_cs cs wrap) Z_OK
     | None, None => True
     | _, _ => False
     end.

Section TwoHooks.
  Context {St : Type}.
  Variable H1 : zhooks St.
Variable H2 : zhooks St.
  Hypothesis HZ : forall a b, srel (fun r1 r2 => option_map fst r1 = option_map fst r2) (zalloc H1 a b) (zalloc H2 a b).
  Hypothesis HF : forall b, srel eq (zfree H1 b) (zfree H2 b).

End TwoHooks.

Section ZcHooks.
  Context {MM : MallocModel}.
End ZcHooks.

Lemma dFg_dreach zc level method wb meml strategy b0 bw bp bh bb g0 gw gp gh gb :
  di_bad level method wb meml strategy = false -> 5 <= meml ->
  dreach (dFg b0 bw bp bh bb g0 gw gp gh gb (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (di_level level) strategy method).
Proof.
  intros Hbad HML5.
  apply (DR_init zc level method wb meml strategy [Some (b0, g0); Some (bw, gw); Some (bp, gp); Some (bh, gh); Some (bb, gb)] _
           (zret_of_cs (ds_strm (dFg b0 bw bp bh bb g0 gw gp gh gb (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (di_level level) strategy method)) Z_OK)); [exact HML5|].
  rewrite (dinit_run zc level method wb meml strategy _ Hbad). cbn [ohd otl].
  pose proof (S5og_proj b0 g0 (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (Some (bw, gw)) (Some (bp, gp)) (Some (bh, gh)) (Some (bb, gb))) as PJ.
  cbv zeta in PJ. destruct PJ as (Ew & Ep & Eh & Eb).
  unfold dinit_body, all_some. rewrite Ew, Ep, Eh, Eb. cbn [option_map fst].
  change (S5og b0 g0 (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (Some (bw, gw)) (Some (bp, gp)) (Some (bh, gh)) (Some (bb, gb)))
    with (S5g b0 bw bp bh bb g0 gw gp gh gb (cs_init zc) (di_wrap wb) (di_wb9 wb) meml).
  rewrite (reset_S5g b0 bw bp bh bb g0 gw gp gh gb (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (di_level level) strategy method (proj1 (di_wrap_range wb))).
  reflexivity.
Qed.

(** The init facts at any wrap 1-2 and any strategy 0-4 (gzio's gz_init calls deflateInit2 at wrap 2 with the
    caller's strategy); [Facts] below is the instance at wrap 1, strategy 0. *)
Section FactsG.
  Variable b0 : blk.
  Variable bw : blk.
  Variable bp : blk.
  Variable bh : blk.
  Variable bb : blk.
  Variable cs : cstrm.
  Variable lv : Z.
  Variable wr : Z.
  Variable st : Z.
  Hypothesis Hlv : 0 <= lv <= 9.
  Hypothesis Hwr : 1 <= wr <= 2.
  Hypothesis Hst : 0 <= st <= 4.
  Hypothesis Hain : 0 <= cs_avail_in cs.
  Hypothesis Haout : 0 <= cs_avail_out cs.

  Section One.
    Variable g0 : Z -> Z.
    Variable gw : Z -> Z.
    Variable gp : Z -> Z.
    Variable gh : Z -> Z.
    Variable gb : Z -> Z.
    Let F := dFg b0 bw bp bh bb g0 gw gp gh gb cs wr 15 8 lv st 8.

    Lemma dFg_lensG :
      arr_len (ds_window F) = 65536 /\ arr_len (ds_prev F) = 32768 /\ arr_len (ds_head F) = 32768 /\ arr_len (ds_pending_buf F) = 65536
      /\ arr_len (ds_dyn_ltree_fc F) = 573 /\ arr_len (ds_dyn_dtree_fc F) = 61 /\ arr_len (ds_bl_tree_fc F) = 39.
    Proof.
      unfold F, dFg. cbn [ds_window ds_prev ds_head ds_pending_buf ds_dyn_ltree_fc ds_dyn_dtree_fc ds_bl_tree_fc].
      unfold blk_bytes, blk_ush, arr_u16_of. rewrite ?arr_len_fill, ?arr_len_set, ?arr_len_fill, !arr_len_init. repeat split; reflexivity.
    Qed.

    Lemma dFg_head0G h : 0 <= h < 32768 -> arr_get (ds_head F) h = 0.
    Proof.
      intros Hh. unfold F, dFg. cbn [ds_head]. apply (cleared_get (blk_ush gh (Z.shiftl 1 (8 + 7)))); [| exact Hh].
      unfold blk_ush. rewrite arr_len_init. reflexivity.
    Qed.

    Lemma dFg_INVg : INV F.
    Proof.
      pose proof dFg_lensG as (L1 & L2 & L3 & L4 & L5 & L6 & L7).
      pose proof (dFg_dwf b0 bw bp bh bb g0 gw gp gh gb cs wr 15 8 lv st 8 ltac:(lia) ltac:(lia) Hlv ltac:(lia) ltac:(lia) eq_refl) as D.
      pose proof (df_tl _ D) as TL. clear D. revert L1 L2 L3 L4 L5 L6 L7 TL.

      unfold F, dFg, tree_lens.
      cbn [ds_w_size ds_w_mask ds_w_bits ds_window_size ds_hash_size ds_hash_mask ds_hash_bits ds_hash_shift ds_lit_bufsize
           ds_pending_buf_size ds_sym_end ds_window ds_prev ds_head ds_pending_buf ds_dyn_ltree_fc ds_dyn_ltree_dl ds_dyn_dtree_fc
           ds_dyn_dtree_dl ds_bl_tree_fc ds_bl_tree_dl ds_bl_count ds_heap ds_depth ds_strstart ds_lookahead ds_insert ds_high_water
           ds_strm ds_opt_len ds_static_len ds_match_length ds_prev_length ds_strategy ds_pending ds_pending_out
           cs_avail_in cs_avail_out cset_adler cset_data_type cset_msg cset_total_out cset_total_in].
      intros L1 L2 L3 L4 L5 L6 L7 TL.
      constructor;
        [ reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity | reflexivity
        | exact L1 | exact L2 | exact L3 | exact L4 | exact TL
        | cbn [ds_strstart]; lia | cbn [ds_lookahead]; lia | cbn [ds_insert ds_strstart]; lia | cbn [ds_strstart ds_lookahead]; lia
        | cbn [ds_high_water]; lia
        | cbn [ds_strm cs_avail_in cset_adler cset_data_type cset_msg cset_total_out cset_total_in]; destruct cs; cbn in Hain |- *; exact Hain
        | cbn [ds_opt_len]; lia | cbn [ds_static_len]; lia
        | cbn [ds_match_length]; unfold MIN_MATCH; lia | cbn [ds_prev_length]; unfold MIN_MATCH; lia
        | cbn [ds_strategy]; unfold Z_FIXED; lia | cbn [ds_pending]; lia | cbn [ds_pending ds_pending_out]; intros _; reflexivity
        | cbn [ds_strm cs_avail_out cset_adler cset_data_type cset_msg cset_total_out cset_total_in]; destruct cs; cbn in Haout |- *; exact Haout ].
    Qed.
  End One.

  Local Ltac proj_cbn :=
    cbn [ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap ds_gzhead ds_gzindex ds_method ds_last_flush
         ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size ds_prev ds_head ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift
         ds_block_start ds_match_length ds_prev_match ds_match_available ds_strstart ds_match_start ds_lookahead ds_prev_length
         ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match ds_nice_match ds_dyn_ltree_fc ds_dyn_ltree_dl
         ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc ds_bl_tree_dl ds_l_max_code ds_d_max_code ds_bl_max_code ds_bl_count ds_heap
         ds_heap_len ds_heap_max ds_depth ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len ds_matches ds_insert ds_bi_buf
         ds_bi_valid ds_high_water ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm].

  Lemma dFg_RELg g0 gw gp gh gb g0' gw' gp' gh' gb' :
    REL (fun i => i < 0) (fun _ => False) (fun _ => False) 0 false false
        (dFg b0 bw bp bh bb g0 gw gp gh gb cs wr 15 8 lv st 8) (dFg b0 bw bp bh bb g0' gw' gp' gh' gb' cs wr 15 8 lv st 8).
  Proof.
    ltac2:(KReplay.run1z (kr_t_DeflateTaintInit ()) [] "#+Chp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10Q10pB1000Q!s2~!s23g000NS11f9f8f7f6f5O5g0029S12g002TS13Q10g002nS14!s1%4FS15g005fS16p,2b0p,2bwp,2bpp,2bhp,2bb!sy,p,2csp,2wrg007BS17g007`S18Q!s%$g008ES19O1O1S1:O1S1;O1S1<Q!sP$8jS1=Q!s%&!sK&>O1S1?O1S1@p,2lvp,2stQ1@OAS1AO1O2Q17Q!s\,!s%A!sn$B!t#%C!s,%DO1!s$/S1E!s,%FO3Q12Q!v3$Q!v-'9OS1GQ!tF-EO1S1H!sQ7:mS1I!sQ+!sI8<KS1J!sI+!t?8>0S1K!t?/8!u>$8!s%-?!u3/L!s,%M!sr7?VS1N!sr5!wG$O!s^%PO3!s[2A<S1Q!s[2!s%%>!sY%RO1S1SO1S1TO3O2!s$,!tO2Q15Q!yZ?:!y\'!yZ,Q1<Q!xd6U!vN;Q1GQ!sD'!w75Q1I!sD@JQ!t$?K!sD+!vz5Q1N!sD+!v`2Q1Q!sA+!v>0g00B`S1V!w+%D?S1Wf!s0$[S1XO2S1Yi201ipB0120S1Z!sN%E9S1[pB0!~:'!s2+Xg00EVS1\Q1\!w,@;!w/'!w,B!sk@6f5f4f3f2!skBO8f0!xrO<!tm'!s~C!xo?!t->=!t0'!yzD]!y\@]!y\@]!y\@]!y\@]!y\=]!y\6!uvR>!ux'!uvD^!uv@^!uv@^!uv@^!uv@^!uv=^!uv4Q1VQ!|$$Q!{{:Q!{vE?!v3'!{vDU!{45!w4A@!t''!{4H!w1:!t->A!t0'!x<D_!wv@_!wv@_!wv@_!wv=_!wv6!uVPB!uX'!uVD`!uV@`!uV@`!uV@`!uV=`!uV2!zLgC!uk'!zLD^!zL5!vlAD!t''!zL\J!t-@E!t0'!wtDa!wV@a!wV@a!wV=a!wV4!u6PF!u8'!u6Db!u6@b!u6@b!u6=b!u60!ydgG!uK'!ydD`!yd5!vLAH!t''!#=@[K!t-@I!t0'!wTDc!w6@c!w6=c!w62!tnPJ!tp'!tnDd!tn@d!tn=d!tn-!x|gK!u''!x|Db!x|5!v+AL!t''!x|H!v%:!t->M!t0'!w4De!vn=e!vn-S1f!tQRN!tS'!tQDg!tQ+S1h!tT4g!tT+S1i!xEgO!ti'!tgDjQ1d!xH5!umAP!t-'!t+Dk!w@=!t->Q!t0'!t-Dl!vW-mQ11!y',O5!x:45!x]+!#JC9!sD&!#BS9!sD>J!t$@K!sD+!{K$fO!#Rl?g!tq@g!tq@g!tq@g!tq@g!}>1hQ1i!tw/!zReTfSfRfQfP!xDDnQ1j!#P47k!v:@l!v:@l!v:@l!v:@l!v:1!sD/N!sD+!{K$mO!#NEZR!{]'!v=Do!u^@o!u^@o!u^@o!u^@o!u^-!sA/Q!sA+!#NEqXfWfVfUfT!v1Dp!sn@!z6&fO!#:$B!#O26n!w4@!tD>U!{X'!u4Dq!wy@q!wy@q!wy@q!wy=q!wy6!uVPV!uX'!uVDr!uV@r!uV@r!uV@r!uV=r!uV2!zOg\f[fZfYfX!uiDs!sn@!{=&fS!zOTIQ1p!vl@!tD>Y!|_'!u4Dt!wY@t!wY@t!wY=t!wY4!u6PZ!u8'!u6Du!u6@u!u6@u!u6=u!u60!ygg`f_f^f]f\!uIDv!sn@!zU&fW!ygTJQ1s!vL@!tD>]!{w'!u4Dw!w9@w!w9=w!w92!tnP^!tp'!tnDx!tn@x!tn=x!tn-!y#gdfcfbfaf`!u%Dy!sn@!ym&f[!y#TKQ1v!v+@!tD>a!{7'!u4Dz!vq=z!vq0!tNP!tP+!tND{!tN={!tN+!x?ghfgfffefd!taB!sk@!y&&f_!x<TNQ1y!ua=!tA>e!zI'!tAC!vK'g00F6S1|fkfjfifhfgO5!t6$2g00GbS1}Q1Xf0O2S1~Q1Wf0Q1HO2O2S2!u%&g00H>S21!s[$!#?a@mfl!t5%!xVC22O1f1O3Q1XO3!$%%$i211hpB1121Q1|!wd'fc!t|%!t['Q!tVHi!xM'!vCD!tS2!tN'!wV,g00IVS23flg00K1S24!$$Q&!$%%$25g00KNS26!s>$9O1Q1<O2S27O2S28O2S29O!#7l&!s}0KnS2:flQ!sP%;O!#>z&!sK0MGS2<!s1%N`S2=!uy$!s\$!t>+g00P8S2>Q1@!s9$:O1O2S2?O2S2@O2g00PUS2AQ2@!sX'O2S2BQ1XO4Q1XQ!s1%5S2C!tQ6Q23flQ24!t>-Q!t9,!$$k$!v#&DO1!yN%E!sB$>O1S2FO2S2GO2S2H!u{6Q!uF&!uW&Q2S2Ifq!$+Q,!$%v&2!$'~%S2J!s/'KQ2FQ1M!u9$g00RSS2L!u>$g00T1S2Mg00UQ!uh+1S2NO4S2O!#6?'!tU/<!s+$Ifr!$,u08!s/'S!$':'2P!s/'Q!tO$P!tO'VhS2R!vg&S!~67!t3+s!uW1!s%+=!s+1!u+&TO1S2UO!$-s-2V!s/'W!tR$T!tR'XFS2X!tR&Y!#6&'!x;1nQ!zS%Z!wV8:fn!zN&[!x{8<!w|-!sR$@O2Q!yb7\!yb:nQ!x}%]!x}B!vG%!xT0Q!xO&Q2MQ!x;%^!x;@tQ!wj0Q!we+_!we@uQ!vu0Q!vp+`!vp+!#4=3!v62z!v6=a!#3w9!syCv!sy=b!sy8g00Ye!#;lFg00[DS2cg00\jS2d!}B%]JS2e!#67$25O2S2fg00]gg00_Hn010!s#$20000S2gQ23fy!xG&hQ2G!t&$X!#6u%Xg00`iS2if}!{_$CO1S2j!t~$g00bBQ1@O1S2kg00cXS2l!{c/mQ27Q1<Q2A!s/$!#4l+nQ23f|!{1&oQ28Q2:f{!zy&pQ2a!v@$@Q2?Q2Bg00d6!sj$>Q2?g00dSS2qO2!sw,Q2qO2S2r!s\$AQ2q!t:/sg00f3S2t!u7&!~z-2UO1S2u!t{%v!s,%w!uQ$!uy%Q!s[2!sa'!~4%xO1S2y!~5,z!s`+!tB$gLS2{p,2lvO1g00i1S2|!s5&!#:e+g00jUS2}!sN,l9S2~!s5&!|`3}!|`-S30!|c-S31!|f+32!sR%!#80'!#6t'33!}F+!sz/!|u834!sl3!#69&35!sV+!sl/!}+836!sl3!#5S&37!sV'g00m]S38!w49!#6d&!w0%S39O!#6J-3:!w;$O1Q!sf8!s`$!sY3;!sY@!#9--8Q!xS$3<O1S3=!sl/O1S3>!sn'!uX/!sn1!s[5?Q25!sR$BO1S3@!ut$o5S3A!si9!sl%<!sl1O1S3B!x8+!u<5!$?],!{<&3C!sb/D!vRB3CO1S3E!sW,F!sW&g010VS3G!t<2!sQ/H!}1'!y}&E!x|$4!}M$E!}M,!s0$!#?b'3IO2S3J!}'&!s%1p,2b0g0126S3Kg012XS3Lp,2bwO2S3MQ3KQ!s6%pO2S3N!s6,hO2S3O!s6,bO2S3Pg013kg015Lg0171g018Pg01:!$G4$Q1XO2!s'$g01;Y!s,$=2O2Q2d!{O$fg01>Lg01?j!#6D0O2S3QOrS3RQ2cQ!#6Q$t!#6Q$3S!#6Q3Q2ifxQ!#6D%Q2kQ!#6$+nQ23fw!#5p$3T!#5p%v!#5p$3U!#9M2u!#9M;3VQ!#6A,Q!#5r%sQ2tfxQ!#5;3xQ!#4l/Q!#4g'Q!#4b5Q!#4]'Q!#4X;x!#>:A3W!sL%!#4@6x!#4@:X!sZ&!#4-5x!#4-:Y!sZ&!#3t'!{[&xQ!#3A2xQ!~x3xQ!~B0xQ!}t%3@O4Q3AfxQ!}<4xQ!|k3xQ!|L+Q3GfxQ!|09!{c?Q3MQ3NQ3OQ3PQ!y|%Zg01AJS3[g01AdS3\!z4%g01CJS3]!z/51X!y}33]Q28Q3]Q3]Q!y@8!t[2!y+X!t,%!s%/!sv+!s5/3]!u}WO2Q13Q!ur$g01DhS3^Q3R!tD$g01FHS3_!s6$g01H2S3`!s3'IWS3a!s3'K8S3b!s3'LVS3c!sj%1Xg01N6S3d!sC'OVS3e!s3'Q:S3f!s3'RZS3g!s3'T:S3h!tV-UZS3i!s6'!s9%W?S3j!sV'X^S3k!s3'ZAS3l!s3'[dS3m!s3']GS3n!s3'^kS3o!s3'`PS3p!s3$S3q!u-%b6S3r!sF'c_S3s!uK-eAS3t!sC'fdS3u!sc&vg01hIS3w!sC'j3S3x!s3'k[S3y!s3'm:S3z!s3'n\S3{!s3&20@S3|!t<%!xkLg021dS3}!sj'3IS3~!s3'4kS40!s3'6LS41!s3'7mS42!s3'9QS43!s3';2S44!s3'<RS45!s3'>2S46!s3'?TS47!s3'A8S48!s3'BZS49!s3'D>S4:!s3'E`S4;!s3'GBS4<!s3'HkS4=!s3$OrQ2cQ3^Q3Z!u}&_!s1&`!s-&a!s-&b!s-&c!s-%1XQ3d!s9&e!s-&f!s-&g!s-&h!s|,i!s1,]Q3j!s4&k!s-&l!s-&m!s-&n!s-&o!s-&p!tB,r!s9&s!s9,t!s9&u!s-&w!s-&x!s-&y!s-&z!s-&{!s-&|!s-&!~WL3}!sX&~!s-%40!s-&1!s-&2!s-&3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=!s-$OrO3e!#3N$g02JIS4>!x2$Q4>!sF%3S4?eQ4?eg02KhS4@!#Q,0oO2S4A!s4&3TO2S4B!#Pr$12Q!#_x'!#SE&}!#=o$4C!#q_$S4DQ1Wf1Q1XO2S4E!#PP03p+01@!sX&Ff2O3!s@+fz!s=$f2O3O3S4G!#PH'!#PN&0g02LCS4H!tX$F!s+$3Q10!t[/x!t%&IO2O3i221zpB0122Q!s\4Q1Ff0O3!sE%S4JQ3[!s<%O2S4KQ4Bf8O6Q4Af?O6Q10Q4DQ4Eg02LaS4LQ4Gp-0p-0Q10g02M@S4Mg02M`S4N!|G$NLS4OQ!s3'lS4P!sj$!s+,g02OJS4QQ10O1f1!s;,hS4RQ10f1O2f1Q!sG&O4O4!s4/!s2/g02PFS4S!s5$g02PdS4Tg02QHS4U!s;'R3S4Vg02RRS4WQ4Wg02S2S4Xg02SRS4YQ!sQ&Q4VQ!sG$Q!sB$T6S4!$[@$2TaS4!v@$2uO2S4\g02UDS4]g02UkS4^!v[$!xa$_!tb$VNS4`O7g02VnS4aQ4WO1Q4T!t7:WPS4b!sB7Q!tj9Q!te$Q4_g02X4S4cQ4\O4Q!t@&X[S4d!s]7f3O6O7Q!t]+!sK94O6S4eO8O8g02Y?!sJ,!uU$fg02Yaf0f2Q3[Q2dg02ZSS4g!#=Q$!s6$[3f0f2O2Q4gO3!s7$_!v=%f1O3O4S4hi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!zl$6i274__p!s4%7i284__p2!s4$8!zU+Q1Y!}e$}!tE%2S4if2O2f4!|f46!s+$7!s+$8f0Q1[Q1Wf3!|c+p+01A!|f$O2O2f3f1f2O5i297__arith!tr$9O2i2:3Hlt!tW$:i2;2H!$au$;!$a{$!y,$\>S4jQ1ZQ1!#:^$!s-$ZO1O3eQ!#462aO2S4k!#46&VO2S4l!#46:!#Jb0{!#Jb;4!$64%S4ng02][S4o!#]z>}!so=p!#4l-!s\1x!s\;!#53$!#504!#4M&!s+%!#5'0bO2!#4U&!sM5Q1H!#4t-q!#4t&HO2S4rQ4lf6O6Q4kf=!#4t%nQ4og02^7S4sQ!w1+4pO2Q!vv&!yG$3O2S4t!xv$f0O2O2!t0'uf1Q1Hf@O6!sS,!vm$vQ1Wf2!#q_&4w!tz'X!uI/!vL&af4!u~%!uK/!sO,!#r[$!sE'!uH&!}2$x!w69y!w6<3O3f4!u:&6!sc9~!sc@5!sc'!{K$;i2<2_H!th$<!{B1Q4j!vh$o!#cR&I!{F$S4y!s1$!{I:pO2S4z!{I'UO2S4{!{I;:f|!#S:$4|!{&'}!}c$!z}/!uF$!sK$~!z^/!vB$7!#<L&!z?Q:fw!sy%50!zI74qQ4rQ4{f7O6Q4zf>!z$&!tj%!tm3!#>>%7O2f3!tm/z!s:+O3f0!#W/'0i2=2Hf!tB$=!w=-!w7,!#gc+G!#3W%G!w400Q20g02^SS51!sV1X!#w_+!#X-'{Q2GO2!#X'6!u/&!#X-;~Q28O2!#X'%}!uD$!z$3|!#3S;52Q!#Qf72t!tE&!#X'$S5!#X-+!s?&!#X1$S54Q1!#X4g!s}&!#X7>!sL+!#X75!se&!#X:6!s],!#X:4!s]&!#X=6!s],!#X=1!s<&!#X@0!s;&;!s;7!#XF,!s8&!#XI-!s9&!#XL1!s<&D!sv7!#XR,!s8&!#XUe55!#~?$S56O3S57!#qI21[!~x$2Q4i!#H5%HO2O2Q!{C<GQ!sy'O3O2!$$f&>1p!sz$>!|/%!#7&02!#4'/FO2O2g02_oS58!~z,XO!$1h$}!s3%2Q1[!#4D$!~~'@!#8o'!sF$S59Q1W!s4$!sx$S5:Q!sv'!sJ&3S5;Q12Q59!ss$S5<O2Q4MQ4NO1Q!#Gu%!#Fv&Q!#Fo%Q!#DeXQ4cQ4_!#D`%!sSE]Q!#F_%FO2!s[&O7Q4fQ4!#A3$3!#C<$!#C3$Q5:f0!#AJ$g02`IQ5;Q5<Q4xO3O4!w]&52f1O3f3f1!#:9%!w;&!vM$56O2Q1WQ56!vJ&!vG,56!w@-!s4&!wA,eQ57ei2?2Hh!wL$?!s+$!yN+!yQ$4w!yB?!#5_'|!#fg$5=!#5b:A!#5b:4FQ28Q4~Q4pQ!#5'=A!#f03!s<&!#f3o!sz&!#f6?5>!sO+!#5$9A!#f<95?!s`,!#5'8A!#fB95@!s`,!#5-5A!#5-6A!#5-6A!#5-3A!#5-4A!#5-7A!#5-6A!#5-3A!#5-fO1!#?`$O2!#=s'100!#=m,>O4g02`c!zX33R!#Am6hO2S5!#WH'SO2S5!#WH=z!{2&!#WH&5D!#?~25=!#W10w!sX$!#AcB!#W%8u!t<&E!#Ac4FQ4JQ4KQ5Bf5O6Q5Af<!#Ac$!t`&!#Ac13f}!tV%!#A`,3fx!s:+!#A`,!vk1!#AZ<J!#AZ%J!#Eh:3!v?$F!s4'WO2S5G!vy;!#p-0~!|vCH!wF'I!#:Y$2LO2S5J!wP1>!wP/!t/1{!t/A!wuCMQ!wu5!t/1y!u8CK!xB5!s|,Q1M!#K}4MO2Q5Gf4O6Q5Ff;!x]&IQ5JQ!#N?-5>O2Q!#Ms$M!#Gh$2Q!#Mi'MO2O!t>'!$/3%2bBS5LQ2eQ2Mf3O2S5Mg02b`S5N!uH/p+01B!$&?-5O!uN-S5PQ2MO!se$QQ2N!wI'Pf3O3S5R!#x]0!v\/!sO%32!#O-5!#yL$5LQ5MQ!t[1f|!tX0S!tX0T!tX+U!tX-T!tX%V!tX:!t;,!v#%4O2S5WQ!uz5C!tH0X!tH0Y!tH+Z!tH-Yf4O3!tE1!xK-!ua3Lg02d8S5[!#SB&5\g02dUS5]f3Q2>Q1Xg02e2S5^!tJ%!{n%_!s,%`!u$&5O!~4$!#J&$1!s8,S5a!$4N15b!uz4ZQ2N!#MO,!vG%!tp,!v4'31!ue+c!ue,31!ue5!uc<!t}+S!t}4!s8$S5d!t}3e!t}8!v_/Q!vZ%!x0$fQ5]f4Q!v='g!t>'X!z,$!t>/!s8$S5h!t>1!s401!t4'c!v?6!~'3!}B%OO2S5i!u%4!vd%!tx&Q2MO2S5jQ5]Q2M!#Xr$O2S5k!uN1g!s+$!uG&!t,&XO2S5l!sW%Q1XQ!u53S5m!u89!tO+!tD&!#7K&1O!$e+&!tJC30!sQ+!vc+30!xj5S5n!tQ1!vG9SO2S5o!vG=!tv'!ud+2NQ!uS;!vW$!tECM!t:4!w6>!w[%S5pO2S5q!ug+g02eOS5r!sw+g02fhS5sp+01DQ2>Q2KQ24Q2Ff0O2S5tO2S5uQ1X!t[&0O3S5v!z7%w!z7G!w}:!tP-Q5sf~Q!t34xO2S5y!xID!sI+!{~,x!tm%z!tm?!vzE!u/5M!vp%{!z%AM!{B-!v@H!x3/!wo$!u0Ig02hAQ17Q1DO1S5|f3O!s:$cS5}!u@&!s;$3Q2e!s0%!vg$!s2$4!$4o$!sO/5O3!uv2f1!uN$!~N$5|O2Q5]Q5|!u}+~O2S60!#4w87O2S61Q5]f7!#8N$Q!#8I$17Q1LO1S62O2S63O2S64O2S65O2S66Q5LQ!s\'1MO2S6!sn$8O2S69!xN-!yQ0p+01G!yT3f7!~246:!wD8!u8/!t3AB!t3G;!wr3f1!w%,6O3S6<!#pF$Q5~!#pA&Q4gQ5~O3Q4s!s4&2d!wQ/f!w':9O2S6=Q5]f9Q64!xL$5LQ!s8'!zF'S6>!uL?I!uL49O3S6?!zwE!te/!t20v!si%@!{'Ai2@1b!tC$@!#D\%2NO2Q5~f0O6i2A1HpB212A!}K3!vK%2S6AQ2NQ!xD;!sC%!wT4ei2B1e!tD$Bf!#xj$iFQ6<!s0%_S6BQ2dQ69Q4gg02j;S6C!wj&!s:$!#Vy%!s7%6!s7$S6D!s7'8!s7&EO!#[y$jTS6Fp-0Q6C!#tF$g02k6S6Gf0f1O2i2C1y!tY$Ci2D1x!s1$DS6Hg02kTS6I!s~&!xa/!{q$JQ5]f8!xa$S6KO2S6!sH$!s>'!|H%!s'$NO2S6O!u/3L!tv&P!s7'N!s7&QO2f0O7i2E5lemma!t`$Eg02lJS6RQ66Q68O2Q6CQ6D!sv-1!se&S!s7'5!s7&T!v#&lkS6U!uy%p-0i2F1BpB112Fi2G1A!s1$GS6Vg02mZS6W!sP+!#L5$!t>$!s;&!s2$CO4S6XO4S6YQ12g02nAS6ZQ!s_112F!s_2g02o3!sI+Q6GO4S6[O4S6\O4S6]Q4`g02oQS6^!so7Cg030D!sq%O2S6_Q6XQ6\Q!sT'!sK%Q6_!s+$[Q!xi'Q6HQ6IO4O8O8S6`Q6P!vY-J!vH&a!s7'K!s7&bO2S6cf0Q6QQ6Qg0311S6d!u?'31!s1,2ZO3S6eQ6QO4O!#R_$EQ6RQ61Q65!wt&EQ12Q!wf,7!t3&f!wf%33JS6g!uj7\!s^$U!sA2!w]'Y!sD$ZQ!vY$Q6`O7S6hQ6cQ!tw'Q6eQ6cO4Q6Q!sQ$!u\+M!tO&iO2S6jf0O;!u-17!u-&S!#va%7O2O2Q6UQ6V!tE5Q6c!#as'!|/%kQ!v^%l!sM$aQ6kf0Q6b!s%$!ti/bO4O6Q6j!sw$kQ!t]%m!s[0i!s%$!s[/iO4O6!w/'g034ES6n!ts&!sJ$TQ1Wf7!#78&!u'<l!tD&1W!~&+oO2S6pQ!wR9X!sh'k!t^1kO4S6q!uR$of0O;Q6m!s%$!sJ/m!y1,g034eS6r!tp&!sH$f!u$%!#Sp%!xy?hQ6p!t%1pO4Q6m!uB/!#4-$s!sp<!u?/q!v}$sf0O;!xr,r!tZ&g035ES6tQ1XQ6!#g-&2!#je%!#?$$u!#8l%63Q62!$tu'}Q6!$Nq$S6v!sG,1X!$zy%63Q1!~d'1!$42$35gS6wQ4Ng036GS6xg0373S6y!sD%7\S6z!s1%8EQ10Q2l!$\;&6{g038fS6|!sF%9OS6}Q!s%-g039nS6~!$Rm%70O1S71O1O2O3Q!t/$Q!sb$Q70O2!s1&6~O2O3S72O3g03:MS73O2S74Q!tr$Q74!#m-&O3O3!#m2+!$5v$RQ10f2!$5V0S75!#mI+!$3L93;9S76!#ly8!#m|9e!#mRA!#[K$!$a4%2S77g03;]S78!#mg%!x3$79!#mj,!#o5U79!#o51!$4E85O6S7:!t4%!$6NA3<D!#pdU!uH$5|O2Q78!uq'9O2S7;!uV'6!tHB!u^B;Q4]Q!vL+!srD!#rx[!u#+S7<!taG!#r{%M!#r{,S7=!tn,b!tnO!tAHg03<h!u#&77O3!tF->Q7=O7O8!s$%!#tS:pB!$8X$H4__x!#wZ$!$-U$7!s+$!$8V-0!#3}$f!%%U%f1!#3p,6v!#Ml%!#IY'1O3Q1[!#;h%1Wf2!#4h$12Q!$2n%!#6d&!#uH,f4O2S7?Q1Wf4!#MD$f5!#PR&2Q!s?'!#IF&!#f`1!$:'6H!s+$!$:1,!u/&1XO3S7@Q6uf1f:f2f3f8f7O8!#wT$i2I2z!s2%Ii2J2H!s2%J!tE%!s$&4Q!#Ky'69!#Ky?1XQ!#Jd2!sB0!#J=1!#KG%@Q4xQ6Of0!$39%!#Iu31\!#Iu$7!#Iu>7!#Iu<K1n!t7$Kf0O1i2L1rn10212@12L01021112B1112K!tN$@!s+$L!tT35MQ5{O2S7B!#NY0`!s+$\Q5]!xX+O2S7C!#N@>C!#N@0S7DO3S7Ef3!#Pl2!ua9!tP-!t6=f}!t33FO3S7G!t3CO3e!#ZN%7GO2g03=KS7!#Y#&7FO3O6!sF'EO2Q!sA,D!sA%!vT5!#^V-!%Qm%!va>!sI+1XQ!#g,2!v,8!t46o!t4Eo!t4-d!v-I5T!v-$>hS7I!s6$!#l?-!v4+5PO2Q!sG&O!sG2!v:/QQ2NQ5b!uI9U!sC$e!tX55Vg03@ES7J!tP2f3O6O6Q5RQ!sA&O!sA3!y;%!#r_$5T!#sJ'3O3g03AbS7K!s@+f3Q2N!u%$!s[0P!s[/Q!sV&P!sV/!$>2$!z/$:!s+$!$>+21Wf0Q2L!$/[%0Q1K!#wF%K!#wF;4O2S7L!s4'XO2S7M!$FS@If~!$$N97N!}V'O!#w8%RO2S7P!wa'!|V%?!$F#4If{!sy9!#w&BP!s+$3!#w&/!#v|,!tt9Q!#vt4!sn,Q1P!#vt4!z3$Mf3O6Q7Lf:!#vt$7OQ7P!#vt0?!#vt'P!$F`$!#vt,P!v8%R!#rK4!|E+!#`g-2R!sV%S!s,%T!#t4&!#w&&!uQ+S7U!#pF2!s8%S7!#u>1S7W!vM/!#ku%4!#vs>!tF-f|!tC0X!tC4!s8$S7Y!tC3Z!vz,!uk0!#f]%!uX'[!uX0C!t;0\!#q`2!s8%!t81!#vN3!xD/!uH,[Q5pO2S7]!#8%3!sU$!#k~-QQ5tO2S7^!#`^04O3S7_!tK1!t/1!#qZ3!t/0f~Q!sy2S7`!|H%!uZ0`!t8%!#7L1!u[K!tR-PO2S7bO2S7c!t/%!u4:!v2%!t?<!#`Z$!zq=17Q1OO1S7dO2S7eO2S7fO2S7gO2S7h!s\/!t`%iO2S7jO2S7kQ4gQ!#aP'!s5$!#_G-7h!#X,$7l!s7'j!s7&m!vQ$!#[`0Q!#`t/!y|'!tX$nO2S7oQ7cO2S7p!t43o!s{&q!s7'c!s7&r!#`U$!u}$EQ6RQ7hQ7j!#UB$7l!sh,5\!sW&s!sh'g!s7&tO!#Wa>7q!sj-f!sY&u!sj'n!s7&vO2S7wf0Q7rQ7r!#V3/7r!#]A05\Q7g!tn&mQ12Q!t`,i!st&xO!#WAD7w!t41wO4Q7r!sv$!tl+b!sv&yO2S7z!#\h05\Q7i!tU&sQ4!|Z${!u|=w!#Hl%!u`%|Q6ZQ7uQ7?f0Q7vQ7v!t[1vO4O6Q7z!s['!tO$}!s[0yQ7y!s[1y!#\Z-Q!#\U$3O2S7~!ts$!#Jp%7f!wuA|!#Je-!yp$80O2S81!#Z?A7?!t\1?O4S82Q7vQ80f0O;Q7}Q7}!sJ1}!xH/r!tk&!t{$x!#Lm%PO2S83!x;D81!t#081O4Q7}!u@/!sp%4!#\VC7?Q82Q7yQ84!#\V2!t]%Q!#\Q$7d!#\Q1!~w$85!#4\%7eQ7d!#\Q,7d!#\Q$86!sG,!#\Q'7e!#\Q1!#ZX%6x!#[9&z!s+${!#[B&!#[U$7!s'$3!$I-+O3S87!#[#'!#ZcCQ!#Z^p77Q!#ZI'!v'%8!#ZI`88!#ZI0!#Z-G!#W%F!tg+!#XdY!#X7OP!#X7-89!#X7B7>Q89!#W9&!#W7@!s+$!#W/L!zN,86!#W/&W!s>%2Q7R!zg$!#Vw+!#VX$4!#Fr%8:!sB&8!s_$!#VNO7@Q85f1f6f2f4f3O7!#V?$!#V9$!#V3@7k!#V3B!#@r:E!#?l2f5!#B12!smG@!smE!#W1-7p!#W1<7TQ7jO2S8;!t??C!t?1S8<O3S8=!#T$4!t#&!st=f}!sq3>O3S8?!sq5!#Q]+8?!#TE+PQ8>!#T`,8=!sA0<!#T`67T!#A>/!#U@$UO!#D',!#I+2!sbBX!sb0Y!u,6!#6J$WQ7ZO3e!#N6/7!$?`$!#N%%3O3!#R<%!s>-!#R<0!s\%U!s\:U!s\2!#QeIR!#Qe+N!#Qe%N!#Qe;6O2S8@!s4'YO2S8A!#QeE!$RS78B!}q'C!#Qe%XO2S8DQ!#Qe/@!#Qe9!sy7!#QeBTQ1!#Qe>!tt9!$Nw5!sn,Q1T!#Qe4TO2Q8Af2O6Q8@f9!#Qe$8CQ8D!#Qe0@!#Qe'T!$O`$!#Qe,T!v8%F!#QeJ!zF$S8G!s,%H!#Qe2!uQ+S8I!#PH2!s8%S8J!#PH18K!vM/!#Qe%6!#Qe>!tF-f|!tC0L!tC4!s8$S8M!tC3N!vz,!#Qe6!uX'O!#Qe2!t;-P!#Qe2!s8%!#QeBT!tH68O!#Qe$8Q!#4s3!sU$!#Qe-W!#Qe$8R!#Qe48S!#3[:8OQ!#Qe:!t/&f~Q!sy2S8TO!#Qe38T!t8%U!#Qe@!u[;!tR-TO2S8VO2S8W!t/%!u4:!v2%!t?<!#QeFRO1S8!~T$YO2S8ZO2S8[O2S8\!#6i/!t`$]O2S8^O2S8_!#Qe/!s5$!#PW-8!#Om%8`!s7'^!s7&aO!#QeI!tX%bO2S8cQ8WO2S8d!t43!#QT%8e!s7'W!s7&f!#Qe28\Q8^!#JT$8`Q!#Ou-8[!sZ&gO!#L`>8eQ!#O[-8!#O[%8hO2S8if0Q8fQ8f!#J~0f!#QI38[!tR&a!tR1]!st&jO!#QID8!$+k08iO4Q8f!tl1V!sv&kO2S8l!#QI38]O2Q!#Q>=8i!su$?Q!uU%m!#Pa-8hQ8h!tP1hO4O6Q8l!s['!tD$n!s[0kQ8!$,:08k!#Q>/!#Q4$8g!#E,$8Z!wRA!#U#$!#Nr%!y?%oO2S8p!#NuG8hQ8!$-U$8nQ8n!te1n!#P{28Z!wy&j!#P{%!{p$q!wmE!$-S08pO4Q8n!u//!sp%r!#P{I8kQ8r!#P{5T!#P{'8X!#P{1!~5%s!#3r%8YQ8X!#P{,8X!#P{%t!sG,!#P{'8Y!#P{2!#PB~!#PBM!uJ%u!#PBau!#PBzu!#PB~!#PB1T!#PB/v!#PBFv!#PBw!ym,8t!#PB-!zO$8F!s?$!#P%'qO!#P%Vs!#P%X8_!#P%O!#?6,E!#>02!#P%M!sm-@!smE!#P%-8d!#P%<8HQ!#<j$w!t??C!t?1S8xO3S8y!#P%<!st<f}!sq3zO3S8{!#P%?{!#Of+TQ8z!#P%-y!sA0x!#P%68HQ!#OE38I!#BG-!#GH2!sbBL!sb0M!#P%:8KQ8N!#P%28LQ!#LE,!#OK+!s>-!#P%58I!s\:I!s\2!#P%IX!#P%+Q!#P%%Q!#P%'!{N%1!#BK&|!{Q&1\Q2dQ2dp-!z\$[Q4on0112@!up'!sx$Bg03C>Q4gf0O6S8}!sO$!$,l&54Q2tfz!$~:&O3f0O2!zV%i2M1E!sh$MQ8|!sV%g03CZS8~!%$<%5C!%gs7~!%$/;CQ28Q4|Q4m!sQ$!%g66~!%g64~!%$%c5H!#R|$!%#L,7N!s9&!$~}+8B!s9&!%eu2~!%eu3~!%eu3~!%eu0~!%eu1~!%eu4~!%eu3~!%eu0~!%4Fg90O1Q!wy,E!wy8y!wy<IQ28Q50Q2b!wy<y!wy5y!wyeK!#V%$!wy/Q!s9&!wy-E!s9&!wy3y!wy4y!wy4y!wy1y!wy2y!wy5y!wy4y!wy1y!wyi1O1!#YS&eQ8|Q!}l33!}l&!w=%!}l/!}g5E?S92Q!xt$92Q!t%11}Q3IQ2AQ3I!%ud+O2S93Q4LQ8|p-0!%7mD!#A|U!#@h$3IO2S94Q4cg03FcQ10Q94!#A+&!t\+3!#BI3!$H382O6!#@~A7p-0Q93f1!#?q,7f0Q1[f1!v^&9O2!%'7&}Q2qQ2sO2Q8|!vN&S95!s>&3q!s>/Q!s>,v!s>0!x%/8|!wl7!sR+OFi2N2Z!#8T$Ni2O2Z!%U}$Oi2P2M!#B~$Pi2Q2M!#C>$Qi2R2M!uP%Ri2S2M4!s2$Si2T2M!#=c$Ti2U2M!sz%Ui2V2M!sz%Vi2W2L!sz%Wi2X2L!sz%Xi2Y2L!sz%Yi2Z2L!sz%Zi2[2L!sz%[i2\2L!sz%\i2]2L!sz%]!z[&!#=%$15!%:0+i!%Hi;fm!%Hf;9!%H_%k!%H_7j!%H_:!#4S;m!#4S4m!%y^rm!%HMCfm!%y[7m!%HG;fm!%yX7m!%HA;fm!#5c4m!#5c3m!#5c3m!#5c0m!#5c1m!#5c4m!#5c3m!#5c0m!%9vhO!&=35!%A#-j!yu=n!%O]=m!%O]+;!yu3k!yuTn!yu5n!yusn!yuEn!yu8n!yu=n!yu8n!yu=n!yu5n!yu4n!yu4n!yu1n!yu2n!yu5n!yu4n!yu1n!yum!&DJ2!%VW-k!yu=o!yu<Z!#4l%m!#4l%!$M4$!yO7o!yO5o!yOso!yOEo!yO8o!yO=o!yO8o!yO=o!yO5o!yO4o!yO4o!yO1o!yO2o!yO5o!yO4o!yO1o!#C'h6!yR:J!yR'H!yK8p!#4B=o!#4B+[!#4B2m!#4BSp!yq5p!yqsp!yqEp!yq8p!yq=p!yq8p!yq=p!yq5p!yq4p!yq4p!yq1p!yq2p!yq5p!yq4p!yq1p!yqi7!#;<9K!#4E+m!#4E<q!yx>p!%cs-o!#4L%\Q!yY;q!yY5q!yYeOQ2Ifq!y,8q!y,=q!y,8q!y,=q!y,5q!y,4q!y,4q!y,1q!y,2q!y,5q!y,4q!y,1q!y,i8O!&k9+!y,/N!y,']!x~8r!x~>q!x~/p!#H:7o!#4#Sr!yL5r!#4#rr!#4#Dr!yx0S!s9&!yZ6r!yZ=r!yZ5r!yZ4r!yZ4r!yZ1r!yZ2r!yZ5r!yZ4r!yZ1r!yZi!&Kw%!&lW5!#3a'o!#3a<s!ya>r!ya/q!ya8p!yaTs!ya5s!yae^Q2Ifs!#4/7s!#4/<s!yS0Y!s9&!y53s!y54s!y54s!y51s!y52s!y55s!y54s!y51s!y5i:O!&u-+!#T}0!#@~&!#NI5!#:N&!#Gm5!#4b&!#A\5!zI'!#;+5!tU'!#5@<3fp!zd=t!zd>s!zd/r!zd8q!zdTt!zd5t!#5Grt!#5GDt!{80_!s9&!#5G5t!#5G<t!{85t!{84t!{84t!{81t!{82t!{85t!{84t!{81t!#OFl!#5D>q!y^=u!y^>t!y^/s!y^8r!y^Tu!y^5u!y^su!y^Eu!#5p7u!#5p<u!y|0`!s9&!y^3u!y^4u!y^4u!y^1u!y^2u!y^5u!y^4u!y^1u!y^m!&q#84y!&pVJ1IQ91!&}~;!'+vH3RQ3ZO8!s[$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]e!#fM32!#8N;!'%4>n!'&f&!'+QG!#985!t'?o!t,'!''iB9;!#9};!t-?p!t0'!t-D<!#:j;!t-?q!t0'!t-D=!#;W;!t-?r!t0'!t-D>!#6#;!t-?s!t0'!t-D?!#?><;!#?><<!#?><=!#?><>!#?><?!veXt!u_'!{&H!vbRu!t,'!'5ZJQ1!'3HR}f|f{fzfy!wmD@!#4K;!tBSyfxfwfvfu!'4dZ!#5dH9@!tT@!tR&ft!':rC!tE$!#6N~f`f\fXfTfPfLfKfGfCf?f;f7f3f2f1f0O!%7V$N!s+$O!#x=$!#x7$!&31$n211100001012!$4N%!sF$!#yD$R!sLHS!sLHT!sLHU!sLHV!sL?!#{R'W!s+$X!sxHY!sLHZ!sLH[!sLH\!sLH]!u`Ci2^3gb'!sS$^i2_3gh!s3%_i2`3gp!s3%`i2a3gw!s3%ai2b3g0!s3%bi2c2g!%bW$ci2d2g!&8;$di2e2gp!s2$ei2f2gw!s2$fi2g2g!tq%go").
Qed.

  Lemma dFg_DQg g0 gw gp gh gb g0' gw' gp' gh' gb' :
    DQ (dFg b0 bw bp bh bb g0 gw gp gh gb cs wr 15 8 lv st 8) (dFg b0 bw bp bh bb g0' gw' gp' gh' gb' cs wr 15 8 lv st 8).
  Proof.
    exists (fun i => i < 0), (fun _ => False), (fun _ => False), 0, false, false.
    split; [apply dFg_RELg|]. unfold WHI, SYMB, HWI, dFg. proj_cbn.
    split; [intros i Hi; lia|]. split; [intros _; lia|]. split; [intros; lia|]. split; [intros; lia | apply HWI4_look0].
  Qed.
End FactsG.

Section Facts.
  Variable b0 : blk.
Variable bw : blk.
Variable bp : blk.
Variable bh : blk.
Variable bb : blk.
Variable cs : cstrm.
Variable lv : Z.
  Hypothesis Hlv : 0 <= lv <= 9.
  Hypothesis Hain : 0 <= cs_avail_in cs.
  Hypothesis Haout : 0 <= cs_avail_out cs.

  Section One.
    Variable g0 : Z -> Z.
Variable gw : Z -> Z.
Variable gp : Z -> Z.
Variable gh : Z -> Z.
Variable gb : Z -> Z.

    Lemma dFg_INV : INV (dFg b0 bw bp bh bb g0 gw gp gh gb cs 1 15 8 lv 0 8).
    Proof. apply dFg_INVg; first [assumption | lia]. Qed.
  End One.

  Lemma dFg_REL g0 gw gp gh gb g0' gw' gp' gh' gb' :
    REL (fun i => i < 0) (fun _ => False) (fun _ => False) 0 false false
        (dFg b0 bw bp bh bb g0 gw gp gh gb cs 1 15 8 lv 0 8) (dFg b0 bw bp bh bb g0' gw' gp' gh' gb' cs 1 15 8 lv 0 8).
  Proof. apply dFg_RELg. Qed.

  Lemma dFg_DQ g0 gw gp gh gb g0' gw' gp' gh' gb' :
    DQ (dFg b0 bw bp bh bb g0 gw gp gh gb cs 1 15 8 lv 0 8) (dFg b0 bw bp bh bb g0' gw' gp' gh' gb' cs 1 15 8 lv 0 8).
  Proof. apply dFg_DQg. Qed.
End Facts.

Definition ISTRM (z : zstrm) : Prop := zstrm_okP z /\ zs_total_out z = 0 /\ zs_total_in z = 0.
