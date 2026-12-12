(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 ddfdc360442da2a7a99e79fa11e7458d *)
                                                  
(* gzio c3: the snprintf sink in the source's FILE layout.  While vfprintf runs printf_core on vsnprintf's
(* reloc_lits: moved to the unpatched link (inv3) *)
   FILE, the FILE's buffer is vfprintf's 80-byte internal one, its write function sn_write and its lock -1;
   close and seek are 0 (vsnprintf zeroes the FILE), hence [file_cells_cs 0 0].  The sink's state is the text
   written so far; [OUT_sn] (F_printf_iface) promises nothing past 80 bytes, so only fwritex's fitting path
   runs (F_fwritex_gen.fwx_fit_cs).  The statements are the source's sink lemmas, over this layout. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import SFModel Arr ITree Nodes Decode SysStep Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require Import Printf_lib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import F_memcpy.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require Import F_fwritex.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require F_fwritex_gen F_printf_snsink.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_snsink5 () := KReplay.lz_vm "##L@I47Corelib4Init9Datatypes4list00!sF=prod!sF/7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!u?<6option00C;9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only7PlainE01P9F_snsink57SnSink58SINK_snf!ta25Logic2ex!w<4!s@%3and00C9!ttm3Lib4Step8rw_cells!t+s5Image5psegsC:!v~w6Layout=file!u:%_cs!yk>Z01C56Stdlib6ZArith6BinInt1Z3add!sa@!z%H1!vco4Spec6Prelim7zlength!yN:q00!uP<4landC!}D@;bv_unsigne!u{-!~t82I!y=sCells4cell00K!t'~5!uP<3nat!xN/!sE71C!sE<app!{Fy:Printf_lib2zb!w_B!{A=2lt!{]=pow!s_>e!}o~ut;GLOBALS_TOP!{?9or!#5Lt5Frame5munch!t&zwmono!uH,5Lists7ListDef6Forall00!yh=snd!sC=fstK!#94:1K!#94;1!ubyB!#95&_transport!yJy?F_p!{u%!#<B$D!ve%_disjoint_from!{1<6of_natC!#3fw:!uw%sizeI4!tO&9micromega:ZM!s1';!td%!tG$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#D8<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr02!stD3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!}O:q01!va=bool!#G2-!sF81!tZA=!tZ0C!yQ<4find!w%E3!sIE1!z|@1!~by>!~b+iface?sink_frame_stmt".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].

Notation SN_WRITE := 0x2b7f8%Z (only parsing).

Lemma rw_cells_recast5 : forall m A cs cs', rw_cells psegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells psegs m A cs'.
Proof.
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

Lemma file_cells_cs_flags_byte : forall m A closefn seekfn flags wend wpos wbase writefn buf bufsize fd mode lbf tail,
  rw_cells psegs m A (file_cells_cs closefn seekfn flags wend wpos wbase writefn buf bufsize fd mode lbf tail) ->
  rw_cells psegs m A [CB 1 [Z_to_bv 8 (bv_unsigned flags)]].
Proof.
  intros until tail. intros FC. unfold file_cells_cs in FC.
  apply (proj1 (rw_cells_app psegs m A [_] _)) in FC. destruct FC as [F0 _].
  pose proof (rw_cells_recast5 m A _ [CB 1 [Z_to_bv 8 (bv_unsigned flags)]; CB 3 (Z_to_le_bytes 3 (Z.shiftr (bv_unsigned flags) 8))] F0
                ltac:(cbn; repeat split) ltac:(reflexivity)) as F1.
  apply (proj1 (rw_cells_app psegs m A [_] _)) in F1. exact (proj1 F1).
Qed.

Lemma zb_length5 : forall l, length (zb l) = length l.
Proof. intros. unfold zb. apply length_map. Qed.
Lemma zb_app5 : forall a b, zb (a ++ b) = zb a ++ zb b.
Proof. intros. unfold zb. apply map_app. Qed.

Lemma implM_get_l5 : forall {St B} (k : St -> M St B) s Q ms, implM psegs (k s) s Q ms -> implM psegs (mbind mget k) s Q ms.
Proof. intros. exact H. Qed.
Lemma implM_put5 : forall {St} (s s' : St) Q ms, evt psegs (Q tt s') ms -> implM psegs (mput s') s Q ms.
Proof. intros. unfold implM, mput. apply impl_ret_ok. exact H. Qed.

Lemma land32_mod_low : forall f, Z.land f 32 = Z.land (f mod 2^8) 32.
Proof.
  intros f. apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec.
  destruct (Z.lt_ge_cases n 8).
  - rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite (Z.bits_above_log2 32 n) by (cbn; lia). rewrite !andb_false_r. reflexivity.
Qed.

Section SnSink5.
  Variables (Fp B TOP : Z) (tail0 : list byte).

  (** the sink: vsnprintf's FILE at [Fp] writing into the internal buffer [B], the text so far [o] at its
      start; [tail0] (the FILE's last 80 bytes: the cookie, ...) never changes *)
  Definition SINK_snf (m : mem) (o : list Z) : Prop :=
    exists (flags mode : word) (rest : list byte),
      rw_cells psegs m Fp (file_cells_cs 0 0 flags (B + 80) (B + zlength o) B SN_WRITE B 80 0 mode 0xffffffff tail0)
      /\ Z.land (bv_unsigned flags) 32 = 0 /\ Z.land (bv_unsigned flags) 8 = 0
      /\ rw_cells psegs m B [CB 80 (zb o ++ rest)]
      /\ zlength o + zlength rest = 80
      /\ 0 < B /\ B + 80 < 2^63 /\ GLOBALS_TOP <= B
      /\ (B + 80 <= Fp \/ Fp + 232 <= B) /\ 0 <= Fp /\ Fp + 232 < 2^63
      /\ TOP <= Fp /\ TOP <= B.

  Lemma snf_sink_frame : sink_frame_stmt Fp B 80 SINK_snf.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_snsink5 ()) [] "#$$cp%1p%2p'2g0000S10g000Pg0010S11Q11O2S12O1g001NS13g0021S14g002OS15Q!s%1g0034S16O1O1O1S17!s,%8!s,%9O1S1:g003YQ13Q14Q!sG';O1pB1!tP$<Q1<Q10Q11!tD$4;S1=f2f0O2g005lS1>Q1:!s%$!s//0Q1;O1S1?Q1?g006FS1@g006aS1Ag008?S1Bf6p,2Fpg009[S1Cg00;FS1DQ1Df2g00;dS1Ep,1Bg00<AS1F!uO2<_S1G!s4$!uU+H!s/%O1S1IO2S1JQ!sh+=DS1KQ11f4O2S1LO2p,1BQ!s{0G!s%:!sA+!t,+!s$9S1M!s{%IQ1Df1!t'$G!s%~!un%S1N!tM'O!tl?!s$=S1Pp,5tail0O=O4Q!wp$>dS1QQ11g00?>S1Rg00?\S1SQ19f2O2S1T!uV$8O1S1UO2Q1DO3S1VQ1@Q!s^$Q1RQ!sJ&7O1S1W!sJ+X!sJ$AQ!xo%!wc$@FS1Yg00@fS1Zg00BCS1[g00C`S1\Q!s%~!s%~!s%Yg00D?!wyE!s$~!s$FS1]g00D^S1^Q1;g00E;S1_f4O1f0O3!~w$F_S1`Q1ZO1O3!yi$!y+'EQ1LQ1KQ1;f0O2S1aO2Q1IO3!z4%G?S1bQ1Dp,1BO2!s]$bQ1Jg00G[!}c'!{\$!s3$OO1O2S1c!sP$g00H8S1dg00HT!sf+g00J=S1eQ1dQ1Jp,2FpO2!s3$E!s3$!~`45Q!|^'!ub'fO2S1g!sx%!tb&d!tq$!sr&!tr%gQ!tV&Q1dp,3TOP!t;,!s6'!sh%!s$/S1h!s3,i204restpB0120O2i214mode!s6$1O2i225flags!s7$2g00JWS1if5f4f3O3g00L3S1jQ1Bf5f4!s7$MOS1kQ12!s%$eQ!v<$N0!wO$!wr$S1l!v2/gg00NM!sE/m!tg%32iv!tD$3S1nf7O3Q!s}1Q1l!w9'dQ1JQ!s^%!sX'of8O3Q1=f7f6O2!#9O$!s+5f0!#9<3?!s%$!#34&8!wx&CQ!#8s%Q!#8/'!yh$1f6O2S1p!#8&&!#741!#5;2Q!#4\%X!t001BQ1YQ1ZQ1[Q1]Q!{H$Q1_f6!{C'Q!{><pQ!{4-!xF-!x>'!x6'!uZ?9!uZ23!uZ47O2S1q!uZL!#72'SQ19f3O2S1rQ!#7X'!sI1rQ!#7M'!t`0!v2;7!v2Eq!v2HQ1if9f8!yo%!{#$9!yI%!y{%nf;!s3,of<!yc%;f:!ycG!v~1;!v~25!v~49O2S1s!v~Z5O2S1t!v~;t!v~7;!v~=9!v~Es!v~B!uy6<!uy26!uy4:O2S1u!uy72!uyE!}:$v!uy;v!uy7<!uy=:!uyEu!uy@Q1if=f<!yX%!yq$=!yW%!yq'?!yq/@!yq%?f>!yqA!vm->!vm28!vm4<O2S1w!vm74!vmE8O2S1x!vm;x!vm7>!vm=<!vmEw!vm:!t-,?!uh29!uh4=O2S1y!uh75!uhE!}7$z!uh;z!uh7?!uh==O1f1!uhAy!#?v%1!u]%!uo1Q1ifAf@!y=%!yV$A!y<%!yV'C!yV/!td$=fCfB!yVA!u+$A!vf2;!vf4?!{-$!vc47!vcE!z2${!vc;{!vc7B!vc=@O1f4!vcA!t~$@O2!vj&4!vj9!tv4!y@$|!tv;|!tv7C!tv=AO1f5!tvFA!tv+5!tv5Q1ifEfD!xG%!x`$E!xF%!x`'G!x`/H!x`%GfF!x`A!um1?O2!uj;!sF$!vg$!uq5F!uq=DO1f8!uqFD!uq+8!uq7!tX4A!tX9G!tX=EO1f9!tXFE!tX+9!tX3Q1ifIfH!w0%!wI$I!w/%!wI'K!wI/L!wI%KfJ!wIOC!uO9J!uO=HO1f<!uOFH!uO+<!uO5!t6'K!t6=IO1f=!t6FI!t6+=!t61Q1ifMfL!vD%!v]$M!vC%!v]'O!v]/P!v]%OfN!#4bEM!u,=KO1f?!u,FL!u,+@!u,3!sR4M!sR+A!sR/Q1ifQfP!u>%!uW$Q!u=%!uW'S!uW/T!uW%SfR!y6G!tI'O!tI+C!tI3T!sr$!tI'T!t</nfV!tI/WO3g00NjS1}!#^d6!#Bw0Y!#LNCXO2S1~!#LN\Y!x+=X!#>XD~!#LNI!#QU$fQQ!uk0!ub1X!ub2S!ub4WO2S!s|$!ubI!~;1SO2S21!#6a921!~W7X!v:=W!v:D20!v:HfM!v2$!v%1W!v%2R!v%4VO2S2!#>H7N!v%ERO2S23!v%;3!v%7W!v%=V!v%E2!v%@fIg00ODS24!t;&V!uu2Q!uu4UO2S25!uu7M!uu0S26!ux8QO2S27!ux,S28!u{17!u{,S29!u~,V!u~=UO1fI!u~1S2:O4S2;!v+15!#3K%I!#3K'S2<!v6$S2=O2S2>O2S2?O2g00O_S2@!zJ$fW!v6'26fEf3f2g00QHS2A!|H+f!s-$g00SCS2Bg00ScS2CQ2!#g;$2!|5$1Q1`g00UDS2EO1Q10Q2EO1g00V0Q11f1O2S2Fg00VNS2G!#lP&VlS2Hg00WPS2I!s;'X;S2Jg00XZS2KQ2Kg00Y:S2Lg00YZS2M!#gP$ZE!tB$6O2S2Ng00ZhS2OQ2NO4g00[OS2PO7g00[oQ!t$&Q2LO2S2Qg00\Qf0!u]$]Cg00]]S2Rg00^=S2SO2Q1QQ!s6%]f0f2O2Q2SO3dg00_I!tA$Df!zH$S2Ti244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!z\$7S2U!su$df0f!}l$1!s;$Vf0!#^e$1i287__arith!sf$8!w'%Q!v~/Q2FQ!vm&Q2H!ua,JQ!vY$Q2LQ!vO'_hS2WQ11Q!vM$`KS2X!sw$fO2S2YO3S2ZQ2OQ2ZO4Q2PO7Q2QQ2T!uQ%!uE%!u<%!u4%!u1%Q1Ef0!si&[Q2[!u='!u:+!u/'!#d3+2DO2Q1gO2e!uB3g00`nS2\!u9&!uLFQ!u9&DO2S2]!u4$Y!u4B!#e#$!u%$f0!tl-D!tg$eO9O:Q24Q28Q2?fA!s1$9Q2>f=!s1$;Q2=Q!|F01BQ2:f9f3f2Q!|@%1BQ1I!s?%BQ2CQ2:!|4%^f0Q2UQ!xO%1B!v:,!xC\Q!x>'!u~'IO2S2_O3S2`!v'$`!x9U!si$aQ2a!x9/!t|/d!#6/&2^O2Q1J!x76Q!x2Q!x#%_!x#JI!x#5^!x#/<Q1hf5f4O!s$2i292D!#8g$9i2:2D!}=%:i2;2WM!s2$;i2<2MU!s2$<i2=2RB!s2$=i2>3LEN!s3$>f1f0O2n201100001012!s/$00i2?1H!sK$?i2@3BUF!s3$@!sX'1!sX4!sS'A3FL8!s3$A!t,=!sS'B4FL3!u@%B!sTEC2FC!s2$C!tUC!s+$0!sL%i2D1x!s}112D!sQ11!tK7!sL42!sLCi2E1o!s1$Ei2F2m'!s2$Fi2G1m!s1$Gi2H1W!s1$Hg00aL!#~a&p,2Fp!#=9'=O5eo").
Qed.

  Lemma snf_sink_flags : sink_flags_stmt Fp SINK_snf.
  Proof.
    unfold sink_flags_stmt. intros m o (flags & mode & rest & FC & FL32 & _).
    exists (Z_to_bv 8 (bv_unsigned flags)). split; [eapply file_cells_cs_flags_byte; exact FC|].
    rewrite Z_to_bv_unsigned. change (bv_wrap 8 (bv_unsigned flags)) with ((bv_unsigned flags) mod 2^8).
    rewrite <- land32_mod_low. exact FL32.
  Qed.

  Lemma snf_topok : topok_stmt (TOPOK_sn TOP).
  Proof. unfold topok_stmt, TOPOK_sn. intros. lia. Qed.

  Lemma snf_out : out_stmt Fp B 80 SINK_snf (TOPOK_sn TOP) OUT_sn.
  Proof.
    unfold out_stmt. intros until canary. intros HS SRC RNG LB Ha1 Ha2 ST LO GLO SPHI TQ SSP MI D1 D2 D3 D4 D5. rename st into o.
    destruct HS as (flags & mode & rest & FC & FL32 & FL8 & BUF & LEN & B0 & BHI & BG & SEPFB & F0 & FHI & T1 & T2).
    unfold TOPOK_sn in TQ. unfold OUT_DEPTH, GLOBALS_TOP in *.
    pose proof (zb_length5 o) as LZo. pose proof (zb_length5 bs) as LZb.
    pose proof (bytes_at_bound _ _ _ _ SRC) as SB. rewrite LZb in SB.
    pose proof (bv_unsigned_in_range 64 a0) as RA0. unfold bv_modulus in RA0. change (2 ^ Z.of_N 64) with (2^64) in RA0.
    set (S := bv_unsigned a0) in *.
    (* mget, then the fit test *)
    unfold OUT_sn. apply implM_get_l5.
    destruct (Z.leb_spec0 (zlength o + zlength bs) SN_CAP) as [FIT|NOFIT]; [| apply implM_unr].
    cbv iota. apply implM_put5.
    unfold SN_CAP in FIT. unfold zlength in *.
    (* the buffer as the text so far, then the free room *)
    apply (rw_cells_recast5 m B _ [CB (length (zb o)) (zb o); CB (length rest) rest]) in BUF;
      [| cbn; repeat split | cbn [cells_bytes cbytes]; rewrite !app_nil_r; reflexivity].
    apply (proj1 (rw_cells_app psegs m B [_] _)) in BUF. destruct BUF as [BUFo BUFr].
    cbn [cells_size csize Nat.add] in BUFr. rewrite Nat.add_0_r, LZo in BUFr.
    destruct (stk_split _ _ _ (bv_unsigned sp - 64) _ ST ltac:(lia)) as [ST1 ST2].
    eapply evt_mono.
    { eapply (F_fwritex_gen.fwx_fit_cs ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                Fp 0 0 flags (B + 80) (B + Z.of_nat (length o)) B SN_WRITE B 80 0 mode 0xffffffff tail0
                (length rest) rest (zb bs) S (Z.of_nat (length bs)) (bv_unsigned sp - 64)).
      - exact FC.
      - exact BUFr.
      - lia.
      - exact SRC.
      - rewrite LZb. reflexivity.
      - unfold S. rewrite Z_to_bv_bv_unsigned. reflexivity.
      - exact Ha1.
      - exact Ha2.
      - lia. - lia. - lia. - lia. - lia.
      - exact ST2. - lia. - lia. - lia.
      - exact MI.
      - lia. - lia. - lia. - lia. - lia. - lia. - lia. }
    cbv beta. intros ms' P. unfold F_fwritex_gen.fwx_ret_post_cs in P.
    destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m' & -> & MU & WM & MI' & ST' & FC' & DST' & SRC').
    rewrite zb_length5 in DST'.
    unfold out_post, SR. eexists x5, x6, x7, _, b1, b2, b3, b4, b5, b6, b7, x28, x29, x30, x31, m'.
    split; [reflexivity|].
    split. { eapply munch_weaken; [|exact MU]. unfold sub_fp; cbn [outside]; intros; lia_nd. }
    split; [exact WM|]. split; [exact MI'|].
    split. { eapply stk_merge; [ eapply stk_transport_disjoint; [exact ST1 | exact MU | exact WM | cbn [disjoint_from]; lia] | exact ST' | lia ]. }
    split.
    { exists flags, mode, (skipn (length bs) rest).
      assert (BUFo' : rw_cells psegs m' B [CB (length (zb o)) (zb o)]).
      { eapply rw_cells_transport; [exact BUFo | exact MU | exact WM |]. cbn [disjoint_from cells_size csize Nat.add]. rewrite LZo. lia. }
      split.
      { replace (B + zlength (o ++ bs)) with (B + Z.of_nat (length o) + Z.of_nat (length bs))
          by (unfold zlength; rewrite length_app; lia).
        exact FC'. }
      split; [exact FL32|]. split; [exact FL8|].
      split.
      { assert (BALL : rw_cells psegs m' B ([CB (length (zb o)) (zb o)] ++ [CB (length bs) (zb bs); CB (length rest - length bs) (skipn (length bs) rest)])).
        { apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact BUFo'|].
          cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r, LZo. exact DST'. }
        eapply rw_cells_recast5; [exact BALL | |].
        - cbn. split; [|exact I]. rewrite length_app, zb_length5, length_app, length_skipn. unfold SN_CAP in *. lia.
        - cbn [app cells_bytes cbytes]. rewrite !app_nil_r, zb_app5, <- app_assoc. reflexivity. }
      split. { unfold zlength. rewrite length_app, length_skipn. lia. }
      unfold GLOBALS_TOP. repeat split; lia. }
    split.
    { destruct SSP as [S1 S2]. unfold ssp_cells, got_ssp, ssp_guard in *. split.
      - eapply rw_cells_transport; [exact S1 | exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; lia].
      - eapply rw_cells_transport; [exact S2 | exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; lia]. }
    exact SRC'.
  Qed.
End SnSink5.
