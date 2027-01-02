(*              (the RDI text's deflate() row, item (b),           ): the small pieces RDI_DEFLATE's assembly reads
   beside ZdRdiDefl0U (gzhead 0), ZdRdiDeflGU (gzhead <> 0) and ZdRdiDeflLfU (last_flush): deflate() keeps gzhead
   (ZtKeepD), the result's stream adler is a 32-bit value with a header record (the in-call invariant's dcall, through
          's DIGc_core_g), and any fact of the LF fields guarded by last_flush = -2 carries across a call.
   Model level, image free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Deflate DeflateInv DeflateGz RefDeflateRel DeflInvCore DeflInvMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvG3U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvG7U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvG11U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvG12U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefl0U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflLfU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdRdiDeflAU () := KReplay.lz_vm "##;zI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00!t4l8GzHeader9gz_h!s0$!t+n6ZIface5ZCall00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1!s~,4Init5Logic2eq!t@/!s@$9Datatypes4prod00C;!u`Z4D17b2DU2Zd<ZdRdiDeflLfU3lffC!xqzs_last_flush!v/@3!sD=8positive02!sKG3C!v_;3fst!y>s4ZRet00!v^l9!v^&Gz:!|N'gm!xat=lf_!t,-!zJ76eq_sy!sB97f_equalK!ziA1!yly;ds_strstart!t0y>ds_block_!t3~<ds_lookahead!t1yBds_match_available!t7y?!t7+length!w]}prev!t3~te9!yt$atus!{}<ind".
Local Open Scope Z_scope.

(** deflate keeps gzhead (ZdDeflTop0ZcU's lemma, restated here so this file stays below the tops) *)
Lemma gzhead_gm : forall gzh ds zc flush, ds_gzhead (fst (deflate_gm gzh ds zc flush)) = ds_gzhead ds.
Proof.
  intros gzh ds zc flush.
  pose proof (ZtKeepD.gzk_deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) flush) as GK. unfold ZtKeepD.gzk in GK.
  unfold deflate_gm. cbv zeta.
  destruct (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) flush) as [X r]. cbn [fst] in *.
  rewrite GK. destruct ds; reflexivity.
Qed.

(** with a header record, the result's stream adler is below 2^32 (DIGc's dcall at the result) *)
Lemma adler_gz : forall gzh ds zc f, ZdDeflInvG3U.bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  ZdDeflInvGU.DIG ds -> ds_gzhead ds <> 0 -> (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) ->
  512 <= ds_lit_bufsize ds * 4 -> zcall_ok zc -> DADLER2 (ds_wrap ds) (zs_adler (zc_strm zc)) ->
  0 <= zs_adler (zr_strm (snd (deflate_gm gzh ds zc f))) < 2 ^ 32.
Proof.
  intros gzh ds zc f BY DG G W HP ZC AD.
  rewrite ZdRdiDefl0U.adler_gm.
  pose proof (ZdDeflInvG12U.DIG_entry ds zc DG ZC AD) as Hc.
  pose proof (ZdDeflInvG11U.DIGc_core_g _ _ _ _ _ _ tfb_safe_holds tfb_room_holds HP f gzh
                (set_strm ds (cstrm_of_call zc)) BY Hc ltac:(destruct ds; exact G) ltac:(destruct ds; exact W)) as (R & _).
  unfold deflate_gm. cbv zeta.
  destruct (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) f) as [t rc]. cbn [fst] in *.
  destruct R as (D & _).
  pose proof (dc_ad _ _ _ _ (co_call _ _ _ _ _ _ _ D)) as A.
  assert (E : ds_strm (ZdDeflInvGU.hn t) = ds_strm t).
  { unfold ZdDeflInvGU.hn, ZdDeflInvGU.hs. destruct (ZdDeflInvGU.hz t); unfold ZdDeflInvGU.zb, ZdDeflInvGU.sg;
      destruct t; reflexivity. }
  rewrite E in A. exact A.
Qed.

(** a fact of the LF fields guarded by last_flush = -2 carries across deflate() (f2 sets last_flush first) *)
Lemma lf2_frame : forall (P : deflate_state -> Prop) gzh ds zc f, 0 <= f ->
  (forall a b, ZdRdiDeflLfU.lff a = ZdRdiDeflLfU.lff b -> P a -> P b) ->
  (ds_last_flush ds = -2 -> P ds) ->
  ds_last_flush (fst (deflate_gm gzh ds zc f)) = -2 -> P (fst (deflate_gm gzh ds zc f)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdRdiDeflAU ()) [] "##a_p%1p'2g0000S10p-0pB1000g001VQ10g0034g004LS11g004jg005Ff0O2Q10!sG%5dS12g006>S13Q!s%61Q11O2S14!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:g006^S1;f1O1Q1;f0O1O3f8f2O1f9f2O1!t{%!s+%i201bpB1120i211a!s1$1Q12Q!u0$83S1<f4O1g009Wg00:5g00:ZO1O1S1=O3f7f5!sx'!s\%Q1<g00;?S1>!u`%;\S1?g00=3S1@f6f5f4f3O4O3O1Q1=O3g00>Qf7!s@'f0O6!sp$:Q1;Q!sk$Q1?Q1@!sI'!sa';f6!uP$3f7!sM08!sO%O4O3S1Ag00@0!ss'A!s^%7O1f0O4f2g00@LS1B!sF$1!s+$3Q!vh$Q11f0f0i221pi231zn2001122000120122123i241epB0124g00@iS1C!sd'CQ!w_$!s/$7!s/'6!s/'5!s/'4!s/'1!w6%AIS1D!tv$g00BkS1E!s3$O4g00DPS1F!s5,F3S1G!s5,G\S1H!s5,IBS1I!s5&Q1<!s?,JgS1J!s5$S1KO4Q!u%aQ1Df7O1Q1Ef7!t9%F!s/'G!s/'H!s/'I!s/'<!s/'J!s/%!xa+1Q1K!s<'3Q!w^<!s4$!tz%1f1f0!wb7!s:7!wq%!uie!z,09!z/%!z,%L!v&$Q1L!v'&!s0+G!s0+H!s0+I!s0+<!s0$S1M!v3$!s=+!wad8!wa%8!wa'!s/&G!s/'H!s/'I!s/'<!s/'J!s/%f1!wa,M!sE'!waL!s4$7!s4'!woM!x'~!x'1:!x,%!x'%N!x'&N!x'+N!x'+N!x'+N!x'+NO1S1O!x-&!s=&J!s0+!x'd9!x'%9!x''!s/&G!s/'H!s/'I!s/'<!s/'J!s/%f2!x',O!sN'!x'Z!s4$6!s4'!x9a!xM~!xM1;!xO%!xM%P!xM&P!xM+P!xM+P!xM+PO1S1Q!xP&!s=&<!s0+J!s0+!xMd:!xM%:!xM'!s/&G!s/'H!s/'I!s/'<!s/'J!s/%f3!xM,Q!sW'!xMh!s4$5!s4'!x[u!s:01!xo~<!xq%!xo%R!xo&R!xo+R!xo+RO1S1S!xr&!s=&I!s0+<!s0+J!s0+!xod;!xo%;!xo'!s/&G!s/'H!s/'I!s/'<!s/'J!s/%f4!xo,S!s`'!xov!s4$4!s4'!x}~!y9~!y9<=!y;%!y9%T!y9&T!y9+TO1S1U!y<&!s=&H!s0+I!s0+<!s0+J!s0+!y9d<!y9%<!y9'!s/&G!s/'H!s/'I!s/'<!s/'J!s/%f5!y9,U!si'!y9~!y9%!s4$1!s4'!yG53!yG~!yG$!y[~!y[8>!y]%!y[%V!y[&VO1S1W!y^&V!x%&!s0+H!s0+I!s0+<!s0+J!s0+!y[d=!y[%=!y['!s/&G!s/'H!s/'I!s/'<!s/'J!s/%f6!y[,W!sr'!y[~!y[81!y[~!y[~!y[N?!y]%!y[%XO1S1Y!y^$X!x$&!s0+G!s0+H!s0+I!s0+<!s0+J!s0+!y[d>!y[%>!y['!s/&G!s/'H!s/'I!s/'<!s/'J!s/%f7!y[,Y!sy&O3!s8'!v$1!v&&!#U@&Df?!sR/E!sR0A!sT%!sR'Ef@!sR/F!sR0B!sT%!sR'FfA!sR/G!sR0C!sT%!sR'GfB!sR/H!sR0D!sT%!sR'HfC!sR/I!sR0E!sT%!sR'IfD!sR/<!sR0F!sT%!sR'<fE!sR/J!sR0G!sT%!sR'JfFO1O3g00LG!t$6H!sV%!sT'!#[8%f0Q1=O!{D%3fAQ1<fGO1f1O6i253_H5!s@$5i262E7!s2$6i273_H4!s3$7i283_H!sf%8i293_H2!s3$9i2:3_H1!s3$:i2;3_H0!s3$;i2<2_H!s2$<f0O1i2=1HpB212=f0O1!s0eO1O4i2>1E!s5$>i2?1L!t=$?i2@3LF!tp%@i2A2P!s?%Ai2B2F!tn%Bi2C1f!s1$Ci2D2zc!s2$Di2E2ds!s2$Ei2F3gzh!s3$Fi2G1P!s1$Go").
Qed.
