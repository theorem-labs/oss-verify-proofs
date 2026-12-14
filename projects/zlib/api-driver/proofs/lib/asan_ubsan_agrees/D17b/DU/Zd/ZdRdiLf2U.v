(*        (          ; "U-MODEL row 18",             's orders of        /       ): THE PER-CALL ROWS of
   ZdRdiBlkDefU.r_lf2, the first conjunct of the predicate [dsk_blk] that rides beside ZdRdiDefU.dsk_rdi:
     r_lf2 ds := ds_last_flush ds = -2 -> ds_strstart ds = ds_block_start ds /\ ds_lookahead ds = 0.
   Every model row the scripted driver's deflate arms call (DslSpec/ZArmsGen, the 1.4 rows) keeps it, with no premise
   but the input's r_lf2, except the keep-reset, which also reads 0 <= strstart < 2^32 (its stored block_start is
   strstart mod 2^32; [lf2_resetkeep14_rdi] takes that from dsk_rdi). Model level, image free: U, P and A share it.
   WHY EACH ROW HOLDS
   - deflateTune, deflateSetHeader, deflatePrime (1.4), deflateParams' switch, deflateCopy (1.4): none writes
     last_flush, strstart, block_start or lookahead ([lf4], the four fields r_lf2 reads);
   - deflateResetKeep (1.4): stores last_flush := -2, block_start := strstart, lookahead := 0 (Api14.deflateResetKeep14;
     at 1.3.1 it kept the three window fields, which is why the RDI text's own LF2 was retired then);
   - deflateReset (1.4): lm_init14 after it: strstart := block_start := lookahead := 0;
   - deflateSetDictionary (1.3.1's row, and 1.4's with its new refusal): a refusal keeps the state; a run ends with
     block_start := strstart and lookahead := 0;
   - deflate(): a result with last_flush = -2 has the input's fields (      's ZdRdiDeflLfU.lf_deflate_core_g / _gm);
   - deflateParams (the driver's row DeflateGz.deflateParams_pm): its inner deflate(Z_BLOCK), then the switch.
   THE FEED: [lf2_window] is ZdParamsU.d2_window's conclusion from r_lf2 in place of the driver patch's
   `dslp_params_d2 .. = false` (the no-flush half of RDI_PARAMS_SWITCH's premise); ZdRdiBlkDefU.lf2_d2_false shows
   the patch's guard is false.
   deflateInit2 (rev 2, the     's word of       ): its state is a reset's result on the fresh state, whose state
   check passes (the init texts' fact, a premise here): [lf2_reset_ok] for 1.3.1's reset, [lf2_reset14_ok] for 1.4's.
   NOT HERE: deflatePending / deflateGetDictionary / deflateBound (the state is not written); r_symlo (row 19:
   DU/Zd/ZdRdiSymLoU). No Admitted, no Axiom. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateInv GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateApi2 DeflateParams Api14 DeflPend.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRows14U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiRkBaseU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflLfU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdRdiBlkDefU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdRdiLf2U () := KReplay.lz_vm "##=9I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel8GzHeader9gz_h!s0$00!t+l<DeflateState=d!s3%_state!t4n6ZIface5ZCall00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1C!t~[2DU2Zd<ZdRdiBlkDefU5r_lf2!tx,4Init5Logic2eq00C!wHzs_last_flushC!tL19Datatypes3fst!wcs4ZRet!uNn9!uN&Gz:!ym'gm!x-@3!sD=8positive02!sKG3C;!u<Z4D17b!x}/DeflLfU=lf_!u=,I!w_;4prod00!tMt3lffC!zJ77f_equalK!t`A1!zmy;ds_strstart!t0y>ds_block_!t3~<ds_lookahead!t1yBds_match_available!t7y?!t7+length!w]}prev!t3~te9!yt$atus!{a88eq_ind_r!#7K73and00!s_86!s_%".
Local Open Scope Z_scope.

(* ===================================================================== *)
(** ** the four fields r_lf2 reads *)
(* ===================================================================== *)

Definition lf4 (s : deflate_state) : Z * Z * Z * Z :=
  (ds_last_flush s, ds_strstart s, ds_block_start s, ds_lookahead s).

Lemma lf2_of_lf4 : forall s t, lf4 t = lf4 s -> r_lf2 s -> r_lf2 t.
Proof.
  intros s t E LF. unfold lf4 in E. injection E as E1 E2 E3 E4.
  unfold r_lf2 in *. rewrite E1, E2, E3, E4. exact LF.
Qed.

(** a block boundary with nothing looked ahead, whatever last_flush is *)
Lemma lf2_bnd : forall s, ds_strstart s = ds_block_start s -> ds_lookahead s = 0 -> r_lf2 s.
Proof. intros s A B _. exact (conj A B). Qed.

Lemma lf2_set_strm : forall s c, r_lf2 s -> r_lf2 (set_strm s c).
Proof. intros s c. apply lf2_of_lf4. reflexivity. Qed.

(* ===================================================================== *)
(** ** deflateTune, deflateSetHeader *)
(* ===================================================================== *)

Theorem lf2_tune : forall ds good lazy nice chain,
  r_lf2 ds -> r_lf2 (fst (DeflateApi2.deflateTune_m ds good lazy nice chain)).
Proof.
  intros ds good lazy nice chain. apply lf2_of_lf4. unfold DeflateApi2.deflateTune_m.
  destruct (deflateStateCheck ds); reflexivity.
Qed.

Theorem lf2_sethdr : forall ds hid, r_lf2 ds -> r_lf2 (fst (DeflateApi2.deflateSetHeader_m ds hid)).
Proof.
  intros ds hid. apply lf2_of_lf4. unfold DeflateApi2.deflateSetHeader_m.
  destruct (deflateStateCheck ds || negb (ds_wrap ds =? 2)); reflexivity.
Qed.

(* ===================================================================== *)
(** ** deflatePrime (zlib 1.4) *)
(* ===================================================================== *)

Lemma lf4_flush_bits : forall s, lf4 (tr_flush_bits s) = lf4 s.
Proof.
  intros s. unfold tr_flush_bits, bi_flush.
  destruct (ds_bi_valid s =? 16); [reflexivity|]. destruct (8 <=? ds_bi_valid s); reflexivity.
Qed.

Lemma lf4_prime_loop : forall fuel s bits value, lf4 (DeflateApi2.deflatePrime_loop fuel s bits value) = lf4 s.
Proof.
  induction fuel as [|f IH]; intros s bits value; [reflexivity|].
  cbn [DeflateApi2.deflatePrime_loop]. cbv zeta.
  match goal with |- lf4 (if ?c then _ else _) = _ => destruct c end.
  - rewrite lf4_flush_bits. reflexivity.
  - rewrite IH, lf4_flush_bits. reflexivity.
Qed.

Lemma lf4_pend_to_start : forall s, lf4 (Api14.pend_to_start s) = lf4 s.
Proof. intros s. unfold Api14.pend_to_start. destruct (negb (ds_pending_out s =? 0)); reflexivity. Qed.

Theorem lf2_prime14 : forall ds bits value, r_lf2 ds -> r_lf2 (fst (Api14.deflatePrime14_m ds bits value)).
Proof.
  intros ds bits value. apply lf2_of_lf4. unfold Api14.deflatePrime14_m.
  destruct (deflateStateCheck ds); [reflexivity|].
  destruct ((bits <? 0) || (16 <? bits)); [reflexivity|]. cbv zeta.
  match goal with |- lf4 (fst (if ?c then _ else _)) = _ => destruct c end; cbn [fst].
  - apply lf4_pend_to_start.
  - rewrite lf4_prime_loop. apply lf4_pend_to_start.
Qed.

(* ===================================================================== *)
(** ** deflateResetKeep (zlib 1.4): block_start := strstart, lookahead := 0 *)
(* ===================================================================== *)

Lemma lf2_resetkeep14_core : forall s, 0 <= ds_strstart s < 2 ^ 32 ->
  r_lf2 s -> r_lf2 (fst (Api14.deflateResetKeep14 s)).
Proof.
  intros s R LF. destruct (deflateStateCheck s) eqn:CK.
  - unfold Api14.deflateResetKeep14. rewrite CK. exact LF.
  - rewrite (ZdRows14U.resetkeep14_eq s CK). cbn [fst].
    destruct (ZdRows14U.rk14_post_f (fst (deflateResetKeep s)) (ZdRows14U.rk14_mt s) (ds_strstart s mod 2 ^ 32))
      as (_ & _ & Ess & _ & _ & _ & _ & Ebs & Ela & _).
    pose proof (ZdRdiRkBaseU.rk_fields s CK) as F. cbv zeta in F. destruct F as (Ks & _).
    apply lf2_bnd; [| exact Ela].
    rewrite Ess, Ebs, Ks. symmetry. apply Z.mod_small. exact R.
Qed.

Theorem lf2_resetkeep14 : forall ds zc, 0 <= ds_strstart ds < 2 ^ 32 ->
  r_lf2 ds -> r_lf2 (fst (Api14.deflateResetKeep14_m ds zc)).
Proof.
  intros ds zc R LF. unfold Api14.deflateResetKeep14_m.
  pose proof (lf2_resetkeep14_core (set_strm ds (cstrm_of_call zc)) R (lf2_set_strm ds _ LF)) as H.
  destruct (Api14.deflateResetKeep14 (set_strm ds (cstrm_of_call zc))) as [s rc]. exact H.
Qed.

(** a represented stream's strstart is a window offset (DI at gzhead 0, the header branch's DI otherwise); the bound
    beside ZdRdiRkU.rdi_strstart0 *)
Lemma rdi_strstart_rng : forall ds z, ZdRdiDefU.dsk_rdi ds z -> 0 <= ds_strstart ds <= 65536.
Proof.
  intros ds z (_ & D0 & DG & _).
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [G0 | G1].
  - destruct (D0 G0) as [C I].
    pose proof (di_str _ _ _ _ I) as S0. pose proof (di_look _ _ _ _ I) as L0. pose proof (di_sl _ _ _ _ I) as SL.
    destruct (dcfg_sizes _ C) as (Sw & _).
    unfold zin in S0, L0, SL. dsr in S0. dsr in L0. dsr in SL. lia.
  - destruct (DG G1) as ([[C I] _] & _).
    pose proof (di_str _ _ _ _ I) as S0. pose proof (di_look _ _ _ _ I) as L0. pose proof (di_sl _ _ _ _ I) as SL.
    destruct (dcfg_sizes _ C) as (Sw & _).
    unfold zin, ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_zb, ZdRdiDefU.r_sg in S0, L0, SL.
    unfold ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_zb, ZdRdiDefU.r_sg in Sw.
    destruct (ZdRdiDefU.r_hz ds); dsr in S0; dsr in L0; dsr in SL; dsr in Sw; lia.
Qed.

Corollary lf2_resetkeep14_rdi : forall ds z zc, ZdRdiDefU.dsk_rdi ds z ->
  r_lf2 ds -> r_lf2 (fst (Api14.deflateResetKeep14_m ds zc)).
Proof.
  intros ds z zc RD LF. pose proof (rdi_strstart_rng ds z RD) as R.
  apply lf2_resetkeep14; [lia | exact LF].
Qed.

(* ===================================================================== *)
(** ** deflateReset (zlib 1.4): lm_init14 zeroes the three window fields *)
(* ===================================================================== *)

Lemma lf2_lm_init14 : forall s, r_lf2 (Api14.lm_init14 s).
Proof.
  intros s. unfold Api14.lm_init14, Api14.lm_init14_c.
  destruct (configuration_table (ds_level s)) as [[[g l] n] c].
  apply lf2_bnd; reflexivity.
Qed.

(** a reset that passes the state check gives r_lf2 from nothing (deflateInit2's piece) *)
Lemma lf2_reset14_ok : forall s, deflateStateCheck s = false -> r_lf2 (fst (Api14.deflateReset14 s)).
Proof.
  intros s CK. unfold Api14.deflateReset14. rewrite (ZdRows14U.resetkeep14_eq s CK).
  exact (lf2_lm_init14 _).
Qed.

(** deflateInit2's row. The fresh state's reset gives r_lf2 from nothing, under the state-check fact the init texts
    supply: [lf2_reset14_ok] for the 1.4 reset (Api14.deflateInit2_14_m: dinit14_k5), and this one for 1.3.1's reset,
    the one Deflate.deflateInit2_m (the name the driver's arms keep) runs: lm_init zeroes the three window fields *)
Lemma lf2_reset_ok : forall s, deflateStateCheck s = false -> r_lf2 (fst (deflateReset s)).
Proof.
  intros s CK.
  assert (E : deflateReset s = (lm_init (tr_init (Api14.rk_prefix s)), Z_OK))
    by (unfold deflateReset; rewrite (Api14.deflateResetKeep_prefix s CK); reflexivity).
  rewrite E. cbn [fst].
  destruct (ZdRdiRkBaseU.lm_fields (tr_init (Api14.rk_prefix s))) as (Lss & Lla & _ & Lbs & _).
  apply lf2_bnd; [exact (eq_trans Lss (eq_sym Lbs)) | exact Lla].
Qed.

Lemma lf2_reset14_core : forall s, r_lf2 s -> r_lf2 (fst (Api14.deflateReset14 s)).
Proof.
  intros s LF. destruct (deflateStateCheck s) eqn:CK; [| exact (lf2_reset14_ok s CK)].
  unfold Api14.deflateReset14, Api14.deflateResetKeep14. rewrite CK. exact LF.
Qed.

Theorem lf2_reset14 : forall ds zc, r_lf2 ds -> r_lf2 (fst (Api14.deflateReset14_m ds zc)).
Proof.
  intros ds zc LF. unfold Api14.deflateReset14_m.
  pose proof (lf2_reset14_core (set_strm ds (cstrm_of_call zc)) (lf2_set_strm ds _ LF)) as H.
  destruct (Api14.deflateReset14 (set_strm ds (cstrm_of_call zc))) as [s rc]. exact H.
Qed.

(* ===================================================================== *)
(** ** deflateSetDictionary (1.3.1's row; 1.4's adds a refusal) *)
(* ===================================================================== *)

Theorem lf2_setdict : forall ds zc d, r_lf2 ds -> r_lf2 (fst (deflateSetDictionary_m ds zc d)).
Proof.
  intros ds zc d LF. unfold deflateSetDictionary_m. cbv zeta.
  destruct (deflateStateCheck _); [exact (lf2_set_strm ds _ LF)|].
  destruct (_ || _ || _); [exact (lf2_set_strm ds _ LF)|].
  match goal with |- context [match ?e with (_, _) => _ end] => destruct e as [s1 dict] end.
  apply lf2_bnd; reflexivity.
Qed.

Theorem lf2_setdict14 : forall ds zc d, r_lf2 ds -> r_lf2 (fst (Api14.deflateSetDictionary14_m ds zc d)).
Proof.
  intros ds zc d LF. unfold Api14.deflateSetDictionary14_m.
  destruct ((ds_wrap ds =? 0) && negb (ds_strstart ds =? ds_block_start ds));
    [exact (lf2_set_strm ds _ LF) | exact (lf2_setdict ds zc d LF)].
Qed.

(* ===================================================================== *)
(** ** deflate(): a result with last_flush = -2 has the input's fields (      's ZdRdiDeflLfU) *)
(* ===================================================================== *)

Lemma lf2_core_g : forall gzh s f, 0 <= f -> r_lf2 s -> r_lf2 (fst (deflate_core_g gzh s f)).
Proof.
  intros gzh s f F0 LF X. pose proof (ZdRdiDeflLfU.lf_deflate_core_g gzh s f F0 X) as E.
  unfold ZdRdiDeflLfU.lff in E. injection E as Ess Ebs Ela _ _ _ Elf _.
  rewrite Ess, Ebs, Ela. apply LF. rewrite <- Elf. exact X.
Qed.

Theorem lf2_deflate_gm : forall gzh ds zc f, 0 <= f -> r_lf2 ds -> r_lf2 (fst (deflate_gm gzh ds zc f)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdRdiLf2U ()) [] "##blp%1p'2g0000g001NS10g0034g004LS11g004jg005FS12f0O2g005dS13f3O1g0076S14Q!sN$7PS15g0094S16Q!sn$9QS17g00:hS18f5f4f3f2O4O3S19!se$<Fg00<dg00=IO1O1S1:O3g00=nf6!sV'f0O6Q14g00?MS1;Q!s%61Q11O2S1<!s-&=!s-&>!s-&?!s-&@!s-&A!s-&Bg00?mS1CQ!u$$Q17Q18!tH'O4O3O1Q1Cf5O1!td$ABS1DQ1B!t?$B!tH$A!tK%f0f0i201pi211zn200112000012!s%%1i221epB0122g00A_S1E!sd'EQ!tg$!s/$?!s/'>!s/'=!s/'<!s/'1!w6%B?S1F!u/07!u1%!w#%G!w#$CaS1HQ1GO1O4g00EFS1I!s5,FiS1J!s5,HRS1K!s5,J8S1L!s5&Q15!s?,K]S1M!s5$S1NO4Q!uAaQ1Ff6O1Q1Hf6!t9%I!s/'J!s/'K!s/'L!s/'5!s/'M!s/%!y<&!sv$N!s<'3Q!wv<!s4$!tz%1f1f0!wz7!s:7!x1%!uie!x#0!x%&!x#%O!v&$Q1O!v'&!s0+J!s0+K!s0+L!s0+5!s0$S1P!v3$!s=+!wad7!wa%7!wa'!s/&J!s/'K!s/'L!s/'5!s/'M!s/%f1!wa,P!sE'!waL!s4$?!s4'!woM!x'~!x'19!x,%!x'%Q!x'&Q!x'+Q!x'+Q!x'+Q!x'+QO1S1R!x-&!s=&M!s0+!x'd8!x'%8!x''!s/&J!s/'K!s/'L!s/'5!s/'M!s/%f2!x',R!sN'!x'Z!s4$>!s4'!x9a!xM~!xM1:!xO%!xM%S!xM&S!xM+S!xM+S!xM+SO1S1T!xP&!s=&5!s0+M!s0+!xMd9!xM%9!xM'!s/&J!s/'K!s/'L!s/'5!s/'M!s/%f3!xM,T!sW'!xMh!s4$=!s4'!x[u!s:01!xo~;!xq%!xo%U!xo&U!xo+U!xo+UO1S1V!xr&!s=&L!s0+5!s0+M!s0+!xod:!xo%:!xo'!s/&J!s/'K!s/'L!s/'5!s/'M!s/%f4!xo,V!s`'!xov!s4$<!s4'!x}~!y9~!y9<<!y;%!y9%W!y9&W!y9+WO1S1X!y<&!s=&K!s0+L!s0+5!s0+M!s0+!y9d;!y9%;!y9'!s/&J!s/'K!s/'L!s/'5!s/'M!s/%f5!y9,X!si'!y9~!y9%!s4$1!s4'!yG51!yG~!yG$!y[~!y[8=!y]%!y[%Y!y[&YO1S1Z!y^&Y!x%&!s0+K!s0+L!s0+5!s0+M!s0+!y[d<!y[%<!y['!s/&J!s/'K!s/'L!s/'5!s/'M!s/%f6!y[,Z!sr'!y[~!y[81!y[~!y[~!y[N>!y]%!y[%[O1S1\!y^$[!x$&!s0+J!s0+K!s0+L!s0+5!s0+M!s0+!y[d=!y[%=!y['!s/&J!s/'K!s/'L!s/'5!s/'M!s/%f7!y[,\!sy&O3!s8'!v$1?!v&%!#Tt&Ff>!sR/H!sR0@!sT%!sR'Hf?!sR/I!sR0A!sT%!sR'If@!sR/J!sR0B!sT%!sR'JfA!sR/K!sR0C!sT%!sR'KfB!sR/L!sR0D!sT%!sR'LfC!sR/5!sR0E!sT%!sR'5fD!sR/M!sR0F!sT%!sR'MfE!#XH%M=S1]!x5&FO1!#W#$M[S1^!so%f0!vq3HfGfFfE!zG%_!vm2_O1Q12O3S1`O2!{n$1Q!t-&H!t-&Q!t%'Q1FfGO1f0O3Q!sU5I!sU:Q1HfG!tD,f0!t>$!sd'fBg00N6!vL6!u'$fD!u,%a!t%&!sh':O3!sf&AQ15fFO1f1O6!xt$Q1aO1!#;o$H!s2%6O6!zQ$aO1f7O6i233_H!tN%3i243Elf!s3$4i253_H!~m%5i263_H0!s3$6i272_H!s2$7i283Ela!s3$8i293Ebs!s3$9i2:3Es!s3%:f0O1i2;1HpB212;f0O1!s0ei2<1E!s1$<i2=1X!t9$=Q13Q19O1ei2>2LF!s;$>i2?2F!u5%?i2@1!uZ%@i2A2zc!s2$Ai2B2d!t}%Bi2C3gzh!s3$Co").
Qed.

(* ===================================================================== *)
(** ** deflateParams: the switch, and the driver's row with its inner deflate(Z_BLOCK) *)
(* ===================================================================== *)

Lemma lf4_switch : forall s level strategy, lf4 (DeflateParams.deflateParams_switch s level strategy) = lf4 s.
Proof.
  intros s level strategy. unfold DeflateParams.deflateParams_switch. cbv zeta.
  destruct (negb (ds_level s =? level)); [| reflexivity].
  destruct (configuration_table level) as [[[g l] n] c].
  destruct ((ds_level s =? 0) && negb (ds_matches s =? 0)); [| reflexivity].
  destruct (ds_matches s =? 1); reflexivity.
Qed.

Theorem lf2_params_switch : forall ds level strategy,
  r_lf2 ds -> r_lf2 (DeflateParams.deflateParams_switch ds level strategy).
Proof. intros ds level strategy. apply lf2_of_lf4. apply lf4_switch. Qed.

Lemma lf2_params_pcore : forall gzh s level strategy,
  r_lf2 s -> r_lf2 (fst (deflateParams_pcore gzh s level strategy)).
Proof.
  intros gzh s level strategy LF. unfold deflateParams_pcore.
  destruct (deflateStateCheck s); [exact LF|]. cbv zeta.
  generalize (if level =? Z_DEFAULT_COMPRESSION then 6 else level). intros lv.
  destruct ((lv <? 0) || (9 <? lv) || (strategy <? 0) || (Z_FIXED <? strategy)); [exact LF|].
  match goal with |- context [if ?c then _ else (s, None)] => destruct c end.
  - assert (B : 0 <= Z_BLOCK) by (unfold Z_BLOCK; lia).
    pose proof (lf2_core_g gzh s Z_BLOCK B LF) as H1.
    destruct (deflate_core_g gzh s Z_BLOCK) as [s1 err]. cbn [fst] in H1.
    destruct (err =? Z_STREAM_ERROR); [exact H1|].
    match goal with |- context [if ?c then (s1, Some Z_BUF_ERROR) else _] => destruct c end; [exact H1|].
    exact (lf2_params_switch s1 lv strategy H1).
  - exact (lf2_params_switch s lv strategy LF).
Qed.

Theorem lf2_params_pm : forall gzh ds zc level strategy,
  r_lf2 ds -> r_lf2 (fst (deflateParams_pm gzh ds zc level strategy)).
Proof.
  intros gzh ds zc level strategy LF. unfold deflateParams_pm. cbv zeta.
  pose proof (lf2_params_pcore gzh (set_strm ds (cstrm_of_call zc)) level strategy (lf2_set_strm ds _ LF)) as H.
  destruct (deflateParams_pcore gzh (set_strm ds (cstrm_of_call zc)) level strategy) as [s rc]. exact H.
Qed.

(* ===================================================================== *)
(** ** deflateCopy (zlib 1.4): the copy state has the source's four fields *)
(* ===================================================================== *)

Theorem lf2_dcpy14 : forall s b0 bw bp bh bb gw gp gb,
  r_lf2 s -> r_lf2 (DeflPend.dcpy14 s b0 bw bp bh bb gw gp gb).
Proof. intros s b0 bw bp bh bb gw gp gb. apply lf2_of_lf4. reflexivity. Qed.

(* ===================================================================== *)
(** ** THE FEED: ZdParamsU.d2_window's conclusion without the driver patch *)
(* ===================================================================== *)

(** a strategy or func-class change without a flush (last_flush = -2) meets a block boundary with nothing looked
    ahead: the first two parts of RDI_PARAMS_SWITCH's premise, from r_lf2 where d2_window read
    `dslp_params_d2 ds level st = false` *)
Theorem lf2_window : forall ds level st, r_lf2 ds ->
  ((st = ds_strategy ds /\ DeflateParams.cfg_func (ds_level ds) = DeflateParams.cfg_func (if level =? -1 then 6 else level))
   \/ ds_last_flush ds = -2) ->
  (negb (st =? ds_strategy ds)
   || negb (DeflateParams.cfg_func (if level =? -1 then 6 else level) =? DeflateParams.cfg_func (ds_level ds))) = true ->
  ds_strstart ds = ds_block_start ds /\ ds_lookahead ds = 0.
Proof.
  intros ds level st LF NF CH. destruct NF as [(E1 & E2) | L2].
  - exfalso. rewrite E1, E2, !Z.eqb_refl in CH. discriminate CH.
  - exact (LF L2).
Qed.
