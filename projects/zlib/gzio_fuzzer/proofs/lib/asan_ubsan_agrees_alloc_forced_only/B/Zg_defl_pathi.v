(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_defl_pathi.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 9 of its 182 lines of code are new or changed and 6 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_defl_pathi.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateRel RefDeflSafeG RefDeflSafeFB RefDeflSafeLF RefDeflSafeF RefDeflSafeL0 RefDeflSafeL5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI3 RefDeflSafeI4 RefDeflSafeI6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel FlushBlockModel RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BoundFw BoundSlow BoundPat.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Zg_defl_pathi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_defl_path Zg_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zg_defl_pathi () := KReplay.lz_vm "##E3I99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbK!t#?1I!t#<bool!te/!sF$5Logic2eq!s@4!s`-prod00C!vZp7BoundFw2CFC!w[}?set_block_start!vw=leb!tV~9ds_w_size!t3~:set_insert!t4~<set_str!vn%!uD~set_window!t4~;set_matches!|g@2!sD=8positive!sKI3!uEq6ZIface7arr_upd!{'~!{'$!wWv!u8&9arr_slic!|2~e8cs_inpu!zx~e7ds_strm!#3s<su!#3s~:cs_next_in!|H~;!u\%!~e~!~e$>!z3+!#6=$!#7g<t!vr~e:ds!#3,&!{cx8arr_bli!#:@=ad!~;~!~;$!#92v:!t3&Blk3MIN!v[x6wrap3!#6{,!#@i11!tDq>RefDeflStored67st_wupd".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Notation PATG := P.Zg_defl_pathi.PATG.
Notation Build_PATG := P.Zg_defl_pathi.Build_PATG.
Notation pg_mode := P.Zg_defl_pathi.pg_mode.
Notation pg_strat := P.Zg_defl_pathi.pg_strat.
Notation pg_wrap := P.Zg_defl_pathi.pg_wrap.
Notation pg_st := P.Zg_defl_pathi.pg_st.

Lemma keeps_CF : keeps CF true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

Lemma CF_read_buf : forall s dst n, CF (fst (read_buf s dst n)) = CF s.
Proof. intros s dst n. apply CF_split; [apply CF4_read_buf | apply fwT_read_buf]. Qed.

Lemma CF_rdo : forall x len, CF (st_rdo x len) = CF x.
Proof.
  intros x len. unfold st_rdo. destruct (negb (len =? 0)); [|reflexivity].
  pose proof (CF_read_buf x RB_next_out len) as H.
  destruct (read_buf x RB_next_out len) as [x' k]. cbn [fst] in H. etransitivity; [|exact H]. reflexivity.
Qed.

Lemma CF_copy : forall x left len, CF (fst (st_copy x left len)) = CF x.
Proof. intros x left len. unfold st_copy. destruct (negb (left =? 0)); reflexivity. Qed.

Lemma CF_emit1 : forall x fl, CF (st_emit1 x fl) = CF x.
Proof.
  intros x fl. unfold st_emit1. rewrite CF_flush_pending. unfold sb_patch. cbv zeta.
  rewrite (k_pending_buf CF true true keeps_CF eq_refl). apply (k_tr_stored_block CF true true keeps_CF eq_refl).
Qed.

Lemma CF_trip : forall s flush, CF (st_trip s flush) = CF s.
Proof. intros s flush. unfold st_trip. rewrite CF_rdo, CF_copy. apply CF_emit1. Qed.

Lemma CF_sloop : forall fuel s flush mb, CF (fst (deflate_stored_loop fuel s flush mb)) = CF s.
Proof.
  induction fuel as [|f IH]; intros s flush mb; [reflexivity|].
  rewrite sloop_S'. destruct (sb_broke s flush mb); [reflexivity|].
  destruct (sb_lastv s flush =? 0); [rewrite IH|cbn [fst]]; apply CF_trip.
Qed.

Lemma CF_hw : forall s, CF (hw_st s) = CF s.
Proof. intros s. unfold hw_st. destruct (_ <? _); reflexivity. Qed.

Lemma CF_wupd : forall s used, CF (st_wupd s used) = CF s.
Proof.
  ltac2:(KReplay.run1z (kr_t_Zg_defl_pathi ()) [] "##Z,p%1p%2p'2g0000S10g001[S11g0029g002Wf0g0034S12O2O1g003RS13Q13g0042S14g004LS15Q!s%,1Q11O2!s'2S16g004lS17Q13Q10!t$$6ES18!s6%g0080S19g008MS1:f3O1f2O2g00:2S1;g00;XS1<g00=@S1=g00>fS1>f3g00@MS1?g00@kg00APS1@O1O1S1AO2S1Bg00B5S1CQ!uP$CRS1DQ1BO1Q12g00E7S1E!sA%FVS1Fg00H:S1G!sI$S1H!um$I]S1Ig00J:S1JQ1HO1Q1:!sH&KO2Q1KO4O4O2S1L!s?$LO!uj$Mg00K`S1NQ1MO!v%$;Q1<Q1=!uj%Q19Q!s}$MGS1Of3O1Q1Nf3O1O2f2O2S1P!v:+O1S1QQ1N!s_'Qg00ONS1R!ss$<f3Q1I!sc&Q!v[%O!sh$Sg00Q4S1T!w^$DQ1SO1S1UQ12Q1U!ty$S!tD$!s-$O6O2S1VO1S1WQ1AO2Q1>Q1Vg00RRS1XQ1WQ1?Q!v{$2O2Q1Vn010!s#$20101S1YO1S1Zg00RoS1[Q1Y!uk+YQ1ZO2Q1Y!sY1f3!s600S1\Q!wo$!tz$\!ti&!s-$E!s<$FQ1G!s7$S1]O1!uk$JQ1]!yB%f2!wL'^Q1X!sa$^!s@%O2S1_!s:$[Q1_O1S1`g00TTS1af2g00V1S1b!st$:!sF$Q1`O2!u]%O2!u\3c!t$$c!wm$!u62O1Q17!wD$3f!xM%:f2O1f!u}$3!s%$4Q16Q17Q!{_'f0!y+->f4!w?$S1d!u~-d!zj$!uy1dO1S1e!uy,e!zQ&!s>$fO2Q1f!v''g!s?$g!zQ%h!u3$h!zL<Q1Of4!zG%4!uX%!u1&0Q!z?1Q!z:+4!z:&!s]$:!s]%O2S1iQ!z5,iO1S1j!u<$j!t]$i!xJ&i!z5'kO1S1l!z5,k!wu$l!z01k!wR3mO1S1n!xE$m!uJ+mQ1nO2Q1m!sT3of4!z-3p!w--p!tb&p!z-3pO1S1q!w3,qO1f3!v:$!w%&r!z-'r!s@%O2S1s!z-'sO1S1tQ1af3Q!y|,sO1Q1t!y|=u!sv$u!sE$!yl$4!yl%g00WMS1v!y]%!~H%Q!#30%!yu2!xM0f0!x5B5!x5&5!x5%5!yF%wO2S1x!x8-xO1S1y!x8$y!u?$x!vT&x!x8'zO1S1{!x8,z!v#${!x81z!uf3|O1S1}!vO$|!x8+|Q1}O2Q1|!#3=15!x53~!x5-~!t_&~!x53~O1S20!x5+20O1f4O2f4!x5&21!x5&21!s@%O2S22!x5&22O1S23Q1af4!x5,22O1Q23!x5,S24!sh$4!x#,5!~m'QQ1R!|4%A!~n9!}F2!wo,f0!vh$!wn$6!wn&6!wn%6!wn$25O2!wk+!sA%2!s0+!sK$Q25!we$26!uG$R!sA%!wY,S27Q26!vv-000S28O1S29!uv$8!w\'28Q29O2Q28!x222:!wL,2:!wL%2:O1S2;!wO0!s:%<!wO,<O1f5O2f5!wO%Q1XQ2;f5O2S2=O!wG+!s\$>Q1af5!wG-:O1Q2>!wG,Q2=!w?'6!w?-wQ1[!{:&2?!|;H;!w9,7!w9&7!vl%7!sm%@!w9/7!w9+!sK,Q2@!w9%A!w9&7!w93BQ!sl$2B!w>3C!vh-C!vh&CO1S2D!vh1!s:$E!vh,EO1f6O2f6!vh-Df!tS$F!vh,!s\$GQ1af6!vh-CO1Q2G!vh/F!vh'7!vh'!#3}&!z4&H!vb:;Q27Q2!x/$I!u@-I!u@&IO1S2J!u@1!s:$K!u@,K!y&6J!y&%L!u@,!s\$M!y&3IO1Q2M!u@/L!y&0eQ!u0;27!t}-7!t}&7O1S2N!t}1!s:$O!t},O!t}6N!t}%P!t},!s\$Q!t}3!yA$Q!t}/P!t}1i201bn0112001!|{%pB2120!#3EE!{&%!#7h+!#8-$2!s0+:!s,%w!zh%R!zh&5!zh3SO1S2T!u;$S!~g+SQ2TO2Q2S!#7512U!vd-U!vd&UO1S2V!vd1!s:$W!vd,W!#780!vd$Vf4O2S2X!vd,!s\$Y!#702UO1Q2Y!vd/X!#7$/eQ!~WL2A!}N&A!}N3Z!uO-Z!uO&ZO1S2[!uO1!s:$\!uO,\!}N6[!}N%]!uO,!s\$^!}N3ZO1Q2^!uO/]!}N3!}??6!}?&_!u1-_!u1&_O1S2`!u11!s:$a!u1,a!{@6`!{@%b!u1,!s\$c!{@3_O1Q2c!u1/b!}?K6!t}-6!t}&6O1S2d!t}1!s:$!#G/+2e!t}6d!t}%f!t},!s\$g!t}36O1Q2g!t}/f!t}1!}:Y2RO1S2h!tG$R!|K+RQ2hO2Q2R!|K3i!up-!#GM%2iO1S2j!up1!s:$k!up,k!|K6j!|K%l!up,!s\$m!|K3iO1Q2m!up/l!|K1!upNo!#Bj,o!u6%!s-%!#Bj-oO1S2n!u3,n!#Gy12oQ!#Bj%o!#Gy'2p!u;'pO1S2q!#Gy12pO1Q2q!u;,S2r!sh$rO!#Bj'4!z4%!#:f'4O1O2!uR00!uR%!s:-0!uf,!s]'2!s];!v1+g00Wgf1f0!tH'1!#7p%14usedpB0121i221s!s1$2o").
Qed.

Lemma CF_slide3 : forall s have, CF (fst (st_slide3 s have)) = CF s.
Proof.
  intros s have. unfold st_slide3. destruct (_ && _); cbn [fst]; [|reflexivity].
  dsred. destruct (ds_matches s <? 2); dsred; destruct (ds_strstart s - ds_w_size s <? ds_insert s); dsred; reflexivity.
Qed.

Lemma CF_fillw : forall s have, CF (st_fillw s have) = CF s.
Proof.
  intros s have. unfold st_fillw. destruct (negb (have =? 0)); [|reflexivity].
  pose proof (CF_read_buf s (RB_window (ds_strstart s)) have) as ER.
  destruct (read_buf s (RB_window (ds_strstart s)) have) as [x k]. cbn [fst] in ER.
  etransitivity; [|exact ER]. reflexivity.
Qed.

Lemma CF_final : forall s flush, CF (fst (st_final s flush)) = CF s.
Proof.
  intros s flush. unfold st_final. cbv zeta. destruct (_ || _); [|reflexivity]. cbn [fst].
  rewrite CF_flush_pending. etransitivity; [|apply (k_tr_stored_block CF true true keeps_CF eq_refl)]. reflexivity.
Qed.

Lemma st_final_bstate : forall s flush, snd (st_final s flush) = finish_started \/ snd (st_final s flush) = need_more.
Proof.
  intros s flush. unfold st_final. cbv zeta. destruct (_ || _); cbn [snd]; [|right; reflexivity].
  destruct (negb (_ =? 0)); [left | right]; reflexivity.
Qed.

Theorem CF_stored : forall s flush, CF (fst (deflate_stored s flush)) = CF s.
Proof.
  intros s flush. rewrite deflate_stored_eq. cbv zeta.
  generalize (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s)))))
    (CF_sloop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s)))).
  generalize (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))).
  intros last sL EL.
  destruct (negb (last =? 0)); [cbn [fst]; rewrite CF_hw, CF_wupd; exact EL|].
  destruct (_ && _); [cbn [fst]; rewrite CF_hw, CF_wupd; exact EL|].
  rewrite CF_final, CF_hw, CF_fillw, CF_slide3, CF_hw, CF_wupd. exact EL.
Qed.

Theorem sto_bstate : forall s flush, snd (deflate_stored s flush) = block_done -> flush <> Z_NO_FLUSH /\ flush <> Z_FINISH.
Proof.
  intros s flush. rewrite deflate_stored_eq. cbv zeta.
  generalize (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))).
  generalize (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))).
  intros last sL.
  destruct (negb (last =? 0)); [cbn [snd]; intros E; discriminate E|].
  match goal with |- context [st_final ?a flush] => pose proof (st_final_bstate a flush) as SB; revert SB; generalize (st_final a flush) end.
  intros [u b] SB. cbn [snd] in SB.
  match goal with |- context [if ?c then (_, block_done) else _] => destruct c eqn:C end.
  - cbn [snd]. intros _. apply andb_prop in C as [C _]. apply andb_prop in C as [C _]. apply andb_prop in C as [C1 C2].
    split; intros F; rewrite F in C1, C2; cbn in C1, C2; first [discriminate C1 | discriminate C2].
  - cbn [snd]. intros E. exfalso. destruct SB as [SB|SB]; rewrite SB in E; discriminate E.
Qed.

Theorem slow_frames5 : forall c0 s flush, FB_CALL -> BFPRE c0 s flush -> dmode s = 4 -> ds_w_size s = 32768 ->
  flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK ->
  let r := deflate_slow s flush in
  CF (fst r) = CF s /\ (snd r = block_done -> flush = Z_BLOCK).
Proof.
  intros c0 s flush HFB (HC0 & HDC & Hp & Hst & Hfl) Hm HW HFL.
  assert (HF : STI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  pose proof HDC as [[D X] V].
  assert (Hmz : 0 <= lz_meas s) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
  destruct (sloop c0 s flush HC0 HFB (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as [_ HR].
  pose proof (loop_noflush_some c0 s flush HC0 HFB (lz_fuel s) s) as NS.
  pose proof (cfloop c0 s flush HC0 HFB (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as CL.
  cbv zeta. rewrite deflate_slow_eq.
  set (lp := deflate_slow_loop (lz_fuel s) s flush) in *. clearbody lp. destruct lp as [s1 o]. cbn [fst snd] in *.
  destruct o as [bs|].
  - cbn [fst snd]. destruct HR as (_ & _ & _ & ->). split; [exact CL| intros HH; discriminate HH].
  - destruct HFL as [F0|F45]; [exfalso; exact (NS F0 HF (lz_fuel_meas s Hmz) eq_refl)|].
    assert (CU' : CF (if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) = CF s)
      by (destruct (negb _); [rewrite CF_break1|]; exact CL).
    cbv zeta.
    set (u := if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) in *. clearbody u.
    destruct F45 as [F4|F5]; subst flush.
    + destruct (deflate_tail_finish (tail_st u)) as (E1 & E2 & E3).
      rewrite E1. split; [rewrite CF_flush_block_only, CF_tail_st; exact CU'|].
      intros HH. exfalso. rewrite HH in E3. destruct E3 as [E3|E3]; discriminate E3.
    + unfold deflate_tail. change (Z_BLOCK =? Z_FINISH) with false. cbv iota.
      destruct (negb (ds_sym_next (tail_st u) =? 0)).
      * rewrite flush_block_eq'. destruct (cs_avail_out _ =? 0); cbn [fst snd negb Z.eqb].
        -- split; [rewrite CF_flush_block_only, CF_tail_st; exact CU'| intros HH; discriminate HH].
        -- split; [rewrite CF_flush_block_only, CF_tail_st; exact CU'| intros _; reflexivity].
      * cbn [fst snd]. split; [rewrite CF_tail_st; exact CU'| intros _; reflexivity].
Qed.

Lemma fwT_of_CF : forall a b, CF b = CF a -> fwT b = fwT a.
Proof. intros a b E. exact (proj2 (proj2 (proj2 (proj2 (CF_fields _ _ E))))). Qed.

Lemma fwT_put_byte : forall u c, fwT (put_byte u c) = fwT u. Proof. reflexivity. Qed.
Lemma fwT_putShortMSB : forall u h, fwT (putShortMSB u h) = fwT u.
Proof. intros u h. unfold putShortMSB. rewrite !fwT_put_byte. reflexivity. Qed.

Lemma fwT_zhdr_g : forall s, fwT (zhdr_st s) = fwT s.
Proof.
  intros s. unfold zhdr_st. cbv zeta.
  match goal with |- context [putShortMSB s ?hd] => generalize hd end. intros hdr.
  destruct (negb (ds_strstart (putShortMSB s hdr) =? 0)).
  - etransitivity; [| exact (fwT_putShortMSB s hdr)].
    etransitivity; [| exact (fwT_putShortMSB (putShortMSB s hdr) (wrap32 (Z.shiftr (cs_adler (ds_strm (putShortMSB s hdr))) 16)))].
    etransitivity; [| exact (fwT_putShortMSB _ (Z.land (cs_adler (ds_strm (putShortMSB s hdr))) 65535))].
    reflexivity.
  - etransitivity; [| exact (fwT_putShortMSB s hdr)]. reflexivity.
Qed.

Section PathProofG.
  Variables (inp : list Z) (flush : Z).
  Variable c0 : cstrm.
  Variable s0 : deflate_state.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hs0 : ds_strm s0 = c0.
  Hypothesis D0 : dwf s0.
  Hypothesis HFL : flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK.
  Hypothesis HAO : cs_avail_out c0 < 2^31.
  Hypothesis HIN : cs_input c0 = arr_of_list inp.
  Hypothesis HIL : zlength inp < 2^31.
  Hypothesis HIB : Forall (fun b => 0 <= b < 256) inp.
  Hypothesis HWS : ds_w_size s0 = 32768.
  Hypothesis HHS : ds_hash_size s0 = 32768.
  Hypothesis HLBS : ds_lit_bufsize s0 = 16384.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Abbreviation ST := (RefDeflSafeI4.ST c0 s0).

  Definition P2g (s : deflate_state) : Prop := ST s /\ PATG s.

End PathProofG.

Section Api.
  Variables (ds : deflate_state) (zc : ZCall) (flush : Z).
  Hypothesis HDD : DD ds.
  Hypothesis Hzc : dcall_wf zc.
  Hypothesis P : PATG ds.
  Hypothesis HWS : ds_w_size ds = 32768.
  Hypothesis HHS : ds_hash_size ds = 32768.
  Hypothesis HLBS : ds_lit_bufsize ds = 16384.
  Hypothesis HFL : flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK.
  Hypothesis HIL : zlength (zc_input zc) < 2^31.
  Hypothesis HAO : zc_avail_out zc < 2^31.

  Let c0 := cstrm_of_call zc.
  Let d0 := set_strm ds c0.

End Api.

