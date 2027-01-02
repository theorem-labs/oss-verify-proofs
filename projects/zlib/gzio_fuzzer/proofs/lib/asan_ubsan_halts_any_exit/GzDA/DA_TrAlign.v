(* SPDX-License-Identifier: MIT *)
(** * GzDA.DA_TrAlign: _tr_align on gzio_fuzzer's image (row 3)

    trees.c's _tr_align, at 0x1d564: send_bits(STATIC_TREES << 1, 3), send_code(END_BLOCK, static_ltree) (code 0,
    length 7), bi_flush.  A leaf.  [tr_align_eq4] adds bi_valid 14..16 to the model's [TrSmallModel.tr_align_eq1-3];
    [tr_align_spec] is [DA_Stmt.tr_align_stmt], walked in the kit's emit view ([P.Z_tr_emit.EM]).  The machine's
    four paths: bi_valid 0..5 (one byte out), 6 (two), 7..13 (two), 14..16 (three). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_kit Z_tr_emit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees SendModel BitsModel BitsModel2 FillWinModel TrSmallModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDA Require Import DA_Stmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_DA_TrAlign () := KReplay.lz_vm "##BWI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3C!ul78eq_ind_r!v282eq!v1>6moduloC45stdpp9bitvector;definitions;bv_unsigned!u`>N02!snA7Z_to_bv!t\=shiftrC99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState<!u0'_li!x3=>pow_pos_nonneg!vh84True!vj>:pow!sf&K!sf19Datatypes4list01I4!sj&9micromega:ZM!s1';!t#%!up$!{P4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!t8E7!t8<6option02!x9<8B!v;&C!{&@CZ!sT$Checker_soundK!#4N:1!y0=bool00K!sFA1!tZA=!tZ0C!{x<4find!#6a+7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Tran!#7u$!t8?@reflexive_proper!sS?:respectful!sM?I!sz,!t+0xy!s\?J!sR,eq_dom!sc,!ugE<eq_R!sU'I!#8k?2bv!#6Z=9!#8h$_wd!tCE8symmetry!tnIS!sT%ic!u|??eq!wO&!vP&!#:Ac4GzDA:DA_TrAlign6hi8_16!t#e1P9Z_tr_emit@lo16!#=R'_wz!w#=mod_small".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma tr_align_eq4 : forall s, 0 <= ds_bi_buf s < 2 ^ 16 -> 14 <= ds_bi_valid s <= 16 ->
  tr_align s = upd4 s (arr_set (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)))
                                         (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
                                (ds_pending s + 1 + 1) (wrap8 (Z.shiftr (wrap16 2) (16 - ds_bi_valid s))))
                      (ds_pending s + 1 + 1 + 1) (Z.shiftr (Z.shiftr (wrap16 2) (16 - ds_bi_valid s)) 8) (ds_bi_valid s - 14).
Proof.
  intros s Hbb H. rewrite tr_align_unfold.
  rewrite (send_bits_flush_eq s 2 3) by (unfold Buf_size; lia).
  rewrite send_bits_keep_eq by (rewrite upd4_bi_valid; unfold Buf_size; lia).
  rewrite sb_nb_0 by (rewrite upd4_bi_buf; apply shiftr_wrap16_range; unfold Buf_size; lia).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_bi_valid, upd4_upd4.
  rewrite bi_flush_eq8 by (rewrite upd4_bi_valid; unfold Buf_size; lia).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_bi_valid, upd4_upd4.
  unfold Buf_size. f_equal. lia.
Qed.

(** the high byte of a 16-bit cell, read back (lbu 1(p)) *)
Lemma hi8_16 : forall (w : word) y, bv_unsigned w mod 2^16 = y mod 2^16 -> 0 <= y < 2^16 ->
  bv_unsigned (wz (bv_unsigned (Z_to_bv 8 (Z.shiftr (bv_unsigned w) 8)))) mod 2^16 = Z.shiftr y 8 mod 2^16.
Proof.
  intros w y H Hy.
  pose proof (hi8_lo16 w y H) as E.
  assert (Rb : 0 <= bv_unsigned (Z_to_bv 8 (Z.shiftr (bv_unsigned w) 8)) < 2^8).
  { pose proof (bv_unsigned_in_range 8 (Z_to_bv 8 (Z.shiftr (bv_unsigned w) 8))) as R. unfold bv_modulus in R. cbn in R. cbn. lia. }
  assert (Rs : 0 <= Z.shiftr y 8 < 2^8).
  { rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
  rewrite unsigned_lit in E by lia. rewrite unsigned_lit by lia.
  rewrite (Z.mod_small (bv_unsigned (Z_to_bv 8 (Z.shiftr (bv_unsigned w) 8))) (2^8)) in E by lia.
  rewrite (Z.mod_small (bv_unsigned (Z_to_bv 8 (Z.shiftr (bv_unsigned w) 8))) (2^16)) by lia.
  rewrite E. rewrite wrap8_mod, wrap16_mod, (Z.mod_small y) by lia.
  rewrite !(Z.mod_small (Z.shiftr y 8)) by lia. reflexivity.
Qed.

(** the same, the cell holding a literal (its read normalises [bv_unsigned (wz X)] to [X mod 2^64]) *)
Lemma hi8_16z : forall X, 0 <= X < 2^16 ->
  bv_unsigned (wz (bv_unsigned (Z_to_bv 8 (Z.shiftr (X mod 18446744073709551616) 8)))) mod 2^16 = Z.shiftr X 8 mod 2^16.
Proof.
  ltac2:(KReplay.run1z (kr_t_DA_TrAlign ()) [] "##H=p%1p%2p'2g0000S10g000NS11g000iS12g001ES13f0O!s2$cS14f0g002?S15g002\S16g003:S17g003_S18O1O1S19Q16Q17!s%-!s?$O1S1:O1S1;O1S1<O2S1=O2O2S1>g004DQ10f1Q!tY$4bS1?!s1%5<S1@g005\S1Ag006FS1B!s~';!s|%CO1S1Dg006dS1EQ1DQ1AQ1BQ!t=%FQ1EQ1Fg007JS1Gf0!tm$!sA$HO2!s$'Q1=O2Q1@Q1Gf2Q1H!s8&O3i201zpB0120g007jf1g009DS1IQ!u`&!tM$JO2Q14Q13Q19O2S1KQ12!s4$!s?-5!sX$JO2S1LO2pB1000!s+%!sS'!sa$Mg009lS1Ng00:HS1O!s]%f1O3pB0000i212Ha!tb$1Q1MQ1N!sf'!s}/!sC$!ts%!w3$PQ!tc,<!tc,=!tX1S1Q!sy'!tF%<!tF,!t@%S1R!tC1=!tC1S1S!x%%:lS1Tg00;LS1UO1g00<8S1VQ!s3'X!x`$O2S1Wg00=6S1XQ10!sB$=TS1Yg00>8S1Z!s;'>cS1[g00?BS1\Q1\g00?bS1]g00@BS1^Q!sQ&Q1[Q!sG$Q!sB%fS1_!sB:AJS1`!t|%B5S1aQ10Q13!{Y$BXg00C?!s8$8O2S1bO4g00CbS1cO7S1dQ!s|9Q!sw$Q1bg00DBS1eg00DiS1f!s<$!t0%!xU$g!za$;O1O3O4Q1cO7O7S1hg00ELS1iQ1\O1Q!uL9Q!tLEQ1eQ!tB&gQ1D!t2-O8g00En!sd,]O2S1jg00FPf0f2g00GBg00G\S1kg00H<S1lO2Q1?Q!s6%\f0f!|@$lO3dg00IH!vU%f!u@$S1mi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!yu$5!sr$>Q11!yu%!y7%nQ14f1!{F$!z'05f0f6f5O2i267__arith!s{$6i276__sat0!s6$7i28!s6%1!s6$8i29!s6%2!s6$9i2:!s6%3!s6$:!ug&0Q1AQ1DQ1EQ1Df1O2O2f1O3!sB62O2S1oO2f2O3g00Ig!sG$?!z{'Ja!w4&@!s\/!s2$!#4O%Q1Gf3Q1HO2S1pO2S1qO2S1rO2S1sO2S1t!#4Q+!sg<!t`03!#6\$u!sz&vO2S1wO2S1xO2S1yO2S1z!sz$g00KQS1{!u$$0Q10i2;1b!w#$;i2<1a!s1$<S1|g00L>S1}!sP+!sK%!u^'Q!s@,!s7'!s-%O4S1~O4S20g00LeS21Q1|Q!s4$M[S22!sv4~Q!s;,!vb+NRS23!sv&O4O3!v&$tQ1zQ1{g00OAS24Q1DO1S!y]$!sr%S26Q1}Q!yo&?Q25O1S27!th-28Q21Q26Q28Q22!sP,!u7$!t?,3!v{%O1Q1sQ1yQ!vN%25!t5$0S29!ut&25!sc,7O4S2:!t,$9Q2:!uK&25Q27Q23!tZ$!t$%E!t$&rQ1xQ1{Q24Q1FO1S2;!u?-<!u?$;!u?';O1S2=!u?/>!t8$<Q2>!u?$;!u??FO1Q1qQ1w!u?';!u?'?!u?'!xF,2=O4S2@!t,$?Q2@!u?';Q2=!u?$;!u?-!t$$pQ1vg00Odf3Q1ug00PG!x;1Q2!y8&uf3f0O6Q1HQ1Hg00QaS2A!sR$HO2O6O7!s$%Q1=Q1=Q!sA&=O2O:!xn$p!s3$S2BQ2B!sD&2BO2O9i2=5lemm!#;o$=f0g00RMQ1of2g00Sff2O1f1O4O2i2>1H!~U$>Q1@f1!#@N3!s%~!s%jC!#B@$!s$~!s$8S2CO2g00UEf1Q2CQ1PQ1QQ1RQ1S!wm$TQ1UO1Q!#>3%Q1WQ!#=z%Q1Y!#:]8hQ!#;Aha!xw$CO2!#;>,Q1jQ1m!#:4$!#:$$!#9w$!#9o3!#9e%!se$!#9e24f3O!sd%6!#9P$!#9F$O3O6i2?2HX!st$?i2@1!s1%@o").
Qed.

Lemma tr_align_spec : tr_align_stmt.
Proof.
  unfold tr_align_stmt. intros until m. intros ST MI BI ROOM ->. unfold Z_TR_ALIGN.
  pose proof BI as (RBV & RBB & RPD).
  pose proof (sb_nb_range s 2) as RNB.
  pose proof (munch_refl [(dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + DS_PEND)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + DS_PEND)] m) as MUf.
  open_DST ST. lay_open LAY. pose proof (ln_pend _ LENS) as LNP.
  pose proof (EM_of_groups _ _ _ GA GD Gpend LNP) as EMH. clear GA GD Gpend.
  open_EM EMH.
  do 3 zstep. zs.
  zstep. zstep. zstep. zstep. zstep.
  match goal with |- context [wz (Z.lor ?a ?b)] => remember (wz (Z.lor a b)) as w eqn:Ew end.
  assert (LO : bv_unsigned w mod 2^16 = sb_nb s 2 mod 2^16) by (rewrite Ew, sb_nb_canon by lia; apply or_lh_sllw; lia).
  clear Ew.
  zstep.
  zstep. br_cases K.
  - (* bi_valid < 14: send_bits(2, 3) keeps *)
    zs. zstep. zs. zstep. br_cases K2.
    + (* bi_valid + 3 < 10: send_code(0, 7) keeps *)
      zs. zstep. zs. zstep. br_cases K3.
      * (* bi_valid = 6: bi_flush puts a short *)
        assert (E6 : ds_bi_valid s = 6) by lia.
        rewrite (tr_align_eq2 s RBB E6) in ROOM. rewrite upd4_pending in ROOM.
        zstep. zstep. zstep. zstep. zstep. zstep.
        pb_store Gpend (ds_pending_buf s) 65536 (dl_Ab L) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)) ltac:(apply lo8_wrap8_land; exact LO).
        zstep. zstep. rd_c2 GD 55%nat 1. zstep. zstep. zstep. zstep.
        pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) 65536 (dl_Ab L) (ds_pending s + 1)
                 (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)) ltac:(apply hi8_lo16; exact LO).
        zs. zs. zstep.
        apply evt_done. unfold tr_align_post. do 15 eexists. eexists.
        split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
        rewrite (tr_align_eq2 s RBB E6). tr_groups MUf WM.
        lazymatch type of GA with rw_cells _ ?mc _ _ =>
          assert (EMF : EM mc L s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)))
                                          (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
                              (ds_pending s + 1 + 1) (wz 0) (wz 0)) by close_EM GA GD Gpend end.
        destruct (EM_to_groups _ _ _ _ _ _ _ 0 0 EMF eq_refl eq_refl) as (HA & HD & HP).
        constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact HP| close_lens_with LENS ltac:(unfold upd4)| exact LAY].
      * (* bi_valid 0..5: bi_flush puts a byte *)
        rewrite (tr_align_eq1 s RBB ltac:(lia)) in ROOM. rewrite upd4_pending in ROOM.
        zstep. zstep. br_cases K4; [exfalso; lia|].
        zstep. zstep. zstep. zstep. zstep.
        pb_store Gpend (ds_pending_buf s) 65536 (dl_Ab L) (ds_pending s) (wrap8 (sb_nb s 2)) ltac:(apply lo8_wrap8; exact LO).
        rd_c2 GD 55%nat 1. zstep. zs. zstep. zstep. zstep. zstep. zstep.
        apply evt_done. unfold tr_align_post. do 15 eexists. eexists.
        split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
        rewrite (tr_align_eq1 s RBB ltac:(lia)). tr_groups MUf WM.
        lazymatch type of GD with rw_cells _ ?mc _ ?cs =>
          lazymatch cs with context [C2 ?wb] => lazymatch cs with context [C4 ?wv :: CB 4 _ :: C4 (wz 0) :: C8 (wz (ds_high_water s)) :: CB 4 _ :: C4 (wz 0) :: nil] =>
            assert (EMF : EM mc L s (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (sb_nb s 2))) (ds_pending s + 1) wb wv)
              by close_EM GA GD Gpend;
            assert (E2 : le2 wb = le2 (wz (Z.shiftr (sb_nb s 2) 8))) by (apply le2_wz_mod; apply hi8_16; [exact LO| exact RNB]);
            assert (E4 : le4 wv = le4 (wz (ds_bi_valid s + 2))) by (do 2 f_equal; lia)
          end end end.
        destruct (EM_to_groups _ _ _ _ _ _ _ _ _ EMF E2 E4) as (HA & HD & HP).
        constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact HP| close_lens_with LENS ltac:(unfold upd4)| exact LAY].
    + (* bi_valid 7..13: send_code(0, 7) puts a short *)
      rewrite (tr_align_eq3 s RBB ltac:(lia)) in ROOM. rewrite upd4_pending in ROOM.
      zstep. zstep. zstep. zstep. zstep.
      pb_store Gpend (ds_pending_buf s) 65536 (dl_Ab L) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)) ltac:(apply lo8_wrap8_land; exact LO).
      zstep. zstep. rd_c2 GD 55%nat 1. zstep. zstep. zstep. zstep.
      pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) 65536 (dl_Ab L) (ds_pending s + 1)
               (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)) ltac:(apply hi8_lo16; exact LO).
      zs. zs. zs. zstep. zstep. zs. zstep. br_cases K3; [|exfalso; lia].
      zstep. zstep. br_cases K4; [|exfalso; lia].
      zstep.
      apply evt_done. unfold tr_align_post. do 15 eexists. eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      rewrite (tr_align_eq3 s RBB ltac:(lia)). tr_groups MUf WM.
      lazymatch type of GD with rw_cells _ ?mc _ ?cs =>
        lazymatch cs with context [C4 ?wv :: CB 4 _ :: C4 (wz 0) :: C8 (wz (ds_high_water s)) :: CB 4 _ :: C4 (wz 0) :: nil] =>
          assert (EMF : EM mc L s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)))
                                          (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
                              (ds_pending s + 1 + 1) (wz 0) wv) by close_EM GA GD Gpend;
          assert (E4 : le4 wv = le4 (wz (ds_bi_valid s - 6))) by (do 2 f_equal; lia)
        end end.
      destruct (EM_to_groups _ _ _ _ _ _ _ 0 _ EMF eq_refl E4) as (HA & HD & HP).
      constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact HP| close_lens_with LENS ltac:(unfold upd4)| exact LAY].
  - (* bi_valid 14..16: send_bits(2, 3) puts a short *)
    rewrite (tr_align_eq4 s RBB ltac:(lia)) in ROOM. rewrite upd4_pending in ROOM.
    zstep. zstep. zstep. zstep. zstep.
    pb_store Gpend (ds_pending_buf s) 65536 (dl_Ab L) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zstep. zstep. rd_c2 GD 55%nat 1. zstep. zstep. zstep. zstep.
    pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) 65536 (dl_Ab L) (ds_pending s + 1)
             (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)) ltac:(apply hi8_lo16; exact LO).
    zs. zstep. zs. zstep.
    assert (R2 : 0 <= Z.shiftr (wrap16 2) (16 - ds_bi_valid s) <= 2).
    { change (wrap16 2) with 2. rewrite Z.shiftr_div_pow2 by lia.
      pose proof (Z.pow_pos_nonneg 2 (16 - ds_bi_valid s) ltac:(lia) ltac:(lia)) as P.
      split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; nia]. }
    replace (bv_swrap 32 (Z.shiftr 2 ((16 - ds_bi_valid s) mod 32))) with (Z.shiftr (wrap16 2) (16 - ds_bi_valid s)).
    2:{ rewrite (Z.mod_small (16 - ds_bi_valid s) 32) by lia. change (wrap16 2) with 2 in *. symmetry. apply bv_swrap_small.
        assert (HM : bv_half_modulus 32 = 2147483648) by reflexivity. rewrite HM. lia. }
    zstep. zs. zstep. zs. zstep. br_cases K2; [exfalso; lia|].
    zs. zstep. zs. zstep. br_cases K3; [exfalso; lia|].
    zstep. zstep. br_cases K4; [exfalso; lia|].
    zstep. zstep. zstep. zstep. zstep.
    pb_store Gpend (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) (ds_pending s + 1)
                            (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
             65536 (dl_Ab L) (ds_pending s + 1 + 1) (wrap8 (Z.shiftr (wrap16 2) (16 - ds_bi_valid s))) ltac:(apply lo8_wz_wrap8; lia).
    rd_c2 GD 55%nat 1. zstep. zs. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. unfold tr_align_post. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    rewrite (tr_align_eq4 s RBB ltac:(lia)). tr_groups MUf WM.
    lazymatch type of GD with rw_cells _ ?mc _ ?cs =>
      lazymatch cs with context [C2 ?wb] => lazymatch cs with context [C4 ?wv :: CB 4 _ :: C4 (wz 0) :: C8 (wz (ds_high_water s)) :: CB 4 _ :: C4 (wz 0) :: nil] =>
        assert (EMF : EM mc L s (arr_set (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)))
                                                  (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
                                         (ds_pending s + 1 + 1) (wrap8 (Z.shiftr (wrap16 2) (16 - ds_bi_valid s))))
                            (ds_pending s + 1 + 1 + 1) wb wv) by close_EM GA GD Gpend;
        assert (E2 : le2 wb = le2 (wz (Z.shiftr (Z.shiftr (wrap16 2) (16 - ds_bi_valid s)) 8)))
          by (apply le2_wz_mod; apply hi8_16z; lia);
        assert (E4 : le4 wv = le4 (wz (ds_bi_valid s - 14))) by (do 2 f_equal; lia)
      end end end.
    destruct (EM_to_groups _ _ _ _ _ _ _ _ _ EMF E2 E4) as (HA & HD & HP).
    constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact HP| close_lens_with LENS ltac:(unfold upd4)| exact LAY].
Qed.

Lemma tr_align_g : tr_align_stmt.
Proof. exact tr_align_spec. Qed.
