(** * LkFetch2 — the TWO-LEVEL fetch kills for the K3 good-only walks
    (q7-decode leavekill fork, 2026-08-22, OFF-TREE SCRATCH).

    LkFetch's no-starve/no-fuel package at the BUILT tables: ownership
    is [zr_two_own_v3] (root leaves + sub-table pointers + the max==1
    marker), so a starve point has three shapes and each dies against
    the premise's [hdecode] success on the same stream:

      - LEAF: the fixed-table argument verbatim (the decodable word is
        a proper prefix of the owner's, refuting prefix-freeness);
      - POINTER: any child's full code extends the root index the
        whole stream spells, so the decodable word is its proper
        prefix — same refutation, child 0 as witness;
      - MARKER: root = 1 and the stream is empty at the starve, so
        the decodable word is [] — dead against [zr_no_short_code].

    The sub-table starve ([inf_fetch2]) uses the selected child at the
    machine's window index: [zr_spell_two] + [zrA_shiftr_bits_mod]
    spell the stream's first [|cw0|] bits as exactly the child code's
    truncation, so the decodable word is again a proper prefix.

    PA-EXPORTS: lk_decode_two_no_leave, lk_decode_two_no_fuel. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Bits BwStream ZBitsIn Huff DeflateSpec Inflate
  DecodeBridge ItGWidth ItGClassHead.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import
  ZReproQ6M ZReproQ6P ZReproQ6T A1StmtsV3 A1core.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require W2Stream.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import LkFetch.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import ZReproQ6A.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_LkFetch2 () := KReplay.lz_vm "#$2rC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel4Base4ztblI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list!sF>3nat00I!u+wCode!tH45Logic3and00C56Stdlib6ZArith6BinInt1Z2ltK!ue?1!s`>e!s`@2!sD=8positive01!sKG3!xXsHuff<ValidLengthsK!wz@2!sEA1!w>82eq00!zaw6c_bits!{dxc_op!x_<3sub!tDr<ItGClassHead?zr_ptr_children!uXw5c_valC!x>;7nat_ind!}[r7ZBitsIn2BR!#3F>bool!yJt!tJ'5br_wf!t'z7br!zS%!uR+5Lists7ListDef6firstn!yq<6to_natC8!tlb9ZReproQ6A9br_stream!y]tits:write!ui$!x=<6option!x_?prod!#3'tHuff7hdecode!t&w:code_tab!#8O-!us:1K!usA1C!#:R7not!}9sInflate5Fetch!|tu!t,&=inf_fetch2_goK!u:~h02!t,~ch03!wa86eq_ind!#;975Fals!#?n:4True00K!sB=!xz99!s{$_ind!#3D;8leb_spec!#:Y<ad!se=6shiftr!#5qy:!#5q%_of!~g<8BoolSpec!#C/=3leb!x_~ch01!uxz;br_pullbyte!xQ88!yj%_r!us=pow!#DXF2!#98c6A1core?zrA!w}%wind!tK/!#4u2list01I4!u0&9micromega:ZM!s1';!uE%!t^$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eK!#3$4!vP-uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#Jr<!v>%!uvG3!#<mC2!t~I5!t~E3!x]<8B!t^&!sH6!{j-CZ!sT$Checker_sound!#8[72eq!#>u>bool01!t:A=!t:0!sR6!{|&4find!#G9}hol!#9mBl!tM~have!#Jl}i!#IF<>pow_pos_nonneg!sN<:pow!sJ&!zhI!}ZF4!#T=9x!#H8x8code_fo!#:[<6of_nat!#Q';6length!sF<3ap!#TC34Znat5Nat2Z9i!w,'!#:CA!~k7!#:C:!#3?D5Psatz06!sOK!tLO1!#Oom>br_wf!#?g+!{vy@!#@r,_step!~5~next!#Xjv4zarr!w@nB!#T1'!v9+!yCK4!~E>3Pol!#an>1Z!#L%95proj1!xo~!xo+none!vgn@!vg,!#31%!#GN;mul!#5;v=!#VM%!#=M$!#<?'!#['$4List2In!tGw9is_prefix!t+wA!#Wp+_In_if!#Na25Peano2le00!yi23Nat3add!#?C5;ZifyClasses;rew_iff_rev!sQB5mkrel!#87=6inj_le!smB6mkapp2!sn+5!sm$8!u?$Na!u-,!t6=7inj_!uQ/!xU-:!z?%_app!wWw@!x]+_!#ah%!wV9t!vEDt!vEB7!w_&!#?6D5!#3S<2!sA87f_equ!#h43!sC&iff_sym!wFCiff!~D<;le_gt_cases!#@{8or!zo9min!s=7sub!#3Y=ax!yc@!sc6!uC-;inj_sub_max!{gEapp!sK68ZifyInst@!#B$$_!#gT$_eq!u+<8max_spec!#M]E6!uU@m!#Fe,!sF65min_l!|97=!{$%!{/+!sH59app_nil_!#\jr4BitsA!#hr+!#9,&!~/7!tt&app!#:PlT<zr_spell_two!uSr;ZBitsBridge!#lT{<Decode!t4%Fbr_inde!yh$lls!tA'!#Ig;modulo!#\zjCzrA_!#c&$!x<%mod!ue~eC!yO-mod_pow2!}L69SatDivModCZ!sN$!#KK$!#OYB7div!u8$!#3w;div!sC<=!t_%s_bou!#g8=!sM$neg!sM25!#3U$PreOmega1Z;div_0_r_ext!sL>mod!sL4!#5A/Z2Nat2id!sD>!#<D+!#7W56eq_sy!{'~geA!~G&!xK,!~m7;!~m'll2!#=wvC!#=w+of!#5q&!t6vF!#C`,!#?7&ree!#\EA2".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  Fuel: the sub-table fetch never answers FetchFuel either.
   ========================================================================== *)

Lemma lk_fetch2_go_no_fuel : forall f (t : ztbl) (lst : Code) (b : BR),
  0 <= br_have b -> (Z.to_nat (br_have b) < f)%nat ->
  inf_fetch2_go f t lst b <> FetchFuel.
Proof.
  induction f as [|f IH]; intros t lst b Hv Hf; [lia|].
  cbn [inf_fetch2_go]. cbv zeta.
  destruct (Z.leb (c_bits lst
                   + c_bits (t (c_val lst
                                + Z.shiftr (br_bits_of
                                              (c_bits lst + c_op lst) b)
                                           (c_bits lst))))
                  (br_bits b)); [discriminate|].
  destruct (br_pullbyte b) as [b1|] eqn:EP; [|discriminate].
  assert (Hne : br_have b <> 0).
  { intro E0. rewrite (proj2 (br_pullbyte_none b) E0) in EP.
    discriminate. }
  destruct (br_pullbyte_step b b1 EP) as (Hh1 & _ & _ & _).
  apply IH; lia.
Qed.

(* ==========================================================================
   2.  Root fetch: no starve under two-own + declarative success.
   ========================================================================== *)

Lemma lk_fetch_go_two_no_starve :
  forall (T : ztbl) (root : Z) (lens : list nat) (ent : nat -> Code),
    0 < root <= 15 ->
    ValidLengths lens 15%nat ->
    zr_two_own_v3 T root lens ent ->
    forall f b (sym0 : nat) (rem0 : list bool) b',
      br_wf b ->
      hdecode (code_table lens 15%nat) (br_stream b)
      = Some (sym0, rem0) ->
      inf_fetch_go f T root b <> FetchLeave b'.
Proof.
  intros T root lens ent Hroot HV Hown.
  induction f as [|f IH]; intros b sym0 rem0 b' Hwf Hdec;
    cbn [inf_fetch_go]; cbv zeta; [discriminate|].
  pose proof (DecodeBridge.br_bits_of_in_range root b ltac:(lia)) as Hir.
  destruct (Z.leb_spec (c_bits (T (br_bits_of root b))) (br_bits b))
    as [Hle|Hgt]; [discriminate|].
  destruct (br_pullbyte b) as [b1|] eqn:EP.
  - (* a successful pull transports everything *)
    assert (H31 : br_bits b <= 31).
    { pose proof (zrA_two_own_cbits T root lens ent ltac:(lia) Hown
                    (br_bits_of root b) Hir). lia. }
    assert (Hwf1 : br_wf b1) by (apply (br_wf_pullbyte b b1 Hwf H31 EP)).
    pose proof (br_stream_pullbyte b b1 Hwf EP) as HS1.
    apply (IH b1 sym0 rem0 b' Hwf1).
    rewrite HS1. exact Hdec.
  - (* THE STARVE POINT *)
    intros _.
    assert (Hh0 : br_have b = 0)
      by (apply (proj1 (br_pullbyte_none b)); exact EP).
    pose proof (br_stream_length b Hwf) as HL.
    rewrite Hh0 in HL.
    destruct (hdecode_sound nat (code_table lens 15%nat)
                (br_stream b) sym0 rem0 Hdec)
      as (cw0 & Hin0 & Hpf0 & Hsplit).
    assert (Hcf0 : code_for lens 15%nat sym0 = Some cw0)
      by (apply (proj1 (code_table_In_iff lens 15%nat sym0 cw0));
          exact Hin0).
    assert (Hlen0 : (length cw0 <= length (br_stream b))%nat)
      by (rewrite Hsplit, length_app; lia).
    destruct (Hown (br_bits_of root b) Hir)
      as [ (sym & cw & Hcf & Hcwr & HTi & Hcb & Hpref)
         | [ (Hcb & Hop & Hval & Hwc & Hch)
           | (Hrec & Hro1 & Hns & Hnl) ] ].
    + (* LEAF: the fixed-table refutation *)
      rewrite HTi, Hcb in Hgt.
      assert (Hcwlt : (length cw0 < length cw)%nat) by lia.
      assert (Hspell : write_bits (length cw0) (br_bits_of root b) = cw0).
      { pose proof (br_index_spells_stream (Z.of_nat (length cw0)) root b
                      ltac:(lia) ltac:(lia)) as HS.
        change ZBitsBridge.br_stream with br_stream in HS.
        rewrite Nat2Z.id in HS.
        rewrite (is_prefix_firstn cw0 (br_stream b) Hpf0) in HS.
        exact HS. }
      assert (Hsub : firstn (length cw0) cw = cw0).
      { rewrite <- Hpref.
        rewrite firstn_firstn.
        rewrite Nat.min_l by lia.
        rewrite (DecodeBridge.firstn_write_bits (Z.to_nat root)
                   (length cw0) (br_bits_of root b)) by lia.
        exact Hspell. }
      assert (Hpfx : is_prefix cw0 cw = true)
        by (apply is_prefix_of_firstn; exact Hsub).
      assert (Hin : In (cw, sym) (code_table lens 15%nat))
        by (apply (proj2 (code_table_In_iff lens 15%nat sym cw));
            exact Hcf).
      assert (Hne : (cw0, sym0) <> (cw, sym)).
      { intro E. injection E as Ecw _.
        apply (f_equal (@length bool)) in Ecw. lia. }
      pose proof (code_table_prefix_free lens 15%nat HV
                    cw0 sym0 cw sym Hin0 Hin Hne) as Hff.
      rewrite Hpfx in Hff. discriminate.
    + (* POINTER: child 0 as the long witness *)
      rewrite Hcb in Hgt.
      assert (Hspell : write_bits (length cw0) (br_bits_of root b) = cw0).
      { pose proof (br_index_spells_stream (Z.of_nat (length cw0)) root b
                      ltac:(lia) ltac:(lia)) as HS.
        change ZBitsBridge.br_stream with br_stream in HS.
        rewrite Nat2Z.id in HS.
        rewrite (is_prefix_firstn cw0 (br_stream b) Hpf0) in HS.
        exact HS. }
      destruct (Hch 0 ltac:(split; [lia|];
                            apply Z.pow_pos_nonneg; lia))
        as (sym & cw & Hcf & Hrng & HTj & Hcbj & Hsp).
      assert (Hcwlt : (length cw0 < length cw)%nat) by lia.
      assert (Hsub : firstn (length cw0) cw = cw0).
      { rewrite <- Hsp.
        rewrite firstn_firstn.
        rewrite Nat.min_l by lia.
        rewrite firstn_app.
        rewrite write_bits_length.
        replace (length cw0 - Z.to_nat root)%nat with 0%nat by lia.
        cbn [firstn]. rewrite app_nil_r.
        rewrite (DecodeBridge.firstn_write_bits (Z.to_nat root)
                   (length cw0) (br_bits_of root b)) by lia.
        exact Hspell. }
      assert (Hpfx : is_prefix cw0 cw = true)
        by (apply is_prefix_of_firstn; exact Hsub).
      assert (Hin : In (cw, sym) (code_table lens 15%nat))
        by (apply (proj2 (code_table_In_iff lens 15%nat sym cw));
            exact Hcf).
      assert (Hne : (cw0, sym0) <> (cw, sym)).
      { intro E. injection E as Ecw _.
        apply (f_equal (@length bool)) in Ecw. lia. }
      pose proof (code_table_prefix_free lens 15%nat HV
                    cw0 sym0 cw sym Hin0 Hin Hne) as Hff.
      rewrite Hpfx in Hff. discriminate.
    + (* MARKER: the stream is empty, dead against no-short *)
      assert (Hc1 : c_bits (mkCodeT 64 1 0) = 1) by reflexivity.
      rewrite Hrec, Hc1 in Hgt.
      assert (Hnil : cw0 = []).
      { apply length_zero_iff_nil. lia. }
      subst cw0.
      exact (Hns sym0 [] Hcf0 ltac:(cbn [length]; lia) eq_refl).
Qed.

(* ==========================================================================
   3.  Sub-table fetch: no starve under the children pack.
   ========================================================================== *)

Lemma lk_fetch2_go_no_starve :
  forall (T : ztbl) (root : Z) (lens : list nat) (ent : nat -> Code)
         (i0 : Z) (h0 : Code),
    0 < root <= 15 ->
    ValidLengths lens 15%nat ->
    c_bits h0 = root ->
    1 <= c_op h0 <= 15 - root ->
    zr_ptr_children T root lens ent i0 (c_op h0) (c_val h0) ->
    forall f b (sym0 : nat) (rem0 : list bool) b',
      br_wf b ->
      root <= br_bits b ->
      firstn (Z.to_nat root) (br_stream b)
      = write_bits (Z.to_nat root) i0 ->
      hdecode (code_table lens 15%nat) (br_stream b)
      = Some (sym0, rem0) ->
      inf_fetch2_go f T h0 b <> FetchLeave b'.
Proof.
  ltac2:(KReplay.run1z (kr_t_LkFetch2 ()) [] "#/74p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000g001IS1!s-$gS11g002GS12O1Q12g002fS13pB1000Q10Q13g004AS14g004\S15g0058S16f4O2S17g005VS18f4g0062S19g006PS1:Q!s%$g0075S1;O1O1S1<O1S1=O1S1>O2O2g007Z!s`$9;S1?Q!s%Lg009ZS1@!s|%AO1S1BO1S1CO1S1DO1S1EO1S1FO1!s$1S1G!tD$:9S1HQ!u|$:SS1If2O1f6O3Q14Q18Q19Q1;O1g00;nS1Jf3O1O2!s?$!s2$g00=GS1KQ1>f7O2!u@&=df9f8f7f6f5Q1Jf4!sO$?PS1Lf4O1O7!w#%@j!s-%AKS1MQ12Q!wJ$BgS1NO1Q1Mg00CGS1Of3O1Q18f@g00DdS1P!sk$2Q1HQ11Q1N!t+$FCS1QQ1Ng00FbS1RfA!s=$GBS1Sf5O1O3g00HWS1TQ!sC%f>O2O3Q1Hg00J6S1Ug00JXS1V!tX%!s~$O2S1WO1S1Xg00K8S1Y!u$%LTS1ZfAQ1GO2Q1Sf6!t-&N3S1[Q1Wg00NUS1\!sq-f5f4O!y?$]!sQ$O5S1^!tL%ONS1_g00PmS1`f8fDf?f7O4g00RRS1a!ud$3O1!zI%!s+5i202b'pB1120i214rem0!s4$1i224sy!s4&2i231b!s1$3S1bi241fpB0124Q!wD'Q!w?&Q!w:,?Q!w56Q!w0$Q1Rf@O1Q!v~'Q!vy%@O1f=!vy&Q1XQ!vR$Q1Zf@!vM1Q1]!sJ&_g00T1S1cQ!uc'S1dg00UPS1eQ1_Q1c!s+$_p-0f0g00UlS1fQ1fg00VIS1gi251hn011240003201251231012300i261e!u`$6g00VeS1hQ1af5O1f0O6!sm%WAQ1ff0O2S1ii272H0pB2127i281H!sb$8Q1^Q1dO1S1jeQ!s&$^!u4%Q1`Q1@fCf>f7O4!u:+O1ei294Hdec!sg$9i2:4Hpr!tY%:i2;3Hrb!s3$;i2<3Hw!wU%<!s+$0!s+$1!s+$2!s+$3!ve$b!ws?A!wsAB!ws5BO1f?!ws7B!ws6g00W`g00XBS1kQ1I!xl%IfEQ1kQ1Lf@!}$$X_S1lg00Y?S1mQ!sO-Jf@O1O2f7O2!s:&O2O2O1S1n!|x%oQ1Pf7O1O2g00ZaS1pQ18Q!s=-Q15!s2&Q1o!sL$[ES1q!sI/S1rO3Q1q!tG&A!tp%F!tp&!s5$lQ!tf+!s6$JfA!tf$8!tf%A!tf'!t@%Pf8!s/%NQ!t^&!s`$!vj$IfG!t#&B!t#2!s6$JfB!t#$9!t#%B!t#/S1sQ1Pf9!uM-9O1Q1sO2!yo-NQ1_f1g00[bS1tfI!t<&D!t<2!s6$JfD!t<$;!t<%!s3$S1uO2O1f;O2S1vQ1U!yF$_g00]AS1wf;O1Q1`f>fJfEf0!z{%;O1i2=1xn10112=00021012000n010!s#$20000Q1a!v9$3O1f1!v7,C!v7%H!ty&C!ty2!s6$JfC!ty$:!ty%C!v71xQ1Pf:O!{+'_Q1v!t:+S1yQ!~r&tfJ!t2&E!t22!s6$JfE!t2$<!t2%!s3$S1z!v,$!s:$!#3W'Q1gQ1fQ1f!#3H;!#3C$Q!#3>$9!#3>'Q1i!#3+$!#3#,y!~U$>3Hl!~F%>f0O1!xO&:O1Q1x!zv$^dS1{Q10fHQ10!#<Y&6!u<+f0!u70!#4G$|!y@&|g00_BS1}Q19g00__S1~Q!#?=%2!s_,O2O2i2?1z!tV$?g00`DQ1kfH!yA+S21fHf;p-0p-!#@q$0g00a\S22g00b<S23O1Q11Q2!#>$$bhS24!sK%cFS25Q10f2O2S26!zb$cdS27Q10O1O4S28g00dBS29!s8$g00d`S2:g00eDS2;!s;'eoS2<g00fNS2=Q2=g00fnS2>g00gNS2?Q!sQ&Q2<Q!sG$Q!sB$h2S2@!sB;VS2A!tt%iAS2B!uO$!#@T$O2S2Cg00idS2Dg00jKS2E!sF$~!sF+FO4g00jnS2GO7g00kNS2H!t97f4O6S2I!sK$l2S2JQ2=O1Q2:!sS7Q!uA9Q!u<9Q!u7$Q!u2&6O2S2Kg00lTS2LQ!u$&;O2S2MO4Q2GO7S2NQ!tt:5O6S2OO7Q!to+!tXWKQ2DQ!t=-P!sVBMQ!w#$m;S2Q!s7'FO3S2R!si+SO7O8O8g00m^!sq,>O2S2Tg00n@S2Uf0f2g00o2S2V!#Cb$oLS2WO2S2X!~{$!s9$lf!zF$Q2WO3dg010X!vV%f1O3S2YO4S2Zi2@4__ff!}g$@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x!#<n$Ci2D4__x!#<v$Di2E4__p!sB%Ei2F4__p!sB%F!|Z/!#Gh0f1O2!tt$14!}|$6f!z,$[f4!s:&8Q16!|]%\Q18f2Q1kf2f3O2S2]O2O2!#D#112C!s+$D!s+$E!s+$Ff0Q18fIQ1>O!#Hs&EO1Q!#Hn$IO!tM$!s9$fIfAfDO6i2G7__arith!uo$G!tY$!#4='Pf!{|$!s5$!s2$!uD$!#L>%!|D$!#4$+^O1S2_O1S2`!s7%aO!ue'!sv&g0117S2b!s{'5Q!s2%g012VS2c!vI'!tF+!sg+!sd&36S2d!sd'0!s@/4US2ef<f0O2S2f!t'&f!sw$~!s%3!tx%g!#L{/2h!#6,$H1i!vh$H!tI%!u|$2bf<O1O2f7!v80=!v8-!|f$!uf4Q2bf>!ua->O1Q!u\1>!u\4Q2d!sZ'!#8f,2ef?!uR%i!st&iQ!u%%!t|/!tH1?!tH-?!tH4?!tH8?!tH7@!tH%j!st&j!tH2!t@,!#Ce$!sc/b!#B+$!tT&A!tT4A!tT8B!tT7C!tT%k!st&k!tT4!tC-C!tC-C!tC4!#?U%!sU,!#An$1!s7,E!sf-F!sf4F!sf'0Q22Q!#;j-Q!#;Z$!~7$lQ!#;A%!#8`;P!#79+PO8Q2TQ2Z!#4M$!#4A$!#48$!#40$S2m!v/$8Q16f0!u3'!t8%n!~r/S2of0Q2bfHO1f!v>$212G!sk$!#@5%f1f0O2n20!#CT&12!s/&i2I3_H!#@|$Ii2J2Hh!s2$J!sY=!sy%i2K2_!#M=$K!sR+1!sR3O5!|N-lQ1mQ21f;O2fHO2S2p!w8&pQ1}Q20Q1KQ21f!{@$O2O2g0162S2q!sA&1kfI!#AY+IO2S2r!sg%16Q2!y@$s!t9'!sT$JQ1J!x$%S2tfJO2S2u!sW+!t@+1kfKQ1JfG!sO%vfKO2O2S2w!#6}0!y@'!t6$xQ1gg016ZS2y!sm,LQ1JfH!sm%zfLO2S2{f1O3pB!w0%L2Ha!vO$LQ!sh$!t{'!tX$2{O!#8?-12L!vX4vf>O2fKO2S2|O2S2}!v[$|Q2wO!#G]$0!tO&Q2{O3f2!sd01kfMQ1JfI!tn%~f@O2fM!{;%5!sJ,NQ1JfJ!sJ$30fAO2fNO2!vK,30fN!}t'0!{t88!{j,!#>l@g017>S31g017eS3!|j%!#>w$FQ2MO3Q2FO3!#>y%!|8A!#=:$!#<p&HQ10f!wZ'!zX$f1O2O3!#</-f0fPQ1JfLO1!|>SM6__sat1!s\$Mi2N!s6%!sl%N!wN,EO1Q2rO3Q1{!uK$u!#54%!w}+!vs$f0!vm%!tF$?f1!zq&!#K4$!xn2tf=O2!{-$33!w}%33!wa'!{O&O2O2f0i2O2HW!t_$O!s+$8!s2%!#P2%fA!t'0!{z'u!sr,D!#7J+zQ10fAf0f1!}G$8HS34Q12Q12Q34!#Vn+!s-'4!uw$U!#_3'1S35g018bS36fKQ1Gf1O3Q1[!#^a'0O2S37!#bZ%4Q15fLg01:?S38g01:_S39Q1N!sM%:O1S3;!#5`$3;Q2zO!#9=&HQ13fM!#P&%!#5]%O1fJf1!#Wp$4!w^'I!s:&1!{4$;fL!#XW'!#Y0/3:g01;?S3<Q1N!#Y-%LO1fIO2!s4%!~I'!t8%3O3f0O3!#4g&i2P2cw!xA$PO2i2Q3sym!s5$QO!vU%!v^A35Q36fL!vL'!v=1MQ!uy/~!uy1N!uy&IO1f3!uy$K!uy6K!uy0M!uy;Q!ut/MO1fJ!ut/I!ut$3!ut5!un'!ug%!#X$,!#W0%Q1wf?O1Q1`fBfNfI!#W'&?O1!#V~4Q1af<!#Vp%0!vSFN!vS9O!vS/1kfOQ1JfK!#?p/!v^$P!v^&KO1f5!v^$M!v^6M!v^0O!v^HOO1fL!v^/K!v^$5!v^=!uaCOQ1Gf2!ua4P!ua2!#5>+!ua1Q!ua&LO1f6!ua$Nf2!ua4!s:%!ua'P!uaHPO1fM!ua/L!ua$6!ua;!y99C!y9%FfRfM!y9'C!y9;@!y9,!vH6QQ1Gf4!vH4R!vH2!tz$N!vH5S!vH&NO1f8!vH$!#eH$!vH1!s:%!vH'R!vHHRO1fO!vH/N!vH$8!vH5!uF0RQ1Gf5!#6F01!t?%!uR'SQ38Q!#69$1O2S3=O1S3!#P0%3>Q1kfSQ1JfO!ud5T!ud&OO1f9!ud$Q!#ge&!ud-!s:%!ud%>fS!ud:=!ud0SO1fP!ud/O!ud$9!ud&1!ud'!x~9G!x~%JfVfQ!x~'G!x~;D!x~,!vS'TQ1Gf7!vS13!vS1V!vS,4O2S3?O1S3@!vS&@Q1kfVQ1JfR!vS5W!vS&R!#bH$O1fT!#cC$!vS0!s:%!vS%@fV!vS:?!vS0VO1fS!vS/R!vS$<!vS&4!vS,!u<'W!u<,5O2S3AO1S3B!u<&BQ1kfWQ1JfS!u<5X!u<&S!#r,%1fUf9!u<4!s:%!u<%BfW!u<:A!u<0WO1fT!u</S!u<$=!u<&5!u<%!xg9K!xg%NfZfU!xg'K!xg;H!xg,!v'$Y!v',7O2O1S3C!v$&CQ1kfYQ1JfU!v$5[!v$&VO1f@!v$$X!#9}$!v$0!s:%!v$%!t4'8O2S3DO1fZ!v7:D!v70ZO1fW!v7/V!v7$@!v7&8!v7'!tg'\!tg&WO1fA!tg$Yf=!tg4!s:%!tg19O2S3EO1f[!tg:E!tg0[O1fX!tg/W!tg$A!tg&9O3!wv;O!wv%Rf^fY!wv'O!wv;L!}_/13f^!uV&YO1fC!uV$[f?!uV4\f@!uV4<O2S3FO1f^!uV:F!uV0^!v$%!uV,Z!uV$D!uV&<!uV%!tB-]fA!tB4=O2S3GO1S3Hf_!tE:G!tE0_O1f\!tE/[!tE$E!tE&=O3!vs9S!vs%Vfbf]!vs'S!vs;P!vs0!u4$_fC!u44?O2S3IO1S3Jfa!u4:!sO$@O2S3K!u>0bO1f_!u>/^!u>$H!u>&@O3Q1e!tJ'O1!s0$5Q1PfWO1Q!#oS$Ife!x[&`!#E2$O1S3!#@7%!#L}%Kfcf\O6!sa&V!sa%cQ1Ifd!sa&_!#Hc$O1!s^%!tC$3Q3LQ13!s\&X!s\%eQ1If0!sL%i2R1!#}7$Rf0fbfFO1f6!t5+!tp&dQ1I!sB%!t%-!u,$cfG!vj%!uJ'Y!sX%f!#O3$!u2&0!w20CO2S3MO1S3NfeO2S3Of3!t@+!tq+3O!t8%w!sy%UQ1MO1Q2V!s1'!#[M$H!s@+1wfZ!s<$3!yC'!sB0\!sB'!yh3f!yc$`flfg!yc']!yc;Z!yc%i2S2EPpB112Sf1!t:5]O1Q1[Q1M!u{$3!u'$0!#wI/gO1Q1JfgO1O2f^O2!s:&O2S3P!uM&0fQQ3PO3S3QeQ3Qg01;\S3R!vb&JO2S3SO1S3T!#Qr%38Q!s7%UO2S3VQ!#[r%JfiO1O2Q!#[V+JfjO!#|d&!#[B'Jfk!tM%W!#[11!#Z<$!#Zy%JflO1!#Ze+!#Z_;!sO%O!#Zc:fU!tM$fUQ3WO!#gj&cO!#j|'=O1O1S3XO2fV!sX&!sN$5fX!t/,n!t/&!#n,+!#wg$1<AS3YQ23g01<aS3Zg01=MS3[!sD%>6S3\!sR$!zE$]Q!s?$Q!s:&BO2S3^!s:1?Q1@!v:%_!s9'!~c$`O3O3O3g01>_S3aO2!#[G&O3Q!#[I'4Q10!s+'5Q10f3O2S3bf2Q!#xz'f1!sG04O2S3cf4!sG,O4S3d!#d}C!#u,9!#ul86O6S3e!#],A!#vg$:!#oK,3fO2S3gQ2D!#]5,!sM$2^O2S3h!#];'!#vo-:!#voUMQ2L!t2,!#^P$3g!#^E$!#^G+!#yjuCQ2DQ3h!#wM&3i!sVA3h!sV$!#`@$!#zN$>O2!#`=-!tv/!#y&C!sj&3XO2!se'8O8!#j<B!#a&$i2T4__x3!s4$Ti2U4__x4!s4$U!s+$E!|:2Q14f4Q18f3!#aT$2O2S3j!#6t$5f1Q1kf2Q1Kf4f!#N7-!#wx+!zh$kQ18f4Q!#va$!#HN'8f3!u;$!$<b7!#wa0T!s+$U!#wm$f0Q15ft!#8z+RO2S3lO1S3mO2Q3mQ1JfpO1ftQ1PfgO1fJf>flO8!#c>N!#b|$i2V!#c4$3!s6$Vi2W4cstr!s4$Wi2X6heq_jw!s6$X!#4S%^O1!uN$g01?Kf_f2f[f0f1O5Q1Of2O1g01@ef`f3f2!#C,-2d!$9Y$KQ2df`!#5?%!#x1$!sL,g01BMS3n!sQ%kQ3n!sQ<Q1P!sL'1P!sL'2gO1S3o!#@K%g01ClS3pQ2e!sQ$2ef`O1!#M8/!ti'4!ti+a!t>;3n!sL%!td$a!td>4!td+aO1Q!t\+Q!tW%4!tW%a!tW'!$>B-fdfpfkf5!#<q$_!#C=12df6!tu+c!tu>7!tu+d!tu>7!tu+d!tu67!tu%d!tu,!t/-8!t/+e!t/>8!t/+e!t/68!t/%e!t/%!u|0hftfof9!u|%c!u|23n!$5[$!tM$g!tM>;!tM+h!tM6;!tM%h!tM'!s_-<!s_+i!s_6<!s_%i!#;&$!u+-lfxfsf=!u+%g!#HA2Pf>!s}+k!s}6?!s}%lO1O3g01EEfmf@fif?O!th%!#HU&S!$GV&mO1O3fofAfmflfkf>!#BA5wO1Q1JfwO1O2fn!#BA$!s3$S3q!#BA'aQ3qO3S3reS3sQ3rQ!#B?'ZO2S3tO1!#B<,t!#B#$!#B6&yO!#B62zO!#B65{!tB%u!#B6@|!#B6J|O!#B6=e!#7a$eQ3uO2Q18p+01AQ!#}J&ff!sM&g!sM%h!s|,~!ts%vO2S3w!#8u23YQ23Q3ZQ!#Az&FcS3x!s1%GL!s-&m!zG&S3yQ3^O3!#Az0AO2S3zQ3`O3S3{O3Q!#Af9!#@vE!#<2?FQ31!#>u%3g!#<;&oO2S3|!#>uL!#=<D3g!#?i`3iQ3e!#>WQF!#?y'}!#>RL!#>J$!#>B?!{n$1Q1kf3!}O+8f!#=t%~Q14Q3kf6!#=k%f4!#=jX8Q1J!zK$O1!#>i$p+01E!#6Z$P!}a&!sF+PfJO1!sG$f;frf|!#=tPi2Y7!#=n$!#y}$Yi2Z!s7&!#>$$!vQ%W!#=n&{!#3f-nO!#mv,!$Oi5|!#PT&T!s4'yO2O3i2[1l!tg$[fhQ1SfA!#zU&!t+@!$P>,{Q1GO2!t&%[Q1WQ!$XK0nfmO4O2O!#Cc$[fg!t3-O8i2\3HS!#|t$\i2]3_H!$<L$]i2^3Hb8!s3$^!$-EB!s+$I!sLHK!wF?_1a!tY$_i2`4Hwf!tg%`i2a3H3!s3%!$+&$Si2b2b!ty%b!$I_$!#SN/[O1Q2J!s5$!#8}$1_Q1af\O1Q1afYO1O3S40g01HKS4!sc3]!sc40Q2df^O1Q16O!$bw'!s>']!s>&S4!#VT2^!so/!s]%g01Hff]O1f1O4Q42g01JNf^fZ!#9O&!#F?'Q1Sf^O1O2O!#;G&^O1g01KjS43Q3o!ta&O2!}/%e!t\&!#[m&!sr4`!sr0`O1Q!sm$!$%q%!y5%?f!$CD%6!sg6_!sg0_!sg'!$GM$4!yz$g01LG!zV&l!$Wn'`O1f_f^fYO6!#w48g01MiS45Q1V!s<,2O2S46!{4$!s9+f0f`O4Q1Zfm!t+$!#@J+Ng01N@S47f0Q1Sfa!#<P$WO!#_t0!s?$!#_h$f0f_O3!#C+$!ur$!#xz<45Q!tW6a!tW%n!tW3Q!tR'b!tR;b!tR-`!tR1Q1f!#v|0!tJ9c!tJ%p!tJ<d!tJ;d!tJ-b!tJ'!t7;1fd!t7%q!t77!sv$e!t7;e!t7+1fc!t7%!uS%!t773ff!t7%s!t774Q1Sfh!t7;h!t7+4ff!t7'!sd-5Q1S!#]`&!sd5i!sd+5fgO3O3!wH&!sd'7Q1S!#]w$!sd7l!sd+8fj!sd$41!uW89fl!uW%y!uW+!#vP&zQ1GfmO!#vP/:!}H%!#3n&!sO%yQ1Gfl!sO19O2O3S48!tC8:fm!tC%z!tC&!#41'O^S49!sw&f9O4f5O4Q48!#9k-!uM%:flO3S4:!s='g01QDS4;!#Fi%;O2S4<Q3:!z~&[!sh$2g01Q^S4=!sL&:O2S4>!s3&lO2S4?O2Q12Q4;Q4<f0O2i2c1n!sh$cQ3sQ3rg01R5S4@!sI%Q4=Q4<!sg&mO2S4AO2S4!#w4&8Q4<O1S4CQ1kQ4C!s7$AO1S4DO2S4EO2g01R`S4FQ12Q10Q4;Q38Q18g01SES4G!t0$C!#J#%4CO2S4HQ4BQ4Eg01SgS4I!$31%1!$<^&10g01TMS4JQ38!s%&1kg01TmS4K!sv&4HQ4AQ4D!t#'DO2OBO<!#JG'Q1SfoO1O2S4LO!#JL,4L!z,$!#Jn'nO2S4M!sH0MO1S4N!sK/\O2S4O!sK0OO1S4P!sK/>O2S4Q!sK0QO!#K`/|O!#K`2}O!#K`+3v!#KQ?p+01@!#KTI!sR&!#KW<hO2Q3w!xN&!u5%BO2S4RO1S4S!xX$!$&|,tO2S4TO1S4UO2O2fi!sl&jO2S4VQ15fk!tI0B!w>%WO!$AxF!#IcVK!#HH/!#H}+S!#HLH!td'nQ18f1Q3j!vE0!$Au'!uw,xO2O1!s5,FO2S4XO1S4Yf9O3!#G+N!sR$Vi2d!#]z$4!s6$di2e5cstr!#G@$ei2f!s5$!#Br$fi2g!s5$!sc%g!#GM$O!sa%X!{T&4:!}?$UP!#3^'O6Q!#FY$f1O6!~H$>!|$,!#kk%g01Uof;!|:&f3!#7%1Q!t$$<!|Y'3f;!#pC7yO1!#S~'fpO2!s:&O2S4!#BW'fcQ4ZO3S4[eQ4[Q4@g01WTS4\Q3GQ4O!{k%3HQ!|a$!#3R+\!~Z$5g01WlS4]Q3GQ3H!tQ&3HO2S4^Q4OQ4P!~e'PO2O<g01XNS4_Q4;!sX$!ul'q!tc%`!#50%H!}Z$`O1S4aO2S4bQ!#4s3Q4G!tB&4^Q4`Q4a!t7'aO2O<f2O4Q4b!#3{/r!t3%c!~g0c!#3{'I!s>,J!#3D-_O2S4d!s[0d!#3D0~!#3D2!~D+!#X%1!#No%O2S4e!#3YCB!#3YA4W!#3J4!~R%jQ4!#W~$!|#,DO2S4fO1S4g!s;,cO2S4hO1S4iO2S4jfk!#3E%l!sd$fm!u/0!$He%!#Rm3!#X@5Q!#s++^Q3{O3S4k!#Wi<!#rQ/!#qy$f2!#r:%5O2S4l!#rQ,3cf3!#r\/6O2S4mf6!#r\-O4!#4t`!#V>$!#r+&3f!wy%n!#X]f4n!#Yg+!$ly+:!#s6&4oO2S4pg01Y5!ue$|Q2KO3S4q!#Z+h4p!#s,,!#t]'!#\v$4r!#qM&FQ4r!#s=~!#s=+!#[]&S4s!#vx:8O6S4tO7S4u!#[ELL!#[E,4v!#[E$!#[GTi2h4__x5!s4$hi2i4__x6!s4$i!s+$E!{t918f!zy$!#6`%6Q1kf5Q!#P:$Q15!s7%4Q1K!#[f$S4wO!#s346!$}_$S4xQ15f4f5!#\79!#\=Bh!s+$i!#\I4FO!#\I,J!tP$!#RV-|!y'%yO1S4zQ1Pf|O1!s`,!sZ$!#3Q+gO2S4{O1S4|!s;,HO2S4}O1S4~f:fLfS!#5,$;!#=,SN!#=3$!#<c$!#<Z-i2j5Hlen!#<~$j!#<i'4\Q3F!tT&[!#<>%YX!#JL7\!#Sa&}!#JL%S5!#KC,~Q1Gfa!#KC0]!#Kl6}Q1Gf`!sO1\!x^$!tC7]faO4S51Q1Z!t1$!sx-49!sr&f\O4fXO4Q!t^%!sj4>fqO4Q51O3S52g01Z3S53!sM$2!s+$!#VR-!#SE$0i2k1p!w+$12k!w+$012[12!$4=$!t/3?frO4!s:2^fbO4!#`7$HQ12frfbO3Q!tF&!sM&!tK5!v-&0f1!tKL@fs!tK4_fcO4!#ZD'!s{&@f_!#AS/fA!wM%!tm$ufe!tm%!t\-!y+$O1fCfb!sr+2Q3M!yE&bO2S54!#B,6!#='%!#Gq-fxO2!s@,O2S5!~T,kQ55O3S56eS57Q56Q4_!t:'!t7$EO2S5!|9'dO2S59!u-&0Q38Q58O1S5:!s1$9O1S5;O3S5<!#A@+!sr$!#F{$!s[$!xW'g01ZP!sn+f1!sI$f0!#`c'2!|{$3g01Zm!}-%O3i2l1y!wN$!#ek$=S5=Q58Q5:!u}&5:O2S5>Q59Q5;!s:';O2S5?O<f1O4Q5<Q4_Q4\Q4!#Fx%feO2S5@!#?o$4Y!u?$@O1S5AO2S5B!#Dz4Q4]Q4XQ4Y!#CP&YO2S5CQ5@Q5A!tB'AO2O<f9O4S5DQ5BQ!#Dz%!t?$GO2S5E!#4p+!#sO$5F!#S6'5EO1S5G!s1$FO1S5HO2S5I!#E485EQ5G!tE'!t%$JQ5FQ5!#Fd&5H!tY$<O4S5KQ5IQ3RQ4yO1S5L!#C$&zO2S5M!#Dy+hO2S5NO1S5O!#D|+!s7%PO2S5QQ3TQ!$9@,p+01!$jQ$5R!#E62J!#E69K!sV%S!#8|0S5T!#E95L!#E94S5U!#Qo;L!t%%V!#EN0S5W!#Qu+tO2S5X!$,i$5SO2S5YQ1ffu!sE&vO2S5ZQ15fw!t$0!$XF%S5[!%$^0!#E/4zQ3x!s/$yQ3_O3!#E+I!#E2/3Q3bO4f3!$8_,3Q28!#Dcb!#CS&4!#X'$5\Q2L!#uNM!t&?5\Q31!#vBc!#BnE4r!#Ak&5]Q!%1;/3e!#AyWE!s+$!%,|10Q15f2f1!#6%'!$1s+!#A5+2O2f5O2f7!#@}K!%,i,f!#@t+P!#@t-T!y|%^Q3m!#@5+qO2S5_O1S5`!sZ,f;f<!{Z%8!#@=l!#@4$i2m6Hcwlt!sT%mi2n4Ecw!s4%n!#@P$i2o3Ec!$5a$o!tC$K!s+$of0O!#@{$8!s0,i2p1!w/%pQ1^Q52O1S5aeQ5ag01[PQ3!#Q/%2g01\5S5bQ18!s;,Q15!s0$Q3!#D2$!sE&8Q3KO1S5c!#:{$!sM'BQ5cO!%H|5!vi%AO2S5df`O3fAO3!#EC$38Q5dO1S5ep+01CO!$L:$!sc6aO2S5f!$OO-p!#Q,$!tw&S5g!$OX'p!#Sh%1fiO2S5hO3S5iO3S5j!t%,!tq4Mf0O3fC!#rS%P!#yb/Q!#pZ$\OS5kQ4RQ5fO2Q5iO3!sv6f0!sk+[S5l!#f{$Q4RQ1!v75f0!uG3E!uG%BO2S5m!uG0A!uG$jO2S5nO3!ty-c!#hp3!#[I&RQ5gO3!u5,fS5oQ4!#XC&5gO2S5pO2Q5hO3O3Q!t{+!vz+!u&2!t'/3MQ5mO3S5q!s7&5o!vb%2Q!tn4!#Ac7@!#Ac'!%0w$v!#Ac'!$IU$5r!~`+iQ5rO3S5seS5tQ5sQ4@!#Ac%1@!tF%!v\,O2S5u!#Aa'16g01]=S5vQ16Q1KQ3NQ!s2$!sT%2S5w!~S%xO3!#As?5=Q1@Q16!uB'6O2Q5uQ5xQ!#j#9]ZS5yQ!#j#+!s@$!tU'!#B8%2i2q1!$v|$q!vI%S5zg01^:S5{Q3MQ3N!#^s&NO2S5|!u],Q5wg01^aS5}!t&$!tJ+RQ10f!#=E$=!tG&!tD$f0!#nM%=S5~g01_FS60!ss$!s'$!t6%!v4&O<OBO!#C8&3MQ54!#[w%N!}f$4O1S61O2S62!#C-8!u0%5|Q54Q6!$U{$0Q!sX%3O<f6O4S64Q62!#B~%4f!#Bt+x!x0$65!#Bt$!#\~$65O1S66O2S67!#Bl84fQ4g!#DG&gO2S68Q65Q6!wu'66!#DG'69Q67!#a0/!#cz$6:O1S6;!#BX+!s7%<O2S6=Q3R!#Eu$6>!sG&5AO2S6?!s?$EO1S6@!s?'GO2S6Ag01`3S6B!z%&J!#69%!%Ac%!s9'!zc%!zO+JO2S6C!s0%!#wX&8!s5$!z/%!sU%6CQ16!#zB%!sa+KO2S6D!sE$B!{Q'Uf0O2S6E!tJ1Q!s7$!tH-!s7$S6FQ6E!tD,Q6E!tB0F!tB2!$\0/!tK$GO1S6Hf1!#WS$0!#E}/!#Ee$!#Ez1K!#Ez,!#De/!#cx8M!#pSMM!xA%I!#pV:uO2S6JQ15fu!tI$!#34'f3O3fv!sL&w!tm$fx!t%0!$tE%!#@B$!s%+Q1!s%1!#Eo2!#El'!$<n$DO2S6KO3S6L!$<s$6M!#F$$!s^3!sU%!wf$NQ6M!#FO&!sM26K!t64]O3S6O!#e>,!t4$PO3S6Q!#G=3!#}y$!#GAFcO4f2!s=25Q4lO4!#e\$!#GZ&!#GSAg01`US6R!#EwlKQ2L!#c#%5\!#dj,<!xx%SO3S6T!#GH'!#aWA31Q!sS+O7!$ZjQ7O6S6U!t2G2K!t2+!#I,D!vKQ4t!tOA6S!tO$F!u[E!$CfA2D!u=,!v0;9O6S6V!$\sc5\!#y59!$CrR!tu::O6S6W!#MWyK!#hD/!tQ;;O6S6XO!$E`JK!x3$!%Wm&!#i>&!$EaY!%GC$!#NQ%i2r4__p!#CG$ri2s4__p!$]S$si2t4__p!#in$t!#5_A!#9o-4!%CS'f0Q4w!#9c%f5!s:+!#9Y+bQ14f7!s?&5f2!#:7+f2!$;b$6Yf8!#9a$8f5f!#:V+!#P0&5O2S6Z!%ge$!%WI&!s:$[f=!#8?-5!#e2&!#j]]!#Pj%!s+$r!s+$s!s+$tf0!#=W%U!%Wj,p+01Q!#Q--U!u>%!ub$9!$A+$6\!#>g+U!s_&!#<_,SO2S6]O1S6^!%kU$6O2f9Q6^!t,,!s`$f7f8f:fAp+01Mp+01PO?!#QgSdi2u!$%,$5!s6$ui2v2z!$%u$vi2w2H!s2%wi2x2z!$%B$xi2y2H!s2%y!s+$!#RI5!s+$m!#k]'!#IH-4R!#KK+O!$Bi&!sC$!#KX<4f!#M]+!#nB%C!sb%!#N%%!#Md-BO1O1fkO!$xb$D!#Ma65q!#OD8!sS'[S6_!#Qd4!#Hp+1SfwO1O3S6`!#Q,<4ff0!tO-[!#Q,3Q5k!#LN1!t#+Q6_!#No%3M!#Pl9!#Gx%!uX-f7g01a9S6a!s}2g01aYS6b!s=0!#Ny8AO!$P/,O2!#A_$!s@'O2S6!#U[&0fjQ6cO3S6deQ6dQ!$9r%f!wl,O!#I^&!#FH'FO2S6e!$+}/!#I`368!sh,Q6eQ!#LsB5~Q!#L[$F!s'$!#L[+FO2O<!#LY'4fQ4hO2Q4j!#hN9!tK'4hQ4i!#K6&iO2O<f7O4!s^$_Q4;Q58Q6:!uQ%5:Q!#Jc$f!#go9!sI$5>Q6:Q6<!#Kv&<!sz$:O4Q6f!#Ks/z!w#%gO!$,H,6gO1S6h!$,m-fO2S6i!sK0iO1S6j!sK%4}!sA+4~O2Q!#Kn'K!#Kn4K!#6+'6D!s6%!#Ka/K!#JE/D!#Ka5LO!#Bu$RQ5TQ5UQ!#g8$5XQ5YQ!$:$-NO2S6kO1S6lf3O2fuQ5ZQ!#fr&!#9T5!#G''6Q!#feA6!$+O1!$+:+!#fSB!#BTP!$wiCFQ31!#du+!#BTY4r!#BT06U!$x-g!#f^,!srC!$&J-!#AZr!#h3+6mQ6V!#h3-}!#@n_!#h;&B012r!#@X$!yq<!#?f$!$kN%f1!#?f+6Yf5!#?\&1!#?\&6Z!&&K$4Q6[!%~C$8!$&p]!#?35!#?,'T!#?,$5!$lY$0f7!#>l%n!}e,TO2!#hv+!s7$f7Q3mf8f@!}C$p+01OO<!#>DS!#i#$d!#=t$!#=nN!$?y$!#aj&6`O3g01b;S6o!#5%%wO1!#:%04O6Q5mfqO6!#=v%5qQ22Q1N!$nO%b]!s;%O2!#~'/!sS,!#<x%@!#bh,eQ5uf0O6!tb$8Q5pg01c;S6p!#go3!t|+4RQ5i!t?$daS6q!s9'gQ5h!tq$6a!#g1'6b!s1%Q!#b}'4;!#^w+8Q3NQ61!#:q:!#^l163O<Q!#^]$!#]B$6;Q6=Q6>Q6?Q6@Q6A!#YQ/F!#YQ6GO!#xM8!%f@$6r!#YcCI!#YcMIO!$K8=q!tV$fqQ6r!v%%6H!#8@+jO2O1O2fr!sS&sO2S6sQ5Y!}=&!$J^T4v!#35/!#3/FS6t!~W'5!%aB$!~;%2O2S6u!}g5S6vf0Q4N!u=,OO2S6wO1S6xf;!$J6U!#rpA!|]<4RQ5jO3Q!|X%5i!zM&4O6fafPO6i2z6Hshort!tU$z!&12%p+01CQ5eO2Q1KQ4S!{e%!#`B$!#Ct$KQ3N!}C%2S6yO!#Ns+6yO3S6zeQ6zQ!$-5'4\Q58Q59!z0%5:!$+%$6{!#Az8!#@~'!$+[$5?O<f8O4Q6{!#g4&XQ6g!yB%4YQ6hO2S6|!#D;9XQ4YQ5CQ6gQ6h!#Ar&hO2O<f;O4Q6|Q3RQ5F!#@{'5H!#A6%{!#A6+|!#An-IO2S6}!#An/}O1S6~!$H`,!|W+!}+3I!}+:!%n2$70!}+DK!}+B!$'>/!|u&6sQ15fsQ70!tJ,!#P8,MO2S71O1S72!#8H$2S73O2ftQ!#d-$vQ6IO2!|~\!#[eCL!#WF+!#W{K!#`X'!&05&74!#X1'!%p<N5!}-%!v4+!~3%!$UK8p+01!$XI,QO2S75O1S76f?!~1{!~/%i2{5heq_!s5%{!#WQ%0O2S77eQ77!}K,4g!#8?$2S78!}K+1Q78O3S79eQ79!#Nm8C!#Nm'!&?N$!~0$!s@'O2S7:!st+lQ7:O3S7;eQ7;Q!$5[$!$4-$5LQ5MQ5OQ!$3N'!#IG:1KQ6lp+01PO2S7<!tI&L!tI$!#IJ/Q!#ID74k!$O1P3cO4f1Q3bO!$NVdLQ4p!#b=a!#IyA4p!%BL/4rO3S7=!#J/,!tDX5]Q6U!|pK74!#Ic/!#Gye!#a055f0f!#`n+8f4Q!&7]$Q!%$O$7!#8/%w!#GM;!#GGCf0Q5^!#:m%TQ5`O2Q!$0q-!s=%3mf;fi!z>%9!}|~X!}s'8f!$CI/S7>eQ7!%4~'KQ5:p+01GO2S7?!}++2Q7?O3S7@eQ7@!}z9D!}z+!&1U$z!}z+!&F:$7A!st+mQ7AO3S7BeQ7B!$%a+5EQ4=!#Fl%IO1Q1R!t^$G!s6%2S7CO1S7DO2S7E!$%v'5GQ1k!#Ty+!sN$F!#xP%7CO2S7!uA$H!$%tD!$A#$5JQ7EQ7H!$%l7Q!$lh0Q4K!t}-7F!#[+L!v6$I!#[++IO2O<Q7DQ7G!skIQ7CQ7!$n{&!u^%I!$%K/5EQ6!&9r%5GQ6jO2S7J!#A#9!uo'6iQ6j!#@3&j!#[#'7J!#A/&}Q4y!{~&~!$Ce$7K!#A/9}Q4~!#\n&~O2S7LQ4yQ4z!s:'z!t,$=O4Q7K!#\-/}!yD%!$o`/7MO1!#A;-iO2S7N!sH0NO1S7O!sK%6G!sA+6H!#\'&!#?[/LO2S7PO1S7Qp+01NO2S7R!$#l1!s7$!y{&v!s7'S7SQ7R!$#l,7R!#\M-7S!$#l27!sQ$0!#]W+P!#]W4P!t71!s9&S7T!s0%!#]d/P!t=0T!#]d5QO2S7UQ1!$$o0N!#D>6O!#D>9P!wJ%!$%%DQ!#NDMQ!#ND>!ym$5fyQ7!$${+6^Q1kf3!%}=$fz!sP&{O2S7WQ15f|!t,0S!u&%XO2S7Y!#rR1!$%6D6L!s/'O!$#p$7Z!$$YC]!sP$!$$:5!#>N73cf2Q!$fJ%!#>IF!#`gP!#}fCFQ31!%Ve+!#`gY!%V{$!#`g+4t!#~Wt6V!#b;C31!#HM+3hO3S7[!uNa7[!#c71W!#c7c3h!#Jy9!#bmm!$Kz$!#D>'6XO7S7\!#d$|!yU+!#~\:<O6S7]O7S7^!#MbIMQ31Q!#E5+!#~_m!s+$!#du&B012ti2|4__p!$i7$|!#3%D!#e:$!#~;&1f!%3'+8f3!#zp$6!#~K,!#?3%f3!#O/$4O2S7_!#8x-_!#{L%!#E<$5f5f!$il47O2S7`!&cw$!#~S&!s:$af>!#5o&f5Q1kf!s>&b!#~\~!s+$|!#f['Y!#~b1UO!#~b,Y!uM$!#~U&!#<\/WO2S7cO1S7d!sP-!#g9,YO2S7e!s|,!s:$f9f7Q7df8f:fEp+01Qp+01TO@!#GLS!#g:$u!s+$v!s+$!$Ph$!#gLO!s+${!#F%&8!#F%+GO1Q1Rf2O1O2O3S7feQ7fg01e@p+01Hf3fz!#S$,Y!s;$O2S7g!x>+3Q7gO3S7heS7iQ7h!#H/8E!#H/'!&M[${O2!s@,O2S7j!sw+nQ7jO3S7keS7lQ7k!$eR+4}!u/,J!u/%5!sd%m!#Gy'4~Q1kQ6C!$G}%5O2!uO%n!#GhB!#C{$7LQ7!u,$5~!t4&S7oQ5~f5O1S7pO2!#H%PJO1Q7o!#H%L!#]g$!#H%+JO2O<!u^&Q7p!soIf5f5!si%!uu$<OB!%&2$S7qQ7n!#H1%6}Q5N!#Av$6~Q5PO2S7r!#H186}Q6!#G5&6~O2S7sQ5NQ5!%+M&5P!$d{'7tQ7r!$fV&S!#G>+!%Y$$7!%Y^$Q3UQ38Q7uO1S7vO2S7w!#l%9SQ3U!t3&3UO2S7xQ7uQ7v!#JY&v!tG$?O4S7yQ7w!#HY-p!$Q`'7zO1S7{!#H=,!s7$|O2S7}!#He+kO2S7~O1S80!sQ-!s7$1O2S82Q3RQ71O1S83!sG&72O2S84!#GE$f;O2S85!#GE-!$55$!#GB+!sI%6f;!#72,;!#G9-86!#G9'S87!s[&<O2S88Q!#HU-RO2S89!#HX2!#Ii1!sO+:!s0%!#HX/!#Io/8:!tE-;!sd,SO2S8<Q!#H[1!#H-$8=!#H^2Q!#H^9R!sV%>!$iK18?!#Ha5S!$iK58@!#Hd/7X!$i918AQ14Q!#G|${Q8>O2S8B!v4,WO2f|!#HM%}O2S8CQ15f~!tq0!&7-%S8D!#<8%!#f%3l!%yHZ!&p9;3O6S8EO7S8F!#?U+N!#>{G!%$H'4Q77f!v|$GQ2[!#;y3E!#;C'[Q1!v6$H!s3$p+01V!#eMU!#:%_i2}5Hlcw!$c~$}!s+$!#:6&!#9/$!#8<$!#4S$!#3O$!~4%7{Q7}Q80Q82Q83Q84Q85Q87Q!{{%89Q8;Q!ze%8=Q8?Q8@Q!y&+8B!xi&B!xu$8CQ8D!xOZN!wm,PO8S8I!&dsA8JQ10Q77Q!&db18Kf0fFfEO!&[EO!sR$!wG`!s+$!w>~!w>7k!}8$!#B-/UO2S8LO1S8M!}U&O2Q1Pp!#r$&!wl'!#FU8!#R[5KQ6P!$sQV6Q4m!$S6$!&,23!%9_,4l!%9UpFQ2DQ!%9Eh!#LF$5\!srg!%:9-4rQ!%9iM!$3t\N!$3G0!ubA!&}o&!%:D'2MO3O3!#k25!#N@a!%8'&B!#kB:!zC%~!#=y%6O2S8!&eS%!%8&&!%8;%4xQ14Q17!#>E$8!%8W$1Kf!#El%f7!$41?!#LlHi!#Lr-f0Q8H!#LP+W!#LP-[!tA$F!}>+!#AY%!$}S$1!sX/P!s>&!}i,YO2S8OO1S8!sB$[f>fEf]p+0!sj%VO=!v|$!#4x~!#4xB!#3s'Hf3O2S8QQ1P!$Bl$efvO!$Qa$!$J#1Q8QO1g01fXS8R!sR$3!$rM2HO1Q1m!s}%!&fq%TQ1R!&+|$lQ1mQ8QfzO2!sR%2!$Ku$g01h=p!#jF'f{Q7I!y6&4Q7CO3S8SeS8TQ8S!#MB8FO!%<Z,O2f|!#MB'!&sY$8U!#MB'oQ8UO3S8VeS8WQ8V!#MB+6!#MB,K!#MB$6!sd%X!#MB'6!#MB$D!#E?%6!#MB%8Y!#MBB!#J0$7sQ8X!#MB+KO1S8ZQ5~f6O1S8[!#MBRKO1Q8Z!#MBLK!s'$!#MB+K!#MB&6O1Q8[!#MBI6f!$nD%!uu$!#MB$3O4S8\Q8Y!$pr&SQ7!#MB%3UQ7OO2S8]!$pj9S!sI$xQ7NQ7O!#Kn&O!#mF&S8^Q8]!#M7%6GQ7zO!$6u&7|O2S8_!#Lx86GQ6!%4&&6HO2Q7zQ7|!t,'|!t,$@O4S8`Q8_!#Lu2!$O\$8aO1S8b!#LJ+8a!s>%cQ3RQ4?O1S8d!sD,!s7%eO2S8fQ3RQ6kO1S8!#HS&6lO2S8h!#Lh%<O2S8i!#Lh/<!#J{+8!&R1,8f<!#K?/8!#K?,j!zE&=O2S8kQ!#L^-SO2S8l!#L^2S!sn,<!s6%!#LQ/S!t80<!t8-m!#LQ+TO2S8nQ!#LQ1Q!v8%o!#LQ2R!#LQ,7!&<_1S8p!#L?5T!#L?6q!#m};TO!#m}3S8r!#_M&6f!y:$sQ7Y!s9+p+01X!y[$!s0$!#7e%!&mw%f}!s^&~O2S8t!#}e%@!tA0V!ub%uO2S8v!#;3+!$3sT3}!#>G\2I!#>G-!sM:PQ3}!#={$!#=uK!%Nb-8!$>}$S8wQ14Q2[!$J>&!':`%!#9-$x!#=&3!#<p0!#Mi+\!#b-%!w6$O!#a,$\p!#Zb&WO!$_t$!#;Z~!#;ZB!#9Y$!#8f$!#4}$!#4+$!#3'$8bQ8cQ8dQ8fQ8gQ8hQ8iQ8jQ!}1%8lQ8mQ!|$%8oQ8pQ8qQ!zH%!z>&!z-%!z=&f}Q8tQ8vQ!#MqA!$2@B!'C=-8y!xUA!xC+!$=P$12CS8z!$8y$\!%5t%!wD~!wDCO5!#?Z/T!$+I-m!s0$f{!#?8$!$bv,IO1Q8Rf{!#w0&e!sg5J!sg+Jf|!sg%!$cC:1R!#AJ%K!#E|${O1!$$2&3S8|!%{Z&!#@b%6!#@b+{f}!#@b$!'3W$8}O3!$d/&f!$dw0!t\$!%V,$3S8~!%P''!tV9Jf5O2S90!s[-!#BP%8~!tT&5!tT+90f|!tT%J!#B8&!$fM:K!uO-!v,FLf7O2S91!s\%~!tU,!v&+7!tT,1f~!tT%LO2S9!tW&!v&&0!w],K!~_%HO2S93fw!u}1!w2'Q93Q!vk%!'0i$!s}$Q!#BD%0g01j0S94!'5%+!#7I&IO1!tR%@!'Sd$!#7f$f8O2S95O2!sW+p+01M!s=%6!sU&!s9$O2S97!u+&?g01jPf~!v#&!t0&HO!$gr'KQ3U!uf+!$@W+7Q98O3S99eS9:Q9!$@Z9!{E$!u&4!sC,O2S9!#dC'frQ9;O3S9<eS9=Q9<!#F<+7P!#F<+!x0$R!'\k$S9>!#F<'7Q!$5S/N!$+u&!#tR$O3S9?!#FFB7PQ7Q!#A|&QO2Q9>!#FN+NO1S9@Q5~f9O1S9A!#FNRNO1Q9@!#FNLN!s'$!#FN+N!#FN&9O1Q9A!#FNI9f!wa&!u}$!#FN$6O4S9BQ9?!#FN%71Q!&#u$5Q72Q8eO2S9C!#FN871Q72!v@'2O2Q4?Q8e!s7&8e!#EO'9DQ9C!#FV&k!#EU/!$FD$9EO!#Fh$lQ38Q9EO1S9FO2S9G!#Fp9kQ6l!#Fp&lO2S9HQ9EQ9!$m4%Q9F!tJ$CO4S9IQ9G!#Fs2!$<f$9JO1S9K!#FU+9!$OT$9L!#lg+oO2S9MO1S9N!sN-!s7$OO2S9PQ3RQ75O1S9Q!sG&76O2S9R!#F}%?O2S9S!#F}/!$>{'!zQ&!sI$Tf?!#G/,?!#Eu-9!$4z+S9U!s[&@O2S9!uw%!#G/&VO2S9W!#G/2VO!#lg3!sO$X!s0%!#G</V!tE0X!tE-Y!sd,WO2S9ZQ!#G<1T!vY%[!#G<2U!#G<,8!&N81S9\!#G<5W!#G<59]!#G<;W!#G<59^!#G%/!vJ$_Q8v!s9,[!#4-$A!s8,BO2S9`!$YZ'!t1/Y!t1%S9a!#lp[!#l6-P!#l6HS9b!t=&8G!#gM1!#ED$S9c!#EG'_Q1>!uI%_p+01Z!#l/~!#l/6!s+$!#E80!#8X$!#7b$!#3g$!~f%!}H%9KQ9LQ9NQ9PQ9QQ9RQ9SQ9UQ!{:%9WQ9YQ!y|%9[Q9\Q9]Q!xD%!x7&!|['!%`R$fF!x|2!xJ$9`Q9aQ!#Ky}N!#K]CN!#K]O!tz&8wQ2[!uY,2O2Q!#KB>!#>I'[O1fJfHfI!$'`%!#_Z~!#_ZC!'_c0!&%@$18!s2&!'\Q9!sL&5!s2&!'WT1!sD$O!$2x,6Q2d!sZ'!'YY/!~S$f0O2S9d!sw%9d!'\T5!tE&p!%Q>'z!u&/p!#Xl&!u,%!s5&!u09p!$PC&!u3%!s5&!u61!sJ+!u93!sc-!u<4!'[r$9!&'<%9e!'^jBp!#<B&!tW,C!tW7C!tW;C!tW:D!tW%!'bo%9f!'^y:p!$RE'0!tf3E!tf1E!tf7E!tf;F!tf:G!tf%!&_-$Q9g!tf3!#F7+mp!#Zq%9hO!#E;&?Q9hO3S9ieQ9i!#F48Q!#F4'QO1!#fL'!sC,O2S9!$3f+zQ9jO3S9keQ9!$3c,!#?3$!tK$l!#F;+V!#F;$!#_i$9!$3m+38Q9lO1S9nQ1kQ9X!#>1%AO2S9o!#F<$p!#F<B9lQ9n!#AE&nO2S9qQ9!$4',VO1S9rQ5~fAO1S9s!#F?RVO1Q9r!#F?LV!s'$!#F?+V!#F?&AO1Q9s!#F?IAf!%rN%fA!#F?'>O4Q9p!#F<%8LQ4T!xz%8MQ4UO2S9t!#F<88LQ8M!#F'&MO2Q4TQ4!$2p&4UO2O<fHO4Q9tQ!%sR-VO2S9u!#D}/!%ph$9v!{m%38Q9uO1S9w!s1$vO1S9xO2S9y!#FK89uQ9w!wp'wO2Q9vQ9x!s7'x!tV$KO4Q9y!#FE2!%q,$9zO!$UE,9!&ip$!#F?'wO2S9{!sH0{!sH'8!&F^+8P!$Ud&fG!$T50!s6$!#F,-GO2S9|fG!#F,,G!#Df/|!$T%1f!|>$!#F#,^!$U?4^O!#E|3^O2S9}!s0%!#E|/^!t<0}Q!$U?4_!t?%!#Ev-\!vJ%~!#Ev2]O!$3_8^!sV$:!$rW1S:1!#F05_!#F05:2!#F0;_!t%%3!#F31:!#7o+p!#3k&5!s0$Q:!'jF'!#6:%V!#49&I!sW,J!sW+K!t=0a!#6Q$!#742Y!#740Y!#746!#Fw%!s^0ZO1O2fC!s:0[!sr1\!sr7\!sr&2mQ!'lG%p!w,%!'lJ+i2~2H!%K0$~i302!&di$30!#@I>!#@o~!#@o>!tB$I!s+$!'mkC!s+$!'me>7!#9E%H!&k3%!&ae'94fq!#Zo%7!v\$92O3S:5eQ:5!'eX%97Q!#8S%!#]g8N!'RM$!#rM,3S:6!#zk2N!tH%KO2S:7!#^#%!+2=$!#]j+?f1Q94frQ95O2S:8!#`_;96!t>+@!#|$6M!&84%O!#{y&8O1Q:8!#`V5!tV'Q94fs!v#&9!#>_&!#`ZCOf:O2O1S:9!t\&B!t\7!#ke%LO2S::f0!#`Q4!v#$sO2S:;g01kl!s9'9fs!wJ%f9!wI$8f0f!&ZW&?!#Xe&RO2S:<!#>\%9Q7RO3S:=!#?Q8K!#?Q'K!~>'BO2!sC,O2S:>O2S:?!sv&tQ:>O3S:@!#}q,k!#?F+P!#?F$!&Bc$:A!#}q+lQ1kQ7TQ86O2S:BO3S:C!#}mCkQ6lQ9HQ:AQ:B!#>kPPO1Q7T!#>kLP!s'$!#>k+P!#>k&;O1Q86!#>kI;f!&3W%f;!#>k'8O4S:DQ:C!$Kp&wQ4M!#4j$6xQ4NO2S:E!$Kp9wQ6!#=,&6xO2S:FQ4MQ4!%q^&4NO2O<fBO4S:GQ:E!#>t/PO2S:H!#=T/!$QR$:IO!#>t&:HO1S:!va$:IO1S:!}D$L!#>t8:HQ:!$O2%Q:JO2S:MQ:IQ:!$%&%Q:K!t\$EO4S:NQ:L!#>z2!$+\$:OO1S:P!#>[+!s7%QO2S:RQ3RQ5_O1S:S!sG&5`O2S:TQ3RQ6]O1S:U!s?&6^O2S:V!#?$%AO2S:!#\w/f!$u9'Q9ofA!#>y,A!#=c/o!#\a+:!#Fu&BO2S:YQ!#?#-XO2S:Z!#?&2XO!#?&3!sO$[!s0%!#?&/X!tE/:[!tE-\!sd,YO2S:]Q!#?0&fEO2S:^!#?$'!#Vz$!#>x+fGO2S:_!#>p2`!#>p-fH!#>h4a!#>h4fHO2S:bO2S:c!#>c0dg01m\S:e!~|$Q:_O2S:fQ9`Q:c!sh&94p+01D!sp&IO2S:gO2!te3h!#AU/Y!x}%i!#AU2Z!#AU9[O1!sy5j!#AR5\!#AR6k!#AR;!#C,$:l!#AR2mg01nMS:n!|H$!uQ&!{]$oO2S:p!'4q&0Q:!yZ&!#8g$!%U@$Q1kQ4!'yK%f!|d$qg01nnS:r!sF%:q!#<L$4!s5,S:sO!&Gc'S:tg01oKS:u!sH/v!v8&!s4%w!#BA+!so%G!t@&LO2S:xO2S:yO2S:zQ15Q:yQ:x!va,S:{g0202S:|!s`%!sV%}!sQ$x!zk&!{R%!sy$MO2S:~!t6&HQ:~O2S;!#DT%;!&$2$!t%+;1g020YS;2!sS/!#8[&:~!vN$S;!'91&!v2%I!t7&NO2S;5O2S;!$V=$!sz'7g021?S;!|\$IQ!sI%9!si&;5!sz&:!~7'!tv$J!sz&OO2S;;O2S;<!s=$!s|,=!tL&JQ!sF%>!sc,!#FS%fPO2S;?O2S;@Q10!#GY/LO2S;A!#G'%L!yn0b!zn%S;BQ18fRfR!#uT%f;f1!#Ls'!t/%SO2S;!'d}%16f!#Hu'S;!$OCB!$#{%Uf0f2Q2XQ2YO4S;EpB!$$298zf0fU!$#u&i31!%eA$6pB2131!#D~6i321r!sE$2i331q!s1$3i342H5!s2$!#a/$~!s2$!#Fv$7!s+$!&9b$!#G&,31i35!t>%!sH$35i36!s6%!sR$3!%ME$!#aAf38!#wI&1g021eS;Ff9Q:<Q:=Q:?Q:@Q!#=$$!#;|$!#:L$:PQ:RQ:SQ:TQ:UQ:VQ:WQ:XQ!#8W$:ZQ:\Q!#7A$:^Q:`Q:aQ:dQ:fQ:hQ:iQ:jQ:kQ:mQ:pQ:tQ:vQ:{Q:}Q;1Q;3Q;7Q;9Q;=Q!yv%!y_+;AQ;!$U%&!y72!xjEIQ2TQ!x[?Kf0fUfT!#L[&p!xS<!s@$!sL$!'5=$!xCO!s+$!xy%!x/lO2O6O4!#Ib0!#J`':7Q:;!$&^871!#HE/!#H~4!&:a4!%7c%MO2S;G!#HL%;O1fu!#J:$i373cw0pB0137!&;d&=!#I>+Q1R!+X}&!#=r$2f0Q6k!#IG%!&9C&!%,O$HQ10f:Q73O3S;HeS;IQ;H!#Hf8L!#Hf'L!#Hf&C!#Hf'!#Y{$;!&1I'fuQ;JO3S;KeS;LQ;K!%7,+!ty+Q!ty%!&$/$;MQ6w!#Hj'1kQ7UQ88O2S;NQ6!&9RE;MQ;N!#H^PQO1Q7U!#H^LQ!s'$!#H^+QO2O<S;O!u;&Q88!#HaI<f!%i]%f<!si%POB!#H#%:FO!$'j,6wQ;M!#Kw+xQ;NO3S;Q!#KlC!sr&Q;M!#cr+QO1S;RQ5~f<O1S;S!#crRQO1Q;RQ!uf,;SQ;POB!&8e%;TQ;Q!#Jn%:HQ9!#Jn%:JQ9OO2S;U!#Jn8!#I8$:MQ9MQ9!$ID&!sX%V!$$K%;WQ;U!#Jf%75Q:O!#:4$76Q:QO2S;X!#J:875Q7!&:]&76O2S;YQ:OQ:!$-L&:!x-$fFO4S;ZQ;X!#J:2!+Cz$;[O1S;\!#J:+!s7%]O2S;^!#b?+rO2S;_O1S;`!sQ-!s7$aO2S;bQ3R!#iE$;!#Ew'nO2S;d!#JL%BO2S;e!#JL/B!#Hi+YfB!#JL,B!#I,/Y!#I,+;f!#JL%CO2S;gQ!#JL-YO2S;h!t/&7e!sd']!sB%!#J5/Y!t-0]!t--i!#J5+ZO2S;jQ!#J5'FO2S;k!#J5+G!#GX':b!#GI1;l!#J'/I!#GA3;m!#GA/:gO2S;!#~:-LS;oQ!#It$C!t-$S;p!#A8+CO2Q;n!#E[/EQ:o!#Hy3;q!#It/Z!x_%r!#It2[!#It,!#Hb/!sj$s!#Ie5]!#Ie5;t!#Ie;]!tG%u!#Ie1;vQ!#I`$!#H7%;w!#IV,q!#IV3G!#IV%:x!#Dm%!#Ge$O2Q:y!#I:,;xQ!#I5$!#H+%;y!uQ'xO!#dM,;0O2S;zQ15Q;0Q:~!#Gp-{Q!#Hn$!#Gk&|!~G$~!#Hn-;5!w?&!#G;&}!}k%;}!#Hd1~Q!#H_$!sN&<0Q!#GU';>!#H:-<1Q!#H5$!#G<%<!z_';;!#H5$<!#5~&;@p+01K!s`,4!v/&KQ;?O2S<5Q!#Gv'!#GF%fQO2S<6O2S<!#b#$!#Gv,MO2S<8!#Gv%M!x#0c!#Gv%<!#Ii&1kf=f!t2$:Q6jO3p+01N!sq,OO2S<;!sq&P!sq0f!sq'<f=!#H[3VO!#hN'f!vD$=!uQ'>!%3d;!s%+!$l;'7Z!$l0F3c!&@-+!s+%5Q10f8O2f8!$kl+S<?f5Q4m!&@E&!$le/3!s628!sj&7O2S<@!$lQI!$kt[!&@I'2!#my$<A!$L]&<B!$-$B6W!t0B!t&%=O2S<CQ2LQ!t'-D!%`+$!$/SA!uM]B!s2$0!'pW'S<E!$oBcDQ6S!su+!$6[+<BO8O8S<G!$oW`rQ31Q!+lP'!$q?e!t{-H!suC!%@7D!%?'KR!&$C08!$okhi384__x7pB0138i394__x8!s4$9!sH$!%?O0!~FD7aQ14f9Q15f7!&=p$!#3'$!#=%+7!#:e&f:O2S<I!#:g-!#4o$!%]<$!+0+$6f8O2S<J!#5c&!%?$%!s;$K!&>A$4Q<J!$Bg,7bf8O!%>mD!#;$&!$q,E38!s+$9!s8$!%?,/!$=J'm!%&V$<!&rt$Jp+01iO!$qL,m!#6:,6O2S<!#7i%fXO2S<Nf6fX!s],!sw%81fDfBf;fAfKfWp+01ep+01hO!xL%!#Qk%i3:2H!x+%:i3;2H6!s2$;!#w$@!#R1~!#R1F!%?U1:9g022Cp!#s-$Q!#Oe$!#No$!#IG$!#HK$!#GG$;\Q;^Q;`Q;bQ;cQ;dQ;eQ;fQ!#E@$;hQ;iQ!#DA$;kQ;lQ;mQ;oQ;pQ;qQ;rQ;sQ;tQ;vQ;wQ;xQ;yQ;{Q;|Q;~Q<0Q<1Q<2Q<4Q!#=5$!#<v'<8Q<9!#<1+h!#Q0$NQ<;Q!#;r'<>Q9bQ9cf0Q<L!x2$!sQ%!$CE'!v`%013:!wj~!wjl!s+$!wh'!wY~!wYffS!wV:8J!#[2$XfW!#[20!wM~!wM~!#[@'2Q:9Q71O!&Gw'!#|U&Pf;!$#H$!#5d$!#[J-f0!$S8,!#|h3!&K1%NO2S<O!#[4%<O1fvO2S<PO3S<Q!#ZY&f1Q6k!&1;+fM!+f+$!#\9+M!#\~&:!so&:O1ft!$`i:4!+NF&!#\T&!#Z~,1fuO2S<RO3S<SO3S<T!$#Q<6wf0O3fO!tu&P!&HQ76kQ4AO2Q<S!#^D9!sf+[S<U!#]m%6k!vn:!u-%!vN'!u-&MO1O1S<V!vY%WO3!tc-cS<!'p&$2Q:AQ<X!&rQ::AQ;GO!&La%Q5oQ:A!#Ul%;GO2S<YO2Q<R!vn$!tt+!$#N,!t{0!s~/;MQ<OO3S<Z!t%,;!&rL$!tx3!#WZ&!$x/'f;Q7<O3S<[eS<\Q<[!#`/8M!#`/'M!#`/&DO2!sC,O2S<]!sz+vQ<]O3S<^eS<_Q<^!&rq,Rf=O1Q5o!#`9+R!#`9$=!sk%`!s<,O2S<a!#]8'8!$ac%Q1KQ1kQ8:Q8kO2S<bQ8:!#LL$c!&s+E!tM%8k!#_4I=f!$+w%f=O2O<S<dQ<aQ<c!#]t8!&sY-5zQ5{Q<`Q<b!#^IPRO1Q8:!#apL!s[%!#ap+R!tw%e!ub-<dOB!t+1<e!%p}&!#3~%HQ<!'<%&0Q:JQ<bO3S<f!vnC!#_H'<`!#aC+RO1S<gQ5~f=O1S<h!#aCRRO1Q<gQ!u9,<h!u9$!%r1$S<iQ<f!$d9&5!#^b%pO2S<!,+d%76Q38Q<jO1S<!y9$l!$dK9!sQ$;YQ<jQ<k!{^&<kO2O<fDO4S<mQ<l!$,:&lQ;[!#Cr$3mQ;]O2S<n!#aR83lQ3m!st&3mO2S<oQ;[Q;]!s:&;]!t0$GO4S<pQ<n!#aR2!&>E$<qO1S<!&<j%!uF$!s7$sO2S<t!#aR+!s6$uO1S<v!sQ-u!si%wQ3RQ8LO1S<x!sD&8MO2S<y!#r>/!#a[$EO2S<z!#a[/!&t91!sI%{f!&t7,f!&t6/<{!#`]+<|!s[&FO2S<}!t6+!}u%f2f0!,9Y$S<~!%tj1!s7$!tE-!s7$S=0Q<~!tG,Q<~!tH/=!&b}-!#3++f3f1O2!+A`$Q!#b+'IO2S=1!#L%+JO2Q:w!#Ja-S=2!#a|/L!#_X3=3!#a|0xO2S=4!#KG,LS=5!#a|%!#_I%=6!#E@+FO2Q=4Q;z!tD17!#aj/!#`I$=8!#aj2^!#aj-3!#aj1=9!#aj5`!#aj5=:!#aj;!'{~$!#ag0=;!#ag%!#_3%=<Q1^Q;:!#a\-J!#a\%;;Q;>O2Q;<!#aR,==!#aR%!#_J%=>!u9&;!&g+&!tV$;!'Dd%;@Q;?!#`[,=?!#aO%!#_O%=@!sL$?!#aO-<6Q<!&-z%<7!#aB0=A!#aB%LQ<6O2S=B!zr'!$&S$S=C!#5S&rp!#_r+fRO2S=DO2S=E!#ag-=F!#ag%MQ!sD%G!zG'!&YZ$!s4&!#a>$NQ;CO2S=H!s3$!sj,I!t:&!sF'J!sY,O!tM&!':S$=KQ1!#an0PO2S=LQ<!$@E&?f=!#aG$Q!sJ,!u1$M!#aG%S!xO0i!#aG%=N!#aG5!%iY$!#a='=O!%n%A!s%+!%NX2N!&{#+7ZO3S=P!%z59!&|7%FO2!sX,6OO3!sU;!&|6&6NO3Q3`!&{xM!&:6'!s</<@!#b\-f8!&{x,!%Ou2<?f8!#bx%!#bE~!#bE$2`O2S=Q!#],&=R!#b@b!#b5$!sx+!#b2]!#aUD!#a$,=R!#]e$!sWA!%|XQX!%SoC!%|X+Q!us$A!,7C$<AO3S=!#`{&!%|cY=S!&|J1!tZE!'#6}<H!%6YC31!#cg+!ujZ6!uj1S=TQ7]!uCG!#d~D!t]:!'g?<=O6!&#~[6m!s|;>!s|1!vqE!''%+8!#f8jpB013!#f$<B!%~Q+!#7=J!#f:,6!#f:2<MQ!#f%1!%~N$;!#9N%3!#A~%8f2!,hC$S=U!#Bc,=U!#Bc,!&#>$!#Bb%!#~H$a!s@'f7!#Db,!#=1$f=!#9^$JQ14Q<Kf@O!#fs&!$$&'f7!#frM!#@9&!#fx_!s+$!&~]120!%~y1l!#g%,20!#<7$V!u$&!#>=$S=W!#@k%!v]%FfDO2fF!ug%!#?A&[O2fFf6f[!s},!sw$fBfDf;fAfCfEfZp+01hp+01kOD!y\$!#^%$5i3<2H!y>%<!s+$:!#^/M;p!#^5'!#^/5!#^%5i3=!$?`$9!s6$=i3>2z!sf%>!sZ$~!s+$!#g^h1!#V$&;!#V$$:A!#XT+O!'#U,!$2H$1!#Xe;<`!#^G+R!#^G$OO2S=XO!'#\8!,C}$=YfwO2S=ZO3O3fP!#Y/'!#Zr,<O!#]F6!%?&'!$]y%f=O1Q!sm2!'#$/<P!sm<Q=Xf0!s^/g022f!#]f'OQ<Qf1O4!t:,<O1Q<WO3g023BQ<V!#`w'!#S{&4Q4!#dA%Q18Q38f!#T{$f!,o-$=!%sD%!sB&!'g_,2Q4;!'ZO$!#D>&\Q=[Q4;f3f!#3Q+4G!t&%f0!z>00!z>'!'Lr+!t^&=\!|s$q!s+$cf0!vN+Y!$`?%=Q1!$`?$Q38!wi,OO!,^C$!$`Q&!$e7$!x,+!sZ&>f!'L}&!$`s&1KQ:J!#G;'!#]?+=Q=]O3S=^eS=_Q=^!#^;8O!#^;'O!#^;&FO2!sC,O2S=`!sz+xQ=`O3S=aeS=bQ=a!$yZ,!$yP,T!#^4$?!sd%c!#JQ'3!tF$8nQ9TO2O3S=d!#YzB!#Vn$<oQ=c!#Yz+TO1S=eQ5~f?O1S=f!#YzRTO1Q=!''AMT!s'$!#\t+T!$aF&?O1Q=f!#_UI?f!ww&f?!$aF'<O4S=gQ=d!$aF&]Q;_!#P2$6^Q;aO2S=h!$aF9]Q6!xA'6^O2S=iQ;_Q;!+2N&;a!$<T'=jQ=h!#[2%9l!#Z-/!%F6$=k!|H%9nQ38Q=kO1S=lO2S=m!$y&9lQ9nQ9qQ=kQ=!%@X&=l!t?$IO4S=nQ=m!#[A2!%@+$=oO1S=!$9&%!t<$!'g}$=q!#[>+uO2S=rO1S=s!sN-!+4U$=tQ3RQ7cO1S=!'kD%Q7dO2S=vQ<zQ<|Q!#Z-,p+01\O2S=w!$`;2\O!#Y}/!sO+x!s0%!$=+/\!#Z'/x!#[M+=y!sd,]O2S=z!sH$1Q=2Q=3Q=5Q=6Q=7Q=8Q=9Q=:Q=;Q=<Q==Q=>Q=?Q=@Q=AQ=BQ=FQ=GQ=IQ!#S,$!#Rq'!#Rd%8fV!}Y&g!}Y'QQ=MQ!#R@'=O!z9&!%8u_!&teJ!t:&8wQ!&tS6!%7u'lO1f[fY!#yB~!#yB~!#yB/38Q=YO1Q;F!#76,!#6S$!#5]$!}{%!|w%!{d%=pQ=qQ=sQ=tQ=uQ!z]2=wQ=yQ!yG|!#_6+!yH<!&2+s!#Jp?C!%^>/Q8E!#KR-P!&28R1!$/|+!,b#%!%E87f0Q=V!#EW/!$$i~!$$i~!$$i0O2O6!#>x$!,E$%;Ff=!zM~!zMgfV!#4g9!$$~&[fZ!$$~~!$$~~!$$~/2O6!yz&8O4O6Q<Zg0250!#zi'!#{A/Q!#IZ$4;f0Q<`!#C^%!'n4'KQ6x!sL%2S={!#Bb'<Q={O3S=|eQ=|!#C[8N!#C['N!~^'E!#C['!-G5$=}!sw+wQ=}O3S=~eQ=~!'2a%!tn%SO1!#C\+S!#C\$>!se$>!#H;%8<Q1kQ8<!#ow%>O2S>!sF$2!'3;:!ss,8<!#BbLS!s'$!#Bb+SO2O<S>3Q>0Q>!#D-Q!tJ&>3!uE&Q>1!#CJI>!+~_&f>!tN%4!#ya075Q>0!#Fm'76Q>2O3S>5!#FeB!#wT'>0!#Fe+SO1S>6Q5~f>O1S>7O!u]V>6!u]/7Q!u#%f;O4Q>5!#EK%3lQ5!#EK%3m!$|S$>8!#EK8!#H]'5_Q5`!z:&5`!$~&&Q>8!#E=%6]Q<q!y8%6^Q<sO2S>9!x~9!#FG$=iQ<qQ<s!#zH&sO!%@O&>9Q3RQ=k!#l8'=l!'/q%T!s9+4U!s9%9u!s9+9w!%>Q'D!%>Q1D!#D'0fDO2S>:fD!#Ze,D!#Cz->!&Iz+Q<{Q!#E4-[!%>J4[!#E14[O2S>;!s0%!#E1/[!t50;!t5,=xQ!#wy'H!&lN,!,oR$!#ut$o!#ut0!#w{/K!&l+?:qO2S><!#;x,L!#wu%!$ZM$Q!#pv'EO2Q><Q:!#wr/Q9~Q:1Q:2Q:4!#v7%!$W8$Q1^Q;4O!#v4,I!#v4&5Q;6O2Q;}!#v4+!#v1%!#vr$!#v-&5O!#v--<!s?%;<Q;;!#`k,!#v'$!#vj$!sF$;!#v$-;?!#vg%8Q;@!#v$/!#u}%!#vd$!w<&!#vd$3S>=!s7&!#tf$!#vI%>!$XY-!#um%!sA%Q!#vS'!#u+$!#v'%>?!s3$!sY+=EQ10Q=!sO$14Q!$W''O!#tb/eO!%@8&f=Q<:!#7X$P!wM,Q!u^$p!&QS$!s^-h!s^%!#u?/<N!#u8,!#dsD!#t-'=P!+W/Q!#sl07!#sl,7!#sl=!sg'7!#sqb!$VSEVQ!$UsH!$SvD!#nrqF!#nrI=T!&nqI!#nE^!'k}0!#n,R7]!sd/S!#mAt!'R]O!s%+8N!&l%%5!&jo$!#m/1!#8W$9!#6@1!#7p$!&F1'3f6!#8a,6!#lH$:!}_$7aQ14Q7`!$T=&7a!$T=$8f6Q7!$k=1!s+>!#l@M!'Sd?o!#l41kO!$T7,o!#9H$W!#kd+ZO2f6fZ!sS,!sM$!$T&'EfYp+01gp+01j!$T&0p!#Hc~!#Hco!#k>1!#\x$<OO2Q!'S@'!$Iw+!%#H%5oQ;M!sC,O2!'S~,<Y!s_,!$~f+!'L@':A!$H/$!'St$:AQ;GQ<R!'St$kf8!'S{$!$HY&6b!s1%Q!$E'$!$D5'4;!$wh+8!$wh&!%Aw>!$we';VO<Q!$>;$!$=0$!$<+$<rQ<tQ<vQ<wQ<xQ<y!#AH%C!#AH1C!#;U+gfC!{[-C!#@/-;g!#@/+>:Q!#A>-Z!#A>4!,41+;j!s6%!#A1/Z!t$0j!t$-;Q!#A1'G!#A1-!%VQ$Q!$tF%!}o0!#A1-J!#A1@oO2S>@!}8-!#A1&D!s}$!#<b+DO2Q>!+52&:s!t@3q!%?41!$:#2\O!$:#+;!,HB@p!%VH%!u-@!%Zi-!u'$np!$sR'!$tM,!#b}%!#Ba,H!#Ba%:~!#@i%!#C2$O2Q;0!#Bk3!#CN&!w,%~O!#Bk-}!s?%;}Q;5!#Bk3!#CL+!%<+$!#Bk';!#CL%8Q;<!#Bk6!#CL%!$sK'<5!#BP4!#C7%!#C%'<7p+01L!sL+>>Q10Q>?Q1!$8X0!&K_$!s0$!#Am/d!#BM'Q!+en,!vn$!'Zv$p+01OQ=L!sd&Q!sd0g!#BS5!#6V$!&`?$!#BZ&Q6tQ6v!+}+,!u'%2O1Q8efJ!#\x~!#\x~!#6W0!'Zs,6kQ<T!'Zs'<S!#5E%4O6fmf\O6i3?6Hcw0sp!tS$?i3@3HSP!s3$@!s+%i3A2HM!s2$A!s>/!t:$\!sJ'B5Hl!+O~%3Bi3C4Hmo!sz%Ci3D2H!tw$3!$#8$qi3E5Hlong!vz$Ef0O!%:T-21100!%]i$i3F1o!s`$F!y}$!$Y>/3If^O3f?O3g025Pf@f_f!#U?&NQ47f@f_O!,7z$g027!zt$BQ1Gf|fAftf`fdf=f3f2O:!sY,Af`O2g028cS>A!#~8%!s?$BfaO!-nf$H!#|d$>A!#{q%3f0Q2W!+eu'NQ2WQ!sb-2W!s\$N!-j+,n01123!-lY&!sk$6Q1hQ>A!-ir18i3G3H!-_>$3!zS%Gi3H4Hpf!y3$3Hi3I4Hsub!s4$Ii3J3Hne!s3$Ji3K3Hin!s3$Ki3L5Hcwlt!s5$Li3M4Hfp!wu%Mi3N5Hlen!s5%Ni3O4Hcf!s4%Oi3P6Hsplit!ws$Pi3Q4Hp!#Y}$3Q!%c-Bi3R4Hin!sT%R!%c\F37!%c\6!,vl$!v3$6i3S2HL!tl$S!s+%i3T4Hh0!|K$3!#F7$KQ1^Q40O!-z;%Sn10113F!yu%12301!+W:'!sk%Fi3U3Hg!v?%U!s+/i3V3Hsp!tk$Vi3W4Hcbj!s4$W!uuEX3HT!sS%X!sSEY4Hr!{{&Y!u|7!sT1Z3Hcf!sS$Z!sSC!s+$P!vw?!sL+Q!wEE[2!,io$3[i3\3H!s3&\!tY$U!~''2!{I%!~-1!sh$bi3]2b!yu%]Q!-w60Q1rQ1tQ1n!$wF$!-'^,7O1Q1`f:fFfA!,|y&7!,|y6!-vG4!-~p&!,bs-Q1?f9O1fEf@!/#?2!u}$!$:j$:!s+$;!s+$!-~y;i3^2IH!ut$^!s8$4f0O!%n2$4i3_3Hch!sC$_i3`4Hop!{s%`i3a4Hcb!s4%ai3b2HV!s2$bi3c5Hroo!}$%ci3d2h!sM%di3e2i!s2%ei3f3en!sK%fi3g4lens!s4$gi3h4!sg+hi3i1!{|$3io").
Qed.

(* ==========================================================================
   4.  The [inf_decode] corollaries at two-level tables.
   ========================================================================== *)

Lemma lk_decode_two_no_leave :
  forall (sub : Code -> bool) (T : ztbl) (root : Z) (lens : list nat)
         (ent : nat -> Code) b (sym0 : nat) (rem0 : list bool) b2,
    0 < root <= 15 ->
    ValidLengths lens 15%nat ->
    zr_two_own_v3 T root lens ent ->
    (forall sym cw, code_for lens 15%nat sym = Some cw ->
         sub (ent sym) = false) ->
    (forall e, c_op e <> 0 -> Z.land (c_op e) 240 = 0 -> sub e = true) ->
    sub (mkCodeT 64 1 0) = false ->
    br_wf b ->
    hdecode (code_table lens 15%nat) (br_stream b) = Some (sym0, rem0) ->
    inf_decode sub T root b <> DecLeave b2.
Proof.
  intros sub T root lens ent b sym0 rem0 b2 Hroot HV Hown HsubL HsubP
         HsubM Hwf Hdec.
  unfold inf_decode.
  pose proof (zr_fetch_hdecode_two T root lens ent b Hroot HV Hown Hwf)
    as HF.
  unfold zr_fetch_hdecode_two_STMT in HF.
  destruct (inf_fetch T root b) as [h0 b0|b0|] eqn:EF.
  - destruct HF as (Hs0 & Hwf0 & _ & Hbb0 & HC).
    destruct HC as [ (sym & cw & Hcf & Hent & Hcbw & Hhd)
                   | [ (i & Hir & Hh0 & Hcb & Hop & Hval & Hrb0
                        & Hpre0 & Hwc & Hch)
                     | (Hrec & Hnone) ] ].
    + (* leaf: sub false, DecOk *)
      rewrite Hent, (HsubL sym cw Hcf). discriminate.
    + (* pointer: sub true, chase fetch2 *)
      assert (Hsub0 : sub h0 = true).
      { apply HsubP; [lia|].
        apply zrA_land240_small. lia. }
      rewrite Hsub0.
      unfold inf_fetch2.
      destruct (inf_fetch2_go (S (Z.to_nat (br_have b0))) T h0 b0)
        as [h1 b1|b1|] eqn:EF2; [discriminate| |].
      * exfalso.
        refine (lk_fetch2_go_no_starve T root lens ent i h0 Hroot HV
                  Hcb Hop Hch _ b0 sym0 rem0 b1 Hwf0 _ Hpre0 _ EF2).
        -- exact Hrb0.
        -- rewrite Hs0. exact Hdec.
      * exfalso.
        destruct Hwf0 as (_ & _ & Hv0 & _).
        exact (lk_fetch2_go_no_fuel (S (Z.to_nat (br_have b0))) T h0 b0
                 Hv0 ltac:(lia) EF2).
    + (* marker: sub false, DecOk *)
      rewrite Hrec, HsubM. discriminate.
  - exfalso.
    unfold inf_fetch in EF.
    exact (lk_fetch_go_two_no_starve T root lens ent Hroot HV Hown
             _ b sym0 rem0 b0 Hwf Hdec EF).
  - discriminate.
Qed.

Lemma lk_decode_two_no_fuel :
  forall (sub : Code -> bool) (T : ztbl) (root : Z) (lens : list nat)
         (ent : nat -> Code) b (sym0 : nat) (rem0 : list bool),
    0 < root <= 15 ->
    ValidLengths lens 15%nat ->
    zr_two_own_v3 T root lens ent ->
    (forall sym cw, code_for lens 15%nat sym = Some cw ->
         sub (ent sym) = false) ->
    (forall e, c_op e <> 0 -> Z.land (c_op e) 240 = 0 -> sub e = true) ->
    sub (mkCodeT 64 1 0) = false ->
    br_wf b ->
    hdecode (code_table lens 15%nat) (br_stream b) = Some (sym0, rem0) ->
    inf_decode sub T root b <> DecFuel.
Proof.
  intros sub T root lens ent b sym0 rem0 Hroot HV Hown HsubL HsubP
         HsubM Hwf Hdec.
  unfold inf_decode.
  pose proof (zr_fetch_hdecode_two T root lens ent b Hroot HV Hown Hwf)
    as HF.
  unfold zr_fetch_hdecode_two_STMT in HF.
  destruct (inf_fetch T root b) as [h0 b0|b0|] eqn:EF.
  - destruct HF as (Hs0 & Hwf0 & _ & Hbb0 & HC).
    destruct HC as [ (sym & cw & Hcf & Hent & Hcbw & Hhd)
                   | [ (i & Hir & Hh0 & Hcb & Hop & Hval & Hrb0
                        & Hpre0 & Hwc & Hch)
                     | (Hrec & Hnone) ] ].
    + rewrite Hent, (HsubL sym cw Hcf). discriminate.
    + assert (Hsub0 : sub h0 = true).
      { apply HsubP; [lia|].
        apply zrA_land240_small. lia. }
      rewrite Hsub0.
      unfold inf_fetch2.
      destruct (inf_fetch2_go (S (Z.to_nat (br_have b0))) T h0 b0)
        as [h1 b1|b1|] eqn:EF2; [discriminate|discriminate|].
      exfalso.
      destruct Hwf0 as (_ & _ & Hv0 & _).
      exact (lk_fetch2_go_no_fuel (S (Z.to_nat (br_have b0))) T h0 b0
               Hv0 ltac:(lia) EF2).
    + rewrite Hrec, HsubM. discriminate.
  - discriminate.
  - exfalso.
    destruct Hwf as (_ & _ & Hv & _).
    unfold inf_fetch in EF.
    exact (lk_fetch_go_no_fuel (S (Z.to_nat (br_have b))) T root b
             Hv ltac:(lia) EF).
Qed.

Set Printing Width 2000.
Print Assumptions lk_decode_two_no_leave.
Print Assumptions lk_decode_two_no_fuel.
