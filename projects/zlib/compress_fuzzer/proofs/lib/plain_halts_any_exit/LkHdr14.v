(* the zlib 1.4 twin of LkHdr, RT's inflate at 1.4. Cut: untainted top-level declarations (imported from LkHdr), 1.3.1-only declarations no 1.4 consumer needs. *)
(** * LkHdr — the header segment (M_TABLE -> M_LEN), GOOD-ONLY
    (q7-decode leavekill fork, 2026-08-22, OFF-TREE SCRATCH).

    Mirrors of g1's dynsel SelStages three stage lemmas and the DynSel
    chain (zr_table_chain_sel_holds) with EVERY leave/fuel arm killed:

      - stage 1's NEEDBITS(14) starve -> K1 against the strict header
        reads' own 14-bit floor;
      - stage 2's 3-bit-loop starve -> LkClKill.lk_ll_go_no_starve;
        its CODES-build fuel -> GtItTotal.it_model_total (the 3-bit
        values bound the lens);
      - stage 3's read-loop leave/fuel -> LkClKill.lk_cl_loop_exits
        (+ cl_loop_noBad for the BAD arm, as the _sel already did);
        both LENS/DISTS build fuels -> it_model_total (lens bounded by
        the loop's own <=15 export);
      - the chain emits NO disjunction: its conclusion is
        ZrTableChainSel's good arm verbatim.

    PA-EXPORTS: lk_tbl_stage1_good, lk_ll_stage2_good,
    lk_cdl_stage3_good, lk_table_chain_good. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Bits BwStream ZBitsIn Huff Inftrees DeflateSpec
  InflateFast Inflate InflateThy StepReach ItGTblCover InftreesBridge
  ItGModelExt DynTblOkHolds.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import
  ZReproL0E ZReproQ6A ZReproQ6K Q6HuffResidue ItGTblSortWin
  Q6TblChainCore Q6TblChain GtCodesRes W2Stream GtBrAlign GtItTotal.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import Gap7Strict.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import StrictExtract ClNoBad.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import LkNb LkClKill.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import LkHdr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import Spec.PngModel.Inflate14.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_LkHdr14 () := KReplay.lz_vm "#$m|I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel7Inflate6InfCtx00!t-z5InfSt00C!t,q4Base4ztblI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list!sF>3nat00C8!u+b9ZReproL0E<zr_cflush_ok!v+r7ZBitsIn5br_wfC!x8y4q_br!v/d8W2Stream;br_haligned!wL25Logic2eq!yMt!{\+b_have!t+z5s_bld!wM}stK!{[?1C56Stdlib6ZArith6BinInt1Z2le!s`@2!sD=8positive01!sKG!spH3!xL}nlen!t+z7b_ndist!t,{t_codes!zZ}tab!t'z9t_lenbit!u4{6tbl_of!u5~encode!#4?73and00!|k>t!sB<3pow!#;Hv6c_!w4$!#7<b>Q6TblChainCoreEzr!zC%_fetch_bridg!#6+r4Huff<ValidLengthsK!#<{?2!sEA1!#9;9x!#>C>bool!sF>6option!sh?prod!#:Es;De!zO$Spec<read_l!v@%!yw<6to_na!z?>add!#@[jQ6A9br_streamK!vZC1K!vZA1C!|z8no!#6_r8Inftrees5zlen!|Be:Gap7Strict?build_accepts_b!u0{7CT_LENS!vQ,5Lists7ListDef6firstnK!{VA1!tm{8CT_DIST!tn<5skip!tm>list02I4!{'&9micromega:ZM!s1';!{@%!u,$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!ulB1!sr66VarMap1t03!sD@2!sD@1I!sD?!v`75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKind!#6G<uni!t\?4kind!vD8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp2!#:^<!ur%1!#6IC2!t3E3!wF<8B!ul&C!zs@CZ!sT$Checker_soundK!#<H8q01!srA=!sr0C!zE<4fin!#MEr9!#CZ%14>inf_CODELENS14!#X6y7InfStep00!#:n76eq_ind!#ZczCl!tJ&!uSzcl_loopK!t,y4ClSt!#:5s!#Ot,lensK!xf~tep05!#BZ<eqb!w_~!uS~!uS+!wb{4qba!#Xwz7qset_br!t,~t_!#U]{8set!xI$!t-~!#^B~7cl!#_I~5cl!xIu;!t'&Fast:MSG_NO_EOB!u9z9inf_tableC!#>W;neg!#3Az8!z~$re!{#{9se!#]`~!{$&nex!u7{;!}8&!#]e}!t1'code!#7iy6TblRef!#7hs!|:/?MSG_LIT_LEN_SET!vLz<set_dist!wX~!t2+code!vQ~<MSG_DIST!vN~7n_flush!t,{Z_TREES!#?b~tep02!#99zqm!},}4Mode0D!u1r!#LC+:inf!|}$14!#f{rD!#Ic%_!#bW-!#e374True!#j0=6of_nat!#:};6!t'%!vCr4Base9arr_eq_on!#Q,'!#\y$4List2In!uG3Peano2le!#~2e:!vn,=!vj'align!t$d7ClNoBad!s}+noBa!#|+85False!#YG7!#We55!#YNE3!#LO<su!#@4r!#ix-A!zG/_fuel!$#ldLkClKill@lk_!vk'exits!#X:9x!#X:7;ZifyClasses;rew_iff_rev!vH=max!snB5mkrel!#VC77iff_sym!t,34Znat5Nat2Z7inj_iff!t3Eapp!sK68ZifyInst@!}r%_!#mn$_eq!uJ<8max_spec!#q78or!zCF!#e#%4!#]w=3Pol!$#b>1Z!#_k7!{+36!sJF5!|CI!#atE4C!#3m8t!x1>6inj_!sH@8inj_succ!#\=y!#Z-$!$7xr!#q6+ItOu!$7yt!#nE+it_model!t/{5o!#MN}8!#|g$wb!u4~tb!v:|6o_use!#co{!#L<%0!u5~!#J|}:!#Jz{!t02bits!wIs!$>b%2BR!$Cs{2OB!#i:{4q_o!#YBz6h_la!#aA{5s_hdr!v5}i!$;0z5q_ou!$;-{w_wsiz!$Bb}w!v7|6h_wrap!v8{h_flags!t,}check!t,}total!yM~!#hf}6t_san!zS|q_ret!#a`z!#y;%!$6O89False_ind!#Ka8f_equa!#K~88!#{C$_r!u0~!#[pv!#Q;-H!#Q;3!s3&!uh23Nat3add!#N?A7!#P<%!sMB6mkapp2!#J&'5Arith8PeanoNa!t;,!#OwA!sIA9is_nonneg!#Zh<eqb_eq!$8gA2!sf<7eqb_n!sg4!$G>,1!$8B:3nth!#Zb66nth_In!#M_Ce!$@EdGtItTotal;LensBounded!$Zym9zr_!v?$T!s{d=!$?7$ExtractA!$?8&transport!zl7sub!}m9!#Wt$fl!z=@sub!wJ>;!#Qa$b_!#XG-!x4-<!|S%_skipn!{sB3inj!#WY>7Inj_Z_Z!#`On;zlens!tm&!y_m>!#QY&!#;2%!w\6min!#\5=!sC-!w[7!sc6!~r3!t-?8min_spec!wy7=!wy&!$DZ$!w3o<!w3%!t#&!x{A9and_morph!#6ABeq_iff!#9q~ep!$;~7!tT/:impl!t~%!#5Z7!#ji$1!tt~tep04!t-~tep05".

Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* Walled-tree levels, as Q6TblChain :383-384 / SelStages / DynSel. *)
#[local] Strategy opaque [it_pre ll_go ll_zero cl_loop inf_fetch_go].
#[local] Strategy 1000 [inf_LENLENS14 inf_CODELENS14 inf_table it_model].

(** Stage 1, good-only: the 32-bit-free header read cannot starve
    under the strict decoder's own 14-bit floor. *)
Lemma lk_tbl_stage1_good14 : forall c q,
  br_wf (q_br q) ->
  h_mode (s_hdr (q_st q)) = M_TABLE ->
  (forall b, inf_nb 14 (q_br q) = NBOk b ->
     br_bits_of 5 b + 257 <= 286
     /\ br_bits_of 5 (br_dropbits 5 b) + 1 <= 30) ->
  (14 <= Z.of_nat (length (br_stream (q_br q)))) ->
  exists b qA,
        inf_nb 14 (q_br q) = NBOk b
        /\ br_bits_of 5 b + 257 <= 286
        /\ br_bits_of 5 (br_dropbits 5 b) + 1 <= 30
        /\ inf_step14 c q = inf_LENLENS14 c qA
        /\ q_br qA = br_dropbits 4 (br_dropbits 5 (br_dropbits 5 b))
        /\ b_ncode (s_bld (q_st qA))
           = br_bits_of 4 (br_dropbits 5 (br_dropbits 5 b)) + 4
        /\ b_nlen (s_bld (q_st qA)) = br_bits_of 5 b + 257
        /\ b_ndist (s_bld (q_st qA)) = br_bits_of 5 (br_dropbits 5 b) + 1
        /\ b_have (s_bld (q_st qA)) = 0
        /\ t_codes (s_tab (q_st qA)) = t_codes (s_tab (q_st q))
        /\ q_ob qA = q_ob q
        /\ h_last (s_hdr (q_st qA)) = h_last (s_hdr (q_st q))
        /\ q_in qA = q_in q
        /\ q_out qA = q_out q
        /\ w_wsize (s_win (q_st qA)) = w_wsize (s_win (q_st q))
        /\ h_wrap (s_hdr (q_st qA)) = h_wrap (s_hdr (q_st q))
        /\ h_flags (s_hdr (q_st qA)) = h_flags (s_hdr (q_st q))
        /\ h_check (s_hdr (q_st qA)) = h_check (s_hdr (q_st q))
        /\ h_total (s_hdr (q_st qA)) = h_total (s_hdr (q_st q))
        /\ w_whave (s_win (q_st qA)) = w_whave (s_win (q_st q))
        /\ t_sane (s_tab (q_st qA)) = t_sane (s_tab (q_st q))
        /\ q_ret qA = q_ret q.
Proof.
  intros c q Hwf Hm Hcaps Hfloor.
  assert (Hqm : q_mode q = M_TABLE) by (unfold q_mode; exact Hm).
  assert (Hstep : inf_step14 c q = inf_TABLE14 c q)
    by (unfold inf_step14; rewrite Hqm; reflexivity).
  unfold inf_TABLE14 in Hstep.
  destruct (inf_nb 14 (q_br q)) as [b|b] eqn:E14;
    cbv beta iota zeta in Hstep.
  2:{ exfalso.
      destruct (k1_nb_starve_short 14 (q_br q) b Hwf ltac:(lia) E14)
        as (Hshort & _ & _).
      lia. }
  destruct (Hcaps b eq_refl) as (Hcap1 & Hcap2).
  match type of Hstep with
  | context [if ?chk then _ else _] => destruct chk eqn:Echk
  end; cbv beta iota in Hstep.
  { exfalso.
    apply orb_prop in Echk.
    destruct Echk as [E|E]; apply Z.ltb_lt in E; lia. }
  match type of Hstep with
  | _ = inf_LENLENS14 c ?X => exists b, X
  end.
  split; [reflexivity|].
  split; [exact Hcap1|].
  split; [exact Hcap2|].
  split; [exact Hstep|].
  repeat split; reflexivity.
Qed.

(** Stage 2, good-only: the 3-bit loop cannot starve and the CODES
    build cannot fuel out. *)
Lemma lk_ll_stage2_good14 : forall c qA,
  br_wf (q_br qA) ->
  br_haligned (q_br qA) ->
  b_have (s_bld (q_st qA)) = 0 ->
  0 <= b_ncode (s_bld (q_st qA)) <= 19 ->
  (forall vals rest,
     read_3bit_vals (Z.to_nat (b_ncode (s_bld (q_st qA))))
       (br_stream (q_br qA)) = Some (vals, rest) ->
     Gap7Strict.build_accepts_b CT_CODES (scatter_cl vals) 7 = true) ->
  (exists vals rest,
     read_3bit_vals (Z.to_nat (b_ncode (s_bld (q_st qA))))
       (br_stream (q_br qA)) = Some (vals, rest)) ->
  exists b4 (ls2 : zarr) (vals : list nat) o qB,
        br_wf b4
        /\ br_haligned b4
        /\ read_3bit_vals (Z.to_nat (b_ncode (s_bld (q_st qA))))
             (br_stream (q_br qA)) = Some (vals, br_stream b4)
        /\ arr_eq_on ls2 (zlens (scatter_cl vals)) 0 19
        /\ it_model CT_CODES ls2 19 7
             (fun i => t_codes (s_tab (q_st qA)) (0 + i)) = Some o
        /\ o_ret o = 0
        /\ inf_LENLENS14 c qA = inf_CODELENS14 c qB
        /\ q_br qB = b4
        /\ b_have (s_bld (q_st qB)) = 0
        /\ b_nlen (s_bld (q_st qB)) = b_nlen (s_bld (q_st qA))
        /\ b_ndist (s_bld (q_st qB)) = b_ndist (s_bld (q_st qA))
        /\ t_codes (s_tab (q_st qB))
           = codes_wb (t_codes (s_tab (q_st qA))) 0 (o_tbl o)
        /\ t_lencode (s_tab (q_st qB)) = TRcodes 0
        /\ t_lenbits (s_tab (q_st qB)) = o_bits o
        /\ tbl_of (q_st qB) (t_lencode (s_tab (q_st qB)))
           = (fun i => codes_wb (t_codes (s_tab (q_st qA))) 0 (o_tbl o) (0 + i))
        /\ q_ob qB = q_ob qA
        /\ h_last (s_hdr (q_st qB)) = h_last (s_hdr (q_st qA))
        /\ q_in qB = q_in qA
        /\ q_out qB = q_out qA
        /\ w_wsize (s_win (q_st qB)) = w_wsize (s_win (q_st qA))
        /\ h_wrap (s_hdr (q_st qB)) = h_wrap (s_hdr (q_st qA))
        /\ h_flags (s_hdr (q_st qB)) = h_flags (s_hdr (q_st qA))
        /\ h_check (s_hdr (q_st qB)) = h_check (s_hdr (q_st qA))
        /\ h_total (s_hdr (q_st qB)) = h_total (s_hdr (q_st qA))
        /\ w_whave (s_win (q_st qB)) = w_whave (s_win (q_st qA))
        /\ t_sane (s_tab (q_st qB)) = t_sane (s_tab (q_st qA))
        /\ q_ret qB = 0.
Proof.
  intros c qA HwfA HalA Hhv Hnc HaccC HrdP.
  remember (inf_LENLENS14 c qA) as RES eqn:Hstep.
  unfold inf_LENLENS14 in Hstep. cbv beta zeta in Hstep.
  rewrite Hhv in Hstep.
  match type of Hstep with
  | context [ll_go 19 ?nc 0 ?ls ?bb] =>
      pose proof (ll_go_agree 19 nc 0 ls bb HwfA ltac:(lia) ltac:(lia)
                    ltac:(lia)) as HLL;
      destruct (ll_go 19 nc 0 ls bb) as [hv1 ls1 b4|hv1 ls1 b4] eqn:Ell
  end; cbv beta iota in Hstep.
  2:{ exfalso.
      destruct HrdP as (vals0 & rest0 & Hrd0).
      refine (lk_ll_go_no_starve 19 (b_ncode (s_bld (q_st qA))) 0 _ _
                vals0 rest0 _ _ _ HwfA ltac:(lia) ltac:(lia) _ Ell).
      replace (b_ncode (s_bld (q_st qA)) - 0)
        with (b_ncode (s_bld (q_st qA))) by lia.
      exact Hrd0. }
  destruct HLL as (Hhv1 & Hwfb4 & vals & Hrd3 & Hlenv & Hvalk & Hfrv).
  destruct (ll_zero 19 hv1 ls1) as [hv2 ls2] eqn:EZ.
  cbv beta iota in Hstep.
  subst hv1.
  destruct (ll_zero_agree 19 (b_ncode (s_bld (q_st qA))) ls1 hv2 ls2
              ltac:(lia) ltac:(lia) EZ) as (Hhv2 & Hzk & Hzfr).
  replace (b_ncode (s_bld (q_st qA)) - 0)
    with (b_ncode (s_bld (q_st qA))) in Hrd3 by lia.
  replace (b_ncode (s_bld (q_st qA)) - 0)
    with (b_ncode (s_bld (q_st qA))) in Hlenv by lia.
  assert (Hwin19 : arr_eq_on ls2 (zlens (scatter_cl vals)) 0 19).
  { intros j Hj.
    apply (scatter_tie vals (b_ncode (s_bld (q_st qA))) ls2
             ltac:(lia)); [| | | lia].
    - exact Hlenv.
    - intros k Hk.
      rewrite (Hzfr (inf_order k))
        by (intros k' Hk' He;
            pose proof (inf_order_inj k k' ltac:(lia) ltac:(lia) He); lia).
      specialize (Hvalk k ltac:(lia)).
      replace (0 + k) with k in Hvalk by lia.
      exact Hvalk.
    - intros k Hk. apply Hzk. lia. }
  assert (Halb4 : br_haligned b4)
    by (exact (ll_go_align 19 _ 0 _ _ _ _ _ HwfA Ell HalA)).
  (* the CODES build cannot fuel out: the 3-bit values bound the lens *)
  assert (Hls2b : LensBounded ls2 19).
  { intros i Hi. rewrite (Hwin19 i Hi). unfold zlens.
    split; [lia|].
    pose proof (read_3bit_vals_bound _ _ _ _ Hrd3) as Hvb.
    pose proof (scatter_cl_bound vals Hvb) as Hsb.
    assert (Hin : In (nth (Z.to_nat i) (scatter_cl vals) 0%nat)
                    (scatter_cl vals))
      by (apply nth_In; rewrite scatter_cl_length; lia).
    pose proof (Hsb _ Hin). lia. }
  unfold inf_table in Hstep.
  cbn [set_lens set_have s_tab s_bld q_st] in Hstep.
  match type of Hstep with
  | context [it_model CT_CODES ?l ?cds ?rt ?t0] =>
      destruct (it_model CT_CODES l cds rt t0) as [o|] eqn:EMC
  end; cbv beta iota in Hstep.
  2:{ exfalso.
      exact (it_model_total CT_CODES ls2 19 7 _ ltac:(lia) Hls2b EMC). }
  destruct (Z.eqb (o_ret o) 0) eqn:Erc;
    cbn [negb] in Hstep; cbv beta iota in Hstep.
  2:{ exfalso.
      assert (Hor : o_ret o = 0).
      { apply (accepts_transport CT_CODES (scatter_cl vals) 7 ls2 19
                 (fun i => t_codes (s_tab (q_st qA)) (0 + i)) o
                 (HaccC vals (br_stream b4) Hrd3)).
        - rewrite scatter_cl_length. reflexivity.
        - lia.
        - exact Hwin19.
        - exact EMC. }
      apply Z.eqb_neq in Erc. exact (Erc Hor). }
  apply Z.eqb_eq in Erc.
  match type of Hstep with
  | _ = inf_CODELENS14 c ?X => exists b4, ls2, vals, o, X
  end.
  split; [exact Hwfb4|].
  split; [exact Halb4|].
  split; [exact Hrd3|].
  split; [exact Hwin19|].
  split; [exact EMC|].
  split; [exact Erc|].
  split; [exact Hstep|].
  repeat split. all: first [reflexivity | exact Erc].
Qed.

(** Stage 3, good-only: the read loop exits in Done (Bad is refuted by
    the strict success), both builds answer, and the dispatch reaches
    the LEN entry. *)
Lemma lk_cdl_stage3_good14 : forall c qB (cs0 T : ztbl) (nb0 : Z)
                                  (cl : list nat),
  zr_cflush_ok c ->
  br_wf (q_br qB) ->
  br_haligned (q_br qB) ->
  b_have (s_bld (q_st qB)) = 0 ->
  257 <= b_nlen (s_bld (q_st qB)) ->
  1 <= b_ndist (s_bld (q_st qB)) ->
  t_codes (s_tab (q_st qB)) = cs0 ->
  t_lenbits (s_tab (q_st qB)) = nb0 ->
  tbl_of (q_st qB) (t_lencode (s_tab (q_st qB))) = T ->
  0 < nb0 <= 15 ->
  (forall i, 0 <= i < 2 ^ nb0 -> 0 <= c_bits (T i) <= nb0) ->
  zr_codes_fetch_bridge cl T nb0 ->
  ValidLengths cl 7%nat ->
  (exists ls0 rest0,
      read_lengths cl
        (Z.to_nat (b_nlen (s_bld (q_st qB)) + b_ndist (s_bld (q_st qB))))
        (br_stream (q_br qB)) = Some (ls0, rest0)) ->
  (forall ls0 rest0,
      read_lengths cl
        (Z.to_nat (b_nlen (s_bld (q_st qB)) + b_ndist (s_bld (q_st qB))))
        (br_stream (q_br qB)) = Some (ls0, rest0) ->
      zlens ls0 256 <> 0) ->
  (forall ls0 rest0,
      read_lengths cl
        (Z.to_nat (b_nlen (s_bld (q_st qB)) + b_ndist (s_bld (q_st qB))))
        (br_stream (q_br qB)) = Some (ls0, rest0) ->
      Gap7Strict.build_accepts_b CT_LENS
        (firstn (Z.to_nat (b_nlen (s_bld (q_st qB)))) ls0) 9 = true) ->
  (forall ls0 rest0,
      read_lengths cl
        (Z.to_nat (b_nlen (s_bld (q_st qB)) + b_ndist (s_bld (q_st qB))))
        (br_stream (q_br qB)) = Some (ls0, rest0) ->
      Gap7Strict.build_accepts_b CT_DISTS
        (skipn (Z.to_nat (b_nlen (s_bld (q_st qB)))) ls0) 6 = true) ->
  exists s' (ls : list nat) o1 o2 qL,
        read_lengths cl
          (Z.to_nat (b_nlen (s_bld (q_st qB)) + b_ndist (s_bld (q_st qB))))
          (br_stream (q_br qB))
        = Some (ls, br_stream (cl_br s'))
        /\ cl_have s' = Z.of_nat (length ls)
        /\ b_nlen (s_bld (q_st qB)) + b_ndist (s_bld (q_st qB)) <= cl_have s'
        /\ arr_eq_on (cl_lens s') (zlens ls) 0 (cl_have s')
        /\ br_wf (cl_br s')
        /\ br_haligned (cl_br s')
        /\ (forall x, In x ls -> (x <= 15)%nat)
        /\ cl_lens s' 256 <> 0
        /\ it_model CT_LENS (cl_lens s') (b_nlen (s_bld (q_st qB))) 9
             (fun i => cs0 (0 + i)) = Some o1
        /\ o_ret o1 = 0
        /\ it_model CT_DISTS
             (fun i => cl_lens s' (i + b_nlen (s_bld (q_st qB))))
             (b_ndist (s_bld (q_st qB))) 6
             (fun i => codes_wb cs0 0 (o_tbl o1) ((0 + o_used o1) + i))
           = Some o2
        /\ o_ret o2 = 0
        /\ inf_CODELENS14 c qB = inf_LEN_14 qL
        /\ t_lencode (s_tab (q_st qL)) = TRcodes 0
        /\ t_lenbits (s_tab (q_st qL)) = o_bits o1
        /\ t_distcode (s_tab (q_st qL)) = TRcodes (0 + o_used o1)
        /\ t_distbits (s_tab (q_st qL)) = o_bits o2
        /\ t_codes (s_tab (q_st qL))
           = codes_wb (codes_wb cs0 0 (o_tbl o1)) (0 + o_used o1) (o_tbl o2)
        /\ q_br qL = cl_br s'
        /\ q_ob qL = q_ob qB
        /\ h_last (s_hdr (q_st qL)) = h_last (s_hdr (q_st qB))
        /\ q_in qL = q_in qB
        /\ q_out qL = q_out qB
        /\ w_wsize (s_win (q_st qL)) = w_wsize (s_win (q_st qB))
        /\ h_wrap (s_hdr (q_st qL)) = h_wrap (s_hdr (q_st qB))
        /\ h_flags (s_hdr (q_st qL)) = h_flags (s_hdr (q_st qB))
        /\ h_check (s_hdr (q_st qL)) = h_check (s_hdr (q_st qB))
        /\ h_total (s_hdr (q_st qL)) = h_total (s_hdr (q_st qB))
        /\ w_whave (s_win (q_st qL)) = w_whave (s_win (q_st qB))
        /\ t_sane (s_tab (q_st qL)) = t_sane (s_tab (q_st qB))
        /\ q_ret qL = o_ret o2.
Proof.
  ltac2:(KReplay.run1z (kr_t_LkHdr14 ()) [] "#2U$p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3g0000g001PS10g002oS11Q11g004HS12g004fS13g005FS14O1g005ef5!s/$7=S15g008ZS16f5O1!s<$:6S17Q16f6!s7&;LS18Q!ss$;fS19g00=DS1:g00>aS1;f7O1!sQ&@=S1<O3g00@[S1=g00A7S1>g00AUS1?g00B:S1@Q!s%4g00B_S1AO1O1S1BO1S1C!s|%O1S1D!s,%Eg00CDS1FQ1:Q1;f8!sH&2Q1=Q1>Q1A!tS$DbS1G!sI&9!sI,8!v6%FAS1Hg00G`S1IQ1;f:!sI%f9O3Q!u^'I=S1JQ!sF%;!sF&8!sF&1g00J^S1KQ1;f<!t@$L<S1L!sU&<!t@'f:!v#$M]S1Mg00N8S1NQ1<f:!t~$f:!u$$?!s%'A!ud,OO2O2Q12Q1M!uO$<f0O2S1PQ1Nf0g00NT!sa$@!s[&f<O2!sX%!sU&g00O1f>f!su&Q!v>&Qf=O2O2pB1000i201ipB1120g00PLf;f=f!x$%R2f<g00SSS1RQ!s%4g00T2S1S!t&%TO1S1UO1S1VO1S1WO1S1XO1S1YO2g00TQS1ZQ13Q14O1!s-,ZQ!zP$TkS1[!s>&!s-$8g00UKS1\g00UmS1]!sa0[O1O2S1^O1S1_g00VMS1`f?g00X5S1ag00XUS1bQ!y5+!yW$S1cO1Q1GQ1cO1O2!wu$Y2S1dQ16!sH%!uk$ZGS1eQ1^g00ZiS1f!tH3f1f0O4O2S1gO3i215rest0pB0121O2i223ls!s5%!wP$!sc1!yM$_Q1`f@Q1aQ!tr/!{@&h!tr&h!tr%Q!tm%!sC$O3Q1g!tr$[IS1i!za+[bS1jf2!xy'!so&kO2Q1<O3O1!xV%!xQ$1!s+$!te>A!te3E!st%l!te&l!wA%m!th+E!th-!sm$[g00]@S1ng00^\S1og00`<S1pQ14!t'$!t$'F!t$%qO1S1rO1f2O3!{o'!~T$sO1S1t!uf$`[S1uO3!u?OB!u?'r!u-$!t4$v!vp-F!u-4Q!u%$a;S1wg00b\S1x!u%3G!}Q'!t{+@!}i,S1yO1S1zO3Q!t{;2!ww%c:S1{g00cZS1|g00dFS1}g00e2S1~!sI%e[S20!sW$TO2S21Q!s?$Q!s:&RQ!},$2S2!s9+SO2S23O3S24O3S25g00fDS26!}4$g0S27Q1|!uh%3!s0$g00gPS2!yZ&gnS29Q12f2O2S2:f1g00hLS2;Q12O1O4S2<g00hjS2=!s8$g00iHS2>g00ilS2?!s;'jWS2@g00k6S2AQ2Ag00kVS2Bg00l6S2CQ!sQ&Q2@Q!sG$Q!sB%ZS2D!tX%mES2E!uI$!#7m$O2S2Fg00mhS2Gg00nOS2H!sF$@!sF+IO4g00o2S2JO7g00oRS2KQ2AO1Q2>!tA7Q!tX9Q!tS$Q!tN&EO2S2LQ2GQ!t?&AO2S2MO4Q2JO7S2NQ!t3+!stF<O2S2OQ2Gg0104S2P!sB$MQ2IO3S2Q!s|+RO8O8g010W!sz,BO2S2Sg0119S2Tf0f2g011kS2U!zv$uO2S2V!}4'12Ef0f2O2!zE$dg0131!tP%f1O3S2WO4S2Xi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7!{>%!#<h,f!#<w&E!s0+<Q1bf2f3O2S2Y!#9q&!|1-6!s+$7f0Q1vQ1rf<f=O4i287__arith!tT$8!sq'mO2g013PS2ZfGfF!s4$58S2[Q2UQ2[f0!#=|$2[f0Q2ZfHfGO2O3g016YS2\Q11Q!#=J$HO1Q!#=E'H!}{$2]!#>b$1!sg&2Q1\g0175S2^Q2[g018US2_!}:$!#6$0I!sf%`!#6$$2`!zY%a!s<%bf0Q!#?-'!sP$O1S2cQ2ag01:4S2dQ19!s[$g01;RS2e!s3$Q16!sT$3S2fO5Q!tQ$f0g01=0S2gQ1[!ta%>QS2hg01>nS2if0Q!#8K&2S2jg01@MS2kg01AnS2lg01CJS2mg01DiS2nfKg01FHS2og01GhS2pQ1;fK!tW$IHS2qf0!v0$2i!s/%!w3$JgS2r!s6%S2sg01LDS2t!#6]$\Q1]!s%'2Q12O2S2u!s-&vQ1!sY$w!u-%MjS2xQ1;Q2sO1Q1o!t3&!vr,K!vF%yO1S2zQ1tQ1<O6Q1]Q!sp$!xO%1]Q!t-$Q2[f1!tD+!s4&!v?&OKS2{Q2hf1!v5$O1S2|Q2kQ!v,$OiS2}Q2nQ2mQ2nfRQ2oQ!u|%RO1Q2qf7!uw'!s/$O2Q2r!s1%S2~g01QIS30g01RjS31g01TJS32g01UmS33!uT$~!vl$WPS34Q1<O1O2f0O2f2O2f4O2S35O2f1!vw$Y0S36!vf'!vE$Q2xQ35Q1w!uK$if8Q1!yc$!vA'!#B^$37O1S38!#C]$0120Q!#Fw'R!sG%9O1S3:Q1zf2!vaUQ!vM'Q!vH&!vN-Y!vN,Y!vN%>!vN'>!vN,!s1$S3;Q30Q31Q32Q!v:%3;O1Q!v5,7O2f9O2f;O2S3<O2f8O2!sY%g01Z[S3=g01\?S3>Q3<Q34f9!vl3!vi%S3?g01]cS3@!vl%!u<%hg01_KS3AfZ!wY$`jS3B!w?$bIS3Cg01cjS3DQ!sd$eGS3EO2S3F!sR$feS3GQ3FO1n010!s#$2010!s42i292p1i2:2rdi2;4bdstn200112900012112:12;i2<2p0i2=3nx2!sG&<!sG'912=i2>1pi2?3cd!sF'>!sF'<12?Q2gi2@1xn10112@00021!sJ%!t_3A2rli2B2bl!tW3A12Bi2C2nx!tP6Ci2D2cd!tJ6DQ2g!tE@001!yE'!y9$L!y9,L!y9%1!y9'1!y9,1!x9'O1Q3C!~r%2gi2E2c0i2F1si2G1mn0112E00051012F1112F2!s0$2G!s8$00S3H!tp5E00O3i2H1z!|/$Hf0fFf;O6!#86%!}#%^!y<$!#8+6!#8l$3I!#8+$3I!{5%JO1O1fFQ1JQ2]O1Q3JQ!#7p$!sO$2e!s-%16!se$3!#7h+Q!#7c&Q2j!vH0J!vH,J!vH%!#6|2Q!#6w'3KQ!#6r+!#32'1;Q3K!#6L8!t|$S3LO1S3M!#6LZ!~i4!u-$Q!u-,Q!#63B3N!~c4N!~c0!#5r/O!~/%Q!#5m6O!#5m6!#5@$P!#5a6Q!uw%QO1S3R!#5auX!u|,X!#5aCS!u|4S!#5a<T!#5a-Q3=Q3>Q3T!#5W?UQ!#5R1Q3AfYO1Q3BO2Q3CQ3DQ3UQ!#59$VO1Q3GQ3V!#54@!#4x6!#4k6!#4_9!#4ZB!#4N6!#4H6!#4BfK!wr,K!#4BK!|h$2g!#42E!#4/9Q2\!ye$c!yn$8Q2[f3!#4$83MQ1GQ3L!yC%W!zx%XfHf0Q3W!#3l&!~%$YQ2e!s1&ZQ16!~E$!#3rF!#7<4!#3r=[!#3r:[!#3r8L!u#%\O1S3]!#3rpS!u-,S!#3rC^!|t4^!#3r<_!#3r=_!#Ba<T!ub%`O1S3a!#3~0!#Bv$b!#3ruZ!u|,Z!#3rCc!u|4c!#3r<d!#3r6d!#3r?e!#3r6[!#3r1e!#3r%f!#3r%f!#3r~!#3r~!#3rSM!wr,M!#3rL[!#3rJS3g!#3u9!#@y,=!#@y'2!#3w/2bfGfFQ2aQ2fO5Q!#Aq;!#4h%3Y!#4h+4!#4h82zQ1GQ2y!z9%h!|'%ifIfHQ3hQ2df0Q2e!sF$S3jQ16fK!#4_I!ve5!#4_=k!#4_:k!#4_8M!tv%lO1S3m!#4_pT!u-,T!#4_Cn!}a4n!#4_<o!#4_=o!#4_<U!ub%pO1S3q!#4_1`O1S3r!#4_u[!u|,[!#4_Cs!u|4s!#4_<t!#4_6t!#4_?u!#4_6\!#4_1u!#4_%v!#4_%v!#4_~!#4_~!#4_SN!wr,N!#4_Lk!#ASa!#4\&Q1<fB!#4]'!#AV03XfHfG!#A9&<Q!#A%0!#5_;g01hIfG!#43+!sb$!#4++S3wf;fEQ2UQ!#f'&3x!{E'!#jY$!#jW&Q2<Q!#i|%!#h+;R!#gA+RO8Q2SQ2X!#e@$!#e4$!#e'$!#d{$!#ds3<!}d$!zf%y!#dn-1f2O2S3z!#dn,!#dh/GQ!#BN${Q3]f6O!t:%8O9!v_%p-0!v_$!#70'3wO5!s>%f0g01inS3|Q!#wL6M!#pe+J!#Rv2N!#3Q$}O!#Rv$}!}u%~O1S40Q1dQ2r!w3&2e!sD$Q16!sZ$3S4!#pZ$3Q1eQ1^Q!#vh5!sg&!#z]$O4O2S42O3!t^'2!zU&g01jJS43g01jjS44Q14!zR%S45O3S46!#{U%3~!{-,1Mg01kJS47!{9&Q1j!#8]$<!sK'4!s]$5!tN+Q14g01lhS48!t0$f1!yl$m?S49f1Q!#{h6!s%$Y!u3$!s$-S4:O2S4;!x2-@S4<O2O2S4=O2O2O2i2I2ls!y0$IO2Q3|!s%%i2J1ci2K2s0i2L2s'!|z$J!|z'K1112L2!s0$!|z%K00Q3|!{w2J00g01mYfHfJfI!#K8,]Q3{O2S4>!tu%?Q4>!x'-\!x'%L!x'%@f<f>f=fFfEO;!yw04?!s}$4>Q4@!yw,Q3|Q17!#=6&1S4A!uL+!u;30!u;5S4B!u>20!u>'o3!u8-m!zC$!#zC$4!#~4$4DfIfKfJQ4C!uC-l!uC%M!uC%E!~B$4O1f=fG!~b&43Q!yb$!sA'O2S4F!s,%GQ14Q!xu&!sE+3g020JS4HQ49f2Q4:O2f!#6a+0i2M2Hx!x@$M!s+$@S4I!~P$MQ!$'W%Q2qQ4!u%$JO2!$'L,!~h$4KQ1Nf!#i5$S4L!{h'i!uJ,!}F%P!uk%M!uV%P!uV%N!#rm$j!u]+!z&$OO3f0!t1&3O2S4!tU$4!t1&Qp-0!#5T7!tG%!s+/9Q1!#<E$4Rf1Q!#y&'!s2;!#6<C!#vL?!#w1$CO2S4Sg020gS4TQ2O!#v>%Q!#xF_OQ2GQ4S!sr2g021NS4U!s`7f3O6O8!#81Bi2N4__p!#v<$NS4V!vz&!xd$1<O2Q4Kf3!#uk9NS4Wf0!x_63!#s#%T!xS%Xf6!xS16O2S4YO3f6f1f2O!t`%8i2O2H!$,w$Oi2P1H!s1$Pf1f0O!#h7$!zo%12!s/&i2Q2Hi!sL$Q!#DV%47Q2iQ4EO1!t>-O1S4Z!#6?$!sA$O4eO<!~x1D!}?'4E!~x13|!|a$9Q1ag0222S4[!#9\%3QO1Q3RO2S4\Q2q!ut-Q!ut%Q!ut%]O1!#8B$^!#xL&1_g022OS4_f1fNQ1aQ!s{%3PQ3:O2S4`!sv19!sv%R!sv%a!sv%!uS'!#:i%!s=$1O5Q2KQ1^O1S4b!$'p&i2R1f!ww$R!#7S&S2s2!#535K2112S!#7HC24<Q1RQ40O1S4cfJfLfKQ3~Q4!tc,40f>f?f@f=fHQ4GQ!#3X6!~~2O!wo%d!uc%O!uc%e!#CZ%1MQ4KQ!#3d-4]f2O2Q!#32%4PQ4QQ4VQ!zP;p!s}%U!s}%f!zP$!zA5!z;%!z6C!z071O1Q!y{%4JO4eQ!$8b:Q!$8]1!#@L%L!#@L+!#5x$G!s-$O2S4gO1S4h!$2;%PO!#@$%g!#Ek%1!#M9%2!t@P4_!z4$\O1S4ifMQ4^!ye3]!ye&!$8Z$T4rest!t7$T!t?&IO2f<!uRH!{H%`O1S4j!u=&R!u=6!sj@O!#<6&8Q3bO2S4kO1S4l!su&SO!#C6A2!$:x%4m!t>'!vMV1bQ3qQ1G!yc$O2S4nO1S4ofQ!}x&4nQ2qQ4f!}V9f!vo-!vg40!uh5QQ4o!uU&U!uUC4!uU'pO3g025WS4q!uTV!#Ga'X!}A%rO!zG%r!ue%sO1S4tfT!ue's!}{0!sT%6!sb$3S4u!u|9u!t$%v!v#8f5Q!u-&!tsG!#hG$4w!ts&w!ts%xO1S4yfS!ts'x!ts1!sT$6!sb$3S4z!ts9z!t$%{O5!w9=6!w9%!u9'f1g0261S4|!t~$4!t{3V!sy%}O1S4~!t~$!#KV$50O1S51!t|&5!#<b$S52O1S53O3S54!#4{$g026\S55Q1<Q50O2S56Q!s4&2O2S57!xg$79S5!tL%!#9^$4O1Q4!$Ih%O1!s?$4g027^!#5x%43f1!sI$f0!yw%8Q14f1f0!st$8;!#5Y$O3i2U1y!u_$U!s+$@S59Q51Q56g028^S5:!t@$!tF%2!ur$2f!#5}$@!tO$2!t{%f0!xY&@S5;g029CS5<Q50Q50!#FZ%50O2O<Q53Q57Q!s}C5;Q5<Q52Q52!se'2O2O<O<g02:0S5=!v?'g02:RS5>Q1MQ1N!s<'!u|&57Q52O3!#FV'5!#Sm$!sD,1<O3O2O!u;&!ym&!wo%?O!ti$!t8%4sO2Q!t3/!s7$!sm&5!s7'S5@Q4s!t>-4s!t>0@!t>3!y^/Y!y^$5A!{[%5A!#;e&2p-0!#CA&!s%+{Q1|Q1}!$B@0UO2S5B!s:'1Q22O3S5CO3Q26O2S5D!s^&!s/+!sg'g02:lS5E!s1%;U!s-%<6!$@:&5F!t1'WO2S5GO3S5H!t6&5BQ2!{5$I!t6&!tk35G!s/'E!s+$FQ5BO3S5J!s^&KO3S5L!sa%!#In%O3S5MO3O3!$D$+!#Is53O2S5Nf2!#I[+S5Of1!sJ04O2S5Pf4!sJ,O4S5Q!#J+Ag02<TS5R!sB:=8S5S!#I`W4TQ!$Az%!#Jp$BO2S5T!s4'?!$Rt+S5!x;$VO3S5W!$BE&5X!t/BMg02=\S5YQ!s[+O7Q!tzW5WQ2G!#LP+S5ZQ!#KR96O6S5[!t7$!#LuA!vn9Q!vi\g02>CS5\!t~'OO3S5]!u$+^!siBIQ5YQ!sV+!vF[]!vF2_!vF;7O6S5`!vFG!u,AFQ2GQ5V!t?+a!suaL!su$T!su+b!$J>IMQ5YQ2I!s^+cO8S5dO8S5e!#QQD!s+$7i2V4__x!#<U$Vi2W4__x4!s4$W!s+$Ni2X4__p!#9O$X!#5^5!#78-2Y!#6g&f0Q2Y!#7+,2Y!#7y%f!#kT$!#7o0[Q1bf3!#30$g!sO&h!sq+2Q5h!#97-h!sH$f6!#7B$!$J\+5O2S5i!$J_%!s3$j!sh&4f5O3S5k!#Sp1!$Ji7!s+$V!s+$W!#T6$!s+$X!#Lg&f3Q1<O3S5l!s6&1!s6&m!$36+[!#3F$nO1S5oQ1FQ!s1%pf3f1f2f4fQfRO:!#TF&Y4z259!s4$Yi2Z4H!s4'Zi2[4z258!s4$[i2\4H!s4'\O4Q54Q2\Q14Q4yQ14!#CQ+4tfT!#]8+!#Fe%X!#GH&!#BR:7f3!#BR$i2]1n!x^$]f1Q1aQ5?O1f0O6!tG$P!t6,51fR!#B:+!#D8/!#fp%V!#9?$q!#D87!s=$!ta@5f1!ta%eO4O4i2^4Hrd!#@1$^!s+$1!#PU11!#oa$@!#PU&P!s+$2!sL+1!sL3Q4|g02>fS5r!u@&3~!z?&sO1S5tQ4cO2Q1N!#D>&sO2S5uQ1b!s7&3~O2S5v!$Vt,5wO2Q!#DW'5rQ43Q1Ng02?>S5xQ5tQ5u!#B[JsQ5s!#B[&sO2O<Q4cQ5w!se$4!se-RQ43!#D9%!#x@$!t\'!sx%g02?`Q40Q5v!tHJ3~Q3~!tH&3~!#C}$O<!#Bh%3~!}w2!s7$!#B?%vQ3~!}d-!vm&!sD,!#B]7!#W>$G!s-$O2S5y!#D#/[Q4!~t'z!tH2!s7$!#D2-5zO2S5{Q5z!#39-z!tS0{!#EJ6\!sI$!#Ct@5DQ5M!#AG,!#@TC!#<_Q!#;wCM!#;wI5_Q!#>Ov!#A4C!#=g$!#Ad+|!tq>ZQ!#<zH!#<MD!#;xM!#D++IQ2FO3!vh'8!s$%!#;zF!#;r$!#;j-!#;bG4[!#;K+}!#;m,5}!zg/}!#:z$!#;j45g!#;V-gO3S5~!s],!|,&60!#;\%5iQ5j!#lD%bf5!~n,!$_%3!#;JR5lQ5mQ3bQ38!#:l'IfJ!#:l&!#:d$!#:\$!#:T$!#:L+!#6`,4JO2O1Q4cO2eOBQ1ZQ2^Q2^!uE$8!#gb$O1!$2{+5yO1O1fMfLQ5yQ4eO5S61Q1eQ2^f0O2S62O3!#g}'4H!#h$%4HQ4Hi2_1rn0112_!#ec1!#sp163!#6+%_O2Q61!tS,U!s1'!#h/'!tm04hO1fNfMQ4gQ4NO5f0O!$$H&!sR5jO1fPfOQ4`Q4a!sR'8Q2[f<!$$|'f1!$5#CU!$',+UO!$5#A64!$5#964O!$5#-3q!$4kp\!tr,\O!$4kA65!$1m265!$4k;66!$4k<66!$4k<]O1O1S67O1S68O2S69!$OO4\!sJ%:O1S6;!$4zuc!v3,cO!$4zA6<!v34<!$4z;6=!$4z56=!$4z>6>!$4z6d!$4z06>!$4z$6?!$4z$6?!$4z~!$4z~!$4zSV!wr,VO!$4z@S6@!$4}+!|f$!$OR_!#v:&f2!$%|/!$0p@SQ4yQ4{O3Q!$/S&!$/$'4x!u4,!$,@&!{`$!$,:-!$,%Z!t|,3Q!$'49!sI,4!#xK9Q!#xF'!}>%Z!}>%!#_o%6A!w?%!#K#,!sA%6!sO$3!wT$!#7E+_Q4_f1fW!s~,5pQ5o!sh25n!sh%[O1O3S6B!sk%S6C!#Kl1!s@$1O5Q!#xA+!#x<-!#x6Z!#;:9f6Q62O3Q!#:+/1Zg02@DS6DQ6D!#pi8g02AbS6EQ6EQ1ZQ!s/+10!s%$!y>-Y!#j[%68!vy$7O1S6FO2S6GO!#P9&]!#oxB3!$6_%4!sO$4O2S6H!$6_1!#j;%!$6U$3!vy%IO3S6J!zS&6G!sM&!#@T$!$6P$!t3$jf3O!$6P&4O1O4S6K!s[$5!tB+S6L!s8$7!s8-M!s8$!$0o'f4O3Q!$6+16N!sJ$!%/%%!t?$Q!%-o,S6O!wT,6EO1g02CBS6P!#;m%4O1!vU$tQ12f]!zo$!%5p$6QO!$'j$0!#R+$6Ef2O2S6R!v3-g02DcS6Sf2O!#V0%6T!t<1Q6P!#:\+5!#:\1^!u[%UO1S6VO2S6W!#:\'6FQ1z!t0%FAS6Xf]Q1<g02GaS6Y!vj%b!t{%g02I?S6Zf3!#8b&S6[O4!u121O2S6\!x>/6S!$;2$!u+$]!s>&2[fFQ3G!#oC&MQ18g02J^S6^!${c+!$7[$6_!#:W,3S6`!t%,1JQ6_O1S6ag02L>S6bf2!sK%c!sK&6^g02M]S6d!sP&e!sq$bQ1<Q6Z!sT$2S6f!s[%g!w6/O?S6h!s[&iQ6bf!{=$S6j!sK'1Q1H!sF&kQ6XQ6Xf\!s}$Y!tS%Q6fQ6Y!s]%!uZ-PaS6lQ16f0O1!z?'3S6m!sG+R=S6ng02SYS6o!sL$6o!|d$!x}0U5S6pg02VSS6q!vK-rO1S6sQ6pQ!s=%!#@G%t!sf3X0S6u!t+%u!t+5YLS6v!sD%v!sD5ZiS6wg02\HS6x!tJ-yO1S6zQ6wQ!s=%!tJ&{!sf3]eS6|Q!ty%}Q6|Q!tm5_CS6~!sI%70Q6~!sI6`bS71!sI&2Q71!sI6bAS73!sI&4Q73!sI6c`S75Q!u1$76Q75Q!t}5e?S77!xX%78Q77!z\&!#5?$!#wB&2g02f]S79!vT%S!yE&7:!#;x$!s$Yi2`2qL!|p$`O2i2a2o!}n%aO2i2b2o!#3?$b!#=$+!s-$LO2i2c3HEXpB112ci2d3HNB!s3$di2e4HAL!#NY$ei2f3HCL!s3$fi2g5Hstep!s5$gi2h3E!sB&h!#Jw%!#K^5!$&]%aQ3rO2S7;O1O1fRfQQ7;Q4XO5!#:2$!~R%>!#Kl+!#Kd9!#Ao4!#Kd<7<!#Kd97<O!#Kd-4~!#Kdp]!tr,]!#KdB7=!#HW27=!#Kd;7>!#Kd<7>!#Kd-!#7h2!#K2rd!uY,d!#K2B7?!uY4?!#K2;7@!#K257@!#K2>7A!#K26e!#K2%S7B!#K5%7A!#K5$7C!#K5$7C!#K5~!#K5~!#K5SW!wu,WO!$Y1J!|4$!#K2G!#Xo'2!#JjETQ4tQ4vO3S7D!#Jm5s!#Jmi!#JU&3|Q!$O=P!#Jl'!#Jd-6C!#Ix2X!#Jx/6:O1S7EQ6!{&$F!#Jm0:O1Q16f\!#8@$G!w7$1S7H!#J'1!s@$1S7I!#J-_!#^,9!#]f$6O2!#Iy7Q!#It=Q!#IoF[!$5L2_!uB%JO1S7KQ1GQ!s1%LO2S7MO1S7N!#J-%!sO$O3S7OQ!#I^&!#I='7M!#I=/!#Hx$!#Hl$!#H`$!#HB$!#H$2Q!#G{/7K!#G{%_Q!#Gq/!#Gg&!#GPO`!uM%PO1S7Q!zZ+0Q7L!#GM$Q6Xf_!#Cl%3O1Q!#G$/!#Fv&!#Fd-H!#Fd/!#F;$!#Et$!#EE$!#D~-!#Dv'^!#Dv@!#D[&Q6nQ!#DQ+_!#@F/Q!#D3-!ws&R!sH2!#D-'!sa3!#D%'!s?3!#Cc,!sz&S!sH2}Q6|Q!t83!#CI$!s<42Q71!s<54Q73!s<56Q75Q!t<3!#Bm-_!#Bm'!#BR`!#BL&!#BF&!#B@:!#B9$!#B2$!#B&$!#A{$!#Ar$!#Ak%0!}+$!#fH3oO1fSfRQ4nQ4fO5S7T!}v%g02h:S7U!#@y%!#Al&?Q2gO3!#5:'!~a@Q7Uf6!|_$!~f4g02iZS7V!~ng\!~n&7Q!~Z$!|>$WO2S7XO!#U_&`!wU&!~T5X!~TgQ!~T&`!~Tf!%L^$7YO1S7ZO!~T-W!~T,`!~TOI!~TW_!~TW`!~T=!#4z%[!~T;`!~T;`!~T=!sz&\!~T8[!~T8[!~T8[!~T8[!~T8\!~T=`!~T~!~T7S7]!}5D7!}57Q4Hf0!s[>9!s[1!sM;:!|D%eQ2^!#GB$^!#Bz'1!#tk1!#tfF7!tf&!t97<!t9-3O2S7`!t9+4!t9Wag02j9S7b!#5d+^!tD,!#tn$^f0f0Q7Uf?O1i2i1o!#G+$i!#g6,i2j1e!vr$j!tz,>!tz-5O2S7cf1!$wr%!sF'f5!#6N%^!t-&f6O3g02jVS7dQ2^f7Q2^Q6!$:+$_S7ef2Q7Uf@!$4+$!vE$i2k2HrpB212ki2l2Er!sS$lf0O1!$4M$!s6$ki2m3Ecl!s3$m!$\ZA!sY%_!sL7!#It$!yW&c!s+$d!s+$!uu%f!s+$g!s+$h!z^%!}w%!#9h/!#9Q,k4S7f!#9Q3!#Mj'2if1!%Y{+!#J}%6@!#xO:@O!#Si&1!#Si~!#Si'8!#L?&8!#L?+!s1$S7g!#Q63g!#Si<h!#Si=h!#8q+9!#Si~!#Si9?!uY'?!uY,!s1$S7i!uY4i!#Si<j!#Si6j!#Si?k!#Si0!#SZ+k!#SZ%l!#SZ%l!#SZ~!#SZ~!#SZFO3!#R;?7DQ!$~uC3O1!#o<$!#:P-2qf3O1Q45!s;&!#Re&3!#A:&!#o#$3O!$~Q13!$~Q0!t&$Q!$}L$!#:U,IO2!#o3%!sG%!#DPCf!#DP:!#U1BXQ1aQ7FO1S7mQ7IO!%%}E7!v-:7!v-17F!#_,+!v-+7!v-37!v-17!v-:!#F_f]!#F_&ZQ1GQ!#DI$nO2S7oO1S7p!#Fb%!$qP$3S7q!#Fe5o!#FefZ!#Fe%a!#Feeb!#CC$rO1S7sO!#Fe,n!#Fe+a!#FeNJ!#FeV`!#FeVa!#Fe<!#I3%t!#Fe:a!#Fe:a!#Fe<!sz&u!#Fe7t!#Fe7t!#Fe7t!#Fe7t!#Fe7u!#Fe<a!#Fe~!#Fe5f3!~^8Z!#~=&VQ1GQ6UO1S7vO2S7wO1S7xQ!%6916UO1Q16f^!xL$!u6%!#37C9!#3799!#371w!s;&!#37-9!#3729!#3709!#373!uU0[Q!#]L$!u:/7J!u:%_!u:G!#`x%!&6R%!u:5:!$$f-1O2!x_+!#^I&:!uF1:!uF%1!uF+:!uF1!t6$!$$E-2!$$E3!u_,!#5jda!#a;2e!|5%yO1S7zQ1GQ!s1%{O2S7|O1S7}!#5~%eO!#Ub:|!#5{f!%vd$2fe!#5{ef!uJ%~O1S80O!#5{,{!#5{+e!#5{NN!#5{Vd!#5{Ve!#4]1!#5{,!wp%81!sH2!#5{'!sa3!#5{'!s?3!#5{,!sz&2!sH2}Q6|Q!t83!#5{$!s<42Q71!s<54Q73!s<56Q75Q!t<3!#5{-e!#5{~!#5{60!|%,]Q!#>R$!#3A/Y!#3A$aO!#3AE!$5+&<!#3A9=!#3A-4!#3A/1bQ7s!}4$rO1S83O2S84!sZ&!#3T-=!#3T$4!#3T'=!#3T0=!#3T25!#3T=!ti->!ti/5!ti3!|g+c!yE%5O1S86Q1GQ85!#L^$!#yR&!tw+>!tw%5!tw+>!tw1>!tw36!tw:!#5Kfe!#5K2i!u>%7O1S88!u>$!s1$9O2S8:O1S8;!#5K%!sO&<!#5N68:!#5Ne8!$8]&i!#5Nej!t|%=O1S8>!{m+0Q89!#5N+i!#5NNR!#5NVh!#5NViO!#5N;!wJ&?O!#5N9!sa3!#5N'!s?3!#5N,!sz&@O!#5N6!t82!#5N%!s<3!#5N$!s<3!#5N$!s<3!#5N$!t<2!#5N-i!#5N~!#5N<!}p$@!~Z/7!~Z380Q1GQ7~O1O2S8AQ2qfA!~I1A!~I%8!~I+A!~I1A!~I39!~I<!#3w3g!wn%BO1!}\$B!tT%CQ2qfB!tT1!sI$j!#Dm$<!sF'!tT-B!tT3:!tT8!#3ufi!#3u2m!u<%DO1S8E!u?$!s1$FO2S8!$G\+mO!#B?98G!#3ofE!#3o%m!#3oen!zm&!#3i,F!#3i+m!#3iNV!#3iVl!#3iVm!#3i<!wg&H!#3i:m!#3i:m!#3i<!sz&I!#3i7H!#3i7H!#3i7H!#3i7H!#3i7I!#3i<m!#3i~!#3i9!#;k&D!}b1!%N~$f<!}b+E!}b1E!}b3=!}b:!sw'F!sw%=!sw+F!sw1F!sw3>!sw6!~Ygm!~Y3q!xt%JO1S8K!~Y$!s1$LO2S8M!~Y+q!~Y<!$0+f8!$0+&q!~Yfr!~Y5!$/~,q!~YOZ!~YWp!~YWq!~Y=!wg&N!~Y;q!~Y;q!~Y=!sz&O!~Y8N!~Y8N!~Y8N!~Y8N!~Y8O!~Y=q!~Y~!~Y:!}N%H!}N%?!}N+H!}N1I!}N3A!}N8!sU'J!sU3B!sU4!}{gq!}{3!%LE$8PO1S8Q!}{$!s1$RO2S8S!}{+u!}{<S!}{g!$/S&u!}{fv!uG%TO1S8UO!~%-R!~%,u!~%O^!~%Wt!~%Wu!~%=!wm&V!~%;u!~%;u!~%=!sz&W!~%8V!~%8V!~%8V!~%8V!~%8W!~%=u!~%~!~%:!}2%L!}23E!}24g02lT!|J3s!v_%XO!#I8$XO!$G@$8YfoQ8Y!%8r1!sS$fE!#Y>%N!s4$AO8!u~$4!#Kh%EO2S8Zg02nHS8[Q4FQ8YO2O3Q!%TK'!sN%FO2S8\!t]3t!t]%]!t]&]!#Jo$^O1S8_O!$Ze%Q43Q8\O1S8`!%1V%8^O2S8aO3Q!%T/>59Q8\Q8`!%4e%8`O2S8bQ8_Q8a!%5MI8^Q8^!sf'^O2O<S8cO<g02n_S8d!uW&8\Q8[Q1SQ8_O2S8e!u/+8`!uc$<Q8aO2O3S8f!u#I8bQ8e!sa&5;Q!v-%gO2g02oFS8hQ!%8;%!u4+!s@$l!%8C%43Q1bg030LQ1SQ1<Q3x!uk$gQ8cOBO<f0O4Q8fg030oS8i!wf&GO2S8jO1Q!&#M$43Q8jO1O!%6s&1bQ8U!wj$T!wj%k!%-O1!s7$!um%!wk&kO2S8lQ8k!%/7,8kQ!%6x,8lQ!%T+=w!y2%mO1S8n!tI$m!#@w$!ul+!s%'!%R<&5K!%Qj28oQ1!%7CK!%H,F!%33$OQ2I!%33'!%3s'5e!%38T!u?18!%2b$!xh$f!$2s%!%FO+4O2S8p!s8$E!s3%q!sY&3f4O3!%1zLf!%%Y,y!w+%rO1Q1FQ8rO1f!#V~,KO2O1f4fofpO7!%21,!%1}%i2n4cst!$7#$ni2o3HL0!s3$oO4i2p2HL!s4$p!|8'ZQ8YO3!$52%O!$52,1[!|u$[f0O2S8s!sV$!$5Z&P!sN,!%00$[!sE0R!sE38Q2[fa!$0F$f!$Z40x!$2@+x!$2@$S!{K$2i!s/%!$2@$!&uk$8t!$6g98tO!$6g&SO!&>9,x!#8[$!$6uop+01@!u'+!s4$!u-%Z!u-'Z!u-,!s1$S8u!$4H28u!$6{;8v!$6{<8v!#@A+[!#@A0p+0!%Xd%8wO1S8x!#:c'!yq,!t{&O1S8yO1S8z!$7Xtp+01G!v<0G!v<%a!v<'!s/$S8{!v?%!s4&|!v?4|!$7a;8}!$7a58}!$7a>8~!$dL5p+01H!%0[08~!$7p$90!$7p$90!$7p~!$7p~!$7pL!#J'bz!#?$2~!yx$9!s'$2Q1GQ!s1%3O2S9!#@X+~O!#J'994!#J'e92!#J'%~!#J',S95!#J-T!|8$96O2S97!|_+93!#I}+~!#I}Ng!#I}V}!#I}V~!#I}<!wg&8!#I}:~!#I}:~!#I}<!sz&9!#I}6!t83!#I}$!s<42Q71!s<54Q73!s<56Q75Q!t<3!#I}-!yu%1!$^$~!$^$4gi2q4Eeob!s4$qf!%wc$!#;\&Q!&}T,9:Q1uO!#;`&`!#;X/w!#;X+w!#6:$R!#6:&R!#9P+!s1$S9;!#;X%O3Q!$]Khy!~,3}!xH%<O1S9=!~,$!s1$>O2S9?O1S9@!~0&}!~0<?!~0g=!~0&}!~00A!~0R9!xD,0Q9>!}},}!}}Of!}}W|!}}W}!}}=!w_&B!}};}!}};}!}}=!sz&C!}}8B!}}8B!}}8B!}}8B!}}8C!}}=}!}}~!}}7Q!#Im%!tZ%[Q2h!$Vs$S9D!}g+12f2f1O3S9E!#IK$S9F!s>&1f0O3S9G!sd,!#?f$9H!sd$S9I!sX%Q9I!sX&3f2O3S9J!s>%g031T!t@%f1!$X7/!s-%!#Rm$G!s+$]S9K!t}&9FpB1!s>$1!s>$Lf0Q2ifTQ1kO2S9MQ1<!t5%N!w%&!s9$O3S9Of<Q1kQ!#S?'!#K&$LO2S9P!~g3!&+E$9QO1S9R!~g$Q!#42$SO1S9TO!#Us,9PO1S9U!#PQ%9SO!tL$V!#SrB9PQ9U!#U3%9UO2Q9TQ5;Q9SO1!#UuI9SQ9S!sh'S!%dD$f6O4Q9VQ!#S_'MO2S9W!#S_-9WO!#S_/!uj+|!uj%XO1S9Y!uj$!s1$ZO2S9[!#Sv1!s7$!uy%!un&[O2S9\Q9[!#Sv,9[!#Sv-9\!#Sv29?O2S9]!%ck9!%~w6!&$K+9^!sE4H!&#>2!&$2%VO2S9_O3S9`!sH'JQ25!&#6%!#Tb0O!&#G9!ua%Pf3!&#C,9af5!&J;0!sX/9Q12f5O2S9b!sM/S9c!&$0-!&JgD!%dCQ`!&K@GsO2S9d!#VR,!&#W'!%mM$9eQ5TO3S9f!%{U`9f!%{U/!%{R:8O6S9g!%{Rc4SQ5YQ9d!#Xi2!#Yh\!&M]3!%}:^!%|C'9h!%}:e9e!#[H3!&%oX2G!'Hl&kO2S9i!s}+!xG@iQ4TQ!'I~'!%i'+!#\sTi2r4__x!sF%!$j`$!%i;<!%i>&f5!#9K%4Q3!%pk-3!%pk$!%hH&k!#:c'5O3!%hW&!$2w$<!#Ey%NQ1kf5!#<#$!#]Y5!#]eC!s+$r!s+$!%hg,m!#6#%1bQ96Q8zO2S9jO2S9k!#]w-QO2S9lO1S9mQ8zQ96!#YR%!%i?%ufvO<!#^64!#^-&s7Hlenls!#^2$!&96+2ifU!uS&jfL!s0$O3fhfM!#ji%VO1O1fI!''L&ifV!sT&!#a:,<O3S9!%|f$Hf1Q1jfM!sK$f0O6O4i2t4H25!%|r$!'M3$q!s+$P!#?E%!$nD$!#aW$[Q9:g0324S9oO!#I}+!#]m19;!#]m'RO1Q8n!$mVp~!#K/+~O1Q2qfY!#K/&Y!#K/+!s1$S9p!#Z@29p!#]Y;9q!#]Y<9q!#Hb+ZQ!#SZ2!#\|uF!#\|/F!u_%`!u_'`!u_,!'NV$9r!u_4r!#\y;9s!#\y59s!#\y>9t!#\y9G!#\y09t!#\y%u!#\y%u!#\y~!#\y~!#\y8O3!#4l&!#H:&9DQ!{s%iQ9E!'b{&S9v!s7$GO!#SS&9H!sM$S9w!#Gr&w!sH$J!sY'g032!#GkD!&HX&9!&rk&9vpB1!s>$1!s>$yQ9N!t#$OO1!tv'!&Ys%!#DM'{!#DM$!&Lv$2Q7d!sO$jfN!xY%{!s^-=f0Q1OO2S9|!{Y&HS9}g0335S9~!#Ea'g033PS:0Q14Q1af1O1fNQ1SO4S:1O1S:2O2Q1=Q:2!ss$!#I/2NO2S:3Q1aQ9[O1S:4O3S:5!#Hf+:3O1S:6Q9\O3S:7!#H^B:3Q:6!#Gt%:6O2S:8Q:4Q5;!t,$!#HaJ[Q9[!#Ha&[O2O<S:9O<f8O4S::Q:7Q8iQ!ug+2O1fO!ug&;!#Hq-:;!}i$!#I;'PO2S:<O1S:=!sK-!}Y$S:>!#IA%9jO2S:?!#Hu%9k!#Hm0!sC$@Q9j!#Hm-j!#Hm-:!&Jk+S:A!#uh+8xQ1GQ8!&S:$:BO2S:C!xZ'=Q1<f!vK$DQ1Nf6!#kh/B!yG$:EO1S:FO2!u0-!uw'7O1fT!uw$O1O2f5!sw&8O2S:GQ1Nf9!sw0!'kL$:HO1S:IO2S:JQ1!&lI44R!#vh`!#AG$!'cg':K!#B>':KO8S:L!#@n@S:M!v<$PQ4K!#>w-S:Nf0!ut0;O1fX!ut&f8O2!#>#&!&b5H!#u]-u5cstr!s;%u!#>\$!#>Q$g033lS:O!|p2!}s$4Q:4Q1!&%@%f!%nq%!tF$]Q4|!s=&1O1Q:4O!&9&+!~K$:PQ9\!&8f6Q5x!s\+P!|BIf1f!&$e$!#9%$:QO<Q:4Q9\Q:9O<Q!|D+!{p%OO2S:RO1S:S!yf-!s7$TO2S:U!{s'4O2S:V!#Qj04!#Qj2!sK$WQ94!{{/4!{{0W!{{-X!|2$!#SA%f5!#Rq0!s6$!t+-f5O2S:Yf5!t&,f5!t%0Y!#Rm1!&o`$!|g-7O2S:ZQ1Nf7!{n0!&xa$:[O1S:\!wb$f1f3O2S:]f6!sb&9O2S:^Q1Nf:!sb0!'sv$:_O1S:`O!#S~%!#T+G9_!#T+,:a!&TD;9`!#Sb%!sP&b!sP?!&UI'!&Vb+3O3S:c!#TK-!sf%:a!$&8,:dO!&T|6!&T],5Pf5Q9cO4O4S:e!#Sk~!#Sk5!$'4$!#SZ&5U!#6:$!#SRD9g!t#H!#SU&O7S:g!&;]r!#TQ99O6S:hQ!&;KA!sc::O6!t|%i!#RW_:fQ4T!#SN+!&<Z~!&<Z7!&QT':jO8O8S:k!&<W]!#RH/i2v4__p!%>k$vi2w4__p!#k^$w!}Z?!#Rj00f!#4x&f6Q9nO2S:l!#4T&f8Q!&<R&60f9!#5$$mQ1Nf6f4O!&Q1/!}m$n!s8$E!s3%oQ1Nf5!s2%p!#Rs-S:q!#S0^!s+$!#Eb$wf!&QI&!&ds$S:r!#SI+!#4p-!'bb$:sO1S:tQ1GQ!s1%uO2S:v!u?$f<!#6f%NQ1<f<O2f<Q:uQ:tf7f5f6f8f1f}f~O>!#<`S!&>J5!#<]-O4Q:3f8O6O5!$@h$Q:1fNO3f:Q:;f0O2Q49Q:;Q4:!#FM$49!#>L+3O1fP!#D;%w!sH%1=Q43Q:wO1S:x!#Gw$:y!#<c+49Q43Q1=g034GS:zQ:wQ:x!#FA&xO2Q4:Q1O!'=d&!se${!$</%:y!#Gu+9lQ1aQ9jO1S:|!#iP'9mQ:@O3S:}!#i@ClQ9m!#Fs&mO2Q:|Q5;!sw$!#G]JjQ9j!sh'j!#i@%;O4Q:}!#GW/5O1fR!vB&~!#GW/~!#GW0SO2S;0!sH/;0O1S;!#io/:\!yT$[O1S;2O2S;3!#i[1!s7$!#>o-;3O2S;4Q;3!#>o,;3!#=l-;4Q!$>S<p+0!+3_%;5O1S;6Q1GQ!s1%7O2S;8O2S;9!vG$MQ:^Q:J!xr'!ux':O1fW!#Db%!xA$f!'~M%f;O2S;:Q1Nf<Q:t!#?0$!#GArM!#ab,OO2!#5d&;;!#6D';;!#5dBS;<!xU$|Q1=f!u:%!#GM/;=!#GM1>O1f[!#GM&:!#GM&i2x2H!#{`$!'9F$O!#GSH!s+$!#GJ/!s+$O!s+$Pi2y3Hi!s?%y!$VZ%!#D~${!}F%9{!up%2eQ2ifWf1O2f>f1Q8dQ:5Q!#PtJ!#Pi$!#Fa%f8O4Q:7Q:SQ:UQ:VQ!#E>'!#D7'5O2S;>Q1Nf5Q8x!z8%!#N0&2qf\!#TA$f4!#CN9!&r=:YO2S;?!#C\,;@!#C23!#pY&;?O3S;A!#pp9XO2S;BO3S;C!&q[3JQ!#CT&!#p{5S;D!#p~7!&q=$!s7%9Q12f!tm$Ef6!#pW,;F!#q'39b!&qP-S;G!sW/!#pyr!#C3C!+6_&!#D-%;HQ!&pWH5ZQ:hO7S;I!#n6a!#r@$;H!}_+J!#oyb!#B]-S;K!suC:K!t?aI!#r-O!#CvO!wB::KQ:j!#o4$S;L!#o;1Tf0f2Q2VQ2WO4S;M!#5::!#Cx:i2z4__x!sF%z!#D--!}p<!#CB$6!#AQ%5!&nF,5ff7O2!#9o&f5f6O3S;NQ1Nf2f4O2Q4P!sA+8O!$NI/8O2S;O!#Cg%8!#3V%!#Pw$f8!#opG!#CrNz!#Cx-S;P!&Yn$!#<Q%!tY$Qf!$UQ$4Q14fUO2O1Q;7Q;6Q2qf^O1f8f4!'<&$fMfyfzO?!#8R$!#8:G!#By&2O!w=%!'<:%g034iS;RQ2ifUO1Q9RO2S;SeQ;SQ1!#d//9Z!#cv0OQ1bf1Q9=O2S;TO2S;UQ9}Q!#c^,!#:Z'Q;TO1S;V!#`t&;WO1S;X!#9A$;X!#c]1:RQ9@O3S;Y!#Ux&TQ9]O3S;Z!#9MCRQ:T!#D$&!tb$[Q9@Q5;Q9?!#BdL?Q9?!#Bd&?O2O<S;\O<f9O4S;]Q;Z!#Bj-Q1bf2!$8p$1S;^!#F9&;_!#BS/_!#Bu&9l!s>+9m!#Bc':B!#BP1!s7$!us&CQ:B!#BE,:B!#Y3/C!#BE5:FQ1GQ:EO1S;`O2S;aO2S;b!x>&!#;w&;!#g}%!wq21bf7Q;6O2O1fU!#br-!#bh'GQ:!uF$S;cQ:MQ!#`^2Q1bf;Q:t!sh$Y!#`fe!s+$!#@9/Q!#`X$!yg&!#`T%9@Q!#`T$;^!#`P3;VQ9@O!&rP,!zo%dQ9]!#`M:;VQ;d!yHJ;TQ;!z5';TO2O<Q9@Q9]Q;\O<Q!yJ%:=Q:>Q:?Q:A!w|$!#HO+f5Q:FO2S;e!#HF2e!#HF2eO2S;fQ;e!#HF-e!#HF/f!y#5f6Q:\O2S;g!#G5$!#5<+Q;7O2Q:]f6Q!#^c'!$UN,!&/~$;hO1S;i!#^cF!#^M'!#^+@5IO3S;j!#A>&!#][3!#]>~!#]>=PQ!#YR$5T!&mY+7Q!#\HF!#ZnhV!#=v2!#YNl!s+$v!s+$!#Y>NQ1bf4f2O!'=A$:lO2Q!#Xz&5O2Q!#XCo!#X6:!+Lx$;kO1S;lQ1GQ!s1%mO!#4n&bf<Q;lO2S;n!#X>,Q;nO2f<Q;mQ;l!#X?,~!$]g$!#XBwRf9!#XB,;WfOO3f;Q;_!#XB&;_!#XB6Q1bf3Q9!#6r$Q!#97%o!#XJ-;oO1S;p!#Wc$;q!#XJ4Q:zQ;oQ;p!#44&p!#XE'!#X:';q!#y12RO2S;rQ1aQ:BO1S;s!$Bn-;rO1S;tQ:CO3S;u!#<iB;rQ;t!tL'tO2Q;sQ5;!t#$!#6DI:BQ:B!#=S&B!#XL%<O4Q;u!#<`/;eO1fS!vE&v!#<V/v!#XM0TO2S;wO1S;x!sK-!#wh$;y!#7#%!#BY$z!#6x%;Q!#6G&9Q;8!#6e-8!#6e/9!#ov+;{!#<i,IQ1GQ:HO1S;|O2S;}O2S;~Q!#6t%^Q;cQ!#Wq0Q1b!#nY$;hO1S<0!xs$X!#X%1!#Ww&;mO2Q;<Q!#Us2Q1bf>!|D0!+RJ$<!s'$2!sz$\!#V:3!wG$!#V4m!s+$!#V,/;U!#Cj%U!#V,-XQ;TO2f?Q;TQ8dQ;YQ!#C`J!#CU$!#<G%f9O4!#<H81MQ!#U}&;`!x0+1<Q!#;H$NQ;gQ2qf]!#V-R9_Q24!#U{&<3!sE&!#V+4!#Uv';CQ5L!#qw2<3!#UP-O3O3S<4!$GT8!#Ta$f2Q!#U:/;G!$Ge-!#T}~!#T}6!#Tm$!'&N'5VO3S<5!#T{C!sz@<5!$F]0:hO7S<6!#<gD!#Txh!'C;'<7!#Tx~12Q9e!#Txq!uUA!+h>$!#qe'<8!#UMB2R!sxBQQ4T!$GY+!#Uw%<9!#Uw0!#UhT!s+$!#U`X1b!#~4%<:!#7U,<:Q1<!$<h$O2Q!#Ue&5!#Ue-6f8O3Q!#UV'7!#3/-1b!#UY$S<;!#38$<;!#s2$!#Uh}<<!#Uh/}O2!#Ue-V!#Ue$|Q2qf_O1Q:I!#Ue,Nfzf{!#UefQ;R!xU$ifW!$d&%YO!$xb/!$:V$S<=eQ<=Q!+iu%H!$_`%|!$_`$Q!+if'f!$CM+1\Q6E!s5%O1S<>!$f$+X!$f$-1Q!&q,22wQ1f!$Cc%1f!$C^%1f!x|&6S!$c$$bf0O1O4S<?!%0@%6Z!s8$2O4S<@Q6Xf1!s<$Y!$eY$O4O2!{r$!t[$A!&z|1i00!$~5kE!$Dy/EO1!x/&!$Dy$!#SO$<B!$D|$!s=%!$Dy-<B!$GU8!$GR9!w'%!v{&!$GX&`!x8%:`!x8-;|!$i<$!|N%3f0O2!$j>'<C!w?>!v~$f3!v}-Q6Xf5f3!vy0S<DQ!vtx!vz1L!vz0!+Q,%f!vz'!s/$S<E!vz%f!vz5E!$Hp9<F!$Hp5<F!$Hp><G!$Hp9M!$Hp0<G!$Hp$<H!$Hp$<H!$Hp~!$Hp@0!$Hpw!y[$Hf4f{fq!+<d'e!za:!~^$WO1Q9Y!~^&|!~^@!~$%|!~$4!}x~01D!y|0D!y|%^!y|'!s/$S<I!y|%^!y|5I!}xe_!}x&I!}x/7Q1zQ!}b$!|{~!|{-K!u}0!+]|%e!u}'!s/$S<J!u}%e!u}5J!|{;K!|{7K!|{@L!|{:L!|{2L!|{&M!|{&M!|{~!|{~!|{=!#<369AO5!$zl'2U!s1'f0O2S<!$r'$!${r2Y!%-|'95!'F&+6E!sS8[O1Q8x!}e%p+01A!}h0!%<j,j!{<5f1!~08p+01B!~3~!~36I!{40I!{4%c!{4'!s/$S<O!{4%c!{45O!~3edQ!%<:3!+pa$<PO1S<!&i[-;m!~J~!~J7P!v<0P!v<%j!v<'!s/$S<R!v<%j!v<5R!~J;S!~J7S!~J@T!~J:Q!~J2T!~J&U!~J&U!~J~!~J~!~J>!%0wd!#:l$1aQ:vO1S<V!%0S$p!$>K&!%0V6:v!%0Ve:t!#35+H!%0Y-<W!%0YQ;lO2S<X!|$+:u!%0\'!t'%!%0_Mp!%0_Up+01GQ!%0bT!w&'!%0e8!wH+S<YO!%0h8!sg7!%0k&!sB7!%0n+!t'-ZO!%0q5!tA3!%0q$!s<42Q71!s<54Q73!s<56Q75Q!t<3!%0q,!z0,1!%;s~!%;s7{3EM!'5Q${f1!#;&:\O1Q:F!zs,B!zs0[!'AK'0O2S<!yq$!yh$k!#4S&{Q2h!'AV,2O1S<]!#:#8C!#6i/C!#6i$]!#6i&!%^I$<^!#6i$]!#6i4^!#6i+!'@Z&2!#R`+!s5$O2!#<Q1!zk%!s>$!':m$!#:PI^!}:&6O!#:9,2!}70C!|&,Q1bQ6ff0O2!'Dz0!#Pe<!|Z$!#Pf-!s{5!}#+!#>e:1!#;UvJ!wj0!,/q%d!wj'!'n\$<_!wj%d!wj5_!wj18!wj1!&dZ$<`!wm+I!ue&8!wm%S<a!wp%8!t$/!#<%$aQ34Q<`O!#<&9b!#<&9K!#<&1b!#<&%c!#<&%c!$s=~!$s=C!%[`$!'M&+2S<dQ1[Q!%[V-6S!&_{$!%[4%S<eQ!%[V-6S!&@3%!sE'f!}X&p!}X+!}R$!}H8H!x\0H!x\%b!x\'!s/$S<g!x\%b!x\5g!x\16!x\1!s5$S<h!x\+!#9D&6O1O3S<i!}N'6!}NMcQ!#;XD7O!'OW+Q6Z!'@S%<j!}VP<j!}V8!t2-O3!sK$!}V~!}V7O!wx0O!wx%i!wx'!s/$S<k!wx%i!wx5k!wx1=!wx1!s5$S<l!wx+N!ue&=!wx%mO2S<n!w{%!sR&o!}\1n!}\$!+a~$<p!}_7q!}_:P!}_&S<r!}b'q!}b&s!}b&s!}b~!}bH!#Emh!+ly2!w/$!#@D$tO1S<uQ1GQ!s1%vO2S<wO1S<x!#F?+N!#F?:<w!#F?e<u!#>J+N!%~%d!zd&O1S<yO1S<zO2S<{!}y+<v!}y0N!#FSNv!#FSYM!#FSY!&0q2!#FS0!x0&|!sK2!#FS-!sg3!#FS-!sB3!#FS0!t'&!%Ph2!#FS$!tA2!#FS%!s<3!#FS$!s<3!#FS$!s<3!#FS$!t<2!#FS1N!#FS~!#FS=|3Erl!s3$|f!%[G,6S!z|$!#<2$~!%Ou$=0!y@&o!#F'+1u!#;R1!%j:18{!#5x05!#5x0!s5$!#5u'F!y`&5O!#E<,5!#:l,S=!#:oBb!#cv%tO2S=!#EB,i!{~0!#<$,Q1bQ<h!#:jPh!#:j1<i!s:$!#:Y~!#:Y5N!#:Y/!,%U%h!#:Y&!s/$S=3!#:Y$h!#:Y3=3!w_1<!w_1!%-X$=4!wb+!~D'<!wb%S=5!we%<!t$/=Q3>Q=5Q34Q=!$I3$!#:P4=6!#:P9O!#E10=6!#:M$=7!#:M$=7!#:M~!#:M5S=8!#:P39KQ9Lf0Q6S!#AM$!%WO$=9!#3H&!s='O3S=:!zW0e!zW%<!}[,0Q1GQ<PO1S=;!z\0J!w1&9!#BW1!#^#'!zh/!#9%%!#eu4!tG'f!#974!,FR$=<O1S==!t^2!s@$>!t^0K!t^&:!t^2:!t^5!#g#<!t]'h!u~&uO2S=?!tI/!tm+!,:`$=@O1S=A!tX0!zC-Q1bQ=4!tL7!#:k%!#ghE!~63l!~63m!s:$!~6~!~67U!~60!+0^%o!~6'!s/$S=!#~5%o!~65B!~61C!~61!s5$S=C!~6+T!vq&C!~6'D!~6%C!~65D!~6$C!~6;E!~6:V!~62E!~6&F!~6&F!~6~!~67O!#EOjP!#EO5!,MY$=GO1S=HQ1GQ!s1%IO2S=JO1S=K!#EO+T!#EO:=J!#EOe=H!#EO+T!#EOh!,BM$=LO1S=MO2S=N!}v+=I!}_0T!#EON|!#EOYS!#EOYTO!#EO>!x0&!&Nk2!#EO-!sg3!#EO-!sB3!#EO0!t'&PO!#EO5!tA3!#EO$!s<42Q71!s<54Q73!s<56Q75Q!t<3!#EO1T!#EO~!#EO=}3EMD!s3$}!#d|7!zF'iQ!#LN+S=Q!#LQ:=!#CQ%l!#8a-S=RO5Q!#e=,w!#4K%!#e%1!#S}-<p!#d</!#8c$!#d<+!#8c+!#d:4S=S!#5Z0!#T&'=S!#5K%T!#5K%T!#5K@O3Q!#]P'!#]7$!#\v'|!#\v=!#9?0T!#9?/!,Np%n!#9?&!s/$S=U!#9?$n!#9?4U!#9?0B!#9?0!&kA$=V!#9?'!}D'BO1O3S=WO2S=X!v;%B!#9B4XQ34Q=V!t''!#^%'=V!#^%'!w5%=W!s:$!#]|%O!#]y-S=Y!#9i9U!#9i1Y!wD&Z!wD&Z!wDD!#8phV!#8p5!+9A$=[O1S=\Q1GQ!s1%]O2S=^O1!#8m+!sO$O3S=_!#8p5^!#8pf\!#8p+Z!#ne-=`!#8s]!+bJ$=aO1S=bO2S=c!#8s+]!}q0Z!#8s7S=d!#8v8p+01C!#8y'S=eQ!#8|OY!#8|<S=fQ!#9#>!#uS2!#9#0!x?&gO!#9#<!sg3!#9#-!sB3!#9#0!t'&hO!#9#6!tA2!#9#%!s<3!#9#$!s<3!#9#$!s<3!#9#$!t<2!#9#1Z!#9#CS=i!s?9!s$3!#9&R~3Er!'jx$~f1Q!#W6'{!#W6=!#5j1S!#5j/!,k=%m!#5j&!s/$S=j!#5j$m!#5j4j!#5j0A!#5j0!%vw$=k!#5j'R!z2&A!zp%lO2S=m!#4p$A!#5j4mQ34Q=k!t''!#Xy'=k!#Xy0Q=l!s:$!#Xw6S=n!#5j%S=o!#5m2T!#5m1n!#5m%p!#5m%p!#5m2S=q!#Ra8Q=9Q=:Q2\!#[u%!t-%W!t-'!#p_$!}i%@!tT%f0!tD&!w]8W!w]0!+$>%q!w]'!s/$S=r!w]%q!w]5r!w]1E!w]1!s5$S=s!w]+V!w]&E!w]%tO2S=u!vc%E!w]5u!w]$sO1S=v!t-%9!w`+s!#TF'!w`&t!s:$Y!s:$3S=w!wc'!sY%!w5%x!w5&xO1S=y!w#3i301bpB0130f2Q9og036@!v4$p+01QO2!$FY'~Q3G!vp<V!vp0!+5N%p!vp'!,:1$=z!vp%p!vp5z!vp1D!vp1!s5$S={!vp+U!vp&D!um%|O2S=}!up%D!vp5}!vp${!t''!#zt'={Q!#zt&!vm&|!s:$!#zo'O!#zl-EO!#7q$4q!#=AfX!#=A5!+Yt$=~O1S>0Q1GQ!s1%1O2S>2!#=A-\!#O0:>2!#=>e>0!#=>+\!#O0h!+A}$>3O1S>4!#70'0Q>1!#=8/\!#O,Mp+01E!#O0Y[!#O0Y!'sz2!#=/0!x,%>5O!#=/<!sg3!#=/-!sB3!#=/0!t'&6O!#=/5!tA3!#=/$!s<42Q71!s<54Q73!s<56Q75Q!t<3!#=/1\!#O0~!#O03fqQ!,De8!}#JW!}#&=b!|h$aO1S>7O2S>8!|h/[!uH&!'GKC!&oo$!'GK4uO1Q6I!s;&=Q>8!s;&!}G%!&z5$uO!+U<1u!&z50!t&$!s5$7!s50!+Tm4u!+Tm-!tV'!~23uO1!ul$!~2'[!~2Vv!~2%>!'QE->7!}s0[!}sRD!}sZZ!}sA18Q!+QS/!&v[-!~-3[!~-@!#Jx$>9!~->[!~->[!~-@!t'&:!~-89!~-89!~-89!~-89!~-8:!~-@[!~-~!~-,fhQ4q!}kE=_!}:=k!}:&t!}::t!'D@-k!#=M%1!#R#,t!}F1t!}F%k!}F+t!}F1t!}F1!s5,!&z++l!'+85!}a1t!}aGt!#S,'!#RrLuQ!#RQ3!#R15!#Qu@!#QG$!|I3!'gJ$!#Ms`fE!x]0!#7A7U!#AB5!,Ji$>;O1S><Q1GQ!s1%=O2S>>!#7X-!,s-$3S>?!yG=j!yG&s!yG:s!yG/j!yG0>>!sG&!yG/s!yG%j!yG+s!yG1s!yG1s!yG6k!yGDs!yGGsO1Q><!#8&+Y!#YN->@!$I5'G!uj16SfG!u3$!s;,!yp6t!#8C$=\O2S>A!#8F+=!#8F/!#X7&HO!#wU0HO!#y54!#8Y9B!#Y]+>BQ!zf+!tz&aQ6bfG!#4i,6^Q!+d31GO1O2S>!&X9'!#92:X!tz&!st%>C!#92As!tC/!#921!$Qu2!#920!z}&D!sK2!#92-!sg3!#92-!sB3!#920!t'&E!sK2!#92$!tA2!#92%!s<3!#92$!s<3!#92$!s<3!#92$!t<2!#921Y!#92CS>F!s?9!s$3!#3N0f9Q4q!#3=8T!#3=5!,aR$>GO1S>HQ1GQ!s1%IO2S>J!#3=-!,CU$!#Co=i!#3:%r!#3:9r!#3:-iO2S>KO1S>L!sM&=Q>J!sM&!#3@-r!#3@$i!#3@'r!#3@0r!#3@0r!#3@5j!#3@Cr!#3@FrO1Q>!#wZ,X!$t=36EfF!#3=3F!#3=Ds!#DZ%<O!#DZ,!#wV0!}>-Q1bQ>C!$5#46Ef:!tL4:!tL1!#3D$A!#Dw51!#3A,F!}|/!#3A3!-$&$>M!|[2iQ6bf!#Af/!#3P0W!u8&!t'%>MQ!$-/$!#3P:r!tR/!#3P1X!tI2!#3P0!{8&!'IW:!sg7!#3P-!sB3!#3P0!t'&!'I`7>!'I`7>!'I`7>!'I`7>!'I`7>!'I`<!}O,!sH$!sE%!+nM'!v}%2!s$]!#3`$Q=xQ9~!t+$!#3P&S!#3P5!,l/$>PO1S>QQ1GQ!s1%RO2S>SO1S>T!#3S+W!#3SBh!#3S%q!#3S9q!#3S-hO2S>UO1S>VO3S>W!sP$=Q>S!#c''S>XQ!#3Y'q!#3Y$h!#3Y'qO1O4S>Y!s^$5!tE+S>Z!s8$7!s8-[!s8$!#3b+i!+~r4>\!sJ$!#3e,q!#3e-S>!#=a&!#3h3qO1Q>Q!#3h+W!#3h6EO2O3S>^!z<-S!'YW$<O3S>_!t'6!#3n&r!#3n%HO!#3n,R!#3n/!}\-Q1bQ>M!#3n79!tR%!#3?-S!'e`%O3S>a!s>&!#h-&=yO3S>b!s<&!+~+,!#e9$>cO1S>dO!+~0->e!t&,1JQ!sD$!#g_%3S>!#HK'^Q6d!sC%=vO3S>g!t`-h!s\+!#fj$>h!sC'1Q1H!s\&wO3S>i!su'lQ16!tb$!x`'3S>!#AO&6nQ6o!sC%!#44$!,s{$>k!tA-pQ6qQ!uE%lO1!#4D/!|+&mO1S>nO3S>o!s^-u!s~&u!s~-p!sF-v!sF&v!sF-q!sF-wQ6x!tF&rO1!#4_/!tF&sO1S>tO3S>u!s^-|Q!tv%|Q!tg%!vb$w!sG-~!sG&~!sG&xO3S>y!sG,71!sG%71!sG&zO3S>{!sG-3!sG&3!sG&|O3S>}!sG-5Q!u&$75Q!ts%~O3S?0!sG-7!wq%!#5I-!#3E$1S?1O3S?!%S?&79!vE&!#l<$3S?3O2S?4O2S?5O2S?6O2S?7O2S?8O2S?9O2S?:O2S?;O2S?<O2S?=O2S?>O2S??O2S?@O2S?AO2S?BO2S?CO2S?DO2S?EO2S?FO2S?GO2S?HO2S?IO2S?JO2S?KO2S?LO2S?MO2S?NO2S?OO2fdQ9~Q>WQ?Of`!s1$XQ?Nf\!s1$YQ?MfX!s1$ZQ?LfT!s1$[Q?Kfm!s1$\Q?JfS!s1$]Q?IfL!s1$^Q?HfD!s1$_Q?Gf=!s1$`Q?Ff8!s1$aQ?Ef1!s1$bQ?Df0!s1$eQ?CQ2UQ6!$m;-9~Q>fQ?!%Xw&!#q_'9~Q>gQ?A!sW&=v!s:&hQ?@!sR,9!sR+iQ?!%oK$!|o$!s:%jQ?>!sf$l!|j'!s>%kQ?=!s>$n!|e-!sA%oQ?<!t,&>n!s:&pQ?;!tA'u!sU1qQ?:!sA'v!sA1uQ?9!sp't!s:&wQ?8!s:'!uG'yQ?7!s:'x!s:&{Q?!&Vr&>z!s:&}Q?5!s:'|!s:%?0Q?4!s:'~!s:&2Q?3!s:&?1O!,zt&!#st&O4!s$gpB212g!s+$~!%Xz&!&f\'!#=L$[Q<~!&];$?PQ!#}$39oO1Q=oQ!#yA5!'19e>?!#q'5>!#q'f<Q1tQ>@!#psL!#T@D!#e`A!#Sq-!#eOFXQ!#pDB!#OIX!#aX2!s-&LO2g037US?Q!um$!/C\&=HO1S?RfeO3S?S!uo&2ifoQ!$Cf+S?TQ=I!v0,!$JT,Q1bQ=!#K6/f6f~fe!#C$%nO1O1faO3!%v&$g0396S?U!#By%eO2S?VQ?RO!%e{$!#=g$GQ=LO1S?W!--&'!t#$]!%vm%=K!sR,!sJ$Q?Uf0!uA$M!|G$!sW,!'[J%2Q=I!sN%Q=K!t<$S?XO1S?Y!#G='=I!%dy%4[!s/&=JO2S?Z!s4'HO2S?[O2O2S?\!'[@%!%Uo$8!%WY$!%h#,!s9,Q12g039MS?]Q9G!#C4%!&fK&?^Q=IQ=I!~W&=IO2Q?YQ?\!,jn&!%Vw&!,jk&!t/,!s1-!#3]&!vJ&2!t''_Q?XQ?\Q!'ZM839kQ!'ZM+!s=$!uv'!-1~%!so%!'14%g03:K!v[$Z!%jrI=JQ=J!uP'JO2O<S?`Q?RQ?[!shKHQ=H!sh'HO2O<OBO<O<!%mb+?VQ=KO!%mP,?VO1S?aQ?ZO3S?b!%fYB?VQ?a!#7$&aO2Q=KQ5;Q=JO1Q?`O<fOO4S?cQ?b!%lH+fO2S?dO1S?eQ!%lH'?!$}`$?f!%|I&!#Lg,!-7s$?gO1S?h!%|V1?!,yL'!wD&?hO2S?iQ?!,yX-?!,yX$!{Y'iQ!%|V1>QO!x/%!tJ$>!zv$j!t60>J!t62!sK%kQ>J!t6->J!t60k!t6+S?l!s^'>O2S?m!t<,4[!/H3$S?n!uR3n!uR3nO2S?oQ?n!uR/n!tB0o!uR3!zM$!s7%12!%~BA!'2o'!'2x5GQ:cO!-3T8;B!&]d521O!&]V3!'3n-!&#&+!&#T;_Q5K!si3!tq/!%kQ1!s$'Q1!-WH<!%k\%3Q5PO4!'3K-f!%l,85Q9bO4!'4'-!%kzr!%f2@OQ4TQ!-0]$!/Qc+!-vO$?p!'3y,!s9&qO3S?r!%hp'!&??D!sS+!%llY?r!%ll0!tAF!&`I,!&`Fr!&+[B?p!%of+5TQ2MO3S?s!uxbs!uxN!tO&!ux}!%r`B?qQ5Y!&F>+!-6`ZT!-6`0?tQ:hO!-6Eh!&s}+?u!%oY+dO8!&/vq!&/m?!#7$%4[!-43%?v!#6`&f1Q?v!#6}-v!#6}$5!&-S$!%oH04Q1bf3f!}Q$w!s[/w!#7Z,!-e?$3!se-!'wF$2f6f!&qL,!-ef%!%o1$Q!&FH,3O2Q:oQ;N!%o:c!&1S/f!&bj&5!#\d$?x!#;Q&!&ub%!&%l$>4Q1GQ>3O1S?yO2O2f5f3Q>4f1Q?yf2f4f6p+01Sp+01TO=!%oM$i314z260pB2131i324H!s4'!&$n$!&1#D?VfOO6!#?9$Q?SO2g03;2!s3$RfeO3O6Q!#?^$?eQ!#?<+bQ?hQ1GQ?g!#6-$!-,T2?!-,T2?zO2S?{Q?!';g-?!-,T/?!-,T3>SO2S?|!yg&!&\pT!{_-!#8lE!|?-}!|-C!ta$!yQ,0O2S?~!ur%!zd$@!yC0f0Q>=p+0!&]7$!'<18!wW%!s~$!&JN+?W!v+$!&JN'gQ1b!'=J$1aQ?hO1S@1O1S@2O2S@!vv$!vk'!#fL$bf2Q>QO2S@4!%>D$!u4$H!#KT+!su$?hO2S@5Q@3O3S@!}&&Q@!%yM$Q?iO2S@7!#K/I?^Q@5Q@!#Vt&@5O2Q@3Q@7Q8hQ!#3$1!tN$!#Jk:!s1-!&HD$!#W<%g03!&Mm%2g03<6!ts$!#O[$!#JG0f1f1Q:QQ@2Q?i!#L6N?_Q@1!sZ'!#J;D?hQ?h!#I1&h!-7w%B!#J;-!#H}$gO2S@8!x#$zO1S@9O3S@:!w3&43Q@8O1S@;Q?{O3S@<!#JPB@8Q@!#\P&@;O2S@=Q@9Q5;!t,$!u2KzQ?z!u2'zO2O<S@>O<fQO4Q@<Q8iQ>UO1S@?!#K#%>VO2S@@!#IV&H!~T2!s7$!~T/>HO2S@AQ>H!#IS-H!~T/@A!~T4!sC$!#IM&=^!t32!s7$!t3/=^O2S@BQ=^!t3-=^!t30B!t348!|<&!&I>+>1!sV+1bf8!#7F%bf8f3O2O3!&IV9!,Hi&!'V56!+&R,!#G4%:f1Q9a!#Fyr5[!&0@F!&/&'!#@;Y2I!#C#0!-9[j!&0`,!&0FB!&63+MQ9e!-9[1!-9Yvf4Q9E!yk'f!%9=%@C!'Nb$Q!+,Y'3!zQ,g!#@9$5O2!+,^N!#>u-!&I>/!#Tm,!+~6$@DO1S@!tb$GQ@DO1f7Q@Ef<f8p!$Z9&XO9!#9\&!&Hhm@6!'Nc%@!#4D'!#wS+3!#wS%Q1jfif0O!-h/&HfXQ@4!#5a+>UQ>!'c8+>VQ?|O3S@F!#5DB>UQ>V!#i+&VO2Q>TQ5;Q>!'c$L>SQ>!'c$&>!'c$&RO4Q@FQ8iQ>KO!&G'&>LO!#Wh'>!#582>!#@=+mQ>>!#5,->!#@[/m!#3x+@BQ!#3p%!&[}%>!&5~3Q>0O2S@GO2Q1NQ@GQ2qfvO!&B9$!&[}/!x|+^!#3~=!s%%!&AG:!s+%!#TF%6Q;E!#To9!'b@$!s1$9b!&p</@HO!&Ai~!&Ai7!#OX$!&A[-!&@jF!sy@:fQ5YQ?p!#Q$'!#4VA!&@g~!&@g+!'7A'!sr+!&>Y2!#NuY!&>Y/Q<<f0Q!#KR'!$/I1!,Rh$@IO1S@JQ1GQ!s1%K!zN&!$-O'qO2O1Q@KQ2qfzO1Q@Jf;!&Uz%2fip+01V!#u7$?!#4?S!&<W7!#FP$!#F}$>Q!{f%!-Y6-j!#mc%@1fgO!#P>$@Lg03<Z!s9$!&|K$@:Q!#B=J!#B2$?{Q!#AL-@?Q@@Q?jQ?l!~E$!~%$!&MB&=]O2Q:Df!t%$!#Kx=!'I1$!&Ck<Q:Nf0f8f2!#JP&!vGP4O6!#7G+p!#HT%LO3ei332HjpB0133i341!s1%4Q47Q?TQ1jQ?S!$34$=IO4ef5O<!sn&!%$y$!#Qx$@MQ9xQ9y!%Dm$!+p,$f3O3S@N!$2m+!s@+O3O1S@Of0f2O!,PX$!#xM%i353HorpB2135!#I2%!#x\%n0113001!#x/$!#fV$!sa,30!sR-}!s+$af0O!%O[$!#vP5gQ!$hE&=@O1S@!/nH1=<O1S@Q!#vg/LQ!#s]$;O!$L%0;O!$L%42K!tA$O!%1Q&u!,cX$!++Egp+01O!$9z5!0#J$@RO1S@S!}W$!s1$TO2S@UO!$FL,!/,9&!#zz3@U!#zze@S!$7k+S!$m#\=!$7O-@T!wP0!%1D&!%<oG{!$apY!${e&!$leR!,m72!$C#0!wk&!+ZU:!sg7!$C#-!sB3!$C#0!t'&!+Z^7@!+Z^7@!+Z^7@!+Z^7@!+Z^7@!+Z^<!z&,1!%<o~!%<o/g03>2S@XQ1wQ!%<>'=R!#T#2_O2S@YQ<xO!#wF,@YO1S@!#|B&<wO2S@[O3S@\!#8hCYQ@Z!#T#&ZO2Q<xQ5;Q<w!#EaK<wQ<w!sh&<w!#Ea%IO4Q@\!#x++`O2S@]O!&ep,@!%{A$!+%c3p!%jC$O1S@^O1S@_!~n$!&B2$@`!#F?1!s7$!u|%!uq%@!t7$aQ@`!#FJ,@`!#SD/a!#SD2!tL2!/}\$@bO1S@c!tL$!s1$dO2S@eO!#Ef&!#`N_:K!#_yF?~!'^$1f0Q@Tp+01I!#_`BfAf1O8!#9}/}!%N1$i01!%N1$001f0f4!sp&}!s+$i!s+$|!#:p$!sb-|Q!$41'o!$4121Q!%Z/5!#8}kI!#8}%@PQ=AO2S@f!#8^-M!#8^;f!#8^fP!#8^+M!#8^W!%Y@,!%Y%9!#8WGu!#8WYL!#8WYM!#8W?!%[N$@!%<G>M!#8W=M!#8W?!t'&!%<G7@!%<G7@!%<G7@!%<G7@!%<G7@!%<G@M!#8W~!#8W5Q?QQ1oQ!0W8':tO1S@ifYO3S@jQ1tQ!&$C$Q:tQ<Wf6fsfY!$7|%bO1O1fU!$7|,?LS@kQ@!#7-&YO2S@lO!$7|,;l!$7t8<V!sJ2Q@kQ1aQ;l!#m8$O!$7t5:t!sN&@iQ<VO2S@mO1S@n!#:I':tg03?cS@o!#6y%:tO2S@p!s4'vO2S@qO2S@r!#khL:tQ:!&y^&!sv%sQ@nQ@r!#jERmQ@r!$7=:@@Q!$7='@og03@`Q@iQ@p!&ziJ!ts$@sO<Q<VQ@q!s]KvQ:v!uR'v!#iI$t!$6m2@lQ<VO!#>M-lO1S@uQ@qO3S@v!#>BClQ@u!#>B&uO2Q<VQ5;Q:vO1Q@tO<fCO4S@wQ@v!#=g+ZO2S@xO1S@y!#=j,x!#==$z!#=m+<QQ=;O2S@{O2S@|!#=T0{!#=T2!sK$}Q@{!#=T-{!#=T/}!#=T'S@~!#=W+<2Q=>!s<$A0Q!#k5+=O2SA1!#k80=!tD2!sK%2Q==!#k8-=!tD/A2!tD,A3!t|'PO2SA4!y6%AC!0W{%!t9'!0X2&!u+%o!$74%A5f0!#}S,2f0!t2,5f2!#_I&o!$6[$!$6YD!$6'5_!'P,+!$6'/SA6!s[&!s/+!'n&4!sm+5BQ24!$5|2!'73+!'nc4H!$7S+2!$7H=!$7+,23O3SA7!'Qr5!$6uS9b!$6u:!$6o'!#a<'!$6s/O!$6u~!$6u2?pQ4T!#^P-!$5+D!#`]'!#oLY:fQ2G!#aK-!tAE!'p[,!$6G~!$6G=M!#r8aM!#r80!+F=H!u@Q:h!#ecF!#r<'5TO3SA8!uNaA8!$8aM!tO&!$8aN!+FzE!0gy+5c!#fDg!$6;Pf4!#tJ+f1!$4u/3f4!s@-3O!$5O-!&~X'f1!sX'@C!&~F%!sH%!%~g%!#Z`$!+>|$A9!#8\,A9!#8\$?x!s[%iQ8q!$5qw!#;^$eO2!&~5+@cO2f3f5Q@df1Q@c!$5T+Gp+01H!$5T&pB2131p!$5DN@lfC!$5D'@jO2g03Ae!s3$ifYO3O6Q!#>5$@yQ@zQ@|Q@~QA!we'!'izU!yV,!$3[L!&SZ$A:Q!$3L3@Pp+01DO!$3LP;lO!$3L/[f1O!z#%!#9$$ifef2!$2~-fK!#k0$1!#Y|,[O2SA;Q1aQ@{O1SA<O3SA=!#B`+A;O1SA>Q@}O3SA?!#B`BA;QA>!#B`%A>O2SA@QA<Q5;!t,$!#DZI@{Q@{!#CM&{O2O<SAAO<fEO4QA?!#CA+\O2SABO1SAC!#CA+A!%mO$AD!#CA+==Q@QO2SAE!#Yl1!s7$!#Ax-AEO2SAFQAE!|B/E!#Ax/F!#Yl2@f!w=&!#n,+<uO!#yP/!&I&&O2f4!$-W%8!{v$!#xt;!'ik>@H!#x]06Q;F!#xH~!#xH8!#7?$!'hz-!'h[c!'<-$!#vh4!sr:!'h'~!'h',!'j;'!sr+!'ft3!#xHf;P!#xH-@U!#wy0d!#wy$TQ@SQ!%gx$f:!#wy'\p+01Ip+01J!#wylj!#Tg+<QO1SAGf[!#wc$g03BGQAGf[f1Q4|Q1MQ!00D&43QAGO1SAHO2SAI!{l%!sC'!#fS%!}A$JO2SAK!sr$C`Q4KQAI!s+$Kg03D!s1$4KQ2Up-0Q4KO2!#SK/N!#RY/N!s=&?]!t4$!#U%$!sC$!$d5%!$>p&AHQAJ!#SQQAG!sZ'!#gfEQQ<Q!#gf&Q!/Oi&O6Q8dQA=Q!#6;J!#60$@}Q!#5J-ACQADQA1QA3QA!si$!#54$<w!#5%1!s7$!#Nj%[Q<!$Ml-<!$Ml-Q@[!#gd5<zQ1GQ<y!#4Z$!tx$!$<7+@_!#5'%GQ1N!$<,%2f6!#4q6!#Mi3!#M45!#56'!/O{s[!~4G!$U:E?t!$;SI!#47O!#3C&!'D<W!$:vD!#Dh&!/sI,f!,>:%!$:|$:]!#;s$f!s3$nQ:o!#:X%:pO!+b~^!$;,+!#4s+SO2!#4b$f5f:!'Bo$!#4Y,;!#4Y$!$:[\O4!'C%$33p!$%f'!#b1%1jQ@!%Nm%:t!$%j&!$%X&Q@NQ!$%1/!#m?'!$%&3|!$%&;!sZ$!$%&/{!s+$b!$%&6oQ!,?o$Q96!#kQ+@!#kQ0!$$?2i!$$?qC!#n@%<0Q;iO2SAL!#n@-G!#n@:AL!#n@e<!%my,G!#n@X!$#q+!&S39!#n@Go!#n@Y!&UQ&!#n@RGO!#n@>!'m\$A!#m`2!#n@-!sg3!#n@-!sB3!#n@0!t'&!%Dw2}Q6|Q!tA3!#n@$!s<42Q71!s<54Q73!s<56Q75Q!t<3!#n@1G!#n@~!#n@6@X!&{=3<[!#Lr+;0Q1aQ;aO1SAOO!#hG&;1Q;bO3SAP!'fXC0Q;!+VY%Q;1O2QAOQ5;!sw$!'uvJaQ;!$xp&;a!$#[%=O4QAPQ;xQ;yQ;zQ;{Q!'dW%!#Qca!#}EHA:!#}E4<0f}!#QVBf6!#}B3{!#}B7!#6A&{!s+$!#}B$gi364HlbDpB2136i374HlbL!s4$!,S_$!+r]%!t+-q!#7C3!$_p&!sR$30i386!+to$!s6$8i396Hbnd1!ud$39i3:4HwfS!s4$:!#GN110!-c}1i3;5Hwin'!sU$;!sUE<4Htot!sT$<!sTE=5Hhave!sU$=!sU+1!sU;>4Hrdl!sT$>!sT'1!sT:!s+$I!sz7!&Q1$!sF$!-f,P!{y%!-xr0yO1fUfTQ4xQ4z!&c,%^g03DoSAQ!%'|&O!#:~&A!&5^&mQ!1'Y72O1!&+{$2!#Ee%2r!s1%f!%0R%!//4/7Hf!//41YQ!//4$6G!/-y07O1Q!/Ns%3SA!,CJ$!/vi2!s=$!/Q{7!-]=?AQf7!+~V%!-]?4!,D?h^Q1aQ8!tx&16!#{p$O3SAS!,r#5!,Nzf7s!#=Q$fb!$>H\8!'/~-8!,Nl,b!#=RNK!,CmVa!#=OU!vs$!#=L8!-]#%A!&SM2!,Cm'!sa3!,Cm'!s?3!,Cm,!sz&UO!#=@6!t82!#=@%!s<3!#=@$!s<3!#=@$!s<3!#=@$!t<2!,Cm-b!#==~!#==6!{u913!0Ga67O!0P=64HfK!sbFq!0NbIASQ!0Ms,!-yf$!sG01`f`!$I71fd!x5%VO1Q1GQAV!#3`%!}^%d!vp&4pO3f9Q7}O1!/`Y+7|Q1<!sS$7}!#4s,!~I$AO1SAWfb!sQ&8A!sQ$SAXO1SA!,t?2f!#4e,SAZ!#4h$!+&2%AYQAWO2SA[!t/1CO1SA\fc!t/'C!t/&]!#5l016!-@+$!t++^!t+&1=!#dl&X!#VJ'8AO2O2Q!sJ'SA_g03FOSA`QA[QAZ!s[$;Q!u;%aQ5;!u^&bO2QAZ!+'K8AYQA!,tFJAXQAX!#hV&XO2O<QAWQAb!seJ8AQ8A!se&!uA$<O<Q?]QAZO1O6f0O4QA_!#Yy%8C!#Yy1!s7$!|c%!v'&CO2SAcQ8C!#Z+,!w,&!sO&Ac!$Bj=f!1'a$A!0'z%A!%=b$AeO2SAfQ1!0'},8!'r9$SAg!#i`2g!tb2AgO2SAhQAg!#i`-g!tb0h!tb3!/DI$8>Q1GQ8!'2/$Ai!zx%!#W0,!#Ex2!0wm-!#Z6?QQ5Y!%73&QQ2O!,sG,!#e:D!tN'!u1$3yQ4[Q3y!tj%3!#W^-f!,r9,l!vv%jO1Q1FQAjO1!#Fa/!#V~5i3?4HNB!%&j$?!t<&8AQAX!$9a%2QA]Q!zw%1!$Wd%aQAeO1SAk!~8/8;fe!+zf&!|s'8<!#?W1!,:x%8C!/'U$9QA\QA\!sm/AkfdQAk!}^2!yF$O5SAl!}a&m!}a&2\Q1_QAlQ1_!sj%f0!%i:<9f5O4O2SAn!#5_%if3Q4bf0Q4|!t[$kQAkO2SAo!yR$fQAfO2SAp!}t:kQAf!}tKeQAe!}t'e!#r_$q!sh&Aq!$8@$Ao!vk28;!vg5SAr!up&ApQ!s2'SAsQA`QAoQAm!#46&!wg$tQAtO2QAm!u8=tQ!tW&t!tW%?]QAm!~r,s!~r':!~r3:!~r3:O2SAuQ8!'}0-!}u&!}6'u!}63AiO!|s;!#Om-!$,&EM!|hH!t:$=f0f0O2!#Op&f1!#^r%!#Om33?O4O!/41%1_Q4b!yq=8f4!%o{%!zP%4b!zP$\Q1!0,j-!#PJ&00!#L</jg03G9SAvQAn!/4V%Q7VQ4H!#|N$w!t`$Pi3@3Hrd!tg$@!s9$!s2$!+6I%dpB0!s>$0!0@b40!#M-1!0@b8!sL-!#?k%!#MVAi3A2m!#PI$A!s8$L!sx%Q6!/4k93GUSAxf!&~-$!#MK&?Q3CQ6!-YP$!/GCHAx!/%q;7VQ!/=rBAx!/=rUAx!%d|%!/=r@Ax!-sC%7^O3Q!/=-;Ax!'1;%7`O3Q7aQ!/<=EAxf?O1!yW012J!yW'!t#,!-fD$!/<%/!s<%!/<%,!sr%f6!#80$2^f7Q7ef2QAx!/;p/!yn$k!t/$!/;d3!s+$!/;]~!/;]81!#TP3lO1fQfPQ4k!0sS,!#Ro%SO1O3!#Td,I5SAyO2SAz!z<+=!/NTHAz!xh,SA!#j5$_SA|!#RckZQ!-}P$!-}?%1!#i-67!'F\f6V!#R[%^!#R[\7K!#Lz'0Q7!&xl+!/XA'!#R[GG!#R[V]Q!#R[U^O!#R[;!/|C$A!'E-2!#R['!sa3!#R['!s?3!#R[,!sz&!,zk2!#R[$!'E&2!#R[$!s<3!#R[$!s<3!#R[$!s<3!#R[$!t<2!#R[-^!#R[~!#R[92^QA|!#6Q'A!%yw'!|^,!#5y:Az!#5mOy!#5i;Az!#5]1y!#5Y-y!#5U5y!#5Q~!#5QW!/gr%10511!/lE'1!/lE%112F0!}x%E!#5t9iO1fOfNQ4\Q4]!#w8$2!zx&!}:$;!#5UH!s]&!#5Z,B!u]%_SB1!#5ZkXQ7m!#5Z%!&f];!/?I$!#a7b!-jh&!&fZX!0C},6!'D6+f!&f9Nf!&f6Vf!&f3Vf!&f0<!0F&%B2!#5S:!&f&:f!&f#<!sz'3!#5S6!t83!#5S$!s<42Q71!s<54Q73!s<56Q75Q!t<3!#5S-\!#5S~!#5S<B1!#5S'B!{L+!|\2!#5X:!sF+!#5]%2\!sA4!#5b/!#K#EQAv!#5c&4HQ!#Jp&!sB$!#4~<0!#4~u!#v;0J01f0f6f5f4f3f2!%56%!261$!#vC$c!#LW,e!s+$!28F$g!s+5i3B3RESpB213Bi3C5Htot!#W~$Ci3D5HaccDpB013Di3E!s5$L!s5$Ei3F4Heo!&xR$Fi3G5Hrea!#Mh$Gi3H4HV!/[O$3Hi3I3Hbr!s3$Ii3J5Hbits!s5$Ji3K4Hnb!sm%Ki3L2HT!s2$Li3M3Hn!s?%Mi3N3Hc!sZ%Ni3O4Hnd1!s4$Oi3P6Hnl257!s6$Pi3Q3Hhv!s3$Qi3R4HalB!s4$Ri3S4Hwf!s4%Si3T3Hf!tr%Ti3U2!t~&Ui3V3nb!x2$3Vi3W1!t`%Wi3X3c!2Id$3Xi3Y2q!sp%YpB012Jo").
Qed.

Set Printing Width 2000.
