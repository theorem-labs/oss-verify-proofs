(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItDefs.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItTable.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItProof.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InffastSafe.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateCtx.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflate_runA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateArmLib.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateOkb.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateA_LENLENS1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateA_CODELENS1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateA_CODELENS11.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateArms.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeT.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeA1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeA3.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeA5.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeR.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateSafeA6.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateSafeF3.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateSafeOK.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateSafeOK2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeTY.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateSafeTY2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateSafeS3.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeT1spec.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeIT.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefInflateSafeOK3 () := KReplay.lz_vm "#$QGC;9OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW1ZARefInflateSafeOK39Codelens2>c!s0&_factsI47Corelib4Init5Logic3and00C9!tkq1Z@!tf1A52CLC56Stdlib6ZArith6BinInt1Z2lt!tPu<!tM'tate7is_have!tQ<3add!tR~!tR'nlen!t5~tate8is_ndistI!t6~ate4ares00!yl29Datatypes4unit!yqw;!tT&Arms!{I,whileK!t[;3nat02!sEA1K!vO~ate2iw01I!t2~!t2&0!~G82or!s@;eq!s@/7Numbers7BinNums1Z!x3w!|$4mode!t5~tate3BAD!wF~tate5icall!vO~!vO'r_bitsK!w|?2!sD=8positive!sKI3!#8n~eSafeTY3ATY!z]84True!#3n>bool00C:!#<NwE!tv,A_CODELENS1<!#3}'okbK!thA1!v[u?!v[1D4CORE!t5~!t5'REGS!#:\~ate8!w&'!uE~!uE&6common!t7~!t7&5cnee!#?D~!#?D$r_hold!#BC=e!~JG1!#3Z?!{3v6ZIface7arr_ge!#D7~!#D7&lens!|<~!|<'cpok!#?9~ate8codetype!w_w!#E+3codes!t6~tate:!wf%c!#>L~!#>L$!t8&bit!uJ~!uJ$6ir_out!|I~rr_!#Jw~!#Jw$9ic_outbuf!z&~!z&'w!w^~!w^/putC!#=V;andb!#P@<leb!#?[~!#?[37clw_chk!t`=eq!t`~!t`6:cl_post_okC!#CA68eq_ind_r!#HD~ate=i!s3%_state00!#I[~ate5iregs00K!#Md:1!#F';6option!#J?v5ZProg3blk!|E~!w4%s_window_blkK!uaC2!#34~!#34&size!zA83no!#?9~!#5n$!v-'!#80{5shl3!vg~!vg,have!t6~!t6+nex!#Cq~!#Cq&wrap!t5~!t5+ork!t5~!t5'sane!{3~!{3'length!#9]<pow!#;?~!#;?4lens15b!uqu;ItableModel7it_safe!#I%~!#I%/2!#Wy<pro!#k\w!#3U%3arr!t'u8Inftrees!#<}'!v{$!yAzD!yA/LEN!#?w$l!#?w+!#By~!#By5_tab1!yR~!yR13!#3t~!#3t%!#7Ix!#S,1RB!yC0_TBLg!#_7<list01I4!#4H%9micromega:ZM!s1';!#4]$!t{$!#am>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!t<<4kind01!t\F5!sJF4K!u$L!tA77EnvRing5PExpr!sI8!st13Op203!spE!#qs<!#so$1!v]<8B!u#&C!yN@CZ!sT$Checker_sound!sXA=!sX0C!yB<4f!x,?!wA,3!{_B2K!t]@!{_02!w?D5Psatz06!sOK!sxL4!x;>3Pol!#bAA3!u\N1!}u@3!sD@!zYJ5!zYE3!spI!#djvItDefs2NC!t&|9lens_list!#<@y!$+X26<NC_!tC,!uNt7ItTable5ty_o!#I+~tate;ENOUGH_!#o8x@!#BP&Coverage7it_room!#=M~!#iT%TBLg!#JA<su!#H|u!#y&3C!#>z0typed!#U\75proj2!t`~!t`'4ty16!t6~!t6-32!ua=1!}bz!$8|4!#CE1fail!y+<8eqb_spec!#Bs;7reflec!$2Uw!{$2T8pow2_pos!t~<>pow_pos_nonne!{T=:pow!sJ'!#3U~te<!#3U%DISTS!xR~!xR1@!#Ml+_intro!v$<6eq_d!xN46Specif7sum!$'2$!#ABE7!$+:75False!sg8!#=&17!#?J=N0!~i~!~i&IT=!#VN%!vQ&!ws~!ws0=!#X{%!tE&!zN~!#[t$et!#^<~!#^<&<!t7$!#wU~!#wU+!uK%!#c#~!#c#%!uK+!#{4~!#{4+et!#}X$!#WK~ate7codeptr!#I]-!#L=2!~e$2!{z~!{z1:!#v8%_!$Jb=6leb_l!$?%~tate3w_s!t1~!t1&c!t1~!t1&r".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Strategy 100 [inflate_table lenlens_while1 lenlens_while2 ll2 codelens_while codelens_body NEEDBITS_k DECODE_k].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma ll_post_ok_intro : forall tbl next lenbits work,
  arr_len tbl = 1444 -> arr_len work = 288 -> 0 <= next <= 1444 -> 0 <= lenbits < 2 ^ 32 ->
  ty32 tbl -> ty16 work -> ll_post_ok tbl next lenbits work = true.
Proof.
  intros tbl next lenbits work L1 L2 Hn Hb T1 T2. unfold ll_post_ok.
  rewrite L1, L2, !Z.eqb_refl. rewrite (proj2 (Z.leb_le 0 next)) by lia. rewrite (proj2 (Z.leb_le next 1444)) by lia.
  rewrite (proj2 (Z.leb_le 0 lenbits)) by lia. rewrite (proj2 (Z.ltb_lt lenbits (2 ^ 32))) by lia. cbn [andb].
  rewrite (proj2 (forallb_forall _ _)).
  2:{ intros k _. cbv beta. pose proof (T1 (Z.of_nat k)) as X. rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity. }
  rewrite (proj2 (forallb_forall _ _)).
  2:{ intros k _. cbv beta. pose proof (T2 (Z.of_nat k)) as X. rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity. }
  reflexivity.
Qed.

Lemma lens15b_intro : forall lens lo hi, (forall i, lo <= i < hi -> arr_get lens i <= 15) -> lens15b lens lo hi = true.
Proof.
  intros lens lo hi H. unfold lens15b. apply (proj2 (forallb_forall _ _)). intros k _. cbv beta zeta.
  destruct (Z.ltb_spec (Z.of_nat k) lo); [reflexivity|]. destruct (Z.leb_spec hi (Z.of_nat k)); [reflexivity|]. cbn [orb].
  apply Z.leb_le. apply H. lia.
Qed.

(* [comment removed for export] *)
Lemma inflate_table_fail : forall ty lens lens_ofs codes tbl table bits work,
  let '(ret, tbl', toff, bits', work') := inflate_table ty lens lens_ofs codes tbl table bits work in
  ret <> 0 -> toff = table /\ bits' = bits.
Proof.
  intros ty lens lens_ofs codes tbl table bits work. unfold inflate_table. cbv zeta.
  destruct (it_find_max _ =? 0); [intros X; exfalso; exact (X eq_refl)|].
  destruct (it_left_check _) as [lft|]; [|intros _; split; reflexivity].
  destruct ((0 <? lft) && _); [intros _; split; reflexivity|].
  destruct (it_sort lens lens_ofs codes _) as [offs' work1].
  destruct (it_not_enough _ _); [intros _; split; reflexivity|].
  destruct (it_loop _ _ _) as [st'|st']; [intros X; exfalso; exact (X eq_refl) | intros _; split; reflexivity].
Qed.

(* [comment removed for export] *)
Lemma decode_okb_one : forall two ty s c r p root used,
  TBLg ty (code_at s p) root used -> used <= ctab_size p -> REGS c r ->
  (forall op, two op = false) ->
  decode_okb two s c r p root = true.
Proof.
  intros two ty s c r p root used HT HU HR Htwo.
  pose proof (T_root _ _ _ _ HT) as R15. pose proof (T_used _ _ _ _ HT) as RU.
  pose proof HR as (_ & _ & _ & _ & _ & _ & [Bb Bh] & _).
  unfold decode_okb. cbv zeta.
  rewrite (proj2 (Z.leb_le 0 root)) by lia. rewrite (proj2 (Z.leb_le root 15)) by lia. cbn [andb].
  assert (I1 : forall h, 0 <= h -> 0 <= dec_idx1 root h < ctab_size p).
  { intros h Hh. unfold dec_idx1. pose proof (BITSv_range h root Hh ltac:(lia)). lia. }
  assert (N1 : forall h, 0 <= h -> 1 <= code_bits (code_at s p (dec_idx1 root h)) <= 15).
  { intros h Hh. unfold dec_idx1. pose proof (BITSv_range h root Hh ltac:(lia)).
    exact (proj1 (root_cell _ _ _ _ HT (BITSv h root) ltac:(lia))). }
  destruct (dchk_ok c 8 (dec_idx1 root) code_bits (ctab_size p) (code_at s p) r HR I1 N1 ltac:(cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia))
    as (r1 & E1 & HR1). rewrite E1.
  rewrite Htwo. rewrite Bool.andb_false_r. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma ll2_eq : forall k s c r s2,
  lenlens_while2 k (mkW s c r) = ARun tt (mkW s2 c r) -> ll2 k s = s2.
Proof.
  intros k s c r s2 E. rewrite lenlens_while2_run in E.
  apply (f_equal (fun x => match x with ARun _ w => w_s w | _ => s end)) in E. cbn [w_s] in E. exact E.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Lenlens.
  Variable s : inflate_state.
Variable c : icall.
Variable r : iregs.
  Hypothesis HW : WINV (mkW s c r).
  Hypothesis HA : ATY s.
  Hypothesis E : is_mode s = LENLENS.

  (* [comment removed for export] *)
  Lemma lenlens_facts :
    is_ncode s <= 19 /\
    match lenlens_while1 19 (mkW s c r) with
    | ARun _ (mkW s1 c1 r1) =>
        c1 = c /\
        exists lens19,
          ll2 19 s1 = iset_have (iset_lens s1 lens19) 19 /\ arr_len lens19 = 320
          /\ (forall i, 0 <= i < 19 -> 0 <= arr_get lens19 i <= 7) /\ ty16 lens19
          /\ CORE s1 /\ REGS c r1 /\ common s1 /\ ir_bits r1 < 8
          /\ 257 <= is_nlen s1 <= 286 /\ 1 <= is_ndist s1 <= 30
          /\ ir_out r1 = arr_len (ic_outbuf c) /\ (is_wbits s1 = 0 -> ir_put r1 = 0)
          /\ ATY s1
    | _ => True
    end.
  Proof.
    pose proof HW as HW0. winv_open2 HW0 E HC HR.
    destruct HMF as (HCm & Hb8 & Hnc & Hnl & Hnd & Hh & HLs).
    split; [lia|].
    assert (HLL : LL s c r) by (unfold LL; repeat (split; [first [assumption | lia]|]); exact HWB).
    pose proof (lenlens_while1_spec c 19 s r HLL ltac:(cbn; lia)) as W1.
    pose proof (lenlens_while1_aty 19 (mkW s c r) HA) as A1.
    destruct (lenlens_while1 19 (mkW s c r)) as [u [s1 c1 r1] | w1 | rc w1]; [|exact I|exact I].
    unfold ATYr, wof in A1. cbn [w_s] in A1.
    destruct W1 as (-> & HLL1 & Hh1 & Enc & Enl & End & P1 & Ep1 & Q1 & Ecd & Ewk).
    pose proof HLL1 as (HC1 & HR1 & E1 & HCm1 & Hb1 & Hnc1 & Hnl1 & Hnd1 & Hh1' & HLs1 & HWF1 & HWB1).
    split; [reflexivity|].
    destruct (lenlens_while2_spec c 19 s1 r1 HC1 ltac:(lia) ltac:(cbn; lia) HLs1) as (lens19 & EQ2 & HL19 & HLs19).
    pose proof (lenlens_while2_aty 19 (mkW s1 c r1) A1) as A2. rewrite EQ2 in A2. unfold ATYr, wof in A2. cbn [w_s] in A2.
    exists lens19. split; [exact (ll2_eq _ _ _ _ _ EQ2)|]. split; [exact HL19|].
    split; [intros i Hi; destruct (order_a_onto i Hi) as [j [Hj <-]]; apply HLs19; exact Hj|].
    split; [exact (proj1 A2)|].
    repeat (split; [first [assumption | lia]|]). exact A1.
  Qed.

  Theorem WINV_lenlens_okb : lenlens_okb (mkW s c r) = true.
  Proof.
    pose proof lenlens_facts as F. unfold lenlens_okb. cbn [w_s].
    destruct F as [Hnc F]. rewrite (proj2 (Z.leb_le _ _) Hnc). cbn [andb].
    destruct (lenlens_while1 19 (mkW s c r)) as [u [s1 c1 r1] | w1 | rc w1]; [|reflexivity|reflexivity].
    destruct F as (-> & lens19 & EL2 & HL19 & HLs & HT19 & HC1 & HR1 & HCm1 & Hb1 & Hnl1 & Hnd1 & HWF1 & HWB1 & HA1).
    rewrite EL2. unfold ll_call_ok. sacc.
    pose proof HC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CB1 & CB2 & CB3 & _ & _).
    (* [comment removed for export] *)
    rewrite (proj2 (forallb_forall _ _)).
    2:{ intros k Hk. cbv beta. apply in_seq in Hk. apply Z.leb_le. pose proof (HLs (Z.of_nat k) ltac:(lia)). lia. }
    (* [comment removed for export] *)
    rewrite (it_safe_intro CODES lens19 0 19 (is_codes s1) 0 7 (is_work s1)
               ltac:(lia) ltac:(rewrite CB2; lia) ltac:(rewrite CB2; lia) ltac:(lia) ltac:(rewrite HL19; lia)
               ltac:(intros i Hi; pose proof (HLs i ltac:(lia)); lia)
               ltac:(cbn [ty_ok]; rewrite NC_lens_list by lia; split; [lia|]; split; [lia|]; apply lens_list_forall; intros i Hi; pose proof (HLs i ltac:(lia)); lia)
               ltac:(lia) ltac:(lia) ltac:(cbn [it_room]; rewrite CB3; lia)).
    cbn [andb].
    (* [comment removed for export] *)
    pose proof (inflate_table_TBLg CODES lens19 0 19 (is_codes s1) 0 7 (is_work s1)
                  ltac:(lia) ltac:(rewrite CB2; lia) ltac:(intros i Hi; pose proof (HLs i ltac:(lia)); lia)
                  ltac:(cbn [ty_ok]; rewrite NC_lens_list by lia; split; [lia|]; split; [lia|]; apply lens_list_forall; intros i Hi; pose proof (HLs i ltac:(lia)); lia)
                  ltac:(lia) ltac:(lia) ltac:(cbn [it_room]; rewrite CB3; lia)) as TC.
    pose proof (inflate_table_typed CODES lens19 0 19 (is_codes s1) 0 7 (is_work s1) (proj2 (proj2 HA1)) (proj1 (proj2 HA1))) as TT.
    pose proof (inflate_table_fail CODES lens19 0 19 (is_codes s1) 0 7 (is_work s1)) as TF.
    destruct (inflate_table CODES lens19 0 19 (is_codes s1) 0 7 (is_work s1)) as [[[[ret tbl] nxt] lb] wk].
    destruct TC as [[TC5 TC6] TC]. destruct TT as [TT1 TT2]. cbn [it_room] in TC. cbv beta iota.
    apply ll_post_ok_intro; [rewrite TC5, CB3; reflexivity | rewrite TC6, CB2; reflexivity | | | exact TT1 | exact TT2].
    - destruct (Z.eq_dec ret 0) as [R0|R0]; [destruct (TC R0) as (_ & X & _); pose proof (pow2_pos lb ltac:(lia)); lia | destruct (TF R0) as [-> _]; lia].
    - destruct (Z.eq_dec ret 0) as [R0|R0]; [destruct (TC R0) as (X & _); lia | destruct (TF R0) as [_ ->]; lia].
  Qed.

  Theorem lenlens_next_WINV : forall w2, lenlens_next (mkW s c r) = Some w2 ->
    WINV w2 /\ ATY (w_s w2) /\ is_mode (w_s w2) = CODELENS.
  Proof.
    intros w2 HN. pose proof lenlens_facts as [Hnc F]. unfold lenlens_next in HN.
    destruct (lenlens_while1 19 (mkW s c r)) as [u [s1 c1 r1] | w1 | rc w1]; [|discriminate HN|discriminate HN].
    destruct F as (-> & lens19 & EL2 & HL19 & HLs & HT19 & HC1 & HR1 & HCm1 & Hb1 & Hnl1 & Hnd1 & HWF1 & HWB1 & HA1).
    cbv zeta in HN. rewrite EL2 in HN. sacc_in HN.
    pose proof HC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CB1 & CB2 & CB3 & _ & _).
    pose proof (inflate_table_TBLg CODES lens19 0 19 (is_codes s1) 0 7 (is_work s1)
                  ltac:(lia) ltac:(rewrite CB2; lia) ltac:(intros i Hi; pose proof (HLs i ltac:(lia)); lia)
                  ltac:(cbn [ty_ok]; rewrite NC_lens_list by lia; split; [lia|]; split; [lia|]; apply lens_list_forall; intros i Hi; pose proof (HLs i ltac:(lia)); lia)
                  ltac:(lia) ltac:(lia) ltac:(cbn [it_room]; rewrite CB3; lia)) as TC.
    pose proof (inflate_table_typed CODES lens19 0 19 (is_codes s1) 0 7 (is_work s1) (proj2 (proj2 HA1)) (proj1 (proj2 HA1))) as TT.
    destruct (inflate_table CODES lens19 0 19 (is_codes s1) 0 7 (is_work s1)) as [[[[ret tbl] nxt] lb] wk].
    destruct TC as [[TC5 TC6] TC]. destruct TT as [TT1 TT2]. cbn [it_room] in TC.
    destruct (Z.eqb_spec ret 0) as [R0|R0]; [|discriminate HN].
    specialize (TC R0). destruct TC as (TC1 & TC2 & TC3 & TC4).
    apply some_inj in HN. subst w2. unfold ll_s2, ll_tab. cbn [w_s].
    split; [|split].
    - winv_split.
      + core_keep HC1; [rewrite HL19, CB1; reflexivity | rewrite TC6; reflexivity | rewrite TC5; reflexivity | apply CORE_length; exact HC1].
      + eapply REGS_cview; [apply REGS_ret; exact HR1|reflexivity|reflexivity].
      + split; [common_keep HCm1|]. split; [left; exact Hb1|]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [intros i Hi; exfalso; lia|].
        cbn [cpok]. split; [lia|]. exists (nxt - 0). split; [lia|]. exact TC3.
      + exact HWF1.
      + exact HWB1.
    - unfold ATY. sacc. split; [exact HT19|]. split; [exact TT2|exact TT1].
    - sacc. reflexivity.
  Qed.
End Lenlens.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Codelens.
  Variable c : icall.

  (* [comment removed for export] *)
  Lemma clw_chk_CL : forall k s r, CL s c r -> clw_chk k s c r = true.
  Proof.
    induction k as [|k IH]; intros s r HCL; [reflexivity|].
    cbn [clw_chk]. destruct (Z.ltb_spec (is_have s) (is_nlen s + is_ndist s)) as [LT|GE]; [|reflexivity].
    pose proof HCL as (HC & HR & E & HCm & Hbx & Hnl & Hnd & Hh & HLs & HT & HWF & HWB).
    destruct (cpok_TBLg CODES s (is_lencode s) (is_lenbits s) HT) as (used & HTg & HU).
    rewrite (decode_okb_one cl_two CODES s c r (is_lencode s) (is_lenbits s) used HTg).
    2:{ destruct (is_lencode s) as [ofs| |]; cbn [ctab_size]; lia. }
    2:{ exact HR. }
    2:{ intros op. reflexivity. }
    cbn [andb].
    pose proof (codelens_body_spec c s r HCL LT) as B.
    destruct (codelens_body (mkW s c r)) as [[|] [s1 c1 r1] | w1 | rc w1]; [|reflexivity|reflexivity|reflexivity].
    destruct B as (-> & HCL1 & _). apply IH. exact HCL1.
  Qed.
End Codelens.

Section Codelens2.
  Variable flush : Z.
Variable s : inflate_state.
Variable c : icall.
Variable r : iregs.
  Hypothesis HW : WINV (mkW s c r).
  Hypothesis HA : ATY s.
  Hypothesis E : is_mode s = CODELENS.

  Lemma codelens_facts :
    CL s c r /\ is_have s < is_nlen s + is_ndist s /\
    match codelens_while 321 (mkW s c r) with
    | ARun _ (mkW s1 c1 r1) =>
        is_mode s1 = BAD
        \/ (c1 = c /\ CL s1 c r1 /\ is_have s1 = is_nlen s1 + is_ndist s1 /\ ir_bits r1 < 8 /\ ATY s1)
    | _ => True
    end.
  Proof.
    pose proof HW as HW0. winv_open2 HW0 E HC HR.
    destruct HMF as (HCm & Hbx & Hnl & Hnd & Hh & HLs & HT).
    assert (HCL : CL s c r) by (unfold CL; repeat (split; [first [assumption | lia]|]); exact HWB).
    split; [exact HCL|]. split; [lia|].
    pose proof (codelens_while_spec c 321 s r HCL ltac:(cbn; lia)) as W.
    pose proof (codelens_while_aty 321 (mkW s c r) HA) as A1.
    destruct (codelens_while 321 (mkW s c r)) as [u [s1 c1 r1] | w1 | rc w1]; [|exact I|exact I].
    unfold ATYr, wof in A1. cbn [w_s] in A1.
    destruct W as [(-> & HCL1 & Hh1 & En1 & Ed1 & P1 & Ep1 & Q1 & _)|(Hm1 & _)].
    - right. destruct (Q1 ltac:(lia)) as [_ Hb1]. split; [reflexivity|]. split; [exact HCL1|]. split; [exact Hh1|]. split; [exact Hb1|exact A1].
    - left. exact Hm1.
  Qed.

  Theorem WINV_codelens_okb : codelens_okb (mkW s c r) = true.
  Proof.
    ltac2:(KReplay.run1z (kr_t_RefInflateSafeOK3 ()) [] "#09[p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000g0022S1!s-$MS11p,1sp,1cp,1rO3S12Q!sB$43S13g004OS14p,1sO1g0066S15g006SS16!s<+8:S17!s4%O2S18O2S19g009bS1:g00;HS1;p-0g00;hg00=US1<Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Tg00>4S1=O1O1S1>O1S1?O1S1@O1S1AO1S1BO1S1CO1S1DO1S1EO1S1FO1S1GO1!s$~!s$~!s$~!s$~!s$~!s$~!s$kS1Hg00>S!#;-2IO2S1Jg00@7S1Kp-0f0g00A[S1Lg00B5S1Mg00BOS1Ng00BmS1Of2O1g00DTS1PO3Q10Q!sJ$F7S1Qf1p,1c!s<&1f2p,1cf0!sL'Q1NQ14f2O1Q15Q16!s0%7f2O1O2!sK&3g00G^S1Rf0!t5$IES1Sg00IcS1TQ!s%$g00JHS1U!uN%VO1S1WO1S1XO2g00JmS1Y!sy&!s$&S1Zi201wi212s1i222c1i232r1n01120000130121122123S1[g00LTS1\Q1\i241xi251ai262rcn1011240003201251201012020126120S1]O2S1^O2!uF$2Q1^!v?%M0S1_g00MPQ1I!uR$OJS1`O3S1af!sP+0Q19Q1]Q!s:%9Q1]f5Q!#?u&OjS1b!#?I$!s7%QQS!x:$!x>%2S1d!w0-O!#@%'S8S1eO3S1f!s]%T`S1g!sn+Q1LQ13Q1R!sk$1Q1XO2!s7/g00VIS1hp,1sg00X1S1i!s@%!v}'j!sl$0g00YXS1kQ!wx$Z4S1lQ!w{'!s%$W!wy%m!s,%n!s,%oQ!#A{&O2S1pQ1k!s7+Q1S!s^$l!s%-W!{=1q!tP%r!tP%!sc$SQ1U!yo$!s|,s!s?$7!s|:!y`&tO1S1uO1S1vO1S1w!t$%x!t$+g00ZYS1yQ!#D9&O2!s}$!s4&Q18O2!xd&N!tZ'yf0O2S1zQ13f0!s_-!sN&kQ1yg00[7S1{Q!|q$\XS1|!sL%f1O3S1}!t4&}!u,$!tm$~O2O2pB1000i271ipB1127!wG%^?S20g00_fS21g00aPS22!xw+c8S23!s4+dbS2!t`'4!yO+g00fLS25!xk+h2S26!s?%iS!~>$1O2S27O3!sW+k<S28!u}'y!s?-ldS29!yn'yO3!u+%!}O+2:O2S2;O2S2<O2S2=O2S2>O2S2?O2S2@!sn$_g00nJS2AQ2Ag00nhS2BQ18!x5'!s%2!z1%!xA%2CO1S2D!yH02EO2S2Fg00oES2GQ1Hp!#5j-4S2HO2Q1:Q1;Q1_Q1JQ1KQ1_f0!s4$_g011:S2IQ!#5_$Q1PO2Q1`g011WS2Jf2O1n010!s#$20000S2Ki282w0n01128!#3r22LQ1`Q1`!#3]4810128!#3]%8S2M!t7$O3S2Nf0Q!~f+2@!x$$dQ2?Q!s@%!s1$10Q1fQ2>!s:&!s1$10Q!~U+2=!s@&!s7-10Q1jQ2<!s@&!s1$10Q1rQ2;!s:&!s1$10Q1xQ2:!s:&xQ2:g013OS2O!vC$`!s+$MQ1_Q!w{$f0Q!vs$!u9+i291bpB0129Q!sZ:Q1`!|I$2P!s],!sX&1J!we%O1!wm':Q1;p-0f0Q1[Q1\Q1\!#7LB!t9&!xU'f1Q!wOK!u7&:1F!},$:f0!si$K!s%$[!s~'K!s{&K!xd8!uD&!se%g013mQ1Qg015\Q1ZQ1L!#7h'f3!yy%!#</'Q!#<B$!#<P'3p,1cf1!#<P13!#<P'!s0$7f3!#<P-Q1Rf1!#86'Y!sC&!s$$!u5'!s%$!{K%4!{K,Q2Jf4!{F3!uB$f!#9k+!sW'3!xH$NQ1P!s+$!s~0f0!sy$S2Q!s|&6!s|8i2;1z!xc$;g017CS2R!yB%O2S2SQ1Of5O1f0O6i2<3Hm1!sQ$<f0!#:t%!vM$3!vM04!vM$2!vM24!vM+!s0$7f4!vM32!vM-4!vM/!t5'4!t505!t5$3!t525!t5+!s0$7f5!t533!t5-5!t5'!wZ66!wZ16!wZ?Qf6!tj08!tj$6!tj28!tj+!s0$7f8!tj36!tj-8!tj,!sz$9!sz$7!sz29!sz+!s0$7f9!sz37!sz-9!#;]&!ud4:!ud1:!ud<1f;!tW$9!tW2<!tW+!s0$7f<!tW3:!tW-<!#=6,!sh'=!sh+!s0$7f=!sh3;!sh-!sC$!u?6>!u?1>!|YB4f?!tE+!s0$7f?!tE3>!tE-@!tE%!sA'?!sA-AO1!t^6B!t^1B!t^<!sv$A!sv-DO1f9Q11fE!w7$C!ta&bfFO!}2%c!s>$D!ve0O!sD%e!sS&g!sS+!#EU%fDO!#ES-!s5%hfFQ1ifD!z00!#Ap$oQ16fFO!#Be&!s2$Q!#D?$!sL-!#D<'!sQ-!s2$Q!#Ch$!sQ-yQ14!sL-!s2$!wF&F!si-O!#Cl0!#Cb'fG!yP-!su%{!sK$|fH!#CT%2T!t&%2TQ!#CL-!#CG'Q20Q21Q22!t?$23!s,%!tc%!#C$+Q25!v;$!#Ba+Q28!tq%!#BZ'Q29fEO!#BS6!s$/!y'6G!y'1G!y'<bfH!x[0G!x[2I!x[1I!x[2G!x[1!s5$hfIQ1i!vf'!x[5I!x[-I!x[A!sQ,!s2$!x[:!sL,!s2$!x[&I!si-O!x[;J!x[<K!x['U!x[&U!x[CI!x[%!s,$!tc%!x[1G!x[4I!x[4H!x[F!wr+H!wr2J!wr1J!wr2H!wr1!s5$hfJQ1ifH!wr;J!wr-J!wrA!sQ,!s2$!wr:!sL,!s2$!wr&J!si-O!wr;K!wr<L!wr'V!wr&V!wrCJ!wr%!s,$!tc%!wr1H!wr4J!wr4I!wrB!}M6KO!}M0K!}M<!xO%J!xO2M!xO1M!xO2K!xO1!s5$hfMQ1i!vZ'!xO5M!xO-M!xOA!sQ,!s2$!xO:!sL,!s2$!xO&M!si-!xO<N!xO<O!xO'W!xO&W!xOCM!xO%!s,$!tc%!xO1K!xO4M!xO4L!xOD!wb-N!wb1N!wb2L!wb1!s5$hfNQ1ifL!wb;N!wb-N!wbA!sQ,!s2$!wb:!sL,!s2$!wb&N!si-!wb<O!wb<P!wb'X!wb&X!wbCN!wb%!s,$!tc%!wb1L!wb4N!wb4M!wb@!}16OO!}10O!#LpCP!x?1Q!x?2O!x?1!s5$hfQQ1i!vJ'!x?5Q!x?-Q!x?A!sQ,!s2$!x?:!sL,!s2$!x?&Q!si-!x?<R!x?<S!x?'Y!x?&Y!x?CQ!x?%!s,$!tc%!x?1O!x?4Q!x?4P!x?B!wK$R!wK2P!wK1!s5$hfRQ1ifP!wK;R!wK-R!wKA!sQ,!s2$!wK:!sL,!s2$!wK&R!si-!wK<S!wK<T!wK'Z!wK&Z!wKCR!wK%!s,$!tc%!wK1P!wK4R!wK4Q!wK>!|b6SO!|b0S!|b<gfT!x$2S!x$1!s5$hfUQ1i!v3'!x$5U!x$-U!x$A!sQ,!s2$!x$:!sL,!s2$!x$&!si/!x$<V!x$<W!x$'[!x$&[!x$CU!x$%!s,$!tc%!x$1S!x$4U!x$4T!x$@!w?-T!w?1!s5$hfVQ1ifT!w?;V!w?-V!w?A!sQ,!s2$!w?:!sL,!s2$!w?&V!si-!w?<W!w?<X!w?'\!w?&\!w?CV!w?%!s,$!tc%!w?1T!w?4V!w?4U!w?<!|?6WO!|?0W!|?<!wt'V!wt1!s5$hfXQ1i!vE2!wt-Y!wt-Y!wtA!sQ,!s2$!wt:!sL,!s2$!wt&Y!si-!wt<Z!wt<[!wt']!wt&]!wtCY!wt%!s,$!tc%!wt1W!wt4Y!wt4X!wt>!vd1Z!vd-Z!vdA!sQ,!s2$!vd:!sL,!s2$!vd&Z!si-!vd<[!vd<\!vd'^!vd&^!vdCZ!vd%!s,$!tc%!vd1X!vd4Z!vd4Y!vd:!{X6[O!{X0[!{X<!wA-\!wA-\!wAA]!wA-]!wA<!sL,!s2$!wA&]!si-!wA<^!wA<_!wA'_!wA&_!wAC]!wA%!s,$!tc%!wA1[!wA4]!wA4\!wA<!v<6^!v<-^!v<<!sL,!s2$!v<&^!si-!v<<_!v<<`!v<'`!v<&`!v<C^!v<%!s,$!tc%!v<1\!v<4^!v<4]!v<8!zU6_!zU1_!zUB!vq,`!vq-`!vq<a!vq-a!vq+!s0$7!sC%!vq<b!vq<c!vq'a!vq&a!vqCa!vq%!s,$!tc%!vq1_!vq4a!vq4`!vq:!ug1b!ug-b!ug+!s0$7!uI'!ug:c!ug<d!ug'b!ug&b!ugCb!ug%!s,$!tc%!ug1`!ug4b!ug4a!ug6!yX6c!yX1c!yXB!vD$d!vD-d!vD+!s0$7!sC%!vD<f!vD<g!vD'c!vD&c!vDCe!vD%!s,$4fe!vD4c!vD4e!vD4d!vD8!u/6g!u/<h!u/'d!u/&d!u/Cf!u/%!s,$!v1%!u/1d!u/4f!u/4e!u/4!xK6g!xK1g!xK<!ud3i!ud<j!ud'e!ud&e!udCi!ud%!s,$!t$%!ud1g!ud4i!ud4h!ud6!t1-j!t1%!s,$4fj!t14h!t14j!t14i!t12!vm6k!vm1k!vm;!tf+l!tf%!s,$4fl!tf4k!tf4m!tf4l!tf4!sg-l!sg4n!sg4m!sg0!uM6o!uM1o!#\A@25!t2$!tD1q!tD4p!tD1!$&]%e!s+$!tP/!$&S&s!tD8!$&N$fYQ1bfrO!$&$%g017]S2fg018?S2gO1g019[S2hfs!s2$;HS2iQ2gO!zg$j!tc%g01;jS2kft!v-20g01=RS2lQ2j!t1'!u;$!$8u$1=kS2mftO1O2g01?TS2n!#<8'28!s?%S2oO3Q2l!v0,!t4'O1!|%'!zp$!sH+kf!$9U&S2pO1S2q!s@,tO1Q2o!tp-!};%g01A3S2rf!$=D%!s=,B[S2s!s=,2p!u<-r!tY+!s8's!tk,!ti/q!s[$3!sF'!tV%!~C&r!s90!s]33!sG3!t8,uO1Q2rfuO1!uE'!uK-!vJ'!$<W+!s;$2f!x&$Q2h!s{%!x9'!v\+g01DCS2t!w':!x,-Q1|!v5&2EO3!xJ5EjS2u!vW'S!$<m6VO1S2vO1S2w!$<f-x!st4Q22!so4l!s/1lQ!$=Z$yO1S2zO!$LB02{!sy-g01GQS2!u3$!z''!sE&!xa&I8S2}!t?'3Q!s2%g01JaS2~!tQ'!$>w$30!s6$mO1S31O2S3!#H<'!s$7!}U&2J!v|%!~Y+!w\-u!w\0!zu+v!{7'33!{X3!sc-v!sc/!|~4Q2mfw!ww%!|t0!s:$S34!|t2w!tA+5!|w433O1S36!tn,wO1Q34!|e4Q2rfv!|`0Q2s!s8,3!xW/r!t@+!{I,w!|[636Q!|[+w!|#%w!|[-!s9/!s]33!sG3!t8,x!|[%x!|[@v!|[<w!w@/S37!vh-t!u<,!|Y?v!|Y;Q2u!sC'!|$9!sC&!{J/Q2!sw$!{E6Q2}!wF'3!s2&Q!zsC!xa%7!yg8x!yg6!s:$S38!yg2xO!#7]B!z1,9O1S3:!s@,xO1Q38!yv8w!yv4!s8+39!u$-r!tO+!xd1!yv4:Q!yv+!y+$k!u[&!yv%!s9/!s]33!sG3!t8,y!yv%y!yv735Q!yg4xO!#7D6Q2t!ve:!yd2w!yd?w!yd?w!yd9w!yd<w!yd-w!ydB!sv$_Q2J!u<%!#CY%!#4u2y!#4uCz!z46!s:$!z12z!yg+;!z4=!sK,<O1S3=!s@,{O1!t32{!t3%!zE6z!zE4!s8+3<!zE0{!zE4{!zE7=!zE,!tV$!t]$!zE+!s9/!s]33!sG3!t8,|!zE%|!zE8;!zE5{!zE<{!zEGz!zE?z!zE?z!zE9z!zE<z!zE-z!zED!xp1!uB'S3>O1S3?!s@,|!xp4|!xp<{!xp4!s8+3>!xp0|!xp4|!xp7?!xp,!tV$!t]$!xp+!s9/!s]33!sG3!t8,}!xp%}!#;/?!za,!y#3|!y#<|!y#G{!y#?{!y#?{!y#9{!y#<{!y#-{!y#@!st$_Q2J!u:%!#4D-!xt%}!uQ+!s:,~!y04~!y0<~!y04!s8,!sv/!zB%@!yB/p+01@!yE3!s;/!#Bx2@O1S3A!yP+!sQ'2k!s0&!yV'!s?6!y\0A!y\%!sf8!tU-A!ye$!s0&!yh>~!yh;!t/+!yk7!u_0!yn?~!yn?~!yn?~!yn9~!yn<~!yn-~!ynB!xr,!v\-!xu,!s;1!xx&!uj/S3B!x{3A!x{7A!x{:BO1S3C!x{0A!x;+A!x{1!s?2!x{0C!x{,!sf4!tU-B!x{+B!x{?!uX/!x~8A!x~?A!x~F!vw,!y%9!sF-!y+8!sF-!y/2!u2+!y27!s],!y5$!sR'!y8;!s{$_Q2J!uM+!#Ox%!yJ-B!yJ7C!yJ7C!yJ+D!yJ3D!yJ7D!yJ:DO1S3E!yJ0D!xb+D!yJ1!s?2!yJ0E!yJ,!sf4!tU-E!yJ+E!yJCC!yJ?D!yJ?D!yJJC!yJBC!yJBC!yJ<C!yJ?C!yJ1C!yJ@!xy1D!xy7!ue'S3F!xy3E!xy7E!xy:FO1S3G!xy0E!x9+E!xy1!s?2!xy0G!xy,!sf4!tU-F!xy+F!xyCD!xy?E!xy?E!xyJD!xyBD!xyBD!xy<D!xy?D!xy1D!xy<!sy$!#3C&E!#3C3!vo'!y35G!y3+H!y33H!y37H!y3:HO1S3I!y30H!xK+H!y31!s?2!y30I!y3,!sf4!tU-I!y3+I!y3CG!y3?H!y3?H!y3JG!y3BG!y3BG!y3<G!y3?G!y31G!y3>!xb1!uN'S3J!xb3I!xb7I!xb:JO1S3K!xb0I!wz+I!xb1!s?2!xb0K!xb,!sf4!tU-J!xb+J!xbCH!xb?I!xb?I!xbJH!xbBH!xbBH!xb<H!xb?H!xb1H!xb:!sw$!~m'I!~m-!xt-J!vB1!xq+K!xq7K!xq9!sv/!sI+1S3L!y'0L!xC+L!y'1!s?2!y'0L!y',!sf4!tg-M!y'+M!y'CK!y'?L!y'?L!y'JK!y'BK!y'BK!y'<K!y'?K!y'1K!y'<!wz4!uO,S3M!wz0M!w:+M!wz1!s?2!wz0M!wz,!sf4!wz-N!wz+N!wzCL!wz?M!wz?M!wzJL!wzBL!wzBL!wz<L!wz?L!wz1L!wz8!su$!}}'MO!#W46!vn'!ua%!x10O!wI+O!x11!s?2!~2>O!t$-!xH'P!sd+P!xH4Q!xH+Q!xHCO!xH?P!xH?P!xHJO!xHBO!xHBO!xH<O!xH?O!xH1O!xH:!w24P!w26Q!w2+Q!w24R!w2+R!w2CP!w2?Q!w2?Q!w2JP!w2BP!w2BP!w2<P!w2?P!w21P!w26!ss$!|R'Q!|R<R!wD6S!wD+S!wD4T!wD+T!wDCS!wD?T!wD?T!wDJS!wDBS!wDBS!wD<S!wD?S!wD1S!wD8!v&1T!v&?U!v&?U!v&JT!v&BT!v&BT!v&<T!v&?T!v&1T!v&4Q!zF/UO!#Bq2!v<$V!v<?W!v<?W!v<JW!v<BW!v<BW!v<<W!v<?W!v<1W!v<6!t|7X!t|BX!t|BX!t|<X!t|?X!t|1X!t|2!x80Y!x84!u6-Z!u6B[!u6B[!u6<[!u6?[!u61[!u64!tZ7\!tZB\!tZ<\!tZ?\!tZ1\!tZ0!vh0]!vh9!tl%^!tlB_!tl<_!tl?_!tl1_!tl2!t87`!t8<`!t8?`!t81`!t8-!u|0a!u|:!tJ$b!tJ<c!tJ?c!tJ1c!tJ0!sn1d!sn?d!sn1d!sn+!u80e!u84!t$$f!t$?g!t$1g!t$,2I!$L@'p+01h!sl&TQ1nO1S3N!st%yO2!$F$&!$F1+f0Q1`!%O=$g01K>S3O!sl&!$Jr$Q16!s3&O3g01M3S3Pg01NYS3Q!sO:!wN&!s='SQ2vO1S3R!zd&jO1O8S3SO2g01PCS3TQ!s%+1Ng01PcS3UO2S3VQ1NO2S3W!s-&XQ3U!%U=$R@S3YQ!tPJ!tH3Z!t;$W!vN$_f1!s4$V!s4/1N!t7%f1!v4%SiS3[f0f2f4f6O4S3\!v]&2If1!vv$S3]!%Ry%!v]$g01U`S3^p+022!s_+5S3_O1S3`Q16Q!s1%aQ15Q3aQ17!s7&bO2O3Q!w%$WUS3cQ3`Q3aQ3bQ22!sI&dg01Y?S3e!s6&f!xZ'!%^l'3gO1S3hQ2u!sI&iO8O2!u^$!va&Q3YQ!t'/3dQ3fQ3hQ3iO8!v=N3\i2=2p1i2>4ret2i2?4tbl2n200112=00012012>12?i2@2p0i2A5next!sI'@!sI'=12Ai2B1pi2C8distbits!sK&B!sK'@12CS3ji2D5work!sk'4!sF'B12DO2Q1`!$N;,100O2i2E3reti2F3tbl!tm0112E12Fi2G4next!tf01!tf$Gi2H7len!t`41!t`$Hi2I4work!t\01!t\$IS3kO2!$Oq/!#H'+SQ!%Z3<3SO2Q3k!uC$O3!%Z-?P!sN3g01ZfS3l!|/,i!|//i!|/+i!|/2!s6$Ng01\[S3mg01];S3nO1g01]gS3oQ!s3&^GS3pQ1Nf1O2S3qg01^eS3rQ1N!sE$_CS3sg01_gS3t!s;'`RS3uQ1;Q1;g01a1S3vg01aQS3wQ!sL&Q!sG'Q!sB$b5S3x!sB;YS3y!tz%cDS3z!z^$oO2S3{g01cgS3|g01dNS3}!sA$UO2S3~O4g01e1S40O7S41Q!t,9Q!t$$Q3~Q3|Q!t%&qO2O4Q!s^%2O7Q2i!%]{$!u39!t#B!sy%yO2S43!t2$~!t&+4!tbM2xO2S45!sa+6O7S47O8S48g01eQ!sm,vO2S49g01f3S4:f0f2Q2S!yW%g01fef0f2!yW&dg01gQ!tn%f1O3S4;O4S4<i2J4__ffpB212Ji2K8__varmap!s8$Ki2L5__wit!s5$Li2M4__x!%[<$M!su$!#:j$of0O2S4=Q1kf0!vu$S4>O!#wI+!yh$4?Q1kf1!uX&@O2S4A!#PJ'12MS4Bf0!#8<+f|O2S4Ci2N7__arith!tS$N!$ZD%2x!tN$k!sW-0O2!$Z%$S4Dp-0!vx$m!{C$Q!{K&Q3qQ!{7&Q3s!wX9!zv;h0S4E!sB7f3O6S4FQ42O7S4G!y[+46O8S4HQ49Q4<!w$%!vt%!vk%!vc%i2O4__p!vq%O!u+&10f1Q4>O2S4IQ4@!vC/!s+$OS4J!#u7%o!#=`,2!v[03S4!t8%NS4L!#E#/iO!wU$Mf:O6!x3'!$e+&5!#>[02S4NO2O2S4Ofqf1!tn'!s%&g01hTS4PQ3ng01i4S4Qg01i`S4R!sD%jIS4S!sR$?O2S4TQ!s?$Q!s:&!uW$UQ!sS'k2S4V!s1&[!s-%l<!#;C$2S4W!s\'<Q1=!s9%XO3!s;'=O2S4YO3S4ZO3O3g01lZS4[O2!xp'O3S4\Q!#5B+mFS4]!tZ$!s+-!#5T$3O2S4^f4g01mdS4_!x_$O4S4`f2Q!s5+f1!sa64O2S4af4!sM-!s2-O4S4b!z>YQ!#3IDg01nBS4cg01niS4d!tj$3Q!#6$%WO2S4eO3!#3^%!#5B-!tVP!#5YFS!w{+fQ3|!tP&2vO2S4g!tN&Q!|Y:6O6S4h!tlF!tU@!ui%T!tU+ig01oLS4jQ!v5&eQ4gO3S4k!t]'!#8GA!#7gE4cQ4i!v|+O8S4lO8S4mO8S4n!~bCP4__x!#4k$Pi2Q4__x!#>3$Qi2R4__x4!s4$R!#3+0!s%+!}v2f!#LO-!$|?'!z[%of5!#Kz%Nf3Q15f4f5!%cf'kQ1y!{e%pQ13f3f4O!$pB-000S4q!#4<3P!s+$Q!s+$R!#4N&r!#4N%7p+01lO!$}R$!s5/6!s0+4!s0&f2f1fzp+01\O8S4s!#4k$O2i2S2Hi!uq$S!s+$7!$ko&!#A-'1N!#9p$2x!#8Q+tQ4Lg0203S4ug021OS4v!#An9O3S4wO1S4xg0232S4y!sO:!#9LqQ41Q4F!z=-44O8S4z!yEA!#8y1Q4=f1O2Q4?!#8v6{!wN&!#MZ'1q!#8v4|!w1&4O6g024gS4}Q3QQ4wQ3RO3e!uf4!#5$%!uk,!#32U!~z&z!vn$RO2S4!#Ae&!s^B!#CF-~O2S50!}++S51!vY;!{r1!t@$Q1kQ3R!$xg%S52f0!#?G%!ueD!tn@3Q3|Q4!#6g&S53!ta=k!ys$yO2S54!tL+!#@m%!#UO$k!#=$&!$kt1!s+'3gO1S55!$kl156O2S57!#AG,58!uLb!#9E'!w?$56O2O3S59!#F6,{O2S5:!um+;!um?57!sV&<!um,!#[2,!#@/$5=f6O6!uz+g026GO2Q5=O2e!s</82S5>Q3Q!s[%?!sG%O?!#Rw'p-0Q!#VU-!#MLLO8S5@!#S>'p-0!#S>,!s4+1N!t2%f!#yx$!#]R/f0O2S5A!uS/21O!$_D$!sM/!wv$B!#C'-!sM'!#7S'!#iZ$S5C!t4'!#8#+5O2S5DQ1kf5!{4+E!sM-!yX$2~Q30!sQ%FO2S5Gf!t&$kf3Q5?O2S5HO2S5IQ10g029]S5J!vP$N!#\q$f2!#9Q%!uG$K!#QI%4S5Lf5g02;DS5Mf!#\{$S5NO4S5!{+%l!#:;,f4O2S5PO2O1S5Q!uv&!t+%3f1O3S5R!#^-%!vG%4!%'K$!#sg,127!#:x$!s8%O2i2T4tbl'!#UP5Ti2U4toff!#UP5Ui2V5bits'!#UN5Vi2W5work'!#UO5Wg02;aS5S!#]<Vg02=XS5Tg02>3S5U!#]V,1S5Vg02?[S5W!sg,O1S5XQ5TQ5U!t;,O!y~$5VQ5XO!sO$UO3S5YO3g02AC!s?%Q5YO3O:!{i1Z!{0Q5Wf0O1Q5Uf6O1O!#[B3E12T!#[35U!#Zz5VS5Z!#Zq5Wg02A^S5[!vj,k!vj/k!vj+k!vj2kO1!#]f%!~>7!skT!v1I2lQ5CO1S5\!~C+!{X%3S5]!s6&5Q3R!$87+!vQKS5^!vT9_!vT7!ub0l!ub/l!ub+l!ub2l!vO0O2S5`!s4+!vf/f0!#5DY!#5:16!#5:/!#5016!#50'!#4{$!#4Z$5I!s+$O!sW$!~|'!~p29!~pE!~h7!~`7!~W7!~N7!v<01Q!{/9S5a!sN02Q!x%:!#`l$!w@+1_f3!w7+!#i+FQ!#hr'!#hh0Q!#hc$9!#hc,5bO1S5cQ16Q!s1%dQ15Q5dQ17!s7&e!#hc%Q3cQ5cQ5dQ5eQ22!sD&fQ3e!s1&gQ!#hD$!s4%h!#hD9!si+5fQ!sY%5hO8Q3j!v$6!#fL8!x&6F!x&6G!x&6H!x&6IQ1`O3i2X2T!&>7$Xi2Y2TT!s2$Yi2Z2TL!s2$Zf0!uC$!wO'!{z&!{ld8!{l?8!{l\;!{l~12V!ur02!urC!#8t+7!#8tdi!tJ03Q!#5n8!|T-!|F'4!|FD!#rG&9O4S5j!|S?;!sP+5S5kO1S5l!|S$!s1$m!|S$m!|S$!s7$n!|S/lQ5mQ5n!|S$!sD$o!|S$!s1$p!|S'!s4$q!|S;!si'5oQ!sY%5q!|S~!|S2!#n'%112X!|3%!|,%!s+$5f0Q3W!w--!|6+V!yB/!|$I:!#G&54O2S5r!|20:!|22!#Fu06!#F>$6!#Fr'sQ!#Fr76O2S5tO2f!so$!&0V%!#F]$5Lf6Q5NO4!|~?=!|~m!vN03!|\?5!|\OS5u!t$04!t$2!#@A$!#@4'8!#@4W!},-!|w'5!|w<8f7O4S5v!|w?=!sP+5S5wO1S5x!|w$!s1$y!|w$y!|w$!s7$z!|w/xQ5yQ5z!|w$!sD${!|w$!s1$|!|w'!s4$}!|w;!si'5{Q!sY%5}!|wy!|c@!s+$;f0Q3V!vj-!|l-!x4+3!|^?<!|^6!{y$~!|^0<!|^54oQ1kf4!|R'60!|R94O2S61O2!#at$kf5Q5?!#bA&!|Y+4Q5Mf5Q1yO2!|`%!#Oe06O2S62O2O1!|v9?!|vY!vD04!|T13!|T;S6!}415Q!#IM-7!#IM$64!s6&6!|?$S65!|B?!|-,!{x+6!{x+7f6f5O4S66!{x??!sP+5S67O1S68Q16Q!s1%9Q15Q69Q17!s7&:!{x-68Q69Q6:Q22!sD&;Q3e!s1&<!{x&!s4%=!{x:!si+6;Q!sY%6=!{xe!{dF!{j+!{d21!#YD33O2S6>!{`0=!#BB0A!{V0=!#Y:14!xF&?Q!#9C3!{c$@Q1kf2!{r+A!{r9!sB$B!#9F7!#Ww'5Q!#Xs+f2!#9Y4!sL%6f1O3S6C!{m0@!{mE!{K&4!{K%1O1O2S6D!$FV'f6!u^&EO1S6!$tg+!}R%3S6G!v-+!#8W-!w70!#F++!tc'!w,-!wJ,u!sC-O2Q6!}6%!#\k,5G!#=>+!#392!u~+8!vL/5Q5M!u8%!#3L77O2S6H!#3L,!si%9!vi%I!vi0C!viC!}j&!}\%!}0$f4O4S6JQ!$7p'8!$;h$!}c5A!sW+5S6KO1S6L!}c$!s1$M!}c$M!}c$!s7$N!}c/LQ6MQ6N!}c$!sD$O!}c$!s1$P!}c'!s4$Q!}c;!si'6OQ!sY%6Q!}cQ!$3u$!$C/2f8O2S6R!xj0B!#9S55O2S6S!xt0B!|{,!sy19O2S6T!sy0C!#M0>!sC0f;!zr&U!}j5!t#$VQ1kf9!}j+W!}j9!sQ$XO2f:!zK%:!zK=<!zK/9Q5Mf:!zK<;O2S6Y!zK4=!zK%Z!zK0G!zKP;f:f9f8O4S6[!zK,<!zK;E!sW+5S6\O1S6]!zK$!s1$^!zK$^!zK$!s7$_!zK/]Q6^Q6_!zK$!sD$`!zK$!s1$a!zK'!s4$b!zK;!si'6`Q!sY%6b!zKV!u|%!$I30!w$%c!yS0E!#4:0T!yS0F!yS0>!yS&d!yS5<!xw%<!yP+e!yP9<O2S6fO2f=!sW%=!yP=?!yP/<Q5Mf=!yP<>O2S6g!yP4@!yP%h!yP0J!yPE0Q5Wf>!#8^$;!sz&!ya'?f>f=f<O4S6i!ya,@!ya;I!sW+5S6jO1S6k!ya$!s1$l!ya$l!ya$!s7$m!ya/kQ6lQ6m!ya$!sD$n!ya$!s1$o!ya'!s4$p!ya;!si'6nQ!sY%6p!#5-V9Q5Wf@!v-%>O1!$AY7f0!v+,D!#ny$6q!v/6MfCfBfAf@O5S6rO1S6s!v/$!s1$t!v/$t!v/$!s7$u!v//sQ6tQ6u!v/$!sD$v!v/$!s1$w!v/'!s4$x!v/;!si'6vQ!sY%6x!|jX!$D0$2CZfC!ub$g02D<S6y!|8&C!|8&zQ2I!sH&S6{O2Q6qQ1_Q!sN+E!sN&|!ve&!s%$!#Oa$!vU2PfFfEfDfCO5S6}O1S6~!vU$}O1S70Q15Q70!vU$!s7$1!vU/~Q70Q71!vU$!sD$2!vU$!s1$3!vU'!s4$4!vU;!si'72Q!sY%74!vUO!y\%!}R&fF!uk%75f8!&tY'!#3S/!si$kfD!#3S&76!#3S8DO2S77O2fE!sW%EQ57!#3S9G!#3S-DQ5M!wA%!#3S7FO2S78!#3S3Hf1O3S79!#3S/R!#3S<!uN5!tu+!uN%!uK9EO2O2fF!sQ%F!uH&S7:!uK6H!uK/EQ5M!vy%!uK8GO2!uH4If1O3!uE0S!uE9S7;O!$YQ'!zY4RfHfGfFfEO5S7<O1S7=Q16Q!s1%>!zY$>Q17!s7&?!zY-7=Q7>Q7?Q22!sD&@Q3e!s1&A!zY&!s4%B!zY:!si+7@Q!sY%7B!zYA!$[V$!w_0G!w4%G!z/+C!wb9HO2S7DO2fI!sW%I!z/=K!wb/HQ5MfI!wb<JO2S7E!we4L!z/%F!wh0V!z/;!u$9IO2S7GO2!&d>$kfJ!u$=L!u$/IQ5MfJ!u$<KO2S7!#JU4M!u$%!#JU0W!u$9!ye<VfLfKfJfIO5S7JO1S7K!ye$!s1$L!ye$L!ye$!s7$M!ye/KQ7LQ7M!ye$!sD$N!ye$!s1$O!ye'!s4$P!ye;!si'7NQ!sY%7P!yeM!w?-!v@$QO2fLO2S7RQ1kfL!wB=O!wB/LQ5MfM!wB<N!~$6P!~$4Z!w<;!tJ4P!tJ/MQ5MfN!tJ<O!tJ6Q!tJ4[!tJ7!x^<ZfPfOfNfMO5S7SO1S7T!x^$!s1$U!x^$U!x^$!s7$V!x^/TQ7UQ7V!x^$!sD$W!x^$!s1$X!x^'!s4$Y!x^;!si'7WQ!sY%7Y!x^F!va2R!va/OQ5MfP!va<R!va6T!va4^!va7g02D_S7ZfQg02FJS7[Q30fQO2Q13Q1yQ30O2S7\!zI$yfR!s>+!zP%SO!$Dl1!sN%!s\&]Q1\g02G2S7^Q30!ta%pB0000i2[2Ha!uT$[Q!sO$!s`&!s~%TO2S7_!t%-12[!$Bxr!$@JF!$Z~'7`!$CM57a!$CMFS7b!$CP+!#8o,!vA$c!$C_<7df0Q1kf!'$d$fTf<O3!$<8$i2\6__sat7!s6$\i2]!s6%8!s6$]!wk2QO2S7eO2!$c;>!{b$1|p+02_O!$I2%!s0%7!s0&fUfTQ3hfR!{\:!scKS7f!{q:S7gO2!$ddF!sN33l!tO,^!tO+^!tO+^O1fTfSQ3hfQQ!{G%RO2S7hQ!{?+S!vR+!z50000S7i!z_&!{'%U!{',!z}%S7j!{$6UO2S7k!{$1S7l!{$p7`!$d7MwO2S7m!{6+n!{3/7O8S7o!{3A!{#&7cQ!$a8$!sv$pO2Q!$`q17qf0!w>&aO1p+02!{O$r!zy%!zo%!ze%!$G-&!#Ur,^O1O2S7s!t;$k!yV-!$Ff+7t!$aU+7tQ7hQ7iQ7jQ7l!$NysFQ7nO7S7u!$a#07v!$N|Of1Q7pO2S7w!$`w87xf!~v/!vZ,O2S7y!vi33S7z!vi67sfoO6!#Z0%!~O${fG!$a2+k!}K,f0!{Q$!$VH%!}a5O2S7|!#F0$!$zL$f1!|B&TO2S7~!|B,U!#3n1V!#8[2S80!|I0W!|I481!|I6WO2S82!|I283p-0!$Xe3NQ4PQ3nQ4Q!$bV0AO2S84!s:'UQ4YO3S85O3Q4[O2!s[:@O2S86Q4Z!sM'!$b7'O3S87!$Mm+!$b434^f5!$aG,2!s='!s8%f5!$ax/5O2S88!sW/O4!$bK34a!sx0!sS0S89!#;9we!#;9/!$^MGk!$bK~Q!$b;/zO2S8!$Q3'8;!$b>:7O6S8<!$d+y{Q3|Q4e!$ciA8O6S8=!#6_-lO8O8O8S8>!#3AEP!s+$Q!s+$Ri2^4__x5!s4$^!#3a$i2_4__p!#5h$_!{~9!~T$f2!~L/f2f3O2S8!#dK+D!#rX$!#3#$of4O2f8O!#w1,5f5f6!#f'$!#C`%f4O2S8@Q13!$b5%!~O0!s+2!$au<^!#5R$!s+$_S8A!$]Y,2cO!$]Y&kf!'2v$fW!#4M%c!#=s'!s0$4!s0&f4f3f?p+02!sB$SO;S8B!#5{4O2S8C!vR$!$bC1!#>c&!s3$kf0Q31!#9e'8D!#9Yg!#9:,!#=IK31!$zZ'O8S8E!#9lM7wQ1kf1!u?&!#9i38FQ!#9<74uQ!$dp&!#B#:O3S8GO1S8HQ!$dr&!sQ;!vW/Q7bQ!#FO%!#:p+!$gX,!#;#-8I!x&64O6Q4}Q3cQ8GQ3hO3e!t,0!$cF~!wR$hO2S8J!#5rG8JQ3|Q!$c;-8K!$c;Jh!{^$Q3h!#[}&8L!$^~&!wp0!zR1!~^0!#:{2TQ!#;?+!$v%+8M!#:n8!#:Q%3!s6:!#:a$!tg$Nf3!#:40O!#:d-!snB4^!sd3P!s,%Q!#:yC!$s5U43Q4c!x8'0O2S8R!#9?'S!$t7_!$g2$!#:6'!~CI!t]&!$tr$lQ2yO1O2S8T!~K+O8S8U!#<@w!$fc&8TO3S8V!#RC08W!#:p:5O6S8X!#<C[8;Q!$xA/44!#;V&Y!#;VQO!#;:8!#Ej'!zX$Z!#Em$f4!#Ee2[!#_;-f3O2f1O2f4!#;J+!#TI%3O2S8\f6O2S8]Q4p!#:|K!#:p'^!#Tj$!'Ps$S8_Q1kfVQ57O2Q7kfUfVf2f9f=O8S8`!~=6!#M0/!#Z[&O2S8a!ug$kQ15fT!$mI,!$mO&!&Z{-O1S8bO2!#MQ,8c!$n9+8c!#MQ~4F!#;,F59!z8+d!|JLd!sf'!~+$8bO2S8eO!}=$!$nZ'O8S8f!#NcR1kf0!#d|'!w$$1!t,$Q2{!#<38gf!#ex,7kO2fVO2fVf9O3S8h!xD68afk!#Nc'TO2S8ifH!$of&fSg02GVO2Q8i!$oe'fSQ5>Q3!%Ki$!s>$!$o\5!#XIJO8S8j!sd$!$XF\f\!$245fYO!$X64!|x'f\Q5F!$<9%1k!%#x$\!uL,!#i3-c!wR${Q!$nK%f]f0O2O!$9+/3!tO$!#d1-k!sM%Q!$n5$!th'!$EN%f_f!$b+~!$b+65S!#^LLfDfC!$l217f!$b`9Q5[!t#,`!t#+`!t#+`O1fVfUQ3hfS!$jZ5!saR!y9I!$jH/f^!$1L'5Q3hO3S8!#^?'!w,0!$[|Q!v+8!uI/a!uI+aO!#Y6,fWfVQ3hfTO8Q!$j+zfa!{v7^!{v?a!{v5a!{vIb!{v7a!{v4b!{v>d!{v~!{v:!$jW2!yt[cO3Q!yg~1!$l#6!#hv7!$hC%`3TFD!va$`i2a3TT!s3%ai2b2!s2&b!$hErfc!z,7`!z,?c!z,5c!z,Id!z,7c!z,4d!z,>f!z,~VQ!$gt3!ycMe!ycl!yO-!$hzH5j!t=3>12?!t=6A!t=6C!$St+`!z,%!z#%!s+$!$f?hfeO2O3S8!%pQ&!$f0&fb!y}1!$eb/feQ!$eW'!y}'e!y}If!y}06!y}%e!y}4f!y}>h!y}kQ!$e=G!y['g!#;6'8!#;6%m!yhS!yT-!$eI:5v!yFK!y2@!s+$!$bf]fg!#4%-!$bT%fd!y&0!$b:0fgQ!$b/0!s9$!y&Hh!y&0!$bT$!tO$!y&1!sM$Q!$bP7fj!y&WQ!$ak@fi!x`+6!x`$!x]?!xI,!x;+6Q66!x;7!x#F!x,+!x#2!wq/!$ZS&fh!}x%nQ8lO2Q!$^K$!$^&0fhQ!$]w'!}f'h!wbD!x1$i!wb02!}f%h!wb4i!}f5!$^E&fk!wbCQ6DQ!$]m/fj!w@+4!w@0!zj1!#;X&k!uw%oQ8n!$]J715fk!#;^$!$si+!s9$!uwB8Q15fl!#;^46!t@$!uw1!sM$Q!$]_/!$]S&fnf!$U~F6J!$Za3!$ZW&fm!}D-!$ZE&fjO!$Z=1!$SA&fn!v/%pQ8oQ!$Y_$!$Y>0foQ!$Y30!s9$!v,C<Q15fp!v,0!$YE$fo!v,4!sM$Q!$YA/!$Y5&fr!v,I[!$VC6!$V9&fp!v0$8pQ!$Ub$!$UD0frQ!$U90!s9$!uVC?Q15fs!uV0!$UK$fr!uV4!sM$Q!$UG/!$U;&fu!uVC!$U386i!$RI7g02IBS8q!$Qi$f?!#[t-fwO2S8r!u9$!|<$0Q2{!u3&;S8s!#\H43A!#\H$tQ!sD,{!s2$R!s2%O2S8uQ8tp+01OO6Q8r!#Wl,BO2S8vf6O6!tT0tO2S8w!tT0x!tT,x!$+$4!tT'yQ!sD,x!s2$!tT%xO2S8zQ8yp+01SO6Q8wfj!tT+?O2S8{f5O6g02K<!$R<&8|g02K\S8}Q6zQ2lQ6z!t4%~Q8}!th&D!$O_$90Q2lQ90O1S91!yL'yfC!yE%C!u}$O2S92f0Q6|f7!$P38!sU+!#l'%93!zB0!$$o&CO2S94O2!$Pc,5fyQ8b!zG<FQ15fz!zG0CQ5MfDf!$=h2k!sM%!$=n$EO2S95!$=q3Gf1O3S96!s5&|!z\;S97Q10Q!$RI0fzQ!$R>0!s9$!u2>GQ15f{!u20!$RK$fz!u24!sM$Q!$RG/!$R;&f}!tu9S98!wv,!$QY'!wv'9!$Mn3!sI+!wj':!uT0}!wj&GO2S9;O2!+6T$kfH!sC%!u^>JQ15f~!u^0GQ5MfHf}!u^4~!wj,IO2S9<!wj4K!wj%=!s5%p+01A!uv;>!u70~Q7DO2S9?!$Ow+!s<$8bO2S9@!u3:KQ15p+01@!u6/S9A!$P5%f~!u93!sS+S9BQ!$P7/!$P'&p+01B!u&%S9C!u,1!wx,!$Oj'!wx%!$K~,!uj$!wT&JO2S9DO2fK!sU%!t}'A!wW&S9E!uM8N!sN&C!w]0KQ5MfL!tn$!uM7C!wc,MO2S9F!wc4O!wc%G!u_,E!wc7Q7ZfL!$5S%LO2!#nd+MO!$5P0NO!$G,2!$5M-!t<$!$5M-!$5J5OO2S9H!sk-!sM$[Q30p+01D!tK-!t|$!tN1p+01F!tQ?p+01G!tTE!sM$O2S9I!tW1!#qd$!#zFBV!s+$WQ4TO3S9JQ4U!$6m99JQ4Y!$6b5!$6_>!#z,<^O4O4f3Q!#z]&!#z2&!#o`C!#oF?!%mv'TQ1tO1S9KO1O2S9LQ4j!%a1,9M!#vPC!s=8g02L<S9N!sY89MO6S9O!%npB8X!$7IDjQ!$%&'S9PO7O8!t~YQ!u_/w!#sPN7`!#y1$8<!tLH!#yv;!$6N0!#yv%O8!#yuXi2c4__p!#3V$ci2d4__p!%q7$d!{S9!#?S$2!#?S%QQ5]g02L`S9R!|7%S9SQ10f5!sO+3hO3S9T!#DQ'!%-P'8\f7!$6f$!#Dk+4of9O2Q8@!}w/!s+2!#zM=!s+$c!s+$!$0q$!~#$Q1~!#7O%!#77,HQ7eO2!$Tv$kfR!s<+!#;^=T!sK&I!#7&/QQ5MfR!sc$!#7&6I!#7&+SO2!#7#3Uf!$WC'p+01K!#;a8Q1kfQ!u=&!vu$!t>&3fT!#5$$Qf>fMfEfnO;!#wU4i2e!$Rt$9!s6$ei2f7!s6$1!$0_$f!#7k1L!#:#$U!#8?%M!#8?-N!sR+!#7K/!#882P!#88EPO2!#85:E!#851F!tD,I!#8'@H!#8'HHO2S9V!#8'9!{S-!s%-!#84;!$GZ$CO2S9WO3Q86!#7x%S9X!s[&!s/+!$H72DO2S9YQ!$H^BGO2!s71FO2S9Z!s:1EO2S9[!$5B+4YO3S9\O3O3!#9u:!sh'!s]+9YQ9\O3S9]!s[=W!t}>!v2'84!v#1^!v#'!s/>!vK-!#;Q,!s$7!#;e>!#;[/7Q4aO4f7!s=488O4!s?8!s6%8Nf7!$8/%7O2!$K]8!sY2!s6,!s^%6O2S9_!t4@4^f7!$8H-O4!#=BD!$5cE!s_:!$8+f!$7O'!#>C&`!$8<\vO2S9a!$87,!$84|!#@R-3gO!%?&$9bQ9aO3!$OPP3|!sy&9bQ8!&3$N!#AUZQ!#A4D!#A1E9b!uWH9`!#A^/!#A[~!#A[:!$E]E!z3,!$=999O6S9c!sF=:O6S9d!#Bc]!$Fr@V!ts$!w8Jb!$8L/!$?=_!uc9;O6S9e!&7\g!$9N/7S9f!#EQ&!#EYY!&7H$^i2g4__x6!s4$gi2h4__x7!s4$h!#F%-!#Ey$!#=;A8[!#@9+7O2S9g!$A8%9!#>u1!#Vd'5f8O2!&Is$k!#qi$5!#D2+!%Rt'8Q1yO3Q!#Fc&!se$!s?$5f8!#l>':!#l>1!s;$9Q!&kp'!#Z\/;!#fB$f>!#ln/k!$Bp%8O2f9!tb%9!$zw,!sf-8O2f@!s<,!sY$Q1kf8!#V~%!#Gg=!#H#N!$WL-g!s+$h!#H?4!#H9'H!#H97I!#Cw%RO2S9hO2!$mz$kfS!sF+!#HC=U!sK&J!#HC/RQ5MfS!sc$!#HC6J!#HC+T!#HC5V!#HC0L!#HC<!&5I$Q9hfRfU!tz%9V!#E>$Sf2f4f7f?fNfFfkfoO!$Y`5!#H?$!#H4$i2i1H!s1$ii2j3_H!#Ex$ji2k1X!s1$kf1f!#wv&!%7G$12!s/&!sF$ii2l2_H!s2$l!sR+1!sR52125i2m2R!s^%mf0O1Q2lQ6|O1S9if?!,,\-NfDf!'7-'fC!{'&S9j!sG,EfzO3S9k!sV'!#O;%lQ!#bu$!s;$Gf|O3S9m!#ik$f!#<b$!s@$K!#P;%n!{l5!#`h+!%6s3p+01@Q7G!$Kb$Q1kf1!s<+!#a9$o!yI:L!#_:&!#a90p!%0F$1!si$!yL7!sV$S9q!yO%2O2S9r!#aE-I!yI,C!#aE&s!yL3!~,+2!%WH&L!uu&tO1S9u!vs,2!tB$!w?+J!vs&v!sh+9vQ10Q4pQ1kf3!#g/'w!t@-!#|S$bi2n5nextD!ua$n!sw+!tF%x!w=5!#g1+!w=29?f!}w$kf~Q!#e92!#dr&~!#dr29B!vP$!vv'2O1Q!#dU2!v619n!z<-!s]$!sb%!v%'I!v%&y!v%,y!#QC%JO2S9z!#83+KO2Q9U!#4w-S9{!#QA/M!#Ox2S9|!#QD5MO!#QD1S9}!#QG+BO2S9~!#QJ/CO!#bY3D!#6w2S:!#QW3E!t]4:1!#QZ8EO2S:!tc3:3!#Z5-!#;N8!#NT'9]!#N>$:4!s:&!s/J!#N>5!#bqE6!s64!#M}%6!sO:8Nf6!#Lo0!#M{9!sg5!#Mq%6!sU;a!sC/^!t53!#M~~!#M~f9L!#MnU!#G>'!#McF!#eG9!#g1FlQ55O1O2!#f~0:5O6S:6!vTZ!s_/!#F`9=!#GpAL!#L&j:5!#L&}!xG+9cO7!t-p!$[T&9`!#R329dO7Q9e!v3J!wE:WQ!$]00!#Kei<O6!s|-!#Jq2!#JoX!s+$g!s+$!#JY0B012di2o4__p!$y=$o!#6KD!#Jp-6!#8A&!#i'+!#:>%6G!#J:+6E!#JF-f:Q!$AC+!$7#%10Q6V!%_|$!#KP/:!$>b$!#J6&!#J877!%z7/7O2S:!#y},!#=v%!s=$8!#J>&9gQ1kf7!#J7V!#J1H!#kD5!s+$o!#J7'E!#J7'!#C21!#k?&G!#C2/:9fOQ5Mp+01Fp!#wz%!#C53!sY$S::!#?c'!%SL6S!#Ia0I!#C>%:;!uY-!v^$!sy$F!t\&F!#E8$:!%dg%O!#kA,!tb-3Q9HfOfRQ:2!uZ$!s<$f2f4f<f6f7fhfl!#J2B!uf$l!s+$`!s+$bfHf0f;fCO8!s6$i!#J1>212!{-%mf0O1i2p1si2q1ei2r1n!$B=%p00021112q1112ri2s2s!sa%sQ8|Q!$2`$90Q!$2K-B!{N$fB!'0'%S:=!$2K-!$/r'!$---EO2S:>Q13fE!s\+?f0Q9:Q9>!#A~$Q31O2S:@!|^+!s7$!%GD&!#Ap3A!#Ap-Q31!#An4B!#An/3!#Aa3CQ9zQ9{Q9|Q9}Q9~Q:0Q:1Q:!%5W0!${w3!#@o;!%4<22Q8NO4!%4U$!#?E&!#|gO!#xw;!#Z%F!$|D&S:DO7S:E!#>1C!#ba|!#8'94O6S:FQ!#|]~3vQ:EQ8XO7S:G!t3/!#]|[4cg02M=Q1NQ8Rg02M`Q1mO1O3S:H!#^;+:I!#:BS!$wW7!%D5,~O2S:JO2S:KQ9QQ!#|503!#\I0!$L7%0f7!#8r-!%3T%!}6&!|V'L!#8#E!#7g%!$3z%!#T/,FQ9HO2fP!#5^$PQ:<!#Oz0!#7O%fP!#7L5!#7@%fQ!#7=%!#6r2!#6P&!sc'3fRfOf8f<fK!#5U$!#YC@t!#zb%1!s7$ti2u!s7&2!s7$u!#6Y,k!#XzB!#6C+Q!#Xl'!#XN$9kQ9lQ!#4y$m!#X8&!wS$!$B{%3hQ1NQ9tQ!#Sk3!#W\+!xI$MO2S:N!w#3!$7~&1O2S:O!$7~%!$7j9M!sZ&B!#^I/1Q5MfK!sr$!#;l6B!#^I+LO2S:P!#;i3Nf!{D$Q!#;l+Df!$Ht@!#X%'MQ1!'aF+!#X;$!tB$O3Q!$'x,10Q8ZQ13f2!#8i'!#?&$!#We'v9!':M&!#Wi$vQ!#[s$8L!vN3@!vN%!%3M$:S!%dj-!#[V29!&J2$MfJp!#[849qQ!%dQ%!#Za=!#ZL-!w$&!$Px&3h!}H1:@Q:AQ:BQ:C!#9`-!#;@&h!$$_,!u2&T!#;@%:S!#Dz1!#;=/h!$$^?!sb012[!%7dx!%1P$!%7YK4cQ!#6%,!%7V>!uz%3h!y,&!%7F6!~R/!~G%!~<-!#Ai-<fD!#Ai&!~X%!#AoL!#A`8!sL$s!sl$!+U%$_Q3[!$Px&O4S:UQ1`O3ei2w4TTD!%,1$wi2x4TTD!'3j$x!#fNAbi2y3TD!#oa$yi2z3TD!tf%z!s`21!#g02!#5$>!v8+a!t4'{5work!|j%{!s+$v!s+$ni2|4tbl!s@%|i2}4re!#a}%}!tQ-12B!tQ%12;!vY'B!sF9B12;!sFb5f3f2!{^%212!#Gh$!%2:$a!s+$b!wU&!%h|$1`Q1`O2S:!&Z+$!%_2&8j!%gN@e!%`9/!%+`Dg02N>S:W!sZM!%B5/1!%2r?!%[y%!'??'4;O4S:X!|D5!vX$MQ7qQ!%[N=7sQ!%Zz^!%Z4$!tL=!s+$OQ7xQ!%Y7>!%Y,%!t`+1!%J0%1!-$e7!$&z$N!&}20O1O1S:YO!%6t&:Z!uK,:Z!%F4P!#57?5Q!%Eu':YO2!$#F'!u|9Q1k!tP$Y!#4`+S:[!uz>!wDP!'-P$!wDCS:\Q!'--/!%'w$!'--'!%I|&4!|S&!%;[7E!w[%Q7|f!%:y'!%G64!$Kq?!'?8%Q4XQ4YO3!%GD4:]!#Mo18N!#fc'8P!%F90!%Z&wf!$4#/2!+Cx$!xO&!%Bg]4h!tFBiQ3|Q!%gM+:^!#^|\<Q!'MG0!#a>G4i!#a>%!',H$EO2S:_!t\+`!#L'+!z%B!%Db6B!$&h:0Q6@!$pX$0f5Q!$&/$!,8V&f7!s7&!,@C%kQ15!';=$!tl$!#KlE!$Hy5!{h&o!{\,O2Q7yQ8_fU!%R}-!sD'f=p+020!|%%9!|%76!u?$!#8/&O2fs!%f{$!%fB,~Q80Q81Q!%dx:!%ch,!%b?,!%]H$!w4N!#cU-!w@&Q8AQ!%Z/8!sF$!%Z+:!%YqR!%Xp$!#8PC!%XK:!%WxQ!#:0Ea!#:0HdQ!%X@;!#8{N!%Vc$!#8I7!%VCT!%Uu,!%TA,!%Nm$!}1UQ8^Q!%LV=8aQ!%Ka^!%Ia$!xfEgQ!%Hd>!%HZ$OBO6Q!'j$&!xu35!%^O72S:aO3g02OoS:b!s`8:a!}B%Q8C!#O}&!,9A+p!%B_%1O3S:!,>3%:!,>3&!#~~%U!$QC-V!#b]'8!$bU>X!$QCEXO!#b]1!w4E!#9gQFQ:D!#8T,:D!#\jGOS:d!zN'0f1Q:JO2Q:M!#6`3OS:ef!vo7dO1f5O3S:fO2Q:ff3!#?86!s+$!'JU/!}'$1!&2s2g02Qfg02SOg02U;g02Vdg02XP!xN$fTO2g02Z:Q1yO1!$86$fRO2fQO2S:gO1S:hQ16Q!s1%iQ15Q:iQ17!s7&jO!&3C+:hQ:iQ:jQ22!sD&kQ3e!s1&l!&3C%!s4%m!&&e9!si+:kQ!sY%:m!&3CBe!ui5!&5^%^fTfSfRfQO5S:nO1S:o!uA$!s1$p!uA$p!uA$!s7$q!uA/oQ:pQ:q!uA$!sD$r!uA$!s1$s!uA'!s4$t!uA;!si':rQ!sY%:t!uADi2~2PL!xH$~i303TL4pB0130i313TL3!s3$1!#Q^Bi323TL2!sS$2!sSE33TL1!sS$3!#R@11!#Tn1Zi343RL!s`$34!$:?&75O1Q!zB%!s;%i351rn10212913501!#U9&0!#U9&9i362r!s{$3!zq-!&/S%_Q6{!x=6L!#U_'5S:uO1S:v!x=$!s1$w!x=$w!x=$!s7$x!x=/vQ:wQ:x!x=$!sD$y!x=$!s1$z!x='!s4${!x=;!si':yQ!sY%:{!&NoNS:|!zn+:UQ!%%v8!%^l%L!#7>$}!%%J28uQ:}fYO6Q!%%'4!&,Y%!sa&~!%$W28zQ:~f]O6Q!%$8$!#t5292f0f6!%#>8B!#`{$B!$>-5!#72+BO2O2!%#i+!&Bv;E!&=o-BQ5M!%%e%!#ds/!&=o%DO!#yR4Ff!&=o2P!&P?<S;!ty$!%%?0Q1yQ!%%60!t{<F!t{/!%%%$!t{7!%$s/!%$g&!tl&Q!tl;S;!w1$:>Q1kfE!$>h&;!$yz%7:Q7;!#<\'!&Me+!$zF'7ZfG!#<M%GO2S;3!#<P+H!#<P'7G!#<P0S;4!#<S/J!#x-3;5!#<V/9D!#<O0S;6!#KI2!$b,:!$v?$X!$b,&;7!$bs3J!sE,!$vGD!#x];!#R@'2!$:54!s6'S;8!#>@C!#e7?:!$670;9!#vXZ!$7i8;9O6S;:!#vtC!%hfD4jQ!'\V'O7O8S;;!tyZ!uZ/!$5IO7`!#U:$4h!#yy/!$uL&!#HRK!#RW?5CQ9Q!$1i/!$UL&2!'%B$;<!#m='5]Q10Q8]!#w_,!%o{G!#RS3!#3J1!%+@/!#3J;M!#3J-JQ5M!$Mq$!#3J2!#s&/!#rv&!#3J%X!#3J<=!#q=$!$RO$nfMfJf8fFf>!#wq6!~u+9;!#Hi'HO2S;>!#3B+I!sK,D!#3B2?!#3B/K!#3B4@!#3B/7Q!#3B2A!$7Z8!$nO;6O3S;B!#3K-C!sS3;B!%&l,!#3g2W!$p{0BO2!#^o/!sU%!#4G'!s/,C!$GsR!#4A/4!$FH$!'uz1!sI3!#4d&4!#4d4!sQ8!s6-`!$G5H!s=:!%~qhT!$FkVb!$FkM!$B-\43Q9b!$B-2!$A?F!#7|[!#7`D!#7]F3!#x:HT!#823!#8/~!#8/6!#fzE!y6,4h!$GZS8<!wu%8=!uV2!$EA-!#`fW!$hdE7\Q4p!$D_%5!#WF1!#8L,f4!$]y-57O2S;DO2Q5]Q6?!$hA/6?Q!'<F+Q6!,%Z$0Q:8!$gR$0!$EE$:7O2f;O!$Dm3y!$Df+!$D8I!#f=6R!#:n:!#:J1N!#:J-!%?N$!#Fn7!%?:-!%?-&!#:J%Y!&dT9!&f/$K!#:H$7QfKfNfLf2f5f9fGf?O<p!#X/9!#}_6!$2s<f>!#L2&6z!#>O%B!'8S%S;EQ10Q9!$,3&C!#>g%FQ;2f!,iR'!{'$!sG%I!$_r$;!wy$!&o#49;!xq&!xg$!vk5J!vk-S;H!%Gu$1!vn8rO2S;I!vq,=!vq0U!vq'S;J!#>@2!yF+2lQ9xO1S;K!u[$!'<v%fH!u[&L!sO+;LQ!$bm/!'@E$Zi375next!|O$37!se+!uy%M!s{$:!uy3!#Oa$F!#A0$y!zg$Q1y!#AB<I!v10NfFQ5MQ!'xq%!#Og5!s>%!#Oh2J!#Oh3T!v?,O!v??;GO1S;P!t0$M!x\'!$jd+G!vJ&!#@F'Q;QQ;>Q;?Q;@Q;A!$1_Z53!#<AF!$wM,!#{K<0Q54!#d1&!#Op%!|F7!$<3'!$na$ZfFf1f9fAf0O9!$0k<!$0a>!#V-2:=!#V-'!#Sj';!$KT,!{y$3fD!$93&;Rf!$6n0;3Q;4Q;5Q!#P`&!wV$!#f:4!#NxD!$GlD!#=oD!#M<f!$FJ/!$EB0!#L^O!v+/!$E,9!'FS-!$DZQ;=!#JF&6!#JH<!s+$!$7g%!#6jC!#6U';FQ!xU$!$BB%!#Hn$GQ10Q!$Ay0Q1yQ:O!%WC-!#372;H!$AX$H!#6+7!%Vm$!#5b=!#5Z$;GQ!#Ok,!$@L%!#5D'88!+R8%!#5G$8Q!#5:$5!#]u8!+18$;SO2!#Z%+!u'4!uj$5MfG!#]g;H!#4}%!#4U=!#4M$;M!#4P%3R!x\1!$@%%R!$@%/!tj$!$@%&;!$@%?R!#pe?;!$@%2!}h/!$@5|!+50L!$@54!#5~:!v-%3R!$@5K!#6+,Ef0f9fAO8!#6&X!$?e$!#qA-:UQ!#f}+i393TT!#kd$9i3:3TT!#kD$:!#kqAZi3;3TL6!sS$;i3<3TL5!s3$<!$?`Q!sF3!uo%Y!t4'=5work!|#%=!|,%!s+$7i3>4tbl!s@%>i3?4re!#>p%?!$?`~!$?`S!y'%Y!s+$Z!wN-!$?U0!+4j,Q!'z;d1!'z;,;UO1S;VQ16Q!s1%WQ15Q;WQ17!s7&X!#n],;VQ;WQ;XQ22!sD&YQ3e!s1&Z!#n]%!s4%[!#n]9!si+;YQ!sY%;[O!'z;~!'z;CO!$C9-!+9QVQ:W!s_WQ!$=AA!#=#AQ4BQ4C!#33$!#pP+!+X~F!+Wp$!$'OC4JQ!+Vv';\Q!+Vd%!$AZ-:[!s<'!#6qB!+Ar$!#5Y7!+Ag+S;!$>{34N!$>{+!$%j[!+Zh,!#Z4H3~!#Z4$!$:q'!#ASG!&Q\&4I!#T'+1!$9v2!$&0'!vz+!$8c-!+Af$f>!$8c$!+ZH7Q!+XK+Q!+W&,!+QP$!#VfTQ4rQ!+N_+!s:$!+NY:4tQ;\Q4xQ!+Mk;Q:\Q4{Q!+KL-!y0E1!y0=!+I?+!y0,{Q!+G$E!+F2$!s{9!+F#+!+Em$!$3Q/!uI4O3Q!$33&!ue51!+T`0!s>$j!&$v$!x$M!#b5P!+WfIe!#?a+!#o='m!${9Y!+WL3;IQ!+V;H!yp-!#N/'!$2]-1k!$6N%;!-_-%;!-_-&Q:dQ!$3981mO1f3O3S;_O2Q;_!#<>'!#Ah$!$3,3n0112901!+r9$!sJ$9!#<V&Jp!+|{&!#@}$@3_H9pB013@i3A3_H!#?4$A!#@C1!$X]2ii3B3CB!$-r$B!sSEC3CB!#B4$C!#@}1!sS6D3CB!#BT$D!sSEE3_H7!sS$E!sSEF3_H!#C%$F!sSEG3_H!#CI$G!sSEH3_H!$2,$H!sSEI3_H!vY%I!sSEJ3_H!vY%J!sSEK3_H!vY%K!sSC!s+$j!sLH!%FYBi!yt&!s%$g02[c!-JQ%r!-JQ7eQ1OfrO1fQO6i3L4HW!x]&Li3M4HWF!s4%M!ymEN3H!#Hn%N!sSEO4HLs!sT%O!sTEP4Hh1'!sT$P!w>EQ4Hnd!t&%Q!sTER4Hnl!sT%R!sTES4Hb!+te$3S!sTET4HC!/QQ$3T!sTEU2E!sR%U!sREV3HR!sS%V!sSEW3HC!sS%W!ySCi3X3HA!sS%Xi3Y3Hb!s3%Y!wlEZ3Hh!sS%Z!sSE[4HC!$;S%[!sTC!s+%!sLC!$ic'!s;%!sC%!u]$!sF$:!s+$!#e&$!#?O$!+gN$0O3i3\3w_si3]3w_ci3^3w_rn0112701013113\13]13!$Qe$0i3_1u!u1$_!tc%Q1KQ1\!$=1%2:i3`2w!uR%`S;`!#k/$NQ;!$i-$6!u?&101125010321!/]<5fNO!#8}$5!#NU/!/^O'eQ2Hg02\Cp,1c!/cP+rfRO5O6Q2FQ5!&Jz&!+&[%S;aQ1kQ18!$Y#$;b!#Y@&bQ;a!s2%g02^7!sH'!#_G0!$^%8!#}%&!#?5Y:FQ!$\&^X!$\&0!$[?$Q!%$B`f!$zv&!$Zy'4!s7&!$Zy'8?!$Zs6!#b#:1pQ1sQ!/n?+!/oF%f2f6O6!#@-%4O!#;P$Hi3a3Hnd!s3$a!}c2!$E$5b3Hnl!sS$b!sSC!sL$I!sLHJ!sLHK!sLG!#:s3!sL9l!sL?!#:s,!#VK$2B!$Sk$g02^WQ1IO1S;cO1Q17Q;!&uZ$2EO2Q2GQ1HQ;cg02`:!/vv%2a]!s0$O4O!/hb,eQ1aep!}r&c3Hlt!uX$c!#6YDd3HC!#Zv$d!#6YBo").
Qed.

  Theorem codelens_next_WINV : forall w2, codelens_next flush (mkW s c r) = Some w2 ->
    WINV w2 /\ is_mode (w_s w2) = LEN_.
  Proof.
    intros w2 HN. pose proof codelens_facts as (HCL & Hlt & F). rewrite codelens_next_eq in HN.
    destruct (codelens_while 321 (mkW s c r)) as [u [s1 c1 r1] | w1 | rc w1]; [|discriminate HN|discriminate HN].
    destruct F as [Hm1 | (-> & HCL1 & Hh1 & Hb1 & HA1)]; [rewrite Hm1 in HN; discriminate HN|].
    pose proof HCL1 as (HC1 & HR1 & E1 & HCm1 & Hbx1 & Hnl1 & Hnd1 & Hh1' & HLs1 & HT1 & HWF1 & HWB1).
    rewrite E1 in HN. change (CODELENS =? BAD) with false in HN. cbv iota in HN.
    pose proof HC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CB1 & CB2 & CB3 & _ & _).
    unfold cl_post_next in HN. destruct (arr_get (is_lens s1) 256 =? 0); [discriminate HN|].
    pose proof (inflate_table_TBLg LENS (is_lens s1) 0 (is_nlen s1) (is_codes s1) 0 9 (is_work s1)
                  ltac:(lia) ltac:(rewrite CB2; lia) ltac:(intros i Hi; apply HLs1; lia)
                  ltac:(cbn [ty_ok]; rewrite NC_lens_list by lia; lia) ltac:(lia) ltac:(lia) ltac:(cbn [it_room]; unfold ENOUGH_LENS; rewrite CB3; lia)) as TL.
    destruct (inflate_table LENS (is_lens s1) 0 (is_nlen s1) (is_codes s1) 0 9 (is_work s1)) as [[[[retL tblL] nextL] lenbitsL] workL].
    destruct TL as [[TL5 TL6] TL].
    destruct (Z.eqb_spec retL 0) as [RL0|RL0]; cbn [negb] in HN; [|discriminate HN].
    specialize (TL RL0). destruct TL as (TL1 & TL2 & TL3 & TL4). cbn [it_room] in TL2. unfold ENOUGH_LENS in TL2.
    cbv zeta in HN. unfold cl_tab1 in HN. sacc_in HN.
    pose proof (inflate_table_TBLg DISTS (is_lens s1) (is_nlen s1) (is_ndist s1) tblL nextL 6 workL
                  ltac:(lia) ltac:(rewrite TL6, CB2; lia) ltac:(intros i Hi; apply HLs1; lia)
                  ltac:(cbn [ty_ok]; rewrite NC_lens_list by lia; lia) ltac:(lia) ltac:(lia) ltac:(cbn [it_room]; unfold ENOUGH_DISTS; rewrite TL5, CB3; lia)) as TD.
    destruct (inflate_table DISTS (is_lens s1) (is_nlen s1) (is_ndist s1) tblL nextL 6 workL) as [[[[retD tblD] nextD] distbitsD] workD].
    destruct TD as [[TD5 TD6] TD].
    destruct (Z.eqb_spec retD 0) as [RD0|RD0]; cbn [negb] in HN; [|discriminate HN].
    destruct (flush =? Z_TREES); [discriminate HN|].
    specialize (TD RD0). destruct TD as (TD1 & TD2 & TD3 & TD4). cbn [it_room] in TD2. unfold ENOUGH_DISTS in TD2.
    apply some_inj in HN. subst w2. unfold cl_tab2. cbn [w_s]. split.
    - winv_split.
      + core_keep HC1; [rewrite TD6, TL6; reflexivity | rewrite TD5, TL5; reflexivity | apply CORE_length; exact HC1].
      + eapply REGS_cview; [apply REGS_ret; apply REGS_ret; exact HR1|reflexivity|reflexivity].
      + split; [common_keep HCm1|]. split; [exact Hb1|]. unfold tables. sacc. split.
        * cbn [cpok]. split; [lia|]. exists (nextL - 0). split; [lia|].
          apply (TBLg_ext LENS (fun x => arr_get tblL (0 + x))); [|exact TL3]. intros x Hx. apply TD4. lia.
        * cbn [cpok]. split; [lia|]. exists (nextD - nextL). split; [lia|]. exact TD3.
      + exact HWF1.
      + exact HWB1.
    - sacc. reflexivity.
  Qed.
End Codelens2.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem WINV_codelens_chain : forall flush w, WINV w -> ATY (w_s w) -> is_mode (w_s w) = CODELENS ->
  codelens_chain flush w = true.
Proof.
  intros flush [s c r] HW HA E. cbn [w_s] in HA, E. unfold codelens_chain.
  rewrite (WINV_codelens_okb s c r HW HA E).
  destruct (codelens_next flush (mkW s c r)) as [w2|] eqn:HN; [|reflexivity].
  destruct (codelens_next_WINV flush s c r HW HA E w2 HN) as [HW2 E2]. exact (WINV_len__chain w2 HW2 E2).
Qed.

Theorem WINV_lenlens_chain : forall flush w, WINV w -> ATY (w_s w) -> is_mode (w_s w) = LENLENS ->
  lenlens_chain flush w = true.
Proof.
  intros flush [s c r] HW HA E. cbn [w_s] in HA, E. unfold lenlens_chain.
  rewrite (WINV_lenlens_okb s c r HW HA E).
  destruct (lenlens_next (mkW s c r)) as [w2|] eqn:HN; [|reflexivity].
  destruct (lenlens_next_WINV s c r HW HA E w2 HN) as (HW2 & HA2 & E2). exact (WINV_codelens_chain flush w2 HW2 HA2 E2).
Qed.

Lemma table_next_ATY : forall w w2, ATY (w_s w) -> table_next w = Some w2 -> ATY (w_s w2).
Proof.
  intros w w2 HA HN. unfold table_next in HN.
  pose proof (NEEDBITS_aty 14 w HA) as A1.
  destruct (NEEDBITS 14 w) as [u [s1 c1 r1] | w1 | rc w1]; [|discriminate HN|discriminate HN].
  unfold ATYr, wof in A1. cbn [w_s] in A1.
  destruct (_ || _); [discriminate HN|]. apply some_inj in HN. subst w2. unfold tb_s2, tb_s. cbn [w_s].
  apply (ATY_same s1 _ A1); reflexivity.
Qed.

Theorem WINV_table_chain : forall flush w, WINV w -> ATY (w_s w) -> is_mode (w_s w) = TABLE ->
  table_chain flush w = true.
Proof.
  intros flush w HW HA E. unfold table_chain.
  destruct (table_next w) as [w2|] eqn:HN; [|reflexivity].
  destruct (table_next_WINV w w2 HW E HN) as [HW2 E2].
  exact (WINV_lenlens_chain flush w2 HW2 (table_next_ATY w w2 HA HN) E2).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem okL_WINV : forall flush w, WINV w -> ATY (w_s w) -> RefInflateArms.okL flush w = true.
Proof.
  intros flush w HW HA. unfold RefInflateArms.okL. cbv zeta.
  destruct (Z.eqb_spec (is_mode (w_s w)) DICT) as [E1|N1]; [reflexivity|].
  destruct (Z.eqb_spec (is_mode (w_s w)) MEM) as [E2|N2]; [reflexivity|].
  destruct (Z.eqb_spec (is_mode (w_s w)) SYNC) as [E3|N3]; [reflexivity|]. cbn [orb].
  rewrite (WINV_leave_okb w HW N1 N2). cbn [andb].
  destruct (Z.eqb_spec (is_mode (w_s w)) DISTEXT) as [E4|N4]; [exact (WINV_distext_chain w HW E4)|].
  destruct (Z.eqb_spec (is_mode (w_s w)) DIST) as [E5|N5]; [exact (WINV_dist_chain w HW E5)|].
  destruct (Z.eqb_spec (is_mode (w_s w)) LENEXT) as [E6|N6]; [exact (WINV_lenext_chain w HW E6)|].
  destruct (Z.eqb_spec (is_mode (w_s w)) MATCH) as [E7|N7]; [exact (WINV_match_okb w HW E7)|].
  destruct (Z.eqb_spec (is_mode (w_s w)) LEN) as [E8|N8]; [exact (WINV_len_chain w HW E8)|].
  destruct (Z.eqb_spec (is_mode (w_s w)) LEN_) as [E9|N9]; [exact (WINV_len__chain w HW E9)|].
  destruct (Z.eqb_spec (is_mode (w_s w)) TABLE) as [E10|N10]; [exact (WINV_table_chain flush w HW HA E10)|].
  destruct (Z.eqb_spec (is_mode (w_s w)) LENLENS) as [E11|N11]; [exact (WINV_lenlens_chain flush w HW HA E11)|].
  destruct (Z.eqb_spec (is_mode (w_s w)) CODELENS) as [E12|N12]; [exact (WINV_codelens_chain flush w HW HA E12)|].
  reflexivity.
Qed.

(* [comment removed for export] *)

