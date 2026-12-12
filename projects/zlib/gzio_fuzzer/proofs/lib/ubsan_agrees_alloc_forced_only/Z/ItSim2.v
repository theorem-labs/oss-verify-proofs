(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/ItSim2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ModelRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItGen.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItMath.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItSort.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItSimPre.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItSim1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ItSim2 () := KReplay.lz_vm "#$T5I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z8Inftrees4ItSt00!tE,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!t|?1!s`>tC!u@k6ItDefs2NZC:!symSim24Trip3StM!tzoMath:root_rang!v_A2!sD=8positive03!sKG1!u9s9MAXL_spec!x7s4MAXL!zM82eq00!t=s1W!|bu6ItStep!t{n!t%+7it_step!{Rx1X!}h<3add!w[29Datatypes4bool!wau8fails_atK!tGA2!tGmZIface3arr!x%u5t_tbl!vCs6applyw!s}s;trip_writes!v%u6t_work!t#xhuff!#9Sshf!x~xlen!x~tlen_at!vyxdrop!#8=s!s{p!t|/nex!#?Ls4noff!t|xused!t|t!s{w;fill!~x&!#7?A1K!vHt!#F,$1!}Dxsym!xIxcu!#9Em!xI'!s{p!#4B/o!#9Cs3!szp!#=:$7arr!#6>o!#BA+t_count!#G~F2!uMxge!#4goSim13REM!zBtwsymC!#Hx68eq_ind_!{]pMath;!#:|$!#K?w3OFF!t~s<!t~&range!wFtMINL!u$trank!w%{7!t'&!u's:curr!w'&!#L0;sub!#MLw8used_bnd!tI=mu!#Inl8!tI$Pre;NZ_le_cod!#Hqm!#Dt&islongC4!uH&9micromega;ZifyClasses7rew_iff!#P#;3nat00C!sE;6lengthK!se@2!sEA!#\S<6of_nat!u:B5mkrel!#4t77iff_sym!t034Znat5Nat2Z7inj_iffK!#WV:1!sc>9is_nonneg!u:<>pow_po!sND3pow!#Y&74True!#`R=:pow!t'&!#CS<list01I!vg5:ZM!vr,!t#$!z:$!#b,3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKin!#XC=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!}T=!v>%!uvG3!sj<6option02!wk<8B!sl&C!z\@CZ!sT$Checker_sound!sXA=!sX0C!zP<4find!#:nr8OFF_mono!wGE3!#4i76!#B_$!tfxstep!#=WsOFF!#5:&!t%r5NZ_eq!#53A2K!x{@!#53/2!|KD5Psatz06!sOK!tLO1!#69?3!sD@1!#4{<pro!#rI>3ltb!#@Pm!#N$%8it_matc!#>@<!tf%!#=z<3le!tfm!#NA%5wrap8!udyextra!t%u7it_base!#BH;4andb!vd=eq!vdt6wrap16!#[Ht!#pk&2!uc=neg!zlv<it_incr_back!vj<4la!#6vn!vk-3!#Vks5shl3!#Wixset!{Myfil!#Mbl<InflateState9code_pac!#nVu=it_not_enough!#Ky<shiftl!tNu@it_subtable_curr!}N}3!t%}!$$ToDefs5entry!s|oSim19fill_list!#6p<div!xt=to_na!#nzthere!#XPw>!#m%,_eq!u/oMath8last_iff!#Fi73iff!vi<8eqb_spec!#A0;7reflec!#WM4!t+%5proj!#CxK4!#H~=3Pol01!$1f?3!#NUH!#OGE4!spI5!#W^73and01!w39no!{;=6eq_d!w146Specif7sum!$+U%!w-<!#P;F7!#X575False!#UrG9!{ix:wsym_fact!#_rs4LofS!u'x9trip_tail!#>Br;!#qT%_set!#eKxcnt!#Q@p!#e-'7LofS_ll!#4ur!#nz'tep!$:>8or!|+:6eq!#z<o!#:G%:!#B-%!#7Zn5ItGen:shl32_pow2!t$r;wrap8_small!ypx7hf!yoq!u-%<!#L~$!u/~8REM_self!u0w32!u0~8entry!zDo!$+^+x_ty!s}u5x_max!s~u6x_len!$;xu:!t#%_of!$<}vx_roo!$9&vx_mas!#NNu5t_mi!$+jvx_table".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Trip.
  Variable ty : codetype.
Variable lens : arr.
Variable lens_ofs : Z.
Variable codes : Z.
Variable ll : list Z.
Variable wl : list Z.
Variable table : Z.
Variable root : Z.
  Hypothesis Hcodes : 0 <= codes <= 288.
  Hypothesis Hlens : forall i, lens_ofs <= i < lens_ofs + codes -> 0 <= arr_get lens i <= 15.
  Hypothesis Ell : ll = lens_list lens lens_ofs codes.
  Hypothesis Ewl : wl = wl_of ll.
  Hypothesis Hroot : MINL wl <= root <= MAXL wl.
  Hypothesis HM1 : 1 <= MAXL wl.
  Hypothesis HK : TM wl (MAXL wl) <= 2 ^ MAXL wl.
  Hypothesis Hty : ty = CODES -> codes <= 19.
  #[local] Set Default Proof Using "Hcodes Hlens Ell Ewl Hroot HM1 HK Hty".

  Let HW := HW lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl.
  Let HL := HL lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl.

  Local Notation W := (W wl).
  Local Notation NZ := (NZ wl).
  Local Notation MAXL := (MAXL wl).
  Local Notation len_at := (len_at wl).
  Local Notation rank_at := (rank_at wl).
  Local Notation code := (code wl).
  Local Notation hf := (hf wl).
  Local Notation Pfx := (Pfx wl root).
  Local Notation islong := (islong wl root).
  Local Notation newtable := (newtable wl root).
  Local Notation noff := (noff wl root).
  Local Notation curr := (curr wl root).
  Local Notation used := (used wl root).
  Local Notation drop := (drop wl root).
  Local Notation low := (low wl root).
  Local Notation wsym := (wsym wl ll).
  Local Notation REM := (REM wl).

  Definition X : ItCtx := mkItCtx ty lens lens_ofs table root MAXL (2 ^ root - 1).

  Definition StM (k : Z) (st : ItSt) : Prop :=
    t_huff st = hf k /\ t_sym st = k /\ t_len st = len_at k /\
    t_next st = table + noff k /\ t_curr st = curr k /\ t_drop st = drop k /\
    t_low st = low k /\ t_used st = used k /\
    arr_len (t_count st) = 16 /\
    (forall l, 1 <= l <= 15 -> arr_get (t_count st) l = REM k l) /\
    (forall j, 0 <= j < NZ -> arr_get (t_work st) j = wsym j).

  Let Hll' := ItSimPre.Hll lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl.

  Lemma wsym_facts : forall k, 0 <= k < NZ -> 0 <= wsym k < codes /\ LofS ll (wsym k) = len_at k.
  Proof.
    intros k Hk. pose proof (wsym_spec ll Hll' k) as WS. rewrite <- Ewl in WS.
    rewrite (NC_ll lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl) in WS. apply WS. exact Hk.
  Qed.

  Lemma entry_eq : forall work k, 0 <= k < NZ ->
    (if wsym k + 1 <? it_match ty then (0, wsym k)
     else if it_match ty <=? wsym k
          then (wrap8 (it_extra ty work (wsym k - it_match ty)), it_base ty work (wsym k - it_match ty))
          else (96, 0)) = entry ty (wsym k).
  Proof.
    intros work k Hk. pose proof (wsym_facts k Hk) as [R _].
    destruct ty; cbn [it_match it_extra it_base entry].
    - specialize (Hty eq_refl). destruct (Z.ltb_spec (wsym k + 1) 20); [reflexivity|lia].
    - destruct (Z.ltb_spec (wsym k + 1) 257); [reflexivity|].
      destruct (Z.leb_spec 257 (wsym k)); [|reflexivity].
      unfold lext_a, lbase_a. rewrite !arr_get_of_list_nth by lia. reflexivity.
    - destruct (Z.ltb_spec (wsym k + 1) 0); [lia|]. destruct (Z.leb_spec 0 (wsym k)); [|lia].
      unfold dext_a, dbase_a. rewrite Z.sub_0_r. rewrite !arr_get_of_list_nth by lia. reflexivity.
  Qed.

  Lemma hf_step : forall k, 0 <= k < NZ ->
    (if negb (it_incr_back (hf k) (len_at k) =? 0)
     then Z.land (hf k) (it_incr_back (hf k) (len_at k) - 1) + it_incr_back (hf k) (len_at k)
     else 0) = hf (k + 1).
  Proof.
    intros k Hk. rewrite (hf_spec wl HW HL HK k Hk).
    pose proof (len_at_spec wl HW HL k Hk) as [L _]. pose proof (code_nonneg wl HW HL k Hk).
    pose proof (code_bound wl HW HL HK k Hk).
    rewrite huff_update by lia.
    unfold ItDefs.hf. destruct (Z.eqb_spec (k + 1) 0); [lia|]. replace (k + 1 - 1) with k by lia. reflexivity.
  Qed.

  Lemma REM_self : forall k, 0 <= k < NZ -> REM k (len_at k) = W (len_at k) - rank_at k.
  Proof. intros k Hk. unfold ItSim1.REM. rewrite Z.ltb_irrefl, Z.eqb_refl. reflexivity. Qed.

  Lemma cnt_step : forall cnt k, 0 <= k -> k + 1 < NZ -> arr_len cnt = 16 ->
    (forall l, 1 <= l <= 15 -> arr_get cnt l = REM k l) ->
    forall l, 1 <= l <= 15 -> arr_get (arr_set cnt (len_at k) (W (len_at k) - rank_at k - 1)) l = REM (k + 1) l.
  Proof.
    intros cnt k Hk Hk1 HLc Hc l Hl. pose proof (len_at_spec wl HW HL k ltac:(lia)) as [L1 _].
    rewrite arr_get_set. unfold arr_inb. rewrite HLc.
    destruct (len_at_step wl HW HL k Hk Hk1) as [[A [B C]]|[A [B [C D]]]]; unfold ItSim1.REM; rewrite ?B, ?C.
    - destruct (Z.eqb_spec (len_at k) l) as [<-|NE].
      + destruct (Z.leb_spec 0 (len_at k)); [|lia]. destruct (Z.ltb_spec (len_at k) 16); [|lia]. cbn [andb].
        rewrite Z.ltb_irrefl, Z.eqb_refl. lia.
      + cbn [andb]. rewrite Hc by lia. unfold ItSim1.REM.
        destruct (Z.ltb_spec l (len_at k)), (Z.eqb_spec l (len_at k)); try lia; reflexivity.
    - destruct (Z.eqb_spec (len_at k) l) as [<-|NE].
      + destruct (Z.leb_spec 0 (len_at k)); [|lia]. destruct (Z.ltb_spec (len_at k) 16); [|lia]. cbn [andb].
        destruct (Z.ltb_spec (len_at k) (len_at (k + 1))); [|lia]. lia.
      + cbn [andb]. rewrite Hc by lia. unfold ItSim1.REM.
        destruct (Z.ltb_spec l (len_at k)), (Z.eqb_spec l (len_at k)), (Z.ltb_spec l (len_at (k + 1))), (Z.eqb_spec l (len_at (k + 1))); try lia; try reflexivity.
        all: try (rewrite D by lia; reflexivity). all: subst; lia.
  Qed.

  Lemma low_val : forall k, 0 <= k < NZ -> islong k = true -> Z.land (hf k) (2 ^ root - 1) = rev root (Pfx k).
  Proof.
    intros k Hk HLg. pose proof (root_range wl HW HL root Hroot HM1) as RR.
    pose proof HLg as HLg'. unfold ItDefs.islong in HLg'. apply Z.ltb_lt in HLg'.
    rewrite (hf_spec wl HW HL HK k Hk). rewrite land_ones' by lia.
    pose proof (len_at_spec wl HW HL k Hk) as [L _]. pose proof (code_nonneg wl HW HL k Hk).
    rewrite rev_mod by lia. rewrite (Pfx_code wl HW HL root Hroot HM1 k Hk HLg). reflexivity.
  Qed.

  Lemma newtable_test : forall k, 0 <= k -> k + 1 < NZ ->
    (root <? len_at (k + 1)) && negb (Z.land (hf (k + 1)) (2 ^ root - 1) =? low k) = newtable (k + 1).
  Proof.
    intros k Hk Hk1. pose proof (root_range wl HW HL root Hroot HM1) as RR.
    unfold ItDefs.newtable. replace (k + 1 - 1) with k by lia.
    destruct (islong (k + 1)) eqn:HL1.
    2:{ unfold ItDefs.islong in HL1. rewrite HL1. reflexivity. }
    pose proof HL1 as HL1'. unfold ItDefs.islong in HL1'. rewrite HL1'. cbn [andb].
    rewrite (low_val (k + 1)) by (lia || exact HL1).
    pose proof (rev_bound root (Pfx (k + 1)) ltac:(lia)) as RB.
    pose proof (Pfx_bound wl HW HL root Hroot HM1 HK (k + 1) ltac:(lia)). pose proof (Pfx_nonneg wl HW HL root Hroot HM1 (k + 1) ltac:(lia)).
    unfold ItDefs.low. destruct (islong k) eqn:HL0; cbn [negb orb].
    - pose proof (Pfx_bound wl HW HL root Hroot HM1 HK k ltac:(lia)). pose proof (Pfx_nonneg wl HW HL root Hroot HM1 k ltac:(lia)).
      destruct (Z.eqb_spec (Pfx (k + 1)) (Pfx k)) as [E|NE].
      + rewrite E, Z.eqb_refl. reflexivity.
      + destruct (Z.eqb_spec (rev root (Pfx (k + 1))) (rev root (Pfx k))) as [E2|NE2]; [|reflexivity].
        exfalso. apply NE. apply (rev_inj root); lia || exact E2.
    - pose proof (pow2_le_15 root ltac:(lia)). destruct (Z.eqb_spec (rev root (Pfx (k + 1))) 4294967295); [lia|reflexivity].
  Qed.

  Lemma drop0_root : forall k, (if drop k =? 0 then root else drop k) = root.
  Proof.
    intros k. pose proof (root_range wl HW HL root Hroot HM1). unfold ItDefs.drop.
    destruct (islong k); [destruct (Z.eqb_spec root 0); lia | rewrite Z.eqb_refl; reflexivity].
  Qed.

  Lemma drop_low_new : forall k, newtable (k + 1) = true ->
    drop (k + 1) = root /\ low (k + 1) = rev root (Pfx (k + 1)).
  Proof.
    intros k HN. pose proof (newtable_long wl HW HL root Hroot HM1 (k + 1) HN) as HLg.
    unfold ItDefs.drop, ItDefs.low. rewrite HLg. split; reflexivity.
  Qed.

  Lemma drop_low_same : forall k, 0 <= k -> k + 1 < NZ -> newtable (k + 1) = false ->
    drop (k + 1) = drop k /\ low (k + 1) = low k.
  Proof.
    intros k Hk Hk1 HN. unfold ItDefs.drop, ItDefs.low. destruct (islong (k + 1)) eqn:HL1.
    - destruct (not_newtable wl HW HL root Hroot HM1 k Hk Hk1 HN HL1) as [HL0 HP]. rewrite HL0, HP. split; reflexivity.
    - destruct (islong k) eqn:HL0; [|split; reflexivity].
      rewrite (islong_mono wl HW HL root Hroot HM1 k (k + 1) ltac:(lia) Hk1 HL0) in HL1. discriminate HL1.
  Qed.

  Lemma used_bnd : forall k, 0 <= k < NZ -> 0 <= used k <= 32768 * (k + 1).
  Proof.
    intros k Hk. pose proof (root_range wl HW HL root Hroot HM1) as RR.
    remember (Z.to_nat k) as n eqn:Hn. revert k Hk Hn.
    induction n as [|n IH]; intros k Hk Hn.
    - replace k with 0 by lia. unfold ItDefs.used. rewrite (lay_0 wl HW HL root Hroot HM1). cbn [snd]. pose proof (pow2_le_15 root ltac:(lia)). lia.
    - specialize (IH (k - 1) ltac:(lia) ltac:(lia)). replace k with (k - 1 + 1) by lia.
      destruct (newtable (k - 1 + 1)) eqn:HN.
      + pose proof (lay_S_new wl HW HL root Hroot HM1 (k - 1) ltac:(lia) HN) as [_ [_ E]]. rewrite E.
        pose proof (curr_range wl HW HL root Hroot HM1 (k - 1 + 1) ltac:(lia)) as [C _].
        pose proof (pow2_le_15 (curr (k - 1 + 1)) ltac:(lia)). lia.
      + pose proof (lay_same_proj wl HW HL root Hroot HM1 (k - 1) ltac:(lia) HN) as [_ [_ E]]. rewrite E. lia.
  Qed.

  Lemma fill_writes_eq : forall k,
    fill_writes wl ll root ty table k =
    fill_list (here wl ll root ty k) (2 ^ (len_at k - drop k)) (table + noff k + hf k / 2 ^ drop k)
              (Z.to_nat (2 ^ (curr k - (len_at k - drop k)))).
  Proof. intros k. reflexivity. Qed.

  Ltac redst := cbv beta iota zeta delta [t_huff t_sym t_len t_next t_curr t_drop t_low t_used t_min t_count t_tbl t_work
                                          x_ty x_lens x_lens_ofs x_table x_root x_max x_mask X].

  Lemma trip_tail : forall k LEN cnt' tbl work, 0 <= k -> k + 1 < NZ -> LEN = len_at (k + 1) ->
    arr_len cnt' = 16 -> (forall l, 1 <= l <= 15 -> arr_get cnt' l = REM (k + 1) l) ->
    (forall j, 0 <= j < NZ -> arr_get work j = wsym j) ->
    match
      (if (root <? LEN) && negb (Z.land (hf (k + 1)) (2 ^ root - 1) =? low k)
       then
        if it_not_enough ty
             (wrap32 (used k + Z.shiftl 1 (it_subtable_curr cnt' (LEN) (if drop k =? 0 then root else drop k) MAXL)))
        then
         ItFail
           {| t_huff := hf (k + 1); t_sym := k + 1; t_len := LEN;
              t_next := table + noff k + 2 ^ curr k;
              t_curr := it_subtable_curr cnt' (LEN) (if drop k =? 0 then root else drop k) MAXL;
              t_drop := if drop k =? 0 then root else drop k;
              t_low := low k;
              t_used := wrap32 (used k + Z.shiftl 1 (it_subtable_curr cnt' (LEN) (if drop k =? 0 then root else drop k) MAXL));
              t_min := 2 ^ curr k; t_count := cnt';
              t_tbl := applyw (fill_writes wl ll root ty table k) tbl; t_work := work |}
        else
         ItCont
           {| t_huff := hf (k + 1); t_sym := k + 1; t_len := LEN;
              t_next := table + noff k + 2 ^ curr k;
              t_curr := it_subtable_curr cnt' (LEN) (if drop k =? 0 then root else drop k) MAXL;
              t_drop := if drop k =? 0 then root else drop k;
              t_low := Z.land (hf (k + 1)) (2 ^ root - 1);
              t_used := wrap32 (used k + Z.shiftl 1 (it_subtable_curr cnt' (LEN) (if drop k =? 0 then root else drop k) MAXL));
              t_min := 2 ^ curr k; t_count := cnt';
              t_tbl := arr_set (applyw (fill_writes wl ll root ty table k) tbl)
                         (table + Z.land (hf (k + 1)) (2 ^ root - 1))
                         (code_pack (it_subtable_curr cnt' (LEN) (if drop k =? 0 then root else drop k) MAXL)
                                    root (table + noff k + 2 ^ curr k - table));
              t_work := work |}
       else
        ItCont
          {| t_huff := hf (k + 1); t_sym := k + 1; t_len := LEN;
             t_next := table + noff k; t_curr := curr k; t_drop := drop k; t_low := low k; t_used := used k;
             t_min := 2 ^ curr k; t_count := cnt';
             t_tbl := applyw (fill_writes wl ll root ty table k) tbl; t_work := work |})
    with
    | ItCont st' => k + 1 < NZ /\ fails_at wl root ty k = false /\ StM (k + 1) st' /\
                    t_tbl st' = applyw (trip_writes wl ll root ty table k) tbl /\ t_work st' = work
    | ItBreak st' => k + 1 = NZ /\ t_huff st' = hf NZ /\ t_len st' = len_at k /\ t_drop st' = drop k /\
                     t_next st' = table + noff k /\ t_used st' = used k /\
                     t_tbl st' = applyw (fill_writes wl ll root ty table k) tbl /\ t_work st' = work
    | ItFail st' => k + 1 < NZ /\ fails_at wl root ty k = true /\
                    t_tbl st' = applyw (fill_writes wl ll root ty table k) tbl /\ t_work st' = work
    end.
  Proof.
    intros k LEN cnt' tbl work Hk Hk1 ELEN Lc' Hc' Hw. subst LEN. pose proof (root_range wl HW HL root Hroot HM1) as RR.
    rewrite (newtable_test k Hk Hk1). rewrite drop0_root.
    unfold ItDefs.fails_at, ItDefs.trip_writes, ItDefs.link_writes.
    destruct (Z.ltb_spec (k + 1) NZ); [|lia]. cbn [andb].
    destruct (newtable (k + 1)) eqn:HN; cbn [andb].
    -
      pose proof (lay_S_new wl HW HL root Hroot HM1 k Hk HN) as [En [Ecu Eus]].
      pose proof (drop_low_new k HN) as [Edr Elo].
      pose proof (newtable_long wl HW HL root Hroot HM1 (k + 1) HN) as HLg.
      rewrite (subtable_curr_spec wl HW HL root Hroot HM1 cnt' (k + 1) ltac:(lia) HN) by (intros; apply Hc'; pose proof (len_at_spec wl HW HL (k + 1) ltac:(lia)); lia).
      rewrite <- Ecu.
      pose proof (curr_range wl HW HL root Hroot HM1 (k + 1) ltac:(lia)) as [C1 _].
      pose proof (used_bnd k ltac:(lia)) as UB. pose proof (NZ_le_codes lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl) as NZC.
      pose proof (pow2_le_15 (curr (k + 1)) ltac:(lia)).
      rewrite Z.shiftl_1_l. rewrite (wrap32_small (used k + 2 ^ curr (k + 1))) by nia.
      rewrite <- Eus. rewrite (low_val (k + 1) ltac:(lia) HLg).
      destruct (it_not_enough ty (used (k + 1))) eqn:NE; cbn [negb].
      + cbn [t_tbl t_work]. repeat split; try reflexivity; lia.
      + split; [lia|]. split; [reflexivity|]. split.
        * unfold StM. cbn [t_huff t_sym t_len t_next t_curr t_drop t_low t_used t_count t_work].
          rewrite En, Edr, Elo. repeat split; try reflexivity; try assumption; lia.
        * cbn [t_tbl t_work]. split; [|reflexivity]. rewrite applyw_snoc. rewrite En.
          replace (table + (noff k + 2 ^ curr k) - table) with (noff k + 2 ^ curr k) by lia.
          replace (table + noff k + 2 ^ curr k - table) with (noff k + 2 ^ curr k) by lia. reflexivity.
    -
      pose proof (lay_same_proj wl HW HL root Hroot HM1 k Hk HN) as [En [Ecu Eus]].
      pose proof (drop_low_same k Hk Hk1 HN) as [Edr Elo].
      split; [lia|]. split; [reflexivity|]. split.
      + unfold StM. cbn [t_huff t_sym t_len t_next t_curr t_drop t_low t_used t_count t_work].
        rewrite En, Ecu, Eus, Edr, Elo. repeat split; try reflexivity; try assumption; lia.
      + cbn [t_tbl t_work]. rewrite app_nil_r. split; reflexivity.
  Qed.

  Lemma trip_spec : forall k st, 0 <= k < NZ -> StM k st ->
    match it_step X st with
    | ItBreak st' => k + 1 = NZ /\ t_huff st' = hf NZ /\ t_len st' = len_at k /\ t_drop st' = drop k /\
                     t_next st' = table + noff k /\ t_used st' = used k /\
                     t_tbl st' = applyw (fill_writes wl ll root ty table k) (t_tbl st) /\ t_work st' = t_work st
    | ItFail st' => k + 1 < NZ /\ fails_at wl root ty k = true /\
                    t_tbl st' = applyw (fill_writes wl ll root ty table k) (t_tbl st) /\ t_work st' = t_work st
    | ItCont st' => k + 1 < NZ /\ fails_at wl root ty k = false /\ StM (k + 1) st' /\
                    t_tbl st' = applyw (trip_writes wl ll root ty table k) (t_tbl st) /\ t_work st' = t_work st
    end.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ItSim2 ()) [] "#1;up%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g0000S10g000NS11g001gS12g002BS13g002^S14f1O2S15g003<S16f1g003XS17p,2wlO1O2O2g004kS18f2f1!s4$6D!sD$p,2HWp,2HLp,4rootp,5H!s-%3HM1O6Q12Q!t9$7_S19g008=S1:O1!sU&O2Q13!s2&Q!sF%bS1;Q!s%&:O1O1S1<!s,%=O2S1>!tM$9G!tM2O3!t8$2Q13Q14g00:aS1?!u8+S1@!s@$!s8'Q1=O2O2S1A!sZ$0Q16!sC,f0!t2$<6S1BQ!v^$<PS1C!sD$f1O2Q14O3S1DpB1000i201lpB1120!t1$9!u,$!st,!uY$!s=,!sm%!sE/O2!so%O2S1EO!u;%AQ1Eg00=bS1Fp-0g00?=S1Gg00@WS1Hf5!sN&6g00AnS1If7!t1'O2S1JQ!x+-S1K!sR$Bg00BKS1Lg00BkS1M!va&!w~&2tyf7O4S1Ng00DDS1O!vr&8Q1Jf0!t?&Bg00DdS1Pg00F8S1Qf0O1g00GPS1Rg00HgS1S!wb'l!t+0p,5tablef7O6Q1Qf6!us$3Q1BQ!su$JCS1Tf0O1Q1T!sC$3S1UO2!s$%!tK%!wp$!uS/3!s>+g00K\S1V!t^&M5S1W!w1&!v%/XO3S1Y!s\/NHS1Z!s\&O`S1[!xV%7!tj%!sN,Q7S1\!sN&RPS1]!v]/f7O3!sU1SeS1^!uD%I!up'g00U>S1_!s`4!t92VSS1`!t9&WlS1a!t9=PQ!wI%Q!wD$YAS1b!wDRUO2S1c!w-'!w2+!yJ&Q1LQ!y$$Z]S1dO3Q!sQ%i211xi223st'n01121000311122!s'%0122f0!{/%Q11Q18f:!y[%Fp-0Q1GQ1H!|Z%2!}2$If<!{#/e!w|1f!t[-!zu6<O4S1gQ!zp/e!zp,!vC0Q!z\D<!v>%2!z\/Q!zW,2!zW%h!zW6e!zW4!z#,Q!yz%Q!yu'<!xb0Q!yp%Q!yk2<!yk0Q!yf4Q!ya2<!ya2Q!y\%Q!yW2<!yW:Q!yRD!v:3hO2S1i!yR4!wu/gQ!yM%!sL$!yA<i232SMpB1123f8!u1$!s%;P!s%'8fQg00[=S1jf;f:f9f8f7f6f5f4f3f2f1f0O<!wg0VQ1jf<!sS9O<S1kO1Q!#3<%fR!}K3\VS1lQ1kO1fR!w&0Z!s;$!xH+!s_1Q1^!sE&!w|<R!~_5]nS1m!s^$g00_GS1n!sX4!yS0!t1&]!sL>g00`\S1o!s|'b4S1p!s|@`!s|&a!s|AcHS1q!s1%d`S1r!s\$O2!#=d$f:S1sQ!s%,!#=g%tO1S1uO1S1vO1S1w!sx&0!s+$!#;s'f0O2S1xQ13f0Q!#><$yO2S1z!tJ+f_S1{!s^$rQ1jf>f=!xM7O<S1|O1f1O3g00h7S1}!wq%Tf1O3O3!#<m$!#=Y&!tS+4!tN%~Q16f0!#4>-O2S20!vD'!tM%TQ1|O1S2!t3'iKS22!|[,f1O3S2!t9+i241j!t>$4!|J/!|P'!#5x+Q1j!uI9f2!{A+6Q1IfT!#6;,24!#6;/25!}D-!#6;5TO4S26!#6;-24!#6;[TO6Q1Q!v'&7!#6?42!v#$8O!#6;3!u'0!#6;BT!#6;FT!#6;QT!#6;HT!#6;[TO6Q!v2&28O2S29!xe12Q!wq/26!#67$!sL%!#6771!#<R%!#53'|!#4n,!vB3lQ1jf?!|19O<S2:O1fU!#5-12:!w;-U!#5-3!sE%!vo<U!vo4m!sY&n!sN4!#4|0!sL%]!sL@o!sL&p!sL@`!sL&a!sL@q!s+$r!sR$O2Q!#4>-!#3r%Q!#3m-Af@!vh7O<S2;!#3m$Q!#3h&W!#3h8!#3E4!s`+2!sU1!#3#7!xC1!t[8f5O<S2<O1fV!xC3<!xC-V!xC5<!xC@V!xC7<!xC5V!xC5<!xC5V!xC5<!xC5V!xC5<!xC5V!xC;<!xCHB!xE9O<S2=!xC2X!xCL=O1S2>!xFH!#8E/2;!#8'-X!#8'-?!#8'0@!uh'!#8'8XO4S2A!#8'/?!#8'[X!#8'$!uL%B!#8'5>O3S2C!zf5!u'0!tW%!#8'<X!#8'FX!#8'QX!#8'HX!#8'[XO6Q!v2&2CO2S2D!}i3!wq/2A!#8'%!sL$!#8'El!w<$fX!~&21jfC!zx9O<S2E!vt-Y!~G5E!vP@Y!~G7E!~G5Y!~G5E!wv5Y!~G5E!~G5Y!~G5E!wk5Y!~G;E!~GHEfD!vS7O<S2F!~G2[!~GLF!#7dI!x+3!tY8f9O<S2G!x+-Z!x+5G!x+@Z!x+7G!x+5Z!x+5G!x+5Z!x+5G!x+5Z!x+5G!x+5Z!x+;G!x+HF!x-9O<S2H!x+2\!x+LHO1S2I!x/F!#7K0F!#7K-\!#7K-!#_f02!#YB-!#7K5\O4S2L!#7K/J!#7K[\!#7K%!uJ$M!#7K5IO3S2N!zO52J!#7KM\O2S2O!yQ1!#7N6\!#7NQ\!#7NH\!#7N[\O6Q!v5&2NO2S2P!}U3!wt/2L!#7N%!sL$!#7NEZ!w?$Q!v92^Q1jfG!zz9O<S2Q!v2@]!~&7Q!~&5]!~&5Q!wX5]!~&5Q!~&5]!~&5Q!wM5]!~&;Q!~&HIfH!v47O<S2R!~&2_!~&LR!#70G!wc3!tW8f=O<S2S!wc@^!wc7S!wc5^!wc5S!wc5^!wc5S!wc5^!wc5S!wc5^!wc;S!wcHJ!we9O<S2T!wc2`!wcLTO1S2U!wfD!#6e0R!#6e-`!#6e-V!#6e0W!}o,!#6e6`O4S2X!#6e/V!#6e[`!#6e%!uH$Y!#6e5UO3S2Z!z-5!u'0!tW%!#6e<`!#G2F`!#6bQ`O3O2S2[!yZ1!#6e6`!#6e[`O6Q!v5&2ZO2S2\!}43!wt/2X!#6e%!sL$!#6eE^!w?$Q!u:2mQ1jfK!zx9O<S2]!}M5a!}M5]!w$5a!}M5]!}M5a!}M5]!vr5a!}M;]!}MHMfL!uY7O<S2^!}M2c!}ML^!#62E!w-3!tU8fAO<S2_!w-5b!w-5_!w-5b!w-5_!w-5b!w-5_!w-5b!w-;_!w-HN!w09O<S2`!w-2d!w-L`O1S2a!w1B!#5S0^!#5S-d!#5S-b!#5S0c!|],!#5S6dO4S2d!#5S/b!#5S[d!#5S%!uF$e!#5S5aO3S2f!yQ5!u'0!tW%!#5S<d!#5SFd!#5SQd!#E7Hd!#5P[dO6Q!v2&2fO2S2g!|T3!wq/2d!#5P%!sL$!#5PEm!w<$!|m3!u|3\Q1jfO!{'9O<S2h!vg5e!}25h!}25e!}25h!v\5e!}2;h!}2HQfP!u37O<S2i!}22g!}2Li!#5:C!v^3!tS8fEO<S2j!v^5f!v^5j!v^5f!v^5j!v^5f!v^;j!v^HR!v`9O<S2k!v^2h!v^LkO1S2l!va@!#4h0i!#4h-h!#4h-m!#4h0n!{u,!#4h6hO4S2o!#4h/m!#4h[h!#4h%!uD$p!#4h5lO3S2q!#4h5m!#4hMh!#4hFhO3S2rO!#4kNh!#4kHh!#4k[hO6Q!v5&2qO2S2s!#4k3!wt-2o!#4k%s!#4kI\!w?$Q!ul2oQ1jfS!zt9O<S2t!|U5i!|U5t!u~5i!|U;t!|UHUfT!te7O<S2u!|U2k!|ULu!#45A!v63!tQ8fIO<S2v!v65j!v65v!v65j!v6;v!v6HV!v89O<S2w!v62l!v6LwO1S2x!v9>!#3c0u!#3c-l!#3c-y!#3c0z!zm,!#3c6lO4S2{!#3c/y!#3c[l!#3c%!uB$|!#3c5xO3S2}!#3c5y!#3cMl!#3cFlO!#AMPl!#3`Hl!#3`[lO6Q!v2&2}O2S2~!#3`3!wq-2{!#3`%~!#3`Io!w<$!{u3!u|3`Q1jfW!{#9O<S3!uh6m!|::30!|:HYfX!t?7O<S31!|:2o!|:K!s`+!|7;!uf1!tO8fMO<S32!uf5n!uf;2!ufHZ!uh9O<S33!uf2p!ufL3O1S34!ui<!~x03!$DB/p!~x-35!~x036!z,,!~x7pO4S37!~x/35!~x\p!~x%!u@%8!~x534O3S39!~x5!u'0!~xCp!~xGp!~xRp!~xIpO3S3:!~{ZpO6Q!v5&39O2S3;!~{3!wt/37!~{%!sL%!~{F`!w?$Q!tm/!{@-1jf[!zv9O!$+hH]f\!sh7O<S3<!{Z2s!{ZL<!~B>!u;9!tS8fQ!u;J^!u=9O<S3=O1S3>!u>0t!u>L!sc$?!uA:!}p1!$?w/t!}p/@!}p1AQ!}p@tO4S3B!}p0@!}p\t!}p&!u>$C!}p6?O3S3D!}p6@!}pNt!}pGt!}pRt!}pIt!#=j[tO6Q!v2&3DO2S3E!}m4!wq-3B!}m&E!}mJ!{B$3>!z{Faf`f_!{%5O<S3!$'Y2w!zxL!$'Y<!tY?b!t[9O<S3G!tY2x!tYLGO1S3H!t\8!|Q1!$#x/x!|Q/I!|Q1J!|QAxO4S3K!|Q0I!|Q\x!|Q&!u<$L!|Q6HO3S3M!|Q6I!|QNx!|QGx!|QRx!|QIx!|Q\xO6Q!v2&3MO2S3N!|Q4!wq-3K!|Q&N!|QD!z]:dfc!za7O<S3O!z]2z!z]K1jfe!t#9O<S3PO1S3Q!zz8g00j`S3R!sn$!$K=%zO!|j%!$Qz00!t-;!{V/|!{V/S!{V1T!{VA|O4S3U!{V$S3V!{Y'Sf0O2S3W!{\X|O6S3XQ1QQ1jf1!v@9O<O1S3!#y44f[O3S3!#y35!uM03S3[!{{B|O2S3\O3S3]!|%C|O3S3^O3S3_!|/N|O3O2S3`O3S3a!|5C!t1$bO3S3c!|;X!vq$dQ!vO&3ZO2S3e!|>4!xY-3U!|>$S3fQ!sO%!|A<i254huffpB0125Q!zR$fz!zH5!zf+{O2S3gf0!zU?!tY%!yf%!y\9!y7'!s}+!ww$hf1!yD=i!us+!uj-!xv-!xX%!x3%!wY%!w493dQ!sr-S3j!vg93fQ!sA%!vY>63sym!vX$6!vX%!z>+zO2S3k!ve63gf{f0!vYh3hf|f1!vM;l!vMn!sr,S3m!vM=m!vMB73len!vM$7!vM'!|n<zO3!#5g6!v^$!w++!zJ$nf0!vkjQ3\f1!vl9o!vln!sr,S3p!vl=p!vlB84next!vm$8!vm'n!vb3!v`;3n!wB>{!#52$qf0!vukQ3`f1!vv7r!vvn!sr,S3s!vv=!#kz@i293cur!vu$9!vu']!vuN3q!wM3{O3S3tf0!vil!t/3|O3S3uf1!v}5v!v}n!sr,S3w!v}=w!v}B:3drp!v}$:!v}'p!v}Q3t!wX3!w$$xf0!v~k3uQ3^f1!vl3y!vln!sr,S3z!vl=z!vlB;2lw!vk$;!vk'a!vkT3x!wI3{O3f0!vin!t-3!zo${f1!v}1|!v}n!sr,S3}!v}=}!v}B<3usd!v~$<g00k>!#C-&!%5R%fzfxO!$n9$!%3r/3kO!s6$3k!%5E%!sF%g00lZS3~!sl$!sK$!#Il$6fzQ!s<'1I!s\$!#IF&!u,/!t22n!t2&n!t20!so+3nO2f{!t,%{!t,0n!t,3!y54!x,33{Q3b!ws-!t:%6Q1If}!#KB,4!$x;/S41!wd'!#KB8}O4S42!#Sr-40!#Sr[}!$v>%!#E$+}O2f}!#>i'}O2S43!#;;=}O3O2S44!#6[2}O3!#3u2}O3S45!{;3!sO$a!sO56!#3M&!{L$4!$x&4f\O3S4!$x%5!vn0!#U]:43!#UT545!#UD544!#U#546!#ToY}O6Q!uC&48O2S4!$w;3!xn/42!#To$4!$w;D!{L043!{L%43!{L9!xM'~O2S4:O2f~!{X%~!{X/4:!{X3g00m!xU'!%A~'+01@f}!~-&3g00oKS4;!wF&!t8'!sL$O2S4<!tg&<!%?80g010`!t$6Af~!t$'Q14g012=S4=!sy+AO2S4>!u2$Q4>!%@;+[!sH/!u2'13U!t03!wh'!%D2-p+01B!t~%8!tH$!%AF0!{M0!sR$O3S4?!uM&?!w6/!u+,50S4@!te/BO2!|,2!sq&O2S4A!ss&AQ4?!ss%3Q14!}02!sV+O!#5>7!tv5CO3S4B!t%&B!tv6Q!tq1C!tq8C!tq%C!sn&CQ4B!tq@!sV$O2!#Ru9p+01DO2!s,$!tJ/DO2!#3z<!sG%!{H$n!s>6!u'6!s<$p!s<8a!s<6!#Ys&!#7Y/p+01E!#7\-D!#7\0E!}l,!#7\5!sd$O4S4F!#7_/D!#7_Z!sv%!#7b1!s;%2!tx&[!s:/S4G!voAE!xF%H!vr6EO3S4I!vu6!s?$J!vx6E!vx8!sU$Kff!v}%!#7}$!#f]4fcO3S4!#f\5!w70!#7};G!#7}6J!#7}6H!#7}6K!#7}X!wU'!uF&4MO2S4!#eq3!y:/4F!#8$%!#eqD!#8$0I!}0&I!}xEF!}x8F!xX%O!sn&O!x`6F!}k'!~3:!sF+!tI<G!tI8G!tI%P!tI&P!tI6G!tIB!sF$!#3T=H!{f%H!t[/H!#3TBH!#3T9H!#3T7H!#3T7H!{Z8HO3fifhfgff!#3T3I!#3T-Q!#3T0R!y@,!#3T9IO4S4S!#3T/Q!#3T^I!#3T6I!vl%I!vl/IO2S4T!voAI!xW%U!vr6IO3S4V!vu6!s?$W!vx6I!vx8!sU$Xfj!v}%!#3T$!#j85gO3S4!#j85!w70!#3T;T!#3T6W!#3T6U!#3T6X!#3T\IO6Q!uF&4ZO2S4[!#3T3!y:-4S!#3T%[!#3TI!}f$4TQ4WO2S4\!}G&\Q4V!}4@JO3O2g015Mp+01K!x}&!s{,!wm5KO3S4]!t-&]g016!#Ne$s!s%CvO1S4^O1O1O1S4_!s/%!s$'S4`O1!|U&K!#E|417Hp,4lensp,8lens_ofsp,5codes!w=&!tu$6H!s9&5H!sT%3Ellp,3EwlO9!uJ$!y:'!sd'!t,$8f!u]3MO3!}b$L!v&-LQ10f0!sK&Q14n010!s#$20000S4a!v4&a!sI&O2O2f0g01:=Q1Bg01:dS4bg01;CQ10!tV%2S4cg01;cS4dQ!s%Og01<BS4e!v\%fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4m!w83n!|i&0g01<aS4oQ4cO1S4pQ1wO3S4qg01=AQ4b!{h$BQ4bO1Q4o!sZ%O1Q4bQ!uD$=f!}9'of1!sI$f0!}:%BQ4bf1f0O3g01>C!s1$2O3i2=1ypB012=!s+$1Q4cQ4pg01>fS4r!sq$pO2Q4nQ1wQ!s7%1wO2O<!%e@$4S4sQ!tm$?@!u&&t!{k'pO2S4ug01?e!zU':!ue%v!#Kg-S4wQ16!sX$vO2Q1@!s4%g01@MS4xQ!sT3y!%dR&!s+%S4z!t?'vO2S4{g01@jS4|g01AF!sd0f1O3pB0000i2>2Ha!uh$>S4}Q4{Q4|!sm'!t//!sF$~p-0!wb%AjS50g01BJS51O1g01C6S52Q!s3'VS53Q10f1O2S54g01D4S55!wj$g01DRS56g01E6S57!s;'EaS58g01F@S59Q59g01F`S5:g01G@S5;Q!sQ&Q58Q!sG$Q!sB%dS5<!sB:HHS5=!u#%I3S5>!w{$!#;U'5?g01IVS5@g01J=S5A!sF$:O2S5BO4g01J`S5CO7S5Dg01K@S5E!t77f3O6S5FO7S5Gg01KdS5HQ59O1Q!u'9Q!t~9Q!ty$Q!tt&4O2S5IQ5@Q5BO4Q!tU%J!saBB!sV0O7O8g01LF!sY,!uR$Kg01Lhf0f2!{-$LQ1dO!#82%g01MZf0f2O!#Uj$dg01NF!t_%f1O3O4S5Li2?4__ffpB212?i2@8__varmap!s8$@i2A5__wit!s5$Ai2B4__x1!y{$Bi2C4__p!s4%C!yf%Q12Q1x!yB%M!s3$5Q13f1f!%lv,!zA$B!s+$Cf0Q1>!#5n,OO3S5Ni2D7__arith!tG$Di2E6__sat4!s6$Ei2F!s6%5!s6$Fi2G4cstr!s4$Gi2H3HL0!s3$HQ!~'$Q4tQ4uQ4wQ4zQ4}Q!{f'Q50!{O$Q!{W&Q54Q!{C&Q56!wg9GQ!y'`!xx%I!xH&Q5JO7O8Q5KQ5L!wM%!wA%!w8%!w0%!w$0!vv&!#9&$4O2Q15!vx7Q5N!vZ%!vP%!vF%!v>%!v7%i2I1bn0112I00020101!s?$I!t,-]!#:V5S5!#J%%5O!#:#,S5PeQ5Pg01Ne!#@<&!#Y+%Q!#D>0NO2S5Q!}s/RQ1w!wm;!wjZ!w_:D!}+H!}m%=O2S5S!}g+TO7S5U!xia?Q5@g01P>S5V!t>'?O3S5W!x|+!sf@W!tm-wO2S5X!~~-!yYA!sZ$z!xI'!#[;&If1!wO/Y!xG&Y!#;V$!yl0f0!x3/SO2fDO2!yxAO6Q!#az,5RO2!#ae+!u5$ZO2g01PaS5[Q10!#b&-!t9-OO2S5!%?d,O!$$>$3f0Q5ZO2i2J1z!uZ$Jf0Q1I!t>,\O2!#`p'5\!zc%]g01Q=!z_35\!#3+~5D!~>T!%gI+!w^$^!#6783!vE/TO2S5_!zu$Q5_fEO3!wcB5!we%5]Q!wN&RV!}o4!t,,PO2S5`O4!~x&!w'+`!wW$!#uk$5Z!w`%!wL/!si-RO2S5a!w[/a!#FA$O2!x-&1!#Gf+g01T1!t^2O3!u%%!t,9QO2S5b!t,/b!yC%!#S-+!#3k>!s%'g01UGS5cQ51g01UgS5dg01VSS5e!sD%W<S5fQ10Q4gO2S5gQ!s?$Q!s:&fO2S5h!s4'eO2S5iO3O3S5jg01WeS5kO2!yf'O3Q!#BG+XQS5l!sp$l!t7%XoS5m!yp$f2Q!#Bb$3O2S5nO4S5of1Q!sU-!s+'!sL$4O2S5pf4Q!se&O4S5q!s5/!s2/O!{1E!#:mE!#BN$;Q1u!#3P$r!#5#'!{k'!t&W!#5{$rQ5BO3!t5-s!#4_'s!t5h?!t&1!&0f'5tO2S5u!#8Q'v!t5,!#9<E!tj'O8O8!~_Ci2K4__x!{n%Ki2L4__x3!s4$Li2M4__x4!s4$MQ!zi-!}B%!y'%w!|#%f4f1O2f!#TB&!#3K%!y#$xQ13f3f4!#K10!#3`3K!s+$L!s+$Mf0!|x7WO2S5yO2!&35-!|s'!}4,yO2S5zf6f5!&5B%7!#4?@i2N1M!s1$Ni2O1H!s1$O!s7%!s+%!uI$!t,'Q!~92!#41$!%tC-!#D~'!$J#$Fp-0g01YMS5|!v^'FQ1LQ!s5'O2S5}g01YmS5~Q1If!#K$-60g01ZJS61p,2tyO1O2g01[eS62!ss'4f0O4!sw$}g01\ES63Q!sU+f0O2Q!sR'g01\bS64g01^8S65!#}?$nQ4@f0!sY,O2S66O3!~{$_SS67!sM'!s<$4!st+!#Xn25tO1S68!#T8&Q14O4S69!#VM0!s41Q1LQ1Fg01`mS6:g01aKS6;g01ahS6<Q4@!$Md$frQ5aO3!#<z,1S6=!#LP$6>Q6;Q5a!#R7/6?!vE$c?S6@Q1j!#X2$g01dZS6AQ!t0$e8S6B!#az-RO2S6CQ5aO2S6D!t'$O1Q1Ig01fWS6EQ6CQ4@Q6D!#>Q/6DO2!#Y&46Fg01g5S6G!#[C%R!u21H!t`%Q6:Q6>Q6AQ6?!yc$!ud$!#[Y%Q1I!#[\,!v#&pQ6HO!$T&$5a!tC3I!#cs@RO3O2S6J!#cs5RO3S6K!#HF5!s?$L!#cs5!s?$M!#_/5!s?$Ng01hLS6O!#Cy'6KO2S6Pg01ibS6Q!xC'Q6=O4S6Rg01k:S6Sg01lTS6Tf1Q64Q4@!sI$LO2S6U!{2$3Q!sz/UO2Q6CQ6LQ6JQ6PfqO7S6VfpO<S6WO1!yt%Q6:Q5~!#]u&6IO2!w7$;Q6EQ6FQ4@Q4xQ4v!#Jr'!}3/XO2S6YQ6MO!$rE%!zm&n4S6Z!{}$Q!xQ$Q!uh$oTS6[!se'g0204S6\Q6RQ6I!x^';Q6L!yq$!t^+L!x43]!{0-4S6^O2!yJ%_O2g021WS6`Q1jQ6FQ6H!t$$I!ut%O2S6aQ6^Q6]Q6MQ6_Q6P!tK$!v/$!t_$32S6b!sc0!sX,Y!sX-Q!tz$V!ye/6YO2Q6TQ6^!u0'4@Q6a!sF'O2O3O4!t7%!uG-101Q6bQ6W!s<3i2P3brkn0112P!s;'S6ci2Q7here_opi2R8!s1$valn20!#gR&12112Q12!#g|$!#nb&!#O>-6d!#nb/6e!#hN+!#nb9QO4S6f!#nb-6d!#nb11Q1Pf0f1i2S1ii2T6t_huffi2U5t_symi2V5t_leni2W6t_nexti2X6t_curri2Y6t_dropi2Z5t_lowi2[6t_usedi2\5t_mini2]7t_counti2^5t_tbli2_6t_wo!vI&S0001<012T12U12V12W12X12Y12Z12[12\12]12^12_S6g!#paJQO6f!%7Z/!uc&0!tBUhfoO3S6!&9q'S6j!#n,+!w_0!#nE-1Q10f0f;!t>SQ1XO3S6k!sq59!u1UlQ5b!td76!sqUm!#6H5QO3S6n!t/78!t/Uo!#88@Q!#88$p!t<74!t<Uq!#855!uE$!%9f,PQ!z-&b!z-O6iO2S6!$NL/S6tQ12Q!}l/6f!#s<$!sO%S6u!#s?7012!#O6%Q3RQ5}g024MS6v!#7M$5{O2S6wQ5}!#}'%!#Bk,f0Q6c!#3i76jQ6tQ!t?>i2`1!$Ku$`Q!t+%4rQ5}!#3C$BQ5}Q!tO'!#DP2PO3O2f0O3!tX-!sW@R!sW+!u75!#;1,6;Q!#Ap-u!#Gg-UO2S6x!#B#2y!#B#%z!sb$x!#B#0{O2Q!#Az,!#<%&!#Ap/!s}$|Q6xO2S6}!#Ap+Q6EQ6|Q4@Q6}!#Ak0}!#Ak7~Q!#Af'U!tq070!#Af,z!tR${!#AfHsQ70!#Af%6x!t>271!|TAU!|T$7!$&O6UO3S7!$&R6!s?$4!#Af5!s?$5!|W6!s?$6!#@e-7!tE$7!#<u$fuQ6xQ6yO4S78Q6SQ!#AR,6xQ74O2S79!#AR479O2Q6|Q74Q72Q77ftO7S7:fsO<S7;!#AR871!#AR/~Q6XO2S7<Q75!#A6-Q!#A1076Q!#A++Q6\Q78Q71!#A#+74!#A#/7!xe37=!#A#/7>!#A#%7?O2Q!#@z%~Q70!s{$I!uD%O2S7@Q7>Q7=Q75Q7?Q77!tF$!uW$O1Q!#@u%!s^'!sS,<!sS,!#@u$7:!xt/7<!#@u$7>!#@u,7@!#@u1s!#@u87;!s<3!#@n0!#@TC!&D\-7A!#@T/7B!#@TCTO4S7C!#@T-7A!#@T0!#>QLTO6fs!#>Q,6hfrO3S7!%'W5!tw0!tH$!#=#-6lQ5_!#9~-!#;c7!&DB1!#:~B!&DA3!#:A7!&D@1!#:>L!us,7DO2S7!%'E3!wS/7C!#:;$7!%'E<!#8w$a4EentpB112af1!#8AGUO3!#Tl,f1f0O4O3!$j;++01V!yI/!#ve$!$9&$!#8^9wQ5y!#8O17G!#8O$7HQ6;Q5y!#8O/7I!#8OEWO2S7J!#Yq$7K!#8O07J!|Q$!$-|/Q7K!#8O67Lf!#87,7HQ6AQ7IO1S7M!#8:Fuf!#89&5y!t$3N!ygAW!#89$!$>b6WO3S7P!zr6!s?$Q!#895!s?$R!zO6!s?$S!#7L/PO2S7T!#89%wQ5yQ7GO4S7U!#89%3!#Re&yQ7QO2S7VO1f2!#891VO2S7WQ7JQ7QQ7OQ7TfvO7S7XfuO<S7Y!#8<9N!#8<-7L!#8<%ZQ7R!y,%[!#8?:S!#8?2UQ7N!#8?,Q!#8?0Q!wS3\!#8?0]!#8?&^!#8?'!xx$!w{$!uF%O2S7_Q7]Q7\Q7RQ7^Q7T!tE$!uY$!#8>'!s]'!sR,Z!sR,!#8=%X!#8=/ZO2S7`Q6TQ7]!#8@-_!#8@+S7aO3O4!t7%!#8C5Y!#8C@!#8//!&D`-7!%n#07c!#8/CXO4S7!%n&/7b!#8/ZXO6fw!#8/0vO3S7!$~v'S7f!#82,b!#82A!#E;,!y\$g!#8ACXO3S7h!#8DNX!}[%i!#8GC!t%$j!#8JX!v6,7!xj$k!#8J-S7lQ12Q!wq/7!%n#%!sO%S7m!#KbE10!%2k&!#7h%!v[,!~%$nO3S7o!#7r=!#gH-O1S7p!#7g%qQ!#7U,7L!z3&W!z3/r!#6_,qQ!#6WIQ7r!#6X$S7s!#6[5t!}[$PQ7Q!}S$SQ!#5$1pO4S7u!}c&S7v!#4>9tO2Q!#3{MuQ7tQ!#3R2w!#3R&x!#3R,Q7r!sR$_Q7w!#3H&x!~t$u!#3H4!sS4Z!sS,!#3I'!#39%w!u2+!#3%@v!#3%A7fQ7lQ!yRDS7y!yU&4@!#nO'7nO2Q!$aa,V!zF%zQ!sS/7z!xr/{!yq8f!$8A%7|!y\2!yJ0|!yJ%!xv8}!xv@f0O4S7~!xu'80!xu:}!xuQ~Q7}!xu38!$GJ$1S82!xu3}Q7_Q81!xu&82!xH$~!xu:!sS/Z!sS,!xu281!xuI80!xuiQ!%=p/Q7FO2!#3284@Q4@Q5z!y5/WO2S83O!#i\-8!#N_$S85!xg$S86!xj%f0!xi085!xi=87!~aA84O4S88!xj+9!xj987O2S8:!#?|'f0!#?{$8;!#?{%!y+K88Q87!y+4<!y+'=O2S8>!y/%!u\%87!xY$<!y-'=Q7TQ!u#+!y-'!sR58;!sR,!#?G68;!#P^$8<!y:/S8?!y=>9!y=p4@Q7n!#<n5VO3S8@O2S8A!yT3!xo'!yy,rO2S8B!us'!xX48!#W@&3f0f2O3Q!#Ed58C!xi%D!xi/!xZ-Q8B!x[&E!x[+S8F!ta'!wt&Q!tT,!wu7!t3%!}}+!sS58E!wv38C!wv0EO2S8GQ!wg@D!wgq!$Mm$n!wg8HO2S8I!wg<!wZ:f0!wY-Q7Vf2O3S8J!w]/f0!w\%K!w\%L!w\+!w9>1I!s_$O2S8M!wC/!t=%!sq%!wB5!sR+!wB$!ti&!wA%KQ8G!|+14@Q8M!#Yd1!wM;L!wMv8AO2S8N!w7S!sd&7PO2S8O!wC&8Jf0!{m,8O!w7%P!w7%Q!w7LQ8OO2S8R!{U0!t3%!ss%!w96R!{U0!t`&!w:%P!w:8R!w:/S8S!w=>Q!w=nPQ1Rg025cS8TQ6Tf2Q8Af1O3S8UQ8NQ1!$$`AVO3O2S8Vg027=S8W!#W:-VO2S8X!xE'@!#I7%8Yg027ZS8Z!s@&4@Q8H!xe$!#8i$[!up$2S8\!tl$!xrO!w,$f0!xN%]!xNG!xC7!sg%!xBOf0Q8GQ!wz@]!wzci2b1!$ZB$bQ3RQ52Q5}O1S8^Q8Tg028:!#Mp9!wO$5Q8NQ8YQ8[O4S8_Q8^!#NU%1RQ8TQ8J!|M'!wz$`!{]'WQ7!s@+Q!x-'aQ!x%/7P!s[$!x%%bO4fvO2S8cQ1Rf0fvO2O!$:&$0!#rp$!#_0+2f1O4Q5}!tV&!sX$Q8T!#pb,0f0!#k1$!$rN0YO2S8d!#<=5YO3S8e!#qW$i2c2opi2d3!$$I2012c12dQ8`Q8aQ!u$'!tt&`Q4r!t\$\O2!#aI;V!#rd%6!u1'\!u1$_fuO2O3e!#RBGVO6S8fg029O!s5%1!su3f!su%!}Z+!s}HWO6!wF%g!|I3!#Ee-!#K~'g!#K~0XO2!#El0h!#El%iQ6;Q7g!#bt/8j!#bt+!#@2&bO2S8kQ7b!#F1,iQ6AQ8!&=4%!#REBvQ7b!#aw%7g!#F_2lQ7i!#=;5XO3S8mQ7h!#a>5!sB$nQ7j!#43&mO2S8o!}k&xQ7gQ8hO4S8p!zk$<S8q!#G=9l!#`8-8k!#A^%rQ8n!#G;>j!#G;2pQ8l!v;';!u&$!#`5-h!ui3s!#Gd0t!|v'u!#Mj'!w5%8l!t=$iQ8oO2S8vQ8tQ8sQ8nQ8uQ8oQ!uV'!#5&+!s]'!sR,r!sR+!#5&'!#Bt-r!#Gl%t!#:R-v!#>f1v!#5S9q!#`/MY!z@/w!#`//8x!#`/CYO4S8y!#`/-8w!#`/ZYO6!%kB&!#`/&wO3S8!%ID'!#^C+!tw0!#`+68d!#_u18e!#__NY!#p}GY!#p}Z!u`,8zO2S8{O!#_Y,Q12Q!w@/8y!#_V$!sL%!#?J@bg02;3!tO'!%;t,Wp+01UO5g02<LS8|!uM%!s@$Q4!%yV,!x{/}!uw/1IQ8!#pS,Q5z!wn&0!#pN03O2O2g02<eS8~Q!#5%%g02=GS9!%l^&!s<%3Q8iO2!#5}48d!#5}0Y!#5}0!sw$Q1LQ!su+!se1!#:Y,Z!s`$!sq-Z!sq53!#7]1f1Q6;!sk/\O2S9!'XS/S92!#723!|Z%!&vx-93O2S94Q93!#7D'f1Q6AQ92!#7CHzQ93!zE&91!#4X195!z~A\O!tL$6!#7f5\O3S97!#=f5!s?$8!#7|5!s?$9!{f6!s?$:!#8:%97O2S9;!#4{%|Q91!w_291!wS1\!wS1O4S9<!|OK\O6f{O2S9=fzO<S9>!#9=895!#9=-94!#9=$9?Q99!#9==9:!#9=19<Q95!#9=+98!#9=/98!wc3@!#9=/9!#H8&9B!#9='!y-%!x4$Q96Q9;O2S9CQ9AQ9@Q99Q9BQ9;!tF$!uW$!#9>'!s^+!sS,?!sS,!#L^$9=!y2/9?!#9?$9A!#9?,9C!#9?1z!#9?89>!#9?M]!{c/!%A909!%A9D]O4S9!%A9/9D!#9?Z]O6f|!#9?0{O3S9G!#9?49D!#rEL]O2S9HO!#rEB]!$'`P]!#9aG]!#9aZ!v&,9GO2S9I!#9a2!wb/9!%?a%!sL%!#9a;f1!#6xB[O2S9JO2S9K!~Q/!s=$L!#7%3S9MQ8~Q!#6d2N!#81+!sA03Q92O2S9O!}C$H!s[1P!#8i/!ta-^O!$^D,O3S9Q!#I#21df1!#8#9!&x:-9RO2S9SQ9R!#HE+1dQ6Af1!#8#H~Q9!'Xw%S9T!tq/`O2S9U!#3T2V!yVA!&vB$9W!#895`O3S9X!za6!s?$Y!#895!s?$Z!z>6!s?$[!#89&XO2S9\!#3v$p+01AQ9U!#8<2UO2S9]!xl/!uU$^!#8B2_!{0K`O6p!%V&%9`f~O<S9a!#8E9V!#8E/S!#8E%bQ9Z!#7/$c!#8H:[!#8H2_Q9V!#8H,Y!#8H0Y!wr3d!#8H0e!#8H&f!#8H+!yO$!xC$Q9WQ9\O2S9gQ9eQ9dQ9ZQ9fQ9!tF%!uZ$!#8H+!s^'!sS,b!sS,!#8H%`!#8H/bO2S9hQ6TQ9e!#8K-g!#8K+S9iO3O4!t8%!#8N5a!#8NMa!|2/j!#8N0k!#8NCaO4S9l!#8N/j!#8NZa!y@%A!#8Q/!yR%3S9!%|^'S9n!#8W,!u$/3S9o!#8Z@aO2S9p!#8ZCaO3S9q!#8]Na!~,%r!#8`C!t%$s!#8cX!v?,S9tO3Q9mO2S9u!#8i-S9vQ12Q!x$/9l!#8l%!sO$S9w!#8oD!vP-_!#6~2xg02=j!sO%!~>$Q8}O3S9y!uo,1I!#3F-a!#3A-S9z!#3r+pO2S9{O3S9!#LG%Q9p!#KZ0!$pK$!t$09^!#9},9]!#L='9U!sa1!tp,a!tp&}!%=R%9~f8O3Q9~f0!%#|=!$~k%!s%+5cQ51Q5d!$z+$g02>ES:!$n&$2>n!s-%?O!u]':1!$z@&iO2S:2O3Q5iO3Q!$z;8!$yY0pf2!$yO,:3f1Q5n!$y<b!$y6'!tn&4g02?mS:5!sA'tO2S:6!$w1&:!$x@_g02@TS:8Q10Q!s+%5s!$yZ%?O3Q:5!%6]-!t5B!%1}9!%>\86O6S:9!$y4Bg02A7S::!$y9+S:;!tYs7O6S:<!tYA:4Q5@Q!w<+!$|Ug!x2-=!%5c`W!wo$!vA,>Q:7!$|\&!$|`D!s+$K!s+$L!s+$M!s+$Ci2e4__p!#XG$e!|w6!}n$f2f3!~9+4@Q4@!+1o$!#EY2:?Q12f6Q16!sX$!#GC$f8Q13f5f6!s6%!$}=+7O2S:@!#3U-f5!sx,f6!t@'f7f8!#4,+!s+>!$}j7!%2^$!s+$e!%2d$!%pL7fO2S:AO2S:B!%1j%!#63,!sC$CO2S:D!#5,+Q:A!#6;'!s`%EQ:Cf6f:fTfU!$~C%;!$~C@O1Q9}!%6KA!#5G6Q:!s;$:1Q5gO3S:F!#4~+S:G!#5%+S:H!#5+2of1!#4~-I!#4w`BQ:5!#3[,?O3!z_+J!}xq5O6S:KQ!~yH!%-8+:>!|+XC!{m1!zD$0Q4@!%>>-O3S:LQ12f4Q16f1f!#Os$5x!{4,!#`y,f4!&MB,!zrC!%:L&4p+01gO!%,O7!sA$f5p+01e!%,GJf2LI!s2$!%L/$!%V#&9R!#Tm/!$85%!#cS+!#>0+f0!$pX9!#ON$!#EA$!'bs0!|p,bO2S:MQ:M!sF0!#Ct3bO3S:NQ:N!sM0!#Ct>bO3O2S:OQ:O!sZ0a!t%8PQ:P!#Cw-!#CtIb!#Ct$BO2S:QQ:Q!#G;&p+01A!s'$!#f4$!s$,!$$>$g02A^S:R!tc'7!x84!u&0X!$sb$:S!s:,9pQ9pO3S:T!s:-qQ9qO3S:U!s:-rQ9rO3S:V!s:-sQ9sO3S:!&50,9tQ9tO3S:X!u8,@p!#IO%:YO2S:ZO2S:[O2S:\O2S:]O2S:^O2!%[C&!#K[+Q:RQ:SQ:^!sA'X!s:&TQ:]!s:&9p!s:&UQ:\!s:'q!s:&VQ:[!s:'r!s:&WQ:Z!s:'s!s:&XQ:Y!#{-%9t!tX&!u0%O2O4!s$/!#La$6Q12Q!#KF$!za0Q9j!zb':^O2O2ei2g3Hk!%O2$g!#Wt4!%Uy$!#Wu$!#WV6Q1d!#Fz$TQ!#Vt3:_Q9WQ9XQ9YQ9ZQ9[!#QL/S:`!#T$8:_O2Q!#SeO:_Q!#S<1:a!zC$1S:b!#S<1:_Q9gQ:a!#S1%:b!#S1>!sS0b!sS,!#S1'!#Ry$:!%e:&Q!#Ri@:`!#RiA9nQ9vQ!#M'=ei2h3Hl!#@L$hf0O1g02B9S:cQ9xO1S:dg02BRp!#Ly&2S:eg02C2S:fQ9yQ:cQ9!%8z$:gQ:fQ9}!s9$}O1S:h!#T5+b!#M:,:i!#T5/:jf!#8`%!sO%8}O3S:kg02CR!s>,cQ!#rX3!#?6,d!#NC/:l!#a46dO2S:mO2S:nO3S:!%fg%Q:m!#Mo0S:p!#M_%:q!t=;cO2S:r!t@/s!t@7!sM$tO2S:uO3S:v!t@'t!#O1:d!u[$!tM%f;O3S:wQ:qf0f1O1Q:p!#O5@!#<P+!#@i15g!#@l,!':Z$!#Nf0S:x!#Ni8!%It+!%IT,2O2S:y!#A'0zO4!#O<-!#A9Ag02CmS:{!#AUU!%GK-!%ir':|!wK%}Q:5Q!%GV+:~O6S;0!#Alp4O6Q:~!#Md[:K!#MIA}Q5@!u:-;1!#B|P9!#L+SC!#Kp$i2i4__p!$4p$i!yh3!z`$!%oQ&2DQS;!#J[%S;3Q12f!#Jw&2f!{8&2f5!%Ie$2!#Kk23O2S;4f8!#K=K!#K1%!s+$if0!#3Z+j!}7-;!'-;0;6!#K^;jO2S;7O2S;8!~:8!sF$9!#NG-!~7&!s[%:O3S;;Q;7!}z,f:f5fY!#Db%9!#Db@!#D\-i2j1E!w6$jf0O1Q:cQ:kO1S;<!~GK!s%/!%[i3!%TK4!~,&6!~#&6O2S;=!}p%!#Z9&3!%TG-!%U9+!s`,!~g-5O2S;>f6!~g-;?O4O4S;@!#LsB!~[::JO6S;A!{XC!~3F!|s@!#ZX-AQ10Q68O2S;B!#\6+!#3Y%;C!#Zs6S;D!tNBg02DnS;E!u[:!#WWXVQ10Q;C!t^+;!%r+';FQ:~O7O7S;G!#5Ep8O6S;H!tgA;CQ::!t\/IO7S;!#Qdq9O6S;KQ;1O7S;L!t&q:O6S;M!#Rh1!#\&B!#_E-;N!#6u&S;O!s,%P!#\/Ti2k4__x5!s4$ki2l4__x6!s4$l!#7Q-!#7I9!s%-:LQ!#7G+Q!#7B%4f3O3!s>-!#MX&!#\m$7f6!#\m4;SQ!$6S&f3Q4@f4!#T\/;!#MW,1Jf8O3S;U!sU&6f5!#N~$S;VQ12f:Q16f8f9O2S;WO2S;XQ12f<Q13f8f7!sO%YQ12f>Q16f6f7O2S;ZO!#r$$Jf!}V$[!#9&:S;\!s51]!#Ue?!#]Y$k!s+$l!#9Z8!#V'&hO2S;^!#9C;!sE$_O2S;`!#]{4!sC$aO2S;b!#9;+!sS$cQ;aQ;_!#W,:hf5f8f<f@fVfWp+01fO@S;d!#9PB!#9?&i2m1si2n1ei2o1n!$L#%m00021112n1112o!s[$mQ16!#WT02S;e!%]a5Q9jO3S;f!xX$!#O80!#M}+!$#I<!&/>$S;g!#{H-!#PO&:iO2S;h!#{U$;i!#~>5bO3S;j!$52=:P!#O%1!#~B'CQ:M!#~B1:MO2S;k!wp/bO2S;lO!#~B0;mQ;g!#|T+:N!#|T/:N!#QR1;n!#P>/;o!#P>%;p!#P>';hQ:i!s{$IQ:O!$ag;!ue$qO2S;rO2S;sQ;oQ;nQ;jQ;pQ;rQ;mQ:Qp+01A!#Pm,!t&+!sV,i!sV,!#Pm$:Q!#[>-;i!$6B$;o!uJ'4@Q;s!$6B0!t5+!#Q24!tC/:OQ;qQ:NQ;jQ:P!ts5!sd21!#}7,c!#CL-t!zI1u!#3f&!#}7;cO4S;v!#}7-;t!#}7Zc!#]$$C!#}73BO3S;!&o2'!#5J+!t}0!tN$!#}11:tO!#|zBcO3S;xO!#|zMcO3O2S;yO!#|zB!t%$zO!#|zW!v&,S;{O3Q;wO2S;|!#_u-Q12Q!wh/;v!#|w$!sL%!$alAg02ERQ9j!#z@M!#Fe8!#EAD;N!#D}d!#CwCQ!#BWD!#AHD!#@f\JQ:;O7S;}!sg,!&29\!&+;&S;~Q;N!#ui-!#um[k!#@T5!xP;16Q6!&=D$<0Q;RQ;SQ;VQ;XQ;!&Kw$3Q14f6O2Q!#>]$!&2J'JO2Q;[!#u+E!#mDB!#>];f0Q:BQ:DQ:EQ:CQ:A!#=W:ff5f6f:f>fTfUp+01dO?!#=T@S<1!uC&!uF';f!#A3$;f!&HY+!#[r&g02G2S<2!#=2$!sP%!#?{$Q9jO2S<3!#T4%!su,!#=d/:iO3S<4!t/%<4!t/5Q!t&'!sK%!t&&:iO2S<5O3!#>BV!tP1;!'MS%S<6!#>R6;tO2S<7!#>R$<!$N}6cO3S<9O2O1S<:!#>U9;z!#>U:DQ:t!#>U%:uQ:r!#>91<;Q<6!#>9+;x!#>9/;!%V?2<!&lK-4S<=!#>9%<>!#>9'<7Q;t!s{$IQ;y!#>9;!uL$?O2S<@O2S<AQ<=Q<<Q<9Q<>Q<@Q<;Q;{!#:1$!#>9+!t&+!sV,8!sV,!#>9$;{!#9K-<8O2S<BQ6TQ<=!#><,<A!$<3,<C!#>?&B!#>?;!tI+;yQ<?Q;xQ<9Q;z!ty5!#>?=!+0C-<!$Mx0<!$MxDdO4S<!$Mx/<!$Mx[d!#;;$D!#>?3CO3S<!$M~'S<H!#<h+<!$N%B:m!#>BCd!$MrPd!$MrGd!$MrZ!u|0<GO2S<!$Mu/S<JQ12Q!wb/<!$Mx%!sO%S<K!$<2<0!#4A9<DO3S<L!#4A%L!#4A=!s]0!yY%e!yY/M!#5R$!#4b%<MO2S<NO3Q!&=:$!sl>f!sl/OO3S<PO2S<!|N$!#5G:!&&5$!#4m2!sv%g!sv/RO2S<!$I&%<T!#5#5gO3S<U!#LS=!xQ5!sY$V!#5::!&g9/gO2S<W!#Lx1<W!$]R0!sK$X!#5b2Y!%T;+;!z{6!tS$Z!#5w/<Z!#5w2[!#5w0\!#5w&]!#5w+SQ<R!&A7$!{c@gO3O2S<^!#6A;!t^$_O2S<`O2S<aQ<\Q<[Q<UQ<]Q<`Q<Y!{oKg!{o%!{h$bp+01F!#6s-!t~&!t/,T!t/,!#6r$<b!#6r/T!#N,$<\!#6o-a!#N,4F!#6l<!tB'^Q<_Q<Z!uK$V!tB&!tq-!#6k=!+2F-<c!#6k0d!#6kChO4S<e!#6k/c!#6kZh!v|%H!#6k3GO3S<!+@&5!t}0!#6h6;!%b>Dh!#6hPh!#6hGh!#6hZ!uy0<fO2S<!+?s3!w\/<e!#6e%!+?s<!#Mx/HGS<!vq$fQ<Q!~w,GQ:A!#A3&EQ:C!~O/S<iO4S<j!yb$p+01E!$;SG!#N];!#nD5nf6Q;=O4!#md+p!#mZ/<k!#n8,:yf6Q!#ml$!#ONCE!#L`U!$;u-!#lj$uO2S<l!&R6$<m!$HU'!#Me8;F!#wuC!$Ja':|O2S<n!#Ms&<oO7S<p!$G~\JQ;H!sd/J!#N\hS<q!xI9!#g0'0Q4@f!#8s-!|/-1I!#gJ-S<rf5O3S<s!sa&3!#xn$!~5&5f7O!#O7&2!#Nw3!#NYIS<tf0Q1!|X$k!$5a/!$&p5kO2S<!xP$v!#;?-!s=$wQ<u!$8]-!#:O&!sG$fCp+01i!#x,BS<x!#wbf!#W{O!#n%V!#TC;B!#mqB<0Q!#j|l!w>$y!#j|0!we%!&mV&<wO2S<{Q<vQ!wg&!#Sx8kf:f;f?fCfYfZ!wq%@!wqC|f0!$B:&q!#5q&O!%8h$!{N&1w!%79%JS<}f`!'v1%<jO2g02IfS<~!#6Q-<iO4O6g02KBS=!s=%!#6{%xQ<|!y-W1!$1B&:G!s/6:HO3O3O3S=!#6nA7!#}G%7O2S=2O4f7!sB&;>f7!#~/7:3!sJ,=!sJ1O4S=3!#}uY<oO6S=4!#_Te!#8:U<l!#8:3;Q1tO1S=5O2S=6!$MD/=7Q!#7C];KQ;I!sd]M!$2CF!#9A'!$XfbBQ:5Q!&ea'S=8!#:0Z!#|L8;O6S=9!wbE:Q=!$Z:'=:!$[3g!#<\+=;!su+=!#cU/S=<!#;~bi2p4__x7!s4$p!#6MP!#3s'!+<,$!#}4'==Q!#|k-4Q4@!$Z&-!#<a$!#|[,!~e$>O2O2S=?Q!#|K/5!s<%@!sR&5!+'t&f?Q;WO2S=A!$6]-8O2S=B!sR&8!#5X%1!#dyCS=C!#=UWp!#8o7<yQ<zQ!#8E/!#8;/!#8T-!#7a&LO2!#8P+fep+01i!$6R%B!#8X@f\O6f[O;!#cC><PO2O3g02L`!'08cQ<P!#8[Y!#H/Hpf8Q=2!$B00!&eD1;>f3!#8c%8O2O4f8!#8<+8!#8<0!#?pC}!}_C!$C/V;CQ:5!}v/DO6!~o`!$7Z41;Q5tO1O2S=EQ;!$kDW!#9}9=7!$7G^B!tV+=E!tV'=D!#85G!#9EX;BQ::!t;,!t6\!#83B;C!#:UR!#9^O<O6Q!#9-/;}!#thqpi2q4__x8!s4$q!#88T!#d'$!,\_$!',$$Q=>!#8C'!#MY%!$6N$9f8O!%Bs3!#8^'6Q4@!,rp-!#NA1!$EU,f:!#YU%0f8!$6Q&!#8k%6f:f;!s6'>Q13f:!$6H$Q12f@Q16f9f:O2S=!+:T&3Q14!#Nq$6f7!#8x$G!#vnw!#8d$q!#8ja!#7=&!#fj6!'ir,S=HO3f6!#J]2!#9'AO;O6i2r2W!yC%ri2s2WR!s2$s!'<w$n20!#_n$10!#ZF$!ux$212O!#9_%+01@Q9jO3fVQ9jQ<1O2O6!sH$!$^57O!$^5AOO!$^5:=I!$^5?=J!$^58=I!$^5R=I!$^52=KO!#fi$=L!$^51=IQ9gQ=K!$^5%=L!$^5>!sS0b!sS,!$^51=K!u2'!$^5@=J!$^5c!xX$h!$;u$t1rn10212I12t01!$;m3!$lR$ti2u3Hc0!s`$u!$Np&9MO1Q9NQ9OQ!%=<'!%<s5O!%<s,!xm3O!%<T+!xl8M!xlAN!xl:M!xlTM!xl4O!xl'P!xl3M!x?$O!xl'P!xl@!sS/b!sS,!xl3O!xlJN!xlcf1Q9xQ:eQ!$c:+hQ:jf0Q:kQ!$_ZX10Q!$_+:!s+%!$SI%3Q5nO4f3Q54!s,%!sD3!#Tn$y!$T80!#CMD!#C'9;DO6S=Q!#?`ZFQ:K!$^&\9!#SKH!$]U,<!#>&Y!#=\B:?!#=<,!#<W,!#jX-=Rf3O3f!+Q6$!%&R$!s4$O2Q;4f9!#;[Q!#;=2!$]$$14Q;9O2S=S!tR&!$\6-O3Q;:Q;9!$\H,>f5fX!#Lt%:!#:o@!s+$!$\H%!u~$!$\C$!$\;h!#cWE!$ZSC!zD-;OO8S=T!#c~~!#c~2!$Re&!#B}%6!-6`$!#B}0!#Tl+U!#C1+2Q4@!%#_-!#C116!yX/Vf7O3S=W!#TY&f4!#C7+9Q=GO2S=XQ12f;Q13!$Sy$!sC%=Q16!%1H$S=YO2Q16Q!ss$!#B{AS=Z!#BxQ!zU4^Q;`Q;bQ!$QJF!$QH/!$:oA!zA,!$Q6?;eg02N!%yl'!%fZ,a!';3;<qQ!#mJ,f!#mJ/!$=0+!#lw8ff>p+01d!#lwBf0O6S=[g02OVS=\!xa$6Q9zQ9{O!#zr-3Q!%GV$!yq%!#nP$!$<r$=]Q9z!#p;+9|!sj'pQ<3!sj/=]!%f0%!#4I$6Q:M!#}&$6f0Q<5!sg%D!xV-0O!$1@&=^Q!tj+1IQ;!+}?-=_Q;k!tz05!%+Y%!tz0:iO2S=`Q=_!$ZM%=!+Pu,!sj%3!tf+!t]$!sE-`!u03t!u0,!$17&;tO2S=b!u=<S=c!$?5<:tO2Q!$=vL<;Q:tQ!$<}1=d!#@S&e!$<}1:tQ<AQ=d!$<Q%=e!$<QA!sV08!sV,!$<Q'!$<A$=d!$/o'!$<1K:t!$<1R<HQ<JQ!$6i=S=ff!w_+sQ:u!x%0b!$QS%!x{0!wr%gQ:s!x{'h!sg'lQ:nO2S=i!#5T,!$6a&DO2S=j!$;0%!sw0!sA%kQ:lO3O2S=l!$Dh=!#x4+eO2S=m!$6W6<MO2S=n!$6E$=o!$6E5eO3S=p!$6EO!sY$q!$6E:FQ=m!$661!tj$!#yu,e!{C%!#8p'4S=rQ=m!$64>!tB$s!$64/=s!#Io2t!{-1u!{-'v!{-+=nQ<M!t9$!$65Ae!wF%w!$65;!t_$xO2S=yO2S=zQ=uQ=tQ=pQ=vQ=yQ=r!$/<Je!$/<$EO2S=!z|$D!|W-!u#+!t0,o!t0,!|W%=!$F&/=o!$66$=u!vG'4@Q=z!$664D!|q<!tC,wQ=xQ=s!uM$q!tC&!ts-!$677<O!$5}/=|!{h'!$5};fO4S=}!$5}/O!$5}Zf!vl%F!$5}3EO3S=!,1['!#85,O!$EgBAO!$5}Bf!$5}Pf!$5}Gf!$5}Z!uy0=~O2S>!#;I'!ur'!w\/=}!$5}$!sL%!#5v<>1!%#4&Q:C!#<$,>2Q:EO2S>3!#5B5RO2S>4Q<W!#5B4!sA$5Q1IQ<!&f^,!}/$>6!sq6cO2S>7Q;_O3S>8!st3cO2Q1IQ;!%b_,O3S>9!#6@GiO2S>:!$Eq<i!ue/;O2S><!#6R$>=!#6R5iO3S>>!#6RO!sY$?!#6R:JQ>:!#6R1!t|$!#6R,i!#6R3>@Q>:!#6R>!tB$A!#6R/>A!#6R1>B!#6R/>!-/3$1S>D!#6R'><Q>;!t9$!#6RAi!xI%E!#6R;!t_$FO2S>GO2S>HQ>CQ>BQ>>Q>DQ>GQ>@!{iKi!{i%IO2S>!x/$H!#6R,!u#+!t0,=!t0,!#6R$>!uB0>=!#6R$>C!#6R,>H!#6R4H!#6R;!tC,EQ>FQ>A!uM$?!tC&!ts-!#6R4;6!#6@CjO4S>J!$lE/5!#6@Zj!vZ%J!#6@3IO3S>K!#6@4;5!$E?B7!#6@Cj!#6@Pj!#6@Gj!#6@Z!uy0>KO2S>L!#6@2!w\/>J!#6@%L!#6@AMf!%z21Q;5O2!v?$S>N!#5%1=!+9N$Q<w!#5%0OQ!$E|$!$=@/lO2S>P!#39+MQ>P!#392P!#390l!#390S>QO4S>Rp+01Lp+01K!#P`H21!$?+A2!t'$SO2S>T!tN-!s=%UQ>S!#Q3921f!{}$o!$?+C>V!$?+~!$?+7!#Z+~!#Z+4<0Q!#Wac!$?+&!w>%W!$?+0!we%X!#_Z%>UO2S>YQ>TQ!wg&!#X3721f@fEfIf_f`!wo%!$k|B>Zg02P0!{g/!#<O$!#T8,O2Q>Pf1O4S>[!$?V2MO2Q<}ff!$?@%>RO2Q!$?;'!{Y$>QO4O6S>\Q!$?9$M!t+%>VQ>Z!$?9k=1O3O3S>]!yR+!$=yD!#`],=<O8S>^!#}6d!y[Q10Q!#`7$!%3N$!#_],2O3S>_!wA$!#_V/!,B|%!sL$4!$5^'>!#`$$>`Q:!$5{&7!$5OK!{'R!$5F8>WQ>XQ!z_0!zU0!$5F6RO2S>a!zm'fk!zo$!#gQ%A!zuAfbO6faO;i2v1!w4%vi2w1!wi%w!#{D>012Oi2x1!xB%x!sQC!+CG$2Q:vQ1!#[g%Q=b!#W-/g!#\12m!#\1+=jO!#[|;>b!t#$o!s]+!sT$!t#-k!t#2=!t#-<N!t#:S>cQ!#J5$!sk$!#J$$3S>!$Y{$6Q<WQ>4!t5/>5!t52;_!t5,>7!t5<e!}rD!#829!%n4:!%|<$l!#<@$f!s6'jO2S>g!%nG&>h!sf<>gO3S>i!s^'kO2!s[+j!s[&!s/+!sd+!sV,hO2S>k!sY+l!sP4fQ!sE+!su'h!%V?+!s$,!$L7@1!$\#&<k!$\--!%J|1;>!$;@-O4O4S>m!#;QCF!$9U_!'x9%!$9O$<O2S>n!$7m%:Q<l!$:d&>o!#p3M!$9jP!tl@>nQ:5Q!$]di!%|0+>p!$7lF!%I@[;!%X:G!%~]N!$;fX>n!x40!t6E!&#@,=9!$K3/>qO8!#BFri2y4__p!'|N$y!#3FA<sQ16Q=Rf3O2S>rQ;S!#uL+>sQ!$JZ$=@Q>`Q:@fA!#;HO!#;NN!#;H/!s+$yf0!#X%GmO2S>t!#X%<m!#Ix-uO2S>v!#X%%w!#X%5mO3S>x!#X%O!sY$y!#X%:NQ>t!#Kn2tO2S>!'0L/!u;${O!#X/1|Q>t!#X/>!tH$}!#X/0}!#X/2~!#X//?!#;v$1S?1!#X/+vQ>u!t9$!#X/AmO3O2S?2!#X/;mO3S?!sJ$4O2S?5Q?0Q>~Q>xQ?1Q?4Q>|!#QXJm!#QX$MO2S?!s0$L!#X/-!u#'!t0,w!t0,!#X/$?6!#X//w!#X/$?0!#X/,?5!#X/4L!#X/<!tC+2Q?3Q>}Q>xQ>y!tC&!ts-!#g[7!zJ%!,%9,S?7!#gm/?8!#Su+!#XS9nO4S?9!#XS-?7!#XSZn!v~%N!#XS3MO3S?:O!#XS3!t}0!#XS6!}I-n!#Wb1!#X_6n!#X_Pn!#X_Gn!#X_Z!v,0?:O2S?!,iI3!wh/?9!#X_$?!,iI<0122S?<!$iS+mO2S?=!#QM1tO2S?>!#QM&{O2S??Q>zQ>{!}G$!$&P-!%s^,f6f<fAfEf[f\p+01k!$X#Hi2z2_!$&h$z!#I#111!#I#;!sD-2!s/$!s'$i2{1!$';${!s+$!$Ey4O!%}0>O!%}0A?@!$@3??A!$@38?@!$@3R?@!$@32?B!#5y&C!$@31?@Q9gQ?B!$@3%?C!$@3>!sS0b!sS,!$@31?B!u2'!$@3@?A!$EymQ:d!$@<i!#?<2!#Jn22Q:F!&HVI!#I2/4Q5pO4f4Q:z!+B}$!sD3!#Iy&!+C[-?D!$]7G0!#HCd!$@0<!%wr^<!$m;_HQ!%x'Q;K!$X\c!#Z:0!#EG@;!&E604f!'JL/!$;x0!$Ah%B!$~b$2O!%xR%8Q!$:l$2f:!&EI$!#Z_%!$h}+5O2f=!#Epc!#Ed8;6Q;8Q=SQ;;!$B7%!%w\1>f5fX!%w`'>!#73@!s+$!$B>~!$B>b!|6-=TO8S?E!$B>~!$B>5;RQ>sQ!%kQ1?F!#Jx^Q!%ilL!$?MAQ=[Q!$;u$=aQ=cQ=ff0Q!$55$=iQ=l!#[}$>3Q!#~%$>8Q>9Q>Mf0Q>NQ!#oI,>PQ!#nQ/!#lY~!#lY9!xG~!xG6<0Q!x2a!#dN8!#l/<A!#l10!%+5B?GQ>[Q!#j~5?G!#j~Y!#jeP!%%D+>^!$hrf!wdQ10Q==Q>sQ!$wfo!#iFM>a!ww,!#i;0!$w\B!#i;%!uZ$v!s+$!#i1C!s+$!#i+H!#h-'!#g8&>dQ!#f4zmO2O3S?HQ!#f%+?I!s[3?H!#dq4l!#eq2!s/+?I!#e4?!#d>f!#cSD!$\B9>p!$wr,!#^P$!#4?sB!#^JH>rQ>_!$q788!$oP$!#@>9!$U5'5Q4@!$Ts-!#Qj-1If8!s@,f9O!&^>+!$U/,;Q!$po%f=Q13f9!$U+%=AQ=BfB!#@jI!#@|N!#_nD?<Q?=Q?>Q!#QSK=!#QU6C!}xA!wk$!#QOc!sr$!#QJ=O!#QJA!$pE<?J!#QJ@K!#QJ9J!#QJSJ!#QJ3L!#QJ&M!#QJ2JQ9gQ?L!#QJ&M!#QJ?!sS/b!sS,!#QJ2L!#QJIK!#QJm!$p@F!sT$u!sTM212fQ8cf0O6i2|4Etbl!s;$|Q6SQ!'[Q$8XQ8@Q8VQ8IfuO7g02PL!sA$A!sA-Hfu!$2J;!#7{+!%0X7!&K`$!&sVF!%+PVIQ5@!%-C&BQ5sO3S?N!#qE&?O!sdA?N!sd$4!#o-'S?P!#DC+!%I|O!#6F,!%ed&4@!%$b$S?Q!#Na$?Qf!#b2+!sI'1f2O2S?RO2S?S!sL$R!&mn$!#4f:f0!#hF5[O3S?T!#bD5!s?$UQ9JfAO4!#4+@!#=a=!xL8!x?\FQ5T!#TV-!$6#H!,2n+f1Q1y!vq$f!/z5$S?V!vL4!&h0&!#3^%?TO2Q?T!+{LD!u|~!u|1JQ5F!u|/J!u|RQ1~!&tO$5!ur;?U!xw&O2S?WQ?Uf=!+~BC:O!+L`/8AO2S?Xg02QgS?YQ8A!#CwP!#^L45j!&X<4?Z!vn+!&qdE!#3,[!&DM+?[Q:KO7S?\!#\ZY?OQ:9O7S?]!#^%\!%JbB!&Vu-O7S?^!#^V\!t9Au!t9$S!t9-_!#_'M!v@=!#6zB::!,4%&9Q4^O1S?`O2S?a!tW+!#`&[!#FyL2Q15f3O2S?bQ12Q?Sf5O2S?cQ12f7Q13f2!#_I$S?d!$sz$13f5!0/2&?e!#_`-6O2S?f!#8'/!$t/$?gO2S?hQ16Q?gQ?`O2!&~$Y!#~b9@!#pa09J!#9e$4@Q9JQ?UO2!#5T%W!#Pt,!#8b$=fAfJp+01S!#Ew%<S?i!#3$A2!#3$1HO2S?jQ?YQ8H!#>b>!#68U!,;cD!,FsD::Q!yh0!y`A!y&$!,:s$5Q16f1!wu3!,:V$?TfE!,:JC!vG$4Q8AO1S?kg02SA!#6>S!#5pO!#4|D!#4]D!#3lD!~{~!~{<_O1S?lO2!~x~!~x3?bQ?cQ?dQ?eQ!~4%!}x,l!}xoQ!}$H!#Nc%!+U9&8XQ7nO2S?mQ1!+U&-8XQ4@Q?!$1i,O2Q?mO!+U&5?ng02T\p+01Vp!,>,$O6Q6<Q7{O1g02V9Q7{!#ADA1!#>%<>g!#>2,!s8%k!,:w0dQ4eO1O2Q5iO3S?o!#Z0&!#v$E!#u\%2!$@-+4!%eL2!'?gcBQ5@Q:}!$=x'!{ZB!$<FE4!srK!|C:[!u$Bs!|C$B!$=TLv!#@Ky!'>e$!,YI+!,e/0=5!,`e/?pO2S?q!u+6!#Ova?N!%yj$?!,>y+!#3z?r!#3z/1sQ4`O1S?sO1S?t!#4&f!#`1-C!#_h63f0!%;4$3f5!#xk$2Q5w!%;>$!#PH$?f!#?l'6Q?p!#P\2Q?!&59-?uO2Q16Q?uQ!u7$!#4aX!#^a-!'6u+!&8\'S?v!$`+7!%P9&9LQ9Kf<f>fI!--\%!%`X&!'>8C2O6Q7og02WU!#4T1!+#='nO3S?wfLQ7n!#?b|U!#>tL5^Q?V!#>m39JfL!#>mHGQ7FO1S?xg02Y3Q7F!#7#J!#N#5!'#Q&!#6X$!#6VGq!%ch1?D!#6Da<l!#N7/!#3vY!#CmH!$JnM!%n{,!#5PQ!'NjBsQ5@Q!#4|M;~!swBW!#4D2!s%P?s!#6j-!s$9S?y!#545!$/4Y!#5+23f3!0K;'!#Gx$!$-1%5x!#My'4!#4x3<r!#4h$<rQ!tk$2!#4bWCf0Q!#4L@p+01[!%?g$Y!#4L29!}fF!+6I4!+r0$?!$qG-1S?zQ14O2S?{Q6;Q7!&hf-2S?|!#kV'?nQ?x!#kV+?{Q6AQ?|!#p|$!'l]BtQ?!-qs&7n!#Cr2}!#fD$Q8@!$Nq5VO3S?~!$D<5VO3S@0Q?j!#j>$fvQ7nQ?zO4S@1!+L3%2Q?kf1O3Q?X!#gU+?jfuO7S@2ftO<S@3!#m,9}!$Q&-?!%9:%@4Q?~!$PM=@0!#mE1@1Q?}!$OK+8@!$O5/8@!v%2@5!#mn/@6!#mn%@7!#mn'!wM%?}Q1I!uD%O2S@8Q@6Q@5Q?~Q@7Q?jQ@1Q!uW%!#my'!s^+!sS+@4!sS,!#my$@!-2#/@4!$Ml$@6!t~'4@Q@8!$Ml0!t2%!#n;4@3!#n;A1!|R$7r!$M=/@9!#w5&!$M=;WO4S@:!+o4/r!$M=Z!+?a%!$M:,fuO3S@!$J;'!s{'0!tw1!$M765!&k$0mQ7Q!$Lp17O!$LP17S!$L=18gO3Q@;O2S@<O!$Kf1!v9/@:!$Kf$!sL%!#quAai2}4eva!#|f$}i2~3eo!$,N$~!$&:,12`!#wn$12J12Jf0O!'Gz$a!s+$`Q1LQ5}Q5~Q1IQ5{!#3H+!,To-!,TR,4Q5{!,Uu&Q!,Up-Q5{!sO/64Q!,Ug&mQ4@Q5{!,Uh/@=O3O1Q!,Uc&mQ!s7$4Q!,U6?1g02ZOfmp+01Op!$RT$!#Bv'!s<%O3fD!sE-!#6,+!,X{2!ui'!sc$!-|M$!+P=-O!-7h$OQ5\!$R@@OO!-;J8!y&$]!s<8p!s<8a!s<6fpfofnfmO<S@>O1S@?Q1lQ@>O1O3S@@!ws0g02[mS@AQ1HO1O1S@B!w~2@@!w~/@BQ@@!ww4Q!sf&Q@?!~s$@Q@BO2S@C!wt&!sF/!s;$!wx21!wx0!~m$!#:E3!w8&r!w82Q!w8%QQ5bQ6p!vp6QO3Q6n!v]6!s?$rfrfqfpfoO<S@DO1S@EQ1ZQ!s1%FO!,-a0@!,-a%@HQ6;Q@Fg02]DS@I!vZ%2S@JO!,-d:V!sy&KQ@FO2S@L!#XY0@K!vV$L!#XY/@L!#XY2100S@M!$bz&l!sz$!tp1!,%w':Q@HQ6AQ@J!#=$+g02^\!wO%1Ig02`5!s3&!{3'!tr%OQ@N!#=3%@F!tL3PQ1^!sN&QQ1m!s1&RQ1\!s1&SQ1o!tg&`!s-%!#eW,@RO2S@!+lC%Q@EQ@FQ@GO4S@U!,?<1@FQ@SO2S@V!,?<4@VO2Q@KQ@SQ@QQ@TQ1Q!t8$O7S@WQ@OO<S@X!#=^0g02aRS@Y!zE&P!#=d-@Mg02bk!x4+Z!u8$XO1S@[!#=s1!{/+!wI&`!sN$!#={2UQ@P!#={+1\!ss&\!xb$Q!tS+\!#4T0S@]Q!yb'4S@!,Yh&@_!#>&'@MQ@N!t&$I!wL$XO1g02dDS@!tV%S@aO2S@bQ@^Q@]Q@[Q@_Q@a!t_$W!xN$XO1O<S@c!#>E'!sy+!s\,Z!s\$`Q!sL$@!,-p&@W!yJ%e\S@d!u7&Z!#>O%^!uJ+4@!so$!sG%!#>P$!tF$cO1!#>V9X!#>V@!,@;CP!#VB,@!0m-0@f!#>|CPO4S@!0m1/@!0m1[!sv%!-IM5P!#4Q$PQ5`!#8c@PO3O2S@h!#4t5P!#8f7PO3S@!'4b6P!#8i7!sU$j!#5F$fnO<O1S@k!#@~,!-I;%nO3S@l!#?S&S@m!#@4+@!0o'F5`!#@g-!-I>%@!,0?/!-I>%@!,10/!-I>%@!,0B/!-I>PPO6Q!uI&@lO2S@n!#An-S@oQ12Q!y-/@!0n?%!sO%S@p!#At71122e!#MW&GQ1HQ@>O2Q@mQ@oQ!sZ?i302WBpB2130i315Hdrop!s5$1i323NZC!s3$2i332U!sN%3i343CR3pB0134i353CR2!s3$5!%0jC363CR1!sS$6!&,]Bi372RK!tA$7i382LR!s2$!&4L$zi392L!sp%9!spCf]f9O6f^f=O6f_fAO6f`fEO6fafIO6fbfMO6fcfQO6fdfU!#Q@+!/FS$O!||&6Q1If!#Dw,S@q!~+1r!~+@f{O4S@s!~%0q!~%[f{!}~%3PO1S@t!|14Q3QO3S@uO!#J63!u'0!|/;3n!|/63x!|/63q!|/6!~71f{!$om0!-p+M{O6Q!uT&@uO2S@vO!#K+2!w;-@s!|9&!sL$!{Z?:2Hw!yQ$:i3;2Hc!s2$;!z|E<2L!sR%<!$D?Bi3=2Eu!sR$=!sRE>3E!/#g$3>!sSE?2Ed!sR$?!sRE@2E!u#%@!sREA2En!sR$A!sREB2El!sR$B!sREC2Es!sR$C!sRED2Eh!sR$D!sRB3i3E4work!sT$Ei3F3tb!ta%Fi3G3cnt!s3$Gi3H2m!uN%!$IH$<!s+$!$TF$:!s+$9!s+$!#3^$!&RD$!'Pd$5!0},<!ys$S0101<1!,gCFf6O!-Gn$zi3I2MM!t^$I!#5XDJ2R!#5L$J!ul'K2H!uj%Ki3L2s!u\%Li3M1!s=%Mo").
Qed.

  Lemma trips_writes_S : forall n, 0 <= n ->
    trips_writes wl ll root ty table (n + 1) = trips_writes wl ll root ty table n ++ trip_writes wl ll root ty table n.
  Proof.
    intros n Hn. unfold ItDefs.trips_writes. replace (Z.to_nat (n + 1)) with (S (Z.to_nat n)) by lia.
    rewrite seq_S, flat_map_app. cbn [flat_map Nat.add]. rewrite app_nil_r, Z2Nat.id by lia. reflexivity.
  Qed.

  Lemma trip_writes_nolink : forall k,
    link_writes wl root ty table k = [] -> trip_writes wl ll root ty table k = fill_writes wl ll root ty table k.
  Proof. intros k H. unfold ItDefs.trip_writes. rewrite H. apply app_nil_r. Qed.

  Definition loopF (st : ItSt) : ItSt + (ItSt + ItSt) :=
    match it_step X st with
    | ItCont st' => inl st'
    | ItBreak st' => inr (inl st')
    | ItFail st' => inr (inr st')
    end.

  Lemma it_loop_unfold : forall st, it_loop X codes st = iterZ (codes + 1) loopF (fun st => inl st) st.
  Proof. reflexivity. Qed.

  Lemma loop_gen : forall k st fuel tbl0 work0, 0 <= k < NZ -> StM k st ->
    t_tbl st = applyw (trips_writes wl ll root ty table k) tbl0 -> t_work st = work0 ->
    (forall j, 0 <= j < k -> fails_at wl root ty j = false) -> NZ - k <= fuel ->
    match iterZ fuel loopF (fun st => inl st) st with
    | inl st' => first_fail wl root ty = NZ - 1 /\ t_huff st' = hf NZ /\ t_len st' = len_at (NZ - 1) /\
                 t_drop st' = drop (NZ - 1) /\ t_next st' = table + noff (NZ - 1) /\ t_used st' = used (NZ - 1) /\
                 t_tbl st' = applyw (trips_writes wl ll root ty table NZ) tbl0 /\ t_work st' = work0
    | inr st' => first_fail wl root ty < NZ - 1 /\
                 t_tbl st' = applyw (trips_writes wl ll root ty table (first_fail wl root ty + 1)) tbl0 /\ t_work st' = work0
    end.
  Proof.
    intros k st fuel tbl0 work0 Hk. remember (Z.to_nat (NZ - k)) as n eqn:Hn. revert k st fuel Hk Hn.
    induction n as [|n IH]; intros k st fuel Hk Hn SM Et Ew Hnf Hf; [lia|].
    rewrite iterZ_step by lia. unfold loopF at 1.
    pose proof (trip_spec k st Hk SM) as TS.
    destruct (it_step X st) as [st'|st'|st'].
    - destruct TS as (Hk1 & Hfa & SM' & Et' & Ew').
      apply (IH (k + 1)); try lia.
      + exact SM'.
      + rewrite Et', Et, <- applyw_app, <- trips_writes_S by lia. reflexivity.
      + rewrite Ew', Ew. reflexivity.
      + intros j Hj. destruct (Z.eq_dec j k) as [->|NE]; [exact Hfa | apply Hnf; lia].
    - destruct TS as (Hk1 & Eh & El & Ed & En & Eu & Et' & Ew').
      assert (FF : first_fail wl root ty = NZ - 1).
      { unfold ItDefs.first_fail. rewrite zsearch_none; [lia|]. intros j Hj. apply Hnf. lia. }
      rewrite FF. replace (NZ - 1) with k by lia.
      repeat split; try assumption.
      + rewrite Et', Et, <- applyw_app, <- Hk1. rewrite trips_writes_S by lia. rewrite trip_writes_nolink; [reflexivity|].
        unfold ItDefs.link_writes. rewrite <- Hk1. rewrite Z.ltb_irrefl. reflexivity.
      + rewrite Ew', Ew. reflexivity.
    - destruct TS as (Hk1 & Hfa & Et' & Ew').
      assert (FF : first_fail wl root ty = k).
      { unfold ItDefs.first_fail. apply zsearch_eq; [lia | exact Hfa | intros j Hj; apply Hnf; lia]. }
      rewrite FF. split; [lia|]. split.
      + rewrite Et', Et, <- applyw_app. rewrite trips_writes_S by lia. rewrite trip_writes_nolink; [reflexivity|].
        unfold ItDefs.fails_at in Hfa. unfold ItDefs.link_writes.
        destruct ((k + 1 <? NZ) && newtable (k + 1)); [|reflexivity]. cbn [andb] in Hfa |- *. rewrite Hfa. reflexivity.
      + rewrite Ew', Ew. reflexivity.
  Qed.
End Trip.

Section Top.
  Variable ty : codetype.
Variable lens : arr.
Variable lens_ofs : Z.
Variable codes : Z.
Variable ll : list Z.
Variable wl : list Z.
Variable table : Z.
Variable bits : Z.
  Hypothesis Hcodes : 0 <= codes <= 288.
  Hypothesis Hlens : forall i, lens_ofs <= i < lens_ofs + codes -> 0 <= arr_get lens i <= 15.
  Hypothesis Ell : ll = lens_list lens lens_ofs codes.
  Hypothesis Ewl : wl = wl_of ll.
  Hypothesis Hty : ty = CODES -> codes <= 19.
  Hypothesis Hbits : 1 <= bits <= 15.
  #[local] Set Default Proof Using "Hcodes Hlens Ell Ewl Hty Hbits".

  Let HW := HW lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl.
  Let HL := HL lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl.
  Let Hll' := ItSimPre.Hll lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl.

  Lemma ROOT_range : 1 <= MAXL wl -> MINL wl <= ROOT wl bits <= MAXL wl.
  Proof. intros HM. pose proof (MINL_spec wl HW HL HM). unfold ROOT. lia. Qed.

  Theorem inflate_table_abs : forall tbl work, codes <= arr_len work ->
    inflate_table ty lens lens_ofs codes tbl table bits work =
    (let '(ret, ws, toff, bits', ww) := it_abs wl ll ty table bits in
     (ret, applyw ws tbl, toff, bits', applyw ww work)).
  Proof.
    intros tbl work Hwork.
    pose proof (count_spec lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl) as [CL CC].
    set (C := CNT lens lens_ofs codes) in CL, CC.
    pose proof (MAXL_spec wl HW HL) as [M1 [M2 M3]].
    unfold inflate_table. change (it_count lens lens_ofs codes (it_zero_count (arr_make 16 0))) with C.
    cbv zeta. rewrite (find_max_spec lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl C CC).
    unfold it_abs.
    destruct (Z.eqb_spec (MAXL wl) 0) as [HM0|HM0]; [reflexivity|].
    assert (HM1 : 1 <= MAXL wl) by lia.
    rewrite (find_min_spec lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl C CC HM1).
    rewrite (left_check_spec lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl C CC).
    pose proof (LEFT_sign wl HW HL) as [LS1 [LS2 LS3]].
    destruct (Z.ltb_spec (LEFT wl) 0) as [HL0|HL0]; [reflexivity|].
    assert (HK : TM wl (MAXL wl) <= 2 ^ MAXL wl) by lia.
    destruct ((0 <? LEFT wl) && (codetype_eqb ty CODES || negb (MAXL wl =? 1))) eqn:Hinc; [reflexivity|].
    pose proof (offs_spec lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl C CC) as [OL OC].
    change (it_offs C (arr_make 16 0)) with (OFS C).
    set (O := OFS C) in OL, OC |- *.
    pose proof (sort_spec lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl O work OL OC) as SS.
    match goal with |- context [it_sort ?a ?b ?c ?d] => set (SRT := it_sort a b c d) in * end.
    clearbody SRT. destruct SRT as [O' work']. cbn [snd] in SS. subst work'.
    assert (ER : (if (if MAXL wl <? bits then MAXL wl else bits) <? MINL wl then MINL wl
                  else if MAXL wl <? bits then MAXL wl else bits) = ROOT wl bits).
    { unfold ROOT. destruct (Z.ltb_spec (MAXL wl) bits); [destruct (Z.ltb_spec (MAXL wl) (MINL wl))|destruct (Z.ltb_spec bits (MINL wl))]; lia. }
    rewrite ER. pose proof (ROOT_range HM1) as RR. set (root := ROOT wl bits) in *.
    pose proof (root_range wl HW HL root RR HM1) as RR2.
    rewrite shl32_pow2 by lia.
    destruct (it_not_enough ty (2 ^ root)) eqn:NE0; [reflexivity|].
    change (mkItCtx ty lens lens_ofs table root (MAXL wl) (2 ^ root - 1)) with (X ty lens lens_ofs wl table root).
    rewrite (it_loop_unfold ty lens lens_ofs codes ll wl table root Hcodes Hlens Ell Ewl RR HM1 HK Hty).
    pose proof (NZ_pos wl HW HL HM1) as NP. pose proof (NZ_le_codes lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl) as NC0.
    pose proof (loop_gen ty lens lens_ofs codes ll wl table root Hcodes Hlens Ell Ewl RR HM1 HK Hty
                  0 (mkItSt 0 0 (MINL wl) table root 0 4294967295 (2 ^ root) 0 C tbl (applyw (sort_writes wl ll) work))
                  (codes + 1) tbl (applyw (sort_writes wl ll) work) ltac:(lia)) as LG.
    unfold loop_abs.
    match type of LG with ?P -> _ => assert (SM0 : P) end.
    { unfold StM. cbn [t_huff t_sym t_len t_next t_curr t_drop t_low t_used t_count t_work].
      pose proof (lay_inv wl HW HL root RR HM1 0 ltac:(lia)) as [LI _].
      assert (HS : islong wl root 0 = false).
      { unfold islong. rewrite (len_at_0 wl HW HL HM1). apply Z.ltb_ge. lia. }
      destruct (LI HS) as [N0 [C0 U0]]. rewrite N0, C0, U0. unfold ItDefs.drop, ItDefs.low. rewrite HS.
      rewrite (len_at_0 wl HW HL HM1).
      repeat split; try reflexivity; try lia.
      - intros l Hl. rewrite CC by lia. unfold REM. rewrite (len_at_0 wl HW HL HM1).
        pose proof (MINL_spec wl HW HL HM1) as [A [B D]]. unfold rank_at. rewrite (len_at_0 wl HW HL HM1).
        rewrite (OFF_below_MINL wl HW HL (MINL wl)) by lia.
        destruct (Z.ltb_spec l (MINL wl)); [apply D; lia|]. destruct (Z.eqb_spec l (MINL wl)); [subst; lia | reflexivity].
      - intros j Hj. rewrite Ewl in Hj |- *. apply (sorted_work ll Hll'); [|exact Hj].
        pose proof (NZ_le_NC ll Hll') as NN. rewrite (NC_ll lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl) in NN. lia. }
    specialize (LG SM0 eq_refl eq_refl ltac:(intros; lia) ltac:(lia)).
    cbn [t_tbl t_work] in LG.
    destruct (iterZ (codes + 1) (loopF ty lens lens_ofs wl table root) (fun st => inl st) _) as [st|st].
    - destruct LG as (FF & Eh & El & Ed & En & Eu & Et & Ew).
      rewrite FF. rewrite Z.ltb_irrefl. rewrite Eh, El, Ed, En, Eu, Et, Ew.
      unfold final_writes. destruct (Z.eqb_spec (hf wl (NZ wl)) 0) as [Z0|Z0]; cbn [negb].
      + rewrite app_nil_r. reflexivity.
      + rewrite applyw_snoc. reflexivity.
    - destruct LG as (FF & Et & Ew). destruct (Z.ltb_spec (first_fail wl root ty) (NZ wl - 1)); [|lia].
      rewrite Et, Ew. reflexivity.
  Qed.
End Top.
