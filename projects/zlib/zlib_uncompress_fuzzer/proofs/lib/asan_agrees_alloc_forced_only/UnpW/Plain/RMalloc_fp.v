(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Export Malloc_fp.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import RMallocRep RMallocTree RF_enframe RMallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMalloc_fp () := KReplay.lz_vm "#$6WC99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only6M!s9$=!s,%Facts_A9mf_activeC:!t>r4UnpW5Plain:R!tC%Rep<ref_reserved!uZ~!uZ-;fact!u\'!t@s4Spec!tE&5stripI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z01!s`>t!s`@2!sD=8positive!sKI1!sKG3!ut82eq00I!tu?0!w_~oc;m_sizeclass!t7~oc<get_meta_recC!xw8not!tQ~oc4optr!{M~oc5m_memK!uT19Datatypes6option02!u]~oc4aptr!z':x00I!tJ~c6region!t4v!t/&9!s,%_fp7slot_ok!#3B=3sub!sC=add!wN~oc6r_baseC!x|;3snd!~X>N!uO?mul!u2~oc:get_strideC!x8~!x8%>free_!x=$addr!|MD1I!sHC0C35stdpp4base6lookupI!s:'gma!s'%00C4!s:%7n!wD%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!x[=fs!#53~oc9s_!}2%sK!#9^:1!#?;~!#?;+8mf_gmeta!t=~!t=-:fact!t?%!#51~c4meta!#<|u!{u1Rep9meta!{u$!yG~oc7m_avail!#3k<pow!tP~!tP$free!#7+~oc:m_last_idx!t6~!t6$freeable!#<j8or!#CQ~loc8m_maplen!{m~oc4ghdr!#6_+9decidable;prod_!#6<%!#6U2Z!#6U;>!s]$!#6X3!#6v,Z!sD-!v^~c8s_groupsK!v^~!v^&!#:a<4bool!#>9=7testbitK!sgA1!xs~oc5rkind!{6~l!#Av$kindK!u?~!u?'3!w5<6modulo!#:i~!#:i+9sstart_of!vw~oc;round_up_pg!t7~oc5r_len!t1~oc4UNIT!#8#~c:size_!#S#x!t1&!#G1,lowbit_!~C&C4!zU&9micromega9SatDivModCZ_mod_nonneg!s,&!{-<>pow_pos!sN&!#:A74True!#4%=:pow!sf9!#4++:comparison!#4s>!sL%e!#4s<list02I!uv5:ZM!s1';!s|%!wO$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!#9P=!sF$!vF76VarMap1t03!sD@1!sD@!wt7!sD,!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKi!#S_-!u|3uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!zRF3Op203K!uOA!t8F!uRG5!sJF3!u$I5!wp<8B!sq&!sH6!{e-CZ!sT$Checker_sound!sXA=!sX0C!zU<4find!#S573and!#S6}F_m!sB&ast;!#8B%pow2!#60;4land!#Ni<opp!#e&76eq_ind!sB88!sB%_r!x6I!#V<~!#V<,=mf_free_clearK!#Ma:1!#>2~c2IB!#3G<prod!#U^|<!s,%Blocks5block!{#+5Lists4List2In!tP~!tP,8blk!#W2x!t<<addr!uR~!uR3iz!#Q''!#au%;from_!s2%!#`_;2idK!y9A!#rt=1N!|]~!|]07mf_hdr0!#8eD3!#P@~c7cellval!#PB~loc9cell_rea!#\C~!#j=&hadowK!vT~!vT,1!#fS9x01C<!tOs!$$+4_fp7CANSEC19FASTFACTSAr!#wy-_st!#u,~!#zH$et!#c:$K!#NG~o!#sd/!#B/E5!#</C!#JD%!sOL7!tCE7!#3d?2!sgE4!#?4<div!sC<Dmul_le_mono!#Q2&!#gj<Bdiv_lt_upper_boun!}O~loc7s_slots!#6[~!#6[+Amf!t=%_complete!xOK4!wf>3Pol!#93?Z!#HI7!#Hm26!w[<=add!x1+r!sM<Amul!#V\1!#4369False_ind".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation RMFACTS := (@MFACTS_g _ ref_reserved).

(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Lemma rreserved_disjoint2 : forall b n, ranges_free ref_reserved b n = true -> 0 < n ->
  (b + n <= 0x10000 \/ 0x21000 <= b) /\ (b + n <= 0x21000 \/ 0x94000 <= b).
Proof. intros b n H Hn. pose proof (rreserved_disjoint b n H). lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma wr8_comm p q v w st : fst p = fst q -> snd p <> snd q -> wr8 p v (wr8 q w st) = wr8 q w (wr8 p v st).
Proof.
  intros Hf Hs.
  assert (E : forall (a b : aptr) x y s, fst a = fst b -> snd a <> snd b ->
     wr8 a x (wr8 b y s) = set_shadow (<[fst a := mkShadow (<[snd a := (Z.land x 255, s_tick s)]> (<[snd b := (Z.land y 255, s_tick s)]> (r_cells (get_shadow s (fst a))))) (r_hav (get_shadow s (fst a))) (r_havp (get_shadow s (fst a)))]> (s_shadow s)) s).
  { intros a b x y s Ef Ns. unfold wr8 at 1. unfold upd_shadow. rewrite Ef, get_shadow_wr8_same. cbn [r_cells r_hav r_havp].
    rewrite s_shadow_wr8, <- Ef. change (s_tick (wr8 b y s)) with (s_tick s). rewrite insert_insert_eq. reflexivity. }
  rewrite (E p q), (E q p) by (congruence || (symmetry; congruence) || auto). rewrite Hf.
  rewrite (insert_insert_ne _ (snd p) (snd q)) by exact Hs. reflexivity.
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)

Section ENFRAME.
Variables (st2 : mstate) (m4 : mem) (g b : aptr) (r : region) (k n off : Z).
Let mr := get_meta_rec st2 g.
Let stride := get_stride mr.
Let B := conc st2 b.
Let P0 := B + 16 + stride * k.

Hypothesis MR : rmrep st2 m4.
Hypothesis TK : ticks_ok st2.
Hypothesis Hmem : m_mem mr = Some b.
Hypothesis Hr : (s_regions st2) !! (fst b) = Some r.
Hypothesis Hk : r_kind r = RKGroup.
Hypothesis B0 : 0 <= snd b.
Hypothesis K0 : 0 <= k < 32.
Hypothesis SPAN : snd b + 16 + stride * (k + 1) <= round_up_pg (r_len r).
Hypothesis S16 : 16 <= stride.
Hypothesis S31 : stride - 4 - n < 2^31.
Hypothesis NOGRP : forall b' gh, (s_groups st2) !! b' = Some gh -> fst b' = fst b ->
  snd b' + 9 <= snd b + 16 + stride * k - 4 \/ snd b + 16 + stride * k + stride - 4 <= snd b'.
Hypothesis OFF0 : 0 <= off.
Hypothesis N0 : 0 <= n.
Hypothesis FIT : 16 * off + n + 4 <= stride.
Hypothesis Q16 : (stride * k + 16 * off) / 16 < 65536.

Lemma rconc_b : B = r_base r + snd b.
Proof. unfold B. apply (conc_region' st2 b r Hr). Qed.

Lemma rsk_nonneg : 0 <= stride * k.
Proof. apply Z.mul_nonneg_nonneg; lia. Qed.

(* [comment removed for export] *)
Lemma rwr8_rep : forall stx mx (o v : Z),
  rmrep stx mx -> ticks_ok stx ->
  s_regions stx = s_regions st2 -> s_groups stx = s_groups st2 ->
  snd b + 16 + stride * k - 4 <= o < snd b + 16 + stride * k + stride - 4 ->
  0 <= v < 256 ->
  rmrep (wr8 (fst b, o) v stx) (write_to_mem mx (wa (r_base r + o)) [b8 v]) /\ ticks_ok (wr8 (fst b, o) v stx).
Proof.
  intros stx mx o v MRx TKx ER EG Ho Hv. pose proof rsk_nonneg.
  split; [|apply ticks_ok_wr8; exact TKx].
  apply (rmrep_wr8 stx mx (fst b, o) v r MRx TKx); cbn [fst snd]; [rewrite ER; exact Hr| exact Hk| lia| |exact Hv].
  intros b' gh Hb' Hf. rewrite EG in Hb'. destruct (NOGRP b' gh Hb' Hf); lia.
Qed.

Lemma rwr16_rep : forall stx mx (o v : Z),
  rmrep stx mx -> ticks_ok stx ->
  s_regions stx = s_regions st2 -> s_groups stx = s_groups st2 ->
  snd b + 16 + stride * k - 4 <= o -> o + 2 <= snd b + 16 + stride * k + stride - 4 ->
  0 <= v < 65536 ->
  rmrep (wr16 (fst b, o) v stx) (write_to_mem mx (wa (r_base r + o)) (le2 (wz v))) /\ ticks_ok (wr16 (fst b, o) v stx).
Proof.
  intros stx mx o v MRx TKx ER EG Ho Ho2 Hv. pose proof rsk_nonneg.
  split; [|apply ticks_ok_wr16; exact TKx].
  apply (rmrep_wr16 stx mx (fst b, o) v r MRx TKx); cbn [fst snd]; [rewrite ER; exact Hr| exact Hk| lia| lia| |exact Hv].
  intros b' gh Hb' Hf. rewrite EG in Hb'. destruct (NOGRP b' gh Hb' Hf); lia.
Qed.

Lemma rwr32_rep : forall stx mx (o v : Z),
  rmrep stx mx -> ticks_ok stx ->
  s_regions stx = s_regions st2 -> s_groups stx = s_groups st2 ->
  snd b + 16 + stride * k - 4 <= o -> o + 4 <= snd b + 16 + stride * k + stride - 4 ->
  0 <= v < 2^32 ->
  rmrep (wr32 (fst b, o) v stx) (write_to_mem mx (wa (r_base r + o)) (le4 (wz v))) /\ ticks_ok (wr32 (fst b, o) v stx).
Proof.
  intros stx mx o v MRx TKx ER EG Ho Ho4 Hv. pose proof rsk_nonneg.
  apply (rmrep_wr32 stx mx (fst b, o) v r MRx TKx); cbn [fst snd]; [rewrite ER; exact Hr| exact Hk| lia| lia| |exact Hv].
  intros b' gh Hb' Hf. rewrite EG in Hb'. destruct (NOGRP b' gh Hb' Hf); lia.
Qed.

(* [comment removed for export] *)
Lemma wr16_wr8_comm p q v w st : fst p = fst q -> snd q <> snd p -> snd q <> snd p + 1 ->
  wr8 q w (wr16 p v st) = wr16 p v (wr8 q w st).
Proof.
  intros Hf H0 H1. unfold wr16.
  rewrite (wr8_comm q (aadd p 1)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q p) by (auto || lia). reflexivity.
Qed.

Lemma wr32_wr8_comm p q v w st : fst p = fst q -> snd q + 1 = snd p ->
  wr8 q w (wr32 p v st) = wr32 p v (wr8 q w st).
Proof.
  intros Hf H1. unfold wr32.
  rewrite (wr8_comm q (aadd p 3)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q (aadd p 2)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q (aadd p 1)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q p) by (auto || lia). reflexivity.
Qed.

Lemma renframe_mrep :
  let res := enframe_at st2 g k n off in
  rmrep (fst res) (renframe_tail_mem (renframe_off_mem m4 P0 off) (P0 + 16 * off) (P0 + stride - 4) n k ((P0 + 16 * off - B - 16) / 16))
  /\ ticks_ok (fst res)
  /\ conc st2 (snd res) = P0 + 16 * off /\ fst (snd res) = fst b /\ snd (snd res) = snd b + 16 + stride * k + 16 * off.
Proof.
  pose proof rconc_b as CB. pose proof rsk_nonneg as SK.
  cbv zeta. unfold enframe_at. fold mr. fold stride. rewrite Hmem. cbn [default from_option id fst snd].
  unfold aadd. cbn [fst snd].
  (* [comment removed for export] *)
  set (stC := if negb (off =? 0) then _ else _).
  assert (PRE : rmrep (fst stC) (renframe_off_mem m4 P0 off) /\ ticks_ok (fst stC)
                /\ snd stC = (fst b, snd b + (UNIT + stride * k) + UNIT * off)
                /\ s_regions (fst stC) = s_regions st2 /\ s_groups (fst stC) = s_groups st2
                /\ (forall q, conc (fst stC) q = conc st2 q)).
  { subst stC. unfold renframe_off_mem. destruct (Z.eqb_spec off 0) as [E|NE]; cbn [negb fst snd].
    - subst off. rewrite Z.mul_0_r, Z.add_0_r.
      split; [exact MR|]. split; [exact TK|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros; reflexivity.
    - (* [comment removed for export] *)
      rewrite (wr16_wr8_comm (fst b, snd b + (UNIT + stride * k) + -2) (fst b, snd b + (UNIT + stride * k) + -3)) by (cbn; lia || reflexivity).
      destruct (rwr8_rep st2 m4 (snd b + (UNIT + stride * k) + -3) 224 MR TK eq_refl eq_refl) as [M1 T1]; [unfold UNIT; lia| lia|].
      destruct (rwr16_rep _ _ (snd b + (UNIT + stride * k) + -2) off M1 T1 eq_refl eq_refl) as [M2 T2]; [unfold UNIT; lia| unfold UNIT; lia| lia|].
      destruct (rwr8_rep _ _ (snd b + (UNIT + stride * k) + UNIT * off + -4) 0 M2 T2 eq_refl eq_refl) as [M3 T3]; [unfold UNIT; lia| lia|].
      unfold UNIT in *.
      replace (P0 - 2) with (r_base r + (snd b + (16 + stride * k) + -2)) by (unfold P0; lia).
      replace (P0 - 3) with (r_base r + (snd b + (16 + stride * k) + -3)) by (unfold P0; lia).
      replace (P0 + 16 * off - 4) with (r_base r + (snd b + (16 + stride * k) + 16 * off + -4)) by (unfold P0; lia).
      split; [exact M3|]. split; [exact T3|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros; reflexivity. }
  clearbody stC. destruct stC as [stc p']. cbn [fst snd] in PRE. destruct PRE as (MC & TC & -> & ERc & EGc & CONCc).
  cbn [fst snd].
  unfold renframe_tail_mem. cbv zeta.
  (* [comment removed for export] *)
  set (po := snd b + (UNIT + stride * k) + UNIT * off).
  assert (Epo : P0 + 16 * off = r_base r + po) by (unfold po, P0, UNIT; lia).
  assert (Eq : (P0 + 16 * off - B - 16) / 16 = (po - (snd b + UNIT)) / UNIT).
  { unfold po, P0, UNIT. f_equal; lia. }
  rewrite Eq.
  assert (QB : 0 <= (po - (snd b + UNIT)) / UNIT < 65536).
  { unfold po, UNIT. replace (snd b + (16 + stride * k) + 16 * off - (snd b + 16)) with (stride * k + 16 * off) by lia.
    split; [apply Z.div_pos; lia| exact Q16]. }
  (* [comment removed for export] *)
  rewrite (wr16_wr8_comm (fst b, po + -2) (fst b, po + -3)) by (cbn; lia || reflexivity).
  destruct (rwr8_rep _ _ (po + -3) k MC TC ERc EGc) as [MD TD]; [unfold po, UNIT; lia| lia|].
  destruct (rwr16_rep _ _ (po + -2) ((po - (snd b + UNIT)) / UNIT) MD TD ERc EGc) as [ME TE]; [unfold po, UNIT; lia| unfold po, UNIT; lia| lia|].
  replace (P0 + 16 * off - 2) with (r_base r + (po + -2)) by lia.
  replace (P0 + 16 * off - 3) with (r_base r + (po + -3)) by lia.
  (* [comment removed for export] *)
  unfold set_size, aadd. cbn [fst snd id].
  set (rsv := snd b + (UNIT + stride * k) + (stride - IB) - po - n).
  assert (Ersv : P0 + stride - 4 - (P0 + 16 * off) - n = rsv) by (unfold rsv, po, P0, UNIT, IB; lia).
  rewrite Ersv.
  assert (RSV : 0 <= rsv <= stride - 4 - n) by (unfold rsv, po, UNIT, IB; lia).
  set (stF := if negb (rsv =? 0) then _ else _).
  set (mF := if rsv =? 0 then _ else _).
  assert (PF : rmrep stF mF /\ ticks_ok stF /\ s_regions stF = s_regions st2 /\ s_groups stF = s_groups st2).
  { subst stF mF. destruct (Z.eqb_spec rsv 0) as [E|NE]; cbn [negb].
    - split; [exact ME|]. split; [exact TE|]. split; assumption.
    - destruct (rwr8_rep _ _ (snd b + (UNIT + stride * k) + (stride - IB) + - rsv) 0 ME TE ERc EGc) as [MF TF]; [unfold rsv, po, UNIT, IB; lia| lia|].
      replace (P0 + stride - 4 - rsv) with (r_base r + (snd b + (UNIT + stride * k) + (stride - IB) + - rsv)) by (unfold P0, UNIT, IB; lia).
      split; [exact MF|]. split; [exact TF|]. split; assumption. }
  clearbody stF mF. destruct PF as (MF & TF & ERf & EGf).
  set (stG := if 5 <=? rsv then _ else _).
  set (mG := if 5 <=? rsv then _ else _).
  assert (PG : rmrep (fst stG) (fst mG) /\ ticks_ok (fst stG) /\ snd stG = snd mG /\ 0 <= snd mG <= 5
                /\ s_regions (fst stG) = s_regions st2 /\ s_groups (fst stG) = s_groups st2).
  { subst stG mG. destruct (Z.leb_spec 5 rsv) as [LE|GT]; cbn [fst snd].
    - (* [comment removed for export] *)
      rewrite (wr32_wr8_comm (fst b, snd b + (UNIT + stride * k) + (stride - IB) + -4) (fst b, snd b + (UNIT + stride * k) + (stride - IB) + -5)) by (cbn; lia || reflexivity).
      destruct (rwr8_rep _ _ (snd b + (UNIT + stride * k) + (stride - IB) + -5) 0 MF TF ERf EGf) as [M1 T1]; [unfold UNIT, IB; lia| lia|].
      destruct (rwr32_rep _ _ (snd b + (UNIT + stride * k) + (stride - IB) + -4) rsv M1 T1 ERf EGf) as [M2 T2]; [unfold UNIT, IB; lia| unfold UNIT, IB; lia| lia|].
      replace (P0 + stride - 4 - 4) with (r_base r + (snd b + (UNIT + stride * k) + (stride - IB) + -4)) by (unfold P0, UNIT, IB; lia).
      replace (P0 + stride - 4 - 5) with (r_base r + (snd b + (UNIT + stride * k) + (stride - IB) + -5)) by (unfold P0, UNIT, IB; lia).
      split; [exact M2|]. split; [exact T2|]. split; [reflexivity|]. split; [lia|]. split; assumption.
    - split; [exact MF|]. split; [exact TF|]. split; [reflexivity|]. split; [lia|]. split; assumption. }
  clearbody stG mG. destruct stG as [stg r1]. destruct mG as [mg r2]. cbn [fst snd] in PG |- *.
  destruct PG as (MG & TG & -> & R2 & ERg & EGg).
  assert (KV : 0 <= Z.land k 31 + Z.shiftl r2 5 < 256).
  { rewrite Z.shiftl_mul_pow2 by lia. change (2^5) with 32.
    assert (0 <= Z.land k 31 <= k) by (split; [apply Z.land_nonneg; lia| apply land_le_l; lia]). lia. }
  destruct (rwr8_rep _ _ (po + -3) (Z.land k 31 + Z.shiftl r2 5) MG TG ERg EGg) as [MH TH]; [unfold po, UNIT; lia| exact KV|].
  split; [exact MH|]. split; [exact TH|].
  split; [|split; [reflexivity| unfold po, UNIT; lia]].
  rewrite (conc_region' st2 (fst b, po) r Hr). cbn [snd]. exact (eq_sym Epo).
Qed.
End ENFRAME.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rpres_enframe : forall (C : Z -> Prop) m0 m4 P0 stride off n k B,
  rpres_except C m0 m4 ->
  0 <= off -> 0 <= n -> 16 * off + n + 4 <= stride -> 4 <= P0 -> P0 + stride <= 2^64 ->
  (forall x, P0 - 4 <= x < P0 + stride - 4 -> C x) ->
  rpres_except C m0 (renframe_tail_mem (renframe_off_mem m4 P0 off) (P0 + 16 * off) (P0 + stride - 4) n k ((P0 + 16 * off - B - 16) / 16)).
Proof.
  intros C m0 m4 P0 stride off n k B HP OFF0 N0 FIT P4 PS HC.
  assert (L2 : forall w, length (le2 w) = 2%nat) by (intros; reflexivity).
  assert (L4 : forall w, length (le4 w) = 4%nat) by (intros; reflexivity).
  assert (HO : rpres_except C m0 (renframe_off_mem m4 P0 off)).
  { unfold renframe_off_mem. destruct (off =? 0); [exact HP|].
    apply rpres_write; [| lia | cbn; lia | cbn; intros; apply HC; lia].
    apply rpres_write; [| lia | rewrite L2; lia | rewrite L2; intros; apply HC; lia].
    apply rpres_write; [exact HP| lia | cbn; lia | cbn; intros; apply HC; lia]. }
  unfold renframe_tail_mem. cbv zeta.
  set (mE := write_to_mem (write_to_mem (renframe_off_mem m4 P0 off) _ _) _ _).
  assert (HE : rpres_except C m0 mE).
  { subst mE. apply rpres_write; [| lia | rewrite L2; lia | rewrite L2; intros; apply HC; lia].
    apply rpres_write; [exact HO| lia | cbn; lia | cbn; intros; apply HC; lia]. }
  clearbody mE.
  set (rsv := P0 + stride - 4 - (P0 + 16 * off) - n).
  set (mF := if rsv =? 0 then _ else _).
  assert (HF : rpres_except C m0 mF).
  { subst mF. destruct (Z.eqb_spec rsv 0); [exact HE|]. apply rpres_write; [exact HE| lia | cbn; lia | cbn; intros; apply HC; lia]. }
  clearbody mF.
  set (mG := if 5 <=? rsv then _ else _).
  assert (HG : rpres_except C m0 (fst mG) /\ 0 <= snd mG <= 5).
  { subst mG. destruct (Z.leb_spec 5 rsv); cbn [fst snd].
    - split; [|lia]. apply rpres_write; [| lia | rewrite L4; lia | rewrite L4; intros; apply HC; lia].
      apply rpres_write; [exact HF| lia | cbn; lia | cbn; intros; apply HC; lia].
    - split; [exact HF| lia]. }
  clearbody mG. destruct mG as [mg r2]. cbn [fst snd] in HG |- *. destruct HG as [HG R2].
  apply rpres_write; [exact HG| lia | cbn; lia | cbn; intros; apply HC; lia].
Qed.

(* [comment removed for export] *)
Lemma rrdv_agree : forall st (m1 o : mem) (q : aptr) r (x : byte),
  rmrep st m1 -> unk_agree st o m1 ->
  (s_regions st) !! (fst q) = Some r -> r_kind r = RKGroup -> 0 <= snd q < round_up_pg (r_len r) ->
  ~ grp_hdr_cov st (fst q) (snd q) ->
  bytes_at psegs m1 (r_base r + snd q) [x] ->
  rdv pans_mem o st q = bv_unsigned x.
Proof.
  intros st m1 o q r x MR UA Hr Hk Ho NG Hb.
  unfold rdv. destruct (cell_read (get_shadow st (fst q)) (snd q)) as [v|h] eqn:E.
  - destruct (rmrep_shadow_read st m1 (fst q) r (snd q) v MR Hr Hk Ho E) as [RD Hv].
    pose proof (bytes_at_read psegs m1 _ [x] 0 1 Hb ltac:(lia) ltac:(cbn; lia)) as RD'. cbn [firstn skipn Z.to_nat] in RD'.
    rewrite Z.add_0_r in RD'. rewrite RD in RD'. inversion RD'. rewrite b8_unsigned by lia. reflexivity.
  - unfold pans_mem. rewrite (conc_region' st q r Hr).
    destruct Hb as (_ & _ & HB). specialize (HB 0%nat ltac:(cbn; lia)). cbn in HB. rewrite Z.add_0_r in HB.
    unfold mrd in HB |- *. rewrite <- (UA (fst q) r (snd q) h Hr Hk Ho E NG).
    destruct (m1 (wa (r_base r + snd q))) as [b|] eqn:EMX; [inversion HB; subst; reflexivity|].
    exfalso. pose proof MR as ((_ & WR & _) & _). destruct (WR _ _ Hr) as (RB0 & _ & _ & RBC & RF). atop_facts.
    pose proof (rreserved_disjoint1 _ _ RF ltac:(lia)) as D.
    rewrite ref_seg_rom_none in HB; [discriminate|]. rewrite wa_unsigned by lia. lia.
Qed.

(* [comment removed for export] *)
Lemma rmeta_chunk_facts : forall st m g,
  rmrep st m -> meta_slot st g ->
  let G := conc st g in
  rw_cells psegs m G (meta_cells st (get_meta_rec st g))
  /\ 0 < G /\ G + 40 <= ATOP
  /\ (G + 40 <= 0x10000 \/ 0x21000 <= G) /\ (G + 40 <= 0x21000 \/ 0x94000 <= G)
  /\ (forall rid' r', (s_regions st) !! rid' = Some r' -> r_kind r' = RKGroup ->
        G + 40 <= r_base r' \/ r_base r' + round_up_pg (r_len r') <= G)
  /\ (exists rid0 r0, (s_regions st) !! rid0 = Some r0 /\ r_kind r0 <> RKGroup
        /\ lr_lo r0 <= G /\ G + 40 <= r_base r0 + round_up_pg (r_len r0)).
Proof.
  intros st m g MR MS G.
  split; [apply rmrep_meta_chunk; assumption|].
  pose proof MR as (WF & _). pose proof WF as (_ & WR & DISJ & _).
  destruct MS as (a & ara & kk & Ha & Hkk & Eg).
  destruct (rarea_conc st a ara WF Ha) as (rga & Hra & Ca & Sa0 & Sa1 & SaL & NK & RaB0 & RaAL & RaC).
  pose proof (rarea_lr_lo st a ara rga WF Ha Hra) as LRa.
  destruct (WR (fst a) rga Hra) as (_ & _ & _ & _ & RFa). pose proof (rreserved_disjoint2 _ _ RFa ltac:(pose proof (round_up_pg_ge (r_len rga)); lia)) as [DA1 DA2].
  assert (HG : G = r_base rga + snd a + (AREA_HDR + META_SIZE * kk)).
  { subst G. rewrite Eg, conc_aadd by (rewrite Hra; eauto). rewrite (conc_region' st a rga Hra). reflexivity. }
  unfold AREA_HDR, META_SIZE, NSLOTS in HG, Hkk. clearbody G.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split.
  - intros rid' r' Hr' Hk'. pose proof (lr_lo_group r' Hk') as LR'.
    assert (NE : rid' <> fst a) by (intros ->; rewrite Hra in Hr'; inversion Hr'; subst; congruence).
    destruct (DISJ rid' r' (fst a) rga Hr' Hra NE); lia.
  - exists (fst a), rga. split; [exact Hra|]. split; [exact NK|]. lia.
Qed.

(* [comment removed for export] *)
Lemma rregion_facts : forall st m rid r,
  rmrep st m -> (s_regions st) !! rid = Some r ->
  4096 <= r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <= ATOP
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x21000 <= r_base r)
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x21000 \/ 0x94000 <= r_base r).
Proof.
  intros st m rid r (WF & _) Hr. pose proof WF as (_ & WR & _).
  destruct (WR rid r Hr) as (RB0 & RBAL & RL0 & RBC & RFr).
  split; [|split; [exact RBAL| split; [exact RBC| split; intros Hn; destruct (rreserved_disjoint2 _ _ RFr Hn); assumption]]].
  clear RFr. Z.div_mod_to_equations. lia.
Qed.

(* [comment removed for export] *)
Section SLOT.
Variables (st : mstate) (m1 o : mem) (g b : aptr) (r : region) (idx n : Z).
Let mr := get_meta_rec st g.
Let stride := get_stride mr.
Let B := conc st b.
Let P0 := B + 16 + stride * idx.

Hypothesis MR : rmrep st m1.
Hypothesis UA : unk_agree st o m1.
Hypothesis Hmem : m_mem mr = Some b.
Hypothesis Hr : (s_regions st) !! (fst b) = Some r.
Hypothesis Hk : r_kind r = RKGroup.
Hypothesis B0 : 0 <= snd b.
Hypothesis IDX : 0 <= idx.
Hypothesis SPAN : snd b + 16 + stride * (idx + 1) <= round_up_pg (r_len r).
Hypothesis S16 : 16 <= stride.
Hypothesis B16 : snd b mod 16 = 0.
Hypothesis SMOD : stride mod 16 = 0.
Hypothesis NOGRP : forall b' gh, (s_groups st) !! b' = Some gh -> fst b' = fst b ->
  snd b' + 9 <= snd b + 16 + stride * idx - 4 \/ snd b + 16 + stride * idx + stride - 4 <= snd b'.
Hypothesis HDR0 : cell_read (get_shadow st (fst b)) (snd b + 16 + stride * idx - 4) = Known 0.

Lemma rslot_facts :
  exists x3 x2 x1 : byte,
    wr_at psegs m1 (P0 - 4) stride
    /\ bytes_at psegs m1 (P0 - 4) [b8 0; b8 (bv_unsigned x3); b8 (bv_unsigned x2); b8 (bv_unsigned x1)]
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -3) = bv_unsigned x3
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -2) = bv_unsigned x2
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -2 + 1) = bv_unsigned x1
    /\ B = r_base r + snd b /\ 4096 <= r_base r
    /\ P0 + stride <= r_base r + round_up_pg (r_len r) /\ r_base r + round_up_pg (r_len r) <= ATOP
    /\ (r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x21000 <= r_base r).
Proof.
  pose proof (rregion_facts st m1 (fst b) r MR Hr) as (R4 & RAL & RC & RI1 & RI2). atop_facts.
  assert (CB : B = r_base r + snd b) by (apply conc_region'; exact Hr).
  assert (SK : 0 <= stride * idx) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite Z.mul_add_distr_l, Z.mul_1_r in SPAN.
  pose proof MR as (_ & _ & _ & _ & _ & SH). destruct (SH (fst b) r Hr Hk) as [HWr HB].
  assert (WRs : wr_at psegs m1 (P0 - 4) stride) by (eapply wr_at_sub; [exact HWr| unfold P0; lia| unfold P0; lia]).
  destruct (HB (snd b + 16 + stride * idx - 4) 0 ltac:(lia) HDR0) as [Y4 _].
  assert (WR3 : wr_at psegs m1 (P0 - 3) 3) by (eapply wr_at_sub; [exact WRs|lia|lia]).
  destruct (rwr_at_bytes_exist m1 (P0 - 3) 3 WR3 ltac:(lia) ltac:(unfold P0; lia)) as (bs & Lbs & Ybs).
  destruct bs as [|x3 [|x2 [|x1 [|? ?]]]]; try discriminate. clear Lbs.
  exists x3, x2, x1.
  assert (NG : forall d, 1 <= d <= 3 -> ~ grp_hdr_cov st (fst b) (snd b + 16 + stride * idx - d)).
  { intros d Hd (b' & gh & Hb' & Hf & Hc).
    pose proof MR as (WF' & _). destruct WF' as (_ & _ & _ & _ & WG). destruct (WG b' gh Hb') as (r' & _ & _ & _ & _ & AL').
    clear - Hd Hc AL' B16 SMOD IDX S16.
    destruct (Z.mod_divide stride 16 ltac:(lia)) as [D _]. destruct (D SMOD) as [q Hq].
    assert (E : stride * idx = 16 * (q * idx)) by (rewrite Hq; ring).
    set (w := q * idx) in E. clearbody w. Z.div_mod_to_equations. lia. }
  pose proof Ybs as (_ & _ & YB).
  assert (Y3 : bytes_at psegs m1 (r_base r + (snd b + 16 + stride * idx - 3)) [x3]).
  { split; [lia|]. split; [change (Z.of_nat (length [x3])) with 1; lia|]. intros i Hi. destruct i; [|cbn in Hi; lia].
    pose proof (YB 0%nat ltac:(cbn; lia)) as YB0. cbn [nth_error Z.of_nat] in YB0 |- *.
    replace (r_base r + (snd b + 16 + stride * idx - 3) + 0) with (P0 - 3 + 0) by (unfold P0; lia). exact YB0. }
  assert (Y2 : bytes_at psegs m1 (r_base r + (snd b + 16 + stride * idx - 2)) [x2]).
  { split; [lia|]. split; [change (Z.of_nat (length [x2])) with 1; lia|]. intros i Hi. destruct i; [|cbn in Hi; lia].
    pose proof (YB 1%nat ltac:(cbn; lia)) as YB1. cbn [nth_error Z.of_nat Pos.of_succ_nat Pos.succ] in YB1 |- *.
    replace (r_base r + (snd b + 16 + stride * idx - 2) + 0) with (P0 - 3 + 1) by (unfold P0; lia). exact YB1. }
  assert (Y1 : bytes_at psegs m1 (r_base r + (snd b + 16 + stride * idx - 1)) [x1]).
  { split; [lia|]. split; [change (Z.of_nat (length [x1])) with 1; lia|]. intros i Hi. destruct i; [|cbn in Hi; lia].
    pose proof (YB 2%nat ltac:(cbn; lia)) as YB2. cbn [nth_error Z.of_nat Pos.of_succ_nat Pos.succ] in YB2 |- *.
    replace (r_base r + (snd b + 16 + stride * idx - 1) + 0) with (P0 - 3 + 2) by (unfold P0; lia). exact YB2. }
  split; [exact WRs|].
  split.
  { rewrite !b8_of_byte. change [b8 0; x3; x2; x1] with ([b8 0] ++ ([x3] ++ ([x2] ++ [x1]))).
    apply bytes_at_app. split; [eapply (bytes_at_at _ _ _ _ _ Y4); unfold P0; lia|]. cbn [length Z.of_nat Pos.of_succ_nat].
    apply bytes_at_app. split; [eapply (bytes_at_at _ _ _ _ _ Y3); unfold P0; lia|]. cbn [length Z.of_nat Pos.of_succ_nat].
    apply bytes_at_app. split; [eapply (bytes_at_at _ _ _ _ _ Y2); unfold P0; lia|]. cbn [length Z.of_nat Pos.of_succ_nat Pos.to_nat].
    eapply (bytes_at_at _ _ _ _ _ Y1); unfold P0; lia. }
  split.
  { apply (rrdv_agree st m1 o (fst b, _) r x3 MR UA Hr Hk); cbn [fst snd]; [lia| |].
    - replace (snd b + (16 + stride * idx) + -3) with (snd b + 16 + stride * idx - 3) by lia. apply NG; lia.
    - eapply bytes_at_at; [exact Y3| lia]. }
  split.
  { apply (rrdv_agree st m1 o (fst b, _) r x2 MR UA Hr Hk); cbn [fst snd]; [lia| |].
    - replace (snd b + (16 + stride * idx) + -2) with (snd b + 16 + stride * idx - 2) by lia. apply NG; lia.
    - eapply bytes_at_at; [exact Y2| lia]. }
  split.
  { apply (rrdv_agree st m1 o (fst b, _) r x1 MR UA Hr Hk); cbn [fst snd]; [lia| |].
    - replace (snd b + (16 + stride * idx) + -2 + 1) with (snd b + 16 + stride * idx - 1) by lia. apply NG; lia.
    - eapply bytes_at_at; [exact Y1| lia]. }
  split; [exact CB|]. split; [exact R4|]. split; [unfold P0; lia|]. split; [exact RC| apply RI1; unfold P0 in *; lia].
Qed.
End SLOT.

(* [comment removed for export] *)
Definition rmalloc_fp (st st' : mstate) (lo sp : Z) (a : Z) : Prop :=
  ralloc_fp (fun k => k <> RKGroup) st' lo sp a \/ new_reg_addr st st' a \/ free_slot_addr st a \/ grp_hdr_addr st a
  \/ fresh_addr st a.

Lemma rmalloc_fp_mono st sta stb lo sp a :
  (forall rid r, (s_regions sta) !! rid = Some r ->
     exists r', (s_regions stb) !! rid = Some r' /\ r_kind r' = r_kind r /\ r_base r' = r_base r /\ r_len r <= r_len r') ->
  rmalloc_fp st sta lo sp a -> rmalloc_fp st stb lo sp a.
Proof.
  intros HR [H|[H|H]]; [| right; left | right; right; exact H].
  - destruct H as [H|[H|[H|(rid & r & Hr & Hk & Ha)]]]; [left; left; exact H| left; right; left; exact H| left; right; right; left; exact H|].
    destruct (HR rid r Hr) as (r' & Hr' & K' & B' & L').
    left. right. right. right. exists rid, r'. split; [exact Hr'|]. split; [congruence|].
    assert (LRE : lr_lo r' = lr_lo r) by (unfold lr_lo; rewrite K', B'; reflexivity).
    pose proof (round_up_pg_mono (r_len r) (r_len r') L'). lia.
  - destruct H as (rid & r & Hr & Hn & Ha). destruct (HR rid r Hr) as (r' & Hr' & K' & B' & L').
    exists rid, r'. split; [exact Hr'|]. split; [exact Hn|].
    assert (LRE : lr_lo r' = lr_lo r) by (unfold lr_lo; rewrite K', B'; reflexivity).
    pose proof (round_up_pg_mono (r_len r) (r_len r') L'). lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section FASTFACTS.
Variables (st : mstate) (LB : list block) (sc n : Z) (g : aptr) (k : Z) (t : N).
Let st1 := set_tick t st.
Let mr := get_meta_rec st g.
Let st2 := upd_meta g (m_set_avail (m_avail mr - 2 ^ k)) st1.
Hypothesis MF : RMFACTS st LB.
Hypothesis ACT : active st sc = Some g.
Hypothesis AV : 0 < m_avail mr.
Hypothesis K0 : 0 <= k.
Hypothesis LBK : lowbit (m_avail mr) = 2 ^ k.
Hypothesis N0 : 0 <= n.
Hypothesis NFIT : n + 4 <= 16 * size_class sc.

Lemma rget_meta_rec_st2 : get_meta_rec st2 g = m_set_avail (m_avail mr - 2 ^ k) mr.
Proof. unfold st2. rewrite get_meta_rec_upd_same. reflexivity. Qed.

Lemma rfast_slot_ok : exists b r,
  slot_ok st2 g b r k n
  /\ (forall a, r_base r + snd b + 16 + get_stride mr * k - 4 <= a < r_base r + snd b + 16 + get_stride mr * k + get_stride mr - 4 ->
        free_slot_addr st a)
  /\ k < 32 /\ m_mem mr = Some b /\ (s_regions st) !! (fst b) = Some r.
Proof.
  ltac2:(KReplay.run1z (kr_t_RMalloc_fp ()) [] "#+c`p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000p,2rcg001`S10p,2stp,2LBp,2MFO5g003Tg005FS11!sD$O1O1f!sO$cp,1gp,3ACTO3g006iS12Q12g007DS13g007`S14!sR$O2S15g008>S16!s8$g008ZS17g0098S18Q!s%'g009]S19g00:BS1:O1O1S1;O1S1<O1!s4%=O2O2S1>!t=%:gS1?g00;AS1@g00;_S1Ag00=HS1B!uJ&1gO2S1CO!u<$cO3S1Dg00?2S1EQ!sc$?KS1Fg00@mS1GQ1CO1S1Hg00BPS1Ig00C2S1JO1O3O1S1KO2S1LO2Q12Q1>Q1Lg00DTS1MQ1J!s%$Mg00DnS1NQ1N!ts%FTS1Op,3st2p,1gf!vd$1kp,1nO6S1P!sq$@!s+$3g00H@S1Qg00H]S1RQ!s%$g00I:S1Sf1O1g00J^S1Tg00K;S1UQ1@f2O3O2Q17Q!vk-Q!v^'VO1S1WO1S1XO1S1YO2g00KYS1Zg00L6S1[p,2mrO1p,1kO2S1\O2S1]!su$!sb$^O2f0O2Q16f0Q1Q!ta$]Q!s]+O2Q1^O2O2!t#$M^!w=$f1O2S1_pB1000i201apB1120S1`!u_$6p,1k!u$'!tf$aO1S1bO2S1c!sH$?Q1FQ1G!t3&g00OOS1dQ1J!t%%eO3!x+%P1S1fQ1N!sJ$PSS1gQ1UQ1Ng00PgS1hQ1Ug00Q;S1ig00QTS1jQ1NO4S1kg00R2S1l!sW$iQ!s?+mg00RKS1n!s?$@f1!{L$RhS1o!{p'6Q1dQ1Nf0O2S1pO3S1q!uy%O2i211rpB0121O2i221b!s3$!zu$rf0!yL%!uY$DQ1KQ!s:%!s1%!ud'Q!zN$TOS1sQ1F!wC%!v-1f0O3S1tQ1f!z3$tQ!{3$Q1Ff1Q1IQ!zn'Q!zV-Q!zQ'Q!z1&!wP%!w4,f4Q!vu%!uA+!u<'!u7'i235MEMnn!x;$3i244Hmem!s4$4f1!t6$!tv1!vE$Jf0O2O3!tr+Q1e!ts/g00Tip,2rcQ!#478VXQ!#4211gf3f!sy$Cg00XIS1u!|z%YmS1v!~W0w!uV$2Q13Q14g00[YS1xf0!zv%6Q!s2%g00]>S1y!zP'!|I&zQ!zP%{!#3{$|!sq2][S1}!sq-!s2$Q!sT'~!sT2_@S20!sT'3Q!s2%!t?$9!s%-!tH%2!s'$2O1S23O1S24O2!#3y%?Q1@g00`hS25!sg+:O1O3!uw%bPS26!tH/Q1A!tq-!s2$Q1=O2S27O2S28!tq/bjS29!sT%S2:Q16Q!s5%Q1yQ1z!tz-VO1S2;O1S2<O1S2!su$>!yJ%!tt+!t;+!s\$23!uO%?!tw$!sH&!uz'4O3!tl$4!t>&!sp%S2@!su%2:!sY$M!s{$@!se'fg00dPS2AO1Q1gQ1JQ2AQ1hQ1Jg00f4!~3'@g00fRS2BO4S2Cg00fk!~N-@Q2Bg00gLO6S2DQ2AO4S2EQ1l!sv$CQ!s:+Ff5g00gjS2G!~b02Ag00iPS2H!{Q%!z5&2I!{Z$2S2JO3S2K!wX/f0O2S2LQ13f0Q20f1!ug%!t[$L!#5'$k4S2Mg00kTS2NQ1xf3O1f1O2g00l5S2OO3S2PQ13f2f3O2S2Q!#6g$!#6m&51i!}J$5!#4>$62ai!}y$6!we&!~j/?Q!#6=%Q!#68&Q1kQ1mQ!#5U'5O3Q!#5P/pO3S2R!sd%g00lUS2Sg00n:S2T!|\&o^S2UO3S2V!zG-T!sw,S2WO2S2X!{:-11CS2YQ2WQ1YO2!y'$S2ZQ13g011cS2[f1Q1R!vO&!{]+2S2\O2g013SS2]g015<S2^!y[$1S2_!#4x&!#4z+!t^%g016_S2`Q1[!|+'!zS+Y!s;&Q2`!tV&!zC$7!za$[!tL%!{v$24O2S2aO2!w>%!sL'!x5$!we$Q1ZQ2`g018AS2bQ1Af4O!x\$Q1[!s1$2!w~/!wy%!sr&!t=&Z!t@'2\O2!}=-!#=x$9!#4[,2cO1S2dO1S2eO1S2fO2S2g!t0'!u~,!s$3i272mrpB2127!u{$!#6//Q1x!#=}'S2h!#60$!#8&'!#5@$2i!sX1}!#>W,6!s5,!sU+j!sU020!t/-k!#5p$!sX'!w#%lO2S2m!wg-5!sx+!#5R&S2n!wD$!#5P2!tX1!s5'!#5V%oO2S2p!tX-9!tX-q!#5T$!tX+>!u2%rO2S2s!tZ,!sz,2?O3S2t!tu-!u=+!#56/!t2+O2S2uO2S2vO2S2!w<$2q!se$!#5?,!#3@'!#36+!sg-!#39'Q2MQ2N!wa,f1O2Q!#3,$xQ!~|1!~w'S2y!{{&!~t6!~<%!}s%!}[%!}@$Q2!#C{$!}>%!wL32S2zO2S2{Q2_O2S2|O!}18Q!}+$!w1-}!vR-Y!sA,!}5,S2~!tQ$o!}8%!sF+aO2S3!uM&S31!sJ'!}6%x!}6+Q!}1$!t?'1S3!vX$!tP,!}:;S33!tB'Z!tE/zO2S34Q2gO2S3!sR+6O2S37O2S38O2S39O2S3:!|{3!#BnO!#Ar%7O2!#BvBf0!}m&!}A%!|p%!|A%!|#&!yu:!#8L$!#<102EQ2Ff8Q!#;/-2JO3Q!yG?!#9=E8!#9=5Q!y|+!#8q18O3S3;!#7=13;!#8i+Q!yu6!w67!v2o9!v2t9!v2O9O3S3<!v23<!v2Q!z@W;!z@H!w-m<!w-t<!w-O<O3S3=!w-3=!w-S!v&i=!v&t=!v&O=O3S3>!v&3>!v&O!z0W?!z0I!v~f@!v~t@!v~O@O3S3?!v~3?!v~Q!uzcA!uztA!uzOAO3S3@!uz3@!uzM!yxWC!yxI!vv`D!vvtD!vvODO3S3A!vv3A!vvO!ur]E!urtE!urOEO3S3B!ur3B!urK!yhWG!yhI!vnZH!vntH!vnOHO3S3C!vn3C!vnM!ujWI!ujtI!ujOIO3S3D!uj3D!ujI!yXWK!yXI!vfTL!vftL!vfOLO3S3E!vf3E!vfK!ubQM!ubtM!ubOMO3S3F!ub3F!ubG!yHWO!yHI!v^NP!v^tP!v^OPO3S3G!v^3G!v^I!uZKQ!uZtQ!uZOQO3S3H!uZ3H!uZE!y8WS!y8H!vVIS!vVC!slHT!sl?!wBVU!wBOUO3S3I!wB3I!wByW!wBE!#\+$f0!vTDV!vT9!s[AW!s[01d!s@$HQ2If!#pq$!vF$!vC'f1O2S3JQ13f1!#bE72x!#n0$4O!#^q5!|EXY!x%OYO3S3K!x%3K!x%y[!x%O!wF<Y!wF<3!wF64O2S3LQ13f4!wF@7!wF>!sr'5O2S3MQ13f5!sr@8!sr7!x8V]!x8O]O3S3N!x83N!x8y_!x8O!v]'7O2S3OQ13f7!v]@;!v]j`!v]O`O3S3P!v]3P!v]G!tgTa!tgOaO3S3Q!tg3Q!tgC!xDWcO!#:uJ!ucNc!ucOcO3S3R!uc3R!ucA!t_Rd!t_OdO3S3S!t_3S!t_>!wBZg!|`O!uaKf!uaOfO3S3T!ua3T!ua8!tNJg!tN3dQ1N!#;Y$U!tX%1?Q2SQ2T!#|}$UO3S3!tj7gO3S3W!tj3!$$c,Q13Q2{Q2]Q2^f!$?|$3X!t|+!wYYkO!#:MR!v'@i!v'83!#:P'!v$'4!v$&!u}6jO3S3Y!u}3Y!u}:!$%M%!wx0!t1%5!t1=kO3S3Z!t13Z!t1:5!t1,!w'Zo!w'Q!u6%7!u6=nO3S3[!u63[!u6:8!u6-!sr5oO3S3\!sr3\!sr:9!sr'!v$Zs!v$O!tw1q!$EA$!tt-!sA+rO3!t~:<!t~+!s_8s!s_<=!$0=%!u]Yw!x_Q!td2u!td<@!td-2Q2}Q39!tmW{O!#USG!t,%2Q2~Q38!t6Vp+01@!t9I!t0%2Q31Q37!t9ZD!t9H!t0&2Q33Q36!t9ZH!t9I3Q36g019i!$0-+!$N>$2K0p,3LBKO4Q!$0R4!$L}$!$0T$3]fZ!sZ+f0!x~$p,1kfcO2g01;ZS3^!yP+p+01K!yS$!#ez$!|O%YO2S3_!s4&!y~-p+01LO3S3`!sJ$!zQ'g01<KS3aQ!$E[&3b!$3I%1zO2S3c!s~'bO2!s?'{!sc'S3d!s/'e!sN'!s\$fg01=3S3gg01=OS3h!t,%f1O3pB0000i282Ha!v\$8S3iQ3fQ3g!si'!t-+pB1!sF$jQ!to$!$PG%3kQ!te'!s8'l!ti'y!sM-mO2S3n!to'o!s/'p!t;&!tc$!v{$!td+!t^'q!t^03m!t^3rQ3^!$1`,!w:%s!u5'!$Qg,!wO0!sV0O!#J//S3tf2Q1sg01>3g01>Y!vj'O2Q3ceS3uO1S3vQ3of5Q!s3%wQ3dp-0p-!#Uk$!s%&g01?:S3xg01?ZS3yg01@FS3zg01A2S3{!sI%A[S3|!s1%BDS3}Q!s%'g01BcS3~O1O1S40O1S4!s0$2O2S43Q!sf$Q!sa$Q40O2S44!s:03}Q!sb$2S45!s9'~O2S46O3O3O3g01CBS47!{4$CnS48Q3yO1!s?$DNS49!s5$g01DnS4:!t4$:!tu%ELS4;Q1@O1f4Q!sA2jS4<Q1@f4O2S4=f2Q!sP&O4S4>f4!s5,O4f1!sc/Q!sy-!sh$3O2S4?O4!s[/S4@O4g01FHS4A!s:$g01FfS4Bg01GJS4C!s;'H5S4Dg01HTS4EQ4Eg01I4S4Fg01ITS4GQ!sQ&Q4DQ!sG$Q!sB$J8S4H!uA%JcS4I!x7$:O2S4Jg01KFS4KQ!s<&9Q1;!v}%L!tb$KmS4MO7S4NQ1IQ4EO1Q4B!t57Q!tL9Q!tG'LMS4O!t1$YO2S4PQ!tB,8Q2!tB$O4Q!t:%Q!t:Bg01M0S4R!sB;TS4S!sB7f6O6S4T!ty@Q4L!ti,2dO2S4U!tg&O7!uzD!ta8Q!t\:7O6S4V!t\BU!t\$!vX$2!z=$W!t\6!sh@Jg01N8S4X!sm&1b!w1-YO8!s$%g01N_!sm,FO2S4Zg01OAf0f2Q1sQ2MQ2OO!#G8$Mg01P3f0f2!#9O%dg01P_!t,$4f1O3O4S4[i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#;G$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__p!s^%@i2A4__p!s^%A!#4n4Q1!u-&S4\Q13Q1Y!~5%]Q12f6Q13f4!#^S$S4^Q12f8!#^F%!$W`%6f!#:I$!#Yd1!#Yp0<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q!$J?$14fmO!$CI,fm!#['+p,1kf9fHfep+01AO:i2B7__arith!vN$Bi2C7__sat53!s7$Ci2D!s7&1!s7$Di2E!s7%49!s7$Ei2F!sH&0!s7$F!sN'G!s=&2!s7$G!sv'H!s=&4!s7$HQ1cg01Q>S4_Q3nQ13Q3m!$Mo/4`!#<7+Q3^Q3`Q1YfIO3S4aQ!#>s:MO3S4b!#:S/S4cQ3bQ3eQ3iQ3jQ3kQ3pQ3qQ3rQ3sQ3tQ3vQ3oQ3wQ3dQ!#83%Q!#8+%!#6X&Q!#6L%!|-B!{{%!xr$dQ!|4,zO2S4e!|7&Q4ZQ4[!{-%!zz%!zq%Q3cf!vh%B!vQ%!vn%!w3%!w$/!vu/!vj&4aQ!u\P1@!u_5<Q1@f!w?$f!ud,!#7FTQ4dQ4KQ4J!~v+g!#3c+gO8!uu;!}`%S4hQ!#bl$3J!{k/S4i!$m7&2K0O!yq%BS4j!vISO4g01QY!#FP-2AVO!#rF02L!#H#&@g01SK!sT,g01S!#GY,!zg%k!#CQ$f0O2S4l!#F\$4l!{3/!~b%mi2I1k!u_$IS4n!tC+4nQ4`!#p=$4mQ12Q3J!tN+Q!t++!t9$o!t+&o!t+1!sf&!~d$3O2S4p!sg6!zU$q!sg&q!sg2!sU55O2S4r!sU&r!sU/!t<&!sU17!#Y?$3!s5&8O2!sY/g01TFS4s!sY'@!se%f0!sU&:O2S4tO3i2J1z!v@$Jf1Q3m!#KQ%6!t<&3m!sV&9O2O3g01TbS4u!s{$tQ!#76%!tE/!sp-f0O6i2K2E'!xw$Ki2L3LE'!sH$L!s+$Kf1f0O2n20010!s#$12!s/&i2M1H!sK$Mi2N2_!s2%N!sW=!sR'O2k!t1%O!sR%i2P1x!sW112P!t0$Q1e!th$QO4!xr$nQ4`O2Q3^Q4bQ1YfJO3!#5M;N!#TE%!#5J&!~iM!#:p23xQ3yQ3z!#Gd0!z:$v!s:&44Q46O3S4wO3Q47O2!#3R&O3!#3T+!#F6-!s+%?!#E~-!#G>0Q4=!#FC0x!s51y!#G2$<Q1@!#<\$zO4!#4RCQ!#E<^!#@y$U@S4{!#E1&WO2S4|!#7k&!#CDY!#D_B|!#9+,=O2S4}!#6E'~!tDF!#7>E!#Hj'!$]4$50!t/'51!#D3J!tr$!tg+52!#C~&!#8%@!#B[$!#BS$!#BK$!#BC$!#B24Q1Yf3O2S53!#3+%1f3O3!#B2%6f4!v9%54O2Q3LQ54!#AvXf0Q15!#Af+p!%'J%k!$^U+fJp+01[p+01_!#9n$!uM%!#=6T2of:f0O1Q30Q26Q2sQ2v!#Z~YR!#Z~EsQ!$ee$2pQ2r!t6ZT!t6ES55f0!t3%g01Ug!$zM9p,1gp+01Up,1k!t%$!vk$g01W[S56Q3]!#\W,}Q1B!$zw+!$s?%57!#\h/f;O3O;Q57Q1uQ1QQ2[!#>Z$O2g01X5S58O!%+k$QQ1RQ2[f!sc'!$mM$O2Q!sH+2g01YUS59!#6J$O2S5:Q2A!v'$!$%5+!s:%!$%5$1Q2G!$|h-!$%:&f0O2S5;O3S5<!se$U!#n9+2O3S5=!s6+!yl$O3S5>O3S5?Q26!{[$R!#e=+3O3S5@Q17!#R,%S5Af5O2!#J]$5@!#Z02i2R2gh!{=$Ri2S2b'!s2$Sg01Z5S5Bg01[`Q5Bf0!w\$O3S5C!tr2g01\7!v<$3S5D!ty0ZO3S5EO3!yV1!#q#Cp+01\O3S5FQ1o!vP/S5G!#ub&!up'g01]eS5Hf3O1g01_Sf3!um%I!v5$Sf0O1f5!#@7$3!s9-4O2Q!s\%!z`3!v;/T3blk!v0$TO2i2U2hi!}N$Ui2V2lo!s2$V!s+$7Q12!x\&!x4+!x#2YO3!u/+5A!z=%Q57!#`V%5J!yr$S5K!ty&!zA$5JQ1[Q57!z:+S5L!x5&S5M!#4a3R!x+%Q5BQ!wn+!wZ2X!tT$!wWI5EQ!w83!vv/Q5K!vw4Q5L!vx0S5N!v{9!vt%!#3iYY!#4yE0!wU,5?Q!vKM5>!zoX]O3S5O!vN-!uoB4s!uH$G!#d\'FQ!#3GF!#y|+!#38$P!z&9^!z&4!%:[%T!}k+aAS5QQ5:Q5:g01a\Q5:O1S5Rg01b8S5S!sO+bXQ14O4S5Tf4O5O3!$sP%\O2S5U!zS$!zp0U!#gA/58O2!#3~5!wG/i2W1o!vH$Wf1!xR,ZO2!xY%6!x7'!ub-5O!uU@Q!uP'Q5RQ5T!s{,^O2!u93V!u95V!u9Sg01c6!#:cA[!#:c&ZQ!#oD1[!#oD$X!#Hu=\!#Hu?a!%%u'5W!#mK'!s7$!${n&!%&4'S5X!s/'Y!#m8-Q24!#m735Z!#m7/!sk,!uk$8S5[!tI'=O2S5\!tI-=!tI,>!tI,]!s/'^!tI1=!tI5_!tI1>!tI3`!#Kc>5]f8!#mU$5aQ5Xf;!s3&b!#K}D43Q4wO3S5c!#Kg1S5d!#Kj8!#jz%2Q!#K3&@!#K%E!#i?DQ!#JGzL!#ik/!#IC&!#\R&O7S5f!tID!#Z7,!tT:g!#J%DKg01ddS5g!}g$e!#L'&!%%5'5hO3S5i!tg+!#JKp4\Q4]Q4^Q!#X@$!$DX&1Rf5!tR/j!~U6!~a1!#JE?3Q14p!#}]&!#JO'+01D!#e:1Of^f{!#JI/i2X!#c~%7!s7$Xi2Y!s7&5!s7$Y!#JG,!#JkG!s\%i2Z!sm&6!s7$Z!t+'[!s=&8!s7$[O:Q1?g01eGS5kg01fnS5lg01hUS5mp,2stQ5>O2!#@V%1C!#@V&n!#6N%g01j=S5oQ14!#U7$!#;741?Q5kQ5lQ!sw+O!sw%!#7t?f0!#7i'S5p!%+|$!%P6$5q!tS'rO2S5s!#8$&!tS+!#9\%0!#8_+\O2S5t!#7+$6!t_6F!t_FQ5t!#9K+5r!#9%%!tF/!us83Q1RQ5pQ34O2!$/1%g!#aO$!tu&U!tu,]O2S5u!u#%!#Ij'!t_>u!t_,!t,-f!t,%g01kdS5v!#BXV`!#BXBp+01^Q5v!sz-!%St,p+01_!%Sw-!sG$!$T[$3!w/-RQ!%Se$!#;K/`O3S5wO2!$2f%!x%$xQ!%Ro65x!%Ro7Q!%Ra&!}W$0!u[<_O2S5yQ5yO3S5z!#D/I_O!$=|/S5{Q1pO3!vD1fgg01l>!sy$uQ1B!v8,O2S5|g01nI!u:$!%=l'3mO2!s2%2S5}O3Q4_!vp6h!vpIiO1Q!v`3~!v`9~!v`8S60!vc2S61!vf,!vK15{!vq$NfhO2O3S6!sf$3O2S64O2fGfA!#k]'fEO4!t}$ZQ1YQ!%8`2!|L$!%=s-!#[2%!sS$2b!%D`&[!#f;2!%^\%+01e!|C&!sX&!s>$!s[3fHfCO1Q35g0202!w#1bfk!w#'Q4uQ1uQ5}!x/$!yN%G!%MN$!yU'cO2S65O3i2\1m!tZ$\p+01a!sU+Q5}!sV/bO2S66O3eQ5|f3O6fg!z1JbO3S67!z4$3st2!$E3,kO2S68O3efcQ!$As'k!$H8&69e!#EZ2!sq$:Q1Yf_O3S6;!#E`;cO3S6<!#u~06=!#Ef6fO2S6>!#DC,fO!#DC'!%G0'S6?!s/'@!#DC0f!#DC36A!#DC0g!#DC16BQ5WQ5YQ5ZQ5[Q5\Q5^Q5_Q!#D[BQ5aQ5XQ5bQ6?f>!#DZ$6CQ3dQ4hQ4if0!uw/24O3S6DfqO!#sQ%i2]!#<#%!#=O$]!#<>$!#=9^!#=--!#<{$!t$%i2^!t9%6!#x=$^!v$&6:O2eQ6;Q!wO26>Q6@Q6AQ!v8gQ!v1%1!#xO5!#xED!#hD\P!#jV3gO8!#kgaQ4{Q4d!#hU&6E!su+6E!#E7DQ1@Q3_!#y\'!}a$@f!%Ju&!s3$!$E{$!#DX4f0Q2YQ6!${:$fAfmO!$%j$!#g=$!yO~!s+$^!tl%!tQ$:!$Gr+e!#5$02Q3l!$B,%!%[W%!#:\'\!yy~!yy-!#Hx2!#N7:y!$:a/6F!#N:%S6G!#N=e!yW@!$8F-X!$46+6H!s}C!#Mq~!#Mq/Q!#O7'S6I!#MQ~!#MQ+f5O2S6J!#MDfNO!#MD1N!#MD1Yfhp+01F!#pj4!|S~!|S%S6K!|33Q5}O1S6LO2O2!#=Z&!|c16!%e2'b!|Z~!|Z=!#7XU!$>CO!ug$!zSE!$>57Y!zUH!zC+2f1!%Yq%!$:j'1!$:j0!y{'@!$:@$!yP,+01a!#6p~!#6p66Q6L!tm$!y/9!#O/&!#B0%S6M!%bC%!yC$R!%nU-:O!$]F&!#O3$l!#P:,\!#>;~!#>;0!~d,!yj3!#7<$>f1Q4?!#^AE!yE?!#[Z%g!yQ'PO3g021^S6N!s?$e!sH'0Q5h!$MJ$!#79,VO2S6O!#5V'P!#=u+P!#5YT!uj0!wv'f0!#<-%Zf1Q1Rf2!wh1f3O!#o|'Rf1!sR+2Q1Rf3!#\M,6Q!sU$4!z|6!#5y/f0!xc&}O1O!%#5,!$S4,6DfFO!#[_$!{C~!{C1!z|+!#?5$S6R!#Z+%!#5g$S!sB$L!z|8kO1O1S6T!|#>!%lg&!{J~!{J:!#6,U!#>nE!$?~'6U!zP,U!#EEF!v+$f0O2S6V!s3&!yT$W!#E31!$HQ+h!#Kd&!ww-!xy~!xy$YQ6S!x=;!$fM'!#50%!#ES&!xH%fR!#Eq,!$va,!#<;:1Q!s%$!sr&^O2p,1nO2!#n`%!#F$~!#F$@!#mb0g022AS6X!xq$3Q4vO3!$[L242O1S6!|I$Z!sB&!sV$g022j!s{$YO2!s`%4w!#5>&!$;>E?!#GA0[!$Zn+!$Zh+xO4!#7La!#73$4J!#7O&!$8/&2c!#53$\!#7C%Q4Xg023SS6]!sN$eg0246S6^Q2eO1O3S6_!$:{I!|H-!#@FQ!#PxD6\!tS'4T!$;7g!#HQ,`!suf!#:p,a!su,!s^>g024TS6b!wq$b!wq&!#ps%^O2S6cO3Q5e!wf$Q!wa'Q6^!&+K$3!#C1&8!$<Sq6Q1Zf0Q6QO2Q2gO2Q6WQ12Q3Mf6!$<E$13Q14f6O2S6d!~L+f5!#c,$6!~E+!#K';!#K1F2l!#Jp0p,1n!#6=,B!#J~$ap,2N0!#K'$!uc%!#Df~!#Df1!#5;$6S!#572!#5k&!tj$!#MJ%!sD$e!#E14!uM%!x[$e!#<<~!#<<?!s%+!#Tw3!#4G8=!#4GjP!$d/&1O2S6fO3S6g!}O0!#U\e!sri!#Fh'6cO3S6h!~N$g!#5kJ!~mIQ!s}%!#~$+!~5Z!xA01!#js%f3O2S6if1!#Fw%Yf2O2S6j!zE%f!#mW$!sQ&!$<<$3M!sB&4!~7%5!#V7Tf0!#l:+p,1k!$Gy-1nfCfhp,4NFI!$C|$O!#zv$!#AH~!#AH16e!#AH<!$7RH!#lD'5;O3S6kQ!$7S7f!$7SAp+01gO3S6l!#KP&!&4_%!#{t$O2S6m!#r@%!wZ$!sf$6m!&5+'!x'%!$4p@!#CO%7!u;&!ty;e!tyF!}_$n!ty+6S!#}k%6oO2S6p!tx5p!w,$!ttG!#Es:!#~3+3st2!u$0!}G$qO!#~D&!#TO-!v],r!tc'!$#P0\f5!t+667!st,RQ!uL%s!sg4!ty9!&3#$!#~='Z!#J%%!#8m%!#88$tQ1[f2!x#%6g0257S6u!sU'[f3!$L@'!se%!u7$vO!#xb&!&Q+1!s%8aO1!s$9S6w!wC1i2_3off!wD$_!#9o%!u;+!tx$!#x4+!#t@1e!$:t$b!$:t1!y0&!t5'!#:_~!#:_D4z!#:_33Q4=O4S6x!#XQm!#:n'50O3S6yQ6fO3Q6c!#XD%!#Pg+z!#Gge!#E`Ef!t?+{!t?D`!#:;H!u_0J!#Em$6yO3S6|Q4X!s?-iO3S6}!#:br!#Wm$v!#ZW$!$%E&6WQ3MQ3LQ16!|M%!#i[&~!|I&6!#47$Zf4Q!$87Xf0p,1nfD!#:\0fBfk!#EP,!#:V~!#:V5!ub%\Q!~r%!&;q-1Rp!&[,&!#]U$70O2S71O2g025TS72Q70Q2z!sY-3^!}g%fcO3S7!~$2l!$#+074!#Zz~!#Zz\!|B/!$sMD75!{/$V!$sM276!#Z?/l!#Z?~!#Z?573Q!v~~!v~&!#w`=!#w;f!#v^r!#H`G5h!#6d$!$Dw+!#vJ|!#G6&!|o,7Q5jO!#vPeRO!#vP1R!#vP1]flp+01J!#vP~!#vP9O5Q13Q71Q34O2g026B!#40%!#6c$!#rE%YQ6wQ3^!#3<$fdO3S78!$3k;h!$RM1S79!#3b~C!%'Fd!%';$!$-k'!%'0:!%B^%YO2!%'8/!#3F~!#3F%8Q!vb~!vb'!#=,/!$xa93}Q6YO1S7:O2S7;!#de&ZQ5c!#dNK!#C8/5!$x-%5O2S7<O4!#dj-f1Q!#CPc6}Q4K!#d[9<O2!#dS%S7=!#UFJz!#CJ_7=Q4XQ!#eIm!#D3l!#Cr/P!#c2%6wO2!#bl5!#7#Ti2`4__x5!s4$`Q!z&213!#bv$!#wW$!#t`+!s<%77!#Q&'!#DY$if4!#DY&!#N#$!#x-'6!sd02gO2Q53Q3OQ!#cT%RQ1Zf6f7O2S7>!#5:%!$aw%Z!#5=$!#DxA!#8MH`f0!#81/nfF!#E<3DfGfm!#E@,;!v_$!#8E~!#8E/i2a2H!#4u$a!s+$Mi2b2OF!wg$bi2c2O!$CA$c!s+$_Q!#PH-!#UI$6Q!#R9$6oQ!#Qz+!#Q;2!#Q4$!#tG;fQ59Q1JQ1@O2S7?O1S7@!#Z,%7?!&nA$!&mR%7?O4S7A!&mf/!s:%BQ!$ig&Q6qQ6rO4g026nS7C!$H%07?!sO$JQ1@!'&T$1kO4O2S7D!#V1&g028S!$g1Abp!$g1%aQ6KO:Q1?Q!u%/7AQ!t_07Q5JO4Q7C!$ub/7EO6Q7D!$YP;!sx>!#Xn-dO!$W-&1\O2O4Q!s~+!uF$Wf0Q65!u'$!$Xn$!tw?qQ1!$W=?65!$kC0!t</f0i2d2S!z?%d!s+%!v7E6s!v7$!wk-7D!#Yr+p+01[Q1v!$Sl-!#k+1|!w|%!#yf~!#yf/!$hMA6ZQ!%53D!$@y$!$0rF!#H49!%0~JdQ4X!#h?-!#:VC!$haX5e!#XU/!#:rEH!tX[!%Q_BJ!#vJ21aO1O3S7F!#Y%&7G!tnE!w#/!#zn\!#xA&5eO3S7H!#E1'!#>[?HQ4XQ!t|+!#xMeB!%Q7;Q14f2O2S7I!#FU$f!#`c+12f5!&'Y$1O2S7J!#<i%Y!%,a$2f8Q16f3!&t1%Q6d!$]D&4Q1Qf5f6O2S7K!#8n$7K!sM&!#<:]!%Qh,hQ3n!#m~/k!%Od/f5fW!#y2$i!#<A~!#<A9!u}-x!$6B$7L!u|&L!u|&!#;L8~!#4t~!#4t2Q1!$E#ngQ7GO7S7M!|A+7M!$5jG!%MC$6f0!y]'!%L,%6f1!yH3!$5t%}!#SF,e!#Z^~!#Z^5!xH,}!xH&N!xH&N!xH@!s]'!'2}$!sY%!'31&zO!$TH~!$TH5Q!#:U9g02:KS7O!s1%;4!s-&U!#XU'PQ44O3Q46!#OFO!$4z&3!#O6,!s2-S7Q!sA01Q!%HlF!#92E!#8pB{Q5h!#N<I!#8XE!$T}EXQ!%Zb'!#7x&!#7tL!w{,6j!$]C+!'9]'!$Tr$4p!#78%z!#6i;!#6]1!#d<-!$Rf$!'+6&!#6>$]!#6>$!$yZ$!|t~!|t925!|t&R!|t&R!uQ&!|t;!';f98Q2eO1S7SO1S7TO2S7U!}'@!$iq$7TO2!$in+!s4$!#[?$7U!#]h+V!#;r%!$ik-7T!$ik2!$ih/!se,!wJ$8!~Bu7VfAQ3uO1!#86u!#BXQ2<!$9|-7!|Vi!t//7S!t/0!#9kQ!'3I$!#9k-!y1'!#9k/!'3$'fR!#9h&i2e!$l4%!%iW$e!{%-!|'~!s+$ei2f!tK&!t\%f!|B-9!|B&W!|B&W!uI&!|B826Q28Q2@O2!#MX~!#MX?!$W$9zf!#f;'!#M9E!yd<52O7S7X!#K0Y6`!$^j:4O6!{4,g02<3!sg87X!sg;5O6S7Y!#8W$!#8UK!#I?7!#Ay,=!{4'7If3O!'<j&7IQ16f2!sE&!$7J5!#8c0!#H6,v!$BA/!%X$,Pp+01a!#8f~!#8f5!&]`%!#B_$A!{M&Z!{M&Z!ut-!$Q=$7ZQ!'LH06L!$r=%!#7l$WO!%'[%!|$'OMi2g3S2!#^K$gi2h1U!s1$!%u;$hQ4_Q61Q64!ss$0Q!%0J/!%0S1!&`D1FQ1GQ!'^<%f3O2S7[!$~z&!#N<$\!tw,!%ND9=!&Dl/3UO3S7]Q12Q!&GX$!%n2$26Q!&63,Q7[O1f0!%XE%!s@-}!s@1!vT&!vz%Sf1!%S3$Q16f5Q1!%1;'3XO2S7^!w'+!%,n'!sE%2[Q7[!'Mw%7_Q58!z%%!sl&!sP$7_Q1[!tI$!%5t'!s$1!{E$5O!%3S1O2i2i1g!s3$ip,1gQ!%4d5!w75HQ!vt'!vFD1CO1S7`!vI9!sC%a!vL-S7b!vO4!%H5$f4Q!v@@1Cf0O2S7cO2S7d!%Tz$7e!sc,!vF&dQ5q!vA&S7f!vDI!#bh$!%6q+!v/765!y}C6q!y}4!vZ3!us6!yX$6f3!us17e!s?-!u<Bfj!u1$!u$56!u$D7!u$068!sW%69!u$<kO1f!tt$6f2!we&kO1Q6T!tg%S7g!x+3kO1Q!wz%h!{?%!se,!ww%h!ww,!u^9p,1kQ4_!uO,!%2V'aO2S7i!u\C!#fk-!&\-3dQ1NfjO2O3S7!'O/$!%2K&j!%2K&7kQ!$uF%!{c17`p!&B1,7l!s@-a!s@0mO2S7n!vf0j!'LB%!#T[$R!s9&!$gA%j!$o?$!vo%o!vo3jO1Q5nO2S7p!vo%!sn,!vo%p!vo3S7qO2S7rO2S7sO2S7t!%Up$`Q4_Q7jQ7tff!s1$kQ7sfbQ4_Q3lQ7rp,2K0!s?$nQ7qQ56Q7lQ7mfGO3Q4uQ1FQ7i!wY$2Q!xf95!t<$u!xf9u!tu3!x\$W!{/'!{2$7J!sz$Rf3!u\%R!#_7$!#Jb+v!sF&!%<m%R!%x9$O2Q13f3!#8m$w!#K,%7w!sR&4!tY%R!sG%!sr'g02<Wf2!sg$3f1!%xw/!s-%0i2j1p!tt$j!s+$\i2k1n!s1$k!u,,7vpB1!sI$112\!s+$kf0!$+=&!$8g'!&fE,S7!%BL,Q72!#P\$!$oI6!#E83!#E+a3dQ75Q!$7@1!#[`0!#?|qS7y!u=w!$6w~!$6wt6I!$6B|6J!#Wc7!#gHC!$6'-KO!$6'1K!$6'1V!&:,$C!$6'4!yErO5O!&9k$!$X{%!|U$!$MI,1RQ!|K/O2O2g02=>!#Z91!z3yQ!&4r%!ujs!%I@$4Q1\!$O{$6<Q1Yf`!%cd=dO!%cd=!u^e!z&/!s%+!$4J:3}Q7:O1S7z!$R3$!sD$7;!$qv%!#d+$!sb87z!sU+!$rk'4vQ!&O:&!#df1!#dh:=f2!$4}%6O2!&NG,7<f3!$5N17!sO&7O2O4!$eJc!#tc%!$1r$!$eM$cO2S7!&-D';O2S7|O3S7}!#dkI!$C#E7}Q7{!$C#%!$PP,!tD+22O2S7~O3!sM$!tFK!#wZU!#wT$!$Tc-!$fR+OO3Q4PO3Q7}O3S80!$Th'!$gc+!#{fCX!t0080!um%6c!#^`7!x,WPQ4KQ7{!wam!wV&O!uq$S81!wa,!x%&~!%12/!&2,'!#:'Ca!u_a!zf$7!&5e4R!xzO6I!wyG!$Jc+0!wn/!yvc!$?''81!yi$O3S82!ykf2!yk6!$<a0!#=HY`i2l4__x6!s4$li2m4__x7!s4$mQ!#6]7!#86$6~O2!#;@&Z!#~W$!#Up$!s6&7!s6%O!#S;1R!#G:$!sP$YO2Q7>O2S83!$=E$!#Pg'!sS%83f6O!%`q-3Q1Y!'kl$!%7#&7!%7#'8Q1Rf:!%7S16!sR&4!&Di$!s0$!'ib&2Q13f7!s?%6!se%7f9!t9'!u&,f7!t:&!%Mo&Zf;f<!sN%S8!$p1%!sl,!u0%!t5&!u0&O!$>rJ!#ABB`!s+$l!s+$m!$?+1!$>~,!%W{/2O3!#N|%{O1O1fBQ1Sf{O1f?f@fAfffDfo!#Ad$>!yF$!#Adw!s+$!$?0%Q12Q!#PK81!$n/3aO3S85!w?%5r!w9%6!$Cb-!#Pk'86!#Nt$!w:,e!t7C85!%lF+O2S87!#Ql787!#Ou2e!u8K!$;k27i!%mc0O2S88!tC98!tC6G!#Fv,`O6Q7qe!#>\$!s$/!}p$8!s+$0Q4_Q1cQ63fCQ4_Q5zQ62Q1sQ1FQ5yO2fd!s['i2n2E!#Mr$n!s6%o4SPAN!s8$oi2p2K!#Fk$!&^W$pi2q5NOGRP!s5$q!t<$N!s+$q!&L,&11100001!&L^-r2F!y>%ri2s3MP!&M9$si2t3GS!#vT$t!&Lm11!&Lm2f0O1Q2vQ12Q2tQ2uQ!&>n$!s1$!$ne1U!$ne$R!#Eu=V!#EuJ!#Ei>XQ5a!#OP2!&#b2vQ7OQ1@Q7PQ45!$RkQz!$&&17Q!$&L0!#DKC~!#=,C!&LFa|Q4{!&g'&?!%Y+'!#>mC!$Q2+7Y!#:dY!#Q$1!|P$=!$O>$!$&/$3!#mF$4pf7!#6qQ@f0!&9zP65!&9pB!#7I-A!#Qm-CfUf=!$mj/i2u!#x\$7!#nx$ui2v!#xm%!sH%vi2w!s7&!#qh$wi2x!s7&!}c%xi2y!s7&!%J\$y!sN'z!s=&!&#e$z!sv'{!s=&!w?%{!tF'|!tW&!#{Z$!$G}$Ni2}3E6!$Jh$}!}kG!sD-2!~z$!s'$i2~3S3!t$%~i305GSC4!uW$30i313P2k!s3$1i323K32!s3$2i333KAI!s3$3i343TB!sM%4!&>tY!'aGEe!s/$gi353UNDpB0135!unC!s+$~!sL+1!sL9i364SMO!sz%6!sTE73S16!sS$7!sSC!s+$oi383B!sY&8!u&Ci392B!s2$39!sRE:2Hk!sR$:!sRE;2Hr!sR$;!vVH1!uS7!&]o$!sL%!#9a<!t@'<4AVAI!tB$<i3=2!s2&=!tzE>3Hgh!sS$>!t{H6!t{e?3ML!w>%?!xrE@3SC!vk%@!t$EA2FB!sR$A!t#EB2L!vC%B!sREC3FR!tS%C!sSED3AV!sS%D!sSEE3MSL!sS$E!sS=i3F2FG!~V$F!s+'012!#4B$!#A?$2!$8C$?!$Y<1!+R1&!+RG,!s9%Q!+TA/sQ1f!s=1!#r+'!s;-!sZ,g02=i!#40Q!sj'!&KyA1!$DR$i3G3Heq!ud$G!ud/n10112W!#6[$12001!&y;$pB2!v&$212W!sV%i3H3GSC!v{$H!{oEI4!#77$013I!sT?2120i3J2FA!tk$Jo").
Qed.
End FASTFACTS.

End CANSEC1.
