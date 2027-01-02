(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import SysStep SFModel. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_example_large_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocKit_A.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Export Malloc_fp.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MallocP Require Import RMallocRep RMallocTree RF_enframe RMallocKit_A.
Import ListNotations.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMalloc_fp () := KReplay.lz_vm "#$=vC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t?~lWin;!t?-C:!t9q4UnpW!t>&=!s,%Facts_A9mf_active!tBx7!t;%P:R!s/%Rep<ref_reserved!u_~!u_2;fact!ua'!x8r4Spec!tD&5stripI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z01!s`>t!s`@2!sD=8positive!sKI1!sKG3!ut82eq00I!tu?0!w^~c;m_sizeclass!t6~c<get_meta_recC!xu8not!tP~c4optr!{I~c5m_memK!uR19Datatypes6option02!u[~c4aptr!y~:x00I!tI~6region00I!#4k}9!s,%_fp7slot_ok!#3@=3sub!sC=add!wP~c6r_baseC!x};3snd!~U>N!uN?mul!u1~c:get_strideC!x:~!x:,>free_!x?$addr!|QD1I!sHC0C35stdpp4base6lookupI!s:'gma!s'%00C4!s:%7n!wG%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!x^=fs!#55~c9s_!}7%sK!#9]:1!#?=~!#?=08mf_gmeta!tA~!tA2:fact!tC%!#5=~4meta00!|#~!|#'Rep9meta!|#$!yQ~c7m_avail!#3w<pow!tO~c7m_free!#76~c:m_last_idx!t5~c:!uA%able!#<u8or!#CW~oc8m_maplen!{k~c4ghdr!#6c+9decidable;prod_!#6@%!#6Y2Z!#6Y;>!s]$!#6\3!#6z,Z!sD-!v\~8s_groupsK!v\~!v\%!#:c<4bool!#>>=7testbitK!sgA1!xp~c5rkind!{1~!#Ay$kindK!u=~!u=&3!w2<6modulo!#Vx~!#Vx1sstart_of!#O]~;round_up_pg!#M&~5r_len!#L`~4UNIT!#7x~:size_!#S#$!#G4~!#G4+lowbit_!~D&C4!zY&9micromega9SatDivModCZ_mod_nonneg!s,&!{2<>pow_pos!sN&!#:>74True!#4&=:pow!sf9!#4,+:comparison!#4t>!sL%e!#4t<list02I!uv5:ZM!s1';!s|%!wS$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!#9Q=!sF$!vF76VarMap1t03!sD@1!sD@!wt7!sD,!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKi!#Se-!u|3uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!zRF3Op203K!uOA!t8F!uRG5!sJF3!u$I5!wp<8B!sq&!sH6!{e-CZ!sT$Checker_sound!sXA=!sX0C!zU<4find!#S973and!#S:~oc=F_m!sG&ast;!#8F%pow2!#64;4land!#Ng<opp!#e376eq_ind!sB88!sB%_r!x:I!#VD~!#VD1=mf_free_clearK!#Mf:1!#>=~2IB!#3N<prod!#Ub~oc<!s,%Blocks5block!{2+5Lists4List2In!tT~!tT18blk!#W:$!t@~!t@5addr!uZ~!uZ7iz!#QA'!#b7%;from_!s2%!#`y;2idK!yIA!#s6=1N!|p~!|p47mf_hdr0!#9$D3!#P\~7cellval!#P^~oc9cell_read!#j\~!#j\$hadowK!vQ~!vQ+1!#fn9x01C<!y^v!$$J2_fp<WithCeiling09FASTFACTSAr!#xC-_st!#uQ~c;m_set!#cP$K!#t1~!#t14!#BOE5!#<KC!#Jd%!sOL7!tCE7!#3m?2!sgE4!#?P<div!sC<Dmul_le_mono!#QR&!#h+<Bdiv_lt_upper_boun!}V~oc7s_slots!#6c~!#6c0Amf!tA%_complete!xRK4!wi>3Pol!#9??Z!#Hl7!#I826!#W{~!#W{+7az!~h$!#EX79False_i!#FX=7div_mo!sG==mod_pos!yW%!#<n;!#WB-2!#687!#XP$!#E&s3Lib9LiaTuning9zify_don!#m<85!v/$!#Y3==add!|p+r!sM<Amul!#[c0".
Open Scope Z_scope.

Notation RMFACTS := (@MFACTS_g ref_reserved).

(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* [comment removed for export] *)
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma rreserved_disjoint2 : forall b n, ranges_free ref_reserved b n = true -> 0 < n ->
  (b + n <= 0x10000 \/ 0x29000 <= b) /\ (b + n <= 0x29000 \/ 0x5c000 <= b).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros b n H Hn. pose proof (rreserved_disjoint b n H). lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma wr8_comm p q v w st : fst p = fst q -> snd p <> snd q -> wr8 p v (wr8 q w st) = wr8 q w (wr8 p v st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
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
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold B. apply (conc_region' st2 b r Hr). Qed.

Lemma rsk_nonneg : 0 <= stride * k.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply Z.mul_nonneg_nonneg; lia. Qed.

(* [comment removed for export] *)
Lemma rwr8_rep : forall stx mx (o v : Z),
  rmrep stx mx -> ticks_ok stx ->
  s_regions stx = s_regions st2 -> s_groups stx = s_groups st2 ->
  snd b + 16 + stride * k - 4 <= o < snd b + 16 + stride * k + stride - 4 ->
  0 <= v < 256 ->
  rmrep (wr8 (fst b, o) v stx) (write_to_mem mx (wa (r_base r + o)) [b8 v]) /\ ticks_ok (wr8 (fst b, o) v stx).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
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
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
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
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros stx mx o v MRx TKx ER EG Ho Ho4 Hv. pose proof rsk_nonneg.
  apply (rmrep_wr32 stx mx (fst b, o) v r MRx TKx); cbn [fst snd]; [rewrite ER; exact Hr| exact Hk| lia| lia| |exact Hv].
  intros b' gh Hb' Hf. rewrite EG in Hb'. destruct (NOGRP b' gh Hb' Hf); lia.
Qed.

(* [comment removed for export] *)
Lemma wr16_wr8_comm p q v w st : fst p = fst q -> snd q <> snd p -> snd q <> snd p + 1 ->
  wr8 q w (wr16 p v st) = wr16 p v (wr8 q w st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hf H0 H1. unfold wr16.
  rewrite (wr8_comm q (aadd p 1)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q p) by (auto || lia). reflexivity.
Qed.

Lemma wr32_wr8_comm p q v w st : fst p = fst q -> snd q + 1 = snd p ->
  wr8 q w (wr32 p v st) = wr32 p v (wr8 q w st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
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
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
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
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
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
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m1 o q r x MR UA Hr Hk Ho NG Hb.
  unfold rdv. destruct (cell_read (get_shadow st (fst q)) (snd q)) as [v|h] eqn:E.
  - destruct (rmrep_shadow_read st m1 (fst q) r (snd q) v MR Hr Hk Ho E) as [RD Hv].
    pose proof (bytes_at_read psegs m1 _ [x] 0 1 Hb ltac:(lia) ltac:(cbn; lia)) as RD'. cbn [firstn skipn Z.to_nat] in RD'.
    rewrite Z.add_0_r in RD'. rewrite RD in RD'. inversion RD'. rewrite b8_unsigned by lia. reflexivity.
  - unfold pans_mem. rewrite (conc_region' st q r Hr).
    destruct Hb as (_ & _ & HB). specialize (HB 0%nat ltac:(cbn; lia)). cbn in HB. rewrite Z.add_0_r in HB.
    unfold mrd in HB |- *. rewrite <- (UA (fst q) r (snd q) h Hr Hk Ho E NG).
    destruct (m1 (wa (r_base r + snd q))) as [b|] eqn:EMX; [inversion HB; subst; reflexivity|].
    exfalso. pose proof MR as ((_ & WR & _) & _). destruct (WR _ _ Hr) as (RB0 & _ & _ & RBC & RF). unfold OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    pose proof (rreserved_disjoint1 _ _ RF ltac:(lia)) as D.
    rewrite ref_seg_rom_none in HB; [discriminate|]. rewrite wa_unsigned by lia. lia.
Qed.

(* [comment removed for export] *)
Lemma rmeta_chunk_facts : forall st m g,
  rmrep st m -> meta_slot st g ->
  let G := conc st g in
  rw_cells psegs m G (meta_cells st (get_meta_rec st g))
  /\ 0 < G /\ G + 40 <= alloc_ceiling
  /\ (G + 40 <= 0x10000 \/ 0x29000 <= G) /\ (G + 40 <= 0x29000 \/ 0x5c000 <= G)
  /\ (forall rid' r', (s_regions st) !! rid' = Some r' -> r_kind r' = RKGroup ->
        G + 40 <= r_base r' \/ r_base r' + round_up_pg (r_len r') <= G)
  /\ (exists rid0 r0, (s_regions st) !! rid0 = Some r0 /\ r_kind r0 <> RKGroup
        /\ lr_lo r0 <= G /\ G + 40 <= r_base r0 + round_up_pg (r_len r0)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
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
  4096 <= r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x29000 <= r_base r)
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x29000 \/ 0x5c000 <= r_base r).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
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
    /\ P0 + stride <= r_base r + round_up_pg (r_len r) /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling
    /\ (r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x29000 <= r_base r).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  pose proof (rregion_facts st m1 (fst b) r MR Hr) as (R4 & RAL & RC & RI1 & RI2). unfold OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RC |- *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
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
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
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
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold st2. rewrite get_meta_rec_upd_same. reflexivity. Qed.

Lemma rfast_slot_ok : exists b r,
  slot_ok st2 g b r k n
  /\ (forall a, r_base r + snd b + 16 + get_stride mr * k - 4 <= a < r_base r + snd b + 16 + get_stride mr * k + get_stride mr - 4 ->
        free_slot_addr st a)
  /\ k < 32 /\ m_mem mr = Some b /\ (s_regions st) !! (fst b) = Some r.
Proof. ltac2:(KReplay.run1z (kr_t_RMalloc_fp ()) [] "#+|\p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000p,4CE__O1g001a!s4/3Lg005@S10p,2stp,2LBp,2MFO4g0075g008kS11!sD$O1O1f!sO$cp,1gp,3ACTO3g00:MS12Q12g00:hS13g00;DS14!sR$O2S15g00;bS16!s8$g00<>S17g00<\S18Q!s%'g00=AS19g00=fS1:O1O1S1;O1S1<O1!s4%=O2O2S1>!t=%>KS1?g00>eS1@g00?CS1Ag00@kS1B!uJ&1gO2S1CO!u<$cO3S1Dg00BTS1EQ!sc$BmS1Fg00DNS1GQ1CO1S1Hg00F0S1Ig00FRS1JO1O3O1S1KO2S1LO2Q12Q1>Q1Lg00H3S1MQ1J!s%$Mg00HMS1NQ1N!ts%J2S1Op,3st2p,1gf!vd$1kp,1nO6S1P!sq$@!s+$3g00KbS1Qg00L?S1RQ!s%$g00L\S1Sf1!w}$N?S1Tg00N\S1UQ1@f2O3O2Q17Q!vk-Q!v^'VO1S1WO1S1XO1S1YO2g00O:S1Zg00OWS1[p,2mrO1p,1kO2S1\O2S1]!su$!sb$^O2f0O2Q16f0Q1Q!ta$]Q!s]+O2Q1^O2O2!t#$Q>!w=$f1O2S1_pB1000i201apB1120S1`!u_$6p,1k!u$'!tf$aO1S1bO2S1c!sH$?Q1FQ1G!t3&g00S3S1dQ1J!t%%eO3!x+%SUS1fQ1N!sJ$T7S1gQ1UQ1Ng00TKS1hQ1Ug00T_S1ig00U8S1jQ1NO4S1kg00UVS1l!sW$iQ!s?+mg00UoS1n!s?$@f1!{L$VLS1o!{p'6Q1dQ1Nf0O2S1pO3S1q!uy%O2i211rpB0121O2i221b!s3$!zu$rf0!yL%!uY$DQ1KQ!s:%!s1%!ud'Q!zN$X2S1sQ1F!wC%!v-1f0O3S1tQ1f!z3$tQ!{3$Q1Ff1Q1IQ!zn'Q!zV-Q!zQ'Q!z1&!wP%!w4,f4Q!vu%!uA+!u<'!u7'i235MEMnn!x;$3i244Hmem!s4$4f1!t6$!tv1!vE$Jf0O2O3!tr+Q1e!ts/g00XLQ!#428Z?Q!#4,11gf3f!st$Cg00\4S1u!|u%]WS1v!~R0w!uQ$2Q13Q14g00_GS1xf0!zq%6Q!s2%g00`kS1y!zK'!|D&zQ!zK%{!#3v$|!sq2aHS1}!sq-!s2$Q!sT'~!sT2blS20!sT'3Q!s2%!t?$9!s%-!tH%2!s'$2O1S23O1S24O2!#3t%?Q1@g00dSS25!sg+:O1O3!uw%f:S26!tH/Q1A!tq-!s2$Q1=O2S27O2S28!tq/fTS29!sT%S2:Q16Q!s5%Q1yQ1z!tz-VO1S2;O1S2<O1S2!su$>!yE%!tt+!t;+!s\$23!uO%?!tw$!sH&!uz'4O3!tl$4!t>&!sp%S2@!su%2:!sY$M!s{$@!se'fg00h9S2AO1Q1gQ1JQ2AQ1hQ1Jg00i\!~-'@g00j:S2BO4S2Cg00jS!~I-@Q2Bg00k4O6S2DQ2AO4S2EQ1l!sv$CQ!s:+Ff5g00kRS2G!~]02Ag00m7S2H!{L%!z5&2I!{U$2S2JO3S2K!wX/f0O2S2LQ13f0Q20f1!ug%!t[$L!#4~$nZS2Mg00o:S2NQ1xf3O1f1O2g00o[S2OO3S2PQ13f2f3O2S2Q!#6b$!#6h&51i!}E$5!#49$62ai!}t$6!we&!~e/?Q!#68%Q!#63&Q1kQ1mQ!#5P'5O3Q!#5K/pO3S2R!sd%g010;S2Sg011_S2T!|\%13BS2UO3S2V!zG-T!sw,S2WO2S2X!{:-14fS2YQ2WQ1YO2!y'$S2ZQ13g015FS2[f1Q1R!vO&!{]+2S2\O2g017:S2]g018bS2^!y[$1S2_!#4s&!#4u+!t^%g01:DS2`Q1[!|+'!zS+Y!s;&Q2`!tV&!zC$7!za$[!tL%!{v$24O2S2aO2!w>%!sL'!x5$!we$Q1ZQ2`g01;eS2bQ1Af4O!x\$Q1[!s1$2!w~/!wy%!sr&!t=&Z!t@'2\O2!}=-!#=s$9!#4[,2cO1S2dO1S2eO1S2fO2S2g!t0'!u~,!s$3i272mrpB2127!u{$!#6//Q1x!#=x'S2h!#60$!#7}'!#5@$2i!sX1}!#>R,6!s5,!sU+j!sU020!t/-k!#5p$!sX'!w#%lO2S2m!wg-5!sx+!#5R&S2n!wD$!#5P2!tX1!s5'!#5V%oO2S2p!tX-9!tX-q!#5T$!tX+>!u2%rO2S2s!tZ,!sz,2?O3S2t!tu-!u=+!#56/!t2+O2S2uO2S2vO2S2!w<$2q!se$!#5?,!#3@'!#36+!sg-!#39'Q2MQ2N!wa,f1O2Q!#3,$xQ!~|1!~w'S2y!{{&!~t6!~<%!}s%!}[%!}@$Q2!#Cv$!}>%!wL32S2zO2S2{Q2_O2S2|O!}18Q!}+$!w1-}!vR-Y!sA,!}5,S2~!tQ$o!}8%!sF+aO2S3!uM&S31!sJ'!}6%x!}6+Q!}1$!t?'1S3!vX$!tP,!}:;S33!tB'Z!tE/zO2S34Q2gO2S3!sR+6O2S37O2S38O2S39O2S3:!|{3!#BiO!#Am%7O2!#BqBf0!}m&!}A%!|p%!|A%!|#&!yu:!#8L$!#<102EQ2Ff8Q!#;/-2JO3Q!yG?!#9=E8!#9=5Q!y|+!#8q18O3S3;!#7=13;!#8i+Q!yu6!w67!v2o9!v2t9!v2O9O3S3<!v23<!v2Q!z@W;!z@H!w-m<!w-t<!w-O<O3S3=!w-3=!w-S!v&i=!v&t=!v&O=O3S3>!v&3>!v&O!z0W?!z0I!v~f@!v~t@!v~O@O3S3?!v~3?!v~Q!uzcA!uztA!uzOAO3S3@!uz3@!uzM!yxWC!yxI!vv`D!vvtD!vvODO3S3A!vv3A!vvO!ur]E!urtE!urOEO3S3B!ur3B!urK!yhWG!yhI!vnZH!vntH!vnOHO3S3C!vn3C!vnM!ujWI!ujtI!ujOIO3S3D!uj3D!ujI!yXWK!yXI!vfTL!vftL!vfOLO3S3E!vf3E!vfK!ubQM!ubtM!ubOMO3S3F!ub3F!ubG!yHWO!yHI!v^NP!v^tP!v^OPO3S3G!v^3G!v^I!uZKQ!uZtQ!uZOQO3S3H!uZ3H!uZE!y8WS!y8H!vVIS!vVC!slHT!sl?!wBVU!wBOUO3S3I!wB3I!wByW!wBE!#\+$f0!vTDV!vT9!s[AW!s[01d!s@$HQ2If!#pq$!vF$!vC'f1O2S3JQ13f1!#bE72x!#n0$4O!#^q5!|EXY!x%OYO3S3K!x%3K!x%y[!x%O!wF<Y!wF<3!wF64O2S3LQ13f4!wF@7!wF>!sr'5O2S3MQ13f5!sr@8!sr7!x8V]!x8O]O3S3N!x83N!x8y_!x8O!v]'7O2S3OQ13f7!v]@;!v]j`!v]O`O3S3P!v]3P!v]G!tgTa!tgOaO3S3Q!tg3Q!tgC!xDWcO!#:uJ!ucNc!ucOcO3S3R!uc3R!ucA!t_Rd!t_OdO3S3S!t_3S!t_>!wBZg!|`O!uaKf!uaOfO3S3T!ua3T!ua8!tNJg!tN3dQ1N!#;Y$U!tX%1?Q2SQ2T!#|}$UO3S3!tj7gO3S3W!tj3!$$c,Q13Q2{Q2]Q2^f!$?w$3X!t|+!wYYkO!#:MR!v'@i!v'83!#:P'!v$'4!v$&!u}6jO3S3Y!u}3Y!u}:!$%M%!wx0!t1%5!t1=kO3S3Z!t13Z!t1:5!t1,!w'Zo!w'Q!u6%7!u6=nO3S3[!u63[!u6:8!u6-!sr5oO3S3\!sr3\!sr:9!sr'!v$Zs!v$O!tw1q!$E<$!tt-!sA+rO3!t~:<!t~+!s_8s!s_<=!$0=%!u]Yw!x_Q!td2u!td<@!td-2Q2}Q39!tmW{O!#USG!t,%2Q2~Q38!t6Vp+01@!t9I!t0%2Q31Q37!t9ZD!t9H!t0&2Q33Q36!t9ZH!t9I3Q36g01=L!$RT%!$05+!$N@$2K0p,3LBKO5Q!$0Y4!$M#$!$0[$3]fZ!sZ+f0!y,$p,1kfcO2g01?AS3^!yW+p+01K!yZ$!#f%$!|V%YO2S3_!s4&!z,-p+01LO3S3`!sJ$!zX'Q3^!$-9,!sd%a!sr'!$N;,!sy0!sV2bO2S3c!#Ff-S3dg01@2S3eQ!$Fc&3f!$4Q%1zO2S3g!t3'bO2!s?'{!td'S3h!s/'i!sN'!s\$jg01@ZS3kg01A6S3l!t,%f1O3pB0000i282Ha!wd$8S3mQ3jQ3k!si'{O2S3n!#HY,8S3oQ!tr$!$QM%3pQ!th'!s8'q!tl'y!sM-rO2S3s!tr't!s/'u!t>&!tf$!x#$!tg+!ta'v!ta0!so%w!ta1xf1Q1sg01AZS3yg01B@!ux'O2Q3geS3zO1S3{Q3tf4Q!s3%|Q3hp-0p-!#V%$!s%&g01BaS3}g01CAS3~g01CmS40g01DYS41!sI%EBS42!s1&kS43Q!s%'g01FJS44O1O1S45O1S46O1S47O2S48Q!sf$Q!sa$Q45O2S49!s:13Q!sb$2S4:!s9'4O2S4;O3O3O!t,$iS4<!{C$GUS4=Q3~O1!s?$H5S4>!s5$g01HUS4?!se$?!tu%I3S4@Q1@O1f4Q!sA2QS4AQ1@f!t8$Bf2Q!sP&O4S4Cf4!s5,O4f1!sc/Q!sy-!sh$3O2S4DO4!s[/S4EO4g01IoS4F!s:$g01JMS4Gg01K1S4H!s;'K\S4Ig01L;S4JQ4Jg01L[S4Kg01M;S4LQ!sQ&Q4IQ!sG$Q!sB%_S4M!uA%NJS4N!x7$:O2S4Og01NmS4PQ!s<&9Q1;!v}%Q!tb$OTS4RO7S4SQ1IQ4JO1Q4G!t57Q!tL9Q!tG'P4S4T!t1$YO2S4UQ!tB,8Q2!tB$O4Q!t:%V!t:Bg01PWS4W!sB:Q;S4X!sB7f6O6S4Y!ty@Q4Q!ti,2dO2S4Z!tg&O7!uzD!ta8Q!t\:7O6S4[!t\BZ!t\$!vX$2!z=$\!t\6!sh@Og01Q_S4]!sm&1b!w1-^O8!s$%g01RF!sm,KO2S4_g01Rhf0f2Q1sQ2MQ2OO!#GN$Mg01SZf0f2!#9^%dg01TF!t,$4f1O3O4S4`i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#;]$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__p!s^%@i2A4__p!s^%A!#4n4Q13!u-%S4!#:4$Y!~5%bQ12f6Q13f4!#^i$S4cQ12f8!#^\%!$Wv%6f!#9W$!#Yz1!#Z-0<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q!$JU$14fmO!$C_,fm!#[A+p,1kf9fHfep+01AO:i2B7__arith!vN$Bi2C7__sat52!s7$Ci2D!s7&0!s7$Di2E!s7%49!s7$E!s='F!sN&1!s7$F!se'G!s=&3!s7$Gi2H!s7&4!s7$HQ1cg01TeS4dQ3sQ13Q3r!$N,/4e!#;B+Q3^Q3`Q1YfIO3S4fQ!#?&:MO3S4g!#?&/S4hQ3aQ3dQ3fQ3iQ3mQ3oQ3pQ3uQ3vQ3xQ3{Q3tQ3|Q3hQ!#83%Q!#8+%!#6X&Q!#6L%!|-B!{{%!xr$iQ!|4,zO2S4j!|7&Q4_Q4`!{-%!zz%!zq%Q3gf!w2%B!vb%!w#%!w3/!w$/!vu%!vj&4fQ!u\P1@!u_5AQ1@f!w?$k!ud,!#7FTQ4iQ4PQ4O!~v+l!#3c+lO8!uu;!}`%S4mQ!#c&$3J!{k/S4n!$mH&2K0O!zc%BS4o!vISO4g01U@!#G252AVO3Q1!#rc,2L!#HD&@g01W!$UR,g01WT!zl-!vU$p!#Bc$f0O2S4q!#Fr$4q!{:/!~i%ri2I1k!uf$IS4sO!#t$&4sQ4e!#pZ$4rQ12Q3J!tN+Q!t++!t9$t!t+&t!t+1!sf&!~k$3O2S4u!sg6!z\$v!sg&v!sg2!sU55O2S4w!sU&w!sU/!t<&!sU17!#Y\$3!s5&8O2!sY/g01X1S4x!sY'@!se%f0!sU&:O2S4yO3i2J1z!v@$Jf1Q3r!#Kg%6!t<&3r!sV&9O2O3g01XMS4z!s{$yQ!#7=%!tE/!sp-f0O6i2K2E'!x~$Ki2L3LE'!sH$L!s+$Kf1f0O2n20010!s#$12!s/&i2M1H!sK$Mi2N2_!s2%N!sW=!sR'O2k!t1%O!sR%i2P1x!sW112P!t0$Q1e!th$QO4!xr$sQ4eO2Q3^Q4gQ1YfJO3!#5T;N!#Tb%!#MU+!~pK!#:w23}Q3~Q40!#GW06O2S4{!s:'9Q4;O3S4|O3Q4<O2!#3Y&O3!#3[+!#F=-!s+%D!#F,-!#GE0Q4B!#FJ0}!s51~!#G9$AQ1@f2O2S50O4!#4YCV!#EC^!#A$$XkS51!#E8&WO2S5!#A'&!#CKZ!#DfA52!#93,=O2S53!#6L&54!tDF!#7EE!#Hq'!$]Q$55!t/+6!#D:JQ4]Q!tg-7!#D,&!#80@!#Bb$!#BZ$!#BR$!#BJ$!#B94Q1Yf3O2S58!#3+%1f3O3!#B9%6f4!v9&9O2Q3LQ59!#A}Xf0Q15!#Am+p!%'b%k!$^r+fJp+01[p+01_!#9u$!uM%!#==T2of:f0O1Q30Q26Q2sQ2v!#[CYR!#[CEsQ!$f&$2pQ2r!t6ZT!t6ES5:f0!t3%g01YR!$ze4p,1gp+01Up,1k!s|$!vf$g01[JS5;Q3]!#\h,}Q1B!${7+!$sW%5<!#\y/f;O3O:Q5<Q1uQ1QQ2[!#>\$O2g01[dS5=O!%+~$QQ1RQ2[f!sc'!$me$O2Q!sH+2g01]CS5>!#6E$O2S5?Q2A!u~$!$%M+!s:%!$%M$1Q2G!$}$-!$%R&f0O2S5@O3S5!se%U!#nQ+2O3S5B!s6+!yg$O3S5CO3S5DQ26!{V$R!#eU+3O3S5EQ17!#R/%S5Ff5O2!#J_$5E!#82+!s+%i2R2gh!{8$Ri2S2b'!s2$Sg01]cS5Gg01_RQ5Gf0!w\$O3S5H!tr2g01_i!v<$3S5I!ty0ZO3S5J!#AT%!#xOLp+01\O3S5KQ1o!vP/S5L!#uz&!up'g01a[S5Mf3O1g01c!s/$O2S5N!v5$Sf0O1f5!#@2$3!s9-4O2Q!s\%!z[3!v;/T3blk!v0$TO2i2U2hi!}I$Ui2V2l!#Ds$V!s+$7Q12!x\&!x4+!x#2YO3!u/+5F!z=%Q5<!#_c%5O!yr$S5P!ty&!zA$5OQ1[Q5<!z:+S5Q!x5&S5R!#4\3R!x+%Q5GQ!wn+!wZ2X!tT$!wWI5JQ!w83!vv/Q5P!vw4Q5Q!vx0S5S!v{9!vt%!#3dYY!#4tE0!wU,5DQ!vKM5C!zoX]O3S5T!vN-!uoB4x!uH$G!#hC'FQ!#3GF!#z<+!#38$U!z&9^!z&4!%:n%T!}k+e?S5VQ5?Q5?g01eZQ5?O1S5Wg01f6S5X!sO+fVQ14O4S5Yf4O5O3!$sh%\O2S5Z!zS$!zp0Z!#k$/5=O2!#3~5!wG/i2W1o!vH$Wf1!xR,ZO2!xY%6!x7'!ub-5T!uU@Q!uP'Q5WQ5Y!s{,^O2!u93[!u95[!u9Sg01g4!#:^<[!#:^&ZQ!#oP1[!#oP$X!#Hk=\!#HkEe!%&6'5\!#lY'!s7$!$|/&!%&M'S5]!s/'^!#lF-Q24!#lE35_!#lE/2aO2S5`!uu-8S5a!tL'=O2S5b!tL-=!tL,>!tL,!#p`%S5d!tL1=!tL5e!tL1>O2S5f!tL1g!#K_85cf7!#mX$5hQ5]f:!s3&i!#KyE8Q4|O3S5j!#Kc1S5k!#Kf8!#K/$f2Q!#K/&E!#J}E!#iBDV!#JCy!#h'-!%/-&2S5l!#fR'S5m!tID!#Z:,!tT:l!#I}DPg01hfS5n!}h$l!#L#&!%%N'5oO3S5p!tg+!#JGp4aQ4bQ4cQ!#X<$!$Dq&1Rf5!tR/q!~V6!~b1!#JA?3Q14p!#}v&!#JK'+01D!#e=1Of^f{!#JE/i2X!#d%%6!s7$X!#J+$!#J>,!#J\Gi2Y!sm&5!s7$Y!ss%i2Z!s=&7!s7$Zi2[!s7&8!s7$[O9!%9_$iIS5rg01joS5sg01lUS5tp,2stQ5CO2!#@W%1C!#@W&u!#6O%g01n<S5vQ14!#U3$!#;841?Q5rQ5sQ!sw+T!sw%!#7u?f0!#7j'S5w!%,=$!%PJ$5x!tS'yO2S5z!#8%&!tS+!#9]%0!#8`+\O2S5{!#72$6!t_6K!t_FQ5{!#9L+5y!#9&%!tF/!us83Q1RQ5wQ34O2!$/J%g!#aK$!tu&U!tu,]O2S5|!u#%!#Ik'!t_>|!t_,!t,-f!t,%g01obS5}!#BYV`!#BYBp+01^Q5}!sz-!%T0,p+01_!%T3-!sG$!$Tt$3!w/-RQ!%Sy$!#;Q/`O3S5~O2!$3#%\O2S60Q!%S'660!%S'7Q!%Ru&!}W$0!u[<_O2S61Q61O3S6!#D0J_O!$>=/S63Q1pO3!vD1fgg020<!sy$uQ1B!v8,O2S64g022M!u:$!%>,'3rO2!s2%2S65O3Q4d!vp6h!vpIiO1Q!v`36!v`96!v`8S67!vc2S68!vf,!vK163!vq$NfhO2O3S69O2S6:O2S6;O2fGfA!#k`'fEO4!t}$ZQ1YQ!%8y2!|L$!%>4-!#[-%!sS$2b!%MQ%6<!%9U0012J!%^s&+01e!|F&!s[&!s>$!s^%=!s^/fHfCO1Q35g0245!w,1bfk!w,'Q4zQ1uQ65!x5$!yT%G!%Mm$!y['cO2S6>O3i2\1m!t]$\p+01a!sU+Q65!sV/bO2S6?O3eQ64f3O6fg!z7JbO3S6@!z:$3st2!$ER,kO2S6AO3efcQ!$B:'k!$HW&6Be!#Ef2!sq$CQ1Yf_O3S6D!#El;cO3S6E!#v/06F!#Er<fO2S6G!#DL,f!#DL+!%GU'S6H!s/'I!#DL0f!#DL36J!#DL0!|N$K!#DL/6LQ5\Q5^Q5_Q5aQ5bQ5dQ5eQ!#Dd<Q5hQ5]Q5iQ6Hf=!#Dc$6MQ3hQ4mQ4nf0!uz/24O3S6NfqO!#s]%!#;}$!#=B^!#=7-!#=+$!sz%i2]!#=2%!#>Z$]i2^!s7%6!#xI$^!u}&6CO2eQ6DQ!wR86GQ6IQ6JQ!v8aQ!v1%1!#x[5!#xQD!#hI\U!#j[3lO8!#klaQ51Q4i!#hZ&6O!su+6O!#E@DQ1@Q3_!#yh'!}d$@f!%K?&!s3$!$FE$!#Da4f0Q2YQ6!$`K$S6PfAfmO!$%%$!y]~!s+$]!s+$^!to%!tT$!%#v,e!#5-02Q3q!$BK%!%[|%!#:h'\!y|~!y|-!#I+2!#NC:~!$:p/6Q!#NF%S6R!#NIe!yZ@!$8U-XO2S6S!ye+T!t$C!#N$~!#N$/Q!#OF'S6U!#M`~!#M`+f5O2S6V!#MSfNO!#MS1N!#MS1Yfhp+01F!#pu4!|V~!|V%S6W!|63Q65O1S6XO2O2!#=c&!|f16!%eZ'b!|]~!|]=!#7^U!$>UO!ug$!zSE!$>G7^!zUH!zC+2f1!%ZA%!$:|'1!$:|0!y{'@!$:R$!yP,+01a!#6s~!#6s66Q6X!tm$!y/9!#O>&!#B9%S6Y!%bk%!yC$R!%n}-:O!$]n&!#OB$l!#PI,\!#>A~!#>A0!~d,!yj3!#7?$Cf1Q4D!#^PE!$$g?n!s+,4OQ4UO3g025eS6Z!s?$l!sH'5Q5o!$M\$!#7<,VO2S6[!#5V'\!#={+\!#5YT!uj0!wv'f0!#<1%Zf1Q1Rf2!wh1f3O!#p4'Rf1!sR+2Q1Rf3!#\\,6]!sU$4!z|6!#5y/f0!xc&}O1O!%#],!$W',6NfFO!#[8$!{C~!{C1!z|+!#?8$S6^!#Z;%!#5g$_!sB$X!z|8kO1O1S6`!|#>!%m7&!{J~!{J:!#6,U!#>qE!$@8'6a!zP,a!#EKF!v+$f0O2S6b!s3&!yT$c!#E91!$Hc+h!#Kj~!#Kj$!s+$!xy/YQ6_!x=;!#ER&!#50&!#EV&!xH%fR!#Et,_!#Et-!#<;81Q!s%$!sr&^O2p,1nO2!#o\%!#F'~!#F'@!#mq0g026HS6d!xq$8Q4{O3!$[^37O1S6eO2S6f!sB&!sV$g027!#XD$YO2!s`&|!#5>&!$;IED!#GD0g!$[$+!s;%f4Q4}O4!#7La!#73$4O!#7O&!$8:&2!#Y^%h!#7C%Q4]g027ZS6i!sN$jg028=S6jQ2eO1O3S6k!$;-I!|H-!#@FQ!#P~D6h!tS'4Y!$;Bg!#HQ,l!suf!#:p,!#Jd,!s^>g028[S6!wb$6!#<9'!#q&$^O2S6oO3Q5l!wf$Q!wa'Q6j!&+s$!$<_&!#JY&!$<^k6Q1Zf0Q6]O2Q2gO2Q6cQ12Q3Mf6!$<P$13Q14f6O2S6p!~L+f5!#c<$6!~E+!#K';!#K1F2l!#Jp0p,1n!#6=,B!#J~$ap,2N0!#K'$!uc%!#Df~!#Df1!#5;$6_!#572!#5k&!tj$!#MJ%!sD$e!#E14!uM%!x[$q!#<<~!#<<?!s%+!#Tz3!#4G8B!#4GjU!$dA&1O2S6rO3S6s!}O0!#U_e!sri!#Fh'6oO3S6t!~N$s!#5kJ!~mIQ!s}%!#~7+!~5Z!xA01!#k#%f3O2S6uf1!#Fw%Yf2O2S6v!zE%f!#mf$!sQ&!$<L$3M!sB&4!~7%5!#V7Tf0!#lF+p,1k!$H+-1nfCfhp,4NFI!$D4$O!#{,$!#AH~!#AH16q!#AH<!$7bH!#lM'5@O3S6wQ!$7c7fO3S6x!$57?p+01gO3S6y!#KS&!&52%!#|-$O2S6z!#rR%!w]$!#rq$z!&5W'!x-%!$5'@!#CR%7!u>&!t|;eO3S6{!t|D!uK$|!t|+6_!#~$%6}O2S6~!t{5~!w3$!twG!#Ey:!#~H+3st2!u'0cO3S70O!#~Y&!#TU-!v`+71!tc'!$#e0\f5!t+66@!st,^Q!uL$72!sg4!ty9!&3U$!#~R'Z!#J/&73!#8v%1^O2S74Q1[f2!x,%6g029>S75!sX'[f3!$LY'!sh%!u:$6O!#xz&!&QX1!s%8aO1!s$9S7!%MU1i2_3off!wG$_!#9x%!u>+7!%&D1!#tR0eO3S78Q1Yfb!$;=1!y6&O!$;0<!#:k~!#:k150!#:k33Q4BO4S79!#X]m!#:z'55O3S7:Q6rO3Q6o!#XP%!#Ps'7;!#Gse!#ElEr!t?+<!t?Dl!#:GH!u_0O!#Ey$7:O3S7=Q4]!s?-pO3S7>!#:nr!|c$76!#Zc$!$%`&6cQ3MQ3LQ16!|P%!#ig%7?!|L&6!#4=$Zf4Q!$8RXf0p,1nfD!#:h0fBfk!#E\,!#:b~!#:b5!ub%\Q!~u%!&<M-1Rp!&[\&!#]a$7@O2S7AO2g029[S7BQ7@Q2z!sY-3^!}g%fcO3S7C!~$1y!$#A07D!#[-~!#[-\!|B/!$skD7E!{/$b!$sk27F!#ZK/l!#ZK~!#ZK57CQ!v~~!v~&!#wo=!#wJf!#vjr!#HlG5!#6d%!$E:+!#vV|!#GB&!|o,GQ5qO!#v\eRO!#v\1R!#v\1]flp+01J!#v\~!#v\9O5Q13Q7AQ34O2g02:I!#40%!#6c$!#rQ%YQ77Q3^!#3<$fdO3S7H!$4$;h!$Rn1S7I!#3b~M!%'dd!%'Y$!$-}'!%'N:!%B/%YO2S7J!%'Y/!#3I~!#3I%HQ!ve~!ve'!#=0/!$x{:3Q6eO1S7KO2S7L!#dt&fQ5j!#d]K!#C;/5!$xH%5O2S7MO4!#dy-f1Q!#CSc7>Q4P!#dj9<O2!#db%S7N!#UUI!#CoD!t]ANQ4]Q!#eXm!#D6l!#Cu/U!#cA%77O2!#b{5!#7&Ti2`4__x5!s4$`Q!z&213!#c,$!#wf$!#to+!s<%7G!#Q3'!#uW$uf4!#D\&!#N,$!#x='6!sd02gO2Q58Q3OQ!#cc%RQ1Zf6f7O2S7O!#5=%8!t8&!#5@$!#D{A!#8PH`f0!#84/nfF!#E?3DfGfm!#EC,;!v_$!#8H~!#8H/i2a2H!#4u$a!s+$Mi2b2OF!wg$bi2c2O!$CS$c!s+$_Q!#PN-!#UR$6Q!#R?$6}Q!#R$+7!%wp6_!#tV;fQ5>Q1JQ1@O2S7PO1S7Q!#Z<%7P!&nx$!&n1%7PO4S7R!&nE/!s:%SQ!$j-&Q70Q71O4g02;5S7T!$HA07P!sO$JQ1@!''-$1kO4O2S7U!#V:&g02<Y!$gP<bp!$gP%aQ6WO9Q1?Q!t|/7RQ!tZ/6@Q5OO4Q7T!$u|/7VO6Q7U!$Yi;!sx>!#Xr-dO!$WG&1\O2O4Q!s~+!uA$Wf0Q6>!u'$!$Y/$!s}>70Q1!$WV?6>!$k]0!t</f0i2d2S!z@%d!s+%!v7E7!sj$!wf/7U!#Yv+p+01[Q1v!$T,-!#k61|!ww%!#yp~!#yp/!$hfA6fQ!%5HD!$A-$!$0|F!#H29!%1;JiQ4]!#hI-!#:QC!%4?Yl!#XS/!#:mET!tX[!%Q{BO!#vT21aO1O3S7W!#Y#'X!tnE!w#/!#zx\!#L-'lO3S7Y!#E/'!#<k?YQ4]Q!t|+!#xWeB!%QS;Q14!#b\$Z!#FS$f!#`a+12f5!&+3$1O2S7[!#<d%Y!%,{$2f8Q16f3!&tc%Q6!&s-,1Qf5f6O2S7\!#8i%\!sM&!#<5]!%R+,hQ3s!#n0/k!%P$/f5fW!#y<$i!#<<~!#<<9!u}-x!$6L$7]!u|&]!u|&!#;G8~!#4t~!#4t2!zU$!$E1klQ7XO7S7^!|A+7^!$5tG!%MX$6f0!y]'!%LB%6f1!yH3!$5~%}!#SD,e!#Z\~!#Z\5!xH,}!xH&!#A1&_!xH@!s]'!'3W$!sY%!'3c&zO!$TU~!$TU5Q!#:U9g02>US7`!s1%?>!s-&_!#XS'aQ49O3Q4;!#OAO!$5+&3!#O1,!s2-S7b!sA01Q!%I%F!#92E!#8pA51Q5o!#N7I!#8XE!$U/E]Q!%Z~'!#7x&!#7tL!w{,6v!$]S+!':7'!$T|$4u!#78%z!#6i;!#6]1!#d:-!$Rp$!'+h&!#6>$]!#6>$!$zs$!|t~!|t925!|t&c!|t&c!uQ&!|t;!'<@98Q2eO1S7dO1S7eO2S7f!}'F!$j+$7eO2!$j%+!s4$!#[C$7f!#]l+g!#;x%!$i~-7e!$i~2!$i{/!se,!wP$8!~Bo7gf@Q3zO1!#86u!#BXQ2<!$:--7!|Vi!t//7d!t/0!#9kQ!'3{$!#9k-!y1'!#9k/!'3Z'fR!#9h/^!z|-!{x~i2e!$mX%!%j_$ei2f!s7&!t\%f!|B-9!|B&h!|B&h!uI&!|B826Q28Q2@O2!#MX~!#MX?!$W28!#}h$!#8d&!zm]57O7S7i!#K0Y6l!$^t:4O6!{4,g02@=S7j!sj87i!sj;5O6S7k!#8Z$!#8XK!#IB7!#A|,!%@n%2Q7Zf3O!'=G&7ZQ16f2!sE&!$7W5!#8f0!#H9,v!$BN/!%X@,Pp+01a!#8i~!#8i5!&^=%!#Bb$A!{P&l!{P&l!ut-!$QJ$7lQ!'L}06X!$rP%!#7i$hO!%'w%!|'7g02@aS7m!#9C$!%'''!$$1$8!$72-2!$3P-n!%&|27n!$2&,!%-['!$3[4x!#cG%!$40,!wc+W!s2'!}[$7m!up&og02BOS7p!tn3!#q;-dO3S7q!#nk%r!%+w$7s!tt4s!$1~/!tw?{!tw3S7t!tz/!%+16!%Tr%=!tE&!$^;-<!#<z'!%+1-hO6!s[+!$>f$!s^3!xZ%3^Q!uS$fa!$3g1!wi&O!$3gkg02BnS7u!$&h-!xr$!'Ye$@Q1Y!ys$O1S7!#C&%!$';/!#g{&5!sg2O2Q3bO2!x^'g02COS7w!sL0Q1sQ3yg02D6O2Q7JeS7x!{>%3cQ16Q3b!sq&g02D\S7yg02E8S7z!t:2S7{eQ7{Q7u!%%T/3!#wN%Q!u/+6N!u$0!${D%O2Q6P!ty,Q7w!s@%Q!t\'!wD%6P!ws%6P!s\'7yQ7z!tA05!tA&S7|eQ7|f0Q3kQ3jf8f0f!$LW&!#B/$w!yl$0f9!#@a%tf3!sR&=!sR35!$:C$0f>!sR%5cf6!sR&B!sR4`!sR&C!sR&]f9!sR&G!sR36K!sR&H!sR%6Hf<!sR&L!t~4!'`D$0fM!#Ba&!#Yn2!$kD9!#4`$bf3Q4k!#M:$!#ur/3Q50!$MtF!#9}9!#`J@3!$8^/!sSA6S!#ry0!#v=$;O2S7}O3S7~!#a8K!#^C@~!tb$S!#NbI!#=X97k!uCBr!%na/!t6/Y!#_XW!#_R9!#5V'!#UT$f!$C?&!'V5%Q13Q73!$:U$2f5!#O,%!#=C$7!#O/F!#=M0g02F`S8!%nu5!$N4+fRfUp+02O!$:75Zi2g2z!&1n$g!#=%,Y!s8-!#=G$G!s8-!#=e$F!s8-!#>7-gQ80ei2h2H!&1T$hi2i2H!$wy$ii2j2H!#FJ$ji2k2H!#Fg$k!s+$!#t@%!sr-!#Gtal4AZ__!s4$l!}q&lQ7oQ!#<3-7r!$IO$81!#;p281!$Kt+!#53$t!#=@4!#?7&ONi2m3S2!#vZ$mi2n1U!s1$n!s+%Q4dQ68Q6;!zK$7Q!%Hw/!%I$1M!ye'!%FB'GQ!'v}%f3O2S82O!'lw&2O2S83!#A0+!%fr9B!&]Z/3UO3S8!&#9$V!#E'&!#Dp$!&Nr+Q82O!v1%2O!%5Q$!%qJ'!s@0!{0$!vm'Sf1!%ka$Q16f!$L5$!%Ih$3XO2S8!%kz%!$Ox,!sE&2[Q82!|2%S86Q5=!#F:$!sl&!wT%6Q1[!tI$!%NI'!s$1!xM$5!s-&!%g[,i2o1g!s3$op,1gQ!%M95!w75HQ!vt'!vFD1CO1S87!vI9!sC%8!vL-S89!vO4!%`b$f4Q!v@@1Cf0O2S8:O2S8;!%mP$8<!sc,!vF&;Q5x!vA&S8=!vDI!#z|$!%OF+!v/76>!y}C70!y}4!vZ3!us6!yX$6f3!us18<!s?-!u<Bfj!u1$!u$5?!u$C!%H0%!u$'6A!sW%6B!u$<kO1f2!#8%'R!s9&Q6`!tg%S8>!x+3kO1Q!wz%?!{?%!se,!ww%?!ww,!u^9p,1kQ4d!uO,!%J}'aO2S8@!u\C!$##-!&tt3dQ1NfjO2O3S8A!sn&!%Jr$j!%Jr&8!v,$3qQ!{c287p!&Zp,8C!s@-8!s@0DO2S8E!vf0j!'e0%!#lo$R!s9&!%#_%j!%/]$!vo%F!vo3jO1Q5uO2S8G!vo%!sn,!vo%G!vo3S8HO2S8IO2S8JO2S8K!%nF$`Q4dQ8AQ8Kff!s1$BQ8JfbQ4dQ3qQ8Ip,2K0!s?$EQ8HQ5;Q8CQ8DfGO3Q4zQ1FQ8@!wY$2Q!xf95zO2S8L!xf9L!tu3!x\$W!#?2+12Q7[!#:E$f3!u\%R!#wK$O!#bp&8!$ex&!%UB%R!&8b$O2Q13f3!#8m$N!#I;%8N!sR&4!tY%R!sG%!sr'g02G=f2!sg$3f1!&9H/!s-%0i2p1p!tt$!s+%\i2q1n!s1$q!u,,8MpB1!sI$112\!s+$qf0!$DO&!#Km'!'#3,S8O!s?-7B!#hp$!%/g6!#]L9!#]@[3hQ7EQ!$OR1!#st0!#X5qS8P!u=w!$O1~!$O1t6UO!$NT{6V!#Gn7!#Gt<!$N=5KO!$N=1K!$N=1V!&R]$C!$N=4!yErO5O!#Gm$!~G&!|U$!#Z^-RQ!|K/O!#Uq$Gd!#J,-1kQ!z3yQ!&MJ%!ujs!%am$4Q1\!#[?$6EQ1Yf`!#[?2q!#[?B!uQ_!yu/!s%+!$LL:43Q7KO1S8Q!w[$!sD%7L!%2/%!#|3$!sb88Q!sU+!%2|'4{Q!&g]&!#|m1!#|o:Bf2!$M#%6O2!&fj,7M!#V\37!sO&7O2O4!$}[c!$4j%!#Uy$!$}^$cO2S8RQ7}O3S8!#U'K!#W[?n!vH$SQ8R!$Zy%!$hJ,8R!tG'2O2S8TO3!sM$!#VK`!#VH@!$lW,!%FB16[O3Q4UO3Q8SO3S8U!$lb'!%#i+!$;bC]!t008U!um%6o!#v\7!wzWUQ4PQ8R!wam!wV&[!uq$S8V!wa,!u:&T!%I8/!&J>'!#9kCm!u_a!z[$7}!t<4W!xzO6U!wyG!$b]+5!wn/!yvc!$Vz'8V!yi$O3S8W!ykfW!yk6!$TX0!#=0Y`i2r4__x6!s4$ri2s4__x7!s4$sQ!#6R7!#7v$7?O!#o='Z!$>S$!#UX$!s6&7!s6%O!#R{1R!#Fz$!sP$YO2Q7OO2S8X!$U<$!#PO'!#H?%Xf6O!#oX-3Q1Y!++B$!#p]%f7!#rL&f8Q1Rf:!%OY16!sR&4!&\z$!s0$!+&8&2Q13f7!s?%6!se%7f9!t9'!u&,f7!t:&:!t:+;f<!sN%S8Y!u0%!sl,!u0%Y!t5%!u0&O!$ViJ!#A&B!#j8$r!s+$s!$V{1!$Vu,!#l>/2O3!#Nd%{O1O1fBQ1Sf{O1f?f@fAfffDfo!#AL$>!yF$!#ALw!s+$!#ae%Q12Q!#P381!#uy3aO3S8!':u%5y!w9%[!$[Y-!#PS+[!#N\$!w:,e!t7C8Z!&+[+O2S8\!#QT8\!#O]2e!u8K!$Sg28@!&,x0O2S8]!tC9]!tC6G!#F^,`O6Q8He!#>Q$!s$/!}p$8!s+$0Q4dQ1cQ6:fCQ4dQ62Q69Q1sQ1FQ61O2fd!s['i2t2E!#MZ$t!s6%u4SPAN!s8$ui2v2K!#FS$v!s+%i2w5NOGRP!s5$w!t<$N!s+$w!&d>&11100001!&do-x2F!yD%xi2y3MP!&eJ$yi2z3GS!#|2$z!&d~11!&d~2f0O1Q2vQ12Q2tQ2uQ!&W#$!s1$!%-b1UO3Q1YfR!&Bv=VO3!#EjN!#E^8]Q5h!#O82!#Dk2{Q7`Q1@Q7aQ4:!$jbP50!$A~17b!$BH0!#D@B54!#=,C!&dW`52Q51!'#C&?O!&dOJ!$i%,7k!#:dY!#Ph1!|P$=!$g5$!$B'$3!$,?$4u!#qe9!#6q<@f0!&R8P6>!&R-B!#7I-A!#QU-CfUf=!%,d/i2{!$8X%!u}%{i2|!s7&!&>&$|i2}!s7&!%b@$}i2~!s7&!}c%~!s=&30!s=&6pB213!#oX$|i31!s=&!t@$3!#r7${i32!s=%7!sN$32i33!s7&!sH$3!$bW$Ni343E6!s3$34!}kG!sD-2!~z$!s'$i353S!tJ%35i365GSC4!t_%6i373P!#sq$37i383K32!s3$8i393KAI!s3$9i3:3TB!sM%:!&W2Y!'yuEe!s/$mi3;3UND!un$;!unC!sL$5!sL+1!sL9i3<4SMO!sz%<!sTE=3S16!sS$=!sSC!s+$ui3>3B!sY&>!u&Ci3?2B!s2$3?!sRE@2Hk!sR$@!sREA2Hr!sR$A!vVG21!uS7!&v$$!sL%!#9a<!t@'B4AVAI!tB$Bi3C2!s2&C!tzED3Hgh!sS$D!t{H6!t{eE3ML!w>%E!xrEF3SC!vk%F!t$EG2FB!sR$G!t#EH2L!vC%H!sREI3FR!tS%I!sSEJ3AV!sS%J!sSEK3MSL!sS$K!sS=i3L2FG!~V$L!s+'012!#4O$!#A?$2!$=z$?!$q81!+jZ&!+jp,!s9%Q!+lj/sQ1f!s=1!#ql'!s;-!su-7p!#4-Q!sh'!&d5A1!$\L$i3M3Heq!ub$M!ub/n10112W!#6Y$12001!'9Q$pB2!v$$212W!sV%i3N3GSC!vy$N!{mEO4!#75$013O!sT?2120i3P2FA!tk$Pi3Q<CEIL_RANGE!$'Y$3Qo").
Qed.
End FASTFACTS.
End WithCeiling0.
