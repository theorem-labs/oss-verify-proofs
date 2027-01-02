(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.MallocRep. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Malloc_fp () := KReplay.lz_vm "#$8zC:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW6M!s>$=!s,%Facts_A9mf_activeC;!tD~c4MM159!s2%Rep>agent_reserved!uh~!uh4;fact!uj'9!tFtSpec!tF&5stripI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z01!s`>t!s`@2!sD=8positive!sKI1!sKG3!ut82eq00I!tu?0!w`~loc;m_sizeclass!t8~loc<get_meta_recC!xy8not!tR~loc4optr!{Q~loc5m_memK!uV19Datatypes6option02!u_~loc4aptr!z0:x00I!tK~oc6region00I!#6G~c!#6B%_fp7CANSEC17slot_ok!#3V=3sub!sC=add!w^~!v9$_baseC!y5;3snd!~m>N!uP?mul!u3~loc:get_strid!#;i~!xH8>free_!xM$addr!|mD1I!sHC0C35stdpp4base6lookupI!s:'gma!s'%00C4!s:%7n!wS%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!xj=fs!#5U~loc9s_!}Q%sK!#:':1!#?g~!#?g28mf_gmeta!tC~!tC4:fact!tE%!#5]~oc4meta00!#D|~!#D|39meta!|6$!y`~loc7m_avail!#4<<pow!tQ~!tQ%free!#7W~loc:m_last_idx!t7~!t7%freeable!#=N8or!#D:~lloc8m_maplen!{~~loc4ghdr!#6~+9decidable;prod_!#6[%!#6t2Z!#6t;>!s]$!#6w3!#7=,Z!sD-!v`~oc8s_groupsK!v`~!v`'!#;&<4bool!#>i=7testbitK!sgA1!xv~loc5rkind!{;~!{;$6r_kindK!uA~!uA+3!w8<6modulo!#Wv~!#Wv3sstart_of!#PP~oc;round_up_pg!#Mq~oc5r_len!#MO~oc4UNIT!#88~oc:size_!#Sx$!#Gm~!#Gm6lowbit_!~^&C4!zm&9micromega9SatDivModCZ_mod_nonneg!s,&!{F<>pow_pos!sN&!#:`74True!#4D=:pow!sf9!#4G+:comparison!#56>!sL%e!#56<list02I!uv5:ZM!s1';!s|%!w]$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!#9k=!sF$!vF76VarMap1t03!sD@1!sD@!wt7!sD,!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKi!#TR-!u|3uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!zRF3Op203K!uOA!t8F!uRG5!sJF3!u$I5!wp<8B!sq&!sH6!{e-CZ!sT$Checker_sound!sXA=!sX0C!zU<4find!#Sp73and01!#P$~!#P$%=F_m!sL&ast;!#8M%pow2!#6;;4land!#O><opp!#f;76eq_ind!sB88!sB%_r!xAI!#W&~!#W&3=mf_free_clearK!#N9:1!#>R~oc2IB!#3Y<prod!#VF~!#VF&3<!s2%Blocks5block!{D+5Lists4List2In!t[~!t[88blk!#W}$!tG~!tG<addr!uh~!uh>iz!#R-'!#c?%;from_!s2%!#b%;2idK!yeA!#tb=1N!}8~!}867mf_hdr0!#9QD3!#QG~oc7cellval!#QI~lloc9cell_read!#kv~!#kv&hadowK!vW~!vW-1!#g~9x01C<!#LY~!#LY49FASTFACTS@!#yo-_st!#vy~!#|@%et!#dM$K!#uW~!#uW>!#C-E5!#<{C!#KC%!sOL7!tCE7!#3}?2!sgE4!#@$<div!sC<Dmul_le_mono!#R1&!#i3<Bdiv_lt_upper_boun!}`~!|O$s_slots!#6u~!#6u2Amf!tC%_complete!xVK4!wm>3Pol!#9S?Z!#IO7!#Is26!wb<=add!x8+r!sM<Amul!#Wb1!#4I69False_ind".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)

Section CANSEC1. Context {rc : runConstT}.
Section ENFRAME.
Variables (st2 : mstate) (m4 : mem) (g b : aptr) (r : region) (k n off : Z).
Let mr := get_meta_rec st2 g.
Let stride := get_stride mr.
Let B := conc st2 b.
Let P0 := B + 16 + stride * k.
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

Lemma conc_b : B = r_base r + snd b.
Proof. unfold B. apply (conc_region' st2 b r Hr). Qed.

Lemma sk_nonneg : 0 <= stride * k.
Proof. apply Z.mul_nonneg_nonneg; lia. Qed.
End ENFRAME.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma actives_length : forall st, length (actives st) = 48%nat.
Proof. intros. unfold actives. rewrite length_map, length_seq. reflexivity. Qed.

Lemma actives_nth : forall st sc, 0 <= sc < 48 -> nth_error (actives st) (Z.to_nat sc) = Some (pw st (active st sc)).
Proof.
  intros st sc Hsc. unfold actives. rewrite nth_error_map, nth_error_seq.
  replace (Z.to_nat sc <? 48)%nat with true by (symmetry; apply Nat.ltb_lt; lia). cbn. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma lowbit_testbit : forall v k, 0 <= k -> lowbit v = 2 ^ k -> Z.testbit v k = true.
Proof.
  intros v k Hk E. unfold lowbit in E.
  assert (T : Z.testbit (Z.land v (- v)) k = true) by (rewrite E; apply Z.pow2_bits_true; lia).
  rewrite Z.land_spec in T. apply andb_prop in T. tauto.
Qed.

Lemma size_class_small : forall sc, 0 <= sc < 10 -> size_class sc = sc + 1.
Proof.
  intros sc H.
  assert (E : sc = 0 \/ sc = 1 \/ sc = 2 \/ sc = 3 \/ sc = 4 \/ sc = 5 \/ sc = 6 \/ sc = 7 \/ sc = 8 \/ sc = 9) by lia.
  destruct E as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]; reflexivity.
Qed.

Lemma size_to_class_small : forall n, 0 <= n -> Z.shiftr (n + 3) 4 < 10 -> size_to_class n = Z.shiftr (n + 3) 4.
Proof.
  intros n Hn Hs. unfold size_to_class, IB. replace (n + 4 - 1) with (n + 3) by lia.
  replace (Z.shiftr (n + 3) 4 <? 10) with true by (symmetry; apply Z.ltb_lt; exact Hs). reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition grp_hdr_cov (st : mstate) (rid : N) (off : Z) : Prop :=
  exists b gh, (s_groups st) !! b = Some gh /\ fst b = rid /\ snd b <= off < snd b + 12.

(* [comment removed for export] *)
Definition unk_agree (st : mstate) (o m1 : mem) : Prop :=
  forall rid r off h, (s_regions st) !! rid = Some r -> r_kind r = RKGroup ->
    0 <= off < round_up_pg (r_len r) ->
    cell_read (get_shadow st rid) off = Unknown h ->
    ~ grp_hdr_cov st rid off ->
    m1 (wa (r_base r + off)) = o (wa (r_base r + off)).

Lemma unk_agree_refl : forall st m, unk_agree st m m.
Proof. intros st m rid r off h _ _ _ _ _. reflexivity. Qed.

(* [comment removed for export] *)
Section SLOT.
Variables (st : mstate) (m1 o : mem) (g b : aptr) (r : region) (idx n : Z).
Let mr := get_meta_rec st g.
Let stride := get_stride mr.
Let B := conc st b.
Let P0 := B + 16 + stride * idx.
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
End SLOT.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition expo_cond (st : mstate) (n : Z) : Prop := MMAP_THRESHOLD <= n \/ s_regions st = ∅.

Record slot_ok (st1 : mstate) (g b : aptr) (r : region) (idx n : Z) : Prop := mkSO {
  so_mem : m_mem (get_meta_rec st1 g) = Some b;
  so_reg : (s_regions st1) !! (fst b) = Some r;
  so_kind : r_kind r = RKGroup;
  so_b0 : 0 <= snd b;
  so_b16 : snd b mod 16 = 0;
  so_idx : 0 <= idx <= m_last_idx (get_meta_rec st1 g);
  so_li : m_last_idx (get_meta_rec st1 g) < 32;
  so_span : snd b + 16 + get_stride (get_meta_rec st1 g) * (m_last_idx (get_meta_rec st1 g) + 1) <= round_up_pg (r_len r);
  so_s16 : 16 <= get_stride (get_meta_rec st1 g);
  so_smod : get_stride (get_meta_rec st1 g) mod 16 = 0;
  so_s31 : get_stride (get_meta_rec st1 g) - 4 - n < 2^31;
  so_n : 0 <= n;
  so_fit : n + 4 <= get_stride (get_meta_rec st1 g);
  (* [comment removed for export] *)
  so_nogrp : forall b' gh, (s_groups st1) !! b' = Some gh -> fst b' = fst b ->
     snd b' + 9 <= snd b + 16 + get_stride (get_meta_rec st1 g) * idx - 4
     \/ snd b + 16 + get_stride (get_meta_rec st1 g) * idx + get_stride (get_meta_rec st1 g) - 4 <= snd b';
  (* [comment removed for export] *)
  so_hdr0 : cell_read (get_shadow st1 (fst b)) (snd b + 16 + get_stride (get_meta_rec st1 g) * idx - 4) = Known 0;
  (* [comment removed for export] *)
  so_q16 : forall off, 0 <= off -> 16 * off + n + 4 <= get_stride (get_meta_rec st1 g) ->
     (get_stride (get_meta_rec st1 g) * idx + 16 * off) / 16 < 65536;
  (* [comment removed for export] *)
  so_slot : (s_slots st1) !! (fst b, snd b + 16 + get_stride (get_meta_rec st1 g) * idx) = Some (g, idx);
  so_mslot : meta_slot st1 g;
  so_avail : 0 <= m_avail (get_meta_rec st1 g) < 2^32;
  so_freed : 0 <= m_freed (get_meta_rec st1 g) < 2^32;
  so_freeable : 0 <= m_freeable (get_meta_rec st1 g) < 2;
  so_maplen : 0 <= m_maplen (get_meta_rec st1 g) < 2^40;
  so_sc : 0 <= m_sizeclass (get_meta_rec st1 g) < 48
          \/ (m_sizeclass (get_meta_rec st1 g) = 63 /\ m_last_idx (get_meta_rec st1 g) = 0 /\ 0 < m_maplen (get_meta_rec st1 g))
}.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition free_slot_addr (st : mstate) (a : Z) : Prop :=
  exists g b r i, m_mem (get_meta_rec st g) = Some b /\ (s_regions st) !! (fst b) = Some r /\ r_kind r = RKGroup /\ 0 <= i /\
    (Z.testbit (m_avail (get_meta_rec st g)) i = true \/ Z.testbit (m_freed (get_meta_rec st g)) i = true) /\
    r_base r <= a < r_base r + round_up_pg (r_len r) /\
    r_base r + sstart_of (get_meta_rec st g) i - IB <= a
      < r_base r + sstart_of (get_meta_rec st g) i + get_stride (get_meta_rec st g) - IB.

(* [comment removed for export] *)
Definition grp_hdr_addr (st : mstate) (a : Z) : Prop :=
  exists b gh r, (s_groups st) !! b = Some gh /\ (s_regions st) !! (fst b) = Some r /\ r_kind r = RKGroup /\
    r_base r <= a < r_base r + round_up_pg (r_len r) /\
    r_base r + snd b <= a < r_base r + snd b + 16.

(* [comment removed for export] *)
Definition new_reg_addr (st st' : mstate) (a : Z) : Prop :=
  exists rid r, (s_regions st') !! rid = Some r /\ (s_regions st) !! rid = None /\
    lr_lo r <= a < r_base r + round_up_pg (r_len r).

(* [comment removed for export] *)
Definition malloc_fp (st st' : mstate) (lo sp : Z) (a : Z) : Prop :=
  alloc_fp (fun k => k <> RKGroup) st' lo sp a \/ new_reg_addr st st' a \/ free_slot_addr st a \/ grp_hdr_addr st a
  \/ fresh_addr st a.

Record mrel (st st' : mstate) : Prop := mkMREL {
  mrel_regions : forall rid r, (s_regions st) !! rid = Some r ->
     exists r', (s_regions st') !! rid = Some r' /\ r_kind r' = r_kind r /\ r_base r' = r_base r /\ r_len r <= r_len r';
  mrel_next : (s_next_rid st <= s_next_rid st')%N;
  mrel_reserved : s_reserved st' = s_reserved st
}.

Lemma mrel_refl st : mrel st st.
Proof. split; [|reflexivity|reflexivity]. intros rid r H. exists r. repeat split; auto. lia. Qed.

Lemma mrel_trans st1 st2 st3 : mrel st1 st2 -> mrel st2 st3 -> mrel st1 st3.
Proof.
  intros [R1 N1 S1] [R2 N2 S2]. split; [| lia | congruence].
  intros rid r H. destruct (R1 rid r H) as (r' & H' & K' & B' & L'). destruct (R2 rid r' H') as (r'' & H'' & K'' & B'' & L'').
  exists r''. repeat split; auto; try congruence. lia.
Qed.

Lemma round_up_pg_eq x : round_up_pg x = x + (- x) mod 4096.
Proof. unfold round_up_pg, PGSZ. change (4096 - 1) with (Z.ones 12). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma round_up_pg_mono x y : x <= y -> round_up_pg x <= round_up_pg y.
Proof. intros H. rewrite !round_up_pg_eq. Z.div_mod_to_equations. lia. Qed.

Lemma malloc_fp_mono st sta stb lo sp a :
  (forall rid r, (s_regions sta) !! rid = Some r ->
     exists r', (s_regions stb) !! rid = Some r' /\ r_kind r' = r_kind r /\ r_base r' = r_base r /\ r_len r <= r_len r') ->
  malloc_fp st sta lo sp a -> malloc_fp st stb lo sp a.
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
Hypothesis MF : MFACTS st LB.
Hypothesis ACT : active st sc = Some g.
Hypothesis AV : 0 < m_avail mr.
Hypothesis K0 : 0 <= k.
Hypothesis LBK : lowbit (m_avail mr) = 2 ^ k.
Hypothesis N0 : 0 <= n.
Hypothesis NFIT : n + 4 <= 16 * size_class sc.

Lemma get_meta_rec_st2 : get_meta_rec st2 g = m_set_avail (m_avail mr - 2 ^ k) mr.
Proof. unfold st2. rewrite get_meta_rec_upd_same. reflexivity. Qed.

Lemma fast_slot_ok : exists b r,
  slot_ok st2 g b r k n
  /\ (forall a, r_base r + snd b + 16 + get_stride mr * k - 4 <= a < r_base r + snd b + 16 + get_stride mr * k + get_stride mr - 4 ->
        free_slot_addr st a)
  /\ k < 32 /\ m_mem mr = Some b /\ (s_regions st) !! (fst b) = Some r.
Proof.
  ltac2:(KReplay.run1z (kr_t_Malloc_fp ()) [] "#+crp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000p,2rcg001fS10p,2stp,2LBp,2MFO5g003bg005ZS11!sD$O1O1f!sO$cp,1gp,3ACTO3g007>S12Q12g007YS13g0085S14!sR$O2S15g008SS16!s8$g008oS17g009MS18Q!s%'g00:2S19g00:WS1:O1O1S1;O1S1<O1!s4%=O2O2S1>!t=%;<S1?g00;VS1@g00<4S1Ag00=^S1B!uJ&1gO2S1CO!u<$cO3S1Dg00?IS1EQ!sc$?bS1Fg00AES1GQ1CO1S1Hg00BiS1Ig00CKS1JO1O3O1S1KO2S1LO2Q12Q1>Q1Lg00DnS1MQ1J!s%$Mg00EHS1NQ1N!ts%FoS1Op,3st2p,1gf!vd$1kp,1nO6S1P!sq$@!s+$3g00HiS1Qg00IFS1RQ!s%$g00IcS1Sf1O1g00KHS1Tg00KeS1UQ1@f2O3O2Q17Q!vk-Q!v^'VO1S1WO1S1XO1S1YO2g00LCS1Zg00L`S1[p,2mrO1p,1kO2S1\O2S1]!su$!sb$^O2f0O2Q16f0Q1Q!ta$]Q!s]+O2Q1^O2O2!t#$NI!w=$f1O2S1_pB1000i201apB1120S1`!u_$6p,1k!u$'!tf$aO1S1bO2S1c!sH$?Q1FQ1G!t3&g00PHS1dQ1J!t%%eO3!x+%PjS1fQ1N!sJ$QLS1gQ1UQ1Ng00Q`S1hQ1Ug00R4S1ig00RMS1jQ1NO4S1kg00RkS1l!sW$iQ!s?+mg00SDS1n!s?$@f1!{L$SaS1o!{p'6Q1dQ1Nf0O2S1pO3S1q!uy%O2i211rpB0121O2i221b!s3$!zu$rf0!yL%!uY$DQ1KQ!s:%!s1%!ud'Q!zN$UIS1sQ1F!wC%!v-1f0O3S1tQ1f!z3$tQ!{3$Q1Ff1Q1IQ!zn'Q!zV-Q!zQ'Q!z1&!wP%!w4,f4Q!vu%!uA+!u<'!u7'i235MEMnn!x;$3i244Hmem!s4$4f1!t6$!tv1!vE$Jf0O2O3!tr+Q1e!ts/g00Ucp,2rcQ!#478WXQ!#4211gf3f!sy$Cg00YOS1u!|z%[4S1v!~W0w!uV$2Q13Q14g00\kS1xf0!zv%6Q!s2%g00^QS1y!zP'!|I&zQ!zP%{!#3{$|!sq2^nS1}!sq-!s2$Q!sT'~!sT2`TS20!sT'3Q!s2%!t?$9!s%-!tH%2!s'$2O1S23O1S24O2!#3y%?Q1@g00b=S25!sg+:O1O3!uw%cfS26!tH/Q1A!tq-!s2$Q1=O2S27O2S28!tq/d@S29!sT%S2:Q16Q!s5%Q1yQ1z!tz-VO1S2;O1S2<O1S2!su$>!yJ%!tt+!t;+!s\$23!uO%?!tw$!sH&!uz'4O3!tl$4!t>&!sp%S2@!su%2:!sY$M!s{$@!se'fg00egS2AO1Q1gQ1JQ2AQ1hQ1Jg00gL!~3'@g00gjS2BO4S2Cg00hC!~N-@Q2Bg00hdO6S2DQ2AO4S2EQ1l!sv$CQ!s:+Ff5g00iBS2G!~b02Ag00jiS2H!{Q%!z5&2I!{Z$2S2JO3S2K!wX/f0O2S2LQ13f0Q20f1!ug%!t[$L!#5'$lNS2Mg00lnS2NQ1xf3O1f1O2g00mOS2OO3S2PQ13f2f3O2S2Q!#6g$!#6m&51i!}J$5!#4>$62ai!}y$6!we&!~j/?Q!#6=%Q!#68&Q1kQ1mQ!#5U'5O3Q!#5P/pO3S2R!sd%g00moS2Sg00oUS2T!|\%11:S2UO3S2V!zG-T!sw,S2WO2S2X!{:-12`S2YQ2WQ1YO2!y'$S2ZQ13g013@S2[f1Q1R!vO&!{]+2S2\O2g0156S2]g016`S2^!y[$1S2_!#4x&!#4z+!t^%g018DS2`Q1[!|+'!zS+Y!s;&Q2`!tV&!zC$7!za$[!tL%!{v$24O2S2aO2!w>%!sL'!x5$!we$Q1ZQ2`g019gS2bQ1Af4O!x\$Q1[!s1$2!w~/!wy%!sr&!t=&Z!t@'2\O2!}=-!#=x$9!#4[,2cO1S2dO1S2eO1S2fO2S2g!t0'!u~,!s$3i272mrpB2127!u{$!#6//Q1x!#=}'S2h!#60$!#8&'!#5@$2i!sX1}!#>W,6!s5,!sU+j!sU020!t/-k!#5p$!sX'!w#%lO2S2m!wg-5!sx+!#5R&S2n!wD$!#5P2!tX1!s5'!#5V%oO2S2p!tX-9!tX-q!#5T$!tX+>!u2%rO2S2s!tZ,!sz,2?O3S2t!tu-!u=+!#56/!t2+O2S2uO2S2vO2S2!w<$2q!se$!#5?,!#3@'!#36+!sg-!#39'Q2MQ2N!wa,f1O2Q!#3,$xQ!~|1!~w'S2y!{{&!~t6!~<%!}s%!}[%!}@$Q2!#C{$!}>%!wL32S2zO2S2{Q2_O2S2|O!}18Q!}+$!w1-}!vR-Y!sA,!}5,S2~!tQ$o!}8%!sF+aO2S3!uM&S31!sJ'!}6%x!}6+Q!}1$!t?'1S3!vX$!tP,!}:;S33!tB'Z!tE/zO2S34Q2gO2S3!sR+6O2S37O2S38O2S39O2S3:!|{3!#BnO!#Ar%7O2!#BvBf0!}m&!}A%!|p%!|A%!|#&!yu:!#8L$!#<102EQ2Ff8Q!#;/-2JO3Q!yG?!#9=E8!#9=5Q!y|+!#8q18O3S3;!#7=13;!#8i+Q!yu6!w67!v2o9!v2t9!v2O9O3S3<!v23<!v2Q!z@W;!z@H!w-m<!w-t<!w-O<O3S3=!w-3=!w-S!v&i=!v&t=!v&O=O3S3>!v&3>!v&O!z0W?!z0I!v~f@!v~t@!v~O@O3S3?!v~3?!v~Q!uzcA!uztA!uzOAO3S3@!uz3@!uzM!yxWC!yxI!vv`D!vvtD!vvODO3S3A!vv3A!vvO!ur]E!urtE!urOEO3S3B!ur3B!urK!yhWG!yhI!vnZH!vntH!vnOHO3S3C!vn3C!vnM!ujWI!ujtI!ujOIO3S3D!uj3D!ujI!yXWK!yXI!vfTL!vftL!vfOLO3S3E!vf3E!vfK!ubQM!ubtM!ubOMO3S3F!ub3F!ubG!yHWO!yHI!v^NP!v^tP!v^OPO3S3G!v^3G!v^I!uZKQ!uZtQ!uZOQO3S3H!uZ3H!uZE!y8WS!y8H!vVIS!vVC!slHT!sl?!wBVU!wBOUO3S3I!wB3I!wByW!wBE!#\+$f0!vTDV!vT9!s[AW!s[01d!s@$HQ2If!#pq$!vF$!vC'f1O2S3JQ13f1!#bE72x!#n0$4O!#^q5!|EXY!x%OYO3S3K!x%3K!x%y[!x%O!wF<Y!wF<3!wF64O2S3LQ13f4!wF@7!wF>!sr'5O2S3MQ13f5!sr@8!sr7!x8V]!x8O]O3S3N!x83N!x8y_!x8O!v]'7O2S3OQ13f7!v]@;!v]j`!v]O`O3S3P!v]3P!v]G!tgTa!tgOaO3S3Q!tg3Q!tgC!xDWcO!#:uJ!ucNc!ucOcO3S3R!uc3R!ucA!t_Rd!t_OdO3S3S!t_3S!t_>!wBZg!|`O!uaKf!uaOfO3S3T!ua3T!ua8!tNJg!tN3dQ1N!#;Y$U!tX%1?Q2SQ2T!#|}$UO3S3!tj7gO3S3W!tj3!$$c,Q13Q2{Q2]Q2^f!$?|$3X!t|+!wYYkO!#:MR!v'@i!v'83!#:P'!v$'4!v$&!u}6jO3S3Y!u}3Y!u}:!$%M%!wx0!t1%5!t1=kO3S3Z!t13Z!t1:5!t1,!w'Zo!w'Q!u6%7!u6=nO3S3[!u63[!u6:8!u6-!sr5oO3S3\!sr3\!sr:9!sr'!v$Zs!v$O!tw1q!$EA$!tt-!sA+rO3!t~:<!t~+!s_8s!s_<=!$0=%!u]Yw!x_Q!td2u!td<@!td-2Q2}Q39!tmW{O!#USG!t,%2Q2~Q38!t6Vp+01@!t9I!t0%2Q31Q37!t9ZD!t9H!t0&2Q33Q36!t9ZH!t9I3Q36g01;P!$0-+!$N>$2K0p,3LBKO4Q!$0R4!$L}$!$0T$3]fZ!sZ+f0!x~$p,1kfcO2g01=OS3^!yP+p+01K!yS$!#ez$!|O%YO2S3_!s4&!y~-p+01LO3S3`!sJ$!zQ'g01>@S3aQ!$E[&3b!$3I%1zO2S3c!s~'bO2!s?'{!sc'S3d!s/'e!sN'!s\$fg01>hS3gg01?DS3h!t,%f1O3pB0000i282Ha!v\$8S3iQ3fQ3g!si'!t-+pB1!sF$jQ3^!$0$,!uZ%k!sU'!$P/,!uo0!sV0O!#HO/S3lQ!uj$!$QB%3mQ!u`'!s8'n!ud'y!sM-oO2S3p!sj'q!s/'r!u6&!u^$!wv$!u_+!uY's!uY03o!uY3tf1Q1sg01?hg01@N!vj'O2Q3ceS3uO1S3vQ3qf5Q!s3%wQ3dp-0p-!#Uk$!s%&g01@oS3xg01AOS3yg01B;S3zg01BgS3{!sI%CPS3|!s1%D9S3}Q!s%'g01DXS3~O1O1S40O1S4!s0$2O2S43Q!sf$Q!sa$Q40O2S44!s:03}Q!sb$2S45!s9'~O2S46O3O3O3g01E7S47!{4$EcS48Q3yO1!s?$FCS49!s5$g01FcS4:!t4$:!tu%GAS4;Q1@O1f4Q!sA2_S4<Q1@f4O2S4=f2Q!sP&O4S4>f4!s5,O4f1!sc/Q!sy-!sh$3O2S4?O4!s[/S4@O4g01H=S4A!s:$g01H[S4Bg01I?S4C!s;'IjS4Dg01JIS4EQ4Eg01JiS4Fg01KIS4GQ!sQ&Q4DQ!sG$Q!sB%mS4H!uA%LXS4I!x7$:O2S4Jg01M;S4KQ!s<&9Q1;!v}%L!tb$MbS4MO7S4NQ1IQ4EO1Q4B!t57Q!tL9Q!tG'NBS4O!t1$YO2S4PQ!tB,8Q2!tB$O4Q!t:%Q!t:Bg01NeS4R!sB:OIS4S!sB7f6O6S4T!ty@Q4L!ti,2dO2S4U!tg&O7!uzD!ta8Q!t\:7O6S4V!t\BU!t\$!vX$2!z=$W!t\6!sh@Jg01OmS4X!sm&1b!w1-YO8!s$%g01PT!sm,FO2S4Zg01Q6f0f2Q1sQ2MQ2OO!#G8$Mg01Qhf0f2!#9O%dg01RT!t,$4f1O3O4S4[i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#;G$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__p!s^%@i2A4__p!s^%A!#4n4Q13!u-%S4\Q13Q1Y!~5%]Q12f6Q13f4!#^S$S4^Q12f8!#^F%!$W`%6f!#:I$!#Yd1!#Yp0<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q!$J?$14fmO!$CI,fm!#['+p,1kf9fHfep+01AO:i2B7__arith!vN$Bi2C7__sat53!s7$Ci2D!s7&0!s7$Di2E!s7%49!s7$E!s='F!sN&1!s7$Fi2G!s7&2!s7$G!sv'H!s=&4!s7$HQ1cg01S3S4_Q3pQ13Q3o!$Mo/4`!#;<+Q3^Q3`Q1YfIO3S4aQ!#>s:MO3S4b!#<3/S4cQ3bQ3eQ3iQ3jQ3kQ3lQ3mQ3rQ3sQ3tQ3vQ3qQ3wQ3dQ!#83%Q!#8+%!#6X&Q!#6L%!|-B!{{%!xr$dQ!|4,zO2S4e!|7&Q4ZQ4[!{-%!zz%!zq%Q3cf!w2%B!vQ%!w#%!w3/!w$%!vu/!vj&4aQ!u\P1@!u_5<Q1@f!w?$f!ud,!#7FTQ4dQ4KQ4J!~v+g!#3c+gO8!uu;!}`%S4hQ!#bl$3J!{k/S4i!$m7&2K0O!yq%BS4j!vISO4g01S!#FP/2AVO!#rF02L!#H#&@g01UK!sT,g01Ui!ze-!vN$k!#BV$f0O2S4l!#F\$4l!{3/!~b%mi2I1k!u_$IS4n!tC+4nQ4`!#p=$4mQ12Q3J!tN+Q!t++!t9$o!t+&!|90O2!sf&!~d$3O2S4p!sg6!zU$q!sg&q!sg2!sU55O2S4r!sU&r!sU/!t<&!sU17!#Y?$3!s5&8O2!sY/g01VFS4s!sY'@!se%f0!sU&:O2S4tO3i2J1z!v@$Jf1Q3o!#KQ%6!t<&3o!sV&9O2O3g01VbS4u!s{$tQ!#76%!tE/!sp-f0O6i2K2E'!xw$Ki2L3LE'!sH$L!s+$Kf1f0O2n20010!s#$12!s/&i2M1H!sK$Mi2N2_!s2%N!sW=!sR'O2k!t1%O!sR%i2P1x!sW112P!t0$Q1e!th$QO4!xr$pQ4`O2Q3^Q4bQ1YfJO3!#5M;N!#TE%!#5J&!~iM!#:p23xQ3yQ3z!#Gd0!z:$v!s:&44Q46O3S4wO3Q47O2!#3R&O3!#3T+!#F6-!s+%?!#E~-!#G>0Q4=!#FC0x!s51y!#G2$<Q1@!#<\$zO4!#4RCQ!#E<^!#@y$W@S4{!#E1&WO2S4|!#7k&!#CDY!#D_B|!#9+,=O2S4}!#6E'~!tDF!#7>E!#Hj'!$]4$50!t/'51!#D3J!tr$!tg+52!#C~&!#8%@!#B[$!#BS$!#BK$!#BC$!#B24Q1Yf3O2S53!#3+%1f3O3!#B2%6f4!v9%54O2Q3LQ54!#AvXf0Q15!#Af+p!%'J%k!$^U+fJp+01[p+01_!#9n$!uM%!#=6T2of:f0O1Q30Q26Q2sQ2v!#Z~YR!#Z~EsQ!$ee$2pQ2r!t6ZT!t6ES55f0!t3%g01Wg!$zM9p,1gp+01Up,1k!t%$!vk$g01YaS56Q3]!#\W,}Q1B!$zw+!$s?%57!#\h/f;O3O;Q57Q1uQ1QQ2[!#>Z$O2g01Z;S58O!%+k$QQ1RQ2[f!sc'!$mM$O2Q!sH+2g01[\S59!#6J$O2S5:Q2A!v'$!$%5+!s:%!$%5$1Q2G!$|h-!$%:&f0O2S5;O3S5<!se$U!#n9+2O3S5=!s6+!yl$O3S5>O3S5?Q26!{[$R!#e=+3O3S5@Q17!#R,%S5Af5O2!#J]$5@!#[h2i2R2gh!{=$Ri2S2b'!s2$Sg01\<S5Bg01^2Q5Bf0!w\$O3S5C!tr2g01^I!v<$3S5D!ty0ZO3S5EO3!yV1!#q#Cp+01\O3S5FQ1o!vP/S5G!#ub&!up'g01`BS5Hf3O1g01b;f3!um%I!v5$Sf0O1f5!#@7$3!s9-4O2Q!s\%!z`3!v;/T3blk!v0$TO2i2U2hi!}N$Ui2V2lo!s2$V!s+$7Q12!x\&!x4+!x#2YO3!u/+5A!z=%Q57!#_[%5J!yr$S5K!ty&!zA$5JQ1[Q57!z:+S5L!x5&S5M!#4a3R!x+%Q5BQ!wn+!wZ2X!tT$!wWI5EQ!w83!vv/Q5K!vw4Q5L!vx0S5N!v{9!vt%!#3iYY!#4yE0!wU,5?Q!vKM5>!zoX]O3S5O!vN-!uoB4s!uH$G!#f<'FQ!#3GF!#y|+!#38$P!z&9^!z&4!%:[%T!}k+d4S5QQ5:Q5:g01dOQ5:O1S5Rg01dkS5S!sO+eKQ14O4S5Tf4O5O3!$sP%\O2S5U!zS$!zp0U!#hy/58O2!#3~5!wG/i2W1o!vH$Wf1!xR,ZO2!xY%6!x7'!ub-5O!uU@Q!uP'Q5RQ5T!s{,^O2!u93V!u95V!u9Sg01ei!#:cA[!#:c&ZQ!#oD1[!#oD$X!#Hu=\!#HuEa!%%{'5W!#lV'!s7$!${t&!%&:'S5X!s/'Y!#lC-Q24!#lB35Z!#lB/!sk,!uq$8S5[!tI'=O2S5\!tI-=!tI,>!tI,]!s/'^!tI1=!tI5_!tI1>!tI3`!#Kc4f4!#mO$5aQ5]f7!s3&bQ5Xf;!s3&c!#L+D43Q4wO3S5d!#Kn1S5e!#Kq8!#k%%2Q!#K:&@!#K0E!#iFDQ!#JNzL!#ir/!#IJ&f!#fV'S5g!tID!sH-!tT:g!#J0DKg01g]S5h!}n$f!#L2&!%%<'5iO3S5j!tg+!#JRp4\Q4]Q4^Q!#XG$!$D_&1Rf5!tR/k!~\6!~h1!#JL?3Q14p!#}d&!#JV'+01D!#eA1Of^f{!#JP/i2X!#d,%7!s7$X!#J7$!#JI,!#JgGi2Y!sm&5!s7$Yi2Z!s7&6!s7$Z!t+%i2[!s=&8!s7$[O:Q1?g01h@S5lg01ihS5mg01kPS5np,2stQ5>O2!#@]%1C!#@]&o!#6U%g01m9S5pQ14!#U>$!#;>41?Q5lQ5mQ!sw+O!sw%!#7{?f0!#7p'S5q!%,'$!%P=$5r!tS'sO2S5t!#8/&!tS+!#9c%0!#8f+\O2S5u!#73$6!t_6F!t_FQ5u!#9R+5s!#90%!tF/!us83Q1RQ5qQ34O2!$/8%g!#aV$!tu&U!tu,]O2S5v!u#%!#Iq'!t_>v!t_,!t,-f!t,%g01naS5w!#B_V`!#B_Bp+01^Q5w!sz-!%S{,p+01_!%S~-!sG$!$Tb$3!w/-RQ!%Sl$!#;R/`O3S5xO2!$2m%!x%$yQ!%Rv65y!%Rv7Q!%Rh&!}W$0!u[<_O2S5zQ5zO3S5{!#D6I_O!$>'/S5|Q1pO3!vD1fgg01o;!sy$uQ1B!v8,O2S5}g021F!u:$!%=s'3oO2!s2%2S5~O3Q4_!vp6h!vpIiO1Q!v`260!v`860!v`8S61!vc2S62!vf,!vK15|!vq$NfhO2O3S63O2S64O2S65O2fGfA!#kd'fEO4!t}$ZQ1YQ!%8g2!|L$!%=z-!#[9%!sS$2b!%Dg&[!#fB2!%^c%+01e!|C&!sX&!s>$!s[3fHfCO1Q35g0230!w#1bfk!w#'Q4uQ1uQ5~!x/$!yN%G!%MU$!yU'cO2S66O3i2\1m!tZ$\p+01a!sU+Q5~!sV/bO2S67O3eQ5}f3O6fg!z1JbO3S68!z4$3st2!$E:,kO2S69O3efcQ!$Az'k!$H?&6:e!#Ea2!sq$;Q1Yf_O3S6<!#Eg;cO3S6=!#v,06>!#Em<fO2S6?!#DJ,fO!#DJ'!%G='S6@!s/'A!#DJ0f!#DJ36B!#DJ0g!#DJ16CQ5WQ5YQ5ZQ5[Q5\Q5^Q5_Q!#Db6Q5aQ5]Q!#DT$:!#DT$6DQ6@f>!s3&EQ3dQ4hQ4if0!u~/24O3S6FfqO!#s_%i2]!#<-%!#=V$]!#<K,!#=KS!#=@$!#=5-!#=&$!t$%i2^!t9%6!#xK$^!v%&6;O2eQ6<Q!wV86?Q6AQ6BQ!v?[Q!v8$Q!v1%1!#x]5!#xSD!#hR\P!#jd3gO8!#kuaQ4{Q4d!#hc&6G!su+6G!#E>DQ1@Q3_!#yj'!}h$@f!%K'&!s3$!$F1$!#D_4f0Q2YQ6!$t|$fAfmO!$%x$!#gK$!yO~!s+$^!tl%!tQ$!%CO,e!#5/02Q3n!$B;%!%[e%!#:c'\!yy~!yy-!#I#2!#N>:y!$:o/6H!#NA%S6I!#NDe!yW@!$8T-X!$4D+6J!s}C!#Mx~!#Mx/Q!#O>'S6K!#MX~!#MX+f5O2S6L!#MKfNO!#MK1N!#MK1Yfhp+01F!#px4!|S~!|S%S6M!|33Q5~O1S6NO2O2!#=a&!|c16!%e@'b!|Z~!|Z=!#7XU!$>QO!ug$!zSE!$>C7Y!zUH!zC+2f1!%Z#%!$:x'1!$:x0!y{'@!$:N$!yP,+01a!#6p~!#6p66Q6N!tm$!y/9!#O6&!#B7%S6O!%bQ%!yC$R!%nc-:O!$]T&!#O:$l!#PA,\!#>;~!#>;0!~d,!yj3!#7<$>f1Q4?!#^HE!yE?!#[a%h!yQ'PO3g024jS6P!s?$f!sH'0Q5i!$MX$!#79,VO2S6Q!#5V'R!#=u+R!#5YT!uj0!wv'f0!#<-%Zf1Q1Rf2!wh1f3O!#p2'Rf1!sR+2Q1Rf3!#\T,6S!sU$4!z|6!#5y/f0!xc&}O1O!%#C,!$Tz,6FfFO!#[0$!{C~!{C1!z|+!#?5$S6T!#Z3%!#5g$U!sB$N!z|8kO1O1S6V!|#>!%lu&!{J~!{J:!#6,U!#>nE!$@4'6W!zP,W!#EEF!v+$f0O2S6X!s3&!yT$Y!#E31!$H_+h!#Kd&!ww-!xy~!xy$YQ6U!x=;!$f['!#50%!#ES&!xH%fR!#Eq,U!#Eq-!#<;81Q!s%$!sr&^O2p,1nO2!#nh%!#F$~!#F$@!#mi0g025MS6Z!xq$3Q4vO3!$[Z242O1S6[O2S6\!sB&!sV$g0266!s{$YO2!s`%4w!#5>&!$;LE?!#GA0]!$Z|+!$Zv+xO4!#7La!#73$4J!#7O&!$8=&2c!#53$^!#7C%Q4Xg026_S6_!sN$eg027BS6`Q2eO1O3S6a!$;1I!|H-!#@FQ!#PxD6^!tS'4T!$;Eg!#HQ,b!suf!#:p,c!su,!s^>g027`S6d!wq$!#5-$J!#pz&^O2S6eO3Q5f!wf$Q!wa'Q6`!&+Y$3!#C1&8!$<aq6Q1Zf0Q6SO2Q2gO2Q6YQ12Q3Mf6!$<S$13Q14f6O2S6f!~L+f5!#c4$6!~E+!#K';!#K1F2l!#Jp0p,1n!#6=,B!#J~$ap,2N0!#K'$!uc%!#Df~!#Df1!#5;$6U!#572!#5k&!tj$!#MJ%!sD$e!#E14!uM%!x[$g!#<<~!#<<?!s%+!#Tw3!#4G8=!#4GjP!$d=&1O2S6hO3S6i!}O0!#U\e!sri!#Fh'6eO3S6j!~N$i!#5kJ!~mIQ!s}%!#~/+!~5Z!xA01!#jz%f3O2S6kf1!#Fw%Yf2O2S6l!zE%f!#m^$!sQ&!$<J$3M!sB&4!~7%5!#V7Tf0!#lA+p,1k!$H/-1nfCfhp,4NFI!$D2$O!#z}$!#AH~!#AH16g!#AH<!$7`H!#lK'5;O3S6mQ!$7a7f!$7aAp+01gO3S6n!#KP&!&4m%!#{{$O2S6o!#rG%!wZ$!#rf$o!&5:'!x'%!$4~@!#CO%7!u;&!ty;e!tyFfO3S6p!ty+6U!#}r%6qO2S6r!tx5r!w,$!ttG!#Es:!#~:+3st2!u$0cO3S6sO!#~K&!#TO-!v],t!tc'!$#W0\f5!t+668!st,TQ!uL%u!sg4!ty9!&35$!#~D'Z!#J%%!#8m%!#88$vQ1[f2!x#%6g028CS6w!sU'[f3!$LN'!se%!u7$!#xi+!&Q:1!s%8aO1!s$9S6y!wC1i2_3off!wD$_!#9o%!u;+!tx$!#x;+!#tG1e!$;&$b!$;&1!y0&!t5'!#:_~!#:_D4z!#:_33Q4=O4S6z!#XQm!#:n'50O3S6{Q6hO3Q6e!#XD%!#Pg+|!#Gge!#E`Eh!t?+}!t?Db!#:;H!u_0J!#Em$6{O3S6~Q4X!s?-jO3S70!#:br!#Wm$x!#ZW$!$%L&6YQ3MQ3LQ16!|M%!#i[%71!|I&6!#47$Zf4Q!$8>Xf0p,1nfD!#:\0fBfk!#EP,!#:V~!#:V5!ub%\Q!~r%!&<#-1Rp!&[;&!#]U$72O2S73O2g028`S74Q72Q2z!sY-3^!}g%fcO3S75!~$1n!$#3076!#Zz~!#Zz\!|B/!$s[D77!{/$X!$s[278!#Z?/l!#Z?~!#Z?575Q!v~~!v~&!#w`=!#w;f!#v^r!#H`G5i!#6d$!$D~+!#vJ|!#G6&!|o,9Q5kO!#vPeRO!#vP1R!#vP1]flp+01J!#vP~!#vP9O5Q13Q73Q34O2g029N!#40%!#6c$!#rE%YQ6yQ3^!#3<$fdO3S7:!$3r;h!$R[1S7;!#3b~E!%'Td!%'I$!$-k'!%'>:!%Aq%YO2!%'F/!#3F~!#3F%:Q!vb~!vb'!#=,/!$xo93}Q6[O1S7<O2S7=!#de&\Q5d!#dNK!#C8/5!$x<%5O2S7>O4!#dj-f1Q!#CPc70Q4K!#d[9<O2!#dS%S7?!#UFJ|!#CJ_7?Q4XQ!#eIm!#D3l!#Cr/P!#c2%6yO2!#bl5!#7#Ti2`4__x5!s4$`Q!z&213!#bv$!#wW$!#t`+!s<%79!#Q&'!#DY$kf4!#DY&!#N#$!#x-'6!sd02gO2Q53Q3OQ!#cT%RQ1Zf6f7O2S7@!#5:%!$b,%Z!#5=$!#DxA!#8MH`f0!#81/nfF!#E<3DfGfm!#E@,;!v_$!#8E~!#8E/i2a2H!#4u$a!s+$Mi2b2OF!wg$bi2c2O!$CB$c!s+$_Q!#PH-!#UI$6Q!#R9$6qQ!#Qz+!#Q;2!#Q4$!#tG;fQ59Q1JQ1@O2S7AO1S7B!#Z,%7!&nO%!&m`%7AO4S7C!&mt/!s:%DQ!$iu&Q6sQ6tO4g02::S7E!$H007A!sO$JQ1@!'&b$1kO4O2S7F!#V1&g02;`!$g?Abp!$g?%aQ6MO:Q1?Q!u%/7CQ!t_08Q5JO4Q7E!$up/7GO6Q7F!$YW;!sx>!#Xn-dO!$W5&1\O2O4Q!s~+!uF$Wf0Q66!u'$!$Xu$!tw?sQ1!$WD?66!$kQ0!t</f0i2d2S!z?%d!s+%!v7E6u!v7$!wk-7F!#Yr+p+01[Q1v!$Ss-!#k+1|!w|%!#yf~!#yf/!$hTA6\Q!%5AD!$@y$!$0rF!#H49!%14JdQ4X!#h?-!#:VC!$hhX5f!#XU/!#:rEJ!tX[!%QmBJ!#vJ21aO1O3S7H!#Y%&7I!tnE!w#/!#zn\!#xA&5fO3S7!v<'!#>[A!u7$!t|+!#xMeB!%QE;Q14f2O2S7K!#FU$f!#`c+12f5!&'g$1O2S7L!#<i%Y!%,o$2f8Q16f3!&t?%Q6f!$]K&4Q1Qf5f6O2S7M!#8n$7M!sM&!#<:]!%Qv,hQ3p!#m~/k!%Or/f5fW!#y2$i!#<A~!#<A9!u}-x!$6B$7N!u|&N!u|&!#;L8~!#4t~!#4t2Q1!$E#ngQ7IO7S7O!|A+7O!$5jG!%MQ$6f0!y]'!%L;%6f1!yH3!$5t%}!#SF,e!#Z^~!#Z^5!xH,}!xH&P!xH&P!xH@!s]'!'33$!sY%!'3?&zO!$TH~!$TH5Q!#:U9g02=^S7Q!s1%>G!s-&h!#XU'RQ44O3Q46!#OFO!$4z&3!#O6,!s2-S7S!sA01Q!%HzF!#92E!#8pB{Q5!#}rJ!#8XE!$T}EXQ!%Zp'!#7x&!#7tL!w{,6l!$]C+!'9k'!$Tr$4p!#78%z!#6i;!#6]1!#d<-!$Rf$!'+D&!#6>$]!#6>$!$ya$!|t~!|t925!|t&T!|t&T!uQ&!|t;!';t98Q2eO1S7UO1S7VO2S7W!}'AaQ1zQ7VO2!$io+!s4$!#[?$7W!#]h+!%0^%!$il/7V!$il2!$ii/!se,!wJ$8!~Bu7XfAQ3uO1!#86u!#BXQ2<!$9|-7!|Vi!t//7U!t/0!#9kQ!'3W$!#9k-!y1'!#9k/!'36'fR!#9h&i2e!$l4%!%i=$e!{%-!|'~!s+$ei2f!tK&!t\%!#BY,29!|B&Y!|B&Y!uI&!|B826Q28Q2@O2!#MX~!#MX?!$W$9zf!#f;'!#M9E!yd<52O7S7Z!#K0Y6b!$^j:4O6!{4,g02?F!sg87Z!sg;5O6S7[!#8W$!#8UK!#I?7!#Ay,=!{4'7Kf3O!'<x&7KQ16f2!sE&!$7J5!#8c0!#H6,v!$BA/!%X6,Pp+01a!#8f~!#8f5!&]n%!#B_$A!{M&\!{M&\!ut-!$Q=$7\Q!'LV06N!$r=%!#7l$YO!%'b%!|$'OMi2g3S2!#^K$gi2h1U!s1$!%uI$hQ4_Q62Q65!ss$1Q!%0Q/!%0Z1!&`R1FQ1GQ!'^J%f3O2S7]!%#%&!#N<$^!tw,!%NR9=!&Dz/3UO3S7_Q12Q!&Gf$!%n@$26Q!&6A,Q7]O1f0!%XS%!s@-}!s@1!vT&!vz%Sf1!%SA$Q16f5Q1!%1B'3XO2S7`!w'+!%,u'!sE%2[Q7]!'N,%7aQ58!z%%!sl&!sP$7aQ1[!tI$!%5{'!s$1!{E$5O!%3Z1O2i2i1g!s3$ip,1gQ!%4k5!w75HQ!vt'!vFD1CO1S7b!vI9!sC%c!vL-S7d!vO4!%H=$f4Q!v@@1Cf0O2S7eO2S7f!%U0$7g!sc,!vF&fQ5r!vA&S7h!vDI!#bh$!%6x+!v/766!y}C6s!y}4!vZ3!us6!yX$6f3!us17g!s?-!u<Bfj!u1$!u$57!u$D8!u$069!sW%6:!u$<kO1f!tt$6f2!we&kO1Q6V!tg%S7i!x+3kO1Q!wz%j!{?%!se,!ww%j!ww,!u^9p,1kQ4_!uO,!%2]'aO2S7k!u\C!#fk-!&\<3dQ1NfjO2O3S7l!sn&!%2R$j!%2R&7!%xu$!'N^'!{F'7bp!&B?,7n!s@-c!s@0oO2S7p!vf0j!'LP%!#T[$R!s9&!$gA%j!$o?$!vo%q!vo3jO1Q5!sy$r!vo%!sn,!vo%r!vo3S7sO2S7tO2S7uO2S7v!%U~$`Q4_Q7lQ7vff!s1$mQ7ufbQ4_Q3nQ7tp,2K0!s?$pQ7sQ56Q7nQ7ofGO3Q4uQ1FQ7k!wY$2Q!xf95!tA$w!xf9w!tu3!x\$W!{/'!{2$7!$Cr%f3!u\%R!#_7$!#Jb+!'M:$Rf!%<t%R!%xG$O2Q13f3!#8m$y!#K,%7y!sR&4!tY%R!sG%!sr'g02?jf2!sg$3f1!%y,/!s-%0i2j1p!tt$j!s+$\i2k1n!s1$k!u,,7xpB1!sI$112\!s+$kf0!$+=&!$8g'!&fS,S7!$9$-74!#P\$!$oI6!#E89!#E+X5cQ3dQ77Q!$7@1!#[`0X!#?L,!#?|eS7{!u=w!$6w~!$6wt6K!$6B|6L!#Wc7!#gHC!$6'-KO!$6'1K!$6'1V!&:;$C!$6'4!yErO5O!&9y$!$X{%!|U$!$MI,1RQ!|K/O2O2g02@Q!#Z91!z3yQ!&5$%!ujs!%IG$4Q1\!$O{$6=Q1Yf`!%cr=dO!%crC!u^_!z&/!s%+!$4J:3}Q7<O1S7|!$R3$!sD$7=!$qv%!#d+$!sb87|!sU+!$rk'4vQ!&OH&!#df1!#dh:=f2!$4}%6O2!&NU,7>f3!$5N17!sO&7O2O4!$eJc!#tc%!$1r$!$eM$cO2S7}!$5A&;O2S7~O3S80!#dkI!$C#E80Q7}!$C#%!$PP,!tD+22O2S81O3!sM$!tFK!#wZU!#wT$!$Tc-!$fR+QO3Q4PO3Q80O3S82!$Th'!$gc+!#{fCX!t0082!um%6e!#^`7!x,WPQ4KQ7}!wam!wV&Q!uq$S83!wa,!u:&1!%12/5!y+K!$ie-!zf\7~!t<4R!xzO6K!wyG!$Jc+0!wn/!yvc!$?''8!yi%O3S84!ykf4!yk6!$<a0!#=HY`i2l4__x6!s4$li2m4__x7!s4$mQ!#6]7!#86$7!$mf&RQ1Z!#~W$!#Up$!s6&7!s6%O!#S;1R!#G:$!sP$YO2Q7@O2S8!$y8%!#Pg'!sS%8!s|$!$eU%!t<&Y!'kz$!%7#&7!%7#'8Q1Rf:!%7S16!sR&4!&Dw$!s0$!'ip&2Q13f7!s?%6!se%7f9!t9'!u&,f7!t:&:!t:+;f<!sN%S86!u0%!sl,!u0%6!t5%!u0&O!$>rJ!#ABB`!s+$l!s+$m!$?+1!$>~,!%W{/2O3!#N|%{O1O1fBQ1Sf{O1f?f@fAfffDfo!#Ad$>!yF$!#Adw!s+$!$?0%Q12Q!#PK81!$n/3aO3S8!xS&5s!w9%8!$Cb-!#Pk'88!#Nt$!w:,e!t7C87!%lM+O2S89!#Ql789!#Ou2e!u8K!$;k27k!%mj0O2S8:!tC9:!tC6G!#Fv,`O6Q7se!#>\$!s$/!}p$8!s+$0Q4_Q1cQ64fCQ4_Q5{Q63Q1sQ1FQ5zO2fd!s['i2n2E!#Mr$n!s6%o4SPAN!s8$oi2p2K!#Fk$!&^e$pi2q5NOGRP!s5$q!t<$N!s+$q!&L;&11100001!&Ll-r2F!y>%ri2s3MP!&MG$si2t3GS!#vT$t!&L{11!&L{2f0O1Q2vQ12Q2tQ2uQ!&>|$!s1$!$ne1U!$ne$R!#Eu=V!#EuP!#Ei8Xf8!#w?&!#Ln/!&#m2vQ7QQ1@Q7RQ45!$RoQz!$&-17S!$&P0!#DOC~!#=1C!&LXa|Q4{!&g=&?!%Y0'!#>qC!$Q6+7[!#:hY!#Q+1!|T$=!$OB$!$&3$3!#mJ$4pf7!#6uQ@f0!&:4P66!&:&B!#7M-A!#Qq-CfUf=!$mn/i2u!#x`$7!#n|$ui2v!#xq%!%~~$vi2w!s7&!%J>$wi2x!s7&!}g%x!s='y!s=&!#r<$y!se'z!s=&!t@%zi2{!s7&!w?%{!tF'|!tW&!#{^$!$H%$Ni2}3E6!$Jl$}!}oG!sD-2!~~$!s'$i2~3S3!t$%~i305GSC4!t_$30i313P2k!s3$1i323K32!s3$2i333KAI!s3$3i343TB!sM%4!&?-Y!'aYEe!s/$gi353UNDpB0135!unC!s+$~!sL+1!sL9i364SMO!sz%6!sTE73S16!sS$7!sSC!s+$oi383B!sY&8!u&Ci392B!s2$39!sRE:2Hk!sR$:!sRE;2Hr!sR$;!vVH1!uS7!&^%$!sL%!#9e<!t@'<4AVAI!tB$<i3=2!s2&=!tzE>3Hgh!sS$>!t{H6!t{e?3ML!w>%?!xrE@3SC!vk%@!t$EA2FB!sR$A!t#EB2L!vC%B!sREC3FR!tS%C!sSED3AV!sS%D!sSEE3MSL!sS$E!sS=i3F2FG!~V$F!s+'012!#4B$!#AC$2!$8G$?!$Y@1!+RC&!+RY,!s9%Q!+TS/sQ1f!s=1!#r0'!s;-!sZ,g02A<!#40Q!sj'!&L3A1!$DV$i3G3Heq!ud$G!ud/n10112W!#6[$12001!&yM$pB2!v&$212W!sV%i3H3GSC!v{$H!{oEI4!#77$013I!sT?2120i3J2FA!tk$Jo").
Qed.
End FASTFACTS.


End CANSEC1.
