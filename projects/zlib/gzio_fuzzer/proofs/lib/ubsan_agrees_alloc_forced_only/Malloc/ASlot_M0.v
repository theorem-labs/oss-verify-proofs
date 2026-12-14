(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Malloc/ASlot_M0.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocRep F_malloc_free F_malloc_fast F_malloc_entry F_malloc_enframe MallocTree MallocFacts_A MallocHINV MallocKit_A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocKit_AB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import Malloc_fp MallocKit_A2 AllocSlot_iface Malloc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocNat MallocFacts_AS MallocKit_A3 ASlot_W0 ASlot_W9 ASlot_W18 ASlot_I.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ASlot_M0 () := KReplay.lz_vm "##J7I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6M!s>$5lhead00C!t%u4aptr!u%v6mstate!u&l!s}&7CeilWinAceil_window_holds!t6y;!t6-C47Corelib4Init9Datatypes4negb!wbv8optr_eq!t&w6m_next!t$v<get_meta_recK!vR;6option01I!vt<bool!yVs8ASlot_M02LO!wxwupd!ur$!|`v4meta!~bx:m_set_prev!wvD2!tN}!zNz8get_headI!uRC0!|vyprev!uNws!uN&!#8dvoptr!}0z8LO_trans!t-z7LO_refl!t,z<LO_upd_links!|=25Logic3and!#5-3!sA%2eq!y|x5m_memI!t\<0!sA,7Numbers7BinNums1Z!t`x7m_avail!t%yfreed!#48xlast_idx!t+yfreeable!t+v;m_sizeclass!#3uvm_maplenK!{?;1!~/~same!~/{rec_!#6J}7dequeue".
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Definition links_only (r r' : meta) : Prop :=
  m_mem r' = m_mem r /\ m_avail r' = m_avail r /\ m_freed r' = m_freed r
  /\ m_last_idx r' = m_last_idx r /\ m_freeable r' = m_freeable r /\ m_sizeclass r' = m_sizeclass r /\ m_maplen r' = m_maplen r.

Lemma leaf_of_ret_inv {R} o (r r' : R) : leaf_of o (SRet r) r' -> r' = r.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros (ans & o' & H). rewrite mrun_ret in H. cbn in H. destruct ans; inversion H; reflexivity. Qed.

Lemma leaf_of_vis_inv {R} o e (k : Z -> Malloc.M R) r :
  leaf_of o (SVis e k) r ->
  match e with
  | EUndef _ => False
  | EPeek p c h => leaf_of o (k (pans_mem o p c h)) r
  | _ => exists z, leaf_of o (k z) r
  end.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros (ans & o' & H).
  destruct e; try (rewrite mrun_vis in H by exact I; cbn [follow] in H; destruct ans as [|a ans]; [discriminate|]; exists a; exists ans, o'; exact H).
  - rewrite mrun_peek in H. exists ans, o'. exact H.
  - rewrite mrun_vis in H by exact I. cbn [follow] in H. destruct ans; discriminate.
Qed.

Lemma leaf_of_bad {R} o (bail : Malloc.M R) r : leaf_of o (bad_answer bail) r -> False.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. exact (leaf_of_vis_inv o _ _ r H). Qed.

Definition LO (st st' : mstate) : Prop := forall q, links_only (get_meta_rec st q) (get_meta_rec st' q).

Lemma LO_refl st : LO st st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros q. repeat split; reflexivity. Qed.
Lemma LO_trans st1 st2 st3 : LO st1 st2 -> LO st2 st3 -> LO st1 st3.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros A B q. destruct (A q) as (A1&A2&A3&A4&A5&A6&A7). destruct (B q) as (B1&B2&B3&B4&B5&B6&B7).
  repeat split; congruence.
Qed.
Lemma LO_same st st' : (forall q, get_meta_rec st' q = get_meta_rec st q) -> LO st st'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H q. rewrite H. apply LO_refl. Qed.

Lemma LO_upd_links st m f :
  (forall r, links_only r (f r)) -> LO st (upd_meta m f st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hf q. unfold upd_meta. destruct (decide (q = m)) as [->|NE].
  - rewrite get_meta_rec_put_same. apply Hf.
  - rewrite get_meta_rec_put_other by exact NE. apply LO_refl.
Qed.

Lemma rec_set_head h v st q : get_meta_rec (set_head h v st) q = get_meta_rec st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). destruct h; reflexivity. Qed.

End WithCeiling0.
Ltac lo_peel :=
  first [ apply LO_refl
        | apply LO_same; intros ?; reflexivity
        | eapply LO_trans; [| apply LO_upd_links; intros ?; repeat split; reflexivity]; lo_peel
        | eapply LO_trans; [| apply LO_same; intros ?; apply rec_set_head]; lo_peel ].

Section WithCeiling1. Context {CE__ : Ceiling}.
Lemma LO_dequeue h m st : LO st (dequeue h m st).
Proof. ltac2:(KReplay.run1z (kr_t_ASlot_M0 ()) [] "##gjp%1p%2p'2g0000g001KS10g002cS11g004?p,4CE__O1g005g!s4/7Ig007gS12g009CS13g00:]S14f1f2O2S15O1S16g00<=S17Q10!s=%8O2O1S19g00<_S1:Q1:g00=?S1;f3g00>YS1<f4g00@5S1=g00AOS1>g00BmS1?Q10!tN$COS1@Q!s6&f0O2S1AO2S1Bi201rpB0120S1CQ1:Q11f0!s-%Q!t|$DmS1Dg00FIS1EQ10!s?$3Q14f3f4O2S1FO1S1GQ1<f0Q!tH$FkS1HQ14f4f5O2S1IO1S1JO1Q!sf,J!sU&@!sq&5f6!u_%KO1f5O3S1Lf4i211xi222pvn10112100021012200O3!su-HQ1FO1!sz0!tC$MO1f4O3f3!sf5i232nx!s>2300S1Nf5O2Q!wJ%!uW$OO2g00HES1Pf5Q1GQ1NO3Q1Nn010!s#$20101Q!sD%!w%&3O3!sE00O3O2f0!ty$4f2f3O2S1QO1S1Rg00IaS1S!uF';f4Q1<f5Q!wV'Q12Q1D!ue-M!w3'f1!vt-f!uw14f6f7O2O1O1f6O3f5!vb@f0Q1Lf4!sJ5!v@7Tf6!v@+!xP$UO2Q1Pf6!ti$TO3Q1T!ut-0!ut,0Q1KQ!ua/7Q1<f8!ua;f0!u`'!t<&3!y<%VQ1<f3Q1@f1O1f8O3O3Q1<f2Q1@f0O1f7O3!u-7Wf9!u-+8O2!u'%9f0Q1WO3Q1W!u&<!tc%!tX$!tI+!sn&0O2!tQ'f:!t++9!t+%:!s%$;f:Q1<f;Q!|o/Pf<Q18!u+&>Q1U!z~%5!t$$8O1f:O3O3S1XO3Q1X!th7g00K9S1Y!#3n%f9Q1Pf;!tO&1O2S1ZQ1<f1!t,$OO1S1[Q1<f4!t0$ZO1S1\f9O3S1]O3S1^O3S1_Q1<f:!tv$_O3Q!t&0^Q1_!s81]!s;$!s8,!s:$g00LYS1`!s<+!|K$N8S1a!sO,4Q1\Q1=g00O\S1bg00P7S1cQ1Sg00PQS1d!u}%!#4X$eO1Q1df0O1O3g00QjS1fQ1cg00RES1gg00RcS1hQ!sO%h!sO%S1iQ!sM$Q!sH$T>S1j!sH&j!sH'k!sH/UYS1l!sH&l!sH'm!sH/W7S1n!sH&n!sH'o!sH/XUS1p!sH&p!sH'q!sE+Z4S1r!sE&r!sE'sO2S1tO2S1uO2S1vO2S1w!vS$[PS1x!|<$!us%2S1yQ1bQ1iQ1wQ1xQ1g!ue'2S1z!sA$kQ1v!sA'j!sA'{!sA$mQ1u!sA'l!sA'|!sA$oQ1t!sA'n!sA'}!sA$qQ1s!sA'p!sA'~!s8'!u<%2S20O4!s$,!#9F$O5O6Q!xd+Q1]f1Q1[Q1=!s~$c!uO%!{b%!xV$21!xV-!vt+Q1hQ!s@%!xG'22!sC-j!sC&!xB'2!s`/l!sC&!x='24!sC-n!sC&!x8'25!sC-p!sC&!x3'26!s@'r!s@&!x-'27O2S28O2S29O2S2:O2S2;O2Q!wr%22Q2;Q!wc%23Q2:Q!wT%24Q29Q!wE%25Q28Q!w6%26Q27Q1~Q!vp;S2<g00[jS2=!vx+!}Q%0g00]IS2>!|v'!#3g$Xf0O5i241q!sk$4O4!w]1_!~O&!w]2B!wS;!s@%!wS+?!wS0!sC%!wS+@!wS0!sC%!wS+A!wS0!sC%!wS+B!wS0!sC%!wS+C!wS,!s@%!wS+DO2S2EO2S2FO2S2GO2S2H!wS,?Q2H!wS'@Q2G!wS'AQ2F!wS'BQ2E!wS'CQ2D!wS;S2I!{H%!#5{1!#6?&^O3Q2<!w0/^!s@%!s^%i251bn0112501!#?$$pB2125!t+$3f0O!#;S'<f1Q!#CD+O1S2Jf6O3f8!#9e'!zB$K!#9h-8Q1<f9!#9h1:!sj'!#:b$2Jf8O3S2LO3Q2L!#;C8!uS+7Q1Pf9!sg/2Q2Jf7O3S2MO3S2NQ!#=`&2N!#92/7Q2MQ2N!s8/!s:%!#8s+!u6$O!vJ,f7!t+$!zS4A!zS<A!zS0P!zS1A!zS0Q!zS1A!zS0R!zS1A!zS0S!zS1A!zS0T!zS-A!zS0UO2S2VO2S2WO2S2XO2S2Y!zS,PQ2Y!zS'QQ2X!zS'RQ2W!zS'SQ2V!zS'TQ2U!#3$@ZQ!~{,!wB&0Q!~v,!xu,2Lf0O5!~v82N!x;&!{L3!x%%!xY'MO3Q2Z!s^/M!s^/!{G&0!{G/i261oi271a!#C&$6010211127!sH&6!t_$2!{i%G!#D]/5Q1<f6!#D]F!|;,[f6O3S2\!#G$3300S2]f7!|U+6!#DB&7f0Q2]O3Q2]!#DB@2\!}<$!}2I!#Ct%2[!},%^O3Q2^!},J!#CQ%2[!}$%_O3S2`!wM,`!}$3_Q2`!}$3_Q!|r21Q2!#<~7!#P5,2a!}%;!s@%!}%+b!#='0a!}%0c!#='0a!}%0d!#='0a!}%0e!#='0a!}%0!s@+r!s@&!}%+gO2S2hO2S2iO2S2jO2S2k!}%,bQ2k!}%'cQ2j!}%'dQ2i!}%'eQ2h!}%'fQ2g!}%Al!}%/!wC%!}%28Q2^!||=`!||=_!xU,_O3Q2l!s^/_!||C!#9E2f4!#N{$U!zp/6Q1<f7!zp28!xw+!|N$mf6!zjB5!|I$!s\+5O3S2n!}g+2nO3S2o!sV/f5Q2n!#8U,5O2S2p!vh,!sF&!vg/!tc-!vk=n!t@&!vk35!#3F+f5O3Q2p!{u-5!s[/!vh7!#4\:!s>;Q1R!#4H$O1!#U17Pf6!uC+4O3S2qO3S2r!#S/-!sd3!#S4,!#<{,f7O3!#4G,Y!vJ-!#>2,!#3{$s!#4J'2s!#3:/8f8Q2s!wS-8O2!wP-!sC%!wP/;!t#+9!wP=s!t:&!vs$!zI/!tF+6Q2m!z<+2m!tb06!sD&!tb+6!tb0!sC%!tb/!v1-!tb=m!t:&!tb$S2t!x-'0!#9|@!wR35Q2o!w:'2t!uR84Q2qQ2r!s8/!s:%!uH,4!uH0!sC%!uH/!|]-!uH=q!yh%!zy&!uE:!s><!#EZ5Q1;!#\<$2!~r+Q19!#\|96!#<c+RO!#`s-RQ!#\~'G!#^Q$f2!#`WD5O!#]^0QO1O1f2O3f1!#]4G2uf3O2Q18!#=a$3Q16Q2uO3Q2u!#`?43!v}+1!#`?6e!v#$g00^mf3f2f1!s;$i28<CEIL_RANGE__!vR$8i292s!xv%9i2:1m!s1$:i2;1h!s1$;o").
Qed.

Section AML.
Context {R : Type}.
Variable o : mem.
Variable Φ : R -> Prop.

Definition KOK (st : mstate) (k : mstate -> optr -> Malloc.M R) : Prop :=
  forall st2 mo r, LO st st2 -> leaf_of o (k st2 mo) r -> Φ r.
Definition BOK (bail : Malloc.M R) : Prop := forall r, leaf_of o bail r -> Φ r.

Lemma KOK_LO st st1 k : LO st st1 -> KOK st k -> KOK st1 k.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros L K st2 mo r L2 H. apply (K st2 mo r); [eapply LO_trans; [exact L| exact L2]| exact H]. Qed.

Lemma am_take_leaves st k bail r : KOK st k -> BOK bail -> leaf_of o (am_take st k bail) r -> Φ r.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros K B H. unfold am_take in H.
  destruct (c_avail_meta (ctx st)) as [m|].
  - eapply K; [| exact H]. lo_peel.
  - destruct (leaf_of_vis_inv o _ _ r H).
Qed.

Lemma am_carve_leaves st p k bail r : KOK st k -> BOK bail -> leaf_of o (am_carve st p k bail) r -> Φ r.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros K B H. unfold am_carve in H. cbv zeta in H.
  eapply am_take_leaves; [| exact B| exact H].
  eapply KOK_LO; [| exact K]. apply LO_same. intros q.
  destruct (c_meta_area_tail _); reflexivity.
Qed.

Lemma am_finish_leaves st nu k bail r : KOK st k -> BOK bail -> leaf_of o (am_finish st nu k bail) r -> Φ r.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros K B H. unfold am_finish in H.
  destruct (c_avail_meta_areas (ctx st)) as [p|]; [| destruct (leaf_of_vis_inv o _ _ r H)].
  cbv zeta in H.
  destruct (if negb (snd p mod PGSZ =? 0) then false else nu).
  - destruct (leaf_of_vis_inv o _ _ r H) as [z Hz]. cbv beta in Hz.
    destruct (negb (mprotect_answer_ok z)); [destruct (leaf_of_bad o _ _ Hz)|].
    destruct ((z =? 0) || (z =? TWO64 - ENOSYS)).
    + eapply am_carve_leaves; [exact K| exact B| exact Hz].
    + exact (K _ _ _ (LO_refl st) Hz).
  - eapply am_carve_leaves; [exact K| exact B| exact H].
Qed.

Lemma am_after_brk_leaves st nu k bail r : KOK st k -> BOK bail -> leaf_of o (am_after_brk st nu k bail) r -> Φ r.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros K B H. unfold am_after_brk in H.
  destruct (c_avail_meta_area_count (ctx st) =? 0).
  - destruct (leaf_of_vis_inv o _ _ r H) as [z Hz]. cbv beta in Hz.
    destruct (negb (mmap_answer_ok _ _ z)); [destruct (leaf_of_bad o _ _ Hz)|].
    destruct (is_err z); [exact (K _ _ _ (LO_refl st) Hz)|].
    destruct (new_region RKMeta z _ st) as [st1 rid] eqn:E.
    eapply am_finish_leaves; [| exact B| exact Hz].
    eapply KOK_LO; [| exact K]. apply LO_same. intros q.
    replace st1 with (fst (new_region RKMeta z (Z.shiftl 2 (c_meta_alloc_shift (ctx st)) * PGSZ) st)) by (rewrite E; reflexivity). reflexivity.
  - eapply am_finish_leaves; [exact K| exact B| exact H].
Qed.

Lemma alloc_meta_leaves st k bail r : KOK st k -> BOK bail -> leaf_of o (alloc_meta st k bail) r -> Φ r.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros K B H. unfold alloc_meta in H.
  set (stI := if c_init_done (ctx st) =? 0 then upd_ctx (fun c => set_init_done 1 (set_secret (s_secret st) c)) st else st) in H.
  assert (LI : LO st stI) by (apply LO_same; intros q; subst stI; destruct (c_init_done (ctx st) =? 0); reflexivity).
  pose proof (KOK_LO st stI k LI K) as KI.
  destruct (c_free_meta_head (ctx stI)) as [m|].
  { exact (KI _ _ _ (LO_dequeue LFree m stI) H). }
  destruct (negb (c_avail_meta_count (ctx stI) =? 0)); [eapply am_take_leaves; [exact KI| exact B| exact H]|].
  destruct ((c_avail_meta_area_count (ctx stI) =? 0) && _); [| eapply am_after_brk_leaves; [exact KI| exact B| exact H]].
  destruct (c_brk (ctx stI)) as [| |rid off].
  -
    destruct (leaf_of_vis_inv o _ _ r H) as [cur Hc]. cbv beta in Hc.
    destruct (negb (brk0_answer_ok cur)); [destruct (leaf_of_bad o _ _ Hc)|].
    destruct (leaf_of_vis_inv o _ _ r Hc) as [z Hz]. cbv beta in Hz.
    destruct (negb (brk_answer_ok _ _ z)); [destruct (leaf_of_bad o _ _ Hz)|].
    destruct (negb (z =? _)).
    + eapply am_after_brk_leaves; [| exact B| exact Hz]. eapply KOK_LO; [| exact KI]. apply LO_same; intros q; reflexivity.
    + destruct (negb (brk_pages_ok _ _ _)); [destruct (leaf_of_bad o _ _ Hz)|].
      destruct (leaf_of_vis_inv o _ _ r Hz) as [w Hw]. cbv beta in Hw.
      destruct (negb (mmap_fixed_answer_ok _ w)); [destruct (leaf_of_bad o _ _ Hw)|].
      destruct (new_region RKBrk _ _ stI) as [st1 rid1] eqn:E.
      eapply am_after_brk_leaves; [| exact B| exact Hw]. eapply KOK_LO; [| exact KI]. apply LO_same; intros q.
      replace st1 with (fst (new_region RKBrk (round_up_pg cur) (2 * PGSZ) stI)) by (rewrite E; reflexivity). reflexivity.
  -   eapply am_after_brk_leaves; [exact KI| exact B| exact H].
  -
    destruct (leaf_of_vis_inv o _ _ r H) as [z Hz]. cbv beta in Hz.
    destruct (negb (brk_answer_ok _ _ z)); [destruct (leaf_of_bad o _ _ Hz)|].
    destruct (negb (z =? _)).
    + eapply am_after_brk_leaves; [| exact B| exact Hz]. eapply KOK_LO; [| exact KI]. apply LO_same; intros q; reflexivity.
    + destruct (negb (brk_pages_ok _ _ _)); [destruct (leaf_of_bad o _ _ Hz)|].
      eapply am_after_brk_leaves; [| exact B| exact Hz]. eapply KOK_LO; [| exact KI]. apply LO_same; intros q.
      unfold upd_region. destruct (get_region stI rid); reflexivity.
Qed.
End AML.

Lemma am_leaf_links_only : forall o st st' mo,
  leaf_of o (alloc_meta st kS bS) (Some (st', mo)) ->
  forall q, links_only (get_meta_rec st q) (get_meta_rec st' q).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros o st st' mo H.
  refine (alloc_meta_leaves o (fun r => match r with Some (stX, _) => LO st stX | None => True end) st kS bS (Some (st', mo)) _ _ H).
  - intros st2 mo2 r L HL. apply leaf_of_ret_inv in HL. subst r. exact L.
  - intros r HL. apply leaf_of_ret_inv in HL. subst r. exact I.
Qed.

Lemma ER_refl_tick st0 t : ENTRY_REL st0 (set_tick t st0).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  constructor; try reflexivity; try (intros; tauto).
  - split; [intros rid r H; exists r; cbn; repeat split; auto; lia| cbn; lia| reflexivity].
Qed.

Lemma ER_ta st0 st sc st1 : ENTRY_REL st0 st -> ta_rel sc st st1 -> ENTRY_REL st0 st1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros E T. destruct E as [ES EG EGR EM EME EGE EB EA].
  constructor.
  - rewrite (tr_shadow _ _ _ T). exact ES.
  - intros b. rewrite <- (EG b). destruct (tr_groups _ _ _ T b) as [A B].
    split; intros [x Hx]; [destruct (A (ex_intro _ x Hx)) as [y Hy]| destruct (B (ex_intro _ x Hx)) as [y Hy]]; rewrite Hy; eexists; reflexivity.
  - intros rid r Hk. rewrite (tr_regions _ _ _ T). apply EGR. exact Hk.
  - destruct EM as [R1 N1 S1]. split; [| rewrite (tr_next _ _ _ T); exact N1| rewrite (tr_reserved _ _ _ T); exact S1].
    intros rid r Hr. rewrite (tr_regions _ _ _ T). exact (R1 rid r Hr).
  - intros q. destruct (tr_geom _ _ _ T q) as (M & _). rewrite M. apply EME.
  - intros q Hq. destruct (EGE q Hq) as (A1 & A2 & A3). destruct (tr_geom _ _ _ T q) as (M & L & F & S & P). rewrite L, S. repeat split; try assumption.
    unfold get_stride. rewrite L, S, P. exact A1.
  - intros q i Hi Hb. apply (EB q i Hi). apply (tr_bits _ _ _ T q i Hi). exact Hb.
  - intros a Ha. rewrite (tr_areas _ _ _ T). apply EA. exact Ha.
Qed.

Lemma ER_am st0 st st1 m o : ENTRY_REL st0 st -> am_rel st st1 (Some m) ->
  leaf_of o (alloc_meta st kS bS) (Some (st1, Some m)) -> ENTRY_REL st0 st1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros E A L. destruct E as [ES EG EGR EM EME EGE EB EA].
  pose proof (am_leaf_links_only o st st1 (Some m) L) as LO.
  constructor.
  - rewrite (amr_shadow _ _ _ A). exact ES.
  - intros b. rewrite <- (EG b). rewrite (amr_groups _ _ _ A). tauto.
  - intros rid r Hk. rewrite <- (EGR rid r Hk). split; intros Hr.
    + destruct ((s_regions st) !! rid) as [r0|] eqn:E0.
      * destruct (amr_regions _ _ _ A rid r0 E0) as (r' & Hr' & K' & _ & _ & G'). rewrite Hr in Hr'. inversion Hr'; subst r'.
        rewrite (G' ltac:(rewrite <- K'; exact Hk)). reflexivity.
      * exfalso. exact (amr_new _ _ _ A rid r Hr E0 Hk).
    + destruct (amr_regions _ _ _ A rid r Hr) as (r' & Hr' & K' & _ & _ & G'). rewrite Hr'. f_equal. apply G'. exact Hk.
  - destruct EM as [R1 N1 S1]. split.
    + intros rid r Hr. destruct (R1 rid r Hr) as (r1 & H1 & K1 & B1 & L1).
      destruct (amr_regions _ _ _ A rid r1 H1) as (r2 & H2 & K2 & B2 & L2 & _). exists r2. repeat split; try congruence. lia.
    + pose proof (amr_next_rid _ _ _ A). lia.
    + rewrite (amr_reserved _ _ _ A). exact S1.
  - intros q. destruct (LO q) as (M & _). rewrite M. apply EME.
  - intros q Hq. destruct (EGE q Hq) as (A1 & A2 & A3). destruct (LO q) as (M & AV & FR & L2 & F & S & P). rewrite L2, S. repeat split; try assumption.
    unfold get_stride. rewrite L2, S, P. exact A1.
  - intros q i Hi Hb. apply (EB q i Hi). destruct (LO q) as (_ & AV & FR & _). rewrite <- AV, <- FR. exact Hb.
  - intros a Ha. apply (amr_areas _ _ _ A). apply EA. exact Ha.
Qed.

Lemma ticks_ok_same st st1 : s_shadow st1 = s_shadow st -> s_tick st1 = s_tick st -> ticks_ok st -> ticks_ok st1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros ES ET [T1 T2]. split; rewrite ES, ET; assumption. Qed.

Lemma ALLC_tick st0 t :
  (forall rid sh o v tk, (s_shadow st0) !! rid = Some sh -> (r_cells sh) !! o = Some (v, tk) -> (tk <= s_tick st0)%N) ->
  (s_tick st0 < t)%N -> ALLC (set_tick t st0).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H Ht rid sh o v tk Hs Hc. cbn. pose proof (H rid sh o v tk Hs Hc). lia. Qed.

Lemma ALLC_same st st1 : s_shadow st1 = s_shadow st -> s_tick st1 = s_tick st -> ALLC st -> ALLC st1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros ES ET H rid sh o v tk Hs Hc. rewrite ET. rewrite ES in Hs. exact (H rid sh o v tk Hs Hc). Qed.

Lemma ALLC_ta st sc st1 : ta_rel sc st st1 -> ALLC st -> ALLC st1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros T. apply ALLC_same; [apply (tr_shadow _ _ _ T)| apply (tr_tick _ _ _ T)]. Qed.

Lemma ALLC_am st st1 mo : am_rel st st1 mo -> ALLC st -> ALLC st1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros A. apply ALLC_same; [apply (amr_shadow _ _ _ A)| apply (amr_tick _ _ _ A)]. Qed.

Definition sc_mono_fn (a : Z) : bool := forallb (fun b => (size_class a <? size_class b)) (zseq (a + 1) (47 - a)).
Lemma sc_mono_check : forallb sc_mono_fn (zseq 0 48) = true.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). vm_compute. reflexivity. Qed.
Lemma size_class_mono a b : 0 <= a -> a < b < 48 -> size_class a < size_class b.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Ha Hb. pose proof (forallb_zseq sc_mono_fn 0 48 a sc_mono_check ltac:(lia) ltac:(lia)) as X. unfold sc_mono_fn in X.
  pose proof (forallb_zseq _ (a + 1) (47 - a) b X ltac:(lia) ltac:(lia)) as Y. apply Z.ltb_lt in Y. exact Y.
Qed.

Definition nest_fn (q : Z) : bool := let j := stc_q q in (0 <=? j) && (j <=? 26) && (q + 1 <=? size_class j).
Lemma nest_check : forallb nest_fn (zseq 1 127) = true.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). vm_compute. reflexivity. Qed.
Lemma nest_class_props q : 1 <= q <= 127 ->
  0 <= stc_q q <= 26 /\ q + 1 <= size_class (stc_q q).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hq. pose proof (forallb_zseq nest_fn 1 127 q nest_check ltac:(lia) ltac:(lia)) as X. unfold nest_fn in X. cbv zeta in X.
  rewrite !Bool.andb_true_iff in X. destruct X as [[A B] C]. apply Z.leb_le in A. apply Z.leb_le in B. apply Z.leb_le in C. lia.
Qed.

Section FPER.
Variables (st0 st : mstate) (m : mem).
Hypothesis ER : ENTRY_REL st0 st.
End FPER.

Lemma unk_agree_xfer o stA mA stB mB :
  unk_agree stA o mA ->
  s_shadow stB = s_shadow stA ->
  (forall rid r, r_kind r = RKGroup -> (s_regions stB) !! rid = Some r -> (s_regions stA) !! rid = Some r) ->
  (forall b, is_Some ((s_groups stB) !! b) <-> is_Some ((s_groups stA) !! b)) ->
  (forall rid r off h, (s_regions stA) !! rid = Some r -> r_kind r = RKGroup -> 0 <= off < round_up_pg (r_len r) ->
      cell_read (get_shadow stA rid) off = Unknown h -> ~ grp_hdr_cov stA rid off -> mB (wa (r_base r + off)) = mA (wa (r_base r + off))) ->
  unk_agree stB o mB.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros UA ES ERG EG AG rid r off h Hr Hk Ho Hc NG.
  pose proof (ERG rid r Hk Hr) as Hr0.
  assert (Hc0 : cell_read (get_shadow stA rid) off = Unknown h) by (revert Hc; unfold get_shadow; rewrite ES; intros X; exact X).
  assert (NG0 : ~ grp_hdr_cov stA rid off).
  { intros (bq & gh & Hbq & Hf & Hoff). apply NG. destruct (proj2 (EG bq) (ex_intro _ gh Hbq)) as [gh1 Hbq1]. exists bq, gh1. auto. }
  rewrite (AG rid r off h Hr0 Hk Ho Hc0 NG0). exact (UA rid r off h Hr0 Hk Ho Hc0 NG0).
Qed.

Lemma fm_proj st g :
  let st' := as_fm_st st g in
  s_regions st' = s_regions st /\ s_shadow st' = s_shadow st /\ s_groups st' = s_groups st /\ s_areas st' = s_areas st
  /\ s_slots st' = s_slots st /\ s_tick st' = s_tick st /\ s_next_rid st' = s_next_rid st /\ s_reserved st' = s_reserved st
  /\ (forall c, active st' c = active st c) /\ (forall i, usage st' i = usage st i)
  /\ c_brk (ctx st') = c_brk (ctx st) /\ c_mmap_counter (ctx st') = c_mmap_counter (ctx st)
  /\ (forall i, bounces st' i = bounces st i) /\ (forall i, unmap_seq st' i = unmap_seq st i) /\ c_seq (ctx st') = c_seq (ctx st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold as_fm_st, as_queue_st, as_fm_link, as_fm_single. cbn [get_head].
  destruct (c_free_meta_head (ctx (put_meta g meta0 st))) as [h|].
  - cbv zeta. destruct (m_prev (get_meta_rec (put_meta g meta0 st) h)) as [p|]; repeat split; reflexivity.
  - repeat split; reflexivity.
Qed.
End WithCeiling1.
