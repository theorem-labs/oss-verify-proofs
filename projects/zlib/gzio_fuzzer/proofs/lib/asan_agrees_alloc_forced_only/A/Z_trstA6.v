(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_tr_st7.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 150 of its 274 lines of code are new or changed and 139 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Z_trstA6.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreesTab SendModel BitsModel BitsModel2 FillWinModel TrSmallModel CompressModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_trkit ZA_trrod ZA_tremit Z_trcbA1 Z_trcbA4 Z_trstA1 Z_trstA2 Z_trstA3 Z_trstA4 Z_trstA5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_trstA6 () := KReplay.lz_vm "#$1eI99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00!t3x7tree_id00I47Corelib7Numbers7BinNums1Z!sD/4Init9Datatypes3nat00I45stdpp9bitvector;definitions2bv00K!t-=N02!sD=8positive!sKI3!tx<6option00C!vgj6ZIface3arrC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!u<G1!x[i3Lib5Fcsr05fcsr0!urlA9ZA_tremit2EMC!xl@7Z_to_bv!w_25Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!t-A;bv_unsigned!sp<3pow!z@>Z02C!w8l3Mem7mem_inv!s|m6ImageA5asegs!s}m5Frame5munchK!|I;4list02!|i<4prod!~A/!sF81!z;jP6Z_drep5dl_As!xa=add!t@wb!vEB1!wctwmono!#4dj5Trees>send_tree_loop!t'k9SendModel4upd4!}$@1C!#9J;fst!ueq;!u`$counts!tE=snd!v#u<!w0,ok!#5Z73and!#5[=2le!sB>tC!sy78eq_ind_r!uFi6Common8PropExec6v_addi!#;<@3Sem2w0!#7c@9bv_!#7a$K!#?%C1!sqAD!#9^%_obligation_1K!#9k:!}\n4StepD!#9y&_!tU'add!v?E5alu64K!sN@5Instr5aluop01!#?QH4sext!xky8alu!xm%!v`l8StepFast;sf_evt_ste!#4BjA8Z_trstA6=ast_trip_po!#3gj!#7L+3mkR!u%k6Shadow3SHB!tuocsr03fcvK!#GIB2!yPy7seg_rom!{UHinstr08!uvm6MState2MSK!|QItree02!sSO1!vxD!}u<?!s<2>!t,$!sE+:fetch_word!#Bd<bool!#Bd>!sF$2!tPZ8is_ecallI!x+M0!#4[ADecodeC:d!s-$_any!#3Zu8sf_congTK!uoY>machine_result01I!snY=!sn'!#T~%!{lN5!sRG;branch_cond!#8uJ6bv_eqb!w<~!#=KA6!#;o%!tOu<sf_!v0&pc!#>'mExec3evt!|uB1!#Bv76!#Bv$!#Kz<!wSl1A8ZA_trkit9!xS%_wzC4!tF&9micromega9SatDivModCZ_mod_nonneg!s,&!tw<>pow_pos!sN&!#FV74True!#FW=:pow!sf+!tg4:ZM!s1';!s_%!v&$!#\y=!#N=$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKin!#7p=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!t8E6!sIE7!x:<8B!v<&!sH6!{'-CZ!sT$Checker_sound!sXA=!sX0!sR6!zw&4f!#3Y?opp!{y@1!#_e<eqb_eq!#HWt!#T<,_!#;NN3!#8vu7sf_btgtC:!u\r3STT9ast_latch!}>F6!{6I1!#dw8or!#k&?Z!}$8!tQ33!#:T73not!y;<7eqb_n!y<v>!y</nz!#KYx5v_xor!uS<4lxor!z3m7ZBridgeBinr64!#i+'_lit!t3u6zr_lit!#VZM6!#O]yalu_xor!~GN:!tXzv_sltiu!#6'<b2z!sC=ltb!#oQAbv_wrap!x;u7zr_!zJy;!v2&_b2z!yBN5!why9alu!wj&!t-x6v_subw!x5A8bv_s!x6$!xy<sub!}hyb2z!#alH32!wtN2!szFlow3!#[?y6w!w<$!~_N=!xm|xori!t'y8!#5>%i!yM<8eqb_spec!#Ip;7reflect!#Ze3!#=|+2!s@<1!#<rs9!#<m%mn!t%}x!t%s14astR!s|t8ST_TAILZ".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Local Notation G_BV L := (wz (Z.shiftr (dl_As L + 5940) 3)) (only parsing).
Local Notation G_BB L := (wz (Z.shiftr (dl_As L + 5936) 3)) (only parsing).
Local Notation G_PD L := (wz (Z.shiftr (dl_As L + 40) 3)) (only parsing).
Local Notation G_PB L := (wz (Z.shiftr (dl_As L + 16) 3)) (only parsing).

Lemma st_step_keep : forall f X t mc n prevlen nextlen count mx mn,
  1 <= mn -> n <= mc -> count + 1 < mx -> nextlen = Len X t (n + 1) ->
  send_tree_loop (S f) X t mc n prevlen nextlen count mx mn = send_tree_loop f X t mc (n + 1) prevlen (Len X t (n + 1)) (count + 1) mx mn.
Proof.
  intros f X t mc n prevlen nextlen count mx mn Hmn Hn Hc E. rewrite send_loop_S by exact Hmn. cbv zeta.
  rewrite (proj2 (Z.leb_le _ _) Hn), (proj2 (Z.ltb_lt _ _) Hc), (proj2 (Z.eqb_eq _ _) E). reflexivity.
Qed.
Lemma st_step_emit : forall f X t mc n prevlen nextlen count mx mn,
  1 <= mn -> n <= mc -> (mx <= count + 1 \/ nextlen <> Len X t (n + 1)) ->
  send_tree_loop (S f) X t mc n prevlen nextlen count mx mn
  = send_tree_loop f (sbs_run X (st_calls X mn nextlen prevlen (count + 1))) t mc (n + 1) nextlen (Len X t (n + 1)) 0
      (fst (tree_counts nextlen (Len X t (n + 1)))) (snd (tree_counts nextlen (Len X t (n + 1)))).
Proof.
  intros f X t mc n prevlen nextlen count mx mn Hmn Hn Hc. rewrite send_loop_S by exact Hmn. cbv zeta.
  rewrite (proj2 (Z.leb_le _ _) Hn).
  replace ((count + 1 <? mx) && (nextlen =? Len X t (n + 1))) with false.
  2:{ symmetry. apply andb_false_iff. destruct Hc as [Hc|Hc]; [left; apply Z.ltb_ge; exact Hc| right; apply Z.eqb_neq; exact Hc]. }
  destruct (tree_counts nextlen (Len X t (n + 1))); reflexivity.
Qed.
Lemma st_ok_keep : forall P f X t mc n prevlen nextlen count mx mn,
  n <= mc -> count + 1 < mx -> nextlen = Len X t (n + 1) ->
  send_tree_ok P (S f) X t mc n prevlen nextlen count mx mn -> send_tree_ok P f X t mc (n + 1) prevlen (Len X t (n + 1)) (count + 1) mx mn.
Proof.
  intros P f X t mc n prevlen nextlen count mx mn Hn Hc E H. cbn [send_tree_ok] in H. cbv zeta in H.
  rewrite (proj2 (Z.leb_le _ _) Hn), (proj2 (Z.ltb_lt _ _) Hc), (proj2 (Z.eqb_eq _ _) E) in H. exact H.
Qed.
Lemma st_ok_emit : forall P f X t mc n prevlen nextlen count mx mn,
  n <= mc -> (mx <= count + 1 \/ nextlen <> Len X t (n + 1)) ->
  send_tree_ok P (S f) X t mc n prevlen nextlen count mx mn ->
  sbs_ok P X (st_calls X mn nextlen prevlen (count + 1))
  /\ send_tree_ok P f (sbs_run X (st_calls X mn nextlen prevlen (count + 1))) t mc (n + 1) nextlen (Len X t (n + 1)) 0
       (fst (tree_counts nextlen (Len X t (n + 1)))) (snd (tree_counts nextlen (Len X t (n + 1)))).
Proof.
  intros P f X t mc n prevlen nextlen count mx mn Hn Hc H. cbn [send_tree_ok] in H. cbv zeta in H.
  rewrite (proj2 (Z.leb_le _ _) Hn) in H.
  replace ((count + 1 <? mx) && (nextlen =? Len X t (n + 1))) with false in H.
  2:{ symmetry. apply andb_false_iff. destruct Hc as [Hc|Hc]; [left; apply Z.ltb_ge; exact Hc| right; apply Z.eqb_neq; exact Hc]. }
  destruct (tree_counts nextlen (Len X t (n + 1))); exact H.
Qed.
Lemma tree_counts_0 : forall c, tree_counts c 0 = (138, 3).
Proof. reflexivity. Qed.
Lemma tree_counts_nz : forall c n, n <> 0 -> tree_counts c n = (if c =? n then 6 else 7, if c =? n then 3 else 4).
Proof. intros c n H. unfold tree_counts. rewrite (proj2 (Z.eqb_neq _ _) H). destruct (c =? n); reflexivity. Qed.
Lemma blc_flat : forall s PB PD BB BV c, blc (upd4 s PB PD BB BV) c = (arr_get (ds_bl_tree_fc s) c, arr_get (ds_bl_tree_dl s) c).
Proof. intros. unfold blc, Code, Len. rewrite upd4_tree_fc, upd4_tree_dl. reflexivity. Qed.
Lemma sbF_PD_nonneg : forall PD BV l, 0 <= PD -> 0 <= sbF_PD PD BV l.
Proof. intros PD BV l H. pose proof (sbF_PD_range PD BV l H). lia. Qed.

Lemma counts_mx : forall c n, 0 <= c -> 0 <= n -> Z.lxor (Z.b2z (Z.lxor c n <? 1)) 7 = if c =? n then 6 else 7.
Proof.
  intros c n Hc Hn. destruct (Z.eqb_spec c n) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - assert (Z.lxor c n <> 0) by (rewrite Z.lxor_eq_0_iff; exact NE).
    assert (0 <= Z.lxor c n) by (apply Z.lxor_nonneg; lia).
    rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity.
Qed.
Lemma counts_mn : forall c n, 0 <= c -> 0 <= n -> 4 - Z.b2z (Z.lxor c n <? 1) = if c =? n then 3 else 4.
Proof.
  intros c n Hc Hn. destruct (Z.eqb_spec c n) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - assert (Z.lxor c n <> 0) by (rewrite Z.lxor_eq_0_iff; exact NE).
    assert (0 <= Z.lxor c n) by (apply Z.lxor_nonneg; lia).
    rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity.
Qed.
Ltac fix_mn := match goal with |- context [bv_swrap 32 (if ?c then 3 else 4)] =>
  replace (bv_swrap 32 (if c then 3 else 4)) with (if c then 3 else 4) by (destruct c; reflexivity) end.

Definition ast_trip_post (L : dlay) (s : deflate_state) (t : tree_id) (T mc n1 nextlen' : Z) (f : nat) (R : deflate_state)
    (sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x7 x12 x16 x19 x22 x24 x25 x28 x31 wbb PB' PD' BB' BV' prevlen' count' mx' mn' pcx m',
    ms' = MS (astR L T (mc + 1) x1 (wz mn') (wz prevlen') x7 (wz nextlen') (wz n1) x12 x16 (wz mx') x19 x22 x24 x25 (wz count') (wz prevlen') x28 (wz count') x31 sp gp tp)
             F (wz pcx) fc None m' (seg_rom asegs)
    /\ munch (Wem L) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L s PB' PD' wbb (wz BV') /\ bv_unsigned wbb mod 2^16 = BB' mod 2^16
    /\ R = send_tree_loop f (upd4 s PB' PD' BB' BV') t mc n1 prevlen' nextlen' count' mx' mn'
    /\ send_tree_ok 65536 f (upd4 s PB' PD' BB' BV') t mc n1 prevlen' nextlen' count' mx' mn'
    /\ 0 <= BV' <= 16 /\ 0 <= PD' /\ 0 <= count' < mx' /\ (mx' = 138 \/ mx' = 6 \/ mx' = 7) /\ (mn' = 3 \/ mn' = 4)
    /\ -1 <= prevlen' <= 15 /\ (mn' = 4 \/ prevlen' = nextlen' \/ nextlen' = 0)
    /\ ((pcx = ST_LOOP /\ n1 <= mc) \/ (pcx = ST_EXIT /\ n1 = mc + 1)).

Section STT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Hypothesis LAY : dlay_okA haI L.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 65536) (rt_live RT Σ).

Lemma ast_latch : forall (s : deflate_state) (t : tree_id) (T mc n1 nextlen' : Z) (f : nat) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV prevlen' count' mx' mn' : Z) (wbb : word)
    (x1 x6 x7 x12 x16 x19 x22 x24 x25 x26 x28 x31 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L) m0 m -> wmono asegs m0 m ->
  R = send_tree_loop f (upd4 s PB PD BB BV) t mc n1 prevlen' nextlen' count' mx' mn' ->
  send_tree_ok 65536 f (upd4 s PB PD BB BV) t mc n1 prevlen' nextlen' count' mx' mn' ->
  0 <= BV <= 16 -> 0 <= PD -> 0 <= count' < mx' -> (mx' = 138 \/ mx' = 6 \/ mx' = 7) -> (mn' = 3 \/ mn' = 4) -> -1 <= prevlen' <= 15 ->
  (mn' = 4 \/ prevlen' = nextlen' \/ nextlen' = 0) ->
  0 <= n1 <= mc + 1 -> mc + 1 < 2^31 ->
  evt asegs (ast_trip_post L s t T mc n1 nextlen' f R sp gp tp F fc m0)
      (MS (astR L T (mc + 1) x1 (wz mn') x6 x7 (wz nextlen') (wz n1) x12 x16 (wz mx') x19 x22 x24 x25 x26 (wz prevlen') x28 (wz count') x31 sp gp tp) F (wz ST_LATCH) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros EMH HBB MI MU WM ER OK RBV RPD Rc Rmx Rmn Rpl INV Rn Rmc. unfold astR, ST_LATCH.
  zstep. zstep. zstep. br_cases_s K.
  - apply evt_done. unfold ast_trip_post, astR. exists x1, x7, x12, x16, x19, x22, x24, x25, x28, x31, wbb, PB, PD, BB, BV, prevlen', count', mx', mn'. do 2 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact EMH|]. split; [exact HBB|].
    split; [exact ER|]. split; [exact OK|]. split; [exact RBV|]. split; [exact RPD|]. split; [exact Rc|].
    split; [exact Rmx|]. split; [exact Rmn|]. split; [exact Rpl|]. split; [exact INV|]. right. split; [reflexivity| lia].
  - apply evt_done. unfold ast_trip_post, astR. exists x1, x7, x12, x16, x19, x22, x24, x25, x28, x31, wbb, PB, PD, BB, BV, prevlen', count', mx', mn'. do 2 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact EMH|]. split; [exact HBB|].
    split; [exact ER|]. split; [exact OK|]. split; [exact RBV|]. split; [exact RPD|]. split; [exact Rc|].
    split; [exact Rmx|]. split; [exact Rmn|]. split; [exact Rpl|]. split; [exact INV|]. left. split; [reflexivity| lia].
Qed.

Lemma ast_tail : forall (s : deflate_state) (t : tree_id) (T mc n1 curlen nextlen' : Z) (f : nat) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV : Z) (wbb : word)
    (x1 x5 x6 x7 x12 x16 x17 x19 x22 x24 x25 x26 x28 x29 x31 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L) m0 m -> wmono asegs m0 m ->
  R = send_tree_loop f (upd4 s PB PD BB BV) t mc n1 curlen nextlen' 0 (fst (tree_counts curlen nextlen')) (snd (tree_counts curlen nextlen')) ->
  send_tree_ok 65536 f (upd4 s PB PD BB BV) t mc n1 curlen nextlen' 0 (fst (tree_counts curlen nextlen')) (snd (tree_counts curlen nextlen')) ->
  0 <= BV <= 16 -> 0 <= PD -> 0 <= curlen <= 15 -> 0 <= nextlen' < 65536 -> 0 <= n1 <= mc + 1 -> mc + 1 < 2^31 ->
  evt asegs (ast_trip_post L s t T mc n1 nextlen' f R sp gp tp F fc m0)
      (MS (astR L T (mc + 1) x1 x5 x6 x7 (wz nextlen') (wz n1) x12 x16 x17 x19 x22 x24 x25 x26 (wz curlen) x28 x29 x31 sp gp tp) F (wz ST_TAILZ) fc None m (seg_rom asegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_trstA6 ()) [] "#&cAp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10g001Ug0034S11Q!s%-g003RQ!sG$41S12g004TS13g0052S14Q!s%1g005WS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g006<S1=Q12Q13Q17O1O1O1pB1!tc$>g006^!t[-<!s%Yg0081Q!u%$8]S1?!tx$!tp&@O1S1AQ1<O2g009BQ!tD$:Zf0p,1LfSfIfHfEg00;oS1BQ1;fFO2O7g00<US1C!v?%<oS1Dg00=OS1E!sJ&g00>9S1Fg00>VS1G!tC/HQ1GQ!v1%IO2S1JO2Q1DfHQ1JO2O3g00?4g00@JS1Kf2!sr$Aag00C7S1Lg00CWS1M!v3%O2S1Ng00D7S1O!wx+DWS1Pp,1LO1g00ElS1QQ!s7'Q!tZ&4Q!v$&!s++!tl&RO1S1S!wQ%!s$$2O4Q1LQ1NQ!t1'Q!sv3?!sy-!s%/!s8%!w'$TO1S1U!s}-!t,+Q!tl9!tr8T!tr%V!sl5!ts4g00FIS1W!t#'QQ!s2,!t32!s%5!zd$X!t&%S1Y!t;1S1ZO2O4g00G^S1[Q1NO1O3O3O3fMf3!x/$H>Q1KfNf4O3Q1CQ10fPg00ITS1\fQg00K1S1]fXfNfMfLfKO5fWfUfTfSfRg00LHS1^g00LfS1_!uD+MCS1`fSfRO2S1a!t5$N]S1b!wZ'aO3O:!s=$O:S1cQ1ZfRQ1]fYfO!t6%O5fXfV!t6%Q1^Q!t&'Q1`fTfSO2S1dO3Q!sx,dO3O;g00PYS1eg00Q4S1fQ1^fMO2Q1ffMQ1IO2!s2$Q1^fPO2Q1e!s3&WO2S1gQ1ffW!y9'?!y}/hO1S1iO1S1j!si%eQ1gg00QPS1kfWQ!w&$!sv-Z!tA%ZQ1Qf[!sx$5!xe$!sK$kQ1Qf\!s<,Q1FQ!|u&?Q!t4%lO1S1mO2S1n!|`$QlS1o!~|%RJS1pg00SgS1qg00TLS1rQ13!xx$!{u$sO1S1tg00U4S1uQ1tQ!wf$UWS1v!s4%O2O3S1wO2S1xO2Q1<!xe$<f0Q1BQ1;!sH$S1yO3i201bpB0120S1zQ!tR$!sJ'Q!w\$x!uJ%zg00VJS1{!sG$yO2!sx%Q1yQ1yO3e!s[-E!s/$yO2S1|!sf&g00VdS1}!sx+6g00XHS1~g00Y0S20Q!ub$Y\S21!u9$;Q1wO3O3S22g00ZGS23Q1q!sA$wO3O6!tM&22!tP$<e!z$$[fS24Q1Kg00]ES25p,1Lfaf`f_f^f]f[fZfYfCfBfAf@f?fXO?S26g00^dfR!s>&QfPfO!uC%f[O2S27!s3&]O2S28!u]-!#3&=!#3#$!~u+S29!~x-2S2:!sz&_O2S2;fN!s|@?!#4v6@O1S2<O1S2=!~l1!t1'>!sz7!|,$S2?!t>?2<!u%%@!sp'AfMfL!sX=?Q!#4\2UO1S2BO1S2C!tf5DfK!sr+f^!|H/S2E!s@'IO2S2FfJ!s6%g00`8O2S2GfIfHfG!v[&\O2S2HfFfE!v]B!wD3IfDOOf@!s\'!#6|:!w>7!v4$1S2J!uO/S2KO1S2LO1S2MO1S2N!t>,S2Og00aKS2Pf?O1g00b_S2QQ1!x&$Rf>g00cAS2SQ1KO1Q1u!~G$9O1S2T!#4W,!t`+!s//hO1S2!w3$!#9w3S2WQ1vQ2TQ2W!~j$2Xg00d_S2YQ20!t5$AQ1GQ2VO1S2ZQ1vQ1AQ2ZO2O3!sD'^!s<&!#3T%2[Q1wO4S2!#5/$6O1S2]g00eKS2^g00f_S2_!}I$!s+?g00gL!ut&`g00h9S2aQ1<fDO2S2bQ2`O4Q!s8$Q2AO2S2c!s9-fOO2S2d!sv'`!sO'GO2!sL$S2e!sQ+BO2S2f!tO1!sW&fKO2S2g!sY&h!sl';O2S2i!t'4HO2S2j!sS$O4!t,+RO2S2k!u\7!t3'LO2S2l!t3&m!st'!{-$n!sR3H!u7+o!t0+QO2S2p!t&8Q2F!sW+q!s9'>O2S2r!sP31yO2S2s!u5&S2t!u:%R!wl=!tb'MO2S2u!t4&v!t4'7O2!sO3I!tZ+w!u3+A!sM,!u02E!sT&!sO&NO2S2x!sy3FO2S2y!w:3CO2S2z!u&>Q2D!tZ+{!s9':O2S2|!t03GO2S2}!sR&~!t1+PO2S30!v/9JO2S31!sY%32!t,'?O2S33!tW4!v3+3!u8$!wC$35!#3{5?Q!#35+S36O2S37Q!#33$Q2Rf>Q!~y&O7Q1{Q!#Kd$2TO1S38O1S39Q2aQ38Q2XO2S3:!#=,$39g00h[S3;Q1KQ2OO2Q3:O3dQ1{g00i]S3<g00j=S3=O2S3>!sZ$!s9$]S3?Q2XO1Q3=!sW%!tA$Mg00k]S3@!#IZ$3AO1S3B!tI$AQ1OQ!s?$Q2\Q2]O4O2S3C!tW&Bg00lIS3D!s{&CO3dg00m:S3EQ!#L}&nVS3Fg00o^S3GQ2^!zZ=!w]7EO2S3H!yj&!#34%30Q!~i%!yD+!}7'!#91$`O2O2S3I!sr-n!z++S3J!t%&SO2S3K!tE1v!so0^O2S3LO2Q2wO4S3MQ!~r,qQ!}D4f0O2S3N!y/&O!{C'!}CAx!sU&PQ2jQ32O4Q!#5,9!#<E+_!#Eg1!v:%dQ2~!t?%b!sf1{Q2|Q!#4$$!#3v'hQ33Q!zz'S3QO4fAQ!zX%@!zX%?!zX,O2i211tpB0121!#Bq$f0O5Q24!z>$6Q!{`$!{>9Q1uQ!#;154!#;@3!s%%:!|6%R!#;72!|O'S!#;=%3SO2O3S3Tg010eg011Q!#;<+17O1S3U!#:~%3U!sQ%VQ2[!#<o&SO1S3!#JH$4Q2U!t&%XQ1vQ3WQ3X!sW%YO4S3ZQ2]Q2^!uY&!{8%12CS3[Q1;Q27Q1yO3S3\!#?T<?Q2K!t/%]O1S3^!uC,_O2S3`!s`7?Q2MO1S3a!sS,bO2S3cn010!s#$20000S3d!#3R<!#3B'3TO2S3e!#3B&Q!#3=$37O2Q3eO3dQ!#3$&Q3?Q3T!~{/!~c5!v/$!~c%f!~c'Q3D!s^&f!~^$130S3gQ1<Q3FQ!~Q53JQ!}++!|a&!#:U'!zH%f0!zG=21y!zG$2!wT%Q!wO,qO3g014LS3hQ1;!zN$1Q3W!s2$YO3O3Q!s?+!w9%2]O2S3iO3!vt-101Q!u:$51Q3\Q36Q3_Q3bQ2]!y1$YQ1{!u}$_O2!s1'bO2O9O4!sU$<!vT$!~h$!vr'!tn%H!y?$f0O3!sK$!sA-3L!yZ&jf0!u8$6QS3k!|h$!#LO$efdfcfbfa!#LU%GfFfEfDfCf\O?!#6NEo!#66+K!#66%y!#3h3d!#45%l!#5V/cO2S3m!#>R-3I!#=M2VO2S3n!tG7`Q30!s}&o!s}0a!#4e$m!sj+UO2S3pQ!#@MHp!sz&qQ2iQ2vO4Q3H!sK4!#600b!#607kQ32!t?%}!sf1!#60$h!tm+!|O$!#8<&3P!#6:-O4fD!zH%f1Q3`Q!}Y3Q2PfC!{/%B!{/-3i231KpB1123f1!yA18!x~&sg017dS3t!y+$8DS3u!sL$j!yX+f0Q3tO3!#U6$f0g018`S3vf^!#UW$3wg019=!s5$g01:XS3xfXQ1JO2S3y!#X8%X!#YG&!s>&z!s4'DfZ!#aY$2!#dQ$!#dW%3{g01;IS3|!#XB,lO1S3}O1S3~O2S40Q1k!sj$HO2S41!sx&3~!#Y3%^!#Y#%!sS%2O2S43!t2044!tS'!sg$5g01<1S46g01<MS47!sc%f1!uq$000i242Ha!u}$4S48Q45Q46!si&4!u7/!sF$9Q3x!#Wl$fYO2S4:!up%4;!sX':O2Q!u~-!sR&[O2!v-74<Q!v%&mO2S4=Q!uf+1m!uf,n!s\3>!ts&!uC%1m!uC,!u='?!u=0!sh0!sF$@!tF'IO2S4A!tF-I!tF,J!tF3B!tF1I!tF5C!sH&3z!t>1DQ11Q1[g01=1S4EO1g01=]S4FQ!s3&>=Q11f1O2S4Gg01>[S4HQ11!sB$?9S4Ig01?]S4J!s;'@HS4Kg01@gS4LQ4Lg01AGS4Mg01AgS4NQ!sQ&Q4KQ!sG$Q!sB$BKS4O!sB;oS4PQ11g01CZS4Q!u&$^O2S4Rg01D=S4Sg01Dd!s>$5O2S4TO4g01EGS4UO7S4VQ!t&9Q!s}$Q4Tg01EgS4WQ!t'&ZO2O4Q4UO7O7S4XQ2QQ4LO1Q!u59!t+@g01FN!s-%G1S4Y!t?$!t4%!{n$ZQ13Q3}O1O3S4[O2S4\Q4SQ4T!tO&!u1CQ4WQ4[!t|+O8g01GT!sY,MO2S4]g01H6f0f2!#:i$Q3t!#:j&g01Hhf0f2O2Q3t!#>%$IT!w%%f1O3O4S4^i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!z<$8!sr$!#eZ&0O2S4_Q1kf0!#ev%S4`!sE%g01J3Q42O1S4af1!{V$f1!~J$!|508f0fgf?O2i297__arith!tF$9i2:7__sat32!s7$:i2;!s7&3!s7$;i2<!s7&4!s7$<i2=!s7&5!s7$=i2>!s7&6!s7$>i2?!s7&7!s7$?i2@!s7&8!s7$@i2A!s7&9!s7$AQ3yQ3{Q40Q44Q48Q49Q4;Q4<Q4=Q4>Q4?Q4@Q4AQ4BQ4CQ4DQ1[!|~$Q!}-,JPS4b!x1&!}#%!z;WQ!yc&R!ycIR!yc2Q4]Q4^!xc%!xW%!xN%!x=&4a!}=$Q43O2f0!wI%!w>%!w3%!w$%!vu%!vj%!v_%!vT%!vI%O4S4c!#g@$3<Q3w!zB$Q!#mS%e!s='vf1!yP%d!sF&CQ11f2f!|C$e!#5]&f!s>&1f0O3S4g!sd,2!#4p$h!sd$S4i!sX%Q4i!sX&3f2O3S4j!s>%g01Jn!t@%f1n20!#>:&12!s-%0i2B1m!{C$Bi2C1n!s1$C!u+&4f!zd$B!s+$Cf0f`!|X&S4k!t=&`Q1^O3S4lQ1o!|x%!s+$CQ1!sT$\faQ1]fhf^f]f\f[O5S4mfg!#Db%0Q!#q-1c!v9%n!#q--4n!#r$$Q!#q{$bQ1]fi!#EA%\O5S4ofhff!sx$1!sv3d!vK%p!sv0pO3O;!}},!#pA$f2!#pr&!#FZ/kfjfifhfgf3!u$$MfLfKfJfIfb!#FZF3PQ!#ax0YO2S4q!#Fd%l!#Ee3!#Di%4r!#Ee/i!#3b$s!#Dm7ff!sD%t!#Fv2\O2S4u!#Ez83!#Vm$S4!#VM0g!sq%w!t7-k!sO&x!s~+[O2S4y!#G2%S4z!#`\GWO2S4{!sr&|!tC03!#Fp$!ti+K!sL&}O4Q2g!su8!#G_+h!#G_5S4~!tD&XO2S50Q3o!v5%!v'2{Q2|Q3q!uO+ZO2S51!vI4r!s{%52!#G}+S53O4O4fJQ3`Q2PfI!#Gg$H!#Gg0D3Rnl!|I$Di2E2O!#Gu$Ei2F2ER!s2$Fi2G8nextlen'!}0$G!|I&_Q1\f`Q1]fg!|G%fZO5S54ff!#N'$!{O$!{R1b!#?/$55!{S/55!|K0aQ!}4,!si6c!si&6!si06!|>0!sI&7!#CH&!|C&uQ1NQ1`fe!#6F$1N!u?&cQ1\fdQ1]fk!#u`&O5S58fj!|d$f!tT2f0O3S59!tL+!s6%:O:O3i2H1p!vC$Hf2!$&[,!#re-?!#YR$5;!#W<%5<O1S5=!#I}&!#|[$5>O4S5?g01KNS5@feO1!#wv%0fbQ1\fcQ1]fj!#w]&O5fifgff!uQ$!vP05?O3S5A!vI-!s7$B!w7$!v0+f!v0,!wJ$eQ1]flfb!v,%O5fk!#3h$!t+&59Q5:O;!u_+5?Q5@ff!tr%!sg$dQ!v]45AQ5BO;!#|-&pQ1qQ1rQ1tQ!#}6$5=Q!#}1$5=O2O3S5CO2S5DO!#}155=O2S5E!#Nt&S5F!#}+55D!xd$5FQ!#}#$5EO!#}#&5EQ5E!#}#0|!sV'!#|o$!s3$6Q1~Q20Q1qQ!#|`'5CO3O3S5GQ!#|['!s9$!#|[&5GQ5E!#|[$!#`j&!#7L$mfl!#7P$Q1^fffe!$'i&fKfdO?!#4L<!s+$3!#V~+4y!#7@%!#m$&!#4Y1kO2O2S5H!#4=7fh!sD%!#W#+S5!#fH&!|A$K!tQ7`Q5!#W&%5LQ4sQ52O4S5M!s^&]O2S5N!#6j&5O!#6jA4q!sq&PQ2sQ4r!#5K5!#6@3j!#6@65QQ51Q4x!#66$d!si1{Q2|Q4}O4Q!#9U'4v!#5s-RO4S5SO4fL!#5v%K!#5v$J!#eKA!s/5!#}v7!s%'5<!#eP,5TO!#ec25!$5v3S5V!#ev%5V!{n%WQ!#z015;O1S5X!#yr&GQ!sl$!#z56GQ!tB$2O3Q5CO4S5Y!#ea%!vK/5JQ!xf;!wN%5!#t?&S5Z!xn'Q!xa+Q2RQ!vh&!#e\2?Q!#f%+O2S5[!w/7!#e@15WO2S5\O!#e@1`O2Q5\!#e@25W!#e@@!uf$O4O2S5]O!#e@,!s^$5]!su$!#ps%!#e>8!s+53q!}A,u!}A&!z;'5L!|{0l!|{%!sx+`Q4s!}/-_!|O&_O2S5`!t31O!so0j!so%a!|=%5K!#`sH5!#w/%5b!|x$v!#3;-!xP2!|x+k!|x8cQ4y!|\$!#s>%!si/!|x$!y$+!s:$4|!|x/dO4S5eO4fMQ!xo%L!xo%K!#hb-!#o~%5GQ5Ef0O5!#8t<>!#8t&>!|+%fO2S5g!#8t7>O2S5h!#8t+i!#8t6g!#8t$i!#8t&h!#8t+hQ5h!#8t3g!#8t-g!#8t:f!#8t$j!#8t,f!#8t-jQ5h!#8t6n!#8v&Q1^fgfffP!#8v'eO?S5!$&,05_Q!yO25ZQ!y=&S5l!y@1!wJ@!#5DH!#5><1s!#4l&m!#5#4n!s95o!#5:&o!x4%p!#5:21@O1S5q!#4w,n!#5:<m!#5:&fO4S5r!#5:6!vH-5!#kf&5hO2S5s!vB2S5tfM!#4y3!#4|$]!u:/uO2S5v!{89!#5%0pO2S5w!#5%15[O2Q5w!#5%3p!#5%Ar!#5%'x!#5%/pO1Q5x!#5%V4x!#5%'5N!#5%$!~D+5P!#48/m!#Lw05a!#4~,y!#4~%`O2S5z!zU4HQ4vO4S5{Q3N!#4oH4!$-]$Q2sQ4|!#={5!#4l3l!#4l7|Q4uQ5!#nd%!$2L1!#>f$!#6T&!tz%L!#4l-}O4S5~O4fNQ!xZ%M!xZ%L!#4l6jQ5h!#}l,5kQ!yb$!y;9!}%4?!|u-!|x5?!s%:!sG72VO1S60!},3!s$9S6!s962!}V&62!}V$63g01LmS64!}56!sf$!}P'3Q2=O1S65!|J31!u[;!s;'3}!tQ16!td3!s=%7Q1vQ65Q67!th%8O2S69!~Q&!}q;!tS+4!tM3!$?M0!t;3:O2S6;!~AF63O2S6<!~A3vO2Q6<!~A363!~AA!uE$!~A$6=!~A/!s^$6!s^$!#~Y=5yQ!}4+5{Q!#560!{0$!#~Y$!{/<2!#}z%5vQ21Q65Q1;Q68O3O3Q6;g01MYS6>Q5uQ6:!wO$8!#}[%!vL%?O5O4g01O4S6@!#:n4!#|w+iQ1^Q5=Q5>f`f_!#V@&fXfW!$Qh&!$JG$!#M='J!$Eq$fFf3f2fCfBf4Q3xfb!#t%$6A!#^j%b!#t$0fd!#sx66B!#to+aO2S6C!sl&D!s_&6C!#to7cO!#to76E!#h:JQ!#h51g01PSS6F!#h:UQQ11!#Ri$6Gg01Q7S6HQ6G!#hJ&!szW6GQ6H!#p>&G!$Ri$6IO2S6J!#iIG!sf3hO1S6KO2S6L!#pA+!#i^;g01Q^S6MQ1C!uQ%Q5=O3Q!s7/6I!#h]&!s4$KO3O2!#j+PQ6AQ6BQ6DQ!w{]Q!wv^>O2S6NQ6HQ6N!vrIN!vr,2]!#v$'S6O!#mH=!vR,>Q5>O3S6P!s7,2]O3S6Q!vVw1!vY5G!#p`+I!u]9!#pw9!#y=CQ4S!z&'j!v6-RO7S6S!#y;^!s|%g01R8S6T!$\P&!#xu/6RO7O8!wF;!#w0$S6U!tk$eQ4_Q1ff0!tv%2S6V!#c1%!t'&!#v|$ff!u?&!#v|/S6Wf0fpfHO2!wsqp-0!{N[6O!s@:g01RVS6X!sB7f2O6!#ugC6H!#v<+!#31>i2I4__p!#{9$Ip-0Q6MQ6QQ6Mf0!{O&!#g,$3!vn&12I!s@'fp!s?%1!vnMf?f>OdOBOBi2J3sfE!s=$JOB!s-%!s+$!s:%F!t`$D!s+$E!s+$Ffaf0f>f=f9O!t;%3i2K1H!s1$K!s7%!sO$3!#>`&sQ3=!#et$!$3q4=!$3q+Q3wQ!#ws1=!#ws44d!s=$g01S:S6YQ4e!$p~'6ZQ6YQ4gO!$5S&4h!sR$S6[!#wX%6[!sH$j!sY'g01SS!#wQ>!#?#$i2L1x!s1$L!t]&6Z!wJ$!wP%LQ4k!s~$lO1!#hR+bfa!#k[-!#w?%!#w0,b!#hI+:!u|&Hf>!#k++3<!s+$v!sp%S6\Q6IQ6K!$8Z1!sL%6\!#5_$!sC1O4S6]g01T4S6^fbfaf0!#Tc'!#oV'!#oG+faQ!#k1-6]!#nQ-6]!#o<%!uW+cfb!#k&-bQ!#xd,cQ!#ju3!uP7!si$S6_!uP?_!uP;`Q6^!u,$1!uK%!#p|3!#qi%!uF+`!uF0`!#pq$!$j`$1UT!#Ox%dO2S6aQ3m!#Yy5g01W0S6bfe!sM%cO2S6d!{$'!#||$f!$2f$C!#O/+6bf0!$iX%6!x7$eO2O2Q6dO3i2M1z!sd$M!sd&c!sd6ef0!sX+!sS'{!sH0dfc!#7/$fO2!t9&3mO2S6gg01WNS6hfcg01Y3S6ifcQ3xf]!#DN%j!#E<%]!#E<1_!#DE7k!#E<+\O2S6l!sl&m!#E<&l!#E<7^O2S6n!sx8oQ!$>3+:O1S6pO2S6q!$9p+6pO!$=x0!sH%r!so3s!$9{/6p!$9{36t!$;C/!sh0!sF$u!#>Eq!$7^DV!$6\G!$7Z$ZQ1;O3!$8e+6v!#=EDw!s`$`!$&V+1O2S6x!$5/$6r!yI%y!#=40zf0flfD!#=4N!s+$!$0_&2O2O6Q6eQ6hfdQ6ifdQ6jQ6kQ6mQ6oQ6qQ6sQ6tQ!w5s!#AX,!v9G!#OH$VQ!uu3|f0fmfE!uub!}w1!v+$!#e>$6fO3eQ1~g01ZLS6}Q!#3q$3S6~g01[8!s6&!sj,6~Q6f!#e06!$/J&!#7b&!#P`+a!#v}C2v!#^_+!$^5&!$'|&52Q5I!#]$7feO2S70O2S71!#^e'Q4!$O^04rQ4t!$'h$51!#vC&72!#^X8!$/1'6aO2Q4xO4S73Q3!$+>3!#^U1g!#^U674Q4{Q3l!#Uq$!$1]1!$,M$oO4Q4q!tJ'}!#^U,75O4O4fIQ3cQ2PfH!#VI$G!#gtD!#]G4!#[i4!s2$!$%U&O1S7!#[P3S77!s958!#]I%78O2O3S79g01\VQ6}!#g{,sO1S7:!#]Q+!sn$!#g{,!u#%SO1O1!sK-6!sK&3VO4S7;!#h,/!wq5!wX/7!$pw&6dO2!w3-!v^+!#]B2?Q!$\^+O2S7<!v}7!#\j179O2S7=!#v02cO2Q7=!#\j279!#\j@!uU$O4O2S7>!#\j-!s^$7>!#h,>!$5}:4|Q71Q4}O4S7?!|G,4~Q3N!$4f,!$3v'!uk%!$3v5!#e>&1~Q6}Q70Q6aO3Q6d!#s7+g01]BS7@Q6d!#s</!{f&!#sA%!{t,3S7A!{y$!#@H5^`S7Bg01_=S7CQ6bff!~/%D!sf-!wj$!$,^+7!$,^07BQ7C!#@X&dO2g01_Z!x^'!sg$S7G!sl'HQ7!$-$$1!sE,Q!#L8%!u4&7GO3S7IdQ7IQ3u!s@/!#A:1!tG/!#A&'gffO2S7J!#Y#$!tE%!sV07J!tg/KO1S7LO2S7M!#A|+o!y9$D!t>8f0!v71Q!s_/{!{t$E!#BL'!s^&DO2S7NO2Q6hQ7Dg01`@fffeQ6iffQ3x!#B4%S7O!#<~%_!#BT1a!#AZ67PQ3xQ!#Av%S7Q!#@O&n!#BJ7`!#``87R!#<iG6{Q6|f0fofG!#;I\Q6ifeQ7OQ7PQ7QQ!tIKwQ6zf0fnfF!#<l]4O2O6Q7Gf0O!#>0$K!xH&7H!y306c!{]3SO3eQ!|y&!s@'g01aZ!s80O6!#=T$c8S7TQ6d!#{j+7AO3S7UO3S7Vg01cd!s^$t!s>$!#=e'7VQ7S!#=e6!$F3+e!$F36!#4?9!#4-1!#7B$!z?$!#46K!#{pB!#:z1!#qF$C!#:K2WO!#:^3X!#:^&!$oa$7YQ2YQ7T!#:9%!#:T/WO!#:T-!sA/2B!sA&7AO4S7Z!#:J/!v-KE!v-9!#:J2!u`'2LO1S7[O1S7\!#:Z-]!#7m8!#:Z0YO2S7^!#:Z17<O2Q7^!#:Z3Y!#:ZA!$o~'7_!#:Z/YO1Q7_!$1dWl!#D$+1!#D$%!$8_,5a!sT'`Q4w!#Ck+!$/1'!sP&|Q5I!$9E+!#Ck%`!#;u85LQ4t!$;j$7a!$MW5!#Cc1i!|z-!#Cc+bQ3NQ3q!x2%!$1k1!#{:$x!#Eb-4r!#Cc-c!x_$KQ!x0%J!x0%I!#<w87TQ7NQ7UO3Q7!$10@2]!#<m%2]!{G%dO2S7e!#<k03i!#<;+f!$0}57!#Ub$7f!#9I%3i!#;l%<Q3i!sd$!$0}0!sV&!$0}$!s3$!$0}67dO3O3S7g!$0}+!s9$!#44'gQ3i!#446l!#46'!#Ze$!#tY+c!#44'!xV5!xE/7b!}+'MO2!wx$S7h!w{%!wNB!#47H!s;+!%KX,S7i!#4,4j!#4,&j!wd%k!$0`0I!#4,,iO!$0X:1X!#4,&dO4S7l!#GQ0`!$SMF!xA%!{+%m!{p'Q2lQ!v54!#Gb4!#4-0n!z|9!#4-0kO2S7o!#4-2]O2Q7o!#4-3k!#4-Al!#4-'p!#4-/kO1Q7p!#4->!$Fu:3OQ4w!$Fd15Q!~b0!#=6%bfhfgO2!#CI-qO1S7rO2S7s!#P='t!$/n$5R!vc$LQ!vD%!$B24!~B+!{b$!#H0/eDQ3i!zn%!#G]5faS7uQ2Tg01gHS7vQ2]Q7r!#4K$S7w!#a30Q7L!#Dz3!{<$!s^$!#`U$O2Q!s]+!#`W0!sQ-Q7L!t1'x!#E;'7MO2S7yQ6hQ7Lg01geS7zQ7K!#?~&!tD9Q7y!tE'xO3eQ21!|u$;g01i>S7{g01ifS7|g01jRS7}Q3iO1S7~Q7}Q7M!%U-$S80g01k:!vG'!t<+80Q7x!$OE?!$%\%!$OD6!y;;7m!y;/!xQ/S81!xT>!#3H6!$0q1!#3W:!#3`-!s/$!%2M$S82!#3Z,83!#3m384!s955!#4$%85O2O3S86g01lWQ7|!#3g%!$=\-!sf$!#4&,!#4E,!t<$!#AL8!td$2O3O4S87!$L0A!$QN&Q7wO2!$/a,!vh&!#A;5?Q7[O1S88!uK+2S89Q!$KqD86O2S8:!#4'2nO2Q8:!#4'286!#4'@!uO$O4O2S8;!#4'-!s^$8;!#A3D!$D;5P!$D;'8<!$<dB7mQ5I!$JD15c!#4X8ifh!#4X-O1S8=O2S8>O2!$JE,5dO4S8?O4fMQ!vn%!$Ip=!}\'Q7{Q7|Q!}E&s!}E%Q7w!#4p/mCQ7s!#@'/6K!#@'%6K!zC%@!#Um7Q6bQ8=!sK$S8AO2S8B!#5#2rQ!#o56!s}$2Q!sU+!#nP2Q7r!sJ&S8C!#4o+sO2S8DQ6hQ7rQ7zQ7q!#4j56bQ8D!t0+C!#d_$Q6}Q7s!#@q+8@O3S8EO3S8Fg01n`!ux$t!s>$!#4L+FQ8C!$Ju?!#dq%!$Jt/!y\<8<!xm1!#6b,!x^%G!#7Z%8H!|w/!x`?Q!$YLV!s/'!$@`$S8I!#424!$=\3S8K!#4E&!y$&LQ2Y!#b++!$Y5-!sd$!#4$9I!sA&8@O4S8M!$JyA!s+0!#AG&8B!%5D&!$Tp&!vN7!#AD4!#4?+S8NO2S8O!$?oE8LO2S8P!#4B189O2Q8P!#4B3L!#4BAM!#4B'Q!#4B/LO1Q8Q!#4BE!$?r,!s+%3O!$J$&!yr<!#3m'jfi!#3m2R!z0%O2S8S!#4}B4!$JU25!$dX/Q8RO2S8TO2!$J;,5}O4S8UO4fNQ!w6%!$If=!}\%8>Q8EO3Q8B!#4R'!#~0,ifhO2S8V!#~0711!$wp0o!}_+!#Xi$!$A6+fO?S8W!v}E!z92!u_$!#Be$S8X!zC&!wE&!v_0!uiC!#ax0!uT%8V!$$86!uK,!t~[!v[,!xo$S8Y!v[7S8!$r4$!uJ/S8[!yl5!#E\'!udU8V!|7$!#9;$0fhQ1\fiQ1]fp!$'}&O5S8\fo!$Fd,!u4%f0!$'i<f0!$'h7!$uX+jQ1]fq!$GU&O5fp!y-'!t-,1!v29]!sE+!t16S8^O;!uB$!x1&f2!sM%i2N1cn0112N!sR,_!}K&8_O2O3!$xf$!$x`$!$6G%0fgQ1\fhQ1]fo!$,X&O5S8`fn!$oS,Q6IQ5>!uU-iQ!vQ3!sH%;!#j]%!tE%5>O2!|x&!$6F%!tC1!t44KQ2]!t4A!sH$!t412]!t43!u}$001!%KN$f7f6!#et%0!vX/!{c/!vT0a!vT'aO2!$2[%!sY+Y!sY9b!~f4p!~h+!#WC$R!~h+g!%'XF4}!#^3+!%K4&!$XF&5b!~y0n!|$%!}<'5H!$Zn+8!#D'%faO2S8d!}mNkfjO2S8e!za7!}j-^Q4|O4S8fQ8X!#EqCaQ5L!$hL5!#_53mQ!#_54!#FC8!tt$!#9T-!sV$4r!tV%!%hF1!#_Z$vO4!$a},!%KJ/S8gO4fO!#3Z%N!#3Z$M!#3Z5!#Bv$8W!t-0!#5o-!#4r18b!#4k5S8h!#4n;Q!$\Fn!sV5!#\i3!s$=S8!#]>48!#]>&8!#]>$8kQ!$\C78!#];,!$\;/!u87!$[r98lQ!$[r$8l!t:%mO2S8n!#CJ%!va$!$Z{$!#8Q4!#B20kO2S8!#\S28OO2Q8!#\S38!#\SA!tN$!#B2$!#\S/!s^$8!#\S$!$Z{<8cQ!}A+8f!}568e!#3k6!yY3!zj$!$[M$!zi6!$[M08O!$[M+8m!$[M%Q6>Q8N!$[H%8mQ!$[=$Q6@!#@R3!$[9+jQ1^Q8Z!#5d4!~}-faf`f^f]Q8TQ3ifY!$[U,R!$[U97f6fDfCg020?!#>p&qg020aS8r!#7Z$!s=$3Q8YO2S8sQ8eQ3<Q!sC+lfkO3S8t!#9V%kQ1\flQ1]fs!u9'O5S8ufr!#7>&!u>$]Q8^O:O3S8v!#9h%mQ1]ft!#u-&O5S8wfsfq!s\%!#=P+2!#>X=2!#>X7;S8xQ1eQ!%4?'!sS%3!#>A8yO!$L`&!#=E&!#R-$1fmflO3S8z!u_1!uP3!#=E'S8{!uP+!uA3!#=H%S8|Q3xfi!#}A$8}!#}}%i!#}}1k!#}868~!$AS+hO2S90!sl%9!$@X&90!#~/7jO!#~/792!$Zl[!$UxWR!%Hx/S93!%H{F!$_,'!%H{@!xW+6IO!$]uQ!#@Y-i2O1e!s1$Of0O1Q6YQ8zO1S94!xpB!#B%&S95!xp=!#B+$S96Q8}Q8~Q91Q!wJu!vuJL!vuRK!vu_!s+$Cf0O1i2P1rn10212012P01021112O1112Cf9f8!#Di&!s+$PQ8qQ!#4,-8tQ8vQ8x!$`<+8y!$cy18y!$cy-8y!$cy'!~?28zQ8{Q8|g021DS97!sW&6I!sv26I!sv$S98!s7-KO3S99O2g021^S9:Q98Q99!#GN%!zA$3!#@M%!ux/!yj%94Q95Q96Q!tB,K!tB3K!tB&;!s7-!tB$<O2Q97Q9;Q9<!t='K!t=:!w7$!w2o!#6C&!#M?69=Q5>!w=+9=!$da$9>!w><Q9:Q6PQ6Q!u=&!%,t$!vRL2]!t>/2]!t>&?!st&2]O2S9@!v4f3xfcQ1JO!&B_&c!#7P1e!#6Y5!#7M+bO2S9A!sf-Q9A!#7J7d!#7J7!$4y<UQ6Wf0fqfIO!$clN!xR>9>!xX+fpfoO3S9B!s5&o!%T}$9CO2S9D!xA>7Q6QQ9DQ9:Q9BQ9Cf!{oI:Q9?!s]$!wwff@f?OdOB!#Pd&bO2!$7P,8Gg0228fifh!$fpK!$khp!$fi93O6O7!$T}+V!$PnB!s+$IS9E!tq'eQ4_f1O2Q6x!$P~-!s+$IS9Ff0Q1ffpQ1jO2fpfHO3!yMMS9G!$o3G9EQ!t7%kfoQ1ZO2fofG!t7QHO4O6Q8Ag023S!wm$9GQ!s<%!$gb&!s-C!s+$!$h&'!$gS$!$g_2!#WZ10!$iQ%!sP%0OB!sr'!#Vd0!&HA&\fZfYfX!&HA'>fWO?Q2^g024n!sP$^Q1Qf]!#S2+!#HX&!#VC%ZO2Q2H!$}<2Q27!%{i%!t#$OHf!&FR%g026DO2Q2Pf>!#KC$=!#S--ei2Q3Rmc!uQ$Qi2R2R!%`@$R!s+$Di2S3Rcl!s3$Si2T3RP!$k5$Ti2U3RBV!s3$U!}0/i2V2WM!s2$Vi2W2M!sD%Wi2X2MI!s2$Xi2Y3HBB!s3$Yi2Z3EMH!s3$Z!s+$Bi2[2f!tc%[i2\1!~,%\i2]2t!%Ta$]i2^2g!s2%^i2_2s!s2%_i2`3x3!$nj$`i2a3x29!s3$ai2b3x!{e&bi2c3x26!s3$ci2d3x25!s3$di2e3x24!s3$ei2f3x2!#Nb$fi2g3x1!st%gi2h3x1!|a%hi2i3x1!st%ii2j3x1!sZ%ji2k2x!sL%ki2l2x!sK%li2m2x!t@%mi2n2!%m#%ni2o3wb!&Q8$oi2p2!w%&pi2q2!vP&qi2r2!wN&ri2s2P!s>%si2t2m!$b1$ti2u1!x3%ui2v1f!s1$v!s+$Gi2w6curle!xZ%wi2x2n!tO%xi2y2!x~&yi2z1T!s1$!$g-$1i2{1s!s1${o").
Qed.

Ltac ast_fin s t T mc n1 curlen nextlen' f R m0 ER OK2 :=
  match goal with H : EM ?mm _ _ ?pb ?pd ?wb (wz ?bv), HB : bv_unsigned ?wb mod _ = ?bb mod _, MUr : munch _ m0 ?mm, WMr : wmono asegs m0 ?mm
    |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply (ast_tail s t T mc n1 curlen nextlen' f R m0 pb pd bb bv wb); [exact H| exact HB| eassumption| exact MUr| exact WMr| exact ER| exact OK2| | | | | |] end.

Lemma ast_emit : forall (s : deflate_state) (t : tree_id) (bfc bdl : arr) (T mc n1 : Z) (f : nat) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV prevlen curlen nextlen' count mx mn : Z) (wbb : word)
    (x1 x7 x12 x16 x19 x22 x24 x25 x28 x31 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  rw_cells asegs m0 (bv_unsigned sp + 8) (ast_slots L) -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + 65536 <= bv_unsigned sp -> bv_unsigned sp + 160 <= 2^47 ->
  ct_readable (Wem L) m0 (dl_As L + 2748) bfc bdl 39 -> bfc = ds_bl_tree_fc s -> bdl = ds_bl_tree_dl s ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get bfc i < 65536) ->
  0 <= curlen <= 15 -> 0 <= nextlen' < 65536 -> 0 <= n1 <= mc + 1 -> mc + 1 < 2^31 ->
  0 <= BV <= 16 -> 0 <= PD -> 0 <= count < 138 -> (mn = 3 \/ mn = 4) -> -1 <= prevlen <= 15 ->
  (mn = 4 \/ prevlen = curlen \/ curlen = 0) ->
  R = send_tree_loop f (sbs_run (upd4 s PB PD BB BV) (st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1))) t mc n1 curlen nextlen' 0
        (fst (tree_counts curlen nextlen')) (snd (tree_counts curlen nextlen')) ->
  sbs_ok 65536 (upd4 s PB PD BB BV) (st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1)) ->
  send_tree_ok 65536 f (sbs_run (upd4 s PB PD BB BV) (st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1))) t mc n1 curlen nextlen' 0
        (fst (tree_counts curlen nextlen')) (snd (tree_counts curlen nextlen')) ->
  evt asegs (ast_trip_post L s t T mc n1 nextlen' f R sp gp tp F fc m0)
      (MS (astR L T (mc + 1) x1 (wz mn) (wz prevlen) x7 (wz nextlen') (wz n1) x12 x16 (wz mx) x19 x22 x24 x25 (wz count) (wz curlen) x28 (wz (count + 1)) x31 sp gp tp)
          F (wz ST_EMIT) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY.
  intros until m. intros EMH HBB MI MU WM AM FRS SPs SPb SPH RDB Ebfc Ebdl RBf Rcl Rnl Rn Rmc RBV RPD Rc Rmn Rpl INV ER OK1 OK2.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  unfold astR, ST_EMIT. zstep. zstep. zstep. zstep.
  zstep. br_cases K1.
  -
    zstep. br_cases_s K2.
    +
      destruct (Z_lt_le_dec 9 count) as [C138|C10].
      * assert (ESC : st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1) = [(arr_get bfc 18, arr_get bdl 18); (count - 10, 7)]).
        { unfold st_calls, REPZ_11_138. rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite (proj2 (Z.eqb_eq curlen 0)) by lia.
          rewrite (proj2 (Z.leb_gt _ _)) by lia. cbn [negb]. rewrite blc_flat, <- Ebfc, <- Ebdl. replace (count + 1 - 11) with (count - 10) by lia. reflexivity. }
        rewrite ESC in ER, OK1, OK2. clear ESC. rewrite !sbs_run_cons_flat in ER, OK2. cbn [sbs_run] in ER, OK2.
        pose proof OK1 as OKc. apply sbs_ok_cons_flat in OKc. destruct OKc as (Rl1 & _ & _).
        callA (astRZ138 RT AF Σ L LAY INs INb s bfc bdl T (mc + 1) n1 nextlen' curlen count (arr_get bfc 18) (arr_get bdl 18) PB PD BB BV wbb m0).
        1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
        1:{ exact FRS. } 1:{ exact SPs. } 1:{ exact SPb. } 1:{ exact SPH. } 1:{ exact RDB. }
        1:{ apply RBf. lia. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ lia. } 1:{ exact OK1. }
        clear MU WM MI EMH HBB.
        ast_fin s t T mc n1 curlen nextlen' f R m0 ER OK2; try assumption; try lia.
        { repeat (apply sbF_BV_range; [|first [assumption| lia]]). exact RBV. }
        { repeat apply sbF_PD_nonneg. exact RPD. }
      * assert (ESC : st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1) = [(arr_get bfc 17, arr_get bdl 17); (count - 2, 3)]).
        { unfold st_calls, REPZ_3_10. rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite (proj2 (Z.eqb_eq curlen 0)) by lia.
          rewrite (proj2 (Z.leb_le _ _)) by lia. cbn [negb]. rewrite blc_flat, <- Ebfc, <- Ebdl. replace (count + 1 - 3) with (count - 2) by lia. reflexivity. }
        rewrite ESC in ER, OK1, OK2. clear ESC. rewrite !sbs_run_cons_flat in ER, OK2. cbn [sbs_run] in ER, OK2.
        pose proof OK1 as OKc. apply sbs_ok_cons_flat in OKc. destruct OKc as (Rl1 & _ & _).
        callA (astRZ10 RT AF Σ L LAY INs INb s bfc bdl T (mc + 1) n1 nextlen' curlen count (arr_get bfc 17) (arr_get bdl 17) PB PD BB BV wbb m0).
        1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
        1:{ exact FRS. } 1:{ exact SPs. } 1:{ exact SPb. } 1:{ exact SPH. } 1:{ exact RDB. }
        1:{ apply RBf. lia. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ lia. } 1:{ exact OK1. }
        clear MU WM MI EMH HBB.
        ast_fin s t T mc n1 curlen nextlen' f R m0 ER OK2; try assumption; try lia.
        { repeat (apply sbF_BV_range; [|first [assumption| lia]]). exact RBV. }
        { repeat apply sbF_PD_nonneg. exact RPD. }
    +
      zstep. br_cases_s K4.
      *
        assert (ESC : st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1) = [(arr_get bfc 16, arr_get bdl 16); (count + 1 - 3, 2)]).
        { unfold st_calls, REP_3_6. rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite (proj2 (Z.eqb_neq curlen 0)) by lia.
          rewrite (proj2 (Z.eqb_eq curlen prevlen)) by lia. cbn [negb app]. rewrite !blc_flat, <- Ebfc, <- Ebdl. reflexivity. }
        rewrite ESC in ER, OK1, OK2. clear ESC. rewrite !sbs_run_cons_flat in ER, OK2. cbn [sbs_run] in ER, OK2.
        pose proof OK1 as OKc. apply sbs_ok_cons_flat in OKc. destruct OKc as (Rl1 & _ & _).
        callA (astR36 RT AF Σ L LAY INs INb s bfc bdl T (mc + 1) n1 nextlen' curlen (count + 1) (arr_get bfc 16) (arr_get bdl 16) PB PD BB BV wbb m0).
        1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
        1:{ exact FRS. } 1:{ exact SPs. } 1:{ exact SPb. } 1:{ exact SPH. } 1:{ exact RDB. }
        1:{ apply RBf. lia. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ lia. } 1:{ exact OK1. }
        clear MU WM MI EMH HBB.
        ast_fin s t T mc n1 curlen nextlen' f R m0 ER OK2; try assumption; try lia.
        { repeat (apply sbF_BV_range; [|first [assumption| lia]]). exact RBV. }
        { repeat apply sbF_PD_nonneg. exact RPD. }
      *
        assert (ESC : st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1)
                      = [(arr_get bfc curlen, arr_get bdl curlen); (arr_get bfc 16, arr_get bdl 16); (count - 3, 2)]).
        { unfold st_calls, REP_3_6. rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite (proj2 (Z.eqb_neq curlen 0)) by lia.
          rewrite (proj2 (Z.eqb_neq curlen prevlen)) by lia. cbn [negb app]. rewrite !blc_flat, <- Ebfc, <- Ebdl. replace (count + 1 - 1 - 3) with (count - 3) by lia. reflexivity. }
        rewrite ESC in ER, OK1, OK2. clear ESC. rewrite !sbs_run_cons_flat in ER, OK2. cbn [sbs_run] in ER, OK2.
        apply sbs_ok_cons_flat in OK1. destruct OK1 as (Rl1 & ROOM1 & OK1).
        pose proof OK1 as OKc. apply sbs_ok_cons_flat in OKc. destruct OKc as (Rl2 & _ & _).
        callA (astB RT AF Σ L LAY INs INb s bfc bdl T (mc + 1) n1 nextlen' curlen count (arr_get bfc curlen) (arr_get bdl curlen) PB PD BB BV wbb m0).
        1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
        1:{ exact FRS. } 1:{ exact SPs. } 1:{ exact SPb. } 1:{ exact SPH. } 1:{ exact RDB. } 1:{ lia. }
        1:{ apply RBf. lia. } 1:{ exact Rl1. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact ROOM1. }
        clear MU WM MI EMH HBB.
        pose proof (sbF_BV_range BV (arr_get bdl curlen) RBV Rl1) as RBV1. pose proof (sbF_PD_range PD BV (arr_get bdl curlen) RPD) as RPD1.
        match goal with H : EM ?mm _ _ ?pb ?pd ?wb (wz ?bv), HB : bv_unsigned ?wb mod _ = ?bb mod _, MUr : munch _ m0 ?mm, WMr : wmono asegs m0 ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
          callA (astR36 RT AF Σ L LAY INs INb s bfc bdl T (mc + 1) n1 nextlen' curlen count (arr_get bfc 16) (arr_get bdl 16) pb pd bb bv wb m0);
          [reflexivity| reflexivity| exact H| exact HB| eassumption| exact MUr| exact WMr| exact AM| exact FRS| exact SPs| exact SPb| exact SPH| exact RDB
          | apply RBf; lia| exact RBV1| lia| lia| exact OK1|] end.
        match goal with MUo : munch _ m0 ?mb, MUc : munch _ m0 ?mc |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
          lazymatch mb with mc => fail | _ => clear MUo; try match goal with H : wmono asegs m0 mb |- _ => clear H end;
            try match goal with H : mem_inv asegs mb |- _ => clear H end; try match goal with H : EM mb _ _ _ _ _ _ |- _ => clear H end;
            try match goal with H : bv_unsigned _ mod _ = sbF_BB BB _ _ _ mod _ |- _ => clear H end end end.
        ast_fin s t T mc n1 curlen nextlen' f R m0 ER OK2; try assumption; try lia.
        { repeat (apply sbF_BV_range; [|first [assumption| lia]]). exact RBV. }
        { repeat apply sbF_PD_nonneg. exact RPD. }
  -
    assert (ESC : st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1) = repeat (arr_get bfc curlen, arr_get bdl curlen) (S (Z.to_nat count))).
    { unfold st_calls. rewrite (proj2 (Z.ltb_lt _ _)) by lia. rewrite blc_flat, <- Ebfc, <- Ebdl. f_equal. lia. }
    rewrite ESC in ER, OK1, OK2. clear ESC.
    apply (rw_cells_transport asegs _ _ _ _ _ FRS) in MU as FR; [| exact WM| cbn [disjoint_from cells_size csize Nat.add ast_slots]; lia]. unfold ast_slots in FR.
    zstep. shl_norm. zstep. zstep. zstep. clear FR.
    reg_as (count + 1) (Z.of_nat (S (Z.to_nat count))).
    callA (astA_rep RT AF Σ L LAY INs INb (Z.to_nat count) s bfc bdl T (mc + 1) n1 nextlen' curlen (arr_get bfc curlen) (arr_get bdl curlen)
                 (sbs_run (upd4 s PB PD BB BV) (repeat (arr_get bfc curlen, arr_get bdl curlen) (S (Z.to_nat count)))) m0 PB PD BB BV wbb).
    1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
    1:{ exact RDB. } 1:{ lia. } 1:{ apply RBf. lia. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ lia. } 1:{ exact OK1. } 1:{ reflexivity. }
    clear MU WM MI EMH HBB.
    match goal with E : sbs_run _ _ = upd4 _ _ _ _ _ |- _ => rewrite E in ER, OK2 end.
    ast_fin s t T mc n1 curlen nextlen' f R m0 ER OK2; try assumption; try lia.
Qed.
End STT.
