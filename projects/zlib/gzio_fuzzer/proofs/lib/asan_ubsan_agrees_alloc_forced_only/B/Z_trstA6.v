(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_tr_st7.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 153 of its 284 lines of code are new or changed and 132 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_trstA6.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreesTab SendModel BitsModel BitsModel2 FillWinModel TrSmallModel CompressModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_trkit ZA_trrod ZA_tremit Z_bkit Z_bkit2 Z_trcbA1 Z_trcbA4 Z_trstA1 Z_trstA2 Z_trstA3 Z_trstA4 Z_trstA5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_trstA6 () := KReplay.lz_vm "#$5>I99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00!t9~7tree_id00I47Corelib7Numbers7BinNums1Z!sD/4Init9Datatypes3nat00I45stdpp9bitvector;definitions2bv00K!t-=N02!sD=8positive!sKI3!tx<6option00C!vmp6ZIface3arrC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!uBG1!txpB9ZA_tremit2EMC!wx@7Z_to_bv!vk25Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!t-A;bv_unsigned!sp<3pow!yL>Z02!v>o3Lib3Mem7mem_inv!t&s6ImageA5bsegs!t's5Frame5munchK!{g;4list02!|/<4prod!}_/!sF8!zSqP6Z_drep5dl_As!xy=add!tF}b!vQB1!wuzwmono!t&s4Step8rw_cell!z#p1B8Z_trstA19ast_slot!wy=2le!#6gp5Trees>send_tree_loop!t1q9SendModel4upd4!#4'?1C!#;Y;fst!uqw;!ul$counts!tK=snd!v3{<!wB,ok!#8i73and!#8j=2ltC!s]78eq_ind_r!u0o6Common8PropExec6v_addi!#=;@3Sem2w0!#:\@9bv_!#:Z$K!#A-C1!sqAD!#<W%_obligation_1K!#<d:1!#33wD!#<x&_!t['add!vEE5alu64K!sN@5Instr5aluop01!#AVH4sext!xw~c8alu!xy%!vlr8StepFast;sf_evt_step!#7$x6=ast_trip_po!#3up!#:?+3mkR!u5pA6Shadow3SHBK!#HvB2!xr~c7seg_rom!z}Hinstr08!w's6MState2MSK!|#Itree02!sSO1!w+D!}K<?!s<2>!t,$!sE+:fetch_word!#E#<bool!#E#>!sF$2!tPZ8is_ecallI!x2M0!#41ADecodeC:d!s-$_any!#3&{8sf_congTK!uuY>machine_result01I!snY=!sn'!#Vk%!{xN5!sRG;branch_cond!#8QJ6bv_eqb!wB~!wB%!#=3A6!#;Q%!tU{<sf_!v<&pc!#=qsExec3evt!}5B1!#Bp76!#Bp$!#NO<!wer1B8ZA_trkit9!xk%_wzC4!tL&9micromega9SatDivModCZ_mod_nonneg!s,&!t}<>pow_pos!sN&!#F:74True!#F;=:pow!sf+!tg4:ZM!s1';!s_%!v0$!#^x=!#Pj$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKin!#86=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!t8E6!sIE7!x:<8B!v<&!sH6!{'-CZ!sT$Checker_sound!sXA=!sX0!sR6!zw&4f!#3_?opp!{y@1!#bX<eqb_eq!#H?z!#T+,_!#;lN3!#96{7sf_btgtC:!uhx3STT9ast_latch!}PF6!{HI1!#g|8or!#m;?Z!}:8!tQ33!#:l73not!yM<7eqb_n!yN|>!yN/nz!#LC~5v_xor!u_<4lxor!zKs7ZBridgeBinr64!#lC'_lit!t9{6zr_lit!#VxM6!#PY~7alu_xor!~qN:!t^~c7v_sltiu!#6a<b2z!sC=ltb!#rzAbv_wrap!xM{7zr_!zh~e;!v>&_b2z!yZN5!wz~c9alu!w|&!t4~6v_subw!xMA8bv_s!xN$!y9<sub!~:~_b2z!#b\H32!x-N2!szFlow3!#\e~c6w!wH$!#31M=!y#~c6v_xori!t1~!#eC$!t3$!ye;8eqb_spec!#J~;7reflect!#\93!#>x+2!s@<1!#=ny9!#=i%mn!t/~!t/$x!t/y14astR!t&z8ST_TAILZ".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Tac.simpl_arr_sizes ::=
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
    (sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x5 x8 x10 x12 x16 x18 x19 x22 x24 x25 x28 x29 wbb PB' PD' BB' BV' prevlen' count' mx' mn' pcx m',
    ms' = MS (astR L x1 x5 (wz mn') (wz count') x8 (wz n1) x10 x12 x16 (wz mx') x18 x19 (wz prevlen') x22 x24 x25 (wz nextlen') x28 x29 (wz prevlen') (wz count') sp gp tp)
             F (wz pcx) fc None m' (seg_rom bsegs)
    /\ munch (Wem L) m0 m' /\ wmono bsegs m0 m' /\ mem_inv bsegs m'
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
    (x1 x5 x8 x10 x12 x16 x18 x19 x22 x24 x25 x28 x29 x30 x31 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bsegs m ->
  munch (Wem L) m0 m -> wmono bsegs m0 m ->
  rw_cells bsegs m0 (bv_unsigned sp) (ast_slots L T mc) -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + 65536 <= bv_unsigned sp -> bv_unsigned sp + 192 <= 2^47 ->
  R = send_tree_loop f (upd4 s PB PD BB BV) t mc n1 prevlen' nextlen' count' mx' mn' ->
  send_tree_ok 65536 f (upd4 s PB PD BB BV) t mc n1 prevlen' nextlen' count' mx' mn' ->
  0 <= BV <= 16 -> 0 <= PD -> 0 <= count' < mx' -> (mx' = 138 \/ mx' = 6 \/ mx' = 7) -> (mn' = 3 \/ mn' = 4) -> -1 <= prevlen' <= 15 ->
  (mn' = 4 \/ prevlen' = nextlen' \/ nextlen' = 0) ->
  0 <= n1 <= mc + 1 -> mc + 1 < 2^31 ->
  evt bsegs (ast_trip_post L s t T mc n1 nextlen' f R sp gp tp F fc m0)
      (MS (astR L x1 x5 (wz mn') (wz count') x8 (wz n1) x10 x12 x16 (wz mx') x18 x19 (wz prevlen') x22 x24 x25 (wz nextlen') x28 x29 x30 x31 sp gp tp)
          F (wz ST_LATCH) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros EMH HBB MI MU WM FRS SPs SPb SPH ER OK RBV RPD Rc Rmx Rmn Rpl INV Rn Rmc. unfold astR, ST_LATCH.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  apply (rw_cells_transport bsegs _ _ _ _ _ FRS) in MU as FR; [| exact WM| cbn [disjoint_from cells_size csize Nat.add ast_slots]; lia]. unfold ast_slots in FR.
  zstep. zstep. zstep. zstep. br_cases K.
  - apply evt_done. unfold ast_trip_post, astR. exists x1, x5, x8, (wz mc), x12, x16, x18, x19, x22, x24, x25, x28, x29, wbb, PB, PD, BB, BV, prevlen', count', mx', mn'. do 2 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact EMH|]. split; [exact HBB|].
    split; [exact ER|]. split; [exact OK|]. split; [exact RBV|]. split; [exact RPD|]. split; [exact Rc|].
    split; [exact Rmx|]. split; [exact Rmn|]. split; [exact Rpl|]. split; [exact INV|]. left. split; [reflexivity| lia].
  - zstep. apply evt_done. unfold ast_trip_post, astR. exists x1, x5, x8, (wz mc), x12, x16, x18, x19, x22, x24, x25, x28, x29, wbb, PB, PD, BB, BV, prevlen', count', mx', mn'. do 2 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact EMH|]. split; [exact HBB|].
    split; [exact ER|]. split; [exact OK|]. split; [exact RBV|]. split; [exact RPD|]. split; [exact Rc|].
    split; [exact Rmx|]. split; [exact Rmn|]. split; [exact Rpl|]. split; [exact INV|]. right. split; [reflexivity| lia].
Qed.

Lemma ast_tail : forall (s : deflate_state) (t : tree_id) (T mc n1 curlen nextlen' : Z) (f : nat) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV : Z) (wbb : word)
    (x1 x5 x6 x7 x8 x10 x12 x16 x17 x18 x19 x22 x24 x25 x28 x29 x30 x31 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bsegs m ->
  munch (Wem L) m0 m -> wmono bsegs m0 m ->
  rw_cells bsegs m0 (bv_unsigned sp) (ast_slots L T mc) -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + 65536 <= bv_unsigned sp -> bv_unsigned sp + 192 <= 2^47 ->
  R = send_tree_loop f (upd4 s PB PD BB BV) t mc n1 curlen nextlen' 0 (fst (tree_counts curlen nextlen')) (snd (tree_counts curlen nextlen')) ->
  send_tree_ok 65536 f (upd4 s PB PD BB BV) t mc n1 curlen nextlen' 0 (fst (tree_counts curlen nextlen')) (snd (tree_counts curlen nextlen')) ->
  0 <= BV <= 16 -> 0 <= PD -> 0 <= curlen <= 15 -> 0 <= nextlen' < 65536 -> 0 <= n1 <= mc + 1 -> mc + 1 < 2^31 ->
  evt bsegs (ast_trip_post L s t T mc n1 nextlen' f R sp gp tp F fc m0)
      (MS (astR L x1 x5 x6 x7 x8 (wz n1) x10 x12 x16 x17 x18 x19 (wz curlen) x22 x24 x25 (wz nextlen') x28 x29 x30 x31 sp gp tp) F (wz ST_TAILZ) fc None m (seg_rom bsegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_trstA6 ()) [] "#&f&p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g001[g003@S11Q!s%-g003^Q!sG$4=S12g004`S13g005>S14Q!s%1g005cS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g006HS1=Q12Q13Q17O1O1O1pB1!tc$>g006j!t[-<!s%bg008CQ!u2$8oS1?!u%$!ty&@O1S1AQ1<O2!t]'!t}$BO1S1CQ!t[$9Tf0p,1LfVfLfKfHg00:oS1DQ1;fIO2O7g00;US1E!vV%;oS1Fg00<OS1G!sJ&g00=9S1Hg00=VS1I!tQ/JQ1IQ!vH%KO2S1LO2Q1FfKQ1LO2O3g00>4g00?PS1Mf2!sr$@mg00BIS1Ng00BiS1O!vJ%O2S1Pg00CIS1Q!x7+CiS1Rp,1LO1g00EDS1SQ!s7'Q!tZ&4Q!v6&!s++!tl&TO1S1UO1S1V!s7%W!wt$2O4Q1NQ1PQ!t7'Q!s|3?!t#-!s%/!s8%!w?$XO1S1Y!xm%!s$02Q!tr9!tx8!sl$ZO1S1[!so5S1\!ty4g00EaS1]!t,'SQ!s2,!t92!s%5!{/$^!t/'S1_!t>/S1`O2S1aO4g00G<S1bQ1PO1O3O3O3fPf3!x>$G\Q1MfQf4!s4$I8Q1MfRQ!yC%:!xO$JV!z/$YfXO3!sr$L7S1cQ1\!sL&;O2O2Q1cQ1a!s8&<!s8+S!s8&=O2!uE7!x?$d!t}'eO1S1f!w8%HQ!zJ&?Q1Z!sE%gO2S1hO2Q1EQ10fWg00LSS1ifXg00N6S1jf_fUfTfSfRO5f^f\f[fZfYg00OSS1kg00P1S1l!w>+PNS1mfZfYO2S1n!uv$QnS1o!yZ'nO3O:!s=$RKS1pQ1`fYQ1jf`fV!t6%O5f_f]!t6%Q1kQ!t&'Q1mf[fZO2S1qO3Q!sx,qO3O;g00T0S1r!v?$kfT!vI$fTQ1K!vU+kfWO2Q!sI+^O2S1sQ1cf^!v2'?!{~/tO1S1uO1S1v!si%rQ1sg00TKS1wf^Q1`!s=+!sv$a!tA%aQ1Sfb!sx$5!|U$!sK$wQ1Sfc!s<,!wR1!t4$xO1S1yO2S1z!y8$TgS1{!#53$UES1|g00VhS1}g00WMS1~Q13Q1dO1S20g00X5S21Q20Q!wY$XXS22!s4%O2O3S23O2S24O2Q1<!xX$<f0Q1DQ1;!sH$S25O3i201bpB0120S26Q!tJ$!sJ'SQ1kQ24!uB$26g00YKS27Q1<Q25!yR&<Q25Q25O3e!s[-GQ1;!sI$S28!sf&g00YeS29!sx+6g00[OS2:g00\7S2;Q!uZ$\cS2<!u9$;Q2!|l$S2=g00]NS2>Q1}Q20!s>%6!tM'=Q25Q1<e!ys$_3S2?Q1Mg00`XS2@!||$hfgfffefdfbfaf`fGfFfEfDfCf_O?S2Ag00b=fY!s>&XfWfVfU!uE%fdO2S2BfT!uT'yO2S2CfS!ud-!#4|=!#4y$!#4l'S2D!#3Y'2O2S2E!sm7!zy$S2F!t1C@O1S2G!su/HfRfQfPfO!sa@?Q!tU3I!uc&cO2S2JfN!se'KO2S2KfMfL!sG&bO2S2!s3&g00cWO2S2MfKfJfIfHOOfD!sa'!#6m=!#9&1!s%%!#8{%S2NO!#6u-2OO1S2PO1S2QO1S2R!u/,S2SfCg00e0S2TQ1<O1S2UfBg00eRS2VQ1MO1Q21Q1B!~F-!tP+!s/%tO1S2WO1S2X!tE1YQ22Q1BQ2Y!|W%Zg00g6S2[Q2;!s{$A!s{$!sf$\!sR$AQ2\O2O3!sD'k!s<&!}A']Q23O4S2!#3|$6O1S2_g00gbS2`g00i<S2a!{6$!s+?g00ii!ub&bg00jVS2cQ1<fHO2S2dQ2bO4Q!s8$Q2!s9$e!s90!}H$f!sw'b!s='KO2!sM$S2g!sR'fFO2S2h!tP1!sW&fOO2S2i!sY&j!sl'CO2S2k!t'4M!t'+lO4!t,+YO2S2m!u]7!t3'QO2S2n!sa&o!st'BO2S2p!sR3L!t2+q!t0+XO2S2r!t&8Q2J!sW+s!s9'EO2S2t!t$3JO2S2u!sR&vO4!u9%U!wl=!s_'RO2S2w!s_&x!s;&UO2S2y!sQ3!v@,z!u4+EO2!u1:I!sT+{!sR&SO2S2|!s|3!}r$}!sQ&~!wA-GO2S30!u2?PO2S31!sa%32!s;&TO2S33!t]4!wA'!t,+WO2S34!t#9NO2S35!t#&6!si'FO2S37!sR3IO2S38!sR&9!w@%O4S3:!#3j5?Q!~w,S3;O2S3<fCQ2UfBQ!~h&O7Q27Q1=Q1CO1S3=!t4$CQ2ZO2S3>!#:k$3=g00k8S3?Q1MQ2SO2Q3>O3dQ27g00l:S3@g00lZS3AO2S3B!sZ$@g00m:S3!sr$1Q3A!sW%!t9$Og00n:S3D!#I9$3EO1S3FQ2cQ3EQ1QQ!s?$Q2^Q2_O4O2S3G!tW&Fg00nfS3H!s{&GO3dg00oWS3IQ!#Lj%119S3Jg012AS3KQ2`!zS=!s+$39Q!~m&S3L!w'&0O2S3MQ!~V$!y&+32Q2kQ2lO4S3N!xF+!vG$O!s~1!{>&!#8k%eO2S3PO2Q!{-%m!xr4p!tL$Q2tQ!zO%S3Q!|\E|!u%&R!tV&VO2S3SQ36O4Q!#4O+{Q33Q2q!zF%d!sk1oQ2yQ2sO4Q!~n,jQ37Q!~/'S3TO4fEQ3<fDQ2UfC!yK,O2i211tpB0121!#?R$f0O5Q2!y9%AQ!zN$!z+4!#9n94!#9}3!sD2V!#9|-!s$7S3U!#:8%3UO2O3S3Vg013Hg0144!#:7,VO1S3W!#9y%3W!sQ%XQ2]!sJ$3Q1UO1S3YQ1IQ2XO1S3ZQ22Q3YQ3Z!sR%[O4S3\Q2_Q2`!u[&@!z5%4fS3]Q1;Q2LQ25O3S3^!#>3<?Q2O!u-%_O1S3`!u>,aO2S3b!s`7?Q2QO1S3c!sS,dO2S3en010!s#$20000S3f!~B8!~:+3!yA$g!~:'Q!~5%3<O2Q3gO3dQ!}x'Q3!sS$!}s-!}[5!v&$!}[%!#MM%3FQ3H!s^&h!}V$15SS3i!|Q$JQ!}IA3LQ2f!}-+!|u$3OQ!{v'!zN%f0!zM821y!zM$2!wX%Q!wS+1}O3g0175S3jQ1;Q3<Q2<Q3Y!s2$[O3O3Q!s?+!w=%2_O2S3kO3!vx-101Q3fg017ZQ3^Q3;Q3aQ3dQ2_!y5$[Q27!v-$aO2!s1'dO2O9O4!sU$@!v]$@f0!vC&@!tn'J!yC$f0O3!u-$!sA-3P!y^&lf0!u8$9@S3m!|n$!#I6$lfkfjfifh!#I<%!#EE%fGfcO?!#5OD2q!#5O&!w:+2u!wN'R!#5B&!#5?']O2S3n!sn7bQ2y!#4<%o!#5P/hO2O2Q32!sj+\O2S3p!sd4!sY-g!#Mk$!#5f%36!#?AG3S!tM&qQ2mQ2oO4Q38!sE'{Q34Q2j!sm%}!sg:3!sg&r!#5b,!tg1f!tg+!uD+[O2S3s!sU'xQ37Q2z!#=$&fH!zF%f1Q3bQ!}[3fGQ2UfF!{$-3i231KpB1123f1!y:1B!xw&tg01:YS3u!x}$;9S3v!sL$l!yQ+f0Q3uO3!#Qn$f0g01;US3wfe!#R7$3xg01<2!s5$g01=SS3yf_Q1LO2S3z!#Th%_!#Uw&!s>&{!s4'Ffa!#`2$2!#cA$!#cG%3|g01>DS3}!#Tr,xO1S3~O1S40O2S41Q1w!sj$JO2S4!t-'40!#Uc%k!#UW%!sS%3O2S44!t2045!tS'!sg$6g01>lS47g01?HS48!sc%f1!uq$000i242Ha!u}$4S49Q46Q47!tD'3!u7-!sF$:Q!u2&gO2S4;Q!to+1g!to,h!um24<!s|&!tL%1g!tL,!tF'=!tF0!sh0!sF$>Q3y!#]S%bO2S4?!w8%4@!tx'?O2Q!wF-!sR&dO2!wN74A!u='yO2S4B!u=-y!u=,z!s\3C!u=1y!u=5D!u=1z!u=3E!tF'KO2S4F!tF-K!tF,L!tF3G!tF1K!tF5H!sH&3{!t>1IQ11Q1bg01?lS4JO1g01@XS4KQ!s3&A8Q11f1O2S4Lg01AVS4MQ11!sB$B4S4Ng01BXS4O!s;'CCS4Pg01CbS4QQ4Qg01DBS4Rg01DbS4SQ!sQ&Q4PQ!sG$Q!sB$EFS4T!sB;jS4UQ11g01FUS4V!u&$kO2S4Wg01G8S4Xg01G_!s>$5O2S4YO4g01HBS4ZO7S4[Q!t&9Q!s}$Q4Yg01HbS4\Q!t'&`O2O4Q4ZO7O7S4]Q2TQ4QO1Q!u59!t+@g01II!s-&lS4^!t?$!t4%!}6$_Q13Q3~O1O3S4`O2S4aQ4XQ4Y!tO&!u1CQ4\Q4`!t|+O8g01JO!sY,RO2S4bg01K1f0f2!#<&$Q3u!#<'&g01Kcf0f2O2Q3u!#?K$L!#m&$kf1O3O4S4ci254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!z<$8!sr$!#cR&0O2S4dQ1wf0!#cn%S4e!sE%g01LnQ43O1S4ff1!{V$f1Q43!}U0128f0fpfAO2i297__arith!tF$9i2:7__sat32!s7$:i2;!s7&3!s7$;i2<!s7&4!s7$<i2=!s7&5!s7$=i2>!s7&6!s7$>i2?!s7&7!s7$?i2@!s7&8!s7$@i2A!s7&9!s7$Ai2B!s7%40!s7$Bi2C!s7&1!s7$CQ3zQ3|Q41Q45Q49Q4:Q4;Q4<Q4=Q4>Q4@Q4AQ4BQ4CQ4DQ4EQ4FQ4GQ4HQ4IQ1b!}T$Q!}\,MKS4g!x_&!}U%!ziWQ!z9&W!z9IW!z92Q4bQ4c!y9%!y,%!x|%!xk&4f!}k$Q44O2f!v6%!vM%:!wa%!wV%!wK%!w@%!w5%!w&%!vw%!vl%!va%O4S4h!#ez$3@Q3x!z|$Q!#l$%r!s='wf1!z2%i!sF&EQ11f2f!|}$j!#6?&k!s>&1f0O3S4l!sd,2!#5R$m!sd$S4n!sX%Q4n!sX&3f2O3S4o!s>%g01Mi!t@%f1n20!#@7&12!s-%0i2D1m!{}$Di2E1n!s1$E!u+&4k!{F$D!s+$Ef0fg!}:&S4p!t=&gQ1kO3S4qQ1{!}Z%!s+$EQ1!sT$ifhQ1jfofefdfcfbO5S4rfn!#F]%0Q!#o[1j!v9%s!#o[-4s!#pU$Q!#pP$iQ1jfp!#G<%cO5S4tfofm!sx$1!sv3k!vK%u!sv0uO3O;!~_,!#ns$f2!#oL&!#HU/rfqfpfofnf3!u$$QfPfOfNfMfi!#HUGx!#HU331!#Ew22m!#Ew$4v!#Hf3cO2S4w!#FV9s!s]&!#W80n!#4q$yQ3!#aN+bO2S4z!tF4!s\-m!s\%{!sy&|Q2tQ3r!#V%%4}!#HrB!#X4$S4~!t?&_O2S50!sG-4!sG%51O4Q2i!s?'{Q3nQ3o!t3$52Q2!#KH93O!sd&3!t,&^O2S54!u@93!#IB4aO2S55!uu4r!s|&6Q37Q3RO4S57!#IV%NQ3bfMQ2UfL!#I=0F3Rnl!{u$Fi2G2O!#IK$Gi2H2ER!s2$Hi2I8nextlen'!|\$I!{u&fQ1ifgQ1jfn!{s%faO5S58fm!#OR$!z{$!z~1i!#?=$59!{#/59!{w0hQ!|`,!si6j!si&:!si0:!{j0!sI&;!#CV&!{o&vQ1PQ1mfl!#5~$1P!u?&jQ1ifkQ1jfr!#sn&O5S5<fq!|8$m!tT2f0O3S5=!tL+!s6%>O:O3i2J1p!vC$Jf2!$&\,I!#[r&!s+%7O1S5?!#Xg%5@O1S5A!#KS&!#za$5BO4S5Cg01NIS5DflO1!#v+%0fiQ1ifjQ1jfq!#uk&O5fpfnf!uQ%!vP05CO3S5E!vI-!s7$F!w7$!v0+m!v0,!wJ$lQ1jfsfi!v,%O5fr!#3<$!t+&5=Q5>O;!u_+5CQ5Dfm!tr%!sg$kQ!v]45EQ5FO;!#z<&|Q1}Q1~Q20Q!#{D$5AQ!#{?$5AO2O3S5GO2S5HO!#{?55AO2S5I!#PJ&S5J!#{:55H!xd$5JQ!#{5$5IO!#{5&5IQ5I!#{5/28!sV'!#z}$!s3$6Q2:Q2;Q1}Q!#zn'5GO3O3S5KQ!#zi'!s9$!#zi&5KQ5I!#zi$!#b?&!#6x$tfs!#6|$Q1kfmflfS!#x7&fkO?!#4<<!s+$3r!#XM4!#6E&4x!#6e+S5!#g<&eO2S5M!#4-9!#qI%5N!#3p/pO2O2S5OQ56!#3q'dO2S5P!#3q3!s\-o!s\%Q!sy&RQ2tQ3qO4S5S!t`%T!#6kA5!#6J&UQ55Q4vO4S5V!#6:,{Q50Q51!#5V$|!sd0!#7F'`O2S5W!to-f!sz&XO4Q!#9g'53Q37Q3oO4S5Y!tk%ZO4fPQ3bfOQ2UfNQ!#yjI!#g414!s%95@!#fs,5!$4n3S5\!s95]!#gA%5]!{k%^Q!#zN15?O1S5_!#z8&IQ!sl$!#zS6IQ!tB$2O3Q5GO4S5`!#g1%!va/5LQ!y=;!xT%5!#t['5aQ!y3'5PQ!xM%Q2UQ!vc&!#r/4!#gQ+O2S5!w&3!#fh15^O2S5c!#fh2bO2Q5c!#fh25^!#fh@!ua$O4O2S5d!#fh-!s^$5d!su$!#q;%!#ffD!s+%3o!}95|!zF-!}9,e!zS&fO2S5f!vz93M!vr&g!|[0q!|[%h!{m$!w_4bQ5!#>x&iQ2t!{{$S5!#ad%!|rA0!s^&kQ4zQ53O4S5l!#3I+2{Q5W!xH$O4S5mQ!#xr+!s+$5NQ55Q5XO4S5nQ!~m+4x!|]$!~J$!#A&%pO4fQQ5bfPQ2UfO!#ik-!#q5%5KQ5If0O5!#8V<B!#8V&B!{i%qO2S5r!#8V7BO2S5s!#8V+t!#8V6r!#8V$t!#8V&s!#8V+sQ5s!#8V3r!#8V-r!#8V:q!#8V$u!#8V,q!#8V-uQ5s!#8V6u!#8X&Q1kfnfm!$<N$fQfPflO?S5v!wA1eQ!yY25aQ!y6-!xl%S5w!}?$!wE:!#4|B!#u%1!s%%f!#4H2x!#4[4y!#4[&y!wp%z!#4[21TO1S5{!#4@,x!#4[;1e!#4[&!yh$|!#4[/!uW%!s2&!z_-5n!#4U&sO2S5}Q!zH%O4S5~fQ!#4B3!#4E$!$C\,S60O2S61!zo4!#4J0zO2S62!#4J15bO2Q62!#4J3z!#4JA|!#4J&63!#4J/zO1Q63!#4JW!#p+4!v@,N!#4J,6!#=n&gO2S65!yo3!#49-!{l$S66Q53O4!zC32bQ5h!#3Y$67Q2tQ56O4S68!t3%9!#4<BW!tz%4wQ4xO4S6:!#=o,{!#>D&O4S6;Q!$09+!ts%UQ4z!#49$6<Q3!#5w&4~Q37!#5f$6=!xo%fRQ61fQQ2UfP!#466uQ5s!#~E,5vQ!yH$!xy4!|K4!|9+?!#>:6?!s%:!sG/!#?016!zK,>!|r3!s$7S6?!s95@!}A&6@!}A$6Ag01OnS6B!|x6!sf$!};'3Q1?Q2GO1S6CO1S6D!|=31!#A/=!s%$3~!tt9E!s51FQ22Q6DQ6F!tp%GO2S6H!~D&!}d;!tP5!s%'!$>c0!s$1S6IO2S6J!~4A6AO2S6K!~4261O2Q6K!~436A!~4A!u@$!~4%L!~4/!s^$6L!su$!$#=6!|;/!{U/6<Q5}Q!{3,f0!{2;2!#~P%61Q2<Q6!vb$6GO3O3Q6Jg01PZS6MQ60Q6I!wE$G!#~1%!vB%NO5O4g01R;S6O!#:;4!#}M+pQ1kQ5AQ5B!#Q'%!$Gn$!$Nn'fY!$G\&!#:p,!#\I$L!#~+,Ff3f2fCfBf4Q3yfi!#sL$6P!#]S%i!#sK0fk!#sC66Q!#fJ/!#tF'jO2S6R!sx&S!sk&6R!#tF7lO!#tF76T!#g;JQ!#g61g01S`S6U!#g;UVQ11!#R2$6Vg01TDS6WQ6V!#gK&!szW6VQ6W!t$'{O2S6X!#hBG!s^/2\O2S6Y!#o`+!#hO;g01TkS6ZQ1E!uA%Q5AO3Q!s70{!#gB&Q5AQ2\O3O2!#hu\Q6PQ!xt26SQ!x']Q!w~^BO2S6[Q6WQ6[!w&I[!w&-_!#u_'S6\!#lQ=!vj,BQ5BO3S6]!s7,2_O3S6^!vn~!vn41!vq5L!#p%+N!uu9!#p@9!#y4CQ4X!#wy&v!vN-_O7S6`!#y2^!s|%g01UES6a!$Z?&!#xl/6_O7O8!w^;!#w#$S6b!tk$rQ4dQ1cf0!tv%2S6c!#br%!t'&!#vs$cf!u?&!#vs/S6df0fyfJO2!x3~!x3-p-0!{~[6\!s@:g01UcS6e!sB7f2O6!#uHC6W!#uu+!#3y>i2K4__p!#{H$Kp-0Q6ZQ6^Q6Zf0!|#&!#g-$!#z{&12K!s@'fy!s?%1!w-Yf?f>OkOBOBi2L3sfE!s=$LO!#v5$L!s+$G!s+$H!tl$F!s+$G!s+$Hfhf0f>f=f9O!tG%3i2M1H!s1$M!s7%!sO$3!#?a&tQ3A!#f%$!$5T4A!$5T+Q3xQ!#wT1A!#wT44i!s=$g01VGS6fQ4j!$qQ'6gQ6fQ4lO!$76&4m!sR$S6h!#w9%6h!sH$o!sY'g01V`!#w2>!#@,$i2N1x!s1$N!t]&6g!wV$!w\%NQ4p!s~$qO1!#h_+ifh!#kh-!#vx%!#vi,i!#hV+:!u|&Jf>!#k9+3@!s+$w!sp%S6iQ5{Q2\!$:80!sL&6i!#6C$!sC1O4S6jg01WAS6kfifhf0!#U6'!#oc'!#oT+fhQ!#k>-6j!#n^-6j!#oI%!uW+jfi!#k7-iQ!#xE,jQ!#k&3!uP7!si$S6l!uP?l!uP;mQ6!u,%1!uK%!#q13!#qv%!uF+m!uF0m!#p~$!$hs$1Xg!#PC%kO2S6n!s3&jO2S6o!#ZV5g01ZIS6pfl!sW%qO2S6r!{2'!#|g$f!#|f'!#Zl&6pf0!$g}%6nO2S6sO2O2Q6rO3i2O1z!sd$O!sd&j!sd6lf0!sX+!sS&!#[X$!sH+kfj!#7]$tO2!t9'oO2S6ug01ZgS6vfjg01\RS6wfjQ3yfd!#ED%x!#F>%d!#F>1f!#E;7y!#F>8eO2S6z!sx&!sk'6z!#F>7gO2S6|!t+8}Q!$@++:O1S6~O2S70!$:I+6~O!$?q0!sH%1!so272!$:T/6~!$:T373!$;t/!sh0!sF$4!#?#q!$87D[!$75G!$83$_Q1;O3!$9>+75!#>#C76!s`$e!$&M+1O2S77!$5`$7!$jj$78!#=n/79f0fufF!#=nZ!s+$!$0b&2O2O6Q6sQ6vfkQ6wfkQ6xQ!yh26{Q6}Q70Q72Q73Q!wMs!#BR,!vQG:Q11Q6cQ!v53;f0fvfG!v5n!~O1!vD$u!~Q%tO3eQ2:g01^1S7<Q6nQ6oO3S7=g01^]!s6&!sj,7=Q6t!#f=6!$/e&!#8D&!#RB+h!#wlC2!#mY5!$+j&56!$/S,!$-Z153Q4{Q3oO4Q!$'}5!#`B,lO2S7>!#qf&7?Q2tQ3R!#d?%7@!#_}84xQ54!$0+$3!t++{Q3p!$/W%S7A!$1[24vQ!$R|+!tQ'6n!tG+BO4Q!#w5'51Q37Q2xO4S7C!#Wu%MQ3efLQ2UfK!#hsD?!#[P<!#_r-!%-:$1S7D!#[U37E!s95F!#^o%7!#\}$7Gg01`AQ7<!#i4+2GO1S7H!#^w+!sn$!#i4,IQ6CO1!sF-D!sF&3XO4S7I!#i9/!wF/!vq8!ve&rO2Q!v`'!vO-!#v]5!$^['O2S7J!vn2!#^'17GO2S7!#^'23eO2Q7!#^'37G!#^'@!uP$O4O2S7!#^'/!s^$7L!#i9>!$6:-!$59453Q3MQ7?!{P%!$4,,7J!$4,4!#fI&2:Q7<Q7>Q6nO3Q6r!#sd+g01`mS7MQ6r!#si/1!%&j$!#sn%1!%'6'3S7NO2!#@@8bQS7Og01bnS7PQ6pfm!|}%Q!sf-!wO$R!#t='7S!#t=/7OQ7P!#?=&rO2g01cK!xC'!sg$S7T!sl'UQ7S!#`7%!sE+Q!#LF%!u4&7TO3S7VdQ7VQ3v!s@/!#A21!tG/!#@z'nfmO2S7W!#Y}$!tE%!sV07W!tg/XO1S7YO2S7Z!#At'!$@p$7Q!t>8f0!v71Q!s_-!#BU$7R!#BD'!s^&QO2S7[O2Q6vQ7Qg01d1fmflQ6wfmQ3y!#B+%S7\!#<j%f!#BL1h!#AF67]!#BL2!#An%S7^!#AG&|!#BB7i!#aZ87_!#<IG7:Q7;f0fxfI!#;%hQ6wflQ7\Q!uH27^Q!taK6Q79f0fwfH!#<di4O2O6Q7Tf0O!#>4$M!#</&U!yc06q!|53`O3eQ!}Q&!s@'g01eQ!s80O6!#=L$g5S7aQ6r!#|o+7NO3S7bO3S7cg01g!sD%0!s>$!#=]+cQ7`!#=]6!$FF+l!$FF6!#4YH!#7W$!zo$!#4aF!#|uH!s+/!sA'6CO1S7d!#:c4e!s95f!#:v&f!#5#$gQ2[Q7a!#:Q%!#:l/!#|_&!sA6d!sA&7NO4S7h!#:g/!v6KR!v69!#:g2!up'2PO1S7iO1S7jO!#:w,k!#8H3!#:w0gO2S7l!#:w17JO2Q7l!#:w3g!#:wAh!#:w'm!#:w/gO1Q7m!#}2WR!#C{4n!vJ-!#C{'!$;m14~Q5QQ51!$9w-!s+&bQ4!$nB%7nQ2t!$JP%O4S7o!#Ci85N!$1V&S7p!#?`,{!#D$&O4S7q!$2-,!tP%xQ3MQ4|!#Eg-4vQ37Q3rO4S7!$L}%fOQ7kfNQ2UfM!#=49aQ7[Q7bO3Q7R!$1r?2_!#=&%2_!z|%sO2S7t!#=$03k!#<P+u!$1g57tO2O2Q7u!#9^%3k!#<%%<Q3k!sd$!$1g0!sV&!$1g$!s3$!$1g67sO3O3S7v!$1g+!s9$!#3q'vQ3k!#3q6s!#3s'!#Z|$!#up+j!#3q'!x#/!wO8!|a&ZO2!wW+7!wK$w!wI;!#3tE!#3k'!$/7'S7!$1\47!$1\&7!$1\$7!$1\4dO1S7!$1\,7!$1\=^!#3`&sO4S7!$1\0!z~5!zm2!u}%3kO2S7}!zx&Q2wQ!u}+!#GL4!#3S0~!zg4!#3S0zO2S80!#3S2kO2Q80!#3S3!$1_A7!$1_'81!#3S/zO1Q81!#3S>!$Fs4!$FQ13M!$FQA!#<l0pfofnO2!#CW,82O1S83O2S84O2Q7nO4S85Q4wQ5YO4S86!vo$PQ7~!$BU3!~9+!{Y$!#H</iGQ3k!ze%!#Gi5jjS87Q1Bg01kQS88Q2_Q83O2O2O2S89!#a70Q7Y!#E-2!sc$Q!s^$!#`Y$O2Q!s]+!#`[0!sQ-Q7Y!t1':!#EG'7ZO2S8;Q6vQ7Yg01knS8<Q7X!#?Z%!tD:Q8;!tE':O3eQ2<!|q$;g01mMS8=g01n5S8>g01naS8?Q3kO1S8@Q8?Q7Z!%UA$S8Ag01oI!vG'!t<+8AQ8:!$O`?!$&p%!$O_6!yGD7}!yG&S8BQ2|Q!xO=!#3?6?!#3K3!$0^3!sA6!sb+:!#3S'8C!#3`,8!#TX48!#TX48!#TX&8!#TX$8Gg020lQ8>!#3e%!$>^-8!#TP0!#4C-8D!#@};!td$2O3O4S8H!$>v0!vv-!vW%!s2&5!|u&89O2!|A$!vm&!#@l5?Q7iO1S8I!uK+2S8J!$L<@8GO2S8!#T]27~O2Q8!#T]38!#T]A8!$3b'8!#T]/!s^$8L!#@dD!$Dt5U!$Dt58M!zC4!$JC07}!$JC&8N!$JC5!#4g7pfo!#4g-O1S8OO2S8PO2Q5RO4S8QQ3M!$C>'fQQ8J!$J]<!}h'Q8=Q8>Q!}Q%84!}Q%Q89!#4|-21XQ84!#@-0\!#@-&\!zJ%R!#V,7Q6pQ8O!$/g$8SO2S8T!#53183Q!#oE6!s}$2Q!sU+!#n`2Q83!sJ&S8U!#4{'8!xI$VQ6vQ83Q8<Q82!#4v56pQ8V!t0+U!#d?$Q7<Q84!#@t+8RO3S8WO3S8Xg023;!sD$0!s>$!#4X+XQ8U!$Kb?!#dQ%!$Ka/!|H'!y;-!xt/8Q!xn0!#6t/!x_$!#7l%!xX&S8Z!x[9!#A-B!#N,4!#N632W!#4'+!$Yl48!$Yl48!$Yl&8!$Yl$8^Q2[!#b%+!$Yd-8\!#44<!$Yd&8!{=$_!$Yd6!}?4!s+&!#e[&8T!%8`&!}U4Q2UQ!vS&!#A\4!#4K+S8`O2S8a!$A2@8^O2S8b!#4N18JO2Q8b!#4N3!$YdA!ua$!#4N$c!#4N/^O1Q8c!#4ND64Q!$KS2gQ!$KA,!$Jw$!#4K2!$JU17}!$JU&8d!$JU5!#4K7qfp!#4K2eO2S8fO2Q5iO4S8g!{<=e!{7%O2!$C,%S8hO4fRQ8a!$K=<!}h&PQ8WO3Q8T!#4^'!#~V,pfoO2S8!$%$811!$ww0v!}k+!#X]$!$B\+mO?S8j!w1E!z@2!u_$!#B}$S8k!zJ%!wQ8!ud>!#b?0!uO%8!$''7!uF,!ty[!vV,!x;$S8!$&-7S8m!wp$!uE9S8n!#5',!yT-!xm7!#F9'!$Px,!u{?8i!|U$@Q1EQ10foQ1ifpQ1jfw!$+]&O5S8ofv!$HJ,!uK%f0!$+I<f0!$+H7!$vE+qQ1jfx!$I;&O5fw!y@'!t-,1!vI9p!sE,!t15S8qO;!uB$!xH&f2!sM%i2P1cn0112P!sR,r!|A'rO2O3!$yS$!$yM$!$73%0fnQ1ifoQ1jfv!$-8&O5S8sfu!$p@,Q5{Q5B!uU-pQ!vQ3!sH%;!#k;%!tE%5BO2!}2&!$6~%!tC1!t432\Q2_!t4@!sH%!t412_!t43!u}$001!%Mb$f7f6!#f-%0!vX/!{z/!vT0t!vT'tO2!$3;%!sY+l!sY9u!~x4w!~z+!#Wd$!$NX+n!%'qF51!#^64!{}'5U!%'`3h!%c32!}a@rfqO2S8v!z>7!}^,!#4?-!$2K$4xO!~s5bQ66!sW&t!#8Q%O4S8w!#_28!s[+5!%bc$Q5PQ4~!$^p-!#Fg%3!sm%xQ3S!v71k!#9B8!uJ$!#9B-!#3'$7O4S8yQ8!%j4&5NQ37!#`Z$8!%MW%fSQ8afRQ2UfQ!#3G5!#C%$8j!sg&!#4ZJu!#4S/S8{!#4V6!#BL3!#PA1!#P+7!s%5!#Bd0!$]]I8|!s95}!#Bg&}!#Bg$~Q!$]X7!sa$!#Bd%!$]H/!tQ+!$\k090Q!$\k$90!s~$91O2S92!#C$%!v9$6J!#7i3!#Ah0~O2S93!#Ah2aO2Q93!#Ah3~!#Ah@!tI$O4O2S94!#Ah/~O1Q94O!$[t:!{;/!zX/8y!|v68v!#316!#J]$!z8+f0!z75!$\F08a!$\F+9!#M~$6JQ6MQ8`!$\A%91Q!$\6$Q6O!#?w3!$\2+qQ1kQ8m!#4w4!~[-!%0N%cQ8fQ3kf`f^!$\NQ7f6fDfCg024`!#>P%95g025BS9!#Ln$1!s=$3Q8lO2S97Q8vQ3@Q!sC+sfrO3S98!#8w%rQ1ifsQ1jfz!uG'O5S99fy!#6_&!uL$pQ8qO:O3S9:!#91%tQ1jf{!#tU&O5S9;fzfx!s\%!#<q+2!#=y=2!#=y7;S9<Q1rQ!%4M'!sS%3!#=b79=O!$Lm&!#<f&!#Qm$1ftfsO3S9>!u_1!uP3!#<f'S9?!uP+!uA3!#<i%S9@Q3yfp!#}4$9A!#}|%p!#}|1r!#}'69B!$AJ8qO2S9C!sx&D!sk&9C!#~-7sO!#~-79E!$[][!$VQWW!%Hr/S9F!%HuF!$`-'!%Hu@!xc+5{O!$^~]!#@:-i2Q1e!s1$Qf0O1Q6fQ9>O1S9G!y0A!#Ab'S9H!y0<!#Ae%S9IQ9AQ!xS29DQ!wbu!w5JY!w5Q!#Ym$!w5g!s+$Ef0O1i2R1rn10212012R01021112Q1112Ef9f8!#Db&!s+$RQ95Q!#4]-98Q9:Q9<!$aQ+9=!$eN19=!$eN-9=!$eN'!~o29>Q9?Q9@g025eS9J!sW&5{!$fF2{!sv$S9K!s7,2\O3S9LO2g026?S9MQ9KQ9L!#GG%!ze$3!#@Y%!ux/!z&%9GQ9HQ9IQ!tB+2\!tB22\!tB&N!s7,!tB%OO2Q9JQ9NQ9!#_N$!$i%$!t=8!w7$!w2o!#6s'!#M859PQ5B!w=,P!$ev$9Q!w><Q9MQ6]Q6^!vT'B!#MD$!vRK_!t>/2_!t>&R!v3'_O2S9S!v4f3yfjQ1LO!&AK&j!#8$1l!#6}5!#7}8kO2S9T!sr-Q9T!#7z7m!#7z7!#3;;6bQ6df0fzfKO!$duZ!xj>9Q!xp+fwfvO3S9U!s5&v!%UO$9VO2S9W!xY>JQ6^Q9WQ9MQ9UQ9Vf!|/IMQ9R!s]$!x7ff@f?OkOB!#Pu&uO2!$7g,8Yg026Yfpfo!$gyW!$m1p!$gr93O6O7!$Ud+[!$Q=B!s+$KS9X!tq'rQ4df1O2Q77!$QM-!s+$KS9Yf0Q1cfyQ1vO2fyfJO3!yeYS9Z!$plS9XQ!tO%wfxQ1`O2fxfI!tO][O4O6Q8Sg028:!xE$9ZQ!s<%!$i'&!s-C!s+$!$iK'!$ht$!$i$2!#XC10!$j~%!sP%0OB!sr'!#WM0!&G}&c!%#5%!&G}&Bf^O?Q2`g029[!sP$!#Iu'Q2J!#Ix-Q2L!#I{$!#V%%aO2!%#U,EfDOIfC!sB%g02;7O2fBQ2UfA!#Sr-ei2S3Rmc!uA$Si2T2R!%a2$T!s+$Fi2U3Rcl!s3$Ui2V3RPD!s3$Vi2W3RBV!s3$W!}P/i2X3SP!}W%Xi2Y3SP!&M;$Yi2Z3SPs!s3$Zi2[3FRS!s3$[i2\2WM!s2$\i2]2MU!s2$]i2^2MI!s2$^i2_3HBB!s3$_i2`3EM!t3%`!s+$Di2a2f!u?%ai2b1!$n>$bi2c2t!%V[$ci2d2g!s2%di2e2s!s2%ei2f3x3!$pc$fi2g3x3!$`z$gi2h3x29!s3$hi2i3x!|b&ii2j3x25!s3$ji2k3x24!s3$ki2l3x2!#P\$li2m3x1!sg%mi2n3x1!sg%ni2o3x1!}^%oi2p3x16!s3$pi2q3x1!sg%qi2r3x1!t]%ri2s2x!sf%si2t2x!se%ti2u2x!sd%ui2v2x!tf%vi2w2!%oU%wi2x3wb!wQ%xi2y2!x'&yi2z2!vv&zi2{2!xP&{i2|2P!s>%|i2}2m!tS%}i2~1R!s1$~i301fpB01!vN&Ii316curle!y\$31i322n!tO$32i332!z$%33i341!yy$3!vS%1i351!y0$35o").
Qed.

Ltac ast_fin s t T mc n1 curlen nextlen' f R m0 ER OK2 FRS SPs SPb SPH :=
  match goal with H : EM ?mm _ _ ?pb ?pd ?wb (wz ?bv), HB : bv_unsigned ?wb mod _ = ?bb mod _, MUr : munch _ m0 ?mm, WMr : wmono bsegs m0 ?mm
    |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply (ast_tail s t T mc n1 curlen nextlen' f R m0 pb pd bb bv wb);
    [exact H| exact HB| eassumption| exact MUr| exact WMr| exact FRS| exact SPs| exact SPb| exact SPH| exact ER| exact OK2| | | | | |] end.

Lemma ast_emit : forall (s : deflate_state) (t : tree_id) (bfc bdl : arr) (T mc n1 : Z) (f : nat) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV prevlen curlen nextlen' count mx mn : Z) (wbb : word)
    (x1 x5 x8 x10 x12 x16 x18 x19 x22 x24 x25 x28 x29 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bsegs m ->
  munch (Wem L) m0 m -> wmono bsegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono bsegs m0 m' -> ART RT Σ m') ->
  rw_cells bsegs m0 (bv_unsigned sp) (ast_slots L T mc) -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + 65536 <= bv_unsigned sp -> bv_unsigned sp + 192 <= 2^47 ->
  ct_readable (Wem L) m0 (dl_As L + 2748) bfc bdl 39 -> bfc = ds_bl_tree_fc s -> bdl = ds_bl_tree_dl s ->
  (forall i, 0 <= i < 19 -> 0 <= arr_get bfc i < 32768) ->
  0 <= curlen <= 15 -> 0 <= nextlen' < 65536 -> 0 <= n1 <= mc + 1 -> mc + 1 < 2^31 ->
  0 <= BV <= 16 -> 0 <= PD -> 0 <= count < 138 -> (mn = 3 \/ mn = 4) -> -1 <= prevlen <= 15 ->
  (mn = 4 \/ prevlen = curlen \/ curlen = 0) ->
  R = send_tree_loop f (sbs_run (upd4 s PB PD BB BV) (st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1))) t mc n1 curlen nextlen' 0
        (fst (tree_counts curlen nextlen')) (snd (tree_counts curlen nextlen')) ->
  sbs_ok 65536 (upd4 s PB PD BB BV) (st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1)) ->
  send_tree_ok 65536 f (sbs_run (upd4 s PB PD BB BV) (st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1))) t mc n1 curlen nextlen' 0
        (fst (tree_counts curlen nextlen')) (snd (tree_counts curlen nextlen')) ->
  evt bsegs (ast_trip_post L s t T mc n1 nextlen' f R sp gp tp F fc m0)
      (MS (astR L x1 x5 (wz mn) (wz (count + 1)) x8 (wz n1) x10 x12 x16 (wz mx) x18 x19 (wz curlen) x22 x24 x25 (wz nextlen') x28 x29 (wz prevlen) (wz count) sp gp tp)
          F (wz ST_EMIT) fc None m (seg_rom bsegs)).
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
        callA (astRZ138 RT AF Σ L LAY INs INb s bfc bdl T mc n1 nextlen' curlen count (arr_get bfc 18) (arr_get bdl 18) PB PD BB BV wbb m0).
        1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
        1:{ exact FRS. } 1:{ exact SPs. } 1:{ exact SPb. } 1:{ exact SPH. } 1:{ exact RDB. }
        1:{ apply RBf. lia. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ lia. } 1:{ exact OK1. }
        clear MU WM MI EMH HBB.
        ast_fin s t T mc n1 curlen nextlen' f R m0 ER OK2 FRS SPs SPb SPH; try assumption; try lia.
        { repeat (apply sbF_BV_range; [|first [assumption| lia]]). exact RBV. }
        { repeat apply sbF_PD_nonneg. exact RPD. }
      * assert (ESC : st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1) = [(arr_get bfc 17, arr_get bdl 17); (count - 2, 3)]).
        { unfold st_calls, REPZ_3_10. rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite (proj2 (Z.eqb_eq curlen 0)) by lia.
          rewrite (proj2 (Z.leb_le _ _)) by lia. cbn [negb]. rewrite blc_flat, <- Ebfc, <- Ebdl. replace (count + 1 - 3) with (count - 2) by lia. reflexivity. }
        rewrite ESC in ER, OK1, OK2. clear ESC. rewrite !sbs_run_cons_flat in ER, OK2. cbn [sbs_run] in ER, OK2.
        pose proof OK1 as OKc. apply sbs_ok_cons_flat in OKc. destruct OKc as (Rl1 & _ & _).
        callA (astRZ10 RT AF Σ L LAY INs INb s bfc bdl T mc n1 nextlen' curlen count (arr_get bfc 17) (arr_get bdl 17) PB PD BB BV wbb m0).
        1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
        1:{ exact FRS. } 1:{ exact SPs. } 1:{ exact SPb. } 1:{ exact SPH. } 1:{ exact RDB. }
        1:{ apply RBf. lia. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ lia. } 1:{ exact OK1. }
        clear MU WM MI EMH HBB.
        ast_fin s t T mc n1 curlen nextlen' f R m0 ER OK2 FRS SPs SPb SPH; try assumption; try lia.
        { repeat (apply sbF_BV_range; [|first [assumption| lia]]). exact RBV. }
        { repeat apply sbF_PD_nonneg. exact RPD. }
    +
      zstep. br_cases_s K4.
      *
        assert (ESC : st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1)
                      = [(arr_get bfc curlen, arr_get bdl curlen); (arr_get bfc 16, arr_get bdl 16); (count - 3, 2)]).
        { unfold st_calls, REP_3_6. rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite (proj2 (Z.eqb_neq curlen 0)) by lia.
          rewrite (proj2 (Z.eqb_neq curlen prevlen)) by lia. cbn [negb app]. rewrite !blc_flat, <- Ebfc, <- Ebdl. replace (count + 1 - 1 - 3) with (count - 3) by lia. reflexivity. }
        rewrite ESC in ER, OK1, OK2. clear ESC. rewrite !sbs_run_cons_flat in ER, OK2. cbn [sbs_run] in ER, OK2.
        apply sbs_ok_cons_flat in OK1. destruct OK1 as (Rl1 & ROOM1 & OK1).
        pose proof OK1 as OKc. apply sbs_ok_cons_flat in OKc. destruct OKc as (Rl2 & _ & _).
        callA (astB RT AF Σ L LAY INs INb s bfc bdl T mc n1 nextlen' curlen count (arr_get bfc curlen) (arr_get bdl curlen) PB PD BB BV wbb m0).
        1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
        1:{ exact FRS. } 1:{ exact SPs. } 1:{ exact SPb. } 1:{ exact SPH. } 1:{ exact RDB. } 1:{ lia. }
        1:{ apply RBf. lia. } 1:{ exact Rl1. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact ROOM1. }
        clear MU WM MI EMH HBB.
        pose proof (sbF_BV_range BV (arr_get bdl curlen) RBV Rl1) as RBV1. pose proof (sbF_PD_range PD BV (arr_get bdl curlen) RPD) as RPD1.
        match goal with H : EM ?mm _ _ ?pb ?pd ?wb (wz ?bv), HB : bv_unsigned ?wb mod _ = ?bb mod _, MUr : munch _ m0 ?mm, WMr : wmono bsegs m0 ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
          callA (astR36 RT AF Σ L LAY INs INb s bfc bdl T mc n1 nextlen' curlen count (arr_get bfc 16) (arr_get bdl 16) pb pd bb bv wb m0);
          [reflexivity| reflexivity| exact H| exact HB| eassumption| exact MUr| exact WMr| exact AM| exact FRS| exact SPs| exact SPb| exact SPH| exact RDB
          | apply RBf; lia| exact RBV1| lia| lia| exact OK1|] end.
        match goal with MUo : munch _ m0 ?mb, MUc : munch _ m0 ?mc |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
          lazymatch mb with mc => fail | _ => clear MUo; try match goal with H : wmono bsegs m0 mb |- _ => clear H end;
            try match goal with H : mem_inv bsegs mb |- _ => clear H end; try match goal with H : EM mb _ _ _ _ _ _ |- _ => clear H end;
            try match goal with H : bv_unsigned _ mod _ = sbF_BB BB _ _ _ mod _ |- _ => clear H end end end.
        ast_fin s t T mc n1 curlen nextlen' f R m0 ER OK2 FRS SPs SPb SPH; try assumption; try lia.
        { repeat (apply sbF_BV_range; [|first [assumption| lia]]). exact RBV. }
        { repeat apply sbF_PD_nonneg. exact RPD. }
      *
        assert (ESC : st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1) = [(arr_get bfc 16, arr_get bdl 16); (count + 1 - 3, 2)]).
        { unfold st_calls, REP_3_6. rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite (proj2 (Z.eqb_neq curlen 0)) by lia.
          rewrite (proj2 (Z.eqb_eq curlen prevlen)) by lia. cbn [negb app]. rewrite !blc_flat, <- Ebfc, <- Ebdl. reflexivity. }
        rewrite ESC in ER, OK1, OK2. clear ESC. rewrite !sbs_run_cons_flat in ER, OK2. cbn [sbs_run] in ER, OK2.
        pose proof OK1 as OKc. apply sbs_ok_cons_flat in OKc. destruct OKc as (Rl1 & _ & _).
        apply (rw_cells_transport bsegs _ _ _ _ _ FRS) in MU as FR; [| exact WM| cbn [disjoint_from cells_size csize Nat.add ast_slots]; lia]. unfold ast_slots in FR.
        zstep. zstep. gTi. clear FR.
        callA (astR36 RT AF Σ L LAY INs INb s bfc bdl T mc n1 nextlen' curlen (count + 1) (arr_get bfc 16) (arr_get bdl 16) PB PD BB BV wbb m0).
        1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
        1:{ exact FRS. } 1:{ exact SPs. } 1:{ exact SPb. } 1:{ exact SPH. } 1:{ exact RDB. }
        1:{ apply RBf. lia. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ lia. } 1:{ exact OK1. }
        clear MU WM MI EMH HBB.
        ast_fin s t T mc n1 curlen nextlen' f R m0 ER OK2 FRS SPs SPb SPH; try assumption; try lia.
        { repeat (apply sbF_BV_range; [|first [assumption| lia]]). exact RBV. }
        { repeat apply sbF_PD_nonneg. exact RPD. }
  -
    assert (ESC : st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1) = repeat (arr_get bfc curlen, arr_get bdl curlen) (S (Z.to_nat count))).
    { unfold st_calls. rewrite (proj2 (Z.ltb_lt _ _)) by lia. rewrite blc_flat, <- Ebfc, <- Ebdl. f_equal. lia. }
    rewrite ESC in ER, OK1, OK2. clear ESC.
    apply (rw_cells_transport bsegs _ _ _ _ _ FRS) in MU as FR; [| exact WM| cbn [disjoint_from cells_size csize Nat.add ast_slots]; lia]. unfold ast_slots in FR.
    zstep. gTi. zstep. gTi. zstep. shl_norm. zstep. zstep. gTi. zstep. clear FR.
    reg_as (count + 1) (Z.of_nat (S (Z.to_nat count))).
    callA (astA_rep RT AF Σ L LAY INs INb (Z.to_nat count) s bfc bdl n1 nextlen' curlen (arr_get bfc curlen) (arr_get bdl curlen)
                 (sbs_run (upd4 s PB PD BB BV) (repeat (arr_get bfc curlen, arr_get bdl curlen) (S (Z.to_nat count)))) m0 PB PD BB BV wbb).
    1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
    1:{ exact RDB. } 1:{ lia. } 1:{ apply RBf. lia. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ lia. } 1:{ exact OK1. } 1:{ reflexivity. }
    clear MU WM MI EMH HBB.
    match goal with E : sbs_run _ _ = upd4 _ _ _ _ _ |- _ => rewrite E in ER, OK2 end.
    ast_fin s t T mc n1 curlen nextlen' f R m0 ER OK2 FRS SPs SPb SPH; try assumption; try lia.
Qed.
End STT.
