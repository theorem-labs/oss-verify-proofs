(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_tr_st12.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed. *)
(* reloc-zl14g5 0652fc1c6fbdd0f64c892589d38c9069 *)
                                               
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_tr_cb3 Z_tr_scan1 Z_tr_st1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees SendModel BitsModel BitsModel2 FillWinModel TrSmallModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_tr_st12 () := KReplay.lz_vm "#$+iI99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1P6Z_drep4dlay00!t&pZ<DeflateState=d!s3%_state!t9~te7tree_id00I47Corelib7Numbers7BinNums1Z!sD/4Init9Datatypes3nat00I45stdpp9bitvector;definitions2bv00K!t-=N02!sD=8positive!sKI3!tx<6option00C!vmp6ZIface3arrC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!uBG1!txpP9Z_tr_emit2EMC!wx@7Z_to_bv!vk25Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!t-A;bv_unsigned!sp<3pow!yL>Z02!v>o3Lib3Mem7mem_inv!t&s5Image5psegs!t&tFrame5munchK!{f;4list02!|-<4prod!}^/!sF8!zRr!#6R%5dl_As!xx=add!tF}b!vQB1!wuzwmono!#4;p5Trees>send_tree_loop!t1q9SendModel4upd4!}W@1C!#9,;fst!uqw;!ul$counts!tK=snd!v3{<!wB,ok!#6=73and!#6>=2le!sB>t!#788or00C!t;8not!z}s4Exec3evt!#:=vst12<st_trip_pos!u4t6MState2MS!u5q8!u5'3stRK!#?kB!#:Yo6Common8PropExec7seg_rom!y$88eq_ind_r!sD86!sD%!#8s<bool!z|>3eqb!y,{>!~:-_nz!v`~c5v_xor!u\<4lxorK!#AR:!#8~s7ZBridgeBinr64!#Ao'_lit!t9{6zr!t,$4!ux&9micromega9SatDivModCZ_mod_nonneg!s,&!vQ<>pow_pos!sN&!#4u74True!ys>:pow!sf9!z_,:comparison!sp>7!sL%eI!uV5:ZM!s1';!s\%!vu$!#Lq=!#>d$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eK!~<@uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!t8E7!wo<8B!uq&C!z`@CZ!sT$Checker_soundK!#7b@1!sxA=!sx0C!zt<4find!#RO@3Sem5alu64K!sN@5Instr5aluop06!#;_~7alu_xor!#64r8StepFast;sf_evt_step!#JTx3mkRK!#YdC1!#T,@D!#U5%_obligation_1!wkHinstr0:K!#X8G4tree02!sSO1!#ApC1!z3;?!s<2>!t,$!sE+:fetch_wor!|0C2!t0Z8is_ecallI!vhM0!#[zADecodeC:d!s-$_any!zz|8sf_congTK!uuY>machine_result01I!snY=!sn'!#d+%!~o~c7v_sltiu!|=A9bv_!#]BBb2z!sC=ltb!#_VAbv_wrap!#CUz7zr_l!#5Ou!t-';!vf&_b2z!#8;M5!#d`H4sext!xu~c9alu!u7%!#5[M8!t`~c6v_subw!yLA8bv_s!yM$!z8<sub!#JA~b2z!#>BH32!y,N2!szFlow3!#SK~c6w!wH$!y#N=!y#~c6v_xori!t1~c8!#AT%i!ujN3!#:,~_cong!#@YA6bv_!#gDq!tU07sf_btg!#^&{8st_latch!#PM?1K!#a,:2!s@<1!#eq?!x#p1P:!uG%can19!#Z@%mn!#OjE!tU~!tU'x!x%{=!#\~-0!~[~c6!{J$i!#5mD2w0!{ps4StepD!#\b'!#JX&add!#7xM1!#4f~8alu!v>$!z-F6!#TjH1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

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

Definition st_trip_post (L : dlay) (s : deflate_state) (t : tree_id) (T mc n1 nextlen' : Z) (f : nat) (R : deflate_state)
    (ra sp gp tp s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists s6 s7 s8 wbb PB' PD' BB' BV' prevlen' count' mx' mn' pcx m',
    ms' = MS (stR L T (mc + 1) n1 nextlen' ra sp gp tp (wz prevlen') (wz count') (wz count') (wz mx') (wz mn') (wz prevlen') s6 s7 s8 s9 s10 s11)
             F (wz pcx) fc None m' (seg_rom psegs)
    /\ munch (Wem L) m0 m' /\ wmono psegs m0 m' /\ mem_inv psegs m'
    /\ EM m' L s PB' PD' wbb (wz BV') /\ bv_unsigned wbb mod 2^16 = BB' mod 2^16
    /\ R = send_tree_loop f (upd4 s PB' PD' BB' BV') t mc n1 prevlen' nextlen' count' mx' mn'
    /\ send_tree_ok 65536 f (upd4 s PB' PD' BB' BV') t mc n1 prevlen' nextlen' count' mx' mn'
    /\ 0 <= BV' <= 16 /\ 0 <= PD' /\ 0 <= count' < mx' /\ (mx' = 138 \/ mx' = 6 \/ mx' = 7) /\ (mn' = 3 \/ mn' = 4)
    /\ -1 <= prevlen' <= 15
    /\ ((pcx = 0x1f2dc /\ n1 <= mc) \/ (pcx = 0x1f780 /\ n1 = mc + 1)).

Lemma st_latch : forall (L : dlay) (s : deflate_state) (t : tree_id) (T mc n1 nextlen' : Z) (f : nat) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV prevlen' count' mx' mn' : Z) (wbb : word)
    (ra sp gp tp s1 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv psegs m ->
  munch (Wem L) m0 m -> wmono psegs m0 m ->
  R = send_tree_loop f (upd4 s PB PD BB BV) t mc n1 prevlen' nextlen' count' mx' mn' ->
  send_tree_ok 65536 f (upd4 s PB PD BB BV) t mc n1 prevlen' nextlen' count' mx' mn' ->
  0 <= BV <= 16 -> 0 <= PD -> 0 <= count' < mx' -> (mx' = 138 \/ mx' = 6 \/ mx' = 7) -> (mn' = 3 \/ mn' = 4) -> -1 <= prevlen' <= 15 ->
  0 <= n1 <= mc + 1 -> mc + 1 < 2^31 ->
  evt psegs (st_trip_post L s t T mc n1 nextlen' f R ra sp gp tp s9 s10 s11 F fc m0)
      (MS (stR L T (mc + 1) n1 nextlen' ra sp gp tp (wz prevlen') s1 (wz count') (wz mx') (wz mn') s5 s6 s7 s8 s9 s10 s11) F (wz 0x1f2d0) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EMH HBB MI MU WM ER OK RBV RPD Rc Rmx Rmn Rpl Rn Rmc. unfold stR.
  zs2. zs2. zstep. br_cases_s K.
  - apply evt_done. unfold st_trip_post, stR. exists s6, s7, s8, wbb, PB, PD, BB, BV, prevlen', count', mx', mn'. do 2 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact EMH|]. split; [exact HBB|].
    split; [exact ER|]. split; [exact OK|]. split; [exact RBV|]. split; [exact RPD|]. split; [exact Rc|].
    split; [exact Rmx|]. split; [exact Rmn|]. split; [exact Rpl|]. right. split; [reflexivity| lia].
  - apply evt_done. unfold st_trip_post, stR. exists s6, s7, s8, wbb, PB, PD, BB, BV, prevlen', count', mx', mn'. do 2 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact EMH|]. split; [exact HBB|].
    split; [exact ER|]. split; [exact OK|]. split; [exact RBV|]. split; [exact RPD|]. split; [exact Rc|].
    split; [exact Rmx|]. split; [exact Rmn|]. split; [exact Rpl|]. left. split; [reflexivity| lia].
Qed.

Lemma st_tail : forall (L : dlay) (s : deflate_state) (t : tree_id) (T mc n1 curlen nextlen' : Z) (f : nat) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV pcx : Z) (wbb : word)
    (ra sp gp tp s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv psegs m ->
  munch (Wem L) m0 m -> wmono psegs m0 m ->
  R = send_tree_loop f (upd4 s PB PD BB BV) t mc n1 curlen nextlen' 0 (fst (tree_counts curlen nextlen')) (snd (tree_counts curlen nextlen')) ->
  send_tree_ok 65536 f (upd4 s PB PD BB BV) t mc n1 curlen nextlen' 0 (fst (tree_counts curlen nextlen')) (snd (tree_counts curlen nextlen')) ->
  0 <= BV <= 16 -> 0 <= PD -> 0 <= curlen <= 15 -> 0 <= nextlen' < 65536 -> 0 <= n1 <= mc + 1 -> mc + 1 < 2^31 ->
  ((pcx = 0x1f3a0 /\ nextlen' <> 0) \/ (pcx = 0x1f774 /\ nextlen' = 0)) ->
  evt psegs (st_trip_post L s t T mc n1 nextlen' f R ra sp gp tp s9 s10 s11 F fc m0)
      (MS (stR L T (mc + 1) n1 nextlen' ra sp gp tp (wz curlen) s1 (wz 0) s3 s4 s5 s6 s7 s8 s9 s10 s11) F (wz pcx) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_tr_st12 ()) [] "#&/#p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000g001LS10g0037g004\S11Q!s%-g005:Q!sG$5YS12g006<S13g006ZS14Q!s%1g007?S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g007dS1=Q12Q13Q17O1O1O1pB1000S1>g008F!t[/Q1<!s%Mg009_Q!tx$:KS1?!to$!tg&@O1S1AQ1<O2!tK'!tk$BO1S1CQ!tI$;0f0fQfPfFfEfAg00<KS1DQ1;fCO2O7g00=1S1E!vB%=KS1Fg00=kS1GQ1;fBO2g00>US1Hg00?2S1I!tO/JQ1IQ!v4%KO2S1LO2Q1FfEQ1LO2O3g00?Pg00@lS1Mf2!sr$BHg00CdS1Ng00DDS1O!v3%O2S1Pg00DdS1Q!w{+EDS1RfTO1g00F_S1SQ!s5%Q!tV&4Q!v0&!s++!th&T!wK%!s$&2O4Q1NQ1PQ!t&'Q!sq1?!st-!s%/!s8%!w-$U!t#%V!t#0!t'$Q!te7!tk8!sj&W!sj5!to4g00G<S1X!s}%SQ!s0'!t/2!s%5:!t'4!s$$S1YO2O4g00HWS1ZQ1PO1O3O3O3fJf3!wr$I7Q1MfKf4O3Q1EQ10fMg00JSS1[fNg00L6S1\fUfKfJfIfHO5fTfR!yr$Og00MSS1]g00N1S1^!u:+NNS1_fPfOO2S1`!t5$OnS1a!wL'`O3O:!s=$PKS1bQ1YfOQ1\fVfL!t6%O5fUfS!t6%Q1]Q!t&'Q1_fQfPO2S1cO3Q!sx,cO3O;g00R0S1dg00RKS1eQ1]fJO2Q1efJQ1KO2!s2$Q1]fMO2Q1d!s3&TO2S1fQ1efT!y,'?!yl/gO1S1hO1S1i!si%dQ1fg00RgS1jfTQ!w&$!sv-W!tA%WQ1SfX!sx$5!x[$!sK$jQ1SfY!s<,Q1HQ!|`&?Q!t4%kO1S1lO2S1m!|K$SCS1n!t,$EQ11fO!x}7!z'+!{$+4Q!so%o!u;%p!y%,qO1S1rO1S1s!s;,t!wU$S]S1u!t6&WQ1]O3S1v!tu%!tM7!tD5!s2+o!zG3w!s3/xO3Q1v!v0%!uQ-PQ1tO3Q!tQ+X!tQ&y!tQ1PQ!sg%y!v=$T6S1zQ1Mg00UOS1{f`f_f^f]f\f[fYfXfWfOfNfMfLfDfCfBfAf@fVOCg00W4S1|g00XNS1}f`f]Q1Sf\!wc,!sg$!sc&Q!#6>$ZO2fK!s2%Q1]O2S1~!|#%fGfFfE!t1%OEfA!sV&QO2f@g00YiS20Q1<O1S21f?g00ZKS22Q1MO1O7O3f0!uV,Q!u}2Y!u}%23!u}1R!sM2Z!sM&4O1Q!v0$Q1{fbfa!v/+[fZfY!}q%fN!t|,fXOCQ1|Q1}fbf_Q1Sf^!uy-]f[!sY'!uI&\O2fMQ1~!}c'!ur,OEfC!sK&SO2fBQ21fAQ!u\-S25f0!t}&TQ!z3&[oS26!}|$t!s+$!uF'^!uF&7!uF/ffefdfc!uN$!uL%UfTfSfR!tX-\!uF+ffcQ1Sfb!uF-af_!sY'!ty&`O2S28fQQ1~!v9&M!uQ,OEfG!sN&1O2fFQ21fE!uI19!#>3$i203pcxpB0120!u<,]!u<&:O1g00\MS2;Q1PQ1_f_f^O2!s2$EQ10f]Q1[f^Q1\fe!wp&XO5S2<fd!x3'!#5`-f0O3S2=!#5Y'!s6%>O:O3i211p!tU$1f>!#9Q-\iS2?!s1%]IS2@!tP%S2A!v=$TO1S2B!s1$gO1S2Cn010!s#$20000Q!sa$Q!sS&!#5t'2D!s6$6O1S2E!sX1O4S2Fg00]fS2G!ws$0O3O6!ue&\Q1[f]Q1\fd!uc%fWO5S2Hfc!zp'!#8G/2F!#8>-2F!#98$Q!vk+`f_!vk&bQ1Yf_Q1\ff!~a$ZfYO5S2Ife!yM&`Q1]Q2=Q2>O;!vE4!u]'@!sx%S2JQ2BQ!v';JQ2DQ!un7KQ2G!u<$1!ui%!tc$^Q!x<;Q2K!uU0KO3O;Q26!#D9$_M!z@&aO2S2LQ28O2Q1<!vg$<f0!sC%g00`oS2Mfb!sM%NO2S2OO3i221b!u]$2!sw$1f!t4%E!sh$DQ1;Q2Mf0Q1G!s1$LO2S2PO2O2Q!sd%31z!sd$3!sd&`!sd6bf0!sX+!sS%g00aMS2Q!sM0af`O2O2S2RO2!t>'8O2S2Sg00agS2Tf`g00cRS2U!s0$e1S2VfZQ1!td$W!#<N%Z!#=]&!s>&X!s4'Ff\!#EZ$2!}H%!#H[%2YQ2V!t>%fXO2S2!sw'[!s_&2ZO2Q!sm-!sR&ZO2S2!sx9]g00ebS2^!#=R&:O1S2!yF$`Q1j!sm$JO2S2a!t1'_!#>;%]!#>/%!sS%b!t#'S2c!s/'!#?,%!sg&eg00fJS2fg00ffS2g!sc%f1!w0$000i242Ha!w<$4S2hQ2eQ2f!tD'b!u/-!sF$iQ!u&&lO2S2jQ!to+1l!to,m!td,k!s/'l!t#&!tO%1l!tO,!tI'm!tI0!sk,!tI'n!tI'KO2S2o!tI-K!tI,L!tI,p!s/'q!tI1K!tI5r!sH'X!tA1sf1Q2Qg00gJg00h0!vu'O2Q2aeS2tO1S2uQ2pf4Q!s3%vQ2kf7!s3&wQ2c!{T$Zg00hQS2xO1g00i=S2yQ!s3']Q11f1O2S2zg00j;S2{Q11!sB$jYS2|g00k=S2}!s;'khS2~g00lGS30Q30g00lgS31g00mGS32Q!sQ&Q2~Q!sG$Q!sB%kS33!sB:nOS34!#7~$o:S35!u&$]O2S36g00o]S37g010D!s>$5O2S38O4g010gS39O7S3:Q!t&9Q!s}$Q38g011GS3;Q!t'&YO2O4Q39O7O7Q20Q30O1Q!u29Q!t+EQ3;g011n!s4$!t/%JO2Q1;O3!t4+S3<O8g012Q!sq+31O2S3=g0133f0f2Q2QQ2?g013eS3>O2Q1E!s6%4Ef0f2O2Q3>O3dg015!#JS$]f1O3O4S3?i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!z>$8S3@!su$!#Iv&0O2S3AQ1jf0!#J:3!u%$BQ1jf1!}T$O2S3C!zs-8S3Df0flfGO2i297__arith!tE$9i2:7__sat17!s7$:i2;!s7&5!s7$;i2<!s7&3!s7$<i2=!s7&2!s7$=!s='>!s=&4!s7$>!se'?!s=&6!s7$?!t5'@!s=&8!s7$@i2A!s7&9!s7$AO2O2O6Q2PQ2TfaQ2UfaQ2WQ2YQ2[Q2]Q2`Q2dQ2hQ2iQ2jQ2lQ2mQ2nQ2oQ2qQ2rQ2sQ!}?$Q!}8$Q!}1-!|w$Q!}#&Q2zQ!|n&Q2|!yk9!zD]7!z<'i!{E+S3EO7S3F!{K,<O8Q3=Q3!v:%!w>%!vL%7!x}'G!x}&3AQ1ef0!sv%2S3HQ!xZ3If0fmfHO!wc%!vk%:!wR%!wo%!w{/!wp/!we/!wZ%!wO0!#=60!w^$S!#5M$RO3eg015PS3Jg0168S3KQ!#?:$3S3Lg016d!s6&!so,3LQ2RQ1<eO3g018HS3M!#H]%hfg!#Ha'!#C=$WfVfUfT!#J;,^OCg019mS3N!sD'!#MW&SQ1Rfh!#Zx2!#P_14!#Z&$3OO1S3P!#Pf0O1S3Q!v|%!#IE%!#9V$3S!ut'EO2S3!t?&fbO2S3Uf!sC'!tK%O2S3V!sG&eO2S3W!tm+fd!#Tn-S3X!u/8?!s%4k!tn/YO1S3ZO1S3[!sl%\Q2!#P]&cO2S3]!v,>!v3/4Q!#\34S3^!s{%_!sk'!t_43Z!sO%`!s\+2S3aQ1~!#Zf&!#L`+!sj16O1S3bO1S3!tu$d!sD-4!#JC$3eO1S3fO2S3g!sD,3O!t2%h!s9'iO2S3iOOfI!s8'tO2S3jfHQ21fG!#Me&g01;GS3kQ1B!u=-!ux2!s8/4!s2<3e!vA/l!vT5m!s95ng01;jS3oQ1BQ3nO2O3S3pg01<]Q3KQ3kQ1AQ3cQ3oQ1A!u^$m!y-$3!sA&1IQ17O1!sF-l!sF03f!sA&3fO2!#9o$qQ2EQ1|g01=IS3r!|z$!s+?g01>6!#VD$3sg01>cS3t!sD$iO2Q3sO4S3uQ!s9&]O2S3v!s<$!s9'TO2S3w!sx's!s=%fN!sb+x!sQ'fUO2S3y!tP1!sV'R!sV+z!t#'WO2S3{!sO3J!sO&O4!s~+!sO$|!uV7!s[&Q3a!t,+}!s9&2OO2!t&3L!sL+~!uV,R!sN,!sT1P!sT'40!sR'\!sz4Q3g!sM+1!u+&21!wX=!s]+_!s]&!s6'UO2S4!u$4M!t'+3!v,+TO2S44!u&9Q!sV+5!t#'X!u&6d!sM+6!w--VO2S47!u+?1~O2S48!sb&9!su'V!w15K!t0+:!uZ,SO2S4;!u09O!sW+<!sU&2L!u06h!sM+=!w4%O4!#3$+!#8_-!#c-'O2S4>!#3<1O7Q2QQ1=Q1CO1S4?!t+$CQ3pO2S4@!#D5$4?g01?ES4AQ1MQ3jO2Q4@O3d!#Da'@GS4BO2S4C!#Dd'@gS4DQ3pO1Q4B!sR&1=Q1Og01AgS4E!#n~$4FO1S4GQ3tQ4FQ1QQ!s?$Q!~9$O4O2S4H!tR&Gg01BSS4I!s{&H!#Ec$CDS4JQ!#rU%1DfS4Kg01EnS4LQ1|!z<=!s+%!~L'!#9E$dO2S4MO2S4N!zO&wQ4<O4Q!xy3!wp'S!wI+O!so0fO2S4PO2S4QQ4:O4O4S4R!sZ&XO2S4S!sv1!}`&f0O2S4TQ!{H,!#:y/iO1Q!#=E%4!|2$V!sf&!{H+!sT4!#;y$4WO2Q41O4S4X!}ML!sr4!#;p$4Y!}d+vQ!#5H$!#5>'z!sa2fe!#>>/4ZO2Q!|u'!wa1!|O+!sa&!tA$O2S4[O2Q3~O4Q!|;+40Q42Q!{Z'S4\O4fJQ4>fIQ21fH!#b;,2i2B1tpB012BQ3JQ3KQ3UQ2LO3Q2Of0O5!#[i&1G5S4]Q2Og01HYS4^Q13!|K$TO1S4_O1S4`Q3kQ4`!uF'Q3o!s4-O2O3S4a!#Kr$!#\G31IAS4bg01I^S4cQ2MfcfbO2S4!#AT,S4eO1S4!yN$g!#[L%2S4h!tp%!v4&4bQ4c!#[@&OO2g01J;!~L'!sm&iO2!s/%jQ4h!}&$1!sE,!#e&$!u:+4iO3S4kdQ4kQ2;!s@/!#]:1!tG/!s8%2MfdfcO2S4lO2O2f0!tE%!sV04l!tg/mO1S4nO2S4o!#]|&!#^Q$Q4d!t>8f0!v}-1O2Q!s_/Q!xx$g!#^G'!s^&!}w$pO2Q2TQ4dg01JafcfbQ2UfcQ2V!#]w%S4q!#P^%\!#]P0f^!#]E64rQ2VQ!#]a%S4s!#[d&\!#^57\O2S4t!sn8u!#O/Y3GQ3If0fofJO2S4v!#L\lQ2UfbQ4qQ4rQ4sQ!tp]@Q3Df0fnfI!#NKo4O2O6Q4if0O6i2C1H!s@$C!yC&4j!z-02N!yG1S4wO3eQ!~7$!s@,g01LA!s80O6Q3Jg01MeS4x!~c%NQS4y!~?$;Q4aO3S4zO3S4{g01O<Q2OQ4`!s>$!#OI'4{Q4w!#OI$Q!#OD'i!#OF,!#i+$X!#O$%!#p0+_OC!#5_0RQ!#8k9Q!{?$43O4Q4VQ!#7o+!#5W:Q!#J$;!s/8!#J@03OO1S4|O1S4}!#Ia34~!s9450Q!#Io$50O2O3S51g01PbS52Q4x!#Ir5!si$!#IR,!sA/}!sA&4aO4S53!#IZ$!vCLg!vC?!#AS2!ue%rO1S54!uD+2S55!#9C3Q2QQ!#AS'5!sK$6!#AS&Q!#AN$4>O2Q56O3dQ!#A>&Q4DQ51!#A9-!#@y4!uX$O4O2S57!#@y&Q4I!s^%57!su$!#@o%Q4KQ!#@eJ{!#@P+0!#<^43sQ44!#@I$58!#@I/gO2O2S59Q3~O4O4S5:!#@&%YO2S5!#F01}Q4TQ!#Le+!#>r/j!#@<'O2S5!sY+z!sQ;[!sQ%!#@6$5=!#@6Wj!#@6'!#@3&4NQ4<O4S5>!#CK+!#C30Q1Sff!~l-!t}$?!#@6&!y~2!#@64j!s[%!z2&!#@3'5Q3v!#@3%S5@O4S5AO4fKQ55fJQ21fI!#@6-!#@1+4xQ4pQ4zO3Q4g!#@1/QNQ3T!#;9%!#?I4S1S5BQ1Bg01SXS5CQ2EQ4n!uD'D!#?8&!#<`&f!#<`2!sc$Q!s^$!#t;$O2Q!s]+!#<^&!sQ4Q4f!t1'E!#<y'4gO2S5FQ2TQ4fg01T5S5GQ4e!#6i%!tD:Q5F!tE'EO3eQ4yQ1B!uR%UTS5Hg01V<S5Ig01VhS5JQ3TO1S5KQ5JQ4g!$6U$S5Lg01WP!vG'!t<+5LQ5E!#7D2j!#7F,!#zx$!$-l$V!$$P,`!#7D15:Q!{i5!#4#%oO2!{q%5<Q!z}%S5MQ21Q!xh;!#7G6?!#7S0!#7D-!#]d1!#7n7!$9~'S5N!#7D-OO!#7W3!#a@45Q!#7j&Q!#7j$Rg01Y3Q5I!#Z@+4|O1S5S!#7T+!sn$!#7o+2C!sA-O!#82;!tl$!#Zc$5T!#8//!vQ%!w:0>!#N=:Q5D!~E'!}g05@O4!w9$!#8=2?Q!#850U!}B4!#850RO2S5V!#85155O2Q5V!#853R!#85AT!#85'W!#85/RO1Q5W!#85Y4Q!#85+5O4S5X!#;`3sQ3y!#88%Y!#88/hO2S5ZO2S5[Q43O!#XK+!s:$\!{M9!#BO/MfefdO2!#BU-S5]O2S5^O2!#S@$!#7J4k!#Q|+5_O2S5`!t2&!#7=3!sT+!#Q|$5a!#8l'bO4S5cO4S5d!#8rSk!#R&+5e!#R&'{Q40O4S5f!#;p6T!v^&g!#9-2g!#9--S5!vp$i!zH'!#301!#914k!zD%j!#3?%S5k!#97+3zQ4N!#97'l!{7$LQ5UfKQ21fJ!#945!#60&Q5HQ5IQ!#5q%o!#5q$Q5D!#9D/Y_Q4oQ4^Q!#R7'!}p%!s/$!~\%mO!#R,6Q2MQ5]!sK$S5nO2S5o!#9S2n!#9S22Mf0!s}%2Q5o!#9K72MQ4n!sJ&S5p!#9C+oO2S5qQ2TQ4nQ5GQ4m!#9>52MQ5q!t0+pO3e!#UE%4oQ!#I>'5mO3S5rO3S5sg01[B!sD$`!s>$!#8x+sQ5p!#8x2k!#8z,!$;C$Z!$@h1KfaOCS5t!x'&!zT5!yn8!x}/!#;Q/!|Q$uO!#@U,!yl05lO4S5v!y$9!#ImE!s;C!#ll+S5w!#8u4x!s95y!#90&y!yR%zQ52!#lc+!tZ%3b!sR%{!#8U,x!#8p<w!sA&5mO4S5|!#I|5!vx&!#5H7!#8m$o!v]+!#58'5\Q5c!#E0$5vO4S5}!$E2&!#J50!v3%q!u]1~O2S60!}94!#9'0zO2S61!#9'2UO2Q61!#9'3z!#9'A|!#9'&62!#9'/zO1Q62!#9'Y59!#9''3zO4S63!#4Z+!#5:0f!#|i$64Q3xO4O4S6!#bH%f[O2S66!t$1!#8r9ffe!#8r167O2S68O2!#Kb%!#7J3l!#JZ-69!tj'8!sQ;!#JZ/6:O4S6;!#J]Ul!#J]4Q!#<F$6<!y|<!}v567!si%O!#o=/!#9''h!#K316=!~:+!#<c0!#9$4l!#K3&<O4S6>!#K6,OQ3{!#8}&6?O4S6@O4fMQ60fLQ21fK!#K683KQ5^Q5rO3Q5of0O5!#5L%5tQ!|$$!{T4!#3e3!#F914!|R4!s%;!sM2!s/%h!#3b2!s$=S6A!s95B!#47%6BO2O3S6Cg01\gS6D!#49&]!#3i+!sf$!#4+&3Q3PO1S6E!~e4!tm-!#~B,!tB-FQ3oQ6EQ6F!tB%GO2S6H!#4_%!#3f@!vU/p!t&5O1S6IO2S6J!#3z@6CO2S6K!#3z160O2Q6K!#3z26C!#3z@!u1$!#3z$L!#3z-!s^$6L!#q+$]SS6MQ!#3|@!#3]-!|B82MQ67!#=M%!|:'!#3q'Q66Q!}{'!{2%f!{17i2D1y!{6$Dg01_5S6NQ1;Q60Q4yQ6E!s2$GO3O3Q6Jg01_ZS6OQ5~Q6I!wy$G!#jA%!w,%PO5O4!#@U%!$KO'efdO2S6Q!$KO71!$Rz,l!#>g,!$1I$!$PV%!$+S,bOCS6R!vNY!$I\%3sO4S6S!vH?Q6J!vI5!#k;0!uU%6Q!$MX6!uL,!ty[!v\,ffeO2S6T!v\7S6U!xgB!tB0!#7%G!#Wd'!s{%!#6Y-6?O4!v<D6QQ2?!u5$EQ10fdQ1[feQ1\fl!$PG&O5S6Vfk!#D@&Q1]!ud%f0!uZ9W!sE,!w15S6XO:O3!$QX%fQ1\fm!$S-&O5S6Yfl!yj'!t7,1!t79Z!sE,!t77[O;!uK$!xj&f2!sM%i2E1cn0112E!sR,\!#:n%6\O2O3i2F2OKpB112Fi2G2ER!s2$G!$\:%0fcQ1[fdQ1\fk!$V<&O5S6]fj!#YX&!u3$BQ2D!ud-eQ!vf4!sH$;!}J&!tQ%2DO2!#:P%F!s+$G!tC1!t44CQ2E!t4A!sH$!t42E!t43!v1$201020101f6f5!#o@%2!vd/!|P/!v`0^!v`'^O2!$Xw%!sY+T!sY9_!#3T/m!#3V,!#mY$\!$ax1Mfc!$_P$!}V5!s+0uQ5[!#U|+OO4S6`!#?Q2!}u;gffO2!z,7!#@l7fj!#@_$aQ4<!#VN,\O2S6b!t>1!#DZ9!t>%!#DZ,!#@}$5!#DT7m!#DT/c!t%&!#X40!sQ/!#DT0dO!#h0Vm!#DQ359!#Gl%e!#5j+6S!#C{2i!#C{2f!#4H&!#Gl1!#C{4m!u|'0O4S6g!#C{+58Q4QQ!$1t,NQ6JfMQ21fL!#514g01a;S6h!#:F5!$ht+!|/$6U!zh5!xi-!zG+XQ68!$f|%Q!$f94fGfFf6f5fCfB!sp$!#6U,eQ1[ffQ!#5526WQ!#5f$S6i!}u&gQ1\fn!tt'O5fm!u4'!sW$ZQ6[O;S6j!$OJ'!$T%$6k!$Wy%!#5B'!#606l!~S%1!~S$!#5$/!#8F%!#4O8!to$m!#7Z'!#7K3!#4t$S6nQ2Vfb!#~u$6o!$#Y%b!$#Y1d!#~i66p!$^r+`O2S6q!sl&r!s_&6q!$#c7bO2!su8s!#}bG!$OT1g01b\S6t!$Nr%!$O^%!$OG:!$OD?6Q37Q36O!$O<%6u!sVE!$X;&2BO2S6vO!$X>'!$Od9Q1dQ!xd,BO2O2f0!sA$9!$#kT!#9c3!x~;!#9c&S6w!x~=!#9f$S6xQ6oQ6pQ6rQ!wXYQ!wSJ!v~PCO2S6y!v~RC!v~k!#<U17f6!#<U'!#3:'6iQ6jQ1n!#<g%6l!#Ma&!#MX'7!#MF+zO1S6{O3!sV02B!%&=%!s4%CO3!~X66mQ6ng01c:S6|!#={&BQ!ss12B!ss$S6}!s7-CO3S6~O2g01cTS70Q6}Q6~!#?G%!zJ$3!#7+%!yl'6wQ6xQ!t5,C!t53C!t5%71!s7-CO3S72O2Q6|Q71Q72!t0'C!t05!vvV!#DE/!#6%173Q2D!vb+73Q2EO3!v`9Q7!$yY%!so$DO3S74!s7-EO3S75!u0'DO2!v8BE!tG/2E!sg$!sd'E!sd3!ul>2Vf_!#6C$76!#71%_!#711a!#6:677!#71+]O2S78!sl&9!s_&78!#717_!#7187:!~WI!$_bWF!$g3C!~t@5Q11g01cnS7;!$>0&37Q38!~{&Q3EO7!$_fB!sp$H!#<}%!sn&f1O2Q1ef!$`j%!$nX-8Q!$:-/!#3LMS7<f?f>Oa!#H8&_O2f0O!t[%CQ5ug01dLfefdQ2V!$=0%S7=!xj&^!xj2`!ws8>Q2VQ!$<|%S7?!sU&4t!x`8^!x`:@!x`Gp-0Q!$eGpg01eo!sB7f3O6!$mN-:!xACi2H4__p!$k6$HS7A!t{'dQ3A!xJ$3B!xA/!s+$HS7Bf0Q1efn!xd$fnfIO3!xY[CQ7=Q7>Q7?Q!vnIQ7AQ!tO%jfmQ1YO2fmfH!tO]DO4O6Q5ng01fS!yk$7CQ!s<%OBOBi2I3sfE!sT$IOB!s-9!s+$F!s+$G!#OO+!#HQ-!%5N$!#Gy&!%1Q+[OCS7E!%/|%efbQ1Sfa!#Jp+!s`$!s\&!#NH%_O2fPQ1~!#Hd4OES7FfFQ3jfEQ21fD!#JI-ei2J2NZ!xX$JfU!|^%012Cf1f0O2n20!#8f$1012!#8o%!sF&0O1!%5Y/xO3Q23O!%5G0!s;$4Q!%3M0!s;$!%3H$xQ11Q27Q!%1K&!t&$0Q2:!sG']Q!#yR%!%1#'!%'Z,!$yW$!%?R,`f0O2S7G!%'c-7G!%-:%!%-$&!%,q,1!sg3af1O2S7H!sg0HO3O;!$sZ+2O2Q1jf2!$ss'z!$CE53!$CE=1|Q3N!sB'Q4UQ3SQ3TQ3]fTQ4[Q4PQ4ZQ4!$j4%f3O2Q4MQ4YQ!$gk$!#N<3Q3dQ3gQ3hQ3iOO!$@C+xO2S7I!$RD43i2K3Rnl!}l$K!#=h-i2L8nextlen'!wP$L!wA&!%2[%!%2L+!vV$!vY1_!#NG$7J!vZ0J!wC0!x+/!si6`!si&!%0k/7K!wE'!#Ed'!w?&!%3S'b!s^$!%7A+`Q1[faQ1\fh!%?@&O5S7L!#R^&!tI&!%3Z$:!#?8%1f2!%3\+6{Q2DO4S7Mg01h6S7NfbO1!%5c'_Q1[f`Q1\fg!%@G%ZO5!#~k&!uO37MO3S7O!uH-!s7$P!%5g0c!u:,!vI$bQ1\fi!%AQ&O5!#[\&!u20!%5f&2Q7MQ7Nfc!tr%!sg$aQ!ug47OQ7P!%4W+1i\S7Qg01k?S7R!$+K/6{!$+K%6{O2O3S7SO2S7TO!$+N56{O2S7U!$+C&S7V!$W&/1S!tH$T!wx$7V!$+3%7U!#n$$!s1$Q7UO3e!sV-!$TP$~O2S7W!sa&g01kdS7X!ss+!$NB%mNS7YQ7R!$'}+7SO3O3S7Zg01n:S7[!sD$`!s>%!$'}&7ZQ7U!$'}=Q1]!$'~<Q3N!s?'Q5_!}t'WfVQ5jQ5ZQ5hQ5aQ1~Q4PQ5e!}m&U!#Y/2!}m2LQ7I!$'`f!s%46z!#sd,7\!#sw37]!s95^!#vT%7^!xl%_Q52Q7Y!#vR%!$'X-!sd$!$qJ,!#vm,!t:$2O3Q7SO4S7`!$'XV!y>$3sO4S7a!$'[0!#b;147!$95$5`Q5b!#`w6!$0_-58Q!$6t5!$6L28!#_P-!#wz7?Q1wO1S7b!vZ+2S7c!#wa@7_O2S7d!#wa17IO2Q7d!#wa27_!#wa@!vs$O4O2S7e!#wa-!s^$7e!$+]D65Q!$'[5|!$',$69Q6:O4S7f!#qS@5YQ!$$a5!$$<1!vm+S7gO4S7hO4fMQ7c!$$<<!}Z$!$9{+Q7QQ!#4T12D!$9y&D!zf%iO2S7j!#4T62DO2S7k!#4T+l!#4T6j!#4T$l!#4T&k!#4T+kQ7k!#4T/7W!sV+X!sc+6Q3JQ!#4?2i!#4?$mQ!#4:+i!#4:-mQ7k!#4:2!#f2,Q1]!#yS=7n!x,1!wB%!#wU,7a!#vi07fO4S7oQ21Q!wK;!#4#B!$$]1!#3y34_!#3O&!$$r3S7q!s95r!#3u&r!x5%s!#3u0!$J\,!sd$!#3u9p!#3u&iO4S7t!#3u/!uf%!{#;!s+&!#3{'k!#3{'u!{@17g!{$%vfM!~n4?Q!~f,S7wO2S7x!{C4!~i1sO2S7y!~i3cO2Q7y!~i4s!~iBt!~i+z!~i0sO1Q7z!$8HJ!#s0-7aQ!#r8+!#r-44S!#q^$6cQ!#pj$S7{!w+4e!$8x/!#ok5!#oF2!#3,+|!#oI%7x!#oI4!#3&'mQ7k!$45,7nQ!wc$!wA4!$45o!s+/!%h94!s$8S7!$dE47~!{^'~!{^$80Q!$3~77}!{[,!$3v/?!s+7!s/$3YO!tW;81!$4,%8!s{$S82O2S8!$dd&!v\$!$%f5!zw080O2S84!zw3xO2Q84!zw380!zwA8!$cU'85!zw/!s^$85O3dQ!$3@7!z'A7u!z'1!yd'f0!yc;DQ!$2h$7x!$2h+82!$2h%Q6OQ7w!$2c%82Q!$2X%!#v[0!#7O&!#v\2{Q2D!#vB+fW!#vAA3f2fCfBf4Q76Q77Q79Q!#a{J!#mT@g01o_S86!#a`Y!#I`$87g020CS88Q87!#a^&!szW87Q88Q!#rG'!sSH!#nt+!#nv>!#lv'{!#k'16{!#m//{!#m/'!#o?Z!whsQ!wc]2DO2S89Q88Q89!vrI!sS$!sd&E!%P0-!vx>74Q75!vO_!#fB%OB!#^k>!}G$K!s+$!#lW%f^f0f>f=f9O9!#Yh%!#^^$7FfFQ7I!#]q8M2ZE!sf$M!#]qR!sD-2110001!#]5'Ci2N3Rmc!s3$Ni2O2Rn!s2$O!u,%i2P3Rcl!s3$Pi2Q3RPD!s3$Qi2R3RBV!s3$R!uT/i2S2WM!s2$Si2T2MU!s2$Ti2U2MI!s2$Ui2V3HBB!s3$Vi2W3EMH!s3$Wi2X1m!s1$Xi2Y2f!th%Yi2Z1!t-%Zi2[3s1!#fN$[i2\3s1!uB%\i2]2s9!s2$]i2^2s8!s2$^i2_2s!#g5$_i2`2s!vZ%`i2a2s5!s2$ai2b2s4!s2$bi2c2s!#H'$ci2d2s!t;%di2e2t!%iT$ei2f2g!s2%fi2g2s!s2%gi2h2r!%^Q$hi2i3wb!%d/$i!s+$0i2j2!vS&ji2k2!uz&ki2l2!vx&li2m2P!s>%mi2n2m!uU%ni2o1!w0%oi2p1f!s1$!tE%Li2q6curle!x+%qi2r2n!u,%ri2s2!xP&si2t1T!s1$!%29%i2u1s!s1$ui2v1L!s1$vo").
Qed.
