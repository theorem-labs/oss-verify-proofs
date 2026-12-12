(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the argc read and the enumeration state are restated over the launch's stack block and mmap base, the step proofs handle the vDSO arms, and the run lemmas are stated over the run's segments. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/ExitSim.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 8 of its 235 lines of code are new or changed and 389 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/AS/ExitSim.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit OmniEquivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Vdso Run OmniRun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import SimInv.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ExitSim () := KReplay.lz_vm "##YyI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00!smK5State5Model00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes4list!uWTeven!s\N3Run7step_to00!tZ25Logic2eq!s@4!tt,6option00C!tvP8m_haltedK!t#C2C!y?Y>ms_svc_pending!t6D1C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS7ExitSim:is_exit_no!w[O5sstep00K!sZN6config01I!s[V!xk93and!{r/!zb82K!zbW3C!};@6bv_and!xlZ6ms_gpr!u/<3nat01!tPA7Z_to_bv!~h>Z!~CI1!|'Q4m_fs!w:B1K!~@W!tWR;with!}_&!#7VY>!#7V&result!#3P=4prod!#3NL3Run?mi_account_stepK!tri1K!trA1C!|977f_equal!sC88eq_ind_r!sD86!sD%!s`<trans!s`<sym!}r85False!~7:4True!~84!sB/!u\99!s{$_ind!w3j2!{/X2!tLj3!{=K4Vdso6VdsoF!#;3M!#@K2vdso_entry_fn!skZ5ms_pcI!#4C>!#>sQ=SyscallEffect!uTM!v2$!uJ%fn_sysno!#3fLpecs<s!tG%_spec!~WO9sys_input!#9qKMonad7outcom!{C;3not!#5xP7eff_re!s\R9errno!s^U6EFAULT!s[QJmaterialize_model_accesses!soQG!wt'e!y>$!slT!x#$!yD$post!{dZ:!z,%rame!u4Q>with_!sd$bump!u'OC!s\$!uq$un!v`$ed!sfO@advance_past_sv!{QP<apply!w:&!uiQ8i!}L'!#FYxB!t-'_!}E+!t8zDexit_dispatch_ok_inv!#ELP!#5;11!#C\?1!#6?P7MemCopy!#@l=3nat!#M;R6in_arg!s[QD!#Mp&_!#CC,!yNRm_kil!{K$!uD;app!xYzA!uk%0!yj,!#@273and!#C/3!#Qg+1!#KYW4!w1T!vF%!w1/!#:/Y2!vmzJ!|H1no!#4q+".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Set Keyed Unification.

Import ListNotations.
Open Scope bv_scope.

Definition is_exit_no (no : word) : Prop :=
  bv_unsigned no = 93%Z \/ bv_unsigned no = 94%Z.

Lemma syscall_spec_exit : forall i m o,
  is_exit_no (in_sysno i) ->
  syscall_spec i m o <-> exit_spec (in_arg i 0) i m o.
Proof.
  intros i m o [E|E]; unfold syscall_spec, dispatch; rewrite E; reflexivity.
Qed.

Lemma exit_dispatch_ok : forall i m,
  is_exit_no (in_sysno i) ->
  syscall_spec i m
    (Ok (mkEffect (Z_to_bv 64 0) [] [])
        (with_halted (bv_and (in_arg i 0) (Z_to_bv 64 255)) m) []).
Proof.
  intros i m Hno. apply (proj2 (syscall_spec_exit i m _ Hno)).
  unfold exit_spec, set_halted, ret_only, modify, bind, pure. cbn.
  eexists tt, (with_halted (bv_and (in_arg i 0) (Z_to_bv 64 255)) m),
    [], []. repeat split; reflexivity.
Qed.

Lemma exit_dispatch_ok_inv : forall i m eff m' evs,
  is_exit_no (in_sysno i) ->
  syscall_spec i m (Ok eff m' evs) ->
  eff = mkEffect (Z_to_bv 64 0) [] [] /\
  m' = with_halted (bv_and (in_arg i 0) (Z_to_bv 64 255)) m /\ evs = [].
Proof.
  intros i m eff m' evs Hno Hspec.
  apply (proj1 (syscall_spec_exit i m _ Hno)) in Hspec.
  unfold exit_spec, set_halted, ret_only, modify, bind, pure in Hspec. cbn in Hspec.
  sys_destruct. rewrite app_nil_l in *. repeat split; congruence.
Qed.

Lemma exit_dispatch_no_unmodeled : forall i m,
  is_exit_no (in_sysno i) -> ~ syscall_spec i m Unmodeled.
Proof.
  intros i m Hno Hspec.
  apply (proj1 (syscall_spec_exit i m _ Hno)) in Hspec.
  unfold exit_spec, set_halted, ret_only, modify, bind, pure in Hspec. cbn in Hspec.
  sys_destruct.
Qed.

Lemma in_arg0_sys_input : forall segs ms x8,
  in_arg (sys_input segs ms x8) 0 = ms_gpr ms 0.
Proof. reflexivity. Qed.

Lemma in_sysno_sys_input : forall segs ms x8,
  in_sysno (sys_input segs ms x8) = x8.
Proof. reflexivity. Qed.

Section WithSegs.
Variable segs : list Segment.
Variable code : word.

Inductive to_exit : machine_state -> Prop :=
| te_here : forall ms x8,
    ms_svc_pending ms = Some x8 ->
    is_exit_no x8 ->
    ms_gpr ms 0 = code ->
    to_exit ms
| te_step : forall ms ms',
    ms_svc_pending ms = None ->
    RiscvSemantics.step segs ms = MachineOk ms' ->
    to_exit ms' ->
    to_exit ms.

Fixpoint sim_c (fuel : nat) (ms : machine_state) : bool :=
  match fuel with
  | O => false
  | S fuel' =>
    match ms_svc_pending ms with
    | Some x8 => ((bv_unsigned x8 =? 93)%Z || (bv_unsigned x8 =? 94)%Z)
                 && bv_eqb (ms_gpr ms 0) code
    | None =>
      match RiscvSemantics.step segs ms with
      | MachineOk ms' => sim_c fuel' ms'
      | MachineFault | MachineUnmodeled => false
      end
    end
  end.

Lemma sstep_instr_inv : forall ms model ms' evs st,
  m_vm_lazy model = [] ->
  ms_svc_pending ms = None ->
  RiscvSemantics.step segs ms = MachineOk ms' ->
  sstep segs (mkCfg ms model) evs st ->
  evs = [] /\ st = SNext (mkCfg ms' model).
Proof.
  intros ms model ms' evs st Hlazy Hsvc Hstep Hss.
  inversion Hss; subst.
  -
    match goal with H : mi_account_step segs ms model = MachineOk _ |- _ =>
      rewrite (mi_account_step_no_lazy segs ms model Hlazy) in H;
      rewrite Hstep in H; inversion H; subst end.
    split; reflexivity.
  -
    match goal with H : mi_account_step segs ms model = MachineFault |- _ =>
      rewrite (mi_account_step_no_lazy segs ms model Hlazy) in H;
      rewrite Hstep in H; discriminate end.
  - (* sstep_instr_unmodeled *)
    match goal with H : mi_account_step segs ms model = MachineUnmodeled |- _ =>
      rewrite (mi_account_step_no_lazy segs ms model Hlazy) in H;
      rewrite Hstep in H; discriminate end.
  - (* sstep_vdso_call: its first premise is the same [MachineUnmodeled] *)
    match goal with H : mi_account_step segs ms model = MachineUnmodeled |- _ =>
      rewrite (mi_account_step_no_lazy segs ms model Hlazy) in H;
      rewrite Hstep in H; discriminate end.
  - (* sstep_vdso_materialization_fault *)
    match goal with H : mi_account_step segs ms model = MachineUnmodeled |- _ =>
      rewrite (mi_account_step_no_lazy segs ms model Hlazy) in H;
      rewrite Hstep in H; discriminate end.
  -
    match goal with H : mi_account_step segs ms model = MachineUnmodeled |- _ =>
      rewrite (mi_account_step_no_lazy segs ms model Hlazy) in H;
      rewrite Hstep in H; discriminate end.
  -   congruence.
  -   congruence.
  -   congruence.
  -   congruence.
  -   congruence.
Qed.

Lemma sstep_exit_inv : forall ms model x8 evs st,
  m_halted model = None ->
  ms_svc_pending ms = Some x8 ->
  is_exit_no x8 ->
  sstep segs (mkCfg ms model) evs st ->
  evs = [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) (m_fs model)] /\
  st = SNext (mkCfg ms (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ExitSim ()) [] "#'7dp%1p%2p%3p%4p%5p%6p%7p'2g0000S10g0017S11g001mS12g002PS13g002nS14Q!s%1g003SS15O1O1O1S16!s/%O1S17O1S18g0048S19g004XS1:O1g005NS1;g006DS1<g006^S1=Q18O1S1>g007@S1?f3!sR$87S1@!sB&AO3Q1<Q!sJ$8YS1Bf5!sJ$9_S1CQ18f3O2S1DO3g00:AS1Ef4!sF$;cS1Fp,4segsg00<WS1Gf7f6O2S1Hf4f3O4Q!sG+Q!ta$=LS1If3Q1Gf<f;O2S1J!tK&9Q1:O1f3f:!s7&;!s2%g00>AS1K!sK/<g00>\S1LQ1:g00?<S1Mg00@2S1NQ17g00@WS1Of?g00AUS1PO2g00B4S1Q!sE%BZg00C8S1RQ!s%6!w=&!s$-2S1SO3S1Tg00C]S1Uf>O1!s{$DPS1V!td$O3!u/+;g00E0S1WQ1G!tS$EfS1XQ1Tf>O2O2!sR$2pB1000!s+/f0Q10Q11!s+'<Q1>Q1?f2O1Q1AO3S1Y!s;'Bf4!s;+Z!vy%F`g00GhS1[!sf%O2S1\O1S1]g00HHS1^!wP&f5f4!vv$IDS1_Q1\g00JLS1`!s^%f3f2O4O2!uD&IQ1Gf6f5O2S1aQ1GfFfEO2S1b!w~0Q!u{&fD!u{'Q1WQ1a!s8-!so$9f8O2S1cQ1GfIfHO2S1d!tZ$JlS1e!sK$1!s+$IQ11f0f0i201ci216cfg_msi229!s0$odeln01120000120121122i231epB0123S1fQ1Gf:f9O2S1gQ1GfJfIO2f0O6!t^$1f9fIO3Q!tE&0!tE'0f0f1!t%5!s|'hQ1Gf;f:O2S1iQ1GfKfJO2S1jf1!t#&0f;fK!uk&0f<fLO3f0!s4&=fM!ue$KIS1kQ10fN!tH$!t]$>fNO3S1l!vu7MO3S1m!vx-Gf?f>O2S1n!sD%!yD,A!y/&Q!y/$Q1]Q!xh/CO3Q!xc$Q!x^+BfA!x^'!|t0RQ!|o$Q1MQ!|e$Q1OfUQ1PO2Q!{t%oQ1UfTO1O2!tv'O3S1p!{m+Q!tx&UQ1XQ1ofT!{c%S1qO3S1rO2S1si242H1pB1124i252H0!s2$5i261H!s1$6i272H4!s2$7i282H3!s2$8!|C%i291m!wc$9!vf&!w&$f0Q1lQ1kQ11fO!|\'!vs2!w5$t!vs0@f?O2S1u!sD'vQ!}&/T!}&+w!vy4Uf4!vy5CfB!vy8S!vy6V!vy/xQ1UfU!vy3y!vy+R!t~&V!vy$xfU!vy'zO3S1{O2!vp%!vj%!ve%!v_%!vY'!vN%mf0Q1tg00KgS1|!v?3!s6,!v@-Af@O2O1fOO3S1}!z5,S!v:+~!vO,U!s;'20!vO4VfU!vO5DfC!vO%S21!vR24!vR6W!vR-22Q1UfV!vR22!#7<+S!u8&WQ1XQ22fV!vR&24!#75%!vO8i2:1l!vN$:Q1vf0Q1}Q1|!v-,BfAO2S25O1!s:$!v,'!yA'!v&,V!v&+6!v&4WfV!v&5EfD!yS7!wd,!v,4X!v,/7Q1UfW!v,1O3S28!v,&3!u7&X!v,$7fW!v,'9!v,9i2;1s!v#$;Q1~Q20Q21Q!yK?!#>8+GfXfWO2S2:f0fTO4!uGLY!uG/;Q1UfX!xN3<O3S2=!za0GfFO2S2>O1!s7&Y!uY$;fX!uY'?O3O2i2<3Hss!uT$<i2=3ev!uV%=!u21WfVO2S2@!#3>'SO4!xq-bO1S2A!s4$!s\/YfX!tw,f0!ukNZ!uk/BQ1UfY!uk3CO3S2D!uk0HfGO2S2E!uk+Z!uk$BfY!uk'F!xF+<i2>2st!uc$>!u,-2:!te+2AO4g00LCS2G!{#$AQ1BfYO1Q!#DA$!x=$Hg00LaS2I!{I&!sE$Af3O4S2JQ!s_&!s='Q2Hf3Q!st,?fXO1Q2HQ!se&!s6%1Af4O4!sM'!s:'Q2Hf4Q!tX32HQ2JfSO6!s$'!|{'AQ2HO3!wj$!sV%>Q1=Q18p-0f0g00M=S2Kg00MZS2Li2?1on10112?000210!s#$!#>-%2Mg00N6S2N!uo&XO2S2Of0O6Q!sj$NRS2P!xJL[!xJ/QQ1UfZ!xJ3RO!#Ax-d!x>+[!x>$QfZ!x>'SO3O2f0O2pB2!}V$@3Heq!s3$@!u4$<fTf5f0O7!s4+6fOO7i2A2H5!s:$Ai2B2H!#@j$B!s+$4fPf0O6!sl$4!s8$7fO!s828f?!s825f>!s8+!t$%6f0O1!tg%!s0,!t6%f2f1f0f5f4f3O!s:%!tp%8!tV/!s~%!sr%i2C6model'!s6$Ci2D3ms!s3%Di2E!sC%!wy%Ei2F3ms!s3%Ff6!t6%!tB%O7!#H%20O!#7;&T!#7P+!#H>'2U!#7P33f2O3S2Vg0!sa$\O1S2WO!#F`,4f3O2Q25O!#GE7@!xK'g00P9S2X!s8+IQ1HQ1GfEfDO2S2YO!#Ep'1Q!#FI$8f7O2S2ZQ1b!#FC,7fEO!#FC-hQ1cQ2>!#Ed,9fG!t2&0f:fH!#Ed,;!#G#$kQ10fJ!#E_+<fJO3S2[!u77IO3S2\!z_&2X!sg%!vl'?O!#EQ>AO3Q!vJ%!#=n/N!|56Q!|5/]Q1UfP!#:g2!tQ%fM!|+&Q!|+$]fP!#Mw/!#A9?1!~D'!#Dg&!v,$f0Q2[!#Dg%K!#Dg9!v=$^!u{,!s6$_!#DY/PO!#>>,!u~/Qf4!u~9O!u~6R!u~/`Q1UfQ!u~:N!u~&R!u~$`fQ!u~M!ux$2\f0Q2^Q!#D4C2XfKO3S2a!xe,O!|>+b!uw,Q!s;+c!uz4RfQ!uz&S2d!#CmES!u}/eQ1UfR!#642f!v$+O!v$&S!v$$efR!v$'S2g!v'?012:Q2_f0Q2a!#=u%2X!#CZ/!xB'S2h!u^,R!s;+i!u^4SfR!xZ8!#8o=T!ua/jQ1UfS!ua3k!ua+!#CI&T!ua$jfS!#8i&l!xf;012;Q2bQ2cQ2d!#CDKTfSO2S2mf0fP!#@W<!#O_'!vV$q!#?T+!tE$!#B31SfRO2S2n!|b+O!#B3'!w<&!sT/UfTO2S2o!sT+!#B-=yO3S2p!tX-z!tX2!#A$/m!s_+2XO!#?I0UO!#@{&!ut$q!#@7&!#LE&!#@v$r!#@v+!s=%Q2q!#@v1TO1Q!se,!#J:&!#@v0T!sb+!tS52qQ2rfO!#@v7qO3S2s!#@y+2MQ!#@9'!vR$tf0O6S2uQ2KQ!#@7;23O3S2v!vS,!#M&$S2w!#?F+!#??/P!#??/Pf6fK!s4&A!s+$!#?3&L!#?33K!#?33=!#?33<!#?3~!s+$E!s+$F!#>Y,5!#>Y%2TQ!#>5'2Vg00Po!#=}%x!{F&=g00R7S2yO1g00RmS2z!ye&g00T2S2{f4!}j%@Q2yO1O!#>\,5f4O2Q1GfDfCO2S2|O3S2}!wY6fBO3S2~!wX+!s6$3!#=8$IQ2ZQ2>O3S31!#>c0cQ2E!x^$32!sP$1f8fGO3S3!#>`1gQ1df1O6S34!sN$0f:fIO3S35!s5&;fJO3S36!#>i'<fKO3S37!#>l%L!#>l+=fLO3S38!u;7!sZ$9Q!#8{-@O!#6-%3:!#>e8BO3Q!w2,!v`$Q!w$+Q2{f6O1O2S3;!v~/!#99/QQ!#5z,PQ!#5d$S3<!~b$B!#8P9A!#;['!#>U2!uq&=f0Q38!#>X%M!#>X9!v%$>!w|,!s6$?Q1YQ!#8m74!ubCT!y_3s!u;I!u5$39f0Q3>!#=jGMO3S3@!wm,!#=U'3A!s;'B!#[&+3B!uC4TfS!uC&S3C!uF<U!uF1S3D!x&25Q!#]|$!#]Y&!u`>012:Q3?f0Q3@!#=G8!#=2'3EQ!#`A7T!wFCV!wF3KQ!#5}&f4Q!#\$,!tv8012;Q3AQ3BQ3CQ3D!#<_H2@f0!#Vb$KQ!#ZL&Q2XQ!#Z7$S3F!t,$!#<D7VfUO2S3G!zN+R!#<D;!#UB+!#<;&!#Y<'2XQ!#Xp$!t7-!#;{/@!#;{<XO!#;{&VO2S3!#U4'B!#U4,S3I!#;{+!#U7%3!#U70?fWO1Q!se,!s6%1Af5!#;{-W!sb+5!tS43HQ3IfR!#;{63!#Us/!#;x$2H!#U%%!#;k%!#YT'2XQ!#Y0$!#;P9Sf6!#;P,Sf7fNO7i2G2H!xo%G!#:+4fN!#;81AfM!#;n3>!#;\3=!#;\K8!#;\%!#R[%!#=0/!#;dN!#SA-6!#;f&yg00ToS3Jg00UMS3!#M;$!#3Y0!wd$6!}4&!#3F+8!s8/!}@/9f8!}@C:!}@%CQ2yf8!#tL'=Q3JO1g00VKS3Lf9!z<%3J!sI%g00WFS3Mg00XAS3N!t='<Q1QQ17f9O2O3f;g00Y7S3OQ3Kf8f7f5O!#uv$YoS3P!t5$8g00ZHS3Qf9!t<$[>S3Rg00\6S3SO1O3!un/9!u\/=Q11!sY$\kS3Tf:g00^4S3Uf;!uF'11!tV%!sU$IQ1uQ1GfZfY!s:+!#5p%:fX!#:s&!#Im$g00_:S3V!uL'BfAg00`0S3W!s9&O1f>O5g00a2S3Xf<O1O2O1!sn+IQ1GfCfBO2S3YQ1Gf]f\O2S3ZO!#Vz02|Q1Gf^f]!#v</Cf]O!#?=02!sk$_f^O2!#V},Ef_!t>&0fFf`!#V},GfaO!#V}&b!#?7+HfbO3S3!#V}-fCfaO3S3\!uv/Q!uq,2fJQ!ul/GO5Q3XfE!ug&a!zC,?fK!we+!#?d6M!zF63;!z6&MO2S3]!z90Q3LfN!z4+MO2O3S3^Q3MQ!z,,8!z,&NO2S3_O3fPQ!z'%MfLfJO4O3Q!y~'Q3Q!su$3RQ!yo'S3`!u3,N!u3&S3!#B1$!yu%Q3TfOQ3!#Xt%S3b!yn&N!#t%5l!#Q'5oQ1PO2S3c!#Q-$3dQ1Ufn!#Q-13e!z='fk!#Q-%oQ1XQ3dfnO2S3f!#Sl%3gO2i2H2H!#V_$!#wk$G!#@,0!#Yw%!#;}7i2I3H1!#xU$Ii2J2H9!s2$J!#By5!yX$f0Q3!#ZP&c!#Bv0fD!yb%h!yN:ff1!yN0H!yN%F!yN&bO3!#Zs/h!wD+!#CS4i!#CSDj!wd%j!yd&!x}$k!yd4O!yd+!x,$S3l!yd1l!yd&OO2S3mO3f7!yd&NfMfK!yd4O!yd3nQ!#ZE%!yR,PQ3!#\H%S3o!yR&O!yR6m!yR6p!#WW,3pQ1Ufo!yO3q!yO+l!yO&p!yO$pfo!#WW%3r!#?U'!yFT!y?%!y9'!#Fw$\f0Q3h!y&$!u1&c!#Fq1!xx3gff!xx0I!xx%G!xx&cO3S3s!}>,g!xx+t!y5,i!s;+u!y54jfi!#GE'v!y8<k!#;',!xN$wO3S3x!y82P!y8+!wk$S3y!y81m!y8&!~2$zO3S3{fl!y;&OfNf6!y;4P!y;3|Q!#]z%!y;,QQ3!#_^%S3}!y;&P!tN%~!y>2n!y>6q!y>-40Q1Ufp!y>24!#S0&;fm!y>&qQ1XQ40fpO2S4!yA%43!yAe!#}c$!~p:e!~pBf0Q3s!#~A-!sd-hfg!sd0J!sd%H!sd%!#Kb/h!#AT3j!#AT:kfj!#3aBl!yO-P!#AT1Q3L!#O5$!yI$!sD%!yF0n!yF&QO2O3fm!y@&PfOfk!y@4Q!y@1Q!#P,%!y=,RQ3!#c:'!y:$Q!#3O5o!y76r!y7/4Q1Ufq!y73!#pc&;f9!y7&r!y7$4fqO2S46!y7%7!y7_!#Nq$tQ3uQ3vQ3xQ!|k&!|P1j!v6%!|4$3~!x{:qfp!x{0S!x{%Q!x{%S48Q!#cm2r!u>%9fo!#cg4fp!vR6s!vR/:Q1Ufr!vR3;O3!{Q:sfr!tn0U!tn%S!zk'!w#$s!w#$:frO2S4<!u/%=!#P&=1Gfq!}e%>fnQ48!#P,/!$2D%CQ18!sJ%?!#OF+!#VZ$f2O4S4@!#OI+!s=%Q4?f2!#OI/rO1Q!se,!s6%1Af8O4S4A!#Pl+r!se+8!tV44?Q!t8E?fq!t80!s6%1Af9!#Q?-q!sb+9!t5Y!uG+4Afl!#Qj+!s$/!#3/&AQ4?O3!#fp8q!#Hp%!#fj5fq!yV6t!yV/BQ1Ufs!yV1!yS<tfs!yS0V!yS%T!yS0t!yS$BfsO2S4C!#DN$!#SO;mf:fiO7i2K3H11!s;$Ki2L2H!#Qb$L!s+$H!s+$!#SZ$!#R-;fd!#SB1IfE!s82JfI!#Sf3H!#SfKL!#Sf%;f:f9f8f7!#Sp'!{w%!#9Y$J!u-S!tV%!tJ%i2M4ev!$$U%Mi2N7!$%7$!$%'$N!s+$Ci2O3eff!s3$Oi2P1n!s1$Pi2Q2f!s2%Q!s+$!#U#&@f?f>f=f<!u15!#U=%A!#U='Q3JQ!#U3%!#U025!#:H%S4D!#:]+7!#:]:8f7!#:]B9!#:],7!#:]58!#:]'7!#:]4;!#:]%8O2O3f:!#7M%!uO$!#:]38!#:]1!uI+!#WA/!#:l+9Q3U!#Vy&@!s<$!sI&IQ1nQ2!$Pz&!#`b0fVO3S4E!|H&2X!s6%F!s^&25Q1Gf[fZO2S4GO!#Sq0!#T6$\f[O2S4H!#St,Bf[O!#St1|Q3Z!#Sn,Df!#QP&0fEf^!#Sn,F!#T0$kQ10f`!#Sn+Gf`O3S4I!u87_O3S4J!u8,!#Tq&!vJ$J!vJ+!#SH6L!#SH>L!xK6M!xK+L!xK5!#SB&M!xK$O!xK&LfK!#S?5M!xK;M!xK9NQ3UfO!xK3!#63/j!#635m!#63-KQ1U!#B\&!#632fi!#5^%mQ1XQ4Kfl!$&s1!#LZa!#Rm3!xW$f0Q4I!#Rm%a!#ne9!xg$L!xM,!s6$M!#RJ/f!~,;g!#RGDh!v-$3]O3Q!#XZ2jQ3_!#Qj,MfL!#Qj&`Q!#Wz1b!w\<k!w\6n!w\/NQ1Ufm!w\:j!w\&n!w\$Nfm!w\q!wV$4Jf0Q4L!#q1GaO3S4O!zl,e!#6\'P!wU,!#Q#'4Q!wX4hfg!#Pj&4R!w[<i!w[%kO3S4SQ!#VT2kQ3mO3fj!#VJ,LO4O3S4TQ!#V14o!wa,S4U!wd2:Q3eO3Q3g!#Neg4Mf0Q4O!#r?8!zc+!#Z/7h!#486jQ3wO3Q!#S:2lQ3zO3fk!#I[,M!#I[,!us/}!zV;!xQ+!#X@,9Q!#X&`012;Q4PQ4QQ4RQ!x#%!wY+4U!$19KpfoO2S4Vf0fl!$/b;!#T0+Q2XQ!#Sp,!#ss7ofn!|n,fk!#sp;4>!sK+!$1,<!#OB+!tI$7!#K%=4V!s\+!#t,1!#J~-!ue$W!#J~33O4S4X!#H]4W!$1&/B!#Il$!se+B!#Il,S4Y!#J~+!#Io&W!#Io6WQ!t8E?fp!t80!s6%1Af:!#J~-p!sb+:!t5Y!uG+4Yfk!#J~CWO!#J~34?!#Jw:!x1,;!x10=!#Ib=lf;!#v3,lf<fg!s4&K!s+$!#IcNb!#Ic3a!#Ic3H!#Ic3G!#Ic~!#IcR!s+$M!s+$C!s+$O!s+$P!s+$!#I80!#I6B@!#I6+!#5|'1O!#92&Z!s;'Bf3O!#=v94f3!#=vB5!#H},3O!#vg$aoS4[!sj'!tb$O!$2z$IQ1HQ2E!su&!#?o1F!yI-!s3+IQ1gQ1jO!$L01iQ1GfLfK!#t4/:!$jI$!$4K-JQ1GfMfL!#t4/<!$i['0f=fN!#GD,>fOO!#GD&P!#GD+?fPO3S4\!u+7OO3S4]!u/,O!t%&!w4$BO!#GD>D!#GD>DO2O3Q!ve,7fFfE!#[O3VQ2<!vU'fU!$'1-!#<@@!#9n+!#Df2!uy$f0Q4\!#Df%Q!#Df9!v1$!$L#,!s6$_Q1YQ!$bs7!#DWCX!y_-E!us2Yf6fF!us4WQ2C!us+VQ!$]',!usJ!#B}$]f0Q4!$KtHQO3S4!#w%,!$hb'4!$:4'B!$,`%O3S4b!u~4XfW!#B}'c!v%<Y!v%-FO2O3S4d!v+-ZfYfGO4S4e!v/26Q!$[8+fWQ!$Zt$!v/I!#B>$_f0Q4`!#B>8V!#3'-!$0},O!#3=4YfX!x\CZ!uY-G!x\2[fZfH!$ckM\!#Ie-fQ1Uf[!#Ie95!#Ie%\Q1XQ4ff[!#Ie1!#B[CaQ4bQ4cQ4dQ4e!#BOH4Hf0fX!uEN]!uE/gQ1Uf\!#_o92X!uF&]!uF$gf\!uF2!#C244!$7v+W!#C+;3Z!#C+E!u/5^!u//hQ1Uf]!u/1S4i!u25^!u2$hf]!#xN%4j!#Cv>H!#Cv:Bf]O!#Cv&[O2S4k!#C7+!s@$Af5O4S4l!#C7+!s=%Q4k!$8A/?f\O1Q!se,!s6%1Af6!#Bd-\!sb+6!tS44kQ4lfW!#B,7kO!#f,9\!#f,<!w9>_!w9/mQ1Uf^!w93n!w95_!w9$mf^!w9'o!#B~=Xf7!#B~,Xf8fS!s4&!#@j$!#Bf6R!#BB1GfQ!s82Af@!#Bf3?!#BfK7!#Bf%!#B^+!tN%!#BFR!#B-0!#Av28!$f`&8Q!$:83!#ct3!x3$5!#7S$p!#]N1f6O3S4q!#X8'5f4f2O4O3!sm'!#\v+6Q3Uf7!#5s&11!sy%!sK$I!#A,%P!#~%%4r!y:-f6fN!xW+!xT$g00boS4sg00clS4tf=f:O2O1f8!s+$N!s|,Gf>f=O2S4uQ2nO3S4v!#BK0nQ2mf0O6S4!$Fv$1f>f!z/$x!#BK0uQ2of1O6S4!#EG$0f@fUO3S4z!s5&A!#d+${!#BN'BfWO3S4|!#BQ%X!#BQ+CfXO3S4!$R,-f?!sT%~!u\/Q4sQ4tf2fC!uL$A!s+$W!#:D+?fFO!#<}%50!wy,4!wy+FO2S51O3S52!w|15fGO3S53fH!w|&FfEfC!w|$!sp&!w|,GQ3U!#}p$S54!x#&F!#{25^!}y6a!}y-55Q1Uf`!}y256!#:_']!}x&aQ1XQ55f`!}x&57O3S58O2S59!#>/H!#D,9!wX%5:f0Q4}!#D0%Y!$5_1@!wb$5;!wN6\fD!wH$BO!$>[%S5<!#b%/^!w?+GO2S5=O3S5>!w?1_fHO3S5?f4!w?&GfFfD!w?$!xC+G!xC+@!wQ2HQ3UfI!wQ%A!wQ&G!wQ6_!wQ6b!wQ/BQ1Ufa!wQ3!#EG+^!wQ&b!wQ$Bfa!wQ'DO3O2S5E!wNO!#E`$~f0Q5;!$3q-Y!#EZ1!w2/]fE!w+$!{`%YO3S5F!v@,]!v@+G!wD,_!wD+HO2S5!w-$I!wD1`fIO3S5Jf_!wD&HfGf3!wD1H!t&+K!wD2IQ3UfJ!wD%L!wD&HO2O3S5M!wG2`!wG6c!wG/NQ1Ufb!wG3!#Mv&;f_!wG&c!wG$Nfb!wG'PO3S5Q!#FxO5<f0Q5F!$'D/!w+%^!~#$1!{>%!#G7/^!u|+R!w$,`!w$+I!um%S!v}1afJO3S5Tf`!v}&IfHf^!v}1IO!#G~,!vz,JQ3UfK!#8i,I!{=6a!vt6d!vt/UQ1Ufc!vt3VO3S5W!vw&!#GL&d!vw$Ufc!vw'!~-$Y!#GRI5GQ!yr%!yb2]!#6A$KQ5M!w56cfK!w5$I!t@%ZQ!$/>2dfcO2S5[fa!$/>5b!ut6e!ut/\Q1Ufd!ut3]!#<$0!tY&efM!tY$!t_$!v1&e!v1$\fd!v1'^!$-~@cfbO2S5_f`Q5ZO4!#Ca%!w0'!t=0dfL!t=$J!t=$5XO3O2!~i$8fMQ18Q1Ef0O1i2R1b!t8$RS5`Q1e!yJ$8!s+$=!s/$8f0f0fc!%,\4i2S1!%0v$S!za&!tj$a!s3&MO2S5b!#FK%5aQ1BfdO1Q5b!#Gn+!s6$af^O4f4!#FV'8fb!#YF$|Q18fc!ty/T2x!#9T$TS5cf^!$WR,6g00deS5d!|%-dfMO3O1S5eg00e\S5f!s@16Q1EQ5eO1g00gFS5g!sb-efNO3S5hfdfMfLfbf0f4O7!y4&3KfMg00i2Q!%N2&j0!xo&[!t}$9Q12Q13Q!%R:'2!#HC%!sE%8!xY%iQ5iQ1Vg00jN!sF-g00kFO2O1O6S5jO3S5k!zT'1fLQ1X!zI%g00keS5lQ5h!zO,!y^$3!{$2!#OM'2O2!u8,NQ!t'%m!t',M!t'+Q5l!v'-ffOO3S5!#u\,fe!#4;$o!t9/c!t9/Q2K!#Bt$3KfP!t9&p!t9,P!t9:ifRO3!t6-h!uF3f!t30!sv+Q!sv:jfS!sv0i!u-%q!sy/g!sy,!u++11!$}:$!sy6l!%Cb$!sy+k!tq3j!sv-1|Q11fUQ11Q2T!zy$CS5rf<!t&:n!#EA$!t&+mO2S5s!#bI'>Q1?Q5s!#7u'!#O^$?!ss:o!$YC$PO2S5t!#4^%ufn!zK%!$lv$>f0!sq$!th$?S5vf0!}t%Q5uO2S5wg00lZS5xQ!s`&!tV'5w!tQ0!sY$!tQ6pfY!uF/O2!#3^'p-0f0Q2LQ2K!%:>;5yQ2NQ1A!#Q~,2Kf0O2S5z!#Pg,7!s+%i2U3_H!sb%Ui2V2H!%MQ$Vf1f0O2n210!t,&1!t606i2W2_!#Q2$W!sR+1!sR52128i2X3Hxe!s3$XO!%9S$<f_f6f[!#Q{CZ!#Q{3A!#Q{3D!#Q{3C!#Q{~!#Q{7!#mC$!$7m%!s+$!#mI$!z~%!#R;&!#m;:<!#RC3!#EG,>Q1?!%Z|+5{!s;'B!$eg$CQ18f!%J5$!#@s/7f5O3f6!#>3%4!%Zd%3Q!sg&!#@a+5Q3U!$w&$!$5i4gQ1GfN!$^E%5|Q3>Q3?!sC'Gf=f<O2Q1GfQ!$PH%5}!#Ql/4uQ1GfRfQ!#YN$S5!#PE$1f=fQO3S60!#Qr0nQ2nf1O6S6!up%0f?fSO3S6!${C$0f@fTO3S6!#mB+AfUO3S64!#Qr%V!#Qr+BfVO3S65!#3k,!#3i&!sZ%!}L%;Q2X!#4J$!w0'E!w0'67!w0,!#Qa+EO2S68O3S69!#Qa2FO3fG!w6&E!%Qp%3S6:Q!sp&!w9,FQ3U!$W1$!$/y;\Q!#[{+f[Q!#[d$S6;!#GvH!#Pg9!vM&<f0Q65!#Pg%WQ11Q4EQ4F!#P2/\O1Q51O3S6=!u^1]fGO3!#O}'F!%QL$S6>O3S6?!#TD154!uV<]!#DT5`!#DT,6@Q1Uf_!#DT16!#H`&;f\!#D<%`Q1XQ6@f_!%7}'6B!#n@U66f0Q4E!#n@GWO3S6C!yI,[!yI+!#]#,]O1Q5=O3S6E!v_1^fHO3f]!#S^,EO4S6FO3S6GQ!#SR05A!$1O,6H!vb26Q56O3Q58!#mwPFf0Q6C!#mw8\!uA+I!uA,^O1Q5HO3S6J!#U|2IO3f^!#Jw,FO4S6KO3S6LQ!#QO05L!$0uC!#U/,5Q!#Tq$!uNC012;Q6DQ6EQ!v[%6H!$0QKbfaO2S6Mf0f^!#k$;!#RJ+Q2XQ5P!}=%N!tN$!$0T7af`O2S6O!#3t']!#lQ;5_!sK+!#lQ<5V!tO0X!#LZ=6M!s\+!#k_$PQ6N!#L,'!#Kp>b!#?69!#Kk&!vG$PQ!#Ka'6PQ1Bfc!#Ka1cO1Q6Pf]O4f5!#Ka,a!#Ka,bQ5cf]!#KK-Q!#KF/cfMO3S6QO1S6RQ!#KD+c!#KD+6RO1Q!#K?/dfNO3S6Sfc!$?f$f0f5!#K?$!#I}8Q5lQ6!%Dr,fc!#Ee2K!#GX-S6T!#G]$!#InFe!$#c$!#J{<L!#4}-U!#Ik&!#I^Fh!#I^1gO2O3S6V!t+/O!t+/W!#IdFi!#Id1!#J\3P!sy/X!#IdFk!#Id1j!sy3S!#Id55rf=!sv:m!#IX0S6YflO2S6Z!#I[06ZO!#I[Hn!#I['!sv&[fm!#UG$!#IB+6[O2S6\Q5xQ!sE&!t8'6\!#I=Go!#I=3!#Hi2!#H_6!}+$U!s+$!#HRC!s+$!#HLC!#HE1^!#sP/^f8fY!#HSCX!#HS3W!#HS3C!#HS3B!#HS~!#HS=!#HM<!#HK8;!#HK;8Q4DQ!#sO$!#s?13!#Ca$]!z;+!$Y9$!%zy&>g00m]S6^!%/Z+!#s//g00nTS6_Q1:f7!#A?'f6Q1Uf8!#A%0O3!#sZ2f=f9O!#sD&4vQ4wQ4xQ4yQ4zQ4{f0Q!#r%0!#qu/Q!tB%@!tB,?Q1UfA!tB4WO3S6`!tE02!#mg%W!#q3$!#qa$53fHQ6>O!#Gg,F!#GR'DO2S6!%'2+6^!#mI'Q!#p0[!#o|?!uU&A!uU,@Q1UfB!uU4XO3S6b!uU0\!#l2%!sA$cQ1YQ!#oz$5?f4Q6F!uX/GO1Q68!uN/!#kS&Q!#n0U6`f0Q6b!#@E-!u=%B!u=,AQ1UfC!u=3!zh,!u>-]!#r\%YO3S6d!#g$1!#By$e!uA,H!#I]'f!uD,!#ir&S6g!#EH4OO3Q!#lGQ6cf0Q6d!#h8-f^!#pG$Q1;Q5RQ!#kh$!#kX1G!#kX45=!w</!$]N+K!xs5J!v\,IQ1!#k{'!v\,S6h!#B;$!#jlQ6eQ6fQ6g!ww5I!tA,HQ1!#q:%!tA1i!wz,!#D5+[f0f`!#D/3!sz%K!sz,JQ1UfL!sz5jQ!#j[2fe!#i>$Q!#j93=!#EU06if_O!%tk-Gfd!#k2$S6kQ!#le2efdO2Q6j!#F+5!t{%L!t{,KQ1UfM!zp5!#O[3f!#<w-lQ1Ufe!s\5!uQ-f!#m$$!s4'Q1XQ6lfe!$637!#GC-5[Q6hQ6kO!#V'$8fN!#G8?d!#G8AcO2S6m!s3&NO2S6n!#GB&mQ1BfeO1Q6n!#GB+!s6$mf_!#GB1c!#8+$|Q18fdQ5cf_!%pl,6Q5dQ5hO1S6o!#G2,efN!#G2'o!#G2$5nfe!$[&$!#Fz,m!s+$oQ6U!#i<0O!#h%$6!#EI,N!#A`9gfP!#@S-ff!#CP2M!#GO-!y&8!%l=+fMQ1!$ev'!y&@!#kd,S6qQ1Ufg!y&@hfO!y&-h!y&$qfg!y&,!#ju'Q!ur$!v7$qQ6X!u&,1!%jH$!#FL7TO!#FL?Q!#FL-!ux6!&5N+fQQ!%f?4!ux8l!ux/rQ1U!%2i&!ux:lfS!ux-l!ux$rfk!ux311!%gB$!#H37V!u]0l!u]3T!#I'18Q5t!|?$<!#\5%!s}&f0!sg%oO2!#jC%Rf1Q3cg00o1!#GD+X!{&%!sc$VQ3fO3!$&R,!t9'!#6+54>!vu&0!vu,VQ!&+84O!%j'&qfX!u{$!#4a8!$=#+fWQ!&&94O3!$]`-!sw%rfY!w2$!$]k3M!$]k0!t/$!u@,!t5'UQ!&0V6!t&&pfW!t{'kQ11Q42Q1!ut09!s};!u4$0!s}:rf0!s}'!#<=&1O1Q2!$RG+6^!%{,'!vF7!t>5ZQ1Uf3!{1Fu!{1/sQ1Uft!{1@uf3!{1-u!{1$sftO2S6t!#:8$uO!$eW07!wJ-C!yA6!u35VQ1UQ42!xZ53!vA-Q46O1!&+h%!vB&Q4<O!#Pr24CO!#rz0CQ18fZO2S6v!#s+&f!#G9%Q4BO2S6wQ5x!%%~%!#Pe+w!s`&!%OO%!#:7:[!#:7;6v!#Qr&sO2S6x!#9s%6xQ6vf0O4!#9L%!#h[$8fYQ4B!}'&8Q6s!t1$!#>+-vfuO2!v_;0Q1U!#3O+1Ofv!xT/yfuO2S6z!zL:vQ6z!zM2!sr0w!sr/{fvO2S6|O!#Jt&1O2S6}!zeK2!tw3x!t'/~fwO2S70!{,=6~Q1Ufw!zp@xQ7!|m$S71Q71!z[+!zU&i2Y5code!wm%Y!w'1uft!w'<!w[$UQ6!|=56u!vY/6z!v:'Q6yO2O3g010Z!v:/!sx,{!sx$|!sx1S72!sI2fv!sH3!uj3wQ6|!uj%4Q74O3S75g0115S76!tE+73O2Q76Q1;Q74O2!#7$8!um+72O3Q!t6$75O2!&N4$!#WN&Zf0f3f2O8i2Z5Hcod!#yD$Z!sE$!#W_-<fXf1f0f?f>O9!s8&Vf1f;O!#YW$Vi2[4H!&=/&[!s+$!#Y_21!#{34\4H!%0f&\!#Yg11!#Yg8!tJ&`!#Ye/`f8!#{:WY!#{:~!#{:[Y!s+$!#YkB!#{:T!#Ym&!#YU'6^!#YU+5|!yX4f6!z|%g011OS77f5Q1!$N>'!|D,fL!{%2<!$M\%LO3Q5}Q5~Q60Q61Q62Q63f0Q!#yM0!#yA0!tG%?!|E&77f>Q1Uf@!tB4UO3S78!tE02!$LO%UO3Q67Q69Q6:!u_,E!#5>'CO2S79!#5>2f[Q!$Yw+fZQ!$Y`,!#T5:!%tx6!#xR5!uT4@!uT,!#[l9VO3S7!%MP/fZ!#[l%!sA$;Q1YQ6=Q6?!uW,FO1Q6aO3Q!#zj%!u+D!t~$78f0Q7:!#Sz4A!ts,!#[28!yn,!tt-[!#[3%WO3S7<!#sG+!tt+!#[%&S7=!wF25Q6AO3Q!#y['!u6>012:Q7;f0Q7<!#Sj/\!$E`+6IQ6JQ6L!tI,!#Z1&!#F,7H!ue,GQ1!$M;%!ue/S7>Q!$Pz,4Q57!y7A!#v@07=!w%5G!tB,FQ1!$S&%!tB1?!w+,!#t<+Of0!#uS$!u>6I!sz,!#Xy97@!#x^,!vV&b!$B7&!$N]$7!y:%!#w,7`f_O2Q7?f\!#X-1a!$Em%7BQ!#X-/6MQ7@!#X$;J!t~,!#\<8!#xw-!t7%!$G+%!#y&%!tx-!#wY/OQ7>Q7B!#wT$7A!#WB%L!#WB?a!#WBA`O2S7C!s3&LO2S7D!#WB%7CQ1BfbO1Q7D!#WB+!s6$Cf\!$DA1`!#60$|Q18faQ5cf\!%tE,!#w^1bfLO3O1S7E!#WO,!s;%6Q1EQ7E!#WO$6Qfb!%=D$!$Cd2L!#TH'1<Q!&Ab$!#wU-!&CH,fb!#QQ2J!wP-!#X9%5kQ6T!#t[$!#X7-O!#X7;QO!#X7?N!t1/Q1KQ6VQ6W!#ud-!#V>:j!#V>1i!t%3R!t%,!#ud%T!#76&!~o$0O1Q2q!#Ji%C!$@V;l!#To1kO2S7F!#uy,6^Q7!#kc+R!tU%|!s@&!#v;$!#L4+2t!#L&'0Q1Ag012EQ!#vw$O6Q2sQ!&8P$!#tr/G!s+'!#tr~2<f]!%|Q/]f7fX!s4&!%|K6!#tl2A!#tl37!#tl_!%|K]i2]3sig!s3$]!s+$!#tqc!%+A26}!$=o24f2O3f3g013HS7GQ3K!z8$2}Q2~Q30Q31Q32Q33Q34Q35Q36f0Q!&7N038Q!&7'$3:!t;,!$;%+@O!$?335fAO3fBQ!t=,!#<C0PQ2fO3Q!&Gw@!#kh%!#@S+!&6A5!$?G%!$:#,R!tf+A!tf5SfBO3f4!tf-!&7|%!tO>!&5aJ3@Q!&5B3!tV$BO2O3S7H!tY1TfCO3fS!tY,S7I!vD24!&G:%r!vD?!&4t;3E!t[,TO1Q79!v+3UfDO3fT!wl1!&Fy&f3!&Fx-!#?'63AQ7HQ7I!v3?!#;@+3Gf0fRO4Q2w!sl$!#=\4!&Hm,Q!$5Z;!&du,0O4Q!&4{/!#<W-!&4r+!$52'2wg014@!uw-WfFO3S7JfV!#<v%F!#<v?V!#<vAUO2S7KQ51!#<l&KQ!%,1%51!#<l+WO1Q7KfQO4f3!#<l,U!%5U$|Q18fVQ5cfQ!%:B,6Q5dQ7JO1!#<\,!u3$O6!&|[$!tV$<fR!&G}/Rf6fM!#4N/!&3G:7!&3G38!&3G_!&G}Z!#5S0!#5I-6i2^2msi2_5modeli2`2x8i2a4coden10412012:12;000010;7112^12_12D12C0!s#'5!s=&!s7+6!s73000A!sb+Q12P12O12C12N12=0!s#=@!s[8!sX?8!sX,!s@2<!s@+`!tL>;!sL5!sI3!so6=12a!sL2!so712]!sI/6!sI,!s:+Q1I!~H,!$DD$If2Q1i!#A#02f9!#GR&!s2'!#5>/;!#gl5>!#`E,7LQ1Uf=!#_z8f:!#HN%>Q1XQ7Lf=!#xi/!}Z$!s+/012;!s+$:!s+$0Q2Zf5f4O3f0Q76!uH$c!#]]%!tm&6!#]l&!$}n$!{M-<i2b3Hx!{:%bi2c4Hsvc!s4$ci2d2Hh!s2$d!s+$>!s+$=!s+$`!s+$_!s+$^o").
Qed.

Lemma star_halted_nil : forall c tr c',
  m_halted (cfg_model c) <> None -> star segs c tr c' -> tr = [] /\ c' = c.
Proof.
  intros c tr c' Hh Hstar. inversion Hstar as [|c1 evs c2 tr2 c3 Hss Hstar2]; subst.
  - split; reflexivity.
  - exfalso. destruct c as [ms model]. cbn in Hh.
    inversion Hss; subst; cbn in Hh; congruence.
Qed.

Definition exit_post (fs : Fs.Fs) : post :=
  fun tr o => tr = [ExitEv (bv_and code (Z_to_bv 64 255)) fs]
              /\ exits_with (bv_and code (Z_to_bv 64 255)) tr o.

Definition on_path (c : config) : Prop :=
  (m_halted (cfg_model c) = None /\ m_vm_lazy (cfg_model c) = [] /\
   to_exit (cfg_ms c))
  \/ m_halted (cfg_model c) <> None.

End WithSegs.

Definition overlay_argc_bytes (sp : word) (argc : nat)
    (base_mem : word -> option byte) : word -> option byte :=
  let bytes := word_le8 (nat_to_word argc) in
  fun addr =>
    if (bv_unsigned addr =? bv_unsigned sp)%Z then nth_error bytes 0
    else if (bv_unsigned addr =? bv_unsigned sp + 1)%Z then nth_error bytes 1
    else if (bv_unsigned addr =? bv_unsigned sp + 2)%Z then nth_error bytes 2
    else if (bv_unsigned addr =? bv_unsigned sp + 3)%Z then nth_error bytes 3
    else if (bv_unsigned addr =? bv_unsigned sp + 4)%Z then nth_error bytes 4
    else if (bv_unsigned addr =? bv_unsigned sp + 5)%Z then nth_error bytes 5
    else if (bv_unsigned addr =? bv_unsigned sp + 6)%Z then nth_error bytes 6
    else if (bv_unsigned addr =? bv_unsigned sp + 7)%Z then nth_error bytes 7
    else base_mem addr.

Definition enum_state (segs : list Segment) (init_pc : N) (ph : PhdrInfo)
    (init_sp mbase : word) (init_rnd : EntryDraw) (inp : ProcInput)
    (argc : nat) (base : word -> option byte) : machine_state :=
  {| ms_regs       := ms_regs (init_machine_state segs init_pc ph init_sp mbase init_rnd inp);
     ms_fregs      := ms_fregs (init_machine_state segs init_pc ph init_sp mbase init_rnd inp);
     ms_pc_val     := ms_pc_val (init_machine_state segs init_pc ph init_sp mbase init_rnd inp);
     ms_svc_pending := ms_svc_pending (init_machine_state segs init_pc ph init_sp mbase init_rnd inp);
     ms_resv       := ms_resv (init_machine_state segs init_pc ph init_sp mbase init_rnd inp);
     ms_fcsr       := ms_fcsr (init_machine_state segs init_pc ph init_sp mbase init_rnd inp);
     ms_mem        := overlay_argc_bytes init_sp argc base;
     ms_rom        := ms_rom (init_machine_state segs init_pc ph init_sp mbase init_rnd inp) |}.

