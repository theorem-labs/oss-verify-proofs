(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the run's vDSO and vvar pages; walks over the binary's own segments lifted to the run's segment list; page materialisation). *)
(* Modified by Theorem Labs, 2026-11: made from projects/leptonica/bilateral_fuzzer/proofs/lib/K5/AG/SrzEqv.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 109 of its 247 lines of code are new or changed and 111 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/SrzEqv.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RegEqv.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.FO Require Import RzCfg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_SrzEqv () := KReplay.lz_vm "##C^I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes4list00!uhK5State=SyscallEffect00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6Common6RegEqv6ms_eqv!u525Logic3and!tJ~v8reg!tL$C!x}Y7ms_regs!u382eq00!t#;5!so$7Prelude5bvmap!xUG1!txZ8ms_fregs!sfZ9ms_pc_val!y~<6option!uj=!t1B>ms_svc_pending!wY`s!x@_fcsr!seZ6ms_mem!sd^ro!sdL3Run;vdso_set_pc!s^O<apply_e!~=$!s_O=!t?$with!u_O3Run@!s`%rite_frameK!|D;1!#4z<bool!|dK6bv_eqbK!#7JC1!#7J=Z!#6}-!tv-4True!s`B1K!u>A2C!t$76eq_indK!#:@g1!vII9bvmap_se!xzL!#8u$7eff_ret!z9V!xw$s!s_Vcopi!s_Q;!s_%zero!t?Wunmaps!v7Q:eff!s_X9eff!txQ!t?-!v9Q!s_-!wS%K!#8%B!zo98!zo%_rK!#=Z;1!#=Z|<!#=Z&_set".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Section Eqv.
Variable segs : list Segment.

Definition ms_with_regs (ms : machine_state) (R : bvmap 5 word) : machine_state :=
  {| ms_regs := R; ms_fregs := ms_fregs ms; ms_pc_val := ms_pc_val ms; ms_svc_pending := ms_svc_pending ms;
     ms_resv := ms_resv ms; ms_fcsr := ms_fcsr ms; ms_mem := ms_mem ms; ms_rom := ms_rom ms |}.

Definition succ_eqv (c2 x : config) : config :=
  match ms_svc_pending (cfg_ms c2) with
  | None => match mi_account_step segs (cfg_ms c2) (cfg_model c2) with
            | MachineOk (ms', mo') => mkCfg ms' mo'
            | MachineUnmodeled =>
                mkCfg (ms_with_regs (cfg_ms x)
                         (ms_regs (vdso_post segs (cfg_ms c2) (cfg_model c2) (vdso_frame segs)
                                     (mkEffect (reg_get (ms_regs (cfg_ms x)) 10) [] []))))
                      (cfg_model x)
            | MachineFault => x
            end
  | Some _ => match ms_svc_pending (cfg_ms x) with
              | None => mkCfg (ms_with_regs (cfg_ms x) (ms_regs (set_reg (cfg_ms c2) 10 (reg_get (ms_regs (cfg_ms x)) 10))))
                              (cfg_model x)
              | Some _ => mkCfg (cfg_ms c2) (cfg_model x)
              end
  end.

Lemma reg_get_set_same : forall (R : bvmap 5 word) (k : reg) v, reg_get (bvmap_set k v R) k = v.
Proof. intros R k v. unfold reg_get. rewrite bvmap_get_set_same. reflexivity. Qed.

Lemma apply_effect_with_regs : forall ms1 ms2 eff, ms_eqv ms1 ms2 ->
  advance_past_svc (apply_effect ms2 eff)
  = ms_with_regs (advance_past_svc (apply_effect ms1 eff))
                 (ms_regs (set_reg ms2 10 (reg_get (ms_regs (advance_past_svc (apply_effect ms1 eff))) 10))).
Proof.
  intros [R1 F1 p1 s1 rv1 fc1 m1 ro1] [R2 F2 p2 s2 rv2 fc2 m2 ro2] eff (HR & Hf & Hp & Hs & Hrv & Hfc & Hm & Hrom).
  cbn [ms_regs ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_mem ms_rom] in *. subst.
  unfold advance_past_svc, apply_effect, set_reg, ms_with_regs, ms_pc. cbn.
  replace (bv_eqb (10 : reg) 0) with false by reflexivity. cbn.
  rewrite reg_get_set_same. reflexivity.
Qed.
Lemma set_reg_10 : forall ms v, ms_regs (set_reg ms 10 v) = bvmap_set 10 v (ms_regs ms).
Proof. reflexivity. Qed.
Lemma set_reg_eqv : forall ms1 ms2 (r : reg) v, ms_eqv ms1 ms2 -> ms_eqv (set_reg ms1 r v) (set_reg ms2 r v).
Proof.
  intros ms1 ms2 r v H. unfold set_reg. destruct (bv_eqb r 0); [exact H|].
  destruct H as (HR & Hf & Hp & Hs & Hrv & Hfc & Hm & Hrom). unfold ms_eqv.
  cbn [ms_regs ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_mem ms_rom].
  repeat split; auto. apply regs_eqv_set. exact HR.
Qed.
Lemma vwr_eqv : forall rs vs ms1 ms2, ms_eqv ms1 ms2 ->
  ms_eqv (vdso_write_regs ms1 rs vs) (vdso_write_regs ms2 rs vs).
Proof.
  induction rs as [|r rs IH]; intros vs ms1 ms2 H; [exact H|].
  destruct vs as [|v vs]; [exact H|]. cbn [vdso_write_regs]. apply IH. apply set_reg_eqv. exact H.
Qed.
Lemma vdso_tail_eqv : forall A1 A2 lo fr eff ra, ms_eqv A1 A2 ->
  ms_eqv (vdso_set_pc (apply_effect (vdso_with_mem A1 (vdso_write_frame segs (ms_mem A1) lo fr)) eff) ra)
         (vdso_set_pc (apply_effect (vdso_with_mem A2 (vdso_write_frame segs (ms_mem A2) lo fr)) eff) ra).
Proof.
  ltac2:(KReplay.run1z (kr_t_SrzEqv ()) [] "##m;p%1p%2p'2g0000S10Q10g0017S11g001ZS12g0028S13Q!s%1g002]S14O1O1O1S15!s,%6!s6'7g003BQ11Q12Q!sD'8O1g003bQ!sE$4`S19f5f4O2g006AS1:g006\S1;g008?S1<f6O1Q1<f5O1O2Q!sF$9>S1=g009XQ!tk$:D!t_$!tW$S1>O1S1?Q17O2S1@g00:iS1A!sm%A!sm$3Q1:Q1=!tQ%;iS1B!sD%B!sD/g00<jS1CQ17O1S1Dg00=LS1E!sQ%E!so1Dg00>RS1F!sD%F!sD1!uw%!v6$S1Gg00?QS1H!sQ%H!t`2Q1CQ18O1pB1!wV$Ig00@PS1J!sU%J!sU'=Q!sA$ANS1K!sA%K!sA%O2!s$,Q19g00BLS1Lg00CDS1Mg00D=S1Nf7g00E7S1Op,4segsQ1Jf7O1!wS$4O2f3O2f!si$LQ1MQ1Nf6Q!sR06!sR5O2f0Q1;Q1<f8!w{%7!w{&!t~$@Q1Af9!wM%8!uk2B!s?%B!s?1DQ1E!s?%E!s?4F!s?%F!s?1GQ1H!s?%H!s?1IQ1J!s?%J!s?'!s<%K!s<%K!s<%!v\1!u--:!u-%9!u-4!s?$B!s?1!u-$!s?$E!s?4F!s?%F!s?1!u-$!s?$H!s?1!u-$!s?$J!s?'!u-'!s<$!u5$!u-/Q19!wz,;!wz1;O1f9f8!wz$7O2f6!xN/:!sR1:!sR5!xN%!v0'<!v0%;!v04=!v0%<!v04!s?$E!s?4F!s?%F!s?1!v0$!s?$H!s?1!v0$!s?$J!s?'!v0'!s<$K!s<%!x65!tk$>!tk%=!tk4!s?$E!s?4F!s?%F!s?1!tk$!s?$H!s?1!tk$!s?$J!s?'!tk'!s<$!tr$!tk,!ws0?!wG1?O1f=f<!wG$;O2f:!ws/>!sR1>!sR5!ws+!um$@!um%?!um4A!um%@!um4!s?$F!s?1!um$!s?$H!s?1!um$!s?$J!s?'!um'!s<$K!s<%!wX3!tP$B!tP%A!tP4!s?$F!s?1!tP$!s?$H!s?1!tP$!s?$J!s?'!tP'!s<$!tW$!tP'!w=0C!vi1CO1fAf@!vi$?O2f>!w=/B!sR1B!sR5!w=+!uR$D!uR%C!uR4E!uR%D!uR4!s?$H!s?1!uR$!s?$J!s?'!uR'!s<$K!s<%!vz4FfF!t5%E!t54!s?$H!s?1!t5$!s?$J!s?'!t5'!s<$!t<$!t5%!v_0G!v31GO1fEfD!v3$CO2fB!v_/F!sR1F!sR5!v_/FfH!u7%G!u74I!u7%H!u74!s?$J!s?'!u7'!s<$K!s<%!vD/!sr$J!sr%I!sr4!s?$J!s?'!sr'!s<$!sy$O3!v%2K!uU1KO1fIfH!uU$GO2fF!v%/J!sR1J!sR5!v%+!tt$L!tt%K!tt4M!tt%L!tt1!s<$K!s<%!uf,!sW$N!sW%M!sW1!s<$K!s<'!uK-O!tw1OO1fMfL!tw$KO2fJ!uK/N!sR1N!sR5!uK+!tY$P!tY%O!tY1Q!tY%PO1O3g00F4S1Pg00FNS1Qg00FnS1RQ1?g00G[S1S!s1%H>Q13Q1>O1O1g00H\S1TO3S1UQ!sH'I8Q!s9%VO3S1WO2!t@$Qg00IVS1XQ!s{$Q1UQ11Q1?O1eQ1VO3!tQ$J6Q1QQ1X!s+$:!#@s$g00JRS1YQ1<Q!s+&QQ10f0!s4%fTO1Q1A!s,%B!s,%E!s,%F!s,%H!s,%!vO/TO1fRfQO4Q1KfTO1O8S1ZQ1Yg00KYS1[!to$7Q1Ug00LIS1\!v`%<Q1ZO1O5Q1A!s0$Q1B!s-&E!s-&F!s-&H!s-&J!s-&K!s`%8n010!s#$20001S1]!u3$Q!s-%B!s-&E!s-&F!s-&H!s-$g00M?S1^g00N8S1_!t'$]O1S1`g00O1S1ag00OiS1bQ!s9$PbS1c!xL$2g00Q[S1d!s4+RSS1e!xh+SLS1f!sB%!ty$]!v0%g!tk&gO1fOg00TE!#Ht%h!tj$g!tj&g!u_&g!u_&g!sd%i!vP&!x#<S!t,$!s,%B!s,%E!s,%F!s,%H!s,%!x#/S!x#'S1jQ1KfS!t:%k!sy$!w},Q!wx-k!wx+k!w'&k!w'&k!w'&k!u?&k!u?&k!u?&k!wx7l!u+$Q!s-%B!s-&E!s-&F!s-&H!s-&^Q!wn&lO1S1mQ1aQ1bQ1mQ!w_'Q!wZ'Q!wU'Q!wP0l!uV%n!tC&nO1fOQ!wF&n!t8&n!u,&n!u,&n!sZ%o!#J32Q!wY%AQ!sA$!#53'7!u=$i!uE&!sA0D!uP$i!uX&!sA3F!sA&F!sA2G!td$i!tl&o!#6G2!sA&J!sA+!#4=%!s>&K!s>&O!#JA,O2i201bpB0120g00Tg!#5-%RO1!s0$!#31$!xn7!~<$5!sB:SO1O5!vC1!#3U&S!vA0fOfO!ur0hQ1hO3S1p!v-/!#3|&S!v+3!#46&S!v&2!y5%!{F'f0!{A'q!y?'q!y?I!sn%j!s\'j!s\G!#8W-!tm$!|[%!w>411o!w>$1g00UES1r!w16O!vm-!sB:R!w16!~_&RO1O3S1s!w4,NfNO3S1t!s8$!w%1!~~&!sZ&u!w+0!#3;%!sB&v!w/<!yP&fQfPO4S1w!vV'wQ1cfO!vV'!s/&e!#;|&f!s8%S1xQ1xO3S1y!v_,!tH$K!tH'zO2S1{O2S1|O2S1}O2S1~O2S20O2g00U`!#5T'!v6$!vG,fJO5Q1rQ1sQ20fF!s1$tQ1~Q1P!v5$O2!s9$pQ1}!s9$DQ1h!s:&uQ1|f:!s1$vQ1{f6!s1$yQ1z!sP$IQ1xO2f1O4!s$/!#6P&2O6!|R'!#7W1Y!x=9!#7ha!w?$!#7e+21!#7I&21!sq$!s-&E!s-&F!s-&H!s-&J!s-&K!s-$O8S22!tW$Q!s-%B!s-&E!s-&F!s-&H!s-&!#7;&22O1S23!xl&23!xlG!tC$2!tC%4!tC&4O1fN!#7;%!s;%H!s-&J!s-&K!s-$O8S25O1!w&R!y7$!|3$Q1B!s,%E!s,%!{l$!{W&!z{$!z?%8S26!vn+!#_W$!s-&E!s-&F!s-&H!s-&J!s-&K!s-$O8S27!tC$Q!s-%B!s-&E!s-&F!s-&H!s-&!vn+7O1S28!vn'8!vnL7!tC%!#]J$Q29!vn/!#\S$!s-&J!s-&K!s-$O8S2:!#;'3!w%%AQ!sA$!#;'0!sA%B!sA2D!uP$5!uX&!sA3F!sA&F!sA2G!td$5!tl&:!#8#1J!sA&J!sA+!#;'&!s>%K!s>&!#6k0eQ1Wf0O6i221HpB212!#Le0R!#4q4PfOO4O2fNO2fMO!#J@,Q!sR1Q!sR5O2ei234HrompB0123i242H!s2%4f1f0O2n20!#A4&12!s/&!sF$2i253Hfc!s3$5!sS+1!sS;63Hrv!s3$6!sSE72Hs!s2$7!sRE82Hp!s2$8!sRE92Hf!s2$9!sRE:2HR!s2$:!sRE;2ra!s2$;i2<3ef!t3%<i2=2fr!s2$=i2>2l!#<6$>i2?2A2!s2$?i2@2A1!s2$@o").
Qed.
Lemma vdso_post_eqv : forall ms1 ms2 mo f eff, ms_eqv ms1 ms2 ->
  ms_eqv (vdso_post segs ms1 mo f eff) (vdso_post segs ms2 mo f eff).
Proof.
  intros ms1 ms2 mo f eff H.
  assert (Hra : ms_reg ms1 1 = ms_reg ms2 1) by (apply ms_reg_eqv; exact H).
  assert (Hsp : ms_sp ms1 = ms_sp ms2).
  { change (ms_reg ms1 2 = ms_reg ms2 2). apply ms_reg_eqv; exact H. }
  assert (Hrr : vdso_read_regs ms1 = vdso_read_regs ms2).
  { unfold vdso_read_regs. apply List.map_ext. intros r. cbv beta. apply ms_reg_eqv; exact H. }
  assert (Hrb : ms_read_byte ms1 = ms_read_byte ms2).
  { pose proof H as (_ & _ & _ & _ & _ & _ & Hm & Hrom). unfold ms_read_byte. rewrite Hm, Hrom. reflexivity. }
  unfold vdso_post. cbv zeta. rewrite <- Hra, <- Hsp, <- Hrr, <- Hrb.
  apply vdso_tail_eqv. apply vwr_eqv. exact H.
Qed.
Lemma vdso_post_a0 : forall ms mo f eff, reg_get (ms_regs (vdso_post segs ms mo f eff)) 10 = eff_ret eff.
Proof.
  intros ms mo f eff. unfold vdso_post, vdso_set_pc, apply_effect. cbn [ms_regs].
  rewrite set_reg_10. apply reg_get_set_same.
Qed.
Lemma vdso_post_regs_ret : forall ms mo f e1 e2, eff_ret e1 = eff_ret e2 ->
  ms_regs (vdso_post segs ms mo f e1) = ms_regs (vdso_post segs ms mo f e2).
Proof.
  intros ms mo f e1 e2 H. unfold vdso_post, vdso_set_pc, apply_effect. cbn [ms_regs]. rewrite H. reflexivity.
Qed.
Lemma with_regs_of_eqv : forall a b, ms_eqv a b -> b = ms_with_regs a (ms_regs b).
Proof.
  intros a [R F p s rv fc m ro] (_ & Hf & Hp & Hs & Hrv & Hfc & Hm & Hrom).
  cbn [ms_regs ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_mem ms_rom] in *. subst.
  reflexivity.
Qed.
Lemma succ_vdso_regs : forall ms1 ms2 mo f eff, ms_eqv ms1 ms2 ->
  ms_with_regs (vdso_post segs ms1 mo f eff)
    (ms_regs (vdso_post segs ms2 mo f (mkEffect (reg_get (ms_regs (vdso_post segs ms1 mo f eff)) 10) [] [])))
  = vdso_post segs ms2 mo f eff.
Proof.
  intros ms1 ms2 mo f eff H. rewrite vdso_post_a0.
  rewrite (vdso_post_regs_ret ms2 mo f (mkEffect (eff_ret eff) [] []) eff eq_refl).
  symmetry. apply with_regs_of_eqv. apply vdso_post_eqv. exact H.
Qed.










Lemma succ_eqv_fwd : forall c1 c2 e x, cfg_eqv c1 c2 -> sstep_cfg segs rz_cfg c1 e (SNext x) ->
  sstep_cfg segs rz_cfg c2 e (SNext (succ_eqv c2 x)) /\ cfg_eqv x (succ_eqv c2 x).
Proof.
  intros [ms1 mo1] [ms2 mo2] e x [Hms Hmo] H. cbn [cfg_ms cfg_model] in *. subst mo2.
  pose proof Hms as Hms0. destruct Hms as (HR & Hf & Hp & Hs & Hrv & Hfc & Hm & Hrom).
  assert (Hpc : ms_pc ms1 = ms_pc ms2) by exact Hp.
  inversion H as [ms model ms' model' Hh Hsvc Hacc | | |
                 ms model fn n eff model' model'' evs' Hh Hsvc Hacc Hfn Hn Hspec Hret Hh' Hmat | | |
                 ms model x8 eff model' model'' evs' Hh Hsvc Hspec Hns Hh' Hmat |
                 | ms model x8 eff model' evs' code Hh Hsvc Hspec Hh' Hk
                 | ms model x8 eff model' evs' sig Hh Hsvc Hspec Hk | ]; subst.
  -
    pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms2 mo1) as [[a2 m2]| |] eqn:E2; try contradiction.
    destruct HA as [HA Hm2]. subst m2.
    unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite <- Hs, Hsvc, E2.
    split; [apply sstep_cfg_instr; auto; rewrite <- Hs; exact Hsvc | split; [exact HA | reflexivity]].
  -
    pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms2 mo1) as [[a2 m2]| |] eqn:E2; try contradiction.
    assert (Hx : succ_eqv (mkCfg ms2 mo1) (mkCfg (vdso_post segs ms1 mo1 (vdso_frame segs) eff) (with_vdso_bump model''))
                 = mkCfg (vdso_post segs ms2 mo1 (vdso_frame segs) eff) (with_vdso_bump model'')).
    { unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite <- Hs, Hsvc, E2. cbv beta iota.
      rewrite (succ_vdso_regs ms1 ms2 mo1 (vdso_frame segs) eff Hms0). reflexivity. }
    rewrite Hx. split.
    + eapply sstep_cfg_vdso_call;
        [exact Hh | rewrite <- Hs; exact Hsvc | exact E2 | rewrite <- Hpc; exact Hfn | exact Hn
        | rewrite <- (sys_input_eqv segs ms1 ms2 (Z_to_bv 64 n) Hms0); exact Hspec | exact Hret | exact Hh' | exact Hmat].
    + split; [apply vdso_post_eqv; exact Hms0 | reflexivity].
  -
    assert (Hx : succ_eqv (mkCfg ms2 mo1) (mkCfg (advance_past_svc (apply_effect ms1 eff)) model'')
                 = mkCfg (advance_past_svc (apply_effect ms2 eff)) model'').
    { unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite <- Hs, Hsvc. cbn [advance_past_svc ms_svc_pending].
      rewrite (apply_effect_with_regs ms1 ms2 eff Hms0). reflexivity. }
    rewrite Hx. split.
    + eapply sstep_cfg_syscall; eauto; [rewrite <- Hs; exact Hsvc | rewrite <- (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hspec
                                       | rewrite <- (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hns].
    + split; [apply apply_effect_eqv, Hms0 | reflexivity].
  -
    assert (Hx : succ_eqv (mkCfg ms2 mo1) (mkCfg ms1 model') = mkCfg ms2 model').
    { unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite <- Hs, Hsvc. reflexivity. }
    rewrite Hx. split; [|split; [exact Hms0 | reflexivity]].
    eapply sstep_cfg_exit; eauto; [rewrite <- Hs; exact Hsvc | rewrite <- (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hspec].
  -
    assert (Hx : succ_eqv (mkCfg ms2 mo1) (mkCfg ms1 model') = mkCfg ms2 model').
    { unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite <- Hs, Hsvc. reflexivity. }
    rewrite Hx. split; [|split; [exact Hms0 | reflexivity]].
    eapply sstep_cfg_killed; eauto; [rewrite <- Hs; exact Hsvc | rewrite <- (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hspec].
Qed.

Lemma succ_eqv_bwd : forall c1 c2 e st, cfg_eqv c1 c2 -> sstep_cfg segs rz_cfg c2 e st ->
  (exists x, sstep_cfg segs rz_cfg c1 e (SNext x) /\ st = SNext (succ_eqv c2 x)) \/ sstep_cfg segs rz_cfg c1 e SError.
Proof.
  intros [ms1 mo1] [ms2 mo2] e st [Hms Hmo] H. cbn [cfg_ms cfg_model] in *. subst mo2.
  pose proof Hms as Hms0. destruct Hms as (HR & Hf & Hp & Hs & Hrv & Hfc & Hm & Hrom).
  assert (Hpc : ms_pc ms1 = ms_pc ms2) by exact Hp.
  inversion H as [ms model ms' model' Hh Hsvc Hacc | ms model Hh Hsvc Hacc | ms model Hh Hsvc Hacc Hve
                 | ms model fn n eff model' model'' evs' Hh Hsvc Hacc Hfn Hn Hspec Hret Hh' Hmat
                 | ms model fn n eff model' evs' Hh Hsvc Hacc Hfn Hn Hspec Hret Hh' Hmat
                 | ms model fn Hh Hsvc Hacc Hfn Hun
                 | ms model x8 eff model' model'' evs' Hh Hsvc Hspec Hns Hh' Hmat
                 | ms model x8 eff model' evs' Hh Hsvc Hspec Hns Hh' Hmat
                 | ms model x8 eff model' evs' code Hh Hsvc Hspec Hh' Hk
                 | ms model x8 eff model' evs' sig Hh Hsvc Hspec Hk
                 | ms model x8 Hh Hsvc Hspec]; subst.
  -
    pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms1 mo1) as [[a1 m1]| |] eqn:E1; try contradiction.
    destruct HA as [HA Hm1]. subst m1. left.
    exists (mkCfg a1 model'). split; [apply sstep_cfg_instr; auto; rewrite Hs; exact Hsvc|].
    unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite Hsvc, Hacc. reflexivity.
  - pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms1 mo1) as [[a1 m1]| |] eqn:E1; try contradiction.
    right. apply sstep_cfg_instr_fault; auto; rewrite Hs; exact Hsvc.
  - pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms1 mo1) as [[a1 m1]| |] eqn:E1; try contradiction.
    right. apply sstep_cfg_instr_unmodeled; [exact Hh | rewrite Hs; exact Hsvc | exact E1 | rewrite Hpc; exact Hve].
  -
    pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms1 mo1) as [[a1 m1]| |] eqn:E1; try contradiction.
    left. exists (mkCfg (vdso_post segs ms1 mo1 (vdso_frame segs) eff) (with_vdso_bump model'')). split.
    + eapply sstep_cfg_vdso_call;
        [exact Hh | rewrite Hs; exact Hsvc | exact E1 | rewrite Hpc; exact Hfn | exact Hn
        | rewrite (sys_input_eqv segs ms1 ms2 (Z_to_bv 64 n) Hms0); exact Hspec | exact Hret | exact Hh' | exact Hmat].
    + unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite Hsvc, Hacc. cbv beta iota.
      rewrite (succ_vdso_regs ms1 ms2 mo1 (vdso_frame segs) eff Hms0). reflexivity.
  -
    pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms1 mo1) as [[a1 m1]| |] eqn:E1; try contradiction.
    right. eapply sstep_cfg_vdso_materialization_fault;
      [exact Hh | rewrite Hs; exact Hsvc | exact E1 | rewrite Hpc; exact Hfn | exact Hn
      | rewrite (sys_input_eqv segs ms1 ms2 (Z_to_bv 64 n) Hms0); exact Hspec | exact Hret | exact Hh' | exact Hmat].
  -
    pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms1 mo1) as [[a1 m1]| |] eqn:E1; try contradiction.
    right. eapply sstep_cfg_vdso_unmodeled;
      [exact Hh | rewrite Hs; exact Hsvc | exact E1 | rewrite Hpc; exact Hfn |].
    destruct Hun as [Hn0 | [(n & Hn & Hsp) | (n & eff & model' & evs & Hn & Hsp & Hor)]].
    + left. exact Hn0.
    + right. left. exists n. split; [exact Hn|].
      rewrite (sys_input_eqv segs ms1 ms2 (Z_to_bv 64 n) Hms0). exact Hsp.
    + right. right. exists n, eff, model', evs. split; [exact Hn|]. split; [|exact Hor].
      rewrite (sys_input_eqv segs ms1 ms2 (Z_to_bv 64 n) Hms0). exact Hsp.
  -   left.
    exists (mkCfg (advance_past_svc (apply_effect ms1 eff)) model''). split.
    + eapply sstep_cfg_syscall; eauto; [rewrite Hs; exact Hsvc | rewrite (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hspec
                                       | rewrite (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hns].
    + unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite Hsvc. cbn [advance_past_svc ms_svc_pending].
      rewrite (apply_effect_with_regs ms1 ms2 eff Hms0). reflexivity.
  - right. eapply sstep_cfg_syscall_materialization_fault; eauto; [rewrite Hs; exact Hsvc | rewrite (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hspec
                                       | rewrite (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hns].
  -   left. exists (mkCfg ms1 model'). split.
    + eapply sstep_cfg_exit; eauto; [rewrite Hs; exact Hsvc | rewrite (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hspec].
    + unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite Hsvc, Hs, Hsvc. reflexivity.
  -   left. exists (mkCfg ms1 model'). split.
    + eapply sstep_cfg_killed; eauto; [rewrite Hs; exact Hsvc | rewrite (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hspec].
    + unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite Hsvc, Hs, Hsvc. reflexivity.
  - right. eapply sstep_cfg_syscall_unmodeled; eauto; [rewrite Hs; exact Hsvc | rewrite (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hspec].
Qed.

Lemma node_ok_eqv : forall c1 c2 (I : Type) evs nx, cfg_eqv c1 c2 ->
  node_ok segs c1 I evs nx -> node_ok segs c2 I evs (fun i => succ_eqv c2 (nx i)).
Proof.
  intros c1 c2 I evs nx Heqv [Hfw Hbw]. split.
  - intros i. exact (proj1 (succ_eqv_fwd c1 c2 (evs i) (nx i) Heqv (Hfw i))).
  - intros e st Hst. destruct (succ_eqv_bwd c1 c2 e st Heqv Hst) as [(x & Hx & ->) | Herr].
    + destruct (Hbw e (SNext x) Hx) as (i & -> & Hxi). injection Hxi as Hxi. exists i. split; [reflexivity | rewrite Hxi; reflexivity].
    + destruct (Hbw e SError Herr) as (i & _ & Hc). discriminate Hc.
Qed.

Theorem realizes_eqv : forall c1 T, realizes segs c1 T -> forall c2, cfg_eqv c1 c2 -> realizes segs c2 T.
Proof.
  intros c1 T H. induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq]; intros c2 Heqv.
  - apply (rz_node segs c2 I evs (fun i => succ_eqv c2 (nx i)) T i0); [exact (node_ok_eqv c c2 I evs nx Heqv Hnode)|].
    intros i. apply (IH i). exact (proj2 (succ_eqv_fwd c c2 (evs i) (nx i) Heqv (proj1 Hnode i))).
  - apply rz_halt. destruct Heqv as [_ Hmo]. rewrite <- Hmo. exact Hh.
  - eapply rz_conseq; [apply (IH c2 Heqv) | exact Heq].
Qed.

Theorem srealizes_of_realizes_eqv : forall c1 c2 T, realizes segs c1 T -> cfg_eqv c1 c2 -> srealizes segs c2 T.
Proof. intros c1 c2 T H He. apply srealizes_of_realizes. exact (realizes_eqv c1 T H c2 He). Qed.

End Eqv.
