(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the mmap grant guard is Linux's placement (linux_place_is), munmap uses the model's mmap_fixed_destroyed_next, brk grants are page ranges, and the mmap and mprotect lemmas take the placement-decline and vDSO-range premises; taken in part from projects/simdjson/fuzz_ondemand/proofs/lib/AS/RefNodes.v, 72 lines within its lines 10-687. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/RefNodes.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 19 of its 381 lines of code are new or changed and 591 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import Placement ExecutableSpecs.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap Mprotect.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AsanCeil.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.FO.P04 Require Import Mmap Mprotect.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import
  SimInv ExitSim PropExec CatExec CatSim SeqExec StreamExec MmapSim AllocSim FileSim
  ShapeAlg Nodes StoreOk AgentLib AgentNodes SpecConsts.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import LiaFastAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefNodes () := KReplay.lz_vm "##V6C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit2AS8AllocSim?apply_zeros_one!tN25Logic2eq00!w<;?!s<23Run;!s|-K!uH;4list02!uh<4prod00K!sFA1!t-B1!vNh7MmapSim5zfill!v%O<!v%%unmapsC!v|78eq_ind_r!v$=bool!v$?!sF$2I!teJ>!|6$!sE+=machine_state00K!smh1C!smY7ms_regs!{MiPropExec7fp!s|m:AgentNodes>asanreflect_fxK!}tC1!sHD2!uoq6fp_csr!#61H9bvmap_setK!#4XC!#5m=1Z!#5f-!{P-4Tru!y0N5State7eff_retK!s\P=SyscallEffect01I!#3+@0I!tbQMemCopy!#7V=3nat!#63L!{k28ms_f!zn$!sfY9ms_pc_val!sgZ>ms_svc_pending!~&`sv!se^f!z{>!seB6ms_mem!sd^rom!#89Uwrites!s_Vcopi!s_M!zH%:eff!#9S'!s_O9eff!#=7$!t?V!tx\!v:'!#3d>6bv_add!sKA7Z_to_bv!#6+p4mkst!syiRef!#8p6!#8+qregupd!s{r!wE$iK!#D8:1!t=rb_npc4!#:@H6bv_eqb!#9r?!tnr:!tA%_neqI!tE=N!#8Y3!vO%3and!sA/!t~60!{PA;bv_unsigne!{zB5!tx$!#E:76!#E:$!tq85False!u6:!#=I$0!s{89!s_$_ind!sE83not!#5\N@advance_past_svc!#6AUeffect!#Clr5epen!wCB4BvWfC46Stdlib!ux%HFunctionalExtens!s1$ityIf!s?+_e!s@0!#Kto6un!#Ku$!#A2:andbC5!u&&6ZArith6BinInt1Z3le!sC?t!sC>add!tC<3orb!vF+4Bool!s'$;orb_f!yg$r!ve-ists4List7existsb!s~=fst!sC=snd".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.

Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.

Definition t_alt3 (A B C : TSet) : TSet := t_alt2 A (t_alt2 B C).

Lemma with_tid_halted : forall t m, m_halted (with_tid t m) = m_halted m.
Proof. intros t m. reflexivity. Qed.

Lemma with_vmmaps_eta : forall m,
  with_vmmaps (m_vmmaps m) m = m.
Proof. intros m. destruct m as [? [? ? ?] ? ? ? ?]; reflexivity. Qed.

Lemma vmmaps_eta : forall h,
  mkVmMapsFull (vm_reserved h) (vm_maps h) (vm_noaccess h) (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h) = h.
Proof. intros h. destruct h; reflexivity. Qed.

Lemma Z_to_bv_u_eq' : forall (a : word) (z : Z), z = bv_unsigned a -> Z_to_bv 64 z = a.
Proof. intros a z ->. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.

Lemma vm_forget_range_halted : forall lo hi m,
  m_halted (vm_forget_range lo hi m) = m_halted m.
Proof. reflexivity. Qed.

Section WithSegs.
Variable segs : list Segment.

Lemma mmap_check : forall ms x8 model eff,
  bv_unsigned x8 = 222%Z ->
  check_syscall (sys_input segs ms x8) eff model
  = check_mmap (ms_gpr ms 0) (ms_gpr ms 1) (ms_gpr ms 2) (ms_gpr ms 3) (ms_gpr ms 4) (ms_gpr ms 5) eff model.
Proof. intros ms x8 model eff Hno. unfold check_syscall. rewrite in_sysno_sys_input, Hno. reflexivity. Qed.

Lemma munmap_check : forall ms x8 model eff,
  bv_unsigned x8 = 215%Z ->
  check_syscall (sys_input segs ms x8) eff model = check_munmap (ms_gpr ms 0) (ms_gpr ms 1) eff model.
Proof. intros ms x8 model eff Hno. unfold check_syscall. rewrite in_sysno_sys_input, Hno. reflexivity. Qed.

Inductive three : Type := T1 | T2 | T3.

Lemma adv_ret_epend : forall regs pc mem rom x8 r,
  advance_past_svc (apply_effect (epend regs pc mem rom x8) (mkEffectU r [] [] [] [] []))
  = mkst (regupd regs 10 r) (v_addi pc 4) mem rom.
Proof. intros. unfold epend. apply adv_eff_ret. Qed.

Lemma adv_zeros1_epend : forall regs pc mem rom x8 r a n,
  advance_past_svc (apply_effect (epend regs pc mem rom x8) (mkEffectU r [] [(a, n)] [] [] []))
  = mkst (regupd regs 10 r) (v_addi pc 4) (zfill a n mem) rom.
Proof.
  ltac2:(KReplay.run1z (kr_t_RefNodes ()) [] "##H4p%1p%2p'2g0000g000\S10g001:g001_S11g002DS12O1O1S13O1S14g002iS15Q10Q11!s%4!sR&6O1S17O1!s$%S18O1S19O2Q19Q19g003LQ!sj&!sL$S1:O1pB1000S1;Q1;!sO%!sU,nf5f1f0O3g005LS1<Q1;g005fS1=f5g006^S1>g007>S1?!s^%O2S1@g007^S1A!s9%!sj$4g008>S1BQ1@O1S1CO3S1DO2g008^S1Ef1f0f5O3S1FO3eQ!t:$Q1=g00:1S1Gf5Q1CO2Q1DO2Q1FO3S1HeQ1Hg00:jS1Ig00;HS1Jg00;hQ1JQ1<g00<HS1Kg00=OS1Lg00>VS1MQ1LQ1M!sJ$Kf0Q1Lf9g00?US1Ng00@kS1OO1f8g00BJS1PQ19f5O2S1Qg00BlQ19O1S1Rg00CNS1SQ!sT$7f6O8S1TQ!t5$DcS1UQ14!ve%ESS1VQ!x3$F6S1W!wy$3!wG%Xg00FTS1YO3S1Zg00G0S1[g00GfS1\f4Q1BQ!vx$g00HdQ1:O1O2O1S1]Q1>Q1@Q!w&+3f2O4Q!vu%^Q1CQ1Bg00IDS1_O1!sm/J<!sh%`O6S1aO1!v&$TO1O5g00J[S1b!s5$S1cg00K[S1d!s6$g00L\S1e!s3'MbS1f!s3'NaS1g!s]&hg00O`S1i!sC'P^S1j!t1%8n010!s#$20001S1kO1Q1bQ!s-%d!s-&e!s-&f!s-&g!s-$g00Q\S1lg00RUS1mQ1i!s>$S1nQ1=Q1GQ1ng00SNS1oQ1aO1!yr$TGS1p!s5,U?S1q!s5%3g00V8S1r!sD&Q1j!sv$O8S1s!te&s!tE$W1S1tQ18!tp$!s9&V!s6$WQ!}'%uO2S1vO3Q1R!s%$g!sN$!tp$!s-$j!s-$O8g00X<S1wg00YOS1xg00ZlS1yf9Q1Zf4!tb$\AS1zf8Q!s{%{Q1Ef3f2f7O3S1|f6O5O3i201bpB0120Q1I!xo$zf7!sX&}!s6$<Q1K!{O$!zF&!t-$f9O5S1~!uQ$LQ!s/0cf8Q1Q!u3$h!{4&20O1S21!s?,gQ!s9%2!w6%f7!}I&^O2S23!sZ%4O1f0!u},24O1Q!sB%!t8'NQ1xO1Q1{!sL'S!s7&|!sh%5O3!uQ-;Q1Ef2f1f6O3S26!s7$!uR+!u7-!tv-22f0!sq%7!t60gQ27O1!sB%Q2!ve$11o!t:$1g00]V!vQ63f8O5S28!u,,}!u,226f5O8O!v2'6!v2&!}S12f1!}S'29O2S2:f0O6Q!yl$f7Q1vO3S2;g00^0f7O1O6!u[,28!u[&!s/4f!td%OO1f7Q!#4V$4O2S2<!tm'OO1f!tl$S2=O1S2>f7Q!sD&gQ!s9%?!sG'@!sl$!sD,@O1Q2:!sB%AO1Q2;!ve-A!sC+Q1wQ1xQ1yf8!vM$O3Q1}!v2%5S2B!#7p&K!#6r&!s++!w&,Q1[Q1\f3Q1]Q29!#4h$Q!#4c$`O6S2C!#4Q$2=O1O5Q2>Q1d!s3$Q1e!s-&f!s-%2?Q1i!s9&j!sV%8S2D!~%%!s-%d!s-&e!s-&f!s-&g!s-&lQ!#3^$2DO1S2E!#3^%2EQ1oQ2C!#3+$p!s0+q!s0%3Q1r!s:+j!sb$O8S2F!tG&!s-$!#3E&!s4%!#30/!s9%i!s-&j!s-$O8Q2BO3S2GeQ2Geg00_E!vO$ZQ!#9A&`2S2HQ1YO3S2IO3g00`P!sI&2I!w;$5Q14O1!s7%O3S2Jg00aiS2KQ15f0O1Q15f1O1g00bG!sW%f2O1!#>/$!#<,$bbS2Lg00c@S2Mf3f2O2Q!s/$1O2O3!#>x%2NQ1<Q2LQ2M!{N$!sI$2f0O2!sm$Q15f3O1!sA$3S2O!s\%Q2O!s\,4f3!s\%4f2!t#,g00cj!~Y$0O3f1n20!#92&12!s-%0i222b2!}x$2i232b1!s2$3i241n!s1$4Q!ue3Q2NpB1122!s+$3!s+$4f0!vY+!}`%!ti&!s<%!tk$Q14Q2IO2!w1$dNQ2LQ1X!sL$Lp-0f0g00djS2Pg00eGQ2Pi251zn011250003!u3&!s'$i261e!tm$6Q1YQ2H!~k$!sa%cQ2Pf0O2i271HpB2127i282Hc!s2$8!s8%!sb$8g00fBQ2JO1eO4!#39&g00f[S2Qg00gXS2RQ2=Q2CO2O1!yh$ei292Hm!sm$!#8t&2QQ2Rg00hQf7f6f5!wV$5Q1\f2Q1]Q1D!}J3!st$!~W+7!zQ%Q1XQ1Yg00ig!s4%O2dO3f!xs$zf6Q1uO2Q1Ff4O5O3!ut%4i2:1a!s1$:i2;1r!s1$;i2<2x8!s2$<i2=3rom!s3$=i2>3me!s3%>i2?2pc!s2$?i2@4regs!s4$@o").
Qed.

Lemma adv_unmaps1_epend : forall regs pc mem rom x8 r a n,
  advance_past_svc (apply_effect (epend regs pc mem rom x8) (mkEffectU r [] [] [(a, n)] [] []))
  = mkst (regupd regs 10 r) (v_addi pc 4) (unfill a n mem) rom.
Proof.
  ltac2:(KReplay.run1z (kr_t_RefNodes ()) [] "##Mtp%1p%2p'2g0000g000\S10g001:g001_S11g002DS12O1O1S13O1S14g002iS15Q10Q11!s%4!sR&6O1S17O1!s$%S18O1S19O2Q19Q19g003LQ!sj&!sL$S1:O1S1;pB1000S1<Q1<!sR%!sX+jJ!s1$;g00:1S1=f5g006^S1>g007>S1?!sQ%O2S1@g007^S1A!s9%f1f0O4g008>S1BQ1@O1S1CO3S1DO2S1Eg00kLS1Ff1f0f5O3S1G!tB%:jS1Hg00;HS1Ig00l`S1Jg00m>S1Kg00c@S1LQ18f2O2S1MQ!s3%0O2S1NO2g00m[S1OQ1Ng00n8S1PQ!sK+1O2S1QO2O!sa$RQ!t-$5LS1SQ1;Q1IQ1;f0g00BlS1TQ!v=%Uf7f1O1n010!s#$20000!sR%Q1JQ1K!t&&3O2S1VQ1QO2Q1OQ1QQ1PQ1VQ1M!t>%Q!sp9O3i201bpB0120g00]VS1W!t\+Q1RQ1Uf6f0!s^3S1X!uc$nUQ1Rg00;hS1Y!s8$o2Q1RO1O6Q!uM-g00oQQ1@!s%$!u+,g00om!wv&0O!u9$Z!u93Z!sQ'10J!sQ/!s$%i211z!u4$1Q1>!t,$!xo'2f1O4Q!xb%[O3!u?:Q1XO3e!tz'=f6Q1[f0O3Q1Ff2f1!sY$4O3ei221x!t7$2O5!sU$<g00Q\S1\g005fS1]Q1EQ1CO2Q1BQ!zX$g00Hd!x6$O2O1S1^O2Q1GO3S1_eQ1_Q1H!v<$Y!s+$Sg00<HS1`g00=OS1ag00>VS1bQ1aQ1b!sJ$`f0Q1af9g00?US1cg00@kS1dO1f8g00BJS1eQ19f5O2S1fQ1TQ19O1S1gg00CNS1hQ!sR$7f6O8S1iQ!t3$DcS1jQ14!u#%ESS1kQ!~R$F6S1l!~@$3!}f%mg00FTS1nO3S1og00G0S1pg00GfS1qf4Q1^Q1C!wN33f2!wN+rQ1Bg00IDS1sO1!vG/J<!vB%tO6S1uO1!ui$iO1O5g00J[S1v!s5$S1wg00K[S1x!s6$g00L\S1y!s3'MbS1z!s3'NaS1{!s]&|g00O`S1}!sC'P^S1~!t1%8!y%01S20O1Q1vQ!s-%x!s-&y!s-&z!s-&{!s-&\g00RUS21Q1}!s9$S22Q1]Q1=Q22g00SNS23Q1uO1!|-$TGS24!s5,U?S25!s5%3g00V8S26!sD&Q1~!sv$O8S27!t`&7!u2$W1S28Q18!tk$!s9&V!s6$lQ16O1S29O2S2:O3Q1g!s%${!sN$!tp$!s-$~!s-$O8g00X<S2;g00YOS2<g00ZlS2=f9Q1of4!tb$\AS2>f8Q!s{%?Q1Ff3f2f7O3S2@f6O5O3!#3F$!{7$9Q2>f7!sS&!xr%SQ1`!{+$!y}&!t%$f9O5S2BQ1vQ1aQ!s/0wf8Q1f!u-$|!zk&2CO1S2D!s?,{Q!s9%EQ1\!w4%f7Q1rO2!}9&^O2S2F!sb%GO1f0!v$-GO1Q!sB%!t@'cQ2<O1Q2?!sL'h!s7&@!sh%H!uY0<!~{+O3S2I!s7$!uZ'!u?/!t~-2Ef0!sq%J!t60{Q2JO1!sB%Q2HO3i231o!t:$3Q1W!vW63f8O5S2K!u',A!u'3If5O8O2!v8,6Q1[!v81Lf0O6Q!y[$f7Q2:O3S2Mg00^0f7!#7c'!uG%K!uG'!s/3f8Q1c!#3X%Q!#4#$4O2S2N!t[&!s@$6f5O8S2OO1S2Pf7Q!sD&{Q!s9%Q!sG'R!sl$!sD,RO1Q2L!sB%SO1Q2M!vQ-S!sC+Q2;Q2<Q2=f8!v;$O3Q2A!ux%5S2T!#8%&`!#6C&!s++!vp,Q1pQ1qf3!#4l&[Q1BQ!#4M$tO6S2U!#4;$2OO1O5Q2P!}'$O!~p&O!~p&OO1Q2Q!|n$O!|n&O!}p%V!}p&V!#3R%V!s`&V!s`&V!#3R%!s-$\Q!#3M%VO1S2W!#3M&WQ23Q2U!~s$24!s0+5!s0%3Q26!s:'1~!sb$O8S2X!tG&XO1Q!#34+!s4$!~w1X!~w&X!u/&XO1O8Q2TO3S2YeQ2Yeg00_E!vO$oQ!#8l&`2S2ZQ1nO3S2[O3g00`P!sI&2[!w;$5Q14O1!s7%O3S2\g00aiS2]Q15f0O1Q15f1O1g00bG!sW%f2O1f1!#<m$Sg00bbS2^Q1Lf3f2O2!s/%1O2O3!#Db%2_Q1SQ!sI%2f!uv$Lf2f0O2!sh$Q15f3O1!sA$3S2`!s\%Q2`!s\,4f3!s\%4f2!t#,g00cj!~@$0O3f1n20!#8o&12!s-%0i242b2!}_$4i252b1!s2$5i261n!s1$6Q!u`3Q2_pB1124!s+$5!s+$6f0!vT+!#@?$!ti&!s<%!tk$Q14Q2[O2!w+$dN!sF$mQ2^Q2^p-0f0g00djS2ag00eGQ2an011210003!u-&!s'$i271e!th$7Q1nQ2Z!~a%!s\$cQ2af0O2i281HpB2128i292Hc!s2$9!s8%!sb$9g00fBQ2\O1eO4!#3/&g00f[S2bg00gXS2cQ2OQ2UO2O1!y^$ei2:2Hm!sm$:!}G&2bQ2cg00hQf7f6f5!wQ$5Q1qf2!}@'D!}@0!st%!~M'7!zG%Q1mQ1ng00ig!s4%O2dO3f2O3Q2>f6Q29O2Q1Gf4O5O3!ut%6i2;1a!s1$;i2<1r!s1$<i2=2x!uZ%=i2>3rom!s3$>i2?3me!s3%?i2@2pc!s2$@i2A4regs!s4$Ao").
Qed.

Lemma brk_r_ok_grow_cases : forall m req r,
  let h := m_vmmaps m in
  (0 < bv_unsigned req)%Z ->
  (bv_unsigned (vm_start_brk h) <= bv_unsigned req)%Z ->
  (bv_unsigned (vm_brk h) <= bv_unsigned req)%Z ->
  brk_resolution_ok m req r <->
  (r = vm_brk h \/ (r = req /\ Mmap.brk_grow_ok m req req = true)).
Proof.
  intros m req r h Hpos Hs Hb.
  unfold brk_resolution_ok, Mmap.brk_r_ok. cbv zeta. fold h.
  assert (E0 : w_is0 req = false).
  { unfold w_is0, bv_eqb. change (bv_unsigned (Z_to_bv 64 0)) with 0%Z. apply Z.eqb_neq. lia. }
  rewrite E0. unfold min_brk.
  rewrite (proj2 (Z.ltb_ge _ _)) by lia. cbn [orb].
  rewrite (proj2 (Z.ltb_ge _ _)) by lia.
  rewrite andb_true_iff, orb_true_iff, !bv_eqb_eq. split.
  - intros [[-> | ->] Hg]; [right; auto | left; reflexivity].
  - intros [-> | [-> Hg]]; split; [right; reflexivity | | left; reflexivity | exact Hg].
    unfold Mmap.brk_grow_ok. fold h. rewrite Z.ltb_irrefl, andb_false_r. reflexivity.
Qed.

Lemma brk_model_keep : forall m req,
  brk_model req (vm_brk (m_vmmaps m)) m = m.
Proof.
  intros m req. unfold brk_model, with_brk_next. cbv zeta.
  rewrite brk_unmaps_keep. cbn [forget_vm_ranges].
  unfold brk_model_next, brk_maps_next.
  rewrite Z.ltb_irrefl, andb_false_r, brk_grants_keep, brk_unmaps_keep.
  cbn [app maps_subtract_ranges fold_left]. rewrite vmmaps_eta. apply with_vmmaps_eta.
Qed.

Lemma brk_model_grow_eq : forall m (d : Z),
  let h := m_vmmaps m in
  let b := vm_brk h in
  (0 < d)%Z -> (0 < bv_unsigned b)%Z -> (bv_unsigned b + d < 2 ^ 64)%Z ->
  (bv_unsigned b mod page_size = 0)%Z -> (d mod page_size = 0)%Z ->
  brk_model (Z_to_bv 64 (bv_unsigned b + d)) (Z_to_bv 64 (bv_unsigned b + d)) m
  = with_vmmaps (mkVmMapsFull (vm_reserved h) ((b, Z_to_bv 64 d) :: vm_maps h)
                   (vm_noaccess h) (vm_start_brk h)
                   (Z_to_bv 64 (bv_unsigned b + d)) (vm_limit h) (vm_mmap_base h) (vm_init_sp h)) m.
Proof.
  intros m d h b Hd Hb0 Hnw Hbal Hdal.
  pose proof (u64_range b) as Hbr.
  set (req := Z_to_bv 64 (bv_unsigned b + d)).
  assert (Hureq : bv_unsigned req = (bv_unsigned b + d)%Z) by (unfold req; apply u64_lit; lia).
  assert (Hlt : (bv_unsigned b < bv_unsigned req)%Z) by (rewrite Hureq; lia).
  assert (Hreq0 : req <> Z_to_bv 64 0).
  { intros E. apply (f_equal bv_unsigned) in E. rewrite Hureq in E.
    change (bv_unsigned (Z_to_bv 64 0)) with 0%Z in E. lia. }
  unfold brk_model, with_brk_next. cbv zeta. fold h. fold b.
  rewrite (brk_unmaps_grow req b) by lia. cbn [forget_vm_ranges].
  unfold brk_model_next, brk_maps_next. fold b.
  rewrite (proj2 (Z.ltb_ge (bv_unsigned req) (bv_unsigned b))) by lia. rewrite andb_false_r.
  rewrite (brk_grants_grow req req b Hreq0 Hb0 Hlt), (brk_unmaps_grow req b) by lia.
  rewrite (page_round_up_Z_aligned (bv_unsigned b)) by (first [lia | exact Hbal]).
  rewrite Hureq.
  rewrite (page_round_up_Z_aligned (bv_unsigned b + d))
    by (first [lia | rewrite Zplus_mod, Hbal, Hdal; reflexivity]).
  unfold brk_page_range. rewrite (proj2 (Z.ltb_lt (bv_unsigned b) (bv_unsigned b + d))) by lia.
  cbn [app maps_subtract_ranges fold_left].
  replace (Z_to_bv 64 (bv_unsigned b)) with b
    by (apply bv_eq; rewrite u64_lit by lia; reflexivity).
  replace (bv_unsigned b + d - bv_unsigned b)%Z with d by lia.
  reflexivity.
Qed.

Definition noaccess_model (a n : word) (m : Model) : Model :=
  with_vmmaps (mkVmMapsFull (vm_reserved (m_vmmaps m))
                 ((a, n) :: vm_maps (m_vmmaps m))
                 ((a, n) :: vm_noaccess (m_vmmaps m))
                 (vm_start_brk (m_vmmaps m)) (vm_brk (m_vmmaps m)) (vm_limit (m_vmmaps m))
                 (vm_mmap_base (m_vmmaps m)) (vm_init_sp (m_vmmaps m))) m.

Definition grant_ok_na (hint : word) (m : Model) (a : word) (n : Z) : bool :=
  linux_place_is (m_vmmaps m) (kb_thp (m_kernel m)) hint n a
  && (bv_unsigned a mod page_size =? 0)%Z && (0 <? bv_unsigned a)%Z
  && (bv_unsigned a + n <=? alloc_top (m_vmmaps m))%Z
  && region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) a (Z_to_bv 64 n)
  && hint_placement_ok_b hint (m_vmmaps m) (bv_unsigned a) n.

Definition grant_ok_na_pin (hint : word) (m : Model) (a : word) (n : Z) : bool :=
  linux_place_is (m_vmmaps m) (kb_thp (m_kernel m)) hint n a.

Lemma grant_ok_na_pin_unpack : forall hint m a n,
  (0 < n)%Z -> (n mod page_size = 0)%Z ->
  grant_ok_na_pin hint m a n = true ->
  (bv_unsigned a mod page_size = 0)%Z /\ (0 < bv_unsigned a)%Z
  /\ (bv_unsigned a + n <= alloc_top (m_vmmaps m))%Z
  /\ region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) a (Z_to_bv 64 n) = true.
Proof.
  intros hint m a n Hn Hnal H.
  exact (linux_place_is_admissible _ _ _ _ _ Hn Hnal H).
Qed.

Lemma grant_ok_na_of_pin : forall hint m a n,
  (0 < n)%Z -> (n mod page_size = 0)%Z ->
  grant_ok_na_pin hint m a n = true -> grant_ok_na hint m a n = true.
Proof.
  intros hint m a n Hn Hnal H.
  unfold grant_ok_na_pin in H.
  destruct (linux_place_is_admissible _ _ _ _ _ Hn Hnal H)
    as (Hal & Hpos & Htop & Hfree).
  unfold grant_ok_na. rewrite H, Hfree.
  rewrite (proj2 (Z.eqb_eq _ _) Hal), (proj2 (Z.ltb_lt _ _) Hpos),
    (proj2 (Z.leb_le _ _) Htop). cbn [andb].
  unfold hint_placement_ok_b. destruct (w_is0 hint) eqn:H0; [|reflexivity].
  unfold w_is0 in H0. apply bv_eqb_eq in H0. subst hint.
  exact (placement_policy_holds (m_vmmaps m) (kb_thp (m_kernel m)) a n Hn Hnal
           (proj1 (linux_place_is_iff _ _ _ _ _ Hn Hnal) H)).
Qed.

Lemma grant_ok_place_rn : forall hint m a n,
  grant_ok hint m a n = true ->
  linux_place_is (m_vmmaps m) (kb_thp (m_kernel m)) hint n a = true.
Proof.
  intros hint m a n H. unfold grant_ok in H.
  rewrite !andb_true_iff in H. tauto.
Qed.

Lemma grant_ok_na_pin_of_grant_ok : forall hint m a n,
  grant_ok hint m a n = true -> grant_ok_na_pin hint m a n = true.
Proof.
  intros hint m a n H. unfold grant_ok_na_pin.
  exact (grant_ok_place_rn _ _ _ _ H).
Qed.

Lemma grant_ok_na_pin_of_gate : forall hint m a n,
  grant_ok_na hint m a n = true -> grant_ok_na_pin hint m a n = true.
Proof.
  intros hint m a n H. unfold grant_ok_na in H. unfold grant_ok_na_pin.
  rewrite !andb_true_iff in H. tauto.
Qed.

Lemma grant_ok_na_place : forall hint m a n,
  grant_ok_na hint m a n = true ->
  linux_place_is (m_vmmaps m) (kb_thp (m_kernel m)) hint n a = true.
Proof.
  intros hint m a n H. unfold grant_ok_na in H.
  rewrite !andb_true_iff in H. tauto.
Qed.

Lemma grant_na_pin_not_errno : forall hint m a n,
  (0 < n)%Z -> (n mod page_size = 0)%Z -> grant_ok_na_pin hint m a n = true ->
  errno_ret_in mmap_errnos a = false.
Proof.
  intros hint m a n Hn Hnal Hg.
  destruct (grant_ok_na_pin_unpack _ _ _ _ Hn Hnal Hg) as (_ & _ & Htop & _).
  apply errno_ret_in_below; [reflexivity|]. alloc_top_bounds. unfold two_pow_64 in *. lia.
Qed.

(* our two names, over the grant_ok_na (Linux's placement + the old guard + the hint
   placement). grant_ok_grant_ok_na now needs the request's length facts, as grant_ok_na_of_pin does. *)
Lemma grant_ok_grant_ok_na : forall hint m a n,
  (0 < n)%Z -> (n mod page_size = 0)%Z ->
  grant_ok hint m a n = true -> grant_ok_na hint m a n = true.
Proof.
  intros hint m a n Hn Hnal H.
  apply (grant_ok_na_of_pin hint m a n Hn Hnal). exact (grant_ok_na_pin_of_grant_ok _ _ _ _ H).
Qed.

Definition mmap_noaccess_args_ok (ms : machine_state) : Prop :=
  ms_gpr ms 1 <> Z_to_bv 64 0 /\ ms_gpr ms 2 = Z_to_bv 64 0
  /\ ms_gpr ms 3 = Z_to_bv 64 34 /\ ms_gpr ms 4 = Z_to_bv 64 (-1)
  /\ ms_gpr ms 5 = Z_to_bv 64 0.

Definition mprotect_model (addr n : word) (m : Model) : Model :=
  with_vmmaps (mkVmMapsFull (vm_reserved (m_vmmaps m)) (vm_maps (m_vmmaps m))
                 (maps_subtract (vm_noaccess (m_vmmaps m)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n))
                 (vm_start_brk (m_vmmaps m)) (vm_brk (m_vmmaps m)) (vm_limit (m_vmmaps m))
                 (vm_mmap_base (m_vmmaps m)) (vm_init_sp (m_vmmaps m))) m.

Lemma check_syscall_226 : forall ms x8 eff m,
  bv_unsigned x8 = 226%Z ->
  check_syscall (sys_input segs ms x8) eff m
  = check_mprotect (ms_gpr ms 0) (ms_gpr ms 1) (ms_gpr ms 2) eff m.
Proof. intros ms x8 eff m Hno. unfold check_syscall. rewrite in_sysno_si, Hno. reflexivity. Qed.

Lemma mprotect_check : forall ms x8 model eff (addr : word) (len : Z),
  bv_unsigned x8 = 226%Z ->
  ms_gpr ms 0 = addr -> (bv_unsigned addr mod page_size = 0)%Z ->
  ms_gpr ms 1 = Z_to_bv 64 len -> (0 < len)%Z ->
  (bv_unsigned addr + page_round_up_Z len < two_pow_64)%Z ->
  ms_gpr ms 2 = Z_to_bv 64 3 ->
  let n := Z_to_bv 64 (page_round_up_Z len) in
  region_free (vdso_reserved (m_kernel model) (vdso_top (m_vmmaps model))) addr n = true ->
  map_contains (vm_noaccess (m_vmmaps model)) addr n = true ->
  map_contains (vm_maps (m_vmmaps model)) addr n = true ->
  check_syscall (sys_input segs ms x8) eff model
  = match eff with
    | mkEffectU r [] zs [] [] [] =>
        if errno_ret_in mprotect_errnos r
        then match zs with [] => CheckOk model [] | _ => CheckReject end
        else if mprotect_budget_ok model addr n && w_is0 r && listNN_eqb zs [(addr, n)]
             then CheckOk (mprotect_model addr n model) []
             else CheckReject
    | _ => CheckReject
    end.
Proof.
  intros ms x8 model eff addr len Hno H0 Hal H1 Hlen Hnw H2 n Hvd Hna Hma.
  assert (Hlen' : (len < two_pow_64)%Z).
  { pose proof (page_round_up_Z_bounds len ltac:(lia)). pose proof (u64_range addr). lia. }
  assert (Hu1 : bv_unsigned (ms_gpr ms 1) = len) by (rewrite H1; apply u64_lit; unfold two_pow_64 in Hlen'; lia).
  rewrite (check_syscall_226 ms x8 eff model Hno). unfold check_mprotect.
  rewrite H0, H2, Hu1.
  replace (mprotect_grows_conflict_b (Z_to_bv 64 3)) with false by (vm_compute; reflexivity).
  replace (mprotect_modeled_b (Z_to_bv 64 3)) with true by (vm_compute; reflexivity).
  rewrite (proj2 (Z.eqb_eq _ _) Hal). cbn [negb].
  assert (E1 : w_is0 (ms_gpr ms 1) = false).
  { unfold w_is0, bv_eqb. rewrite Hu1. change (bv_unsigned (Z_to_bv 64 0)) with 0%Z. apply Z.eqb_neq. lia. }
  rewrite E1. rewrite (proj2 (Z.leb_gt _ _)) by lia.
  cbv beta iota zeta. fold n. rewrite Hvd. cbn [negb]. rewrite Hna, Hma. cbn [andb].
  destruct eff as [r ws zs us cs ci]. destruct ws; [|reflexivity].
  destruct us; [| destruct (errno_ret_in mprotect_errnos r); reflexivity].
  destruct cs; [| destruct (errno_ret_in mprotect_errnos r); reflexivity].
  destruct ci; [| destruct (errno_ret_in mprotect_errnos r); reflexivity].
  reflexivity.
Qed.

Definition fixed_noaccess_model (addr n : word) (m : Model) : Model :=
  vm_forget_range (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n)
    (with_vmmaps (mkVmMapsFull (vm_reserved (m_vmmaps m)) (vm_maps (m_vmmaps m))
                   ((addr, n) :: maps_subtract (vm_noaccess (m_vmmaps m)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n))
                   (vm_start_brk (m_vmmaps m)) (vm_brk (m_vmmaps m)) (vm_limit (m_vmmaps m))
                 (vm_mmap_base (m_vmmaps m)) (vm_init_sp (m_vmmaps m))) m).

Definition fixed_destroyed_model (addr n : word) (m : Model) : Model :=
  vm_forget_range (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n)
    (with_vmmaps (mkVmMapsFull (vm_reserved (m_vmmaps m))
                   (maps_subtract (vm_maps (m_vmmaps m)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n))
                   (maps_subtract (vm_noaccess (m_vmmaps m)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n))
                   (vm_start_brk (m_vmmaps m)) (vm_brk (m_vmmaps m)) (vm_limit (m_vmmaps m))
                 (vm_mmap_base (m_vmmaps m)) (vm_init_sp (m_vmmaps m))) m).

Definition mmap_fixed_args_ok (ms : machine_state) : Prop :=
  ms_gpr ms 1 <> Z_to_bv 64 0 /\ ms_gpr ms 2 = Z_to_bv 64 0
  /\ ms_gpr ms 3 = Z_to_bv 64 50 /\ ms_gpr ms 4 = Z_to_bv 64 (-1)
  /\ ms_gpr ms 5 = Z_to_bv 64 0.

Lemma check_syscall_96 : forall ms x8 eff m,
  bv_unsigned x8 = 96%Z ->
  check_syscall (sys_input segs ms x8) eff m = check_set_tid_address eff m.
Proof. intros ms x8 eff m Hno. unfold check_syscall. rewrite in_sysno_si, Hno. reflexivity. Qed.

Definition tid_I : Type := { t : word | (0 < bv_unsigned t < PID_MAX_ENVELOPE)%Z }.

Lemma one_tid_ok : (0 < bv_unsigned (Z_to_bv 64 1) < PID_MAX_ENVELOPE)%Z.
Proof. unfold PID_MAX_ENVELOPE. rewrite u64_lit by lia. lia. Qed.

Lemma brk_grow_ok_aligned_intro : forall m d,
  let h := m_vmmaps m in
  let b := vm_brk h in
  (bv_unsigned b mod page_size = 0)%Z -> (d mod page_size = 0)%Z -> (0 < d)%Z ->
  (0 < bv_unsigned b)%Z ->
  (bv_unsigned b + d <= alloc_ceiling)%Z -> init_sp_ok h ->
  region_free (vm_reserved h ++ vm_maps h) b (Z_to_bv 64 (d + page_size)) = true ->
  (vm_backing_used m + d <= vm_limit h)%Z ->
  Mmap.brk_grow_ok m (Z_to_bv 64 (bv_unsigned b + d)) (Z_to_bv 64 (bv_unsigned b + d)) = true.
Proof.
  intros m d h b Hbal Hdal Hd Hb0 Hce Hisp Hrf Hlive.
  pose proof alloc_ceiling_val as Hcv. pose proof (u64_range b) as Hbr.
  pose proof (alloc_ceiling_le_alloc_top h Hisp) as Htop.
  assert (Hureq : bv_unsigned (Z_to_bv 64 (bv_unsigned b + d)) = (bv_unsigned b + d)%Z) by (apply u64_lit; lia).
  unfold Mmap.brk_grow_ok, Mmap.brk_budget_ok, Mmap.brk_grow_bytes.
  fold h. fold b. rewrite Hureq.
  rewrite (proj2 (Z.ltb_lt 0 _) Hb0), (proj2 (Z.ltb_lt (bv_unsigned b) _)) by lia. cbn [andb].
  rewrite (page_round_up_Z_aligned (bv_unsigned b)) by (first [lia | exact Hbal]).
  rewrite (page_round_up_Z_aligned (bv_unsigned b + d))
    by (first [lia | rewrite Z.add_mod, Hbal, Hdal by (unfold page_size; lia); reflexivity]).
  rewrite (proj2 (Z.ltb_lt _ _)) by lia.
  rewrite (proj2 (Z.leb_le _ _)) by lia.
  replace (Z_to_bv 64 (bv_unsigned b)) with b by (symmetry; apply Z_to_bv_u_eq'; reflexivity).
  replace (bv_unsigned b + d + page_size - bv_unsigned b)%Z with (d + page_size)%Z by lia. rewrite Hrf.
  replace (Z.max 0 (bv_unsigned b + d - bv_unsigned b))%Z with d by lia.
  rewrite (proj2 (Z.leb_le _ _) Hlive). reflexivity.
Qed.

End WithSegs.

Local Open Scope Z_scope.

Lemma u64_roundtrip : forall (x : word), Z_to_bv 64 (bv_unsigned x) = x.
Proof. intros x. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.

Lemma region_free_app : forall l1 l2 (lo n : word),
  region_free (l1 ++ l2) lo n = region_free l1 lo n && region_free l2 lo n.
Proof.
  induction l1 as [|[b s] l1 IH]; intros l2 lo n; [reflexivity|].
  cbn [region_free app]. rewrite IH, andb_assoc. reflexivity.
Qed.

Lemma region_free_In : forall l (lo n b s : word),
  region_free l lo n = true -> In (b, s) l ->
  bv_unsigned lo + bv_unsigned n <= bv_unsigned b \/ bv_unsigned b + bv_unsigned s <= bv_unsigned lo.
Proof.
  induction l as [|[b' s'] l IH]; intros lo n b s Hrf Hin; [destruct Hin|].
  apply region_free_cons in Hrf as [Hd Hrf].
  destruct Hin as [E | Hin]; [injection E as -> ->; exact Hd | exact (IH _ _ _ _ Hrf Hin)].
Qed.

Lemma region_free_intro : forall l (lo n : word),
  (forall b s, In (b, s) l ->
     bv_unsigned lo + bv_unsigned n <= bv_unsigned b \/ bv_unsigned b + bv_unsigned s <= bv_unsigned lo) ->
  region_free l lo n = true.
Proof.
  induction l as [|[b s] l IH]; intros lo n H; [reflexivity|].
  cbn [region_free]. rewrite IH by (intros b' s' Hin; apply H; right; exact Hin).
  rewrite andb_true_r. apply negb_true_iff. unfold iv_overlap. apply andb_false_iff.
  destruct (H b s (or_introl eq_refl)) as [Hl | Hr]; [right | left]; apply Z.ltb_ge; lia.
Qed.

Lemma live_bytes_app : forall l1 l2, live_bytes (l1 ++ l2) = live_bytes l1 + live_bytes l2.
Proof. induction l1 as [|[a n] l1 IH]; intros l2; [reflexivity|]. cbn [live_bytes app]. rewrite IH. lia. Qed.

Lemma iv_subtract_disjoint : forall (a sz : word) (lo hi : Z),
  0 < bv_unsigned sz -> lo <= hi ->
  (hi <= bv_unsigned a \/ bv_unsigned a + bv_unsigned sz <= lo) ->
  iv_subtract a sz lo hi = [(a, sz)].
Proof.
  intros a sz lo hi Hsz Hlh Hd. unfold iv_subtract.
  destruct Hd as [Hd | Hd].
  - rewrite (proj2 (Z.ltb_ge (bv_unsigned a) lo)) by lia.
    rewrite (proj2 (Z.ltb_lt _ _)) by lia. cbn [app].
    rewrite Z.max_l by lia. rewrite u64_roundtrip.
    replace (bv_unsigned a + bv_unsigned sz - bv_unsigned a) with (bv_unsigned sz) by lia.
    rewrite u64_roundtrip. reflexivity.
  - rewrite (proj2 (Z.ltb_lt (bv_unsigned a) lo)) by lia.
    rewrite (proj2 (Z.ltb_ge _ _)) by lia. cbn [app].
    rewrite Z.min_l by lia. rewrite u64_roundtrip. reflexivity.
Qed.

Definition cand (N : Z) (j : nat) : Z := bottomup_floor + Z.of_nat j * (2 * N).

Definition zconflict (a n : Z) (p : word * word) : Prop :=
  a < bv_unsigned (fst p) + bv_unsigned (snd p) /\ bv_unsigned (fst p) < a + n.

Definition zconflictb (a n : Z) (p : word * word) : bool :=
  (a <? bv_unsigned (fst p) + bv_unsigned (snd p)) && (bv_unsigned (fst p) <? a + n).

