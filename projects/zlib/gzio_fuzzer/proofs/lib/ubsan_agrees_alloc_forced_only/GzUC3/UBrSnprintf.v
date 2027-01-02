(* SPDX-License-Identifier: MIT *)
(** * GzUC3.UBrSnprintf — U6: snprintf's two callee contracts at the U instance, from GzC3.BrSnprintf

    [br_snprintf1_u]: [GzU.UCallees.snprintf1_cspec] (gz_open's snprintf(path, n, "%s", path)) and [br_snprintf3_u]:
    [GzU.UGzLibP.snprintf3_cspec] (gz_error's snprintf(msg, n, "%s%s%s", path, ": ", msg)), at GzUInst.UEnv's [genv]
    / [gframe], from the [U.F_snprintf_sn.snprintf_s_proof] /
    [snprintf_sss_proof] (musl's snprintf at 0x29680 on gzio's UBSan image: musl is not instrumented, so the code is
    the plain build's moved by 0x3538).  BrSnprintf's argument, line for line, at [usegs]:
    - the destination is an owned block (UEnv.g_owned_cells);
    - each string lies where [str_home] says: in an owned block, whose group's region ends 4096-aligned at or below
      lo (UEnv.g_owned_region); in rodata, below 0x30000 (the UBSan image's read-only segments); or at or above sp;
    - the format is the rodata literal the cspec names; the canary is mallocng's ([U.Drv_kit.RHEAP_ssp]);
    - after: [genv] and [gframe] come back by [UEnv.g_own_write]; the other owned blocks are kept (UMem.heap_apart).
    The stack budget: [SNP_DEPTH] (5936) at most [cstk CSnprintf]; [br_snprintf1_ucs] / [br_snprintf3_ucs] take
    GzUInst.UBudgets' [ucs] (8192), the arguments of GzUInst.UOblLib's [HSNP1] / [HSNP3]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling
  SysStep Nodes ITree Exec Decode Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.MallocU Require Import RMallocRep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Prelim PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Layout Printf_lib Drv_kit F_vfprintf F_printf_iface F_vsnprintf_sn
  F_snprintf_sn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require GzLibP GzOpenP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UCallees UGzLibP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require Import UEnv UMem UBudgets.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_ubsan.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_UBrSnprintf () := KReplay.lz_vm "#$=7I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only7GzUInst4UEnv3gcl00!t$j6Gz!t#$GzSt3GSt00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list!sF?prod00C!vdu4gptrI!v@=Z!tDl!y+04genvC!ue;3appK!vJA2K!vJA1C56Stdlib6ZArith6BinInt1Z2le!y$>Z02!ufj3GzU7UGzLibP8str_home!x0v5gaddr!u'kLib3Mem8bytes_at!v'n6UImage5usegs!s~j2Gz5GzRel8gz_!u&$!xJ@1!ylB1!ver>!ve'_bound!~>25Logic3and00!zm<3add!sC<6of_nat!|W<6length!t'=powC!tc76eq_i!u#4!}X-nat00!sa,5Lists7ListDef3mapC!#7??7Z_to_bvC4!th&!sg%4List:!u'%_!sk$!tN03Nat!v-$!s\>app!#4_jM!s9$U=R!s/%_iface5RHEAP!#70ws_!u1k6!u$%<!s,%Blocks5block!#7sv7o!t%$s!t&w5cl_LB!t$j1U6Z_drep;relro_clean!yDr;!yD&Tree8rauxv_o!w<x4cl_B!|tA;bv_unsigne!#3J<2lt!#@mF!#5qn5Frame3stk!s{o!#9Tt3Lib7Ceiling=!sD%c!s4%!zOmLayout;GLOBALS_TOP!#8t72ex!#Bhk3Lib4Step8rw_cell!#;{@3I!wknCells4cell00K!s~y2!v_:q!#FIl!~J&:!~J&Rep4RATP!#>|q7mem_inv!#9cu6gfd_ok!vH9or!vHl2Gz6GzDe!sd$en!#@W<modulo!#@7<opp!#>469in_or_!#JN4!uA,2!s^72In!sW<1K!yV;1!#7nv:genv_!#=3{6!#=3$!u{76in_ma!#?Z~8blk_!#Kem!t2<size!#FG75proj1I!#F#96Forall!#FH-!#Fg2fst!{rm!#Kr$5fp_of!wX7=!t^%_f!s,$!x}w=g_owned_align!um=snd!#4|q8ro!#N`$!}~;app_or!ukw>!uk'region!uOr5wr_atC:!s{h5GzUC3;UBrSnprintf;With!#?k%?snp!x-'part!#4X73and01!w++9micromega;ZifyClasses7rew_iffK!#OH?2!sEA!t3C9and_morph!sOB6eq_iff!sLB5mkrel!~E88iff_refl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#:r'5Arith8PeanoNa!#R'+!#;:14Znat5Nat2Z7inj_!sIA9is_nonneg!#<&;>pow_po!sN'!#>274True!#W+=:pow!t6'!uk59SatDivModCZ_mod!sP&!t?9!yZ,:comparison!tI>7!sL%eI!tF5:ZM!w>,!s\$!}/$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@!sbA2I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eK!#\6>4uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp2!#hw=!ur$!#bq<!#mM&2!tZI5!sMI1!wq<8B!v?&!sH6!z~-CZ!sT$Checker_s!#c_5!uZ-bool!#q9-!sF81!t@A=!t@0C!{><4fin!#X6<7div_mod!#9673not!#KC<mul!sC=div!sC<=mod_pos!#f}$K!#5_F2K!#7F<!#Yzn9LiaTuning9zify_done!#4gM3!#5dJ4!|1>3Pol!|yF!sp&5!sOK7!#35E7!}pE!~;F5!t8F!sJG!t9F6!#=N75False!#7uG6!ySj!#Ex4<ro_str_range!u@E7!|Z=sub!ttj1U=F_s!to&_sn9SNP_DEPTH!#O4l;GzContracts4cst!#w'k!#y0,9str_sla!#Usk1U>F_!v5&iface6arg!#hql1U:F_vf!t/%8VF_FRAME!#`xi4Spec;P!t&$Model4parg!#5mk!v9$v!yK-7!v9$ff!#OB~!#OB'=snp!|U$place!#\r9x!ucn:!vg%_lib2z!}-k!wi$6Prelim7z!#yu%!uB+!#Yt1first!#aK=to!#z|5!#OW%!#z?$_r!#xq6min!#NYA;!#R]%_re!#=T<!sn$!sC=ax!th87iff_sym!#O>Biff!#P%?!tK6!si3!u^9!#Q]'@!#~\$_!ve%_eq!uC<8max_spec!sH>in!sH%!t?'!#]M-!#|j%!x>&!sH69app_asso!sf87map_app!#`P<2!#ZRq<!$&w'!tE0!z^15skip!uE8<!u`%_!sG1!z%98or!#XR$!#;`D4!u\n6MState<!#xN&_lit".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* Byte addresses                                                            *)
(* ------------------------------------------------------------------------- *)

(** The next 8-aligned address after [e] is at most any 8-aligned bound at or above [e]. *)
Lemma snp_align_le : forall e X, e <= X -> X mod 8 = 0 -> e + (- e) mod 8 <= X.
Proof. intros e X H HX. lia. Qed.

(** [find_segment]'s answer (GzInst.GzBridgesF's, restated: this file needs none of the bridges). *)
Lemma find_segment_spec : forall segs addr n seg, find_segment segs addr n = Some seg ->
  In seg segs /\ Z.of_N (seg_base seg) <= addr /\ addr + n <= Z.of_N (seg_base seg) + Z.of_N (seg_size seg).
Proof.
  induction segs as [|s0 segs IH]; intros addr n seg H; cbn [find_segment] in H; [discriminate|].
  destruct ((Z.of_N (seg_base s0) <=? addr) && (addr + n <=? Z.of_N (seg_base s0) + Z.of_N (seg_size s0))) eqn:E.
  - injection H as <-. apply andb_true_iff in E as [E1 E2]. apply Z.leb_le in E1, E2.
    split; [left; reflexivity| split; assumption].
  - destruct (IH addr n seg H) as (Hin & H1 & H2). split; [right; exact Hin| split; assumption].
Qed.

(** Read-only bytes lie below 0x30000 (GzUInst.UBridgesF's [ro_addr_low], restated here so that this file needs
    none of the bridges). *)
Lemma ro_addr_low_u : forall a, 0 <= a < 2 ^ 64 -> ro_addr usegs (wa a) = true -> a < 0x30000.
Proof.
  intros a Ha H. unfold ro_addr in H. rewrite wa_unsigned in H by lia.
  destruct (find_segment usegs a 1) as [seg|] eqn:F; [| discriminate H].
  destruct (find_segment_spec _ _ _ _ F) as (Hin & H1 & H2).
  unfold usegs, Tgt_gzio_fuzzer_ubsan.M.loaded_segments, Tgt_gzio_fuzzer_ubsan_loaded_segments in Hin.
  cbn [In] in Hin.
  destruct Hin as [<- | [<- | [<- | [<- | []]]]];
    first [ vm_compute in H; discriminate H
          | cbv [Tgt_gzio_fuzzer_ubsan_segment_000 Tgt_gzio_fuzzer_ubsan_segment_001 seg_base seg_size
                 Z.of_N] in H1, H2; lia ].
Qed.

(** Read-only bytes lie in the image's first two segments, from 0x10000. *)
Lemma ro_addr_high : forall a, 0 <= a < 2 ^ 64 -> ro_addr usegs (wa a) = true -> 0x10000 <= a.
Proof.
  intros a Ha H. unfold ro_addr in H. rewrite wa_unsigned in H by lia.
  destruct (find_segment usegs a 1) as [seg|] eqn:F; [| discriminate H].
  destruct (find_segment_spec _ _ _ _ F) as (Hin & H1 & H2).
  unfold usegs, Tgt_gzio_fuzzer_ubsan.M.loaded_segments, Tgt_gzio_fuzzer_ubsan_loaded_segments in Hin.
  cbn [In] in Hin.
  destruct Hin as [<- | [<- | [<- | [<- | []]]]];
    first [ vm_compute in H; discriminate H
          | cbv [Tgt_gzio_fuzzer_ubsan_segment_000 Tgt_gzio_fuzzer_ubsan_segment_001 seg_base seg_size
                 Z.of_N] in H1, H2; lia ].
Qed.

(** A C string in rodata lies in [0x10000, 0x30000), its NUL too. *)
Lemma ro_str_range : forall P bs, ro_bytes usegs P (gz_bytes (bs ++ [0])) -> 0 <= P < 2 ^ 64 ->
  (zlen bs < 2 ^ 32 \/ P + zlen bs + 1 <= 2 ^ 64) ->
  0x10000 <= P /\ P + zlen bs + 1 <= 0x30000.
Proof.
  intros P bs H HP HL. unfold zlen in *.
  assert (E0 : exists b0, nth_error (gz_bytes (bs ++ [0])) 0 = Some b0).
  { unfold gz_bytes. rewrite map_app. destruct bs as [|c bs']; cbn; eexists; reflexivity. }
  destruct E0 as (b0 & E0). destruct (ro_bytes_nth usegs _ _ _ _ H E0) as [_ R0].
  pose proof (ro_addr_high (P + Z.of_nat 0) ltac:(lia) R0) as L0.
  pose proof (ro_addr_low_u (P + Z.of_nat 0) ltac:(lia) R0) as L1.
  assert (E1 : nth_error (gz_bytes (bs ++ [0])) (length bs) = Some (Z_to_bv 8 0)).
  { unfold gz_bytes. rewrite map_app, nth_error_app2 by (rewrite length_map; lia).
    rewrite length_map, Nat.sub_diag. reflexivity. }
  destruct (ro_bytes_nth usegs _ _ _ _ H E1) as [_ R1].
  apply ro_addr_low_u in R1; [lia| lia].
Qed.

(** [ro_bytes] reads through [wa], so it holds at any address with the same remainder. *)
Lemma ro_bytes_mod : forall bs a a', a mod 2 ^ 64 = a' mod 2 ^ 64 -> ro_bytes usegs a bs -> ro_bytes usegs a' bs.
Proof.
  induction bs as [|b bs IH]; intros a a' E H; cbn in *; [exact I|].
  destruct H as [[H1 H2] H3].
  assert (W : wa a = wa a') by (apply bv_eq; unfold wa; rewrite !unsigned_lit_wrap; exact E).
  split; [split; [rewrite <- W; exact H1| rewrite <- W; exact H2]|].
  apply (IH (a + 1)); [| exact H3]. rewrite Zplus_mod, E, <- Zplus_mod. reflexivity.
Qed.

(** A format literal the cspec names: at its address modulo 2^64, in rodata, readable. *)
Lemma snp_fmt : forall m Fm fmt, mem_inv usegs m -> ro_bytes usegs Fm (gz_bytes (fmt ++ [0])) -> zlen fmt < 2 ^ 32 ->
  bytes_at usegs m (Fm mod 2 ^ 64) (gz_bytes (fmt ++ [0])) /\ 0x10000 <= Fm mod 2 ^ 64
  /\ Fm mod 2 ^ 64 + zlen fmt + 1 <= 0x30000 /\ wz Fm = Z_to_bv 64 (Fm mod 2 ^ 64).
Proof.
  intros m Fm fmt MI H HL.
  assert (HA : 0 <= Fm mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
  apply (ro_bytes_mod _ Fm (Fm mod 2 ^ 64)) in H; [| rewrite Z.mod_mod by lia; reflexivity].
  destruct (ro_str_range _ _ H HA (or_introl HL)) as [R0 R1].
  split; [| split; [exact R0| split; [exact R1|]]].
  - apply ro_bytes_at; [exact MI| lia| | exact H].
    unfold gz_bytes, zlen in *. rewrite length_map, length_app. cbn [length]. lia.
  - apply bv_eq. rewrite !unsigned_lit_wrap. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(* ------------------------------------------------------------------------- *)
(* Where the blocks and the strings lie                                      *)
(* ------------------------------------------------------------------------- *)

(** Another owned block lies below lo and misses the destination block [(q, n)]. *)
Lemma snp_owned_apart : forall c s m O1 q n O2 sp tp lo b,
  genv c s m (O1 ++ (q, n) :: O2) sp tp lo -> In b (oblocks (O1 ++ O2)) ->
  blk_addr b + blk_size b <= lo /\ (gaddr q + n <= blk_addr b \/ blk_addr b + blk_size b <= gaddr q).
Proof.
  intros c s m O1 q n O2 sp tp lo b E Hb.
  assert (HbO : In b (oblocks (O1 ++ (q, n) :: O2) ++ cl_LB c)).
  { apply in_or_app; left. unfold oblocks in *. apply in_map_iff in Hb as (o & <- & Ho). apply in_map.
    apply in_app_or in Ho. apply in_or_app. destruct Ho as [Ho|Ho]; [left; exact Ho| right; right; exact Ho]. }
  destruct (genv_block c s m _ sp tp lo b E HbO) as (_ & _ & B2 & _).
  split; [exact B2|].
  pose proof (g_perm c s m _ ((q, n) :: O1 ++ O2) sp tp lo (Permutation_sym (Permutation_middle _ _ _)) E) as E'.
  pose proof (genv_RHEAP _ _ _ _ _ _ _ E') as HP'.
  exact (heap_apart (gs_p s) (oblock (q, n)) (oblocks (O1 ++ O2) ++ cl_LB c) m HP' b
           ltac:(apply in_or_app; left; exact Hb)).
Qed.

(** A string where [str_home] puts it, with the destination block [(q, n)] owned: positive, below lo (with its
    NUL word) or at or above sp, and apart from the destination's first byte. *)
Lemma snp_str_place : forall c s m O1 q n O2 sp tp lo P bs,
  genv c s m (O1 ++ (q, n) :: O2) sp tp lo -> 1 <= n ->
  str_home gaddr sp (O1 ++ O2) P bs -> bytes_at usegs m P (gz_bytes (bs ++ [0])) ->
  0 < P
  /\ (P + zlen bs + 1 + (- (P + zlen bs + 1)) mod 8 <= lo \/ bv_unsigned sp <= P)
  /\ (P + zlen bs + 1 + (- (P + zlen bs + 1)) mod 8 <= gaddr q \/ gaddr q + 1 <= P).
Proof.
  ltac2:(KReplay.run1z (kr_t_UBrSnprintf ()) [] "#+']p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001Jg002cS10g003FS11g003dS12Q!s%1g004IS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g004nQ10Q11Q!sM%;O1S1<O1pB1!tG%5PS1=g0060S1>g006PS1?g007hS1@O2S1AO1S1BQ1?Q1@Q1BQ1:!s%$@!s%$=Q1@O1g008FS1Cp,4CE__p,4RN__f;f:f9g009_S1DQ1Af8g00:<S1EQ1Ag00:\S1F!t#%f7f6O4f5O3O3f4f3f2O9g00;<S1Gg00;XS1HQ13O1f7O2g00<6Q!tt$=RS1If6Q!t-%:f7O3!sc$6g00>kg00@CS1Jf<f4g00A[S1K!sQ$@f3Q1EQ1@g00C4S1Lg00CRS1M!uE$O3S1NO3O1O4g00D2Q1Jf=f5Q!sc+4Q!sF%S1Of0O5g00EPS1PQ1GQ1Lf5O2S1QQ!u/$EkS1Rf5g00FHS1Sg00FhS1TQ1<Q1OO2O1!uD$GHS1UQ1H!xP$!xH&V!s6$!x:$WO2S1XO2!sR%eS1Yg00HAS1ZQ!sq$g00H`!wU$<g00I<S1[Q!xW%\!u#&5!u#$S1]O4O2Q1ZQ!t{+7O2S1^!s3$Rf7Q1Sf0O1O2Q!t>%i201npB0120f0!t;$@Q1]O2S1_g00Ib!tC%Q1\Q!t%$6!s~,6O2!s{&6Q1SQ1_!s|-Q1YQ!u2&@!to&6!vp%!tj18!sj+8!tg3!tb'g00JAS1`!ss%!tD%!s}%NO2O2S1ag00JX!t1-!tr%!uh/Q1a!t$-f6Q!{/4BfAf!tx%Af?!yO$AQ!zx+>f=O4f<!zx$!{X$O9Q1Pg00K7S1b!sp1g00LZS1cfBO1Q1Dg00N2S1dg00OSS1e!t1&@!t13?f>O4f=O3O3!|{$PoS1ffCO1O3fAO5!t=%RIS1gfAO1!s5%SeS1h!u>2Ag00UIS1i!sb$4!w0%g00VbS1jQ19f<O2S1kQ!sG&2!sp%WLS1l!s:&Q1UQ!zY&2g00WhS1mQ!s%,!zz&nO1S1oO1!s4%pO2S1q!st'XMS1rg00YbS1sfAf:Q1k!tY'!s3%2!tf+[9S1t!u:&O1f:!sA-\ZS1u!s8&g00^6S1v!#4I$g00^PS1wQ1sfBQ1RQ1kg00_iS1x!#6C&m!s/1!u+&yO1S1zO1S1{!u1%O1S1|O2Q1Eg00`GS1}g00a_f0O1Q1MQ1}!#31$~O4i214errv!zU$!vW+c7S20Q1:f;Q1[Q19g00cQO2S21O3!sH%e0S22Q1sfA!sZ'fGS23!y5%GQ1k!w6-!w'+yO1S24!tq&2S25O2!s$;!vM$lQ1Lf:O2S26!t2%gaS27!{g%!s%%f:g00h;S28Q1@f9!s`%!#6n$O2S29g00iQS2:g00j1S2;Q29O1!sH$5O1S2<!|y$2=f;!}g&!yb$=O2f:!sq$!t;%2=Q1If@!yn%!tJ%!s5$!t8,!sU%O2O2f0Q!|I3Q1cfD!|D$Q1dQ!|:+B!|:3Af@O4f?!|:%Q1ffE!|5$C!|5$Q1g!sk%PQ!|'4DQ1ifF!{~,!u=&?O2S2>!sB'!vp+!s5$Q!{=&Q1rQ1sfDf=Q2>!{3+!s3$!zp&Q!{-/=!s<,uf=O2S2?!s6$!{#&Q!zz%EQ1RQ2>Q!zA%~O4!ys-Q!yn%>Q!ya&Q!y\%D!sC&3fE!yW%2>Q!y5Dg!sS%!v06EQ1ifG!v04@O2S2@!sB'!v0-G!v04Ef>Q2@!v0+!s3$!v07!vF-u!s3+!v,1F!v,$@!v,??!v,2E!v,+F!v,&@!v,>!u>'Lf>O2S2A!sa$!|51>Q!|0%=O!|02BQ2:Q2;Q2BO1Q!{v'Cf?O!{v-AO2f>O!{v-CQ1IfD!{v1D!{v0>!tj'f0Q1g!v~%!wn6HQ1ifJ!wn4CO2S2D!sB'!wn-J!wn4HfAQ2D!wn+!s3$!wn7A!wn/AO2S2E!wq6I!wq$D!wq?B!wq2H!wq+I!wq&D!wqC!u|3IQ1ifK!u|4DO2S2F!sB'!u|-K!u|4IfBQ2F!u|+!s3$!u|7B!u|/!s3'!uy1J!uy$F!uy?C!uy2I!uy+J!uy&F!uy<!u<'L!tM'!zg2B!zg&AO!zg2G!zg'G!zg-HfCO!zg-EO2fBO!zg-HQ1IfH!zg1H!zg0B!tg'f0!w_5KQ1ifM!w_4GO2S2!w{$N!w_1N!w_4LfEQ2I!w_+!s3$!w_7E!w_/EO2S2J!wb6M!wb$I!wb?F!wb2L!wb+M!wb&I!wbA!u['HO2S2!uw$O!u[1O!u[4MfFQ2K!u[+!s3$!u[7!zR-u!s3+!uX1N!uX$K!uX?G!uX2M!uX+N!uX&K!uX:!u:'L!tK'!z:2F!z:&EO!z:2L!z:'L!z:-MfGO!z:-IO2fFO!z:-MQ1IfL!z:1L!z:0F!tg'f0!sn,JO2Q1ifQ!w;1R!w;4PfI!sX&KO2S2N!wE+IQ2N!wE8!z8-ufIO2S2O!wH6Q!wH$N!wH?J!wH2P!wH+Q!wH&N!wHBifS!uG4QfJ!uG&LO2S2P!uG+JQ2P!uG8J!uG/!s3'!uD1!xI$2P!uD?K!uD2Q!uD+R!uD&P!uD8!uB'L!tI'!yd2J!yd&IO!yd2Q!yd'Q!yd-Rf!|B$!xt'MO2fJO!yd-!yU$P!yd1P!yd0J!tg'f0!w&&U!w&4TfM!t/&OO2S2S!w&+MQ2S!w&8M!w&/MO2S2T!w,6U!w,$S!w,?N!w,2T!w,+U!w,&S!w,=!u3$UfN!u3&PO2S2U!u3+NQ2U!u38!{n-u!s3+!u01V!u0$U!u0?O!u02U!u0+V!u0&U!u06Q!y5+!tG&!y52N!y5&MO!y52V!y5'V!y5-WfOO!y5-QO2fNO!y5-WQ1IfT!y51T!y50NO!y5-!vn$WfP!su&RO2!vk+Q!s:&SO2S2X!vu8Q!vu/QO2S2Y!vx6Y!vx$X!vx?R!vx2X!vx+Y!vx&X!vx;GfR!tw&TO2S2Z!tw8R!tw/!s3'!tt1Z!tt$Z!tt?S!tt2Y!tt+Z!tt&Z!tt4!xl,!tE&!xl2R!xl&QO!xl2[!xl'[!xl-\fSO!xl-UO2!wy$!xl+\Q1IfX!xl1X!xl0RO!xl-GfT!sp&V!vn,!vW0!|]-u!s3+!vW1]!t6$!sl$WO2S2]!va?V!va2\!va+]!va&]!va9!te1V!te/V!te8^!te,XO2S2^!te?W!te2]!te+^!te&^!te2!xF,!tM&!xF2V!xF&UO!xF2_!xF'_!xF-`fWO!xF-YO2!wX&!xF&`Q1If\!xF1\!xF0VO!xF/!vK0!}r-u!zr'!vK2a!vK,[O2S2a!vK?Z!vK2`!vK+a!vK&a!vK7!tM$Z!tM8b!tM,\O2S2b!tM?[!tM2a!tM+b!tM&b!tM0!wp,Z!wp8Z!wp&Y!wp3c!wp'c!wp-df[!wp/]O2fZ!wp/dQ1If`!wp1`!wp0Z!wp2u!{k'!v32e!v3,_O2S2e!v3?^!v32d!v3+e!v3&e!v30g00jNS2fQ1Afd!#\n2cfbO4S2gfaO3S2hQ2gg00jlS2ig00kFS2jQ1AQ2gfdO3Q!s3'Q2hO3g00k]S2k!td$!s<%g!sJ-fa!sI$l7S2l!s8%O2O3O3O5!sm,!#^R$d!su$!sT%Q!#NK1hfgff!sN&e!u23dfcO4S2mfbO3O3S2nfaf`f_g00n0S2oQ2mO1S2pf\Q2f!#_l%2nO1S2qQ1ffhO1Q2pQ2k!t^$d!s2$q!u7&!s4$!sJ%!tf$oKS2r!tJ$dQ2oQ2nQ2mf0O6O3O5O<!z4+g00ofS2sQ2pO1S2t!{t,Lg011JS2u!sA&v!sA,RQ2tQ2vO2S2wf_!yt,w!y^$2!s%@8!#fx&O1O1S2x!s3/y!zU&uQ2t!|06Q2sQ2o!vk,efdO4O1S2zO1S2{!u1-Q2uQ!s<%|!u+0{Q2|O2S2}!~t$!u+&}Q!tG/{!tE4!#3H'!}O1`!}O&_O!}O2~!}O'~!}O,30!~g%!}O'cO2f`O!}O,30Q1Iff!}O1f!}O0`O!}O-!v,7gffO!#i'$!v#2!sJ-hfg!vQ$31O1S32!v;0sQ!s<%3Q3!u%$4fc!tn,4!vC/33!vC0!t77ifh!t7%5O1S36!t73!s<$7Q36O2S38!~n$!t7&8!t707!wR3d!wR8d!wR&c!wR239!wR&39!wR-:fe!wR/gO2fd!wR/:Q1Ifj!wR1j!wR0dO!#5{0!uu4kfj!wR3R!wv3lfk!vA%;O1S3<Q2uQ3;!u,%=fg!t],=!v00<!w?1!s|4mfl!s|%>O1S3?!s|$>!s|%@fh!s|,@!s|0?!w+1h!w+8h!w+&g!w+3A!w+'A!w+-Bfi!w+/kO2fh!w+/BQ1Ifn!w+1n!w+0h!w+2!ub4ofn!ub%CO1!u_$C!s^$j!t3+!sY5pfo!sY%DO1S3E!s\$!#gH$!v,/EO2O2g012ng013IS3FQ1>!$&p$O2S3GQ3GQ20Q1@Q2:g013jS3H!sE%f0O3!u9$6O1S3IO2Q1LO3i222i!#tj$2S3Jg014GS3K!tb$I!#8z%r!#8z2qfpO4S3LfoO3O3S3MO3S3NO3!tK$jQ3Gf0Q!sj2t!sj3sfrO4fqO3!s$%Q3Jf!~B$O!$,t$i231xpB1123!s7%!t&>s!t&3rfqO4fp!t$%S3PO3Q!s~'!sy%Q3FQ3GQ3JQ3PO!t/&g015]!s<'NO3g016?!#<01uftfsQ3MfnfmflfiO:!tC$!$/6$IfqO1!yE&qO1fpO2O4S3QQ!#;4$3G!tr'!sU&Q3H!t~&0O3O1S3!{4$3Rg017a!s@-2O4i242p!$&k$4Q3MQ3Lf=O6O6!tz$QO1!yk$v!sZ$?!s/$!t1%P!#>\%!v7+1f0O4S3S!vW&ufr!wB$!#AD%!u:$1O1fnO3!zb'!|e$m!|c/f0!{a%!t\$0O2i251p!s3$5!{D$g018>S3TQ1Jfl!$/^+k!$/^%!t%&!}0$oO2flO2S3U!~A/m!~A8mQ1S!$'p%l!$/c$!~F/!#UI&3!#UI,3Wfn!~F/pO2fmO2S3X!~I,WQ1Ifs!~I1s!~I0m!~I+h!w%?!vr+vfs!vr8o!vr2n!vr?!vm+!t@Gwft!t@8p!t@2oO2S3Y!tCC!wN,o!wN8o!wN,n!wN5Z!wN'Z!wN-[fp!wN/rO2!tZ%\!wN,[Q1Ifu!wN1u!wN0o!wN'S3]f0!v1Byfv!v18r!v12q!wK?!|W?2f0O4!t;&zfw!t;42O1fs!t;2r!t;=!w;,s!w;8s!w;,r!w;5^!w;'^!w;-_ft!w;/vO2fsO!#;',_Q1Ify!w81y!w80sO!#;',!u{74!u{-|fy!u{44O1fu!u{2t!u{7!t&65f1!t&+}fz!t&45O1fv!t&2u!t&01O!#>w/w!vw8w!vw,v!vw5`!vw'`!vw-afx!vw/zO2fw!vw/aQ1If}!vw1}!vw0w!vw-!um27f3!um'p+01@f|!up48O1fy!up2x!up04!vr+!sZ'9O1fz!sZ2y!sZ05!vJ/{!vJ8{!vJ,z!vJ5b!vJ'b!vJ&S3cO2S3df|!vM/~O2f{!vM/dQ1Ip+01B!vP0!s8&!to-{!vS/!uN';O1f|!uN2|!uN08O2g019V!vo&Fp+01C!w6,=f9O4S3ef5O5Q27!#3N&e!sR$!#T/'!s6%CO3O2Q2f!sq&G!#?\1!t,+EO4p+01DO3S3f!t9,>f:O4S3g!t5-g!sn$!t5,g!s^&!sI,!sd+?f;O4S3hp+01HO3S3i!s['h!tV6G!u6%!tV$EO3O3!vU$3i!#TO&!t#-@f<O4S3jp+01IO3S3!sH'3j!t#6H!u$%4S3l!vA&O3S3mf0O3i261HpB0126f0O1!tm+!tR&Q2iQ3kQ3mQ2i!#X4%3lQ3j!ut,j!sx&f0O3O3!sp,n20010!s#$2!s-$11000O5i273HinpB21!x$-!|K,F!u66E!w$%!v7$C!#DN$g01:4!#Cn0p+01J!v/$!uj$!sy,GQ3fO3S3n!sf$p+01Bp+01AQ2oQ3gO1f}Q!#X%-3nQ3gf0O6O<!#9C,!#9L+g01;WS3oQ1s!tA$!#B~$!}>$Gf1!#J?%3jO1S3pO1S3!#t8&!{T$3qQ2uQ!s?%rO2Q1R!se$2S3s!sM,LQ!sB%!~j'2:f!|c$2xO1S3tO!#I{$S3u!sI00Q!sA-v!sr&3!tr$C!t&+3tf1!}},s!#Kl,!#6y$O2S3!#5@'!s$%i281R!xG$8O2i294base!s6$9O2!v@8Q!v;+K!v;8!{,+Af=!#MT$!uO$y!vG0y!vG$!s?$zO2Q!v>2z!s4%!uy%!ud2DO2Q!u;3!u6'!u-%!#63'!x{$O!#665!s?$!#69'!yE$!#6<4{!#6<&{!#9`,|!w7+!#6<%p!|Y$2!t9&!wC,|!#60%H!#6B3!$0y/!s^+O!#=k+!w17M!w1ACf?!w1%}O1S3~!w10~!w1$}O1S40!w14!s9$!w1;F!w1>!tu9N!#Bd&!tu$2!tu3Df@!tu$41O1S4!#W?/42Q2uQ!s?%3O!|I$2!|I$44!t~03O!|I12!{~,!u8044p+01GO!|%-!wd,4!#]7-f!uV0!u^1Q!ya/F!ya;F!ya0E!ya445!ya&45!ya,46!to+!ya-I!y%%!$0B-46!yO&L!ya4L!ya3!$0K/!wa1P!#DJ&!wa$4!wa3FfB!wa%7O1S48!wa08!wa$!s?$!~s$R!sq$2S4:!wa09!wa24!#4a,4;!wd1:!uc&!wd,4!ug,:!wd/4!wd7!uP0Q!#Ep&!uP$5!uP3GfC!uP%<O1S4=!uP0=!uP$!s?$>!uP%5f!wx$?!uP0>!uP25!uP/!w,%u!uP'?p+01J!uP/5!uP,?!uP/!$0M>!sk-!z-5J!z-0I!z-5!#_I&4!#_I,4Bp+01!$0^-p+01M!yN%!$0d-4B!yt&P!z-4P!z-3!$0m-!wV+S!#GY&!wV$8!wV3JfF!wV%CO1S4D!wV0D!wV$!s?$E!wV%8f4O2S4F!wV0E!wV28!wV/GQ1PQ!z-%1GQ4F!u]&!wV,8!ua,F!wV/8!wV:Gf9!u:3KfG!u:%HO1S4I!u:0I!u:$!s?$!x0$Rf9f5O2S4K!u:0J!u:29!u:/L!u:$@!u:'Kp+01N!u:/9!u:,K!u:/9O!yh?!$1'7!s?$!yh0M!yh5M!yh'M!yh-Np+01!$19-p+01Q!y0%!$1?-4N!yV&T!yh4T!yh3!$1H/Gf;!w@3MfI!#jJCNfJ!wd%O!#fh$4OO1S4P!wS%<f8O2S4Q!wS0P!wS2<!wS/R!wS$G!wS'Q!u\&!wS,<O2S4S!uc'Q!wV/<!wV8!u'7OfK!u'%T!u'&TO1S4U!u'%=f9O2S4V!u'0U!u'2=!u'/W!u'$L!u''Vp+01R!u'/=!we,V!u$%2?O!yO;!$1f7!s?$!yO0Q!yO5X!yO'X!yO-Yp+01!$1t-p+01U!xo%!$1z-4Y!y=&X!yO4X!yO3!$2'0!w#6QfM!w#%Z!w#&Z!s{%Rf?f;!wa/!#qV3RfN!z2/!w7+@!w7/[!w7$R!xN+f@!y-%\!uR&!w@,@!uV,\!yB/@O!y@8!t]4SfO!t]8A!t]/]!t]$W!t],Af=O2S4^p+01V!t]/A!t],^!xw&E!xu:V!xu;V!xu0U!xu5!$2H&4!$2H,4`p+01W!xu2Y!x=%!$2Q-4`!xc&\!xu4\!xu3!$2Z2!v\4UfQ!v\8D!v\/a!v\$[!v\,Df@O2S4b!tp&!v\,D!tt,b!x;/D!x93!t7+E!t7/c!t7$]!t7,EfAO2S4dp+01Z!t7/E!t7,d!wm&J!wk8Z!wk;Z!wk0Y!wk5e!wk'e!wk-fp+01[!wk2]!w3%!$2L-4f!wY&`!wk4`!wk3!$2U-!v6+G!v6/g!v6$a!v6,HfDO2S4h!tL&!v6,H!tP,h!wG/H!wE1!w0%!sr%IfEO2S4ip+01^!sr/I!sr,i!w&&O!w$6^!w$;^!w$0]!w$5j!w$'j!w$-kp+01_!w$2a!vH%^!w$/k!vn&d!w$4d!w$3^!w$-!vk%!uq%LfHO2S4l!t1&!uq,L!t5,l!ve/L!vc/!sj%MfIO2S4mp+01b!sj/M!sj,m!v]&T!v[4b!v[;b!v[0a!v[5n!v['n!v[-op+01c!v[2e!u{%b!v[/o!vI&h!v[4h!v[3b!v[-!ui%OfK!sA%d!uf/P!t++1RfP!va%!vX,P!vV03tfQ!sU/Q!vL%!vC$Y!vA2f!vA;f!vA0e!vA5p!vA'p!vA-qp+01g!vA2i!uF%f!vA/q!v/&l!vA4l!vA3f!vA13tfS!uT/T!v:%!v',!xv$g01<lp+023p+022p+021p+020p+01!x7$np+01!yo$!z`$!|$$j!#7e/gfcO4S4rO1S4s!uO$!#`m/!#aM&!sz%mO3Q4rf_O6O=!z~+Q2sQ4sO1S4tQ2u!s1$O2S4u!t:$!u;-!uq&oO1!th$O2Q4!#qu%4u!sB,!|'2!#?[2h!$9+%4vO1S4w!t?$v!t?%x!uX$!t?420!t?%oO2Q4w!t?&x!sB,!|_4k!yD;k!yD0j!yD5y!yD'y!yD-z!wD$!yD2n!xd%k!yD/z!tb&1!yD321!yD3k!|_3!vE3j!$9D$S4{!#Bz%{!sa'm!v?53!v?$2!tY$!sm1k!$9g%4|O1S4}!te+4}!s{$|!tx%!sk'!zQ&>aS4~!vm,n!vm;n!vm0mO2S50O1S5!vs152!vs&52!vs,53!x@&S54!vv/2!u[&nO2S55O2S56!tG&53!tv&4!v|44!v|3n!t2%7!uD$?<S58!zM'!uG'S59!si%!u>,`Q50g01?cS5:g01@BS5!$8]$5<O1S5=O2S5>Q1XO2S5!#X[%!sk2RQ5!tW-S5@O!%0B&S5Ag01@aS5BQ59Q5?!sa3@f0pB0123Q5@O1S5CO2S5D!sd$g01AJS5E!s_$9Q2lp-0Q59O2Q20!s1%Q59O3eO3g01B0S5!$13'G!s~/!s4$Q1@g01BUQ1G!#kN$O1i2:1y!sJ$:!sP%S5GQ5>Q5Dg01C3S5!$6X%!s%1R!t%0!s19R!sS&2l!tE%CY!tP+D<Q3sO4O2i2;1m!sW$;!s+$0S5Ip!#5M&n!sa%!zB'5=Q5Cg01D`S5JQ1Z!t]-S!s%$!tU9Z!sl%!%5w'!u\'KQ5<Q5@Q5H!sr$Z!sx/g01EES5L!t$'SQ1Rg01EeS5MQ50Q51!s{&!{R$5:Q5;!zB,!t>'!xw,NOBO<OBQ1XQ1X!sE'X!x0$!s1%Q1XO3eS5OO<O6p+01fO4S5PQ!yM$FHS5Q!|v,!z|$RO1S5S!{9%Q1SQ5R!t8%Tg01FmS5!%/{$pO2S5V!~$%Q1VO2S5W!sZ'pO2!s?'qO2!$8l$S5X!s/'Y!sN'!s\$Zg01GUS5[g01H1S5\!t,%f1O3pB0000i2<2Ha!vy$<S5]Q5ZQ5[!si'qO2S5^!$:9,<S5_Q!tr&WO2S5`Q!tg,W!tg,X!tg,a!s/'b!t&&!tR&W!tR,!tL'c!tL1!}g$d!tL1eg01HUS5ff\!#H2%GQ1L!$Sq$!s\$3tO2S5g!s4&2:f^!s9$!t^'!$=D%5!#IX%2;O1Q!$?T$!tB%!s;'!sv,IO2S5h!sv+!sI&=!s^&!s~4fb!tf/bO2Q!t[/d!t[6f4Q2lg01IFS5ig01I!xc+O2Q5WeS5jO1Q5af7Q!s0%XQ!~00Eg01JMS5kg01K9S5lg01KeS5m!{u%LNS5n!{X$:!s%-;O1O1S5oO1S5pO1S5!xY$rQ!s\$Q!sW&!zD$s!s:1!sb&2S5t!s9';O2S5uO3S5v!#{8%M7S5wO2Q1MQ5kO1O3S5xQ1=!s3$g01McS5y!sa$!s+,g01NAS5zQ1@O1f4g01N_S5{Q1@f4O2S5|O4f4!sW'!s=$3O2S5}f4Q!s[&O4O4f1!sC&2O2S5~O4g01O=S60!%IC%1O[S61g01P?S62!s;'PjS63g01QIS64Q64g01QiS65g01RIS66Q!sQ&Q63Q!sG$Q!sB%mS67!u1%SXS68Q1!#Y<$S69g01T;S6:g01TbS6;!wo$!%=/'3!wC$6<O1S6=O2S6>!tw$UES6?O7g01UeS6@Q64O1Q61!tL7Q!tc9Q!t^$Q6>Q6:Q!tD&!t>&2S6AO4Q6?O7Q!t&`!u]$1LO2S6Bg01VGS6C!t:'zO2S6D!t5hAg01VnS6E!t&'3O2S6F!t&4!sk@BQ6CQ!s[+S6GO8!s$%g01WU!s`,5O2S6Hg01X7f0f2!}F%XiS6Ig01YIS6J!#8A$!s6%if0f2O2Q6JO3dg01ZU!v1%f1O3O4S6Ki2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x1pB012@i2A4__x!#;4$Ai2B4__x!$--$Bi2C4__x!$a_$CQ!~e0GQ3tf3O2Q1Gf4!tn$!$6+$4O2S6L!#:O$f4f3O3Q6L!#4--!s+212@!s+$A!s+$B!s+$Cf0f!#60&@O1Q1Ifx!#F8$:fBfZp+01HflO8i2D7__arith!uQ$Di2E7__sat69!s7$Ei2F!s7&7!s7$Fi2G!s7&3!s7$Gi2H!s7&4!s7$Hi2I!s7&5!s7$Ii2J!s7&6!s7$J!sp'K!s=&8!s7$K!t@'L4cstr!s4$Li2M3BB0!s3$MQ4~Q56Q57Q2kQ54Q55Q5PQ5AQ5SQ5TQ5VQ5YQ5]Q5_Q5fQ2;!#Gg'22!#Gg-21!#KV2O1S6M!$9]$6N!#8L%6M!#9J'!s?%O!#9J+!t%/4!t%03!t%5!#HX%!w}/S6PQ5`Q5bQ5cQ5eQ5ff]!#49%Q!#:$%]!#:$1_!#:$5S6R!#;`+<!#;$%S6S!#;c/<!t^$!#;X4>!#;X7S6TQ5ffc!t\&U!t\&c!t\2e!t\8Vg01[4S6W!v?08!v?07!v?:S6Xg01[US6Y!#_~&<!#_w$6ZO1S6[!s<'!t$-9!t$08!xD7\!#D~$[nS6]Q2<g01\KS6^Q6\!w]&Q2:!s3'S6_O2!$Tn&S6`g01\hS6a!sF%Q2lQ5ig01]OO2S6b!#Aq%2<O2eS6cO3S6d!#Lk'Q6_!~/%6_!#NG&6eg01^5S6fg01^QS6g!uB0:!uB09!vD<heS6iQ6hQ6Wfg!wl&jQ!vS+3t!vS&kO1S6l!#3M%hQ1RQ6]Q3tQ6^fh!x'&Q2:!s2&S6m!up/nQ6a!s@$Q!u]+3t!u]$oO3S6p!u]-m!u]&m!sz&S6qQ6fQ6gfi!t$&reS6sQ6rQ6W!z8&D!zh+t!u/-I!u/&uO1S6v!#I#&!sW$EO1!u7'IQ6^!s<-!{#%!{;,!s:'S6w!uG/xQ6a!sH0!uO-I!uO$yO3S6z!uO-w!uO&w!t2&S6{!uO%!sn&F!t8+|eS6}Q6|Q6W!uk+~Q!wB+j!wB0j!wB-!s2%S70!ty-71Q6a!s@$Q!w3$7!#Z~'LQ70!tb%70!w3'73!w3&k!sq&4eS75Q74f0Q5[Q5ZfAf0f1O2i2N1!#JS$NS76Q5ZQ5dpB1!s5$7fBQ5jO1S78Q5af3!s`&G!s`%!s['9!s[$^!s[':fH!s[&;Q5Xp-0!#:{0!s%AEQ5kg01`0S7<!#F+3!s%>qO1S7=O1S7>O1S7?O1S7@O1S7AO1S7BO1S7CO1S7DO1S7EO1S7FO2S7G!t207EO2S7H!s:1DO2S7I!s:1CO2S7J!s:1?O2S7K!s:1>O2S7L!s:1=O2S7M!uR1oO2S7Ng01`\S7O!#E^$aEQ1@Q1x!#Cz&7PQ5t!$Dw$!s$/Q7<Q5uQ5lQ!#JD&afS7Q!s1%bOS7RQ1@Q2<O2Q5uO3S7S!tI&!t6$Q7P!v~07FO1S7T!t?%UO3!sR97TO2S7VO3S7W!sH37HO3S7X!uj1BO2S7Y!ss:AO2S7Z!t:<@O2S7[O3S7\Q7N!us25!$=^%!#Ke+!#Kb&Q!#K]3!#K8/;O2f>!#K5+S7]!#KY1!x%$^!sJ/O4f2!sp6=!sp3_f5!sA&9O2S7`!#L;&!tX:<!sf3af>!sA&8O2S7bO4f3!sX07O2S7cf6!s5&:O2S7dO4O4O4Q!#M5%!#Hw;1!#Lo9c8S7e!#IRU9Q6EQ6B!#He%O6S7f!#IGI!#M_'n!z+%gQ6Eg01c\S7h!z|%d?S7i!t4'!sU%{O2O3!s3'6O2S7jO3!tK'8S7k!#KpC!s=9!u+RmQ6<!u+%lQ6EQ!u#$Q!tz3!#P/$4O1S7mO1!u//!~M$n!u/-!u+Bg01dbS7o!sB:eFS7p!sB7f@O6!#NZBQ6C!#Oo%2<O2S7q!#Mx&7rO7S7s!vo[!ycV7q!yc4t!w]Hg01ej!sh$h!s+,6F!wO-!#6A%uO3!#RT&!#aO'7vO3S7wO2S7x!x;37q!#T%,5!x3'A!z10y!#R{`BQ6:Q7u!w<+z!sua9!su$l!su+{!su`!v&&lQ7gO3S7|!#W2,4O2S7}!#Uvf7j!xe0S7~!suan!su0!uvf!uh%6<O2S80!uv'nO2S81O3S82!w9$|!u5'83!tAalQ6:Q80!su+4!yvd!#Zr&24O2S85!v7m7uQ7vO3!u#$1!u#+6!t$`80!x,$!#[/'8!#[gI!t`&w!}U$!wX$!z['S8!#[p%!s$9Q6HQ6!#V_$=!#Zr$!#Zi$!#Za$!#ZY$!#ZQ$!#ZI$i2O4__x5!s4$Oi2P4__x6!s4$Pi2Q4__x7!s4$Qi2R4__x8!s4$Ri2S4__x9!s4$Si2T5__x1!#jO$Ti2U!s5$!#\#$Ui2V!s5$!#H1$Vi2W!s5$!#\%$Wi2X!s5$!#\&$Xi2Y4__p!sa%Y!#H>P6kg01fMS89!#K'%8:!#Kb%9!#Kb'f>O2f;O2S8;!#KR'8<Q8<Q1Pf@Q1lf4!#R#&8=Q6ZQ!ss,>!#TH1f4!$lm$!#6{'8?!#N~'2<f?O2f6!#L`,8@Q1QQ4!#W[$Rf=f>O2S8A!$JE$!tt$A!#P$$8BQ8BQ1GQ8A!$@2$A!t]%CQ1GfA!s]%D!#_'%A!#ZZ%Rf=!tW/E!$>p$!s|%f=!$lY'!u-%>!%p4$!sU'f@O2fA!#X20!s+n!#`F7!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!$>z+!#]=0K!#V^/JO2O1S8F!#X}18G!#>_$8HO2S8IQ6^fs!#Ph$8JQ6^fw!s3$Q6^Q!sP+KQ2:!sK+LQ2:!sK&fsfw!#S1%Q!$,+$F!s5%1J!#bh$LQ8HQ8F!tj$f9f?fAfBfKfSfWf[f_fgfkp+01Yf|f}OM!#b|&Z!#ah$7!#aG$Z!#ah&[2z!#cG$[!#b9$!#bE,[!xQ/p+02D!v#0C!$,q38!$P>&8!$P>,8N!#V:$2ei2\3H1!tN%\i2]2H!#dX$]i2^2H!#cP$^i2_2H!#d_$_i2`2H!#d#$`i2a2H!#dD$ai2b2H!#da$bi2c2H!#d~$ci2d2H2!s2$di2e2H1!s2$ei2f2H!tF%!#hw$!sz%G!s+$H!s+$I!s+$!#e5%!s+$!#e&%!s+$!vL%L!s+$MO3!#di;6NQ!#b}16QQ6RQ6SQ6TQ6UQ6VQ6XQ6`Q6dQ6eQ!#\}%jQ6nQ6pQ6qQ!#[6%tQ6xQ6zQ6{Q!#Xo%~Q71Q72Q73Q!#WM,76Q77Q!#V|,79Q7:Q!#VXZ!#S,'Q!#Tl+!#uk&7N!#S#$8O!#Ph'!s[&!#W0'!#RL+X!#RU3LO3!#TN'!t5-!#St'U!s/'V!s/'!#Vz&!#V['!#V<'7M!#Rd,r!#UH3!#RS$!#RQ+!#RS?!#R7,7^f8!#R,8!#wQ%6Q!#PV$!#Qd17af5Q7`!#Q>,7_f7!sp/O!#Q/C!#NX\!#QLV!#wf$IO2S8P!#Jr28Q!#?7I}!#J+28P!#J++!#O9+>!#O-LQ!#MeD!#JmD!#J@Cg01fjS8R!#C\[}!u]'yO2S8SO3S8T!#Ek/!#CHA2!#B]/!#E@D!#KkD!#J1D!#HDD!#Gob>!#Jul!#Hc$!#Ew,U!u3D!#G{C8!#IGav!xP$S!uU3!y]:88!y`J!#J>&!#IG'O7O8S8V!#H`n!#HX$!#HP$!#HH$!#H@$!#H8$!#H/$!#G~$!#Gu$!#Gl$!#Gc$!#G[V!#GJ':Q!#G9+Q6u!#Fw,W!sH&5!#n['f>O2f9!#F[+Q8=Q!#F^$!$J}'8f9!&>]$!s6&:f;!%2v$!s8%!#HX$Q8BQ8CQ8DQ8BQ2AQ1GQ8EfB!#F:'B!#F:'!#@E$!sA%!$C}/f?f@!#FL/A!&/C$!tE&B!s@-?!#wp2!s+t!#Fj|8IQ8J!#rr+Q!$8,&8KQ8Lfsfw!#rz+!sB'!#Eb5P!sI-!#El/<!#El%MfSf[!#Ej&O!#Eo'p+02HON!zx$D!#BC,!#BO$!#Ec6!wk%8!$ml%2!&:m%!$GI,J!$GI12DO2O2e!se$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$!sb%!#Dbf4O4i2g2A!}7%gi2h2_!%6b$h!$E{$!%5r'101!%5s$0!#F0$Ni2i3_H!#Rg$ii2j3B4K!s3$j!s`?0126i2k3BL!~X%k!sS+1!sS;l2R!#3>$l!sREm2B!sR%m!sREn2BZ!s2$n!sREo3HI!#4e$o!sSEp3LO!sS%p!sSC!w12!sL?8!sL7123!sL19!sL=i2q1!yP%qi2r4HinO!s4$ri2s3Hn'!sf$si2t2E!%Su$t!x7C!s+$7!x]Eu2!t+&u!sR7!u:45!sLC!%>=$7Q!%UZ$m!%UZ+l!%UZ+!%T3&!sJ%n!sJ,m!%U~5qO2fnO2Q3]f0!sX&o!sX,n!sX+g01gNfpfof0Q!$R7,fpO2S8X!#7/%p!$R1%1TQ!%Rs%8Y!$BT,8ZO1S8[O2S8\!$GH$8!$gi%!sh/RQ1SQ8YO1S8^!#R%-_O!$R6'8`Q5BQ8XQ8]!sa0!$N>+8_O1S8aO2S8b!$Lc$5E!sW$X!$R%%8X!$R%'!s=$O3eO3Q!$Q|<5GQ8\Q8bQ!$QP^5Ifpfp!$NI$fpO2Q8[Q8aQ!$PfM5KQ8ZQ8_!$PN7Q!$PI0Q5MQ8YQ8^!$Ob%8^!$PD5!$P41!$Or$fhO4S8cQ8`Q!$Oj&!xW%dO1S8e!xi%!wm$d!wb%f!$9f0!$7t/Q1If|!$,7&8!$66&!s;%!$733f~!$7088hf2!$'&$8iQ5af5!s3&j!$Jp0!#S905rQ8O!#Rx'!#|^:!#PY%!#QA1}f3!#P>+f3Q5~!#zLG!#GkB!#nL&7mO2S8k!#HjI!#vG8!t<H!#he+l!#mPGF!s/&8kQ7!%[/$6:g01i4Q!#Q]'!$yu$9O3S8m!#MIK!#J}E!#kX,n!su+!uq:!uDC6F!sx$!tn,!#HwRQ!yk,GQ1Lf!$h',Lf!#@v'f1Q1Rf3!#bV,!&jk+lQ1Lf3O2S8o!s`,3!s@$f3!&jN'!{J,!#E7:f0!#`s'fyO2O1!#Cu%AO1fzf8f9fHO!#AA$D!#A/,!#AA$!#AS@!#AA%Q!~H%8eQ8f!$Xn&HQ17O1S8pO2!$Xs+8!$Z\,!sM$8!~s$!$Zg+8r!s/%!$X{/8p!$X{2!$Xx/!se,!ue$<!#3PA~!$XB2f~O!$CZ71A!$X488iQ5aQ8jQ5Xf8!$W;$8rp-0!#Mh,!#30$!#3-2~f1!~p,!#\+C!zu9!$%+94!$%+B!#tl+!}\+vO3S8s!#tz%!}>6!#Rf9!tP:5!tPJ!tV'6FO3!#vI+!|u/!|qLYi2v4__p!#s9$v!wI1Pf!|p00!|p727f!$l4$RQ1Rf2f!#iq/!|o3!|c1Y!s+$v!&&3%!|l'|!#mN$t!zR$!}g&}O2f}Q8tf<O5!|s-E!|yR!#KN-!},'27Q1lQ3Y!t=,!u?$pQ3Y!u@/S8u!uC&e!&jK%GQ2y!%lf&8u!sP$2!s%K6=O1S8v!&0O+!s$5S8!#f,%!t9'!tm0q!%aB%p!sJ%!w6+8!%g+%!#5N$!%Xh&!#Tu0r!w2,q!#nj4x!#nj&x!#nj,y!%k}$!#F,&uO2fr!xl&!uu$y!$T~%!tq,!s5$!#Uh,!sU$O!$uK'2!sx,!tb$t!uF&s!uF7!$t?&!%iv$!uF4u!uF,tO2S8zO1S8{!uL1|!uL'|!uL-}fvO2S8~!uO,xO2fuO2S90O2S91!uU'}Q1If{!uU1{!uU0u!sx$92O2!#Hf/!sr$!#xa%!tv&`Q8z!#H\,94O1S95O2S96!#H\$97!u\%!s^/RQ8{!uE-98O!#HT'99Q5BQ93Q97!sY0!#F++98O1S9:O2S9;!#HT'93Q93!#HT%93!#HT'!s=$!#HTE96Q9;!#HTbufu!#HT%uO2Q95Q9:!#HTQ94Q98!#HTKzQ8{!#HT&{!#HTKmO4S9<Q99!#HT+!xE$=O1S9>!xW%Q1SQ9=!wb%?!#<&@p!%lg%3!$mI1!%m6%!#<04D!#<0CQ!#;u6{Q1@f1O2!#GS`!$=8$yO2S9@!#FH09A!#EC+G!#9gB!tp$!~T$!$P?%!#CE$S9B!#8i-f0p+0!$GK$!#83,!#B$T4~Q91Q92Q2kQ8~Q90Q!x-%9>Q!wd3!$_z+fy!#3M+x!$ZV59C!$$,$9D!wg&9CO2Q!$_i'3c!#MB19E!xj9C!#NC&9F!xm0C!xm:E!#NI89GQ!$]k,f}Q8tO!$Z;59HQ!$]>3f~!u`,}!u`7IQ!$0%&Q6^Q9I!$]-,!s3&S9J!$0>,9KQ6a!sA%Q6cO3S9L!$Uy+9J!x`%9J!#6v&9M!$W]%!$+{,!~I&!tb$~!$\X:9NeS9OQ9N!$ZW'1G!vl+PQ!$ZA0!%g@$!$ZA2!s<$3!$ZA0!s:+S9Q!uL/R!$ZA'!sH&Q6yO3S9S!uS-Q!uS&Q!$Z2&9T!$Z2-1I!t%+UeS9VQ9U!$XV'9!$Wt/9WQ77f:!#SW$9X!$XE-?!sO1YQ7:f@!sO&Z!$$_8!$v&+!#SV0|f2!#SV,!sC2{Q1@f5O2S9[f5!#S}0!#}I+!#HAp7O6Q7r!$>SbwQ6:!#4Y%8wO2!#4P'\!#Rmfk!#w`g!$Is'!#DNFmQ1mQ!#DL@O1S9]O2S9^!$?Z09_!#KA+!#uof!#u97Pf5Q1lf2!~v'!#AJ%Rf1f!#Ed6lQ!'@A+9]!'@K+Q8?f6O2f7!#s1?!#rGB!$9U:1!$9U/1!$9U$9`!#5B2a!#3a%bO2S9c!}l&!$8m%LQ9bQ9`!ss$f;fEfXf^O:!#:9,K!#9s,[!#:3,!#:?$!$8621!$86/1!$8649d!u:&9d!#E|+9e!#8T$!#q'%!#qCj!$6s+!#;b:9DQ!#:b19FQ9GQ9HQ9KQ9LQ9MQ!#74$9PQ9RQ9SQ9TQ!#5:,9WQ77Q!#4z,9YQ7:Q!#4b:!s%,!$5T1!$5B'YO3S9f!s='\!sF4MO3S9g!$5e?!$6}&!$aL+Z!s/'[!s/'L!sp$!$5O5!tf1!tX+9g!#cp+!$a`&!tJ-Q!s+$RQ!$2y%Q5u!$bR+!t]+!$7%'L!$eD,!$6pP!%-w'Q7b!$6c-{Q!'I2$!$7'1!si'9[!$6]+c!sJ1O!$`fYQ!$5B`>O3Q6D!$55N!#9jO:!#9jJ!t;:!$[bHQ!$Zt785!$Zg2!tTC!#:cD!#HW-!#:9VD!$3gO!$8-V!$7m$9@!t1'9_!t6F!$4J+!$1l4!$1`o!$1<?!$0`'4!#Dz'f8!$P=0Q1Pf9!#gu$!#;V%!$Q643f4!#880h!$Q6-9!&?E$!sw,GQ9h!#<'%GQ2y!%}d$!tU$:Q1L!&;E$!#U?$9f:O2S9i!%Ut'9]!'K%%26!sI$!tA%f<!$1D19i!#Wc,;O2!sG$!sy%<!s@-9O!$1>^!$0rTYf0Q9c!#H|+!$0K'6^Q!#=A%!#I,+!$0L-P!s:-!#=K,9f;f<fEfFfNfOfX!#IA$B!yC$!#=XH!vR%9e!t,&!$0'31!$0'21!$0',!#=Br4O4i2w2R!$Yi$wi2x2R!#X[$x!$/SDy3Hro!sS$yf0O1Q3\!#_>+pO!#_>6p!#zJ$!zt-!%eG&9!%eG,9kfqO2S9l!sb$jQ19fsO2fpO2S9mO2S9n!vc'kQ1If!%ZM$9o!vc+fv!#_//!s^$!s'$qO2!#oz0!#YL98gQ8h!#X]3!#?30!#z'+!$N5-vO3O3S9r!#z9Q}f2Q5|!#;eF!#v@,!#7AV!#IS$!$AS4!srW8SQ6:Q!%B_iA!#[Q/!sr,G!#7GZ!#6r0o!#4w%!%?1'3O2S9sQ9s!%>vW!}`&AO1f{!z`&}O2S9tfzfHfNfVf:O!$Xt$!#\_^nQ9qQ2iQ9lQ9mf0!&IF$9oQ9p!{+g!$VG4MQ9r!$&4C!#UL+9[!#Cz$}O!$%u`!#uQ'!$if&!$N\,!yiBG!{#a0!#RH/!sr`7}Q!$uT-!srav!|g:!uC@s!tO0!#@hb!yB4GQ1R!%JA$f4O2Q9BQ1Gf6!$i{$Gf6!#?t$!#>\+!'mf+5!#71,6!#>9E!#=y=f0f{Q9tp+01@fz!};-@fHfVf:fw!#SR/!}+TO3!#;W$z3Hs!$>-$z!&Rk/102110!&Rk%!sF$6!sF=!#v2+l!#;R7l!#tN%!%kz$!#;Y,u!#;Y&u!#;Y,vfmO2Q3U!#BS'9vQ1Ifr!#>|/fr!#;?/lO!#uw%ei2{2QA!u[${i2|2Q!$q6$|i2}2Q!#a=$}!$BPAfi2~2Q!#>f$~!sRD302Q!s2$30!sR?212Ni312HqpB2131i323_H!tk$32i333LOG!s3$3!t@E43LO!z{$34!sSE54LOSP!sT$5!sTE63_H!vD$36!sSE73B6!sS%7!sSE83SP!}-$38!sSE93_H!wG$39!sSC!s+$i!sLHh!wgBfi3:2BB!wg$:!s+/i3;2H!u3%!%jL$6i3<2Hn!s8$<i3=1E!s1$=i3>2bs!s2$>i3?1!w>%?i3@2lo!s2$@i3A2t!}%$3Ai3B2!}5%3Bi3C!&Nj%3!#4G$0i3D1q!s7$Di3E2O!v/%!t8$2;i3F1!t7%Fi3G1c!s1$Go").
Qed.

(** A string's [arg_ok] (printf's %s argument) and [arg_off] (apart from the destination's first byte), from where
    the cspec puts it. *)
Lemma snp_str_arg : forall c s m O1 q n O2 sp tp lo P bs,
  genv c s m (O1 ++ (q, n) :: O2) sp tp lo -> 1 <= n -> lo <= bv_unsigned sp - F_snprintf_sn.SNP_DEPTH ->
  cstr usegs m P bs -> str_home gaddr sp (O1 ++ O2) P bs -> str_slack m P bs ->
  F_printf_iface.arg_ok (bv_unsigned sp - 80 - 304) (bv_unsigned sp - 80 - 304 - 352) 80 m lo (bv_unsigned sp)
    (bv_unsigned sp - 80 - 304 - F_vfprintf.VF_FRAME) (wz P) (PrintfModel.PA_s bs)
  /\ F_vsnprintf_sn.arg_off (gaddr q) (wz P) (PrintfModel.PA_s bs).
Proof.
  ltac2:(KReplay.run1z (kr_t_UBrSnprintf ()) [] "#&|ap%1p%2p%3p%4p%5p%6p%7p%8p'2g0000g001Jg002cS10g003FS11g003dS12Q!s%1g004IS13O1O1S14O1S15O1!s4%6O1S17O1S18g004nQ10Q11Q15O1S19O1S1:O1pB1!tA%5PS1;g0060g006PS1<g007hS1=O2S1>O1S1?Q1<Q1=Q1?Q18!s%$=!s%$;Q1=O1g008FS1@p,4CE__p,4RN__f;f:f9g009_S1AQ1>f8g00:<S1BQ1>g00:\S1C!t#%f7f6O4f5O3O3f4f3f2O9g00;<S1Dg00;XS1EQ13O1f7O2Q1Df4g01iWS1Fg00VbS1GQ17f6O2g01j4O2!s/$kUg00@CS1Hf<f4f3O4g00EPS1Ig00>kS1JQ1Hf=f5g00A[S1KQ1AQ1=f4Q1BQ1=g00C4S1Lg00CRS1M!ua$O3S1NO3O1O4g013IS1O!v&'Ig00WLS1PQ1Lf0O2S1QQ1Pf0Q1E!w{'6!wg%O2O2i201cpB0120S1Rf4O3g00<6S1SQ!wF$=RS1Tf9!ta$>f=f:O3f6f5O6g01m0S1Uf?!vS$3!tG$1nMS1VQ1F!s%$!v'$;O2S1W!tK-!yK&WhS1X!s4$!yQ&YO1S1ZO1S1[!yV'\O2!s_2Q1X!s%$4!u8&!s$&S1]O2S1^!tE$^!sZ4!s]%!t/$_!s]1`O2Q1\f@f9Q1W!sd%g01olS1aO2g00I<S1bQ17f8O2S1cg021IS1df7O1O9g022hS1eQ1Tf>O1Q1cQ!sA&3O2!{=%!s+%f0Q!xS%?f7Q!xN+6Q!x1'Q!x+&Rf7O3Q!wA$Q1Tf<!w<&@f=O3f9f8O6Q1UfBf:f9!wn$^6S1f!{d$:O1S1gQ1gQ1I!t:&Dg00EkS1hQ1hf<g00h;S1iQ1=f;O2!vw&3O1O2S1jf0O4Q!{I$iQS1kg00j1S1lQ1jO1!sO$!}h$m!v1$FHS1ng00FhS1oQ1:f0O2O1S1p!ye%15slack!yi$1!t\$!x~1?O2S1qQ!xJ%!w|$r!sC$rQ!wS'Df=Q1q!s;'aO2Q!wI%<O2S1sQ1df;O1O9Q!w?%BO1Q!s<,3O2f0!u}0FQ!ux%>Q!us%=!us3t!us&Q1kQ1lQ1tO1Q1mO2Q!uH%!sp,G!sp&?!sp&>!sp3uf1!sp0u!sp+nQ!vI%1O2O1!sz&!v51CO2S1v!v5/w!sC$w!v5+HfAQ1v!s;'!v5,@O2S1xQ1df?!v5-FO1Q!s<,!v5&!u=$I!u=&A!u=&@!u=1f3!u:0!sQ$B!sQ&A!sQ1!uU44!uU%g024HfMfLfKfJfIfHfGfFfEfDfCfBfAf@f9f;O@!u|$PQ1LfC!v1$g00gaS1y!tL$h!tI&C!tI&B!w33z!tp'z!tU&O2S1{fDO2!sf$!vs$FO2fC!s_%!s|%{Q1TfI!wI%!t3%!s5$!ut-!sU$!xf+!tl$D!s3&!tg1D!tg&C!tg3|!tg'|!tg-}fE!tg/GO2fD!tg/}Q1TfJ!tg1J!tg0D!te-!yQ1HO2S1~!yQ-20Q1FQ20!yQ+MfFQ1~!s;'!yQ,EO2S21Q1dfD!yQ-KO1Q!s<,!yQ&!v$$F!v$8G!v$&F!v$222!v$&22!v$,23fH!v$/JO2fG!v$-23Q1TfM!v$1M!v$0G!v$-!tX1H!tX&G!tX34!tX'4!tX-5fI!tX/KO2fH!tX/5Q1TfN!tX1N!tX0H!wX:LO2S26!wX/7!wC$7!wX+QfJQ26!s;'!wX,IO2S28Q1dfH!wX-OO1Q!s<,!wX&!uq1J!uq&I!uq39!uq'9!uq+fK!un/MO2fJ!zJ/!sy'K!sy&J!sy3:!sy':!sy+Q1TfQ!vI1Q!vI0KO2O2g00D2Q1HfTfL!#;N+K!#;N%S2;fDO5!vn$DQ1LfL!su'fL!#3j'Q2;!#3k&0GHS2<!t2$!#?+'2=!s6$6O1S2>O2S2?!tF&GeS2@g00HAS2A!sq%g00H`S2BQ1=Q1:!wG$9O1S2C!tf&L!tf$S2DO4O2Q2A!tg,NO2S2E!tj&NQ1nf0!ur$!t<%i221npB012!wn$oQ1=Q2DO2S2Fg00IbS2G!tA&2CQ!t+$6!t%,M!uj+MQ1nQ2F!t#-Q2@Q!u3&=!tr&M!vZ%!tm1O!sj+O!tj3!te'g00JAS2H!ss%!tD%!s}%!uR$!zE$Jg00JXS2K!t7-!tx$!uq0Q2J!t--fMQ!#HN3YfXfW!#@Y%VQ1BQ1>Q!#H?'UfTO4fSO3O3fRfQfPO9!#8Y$K7S2L!sp1g00LZS2MfYO1Q1Ag00N2S2Ng00OSS2O!t1&W!t13VfUO4fTO3O3O1g00PoS2PfZO1O3fX!z-$g00RIS2QfXO1!s5%SeS2R!u>2Xg00UIS2S!sb$4!w6'!|S$SO2S2TQ!sB&!#93&!s5%Q2<Q!zV&!#F>'!s%%!zr&U!#Ef'2VO2S2WO!#;U%XMS2Xg00YbS2YfXfQQ2T!tG'!s3%!t8%Dg00[9S2Z!u$&O1fQ!sA-\ZS2[!s8+f!#MQ$g00^PS2\Q2YfYQ1hQ2Tg00_iS2]!#GZ,[!ti,^O2Q1Bg00`GS2_g00a_f0O1Q1MQ2_O1O3S2`O4i234errv!z#$3!u?'c7S2aQ18fR!#5>$g00cQO2S2b!#JW%0e0S2cQ2YfX!sZ'fGS2d!xY%DQ2T!vd-!v[%_O1S2e!tl$2S2fO2!s$;!#7G5TO2S2g!#7G-hQ1FQ2h!#7G'YfRQ2g!s;'!#7G+!u+$iQ1dfP!#7G,WO1Q!s<,!#7G$!z|3Q2Mf[!zw$Q2NQ!zm+Y!zm3XfWO4fV!zm%Q2Pf\!zh$Z!#5p$2Q!sk%IQ!z^4[Q2Sf]!zY4!yi$j!sB'!zY-]O1Q!z&&Q2XQ2Yf[fTQ2j!yx+!s3$!y]&Q!ys/!z6+Q2[!s3+!yn&Q!yi%\!yi$jQ!yM$2`O4!y#-Q!xz%UQ!xm&Q!xh%[!sC&df\!xc&jQ!xFC2Q!sS%!v,6\Q2Sf^!v,4WO2S2k!sB'!v,-^!v,4\fUQ2k!v,+!s3$!v,7U!v,/U!v,8]!v,$k!v,?V!v,2\!v,+]!v,&k!v,>Q!{K5XO2S2l!{K/m!{6$m!{K+]fVQ2l!s;'!{K,UO2S2nQ1dfT!{K-[O1Q!s<,!{K&Q!vV$!wF7_Q2Sfa!wF4ZO2S2o!sB'!wF-a!wF4_fXQ2o!wF+!s3$!wF7X!wF/X!wF8`!wF$o!wF?Y!wF2_!wF+`!wF&o!wFB!uy4`Q2Sfb!uy4[O2S2p!sB'!uy-b!uy4`fYQ2p!uy+!s3$!uy7Y!uy/Y!uy8a!uy$p!uy?Z!uy2`!uy+a!uy&p!uy<Q!z?5\O2S2!#UA-2r!z&$!#UA+afZQ2q!s;'!z?,YO2S2sQ1dfX!z?-_O1Q!s<,!z?&!w:3bQ2Sfd!w:4^O2S2tQ2Sfe!w:1e!w:4cf\Q2t!w:+!s3$!w:7\!w:/\!w:8d!w:$t!w:?]!w:2c!w:+d!w:&t!w:A!uX'_O2S2uQ2Sff!uX1f!uX4df]Q2u!uX+!s3$!uX7]!uX/]!uX8e!uX$u!uX?^!uX2d!uX+e!uX&u!uX:Q!yj5`O2S2!#Xv-2w!yU$!#Xv+ef^Q2v!s;'!yj,!sS$xQ1df\!yj-cO1Q!s<,!#Mq%!vq'aO2Q2Sfh!vn1i!vn4gf`!sX&bO2S2y!vx+`Q2y!vx8`!vx/`!vx8h!vx$y!vx?a!vx2g!vx+h!vx&y!vx?!uD$j!uD4hfa!uD&cO2S2z!uD+aQ2z!uD8a!uD/a!uD8i!uD$z!uD?b!uD2h!uD+i!uD&z!uD8Q!y<5dO2S2{!y</|!y#$|!y<+ifbQ2{!s;'!y<,aO2S2}Q1df`!y<-gO1Q!s<,!#Xa'2Sfl!v]4kfd!tT&fO2S2~!v]+dQ2~!v]8d!v]/d!v]8l!v]$~!v]?e!v]2k!v]+l!v]&~!v]<!u0%lfe!u0&gO2S30!u0+eQ30!u08e!u0/e!u08mQ1hQ30!u0?f!u02l!u0+m!u0%30!u06Q!xe5hO2S31!xe-32Q1FQ32!xe+mffQ31!s;'!xe,eO2S33Q1dfd!xe-kO1Q!s<,!#9g%!vI$nfg!tB&iO2!vF+h!s:&jO2S34!vP8h!vP/h!vP8p!vP$4!vP?i!vP2o!vP+p!vP&4!vP;Dfi!tt&kO2S35!tt8i!tt/i!tt8q!tt$5!tt?j!tt2p!tt+q!tt&5!tt4!xD6lO2S3!#_4-37!x/$!#_4+qfjQ36!s;'!xD,iO2S38Q1dfh!xD-oO1Q!s<,!#8A&fk!t=&m!vI,!v20l!v2/l!v28tQ1!xq'nO2S39!v<?m!v<2s!v<+t!v<&9!v<9!te1m!te/m!te8u!te,oO2S3:!te?n!te2t!te+u!te&:!te2!wy6pO2S3;!wy/<!wd$<!wy+ufnQ3;!s;'!wy,mO2S3=Q1dfl!wy-sO1Q!s<,!#=<'!u~/!#J9,[!z$'!u~2x!u~,rO2S3>!u~?q!u~2w!u~+x!u~&>!u~7!tM$q!tM8y!tM,sO2S3?!tM?r!tM2x!tM+y!tM&?!tM0!wK6tO2S3@!wK/A!w6$A!wK+yfrQ3@!s;'!wK,qO2S3BQ1dfp!wK-wO1Q!s<,!wK,[!zy'!uf2|!uf,vO2S3C!uf?u!uf2{!uf+|!uf&C!uf0g01\hS3D!#tS+t!#h}%s!v,%!#tS+S3EQ1mg01?<S3F!wl&1L!v>%G!s3$!sd$nQ!#d>'!wf$Hg01?cS3Ig01@BS3JO1O2S3KO1S3LO2S3MQ2?O2S3N!tz%!sr/hQ1nQ3HO1S3O!#jY,3PO!#dX&S3Qg01@aS3RQ3GQ3N!sf0=f0i241x!vG$4Q3PO1S3SO2S3T!sf$g01AJS3U!sa$Gg00l7S3Vp-0Q3GO2Q2a!s1%Q3GO3eO3g01B0S3W!$+R&D!t0$!t'&!s4$Q1=g01BUS3XQ1Df1!#}l$i251y!sM$5!sS%S3YQ3MQ3Tg01C3S3Z!sx'!s%/h!t+0!s19h!sS&3V!tH%CY!tS+D<Q1h!tP&4O2i261m!s]$6!s+$2S3[ftft!sa%ftO2Q3LQ3Sg01D`S3\Q2A!tZ-n!s%$!tR82A!si%!#jB'!uY']Q3KQ3PQ3ZQ2A!s%&!sx'g01EES3^!t$'nQ1hg01EeS3_Q3HQ3O!s{&3OO2Q3IQ3!#wm,!t>'!x~,`OBO<OBQ2?Q2?!sE&2?!x0$!s1%Q2?O3eS3aO<O6fUO4Q!yN$FHS3b!#|d%gO2S3c!|4%1L!z7$cO1S3dO2Q!sK&=fuO2S3e!sK0eO1S3f!yb$FmS3gQ2=Q2VO2S3h!#x>$Q2=O2S3i!sZ&2VO2!s?'W!$-_&S3j!s/'k!sN'!s\$lg01GUS3mg01H1S3n!t,%f1O3pB0000i272Ha!w:$7S3oQ3lQ3m!si'WO2S3p!$/j'!sI$qQ!tr&>O2S3rQ!tg,>!tg,?!tg,s!s/'t!t&&!tR&>!tR,!tL'u!tL1!~4$v!tL1wg01HUS3x!#3x+{!#3x%z!#3x4y!$%P%!sv$3y!s1+1mO2S3z!s4'!$&B,}!ss&|!ss3!#v`%!$2n/2Q3Vg01IFS3{g01Il!w>'O2Q3ieS3|O1S3}Q3sf5Q!s3%~Q3jQ1Mg01JMS40O1Q1;Q40O1g01NAS41!$;I%1O=S42!s3'RIS43g01P?S44!s;'PjS45g01QIS46Q46g01QiS47g01RmS48!|5%SXS49!{U$LO2S4:g01VGS4;Q!s<&mO2S4<O4g01UES4=O7g01WUQ!t6&Q47O2S4>g01X7f!ui+XiS4?g01YIS4@!|6%!s6%if0f2O2Q4@O3dg01ZU!tJ%f1O3O4S4Ai284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:!yg&!tu%Bf0i2;7__arith!sG$;i2<7__sat67!s7$<i2=!s7&5!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?!sN'@!s=&6!s7$@!sv'A5cstr0!s5$Ai2B4cstr!s4$Bi2C3BB!sA%C!#<#$!yj+3E!u,&C!{~%4C!yZ&g01>aS4D!#>h2xO2S4E!#>h,4!sC$4F!#>h'}fvQ4E!s;'!$;e0!#q;%!#s,$4G!#?+'uO2S4HQ1dftO1O9S4I!#?/%{O1Q!s?,3S4Jg026;Q!$9w-2Yf~!tl%!st&vO2O2S4!#~s$:g026US4L!#Ek$B!#}V'!z'&Mf0O3O3!#NW%!$;c&uO3S4N!vI'!}2,Q4Kg027lS4O!#6%&4P!};/S4Q!}>&Q4O!$:Q%S4R!#A+%!y>$4K!s4&!$%z&4QQ4RO2S4S!#Di$!#\B&yO2S4T!sV$!sX/4S!wX&4T!wN/U!sa&hQ4U!w>1X!wA$!#y1'!wC%VO2S4W!t':4U!x=$S4X!s{,X!t;$S4Y!sZ+!sW14GO2S4Z!sW,Z!yq&[!sW&!s$1pB0121g029GS4\!wn%9fS4]!#5A/u!#5A%t!#5A7S4^O1S4_fgO3S4`g02:FS4a!w`$!x7$!y6+f0!x{%Q!xv04MQ!tI$Q!tD2v!tD&u!tD8O1S4bfhO3S4cO3S4dO3S4e!yW%!yJ7f0Q!y:3f!u7+g!y=%Q4cO2S4!#U<&Q!y61fQ4hO2S4i!y6'4Tf0!w~2iQ!xp'4W!sC7!x8&4Y!sC'!s@+!wy&4[!s@%!s$1i2D1z!wr$DQ4aQ2Ag02:dQ4_Q3!u$$jQ2AQ2aQ2Af0Q4bO3!#BW$g02;;S4k!sA%Q4jQ4_O3!#@9$g02;fS4lg02<CS4m!{z$^O2S4nQ3dO2S4oQ4nO3Q3W!#B,%!sk$O1Q1n!sh%O1!#BI$g02<`!#A6%1nf1!sI$f0O1!t9%2Af1f0O3g02==!#DT%3!#Ey/4p!ti$o!#CF92=`!#CC+!u#$>@Q4_Q4nQ3\!tg$!sT'4]!#Dh/n!s:$m!$M,%!t;'qg02>cS4rQ4^Q4^!#CJ%4^O2O<S4sQ3cQ3d!#DB&dO2OB!t;&4sO<Q!#KV-uO2S4t!y5%fu!#KV/tO2S4u!#D}&O2S4vO1S4wO2S4x!#@>$4!#h7%!sh/h!uY$uO1S4z!zh/{!#KL+4|Q3RQ4tQ4y!sa0!un,4{O1S4}O2S4~!#Er$3U!sW$tQ!#K8$4t!#K8'!s=$O3e!xV%1!#K383YQ4xQ4~Q!#J\^3[fufu!#Iz%uO2Q4wQ4}Q!#IuM3]Q4vQ4{!y=8Q!#IX0Q3_Q4uQ4z!xM'z!#IS6!#IC1!#I%$VO4S50Q4|!#HZ&:fhO2S51O1S5!#DE'nQ5!$-G$53!#I&+vO2S54O1S55!sN-!s7$6O2S57g02?PS58!#Dz2x!#5A%w!#5A0S5!$=Z&S5:!#34%!#:^&!s7$!}'%!}s%5:O2S5;Q5:O!#TW%1DQ5:Q1L!sO+5;Q1LO3!t3$!s[%!tS/y!tS&x!tS3<!tS+=O2S5>!}L%@2f0Q!$J$'lO2O1S5?!tt-f0Q5!#M0+4l!s6&S5@f0!tq/?f0!tp,@Q5?!tp'lf1!t/,!tN$AO1S5BO2!x_$hQ3kQ3oQ3qQ3rQ3tQ3uQ3wQ!#Ig,p+01!$Ld%p+01!$Lg1O1S5C!#Im-5CO2Q!#Ib6p+01C!sn,!$Ka1!#Ih7Q3}Q3sQ3~Q3jp-0!s%%!|F1BQ40g01K9S5Dg01KeS5E!#HX$`\S5F!s1%aEQ1=Q2]!wS+Gg01LNS5H!uz$I!s%-JO!za$IO1S5JO1S5KO2S5LO3S5MQ!t%$Q!s\%5JO2S5N!s:1IO2S5O!s4&3!sH$PO3O3S5QO3g01M7S5RO2!u,%Q5D!sd03IQ5K!tn%S!s?'LQ!sg%Q5RO2S5T!s`'T!si4!tl+N!s{3!#6;%5U!sr&!st&!sh7P!t8+V!sE'VQ1MQ40O1!sa%!sg&!#M\+McS5W!sf$!s+$!#Mh%f2g01N_S5XQ1=f3O2S5YO4f1!sL24Q!sG%4O2S5ZO4O4Q!#ND+O[S5[!#M/+5Q46!s%$7g01fjS5\!sB:dbS5]!sB:eFS5^!sB7f6O6Q43!sA7Q!#OB&TbS5_Q1=Q1!uG$`g01VnS5aQ!s<&2!yv+bO4Q4=O7S5cO7Q!t\9!t<@!sy&2UO2S5dg01T;S5eQ!t#+!scB`Q5aQ5d!sS&O7O7g01UeS5fQ46O1Q!vv9Q!vq9!u6;!vg:7!vgBQ5bQ!vR0!$CY&O2S5g!u%+!tDR8O6S5h!tGG4:!wc+i!t7%!v3A!sy@4:Q5e!w0,S5j!su`5g!su0!sr,cO8!s$%Q4>Q4A!#T|$!#Tp$!#Tg$i2E4__x1pB012Ei2F4__x!#C5$Fi2G4__x!#D^$Gi2H4__x!#h\$Hi2I4__p!s^%Ii2J4__p!s^%Ji2K4__p!s^%K!#7#9yQ1If4!#9p$f0f1!#:3+f3f1!#:2&f0f3!#:0%!sX%6!s>&2!s>%Q1If7!s9'!#<N+!#DQ$5O2S5kQ1Df5f6!sx+4f5O3!#8|-!s+212E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!$-x%!#:F0E!#:F+D!#;64l!#=_%m!#>U$!#?1%m!s1$f:!#<\+v!sU%nO2Q5nQ5mf:f8f9f;f=fqO;!#YF&L!#XT%!x7%L!#XT$!#Xq$!#Xf0M!sO&!xf%M!sU%i2N3z!#YO%Ni2O3H!s3&Oi2P3z!#Yz%Pi2Q3H!s3&Q!s+$!yZ%B!s+$CO4!$U~%4`O2S5og02@T!s6$_fgO3O6!#Lk%5o!#Lk$4D!#QD'vQ!#P??v!#P?25p!#VS'!#P1&PQ1L!#C}$q!#P;/5p!#P;$5r!#P;,!sN$!#q1&!sP$5r!#P>-!sF$t!sF3!#PA+!sF$u!zF&!sC%!#PD+!sC$v!#PC-S5wO2Q4aQ1g!#S}%!$XI'2CfuO4S5x!s9/Q1NO4S5yO3S5zQ1g!zk$!sa&f0!#TR8w!#Db%v!#Db2{!#TU+5|fiO3S5}O3!tV31=!#[L$!#N^'DS5~fvO4!#Uq+5}O3S60O3S61O3i2R1l!sP$RQ2@!uP,5x!s/'yQ4c!#=~$!u7&f0Q6!#gf$12RQ3V!v,65~fuO4Q4d!~-%!so%z!so$g02A6!t0&!t&%4O6!vT1AQ!#X8$NO3S62O4g02AT!w/-Q1NO5!zF%!tI+1KQ62O1!t1$Q4eO3S63eQ63!uK0!$^o'v!$^o&64!v-&5!sL$JQ2Yp+01Afxf0!#wK%Rg02B0!sB,@fwQ65!#_?%!sW-!t+,w!t++6O4!sJ-!#K_%!$_n&66!$_n$!xw,5:O1S67fjO3S68O4!#G$&!t90!tN$4O4S69!s;-!yR&!t&+!$m_%Q5}O4S6:O2!tz2!v-$66Q68O3O4!t5%g02BKS6;!t70Q5}O5Q4DQ69Q6:fo!{f%fi!vN&1H!uQ%59f0O4i2S2s!ye%Sfe!xg'}g02CgS6<!s4$!z{$O3S6=g02DE!s:-6!sw,@Q5{Q6=O4g012nS6>!t:1!u6'8Q!s{%!vR'?!#cx'!sT'BQ5<!w#-=O1S6@fkO3S6A!wc%!sN'1hQ5<!v`-AO2S6BO1S6CO2!t6'!sa&D!wb4!tj-68!t#/A!t#$9!t#-8!wa&6?O4O2S6E!t|2!uR&AQ6D!wb,Q6;!t21Q6?O5f0O4Q6E!#]Y$!$b^&!zB$x!|M&FO2S6G!#]d%1!#V[$hfz!t]'=fyO2S6HO1S6I!#3w/6J!sO'!#xi$!#^A&S6K!t=&!#Z:'xO2S6LQ2IO2S6MQ6KQ!#^`$!t=+yQ1nQ6LO1S6N!t31O!sE+2HQ6L!#Ki,6PO1S6QO2S6R!#_I&Q!sV+hQ6N!sn/SO2S6T!#Yk-2!#_8%!#{5-!s9+Q1=Q3X!#>{%1f0O3S6UO!#A/$!#_'%Q6OQ6!#zi&6OO2Q6RQ6T!#ZQbyfy!#ZQ%yO2Q6QQ6S!#ZQQ6P!sZ$!#ZQH6LQ6N!u;'N!#ZQ=!#_p$!#=p$6BQ6@!w:,CQ5>O3S6V!#c@?4p!s^$C!t;'!|C$@Q4q!}'$!#b7C4qQ4rQ5=Q5!$%H%Q5=O2O<O<f3O4Q6V!#a_/zO2S6W!#>Y$!{3%2HQ6H!yU/XO1S6YO2S6Z!#aU$6!$^\%!s^/hQ6I!y]/\!#aM+6]Q3RQ6WQ6[!sY0!u+,6\O1S6^O2S6_!#aM'6WQ6W!#aM%6W!#aM'!s=$!#aME6ZQ6_!yzczf!#`4%fzO2Q6YQ6^!yzSXQ6\!yzLHQ6I!xe'I!#aMK[O4Q6]Q3bQ5!ya$!#[x$B!$'9+:!#AX8|!#AX%{!#[{81fnO3O2S6`O!$'q,6`O1!$+;-|O2S6a!sH0aO1S6bO2Q!#b+4~!tA&}!tA8S6cO!#b%0!s7$!|L%!#aL$6cO2S6dQ6c!#`6,6c!#b%-6d!#b%=!#=y%!tS$~!#^k9Q!#`Q@!#Kp%!w-'l!#`$=G!#L`+FO!#`$P!y>'!#[m$!#[a&!#[0%!#Z~$!|k$ef1!#[?&O4S6f!#[1&!#YmBc\S6g!vM$!s+$5`Q5bO3!$&/&!~#,hO3S6iQ5a!sO,!s/&bQ6h!#{`%!#Y3$!#SJ8!{r$E!s+$F!uK&!#:p-0f1!#:g0j!s<$Q1hf!$}J,!#;|$!#Q4+!#f^+!v{$HO2O1p+01IO2!tD$;!#O4,!#OQ$!$%V%!s8-<!sJ-P!#O&$i2T5cstr1!s5$T!s+$!#O9/i2U3LF!$%a$UO4!#<;2nQ6M!#=y$eQ6GQ!$zM$x!$zM'!$~s$!#Ho,6F!$}f$G!s92!#Tv%Q5<!t#+!sc%1KQ6F!yV%O2O3S6keQ6kQ2@!vo,z!{D&y!#Lf16l!sJ$!#F:&D!#MN1!$3,%O1fm!#Ab$012DQ!#D]-CQ6l!#3O26l!#Mc+6mflO3S6n!#C;-CQ1hQ6l!u8,6n!#C;&!#D6$!s[$O4f1O3!#B-/!#K&,y!%?C&!s_$f0O6i2V1H!wK$Vi2W2HS!s2$W!s+%O4O4!#D%%4LfvO1Q60O3f0O!$/8$VQ4DQ4NQ5wfm!#B^%4bQ!%$B+!#PQ/56!vb1o!#Sm&!%$Z'!#Sq'!$Hc%!#Sn'6o!sK+S6p!$G[$!$'?&zO2S6q!#pb&!s['6p!$'>%6!$hw-6r!s`&hQ6rQ4VO2!s^96!$iA$S6s!sV,s!sn$!sV'!sS14GO2S6t!sS,t!uP$!sS%!s$,!xw$2Q4D!v;3vQ3f!v;1!%>b&S6vQ1nQ4]Q6vO1S6wO1S6xO2S6yQ1IQ!#W616uQ!sC%zfwO2S6{Q5sO2S6|!uW-zQ4UO2S6}Q5tO2S6~!sB1XO2S70Q5uO2S71!s?-ZO2S72Q5vO2S73O2S74O2S75O2S76O2Q4kQ6!sS%v!#9V&!sQ$7O2!#?DAvQ6v!#=@&!sY$8Q6xQ77!#>]Rw!sZ&!#CYE!tB%78O<O<S79!#E>-!#={-6wfhO!ub$:Q6w!#ES'1nQ7:O1S7;Q77O3S7<!#E[B7:Q7;!uZ&7;O2Q6wQ4q!$/-2!uE-!$lZ%!#=k27!#F4L6vQ7!#F4&7=!#=h+vQ7=O3eO<O<f0O4S7>Q7!$%#0wO2S7?!yi%!#Tm$2HQ54!#FF,7@O1S7AO2S7B!#FF$7!%C2$Q!s^/hQ56!{:-7D!#FF+7EQ3RQ7?Q7C!sY0!u>,7DO1S7FO2S7G!#FF'7?Q7?!#FF%7?!#FF'!s=$!#FFE7BQ7G!#FFbwfw!#FF%!vF$HQ7AQ7F!zjR7@Q7D!#FIJ54Q56!#KF&6!#FIKXO4S7IQ7E!#F9A!#[C'!$$#$!z67O1fj!{n%JO1S7K!y?%!{n$!y#&L!$%}+kO2S7MO1S7N!sN-M!sN%OQ3bQ6HO1S7P!sD&6IO2S7Q!#F`5{!th,z!th:S7RO2S7S!#Fh/7R!#Fh1!sK%TQ7R!#Fh,7R!#Fh-7T!#Fh'S7U!$%n5|!t[,{!t[5S7V!t^&WO2S7XQ!#Fv2x!#G]2!ss'~!ss7Y!ss&Z!vB&7Y!#G@=BQ!#CF-A!x2;!#GE/S7[!#HZ-f1!$Jm$7\!$$]-!zS'!#|u1O!s/'F!s+$GQ5UO3Q5PO3S7]!#}R37]!s7&!#};+!#HP'!#H1,!#x?~4O6S7^!#xBG`!#x,C!#zvCe!#wg+Q!#wg1!sbF!#|/'!#vH<pB!#I|+!s+$I!wr-yQ1If2Q6!%4''f0!{M-f1!#ti-f1f!y,/!#t>0I!%OE&!z,3F!z,0E!z,3S7_!}R+`O2f8Q7`f9O!#rR$!#Jj-!#J^$!#JjG!s+$!#Ja5!s+$UO4Q4DQ5qQ76Q!#:l$!#5M$7KQ7LQ7NQ7OQ7PQ7QQ7SQ7UQ!}T57ZQ!{v1Q!{o-!vu$!#PI2X!vk$O2!z~C!#}2B4;!z2,S7a!y@+7a!xnC!te$Q!#GW%1!x51f0!wo$fn!#O%5!w=lQ4DQ6|Q75Q4kQ6|!#E\/77O2S7b!#;i$cQ5sO2g02DfS7dQ6{Q5sQ!s<$!#DGAzQ7b!#=EaQ6uQ6!$?6%Q6uO2!#E1%79OBS7efwfwQ7HO<Q3XQ5sO1O!yYlg01[4S7f!|J0C!|J0B!#:s;gg01[U!#EE&m!}k%1S7h!s9'!sz-D!sz0C!#9E6i!$cT$[nS7j!$jR$\KS7kQ7i!#ZE'!s3+S7l!#Ux%000S7mQ3D!sA%Q3VQ3{g01]OO2Q4BeS7nO3S7o!#Dh'Q7lO2Q1PQ7!#Zu$O2S7pg01^5S7qg01^QS7r!u20E!u20D!v-<seS7tQ7sf0Q3mQ3lf5!#X;$i2X1!$bJ$XS7!$`|$v!{i$XS7vf6!#:s%wQ3sf3!s`&;!s`%!s['x!s[$p!s['yf<!s[&z!$=%<!#;\7N!#;e,UO3O3S7{!$9}8LQ7{O3S7|!$:$$7}!#;b7!$9j-5Zf2!#]0,7~f!#]T05O2S80f3!s5&6O2S81!$9c-!#<M;!#<69jQ5hO7S82Q!$6O~!$6O&9!$6OC!$6I$!$6F%2S83!$8M1!t?R:!t?C!t/%!#=^'O7O7S84!v'Z!t8@!#ao%iQ5dO3S85Q5e!ue'4O2S86!$;VH!sX%YO2!sf$!#9H'8!$8M/!tm_83O3S88Q5eQ!tb+S89Q87O7!$7_@!#@=3G!s+$Hi2Y4__x!#u0$Yi2Z4__x!$rj$Z!#@e%B012J!s+$K!}A@IQ5k!{\%:!#A8%8!#@~%3f6!$6|&9!s9'!#I_+8;!#:T+!#I\$2f3!#4/-f7O2S8<f5!#Af$6f2!#[E,!s[+3f4!s[05O2f6!sX%7f3!#HI2!$7fEY!s+$Z!#Bf$!s+$!$7r>M!#6C/LO2O1S8=!#6F68>!$dw$8?!#Ca%8>O2S8@Q1PQ8>!sJ&A!s1$GQ17p+01PO2S8Bp+01Nf?Q8!t1$Mf8f@fqO!#>q$!#?C-<i2[2z!$jh$[!s+$!#?U-[!vW,7_f8O2S8Cp+01GO!#`^+p!#hH$S8Dp!#lX&ei2\2H!#gn$\i2]2H!#g[$]!s+$V!t/-!#Due6~Q74Q4kQ6~!t|&7b!#^p$8EQ5tO2Q7dQ6}Q5tQ!s7$!#@QF7eQ4UQ4U!$Vd&UO2!#?X%t!#?XnQ7gQ7mQ7oQ7pQ!#;u,7uQ7vQ!#;L,7xQ7yQ!#;$I7}!#:_3SQ7|!#ON'!#:Y+S8F!#:\<80!$M453Q!#:E$S8G!#:HB!#:%D!#7Fx!#78%g!#7,G86!#6}/O7S8H!$GUdg02ENS8I!t0&!#sq-!#si+!&/24!s/+Z!$mc-!$mk'8JO2!sf']O2S8K!#ta+\O2S8L!#t?,S8M!#9=_!#9/%!u9%!u?'8LO3Q8KO3S8N!v}H!uj%8N!tu&4VO2O3!w82!$JeB!#:+:!#9|$!#9tV8:Q!#9>'8<!#8G&5!#8y$S8OQ1Df7Q1Ff6!#9$%8J!w8$!w,$!sJ%P!#9H24!#9h$!#9H'6O2S8Q!#o9$f7!#o8,8R!#6:%hQ8R!#o8$4!#9g;!#9m^8?Q8@Q8AQ8>p+01NQ8B!#8^2!#7a$=S8!#sI$!#8f/!s+$!#8`<8C!#qe%8D!uS/T!uS,T!uS$!#8b+!se$\!s+$!#8Vw71Q73Q4kQ!#ok'7b!#p+$8UQ5u!#8V$70Q5uQ!s7$!#8VJXQ4X!#8V&X!#8V'u!#8V~!#8Vb!#7},!#7N~!#7N+!#63D!#4=n!#3U&1`O2O3S8V!#4:NV!#4t$!#42~!#42L8OQ!#3Q'!#34$8R!#zg$8W!|X,W!#zg$!#3,uQ!~X\8T!tv&!%$R+8!%$R$!~P~!~P0kQ73!~G-ZO2S8YQ5v!~G&2Q5vQ!s7$!~GKZQ4Z!~G'Z!~G+v!~G~!~G~!~G~!~G~!~G:4G!~G%Z!~GOZQ4<!~G~!~Gf4GO2S8[!|O,[!$,[$!~G~!~GX!tv%\!tv,\!tv$!~G~!~G-!s$,!#c<%!$0-%bO1S8!%o1%!$/{48]O2S8^fwO2Q!$`%08^!$`%$!$_w08^!$_w$!$_m,8^!$_m$!$_c0e!#}/&c!$6K$Q5weO4O4i2^2LF!u'$^!%;5%4HO2S8_g02F1fuQ!%#b$52Q53Q55Q57!$A]>!#z;%!uG$LQ7V!#yC9f~!#z5+}!#gn58`!#Uy%aO2S8b!y^/!$zg1!zo'!#PG'Q!#P<1!#P77!$vY'!s6&6e!#c}-O4!$B=-!#q/b!#_M+ZO2S8c!~j'!#PQB!#bF8!#yTB!$C618c!$C6%Q5eg01i4Q!#O2'2=O2Q17O3S8!#ce-!tdA!#s?,!#zTV!v,&`!#5fG5`Q4;Q!tk-!#5YQ!#zK-D!#tj%Q1If3!|}%f1Q1hf!z6/!&@5'!#uA$!$<]&!sb$3!s=$f3!sI&!#56EI!#_%%Lp!$%b$!#^z/@!{M%e!sB$f8f:fi!$@8%;!#3w,!#41$>!s+$!#4C:!#4'/Q!%6~%Pfu!tw&eO2S8fO6O4Q4IeQ!%@U-!#3}&4fQ4gO2Q1Tf|!}@%!#P-$!s5$!#P%,0O!$>X&D!~sCxQ1lQ6JO1S8g!~o/8g!~o/7W!$Lx2!#?X-!#t~+f}Q6bO!#bD4Q!#tT'8`Q1hQ7jQ1mQ7kQ!#3E%O2Q8a!#si+Q3D!s@%Q7n!%Kw$8bQ1PQ8a!sT'7qQ7rQ!$/:&8heQ8h!#@wDQ!#<$/!$Ny7!#pV$Y!#3SD!#?a989!#>yG6!~K$!#[`3i!}j+8i!#?%T!uU1!#:J'jf2O!#i:%!|\$3!y@3!#Vh21f!$Ka/f3!#>p$!se&4!s@-1O!$+[<!#>t%f0Q1Tp+01NO1!#ht2H!|x0G!|x%j!yV78j!sV$fkO5!}24!|r%[!}2-!}>%[!uN2!}x$Q8e!t-/S8k!tc&8k!$5''!u#&G!|q0!s8&!sa,!#33%!#@'<!~lP!wH1uQ!%Pn$!%Le1S8l!t|'l!t|/f{!~l1{!~l0u!#?<$8_Q8fO6Q4JeO4i2_2Hk!tK$_Q1!%l~3wO2S8m!#Ym-nQ1FQ8n!%U<'|fuQ8m!s;'!%l~+tO2S8oQ1dfs!%l~,zO1Q!s<,3O2ei2`3_H!$k1$`i2a3LO!{+%a!%Hw$n201100001012!s/$0!#Ml$Vi2b3LOC!s3$b!sSEc4LOSP!s4$c!sTEd3_H!#68$d!sSEe3B6!sS%e!sSEf3SPB!s3$f!sSEg3_H!$kk$g!sSEh3_H!s3%h!sSEi2_!#K1$i!sR?!$Th$j2B!z^%j!s+/i2k2HD!sj$ki2l2HW!s2$l!sv'10!tJ;m2H!wO%m!tJBXi2n2HK!sR$!&X,$W!sX+!t+:!s+$S!s~7124!tR-o2H!uv%oi2p2H!#6>$pi2q2H!wd%q!t8Ci2r3Hlo!s3$ri2s2H!tq%si2t1!#7<$ti2u2bs!s2$ui2v1!um%vi2w2!s`&wi2x2tp!s2$xi2y2s!s2%yi2z!#=S&!%S~$2i2{1q!s1${i2|2!$qt%|!s+$6i2}1!t7%}!s+$0o").
Qed.

(* ------------------------------------------------------------------------- *)
(* After snprintf                                                            *)
(* ------------------------------------------------------------------------- *)

(** The first [k + 1] bytes of a cell list [CB k bs; C1 b; ...] as an array. *)
Lemma snp_u8arr_head : forall m A k bs b rest, rw_cells usegs m A (CB k bs :: C1 b :: rest) -> length bs = k ->
  u8arr usegs m A (bs ++ [b]).
Proof.
  intros m A k bs b rest [[W B] (WA0 & WA1 & WR)] HL. cbn [cells_bytes cbytes app] in B.
  cbn [cells_size csize] in WA1, WR.
  replace (bs ++ b :: cells_bytes rest) with ((bs ++ [b]) ++ cells_bytes rest) in B
    by (rewrite <- app_assoc; reflexivity).
  apply (proj1 (bytes_at_app _ _ _ _ _)) in B. destruct B as [B _].
  split; [exact B|]. rewrite length_app. cbn [length].
  split; [lia|]. split; [lia|]. intros i Hi. apply WR. lia.
Qed.

(** vsnprintf's post, at the instance: [genv] and [gframe] again, the other owned blocks kept, the count in a0 and
    the text with its NUL at the destination. *)
Lemma snp_gz_post : forall c s m O1 q n O2 sp tp lo ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F jd out r ms',
  genv c s m (O1 ++ (q, n) :: O2) sp tp lo -> Prelim.zlength out + 1 <= n -> r = Prelim.zlength out ->
  F_vsnprintf_sn.vsnprintf_sn_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F out r (gaddr q) n jd lo
    rr_guard m ms' ->
  gz_post usegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] (fp_of gaddr (O1 ++ O2))
    (fun _ => O1 ++ (q, n) :: O2)
    (fun r' _ m' a0' => a0' = wz r' /\ u8arr usegs m' (gaddr q) (gz_bytes (out ++ [0]))) r s ms'.
Proof.
  intros c s m O1 q n O2 sp tp lo ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F jd out r ms' E HN Er POST.
  destruct POST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & Ft & fc' & m' & -> & MU & WM
                    & MI' & FRM' & _ & _ & DST & _).
  assert (HinQ : In (gaddr q, gaddr q + n) (fp_of gaddr (O1 ++ (q, n) :: O2))).
  { assert (Hq : In (q, n) (O1 ++ (q, n) :: O2)) by (apply in_or_app; right; left; reflexivity).
    exact (in_map (fun pn => (gaddr (fst pn), gaddr (fst pn) + snd pn)) _ _ Hq). }
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of gaddr (O1 ++ (q, n) :: O2)) m m').
  { eapply munch_weaken; [| exact MU]. intros x [H1 H2]. cbn [outside]. split; [exact H1|].
    split; [exact (outside_mem _ _ _ _ HinQ H2)| exact I]. }
  destruct (g_own_write c s m m' _ sp tp lo E MU' WM MI') as [E' FR'].
  do 18 eexists. split; [reflexivity|]. split; [exact FRM'|]. split; [exact E'|]. split; [exact FR'|].
  split.
  - apply (munch_keeps usegs _ _ m m' MU WM). intros x Hx.
    destruct (not_outside_in _ _ Hx) as (l & h & Hlh & Hx').
    destruct (fp_of_oblocks _ _ Hlh) as (b & Hb & Eb). injection Eb as -> ->.
    destruct (snp_owned_apart c s m O1 q n O2 sp tp lo b E Hb) as (B1 & B2).
    cbn [outside]. split; [lia| split; [lia| exact I]].
  - split; [rewrite Er; reflexivity|].
    unfold Prelim.zlength in HN. rewrite Z.min_r in DST by (unfold Prelim.zlength; lia).
    unfold Prelim.zlength in DST. rewrite Nat2Z.id in DST.
    rewrite firstn_all2 in DST by (unfold Printf_lib.zb; rewrite length_map; lia).
    replace (gz_bytes (out ++ [0])) with (Printf_lib.zb out ++ [Z_to_bv 8 0])
      by (unfold gz_bytes, Printf_lib.zb; rewrite map_app; reflexivity).
    eapply snp_u8arr_head; [exact DST|]. unfold Printf_lib.zb. rewrite length_map. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The two contracts                                                         *)
(* ------------------------------------------------------------------------- *)

Variable cstk : gz_callee -> Z.
Hypothesis CSTK_SNP : F_snprintf_sn.SNP_DEPTH <= cstk CSnprintf.

Lemma br_snprintf1_u : snprintf1_cspec cstk gaddr genv gframe.
Proof.
  intros O1 O2 q n Fm P1 bs1 HL HN Hn31 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
    s10 s11 t3 t4 t5 t6 F fc m c s lo Henv (-> & -> & Hq0 & Hq1 & HFm & -> & HC & HH & HS & ->) Hlo Hsp Hfc.
  apply implM_ret. change (gzio_callee_pc_u CSnprintf) with 0x2a188.
  assert (Hn1 : 1 <= n) by (unfold zlen in HN; lia).
  pose proof Henv as (HP & _ & _ & SPB & B62 & ST & LOSP & LOC & LOG & _ & _ & MI & _).
  assert (Hin : In (q, n) (O1 ++ (q, n) :: O2)) by (apply in_or_app; right; left; reflexivity).
  destruct (g_owned_cells c s m _ sp tp lo q n Henv Hin) as (jd & DSTc).
  destruct (genv_block c s m _ sp tp lo (oblock (q, n)) Henv ltac:(apply in_or_app; left; apply in_map; exact Hin))
    as (Q0 & Q1 & Q2 & Q3).
  change (blk_addr (oblock (q, n))) with (gaddr q) in Q0, Q2, Q3. change (blk_size (oblock (q, n))) with n in Q1, Q2, Q3.
  unfold Layout.GLOBALS_TOP in Q3.
  destruct (snp_fmt m Fm GzOpenP.fmt_s MI HFm ltac:(unfold zlen; cbn; lia)) as (FB & FA0 & FA1 & EFm).
  destruct (snp_str_arg c s m O1 q n O2 sp tp lo P1 bs1 Henv ltac:(lia) ltac:(lia) HC HH HS) as [ARG AOFF].
  pose proof (Drv_kit.RHEAP_ssp _ _ _ HP) as SSP.
  pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq.
  unfold Layout.GLOBALS_TOP in LOG.
  eapply evt_mono.
  { pose proof (F_snprintf_sn.snprintf_s_proof PrintfModel.FPP_none ra sp gp tp t0 t1 t2 s0 s1 (wz (gaddr q)) (wz n)
                  (wz Fm) (wz P1) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m (gaddr q) n
                  (Fm mod 2 ^ 64) jd bs1 lo rr_guard) as SNP.
    cbv zeta in SNP. apply SNP; clear SNP.
    - reflexivity.
    - reflexivity.
    - exact EFm.
    - exact DSTc.
    - lia.
    - unfold Layout.GLOBALS_TOP. lia.
    - lia.
    - change (Printf_lib.zb F_snprintf_sn.snp_fmt_s) with (gz_bytes (GzOpenP.fmt_s ++ [0])). exact FB.
    - exact ARG.
    - exact AOFF.
    - unfold Prelim.zlength, F_printf_iface.SN_CAP. unfold zlen in HL. lia.
    - exact ST.
    - lia.
    - unfold Layout.GLOBALS_TOP. lia.
    - lia.
    - exact SSP.
    - exact MI.
    - exact Hfc.
    - lia.
    - unfold Layout.STATIC_SPLIT. change (zlen GzOpenP.fmt_s) with 2 in FA1. lia. }
  intros ms' POST.
  exact (snp_gz_post c s m O1 q n O2 sp tp lo ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F jd bs1 (zlen bs1) ms'
           Henv HN eq_refl POST).
Qed.

Lemma br_snprintf3_u : snprintf3_cspec cstk gaddr genv gframe.
Proof.
  intros O1 O2 q n Fm P1 P2 P3 bs1 bs2 bs3 HL HN Hn31 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Henv
    (-> & -> & Hq0 & Hq1 & HFm & -> & HC1 & HH1 & HS1 & -> & HC2 & HH2 & HS2 & -> & HC3 & HH3 & HS3 & ->) Hlo Hsp Hfc.
  apply implM_ret. change (gzio_callee_pc_u CSnprintf) with 0x2a188.
  pose proof Henv as (HP & _ & _ & SPB & B62 & ST & LOSP & LOC & LOG & _ & _ & MI & _).
  assert (Hin : In (q, n) (O1 ++ (q, n) :: O2)) by (apply in_or_app; right; left; reflexivity).
  destruct (g_owned_cells c s m _ sp tp lo q n Henv Hin) as (jd & DSTc).
  destruct (genv_block c s m _ sp tp lo (oblock (q, n)) Henv ltac:(apply in_or_app; left; apply in_map; exact Hin))
    as (Q0 & Q1 & Q2 & Q3).
  change (blk_addr (oblock (q, n))) with (gaddr q) in Q0, Q2, Q3. change (blk_size (oblock (q, n))) with n in Q1, Q2, Q3.
  unfold Layout.GLOBALS_TOP in Q3.
  destruct (snp_fmt m Fm GzLibP.fmt_sss MI HFm ltac:(unfold zlen; cbn; lia)) as (FB & FA0 & FA1 & EFm).
  assert (Hn1 : 1 <= n) by (unfold zlen in *; lia).
  assert (Hlo' : lo <= bv_unsigned sp - F_snprintf_sn.SNP_DEPTH) by lia.
  destruct (snp_str_arg c s m O1 q n O2 sp tp lo P1 bs1 Henv Hn1 Hlo' HC1 HH1 HS1) as [ARG1 AOFF1].
  destruct (snp_str_arg c s m O1 q n O2 sp tp lo P2 bs2 Henv Hn1 Hlo' HC2 HH2 HS2) as [ARG2 AOFF2].
  destruct (snp_str_arg c s m O1 q n O2 sp tp lo P3 bs3 Henv Hn1 Hlo' HC3 HH3 HS3) as [ARG3 AOFF3].
  pose proof (Drv_kit.RHEAP_ssp _ _ _ HP) as SSP.
  pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq.
  unfold Layout.GLOBALS_TOP in LOG.
  eapply evt_mono.
  { pose proof (F_snprintf_sn.snprintf_sss_proof PrintfModel.FPP_none ra sp gp tp t0 t1 t2 s0 s1 (wz (gaddr q))
                  (wz n) (wz Fm) (wz P1) (wz P2) (wz P3) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                  (gaddr q) n (Fm mod 2 ^ 64) jd bs1 bs2 bs3 lo rr_guard) as SNP.
    cbv zeta in SNP. apply SNP; clear SNP.
    - reflexivity.
    - reflexivity.
    - exact EFm.
    - exact DSTc.
    - lia.
    - unfold Layout.GLOBALS_TOP. lia.
    - lia.
    - change (Printf_lib.zb F_snprintf_sn.snp_fmt_sss) with (gz_bytes (GzLibP.fmt_sss ++ [0])). exact FB.
    - exact ARG1.
    - exact AOFF1.
    - exact ARG2.
    - exact AOFF2.
    - exact ARG3.
    - exact AOFF3.
    - unfold Prelim.zlength, F_printf_iface.SN_CAP. unfold zlen in HL. lia.
    - exact ST.
    - lia.
    - unfold Layout.GLOBALS_TOP. lia.
    - lia.
    - exact SSP.
    - exact MI.
    - exact Hfc.
    - lia.
    - unfold Layout.STATIC_SPLIT. change (zlen GzLibP.fmt_sss) with 6 in FA1. lia. }
  intros ms' POST.
  replace (bs1 ++ bs2 ++ bs3 ++ [0]) with ((bs1 ++ bs2 ++ bs3) ++ [0]) by (rewrite <- !app_assoc; reflexivity).
  refine (snp_gz_post c s m O1 q n O2 sp tp lo ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F jd (bs1 ++ bs2 ++ bs3)
            (zlen bs1 + zlen bs2 + zlen bs3) ms' Henv _ _ POST).
  - unfold Prelim.zlength, zlen in *. rewrite !length_app. lia.
  - unfold Prelim.zlength, zlen. rewrite !length_app. lia.
Qed.

End WithCeiling.

(** At GzUInst.UBudgets' [ucs]: GzUInst.UOblLib's [HSNP1] / [HSNP3]. *)
Section AtUcs.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Lemma br_snprintf1_ucs : snprintf1_cspec ucs gaddr genv gframe.
Proof. apply (br_snprintf1_u ucs). apply Z.leb_le. vm_compute. reflexivity. Qed.

Lemma br_snprintf3_ucs : snprintf3_cspec ucs gaddr genv gframe.
Proof. apply (br_snprintf3_u ucs). apply Z.leb_le. vm_compute. reflexivity. Qed.

End AtUcs.
