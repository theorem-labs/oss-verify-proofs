(* SPDX-License-Identifier: MIT *)
(** * GzUC3.UBrSnprintf — U6: snprintf's two callee contracts at the U instance, from projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzC3/BrSnprintf.v

    [br_snprintf1_u]: [GzU.UCallees.snprintf1_cspec] (gz_open's snprintf(path, n, "%s", path)) and [br_snprintf3_u]:
    [GzU.UGzLibP.snprintf3_cspec] (gz_error's snprintf(msg, n, "%s%s%s", path, ": ", msg)), at GzUInst.UEnv's [genv]
    / [gframe], from the [U.F_snprintf_sn.snprintf_s_proof] /
    [snprintf_sss_proof] (musl's snprintf at 0x29680 on gzio's UBSan image: musl is not instrumented, so the code is
    the plain build's moved by 0x3538).  projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzC3/BrSnprintf's argument, line for line, at [usegs]:
    - the destination is an owned block (UEnv.g_owned_cells);
    - each string lies where [str_home] says: in an owned block, whose group's region ends 4096-aligned at or below
      lo (UEnv.g_owned_region); in rodata, below 0x30000 (the UBSan image's read-only segments); or at or above sp;
    - the format is the rodata literal the cspec names; the canary is mallocng's ([U.Drv_kit.RHEAP_ssp]);
    - after: [genv] and [gframe] come back by [UEnv.g_own_write]; the other owned blocks are kept (UMem.heap_apart).
    The stack budget: [SNP_DEPTH] (5936) at most [cstk CSnprintf]; [br_snprintf1_ucs] / [br_snprintf3_ucs] take
    GzUInst.UBudgets' [ucs] (8192), the arguments of GzUInst.UOblLib's [HSNP1] / [HSNP3]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling
  SysStep Nodes ITree Exec Decode Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Prelim PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U Require Layout Printf_lib Drv_kit F_vfprintf F_printf_iface F_vsnprintf_sn
  F_snprintf_sn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzLibP GzOpenP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UCallees UGzLibP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUInst Require Import UEnv UMem UBudgets.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_gzio_fuzzer_ubsan.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_UBrSnprintf () := KReplay.lz_vm "##~SI99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit7GzUInst4UEnv3gcl00!sv`6Gz!su$GzSt3GSt00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list!sF?prod00C!vZk4gptrI!v6=Z!t:b!xf04genvC!uQ;3appK!v6A2K!v6A1C56Stdlib6ZArith6BinInt1Z2le!xl>Z02!s`<3subC!yr@;bv_unsigned!vK`1U=F_snprintf_sn9SNP_DEPTH!s}`2Gz;GzContracts4cstr!sw`3GzU6UImage5usegs!zm25Logic3an!zhc3Lib3Mem8bytes_at!u~c5GzRel8gz_!sx$!y%@1!zKB1!ul,5Lists7ListDef6Forall00!zL>t!wGd7UGzLibP8str_home!~rl5gaddr!tol9str_slack!|'b>F_!|%&iface6arg_ok!#78F1!tHb:F_vf!tJ%8VF_FRAME!~rA7Z_to_bvK!tG_4Spec;P!tF$Model4parg!uDd>F_v!#3l,7!vf$ff!}{82ex!{->3add!}Ic6GzDe!sZ$en!t7<6modulo!tW=opp!sc=of_nat!#9o;6lengthC:!u?^5GzUC3;UBrS!vx&;WithCeiling=snp_str_place!w/9or!#6'i>!#6'&_bound!vR=powC!tY76eq_ind!#?j;3nat00C!#5T93mapC4!tB&!sA%4List:!w+%_!sE$!t$03Nat!y`$!s\>app!#?n`MallocU=R!s/%!#3I$5RHEAP!#B'ms_!tua6!tl%<!s,%Blocks5blo!#6:a!#Bd/7o!sw$s!sxm5cl_LB!#4Da6Z_drep;relro_clean!x`h;!x`&Tree8rauxv_o!vln4cl_B!}nd5Frame3stk!sqe!#Bv,!ssd7!#4o&!|C%c!s4%!xXcLayout;GLOBALS_TOP!twd4Step8rw_cell!#C^@3I!w%dCells4cell00K!sto2!#<s9q!#NEb!{s&:!{s&Rep4RATP!#9gg7mem_inv!#6Fk6gfd_ok!#:X;=mod_pos!#;#%!#9,&9micromega;ZifyClasses7rew_iffK!#:m?2!sEA1!t3B9and_morph!sOB6eq!t[6!xU,!t7C5mkrel!#=M78iff_refl!tQCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Ea!#By,5!x7$8PeanoNa!#>8+!xX24Znat5Nat2Z7inj_!sIA9is_nonneg!yH<>pow!yH$!sN%!|t84True!#Fk=:pow!t6'!uk59SatDivModCZ_mod!sP&!t?9!yt,:comparison!tI>7!sL%eI!tF5:ZM!w>,!s\$!}0$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eK!#E?>4uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!#cf-!sF81!t@A=!t@0C!y7<4find!#4o73a!wU%!#527x!#T4d!#Rh$_lib2zb!ss`4Spec6Prelim7z!#Of%!#L?96first!#QR=to!#Pm5!#7:%!#Ma$_r!#La6min!#6<A;!#:Z%_rev!#O-<mi!tk=3max!th87iff_sym!#6yBiff!#7d?!tK6!si3!u^9!#9@'@!#TM$_!ve%_eq!uC<8max_spec!sH>in!sH$K!#6$L2!~PD5Psatz06!sOK4!#3m=3Pol!#3kE!sp&2!u>N1!#8@?3!sD@2!#8@E8!sJF6!sJF5!sJF3!#7OD2!#7OH!#7vI3!#6:;!#qj&!#Ag+!#WE,=!#WE%!#3%%!sH69app_assoc!sD77map_app!}Y85proj2!#Hqg<!#[Z'!t;0!#5?05skip!u;8<!uV%_!sG&!tz;!#<ME3!#5HA8or!#Gn%!#AB;div_mod!tU83not!#5b=ul!sC=divK!#C+F2!#:~7!#Dk$1!wsd9LiaTuning9zify_done!vtE4!tFd6MState<!#tv&_lit!tFE7".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* Byte addresses                                                            *)
(* ------------------------------------------------------------------------- *)

(** The next 8-aligned address after [e] is at most any 8-aligned bound at or above [e]. *)

(** [find_segment]'s answer (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzBridgesF's, restated: this file needs none of the bridges). *)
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
  intros c s m O1 q n O2 sp tp lo P bs E Hn H HB.
  pose proof (bytes_at_bound _ _ _ _ HB) as BB. unfold gz_bytes in BB. rewrite length_map, length_app in BB.
  cbn [length] in BB.
  pose proof E as (_ & _ & _ & SPB & B62 & _ & LOSP & LOC & LOG & _).
  unfold Layout.GLOBALS_TOP in LOG.
  assert (Hq : In (q, n) (O1 ++ (q, n) :: O2)) by (apply in_or_app; right; left; reflexivity).
  destruct (genv_block c s m _ sp tp lo (oblock (q, n)) E ltac:(apply in_or_app; left; apply in_map; exact Hq))
    as (Q0 & Q1 & Q2 & Q3).
  change (blk_addr (oblock (q, n))) with (gaddr q) in Q0, Q2, Q3. change (blk_size (oblock (q, n))) with n in Q1, Q2, Q3.
  unfold Layout.GLOBALS_TOP in Q3.
  pose proof (proj1 (Forall_forall _ _) (g_owned_align c s m _ sp tp lo E) (gaddr q, gaddr q + n)
                (in_map (fun pn => (gaddr (fst pn), gaddr (fst pn) + snd pn)) _ _ Hq)) as QA.
  cbn [fst] in QA. unfold zlen in *.
  destruct H as [(p & n' & Hin & Ep & Hn') | [Hro | Hsp]].
  - (* in an owned block *)
    assert (HinO : In (p, n') (O1 ++ (q, n) :: O2)).
    { apply in_app_or in Hin. apply in_or_app. destruct Hin as [H|H]; [left; exact H| right; right; exact H]. }
    destruct (g_owned_region c s m _ sp tp lo (oblock (p, n')) E ltac:(apply in_map; exact HinO))
      as (base & R & _ & LOB & HIB & BZ & BA & RA & BLO & B4K & _).
    destruct (snp_owned_apart c s m O1 q n O2 sp tp lo (oblock (p, n')) E ltac:(apply in_map; exact Hin))
      as (_ & AP).
    change (blk_addr (oblock (p, n'))) with (gaddr p) in LOB, HIB, AP. change (blk_size (oblock (p, n'))) with n' in HIB, BZ, AP.
    unfold zlen in Hn'.
    split; [lia|]. split; [left; lia|]. lia.
  - (* in rodata *)
    destruct (ro_str_range P bs Hro ltac:(lia) ltac:(unfold zlen; lia)) as [R0 R1]. unfold zlen in R1.
    split; [lia|]. split; [left; lia|]. lia.
  - (* in the caller's frame *)
    split; [lia|]. split; [right; exact Hsp|]. right. lia.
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
  ltac2:(KReplay.run1z (kr_t_UBrSnprintf ()) [] "#&|3p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000g001@g002OS10g0032S11g003PS12Q!s%1g0045S13O1O1S14O1S15O1!s4%6O1S17O1S18g004ZQ10Q11Q15O1S19O1S1:O1pB1!tA%5<S1;g005\g006<S1<g007JS1=O2S1>O1S1?Q1<Q1=Q1?Q18!s%$=!s%$;Q1=O1g007hS1@p,4CE__p,4RN__f;f:f9g0097S1AQ1>f8g009TS1BQ1>g00:4S1C!t#%f7f6O4f5O3O3f4f3f2O9g00:TS1Dg00;0S1EQ13O1f7O2Q1Df4g00;NS1Fg00;kS1GQ17f6O2g00<UO2!s/$=lg00?=S1Hf<f4f3O4g00@KS1Ig00@fS1JQ1Hf=f5g00B4S1KQ1AQ1=f4Q1BQ1=g00CCS1Lg00CaS1M!ua$O3S1NO3O1!ss$DAS1O!v&'Ig00DbS1PQ1Lf0O2S1QQ1Pf0Q1E!w{'6!wg%O2O2i201cpB0120S1Rf4O3g00E>S1SQ!wF$FPS1Tf9!ta$>f=f:O3f6f5O6g00G_S1Uf?!vS$3!tG%I2S1VQ1F!s%$!v'$;O2S1W!tK-!yK&JGS1X!s4$!yQ&YO1S1ZO1S1[!yV'\O2!s_2Q1X!s%$4!u8&!s$&S1]O2S1^!tE$^!sZ4!s]%!t/$_!s]1`O2Q1\f@f9Q1W!sd%g00JlS1a!x&$L?S1bQ17f8O2S1cg00LeS1df7O1!y0$N:S1eQ1Tf>O1Q1cQ!sA&3O2!{=%!s+%f0Q!xS%?f7Q!xN+6Q!x1'Q!x+&Rf7O3Q!wA$Q1Tf<!w<&@f=O3f9f8O6Q1UfBf:f9!wn$OPS1f!{d$:O1S1gQ1gQ1I!t:&Dg00OjS1hQ1hf<g00PGS1iQ1=f;O2!vw&3O1O2S1jf0O4Q!{I$QSS1kg00R3S1lQ1jO1!sO$!}h$m!v1$RPS1ng00S0S1oQ1:f0O2O1S1p!ye%15slack!yi$1!t\$!x~1?O2S1qQ!xJ%!w|$r!sC$rQ!wS'Df=Q1q!s;'aO2Q!wI%<O2S1sQ1df;O1O9Q!w?%BO1Q!s<,3O2f0!u}0FQ!ux%>Q!us%=!us3t!us&Q1kQ1lQ1tO1Q1mO2Q!uH%!sp,G!sp&?!sp&>!sp3uf1!sp0u!sp+nQ!vI%1O2O1!sz&!v51CO2S1v!v5/w!sC$w!v5+HfAQ1v!s;'!v5,@O2S1xQ1df?!v5-FO1Q!s<,!v5&!u=$I!u=&A!u=&@!u=1f3!u:0!sQ$B!sQ&A!sQ1!uU44!uU%g00SPfMfLfKfJfIfHfGfFfEfDfCfBfAf@f9f;O@!u|$PQ1LfC!v1$g00U9S1y!tL$h!tI&C!tI&B!w33z!tp'z!tU&O2S1{fDO2!sf$!vs$FO2fC!s_%!s|%{Q1TfI!wI%!t3%!s5$!ut-!sU$!xf+!tl$D!s3&!tg1D!tg&C!tg3|!tg'|!tg-}fE!tg/GO2fD!tg/}Q1TfJ!tg1J!tg0D!te-!yQ1HO2S1~!yQ-20Q1FQ20!yQ+MfFQ1~!s;'!yQ,EO2S21Q1dfD!yQ-KO1Q!s<,!yQ&!v$$F!v$8G!v$&F!v$222!v$&22!v$,23fH!v$/JO2fG!v$-23Q1TfM!v$1M!v$0G!v$-!tX1H!tX&G!tX34!tX'4!tX-5fI!tX/KO2fH!tX/5Q1TfN!tX1N!tX0H!wX:LO2S26!wX/7!wC$7!wX+QfJQ26!s;'!wX,IO2S28Q1dfH!wX-OO1Q!s<,!wX&!uq1J!uq&I!uq39!uq'9!uq+fK!un/MO2fJ!zJ/!sy'K!sy&J!sy3:!sy':!sy+Q1TfQ!vI1Q!vI0KO!#AC$USQ1HfTfL!#;N+K!#;N%S2;fDO5!vn$DQ1LfL!su'fL!#3j'Q2;!#3k'VgS2<!t2$!#?+'2=!s6$6O1S2>O2S2?!tF&WDS2@g00W`S2A!sq%g00X?S2BQ1=Q1:!wG$9O1S2C!tf&L!tf$S2DO4O2Q2A!tg,NO2S2E!tj&NQ1nf0!ur$!t<%i221npB012!wn$oQ1=Q2DO2S2Fg00X[S2G!tA&2CQ!t+$6!t%,M!uj+MQ1nQ2F!t#-Q2@Q!u3&=!tr&M!vZ%!tm1O!sj+O!tj3!te'g00Y:S2H!ss%!tD%!s}%!uR$!zE$Jg00YQS2K!t7-!tx$!uq0Q2J!t--fMQ!#HN3YfXfW!#@Y%VQ1BQ1>Q!#H?'UfTO4fSO3O3fRfQfPO9!#8Y$Z0S2L!sp1g00[IS2MfYO1Q1Ag00\WS2Ng00]nS2O!t1&W!t13VfUO4fTO3O3O1g00_@S2PfZO1O3fX!z-$g00`PS2QfXO1!s5%abS2R!u>2Xg00c<S2S!sb$4!w6'!|S$SO2S2TQ!sB&!#93&!s5%Q2<Q!zV&!#F>'!s%%!zr&U!#Ef'2VO2S2WO!#;U%dKS2Xg00eVS2YfXfQQ2T!tG'!s3%!t8%Dg00fcS2Z!u$&O1fQ!sA-h:S2[!s8+f!#MQ$g00iLS2\Q2YfYQ1hQ2Tg00j[S2]!#GZ,[!ti,^O2Q1Bg00k9S2_g00lGf0O1Q1MQ2_O1O3S2`O4i234errv!z#$3!u?'mUS2aQ18fR!#5>$g00moO2S2b!#JW&oDS2cQ2YfX!sZ&10QS2d!xY%DQ2T!vd-!v[%_O1S2e!tl$2S2fO2!s$;!#7G5TO2S2g!#7G-hQ1FQ2h!#7G'YfRQ2g!s;'!#7G+QO2S2iQ1dfP!#7G,WO1Q!s<,!#7G$!z|3Q2Mf[!zw$Q2NQ!zm+Y!zm3XfWO4fV!zm%Q2Pf\!zh$Z!#5p$2Q!sk%IQ!z^4[Q2Sf]!zY4!yi$j!sB'!zY-]O1Q!z&&Q2XQ2Yf[fTQ2j!yx+!s3$!y]&Q!ys/!z6+Q2[!s3+!yn&Q!yi%\!yi$jQ!yM$2`O4!y#-Q!xz%UQ!xm&Q!xh%[!sC&df\!xc&jQ!xFC2Q!sS%!v,6\Q2Sf^!v,4WO2S2k!sB'!v,-^!v,4\fUQ2k!v,+!s3$!v,7U!v,/U!v,8]!v,$k!v,?V!v,2\!v,+]!v,&k!v,>Q!{K5XO2S2l!{K/m!{6$m!{K+]fVQ2l!s;'!{K,UO2S2nQ1dfT!{K-[O1Q!s<,!{K&Q!vV$!wF7_Q2Sfa!wF4ZO2S2o!sB'!wF-a!wF4_fXQ2o!wF+!s3$!wF7X!wF/X!wF8`!wF$o!wF?Y!wF2_!wF+`!wF&o!wFB!uy4`Q2Sfb!uy4[O2S2p!sB'!uy-b!uy4`fYQ2p!uy+!s3$!uy7Y!uy/Y!uy8a!uy$p!uy?Z!uy2`!uy+a!uy&p!uy<Q!z?5\O2S2!#UA-2r!z&$!#UA+afZQ2q!s;'!z?,YO2S2sQ1dfX!z?-_O1Q!s<,!z?&!w:3bQ2Sfd!w:4^O2S2tQ2Sfe!w:1e!w:4cf\Q2t!w:+!s3$!w:7\!w:/\!w:8d!w:$t!w:?]!w:2c!w:+d!w:&t!w:A!uX'_O2S2uQ2Sff!uX1f!uX4df]Q2u!uX+!s3$!uX7]!uX/]!uX8e!uX$u!uX?^!uX2d!uX+e!uX&u!uX:Q!yj5`O2S2!#Xv-2w!yU$!#Xv+ef^Q2v!s;'!yj,!sS$xQ1df\!yj-cO1Q!s<,!#Mq%!vq'aO2Q2Sfh!vn1i!vn4gf`!sX&bO2S2y!vx+`Q2y!vx8`!vx/`!vx8h!vx$y!vx?a!vx2g!vx+h!vx&y!vx?!uD$j!uD4hfa!uD&cO2S2z!uD+aQ2z!uD8a!uD/a!uD8i!uD$z!uD?b!uD2h!uD+i!uD&z!uD8Q!y<5dO2S2{!y</|!y#$|!y<+ifbQ2{!s;'!y<,aO2S2}Q1df`!y<-gO1Q!s<,!#Xa'2Sfl!v]4kfd!tT&fO2S2~!v]+dQ2~!v]8d!v]/d!v]8l!v]$~!v]?e!v]2k!v]+l!v]&~!v]<!u0%lfe!u0&gO2S30!u0+eQ30!u08e!u0/e!u08mQ1hQ30!u0?f!u02l!u0+m!u0%30!u06Q!xe5hO2S31!xe-32Q1FQ32!xe+mffQ31!s;'!xe,eO2S33Q1dfd!xe-kO1Q!s<,!#9g%!vI$nfg!tB&iO2!vF+h!s:&jO2S34!vP8h!vP/h!vP8p!vP$4!vP?i!vP2o!vP+p!vP&4!vP;Dfi!tt&kO2S35!tt8i!tt/i!tt8q!tt$5!tt?j!tt2p!tt+q!tt&5!tt4!xD6lO2S3!#_4-37!x/$!#_4+qfjQ36!s;'!xD,iO2S38Q1dfh!xD-oO1Q!s<,!#8A&fk!t=&m!vI,!v20l!v2/l!v28tQ1!xq'nO2S39!v<?m!v<2s!v<+t!v<&9!v<9!te1m!te/m!te8u!te,oO2S3:!te?n!te2t!te+u!te&:!te2!wy6pO2S3;!wy/<!wd$<!wy+ufnQ3;!s;'!wy,mO2S3=Q1dfl!wy-sO1Q!s<,!#=<'!u~/!#J9,[!z$'!u~2x!u~,rO2S3>!u~?q!u~2w!u~+x!u~&>!u~7!tM$q!tM8y!tM,sO2S3?!tM?r!tM2x!tM+y!tM&?!tM0!wK6tO2S3@!wK/A!w6$A!wK+yfrQ3@!s;'!wK,qO2S3BQ1dfp!wK-wO1Q!s<,!wK,[!zy'!uf2|!uf,vO2S3C!uf?u!uf2{!uf+|!uf&C!uf0g011aS3D!#tS+t!#h}%s!v,%!#tS+S3EQ1mg012HS3F!wl&1L!v>%G!s3$!sd$nQ!#d>'!wf$Hg012oS3Ig013NS3JO1O2S3KO1S3LO2S3MQ2?O2S3N!tz%!sr/hQ1nQ3HO1S3O!#jY,3PO!#dX&S3Qg013mS3RQ3GQ3N!sf0=f0i241x!vG$4Q3PO1S3SO2S3T!sf$g014VS3U!sa$Gg015<S3Vp-0Q3GO2Q2a!s1%Q3GO3eO3g015VS3W!$+R&D!t0$!t'&!s4$Q1=g016;S3XQ1Df1!#}l$i251y!sM$5!sS%S3YQ3MQ3Tg016YS3Z!sx'!s%/h!t+0!s19h!sS&3V!tH%7?!tS+7bQ1h!tP&4O2i261m!s]$6!s+$2S3[ftft!sa%ftO2Q3LQ3Sg018FS3\Q2A!tZ-n!s%$!tR82A!si%!#jB'!uY']Q3KQ3PQ3ZQ2A!s%&!sx'g018kS3^!t$'nQ1hg019KS3_Q3HQ3O!s{&3OO2Q3IQ3!#wm,!t>'!x~,`OBO<OBQ2?Q2?!sE&2?!x0$!s1%Q2?O3eS3aO<O6fUO4Q!yN$9nS3b!#|d%gO2S3c!|4%1L!z7$cO1S3dO2Q!sK&=fuO2S3e!sK0eO1S3f!yb$:SS3gQ2=Q2VO2S3h!#x>$Q2=O2S3i!sZ&2VO2!s?'W!$-_&S3j!s/'k!sN'!s\$lg01;;S3mg01;WS3n!t,%f1O3pB0000i272Ha!w:$7S3oQ3lQ3m!si'WO2S3p!$/j'!sI$qQ!tr&>O2S3rQ!tg,>!tg,?!tg,s!s/'t!t&&!tR&>!tR,!tL'u!tL1!~4$v!tL1wg01<;S3x!#3x+{!#3x%z!#3x4y!$%P%!sv$3y!s1+1mO2S3z!s4'!$&B,}!ss&|!ss3!#v`%!$2n/2Q3Vg01<lS3{g01=R!w>'O2Q3ieS3|O1S3}Q3sf5Q!s3%~Q3jQ1Mg01>3S40O1Q1;Q40O1g01>_S41!$;I%1?=S42!s3+[S43g01@?S44!s;'@jS45g01AIS46Q46g01AiS47g01BIS48!|5%C4S49!{U$LO2S4:g01CWS4;Q!s<&mO2S4<O4g01D>S4=O7g01D^Q!t6&Q47O2S4>g01E@f!ui+F2S4?g01FRS4@!|6%!s6$G2f0f2O2Q4@O3dg01G^!tJ%f1O3O4S4Ai284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:!yg&!tu%Bf0i2;7__arith!sG$;i2<7__sat67!s7$<i2=!s7&5!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?!sN'@!s=&6!s7$@!sv'A5cstr0!s5$Ai2B4cstr!s4$Bi2C3BB!sA%C!#<#$!yj+3E!u,&C!{~%4C!yZ&g01H=S4D!#>h2xO2S4E!#>h,4!sC$4F!#>h'}fvQ4E!s;'!$;e0!#q;%!#s,$4G!#?+'uO2S4HQ1dftO1O9S4I!#?/%{O1Q!s?,3S4Jg01HXQ!$9w-2Yf~!tl%!st&vO2O2S4!#~s$:g01I2S4L!#Ek$B!#}V'!z'&Mf0O3O3!#NW%!$;c&uO3S4N!vI'!}2,Q4Kg01J?S4O!#6%&4P!};/S4Q!}>&Q4O!$:Q%S4R!#A+%!y>$4K!s4&!$%z&4QQ4RO2S4S!#Di$!#\B&yO2S4T!sV$!sX/4S!wX&4T!wN/U!sa&hQ4U!w>1X!wA$!#y1'!wC%VO2S4W!t':4U!x=$S4X!s{,X!t;$S4Y!sZ+!sW14GO2S4Z!sW,Z!yq&[!sW&!s$1pB0121g01KPS4\!wn%KoS4]!#5A/u!#5A%t!#5A7S4^O1S4_fgO3S4`g01LOS4a!w`$!x7$!y6+f0!x{%Q!xv04MQ!tI$Q!tD2v!tD&u!tD8O1S4bfhO3S4cO3S4dO3S4e!yW%!yJ7f0Q!y:3f!u7+g!y=%Q4cO2S4!#U<&Q!y61fQ4hO2S4i!y6'4Tf0!w~2iQ!xp'4W!sC7!x8&4Y!sC'!s@+!wy&4[!s@%!s$1i2D1z!wr$DQ4aQ2Ag01LmQ4_Q3!u$$jQ2AQ2aQ2Af0Q4bO3!#BW$g01MDS4k!sA%Q4jQ4_O3!#@9$g01MoS4lg01NLS4m!{z$^O2S4nQ3dO2S4oQ4nO3Q3W!#B,%!sk$O1Q1n!sh%O1!#BI$g01Ni!#A6%1nf1!sI$f0O1!t9%2Af1f0O3g01OF!#DT%3!#Ey/4p!ti$o!#CF:Oi!#CC+!u#$PIQ4_Q4nQ3\!tg$!sT'4]!#Dh/n!s:$m!$M,%!t;'qg01PlS4rQ4^Q4^!#CJ%4^O2O<S4sQ3cQ3d!#DB&dO2OB!t;&4sO<Q!#KV-uO2S4t!y5%fu!#KV/tO2S4u!#D}&O2S4vO1S4wO2S4x!#@>$4!#h7%!sh/h!uY$uO1S4z!zh/{!#KL+4|Q3RQ4tQ4y!sa0!un,4{O1S4}O2S4~!#Er$3U!sW$tQ!#K8$4t!#K8'!s=$O3e!xV%1!#K383YQ4xQ4~Q!#J\^3[fufu!#Iz%uO2Q4wQ4}Q!#IuM3]Q4vQ4{!y=8Q!#IX0Q3_Q4uQ4z!xM'z!#IS6!#IC1!#I%$VO4S50Q4|!#HZ&:fhO2S51O1S5!#DE'nQ5!$-G$53!#I&+vO2S54O1S55!sN-!s7$6O2S57g01QYS58!#Dz2x!#5A%w!#5A0S5!$=Z&S5:!#34%!#:^&!s7$!}'%!}s%5:O2S5;Q5:O!#TW%1DQ5:Q1L!sO+5;Q1LO3!t3$!s[%!tS/y!tS&x!tS3<!tS+=O2S5>!}L%R;f0Q!$J$'lO2O1S5?!tt-f0Q5!#M0+4l!s6&S5@f0!tq/?f0!tp,@Q5?!tp'lf1!t/,!tN$AO1S5BO2!x_$hQ3kQ3oQ3qQ!#I[-~!u=&}O!#I[25C!#I[-5CO2Q!#IP6p+01!$MB%p+01!$ME1!#IV7Q3rQ3tQ3uQ3wf1!#I7$5DQ3sQ3~Q3jp-0!s%%!|G1BQ40g01R]S5Eg01SIS5F!vz%T2S5G!s1&[Q1=Q2]!wT+Hg01U<S5I!u{$I!s%-JO!zb$JO1S5KO1S5LO2S5MO3S5NQ!t%$Q!s\%5KO2S5O!s:1JO2S5P!s4&3!s4$QO3O3S5RO3g01UeS5SO2!u,%Q5E!sd03IQ5L!tn%T!s?'MQ!sg%Q5SO2S5U!s`'U!si4!tl+O!s{3!#6<%5V!sr&!st&!sh7Q!t8+W!sE'WQ1MQ40O1!sa%!sg&!#M]+VQS5X!sf$!s+$!#Mi%f2g01VoS5YQ1=f3O2S5ZO4f1!sL24Q!sG%4O2S5[O4O4Q!#NE+WMS5\!#M0+5Q46!s%$7g01X1S5]!sB;US5^!sB:Y9S5_!sB7f6O6Q43!sA7Q!#OC&Y]S5`Q1=Q1!uG$ag01Z@S5bQ!s<&2!yv+cO4Q4=O7S5dO7Q!t\9!t<@!sy&2UO2S5eg01ZgS5fQ!t#+!scBaQ5bQ5e!sS&O7O7g01[NS5gQ46O1Q!vv9Q!vq9!u6;!vg:7!vgBQ5cQ!vR0!$CZ&O2S5h!u%+!tDR8O6S5i!tGG4:!wc+j!t7%!v3A!sy@4:Q5f!w0,S5k!su`5h!su0!sr,dO8!s$%Q4>Q4A!#T}$!#Tq$!#Th$i2E4__x1pB012Ei2F4__x!#C6$Fi2G4__x!#D_$Gi2H4__x!#h]$Hi2I4__p!s^%Ii2J4__p!s^%Ji2K4__p!s^%K!#7#9yQ1If4!#9q$f0f1!#:4+f3f1!#:3&f0f3!#:1%!sX%6!s>&2!s>%Q1If7!s9'!#<O+!#DR$5O2S5lQ1Df5f6!sx+4f5O3!#97-!s+212E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!$-y%!#:Y0E!#:Y+D!#:Y7S5m!#>S$!#?/%m!s1$f:!#<Z+v!#;u$nO2Q5nQ5mf:f8f9f;f=fqO;!#YD&L!#XR%!x4%L!#XX,=!#Xd0M!sO&!xc%M!sU%i2N3z!#YM%Ni2O3H!s3&Oi2P3z!#Yx%Pi2Q3H!s3&Q!s+$!yW%B!s+$CO4!$U|%4`O2S5og01\0!s6$_fgO3O6!#Li%5o!#Li$4D!#QB'vQ!#P=?v!#P=25p!#VQ'!#P/&PQ1L!#C{$q!#P9/5p!#P9$5r!#P9,!sN$!#q/&!sP$5r!#P<-!sF$t!sF3!#P?+!sF$u!zC&!sC%!#PB+!sC$v!#PA-S5wO2Q4aQ1g!#S{%!$XG'2CfuO4S5x!s9/Q1NO4S5yO3S5zQ1g!zh$!sa&f0!#TP8w!#BI%v!#D`2{!#TS+5|fiO3S5}O3!tV31=!#[J$!#N\'DS5~fvO4!#Uo+5}O3S60O3S61O3i2R1l!sP$RQ2@!uP,5x!s/'yQ4c!#={$!u7&f0Q6!#gd$12RQ3V!v,65~fuO4Q4d!~'%!so%z!so$g01\R!t0&!t&%4O6!vT1AQ!#X6$NO3S62O4g01]0!w/-Q1NO5!zF%!tI+1KQ62O1!t1$Q4eO3S63eQ63!uK0!$^m'v!$^m&64!v-&5!sL$JQ2Yp+01Afxf0!#wI%Rg01]L!sB,@fwQ65!#_=%!sW-!t+,w!t++6O4!sJ-!#K]%!$_l&66!$_l$!xw,5:O1S67fjO3S68O4!#G8&!t90!tN$4O4S69!s;-!yR&!t&+!$m]%Q5}O4S6:O2!tz2!v-$66Q68O3O4!t5%g01]gS6;!t70Q5}O5Q4DQ69Q6:fo!{f%fi!vN&1H!uQ%59f0O4i2S2s!ye%Sfe!xg'}g01_9S6<!s4$!z{$O3S6=g01_W!s:-6!sw,@Q5{Q6=!xj$`8S6>!t:1!u6'8Q!s{%!vR'?!#cv'!sT'BQ5<!w#-=O1S6@fkO3S6A!wc%!sN'1hQ5<!v`-AO2S6BO1S6CO2!t6'!sa&D!wb4!tj-68!t#/A!t#$9!t#-8!wa&6?O4O2S6E!t|2!uR&AQ6D!wb,Q6;!t21Q6?O5f0O4Q6E!#]W$!$b\&!zB$x!|M&FO2S6G!#]b%1!#VY$hfz!t]'=fyO2S6HO1S6I!#3w/6J!sO'!#xg$!#^?&S6K!t=&!#Z8'xO2S6LQ2IO2S6MQ6KQ!#^^$!t=+yQ1nQ6LO1S6N!t31O!sE+2HQ6L!#Kf,6PO1S6QO2S6R!#_G&Q!sV+hQ6N!sn/SO2S6T!#Yi-2!#_6%!#{3-!s9+Q1=Q3X!#>x%1f0O3S6UO!#A+$!#_%%Q6OQ6!#zg&6OO2Q6RQ6T!#ZObyfy!#ZO%yO2Q6QQ6S!#ZOQ6P!sZ$!#ZOH6LQ6N!u;'N!#ZO=!#_n$!#=p$6BQ6@!w:,CQ5>O3S6V!#c>?4p!s^$C!t;'!|C$@Q4q!}'$!#b5C4qQ4rQ5=Q5!$%F%Q5=O2O<O<f3O4Q6V!#a]/zO2S6W!#>Y$!{3%2HQ6H!yU/XO1S6YO2S6Z!#aS$6!$^Z%!s^/hQ6I!y]/\!#aK+6]Q3RQ6WQ6[!sY0!u+,6\O1S6^O2S6_!#aK'6WQ6W!#aK%6W!#aK'!s=$!#aKE6ZQ6_!yzczf!#`2%fzO2Q6YQ6^!yzSXQ6\!yzLHQ6I!xe'I!#aKK[O4Q6]Q3bQ5!ya$!#\0$B!$'7+:!#AX8|!#AX%{!#\381fnO3O2S6`O!$'o,6`O1!$+9-|O2S6a!sH0aO1S6bO2Q!#b&'!#]s%S6cO!#a_0!s7$!|+%!#a&$6cO2S6dQ6c!#_l,6c!#a_-6d!#a_=!#=Y%!uN$~!#^[9Q!#`/<p+01C!#Kj+!%'n1O1S6e!#`5-6e!#`5-5m!#__<Q!#_X,!xq'!#[E$!#[9&!#Z`%!#ZV$!|F$ff1!#Zo&O4S6g!#Za&!#YEB`SS6h!vH$!s+$5aQ5cO3!$%`&!}Z,iO3S6jQ5b!sO,!s/&cQ6i!#{9%!#Xc$!#Rz8!{M$E!s+$F!uK&!#:K-0f1!#:B0k!s<$Q1hf!$|{,!#;W$!#Pd+!#f7+!wI$HO2O1p+01IO2!tD$;!#Ng,!#O2$?!s2-!#O>%!sJ-P!#N]$i2T5cstr1!s5$T!s+$!#Nl/i2U3LF!$%:$UO4!#;n2nQ6M!#=T$eQ6GQ!$y~$x!$y~'!$~L$!#HJ,6F!$}?$G!s92!#TN%Q5<!t#+!sc%1KQ6F!y|%O2O3S6leQ6lQ2@!vo,z!{?&y!#LA16m!sJ$!#Em&D!#M%1!$2^%O1fm!#A=$012DQ!#D8-CQ6m!#3&26m!#M>+6nflO3S6o!#Bn-CQ1hQ6m!u8,6o!#Bn&!#Ci$!s[$O4f1O3!#Aa/!#J],y!%>t&!s_$f0O6i2V1H!wK$Vi2W2HS!s2$W!s+%O4O4!#C\%4LfvO1Q60O3f0O!$-i$VQ4DQ4NQ5wfm!#B9%4bQ!%#s+!#P+/56!vb1!#SH'!%$3'!#SL'!$H<%!#SI'6p!sK+S6q!$G4$!$&p&zO2S6r!#p;&!s['6!%>@$FQ6r!$&o,6s!s`&hQ6sQ4VO2!s^96s!$&J$6t!sV,t!sn$!sV'!sS14GO2S6u!sS,u!uP$!sS%!s$,!xw$2Q4D!v;3vQ3f!v;1v!#Z=&6wQ1nQ4]Q6wO1S6xO1S6yO2S6zQ1IQ!#Vi16vQ!sC%{fwO2S6|Q5sO2S6}!uW-{Q4UO2S6~Q5tO2S70!sB1XO2S71Q5uO2S72!s?-ZO2S73Q5vO2S74O2S75O2S76O2S77O2Q4kQ6z!sS$w!#9Q&wO2S78O2!#>wAwQ6w!#<s&!sY$9Q6yQ78!#>8Rx!sZ&!#C4E!tB%79O<O<S7:!#Dq-!#=V-6xfhO3O2S7;Q6x!#E-'1nQ7;O1S7<Q78O3S7=!#E6B7;Q7<!uZ&7<O2Q6xQ4q!$-_2!uE-!$l3%!#<91S7>!#EgK6wQ7>!tA'>!#=c+wQ7>O3eO<O<f0O4S7?Q7=!#Ey/!wJ$@!yi%!#TH$2HQ54!#Ey,7AO1S7BO2S7C!#Ey$7!%@u%!s^/hQ56!{:-7E!#Ey+7FQ3RQ7@Q7D!sY0!u>,7EO1S7GO2S7H!#Ey'7@Q7@!#Ey%7@!#Ey'!s=$!#EyE7CQ7H!#Eybwf!zk&!vF%IQ7BQ7G!zjR7AQ7E!#E|J54Q56!#Jy&6!#E|KXO4S7JQ7F!#ElA!#Zv'!$#X$!z67O1fj!{n%KO1S7L!y?%!{n$K!xJ%M!$%V+kO2S7NO1S7O!sN-N!sN%PQ3bQ6HO1S7Q!sD&6IO2S7RQ!$%?4{!th,z!th:S7SO2S7T!#Fc/7S!#Fc1!sK%UQ7S!#Fc,7S!#Fc-7U!#Fc'S7V!$%G5|!t[,{!t[5S7W!t^&XO2S7YQ!#Fq@@!ss,~!ss7!$<V%7[!vB&7Z!$$,=BQ!#CF-A!x2;!#GQ/S7\!#GT:!#p#,!#|F1P!s/'G!s+$HQ5VO3Q5QO3S7]!#|{37]!s7&!#|d+!#HI'!#H&,!#wh~4O6S7^!#wkGa!#wVC!#zGCf!#w8+Q!#w81!sbF!#{X'!#uq<pB!#Iu+!s+$I!wr-yQ1If2Q6!%3U'f0!{F-f1!#t:-f1f!x~/!#sg0I!%No&!y~3F!y~0E!y~3S7_!}K+`O2f8Q7`f9O!#q~$!#JcY!s+$!#JZ5!s+$UO4Q4DQ5qQ77Q!#:e$!#5F$7LQ7MQ7OQ7PQ7QQ7RQ7TQ7VQ!}M57[Q!{o=!vu$!#PB2Y!vk$O2!z~C!#|[B4;!z2,S7a!y@+7a!xnC!te$Q!#GP%1!x51f0!wo$fn!#Nz`!s+$!w=<Q4DQ6}Q76Q4kQ6}!#EU/78O2S7b!#;b$cQ5sO2g01a6S7dQ6|Q5sQ!s<$!#D@A{Q7b!#=>aQ6vQ6v!#E,&vO2!#E&%7:OBS7efwfwQ7IO<Q3XQ5sO1O6!yYkg01a^S7f!#X22!|J-B!#:l;gg01b?!#E>&m!}k%1S7h!s9'!sz-D!sz0C!#9>6i!$b~$bXS7j!$i|$c5S7kQ7i!#Z9'!s3+S7l!#Uq%000S7mQ3D!sA%Q3VQ3{g01cRO2Q4BeS7nO3S7o!#Da'Q7lO2Q1PQ7l!s~&S7pg01d8S7qg01dTS7r!u20E!u20D!v-<seS7tQ7sf0Q3mQ3lf5!#X4$i2X1!$at$XS7!$`N$v!{i$XS7vf6!$;{$7wQ3sf3!s`&;!s`%!s['x!s[$p!s['yf<!s[&z!$<R<!#;\7O!#;e,VO3O3S7{!$9N8MQ7{O3S7|!$9Q$7}!#;b7!$9;-5[f2!#]%,7~f!#]M05O2S80f3!s5&6O2S81!$94-!#<M;!#<69kQ5iO7S82Q!$5x~!$5x&9!$5xC!$5r$!$5o%2S83!$7v1!t?R:!t?C!t/%!#=^'O7O7S84!v'Z!t8@!#ah%jQ5eO3S85Q5f!ue'4O2S86!$;#H!sX%YO2!sf$!#9H'8!$7v/!tm_83O3S88Q5fQ!tb+S89Q87O7!$70@!#@=3G!s+$Hi2Y4__x!#t\$Yi2Z4__x!$r<$Z!#@e%B012J!s+$K!}A@IQ5l!{\%:!#A8%8!#@~%3f6!$6M&9!s9'!#IX+8;!#:T+!#IU$2f3!#4/-f7O2S8<f5!#Af$6f2!#[>,!s[+3f4!s[05O2f6!sX%7f3!#HB2!$77EY!s+$Z!#Bf$!s+$!$7C>M!#6C/LO2O1S8=!#6F68>!$dI$8?!#Ca%8>O2S8@Q1PQ8>!sJ&A!s1$GQ17p+01PO2S8Bp+01Nf?Q8!t1$Mf8f@fqO!#>q$!#?C-<i2[2z!$j:$[!s+$!#?U-[!vW,7_f8O2S8Cp+01GO!#`W+p!#hA$S8Dp+01FO2O2ei2\2H!#gg$\i2]2H!#gT$]!s+$V!t/-!#Due70Q75Q4kQ7!%j<&7b!#^i$8EQ5tO2Q7dQ6~Q5tQ!s7$!#@QF7eQ4UQ4U!$V6&UO2!#?X%t!#?XnQ7gQ7mQ7oQ7pQ!#;u,7uQ7vQ!#;L,7xQ7yQ!#;$I7}!#:_3TQ7|!#ON'!#:Y+S8F!#:\<80!$L]53Q!#:E$S8G!#:HB!#:%D!#7Fx!#78%h!#7,G86!#6}/O7S8H!$F~dg01eiS8I!t0&!#sj-!#sb+!&-\4!s/+Z!$m5-!$m='8JO2!sf']O2S8K!#tZ+\O2S8L!#t8,S8M!#9=_!#9/%!u9%!u?'8LO3Q8KO3S8N!v}H!uj%8N!tu&4VO2O3!w82!$J6B!#:+:!#9|$!#9tV8:Q!#9>'8<!#8G&5!#8y$S8OQ1Df7Q1Ff6!#9$%8J!w8$!w,$!sJ%P!#9H24!#9h$!#9H'6O2S8Q!#o2$f7!#o1,8R!#6:%hQ8R!#o1$4!#9g;!#9m^8?Q8@Q8AQ8>p+01NQ8B!#8^2!#7a$=S8!#sB$!#8f/!s+$!#8`<8C!#q^%8D!uS/T!uS,T!uS$!#8b+!se$\!s+$!#8Vx2Q74Q4kQ!#od'7b!#o}$8UQ5u!#8V$71Q5uQ!s7$!#8VJXQ4X!#8V&X!#8V'u!#8V~!#8Vb!#7},!#7N~!#7N+!#63D!#4=n!#3U&1`O2O3S8V!#4:NV!#4t$!#42~!#42L8OQ!#3Q'!#34$8R!#z`$8W!|X,W!#z`$!#3,uQ!~X\8T!tv&!%#|+8!%#|$!~P~!~P0kQ74!~G-ZO2S8YQ5v!~G&3Q5vQ!s7$!~GKZQ4Z!~G'Z!~G+v!~G~!~G~!~G~!~G~!~G:4G!~G%Z!~GOZQ4<!~G~!~Gf4GO2S8[!|O,[!$,T$!~G~!~GX!tv%\!tv,\!tv$!~G~!~G-!s$,!#c<%!$0#%bO1S8!%n[%!$/t48]O2S8^fwO2Q!$_U08^!$_U$!$_K08^!$_K$!$_A,8^!$_A$!$_70e!#}$&c!$6D$Q5weO4O4i2^2LF!u'$^!%:_%4HO2S8_g01fLfuQ!%#4$52Q53Q55Q57!#y^0!#3',3xQ!#z4%!uG$LQ7W!#y<9f~!#z-+}!#gn58`!#Uy%aO2S8b!y^/Q3}!#y0?R!#P<1!#P77!$v&'!s6&6f!#c}-O4!$B6-!#q/b!#_M+ZO2S8!$sN'!#PQB!#bF8!#yTB!$C/18!$C/&!#OD$g!$$2$9Q1=Q2=O2Q17O3S8d!#3n'!tdC!#s?,!#zTV!v,&a!#5fG5aQ4;Q!tk-!#5YQ!#zK-D!#tj%Q1If3!|}%f1Q1hf!z6/!&?_'!#uA$!$<V&!sb$3!s=$f3!sI&!#56EI!#_%%Lp!$%[$!#^z/@!{M%e!sB$f8f:fi!$@1%;!#3w,!#41$>!s+$!#4C:!#4'/Q!%6P%Pfu!tw&eO2S8fO6O4Q4IeQ!%@#-!#3}&4fQ4gO2Q1Tf|!}@%!#P-$!s5$!#P%,0O!$>Q&D!~sCxQ1lQ6JO1S8g!~o/8g!~o/7X!$L}=!#t~,f}Q6bO!#bD4Q!#tT'8`Q1hQ7jQ1mQ7kQ!#3E%O2Q8a!#si+Q3D!s@%Q7n!%KI$8bQ1PQ8a!sT'7qQ7rQ!$/3&8heQ8h!#@wDQ!#<$/!$Nr7!#pV$Z!#3SD!#?a989!#>yG6!~K$!#[`3i!}j+8i!#?%T!uU1!#:J'kf2O!#i:%!|\$3!y@3!#Vh21f!$KZ/f3!#>p$!se&4!s@-1O!$+[<!#>t%f0Q1Tp+01NO1!#ht2H!|x0G!|x%j!yV78j!sV$fkO5!}24!|r%[!}2-!}>%[!uN2!}x$Q8e!t-/S8k!tc&8k!$4|'!u#&G!|q0!s8&!sa,!#33%!#@'<!~lP!wH1uQ!%P@$!%L71S8l!t|'l!t|/f{!~l1{!~l0u!#?<$8_Q8fO6Q4JeO4i2_2Hk!tK$_Q1!%lP3wO2S8m!#Ym-nQ1FQ8n!%Tf'|fuQ8m!s;'!%lP+tO2S8oQ1dfs!%lP,zO1Q!s<,3O2ei2`3_H!$j]$`i2a3LO!{+%a!%HI$n201100001012!s/$0!#Ml$Vi2b3LOC!s3$b!sSEc4LOSP!s4$c!sTEd3_H!#68$d!sSEe3B6!sS%e!sSEf3SPB!s3$f!sSEg3_H!$k?$g!sSEh3_H!s3%h!sSEi2_!#K1$i!sR?!$Ta$j2B!z^%j!s+/i2k2HD!sj$ki2l2HW!s2$l!sv'10!tJ;m2H!wO%m!tJBXi2n2HK!sR$!&WW$W!sX+!t+:!s+$S!s~7124!tR-o2H!uv%oi2p2H!#6>$pi2q2H!wd%q!t8Ci2r3Hlo!s3$ri2s2H!tq%si2t1!#7<$ti2u2bs!s2$ui2v1!um%vi2w2!s`&wi2x2tp!s2$xi2y2s!s2%yi2z!#=S&!%SP$2i2{1q!s1${i2|2!$qH%|!s+$6i2}1!t7%}!s+$0o").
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
