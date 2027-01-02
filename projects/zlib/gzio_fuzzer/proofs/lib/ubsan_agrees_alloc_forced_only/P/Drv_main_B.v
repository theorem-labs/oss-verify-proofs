(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Drv_main_B.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 2 of its 595 lines of code are new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool Permutation Strings.String.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget Target Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue InitMem Layout Exit Startup Stdio_iface Printf_lib Printf_stdio_iface Zlib_iface Driver_iface Drv_kit Drv_facts Drv_main_defs Drv_main_A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Drv_sys F_memcpy Str_cpy.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Drv_main_B () := KReplay.lz_vm "##c%I47Corelib4Init9Datatypes4list00!sF=prod!sF/7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!u?<6option00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1P=Drv_main_defs4BASE!tL25Logic3and!tEl3Lib5Frame3stk!s{oImage5psegs!vAz2LOC56Stdlib6ZArith6BinInt1Z3addC!y]@;bv_unsigned!yd>Z03!v4n3Mem7mem_inv!v4z5ESTAT!t'j7M!s9$P;R!s/%Tree8rauxv_o!yDk1P6Layout9ssp_cell!yGm3Rnd8rr_guard!s|l:Zlib_iface:lx_statics!y=r8bytes_at!u,l7Startup6img_at!#3c+5Lists7ListDef6Forall00C;!vNk!z_+B<WithCeiling04CTXB4WOKE!#4|s5munch!s}uwmono!v7~!v7-8sp_facts!#5;;2le!#4h?!#;%G1!#9[72eq00!tG<6modulo!tK@1!wCn7!v7&=!sD%c!s4%!|#mDrv_kitA!sI$_on_of_!yWo!t1,8!t1'!zYt7outsid!y$-!#>r21!zv~!zv-;ESTAT!sd%!#;&y:estat_addr!uJ~!uJ-<WOKE_!w$&C4!{}&9micromega9SatDivModCZ_mod_nonneg!s,&!|V<7div_modC!wz8not!#@n<mul!sC=div!sC<=mod_pos_boundK!~[;1!#Fx;:comparison!#HV-!sL>2!#4p=t!tP84True!#3Io9LiaTuning9zify_done!u3<!#L4$1I!xW5:ZM!s1';!uB%!te$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#O><uni!t\?4kind01!t|F6!sJF5!sJF4K!ulL!te77EnvRing5PExpr!sI8!st13Op2!xW8!sp22K!vbA!t8J5!t8E3!t8<!#Qs&2!vfF3!sJF7!yM<8B!sJ&!sH6!|Z-CZ!sT$Checker_sou!z&?bool!#4%=!sF%1!t@A=!t@0!sR6!|r&4f!{]5!#5|%or!#X73!s@%5False!#TRk!#NC&:!#NC%Rep6RERRNO!#@,s>!#OB&!sR%K!un;1!uQ}:RAUXV_CELL!uUt?!#Pp'!#@,q!#Ce'ssp!#?}$!t$s@!#Pw+!u2{lxs!u2y>!#R%&!u0&!#Ju;of_natC!#4e;length!sf34Znat5Nat2Z9is!#BR%".
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.
Notation pph := Src_zlib_gzio_fuzzer_repro.M.phdrs.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Lemma implM_unfold__ : forall {St A : Type} (segs : list LinuxProcessSemantics.LinuxProcessSem.MemImageType.Segment)
  (c : @OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Monad.M St A) (s : St)
  (Q : A -> St -> LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.machine_state -> Prop) ms,
  OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Monad.implM segs c s Q ms ->
  OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ITree.impl segs (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.Nodes.at_node segs) (c s)
    (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ITree.epost (fun p => Q (fst p) (snd p))) ms.
Proof. intros St A segs c s Q ms H. exact H. Qed.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Definition S_OOM : Z := 0x10350.    Definition s_oom : list Z := (str "cli: out of memory"%string ++ [10])%list.
Definition S_SHORT : Z := 0x106aa.  Definition s_short : list Z := (str "cli: input shorter than header"%string ++ [10])%list.
Definition S_OVER : Z := 0x103e1.   Definition s_over : list Z := (str "cli: config_len overruns input"%string ++ [10])%list.
Lemma s_oom_ro : ro_bytes_b psegs S_OOM (to_bytes s_oom) = true. Proof. vm_compute. reflexivity. Qed.
Lemma s_short_ro : ro_bytes_b psegs S_SHORT (to_bytes s_short) = true. Proof. vm_compute. reflexivity. Qed.
Lemma s_over_ro : ro_bytes_b psegs S_OVER (to_bytes s_over) = true. Proof. vm_compute. reflexivity. Qed.

Lemma rodata_bytes : forall m A (s : list Z),
  mem_inv psegs m -> ro_bytes_b psegs A (to_bytes s) = true -> 0x10000 <= A -> A + zlength s <= 0x60000 ->
  bytes_at psegs m A (to_bytes s).
Proof.
  intros m A s MI RO LO HI. apply ro_bytes_at; [exact MI| lia| rewrite to_bytes_length; unfold zlength in HI; lia| apply (ro_bytes_b_sound psegs); exact RO].
Qed.

Lemma str_range : forall s, Forall (fun c => 0 <= c < 256) (str s).
Proof.
  intros s. unfold str. induction (list_ascii_of_string s) as [|a l IH]; cbn; constructor; [| exact IH].
  pose proof (Ascii.N_ascii_bounded a). lia.
Qed.
Lemma lit_range : forall s, Forall (fun c => 0 <= c < 256) (str s ++ [10]).
Proof. intros s. apply Forall_app. split; [apply str_range| constructor; [lia| constructor]]. Qed.

Lemma map_unsigned_range : forall bs : list byte, Forall (fun c => 0 <= c < 256) (map bv_unsigned bs).
Proof.
  induction bs as [|b bs IH]; cbn; constructor; [| exact IH].
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

Lemma implM_of_enode : forall {A} (n : node) (pl : resp -> option A) (P : A -> machine_state -> Prop) (s : PState) ms,
  impl psegs (at_node psegs) (enode n pl) (epost P) ms ->
  implM psegs (msys n pl) s (fun a s' ms' => P a ms' /\ s' = s) ms.
Proof.
  intros A n pl P s ms H. unfold implM, msys, enode in *. cbn in *.
  eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
  intros rsp. specialize (Hk rsp). destruct (pl rsp) as [a|]; cbn in *; [|exact Hk].
  eapply evt_mono; [exact Hk|]. intros ms2 HQ. cbn. auto.
Qed.

Lemma rw_cells_CB0 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [CB 0%nat []].
Proof.
  intros m A H. split; [split|].
  - cbn. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes app]. apply bytes_at_nil. exact H.
  - cbn [cells_size csize Nat.add]. split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.

Lemma shiftr26_zero_iff : forall a, 0 <= a -> Z.shiftr a 26 = 0 <-> a < 67108864.
Proof.
  intros a Ha. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 26) with 67108864.
  split; intros H; [| apply Z.div_small; lia].
  destruct (Z.lt_ge_cases a 67108864) as [L|G]; [exact L|]. exfalso.
  pose proof (Z.div_le_mono 67108864 a 67108864 ltac:(lia) G) as M. rewrite Z.div_same in M by lia. lia.
Qed.

Lemma lb_remove_second : forall p b1 b2, blk_id b2 = p -> List.NoDup (map blk_id [b1; b2]) -> lb_remove p [b1; b2] = [b1].
Proof.
  intros p [[p1 A1] n1] [[p2 A2] n2] E ND. cbn [blk_id fst] in E. subst p2. cbn [map blk_id fst] in ND.
  inversion ND as [|x l NI _]; subst.
  unfold lb_remove. cbn.
  destruct (bptr_eqb p1 p) eqn:E1; cbn.
  - exfalso. apply bptr_eqb_eq in E1. subst p1. apply NI. left. reflexivity.
  - replace (bptr_eqb p p) with true by (symmetry; apply bptr_eqb_eq; reflexivity). cbn. reflexivity.
Qed.

Section CTXB.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid : word) (TID : Z).
  Notation usp0 := (bv_unsigned sp0).
  Notation LO' := (LO sp0).
  Notation BASE' := (BASE sp0 argv envp uid TID).
  Hypothesis VSP : valid_sp sp0.
  Hypothesis CEIL : ceil_ok sp0.
  Hypothesis HT : 0 < TID < 4194304.

  Lemma sp_facts : 0x7fff80000000 <= usp0 <= 0x800000000000 /\ usp0 mod 16 = 0 /\ alloc_ceiling <= LO' /\ LO' + 6144513 = usp0 /\ 0x5efa0 <= LO'.
  Proof. destruct VSP as (A & B & C). unfold ceil_ok in CEIL. unfold LO, sp_window_lo, sp_window_hi, stack_max_size in *. repeat split; lia. Qed.

  Definition EXTRA (mm : mem) (s : PState) : Prop :=
    stdout_file mm (ps_so s) /\ stderr_wfile0 mm /\ zl_statics mm /\ rdrv_statics mm.

  Definition extra_addr (a : Z) : Prop := stdout_addr a \/ stderr_addr a \/ zls_addr a \/ drv_addr a.

  Lemma stderr_wfile0_agree : forall (P : Z -> Prop) m m',
    agree_on P m m' -> (forall a, stderr_addr a -> P a) -> stderr_wfile0 m -> stderr_wfile0 m'.
  Proof.
    intros P m m' AG HP (flags & mode & e & wend & tail & F1 & F2 & F3 & F4).
    exists flags, mode, e, wend, tail. split; [| split; [exact F2| split; [exact F3| exact F4]]].
    eapply rw_cells_agree; [exact AG| exact F1|]. intros a Ha. apply HP. unfold stderr_addr. unfold file_cells in Ha. cbn in Ha. lia.
  Qed.

  Lemma EXTRA_agree : forall (P : Z -> Prop) m m' s s',
    agree_on P m m' -> (forall a, extra_addr a -> P a) -> ps_so s' = ps_so s -> EXTRA m s -> EXTRA m' s'.
  Proof.
    intros P m m' s s' AG HP ESO (X1 & X2 & X3 & X4). unfold EXTRA. rewrite ESO.
    split; [eapply stdout_file_agree; [exact AG| intros a Ha; apply HP; left; exact Ha| exact X1]|].
    split; [eapply stderr_wfile0_agree; [exact AG| intros a Ha; apply HP; right; left; exact Ha| exact X2]|].
    split; [eapply zl_statics_agree; [exact AG| intros a Ha; apply HP; right; right; left; exact Ha| exact X3]|].
    eapply rdrv_statics_agree; [exact AG| | exact X4]. intros a Ha. apply HP. right; right; right. exact Ha.
  Qed.

  Lemma ESTAT_agree : forall (P : Z -> Prop) m m', agree_on P m m' -> (forall a, estat_addr a -> P a) -> ESTAT TID m -> ESTAT TID m'.
  Proof.
    intros P m m' AG HP (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13). unfold ESTAT, RGOT_LLVMINIT in *.
    Ltac tre AG HP A := eapply rw_cells_agree; [exact AG| exact A| intros a Ha; apply HP; unfold estat_addr; cbn in Ha; lia].
    split; [tre AG HP A1|]. split; [tre AG HP A2|]. split; [tre AG HP A3|]. split; [tre AG HP A4|].
    split; [tre AG HP A5|]. split; [tre AG HP A6|]. split; [tre AG HP A7|]. split; [tre AG HP A8|].
    split; [tre AG HP A9|]. split; [tre AG HP A10|]. split; [tre AG HP A11|]. split; [tre AG HP A12| tre AG HP A13].
  Qed.

  Definition base_addr (a : Z) : Prop := estat_addr a \/ lxs_addr a \/ usp0 <= a.

  Lemma BASE_heap : forall LB m m' s' LB', BASE' m -> rheap_pres LB (usp0 + -128) m m' ->
    mem_inv psegs m' -> stk psegs m' LO' (usp0 + -128) -> rauxv_ok m' usp0 -> RHEAP s' LB' m' -> BASE' m'.
  Proof.
    intros LB m m' s' LB' (ST & MI & ES & AUX & SSP & LXS & IMG) HP MI' ST' AUX' HP'.
    pose proof (agree_of_heap_pres _ _ _ _ HP) as AG.
    split; [exact ST'|]. split; [exact MI'|].
    split. { eapply ESTAT_agree; [exact AG| | exact ES]. intros a Ha. right; left.
             unfold estat_addr, ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP in *. lia. }
    split; [exact AUX'|]. split; [exact (RHEAP_ssp _ _ _ HP')|].
    split. { eapply lx_statics_agree; [exact AG| | exact LXS]. intros a Ha. right; left.
             unfold lxs_addr, LX_GOT_STDERR, LX_STDERR_PTR, ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP in *. lia. }
    eapply bytes_at_agree; [exact AG| exact IMG| intros a Ha; left; lia].
  Qed.

  Lemma EXTRA_heap : forall LB m m' s s', rheap_pres LB (usp0 + -128) m m' -> ps_so s' = ps_so s -> EXTRA m s -> EXTRA m' s'.
  Proof.
    intros LB m m' s s' HP ESO. apply (EXTRA_agree _ _ _ _ _ (agree_of_heap_pres _ _ _ _ HP)); [| exact ESO].
    intros a Ha. right; left.
    unfold extra_addr, stdout_addr, stderr_addr, zls_addr, ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI, ZH_STATICS, ZL_MREPL, drv_addr, RINIT_FLAG, RATX_FIN, ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP in *. lia.
  Qed.

  Definition WOK (iv : Z * Z) : Prop :=
    (LO' <= fst iv /\ snd iv <= usp0 + -128) \/ (fst iv = RMallocRep.RERRNO /\ snd iv = RMallocRep.RERRNO + 4)
    \/ (snd iv <= alloc_ceiling /\ (snd iv <= 0x10000 \/ 0x60000 <= fst iv))
    \/ (fst iv = RSTAGE /\ RSTAGE <= snd iv <= RSTAGE + 65536).
  Definition WOKE (iv : Z * Z) : Prop := WOK iv \/ (fst iv = RSTDERR /\ snd iv = RSTDERR + 232).

  Lemma WOK_WOKE : forall W, Forall WOK W -> Forall WOKE W.
  Proof. intros W H. eapply Forall_impl; [| exact H]. intros iv Hiv. left. exact Hiv. Qed.

  Lemma WOKE_outside : forall W a, Forall WOKE W ->
    (usp0 + -128 <= a \/ (0x10000 <= a < 0x60000 /\ ~ (RMallocRep.RERRNO <= a < RMallocRep.RERRNO + 4) /\ ~ (RSTDERR <= a < RSTDERR + 232)
                          /\ ~ (RSTAGE <= a < RSTAGE + 65536))) -> outside W a.
  Proof.
    pose proof sp_facts as SF. unfold LO in *.
    induction W as [|[lo1 hi1] W IH]; intros a HW Ha; cbn; [exact I|].
    inversion HW as [|x l H1 H2]; subst. split; [| apply IH; assumption].
    unfold WOKE, WOK, LO, RMallocRep.RERRNO in H1. cbn [fst snd] in H1. unfold RMallocRep.RERRNO in Ha. lia.
  Qed.

  Lemma WOK_outside : forall W a, Forall WOK W ->
    (usp0 + -128 <= a \/ (0x10000 <= a < 0x60000 /\ ~ (RMallocRep.RERRNO <= a < RMallocRep.RERRNO + 4) /\ ~ (RSTAGE <= a < RSTAGE + 65536))) -> outside W a.
  Proof.
    pose proof sp_facts as SF. unfold LO in *.
    induction W as [|[lo1 hi1] W IH]; intros a HW Ha; cbn; [exact I|].
    inversion HW as [|x l H1 H2]; subst. split; [| apply IH; assumption].
    unfold WOK, LO, RMallocRep.RERRNO in H1. cbn [fst snd] in H1. unfold RMallocRep.RERRNO in Ha. lia.
  Qed.

  Lemma BASE_munch : forall W m m', BASE' m -> Forall WOKE W -> munch W m m' -> wmono psegs m m' ->
    mem_inv psegs m' -> stk psegs m' LO' (usp0 + -128) -> BASE' m'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_Drv_main_B ()) [] "#$g:p%1p%2p%3p'2g0000S10g000Pg0010S11Q11O2S12O1g001NS13g0021S14g002OS15Q!s%1g0034S16O1O1S17O1S18O1S19!s7%:O1S1;!st$3YQ13Q14Q18!sB%<O1pB1!tS$=Q1=g004;S1>p,4CE__p,4RN__p,3sp0p,4argvp,4envpp,3uidp,3TIDf1O8g005WS1?g0062S1@g007GS1Af2g008^S1B!sl%!tU$:8S1Cg00:UQ1;!s>&2S1Dg00;?!uJ$!u&$EO1S1FO2S1GO4Q!t&$;]S1HQ1Af2O2!s8%=4S1I!tV&!s;+>QS1J!u;1f2Q1D!sm'@5S1K!ti$AOS1L!sI&O1!sf'BeS1Mf!wH%DDS1N!tA$Q!tp$E\!v-?!so%5S1OO4O2!s$'g00G4S1PQ1!s1$US1Qf4O3g00I@S1Rf5f4f3!s6$JWS1SQ1Af5f4O3Q!uc%5O2S1TQ1@Q1Af6Q!vj,Q!v8%!wvS7O8!xd%!s+;f0!t;&4!t;5?Q1T!s+$!w<'5!vT$Q!w745!w7'Q1Kf5Q!w,3Q1Mf5O1Q!v{%5Q1DQ!vS1!sJ$!uv$6!s3&!t@'6!t@:6!t@/6!t@86!t@+6!t@3Q!wf$Q1Qf8O3Q1Rf9f8f7O3Q!wW%9!s=%!t_$9O2!v?&:!wTe;!wTG!tE$8!u~29!u~:9!u~/9!u~89!u~+9!u~5!t1-:!t1::!t1/:!t18:!t1+:!t11!w/,<!w/%=f<f;!w/+=!s=%!uh$=!w/+>!w/e?!w/G!uo'<!uo:=!uo/=!uo8=!uo+=!uo3!sw6>!sw/>!sw8>!sw+>!sw/!vf,@!vf%Af@f?!vf+A!s=%!vf$A!vf+B!vfeC!vfG!u]3@!u]/A!u]8A!u]+A!u]1!sZ$B!sZ8B!sZ+B!sZ,!v7,D!v7%EfDfC!v7+E!s=%!v7$E!v7+F!v7eG!v7GKfD!u@8E!u@+E!u@/!sB$F!sB+F!sB'!uZ,H!uZ%IfHfG!uZ+I!s=%!uZ$I!uZ+J!uZeK!uZGMfH!u$+I!u$5K!u$%LfKfJ!u$+L!s=%!u$$L!u$+M!u$3g00Kn!v5$?g00M]S1Ug00N9S1VQ!#AP3!s%ng00NWS1WQ!s%N!#Bp%X!s,%YO1!s$wQ1DO2Q1U!w,$!uz~!s%CE!ti5S1ZO1!s$b!#CZ'O<S1[Q11g00OV!uc'9O1S1\O2S1]g00P6S1^O3!y4$Ug00PT!{C&O1!y]-!|d&[Q11Q1C!yv0V!w}$!uX;W!s54W!s;'!s2/!xd$O1S1_O1S1`O1S1aO1S1b!u`B1!ti%DO3!x<$V!tN:!yz2!s8%!t4$c!sk%S1d!t+9!uz0O!#Eq+R5fQfPfOf4f3O5g00SX!w-%U2S1efRf0O2i201apB0120fPfOO3g00VKS1f!}^&P!#DW7!~'$PO2S1g!s6$!#<K&!s9$h!#;U7PQ1DO4S1i!#8E%P!#6'0S1j!#5j%P!#3h'P!#3h&S1kO2S1lO2S1mO2S1nO2S1oO2f2Q1fQ1gQ1of3!s1$hQ1ng00Vf!xt$efSf0O2!uV%S1p!v-$0!u{%XXf!#K|$Z:S1qfTf1f8g00[m!tD$!z:$r!ww$^!}@,^!s?$!s1']O2S1s!#5z-S1tg00\^!si,ug00]?S1v!zW'\Q1^O3O1!s6'DQ1Cg00]XQ1\g00^5!sb'O2!t0$O3!t%'wg00^R!sE%g00_9S1xg00_Sg00`9!x`$`_S1y!tu'eO3S1z!vt$sQ1yQ1]!s~&S1{g00a;g00aW!ty,|eS1}Q1|p-!v@&c6S1~g00cVS2!xm$0Q2!vQ%dBS21!sK%d`S22Q11f1O2f1g00e>S23Q11O1O4S24g00e\S25!s8$g00f:S26g00f^S27!s;'gIS28g00ghS29Q29g00hHS2:g00hhS2;Q!sQ&Q28Q!sG$Q!sB$iLS2<!sB:j0S2=!sB;TS2>!u5%k?S2?!wO$V!~p=!}Z/5Q!#8?-S2@!s,%A!}I1S2B!wW$kbS2Cg00lIS2D!t5$!#3O%2S2EO4g00llS2FO7Q!t{9Q!tv$Q2Eg00mLS2GQ!t|3!#34,!tS5HO2S2IO4Q2FO7O7Q!vh9Q!vc9!taB!vT5!t\/!vK+!#4b%S2J!s/'K!tp/LO2S2MQ2CQ2E!tv&!v%CQ2Gg00n3S2N!s7$M!tZ-7O1S2OO2S2PO3!un~!un3!wO1!s205Q1_!uf,QO1S2R!s2%SO1S2TO!wz2UO2S2V!v0SQ!v'&V!to'\O2!ux~!ux2W!ux45Q2Q!uL/W!u[1XO2!uXU!z0:!t&3YO2!un~!un6!xb25Q!#>Q$S2ZO1S2[O!xO2\!s,%]!uy`WQ!sn'^O2S2_!{R~!{R6!s%$2S!tO%`!uU1a!xIo`O1S2!#B?,S2cO2S2d!xO~!xO9!#521!s5%c!tg/e!s/'fO1S2g!sA/h!v1ofO!w50i!{T~!{T5!{N-!ug'!t]1j!uak!v`1k!u\~!u\2!~+1!}u,S2l!t`/m!u_iWQ!s}1n!u_~!u_5!uh/5Q2!#O<,S2o!s3/p!udl!s}0q!z{~!z{4!#3N0rO2S2s!#<UZs!t1-8O1S2tO2S2u!#?Z~!#?Z3!#?N1!s2+a!u[,v!uh,!s;,wO2S2x!up[xQ!u]2!#Azq!wq%@!u/7yO2S2z!u/[z!u/1!s$;g00nVS2{Q29O1Q!#KA;o8S2|!sB7f3O6S2}!v6<!vM`ZO1S2~O2S30!#9Gi!s%J!#^3&!s$ES31!~3-S32Q!#Na;o\S33!vDmI!v10S34!y3NIQ!#JO,S35O7O6!tT;!u&o!#<S:!s2'!}x836O2S37!ue28!ueM37!#@z<X!t919!#Je,S3:!v6$!uwo_!u<2;!w{N_Q30!tk-<O7O6!}}'S3=O8g010@!st,:O2S3>g010bf0f2Q1xg011TS3?g0124S3@O2Q1[Q!s6%Tf0f2O2Q3@O3dg013@!vP$^f1O3O4S3Ai214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__p!s4%5!#Yi&13_S3B!#cn$Q2Bf0O2Q1yf0Q2HO!tZ$!sB+L!sB,1CQ2LQ2O!#t:%!sJ,U!sJ1U!#[E%!sJ0X!t2-Y!sB2]!sB-^!sB2a!sB-c!sB2h!sB-i!sB2j!sB-k!sB2m!sB-n!sB2p!sB-q!sB2r!u^1rQ2t!u^4w!sJ1w!sJ,!sG&y!sG1y!sG+!s$;Q3Bf!sd%!sg%~f1!sg%1Q31O2O2S3C!sE-Hf1O2S3D!sH%1CQ2H!wz$S3EO2S3FO2g0149S3G!#`~$!sa,36!sa%H!sa+36Q39O2S3IO2S3JO2S3KQ!s_0UQ2^!s\%L!t?,^Q!#92$MO2S3NO2S3O!s\+!uL'S3P!#cW'124!s+$5f0Q1UQ1Gf6O2S3Qf6f5O3S3Ri267__arith!{J$6!w7$!sP$!$+k&!v:'!s6$yf5!v:&!s?$v!v:,!sE,E!tV$1!sG036!sG-I!sG'!se+^!sD-M!sD%!uE,Sei272H1!to$7i282H0!s2$8i291H!s1$9i2:6__sat!sM%:!u>,!vb$TQ1?Q!x<&!tD&g014VS3U!xc,1CQ3U!}=+!u8+3K!tz%3O!td'S3VO2S3WeO4i2;2H!#kE$;!#kK%DO6Q1fQ1iQ1mg0167!#jf0Q!#i;$Q1Df0Q11!tt$Df0O2S3XQ!#i=+17WS3YQ3TQ3VQ1rQ1t!sS$1Q1~Q!#fJ-Q2!s<$!#f@$2O2f1Q!#f;+3ZQ!#f6%Q26!#8&U!#cw$!yJ$[!#851\Q!#B@'!si@!#:M$[!#:M&FO2O3!sq2]O8Q3>Q3A!#7-$!#6z$!#6q$!#6i&<4__x!#lt$<!u~'Uf0!xK%^!vb$Cf!t,%f!wg$_!{j4<f0f3Q1Df2O3!{R%!y@%O3O4!x-/!t&$!y7&81S3`!#3]/3`!#3~,!ws&!we%p-0!s%+!wn84!wRD!#HWqWQ!#f1&!#>N-aO2S3b!#HRY3b!#J[2!#H5?Q!#Gm<!#E,;!#@'R!#I:84O6S3cQ!#D6o!t895O6S3dQ!#B8X!sy96O6S3eQ!#AF0!|3C!#?n$i2=4__p!|9%=i2>4__p!sH%>i2?4__p!sP%?!zn4!#7O$a!{U1a!#<y-!#;t$!#;[&f3Q3FO2!#:U0?f4Q3J!s<1f5Q3N!s9-!#8%&!#:E4!s+$=!s+$>!s+$?!#:W$2^f3O2!#9?%!s0&2H!s0'1Gf3O2f3f2O6!~8/Q3We!~:1f@O:Q1fQ1jQ1lg019V!#74'!#zi+!#yU%1;7f!}v$!~D0Q1uQ1wQ1zQ1{Q!#vk,!~MW!#`y~!#`y%5Q!#n]33fO2S3g!~_[g!#V<xWQ!#s\/3hO2S3i!ts[i!#V$2!#4V'3=!|VI!xD&!#EU'3f!{~1f!#EU23h!sG1h!#EU,Q!#Bq6Q3R!zk%Q3Se!s0$7!s+$8!s+$9!{%<<O7!{%$!$&F%kg01<QQ!$%P/1>3!zyK!#:Qb!{&nd!#[^Zd!#]g~!|Y/R!|Y1!zj'jO2S3k!zj[k!zj<!#<B~!#<B?34Q3c!#<#l38Q3d!#;dU3;Q3e!#;IT!#;A$!#;9$!#;18!#Pc+c!#PB0c!~44j!~41j!~40!#;W1Q3Df3!#;W3Q3Hf4!s<23Lf5!#;W]yf6Q3M!tf%6Q3I!s0+EO2Q!#OD%6!#3cW8O6g01?M!#Kk+Q1Of0f7!|+$?Q3X!v&+1Dg01@mg01AMQ1<Q1OO2S3lO1S3mO2S3!#UV$!#41'!#L:&g01AmQ3lO!#Lh$^Q3mO2!#Gh'Q!#LR8!#L6E!yY:\!{0$!#8M+]!yZH<!#8S/!uq&^!#\;$!#Jx5!wr%!w`%4Q3nO2f4Q1Df3O4!wL%!w6%i2@4cstr!s4$@!#K>2O8O4!s$,i2A2AG!sP$A!$IATOO8ei2B2SF!sh$Bi2C3ST'!t7$Ci2D3MI!s3%Di2E2WM!s2$Ei2F2MU!s2$Fi2G2HW!s2$Gi2H3IMG!s3$Hi2I3LXS!s3$If1f0O2n200100001012!s/$00!sF$9i2J3SSP!s3$J!sSEK3AUX!s3$K!sSEL2E!tT%L!sR+1!sR;M2MI!s2$M!sREN2ST!s2$N!sREO2m!vf%Oi2P1m!s1$Pi2Q1!vX%Qo").
Qed.

  Lemma EXTRA_munch : forall W m m' s s', Forall WOK W -> munch W m m' -> wmono psegs m m' -> ps_so s' = ps_so s -> EXTRA m s -> EXTRA m' s'.
  Proof.
    intros W m m' s s' HW MU WM ESO. apply (EXTRA_agree _ _ _ _ _ (agree_on_of_munch _ _ _ MU WM)); [| exact ESO].
    intros a Ha. apply WOK_outside; [exact HW|].
    unfold extra_addr, stdout_addr, stderr_addr, zls_addr, ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI, ZH_STATICS, ZL_MREPL, drv_addr, RINIT_FLAG, RATX_FIN, RMallocRep.RERRNO in *. lia.
  Qed.

  Lemma EXTRA_stdio : forall W m m' s s', Forall WOKE W -> munch W m m' -> wmono psegs m m' -> ps_so s' = ps_so s ->
    stderr_wfile0 m' -> EXTRA m s -> EXTRA m' s'.
  Proof.
    intros W m m' s s' HW MU WM ESO SE' (X1 & X2 & X3 & X4). pose proof (agree_on_of_munch _ _ _ MU WM) as AG.
    unfold EXTRA. rewrite ESO.
    split; [eapply stdout_file_agree; [exact AG| intros a Ha; apply WOKE_outside; [exact HW| unfold stdout_addr, RMallocRep.RERRNO in *; lia]| exact X1]|].
    split; [exact SE'|].
    split; [eapply zl_statics_agree; [exact AG| intros a Ha; apply WOKE_outside; [exact HW| unfold zls_addr, ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI, ZH_STATICS, ZL_MREPL, RMallocRep.RERRNO in *; lia]| exact X3]|].
    eapply rdrv_statics_agree; [exact AG| | exact X4]. intros a Ha. apply WOKE_outside; [exact HW|]. unfold drv_addr, RINIT_FLAG, RATX_FIN, RMallocRep.RERRNO in *. lia.
  Qed.

  Lemma RHEAP_munchW : forall s LB W m m', Forall WOKE W -> munch W m m' -> wmono psegs m m' ->
    (forall iv, In iv W -> snd iv <= alloc_ceiling -> (snd iv <= 0x10000 \/ 0x60000 <= fst iv) ->
                exists b, In b LB /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) ->
    RHEAP s LB m -> RHEAP s LB m'.
  Proof.
    intros s LB W m m' HW MU WM HB HP. pose proof sp_facts as SF. unfold LO in *.
    eapply RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
    apply Forall_forall. intros [lo1 hi1] Hin. pose proof (proj1 (Forall_forall _ _) HW _ Hin) as H.
    unfold WOKE, WOK, rclient_write_ok, RMallocRep.RERRNO, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP, LO in *. cbn [fst snd] in *.
    destruct H as [[H|[H|[H|H]]]|H]; [left; lia| right; left; lia| right; right| right; left; lia| right; left; lia]. apply (HB (lo1, hi1)); [exact Hin| cbn; lia| cbn; lia].
  Qed.

  Lemma MFRAME_heap : forall LB m m' pd a b c d, rheap_pres LB (usp0 + -128) m m' -> MFRAME sp0 argv m pd a b c d -> MFRAME sp0 argv m' pd a b c d.
  Proof. intros LB m m' pd a b c d HP FR. unfold MFRAME in *. eapply rheap_pres_rw_cells; [exact HP| exact FR| left; cbn; lia]. Qed.
  Lemma MFRAME_munch : forall W m m' pd a b c d, Forall WOKE W -> munch W m m' -> wmono psegs m m' -> MFRAME sp0 argv m pd a b c d -> MFRAME sp0 argv m' pd a b c d.
  Proof.
    intros W m m' pd a b c d HW MU WM FR. unfold MFRAME in *. eapply rw_cells_agree; [eapply agree_on_of_munch; [exact MU| exact WM]| exact FR|].
    intros x Hx. cbn in Hx. apply WOKE_outside; [exact HW| left; lia].
  Qed.

  Lemma at_exit_intro : forall (code : Z) (s : PState) (LB : list block) (SP : Z) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo SP -> lo <= SP - 176 -> 0x60000 <= lo -> 0 <= SP < 2^64 ->
    ESTAT TID m -> RHEAP s LB m -> stdout_file m (ps_so s) -> stderr_file m -> mem_inv psegs m -> rdrv_statics m ->
    at_exit ps_so code s (MS (mkR ra (wz SP) (wz 0x10800) (wz RATP) t0 t1 t2 s0 s1 (wz code) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                              F (wz 0x243fc) fc None m (seg_rom psegs)).
  Proof.
    intros until lo. intros ST LOS LOLO SPR (E1 & E2 & E3 & E4 & E5 & E6 & E6b & E7 & E8 & E9 & E10 & E11) HP SOF SEF MI ATX.
    destruct (RHEAP_libc_head _ _ _ HP) as (cdt & thr & sec & tm1 & LC).
    pose proof (RHEAP_ssp _ _ _ HP) as [G1 G2]. unfold got_ssp, ssp_guard in G1, G2.
    unfold at_exit. cbv delta [MallocRep.wz] in *.
    do 31 eexists. exists F, fc, m, lo, TID, (Z_to_bv 64 0x3ea08), (Z_to_bv 64 0x3ea08), (Z_to_bv 64 0x3ea08), (Z_to_bv 64 0), rr_guard.
    exists cdt, thr, sec, tm1.
    split; [reflexivity|]. rewrite !unsigned_lit by lia. split; [exact ST|]. split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|].
    split; [exact E5|]. split; [exact E6|]. split; [exact E6b|]. split; [exact ATX|]. split; [exact LC|]. split; [exact E7|]. split; [exact E8|]. split; [exact E9|]. split; [exact E10|].
    split; [exact SOF|]. split; [exact SEF|]. split; [exact G1|]. split; [exact G2|]. split; [exact MI|].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact HT|]. lia.
  Qed.
End CTXB.

Section B.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid : word) (arg0 arg1 : list byte) (TID : Z) (PAD : list byte) (S4 S5 S6 S7 S8 S9 S10 S11 : word).
  Hypothesis VSP : valid_sp sp0.
  Hypothesis CEIL : ceil_ok sp0.
  Hypothesis VARGV : valid_argv argv.
  Hypothesis VENVP : valid_envp envp.
  Hypothesis GEOM : launch_ok run_la sp0 (ed_top run_draw) argv envp run_execfn.
  Hypothesis EARGV : argv = [arg0; arg1].
  Hypothesis HT : 0 < TID < 4194304.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.
  Hypothesis FPR : @fprintf_diag_stmt PState.
  Hypothesis FWX : fwritex_stderr_stmt.
  Hypothesis SWF : stdio_write_flush_stmt.
  Hypothesis FWR : @fwrite_diag_stmt PState.

  Notation usp0 := (bv_unsigned sp0).
  Notation LO' := (LO sp0).
  Notation BASE' := (BASE sp0 argv envp uid TID).
  Notation EXTRA' := EXTRA.
  Notation FRAME' mm := (MFRAME sp0 argv mm PAD S7 S6 S5 S4).
  Notation IMGB := (img_at sp0 argv envp uid).

  Notation GST pc x1 t0 t1 t2 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 (Z_to_bv 64 (usp0 + -128)) (Z_to_bv 64 0x10800) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 2) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 S8 S9 S10 S11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom psegs)).

  Lemma IMGB_bound : usp0 + Z.of_nat (length IMGB) <= 2^64.
  (* by img_at_end; the hypothesis list is the old one plus GEOM, so the lemmas over it
     keep their argument lists *)
  Proof using VSP VARGV VENVP GEOM.
    destruct (img_at_end sp0 argv envp uid GEOM) as [IME TW]. lia.
  Qed.

  Lemma exit2_tail : forall (s : PState) (LB : list block) (x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (mm : mem),
    stk psegs mm LO' (usp0 + -128) ->
    ESTAT TID mm -> RHEAP s LB mm -> stdout_file mm (ps_so s) -> stderr_file mm -> mem_inv psegs mm -> rdrv_statics mm ->
    evt psegs (at_exit ps_so 2 s) (GST 0x166ac x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 t3 t4 t5 t6 F fc mm).
  Proof.
    intros until mm. intros ST ES HP SOF SEF MI ATX. pose proof (sp_facts sp0 VSP CEIL) as SF. unfold LO in *. try (pose proof alloc_ceiling_range as CEIL_RANGE).
    zstep. zstep.
    replace (ret_pc (Z_to_bv 64 0x166b4)) with (Z_to_bv 64 0x166b4) by (symmetry; rpc).
    apply evt_done. eapply (at_exit_intro TID HT 2 s LB); [exact ST| lia| lia| lia| exact ES| exact HP| exact SOF| exact SEF| exact MI| exact ATX].
  Qed.

  Lemma fprintf_exit : forall (d : diag_msg) {R} (K : M PState R) (Q : R -> PState -> machine_state -> Prop) (s : PState) (LB : list block)
      x1 t0 t1 t2 x9 (a1v a2v : word) x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (mm : mem),
    diag_args d mm a1v a2v LO' (usp0 + -128) ->
    BASE' mm -> RHEAP s LB mm -> EXTRA' mm s -> frm0 fc ->
    (forall ms', at_exit ps_so 2 s ms' -> implM psegs K s Q ms') ->
    implM psegs (s_diag d ;;; K) s Q
      (GST 0x16684 x1 t0 t1 t2 x9 (Z_to_bv 64 RSTDERR) a1v a2v x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 t3 t4 t5 t6 F fc mm).
  Proof.
    intros until mm. intros DA BA HP EX FRM HK.
    pose proof (sp_facts sp0 VSP CEIL) as SF. unfold LO in SF. try (pose proof alloc_ceiling_range as CEIL_RANGE).
    pose proof BA as (ST & MI & ES & AUX & SSP & LXS & IMG). unfold LO in ST.
    pose proof EX as (SOF & SE & FL & IB).
    unfold implM. iprefix. zstep. apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => apply (implM_unfold__ psegs tm s Q msx) end.
    eapply implM_bind.
    { eapply (FPR d) with (lo := usp0 - 6144513) (canary := rr_guard);
        [exact FWX| exact SWF| apply stderr_wfile0_wfile; exact SE| reflexivity
        | rewrite unsigned_lit by lia; unfold LO in DA; exact DA
        | rewrite unsigned_lit by lia; exact ST
        | rewrite unsigned_lit by lia; unfold FPRINTF_DEPTH; lia| unfold GLOBALS_TOP; lia| rewrite unsigned_lit by lia; lia
        | exact SSP| exact MI| exact FRM]. }
    cbv beta. intros [] st' ms' PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & m2 & -> & MUc & WMc & MI2 & FRM2 & FEQ & ST2 & SEW & SSP2 & ->).
    rewrite !unsigned_lit in MUc by lia. rewrite !unsigned_lit in ST2 by lia.
    replace (ret_pc (Z_to_bv 64 0x16688)) with (Z_to_bv 64 0x16688) by (symmetry; rpc).
    assert (WOKW : Forall (WOKE sp0) [(usp0 - 6144513, usp0 + -128); (RSTDERR, RSTDERR + 232)]).
    { unfold WOKE, WOK, LO. constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor]. }
    assert (BA2 : BASE' m2) by (eapply (BASE_munch sp0 argv envp uid TID VSP CEIL); [exact BA| exact WOKW| exact MUc| exact WMc| exact MI2| unfold LO; exact ST2]).
    assert (HP2 : RHEAP s LB m2).
    { eapply (RHEAP_munchW sp0 VSP CEIL); [exact WOKW| exact MUc| exact WMc| | exact HP].
      intros iv [<-|[<-|[]]]; cbn [fst snd]; intros H1 H2; lia. }
    assert (SOF2 : stdout_file m2 (ps_so s)).
    { eapply stdout_file_agree; [eapply agree_on_of_munch; [exact MUc| exact WMc]| | exact SOF]. intros a Ha. apply (WOKE_outside sp0 VSP CEIL); [exact WOKW|]. unfold stdout_addr, RMallocRep.RERRNO in *. lia. }
    assert (IB2 : rdrv_statics m2).
    { eapply rdrv_statics_agree; [eapply agree_on_of_munch; [exact MUc| exact WMc]| | exact IB]. intros a Ha. apply (WOKE_outside sp0 VSP CEIL); [exact WOKW|]. unfold drv_addr, RINIT_FLAG, RATX_FIN, RMallocRep.RERRNO in *. lia. }
    pose proof BA2 as (ST3 & MI3 & ES3 & _).
    eapply implM_evt; [| intros ms'' H; apply HK; exact H].
    zstep.
    eapply (exit2_tail s LB); [exact ST3| exact ES3| exact HP2| exact SOF2| apply stderr_wfile_file; exact SEW| exact MI3| exact IB2].
  Qed.

  Lemma fwrite_exit : forall {R} (K : M PState R) (Q : R -> PState -> machine_state -> Prop) (s : PState) (LB : list block)
      x1 t0 t1 t2 x9 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (mm : mem),
    BASE' mm -> RHEAP s LB mm -> EXTRA' mm s ->
    (forall ms', at_exit ps_so 2 s ms' -> implM psegs K s Q ms') ->
    implM psegs (s_diag DOom ;;; K) s Q
      (GST 0x166a8 x1 t0 t1 t2 x9 (Z_to_bv 64 S_OOM) (Z_to_bv 64 19) (Z_to_bv 64 1) (Z_to_bv 64 RSTDERR) x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 t3 t4 t5 t6 F fc mm).
  Proof.
    intros until mm. intros BA HP EX HK.
    pose proof (sp_facts sp0 VSP CEIL) as SF. unfold LO in SF. try (pose proof alloc_ceiling_range as CEIL_RANGE).
    pose proof BA as (ST & MI & ES & AUX & SSP & LXS & IMG). unfold LO in ST.
    pose proof EX as (SOF & SE & FL & IB).
    unfold implM. iprefix. zstep. apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => apply (implM_unfold__ psegs tm s Q msx) end.
    cbn [s_diag]. change (concat pieces_oom) with s_oom.
    eapply implM_bind.
    { eapply (FWR) with (lo := usp0 - 6144513) (canary := rr_guard) (s := s_oom);
        [exact SE
        | rewrite unsigned_lit by (unfold S_OOM; lia); change (map _ s_oom) with (to_bytes s_oom); apply rodata_bytes; [exact MI| apply s_oom_ro| unfold S_OOM; lia| unfold S_OOM, s_oom, zlength; cbn; lia]
        | apply lit_range
        | unfold s_oom, zlength; cbn; lia| reflexivity| reflexivity| reflexivity
        | rewrite unsigned_lit by lia; exact ST
        | rewrite unsigned_lit by lia; unfold FWRITE_DEPTH; lia| unfold GLOBALS_TOP; lia
        | rewrite !unsigned_lit by (unfold S_OOM; lia); unfold S_OOM, s_oom, zlength; cbn; lia
        | rewrite !unsigned_lit by (unfold S_OOM; lia); unfold S_OOM, s_oom, zlength; cbn; lia
        | exact SSP| exact MI]. }
    cbv beta. intros [] st' ms' PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MUc & WMc & MI2 & ST2 & SEW & SSP2 & ->).
    rewrite !unsigned_lit in MUc by lia. rewrite !unsigned_lit in ST2 by lia.
    replace (ret_pc (Z_to_bv 64 0x166ac)) with (Z_to_bv 64 0x166ac) by (symmetry; rpc).
    assert (WOKW : Forall (WOKE sp0) [(usp0 - 6144513, usp0 + -128); (RSTDERR, RSTDERR + 232)]).
    { unfold WOKE, WOK, LO. constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor]. }
    assert (BA2 : BASE' m2) by (eapply (BASE_munch sp0 argv envp uid TID VSP CEIL); [exact BA| exact WOKW| exact MUc| exact WMc| exact MI2| unfold LO; exact ST2]).
    assert (HP2 : RHEAP s LB m2).
    { eapply (RHEAP_munchW sp0 VSP CEIL); [exact WOKW| exact MUc| exact WMc| | exact HP].
      intros iv [<-|[<-|[]]]; cbn [fst snd]; intros H1 H2; lia. }
    assert (SOF2 : stdout_file m2 (ps_so s)).
    { eapply stdout_file_agree; [eapply agree_on_of_munch; [exact MUc| exact WMc]| | exact SOF]. intros a Ha. apply (WOKE_outside sp0 VSP CEIL); [exact WOKW|]. unfold stdout_addr, RMallocRep.RERRNO in *. lia. }
    assert (IB2 : rdrv_statics m2).
    { eapply rdrv_statics_agree; [eapply agree_on_of_munch; [exact MUc| exact WMc]| | exact IB]. intros a Ha. apply (WOKE_outside sp0 VSP CEIL); [exact WOKW|]. unfold drv_addr, RINIT_FLAG, RATX_FIN, RMallocRep.RERRNO in *. lia. }
    pose proof BA2 as (ST3 & MI3 & ES3 & _).
    eapply implM_evt; [| intros ms'' H; apply HK; exact H].
    eapply (exit2_tail s LB); [exact ST3| exact ES3| exact HP2| exact SOF2| apply stderr_wfile0_file; exact SEW| exact MI3| exact IB2].
  Qed.

  Definition BUF (mm : mem) (s : PState) (bufp : bptr) (A cap : Z) (DATA junk : list byte) : Prop :=
    RHEAP s [(bufp, A, cap)] mm /\ A = ptr_addr s bufp
    /\ rw_cells psegs mm A [CB (length DATA) DATA; CB (Z.to_nat (cap - Z.of_nat (length DATA))) junk]
    /\ (65536 <= cap <= MAX_INPUT /\ exists k, 0 <= k /\ cap = 2 ^ k) /\ Z.of_nat (length DATA) <= cap /\ rblock_range A cap.

  Definition STG (mm : mem) : Prop := stk psegs mm RSTAGE (RSTAGE + 65536).

  Lemma STG_heap : forall LB mm mm', rheap_pres LB (usp0 + -128) mm mm' -> STG mm -> STG mm'.
  Proof.
    intros LB mm mm' HP SG. unfold STG in *. eapply stk_agree; [eapply agree_of_heap_pres; exact HP| exact SG|].
    intros a Ha. right; left.
    unfold ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. lia.
  Qed.

  Lemma STG_munch : forall W mm mm', munch W mm mm' -> wmono psegs mm mm' ->
    (forall a, RSTAGE <= a < RSTAGE + 65536 -> outside W a) -> STG mm -> STG mm'.
  Proof.
    intros W mm mm' MU WM HO SG. unfold STG in *. eapply stk_agree; [eapply agree_on_of_munch; [exact MU| exact WM]| exact SG| exact HO].
  Qed.

  Notation RST pc x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 P1v len fd cap x23 t3 t4 t5 t6 F fc mm :=
    (GST pc x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 P1v) (Z_to_bv 64 len) (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 RSTAGE) x23 t3 t4 t5 t6 F fc mm).

  Definition RDHEAD (fd P1v : Z) (st : rd_st) (s : PState) (ms : machine_state) : Prop :=
    exists (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (mm : mem)
           (A : Z) (DATA junk : list byte) (errv : word),
      ms = RST 0x164ac x1 t0 t1 t2 (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7 P1v (zlength (rd_content st)) fd (rd_cap st) (Z_to_bv 64 A) t3 t4 t5 t6 F fc mm
      /\ rd_content st = map bv_unsigned DATA
      /\ BUF mm s (rd_buf st) A (rd_cap st) DATA junk /\ STG mm
      /\ FRAME' mm /\ BASE' mm /\ EXTRA' mm s /\ rw_cells psegs mm RMallocRep.RERRNO [C4 errv] /\ frm0 fc.

  Definition RDBRK (fd P1v : Z) (bufp : bptr) (content : list Z) (s : PState) (ms : machine_state) : Prop :=
    exists (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x23 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (mm : mem)
           (A cap : Z) (DATA junk : list byte) (errv : word),
      ms = RST 0x16518 x1 t0 t1 t2 (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7 P1v (zlength content) fd cap x23 t3 t4 t5 t6 F fc mm
      /\ content = map bv_unsigned DATA
      /\ BUF mm s bufp A cap DATA junk /\ STG mm
      /\ FRAME' mm /\ BASE' mm /\ EXTRA' mm s /\ rw_cells psegs mm RMallocRep.RERRNO [C4 errv] /\ frm0 fc.

  Definition POSTBODY (fd P1v : Z) (r : rd_st + rd_result) (s : PState) (ms : machine_state) : Prop :=
    match r with
    | inl st' => RDHEAD fd P1v st' s ms
    | inr RdExit => at_exit ps_so 2 s ms
    | inr (RdDone b c) => RDBRK fd P1v b c s ms
    end.

  Definition rd_read_part (fd : Z) (path : list Z) (len : Z) (st1 : rd_st (ptr:=bptr)) : M PState (rd_st + rd_result) :=
    s <- mget ;;
    let buf := pstage in
    let cnt := Z.min (rd_cap st1 - len) 65536 in
    a <- msys (NRead fd buf cnt) (dec_read buf cnt) ;;
    match a with
    | RdErr _ => io_diag io (DReadError path) ;;; mret (inr RdExit)
    | RdData bs =>
        if (length bs =? 0)%nat then mret (inr (RdDone (rd_buf st1) (rd_content st1)))
        else mret (inl (mkRd (rd_buf st1) (rd_cap st1) (rd_content st1 ++ u8s_of_bytes bs)))
    end.

  Definition rd_grow_part (st : rd_st) : M PState (option rd_st) :=
    if zlength (rd_content st) =? rd_cap st then
      if MAX_INPUT <=? rd_cap st then io_diag io DTooBig ;;; mret None
      else
        nb <- raw_malloc (rd_cap st * 2) ;;
        match nb with
        | None => io_diag io DOom ;;; mret None
        | Some nb' => raw_free (rd_buf st) ;;; mret (Some (mkRd nb' (rd_cap st * 2) (rd_content st)))
        end
    else mret (Some st).

  Lemma read_loop_body_eq : forall fd path st,
    read_loop_body io raw_malloc raw_free pstage fd path st
    = (g <- rd_grow_part st ;; match g with None => mret (inr RdExit) | Some st1 => rd_read_part fd path (zlength (rd_content st)) st1 end).
  Proof. intros. reflexivity. Qed.

  Lemma rd_read : forall (fd P1v : Z) (st1 : rd_st) (s : PState) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (x23 : word) t3 t4 t5 t6
      (F : bvmap 5 word) (fc : bv 32) (mm : mem) (A : Z) (DATA junk : list byte) (errv : word),
    3 <= fd < 2^32 -> nth_error (argv_ptrs (ed_top run_draw) argv envp run_execfn) 1 = Some (Z_to_bv 64 P1v) ->
    rd_content st1 = map bv_unsigned DATA -> BUF mm s (rd_buf st1) A (rd_cap st1) DATA junk -> Z.of_nat (length DATA) < rd_cap st1 ->
    STG mm ->
    FRAME' mm -> BASE' mm -> EXTRA' mm s -> rw_cells psegs mm RMallocRep.RERRNO [C4 errv] -> frm0 fc ->
    implM psegs (rd_read_part fd (map bv_unsigned arg1) (zlength (rd_content st1)) st1) s (POSTBODY fd P1v)
      (GST 0x164f0 x1 t0 t1 t2 (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 P1v) (Z_to_bv 64 (zlength (rd_content st1))) (Z_to_bv 64 fd) (Z_to_bv 64 (rd_cap st1)) (Z_to_bv 64 RSTAGE) x23 t3 t4 t5 t6 F fc mm).
  Proof.
    intros until errv. intros FD HP1 HC BU LT SG FR BA EX ERR FRM.
    pose proof (sp_facts sp0 VSP CEIL) as SF. unfold LO in SF. try (pose proof alloc_ceiling_range as CEIL_RANGE).
    destruct BU as (P0 & HA & BLK & [CAPR CAPK] & LENR & BR). pose proof BR as (BR1 & BR2 & BR3 & BR4 & BR5).
    pose proof BA as (ST & MI & ES & AUX & SSP & LXS & IMG). unfold LO in ST.
    assert (LENZ : zlength (rd_content st1) = Z.of_nat (length DATA)) by (rewrite HC; unfold zlength; rewrite length_map; reflexivity).
    rewrite LENZ. unfold MAX_INPUT in CAPR.
    unfold rd_read_part. apply implM_get_bind. cbv beta zeta.
    unfold MFRAME in FR. unfold RMallocRep.RERRNO in ERR. unfold STG in SG.
    set (LEN := Z.of_nat (length DATA)) in *. set (CNT := Z.min (rd_cap st1 - LEN) 65536).
    assert (ELEN : LEN = Z.of_nat (length DATA)) by reflexivity. assert (ECNT : CNT = Z.min (rd_cap st1 - LEN) 65536) by reflexivity. clearbody LEN CNT.
    assert (LEN0 : 0 <= LEN) by lia. assert (CNT1 : 1 <= CNT <= 65536 /\ CNT <= rd_cap st1 - LEN) by lia.

    eapply (implM_evt psegs) with (P := fun ms1 => ms1 = GST 0x16500 x1 t0 t1 t2 (Z_to_bv 64 A) (Z_to_bv 64 65536) a1 (Z_to_bv 64 CNT) a3 a4 a5 a6 a7 (Z_to_bv 64 P1v) (Z_to_bv 64 LEN) (Z_to_bv 64 fd) (Z_to_bv 64 (rd_cap st1)) (Z_to_bv 64 RSTAGE) x23 t3 t4 t5 t6 F fc mm).
    { zstep. zstep. zstep. if_cases K; zify_cond K.
      - apply evt_done. replace CNT with (rd_cap st1 - LEN) by lia. replace (rd_cap st1 + - LEN) with (rd_cap st1 - LEN) by lia. reflexivity.
      - zstep. apply evt_done. replace CNT with 65536 by lia. reflexivity. }
    cbv beta. intros ms1 ->.
    unfold implM. iprefix. zstep. zstep. zstep.

    destruct (stk_split psegs mm RSTAGE (RSTAGE + CNT) (RSTAGE + 65536) SG ltac:(lia)) as [SGlo REST].
    destruct (stk_carve psegs mm RSTAGE (RSTAGE + CNT) (Z.to_nat CNT) SGlo ltac:(lia)) as [_ [sjk DST]].
    replace (RSTAGE + CNT - Z.of_nat (Z.to_nat CNT)) with RSTAGE in DST by lia. clear SGlo.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => apply (implM_unfold__ psegs tm s (POSTBODY fd P1v) msx) end.
    eapply implM_bind.
    { set (w1 := Z_to_bv 64 RSTAGE). unfold pstage. replace RSTAGE with (bv_unsigned w1) by (subst w1; rewrite unsigned_lit; lia).
      eapply implM_of_enode.
      eapply Drv_sys.read_spec with (lo := usp0 - 6144513) (junk := sjk) (errv := errv); subst w1; unfold RATP;
        rewrite ?(unsigned_lit RMallocRep.RATP) by (unfold RMallocRep.RATP; lia); rewrite ?(unsigned_lit (usp0 + -128)) by lia; rewrite ?(unsigned_lit RSTAGE) by lia; try reflexivity;
        unfold RMallocRep.RATP; cbn [Z.add];
        first [exact ST | exact DST | exact ERR | exact MI | lia]. }
    cbv beta. intros a s' ms' [PO ->].
    destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MUc & WMc & MI2 & ST2 & RES).
    unfold RATP in MUc, RES. rewrite ?(unsigned_lit RMallocRep.RATP) in MUc, RES by (unfold RMallocRep.RATP; lia).
    rewrite !(unsigned_lit (usp0 + -128)) in MUc by lia. rewrite !(unsigned_lit RSTAGE) in MUc by lia.
    rewrite ?(unsigned_lit (usp0 + -128)) in ST2 by lia. rewrite ?(unsigned_lit RSTAGE) in RES by lia.
    unfold RMallocRep.RATP in MUc, RES. cbn [Z.add] in MUc, RES.
    replace (ret_pc (Z_to_bv 64 0x1650c)) with (Z_to_bv 64 0x1650c) by (symmetry; rpc).
    assert (WOKW : Forall (WOK sp0) [(usp0 + -128 - 16, usp0 + -128); (RSTAGE, RSTAGE + Z.of_nat (Z.to_nat CNT)); (256556, 256556 + 4)]).
    { unfold WOK, LO, RMallocRep.RERRNO. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; lia. }
    assert (P2 : RHEAP s [(rd_buf st1, A, rd_cap st1)] m2).
    { eapply (RHEAP_munchW sp0 VSP CEIL); [apply WOK_WOKE; exact WOKW| exact MUc| exact WMc| | exact P0].
      intros iv [<-|[<-|[<-|[]]]]; cbn [fst snd]; intros Hiv Hiv2; lia. }
    assert (BA2 : BASE' m2) by (eapply (BASE_munch sp0 argv envp uid TID VSP CEIL); [exact BA| apply WOK_WOKE; exact WOKW| exact MUc| exact WMc| exact MI2| unfold LO; exact ST2]).
    assert (EX2 : EXTRA' m2 s) by (eapply (EXTRA_munch sp0 VSP CEIL); [exact WOKW| exact MUc| exact WMc| reflexivity| exact EX]).
    assert (FR2 : FRAME' m2) by (unfold MFRAME; eapply (MFRAME_munch sp0 argv VSP CEIL); [apply WOK_WOKE; exact WOKW| exact MUc| exact WMc| exact FR]).
    assert (REST2 : stk psegs m2 (RSTAGE + CNT) (RSTAGE + 65536)).
    { eapply stk_agree; [eapply agree_on_of_munch; [exact MUc| exact WMc]| exact REST|]. intros x Hx. cbn. lia. }
    assert (BLK2 : rw_cells psegs m2 A [CB (length DATA) DATA; CB (Z.to_nat (rd_cap st1 - Z.of_nat (length DATA))) junk]).
    { rewrite <- ELEN. eapply rw_cells_agree; [eapply agree_on_of_munch; [exact MUc| exact WMc]| exact BLK|]. intros x Hx. cbn in Hx |- *. lia. }
    clear MUc WMc BA WOKW REST DST BLK SG.
    destruct a as [e|bs]; cbn [Drv_sys.read_ret] in *.
    -
      destruct RES as (DST2 & ERR2 & He).
      pose proof BA2 as (ST3 & MI3 & ES3 & AUX3 & SSP3 & LXS3 & IMG3). unfold LO in ST3.
      pose proof LXS3 as (G1 & G2).
      pose proof VARGV as (_ & _ & ARGLEN & NONUL & _).
      destruct (argv_cstring sp0 argv envp uid m2 IMG3 GEOM 1 arg1 ltac:(rewrite EARGV; reflexivity) ltac:(clear -SF; Z.div_mod_to_equations; lia))
        as (p1 & slack1 & HP1' & P1LO & P1HI & STR1 & SLK1). pose proof (str_base_lo sp0 argv envp GEOM) as SBL1. unfold argc, envc in SBL1.
      pose proof IMGB_bound as IL.
      rewrite HP1 in HP1'. assert (EP : Z_to_bv 64 P1v = Z_to_bv 64 p1) by congruence. rewrite EP. clear HP1' EP.
      assert (A1NN : ~ In (Z_to_bv 8 0) arg1) by (rewrite EARGV in NONUL; inversion NONUL as [|? ? ? X]; inversion X; assumption).
      assert (A1LEN : Z.of_nat (length arg1) <= 131071) by (rewrite EARGV in ARGLEN; inversion ARGLEN as [|? ? ? X]; inversion X; assumption).
      unfold implM. iprefix.
      replace (Z_to_bv 64 (-1)) with (Z_to_bv 64 18446744073709551615) by (apply Z_to_bv_eqm; reflexivity).
      zstep. if_cases K0; zify_cond K0; try (exfalso; revert K0; clear; intros K0; rewrite ?unsigned_lit in K0 by lia; lia). clear K0.
      unfold LX_GOT_STDERR, LX_STDERR_PTR, LX_STDERR_FILE in G1, G2. cbv delta [MallocRep.wz] in G1, G2.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => apply (implM_unfold__ psegs tm s (POSTBODY fd P1v) msx) end.
      cbn [io_diag io io_S].
      eapply (fprintf_exit (DReadError (map bv_unsigned arg1)));
        [| exact BA2| exact P2| exact EX2| exact FRM| intros ms'' AE; apply implM_ret; apply evt_done; exact AE].
      cbn [diag_args]. split; [reflexivity|]. exists slack1. rewrite unsigned_lit by lia.
      rewrite zb_map_unsigned. unfold zlength. rewrite !length_map.
      split; [exact STR1|]. split; [apply map_unsigned_pos; exact A1NN|]. split; [lia|].
      split; [lia|]. split; [right; lia| unfold GLOBALS_TOP; lia].
    - destruct RES as (DST2 & ERR2 & Hbs).
      unfold implM. iprefix.
      zstep. if_cases K0; zify_cond K0; try (exfalso; revert K0 Hbs CAPR LEN0 CNT1 LENR; clear; intros; rewrite ?unsigned_lit in K0 by lia; lia). clear K0.
      zstep. zstep. if_cases K1; zify_cond K1.
      +
        replace (length bs =? 0)%nat with false by (symmetry; apply Nat.eqb_neq; intros E; rewrite E in K1; apply K1; reflexivity).
        assert (LBS : (1 <= length bs)%nat) by (destruct bs; [exfalso; apply K1; reflexivity| cbn; lia]).

        pose proof DST2 as SRC. apply (proj1 (rw_cells_app _ _ _ [CB (length bs) bs] _)) in SRC. destruct SRC as [SRC STG2b].
        pose proof (rw_cells_bytes_at _ _ _ _ SRC) as SRCB. cbn [cells_bytes cbytes app] in SRCB. rewrite app_nil_r in SRCB.
        pose proof BLK2 as BLKx. rewrite <- ELEN in BLKx. apply (proj1 (rw_cells_app _ _ _ [CB (length DATA) DATA] _)) in BLKx. destruct BLKx as [BLK1 BLKj].
        cbn [cells_size csize Nat.add] in BLKj. replace (length DATA + 0)%nat with (length DATA) in BLKj by lia.
        destruct (Str_cpy.rw_cells_CB_split_at psegs m2 (A + Z.of_nat (length DATA)) (Z.to_nat (rd_cap st1 - LEN)) junk (length bs) ltac:(lia) BLKj) as [DSTB RESTB].
        replace (A + Z.of_nat (length DATA)) with (A + LEN) in DSTB, RESTB by lia.
        zstep. zstep. zstep. zstep.
        eapply evt_cut.
        { eapply (F_memcpy.memcpy_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m2 bs (firstn (length bs) junk));
            rewrite ?unsigned_lit by lia;
            [exact SRCB| lia| replace (Z.to_nat (Z.of_nat (length bs))) with (length bs) by lia; exact DSTB| lia| exact MI2]. }
        cbv beta. intros ms' PO.
        destruct PO as (v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m3 & -> & MUd & WMd & MI3 & DSTB' & _).
        rewrite !unsigned_lit in MUd by lia. rewrite !unsigned_lit in DSTB' by lia.
        replace (ret_pc (Z_to_bv 64 0x164a4)) with (Z_to_bv 64 0x164a4) by (symmetry; rpc).
        assert (WOKV : Forall (WOK sp0) [(A + LEN, A + LEN + Z.of_nat (length bs))]).
        { unfold WOK. constructor; [cbn [fst snd]; lia| constructor]. }
        assert (P3 : RHEAP s [(rd_buf st1, A, rd_cap st1)] m3).
        { eapply (RHEAP_munchW sp0 VSP CEIL); [apply WOK_WOKE; exact WOKV| exact MUd| exact WMd| | exact P2].
          intros iv [<-|[]]. cbn [fst snd]. intros _ _. exists (rd_buf st1, A, rd_cap st1). split; [left; reflexivity|]. cbn [fst snd blk_addr blk_size]. lia. }
        assert (ST3 : stk psegs m3 (usp0 - 6144513) (usp0 + -128)).
        { eapply stk_agree; [eapply agree_on_of_munch; [exact MUd| exact WMd]| pose proof BA2 as (ST2' & _); unfold LO in ST2'; exact ST2'| intros y Hy; cbn; lia]. }
        assert (BA3 : BASE' m3) by (eapply (BASE_munch sp0 argv envp uid TID VSP CEIL); [exact BA2| apply WOK_WOKE; exact WOKV| exact MUd| exact WMd| exact MI3| unfold LO; exact ST3]).
        assert (EX3 : EXTRA' m3 s) by (eapply (EXTRA_munch sp0 VSP CEIL); [exact WOKV| exact MUd| exact WMd| reflexivity| exact EX2]).
        assert (FR3 : FRAME' m3) by (unfold MFRAME; eapply (MFRAME_munch sp0 argv VSP CEIL); [apply WOK_WOKE; exact WOKV| exact MUd| exact WMd| exact FR2]).
        assert (ERR3 : rw_cells psegs m3 256556 [C4 errv]).
        { eapply rw_cells_agree; [eapply agree_on_of_munch; [exact MUd| exact WMd]| exact ERR2|]. intros y Hy. cbn in Hy |- *. lia. }
        assert (BLK1' : rw_cells psegs m3 A [CB (length DATA) DATA]).
        { eapply rw_cells_agree; [eapply agree_on_of_munch; [exact MUd| exact WMd]| exact BLK1|]. intros y Hy. cbn in Hy |- *. lia. }
        assert (RESTB' : rw_cells psegs m3 (A + LEN + Z.of_nat (length bs)) [CB (Z.to_nat (rd_cap st1 - LEN) - length bs)%nat (skipn (length bs) junk)]).
        { eapply rw_cells_agree; [eapply agree_on_of_munch; [exact MUd| exact WMd]| exact RESTB|]. intros y Hy. cbn in Hy |- *. lia. }
        assert (SGab : rw_cells psegs m3 RSTAGE [CB (length bs) bs; CB (Z.to_nat CNT - length bs) (skipn (length bs) sjk)]).
        { eapply rw_cells_agree; [eapply agree_on_of_munch; [exact MUd| exact WMd]| exact DST2|]. intros y Hy. cbn in Hy |- *. lia. }
        assert (SGc : stk psegs m3 (RSTAGE + CNT) (RSTAGE + 65536)).
        { eapply stk_agree; [eapply agree_on_of_munch; [exact MUd| exact WMd]| exact REST2|]. intros y Hy. cbn. lia. }

        pose proof (Str_cpy.rw_cells_CB_join _ _ _ _ _ _ _ BLK1' ltac:(replace (A + Z.of_nat (length DATA)) with (A + LEN) by lia; replace (length bs) with (Z.to_nat (Z.of_nat (length bs))) by lia; exact DSTB')) as BLKab.
        assert (BLK3 : rw_cells psegs m3 A [CB (length (DATA ++ bs)) (DATA ++ bs);
                                           CB (Z.to_nat (rd_cap st1 - Z.of_nat (length (DATA ++ bs)))) (skipn (length bs) junk)]).
        { apply (proj2 (rw_cells_app _ _ _ [CB (length (DATA ++ bs)) (DATA ++ bs)] _)). rewrite length_app. split.
          - replace (length DATA + length bs)%nat with (length DATA + Z.to_nat (Z.of_nat (length bs)))%nat by lia. exact BLKab.
          - cbn [cells_size csize Nat.add]. replace (A + Z.of_nat (length DATA + length bs + 0)) with (A + LEN + Z.of_nat (length bs)) by lia.
            replace (Z.to_nat (rd_cap st1 - Z.of_nat (length DATA + length bs))) with (Z.to_nat (rd_cap st1 - LEN) - length bs)%nat by lia. exact RESTB'. }

        pose proof (stk_release psegs m3 RSTAGE RSTAGE _ (stk_empty psegs m3 RSTAGE ltac:(lia)) SGab ltac:(lia)) as SGlo3.
        cbn [cells_size csize Nat.add] in SGlo3.
        replace (RSTAGE + Z.of_nat (length bs + (Z.to_nat CNT - length bs + 0)))%Z with (RSTAGE + CNT)%Z in SGlo3 by lia.
        pose proof (stk_merge psegs m3 RSTAGE (RSTAGE + CNT) (RSTAGE + 65536) SGlo3 SGc ltac:(lia)) as SG3.
        clear MUd WMd WOKV SRC STG2b DSTB RESTB REST2 BLK1 BLK1' RESTB' SGc SGab SGlo3 BLKab DSTB' BLK2 DST2.

        zstep. zstep.
        apply evt_done.
        lazymatch goal with |- impl _ _ (?tm _) _ ?msx => apply (implM_unfold__ psegs tm s (POSTBODY fd P1v) msx) end.
        apply implM_ret. apply evt_done. cbn [POSTBODY]. unfold RDHEAD. cbn [rd_content rd_cap rd_buf].
        assert (LEN' : zlength (rd_content st1 ++ u8s_of_bytes bs) = LEN + Z.of_nat (length bs)).
        { unfold zlength, u8s_of_bytes. rewrite length_app, length_map. unfold zlength in LENZ. lia. }
        rewrite LEN'.
        do 16 eexists. exists F, fc, m3, A, (DATA ++ bs), (skipn (length bs) junk), errv.
        split; [rewrite ?(Z.add_comm (Z.of_nat (length bs)) LEN); reflexivity|].
        split; [rewrite HC; unfold u8s_of_bytes; rewrite map_app; reflexivity|].
        split; [| split; [exact SG3| split; [exact FR3| split; [exact BA3| split; [exact EX3| split; [exact ERR3| exact FRM]]]]]].
        split; [exact P3|]. split; [exact HA|]. split; [exact BLK3|]. unfold MAX_INPUT. split; [split; [lia| exact CAPK]|]. split; [rewrite length_app; lia| exact BR].
      +
        assert (Ebs : bs = []) by (destruct bs; [reflexivity| cbn [length] in K1; exfalso; rewrite ?unsigned_lit in K1 by lia; lia]). subst bs.
        cbn [length Nat.eqb]. apply evt_done.
        lazymatch goal with |- impl _ _ (?tm _) _ ?msx => apply (implM_unfold__ psegs tm s (POSTBODY fd P1v) msx) end.
        apply implM_ret. apply evt_done.
        cbn [POSTBODY]. unfold RDBRK.
        pose proof (stk_release psegs m2 RSTAGE RSTAGE _ (stk_empty psegs m2 RSTAGE ltac:(lia)) DST2 ltac:(lia)) as SGlo2.
        cbn [cells_size csize Nat.add length] in SGlo2.
        replace (RSTAGE + Z.of_nat (0 + (Z.to_nat CNT - 0 + 0)))%Z with (RSTAGE + CNT)%Z in SGlo2 by lia.
        pose proof (stk_merge psegs m2 RSTAGE (RSTAGE + CNT) (RSTAGE + 65536) SGlo2 REST2 ltac:(lia)) as SG3.
        do 17 eexists. exists F, fc, m2, A, (rd_cap st1), DATA, junk, errv.
        split; [rewrite LENZ; reflexivity|].
        split; [exact HC|]. split; [| split; [exact SG3| split; [exact FR2| split; [exact BA2| split; [exact EX2| split; [exact ERR2| exact FRM]]]]]].
        split; [exact P2|]. split; [exact HA|]. split; [exact BLK2|]. unfold MAX_INPUT. split; [split; [lia| exact CAPK]|]. split; [lia| exact BR].
  Qed.
End B.
End WithCeiling0.
