(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From LinuxProcessSemantics.LinuxProcessSem Require State Run. (* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_zlib_uncompress_fuzzer_repro.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec CatExec CatSim SeqExec StepTac Hoare StoreOk WalkTac MmapSim MuslStrlen RefMemcpyLib. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import S9MemcpyBase S9_code_20000_20a74.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import LiaFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S9Memchr () := KReplay.lz_vm "#&gpC:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW8S9Memchr4MCHR2KLC56Stdlib6ZArith6BinInt1Z2le!sB<3addK47Corelib7Numbers7BinNums1Z02!sD=8positive03!t-<6of_natC!sk+4Init9Datatypes6lengthI45stdpp9bitvector;definitions2bv00!tt>N!ttI2!wP~!wP,8KE_factsI!uj15Logic3and00!y%~!y%/E!tQ82eq00I!xb?0!x==moduloC!wu@;bv_unsigne!yrA1I!y,;3nat00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!xoG1C8!w>s5Hoare6ret_ok!t,u8PropExec4getrK!|4D1K!x`74Tru!ut~3at_!y$A7Z_to_bvC9!{^~chr2Mc!t1~!t1%Hc!#6K<div!sC=sub!#7I=t!s_=pow!~#:x00I!xCt6CatSim6msteps!}<=?!s<23Run<run_segments!#5<t5WorldVSrcO_!sk$!sp9_repro1M?loaded!t_,!vJuRunCtx6rc_inp!t-|5rc_s!t,~rc_mb!#4l~mkst!t-~3fx0!t,u<RefMemcpyLib8keeps_cs!#@Y;7nat_indK!#:s?1!#>:~!#>:'7al_room!#3[;7div_modI!#8~<0!u?<4list01I4!t'&9micromega:ZM!s1';!t@%!uX$!#?V-!sr80K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#>y3!uO31!v6<8B!t\&C!y#@CZ!sT$Checker_sou!|:4!#Ew+!#DI<4bool!z[?!sF$1!tZA=!tZ0C!yu<4f!x`5!ts%5False!#GQ=3mul!sC<=mod_pos_b!u|%!wgG5!tu6;ZifyClasses7rew_iff!sMB5mkrelC!uJ78iff_refl!siEapp!sK69SatDivModCZ_div_nonneg!s,&!sWCmod!sW1!#4/A2K!xR@!#4//2!w&D5Psatz06!sOK4!}0>3Pol!|_/!#Lj53!t6K2!#9F@!u{O1!#6d?3!sD@2!#4fE8!#4;D!uD=6option!t7H5!sJF3!t[E4!sIE!slF5!#S4<eq_dec!#3F16Specif7sum!#4y$!}B83not!#5t9x!#O1v!#B&'6regupd!#M^~mchr3LDv!#AA~!#AA'3sb_!vM~5v_xor!t/~5v_su!#Hk~4v_!u7~!u7$and!#Hm~Lib3LB!ye~!ye-2b_!}M83and01K!#T<~eps02!#^RH6bv_eqb!#Z4@4BvWf!#3P~v_addiI!#8@B!#d=~!#d=+4m_l!#5+zCS9_code_20000_20a747W_2064c!tA~!tA4F!tA%!#GBA2!ta~!ta4D!u|&!#EF7eq_ind_r!#<024Znat5Nat2Z9is!#Dm&!#<U:>pow_po!sND:pow!#E0'!#B[A3Op203!#jD=N00!|lA5!}9$!un86!un%!}1~8step_xor!{W~!{W950!{W~!{W95!#c%K>Riscv!sE+8is_ecall!{w~!{w95!#]Eu7WalkTac>!xj$sub_at_pc!xp~!xp:4!xp~!xp:4!x0~!x0:4!x0}@getr_!#HV$s_hit!#X[<prod!#X[>!sF$1!#N3C1!uC}A!uC0miss!#5N}7!{b$!#5M~!#5M:8!{[~!{[:8!{[~!{[:8!#:R~!x&$an!#C'~!#C'85!#C'~!#C'8!tA~!tA6!x'%c!#9j~tep_bne_tk!#9j~!#9j:6!#?\~!#?\8!tA~!tA6D!tA&!#U]}c_eq!#NH~!#NH'6tw_hi!#x^~4btgt!#Hm@9bv_!$3i$!{|}?!#5$$ddi!#Bi~!#Bi=9!#Bi~!#Bi89!#Bi~!#Bi894!#:4~!#Wk$_!#WK~!#WK+5m_lbu!y>~!y>:!#@L~!#@L89!#@L~!#@L898!#;G~!#;G&f!~H~!~H>!#@Q~!#@Q89!#@Q~!#@Q89!$<&=eqb!#q?>b_eqC3!#8`$7tactics<f_equal_help!#gd~!#gd,z!vSz!t6+:c_eq_LBv_!#>l~;!{V$jal_x0!{S~!{S9a!#Ct~!#Ct8a!#Ct~!#Ct8a!#[jvSeq!#ka%jalr!t/}<!y6'r!y7~!y7<9!y7~!y7:9!y7~!y7:90!#su~teps!#[^v!#w]/<!$AL&_up!#xq~yLib=!t:+refl!t;~yLib?not_in_regs_dec!vf~!vf$callee_save!vf~!vf$:runs_trans!$DM<eqb_n!#P^~!#P^,3bnz!#Qo~!#Qo,_loop!#?M<to!$c3$!#sc3!$;D-;!$<V%_re!$UD=max!sn68ZifyInst@!$dF$_!t@%_eq!sp<8max_sp!$3M3!$2l%or!$G#G6!$4vD7!z6~yLib>!}v+!z:8!#y&,8inj_succ!$:zM!$<>K5!sOK7!$Nh~!$Nh+tw!#js$!#<R~!#<R66!#VZ~!#VZ86!#VZ~!#VZ8!tA~!tA6!vw%!#T;~!#T;86!#T;~!#T;868!#_^~tep_bltu!#h]~!#h]>!#T<~!#T<86!#T<~!#T<86c!#Po}5c_ltu!#;f<lt!#UE=ltb_l!#h/u7StepTac6u_Z2bv!t/u!$ow$7at_addi!#>?'!#;%'divAZplus_mod_idemp_!$U|<9add_asso!$o<~!#Vs$rd_const_M!y&~3rdn!$1aJ6BvBase=bytes_le_to_Z!u}~!u}2H!#bI~tep_beq!#bI~!#bI=1!#53~!#5381!#53~!#5381c!#Xk|9getr_zero!x'~!x'92!#Xh~!#Xh82!#Xh~!#Xh820!}5~!}5+!#?B~!#?B<2!#HF~!#HF82!#HF~!#HF82!#HF~!#HF87!|%~!|%:7!|%~!|%:7!#ed~!#ed87!zp~!zp:7!zp~!zp:74!#UF~!#UF,_fou!$;'~!$;'92!#QM~!#QM82!#QM~!#QM82!#QM~!#QM+!#C@~!#C@<2!#C@~!#C@82!#C@~!#C@82c!#P#@ge!xQ}@!$7X$uipc!$7Y~!$7Y=3!#:d~!#:d83!#:d~!#:d83!$$j~7v!x0%!y]=shiftl!tQ~!$Q>$!$h>~!$h>93!#=B~!#=B83!#=B~!#=B83!#E4~!#E483!#<,~!#<,83!#<,~!#<,8!tA~!tA6!vw%!#:s~!#:s83!#:s~!#:s83!#9@~!#9@84!#9@~!#9@84!#9@~!#9@84!$5|}!$;'$mul_at!x,~!x,:!#7p~!#7p84!#7p~!#7p84!$Nz~5v_mul!x$~!x$:!#8y~!#8y84!#8y~!#8y848!$1&~!$1&+w!$1&@7div_po!$mk~9u64_range!ya~!ya85f!~c~!~c9!tA~!tA7D!tA~!tA:!vw%!}Z~!}Z9!tA~!tA7D!tA~!tA:!vw%!#CU~!#CU7!tA~!tA7!vw%!$%q~6v_andi!#:V~!#:V70!#D_~!#D_80!#D_~!#D_80!#j_~!#j_80!#CQ~!#CQ80!#CQ~!#CQ804!#eQ~!$~Z%!$pX~!$pX>0!#CZ~!#CZ80!#CZ~!#CZ808!#5,~v_sltu!#C/~!y<$!t3$!y6~!y69!#Wl~!#Wl80!#Wl~!#Wl80c!%Ef;sym!sB85proj2!$0Z}c_ltu_ltb!xb~!xb91!#;v~!#;v81!#;v~!#;v81!${@~!${@+7andi7_u!t;~!t;/_entry!$Ap<mod_sm!%IQ~!%IQ5!yl%!#>k~!#>k81!#>k~!#>k81!#l0~!#l081!#=Y~!#=Y81!#=Y~!#=Y81!#=Yu!$K\$4at_!#Gb~!#Gb75d!#TW~!#TW8d!#TW~!#TW8d!#TW~!#TW8d!#TW~!#TW8d!#TW~!#TW8d!#JI~!#JI75e!#>U~!#>U7!tA~!tA7D!tA~!tA:!vw%!#d;~!#d;8e!#d;~!#d;8e4!#ib<add_0_!%WD~!%WD75e!#7'~!#7'8e!#7'~!#7'8e!#7'~!#7'8e!#7'~!#7'8e!#7'~!#7'8e!#7'~!#7'8f!#7'~!#7'8f!#7'~!#7'8f!#NZ~!#NZ+6h_loop".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition Mc : Z := 0x0101010101010100.   (* [comment removed for export] *)
Definition Hc : Z := 0x8080808080808080.   (* [comment removed for export] *)

(* [comment removed for export] *)
Definition LDv (l : list byte) : word := Z_to_bv 64 (bytes_le_to_Z l).

Lemma u_LDv : forall l, length l = 8%nat -> bv_unsigned (LDv l) = bytes_le_to_Z l.
Proof. intros l H. unfold LDv. pose proof (bytes_le_to_Z_range l H). apply u_Z2bv; lia. Qed.

(* [comment removed for export] *)
Definition TW (x : word) : word :=
  v_and (v_or (v_sub (Z_to_bv 64 Mc) (v_xor x (Z_to_bv 64 0))) (v_xor x (Z_to_bv 64 0))) (Z_to_bv 64 Hc).

Lemma v_xor_0 : forall x : word, v_xor x (Z_to_bv 64 0) = x.
Proof.
  intros x. unfold v_xor. rewrite (u_Z2bv 0) by lia. rewrite Z.lxor_0_r. apply Z_to_bv_bv_unsigned.
Qed.

(* [comment removed for export] *)
Lemma TW_bits : forall x : word, let y := bv_unsigned x in
  (forall i, (0 <= i)%Z ->
     Z.testbit (bv_unsigned (TW x)) i = (Z.testbit Hc i && negb (Z.testbit (HZ.Tz y) i))%bool)
  /\ (forall i, (0 <= i)%Z -> Z.testbit (HZ.Tz y) i = true -> Z.testbit Hc i = true).
Proof.
  intros x y. pose proof (u64_range x) as Hx. subst y.
  assert (A64 : (0 <= (bv_unsigned x + HZ.ONESNEG) mod 2 ^ 64 < 2 ^ 64)%Z) by (apply Z.mod_pos_bound; lia).
  set (A := ((bv_unsigned x + HZ.ONESNEG) mod 2 ^ 64)%Z) in *.
  (* [comment removed for export] *)
  assert (SUB : ((Mc - bv_unsigned x) mod 2 ^ 64 = 2 ^ 64 - 1 - A)%Z).
  { subst A. unfold Mc, HZ.ONESNEG.
    rewrite <- (Z.mod_add _ 1) by lia.
    replace (72340172838076672 - bv_unsigned x + 1 * 2 ^ 64)%Z
      with (2 ^ 64 - 1 - (bv_unsigned x + 18374403900871474943) + 1 * 2 ^ 64)%Z by lia.
    set (z := (bv_unsigned x + 18374403900871474943)%Z).
    rewrite Zminus_mod_idemp_r || idtac.
    pose proof (Z.div_mod z (2^64) ltac:(lia)). pose proof (Z.mod_pos_bound z (2^64) ltac:(lia)).
    set (q := (z / 2 ^ 64)%Z) in *. set (r := (z mod 2 ^ 64)%Z) in *.
    replace (2 ^ 64 - 1 - z + 1 * 2 ^ 64)%Z with ((2 ^ 64 - 1 - r) + (1 - q) * 2 ^ 64)%Z by lia.
    rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  assert (NOTA : forall i, (0 <= i < 64)%Z -> Z.testbit (2 ^ 64 - 1 - A) i = negb (Z.testbit A i)).
  { intros i Hi. replace (2 ^ 64 - 1 - A)%Z with ((Z.lnot A) mod 2 ^ 64)%Z.
    - rewrite Z.mod_pow2_bits_low by lia. apply Z.lnot_spec. lia.
    - unfold Z.lnot. replace (Z.pred (- A)) with ((2 ^ 64 - 1 - A) + (-1) * 2 ^ 64)%Z by lia.
      rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  assert (TWu : bv_unsigned (TW x) = Z.land (Z.lor ((Mc - bv_unsigned x) mod 2 ^ 64) (bv_unsigned x)) Hc).
  { unfold TW. rewrite !v_xor_0. unfold v_and, v_or, v_sub.
    rewrite !Z_to_bv_unsigned, !bv_wrap64_mod.
    rewrite (Z.mod_small Mc) by (unfold Mc; lia). rewrite (Z.mod_small Hc) by (unfold Hc; lia).
    assert (R1 : (0 <= (Mc - bv_unsigned x) mod 2 ^ 64 < 2 ^ 64)%Z) by (apply Z.mod_pos_bound; lia).
    assert (R2 : (0 <= Z.lor ((Mc - bv_unsigned x) mod 2 ^ 64) (bv_unsigned x) < 2 ^ 64)%Z) by (apply Z_lor_range; lia).
    rewrite (Z.mod_small (Z.lor _ _)) by exact R2.
    apply Z.mod_small. apply Z_land_range; [exact R2 | unfold Hc; lia]. }
  split.
  - intros i Hi. rewrite TWu, SUB.
    unfold HZ.Tz. fold A.
    rewrite Z.land_spec. rewrite Z.lor_spec. rewrite Z.land_spec. rewrite Z.land_spec. rewrite Z.lxor_spec.
    change HZ.HIGHS with Hc.
    destruct (Z.lt_ge_cases i 64) as [Hl|Hh].
    + rewrite NOTA by lia.
      replace (Z.testbit HZ.ALLONES i) with true.
      2:{ symmetry. unfold HZ.ALLONES. change 18446744073709551615%Z with (Z.ones 64). rewrite Z.ones_spec_low; [reflexivity|lia]. }
      destruct (Z.testbit A i), (Z.testbit (bv_unsigned x) i), (Z.testbit Hc i); reflexivity.
    + replace (Z.testbit Hc i) with false.
      2:{ symmetry. apply (Z_testbit_high 64); unfold Hc; lia. }
      rewrite andb_false_r. reflexivity.
  - intros i Hi H. unfold HZ.Tz in H. rewrite Z.land_spec in H. rewrite Z.land_spec in H.
    change HZ.HIGHS with Hc in H.
    destruct (Z.testbit Hc i); [reflexivity|]. rewrite andb_false_r in H. discriminate H.
Qed.

Lemma TW_eq_H : forall x : word, c_eq (TW x) (Z_to_bv 64 Hc) = Z.eqb (HZ.Tz (bv_unsigned x)) 0.
Proof.
  intros x. destruct (TW_bits x) as [B1 B2].
  unfold c_eq, bv_eqb. rewrite (u_Z2bv Hc) by (unfold Hc; lia).
  pose proof (HZ.Tz_range (bv_unsigned x)) as TR.
  destruct (Z.eqb_spec (HZ.Tz (bv_unsigned x)) 0) as [Z0|NZ].
  - apply Z.eqb_eq. apply Z.bits_inj'. intros i Hi. rewrite B1 by lia. rewrite Z0, Z.bits_0.
    rewrite andb_true_r. reflexivity.
  - apply Z.eqb_neq. intros E.
    apply NZ. apply Z.bits_inj'. intros i Hi. rewrite Z.bits_0.
    destruct (Z.testbit (HZ.Tz (bv_unsigned x)) i) eqn:T; [|reflexivity].
    pose proof (B2 i Hi T) as HH.
    pose proof (B1 i Hi) as BB. rewrite E, HH, T in BB. discriminate BB.
Qed.

(* [comment removed for export] *)
Lemma TW_nozero : forall l, length l = 8%nat ->
  (forall i, (i < 8)%nat -> bv_unsigned (nth i l (Z_to_bv 8 0)) <> 0%Z) ->
  c_eq (TW (LDv l)) (Z_to_bv 64 Hc) = true.
Proof.
  intros l Hl Hnz. rewrite TW_eq_H. apply Z.eqb_eq.
  rewrite u_LDv by exact Hl. apply HZ.Tz_nozero.
  - apply bytes_le_to_Z_range. exact Hl.
  - intros i Hi. rewrite zb_of_bytes by (rewrite Hl; exact Hi). apply Hnz. exact Hi.
Qed.

Lemma TW_haszero : forall l (i : nat), length l = 8%nat -> (i < 8)%nat ->
  bv_unsigned (nth i l (Z_to_bv 8 0)) = 0%Z ->
  (forall j, (j < i)%nat -> bv_unsigned (nth j l (Z_to_bv 8 0)) <> 0%Z) ->
  c_eq (TW (LDv l)) (Z_to_bv 64 Hc) = false.
Proof.
  intros l i Hl Hi Hz Hnz. rewrite TW_eq_H. apply Z.eqb_neq.
  rewrite u_LDv by exact Hl. apply (HZ.Tz_haszero _ i).
  - apply bytes_le_to_Z_range. exact Hl.
  - exact Hi.
  - rewrite zb_of_bytes by (rewrite Hl; exact Hi). exact Hz.
  - intros j Hj. rewrite zb_of_bytes by (rewrite Hl; lia). apply Hnz. exact Hj.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition rodata_clear (mem : word -> option byte) : Prop :=
  forall i, (0x10580 <= i < 0x10598)%Z -> mem (Z_to_bv 64 i) = None.

Lemma rd_const_M {RCa1 : RunCtx}  : forall mem, rodata_clear mem ->
  exists bs, rdn (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x10590) 8 = Some bs /\ bytes_le_to_Z bs = bv_unsigned (Z_to_bv 64 Mc).
Proof.
  intros mem Hr.
  rewrite (rdn_ext (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) 8 mem (fun _ => None)).
  - eexists. split; [vm_compute; reflexivity|]. vm_compute. reflexivity.
  - change (bv_unsigned (Z_to_bv 64 66960)) with 66960%Z. cbn. lia.
  - intros x Hx. rewrite <- (Z_to_bv_bv_unsigned 64 x). apply Hr.
    change (bv_unsigned (Z_to_bv 64 66960)) with 66960%Z in Hx. cbn in Hx. lia.
Qed.

Lemma rd_const_H {RCa1 : RunCtx}  : forall mem, rodata_clear mem ->
  exists bs, rdn (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x10580) 8 = Some bs /\ bytes_le_to_Z bs = bv_unsigned (Z_to_bv 64 Hc).
Proof.
  intros mem Hr.
  rewrite (rdn_ext (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) 8 mem (fun _ => None)).
  - eexists. split; [vm_compute; reflexivity|]. vm_compute. reflexivity.
  - change (bv_unsigned (Z_to_bv 64 66944)) with 66944%Z. cbn. lia.
  - intros x Hx. rewrite <- (Z_to_bv_bv_unsigned 64 x). apply Hr.
    change (bv_unsigned (Z_to_bv 64 66944)) with 66944%Z in Hx. cbn in Hx. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma nth_sub : forall (bs : list byte) j m i d,
  (i < m)%nat -> (j + m <= length bs)%nat -> nth i (sub bs j m) d = nth (j + i) bs d.
Proof.
  intros bs j m i d Hi Hjm. unfold sub.
  rewrite nth_firstn. replace (i <? m)%nat with true by (symmetry; apply Nat.ltb_lt; exact Hi).
  rewrite nth_skipn. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma c_eq_LBv_0 : forall b : byte, c_eq (LBv b) (Z_to_bv 64 0) = (bv_unsigned b =? 0)%Z.
Proof.
  intros b. unfold c_eq, bv_eqb, LBv. pose proof (bv_unsigned_in_range _ b) as R.
  change (bv_modulus 8) with 256%Z in R.
  rewrite (u_Z2bv (bv_unsigned b)) by lia. rewrite (u_Z2bv 0) by lia. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Record mchrH {RCa1 : RunCtx}  (mem : word -> option byte) (s : word) (buf : list byte) (K n : Z) : Prop := MCHRH {
  (* [comment removed for export] *)
  Hbuf : rdn (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) mem s (length buf) = Some buf;
  (* [comment removed for export] *)
  Hwin : ((bv_unsigned s + K) / 8 * 8 + 8 <= bv_unsigned s + Z.of_nat (length buf))%Z;
  Hnw  : (bv_unsigned s + Z.of_nat (length buf) < 2 ^ 64)%Z;
  (* [comment removed for export] *)
  HK0  : (0 <= K)%Z;
  Hzero : bv_unsigned (nth (Z.to_nat K) buf (Z_to_bv 8 0)) = 0%Z;
  Hnz  : forall j, (j < Z.to_nat K)%nat -> bv_unsigned (nth j buf (Z_to_bv 8 0)) <> 0%Z;
  (* [comment removed for export] *)
  HKn  : (K + 8 <= n)%Z;
  Hn64 : (n < 2 ^ 64)%Z;
  Hro  : rodata_clear mem }.
Arguments MCHRH {RCa1}.  (* a worker (A1) tool *)

Section MCHR.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *)
  Variable mem : word -> option byte.
  Variable s : word.
  Variable buf : list byte.
  Variables K n : Z.
  Variable rom : word -> option byte.
  Hypothesis HOK : mchrH mem s buf K n.

  #[local] Notation L := (Z.of_nat (length buf)).
  Definition b_ (j : Z) : byte := nth (Z.to_nat j) buf (Z_to_bv 8 0).
  Definition sb_ (j : Z) (m : nat) : list byte := sub buf (Z.to_nat j) m.

  Let Hbuf := Hbuf _ _ _ _ _ HOK.
  Let Hwin : ((bv_unsigned s + K) / 8 * 8 + 8 <= bv_unsigned s + L)%Z := Hwin _ _ _ _ _ HOK.
  Let Hnw : (bv_unsigned s + L < 2 ^ 64)%Z := Hnw _ _ _ _ _ HOK.
  Let HK0 : (0 <= K)%Z := HK0 _ _ _ _ _ HOK.
  Let HKn : (K + 8 <= n)%Z := HKn _ _ _ _ _ HOK.
  Let Hn64 : (n < 2 ^ 64)%Z := Hn64 _ _ _ _ _ HOK.
  Let Hro := Hro _ _ _ _ _ HOK.

  Lemma KL : (K + 1 <= L)%Z.
  Proof.
    clear -Hwin HK0. pose proof (u64_range s).
    pose proof (Z.div_mod (bv_unsigned s + K) 8 ltac:(lia)).
    pose proof (Z.mod_pos_bound (bv_unsigned s + K) 8 ltac:(lia)). lia.
  Qed.

  (* [comment removed for export] *)
  Definition KE : Z := ((bv_unsigned s + K) / 8 * 8 + 8 - bv_unsigned s)%Z.
  Lemma KE_facts : (K + 1 <= KE <= K + 8)%Z /\ (KE <= L)%Z /\ ((bv_unsigned s + KE) mod 8 = 0)%Z.
  Proof.
    unfold KE. clear -Hwin HK0. pose proof (u64_range s).
    pose proof (Z.div_mod (bv_unsigned s + K) 8 ltac:(lia)).
    pose proof (Z.mod_pos_bound (bv_unsigned s + K) 8 ltac:(lia)).
    repeat split; try lia.
    replace (bv_unsigned s + ((bv_unsigned s + K) / 8 * 8 + 8 - bv_unsigned s))%Z
      with (8 + ((bv_unsigned s + K) / 8) * 8)%Z by lia.
    rewrite Z.mod_add by lia. reflexivity.
  Qed.

  Lemma bz : bv_unsigned (b_ K) = 0%Z.
  Proof. exact (Hzero _ _ _ _ _ HOK). Qed.
  Lemma bnz : forall j, (0 <= j < K)%Z -> bv_unsigned (b_ j) <> 0%Z.
  Proof. intros j Hj. unfold b_. apply (Hnz _ _ _ _ _ HOK). lia. Qed.

  Lemma rd_w : forall j m, (0 <= j)%Z -> (j + Z.of_nat m <= L)%Z ->
    rdn (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) mem (at_ s j) m = Some (sb_ j m).
  Proof.
    intros j m Hj Hm. unfold sb_.
    replace (at_ s j) with (at_ s (Z.of_nat (Z.to_nat j))) by (f_equal; lia).
    apply (rdn_sub (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) mem (length buf)); [exact Hbuf | lia].
  Qed.

  Lemma rd_b : forall j, (0 <= j)%Z -> (j + 1 <= L)%Z ->
    rdn (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) mem (at_ s j) 1 = Some [b_ j].
  Proof.
    intros j Hj H1. rewrite (rd_w j 1) by lia. unfold sb_, b_.
    rewrite sub_nth; [reflexivity | lia].
  Qed.

  Lemma sb_len : forall j m, (0 <= j)%Z -> (j + Z.of_nat m <= L)%Z -> length (sb_ j m) = m.
  Proof. intros j m Hj Hm. unfold sb_. apply sub_length. lia. Qed.

  Lemma sb_nth : forall j (i : nat), (0 <= j)%Z -> (i < 8)%nat -> (j + 8 <= L)%Z ->
    nth i (sb_ j 8) (Z_to_bv 8 0) = b_ (j + Z.of_nat i).
  Proof.
    intros j i Hj Hi H8. unfold sb_, b_. rewrite nth_sub by lia. f_equal. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma m_lbu : forall regs pc w rd rs (imm : bv 12) j0 j,
    fetch_word (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) pc = Some w -> is_ecall w = false ->
    decode_any w = Some (Load SZ1 false rd rs imm, 4%Z) ->
    getr regs rs = at_ s j0 -> (j0 + bv_signed imm = j)%Z ->
    (0 <= j)%Z -> (j + 1 <= L)%Z ->
    RiscvSemantics.step (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs pc mem rom) =
    MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (LBv (b_ j))) (v_addi pc 4) mem rom).
  Proof.
    intros regs pc w rd rs imm j0 j Hf He Hd Hrs Hj Hj0 Hj1.
    eapply step_lbu; [exact Hf | exact He | exact Hd |].
    rewrite Hrs, at_addi, Hj. apply rd_b; lia.
  Qed.

  (* [comment removed for export] *)
  Lemma m_ld : forall regs pc w rd rs (imm : bv 12) j0 j,
    fetch_word (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) pc = Some w -> is_ecall w = false ->
    decode_any w = Some (Load SZ8 true rd rs imm, 4%Z) ->
    getr regs rs = at_ s j0 -> (j0 + bv_signed imm = j)%Z ->
    (0 <= j)%Z -> (j + 8 <= L)%Z ->
    RiscvSemantics.step (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs pc mem rom) =
    MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (LDv (sb_ j 8))) (v_addi pc 4) mem rom).
  Proof.
    intros regs pc w rd rs imm j0 j Hf He Hd Hrs Hj Hj0 Hj8.
    eapply step_ld; [exact Hf | exact He | exact Hd | |].
    - rewrite Hrs, at_addi, Hj. apply (rd_w j 8); lia.
    - symmetry. apply u_LDv. apply sb_len; lia.
  Qed.

  (* [comment removed for export] *)
  Ltac lia ::= lia_old.
  Lemma al_room : forall j, ((bv_unsigned s + j) mod 8 = 0)%Z -> (0 <= j <= K)%Z -> (j + 8 <= KE)%Z.
  Proof.
    intros j Hal Hj. unfold KE. clear -Hal Hj HK0. pose proof (u64_range s).
    pose proof (Z.div_mod (bv_unsigned s + K) 8 ltac:(lia)).
    pose proof (Z.mod_pos_bound (bv_unsigned s + K) 8 ltac:(lia)).
    pose proof (Z.div_mod (bv_unsigned s + j) 8 ltac:(lia)).
    assert ((bv_unsigned s + j) / 8 <= (bv_unsigned s + K) / 8)%Z by (apply Z.div_le_mono; lia).
    lia.
  Qed.
  Ltac lia ::= lia_fast.

  (* [comment removed for export] *)
  Lemma tw_hit : forall j, (0 <= j <= K)%Z -> (K < j + 8)%Z -> (j + 8 <= L)%Z ->
    c_eq (TW (LDv (sb_ j 8))) (Z_to_bv 64 Hc) = false.
  Proof.
    intros j Hj HKj HL.
    apply (TW_haszero _ (Z.to_nat (K - j))).
    - apply sb_len; lia.
    - lia.
    - rewrite sb_nth by lia. rewrite <- bz. f_equal. unfold b_. f_equal. lia.
    - intros jj Hjj. rewrite sb_nth by lia. apply bnz. lia.
  Qed.

  Lemma tw_miss : forall j, (0 <= j)%Z -> (j + 8 <= K)%Z -> (j + 8 <= L)%Z ->
    c_eq (TW (LDv (sb_ j 8))) (Z_to_bv 64 Hc) = true.
  Proof.
    intros j Hj HKj HL. apply TW_nozero.
    - apply sb_len; lia.
    - intros i Hi. rewrite sb_nth by lia. apply bnz. lia.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Ltac mlbu F D jj :=
    chain_step; [reflexivity
      | eapply m_lbu with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; first [reflexivity | f_equal; lia] | imm_norm; lia | lia | lia]
      | step_simpl]; vnorm.
  Ltac mld F D jj :=
    chain_step; [reflexivity
      | eapply m_ld with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; first [reflexivity | f_equal; lia] | imm_norm; lia | lia | lia]
      | step_simpl]; vnorm.

  (* [comment removed for export] *)
  Ltac condb :=
    rwH; rewrite c_eq_LBv_0;
    first [ apply Z.eqb_eq; rewrite <- bz; f_equal; f_equal; lia
          | apply Z.eqb_neq; apply bnz; lia ].
  (* [comment removed for export] *)
  Ltac cond := try unfold v_addi; cond_lia.
  (* [comment removed for export] *)
  Ltac condw lem :=
    rwH;
    lazymatch goal with |- c_eq (v_and (v_or (v_sub _ (v_xor ?x _)) _) _) _ = ?b =>
      change (c_eq (TW x) (Z_to_bv 64 Hc) = b) end;
    apply lem; lia.

  Ltac post := repeat split; gres; rwH; rewrite ?at_addi; try reflexivity; try (f_equal; lia);
               try (unfold v_addi; unorm; f_equal; lia); try solve_keeps_cs.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma t_found : forall regs (ret : word),
    ret_ok ret -> getr regs 1 = ret -> getr regs 10 = at_ s K -> getr regs 11 = Z_to_bv 64 0 ->
    exists regs',
      msteps (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs (0x20790 : word) mem rom) (mkst regs' ret mem rom)
      /\ getr regs' 10 = at_ s K /\ keeps_cs regs regs'.
  Proof.
    intros regs ret Hret H1 H10 H11. pose proof KL. eexists. split.
    - mlbu F_20678 D_20678 K.                       (* [comment removed for export] *)
      stepb_tk F_2067c D_2067c ltac:(condb).        (* [comment removed for export] *)
      stepret F_20690 D_20690 ret ltac:(exact H1).
      apply mst_refl.
    - post.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma t_loop : forall (i : nat) regs (ret : word) j m,
    ret_ok ret -> getr regs 1 = ret -> getr regs 10 = at_ s j -> getr regs 11 = Z_to_bv 64 0 ->
    getr regs 13 = Z_to_bv 64 m ->
    (0 <= j < K)%Z -> (Z.of_nat i = K - 1 - j)%Z -> (K - j + 1 <= m < 2 ^ 64)%Z ->
    exists regs',
      msteps (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs (0x20798 : word) mem rom) (mkst regs' ret mem rom)
      /\ getr regs' 10 = at_ s K /\ keeps_cs regs regs'.
  Proof.
    pose proof KL as HKL.
    induction i as [|i IH]; intros regs ret j m Hret H1 H10 H11 H13 Hj Hi Hm.
    - (* [comment removed for export] *)
      eexists. split.
      + stepn F_20680 D_20680.                      (* [comment removed for export] *)
        stepn F_20684 D_20684.                      (* [comment removed for export] *)
        stepb_tk F_20688 D_20688 ltac:(cond).       (* [comment removed for export] *)
        mlbu F_20678 D_20678 K.                     (* [comment removed for export] *)
        stepb_tk F_2067c D_2067c ltac:(condb).      (* [comment removed for export] *)
        stepret F_20690 D_20690 ret ltac:(exact H1).
        apply mst_refl.
      + post.
    - (* [comment removed for export] *)
      eapply (runs_trans (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) _ (fun r => mkst r (0x20798 : word) mem rom)
               (fun r => getr r 1 = ret /\ getr r 10 = at_ s (j + 1) /\ getr r 11 = Z_to_bv 64 0
                         /\ getr r 13 = Z_to_bv 64 (m - 1) /\ keeps_cs regs r)).
      + eexists. split.
        * stepn F_20680 D_20680.                    (* [comment removed for export] *)
          stepn F_20684 D_20684.                    (* [comment removed for export] *)
          stepb_tk F_20688 D_20688 ltac:(cond).     (* [comment removed for export] *)
          mlbu F_20678 D_20678 (j + 1)%Z.           (* [comment removed for export] *)
          stepb_ft F_2067c D_2067c ltac:(condb).    (* [comment removed for export] *)
          apply mst_refl.
        * post.
      + cbv beta. intros r1 (R1 & R10 & R11 & R13 & KC).
        destruct (IH r1 ret (j + 1)%Z (m - 1)%Z Hret R1 R10 R11 R13 ltac:(lia) ltac:(lia) ltac:(lia)) as (r2 & RUN & A10 & K2).
        exists r2. split; [exact RUN | split; [exact A10 | eapply keeps_cs_trans; eassumption]].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma w_loop : forall (i : nat) regs (ret : word) j m,
    ret_ok ret -> getr regs 1 = ret -> getr regs 10 = at_ s j -> getr regs 11 = Z_to_bv 64 0 ->
    getr regs 12 = Z_to_bv 64 m -> getr regs 13 = Z_to_bv 64 Mc -> getr regs 14 = Z_to_bv 64 Hc ->
    getr regs 15 = Z_to_bv 64 0 -> getr regs 16 = Z_to_bv 64 7 ->
    (0 <= j <= K)%Z -> ((bv_unsigned s + j) mod 8 = 0)%Z -> (Z.of_nat i = (K - j) / 8)%Z ->
    (K - j + 8 <= m < 2 ^ 64)%Z ->
    exists regs',
      msteps (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs (0x20764 : word) mem rom) (mkst regs' ret mem rom)
      /\ getr regs' 10 = at_ s K /\ keeps_cs regs regs'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_S9Memchr ()) [] "#,Hsp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000g001XS10g0024S11p,1Kg002QS12g002oS13O1O2S14g003TS15g0044g004TS16g0057S17g005US18Q!s%&3O1O1S19O1S1:O1S1;O1S1<p,3bufO2S1=O1S1>O2g006:g007hS1?Q1?Q10Q!t:$8CS1@O2!s6$@Q!th%Q12Q!su%AO2O2S1BO2S1C!s]'@Q1>O2S1Dg009kS1Eg00:ES1Fg00:cS1GQ11g00;CS1HQ17Q!t},!sz$I!u&%JO1S1Kp,1sO2S1LQ1@O2S1MQ1AO2S1Ng00;mS1OO3S1PO2S1QO2!tO$CQ1Qg00<KS1Rg00<jQ!v5$=VS1S!v2/TO1S1UQ16Q1KO1S1VO2S1WQ1VQ1FQ!tz$>;S1Xf2O1Q1EQ1Vg00?ZS1Yf4g00A:S1ZQ1U!v%$3O1g00A]S1[O3S1\O2f3O3S1]!s_%Q1Yf5Q!sU,8Q!tK%^O1S1_Q!s[%`O2S1ag00B9S1bp,1sf3O2O3S1c!sl,6!sl-S!sl$O1S1d!si&e!x5$CUS1fQ1KQ1OO2S1gO3S1h!si,7!tW18!so$!v1&iO1S1jO1S1k!sy&lO2Q!st$f4!t[%m!sp,8!t[1!sc$nO1S1o!sc&pO2S1q!sf%g00D;O2S1rO3S1s!sl,9!t^1S!t^/t!s,%u!sv&v!t['g00E^O2S1wO3S1x!ss,:!ta1tO1S1yO1S1z!si&{O2Q!v1%|!s\,;!s\-IO1S1}!sT&~!t?'!sA$tO1S20O2S21O3S22!{U'Of:!|-$f:p,1K!{w$23!t+$FQ!{R$Q1Lf;O2!zx$Q!zp$24!sF'5f?!yS$GAS25g00G^S26p,1Kf<!sX&S27O3!t:'1Q!sD&=!sD&f<!xc$H;S28f<g00HW!vi'!vc%29!s6$JO1S2:O2S2;!tp%<g00I4S2=Q1W!s%$?g00INS2>g00K0g00KiS2?g00N:p,4RCa1!tw$OZ!s4/Q9!s4+O4S2@g00RXS2Ag00T8S2BfA!vz$K!z,18!xY-!s/+S!ts$!u&%C!s/'DO1S2E!s4%!s8%F!wb%2Gp,3memp,3romO5Q2AQ2Bf0f@!s>1!vY&!xY'0Q!|w$2HQ!|r%!wx%S2IO3S2Jg00UWS2KfAf0O2O2O2i205regs'pB0120O2pB1000!s+ki211mpB1121i221j!s1$2i233ret!s3$3i244regs!s4$4S2Li251i!s4$5S2Mf0!#5H$!u\$DQ1PQ!s:%!s1$1Rg00W?Q1RQ2L!u8$5Q!#59,Q!#54&]Q1cQ1hQ1mQ1sQ1xQ1|Q22Q23Q!zg-g00W`S2NO1Q!zP$!yX$X?f>f!#5D$2O!z`%f>!{O&@O2S2Pg00YlS2Q!zw'?O2S2RQ1AQ1[g00ZMS2Sg00ZiS2Tg00[IS2U!yq$\5S2VQ!s3'US2WQ1F!s3$]3S2X!s3+QS2Yg00^5S2Z!s;'^`S2[g00_?S2\Q2\g00__S2]g00`?S2^Q!sQ&Q2[Q!sG$Q!sB%cS2_!#8J$aNS2`!uo$!}9$ag00b1S2bQ!s<&OO2S2cO4g00bXS2dO7O6g00c8!t%,]O2S2eg00cZf0f2g00dLS2fg00dfS2gg00eFS2hO2S2iQ1EQ!s9%ff0f2O2Q2hO3dg00fR!t>%f1O3O4S2ji264__ffpB2126i278__varmap!s8$7i285__wit!s5$8!x-'AQ1OO3g00g1S2k!z=%f0i297__arith!sU$9i2:7liafas!sf%:S2lO3S2!#8F$FQ2R!#=S$gNS2nQ1AQ25!s:$AO2O2Q1G!s3,O3S2og00gkS2p!xl'!y&$q!xl%Q2SQ2T!xP$Q!xX&Q!xS&Q!xN&Q!wq9Q!wl$Q2cg00hRS2rQ2aO4Q2dO7Q2eQ2j!v:%!v-%!u}&28Q1O!#61$0!ua%!uV'sO3S2t!#7t'!u;$q!xf&uO2Q28Q2u!uK&S2vg00i9S2w!|#+Q!{z%5!uZ'A!#7_'xO!#8V'OQ2xO3S2yg00i`S2z!}9'E!uT%1Ff0i2;1x!}]$;!s>-!zN%jE!s9%f1f0O3S2{O1i2<1y!sU$<!s[%S2|!t]+1Ff0!sq'OO1S2}g00jcS2~Q1R!tJ'!u4$15!sS0!s1-RQ2f!sK%f0O1O2!t4&30Q2N!uH$f!{q+31O<S32Q2x!s%$!s?$2xO2S33O<f4O4Q!up$kHS34!vF'BO2S35!#33%!w@$35!s1+!v_$36!s4&!v{,DO2S37!wT&!#6I-g00l9S38!sO'CO2S39!t+09O2S3:Q!s|+1G!sS'EO2S3;!tC&<O2S3=!#7S/-0!vQ-Fg00ljS3>Q2Ug00mJS3?g00n6S3@!sD%n_S3A!s1%oHS3B!s1&iS3C!#Fb$3DO2g010GS3E!sC$110S3FQ!s%%2NO1O1S3GO1S3HO2S3IO3Q!t'$Q!sV$Q3GO2S3J!s:1!s_&2S3K!s9&2NO2S3LO3S3MO3S3NO3g011OS3OO2!}2'O3!}4'g!xM%P!st$P!tf%2YS3QQ1Ff4O2S3Rf2!}Y'O4S3Sf1Q!sD%3O2S3TO4!}o'g0137S3U!}t9!~3AQ2bg013[S3!#:F$!#D>%2S3W!~C&g014>S3XQ2\O1Q!t49g014`S3Y!sB:5DS3Z!sB7f6O6S3[!tsA!th&!yg$\Q!#4--O7Q!tfA!t#@g015hS3]!t2-!vx$^!s4'8!v&+_O3S3`!vJ%6KS3a!se%6nS3b!vf$aQ3WO3Q3\O3S3c!#5u&!tk'!uUA^Q2rQ!sy$Q3_Q2aO3S3d!si&S3eO8O8O8!#6i:i2=4__x1pB012=i2>4__x!#3C$>i2?4__x3!s4$?i2@4__x4!s4$@i2A4__p!s^%A!}&2!#6F'f2O3Q1?f5Q28f4!#9o'!{V%6f2!zI%fQ11Q2nQ1Af4O2f5O2O3Q28f3Q11!s\&S3g!#CU912=!s+$>!s+$?!s+$@!s+$Af0Q3=Q3<Q25Q!#37'hfEp,1Kf3f4f5O8!#<7&B6__sat1!s6$Bi2C!s6%2!s6$Ci2D3Hi!#:%$Di2E2H!s2%Ei2F1H!s1$FQ28!#Su$1f?!t:&iO2g017Qf@!#F9$g0181S3j!#8l%!s<%3S3kg018QS3lQ3kO1O2Q!sI+A!sI'mQ3lQ3mO1Q!#I{,Q2>Q2@!#Gt%EQ!#H52S3n!#H8'D!sA3o!#H;$2JQ2KfE!#Gi$S3p!#9/%0O2f0!tR&B!tR'qg018jS3r!tO9F!tO6s!tO+E!sA3t!tO/Ff0O2S3uO2S3v!tR'g019DS3wQ!s%4fE!#PJ0:!#7&$x!#K5$3yg01:fS3zg01<JS3{fCQ!#7W'!s%&HO1S3|O1S3}O1S3~O1S40O1S41O2O1S42O3S43Q!sr$>3S44Q42Q1YfEQ1{O2S45O2S46O3S4!#TS-TO1S48!tU%49g01?TS4:!s^&pO2S4;Q46O2S4<O3S4=!t-%A5S4>Q4<!sA&?O3S4@!sA%BUS4AQ4?!si&vO2S4BO2S4CO3S4DQ1p!s@&lO2S4EO3Q1lg01D6S4Fg01EYS4GfC!v=$4HO3S4Ig01GAS4J!x&&!y:'Q4I!y;44K!#NP0Q4I!#NQ$4LQ2IO3S4M!yT$Q4IO2S4N!{H$G\S4O!t$02gQ1Wg01I>S4P!vH$!vN$!wu$g01IkS4Q!s7%O2dO3S4R!vp'O!vh&SO3S4TfE!xi%4RQ42O3n010!s#$20001g01JNS4UQ2G!wP$9O1S4VO2S4W!uL3XQ4KQ2fg01L0Q1VO1S4YQ3X!s1$O2S4Zg01LRS4[!|b$g01N<S4\Q!te,_Q1[Q!u&%1_!u&&]!sC$7Q1jO1S4^!u2%Q4QQ!s2$!sK&_fCfCg01OoS4`Q2fQ2gg01QbS4aO2S4bg01RBS4cg01T5S4d!w=$!#\N$CO2S4e!s7$EQ1Vf0!s?'DO2S4fO3i2G1b!|G$GS4gQ2fQ1VQ4eO!zt'!w~$hf?O6S4ig01TSS4jQ1=O1S4k!#BC&>O2S4lQ34!#XX$!#Sx%4m!#5#$4n!sN&4mO2Q!#Cw-!sH&!#7J0S4og01U8Q29Q2:O2S4p!#IP%29!#Co'2:!#I+$1OQ2;!sf3q!sK'9O2S4rQ2Sg01U`!sw%f1O3pB0000i2H2Ha!ur$HS4sQ!sP$!sa'!s{/!sF$tQ1[i2I7__sat65pB212Ii2J!s7&!#;e$Ji2K!s7&!#;p$Ki2L4cstr!s4$LS4u!t2$F!#M+3!#BB$!y_$v!#M1H!#=R%^Q2cO3Q2bQ3^!#M7A!#=D$S4w!#<[,1f0!z#$f0O3!#;^$S4xf0fEO1!#;'&M;!#P<%_de!#Q7$MS4yQ!uA$!#=Y%!uD3!u:-!#AY9!#C<8!#OsD1VDS4z!ub,S4{Q!#Cl93O6S4|!#AG,4{!#@`<!v:%!#?~$S4}!#@%&!#a5&0O2S4~f1!z?'!wp$5!#?64AS5!vp$0!#>n$O2fEf:O3!vi%!vZ&52Q!xu+!s%%3>Q2UQ3?Q3NQ!#I-0S5!#I1'!#H~$!y?&2O2S54f!s;'!#I#%f3Q3TO4O4S55!wGC!yrJaO3S56Q4z!#Eu&tO2S57!wD'58!#G2^Q57!t$$_!su+9!#F<H!t`&!s^,:O8S5;!xMH>!#Eo$S5<!wG,!#]l$0!#4^$5=!v}%>Q10f3!s2%!#eq%f!#UM%5@f3O2S5A!#E,@S5Bf!#p;%fEf6fJO5!xx/O?g01VkS5CQ16f0O1Q16f1O1!#<'&6f2O1!#Ud$!}e'H!t_%!s/%1O2O3S5D!tM%!sI,2!zf%Hf2f0O2!sc&6f3O1!sA$3!#5~%5EQ5D!sB&4O1!t$$!sB&g01WIf2!tJ%f0n20!#;|&12!s-%0i2N2b!#BQ$Ni2O2b!#IK$Oi2P1n!s1$PS5FQ!uR45E!v:$N!s+$O!s+$PS5Gf0Q1K!#go38Q1SQ2EO1S5H!#gF'5I!#=v$5JQ4W!#W/%5I!#J@'1HQ1KQ5J!uy$Q1KQ4WO2O3dO4!w<$FS5K!#@%&!t<$!su$Q4Q!s2%!#<a$5LQ4WO3S5Mg01WmS5NQ1VQ5JQ1V!#F;-Q3wfGQ3yQ3zQ3{fEQ!#D5%5OO3S5Pf0!#?&15Q!s^+!s%35PQ3yQ44Q5OQ1YfG!#D^$5RO2S5SO3S5TQ49Q!#DC$G!#DC$5UQ5SO2S5VO3S5W!sf$>Q5V!s<&XO3S5Y!s<$AQ5X!s_&vO2S5ZO2S5!va$\!#D9%G!#D9$5]O3Q1lQ4FQ4Gf!#k[$3S5^fF!u@3_O!#OG$GQ!#C=$!v-+F!v-,D!v-+`O3S5aQ5J!sm3b!#Cs-Q!#Cn$!#CO0!#Ah&!#AC$O3S5cQ5a!vQ$aQ4RQ44Q1Y!s2%O2!s1&!se&z!se-z!xG&d!#c>$!#D40Q4UQ5LQ4VO2S5e!tr3f!w{=a!w{'`Q1YfF!w{&gO2S5hO3!wx,F!wx&iQ5hO2S5jO3S5k!wx'j!s<&lO3S5m!wx'l!s_&!wx$nO2S5oO3S5p!wx&F!wx&q!wx/D!|/%rO3S5s!#MS2Q4Zg01XIS5t!w9$?Q5aQ5L!sK/g01YmS5u!vw$RQ5dg01[`S5v!#EL']SS5wQ5uO1O2S5xg01^SS5yO=S5zQ5FQ!~$;SQ!}x/{!}x&|!w@$J!w@&}!~''{!~'3|!~'+5}!~'2~!~'1{!~'-{!xb$Q5eO3S60Q!}{&|!}{5Q3wfH!zv,F!zv'61O3S62!xS&1YQ!s2$!y}%62!x\%63O2O3!~I464!yL<!sw+61Q1YfH!sn&5O2S66O3S67!yO,H!yO%68Q66O2S69O3S6:!yO&69!s<&;O3S6<!yO&6;!s_&v!{Q%!yF&H!yF$!yC/F!~=&6=f!#T026>!~=,d!vT$O!vT6!u?'f0Q!u|%Q5|!so3?Q!sr5R!sr>Q61!#:S%!sr5@!sr0!#3},5T!sT6A!t',5T!~q&48!~q,48!~q%6BQ5VO3!#9r6!#9u$DO1S6CO1S6D!{$+6E!y~,6E!so&!#5{26GQ5_!}+%`FS6H!}+$@!t|5g01aoS6IQ6B!#4i&o!#4i,o!t,&J!}I$VQ6Fg01cbS6KQ4bg01eUS6LQ4b!v}'U!#OU'Q4:f0!zk$7!zv$O2Q69!wT3S!sU/Q68f0!sM1!#Oy$5V!#6\%T!sp$g01gHS6MfGQ3>g01i3Q16Q1UO1S6NQ1VO2S6Og01iSS6PQ!s9$Q3yQ5SO4Q3>Q6OQ!s=0OO4Q2TQ6OO1S6QO3S6RO3S6S!sZ%Q4bQ2fQ4Yg01j3S6T!u-%!{E$6O6!te&1p!te$jUS6UfGQ6SQ1pQ4ZO4O6!#4G-4UQ5|!#3w$6!#3<&!x<$O3S6!#?5&6E!#4016V!#40'6!#?516XOBS6Y!zO1WQ6!#V?26Z!#;2/5cQ5W!z[$WQ4RQ4>!u=$WQ6B!w/&WQ4R!#:K31!#:K$6F!u8&[!t33\!z1+lAS6]!#87&WQ!z\1g01mdS6^Q4RQ6BQ4Rg01oWS6_!#87$Q5wQ6^O1O2S6`g021JS6aO=S6b!#82@!|0/c!vr&d!u#$W!u#&e!w$'c!w$3d!w$,e!w$2f!#82/!t$$!}2'c!|'&gQ6!t<$h!#85%6d!#3k5!s%'fI!#8;+G!#8;'iO3!#42&iQ1YfI!#7?%jO2S6k!#=e-I!#7<%lQ6kO2S6mO3S6n!#7<%1YQ6nQ49!#8u%n!|>$S6o!#8u8p!#8u5!sq+6m!t/&qO3S6r!#8/&q!tR&vO2S6sO2S6tO3S6u!#88%I!#>X$6vO3S6w!#8>+G!w^%xO3S6yfH!tX3z!~w269!#7M6!ti&f0Q!uH%Q6d!so3{Q!sr56!sr>Q6m!#8A%!sr5|!sr0!|p-6<!sT6}!|p36<!t7$<!|p$A!wV$<!#DW'6<!#6l&u!#6l,u!yg&~!}2<g!{1%7!x:371Q6>!}2$23=S72!}2&6<Q6g!}2124aS73!#BC%6~g026TS74!}2,7!#r`$75g028GS76O=S77!}2?!}5%CO1S78!}:+79!}:%7:!u/$d!u/&;!}:&79!}:27:!}:+7;!}:17<!}:0!t$$!}:&79!#BF$70O3S7=!}7&7:!}7>Q3wfJ!}:,H!}:'7>!}:+7>Q1YfJ!}:$O2S7?!}7/J!}7$Q7?O2S7@!sZ&>Q7@!s9&AO3S7B!|>&1YQ!s2$!xd%7B!|G%7C!}G87D!t|3!sn+7A!tI&!se$EO2S7FO3S7G!}-&J!}-%7H!#BC-H!wO%IO3S7JfI!t<3K!|73q!vT6!tP'f0Q!u+%Q7:!so3LQ!sr5s!sr>Q7!$:_$!sr7M!sr0!}'/u!sT6N!sC,!#8_4!$=U+!#B&$!#mj$7OO1S7P!s2%Q!zm,R!yk-R!}>%7S!t>3TQ6z!|t%::S7U!|t$@!ti5g02;cS7V!|q%!ti$7Q1nO1S7W!tq-n!tJ'X!tJ&7WQ7X!tJ&YQ7Sg02=VS7ZQ4bg02?IS7[!v~'t!{v$!$7<$2A<S7\!#BL$7!#Sn$O2Q4a!vf'S7]!w]0!s]$Q7\Q7Ff0!sP2^!sP&1r!sP04AQ4>!#CY$7?!{d&Q7E!s''!sh/_!sh'g!sh8Q1r!|q%f0O2S7`O2Q!s'%!ss8a!ss'w!ssAQ1gO2S7bO2Q7bO2f0!s&%!sr0cg02B\S7dfG!#d3/!#j,3PQ1FQ54f1!$,c,7e!#g|Y4{!$%CC!#b,/7fO7S7g!#bj'7g!#b8H!uC&1?Q4~Q10f0f1!$$I$?Q50Q10f1f2O2S7hO2S7i!#al4f0p,1KfIf>O!#gY07j!vL@!v7Fe!#e~+e!uCP28f0Q11f1!#d$$7kO2Q28f1Q5@!#p1/!u9+fI!u;$9!u93l!u9&5<Q!#dE,If:fNO5S7m!sT/O4Q6sf?O6Q6jf>O6Q6lf@!#I`$6u!#7#%nQ6UfI!#Jl56t!#K'76q!s=549Q6m!sT9k!s=9iO4Q6QO3!s$%S7oO3S7pQ1vQ4ZO4S7q!tt+3yO2S7rQ6MfIQ7p!th%!#L9'Q!#L4$6t!#L4$S7s!#Km/g02DHS7tQ7:g02EhS7uQ7WQ1Z!#4N$Q1[O3!#;^$v!#=$&R!#>&%w!#=t&R!#=t2v!#=t+w!#=t1xO@!#883w!#6x2y!#CB,uQ6JQ6v!#S>=7PO1S7zO1S7{!#81+|!#81,|!#6e%}!t73~!#81'FPS80!#81,w!#811H:Q6J!#CM&k!#CM,k!t&%81Q4_Q6vQ7}g02Im!#7l$K`!#S5+6vQ!#R^+Uf0Q7uQ4^Q1ZQ!#|}&!w0%Q7H!#<N2!s`,f0!sE/!#S8$6vO2Q4U!sM$OO2g02MSQ6vO1!{-,lO2!{'%7pQ1l!#Qc87w!#C<$82!xW'|!xW%83!xW'|!xW282!xW+83!xW0OBS84!xW1wQ83!wF285!#Gn/!#el$81Q4SO3Q6!#Ki$wQ81Q6x!#GG683!u$&6!s~37!xF+O7S88!tK%g02PbS89!t0$]Q4_fGfGg02RUS8:!wv%THS8;!#9|&Yf!$+}%8<!wF/!$$f%HO2S8=!#9g'8>!s]'!sE%GO2S8?Q8>!wk&8?O2Q8<fC!w[&w!t%$!#3`71pQ6vO4Q7pO3Q1`!wt&S8@!#5-%4wQ4xf0fI!#|$&!#5O%8A!sG'}Q!#xk&I!#xk%!#8848B!#xk2!#xP,!#w|D!#w6D!#vaJ!#xQ+!$R+$2!$?=&8CO3S8D!#;x/O8S8E!#v|N!uU->Q!#v\-!t5,Ff3!$<k3!#v^1Q!#9+1?!#WD@!#46,8G!|S&HQ86!|V&8G!|V3H!|V,6!#6/08I!#L}/!su$!#5,%8G!#L}$86O3S8J!#L}%8HQ!#L}?!#M'%K!#M'+I!#M'&8K!#M''8KQ1YfK!#W?$8LO2S8M!#M--K!#M-$8MO2S8N!#M-'8N!s9&O!s9&AQ8O!sV&vO2O2S8P!#gO'K!#L5$8Q!#L5-!$k7$8RO3S8S!#MK38T!uJ&8Sf!#rA28U!#Ji77JQ8!#W%28V!sC,!#R>77z!x/'O1S8W!w:-W!#8=%X!sy1Q7K!#3v$V;S8Y!#9>%!tI4g02WdS8ZQ81!#9A&d!#9A,d!t&&[!#<m%!$c-;!s%%y!tp,\!s,%]!s8,^!#K++8^!s~&_Q8Xg02YWS8`!#5F$[JS8!#HD&7IQ!#HD,!#K#$8SQ1e!w~%bQ2h!#:61!#QA$eO2S8c!sb/Q8Rf0O2S8d!sZ-S8e!#JJ+!s2%2gg02]=S8f!{c$;!#Q}&2!$Tv$8gQ2g!s{%f0!tL/!#F{'!t?%8ff1!t>%h!sL$!|i%!$#h$S8!#F|%Q2{!sU,2f!~W$j!s{&1000S8kQ8i!sI,!$&m$8l!sI-g02]Z!t9%!$$88!tm$!$$+$P!ts&8kpB1!s;$112Pf0!u_,I!#4'$mQ1O!}p$F!sA+p,1K!u|%F!#3+,!s[$JO1!$5X$i2Q1z!t8$Qg02^:S8nQ1<!sR+O1S8oQ8o!t7&!s{+Q2f!sM%!v3&8oO2Q8n!s^$<Q4G!sV$p,1K!#4X%1<!sO&4GO2!$6G/!$2k/!$UP$A!s+$B!s+$C!#6\'pQ3JO3S8qQ3LO3S8rQ!$UG8!#JzE!$P6Cb!#Mq,8s!#:?B!#O&9!$7K94O6S8tQ7f!$7N,8s!$Q2>!#:'3AS8u!$PY,!zd$0!zd%vQ1?f3Q7h!#8h&!$i?$!#:4?AS8wf0!$85%KO2p,1KfKf8f@!$1t18O8Q1Og02^WO6!#>E%FQ7\!~Q$gO2S8xg02`?!#\5+8yO6Q8c!#@<&7!~E'zQ6UfJ!#@?3lQ7I!#L441pQ7H!#LK77F!s=9A!#MO77@!sT9?!s=9>!#MO/!#MU%8{Q1e!#MP$8|!uK,lO2S8}Q6MfJQ8{!u?%!#MP27I!#MP%8~!#GZ38H!#EX$90!#=6&W!#>,$91!#>&&W!#>&190!#>&'91!#GZ0@!#:W291!#9\1!s@+7tQ8XQ7uQ17Q1SQ1^!w}$92Q1ZQ92!#M;5!s%;8\O1S93!#;5+!s$3S94!#9A%92Q94!#9A$95O2O2S96!#;L9ajQ!#hb$7JQ!#;q0g02cQS97Q95g02eD!#hY+97O1O2g02g7O;!#hP@!#`Y,9!$QD%99Q7tQ91Q7uQ!u}+!u1$!#Qv%9:!wX&98!wX39!wX,:!wX0!#BY/9!#}i'K!sj$dO3Q96O3!#BV%99!#BVGL!#BV+J!#BV&9;!#BV'9;Q1YfL!#h[&9<!#BS-L!#BS$9<O2S9=!#BS'9=!s9&!#iJ&AQ9>!sV&!$&y0L!$&y3!${+$3S9?!#BJ2!u;&9?fK!s?1!#=g'9!zn18SQ99!sj88Sg02hjS9AfJ!#RT%4_O2O2!sT28U!yT%jK!#Aw%!sy4g02l2!#Aq&!#I8$!#Av,!#II&dO3Q4_fJg02me!#@w$oX!#@B+KQ1\O2Q!#O9+f!#hS'fF!#A+&\!#N[$K!#5B58R!#5B78Q!#4>78P!s=9O!#5B78N!sT9M!s=9K!#5B5Q1\!#PA%O!#QJ%fJQ9@g031KS9!vv%UO2Q!wT$1OO2fGO6O7Q9:f0O!#:_$FO7O7Q86!s71O7Q1YQ6r!#^U$9C!#VP%o!#]&'9D!#R;%r!#]&$9E!#]&%oQ3yQ6q!#]&3q!#6X%9FO6Q7;!t=/!sn$:!sn&GQ6MfH!vM669!#^{86!s=91!vM-S9H!sQ%!td46!td'I!uE&:Q49O2S9J!tU%9H!tI%!s_49!s_'KO6Q6e!vm21YQ5P!#Mg$9LQ!$+i$RQ1{!vZ&M!$,6%P!uj&NQ6M!sI%3yQ5O!t;35O!t;'OO6Q5}!vZ04W!s51JQ4MQ4N!{i&4h!{b-Q2I!~/,P!sH'eQ9P!#DF&!#Wy&O1!s/+fC!#DR-V!$IM&!sD&!#DX&Q8uQ!#@0,EO2S9Qp,1KfEf2f:!#@32Q!$Z\$Q4!v;$E!}/64H!}/84E!x\84C!s=9?!}/84<!sT9!y`942!y`0R!#?N'9S!#ZP&S9TO6!#p+/2KfF!#8c5!$Bz,f0O2S9U!#8B'5iQ9UO2S9V!#8;+V!s9&W!#8;+WQ5n!#84&!$BE&5rO3!$h7%G!#rD/!tTE!#DB$9XO3S9Y!tX%f0Q9XO2S9Z!tW,Z!s9&[!tW,[!tWJw!tW;!t>'Q1r!t+&\!t?,\!s9&]O3S9^!tB']!$PI&!tAAfQ!$}|%9_!tK5!st-Q1w!su&!$R+$!st1g032mS9`fE!u034!#=X&42!v^&aO3S9b!uF-aO2S9cO3S9d!uI'c!s<&eO3S9f!tS'e!tS$S9gO3S9hQ1pQ9_!#=K%HQ!tK$!s<'!s4&!s`$9g!s4&!t+$9e!s4&!tP$9c!s4%!tt%9a!s4$fE!{1%g034YS9ifEO1g036FS9jQ3yg0385S9kQ2iO3S9lO6Q!s'%j!sx$!s>'m!s>+!sC&1p!sC'!s6&l!sS,nO6Q4Ef=O6Q4Bf;O6Q4;f<O6Q45f:O6S9oO4O4O4i2R3HjK!w;$Rf0O1Q3lQ3q!tn$9aS9pQ!$kG$1W!#?I$f0!#Zf8!#Y/$7OO1S9q!#FT0r!#Df%s!#[b19ti2S1r!tI$S!$re%1!%<a,\O2S9ufEO!$mQ,2HQ4fO!%=43eO!%C#%9v!sA3pO2S9w!zU&CO2S9xO3Q3uO2!s$%S9y!tP,3ti2T2r!zB%T!s8$v!s2&!$t[43sQ9tO3Q9yO2i2U2r!#W7$UQ4IQ!$o|6Q!ux5zO!$o}4!um${fDO3S9|!sD,4LQ4!z{$}!sX4eO2S9~!uw%:0!sE4pO2S:1!{@$S:2Q4NO2S:3O2S:4O2S:5O2Q!$pv'4XQ9zQ4ZQ!$nr%Q!$nm$!#l3$CfCQ4!#pv$cQ4iQ4yQ5!#WR3!#WX8IQ3MO3!$cP2:6!#~\6!$c[%Tf4Q3RO4O4S:7!#WWCY!#Wn[!$cJ$TO2S:8!#ir&6S:9!#k<C8!#XEZ[!$$IF!t[,7S::!t9+5;!%&e@!#XY3?!s+$@!s+$AS:;!%&@7f0f2O3Q!%=x&S:<Q10Q7kf!y8$=Q1?f6Q10f2f4!|B$:>Q10f6!sE%?Q10Q3gf5!%Ff?!%&==S:@f0Q9QQ1@!%%/$>fEf2f6f:fJO9!#@J/?Q5KQ5MQ!$_d4!$_/'5^!|w5:A!#i$15bQ!$Zc'5s!sW4Q4ZQ5zQ5~Q!$U{7!$Tx'6=!t:6B!#f;1!$S/-6?Q!sF5!$R[,6@!sF0!tz$6AQ6GQ:AQ4ZQ!$Js'6ZQ6\!s;'bQ6fQ!$Ff7!$D{'6y!tx6C!tX2!$Cf-6{Q!sF5!$C:,6|!sF0!tc%}Q71Q:BQ4ZQ77Q7<Q!$>:7!$<?'7J!tc6D!tC3!$;F,7LQ!sF5!$:r,7M!sF0!tc$7NQ7TQ:C!tc$!$8j;Q!$8e'7YQ7SQ7ZQ4bQ!$8#-!$7T-!$76-!$6X-!$5o-7cQ7dfGQ7jQ!$/O':;Q!{R$!#Hv$IO2!{Y-I!{W$>fNO9S:E!{\0!$/a97nQ7qO6Q7rQ7sO6Q!$'y,7yQ7~!uk&!#~]'85Q87!s;'!#}A%Q!#}<1Q8:Q4bQ8;Q8@Q8AQ!#z[&!#3=2!#7a,!#7DD!#6Kf!#5Z,8E!#5Z^!u@4<Q:=Q:>Q:!#zR&4!#X/+f5O2S:F!#5-XQ!x52?Q8IQ!#y57!#vl,!{x4!{52!#vP49r!#^m,r!#am$:!%X72:D!{f0!#v/3Q!#v&$8[Q8_Q:GQ8`!xu$!#ta68b!$=V,!sF&!#tE-8d!$=v-:H!|,,!s2%2gQ!#sw0!st-1!#sw1h!sC$Q3lQ8iO1S:I!#R`%3lQ2{!%e9$2gQ8j!sj&!#:[$JQ:I!s@'l!s@-g03;K!#s]C!%M,%!y4'J!x:$<!s+$;f0Q8mQ1Og03;lfI!$<pa!#@C98sO6!{tC!$?p,!$@o\2r!$'u,7!|`KS:K!uh&8v!#>p'Q7i!%%P+2O2S:LQ28!%B6$!$'y<S:M!$@n%!#p[$4!|=02O!#pO&8xQ!#p6-8zQ8|O6Q8}Q!#m@27tQ8HQ!$;`-8^!#hh+:NQ9s!#hk&r!#hk1:N!#hk+s!#mE2!#`\$:DO2!#`=89CQ9DO6Q9EQ!#_I69GQ9IO6Q9JQ!#]I89LQ9MO6Q9NQ!#\UH9|Q:5!|h'YfE!#JV$:O!}=&1Vf0fE!};,!#\^%fDQ:P!$5>$fDO2Q:Of@O6Q9{!#[O$9S!#cY+!t3$}Q:4!t3&4hQ4gQ4iQ4LQ!#Yg$JQ:0Q:3!tS0eO2S:Q!tS-Q1g!tT,R!~i-!%U}$V!#Tq$:SQ:Qf>O6Q9~!tY,e!tY-:2!#_=,E!t//9x!t/,T!sH&9_Q:T!t/&9_O2!#Ri&:1Q6M!t+&pQ4E!#`z24EO!$gh&!#S#&!s$%Q1WQ9y!#Pj/1!w9&UfF!#QG11!$:'$:!$9Y'E!#X7$!sI1!#Qj':W!sA3pO2S:X!#Qj%DO2S:YO3Q2KfG!$J\$O2O2!%HM;3!#FL4!#Th%!$`o2O!%Fv,If!%i2%!vi$T!%HD'!ta$3!ua&ZfH!u>24!ua&[Q8=!sA5!uY,\!sA3!uY$]!uY&G!v>$2KfJ!#J~$O!$M8%!sW&a!vf'I!vf45!t3/^!sA3!t3$_!t3&H!t3'Kf5!vaB7!va=L!va=M!va?7!vG&`!uB'K!uB48!uB/a!sA-!%uc%!sY&2KfNf8!vC4Yf9!sf/b!sA3!v&$c!sp&L!sp'Of9!v$@;!v$=P!v$=Q!v$?;!tu/d!tu0<!tu&e!tu&O!tu'Rf<!ue4=!sS&f!sS&P!sS'Sf=!uH>?!uH=T!uH=U!uH%S:g!uK9?!#y#$!tX%R!tX'Vf@O2g03=Ug03?AS:hQ26!%at%!$@f,:ifUO2S:jO1S:kfAfVfUfTfSf=f9f5f1!#J[&KQ!#;v'WfDfL!#;v0g03?a!t`$FQ15Q:kO1S:lQ:jO!$6f%g03@LS:mQ1OQ:jO2S:n!sD%!%g}7!#A<&!s9&2|Q:lQ:nQ!%g1M30Q:k!sZ'F!s],:h!sW05!s:$m!%AJ%!s<%g03@iQ:jQ:j!#=F%!u$%oO<O<!s>&:oO<Q!%jp=UO!%<I%:pO!%jp,:pO3S:q!ulK!s~+}Q32Q:pQ:p!t`'pO2O<fHO4Q:qQ4kQ4lg03AVQ1OQ26Q:ifWO2S:r!xq$B8S:s!yf$8!tS$!#?d+!wW&rO2S:tQ:rO3!{O&0Q:rQ1O!sO,tQ1O!$Q0%!s[%!t4%X!|%%FQ!%jC+YO2S:u!%i=-:u!%M?1!sP&[!vC&!#C'0Q4nQ4oQ4pQ4qQ4sQ4tQ38Q!&/m%!sj&1M!sx/1N!sh238!&$R%^O2S:v!tZ0v!s`0!&${&`!tY8p-!%jg0!#b82!v9$3|O2S:w!$:~/8pQ!%ix$LO3S:x!#b\&!#bx5!s/%J!sP$!sM4:x!#c<1!sJ$!#c=6TO4S:y!#IkAg03BR!#adO!$;'85O6S:z!#cgG!%g>$!s+%_Q8CO3Q3WO3S:{!$<p&:|O7!%MUW:{Q4zQ2!%gN'!t]F!sS+!%ilG!#fUVW!$?E/!#MbD!#e}ZW!$RN0!uC,:|!#WFWAi2V4__p!#5Y$V!{_3:s!$?`$!~k$f0!#9@$f1!#WR,2O2S:}!#3F-}!#3F,f0!&2d$:~O!%ir'!%Ho$!#O++!#ff&4!#Nv$!sK'!t:&!#Xf1O3!#X_KA!s+$V!#^8'`!%Ya+6Q:if`O2O2f`p,1Kf7f8fMfU!%j0&!s+$J!s+$Ki2W!%XY%!sC%Wi2X!s7&!sN%Xi2Y!s7%7!%j6$Yi2Z!s7&!$Yy$Zi2[3z!%Yc%[i2\3H!s3&\!s+$L!s+$DO4!$Yj2!#U52!~HD!|_X!$YY%`Q2aO3!yv$W!|jIWQ2rg03C6!tz$`!s+$9O2Q1KO3S;0!~H';1O7S;2!#V;B!trI8C!tr3;1O7!$[:X1!&9`+!$p2$Q1A!{9%Q28f2Q!&97%;3!sP01!%Qp$!zT+3!sU%3!sU&!zR;f0fVfW!z+$I!#Vs1=!#Dg;BQ:GQ1Ve!#Dk9W!#Dk6!#DN'0Q4]O2Q2I!#DG$B!#GG/0!#F,=C!#F,<X!#F,<Cf0O2S;4O2S;5!t4'!t2<D!t2=Y!s>1S;6!t5/Z!#G<%;7!#G<0!%rq5!t0<Z!u<43p!#4o$!sg/F!sg;1f[!w?=:V!%m4$;8Q2KfF!$vy%!u};H!#nK4;9!tv+]!sA3:!v$/^!v$';!v$0!t,%!sl+3!sl3!t{0[!t{&<!#T>$4!#L`1a!sE&=!#S/$5!u@>L!w5=a!u=3>!u=/b!u='?!#LU5:`!tP&@!#RL$8O2Q!%w%:O!tP=!%6a2;A!tP/e!#PI0f9!$&%+!sg%N!t$;9fc!v{=!#Rb$`!}9&S;BQ2Kfdf9O2S;CO2f5Q4JQ;BQ;Cf1g03CYS;DfdfNf9f=f0O5!$/S&]2K!th%]i2^3A1!#JO$^!#g{$!#gy'10121!#gy,Fi2_3RUN!s3$_!sS'1!sS:!up&!sy'1!sL,12;000i2`1epB212`i2a2KC!sW$ai2b3R1!#^I$b!t_Ec3R1!$-/$c!t97!sS1d3R!ua&d!sSEe2R!t#%e!sRC!s+$UQ!#_B$!{3;2!ya=G!x_7!y^%H!#W%2!#8Z,UeO!#:&$Rf0O1i2f1s!vH$12f01021112`1112Pi2g2s!#?/$gi2h3HK!#:t$hi2i2HR!s2$ii2j2Hm!sv$ji2k2Hi!s2$ki2l3Hal!s3$li2m2Hj!s2$mi2n3H16!s3$ni2o3H15!s3$oi2p3H1!&-W$pi2q3H!x>&qi2r3H1!uC%ri2s3H!x'&si2t3H!wc&ti2u2H!s?%ui2v4Hret!s4$!$44$!s@%!sl%!t#%4!&Ht$!w=$!&HnWQ3Ff@O1O!&Hm'Q2OQ2PQ2mQ2oQ2tQ2v!#TR/3F!%a:$S;EQ!&@8-1Q15fEO!#FM,!&@I$;F!#TWJ;E!#W,0!%kE%!su'!s>%S;G!t7&O1S;HO1!#WvQ!u5%Q;H!s^'!sa'3!sa';Gg03EGS;IfE!uJ'!$HM%!tF%2O<O<!&@A%!&@6';FQ4jf!uS$!#Rs$5fF!u{$34Q!&?6&!&?'-3h!#Su4!&@/%!sH'7!#Sk1!#UG%FO2S;J!#Xg$;K!#Sr3!v$-!#Su+g03EkS;L!#Sz0}O2S;M!s:%g03FWS;N!s1%G!sM$!t1%O!#T4$8r!#Sb$!#S~'LQ;!$7x&!$h37!$7l%Sf!%tT05O2S;Pf3!%7j+O4!#HWC!$hsU2cQ4z!#S<+3^O3S;Q!#Ff&!#QmB!t$E!&=Q'S;R!$|lH!t`&\!$|N'O8!tVf!$8u'!sr`!#J1$:8Q8CO3S;SQ2b!#J4,!t$_;Q!sr$c!srJ!#Y;P7O6!$m=05:!#Th$!$,4Vi2w4__x!#7q$w!s+$!&?54F!#_g&6!#;b$!}Z-!{A%T!~40;T!#5v'f6!#LV,4!#67'26!#T[$!&?`+!sm$Uf6!#mv%f9!#U#$5!#D}$0Q11f!&Lm$f6O!$<_>0!#T|;!$-]$w!#U0$!#U&'FO2Q15fJO1Q;KQ25Q!#3l%!#3|$f1f3f4f6f;O;!#N/,B!s+$C!s+$!#T%%!s+$!$/_$!vL$3ip,1KO2Q!$Jj$!#>:$B!&=94;VQ!$K',!sE5W!wY$!$JG09ufB!#DU-!&`0'Q11fA!#bl%S;X!sJ%!$J;4!&hw'Q26f@!sV+Y!sz/9wQ1r!#Ou3!&g}$w!s>5!&gR&!s>3~O2Q21O3Q;!#uy'!s$'S;Z!uR,!#AR&B!uv1!sG$TQ1WQ;!s2'!#I2:C!v[6[Q;WO3Q;Z!#<7%UQ!$W?43wfBQ!$jR'@!$jR&;\O3S;]!$S{%;\Q1YfB!$_D$;^O2S;_!$jX-B!#r4$;`Q;_O2S;a!$VT';a!s9&b!$Wm';b!sY&vO2S;cO2S;dO!$T,$U!s@&lO2S;eQ3DO2S;fO!%6e$!sC'`O2S;g!#:G%hO3S;i!#K5+;!$6#&;i!v/6j!wh1Q;i!#{j$;kfAO3S;l!sD4!t;$m!yv-!yF,nO3S;o!sX4eO2S;p!#v$$;q!sE4!uQ$r!z>,?!sv+sO3S;t!sW4!vw$u!zL$S;v!sE4!vc$w!zS$S;x!sE4!ww$y!t\&z!sE4~O2S;{!za$S;|Q2KfBQ;iO2S;}O2S;~O2S<0O2S<1O2S<2O2S<3O2S<4O2S<!$PR+!w<+!%>g%TfB!yo%4RQ;\!%|T4!#Ym1Q;j!$Q4%B!$Q42@f@!$Q4,!$,^$!#|y$@O2S<6!s7$E!%>8/A!#ck$01!%B`'<6O2Q;g!$XX$!%=:/B!%=:0!%=74!&KD$2fBf7O3!sQ5!$R`EN!$R`3!$AzM!#<T?!&4k$!#>JK59!#<vY!#>%@SQ4zQ!&7o'Q3[!#=05!$QnY<7!v~3!&6J$4!#aw$?Q:Ff6!#;f'3!~q%<8f4O!&T[SS<9f0Q1B!$Hi,Bf2fIfM!#iI/!$QB>!{h%3wfD!#6N+B!#6N&<:O3S<;!$xT9!#7=4<;!#6y%<:Q1YfD!~$%<<O2S<=O3S<>!#6|+D!#3'$<?Q<=O2S<@O3S<A!#7#%<@!s<&B!#7#'<B!s\&vO2S<!%b#$!#6|'D!#;f$3D!s=%`!s=,!#x8'3!#6X4<!$N>2!v'+C!v',A!v'+EO3S<F!&1}3!#3K/5cQ<F!v%$F!&1U+!s2$O2!s1&!&1;95e!w'KF!w''EQ1YfC!$~U&<G!#:{-C!v}&HQ<GO2S<I!#:{'<I!s9&J!vz,J!sY&!vz$K!vz1C!vz,S<L!v}/C!v},S<M!w$6Q4ZQ!&0}'<F!&0}1Q!&0x,Q5vQ5xQ5yO=!$Wq;!v/+!$ju'1Y!s2%!vz%43!z-&NO!%j:5!vn04D!uV&4E!yK14h!yD=O!$Jg1<:!tj>f0Q!tV%!&'b3Q!so5<!u[?4!&@V&!so@!z~-<>!sQ5!s}+<>Q6BQ<@O3!%|B1O5Q<DQ4ZQ!&'p'!sn4Q!&'k$!&'Q$<@Q6FQ6KQ4bQ!&'G-<?!#:|'!&'G'4!&'G'4<!ur3=!sU/Q4;f0!sM1!#;S%@!|N&>!x]%6MfD!$w%5<=!$w@7<:!$w@%S<PO3S<Q!sR%!$B12<=!}P$!&&s%<>!$6#$6UfDQ<Q!&&n,6XOB!w81A!&%g3!~t4A!wD$A!&%d+<A!&%d'!s=$!~t4101Q!&%Y2!wj'!&%Q&<A!x52Q!&%L,Q6_Q6`Q6aO=!$_\;!y/+!&=#'1YQ5k!%~@'!s=$O2S<R!|cD5!%[M$UQ5q!#34%SO3S<T!#37+F!#Eq$<U!#3:%VO3S<W!|y6X!y<24<!u$>f0Q!tl%!%|B3Q!so56!uq?5jf0!soE!xg-4@!sQ5!xg24@!~+$@!%}[+!s2$!#4a%@Q!%}A9!%}62Q<OQ4ZQ!%}-'4@!%}-1Q!%}%,Q74Q75Q76O=!$c`;!ut,!&GL&1Y!s2%!xg&Y!#8]%Y!xgE\!xg']!xg&Z!#8u-G!#8u-[O3S<\!xa6]!wp25l!tz>f0Q!tf%!%wx3Q!so5n!uk?5Xf0!soE!xa-5p!sQ5!s@+!%ZT5!&$^+<^!$^;+<!%SE%<_!z#4Q4ZQ!%UD'!t<4!$f{/<_!$f{25oQ1!%Sv25\!%ww&!%Ss3!v:%!%Si'5[f0!sM7!%wq<5SO2!s'&Z!s''!se5!%wn?5!&\N$<`O2Q!s'$!sp?!%wk?5O!$TQ$<aO2Q<a!%wk,!so,g03GifD!#MJ4F!#MJ%Ff;O!#MJ5!#IA%!$^xT5:!#Jw/!%w/N0Q5=f1O2S<bQ!$u:$!$,?7!$H6%Ff6!u/8<7Q!#JE4Ff6fMfQ!#JE14Q5nf<O6Q5gf;O6Q5if=!%98%p!#\5$6UfF!#<O55o!#<f75l!%5m75j!sT9h!s=9`!%tc0<cO3S<d!%>_&!tn+!#>V&FQ<d!tb%!%:}3o!#=v'!%nd1:!%N0$<e!}x&!}a$O3S<f!#p_%<^O!$_i0<eO!$_i&<fO!%N0=5pQ<f!#6;:5pQ81Q<SO!%t7:8Q!%,y$S<g!#3N+h!#3N,h!#3N%i!#3N80!#3N+!tT1g03IVQ81!%al%4^!tI0!%Nz+S<j!t<&4^Q<j!%G-$<SQ<ig03KIQ4bg03M<!#D-+5qQ!#CW+!%t@2!ss$!$J6%<Z!#Cj2S!#9p%p!%sb'!x:$!%sb:<f!w|&k!w|'h!w|&l!w|'h!w|3k!w|,l!w|1!#CX1TQ<l!w|;<TQ4]Q<!&MM6SQ!wo/m!wo-m!wo&n!woA!tG4g03NoQ4]Q!&v+$4^!'>Z%!&u|%A!wX&VQ<ng03Pb!wX%RU!#H`,U!wX>!ss$!wX'[!wX3!&Le%<T!%s_'!~\41lQ<SO4Q<!uT$o!%sb+!wt3l!wt&!#;l&!v<$O3S<q!wt'm!wt3p!wt,q!wt@WQ<q!wt8<W!t<&2F!wR,2F!wR&r!wR7g03T!#Lq'!t#3g03V!%P:'}!%P5,}!%pE%1Q!%k,28Q!%ja,<s!%ja+<s!x&&rg03W!%Pb$3Y!%Pb,F!#cq$<!&6h-3[KS<u!#=o$<\!%T%$!#;o5<!&R6&2gQ<u!#Bd%~!#;T3!sT&21!sT/f0!'U&&1!wD&5]!#YS&!t;89x!t;021!sf2!tC$!se;FQ2!#^l$!uV&\lS<vf!%iJ$K!tW3:Y!sp-!sr/Q!sr%fC!sq+Q<v!t$$!sm0f0!sd&S<w!sg8Q11fC!#FC%x!sr2!vZ1Q!#=<&?!sJ+!#vf$!%mE$28!%m#%<y!#v_%28!sF&!sU+!&nh$!%mE,<zQ<y!sF,3!'LV'!sF%g03]I!%mBQ<zpB!%mB/20Q11fD!uZ$!#g55!&vp3!&v[&!$%R'!%:Q&!'@w,!$%Z0S<{!&v}f!'@j'9O!vf$|!$K/'!#gc'S<}!#gDv!tO&]Q!$#O$<|O3!$LS+!'#M':zO7S<~!$&0I!$LU$0O2S=0!'>z,!&$/&!#\s$S=1!$&Q-!$TBQ!#hE00Q5@!z?$=!'_n'1Q3f!#|}$!#}o$2S=3Q28!y%&!#`q%=!#hV4!$S,7f!{8$FQ2;O2fG!#EX%7f9!$xJ%!#E%&!${^&!}>/<xO2O2g03]iS=5Q<x!zFA!yeE!xuE!wnLcQ4zQ!wMm=2Q=3!$&g%!vxQE!vx%F!vx$Ef6f8O6S=6!#IW4!t>&!',[k4|!|+B^Q2rQ!$TV+=7O7S=8!v~I=1!sc0!',hH!vp'?f1!&Bo$!$Sh%=9Q28!&B|$3DO2!'3}2=!vm+!{c%!$+S%fEO2fEf8O3S=:!zj1O6!%&4&xO2S=;Q=5fC!z[~!z[54{!z1WS=<!z46:L!z+GS==Q!ymp!xy-=!xOJS=>!t=&!xA$f1!x9:S=?Q!wz<21O2Q=5Q20Q!'^yg!~g$!zg'!u<;!$5z&0O!'^t1!tRg!#8x$;!tRD!#7i$2;!tR3!v;%!#Bu6=;!#Bn0eQ5qf>O6Q<tf:!s[/<t!#NU$!sK%1YQ<W!#N[%M!#J%5`Q<VO4Q<oO3S=@!#J9$!#k'3!&nx/<W!$35$6UfFQ=@Q1~!#J\57tQ<q!%5@/<s!%5@+=AQ!#Kw%FQ2F!#Ja1=A!#Ja'2GO!%5@7<XO2!$lQ$!%jn%m!#X9,<c!#Vf1m!#Vf-c!#X3$!#Vf3l!uY+!%n>44=!sh+EQ9RQ3yQ4!%mE346!vC/4=!#kU$!sY'49Q4<!sY4<!sY+!%m<6<;!$7V$!#o4$P!%m9&!wL&;!#pd,<P!#pA$!x#4:!t/+!%7YC;lQ<!%7Y,B!$3w$=B!#JF%1Vf0f!%Ob'S=C!sQ%fAQ=C!#Q1$fAO2Q=Bf=O6Q;kQ6UfB!z+6;!#[x51lQ;f!#\77;d!s=9b!#];7;a!sT9_!s=9\!&+O6=D!%9[0;oQ<!%9[&;!%p?/;!#mv'S=E!#O&&!$2F+!#Tf$1AO2S=F!sS-!sr'nQ=E!#Tb%;n!&N7$<6!sV&Gg03_J!$3D$Q1AO3S=HO6!$2x&;mQ6MfBQ=D!vo%!xd3;h!xd+4JQ;qQ<3!xF0eO2S=IQ!%;61:SQ=If;O6Q;p!x'%=D!%;'0;tQ<2!u5'f!v%0Y!uT2!%-$$?O2S=J!v02!#F0$K!sZ3Ff!$ku$!sO$<w!sE,Q!vC's!~u+=JO2Q=5f?!#d]%=<Q==!#Ba$A!#6R$Bp,1KfAf2f4O!#;o5Q=>Q=?!#?L'!'kw%f!s&$f4O!#ei/!#78&!u6$Q=J!u7&LQ;sO3eQ;ef:O6Q;r!wZ,lQ;f!wZ4f!wZ0vQ<1!vh'`!vh/1r!yk,M!vk'rQ=M!u|&1rO2Q;`f9O6Q;u!wn,p!wn/xQ<0!t+'c!t+0w!t+,!%@=&1wQ=N!t+'wO2Q;cf8O6Q;w!t+,v!t+/zQ;~!t+'^!y\6;^f7O6Q;y!sf,{!sf/|Q;}!zN0~O2S=!%DI-Q21!tv,!%z&&21Q=!%DK%!#>v%Of6O6Q;{!t6,!#:$'!ta+1VQ2KfCQ!$0b?f0O2S=Q!$0Z'<HQ=QO2S=R!$0P'=R!s9&S!$0P'=SQ!$0F+!$04&<M!%vm<!tTB!#oo$=TO3S=U!%vm'=TO2S=!%xF+=V!s9&!%xF+=W!tWJw!tW;!t>'!z%$!t+$X!t?,X!s9&YO3S=Z!tB'Y!#w&%!tAA!~\%!tA1!sj-!%vc%S=[Q1lQ=K!sn<!#6V$!sn-!sX%4U!#3p%@!$8X'S=\Q1`Q=F!sj4;n!sj/!sM$f0!sL-9`f!$6z3!$Jw/!we$]O3S=^!vM-]O2S=_O3S=`!vP'_!s<&aO3S=b!ud'a!%wt$=cO3S=d!ug$!vW&;n!tK%!s<'!s4&!s`$=c!s4&!t+$=a!s4&!tP$=_!s4%!tt%=]!s4$!$M<$;\Q9ifBO1!%w:-!%wI1n!%w>%`!%wN,=GQ!#9a/!#54%!~q&!#3~%!~?$!%KF-!%KN-;Z!$I3+:UfCO!$v00!$Kg+B!$Jo%!sG%!%K,4!$R\/A!sS0!st&X!$RY41!$RY91!$RY91!$RY,2KfD!%L0+!s$'!%L8=!$;B33tO3Q!'k_'!$u4/Z!%xx0:[!v$-E!v$1!%KT3!v$0D!v$7]!v$54!v$:4!v$:4!v$1Gf!$U_3!sU-a!u4-F!u41!%LU3!u40E!u47_!u455!u4:5!u4:5!u41H!%M[&O!x4C7Q!+;|;!'%21!t@%!$r^$Jf!%Ja:!%MY'Q11fH!v91!%ML-Yf8!v92!sS11s!sS3!v-88!v-:8!v-1K!%NQ&O!x:-!%ND4!t^0I!wq7c!wq,x!sd3!tW89!tW1L!%O8$!w]D;!w]=M!w]=N!w]6!%O'4!u\0L!u\7e!zO5<!wG:<!un:<!un1O!%P1$!wE/!sQ+=!ta2M!ta7f!ta5=!ta:=!ta:=!ta1Pf=!wOF?!wO=Q!wO=R!wO%S=e!|16!%QG$!ui0O!ui61Yf@!%Qn%r!s>5!up8@!up:@!up1Sf@!wQ:A!t?:A!t?:A!t?:A!t?1TfA!w/>;[!vq+U!vq=V!#3y;<H!u#2<C!tx2<<!tq5D!tq1WfD!v054B!so245!so5E!so1XfE!yiBG!yi5;6O3Q!%7N2!t/$5Z!tQ26!tQ6H!tQ1[fH!u@36j!s\5I!s\1\fI!u,@K!u,6:O3Q!%6S1!t,%8L!t>5L!t>1_fL!z>4M!sI1`fM!t_>O!t_6>O3Q!%5u71YfO!t'1cfPO2fefQfcQ11fb!#Vz%fQ26fa!#Ro$`fMfIfEfA!%[20!#i/+!$;b_!#oJQ{Q8t!$as-!#xtU!#gH$56!#et&5:!#s6Q!#s0,<bQ1?Q50f!%L?+1OQ5@O2Q5AO!#s<@!#oG$fd!$?f$p,1KfdfTfY!&L90!#Xf$Q11!%W$%bO2S=!$mf%=h!#X|&FQ1G!#\W%Q1!$Ut&Q!&ly&!%Wd$GQ!s^+i!sP&!s'$FQ:~!sV&!t:&O!s}/Q5=!s~431Q=ifVO6!s|$!$Y1$g03`j!t1%Q1A!#Y#$1Q1LQ=f!sC$aQ!u5$!sB'!+RV+!uH$jQ1AQ2lO!$yj&=j!$yd'Q25!s5$A!|7%G!s3,O3Q!+MW+cO2S=k!sV$s!}&&!%,m&!s=$O2S=lO2Q28Q=l!st'!tT+Q11fd!s<&S=m!t\3m!t\1m!t\/m!t\6Q11fe!su+n!td9n!td&o!td&o!td+!%4;0jO1O1S=p!%^Q,f!x+&S=qO!%4N0j!%4N/=qO3S=r!%4NJ=p!s?/!%46$!tL&sO!%46UjO1Q=s!%46=Q;Ifj!u,'!%41'j!%41'=qQ=!$8u&=qO2O<fYO4Q=rQ4jfk!%49-!+=b%!%b='hO2S=t!zx&!#}]$tO!%b=7jO!%b=7!+MG'Q11fi!x:+!%c8/=u!%4o7Q11fk!y9+!t%64!sO-!{3'S=!%b_/=v!t|8Q11fl!t%?!+OM'kO2S=w!sy0w!%6m8mO2S=x!yf&yO2S=z!#4g/-!%6s6!x9&>Q2UQ!%6t140O2S={!%cp2:wO3!$sp,J!%c,%!%6m-!sX2={O3Q3K!%cx'O!%dI4!t?%!xi$!s7$;N!s+$O!%8O&~!}N$!sB&!%8W%Q!%e\'8q!sW-L!#lq-!%e#3!%8C2!s+%Rf2!%8C%6O2O!&IP+;Pf3!s?&7O2!%8O~!%8O'\!%d`$=|!$v_I!%7zQ!$7<$iO2S=}O!%8,L!uMg!$60$W!+0d$=~O3S>0!u[x!$xf'!%:Wc8DQ2b!${3L!%8aP9O6!$|YA7!+T$mQ>0Q2b!wL'!+SH'_O3Q57O3!uXx:!uXC=}!uXo=|!uX6:8O3Q=}!uXL!t0A~!%AO/!sr+!''z$!s$/!%#cWwi2x4__x!%No$xi2y4__x7!s4$!&[A$A!s+$V!#7r>!#9`%6!$EU$!%>4-7!#9[1!sP+4Q<8!sQ19!sQ3EQ1FQ8Ff!%_{$f:Q28f9!#:_'!sD$26f7Q!%>|$!s=&1Q;Uf:!#U`%f=Q28f:!sZ49f8O!%?:,:O2f;!sY%0Q11!t3&!+yx$EQ1Ff8!'TK$!#H`/!s+G!%&f<!%?E$x!s+$y!#IJ$!s+$Vf0Q=z!#>T6!#DZ&S>!'VW%>2O2Q>2Q=yQ25Q!#<t%!#=+$Q25Q!sM&Q15fqO1f1f3f6f7f8f9f:f]OA!#JH$i2z!+Y8$!#zR$zi2{!s6%!$/Y${i2|!s6%!#Jx$|i2}!s6%!yx%}!s+$!%@i%i2~2H!+Z$$~!s+$u!s+$!%@{&!%n0c!%lGh!#8j$^Q3dO!$Hq,!s<%!#8w%>!}o+!#54@3!$@#0!%m2Y!%lc2!#Oj$!x&$26!%1c&>4!#I`$>4!%lkDc!#P#$fV!%lk1A!#U`;R!#U`5AO3Q!#_e'!%l2>S!#`p<e!#\}<S!#\}/!%l+<T!t+=f!t+=g!#^'6!t&4U!t&=g!t&4:gO!%k~3V!sg;1fh!tk7!%kp$V!%kpAX!$uA4>!th,j!ul=k!ul6!t#%!sf+3!sf9!%k\$Y!%k\+!%kN$Z!%kN?\!v]=n!ts=o!ts6!%k:$]!%k:?_!t<=q!t<=rf!%k7A^!s};9fp!vH8BQ2Kfqf9O2S>6!%jz,>6f1Q;Dfqf^!%ju0!tH$]!s+$!%jhC!s+$!%jac!~N$`!sL$ai303R!%ee$30!t#Ci313R!%f,$31!%j%C323R!%fM$32!%j&Gb!syE33R!%g-$33!t{+!sy?c!tGHd!sLH!%l?M;Z!%l?=!#}m4oO!%xF$!sg$!%kt6212!,+Z$!%j|$!%ji$k!s+$!%k%$!%kH$!+OM$o!s+$p!s+$q!s+$!&xt$s!s+$!%j0$u!s+$!%j6;i342IHpB013!z^%5f0!zh&5i354HKE!sP$35i364HKE!wZ%6!z~Ci374HKE!t@$37!sT?2!sT$83HKLpB2138o").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Ltac ldc F D vv RD :=
    chain_step; [reflexivity
      | eapply step_ld with (v := vv);
        [exact F | reflexivity | exact D
        | gres; imm_norm;
          lazymatch goal with |- rdn _ _ ?a _ = _ =>
            lazymatch type of RD with rdn _ _ ?c _ = _ =>
              replace a with c by (apply bv_eq; vm_compute; reflexivity) end end;
          exact RD
        | assumption ]
      | step_simpl]; vnorm.

  Lemma a_entry : forall regs (ret : word) j m,
    ret_ok ret -> getr regs 1 = ret -> getr regs 10 = at_ s j -> getr regs 11 = Z_to_bv 64 0 ->
    getr regs 12 = Z_to_bv 64 m -> getr regs 14 = Z_to_bv 64 1 ->
    (0 <= j <= K)%Z -> ((bv_unsigned s + j) mod 8 = 0)%Z -> (K - j + 8 <= m < 2 ^ 64)%Z ->
    exists regs',
      msteps (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs (0x20734 : word) mem rom) (mkst regs' ret mem rom)
      /\ getr regs' 10 = at_ s K /\ keeps_cs regs regs'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_S9Memchr ()) [] "#'D[p%1p%2p%3p%4p%5p%6p%7p%8p'2g00<jg0057S10g00=VS11g005US12g002oS13O1O1S14O1S15g004TS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g00:ES1?Q1?g00>;f2O1g009kS1@!sE%?ZS1Af4g00A:S1BQ!tO$2QS1C!t:$g00A]S1Dg01IkS1EQ15Q!sA&O2dO3O2f3O3Q!st$Q1Af5Q!sj$!sJ$2Q!uI%FO1S1GQ1DQ!sf&G!sa$S1HO2g00B9S1Ip,1sf3O2!sr/6!sr-1!sr$O1S1J!so-J!so&K!so$CUS1LQ1<g00;mS1MO2S1N!sw/7!tk12!s}$!vo&OO1S1PO1S1Q!t/-Q!t/&RO2Q!t&$f4!tr18!sy11!sy/SO1S1TO1S1U!sy-U!sy&V!sy'!vn,S1WO3g007hS1Xg001XS1YQ1Mf7O2Q1Yf7p,1KO2O2!tN$?g00:cS1Zg0024S1[g00;CS1\Q1<p,1sO2S1]f8O2!t/$!yB$^O2Q1MO3Q1XQ1YQ!sY$G^S1_p,1Kf9O2Q1^O2f8!vm$H;S1`f8g00HW!uV'!uP&a!s6$!z-$bO2S1cO2!sY$00!s}%p,1K!uM/dg003TS1eg0044Q!{C&!ta$fO1S1gp,3bufO2S1hO1S1i!st$6:!tv$!ty%dg008CS1j!v%$Q1j!t5+^O2O2O2S1k!sR'jQ1iO2S1l!vF%Q1ZQ1[Q1]Q!sd%!u|'S1mO2S1nO2!s_$kQ1ng00I4S1oQ1>!s%$Xg00INS1pg00K0g00Kig00N:p,4RCa1!|-$OZ!s4/Q9!s4+O4S1qg00RXS1rg00T8S1sf@!yH$<!zC1!yQ+2!s2-1!w%$!w8%tO1S1u!s4'v!s/%O1O1Q1DO3S1wp,3memp,3romO5Q1rQ1sf0f?!s>1!xi&!z|'0!z|'G!sm&xO2S1yQ!}F%!z+%S1zO3S1{g00UWS1|f@f0!w8%i205regs'pB0120O2f0!vd%!t2$lQ1mQ!vh-Q1pQ1q!tg&DQ!u$<C!u$8{Q1|fD!tH'!t?/lQ1mg00X?fDf;f<O3!zA%fD!xW&jO2g03b4!w]&!t++HroO3Q1og00\5S1}Q1gO1S1~Q1~!vB%g01L0S20Q1~O1S21g03c_S22Q1q!sk%!}u-!#7H-!x42!s/%:O1S23!w},S24!s3,O1S25O2S26g0110S27Q!s%7g00W`S28!sW%9O1S2!s}$;!sl,<O4S2=g01j3S2>Q1~f0O2S2?!#4a%?g03e>S2@f0O1Q1\!u5$!#61%D;O2S2AO2S2BO3O2S2Ci212bs!w3$1S2DO2!x>$~Q2D!xG<J!xG=I!xG=J!xG7~Q2C!zl&21Q2=Q!uG%1O2S2E!uG'Q2@f1O1Q2B!x;$!tc9N!tc=M!tc=N!tc7!tZ1!vE$F!tZ/4!tZ&g03f;!z1;Q!y|-!sv$!yjD2Q!yF3GO2S2HQ!x`%IQ!xQ,Q!xL8E^O2S2JO2S2K!xL%L!xF'M!xF,M!va<S!va=R!va=S!va%S2N!xI4L!uu-IQ!x?6K!x?>W!t\=V!t\=W!x?=IQ!x56KO3g017QfW!#5`$g0181S2O!sM%!s<&3S2Pg018QS2QQ2PO1O2Q!sI+X!sI'RQ2QQ2RO1!uI<\!uI4S2S!uL+[!uL=\!uL91?fY!tL'Tg039aS2UQ1qQ2S!tL$!t#%!#:&3!#4q4t!z0'V!z?1W!#9%$2X!u+3Yi221r!t\$2!u_'!#9g3!#>Z$!si&ZO2f\O3S2[!uM'!sY7J!sT&\O2Q1NO3S2]Q1|f]!#59$!#>D&2_!tH-!v\&\!tq1i232r!vM%3S2`!tr'{Q2^O!s=+ag018jS2b!wu9]!wu6cQ2YO3Q2_O2i242r1!sr$4g019DS2dQ2df\!#FQ0OO1S2eO1S2f!uS&gg01D6S2hg01EYS2ifZ!w5%jO3S2kQ2gQ1A!sm,Q!s]&lO2S2mO3S2ng01GAS2o!t}&!y['Q2nQ!wr5pO!#>O/!sK$ZO2S2qf[O3S2r!sD31xO2S2sQ1zO3S2t!sc4\O2S2u!wf&v!z^$Q2nO2S2wO2S2!sd$y!|Y$G\S2z!tp/!uL&!zL21Q1vO1S2{!z8,|!#Gt&<Q2|!#Gt$2}!uP3~Q2pg00dLS30Q20Q1=O1S31g014>S32!s6$O2S33g03gfS34Q1sQ1q!}>4g03iOQ1V!w8'M!#IA,M!tK%3!#Lc$0Q!x9$36!u71TO1S37O1S3!#=O$39!sh&36Q39!sh$Q2}g03kBQ30g00dfS3:g01QbS3;O2S3<g03m5g01T5S3=!w3$N!s+$@Q3:g02A<S3>Q1Af]!ts'U!y,%3?O2f0O2Q3;O3i251b!zP$5Q!sl&W!sl+Q3>f0Q1N!sR&!sM%S3@!sP$?!}e,?!tC+]=S3!}S$!#9]$NO2S3B!t9+61z!sj$6S3C!sj'M!se+Q3A!sy'!tm+!sU%!sI$?!yl&!sO$f!sI$S3D!sL$Q2Q!#53%2f1O3S3EO1S3FpB1000!sC,1f0O3S3GO1!sn,2f!x^$H!t<&1000S3IQ3F!sI,3f2O2S3J!sI-g03;K!tR%f0n20010!s#$12!s-%0i271y!u3$7i281x!s1$8S3K!uA&3IpB1127!s+$8S3Lf0!vm,MQ1Dg00ZMS3Mg00ZiS3Ng00[IS3OO1Q1}Q3OO1g00\US3PQ1?!s3$]3S3Q!s3+QS3Rg00^5S3S!s;'^`S3Tg00_?S3UQ3Ug00__S3Vg00`?S3WQ!sQ&Q3TQ!sG$Q!sB%cS3X!#Pg$aNS3Y!xi-O2S3Zg00b1S3[Q!sA&MO2S3\O4g00bXS3]O7O6g00c8!t-,VO2S3^g00cZf0f2Q30!yU$0eFS3_O2S3`!yh'0eff0f2O2Q3_O3dg00fR!t4%f1O3O4S3ai294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;!x{%!w4-O3g00g1S3b!xK%f0i2<7__arith!sZ$<i2=7liafas!sk%=O3i2>1H!s3$>Q3Bg03]iS3c!~h&3MQ3NQ!wt/Q!wo&Q!wj&Q!w59Q!w0$Q3\g01VDS3dQ3\O4Q3]O7Q3^Q3a!u[%!uO%!uF'Y!tD$MO2f0!t}%!tr%!tWk0hRS3eg03C!}?$!xT&aO2Q1<O3S3f!toD`!to$cO2S3g!tr1O3S3hO6!#36&WO2Q3c!#>F,!u7fQ3dQ3Z!vcJ!{='!vhvZQ3eQ!vKI!uu'c!tW3O3O6!#7A'Q1W!#7B+e!#>?$3?O2S3ifS!sN/3i!sN4!#:U,O3S3!#Rl$nhS3kf\O1O6g01VkS3lQ16!#JU$6f1O1!#=n&6f2O1!#6M$!|\'\!#5}$!s/%1O2O3S3m!#7#%!sI+2f1!sI%2f0!#^o'6f3O1!#7_$!#6~&nQ3m!sB&4O1!t$$!#6w'1WIf2!tJ%!#6y:?2b!#C7$?i2@2b!#BO$@i2A1n!s1$AS3oQ!uR43npB112?!s+$@!s+$AS3pf0Q1<g01JNS3qQ1w!wd$7O1S3rO2S3s!#@+%2|!vi&tQ30Q1?Q2|!#_w&!{C&3s!ur$!s1$tO2O3dO4!xD$>O@S3uQ!#A,$!#A&&3t!#@I13v!#C8%3:Q1>g01I>S3w!x4$!x:$2f!#?i+2f!#?i%xQ3jO3S3yf\!#E>$3xQ2jO3n!vT'!vS$Q3qQ3tQ!uG%z!tF3{Q2pQ33g02O7S3|!tj$g040LS3}Q3xQ1H!#@v%1PO1S3~!#AC+!s2$!tX%40fZfZg042?S41Q3<g0442S42!#?[&!#fi$ZO2S43!#?f%1=f0!s?'[O2S44!#?i'45!w+$=Q43O2!{8&xO2S46fVO6S47g01TSQ1hO1!~8'!#as$kHS48!#a,$!#]^%49!#[X%!sM$49!s1+1^O2S4:!s4%g00GAS4;Q!sU&O2!zN%!zT+U8Q1aQ1bO2!#5E&a!sp,bO2Q3g!sX/!s@'aO2S4<Q3Mg01U`!si%!{p%!{1%B2Ha!uj$BQ!sM$!s^'c!tO-12BQ1Di2C7__sat65!yl$Ci2D!s7&6!s7$Di2E!s7&7!s7$Ei2F4cstr!s4$FS4=!t/$?!#5>2g012YS4>Q1?f1O2S4?!#5HGg016KS4!#\N$13[S4A!{s$3O2S4BQ3\O3Q3[Q4B!#5hAi2G4__x!}|%G!si$!|d%[f0!#;<%!~|$12Gf0f\O1!#6/$i2H;!#=I%_de!#>I$HS4CQ!u]$p-0!u`6Q!uQ,g0137S4D!#AJ814`S4E!ur9!#:+D!ui+S4Fg015DS4G!s[7f3O6S4HO7Q32Q3UO1Q4FO8!vF;!v>%i2I4__p!vL%I!u]&1!#iw$Mf0O!#7%%!s4$!x;$I!y^-G!s+$If0Q1Yf\!|/%f\fTO3!#9{,HS4JQ!yB+1!#sK%ljS4KQ3Og00mJS4Lg00n6S4M!xl%0GS4NQ1?Q29O2S4OQ!s?$Q!s:&7Q28O1O2!s6'8O2S4PO3O3g011OS4QO2!wq'O3S4R!zX/;S4S!sr$!z^$2O2S4Tf1Q!s;&!sA-!z6$Uf3!#=M&O4!s2/O4!{;+!xc9!xGA!{M$Q4B!#AT&^O2S4VO3!x]$!{^%1!#9,$4WO2S4X!xp+Y!xK,!tFWX!t0-!#q@%2S4!#@}&S4[!t,+!u6JZ!u'&!si,\O8!z4EJ4__x!#<d$Ji2K4__x!#7S$!#L`&1?!#kH%0!#sT$2!zE$!#>t&!s@$2!#B^,3!#6`0!z]-J!s+$Kf0!#r0$f\fGfIO5!z`/O?Q3oQ!#=R%!#pg5!#V5,4]!#=N$4^Q3z!#=Q%4]!#=Q14^!#=Q+z!#=Q/S4_!#:I$!t4&!su$!#W+%4]!#Tu$3zO3S4`g01WmS4aQ1=Q4^!sY$!#\$+Q2df^Q2gQ2hQ2if\!tj%bO3S4cf0!#=%14d!s[+Q4c!#[C%^Q2lO2S4eO3S4f!#Zs3!#<%&!#?M-Q2df]!tC,[!tC%gO3S4hQ4^!tD3i!s\&4h!#Z092Q!#aD$S4j!v~,k!v/-k!#>K%l!#e|6!uD$h!uD&]!uD&mO3S4!#]954oQ33g045e!#Z?$Q!u$4g047NS4pQ3xQ1KQ1BQ!#Yy/1Q4W!ts,q!#Ys+4q!ts&rQ4lg049AS4s!#@?$;4S4t!#@?%4g!#Xt2A!wR$\O2O2S4uQ3_!w9+!#@q%!uL$\O2S4v!sb/Q4bf0O2S4w!sZ-S4x!s]'NQ!s2%!#Xo%\Q1f!wt'2!#Ss$4yQ3:!sv%f0!tG/1!#Y,1D!sC$Q3E!#?k%3G!s@'H!s]&1000S4zQ3E!s@'J!s@-g02]Z!#XE@L1m!tK$!#m^$!#4F$?Q4z!}k$L!#G|$!#[f%f!{P'2S4{Q1MQ4a!}%'fQ2ip,1K!uZ%?!}C-!s[$]!#Na$!#[e&g02^:S4|Q1g!sM+O1S4}Q4}!t2&!sv+!~A$gQ1?!uy&4}O2Q4|!s^$gQ2i!sV$p,1K!~j&1!#C=%Q2iO2!#>z/1?Q4KQ3OQ4L!#:m$g00n_!s-%oH!s-&iS4~!#5%%Q4OO3Q4PO3S50Q!#:r15!#?j,!#:R$Tf!#Po'O4S52!#:=`BQ3[!#7z,53!#9lB!#@l9!#@794O6!tOE!#9K-54!#@d,53!#9XD!#9P$!#@d$S55!wJ,!#`i$0f!vd$6Q1Xf3Q1Yf1f2O2S57!#7p&f2f3!{,'!#9I9IS58f!#Hh%f^O2S59p,1Kf^f4fV!#9W18O8Q1Mg02^WO6!#AU%>!~'$g!#c|$5:g02`?!#6V+5;O6Q4vfVO6Q1AQ4h!~j%5<g01jUS5=f]Q4Kg01i3Q16Q15O1S5>Q1=O2S5?g01iSS5@Q!s9$Q2gQ4gO4Q3NQ5?O1S5AO3S5BQ2\Q33O4S5C!t4,gO2S5Dg01gHS5Ef]Q5B!sf%Q3<Q30Q31Q2!s{$4gO2O2O6S5FO6!#</,g02DHQ4^g02EhS5GQ36!#6M%4qQ1DO3O!w1$H!#;I&k!#<@$5I!#<=&k!#<=15H!#<='5I!#Rh1!#:>/4hQ5I!#8z=3xQ4mO3!#=x5!#9x,5!$8%'<Q5!$8%%5K!s|2!#9F%2FPS5L!#9I+!tL1g04<gQ3xQ1RQ40Q4mQ5Kg04>Z!#8m$@M!vp$!#8m$m!#Q{'Q3qf0Q5GQ3~!vU$!#S#%!vU%Q4e!#8u1!s`-f0!sE0!#RO$mO2Q3q!sM$MO2g02MSQ4mO1!x_,lO2Q!ye$5BQ2l!y#$!x>0Q3qQ5I!#UE$5M!v[&5!#vF%5N!w|&5J!w|3M!w|,N!w|1B!w|1nQ5N!w|84n!#X|&W!#qc,W!wZ&O!wZ7Q!#q9&!s}5g04B@Q1RQ!#px$!#=u+P!xf%P!#=k+5P!#Bi$5Og04D3!wv%Ef!w93!#=b-fQ3j!wh$!#o`+!#=_-3jO2S5Q!#=_0e!#nv05S5R!#=\+!s2,LQ1<fZO2S5SQ!#p[&fZQ!#oz9f[!#ot23KQ3Lf0f[Q1M!#:121?Q!#M6+!#9B%!#9=%!#M++Tf3Q4UO4O4S5T!#9O`!#=x$SO2S5UQ3[!s7'4O2S5V!#8<'W!#9eY!#KzDg015hS5!s7$5VQ5UO3Q!#N7'!#VY'!#:U95O6O7S5!#NA+3R!#<JZ!#km'S5ZO6!#:nOK!#:t$!x203E!#Tc&[Q1_f2f3O!$A|%1O2f!v|$[!#:w&!$BZ$!#n|&!#ML@!#U7+`f]!#kY$5\f^p,1Kf]f4fTO6!#;-/!#:x'BQ!#kn,5!x^$]Q3cfZ!z?A!yuE!y2E!wf-4F!vxg5[!#={%2O2S5^!vPM\!vP&_f]!vP$\f3fS!vP1!#\MI!#BURH!zBE!#ms,S5`!#B=-`!vQH!#[s+f1Q1`f0!uc$O2Q1`f1!#bP2!#[p-!zb%!yY%!zd'\O2f\fS!#\#15a!#o#05S!#nW-4mfU!sD/4m!sD/5QQ3kf]!#;/'nQ3j!#;/&4KQ5?Q!#AT/mO4Q5BO3S5bQ3j!#;K&!s_%!#;h,b!#;h<N!#;h%cQ2X!#lB&W!#;Z2c!#;Z'2X!#@X1g031KS5dQ1qQ4oO2O7O7O7Q3zf0!yI&>!s7$2oQ2rQ2y!#9T+\!$0<$5e!#>H,f\!#9K+!#:V%f[Q5f!#>U$f[O2Q5efWO6S5gQ2qQ5=f\!v662mO4!s=7jO4Q!#Ds$hO3S5iQ2Z!v5'2oQ2tQ2!#QF&46!#@--1z!te,j!sH'3Q5j!#Mj&!#lI&O1!s/+fZ!#Mv-=!#Mv%!sD'!#M|&Q55Q!#H^,\O2S5k!}+&2fT!#H^2Q!#li$Q2s!uq%5iQ1x!u9/vQ2w!w%0!sx$l!uC0N!uC,m!#=O,m!#BZ%!#IO$nQ5lfUO6S5oQ2u!t<+!#HI%O6!#=|/YO2S5p!s6$|f]!#X1'f0O3!$8c%5g032mS5qf\Q!$70$5pQ5qf\f\!w`%g034Yf\O1g036FS5rQ2gg0385S5sQ3`O3S5tO6S5uQ5tO6Q2mfTO6O4!s$'Q1>Q2_!$;B/1!yv$f]O3S5v!s@21xO2S5w!$70$5x!s^3!$;l'5yQ1|f^f1O2S5z!#3-$!$?j93!#Z]3!$<1'_!#Zu15{!$?j-`!$Cn%5|!$</&!$?m'!t^$3!u>%_O3S5}!tx04!u>&~!u>%60!sD2!u>,61Q1|faf4O2S62!u>%!sQ-5!so%63!so&4!sD2!so-5Q1|fbf5O2S66!v,>7!v,=c!v,267!v,/d!v,&68!v,97!tz&9!tz&:!tz08!tz/;Q1|fef8O2S6<!ui29!sO/!zv$ff9O2S6>!uI<;!uI=g!uI3?!uI/h!uI'@!uI9;!tZ/AQ1|fif<O2S6Bg04GYf=fifff9f5f1O6!tm<>Q5OQ1=e!tq:j!s>1O!$Ws3HO2!vq&CQ1|f>!$GA2!tG<?!v6=k!v63D!v6/?!t11!t/<@!t/=l!uL8!t+$m!t+0!w9&!t&4A!t&=m!t&=A!t&'!su3B!su;1fn!su75xQ1|fBf1!#3b?D!#gA46E!tv+p!tv=q!uz7!t#$!sf+3!sf960Q1|fEf4!u\'64Q1|fFf5!tv>H!vk=t!ts=u!ts66:Q1|fIf8O2Q!$Je:K!t<=!$J}26F!t?/x!}F'G!tB'f9Q!$Ik'!sj%J!t';9fv!uA8!#3_+1x!|X+HQ1|fw!#3_$IO2f5Q2oQ6HQ6If1g03CYS6JfwfJf9f=f0O5!#:k$i2M2K!th%Mi2N3A10!s3$N!#hc$!#ha'1012!#hj%!sF$>i2O3RUN!s3$O!sS'1!sS:!up&!sy'1!sL,128000i2P1epB212Pi2Q2KC!sW$Qi2R3R1!#|h$R!t_ES3R!u4&S!t97!sS1T2R!t#%T!sRC!s+$!#>4'!zM:2!y7=!#rU26K!y7/_!y7'L!zS,!#J5,4eO8i2U3Hj!#N9$Uf0O1Q2QQ2TO1Q!$V$F!$cm1uO1S6M!#`X%6N!#`c'6O!#]E$6P!t}3Q!tG$!$Uy&!$UR%!zA%yQ44!uC%2]!zX00!#J1%S!#8J32gO2Q2A!s>43?O2Q2J!#8z4!$T6-SO1S6RO1S6S!t|&T!#:k%!s\<9O1S6!$M~%6!$r&0!st$WO2S6XO3Q!$W@&!s$,S6Y!uq&2`Q2a!~{62cQ6QO3Q6Y!x'&4Q2d!s%:!$Uj$!tK%^O2S6ZO3S6[!s<-!#xK31!$n30!$hf/6\!s3,O1S6]O2S6^O3S6_!sy:!s%21!s>~!s>E;!u4/!s$yS6`!s,%aO2S6bO3S6cQ3?!$l|;!vp3dO2S6eO3S6f!s]=!sf/`O1S6g!tU5hO2S6iO3S6jQ6T!so,6gO1S6kO2S6lO3S6m!sD$NO3S6!#fU$5Q6!$z0,6!$z0%6oQ6XO3S6pQ!$\+46pQ!}x5q!|-1Q6p!#I^$[!s>51xO2Q43!sW6\!|x6!s?$!~G$p!s?6!~H7Q6p!~I9!u0$T!t2:!}o$!}\$1|f\Q6p!}a3O2Q!$];'2~Q6qQ33Q!$CI'3vQ3{!s;'!$Af$Q!$Aa'!$A?$Q41Q3<Q42Q47Q4CQ!$6P&!#^$/!#z?3!$5v&:O2S6r!s:'O!#z2$6sO3!#z426t!#z46!$5q44O2S6u!$5q/4!$5qO!#eM[!#h2'O6!#h1C!$6$C!$5C,!#{\g6O6S6v!#{_F!u=,!$=B,\O8!s$%!#cvLi2V4__x4!s4$V!s+$I!y&31!#{w%2!#g[,!$6?%1!#`K$4O2Q1Yf5!#hC$Xf7!$6g$5O!$6i+4!$6i,5!$6i3!#d}BV!#at'5kQ1jp,1K!$70$2fGfIfTO9!#Z{/?Q4_Q4`Q!$5R4!$4x-!s%8!$55$!#:[$w!s1$^O3!s-$bO3Q3?Q6e!s-&iO3Q6TQ6l!s-%!~6$!#4j%!#4R3O!$5c0!$50A!s%'6MO1S6xO1S6yO1S6z!#6r+{!#ue+6{!#66%|!#C#6!u_=h!u_,}!u_'S6~!ubdS70!#w,0!$6#2Q!$5z'4rQ6|Q4sQ3<Q!$5?74u!#vL4!$4{-4w!#v;-71!#_j+!s2%3:Q!$4Z1!st-!#uk$Q4{Q1Mg03;lf\!$E=/!#kS2!$/yE!#4E853!#3sE!#3/9FQ!$-x/!sM=!#l]E!$/t'O7!#3+J!v%&56!~X-XQ4IQ!$/O$XQ5^Q1`!#su$!$Aw<f0!$/>,4!}a02!#s8'5:Q!$-q-5<Q5CO6Q5DQ!$,51Q3qQ4^!#k3$72!|O&!{x$O3S73!#gN%6{O!#kA07!$[t$!s1$3!$+sA73!|Z;!$+s$6ZO!$+s6!}X-74!}X,74!}X%75!s|2!|8%!$+n-!tG1g04IFQ3x!$$?&~Q1^!$X9,^!$$2$6ZQ75g04K9!$$5$Ll!$,,+!$#W'!$,,7^!$,,+6Z!|U,6!|U-!w?06ZQ3qQ1N!#IX$77!#kY&^!w126ZO2S78!w4'7!w40!t\&6ZQ77O3!#7J%6Z!tv+f0!t[-!#jg%6ZO2Q77!#oo+!#r<3h!#r<,5B!#qx,!yN173!yN&9!x,&!wn$O3S7:!uC&74!yN39!yN,:!$-E>6}Q7:!yN86}!#8561Q6yO1S7!%5N+7<!yK-<!yK&=!yK7g04N_!yM&!tF4g04PIQ1RQ3xQ!$E]418!t>,>!$-p+7>!yd%7=g04R<!ya%So!#6s&!$-p+g03[KS7?f0Q1AQ6wQ2gO!$-u7!xB+3:Q7?!$-k4!za'S!sM/!xl%!sM4?fZ!#?q%!tO$\lS7@f0Q78!$-g1!$/5$^!sR+Q7@!$/54!#@e%X!sI,!$xN+Q57!#@p'f0!$Wb$!sL'!$Wq$3!$w^+7AQ57!sF,!$Pi$!sF,g04Ub!$F<>!t^$7!s+$8!td&7ApB!$wN+!$1&$^!#Hz'!#By/!#H;,!$0cE!#:99WO6S7B!$&0N!#:^O!#FLB5U!#FL1S7C!$V?IV!$1$/!#FwR!s+$Ii2W4__p!#X'$W!w#33E!#;<'S7DQ5[Q1Xf6Q1Yf4!#;6$S7EQ1YQ1^!$V<5!#FK<!$|x$Wf0Q59Q!$/s0fVO8!#;e/!#;c&78Q3c!#8L%!$tPh4!$6''7F!$rz;4:!$tFt4V!$tFL^!$tA:!$2j2!|#]!{cg!zr-!$37$!$39U!z@8!z4%!y|&Mf3O2S7G!z#V!se%]O2Q!$3Q0fU!z-1Q!$0?/7?Q5S!#75+!$0?17?Q4m!sD/1AQ6}!#Xe$5E!$0376ZO4S7H!$06$7I!s9%!$J426ZO2O2O6!#=o$6}!$0L,7I!$0L;7:!#=o%J!#=o&<!#=o%!$+g&7<!#=o2J!#=o+K!#D?>6}Q7K!#D?:6}Q3x!#P4$!#D?4!#=r-L!#=r,L!#=r%M!#=r9VBS7N!#=u,K!#=u1Wm!#=r%!%_C%F!t1%O!#a,5!s%D6RO1!s$CS7!$FZ&7OQ7!$FZ$S7QQ6^Q7Mg04Y`!#>n$[S!x<$!#D`,^g04]FS7RQ7Kg04^iQ4~Q19O1Q1QO2S7SO2S7T!#I&&!$d626!$d6+7T!#Dt7^Q7T!#Dt+^!#Dt/^!#Dt2^O2Q7T!#Dt,!yZ2K!yZ&U!yZ'L!yZ&V!yZ'L!yZ3U!to,V!yZ1A!yZ1~Q7V!yZ83:Q1>Q3yQ6~!yf$~Q3xQ2A!${z/101!to$V!to&W!yN:_IS7X!yN'!t@3g04`lQ3x!#DE&~!#kY;37!xo5Y!#K?+7Y!xo$fBQ2Ag04b_!xk%d!$K6&!wM+!%Oz1!#KG3!s{$!#KG%2<O4!%QE%C!#O|$!x$%!wh,26Q3qQ6^!yX$!{H12e!t}02S7Z!$<0&5!wx226!wx,Z!yi726Q7Z!yi+26!uB8f0!%Qi$7[!u&&D!u&,f?Q7Z!y{-1A!xI$!#5n>^O4S7\Q7I!#\Z%^!#5k3^!#5k&f=OA!$n'>!#Jz'xO1S7]O1S7^!x4,_!{7&`Q7W!{:'_!{:3`!v@,W!v@7!|'&_!#5#,_!#J[%W!vW+7`Q1!$n02!s%+f_Q!$lt']!th%a!uq&Z!uy'O3S7b!sM$AO3!$nQ2!#]s;!sY%6bO3S7c!#]Z&S7d!#]]Ue!zC76bQ2A!#4]&a!#4]2bO2Q2B!#4U5b!#m@$!#4U%b!v9?`!v9,!x#%!v66f!$=i%Q7`!v6Kf!#cKr!t8%7c!tR>7cQ1V!t;%!#;b5!zU-g!ya-g!#9T%h!#5:2eQ33Q!#;]'!tG4g04fEQ1VQ7QQ6eQ7hg04h8!#4I$ik!#:62eQ7RQ7`Q!#9w$i!x@'d!x@3e!{r,i!#9w7eQ7i!xH,!$Gh-!uo$!#9w0eO2Q7i!#9w<`!#8-%j!|r'g!}f&k!}c'g!}c3j!to,k!#9w>7dQ7k!#9w>!%7A$VQ3jO3Q7!yK%dQ1VQ2J!#:&7k!tz&l!wn9!#9}&!tF4g04k^Q1V!%QC%!#9}2!#7y&38O!#9x1m!#9x,m!#9x$;Q2Jg04mQ!xU%oD!#9x&eQ!#9xIm!#9x7<!#9x9HQ3qQ6e!#9x0!u$%TO!#9x1n!#9x&G!#9x2!$h\+7n!#9x7HQ7n!#9x+H!uB,!#9e'=!#9e,8Q7n!#9e07d!#y{$5Ef_!#9e2!~\%4S7o!#:#6bO4S7p!s@&7!$O7&7H!sR67a!$O%%!s$'!t%%!#:X3e!#:X'6!#:XC1Q!#:P$q!xd,r!{h&sQ7l!{k'r!{k3!%@8+7l!#:P=r!#3m,r!#:P%l!#:P+s!#7==!#7C%a!#7C+_!tn%t!#7F4!#6h2S7uQ3?!|V$!#:fE!sS%6iO3S7v!#7C&S7w!#:PEx!#:P7iQ2J!#56&h!#562iO2Q2K!#5-5i!$$Q$!#5-%i!v9Eb!v9,!$,o$7y!v9GzQ3?!#:i$s!v9Ez!#:S2S7{!$,+'7|!v9'S7}!v<6~!#:_8v!tH>7vQ!$-#%S!$-#,S!#:@$80!#;~$!#:y5!z~,81!z2,8!&,B$S82!#612x!#lv/!ta4g0517Q80!#I00!%Q#%!#l{%!&-K,Q6lQ82g052jQ3<g054]!#m$+!#?c%!#m$9!%iF,!#m,$l!yi8lQ3q!sp$!%YL'8!#q-'!$v{26l!}S+83!#<17lQ83!z%,!$Xp/!tN/!#<1$lO2Q83!#5F1v!#H,'a!#5F6iO4S8!$\u&!#5O'!#5>Jt!#5>1O3S85!{/%!#5C3bO2O2S86O6!#WH4s!#;w$8!&15$<Q8!%mN%88!vY&81!vY287!vY,8!#n9>7wQ88!{'<wQ8!$\Z$Q3qQ88!tU&9!zC7g056P!zE'!s{3g0586!sr$K!sx%g059i!yy%;\!yy,1Afa!$^,$8:!x;+g05=OS8;!#mM$!}m$!$+M$!$^B'!z_'!xo,Q8;Q1Afb!ss$f0!sT7!%gi'!sT$!yH%!sM1!wK,8;Q1N!sG$S8<Q1!$yo&1M!w=3<O2Q3!#I=/8:fZ!#]#$7w!$7-$!z&7!#4C$4S8=Q85O3S8>!s9%!y=4l!#]y-7w!$94$5=faQ8>!$`g+O@!#;u@!$Eu,8?!yb&@Q89!ye'?!uN3@!ye,9!#;m<!sr$!#4a&?!#3X$89!}W+8!sQ%!#8Z>!#8`%c!#8`+a!tv$!#8]C!#KZ:S8A!#<$<8A!#KyQ|Q8@!ss87!#wN&6O!uy,6O!#7\%B!|?3~!#7\0!s}3g05?0Q6o!#}T+6W!#7W+6!%#l$Q6XQ8Bg05@c!|W%BV!|W0b!$~7$8CQ!#7\<!s}$!#7W&X!uj'S8D!|2,8D!#7f/X!#}^%6WO2S8E!#7a&!$n+26X!yG,E!#7a7XQ8E!#7a+XQ!#7a-!tX-F!#7d&XO2S8GQ8E!#7g,8CQ3kfb!#}a&7|!#}a'b!|o61NO4S8!#7O&8=!s/'!#8,[y!#8,3!#FK$!$#$98@!#6>%IQ6P!vW'O!|x3I!vW+6P!#7_2!$qX$!#7E+|Q6V!z}:2O7Q89!$qv2J!v[-7l!sD3A!sD/W!sD1!$rq=!~`&AQ2dQ6n!ta'S8J!$rz$8K!$G538J!$f~$8LQ43O3S8M!sE3!#8R$N!}y&O!sE4lO2S8PQ5pO3S8Q!sE4gO2S8RQ2AO3S8S!sE33?O2S8TQ2JO3S8U!sE36TO2S8V!tJ&W!sE4VO2S8X!u[&Y!$G_$8JO2S8!ue$[O2S8!u5$]O2S8^O2S8_O2S8`O!%a9&5eQ5fQ5gQ8K!$uT7!va%!zV'!zq\5h!zZ3S8a!$v,08MQ8`!$'0&6Q45Q47Q8L!td%8a!$tG08OQ8_!u9'lQ5mQ5oQ8N!sS+!$s^+2oQ8QQ8^!sS&2!%87/5S!~=,b!su'pQ8b!~I&5pO2!$rz%Q8P!t+,l!t+/SQ8]!#En4f0!xb$!#C~/2AO2Q8RQ5E!sn&!#B]&!#BJ%2oQ8UQ8\!st'i!st0J!st3JO2Q8T!st+3?Q6i!#=<3i!#=<'2oQ8WQ8[!#6O+5mQ5nQ8V!si+6TQ1N!si31N!si0YQ8Z!to'XQ8FQ8GQ8X!si,VQ6X!tT4X!si+5qf\!}R+!s4&!$Rs%!s4&j!#?V%!s4%f!uN&!s4%!#d<%!s4&_!v`&!s4%[!#=#$Q!$xc,6ZQ!$x0&!s'-rQ3?Q!$xU&8cO6Q!s'$5rQ6T!s>,dO6Q!s'$5rQ6V!s>'!$xs-!$x}06YQ1XQ!$xi-5w!%jg&\O2!#3~$5y!}z/f1!#xf$!${<$[!sK'!sE/!$_071!$_091!$Sd8f1!$Sc,!$ym$!s$,!$yw=!#7p2Q5{O3Q!$yN1!$y:-5~!ug'_!uB'61!tX04!ug/^!ug44!ug:4!ug:4!ug:4!ug-62!ug3!sO'63!t}'`!t}+5!sn05!t}/_!t}45!t}:5!t}:5!t}:5!t}/6!wdH7!wd567O3Q!${,769!u_'b!u_+;!tP08!u_/b!u_48!u_:8!u_:8!u_:8!u_/<!w\36=!sS09!tb/c!tb49!tb:9!tb:9!tb:9!tb/>!wAF;!wA6?O3Q!$|}16A!t50<!uD/f!uD4<!uD:<!uD:<!uD:<!uD/BO!{\61Af=!tZ/g!tZ4=!tZ:=!tZ:=!tZ:=!$`b0jf=!v|F?!v|6!$}|/l!$yz6!tA'?!uP/i!uP4@!uP:@!uP:@!uP:@!uP1mf@!w0:A!t?:A!t?:A!t?:A!t?1nfA!vgDC!vg5!s?%0fo!#Po2!v|,p!v|?C!uD:D!uD:D!uD:D!uD1qfD!v[8E!s}:E!s}:E!s}1rfE!vABG!vA=s!vA=t!vA?G!u&:H!u&:H!u&1ufH!v#6I!sc:I!sc1vfI!ue@K!|i6FO3Q!%$F+!uB1K!tE:L!tE1yfL!u$4M!sI1zfM!tf>O!wM={!wM=|!wM?O!tN1}fPO2g05DIg03?AS8eQ4;!%Ge&|O2S8f!&,7$1fQf}f|f{fzfMfIfEfAf=!%5A$ftfsg05F5Q!sS&!&+D%8fO!&,T'!&-Q,!t,+~O!%Hl$S8g!$GF0g03?a!u%$?Q1eQ!tb0}!s[+hO1S8iO1S8jQ8hO!&a2+@LS8k!tO$hO2S8l!sD$S8mg00i`!sz$!$i+%O1Q1?f!$M~$8!s9-!%jK$jEQ3GO!%%]$!$ND&8jQ8lg00jcS8ng00<KS8o!sy'!t{$1e!sz0!s1,8o!#bo&ef0O1!wd&8Q8iQ8lQ8nQ1?Q!sr+8!sl1e!s:$k!&%i%!s<%g03@iQ8hQ8h!#aH&!ue$pO<O<!s>&8pO<g03AV!v+'g03B8S8q!yC$`!s<'Q8m!zd&YQ8h!#d`-8lQ1M!#\j%!vr&gO2Q1?Q48!wX&p+01@O2S8r!xj0rO2Q!&3t&!x,,p+01B!x0+s!$M,1!$F]1!$sw;;O2Q!$sf+!sJ26rQ50!sB'51O3O3!$s|2!s+$6uf2!$sg,1Q4U!$s`D!$SE:!$MgD5!%]6-7O2S8t!&&h,!#pt%uO3!$Lf'!$JrAF!$RfH!$O4%Z!$Rf,!t%Bg03BR!$TsQ53O7!%^rXZQ!&J2/5Z!$tb0!$v5f7!%rkB8uQ3dQ8t!$v24!%rh$!$NmS!$v$&B!$Ns61!&,O$MQ1_!$[Y$!|7%!$Nw0Q!}Y$f5!}=%f1f2O3!}Y'!%_H$!}X&f1!}W,!$vY&4!$vY&!sG$3f4O3!$O{KV!$P%6!}l+!#38$sO2!~&+Q8sf2f1f3fy!$vd&i2X6__sat!&:X$Xi2Y2z!$TR$Yi2Z2H!s2%Z!#db&frOB!#;H;RQ8B!%GR=~!#;L6!%G=$Rf!%G=JS!#<T;p+01@!t14!&lV+!sy<T!sy@A!#=R;!vr$f!%G5FU!t0@B!#>\<Uf!%G89V!sx;1p+01!&zO7!%G;$V!%G;AX!$'448v!t|/E!v-@Ff!%GA:!sl+3!sl<!%GD$Y!%GD2Z!%GD?\!vz@I!t|@Jf!%GJ:]!%GJ?_!tB@L!tB@M!tB1!%GJ4^!t';9p+01K!vW8H!t'&Lf9O2S8w!%G;,8wf1Q6J!sD%^!%G90!tQ$M!s+$!%G+C!s+$!%F}cpB212P!sL$Qi2[3R16!s3$[!t#Ci2\3R15!s3$\!%FrD]3R1!uU%]!sSE^3R1!#hc$^!sSE_3R1!x&%_!%GuGR!sLHS!sLH!%I7M6Y!%I7=!#MW4KO3Q!%Hf=!s=$Uf0O1i2`1s!y<$12`01021112P1112Ai2a2s!xP%ai2b2EH!s]$bi2c2R!s2%c!xUEd3bs!sS%d!y]Ci2e2E!z}%ei2f2R!s2%f!t3Eg3bs!sS%g!t3Eh2HR!s2$hi2i4HKE!yB%ii2j4HKE!vR%j!|NCi2k4HKE!#Ki$k!sT?2!sT$l3HKL!s3$li2m2H!&:y$mi2n3Hal!s3$ni2o2Hj!s2$oi2p3H!{Z&pi2q3H!ze&qi2r3H!%Pj%ri2s3H!%PJ%si2t2H!s?%ti2u4Hret!s4$u!s+$Li2v1!t,%vi2w3!sD'wi2x4reg!'0V$xo").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Ltac snez1 :=
    match goal with |- context [v_sltu ?a ?b] =>
      replace (v_sltu a b) with (Z_to_bv 64 1)
        by (symmetry; rwH; unfold v_sltu; rewrite c_ltu_ltb; try unfold v_addi; unorm;
            rewrite (proj2 (Z.ltb_lt _ _)) by lia; reflexivity) end.

  Lemma andi7_u : forall j, (0 <= bv_unsigned s + j < 2 ^ 64)%Z ->
    bv_unsigned (v_andi (at_ s j) 7) = ((bv_unsigned s + j) mod 8)%Z.
  Proof.
    intros j Hj. rewrite u_andi by lia. rewrite at_u by lia.
    change 7%Z with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity.
  Qed.

  Lemma h_loop : forall (i : nat) regs (ret : word) j m,
    ret_ok ret -> getr regs 1 = ret -> getr regs 10 = at_ s j -> getr regs 11 = Z_to_bv 64 0 ->
    getr regs 12 = Z_to_bv 64 m -> getr regs 15 = at_ s (j + 1) -> getr regs 16 = Z_to_bv 64 1 ->
    (0 <= j <= K)%Z -> (Z.of_nat i = 7 - (bv_unsigned s + j) mod 8)%Z -> (K - j + 8 <= m < 2 ^ 64)%Z ->
    exists regs',
      msteps (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs (0x2070c : word) mem rom) (mkst regs' ret mem rom)
      /\ getr regs' 10 = at_ s K /\ keeps_cs regs regs'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_S9Memchr ()) [] "#+}dp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0000g001XS10g0024S11p,1Kg002QS12g002oS13O1O2g003TS14g004!s'$TS15g0057S16g005US17Q!s%&3O1O1S18O1S19O1S1:O1S1;p,3bufO2S1<O1S1=O2g05FVp,1sO1g007hS1>Q!tZ$;mS1?g00;CS1@Q16Q!t',!sw$A!t0%BO1S1C!sg$2S1D!tu$H;S1EQ1Dg00HWQ12!t`/F!s6$!s\$GO2S1HO2S1I!s]$<KS1Jg00W?Q!s-$<jQ!uO$=VS1K!sj/LO1S1MQ15Q1CO1S1NO2S1OQ1Ng00:ES1PQ1Pg00>;S1Qf2!uO$9kS1R!sH%?ZS1Sf4g00A:S1TQ1M!ta$3!sN$A]S1UO3S1VO2f3O3S1WQ!s_$Q1Sf5Q!sU,7Q!tU%XO1S1YQ!s[%ZO2S1[g00B9S1\p,1sf3O2O3S1]!sl,6!sl-K!sl$O1S1^!si&_!v%$CUS1`Q1CQ1?O2S1aO3S1b!si,7!tW17!so$!v;&cO1S1dO1S1e!sy&fO2Q!st$f4!t[%g!sp,8!t[1K!sp/hO1S1iO1S1j!sp&kO2S1lQ!uQ%Q11f6!vY'O2S1m!t+%n!t+,9!t+-AO1S1o!so&p!ta'!sf/qO3S1rQ!z?$Q1?f8O2Q10f8p,1KO2O2S1s!t%$PQ14f<!wu$G^S1t!sj$!t{$ug00:cS1vQ11Q1Df9O2!sC$!zo$w!sj%xO3!t1'1Q1tp,1Kf:O2Q1wO2!sW%Ef9Q1H!sT%yg00I4S1zQ1O!s%$>g00INS1{g00K0g00KiS1|g00N:p,4RCa1!tg$OZ!s4/Q9!s4+O4S1}g00RXS1~g00T8S20f>!vG$C!x?1K!}%-7!we-BO1!wg$2!s,&2O1S2!wz$!s$'S24!w/%25p,3memp,3romO5Q1~Q20f0f=!s>1!v2&!w~'0Q!{1$26!xY&!wH%S27O3S28g00UWS29f>f0O2S2:O2O2i205regs'pB0120O2pB1000!s+Yi211mpB1121i221j!s1$2i233ret!s3$3i244regs!s4$4S2;i251i!tK$5!wo$N!y?$PQ!~a%Q1WQ1]Q1bQ1gQ1nQ1rQ!yd-g00W`S2<O1Q!y6%yg017Qf;!uo'=g0181S2!vB%P!s?&3S2?g018QS2@Q2?!{+$2AQ!sL+<!sL'BQ2@Q2BO1S2CQ!yb-Q1{Q1}!w[&@Q!wt3S2D!ww+?!ww728Q29f@f0O2O2O2!wA'S2Ef0!tR&=!tR'Fg039aS2GQ1}Q2D!tO$!t&%!z:4!z-+!s/'2!yr-!yz,H!yz&I!u+3Ji261r!t\$6S2K!ub'!yt-VO2S2Lf@O3S2M!u@&!sI2_O2Q1aO3S2NQ29fA!z&%O!u`%S2P!t,'Q!u@-f@!tY1i272r!v5%7S2R!tW&28Q2OO2S2S!s@'Tg018jS2U!w`9A!w`6VQ2JO3Q2PO2i282r1!sr$8S2Wg019DS2XQ2Xf@!#7O0h!vW%!#8}%2Zg01D6S2[g01EYS2\f>!sG%]O3S2^!#7A0cO1S2_O1S2`!se&aQ1Sf@Q1fO2S2bO3S2cg01GAS2d!u5&!yV'Q2cQ!wm5eO3S2f!w>/Q2c!wb&gf?O3S2h!sD4!~v$iQ!~i%j!sE4_O2S2k!x#&l!z\$Q2cO2S2mO2S2nO2S2oO2S2pg01G\S2q!tv/g00dfS2rQ1Og01I>S2s!ux$!u~$!vU$g01IkS2t!s7%O2dO3S2u!vH'?!v8&vO3S2wf@!wI%2uQ2]O3n010!s#$2!#BT$1JNS2xQ25!w$$8O1S2yO2S2z!vF3{Q2eg00dLS2|g01L0Q1NO1S2}g014>S2~!s6$O2S30g02O7S31!~'$g05H;S32Q!to,YQ1UQ!u4%1!u4&33!sC$6Q1dO1S34!u<%Q2tQ!s2$!sK&5f>f>g05InS36Q2|Q2rg01QbS37O2S38g05KaS39g01T5S3:!wY$!#?h$>O2S3;!s7$RQ1Nf0!s?'?O2S3<O3i291b!z}$9Q2|Q1NQ3;O2!ys&ZO2S3=f:O6S3>g01TSS3?Q1<O1S3@!#=?$Q1=O2S3Ag00kH!#<h$!#66%3BQ1wO2S3C!sP&3BO2!s['!s?$D!s4%g00GAQ!sU&!#920S3Eg01U8Q1FQ1GO2S3FQ1E!sh$F!ss,GO2!s<'HO2S3G!si1H!sN'FO2S3Ig00ZMS3Jg01U`!t#%f1O3pB0000i2:2Ha!v-$:S3KQ3IQ3J!sf'H!tk-!sF$LQ1Ui2;7__sat65pB212;i2<!s7&6!s7$<i2=!s7&7!s7$=i2>4cstr!s4$>S3M!t2$Pg00ZiS3Ng00[IS3OO1g00\5S3PQ!s3%12YS3QQ1Pf!z/$Rg00]3S3SQ1P!sR$`?S3Tg00^5S3U!s;'^`S3Vg00_?S3WQ3Wg00__S3Xg00`cS3Y!tG$16KS3Z!s1%3[S3[Q1PQ13O2S3\g00aNS3]!s9$!yM$^O3g00b1S3_Q3\O4g00bXS3`O7g00c8Q!tK&Q3XO2S3ag00cZf0f2!zy'0eFS3bO2S3cQ1R!s9&ff0f2O2Q3bO3dg00f!#=5$?f1O3O4S3di2?4__ff!vT$?i2@8__varmap!s8$@i2A5__wit!s5$Ai2B4__x!#7A$BS3e!su$!s{%1f0!uA$f0O3!x:$BS3ff0f@O1i2C7__arith!sn$Ci2D;liafast_de!t:%DS3gQ!w}$p-0Q1PQ3N!wi$Q!wq&Q3RQ!w]+137S3h!v3,VQ!wN$Q3Xg014`S3i!sB7Q3T!s=9Y!t>$^g01VDS3j!wG$Q3`O7S3kg015DS3l!s`7f3O6S3mO7Q2~Q3WO1Q3kO8Q3aQ3d!vq%!ve%!v\%!vT%i2E4__p!vb%ES3n!ue&!#Ht'0O2f1!}?'!zT%o!|1-B!s+$ES3pf0Q10f@!~y%f@f7O3!v}%!vn'qQ!{m'Q!#O%&ljS3rQ3Og00mJS3sg00n6S3t!ze%0GS3u!s1%10S3vQ3vQ2<O1O1S3wO2S3xQ!sQ$Q!sL$!sD+2S3y!s9&2<O2S3zO3S3{O3S3|g011OS3}O2!x?'O3Q!}4-;S3~!sr$!}:$2O2S40f1Q!s;/3O2S41f3g00\US42!wM$O4O4S43!y%'Q!x|9!x`B\Q3_Q!}O&LO2S44!xf'45!xA,!t$WZQ1PQ44Q!~A&!#NR'46O3S47Q3j!tF'7!sA+8!tK&!tH,!t1E3\Q!sy%9Q3jQ!si+S4:O8S4;!zKEF4__x!#CX$Fi2G4__x3!s4$GS4<!yP+!#Fz%0f2O3S4=!#OS$f3!uO/>f2!zs&1f2!s?/?!x/%@!#K\1!{0'F!s+$GS4Af0p,1KQ1=f@f2fEO5!{4/O?g01VkS4BQ15f0O1Q15f1O1!#Ag&5f2O1f1f0O3!#4@&@f3!tb%@f3f1O!u1$C!tN%!sI,!|z&@f2f0O2!sc&5f3O1!sA$3!#;7%4DQ4C!sB&4O1!t$$!sB&g01WIf2!tJ%f0n20!#AN&12!s-%0i2H2b!w'%Hi2I2b!~\%Ii2J1n!s1$JS4EQ!uR44D!v;$H!s+$I!s+$JS4Ff0Q1C!#K';23O1S4GO1S4H!#Jz'4I!#CP$4JQ2zQ2|!z]$IO2!v#+Q1CQ4J!v%$Q1CQ2zO2O3dO4i2K1H!wI$KS4K!#Er&!tI$!sz$Q2t!s2%O2dO3Q2zO3S4Lg01WmS4MQ1NQ4J!sY$!#Iu+Q2XfBQ2ZQ2[Q2\f@!to%NO3S4Of0!#D[14P!s[+Q4OQ!#Hr$B!#Hr$4QO3S4R!#HX3O3!#B[&q!tC0A!tC,?!tC%SO3S4TQ4J!tD3U!tD-T!#GV&`!#EC+2`!#Dv$4VQ1SfA!t^&WO3!#Vv5!wM/X!vQ-X!si&Y!tK3Z!tK02aQ4WO3S4[!#K944\Q30g02FPS4]Q20Q1}Q!uF4g05MTS4^Q4V!#G]&e!#G],e!tU&_Q35Q4WQ4Yg05OGS4`Q38g05Q:S4aQ38Q!#G'$4W!#Fx'Q2xf0g02EhS4bQ34Q1TQ!#H>&O3O2O2S4cQ4Q!wV+!sh4f0!sE/!#GR$4WO2Q2x!sM$?O2g02MSS4dQ4WO1O6Q1S!wX$fO2g01jUS4efAQ3rg01i3Q15Q1MO1S4fQ1NO2S4gg01iSS4hQ!s9$Q2ZQ4SO4Q3NQ4gO1S4iO3S4jQ1fQ30O4O6Q4EQ!|p'2xQ4JQ2yO2S4k!{['X!|W&l!|T'X!|T3k!|T+4l!|T&!|O'mOBS4n!zV04[Q4l!xE3o!sC,!tE%2H!yO,2H!wx&p!#\z1!x|&45eS4q!x|'!t,3g05RmS4r!#M[,^!x|-^!t&&s!#M[%2_O1S4t!#_/0iO1S4u!{:'v!se&4tQ4v!se&wQ4pg05T`S4x!y]%VSS4y!xp'S!xp&2rg02A<S4zf0!xH$RQ1_!yO%{Q3b!yO2!|x%_O2S4|!sg+Q4zQ4Nf0O2S4}!sZ-S4~!s]'aQ!s2%!t<$]=S50!wf$:!~g'2!#HR$51Q2r!s{%f0!tL/!#;I%>!t?&50f1!t>$5!#H$$!#;c%2f1O3S53!#9X-!#8c$S54!sa,2f1O2S55!t/&1000S56Q53!sI,3f2O2S57!sI-g02]Z!tE%!#9Y8!ty$!#9M$JS58!u&&56!#a'$!#91%59f!uq-@O!tX$:Q1?Q4M!{#':Q2\p,1K!v6%P!{A-!s[$A!s[%;f0O3i2L1z!tA$Lg02^:S5<Q1;!sU+O1S5=Q5=!t:&!s~+!|G$;Q1P!vH&5=O2Q5!#?S$;Q2\!sV$p,1K!|p&1;!sO&2\O2!#JA/1PQ3rQ3OQ3s!#Eo$g00n_S5>!s1%oH!s-&iS5?!#?v&5@Q3xO3Q3zO3Q!#En8!#ET%40f1Q!#EE'S5A!#ECe!#C$+5B!#E8C!#L39!#KQ84O6S5C!tRE!#DT-5D!#ED,5BO8!#D^B!#DV$!s+$ES5E!wM,!#DN&!{i$FQ1>f3Q10f1!{0%G!#5y&f2f3!{9'!#D89ES5Hf0!#Ll%BO2S5Ip,1KfBf4f9!#DB18O8Q1?g02^WO6!#Ll%K!~o$SQ1aO2S5Jg02`?S5K!#>3+5LO6Q4|f:!#9C%[!#3Y$5MQ!#9A%Q4gQ!#9#+aQ4WO4Q4jO3S5NQ1_Q30O4S5O!se+2ZO2S5Pg01gHS5QfAQ5!#9_%Q38Q2|Q2}g01j3S5R!#5S$O2O2O6S5S!#9e/g02DHS5TQ4lQ4bQ4tQ1T!#6R$!#<=+5UQ2I!{}&2H!#9o15U!#CE+I!#9o/O@g031KS5VQ1}Q4\O2O7O7Q2zf0O!#YG$KS5WO7Q2dQ2hQ2o!#6o+@!#cF$5X!#=J,f@!#6c'5Y!sQ%f?Q5Y!#=W$f?O2Q5Xf;O6S5ZQ2gQ4ef@!vv62bO4!s=4ZQ2]O4Q4iO3O3S5[Q1V!#=0&2dQ2jQ2n!tk&3=!#?,-27!tb,\!sH';Q5\!#3`&!#`M&O1!s/+f>!#3l-N!#7_&!sD&!#3r&Q5EQ!zQ-@O2S5]!zQ$@f2f7!zQ3Q!#`k$Q2i!un%5[Q1Z!u9/lQ2m!v~0!z<$^!uC/1a!uC,_!#:d+5_!#AY%!{B%`Q5^f9O6S5aQ2k!t<,_!t<'!s_&`Q1Cf=O2S5b!w%$9fA!#E1'!#:=$c!#oQ%9g032mS5df@Q2^Q2aQ5bQ5df@f@!w`%g034YS5ef@O1g036FS5fQ2Zg0385S5gQ3cO3S5hO6Q5f!se$!s9'iO6S5jQ2bf8O6O4O4O4S5kO4O4Q1OQ2P!#nk/1!z2&lfAO3S5m!sC3!|~$n!#jQ$5o!sD3!#oN'5pQ29fB!#<^$qO2O2!#s1;3!#H%3!#oh'C!#Bz15r!#s1-D!#s1$S5s!va&7O2!#s1%!t^$3!uA&tfCO3S5u!t{04!uA&v!uA&w!sD3!uA,xQ29fEf4O2S5y!uA%!sQ+[!se&z!se05!se/{Q29fFf5O2S5|!u~>7!u~=G!u~3}!u~/H!u~'~!u~97!ua%6!}_%S61!tz08!tz-62Q29fIf8O2S63!u_0Sf9!sO/4Q29fJf9O2S65!uI<;!uI=K!uI266!uI/L!uI&67!uI9;!tZ/!sX$Mf<O2S69g04GYf=fMfJf9f5f1O6!tm<>Q4pQ1Ne!tq:N!#R82!v,00Q33O2!vq&:Q!#~w$!tz$0!xS>?!v0=O!v03;!v0/?!#{^0!#|g>!t/;P!uF7!t+%Q!t+0!w3&!#y16!t&;Q!u33<O3Q2S!yY&!sj-B!sj;1fR!tn75oQ5q!vo>D!#TG46=!te+T!ui=U!ui7!t#$!sf+3!sf95wQ5y!uP%5zQ5|!tj<H!vN=X!u&3>!tj/Y!{e'?!tm061Q63Q!#}o:K!t<=[!u}=\!u}1f9Q!#|_'!sd%J!s};9fZ!s}7!#36-Z!|/+@Q29f[!#36$AO2f5Q2dQ6@Q6Af1g03CYS6Bf[!}j$=f0O5!#:E$i2M2K!th%Mi2N3A1!#N&$N!#NL$!#NJ'10121!#NJ,Ki2O3RUN!s3$O!sS'1!sS:!up&!sL$i2P1xn201!sQ,12P000i2Q1epB212Qi2R2KC!s\$Ri2S3R1!#Ob$S!tdET3R!u9&T!sS+1!sS;U2R!t#%U!sRC!s+$8Q!#=d%!zL:2!y6=B!zL3C!y9/Cf0O2S6DO2S6E!zO,!#Jb,8eS6FO8i2V3Hj!t\%Vf0O1Q2@Q2FO1S6GQ!$0zFK!s+'KQ22O1S6HO1O1S6I!#`S'6J!#[I$6!#963L!tE$6!uo&!$0W$!zJ%!$7`'Q11f?!#j=+O2S6M!u_&N!zy00!#b2$6!#CG%Q1tf>!s^1O!#8\32ZO2Q1qO3Q!$1N&!sP%!$1R%Q2RQ2T!}s62VQ6LO3Q6P!vy&8Q2X!s%-cQ1ZQ2xQ3=!#lG,6QO3Q1fQ2xQ2bQ!#Sg+6RO3Q!$08/9!vU%S!vU&Tg05XFS6U!#F~%kO2S6VQ1uO2S6WO3Q2Z!u;$S6XQ!$0H46XQ!w?5Y!v%1Q6X!#BV$6Zf?O3S6[!sD4ZO2S6\!w[-!v{2]O3S6^!s]4_O2S6_!#>3%`!sE4!wx$a!wx,=!s{1bO3S6c!s\32!tZ$d!uj&eQ29f@Q6XO2S6!sv$gO2S6hO2S6iO2S6jO2Q!$1\'2{Q6YQ30Q!$/I%Q!$/D$33Q!$-`$Q36Q38Q39Q3>Q3gQ!#xb&!#Th,!#Y:2!#x'+3wO1S6!we$lQ3{!#X~<!#w-Cg00]QS6m!#WB745O6!#XZp5O6S6n!#XZG!#x@&!#XW,4;!#XWOG!s+$ES6o!vs04=g00g1S6p!#Pf&>f4!#Xb$3O!#v%+4!y8,f3!s<%4>f4O!$C58!#v31!#Y#%6qf0Q!#QJ$!#v<&7fEO7!#QO/?Q4KQ4LQ!#qK4!#pq-!s%+4R!~R&!#p}$!za$r!~\/s!~\+4Q!~\/tO3Q6TQ!~<%B!~<&u!~<&vO3S6w!~?,x!~&4!#qr14UQ!#ou-!tm,[!tm,A!tm&y!tm/zO3S6{!tp'W!tp/|O3S6}!ts,A!ts&~!ts%70O3S71!ts'!#3t472Q30Q!#l5'!#ks4!#w:/KQ4GO1S73!#96'74!#l:+74!#jO$7!$J62!t3$g03gfS76!#l::Q!#l5$4sQ4wQ75Q4xQ38Q!#k,6Q4{Q37!#q?2!#jd-}!sF-S77!#Vt+!s2%2rQ!#j>1!sT-!#h=&!#5/$2rQ52!sF$Q2@Q53O1S79!#fA&@Q54O1!sM'5!sm&1000S7:Q79!s@'7!s@-g03;K!#is>i2W1y!t[$W!s+$PS7!#hU$PQ7:!|3$W!s+$PS7<f0Q5:Q1?g03;lS7=f@!$/L/!$3<2!#ftD!#5+95BO6S7>!#5/ZkQ5DO7S7?!sg,!sP<!#5>Ag00hRS7@!#fw+O7!#58JS7A!v7&5FQ!#4y&S7BQ1>Q3oQ5GO2S7C!xg$0Q1?f2O2S7DQ1Ef2!#5=$!#4o:S7E!$'v$!#fW%4!#4[/2!#fK'5JQ!#f/-5MQ5OO6Q5PQ!#dm1!~F$l!#wT$7F!}@&7!$S}%7G!#`t%74O!#dc07FO!#dc&7G!#wT07HO@!#wQ27G!#F=6!#4@%33Q6zO!#~A6!~\/!$%l,7!$%l$S7J!~\7Q!#}i+!tG3g05YhS7KQ33Q!$F-$3!#9?'!$F',!#5e&!t2$LQ6zQ7Jg05[[S7M!#w<$]NS7N!#}s+6y!~p&!#}s%Q!#}n/!t-+!#h\%7OQ6sO!#}T06zO2!#ju&ZO2!#jr$5N!#d2,!wy17G!wy&P!wy'!$-$%7Q!wy'!$,}27P!wy,Q!wy2ROB!wy06{Q7Q!wy;6{Q4_Q6|!wy6!s%'6HO1S7SO1S7T!x1,U!x1-U!v}&V!x1A!tW4g05_AS7WQ4_!$&w%!w%&K!s%6!#|[$S7X!tR'!s5%Y!xZ,7!$L+%7ZQ6|Q7Vg05a4S7[!xU%bgS7\!$'J<!xU0!s|$!xP']Q6t!xP3|!xP%6{Q2aO2Q5Q!#pD41ZQ6zO4Q5NO3S7^!#pT$!#ot'Q!#oo%WO2O2O6!y&5Q!y&&_!y&'U!y&&`!y&'U!y&3_!y&,`!y&2a!y&3}Q7`!y&<}!#L&%6S!$%L+6S!v{&bQ70!~?9!y4-c!y4-c!s_&d!#=u85dZS7e!y9'!tf3g05fDS7fQ7b!#Mg&j!$'1,j!t&&g!yS'u!~Y-u!sC&hQ70Q7dg05h7S7i!x}%ijS7j!~T-~!x},6U!~T3u!x}-kQ6v!x}270!x}&}Q1k!~O'!x}3fQ6|O4Q7^O3Q1k!~h:`!xd&l!xd'c!xd&m!xd'c!xd3l!xd,m!xd2n!xd271Q7m!xd9rQ1OQ!$X$$!$Wa0!w0'!$UK%7oO3S7pQ71Q2X!s+$ug05k]S7qQ1S!t0$o!v'%71Q4_!{D$!$X4-101!u_$d!u_&r!y':m?S7s!y'$|!s{$d!y'2ndS7tQ2uQ7oQ4_g060WS7uQ!$W'&]SQ7tO1O2S7vg062JS7wO=!w4/!#E}7!#5<$x!{-,y!wE&z!u'$m!u'&{!wS'y!wS3z!wS,{!wS2|!#RO&!xG%y!|0-y!vz$Q7rO3S7}!#Ke%7zQ1!$>22!s%2fC!$<|+!$uQ$7~O3S80!$=z%C!#T<$81O3S82!#JL+C!#JL$8!$ES-84O3S85!#JL%81!#JL,86O3S87!#JL+C!#JL$88!#JL$89O3S8:Q2ZQ!xt%8:Q2v!xt%8:!tR&;O2O3!$@%2!uO,!se%1qO3S8<!#K648=O!$4v3B!t3$S8>!vF6!t\'f0Q!tH%Q7!$_%1Q!sy46t!so>!um%!t?%!#lr$!syG1a!tjB6!soCg064=S8@!y$$qQ1aQ6tO2S8AQ1q!#z{/?O2S8B!#4s+!sS%2xf0!x8/CO!#^[$!#K|%8D!#LF$g03\lS8E!zz&1aO2S8F!$&#&xQ8B!sk/GO2O2S8H!#Ly%1N!s/$Nf0Q1qQ1a!$cZ0!t=0I!u%$PQ1?!s+$!sb,Q8Ef0!tL'!#\$$1!s5/f@O2S8JO2!tV,!s$%!tAAL!t>%f!t=6!tR$!t>0!vH/O2S8K!t-FS8!t1&!#cZ$!vC-M!tA8f0!syFN!#P{%3bQ8I!$$}&qO2S8O!u/&8MO2S8Pg064YS8Q!#P?%8P!$<:%!uS%1f@!t_/R!#KO&!sF&8M!#4k$2r!s{'R!$]}%!#Q$']IS8S!sR+!#^s&!#^v>6l!#_#&xQ3zO3!#^n3S8T!$8q2!$8l$f!$9%,3Q4!$WC$8U!#Q0Y!#Ou@!$V4$hO2S8VQ3_!#^@,6S8W!#QeZ!$VhCg015hS8X!u\$4Q8VO3!$X'&wO2S8YO3Q!$^x-Q6nO7S8Z!#aOp6O6S8[!t}A8V!#aO/S8\O7S8]!$YLI^Q7@!$YR+!uX%!|h,3S8^!w5'8!#bDVi2X4__p!#kl$XS8_!zR353!#TU+8`!#TG&1Q1t!#T@$!%&5$1O2f4O2S8aQ1>f6Q10f4!#T^$S8b!|R,3!|R/c!#brN!s+$XS8df0Q5IQ1EfAQ1HO2fBp,1KfAf4f7f9O8S8e!#UO/4O6!#4H/8MO2O2g03]iS8fQ8M!}@9!|g-!|EE!{LE!z5E!x~N3jQ!xcb!x['g!um4`Q8aQ8b!$os%!wiYhQ!wJ1!$jcI!}GSm!#kUC7@g03C6!s4$!~x%FO2Q1CO3S8i!}D+jO7S8k!wDI8!}D$!sc+!w@HES8l!$jq'f1Q1Ef0!%3D&8m!|&$1f!#DP,!$t12!$j~&8nf0!}2+!#^#$!}4'AO2fAf7O3S8o!{d03!{d+8BO2S8pQ8ff?!{Y~!{Y[k!{/aq!{/Af3!{-Wr!{-q!yz-8j!yPKs!t=&!y?$f1!y2<tQ!xh3S8uO6Q8FQ8f!#Q2%3J!u+4!#>m%!u1,!#4%D3!#4%&!u7;!$|7&?O2f0!tb%i2Y7!$v]%!s7$Y!t]j!}B/!t]<3G!tU'!tJ%O3S8vO6!#D}0H!#Dv;eg03[KS8wQ1aQ8GO2g0654S8x!s6'!sq+!#JC$8G!#J4%eQ4Qf:O6O4!#Qb&qQ8AO3!#QH%1qQ!#QHCD!#QH+BO1O1S8yO3S8z!#QH%D!#Ot%{O3S8|!#QH+D!#dX$!#QE,}!#vZ'8{!#<q-~!#vZ-D!#Q?$90!#Q?$91O3S92Q2Zf0!#Mm6!u'+!sJ$!#P|$93!#v~B!s\%8<!sv;8<!#U&%6J!#U&+6J!#X~$94!#OA3Q30Q!$b:'!s}4g066XS95Q7bQ7oQ!$Qv$!$h;'!s2$!t$&6Q94g068KS97Q38g06:>S9!#]g&89!ws$!$`m%f0Q1SQ93Q2vO!%$\&!u[&!sU&?!sU/Q91f0!sM0S9!#R2,!s2,!$+i'A!x&-9:O2S9;!sw06Uf!wk'<!#Pn$9=!tT3PQ!%Fc&Q9!%F<&!s<$!$`c&0Q8FO2S9>!s`,L!#P`2!sP$!so,11fB!ti/?O2S9@!#H?$9A!u[1LQ58Q59f0Q9AQ1?!#O?'!%HG%BO2S9!ss0C!tB&!u0$f0!s|&DQ1?O3S9!#89$LS9F!$aQ&!tc%vQ9!%3I%9G!st,!ud/1Pf0!sk$!sh'Hg00i9S9I!t<'4Q!%C_$tQ1uQ9GO2S9JO!$w\'?Q9JO3S9Kg00i`S9LQ!#9\%R!#4H$1Pf!$9h$!s9/!$`v$jEQ54O!$:N$!#y?&9M!t?,!s`-?O1S9Ng00jcS9OQ1!%%[+Q14!s%$!sS-!s1-J!$V+&4f0O1!$6+%PS9PQ2<Q1?!sD'!wp$QO<S9RQ9JQ9!s]'9JO2O<f8O4Q9KQ3@Q3AQ3CQ3EQ3FQ3HQ3KQ3Lg00l9S9S!x%&!v?$T!w%&0!v?$TO2Q!%7P&!yE+fIO2S9U!wd&V!#<q1!#=D-!#RY45>!s+$@!$2Z,vQ6kO1O1S9WO2S9X!$da%S9Y!$ddA!#Rq21f2!%'O%4O2S9ZO4O4!$dx`^Q3_Q!#QA$!#E?%!}R$[Q3\O3S9!#Q9'!#AGB!#S4x!#JP$V!tS'8\O7S9]!t9}!#Uh%K!~8+!#>p&S9_Q8[!%+~J9[Q!%91%!#LX,!#DQNi2Z4__x4!s4$Z!s+$ES9`!z83!~E+!~^$f!%&S+Pf4f3O!#R]+!$#{+5O2S9aQ10f5f4O!$XK&!sA$4O2f7O!#i?'uf4O3!#EQ7!#EW<Z!#C[%9bf0Q1IfI!$6F$DQ9Vf6f;f@fMO9!#@`,;!s+$<!s+$=i2[!%?-%8!s7$[!s+$>i2\3Hi!#A>$\!tk+Q9G!#?v%!s4$!v',v!%;E%!#7D+c!~N&!#6F,dQ9Q!~K,C!#KS&!$f@'Q1vQ9C!s;$g03`jS9eQ!#8A+Q1wO3O6Q9@g03aQS9fQ1D!#9U,3!$j_,8FQ!#C9$@Q1CQ6UQ9;!|q&gO2g06<1S9hQ9:!$?151!$?4<9W!uQ%iQ3|!#_A'!sR19X!#_q,!#_h6!#3t3!#3j,!$q`'!#4%'9Zf4!s=,!#3|D!#_vV48!#_k1!~G}!%8/+!t`D!$@g8!t`Rk!#3D1!#7QU!%:H/8O2S9j!#7CI!#bpDQ3\Q9jO3!#K]0!s}+!#6N\!#a3'!%<s$8!%;h$9kO3S9l!wIH9l!#W^0!#6L'!#SyS!#6F'm!#6F7f1!#6137DQ10f2!#6#+7Df6!#>y%mf5O!%NU$1f4!s<%H!#6L,Q11f5Q1mO2S9n!sO%9n!#Y2%!#6S=!#6YEof0Q1!#6W%=fCQ1Df5f:fGfHp,3HnwO:!#6_,D!#OK&!#IE%gQ1a!#Fi%eQ88f:O6Q8?g03nhS9pfC!%25&8<!#w`$4efC!$s^51qO4S9q!s@36TQ89O4!$%%586!s=6ZQ84!s=52aQ81!s=6ZQ7~!$t|%S9rO3S9sO3S9tO3S9uO3O3S9vQ2v!$&/&!u;%6T!$0d$CQ9v!tm%!$0H289!$0H65TQ7z!$y1/!%n0%O2O2S9wQ6!$uB&6JO!#~:09wO!#~:&6K!$y11Q!$y+$8=O2O7!#S|&6!#9p/8>Q9pfB!wO'6wQ1f!u:%B!w566v!w586t!w586s!w584Q!w584N!$y3'!s$%S9x!t'%!vb36t!v5%y!ve$!u+%!yU'BQ9x!w]-7{!ub,!~+$!s$&!$|//!$|+$6[Q6j!#Po%5XQ5YQ5ZQ6Z!${I-!zA86W!v29R!v29QO4Q5[!uZ,z!${m06^Q6i!#~X&QQ1!$yP+6M!#Rs+{!sH&!%\z,!#|b$!#?n,|!sX-!sw']Q9{!$8Z&]!%<Z$3;!s[/}g03_JS9~!%^,$!#?J+S:0O6!${g&6\Q5Qf@Q9z!uI%!wg4Q!{K+2dQ6`Q6h!vw'^Q5_Q5aQ6_!vw%9z!${<,2dQ6cQ6g!t}'R!uv0O!uD2!${Z$!us%8C!sF3Pf=!#6j&NQ8K!sE,L!uw'b!|G+5bO2Q8ff=!$Jn%8qQ8rf0Q5]Q1Ef!%]A$!%4F$f?f2f5f7O8!#5L-!s]'sQ8t!#hI2@!#Ct&?O2f?f5O!%TX/!#hF$!x-&Q5!$_s-:1Q6bO3e!$|h%Q6a!w;,fQ6R!w;4R!w;0eQ6f!#X}&q!vf/!$%O,:2Q8OQ6d!t#+2ZQ1q!t#31q!t#+!w?/!%#s&!s%+5c!$>{%3Q1fQ8C!#^p$70!$aM+!#S{%9!z|0!sn4!%Fz'!$&a$>O2S:3O3S:4Q1ZQ9|!#`0':!#u{-:5!t>D6]!t>8!s~%2xQ3<!{q,!t3%!s{'9<!s{X!%QI$!sm,6UQ6MQ1u!t,$!su3!%'A$!u~/!%'M%O3S:6!vy$]O3S:7!sx$!}I$8!s{']!#I[$:9!s~'!st%!sG%:!t&&!s`'!s4&!sy&Q5jQ5fQ1Z!%'x'::!%+3$1f!s9,;!s9%6T!s9,<O6Q5hO6Q9}Q!~{$6Vf7!#3&+!%+^-!s$'Q1OQ6PQ1>Q!%+H-5n!#`_,@!#4<,:=O2S:!$u1%5p!$eS-f1!#fP$:?!$f0+!$kb0:@!$h#0f1!$k&,!%,&$O!%,-@!#ev2Q5rO3Q!%+]1!%+F-5v!u?-!&&m-:AO2S:B!u?&x!te04!u?&!$2/'t!#ap-!zG%!sU0!u<-y!u<,!sI+[!tR-D!tR/D!sr'5{!sx05!tO&E!tO,C!tO>5!tO/|!vcB7!vc6}O3Q!%,B760!u1-F!u1/FO2S:G!tW%6!%,,08!u4&H!u4,F!u4>8!u4-63!v[,64!sM09!s|&I!s|,G!s|>9!s|/5!v0@;!v0566O3Q!%-%16!%}Z0<!t^&J!t^,J!t^><!t^/9!y72Sf=!st&K!st,K!st>=!$tK-9fNf=!uX@?!uX6!%,b/P!%%q6!t;'?!tj&L!tj,M!~61M!tm2@!tm1Qf@!ug4A!sI1RfA!u6>C!u65!s?%0fS!#qg2!uK,T!uK?C!tN1UfDO2g06=^fEfUQ11fT!{T/NQ1tfS!s8,fRfAf=!%3U$!$cwa!$c[D!$c<E!#X=E9!#SE%S:OQ4:!$c:M:!#S&&7BQ!$b{,Q4?O2Q4@O!$bs<:Q!$bs%VfHfM!$bs0!#pa2TO2S:R!w:/SQ!#p=4:R!#kW$:!wd-!#`j$9HQ!#oz9:!t%$UO!#oz,:UO3S:VQ!#ouF!#oY,9NQ9RQ:UQ:U!#Oa%:UO2O<fJO4Q:V!#n@:Q!#n;'YO2S:W!#n;-:W!#n;7[!uM&S:X!v~1Q9`Q!#e1&[!#e1&:Xf6fMfRf_!#e1<!s+$!#d~%!s+$!#dw,:T!#dw-!#dI1UO!#dI6:S!w=&eQ!w|,!#dD&!#vn$:NO2Q!#dG$!wt,3O6!%u]1!$,c4!%UE,1O4!$5xZ!#^0D!#oZ%\Q48O3Q!$Aj&!#l_'!#]'A!$5c1!#^ja!t_19k!t_-!s<%9^!#^w$:Y!tmH:Y!#^r3!#^jLS:Z!we,1!$A&,0f!|~'!%r%$Ef!#^2$O2!sM01!~z%!{M%t!%tG/:!{@$EQ:[!#^H2!#^01S:\f0fUfVp,1KfK!$o81=!#8y;FQ94!%CH=V!#8}66:Q29fFf0O2S:]O!%C<FG!#:0<W!#:0<Gf!%C9HH!#=F5>O3Q!%><1!s_5I!te=!%o>2:^!th/I!th'!sx3J!sx;1!%>'85oQ29fJf1!#?w?L!$Z64:_!ty+\!sA3`!ty/]f!%C,:!si+3!si3!tj&wQ29fM!#fK+5z!#At$5!ty>P!vq=`!xX=a!ts661!#AC$8O2!%C9;S!t<=c!t<=df!%C9AR!s};9fb!{x8@Q29fcf9O2S:a!%B|,:af1Q6BfcfR!%Bw0!tH$M!s+$!%BjC!s+$!%BcO!%B^6!~i$Q!sL$Ri2]3R1!tS%]!%BSD^3R1!vJ%^!tT+!%B#>S!%BMGT!sLH!%CAM6!%CA>!#3$4CO3Q!%Bm;O8!s=$Vf0O1i2_1s!v>$12_01021112Q1112Ji2`2s!vy%`i2a2Hm!s]$ai2b2H!&PN$bi2c2Hj!s2$ci2d3H16!s3$di2e3H15!s3$ei2f3H!w+&fi2g3H!%G;%gi2h3H!%Fs%hi2i2H!s?%ii2j4Hret!s4$!t/%!s@%!sl%!#^a$4Q1JQ2;!v2$!&Q{NQ3vf=O1O!&Qz'Q2=Q!&QE$2BQ2CQ2Ef0Q2F!%Em+2KQ2Q!%C+/2WQ2cQ2dQ2fQ2p!%>6/2e!%>6UQ4<Q!&082G!&082Q5WO7Q!%`,%6F!x7/Q6Gg00gkS:b!#Gp+>O!$A4-:cQ1w!$EHm!#?e+!$G#:!$X=$w!$G#+!s+$YS:d!#P4%!#Fi&!ti$O2S:e!#>R%e!s6$O2!#Il2!uN%?O2S:f!sY&g!uY/h!#?Q%!$;8,!s^-!#fl&S:i!s[/j!#hJ':bQ!s~$Q!tp1:g!te&g!te&g06?KQ:jQ1w!#K2/3vfDO1O1S:k!#K9&iO2S:l!#K9+1Q14fDO1!#K|,:lO3S:m!#KJJ:k!$;K0Q9c!s2%S:n!t'&O1S:oO1Q!$<0M9P!u4&Q:o!s^'!#R%'v!sa&:ng03EGS:pfD!u>'!$<f'DO1O2O<O<Q:lQ:!&&e&:lO2O<f6O4Q:mQ3?fEO1!xg'4fE!uw$!#M87DO2S:q!#M8/q!#M87F!xD+rO!$<J9!$gFF2!$-PN!#SmF!$+W&!$'oc_Q!$<%K!%:T=C!#K_D:O!t[B9!~W0!$_]S!%z6,3o!{w&4!$9g&!#lE%>Q7Df4!#Je+?Q4>!}4%4>!}4&!$%]EEf0!}g$r!yV&4fJO1Q:rf4f5f6!#Qu%Ci2k6__sat!#4M$ki2l!s6%1!s6$li2m!s6%2!s6$m!s+$!#S:%!$7;'!zF%:f!#W,1S:sQ9e!s>-!#Rq'!um$:sQ:hO3!#9Y%!#=`$B!&^|4:tQ1!%Xa+!sE5u!vv$!%X#&!#]i$2Lf!#iC%!s6&6Q9!#`q&!%Wq,!%Wg-@!#`S0vO!#`S00!%,X$!#f~'Q9:!sW1w!sW5pO!#ci&D!#Eg$!s$%S:x!u%,6!%^g$7!s2$!$LH$7!#G6;C!uu6yQ:uO3Q:x!#@y%8Q2XQ6xQ1kQ2xQ6u!#84-zO3S:{!#G5+:t!t#%Q:{!t$6|!uH1Q:{!%W_$:}fAO3S:~!sD4ZO2S;0Q:>O3S;1!sE4_O2S;!%nT%;!t&5fO2S;4Q:@O3S;5!sE4kO2S;!%]A,Q:!%Wh0;7O3S;8!s^4pO2S;9!wO$S;:Q29fBQ:{O2S;;O2S;<O2S;=O2S;>O2S;?O2S;@!%Wm'!v@+!%1?%wfB!&Ci%uQ4N!&a^2Q!&aF2Q:|!#A?%B!#A?2@f@!#A?,!$UL,f@O2S;A!s7$R!&_j/AO2S;B!$#''!#~d$;AO2Q6rf<!#\:'3eQ3ff0fBO1!#?Y,!#~B&3nQ!&Se&Bp!&Se$Bf9!#~30!sQ&6oQ!%Tm$!$5t'Bf4f9fI!%TmK!vZ%8z!%,v<93!zh&9!$+J,O3!zM4!ul,!$\&-0!&F]3!t$,80Q4VQ81O3Q!&E]2!sK-<!tM&88!|7-;C!tP6S;D!%Al/!tK4Q!&E]$!&EC$81Q4YQ4`Q38Q!&E9-81!xG+Q4cQ8{!$+b1!sF-f0!sE/!x\%81!$/;$81Q1?O2Q4dQ81!$9['!%en$!$9[$9rQ!&D#,m!%9h182!&Bx3!s@,!%UG3!up%!%UB'!sc4!%UBA7!%=Z&!$^q,8|!&AD%!%UQ4!%4w$_O2S;E!s_/Q8yf0!sW0S;F!sZ'aQ!s2%!$]=$5;!v=%78Q7;Q7<f!&>Y,B!#:>$?Q7=fB!{P&7AQ!%OZ'Df6f;!%OZ;4z!uE$aO2Q!&6w$AO!wF%;E!}9$1SQ82!%|l$!wM%s!$2],!sC%2Z!$<2's!$<u$!$-O27~O2!$-O%!%OO382!%OO=82Q33Q84O3Q!%Nv3!z}3!sn3Q!%Nq'7LQ84Q7JQ7MQ38Q!%NC-83!z},7OQ8}!z^34O2!uz'Z!uz/!%My'!%Lu385!%Lu=85Q4_Q86O3Q!%L43!uG3!sn3Q!%L/'7ZQ86Q7VQ7[!uG$\!}F97]Q8~!uG36!uG&5!%Jp'CQ9t!$B4$!$A231!w~,!%IP287!%IP=87Q7bQ89O3Q!%H]3!}3&!%HX&!sn4Q!%HS$7gQ7hQ89Q7dQ7i!u]$!%Gm,88!u]-kQ91!u]39!u]&7!%GP'CQ9u!%G7,!%F338:!%F3@7pQ8:Q!%<F%u!%?h+!%E^&8:!%E^:!%ES3!uy&!%EN&8:!vD2Q!%EI,Q7uQ7vQ7wO=Q7|Q!%C=OE!$ps+CO1O1S;GO3!$pp%E!#@/%HO3!$pm+E!$pm2;IO!$7c&;H!$7c,;J!$pm-E!#@\%K!$5+$;LO3S;M!%@_'Q;M!%C-';M!tF&NO!%C-?2X!s\$!$q3%;O!#:u%;!$%n,S;PO3S;Q!#:x5R!#7%4D!%B3$;S!vU6!tz'f0Q!tf%!$qy4!sy48~!so>!v3%!t?%!$$7$!syG!%CL7!tj/J!soD!%CG-8~O2S;U!%CG2AO2S;VQ!%Bq&Q8EQ!%Ba-;V!xU/W!#Ea$XQ!%B1]BO2S;YO2S;Z!%B4XAQ!%A4-A!tn/[Q!%@T1!%@I';[O2S;\Q!%@D';\!%@D1!%EB-;]O!%@D0;[O!%@D0;]!%@D/Q!%@?$!sM$!$D{%_Q8df!&EQ&DO2Q1EfC!$Ea$Dp,1KfCf6f9f;O8S;^!#<}/!%702;[!v;$8fQ;[!t+'gQ8hQ!s^1!sA'lQ!%/g4D!#Qj%fCO2fCf9O3S;_!tC0!%/g+;V!$Gt$A!$Gt-!t::sQ8tQ!sp6!$cN'!y/-;X!%#a<Q!%#\$;WO2Q!%#W$!z&$!%#W0!sD$!sU&{f<!%#W0;U!%#WOF!#5b+DO1O1!#5_'F!#4?%`!#5_-F!#5_1!#5\+`!%?I-!#5Y+F!#5Y%a!#5Y%bO3S;c!%#HD2XQ!sM$!#5>%d!#5>&a!#5>-eO3S;f!#JbH;O!t<;;O!%_36!%W'+;g!%#}+;g!$~{$;h!#3r3!#Ga/!t<4Q!%#x'96Q;hQ97Q38Q!%#T';LQ1!#Ga2;d!%#T'!#Ga2;T!sU/Q;b!#GW3i!#GW,!s2':B!s\,9=!s|3!$~|,:AO!$~|29>!sV,!$~rB:DO2S;j!#[b$;k!tj1L!#Hx';kQ!$~c-:q!#\E-PQ2@Q9E!$|8%L!#hI2!&5#$;l!#hI%1vQ!#dn%O2S;m!#hQ1H!#hQ/;mO3S;n!#hQJ;l!s?/!#hE$!tL&!#hEWHO1Q;!#hE>Q:pfH!u,'!#h@'HO!#h@&;mQ;!%bl&;mO2O<f:O4Q;nQ3?fI!#h@-I!uf$!$6^$!#h:$9!$=6-;p!#h@-;p!#h@49U!#`x1!$6U1!$7[=KO2S;!#iI/;!#iI8MO2S;!#cB$S;sO!$~p?1!$r839iQ9Y!$r$:i!$r$,y!$r$F!#jI2!''H-5O2f3!&dy,;tf2Q!%#0I!#jw[!$58$9^Q8VO3!#k&f!$~X%Y!sr4!tZF!$}z'8!yU%u!#j:&8O8!tca!'-B$!ub$;uQ46!ubL!%%uD!%%+[9_!%To:7O6!th-!%XOW!ug%!%NP'6!$qR\i2n4__x!$#e$!'&f$E!|E6!}'&1!&7`'!}?'f6O2S;v!~501RQ1Pf1!$qA%!#>%-!s?$5f4!$rN1;vQ10f6f!$P@%>Q9a!'XD$!sV%Q1?!sW-!s+D!$q|<n!#oW+IQ;sfM!$CR&!#3T$;r!#4]1f1f=f?fDfSO;!#Bx,!$Ci5i2o!%%z%!$D:$oi2p5cstr!#p=$!'=5$!$D1&;j!$C$%!$W=+!%$I?:B!#A3%wO2Q9hQ:!#E#&9mQ!$tE1EQ1Df7f<fKfL!$tED;w!$tE%7O3eQ;Kf<O6Q;TQ9pfE!#ac&;O!$mi'E!$ll>;LO!$ll6;J!s=6ZQ;IO!$ox6;H!s=6ZQ;G!$ox1O3S;x!$s{0;O!$s{'EQ;x!ta%!#Yo2;L!#Yo'!%w_1z!%ry$;y!#CR%;g!%s@$;!'2H&;gO!$sv0;yO!$jU&;!'2H&!x0%!#_p1;OQ;!#E~;;OQ7gQ;PO!&'F6!&N/,;{!#Ds,{!#Ds%|!#Ds7!#^$'!tG4g06?nQ7g!s%$LQ;PQ;|g06Aa!%EU$CT!#[O+;K!#Cr%!#`O$;e!#[O1;PO!#Vv$O!#[O'!w=$!%{`:;!w#'}!w#'{!w#&~!w#'{!w#3}!w#,~!w#1!#\P0;QQ;~!#Hi8Q!t<&2!&?V,2!&?V%<0!v]7g02::!v_'!t#3g06EG!'2b,o!%|O,o!%xS$!$zT%!'db1KQ17Q!&-y0O1S<1!%J5+<!&4R$Q<0g06G:!wX%H!&p4&;HQ!#IV4fQ1p!#j9;E!#u$$<2!s_/Q;`!#I`1!t-'Y!t-4fF!t,=q!s{0!#W5$CO2!t&7PfB!xA$!#I\%!#Wy+qO2S<3!#IQ0!#IC%!#5k$!s]0C!#I|9!$ey+!%70'!%\Q~!%\QO!#=q\46!#=q1!%]<X!%]9<RQ1P!$P1,!#<LA!%]J=!#Z7'FO2Q1EfE!#Z7$Fp,1KfEf8f;f=!$xr0!#;-'<3Q8!$'y,!%[tj!vZ+!%[tB!#>%&!$;x0!tWg46!%[nH1E!uu,H!tW3O3O6Q;ZQ8f!#t,'!$|}&!w8%E!w8%D!sb%E!#tC%7f:f<!$}+LE!#@y&DO2fDf:O!$}+7!#3C%Y!}l$!#>m%<2f;O6Q;Hf=!sK0HQ<!#3;&eQ1SQ;Q!$-`$!#?#,!#>H+kQ;PO4Q;xO3S<4Q1p!#=h-Q!#pY'EQ<4!#>^$!#=h3H!#=h65TQ;~!%2e/<!&C:,<5Q25!#9l%2!&G32<5!#9l'25O!%2e7;R!'+k$!%2i';J!$`8/;SQ9pfD!#Ax&92!%2i'D!#Ao591!#Ao78~!#Ao78}!#Ao78{!#Ao78y!%2i2<6!t'%!#tA3!#yA+!u%%!#C{&DQ<6!%2fX:~Q;@!#:/+B!$24$<7!#92%1Nf0f!$,|'S<!#?`%fAQ<!ti$1NfAO2Q<7!yv$:}!%4C$!yW5:z!uq+9qQ9x!u]%9!%2l0;1Q;!#[r$NQ6s!tP-Q9;!tQ,:!#;T&!$/|+Q9|!sI-!#^G&>Q<:!#A?%:>!$&H$;!%_$-<;Q!%2X%!$8=+3S<<O6!$0Q&;0!%8i$<9!%8/$!wV36s!wV+2dQ;3Q;>!vi0_O2S<=Q!'/A15`Q<=!}M%!%7k%<9!%2u0;5Q;=!v#'t!v#/:v!u\2!&3T-8C!sF3!&0c/8K!sE,!%2u&:@O2Q8pQ8u!#hL'8GQ:@!%hu+Q;4!u{,!%:>&!%:'%2dQ;8Q;<!w8'z!ty0w!wz,>!wZ,!wz/!sI,!xB'7Q<>!#F;&7!wz%:!&ig,S<?!wz&!$8?-3S<@O6Q6uf9O6Q;6!t~,kQ:z!w{3:z!w{0:Q;;!w{0pO2S<AQ:2!s<'qQ!%3@$<Af8O6Q;9!w{,!#5`'!wS/29fC!#kJ4Q80!'45%!%Bz%!%3>/8!%/2'O3Q1kQ;C!%113!{V%!t'?Q8JO3S<B!%3?18J!#rJ,<!t?M!ws%!t?7!t1%2xQ;B!#V90fQ!t-'!%3J-Q1k!t^$!t-Q!%3U&!sx+g!sx12xQ9!%=d,!vN57!u5A!$D2$!t-<f0!%4\0B!sl3!'ZC$8BO3S<DQ1Z!$@x$<E!xE$GO3S<F!#p0%:>!#Uq$<!s<$H!w=07!t&%!s<'!s4&!s`$<G!s4&!sy&!s4&!t:&!s4%!tS'!s4$!'\[$4NQ5efBO1!%4^$5iO6Q::O6Q:;O6Q!%4w+5fQ1k!%57&O6Q<?Q!|U$<;Q!#5Z$!|]%!#5a%!%tb&!%594:!%2@,5lf!&{T%!s6&!%5C'9?!$L=&!%51-!%5#-!#7A,O!%'[21!$H?3?!sTA!$H<'29fDf!#|a'O!$k@>!$=|4!s?&0fE!#t&2Q!$h/$!$oy,!%%{-5tfE!u}0!%6%-E!#4}-I!v4+!vd-!%5t-D!u^>4!v43<I!sTA!v4/G!$lZ$!v4,!sQ+[Q!%4+&!%6:-!%60-E!t5>5!tc3:F!sTA!tc/H!#b<$!woB7!wo=I!wo:29fJ!$lx$S<J!wx6!%74/H!u#5!%7--!%6|-H!uR<!+@;,Q11f!w`-!v,>8!v,1Kf8!wh1!%7_-!%7U-!xf?9!wW311!%6M-!s`6rQ29fLf9!wOD;!wO=M!wO=Nf!$r_5!$Ni,!%8F-L!uO><!uO6M!w,H<!w,1Of<!w'/!tT&KQ!%6{3=!t@6N!t@H=!t@1P!%9L$O!'@J?!vy36<!vd/Rf!%7%:!%9D-O!tb;6V!u=1Q!u=H@!u=1S!%9t$!vU/6~!s~1R!s~HA!s~1TfA!v;::y!yx+U!yx=V!v:<88!#4H-N!ta>D!ta1WfD!u_1<!sB,X!#TO$!%%F;!x84!%#G0Zf!%<;=G!tU1[fHO2f]fIf[Q11fZ!u7,S<KQ1tfY!s8,fXfE!%<:3:PQ!%92'\fNfS!%92@ZO2S<!};-!#Jl&PQ14f_!%8W'9!$M+%!$'L6^!#dt$M!$'L+<L!$'L&<NO!$'L0^!$'L/<NO3S<O!$'LJ<M!$'L4!tL&P!$'LV^O1Q<P!$'LA^!u,'!$'L'^!yf$<O<Q<NQ<N!s?&<NO2O<fPO4Q<OQ3?!v\%!$'L&_O!$'L2!wF%]!|E/S<Q!$&J-<Q!$&J5!s\$_!s\/!$'ZQaO2S<R!t60R!$'Z7cO2S<!%:J$S<T!$'ZC!$']7!%vL+!%vC-!&'y99iO3!$+7-!%vjA;tf2!$'c/6O2!%ve0!'il-!$oG_49!&'o+9[!$%{&XO2S<U!$'Yh!%wd$!$%t$<U!$%tN!&Yr]9O2S<V!+2Y,!xa$W!#il'!$q3Z!#gED<!&,l'!sS@<V!sS$!t`+7!t`}!%x^+!$+_98!$+_/!#mUE!yE+48!x;+!%v}ani2q4__x!%,K$q!s+$!$+W7!#7k&9c!$ss%5!#;F$RQ1Pf2Q1!$;c'f6f5O!&-i67!~}$f7f6!#;]&;v!+]d$!$+=&!s~$6O!+2]'!$+;]q!$+A-<Tfc!$+A0<S!#5D1Q14fgO1f8fSfUfZfiO<!#;',!%I3:!&LW$!$+4011Q1DQ<K!%H>'!#<`+!%H>+:ZQ:\f0f[f\p,1KfQ!$ag1>!#>Z;J!#>Z5`O3Q!#Kj'!%A_>K!#HL<]!#AR<Kf!%A_HL!t+=^!t+=_!#@Z6!t&4M!t&=_!t&=Mf!%B#9N!su;1!%?-8!%B#$N!%B#AP!$Xi4<X!tv+b!tv=cf!%A|:!sf+3!sf9!%A|$Q!%A|2R!%A|?T!vk=f!ts=gf!%A|:U!%A|?W!t<=i!t<=jf!%A|AV!s};9fh!s}7!%A|$if9O2S<Y!%A|,<Y!%A|$ifV!%A|~!%A|Tr3R!%=c%r!%A|Ds3R!%>'%s!%@bG!%BJ~!%BJc:x!%BJ=!yd<D!yd=E!zz3!#9?,8eO8i2t2HM!wE$ti2u3HM!${B$!%+K$Vf0O1!%C%8!sL$`!sL$!+Y}$!+]3$!%8]$d!s+$e!s+$f!s+$g!s+$h!s+$!%CG$!%B8;i2v2IH!s2$v!s+$5f0!zR&5i2w2Hs!tJ$wi2x3HKL!s3$xo").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma memchr0_run : forall regs (ret : word),
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 10 = s -> getr regs 11 = Z_to_bv 64 0 -> getr regs 12 = Z_to_bv 64 n ->
    exists regs',
      msteps (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs (0x206f0 : word) mem rom) (mkst regs' ret mem rom)
      /\ getr regs' 10 = at_ s K /\ keeps_cs regs regs'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_S9Memchr ()) [] "#&2Hp%1p%2p%3p%4p%5p%6p%7p%8p'2g00<jg0057S10g00=VS11g005US12g002oS13O1O1S14O1S15g004TS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g00>;f0O1g009kS1>!s:%?ZS1?f2g00A:S1@Q!tA$2QS1A!t+$g00A]S1Bg01IkS1CQ15Q!sA&O2dO3O2f1O3Q!st$Q1?f3Q!sj$!sJ$2Q14!t]%DQ1BQ!sc&D!s^$S1EO2p,1s!sc/4!sc-1!sc+F!sc-F!sc&GO2g00CUS1HQ1;g00;mS1IO2S1J!sw/5!t\12!s}$!vR&KO1S1LO1S1M!t/-M!t/&NO2Q!t&$p,1nO2S1OO3g0000g001XS1Pg0024S1Qp,1K!v0,g003TS1Rg0044Q!w}&8O1O1p,3bufO2S1SO1S1TO2g05FV!uy$1g007hS1UQ1PQ1Ig00;CS1V!tL%sO2S1WO2S1Xg00H;S1YQ1Wg00HW!uN'!uH&Z!s6$!xi$[O2S1\O2S1]O2g01T5S1^Q1<p,1s!v:$!v@'9!v@'DQ1BO3S1_O2S1`f0O3i201spB0120f4g00B9S1a!sg%!w0$bg06J`!u7%O6!sy,8Q1_O2Q1b!vP$gkQ1!tw%!z^$cQ1Bg00ZMS1dg00ZiS1eg00[IS1f!u~$\5S1gQ!s3'US1hg00:ES1i!s8$]3S1jQ!s3&`?S1kg00^5S1l!s;'^`S1mg00_?S1nQ1ng00__S1og00`cS1pQ1ig00aNS1qQ1i!uB&rg00hRS1sQ!s<&cO2S1tO4g00bXS1uO7g00c8Q!t6&Q1oO2S1vg00cZf0!|N$dLS1wg00dfS1xg00eFS1yO2S1z!v:$!s9$ff0f2O2Q1yO3dg00fR!tR%f1O3O4S1{i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1YQ1I!t}$f0i247__arith!sD$4i257liafas!sU%5O3Q!y{-:cS1|!wd$!ud$}O2S1~!sx$}!s9%20!yS$7Q!s8$I!s3$81S21!uG$i!s<&3S2!s?$QS23Q22O1S24O2Q21Q22Q24g00I4S25Q1=!s%$Ug00INS26g00K0g00KiS27g00N:p,4RCa1!x5$OZ!s4/Q9!s4+O4S28g00RXS29g00T8S2:f=!{-$;!~H-!~N+!s%+!s5+:!|>$2;O1!s$'S2<O1S2=!s6'!{s%2>p,3memp,3romO5S2?Q29Q2:f0f<!sA1!vx&!{j'0!{j$S2@Q!|A%p,1KO2S2AO3S2Bg00UWS2Cf=f0O2O2O2i265regs'!|~$6O2f0Q22g039aS2DQ28Q2?Q1=!tL'!uc4!uT/!s8'!uV'S2E!u_,!s7%F!uV&G!uV3Hi271r!tS$7!wt%!uJ0@!#8M,!si&IO2f=O3S2J!sS,2@!~\$S2K!sg9!tM'LO2Q1JO3S2M!sO9M!sO&NO2Q1OO3S2O!ta<!uv+!#5d$2PO1S2QO1S2R!sl&S!#7z&!#7V+S2TO3Q2Cf>f0O2S2U!wU%O2O2S2V!u~,!xd'=!vO1i282r2!sM$8S2W!vP&2BQ2UO!s=+Xg018jS2Y!{h+Q26!xA$!s{$>Q!y}5ZQ2HO3Q2VO2i292r1!sr$9g019DS2[Q!s%$f=Q2L!v^&\!#<$0KO1S2]O1S2^!ur&_g05XFS2`Q1?f=!z\&aQ1AQ!vG%bO2S2cO3Q2SQ2TO3S2dg01GAS2e!t|'!{b&Q2dQ!yO5f!{g1!sK$IO2S2gf<O3S2h!sD3!tP%i!y?&j!sc4LO2S2k!uU&l!sE4NO2S2m!y'&n!sE4SO2S2o!u@&pQ2Cf=Q2dO2S2qO2S2rO2S2sO2S2tO2S2uO2g01G\S2v!u`1[f=Q1GQ!vT'!tc%w!w+'!s%-!vc%x!|r/yO2S2zO3!}b6!#3n+S2{!#?c&;Q2{!#?c$2|!v|3}Q2fQ1wg01L0Q1<O1S2~g014>S3!s6%O2S31g05dZS32!u1$8f=!yo2g06L!uE$1G!tb$0Q1LO1S33Q2y!tS&!s2$!tS$Q2zQ2|g06N0Q1wQ1xg01QbS34O2S35g06OcQ35!sA$<Q2z!v_$VkS36Q16f0O1Q16f1O1!w_'6f2O1f1f0!#B|%iQ1Vf3!#;Q$Vf3f1O2O3S37pB1000!sI,2f1!sI%2f0O2!sc&6f3O1!sA$3!sV%S38Q37!sB&4O1!t$$!sB&g01WIf2!tJ%f0n20010!s#$12!s-%0i2:2b!}e%:i2;2b!|}%;i2<1n!s1$<S39Q!uR438pB112:!s+$;!s+$<S3:f0Q1;g01JNS3;Q2>!xi$7O1S3<O2S3!#:H&!xh$O3S3>!vd$i!xm$!up+Q1;Q3=!ur$!s1$>O2O3dO4i2=1HpB212=OBS3?Q1^!{]$J!wN$!#3]+Q2[f>Q2LQ2`f0!xC$O3Q3!#3o23@!sT+!#3Z%>!#3Z'3AQ2_!{a&>!}e%3BQ2bO2S3CO3S3D!#32'3E!~p53FO3i2>1b!v_$>Q39Q!v9&Q1J!s}$J!te$S3G!uv&1I!uv21JO2S3H!uy'G!uy&!ut%S3I!~Q'JQ3GO3S3Jg01WmS3K!v0<?Q2L!zB$!v$5L!v$3?!v$'!u},?!u}&M!u}&NO3S3O!u},P!u}4O3!uu&!#3`%!t1$3A!tN6Q!tN,3A!#7t%2^!#K`+2^!~{%3RQ3C!#3\5!#3_$<O1S3S!#3d'3T!#3d+3T!sg&U!tI3VQ3FQ31Q!#3@&!to5g06QVQ3RQ1EQ1@Q33Q2b!#39,b!#39$3CQ3Ug06SIQ35g06U<Q35!z_&3BQ!#K='2`f0g02EhS3WQ33!sx/O3O2O2Q3N!vW+!#3h$3CO2Q1?!v9$_O2g01jUS3Xf>g00ljS3Yg01i3Q16Q15O1S3ZQ1!|{$[g01iSS3\Q!s9$!xA&4Q1eQ3[O1O3S3]Q1_Q31O4O6!zc/3;Q3>Q!}i%^!w4&!vm$O3S3_!zq&3T!}i3^!}i,_!zn0OBS3`!xu1DQ3_!wR3a!sC&1xQ1=g01I>Q1!#Q|&2R!x}-R!x<&b!#>8&I!#Q|,I!sC&cO3Q3D!yj$DQ3bg05k]S3d!vh$DQ3c!vs&DQ1NO2O2O3n!#5s&20101!u{$U!u{&e!ty3f!yM%g05m?!yO$7!s{$U!yO2VoS3gQ3bQ3cQ1Ng06Xb!#9H']SQ3g!#S>$6ZUO=S3h!#3//!#<$3!{B/i!wS&j!tu$_!tu&k!wa'i!wa3j!wa,k!#3Q1l!#3Q&!xU%i!|D-i!{B&eO3S3mQ!#3c$3j!#3c4!#3=%@!#3=4@!#3=%n!#3=%oO3S3pQ2SQ!wQ&p!x2/O3S3q!w_&p!#@w$3rO2O3f0!wH3s!#3:,p!#45+t!#745u!|_,!#9#$?f?Q3qO2S3v!uB6!tm'f0Q!tK%Q3j!sy3wQ!s|9!u%%x!s|>!v3%!tL%y!#=o%!t-5z!t-6J!tzA!s~$!tN%{!s|:|!s|-g064=S3}!xA$dQ1JQ3xO2S3~Q2T!t@'O!#4f+!sI$f0O2!w-$!si%S40!sP$xg03\lS41Q!#:O'1OO2S42O2S43!~-$!yy%xQ1<f0!t0$J!|}-000!s}04!s}$i!y&$i!sb/Q41f0Q42!tU$!sj9i2?1z!so$?S4!#7$$ip,1n!sp5Q1I!uG&!t\>?S46!u[%Q1yQ44!#C|&TO2S47!sl%!#^e%48g064YS49!t7$xQ48Q1yO3S4:!#WQ$!sN';!#C@%4<Q4;Q4:!s5'=g03]I!sO->g01TSQ1SO1S4?!#Wb$Q1!tI$@g00kHQ1QQ1W!#Sg%4A!#W`$4B!sP&4AO2!s['!s?$C!#XM'GAQ!sU&O2!tM%!tS'Dg01U8Q1ZQ1[O2S4E!#Y]&Z!ss,[O2!s<'\O2S4F!si1G!sN'ZO2S4HQ1dg01U`!sz%!#F8$!#EQ$@2Ha!w+$@S4IQ!sP$!sa'\!tf-!sF$JQ1Bi2A7__sat65pB212Ai2B!s7&6!s7$Bi2C!s7&7!s7$Ci2D4cstr!s4$DS4K!t2$iQ1iQ3YQ1fg00mJS4Lg00n6S4MQ1ig010GS4N!s1%10S4OQ4Og00W`S4PO1O1S4QO2S4RQ!sV$Q!sQ$Q4OQ!sD$2!s6'PO2S4SO3O3g011OS4TO2Q1eQ1fO1O3S4UQ!#`{'12;S4V!tf$hQ1iO1f1Q!s6$g012YS4WQ1if!|\$Xf2!sJ'O4O4S4YQ!#aJ'137S4Z!#`5+mQ1n!s%$oQ1k!s=9!#aH$16KS4[!s1%3[S4\!tX$4O2S4]Q1t!u7$VDS4^Q!sA&3O2S4_O4Q1uO7S4`Q30Q1nO1Q!tMVQ1rQ4^Q4]!su+a!su+!s^C1sQ!tU+O8O8S4bQ1vQ1{!#ay$!#am$!#ad$i2E4__x!#LM$Ei2F4__x!#Lg$F!y#&1PQ1Qf1!|;&cf0O2S4!zP&!wD%e!{]%f!|D2!zb$E!s+$Ff0p,1Kp,1np,3HK!s+%0O4S4f!#bw&G;!#bw%_de!#ca$GO4O6Q42g03]iS4gp,1nQ!zj/!yC,Q!x`,!w4;!wVE!w%N4^!w%,S4h!w+%i!w+;!v|%!vt04dQ4eQ4e!vO;Q!v7'!v$%!um-!|9%!uo,!{l$1O2S4j!uyC!uL@4_Q1sg03C6!t5$!#ik$ZO2Q1;O3S4k!ud+l!vf,lO8!ujA!sk$Yf0!#5i%mQ1Yf1!s3&n!ul/!y7$np,4Hn64O2!ur/S4oO3O6Q3HQ4g!#FT&d!v#4!~^&!uz+!x1F1r!uK+p!u>;!#6y&IO2S4qf0!th-5!tXj1sQ!v}+!tU<4F!tJ1O3S4r!#ps+!#=T$3!#=M;S4seg03[KQ1J!#?n%tg0654!s6,u!st+!#A0$1O!#@f%S4veQ3xf9O6O4!#Np&TQ3~O3S4w!#G#%2TQ!#G#:A!#G#4!#Ns$S4x!#G#$4yO3S4zQ2S!#T:$!#C&24{!sz,!sM$!tf&|!#SeIt!sy6}!sC,!#Yu%F!#__,!#yM%4~!s]1Q3uQ31g045e!#Rx&!t&3g06\HS50Q3RQ3c!#_>%2]O1S51!#L$+2Q!#K{%52!tD&51Q52!tD%53Q4~g06^;S54!#S@$_nS5!#S@'o!#EX&xg02A<S56f0Q1?Q4|Q3qO2O2S57Q1y!#GQ13y!s]+Q56Q4yf0O2S58!sP-S59!#G~+!s2,b!s_0!#\-$bO2S5:!#Z0$5;!t<3iQ1|!#Be$!|H%5<!#96$5=!sB$!u1&]=S5>f0Q3HO2S5?!sk,?!#Fi3xQ5>Q5=!u%%@!sP0!#:D$U!sM+f1!sL%A!sL$!#OX$!#aR$S5B!#b,-!#a8$S5C!sa,2f1O2S5D!t/&1000S5EQ5B!sI,3f!w#$F!sI-g02]Z!tE%!#b-:H1m!t~$H!s+$<!u+&5!#8<$H!#a`$f0Q5=!uj$!us%W!us'iQ1|f0!v`&G!#v`$5!sp%?S5If4Q5<g06aaQ1WO1S5JO6O3pB212=Q3HQ!#3-$V!{>$`Q1b!x'&KO2S5Lg06<1Q1I!#9X=!#9NBg014`S5M!#<C8hQ4lO7!#9&'!sM:!#<_F[Q!#:E%rO3S5N!#60'!sa?5N!#6]/O7!#:PG!#{X%!y^%OQ4mO2!s;+!#AD%!{<$P!#Ii$5PQ1\!#JS/12Ef0Q1Wf:!#:j0O2S5Q!#6f%!|[$5K!|Q&R!yf$eQ3nf7O6Q3yg03nhS5Sf@!$&'$?Q3t!#S$$5TQ3Xf@Q3YQ3[Q!#]`+SQ2TO4S5U!s@4_Q3oO4Q3]O3O3S5VQ3qQ31O4S5W!t%+2_O2S5Xg01gHS5Yf@Q5V!s`%!#lE%2~g01j3S5!sz$3oO2O2O6S5[!#^e/g02DHQ3jQ3WQ51Q1@!#5/$!#`X'S5\Q2!#f_&2F!#Z115\!#Z1'2!#f\0O@g031KS5]Q28Q3uO2O7!#TQ&{O2S5^f0O6!{['vQ5Sf?!vW+O!#UY$5_Q3Xf?!v=7N!v=&S5`Q2N!v;&a!se+!w>%b!se%5`!v^,cO6Q3k!tI,O7O7Q3G!tZ-2wf8O6O7Q2eQ2hQ2u!#Xh+=!#uh$5d!#6^&<f0f=!#73+e!sQ%f<Q5e!#Si$f<O2Q5df:O6S5fQ2gQ3Xf=!uG&!xg82c!xg-gQ2I!#c`&2eQ2jQ2t!t]&2a!tS-Q1b!tT,h!#8U+5h!#U@%1bO2Q2af4O6S5iQ2i!tV%5g!#di,2eQ2lQ2s!#9H+!t//J!t/,j!s{'!{o$kQ2kQ5Y!st%2L!xO$!z>&Q!z9%1J!y_%lO6!t5&nQ2r!vu0!x\$m!t?0O!t?,n!sR'OQ5n!tK'OO2Q5mf7O6S5oQ2m!uH+!x}&!t9&pQ2q!vQ'T!t//!#ZI,5pQ47Q2o!u=,SQ2T!u=32T!u=%q!u=$!#<Y-2Cf>!#Au%!#q&$5:!#|v,5r!$#0%>g032mS5sf=!sT$\!sQ$KO3S5t!tA&!sB%!s?&!s4$!#~b&g034Yf=O1g036FS5uQ2Lg0385S5vQ1zO3O6Q5u!s_$!s60S!s6,S5w!xr&O4!s$/Q1=Q2V!$&u/1!{P$f>O3S5x!s@21_O2S5y!#~6$5z!s^3!$+A'5{!sA3!$+3'5|!sA3S!#F:%Q2Cf?!#=k$}!$'N&Q!$3A,!$&W/3!#D}3!s?&0f@!#Dm15~!$$m$2BQ2CfA!$1+$S60!$'k&O2f0!t_,3!uu%@O3S61!ty04!uu%6!$:|$S6!$2S04!uu-64!sA3!uu+65!sA3!uu/Bf4O2S66!uu+!sR/5!tN&7!tN&8!sD2!tN-9!sA3!tN,:!sA3!tN/Cf5O2S6;!wCB7!wC=D!wC26<!wC/E!wC'=!wC97!uY&>!uY&?!t{08!uY/@!sA3!uY,A!sA3!uY/Ff8O2S6B!w#69!t-/C!sA3!t-,D!sA3!t-/Gf9O2S6E!v_@;!v_=H!v_3F!v_/I!v_'G!v_9;!u9/H!tv0<!u9/I!sA3!u9/Jf<O2S6J!v?15!$1#%6!$7~0=!sb1Kf=O2S6L!us>?!us=L!us3M!us/M!us'N!us63x!tm&!$8s0@!tm1Nf@O2S6P!xh2A!sL1OfAO2S6Q!u9<C!u9=P!u93R!u9/Q!u9'S!x-9C!tW1RfDO2S6Tg06=^fEfR!#jz%fQfAf=f9f5f1!#J+]Q4h!#IcB4pQ4h!#HYH5!w@$4q!#H_%1O!#H43!#b7$3HK0!#[}16U!#M_+5IfFQ5<Q5JO6!#ay/!uU4VQ1iQ4Xf!#Ze'O4!#_=`!#gB$!$Mj%2S6V!#KW/S6W!#gM_!#M'+tO3Q4^Q6V!#M-&!#N0^!#in&5hS6X!#N5,!t566W!#h4$!#d'NnQ1PQ4cf!~j'PQ1Qg00G^S6Yf2!$1n%cO2f3O2Q1Yf3!#Mv2!#h,6n!xx%4Hn64!#h4$!#JZ%!y#+ZO=!}4<FQ4~Q1<e!}8:S!#\U2!~I00Q1EO2Q2AO3S6[!#8`$!$HV%!uo$6!#4h=G!~U=T!~U3\!~U/G!t11!t/<H!t/=U!uL7!t+%V!t+0!#3X%!t&4I!t&=V!t&46G!x]%!sg/J!sg;1fW!w9=5y!w2&]!#9Q$1!#;_?L!$%446^!tv+Y!sA3_!u}/Z!#6Z&`!v$0!t,%!sl+3!sl3!t{/6!y/'a!#9f$4!#;I067!sE&b!#9B$5!u@>P!w5=]!u=3c!u=/^!u='d!#8q56>!tP&e!#9D$8O2Q!$Jz:S!tP=`!yc=a!yc1f9Q!$I{+!sd$R!s};9f_!vx=1`!u/&fQ2Cf`!#A[$gO2f5Q2eQ6fQ6gf1g03CYS6hf`fRf9f=f0O5!#Kn$i2I2K!ta%Ii2J3A10!s3$J!#`Y$!#`W'1012!#``%!sF$=i2K3RUN!s3$K!sS'1!sS:!ui&!sL$i2L1xn201!sQ,12L000i2M1epB212Mi2N2KC!s\$Ni2O3R14!s3$O!tdEP3R1!uF%P!sS+1!sS;Q3R1!#xF$Q!sSER3R!v;&R!sSES2R!t#%S!sRC!s+$9Q!#P>$!{[;2!z1=?!{[3i!z4/@!{['j!{[,!#92,9eO8i2T3Hal!sD$Tf0O1Q24Q!$XmI!$Xg&!$X[$S6kO1S6l!$9D'6m!$6y$6n!ts3o!t=$!$X\&!$X5$!$X#$!$W\$!$W9<2xO1S6p!t#&qO2!$[S%Q1QQ1I!$W'+O2S6r!#:B4!$U#'9O1S6s!sm&t!#DJ'!$WR,O2S6u!tv&2WQ2X!~p7ZQ6oO3Q6u!v~&9!#rR&dQ6qQ3;Q!$Uf$!#A0&vO3S6w!tU&!tM$!$?D%6s!#o^$6x!#X0$6yQ!$U{46yQ!vi5z!u[1Q6y!#Sp$<!s>5!$gi'!sW4!#LK&!s?4!#LI&!s?3!w@$!w#3!s?$!vj,Cf=Q6y!vo/O2Q!$Ud+}Q6zQ31Q!$N-7!$M[13E!vm&3B!xQ-3Q!vM&!v56{!#qC'3IQ3JQ!$L/4!$Kd13P!t1'M!t1H!#ve13QQ3VQ6{!uH$!$Ej&3aQ3f!s;'hQ3lQ!$@|7!$?Z-2[Q3t!tX'n!yR/|O3S6}!t^'S6~!ul570!#uG2!$?n,3wQ!sF5!$?8,3z!sF5!vN0|!sF/!$=w%!$=l0!$=N&Q43Q!$<[-!$;v/!$;>147Q48Q49Q4<Q4=Q4>!#Kc$p-0!#Kf&!$-d0!#Kd$!$5&/3!$+1%3O2S71O4f!#L3,3!$5+/72!#r#C0]QS73!#LT[KO2S74g00b1S75!$&>+O6S76!#LVB!#rx\74!t6&g015DS77!sX7f5O6S78O7S79!tY,b!#L%Ji2U4__x!s:%Ui2V4__p!#;,$V!wu01!#yf$Q1I!$t\$1S7!$?r&7;Q!#L\%I!wu%<f4O2S7=!$5{%3!#Lc$2O2S7>!sN&!sG$?!$5x%4!#Lq3!#L}7!s+$U!s+$Vf0Q20Q1}!$6>&f4f7!$6B/8S7@!#M=-!$63%Q!$6--!zN;!yhDQ!xeE!wT/i!wTK!wL%!wD%S7A!tn07;Q7=Q7>Q7?Q7?!vNSS7BQ!v/1Q!$3F,rO6Q4seQ4tQ4uO6Q!$/@/!$/27!$-9-2[Q4|!#55%4x!#55,7C!#6jL!$-74!$ZQ/2Q6kO1S7D!#?o'7E!$-V+7E!#<X$7F!#B0170Q31g03gfS7G!$-Y:Q!$-T'53Q7FQ54Q35Q!$,n6Q57Q34!#ow'7H!sI'!$,Z-8!sI0I!#6t+!s2,!$,P-;!sU-!#6\%!$+},Q5?!sF,?S7J!#7#+!sI,@!sI-!yG'U!sC'A!sC$Q23Q5BO1S7K!y?%!s7$CO1!sM'D!sj&!~0%LQ7K!s@'F!s@-g03;K!$+A@W1y!tX$W!s+$LS7M!{#'L!zI$W!s+$LS7N!$+G723Q5HO!#40$?f4!#]t&O!$+#25LQ!$#Y-R!ts$!$#N,Q!$#I'5TQ5WO6Q5XQ!#}k1Q3;Q3j!$X^$7O!z5&!yn$O3S7P!#}d%7EO!#}d07OO!#}d&7P!#}d1!$6_27P!#IZ6!{K71Q!{C/Q!{C-Q!{C&R!{C7Q!{>/!t<1g06bBQ1N!$6n%!$6f/]!t7'S!$6f+7S!$Za$7Rg06d5!$6`$e!#{n&3{Q!{V96!#g<%NO2f0O2!{d0T!{d-!$V$4xQ!$7I$J!s\0!#?=,!{U9>p,1n!t91?Q7MQ7N!#^o$!$1m'!#8-~!#8--!$H$e!#@+W_Q!#?t-S7UO6O8!s$%!#9dR!#9a;!#>6$4Q1IO3Q!#>1&!#=Dc6f9!#=D0!#=A/!~J3!#=M1Q7AQ7B!sz45f8!sz=!#;4&!zr,O!z6,eQ3{f:!sD/3{!sD0!#3T5!$2|%NO2!$3|$5V!$&0,!#3i07P!#3i%V!#3i&Q!#3i%W!#3i&Q!#3i2V!#3i+W!#3iBW!#3i7!#K;$!#QL%p!#QL,p!#3U%XQ6|O!$p-6!#UD,7Y!#46,Y!s_&Z!#<S82FPS7[!#4;,W!#4;1g[Q7X!$p$+1!%/E'!$p,%1!%@},S7\Q6|Q7Zg06iN!#49$kA!$p5,n!#3K&<Q3;f0Q!$p0-!t$,!$6[%7]Q7C!#3f+wQ1<Q6|O!$gb$t!#SJ$!x4'!$oK:7W!x4&!$oK&!v:$O3S7!$oK&7Y!x43!$oK+7!$oK2!x406}Q7_!x486~!t<&6m!wP,6m!vB&`!#8`8!wK'!s}4g06m4Q6xQ3cQ7\Q2TQ7`g06ng!w#$70Z!w#-!#81'<Q7]Q2!$1}+7a!#7{,a!vD/2TQ3;Q1J!#D1-!$o&$i!s9,!v@02T!v@,b!v@0!tI&2TQ7bO3!#EX+!$3K$7b!$:u-!}U-1?Q6}Q3q!x?'!$8H16qQ6|O4Q5VO3!$:L&!xX5!$p1%7cQ6!$5^$i!w9$!xJ1c!u0+6n!xJ3!$<|$!}>+6}Q6t!#G+92O7!s$%Q!$=A;5_Q5aO6Q5bQ!$<GQ1!#Zc&2[Q6w!tS'S7!%3:%7e!#\@37!%37%7f!$,,$7g!sE32LO2S7h!$%n$7i!sE4NO2S7j!$#G$7k!sE36qO2S7lQ6rO3S7m!sE4tO2S7n!tu&o!#\^$7dO2S7pO2S7!sd$rO2S7sO2S7tO2!zJ&5dQ5eQ5fQ7e!$>:-!xg,!uq$4!x~7vO4Q5gO3O3S7u!$>H07gQ7!$>H,5hQ5iQ7f!t0%7u!$=l07iQ7!$=l,5jQ5kQ7h!$;4$7u!$=K+!$=8+7kQ7!$=8&5mQ5nQ5oQ7j!t-+!$<R/7mQ7!$<R&6vQ1!$<R+6r!}S,v!tP'!#K&'!#5w%!}J-w!sX-!sw'rQ7v!#5p&rO2!~#$b!s[/xg03_J!%K]%!s?+3S7yO6!$;6%Q7l!ud+!vx$!$=r26vO2O2!ut+oQ7p!v|'!~8+n!si,t!$>]%!$>J@5rQ6qQ7wO3!{G'!#f6%!uR-!sX1!$?&/K!$?&+Q6qf0!sm6!$?1'[Q!$?%&O3S7z!u[$r!sW'!sM%!s<'Q5wQ5!u}$!$>g/6t!s6-7xQ!v\-!$>l0!$>n$6uQ1UQ!$>Z$!$>B$!$>,$!$=p3!#f:7f1!#f9,!$>#+!#w0=!#4O4Q5~O3Q!$=X1!$=D$!$=+$!$<o$!$<Z3!t_94!t_-!$<i+O2!si$8!s+$9!s+$!$<%2!su95!su/;!uTD7!uT56<O3Q!$;i1!$;Q$!$;<$!$;#3!tW98!tW/B!uL0C!s+$!$:f2!sm99!sm/E!uDB;!uD6FO!$#v$!uD/H!tO$!$9|2!tO9<!tO/J!u<-!$:#2!se9=!se/L!u4@?!u46MO3Q!$9g1!$9Y3!tG9@!tG/PO!$?T2A!s]:A!s]/Q!t|>C!t|6RO3Q!$9R<!t?9D!t?/T!tt2E!#pw0SfE!t`>G!t`6!$/n/U!$-h6!t9'G!t91VfHO2g072Mg03?AS7{Q6YQ2bQ1}O2S7|O1S7}fIfV!$;Z&UfE!$;\,!$9I-1!$`&'RQ7}O1S7~!sr&5GO2!#T]&g03?a!sO&7~Q7|O!$bp%g03@LS80Q1IQ7|O2S81!sD$S82g00i`!#Q[&>!#Rs%if!#|b$L!s9-!%\g$jEQ5C!#\7%!#\z%Q7~Q81g00jcS83g00<KS84!sy'!u%$1R!sz0!s1,84!#FG&Rf0O1!vu&LQ7}Q81Q83Q1iQ!sr+7{!sl0R!sC$0!$^y%!s<%g03@iQ7|Q7|!#J]&!ue$5O<O<!s>&85O<Q4?Q4@g03AV!v2'g03B8S86!yS$Y!vH,7Q8!$90+7|!%Cn-81Q1I!%>2%8!vB$4BQ4Dg00l9!%]/&Q1XQ4CQ1~!#U$-Q4EQ4GQ4IQ4Jp-0!#U}/3YQ1fQ4L!%$h3!s%+!$l<&88!%$z$!%%h$0n_!s-%oH!s-&i!#J:&!sj%88O2S89O3Q4SO3S8:O3Q4TO2!t@389!tI'R!sP$!sM48:Q!%&#0!sJ$!#s}671!%%b-!$@uMg03BR!#rWN78!#ZtF!$?E$!$ye$2bO2Q6VO3S8;!#[2&8<O7!#saW8;!$x1/Q7U!#Ja$!#^+A!#]5U6V!#]5/O!#v$}!$BU+!t`C1sQ1t!$il'!t`}!#y0%7O2!w/+!#we86O6!tV-8<!#`OZi2X4__p!#3d$X!}a386Q1Uf!$rT&0!#78$f1O2S8=O3!#3;'8=!#3;,f0!#3:+!#x1$7<!$EL%cO!$Ey,If5O2f7!s]+4!t+&5O!%Ur'!#a`L!s+$Xf0Q1]Q87Q1WQ1}f5f6fRfUfWO9!#`b,B!s+$Ci2Y!%7+%!#a#$Yi2Z!s7&!sT%Zi2[3z!%7l%[i2\3H!s3&\!s+$DO!#m|'Q6ZO?!#<a;JQ7`!$G2=!$Bw7!$Fu$Jf!$FuJK!#=m4!t-'X!t-7!#>&$Kf!$FrHL!#>s5_O3Q!$CM1!s_5M!te=Z!te46NO!$FO3N!sg;1f[!vV8]!$C}$!$FA@P!$/U48>Q6cO3Q!$CY1!s\%8>!#LV&!$DG2!tD&a!$Cq$!$Eb'!$ET$R!$ET?T!v:=a!wy=b!#B}5!$E@$U!$E@?W!t<=d!t<=ef!$E@AV!s};9fc!vH8fQ2Cfdf9O2S8?!$E2,8?f1Q6hfdfV!$E,0!tH$I!s+$!$DxC!s+$!$DqO!$Dl6!~<$M!sL$Ni2]3R16!s3$]!$DaD^3R15!s3$^!$C3GP!sLHQ!sLHR!sLH!$DsM6u!$Ds=!~o5iO3Q!$DJ=!s=$Tf0O1!v_$1!vd$21112M1112<i2_2s!wB%_i2`2HM!s2$`i2a3H1!s?%ai2b2Hs!s2$bi2c3HKL!s3$ci2d3H!$H|%di2e3H!$H\%e!s+$ai2f2H!s8%fi2g4Hret!s4$gi2h3!s3'hi2i4reg!&&4$io").
Qed.

End MCHR.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Theorem ref_memchr0 {RCa1 : RunCtx}  : forall mem (s : word) buf K n rom regs (ret : word),
  mchrH mem s buf K n ->
  ret_ok ret -> getr regs 1 = ret ->
  getr regs 10 = s -> getr regs 11 = Z_to_bv 64 0 -> getr regs 12 = Z_to_bv 64 n ->
  exists regs',
    msteps (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs (0x206f0 : word) mem rom) (mkst regs' ret mem rom)
    /\ keeps_cs regs regs'
    /\ getr regs' 10 = Z_to_bv 64 (bv_unsigned s + K).
Proof.
  intros mem s buf K n rom regs ret HOK Hret H1 H10 H11 H12.
  destruct (memchr0_run mem s buf K n rom HOK regs ret Hret H1 H10 H11 H12) as (r & RUN & A10 & KC).
  exists r. split; [exact RUN | split; [exact KC | exact A10]].
Qed.
