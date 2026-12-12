(* reloc-zl14c *)
(* [comment removed for export] *)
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
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import TgtO_zlib_uncompress_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec CatExec CatSim SeqExec StepTac Hoare StoreOk WalkTac MmapSim MuslStrlen RefMemcpyLib. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import U9MemcpyBase U9_code_21000_21d44.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import LiaFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U9Memchr () := KReplay.lz_vm "#&gkC:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW8U9Memchr4MCHR2KLC56Stdlib6ZArith6BinInt1Z2le!sB<3addK47Corelib7Numbers7BinNums1Z02!sD=8positive03!t-<6of_natC!sk+4Init9Datatypes6lengthI45stdpp9bitvector;definitions2bv00!tt>N!ttI2!wP~!wP,8KE_factsI!uj15Logic3and00!y%~!y%/E!tQ82eq00I!xb?0!x==moduloC!wu@;bv_unsigne!yrA1I!y,;3nat00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!xoG1C8!w>s5Hoare6ret_ok!t,u8PropExec4getrK!|4D1K!x`74Tru!ut~3at_!y$A7Z_to_bvC9!{^~chr2Mc!t1~!t1%Hc!#6K<div!sC=sub!#7I=t!s_=pow!~#:x00I!xCt6CatSim6msteps!}<=?!s<23Run<run_segments!#5<t5WorldQTgtO_!sk9_!sg$1M?loaded!tZ,!vEuRunCtx6rc_inp!t-|5rc_s!t,~rc_mb!#4g~mkst!t-~3fx0!t,u<RefMemcpyLib8keeps_cs!#@T;7nat_indK!#:n?1!#>5~!#>5'7al_room!#3V;7div_modI!#8y<0!u?<4list01I4!t'&9micromega:ZM!s1';!t@%!uX$!#?Q-!sr80K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#>t3!uO31!v6<8B!t\&C!y#@CZ!sT$Checker_sou!|:4!#Er+!#DD<4bool!z[?!sF$1!tZA=!tZ0C!yu<4f!x`5!ts%5False!#GL=3mul!sC<=mod_pos_b!u|%!wgG5!tu6;ZifyClasses7rew_iff!sMB5mkrelC!uJ78iff_refl!siEapp!sK69SatDivModCZ_div_nonneg!s,&!sWCmod!sW1!#4/A2K!xR@!#4//2!w&D5Psatz06!sOK4!}0>3Pol!|_/!#Le53!t6K2!#9F@!u{O1!#6d?3!sD@2!#4fE8!#4;D!uD=6option!t7H5!sJF3!t[E4!sIE!slF5!#S/<eq_dec!#3F16Specif7sum!#4y$!}B83not!#5t9x!#O+v!#B&'6regupd!#MY~mchr3LDv!#AA~!#AA'3sb_!vM~5v_xor!t/~5v_su!#Hk~4v_!u7~!u7$and!#Hm~Lib3LB!ye~!ye-2b_!}M83and01K!#T7~eps02!#^MH6bv_eqb!#Z/@4BvWf!#3P~v_addiI!#8@B!#d8~!#d8+4m_l!#5+zCU9_code_21000_21d447W_2191c!tA~!tA4F!tA%!#GBA2!ta~!ta4D!u|&!#EF7eq_ind_r!#<024Znat5Nat2Z9is!#Dm&!#<U:>pow_po!sND:pow!#E0'!#B[A3Op203!#j?=N00!|lA5!}9$!un86!un%!}1~8step_xor!{W~!{W920!{W~!{W92!#b|K>Riscv!sE+8is_ecall!{w~!{w92!#]Eu7WalkTac>!xj$sub_at_pc!xp~!xp:4!xp~!xp:4!x0~!x0:4!x0}@getr_!#HV$s_hit!#X[<prod!#X[>!sF$1!#N3C1!uC}A!uC0miss!#5N}7!{b$!#5M~!#5M:8!{[~!{[:8!{[~!{[:8!#:R~!x&$an!#C'~!#C'82!#C'~!#C'8!tA~!tA6!x'%c!#9j~tep_bne_tk!#9j~!#9j:3!#?\~!#?\8!tA~!tA6D!tA&!#U]}c_eq!#NH~!#NH'6tw_hi!#x^~4btgt!#Hm@9bv_!$3d$!{|}?!#5$$ddi!#Bi~!#Bi=6!#Bi~!#Bi86!#Bi~!#Bi864!#:4~!#Wk$_!#WK~!#WK+5m_lbu!y>~!y>:!#@L~!#@L86!#@L~!#@L868!#;G~!#;G&f!~H~!~H>!#@Q~!#@Q86!#@Q~!#@Q86!$;}=eqb!#q?>b_eqC3!#8`$7tactics<f_equal_help!#gd~!#gd,z!vSz!t6+:c_eq_LBv_!#>l~;!{V$jal_x0!{S~!{S97!#Ct~!#Ct87!#Ct~!#Ct87!#[jvSeq!#ka%jalr!t/}<!y6'r!y7~!y7<6!y7~!y7:6!y7~!y7:60!#su~teps!#[^v!#w]/<!$AL&_up!#xq~yLib=!t:+refl!t;~yLib?not_in_regs_dec!vf~!vf$callee_save!vf~!vf$:runs_trans!$DM<eqb_n!#P^~!#P^,3bnz!#Qo~!#Qo,_loop!#?M<to!$c-$!#sc3!$;D-;!$<V%_re!$U?=max!sn68ZifyInst@!$dA$_!t@%_eq!sp<8max_sp!$3M3!$2l%or!$G#G6!$4vD7!z6~yLib>!}v+!z:8!#y&,8inj_succ!$:zM!$<>K5!sOK7!$Nh~!$Nh+tw!#js$!#<R~!#<R63!#VZ~!#VZ83!#VZ~!#VZ8!tA~!tA6!vw%!#T;~!#T;83!#T;~!#T;838!#_^~tep_bltu!#h]~!#h]>!#T<~!#T<83!#T<~!#T<83c!#Po}5c_ltu!#;f<lt!#UE=ltb_l!#h/u7StepTac6u_Z2bv!t/u!$or$7at_addi!#>?'!#;%'divAZplus_mod_idemp_!$U|<9add_asso!$o7~!#Vs$rd_const_M!y&~3rdn!$1aJ6BvBase=bytes_le_to_Z!u}~!u}2H!#bI~tep_beq!#bI~!#bI<8e!#53~!#537!tA~!tA7D!tA&!#Xk{9getr_zero!x'~!x'9f!#Xh~!#Xh7!tA~!tA7D!tA&!}5~!}5'!#?B~!#?B;8f!#HF~!#HF7!tA~!tA7D!tA~!tA:W_2194!#ak~!#ak84!#ak~!#ak84!#ed~!#ed84!#P8~!#P884!#P8~!#P8844!#UF~!#UF,_fou!$;'~!$;'88f!#QM~!#QM7!tA~!tA7!#3~$!#QM~!#QM+!#C@~!#C@<f!#C@~!#C@8f!#C@~!#C@8fc!#P#@ge!xQ}@!$7X$uipc!$7Y~!$7Y=0!#:d~!#:d80!#:d~!#:d80!$$j~7v!x0%!y]=shiftl!tQ~!$Q>$!$h>~!$h>90!#=B~!#=B80!#=B~!#=B80!#E4~!#E480!#fT~!#fT80!#fT~!#fT8!tA~!tA6!vw%!#eB~!#eB80!#eB~!#eB80!#9@~!#9@81!#9@~!#9@81!#9@~!#9@81!$5|}!$;'$mul_at!x,~!x,:!#7p~!#7p81!#7p~!#7p81!$Nz~5v_mul!x$~!x$:!#8y~!#8y81!#8y~!#8y818!$1&~!$1&+w!$1&@7div_po!$mk~9u64_range!ya~!ya88c!#ac~!#ac8c!#ac~!#ac8c!#CU~!#CU78c!#X\~!#X\8c!#X\~!#X\8c!#CU~!#CU78c!#WJ~!#WJ8c!#WJ~!#WJ8c!$%q~6v_andi!x%~!x%9d!#sb~!#sb8d!#sb~!#sb8d!#j_~!#j_78d!#7l~!#7l8d!#7l~!#7l8d4!#eQ~!$~Z%!$pX~!$pX=8d!#8~~!#8~8d!#8~~!#8~8d8!#5,~v_sltu!#C/~!y<$!t3$!y6~!y69!#;=~!#;=8d!#;=~!#;=8dc!%Ef;sym!sB85proj2!$0Z}c_ltu_ltb!xb~!xb9e!#;v~!#;v8e!#;v~!#;v8e!${@~!${@+7andi7_u!t;~!t;/_entry!$Ap<mod_sm!%IQ~!%IQ5!yl%!#>k~!#>k8e!#>k~!#>k8e!#OY~!#OY8e!#=Y~!#=Y8e!#=Y~!#=Y8e!#=Yu!$K\$4at_!#Gb~!#Gb8a!w|~!w|:a!w|~!w|:a!#TW~!#TW8a!#@@~!#@@8a!#@@~!#@@8a!#JI~!#JI8b!#>U~!#>U8b!#>U~!#>U8b!~i~!~i:b!#;`~!#;`8b!#;`~!#;`8b4!#ib<add_0_!%WD~!%WD78b!#7'~!#7'8b!#7'~!#7'8b!#7'~!#7'8b!#7'~!#7'8b!#7'~!#7'8b!#7'~!#7'8c!#7'~!#7'8c!#7'~!#7'8c!#NZ~!#NZ+6h_loop".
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
      msteps (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs (0x21a30 : word) mem rom) (mkst regs' ret mem rom)
      /\ getr regs' 10 = at_ s K /\ keeps_cs regs regs'.
  Proof.
    intros regs ret Hret H1 H10 H11. pose proof KL. eexists. split.
    - mlbu F_21948 D_21948 K.                       (* [comment removed for export] *)
      stepb_tk F_2194c D_2194c ltac:(condb).        (* [comment removed for export] *)
      stepret F_21960 D_21960 ret ltac:(exact H1).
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
      msteps (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs (0x21a38 : word) mem rom) (mkst regs' ret mem rom)
      /\ getr regs' 10 = at_ s K /\ keeps_cs regs regs'.
  Proof.
    pose proof KL as HKL.
    induction i as [|i IH]; intros regs ret j m Hret H1 H10 H11 H13 Hj Hi Hm.
    - (* [comment removed for export] *)
      eexists. split.
      + stepn F_21950 D_21950.                      (* [comment removed for export] *)
        stepn F_21954 D_21954.                      (* [comment removed for export] *)
        stepb_tk F_21958 D_21958 ltac:(cond).       (* [comment removed for export] *)
        mlbu F_21948 D_21948 K.                     (* [comment removed for export] *)
        stepb_tk F_2194c D_2194c ltac:(condb).      (* [comment removed for export] *)
        stepret F_21960 D_21960 ret ltac:(exact H1).
        apply mst_refl.
      + post.
    - (* [comment removed for export] *)
      eapply (runs_trans (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) _ (fun r => mkst r (0x21a38 : word) mem rom)
               (fun r => getr r 1 = ret /\ getr r 10 = at_ s (j + 1) /\ getr r 11 = Z_to_bv 64 0
                         /\ getr r 13 = Z_to_bv 64 (m - 1) /\ keeps_cs regs r)).
      + eexists. split.
        * stepn F_21950 D_21950.                    (* [comment removed for export] *)
          stepn F_21954 D_21954.                    (* [comment removed for export] *)
          stepb_tk F_21958 D_21958 ltac:(cond).     (* [comment removed for export] *)
          mlbu F_21948 D_21948 (j + 1)%Z.           (* [comment removed for export] *)
          stepb_ft F_2194c D_2194c ltac:(condb).    (* [comment removed for export] *)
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
      msteps (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs (0x21a04 : word) mem rom) (mkst regs' ret mem rom)
      /\ getr regs' 10 = at_ s K /\ keeps_cs regs regs'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U9Memchr ()) [] "#,Hxp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000g001XS10g0024S11p,1Kg002QS12g002oS13O1O2S14g003TS15g0044g004TS16g0057S17g005US18Q!s%&3O1O1S19O1S1:O1S1;O1S1<p,3bufO2S1=O1S1>O2g006:g007hS1?Q1?Q10Q!t:$8CS1@O2!s6$@Q!th%Q12Q!su%AO2O2S1BO2S1C!s]'@Q1>O2S1Dg009kS1Eg00:ES1Fg00:cS1GQ11g00;CS1HQ17Q!t},!sz$I!u&%JO1S1Kp,1sO2S1LQ1@O2S1MQ1AO2S1Ng00;mS1OO3S1PO2S1QO2!tO$CQ1Qg00<KS1Rg00<jQ!v5$=VS1S!v2/TO1S1UQ16Q1KO1S1VO2S1WQ1VQ1FQ!tz$>;S1Xf2O1Q1EQ1Vg00?ZS1Yf4g00A:S1ZQ1U!v%$3O1g00A]S1[O3S1\O2f3O3S1]!s_%Q1Yf5Q!sU,8Q!tK%^O1S1_Q!s[%`O2S1ag00B9S1bp,1sf3O2O3S1c!sl,6!sl-S!sl$O1S1d!si&e!x5$CUS1fQ1KQ1OO2S1gO3S1h!si,7!tW18!so$!v1&iO1S1jO1S1k!sy&lO2Q!st$f4!t[%m!sp,8!t[1!sc$nO1S1o!sc&pO2S1q!sf%g00D;O2S1rO3S1s!sl,9!t^1S!t^/t!s,%u!sv&v!t['g00E^O2S1wO3S1x!ss,:!ta1tO1S1yO1S1z!si&{O2Q!v1%|!s\,;!s\-IO1S1}!sT&~!t?'!sA$tO1S20O2S21O3S22!{U'Of:!|-$f:p,1K!{w$23!t+$FQ!{R$Q1Lf;O2!zx$Q!zp$24!sF'5f?!yS$GAS25g00G^S26p,1Kf<!sX&S27O3!t:'1Q!sD&=!sD&f<!xc$H;S28f<g00HW!vi'!vc%29!s6$JO1S2:O2S2;!tp%<g00I4S2=Q1W!s%$?g00INS2>g00K0g00KiS2?g00N5p,4RCa1!tw$OU!s4/Q4!s4+O4S2@g00RSS2Ag00T3S2BfA!vz$K!z,18!s%4S!xk-!~^$!s$'S2CO1S2DO1S2EO1S2F!sB/G!wo%2Hp,3memp,3romO5Q2AQ2Bf0f@!s>1!vf&!xf'0Q!}+$2IQ!}#%!x,%S2JO3S2Kg00URS2LfAf0O2O2O2i205regs'pB0120O2pB1000!s+ki211mpB1121i221j!s1$2i233ret!s3$3i244regs!s4$4S2Mi251i!s4$5S2Nf0!#5U$!u\$DQ1PQ!s:%!s1$1Rg00W:Q1RQ2M!u8$5Q!#5F,Q!#5A&]Q1cQ1hQ1mQ1sQ1xQ1|Q22Q23Q!zt-g00W[S2OO1Q!z]$!ye$X:f>f!#5Q$2P!zm%f>!{\&@O2S2Qg00YgS2R!{+'?O2S2SQ1AQ1[g00ZHS2Tg00ZdS2Ug00[DS2V!y~$\0S2WQ!s3'PS2XQ1F!s3%nS2Y!s3']LS2Zg00^0S2[!s;'^[S2\g00_:S2]Q2]g00_ZS2^g00`:S2_Q!sQ&Q2\Q!sG$Q!sB%^S2`!#8W$aIS2a!uo$!}F$bg00alS2cQ!s<&OO2S2dO4g00bSS2eO7O6g00c3!t%,^O2S2fg00cUf0f2g00dGS2gg00daS2hg00eAS2iO2S2jQ1EQ!s9%af0f2O2Q2iO3dg00fM!t>%f1O3O4S2ki264__ffpB2126i278__varmap!s8$7i285__wit!s5$8!x-'AQ1OO3g00flS2l!z=%f0i297__arith!sU$9i2:7liafas!sf%:S2mO3S2n!sn&2S!#=`$gIS2oQ1AQ25!s:$AO2O2Q1G!s3,O3S2pg00gfS2q!xl'!y&$r!xl%Q2TQ2U!xP$Q!xX&Q!xS&Q!xN&Q!wq9Q!wl$Q2dg00hMS2sQ2bO4Q2eO7Q2fQ2k!v:%!v-%!u}&28Q1O!#6>$0!ua%!uV'tO3S2u!#8%'!u;$r!xf&vO2Q28Q2v!uK&S2wg00i4S2x!|#+Q!{z%5!uZ'A!#7l'yO!#8c'OQ2yO3S2zg00i[S2{!}9'E!uT%1Ff0i2;1x!}]$;!s>-!zN%j@!s9%f1f0O3S2|O1i2<1y!sU$<!s[%S2}!t]+1Ff0!sq'OO1S2~g00j^S30Q1R!tJ'!u4$15!sS0!s1-RQ2g!sK%f0O1O2!t4&31Q2O!uH$g!{q+32O<S33Q2y!s%$!s?$2yO2S34O<f4O4Q!up$kCS3!vF+BO2S36!#33%!w@$36!s1+!v_$37!s4&!v{,DO2S38!wT&!#6I-g00l4S39!sO'CO2S3:!t+0:O2S3;Q!s|+1G!sS'EO2S3<!tC&=O2S3>!#7S/-0!vQ-Fg00leS3?Q2Vg00mES3@g00n1S3A!sD%nZS3B!s1%oCS3C!s1&dS3D!#Fo$3EO2g010BS3!sw%10kS3GQ!s%%2OO1O1S3HO1S3IO2S3JO3Q!t'$Q!sV$Q3HO2S3K!s:1!s_&2S3L!s9&2!wa$MO3S3NO3S3!~_$11JS3PO2!}2'O3!}4'g0126S3Q!st$Q!tf%2TS3RQ1Ff4O2S3Sf2!}Y'O4S3Tf1Q!sD%3O2S3UO4!}o'g0132S3V!}t9!~3AQ2cg013VS3W!w6$!#DK%2S3X!~C&g0149S3YQ2]O1Q!t49g014[S3Z!sB:5?S3[!sB7f6O6S3\!tsA!th&9O2S3]Q!#4--O7Q!tfA!t#@g015cS3^!t2-!vx$_!s4'8!v&+`O3S3a!vJ%6FS3b!se%6iS3c!vf$bQ3XO3Q3]O3S3d!#5u&!tk'!uUA_Q2sQ!sy$Q3`Q2bO3S3e!si&S3fO8O8O8!#6i:i2=4__x1pB012=i2>4__x!#3C$>i2?4__x3!s4$?i2@4__x4!s4$@i2A4__p!s^%A!}&2!#6F'f2O3Q1?f5Q28f4!#9o'!#:;$6f2!zI%gQ11Q2oQ1Af4O2f5O2O3Q28f3Q11!s\&S3h!#CU912=!s+$>!s+$?!s+$@!s+$Af0Q3>Q3=Q25Q!#37'ifEp,1Kf3f4f5O8!#<7&B6__sat1!s6$Bi2C!s6%2!s6$Ci2D3Hi!#:%$Di2E2H!s2%Ei2F1H!s1$FQ28!#T&$1f?!t:&jO2g017Lf@!#F9$g017lS3k!#8l%!s<%3S3lg018LS3mQ3lO1O2Q!sI+A!sI'nQ3mQ3nO1Q!#J0,Q2>Q2@!#Gt%EQ!#H52S3o!#H8'D!sA3p!#H;$2KQ2LfE!#Gi$S3q!#9/%0O2f0!tR&B!tR'rg018eS3s!tO9F!tO6t!tO+E!sA3u!tO/Ff0O2S3vO2S3w!tR'g019?S3xQ!s%4fE!#PW0:!#7&$y!#K5$3zg01:aS3{g01<ES3|fCQ!#7W'!s%&IO1S3}O1S3~O1S40O1S41O1S42O2O1S43O3S44Q!sr$=nS45Q43Q1YfEQ1{O2S46O2S47O3S4!#Sn-TO1S49!tU%4:g01?OS4;!s^&pO2S4<Q47O2S4=O3S4>!t-%A0S4?Q4=!sA&@O3S4A!sA%BPS4BQ4@!si&vO2S4CO2S4DO3S4EQ1p!s@&lO2S4FO3Q1lg01D1S4Gg01ETS4HfC!v=$4IO3S4Jg01G<S4K!x&&!y:'Q4J!y;44L!#NP0Q4J!#NQ$4MQ2JO3S4N!yT$Q4JO2S4O!{H$GWS4P!t$02hQ1Wg01I9S4Q!vH$!vN$!wu$g01IfS4R!s7%O2dO3S4S!vp'O!vh&TO3S4UfE!xi%4SQ43O3n010!s#$20001g01JIS4VQ2H!wP$9O1S4WO2S4X!uL3YQ4LQ2gg01KkQ1VO1S4ZQ3Y!s1$O2S4[g01LMS4\!|b$g01N7S4]Q!te,_Q1[Q!u&%1_!u&&^!sC$7Q1jO1S4_!u2%Q4RQ!s2$!sK&`fCfCg01OjS4aQ2gQ2hg01Q]S4bO2S4cg01R=S4dg01T0S4e!w=$!#\[$!xc$f!s7$EQ1Vf0!s?'DO2S4gO3i2G1b!|G$GS4hQ2gQ1VQ4fO2!y7&!w~$if?O6S4jg01TNS4kQ1=O1S4l!#BC&>O2S4mQ35!#Xe$!#Sx%4n!#5#$4o!sN&4nO2Q!#Cw-!sH&!#7J0S4pg01U3Q29Q2:O2S4q!#IP%29!#Co'2:!#I+$1OQ2;!sf3r!sK'9O2S4sQ2Tg01U[!sw%f1O3pB0000i2H2Ha!ur$HS4tQ!sP$!sa'!s{/!sF$uQ1[i2I7__sat65pB212Ii2J!s7&!#;e$Ji2K!s7&!#;p$Ki2L4cstr!s4$LS4v!t2$F!#M+3!#BB$!y_$w!#M1H!#=R%_Q2dO3Q2cQ3_!#M7A!#=D$S4x!#<[,1f0!z#$f0O3!#;^$S4yf0fEO1!#;'&M;!#P<%_de!#Q7$MS4zQ!uA$!#=Y%!uD3!u:-!#AY9!#C<8!#OsD1V?S4{!ub,S4|Q!#Cl93O6S4}!#AG,4|!#@`<!v:%!#?~$S4~!#@%&!#aB&0O2S50f1!z?'!wp$51!#?63AS52f0Q10!#>n$O2fEf:O3!vi%!vZ&53Q!xu+!s%%3?Q2VQ3@Q3OQ!#I-0S54!y9,!#I+$!y?$2O2S55f!s;'!#I#%f3Q3UO4O4S56!wGC!yrJbO3S57Q4{!#Eu&tO2S58!wD'59!#G2^Q58!t$$`!su+:!#F<H!t`&!s^,;O8S5<!xMH>!#Eo$S5=!wG,!#]l$0!#4^$5>!v}%?Q10f3!s2%@!sI&!#UM%5Af3O2S5B!#E,@S5Cf!#pH%fEf6fJO5!xx/O?g01VfS5DQ16f0O1Q16f1O1!#<'&6f2O1!#Ud$!}e'H!t_%!s/%1O2O3S5E!tM%!sI,2!zf%Hf2f0O2!sc&6f3O1!sA$3!#5~%5FQ5E!sB&4O1!t$$!sB&g01WDf2!tJ%f0n20!#;|&12!s-%0i2N2b!#BQ$Ni2O2b!#IK$Oi2P1n!s1$PS5GQ!uR45F!v:$N!s+$O!s+$PS5Hf0Q1K!#g|38Q1SQ2FO1S5!#gf'S5J!#=v$5KQ4X!#W/%5J!#J@'1HQ1KQ5K!uy$Q1KQ4XO2O3dO4!w<$FS5L!#@%&!t<$!su$Q4R!s2%!#<a$5MQ4XO3S5Ng01WhS5OQ1VQ5KQ1V!#F;-Q3xfGQ3zQ3{Q3|fEQ!#D5%5PO3S5Qf0!#?&15R!s^+!s%35QQ3zQ45Q5PQ1YfG!#D^$5SO2S5TO3S5UQ4:Q!#DC$G!#DC$5VQ5TO2S5WO3S5X!sf$?Q5W!s<&YO3S5Z!s<$BQ5Y!s_&vO2S5[O2S5\O3S5]!#D9%G!#D9$5^O3Q1lQ4GQ4HfE!w7$3S5_fF!u@3`O!#OG$GQ!#C=$!v-+F!v-,D!v-+aO3S5bQ5K!sm3c!#Cs-Q!#Cn$!#CO0!#Ah&!#AC$O3S5dQ5b!vQ$bQ4SQ45Q1Y!s2%O2!s1&!se&z!se-z!xG&e!#c>$!#D40Q4VQ5MQ4WO2S5f!tr3g!w{=b!w{'aQ1YfF!w{&hO2S5iO3!wx,F!wx&jQ5iO2S5kO3S5l!wx'k!s<&mO3S5n!wx'm!s_&!wx$oO2S5pO3S5q!wx&F!wx&r!wx/D!|/%sO3S5t!#MS2Q4[g01XDS5u!w9$?Q5bQ5M!sK/g01YhS5v!vw$SQ5eg01[[S5w!#EL']NS5xQ5vO1O2S5yg01^NS5zO=S5{Q5GQ!~$;SQ!}x/|!}x&}!w@$K!w@&~!~''|!~'3}!~'+5~!~'160!~'1|!~'-|!xb$Q5fO3S61Q!}{&}!}{5Q3xfH!zv,F!zv'62O3S63!xS&1YQ!s2$!y}%63!x\%64O2O3!~I465!yL<!sw+62Q1YfH!sn&6O2S67O3S68!yO,H!yO%69Q67O2S6:O3S6;!yO&6:!s<&<O3S6=!yO&6<!s_&v!{Q%!yF&H!yF$!yC/!#vr$3S6>fG!u43?!~=,e!vT$P!vT6!u?'f0Q!u|%Q5}!so3@Q!sr5S!sr>Q6!#:S&!sr5A!sr0!#3},5U!sT6B!t',5!#PK&49!~q,49!~q%6CQ5WO3!#9r6!#9u$EO1S6DO1S6E!{$+6F!y~,6F!so&!vd4HQ5`!}+%`AS6I!}+$@!t|5g01ajS6JQ6C!#4i&o!#4i,o!t,&K!}I$WQ6Gg01c]S6LQ4cg01ePS6MQ4c!v}'V!#OU'Q4;f0!zk$8!zv$O2Q6:!wT3T!sU/Q69f0!sM1!#Oy$5W!#6\%U!sp$g01gCS6NfGQ3?g01hnQ16Q1UO1S6OQ1VO2S6Pg01iNS6QQ!s9$Q3zQ5TO4Q3?Q6PQ!s=0PO4Q2UQ6PO1S6RO3S6SO3S6T!sZ%Q4cQ2gQ4Zg01inS6U!u-%!{E$6O6!te&1p!te$jPS6VfGQ6TQ1pQ4[O4O6!#4G-4!~a$4WO2S6W!xc&!x<$O3S6!#?5&6F!#4016W!#40'6!#?516YOBS6Z!zO1XQ6!#V?26[!#;2/5dQ5X!z[$XQ4SQ4?!u=$XQ6C!w/&XQ4S!#:K31!#:K$6G!u8&\!t33]!z1+l<S6^!#87&XQ!z\1g01m_S6_Q4SQ6CQ4Sg01oRS6`!#87$Q5xQ6_O1O2S6ag021ES6bO=S6c!#82@!|0/!$4-%6e!u#$X!u#&f!w$'d!w$3e!w$,f!w$2g!#82/!t$$!}2'd!|'&hQ6\O3S6i!#85%6e!#3k5!s%'fI!#8;+G!#8;'jO!#42'jQ1YfI!#7?%kO2S6l!#=e-I!#7<%mQ6lO2S6nO3S6o!#7<%1YQ6oQ4:!#8u%o!|>$S6p!#8u8q!#8u5!sq+6n!t/&rO3S6s!#8/&r!tR&vO2S6tO2S6uO3S6v!#88%I!#>X$6wO3S6x!#8>+G!w^%yO3S6zf!#eK26{!~w26:!#7M6!ti&f0Q!uH%Q6e!so3|Q!sr57!sr>Q6n!#8A%!sr5}!sr0!|p-6=!sT6~!|p36=!t7$=!|p$B!wV$=!#DW'6=!#6l&u!#6l,u!yg%70!}2<h!{1%71!tM272Q6?!}2$238S73!}2&6=Q6h!}2124\S74!#BC%70g026OS75!}2,74!}2$76g028BS77O=S78!}2?!}5%DO1S79!}:+7:!}:%7;!u/$e!u/&<!}:&7:!}:27;!}:+7<!}:17=!}:0!t$$!}:&7:!#BF$71O3S7>!}7&7;!}7>Q3xfJ!}:,H!}:'7?!}:+7?Q1YfJ!}:$O2S7@!}7/J!}7$Q7@O2S7A!sZ&?Q7A!s9&BO3S7C!|>&1YQ!s2$!xd%7C!|G%7D!}G87E!t|3!sn+7B!tI&!se$FO2S7GO3S7H!}-&J!}-%7I!#BC-H!wO%JO3S7KfI!t<3L!|73r!vT6!tP'f0Q!u+%Q7;!so3MQ!sr5t!sr>Q7B!}'&!sr5N!sr0!}'/v!sT6O!sC,!#8_4!$=n+SQ2!#mg$7P!s,%Q!ze,R!yc-R!}6&S!t63TQ6{!|l%:5S7U!|l$@!ta5g02;^S7V!|i%!ta$7Q1nO1S7W!ti-n!tJ'X!tJ&7WQ7X!tJ&YQ7Sg02=QS7ZQ4cg02?DS7[!vv'u!{n$!$74$2A7S7\!#BD$7!#HC&Q4b!v^'S7]!wU0!s]$Q7\Q7Gf0!sP2^!sP&1r!sP04BQ4?!#CQ$7@!{\&Q7F!s''!sh/_!sh'g!sh8Q1r!|i%f0O2S7`O2Q!s'%!ss8a!ss'w!ssAQ1gO2S7bO2Q7bO2f0!s&%!sr0cg02BWS7dfG!#d'/!#i}3QQ1FQ55f1!$,[,7e!#gtY4|!$%;C!#a}/7fO7S7g!#bb'7g!#b0H!uC&1?Q50Q10f0f1!$$A$?Q51Q10f1f2O2S7hO2S7i!#ad4f0p,1KfIf>O!#gQ07j!vL@!v7Ff!#ev+f!uCP28f0Q11f1!#cx$7kO2Q28f1Q5A!#p%/!u9+fI!u;$9!u93l!u9&5=Q!#d=,If:fNO5S7m!sT/O4Q6tf?O6Q6kf>O6Q6mf@!#IX$6v!#6w%nQ6VfI!#Jd56u!#J{76r!s=54:Q6n!sT9l!s=9jO4Q6RO3!s$%S7oO3S7pQ1vQ4[O4S7q!tt+3zO2S7rQ6NfIQ7p!th%!#L1'Q!#L+$6u!#L+$S7s!#Ke/g02DCS7tQ7;g02EcS7uQ7WQ1Z!#4N$Q1[O3!#;V$!#6l&7R!#=z%w!#=l&R!#=l2v!#=l+w!#=l1xO@!#803w!#6x2y!#C:,vQ6KQ6w!#S6=7PO1S7zO1S7{!#81+!#Z6,7!#Z6$S7!#Ta27~!#81'FKS80!#81,w!#811H5Q6K!#CE&k!#CE,k!t&%81Q4`Q6wQ7}g02Ih!#7l$K[!#S,+6!#5+&1VQ4Vf0Q7uQ4_Q1ZQ!#|u&!w0%Q7I!#<F2!s`,f0!sE/!#S0$6wO2Q4!sM%OO2g02MNQ6wO1!{-,lO2!{'%7pQ1l!#Q[87w!#C4$82!xW'!#^s%83!xW'!#^e282!xW+83!xW0OBS84!xW1xQ83!wF285!#Gf/!#ed$81Q4TO3Q6!#Ka$xQ81Q6y!#G?683!u$&6!s~37!xF+O2S88!tK%g02P]S89!t0$^Q4`fGfGg02RPS8:!wv%TCS8;!#9|&YfI!$#u$8<!wF/!$$^%HO2S8=!#9g'8>!s]'!sE%GO2S8?Q8>!wk&8?O2Q8<fC!w[&x!t%$!#3`71pQ6wO4Q7pO3Q1`!wt&S8@!#5-%4xQ4yf0fI!#{x&!#5O%8A!sG'~Q!#xc&I!#xc%!#8848B!#xc2!#xH,!#wtD!#w-D!#vYJ!#xI+!$Q|$2!$?5&8CO3S8D!#;x/O8S8E!#vtN!uU-?Q!#vT-!t5,Ff3!$<c3!#vV1Q!#9+1?!#W<@!#46,8!$[b%8HQ86!|V&8G!|V3H!|V,6!#6/08I!#Lu/!su$!#5,%8G!#Lu$86O3S8J!#Lu%8HQ!#Lu?!#L{%K!#L{+I!#L{&8K!#L{'8KQ1YfK!#W7$8LO2S8M!#L~-K!#L~$8MO2S8N!#L~'8N!s9&O!s9&BQ8O!sV&vO!}C$P!#gG'K!#L,$8Q!#L,-!$k<$8RO3S8S!#MC38T!uJ&8SfJ!sB3U!#Ja77KQ8!#Vy28V!sC,!#R677z!x/'O1S8W!w:-W!#8=%!#_S1Q7L!#3v$V6S8Y!#9>%!tI4g02W_S8ZQ81!#9A&d!#9A,!#\I%8[!#<m%!$c35S!s%-y!tp,\!s,%]!s8,^!#K++8^!s~&_Q8Xg02YRS8`!#5F$[ES8!#HD&7JQ!#HD,!#K#$8SQ1e!w~%bQ2i!#:61!#Q9$eO2S8c!sb/Q8Rf0O2S8d!sZ-S8e!#JJ+!s2%2hg02]8S8f!{c$;!#Qu&2!$Tn$8gQ2h!s{%f0!tL/!#F{'!t?%8ff1!t>%h!sL$!|i%!$#`$S8!#F|%Q2|!sU,2f!~W$j!s{&1000S8kQ8i!sI,!$&e$8l!sI-g02]U!t9%!$$08!tm$!$#|$P!ts&8kpB1!s;$112Pf0!u_,I!#4'$mQ1O!}p$F!sA+p,1K!u|%F!#3+,!s[$JO1!$5P$i2Q1z!t8$Qg02^5S8nQ1<!sR+O1S8oQ8o!t7&!s{+Q2g!sM%!v3&8oO2Q8n!s^$<Q4H!sV$p,1K!#4X%1<!sO&4HO2!$6?/!$2c/!$UH$B!s+$C!s+$D!#6\'pQ3KO3S8qQ3MO3S8rQ!$U?8!#JzE!$P-Cc!#Mq,8s!#:?B!#O&9!$7C94O6S8tQ7f!$7F,8s!$Q&>!#:'3AS8u!$PQ,!zd$0!zd%vQ1?f3Q7h!#8h&!$i7$!#:4?AS8wf0!$8,%KO2p,1KfKf8f@!$1l18O8Q1Og02^RO6!#>E%FQ7\!~Q$gO2S8xg02`:!#\,+8yO6Q8c!#@<&7K!~E&zQ6VfJ!#@?3lQ7J!#L441pQ7I!#LK77G!s=9B!#MO77A!sT9@!s=9?!#MO/!#MU%8{Q1e!#MP$8|!uK,lO2S8}Q6NfJQ8{!u?%!#MP27J!#MP%8~!#GZ38H!#EX$90!#=6&W!#>,$91!#>&&W!#>&190!#>&'91!#GZ0@!#:W29!#fp1!s@,7tQ8XQ7uQ17Q1SQ1^!w}$92Q1ZQ92!#M;5!s%;8\O1S93!#;5+!s$3S94!#9A%92Q94!#9A$95O2O2S96!#;L9aeQ!#hZ$7KQ!#;q0g02cLS97Q95g02e?!#hQ+97O1O2g02g2O;!#hH@!#`Y,98!w7&9Q7tQ91Q7uQ!u}+!u1$!#Qv%9:!wX&98!wX39!wX,:!wX0!#BY/!t8$!#>E%98!#BY$96O3!#BV%99!#BVGL!#BV+J!#BV&9;!#BV'9;Q1YfL!#hS&9<!#BS-L!#BS$9<O2S9=!#BS'9=!s9&>!#BS'9>!sV&!$&q0L!$&q3J!ve$3S9?!#BJ2!u;&9?f!$5Z1!#=g'9!zn18SQ99!sj88Sg02heS9AfJ!#RT%4`O2O2!sT28U!yT%jF!#Aw%!sy4g02km!#Aq&!#I8$!#Av,!#II&dO3Q4`fJg02m!#@w%oS!#@B+KQ1\O2Q!#O9+fK!uJ'fF!#A+&\!#N[$K!#5B58R!#5B78Q!#4>78P!s=9O!#5B78N!sT9M!s=9K!#5B5Q1\!#PA%O!#QJ%fJQ9@g031FS9!vv%UO2Q!wT$1OO2fGO6O7Q9:f0O!#:_$FO7O7Q86!s71O7Q1YQ6s!#^U$9C!#VP%o!#]&'9D!#R;%s!#]&$9E!#]&%oQ3zQ6r!#]&3r!#6X%9FO6Q7<!t=/!sn$;!sn&GQ6NfH!vM66:!#^{87!s=92!vM-S9H!sQ%!td47!td'I!uE&;Q4:O2S9J!tU%9H!tI%!s_4:!s_'KO6Q6f!vm21YQ5Q!#Mg$9LQ!$+a$SQ1{!vZ&M!$,-%Q!uj&NQ6N!sI%3zQ5P!t;35P!t;'OO6Q5~!vZ04X!s51KQ4NQ4O!{i&4i!{b-Q2J!~/,P!sH'fQ9P!#DF&!#Wy&O1!s/+fC!#DR-V!$IE&!sD&!#DX&Q8uQ!#@0,EO2S9Qp,1KfEf2f:!#@32Q!$ZT$Q4MQ6VfE!}/64I!}/84F!x\84D!s=9@!}/84=!sT9!y`943!y`0!#e}+9S!#ZP&S9TO6!#p+/2LfF!#8c5!$Br,f0O2S9U!#8B'5jQ9UO2S9V!#8;+V!s9&W!#8;+WQ5o!#84&!$B=&5sO3!$h/%G!#rD/!tTE!#DB$9XO3S9Y!tX%f0Q9XO2S9Z!tW,Z!s9&[!tW,[!tWJw!tW;!t>'Q1r!t+&\!t?,\!s9&]O3S9^!tB']!$PA&!tAAfQ!$}t%9_!tK5!st-Q1w!su&!$Q|$!st1g032hS9`fE!u0344!v^&43!v^&aO3S9b!uF-aO2S9cO3S9d!uI'c!s<&eO3S9f!tS'e!tS$S9gO3S9hQ1pQ9_!#=K%IQ!tK$!s<'!s4&!s`$9g!s4&!t+$9e!s4&!tP$9c!s4%!tt%9a!s4$fE!{1%g034TS9ifEO1g036AS9jQ3zg0380S9kQ2jO3S9lO6Q!s'%j!sx$!s>'m!s>+!sC&1p!sC'!s6&l!sS,nO6Q4Ff=O6Q4Cf;O6Q4<f<O6Q46f:O6S9oO4O4O4i2R3HjK!w;$Rf0O1Q3mQ3r!tn$9\S9pQ!$k?$1W!#?I$f0!#Zf8!s%%2DO1S9q!#FT0r!#Df%s!#[b19ti2S1r!tI$S!$r]%1!%<Y,\O2S9ufEO!$mI,2IQ4gO!%=+3eO!%C+%9v!sA3pO2S9w!zU&CO2S9xO3Q3!#C5$2O2S9y!tP,3ui2T2r!zB%T!s8$w!s2&!$tS43tQ9tO3Q9yO2i2U2r!#W7$UQ4JQ!$ot6Q!ux5zO!$ou4!um${fDO3S9|!sD,4MQ4fO3S9}!sX4eO2S9~!uw%:0!sE4pO2S:1!{@$S:2Q4OO2S:3O2S:4O2S:5O2Q!$pn'4YQ9zQ4[Q!$nj%Q!$ne$!#l3$CfCQ4aQ4cQ4dQ4jQ4zQ!$c7&!$}F2!#WX2JQ3NO3!$cH2:6!#~\6!$cS%Uf4Q3SO4O4S:7!#WWCZ!#Wn[!$cB$TO2S:!$cB&O6S:!#k<D9!#XEZ\!$$IF!t[,7S:!#lO+5<!%&]@!#XY3?!s+$@!s+$AS:;!%&87f0f2O3Q!%=p&S:<Q10Q7kf!y8$=Q1?f6Q10f2f4!|B$:>Q10f6!sE%?Q10Q3hf5!%F^?!%&5=S:@f0Q9QQ1@!%%#$>fEf2f6f:fJO9!#@J/?Q5LQ5NQ!$_\4!$_#'5_!|w5:A!#i$15cQ!$Z['5t!sW4Q4[Q5{Q60Q!$Us7!$Tp'6>!t:6B!#f;1!$S#-6@Q!sF5!$RS,6A!sF0!tz$6BQ6HQ:AQ4[Q!$Jk'6[Q6]!s;'cQ6gQ!$F^7!$Ds'6z!tx6C!tX2!$C^-6|Q!sF5!$C2,6}!sF0!tc%~Q72Q:BQ4[Q78Q7=Q!$>27!$<7'7K!tc6D!tC3!$;>,7MQ!sF5!$:j,7N!sF0!tc$7OQ7TQ:C!tc$!$8j;Q!$8e'7YQ7SQ7ZQ4cQ!$8#-!$7T-!$76-!$6X-!$5o-7cQ7dfGQ7jQ!$/O':;Q!{R$!#Hv$IO2!{Y-I!{W$>fNO9S:E!{\0!$/a97nQ7qO6Q7rQ7sO6Q!$'y,7yQ7~!uk&!#~]'85Q87!s;'!#}A%Q!#}<1Q8:Q4cQ8;Q8@Q8AQ!#z[&!#3=2!#7a,!#7DD!#6Kf!#5Z,8E!#5Z^!u@4<Q:=Q:>Q!#4w$!%80$!#X/&f5O2S:F!#5-XQ!x52?Q8IQ!#y57!#vl,!{x4!{52!#vP49r!#^m,r!#am$:!$\_1Q:D!{f0!#v/3Q!#v&$8[Q8_Q:GQ8`!xu$!#ta68b!$=V,!sF&!#tE-8d!$=v-:H!|,,!s2%2hQ!#sw0!st-1!#sw1h!sC$Q3mQ8iO1S:I!#R`%3mQ2|!%e>$2hQ8j!sj&!#:[$JQ:I!s@'l!s@-g03;F!#s]C!%L}%!y4'J!x:$<!s+$;f0Q8mQ1Og03;gfI!$<pa!#@C98sO6!{tC!$?p,!$@o\2s!$'u,7!|`KS:K!uh&8v!#>p'Q7i!%%H+2O2S:LQ28!%B-$!$'y<S:M!$@n%!#p[$4!|=02O!#pO&8xQ!#p6-8zQ8|O6Q8}Q!#m@27tQ8HQ!$;`-8^!#hh+:NQ9s!#hk&r!#hk1:N!#hk+s!#mE2!#`\$:DO2!#`=89CQ9DO6Q9EQ!#_I69GQ9IO6Q9JQ!#]I89LQ9MO6Q9NQ!#\UH9|Q:5!|h'YfE!#JV$:!#ZH$!#eC%E!};,!#\^%fDQ:P!$5>$fDO2Q:Of@O6Q9{!#[O$9S!#cY+!t3$}Q:4!t3&4iQ4hQ4jQ4MQ!#Yg$KQ:0Q:3!tS0eO2S:Q!tS-Q1g!tT,R!~i-!%Uu$V!#Tq$:SQ:Qf>O6Q9~!tY,e!tY-:2!#_=,F!t//9x!t/,T!sH&9_Q:T!t/&9_O2!#Ri&:1Q6N!t+&pQ4F!#`z24FO!$g`&!#S#&!s$%Q1WQ9y!#Pj/1!w9&UfF!#QG11!$:'$:!$9Y'E!#X7$!sI1!#Qj':W!sA3pO2S:X!#Qj%DO2S:YO3Q2LfG!$J\$O2O2!%HE;3!#FL4!#Th%!$`g2O!%Fn,If!%i&%!vi$T!%H<'!ta$3!ua&ZfH!u>24!ua&[Q8=!sA5!uY,\!sA3!uY$]!uY&G!v>$2LfJ!#J~$O!$M8%!sW&a!vf'I!vf45!t3/^!sA3!t3$_!t3&H!t3'Kf5!vaB7!va=L!va=M!va?7!vG&`!uB'K!uB48!uB/a!sA-!%uh%!sY&2LfNf8!vC4Yf9!sf/b!sA3!v&$c!sp&L!sp'Of9!v$@;!v$=P!v$=Q!v$?;!tu/d!tu0<!tu&e!tu&O!tu'Rf<!ue4=!sS&f!sS&P!sS'Sf=!uH>?!uH=T!uH=U!uH%S:g!uK9?!#y#$!tX%R!tX'Vf@O2g03=Pg03?<S:hQ26!%al%!$@f,:ifUO2S:jO1S:kfAfVfUfTfSf=f9f5f1!#J[&KQ!#;v'WfDfL!#;v0g03?\!t`$FQ15Q:kO1S:lQ:jO!$6f%g03@GS:mQ1OQ:jO2S:n!sD%!%gu7!#A<&!s9&2}Q:lQ:nQ!%g%M31Q:k!sZ'F!s],:h!sW05!s:$m!%AB%!s<%g03@dQ:jQ:j!#=F%!u$%oO<O<!s>&:oO<Q!%jh=UO!%<A%:pO!%jh,:pO3S:q!ulK!s~+~Q33Q:pQ:p!t`'pO2O<fHO4Q:qQ4lQ4mg03AQQ1OQ26Q:ifWO2S:r!xq$B3S:s!yf$8!tS$!#?d+!wW&rO2S:tQ:rO3!{O&0Q:rQ1O!sO,tQ1O!$Q0%!s[%!t4%X!|%%FQ!%j;+YO2S:u!%i5-:u!%M71!sP&[!vC&!#C'0Q4oQ4pQ4qQ4rQ4tQ4uQ39Q!&/r%!sj&1M!sx/1N!sh239!&$W%^O2S:v!tZ0v!s`0!&%$&`!tY8p-!%j_0!#b82!s;%}O2S:w!$:~/8pQ!%ip$MO3S:x!#b\&!#bx5!s/%K!sP$!sM4:x!#c<1!sJ$!#c=6UO4S:y!#IkAg03BM!#adO!$;'85O6S:z!#cgG!%g6$!s+%`Q8CO3Q3XO3S:{!$<p&:|O7!%MMW:{Q4{Q2!%gF'!t]F!sS+!%idG!#fUVX!$?E/!#MbD!#e}ZX!$RN0!uC,:|!#WFWAi2V4__p!#5Y$V!{_3:s!$?`$!~k$f0!#9@$f1!#WR,2O2S:}!#3F-}!#3F,f0!&2i$:~O!%ij'!%Hg$!#O++!#ff&4!#Nv$!sK'!t:&!#Xf1O3!#X_KA!s+$V!#^8'`!%YY+6Q:if`O2O2f`p,1Kf7f8fMfU!%j$&!s+$J!s+$Ki2W!%XQ%!sC%Wi2X!s7&!sN%Xi2Y!s7%7!%j-$Yi2Z!s7&!$Yy$Zi2[3z!%Y[%[i2\3H!s3&\!s+$L!s+$DO4!$Yj2!#U52!~HD!|_X!$YY%aQ2bO3!yv$X!|jIXQ2sg03C1!tz$a!s+$9O2Q1KO3S;0!~H';1O7S;2!#V;B!trI8C!tr3;1O7!$[:X1!&9e+!$p2$Q1A!{9%Q28f2Q!&9<%;3!sP01!%Qh$!zT+3!sU%3!sU&!zR;f0fVfW!z+$I!#Vs1=!#Dg;BQ:GQ1Ve!#Dk9W!#Dk6!#DN'0Q4^O2Q2J!#DG$B!#GG/0!#F,=C!#F,<X!#F,<Cf0O2S;4O2S;5!t4'!t2<D!t2=Y!s>1S;6!t5/Z!#G<%;7!#G<0!%ri5!t0<Z!u<43q!#4o$!sg/F!sg;1f[!w?=:V!%m+$;8Q2LfF!$vy%!u};H!#nK4;9!tv+]!sA3:!v$/^!v$';!v$0!t,%!sl+3!sl3!t{0[!t{&<!#T>$4!#L`1a!sE&=!#S/$5!u@>L!w5=a!u=3>!u=/b!u='?!#LU5:`!tP&@!#RL$8O2Q!%vy:O!tP=d!tP3A!tP/e!#PI0f9!$&%+!sg%N!t$;9fc!v{=!#Rb$`!}9&S;BQ2Lfdf9O2S;CO2f5Q4KQ;BQ;Cf1g03CTS;DfdfNf9f=f0O5!$/S&]2K!th%]i2^3A1!#JO$^!#g{$!#gy'10121!#gy,Fi2_3RUN!s3$_!sS'1!sS:!up&!sy'1!sL,12;000i2`1epB212`i2a2KC!sW$ai2b3R1!#^I$b!t_Ec3R1!$-/$c!t97!sS1d3R!ua&d!sSEe2R!t#%e!sRC!s+$UQ!#_B$!{3;2!ya=G!x_7!y^%H!#W%2!#8Z,UeO!#:&$Rf0O1i2f1s!vH$12f01021112`1112Pi2g2s!#?/$gi2h3HKj!s3$hi2i2HR!s2$ii2j2Hm!sv$ji2k2Hi!s2$ki2l3Hal!s3$li2m2Hj!s2$mi2n3H16!s3$ni2o3H15!s3$oi2p3H1!&-O$pi2q3H!x>&qi2r3H1!uC%ri2s3H!x'&si2t3H!wc&ti2u2H!s?%ui2v4Hret!s4$v!s+$!s@%!sl%!t#%4!&Hl$!w=$!&HfWQ3Gf@O1O!&He'Q2PQ2QQ2nQ2pQ2uQ2w!#TR/3G!%a2$S;EQ!&@0-1Q15fEO!#FM,!&@A$;F!#TWJ;E!#W,0!%k=%!su'!s>%S;G!t7&O1S;HO1!#WvQ!u5%Q;H!s^'!sa'3G!sa&;Gg03EBS;IfE!uJ'!$HM%!tF%2O<O<!&@9%!&@-';FQ4kf!uS$!#Rs$5fF!u{$35Q!&?-&!&>{-3i!#Su4!&@#%!sH'8!#Sk1!#UG%FO2S;J!#Xg$;K!#Sr3!v$-!#Su+g03EfS;L!#Sz0~O2S;M!s:%g03FRS;N!s1%G!wF%!t1$O!#T4$8r!#Sb$!#S~'MQ;M!#Ss%!$h37!$7l%Tf!%tL05O2S;Pf3!%7j+O4!#HWC!$hsU2dQ4{!#S<+3_O3S;Q!#Ff&!#QmB!t$E!&=I'S;R!$|lH!t`&]!$|N'O8!tVf!$8u'!sr`!#J1$:8Q8CO3S;SQ2c!#J4,!t$_;Q!sr$d!srJ!#Y;P7O6!$m=05;!#Th$!$,4Vi2w4__x!#7q$!$C|$!&?,4F!#_g&6!#;b$!}Z-!{A%T!~40;T!#5v'f6!#LV,4!#67'26!#T[$!&?X+!sm$Uf6!#mv%f9!#U#$5!#D}$0Q11f5!#Ms$6O!$<_>0!#T|;!$-]$w!#U0$!#U&'FO2Q15fJO1Q;KQ25Q!#3l%!#3|$f1f3f4f6f;O;!#N/,B!s+$C!s+$!#T%%!s+$!$/_$!vL$3jp,1KO2Q!$Jj$!#>:$B!&=14;VQ!$K',!sE5W!wY$!$JG09ufB!#DU-!&`$'Q11fA!#bl%S;X!sJ%!$J;4!&h|'Q26f@!sV+Y!sz/9wQ1r!#Ou3!&h&$w!s>5!&gW&!s>3~O2Q21O3Q;!#uy'!s$'S;Z!uR,!#AR&B!uv1!sG$TQ1WQ;!s2'!#I2:C!v[6[Q;WO3Q;Z!#<7%UQ!$W?43xfBQ!$jR'@!$jR&;\O3S;]!$S{%;\Q1YfB!$_D$;^O2S;_!$jX-B!#r4$;`Q;_O2S;a!$VT';a!s9&b!$Wm';b!sY&vO2S;cO2S;dO!$T,$V!s@&lO2S;eQ3EO2S;fO!%6e$!sC'`O2S;g!#:G%hO3S;i!#K5+;!$6#&;i!v/6j!wh1Q;i!#{j$;kfAO3S;l!sD4!t;$m!yv-!yF,nO3S;o!sX4eO2S;p!#v$$;q!sE4!uQ$r!z>,?!sv+sO3S;t!sW4!vw$u!zL$S;v!sE4!vc$w!zS$S;x!sE4!ww$y!t\&z!sE4~O2S;{!za$S;|Q2LfBQ;iO2S;}O2S;~O2S<0O2S<1O2S<2O2S<3O2S<4O2S<!$PR+!w<+!%>g%UfB!yo%4SQ;\!%|L4!%1T2;j!$Q4%B!$Q42@f@!$Q4,!$,^$!#|y$@O2S<6!s7$E!%>8/A!#ck$01!%B`'<6O2Q;g!$XX$!%=:/B!%=:0!%=74!&K<$2fBf7O3!sQ5!$R`EO!$R`3!$AzM!#<T?!&4c$!#>JK!%>/,!#d&m;SQ4{Q!&7g'Q3\!#=05!$QnY<7!v~3!&6B$4!#aw$?Q:Ff!&a5&1f3!~q%<8f4O!&TSSS<9f0Q1B!$Hi,Bf2fIfM!#iI/!$QB>!{h%3xfD!#6N+B!#6N&<:O3S<;!$xT9!#7=4<!%}j$5Q<:Q1YfD!~$%<<O2S<=O3S<>!#6|+D!#3'$<?Q<=O2S<@O3S<A!#7#%<@!s<&B!#7#'<B!s\&vO2S<C!#?Y$!#6|&D!#;f$3!$4l%`!s=,!#x8'3!#6X4<!$N>2!v'+C!v',A!v'+EO3S<F!&1u3!#3K/5dQ<F!v%$F!&1M+!s2$O2!s1&!&139!&1$2!w'=F!w''EQ1YfC!$~U&<G!#:{-C!v}&HQ<GO2S<I!#:{'<I!s9&J!vz,J!sY&!vz$K!vz1C!vz,S<L!v}/C!v},S<M!w$6Q4[Q!&0u'<F!&0u1Q!&0p,Q5wQ5yQ5zO=!$Wq;!v/+!$ju'1Y!s2%!vz%44!z-&NO!%j25!vn04E!uV&4F!yK14i!yD=O!$Jg1<:!tj>f0Q!tV%!&'Z3Q!so5<!u[?43f0!soE!z~-<>!sQ5!s}+<>Q6CQ<@O3!%|:1O5Q<DQ4[Q!&'h'!sn4Q!&'c$!&'I$<@Q6GQ6LQ4cQ!&'?-<?!#:|'!&'?'4!&'?'4=!ur3=!sU/Q4<f0!sM1!#;S%@!|N&>!x]%6NfD!$w%5<!$wW8<:!$w@%S<PO3S<Q!sR%!$B12<=!}P$!&&k%<>!$6#$6VfDQ<Q!&&f,6YOB!w81A!&%_3!~t4A!wD$A!&%\+<A!&%\'!s=$!~t4101Q!&%Q2!wj'!&%I&<A!x52Q!&%D,Q6`Q6aQ6bO=!$_\;!y/+!&<w'1YQ5l!%~8'!s=$O2S<R!|cD5q!|c&5r!#34%SO3S<T!#37+F!#Eq$<U!#3:%VO3S<W!|y6X!y<24=!u$>f0Q!tl%!%|:3Q!so57!uq?5kf0!soE!xg-4A!sQ5!xg24!xg$4A!%}S+!s2$!#4a%AQ!%}99!%}-2Q<OQ4[Q!%|~'4A!%|~1Q!%|y,Q75Q76Q77O=!$c`;!ut,!&GD&1Y!s2%!xg&Z!#8]%Y!xgE]!xg'^!xg&Z!#8u-G!#8u-[O3S<\!xa6]!wp25m!tz>f0Q!tf%!%wp3Q!so5o!uk?5Yf0!soE!xa-5q!sQ5!s@+!%ZT5!&$V+<^!$^;+<!%SE%<_!z#4Q4[Q!%UD'!t<4!$f{/<_!$f{25pQ1!%Sv25]!%ww&!%Ss3!v:%!%Si'5\f0!sM7!%wq<5TO2!s'&[!s''!se5!%wn?5Pf0O2S<`O2Q!s'$!sp?!%wk?5P!$TQ$<aO2Q<a!%wk,!so,g03GdfD!#MJ4F!#MJ%Ff;O!#MJ5!#IA%!$^xT5;!#Jw/!%w/N0Q5>f1O2S<bQ!$u:$!$,?7!$H6%Ff6!u/8<7Q!#JE4Ff6fMfQ!#JE14Q5of<O6Q5hf;O6Q5jf=!%98%q!#\5$6VfF!#<O55p!#<f75m!%5m75k!sT9i!s=9a!%tc0<cO3S<d!%>_&!tn+!#>V&FQ<d!tb%!%:}3p!#=v'!%nd1;!%N0$<e!}x&!}a$O3S<!&=?&<^O!$_i0<!&=?+<!&=?0!%N015qQ<!#IQ;5qQ81Q<SO!%t7:8Q!%,y$S<g!#3N+h!#3N,h!#3N%i!#3N80!#3N+!tT1g03IQQ81!%al%4_!tI0!%Nz+S<j!t<&4_Q<j!%G-$<SQ<ig03KDQ4cg03M7!#D-+5!#32&!%t@6!ss$!$J6%<Z!#Cj2!&Wa&q!%sb'!x:$!%sb:<f!w|&k!w|'h!w|&l!w|'h!w|3k!w|,l!w|1!#CX1TQ<l!w|;<TQ4^Q<V!w|6SQ!wo/m!wo-m!wo&n!woA!tG4g03NjQ4^Q!&u|$4_!'>R%!&ut%A!wX&VQ<ng03P]!wX%RP!#H`,U!wX>!ss$!wX'[!wX3V!#Ev%T!%s_'!~\41lQ<SO4Q<!uT$o!%sb+!wt3l!wt&p!wt'm!wt&q!wt'm!wt3p!wt,q!wt@WQ<q!wt8<!&LK&2!%oJ,2!%oJ$S<r!wR7g03TC!wT'!t#3g03U!%P:'}!%P5,}!%pE%1Q!%k,28Q!%ja,<s!%ja+<s!x&&rg03W!%Pb$3Y!%Pb,F!#cq$<!&61+g03[FS<u!#=o$<\!%T%$!#;o5<S!sZ+Q<u!#Bd%~!#;T3!sT&21!sT/f0!'U/&1!wD&5^!#YS&!t;89x!t;021!sf2!tC$!se;FQ2!#^l$!uV&\gS<vf!%iJ$K!tW3:Y!sp-!sr/Q!sr%fC!sq+Q<v!t$$!sm0f0!sd&S<w!sg8Q11fC!#FC%x!sr2!vZ1Q!#=<&?!sJ+!#vf$!%mE$28!%m#%<y!#v_%28!sF&!sU+!&n`$!%mE,<zQ<y!sF,3!'LN'!sF%g03]D!%mBQ<zpB!%mB/20Q11fD!uZ$!#g55!&vh3!&vS&!$%R'!%:Q&!'@o,!$%Z0S<{!&vuf!'@b'9O!vf$|!$K/'!#gc'S<}!#gDv!tO&^Q!$#O$<|O3!$LS+!'#E':zO7S<~!$&0I!$LU$0O2S=0!'>r,!&$/&!#\s$S=1!$&Q-!$TBQ!#hE00Q5A!z?$=!'_s'1Q3!#t0$f!#}o$2S=3Q28!y%&!#`q%=!#hV4!$S,7f!{8$FQ2;O2fG!#EX%7f9!$xJ%!#E%&!${^&!}>/<xO2O2g03]dS=5Q<x!zFA!yeE!xuE!wnLdQ4{Q!wMm=2Q=3!$&g%!vxQE!vx%F!vx$Ef6f8O6S=6!#IW4!t>&!',Sk4}!|+B_Q2sQ!$TV+=7O7S=8!v~I=1!sc0!',`H!vp'?f1!&Bo$!$Sh%=9Q28!&B|$3EO2!'3u2=!vm+!{c%!$+S%fEO2fEf8O3S=:!zj1O6!%&4&xO2S=;Q=5fC!z[~!z[54|!z1WS=<!z46:L!z+GS==Q!ymp!xy-=!xOJS=>!t=&!xA$f1!x9:S=?Q!wz<21O2Q=5Q20Q!'^qg!~g$!zg'!u<;!$5z&0O!'^l1!tRg!#8x$;!tRD!#7i$2;!tR3!v;%!#Bu6=;!#Bn0eQ5rf>O6Q<tf:!s[/<t!#NU$!sK%1YQ<W!#N[%N!#J%5`Q<VO4Q<oO3S=@!#J9$!#k'3!#i_$!#k'&W!$35$6VfFQ=@Q1~!#J\57tQ<q!%5@/<s!%5@+=AQ2H!#Ja%2!&:c2=A!#Ja'2HO!%5@7<XO2!$lQ$!%jn%n!#X9,<c!#Vf1n!#Vf-c!#X3$!#Vf3m!uY+!%n>44!#o$+EQ9RQ3zQ4!%mE347!vC/4>!#kU$!sY'4:Q4!#n{34!#n{+!%m<6<;!$7V$!#o4$P!%m9&!wL&;!#pd,<P!#pA$!x#4:!t/+!%7YC;lQ<!%7Y,B!$3w$=B!#JF%1Vf0f!%Ob'S=C!sQ%fAQ=C!#Q1$fAO2Q=Bf=O6Q;kQ6VfB!z+6;h!%l&5lQ;f!#\77;d!s=9b!#];7;a!sT9_!s=9\!&+O6=D!%9[0;oQ<!%9[&;h!v'-Q;!#mv'S=E!#O&&!$2F+!#Tf$1AO2S=F!sS-!sr'nQ=E!#Tb%;n!&N7$<!'gW$S=Gg03_E!$3D$Q1AO3S=HO6!$2x&;mQ6NfBQ=D!vo%!xd3;h!xd+4KQ;qQ<3!xF0eO2S=IQ!%;61:SQ=If;O6Q;p!x'%=D!%;'0;tQ<2!u5'!'Mq/;Y!uT2!%-$$?O2S=J!v02!#F0$K!sZ3Ff!$ku$!sO$<w!sE,Q!vC's!~u+=JO2Q=5f?!#d]%=<Q==!#Ba$A!#6R$Bp,1KfAf2f4O!#;o5Q=>Q=?!#?L'!'ko%f!s&$f4O!#ei/!#78&!u6$Q=J!u7&LQ;sO3eQ;ef:O6Q;r!wZ,lQ;f!wZ4f!wZ0vQ<1!vh'`!vh/1r!yk,M!vk'rQ=M!u|&1rO2Q;`f9O6Q;u!wn,p!wn/xQ<0!t+'c!t+0w!t+,N!t+'wQ=N!t+'wO2Q;cf8O6Q;w!t+,v!t+/zQ;~!t+'^!y\6;!$Lh$;y!sf,{!sf/|Q;}!zN0~O2S=O!tv/21!tv,!%z&&21Q=!%DK%!#>v%Of6O6Q;{!t6,!#:$'!ta+1VQ2LfCQ!$0b?f0O2S=Q!$0Z'<HQ=QO2S=R!$0P'=R!s9&S!$0P'=SQ!$0F+!$04&<M!%vm<!tTB!#oo$=TO3S=U!%vm'=TO2S=!%xF+=V!s9&!%xF+=W!tWJw!tW;!t>'!z%$!t+$X!t?,X!s9&YO3S=!#w&&=!#w&&!tAA!~\%!tA1!sj-!%vc%S=[Q1lQ=K!sn<!#6V$!sn-!sX%4!#3p&@!$8X'S=\Q1`Q=F!sj4;n!sj/!sM$f0!sL-9`f!$6z3!$Jw/!we$]O3S=^!vM-]O2S=_O3S=`!vP'_!s<&aO3S=b!ud'a!%wt$=cO3S=d!ug$!vW&;n!tK%!s<'!s4&!s`$=c!s4&!t+$=a!s4&!tP$=_!s4%!tt%=]!s4$!$M<$;\Q9ifBO1!%w:-!%wI1n!%w>%`!%wN,=GQ!#9a/!#54%!~q&!#3~%!~?$!%KF-!%KN-;Z!$I3+:UfCO!$v00!$Kg+B!$Jo%!sG%!%K,4!$R\/A!sS0!st&X!$RY41!$RY91!$RY91!$RY,2LfD!%L0+!s$'!%L8=!$;B33uO3Q!'kW'!$u4/Z!%xx0:[!v$-E!v$1!%KT3!v$0D!v$7]!v$54!v$:4!v$:4!v$1Gf!$U_3!sU-a!u4-F!u41!%LU3!u40E!u47_!u455!u4:5!u4:5!u41H!%M[&O!x4C7Q!+;t;!'%&1!t@%!$r^$Jf!%Ja:!%MY'Q11fH!v91!%ML-Yf8!v92!sS11s!sS3!v-88!v-:8!v-1K!%NQ&O!x:-!%ND4!t^0I!wq7c!wq,x!sd3!tW89!tW1L!%O8$!w]D;!w]=M!w]=N!w]6!%O'4!u\0L!u\7e!zO5<!wG:<!un:<!un1O!%P1$!wE/!sQ+=!ta2M!ta7f!ta5=!ta:=!ta:=!ta1Pf=!wOF?!wO=Q!wO=R!wO%S=e!|16!%QG$!ui0O!ui61Yf@!%Qn%r!s>5!up8@!up:@!up1Sf@!wQ:A!t?:A!t?:A!t?:A!t?1TfA!w/>;[!vq+U!vq=V!#3y;<H!u#2<C!tx2<<!tq5D!tq1WfD!v054!so346!so5E!so1XfE!yiBG!yi5;6O3Q!%7N2!t/$5[!tQ26!tQ6H!tQ1[fH!u@36k!s\5I!s\1\fI!u,@K!u,6:O3Q!%6S1!t,%8L!t>5L!t>1_fL!z>4M!sI1`fM!t_>O!t_6>O3Q!%5u71YfO!t'1cfPO2fefQfcQ11fb!#Vz%fQ26fa!#Ro$`fMfIfEfA!%[20!#i/+!$;b_!#oJQ|Q8t!$as-!#xtU!#gH$57!#et&5;!#s6Q!#s0,<bQ1?Q51f!%L?+1OQ5AO2Q5BO!#s<@!#oG$fd!$?f$p,1KfdfTfY!&L90!#Xf$Q11!%W$%bO2S=!$mf%=h!#X|&FQ1G!#\W%Q1!$Ut&Q!&ly&!%Wd$GQ!s^+!$X;$!s'&FQ:~!sV&!t:&O!s}/Q5>!s~432Q=ifVO6!s|$h!sF$g03`e!t1%Q1A!#Y#$1Q1LQ=f!sC$aL!u5$!sB'!+RN+!uH$jQ1AQ2mO!$yj&=j!$yd'Q25!s5$A!|7%G!s3,O3Q!+MO+cO2S=k!sV$t!}&&!%,m&!s=$O2S=lO2Q28Q=l!st'!tT+Q11fd!s<&S=m!t\3m!t\1m!t\/m!t\6Q11fe!su+n!td9!++O%=o!td&o!td+!%4;0jO1O1S=p!%^Q,f!x+&S=qO!%4N0j!%4N/=qO3S=r!%4NJ=p!s?/!%46$!tL&sO!%46UjO1Q=s!%46=Q;Ifj!u,'!%41'j!%41'=qQ=!$8u&=qO2O<fYO4Q=rQ4kfk!%49-k!%49&!v@&hO2S=t!zx&!#}]$tO!%b=7jO!%b=7!+M?'Q11fi!x:+!%c8/=u!%4o7Q11fk!y9+!t%65!sO-!{3'S=!%b_/=v!t|8Q11fl!t%?!+OE'kO2S=w!sy0w!%6m8mO2S=x!yf&yO2S=z!#4g/-!%6s6!x9&?Q2VQ!%6t141O2S={!%cp2:wO3!$sp,K!%c,%!%6m-!sX2={O3Q3L!%cx'O!%dI4!t?%!s@$!s7$;N!s+$O!s@'!#]6$!sB&!t/'!%e\'8q!sW-M!#lq-!%e#3!%8C2!s+%Sf2!%8C%6O2O4!$6'';Pf3!s?&7O2!%8O~!%8O']!%d`$=|!$v_I!%7zQ!$7<$iO2S=}O!%8,L!uMg!$60$X!+0\$=~O3S>0!u[x!$xf'!%:Wc8DQ2c!${3L!%8aP9O6!$|YA8!+SxmQ>0Q2c!wL'!+S@'`O3Q58O3!uXx:!uXC=}!uXo=|!uX6:8O3Q=}!uXL!t0A~!%AO/!sr+!''z$!s$/!%#cWwi2x4__x!%No$xi2y4__x7!s4$!&[A$A!s+$V!#7r>!#9`%6!$EU$!%>4-7!#9[1!sP+4Q<8!sQ19!sQ3EQ1FQ8Ff!%_{$f:Q28f9!#:_'!%>^&7Q!%>|$!s=&1Q;Uf:!#U`%f=Q28f:!sZ49f8O!%?:,:O2f;!sY%0Q11!t3&f!'fc'f8!'TK$!#H`/!s+G!%&f<!%?E$x!s+$y!#IJ$!s+$Vf0Q=z!#>T6!#DZ&S>!'VW%>2O2Q>2Q=yQ25Q!#<t%!#=+$Q25Q!sM&Q15fqO1f1f3f6f7f8f9f:f]OA!#JH$i2z!+Y0$!#zR$zi2{!s6%!$/Y${i2|!s6%!#Jx$|i2}!s6%!yx%}!s+$!%@i%i2~2H!+Yx$~!s+$u!s+$!%@{&!%n0c!%lGh!#8j$_Q3eO!$Hq,!s<%!#8w%>!}o+!#54@3!$@#0!%m2Y!%lc2!#Oj$!x&$26!%1c&>4!#I`$>4!%lkDc!#P#$fV!%lk1A!#U`;R!#U`5AO3Q!#_e'!%l2>S!#`p<e!#\}<S!#\}/!%l+<T!t+=f!t+=g!#^'6!t&4U!t&=g!t&4:gO!%k~3V!sg;1fh!tk7!%kp$V!%kpAX!$uA4>!th,j!ul=k!ul6!t#%!sf+3!sf9!%k\$Y!%k\+!%kN$Z!%kN?\!v]=n!ts=o!ts6!%k:$]!%k:?_!t<=q!t<=r!t<1!%k74^!s};9fp!vH8BQ2Lfqf9O2S>6!%jz,>6f1Q;Dfqf^!%ju0!tH$]!s+$!%jhC!s+$!%jac!~N$`!sL$ai303R!%ee$30!t#Ci313R!%f,$31!%j%C323R!%fM$32!%j&Gb!syE33R!%g-$33!t{+!sy?c!tGHd!sLH!%l?M;Z!%l?=!#}m4pO!%xF$!sg$!%kt6212!,+R$!%j|$!%ji$k!s+$!%k%$!%kH$!+OE$o!s+$p!s+$q!s+$!&xt$s!s+$!%j0$u!s+$!%j6;i342IHpB013!z^%5f0!zh&5i354HKE!sP$35i364HKE!wZ%6!z~Ci374HKE!t@$37!sT?2!sT$83HKLpB2138o").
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
      msteps (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs (0x219d4 : word) mem rom) (mkst regs' ret mem rom)
      /\ getr regs' 10 = at_ s K /\ keeps_cs regs regs'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U9Memchr ()) [] "#'E#p%1p%2p%3p%4p%5p%6p%7p%8p'2g00<jg0057S10g00=VS11g005US12g002oS13O1O1S14O1S15g004TS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g00:ES1?Q1?g00>;f2O1g009kS1@!sE%?ZS1Af4g00A:S1BQ!tO$2QS1C!t:$g00A]S1Dg01IfS1EQ15Q!sA&O2dO3O2f3O3Q!st$Q1Af5Q!sj$!sJ$2Q!uI%FO1S1GQ1DQ!sf&G!sa$S1HO2g00B9S1Ip,1sf3O2!sr/6!sr-1!sr&JO1S1K!sr-K!sr&L!sr$CUS1MQ1<g00;mS1NO2S1O!sz/7!tn12!t$$!vr&PO1S1QO1S1R!t/-R!t/&SO2Q!t&$f4!tu18!sy11!sy/TO1S1UO1S1V!sy-V!sy&W!sy'!vq,S1XO3g007hS1Yg001XS1ZQ1Nf7O2Q1Zf7p,1KO2O2!tN$?g00:cS1[g0024S1\g00;CS1]Q1<p,1sO2S1^f8O2!t/$!yE$_O2Q1NO3Q1YQ1ZQ!sY$G^S1`p,1Kf9O2Q1_O2f8!vm$H;S1af8g00HW!uV'!uP&b!s6$!z1$cO2S1dO2!sY$00!s}%p,1K!uM/eg003TS1fg0044Q!{F&!ta$gO1S1hp,3bufO2S1iO1S1j!st$6:!tv$!ty%eg008CS1k!v%$Q1k!t5+_O2O2O2S1l!sR'kQ1jO2S1m!vF%Q1[Q1\Q1^Q!sd%!u|'S1nO2S1oO2!s_$lQ1og00I4S1pQ1>!s%$Yg00INS1qg00K0g00Kig00N5p,4RCa1!|1$OU!s4/Q4!s4+O4S1rg00RSS1sg00T3S1tf@!yH$<!zC1!s+/1!s2'!s5+!~D$u!wA%vO1!s$%S1w!s,%x!s8'O1Q1DO3S1yp,3memp,3romO5Q1sQ1tf0f?!s>1!xv&!{1'0!{1'G!sm&zO2S1{Q!}V%!z9%S1|O3S1}g00URS1~f@f0!wE%i205regs'pB0120O2f0!vq%!t2$mQ1nQ!vu-Q1qQ1r!tg&DQ!u$<C!u$8}Q1~fD!tH'!t?/mQ1ng00X:fDf;f<O3!zN%fD!xd&kO2g03ao!wj&!t++HroO3Q1pg00\0S20Q1hO1S21Q21!vB%g01KkS22Q21O1S23g03cZS24Q1r!sk%!~&-!#7X-!x82!s/%:!wx,O1S25!s516O2S27g010kS28Q!s%7g00W[S29!sW%:O1S2;O1S2<!sl,=O4S2>g01inS2?Q21f0O2S2@!#4k%?g03e9S2Af0O1Q1]!u2$!#6;%D;O2S2BO2S2CO3O2S2Di212bs!w0$1S2EO2Q1pQ21Q2E!xD<J!xD=I!xD=J!xD621Q2D!zi&23Q2>Q!uG%1O2S2F!uG'Q2Af1O1Q2C!x8$!tc9N!tc=M!tc=N!z%7!tZ1!vE$G!tZ/4!tZ&g03f6!z-;Q!yy-!sv$!ygD2Q!yF3HO2S2IQ!x`%JQ!xQ,Q!xL8E^O2S2KO2S2L!xL%M!xF'N!xF,N!va<S!va=R!va=S!va%S2O!xI4M!uu-JQ!x?6L!x?>W!t\=V!t\=W!x?=JQ!x56LO3g017LfW!#5]$g017lS2P!sM%!s<&3S2Qg018LS2RQ2QO1O2Q!sI+X!sI'SQ2RQ2SO1!uI<\!uI4S2T!uL+[!uL=\!uL91?fY!tL'Ug039\S2VQ1rQ2T!tL$!t#%!#:43!#4e1!s5+!#9w+2WO1S2X!zL1Y!#93$2Z!u93[i221r!ti$2!ul'!#9q3!#>q$!si&\O2f\O3S2]!uZ'!sY7K!sT&^O2Q1OO3S2_Q1~f]!#5F$`!#>[%2a!tH-!vi&\!tq1i232r!vZ%3S2b!tr'}Q2`O!s=+cg018eS2d!x&9]!x&6eQ2[O3Q2aO2i242r1!sr$4g019?S2fQ2ff\!#Fk0PO1S2gO1S2h!uS&ig01D1S2jg01ETS2kfZ!w5%lO3S2mQ2iQ1A!sm,R!s]&nO2S2oO3S2pg01G<S2q!t}&!yh'Q2pQ!wr5rO!#>Y/!sK$\O2S2sf[O3S2t!sD31zO2S2uQ1|O3S2v!sc4^O2S2w!wf&x!zk$Q2pO2S2yO2S2!sd${!|f$GWS2|!tp/!uL&!zY21Q1xO1S2}!z8,~!#H3&<Q2~!#H3$30!uP231Q2rg00dGS32Q22Q1=O1S33g0149S34!s6$O2S35g03gaS36Q1tQ1r!}K4g03iJQ1W!w8'N!#IX,N!tK&!#K5$0Q!x9$38!u71U!u/+39!sb&38Q39!sb$Q30g03k=Q32g00daS3:g01Q]S3;O2S3<g03m0g01T0S3=!w,$O!s+$@Q3:g02A7S3>Q1Af]!tm'V!y#%3?O2f0O2Q3;O3i251b!zJ$5Q!sl&X!sl+Q3>f0Q1O!sR&!sM%S3@!sP$?!}_,?!tC+]8S3!}M$!#9d$OO2S3B!t9+61z!sj$6S3C!sj'N!se+Q3A!sy'!tm+!sU%!sI$?!yf&!sO$f!#@X$3D!sL$Q2R!#5:%2f1O3S3EO1S3FpB1000!sC,1f0O3S3GO1!sn,2f!xX$H!t<&1000S3IQ3F!sI,3f2O2S3J!sI-g03;F!tR%f0n20010!s#$12!s-%0i271y!u3$7i281x!s1$8S3K!uA&3IpB1127!s+$8S3Lf0!vm,NQ1Dg00ZHS3Mg00ZdS3Ng00[DS3OO1Q20Q3OO1g00\PS3PQ1?!s3%nS3Q!s3']LS3Rg00^0S3S!s;'^[S3Tg00_:S3UQ3Ug00_ZS3Vg00`:S3WQ!sQ&Q3TQ!sG$Q!sB%^S3X!#Px$aIS3Y!xi-O2S3Zg00alS3[Q!sA&NO2S3\O4g00bSS3]O7O6g00c3!t-,VO2S3^g00cUf0f2Q32!yU$0eAS3_O2S3`!yh'0eaf0f2O2Q3_O3dg00fM!t4%f1O3O4S3ai294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;!x{%!w4-O3g00flS3b!xK%f0i2<7__arith!sZ$<i2=7liafas!sk%=O3i2>1H!s3$>Q3Bg03]dS3c!~b&3MQ3NQ!wt/Q!wo&Q!wj&Q!w59Q!w0$Q3\g01V?S3dQ3\O4Q3]O7Q3^Q3a!u[%!uO%!uF'Z!tD$NO2f0!t}%!tr%!tWk0hMS3eg03C!~I$!xT&bO2Q1<O3S3f!toDa!to$dO2S3g!tr1O3S3hO6!#36&XO2Q3c!#>@,!u7fQ3dQ3Z!vcJ!{='!vhvZQ3eQ!vKI!uu'd!tW3O3O6!#7A'Q1X!#7B+e!#>9$3?O2S3ifS!sN/3i!sN4!#:O,O3S3jO2g03ncS3kf\O1O6g01VfS3lQ16!#J\$6f1O!#Ki&16f2O1!#6M$!|\']!#5}$!s/%1O2O3S3m!#7#%!sI+2f1!sI%2f0!#_$'6f3O1!#7_$!#6~&nQ3!#ZT$6f4O1!t$$!#6w'1WDf2!tJ%!#6y:?2b!#C1$?i2@2b!#BI$@i2A1n!s1$AS3oQ!uR43npB112?!s+$@!s+$AS3pf0Q1<g01JIS3qQ1y!wd$7O1S3rO2S3s!#?~%2~!vi&tQ32Q1?Q2~!#`0&!{C&3s!ur$!s1$tO2O3dO4!xD$>O@S3uQ!#A#$!#@|&3t!#@C2v!#C2%3:Q1>g01I9S3w!x4$!x:$2h!#?c+2h!#?c%xQ3jO3S3yf\!#E8$3xQ2lO3n!vT'!vS$Q3qQ3tQ!uG%z!tF3{Q2rQ35g02O2S3|!tj$g040GS3}Q3xQ1H!#@p%1QO1S3~!#A=+!s2$!tX%40fZfZg042:S41Q3<g043mS42!#?[&!#f}$ZO2S43!#?f%1=f0!s?'[O2S44!#?i'45!w+$=Q43O2!{8&zO2S46fVO6S47g01TNQ1iO1!~8'!#b+$kCS48!#a>$!#]b%49!#[\%!sM$49!s1+1_O2S4:!s4%g00GAS4;Q!sU&O2!zN%!zT+U3Q1bQ1cO2!#5E&b!sp,cO2Q3g!sX/!s@'bO2S4<Q3Mg01U[!si%!{p%!{1%B2H!#Kz$BQ!sM$!s^'d!tO-12BQ1Di2C7__sat65!yl$Ci2D!s7&6!s7$Di2E!s7&7!s7$Ei2F4cstr!s4$FS4=!t/$?!#5>2g012TS4>Q1?f1O2S4?!#5HGg016FS4!#\U$13VS4A!{s$3O2S4BQ3\O3Q3[Q4B!#5hAi2G4__x!}|%G!si$!|d%\f0!#;<%!~|$12Gf0f\O1!#6/$i2H;!#=I%_de!#>I$HS4CQ!u]$p-0!u`6Q!uQ,g0132S4D!#AJ814[S4E!ur9!#:+D!ui+S4Fg015?S4G!s[7f3O6S4HO7Q34Q3UO1Q4FO8!vF;!v>%i2I4__p!vL%I!u]&1!#j0$Nf0O!#7%%!s4$!x;$I!y^-G!s+$If0Q1Zf\!|/%f\fTO3!#9{,HS4JQ!yB+1!#s_%leS4KQ3Og00mES4Lg00n1S4M!xl%0BS4NQ1?Q2:O2S4OQ!s?$Q!s:&8Q29O1O2!s6'9O2S4PO3O3g011JS4QO2!wq'O3S4R!zX/6S4S!sr$!z^$2O2S4Tf1Q!s;&!sA-!z6$Uf3!#=M&O4!s2/O4!{;+!xc9!xGA!{M$Q4B!#AT&_O2S4VO3!x]$!{^%1!#9,$4WO2S4X!xp+Y!xK,!tFWX!t0-!#qQ%2S4!#@}&S4[!t,+!u6JZ!u'&!si,\O8!z4EJ4__x!#<d$Ji2K4__x!#7S$!#L`&1?!#kL%0!#se$2!zE$!#>t&!s@$2!#B^,3!#6`0!z]-J!s+$Kf0!#rA$f\fGfIO5!z`/O?Q3oQ!#=R%!#px5!#V/,4]!#=N$4^Q3z!#=Q%4]!#=Q14^!#=Q+z!#=Q/S4_!#:I$!t4&!su$!#V~%4]!#Tu%zO3S4`g01WhS4aQ1=Q4^!sY$!#[z+Q2ff^Q2iQ2jQ2!#Bb$1S4bO3S4cf!#Wf24d!s[+Q4c!#[=%^Q2nO2S4eO3S4f!#Zm3!#<%&!#?M-Q2ff]!tC,[!tC%gO3S4hQ4^!tD3i!s\&4h!#Z&92Q!#a>$S4j!v~,k!v/-k!#>K%l!#f'6!uD$h!uD&]!uD&mO3S4n!#]344oQ35g045`!#Z9$Q!u$4g047IS4pQ3xQ1LQ1BQ!#Ys/1Q4W!ts,q!#Ys+4q!ts&rQ4lg049<S4s!#@?$:oS4t!#@?%4g!#Xt2A!wR$^O2O2S4uQ3_!w9+!#@q%!uL$^O2S4v!sb/Q4bf0O2S4w!sZ-S4x!s]'OQ!s2%!#Xo%]Q1g!wt'2!#Ss$4yQ3:!sv%f0!tG/1!#Y,1D!sC$Q3E!#?k%3G!s@'H!s]&1000S4zQ3E!s@'J!s@-g02]U!#XE@L1m!tK$L!#H8$!tQ&4z!}k$L!#G|$!#[f%g!{P'2S4{Q1NQ4a!}%'gQ2kp,1K!uZ%?!}C-!s[$]!#Na$!#[e&g02^5S4|Q1h!sM+O1S4}Q4}!t2&!sv+!~A$hQ1?!uy&4}O2Q4|!s^$hQ2k!sV$p,1K!~j&1h!sO&2kO2!#>z/1?Q4KQ3OQ4L!#:m$g00nZ!s-%oC!s-&dS4~!#5%%Q4OO3Q4PO3S50Q!#:r15!#?j,!#:R$Tf!#Po'O4S52!#:=`BQ3[!#7z,53!#9lB!#@l9!#@794O6!tOE!#9K-54!#@d,53!#9XD!#9P$!#@d$S55!wJ,!#`i$0f!vd$6Q1Yf3Q1Zf1f2O2S57!#7p&f2f3!{,'!#9I9IS58f!#Hh%f^O2S59p,1Kf^f4fV!#9W18O8Q1Ng02^RO6!#AU%>!~'$g!#c|$5:g02`:!#6V+5;O6Q4vfVO6Q1AQ4h!~j%5<g01jPS5=f]Q4Kg01hnQ16Q15O1S5>Q1=O2S5?g01iNS5@Q!s9$Q2iQ4gO4Q3NQ5?O1S5AO3S5BQ2^Q35O4S5C!t4,iO2S5Dg01gCS5Ef]Q5B!sf%Q3<Q32Q33Q2?!#5%$O2O2O6S5FO6!#</,g02DCQ4^g02EcS5GQ38!#6M%4qQ1DO3O!w1$H!#;I&k!#<@$5I!#<=&k!#<=15H!#<='5I!#Rh1!#:>/4hQ5I!#8z=3xQ4mO3!#=x5!#9x,5J!#9x+5J!#8'$5K!s|2!#9F%2FKS5L!#9I+!tL1g04<bQ3xQ1SQ40Q4mQ5Kg04>U!#8m$@H!vp$!#8m$m!#Q{'Q3qf0Q5GQ3~!vU$!#S#%!vU%Q4e!#8u1!s`-f0!sE0!#RO$mO2Q3q!sM$NO2g02MNQ4mO1!x_,nO2Q!ye$5BQ2n!y#$!x>0Q3qQ5I!#UE$5M!v[&!vD$O3S5N!w|&5J!w|3M!w|,N!w|1B!w|1nQ5N!w|84n!#X|&Y!#q],Y!wZ&O!wZ7Q!#q3&!s}5g04B;Q1SQ!#pr$!#=u+Q!xf%P!#=k+5P!#Bi$5Og04Cn!wv%Ea!w93!#=b-fQ3j!wh$!#o`+!#=_-3jO2S5Q!#=_0e!#nv05S5R!#=\+!s2,MQ1<fZO2S5SQ!#p[&fZQ!#oz9f[!#ot23KQ3Lf0f[Q1N!#:121?Q!#M6+!#9B%!#9=%!#M++Tf3Q4UO4O4S5T!#9O`!#=x$TO2S5UQ3[!s7'4O2S5V!#8<'W!#9eY!#KzDg015cS5!s7$5VQ5UO3Q!#N7'!#VY'!#:U95O6O7S5!#NA+3R!#<JZ!#km'S5ZO6!#:nOK!#:t$!x203E!#Tc&\Q1`f2f3O!$B5%1O2f!v|$[!#:w&!$Bk$!#n|&!#ML@!#U7+af]!#kY$5\f^p,1Kf]f4fTO6!#;-/!#:x'BQ!#kn,5SO2S5]Q3cfZ!z?A!yuE!y2E!wf-4F!vxg5[!#={%2O2S5^!vPM\!vP&_f]!vP$\f3fS!vP1!#\MI!#BURH!zBE!#ms,S5`!#B=-`!vQH!#[s+f1Q1af0!uc$O2Q1af1!#bP2!#[p-!zb%!yY%!zd'\O2f\fS!#\#15a!#o#05S!#nW-4mfU!sD/4m!sD/5QQ3!#Ip$!#;/$nQ3j!#;/&4KQ5?Q!#AT/mO4Q5BO3S5bQ3j!#;K&!s_%!#;h,b!#;h<N!#;h%cQ2Z!#lB&Y!#;Z2c!#;Z'2Z!#@X1g031FS5dQ1rQ4oO2O7O7O7Q3zf0!yI&>!s7$2qQ2tQ2{!#9T+\!$06$5e!#>H,f\!#9K+f!sQ%f[Q5f!#>U$f[O2Q5efWO6S5gQ2sQ5=f\!v662oO4!s=7lO4Q!#Ds$hO3S5iQ2\!v5'2qQ2vQ2z!#;s&6!#@--1|!te,j!sH'3Q5j!#Mj&!#lI&O1!s/+fZ!#Mv-=!#Mv%!sD'!#M|&Q55Q!#H^,!v/$k!}+&2fT!#H^2Q!#li$Q2u!uq%5iQ1z!u9/xQ2y!w%0^O2S5l!uC0O!uC,m!#=O,m!#BZ%!#IO$nQ5lfUO6S5oQ2w!t<+!#HI%O6!#=|/YO2S5p!s6$~f]!#X1'f0O3!$8]%5g032hS5qf\Q!$7&$5pQ5qf\f\!w`%g034Tf\O1g036AS5rQ2ig0380S5sQ3`O3S5tO6S5uQ5tO6Q2ofTO6O4!s$'Q1>Q2a!$;</1!yv$f]O3S5v!s@21zO2S5w!$7&$5x!s^3!$;f'5yQ1~f^f1O2S5z!#3-$!$?q93!#Z]3!$<''_!#Zu15{!$?q-`!$Cu%5|!$<%&!$?t'!t^$3!u>%_O3S5!$=n04!u>&~!u>%60!sD2!u>,61Q1~faf4O2S62!u>%!sQ-5!so%63!so&4!sD2!so-5Q1~fbf5O2S66!v,>7!v,=c!v,267!v,/d!v,&68!v,97!tz&9!tz&:!tz08!tz/;Q1~fef8O2S6<!ui29!sO/!zv$ff9O2S6>!uI<;!uI=g!uI3?!uI/h!uI'@!uI9;!tZ/AQ1~fif<O2S6Bg04GTf=fifff9f5f1O6!tm<>Q5OQ1=e!tq:j!s>1O!$Ww3HO2!vq&CQ1~f>!$GH2!tG<?!v6=k!v63D!v6/?!t11!t/<@!t/=l!uL8!t+$m!t+0!w9&!t&4A!t&=m!t&=A!t&'!su3B!su;1fn!su75xQ1~fBf1!#3b?D!#gA46E!tv+p!tv=q!uz7!t#$!sf+3!sf960Q1~fEf4!u\'64Q1~fFf5!tv>H!vk=t!ts=u!ts66:Q1~fIf8O2Q!$J_:K!t<=w!vL3F!t?/x!}F'G!tB'f9Q!$Ie'!sj%J!t';9fv!uA8!#3_+1z!|X+HQ1~fw!#3_$IO2f5Q2qQ6HQ6If1g03CTS6JfwfJf9f=f0O5!#:k$i2M2K!th%Mi2N3A10!s3$N!#hc$!#ha'1012!#hj%!sF$>i2O3RUN!s3$O!sS'1!sS:!up&!sy'1!sL,128000i2P1epB212Pi2Q2KC!sW$Qi2R3R1!#|h$R!t_ES3R!u4&S!t97!sS1T2R!t#%T!sRC!s+$!#>4'!zM:2!y7=!#rU26K!y7/_!y7'L!zS,!#J5,4eO8i2U3Hj!#N9$Uf0O1Q2RQ2UO1Q!$V/F!$U~,2!#qW%S6M!#`['6!$9h%6!#[s1S6P!t?$!$Uk&!$UD%!z9%{Q44!u;%2_!zP00!#J%%S!#8B32iO2Q2B!s>43?O2Q2K!#8r4!$T$-TO1S6QO1S6!$SI%6S!#:c%!s\<9O1S6T!sT&UO!$r3-!st$VO2S6WO3Q!$W2&!s$,S6X!uq&2bQ2c!~s62eQ6PO3Q6X!w{&4Q2f!s%:!$U\$!tK%_O2S6YO3S6Z!s<-!#xC311!s%-!s>%u!ww'!w{%[!s51\O2S6]O3S6^!s~:!s%21!s>~!s>E;!u4/!s$yS6_!s,%`O2S6aO3S6bQ3?!$l};!vp3cO2S6dO3S6e!s]=!sf/_O1S6f!tU5gO2S6hO3S6iQ6S!so,6fO1S6jO2S6kO3S6l!sD$OO3S6m!{,&!z}$!$?#%6T!#fR$6nQ6WO3S6oQ!$[{46oQ!}}5p!|31Q6o!#I[$[!s>51zO2Q43!sW6^!|}6!s?$!~L$!t17!~M7Q6o!~N9!u0$S!t2:!}t$!}a$1~f\Q6o!}f3O2Q!$]2'31Q6pQ35Q!$CF'3vQ3{!s;'!$Ac$Q!$A^'!$A<$Q41Q3<Q42Q47Q4CQ!$6M&!#]}/!#z<3!$5s&;O2S6q!s:'O!#z/$6rO3!#z126s!#z16!$5n44O2S6t!$5n/4!$5nO!#eJ[!#h/'O6!#h-C!$5}C!$5@,!#{Yg6O6S6u!#{\F!u=,!$=?,\O8!s$%!#csLi2V4__x4!s4$V!s+$I!y&31!#{t%2!#gX,!$6<%1!#`H$4O2Q1Zf5!#h@$Yf7!$6d$5O!$6f+4!$6f,5!$6f3!#dzBV!#aq'5kQ1kp,1K!$7,$2fGfIfTO9!#Zx/?Q4_Q4`Q!$5O4!$4u-!s%8!$52$!#:`$v!s1$]O3!s-$aO3Q3?Q6d!s-&hO3Q6SQ6k!s-%!~6$!#4j%!#4R3O!$5`0!$5,A!#9?'wO1S6!s'$xO1S6y!#6r+z!#ub+6z!#66%{!#B|6!u_=h!u_,|!u_'S6}!ubdS6~!#w&0!$5|2Q!$5w'4rQ6{Q4sQ3<Q!$5<74u!#vI4!$4x-4w!#v8-70!#_g+!s2%3:Q!$4W1!st-!#uh$Q4{Q1Ng03;gf\!$E:/!#kP2!$/vE!#4E853!#3sE!#3/9FQ!$-u/!sM=!#lZE!$/q'O7!#3+J!v%&56!~X-YQ4IQ!$/L$YQ5^Q1a!#sr$!$At<f0!$/;,4!}a02!#s5'5:Q!$-n-5<Q5CO6Q5DQ!$,21Q3qQ4^!#k0$71!|O&!{x$O3S72!#gK%6zO!#k>07!$[N$!s1$2!$+pA72!|Z;!$+p$6YO!$+p6!}X-73!}X,73!}X%74!s|2!|8%!$+k-!tG1g04IAQ3x!$$<&~Q1_!$X6,_!$$/$6YQ74g04K4!$$2$Lg!$,&+!$#T'!$,&7_!$,&+6Y!|U,5!|U-5!w?/6YQ3qQ1O!#I]$76!#kV&_!w126YO2S77!w4'6!w40!t\&6YQ76O3!#7J%6Y!tv+f0!t[-!#jd%6YO2Q76!#ol+!#r93h!#r9,5B!#qu,!yN172!yN&!%A5$<Q!wn$O3S79!uC&73!yN38!yN,9!$-B>6|Q79!yN86|!#8561Q6xO1S7!%6S'S7;!yK-;!yK&<!yK7g04NZ!yM&!tF4g04PDQ1SQ3xQ!$EZ418O1S7=O1S7>!tD%?!$-s+7?!yj%7<g04R7!yg%S!#q\'!$-s+g03[FS7@f0Q1AQ6vQ2iO!$-x7!xH+3:Q7@!$-n4!zg'S!sM/!xr%!sM4?fZ!#?w%!tO$\gS7Af0Q77!$-j1!$/8$_!sR+Q7!$/85!#@k%Y!sI,!$xQ+Q57!#@v'f0!$We$!sL'!$Wt$3!$wa+7BQ57!sF,!$Pl$!sF,g04U]!$F?>!t^$7!s+$8!td&7BpB!$wQ+!$1,$_!#I$'!#C#/!#HA,!$0fE!#:?9WO6S7C!$&3N!#:dO!#FRB5U!#FR1S7D!$VBIV!$1'/!#F}R!s+$Ii2W4__p!#X6$W!w#33E!#;B'S7!$+7$Yf6Q1Zf4!#;<$S7FQ1ZQ1_!$V?5!#FQ<!$|{$Wf0Q59Q!$/v0fVO8!#;k/!#;i&77Q3c!#8R%!$tSh4!$6-'7G!$r};4:!$tIt4V!$tIL_!$tD:!$2m2!|#]!{cg!zr-!$3:$!$3<U!z@8!z4%!y|&Nf3O2S7H!z#V!se%]O2Q!$3T0fU!z-1Q!$0B/7@Q5S!#75+!$0B17@Q4m!sD/1AQ6|!#Xk$5E!$0676YO4S7I!$09$7J!s9%!$J726YO2O2O6!#=u$6|!$0O,7J!$0O;79!#=u%K!#=u&;!#=u%L!#=u&;!#=u2K!#=u+L!#DE>6|Q7L!#DE:6|Q3x!#P:$!#DE4!#=x-M!#=x,M!#=x%N!#=x9V=S7O!#={,L!#={1Wh!#=x%!%_Z%F!t1%P!#gz&!#e7-1!s%B6QO1!s$CS7Q!u4&7PQ7Q!u4&RQ6]Q7Ng04Y[!#>n$[N!x<$!#Df,]g04]AS7SQ7Lg04^dQ4~Q7=O1Q1RO2S7TO2S7U!#I0&\!#D}2]!wi,U!#Dz7]Q7U!#Dz+]!#Dz/]!#Dz2]O2Q7U!#Dz,!yZ2L!yZ&V!yZ'M!yZ&W!yZ'M!yZ3V!to,W!yZ1A!yZ1}Q7W!yZ83:Q1>Q3yQ6}!yf$}Q3xQ2B!${}/101!to$W!to&X!yN:_DS7Y!yN'!t@3g04`gQ3x!#DK&~!#kd9!s+%J!xf%Z!xw3[!#KM+7[!xw$fBQ2Bg04bZ!xs%dM!#D/&!wU'!%P41!#KU3!s{$!#KU%2=O4!%QW%C!#P2$!x0%!wp,27Q3qQ6]Q4~!u511Q!#FV$!s$+2S7\!$<;&6!x$227!x$,\!yq727Q7\!yq+27!uB8f0!%Q{$7]!u&&D!u&,f?Q7\!z'-1A!xQ$!#5v>]O4S7^Q7J!#\h%]!#5s3]!#5s&f=OA!$n6>!#K0'wO1S7_O1S7`!x4,a!{?&bQ7X!{B'a!{B3b!v@,X!v@7!|3&a!#5/,a!#Jc%X!vW+7bQ1!$n;2!s%+f_Q!$m#']!th%c!uq&Y!uy'O3S7d!sM$BO3!$n\2!#^%;!sY%6aO3S7e!#]h&S7f!#]kT7g!zC76aQ2B!#4e&`!#4e2aO2Q2C!#4]5a!#mN$!#4]%a!v9?`!v9,^!w}$!v66!$=t&Q7b!v6Kh!#cYr!t8%7e!tR>7eQ1W!t;%!#;j5!zU-i!ya-i!#9\%!$6/1Q7gQ35Q!#;e'!tG4g04f@Q1WQ7RQ6dQ7jg04h3!#4I$if!#:>2dQ7SQ7bQ!#:#$k!x@'c!x@3d!{r,k!#:#7dQ7k!xH,dQ!#:#-d!#:#2dO2Q7k!#:#<b!#86%l!|r'i!}f&m!}c'i!}c3l!to,m!#:#>7fQ7m!#:#>!%7L$WQ3jO3Q7!yK%fQ1WQ2K!#:27m!tz&n!wn9!#:,&!tF4g04kYQ1W!%QH%!#:,2!#:&&!#9x4o!#9x,o!#9x$;Q2Kg04mL!xU%o?!#9x&dQ!#9xIo!#9x7<!#9x9IQ3qQ6d!#9x0!#9{'=!u$1O2S7p!#9}&H!#9}2I!w~,p!#9}7IQ7p!#9}+I!uG,!#9j'=!#9j,8Q7p!#9j07f!#z6$5Ef_!#9j2!~a%4S7q!#:+6aO4S7r!s@&7^!s/'I!sR67c!$O9%!s$'!t%%!#:]3d!#:]'6!#:]C1Q!#:U$s!xi,t!{m&uQ7n!{p't!{p3u!vp,n!#:U=t!#3r,t!#:U%n!#:U+u!#7B=!#7H%a!#7H+!$&o$7v!#7K4!#6m2S7wQ3?!|[$!#:kE!sS%6hO3S7x!#7H&S7y!#:UEz!#:U7hQ2!$Rk&6g!#5;2hO2Q2L!#535h!$$d$!#53%h!v9Eb!v9,`!v9%{!v9G|Q3?!#:n$u!v9E|!#:X2S7}!$,?'7~!v9'S80!v<581!#:d8x!tH>7!#N0$5Q6!&&M,6!&&M%82!#<'$!#:~5!z~,8!#m1,8!#m1%8!#m127z!#m1/!ta4g0512Q82!#I=0!%Q7%!#m6%!&-o,Q6kQ84g052eQ3<g054X!#m;+!#?h%!#m;9!%iP,!#m@$k!yi8kQ3q!sp$!%Y\'85!yy'j!yy3k!}S+85!#<67kQ85!z%,kQ!#<6-k!#<62kO2Q85!#5F1x!#H2'a!#5F6hO4S86!#4{&!#5O&!#5>Jv!#5>1O3S87!{/%!#5C3aO2O2S88O6!#WU4u!#;|$89!yH&8!#nL%8:!vY&8!#nL289!vY,:!#nL>7yQ8:!{'<yQ8!$3Q%3qQ8:!tU&;!zC7g056K!zE'!s{3g0581!sr$L!sx%g059d!yy%;W!yy,1Afa!$^=$8<!x;+g05=JS8=!#mZ$!}m$!$+`$!$^R'!z_'!xo,Q8!ss$b!ss$f0!sT7!%gy'!sT$!yH%!sM1!wK,8!sU$6kO2S8>Q1O!w=&1N!w=3>O2Q3B!zh/8<fZ!#]4$7y!$7A$!z&7!#4C$4S8?Q87O3S8@!s9%!y=4k!#^--7y!$9G$5=faQ8@!$`w+O@!#;u@!$F5,8A!yb&BQ8;!ye'A!uN3B!ye,;!#;m<!sr$!#4a&A!#3X$8;!}W+8BQ!#8ZB!#8`%c!#8`+a!tv$!#8]C!#K_:S8C!#<$<8C!#K~Q~Q8B!ss88!$JM&6!%p7'<Q6!%Ux%8D!sZ281!#7\0!s}3g05>kQ6n!#}g+6V!#7W+6!&;h$Q6WQ8Dg05@^!|W%BQ!|W0b!$~G$8EQ!#7\<!s}$!#7W&W!uj'S8F!|2,8F!#7f/W!#}q%6VO2S8G!#7a&V!#7a2W!yG,G!#7a7WQ8G!#7a+WQ!#7a-!tX-H!#7d&WO2S8IQ8G!#7g,8EQ3kfb!#}t&7~!#}t'b!|o61OO4S8J!s@&8?!s/'!#8,[{!#8,3!#FK$!$#;98B!#6>%KQ6!#3H&6!#3H3!#h6+6O!#7_2!$qh$!#7E+~Q6U!z}:2O7Q8;!$r-2K!v[-7n!sD3B!sD/X!sD1!$s%=!~`&AQ2fQ6m!ta'S8L!$s2$8M!$GH38L!$g6$8NQ43O3S8O!sE3!#8R$P!}y&Q!sE4nO2S8RQ5pO3S8S!sE4iO2S8TQ2BO3S8U!sE33?O2S8VQ2KO3S8W!sE36SO2S8X!tJ&Y!sE4UO2S8Z!u[&[!$Gr$8LO2S8!ue$]O2S8!u5$_O2S8`O2S8aO2S8bO!%aI&5eQ5fQ5gQ8M!$ud7!va%!$ud&!zq\5h!zZ3S8c!$v=08OQ8b!$'=&6Q45Q47Q8N!td%8c!$tW08QQ8!%3_&5lQ5mQ5oQ8P!sS+!$sn+2qQ8SQ8`!sS&2oQ!~=-5S!~=,d!su'pQ8d!~I&5pO2!$s2%Q8R!t+,n!t+/UQ8_!#En4f0!xb$!#C~/2BO2Q8TQ5E!sn&!#B]&!#BJ%2qQ8WQ8^!st'h!st0K!st3KO2Q8V!st+3?Q6h!#=<3h!#=<'2qQ8YQ8]!#6O+5mQ5nQ8X!si+6SQ1O!si31O!si0[Q8\!to'WQ8HQ8IQ8Z!si,UQ6W!tT4W!si+5qf\!}R+!s4&!$S-%!s4&i!#?V%!s4%!#d3$h!s4&b!#TN%!s4%^!v`&!s4%Z!#=#$Q!$xs,6YQ!$x@&!s'-rQ3?Q!$xe&8eO6Q!s'$5rQ6S!s>,fO6Q!s'$5rQ6U!s>'!$y'-!$y506XQ1YQ!$xy-5w!%jw&\O2!#3~$5y!}z/f1!#xs$!${L$[!sK'!sE/!$_H71!$_H91!$Sw8f1!$Sv,!$y}$!s$,!$z/=!#7p2Q5{O3Q!$y^1!$yJ-5~!ug'_!uB'61!tX04!ug/^!ug44!ug:4!ug:4!ug:4!ug-62!ug3!sO'63!t}'`!t}+5!sn05!t}/_!t}45!t}:5!t}:5!t}:5!t}/6!wdH7!wd567O3Q!${=769!u_'b!u_+;!tP08!u_/b!u_48!u_:8!u_:8!u_:8!u_/<!w\36=!sS09!tb/c!tb49!tb:9!tb:9!tb:9!tb/>!wAF;!wA6?O3Q!$}516A!t50<!uD/f!uD4<!uD:<!uD:<!uD:<!uD/BO!{\61Af=!tZ/g!tZ4=!tZ:=!tZ:=!tZ:=!$`u0jf=!v|F?!v|6!$~4/l!$z26!tA'?!uP/i!uP4@!uP:@!uP:@!uP:@!uP1mf@!w0:A!t?:A!t?:A!t?:A!t?1nfA!vgDC!vg5!s?%0fo!#Po2!v|,p!v|?C!uD:D!uD:D!uD:D!uD1qfD!v[8E!s}:E!s}:E!s}1rfE!vABG!vA=s!vA=t!vA?G!u&:H!u&:H!u&1ufH!v#6I!sc:I!sc1vfI!ue@K!|i6FO3Q!%$V+!uB1K!tE:L!tE1yfL!u$4M!sI1zfM!tf>O!wM={!wM=|!wM?O!tN1}fPO2g05DDg03?<S8gQ4;!%Gu&|O2S8h!&,G$1fQf}f|f{fzfMfIfEfAf=!%5Q$ftfsg05F0Q!sS&!&+T%8hO!&,d'!&-a,!t,+~O!%H|$S8i!$GS0g03?\!u%$?Q1fQ!tb0}!s[+jO1S8kO1S8lQ8jO!&aI+@GS8m!tO$jO2S8n!sD$S8og00i[!sz$!$i?%O1Q1?f!$N3$8!s9-!%j[$j@Q3GO!%%m$!$NQ&8lQ8ng00j^S8pg00<KS8q!sy'!t{$1f!sz0!s1,8q!#bo&ff0O1!wd&8Q8kQ8nQ8pQ1?Q!sr+8g!sl0f!s:$m!&%y%!s<%g03@dQ8jQ8j!#aH&!ue$rO<O<!s>&8rO<g03AQ!v+'g03B3S8s!yC$a!s<'Q8!&mU&ZQ8j!#d`-8nQ1N!#\j%!vr&iO!t;$48!wX&p+01@O2S8t!xj0tO2Q!&4+&!x,,p+01B!x0+u!$M:1!$Fj1!$t2;<O2Q!$sy+!sJ26qQ50!sB'51O3O3!$t72!s+$6tf2!$sz,1Q4U!$ssD!$SR:!$MtD5!%]F-7O2S8v!&&x,!#pt%wO3!$Ls'!$K#AG!$RsH!$OA%Z!$Rs,!t%Bg03BM!$U$Q53O7!%_&XZQ!&JB/5Z!$tu0!$vHf7!%r{B8wQ3dQ8v!$vE4!%rx$!$NzS!$v;&B!$O$61!&,_$NQ1`!$[f$!|7%!$O+0Q!}Y$f5!}=%f1f2O3!}Y'!%_X$!}X&f1!}W,!$vl&4!$vl&!sG$3f4O3!$P0KV!$P66!}l+!#38$uO2!~&+Q8uf2f1f3fy!$vw&i2X6__sat!&:h$Xi2Y2z!$T_$Yi2Z2H!s2%Z!#db&frOB!#;H;RQ8D!%Gb=~!#;L6!%GM$Rf!%GMJS!#<T;p+01@!t14!&lm+!sy<T!sy@A!#=R;!vr$f!%GEFU!t0@B!#>\<Uf!%GH9V!sx;1p+01!&zc7!%GK$V!%GKAX!$'45x!t|/E!v-@Ff!%GQ:!sl+3!sl<!%GT$Y!%GT2Z!%GT?\!vz@I!t|@Jf!%GZ:]!%GZ?_!tB@L!tB@M!tB1!%GZ4^!t';9p+01K!vW8H!t'&Lf9O2S8y!%GK,8yf1Q6J!sD%^!%GI0!tQ$!&w3$!%G<C!s+$!%G5cpB212!%B]$Qi2[3R16!s3$[!t#Ci2\3R15!s3$\!%G&D]3R1!uU%]!sSE^3R1!#hc$^!sSE_3R1!x&%_!%H,GR!sLHS!sLH!%IGM6X!%IG=!#MW4KO3Q!%Hv=!s=$Uf0O1i2`1s!y<$12`01021112P1112Ai2a2s!xP%ai2b2EH!s]$bi2c2R!s2%c!xUEd3bs!sS%d!y]Ci2e2E!z}%ei2f2R!s2%f!t3Eg3bs!sS%g!t3Eh2HR!s2$hi2i4HKE!yB%ii2j4HKE!vR%j!|NCi2k4HKE!#Ki$k!sT?2!sT$l3HKL!s3$li2m2H!&;1$mi2n3Hal!s3$ni2o2Hj!s2$oi2p3H!{Z&pi2q3H!ze&qi2r3H!%Pz%ri2s3H!%PZ%si2t2H!s?%ti2u4Hret!s4$u!s+$Li2v1!t,%vi2w3!sD'wi2x4reg!'0m$xo").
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
      msteps (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs (0x219ac : word) mem rom) (mkst regs' ret mem rom)
      /\ getr regs' 10 = at_ s K /\ keeps_cs regs regs'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U9Memchr ()) [] "#+}}p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0000g001XS10g0024S11p,1Kg002QS12g002oS13O1O2g003TS14g004!s'$TS15g0057S16g005US17Q!s%&3O1O1S18O1S19O1S1:O1S1;p,3bufO2S1<O1S1=O2g05FQp,1sO1g007hS1>Q!tZ$;mS1?g00;CS1@Q16Q!t',!sw$A!t0%BO1S1C!sg$2S1D!tu$H;S1EQ1Dg00HWQ12!t`/F!s6$!s\$GO2S1HO2S1I!s]$<KS1Jg00W:Q!s-$<jQ!uO$=VS1K!sj/LO1S1MQ15Q1CO1S1NO2S1OQ1Ng00:ES1PQ1Pg00>;S1Qf2!uO$9kS1R!sH%?ZS1Sf4g00A:S1TQ1M!ta$3!sN$A]S1UO3S1VO2f3O3S1WQ!s_$Q1Sf5Q!sU,7Q!tU%XO1S1YQ!s[%ZO2S1[g00B9S1\p,1sf3O2O3S1]!sl,6!sl-K!sl$O1S1^!si&_!v%$CUS1`Q1CQ1?O2S1aO3S1b!si,7!tW17!so$!v;&cO1S1dO1S1e!sy&fO2Q!st$f4!t[%g!sp,8!t[1K!sp/hO1S1iO1S1j!sp&kO2S1lQ!uQ%Q11f6!vY'O2S1m!t+%n!t+,9!t+-AO1S1o!so&p!ta'!sf/qO3S1rQ!z?$Q1?f8O2Q10f8p,1KO2O2S1s!t%$PQ14f<!wu$G^S1t!sj$!t{$ug00:cS1vQ11Q1Df9O2!sC$!zo$w!sj%xO3!t1'1Q1tp,1Kf:O2Q1wO2!sW%Ef9Q1H!sT%yg00I4S1zQ1O!s%$>g00INS1{g00K0g00KiS1|g00N5p,4RCa1!tg$OU!s4/Q4!s4+O4S1}g00RSS1~g00T3S20f>!vG$C!x?1K!s/'!s5/!s2+!}6$O1S21!s/'2!s,%!x+$!s$'S24!w9%25p,3memp,3romO5Q1~Q20f0f=!s>1!v<&!x0'0Q!{;$26!xc&!wR%S27O3S28g00URS29f>f0O2S2:O2O2i205regs'pB0120O2pB1000!s+Yi211mpB1121i221j!s1$2i233ret!s3$3i244regs!s4$4S2;i251i!tK$5!wy$N!yI$PQ!~k%Q1WQ1]Q1bQ1gQ1nQ1rQ!yn-g00W[S2<O1Q!y@%yg017Lf;!uo'=g017lS2!vB%P!s?&3S2?g018LS2@Q2?!{6$2AQ!sL+<!sL'BQ2@Q2BO1S2CQ!yl-Q1{Q1}!w[&@Q!wt3S2D!ww+?!ww728Q29f@f0O2O2O2!wA'S2Ef0!tR&=!tR'Fg039\S2GQ1}Q2D!tO$!t&%!zD47!z;4!s5$2!yx-!z+1H!z+&I!u63Ji261r!tf$6S2K!ul'!y~-VO2S2Lf@O3S2M!uJ&!sI2_O2Q1aO3S2NQ29fA!z4%O!uj%S2P!t,'Q!uJ-f@!tY1i272r!v?%7S2R!tW&28Q2OO2S2S!s@'Tg018eS2U!wj9A!wj6VQ2JO3Q2PO2i282r1!sr$8S2Wg019?S2XQ2Xf@!#7c0h!vW%!#99%2Zg01D1S2[g01ETS2\f>!sG%]O3S2^!#7U0cO1S2_O1S2`!se&aQ1Sf@Q1fO2S2bO3S2cg01G<S2d!u5&!y`'Q2cQ!wm5eO3S2f!w>/Q2c!wb&gf?O3S2h!sD4ZO2S2iQ!~s%j!sE4_O2S2k!x#&l!zf$Q2cO2S2mO2S2nO2S2oO2S2pg01GWS2q!tv/g00daS2rQ1Og01I9S2s!ux$!u~$!vU$g01IfS2t!s7%O2dO3S2u!vH'?!v8&vO3S2wf@!wI%2uQ2]O3n010!s#$2!#Bh$1JIS2xQ25!w$$8O1S2yO2S2z!vF3{Q2eg00dGS2|g01KkQ1NO1S2}g0149S2~!s6$O2S30g02O2S31!~5$g05H6S32Q!to,YQ1UQ!u4%1!u4&33!sC$6Q1dO1S34!u<%Q2tQ!s2$!sK&5f>f>g05IiS36Q2|Q2rg01Q]S37O2S38g05K\S39g01T0S3:!wY$!#?|$>O2S3;!s7$RQ1Nf0!s?'?O2S3<O3i291b!z}$9Q2|Q1NQ3;O2!ys&ZO2S3=f:O6S3>g01TNS3?Q1<O1S3@!#=S$Q1=O2S3Ag00kC!#<|$!#6@%3BQ1wO2S3C!sP&3BO2!s['!s?$D!s4%g00GAQ!sU&!#9<0S3Eg01U3Q1FQ1GO2S3FQ1E!sh$F!ss,GO2!s<'HO2S3G!si1H!sN'FO2S3Ig00ZHS3Jg01U[!t#%f1O3pB0000i2:2Ha!v-$:S3KQ3IQ3J!sf'H!tk-!sF$LQ1Ui2;7__sat65pB212;i2<!s7&6!s7$<i2=!s7&7!s7$=i2>4cstr!s4$>S3M!t2$Pg00ZdS3Ng00[DS3OO1g00\0S3PQ!s3%12TS3QQ1Pf!z/$Rg00\nS3SQ1P!sR$`:S3Tg00^0S3U!s;'^[S3Vg00_:S3WQ3Wg00_ZS3Xg00`^S3Y!tG$16FS3Z!s1%3VS3[Q1PQ13O2S3\g00aIS3]!s9$!yM$^O3g00alS3_Q3\O4g00bSS3`O7g00c3Q!tK&Q3XO2S3ag00cUf0f2!zy'0eAS3bO2S3cQ1R!s9&af0f2O2Q3bO3dg00fM!t?%f1O3O4S3di2?4__ff!vT$?i2@8__varmap!s8$@i2A5__wit!s5$Ai2B4__x!#7A$BS3e!su$!#><$1f0!uA$f0O3!x:$BS3ff0f@O1i2C7__arith!sn$Ci2D;liafast_de!t:%DS3gQ!w}$p-0Q1PQ3N!wi$Q!wq&Q3RQ!w]+132S3h!v3,VQ!wN$Q3Xg014[S3i!sB7Q3T!s=9Y!t>$^g01V?S3j!wG$Q3`O7S3kg015?S3l!s`7f3O6S3mO7Q2~Q3WO1Q3kO8Q3aQ3d!vq%!ve%!v\%!vT%i2E4__p!vb%ES3n!ue&!#I0'0O2f1!}?'!zT%o!|1-B!s+$ES3pf0Q10f@!~y%f@f7O3!v}%!vn'qQ!{m'Q!#O=&leS3rQ3Og00mES3sg00n1S3t!ze%0BS3u!s1&kS3vQ3vQ2<O1O1S3wO2S3xQ!sQ$Q!sL$!sD+2S3y!s9&2<O2S3zO3S3{O3S3|g011JS3}O2!x?'O3Q!}4-6S3~!sr$!}:$2O2S40f1Q!s;/3O2S41f3g00\PS42!wM$O4O4S43!y%'Q!x|9!x`B\Q3_Q!}O&LO2S44!xf'45!xA,!t$WZQ1PQ44Q!~A&!#Nf'46O3S47Q3j!tF'7!sA+8!tK&!tH,!t1E3\Q!sy%9Q3jQ!si+S4:O8S4;!zKEF4__x!#CX$Fi2G4__x3!s4$GS4<!yP+!#G+%0f2O3S4=!#Og$f3!uO/>f2!zs&1f2!s?/?!x/%@!#Kf1!{0'F!s+$GS4Af0p,1KQ1=f@f2fEO5!{4/O?g01VfS4BQ15f0O1Q15f1O1!#Ag&5f2O1f1f0O3!#4@&@f3!tb%@f3f1O!u1$C!tN%!sI,!|z&@f2f0O2!sc&5f3O1!sA$3!#;7%4DQ4C!sB&4O1!t$$!sB&g01WDf2!tJ%f0n20!#AN&12!s-%0i2H2b!w'%Hi2I2b!~\%Ii2J1n!s1$JS4EQ!uR44D!v;$H!s+$I!s+$JS4Ff0Q1C!#K5;23O1S4GO1S4H!#Jz'4I!#CP$4JQ2zQ2|!z]$IO2!v#+Q1CQ4J!v%$Q1CQ2zO2O3dO4i2K1H!wI$KS4K!#Er&!tI$!sz$Q2t!s2%O2dO3Q2zO3S4Lg01WhS4MQ1NQ4J!sY$!#Iu+Q2XfBQ2ZQ2[Q2\f@!to%NO3S4Of0!#D[14P!s[+Q4OQ!#Hr$B!#Hr$4QO3S4R!#HX3O3!#B[&q!tC0A!tC,?!tC%SO3S4TQ4J!tD3U!tD-T!#GV&`!#EC+2`!#Dv$4VQ1SfA!t^&WO3!#W25!wM/X!vQ-X!si&Y!tK3Z!tK02aQ4WO3S4[!#K944\Q30g02FKS4]Q20Q1}Q!uF4g05MOS4^Q4V!#G]&e!#G],e!tU&_Q35Q4WQ4Yg05OBS4`Q38g05Q5S4aQ38Q!#G'$4W!#Fx'Q2xf0g02EcS4bQ34Q1TQ!#H>&O3O2O2S4cQ4Q!wV+!sh4f0!sE/!#GR$4WO2Q2x!sM$?O2g02MNS4dQ4WO1O6Q1S!wX$fO2g01jPS4efAQ3rg01hnQ15Q1MO1S4fQ1NO2S4gg01iNS4hQ!s9$Q2ZQ4SO4Q3NQ4gO1S4iO3S4jQ1fQ30O4O6Q4EQ!|p'2xQ4JQ2yO2S4k!{['X!|W&l!|T'X!|T3k!|T+4l!|T&!|O'mOBS4n!zV04[Q4l!xE3o!sC,!tE%2H!yO,2H!wx&p!#]+1!x|&45`S4q!x|'!t,3g05RhS4r!#M[,^!x|-^!t&&s!#M[%2_O1S4t!#_C0iO1S4u!{:'v!se&4tQ4v!se&wQ4pg05T[S4x!y]%VNS4y!xp'S!xp&2rg02A7S4zf0!xH$RQ1_!yO%{Q3b!yO2!|x%_O2S4|!sg+Q4zQ4Nf0O2S4}!sZ-S4~!s]'aQ!s2%!t<$]8S50!wf$:!~g'2!#HR$51Q2r!s{%f0!tL/!#;I%>!t?&50f1!t>$5!#H$$!#;c%2f1O3S53!#9X-!#8c$S54!sa,2f1O2S55!t/&1000S56Q53!sI,3f2O2S57!sI-g02]U!tE%!#9Y8!ty$!#9M$JS58!u&&56!#a5$!#91%59f!uq-@O!tX$:Q1?Q4M!{#':Q2\p,1K!v6%P!{A-!s[$A!s[%;f0O3i2L1z!tA$Lg02^5S5<Q1;!sU+O1S5=Q5=!t:&!s~+!|G$;Q1P!vH&5=O2Q5!#?S$;Q2\!sV$p,1K!|p&1;!sO&2\O2!#JA/1PQ3rQ3OQ3s!#Eo$g00nZS5>!s1%oC!s-&dS5?!#?v&5@Q3xO3Q3zO3Q!#En8!#ET%40f1Q!#EE'S5A!#ECe!#C$+5B!#E8C!#L39!#KQ84O6S5C!tRE!#DT-5D!#ED,5BO8!#D^B!#DV$!s+$ES5E!wM,!#DN&!{i$FQ1>f3Q10f1!{0%G!#5y&f2f3!{9'!#D89ES5Hf0!#Ll%BO2S5Ip,1KfBf4f9!#DB18O8Q1?g02^RO6!#Ll%K!~o$SQ1aO2S5Jg02`:S5K!#>3+5LO6Q4|f:!#9C%[!#3Y$5MQ!#9A%Q4gQ!#9#+aQ4WO4Q4jO3S5NQ1_Q30O4S5O!se+2ZO2S5Pg01gCS5QfAQ5!#9_%Q38Q2|Q2}g01inS5R!#5S$O2O2O6S5S!#9e/g02DCS5TQ4lQ4bQ4tQ1T!#6R$!#<=+5UQ2I!{}&2H!#9o15U!#CE+I!#9o/O@g031FS5VQ1}Q4\O2O7O7Q2zf0O!#YG$KS5WO7Q2dQ2hQ2o!#6o+@!#cF$5X!#=J,f@!#6c'5Y!sQ%f?Q5Y!#=W$f?O2Q5Xf;O6S5ZQ2gQ4ef@!vv62bO4!s=4ZQ2]O4Q4iO3O3S5[Q1V!#=0&2dQ2jQ2n!tk&3=!#?,-27!tb,\!sH';Q5\!#3`&!#`M&O1!s/+f>!#3l-N!#7_&!sD&!#3r&Q5EQ!zQ-@O2S5]!zQ$@f2f7!zQ3Q!#`k$Q2i!un%5[Q1Z!u9/lQ2m!v~0!z<$^!uC/1a!uC,_!#:d+5_!#AY%!{B%`Q5^f9O6S5aQ2k!t<,_!t<'!s_&`Q1Cf=O2S5b!w%$9fA!#E1'!#:=$c!#o[%9g032hS5df@Q2^Q2aQ5bQ5df@f@!w`%g034TS5ef@O1g036AS5fQ2Zg0380S5gQ3cO3S5hO6Q5f!se$!s9'iO6S5jQ2bf8O6O4O4O4S5kO4O4Q1OQ2P!#nk/1!z2&lfAO3S5m!sC3!|~$n!#jQ$5o!sD3!#oN'5pQ29fB!#<^$qO2O2!#s;;3!#H%3!#oh'C!#Bz15r!#s;-D!#s;$S5s!va&7O2!#s;%!t^$3!uA&tfCO3S5u!t{04!uA&v!uA&w!sD3!uA,xQ29fEf4O2S5y!uA%!sQ+[!se&z!se05!se/{Q29fFf5O2S5|!u~>7!u~=G!u~3}!u~/H!u~'~!u~97!ua%6!}_%S61!tz08!tz-62Q29fIf8O2S63!u_0Sf9!sO/4Q29fJf9O2S65!uI<;!uI=K!uI266!uI/L!uI&67!uI9;!tZ/!sX$Mf<O2S69g04GTf=fMfJf9f5f1O6!tm<>Q4pQ1Ne!tq:N!#R82!v,00Q33O2!vq&:Q!$#%$!tz$0!xS>?!v0=O!v03;!v0/?!#{h0!#|q>!t/;P!uF7!t+%Q!t+0!w3&!#y16!t&;Q!u33<O3Q2S!yY&!sj-B!sj;1fR!tn75oQ5q!vo>D!#TG46=!te+T!ui=U!ui7!t#$!sf+3!sf95wQ5y!uP%5zQ5|!tj<H!vN=X!u&3>!tj/Y!{e'?!tm061Q63Q!#}o:K!t<=[!u}=\!u}1f9Q!#|_'!sd%J!s};9fZ!s}7!#36-Z!|/+@Q29f[!#36$AO2f5Q2dQ6@Q6Af1g03CTS6Bf[!}j$=f0O5!#:E$i2M2K!th%Mi2N3A1!#N&$N!#NL$!#NJ'10121!#NJ,Ki2O3RUN!s3$O!sS'1!sS:!up&!sL$i2P1xn201!sQ,12P000i2Q1epB212Qi2R2KC!s\$Ri2S3R1!#Ob$S!tdET3R!u9&T!sS+1!sS;U2R!t#%U!sRC!s+$8Q!#=d%!zL:2!y6=B!zL3C!y9/Cf0O2S6DO2S6E!zO,!#Jb,8eS6FO8i2V3Hj!t\%Vf0O1Q2@Q2FO1S6GQ!$1+F!$8G0!$7~%6H!s,%I!#`X'6J!#[N$6!#9;3L!tJ$6!ut&!$0\$!zO%!$7o'Q11f?!#jB+O2S6M!ud&N!z~00!#b7$6!#CL%Q1tf>!s^1O!#8a32ZO2Q1qO3Q!$1S&!sP%!$1W%Q2RQ2T!}x62VQ6LO3Q6P!v~&8Q2X!s%-cQ1ZQ2xQ3=!#lL,6QO3Q1fQ2xQ2bQ!#Sl+6RO3Q!$0=/9!vU%S!vU&Tg05XAS6U!#G'%kO2S6VQ1uO2S6WO3Q2Z!u;$S6XQ!$0M46XQ!w?5Y!v%1Q6X!#B[$6Zf?O3S6[!sD4ZO2S6\!w[-!v{2]O3S6^!s]4_O2S6_!#>8%`!sE4!wx$a!wx,=!s{1bO3S6c!s\32!tZ$d!uj&eQ29f@Q6XO2S6!sv$gO2S6hO2S6iO2S6jO2Q!$1a'2{Q6YQ30Q!$/N%Q!$/I$33Q!$-e$Q36Q38Q39Q3>Q3gQ!#xg&!#Tm,!#Y?2!#x0+3wO1S6!we$lQ3{!#Y'<!#w3Cg00]LS6m!#WG745O6!#X_p5O6S6n!#X_G!#xE&!#X\,4;!#X\OG!s+$ES6o!vs04=g00flS6p!#Pk&>f4!#Xg$3O!#v-+4!y8,f3!s<%4>f4O!$CD8!#v81!#Y+%6qf0Q!#QO$!#vA&7fEO7!#QT/?Q4KQ4LQ!#qP4!#pv-!s%+4R!~R&!#q&$!za$r!~\/s!~\+4Q!~\/tO3Q6TQ!~<%B!~<&u!~<&vO3S6w!~?,x!~&4!#qw14UQ!#oz-!tm,[!tm,A!tm&y!tm/zO3S6{!tp'W!tp/|O3S6}!ts,A!ts&~!ts%70O3S71!ts'!#3t472Q30Q!#l:'!#kx4!#w?/KQ4GO1S73!#96'74!#l?+74!#jT$7!$JE2!t3$g03gaS76!#l?:Q!#l:$4sQ4wQ75Q4xQ38Q!#k26Q4{Q37!#qD2!#ji-}!sF-S77!#Vy+!s2%2rQ!#jC1!sT-!#hB&!#5/$2rQ52!sF$Q2@Q53O1S79!#fF&@Q54O1!sM'5!sm&1000S7:Q79!s@'7!s@-g03;F!#ix>i2W1y!t[$W!s+$PS7!#hZ$PQ7:!|3$W!s+$PS7<f0Q5:Q1?g03;gS7=f@!$/Q/!$3A2!#fyD!#5+95BO6S7>!#5/ZkQ5DO7S7?!sg,!sP<!#5>Ag00hMS7@!#f|+O7!#58JS7A!v7&5FQ!#4y&S7BQ1>Q3oQ5GO2S7C!xg$0Q1?f2O2S7DQ1Ef2!#5=$!#4o:S7E!$'{$!#f\%4!#4[/2!#fP'5JQ!#f4-5MQ5OO6Q5PQ!#dr1!~F$l!#wY$7F!}@&7!$T4%7G!#`y%74O!#dh07FO!#dh&7G!#wY07HO@!#wV27G!#FB6!#4@%33Q6zO!#~F6!~\/!$%q,7!$%q$S7J!~\7Q!#}n+!tG3g05YcS7KQ33Q!$F3$3!#9?'!$F0,!#5e&!t2$LQ6zQ7Jg05[VS7M!#wA$]IS7N!#}x+6y!~p&!#}x%Q!#}s/!t-+!#ha%7OQ6sO!#}Y06zO2!#jz&ZO2!#jw$5N!#d7,!wy17G!wy&P!wy'!$-,%7Q!wy'!$-&27P!wy,Q!wy2ROB!wy06{Q7Q!wy;6{Q4_Q6|!wy6!s%'6HO1S7SO1S7T!x1,U!x1-U!v}&V!x1A!tW4g05_<S7WQ4_!$&|%!w%&K!s%6!#|`$S7X!tR'!s5%Y!xZ,7!$L1%7ZQ6|Q7Vg05`oS7[!xU%bbS7\!$'O<!xU0!s|$!xP']Q6t!xP3|!xP%6{Q2aO2Q5Q!#pI41ZQ6zO4Q5NO3S7^!#pY$!#oy'Q!#ot%WO2O2O6!y&5Q!y&&_!y&'U!y&&`!y&'U!y&3_!y&,`!y&2a!y&3}Q7`!y&<}!#L&%6S!$%Q+6S!v{&bQ70!~?9!y4-c!y4-c!s_&d!#=u85dUS7e!y9'!tf3g05f?S7fQ7b!#Mg&j!$'6,j!t&&g!yS'u!~Y-u!sC&hQ70Q7dg05h2S7i!x}%ieS7j!~T-~!x},6U!~T3u!x}-kQ6v!x}270!x}&}Q1k!~O'!x}3fQ6|O4Q7^O3Q1k!~h:`!xd&l!xd'c!xd&m!xd'c!xd3l!xd,m!xd2n!xd271Q7m!xd9rQ1OQ!$X,$!$Wf0!w0'!$UP%7oO3S7pQ71Q2X!s+$ug05kXS7qQ1S!t0$o!v'%71Q4_!{D$!$X9-101!u_$d!u_&r!y':m:S7s!y'$|!s{$d!y'2n_S7tQ2uQ7oQ4_g060RS7uQ!$W0&]NQ7tO1O2S7vg062ES7wO=!w4/!#E}7!#5<$x!{-,y!wE&z!u'$m!u'&{!wS'y!wS3z!wS,{!wS2|!#RO&!xG%y!|0-y!vz$Q7rO3S7}!#Ke%7zQ1!$>72!s%2fC!$=%+!$uj$7~O3S80!$>#%C!#T<$81O3S82!#JL+C!#JL$8!$EX-84O3S85!#JL%81!#JL,86O3S87!#JL+C!#JL$88!#JL$89O3S8:Q2ZQ!xt%8:Q2v!xt%8:!tR&;O2O3!$@-2!uO,!se%1qO3S8<!#K648=O!$4{3B!t3$S8>!vF6!t\'f0Q!tH%Q7!$_-1Q!sy46t!so>!um%!t?%!#lw$!syG1a!tjB6!soCg0648S8@!y$$qQ1aQ6tO2S8AQ1q!#{$/?O2S8B!#4s+!sS%2xf0!x8/CO!#^[$!#K|%8D!#LF$g03\gS8E!zz&1aO2S8F!$&+&xQ8B!sk/GO2O2S8H!#Ly%1N!s/$Nf0Q1qQ1a!$c_0!t=0I!u%$PQ1?!s+$!sb,Q8Ef0!tL'!#\$$1!s5/f@O2S8JO2!tV,!s$%!tAAL!t>%f!t=6!tR$!t>0!vH/O2S8K!t-FS8!t1&!#cZ$!vC-M!tA8f0!syFN!#P{%3bQ8I!$%&&qO2S8O!u/&8MO2S8Pg064TS8Q!#P?%8P!$<?%!uS%1f@!t_/R!#KO&!sF&8M!#4k$2r!s{'R!$^&%!#Q$']DS8S!sR+!#^s&!#^v>6l!#_#&xQ3zO3!#^n3S8T!$8v2!$8q$f!$9-,3Q4!$WH$8U!#Q0Y!#Ou@!$V9$hO2S8VQ3_!#^@,6S8W!#QeZ!$VmCg015cS8X!u\$4Q8VO3!$X0&wO2S8YO3Q!$^}-Q6nO7S8Z!#aOp6O6S8[!t}A8V!#aO/S8\O7S8]!$YQI^Q7@!$YW+!uX%!|h,3S8^!w5'8!#bDVi2X4__p!#kl$XS8_!zR353!#TU+8`!#TG&1Q1t!#T@$!%&N$1O2f4O2S8aQ1>f6Q10f4!#T^$S8b!|R,3!|R/c!#brN!s+$XS8df0Q5IQ1EfAQ1HO2fBp,1KfAf4f7f9O8S8e!#UO/4O6!#4H/8MO2O2g03]dS8fQ8M!}@9!|g-!|EE!{LE!z5E!x~N3jQ!xcb!x['g!um4`Q8aQ8b!$ox%!wiYhQ!wJ1!$jhI!}GSm!#kUC7@g03C1!s4$!~x%FO2Q1CO3S8i!}D+jO7S8k!wDI8!}D$!sc+!w@HES8l!$jv'f1Q1Ef0!%3]&8m!|&$1f!#DP,!$t62!$k'&8nf0!}2+!#^#$!}4'AO2fAf7O3S8o!{d03!{d+8BO2S8pQ8ff?!{Y~!{Y[k!{/aq!{/Af3!{-Wr!{-q!yz-8j!yPKs!t=&!y?$f1!y2<tQ!xh3S8uO6Q8FQ8f!#Q2%3J!u+4!#>m%!u1,!#4%D3!#4%&!u7;!$|<&?O2f0!tb%i2Y7!$vb%!s7$Y!t]j!}B/!t]<3G!tU'!tJ%O3S8vO6!#D}0H!#Dv;eg03[FS8wQ1aQ8GO2g064oS8x!s6'!sq+!#JC$8G!#J4%eQ4Qf:O6O4!#Qb&qQ8AO3!#QH%1qQ!#QHCD!#QH+BO1O1S8yO3S8z!#QH%D!#Ot%{O3S8|!#QH+D!#dX$!#QE,}!#vZ'8{!#<q-~!#vZ-D!#Q?$90!#Q?$91O3S92Q2Zf0!#Mm6!u'+!sJ$!#P|$93!#v~B!s\%8<!sv;8<!#U&%6J!#U&+6J!#X~$94!#OA3Q30Q!$b?'!s}4g066SS95Q7bQ7oQ!$Q{$!$h@'!s2$!t$&6Q94g068FS97Q38g06:9S9!#]g&89!ws$!$`r%f0Q1SQ93Q2vO!%$a&!u[&!sU&?!sU/Q91f0!sM0S9!#R2,!s2,!$+i'A!x&-9:O2S9;!sw06Uf!wk'<!#Pn$9=!tT3PQ!%F|&Q9!%FU&!s<$!$`h&0Q8FO2S9>!s`,L!#P`2!sP$!so,11fB!ti/?O2S9@!#H?$9A!u[1LQ58Q59f0Q9AQ1?!#O?'!%H`%BO2S9!ss0C!tB&!u0$f0!s|&DQ1?O3S9!#89$LS9F!$aV&!tc%vQ9!%3N%9G!st,!ud/1Pf0!sk$!sh'Hg00i4S9I!t<'4Q!%Cn$tQ1uQ9GO2S9JO!$wa'?Q9JO3S9Kg00i[S9LQ!#9\%R!#4H$1Pf!$9m$!s9/!$`{$j!#z;$!sD$!#y?&9M!t?,!s`-?O1S9Ng00j^S9OQ1!%%`+Q14!s%$!sS-!s1-J!$V1&4f0O1!$6+%PS9PQ2<Q1?!sD'!wp$QO<S9RQ9JQ9!s]'9JO2O<f8O4Q9KQ3@Q3AQ3CQ3EQ3FQ3HQ3KQ3Lg00l4S9S!x%&!v?$T!w%&0!v?$TO2Q!%7U&!yE+fIO2S9U!wd&V!#<q1!#=D-!#RY45>!s+$@!$2Z,vQ6kO1O1S9WO2S9X!$df%S9Y!$diA!#Rq21f2!%'T%4O2S9ZO4O4!$d}`^Q3_Q!#QA$!#E?%!}R$[Q3\O3S9!#Q9'!#AGB!#S4x!#JP$V!tS'8\O7S9]!t9}!#Uh%K!~8+!#>p&S9_Q8[!%,'J9[Q!%96%!#LX,!#DQNi2Z4__x4!s4$Z!s+$ES9`!z83!~E+!~^$f!%&X+Pf4f3O!#R]+!$#{+5O2S9aQ10f5f4O!$XP&!sA$4O2f7O!#i?'uf4O3!#EQ7!#EW<Z!#C[%9bf0Q1IfI!$6F$DQ9Vf6f;f@fMO9!#@`,;!s+$<!s+$=i2[!%?3%8!s7$[!s+$>i2\3Hi!#A>$\!tk+Q9G!#?v%!s4$!v',v!%;J%!#7D+c!~N&!#6F,dQ9Q!~K,C!#KS&!$fE'Q1vQ9C!s;$g03`eS9eQ!#8A+Q1wO3O6Q9@g03aLS9fQ1D!#9U,3!$jd,8FQ!#C9$@Q1CQ6UQ9;!|q&gO2g06;lS9hQ9:!$?151!$?4<9W!uQ%iQ3|!#_A'!sR19X!#_q,!#_h6!#3t3!#3j,!$qe'!#4%'9Zf4!s=,!#3|D!#_vV48!#_k1!~G}!%84+!t`D!$@g8!t`Rk!#3D1!#7QU!%:M/8O2S9j!#7CI!#bpDQ3\Q9jO3!#K]0!s}+!#6N\!#a3'!%<x$8!%;m$9kO3S9l!wIH9l!#W^0!#6L'!#SyS!#6F'm!#6F7f1!#6137DQ10f2!#6#+7Df6!#>y%mf5O!%NZ$1f4!s<%H!#6L,Q11f5Q1mO2S9n!sO%9n!#Y2%!#6S=!#6YEof0Q1!#6W%=fCQ1Df5f:fGfHp,3HnwO:!#6_,D!#OK&!#IE%gQ1a!#Fi%eQ88f:O6Q8?g03ncS9pfC!%2:&8<!#w`$4efC!$sc51qO4S9q!s@36TQ89O4!$%%586!s=6ZQ84!s=52aQ81!s=6ZQ7~!$u%%S9rO3S9sO3S9tO3S9uO3O3S9vQ2v!$&/&!u;%6T!$0d$CQ9v!tm%!$0H289!$0H65TQ7z!$y6/!%nI%O2O2S9wQ6!$uG&6JO!#~:09wO!#~:&6K!$y61Q!$y1$8=O2O7!#S|&6!#9p/8>Q9pfB!wO'6wQ1f!u:%B!w566v!w586t!w586s!w584Q!w584N!$y8'!s$%S9x!t'%!vb36t!v5%y!ve$!u+%!yU'BQ9x!w]-7{!ub,!~+$!s$&!$|4/!$|1$6[Q6j!#Po%5XQ5YQ5ZQ6Z!${N-!zA86W!v29R!v29QO4Q5[!uZ,z!${r06^Q6i!#~X&QQ1!$yU+6M!#Rs+{!sH&!%]#,!#|b$!#?n,|!sX-!sw']Q9{!$8Z&]!%<_$3;!s[/}g03_ES9~!%^2$!#?J+S:0O6!${l&6\Q5Qf@Q9z!uI%!wg4Q!{K+2dQ6`Q6h!vw'^Q5_Q5aQ6_!vw%9z!${A,2dQ6cQ6g!t}'R!uv0O!uD2!${_$!us%8C!sF3Pf=!#6j&NQ8K!sE,L!uw'b!|G+5bO2Q8ff=!$Jn%8qQ8rf0Q5]Q1Ef!%]F$!%4K$f?f2f5f7O8!#5L-!s]'sQ8t!#hI2@!#Ct&?O2f?f5O!%T]/!#hF$!x-&Q5!$_s-:1Q6bO3e!$|m%Q6a!w;,fQ6R!w;4R!w;0eQ6f!#X}&q!vf/!$%O,:2Q8OQ6d!t#+2ZQ1q!t#31q!t#+!w?/!%#x&!s%+5c!$>{%3Q1fQ8C!#^p$70!$aM+!#S{%9!z|0!sn4!%G#'!$&a$>O2S:3O3S:4Q1ZQ9|!#`0':!#u{-:5!t>D6]!t>8!s~%2xQ3<!{q,!t3%!s{'9<!s{X!%QN$!sm,6UQ6MQ1u!t,$!su3!%'F$!u~/!%'R%O3S:6!vy$]O3S:7!sx$!}I$8!s{']!#I[$:9!s~'!st%!sG%:!t&&!s`'!s4&!sy&Q5jQ5fQ1Z!%'}'::!%+8$1f!s9,;!s9%6T!s9,<O6Q5hO6Q9}Q!~{$6Vf7!#3&+!%+c-!s$'Q1OQ6PQ1>Q!%+M-5n!#`_,@!#4<,:=O2S:!$u6%5p!$eS-f1!#fP$:?!$f0+!$kb0:@!$h#0f1!$k&,!%,/$O!%,3@!#ev2Q5rO3Q!%+b1!%+K-5v!u?-!&'--:AO2S:B!u?&x!te04!u?&!$2/'t!#ap-!zG%!sU0!u<-y!u<,!sI+[!tR-D!tR/D!sr'5{!sx05!tO&E!tO,C!tO>5!tO/|!vcB7!vc6}O3Q!%,G760!u1-F!u1/FO2S:G!tW%6!%,208!u4&H!u4,F!u4>8!u4-63!v[,64!sM09!s|&I!s|,G!s|>9!s|/5!v0@;!v0566O3Q!%--16!%}_0<!t^&J!t^,J!t^><!t^/9!y72Sf=!st&K!st,K!st>=!$tK-9fNf=!uX@?!uX6!%,g/P!%%v6!t;'?!tj&L!tj,M!~61M!tm2@!tm1Qf@!ug4A!sI1RfA!u6>C!u65!s?%0fS!#qg2!uK,T!uK?C!tN1UfDO2g06=YfEfUQ11fT!{T/NQ1tfS!s8,fRfAf=!%3Z$!$cwa!$c[D!$c<E!#X=E9!#SE%S:OQ4:!$c:M:!#S&&7BQ!$b{,Q4?O2Q4@O!$bs<:Q!$bs%VfHfM!$bs0!#pa2TO2S:R!w:/SQ!#p=4:R!#kW$:!wd-!#`j$9HQ!#oz9:!t%$UO!#oz,:UO3S:VQ!#ouF!#oY,9NQ9RQ:UQ:U!#Oa%:UO2O<fJO4Q:V!#n@:Q!#n;'YO2S:W!#n;-:W!#n;7[!uM&S:X!v~1Q9`Q!#e1&[!#e1&:Xf6fMfRf_!#e1<!s+$!#d~%!s+$!#dw,:T!#dw-!#dI1UO!#dI6:S!w=&eQ!w|,!#dD&!#vn$:NO2Q!#dG$!wt,3O6!%ub1!$,c4!%UJ,1O4!$5xZ!#^0D!#oZ%\Q48O3Q!$Aj&!#l_'!#]'A!$5c1!#^ja!t_19k!t_-!s<%9^!#^w$:Y!tmH:Y!#^r3!#^jLS:Z!we,1!$A&,0f!|~'!%r-$Ef!#^2$O2!sM01!~z%!{M%t!%tL/:!{@$EQ:[!#^H2!#^01S:\f0fUfVp,1KfK!$o81=!#8y;FQ94!%CM=V!#8}66:Q29fFf0O2S:]O!%CAFG!#:0<W!#:0<Gf!%C>HH!#=F5>O3Q!%>A1!s_5I!te=!%oC2:^!th/I!th'!sx3J!sx;1!%>085oQ29fJf1!#?w?L!$Z64:_!ty+\!sA3`!ty/]f!%C2:!si+3!si3!tj&wQ29fM!#fK+5z!#At$5!ty>P!vq=`!xX=a!ts661!#AC$8O2!%C>;S!t<=c!t<=df!%C>AR!s};9fb!{x8@Q29fcf9O2S:a!%C%,:af1Q6BfcfR!%B|0!tH$M!s+$!%BoC!s+$!%BhO!%Bc6!~i$Q!sL$Ri2]3R1!tS%]!%BXD^3R1!vJ%^!tT+!%B+>S!%BRGT!sLH!%CFM6!%CF>!#3$4CO3Q!%Br;O8!s=$Vf0O1i2_1s!v>$12_01021112Q1112Ji2`2s!vy%`i2a2Hm!s]$ai2b2H!&P]$bi2c2Hj!s2$ci2d3H16!s3$di2e3H15!s3$ei2f3H!w+&fi2g3H!%G@%gi2h3H!%Fx%hi2i2H!s?%ii2j4Hret!s4$!t/%!s@%!sl%!#^a$4Q1JQ2;!v2$!&R2NQ3vf=O1O!&R1'Q2=Q!&QT$2BQ2CQ2Ef0Q2F!%Er+2KQ2Q!%C+/2WQ2cQ2dQ2fQ2p!%>6/2e!%>6UQ4<Q!&0=2G!&0=2Q5WO7Q!%`2%6F!x7/Q6Gg00gfS:b!#Gp+>O!$A4-:cQ1w!$EHm!#?e+!$G#:!$X=$w!$G#+!s+$YS:d!#P4%!#Fi&!ti$O2S:e!#>R%e!s6$O2!#Il2!uN%?O2S:f!sY&g!uY/h!#?Q%!$;8,!s^-!#fl&S:i!s[/j!#hJ':bQ!s~$Q!tp1:g!te&g!te&g06?FQ:jQ1w!#K2/3vfDO1O1S:k!#K9&iO2S:l!#K9+1Q14fDO1!#K|,:lO3S:m!#KJJ:k!$;K0Q9c!s2%S:n!t'&O1S:oO1Q!$<0M9P!u4&Q:o!s^'!#R%'v!sa&:ng03EBS:pfD!u>'!$<f'DO1O2O<O<Q:lQ:!&&j&:lO2O<f6O4Q:mQ3?fEO1!xg'4fE!uw$!#M87DO2S:q!#M8/q!#M87F!xD+rO!$<J9!$gFF2!$-PN!#SmF!$+W&!$'oc_Q!$<%K!%:T=C!#K_D:O!t[B9!~W0!$_]S!%z;,3o!{w&4!$9g&!#lE%>Q7Df4!#Je+?Q4>!}4%4>!}4&!$%]EEf0!}g$r!yV&4fJO1Q:rf4f5f6!#Qu%Ci2k6__sat!#4M$ki2l!s6%1!s6$li2m!s6%2!s6$m!s+$!#S:%!$7;'!zF%:f!#W,1S:sQ9e!s>-!#Rq'!um$:sQ:hO3!#9Y%!#=`$B!&_%4:tQ1!%Xf+!sE5u!vv$!%X#&!#]i$2Lf!#iC%!s6&6Q9!#`q&!%Wq,!%Wg-@!#`S0vO!#`S00!%,X$!#f~'Q9:!sW1w!sW5pO!#ci&D!#Eg$!s$%S:x!u%,6!%^l$7!s2$!$LH$7!#G6;C!uu6yQ:uO3Q:x!#@y%8Q2XQ6xQ1kQ2xQ6u!#84-zO3S:{!#G5+:t!t#%Q:{!t$6|!uH1Q:{!%W_$:}fAO3S:~!sD4ZO2S;0Q:>O3S;1!sE4_O2S;!%nY%;!t&5fO2S;4Q:@O3S;5!sE4kO2S;!%]A,Q:!%Wh0;7O3S;8!s^4pO2S;9!wO$S;:Q29fBQ:{O2S;;O2S;<O2S;=O2S;>O2S;?O2S;@!%Wm'!v@+!%1?%wfB!&Cn%uQ4N!&ac2Q!&aK2Q:|!#A?%B!#A?2@f@!#A?,!$UL,f@O2S;A!s7$R!&_o/AO2S;B!$#''!#~d$;AO2Q6rf<!#\:'3eQ3ff0fBO1!#?Y,!#~B&3nQ!&Sj&Bp!&Sj$Bf9!#~30!sQ&6oQ!%Tm$!$5t'Bf4f9fI!%TmK!vZ%8z!%,v<93!zh&9!$+J,O3!zM4!ul,!$\&-0!&Fb3!t$,80Q4VQ81O3Q!&Eb2!sK-<!tM&88!|7-;C!tP6S;D!%Al/!tK4Q!&Eb$!&EH$81Q4YQ4`Q38Q!&E>-81!xG+Q4cQ8{!$+b1!sF-f0!sE/!x\%81!$/;$81Q1?O2Q4dQ81!$9['!%en$!$9[$9rQ!&D+,m!%9h182!&B}3!s@,!%UG3!up%!%UB'!sc4!%UBA7!%=Z&!$^q,8|!&AI%!%UQ4!%4w$_O2S;E!s_/Q8yf0!sW0S;F!sZ'aQ!s2%!$]=$5;!v=%78Q7;Q7<f!&>^,B!#:>$?Q7=fB!{P&7AQ!%OZ'Df6f;!%OZ;4z!uE$aO2Q!&6|$!&|b$6Q;E!}9$1SQ82!%|q$!wM%s!$2],!sC%2Z!$<2's!$<u$!$-O27~O2!$-O%!%OO382!%OO=82Q33Q84O3Q!%Nv3!z}3!sn3Q!%Nq'7LQ84Q7JQ7MQ38Q!%NC-83!z},7OQ8}!z^34O2!uz'Z!uz/!%My'!%Lu385!%Lu=85Q4_Q86O3Q!%L43!uG3!sn3Q!%L/'7ZQ86Q7VQ7[!uG$\!}F97]Q8~!uG36!uG&5!%Jp'CQ9t!$B4$!$A231!w~,!%IP287!%IP=87Q7bQ89O3Q!%H]3!}3&!%HX&!sn4Q!%HS$7gQ7hQ89Q7dQ7i!u]$!%Gm,88!u]-kQ91!u]39!u]&7!%GP'CQ9u!%G7,!%F338:!%F3@7pQ8:Q!%<F%u!%?h+!%E^&8:!%E^:!%ES3!uy&!%EN&8:!vD2Q!%EI,Q7uQ7vQ7wO=Q7|Q!%C=OE!$ps+CO1O1S;GO3!$pp%E!#@/%HO3!$pm+E!$pm2;IO!$7c&;H!$7c,;J!$pm-E!#@\%K!$5+$;LO3S;M!%@_'Q;M!%C-';M!tF&NO!%C-?2X!s\$!$q3%;O!#:u%;!$%n,S;PO3S;Q!#:x5R!#7%4D!%B3$;S!vU6!tz'f0Q!tf%!$qy4!sy48~!so>!v3%!t?%!$$7$!syG!%CL7!tj/J!soD!%CG-8~O2S;U!%CG2AO2S;VQ!%Bq&Q8EQ!%Ba-;V!xU/W!#Ea$XQ!%B1]BO2S;YO2S;Z!%B4XAQ!%A4-A!tn/[Q!%@T1!%@I';[O2S;\Q!%@D';\!%@D1!%EB-;]O!%@D0;[O!%@D0;]!%@D/Q!%@?$!sM$!$D{%_Q8df!&EV&DO2Q1EfC!$Ea$Dp,1KfCf6f9f;O8S;^!#<}/!%702;[!v;$8fQ;[!t+'gQ8hQ!s^1!sA'lQ!%/g4D!#Qj%fCO2fCf9O3S;_!tC0!%/g+;V!$Gt$A!$Gt-!t::sQ8tQ!sp6!$cN'!y/-;X!%#a<Q!%#\$;WO2Q!%#W$!z&$!%#W0!sD$!sU&{f<!%#W0;U!%#WOF!#5b+DO1O1!#5_'F!#4?%`!#5_-F!#5_1!#5\+`!%?I-!#5Y+F!#5Y%a!#5Y%bO3S;c!%#HD2XQ!sM$!#5>%d!#5>&a!#5>-eO3S;f!#JbH;O!t<;;O!%_36!%W'+;g!%#}+;g!$~{$;h!#3r3!#Ga/!t<4Q!%#x'96Q;hQ97Q38Q!%#T';LQ1!#Ga2;d!%#T'!#Ga2;T!sU/Q;b!#GW3i!#GW,!s2':B!s\,9=!s|3!$~|,:AO!$~|29>!sV,!$~rB:DO2S;j!#[b$;k!tj1L!#Hx';kQ!$~c-:q!#\E-PQ2@Q9E!$|8%L!#hI2!&5#$;l!#hI%1vQ!#dn%O2S;m!#hQ1H!#hQ/;mO3S;n!#hQJ;l!s?/!#hE$!tL&!#hEWHO1Q;!#hE>Q:pfH!u,'!#h@'HO!#h@&;mQ;!%bl&;mO2O<f:O4Q;nQ3?fI!#h@-I!uf$!$6^$!#h:$9!$=6-;p!#h@-;p!#h@49U!#`x1!$6U1!$7[=KO2S;!#iI/;!#iI8MO2S;!#cB$S;sO!$~p?1!$r839iQ9Y!$r$:i!$r$,y!$r$F!#jI2!''M-5O2f3!&d~,;tf2Q!%#0I!#jw[!$58$9^Q8VO3!#k&f!$~X%Y!sr4!tZF!$}z'8!yU%u!#j:&8O8!tca!'-G$!ub$;uQ46!ubL!%%uD!%%+[9_!%To:7O6!th-!%XOW!ug%!%NP'6!$qR\i2n4__x!$#e$!'&k$E!|E6!}'&1!&7`'!}?'f6O2S;v!~501RQ1Pf1!$qA%!#>%-!s?$5f4!$rN1;vQ10f6f!$P@%>Q9a!'X]$!sV%Q1?!sW-!s+D!$q|<n!#oW+IQ;sfM!$CR&!#3T$;r!#4]1f1f=f?fDfSO;!#Bx,!$Ci5i2o!%%z%!$D:$oi2p5cstr!#p=$!'=:$!$D1&;j!$C$%!$W=+!%$I?:B!#A3%wO2Q9hQ:!#E#&9mQ!$tE1EQ1Df7f<fKfL!$tED;w!$tE%7O3eQ;Kf<O6Q;TQ9pfE!#ac&;O!$mi'E!$ll>;LO!$ll6;J!s=6ZQ;IO!$ox6;H!s=6ZQ;G!$ox1O3S;x!$s{0;O!$s{'EQ;x!ta%!#Yo2;L!#Yo'!%w_1z!%ry$;y!#CR%;g!%s@$;!'2M&;gO!$sv0;yO!$jU&;!'2M&!x0%!#_p1;OQ;!#E~;;OQ7gQ;PO!&'F6!&N/,;{!#Ds,{!#Ds%|!#Ds7!#^$'!tG4g06?iQ7g!s%$LQ;PQ;|g06A\!%EU$CO!#[O+;K!#Cr%!#`O$;e!#[O1;PO!#Vv$O!#[O'!w=$!%{`:;!w#'}!w#'{!w#&~!w#'{!w#3}!w#,~!w#1!#\P0;QQ;~!#Hi8Q!t<&2!&?V,2!&?V%<0!v]7g02:5!v_'!t#3g06EB!'2g,o!%|O,o!%xS$!$zT%!'d{1KQ17Q!&-y0O1S<1!%J5+<!&4R$Q<0g06G5!wX%H!$s5&;HQ!#IV4fQ1p!#j9;E!#u$$<2!s_/Q;`!#I`1!t-'Y!t-4fF!t,=q!s{0!#W5$CO2!t&7PfB!xA$!#I\%!#Wy+qO2S<3!#IQ0!#IC%!#5k$!s]0C!#I|9!$ey+!%70'!%\Q~!%\QO!#=q\46!#=q1!%]<X!%]9<RQ1P!$P1,!#<LA!%]J=!#Z7'FO2Q1EfE!#Z7$Fp,1KfEf8f;f=!$xr0!#;-'<3Q8!$'y,!%[tj!vZ+!%[tB!#>%&!$;x0!tWg46!%[nH1E!uu,H!tW3O3O6Q;ZQ8f!#t,'!$|}&!w8%E!w8%D!sb%E!#tC%7f:f<!$}+LE!#@y&DO2fDf:O!$}+7!#3C%Y!}l$!#>m%<2f;O6Q;Hf=!sK0HQ<!#3;&eQ1SQ;Q!$-`$!#?#,!#>H+kQ;PO4Q;xO3S<4Q1p!#=h-Q!#pY'EQ<4!#>^$!#=h3H!#=h65TQ;~!%2e/<!&C:,<5Q25!#9l%2!&G32<5!#9l'25O!%2e7;R!'+p$!%2i';J!$`8/;SQ9pfD!#Ax&92!%2i'D!#Ao591!#Ao78~!#Ao78}!#Ao78{!#Ao78y!%2i2<6!t'%!#tA3!#yA+!u%%!#C{&DQ<6!%2fX:~Q;@!#:/+B!$24$<7!#92%1Nf0f!$,|'S<!#?`%fAQ<!ti$1NfAO2Q<7!yv$:}!%4C$!yW5:z!uq+9qQ9x!u]%9!%2l0;1Q;!#[r$NQ6s!tP-Q9;!tQ,:!#;T&!$/|+Q9|!sI-!#^G&>Q<:!#A?%:>!$&H$;!%_$-<;Q!%2X%!$8=+3S<<O6!$0Q&;0!%8i$<9!%8/$!wV36s!wV+2dQ;3Q;>!vi0_O2S<=Q!'/F15`Q<=!}M%!%7k%<9!%2u0;5Q;=!v#'t!v#/:v!u\2!&3T-8C!sF3!&0c/8K!sE,!%2u&:@O2Q8pQ8u!#hL'8GQ:@!%hu+Q;4!u{,!%:>&!%:'%2dQ;8Q;<!w8'z!ty0w!wz,>!wZ,!wz/!sI,!xB'7Q<>!#F;&7!wz%:!&ig,S<?!wz&!$8?-3S<@O6Q6uf9O6Q;6!t~,kQ:z!w{3:z!w{0:Q;;!w{0pO2S<AQ:2!s<'qQ!%3@$<Af8O6Q;9!w{,!#5`'!wS/29fC!#kJ4Q80!'4:%!%Bz%!%3>/8!%/2'O3Q1kQ;C!%113!{V%!t'?Q8JO3S<B!%3?18J!#rJ,<!t?M!ws%!t?7!t1%2xQ;B!#V90fQ!t-'!%3J-Q1k!t^$!t-Q!%3U&!sx+g!sx12xQ9!%=d,!vN57!u5A!$D2$!t-<f0!%4\0B!sl3!'ZH$8BO3S<DQ1Z!$@x$<E!xE$GO3S<F!#p0%:>!#Uq$<!s<$H!w=07!t&%!s<'!s4&!s`$<G!s4&!sy&!s4&!t:&!s4%!tS'!s4$!'\`$4NQ5efBO1!%4^$5iO6Q::O6Q:;O6Q!%4w+5fQ1k!%57&O6Q<?Q!|U$<;Q!#5Z$!|]%!#5a%!%tb&!%594:!%2@,5lf!&{Y%!s6&!%5C'9?!$L=&!%51-!%5#-!#7A,O!%'[21!$H?3?!sTA!$H<'29fDf!#|a'O!$k@>!$=|4!s?&0fE!#t&2Q!$h/$!$oy,!%%{-5tfE!u}0!%6%-E!#4}-I!v4+!vd-!%5t-D!u^>4!v43<I!sTA!v4/G!$lZ$!v4,!sQ+[Q!%4+&!%6:-!%60-E!t5>5!tc3:F!sTA!tc/H!#b<$!woB7!wo=I!wo:29fJ!$lx$S<J!wx6!%74/H!u#5!%7--!%6|-H!uR<!+@T,Q11f!w`-!v,>8!v,1Kf8!wh1!%7_-!%7U-!xf?9!wW311!%6M-!s`6rQ29fLf9!wOD;!wO=M!wO=Nf!$r_5!$Ni,!%8F-L!uO><!uO6M!w,H<!w,1Of<!w'/!tT&KQ!%6{3=!t@6N!t@H=!t@1P!%9L$O!'@O?!vy36<!vd/Rf!%7%:!%9D-O!tb;6V!u=1Q!u=H@!u=1S!%9t$!vU/6~!s~1R!s~HA!s~1TfA!v;::y!yx+U!yx=V!v:<88!#4H-N!ta>D!ta1WfD!u_1<!sB,X!#TO$!%%F;!x84!%#G0Zf!%<;=G!tU1[fHO2f]fIf[Q11fZ!u7,S<KQ1tfY!s8,fXfE!%<:3:PQ!%92'\fNfS!%92@ZO2S<!};-!#Jl&PQ14f_!%8W'9!$M+%!$'L6^!#dt$M!$'L+<L!$'L&<NO!$'L0^!$'L/<NO3S<O!$'LJ<M!$'L4!tL&P!$'LV^O1Q<P!$'LA^!u,'!$'L'^!yf$<O<Q<NQ<N!s?&<NO2O<fPO4Q<OQ3?!v\%!$'L&_O!$'L2!wF%]!|E/S<Q!$&J-<Q!$&J5!s\$_!s\/!$'ZQaO2S<R!t60R!$'Z7cO2S<!%:J$S<T!$'ZC!$']7!%vL+!%vC-!&'y99iO3!$+7-!%vjA;tf2!$'c/6O2!%ve0!'iq-!$oG_49!&'o+9[!$%{&XO2S<U!$'Yh!%wd$!$%t$<U!$%tN!&Yr]9O2S<V!+2^,!xa$W!#il'!$q3Z!#gED<!&,l'!sS@<V!sS$!t`+7!t`}!%x^+!$+_98!$+_/!#mUE!yE+48!x;+!%v}ani2q4__x!%,K$q!s+$!$+W7!#7k&9c!$ss%5!#;F$RQ1Pf2Q1!$;c'f6f5O!&-i67!~}$f7f6!#;]&;v!+]}$!$+=&!s~$6O!+2b'!$+;]q!$+A-<Tfc!$+A0<S!#5D1Q14fgO1f8fSfUfZfiO<!#;',!%I3:!&LW$!$+4011Q1DQ<K!%H>'!#<`+!%H>+:ZQ:\f0f[f\p,1KfQ!$ag1>!#>Z;J!#>Z5`O3Q!#Kj'!%A_>K!#HL<]!#AR<Kf!%A_HL!t+=^!t+=_!#@Z6!t&4M!t&=_!t&=Mf!%B#9N!su;1!%?-8!%B#$N!%B#AP!$Xi4<X!tv+b!tv=cf!%A|:!sf+3!sf9!%A|$Q!%A|2R!%A|?T!vk=f!ts=gf!%A|:U!%A|?W!t<=i!t<=jf!%A|AV!s};9fh!s}7!%A|$if9O2S<Y!%A|,<Y!%A|$ifV!%A|~!%A|Tr3R!%=c%r!%A|Ds3R!%>'%s!%@bG!%BJ~!%BJc:x!%BJ=!yd<D!yd=E!zz3!#9?,8eO8i2t2HM!wE$ti2u3HM!${B$!%+K$Vf0O1!%C%8!sL$`!sL$!+Z&$!+]8$!%8]$d!s+$e!s+$f!s+$g!s+$h!s+$!%CG$!%B8;i2v2IH!s2$v!s+$5f0!zR&5i2w2Hs!tJ$wi2x3HKL!s3$xo").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma memchr0_run : forall regs (ret : word),
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 10 = s -> getr regs 11 = Z_to_bv 64 0 -> getr regs 12 = Z_to_bv 64 n ->
    exists regs',
      msteps (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs (0x21990 : word) mem rom) (mkst regs' ret mem rom)
      /\ getr regs' 10 = at_ s K /\ keeps_cs regs regs'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U9Memchr ()) [] "#&2Hp%1p%2p%3p%4p%5p%6p%7p%8p'2g00<jg0057S10g00=VS11g005US12g002oS13O1O1S14O1S15g004TS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g00>;f0O1g009kS1>!s:%?ZS1?f2g00A:S1@Q!tA$2QS1A!t+$g00A]S1Bg01IfS1CQ15Q!sA&O2dO3O2f1O3Q!st$Q1?f3Q!sj$!sJ$2Q14!t]%DQ1BQ!sc&D!s^$S1EO2p,1s!sc/4!sc-1!sc+F!sc-F!sc&GO2g00CUS1HQ1;g00;mS1IO2S1J!sw/5!t\12!s}$!vR&KO1S1LO1S1M!t/-M!t/&NO2Q!t&$p,1nO2S1OO3g0000g001XS1Pg0024S1Qp,1K!v0,g003TS1Rg0044Q!w}&8O1O1p,3bufO2S1SO1S1TO2g05FQ!uy$1g007hS1UQ1PQ1Ig00;CS1V!tL%sO2S1WO2S1Xg00H;S1YQ1Wg00HW!uN'!uH&Z!s6$!xi$[O2S1\O2S1]O2g01T0S1^Q1<p,1s!v:$!v@'9!v@'DQ1BO3S1_O2S1`f0O3i201spB0120f4g00B9S1a!sg%!w0$bg06J[!u7%O6!sy,8Q1_O2Q1b!vP$gfQ1!tw%!z^$cQ1Bg00ZHS1dg00ZdS1eg00[DS1f!u~$\0S1gQ!s3'PS1hg00:ES1i!s8%nS1jQ!s3&`:S1kg00^0S1l!s;'^[S1mg00_:S1nQ1ng00_ZS1og00`^S1pQ1ig00aIS1qQ1i!uB&rg00hMS1sQ!s<&cO2S1tO4g00bSS1uO7g00c3Q!t6&Q1oO2S1vg00cUf0!|N$dGS1wg00daS1xg00eAS1yO2S1z!v:$!s9$af0f2O2Q1yO3dg00fM!tR%f1O3O4S1{i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1YQ1I!t}$f0i247__arith!sD$4i257liafas!sU%5O3Q!y{-:cS1|!wd$!ud$}O2S1~!sx$}!s9%20!yS$7L!s8$I!s3%lS21!uG$i!s<&3S22g018LS23Q22O1S24O2Q21Q22Q24g00I4S25Q1=!s%$Ug00INS26g00K0g00KiS27g00N5p,4RCa1!x5$OU!s4/Q4!s4+O4S28g00RSS29g00T3S2:f=!{-$;!~H-!~N+!s/+!s229O1!s$,S2;O1S2<!s2%=O1S2>!sB'!|$%2?p,3memp,3romO5S2@Q29Q2:f0f<!sA1!w,&!{w'0!{w$S2AQ!|N%p,1KO2S2!s|$Cg00URS2Df=f0O2O2O2i265regs'!}3$6O2f0Q22g039\S2EQ28Q2@Q1=!tL'!up41!s+02;!u^/!uV%F!uI&G!uI3Hi271r!tF$7!wt%!u=0@!#8M,!si&IO2f=O3S2J!sS,2A!~\$S2K!sg9!tM'LO2Q1JO3S2M!sO9M!sO&NO2Q1OO3S2O!ta<!xF+!#5d$2PO1S2QO1S2R!sl&S!#7z&!#7V+S2TO3Q2Df>f0O2S2U!wH%O2O2S2V!u~,!xW'=!vO1i282r2!sM$8S2W!vP&2CQ2UO!s=+Xg018eS2Y!{h+Q26!x4$!s{$>Q!yp5ZQ2HO3Q2VO2i292r1!sr$9g019?S2[Q!s%$f=Q2L!v^&\!#<$0KO1S2]O1S2^!ur&_g05XAS2`Q1?f=!zO&aQ1AQ!vG%bO2S2cO3Q2SQ2TO3S2dg01G<S2e!t|'!{U&Q2dQ!yO5f!{Z1!sK$IO2S2gf<O3S2h!sD3!tP%i!y?&j!sc4LO2S2k!uU&l!sE4NO2S2m!y'&n!sE4SO2S2o!u@&pQ2Df=Q2dO2S2qO2S2rO2S2sO2S2tO2S2uO2g01GWS2v!u`1[f=Q1GQ!vT'!tc%w!w+'!s%-!vc%x!|r/yO2S2zO3!}U6!#3a+S2{!#?c&;Q2{!#?c$2|!v|3}Q2fQ1wg01KkQ1<O1S2~g0149S30!s6$O2S31g05dUS32!u1$8f=!yo2g06L8Q1G!s%$@Q10Q1LO1S33Q2y!tS&!s2$!tS$Q2zQ2|g06MkQ1wQ1xg01Q]S34O2S35g06O^Q35!sA$<Q2z!v_$VfS36Q16f0O1Q16f1O1!w_'6f2O1f1f0!#B|%iQ1Vf3!#;Q$Vf3f1O2O3S37pB1000!sI,2f1!sI%2f0O2!sc&6f3O1!sA$3!sV%S38Q37!sB&4O1!t$$!sB&g01WDf2!tJ%f0n20010!s#$12!s-%0i2:2b!}e%:i2;2b!|}%;i2<1n!s1$<S39Q!uR438pB112:!s+$;!s+$<S3:f0Q1;g01JIS3;Q2?!xi$7O1S3<O2S3!#:H&!xh$O3S3>!vd$i!xm$!up+Q1;Q3=!ur$!s1$>O2O3dO4i2=1HpB212=OBS3?Q1^!{]$J!wN$!#3]+Q2[f>Q2LQ2`f0!xC$O3Q3>!yo23!{P,!#3Z%>!#3Z'3AQ2_!{a&>!}e%3BQ2bO2S3CO3S3D!#32'3E!~p53FO3i2>1b!v_$>Q39Q!v9&Q1J!s}$J!te$S3G!uv&1I!uv21JO2S3H!uy'G!uy&!ut%S3I!~Q'JQ3GO3S3Jg01WhS3K!v0<?Q2L!zB$!v$5L!v$3?!v$'!u},?!u}&M!u}&NO3S3O!u},P!u}4O3!uu&!#3`%!t1$3A!tN6Q!tN,3A!#7t%2^!#K`+2^!~{%3RQ3C!#3\5!#3_$=O1S3S!#3d'3T!#3d+3T!sg&U!tI3VQ3FQ31Q!#3@&!to5g06QQQ3RQ1EQ1@Q33Q2b!#39,b!#39$3CQ3Ug06SDQ35g06U7Q35!z_&3BQ!#K='2`f0g02EcS3WQ33!sx/O3O2O2Q3N!vW+!#3h$3CO2Q1?!v9$_O2g01jPS3Xf>g00leS3Yg01hnQ16Q15O1S3ZQ1!|{$[g01iNS3\Q!s9$!xA&4Q1eQ3[O1O3S3]Q1_Q31O4O6!zc/3;Q3>Q!}i%^!w4&!vm$O3S3_!zq&3T!}i3^!}i,_!zn0OBS3`!xu1DQ3_!wR3a!sC&1xQ1=g01I9Q1!#Q|&2R!x}-R!x<&b!#>8&I!#Q|,I!sC&cO3Q3D!yj$DQ3bg05kXS3d!vh$DQ3c!vs&DQ1NO2O2O3n!#5s&20101!u{$U!u{&e!ty3f!yM%g05m:!yO$7!s{$U!yO2VjS3gQ3bQ3cQ1Ng06X]!#9H']NQ3g!#S>$6ZPO=S3h!#3//!#<$3!{B/i!wS&j!tu$_!tu&k!wa'i!wa3j!wa,k!#3Q1l!#3Q&!xU%i!|D-i!{B&eO3S3mQ!#3c$3j!#3c4!#3=%@!#3=4@!#3=%n!#3=%oO3S3pQ2SQ!wQ&p!x2/O3S3q!w_&p!#@w$3rO2O3f0!wH3s!#3:,p!#45+t!#745u!|_,!#9#$?f?Q3qO2S3v!uB6!tm'f0Q!tK%Q3j!sy3wQ!s|9!u%%x!s|>!v3%!tL%y!#=o%!t-5z!t-6J!tzA!s~$!tN%{!s|:|!s|-g0648S3}!xA$dQ1JQ3xO2S3~Q2T!t@'O!#4f+!sI$f0O2!w-$!si%S40!sP$xg03\gS41Q!#:O'1OO2S42O2S43!~-$!yy%xQ1<f0!t0$J!|}-000!s}04!s}$i!y&$i!sb/Q41f0Q42!tU$!sj9i2?1z!so$?S4!#7$$ip,1n!sp5Q1I!uG&!t\>?S46!u[%Q1yQ44!#C|&TO2S47!sl%!#^e%48g064TS49!t7$xQ48Q1yO3S4:!#WQ$!sN';!#C@%4<Q4;Q4:!s5'=g03]D!sO->g01TNQ1SO1S4?!#Wb$Q1!tI$@g00kCQ1QQ1W!#SZ%4A!#W`$4B!sP&4AO2!s['!s?$C!#XM'GAQ!sU&O2!tM%!tS'Dg01U3Q1ZQ1[O2S4E!#Y]&Z!ss,[O2!s<'\O2S4F!si1G!sN'ZO2S4HQ1dg01U[!sz%!#F8$!#EQ$@2Ha!w+$@S4IQ!sP$!sa'\!tf-!sF$JQ1Bi2A7__sat65pB212Ai2B!s7&6!s7$Bi2C!s7&7!s7$Ci2D4cstr!s4$DS4K!t2$iQ1iQ3YQ1fg00mES4Lg00n1S4MQ1ig010BS4N!s1&kS4OQ4Og00W[S4PO1O1S4QO2S4RQ!sV$Q!sQ$Q4OQ!sD$2!s6'PO2S4SO3O3g011JS4TO2Q1eQ1fO1O3S4UQ!#`{'126S4V!tf$hQ1iO1f1Q!s6$g012TS4WQ1if!|\$Xf2!sJ'O4O4S4YQ!#aJ'132S4Z!#`5+mQ1n!s%$oQ1k!s=9!#aH$16FS4[!s1%3VS4\!tX$4O2S4]Q1t!u7$V?S4^Q!sA&3O2S4_O4Q1uO7S4`Q30Q1nO1Q!tMVQ1rQ4^Q4]!su+a!su+!s^C1sQ!tU+O8O8S4bQ1vQ1{!#ay$!#am$!#ad$i2E4__x!#LM$Ei2F4__x!#Lg$F!y#&1PQ1Qf1!|;&cf0O2S4!zP&!wD%e!{]%f!|D2!zb$E!s+$Ff0p,1Kp,1np,3HK!s+%0O4S4f!#bw&G;!#bw%_de!#ca$GO4O6Q42g03]dS4gp,1nQ!zj/!yC,Q!x`,!w4;!wVE!w%N4^!w%,S4h!w+%i!w+;!v|%!vt04dQ4eQ4e!vO;Q!v7'!v$%!um-!|9%!uo,!{l$1O2S4j!uyC!uL@4_Q1sg03C1!t5$!#ik$ZO2Q1;O3S4k!ud+l!vf,lO8!ujA!sk$Yf0!#5i%mQ1Yf1!s3&n!ul/!y7$np,4Hn64O2!ur/S4oO3O6Q3HQ4g!#FT&d!v#4!~^&!uz+!x1F1r!uK+p!u>;!#6y&IO2S4qf0!th-5!tXj1sQ!v}+!tU<4F!tJ1O3S4r!#ps+!#=T$3!#=M;S4seg03[FQ1J!#?n%tg064o!s6,u!st+!#A0$1O!#@f%S4veQ3xf9O6O4!#Np&TQ3~O3S4w!#G#%2TQ!#G#:A!#G#4!#Ns$S4x!#G#$4yO3S4zQ2S!#T:$!#C&24{!sz,!sM$!tf&|!#SeIt!sy6}!sC,!#Yu%F!#__,!#yM%4~!s]1Q3uQ31g045`!#Rx&!t&3g06\CS50Q3RQ3c!#_>%2]O1S51!#L$+2Q!#K{%52!tD&51Q52!tD%53Q4~g06^6S54!#S@$_iS5!#S@'o!#EX&xg02A7S56f0Q1?Q4|Q3qO2O2S57Q1y!#GQ13y!s]+Q56Q4yf0O2S58!sP-S59!#G~+!s2,b!s_0!#\-$bO2S5:!#Z0$5;!t<3iQ1|!#Be$!|H%5<!#96$5=!sB$!u1&]8S5>f0Q3HO2S5?!sk,?!#Fi3xQ5>Q5=!u%%@!sP0!#:D$U!sM+f1!sL%A!sL$!#OX$!#aR$S5B!#b,-!#a8$S5C!sa,2f1O2S5D!t/&1000S5EQ5B!sI,3f!w#$F!sI-g02]U!tE%!#b-:H1m!t~$H!s+$<!u+&5!#8<$H!#a`$f0Q5=!uj$!us%W!us'iQ1|f0!v`&G!#v`$5!sp%?S5If4Q5<g06a\Q1WO1S5JO6O3pB212=Q3HQ!#3-$V!{>$`Q1b!x'&KO2S5Lg06;lQ1I!#9X=!#9NBg014[S5M!#<C8hQ4lO7!#9&'!sM:!#<_F[Q!#:E%rO3S5N!#60'!sa?5N!#6]/O7!#:PG!#{X%!y^%OQ4mO2!s;+!#AD%!{<$P!#Ii$5PQ1\!#JS/12Ef0Q1Wf:!#:j0O2S5Q!#6f%!|[$5K!|Q&R!yf$eQ3nf7O6Q3yg03ncS5Sf@!$&'$?Q3t!#S$$5TQ3Xf@Q3YQ3[Q!#]`+SQ2TO4S5U!s@4_Q3oO4Q3]O3O3S5VQ3qQ31O4S5W!t%+2_O2S5Xg01gCS5Yf@Q5V!s`%!#lE%2~g01inS5!sz$3oO2O2O6S5[!#^e/g02DCQ3jQ3WQ51Q1@!#5/$!#`X'S5\Q2!#f_&2F!#Z115\!#Z1'2!#f\0O@g031FS5]Q28Q3uO2O7!#TQ&{O2S5^f0O6!{['vQ5Sf?!vW+O!#UY$5_Q3Xf?!v=7N!v=&S5`Q2N!v;&a!se+!w>%b!se%5`!v^,cO6Q3k!tI,O7O7Q3G!tZ-2wf8O6O7Q2eQ2hQ2u!#Xh+=!#uh$5d!#6^&<f0f=!#73+e!sQ%f<Q5e!#Si$f<O2Q5df:O6S5fQ2gQ3Xf=!uG&!xg82c!xg-gQ2I!#c`&2eQ2jQ2t!t]&2a!tS-Q1b!tT,h!#8U+5h!#U@%1bO2Q2af4O6S5iQ2i!tV%5g!#di,2eQ2lQ2s!#9H+!t//J!t/,j!s{'!{o$kQ2kQ5Y!st%2L!xO$!z>&Q!z9%1J!y_%lO6!t5&nQ2r!vu0!x\$m!t?0O!t?,n!sR'OQ5n!tK'OO2Q5mf7O6S5oQ2m!uH+!x}&!t9&pQ2q!vQ'T!t//!#ZI,5pQ47Q2o!u=,SQ2T!u=32T!u=%q!u=$!#<Y-2Df>!#Au%!#q&$5:!#|v,5r!$#0%>g032hS5sf=!sT$\!sQ$KO3S5t!tA&!sB%!s?&!s4$!#~b&g034Tf=O1g036AS5uQ2Lg0380S5vQ1zO3O6Q5u!s_$!s60S!s6,S5w!xr&O4!s$/Q1=Q2V!$&u/1!{P$f>O3S5x!s@21_O2S5y!#~6$5z!s^3!$+A'5{!sA3!$+3'5|!sA3S!#F:%Q2Df?!#=k$}!$'N&Q!$3A,!$&W/3!#D}3!s?&0f@!#Dm15~!$$m$2CQ2DfA!$0w$S60!$'k&O2f0!t_,3!uu%@O3S61!ty04!uu%6!$:|$S6!$2F04!uu-64!sA3!uu+65!sA3!uu/Bf4O2S66!uu+!sR/5!tN&7!tN&8!sD2!tN-9!sA3!tN,:!sA3!tN/Cf5O2S6;!wCB7!wC=D!wC26<!wC/E!wC'=!wC97!uY&>!uY&?!t{08!uY/@!sA3!uY,A!sA3!uY/Ff8O2S6B!w#69!t-/C!sA3!t-,D!sA3!t-/Gf9O2S6E!v_@;!v_=H!v_3F!v_/I!v_'G!v_9;!u9/H!tv0<!u9/I!sA3!u9/Jf<O2S6J!v?15!$1#%6!$7~0=!sb1Kf=O2S6L!us>?!us=L!us3M!us/M!us'N!us63x!tm&!$8s0@!tm1Nf@O2S6P!xh2A!sL1OfAO2S6Q!u9<C!u9=P!u93R!u9/Q!u9'S!x-9C!tW1RfDO2S6Tg06=YfEfR!#jz%fQfAf=f9f5f1!#J+]Q4h!#IcB4pQ4h!#HYH5!w@$4q!#H_%1O!#H43!#b7$3HK0!#[}16U!#M_+5IfFQ5<Q5JO6!#ay/!uU4VQ1iQ4Xf!#Ze'O4!#_=`!#gB$!$Mj%2S6V!#KW/S6W!#gM_!#M'+tO3Q4^Q6V!#M-&!#N0^!#in&5cS6X!#N5,!t566W!#h4$!#d'NnQ1PQ4cf!~j'PQ1Qg00G^S6Yf2!$1n%cO2f3O2Q1Yf3!#Mv2!#h,6n!xx%4Hn64!#h4$!#JZ%!y#+ZO=!}4<FQ4~Q1<e!}8:S!#\U2!~I00Q1EO2Q2BO3S6[!#8`$!$HI%!uo$6!#4h=G!~U=T!~U3\!~U/G!t11!t/<H!t/=U!uL7!t+%V!t+0!#3X%!t&4I!t&=V!t&46G!x]%!sg/J!sg;1fW!w9=5y!w2&]!#9Q$1!#;_?L!$%446^!tv+Y!sA3_!u}/Z!#6Z&`!v$0!t,%!sl+3!sl3!t{/6!y/'a!#9f$4!#;I067!sE&b!#9B$5!u@>P!w5=]!u=3c!u=/^!u='d!#8q56>!tP&e!#9D$8O2Q!$Jz:S!tP=`!yc=a!yc1f9Q!$I{+!sd$R!s};9f_!vx=1`!u/&fQ2Df`!#A[$gO2f5Q2eQ6fQ6gf1g03CTS6hf`fRf9f=f0O5!#Kn$i2I2K!ta%Ii2J3A10!s3$J!#`Y$!#`W'1012!#``%!sF$=i2K3RUN!s3$K!sS'1!sS:!ui&!sL$i2L1xn201!sQ,12L000i2M1epB212Mi2N2KC!s\$Ni2O3R14!s3$O!tdEP3R1!uF%P!sS+1!sS;Q3R1!#xF$Q!sSER3R!v;&R!sSES2R!t#%S!sRC!s+$9Q!#P>$!{[;2!z1=!$RE26i!z4/@!{['j!{[,!#92,9eO8i2T3Hal!sD$Tf0O1Q24Q!$X`I!$X]'!$[%$6kO1S6l!$9D'6m!$6y$6n!ts3o!t=$!$X\&!$X5$!$X#$!$W\$!$W9<2xO1S6p!t#&qO2!$[F%Q1QQ1I!$W'+O2S6r!#:B4!$U#'9O1S6s!sm&t!#DJ'!$WR,O2S6u!tv&2WQ2X!~p7ZQ6oO3Q6u!v~&9!#rR&dQ6qQ3;Q!$Uf$!#A0&vO3S6w!tU&!tM$!$?D%6s!#o^$6x!#X0$6yQ!$U{46yQ!vi5z!u[1Q6y!#Sp$<!s>5!$gi'!sW4!#LK&!s?4!#LI&!s?3!w@$!w#3!s?$!vj,Df=Q6y!vo/O2Q!$Ud+}Q6zQ31Q!$N-7!$M[13E!vm&3B!xQ-3Q!vM&!v56{!#qC'3IQ3JQ!$L/4!$Kd13P!t1'M!t1H!#ve13QQ3VQ6{!uH$!$Ej&3aQ3f!s;'hQ3lQ!$@|7!$?Z-2[Q3t!tX'n!yR/|O3S6}!t^'S6~!ul570!#uG2!$?n,3wQ!sF5!$?8,3z!sF5!vN0|!sF/!$=w%!$=l0!$=N&Q43Q!$<[-!$;v/!$;>147Q48Q49Q4<Q4=Q4>!#Kc$p-0!#Kf&!$-d0!#Kd$!$5&/3!$+1%3O2S71O4f!#L3,3!$5+/72!#r#C0]LS73!#LT[KO2S74g00alS75!$&>+O6S76!#LVB!#rx\74!t6&g015?S77!sX7f5O6S78O7S79!tY,b!#L%Ji2U4__x!s:%Ui2V4__p!#;,$V!wu01!#yf$Q1IO3g00flS7!$?r&7;Q!#L\%I!wu%<f4O2S7=!$5{%3!#Lc$2O2S7>!sN&!sG$?!$5x%4!#Lq3!#L}7!s+$U!s+$Vf0Q20Q1}!$6>&f4f7!$6B/8S7@!#M=-!$63%Q!$6--!zN;!yhDQ!xeE!wT/i!wTK!wL%!wD%S7A!tn07;Q7=Q7>Q7?Q7?!vNSS7BQ!v/1Q!$3F,rO6Q4seQ4tQ4uO6Q!$/@/!$/27!$-9-2[Q4|!#55%4x!#55,7C!#6jL!$-74!$ZQ/2Q6kO1S7D!#?o'7E!$-V+7E!#<X$7F!#B0170Q31g03gaS7G!$-Y:Q!$-T'53Q7FQ54Q35Q!$,n6Q57Q34!#ow'7H!sI'!$,Z-8!sI0I!#6t+!s2,!$,P-;!sU-!#6\%!$+},Q5?!sF,?S7J!#7#+!sI,@!sI-!yG'U!sC'A!sC$Q23Q5BO1S7K!y?%!s7$CO1!sM'D!sj&!~0%LQ7K!s@'F!s@-g03;F!$+A@W1y!tX$W!s+$LS7M!{#'L!zI$W!s+$LS7N!$+G723Q5HO!#40$?f4!#]t&O!$+#25LQ!$#Y-R!ts$!$#N,Q!$#I'5TQ5WO6Q5XQ!#}k1Q3;Q3j!$X^$7O!z5&!yn$O3S7P!#}d%7EO!#}d07OO!#}d&7P!#}d1!$6_27P!#IZ6!{K71Q!{C/Q!{C-Q!{C&R!{C7Q!{>/!t<1g06b=Q1N!$6n%!$6f/]!t7'S!$6f+7S!$Za$7Rg06d0!$6`$ec!{J'{Q!{V96!#g<%NO2f0O2!{d0T!{d-!$V$4xQ!$7I$J!s\0!#?=,!{U9>p,1n!t91?Q7MQ7N!#^o$!$1m'!#8-~!#8--!$H$e!#@+W_Q!#?t-S7UO6O8!s$%!#9dR!#9a;!#>6$4Q1IO3Q!#>1&!#=Dc6f9!#=D0!#=A/!~J3!#=M1Q7AQ7B!sz45f8!sz=!#;4&!zr,O!z6,eQ3{f:!sD/3{!sD0!#3T5!$2|%NO2!$3|$5V!$&0,!#3i07P!#3i%V!#3i&Q!#3i%W!#3i&Q!#3i2V!#3i+W!#3iBW!#3i7!#K;$!#QL%p!#QL,p!#3U%XQ6|O!$p-6!#UD,7Y!#46,Y!s_&Z!#<S82FKS7[!#4;,W!#4;1gVQ7X!$p$+1!%/E'!$p,%1!%@},S7\Q6|Q7Zg06iI!#49$k<!$p5,n!#3K&<Q3;f0Q!$p0-!t$,!$6[%7]Q7C!#3f+wQ1<Q6|O!$gb$t!#SJ$!x4'!$oK:7W!x4&!$oK&!v:$O3S7!$oK&7Y!x43!$oK+7!$oK2!x406}Q7_!x486~!t<&6m!wP,6m!vB&`!#8`8!wK'!s}4g06loQ6xQ3cQ7\Q2TQ7`g06nb!w#$70U!w#-!#81'<Q7]Q2!$1}+7a!#7{,a!vD/2TQ3;Q1J!#D1-b!v;&!s9+!v@02T!v@,b!v@0!tI&2TQ7bO3!#EX+!$3K$7b!$:u-!}U-1?Q6}Q3q!x?'!$8H16qQ6|O4Q5VO3!$:L&!xX5!$p1%7cQ6!$5^$i!w9$!xJ1c!u0+6n!xJ3!$<|$!}>+6}Q6t!#G+92O7!s$%Q!$=A;5_Q5aO6Q5bQ!$<GQ1!#Zc&2[Q6w!tS'S7!%3:%7e!#\@37!%37%7f!$,,$7g!sE32LO2S7h!$%n$7i!sE4NO2S7j!$#G$7k!sE36qO2S7lQ6rO3S7m!sE4tO2S7n!tu&o!#\^$7dO2S7pO2S7!sd$rO2S7sO2S7tO2!zJ&5dQ5eQ5fQ7e!$>:-!xg,!uq$4!x~7vO4Q5gO3O3S7u!$>H07gQ7!$>H,5hQ5iQ7f!t0%7u!$=l07iQ7!$=l,5jQ5kQ7h!$;4$7u!$=K+!$=8+7kQ7!$=8&5mQ5nQ5oQ7j!t-+!$<R/7mQ7!$<R&6vQ1!$<R+6r!}S,v!tP'!#K&'!#5w%!}J-w!sX-!sw'rQ7v!#5p&rO2!~#$b!s[/xg03_E!%K]%!s?+3S7yO6!$;6%Q7l!ud+!vx$!$=r26vO2O2!ut+oQ7p!v|'!~8+n!si,t!$>]%!$>J@5rQ6qQ7wO3!{G'!#f6%!uR-!sX1!$?&/K!$?&+Q6qf0!sm6!$?1'[Q!$?%&O3S7z!u[$r!sW'!sM%!s<'Q5wQ5!u}$!$>g/6t!s6-7xQ!v\-!$>l0!$>n$6uQ1UQ!$>Z$!$>B$!$>,$!$=p3!#f:7f1!#f9,!$>#+!#w0=!#4O4Q5~O3Q!$=X1!$=D$!$=+$!$<o$!$<Z3!t_94!t_-!$<i+O2!si$8!s+$9!s+$!$<%2!su95!su/;!uTD7!uT56<O3Q!$;i1!$;Q$!$;<$!$;#3!tW98!tW/B!uL0C!s+$!$:f2!sm99!sm/E!uDB;!uD6FO!$#v$!uD/H!tO$!$9|2!tO9<!tO/J!u<-!$:#2!se9=!se/L!u4@?!u46MO3Q!$9g1!$9Y3!tG9@!tG/PO!$?T2A!s]:A!s]/Q!t|>C!t|6RO3Q!$9R<!t?9D!t?/T!tt2E!#pw0SfE!t`>G!t`6!$/n/U!$-h6!t9'G!t91VfHO2g072Hg03?<S7{Q6YQ2bQ1}O2S7|O1S7}fIfV!$;Z&UfE!$;\,!$9I-1!$`&'RQ7}O1S7~!sr&5GO2!#T]&g03?\!sO&7~Q7|O!$bp%g03@GS80Q1IQ7|O2S81!sD$S82g00i[!#Q[&>!#Rs%if!#|b$L!s9-!%\g$j@Q5C!#\7%!#\z%Q7~Q81g00j^S83g00<KS84!sy'!u%$1R!sz0!s1,84!#FG&Rf0O1!vu&LQ7}Q81Q83Q1iQ!sr+7{!sl0R!sC$0!$^y%!s<%g03@dQ7|Q7|!#J]&!ue$5O<O<!s>&85O<Q4?Q4@g03AQ!v2'g03B3S86!yS$Y!vH,7Q8!$90+7|!%Cn-81Q1I!%>2%8!vB$4BQ4Dg00l4!%]/&Q1XQ4CQ1~!#U$-Q4EQ4GQ4IQ4Jp-0!#U}/3YQ1fQ4L!%$h3!s%+!$l<&88!%$z$!%%h$0nZ!s-%oC!s-&d!#J:&!sj%88O2S89O3Q4SO3S8:O3Q4TO2!t@389!tI'R!sP$!sM48:Q!%&#0!sJ$!#s}671!%%b-!$@uMg03BM!#rWN78!#ZtF!$?E$!$ye$2bO2Q6VO3S8;!#[2&8<O7!#saW8;!$x1/Q7U!#Ja$!#^+A!#]5U6V!#]5/O!#v$}!$BU+!t`C1sQ1t!$il'!t`}!#y0%7O2!w/+!#we86O6!tV-8<!#`OZi2X4__p!#3d$X!}a386Q1Uf!$rT&0!#78$f1O2S8=O3!#3;'8=!#3;,f0!#3:+!#x1$7<!$EL%cO!$Ey,If5O2f7!s]+4!t+&5O!%Ur'!#a`L!s+$Xf0Q1]Q87Q1WQ1}f5f6fRfUfWO9!#`b,B!s+$Ci2Y!%7+%!#a#$Yi2Z!s7&!sT%Zi2[3z!%7l%[i2\3H!s3&\!s+$DO!#m|'Q6ZO?!#<a;JQ7`!$G2=!$Bw7!$Fu$Jf!$FuJK!#=m4!t-'X!t-7!#>&$Kf!$FrHL!#>s5_O3Q!$CM1!s_5M!te=Z!te46NO!$FO3N!sg;1f[!vV8]!$C}$!$FA@P!$/U48>Q6cO3Q!$CY1!s\%8>!#LV&!$DG2!tD&a!$Cq$!$Eb'!$ET$R!$ET?T!v:=a!wy=b!#B}5!$E@$U!$E@?W!t<=d!t<=ef!$E@AV!s};9fc!vH8fQ2Dfdf9O2S8?!$E2,8?f1Q6hfdfV!$E,0!tH$I!s+$!$DxC!s+$!$DqO!$Dl6!~<$M!sL$Ni2]3R16!s3$]!$DaD^3R15!s3$^!$C3GP!sLHQ!sLHR!sLH!$DsM6u!$Ds=!~o5iO3Q!$DJ=!s=$Tf0O1!v_$1!vd$21112M1112<i2_2s!wB%_i2`2HM!s2$`i2a3H1!s?%ai2b2Hs!s2$bi2c3HKL!s3$ci2d3H!$H|%di2e3H!$H\%e!s+$ai2f2H!s8%fi2g4Hret!s4$gi2h3!s3'hi2i4reg!&&4$io").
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
    msteps (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs (0x21990 : word) mem rom) (mkst regs' ret mem rom)
    /\ keeps_cs regs regs'
    /\ getr regs' 10 = Z_to_bv 64 (bv_unsigned s + K).
Proof.
  intros mem s buf K n rom regs ret HOK Hret H1 H10 H11 H12.
  destruct (memchr0_run mem s buf K n rom HOK regs ret Hret H1 H10 H11 H12) as (r & RUN & A10 & KC).
  exists r. split; [exact RUN | split; [exact KC | exact A10]].
Qed.
