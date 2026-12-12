(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB KitB WalkB RtCalleesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import KitBW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteContractsB GzWriteCallsB GzDeflCallsB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzU Require Import UTrap.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_PGzclose_wB () := KReplay.lz_vm "#$Z~K47Corelib4Init5Logic2or02I!s@8eq00!s@,7Numbers7BinNums1Z00K!sD?2!sD=8positive!sKI1!sKG3C46Stdlib5Lists4List2In!ul29Datatypes4list!tO/!sF81!vT<!s@:eq01C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9ALLOC_RASI!s}d2Gz6GzDefs4gzst!xN/!ut8!sF>prod00I45stdpp9bitvector;definitions2bv!y;@N!z94!t/,6option00!vkp3rtsI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state!v94!y/,!{}A1!sD@3K!w7A!yqf!xr,6g_self!syo=GZ_STATE_SIZEC5!}I&6ZArith6BinInt1Z2lt!sB<3add!sC=pow!t~h;GzContracts6in_int!u~o5g_err!y983and!{<g!u;23gz!v8f3Lib4Step8rw_cells!szi6ImageA5bsegs!urh5GzRel:head!tw&:!s|c4GzBW;PGzclose_wB8GzCloseW6gw_atRC!#5D?7Z_to_bv!#<<9x00C!#4$95Riscv7Prelude5bvmap!w>jMState2MS!svi5Frame3mk!v&B;bv_unsignedK!#81B2!tje6Common8PropExec7seg_rom!uli2FP4frm0!yy~W3gwII!wjiCells4cell00K!syt1!#4is5keep!#3oi4Exec3evt!~m~!~m&P!#AS<bool00!#:d<eqbC!#3+68eq_ind_r!sD86!sD%!vGfGzB4KitB6gzw_wz!vJ~W8gwI!#?Mi1A6Shadow3acc!#?B=e!w?=sub!tVf!#D~+6rt_sp!#Ezp9STACK_WIN!s}p7rt_live!yUn=acc_zero_byte!#N?'9micromega;ZifyClasses7rew_iff!#;e2Peano2le00!{[23Nat3addK!#3vsgz_fn0A!t#{D!t#{6!t#{G!|@<6of_nat!xJB5mkrel!#5f;3nat!#5e44Znat5Nat2Z6inj_l!yXC6mkapp2!sn+5!sm$8!yW$Na!yF+!t6>7inj_!yiw9gz_callee05!tN>9is_nonneg!w7<>pow_po!sN'!#D{74True!#9V=:pow!sf9!wZ,:comparison!sp>7!sL%eI!w`5:ZM!wk,!s\$!vg$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#=W<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr02!stD3Op203!spE!sIF1K!uqA1!vX<8B!uJ&C!y%@CZ!sT$Checker_soun!#J#<!#Af$1!sxA=!sx0C!y]<4fin!#V?<=mod!|m$b!t`%!zK>1!wWI5!#6:<modulo!ty69SatDivModCZ_mod!}c&!s,&!td@3!|1F8!sJF5!sJF!y_F4!#I,h3Mem8bytes_a!#[a<6shiftr!tAm@!tA'_ov_rea!za=3nat!|D>!sE$2!#:^A;!#A8%_revC!#Rs;lengthC!#c'Y!u>&_!uO$!vGm2wa!#TuC1!uJ,!#kI$7ListDef6firstn!sE;5skipn!#9y<add_0_r!#IK<div!#kR73and01!t#=div_pos!sG<Bdiv_lt_upper!#37;!{w27!sIE!#38<3mul!sC<?!{d%_!u,%w2!#I?m:keep_intro!s|n4keep!#Zzt6v_addi!#_3@3Sem2w0!#]<@9bv_!#]:&!#o-B1!sqAD!#a3%_obligation_1!#WyiStepD!#_4&_!t7'add!uyE5alu64K!sN@5Instr5aluop01!#c&H4sext!xIu8alu!xK%!vXh8StepFast;sf_evt_step!v'Hinstr08K!v'Itree02!sSO1!#8-Y:fetch_wor!#B+B2!t0Z8is_ecallI!vFM!#iOBDecodeC:d!s-$_any!xNr8sf_congTK!ukY>!#x&&result01!y;N5!sRG;branch_cond!|rK6bv_eqb!vIz!#4~A6!#3h%!tKq<sf_!v$&pc!#8hwsrl!#3Ci7ZBridgeBinr64!#o4'_lit!t/q6zr_lit!#7KM7!#7KIz!#7K|srli!|3N9!tUu5!z_n4!z_$!#<Q6_r!u0u7!#;+%!v^N:!}dA:bv_extract!$0=?!#9mK6BvBase@le!#Jh$_to_wor!w5j3Mem3sxb!#Fi;9add_assoc!t?mAsext!vD'!#i#$!xHt9b_add!#ARh!#673load_goal!yNN6!sRHmsize01!u&r?sf_install!u2$!#?7@3Sem4core00K!sOJ!#<6I9bvmap_se!w[s7sf_refl!#42iExec8evt_done!$>[9x!#@%H!#?U/2!#Vj;4negb!|pm4sx32!sui!$#W$6cbytes!$$Rt2!#4vmle!#^Bm@!#4S/!t%l4Step@!$79&!#[h$a!$:Oo6x_ha!#ySf!sy,3g_x!xiu5!tqh!$94$7pad0_14!ulo5x_pos!wapg_mod!wap4g_fd!#3];3fs!yrqg_path!syrsize!syrwa!$D4p8g_direc!s{p7g_level!szo:g_strategy!|mn8msg_add!#l_i!~d%7cell!#5Sg!sz,5csize!#BIM3!tLf!#e<&7sx32_wz!#hFD6!#hF<opp".
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The shadow granule bound of [a]. *)
Local Ltac hb a :=
  let Hb := fresh "Hb" in
  assert (Hb : 0 <= a ≫ 3 < 2 ^ 60)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia|];
        apply Z.div_lt_upper_bound; lia).

(** The (zero) shadow byte of [a] in memory [mm], from [acc] over the state block. *)
Local Ltac rd HACC mm a :=
  let SH := fresh "SH" in let RD := fresh "RD" in
  pose proof (acc_zero_byte mm _ _ a HACC ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound a 8 ltac:(lia)); lia) ltac:(lia)) as SH;
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH ltac:(cbn; lia)) as RD;
  rewrite Z.add_0_r in RD; cbn [firstn skipn] in RD; clear SH.

(** gzclose_w's four free sites (the returns after its calls of free) are allocation sites. *)
Lemma gw_site_o : In 0x9b600 ALLOC_RAS.
Proof. ltac2:(KReplay.run1z (kr_t_PGzclose_wB ()) [] "##_9p%1p%2g0000S10g000JS11g000dS12g001BS13g001`S14Q14g002ES15Q!s4$!s%'5Q!s8Cg002jO1O1S16O1S17O1!s4%8!s,%9O1S1:!s;';!s/%!s$,Q13!t-14!t=:!s/2!t:$<O1S1=!t$%>O1S1?!t#,S1@!s,%A!t=/S1BO3g003OS1CQ12Q1Bg003fS1D!s4$3!tI:;O1S1E!sp/O1S1FQ!s]35!s%-!sU4G!sU:4!vq-!s8%:!sa1!si,H!si7!sr2!s5+9!s\'I!sq7JQ!uj<!s%+!s_8K!tR:!tL24!s%->!sb'L!s,%M!s~7N!v==!s2+!s_8O!v3@!sn8!z[&P!su5!s{'Q!u\C!s5+LO1S1R!s^'S!so3T!tl@!sU4UQ!zIB!s+%R!s^1!sd'V!sd7!sj/!wk2!|?$S1W!st7O1S1X!u|=!vs2WO1S1YO1S1Z!so7[!|9@!s5%!s_8\!v]=!u?/!tH$]!sg7^!v1:!u3/!s_8_!s_@!x|2!sD/=!sl/`!s,%a!t07b!xZ:!s+/!s_8c!xU=!tZ2!tM&dO1S1e!so5f!z+C!sZ6g!u+=!s2+d!s]3O1S1h!~?=!s/25!sG15Q17O1S1iO1S1!#9c%k!t05!t8,l!tqC!vD2!ss@m!~h@!|e8!s++<!so/n!t2=o!x?@!t82!sn-S1p!sq3q!zu=5Q!sU5r!vI@!u`2PO1S1s!si1!sq,t!#4'?!wH>!xF$uO1S1vO1S1wO1S1x!t49O1S1y!|E@!ya/!ty-S1z!sl1{!vF=!sP2|!zv=!tJ5!u-$S1}!si/!sq,~!w4C!s%%!sd920!tW:5!s2:w!s]%!sr6!s?%2!{@:!te4!si=3!#48B!ya5v!sr9!sx'4!sx'B!ud=!#CZ/!vqC@O1S25!t51!sZ:!s%$!sRD!wv5!s525Q1u!sd'S26O1S27!sz1!t$@!wK127O1S28!sdF!tQ25Q!s\N4!s%15Q26!sX'S29!siB!y@/9O1S2:!sUF5Q!sME5!s/1!tp114Q!#8[$!s$%S2;O1S2!#6p,!t$<!w&5<O1S2=!s_D!x\1!sWI!u-42!#Ls3O1O1g004FQ12O1O3!s$;S2>O3S2?O3S2@O3S2AO3S2BO3S2CO3S2DO3S2EO3S2FO3S2GO3S2HO3S2IO3S2JO3S2KO3S2LO3S2MO3S2NO3S2OO3S2PO3S2QO3S2RO3S2SO3S2TO3S2UO3S2VO3S2WO3S2XO3S2YO3S2ZO3S2[O3S2\O3S2]O3S2^O3S2_O3S2`O3S2aO3O3Q10Q11!v6$FQ1BO3Q!#N9&Q2a!sE0G!sE3`!sE0H!sE3_!sE0J!sE3^!sE0K!sE3]!sE0N!sE3\!sE0O!sE3[!sE0Q!sE3Z!sE0T!sE3Y!sE0U!sE3X!sE0V!sE3W!sE0X!sE3V!sE0[!sE3U!sE0\!sE3T!sE0^!sE3S!sE0_!sE3R!sE0b!sE3Q!sE0c!sE3P!sE0f!sE3O!sE0g!sE3N!sE0h!sE3M!sE0l!sE3L!sE0m!sE3K!sE0o!sE3J!sE0q!sE3I!sE0r!sE3H!sE0t!sE3G!sE0y!sE3F!sE0{!sE3E!sE0|!sE3D!sE0~!sE3C!sE/20!sE3B!sE02!sE3A!sE03!sE3@!sE04!sE3?O3g004f!tk'B!sG3>!sG$5@!s6%O2!#69<!s$S!t3+g005ZO3eo").
Qed.

Lemma gw_site_i : In 0x9b61c ALLOC_RAS.
Proof. ltac2:(KReplay.run1z (kr_t_PGzclose_wB ()) [] "##_`p%1p%2g0000S10g000JS11g000dS12g001BS13g001`S14Q14g002ES15Q!s4$!s%'5Q!s8Cg002jO1O1S16O1S17O1!s4%8!s,%9O1S1:!s;';!s/%!s$,Q13!t$1!t=;!s/2!t:$<O1S1=!t$%>O1S1?!t#,S1@!s,%A!t=/S1BO3g003OS1CQ12Q1Bg003fS1D!s4$3!tI:;O1S1E!sp/O1S1FQ!s]35!s%-!sU4G!sU:4!ul-!s8%:!sa1!si,H!si7!w_85Q19!s\'I!sq7JQ!uj<!s%+!s_8K!tR:!tL24!s%->!sb'L!s,%M!s~7N!v==!s2+!s_8O!v3@!sn8!z[&P!su5!s{'Q!u\C!s5+LO1S1R!s^'S!so3T!tl@!sU4UQ!zIB!s+%R!s^1!sd'V!sd7!sj/!wk2!|?$S1W!st7O1S1X!u|=!vs2WO1S1YO1S1Z!so7[!|9@!s5%!s_8\!v]=!u?/!tH$]!sg7^!v1:!u3/!s_8_!s_@!x|2!sD/=!sl/`!s,%a!t07b!xZ:!s+/!s_8c!xU=!tZ2!tM&dO1S1e!so5f!z+C!sZ6g!u+=!s2+d!s]3O1S1h!~?=!s/25!sG15Q17O1S1iO1S1!#9c%k!t05!t8,l!tqC!vD2!ss@m!~h@!|e8!s++<!so/n!t2=o!x?@!t82!sn-S1p!sq3q!zu=5Q!sU5r!vI@!u`2PO1S1s!si1!sq,t!#4'?!wH>!xF$uO1S1vO1S1wO1S1x!t49O1S1y!|E@!ya/!ty-S1z!sl1{!vF=!sP2|!zv=!tJ5!u-$S1}!si/!sq,~!w4C!s%%!sd920!tW:5!s2:w!s]%!sr6!s?%2!{@:!te4!si=3!#48B!ya5v!sr9!sx'4!sx=!#CQ025!sP'B!vtC@O1S26!t81!sZ:!s%$!sRD!wy5!s525Q1u!tx,7O1S28!sz1!t$@!wN128O1S29!sdF!tQ25Q!s\N4!s%15Q2!#IB%O1S2:!siB!yC/:O1S2;!sUF5Q!sME5!s/1!tp114Q!#8^$!s$%S2<O1S2!#<n,!t$<!w&5=O1S2>!s_D!x\1!sWI!u-42<!s]3O1O1g004FQ12O1O3!s$9S2?O3S2@O3S2AO3S2BO3S2CO3S2DO3S2EO3S2FO3S2GO3S2HO3S2IO3S2JO3S2KO3S2LO3S2MO3S2NO3S2OO3S2PO3S2QO3S2RO3S2SO3S2TO3S2UO3S2VO3S2WO3S2XO3S2YO3S2ZO3S2[O3S2\O3S2]O3S2^O3S2_O3S2`O3S2aO3S2bO3S2cO3O3Q10Q11!v9$FQ1BO3Q!#N?&Q2c!sE0G!sE3b!sE0H!sE3a!sE0J!sE3`!sE0K!sE3_!sE0N!sE3^!sE0O!sE3]!sE0Q!sE3\!sE0T!sE3[!sE0U!sE3Z!sE0V!sE3Y!sE0X!sE3X!sE0[!sE3W!sE0\!sE3V!sE0^!sE3U!sE0_!sE3T!sE0b!sE3S!sE0c!sE3R!sE0f!sE3Q!sE0g!sE3P!sE0h!sE3O!sE0l!sE3N!sE0m!sE3M!sE0o!sE3L!sE0q!sE3K!sE0r!sE3J!sE0t!sE3I!sE0y!sE3H!sE0{!sE3G!sE0|!sE3F!sE0~!sE3E!sE/20!sE3D!sE02!sE3C!sE03!sE3B!sE04!sE3A!sE05!sE3@O3g004f!u2'B!sG3?!sG$5@!s6%O2!#6[:!s$W!t5+g005ZO3eo").
Qed.

Lemma gw_site_p : In 0x9b648 ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma gw_site_s : In 0x9b678 ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma gw_sp32 : forall (sp : word), 32 <= bv_unsigned sp -> bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32.
Proof.
  intros sp H. pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  apply unsigned_lit. lia.
Qed.

(** gzclose_w's result from close's result: Z_ERRNO if it failed, else [rv] ([cw_val] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzC2W/PGzCloseW.v). *)
Definition gw_val (rv : Z) (rr : Z + Z) : Z := match rr with inr _ => Z_ERRNO | inl _ => rv end.

(** close's C result, and as a0 holds it. *)
Definition gw_rc (rr : Z + Z) : Z := match rr with inl _ => 0 | inr _ => -1 end.

(** close's result relation ([GzWriteCallsB.close_wr_cspecA]'s). *)
Definition gw_closeR {St : Type} (rr : Z + Z) (_ : St) (m' : mem) (a0' : word) : Prop :=
  match rr with inl v => v = 0 /\ a0' = wz 0 | inr _ => a0' = gzw (-1) end /\ errno_cellA m'.

Lemma gw_lor_ones : forall y, 0 <= y < 2 ^ 64 -> Z.lor 18446744073709551615 y = 18446744073709551615.
Proof.
  intros y Hy. change 18446744073709551615 with (Z.ones 64). rewrite Z.lor_comm.
  destruct (Z.eq_dec y 0) as [E|E]; [subst y; reflexivity|].
  apply Z.lor_ones_low; [lia|]. apply Z.log2_lt_pow2; lia.
Qed.

(** [((ret != -1) - 1) | s2] as the code computes it (sltiu, addw, or): s2 if close returned 0, else -1
    ([cw_or_val] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzC2W/PGzCloseW.v, in the form the ASan stepper leaves). *)
Lemma gw_or_val : forall rv rr,
  wz (Z.lor (bv_swrap 32 (Z.b2z (gw_rc rr mod 18446744073709551616 <? 18446744073709551615) + -1)
               mod 18446744073709551616)
            (bv_unsigned (gzw rv))) = gzw (gw_val rv rr).
Proof.
  intros rv [v|v]; cbn [gw_rc gw_val].
  - change (bv_swrap 32 (Z.b2z (0 mod 18446744073709551616 <? 18446744073709551615) + -1)
              mod 18446744073709551616) with 0.
    rewrite Z.lor_0_l. apply Z_to_bv_bv_unsigned.
  - change (bv_swrap 32 (Z.b2z (-1 mod 18446744073709551616 <? 18446744073709551615) + -1)
              mod 18446744073709551616) with 18446744073709551615.
    pose proof (bv_unsigned_in_range 64 (gzw rv)) as R. unfold bv_modulus in R. cbn in R.
    rewrite gw_lor_ones by lia. unfold gzw, Z_ERRNO. change ((-1) mod 2 ^ 64) with 18446744073709551615. reflexivity.
Qed.

Section GzCloseW.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = munr.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable cfk_of : gz_callee -> nat.
Hypothesis Hpc : pc_of FGzclose_w = 0x9b4ac.
Hypothesis Hpc_z : pc_of FGz_zero = 0x99320.
Hypothesis Hpc_c : pc_of FGz_comp = 0x9a984.
Hypothesis Hpc_e : pc_of FGz_error = 0x88d4c.
Hypothesis Hcpc_f : cpc_of CFree = 0x58a6c.
Hypothesis Hcpc_c : cpc_of CClose = 0xc7168.
Hypothesis Hcpc_d : cpc_of CDeflateEnd = 0x9bff0.
Hypothesis Hstk_z : 32 + stack_of FGz_zero <= stack_of FGzclose_w.
Hypothesis Hstk_c : 32 + stack_of FGz_comp <= stack_of FGzclose_w.
Hypothesis Hstk_e : 32 + stack_of FGz_error <= stack_of FGzclose_w.
Hypothesis Hstk_d : 32 + cstack_of CDeflateEnd <= stack_of FGzclose_w.
Hypothesis Hstk_f : 32 + cstack_of CFree <= stack_of FGzclose_w.
Hypothesis Hstk_cl : 32 + cstack_of CClose <= stack_of FGzclose_w.
Hypothesis Hstk_rt : 32 + RT_STACK <= stack_of FGzclose_w.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
(** What the gz layer owns is 8-aligned (malloc chunks; PGzclose_rB and PGzlookOkB take the same law). *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
(** The callees' budgets within gzclose_w's: each fake-frame depth at most gzclose_w's, the live chunks of gz_zero,
    gz_comp and gz_error added up, gz_error's credit and gz_init's part nonnegative. *)
Hypothesis Hfk_z : (fk_of FGz_zero <= fk_of FGzclose_w)%nat.
Hypothesis Hfk_c : (fk_of FGz_comp <= fk_of FGzclose_w)%nat.
Hypothesis Hfk_e : (fk_of FGz_error <= fk_of FGzclose_w)%nat.
Hypothesis Hfk_d : (cfk_of CDeflateEnd <= fk_of FGzclose_w)%nat.
Hypothesis Hlv : (lv_of FGz_zero + lv_of FGz_comp + lv_of FGz_error <= lv_of FGzclose_w)%nat.
Hypothesis Hcri : 0 <= cr_of FGz_init.
Hypothesis Hcr_e : 0 <= cr_of FGz_error.
(** The write side's credit (GzAW.GzCreditA). *)
Variables (C KC : Z) (phi : DS -> Z) (PHI0 : Z).
Hypothesis HC : 0 <= C.
Hypothesis HKC : 0 <= KC.
Hypothesis Hphi : forall d, 0 <= phi d.
Hypothesis HPHI0 : 0 <= PHI0.
Hypothesis Hzero : gz_zero_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Hypothesis Hcomp : gz_comp_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Hypothesis HDEND : dend_cspecA gops addr zrd dblocks env frame cl_live cl_frames RT nstep cpc_of cstack_of cfk_of.
Hypothesis Hfree : free_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis HERR : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis HCLOSE : close_wr_cspecA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of wr_ok.
(** errno's cell is the client's memory, which a call with no client writes keeps (GzEnvLaws' [law_client_keep];
    cl_push law 9; PGzclose_rB takes the same two). *)
Hypothesis Hclkeep : law_client_keep frame client.
Hypothesis Hcl_errno : forall c s sp, client c s sp (TP_A - 164) 4.

Local Notation env_A := (env_A addr env cl_live cl_frames RT).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_file := (GzContracts.res_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation FRC4 s2 s1 s0 ra := [C8 s2; C8 s1; C8 s0; C8 ra].

Local Ltac laws :=
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).

(** errno's cell across a call with no client writes. *)
Lemma errno_frame : forall c s s' m m' sp, frame c s s' m m' sp [] -> errno_cellA m -> errno_cellA m'.
Proof using Hcl_errno Hclkeep Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of client cfk_of.
  intros c s s' m m' sp Hf [v Hv]. exists v. apply (rw_cells_agree bsegs m m' _ _ Hv).
  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c s s' m m' sp [] (TP_A - 164) 4 x Hf (Hcl_errno c s sp) ltac:(lia) I).
Qed.

Lemma implMA_gbind : forall {A B : Type} (c0 : M St A) (k : A -> M St B) s Q cf,
  implMA bsegs node nstep obsF c0 s (fun a s' cf' => implMA bsegs node nstep obsF (k a) s' Q cf') cf ->
  implMA bsegs node nstep obsF (gbind gops c0 k) s Q cf.
Proof using Hnobs gbind_mbind.
  intros A B c0 k s Q cf H. rewrite gbind_mbind.
  exact (implMA_bind bsegs node nstep obsF obsF_sym' obsF_trans' Hnobs c0 k s _ Q cf H (fun a s' cf' H' => H')).
Qed.

Lemma implMA_gret : forall {A : Type} (a : A) s (Q : A -> St -> config -> Prop) cf, Q a s cf ->
  implMA bsegs node nstep obsF (gret gops a) s Q cf.
Proof using gret_mret.
  intros A a s Q cf H. rewrite gret_mret.
  exact (implMA_ret bsegs node nstep obsF (fun mo => conj eq_refl eq_refl) a s Q cf H).
Qed.

(** ** Inside gzclose_w's frame *)

(** gzclose_w's world at memory [m1] and runtime state [Σ], what the gz layer owns being [O]: the caller's world (at
    the entry: [c], [s], [m], [Σ0]) framed below gzclose_w's frame, the runtime's invariant, and the live set's
    bookkeeping since the entry ([O0]). *)
Definition gwI (sp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 : rts RT) (O0 O : list (ptr * Z)) (Σ : rts RT)
    (st : St) (m1 : mem) : Prop :=
  env c st m1 O (wz (bv_unsigned sp + -32)) tp lo /\ frame c s st m m1 sp ERRNO_IV
  /\ mem_inv bsegs m1 /\ ART RT Σ m1 /\ stk bsegs m1 lo (bv_unsigned sp + -32)
  /\ Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ)) O
  /\ incl (cl_live c) (rt_live RT Σ) /\ incl (cl_frames c) (rt_frames RT Σ)
  /\ (length (rt_live RT Σ) <= length (cl_live c) + length O)%nat
  /\ rt_frames RT Σ = rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0
  /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ) O0 O
  /\ errno_cellA m1.

(** At the frame push (the free stack lies above the image, so above errno's cell). *)
Lemma gwI_init : forall sp tp lo c s m (Σ : rts RT) O m1,
  env_A Σ c s m O sp tp lo ->
  munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> ART RT Σ m1 ->
  stk bsegs m1 lo (bv_unsigned sp + -32) -> lo + 32 <= bv_unsigned sp -> errno_cellA m -> 0x627000 <= lo ->
  gwI sp tp lo c s m Σ O O Σ s m1.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros sp tp lo c s m Σ O m1 [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] MU WM Hmi HART Hst Hlo Hec Hseg.
  laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _).
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m1).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m1 O sp (wz (bv_unsigned sp + -32)) tp lo Henv ltac:(rewrite gw_sp32 by lia; lia) MUo WM Hmi)
    as Henv1.
  destruct (Lown c s m m1 O sp tp lo Henv MUo WM Hmi) as [_ Hfr1].
  split; [exact Henv1|]. split; [exact (Lmono c s s m m1 sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I))|].
  split; [exact Hmi|]. split; [exact HART|]. split; [exact Hst|].
  split; [exact Hlive|]. split; [exact Hcl|]. split; [exact Hcf|]. split; [exact Hbd|].
  split; [reflexivity|]. split; [reflexivity|]. split; [apply live_keep_refl|].
  apply (errno_munch m m1 _ Hec MU WM). cbn [disjoint_from]. split; [unfold TP_A; lia| exact I].
Qed.

(** After a callee's return at gzclose_w's frame; the callee's client writes [Xc] lie within errno's cell. *)
Lemma gwI_call : forall sp tp lo c s m Σ0 O0 O O' (Σ Σ' : rts RT) st st' m1 m2 (Xc : list (Z * Z)),
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 ->
  env_A Σ' c st' m2 O' (wz (bv_unsigned sp + -32)) tp lo ->
  frame c st st' m1 m2 (wz (bv_unsigned sp + -32)) Xc -> (forall x, outside ERRNO_IV x -> outside Xc x) ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -32) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O O' ->
  lo + 32 <= bv_unsigned sp -> errno_cellA m2 ->
  gwI sp tp lo c s m Σ0 O0 O' Σ' st' m2.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros sp tp lo c s m Σ0 O0 O O' Σ Σ' st st' m1 m2 Xc
         (He & Hf & Hmi1 & HART & Hst & Hl & Hcl & Hcf & Hbd & Efr & Esp & Hlk & _)
         [He' [_ [Hl' [Hcl' [Hcf' Hbd']]]]] Hf' HXc HART' Hmi' Hst' Efr' Esp' Hlk' Hlo Hec'.
  laws.
  pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  pose proof (Lstk _ _ _ _ _ _ _ He) as (Hlo0 & _ & _).
  split; [exact He'|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ sp _ Xc ERRNO_IV Hf' ltac:(rewrite gw_sp32 by lia; lia)
                                               HXc))|].
  split; [exact Hmi'|]. split; [exact HART'|]. split; [exact Hst'|].
  split; [exact Hl'|]. split; [exact Hcl'|]. split; [exact Hcf'|]. split; [exact Hbd'|].
  split; [rewrite Efr'; exact Efr|]. split; [rewrite Esp'; exact Esp|].
  split; [exact (live_keep_trans _ _ _ _ _ _ _ Hlk Hlk')| exact Hec'].
Qed.

(** What the gz layer owns, up to a permutation. *)
Lemma gwI_perm : forall sp tp lo c s m Σ0 O0 O O' (Σ : rts RT) st m1,
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 -> Permutation O O' -> gwI sp tp lo c s m Σ0 O0 O' Σ st m1.
Proof using Hlaws client.
  intros sp tp lo c s m Σ0 O0 O O' Σ st m1 (He & Hf & Hmi1 & HART & Hst & Hl & Hcl & Hcf & Hbd & Efr & Esp & Hlk & Hec)
         HP.
  laws.
  split; [exact (Lperm _ _ _ _ _ _ _ _ HP He)|].
  split; [exact Hf|]. split; [exact Hmi1|]. split; [exact HART|]. split; [exact Hst|].
  split.
  { rewrite Forall_forall in Hl |- *. intros x Hx. apply Hl.
    eapply Permutation_in; [apply Permutation_sym; exact HP| exact Hx]. }
  split; [exact Hcl|]. split; [exact Hcf|].
  split; [rewrite <- (Permutation_length HP); exact Hbd|].
  split; [exact Efr|]. split; [exact Esp|].
  split; [exact (live_keep_perm_r _ _ _ _ _ _ HP Hlk)| exact Hec].
Qed.

Lemma gwI_eqO : forall sp tp lo c s m Σ0 O0 O O' (Σ : rts RT) st m1,
  O = O' -> gwI sp tp lo c s m Σ0 O0 O Σ st m1 -> gwI sp tp lo c s m Σ0 O0 O' Σ st m1.
Proof using. intros. subst. assumption. Qed.

Lemma gwI_envA : forall sp tp lo c s m Σ0 O0 O (Σ : rts RT) st m1,
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 -> tp = wz TP_A -> env_A Σ c st m1 O (wz (bv_unsigned sp + -32)) tp lo.
Proof using.
  intros sp tp lo c s m Σ0 O0 O Σ st m1 (He & _ & _ & _ & _ & Hl & Hcl & Hcf & Hbd & _) Htp.
  exact (conj He (conj Htp (conj Hl (conj Hcl (conj Hcf Hbd))))).
Qed.

(** A callee's [call_ok] at gzclose_w's frame. *)
Lemma gwI_call_ok : forall sp tp lo c s m Σ0 O0 O (Σ : rts RT) st m1,
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 -> rt_sp0 RT Σ0 - STACK_WIN <= lo -> lo + 32 + RT_STACK <= bv_unsigned sp ->
  bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 ->
  call_ok RT Σ m1 (wz (bv_unsigned sp + -32)) lo.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros sp tp lo c s m Σ0 O0 O Σ st m1 (He & _ & _ & _ & Hst & _ & _ & _ & _ & _ & Esp & _) H0 H1 H2 H3.
  laws. pose proof (Lstk _ _ _ _ _ _ _ He) as (Hlo0 & _ & _).
  unfold RT_STACK in H1. unfold call_ok.
  rewrite gw_sp32 by lia.
  split; [exact Hst|]. split; [rewrite Esp; exact H0|]. split; [unfold RT_STACK; lia|]. split; [lia|].
  replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia. rewrite Z.mod_add by lia. exact H3.
Qed.

(** The state block: addressable, below the stack, a live chunk. *)
Lemma gwI_self : forall sp tp lo c s m Σ0 O0 O (Σ : rts RT) st m1 (p : ptr),
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 -> In (p, GZ_STATE_SIZE) O ->
  acc bsegs m1 (addr p) 248 /\ 0 < addr p /\ addr p + 248 <= rt_sp0 RT Σ - STACK_WIN
  /\ In (addr p, GZ_STATE_SIZE) (rt_live RT Σ).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros sp tp lo c s m Σ0 O0 O Σ st m1 p (_ & _ & _ & HART & _ & Hl & _) Hin.
  rewrite Forall_forall in Hl. pose proof (Hl _ Hin) as HinL. cbn [fst snd] in HinL.
  pose proof (af_acc_live RT AF Σ m1 _ _ HART HinL) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART HinL) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe. split; [exact Hacc|]. split; [exact Hp0|]. split; [lia| exact HinL].
Qed.

(** gzclose_w's world, its frame across a callee, from the callee's post. *)
Lemma gw_ret : forall sp tp lo c s m Σ0 O0 O O' (Σ Σ' : rts RT) st st' m1 m2 (rao s0o s1o s2o : word)
    (Xc : list (Z * Z)),
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) ->
  env_A Σ' c st' m2 O' (wz (bv_unsigned sp + -32)) tp lo -> frame c st st' m1 m2 (wz (bv_unsigned sp + -32)) Xc ->
  (forall x, outside ERRNO_IV x -> outside Xc x) ->
  (forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp -> outside Xc (bv_unsigned x)) ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -32) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O O' ->
  lo + 32 <= bv_unsigned sp -> errno_cellA m2 ->
  gwI sp tp lo c s m Σ0 O0 O' Σ' st' m2 /\ rw_cells bsegs m2 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros sp tp lo c s m Σ0 O0 O O' Σ Σ' st st' m1 m2 rao s0o s1o s2o Xc HI FR He Hf HXc HXf HART Hmi Hst Efr Esp Hlk
         Hlo Hec2.
  laws.
  pose proof HI as (HenvI & _). pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  split; [exact (gwI_call sp tp lo c s m Σ0 O0 O O' Σ Σ' st st' m1 m2 Xc HI He Hf HXc HART Hmi Hst Efr Esp Hlk Hlo Hec2)|].
  apply (rw_cells_agree bsegs m1 m2 _ _ FR); intros x Hx; eapply Labove;
    [exact Hf| rewrite Es; lia| apply HXf; cbn [cells_size csize Nat.add Z.of_nat] in Hx; lia].
Qed.

(** At a callee's entry [pcc] from gzclose_w's frame (return address [rac]): the state block in s0, s1 [s1v], s2
    [s2v], the arguments [Pa] of a0..a2; what the gz layer owns [O]; the budget so far [Bud]; the head [hd] and
    what else the rest needs of memory [Pm]. *)
Definition gw_atX (rac pcc : Z) (Pa : word -> word -> word -> Prop) (s1v s2v : word) (A : Z)
    (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell) (Pm : mem -> Prop) :
    machine_state -> Prop :=
  fun ms => exists (m1 : mem) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = entry_st (wz rac) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v
           s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc pcc m1
    /\ Pa a0 a1 a2 /\ frm0 fc /\ gwI sp tp lo c s m Σ0 O0 O Σ st m1 /\ Bud
    /\ rw_cells bsegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) /\ rw_cells bsegs m1 A hd /\ Pm m1.

(** At [pc] inside gzclose_w (not a callee's entry): the same, with a0 as [Pa0] says. *)
Definition gw_atP (pc : Z) (Pa0 : word -> Prop) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell) (Pm : mem -> Prop) :
    machine_state -> Prop :=
  fun ms => exists (m1 : mem) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
                   (fc : bv 32),
    ms = MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz pc) fc None m1 (seg_rom bsegs)
    /\ Pa0 a0 /\ frm0 fc /\ gwI sp tp lo c s m Σ0 O0 O Σ st m1 /\ Bud
    /\ rw_cells bsegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) /\ rw_cells bsegs m1 A hd /\ Pm m1.

(** At a callee's return [rac] to gzclose_w's frame (memory [m1] at the call): the world carried across, the kept
    regions [K] unchanged since [m1], and the callee's result [P] of the memory and a0. *)
Definition gw_atR (rac : Z) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (P : mem -> word -> Prop) : machine_state -> Prop :=
  fun ms => exists (m2 : mem) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = MS (mkR (wz rac) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz rac) fc None m2 (seg_rom bsegs)
    /\ frm0 fc /\ gwI sp tp lo c s m Σ0 O0 O Σ st m2
    /\ rw_cells bsegs m2 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) /\ keeps bsegs K m1 m2 /\ P m2 a0.

(** A callee's post at gzclose_w's frame, as [gw_atR]. *)
Lemma gw_after : forall {T : Type} (rac : Z) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (O' : T -> list (ptr * Z))
    (Xc K : list (Z * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (R : T -> St -> mem -> word -> Prop) (r : T) ms,
  ret_pc (wz rac) = wz rac -> lo + 32 <= bv_unsigned sp ->
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r) ->
  (forall x, outside ERRNO_IV x -> outside Xc x) ->
  (forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp -> outside Xc (bv_unsigned x)) ->
  (forall m2 a0, frame c st st' m1 m2 (wz (bv_unsigned sp + -32)) Xc -> R r st' m2 a0 -> errno_cellA m2) ->
  gz_post bsegs (env_A Σ') frame (wz rac) (wz (bv_unsigned sp + -32)) gp tp (wz A) s1v s2v s3 s4 s5 s6 s7 s8 s9 s10 s11
    c st m1 lo Xc K O' R r st' ms ->
  rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -32))) lo m1 (ms_mem ms) ->
  gw_atR rac s1v s2v A O0 (O' r) K sp gp tp lo c s m m1 Σ0 Σ' st' rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 (R r st')
    ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros T rac s1v s2v A O0 O O' Xc K sp gp tp lo c s st st' m m1 Σ0 Σ Σ' rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 R
         r ms Erac Hlo HI FR Efr Esp Hlk HXc HXf HE Hpost Haft.
  laws.
  pose proof HI as (HenvI & _). pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Es in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
  change (stk bsegs m2 lo (bv_unsigned sp + -32)) in Hstk2.
  destruct (gw_ret sp tp lo c s m Σ0 O0 O (O' r) Σ Σ' st st' m1 m2 rao s0o s1o s2o Xc HI FR Henv2 Hfr2 HXc HXf HART2 Hmi2
              Hstk2 Efr Esp Hlk Hlo (HE m2 b0 Hfr2 HR)) as (HI2 & FR2).
  unfold gw_atR. exists m2, u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F2, fc2.
  rewrite Erac. split; [reflexivity|].
  split; [exact Hfc2|]. split; [exact HI2|]. split; [exact FR2|]. split; [exact Hkp2| exact HR].
Qed.

(** A callee's return as a point inside gzclose_w, the head kept. *)
Lemma gw_RtoP : forall (rac : Z) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z)
    (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (P : mem -> word -> Prop) (Bud : Prop) (hd : list cell)
    (Pm : mem -> Prop) ms,
  In (A, kb) K -> A + Z.of_nat (cells_size hd) <= kb -> rw_cells bsegs m1 A hd ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
  gw_atR rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P ms ->
  gw_atP rac (fun _ => True) s1v s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
    hd Pm ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros rac s1v s2v A O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P Bud hd Pm
         ms HK Hkb Hhd HPm HB
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          Hk & _).
  unfold gw_atP. exists m2, (wz rac), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc.
  split; [reflexivity|]. split; [exact I|]. split; [exact Hfc|]. split; [exact HI|]. split; [exact HB|].
  split; [exact FR|]. split; [|exact (HPm m2 Hk)].
  apply (rw_cells_agree bsegs m1 m2 _ _ Hhd). eapply keeps_agree_iv; [exact Hk| exact HK| lia| lia].
Qed.

(** A point inside gzclose_w, what the gz layer owns restated, the budget and the memory facts weakened. *)
Lemma gw_atP_conv : forall pc Pa0 s1v s2v A O0 O O' sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10
    s11 (Bud Bud' : Prop) hd (Pm Pm' : mem -> Prop) ms,
  O = O' -> (Bud -> Bud') -> (forall m1, Pm m1 -> Pm' m1) ->
  gw_atP pc Pa0 s1v s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm ms ->
  gw_atP pc Pa0 s1v s2v A O0 O' sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud' hd Pm' ms.
Proof using.
  intros pc Pa0 s1v s2v A O0 O O' sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud Bud' hd Pm
         Pm' ms EO HB HP
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & E & H1 & H2 & H3 &
          H4 & H5 & H6 & H7).
  subst O'. exists m1, ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc.
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact (HB H4)|].
  split; [exact H5|]. split; [exact H6| exact (HP m1 H7)].
Qed.

(** The path (a NUL-terminated string in a kept region) at a later memory. *)
Lemma gw_path_keeps : forall (m1 m2 : mem) (K : list (Z * Z)) (P : Z) (path : list Z),
  GzContracts.cstr bsegs m1 P path -> In (P, P + (zlen path + 1)) K -> keeps bsegs K m1 m2 ->
  GzContracts.cstr bsegs m2 P path.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros m1 m2 K P path [Hb Hf] Hin Hk. split; [|exact Hf].
  apply (bytes_at_agree bsegs m1 m2 _ _ Hb).
  eapply keeps_agree_iv; [exact Hk| exact Hin| lia|].
  unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia.
Qed.

(** The head as gz_error leaves it for gzclose_w: x.have [h], the error [e], no message. *)
Definition gw_hde (g : G) (h e nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) : list cell :=
  gz_head h nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp
    (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) e 0 (pad0_14 g pad0) pad1.

Lemma gw_hde_size : forall g h e nxt inp outp start skip how eof past rst pad0 pad1,
  cells_size (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) = 136%nat.
Proof using. intros. unfold gw_hde. apply gz_head_size. Qed.

Lemma gw_disj_forall : forall (L : list (Z * Z)) a n,
  Forall (fun jv => a + n <= fst jv \/ snd jv <= a) L -> disjoint_from L a n.
Proof using.
  induction L as [|[x y] L IH]; intros a n H; cbn; [exact I|].
  inversion H as [|? ? H1 H2]; subst. cbn [fst snd] in H1. split; [exact H1| exact (IH a n H2)].
Qed.

Lemma gw_disj_tail : forall l1 l2 : list (Z * Z), ivs_disjoint (l1 ++ l2) -> ivs_disjoint l2.
Proof using. induction l1 as [|iv l1 IH]; intros l2 H; [exact H|]. cbn in H. exact (IH l2 (proj2 H)). Qed.

(** ** gzclose_w's post *)

(** The statement's result relation at [file]. *)
Definition gw_R (file : Z) : option G * Z -> St -> mem -> word -> Prop :=
  fun r s' m' a0' => res_file file r s' m' a0' /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None /\ errno_cellA m'.

Definition gw_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file : Z) (r : option G * Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ERRNO_IV []
               (fun r => owned (fst r)) (gw_R file) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** gzclose_w's post, as [call_contract_Ar] states it, for the entry handle [f] at cost [CT] since the entry's
    [Σ0] (the refund of a result with no handle is 0). *)
Definition gw_Q (f : option G) (file CT : Z) (Σ0 : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z) : option G * Z -> St -> config -> Prop :=
  fun r s' cf' => exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True) (gw_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file r s') cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ0 /\ rt_credit RT Σ0 - CT + cr_backo C KC phi (fst r) <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ0 /\ rt_vsh RT Σ' = rt_vsh RT Σ0
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat
    /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ') (owned f) (owned (fst r)).

(** The epilogue at 0x8b15c: ra, s0..s2 back, the frame popped, the return. *)
Lemma gw_exit : forall (file : Z) (r : option G * Z) (O0 : list (ptr * Z)) (Σ0 Σ : rts RT)
    (rao s0o s1o s2o sp gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m O0 sp tp lo -> tp = wz TP_A ->
  gwI sp tp lo c s m Σ0 O0 (owned (fst r)) Σ st m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) ->
  gw_R file r st m1 a0 -> frm0 fc -> lo + 32 <= bv_unsigned sp ->
  evt bsegs (gw_post Σ rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file r st)
    (MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6)
        F (wz 0x9b67c) fc None m1 (seg_rom bsegs)).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros file r O0 Σ0 Σ rao s0o s1o s2o sp gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m m1 lo ra t0 t1 t2 x0 x1 a0
         a1 a2 a3 a4 a5 a6 a7 x2 t3 t4 t5 t6 F fc Henv0 Htp
         (Henv1 & Hfr1 & Hmi1 & HART1 & Hstk1 & Hlive1 & Hcl1 & Hcf1 & Hbd1 & _ & _ & _) FR HR Hfc Hlo.
  laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as (Hlo0 & _ & _).
  assert (Hs32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 32) with 32 in Hsfr. replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv1) as Kenv1. clear Henv1.
  pose proof (keep_intro _ HART1) as KART. clear HART1.
  pose proof (keep_intro _ Hstk1) as Kstk. clear Hstk1.
  do 6 zstep.
  unfold keep in Ksfr, KR, Kenv1, KART, Kstk.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c st m1 _ sp _ tp lo s m _ Kenv1 Henv0); [rewrite Hs32; lia| rewrite Hs32; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive1| split; [exact Hcl1| split; [exact Hcf1| exact Hbd1]]]]]|].
    split; [exact Hfr1|]. split; [apply keeps_nil| exact KR].
  - split; [exact KART|]. split; [exact Hmi1|].
    apply (stk_merge bsegs m1 lo (bv_unsigned sp + -32) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** NULL: Z_STREAM_ERROR, nothing touched. *)
Lemma gwA_wexit : forall (file : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A Σ c s m (owned None) sp tp lo ->
  GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks None file s m a0 ->
  errno_cellA m ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> frm0 fc -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  evt bsegs (gw_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (None, Z_STREAM_ERROR) s)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              0x9b4ac m).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF Hlaws client cfk_of.
  intros file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ Henv [Hf Ha0] Hec Hlo Hfc HART Hcall.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  laws.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hseg : 0x627000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  subst a0. unfold entry_st.
  destruct Hf as [Hfile _]. cbn in Hfile. subst file.
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 32%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 7 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  lazymatch goal with Hm : mem_inv bsegs m1 |- _ => rename Hm into Hmi1 end.
  unfold keep in Kenv, KART, Kec.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -32) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  pose proof (gwI_init sp tp lo c s m Σ _ m1 Kenv MU WM Hmi1 HART1 Hst ltac:(lia) Kec Hseg) as HI.
  pose proof HI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hec1).
  zstep. if_lit.
  apply (gw_exit 0 (None, Z_STREAM_ERROR) (owned None) Σ Σ ra s0 s1 s2 sp gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11
           c s s m m1 lo); [exact Henv0| exact Htp| exact HI| exact FR| | exact Hfc| lia].
  unfold gw_R. cbn [fst snd].
  split; [split; [rewrite gzw_wz; first [reflexivity | apply bv_eq; vm_compute; reflexivity]| exact I]|].
  split; [unfold Z_STREAM_ERROR; lia| split; [reflexivity| exact Hec1]].
Qed.

(** ** The tail: gz_error, free(path), close(fd), free(state) *)

(** gzclose_w once the buffers are gone, the result so far [rv]: gz_error(state, Z_OK, NULL), free(path), close(fd),
    free(state). *)
Definition gw_tail (g : G) (rv : Z) : M St (option G * Z) :=
  gbind gops (gz_error gops g Z_OK None) (fun g1 =>
  gbind gops (gfree gops (Some (fst (g_path g1)))) (fun _ =>
  gbind gops (c_close gops (g_fd g1)) (fun rr =>
  gbind gops (gfree gops (Some (g_self g1))) (fun _ =>
  gret gops (None, gw_val rv rr))))).

(** From gz_error's return (0x8b10c): path's check passes; a0 := path; jal free. *)
Lemma gwA_aE : forall (g : G) (h e : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (sp gp tp : word) (lo : Z) (c : Cl)
    (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (Bud : Prop) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop)
    (P : mem -> word -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  (forall m2 a0, P m2 a0 ->
     rw_cells bsegs m2 (addr (g_self g)) (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1)) ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
  gw_atR 0x9b62c (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 P ms ->
  evt bsegs (gw_atX 0x9b648 0x58a6c (fun a0 _ _ => a0 = wz (addr (fst (g_path g)))) (wz 2147450880) s2v
               (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g h e O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp
         start skip how eof past rst pad0 pad1 Pm P ms HA0 HA1 Hself HP HPm HB
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          Hk & Hr).
  pose proof (HP m2 a0 Hr) as Hhead2. pose proof (HPm m2 Hk) as Hpm2. clear Hr.
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g) + 32). hb (addr (g_self g) + 32).
  pose proof Hhead2 as Hh. unfold gw_hde, gz_head in Hh.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep. first [if_lit | br K1].
  do 2 zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** From free(path)'s return (0x8b128): fd's check passes; a0 := fd; jal close. *)
Lemma gwA_aP : forall (g : G) (h e : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z) (sp gp tp : word) (lo : Z)
    (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 : list byte) (Pm : mem -> Prop) (P : mem -> word -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  In (addr (g_self g), kb) K -> addr (g_self g) + 136 <= kb -> - 2 ^ 31 <= g_fd g < 2 ^ 31 ->
  rw_cells bsegs m1 (addr (g_self g)) (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
  gw_atR 0x9b648 (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 P ms ->
  evt bsegs (gw_atX 0x9b664 0xc7168 (fun a0 _ _ => a0 = wz (g_fd g)) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp
               tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g h e O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp
         start skip how eof past rst pad0 pad1 Pm P ms HA0 HA1 Hself HK Hkb Hfd Hhead HPm HB Hat.
  pose proof (gw_RtoP 0x9b648 _ _ _ _ _ K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P
                Bud _ Pm ms HK ltac:(rewrite gw_hde_size; change (Z.of_nat 136) with 136; lia) Hhead HPm HB Hat)
    as (m2 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & _ & Hfc & HI &
        _ & FR & Hhead2 & Hpm2).
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g) + 28). hb (addr (g_self g) + 28).
  pose proof Hhead2 as Hh. unfold gw_hde, gz_head in Hh.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2 Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** From close's return (0x8b144): s1 := ((ret != -1) - 1) | s2, the result (sltiu, addw, or); a0 := the state
    block; jal free. *)
Lemma gwA_aC : forall (g : G) (h e rv : Z) (rr : Z + Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z)
    (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  In (addr (g_self g), kb) K -> addr (g_self g) + 136 <= kb ->
  rw_cells bsegs m1 (addr (g_self g)) (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
  gw_atR 0x9b664 (wz 2147450880) (gzw rv) (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4
    s5 s6 s7 s8 s9 s10 s11 (gw_closeR rr st) ms ->
  evt bsegs (gw_atX 0x9b678 0x58a6c (fun a0 _ _ => a0 = wz (addr (g_self g))) (gzw (gw_val rv rr)) (gzw rv)
               (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros g h e rv rr O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp
         outp start skip how eof past rst pad0 pad1 Pm ms HK Hkb Hhead HPm HB
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          Hk & Hr).
  assert (Hhead2 : rw_cells bsegs m2 (addr (g_self g)) (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1)).
  { apply (rw_cells_agree bsegs m1 m2 _ _ Hhead). rewrite gw_hde_size. change (Z.of_nat 136) with 136.
    eapply keeps_agree_iv; [exact Hk| exact HK| lia| lia]. }
  pose proof (HPm m2 Hk) as Hpm2.
  destruct Hr as [Hr _].
  assert (Ea0 : a0 = wz (gw_rc rr)).
  { destruct rr as [v|v]; cbn [gw_rc]; [destruct Hr as [_ E]; exact E| rewrite Hr, gzw_wz; reflexivity]. }
  subst a0. clear Hr.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2 Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep.
  unfold keep in Kh, KI.
  rewrite gw_or_val.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** From free(state)'s return (0x8b158): a0 := s1, then the epilogue. *)
Lemma gwA_aS : forall (file rv : Z) (rr : Z + Z) (O0 : list (ptr * Z)) (K : list (Z * Z)) (sp gp tp : word) (A : Z)
    (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (P : mem -> word -> Prop) ms,
  env c s m O0 sp tp lo -> tp = wz TP_A -> lo + 32 <= bv_unsigned sp -> in_int rv ->
  gw_atR 0x9b678 (gzw (gw_val rv rr)) (gzw rv) A O0 [] K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3
    s4 s5 s6 s7 s8 s9 s10 s11 P ms ->
  evt bsegs (gw_post Σ rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (None, gw_val rv rr) st) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros file rv rr O0 K sp gp tp A lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P ms Henv0 Htp
         Hlo Hrv (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI &
                  FR & _ & _).
  pose proof HI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hec2).
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ FR) as KFR. clear FR.
  zstep.
  unfold keep in KI, KFR.
  apply (gw_exit file (None, gw_val rv rr) O0 Σ0 Σ rao s0o s1o s2o sp gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m m2 lo);
    [exact Henv0| exact Htp| exact KI| exact KFR| | exact Hfc| exact Hlo].
  unfold gw_R. cbn [fst snd].
  split; [split; [reflexivity| exact I]|].
  split; [destruct rr; cbn [gw_val]; unfold Z_ERRNO, in_int in *; lia| split; [reflexivity| exact Hec2]].
Qed.

(** From gz_error's entry (the buffers gone, what the gz layer owns the state block, the message and the path) to
    gzclose_w's post: gz_error(state, Z_OK, NULL), free(path), close(fd), free(state), the result.  The budget so far
    leaves gz_error's credit and live chunks. *)
Lemma gw_tailA : forall (g : G) (f : option G) (file rv CT : Z) (Σ0 Σ : rts RT) (st : St) (PMc : Model -> Prop)
    (mo0 : Model) (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte),
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> gz_ok g -> msg_ok g -> in_int rv ->
  Forall (fun iv => addr (g_self g) + 248 <= fst iv \/ snd iv <= addr (g_self g))
    (fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ->
  (forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63) ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ (WalkB.pin PMc mo0)
    (gw_atX 0x9b62c 0x88d4c (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0) (wz 2147450880)
       (gzw rv) (addr (g_self g)) (owned f)
       ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
       sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
        /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
       (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
       (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g)))) cf ->
  implMA bsegs node nstep obsF (gw_tail g rv) st
    (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_e Hcpc_c Hcpc_f Hpc_e cfk_of cstack_of cpc_of pc_of gbind_mbind gret_mret.
  intros g f file rv CT Σ0 Σ st PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp
         start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk
         Hcr Hlvr Hms Hfd HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  destruct (asta_eq RT Σ _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> &
                   (-> & -> & ->) & Hfc & HI & [Bcr Blen] & FR & Hhead & Hpcs).
  pose proof HI as (_ & Hfrm1 & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _ & HecI).
  (* errno's cell lies in the image, below the frame (close's footprint) *)
  pose proof (af_sp0_range RT AF Σ m1 HART1) as Hsp0r.
  assert (HXf3 : forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp ->
                   outside ERRNO_IV (bv_unsigned x)).
  { intros x Hx. unfold ERRNO_IV, TP_A. cbn [outside]. split; [|exact I]. unfold SEGTOP_A in Hsp0r. lia. }
  (* gz_error(state, Z_OK, NULL) *)
  unfold gw_tail. rewrite (gbind_mbind _ _ (gz_error gops g Z_OK None)).
  pose proof (HERR g Z_OK None 0 [(fst (g_path g), zlen (snd (g_path g)) + 1)] nxt inp outp start skip how eof past rst
                pad0 pad1 ltac:(unfold in_int, Z_OK; lia) ltac:(unfold in_int; lia) HA0 ltac:(unfold GZ_STATE_SIZE; lia)
                Hplen (or_introl eq_refl) ltac:(cbn; lia) HOr Hmok Hmr) as HE.
  cbv zeta in HE. rewrite Hpc_e in HE.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HAe.
  { exact HE. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI Htp). }
  { split; [exact Hhead|]. split; [exact Hpcs|]. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity| reflexivity]. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ Hvs) as Ec. lia. }
  { rewrite Efr1. lia. }
  { lia. }
  { lia. }
  intros g' st1 cf1 (Σ1 & HAs1 & Hfr1 & Hcr1 & Hsp01 & Hvs1 & Hlv1 & Hlk1).
  (* gz_error's result: no message, the rest of the handle g's *)
  destruct (asta_eq RT Σ1 _ _ cf1 HAs1) as (ms1 & [Hp1 _] & _).
  destruct Hp1 as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & q14 & q15 & q16 & q17 &
                   _ & _ & _ & _ & _ & HR1).
  destruct HR1 as ((h' & e' & msg' & Eg' & _ & _) & _ & Hnone & _).
  subst g'. pose proof (Hnone eq_refl) as En. change (msg' = None) in En. subst msg'. clear Hnone.
  cbv beta.
  change (implMA bsegs node nstep obsF
            (gbind gops (gfree gops (Some (fst (g_path g)))) (fun _ =>
             gbind gops (c_close gops (g_fd g)) (fun rr =>
             gbind gops (gfree gops (Some (g_self g))) (fun _ =>
             gret gops (None, gw_val rv rr))))) st1
            (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf1).
  rewrite (gbind_mbind _ _ (gfree gops (Some (fst (g_path g))))).
  (* to free(path)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _
           (gw_atX 0x9b648 0x58a6c (fun a0 _ _ => a0 = wz (addr (fst (g_path g)))) (wz 2147450880) (gzw rv)
              (addr (g_self g)) (owned f)
              [(g_self g, GZ_STATE_SIZE); (fst (g_path g), zlen (snd (g_path g)) + 1)]
              sp gp tp lo c s m Σ0 Σ1 st1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT <= rt_credit RT Σ1
               /\ (length (rt_live RT Σ1) <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (gw_hde g h' e' nxt inp outp start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr bsegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf1 mat_stable_true (asta_pin RT Σ1 _ _ cf1 HAs1)).
  { intros ms [Hpost Haft].
    eapply (gwA_aE g h' e').
    7: exact (gw_after 0x9b62c _ _ _ _ _ _ [] _ sp gp tp lo c s st st1 m m1 Σ0 Σ Σ1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 _ _ ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI FR Hfr1 Hsp01 Hlk1 (fun _ _ => I)
                (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf HecI) Hpost Haft).
    - exact HA0.
    - exact HA1.
    - left. reflexivity.
    - intros m2 a0' (_ & _ & _ & Hh2 & _). exact Hh2.
    - intros m2 Hk2. eapply (gw_path_keeps m1 m2 _ _ _ Hpcs _ Hk2). Unshelve. right. left. reflexivity.
    - split; lia. }
  intros ms2 c2 Hat2 HA2.
  destruct Hat2 as (m2 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & -> & ->
                    & Hfc2 & HI2 & [Bcr2 Blen2] & FR2 & Hhead2 & _).
  pose proof HI2 as (_ & Hfrm2 & _ & HART2 & _ & _ & _ & _ & _ & Efr2 & Esp2 & _ & Hec2).
  destruct (gwI_self _ _ _ _ _ _ _ _ _ _ _ _ (g_self g) HI2 ltac:(left; reflexivity)) as (_ & _ & HAst2 & _).
  (* free(path) *)
  pose proof (Hfree [(g_self g, GZ_STATE_SIZE)] [] (fst (g_path g)) (zlen (snd (g_path g)) + 1)) as HF.
  rewrite Hcpc_f in HF.
  eapply (implMA_callAu RT nstep Hnobs env frame addr cl_live cl_frames).
  17: exact HA2.
  { exact HF. }
  { apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact gw_site_p|].
    left. rewrite unsigned_lit by lia. rewrite Esp32. lia. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI2 Htp). }
  { reflexivity. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc2. }
  { exact (pin_fdfs_only _ (cfg_model cf1) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf1) mat_stable_true). }
  { exact HART2. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI2 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ1 (eq_trans Hvs1 Hvs)) as Ec. lia. }
  { rewrite Efr2. lia. }
  { lia. }
  { lia. }
  intros u st2 cf2 (Σ2 & HA3 & Hfr2' & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  cbv beta. rewrite (gbind_mbind _ _ (c_close gops (g_fd g))).
  (* to close's entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _
           (gw_atX 0x9b664 0xc7168 (fun a0 _ _ => a0 = wz (g_fd g)) (wz 2147450880) (gzw rv)
              (addr (g_self g)) (owned f) [(g_self g, GZ_STATE_SIZE)]
              sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT <= rt_credit RT Σ2
               /\ (length (rt_live RT Σ2) <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (gw_hde g h' e' nxt inp outp start skip how eof past rst pad0 pad1) (fun _ => True))
           cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HA3)).
  { intros ms [Hpost Haft].
    eapply (gwA_aP g h' e' _ _ _ (addr (g_self g) + GZ_STATE_SIZE)).
    10: exact (gw_after 0x9b648 _ _ _ _ _ _ [] _ sp gp tp lo c s st1 st2 m m2 Σ0 Σ1 Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 (fun _ _ _ _ => True) u ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI2 FR2 Hfr2' Hsp02
                 Hlk2 (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec2) Hpost Haft).
    - exact HA0.
    - exact HA1.
    - left. reflexivity.
    - left. reflexivity.
    - unfold GZ_STATE_SIZE. lia.
    - lia.
    - exact Hhead2.
    - intros m3 _. exact I.
    - split; lia. }
  intros ms3 c3 Hat3 HA4.
  destruct Hat3 as (m3 & v0 & v1 & v2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F3 & fc3 & -> & ->
                    & Hfc3 & HI3 & [Bcr3 Blen3] & FR3 & Hhead3 & _).
  pose proof HI3 as (_ & Hfrm3 & _ & HART3 & _ & _ & _ & _ & _ & Efr3 & Esp3 & _ & Hec3).
  (* close(fd) *)
  pose proof (HCLOSE [(g_self g, GZ_STATE_SIZE)] (g_fd g) ltac:(unfold in_int; lia)) as HCl. rewrite Hcpc_c in HCl.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HA4.
  { exact HCl. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI3 Htp). }
  { split; [exact (Hwr_frame _ _ _ _ _ _ _ _ Hfrm3 Hwr0)| split; [reflexivity| exact Hec3]]. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc3. }
  { exact (pin_fdfs_only _ (cfg_model cf2) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf2) mat_stable_true). }
  { exact HART3. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI3 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ2 (eq_trans Hvs2 (eq_trans Hvs1 Hvs))) as Ec. lia. }
  { rewrite Efr3. lia. }
  { lia. }
  { lia. }
  intros rr st3 cf3 (Σ3 & HA5 & Hfr3' & Hcr3 & Hsp03 & Hvs3 & Hlv3 & Hlk3).
  cbv beta. rewrite (gbind_mbind _ _ (gfree gops (Some (g_self g)))).
  (* to free(state)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ3 (fun _ => True) (cfg_model cf3) _
           (gw_atX 0x9b678 0x58a6c (fun a0 _ _ => a0 = wz (addr (g_self g))) (gzw (gw_val rv rr)) (gzw rv)
              (addr (g_self g)) (owned f) [(g_self g, GZ_STATE_SIZE)]
              sp gp tp lo c s m Σ0 Σ3 st3 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT <= rt_credit RT Σ3
               /\ (length (rt_live RT Σ3) <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (gw_hde g h' e' nxt inp outp start skip how eof past rst pad0 pad1) (fun _ => True))
           cf3 mat_stable_true (asta_pin RT Σ3 _ _ cf3 HA5)).
  { intros ms [Hpost Haft].
    eapply (gwA_aC g h' e' rv rr _ _ _ (addr (g_self g) + GZ_STATE_SIZE)).
    6: exact (gw_after 0x9b664 _ _ _ _ _ _ ERRNO_IV _ sp gp tp lo c s st2 st3 m m3 Σ0 Σ2 Σ3 ra s0 s1 s2 s3 s4 s5 s6 s7 s8
                s9 s10 s11 gw_closeR rr ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI3 FR3 Hfr3' Hsp03 Hlk3
                (fun _ H => H) HXf3 (fun _ _ _ HR => proj2 HR) Hpost Haft).
    - left. reflexivity.
    - unfold GZ_STATE_SIZE. lia.
    - exact Hhead3.
    - intros m4 _. exact I.
    - split; lia. }
  intros ms4 c4 Hat4 HA6.
  destruct Hat4 as (m4 & w0 & w1 & w2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F4 & fc4 & -> & ->
                    & Hfc4 & HI4 & [Bcr4 Blen4] & FR4 & _ & _).
  pose proof HI4 as (_ & _ & _ & HART4 & _ & _ & _ & _ & _ & Efr4 & Esp4 & Hlk4 & Hec4).
  destruct (gwI_self _ _ _ _ _ _ _ _ _ _ _ _ (g_self g) HI4 ltac:(left; reflexivity)) as (_ & _ & HAst4 & _).
  (* free(state) *)
  pose proof (Hfree [] [] (g_self g) GZ_STATE_SIZE) as HFs. rewrite Hcpc_f in HFs.
  eapply (implMA_callAu RT nstep Hnobs env frame addr cl_live cl_frames).
  17: exact HA6.
  { exact HFs. }
  { apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact gw_site_s|].
    left. rewrite unsigned_lit by lia. rewrite Esp32. lia. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI4 Htp). }
  { reflexivity. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc4. }
  { exact (pin_fdfs_only _ (cfg_model cf3) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf3) mat_stable_true). }
  { exact HART4. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI4 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ3 (eq_trans Hvs3 (eq_trans Hvs2 (eq_trans Hvs1 Hvs)))) as Ec. lia. }
  { rewrite Efr4. lia. }
  { lia. }
  { lia. }
  intros u' st4 cf4 (Σ4 & HA7 & Hfr4' & Hcr4 & Hsp04 & Hvs4 & Hlv4 & Hlk4').
  cbv beta. rewrite gret_mret.
  apply (implMA_ret_evt RT AF nstep _ _ _ Σ4 (fun _ => True) (cfg_model cf4) _
           (gw_post Σ4 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (None, gw_val rv rr) st4) cf4
           mat_stable_true (asta_pin RT Σ4 _ _ cf4 HA7)).
  - intros ms [Hpost Haft].
    exact (gwA_aS file rv rr (owned f) _ sp gp tp (addr (g_self g)) lo c s m m4 Σ0 Σ4 st4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 _ ms Henv0 Htp Hlo32 Hrv
             (gw_after 0x9b678 _ _ _ _ _ _ [] _ sp gp tp lo c s st3 st4 m m4 Σ0 Σ3 Σ4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 (fun _ _ _ _ => True) u' ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI4 FR4 Hfr4' Hsp04
                Hlk4' (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec4) Hpost Haft)).
  - intros c' H. destruct (asta_unpin RT Σ4 (fun _ => True) _ _ c' H) as [HA' _].
    exists Σ4. split; [exact HA'|].
    split; [rewrite Hfr4'; exact Efr4|]. split; [cbn [fst cr_backo]; lia|]. split; [rewrite Hsp04; exact Esp4|].
    split; [exact (eq_trans Hvs4 (eq_trans Hvs3 (eq_trans Hvs2 (eq_trans Hvs1 Hvs))))|]. split; [lia|].
    exact (live_keep_trans _ _ _ _ _ _ _ Hlk4 Hlk4').
Qed.

(** ** The buffers: deflateEnd and free(out) unless direct, free(in) *)

(** A runtime callee by its [call_contract_Au], with nothing after it in the model action (PGzclose_rB's). *)
Lemma implMA_callAu0 : forall {A : Type} (act : @M St A) s (Q : A -> St -> config -> Prop) pc stk fk cr lv O X K O'
    pre Bs R (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_Au addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O act X K O' pre Bs R ->
  unwind_ch m ra s0 sp ->
  env_A Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (Bs c s m sp) ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc pc m)) cf ->
  (forall r s' cf', (exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post bsegs (env_A Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O'
                       R r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r)) -> Q r s' cf') ->
  implMA bsegs node nstep obsF act s Q cf.
Proof using.
  intros A act s Q pc stk fk cr lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
         s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf HC0 Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr
         Hlv0 HA Hk.
  eapply implMA_mono; [exact (HC0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6 F fc m c s lo Σ PMc cf Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil
                               Hfk Hcr Hlv0 HA)|].
  exact Hk.
Qed.

(** What gzclose_w does once gz_comp has run (the plain model, cut at its callees): with buffers,
    deflateEnd and free(out) unless direct, then free(in). *)
Definition gw_bufs (g : G) : M St unit :=
  if negb (g_size g =? 0) then
    gbind gops (if g_direct g =? 0 then
                  gbind gops (match s_z (g_strm g) with
                              | ZDef d => gbind gops (gd_end gops d) (fun _ => gret gops tt)
                              | _ => gunr gops
                              end) (fun _ => gfree gops (b_ptr (g_out g)))
                else gret gops tt) (fun _ => gfree gops (b_ptr (g_in g)))
  else gret gops tt.

(** At 0x8b098 (size's check passed, a0 = &state->size): a0 := size. *)
Lemma gwA_wS : forall (g : G) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  0 <= g_size g < 2 ^ 31 ->
  gw_atP 0x9b5b8 (eq (wz (addr (g_self g) + 40))) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ
    st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
    (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms ->
  evt bsegs (gw_atP 0x9b5bc (eq (wz (g_size g))) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ
               st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros g O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp start skip
         how eof past rst pad0 pad1 Pm ms Hsz
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & <- & Hfc &
          HI & HB & FR & Hhd & Hpm).
  pose proof Hhd as Hh. unfold head_cells, gz_head in Hh.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  zstep. rewrite sx32_wz by lia.
  unfold keep in KI, Khd.
  apply evt_done. unfold gw_atP. do 19 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** At 0x8b09c, size = 0: beqz to 0x8b0fc. *)
Lemma gwA_wZ : forall (g : G) (A : Z) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell)
    (Pm : mem -> Prop) ms,
  g_size g = 0 ->
  gw_atP 0x9b5bc (eq (wz (g_size g))) (wz 2147450880) s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 Bud hd Pm ms ->
  evt bsegs (gw_atP 0x9b61c (fun _ => True) (wz 2147450880) s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4
               s5 s6 s7 s8 s9 s10 s11 Bud hd Pm) ms.
Proof using.
  intros g A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm ms Hsz
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & <- & Hfc &
          HI & HB & FR & Hhd & Hpm).
  rewrite Hsz.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  zstep. if_lit.
  unfold keep in KI, Khd.
  apply evt_done. unfold gw_atP. do 19 eexists. split; [reflexivity|].
  split; [exact I|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** At 0x8b09c, size <> 0: direct's check passes; a0 := direct; direct = 0: a0 := the stream; jal deflateEnd. *)
Lemma gwA_wD : forall (g : G) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  g_size g <> 0 -> 0 <= g_size g < 2 ^ 31 -> g_direct g = 0 ->
  gw_atP 0x9b5bc (eq (wz (g_size g))) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o
    s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms ->
  evt bsegs (gw_atX 0x9b5e4 0x9bff0 (fun a0 _ _ => a0 = wz (addr (g_self g) + 136)) (wz 2147450880) s2v
               (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp start skip
         how eof past rst pad0 pad1 Pm ms HA0 HA1 Hself Hsz Hszr Hdir
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & <- & Hfc &
          HI & HB & FR & Hhd & Hpm).
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m1 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m1 (addr (g_self g) + 64). hb (addr (g_self g) + 64).
  pose proof Hhd as Hh. unfold head_cells, gz_head in Hh. rewrite Hdir in Hh.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  zstep. br K.
  do 5 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. first [if_lit | br K2].
  do 2 zstep.
  unfold keep in KI, Khd.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** At 0x8b09c, size <> 0: direct's check passes; a0 := direct; direct <> 0: to 0x8b0e0. *)
Lemma gwA_wI : forall (g : G) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  g_size g <> 0 -> 0 <= g_size g < 2 ^ 31 -> g_direct g <> 0 -> - 2 ^ 31 <= g_direct g < 2 ^ 31 ->
  gw_atP 0x9b5bc (eq (wz (g_size g))) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o
    s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms ->
  evt bsegs (gw_atP 0x9b600 (fun _ => True) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao
               s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp start skip
         how eof past rst pad0 pad1 Pm ms HA0 HA1 Hself Hsz Hszr Hdir Hdirr
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & <- & Hfc &
          HI & HB & FR & Hhd & Hpm).
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m1 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m1 (addr (g_self g) + 64). hb (addr (g_self g) + 64).
  pose proof Hhd as Hh. unfold head_cells, gz_head in Hh.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  zstep. br K.
  do 5 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K2.
  2: { exfalso. apply Hdir.
       try (change 18446744073709551615 with (Z.ones 64) in K2; rewrite Z.land_ones in K2 by lia).
       apply (mod64_int_eq_l _ _ K2); lia. }
  unfold keep in KI, Khd.
  apply evt_done. unfold gw_atP. do 19 eexists. split; [reflexivity|].
  split; [exact I|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** From deflateEnd's return (0x8b0c4): out's check passes; a0 := out; jal free. *)
Lemma gwA_aD : forall (g : G) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z) (sp gp tp : word) (lo : Z) (c : Cl)
    (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (Bud : Prop) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop)
    (P : mem -> word -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  In (addr (g_self g), kb) K -> addr (g_self g) + 136 <= kb ->
  rw_cells bsegs m1 (addr (g_self g)) (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
  gw_atR 0x9b5e4 (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 P ms ->
  evt bsegs (gw_atX 0x9b600 0x58a6c (fun a0 _ _ => a0 = wz outp) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp
               lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp
         start skip how eof past rst pad0 pad1 Pm P ms HA0 HA1 Hself HK Hkb Hhead HPm HB Hat.
  pose proof (gw_RtoP 0x9b5e4 _ _ _ _ _ K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P
                Bud (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms HK
                ltac:(unfold head_cells; rewrite gz_head_size; change (Z.of_nat 136) with 136; lia)
                Hhead HPm HB Hat)
    as (m2 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & _ & Hfc & HI &
        _ & FR & Hhead2 & Hpm2).
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g) + 56). hb (addr (g_self g) + 56).
  pose proof Hhead2 as Hh. unfold head_cells, gz_head in Hh.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2 Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep. first [if_lit | br K1].
  do 2 zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** At 0x8b0e0 (free(out)'s return, or a direct handle): in's check passes; a0 := in; jal free. *)
Lemma gwA_pO : forall (g : G) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  gw_atP 0x9b600 (fun _ => True) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o
    s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms ->
  evt bsegs (gw_atX 0x9b61c 0x58a6c (fun a0 _ _ => a0 = wz inp) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp
               lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp start skip
         how eof past rst pad0 pad1 Pm ms HA0 HA1 Hself
         (m2 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & _ & Hfc & HI &
          HB & FR & Hhead2 & Hpm2).
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g) + 48). hb (addr (g_self g) + 48).
  pose proof Hhead2 as Hh. unfold head_cells, gz_head in Hh.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep. first [if_lit | br K1].
  do 2 zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** At 0x8b0fc (the buffers gone): a0 := the state block, a1 := 0, a2 := 0; gz_error(state, Z_OK, NULL).  What the
    gz layer owns is reordered for gz_error's statement (the message, then the path). *)
Lemma gwA_wE : forall (g : G) (O0 : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell)
    (Pm : mem -> Prop) (Pa0 : word -> Prop) ms,
  gw_atP 0x9b61c Pa0 (wz 2147450880) s2v (addr (g_self g)) O0
    ((g_self g, GZ_STATE_SIZE) :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) sp gp tp lo c s m Σ0 Σ st
    rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm ms ->
  evt bsegs (gw_atX 0x9b62c 0x88d4c (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0)
               (wz 2147450880) s2v (addr (g_self g)) O0
               ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
               sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm) ms.
Proof using Hlaws client.
  intros g O0 sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm Pa0 ms
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & _ & Hfc &
          HI & HB & FR & Hhd & Hpm).
  pose proof (gwI_perm sp tp lo c s m Σ0 O0 _ ((g_self g, GZ_STATE_SIZE) :: msg_allocs g
                ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) Σ st m1 HI
                (perm_skip _ (Permutation_cons_append (msg_allocs g) _))) as HI'.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  pose proof (keep_intro _ HI') as KI. clear HI HI'.
  do 4 zstep.
  unfold keep in Khd, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [split; [reflexivity| split; reflexivity]|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** What deflateEnd's call needs of a compressing handle with buffers (PGzclose_rB's [gc_iend_pre], for the
    deflate state). *)
Lemma gw_dend_pre : forall (g : G) (pi po : ptr) (d : DS),
  s_z (g_strm g) = ZDef d -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> g_size g <> 0 ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  owned (Some g) = ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                    :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) ++ dblocks d
  /\ disj_all ((addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
               :: fp_of addr (dblocks d))
       [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM);
        (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))]
  /\ owned_in addr ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                    :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
       [(addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)]
  /\ Forall (fun iv => addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE <= fst iv \/ snd iv <= addr (g_self g) + GZ_OFF_STRM)
       (fp_of addr (dblocks d))
  /\ Forall (fun iv => 0 < fst iv) (fp_of addr (dblocks d))
  /\ (forall sp', kx_off addr (((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                                :: (po, zlen (b_data (g_out g))) :: (fst (g_path g), zlen (snd (g_path g)) + 1)
                                :: msg_allocs g) ++ dblocks d) sp'
                    [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM);
                     (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))])
  /\ (forall iv, In iv (fp_of addr (dblocks d)) -> In iv (fp_of addr (owned (Some g)))).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros g pi po d Ez Ein Eout Hsz Hdisj Hrng.
  pose proof Hdisj as D.
  change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g)))
    in D.
  destruct D as [Dself Downed]. cbn [fst snd] in Dself. rewrite Forall_forall in Dself.
  assert (Hdb : forall iv, In iv (fp_of addr (dblocks d)) -> In iv (fp_of addr (gz_owned dblocks iblocks g))).
  { intros iv Hiv. unfold gz_owned, z_allocs. rewrite Ez. unfold fp_of in Hiv |- *. rewrite map_app.
    apply in_or_app. right. cbn [map]. right. rewrite map_app. apply in_or_app. right. exact Hiv. }
  assert (Hpin : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                   (fp_of addr (gz_owned dblocks iblocks g))).
  { exact (in_fp addr _ _ (in_owned_path dblocks iblocks g)). }
  assert (Dpath : Forall (fun jv => addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1) <= fst jv
                                    \/ snd jv <= addr (fst (g_path g))) (fp_of addr (dblocks d))).
  { unfold gz_owned, z_allocs in Downed. rewrite Ez in Downed. unfold fp_of in Downed |- *. rewrite map_app in Downed.
    apply gw_disj_tail in Downed. cbn [map ivs_disjoint] in Downed. destruct Downed as [Dp _].
    rewrite map_app in Dp. apply Forall_app in Dp. destruct Dp as [_ Dp]. cbn [fst snd] in Dp. exact Dp. }
  split.
  { cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, z_allocs, buf_allocs, msg_allocs. rewrite Ez, Ein, Eout.
    replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsz).
    destruct (g_msg g) as [[p bs]|]; reflexivity. }
  split.
  { pose proof (Dself _ Hpin) as Dp. cbn [fst snd] in Dp.
    unfold disj_all. constructor; [|constructor; [|constructor]]; cbn [fst snd disjoint_from].
    - split; [unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|]. apply gw_disj_forall. rewrite Forall_forall.
      intros jv Hj. pose proof (Dself _ (Hdb _ Hj)) as Dj. unfold GZ_OFF_STRM, GZ_STATE_SIZE in *. lia.
    - split; [unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE in *; lia|].
      apply gw_disj_forall. rewrite Forall_forall in Dpath |- *. intros jv Hj. pose proof (Dpath _ Hj). lia. }
  split.
  { apply Forall_cons; [| apply Forall_nil]. exists (addr (g_self g)), (addr (g_self g) + GZ_STATE_SIZE).
    split; [cbn [fp_of map fst snd]; left; reflexivity|].
    cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE. lia. }
  split.
  { rewrite Forall_forall. intros jv Hj. pose proof (Dself _ (Hdb _ Hj)) as Dj.
    unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *. lia. }
  split.
  { pose proof Hrng as R. rewrite Forall_forall in R |- *. intros jv Hj.
    assert (Hj' : In jv (gz_fp addr dblocks iblocks g)).
    { change (In jv ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. exact (Hdb _ Hj). }
    exact (proj1 (R _ Hj')). }
  split.
  { intros sp'. unfold kx_off. apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; left;
      (apply Forall_cons; [| apply Forall_nil]).
    - exists (addr (g_self g)), (addr (g_self g) + GZ_STATE_SIZE). split; [cbn [fp_of map app fst snd]; left; reflexivity|].
      cbn [fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. lia.
    - exists (addr (fst (g_path g))), (addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)).
      split; [cbn [fp_of map app fst snd]; right; right; right; left; reflexivity|]. cbn [fst snd]. lia. }
  intros iv Hiv. right. exact (Hdb iv Hiv).
Qed.

(** From free(in)'s entry (what the gz layer owns: the state block, in, the path and the message) to gzclose_w's
    post: free(in), then the tail. *)
Lemma gw_freeinA : forall (g : G) (pi : ptr) (n : Z) (f : option G) (file rv CT : Z) (Σ0 Σ : rts RT) (st : St)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte),
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> gz_ok g -> msg_ok g -> in_int rv ->
  Forall (fun iv => addr (g_self g) + 248 <= fst iv \/ snd iv <= addr (g_self g))
    (fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ->
  (forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63) ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ (WalkB.pin PMc mo0)
    (gw_atX 0x9b61c 0x58a6c (fun a0 _ _ => a0 = wz (addr pi)) (wz 2147450880) (gzw rv) (addr (g_self g)) (owned f)
       ((g_self g, GZ_STATE_SIZE) :: (pi, n) :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
       sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
        /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
       (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
       (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g)))) cf ->
  implMA bsegs node nstep obsF (gfree gops (Some pi)) st
    (fun _ s' cf' => implMA bsegs node nstep obsF (gw_tail g rv) s'
                       (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf') cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree Hcr_e Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_e Hcpc_c Hcpc_f Hpc_e cfk_of cstack_of cpc_of pc_of gbind_mbind gret_mret.
  intros g pi n f file rv CT Σ0 Σ st PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp
         start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk
         Hcr Hlvr Hms Hfd HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  destruct (asta_eq RT Σ _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & -> &
                   Hfc & HI & [Bcr Blen] & FR & Hhead & Hpcs).
  pose proof HI as (_ & _ & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _ & Hec1).
  destruct (gwI_self _ _ _ _ _ _ _ _ _ _ _ _ (g_self g) HI ltac:(left; reflexivity)) as (_ & _ & HAst1 & _).
  (* free(in) *)
  pose proof (Hfree [(g_self g, GZ_STATE_SIZE)] ((fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) pi n)
    as HFi.
  rewrite Hcpc_f in HFi.
  eapply implMA_callAu0.
  17: exact HAe.
  { exact HFi. }
  { apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact gw_site_i|].
    left. rewrite unsigned_lit by lia. rewrite Esp32. lia. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI Htp). }
  { reflexivity. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ Hvs) as Ec. lia. }
  { rewrite Efr1. lia. }
  { lia. }
  { lia. }
  intros u st2 cf2 (Σ2 & HT2 & Hfr2 & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  cbv beta.
  (* to gz_error's entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _
           (gw_atX 0x9b62c 0x88d4c (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0)
              (wz 2147450880) (gzw rv) (addr (g_self g)) (owned f)
              ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
              sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ2
               /\ (length (rt_live RT Σ2) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr bsegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HT2)).
  { intros ms [Hpost Haft].
    eapply gwA_wE.
    eapply (gw_RtoP 0x9b61c _ _ _ _ _ _ (addr (g_self g) + GZ_STATE_SIZE) sp gp tp lo c s m m1 Σ0 Σ2 st2 ra s0 s1 s2 s3
              s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ ms).
    6: exact (gw_after 0x9b61c _ _ _ _ _ _ [] _ sp gp tp lo c s st st2 m m1 Σ0 Σ Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 (fun _ _ _ _ => True) u ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI FR Hfr2 Hsp02
                Hlk2 (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec1) Hpost Haft).
    - left. reflexivity.
    - unfold head_cells. rewrite gz_head_size. change (Z.of_nat 136) with 136. unfold GZ_STATE_SIZE. lia.
    - exact Hhead.
    - intros m2 Hk2. eapply (gw_path_keeps m1 m2 _ _ _ Hpcs _ Hk2). Unshelve. right. left. reflexivity.
    - split; lia. }
  intros ms3 c3 Hat3 HT3.
  apply (gw_tailA g f file rv CT Σ0 Σ2 st2 (fun _ => True) (cfg_model cf2) c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
           s10 s11 c s m lo nxt inp outp start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp
           Hwr0 Hlo Hsp Hcall Hceil (eq_trans Hvs2 Hvs) Hfk Hcr Hlvr mat_stable_true fdfs_only_true).
  eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
Qed.

(** From deflateEnd's entry (a compressing handle with buffers) to gzclose_w's post: deflateEnd, free(out), then
    free(in) and the tail. *)
Lemma gw_dendA : forall (g : G) (pi po : ptr) (d : DS) (f : option G) (file rv CT : Z) (Σ0 Σ : rts RT) (st : St)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z) (nxt start skip how eof past rst ni no ti to ao : Z)
    (pad0 pad1 p1 p2 : list byte),
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> gz_ok g -> msg_ok g -> in_int rv ->
  Forall (fun iv => addr (g_self g) + 248 <= fst iv \/ snd iv <= addr (g_self g))
    (fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ->
  (forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63) ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  s_z (g_strm g) = ZDef d -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> g_size g <> 0 ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  addr (g_self g) mod 8 = 0 ->
  ASTA RT Σ (WalkB.pin PMc mo0)
    (gw_atX 0x9b5e4 0x9bff0 (fun a0 _ _ => a0 = wz (addr (g_self g) + 136)) (wz 2147450880) (gzw rv)
       (addr (g_self g)) (owned f) (owned (Some g)) sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
        /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
       (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
       (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g))
                  /\ rw_cells bsegs m1 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
                  /\ zrd (gz_live g) m1 (addr (g_self g) + GZ_OFF_STRM) d)) cf ->
  implMA bsegs node nstep obsF (gbind gops (gd_end gops d) (fun _ => gret gops tt)) st
    (fun _ x1 y1 => implMA bsegs node nstep obsF (gfree gops (Some po)) x1
       (fun _ x2 y2 => implMA bsegs node nstep obsF (gfree gops (Some pi)) x2
          (fun _ x3 y3 => implMA bsegs node nstep obsF (gw_tail g rv) x3
                            (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) y3) y2)
       y1) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree HDEND Hcr_e Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_d Hstk_e Hcpc_d Hcpc_c Hcpc_f Hpc_e cfk_of cstack_of cpc_of pc_of gbind_mbind gret_mret.
  intros g pi po d f file rv CT Σ0 Σ st PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt start
         skip how eof past rst ni no ti to ao pad0 pad1 p1 p2 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall
         Hceil Hvs Hfk Hcr Hlvr Hms Hfd Ez Ein Eout Hsz Hdisj Hrng HA8 HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  destruct (gw_dend_pre g pi po d Ez Ein Eout Hsz Hdisj Hrng) as (EO & HKx & HOS & HSEP & HIP & HKO & Hdb).
  destruct (asta_eq RT Σ _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & -> &
                   Hfc & HI & [Bcr Blen] & FR & Hhead & (Hpcs & ZS1 & ZR1)).
  pose proof (gwI_eqO _ _ _ _ _ _ _ _ _ _ _ _ _ EO HI) as HI'.
  pose proof HI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hec1).
  pose proof HI as (_ & _ & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _).
  (* deflateEnd(&state->strm) *)
  rewrite (gbind_mbind _ _ (gd_end gops d)).
  pose proof (HDEND ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                     :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
                (addr (g_self g) + GZ_OFF_STRM) ni (s_ain (g_strm g)) ti no ao to d (gz_live g) p1 p2 _ HKx HOS HSEP
                ltac:(unfold GZ_OFF_STRM; lia) ltac:(unfold GZ_OFF_STRM; clear - HA8; Z.div_mod_to_equations; lia) HIP)
    as DC.
  rewrite Hcpc_d in DC.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HAe.
  { exact DC. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI' Htp). }
  { split; [exact ZS1|]. split; [exact ZR1|]. split; [reflexivity| exact (HKO _)]. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ Hvs) as Ec. lia. }
  { rewrite Efr1. lia. }
  { lia. }
  { lia. }
  intros rc st2 cf2 (Σ2 & HT2 & Hfr2 & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  apply implMA_gret. cbv beta.
  (* to free(out)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _
           (gw_atX 0x9b600 0x58a6c (fun a0 _ _ => a0 = wz (addr po)) (wz 2147450880) (gzw rv) (addr (g_self g))
              (owned f)
              ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
               :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
              sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ2
               /\ (length (rt_live RT Σ2) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr bsegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HT2)).
  { intros ms [Hpost Haft].
    eapply (gwA_aD g (owned f) _ _ (addr (g_self g) + GZ_OFF_STRM)).
    9: exact (gw_after 0x9b5e4 _ _ _ _ _ _ [] _ sp gp tp lo c s st st2 m m1 Σ0 Σ Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 _ rc ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI' FR Hfr2 Hsp02 Hlk2 (fun _ _ => I)
                (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec1) Hpost Haft).
    - exact HA0.
    - exact HA1.
    - left. reflexivity.
    - left. reflexivity.
    - unfold GZ_OFF_STRM. lia.
    - exact Hhead.
    - intros m2 Hk2. eapply (gw_path_keeps m1 m2 _ _ _ Hpcs _ Hk2). Unshelve. right. left. reflexivity.
    - split; lia. }
  intros ms3 c3 Hat3 HT3.
  destruct Hat3 as (m3 & v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & -> & ->
                    & Hfc3 & HI3 & [Bcr3 Blen3] & FR3 & Hhead3 & Hcs3).
  pose proof HI3 as (_ & _ & _ & HART3 & _ & _ & _ & _ & _ & Efr3 & Esp3 & _ & Hec3).
  destruct (gwI_self _ _ _ _ _ _ _ _ _ _ _ _ (g_self g) HI3 ltac:(left; reflexivity)) as (_ & _ & HAst3 & _).
  (* free(out) *)
  pose proof (Hfree [(g_self g, GZ_STATE_SIZE); (pi, zlen (b_data (g_in g)))]
                ((fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) po (zlen (b_data (g_out g)))) as HFo.
  rewrite Hcpc_f in HFo.
  eapply implMA_callAu0.
  17: exact HT3.
  { exact HFo. }
  { apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact gw_site_o|].
    left. rewrite unsigned_lit by lia. rewrite Esp32. lia. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI3 Htp). }
  { reflexivity. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc3. }
  { exact (pin_fdfs_only _ (cfg_model cf2) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf2) mat_stable_true). }
  { exact HART3. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI3 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ2 (eq_trans Hvs2 Hvs)) as Ec. lia. }
  { rewrite Efr3. lia. }
  { lia. }
  { lia. }
  intros u st4 cf4 (Σ4 & HT4 & Hfr4 & Hcr4 & Hsp04 & Hvs4 & Hlv4 & Hlk4).
  cbv beta.
  (* to free(in)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ4 (fun _ => True) (cfg_model cf4) _
           (gw_atX 0x9b61c 0x58a6c (fun a0 _ _ => a0 = wz (addr pi)) (wz 2147450880) (gzw rv) (addr (g_self g))
              (owned f)
              ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
               :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
              sp gp tp lo c s m Σ0 Σ4 st4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ4
               /\ (length (rt_live RT Σ4) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr bsegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf4 mat_stable_true (asta_pin RT Σ4 _ _ cf4 HT4)).
  { intros ms [Hpost Haft].
    eapply (gwA_pO g (owned f)
              ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
               :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
              sp gp tp lo c s m Σ0 Σ4 st4 ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt (addr pi)
              (addr po) start skip how eof past rst pad0 pad1 _ ms HA0 HA1 ltac:(left; reflexivity)).
    eapply (gw_RtoP 0x9b600 _ _ _ _ _ _ (addr (g_self g) + GZ_STATE_SIZE) sp gp tp lo c s m m3 Σ0 Σ4 st4 ra s0 s1 s2 s3
              s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ ms).
    6: exact (gw_after 0x9b600 _ _ _ _ _ _ [] _ sp gp tp lo c s st2 st4 m m3 Σ0 Σ2 Σ4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 (fun _ _ _ _ => True) u ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI3 FR3 Hfr4 Hsp04
                Hlk4 (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec3) Hpost Haft).
    - left. reflexivity.
    - unfold head_cells. rewrite gz_head_size. change (Z.of_nat 136) with 136. unfold GZ_STATE_SIZE. lia.
    - exact Hhead3.
    - intros m2 Hk2. eapply (gw_path_keeps m3 m2 _ _ _ Hcs3 _ Hk2). Unshelve. right. right. left. reflexivity.
    - split; lia. }
  intros ms5 c5 Hat5 HT5.
  exact (gw_freeinA g pi (zlen (b_data (g_in g))) f file rv CT Σ0 Σ4 st4 (fun _ => True) (cfg_model cf4) c5 ra sp gp
           tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt (addr pi) (addr po) start skip how eof past rst pad0
           pad1 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil (eq_trans Hvs4 (eq_trans Hvs2 Hvs)) Hfk
           Hcr Hlvr mat_stable_true fdfs_only_true
           ltac:(eapply asta_mono; [exact HT5|]; intros x <-; exact Hat5)).
Qed.

(** From the test on size at 0x8b098 (the handle [g] after gz_comp, the result so far [rv] in s2) to gzclose_w's
    post: the buffers, then the tail. *)
Lemma gw_restA : forall (g : G) (f : option G) (file rv CT : Z) (Σ0 Σ : rts RT) (st : St) (PMc : Model -> Prop)
    (mo0 : Model) (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (nxt inp outp start skip ni no ti to how eof past rst ao : Z) (pad0 pad1 p1 p2 : list byte),
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> gz_ok g -> g_mode g = GZ_WRITE -> msg_ok g -> fresh_ok g ->
  in_int rv ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  addr (g_self g) mod 8 = 0 ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ (WalkB.pin PMc mo0)
    (gw_atP 0x9b5b8 (eq (wz (addr (g_self g) + 40))) (wz 2147450880) (gzw rv) (addr (g_self g)) (owned f)
       (owned (Some g)) sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
        /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
       (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
       (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g))
                  /\ rw_cells bsegs m1 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
                  /\ gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m1 (addr (g_self g) + GZ_OFF_STRM) g ti to)) cf ->
  implMA bsegs node nstep obsF (gbind gops (gw_bufs g) (fun _ => gw_tail g rv)) st
    (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree HDEND Hcr_e Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_d Hstk_e Hcpc_d Hcpc_c Hcpc_f Hpc_e cfk_of cstack_of cpc_of pc_of gunr_munr gbind_mbind gret_mret.
  intros g f file rv CT Σ0 Σ st PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp start
         skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 HA0 HA1 Hgok Hmode Hmok Hfresh Hrv Hfields Hdisj Hrng HA8
         Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk Hcr Hlvr Hms Hfd HA.
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  pose proof Hdisj as D.
  change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g)))
    in D.
  destruct D as [Dself _]. cbn [fst snd] in Dself.
  assert (HOr : Forall (fun iv => addr (g_self g) + 248 <= fst iv \/ snd iv <= addr (g_self g))
                  (fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)])).
  { constructor; [|constructor]. rewrite Forall_forall in Dself. apply Dself.
    exact (in_fp addr _ _ (in_owned_path dblocks iblocks g)). }
  assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs E. pose proof Hrng as R. rewrite Forall_forall in R.
    assert (Hin : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g)).
    { change (In (addr p, addr p + (zlen bs + 1))
                ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. exact (in_fp addr _ (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs E)). }
    pose proof (R _ Hin) as R'. cbn [fst snd] in R'. unfold zlen in R'. lia. }
  pose proof Hfields as (Fin & Fout & _).
  destruct (Z.eq_dec (g_size g) 0) as [Hsz0|Hsz].
  - (* no buffers: gz_error at once *)
    destruct (proj1 Hfresh Hsz0) as [_ Ezn].
    assert (EO : owned (Some g)
                 = (g_self g, GZ_STATE_SIZE) :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g).
    { cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, z_allocs, msg_allocs. rewrite Hsz0, Ezn.
      replace (0 =? 0) with true by reflexivity. cbn [app]. rewrite app_nil_r. reflexivity. }
    unfold gw_bufs. rewrite Hsz0. replace (negb (0 =? 0)) with false by reflexivity. cbv iota.
    apply implMA_gbind. apply implMA_gret. cbv beta.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc mo0 _
             (gw_atX 0x9b62c 0x88d4c (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0)
                (wz 2147450880) (gzw rv) (addr (g_self g)) (owned f)
                ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
                sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
                 /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
                (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
                (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g))))
             cf Hms HA).
    { intros ms Hat.
      eapply evt_cut; [exact (gwA_wS g _ _ sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt inp
                                outp start skip how eof past rst pad0 pad1 _ ms ltac:(lia) Hat)|].
      intros ms1 H1.
      eapply evt_cut; [exact (gwA_wZ g _ _ _ sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _
                                ms1 Hsz0 H1)|].
      intros ms2 H2.
      eapply gwA_wE.
      eapply gw_atP_conv; [exact EO| exact (fun H => H)| | exact H2]. intros m1 Hm1. exact (proj1 Hm1). }
    intros ms3 c3 Hat3 HT3.
    apply (gw_tailA g f file rv CT Σ0 Σ st PMc mo0 c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp
             outp start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil
             Hvs Hfk Hcr Hlvr Hms Hfd).
    eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
  - destruct (Fin Hsz) as (pi & Ein & Einp). subst inp.
    destruct (Z.eq_dec (g_direct g) 0) as [Hdir0|Hdir].
    + (* compressing: deflateEnd, free(out), free(in) *)
      destruct (Fout (conj Hsz (or_intror Hdir0))) as (po & Eout & Eoutp). subst outp.
      unfold gw_bufs.
      replace (negb (g_size g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hsz); reflexivity).
      rewrite Hdir0. replace (0 =? 0) with true by reflexivity. cbv iota.
      destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
      * (* no deflate state: the model has no path here *)
        apply implMA_gbind. apply implMA_gbind. apply implMA_gbind. cbv iota. rewrite gunr_munr. apply implMA_unr.
      * apply implMA_gbind. apply implMA_gbind. apply implMA_gbind. rewrite Ein, Eout.
        apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc mo0 _
                 (gw_atX 0x9b5e4 0x9bff0 (fun a0 _ _ => a0 = wz (addr (g_self g) + 136)) (wz 2147450880) (gzw rv)
                    (addr (g_self g)) (owned f) (owned (Some g)) sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8
                    s9 s10 s11
                    (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
                     /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
                    (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
                    (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g))
                               /\ rw_cells bsegs m1 (addr (g_self g) + GZ_OFF_STRM)
                                    (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
                               /\ zrd (gz_live g) m1 (addr (g_self g) + GZ_OFF_STRM) d))
                 cf Hms HA).
        { intros ms Hat.
          eapply evt_cut; [exact (gwA_wS g _ _ sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt
                                    (addr pi) (addr po) start skip how eof past rst pad0 pad1 _ ms ltac:(lia) Hat)|].
          intros ms1 H1.
          eapply (gwA_wD g (owned f) (owned (Some g)) sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9
                    s10 s11 _ nxt (addr pi)
                    (addr po) start skip how eof past rst pad0 pad1 _ ms1 HA0 HA1 ltac:(left; reflexivity) Hsz ltac:(lia)
                    Hdir0).
          eapply gw_atP_conv; [reflexivity| exact (fun H => H)| | exact H1].
          intros m1 (Hc1 & Hz1 & Hq1). unfold gz_zstate in Hq1. rewrite Ez in Hq1. destruct Hq1 as (Hq1 & _ & _).
          exact (conj Hc1 (conj Hz1 Hq1)). }
        intros ms3 c3 Hat3 HT3.
        exact (gw_dendA g pi po d f file rv CT Σ0 Σ st PMc mo0 c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s
                 m lo nxt start skip how eof past rst ni no ti to ao pad0 pad1 p1 p2 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0
                 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk Hcr Hlvr Hms Hfd Ez Ein Eout Hsz Hdisj Hrng HA8
                 ltac:(eapply asta_mono; [exact HT3|]; intros x <-; exact Hat3)).
      * (* an inflate state on a write handle: the model has no path here *)
        apply implMA_gbind. apply implMA_gbind. apply implMA_gbind. cbv iota. rewrite gunr_munr. apply implMA_unr.
    + (* direct: free(in) only *)
      destruct (proj2 Hfresh Hdir) as [Eout0 Ezn].
      assert (EO1 : owned (Some g)
                    = (g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                      :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g).
      { cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, z_allocs, buf_allocs, msg_allocs. rewrite Ezn, Ein, Eout0.
        replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsz).
        destruct (g_msg g) as [[p bs]|]; cbn [app]; rewrite ?app_nil_r; reflexivity. }
      unfold gw_bufs.
      replace (negb (g_size g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hsz); reflexivity).
      replace (g_direct g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hdir). cbv iota.
      apply implMA_gbind. apply implMA_gbind. apply implMA_gret. cbv beta. rewrite Ein.
      apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc mo0 _
               (gw_atX 0x9b61c 0x58a6c (fun a0 _ _ => a0 = wz (addr pi)) (wz 2147450880) (gzw rv) (addr (g_self g))
                  (owned f)
                  ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                   :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
                  sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
                   /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
                  (head_cells addr g nxt (addr pi) outp start skip how eof past rst pad0 pad1)
                  (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g))))
               cf Hms HA).
      { intros ms Hat.
        eapply evt_cut; [exact (gwA_wS g _ _ sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt
                                  (addr pi) outp start skip how eof past rst pad0 pad1 _ ms ltac:(lia) Hat)|].
        intros ms1 H1.
        eapply evt_cut; [exact (gwA_wI g (owned f) (owned (Some g)) sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5
                                  s6 s7 s8 s9 s10 s11 _ nxt
                                  (addr pi) outp start skip how eof past rst pad0 pad1 _ ms1 HA0 HA1
                                  ltac:(left; reflexivity) Hsz ltac:(lia) Hdir ltac:(lia) H1)|].
        intros ms2 H2.
        eapply (gwA_pO g (owned f)
                  ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                   :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
                  sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt (addr pi) outp
                  start skip how eof past rst pad0 pad1 _ ms2 HA0 HA1 ltac:(left; reflexivity)).
        eapply gw_atP_conv; [exact EO1| exact (fun H => H)| | exact H2]. intros m1 Hm1. exact (proj1 Hm1). }
      intros ms3 c3 Hat3 HT3.
      exact (gw_freeinA g pi (zlen (b_data (g_in g))) f file rv CT Σ0 Σ st PMc mo0 c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 c s m lo nxt (addr pi) outp start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmok Hrv
               HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk Hcr Hlvr Hms Hfd
               ltac:(eapply asta_mono; [exact HT3|]; intros x <-; exact Hat3)).
Qed.

(** ** The front: the pending seek, gz_zero, gz_comp *)

(** No head cells (a callee's entry carries the handle in [gzf] instead). *)
Lemma gw_cells_nil : forall (m1 : mem) (A : Z), 0 <= A < 2 ^ 63 -> rw_cells bsegs m1 A [].
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros m1 A H. unfold rw_cells, cells_at, bytes_at, wr_at. cbn [cells_wf cells_bytes cells_size length Z.of_nat].
  split; [split; [exact I|] |]; (split; [lia| split; [lia| intros i Hi; exfalso; lia]]).
Qed.

(** A callee's return with its memory and a0 named. *)
Lemma gw_atR_pin : forall rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10
    s11 (P : mem -> word -> Prop) ms,
  gw_atR rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P ms ->
  exists m2 a0, P m2 a0
    /\ gw_atR rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11
         (fun m' a' => m' = m2 /\ a' = a0) ms.
Proof using.
  intros rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P ms
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & E & Hfc & HI & FR &
          Hk & HP).
  exists m2, a0. split; [exact HP|].
  exists m2, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc.
  split; [exact E|]. split; [exact Hfc|]. split; [exact HI|]. split; [exact FR|]. split; [exact Hk| split; reflexivity].
Qed.

(** What gzclose_w does once it has called gz_comp (the result so far [rv1]): the buffers and the tail, the result
    the handle's err if gz_comp failed. *)
Definition gw_comp_k (rv1 : Z) : G * Z -> M St (option G * Z) :=
  fun y => match y with
           | (g2, r2) => gbind gops (gw_bufs g2) (fun _ => gw_tail g2 (if r2 =? -1 then g_err g2 else rv1))
           end.

(** 1.4: the ghost seek is (skip <> 0) (gz_ok): a zero ghost seek is a zero skip, and a nonzero one a nonzero skip. *)
Lemma gw_skip0 : forall g : G, gz_ok g -> g_seek g = 0 -> g_skip g = 0.
Proof.
  intros g H Hs. unfold gz_ok in H.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  match goal with H : g_seek g = (if g_skip g =? 0 then 0 else 1) |- _ => rewrite H in Hs end.
  destruct (g_skip g =? 0) eqn:E; [apply Z.eqb_eq; exact E | discriminate Hs].
Qed.

Lemma gw_skipne : forall g : G, gz_ok g -> g_seek g <> 0 -> g_skip g <> 0.
Proof.
  intros g H Hs. unfold gz_ok in H.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  match goal with H : g_seek g = (if g_skip g =? 0 then 0 else 1) |- _ => rewrite H in Hs end.
  destruct (g_skip g =? 0) eqn:E; [exfalso; apply Hs; reflexivity | apply Z.eqb_neq; exact E].
Qed.

(** From gzclose_w's entry, a writing handle with no seek pending: the frame pushed, s0 := the state block, the
    shadow base in s1, mode and seek read behind their checks; s2 := 0, gz_comp(state, Z_FINISH). *)
Lemma gwA_wN : forall (g : G)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT) (Bud : Prop),
  env_A Σ c s m (owned (Some g)) sp tp lo -> gzf s m (addr (g_self g)) (Some g) -> src_ok g ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> ART RT Σ m -> call_ok RT Σ m sp lo -> frm0 fc -> errno_cellA m ->
  g_mode g = GZ_WRITE -> g_seek g = 0 -> Bud ->
  evt bsegs (gw_atX 0x9b540 0x9a984 (fun a0 a1 _ => a0 = wz (addr (g_self g)) /\ a1 = wz 4) (wz 2147450880)
               (gzw Z_OK) (addr (g_self g)) (owned (Some g)) (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2 s3
               s4 s5 s6 s7 s8 s9 s10 s11 Bud [] (fun m1 => gzf s m1 (addr (g_self g)) (Some g)))
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc 0x9b4ac m).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF Halign Hzri Hzrd Hlaws client cfk_of.
  intros g ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
         Bud Henv Hf Hsrc Hlo HART Hcall Hfc Hec Hmd Hseek HB.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  laws.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hseg : 0x627000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  pose proof Hf as Hf0. destruct Hf0 as [_ Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]]. clear Hok.
  unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold entry_st.
  carve_frame 32%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 7 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  lazymatch goal with Hm : mem_inv bsegs m1 |- _ => rename Hm into Hmi1 end.
  unfold keep in Kenv, KART, Kec, Kf.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -32) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  assert (Hk1 : keeps bsegs (fp_of addr (owned (Some g))) m m1).
  { apply (disj_all_keeps bsegs _ _ m m1 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 _ g Kf Hsrc Hk1)
    as Hf1.
  pose proof (gwI_init sp tp lo c s m Σ _ m1 Kenv MU WM Hmi1 HART1 Hst ltac:(lia) Kec Hseg) as HI.
  pose proof (af_client_consts RT AF Σ m1 HART1) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART1 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m1 (addr (g_self g) + 24). hb (addr (g_self g) + 24).
  rd Hacc m1 (addr (g_self g) + 112). hb (addr (g_self g) + 112).
  clear Hacc.
  pose proof Hf1 as Hf2. destruct Hf2 as [[_ Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & _).
  unfold gz_head in Hhead.
  pose proof Hfields as Hfs. destruct Hfs as (_ & _ & _ & _ & _ & Hfskip & _).
  subst skip.
  pose proof (gw_skip0 g Hgok Hseek) as Hsk0.
  pose proof (keep_intro _ Hf1) as Kf1. clear Hf1.
  pose proof (keep_intro _ HI) as KI. clear HI.
  clear MU WM Hk1 Kenv KART Kec Kf.
  (* beqz s0: a handle *)
  zstep. br K.
  (* B (UBSan): the handle alignment check, and a1,s0,7; bnez a1 (0x9b510), the trap arm closed by UTrap from the
     section law Halign (every owned block is 8-aligned) *)
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as Hal8. cbn [GzContracts.owned gz_allocs fp_of map fst snd] in Hal8.
  apply Forall_cons_iff in Hal8. destruct Hal8 as [Hal8 _]. cbn [fst] in Hal8.
  zstep. zstep. ubr Kal.
  (* the shadow base; the check on mode passes; mode = GZ_WRITE *)
  do 8 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia. rewrite Hmd.
  do 3 zstep. first [if_lit | br K2].
  (* the check on seek passes; seek = 0: to 0x8b010 *)
  do 5 zstep. first [if_lit | br K3].
  zstep.
  zstep.
  lazymatch goal with |- context [bv_eqb ?x ?y] =>
    let Eb := fresh "Eb" in
    assert (Eb : bv_eqb x y = true) by (rewrite Hsk0; reflexivity); rewrite Eb; cbv iota end.
  (* li s2,0; li a1,4; mv a0,s0; jal gz_comp *)
  do 4 zstep.
  unfold keep in Kf1, KI.
  change (gzw Z_OK) with (gzw 0). rewrite gzw_wz.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [split; reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [apply gw_cells_nil; lia| exact Kf1].
Qed.

(** From gzclose_w's entry, a writing handle with a seek pending: as [gwA_wN] to the seek, then seek = 0 stored
    (GzBS/GzWalkAS's [head_storeA]), the skip's shadow byte read after it, gz_zero(state, skip). *)
Lemma gwA_wK : forall (g : G)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT) (Bud : Prop),
  env_A Σ c s m (owned (Some g)) sp tp lo -> gzf s m (addr (g_self g)) (Some g) -> src_ok g ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> ART RT Σ m -> call_ok RT Σ m sp lo -> frm0 fc -> errno_cellA m ->
  g_mode g = GZ_WRITE -> g_seek g <> 0 -> Bud ->
  evt bsegs (gw_atX 0x9b528 0x99320 (fun a0 _ _ => a0 = wz (addr (g_self g))) (wz 2147450880)
               s2 (addr (g_self g)) (owned (Some g)) (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2
               s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud [] (fun m1 => gzf s m1 (addr (g_self g)) (Some g)))
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc 0x9b4ac m).
Proof using Hcl_errno Hclkeep Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF Halign Hzri Hzrd Hlaws client Hstk_rt cfk_of.
  intros g ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
         Bud Henv Hf Hsrc Hlo HART Hcall Hfc Hec Hmd Hseek HB.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  laws.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Hseg : 0x627000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  pose proof Hf as Hf0. destruct Hf0 as [_ Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]]. clear Hok.
  unfold GZ_STATE_SIZE in Hhi. pose proof Hgok as Hgok0. gz_ok_parts Hgok.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold entry_st.
  carve_frame 32%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 7 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  lazymatch goal with Hm : mem_inv bsegs m1 |- _ => rename Hm into Hmi1 end.
  unfold keep in Kenv, KART, Kec, Kf.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -32) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  assert (Hk1 : keeps bsegs (fp_of addr (owned (Some g))) m m1).
  { apply (disj_all_keeps bsegs _ _ m m1 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 _ g Kf Hsrc Hk1)
    as Hf1.
  pose proof (gwI_init sp tp lo c s m Σ _ m1 Kenv MU WM Hmi1 HART1 Hst ltac:(lia) Kec Hseg) as HI.
  pose proof HI as (Henv1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hec1).
  pose proof (af_client_consts RT AF Σ m1 HART1) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART1 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m1 (addr (g_self g) + 24). hb (addr (g_self g) + 24).
  rd Hacc m1 (addr (g_self g) + 112). hb (addr (g_self g) + 112).
  clear Hacc.
  pose proof (keep_intro _ Hf1) as Kf1. destruct Hf1 as [[_ Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as Hfs. destruct Hfs as (_ & _ & _ & _ & _ & Hfskip & _).
  subst skip.
  pose proof (gw_skipne g Hgok0 Hseek) as Hsn.
  unfold gz_head in Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  clear MU WM Hk1 Kenv KART Kec Kf.
  (* beqz s0: a handle *)
  zstep. br K.
  (* B (UBSan): the handle alignment check, and a1,s0,7; bnez a1 (0x9b510), the trap arm closed by UTrap from the
     section law Halign (every owned block is 8-aligned) *)
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as Hal8. cbn [GzContracts.owned gz_allocs fp_of map fst snd] in Hal8.
  apply Forall_cons_iff in Hal8. destruct Hal8 as [Hal8 _]. cbn [fst] in Hal8.
  zstep. zstep. ubr Kal.
  (* the shadow base; the check on mode passes; mode = GZ_WRITE *)
  do 8 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia. rewrite Hmd.
  do 3 zstep. first [if_lit | br K2].
  (* the check on seek passes; skip <> 0 (1.4: no store of seek; gz_zero reads skip itself) *)
  do 5 zstep. first [if_lit | br K3].
  zstep.
  zstep. br K4.
  (* mv a0,s0; jal gz_zero *)
  do 2 zstep.
  unfold keep in Kf1, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [apply gw_cells_nil; lia| exact Kf1].
Qed.

(** gz_zero's return (0x8b008), done (0): s2 := 0, gz_comp(state, Z_FINISH). *)
Lemma gwA_zR0 : forall (A : Z) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m m1 : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (Pm : mem -> Prop) (P : mem -> word -> Prop) ms,
  0 <= A < 2 ^ 63 -> Bud -> (forall m2 a0, P m2 a0 -> a0 = gzw 0 /\ Pm m2) ->
  gw_atR 0x9b528 (wz 2147450880) s2v A O0 O [] sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10
    s11 P ms ->
  evt bsegs (gw_atX 0x9b540 0x9a984 (fun a0 a1 _ => a0 = wz A /\ a1 = wz 4) (wz 2147450880) (gzw Z_OK) A O0 O sp gp tp
               lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud [] Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros A O0 O sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud Pm P ms HA HB HP
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          _ & Hr).
  destruct (HP m2 a0 Hr) as [Ea0 Hpm]. clear Hr. rewrite gzw_wz in Ea0. subst a0.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hpm) as Kpm. clear Hpm.
  (* li a1,-1; beq a0,a1: not taken; li s2,0; li a1,4; mv a0,s0; jal gz_comp *)
  zstep. zstep. first [if_lit | br K1].
  do 4 zstep.
  unfold keep in KI, Kpm.
  change (gzw Z_OK) with (gzw 0). rewrite gzw_wz.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [split; reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [apply gw_cells_nil; exact HA| exact Kpm].
Qed.

(** gz_zero's return (0x8b008), failed (-1): s2 := the handle's err, gz_comp(state, Z_FINISH). *)
Lemma gwA_zR1 : forall (g1 : G) (A : Z) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St)
    (m m1 : mem) (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (P : mem -> word -> Prop) ms,
  In (g_self g1, GZ_STATE_SIZE) O -> Bud ->
  (forall m2 a0, P m2 a0 -> a0 = gzw (-1) /\ gzf st m2 A (Some g1)) ->
  gw_atR 0x9b528 (wz 2147450880) s2v A O0 O [] sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10
    s11 P ms ->
  evt bsegs (gw_atX 0x9b584 0x9a984 (fun a0 a1 _ => a0 = wz A /\ a1 = wz 4) (wz 2147450880) (gzw (g_err g1)) A O0 O sp
               gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud []
               (fun m3 => gzf st m3 A (Some g1))) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g1 A O0 O sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud P ms Hself HB HP
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          _ & Hr).
  destruct (HP m2 a0 Hr) as [Ea0 Hf2]. clear Hr. rewrite gzw_wz in Ea0. subst a0.
  pose proof Hf2 as Hf3. destruct Hf3 as [[Hfile Hrel] Hok]. cbn in Hfile. subst A.
  destruct (Hok g1 eq_refl) as [Hgok [Hnz Hhi]]. clear Hok. unfold GZ_STATE_SIZE in Hhi.
  gz_ok_parts Hgok.
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g1) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g1) + 120). hb (addr (g_self g1) + 120).
  clear Hacc.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hh & _).
  unfold gz_head in Hh.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hf2) as Kf2. clear Hf2.
  (* li a1,-1; beq a0,a1: taken, to 0x8b040; the check on err passes; s2 := err *)
  zstep. zstep. first [if_lit | br K1].
  do 5 zstep. first [if_lit | br K2].
  zstep. rewrite sx32_wz by lia.
  (* li a1,4; mv a0,s0; jal gz_comp *)
  do 3 zstep.
  unfold keep in KI, Kf2.
  rewrite gzw_wz.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [split; reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [apply gw_cells_nil; lia| exact Kf2].
Qed.

(** gz_comp's return (0x8b020 from the call after s2 := 0, or 0x8b064 from the one after s2 := err): s2 := the
    handle's err if it failed; the check on size passes; to the test on size at 0x8b098. *)
Lemma gwA_cR : forall (g2 : G) (rac r2 rv : Z) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl)
    (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) (P : mem -> word -> Prop)
    ms,
  rac = 0x9b540 \/ rac = 0x9b584 -> (r2 = 0 \/ r2 = -1) -> In (g_self g2, GZ_STATE_SIZE) O ->
  0 < addr (g_self g2) -> addr (g_self g2) + 248 < 2 ^ 63 -> in_int (g_err g2) -> Bud ->
  (forall m2 a0, P m2 a0 -> a0 = gzw r2
     /\ rw_cells bsegs m2 (addr (g_self g2)) (head_cells addr g2 nxt inp outp start skip how eof past rst pad0 pad1)
     /\ Pm m2) ->
  gw_atR rac (wz 2147450880) (gzw rv) (addr (g_self g2)) O0 O [] sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4
    s5 s6 s7 s8 s9 s10 s11 P ms ->
  evt bsegs (gw_atP 0x9b5b8 (eq (wz (addr (g_self g2) + 40))) (wz 2147450880)
               (gzw (if r2 =? -1 then g_err g2 else rv)) (addr (g_self g2)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o
               s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g2 nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  ltac2:(KReplay.run1z (kr_t_PGzclose_wB ()) [] "#9@Dp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp'2p'3g0071p,3ptrp,2DSp,2ISO3g000dS10Q!s%$g008DS11g008dS12!sV%Q10O2S13O1S14Q14g009DS15g009gS16g001`S17Q!s%1g002jS18O1O1S19O1S1:!s2%;O1S1<O1S1=O1S1>Q!s%&0p,2Clp,2StQ1>g00:ES1?Q15Q16Q1:O1S1@O1S1AO1pB1000S1BQ1Bg00:gS1Cp,2RTO1Q!s0+!sp'!s%Gp-!uz&!s%:1Q1AO1S1DQ1DQ1Bp-0!tQ%Q1B!sd%!s5%!s+%g00<8S1Eg00=?S1Fg000JS1GQ10f[g001BS1HQ!vP8ES1I!s4$!s+2!s//!vj$JO1!s$,S1K!s,%L!s6'MO1S1NO1S1O!sK,PO3Q!tT&Q!tO,I!tU1IQ!sl%S1QO1S1RO1S1S!t9/TO3O2Q1FQ!uG,=YS1U!t',g00>7S1VQ!xl$3O2g003OS1WQ13g00>US1X!yr+g00?5S1Y!z[3f^O4g00@HS1ZO4fY!zk$AbS1[Q1Up,4addrQ!s]6_O4O1O2Q1[g00B>S1\!sS>`O4O1Q!wS0I!s%-!z{&]O1S1^O1S1_!u},`!uM$B[S1a!sg'!sU&b!s6$IQ1_O1S1cO1S1dO2S1e!sX$C8g00DPS1f!t\4aO4O1fD!yj%f:f1f0!sY$EbS1g!v{$>f1g00F=S1hfdO1O3Q1gg00GRS1ig00HfS1jf2!ug>fO4O1S1kg00J9S1l!sG3!sa&fffGfFfEfDfCfBfAf@f?f>f=O@S1mO4f<f2O1O2O2!{W%i202a0pB1120i212m2!s2$1g00KOfcg00M2S1nQ1=Q!{_7!s%@I!s%@!v|$o!z]/p!s3,!s$AS1qO2S1rQ1hfaO1!vS>d!w^$`f_g004FS1sQ12!~w%O2S1tO1S1uf^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGf9f8OQg00MXS1v!xa$BQ1v!#4?&!s/~!s/Gg00N2Q16!w&$!{@,wO1S1xQ1>O2S1yQ1y!sZ$!#7F$;O1S1zO1S1{Q1{Q!zo&EfKg00N^S1|g00OnS1}Q!xw$fvO2S1~!s3%Q1\g00Q>S20Q1=fqO2Q1V!sy%21O2S22O2fpfo!zE%!sZ%!wv>w!~a'rf=f<f;f:f9f8f7f6Q1hftO1fbfaf`f_!w{-5f4f3f2OOf1Q1~f0g00QhS23Q1>O1S24fAg00RJS25Q1jO1O7!}2'SdS26f0O1!s5%U2S27fqfofnfmflfkfifsfrfhfgfAO<!v6$iQ1jfAQ22g003fS28g00VRS29g00WeS2:fcO1Q28Q29Q2:fd!s3/e!s3/fO1Q1sQ29O1O3!s$&4!tV%Y8S2;Q1jQ1ufjfAO4fLfAf=O2!s$,i222fcpB012!s4$31F!s3$3O2i242t6!s4$4O2i252t5!s4$5O2i262t4!s4$6O2i272t3!s4$7O2i282a7!s4$8O2i292a!sl%9O2i2:2a!sl%:O2i2;2a!sl%;O2i2<2a!sl%<O2i2=2a2!s4$=O2i2>2a1!s4$>O!s<%0O2i2?2t!s4%?O2i2@2t!sJ%@O2i2A2t0!s4$A!sX&1g00ZOS2<Q1jg00[^S2=!#8F9QO1S2!xc$?!#33,2@!#7#$!zo+Q1k!sg1wO1S2AO1S2BO1S2CO1S2D!w0%Q1rQ1hg00]AS2E!#;;$]aS2FfdQ!#;m&2Q!#8`5fO4fcn010!s#$2000!z#$k!{#6!#3zCQ1mf<OQf:O3f0!#3t~!#3tSQ!#3R+!#3B0MQ1|Q!#38'xO2S2G!wG,!#33$sO2Q!#3'$HO2frfq!#3'Iy!#3'?vO1fdfc!w-2!#3'-2Gf0Q24fAQ!~q1Q!~l+Q27fsfqfp!~k&kfuftfjfi!~g4H!~>>!s3+g!s3/h!~X:Q!~S+l!~S$N!~S3!{t$!s-'3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<O!}d+!s-$!}^-!s-$?!s-&@!s-&AO2!z3~!z3K!z<CN!z<0yO2S2I!z<3t!z<+JO2fsfr!z<JzO4O1S2K!z?<wO1fe!zA4!z?0I!z?%B!z?@t!{y$!zA%lfvfufkfjfB!z?/BQ2J!z2K!s3+i!z?DmfBO4fOfB!z?~!z?\Q2<Q1jQ2=Q!#8#3!w|>j!w|%LQ!#8#0Q2EQ10Q2Ffh!#7u@jO4fg!#7u32Lff!xZ4!#DyCQ!#I3<j!#E=,!#I;,O@f@OQf>!#8N$!}/~!}/cP!}/0{O2S2M!}/3v!}/+NO2fuft!}/J|!#8E?yO1fg!wT4!}+0M!}+%D!}+@vft!~k$qfpfnfxfwfmflfD!}+/DQ2N!|j>!s3+j!s3/k!}+DofDO4fQfD!}+~!}+V!z'~!z'bQ!z'0|O2S2O!z'3w!z'+PO2fvfufA!z'H}!z'@zO1fh!z,4!z'0O!z'%E!z'@w!{e$!z,%ofyfxfnfmfE!z'/EQ2P!yvK!s3+l!z'DpfEO4fRfE!z'~!z'T!#8%Xn!#8%$Q!#8%;l!#8%@nO4fk!#8%4Qfjfi!xT2!#I-0!#815!#8%=n!#VH5FfEO@fDOQfB!#8%~!#8%G!|s:S!|s0~O2S2R!|s3y!|s+SO2fxfwfC!|sGp+01@!|v@|O1!wL6!|v0R!|v%G!|v@yfw!~Z$tfsfqf{fzfpfofG!|v/GQ2S!|\>!s3+m!s3/n!|vDrfGO4fTfG!|v~!|vN!yu~!yuYT!yu/!y#%2S2T!yx3z!yx+UO2fyfxfDf@!yxIA!yx@}O1fk!yz4!yx0T!yx%H!yx@z!{]$!yz%rf|f{fqfpfH!yx/HQ2U!ykK!s3+o!yxDsfHO4fUfH!yx~!yxL!#7hXr!#7h$V!#7h;p!#7h@rO4fo!#7h4V!#`W'!xN,!#Up4!#7p1!#7h=r!#Z>8O@fHOQfF!#7h~!#7h>!|h:V!|h3BO2S2W!|h3|!|h+XO2f{fzfFfB!|hIC!w}%Y!|k;!~,%1!wJ4e!|n1W!|n%J!|n@|fz!~U$wfvftf~f}fsfrfJ!|n/JQ2X!|T>!s3+p!s3/q!|nDufJO4fWfJ!|n~!|nF!ym~!ymPW!ym3CO2S2Z!ym3}!ym+[O2f|f{fGfCf?!ymGD!#7W>!#7x$1!~86!yj0Z!yj%K!yj@}!{U$!yl%u!zk$f~ftfsfK!ym/KQ2[!y`K!s3+r!ymDvfKO4fXfK!ym~!ymD!#7UXv!~V%\!#7U;t!#7U@vO4fs!#7U4\!#^-,!xK'!#M{4!#7]1!#7U=v!#Yv8O@fLOQfJ!#7U~!#7U5!|]:Y!|]3EO2S2]!|]2!#AO%!|`&^O2f~f}fIfEfA!|`GF!|`CCO1!w?2ifh!|`1]!|`%M!|`?!|R%}!~M$zfyfwp+01B!}i$fvfufM!|f/MQ2^!|L>!s3+s!s3/t!|fDxfMO4fZfM!|f~!|f>!ye~!yeGZ!ye3FO2S2_!ye6A!ye+`O2!#5S&JfFfB!yhGG!~a%a!yk%>!yk8DO1!~-4i!yk1_!yk%N!ykCA!{V$!ym%x!zo$!yp$fwfvfN!yk/NQ2`!y^K!s3+u!ykDyfNO4f[fNf>!yk~!yk:!#7K=Q2K!#7';x!#7'@zO4fw!#7'4K!#S-'!#n;-!#M84!#73/!#7'=z!#Xx8O@fPOQfN!#7'~!#7'+!|;:\!|;3HO2S2b!|;6C!|;+c!|;%!#5'%LfHfD!|>GI!#7$+@!|;8FO1!w:0!|?%!|;0b!|;%P!|;C!|&$A!~1'}f|fzp+01E!}J$fyfxfP!|A/PQ2c!|#>!s3+v!s3/w!|AD{fPO4f]fPf@!|A~!|A4!y`~!y`>]!y`3IO2S2d!y`6D!y`+e!y`%!#4x%MfIfE!y`GJ!y`,Af=!y`6GO1!}v2mfl!y`1d!y`%Q!y`CD!{Q,!ye,{!zm$!yh$fzfyfQ!yc/QQ2e!yVK!s3+x!ycD|fQO4f^fQfA!yc~!yc2!#GCX~!#;`$f!#7>;|!#7>@~O4f{!#7>4f!#R^,!#7F&!#C84!#7F1!#7>=~!#XN8O@fTOQfR!#7>~!|S;_!|S3KO2S2g!|S6F!|S+h!|S%!#52%OfKfG!|SGL!|S,Cf?!|S6IO1!#;O5!|S0g!|S%S!|SCF!|X+C!|]3}p+01Hp+01Gf|f{fS!|Y/SQ2h!|?>!s3+y!s3/z!|YD~fSO4f`fSfC!|Y~!|Y+!yX~!yX5`!yX3LO2S2i!yX6G!yX+j!yX%!#5#%PfLfH!yXGM!yX,Df@f<!yX4JO1!}c0!yZ%!yX0i!yX%T!yXCGp!{I+!y]2f~p+01I!y]$f}f|fT!yX/TQ2j!yKK!s3+{!yXCp!zy$TO4fafTfD!y[~!y[&!#F~?Y!#6f:!v>$!#6i?!vj$O4!uF$!#6o4Y!#K9,!#bW+!#C%4!#6w/!#6o<!t;$!#Wk8O@fXOQfV!#6rv!|7:b!|73NO2S2k!|76I!|7+l!|7%!#4]%RfNfJ!|7GO!#;V$m!|:%FfBf>!|:4LO1!#:{3q!|:1k!|:%V!|:C!{r$!|?$!~0%p!|D0Ap+01Kp+01Jp!#@_%V!|@/VQ2l!{~>!s3+|!s3/}!|@GBfVO4fcfVfF!|@~2!yS~!yS+c!yS3OO2S2n!yS6J!yS+o!yS%!#4X%SfOfK!ySGP!#6d+G!#=@%!yP1MO1!#AO5!yP0n!yP%W!yPC!y$$!{D%p!yU5Bp+01Lp!yU'!#=W%W!yS/WQ2o!yFK!s3+~!ySGCfWO4fdfWfG!yS}!#6e?a!#6e>E!#6eCG!#6e$D!#6e4ap!#AO6!#[4,!#<35!#6y/!#6q@G!#WY8O@f\OQfZ!#6qm!|;:e!|;3QO2S2p!|;6L!|;+q!|;%!#4V$fUfQfM!|;GR!|;,IfEfAf=!|;2OO1!#:o1uft!|;1p!|;%Y!|;C!{p$!|@$!~1%p!|E0!|@$Np+01Mp!#RA+Y!|;/YQ2q!{y>!s3'p!#y9$!s60A!|AGEfYO4fffYfI!|Aw!yH~f!yH3RO2S2r!yH6M!yH+s!yH%!#4N$fVfRfN!yHGS!#=2$t!yK%J!#=4'!yK/PO1!#A>3u!yK1r!yK%Z!yKC!x{$!#<l+!yP2Ep+01Op!yP'!#=K$fZ!yK/ZQ2s!y>Q!s6/B!yNGFfZO4fgfZfJ!yNu!#VPW!vS$!wo%u!#7+>I!#7+CK!#7+$H!#7+4up!#Al>!#7@0!#3H4!#7@1!#78@K!#WS8O@f`OQf^!#78d!|e:h!|e3TO2S2v!|e6O!|e+w!|e%!#4x$fXfTfP!|eGU!#7/+LfH!#P-%!|b/RO1p!#;-1!vn%!|e0v!|e%\!|eC!|B$!|j$!#@-+!|o,!xD$Qp+01Pp!#RF+\!|e/\Q2w!|HD!s6/C!s62D!|hGHf\O4fif\fL!|ho!y@ui!y@3UO2S2x!y@6P!y@+y!y@%!#4m$fYfUfQ!y@GV!y@,M!#=K,!y@,S!y@%!#AM3yfx!yC1x!yC%]!yCC!xs$!#=1+!yH2Hp+01Rp!yH'!~p%f]!yC/]Q2y!y3T!s6/E!yCGIf]O4fjf]fM!yCm!#F`?m!#6Z>M!#6ZCO!#6Z$L!#6Z4mp!#;<>!#Q\;!~{5!#6k/!#6c@O!#WG8O@fdOQfb!#6c[!|@:k!|@3WO2S2z!|@6R!|@+{!|@%!#4H$f[fWfS!|@GX!|@,OfK!#O|'!|@,U!|@%!#Jq=!|F0z!|F%_!|FC!{{$!|K$!#@1+!|P,!xH$Tp+01!#x<$p+01Hf_!|F/_Q2{!{~D!s6/F!s62G!|FGKf_O4flf_fO!|Fg!y8ll!y83XO2S2|!y86S!y8+}!y8%!#4=$f\fXfT!y8GY!y8,P!#<n/!y8'V!y8%!#@n:!y=%!y;0|!y;%`!y;C!tN$!#<Z+!y@2!~b$Up!y@'!~l%f`!y;/`Q2}!y'T!s6/H!y;GLf`O4fmf`fP!y;e!#6S?t!#6S>Q!#6SCS!#6S$P!#6S4tp!}@:!#J}@!xbA!#6g/!#6_@S!#W58O@fhOQff!#6_R!|D:n!|D3ZO2S2~!|D6U!|D'30!|D%!#4;$f^fZfV!|DG[O4O1S3!|G&RfN!#Ou,!|G'X!|G%!#JAD}!|M1~!|M%b!|MC!|&$!#Wq$p!|W5!xR$Wp+01Vp!#RJ+b!|M/bQ30!|,D!s6/I!s62J!|MGNfbO4fofbfR!|M_!y3co!y33[O2S32!y36V!y3+3!y3%!#43$f_f[fW!y3G\!#6Q+S!#<e0!y0&Y!y0%!#PPI!y3/32!y3%c!y3C!xc$!#<Q+!y82!~d$Xp!y8'!~n%fc!y3/cQ33!x{T!s6/K!y3GOfcO4fpfcfS!y3]!#U~[W!}|%4!#6u>U!#6uCW!#6u$T!#6u33!s>$!}X<!#716!#FmE!#71;!#7%@W!#V~8O@flOQfj!#7%I!|k:q!|k3]O2S35!|k6X!|k+6!|k%!#4Q$faf]fY!|kG^!|k,UfQ!#On-!|k&[!|k%!vhL!|n15!|n%e!|nC!|K$!|s$!#@1+!xX,!xS$Zp+01Yp!#RF+e!|n/eQ36!|ND!s6/L!s62M!|nGQfeO4frfefU!|nW!x}Zr!x}3^O2S37!x}6Y!x}+8!x}%!#4C$fbf^fZ!x}G_!}y%9!y$%V!#<y0!y$&\!y$%!#P^JBf6!y$/7!y$%f!y$C!xX$!#<_+!y,2!~Z$[p!y,'!~d%ff!y$/fQ38!xpT!s6/N!y$GRffO4fsfffV!y$U!#F<>31!#6E>Y!#6EC[!#6E$X!#6E4!x+$!vx<!#A3;!#F_@!#6YG!#6Q@[!#Vl8O@fpOQfn!#6Q@!|I:t!|I3`O2S3:!|I6[!|I+;!|I%!#3v$fdf`f\!|IGa!#6H+XfT!#Od-!|F&^!|F%!vfLf8!|F/:!|F%h!|FC!{{$!|K$!#?w+!xV,!tx$]p+01\p!#R<+h!|F/hQ3;!{~D!s6/O!s62P!|FGTfhO4fufhfX!|FO!xlQu!xl3aO2S3<!xl6\!xl+=!xl%!#3b$fefaf]!xlGb!xl,Y!#<80!xl&_!xl%!|YLf9f5!xl,<!xl%i!xlC!xD$!#;p+!xq2!~D$^p!xq'!~N%fi!xl/iQ3=!x\T!s6/Q!xlGUfiO4fvfifY!xlM!#6+?9!#6+>]!#6+C_!#6+$\!#6+49p!#9`/!|h<!#::1!#En@!#6@P!#65@_p!#VE:O@ftOQfr!#687!|A:w!|A3cO2S3>!|A6^!|A+?!|A%!#3]$fgfcf_!|AGd!|A,[fW!#OB-!|A&a!|A%!vdLf;f7!|A,>!|A%k!|AC!{v$!|F$!xT7!xO$`p!w-'!#Qr%k!|A/kQ3?!{yD!s6/R!s62S!|AGWfkO4fxfkf[!|AG!x[Hx!x[3dO2S3@!x[6_!x[+A!x[%!#3L$fhfdf`!x[Ge!x[,\!#;f0!x[&b!x[%!|FLf<f8f4!x['@!x[%l!x[C!x3$!#;F+!x`2!~1$ap!x`'!~;%fl!x[/lQ3A!xKT!s6/T!x[GXflO4fyflf\!x[E!#T^[c!#Ic$B!#69>a!#69Cc!#69$`!#694Bp!w8'!#9j+!|w<!wB$!#EbE!#6MP!#69@cp!#UaFO@fxOQfv!#6E-!|_:z!|_3fO2S3C!|_6a!|_+D!|_%!#3j$fjfffb!|_Gg!x'%E!|b%^fZ!#Nl-!|b&d!|b%!veL!#eF$!|b'C!|b%n!|bC!|?$!xU<!xP$!w/$bp!#QG+n!|b/nQ3D!|BD!s6/U!s62V!|bGZfnO4f{fnf^!|b?!xM?{!xM3gO2S3F!xM6b!xM+G!xM%!#3\$fkfgfc!xMGh!#6-+_!#;e0!xJ&e!xJ%!|6L!#zG%3!xJ%F!xJ%o!xJC!wz$!#;E+!xO2!}y$dp!xO'!~'%fo!xJ/oQ3G!x:T!s6/W!xJG[foO4f|fof_!xJ=!#Dn?E!#5[>e!#5[Cg!#5[$d!#5[4Ep!{f0!#9T+!|@A!#E9@!#5oP!#5[@gp!#TwRO@f|OQfz!#5g$!|77}!|73iO2S3H!|76d!|7+I!|7%!vI%fmfife!|7Gj!|7,af]!#N;-!|7&g!|7%!v`L!$4t%5!|7%H!|7%q!|7C!{l$!xP<!xK$fp+01ep!#Pk+q!|7/qQ3I!{oD!s6/X!s62Y!|7G]fqO4f~fqfa!|77!x96~!x93jO2S3J!x96e!x9+K!x9%!~x%fnfjff!x9Gk!#:q$L!x<%b!#:s0!x<&h!x<%!{{L!#y;&OOf2Q3J!x<%r!x<C!wl$!}k<!}f$!|E$!xA$!}p%fr!x</rQ3K!x+T!s6/Z!x<G^fr!$g$%frfb!x?5!#5H?L!#5H>i!#5HCk!tH%h!#5H4L!v=1!vj$!#8s+!vo<!#DH@!#5\P!#5H@kp!#T;XO@p+01AOQf~!#5Q$!|5,!s?$!|83lO2S3M!|86g!|8+N!|8%!vG%fpflfh!|8Gm!#5K+df`!#Mh-!|5&j!|5%!v^L!$3m&OOf4Q3!%s1%t!|5C!xS$!xN<!xI$ip+0!#d,%p+01]ft!|5/tQ3N!{mD!s6/[!s62\!|5G`ft!zk%Bftfd!|5/!x-0B!x-3mO2S3O!x-6h!x-+P!x-%!{T%fqfmfi!x-Gn!x-,e!#:U0!x-&k!x-%!{kL!#w[&OOf5Q3Of1Q24fu!x-61!x-/!t9$!}[<!}V$jp!x3'!#:l$fu!x-/uQ3P!wvT!s6/]!x-Gafu!x-%Cfufe!x+-!#RWZo!#9_$Q!#5X>m!#5XCo!tc%l!#5X4!|b$k!v]1!#?r$p!w7:!#DEE!#5lP!#5X@op!#SZX!#5X$EO!uW$C!#5[$!|M'D!|M3oO2S3R!|M6j!|M&!|J%!v<%fsfofk!|JF20!|J,gfc!#M4-!|J&m!|J%!vSL!$2n&OOf7Q3Rf3Q24fw!|J/g00^>S3SQ1E!u[220O2S3T!u[6k!#3&'U!u^%!xy%ftfpfl!u^G1!u^,h!#840!u^&n!u^%!y8L!#t=&OOf8Q3Tf4Q24fx!u^,!uT$gQ26f5!#3'-lp!{-?!{%$np+01mp!#I4+y!#3'-y!v60l!v6&!~e0^!~u2_!s62`!s62a!#3=Fefy!}X%Gfyfi!#3;&S3V!#3@\23!#3@$W!#3@=21!#3@B23!tf$20!#3@4!wz$o!vr1!wG$!#3T;!#B=E!#3TP!#3@?23p!#Q?X!#3@$IOQS3Xf1O3!&Y6&B2mspB012B!z:&4!z:/!ul$!#6=;!ug$!vA,!uq%fx!z:/xQ3U!#9g3!z8S!z$Ddfx!z$%Ffxfh!#?E0!|]&3V!z2&3X!#3I2!zS$Y!#3I5m!#5~/!xu%fvfrf!%$<&3W!~~%jff!#ME-!~~%20!~~%!xlL!$1_&OOf:Q3Yf6Q24fz!#5^-f0Q26f7!wh/!zj$!ze<g!{v$!t[$p!#Fe+|!wh/|!ui0o!~|7a!wZ2b!s62c!s62d!wzGhf|!wz%Jf|fl!wx07!u#+!};<!w#$2!uT'!#D-&}!uO/}!uO/20!uO7!u?G!s6/e!uOGif}!uO%Kf}fmO!#A`_27!#5F$Z!#5F>5!#5FC7!#5F$4!#5F4Z!#3Z&!vk,!w@%!#5Z;!#B'E!#5ZP!#5F@!$?D+!#Q=P!#5F$MOQ!~L36O2S3[!~L5!y3%!~L'!u{&fzfvf!$|'&3Z!~L%n!~N1!~L&4!~L%!urL!#mA&OOf>Q3[f:Q24f~!~L37!wa+!w\<j!tL$!x6'!wf-@!{t-p!#R~$!ue-3!{w7e!{W2f!s62g!s62h!{wG!tt$A!{z%N!s2$fp!~L,!tm+B!tm04!tm7!t]G!s6/i!tmG!vh$B!tm%!yR$Bfq!}j`;!}j%\!}j?9!}jD;!}j%8!}j5\!{~'26p+025!xn0!}~8!#@UE!}~Q!}jA;p!#MOX!}j%Q!}j5:O2S3!%tD525!}j0!u{%f~fzf!$}0&3\!}j%!}l2!}j&8!}j%!urL!#d:&OOfBQ3]f>Q!tB$1C!}m2!{:+D!t|06!{:7!zr7!s6/j!s62k!{:F!xi%E!{:%R!s2$ft!#<M'!sN-!uu$F!sN%!wJ$Ffu!{`^?!{`%^!{`?=!{`D?!{`%<!{`5^!yt'!v%$29!x2$p!{t?!#:oE!{tQ!{`A?p!#IoX!{`%U!{`5>O2S3!%v?529!{`0!u{+1Cf~f!$v9&3^!{c%v!{e1!{c&<!{c%!uuL!#ly&OOfFQ3_fB!{c&G!#:R2!yv-3p+01H!yv%!~Q$Ifx!#Gt$Np+01Jfyf0!#^Y$!y}$fy!tj&@O!'#I$!|X,J!z8ABO4O1!wbABp!#@-XO@!u6%!wu$JO1O!#c>,>fz!u$&A!u$4K!u$AC!u$ECp!#B5X!u$'!y|$K!|x$!~0[D!~0%`!~0?B!~0DD!~0%A!~05`!x\$p!|I&2>p+02!{F$<p!~I:!#;:J!~IL!wJADp!#F^X!~0%Z!~05CO2S3a!~06>!~00!u{+!#a5$!tU$!$=o&3`!~6%{fw!#`E$!$C:&!zH'p!u{O!#`N&OOfKQ3afG!~6&L!#:s2!{V$|!t4&C!{V4N!y`AF!{VEFp!#?tX!{V'!w@$N!zF%!tg-O!tgAG!tgEGp!#AbX!tg'!y-$OO1!}=\H!}=%b!}=?F!}=D!#7/$2E!}=5b!{Q'2Cp!#6%%2Ap!}Q?!#<oJ!}QL!wHA!{k$!#F1U!}=%^!}=5GO2S3c!}=6B!}=0!u{+!#_2$!}B%!}='b!wN$p+01@!}B1!|2&E!}@$!u~M!#jj&OOfOQ3cfK!}@&P!#E5:Q!yLAI!{@EIp!#J-X!{@'!w+$RO1g00^\S3d!{9$!us$IO1!s3$GQ1>p+01Df0O3i2C1bpB012Cf5!wS,IO2S3eg00_8S3f!sd&O6!sc,CQ3eO3Q3S!|A+p+02JO2S3gQ1>!|f\M!|f%h!|f?K!|fDM!|f%J!|f5h!w&'!{#$2Gp!#5<%2Ep!}#:!#;MJ!}#L!xnAMp!#G<X!|f%c!|f5LO2S3!%uJ52G!|f0!u{+!#ZW$!tU$!'$r&3h!#:}$!u6$Af|fx!#qk$fh!yq&J!|f%!u~L!#qt&OOfTQ3ifP!|f&U!|f/!zT$0g00`J!to+!#5h;!wg$!xA,!#=C+T!z#:LO4S3jfCp+01]O?!';1$aoS3k!~%&T!zg'3jO1S3lQ1`!#O=$1[Q1UQ3lO2!s[%c>S3mQ1\Q!sJ%2g00cZS3ng00d7S3op,2RT!tc$!sB$eKS3p!{@%WQ1tQ1XQ!'P$$3lQ1ZO4g00fbS3q!s]/O3!{s'gQ!to+UQ3h!tc3h!sJ&!t^%!sE$2Q3nQ!tT->O2Q!tO:h!tO$Q!tJ->!tJ'!~/\N!~/%r!~/?L!~/DN!~/%K!~/5!|C$!y7$!~4K!#F[O!{4G!~/ANp!#RJX!~/%d!~/5MO2S3s!~/6H!~/0!u{+!#Vn$!#OE$!~/'r!wN%3!tH$Bf}fyfu!$0{&!~0$K!~0%!v#L!$1+&OOfUQ3sfQ!~0&V!#;p1!z|+W!yMAO!#;p$!{D/!sWAP!y~%t!{g0t!{g7A!{g=t!{g4A!{g+!tUIQ!tU%u!tU0u!tU7B!tU=u!tU4B!tU%!}<\R!te%v!}<?P!}<DR!}<%O!}<5vp!{P&2Mp+02Lp+02Kp!}P?!#FZO!}PG!}<ARp!#QQX!}<%h!}<5QO2S3w!}<6L!}<0!u{+!#Yd$!}A%!}<'v!wN&!sz'PO2S3xp!$Ad&!}N-!}L&O!}L%!v7Lfi!}N%OOfYQ3wfU!}L&Z!#F>2!{?ESO!$0K%!{<&!sTAT!z-%y!{_7E!{_=y!{_4E!{_&!tEIU!tE%z!tE7F!tE=z!tE4FO2O3!||\V!tU%{!||?T!||DV!||%S!||5{p!{8'Qp+02Pp+02Op!}8?!#FkJ!}8L!||AVp!#Q8X!||%l!||5UO2S3!%Uu52P!||0!u{+!#a`$!}%%!||'{!||2T!#c~$J!|~5!||&!%eC$!v7M!$YY$faOOf]Q3|fY!||&^!#;J2!{/EW!#;E&!{+3H!{+;!svAX!sv%!{L2IO2O3g00h7S3}p+01a!slAY!{>%~Q1`Q1\Q3~!{G$S40f9g00iPS41g00j7S42g00jQS43Q43p,5lv_ofg00jhS44O1!s8-lAS45O1O2S46!s=-mZS47!s=%8!s=-o3S49!|A$!#<H$1\g010LS4:!sK'Q44O1O1S4;Q!s;/5!s;%<O2S4=!s@07!s@%>O2S4?!s@09!s@%@O2S4Ag010lS4Bg011QS4CQ10Q42Q4:Q3mg0120S4DQ48Q4?g012RS4EQ4C!s%&!'rZ&g0138S4FQ4:!s%&!u6$3XS4GQ46Q4=Q!s]7Q!sX1Q4G!uc0Q4;g005@S4H!sS$;O2!un0Q4<Q!sA&<O2OB!uq0Q4>!sC'>!sC19O1Q4@!sC'@O2O<p,3HlvO4S4IQ4AQ41Q42p,6cfk!wd$14;S4J!xL$!s8$Q!wq,4:!sN+Q4J!vv%K!w3%!sQ-1S4LO2S4MQ4BQ!w%1Q4D!sh1Q4K!tj'K!ug$!sn,Q4L!sA'!su$NO<p,5Hfk_dO4S4OQ4M!u2'!s\'7!u+<!sH-O1S4P!sz&Q!tq:!sU-Q4P!tU'P!tp7!te,eO4S4RQ4Q!te35!teD!{>&S!te&T!teB!x}$S!te'S!teAcO4S4UQ4T!te34!teD!}:&V!te&W!teB!{+$V!te'V!teAzO4S4XQ4Wg015XS4Y!~Y4Z!~|$U!{q$S4[Q!sI$!th1\!sI'VO2S4]Q!sl/!vr&^!sI'<O2S4_!sl0!sI&`!sI'SO2S4a!sl0!{7&b!sI'@O2S4c!sl0!sI&d!sI'!vJ$e!sI$!|;3f!sJ'KO2S4g!t80!zY&h!sI'>O2S4i!t80!sI&j!sI'PO2S4kg016=S4lQ1bQ1dO2S4m!#VF%1bO2S4n!sU&1dO2!s?'eO!'wO%S4o!s/'p!sN'!s\$qg016eS4rg017AS4s!t,%!$Ey$0000i2D2HapB012DS4tQ4qQ4r!si'!t-+pB1!sF$uQ!to&H!'{L$4vO2S4wQ!tl+4v!tl,aQ1b!s7$S4x!tw,y!s/'z!t:&!tb%4v!tb,!t\'{!t\0!sk,!t\'|f1Q4Hg017eg018K!um'O2Q4neS4}O1S4~Q4yf4Q!s3$50Q4oQ10Q1sg018lS51O1Q11Q51O1g019XS52Q10f1O2S53g01:6S54Q10!sE$:TS55g01;8S56!s;';cS57g01<BS58Q58g01<bS59g01=BS5:!#9a$=mS5;!tH$8O2S5<g01>PS5=g01?7S5>Q10Q!s<$?ZS5?Q10!#F+$3S5@O4g01@=S5AO7g01@]Q!tK&Q59O2S5Bg01A?f0f2Q4HQ2Eg01B1S5CO2Q1G!s6&Qf0f2O2Q5CO3dg01C=!tZ$Uf1O3O4S5Di2E4__ffpB212Ei2F8__varmap!s8$Fi2G5__wit!s5$Gi2H4__x!'qP$HQ10Q3mf0Q1\f!u/&!'~g$Hf!#A@A!'N\$5EO1i2I7__arith!t1$Ii2J7__sat15!s7$Ji2K!s7&3!s7$Ki2L!s7&2!s7$L!s='M!s=&4!s7$M!se'N5cstr7!s5$Ni2O!s5$6!s5$Oi2P!s5$!t:%Pi2Q!s5$!sh%Qi2R!s5$!tG%Ri2S!s5$!tE%Si2T!s5$1!s5$Ti2U!s5$0!s5$Ui2V4cstr!s4$Vi2W6Hfk_z!sD%Wi2X!s6$c!s6%Xi2Y!s6$e!s6%Yi2Z!s6$d!s6%Zi2[4Hlv!s4%[g01C\S5FQ40!}I$:O1S5GQ!#>P%!#<J$!#:i$!#90$XQ4WQ4ZQ4[Q4\Q4]Q4^Q4_Q4`Q4aQ4bQ4cQ4dQ4eQ4fQ4gQ4hQ4iQ4jQ4kQ4mQ4pQ4tQ4uQ4wQ4zQ4{Q4|Q!|n$Q!|g&sQ!|_2DCS5H!zk&!|U%Q55!z~,7Q!|A$Q59Q!|7$Q!{a%1UO2S5Ig01DaS5J!s<&5GO2S5KO4Q5AO7Q5BQ5D!u}$E!s+$F!s+$G!#4'%5GO2f!vD%IS5!y0%J!s+$K!s+$L!s2-M!sD-N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[S5M!#~E$3mQ1Ug01EHS5NQ4!uD'O!#6+$5O!s6$O2!x%~!x%$g01EhS5P!#LaCjO4O!%YX$S5Q!tk$!#7+%5Q!s1,!u9$R!s4'N!s{Dl!~L%S!s~&T!uk&!+;i-!yr5f5!#7b%UQ4o!+<},!z&4FY!y<$2Q10f2O2f1Q!z9&O4S5VQ!#7m+G7S5W!zC7g01G[S5X!z_9!zv@IQ5=Q!#80%!+/~%2S5Y!zk&g01H?!se7f4O6O7S5ZQ23Q58!|,D>!#9D$HcS5[!s7$@Q5YO3!|F'HQ1]O1S5\O2S5]O3Q5JQ!#9R&!sJ'`!#9M$^!ti&O8!|X;!#8&$i2\4__x!$|`$\i2]4__p!#8F$]!wT-!{H&f1O2f2O2S5_!}?$\Q3nQ1\f!ya'`!#9|$\O2!s<%1`O2S5a!#=o/H!s+$\!s+$]!#^M$!yrE30!yr%!$+1$S5c!z\&d!zz%5dQ5bfFO!#7v$Ii2^!#8q%!#8M$^!s+$!~xA!sJ%!~~ri2_1H!s1$_!#7\~!#7\@!|[4Q53!#7U+W!{tYJQ5<!yy&S5e!{EJ!|T%@!s^+f!z\CS5g!u6$[Q1Uf0O2S5!#HG&5`!yk1S5if0Q5Ep!#vF$!sk$I!s+$!#8e~!#8e9O8g01IFS5j!#q6%a!#V{$JYS5k!#=c&!+E>'5lO2Q1q!$LG$1!'CZ$@!#;k%mQ1sQ1AO1O3S5nO4g01K9S5o!s~&bQ1\Q5k!#7@CZ!#8='Q!t<+S5pQ5ng01LTS5qg01M3S5rQ5qO1f0g01MRS5sQ42Q!s;&!s-'O2S5t!wL$H!u8$!s-'O2S5u!#Q27!sh+!sX'!#Q2$!s^-v!sI45vO<S5w!#@z~!#@zNQ!#@uV!uV,x!{_$x!#@jB5u!#@b+y!s/$!z{~!z{<4!x&$3Q5q!xa,g01N=Q1AQ5nO2O2S5zeO8Q1GQ1?Q1DO1S5{g01N]S5|!zY'g01ObS5}!za$pQ4:!sq&!y`-4g01PoS5~Q1Dg01QQS60!t3$!sF%g01R0S61!s9$qQ5nO3O3O2S62O3Q3d!w&$\!{hJ[!{h763!|u$!so$GQ5{Q!u4+dQ5}f0!ty/Q62O3i2`1zpB012`f0Q63g01RNS64Q63!$6p&!sl/cQ5}!sA$!sm2Q3S!#>#$RoS65!u2D\!#C3+66!#S~%5lO2S67!u3&!#=5&0O2Q1[f0!sK&!+@6+^O1O1S68O1S69O2S6:O!%;m&`S6;g01SLS6<!#6[%65Q66!#<P$6=!#FA$6=Q6:!xv$SgS6>!sF%!}T~!}TA5gQ5i!#Q3A31O4O1S6?p!$#@$!{D$!#8a~!#8a?Q5M!{U$THS6@!v\&6:Q5M!vbylQ1bQ!xX%A!#Z\+69!#Z\'6:!#ZQ'6B!s/'C!#ZQ/69!#ZQ36D!#ZQ/!sk,!#ZQ%6E!x,Gf7!#Ii$6FQ6B!#@-v^Q5Jg01U4S6G!#76,bO2S6HQ16Q1cO1O3!#?n&6I!#@NI@!s~&W!s4$KQ!t+%!sy%68!$b0$S6J!#HII!#@h&\f!#I,$Q1eO2S6KQ1[Q5`g01V:!y<%O2S6L!#@}0!{bC4!{b%Mp!$S9$!tE$Ii2a!#G=%!#Xs$a!s+$!{sG^!sV-!#9er5O4Q5k!{y$lO2S6Ng01VWS6O!s9%!#>@~!#>@}!#Fi$!#X#$lO2!#>8B!#FS%l!#W|,6!v{%!#>@~!#>@:3O6!#9J'Q6N!#8P%N!zI$O2Q!#z]$e!#:S@]!z@%Q!#z]%6Q!#:+%!#9z$RO1S6SO2S6Tf=!xQx6AQ6CQ6DQ!#4BHQ!#4;G!xa@<!xa$!#T=06SO2O3S6U!xoB!#e?6!sb$!#e?H35!w4%VO!#c'$!#;,$!~>~!~>MQ5FQ6T!#>kz!xTY!#ag%!v>~!v>MS6W!#ay,Q5N!vL%O2S6X!}/&X!#at~!v`G!#b/D32!z?%Y!zt$S6Z!#b2-6ZO2Q!#b#0Q6M!sP$!#aY5f2Q4}O1!wz$UQ4of8!s6%6B!#aT;Q!#a6+!#>o;!#_iNQ!#_d$6U!#_d%!#_Q&!#_;J!#_3$!#_'2!#^r3!vI%[!#^r+!#^hg!%4b$6\!v~,S6]!wU%6]Q6\fI!#^e+b!#>N%8!s7$b!s+$!{R%!{d%!{vG!s\%!{|r!s+$_!#8g~!#8gp!z3:!#^WO!#8s'S6^!#^WC6_!s_$!#^M&6[!#^M16`f0Q6Vp!$Bt$!sa$!#8c~!#8cQO8Q!#^Z'e!#Tp%6T!#TH+Q5nO4Q!#]}'f!#U;I^O4O!|e%!#U;-aQ5n!#Ws,f0Q5sQ5tQ5uQ!#\Oy!#:4Yy!w7-!wg~!wgH4Q!#[%'!#Wx-fQ!#Zo$6a!#Zo8Q!#Z:V_!w}8b!#Z::h!#Z:8!#Z5+bQ64Q6b!#Z06gQ5}!sA$!#Z07Q!#Z'E`!t{+S6cQ67O2Q6;Q!#Y1/!#n[%6!$1@%6dQ6:O2Q6>!sA%!z1~!z1S6_Q6`!#E2B8!#9G$ep!$FP$!y7$!#E7~!#E7R6WO4Q6@!v{&6:Q6W!#9/~!#9/~!#9/&!#W8J6UQ5JQ!#VpO!#V^$6[Q!#VQ4Q!xR%G!#8~~!#8~Y!#U{&c!#U{%fQ6O!s4%!|\~!|\TP!ux-!vP~!vPH!#Tr0f!#49%f!#Tr%fG!${M+i!#5G@aO!${MCap!$W>XO!$:[$W@S6!%Vv&\p+02Zp+02Yp+02Xp+02Wp!$WL&Tp+02^p+02]p+02!tn$Rp+01jO<S6hfYO2g01XVS6iQ6hO1Q6!%-G,k!u^Ac!u^Ecp!$Z$XO@O4S6jfIO2Q6iQ6j!th$p!v'&1lO1!sA&!s9/O1!,Ac'p+02dQ!,Bf+!s6&T!$^4]!,=g$6k!$^4>d!$^4Cf!$^4$!,-%46kp+02bp!y3'`p+02_p!x+0!xY$[p!x^'!xY2Up!x^'!xT+!$_#K!$i9$!x:Afp!$_KXO!s7$<!$^44eO2S6l!$^45`!$^4/!u{+!#B/%p!#}]$!s\$6kO!$^40d!$^4$!$^^,p!$r|'p!$^H'!$^@%c!$^@$!vCL!$_#&OOfmQ6lfi!$^@%!&F0/p!$av$!z4'e!zD%!#Ad$1P!yB$!z@Zh!z@%!'BY>2f!z@Dh!z@%e!z@5mp+02dp!}m'!zJF!#3};!zJ[!z@A!%-\T!zJ%!z@%>OQS6!'3&/f0O2S6o!z@6!&Gu&O2S6pp!u~/!$pQ$hp+01!+3w&6mO2S6q!zF0fO2S6rp!%={&Xp!%V8&Pp!%7B2!uL$!&H+$!vLP!%7k&OOfoQ6ofk!zL%20!zL/i2c3ra!,?b$cS6s!#5x/eQ1UO3S6t!s90!yV&3S6u!zi&!vT1Q1PO2S6vQ!v8?!v,%!ux~!ux5v!ux9p!%]T$!uW'f!uj&w!}I'U!s+$B!%7_$2A!,Or$Q!%MF'1Q1hf3!%Dk/!,O^>p+02m!}^%!''W@2mp!$yJR!{L%O@S6!%zF$2C!,P'0pB112!s+%1S6z!#3n[!&AM$6!$r>&S6|O2S6}!#3t1f!%zUDkO4S6~p+02!&=L46{p+02gp!#9O&ep!#4'C!#;J6!#4'_!wgAkp!w]Op!#4''O@S7!z%$AOQS71!|I&6!'^z52e!#3m+72p!uw/!$s=$kp+01!+79&6{O2S73!#3m'f1O2S74p!%I4&[p!%Z=&Sp!%gA&!|4$G!|p&!&FI$!vBP!%Z=$fvOOfrQ6vfn!|p&3!#3j0d2HP!z6$di2e2r!$/M$eS75!|g,@!|g%S76!|j1Q1U!|k2Q5S!w_Alp!|CTp+02CO@S7!%s`%B!|H%S78!|K879!%CA$g01YfS7:g01[?S7;g01[dS7<Q16!,L<,!$?;$7=O1S7>O1S7?g01\LS7@Q7?Q1HQ1pO1S7Ag01\oS7BQ7?Q7AO2O3S7CO2S7DO2!%EQ'f0!y>'!|k'S7E!#ZJ%CS7F!%E&-Q1\Q1UQ7!}]$Q7FQ4HQ1>Q7EO2!~O&7EQ7EO3e!z:2!s5'UO2S7GO2!si&g01]bS7H!s{+6g01_BS7Ig01_jS7JQ!uz$`VS7K!uR$=Q7CO3O3S7Lg01aAS7MQ7;!uW$CO3O6S7N!tX'LQ7EQ1>eO3S7Og01b\S7P!#4O+!#3f&p!zg%!~~~!~~N!}~-Q!}{&!}^?!}S%7G!}I~!}IFQ7@Q1z!$Fp&I!zg-!,T--!,h^4!s%2!,`m,S7RO!,`b27S!s95TQ7BQ1zQ7T!{C%Ug01d7S7VQ7J!td$x!td'wO1S7WO1S7X!sZ$!s?$!sy$2O3!sQ'U!sA-R!sA'CO4S7Y!sn$9O1S7ZQ1|g01dcS7[!y~$!s+?g01eP!,\W$7\Q5~Q1>fvO2Q7\O4!s5%!wm$O2S7]!s;2gO2S7^!ss'\!s?+2R!sf&S7_!sV-2dO2S7`!tQ1!s\-V!s\+a!s;%!}l$S7b!sR6N!sR&O4O4S7c!sV&6vO2S7d!ua7!sb,1G!t6+e!s^&1rO2S7f!t66P!sR+g!up/oO2S7h!u@<T!s\+i!sZ,WO2S7j!sT2f~!sQ+k!uB%lO4S7mQ24!w}=!uB-K!se+n!vR'3O2!ta6Q!sO+o!wY/cO2S7p!u?<U!s\+q!tB,[O2S7r!t[6C!sT+s!uB%t!tb'2O2S7u!uB>!~Z,!sj+v!sc'GO2S7w!tl6O!sR+x!wc/kO2S7y!uJ<S!s\+z!sZ,SO2S7{!wc3z!sQ+|O4S7}!uL%~O4S80!&,%'1!,t{-!,uG+81O2S82!#>]6Q4HQ1?Q1{O1S83!t:${Q7UO2S84O2S85Q1GQ83g01f=S86Q1j!{@$Q84O3dS87!$q9'g?S88O2S89Q!$q<&g_S8:Q7UO1Q88!sU$;!t='2g01h_S8<Q10O2S8=O1S8>Q5~Q8=Q1XQ!s?$Q7YQ7ZO!tV$?!#;z$8>g01iKS8@!s~&?!s~$Ag01j<S8B!x,$>g01kTS8C!&Hn%!z{<!w\6fwO!#3v2PO2S8D!s;2hO2S8EQ7zO4S8F!x@,eO2S8G!x_<W!x4'8H!t>&!uu$IQ7x!x?$8JQ!#3:CH!sj+KQ7fQ!|S1!su$L!s\'!|8-XO2S8M!su6@!su+N!tQ%OO4S8P!~TKL!se+Q!s;%!zI&5SO2S8RO2Q7_O4Q!#6j+a!sb,\O2S8S!s{6D!s{+T!tb%U!t&0!#Hr-f!#Hr'O2S8V!t|>!~6&i!~6,8WQ7wQ!#6M0lO2S8X!sa'!#62,TO2S8Y!sz2f{!sr+ZO4S8[!t}%\O4fsQ82fo!}$&4!#H_,2i2f1tpB012f!#BV$f0O5Q!#BL$7QQ!~-$!}d7!#>x97!s57!#>l1!-%|7JO1S8]O1S8^O1S8_!#>j,8`!#>}2!s$3S8a!#?5%8aO2O3S8bg01l\S8cg01mHS8d!#?:+2AO1S8e!#>o+!t-$!#?2+!#?M-!tV$!sA'6Q1IQ7!~|$fO1S8g!#59+8]!tW'hQ7BQ8gQ8h!tW%iO4S8jQ7ZQ1|!vl%2E!~t%n:S8kQ1=Q7GQ7EO3S8l!#686IQ1SO1S8m!uc,nO2S8o!sS4!sV%NO1S8!#Bo'S8qO2S8r!#SZ0S8s!#6~:!#6v'8bO2S8t!#5A%3Q!#6n$82O2Q8tO3dS8uQ!#6^&Q8:Q8b!#6Y+v!sp$!#6A3!u~$!#6A$w!#6A&Q8@!sa&w!sa$xg01ngS8yQ1>Q!#64=8FQ!#51'8HQ7b!#4d'zQ7dQ!#3?${Q24Q8!{x$|fsf0!{i;g1y!{i$g!wc%Q8lg020?S8}Q1=Q82Q7KQ8g!s2$iO3O3S8~Q!sB+!wM%7ZO2S90O3S91!w3-101Q8sg020dS92Q8lQ81Q8nQ8qQ7Z!y>$i!$eG%!xD$93!s4'qO2S94O9O4!#O+%7:Q73Q7<Q7?Q!#P<$2DQ!#P/$!%-+%95O2S96!#P/65TO2S9!%g0&CS98!#P&26{Q96O2O2Q98!#P&%6|!#P&'6|Q6|!#P&573O2S99!sa'7H!sn+6Q7IQ7J!u&$!#Of&95O3S9:O3S9;Q7M!sB$?!s<$O6S9<!t:&9;Q6|!#Od%9=Q!#O_-!sG&7O2S9>!#Oj+iO1Q5!#i#$p!#OoM!#p;;!#OoZQ77p+02BOQS9?Q8|fsQ8r!z25!#N3B!#5y1!s%5!s>$2CO1S9@!~G+9AO!#5l29B!s95C!#6#%9C!yJ%DQ!#N1-!#5m-!sd$!#5m+5G!sA-A!sA&95O4S9E!#55%!}D&{!#=E+8UQ!#;M18W!#;G%97O2!#;5$8XQ!#:J%9FO4fs!#5\5!#5#+O2S9G!}~7!#4k/9DO2S9HO2S9I!#4n0rO2Q9HO3dS9J!#4n/9D!#4n'9K!#4n8!u_$O4O2S9L!#4n-!sa$9L!sa$MQ!#D#&Q!#CzXx!#Cz3QO2S9N!s;2iO2S9OQ7iO4S9P!s>+2fO2S9Q!t%8!{<$!#>a&9RQ7b!wF$O4S9S!#CpDI!s`+TQ7fQ!#Qx0!w]$U!s\'!#B4,YO2S9V!su6A!su+W!tQ%XO4S9Y!#CpJM!se+Z!yf&!#d#%x!#47$zO4!#8n/!s_+]O2S9[!sx6E!sx+\!t_%]!t#0!#Cm-g!#Cm-9^!ty>!#4O%j!#Cm+9_Q8I!#GN01mO2S9!#Ej'!#GN,UO2S9a!sz2f|!sr+bO4S9c!t}%dO4S9eftQ9Gfp!|,&5!#;,-!#Ck&IQ7JQ8RQ!#7/$fQ97f0O5!#cK&22@S9gQ97!ue$6!#@~$9hQ7@Q9hQ5lQ7B!s/%!#3E$!zE$j!#9i7kQ1\Q6x!$p%$9k!$2z$9!s'$m!#:#&!#pg%5TQ!$?0$!#I$+kf!$`&%2S9nQ!sX+`!#::%!t2+5T!sM+oO2!#:5%!#8p$pg023YS9qQ5Tg025:S9rQ5T!$4B~!$4B4!%H@'<O1S9sO2S9t!$lb+9sO!%H@0!sH%u!$lm'9v!s/'w!$lm/9s!$lm39x!$lm/!sk,!$lm%9y!$5x89vQ6FQ4of:!$lg$9z!$;`g!$N3D!%7Q9f!$lVE!$lK,=O3S9{!$<R&7O8!$N\C9|Q!$<Y'!%5L$S9}!$75+1\f2!zs&~!wd%9~!vl$!$XX0!$O1%:0!$C$B!,B/$:!#f;+WO3S:!$ld'h!$U<%9!s7$!%Gf$!$:CXb!sh-!$:Or2O2!&3z&!}2,9p!}2&Q9oO3eQ7Ig026OS:3Q97g027;Q9h!}F$iO3S:4O3S:5g027fS:6Q97Q9iO2O6S:7!t$&:5Q9o!#D%%:8!#D%5!tI%9kO2S:9O2S::!#D4+jO1Q6xp+02ip!#D9M!$5N@!#D9UQ6yp+02COQS:;!#7b%!#:w-9]Q!#9&19_!#8|%:9O2!#8j$9`Q!#8#%:<O4!#7|9!#l+Q!s+48f!#DD%:=!#DW3:>!s95?!#Dj%:?O2O3S:@g029AQ:!#S@6!sf$!#Dl+!#E/-!t<$2O3Q9iO4S:A!#Dl/!v60PQ!#@Y'9R!vB&9m!#Df%O4S:BQ7dQ9XO4Q24Q!vH&!#Ru5!ug%MO1S:CO1S:D!uL+2S:E!#;u6!#D|/:@O2S:FO2S:G!#D|/9GO2Q:FO3dS:H!#D|/:@!#D|':I!#D|8!uo$O4O2S:J!#D|-!sa$:J!sa$K!#D|by!#D|3RO2S:L!s;2jO2S:MQ7qO4S:N!s>+2gO2S:O!t%8!|+$!#?p&:P!#@d&O4S:Q!#D|DJ!s`+RQ7f!#C6$!s}+2O2S:!#_q&!#CC-ZO2S:T!su6B!su+U!tQ%VO4S:W!#D|J!#pD&S:X!y|&!#5:%E!#D|$iO4!zH5p+!+-'$:Y!sx6F!sx+Z!t_%[!t#0!#D|-h!#D|-:\!ty>!#5?%k!#D|+:!#E{35!'UC$S:!ti$_O2!#Hx01nO2S:!#d-6VO2S:!#EB3}!t8+bO4S:!#4A%dO4fuQ:Efq!|H&6!#E?8:3Q:9Q!#8G$eQ9m!#E?/9mS:fQ9mQ1r!$$b7\Q5kQ:^!#Df$:g!$\g$:hO2S:i!#Wo':j!#Wo29l!$$F&rO2S:k!vu%lQ!sP81q!sE%mQ:j!#E0%:m!#XD':mQ:mO3eQ:lg02;ES:nQ1qQ9l!#;S$!#XY09mO2Q!t=%Q7HQ9l!s3%!#XV&!u^%3S:og02<gS:p!uq'O6S:q!t@'oQ:m!#;G&r!#;G5:_O2S:s!#;<+kO1!%G?%jp!#;AM!$IiE!#;AP!$0U@np!$J5Ip!$0_0O@S:tp+02DOQS:!#v#6:NQ!#4O':P!{t0:gO2S:v!#<A%O4S:wQ7dQ:V!#8}%!{+=!#<G<I!#<G67!sG38^!#;y&x!#<44y!s95z!#<G&z!#<G${g02>A!#Z5+!#<G/y!#h|;!t<$!$%K,H!#ju$:|!sI&:|O2O3O4S:}!#<b;!vn8:i!vc-~!vc6!#<b2IQ!#<R/;0!#306!#<R0{O2S;!sS$!#h@0:EO2Q;1O3dS;3!#<R0{!#<R';4!#<R9}!#<R&;5!#<R/{O1Q;5!sa$6!#<RT|Q7{!#<0$7yQ7aO4S;7!#6H'2hO2S;8!sX1!#;{,Z!#6Q&;9Q8IQ7_!vu$;:!#;{3nQ7f!#9r$!sb+3O2S;!#E''RQ7rQ!$#:%;<O4S;=!#;8A!$-%%S;>!|8/!$C%@!'Jo$;?O2S;@O2Q7qO4!y:5p+01_O2S;AQ7e!t`%B!#;9;i!#;9%S;CO2S;DO2S;E!u$9!#;?-l!#;?+;F!t'3;!#i~$S;GO2S;HO!#[K%!$,d'8HQ7jQ7kO4S;I!to%JO4fvQ;0fr!z[&7!#X~;:v!#7e$;KQ:i!#:e+Q7:Q:i!#k\/!$3Q$!s/$!~'$;LO2S;M!#;%+?!$2s$;N!%Mu$Q;N!$oh'27f0!$ob,!uX%7KQ1@Q1=g02>mS;O!s1%?VS;PQ1@g02@4S;Qf0O1O4O3S;RO2S;SQ24i2i1xi2j2bsn10112i00021112j00!t'%g02A4Q5mO1S;TO2S;U!#<H';V!#;v2:hQ;MO2O2Q;Vg02BBS;WQ:gQ1qQ!-xw+Q:h!sR&!uv%!$su+5kQ;G!$sJ,;!&6,$GQ!v$88Q6o!v%-!uG$!u<6!u#+`S;YQ3SQ5{!uP$DQ5nO2S;ZQ5{!t22f0!st@i2k1o!sy$kS;[!uz&;T!x+&;NQ8I!tD,CQ4HQ;NQ;U!#3d$!s1$!sE$e!w~+Q!wy$Q!wt$Q;QQ5n!wp%g02Be!wB$O6S;\!xs-!w9&;XO2S;]!u|,fCO6!{Q$X!v{$f0O!%d0$!&{J2!#7V$!wr&7H!x#+6!#tc%:i!#qJ+;LO3S;^O3S;_g02DAS;`!sG$?!sA$!#UK$;Ng02E]S;a!tq&6Q;_!%Zt+DQ;R!v,$jS;bO5S;c!uy%S;d!v3'c!v6$NeS;eO3S;f!#@i5;HO2S;g!#@i+lO1Q;?p!$M5&!#@nJ!$cYJ!#@nK!#@i@op!$c}Np!#@n'O@S;!u?$EOQS;i!#5T5;7Q!#9=';9!~l&;]!#II%O4S;jQ7dQ;<!#<y$!#4}=Q!$'3;7!#@^>7W!#@93;k!s95l!#@L%;!#g:$;mg02G9S;ng02GeQ5C!#@95!sn$!sT$o!sD37XO2O3Q;LO5S;p!#@7;!v<2;U!v4+q!v4'S;r!v7'S;s!'4f'!$%h1:CO1S;t!uF,uO2S;v!#8c6S;w!#@C/;mO2S;xO2S;y!#@C/;0O2Q;xO3dS;z!#@C/;m!#@C+{!#@C8!uk$!#@C$|!#@C-!sa$;|!sa$}g02HQS;~!|T$!tn%!t{%!~A%;]Q!~3$<!#9F'Q;b!#4u%8CQ12g02J0S<1Q1BO2S<2Q1XQ!s4$g02JYS<3g02KBS<4!ww$>Q;of0!#=86!s+-8ZQ8Y!#AM$8XQ8HO4S<5!#@J+iO2S<6!#=v7p+02[!#=q&<7!#=q25kQ5c!#90+O!#r@&O4S<8!#Am28QQ7f!#@3$!t&+4O2S<9!sG&:PQ8SQ!$73%<:!|K%!uP<\Q!$;u%S<;!tf05bO2S<<O2Q7aO4!}`5p+!+SW$<=Q8K!t:%>!#AG;!'al&S<?O2S<@O2S<A!t]9!#AG-m!#AG+<!#BL05cO2S<CO!#Wc%!$<4'9RQ8MQ8NO4S<D!td%EO4O5fw!yO'0Q90O3S<FfsQ24O5p+028O!+K/&i!#GJ%;wO2S<Gf0g02L2S<HQ<GO1O;!#7~%;iQ!}#$!|U7!#4;<!#4J7!#4SC!#c/%S<I!#4C,<J!#4V2!s$3S<K!#4f%<KO2O3S<LQ8cQ!$88'!#4\-!st$!$P<8<IO1S<M!sD'8gQ<MQ!$7i$!s<%S<!w3$O!#4w%!v5$!$3+%k!w7$TQ7GO3S<!,?g%Q2!xl$Q!#Mj5!#4S,<RO2S<!&W71S<T!#4d6!#4a/<LO2S<!#@=%!#4^+vO2Q<UO3dS<V!#4^/<L!#4^'<W!#4^8!uR$O!|r$X!#4^-!sa$<X!sa$YQ!$78C<5Q!~}+<7Q;U!~B+ZQ7dQ<:O4S<[Q24Q<EO4S<\fwf0!zc$!za$!#I13g!w,4;O3S<]!{O'v!$7<+<NO3O3!s?,90O3!$7'0S<^Q<TQ92Q<PQ;uQ2@Q<R!$7%%<N!$6s%!x$%_!s4&<RO2O9S<`O4g02MIS<a!|%&!xu'<Q!#9[7<bg02N]S<c!/8P~!/8PV!s/-!+>D8!#SBD!#e8&p+!+D/$<d!#hY02>O2S<e!#5F+<6!#57%f!sL-3;O2S<g!#5r7!#5o$2S<h!s_&i!yb$!sJ'8G!s=&j!ys%k!#h{;:!#:k$S<lQ!$Wj-:O!s=&m!u,/FO2S<n!t_<kO2S<o!s_&pQ!#eX+\Q:a!s=&q!t_%rO4S<s!#i1JbO2S<t!sh&u!#8R-!#z4@BO4O1S<vO2S<wO!$X$,;8!ss&!$UR-3:O2S<!$UR<lO2S<z!s_&{Q:!$Lv,:T!s=&|!uU%}!#;K:3<!#;K'~O2S=0O2S=1!uu>!#;K$3?!#;K'!t$3<!&ps&S=!s'$3!sg,9Q!td%=4!x3/BO2S=5!u\<jO2S=!zM&=7Q:!$Q8,!#p`%S=8O4S=9!ua$=:!'1~$JQ<Qp+01F!~J&!-Wu,!$qg$fAQ=0!{<$!w1$!-{;%<wQ!-Hd:3?!#Ct$mp!$na&!#M8A!+yo/<Q!+/%$!/,:,S=;!'JI,Q=2f=O3S=<Q1!+/?33<!ts$p+039p+038p+03!s?$6p+034p+03!yI$!xB$3p+032!/,q%p!%3}$!$q4&BQ<~!'T,-2n!'T=02o!s6130!s621O!'T]3S==!&zF%!t1'v!#N}?3Bp!%,ZM!#PK,O@S=>!$r?$Xf!$@x$!s$+S=!-tf&!%|u&!,l1c!s-&!/6RUi2l2r!&U:$lO2i2m2m!&=X$!yS$7Q<cQ1!#9S~!#9S~!#9S2!$=c&p+01eO2S=@!#9S1=O2S=AQ<xO4Q!#4}'<{!#8o/7`!~%&B!}|%C!#8o;9[!sP&DQ7fQ!#3Q0EO2S=!#cZ&=7Q!$=6+\Q9!#8@%=F!t0%GO4S=H!#8@JaO2S=I!sh&J!#8@LAO4O1S=KO2S=LO2Q!#:^/39O2S=!#5#&<pQ!$Bl+\Q9V!t<&!$_;$=O!#7i;;!#7i&=PO2S=QO2S=R!uF>!#4}%>!#7i;=!-L4&S=SO2S=TQ<j!w,/AO2S=!ty'<fQ9O!u,-!$Fr$S=VO4S=!$DU$=X!#7:$I!#7:%E!#7:%I!#7:6Qp!#5@'!#7:%=L!#7:<>!#7:$!#75Fp+02d!#7:6!tY2S=Y!#7=/Sf=!+?S7!#9/$!#7565p!#7'&!#<Q$p+032p+03!tz$I!#7='cQ!'O<,2IQ=!+:Y/2m!#7@1!#7PF!'dw7!t1/K!#7@@Ap!#7;Sp+02X!'Ge%!#`d$I!#7@-S=ZO2S=[!#5s%!#7C~!#7CI!s-$lQ6v!#7,~!#7,R!#6|Z!$jS&p+!+p;$=\!#6|1<O2S=]!#4#$!#3r-!#6|/p!}k&^!}f%_!#6|;8S!sP&`Q7f!~u2DO2S=a!~u,!$i{+\!#]:&S=b!t0%cO4S=d!#6|A<=!s[&e!#6oL@!#6o$fO2S=gO2!#8o038O2S=!#tK&=7!#ZA+7\Q8M!t<&i!tq%j!#6o;:!#6o'kO2S=lO2S=m!u99!#6o-=!#6o<!-Ke&S=nO2S=oQ=B!vx/@O2S=!$zw&<xQ8EQ<;O4S=!#L+$=!+S{%H!#6^%D!#5'%H!#6^2Q6vQ=l!#4e+!#6_&g!#6_<=!#6_$!#l{K!#6_:!/'53!#6\%n!#6\::p!#6W94p!#6M&<p!#7+&1p+030!t6$!#6\'b!#5Q/HQ=k!#6</l!#6L1!#6lF!#6\@HQ=!'eR@3@p!#p9X!#6\&V!t5$!#6\0sO2S=t!#5+%!#6\~!#6\Gp+023!#6V~!#6VI!#6MZ!%,P&p+!,,?$=u!#6M1;O2S=v!#3]$!#3P-!#6M-!sS+b!#gO&=w!}_%x!#6W;7r!sP&yQ7f!~]2CO2S=z!~],!%+>+\!$/:&S={!t0%|O4S=}!#6WA;A!s[&~!#6WL!'{Q$>0O2S>1O2!#8J037O2S>!#Ww&<f!$+0+7\Q7j!t<%>3!tq$>4!#6W;!'xR&S>5O2S>6O2S>7!u99!#6W-<!#6W;>!&us&S>8O2S>9Q=^!vx/?O2S>:!u,'mQ7^Q;>O4S>;!ty%<!#6W$G!#6W%C!#4{%G!#6W6>6!#4`/2!/Aj$>1!#6Z<!'zO$!$>BL!#6Z:G!#6Z8>8!#6Z:9p!#6U93!#6K'!#Xd$p!#6U&o!t6$!#6Z'a!#5O/GQ>5!#6&/k!#6:1!#6jF!#6Z@GQ>!'U~@3?p!$#hX!#6Z&U!t5$!#6Z/>=O2S>!#5J&!#6Z~!#6Z?p+01o!#6R~!#6R@!#hC[RQ!#dR%!|~,:O2S>?!#3B$!#35-!#6<7a!#6<&>@!}D%A!#6<2<|Q7f!~1%!#ax'<mQ:MQ=8!sY%BO4S>C!#5e8<l!#5TL>!#5T$DO2S>EO2!#7G036O2S>F!s}'xQ:`Q!#h#%>G!#5C;8!#5C'HO2S>IO2S>J!vl7!#5C0;!#5C<D!#5C'KO2S>LQ=wO4Q!#lF'=4Q<dQ:XO4S>M!tl%!'aN$1F!#56%!+/$%2F!#567I!#3</!%ds$>f>Q>E!#59<;!#59$!$`kK!#59:F!#599K!#59:8p!#5492!#5&&!#d}+!#54$n!t6$!#59'`!#4-/FQ>H!#4a/!+9|1!#5IG!#59@FQ>D!#59@!{|$!$5vU!#59&!'TI%!#59/OO2S>P!#59~!#59>p+01k!#51~!#517!#cp[TQ!#a:%!#4S+9O2S>Q!~n%!~a/!#5$7`!#5$'R!}6%!$}Y3=NQ7f!}n%!#_H'=4Q9OQ=V!sY%TO4S>U!#5$8=D!#5$L=!#5$$VO2S>WO2!#AO035O2S>!#Tn&<mQ9`Q!#dg%>Y!#5$;7!#5$'ZO2S>[O2S>!$^YD3:!#5$<!/PQ&S>]O2S>^Q>@O4Q=!$0t&<jQ=@Q9ZO4S>!$9>$>`!#5$$E!#5$%A!#3F%E!#5$7[!#3'/!#L+$=!xD$Q>W!#5'<:!#5'$!#4~F!xd$!#5':E!#5'9]!#5':7!#4~:!t^$op!#bn-!#4~$m!t6$!#5''_!#3x/EQ>Z!#4S/!+H91!#5;G!#5'@EQ>V!#5'@!w6$!$CvU!#5'&S!t5$!#5'0aO2S>b!#5'~!#5'6Q;H!#4y~!#4y-!#ad[K!#_;&!#4C+8O2S>c!~^%!~Q/!#4p7_!#4p'd!|~%e!#4p3iQ7f!}^&!#]I'j!#]I&O4S>fO4S>g!#4p9`!#4pL<!#4p$hO2S>iO2!#64$!#4p'4O2S>!%\P&=4Q8XQ!#b[%>k!#4p;!+QG&S>lO2S>mO2S>n!vl7!#4p09!#4p<!+0X&S>oO2S>pQ>RO4Q=]!tg'BQ=\Q8QO4S>!#D`%!#`[%D!#4p%@!#33%D!#4p7m!~p0!&$]$<!xD$Q>iQ1rQ>o!#4q79!#4q$!%AlJ_!#4q:D!#4q9oQ>o!#4r86!#4m9!#Pv$np!#SJ/!$&J+D!#4r'^!#3g/DQ>l!#4B/!+V=1!#5&G!#4r@DQ>!-iM@3!w8$!$QeU!#4r&R!t5$!$$^1>s!#4o~!#4o-Q;T!#4g~!#_u^e!#]B&!#41+7O2S>t!~L%!~?/!#4^7^!#4^'u!|l%v!#4^2>3Q7f!}L%!#[P'=B!#[P&O4S>wO4S>x!#4^9y!#4^L!+d5$>yO2S>zO2!#5z$!#4^'3O2S>!%eK&<jQ7yQ!#`b%>|!#4^;!+`}&S>}O2S>~O2S?!$OX7!#4^08!#4^<y!#4^&?1O2S?2Q>dO4Q=v!uf'^Q=uQ7nO4S?!#`]$?4!#4^$CQ<Qf~!~u&C!#4[7~!~Y0!&=Y$;!xA$Q>zQ1rQ?1Q;T!#4\5!+bu$!%x6K^!#4\:C!#4\8?1Q?1!#4\85!#4W:op!#4M%!#Rp,!$#l+C!#4\']!#3Q/CQ>!-Jo/2!+kw1!#4lG!#4\@CQ>y!#4\@!w9$!$_>U!#4\&Q!t5$!#4\1?5!#4\~012=p+01_!#4Vx!#]y[Z!$EF&!#3x+6O2S?6!~;%!~-/!#4M7]!#4M&?7!|[%!$Xh3<qQ7f!};%!#Zg+^!#Zg&O4S?9O4S?:!#]y9|!#4ML:O4O1S?;O2S?<O2!#5i$!#4M'!xR$=!tO'B!#_J,?!$Xp;3!+tb&S??O2S?@O2S?!$XpD37!#4M;?;!#4M'BO2S?CQ>uO4Q>?!tg'wQ<tQ:RO4S?!$Xx$?!+lc%BQ<Qf}!~f&B!#4M6?@!~J0!&J{$!}'$6Q?<Q1rQ?BQ;Tp+01j!#4P37!#4P$!#4KF!xf$!#4P:B!#4P9BQ?B!#4P84!#4K:np!#4A%!#R@,!#}]+!$Cc+\!#3E/BQ?!,xJ/2!+yY1!#4`G!#4P@BQ?;!#4P@!so$!$lcU!#4P&P!t5$!#4P2F!#4Pzp+01[!#4Ho!#]8[!$@n'!#3j+5O2S?G!~,%!}x/!#4?7\!#4?'H!|M%I!#OF3FQ7f!},%!#Y~'=w!#Y~&O4S?JO4S?K!#Af9N!#4?L9!#4?$LO2S?MO!#?p%!#4?'1O2S?N!s}'^!#^a,?!$@y<!,'j&S?PO2S?QO2S?!$@yE6!#4?<!,\c&S?SO2S?TQ?7O4Q>!%>v&>@Q=IQ9TO4S?!%@4$?!+9N$1AQ<Qf|!~U&A!#4?7Q!~90!#]0%!xA$Q?MQ1rQ?S!#4?%ip+01e!#4B16!#4B$!&SwK!#4B:A!#4B9SQ?S!#4B83!#4=:mp!#43%!#Qj,!#{E+A!#4B'[!#37/AQ?!$@h0!,0d1!#4RG!#4B@AQ?L!#4B@!w?$!%;jU!#4B&O!t5$!#4B2W!#4Brp+01W!#4:f!#\Q[T!$={&Q<9!}j%!}]/;UQ<!#@z%X!#3a3bQ7f!|O%!#Xo'>@!#Xo&O4S?YO4S?Z!#3a9i!}S06eO2S?[O2!#4Z$!#3>'0O2S?!#hd&=w!#]/,?!%f{;32!#3>'^O2S?_O2S?`!uy7!#3>05!#3>;6e!#3>'aO2S?bQ?HO4Q>c!um'RQ!$t2%S?!%HN$?d!#3>$@Q<Qf{!}Q&@!#3>7_!}51!#[V$p+024Q?[Q1rQ?a!#3>%hp!+iF&`!#3A/5!#3A$!$YYK!#3A:@!#3A9aQ?a!#3A82!#3<:lp!#32%!#PP,!#yM+@!#3A'Z!~60@Q?^!~i0!,EX1!#3QG!#3A@@Q6e!#3A@!wB$!%\CU!#3A&N!t5$!#3A2e!#3Ajp+01S!#39]!#Z{[s!$:T&Q;;!}\%!}O/;UQ;!$ej$?f!#303{Q7f!|A%!#WA'>R!#WA&O4S?gO4S?h!#308>3!#300\O2S?iO2!#4%$!#AB'oO2S?!#\O&>@!#[Y,?!#gh<1!#30'lO2S?mO2S?!#ghE4!#30<!,A,&S?!t_$pQ<7O4Q>t!tg'dQ!%B]%S?!#gh$?rO4f~Q<Qfz!}=&?!#3,7m!|y1!#Z$$p+023Q?iQ1rQ?o!#3,%gp!+uH&!&Q+$!#30,!,Ht$!$UIL!#30:?!#309oQ?!#go9!#uJ'!#3'2kp!~y&!#O3,!#wR+?!#30'Y!}}0?Q?!#go0!,Qr1!#3@G!#30@?Q6\!#30@!wE$!&,[U!#30&M!t5$!#302!#gocp+01O!#3$T!#YM[U!$t/&Q:S!}K%!}>/;UQ:P!{P%t!~w48Q7f!|0&?!|0,!#Uk%O4S?uO4S?v!#X}9q!#KdL6!#Kd$wO2S?xO2!#4;$!#3B'nO2S?!$H5&>R!#ZN-z!#3B;!,YI&S?{O2S?|O2S?}!vD7!#3B03!#Kd<w!#3B'~O2S@0Q;9O4Q?!%'8&>uQ:YQ:ZO4S@1!tl$@2O4f}Q<Qfy!}O&>!#3B7|p!}30!{g$6p+022Q?xQ1rQ?~!#3B%!&|=$p!,3b&Zp+01V!#3E'3!#3E$!$R2K!#3E:>!#3E9~Q?~!#3E8!#su'!$w77hp!#N9/!#u~+>!#3E'X!~:0>Q?!/8^/2!,^I1!#3UG!#3E@>Q?w!#3E@!wH$!&bfU!#3E&L!t5$!#3E1@3!#3EZp+01K!#3=K!#XB[W!$oR&Q9U!}=$S@4Q!}3/;UQ9!~\%@5!#373VQ7f!{}%!#Tc+u!#Tc&O4S@6O4S@7!#K:9!%W806VO2S@8O2!#40$<!$Q{&>d!#Xn,@9!~_;2!,gS&S@:O2S@;O2S@<!uo7!~_12!#>{<!$5W$S@=O2S@>O2S@?Q:PO4Q?!&5>&?7Q9[Q9\O4S@!$GN$@AO4f|Q<Qfx!|l&=!~b7@;p!|P0!#W@$p+021Q@8Q1rQ@>!~b&ep!,5>&]p!,Gm&Up!,}l$!u8'p!$N=N!~e;=!~e9@>Q@>!~e8!#q~+!$rb7gp!#M`/!#t/+=!~e+W!}Z0=Q@:!~50!,lY1!~uH!~eA=Q6!$5iA!wK$!~`Qp+02LO@S@!,`F$!%Qy$=!~h3C!~hSp!$XK$!~`A!#Vh[N!$k:&Q8L!}$$S@D!}'0;UQ8!#cN$@E!#pg3;Q7f!{r%!#S|'?7Q!%I0+@FO4S@G!~W:b!~W1MO2S@HO2!#3P$<!$_S&>u!#Wd,@I!~W<n!~W+JO2S@KO2S@L!uo7!~W11!~W=M!~W&!tg$NO2S@OQ9R!#Z3$!uc&H!%M%&S@!#B,$@QO4f{Q<Qfw!|^&<!~W8!y3$!|B,!#VY$p+020Q@H!~W$N!~W&!#VY$p!'0r5!u8,p!$K[Q1L!~Z9<!~Z:NQ@NO3S@R!~]7!#p3'!$n`7fp!#M8/!#r<+<O<S@S!~`&V!}U0<Q@J!~00!-'q1!~pH!~`4S@T!t426!',4@!#e2$!~^Qp+02KO@S@UO4S@Vp!%]\&<O!zY$WO2S@XO2S@YO2S@Z!~r%!$}/Kp!$+S$!~j8!#VA[k!$gD&Q7h!}2$S@\!}50;UQ7a!{D%]!~a3;>Q7f!{|%!#SU'?HQ!%o4+@^!%V#:={!#JHL!-01$@_O2S@`O2!#3z$<o!t?'7!#W],@a!#3%;!-%r&S@bO2S@cO2S@!$lz9!#3%-0!#3%;@_!#3%%eO2S@fO2S@gQ8H!#Z+$!sr%<7!%ss&S@h!to%iO4fzQ<Qfv!},&;!#3%7cp!|f0!#VU$p+01oQ@`Q1rQ@f!#3%%!#VU,p!'$[0!u8,p!$IYQ!'%:%!#3+6;!#3+9fQ@f!#>`8!#nr'!$k/7!~r$!#Lw+!#p{+;!#>`'U!}p0;Q@b!~N0!-0o1!#36G!#>`@;Q@_!~{A3p!~vTp+02JO@S@j!#>`$I!t8$!#>`2k!~lCf~!~a1!#Uz[b!%MZ&Q:`!|a$S@l!|d0;UQ7!#^O$@m!~X3:XQ7f!{S%?!%V},!#Rk%O4S@nO4S@o!~[:8!#>;0YO2S@pO2!#3Q$=!sw'?H!#Vv,@q!~8<!->?&S@rO2S@sO2S@t!uo7!~802o!#>;<!0A<$S@uO2S@vO2S@w!%c7$!%Nb';9Q:TQ:UO4S@!&iy$@yO4fyQ<Qfu!|9&:!~88sp!{u0!#UK$p+01nQ@p!~8$v!~8&!#UK2p!,</,!u8'p!$FwQ!,2M/!~;4:!~;:vQ@v!~;9!#ml'!$h17!~+$!#LP+!#ou+:!~;+!#=,0:Q@r!}c0!-<<1!~KH!~;A:Q6!-1X@!#cw$!~6Qp+02IO@S@z!~;%H!t8$!~;3{!~;;fz!~3$!#Tp[b!%GD&Q9`!|S5;UQ7!%5j$@|!~#39ZQ7f!{B%!#R0';9!#R0&O4S@}O4S@~!~#:V!~#1?O2SA0O2!~x%!%bw-!#Uf+A1!~#<!-LP'A2O2SA3O2SA!%%~7!~#1n!~#+SA5!~&4!&-`%A6O2SA7O2SA8!%oO$!%H{':PQ9VQ9WO4SA!#p?$A:O4fxQ<Qft!|$&9!~&7A3p!{d0!#Tk$p+01mQA0Q1rQA7!~&&!#Tk7p!-b8$!u;'p!$DEQ!-SS$!-a`$f|!~&39!~&9A7QA7!~&9!#lf'!$e07!}s$!#K{+!#no+9!~&+S!|w09QA!-,//2!-GP1!~:H!~&A9Q6?!~&A!vs$!}}Qp+02HO@SA!-4_%G!t8$!~&2A<!~&3f!%Ee$!}q4<\fwQ<Q!%k:6!y`,<@p!wB0!#Ot$p+01lQ<<Q1rQ<C!y`&!#Ot7p+01!-Tt%2!-WT$!$=UO!,wy-f{OO!u$%0!u$5!y`/<CQ<CO3SA=!yc7jp!$kh>!yT$!#F]+!#i5+8!yc+R!xX08Q<!$AM0!-a-1!ysH!ycA8Q5b!ycA0p!y^Tp+02GO@SA!%^5%F!t8$!yc3!%^8'frQ6!&}%$EQ<b!y6,;Dp!vm0!#J%$p+01kQ;@Q1rQ;H!y6&!#J%7p+01!-]d%2l!y6%!$6IN!-`;$Cf~fzOO!%q:<A@!y6/;HQ;HO3SAA!y6&r!y6/!#aU'!&3U<!#A[+!#c^+7O<SAB!y9&Q!x-07Q;C!xa0!-gQ1!yIH!#V74AC!t43?Q;hO4SA!wZ$E!td%1O2SAEO2SAFO2SAGO2SAHO2SAIO2SAJQ4HQ1EQA@O2Q6<QAAQAI!&RY%;H!s:%!v?&AHfj!sI$BQAGf<Q6<!u`%A!yP$<!sA$CQAEfb!s1$!tR0f;f:O4!s$,SAK!s5/!s$?!&8c%!&8X~!&8X[!&7X%Q<bOReO!/?D&!%xa,!%zQ$5CQ<QQ!%}u3AL!&E@73eOBOBi2n3sf!&nn$nOB!s-9!t?&7QQ!'8\/Q88Q8oQ!'7M2!'_%8!t<$!su%!~H$!vN$gf0p+025O!2'n$_!#6@$!'i?,!'kp'AM!'iD&!s9%Q!'_`&Q!'_U4!s[&1O3Q!'^<9ANQ7NQ7OQ!'Z>6Q6~!'Z<~!'Z<XAO!#5_%!'Z<EEp!'Z<~!'Z<EU!'K=$!#I-,!'R`-tQ!'PJ2v!';O&Q7yQ!'NV%APO4SAQ!'CN9O7Q87Q8;Q8A!&SN;!'HO-!'207!',`%!'2$,AR!'EL?!zc$!'EG4AOQ!tw<Q8bQ!'B#'!sL$!&,5-!'cC%SAS!|W7SAT!up9uQ8vQ8x!&/C8!'4w$ARO4SAU!'>}<!uB$!&-k&ASQ8~Q!'>A3ATQ92!sC$!'><393Q!'=~A6S!&QH%!+]F%AVO2SAW!&eK:S!+A6$AXO2SAY!&Ov'AZ!'>15AWO2O2QAZ!'&u/!sB%!+]x$SA[!&d~'A[QA[!'>D/99!si'!'>9$!s3$!'>96AVO3SA\O3SA]!'>9+AVO3O6SA^!t/']QA[!&dm%A_!#3Z/!'>-&!'sE9lO4!'>C~!'>CXA`QAUfsQ8o!'>Cz6!'eC,SAa!&;j3Ab!s95c!&;}%Ac!yd%d!'>@;!sd$!'>@8!t:$2O3QAVO4SAe!'>@VAYO!'>@3Af!'>@7!ui+RO1SAgO1SAh!uJ+2SAi!'>PCAdO2SAj!&;~18oO2QAjO3dSAk!&;~/Ad!&;~'Al!&;~8!ul$O4O2SAm!&;~-!sa$Am!sa$n!#6S59eftQAi!'7LH!|B%oQAY!&]L,9gQAYQ!'6vA!~d%!''i$SAqO2SAr!'6v1A!&Za&1>Q9nQ!sF+!'6d3AX!'6d&AsO!'6d&AYO2SAtQ9qQAXQ9rQAX!'6Z~!'6Z39tQ9wQ9xQ!'50BQ!'5%~!'5%E6^!+JGF!'4sO!'4p%!'4f3!xc%uO2Q1[QAu!'4f;Q:!+Je-!'3|~!'3|sAt!'3|&As!'3|$Q:3QAY!&zF$AvQ:6!|+$!'3b$Aw!#9R&vQAs!#9R&x!#9R/!'3L&!#9R9mO4!'3a~!'3aXA!$;[&!'3aI!v]%ApO2SAzO!'3l3A{O4!#4D9Q:@Q!'1[RArO!'1['A|Q!'1[,!t7&!#8/2IQ!#7w0}!'1K7!'151Ai!'15'A~Q:IQ!'0>=!'+{-:[Q!''-1!'&f7!|Z$B0!#@m$_!#u4%!vM%B1O4fuQA}!'%xEAz!zX%B2QAr!#7k,:fQAr!'%s?B!'G%$SB3!&k8$B4O2SB5!#CY'B6!#CY2Aq!'$Q%SB7Q!sE8!'%h%B8QB6!#84%B8!#Ch'B8QB8O3eQB7Q!'%c$Aq!'%c6!xN$!'%c+!tE'!#D$&!uN%3SB9Q:p!u\'O6SB:!t6'9QB8!}C&B;!}C1s!}C@n!#Co$!'%h~!'%hJ!'$h+B!$C`6!'$h=B3O2SB=O!&}''B>Q!&}',!yt>Q:{Q!&~<RB5!t7-?!t76!#BL5IQAgO1SB@!}K-BA!&~D7!&~-1A}!&~-'BBQ;4Q!&}7=!&{6-;BQ!&y:1!&xr7!}K%CO2SBDO!&xr+!&xa%BEO4fvQBA!&xaEB=!zc&FQB5!&xa0B5Q;MO2Q!&vB4B4!&vB+Q;WQ!}Q$!&v=-B4!sM&!&v=5BC!&v=,BGQ!&uH';ZQ;[Q!&sJ6BGO2SBH!&sJ,?!&sJ$BG!&sJA!xd$!&sJ+!u/'!&sJ&B5!&h/$BIQ;`QB5!&s72Q!&s2,BI!&hS,O5SBJ!&r~%BK!sS&BJQ;!~&$L!~&0!#a:&!~&:oO4SBM!#aR~!#aRUOQSBN!|i6!&r+7BHO!&r+'BOQ!&r+,!zH>Q;mQ!&p#1!&oO$BEO4SBP!&oO5IQ!}@,SBQO2SBR!#jV7BSQ!&o11BA!&o1'BTQ;{Q;}Q!&n5;BH!y+&U!&n57!&m},Q<3Q!&msB!&aH1!#<P2k!s+$b!~1&V!&m78BWQ!&as%!#31+<>Q!&j|1!&j\1BVO2SBXO2SBY!&j_'!&jN%BZ!&jN/BA!&jN$B[!&jN?B!tr$\f0Q<HQB\!&jI,BNQ!wy$!wW7!&jIQI!sD4!sJ-!'lY$SB]!#78'1SB^!s3,!s$9SB_!#UE%B_O2O3SB`Q8cg02O7SBa!&jI5!sy$!&jI8B]O1SBb!&jI,Bb!&jI%!s<%SBcO4SBd!{A&!v5$!'{4%2OiSBeQ<PO1SBf!{F61!'<K7K!u<'g!uO5hO2SBi!#:[6!s%$2>O1SBjO1SB!&{:'SBlO2SBm!#aT1Bn!&k=CB`O2SBo!#V=1BRO2QBo!|j$p!#V=/B`!#V='Bq!#V=8!vF$O4O2SBr!#V=-!sa$Br!sa$s!#bx8!&je$BZO4SBt!&jeIBeQ<!x/$u!{`'R!&j_+BcO!&j_+BR!&j_6BvQBnQ92QBfQBQQBhQBl!#cL%Bc!&jQ%BhO2!s1'lO2O9SBw!#c_-BDQ!'5`,!'2V8!'5X%!s%+q!x',!&cX'Q7K!|f$!'0j-zQ!'5[,ByO2SBz!'2D8!si$g02PGSB{!yV'!#:?630O4SB|O2SB}O1SB~O2SC0!#HM'C1!#>\3C!#<`&C1Q;W!#@>$!#>\/C!sM&!#>\/BVQ!'5`=9Q6oQ!ur$!uG@Q!uBB1O4SC2O2SC3O1O2SC4!#[3'!'65,g02QVg02RiSC5Q!um$C!%;9$!'6F6!t_;!t&+k!v@&B~!xb,8I!sF,!'6>&C0O!'6>&C0QC0!'6>&!xR6g02T<!th$!'6E'UJ!s6%6!'95-BX!vS$g02Ve!$&u-!#}=$C!-pp%g02XAg02YT!xn;C7O1O2!#}v&g02ZdSC8QBxQ!,cU$Bxg02\7!se8p+02HO5SC9!-[y$!#~`%Q3!1fr-!tW+]JQ!t;1!tt/^\!to:!sU9_o!sUE!tI'!$,m%g02a@!s\%Q11Q10O1g02a]!so;3!ty;c0!tyPdC!tyH3x!u/5+02O!s{9eV!tRF!x40Q!,hY$BxQ!wt$!wv,C5Q3i!s[A!#4_-B!'OY'SC:!sr3!u0/N!u06p+02K!s>13g!uV7fk!w&Ph?!sUH3e!u^1p!,,G$!wK-!209+C6!v0KC:!v0,;!v0;g02i!wz5!$5G,O5!tz$!$/|2!s$NSC<!#9Q0!s%~!s%~!s%~!s%IC;O1!s$~!s$~!s$CSC=QC6QBxQBXf!-T=$?!z,$Q5~!{Z%O2SC>!#^m%!sA%g02jjQC<QC=O2QC>O3eQ4HQ4CQBx!sO%!s1$g02l>QC6O1!sG&1>!,BL%5bQ4:QC!$qX$1SC?!#_t+XQC?O3eO<!#UJ%V!#UJBD!#UJ0C!#UJ1D!#OD$C@Q;`QBD!#UJ<7QC@QBxQ1DQB!+@i$jSCAO5SCB!#?T2BMO!+iV$CCO3eSCD!#=^&BQCCQ;NeO3SCE!'If5<CO!,#<&B|O1Q5!$Bh1!#U`E!%9aKp!#U`IQA>p+02FOQSCFQBtfwQBm!#H'4!'GvB!#O21!s+$2!+<;1SCG!z=5H!#Nk%CHO2O3SCIQ;ng02mP!'Gl+1HQ8]O1!#NU+!sn$!sT$!#}Z38eO!'Gq'CK!#Vp/!#Ja$!#SV:!s+&\QC0!$T{$!#SN4CLO4f!-q+'!#WP-!'JA+2SCM!#Ka6SCN!#Mt/CIO2SCO!#Mt2mO2QCOO3dSCP!#Mt/CI!#Mt'CQ!#Mt8!ue$O4O2SCR!#Mt-!sa$CR!sa$S!#XW48!|9'X!|9&TQBxQCA!#F@%!#XR=CJ!#XR'!$WJ-A1Q!$V71!$Uo7!$0;$O2SCU!$Ui'!$UX%CVO4O5fx!th'm!#WW$CWft!#WW'9!#WW3CNO2SCX!#WW$CXO1O;!#HZ&}Q!/7|7A7!}F+C2O1Q!,|J$!%&-;!$TG;!}KoQA;p+02GOQSCY!z{,!w#A!z{+8!&B@%!vr6ZO4fxQCM!$YL6!$%[/>Q7:Q<<Q!+M-2A!+L{+C[!#On25b!+L@&C[!#8:%<CO2QA=!+Lp3<<O2!+Lm,!s`'!#pX&<<!+<V$C\Q7MQ<<!+L_,C]!x#&C\Q<C!#p[%C^!#6h%CY!vJQ!zQ%C3!$]U&C_!vU7`!vU<Q9DQ!+I?1!tHAC_Q!$^=,!t/'a!t/$!#3[2!#3^$jO1SCb!#3c-c!$^S7!+I%1CM!+I%'CdQ9KQ!+H2=!$m=-@qQ!$l&An!#St<2O4SCe!xD%!vm$f!zL$!$l#%!$kn%CgO4fyQCc!$kn6!#nl1A0!xw&hQA7!$2%17!$2%<@u!#y9$CiO2SCj!$1v26!$1v/!sF+!$1v46!$1v&Ck!$1v+7O2SClQ9qQA6Q9rQA6!$1v~!$1vc9|Q!+<\DLO4!$]K,\O!-[<$!$/M~!$/MyCl!$/M&Ck!$/M,7!$#s$CmQ:6!yP$!$/M$Cn!#3S&mQCk!#3S&o!#C=5@v!#8u+eO1Q6Yp!%Gd>!$qB;!#8znQ@zp+02HOQSCp!~%HCfQ!$vG,!}F'q!}F<!$/'A!$zN1!#6K%jO2!$zV&CrQ7dQ@n!#o,$!t7&!#Ar4!#550s!$wf7!$/'1Cc!$/''Ct!$/'A!u%0!%0'0!#4L%O4SCu!ty$!%/V/@aQ!%,xA!#5b=3O4SCv!#5b'Q!%,r,!%,a%CwO4fzQCs!%,a6!$/u1@v!{$&xQCj!$/u0Cj!$/u?@e!#5b%y!#|p$CzO2SC{!#=^+|!#=^2Ci!$/u&C}Q!sE8!$/u%C~QC|!#63%C~!#O#'C~QC~O3eQC}!$/u%Ci!$/u6!y@$!$/u+!tE'!#>C&!uN%3SD0Q:p!u\'O6SD!$ZA$>QD0QC~!}k&D2!}k7f!}k,vO1Q@!|x$!%^p;!}p7!&-NKp!}pJQ@!t5$IOQSD3!z_E!y~/CyO2SD4O2!zr'D5!zr/!ye>!$/fA!tB8C{!t7-6!t76!#@=57Q2?O1SD7!~--D8!%6$7!$/f1Cs!$/f'D9!$/fA!u10!%Fn08I!%Fn&D:!u%$F!~-0IQ!%E'A!~->!s{$;O2SD<!~1+!%E$+!%Do%D=O4f{QD8!%Do6!#@j1D4!{F&>QC{!$0X0C{!#s8C<!+%j/!'~gCCSD?!~#4z!#Y+&D?Q;WQCy!$1L1Cz!sM&!$1L5@M!$1L,D@!#r%>=!+$cR!$2>;!1<V&D@O2SD!-Rs'O4fH!#[r$D@!#[rA!{<$!#[r+!uy'!#[r&C{!#R_$DBQ;`QC{!#[r<;QDB!tN'!$2>$DC!$2>%D!#[S&DC!$2>$D!#[O6@NO2SDF!#4N%D;O1SDGQ6Mp+!%xM=!%Hr:!#4VoQ@Up+02JOQSDH!}&E!|I%DA!%,L%O4SDI!}2/!{z>!$225!%P~$D=O4SDJf{!#>l5!#3d+SDKO2SDL!|{7SDM!$222D8!$22'DN!$22:<!xx&DA!xx&O!xT-!$22[!%_v1!#XX15kQ@=!$2#1!%`>%DP!vi$6!#4u/9Q!%^SA!#4u=5O4O2SD!,<o&Q!%^M,!%^<%DRO4O5f|!v#'8!#Yp$DSfx!#Yp'=!#Yp3DMO2SDT!#Yp$DT!$2I,DHQ!x8$!wn7!$2IKI!s81!'ul9!s%&!$2K-DU!s3/V!s3,!s$9SDW!#bk%DWO2O3SDXQ8cQ!$2S7!st$!$2S8!tD$!$2P+1`!$2P%!-t9%DYO4SDZ!{_&!v<$!$-,%!$2C:!ua'!$215D[O2SD\Q<Q!$1W1D]!%Wm7!#ba-DXO2SD^!#ba1DLO2QD^!|7$_!#ba/DX!#ba'D`!#ba8!uM$!y{%a!#ba-!sa$Da!sa$b!$1W8!%h3$DRO4SDcf|f0!%eV6!$1W2!$1O&DL!$1O+DYO!$1O+DL!$1O6DdQD]!$1O%DKQD[Q2@!$1O%DY!$1D%D[O2Q<_O9SDe!$1G'D<Q!#b#7@>O!/mz$!-9Y$!&=T<!%e=:!#7ooQ@Bp+02KOQSDf!y{$c!%iH;SDg!#Xp'!'wT$!uN%!#:;$D<!#:3~!#:3Wh!|D+!%`88SDiQ<!'y=~!'y=~!'y=>={Q7y!#7^$!'Ee'7\Q?!s:%SD!'D@/@O2!#8m2?!&ti%;UQ=!&?&$D!'xW<!'HH%SDlQ7fQ<{!%}t-K!t&6!'XF$SDmQ;;Q=y!t,%n!+3/C7^!%O%4:1O2SDoO2Q<!+O/-3?O2SD!,P-3?!'cx%DqQ>tQ=~O4!%Ox4!&#I'!37M'DrO2SDs!u?3!s{'!#<8DG!#5;$tO!%Q:8:!1eD&SDuO2Q<p!v^/GO2SDv!u?4!'Hv%DwQ7hQ!'H|$O4SD!0b%%O!&u#%!0'K%2O!#7{,1|!'f<$Dsp!'RE%3?!'V[%Do!'&g6Dtp!&XE>!~<3!'vICDy!%91-Du!'&`:Ap!'DY%!'v,,!'VE+9p+03Cp!'tP%!&tv%!'vF,i!%7q'fBQD!%Px/33!$5@,p!&6W$!s605!s626!%?7?fBQ:!-/a@3Gp!${}R!#5I$!&#S&]!'v@3DzO!%Ek1!s-&!'Fi~!'Fi/!s-&!'e{'!s-&!x}$<!'G%~!'G%@!#6Jv8Q:!%v;%=5!#3n$!#3a'DqQ;UQ<f!}5%{!#5y2<uQ7f!~02J!#3O'DwQ:SQ!++#%D|!#5WC!+2&/!#3F$!#ks@FO4O1SD}O2SD~O2!#7A03>O2SE!#KJ&DmQ?6Q<l!#5i?!3Lw'E!s'$2!#5i\FO4O2SE3!#5i9D}!#5i&E4O2Q=7O4Q!+2\'Dj!'I++O4SE5!#5K$N!#5K%J!#5K%N!#5K5E2p!#3['!#5K&~!#5K6E!&YN@!#@\2!&&C:!tR-SE6!#5N-E4!#5N:@p!#5I9:p!#5?&Bp!#5v&!sX$6!t9$!#5Q'h!%FD/NQE!#4|02!#541!#5dF!%Me@NQD}!#5W@Fp!#F9X!#5W&\!uX%!#5Z0E!#5&&!#5Z~!#5ZOQ!'tW~!'tW~!'tW0=VQ9!+<s$Q=U!#3;$!#3--;UQ<!#ro$E!&vB3=JQ7f!}f%!#5G'I!#5G+jQ9UQ!+%]%E9!#5GC!+,v/!#5GFEO4O1SE:O2SE;!#B&23=O2SE!#X^&DwQ?GQ=D!#5G??!#5G'!sb$>!#5G\E!#5G$?!#5G9E:!#5G'@O2Q<fO4Q!+/E'<i!'IK+O4SE!0nN%M!#5G%I!#3s%M!#5G2Q6vQE!#89$!uu$!#5H%E;!#5H7?p!#NyN!#5H:!3]<3!#5E%@!#5E:!tE$!#5@6!'d$+Ap!#5m&!&v]+M!#5E'g!#4:/MQE!1y:/31O!#5UT!#5E@MQE:!#5E@Ep!#R7X!#5E&[!uX%!#5E1B!#3m%!#5E~!#5EGp!%`4$!'s@~!'s@~Q<;Q8E!#56%p!#3&$!~u/;UQ<m!|x%!+::3=eQ7fQ!+MB/2H!~t+<iQ8LQ!+#|%ED!#56D\!#56Q!0cY$EEO2SEF!#AO&!#56'<O2SE!%r9&DjQ<9Q=`!#56?!0`F&SEHO2SEI!#56\D!#56$J!#56:!1cj&SEKO2!+>_$!+,W+{!'Ii+O4SEL!#56$L!#56%H!#3a%L!#567Ip!#3F-2H!#59$F!#597Jp!#}lN!#59:L!#599!'cg;>p!#549!'d$+!#T6$p!&wT/L!#59'f!#4-/LQE!'cg/!+I-7!#5IB!#59@LQE!1tm@3Dp!#`EX!#59&Z!uX%!#591M!#3i%!#59~!#59?p+024!#51~!#51@!#5$Z;>!#^\'>:!~t%!~g/;UQ=!|j&N!#5$3~Q7f!}G%!#\V'<{!#\E+SEO!#4v:D!'qLM!4-0$EPO2SEQ!#@p&!+\P'<i!#aA+!#4[;=!#4['RO2SES!#4[\C!#4[$T!#4[:P!#4['U!+I?&!+'[+p!'If+O4SE!',:%K!#4[%!0n@%2K!#4[7!tL$!~h+!%yf$Cf>QEQ!#4^7Tp!$>9N!#4^:K!#4^9U!#4^:=p!#4Y9!sD$5p!#_~/4p!&;'&K!#4^'e!#3S/KQER!#4--!+VvG!#4n2!#4^@KQE!,@p@3Cp!#mxX!#4^&Y!t5$!#4^2W!#4^~!#4^>p+020!#4V~!#4V7!#4MB!+e,-<}Q!+b<A!}W>B!}W%!,ot&Q=3!+7,%5Q!+a3%EY!}-%!+a3CQ6v!+a4/p!%}1&!'{[$!+a=9EXp!$Z;N!}1;!4;`3!+a%k!t+$!}#+d!{t0JQ<~Q!+`7/!s<&vQ!+_:'!sf%!{52Z!{5~!{58Q@N!{'~!{'0!zzC!+[g-=OQ!+YMA!zz>A!zz%!,&N&Q!+YJ&=UQ!+Xs%E\!zz%!+XsC!zz$Q!y30!%~@$!'uU$!+X}$Q=S!z{3[p!$lXN!z{;I!#9-8=SQ=SO3Q=ZO2SE]!yI~!yI0!'d$~!'d$H!+Q{-=jQ!+OnA!y8>@!y8%!'cw&Q!+Ok&=pQ!+OM%E!2O:%!+OMSp!-]x&!'mu$!+OV$Q=n!'`;2E^p!%IHN!y9;!+OQ;Q=nO3Q=sO2SE`!y9~!y9$p+01d!y3y!y&D!+HN,>4Q!+FAA!y&>?!y&%!+;O&Q!+F>&>:Q!+Ex%Eb!y&%!+ExXp!'fD'!+E~$Q>8!&8T%o!y,/ap!%OJM!+E|TQ>8O3Q>=O2SEc!y,{p+01`!x}p!xtC!+?]->GQ!+=rA!xt>>!xt%d!xt+!+=o+!+=^%Ee!xt%!+=^]p+02:!+=a$Q>K!xt&np+01j!xw,d!xrKp+!+=bVQ>KO3Q>OO2SEf!xwsp+01\!xog!xfD!+7C,>YQ!+5XA!xf>=!xf%g!xf+!+5U+!+5D%E!/'2$!+5DiQ>]!xf&mp!'W:+!xi&gp!$-+N!xi;!+5H;Q>]O3Q>aO2SEi!xikp+01X!xa^!xXD!+/',>kQ!+,@A!xX><!xX%j!xX+!+,=+!+,+%E!2:<%!+,+k!xX&lp!'PT1!x[$jp!#}0N!x[;!+,20>!'@Tg!#CuU!x4D!'~Y,>|Q!'|nA!x4>;!x4%l!x4'!'|k,!'|Z%Em!x4%!'|Zkp!&@L'p!'IX16QElp!#swN!x4;!'|b0!'xu\p+01P!x+L!w{C!'v/-?>Q!'tDA!w{>:!w{%n!w{+!'tA+!'t0%E!25m%!'t0pp!'B9:QEnp!#jdN!w~;!'t80!'pKTp!#p{$!'2Y`!'m]-?OQ?!#SF[9!wm%p!wm+!'ko+!'k^%Eq!wm%!'k^up!&eW5QEpp!#asQ1Q!wp9!'kf0!'gyLp!#Or$!''WW!'e[-?]Q!'d;A!w_>8!w_%r!w_+!'d8+!'d#%Es!w_%!'d#zp!&cV0QErp!#fOQ!&d-%!wb7!'d/0!'`BDp!#=:$!&|PN!']|-?kQ?!#?+[7!wQ%!$Ox'!'\Y,!'\H%Eu!'\H~!&S80QEtp!$YlQ!&Sh-!wQ5!'\P0!'Xc<p!z&%!&ufE!'VE-?zQ!'TZA!w@>6!w@%!/+X'!'TW,!'TF%Ew!'TF~!'TF'p+01RQEvp!$^%Q!/Qw3!wC3!'TN0!'Pa4f{!w8$!w/1Dg!uP,!'K4hDQp!$`NQ!1SP%p!&u@'OO!$bh$!uP'!'K90!'GI+fw!&ji+Di!u?-!'AtgD<p!$bbQ!/L@-p+01@OO!$b`<Ex!#Mu$!'Ak'wO1Q@ZO2SEyO2SEzQ!&gw$Ex!&gc$@RQEy!%/q%@N!&gw'!s\%fo!sI$SQ@YfA!&gw%VQ@!th$A!sA$TQ@Wfg!s1$Vp!'?\,f@f?O!&gL,SE{O4!s$I!$g'~!$g'bQDi!&gp$DGQ3f!$|'$E|O!3F<&DHQ!$pe088Q!$p/6E}!%',7!&fj-!&gy;B~g02n<QB|!0&p~!0&p~!0&p'!0l'Tg02oOQ10!0H|/1_O1O3SE~O2Q5=!0cR+!0=yDJQE~!sS&O7SF0!&O@'F0!0IgGgQ3mg0302Q4xO1SF1!0Tc+4!-hh$!&Nm$F1f1!s?%1!s?&!/rK1!#9S8!1nc%VO!/rb~!/rbX2SF2O6!&oN1BNQ!&+v/Q88QBiQ!&'G3F3!&pg=!sx%!&p`AAOQ!&g=05C!&p`un20!su%10211000!s'$p+02f!%1_$!&q14e!/lx$!%Nn$1TQ!/^U$6tQ!/^0;TO2SF4!/^0~!/^0UF4!/^0>!/]x1!/[V'!/W8'F4!&p}F4p!&p}~!&p}/F4!xy9!/VX$!x7$eSF5Q79!&u6/!/NY$!uDIG!uD~!uDF!&sC6!s+%!/IL&F4O2SF6Q7lO4SF!'j5$~O4SF8!/Bb57Q!/3H,F9O2SF:!&pb8!/BD%!%'H%F4!/B?'F;!&snA!s+%8JQF6!/17$F<Q!/17%fsQF:!&sRO7QQ!u?$!tu7!%1cB!%1B1I!s24!&:H4!sD%c!%/6/F!-e,,SF!-e#3!s$3SF!-e7&F!-e7$F@!%1h/!&ka-F!-e50!%2'-F=!%1h0!&;`317Q!65t-!tI%A!%26%F!/[s$FBO4SFC!yU&!vg$!&9='8lO1SFDQ8rQ8!5Mr1SFE!/8gCF@O2SFF!%1`1F:O2QFF!y>$G!%1`/F!-dy+FH!%1`8!tw$O!{5$I!%1`-!sa$FI!sa$J!-$P>8z!z2,K!z2'SFL!&xDIFD!%1X%F:!%1q+FBO3O3SFM!sB,90O3SFN!&xk1FEQ92QFDQF9Q8qQ8n!%1t%FBQ94Q93O9O4Q9<Q!/4{'9?QFL!/2{:!%fF4!uH%!/0&%!//c99J!%e0A!s+%9SQF6Q9XO4SFO!s|$dO4SFP!/#]D!/#O+:7Q!-r:'!-p/'!st%!-oR>!%Z_::B!ta'!sh-!-lC9:H!%YWG:QQF6Q:VO4SFQQ!-[q@!uY-!-ci+:qQ!-`L'!-]L1:w!t&'!t#B!%RH;:~!sh6!-YX9;3!%Q8G;:QF6!-Ai$FRQ!-Dz@!ug-!-Rk+;dQ!-IJ'!-FJ1;j!t&'!t#B!%Gi5!sh&q!tl,S!sk'SFT!-9V9O7SFUQ;z!&RJ<!-AK9!%G0K<8QF6!&QJ'!-</'!-;yAFUO2SFV!%E-$FV!-;t0!uD<Q<LQ!-93'!sL$!-839<VQ<WQ!-6g@<Z!u/'SFW!u2'SFX!&JaC!-5T$<`O4Q!-4t-!t^%!'B`8FYQ<!%:X~!%:X~!%:X+<k!vP$rO4SFZQ24Q!-+CF=;O3Q!-#&~!-#&R!s-$!%/h/!,~v~!,~v~Q1>Q=CQF6Q=GO4SF[!wZ$!,xcE=YO3Q!,sA~!,sAYF4!wP~!wPT!wGJ_!wG$cO4SF\!wG$!,mLKF4!,mL~!,mLL!,i]~!,i]~!,i]~!,i]F=x!xi$|O4SF]Q24Q!,c^LF4!,c^~!,c^O!,_o~!,_o~!,_o~!,_o5>AQF6Q>BO4SF^!x[$!,['KF4!,['~!,['R!,W<~!,W<~!,W<~>Q>S!xM$TO4SF_!xM$!,RPKF4!,RP~!,RPU!,Na~!,Na~!,Nam>e!x=$fO4SF`!x=$!,IuKF4!,Iu~!,IuV!,F0~!,F0~!,F0\>v!x,$wO4SFaQ24Q!,ADIF4!,AD~!,ADW!,=W~!,=W~!,=WM?8QF6Q?9O4SFb!wt$!,8kHF4!,8k~!,8kZ!,4~~!,4~~!,4~<?I!wf$JO4SFc!wf$!,0:HF4!,0:~!,0:]!,+M~!,+M~!,+M'?X!wX$YO4SFd!wX$!,$THF4!,$T~!,$T`!+|g~!+|gv?f!wJ$gO4SFe!wJ$!+xnEF4!+xn~!+xnc!+u%~!+u%e?t!w9$uO4SFfQ24Q!+peFF4!+pe~!+pef!+lx~!+lxT@5QF6Q@6O4SFg!w'$!+i-EF4!+i-~!+i-i!+e>~!+e>C@E!vu$FO4SFh!vu$!+aLEF4!+aL~!+aLl!+]D~!+]D2@]!vg$!&JT%!+Y/FF4!+Y/~!+Y/o!+U?z@m!vS$nO4SFi!vV$!+QMEF4!+QM~!+QMr!+M]i@|!vH$}O4SFjQ24Q!+IkFF4!+Ik~!+Ikr!+E{LFX!+E{BF4!+E{~!+E{r!+B08FY!uC,!+B0~!+B0lFkO3Q!+>}'FkO2Q!+=j~!+=j~!+=j8FY!+=j4FTfvQ!+=M?!$KdG!+=F$!$<4,5C!$<+6!+=Fb!+=13F5Q!+<O1!+:\$!$F?H!+:\~!+:\1!$F?I!$E{$APO4SFl!$Cb9O7Q!$E?C!$E-$!+9Z%!$E-QAOQ!tJ<QF@Q!$Ak+l!$Ak-ASO1SFm!$Ak8n!u=9GQFHQ!$@G:!$=l$ARO4SFo!$@6JmQFMQ!$?g4nQ92!sC$!$?g=A^Q!+6Q'A`QFo!+4G:AdQ!+2-1!ty&!+1Q$!+0z9AkQAlQ!+/V7FP!+/VD!+/H+AwQ!'}u'!'{k'!$?E$!'{'VA|Q!$?E,!sh'!'z=8!'y{C!$?4$!'y3H!'x}+B:Q!'uz'!'sp1B>Q!$>J,!'s>VB?!sh6!'rH9!'r-C!$>{$!'q;H!'q,+BKQ!'mN'!'kA1BOQ!$>{,!'jrP!$>j$BEO4SFp!'ew9O7SFqQ!'j6>!'j$bBWQ!$>j,!'hK'!'h=AFqO2SFr!$>j%r!'h=0!uD<QB`Q!'eT'!sL%!'c`8BpQBqQ!'b<:!$>Y$BZO4SFs!$>YC!'aN$BwO4QCDQ!'Cp'CFQFs!'Au:CIQ!'?u1!tB%!'?:%!'>s9FtQCPQCQQ!'=O8!'=AW!#H>$!'<Q'!'<CAFtO2SFu!w]&u!'<C9!':H-!t-&!'9eGC]Q!'7e4!sg&!'6wO!sZ&!'6J$!'5{9!'5aC!#Nr$!'4QH!'4C+CnQ!',L'!''Q'!sq&!'&|UCr!#PR&!sh/!'&68!'%tICu!#Tz-!'$HH!'$:+D1Q!&}7'!&{<1D5!t#J!#72;D6!sh6!&yl9!&yRID:!#[I&Q!&o#@!ud-!&wm+DDQ!&rP'!&pO1DI!t#J!#7@6h!sZ'SFv!&jn9O7SFwQ!&oD>!&o6bDP!#bS&Q!&f&%O5f|Q!&m4AFwO2SFx!~a&x!&m40!uD<QDXQ!&jD'!sL%!&iI8D_QD`Q!&g}:!#dK$DRO4SFy!&g}C!&g?$!&fo9!&dz$Fy!&dz<Fz!&dz1!&c4$!u4$!%#R9F!%+%$!$OZ~!$OZ~!$OZ%DkQF6Q!&a#&!&]JFDyO3Q!&XA~!&XA~!&XA~!&XAhD{!wW$!&W#%!&SVFE6O3Q!&N>~!&N>Y!$OT~!$OTzE8QF6Q!&L|&!&ISLF4!&IS~!&ISE!&Eg~!&Eg~!&Eg~!&EgFEC!x_$!&DM%!&@|LF4!&@|~!&@|H!&=8~!&=8~!&=8~!&=85EN!xQ$!&<$%!&8rLF4!&8r~!&8rK!&5-~!&5-~!&5-z!$hi$!&3yLF4!&3y~!&3yN!&21~!&21~!&21g!$i4$!&0|LF4!&0|~!&0|O!&0f~!&0f~!&0fV!$iZ$!&/YL!$iZ1p!&/Y~!&/YB!&/C~!&/C~!&/CG!$hP$!&-6L!$hP6p!&-6~!&-6@!&,x~!&,x~!&,x6!$gF$!&+kL!$gF;p!&+k~!&+k>!&+U~!&+U~1>Q!$f<$!&'HL!$f<F!&'H~!&'H7!&'2~!&'2p!$e4$!&%}L!$e4I!w5&!&%}~!&%}~!&%}m!$d-$!&$pI!$d-Lp!&$p~!&$p~!&$pb!$c$$!&#cI!$c$Qp!&#c~!&#c~!&#cO!$az$!%~VI!$azVp!%~V~!%~V~!%~V<!$`t$!%}II!$`t[p!%}I~!%}I~!%}I%!$_n$!%|<F!$_n`p!%|<~!%|<r!$^h$!%{/F!$^hep!%{/~!%{/SFz!uP,!%{/~!%{/~!u?%{!u?-!%{/~!%{/jF|O3Q!%zm'F|O2Q!%yZ~!%yZ~!%yZ1F{!%yZ'!%yR3Fvf{Q!%y5`Q!%qp;FpfvQ!%qSj!$G6,88!$Lmu!%qSK!sO9i2o3Kpm!t8$oi2p3Khd!s3$pi2q2K!%vj$qi2r2H!+=\$ri2s3Hb!3=$$si2t3RD!s3%!3u~$ti2u2S!3`o$ui2v2H!+>B$vi2w2R!%y>$w!s+-ui2x3_H!0N[$xi2y3_H!1Z:$y!2Ef$!u--12!vW&!uL%i2z2_!3,o$z!sRE{4Hac!2Sm${!sT+1!sT3i2|1!%xy$|!}6$f0O6i2}3Ea!u[%}i2~3Hpm!sn$~i303HhdpB0130!tQC!s+$}!sL?212|i312Hr!sx$1!uQJ322FR!sX$2!sR'1!sR<32HI!sR$3!u{=!sR'43H!8o{$34!sSCp+01E!z/-!tV'1!v&>2!s{7!+,'$!sL-3!sLH4!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!sLH;!sLH<!sLH=!sLH>!sLH0!sLH?!sLH@!sLHA!sLH1!sLHdi352HBpB0135i363He!}[%6i373HA!}b$37i383HA!s_$38i395Hself!s5$9i3:3H!2T$$3:i3;4H!2a,%3;!t1$Bi3<1P!s7$<i3=2Pm!s2$=i3>4pad!t0%>i3?4pad!t1%?i3@3rst!s3$@i3A4pa!s4&Ai3B3eo!tJ%Bi3C3how!s3$Ci3D4skip!s4$Di3E5star!s]%Ei3F4out!sC%Fi3G3in!s3%Gi3H3nx!sN%Hi3I3Bu!#5Q$Ii3J3s1!tp%Ji3K3s1!to%Ki3L2s9!s2$Li3M2s8!s2$Mi3N2s7!s2$Ni3O2s6!s2$Oi3P2s5!s2$Pi3Q2s4!s2$Qi3R2s3!s2$Ri3S3s2o!s3$Si3T3s!19q$3Ti3U3s0!s3%Ui3V3ra!s3%Vi3W2!v8&Wi3X2Σ!s2$Xi3Y3Σ!t{%YpB012mi3Z1!wA%Zi3[1s!s1$[i3\1!wt%\i3]2l!s~%]i3^2!vK&^i3_2g!s2%_i3`2s!s2%`i3a1O!s1$ai3b2O!t<%bi3c2rv!s2$!#:5$e!s+$ci3d2g!y=%do").
Qed.

(** From gz_comp's entry (handle [g1] at [A], the result so far [rv1] in s2; the budget so far leaves gz_comp's
    credit and live chunks and gz_error's) to gzclose_w's post: gz_comp(state, Z_FINISH) by [gz_comp_stmtA] (the
    pending input is the state's own, so no caller buffer), the handle's err if it failed, then the buffers and the
    tail ([gw_restA]). *)
Lemma gw_compA : forall (g1 : G) (A rac : Z) (f : option G) (file rv1 CT : Z) (Σ0 Σ1 : rts RT) (st1 : St)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z),
  rac = 0x9b540 \/ rac = 0x9b584 -> addr (g_self g1) = A -> A mod 8 = 0 ->
  g_mode g1 = GZ_WRITE -> fresh_ok g1 -> msg_ok g1 -> out_ok g1 -> src_ok g1 -> room_ok g1 -> in_int rv1 ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g1) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ1 = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ1 (WalkB.pin PMc mo0)
    (gw_atX rac 0x9a984 (fun a0 a1 _ => a0 = wz A /\ a1 = wz 4) (wz 2147450880) (gzw rv1) A (owned f) (owned (Some g1))
       sp gp tp lo c s m Σ0 Σ1 st1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 - CT + cr_of FGz_error + cr_compa C KC phi PHI0 (cr_of FGz_init) g1 <= rt_credit RT Σ1
        /\ (length (rt_live RT Σ1) + lv_of FGz_comp + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
       [] (fun m1 => gzf st1 m1 A (Some g1))) cf ->
  implMA bsegs node nstep obsF (gbind gops (gz_comp gops gfuel g1 Z_FINISH) (gw_comp_k rv1)) st1
    (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree HDEND Hcomp Hphi HKC HC Hcr_e Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_d Hstk_e Hstk_c Hcpc_d Hcpc_c Hcpc_f Hpc_e Hpc_c cfk_of cstack_of cpc_of pc_of gunr_munr gbind_mbind gret_mret.
  intros g1 A rac f file rv1 CT Σ0 Σ1 st1 PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo Hrac
         EA HA8 Hmw1 Hfresh1 Hmsg1 Hout1 Hsrc1 Hroom1 Hrv1 Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk Hcr Hlvr Hms Hfd
         HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  assert (Erac : ret_pc (wz rac) = wz rac) by (destruct Hrac as [-> | ->]; apply bv_eq; vm_compute; reflexivity).
  destruct (asta_eq RT Σ1 _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & [-> ->]
                   & Hfc & HI & [Bcr Blen] & FR & _ & Hf1).
  pose proof HI as (_ & Hfr1 & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _ & Hec1).
  pose proof (af_sp0_range RT AF Σ1 m1 HART1) as Hsp0r.
  assert (HXf3 : forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp ->
                   outside ERRNO_IV (bv_unsigned x)).
  { intros x Hx. unfold ERRNO_IV, TP_A. cbn [outside]. split; [|exact I]. unfold SEGTOP_A in Hsp0r. lia. }
  pose proof Hf1 as Hf1c. destruct Hf1c as [[_ Hrel1] Hok1]. destruct (Hok1 g1 eq_refl) as [Hgok1 _].
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  assert (Hain1 : s_ain (g_strm g1) < 2 ^ 31).
  { destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [E0|N0]; [lia|].
    destruct (Z.eq_dec (g_size g1) 0) as [Es|Ns]; [destruct (proj1 Hfresh1 Es) as [Ea _]; lia|].
    destruct (Hsrc1 N0) as [off Eoff].
    destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                       & pad01 & pad11 & p11 & p21 & _ & _ & _ & Hmem1 & _).
    destruct Hmem1 as (_ & _ & Hus & _). specialize (Hus N0). rewrite Eoff in Hus.
    specialize (Hroom1 Ns N0). unfold in_off in Hroom1. rewrite Eoff in Hroom1. lia. }
  assert (Hcn : cr_compaN C KC phi PHI0 (cr_of FGz_init) g1 <= cr_compa C KC phi PHI0 (cr_of FGz_init) g1).
  { unfold cr_compaN, cr_compa. pose proof (cr_compN_le C KC phi HC HKC g1).
    assert (0 <= g_skip g1) by (unfold gz_ok in Hgok1; repeat match goal with H : _ /\ _ |- _ => destruct H end; lia).
    lia. }
  (* gz_comp(state, Z_FINISH) *)
  pose proof (Hcomp g1 A Z_FINISH 0) as HCo. rewrite Hpc_c in HCo.
  rewrite (gbind_mbind _ _ (gz_comp gops gfuel g1 Z_FINISH)).
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HAe.
  { apply HCo; [unfold Z_FINISH, Z_BLOCK; lia | exact Hmw1 | exact Hfresh1 | exact Hmsg1 | exact Hout1 | exact Hain1]. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI Htp). }
  { split; [split; [exact Hf1| reflexivity]|]. split; [rewrite gzw_wz; reflexivity|].
    split; [exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr1 Hwr0)|].
    split.
    - intros bs off ua Eu Ha. destruct (Hsrc1 Ha) as [off' Eo]. rewrite Eo in Eu. discriminate.
    - split; [| exact Hec1]. intros bs off Eu Ha. destruct (Hsrc1 Ha) as [off' Eo]. rewrite Eo in Eu. discriminate. }
  { (* the pending input is in the state's own buffer: no caller buffer *)
    cbv beta. destruct (s_src (g_strm g1)) as [off|bs off] eqn:Es; [constructor|].
    constructor; [| constructor]. intros Hn. exfalso.
    destruct (Hsrc1 ltac:(lia)) as [off' Eo]. rewrite Eo in Es. discriminate. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ1 Hvs) as Ec. lia. }
  { rewrite Efr1. lia. }
  { lia. }
  { lia. }
  intros [g2 r2] st2 cf2 (Σ2 & HT2 & Hfr2 & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  cbv beta in Hcr2. cbn [fst] in Hcr2.
  unfold gw_comp_k. cbv beta iota.
  destruct (asta_eq RT Σ2 _ _ cf2 HT2) as (ms & [Hpost Haft] & HAe2).
  unshelve epose proof (gw_after rac _ _ _ _ _ (fun r : G * Z => owned (Some (fst r))) ERRNO_IV [] sp gp tp lo c s st1 st2 m m1 Σ0 Σ1
                Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ (g2, r2) ms Erac Hlo32 HI FR Hfr2 Hsp02 Hlk2
                (fun _ H => H) HXf3 (fun _ _ _ HR => _) Hpost Haft) as Hat2.
  { cbv beta in HR. repeat match goal with H : _ /\ _ |- _ => destruct H end. assumption. }
  apply gw_atR_pin in Hat2. destruct Hat2 as (m2 & b0 & HR2 & Hat2).
  cbv beta in HR2. cbn [fst snd] in HR2.
  destruct HR2 as (((Eb0 & Hgzf2) & Hfresh2 & Hmsg2 & Hout2) & Hwb2 & Hused2 & Hr02 & Hsz2 & Hxp2 & Hs0r2 & Hdir2
                   & Hs02).
  pose proof Hgzf2 as Hgzf2c. destruct Hgzf2c as [[Hfile2 Hrel2] Hok2]. cbn in Hfile2.
  destruct (Hok2 g2 eq_refl) as [Hgok2 [Hnz2 Hhi2]]. unfold GZ_STATE_SIZE in Hhi2.
  destruct Hrel2 as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead2 & Hzs2 & Hfields2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
  pose proof Hmem2 as (_ & _ & _ & Hpm2 & _).
  pose proof Hgok2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpc8 &
                       _).
  assert (Hcs2 : GzContracts.cstr bsegs m2 (addr (fst (g_path g2))) (snd (g_path g2))) by exact (conj (proj1 Hpm2) Hpc8).
  pose proof Hgok2 as Hgo2. gz_ok_parts Hgo2.
  destruct Hwb2 as (Emd2 & Efd2 & _).
  assert (Hb2 : 0 <= cr_back C KC phi g2) by exact (gz_Phi_nonneg C KC phi HC HKC Hphi g2 ltac:(lia) ltac:(lia)).
  rewrite Hfile2 in Hhead2, Hzs2, Hz2, Hat2.
  (* to the test on size *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) (eq ms)
           (gw_atP 0x9b5b8 (eq (wz (addr (g_self g2) + 40))) (wz 2147450880) (gzw (if r2 =? -1 then g_err g2 else rv1))
              (addr (g_self g2)) (owned f) (owned (Some g2)) sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8
              s9 s10 s11
              (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ2
               /\ (length (rt_live RT Σ2) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (head_cells addr g2 nxt inp outp start skip how eof past rst pad0 pad1)
              (fun m3 => GzContracts.cstr bsegs m3 (addr (fst (g_path g2))) (snd (g_path g2))
                         /\ rw_cells bsegs m3 (addr (g_self g2) + GZ_OFF_STRM)
                              (zs_head ni (s_ain (g_strm g2)) ti no ao to p1 p2)
                         /\ gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m3 (addr (g_self g2) + GZ_OFF_STRM) g2 ti
                              to))
           cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HAe2)).
  { intros ms' <-.
    apply (gwA_cR g2 rac r2 rv1 (owned f) (owned (Some g2)) sp gp tp lo c s m m1 Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7
             s8 s9 s10 s11 _ nxt inp outp start skip how eof past rst pad0 pad1 _ (fun m' a' => m' = m2 /\ a' = b0) ms
             Hrac Hr02 ltac:(left; reflexivity) ltac:(lia) ltac:(lia) ltac:(unfold in_int; lia)).
    - split.
      + assert (Hbn : 0 <= cr_backN C KC phi g2).
        { assert (Hph : 0 <= gz_phi phi g2) by (apply gz_phi_nonneg; exact Hphi).
          assert (Hid : 0 <= gz_ind g2 <= 1) by (apply gz_ind_range).
          assert (Hs2 : 0 <= s_ain (g_strm g2)) by lia.
          unfold cr_backN, gz_PhiN.
          assert (0 <= C * (s_ain (g_strm g2) + gz_phi phi g2)) by (apply Z.mul_nonneg_nonneg; lia).
          assert (0 <= KC * gz_ind g2) by (apply Z.mul_nonneg_nonneg; lia).
          lia. }
        lia.
      + lia.
    - intros m' a' [-> ->]. split; [exact Eb0|]. split; [exact Hhead2|].
      split; [exact Hcs2|]. split; [exact Hzs2| exact Hz2].
    - exact Hat2. }
  intros ms3 c3 Hat3 HT3.
  apply (gw_restA g2 f file (if r2 =? -1 then g_err g2 else rv1) CT Σ0 Σ2 st2 (fun _ => True) (cfg_model cf2) c3 ra sp
           gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp start skip ni no ti to how eof past rst ao
           pad0 pad1 p1 p2 ltac:(lia) ltac:(lia) Hgok2 ltac:(rewrite Emd2; exact Hmw1) Hmsg2 Hfresh2
           ltac:(destruct (r2 =? -1); unfold in_int; lia) Hfields2 Hdisj2 Hrng2 ltac:(rewrite <- Hfile2; exact HA8)
           Henv0 Htp ltac:(rewrite Efd2; exact Hwr0) Hlo Hsp Hcall Hceil (eq_trans Hvs2 Hvs) Hfk Hcr Hlvr
           mat_stable_true fdfs_only_true).
  eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
Qed.

(** From gz_zero's entry (the seek cleared, the frame pushed) to gzclose_w's post: gz_zero(state, skip) by
    [gz_zero_stmtA], then gz_comp from either of its returns ([gw_compA]).  Clearing the seek moves its zeros from
    the potential to gz_zero's bytes, so gz_zero costs gzflush's share of the credit (as in gzflush). *)
Lemma gw_zeroA : forall (g : G) (f : option G) (file CT : Z) (Σ0 : rts RT) (PMc : Model -> Prop) (mo0 : Model)
    (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z),
  f = Some g -> api_ok f -> gz_room f 0 -> g_mode g = GZ_WRITE -> g_seek g <> 0 -> gz_ok g ->
  addr (g_self g) mod 8 = 0 ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat ->
  CT = cr_flusho C KC phi PHI0 (cr_of FGz_init) f + cr_of FGz_error -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ0 (WalkB.pin PMc mo0)
    (gw_atX 0x9b528 0x99320 (fun a0 _ _ => a0 = wz (addr (g_self g))) (wz 2147450880) s2
       (addr (g_self g)) (owned f) (owned (Some g)) sp gp tp lo c s m Σ0 Σ0 s ra s0 s1 s2 s3 s4 s5 s6 s7
       s8 s9 s10 s11 True [] (fun m1 => gzf s m1 (addr (g_self g)) (Some g))) cf ->
  implMA bsegs node nstep obsF
    (gbind gops (gz_zero gops gfuel g)
       (fun x => match x with
                 | (g1, r1) => gbind gops (gz_comp gops gfuel g1 Z_FINISH)
                                 (gw_comp_k (if r1 =? -1 then g_err g1 else Z_OK))
                 end))
    s (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree HDEND Hcomp Hzero HPHI0 Hphi HKC HC Hcr_e Hcri Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_d Hstk_e Hstk_c Hstk_z Hcpc_d Hcpc_c Hcpc_f Hpc_e Hpc_c Hpc_z cfk_of cstack_of cpc_of pc_of gunr_munr gbind_mbind gret_mret.
  intros g f file CT Σ0 PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo -> Hapi Hroom Hmw Hsk0
         Hgok HA8 Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hfk ECT Hcr Hlvr Hms Hfd HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa Hmw) as (Hfresh & Hroom0 & _ & Hmsg & Hout & _).
  assert (Hrm : x_pos (g_x g) + g_skip g <= POS_MAX).
  { pose proof (Hroom g eq_refl) as Hr. replace (g_seek g =? 0) with false in Hr
      by (symmetry; apply Z.eqb_neq; exact Hsk0). cbv iota in Hr. lia. }
  pose proof (gw_skipne g Hgok Hsk0) as Hskn.
  pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g Hcri) as Hal0.
  assert (Hskc : gz_skp g = g_skip g).
  { unfold gz_skp. replace (g_seek g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsk0). reflexivity. }
  assert (Hzc : cr_zeroa C KC phi PHI0 (cr_of FGz_init) g <= cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g)).
  { erewrite cr_flusho_write by (first [assumption | congruence]). unfold cr_flusha.
    rewrite cr_zeroa_counted by exact Hskc. pose proof HKC. lia. }
  assert (Hzc2 : cr_zeroa C KC phi PHI0 (cr_of FGz_init) g + cr_alloc C PHI0 (cr_of FGz_init) g + KC
                 <= cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g)).
  { erewrite cr_flusho_write by (first [assumption | congruence]). unfold cr_flusha.
    rewrite cr_zeroa_counted by exact Hskc. pose proof HKC. lia. }
  destruct (asta_eq RT Σ0 _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & ->
                   & Hfc & HI & _ & FR & _ & Hgzf1).
  pose proof HI as (_ & Hfr1 & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _ & Hec1).
  (* gz_zero(state, skip) *)
  pose proof (Hzero g (addr (g_self g))) as HZ. rewrite Hpc_z in HZ.
  rewrite (gbind_mbind _ _ (gz_zero gops gfuel g)).
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HAe.
  { apply HZ; [lia | exact Hmw | exact Hrm | exact Hfresh | exact Hmsg | exact Hout | exact Hsrc | exact Hroom0]. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI Htp). }
  { split; [split; [exact Hgzf1| reflexivity]|].
    split; [exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr1 Hwr0) | exact Hec1]. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. lia. }
  { lia. }
  { lia. }
  { lia. }
  intros [g1 r1] st2 cf2 (Σ2 & HT2 & Hfr2 & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  cbv beta in Hcr2. cbn [fst] in Hcr2.
  cbv beta iota.
  destruct (asta_eq RT Σ2 _ _ cf2 HT2) as (ms & [Hpost Haft] & HAe2).
  unshelve epose proof (gw_after 0x9b528 _ _ _ _ _ (fun r : G * Z => owned (Some (fst r))) ERRNO_IV [] sp gp tp lo c s s st2 m m1 Σ0 Σ0
                Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ (g1, r1) ms
                ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI FR Hfr2 Hsp02 Hlk2
                (fun _ o => o) (fun b a => ltac:(pose proof (af_sp0_range RT AF _ _ HART1) as Hsp0r; unfold SEGTOP_A in Hsp0r; unfold ERRNO_IV, TP_A; cbn [outside]; split; [lia | exact I])) _ Hpost Haft) as Hat2.
  { intros m2 a0 Hf HR. cbv beta in HR. repeat match goal with H : _ /\ _ |- _ => destruct H end. assumption. }
  pose proof Hat2 as (m2 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & _ & _ &
                      _ & _ & _ & HR2).
  cbv beta in HR2. cbn [fst snd] in HR2.
  destruct HR2 as (((Eb0 & Hgzf2) & Hfresh1 & Hmsg1 & Hout1) & Hwb1 & Hused1 & Hr01 & Hdir1 & Hxp1 & Hxp1' & Hsz1 & _ &
                   _ & Hs01).
  pose proof Hgzf2 as Hgzf2c. destruct Hgzf2c as [[Hfile1 _] Hok1]. cbn in Hfile1.
  destruct (Hok1 g1 eq_refl) as [Hgok1 [Hnz1 Hhi1]]. unfold GZ_STATE_SIZE in Hhi1.
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  destruct Hwb1 as (Emd1 & Efd1 & (Hsr1 & _)).
  destruct (Hsr1 Hsrc Hroom0) as [Hsrc1 Hroom1].
  (* gz_comp's gz_init part is no more than the entry handle's *)
  assert (Hal1 : cr_alloc C PHI0 (cr_of FGz_init) g1 <= cr_alloc C PHI0 (cr_of FGz_init) g).
  { apply (cr_alloc_le C PHI0 HC HPHI0 (cr_of FGz_init) g g1 Hcri). exact Hsz1. }
  assert (Hcc : cr_compa C KC phi PHI0 (cr_of FGz_init) g1
                <= cr_alloc C PHI0 (cr_of FGz_init) g + cr_back C KC phi g1 + KC).
  { unfold cr_compa. pose proof (cr_comp_le C KC phi HKC g1). lia. }
  assert (Bud1 : rt_credit RT Σ0 - CT + cr_of FGz_error + cr_compa C KC phi PHI0 (cr_of FGz_init) g1 <= rt_credit RT Σ2
                 /\ (length (rt_live RT Σ2) + lv_of FGz_comp + lv_of FGz_error
                     <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat) by (split; lia).
  destruct Hr01 as [Er | Er]; subst r1.
  - (* gz_zero done: s2 := 0, gz_comp from 0x8b01c *)
    change (if 0 =? -1 then g_err g1 else Z_OK) with Z_OK.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) (eq ms)
             (gw_atX 0x9b540 0x9a984 (fun a0 a1 _ => a0 = wz (addr (g_self g)) /\ a1 = wz 4) (wz 2147450880)
                (gzw Z_OK) (addr (g_self g)) (owned (Some g)) (owned (Some g1)) sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2
                s3 s4 s5 s6 s7 s8 s9 s10 s11
                (rt_credit RT Σ0 - CT + cr_of FGz_error + cr_compa C KC phi PHI0 (cr_of FGz_init) g1 <= rt_credit RT Σ2
                 /\ (length (rt_live RT Σ2) + lv_of FGz_comp + lv_of FGz_error
                     <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
                [] (fun m3 => gzf st2 m3 (addr (g_self g)) (Some g1)))
             cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HAe2)).
    { intros ms' <-.
      eapply (gwA_zR0 (addr (g_self g)) (owned (Some g)) (owned (Some g1)) sp gp tp lo c s m m1 Σ0 Σ2 st2 ra s0 s1 s2
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ ms ltac:(lia)).
      3: exact Hat2.
      - exact Bud1.
      - intros m' a' Hr'. destruct Hr' as (((E' & Hg') & _) & _). exact (conj E' Hg'). }
    intros ms3 c3 Hat3 HT3.
    apply (gw_compA g1 (addr (g_self g)) 0x9b540 (Some g) file Z_OK CT Σ0 Σ2 st2 (fun _ => True) (cfg_model cf2) c3 ra
             sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ltac:(left; reflexivity) (eq_sym Hfile1) HA8
             ltac:(rewrite Emd1; exact Hmw) Hfresh1 Hmsg1 Hout1 Hsrc1 Hroom1 ltac:(unfold in_int, Z_OK; lia) Henv0 Htp
             ltac:(rewrite Efd1; exact Hwr0) Hlo Hsp Hcall Hceil Hvs2 Hfk Hcr Hlvr mat_stable_true fdfs_only_true).
    eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
  - (* gz_zero failed: s2 := err, gz_comp from 0x8b060 *)
    change (if -1 =? -1 then g_err g1 else Z_OK) with (g_err g1).
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) (eq ms)
             (gw_atX 0x9b584 0x9a984 (fun a0 a1 _ => a0 = wz (addr (g_self g)) /\ a1 = wz 4) (wz 2147450880)
                (gzw (g_err g1)) (addr (g_self g)) (owned (Some g)) (owned (Some g1)) sp gp tp lo c s m Σ0 Σ2 st2 ra s0
                s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                (rt_credit RT Σ0 - CT + cr_of FGz_error + cr_compa C KC phi PHI0 (cr_of FGz_init) g1 <= rt_credit RT Σ2
                 /\ (length (rt_live RT Σ2) + lv_of FGz_comp + lv_of FGz_error
                     <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
                [] (fun m3 => gzf st2 m3 (addr (g_self g)) (Some g1)))
             cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HAe2)).
    { intros ms' <-.
      eapply (gwA_zR1 g1 (addr (g_self g)) (owned (Some g)) (owned (Some g1)) sp gp tp lo c s m m1 Σ0 Σ2 st2 ra s0 s1
                s2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ ms ltac:(left; reflexivity)).
      3: exact Hat2.
      - exact Bud1.
      - intros m' a' Hr'. destruct Hr' as (((E' & Hg') & _) & _). exact (conj E' Hg'). }
    intros ms3 c3 Hat3 HT3.
    apply (gw_compA g1 (addr (g_self g)) 0x9b584 (Some g) file (g_err g1) CT Σ0 Σ2 st2 (fun _ => True) (cfg_model cf2)
             c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ltac:(right; reflexivity) (eq_sym Hfile1) HA8
             ltac:(rewrite Emd1; exact Hmw) Hfresh1 Hmsg1 Hout1 Hsrc1 Hroom1 ltac:(unfold in_int; lia) Henv0 Htp
             ltac:(rewrite Efd1; exact Hwr0) Hlo Hsp Hcall Hceil Hvs2 Hfk Hcr Hlvr mat_stable_true fdfs_only_true).
    eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
Qed.

Theorem gzclose_w_okA : gzclose_w_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                          iblocks env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree HDEND Hcomp Hzero HPHI0 Hphi HKC HC Hcr_e Hcri Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Halign Hzri Hzrd Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_d Hstk_e Hstk_c Hstk_z Hcpc_d Hcpc_c Hcpc_f Hpc_e Hpc_c Hpc_z Hpc cfk_of cstack_of cpc_of gunr_munr gbind_mbind gret_mret.
  unfold gzclose_w_stmtAr, call_contract_Ar. intros f file Hroom Hmode Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv (Hat & Hwok & Hec) _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  destruct f as [g|].
  2: { (* NULL: Z_STREAM_ERROR *)
       change (gzclose_w gops gfuel None) with (gret gops ((None : option G), Z_STREAM_ERROR)).
       rewrite gret_mret.
       apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf) _
                (gw_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (None, Z_STREAM_ERROR) s) cf
                Hms HAp).
       - intros ms <-. exact (gwA_wexit file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Henv Hat Hec Hlo Hfc HART Hcall).
       - intros c' H. destruct (asta_unpin RT Σ PMc _ _ c' H) as [HA' _].
         exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')|].
         split; [reflexivity|]. split; [cbv beta; cbn [fst cr_backo cr_flusho]; lia|].
         split; [reflexivity|]. split; [reflexivity|]. split; [lia| exact (live_keep_refl _ _ _)]. }
  pose proof (Hmode g eq_refl) as Hmw.
  destruct Hat as [Hf Ha0]. pose proof Hf as [[Hfile _] Hok]. cbn in Hfile. subst file a0.
  destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi. clear Hok.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as Hal. cbn [GzContracts.owned gz_allocs fp_of map fst snd] in Hal.
  apply Forall_cons_iff in Hal. destruct Hal as [HA8 _].
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa Hmw) as (Hfresh & Hroom0 & _ & Hmsg & Hout & _).
  pose proof (Hwok g eq_refl Hmw) as Hwr0.
  unfold gzclose_w.
  replace (negb (g_mode g =? GZ_WRITE)) with false by (rewrite Hmw; reflexivity). cbv iota.
  unfold gz_seek_pending.
  destruct (Z.eq_dec (g_seek g) 0) as [Hsk0|Hsk0].
  - (* no seek pending: gz_comp(state, Z_FINISH) *)
    replace (negb (g_skip g =? 0)) with false by (rewrite (gw_skip0 g Hgok Hsk0); reflexivity). cbv iota.
    rewrite (gbind_mbind _ _ (gret gops (g, 0))), (gret_mret _ (g, 0)). apply implMA_mret_bind. cbv beta iota zeta.
    change (0 =? -1) with false. cbv iota.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
             (gw_atX 0x9b540 0x9a984 (fun a0 a1 _ => a0 = wz (addr (g_self g)) /\ a1 = wz 4) (wz 2147450880) (gzw Z_OK)
                (addr (g_self g)) (owned (Some g)) (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2 s3 s4 s5 s6 s7 s8
                s9 s10 s11
                (rt_credit RT Σ - (cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + cr_of FGz_error)
                 + cr_of FGz_error + cr_compa C KC phi PHI0 (cr_of FGz_init) g <= rt_credit RT Σ
                 /\ (length (rt_live RT Σ) + lv_of FGz_comp + lv_of FGz_error
                     <= length (rt_live RT Σ) + lv_of FGzclose_w)%nat)
                [] (fun m1 => gzf s m1 (addr (g_self g)) (Some g)))
             cf Hms HAp).
    + intros ms <-.
      apply (gwA_wN g ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               c s lo Σ _ Henv Hf Hsrc Hlo HART Hcall Hfc Hec Hmw Hsk0).
      pose proof (cr_compa_le_flush C KC phi PHI0 HC HKC HPHI0 (cr_of FGz_init) g Hcri). split; lia.
    + intros ms' c' Hat1 HA1.
      apply (gw_compA g (addr (g_self g)) 0x9b540 (Some g) (addr (g_self g)) Z_OK
               (cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + cr_of FGz_error) Σ Σ s PMc (cfg_model cf) c' ra sp
               gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ltac:(left; reflexivity) eq_refl HA8 Hmw Hfresh Hmsg
               Hout Hsrc Hroom0 ltac:(unfold in_int, Z_OK; lia) Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil eq_refl Hfk Hcr Hlvr
               Hms Hfd).
      eapply asta_mono; [exact HA1|]. intros x <-. exact Hat1.
  - (* a seek pending: seek = 0; gz_zero(state, skip); gz_comp(state, Z_FINISH) *)
    replace (negb (g_skip g =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact (gw_skipne g Hgok Hsk0)).
    cbv iota.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
             (gw_atX 0x9b528 0x99320 (fun a0 _ _ => a0 = wz (addr (g_self g))) (wz 2147450880)
                s2 (addr (g_self g)) (owned (Some g)) (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2
                s3 s4 s5 s6 s7 s8 s9 s10 s11 True [] (fun m1 => gzf s m1 (addr (g_self g)) (Some g)))
             cf Hms HAp).
    + intros ms <-.
      exact (gwA_wK g ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               c s lo Σ True Henv Hf Hsrc Hlo HART Hcall Hfc Hec Hmw Hsk0 I).
    + intros ms' c' Hat1 HA1.
      apply (gw_zeroA g (Some g) (addr (g_self g)) (cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + cr_of FGz_error)
               Σ PMc (cfg_model cf) c' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo eq_refl Hapi Hroom Hmw
               Hsk0 Hgok HA8 Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hfk eq_refl Hcr Hlvr Hms Hfd).
      eapply asta_mono; [exact HA1|]. intros x <-. exact Hat1.
Qed.

End GzCloseW.
