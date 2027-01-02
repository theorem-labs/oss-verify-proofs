(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_mem_is_zero () := KReplay.lz_vm "#$m=C<9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5AsanW=F_mem_is_zero7CANSEC2!t4&7B_boundI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z01C45stdpp9bitvector;definitions;bv_unsigned!sn>N02!sD=8positive!sKI3!uB<3add!sC=pow!u`@2C9!x-r3Lib5Frame:munch_reflK!wk19Datatypes4list02I!sF<prod00I!u:?0K!sdA1!v==sub!tiB1!v?~5!v?$!wH~:wmono!wH$C:!}^}4AImg5asegs!vL~5!uC$!~2>tC!~i8not!#3&72eq!yo/!xl26option00I!~i@2bv00C4ELinuxProcessSemantics?!s<2>Riscv!sE+5wview!vPx3Mem2waK!uTC2!v8:x00!tf|3mrd!tgD!},~e9stk_carve!tU<3nat!#7?-!sE7!#3]<>pow_pos_nonneg!#8-F1!wO84True!#:f=:pow!t3&I4!sJ&9micromega:ZM!s1';!s_%!vf$!{[>!#5I$0K!sr56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKi!#>w3!u|-uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op2!wg8!sp24!sIE1K!v=A1!v|<8B!uJ&C!zQ@CZ!sT$Checker_soun!~u3!#7N+1!ws=bool!#>A>!sF$1!tZA=!tZ0C!zc<4find!#4H}3stk!~K<6of_nat!tMx4Step8rw_cellsI!uXxCells4cell00K!t0~!t0$5!vEt4LibA5ExecF4evtFC;!#Lg~!#Lg6@!s:-_pos!xyy6MState2MS!{O~3mkR!#Mz@7Z_to_bv!tSt6Common8PropExec7seg_rom!#5iD3!#M`?3!#7DH1!#E{78eq_ind_r!#Bn8or!#Bnu!{7%StepF<sf_evtF_stepK!#FoC!#R}AD!x%&_obligation_1K!#GJ95Riscv5Instr5instr08!sRHaluop0!s~B7Prelude4tree02!sSO1!#ILY:fetch_wo!#Fd=!#:3$2!t0Z8is_ecallI!vrM!#Kj;!uq&DecodeC:d!s-$_any!~\x8!z,$ast8sf_congTK!uzY>machine_result01I!snY=!sn'state!vEC3Sem5alu64C!y`Isext!#4p~pExec8alu_addiK!#Jb<!#CU,5Lists7ListDef6Forall!#Yy=3nat!#4,{ExecF6acc_in!#58~=rng_acc_litZ'!#I1E5!vOC!#Ei,!sG90!#5IM7!sRHmsize04!#3=Y<write_to_mem!#U4|le8!#3A~st@sf_install_store!#:+@6bv_add!vSK6BvBase=Z_to_le_bytesI!~tD4core!xaC!sO,1!vA~!vA&!v9$8_direc!#^X,!zj2firstn!sE;5skipn!#K8|A!#K8&_cb_split!v6~ast=sf_addr_ztobv!#Bh;trans!#7]~pExec9b_add!#8pw!w#+D!#ne&_!#Br&!{q$!un67f_equal!sC86eq_sym!#QQ;9add_assoc!x-~ast6!x-$!|K~Fast7sf!#jP$!#:,}Beff_fp!}[%_intro!#3AD3eff!#3@u!te-;sf_acc_conv!w'x!#TQ$;!~L'_ok!t5~8!#3[~!|n%>!#4o'bou!#[az!uC$:!t5%size!#35}mem_inv!zV&cbytes!#ZJ~cell!#;Sy!#9W1!uH%!z-~ls5c!wd|!t/%7cell_!#a9y3Mem7!xn&!u:~6!yk%!}I~!}I+writ!wU~s8!wU$up!~Uy3TacA!zt%lb_of!#3h%!#Nd:6length!tY~!tY$u!tY-!t9{5dfact!t,|?!#53%tx!#<g%!t7{4ib!#s-$!#B053and!#5Oy!va$ib!#5Bz3Tac9!va+!#DA;7add_0_r!tR|6wds_okI!va|wdesc!#niy!t/-!xs}>!$6>$!#UM$w!#tf~;!$3-$!#6o|3Tac;stk!uC&!#5=t4LibA6ShadowBs!s,$!#UQ$_!vc$!#[wE6!sJF!$-T~=disjoint_from!v?~ow<!v?/!uIx!#t3%=!#Ql&plus!#bat!#T@26v_addi!#g&D2w0!#\c@9bv_!#T#$!v=~e6w0_!#LMv!v66slli!$$$<shiftl!#qmM3!#j^Iz!#j^~!#j^/slli!#f/M9!sRN5!sRG;branch_cond06!#Cm;4negb!v[I6bv_ltu!z?x!#q~3!#Z2~ast<sf_!v?&pc!$H]<ltb!#]V75proj!$1z+4Bool!s'$=negb_true_iff!{G=ltb_ge!t&89False_ind!$#$D7!#8rE3!#~A75!t4$!$:2,!u:,>!u:$f!tT%!u;Cl!|]~!|]&5!#bC$!t5~!t5$7!#uL%!}?N:!#98~!#98'nd!#6$<4la!#MOy7ZBridgeBinr64!$V]'_!#^=z!t>'6zr_litK!$;f?!$Dm/!$?mD5Psatz!#B07!sO82!tLN1!$0uH5!$3dAbv_wrap!#;9M:!#:f~!#:f+!z=@6modul!$Rb<7div_mo!$[V=mul!sC=div!sC<=mod_po!#dW&!sM@neg!sM25!w`$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!y:N3!z7K!$G->3Pol!$I[G7!#9-D5!#qL;ind!$EE59SatDivModCZ_!vp$onneg!s,&!$eI~!$eI?5L_mid!#ADS1!#@~Leqb!z]=!sC?6eqb_eq!|$=eqb_neq!vZ~!vZDpr!}p=6to!$IS{9LiaTuning9zify_done!#4{z6StrFun?land_align_down".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
Definition mem_is_zero_entry := 0x70328%Z.

(* [comment removed for export] *)
End CANSEC1.
Ltac is_Zlit a := lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end.
Ltac fold_lits :=
  repeat match goal with
  | |- context [Z.b2z (?a <? ?b)%Z] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.b2z (a <? b)%Z) in change (Z.b2z (a <? b)%Z) with v
  | |- context [Z.b2z (?a =? ?b)%Z] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.b2z (a =? b)%Z) in change (Z.b2z (a =? b)%Z) with v
  | |- context [Z.add ?a ?b] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.add a b) in change (Z.add a b) with v
  | |- context [Z.lor ?a ?b] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.lor a b) in change (Z.lor a b) with v
  end.
Ltac pr := match goal with |- evtF _ _ _ (MS ?r _ ?pc _ _ ?mm _) => idtac pc; idtac r end.

Section CANSEC2. Context {rc : runConstT}.
Definition mem_is_zero_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp).

Section Proofs.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z).
  Notation B := (bv_unsigned a0).
  Notation n := (bv_unsigned a1).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis ST : stk asegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 16)%Z.
  Hypothesis SB : shadow_bytes m B (B + n) (fun _ => 0%Z).
  Hypothesis BLO : (0x67e000 <= B)%Z.
  Hypothesis SEP : (B + n <= bv_unsigned sp - 16 \/ bv_unsigned sp <= B)%Z.
  Hypothesis SZ : (n <= 2^40)%Z.
  Hypothesis BHI : (B + n + 8 <= 2^64)%Z.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RB : rng RNG B n.

  Notation POST := (mem_is_zero_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m).

  Lemma B_bound : (0 <= B /\ B + n <= 2^64 /\ 0 <= n)%Z.
  Proof. destruct SB as (A & C & _). pose proof (bv_unsigned_in_range 64 a1). lia. Qed.

  (* [comment removed for export] *)
  Section Loops.
    Variables (m1 : word -> option byte) (junk8 : list byte).
    Hypothesis FR : rw_cells asegs m1 (bv_unsigned sp + -16) [CB 8 junk8; C8 ra].
    Hypothesis ST1 : stk asegs m1 lo (bv_unsigned sp + -16).
    Hypothesis MU1 : munch [(bv_unsigned sp + -16, bv_unsigned sp)]%Z m m1.
    Hypothesis WM1 : wmono asegs m m1.
    Hypothesis MI1 : mem_inv asegs m1.
    Hypothesis SB1 : shadow_bytes m1 B (B + n) (fun _ => 0%Z).
    Variables (AB AE : Z).
    Hypothesis RAB : (B <= AB <= B + 7 /\ AB mod 8 = 0)%Z.
    Hypothesis RAE : (B + n - 7 <= AE <= B + n /\ AE mod 8 = 0)%Z.
    Hypothesis BB : (0 <= B /\ B + n <= 2^64 /\ 0 <= n)%Z.
    Hypothesis LO0 : (0 <= lo)%Z.

    (* [comment removed for export] *)
    Notation AT pc x10 x11 x12 x13 x14 x15 x16 :=
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2 s0 s1 x10 x11 x12 x13 x14 x15 x16 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 pc) fc None m1 (seg_rom asegs)).

    Lemma L_ret : forall x10 x12 x13 x14 x15 x16,
      evtF asegs RNG POST (AT 0x703b4 x10 (Z_to_bv 64 0) x12 x13 x14 x15 x16).
    Proof.
      intros.
      zstep. fold_lits. zstep. zstep. zstep. fold_lits.
      release_frame FR ST1 (bv_unsigned sp). finish.
    Qed.

    (* [comment removed for export] *)
    Lemma L_epi : forall (k : nat) (c : Z) x10 x13 x15 x16,
      Z.to_nat (B + n - c) = k -> (B <= c < B + n)%Z ->
      evtF asegs RNG POST (AT 0x703a0 x10 (Z_to_bv 64 0) (Z_to_bv 64 c) x13 (Z_to_bv 64 (B + n - c)) x15 x16).
    Proof.
      induction k as [|k IH]; intros c x10 x13 x15 x16 Hk Hc; [exfalso; lia|].
      pose proof (ov_read1_of_shadow_bytes asegs m1 B (B + n) (fun _ => 0%Z) c SB1 ltac:(lia)) as RD; cbn beta in RD.
      zstep. cbv beta. zsimp. zstep. zstep. fold_lits.
      zstep. zstep.
      if_cases K; zify_cond K.
      - replace (B + n - c + -1)%Z with (B + n - (c + 1))%Z by lia. apply IH; lia.
      - apply L_ret.
    Qed.

    (* [comment removed for export] *)
    Lemma L_tail : forall x13 x15 x16,
      evtF asegs RNG POST (AT 0x70394 a0 (Z_to_bv 64 0) (Z_to_bv 64 AE) x13 (Z_to_bv 64 (B + n)) x15 x16).
    Proof.
      intros.
      zstep. if_cases K1; zify_cond K1. { apply L_ret. }
      zstep. if_cases K2; zify_cond K2. { apply L_ret. }
      zstep.
      apply (L_epi (Z.to_nat (B + n - AE)) AE); lia.
    Qed.

    (* [comment removed for export] *)
    Lemma L_word : forall (k : nat) (c : Z) x13 x16,
      Z.to_nat (AE - c) = k -> (AB <= c < AE)%Z -> (c mod 8 = 0)%Z ->
      evtF asegs RNG POST (AT 0x70384 a0 (Z_to_bv 64 0) (Z_to_bv 64 AE) x13 (Z_to_bv 64 (B + n)) (Z_to_bv 64 c) x16).
    Proof.
      intros k. induction k as [k IH] using (well_founded_induction Wf_nat.lt_wf). intros c x13 x16 Hk Hc Hal.
      assert (C8 : (c + 8 <= AE)%Z) by (Z.div_mod_to_equations; lia).
      pose proof (ov_read8_zero asegs m1 B (B + n) (fun _ => 0%Z) c SB1 ltac:(lia) ltac:(lia) ltac:(intros; reflexivity)) as RD.
      zstep. zstep. zstep. fold_lits. zstep.
      if_cases K; zify_cond K.
      - apply (IH (Z.to_nat (AE - (c + 8)))); try lia; Z.div_mod_to_equations; lia.
      - replace (Z_to_bv 64 (c + 8)) with (Z_to_bv 64 AE) by (f_equal; lia). apply L_tail.
    Qed.

    (* [comment removed for export] *)
    Lemma L_mid : forall x13 x16,
      evtF asegs RNG POST (AT 0x70380 a0 (Z_to_bv 64 0) (Z_to_bv 64 AE) x13 (Z_to_bv 64 (B + n)) (Z_to_bv 64 AB) x16).
    Proof.
      intros. zstep. if_cases K; zify_cond K. { apply L_tail. }
      apply (L_word (Z.to_nat (AE - AB)) AB); lia.
    Qed.

    (* [comment removed for export] *)
    Lemma L_pro : forall (k : nat) (c : Z) x16,
      Z.to_nat (AB - c) = k -> (B <= c < AB)%Z -> (c < B + n)%Z ->
      evtF asegs RNG POST (AT 0x70368 a0 (Z_to_bv 64 0) (Z_to_bv 64 AE) (Z_to_bv 64 (c + 1)) (Z_to_bv 64 (B + n)) (Z_to_bv 64 AB) x16).
    Proof.
      induction k as [|k IH]; intros c x16 Hk Hc HcE; [exfalso; lia|].
      pose proof (ov_read1_of_shadow_bytes asegs m1 B (B + n) (fun _ => 0%Z) c SB1 ltac:(lia)) as RD; cbn beta in RD.
      zstep. zstep. cbv beta. zsimp. zstep. fold_lits. zstep.
      if_cases K1; zify_cond K1. { apply L_mid. }
      zstep. zstep.
      if_cases K2; zify_cond K2.
      - replace (c + 2)%Z with ((c + 1) + 1)%Z by lia. apply IH; lia.
      - apply L_mid.
    Qed.
  End Loops.

  Lemma mem_is_zero_body :
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 0x70328) fc None m (seg_rom asegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_mem_is_zero ()) [] "#'t_p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000g0021S1!s-$LS11g002hS12g003FS13g0040S14g004NS15Q!s%1g0053S16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<p,2a0O2S1=O2S1>Q10Q!t:$5XS1?Q1=Q13Q!sL%1O2S1@O2S1Ag0065S1Bg006RS1C!tA$!t9&DQ1CQ!t'%EO2S1FO2S1GQ11Q12Q1@O2O2O2g0070g008VS1Hg0096S1Ig009VS1JQ1JO2S1Kg00:4S1LQ!s9$g00:TS1M!t_+spO2S1N!t=$!uL$OO2S1PQ1NO4g00;1S1QQ1KO1S1RO3S1Sp,1m!tI$;QS1TQ!s7%!s;$3g00=2g00>XS1U!sN+@?S1VQ!s7%!sN%p,2ST!vB%Q12p,2loO2S1W!s9'NQ1FO2!u#$0Q11!sG$f!v}$Xg00A`S1Yf0Q1NO2O2Q!xJ$B<S1Zg00BUS1[g00BoS1\g00CQS1]Q14Q18!vv%^O1S1_g00D4!ta&g00E1S1`f1O1!u9$FMS1aQ1^O1O3O1g00FoS1bQ1^!s%$[Q!se$GI!se&Q1`f2!s`&HfS1cQ1^f0O2O3i201bpB0120O2O2pB1000i211apB112!xw$d!u7$Q1WQ1dQ1Wf!s1&f1i222_H!sd$2i231!s1%3f1f0O2n20110!s#$12!s/&i241spB2124Q1Wg00IH!w:+2loQ1Ng00JmS1eQ!s%Og00KLS1f!v\%gO1S1hO1S1iO1S1jO1S1k!sA%lO1!s$1S!tH$STg00KkS1nQ!{:&!|h,LSS1o!{[/pO1S1q!s2%rO1S1sO2S1tQ1Y!{\$DO2S1u!{j'sO2!s?'B!t&$!sS$v!w/'!s+%S1w!sV'!sd$xg00M8S1yg00MTS1z!s`%f1O3pB!ve%52Ha!w3$5S1{Q1xQ1y!si'!t'/!sF$|Q!uN&!}Z$}Q!tl,E!tl,F!ta3~!s|'!tL%E!tL,!tF&20!tF1F!tF221!~'%Q1Qg00N8S22!zg$NdS23Q!s3&ODS24!~P%ObS25Q1Jf2O2S26f1g00P@S27Q1JO1O4S28g00P^S29!s8$g00Q<S2:g00Q`S2;!s;'RKS2<g00RjS2=Q2=g00SJS2>g00SjS2?Q!sQ&Q2<Q!sG$Q!sB$TNS2@!tX%U9S2A!u0$6O2S2Bg00U\S2Cg00VCS2DQ1JQ!sG&!y,&2S2Eg00VfS2F!s>$OO2S2GO3O4g00WIS2HO7S2IQ1aQ2=O1Q2IO8g00Wi!t\,>O2S2Jg00XKf0f2g00Y=S2Kg00YWS2Lg00Z7S2MO2S2NQ1[Q!s9%Wf0f2O2Q2MO3dg00[C!tN$2f1O3O4S2Oi264__ff!}+$6i278__varmap!s8$7i285__wit!s5$8i294__x1!xS$9i2:4__x2!s4$:!x>'1f0Q1Mf1!u]$O2Q11f1Q1Mf2!s7&!xu-9!s+$:f0Q1N!~A$p,2LOO3i2;7__arith!tF$;i2<7__sat12!s7$<i2=!s7&3!s7$=i2>!s7&4!s7$>i2?!s7&5!s7$?O7!#6f$[bS2P!#3^0M!#3a$]AS2QQ1m!wy%RO4S2SQ1bQ23Q1^O1S2TQ2Tg00]aS2U!#6:&2RQ1Hg00_DS2Vg00`fS2WQ1mf0O2Q1QQ2VO!w3&Xi2@4junk!vN$@S2YO2S2Z!#6=$2SQ2Zg00bHS2[!t&$3RNGg00cip,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fc!w;&1mODS2\g00elS2]g00gK!tD:t0p,2t1p,2t2!tS0a0p,2a!s0$2p,2a3p,2a4p,2a5p,2a6p,2a7!t{Y2t3p,2t4p,2t5p,2t6OOS2^p,1Fg00hjS2_Q1<!#7@-Q!#7;%o!s5-oQ!#AQ3!s>'!#7b$2`O1S2a!#8Q12bO1S2c!s2%d!s,%e!sF+2S2f!vh$Q1aQ1]Q1<O1S2gO1S2h!#=0%iPS2iQ1UO1O7O4S2jf!x\&!yq$TQ2YQ!s:%TQ2XQ1tQ1wQ1{Q1|Q1}Q1~Q20Q!#6'%QQ22O1Q!#5v%Q!#5f$!tR$kQ!#5M%Q!#4p8Q!#4k&k9S2lQ1JQ2BQ2F!s:&\S2m!#Ap$2nO2S2oO3g00l:S2pQ!#4~%BQ!#4^$Q2HO7Q2JQ2O!#39$!#3,$!~|%!~t%!ty$[!s+$?f0Q2nO2Q1Mf0!~]%3!~W%!#A2$1!~<%!~1%!}~%!}s%!}h%!sm+Q1N!sn$S2qQ1P!tl%aS2r!sD$P!to$!}F'f0Q1HQ2VQ!};%3!};1i2A1z!tu$Af1Q2qf0O6!sb,Q2q!sc02!sc1Q!t?0!#3I/f0O4!s}&7Q2qf1O6!sH2Q2q!sh21TQ1HQ1KQ!#FV&!v2%4Q1RO3!#E?,!s}%>Q2qf2O6!s]5!u+$!s^'S2s!sa,!t=/g00m?S2tQ11Q1A!#4K$!#E}$=O2S2uO!#7l$Ap,3SEPQ2qf3O6Q!sV'Q2qO2Q2uO2!u91X!s['2LOQ2qf4O6!#Fk&!sY$g00mYS2v!#5#'Q2\Q!}p%Q!|G'!|7%Q!|2&g00oBS2wQ14Q1:O1S2x!~7$o!~'15!s275!s>I!s%-!~Q%y!~K,z!s1,{!~c/|O!~t0O1S2}!s95~g00oeS30Q2xQ2~O2O3S31g010XS32g011DS33Q!uT&pO1S34Q1DQ30Q34Q1CQ!s{$2O!sI$!sA3|!sA,14!uE-!#4k$35O1S36O1S37!sU${O1S38!sf$7Q38!tZ%9O4S3:!vo$7O1S3;Q2]g0120S3<Q2gQ!s+@g012]Q2gO1S3=Q1cQ2g!#73$2Q3=O4S3>!s;+a5!s;&!sM,2O2S3?!sv'!sf,s7!sf+@O4S3A!s@+gpO2S3B!tW1!s_-3!s_+C!tG,1O2S3D!sT43s11!sU+EO4O4S3F!s\+raO2S3G!uo7!t>,a7!uJ3s!sy$!tf49!sN&O4S3H!uw,0O2S3I!uD<!vP'S3J!tA,3!t/7t4!sQ+KO4!t6%LQ2h!x+=!u;-6!u;40!u;88!u;-M!tI,!wY$N!u;<!th,O!tA,2!u;8!x+,P!t4%Q!sB%Q!#=c$2qO2S3RO2S3S!uIAs2!uI3a!uI73s10!uJ-T!tX,!yI$U!t,<!{F,V!t0,4!uJ8!x2,W!t4%XO4S3YO4S3Z!#5J$!#@71oQ!#?2/3[!#5i6O7Q2KQ1\Q1]Q2xO1S3\O1S3]Q1cQ3\Q3!s`$^O2Q1[Q3]g013JS3_Q1UQ2fO2Q3^O3dQ2KQ2Lg014LS3`O2S3a!#JD&14lS3bQ31O1Q3`!sR&1\Q1Ig015lS3c!#Y}$3dO1S3e!tD$dQ1LQ!s?$Q3:Q3;O4O2S3f!tR&eg016XS3g!s{&fO3dg017IS3h!xP$gg0190S3ig01:8S3jQ2]!vm'!{0/!y%&f!|I$kQ3XO4O4!vg$!vH;O2i2B1tpB012Bg01;?S3lQ33p,2spg01;gS3mQ37Q1<Q39O3O3Q3Rg01<RS3n!sK$Q37!s@%5g01><S3og01>XQ1I!u-%?9S3!{l$qg01?XS3r!#:x$O1Q1L!u+$p!xU'!#@F$mQ18O1S3sO2S3tO2S3uQ1lO4S3vQ1QQ3qO1S3wg01A;!sp%!#K[,!#\F%Q3tQ1l!yN$!sq$xp,4RSTK!wp$JQ3xO2Q2N!#Dj?!#Dm58!#Dc+:!#Dc8!#Dz=Q2BQ2CQ!#D{%EQ2o!#DM+!#Q}%g01BeS3y!t&eF!u\$s!#:b$z!#E\'!si@!sc$3z!sc'xO2S3{O3!t#-B!#F[&EQ2BO3!u6+O7O8!#Fa@!#RO5?f1Q2n!#`\%!#RR%?f2!u+$S3|!#BM%?Q3|!wu%!sW$1Mf2f1!#d7$!#Rw@f5O3!#GS@O:g01CIQ3qQ!zQ,O2O6g01Cj!s=1Q1H!s7$vQ3w!{j$!#C$1!#4\%!|s9Q2wQ!#Bs5!#BR4o!#BO,!s8+!#cJ$3!#As3!s$3S3~Q!#A~$3!#A~$40g01DKg01E7!#AU53!#Ap1CQ16O1!sF,!#Z#$!sF&7Q3x!#AP&x!t+%1O4S42Q3;Q2]Q!#7T9!#7Z'dO1S43O1S44!u$+2S45!vM'g01EcS46!vU$1`Q1?Q2qQ2QQ1l!sP%7O1S48g01Fg!#?e$1O3S49!#4v+S4:Q2KQ!#83'40O2S4;!#83&Q!#8-$3[O2Q4;O3dQ!#7v&Q3bQ40!#7q-!#7Y4!u^$O4O2S4<!#7Y&Q3g!s^%4<!#7T$HDQ1U!t_'!#R%$1J3S4=Q1<Q3RQ!#6E'41O3O3S4>Q1lg01JXQ1l!#ka'ra!{y$49Q2gQ1_!#au%4?Q3i!#9W$KUS4@Q4?O2Q1LQ!s1$g01L>!wJ'!t>&[!wS&3;O2S4AO3!w1'O5S4Bf0O4O2i2C1x!}Q$CQ3iQ3jQ4:O2S4Cg01Lg!#OJ7lg01NVS4DQ1^Q1lf8O3O2!sF/Q!sA'g01O5S4E!sO-3O2S4F!#P0,3S4G!sZ$FQ4>!us$g01OSS4H!#Po98!#Po-S4IQ!sf%1lf5Q2NQ2KQ23!sD$Q4GO2S4JO:!#=3%!s;$1cQ2VQ4F!w%$2KQ3pQ1lO2g01Q?Q4>Q3tQ47g01RkS4KQ2gQ4>!#:9+2q!#5k$4LO2S4MQ3uQ!sK5!x5$Q3RO2!|7%2Q4Mg01SI!xp$7!xj$g01U4S4N!sx'O6g01VcS4OQ1J!#CW'O1Q4L!#;Y%1?Q2n!sw&S4Pg01W@S4Q!zY$PQ4Lg01W\S4R!#UM$Q3xO3O4S4SO6O6S4Tg01X!sn$3sQ2nQ1l!#;M&sO2O5O5O<g01YdQ4CO1O;g01[J!#5R/<!wd-]9Q4BO1g01]a!#5V%4>Q3u!x5$Tf0O6Q3oO7Q!x10!wo4!#B$&_IQ4I!s?%O3Q2MO3eQ4J!sE$!x6+g01a0!sM-O3eO:!#W&04GO4g01bT!zr9!zR+f9!zm<Q!zh+9!zh%!ze1Uf0O5!#tl'!#U4$!#:>$2qQ2Qg01d=Q4U!#5/$Q1!yx$g01ec!#s8+Q4LO1S4Vg01gRS4W!#4v%p,2MIQ3og01i4!u6C:!u6F:!|x'X!u91Y!sL$Xg01j`S4ZQ!tP+O1f1!|46XO2S4[!#5E$!sA&g01lAS4\Q!ss$O2Q4[O3e!|X&4ZQ4XO1O2O:O7g01mdQ1UQ!#7z%!um$oE!tC/S4]O3S4^O2g020g!uqC;!uqF;!uq'_!uq1`!sL$_!tL,f2!ug6_O2S4a!ug0Q4\Q!sd$O2Q4a!ub1_!xY$3oO;!zK%!ua+8Q4]O3Q2qg022P!sf%!uo-3O4g0244S4b!uc$OQ3x!yY$25_Q1^Q4]O2O1S4cf2Q2NO6!z1&!#3}$dg026?S4e!sa,4cf3!sO,?Q4LQ4cO2S4f!zF$S4gQ4Sg027j!#aU%4LQ3tO3S4hO1S4iQ1a!#~&$4jQ1\!s1&kg029I!sr%Q1Ng02;2Q1c!#3<&!s1&12O2S4l!sh$JO1!s-+4jO5S4mf3f2g02<RS4nQ4h!|M$!tP%f!#5/&!sg$oO3S4p!sE$y!s+'yO2S4qO2S4rO2f1Q4nQ4pQ4rQ4K!tH$!u^$!#DG%Q3t!#7A%s!#6/+3s!#6/'tQ!#6Y$!s%&?f0!sA$!#Lb$!v,%f1O6Q!#6P%tQ4sQ!#6K$!sk%3O4O6Q4nQ1yQ4qQ3o!s2&1yQ3oQ3oO4S4u!#VW$g02<mQ1N!vX$fQ4mO4eO7S4vg02>L!vn+!s?$S4wQ!xr/4cf7!x7%4dQ!xP28!s?&gQ4SQ4iQ4jQ4kQ4vQ4w!t[$!vx'2qQ2qO3S4x!s:,1NQ!w%%yQ!vp%zO2!uA$nQ4xQ4z!#8\%2qO2!s:$!u[$!v&&!$#&$2?oQ1NO1O4Q!u_%!uk$g02@PQ1NQ2sQ1Hg02B0S4{g02CQ!y6&2nO2Q!y65O4Q1QQ4{!#=[$|O3S4}eQ4}g02E2Q!#eg+!vM$]!vM%Q4|f1f0fBQ2NO<Q1T!sN&Q4^O3g02FZ!#gc'1mQ4VQ4]fQO6Q!$,\'!sO'HA!#h41!t4/f3fEO:!#hX$Q4^!#hW,4^Q4?Q2KQ4?!#g2$[!s0$!s|'If!t^&f1Q1=Q1!#zm$2!#}x%,2SBf4!#P}B!#Q$54!vd$6f!#nz&3O2S4~O4!#Q?Ag02KVS50!#PWU!#OP'EO3S51!#Od,!uI%!#dn%2S52Q2oO3S53!#PmG52!sq$B!sS&S54!#RV+Q!#RQ9!u7aD!tE$1!#Qa%Q2CQ!ty,54O7g02L!v\8O5!#R/Ji2D4__x!#n1$D!x6,!#lt%?f0f1O2!#R6$!#RJ&1f2f0!#RU&!sO+1Q1M!s-$f2O2S55!#RC$Q1?f3!s`-3!s='y!#R[6!s+$Df0Q1NQ1@Q1=fKO4!#Rb@g02L^!}v$=!tO$AQ1=O2O3eO9g02NG!{47O4!#R\9!#O5+f2!#RZAo!#RQ<!s>+pO1S5!#kr$57!#RH/58O!#R[259!#R[%59O2O3S5:Q32Q3!#R<-oQ35O1S5;O1S5<!#RG+!st$!#Rg/56O1S5=!sI&5!v0$S5>!#Rh%12!#Rh%12!s?%?O4S5@!#Rh&!#dC-FQ!#jB+HQ!#iB+JQ3DQ!#hZ$S5AO4S5BQ2hQ3YO4S5C!#d#9!#SA/5D!w25!#c}$!#R`'5:O2S5EO!#R`045O2Q5E!#R`25:!#R`@!uV$O4O2S5FO!#R`,!s^$5F!su$!#c1%!#PY%!v&Nk!v&+GO4!v#'!u|$!u]-3!#c:-!#=Q%!#c0&a1!#Sd+5?O3S5HO3S5I!sA%!#Nd$5I!#Nd,@!x'%2!sb&n!s-&7!sd$g02P1!#p%$1O6O5Q3oQ2rQ2gg02Q[S5Jg02SCS5Kg02ShS5LQ37!y2'!#Y<,7!#Y<-S5MO2S5NO2Q2g!w=$gf0!xS-!#6R%O!#z]%0S5P!tB%!sJ'!~u$Q!sc+Q5Jf0Q!sv$!s[,!sX1?Q12!sH$O2Q5PQ2!u|%OO2!#Qd25QO2S5R!sR&S5SQ4N!sb+6!t>'S!t7$e!tM+Q5Q!tN,eQ!v+$TPS5TO6!w^%Q5K!w\-MO3S5UO3S5VQ3n!sB$7!s<$!t0,VQ5OQ2ge!#_E4!{z&!x|7!#3gB!#z`-!s8+;!#3<&W!#3G+X!#3Z4Y!#3Z&Y!x1%Z!#3Z22aO1S5[!#3R,X!#3R02!#_6,:!xx'\Q5MO4S5]!#39/!~a&!#l6&!#q{+TQ!#pz+!#p_%!x5%!#pB$!|G%^!#_f:oQ43O1S5_!#3C-`!|d7!#3C0ZO2S5a!#3C15DO2Q5a!#3C3Z!#3CA]!#3C'b!#3C/ZO1Q5b!#3C>!v4J3k!v++S5cO4S5d!yH%!u`,4!#3F5!z1$f0!~A1V3Q5O!|%$4!#9$%eQ2wQ5eQ1sQ30!s/%!x8%fO2S5gO2S5!u5$!~555!s%~!z{,!s$WS5i!s,%jO2S5k!#3I+!#3,$k!wn%!#3T&g02W[!#35&OO2Q5g!#3^$k!~q-h!s5&3lg02X;S5lQ5Og02Xg!vR$<Q5fO3O3S5mg02YRQ5OQ5f!#3i-mQ5k!~_:^!x=<!~_R!s>;r!v9/n!vL5o!s95p!~}'p!x|%qg02[<Q5l!~\&!~w0o!~w0!sA0n!sA&5fO4S5r!~t^k!~t-S5sO4S5t!#?49!~o1u!|57!~o1qO2S5v!~o3`O2Q5v!~o4q!~oBr!~o+w!~o0qO1Q5w!~o9!~1'!tz,5!~17mQ5k!~1+!y\2t!sh34!#E~M!yV5!vj+6O1S5xO1S5y!y=5z!s95{!yP'{!yP%|!#9O/!#EP'1CQ!sd$!yN:y!yN'MO4S5}!#EW6!s+%AQ!$23+!$1p%!y$-oQ!~i'~O2S60O2Q!$1g$Q3GQ5A!#Bp$!yc$61!#rD=!v''2cO1S62O1S63O1S64O1S65!ur+66O2S67!z-E|O2S68!z-3uO2Q68!z-4|!z-B}!z-'69!z-0|O1Q69!#F<E!vg73k!vG$S6:!vJ7;!vJ$!u`-5!#F?:Q5kQ5UO3S6<Q60!#F,%6<!#C,3kO2!#DZ+!#CM-5j!s>03nQ5k!#B=&Q4N!sF16!|%8!xI&!w_7Q!#z]>!|8;!|>/!s/-!#ze$S6=!{t-6>!|/3!s$3S6?!|?&6?!|?$6@g02[hS6Ag02\TS6B!|-'!#O>,!s~$!|I-!|d-!tN$!$=q+5;O1S6C!#5v/19!tL,DQ30Q6CQ6D!tL%!xc$F!|~&!{{'L!#>|$]FS6Gg02]dS6H!$f=&Q60O!{s$I!#705!vn22bO1S6J!uz5KO2S6L!sg6!|l/MO2S6Nn0!$`o%20000S6O!|}D6@O2S6P!|}267O2Q6P!|}36@!|}A!v:$!|}%Q!|}/!s^$6QO3dg02^QS6R!}#0!vh%f0!|@9i2E1y!|E$E!w3%Q6I!#{3%67Q3mQ6C!s2$EO3O3!s?,4AO3!v,-101Q6Og02`8S6SQ6IQ66Q6KQ6MQ3;!xR$E!#d=%6K!#xr$1JQ6MO2O9O4Q3oQ6I!tL$KQ2Lf0O2S6T!v6&6If0O3S6U!s3$UQ!$VS,Q2\!y@3f1Q6LQ!wp3!up+8!up-4i2F1KpB112Ff1!t<+Q2MO3!to&5~!w,%!s1$!#35%6!tl$VO3S6WdS6XQ6W!$Ji%6VQ1J!sn'Gg02acS6YQ1@f0O2O1S6Z!t&$!w2$Af1Q5~f0!#C'%LQ6GQ!sR$!tB$S6[O1S6\!sV$S6]g02b@S6^Q6]!sU'[!y?$S6!$$X%Q6_Q6]!s2%g02b[S6`Q6[O1f0O4Q6_!#_&&0!sf'Y!$i4$S6a!so$Q11!#^b$!$%O%6bQ11!#_M&!sX'2f1O2S6c!tI&d!tI'd!#_d$3!sd'g02c<!t-%f1n20!wR'1!wS$!$e1&E!$%X$S6e!tk&6b!wS$E!s+$CS6ff0!v/%f1O3S6gQ11!wM$@O2g02c\!xy=6L!x`+<!x`/!#gP:p-0Q!#gM<!s+%kf1Q!$e{'!s2/!$9s`F!y~+2C!#g2&7O2S6h!$9{1!t,X6hQ2Cg02d;S6i!t>,1DO2S6jQ14!#Ho$!$;742d^S6k!t$7f3O6O8!#fFBi2G4__p!$e6$G!v~'!{Z&!$dy&vO2f3!$kU-!#eL,Gf0g02eBS6lQ1@f5p,2SZ!#eMBO!$e'$F!s+$3!s2-!s8+012F!~I,!{`$!}y<Z!sF$!}e:\!{k&mQ6^Q6m!}M,!}i%n!|&'nQ6m!{|+e_S6o!}M-n!}M4a!#4,$1!|{&!}D'pQ1!}g&!sO'c!t7&q!t7'qQ1Yf3!}y,g02fA!};?i2H1m!uT$Hi2I1n!s1$IS6r!}E'p!wO$H!s+$IS6sQ6gQ1!#4R'!#^S%5JQ5KQ!#`:$5?O2S6t!#_r05Q!#_b'6u!s['!#_W2!s[$!sP,!#_W56tO2O2Q6u!#SP&Q!#C0/R!sG&S6v!#_L%!s6$!#Ra&6v!t+$!#_L0!tC+e!u9$!#_G/5HO3S6w!#_9,?O3O6S6x!sx'w!u<%eO3S6y!#C}:N!#46'=!#M$C!#kS16z!#Bz&z!#AT${!#L;%!#jO%!#^D-2!#Kv$?O4S6|!#KvP!vf$!#H=$}!#H=+S6~!#H@'70!#^B<64O1S7!u,,2S72!ui5!#AJ2{O2S73O2S74Q!#AM/NO2Q73!#AM3{!#AM&S75!#AP9|!#AP&76!#AP/{O1Q76!sa$7!#KR5!#Jl%!u'->!#Jl5!xZ$!#]e2fap!$mB'O2S78Q!#]@4AO2S79!#[J179!#[J'79Q79!zU,78!s5&!#kF'!t,&3S7:g02hH!tA/!{C+7:Q79!#Z~8!x&&!uV7!#TH<!#K945!s%1!#T`,5;!zq-7!s3-!s9'<!s95=!{?&7!#r_$7>g02j1!#TV,!#T;,!sf$!$G40qO1S7?!sI-;!#KV0!#Kq&5<O2O3O4S7!#sJ0!{A%!#[AI!ws$!$XS%7AO4S7BO4S7!#sR:!{q1D!yl7!{q07>O2S7!#sR272O2Q7!#sR37>!#J=@7!#sR'7!#sR/!s^$7!#sR?!~M&c!#r}%!u0-?!{v6!z/$!#[R9!v9&!ur7!#[RH!z0@!$u'+S7G!yp5H!s95I!z''I!z'%J!#n&3yO1S7K!yf-H!yf0!z%0G!sA-!$hl$`O1S7L!sI$7Q7L!t3%MO4S7N!#7/<!s+/>!#\#0?Q1=!sn$S7OO2S7P!$aJ&3?Q3@O4Q3BQ!#7P-Q2hQ!zR%Q!#\3=oQ63O1S7RO1S7S!v>+2S7T!zbEJO2S7U!zb3DO2Q7U!zb4J!zbBN!zb+V!zb0JO1Q7V!#[xK!v`13k!vBJW!z[%T!{E@!#6|+!#vf+7MO3O3Q7P!#zs%!x]%MO3!#8c0j]S7XQ7PQ!#z[2!wP-2zO1S7Y!z_'ZO1S7[!yW'[!yW%\O2S7]O2S7^Q!#9M2g02lES7_Q7O!t%3!s%~!s%a!ue'!s$~!s$2S7`O2O2S7a!#E'-1J!vT$!#IY$!}&'7_f0Q!sU'bQ!sX+A!#=G&aO2!#US%7PO2S7cg02lcS7dQ7Og02nSS7e!s~$!#Pl;!#Lo&JQ1HQ22g0307S7fg030cS7gQ1Jg031LS7h!sJ$hO2S7iQ!s?$Q!s:&gO2S7j!s4'fO2S7kO3O3S7lg0325S7mO2!#Qy&O3!#Q{86f2!#Q{X!$8X9!#P194O6S7n!s[R5O6S7o!#S5F1!wp$pQ2CQ!#S,'S7qO7!#S4a!$:B%!$:H&6hO3Q!$eA&!#SE$6jQ1<O3S7r!#TLf!uD&!#znL!|f436!{pE!s$%S7sO2S7t!$>+07u!$>&B!u7@!wJ%!%0V0!#:[%vO3S7w!$?iG7wg032aS7xQ!vv+O7O8!#VdD!s+$:!#Vb$i2J4__p!#7k$JS7y!},10f2Q10f3!$Nt$!$hz&S7z!$N\%55!$K|%FO2S7{Q11Q7sf!sI$|!$V^+1?f3!uW&}O2Q1YQ7}!$VT%!#Wn1!$>B6G!s+$JS7~f0Q1GQ1>!$>N%ip,3BHIp,3BLOO7!#X3B!#Ir,!#4p&Q7c!#4q%Q7a!#Jp+!sE-g033H!s4$]O2S80!sR47^!s5&3lg033nS81Q7P!#;I,\O3S82O3S83g034ZS84!sG$7!sA$!ta+83Q7a!#KU9Q!#<n;!#DKQ!#9^75Q7Z!{V+85O1S8!|-4S87!s958!#DS%8!%,4$89Q32Q81!#D0&!#DK,!sd$!#DK,!sA/!$k_&7\O4S8:!#D,P7a!#CoAS8;!#@V'8<!#KF:!#Cb-8=!#@u6!#Cb/89O2S8>!#Cb2TO2Q8>!#Cb289!#Cb@8!$|/'8?!#Cb-!s^$8?!#Cb8!#Bq%!tz-@!#Bq5!yj$!#T0/Q7XQ79!{3&@!#A[3Q7_Q1A!#=l&8A!#>C1!$G`%!{^%bQ!sF+!#>1&8A!#>1+!vA$BQ7d!sw$e!sb$!#>#JQ7f!#=\&!#=e1eQ1fO1O2Q7kO3S8CO3Q!#=W:8!#=3Y!#<p<!#<UB!#7~%E!#8u&8DO7O7S8E!#<Me51!#<B'!#<4K!#:Eg51!#:+G51Q!#:#`!#9w%8F!x}07zQ7{Q!#9B2f!|<$G!#9A$8G!#9AT8H!#9A1j!#9Ad8B!#9A&8A!#9A58BQ!#94%!sE/8@!s5&3lQ81Q79Q!#8y$IQ84Q79!#8t4IQ8A!#8t8!#54%!~q7Q!$9KD5!#8t65Q!#8]$!#~=48K!s95L!#8]&!#T}$8M!#8]/1CQ3!$}$/!si$!$2j8!t?$!#8b+!#Ui0!#7w$!#8\/MQ!%9J+!%9/%!#4:$!%8j$Q3SQ7A!%2Z'!#ei77RO1S8O!uD,PO2S8Q!#6]6!#8Y0MO2S8R!#8Y18=O2Q8R!#8Y3M!#8YA!#U='8S!#8Y/MO1Q8S!#U=>!v4D3k!v+9!uZ-A!#996IQ8A!#99,1JQ1MQ7Og036DS8TQ7O!%b[&!yt%!$X1$8UO2S8VO2S8WO2S8XQ1J!#yo5!#=|I!wx$!$\U$S8Y!#W[C!y2D!#;2-1MQ1FQ!ty%ZO2S8[!}[$!vJO!%Ny%!v=,1AQ8T!s+$!s}$\O2S8]!uxeQ8X!tj%!uv]8Y!uPX!x-&KQ1Jf0O2S8!%lt$Jf0Q8XO3Q!uT%!s</]O!%PM&!sb%10!#7i&=!#zi&0Q7!%`p%[!sN$T!$o/%Q12O3S8_O2i2K2AB!tR$Kg036dS8`Q7O!vu&aQ1Z!sb'V!s[&bO1S8c!s<&7OQ1?g037ES8dQ8Vg037bS8e!si,fO2Q8WO!%VU$000S8gg038?S8h!sK,i!%i<%!s4%j!#:%+8W!#9x%W!sB$!#yn'8kg038fS8l!sk,m!sO$!tu$2S8!$oI$!s7$!sk%1Q8W!$Zc&!sk&og039MS8p!sk,qQ8b!uh'f!uh$!sS'rg03:3S8s!sS,t!sS-WQ7O!sS,u!sd$!s=$1JQ8`!~0%!w]$!wF%!vu'3x!vu&vO1S8w!s<&!sT%1O2S8xQ1?Q8dQ3xQ8eQ8x!%+T&8T!s3,!tF'Q8h!s;'!vo&3xO2S8y!vo-T!t'&!vC$z!sG&{!w+&{!sw&!su'lQ!sI&Q1Y!ty&2S8!#>i$!s7$!su+3O2S8}!su&~!w6&~!w60Q8pQ!sI&Q8v!vV'e!sg&4O2S9!z\-!sZ'sQ!s<'!sZ,!tC'5O2S91!sD%91!sZ,eQ!s<'!sT/6!wC+!wX%!#3B%92Q!{5+1A!w4&8V!th$!sI'3O2Q8\!{'-94Q8h!sF,5Q!zs0\!vm&\!zs196Q8l!s[,7Q!zc0\!vS&\!zc198Q8p!s[,9!z1,93!z^/9:Q8s!sN,;!zY-\Q1A!sN,<!s_$!s=%J!%s`%8UO2S9=!%s`+!s7%>Q8j!#Cm'!sc$?!%s[/8U!%s[39@!%s[/8VO!%s[09A!$u'E!#bn/:YS9BQ!#bi&;ES9C!s1&nQ1JQ2m!$d:&9D!#L1&iO2S9EO3Q8CO3Q!sd'!sD'kO2!s71jO2S9FQ!s~$Q9DQ7jO3!#js$fQ8CQ7m!|r$!#Lp,S9G!#cL8!#c;$f2!s6'5Q1J!zd%Hf5!#cZ+!#ch$!s_/!sO$!{i$I!sO/f3!s[/!$76C:!#KHW7xQ3{!#Mg&9J!#L?f2!su+K!$x3C!tM/O7O8!#O0C!$z_93<OS9L!u%U3{Q2pQ7p!tQ'6S9M!tR,!#PE?D!ui$w!${A$9NQ2p!#PY$g03=3S9O!t,'!#U&$qO2S9PO3Q52!%L7+!ueZ!xCG!#g?+4!#De+O3S9Q!wd+R!x[C8D!uyBEQ7xQ!sx+!uG^!x%W9Q!x%4S!x%I7w!ws+Q!wn%9Q!%$?,7O1S9T!#MQ$E!ws7!vM:!%SP\9N!#UZG9NQ2CQ!#i5'!%%zF!v?/!#V1%!#V3MDi2L4__x!#E}$Li2M4__x5!s4$MQ!#7Y1!#?O,!%r5$Yf3!#?81vQ6l!#9C&U!#@|+1?f2!#i5$9V!sa%!#A'%f6O2f4!#@q-!#<W+!#6/$WQ1Yf4!#<X/Q8b!t5-X!t5'?f4!t2&Y!#=}'f7O2f5!t--!#Gl&f4Q1MQ9Y!#7e$Z!#=3$9ZQ9Y!#Gw+f6Q12O3!#Xf9!#Xl6D!s+$L!s+$Mf0f?fFf>fEQ1=fCfDfJfKO9!#Xh,!#X\%i2N!&%_%!ws%Ni2O!s7&!w~%Oi2P!s7&8!s7$Pi2Q!s7&!sv%Qi2R2r!%wt$Ri2S2q!s2%Si2T3H!&'%%Ti2U3H!&'G%Ui2V3H1!sM%Vi2W3H10!s3$Wi2X2H!s~%Xi2Y2r!s>%Yi2Z2q!s2%Zi2[2H!t[%[i2\2H!tx%\i2]2H!u=%]i2^2H!&+&$^i2_2H!$G+$_i2`1r!s1$`i2a1q!s1$ai2b2H!tw%bi2c2H!tv%ci2d2H!tu%di2e2H!tP%e!s+$3f3!%w:$!#M3,!yv$1f3!#M333!#EU+!%vE'!#N6$!se,MQ1A!y\&[!#M}+1A!#Hc$_O2i2f2A!$Oi$fQ92Q94Q95Q96Q97Q98Q99Q9:Q9;Q!#Bg1!#JB$!%xF%!#Fn$!#J+,1Af1O2S9\!#J+/9\!|l&Q8T!s3,!#J+-!s;&Q!#Iy41Af2O2S9]!#I&$9^!#F2$9^!#Iy3!sI&Q!#In41Af3O2S9_!sj&`!|4&`!#In3!sI&!#In21A!}z%a!#In7a!#In71A!}I%b!#In%b!#In/b!#In11A!#In1fB!v|1fC!vq/fC!vp,!s2+!vo-!s:&!vn2fD!uw&cO2S9d!vf$c!vf3!sK&!ve2fE!sa&e!vZ&e!vZ3!sH&!vY/fF!vN6!s;'!vM-fG!t'&ffG!vD-!s=&!sJ&H!s3,aQ8gQ8iQ8kQ8mQ8oQ8qQ8rQ8tQ!#R/19=Q9?Q9@Q!#IEMJQ!#G\99I!#GW'9Hf6!#GM8!#H$%3!#GW/6O2!sV1!#GJ[!#FuD7q!#<Y@6h!#FHiQ!#EUP51Q52O3S9g!#@`2!#EP'56O2O3Q6h!#EMd!#D`D!#IhH!#D`g!#CrI51!#Cr5!#HW=!#Cbn!wi'7v!#s_$9g!#CmHg!#rv/!sUC6h!#Cmc!#Ce$!#C]$i2g4__x6!s4$gQ!~#5!#5T$!#BX&!#5>/!#C[2!#8o$hf4!#CZ-!#BR2!#CZ-5O2S9iQ1Yf5!#CZ0!#CN/!sM%j!#CM+8O2f6!#CM5Q1MQ9jQ7LO2!s1%f6O2S9k!#6l%kQ9j!#CV,7!#CV_!s+$gf0fFfMfEfL!#uO%JfKfQfRO:!wB$!#C_$Qi2h!#B~$2!#@<$hi2i!s7&!#@Y$ii2j!s7&!#@v$ji2k!s7&!#A;$ki2l!s7&!#An$li2m2r!sT%mi2n2q!s2%ni2o3H!#DH%oi2p3H!#Df%pi2q3H!#E+%qi2r3H!&Gr%ri2s3H!&H8%!&T`$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$!#CI&2f1!#CI-9[!&=N$1f2!#BW&!#;8'2!#;`+O2!%JU3!#orN!yx$l!#lz`!sv/3O!#o[6S9m!#m42F!#yJA5!s57!#yJ0!s+25xO1S9!%3j,S9!%3d3!s$3S9!%3t&9!%3t$9qQ6AQ!$|#'!$PL-9o!$3B;9n!sA,6C!%:o%!s/$!s{%rO4S9s!#yt%!v&&!$wS%GQ!${V'0Q9lO3O1S9t!$On9!s%'!${N59uO2S9v!$3[5!#z',9wO2S9x!${N19y!w\5!#z<19qO2S9zO!#z<1QO2Q9z!#z<29!%4UA!v$$O4O2S9{O!#z<,!s^$9{O3dQ!${I1!{9P6O2S9|!{9m4O!#wn:!$}&,G!#{93!$|}&9t!$|d%8Q!$|}+9r!$|},8Q!$|}69yQ6SQ9tQ8PQ9uQ9w!$|x%9r!#v>$Q!x`%}!s4'w!$|{+9tQ2LQ!$|q+!yz1|O3O1f0O3Q2L!sH8!um%8O2S9~!sR,!#|b`9O2!wXm7O2S:0!$&u;!%#/%9vQ!{Q3!wu+J!#z:-i2t2K1pB112t!%#0+!v10:!%-#$:1Q2MO3g03=VS:!&j4$3!x>$~O2S:3!s7$!se+Y!#zB%O1S:4!$~z-0f8Q7df8Q7ef8g03>2S:5f6!#7{%1Q12f6!s0'!#LJ$:6!#NE+8!#?r/!#>H%:5f9!sf/9O2Q!s[/;!s[7!$;N?!s%+!#AN0!$;]09EQ7l!$;B'!sB2FQ!$;^5!$R9<4!$R90!s=$4~f4Q9I!#LbF!#FOs!#Gr$6h!#d`&pO2S:7O3S:8!#Fh'!sA%2`O!#lz&!$R|:6O6!sC=7!sC$!#J>A!uVn6h!$PU/!#f8F!v'+7v!&9V,!uG;8!uG^!sy:9O6!sXR:O6!#j=ApQ2CQ:7!#Jo+!$V~f:8!$AWT!tuAtQ!$Xx-!#O$B!uiF!xhM!$B%6!#N1[!$B9%i2u4__p!#5c$ui2v4__p!#k@$vi2w4__p!#k@$w!#47?!#Li,55Q7LO2f3!#jd$f5O2!sF+!%&g$!%-0$9VO2O2f7!sE$f9Q10f:Q9W!#H&$1Q1?Q9j!#6C%F!s9%7s!ss'!#Nl&!$Ci=!#MWH!$D%%!s+$u!s+$v!s+$w!$D8+!#I]&?!#I]+!s;,=!s;/1f=Q1AO2f=!#NE%?f:f;fv!$Dt/!#j~$!$Dt;!s+$N!s+$OO2O2S:9!%:52=f8!#:e$:!%-^$6^!sF39O2S:;O1S:<!%/%%!sF%!sC$:O2S:=!%0]%!#9p$!sD$:;!%0T$:>!su,:=O1S:?!#;u%!sS$6`Q:;!%0B%:>Q6eQ!%8j$=f;f1O3S:@Q11f;Q1=O2g03>cS:AfM!&-a+hO3f\fNfPfOf]fKf<f:f8f7fsp!&lW&6O!u|%!&r|$3!s2-!&N@$t!u#'!#FV$Q!#>9$!#>--:4!%34-0f8Q!vd-::!%3q%!vU':<!%<d%!s4%=!ud/!v9+2MO3S:B!s7'?!v^/6o!v1-BQ6rQ6sQ:@Q1!w6$;!#O{a<!#C3n:!#Ox8:!$y_$9x!#Br'M!#OxPo!#M-3!#P/-!%$Y'S:D!#MB2!s$3S:E!#Ok%:EO2O3S:FQ6Ag03@bQ!%Ln4!sv$2O3Q5\!#OU&!#N'&9T!sw'G!#Og%:G!sw%HO4S:I!#Og%!uq&!%LI%3ATS:J!%LA'5QO3S:KQ!#O15!u_-62!t6%LO1S:M!u?,NO2S:O!#OF1:P!w&5!#OF1:FO2S:Q!#OF19xO2Q:Q!#OF2:F!#OF@!u_$O4O2S:R!#OF-!s^$:R!#OFb=!z\o;!#OCFN!#OC;!x#/K!#O7'9x!#OP+:H!#OP,9x!#OP6:PQ6SQ:KQ9wQ9uQ:N!#OP%:HQ!#OE':N!#OE+:KQ!#OE-:Kf0O3S:S!s3$S!#Nhb@!v}o>!v}<Q!#Ne,!zp3!w?+Q!#Ne0x2K2pB112x!#Ne':K!%No-1!#^d+12Q5RO3S:TdS:UQ:T!#{0%5R!#7['g03BAS:V!%Na%S:W!%N_012!%Cx,!sM$!$Ca$:X!#;%%!#?o'!sH&!%Mj%:Y!#;I'1Jf2!#:B$Z!#7`$S:[!s>&1!w|%\!sd,!%Mv$:]!#8H%^!#OA&!$L<&3f2O3S:!%OY%g03B^!%M|C!'9b$I!tz&:[!v]$!%CZ%!%Mv$!'/k$S:`!vW'!u\$3S:aQ:AfT!#<5+oO3fcfUfWfVfdfRfCfAf?f>fz!#<53x!#<5,!s2+012x!w{,!#<5$!w^9Q:W!#<;-!wO3X!#<&%!wD2Y!s=&ZQ:ZO1!w4'b!s7$\O!yF+]!#?Y%c!v|'c!sH$_!sY'g03C>!%QsJ!vu'!%Qp/Q:`!sy$aO1Q6xQ!%DL4!}EPD!}E<S:d!}HVB!}H6S:eO4S:f!}N$:!%]l+!&Y,'Q6{Q!%E0'!sN&!#bG4!#:#+O2S:g!sm5O7Q!%Cy1:O!%Cy'75Q!%C&7!vLPE!vL4S:h!vO$:!#4nWC!vL8i!#4q%!uZ-V!$]I5!%Df0!xr1!w3'!vD6Q!&7BY!s;%!'BQ$:jO!#@s3k!s95l!#A-&l!#@5$m!%p?0!#A+-k!%;\;!t:$2!%p?&:n!$v75!zh%!s8&!&3l0!w4-!%;D%1!%k:+S:oO2!&44%!w~%:e!$dk>:L!uV-2S:p!zB8!#A//mO2S:q!#A/1:gO2Q:q!#A/3m!#A/An!#A/'r!#A//mO1Q:r!%:|J!zp&!#<`&!&6{%!z4,p!z4@!%:],5UO3Q:o!%:R-5!%:R&g03C_fU!#8,+pO3fdfVfXfWfefSfDfBf@f?f{g03E^Q1MfD!&?l$1S:sQ1=p,2a6!u~$pQ:sO2Q:5!$3<%S:!&Au$2fB!#bd$9d!#R|-S:uQ:5!$21&:v!sR&E!#c8-9f!#Sj0S:w!&rt~!&rt77x!$vA,:x!#Yn_!#_'%!#Yn':x!&qSRY!%ed&0!%f&$!s2$Y!%f3$!vJ-!&q%,fKQ1=f?O!&p~A!s+$!#UU%Q:tQ:uQ:vQ!w6>8`f!&wQ%!$8l'K!$8l/K!#h:%Q8T!s2+!$8l-!s:%!$8l2!&V5$S:y!uO$Q:y!#i$/Q8l!sH&!$8i2M!s^&z!#ZP$:z!$8i3!sH%!$8i/N!#Y;+!sN's!s;'!$8i-O!t'&{f!$c='!|J%F>S:|!sE+}eQ:}Q8`!si+!v7'O!v70O!v7':{!v01O!v08P!t+&~!v0&~!v04P!v08Q!s^%;!':z%;0!v04Q!v05R!v07R!v05S!s9$fS!v,-Q:|!s=&S;1eQ;!%&#1!}OT!$RCV2E!$RC1!#eIB!%%C-!~gE!$3k+!%#2U!v,1!#Is$!#`N$!$N=&!%:9%0f4!#5c%!wv$!~@%2Q9h!#bO3!%#47!%#11Dp+01OO!tq%;!#[a$Q1AO!$,G%!$-I-!$-=@!$-1;!s+$!#b0BCODODi2y3sfE!s9$y!s+$!#JB;n0112001!#R{$f0!'GC%!sJ%0OD!s-$!#`7;!sd:t!sd'i2z3RA!tW%zi2{3RAB!s3${i2|3H!s@&|!s+$fi2}3H!sF&}!s+$KQ8[g03GgS;2Q1AQ8U!#5}<FQ!%'d3k!%'d0S;!#7BA!#;:<!|c3!#v8$!|h+!#m2]F!~G$UO2S;4!#m=G;4!s^,1E!#u`'O!'M5;Q10Q9>Q11!v]$EO2O2f0!v#AS;5O4O6Q!%RU$8ZO2Q;2!s1$!wG=7yQ7~Q!w%D!t$%!yn&y!s-,!s83!s+$!%saA!z<:!sJ%0OD!s|5ODi2~3SB!sO%~i304HeqmpB2130i312m!v8$31i322ST!s2$2i332WM!s2$3i342MU!s2$4i353dW!t$$35i363dSC!s3$6i379diet_hull!s9$7i383dH!~-$38i393dH!s@%9i3:3dHa!s3$:!sf%!sY%!sR%!sK%!sD%i3;2CH!s2$;i3<2MI!s2$<i3=2H!|G$3=i3>2FR!s2$>ODi3?3sfA!s5$?ODi3@2L!y:$3@i3A3SEP!s3$!sG%4!s+$2!sb%p!w/+3>!w5$@!'j`11012112C!#TS&3i3B3ST!s3$3B!sS7!#U$&2121i3C3LO!w4%!vT%!xU$34i3D2B!uB%Do").
Qed.
End Proofs.

Lemma mem_is_zero_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) ->
  (lo <= bv_unsigned sp - 16)%Z ->
  shadow_bytes m (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a1) (fun _ => 0%Z) ->
  (0x67e000 <= bv_unsigned a0)%Z ->
  (bv_unsigned a0 + bv_unsigned a1 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  (bv_unsigned a1 <= 2^40)%Z ->
  (bv_unsigned a0 + bv_unsigned a1 + 8 <= 2^64)%Z ->
  rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (bv_unsigned a0) (bv_unsigned a1) ->
  evtF asegs RNG (mem_is_zero_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x70328) fc None m (seg_rom asegs)).
Proof. intros until lo. intros MI ST LO SB BLO SEP SZ BHI RSTK RB. eapply mem_is_zero_body; eassumption. Qed.
End CANSEC2.
