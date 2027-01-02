(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/R_refill_ic.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 1 of its 263 lines of code is new or changed and 8 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Arr Walk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_small R_m2s R_cache_defs. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import R_classid R_refill.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_R_refill_ic () := KReplay.lz_vm "#$oYI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00!sH25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!u7>Z!tjI1C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1B;R_refill_ic6icache!s}s3mix!szfA;R_sizeclass8MaxCount!t#s9ClassSiz!u}f3Lib4Step8rw_cells!szi6ImageA5bsegs!yz<3subC!|W@;bv_unsignedK!{N;4list02I!u0h5Cells4cell00K!syt5!u<<3nat!|d/!sE71!t_u1!vuB1!y#i5Frame3stk!svo5munchC:!~lq4Loop4ic_W!tzpwmono!sxi3Mem7mem_inv!|l=add!#3$iExec3evt!w0x7ic_post!#4$iMState2MS!zwpmkR!#4X@7Z_to_bv!#:9f<R_cache_defs6!s1$T!xU=mul!tCt4INSTK!#??B2!tFe6Common8PropExec7seg_rom!uHuT_ok!#@|=t!#@|?1!#Ay72eq!#Ax=6modulo!x#=pow!s}9or00!uwt;img_hull_lo!t'~hi!zh>in!sC=di!|Jh!#3e-7ic_join!s~f!#B`/?!#B`'_range!vmt8pc!#Blj!t$27pc_addrC!z776eq_ind!#Jo;4bool!{X>3ltb!#@0t!#AJ<!t^%2!t^<:ltb_irreflK!}v;1!sd<>pow_pos_nonneg!}a84True!v0>:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!t?+!sW4:ZM!s1';!t8%!w$$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Po!#E:/!#6Z53!t6K2!u\N1I!#FU@!vP76VarMap1t!ta8!sD,2I!sD?!t$75Tauto8GFormula08I!uiC7!sQ'0C!su;5eK!}c@uni!t\?4kind01!t|F4K!t|L1!xy>5PExpr!z>F3Op2!spG3!sIE!slF!#NP<!v`%1!t~I5!wn<8B!v<&!sH6!z}-CZ!sT$Checker_sound!#5PA1!sxA=!sx0C!zs<4find!#GTn:munch_refl!z]=prod!#^c-!sF8!#Q4o:wmono!te$!#?Pr6zal_ex!ud<:comparison!#8|=7!sL%e!#EC9x00!#=M78!#=M$_r!#H]uv_sltiu!#Lj@9bv_!#ZB&!#dEB1!sqAD!#M]%_obligation_!#=9<3b2z!#NUAbv_wrap!y^i7ZBridgeBinr64!#]0'_lit!t/q6zr!s{$!uo;8min_spec!#?<Bdiv!#?<0!#:x?!#5BI3!#9'E6!sJF5!sJF!#83E7!wBq;!{Z&_!ys$ELinuxProcessSemantics5Riscv3Sem5alu64K!sN@5Instr5aluop05!szA7Prelude4sext!~/u9alu!~1&!vSh8StepFast;sf_evt_step!v+Hinstr08K!v+Itree02!sSO1!#WeC1!wP;?!s<2>!t,$!sE+:fetch_word!shZ8is_ecallI!vHM0!yNBDecodeC:d!s-$_any!xPr8sf_congTK!ukY>machine_result01I!snY=!sn'state!#Xxf!|336v_addi!v^i4StepD!#8y'!#:~&add!#3;M1!u[u8alu!u]j!t%35!uU$!v]nF!v]7!#@~w!v3&!#4pM:!z>xsll!#_/<6shiftl!w#i!#jO%A!#@[-_wrap!z]N3!#:rIz!#:rw!{0$slli!w|N9!#^?;sy!#hKg!#J<-=maxcount_cod!#adf!#bl/>!$#O&!#bk%!#:1Ystore_ok!sfZ<write_to_mem!sjK6BvBase=!~4$le_bytes!#BRElow32!{ei3Mem2wa!|z=of_nat!t;m3le4!t<<9add_assoc!#9sn!$'b&_!xR'_!uGk!#e~$7cell_at!#R];3nat!#=?f!tA,5cs!$/#p>!v:%!z@$_4'!#Pd@6b!#;$i!#Hm3b_add!#Iqh!#CC/=sf!xl&goal!#6#M7!sRHmsize03!u'r@sf_install!u3%I!~yD4core00K!sOJ1!u$r7sf!#\Ni!zW+7zhandl!{Ro5z!|Km!}E%:!#3f%!}Jr!#4g'bou!#c%j3Tac5dfact!#6an!$0[%!|r&cbytesK!#s8<1!tJnA!#8,3!xHo6!uB%!xDxwrit!zEp8cell_up!#KBn4ztgt!#_M5;ZifyClasses;rew_iff_rev!sQB5mkrel!#fF8!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB7!uv&!sMB9and_morph!uXCeq!su%!#Z`:length!~ojMem:!sw%_le4!#3ll?!~k&tx_introK!t$l4ib!#wb$!y\63and01!#m?;trans!sD87f_equal!#6emib!#4<k3Tac9!vo+!#Gg24Znat5Nat2Z9is!#ia<!$#>75!sOK7!#hZD!yUn4zsep!sum@!#6u'frame_!xs95proj1!sA=2!t_m:zsep!#:R$!s{m6wds_okI!{&mwdesc!$O1j!sx-1!ukm>!#|^$!#T0$wd!zd6!$/M:3!#ya75False!#NokFrame6insid!xXn4zins!sum=!vb/h!{Loins!{Lo!vm%;!$$Z$!#Axm3Tac;stk!uy'!#O^M4!#<wl3le8!sti!#PT/!wF$8_direc!#Savaddr_zto!$N~f!t'06!t'$!#^&m!#@x+8!#^2<eq_dec!~z26Specif7sum!$CN%!#?e7no!$$E<6ltb_l!$$e=ltb_sp!tI4!#D$+8BoolSpec!$;nG:!sJF!$:`<!$;$$2!sjF7!sJF2!~]oB!#=c'transpor!#KiB8or!#HI%!tUn=disjoint_from".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Definition zal (k x r : Z) : Prop := (x mod k = r)%Z.
Local Lemma zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof. intros k x r Hk H. exists (x / k)%Z. rewrite <- H. apply Z.div_mod. lia. Qed.
Local Ltac zlit x := lazymatch x with Zpos _ => idtac | Z0 => idtac | Zneg _ => idtac end.
Local Ltac zget_mod t :=
  lazymatch type of t with
  | (?x mod ?k = ?r)%Z => let H' := fresh "Hzm" in pose proof t as H'
  | ?A /\ ?B => first [ zget_mod constr:(proj1 t) | zget_mod constr:(proj2 t) ]
  end.
Local Ltac zhide :=
  repeat match goal with
  | H : context [(?x mod ?k)%Z] |- _ => zlit x; zlit k; let v := eval cbv in (x mod k)%Z in change (x mod k)%Z with v in H
  end;
  repeat match goal with
  | H : (?x mod ?k = ?r)%Z |- _ =>
      let q := fresh "zq" in let Hq := fresh "Hzq" in
      destruct (zal_ex k x r (eq_refl : (0 < k)%Z) H) as [q Hq]; change (zal k x r) in H
  | H : context [(?x mod ?k = ?r)%Z] |- _ =>
      lazymatch type of H with (_ mod _ = _)%Z => fail | _ => idtac end;
      (try zget_mod H); change (x mod k = r)%Z with (zal k x r) in H
  end;
  repeat match goal with
  | H : context [(2 ^ ?k)%Z] |- _ => let T := type of H in zify_arith_prop T;
      let v := eval cbv in (2 ^ k)%Z in lazymatch v with Zpos _ => change (2 ^ k)%Z with v in H end
  end.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call bsegs m mm MU WM end end.
Open Scope bv_scope.
Notation mem := (word -> option byte).

Definition icache (m : mem) (T : Z) (cnt mc cs : Z -> Z) : Prop :=
  forall j, (1 <= j <= 31)%Z -> pc_cells m (pc_addr T j) (cnt j) (mc j) (cs j).
Definition ic_ranges (cnt mc cs : Z -> Z) : Prop :=
  forall j, (1 <= j <= 31)%Z -> (0 <= cnt j < 2^31)%Z /\ (0 <= mc j < 2^31)%Z /\ (0 <= cs j < 2^63)%Z.

Definition mix (i : Z) (f g : Z -> Z) : Z -> Z := fun j => if (j <? i)%Z then f j else g j.

Definition size_e (i : Z) : Z :=
  (Z.land (Z.shiftr (bv_signed (Z_to_bv 64 (Z.shiftl i 63))) 63 mod 18446744073709551616)
         (Z.shiftr (Z.shiftl 512 (Z.shiftr (i - 16) 1 mod 64) mod 18446744073709551616) 1)
   + Z.shiftl 512 (Z.shiftr (i - 16) 1 mod 64))%Z.
Lemma size_large_ok : forall i, (17 <= i <= 30)%Z -> size_e i = ClassSize i.
Proof. intros i Hi. exact (brute_eq size_e ClassSize 17 30 ltac:(vm_compute; reflexivity) i Hi). Qed.

Lemma maxcount_code : forall i, (1 <= i <= 31)%Z ->
  Z.shiftl ((Z.min 8 (1024 / ClassSize i) + Z.b2z (Z.min 8 (1024 / ClassSize i) <? 1)) mod 18446744073709551616) 1 = MaxCount i.
Proof.
  intros i Hi. exact (brute_eq (fun i => Z.shiftl ((Z.min 8 (1024 / ClassSize i) + Z.b2z (Z.min 8 (1024 / ClassSize i) <? 1)) mod 18446744073709551616) 1)
                               MaxCount 1 31 ltac:(vm_compute; reflexivity) i Hi).
Qed.

Lemma ClassSize_large : forall i, (17 <= i <= 30)%Z -> (768 <= ClassSize i)%Z.
Proof.
  intros i Hi. apply Z.leb_le.
  exact (allb_ok (fun i => 768 <=? ClassSize i)%Z 17 30 ltac:(vm_compute; reflexivity) i Hi).
Qed.

Definition ic_head : Z := 0x3b940.
Definition ic_join : Z := 0x3b91c.

Section Loop.
Variables (ra sp gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t6 s0o : word) (F : bvmap 5 word) (fc : bv 32).
Variables (ACEIL T c P lo : Z) (cnt mc cs : Z -> Z) (m0 : mem) (junk : list byte).
Hypothesis HT : T_ok ACEIL T.
Hypothesis Hc : (1 <= c <= 31)%Z.
Hypothesis EP : P = pc_addr T c.
Hypothesis HR : ic_ranges cnt mc cs.
Hypothesis HLO : (ACEIL <= lo)%Z.
Hypothesis HLOH : (kHighShadowEnd + 8 <= lo)%Z.
Hypothesis HLO2 : (lo <= bv_unsigned sp - 32)%Z.
Hypothesis HSP : (bv_unsigned sp <= 2^47)%Z.

Definition ic_W : list (Z * Z) := [(cacheT T, cstats T); (bv_unsigned sp - 32, bv_unsigned sp)]%Z.
Definition ic_post : machine_state -> Prop :=
  refill_A_post ra sp gp tp s0o s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc T c P (MaxCount c / 2) lo ic_W m0
    (fun m' => icache m' T cnt MaxCount ClassSize).

Lemma ic_body : forall (i : Z) (t5' : word) (m : mem),
  (1 <= i <= 31)%Z ->
  icache m T cnt (mix i MaxCount mc) (mix i ClassSize cs) ->
  rw_cells bsegs m (bv_unsigned sp - 32) [CB 8 junk; C8 s1; C8 s0o; C8 ra] ->
  stk bsegs m lo (bv_unsigned sp - 32) ->
  munch ic_W m0 m -> wmono bsegs m0 m -> mem_inv bsegs m ->
  (forall (m2 : mem) (t5'' : word),
     icache m2 T cnt (mix (i + 1) MaxCount mc) (mix (i + 1) ClassSize cs) ->
     rw_cells bsegs m2 (bv_unsigned sp - 32) [CB 8 junk; C8 s1; C8 s0o; C8 ra] ->
     stk bsegs m2 lo (bv_unsigned sp - 32) ->
     munch ic_W m0 m2 -> wmono bsegs m0 m2 -> mem_inv bsegs m2 ->
     evt bsegs ic_post
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp (Z_to_bv 64 16) (Z_to_bv 64 17) (Z_to_bv 64 512) (Z_to_bv 64 P) s1
             (Z_to_bv 64 (cacheT T)) (Z_to_bv 64 (T + 208 + 80 * (i + 1) + 8)) (Z_to_bv 64 INST) (Z_to_bv 64 (32 * (i + 1)))
             (Z_to_bv 64 c) (Z_to_bv 64 (i + 1 - 16)) (Z_to_bv 64 15) (Z_to_bv 64 1024) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             (Z_to_bv 64 (ClassSize i)) (Z_to_bv 64 (MaxCount i)) t5'' t6)
        F (Z_to_bv 64 0x3b93c) fc None m2 (seg_rom bsegs))) ->
  evt bsegs ic_post
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp (Z_to_bv 64 16) (Z_to_bv 64 17) (Z_to_bv 64 512) (Z_to_bv 64 P) s1
             (Z_to_bv 64 (cacheT T)) (Z_to_bv 64 (T + 208 + 80 * i + 8)) (Z_to_bv 64 INST) (Z_to_bv 64 (32 * i)) (Z_to_bv 64 c)
             (Z_to_bv 64 (i - 16)) (Z_to_bv 64 15) (Z_to_bv 64 1024) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             (Z_to_bv 64 (ClassSize i)) (Z_to_bv 64 (Z.min 8 (1024 / ClassSize i))) t5' t6)
        F (Z_to_bv 64 ic_join) fc None m (seg_rom bsegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_R_refill_ic ()) [] "#,;]p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q1;g002YS1<Q11Q12Q16!s_%=O1pB1!tH$>g003;S1?g003VS1@g0042S1AQ14O1f2O2Q1@f2Q1Ag004PS1BQ!s%,!tV&CO1S1DO1S1EO1S1FO2O2g0055S1Gf1p,1Tp,3cntg006LS1Hf3g007`S1Ip,2mcO3Q!s:&99S1Jp,2csO3O5g00:SS1Kg00;gS1Lf2g00=:S1Mg00=WS1NQ1:p,2spO2S1OQ1AQ!uz%PO2S1Qg00>AS1Rg00>aS1Sg00@4g00AGS1TQ!s%7g00AfS1U!uL%VO1S1WO1S1XO1S1YO1S1Z!sA%[p,4junkO2Q1RQ!t%$BES1\p,2s1O1!s;%Q1\p,3s0o!s702raO1g00CXS1]Q1SO1O3!s$%S1^O4S1_g00D8S1`Q1Lf3p,2loQ1QO4S1ag00EHS1bg00FZp,2m0f4O3S1cg00H4S1dQ1L!s=%5O3S1eg00IFS1fQ1Lf6O2S1gQ1>Q1;Q!w]1Q1Hg00JXS1hf;Q!xh&O2S1iQ!wh/Q1iQ!wd-Q1_Q1aQ1cQ1eQ1gg00K5S1jQ1Lg00LDS1kg00MaS1lg00O1S1m!us$g00PAS1nQ1:Q1QO2S1op,2gpp,2tpQ!s>&AQ!{8%!xG$q!s<-B!{%&O2S1r!s>-!|0+9!sD$1S1s!sK%t!sK%p,!y'%u!wh$!s:%g00Pgp,1T!sP%v!su'h!s%%p,1T!t&13!tN$3!{`/wO1S1x!tB%!s8%yO2S1zg00R?S1{!sg:!sd&|O1S1}!s`'~O1S20Q1hfA!wK-21O!}:$A!up$S22!s5%!u7&R\O2S23!u1'{Q1PQ!sX'!un&cO2S24!sH'MQ21Q1p!sH,!t$$DO1S25O2S26!vs1sO1S27O1S28O2S29p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$!w4&Q1JfAO1!tE,I!s5%f6p,2t6OOp,1F!x@4!#3s-!v_/3!s>1CO1S2:O1S2;!wR,!vt$2<O1S2=O1S2>O1S2?!sB+2S2@p,2fcg00T2S2AQ1;O1S2Bf7g00TTS2CQ1LO1O7O3!#6'$!s+Ai204t5''pB1120i212m2!s2$1p,2HTg00Unp,5ACEIL!z4$2Q1?g00WDS2Dg00W`S2E!s?%S2F!sB%X>S2GQ10g00XXS2H!zR127!uY%IO1S2JO2S2KQ2EO3S2LQ1?Q1@!{+'!sC%M!tL'O2S2N!sH%!s9'g00Y8S2O!t''!z_%2P!}''!s%%|O1S2Q!sA%RO1S2SO2S2!u#$Ug00YUS2VQ1@Q2Mg00YoO2Q1@g00[!uf&O2S2WO2S2XO2S2YO2S2ZQ1jQ1LQ1kQ1lQ!#3%%Q!~q1qQ1rQ1tQ!}s+!}`2zQ1{Q20f<!{;$!|/&!{z1!sB'!{m,f<!{l'26Q!{>c<!{>,g00\iS2[Q22g00]FS2\Q28!sK+O2O2f;!{X4g00]!}^$]!zP$Q2Bf:Q!z>-f0Q2FQ2ZQ1?Q2LQ2Y!vUn@!vU>@!vU4@!vUn@!~m-!vP$Q!vK+@!vK+?!vK/!v>->!v>3!v5%?Q2NQ2X!v>nD!v>>D!v>4D!v>nD!v>=D!v>+C!v>:B!v>3!v5%?Q2UQ2W!v>nH!v>>H!v>4H!v>nH!v>=H!v>+G!v>:F!v>3UQ2Wg00_;fKfHO2Q1?!#6C&PQ1JfK!t;%@!s2&!#=o22I!#9i+^O1S2_!u\%GQ10Q2H!s\+PO2Q2EO3!t/5L!t/-LO1Q!sh6L!sh/!x1nM!x1>M!x14M!x1nM!x1=M!x1+L!x1:K!x12!vl/N!vl-N!vl9O!vl/fLf!ub$g00`[S2`fNg00b5S2ap,1TfPO2!#GR$fPO1Q1HfP!#GA&fPO4!s7&!#GB$fPO4O5g00cNS2bg00cjS2cg00dJS2dfQfQO2Q2cQ1KQ1LfP!wO0R!ts$!#Jq&dgS2e!v;%!tK&R!v2$!#Jm&!sC'!st$0f0Q1IfRO1!te%RO1n010!s#$20000!s_-1\!s_3J!s_&cs!s_;!#Kr/4i221bpB0122f0g00f:S2fg00fZfQO1O6!uT&O!uT0Q!uT,Q!uO2Q!uO8!u@%!sB1!u2'!t{%!sB+!tm1p,2HRfRfO!|u/2E!vd/Q2D!s5,Q2OQ2PQ1FO2S2g!tu%!s]/!vo&!s\&!s4&Q!sP-!sM&!v]%!sM'!s4%!t&'!#B#$EO1S2hO1S2iO2S2j!{I%!tu8S!tu1S!t@1!tj0S!tj0S!tj;S!tj0!sM$!tO&!#3SmTO!#3S<!sB&!#3S,T!#3SmT!#3S<T!#3S'S!#3S9R!#3S7!wS+U!wS1U!wS>V!wS0V!wS;V!wS0V!wS0!sy3W!sy0W!sy;W!sy0W!sy+!xLnX!xL>X!xL4X!xLnX!xL=X!xL+W!xL:V!xL<2mcfY!v}0Y!v};Z!v}0Z!v}-!v?-[!s8%0g00g>S2kQ10f0O!#9p%f0!sR0\!u+$3g00gXS2lQ2PQ2i!t1$Q2EQ2PO2S2m!tP%!s?0jO2!#Q0-!sH'!sV$ng00h@S2og00h\S2p!s|%f1O3pB0000i232HapB0123Q2nQ2o!sf'!s}/!sC$!t`%SO2Q!tU,S!tU,T!tU2!ss%!t@&S!t@,!t:7T!t:1g00i@!#Qb'!w;'!#S'$!sW%!s=+Q2K!tF3l!#7c&!tv,!s4%!tv%g!tv>1F!tvAg!v2210!s%'Rg00j1S2qg00j]S2rg00kIS2s!xk%l2S2t!s1&[!s-%m<S2u!#Zv'vg00mZS2w!st$VO2S2xO3S2yQ!s9&UO2S2zO3S2{g00nCS2|O2Q1]Q2qO1O3S2}g00noS2~!s8$g00oOS30!t:%omS31Q10f2O2S32f1Q!s5%3O2S33O4S34g010KS35Q10O1g010iS36g011MS37!s;'28S38g012WS39Q39g0137S3:g013WS3;Q!sQ&Q38Q!sG$Q!sB$4;S3<!tX$14fS3=!uG$4O2S3>g015IS3?g0160S3@Q10Q!s+&!sM%!#V}%2S3Ag016SS3B!s>$yO2S3CO3g0176S3D!sY$!sA$20O2S3E!sg'B!sg+FO3O3S3GO4g017YS3HO7Q2AQ39O1Q36!u37Q!uJ9Q!uE$!t>'EO2S3Ig0189S3JQ3AO4Q!t&1!sk@!ud%>!st'!wi$KO3S3LQ3?!sE'GQ3KO3!t#&O8O8g018`!s},:O2S3Mg019Bf0f2Q2kQ2cg01:4S3NO2S3OQ2G!s9&Tf!xw$Q3NO3dg01;!t1$2Ef1O!xz$Pi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!|@$7i284__x2!s4$8i294__x3!s4$9Q!|?+!#5W-hf1!x>&Q!#5a%!#A=$3!}i%!tz$!#Hy$1hf!#9e$!#:#&hf3!sa$!s^&!yj$R!#:1&!#`72127!s+$8!s+$9f0fep,1Tf9f8fWO5i2:7__arith!uN$:i2;7__sat32!s7$;i2<!s7&3!s7$<i2=!s7&4!s7$=i2>!s7&5!s7$>i2?!s7&6!s7$?i2@!s7&7!s7$@i2A!s7&8!s7$A!ub,1!x|&S!#<f2]!#<f+3g01;_Q1Rg01=6S3T!w#%O2S3Ug01=VS3V!w='hf!#ga$5O1S3W!vd$f2!#='$4Q1]Q3UO1S3XO3S3Yf\O2Q1bQ3Yf\f\!t5$>6Q1Lf]O2Q1d!s0$f]!s>$?MQ2J!#7U$EQ2kg01@dg01AJ!#7Q&!#6{+JO2efNO5g01AkS3Z!x|/!#cU$h!uY$J!#;l$EO2O3S3[i2B1q!yY$BS3\O2Q!s`%3\!#@ZV!#?%$zO2S3]!#@e'f6!#@U9b!#@U3b!#@Umb!#@U<b!#@U'a!#j2G3Q2<!#ie0O2S3^!#A''`!#A'20Q3[g01BES3_Q1;g01BcS3`!t\9e!t\%S3aO2S3bg01D=S3cQ12!tT$wO1O1S3dg01DeS3eQ3d!#nt&g01EHS3f!s9-!xD%gO2S3hO2Q1;!xo$;f0!tJ%g01F;S3iQ2d!tU3f!uL%jO2S3k!su-!s<$lO!#3m$2S3mQ!uJ$!uB&!sq%1N!s2$bO2g01FX!ve'!#8k%n!sl'oQ3mQ2k!zX$!sE'!}I'!s6%Q3nO3S3pdQ3pQ2b!s@/!{2&!tG7!vu8g!vu'qO2S3rO2f0!tV%!sg03q!ua3sO3i2C1z!uf$C!uc$0Q3k!tN8f0!sd1Q3s!vG&C!u^$;Q3lO2!tt03kO2S3t!vH$G>Q3kg01H_!s-%J4Q22Q3jO2Q2VQ1?!~9$!s7'G!tV&22!#]k'@Q3j!#7Z$!sD+3jO3!|P$3q!#>T$JV!v-&h!ur%!#BL$8O2S3u!#CI&Jfi!sC/!v`'j!v/%v!#D48AQ19O1S3wO2S3x!#D?+3w!#4B+OQ2P!s7$S3y!sl1S3z!#DM/3w!#DM2S3{!#DP/!sh0!sF$|p-0p-!#DV'0Q1RQ2qQ2rQ2s!wu$!#Ce$WO2S3}!s:'xQ2zO3S3~O3Q!#Cn$!s[8XO2S40Q2{!sM'2}O3O3Q!#D2%Q3!~D%!s+53f3g01KGS41Q10O1O4f3Q!s2/!sN&2!s=/O4f1!s4,Q!#DY%!#Ao;!#B-VIg01KeS42!#AC&8O2!#B'3!t#XQ42!#D?&}O2S43!#C&P!sf/7O2S44!#Bi,!tiBg01LLS45!sB:M0S4!s^;MTS47!sB7f5O6!u%B>Q3?Q3K!tv'7Q4!vWV44!uo$!sl'!tAG!v9,7!w|E4!#HD[1PO2S48Q42Q!x;,!vK:6O6!tY-4!yW]>!t7&S49!v%EJg01N8!u$,2PO2Q1:O3S4:!vA,8!yX$3MQ3P!#H=$!#H1$!#H$$!#Gx$!#Gp$!#Gh$i2D4__p!#H:$Di2E4__p!#H:$E!#3p2!#6:&!$6u%Q2Ef4!#5}2VQ1?f4!#H]%1!#7^/f3!#7],f1f3O3S4;!#XX,1Pf3O2f6!s7+2Ef3O2Q2Df3Q3yO2!t;1!#HV:!s+$D!s+$Ef0!t#$Jfl!#kl%!#9T%!#8='lO1O2S4<O2Q4<!s7&f4f3f5fMO!#Gg$:!#Hj$!#H_$!#HT&F3z!#I<%Fi2G3H!s3&GO2O2O6Q3nf0O6i2H1H!s>$H!#<5%3o!#<w0a!#<w14=O3eQ3`Q3b!s@,g01N[!s80O6g01P5S4>g01P]S4?Q3bg01QIS4@Q3d!t0$gO3S4AO3S4Bg01R4Q3bQ3d!s>$O6!t^&4BQ4=Q1;eO3g01SPS4C!#F~&!#F{G!#Fp-:!#Fp%S4D!#Fs2fO2S4EO2S4F!#Fy/f!#Fy%S4G!#F|f!#CT$4HQ3tfe!#Fc-!#F5,d!#F5&Q3eQ12!$=&$4I!#j`&!$2$4!$2F1!sJ+!s+%DO1S4JO1S4KO1S4L!#GX0S4M!#Gi11S4NQ3fQ4IQ4NO2O3S4Og01TkS4PQ4?!tc'|O1S4QQ1AQ!t'%R!sZ$!s7%!#ti$3Q3e!s8&2;O1S4S!sI-K!sI%S4TQ3gO4S4UQ3WQ1lg01UWS4V!xi$!s+?g01VD!$3y$4Wg01W1S4XQ1!$,2%2Q4WO4S4YQ!s;$Q4G!s9&!s6&1tO2S4Z!sw'WQ!sb's7!sb+[!sT'!yu$O2S4\!tU1!s\-3!s\+]!t@'DO2!sO43s11!sP+^O4!t0-raO2S4_!ue7!se&Q29!u;0!{F$!t362s!sN'O4S4`!uh'qO2S4a!u8<5!tf+b!u8'F!t'4Q3t!t%+!u4$2B!wl=!u,+6!wB2u!u'88!u'-c!s=+t!w?$d!u,<4!u,+e!t='3O2S4f!tT34H!u0-!tX'oO2S4g!u3>!~L$!u513]!xG90!u6-h!t/'rO2S4i!t%<!zg,j!u4'4O2S4k!w>4l!w>0O4!#Rx7!$&k'=O1S4lO1S4m!~6+2S4n!#3j4O7Q2kQ!$LO$4IO1S4oO1S4pQ4XQ4oQ4OO2S4q!#;Z$4pg01WSS4rQ1LQ3^O2Q4qO3d!#_a$Q2fO2S4s!#_\'XUS4tQ4OO1Q2f!sM&1<Q3Tg01YUS4uQ10O2S4vO1S4w!t?$vQ3VQ!s?$Q!~o$O!v+$x!tM&wg01ZAS4y!s{%4x!#`[$[2S4zQ!$Nm%1\JS4{g01]RS4|Q1l!z^=!s+%!#3$&!#8@'gQ1!z2$}O2S4~!xj+ZQ!~o%!~b+]!s_1hf;!#9T%O2Q!~:%S50Q!~0,`Q!}4,b!sb1{Q1PfgO2S51O2S52!}-6r!y@'53!xo%S5!}45cQ!|8,eQ!{j5!#9}'!#T3%!yh+S55Q!{n,hQ!zq,jQ!zK4f0O2S56!t]&7!zP0!yy-e!#Yt,2i2I1tpB012IQ4>Q4?Q3tQ4AO3Q3lf0O5Q!#Z/&^YS58Q4FQ3cQ3dQ!#YN%PQ!#YD%PO2O3S59O2S5:!#Y?5Q1hQ5!$-U$O2S5;!#Xn'5<!#Xn/1hQ4EQ5:!u|$5<!#Ul%!sB/!si'=!#D>%;Q5=Q5=O3e!sM,!#V?$4FO2!sq&g01`2S5>!t'+6Q4>g01aRS5?Q4FQ!#A2'59O3S5@O3S5Ag01b>S5B!um$d!sA$!#A5'5AQ5!#A5%Q!#A0'!wV%!xo/!x-OQ3s!#3S/S5C!x+>Q3eQ!#?c>B!#?f,3!#?x0!s>+9!#?A'5D!#?T35E!s95F!#?g%5F!x^%GQ4PQ5?!#?7+1xO1S5H!#?7+!sl$!#?Z+!sA0!$>'$3Q59O4S5I!#?O$!|H0!}_D5;O2Q!}1'Q2BQ!vR+!#7&2BQ!#6r/5J!{w7Q2kQ!#6b'5GO2S5K!#6b&Q!#6]$4nO2Q5KO3dQ!#6R&Q4tQ5G!#6M-!#654!uU$O4O2S5L!#65&Q4y!s^%5L!su$!#6'%Q4{Q!#5yXh!#5y$5MO2S5N!#5yM<!#5y0S5OO4S5P!wC<56!zz3!sq%!#b21h!#4}$S5QO2S5R!#6%'SO!#@48!#5~Kh!#5~1!|sN!sj%!#M[$5Q!#M[-S5TO2S5U!};2V!yg&!yH-f!#6A-!#6<+5?Q52Q5@O3Q5;!#6<+Q58Q4~Q!#h/7Q1hQ5M!tT-2S5W!#5s+X!#5s3}!sn$O2Q5X!#5s3}!sn1Y!#5x+YQ5Y!#5x6~O2!sv+>!t'+6!uC&4~Q4AO3S5ZQ5B!u9$!#Oj15ZQ5Y!#5[8!s+%!yY>!z@1!#<Z%!vA$P!zH&!y=%S5[!~8&!wO?!#5dEB!#5d52R!#5:4\!s95]!#5M&]!#5M$^!#5M/25!#5&,\!#5E/!sA+2S!s<%gO4S5_!#5@5!s+6!~='5W!~$65OO4Q4_Q!v<4!#5N2!#5Q$lO1S5`O!#5V,a!{47!#5V0^O2S5b!#5V15JO2Q5b!#5V3^!#5VA_!#5V'c!#5V/^O1Q5c!#5VY!#@|%!#59F=!#592d!v_%!z[Mi!z[-S5e!sT'!#5X?i!}C'fO2S5g!#Ca/h!#5X^i!#5Xif!#5X0iO2S5j!#5X1k!}/'!yJ,g!#5X<N!#Dn$5W!#Dn/cYQ5RQ5U!#5Z:fQ!tJ%lO2S5m!#5X+n!#5X25Q!#4k%5UO2S5o!v}%pQ!sP85!$`+$5qQ5n!#6,%5q!#5m+qQ5qO3eQ5pg01e1Q5TQ5QO2O6!#6#25RO2Q!t:%Q5>!t$$o!#6#,!uP%3S5rg01fS!u`'!#5~+rQ5q!#5~>!{C8!zC3MfiQ1pO2!#84-!~x7dO4S5s!~{$!yy&!x0@!#69<!#]D-!#6<4!s>-4K!#6&+t!#6=4u!s95v!#6P&v!#6P$wg01gm!#6R+!#]&-!sf$!#6R+!sA0t!sA1!#^'&4RO2O3O4S5x!#E+6s!#@g<!~545m!{t0!vm0!#6j2BQ!#6b0y!|>7!#6b0wO2S5z!#6b2aO2Q5z!#6b3w!#6bAx!#6b'{!#6b/wO1Q5{!#E:f!zE$j!zEG!sf&!#7-3>!#T<4|!#7-Pj!#7-/}Q!#RI&!#6K\j!#6Kh!#8J$3vO2S5~!#6V/60!t-0O4S61!}I'!y;,h!#6S<gQ5jO3Q5m!#6S/hYQ5mQ1NQ12Q1wO1S62Q3eQ6!wb+Q3f!s4-!|y$6!$$~$!$-h5j2S64Q2HQ1hQ5~Q60O2S65!#?10!s%~!s%N2^!#3X2!s$uS66!{J/S67O2S68!#:8&!$-g%2HQ5lQ3yO2Q!$-o164!$-l/2Q!sb+C!#I//!w9%5lQ!t>1O2S69O!$/2&5mO2S6!wk$RQ5lO1!#9Q'!sk+6:!t<19O3e!#X3$l1S6;Q5mg01l]!x}$:Q63O3S6<O3S6=g01mHQ5mQ!y1$!t#'6=Q69!#IR?!}m=5}!|5965O2S6>!#6O3!{s@!#X7N!sG'!#p\36?!xN5@!#9z%6@!|#%Ag01ncQ6;!#9_5!sf$2O3Q4TQ63O4S6B!#9O6!v1O68!u~=!#9O2!{\%>O1S6C!u9+2S6D!#3B6!#9W/6AO2S6E!#9W2yO2Q6E!#9W26A!#9W@!uk$O4O2S6F!#9W-!s^$6F!#9Wkk!#9W^?!#9W2!#9TPk!#Q9/!#9Qck!#9Qn!#Ju'!s|&S6G!#9]0H!#9]1!ye&!y>-i!#9Z86;Q6>Q6<O3Q68f0O5g01oOS6I!xe$7Q1IfjO1g01okfjfgO2O!$'0%!s@&Q67O3!$?$&Ifk!$?#$!$FQ-!xuVl!xu_@!xual!xu/!w_7f0O2S6JO2S6K!}}2!y@Yl!y@o4<!vW01!y-Dj!$Gz-!#:E$g021Ifk!#Z3$!$f8'P!xN&O!$t4$!xZ&!$Je%!$t4'!s=%2!$xd6!sh%l!sh-l!sh9l!sh/!ybcm!yb_A!ybam!ybCQ1Ifm!wk4!ya]m!#3{w!s|'!ymOk!ym/!$hn+!xq$n!xq-n!xq9o!xq0!#d|'!w_+D!$VU$6LO2S6M!#tJ0!%;r62h!#>?-N!s,%O!#ts%6O!#>F$PO2S6QO!#GJ'<Q1>O1S6RQ2cQ6Rg022hS6SQ1Lfof0Q1XO!$#i$>g023hS6Tfof0g024lS6UQ1XQ1NQ4Ig025iS6V!x`,qO1O2S6W!#7r&X!|6$2A!t=&Y!$zL,100!t1%Q6Tfog026QS6ZQ1hfEg027^S6[Q1XO1S6\!#8W$]g028>S6^Q6WO1S6_O3S6`O2!#YO'6a!#X}26LQ6!$zh$6ag029LS6b!w#$Q2u!$Y_$6cO3!#8D&hfDQ!$Yo%!s`$cO2!#8O+hfE!sC$S6d!#G=%!v['Q!vV%pQ6J!vW-Q6T!s9%!vN-Q!vI/r!vI%!$Ti%!vF$!v>=pQ!v9%FQ!v+%Q6^Q6eO1S6fO3S6gO2S6h!#HZ'3_Q2~Q1=O1S6iQ6_Q6i!u#8!z2+F!uQ$O2S6j!u95jf0!tl96hO3i2J1l!tE$J!tE$cQ3NQ2c!t=/f!u>1jQ!u&%k!sy;!#KS%2k!y2'!tv&6dO2S6lQ!xg%m!|e&>Q6`Q6m!wo&>Q6gQ1>!tM&!tE$f0O2!tO,q!vg&G!vg-!wY+s!~`&3O2O3i2K1o!tZ$KQ2k!vU$hO2Q6kf0O!$ad$H!vg&oQ6l!vU$g029o!|R%E!%%r8!|-$!%%r9!sB&S6n!%%u7!sa+!%%u-S6oQ1XQ6n!s+$lfO!$-w%1SO1!uk$SQ6nO2S6p!vM&!sA%g02;OQ!sb$O2Q6pO3eQ2kg02<cS6q!$Qq$6r!vd$qQ1Xg02=BS6sQ6nO1!sR%Q1;Q6]!#bU'6lQ6]O3eO<O6Q6Xg02>T!}]$O6Q1h!|L%!#5,$t!|f$!vb-!#9O+N!xT$MO2!}k'5>!}x+6g02?nS6u!sJ%!$$k+6PO3S6vO3S6wg02@SS6xQ6MQ3d!sA$!#Ob$6Rg02A!wa$nQ6w!vK$!}M:p!}M%y!}M&5S6z!yT,n!yT&D!}=/y!yH%S6{!v9$!z8$6zQ6{Q6R!#dLbq!#=y[6tO2S6|!#=uYq!#=u=6W!#=iiq!#=iwq!#=iES6}!#=l2o!#TJA3!s24!#gt7!s5-6NO1S6~!#=4,70O1!s$AS71!#Tp%71O2O3S72g02CLS73g02D8!$,l+2QO1S74!#T}+!t'$!#gy8!tS$2O3Q6PO4S75!#U=%!u{&!wV&!#?B,!#T?/76!vB'Q6!$ht,S7!#TC072O2S78!#TC16DO2Q78!#TC272!#TC@!tq$O4O2S79!#TC-!s^$79O3dg02DdS7:Q1L!tb'foQ!~}&|Q6vO3!~D$XQ6`Q1>Q4{Q3Tg02FDS7;Q1>O2S7<Q3VQ!s4$g02FmS7=!}YWr!#HT^F!#HT`r!}]?e!}]jr!}]xr!}]F!}Z%!xB%D!ss'WO2S7>O3!zT'O5f0O4O2i2L1xpB012L!#ZG%77O2S7?f0g02GVS7@Q7?O1O;g02HmS7AQ2~!#;o$6oO2!s3+!$ms%pO2S7Bg02J@S7C!sD'fFf0Q6[g02KQS7Df!~/$S7EQ1pO5g02LhQ1LfqfGf1fQ!s8$NBS7F!$Yx+G!#J=%hfGQ6[Q!%hk9Q1[!~x5GO1S7HO2!$Z[%O1!%52,!%L4$!s~$HQ!sK-S7IeQ7Ig02ORS7JQ1Lfs!#:b%I!#:b%S7K!%E4+1If!#tH$1S7Lflg02Q2S7Mg02QNS7N!sf$fIf!|j$!#@L0!s]+OQ6sQ7LO1fS!#?s47O!xS$2kQ6q!sN$O!s]$:O7Q1fQ1LQ6TfsQ7Kg02RkS7P!so$O3O2g02T>S7QQ1LftfJf4!tP5v!tP'R!uF0!s=+SfT!t_6!%HU$6rQ7MO;!%FI$Q6Tft!vD&J!#>$&7PQ7SO1O3fJg02UXS7T!tS%7SO3O4Q!ye-7Tf5!tm/Q1Ifw!{I&3!z$-7BQ!yp-Lf0Q!y_&Q!w8$VmS7UfMQ1pQ3WO3S7VeQ7Vg02X=S7W!$o9%1hfN!tq$S7XO2S7Y!s>/!|:%Z!v\$XhS7[Q!$b\%@Q10f!$p3$L!s4%Q10g02YMS7\Q1@f1!$u@$i2M1y!sM$M!sS%S7]Q2E!%#0$Q1!%0+%7^Q7XQ7Zg02YkS7_!t4'!s%/h!t@0!s19h!sS&!t%$g02ZQ!tg+[4Q1h!td&!~J$N1m!s]$Ni2O1n!s1$OS7`fNfN!sf%fNO2S7aQ6\Q3Wg02[XS7bQ6q!tb,6[!}8$!tZ86q!uW&6[!~B$2!uu'cQ1XQ3W!sD&!w#%dO<S7eOBO<g02\=S7f!}N,!tT$g!}Q&N!}Q$S7h!}T$S7i!#\2$!sF-1p!}q-jg02\dS7kQ7gQ7i!sN0!u+-pO1S7lO2S7m!sa$g02]MS7n!s\$gQ2kp-0Q7gO2Q2G!s1%Q7gO3eO3Q!y$=7]Q7hQ7mQ!x=_!wV&7aQ7HQ7lQ!wGN7cQ7GQ1pQ7BO<S7oOBQ3yQ3y!w?'!v^$p!#Th%!s@$O3eS7qO<O6f5O4Q7jQ3xQ3zQ3{Q3|!$k@&!%<?$!$w%+1Q10f1O2S7r!$v1B!$nW949!$o>:3O6S7sO7S7t!$tvO!%9$0!yy%uO3S7v!$u+'!$nPED!ui'!zH'0O2!u`%w!#3%+1!t,&x!${^/!$ln$D!$l\%hfR!zU,fRf3O3!$l7,;!$l=$i2P3HB0!s3$PO4Q7YQ3_!#PK$!s+$@!#Ol%P!#4Z%y!|g+!$}'%012OQ!#5+$!sP%O!sP&z!s-&{!xb&|!sI/!u4%}!s-&~!#zS$!{;A{Q7~!{;bQ7zQ7}!|$cO!#T[%0fOO2S80!#4X$Q7eOB!s1/!{\%7pO<Q7f!x$&7zO!%&H&7}O2S81!ukA!#7X$7^Q7z!vV%!sH-3WO1S82O2!uFg!u<%82!u1$O<f0O4Q81Q!#5g-PO2S83!yp&P!#5g$84!xK%85!#5g$!sF-!#5g-86Q7kQ83Q85!sI/7lO2S87!xk&n!sG$3!#5M%83!#5M'!s=$!#5ME84Q87!v'cPfP!xK&PO2!#5T&!#4s+!#4V%7O4Q86!#4VE!#4L[7s!%EuO1pO2S88O3Q42Q!${N,S89!%FmN7vQ7u!sk3!#4cPf1!xN&0!xq1:!~]&7x!#f%$3y!#4i<2EfTO2fT!#4a8!#4Z$i2Q4dHa!#4h$QO4Q7|eg02^3S8;Q1=!#aU/{O1O2S8<O1O2g02^SQ!s2$6!ta'zQ6[Q!s]%7PQ2e!sE%!#LI%!{H&=eQ8=!#:c%7!zo$F!#:c%7y!{5%3WO2O3O1!w7$UO1S8>Q1<!s1&?g02_hS8!#7>%6\O2S8A!tF3!u$+!#UN$!tR&S8BfRg02aBS8CQ4XQ!#9T&8D!s4&2!w%$EQ2A!xN%!s-'8>O5S8Ff3f2g02bSS8G!u'&8A!tW%!sn%HO3Q1?!sA&1hQ8AQ8BO2S8I!sL%!%FQ$S8J!sL$o!s+&2oO2S8KO2S8LO2f1Q8GQ8JQ8Lg02bnS8M!st,!#kd&8H!t@&N!#:>%hQ3W!vX%2S8Og02cLS8PQ!}p-f!uc%!y}$I!th$Hf1O6Q!#~M$8OQ8NQ6b!uA$Q3WO3O4O6Q8GQ2oQ8KQ7M!s2&2oQ7MQ7MO4S8QO4S8RO4O4g02ciS8SfR!t$$IQ8FO4eO7g02e9S8T!v$%fR!s>$!#JI-1^!#Q04PO2!#J6,Q1Q!#J7%PO5!#8Q%!#;E$U!xm&U!xm;p+01B!xp1VO2S8W!#6%$!so-!vv$8V!zd+X!#5yAW!s`+8!w8$Y!sJ/8VO1S8Z!#9HcQ8UQ8Y!#70bUfU!#70%UO2!#:<,Q8VQ8Z!w:&!t|$!{8&VQ8ZO3e!#7R/f5O4Q8X!#<p+1hfV!wE&[O2S8\!s>/!zF']!#=+I8[!s^%!#<tfVfV!ue&V!ue0O<!#9d$]!#<{/!|R$^!#6h%W!#<{%_!xs&`!#<{%!sF,!#8m$a!#73'bQ7kQ8^Q8`!sL/!#<~$c!#<~+^Q8^!#<~&^!#<~+^Q8^!#<~F_Q8c!v5cWf!#Nq%fW!#<~=>O4Q8bg02fMS8d!|b<E!|b'S8eO2S8fO1!xm&6[Q8f!#8<$!#=j/!%DQ0!s%+!%C}7YO2S8g!s:&40!s/%g02g!%h8$2g!vK$20O2Q3}O3!%E',!sl/TQ1U!#:M$hQ2z!&De&!%EG'!%b7&!%D{>1Q10f5O2f6!%DF+S8if2Q33O4f1!sT66!sT3jf6!sA&4O2S8kO4!%E2E!#?G?A!%^u,!s+%!%a?'5O1S8!z;$mQ3CO3Q!%an%!%ac'6O2S8n!%y,$!%EMe!tM$8m!%>?&JO2S8o!#A,$!t?&wO2S8p!t;J!#Po:!#Pl88O6S8q!tpA8nQ!%H;'1FO2S8r!%D_+!uq`!uU%CO2S8sQ42g02hDS8t!sB$>Q48O3S8u!w'g8pQ42Q8s!sr3!%H?8!vK;9!%GvC!ya%AQ8!u1$v!tC$u!%CN1!%CRRR4__x4!s4$Ri2S4__x5!s4$Si2T4__x!s\%T!s+$D!s+$E!#33;2!%CJ%!#<g$5!%e%$8wQ3RO2O!#L{&6!zD$f!$9R$f8Q1@f6!xh$O2!s2&Mf3!#mH%!s7$f7O2Q2Vf<!sg+!#82$xQ1Mf5!%HU$8!%Cr<!%C~BR!s+$S!s+$T!%D85hQ1Q!t3$!%bn$@!#l|&p+01IO2p,1T!s1$p,2lo!&EV&f\Q1Of[frp+01Fp,4HLO2p,3HLOO=!#WA6U4cstr!s4$U!#Il$!#Id$i2V4dHl!#Ir$Vg02hgfUQ1p!tc&4S8zeQ8zg02j6S8{Q1Lp+01AQ8[!#8c5C!#8c+|Q3WQ1Qf2Q1PQ7dg02kQS8}Q8\!#<h%1hQ8[!#C<+8|!#JA$S8!#Wh$S90Q8SfVQ8[Q8~Q8FO4S91O2S92f3O3Q8}Q90Q91g02klS93Q8\Q!sA%O3f1f}g02lGS94fV!uC+!#FT$f0Q3OO8O>!#i^'!uG%6ZQ8[O1Q8|O3!u/$O4Q8G!#IA-f!#H+$S95Q95O3S96!sD,8aQ8aO3S97Q8KO2S98O2Q2oQ8GQ96Q98!#BB%95O2!s:$7Q8K!#BV&aO2Q8QO4O4Q7MO4g02m\S99fWQ1RQ3UQ!%iT'95Q8aO4Q3XO3Q1Rg02nmS9:g030?Q!#L/'!z{$9;!#L/2!%iv$9:O1O3S9<O3S9=eQ9=g031QS9>!t;31hfX!#K2&!&$f&!tI%S9?!x[$!s'$!sD%6\O2S9@Q8efXQ8FQ9<f5f0fUQ3OO<Q1bQ!sY&!w4&CQ6ZQ9@O1Q8eO3O3!#II/Y!st&A!#II>F!#II/9BO2S9C!#II1Y!u5%9B!#II&9D!#BD@9C!s`+82O2S9E!sJ/9BO1S9F!#IId9AQ9E!#CSbYfY!#CS%Y!#II09BQ9F!z,'F!#II'!s=$!#II39O4Q9D!#II/Z!wE&G!#_E'!s;$!#IF%9H!#IFI9G!s^%!#IFfZf!#Kj%fZ!#IF2;O4Q9H!#IF/[O2S9I!#7r%[!#IF$9J!xp&K!#IF$!sF-!#YP-9LQ7kQ9IQ9K!sI/7lO2S9M!#IC'9IQ9I!#IC%9I!#IC'!s=$!#ICE9JQ9M!v2c[f[!v2&[!#IC=BO4Q9LQ!#I>=I!#7Y'9NO2S9O!#I>-9O!#I>5!u,7RQ2qg032jS9P!#HR0ZO2S9QQ2zO3!#I\,zQ40!#HV%S9RO!%f|&!sc,t!s+$vQ9QO3!sc58g!sc&!#I=-!#I?98if2!%fw,!sC'8jf3Q!#HZx>Q3CO3S9S!#HJ+8m!#H?p3>Q!#H4&!#DE4!%bgt!$ic'9T!tA$mO!%d[F8m!sS$!#H=i!#I>$!#H,%FQ48!vni8s!s}$n!#H&J!t1V9SQ42!&/Z,!t^Av!#uV51!&jt:BQ!&j,&!$/M/9U!${,$!w>'8q!#I5X!s+$R!s+$S!s+$!#Hu&!#HlE!&4/%9V!&'W%5O2!#Hs,1!#Hs$4O!%e@'!yz%f7!#Hc$7!#I$,7Q8!#=n$f7f8O!%w:&1@Q8w!%ep$@Q8xQ1hf5Q!uo$2O2f;!#H{lf0!t@,1Qf`!#?I&f`!$:S%OO2O2g033VS9WO2p+01M!#H{/Q1Of`p,1Tf_fvp+01J!#I#0<!#I#4!#Hw4!#Ho$!tY-zfY!tY+Y!#C|%X!&i8&9UO2S9Y!va$!u4/!sY&9X!u,&Q9!#=n%ZeQ9Zeg0343!#D83zQ9YO4!s=4QQ1O!#DA%O3S9[!tT%3eg035FQ!s6+S9\eQ9\g036US9]Q9[p,2m0p+01EQ9G!#:25G!#:2+^fZQ8Ff7p+01@g037mS9_Q9[fZ!$21$!#IG'7O:Q1b!t''!#E>%EQ6ZQ9GO1Q9^O3O3g039BS9`!#L4%F!s'$!$4S%[!$7q&9a!ta6H!ta,bfWO6!&2>$!sf&!t:$FQ9aQ9bO3O3Q!t0%!u\'G!t0&\!t0+cQ9Np+01A!so+!u'-GQ!sF$!t~&:ZS9!t9'H!&z{&Q1hf]!#C-%e!t|6J!t|,ff]Q8Ff:p+01DO:Q1`!#Lc+H!v=$eO1Q9fO!&|$,!sE&I!u-&^!$7e,!t72K!#HU'3Q1>!$Nd^p+01LQ!$D4]_!#qp$9gO2S9h!$D:X!tS$O!$ekD!sN%1O2!$DLh!su+S9i!$DRr!ty/!$O4?9jp,1FQ!$Kp+f0!$O4P!$O=1!$O443Q2:O1S9k!#:H-l!#:]4!s$1S9m!$O4%9mO2O3S9nQ73g03<0!$Nd%!$O#-!sv$!%nI/9kO1S9o!sI&9o!sD'3dQ2E!$f`%!&<4%9pO4S9q!$O@%!v/&!wk&!#<p,!&{Z/9r!$O@+Tf0!|A&_Q6[Q1[O1S9sO2S9tO1g03<\S9uQ9i!#T1$v!$On,9wQ!$On-9nO2S9x!$On176O2Q9x!$On29n!$On@!uG$O4O2S9y!$On-!s^$9yO3dQ!$Oi00!$JM%9h!$[h+9p!#83$zQ1[Q6UQ1[!$\Y%9i!#9=$v!$P/%!$Ow,Q!$OrWp+01M!~g_`!$Ou_!tM$!~aJM!~aq!su$S9{!~awM!~aF!$P8,76Q!$P,6!#Q8%!$P$$9wO2S9|g03=jQ1Lf0f_fC!y/$!$eI-!#4-+1S9}Q9zQ9ifDQ2!$Jb29}!t^$!$LC$1[O2S9~g03?J!sY$gQ9tQ8MQ1;Q9z!wx,9g!$Gc$:0O2S:1Q9h!sK6!zf&hO!&GT%2Q:1Q6xQ9hQ3d!{?$Q5>!sq'O6Q!$%i%!vp&O1Q:0!~1%1h!vt$!sj$S:2!$%l%:2Q:0Q6bf_!sD&3O4O6O6g03@g!s;%1!#TY%!#:@$:3O4O5O<Q7@Q9|O1O;fG!#Wd+_!#CZ'_!$Q:/:4eQ:4Q!$Q5$1!#3m%`Q9s!vx$:5Q1\Q9{O1S:6fFQ7MQ!$Pw$1f`fD!w[8!y$%1S:7Q6sQ:6O1fE!w]5:7!w]-6sQ:7!s]$!$Pz/1Q:5Q7P!sj$O3O2Q!$Pp$2fafE!tI8N!tI'8!&ph+!ze%!s@+9fF!t[68!#3r$~!$Pv12!v,&a!v,&!t[$9O1O3faQ7T!tT%:9!$Pq5F!tn/!tR&!$ST$!$Pt>c!$Pt/Q7UfdQ1pQ22O3S::eQ::Q!$Pj-e!te$S:;O2S:<!s>/!x~%=!$BNB!#_;':;Q:=!#\$bef!$n:$0feO2S:>Q9sQ22!$JvQ1[Q22Q:3O<S:?OB!$B7%!{''!t#$@!{-&e!#_i$:A!#_i$:B!#OZ$!sF-!#_i-:CQ7kQ:@Q:B!sI/7lO2S:D!#_i':@Q:@!#_i%:@!#_i'!s=$!#_iE:AQ:D!vgg:>!#_b;5O4Q:C!$@#g!$LkQLO!$>mU!$LA'3S!$L7?!%V&$S:!&I@$fi!$>W>O4Q:<!$L3&[!$L3/g!{{&F!$L3Cf!sP&G!s-&H!y^&I!sI/!|X%J!s-&K!y>&!xq@HQ:K!#l9b:GQ:J!y^cfff!}G&fO2S:L!}G&:?OB!s1/!$L36:!#kl+:JO2S:M!#3PJG!vV%!sH-22O1S:N!#kudfffQ!u<%:N!u1$!$L3%:M!#3'/gO2S:O!yl&g!#3'%P!xK&Q!#3'%!sF,!#3'/RQ7kQ:OQ:Q!sI/!#3'$S!#3'+OQ:O!#3'&O!#3'+OQ:O!#3'FPQ:S!v'cgfg!xK&gO!$L3@:R!#32g!$K+P3LQ3K!$K+^!$Jk'3S!}3$!}|&!$Jk;kO2fk!#3:>!#^+$O4Q:Ie!#nt%9u!#=7/SO1O2S:TO1O2g03B=Q!s2$!$Ja&:G!#y//1\!sE%!#Fr%!yv&UeQ:!$@b%Q:FO!$Ja,:F!yc%!$H6$O1Q8>Q8?Q!$JL$i!#42%V!t13!tn/V!t:&!#@Y%WfiQ8CQ8EQ!#}'4!$J4$:Xf3f2Q!$J/':V!t:%!#4{$Y!$J/1:VQ:WO2S:ZQ:EO3S:[Q!$Ij+!s3$Q!$Ie':V!w[%1hQ:Y!sv&\!#7l%!#FL$2!|_%]Q!$I`322!$I`':VQ:Y!$I`,:]Q:\Q6b!tr$Q22!$I`&RO4O4Q8Sfi!sY$ZQ:XO4eO7Q8T!u,%fi!s9$Q8{Q1Lf;Q1hfj!vq&^!vh6W!vh'S:!#Go$QfFQ1PQ:3Q8}!#5N&^O2S:`!$,++:^!wc,:_!xd%S:!$BO$S:bQ8SfjQ:^Q:a!tZ$S:cO2S:df0!$,+$:bQ:cQ93Q:`Q!s<%O3fEfCQ94fj!$+z+!un$fD!$+z2f;Q6ZQ:^O1Q:_!$+w$F!$+w4k!$+w$:eQ:eO3S:f!sD2!#<P$gQ:gO3S:h!$,%$:i!$,%':fQ:i!z|'e!$,%$!sM$!s:'g!$,%0Q99fk!#f>2:eQ:g!$+|&9<O3S:jeQ:jQ!$+:7l!$+:'l!$+:/:k!wo$f=!sA%!x:%l!x:6Y!x:,mflQ:XQ9<f2f0fC!$+S'!sr&Q6Tf=!ve$lO1Q:m!#e%$!#g_'f>Q1hfm!t9&n!t96Z!t9,ofmQ!|m$BQ!#g^$m!#Hx$Q22!tG%!#g^3f>!tI$nO1Q:o!#fL,+01Yf?!#K0%n!#N7'p!tN6[!tN,qfB!#gS-YQ6Tf?Q:pQ:q!#gP1f@!t&&o!t&+r!t&6\!t&,s!t&-!u3'@Q:rQ:s!t&%dQ1LfA!#g[-p!vT&t!t$6]!t$,ufpQ:Xf6fB!#gX,fA!v7$tO1Q:u!#gU1fB!u3&q!#NA,!t-2^!#5m'3Q1>!%HC5r!#4O%vO2S:w!%HC/20!#`8&0O2O3S:xO2S:yO!%xC7fs!#`=0Q!#b%':zO2S:{O2S:|!%F0':}!%F02:vQ:y!#V$$}Q6b!tg$Q20!%E{-rQ!sr%~!sV&!tf%!%E~%:{Q!#ue%;Q6J!tf,t!s[%;!sR$!tL$!%f1&:|!$0w%;Q:|Q:|O3eQ!#FY$s!v3%;1!t1$!%=I<:wO2!u+'5>!u9+!%y@&:w!#`Z+:xO3S;2O3S;3Q5BQ:wQ3d!s<$!%e{';!&X;&:~!w&$!%<1ap+01`!#`bBS;!#`e<;1O2S;5!#`a\`!#`aI`!ti%!#^V'S;6!#`da!sx3!#`ak!t#'!#`a<S;7!#`d%!#ht+f1!%ivM!#l+0!s>9!%<J-;8O!#l&/O1S;9!s95:!#l?%;:!~'$;;!&4e/!#l=-!sd$!#l=+!sA08!sA&:xO4S;<!&4j;!ym8:!%Bs0!xT'!vO+!'hy%!vO0!%ix1;;O2S;=!#kk19rO2Q;=!#kk2;;!#kk@!u6$O4O2S;>!#kk-!s^$;>!%ixjp+01a!#j{O56!}%[a!}%&S;?!}+Ca!zy4!}%`a!}%{a!}%D!yU52!%|k;;5Q;!{#$|f0O5!#HL,!$]i1!$:j&8h!$:j'!$\n9!$:%aF!$:%+!$9s-3AO3O3S;@!$6-3!#PnE!st5!s>%AQ9TO!$_4$3KO3!$;K,F!$4c%:z!$43-!$3|M!vh,!$3X$2Q1hQ!$3N'!{X%!#=a+Q1hQ!';\&Q!'7f'!|$,!#MV%f3!t_&!$2]:f0ft!y:$p,1TfsO!ts%:!t60!'9T&Q1h!#;Y%!t95:{!#?-'!s[8!&pn,S;A!tq-!%o}bp+01b!~z2S;B!~}A6K!~}[b!~}+C!~}Cb!~}qb!~}{b!~}V3!%p-4!x9$!#[>=!}+@!|u$48!$>@+9TO3S;D!|q0!sK+>O3!$A@/!|r@!|`+!x3%Q!$=;$!yA,E!#Vg$!%M+$0!#BO&3!|9%f0!v@&!{}1!so$;AO2Q;?!{^,!t,&!zP&!t0,F!{Nkc!{N4G!{NA!sl3!}M4c!ss/!'qY-O!#F2C6K!{c?c!{cqc!{c{c!{c7S;I!{fB4!{fq!$IV$;DQ88!{X/!$jt'!s=$9T!{XUMQ;E!yK&hQ1M!%/y&!ud,!{N0c!{N3MQ;F!sX%;B!{N,MQ;!'wF$!{<T!%~Z%!zjY!'DT,S;J!zjP!t&0!}s%JO!#MlCd!{&qd!{&{d!#7gU5!{#5p+01Yf4Q;I!xF$!$Kf/0O2Q1@f!$sR$O2S;Kg03CRf1p+01eO2g03D2S;L!#@J%!s=&3S;Mg03DRS;NQ;!'wk$!sJ+2p+01fO3S;OQ;NQ;OO1Q2`f8Q!'vJ%3!'vJ'3O1!'t1$Q2df3!x|&g!#?l-S;PQ1If3!'u+&3!'tK2!sf&;PQ1J!sM&cs!sM5O5f!#B]&3!t3$O3S;Q!&@'$p+01h!sk$KQ2`f;!tv'!zM$R!ty&1!ty/1!ty&j!zw/SO2S;TQ1If1!t|'1!t|;TQ1J!sM&cs!sM5O5i2W2Hj!}y$Wi2X1j!x8$X!x'1!u/$!x-$!u9&!$Pq$!%vq/!uF,!u#$!wA'!s3%!uI&f0!{~&j!u/&!s2&!u27f0!zZ&!sR%!$/g$!sR4O!$uj$2!#3_$f|!z6$KQ1Lf;f0!%u\7!sm&O!%u_4!tj,O!'xT4!t[,O!'xU6!{e$fJ!#3z-p+01iO2O2f{O6Q2`f:!v>-i!v>/iO1!tJ&!s0$J!s0&O5eQ2d!s3$!xu&i!xu/UO2S;VQ93!#Ss%;VQ3NO3Q2D!tw$Q;!$$]'!s9&iQ;U!#Si$2c!t#&!sL%!s^$!sQ%g03Dk!sS-!#Bp^>Q3JQ;D!#9gLDf0Q;E!u+$!#9G'j!#9G&O4O!sR%Wf4f0f3O7i2Y1e!s9$Yf0O1!~a$Q!zk%df4!'>m$`p+01f!|w'4!~o+4O1Q1Hp!{4%!+&>%4O4!s:,!+&A%4!+&A$3EKS;Wf5!x%&g03EmS;XQ2D!s:+!|'&if5O2Q2d!s>+S;YO3Q2df6!uE%2S;Z!wu$!sd$7p+01k!sd+k!$|A$!u+$k!u+'9O2S;[!u/&9!|Z+1Q1If9!~`'9!|T:1Q1J!sL&cs!sL5O5!x~%f!u&$:!y~&n!y~/\O2S;]O3i2Z2C!#30$Zf1Q2Df8p+01l!u#-!tt0!tl%!tM&O5Q;Wf:Q!st%^!ut&!s6%Q1@Q;\f:O2Q;]O3S;_Q2df;!tZ&o!#7L0`!vZ,<!sH%2!#HZ/aO2S;b!sy$af<O2S;c!{X&3Nf1O3!u0%=!sa&1!sa/dO2S;e!{V4!$iy%!{['g03FQS;f!{`4g03G5S;g!s?8YS;hO5S;iQ;iO6!{r;!tx+!}H$f!%#B$:i2[2H!$&;$[!{O$1@Q;df=O2S;j!$b0,!%\M2!s<$!s+62!$lF/!s2-S;k!sA2!sX%!s8&f2Q7rO4S;lO!#Yfa!#Eq$s!#Na%mQ42!'OA+!$hc_44Q3J!%1g6!%1P84O6S;n!$fYO!$fA-@Q;Ef1O2Q2Df2f1O2f4!$dX?D!#>Y$!#;z%fO3f?p+023f1f6O!t?%:!xU,n2002122!}d&11000!s'$i2\2b!y2%\!s+$!#_D$Z!s+$H!y8&!}Q$!$ft$!}S6!#3:'!~u+O5Q;^Q;_Q!|p+;bQ!|J+2f!|J&;e!$u'9!z;>!yU,;k!yl$!yWe!'wf&8!'Nr$;oQ3JQ;mO!$o>k;o!srIg03H9S;p!t6U;oQ3?!zi,O6!t8+!zP%!zRY2Df1Q!#W7$@f1!'u5+f3f2O3Q9W!zY%f5!$lGE!zm,2f!#4?$Ap+025f3f8f=!#w6%!$471!#4R';j!#6GBQ!#6B8H]!vS5!#6:$qQ;q!#6:C2f!|h%0!|]L!|W?!s[<f2!#?~%!s_&!#Bb&YQ2df5Q;U!#{\&2cQ!#>-$2`f<!#=h&7!#?n'7!#GA/f7!}Q'7!#G;=!sL&cs!sL5!#G5&g03IAQ1L!$-N5!%h~%;r!s3%1pO2S;s!$-T&;tp+0!+e4$!'xb,6!#<j$u!#Gw7f6!#Gt8!#KH%ZQ1If6!uN'6!u$3S;v!#H<6!sc,J!sc&cs!sc7w!#H\4S;xf1f@f>Q7WQ1?Q!+[0$1hQ;u!$Ab$;yQ;rO2S;zQ1@Q;sQ;uO2S;{O2S;|!%[W$;}!s`3!vF%~!s`%<0Q!sU$<1!sU$Q7kQ!s`$Q!s7$g03J`Q;zQ;{Q!sP$!$Ad@;yQ;!%m'c;uQ;u!$4s%;u!$Ag$1p!$Ag$;rQ;r!sB'rO2O<Q7\Q;{O1O6Q7\Q2o!s0$!#7~,!tS1!%,8&3~Q!%,I7y!#qW$!sB%!%,'A!#8Z+!%+|%kf4!'lu133!#8lD!#6oV!%,G$!'fO'!#6o,!#s:n4!#Ox%!#?f1!%,095!tGV!tA$;@Q!%jH&!#sD'7u!#`l,!#tPEF!si+!#u8'O7Q!#F?5Q3:O5!'nN%!%%9Q!y]-0Q4;!#9w'!#:4&Q!#t3$!%Jf&!}&-!s%$f2!+0Q-3O2O2S<2!#bm&f4!%;d%!sY%f4!s?%<!#s[%o!%$Y3!%$G7!#Pv$mp+01Af9p,1T!#Nz$@!#;$6O4Q;}e!~{36[Q7DQ;xO1O1S<3O2!|v$Q;{!tU&eg03KHQ;tQ;uQ<3O3eO:!#[H/6!#8_'6O1Q;vQ;w!#UT$f6Q;S!$4m-!s+$Zi2]3Hn!#R[$]f0O1i2^1sn200112^!#:I$12Y1112O!sX$^Q2`f6Q!#\T/1H!#My%e!#Lt,<4!#Rn'1O4Q1HQ<4!#Rl'1O4O5!tD%W!s+$XQ1Gf4p!+wG-Q;HQ!+w3/;HQ!+w3,ef;f5f8f6fEO8Q;G!$7?,;C!s3/0!s3,OBi2_3sfE!s5$_!s+$1i2`2ST!s2$`i2a2WM!s2$ai2b3WMb!s3$bi2c2M!%+<$ci2d3MU!s?%di2e3dWD!s3$ei2f2FR!s2$fi2g3dSC!s3$gi2h9diet_hull!s9$hi2i3dHd!s3$ii2j3dH!s@%ji2k3dHa!s3$ki2l3zh!tm%li2m4zhS!#>o$mi2n4zhL!'m;$ni2o2C!xD%oi2p2MI!s2$pi2q2HB!s2$qOBi2r2m!sf%!%PY$`!s+$!t;%!uI%ci2s3zh!se%s!s+$!tt%e!s+$fi2t3zh!uh%ti2u3zhS!s3$ui2v4zhL!t,%v!s+$g!s+$!+9b$i!s+$j!s+$k!s+$li2w4zhS!#Aq$wi2x4zhL!s4%x!s+$o!s+$!+=%$qi2y3zh!uB%y!tA'z3zhL!s3$zO!sA%_i2{2_H!yn${i2|3HMC!s3$|!&69$!{D$00001012!#>D%!s_$HQ!'%\'6GQ6HO2!&}Q1!y`/!t9%!s-Ci2}3Hz!+7}$}i2~2!s2&~!tY712L!tY'!+oUaf4!#nN%!'pC2`!s;%!'p=,!$>T$O!+88g`O1O!+889!$;r%O2f_!+Qg9^!#lu-!z&%!|r&!w9%i302EQpB2130i311!s1%1i322RspB0132i332Rm!s2$3!xZ?0!su$42Rc!sR$4!sR+1!y-9i352C!{w$!+A%$3!#GD${i363HCS!sk$6!ysD!+W9lKO!#sx+!xP3K!xP4K!xPnK!xP=K!xP+J!xP:I!xP0i373HT!vh$37i383HT4!s3$8!x%E93HT3!sS$9!x&?!sS%:3HT2!sS$:!sSE;3HT1!sS$;!y+E<1K!sQ$!#Qf$p!s+$!+Vf$!yo$2`!s+$fi3=3FAM!sQ$=i3>4Hi3!t2%>!sG$Ni3?3t5'!s9$?i3@1i!s1$@o").
Qed.

Lemma ic_loop : forall (k : nat) (i : Z) (t3 t4 t5 : word) (m : mem),
  i = (31 - Z.of_nat k)%Z -> (1 <= i)%Z ->
  icache m T cnt (mix i MaxCount mc) (mix i ClassSize cs) ->
  rw_cells bsegs m (bv_unsigned sp - 32) [CB 8 junk; C8 s1; C8 s0o; C8 ra] ->
  stk bsegs m lo (bv_unsigned sp - 32) ->
  munch ic_W m0 m -> wmono bsegs m0 m -> mem_inv bsegs m ->
  evt bsegs ic_post
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp (Z_to_bv 64 16) (Z_to_bv 64 17) (Z_to_bv 64 512) (Z_to_bv 64 P) s1
             (Z_to_bv 64 (cacheT T)) (Z_to_bv 64 (T + 208 + 80 * i + 8)) (Z_to_bv 64 INST) (Z_to_bv 64 (32 * i)) (Z_to_bv 64 c)
             (Z_to_bv 64 (i - 16)) (Z_to_bv 64 15) (Z_to_bv 64 1024) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ic_head) fc None m (seg_rom bsegs)).
Proof.
  induction k as [|k IH]; intros i t3 t4 t5 m Ei Hi FAM FR ST MU WM MI;
    pose proof HT as (HT1 & HT2 & HT3 & HT4 & HT5); unfold kHighShadowEnd in *; unfold ic_head.
  -
    cbn [Z.of_nat] in Ei. replace i with 31%Z in * by lia. clear Ei Hi.
    zhide.
    zstep. ifTw.
    do 4 zstep. rewrite v_divuw_small by lia. ifFw.
    do 3 zstep.
    replace (Z_to_bv 64 64) with (Z_to_bv 64 (ClassSize 31)) by reflexivity.
    replace (Z_to_bv 64 8) with (Z_to_bv 64 (Z.min 8 (1024 / ClassSize 31))) by reflexivity.
    replace (T + 2696)%Z with (T + 208 + 80 * 31 + 8)%Z by lia.
    apply (ic_body 31); [lia| assumption..|].
    intros m2 t5'' FAM' FR' ST' MU' WM' MI'. change (31 + 1)%Z with 32%Z in *.
    zstep. ifTw.

    pose proof (FAM' c Hc) as CC. unfold mix in CC. rewrite (proj2 (Z.ltb_lt c 32)) in CC by lia.
    pose proof (HR c Hc) as (Rc & Rm & Rs). pose proof (MaxCount_range c Hc) as [HMCc _].
    unfold pc_cells in CC. rewrite <- EP in CC.
    assert (EPz : P = (T + 208 + 80 * c)%Z) by (rewrite EP; reflexivity).
    zstep. rewrite (sx32_small_A (MaxCount c)) by lia.
    do 9 zstep. rewrite (srliw1_small (MaxCount c)) by lia.
    unfold cacheT, cstats, INST, g_instance in *.
    replace (T + 208 + 2560)%Z with (T + 2768)%Z by lia.
    finish; [eassumption|].
    intros j Hj. pose proof (FAM' j Hj) as Cj. unfold mix in Cj. rewrite (proj2 (Z.ltb_lt j 32)) in Cj by lia. exact Cj.
  -
    rewrite Nat2Z.inj_succ in Ei.
    assert (Hi30 : (1 <= i <= 30)%Z) by lia.
    pose proof (ClassSize_range i ltac:(lia)) as [HCS _].
    zstep. ifFw.
    do 3 zstep. replace (i - 16 + 16)%Z with i by lia.
    destruct (Z.le_gt_cases i 16) as [Hs|Hl].
    +
      assert (ES : ClassSize i = (32 * i)%Z) by (unfold ClassSize; rewrite (proj2 (Z.eqb_neq i 31)) by lia; rewrite (proj2 (Z.leb_le i 16)) by lia; reflexivity).
      ifTw.
      zstep. rewrite v_divuw_small by lia.
      do 2 zstep. if_cases K; zify_cond K.
      *
        replace (Z_to_bv 64 (1024 / (32 * i))) with (Z_to_bv 64 (Z.min 8 (1024 / ClassSize i))) by (rewrite ES; f_equal; lia).
        rewrite <- ES at 2.
        apply (ic_body i); [lia| assumption..|].
        intros m2 t5'' FAM' FR' ST' MU' WM' MI'.
        zstep. ifFw.
        apply (IH (i + 1)%Z); [lia| lia| assumption..].
      *
        do 2 zstep.
        replace (Z_to_bv 64 8) with (Z_to_bv 64 (Z.min 8 (1024 / ClassSize i))) by (rewrite ES; f_equal; lia).
        rewrite <- ES at 2.
        apply (ic_body i); [lia| assumption..|].
        intros m2 t5'' FAM' FR' ST' MU' WM' MI'.
        zstep. ifFw.
        apply (IH (i + 1)%Z); [lia| lia| assumption..].
    +
      pose proof (ClassSize_large i ltac:(lia)) as HCL.
      ifFw.
      do 7 zstep.
      let e := getreg 28%Z in lazymatch e with Z_to_bv 64 ?E => replace E with (ClassSize i) by (exact (eq_sym (size_large_ok i ltac:(lia)))) end.
      zstep. rewrite v_divuw_small by lia.
      assert (HD : (1024 / ClassSize i < 8)%Z) by (apply Z.div_lt_upper_bound; lia).
      do 2 zstep. ifTw.
      replace (Z_to_bv 64 (1024 / ClassSize i)) with (Z_to_bv 64 (Z.min 8 (1024 / ClassSize i))) by (f_equal; lia).
      apply (ic_body i); [lia| assumption..|].
      intros m2 t5'' FAM' FR' ST' MU' WM' MI'.
      zstep. ifFw.
      apply (IH (i + 1)%Z); [lia| lia| assumption..].
Qed.
End Loop.

Lemma refill_AI_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (ACEIL T c lo : Z) (cnt mc cs : Z -> Z),
  (1 <= c <= 31)%Z ->
  icache m T cnt mc cs -> ic_ranges cnt mc cs -> mc c = 0%Z ->
  T_ok ACEIL T ->
  stk bsegs m lo (bv_unsigned sp) -> (ACEIL <= lo)%Z -> (kHighShadowEnd + 8 <= lo)%Z -> (lo <= bv_unsigned sp - 32)%Z ->
  (bv_unsigned sp <= 2^47)%Z ->
  mem_inv bsegs m ->
  evt bsegs (refill_A_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc T c (pc_addr T c) (MaxCount c / 2) lo
               [(cacheT T, cstats T); (bv_unsigned sp - 32, bv_unsigned sp)]%Z m (fun m' => icache m' T cnt MaxCount ClassSize))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (cacheT T)) (Z_to_bv 64 (pc_addr T c)) (Z_to_bv 64 INST) (Z_to_bv 64 c)
             a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 refill_entry) fc None m (seg_rom bsegs)).
Proof.
  intros until cs. intros Hc FAM HR Hmc0 HT ST HLO HLOH HLO2 HSP MI.
  pose proof HT as (HT1 & HT2 & HT3 & HT4 & HT5). unfold kHighShadowEnd in *.
  pose proof (FAM c Hc) as CC. pose proof (HR c Hc) as (Rc & Rm & Rs). rewrite Hmc0 in CC.
  unfold pc_cells in CC. unfold pc_addr in *.
  remember (T + 208 + 80 * c)%Z as P eqn:EP.
  pose proof (munch_refl [(cacheT T, cstats T); (bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MUb.
  unfold cacheT, cstats, INST, refill_entry, g_instance in *.
  carve_frame 32%nat ST.
  zhide.
  do 7 zstep. rewrite (sx32_small_A 0) by lia. zstep. ifT.
  do 9 zstep.
  replace (T + 296)%Z with (T + 208 + 80 * 1 + 8)%Z by lia.
  replace (bv_unsigned sp + -32)%Z with (bv_unsigned sp - 32)%Z in * by lia.
  eapply (ic_loop ra sp gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t6 s0 F fc ACEIL T c P lo cnt mc cs m) with (k := 30%nat) (i := 1%Z);
    try eassumption; try (rewrite EP; reflexivity); try (cbn; lia); try lia.
  intros j Hj. unfold mix. rewrite (proj2 (Z.ltb_ge j 1)) by lia.
  pose proof (FAM j Hj) as Cj. unfold pc_cells, pc_addr in Cj |- *.
  eapply rw_cells_transport; [exact Cj| exact MUb| exact WM|].
  unfold disjoint_from. cbn [cells_size csize Nat.add]. cbn -[Z.mul Z.add]. lia.
Qed.
