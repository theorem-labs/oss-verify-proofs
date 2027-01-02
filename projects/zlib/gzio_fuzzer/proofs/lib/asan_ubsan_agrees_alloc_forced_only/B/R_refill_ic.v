(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/R_refill_ic.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 1 of its 263 lines of code is new or changed and 8 lines of the source are left out. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Arr Walk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_small R_m2s R_cache_defs. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_classid R_refill.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_R_refill_ic () := KReplay.lz_vm "#$zQI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00!sH25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!u7>Z!tjI1C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B;R_refill_ic6icache!t/}3mix!t+pA;R_sizeclass8MaxCount!t1}9ClassSiz!vCp3Lib4Step8rw_cells!t+s6ImageA5bsegs!z^<3subC!};@;bv_unsignedK!|2;4list02I!u:r5Cells4cell00K!t'~5!uP<3nat!}\/!sE71!ti~01!w;B1!yOs5Frame3stk!t$y5munchC:!#3xz4Loop4ic_W!u6zwmono!t&s3Mem7mem_inv!}d=add!#44sExec3evt!wX~Loop7ic_post!#5>sMState2MS!{ozmkR!#5x@7Z_to_bv!#<3p<R_cache_defs6!s1$T!y/=mul!tM~4INSTK!#AWB2!tPo6Common8PropExec7seg_rom!u\~4T_ok!#CP=t!#CP?1!#DM72eq!#DL=6modulo!xE=pow!s}9or00!v%~;img_hull_lo!t5~!t5,hi!{B>in!sC=di!}-r!#4g-7ic_join!t0p!#E4/?!#E4'_range!w3~8pc!#E@t!t227pc_addrC!zs76eq_ind!#N#;4bool!|<>3ltb!#BH~!#Cl<!th%2!th<:ltb_irreflK!~d;1!sd<>pow_pos_nonneg!~O84True!v:>:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!t?+!sW4:ZM!s1';!t8%!w2$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Po!#GR/!#7H53!t6K2!u\N1I!#Hm@!vP76VarMap1t!ta8!sD,2I!sD?!t$75Tauto8GFormula08I!uiC7!sQ'0C!su;5eK!}m@uni!t\?4kind01!t|F4K!t|L1!xy>5PExpr!z>F3Op2!spG3!sIE!slF!#Pr<!v`%1!t~I5!wn<8B!v<&!sH6!z}-CZ!sT$Checker_sound!#5PA1!sxA=!sx0C!zs<4find!#Htx:munch_refl!zg=prod!#b/-!sF8!#SVy:wmono!to$!#@>|6zal_ex!ux<:comparison!#9B=7!sL%e!#FO9x00!#=u78!#=u$_r!#I}~7v_sltiu!#NP@9bv_!#]H&!#h/B1!sqAD!#OC%_obligation_!#=a<3b2z!#P;Abv_wrap!y|s7ZBridgeBinr64!#`@'_lit!t9{6zr!t,$!v';8min_spec!#?xBdiv!#?x0!#;\?!#5~I3!#9gE6!sJF5!sJF!#8oE7!wL{;!{x&_!z9$ELinuxProcessSemantics5Riscv3Sem5alu64K!sN@5Instr5aluop05!szA7Prelude4sext!~W~c9alu!~Y&!vgr8StepFast;sf_evt_step!v@Hinstr08K!v@Itree02!sSO1!#YiC1!wd;?!s<2>!t,$!sE+:fetch_word!shZ8is_ecallI!vHM0!ybBDecodeC:d!s-$_any!xZ|8sf_congTK!uuY>machine_result01I!snY=!sn'state!#Zrp!|Q36v_addi!vrs4StepD!#9g'!#;v&add!#3mM1!uo~c8alu!uqt!t335!ui$!v{xF!v{7!#BF~ec7!vQ&!#5^M:!zz~c6v_sll!#a[<6shiftl!wEs!#ms%A!#B,-_wrap!{AN3!#<0Iz!#<0~!{l'slli!xBN9!#`W;sy!#kQq!#L6-=maxcount_cod!#dBp!#eT/>!$+m&!#eS%!#;QYstore_ok!sfZ<write_to_mem!sjK6BvBase=!~p$le_bytes!#D-Elow32!|5s3Mem2wa!}T=of_nat!tEw3le4!tF<9add_assoc!#;;x!$12&_!xp'_!u[u!#hp$7cell_at!#U1;3nat!#>}p!tK,5cs!$4mz>!vX%!z|$_4'!#SB@6b!#<Rs!#K,3b_add!#L;r!#EQ/=sf!yF&goal!#73M7!sRHmsize03!u5|@sf_install!u=%I!#3{C4core00K!sOJ1!u2|7sf!#_hs!{1+7zhandl!|6y5z!}9w!~=%:!#4r%!~B|!#5}'bou!#g#t3Tac5dfact!#83x!$6S%!}j&cbytesK!#wJ<1!tTxA!#9a3!xzy6!uV%!xv~lls_writ!{3z8cell_up!#NHx4ztgt!#cU5;ZifyClasses;rew_iff_rev!sQB5mkrel!#jl8!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB7!uv&!sMB9and_morph!uXCeq!su%!#^J:length!#3]sMem:!t%%_le4!#4dv?!#3Y%tx_introK!t2v4ib!#|l$!yz63and01!#r';trans!sD87f_equal!#7qwib!#54u3Tac9!w5+!#JO24Znat5Nat2Z9is!#nC<!$+\75!sOK7!#m<D!y}x4zsep!t#w@!#7w'frame_!yC95proj1!sA=2!tiw:zsep!#;r$!t,w6wds_okI!{fwwdesc!$WUt!t&-1!v1w>!$&`$!#Wr$wd!{R6!$5Y:3!$#O75False!#R1uFrame6insid!y2x4zins!t#w=!w$/h!|Dyins!|Dy!w=%;!$/+$!#D-w3Tac;stk!v?'!#S4M4!#>{v3le8!s~s!#T4/!wn$8_direc!#WU~f_addr_zto!$WJp!t506!t5$!#bxw!#CL+8!#c$<eq_dec!#4816Specif7sum!$Jz%!#A}7no!$/'<6ltb_l!$/K=ltb_sp!tI4!#F^+8BoolSpec!$C8G:!sJF!$B&<!$BJ$2!sjF7!sJF2!#3KxB!#?]'transpor!#NQB8or!#K1%!t_x=disjoint_from".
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
  ltac2:(KReplay.run1z (kr_t_R_refill_ic ()) [] "#,;Zp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q1;g002YS1<Q11Q12Q16!s_%=O1pB1!tH$>g003;S1?g003VS1@g0042S1AQ14O1f2O2Q1@f2Q1Ag004PS1BQ!s%,!tV&CO1S1DO1S1EO1S1FO2O2g0055S1Gf1p,1Tp,3cntg006VS1Hf3g0084S1Ip,2mcO3Q!s:&9WS1Jp,2csO3O5g00;;S1Kg00<YS1Lf2g00>6S1Mg00>SS1NQ1:p,2spO2S1OQ1AQ!uz%PO2S1Qg00?=S1Rg00?]S1Sg00A:g00BWS1TQ!s%7g00C6S1U!uL%VO1S1WO1S1XO1S1YO1S1Z!sA%[p,4junkO2Q1RQ!t%$CUS1\p,2s1O1!s;%Q1\p,3s0o!s702raO1g00E2S1]Q1SO1O3!s$%S1^O4S1_g00ERS1`Q1Lf3p,2loQ1QO4S1ag00FlS1bg00HHp,2m0f4O3S1cg00IlS1dQ1L!s=%5O3S1eg00KHS1fQ1Lf6O2S1gQ1>Q1;Q!w]1Q1Hg00LdS1hf;Q!xh&O2S1iQ!wh/Q1iQ!wd-Q1_Q1aQ1cQ1eQ1gg00MAS1jQ1Lg00NZS1kg00PAS1lg00Q[S1m!us$g00S5S1nQ1:Q1QO2S1op,2gpp,2tpQ!s>&AQ!{8%!xG$q!s<-B!{%&O2S1r!s>-!|0+9!sD$1S1s!sK%t!sK%p,!y'%u!wh$!s:%g00S[p,1T!sP%v!su'h!s%%p,1T!t&13!tN$3!{`/wO1S1x!tB%!s8%yO2S1zg00U=S1{!sg:!sd&|O1S1}!s`'~O1S20Q1hfA!wK-21O!}:$A!up$S22!s5%!u7&UZO2S23!u1'{Q1PQ!sX'!un&cO2S24!sH'MQ21Q1p!sH,!t$$DO1S25O2S26!vs1sO1S27O1S28O2S29p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$!w4&Q1JfAO1!tE,I!s5%f6p,2t6OOp,1F!x@4!#3s-!v_/3!s>1CO1S2:O1S2;!wR,!vt$2<O1S2=O1S2>O1S2?!sB+2S2@p,2fcg00W:S2AQ1;O1S2Bf7g00W\S2CQ1LO1O7O3!#6'$!s+Ai204t5''pB1120i212m2!s2$1p,2HTg00Y@p,5ACEIL!z4$2Q1?g00Z`S2Dg00[<S2E!s?%S2F!sB%[ZS2GQ10g00\4S2H!zR127!uY%IO1S2JO2S2KQ2EO3S2LQ1?Q1@!{+'!sC%M!tL'O2S2N!sH%!s9'g00\TS2O!t''!z_%2P!}''!s%%|O1S2Q!sA%RO1S2SO2S2!u#$Ug00]1S2VQ1@Q2Mg00]KO2Q1@g00_2!uM%O2S2WO2S2XO2S2YO2S2ZQ1jQ1LQ1kQ1lQ!#3%%Q!~q1qQ1rQ1tQ!}s+!}`2zQ1{Q20f<!{;$!|/&!{z1!sB'!{m,f<!{l'26Q!{>c<!{>,g00`YS2[Q22g00a6S2\Q28!sK+O2O2f;!{X4g00a!vj$]!zP$Q2Bf:Q!z>-f0Q2FQ2ZQ1?Q2LQ2Y!vUn@!vU>@!vU4@!vUn@!~m-!vP$Q!vK+@!vK+?!vK/!v>->!v>3!v5%?Q2NQ2X!v>nD!v>>D!v>4D!v>nD!v>=D!v>+C!v>:B!v>3!v5%?Q2UQ2W!v>nH!v>>H!v>4H!v>nH!v>=H!v>+G!v>:F!v>3UQ2Wg00c5fKfHO2Q1?!#6C&PQ1JfK!t;%@!s2&!#=o22I!#9i+^O1S2_!u\%GQ10Q2H!s\+PO2Q2EO3!t/5L!t/-LO1Q!sh6L!sh/!x1nM!x1>M!x14M!x1nM!x1=M!x1+L!x1:K!x12!vl/N!vl-N!vl9O!vl/fLf!ub$g00d_S2`fNg00fCS2ap,1TfPO2!#GR$fPO1Q1HfP!#GA&fPO4!s7&!#GB$fPO4O5g00gfS2bg00hBS2cg00hbS2dfQfQO2Q2cQ1KQ1LfP!wO0R!ts$!#Jq&i?S2e!v;%!tK&R!v2$!#Jm&!sC'!st$0f0Q1IfRO1!te%RO1n010!s#$20000!s_-1\!s_3J!s_&cs!s_;!#Kr/4i221bpB0122f0g00j\S2fg00k<fQO1O6!uT&O!uT0Q!uT,Q!uO2Q!uO8!u@%!sB1!u2'!t{%!sB+!tm1p,2HRfRfO!|u/2E!vd/Q2D!s5,Q2OQ2PQ1FO2S2g!tu%!s]/!vo&!s\&!s4&Q!sP-!sM&!v]%!sM'!s4%!t&'!#B#$EO1S2hO1S2iO2S2j!{I%!tu8S!tu1S!t@1!tj0S!tj0S!tj;S!tj0!sM$!tO&!#3SmTO!#3S<!sB&!#3S,T!#3SmT!#3S<T!#3S'S!#3S9R!#3S7!wS+U!wS1U!wS>V!wS0V!wS;V!wS0V!wS0!sy3W!sy0W!sy;W!sy0W!sy+!xLnX!xL>X!xL4X!xLnX!xL=X!xL+W!xL:V!xL<2mcfY!v}0Y!v};Z!v}0Z!v}-!v?-[!s8%0g00k`S2kQ10f0O!#9p%f0!sR0\!u+$3g00l:S2lQ2PQ2i!t1$Q2EQ2PO2S2m!tP%!s?0jO2!#Q0-!sH'!sV$ng00lbS2og00m>S2p!s|%f1O3pB0000i232HapB0123Q2nQ2o!sf'!s}/!sC$!t`%SO2Q!tU,S!tU,T!tU2!ss%!t@&S!t@,!t:7T!t:1g00mb!#Qb'!w;'!#S'$!sW%!s=+Q2K!tF3l!#7c&!tv,!s4%!tv%g!tv>1F!tvAg!v2210!s%'Rg00nSS2qg00o?S2rg00okS2s!xk$10TS2t!s1%1=!s-&^S2u!#Zv'vg012<S2w!st$VO2S2xO3S2yQ!s9&UO2S2zO3S2{g012eS2|O2Q1]Q2qO1O3S2}g013QS2~!s8$g0141S30!t:%4OS31Q10f2O2S32f1Q!s5%3O2S33O4S34g014mS35Q10!sd$5KS36g015oS37!s;'6ZS38g0179S39Q39g017YS3:g0189S3;Q!sQ&Q38Q!sG$Q!sB%]S3<!tX%9HS3=!uG$4O2S3>g019kS3?g01:RS3@Q10Q!s+&!sM%!#V}%2S3Ag01;5S3B!s>$yO2S3CO3g01;XS3D!sY$!sA$20O2S3E!sg'B!sg+FO3O3S3GO4g01<;S3HO7Q2AQ39O1Q36!u37Q!uJ9Q!uE$!t>'EO2S3Ig01<[S3JQ3AO4Q!t&1!sk@!ud%>!st'!wi$KO3S3LQ3?!sE'GQ3KO3!t#&O8O8g01=B!s},:O2S3Mg01=df0f2Q2kQ2cg01>VS3NO2S3OQ2G!s9%?6f!xw$Q3NO3dg01?b!u=%f1O!xz$Pi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!|@$7i284__x2!s4$8i294__x3!s4$9Q!|?+!#5W-hf1!x>&Q!#5a%!#A=$3!}i%!tz$!#Hy$1hf!#9e$!#:#&hf3!sa$!s^&!yj$R!#:1&!#`72127!s+$8!s+$9f0fep,1Tf9f8fWO5i2:7__arith!uN$:i2;7__sat32!s7$;i2<!s7&3!s7$<i2=!s7&4!s7$=i2>!s7&5!s7$>i2?!s7&6!s7$?i2@!s7&7!s7$@i2A!s7&8!s7$A!ub,1!x|&S!#<f2]!#<f+3g01@AQ1Rg01AbS3T!w#%O2S3Ug01BBS3V!w='hf!#ga$5O1S3W!vd$f2!#='$4Q1]Q3UO1S3XO3S3Yf\O2Q1bQ3Yf\f\!t5$BbQ1Lf]O2Q1d!s0$f]!s>$DCQ2J!#7U$EQ2kg01Edg01FJ!#7Q&!#6{+JO2efNO5g01FkS3Z!x|/!#cU$h!uY$J!#;l$EO2O3S3[i2B1q!yY$BS3\O2Q!s`%3\!#@ZV!#?%$zO2S3]!#@e'f6!#@U9b!#@U3b!#@Umb!#@U<b!#@U'a!#j2G3Q2<!#ie0O2S3^!#A''`!#A'20Q3[g01GES3_Q1;g01GcS3`!t\9e!t\%S3aO2S3bg01IGS3cQ12!tT$wO1O1S3dg01IoS3eQ3d!#nt&g01JRS3f!s9-!xD%gO2S3hO2Q1;!xo$;f0!tJ%g01KES3iQ2d!tU3f!uL%jO2S3k!su-!s<$lO!#3m$2S3mQ!uJ$!uB&!sq%1N!s2$bO2g01Kb!ve'!#8k%n!sl'oQ3mQ2k!zX$!sE'!}I'!s6%Q3nO3S3pdQ3pQ2b!s@/!{2&!tG7!vu8g!vu'qO2S3rO2f0!tV%!sg03q!ua3sO3i2C1z!uf$C!uc$0Q3k!tN8f0!sd1Q3s!vG&C!u^$;Q3lO2!tt03kO2S3t!vH$LHQ3kg01N3!s-%ORQ22Q3jO2Q2VQ1?!~9$!s7'G!tV&22!#]k'@Q3j!#7Z$!sD+3jO3!|P$3q!u$$l!#Rq&9O1S3uO2S3v!#CC+3u!#3F+OQ2P!s7$S3w!#CN0S3x!#CQ/3u!#CQ2S3y!#CT/!sh0!sF$zg01P4!wa&j!wM%!#D#$8O2S3{!#D|&Jfk!sC/!x;'l!wb%|!tg1p-0p-!#DV'0Q1RQ2qQ2rQ2s!us$!#Ce$WO2S3}!s:'xQ2zO3S3~O3Q!#Cn$!s[8XO2S40Q2{!sM'2}O3O3Q!#D2%Q3!~D%!s+53f3g01PeS41Q10O1O4f3Q!s2/!sN&2!s=/O4f1!s4,Q!#DY%!#Ao;!#B-VIg01QCS42!#AC&8O2!#B'3!t#XQ42!#D?&}O2S43!#C&P!sf/7O2S44!#Bi,!tiBg01QjS45!sB:RNS4!s^;S2S47!sB7f5O6!u%B>Q3?Q3K!tv'7Q4!vWV44!uo$!sl'!tAG!v9,7!w|E4!#HD[1PO2S48Q42Q!x;,!vK:6O6!tY-4!yW]>!t7&S49!v%EJg01SV!u$,2PO2Q1:O3S4:!vA,8!yX$3MQ3P!#H=$!#H1$!#H$$!#Gx$!#Gp$!#Gh$i2D4__p!#H:$Di2E4__p!#H:$E!#3p2!#4_&!$6u%Q2Ef4!#R[2VQ1?f4!#H]%1!#7^/f3!#7],f1f3O3S4;!#XX,1Pf3O2f6!s7+2Ef3O2Q2Df3Q3wO2!#5_1!#HV9!s+$D!s+$Ef0!t#$Jfl!#kl%!#9T&|O2Q3|!s@&f4f1f5fMO!#GX$:!#H[$!#HP$!#HE&F3z!#I,%Fi2G3H!s3&GO2O2O6Q3nf0O6i2H1H!s>$H!#;~%3o!#<h0a!#<h14<O3eQ3`Q3b!s@,g01T9!s80O6g01U]S4=g01VES4>Q3bg01W1S4?Q3d!t0$gO3S4@O3S4Ag01W\Q3bQ3d!s>$O6!t^&4AQ4<Q1;eO3g01YBS4B!#Fo&!#FlG!#Fa-:!#Fa%S4C!#Fd2fO2S4DO2S4E!#Fj/f!#Fj%S4F!#Fmf!#CE$4GQ3tfe!#FT-!#E~,d!#E~&Q3eQ12!$<s$4H!#jQ&!$1q4!$271!sJ+!s+%DO1S4IO1S4JO1S4K!#GI0S4L!#GZ11S4MQ3fQ4HQ4MO2O3S4Ng01ZgS4OQ4>!tc'|O1S4PQ1AQ!t'%Q!sZ$!s7%L!xp$3Q3e!s8&2;O1S4R!sI-J!sI%S4SQ3gO4S4TQ3WQ1lg01[SS4U!xi$!s+?g01\@!$3j$4Vg01\mS4WQ1!$+{%2Q4VO4S4XQ!s;$Q4F!s9&!s6&1tO2S4Y!sw'VQ!sb's7!sb+Z!sT'!yu$O2S4[!tU1!s\-3!s\+\!t@'CO2!sO43s11!sP+]O4!t0-raO2S4^!ue7!se&Q29!u;0!{F$!t362s!sN'O4S4_!uh'qO2S4`!u8<5!tf+a!u8'E!t'4Q3t!t%+!u4$2B!wl=!u,+6!wB2u!u'88!u'-b!s=+t!w?$c!u,<4!u,+d!t='3O2S4e!tT34G!u0-!tX'oO2S4f!u3>!~L$!u513]!xG90!u6-g!t/'rO2S4h!t%<!zg,i!u4'4O2S4j!w>4l!w>0O4!#Ri7!$&\'=O1S4kO1S4l!~6+2S4m!#3j4O7Q2kQ!$L@$4HO1S4nO1S4oQ4WQ4nQ4NO2S4p!#;K$4og01]OS4qQ1LQ3^O2Q4pO3d!#_R$Q2fO2S4r!#_M'^QS4sQ4NO1Q2f!sM&1<Q3Tg01_QS4tQ10O2S4uO1S4v!t?$uQ3VQ!s?$Q!~o$O!v+$w!tM&vg01`=S4x!s{%4w!#`L$`nS4yQ!$N^%1bPS4zg01cXS4{Q1l!z^=!s+%!#3$&!#8@'gQ1!z2$|O2S4}!xj+YQ!~o%!~b+\!s_1hf;!#9T%O2Q!~:%S4~Q!~0,_Q!}4,a!sb1{Q1PfgO2S50O2S5!~35Q3r!y@'52!xo%S53!}44bQ!|8,dQ!{j5!#9}'!#S|%!yh+S54Q!{n,gQ!zq,iQ!zK4f!ts$5!t]&6!zP0!yy-e!#Ye,2i2I1tpB012IQ4=Q4>Q3tQ4@O3Q3lf0O5Q!#Yx&d_S57Q4EQ3cQ3dQ!#Y?%PQ!#Y5%PO2O3S58O2S59!#Y05Q1hQ5!#GB$O2S5:!#X_'5;!#X_/1hQ4DQ59!u|$5;!#U]%!sB/!si'<!#D/%;Q5<Q5<O3e!sM,!#V0$4EO2!sq&g01fBS5=!t'+6Q4=g01glS5>Q4EQ!#A2'58O3S5?O3S5@g01hXS5A!um$d!sA$!#A5'5@Q5!#A5%Q!#A0'!wV%!xo/!x-OQ3s!#3S/S5B!x+>Q3eQ!#?c>B!#?f,3!#?x0!s>+9!#?A'5C!#?T35D!s95E!#?g%5!#d-$5FQ4OQ5>!#?7+1xO1S5G!#?7+!sl$!#?Z+!sA0C!sA&58O4S5H!#?O$!|H1!}_C5:O2Q!}1'Q2BQ!vR+!#7&2BQ!#6r/5I!{w7Q2kQ!#6b'5FO2S5J!#6b&Q!#6]$4mO2Q5JO3dQ!#6R&Q4sQ5F!#6M-!#654!uU$O4O2S5K!#65&Q4x!s^%5K!su$!#6'%Q4zQ!#5yXh!#5y$5LO2S5M!#5yM<!#5y0S5NO4S5O!wC<55!zz3!sq%!#a{1h!#4}$S5PO2S5Q!#6%'RO!#@48!#5~Kh!#5~1!|sN!sj%!#M[$5P!#M[-S5SO2S5T!};2U!yg&!yH-f!#6A-!#6<+5>Q51Q5?O3Q5:!#6<+Q57Q4}Q!#gx7Q1hQ5L!tT-2S5V!#5s+W!#5s3|!sn$O2Q5W!#5s3|!sn1X!#5x+XQ5X!#5x6}O2!sv+=!t'+6!uC&4}Q4@O3S5YQ5A!u9$!#Oj15YQ5X!#5[8!s+%!yY>!z@1!#<Z%!vA$P!zH&!y=%S5Z!~8&!wO?!#5dEB!#5d52R!#5:4[!s95\!#5M&\!#5M$]!#5M/25!#5&,[!#5E/!sA+2S!s<%gO4S5^!#5@6!s+5!~='5V!~$65NO4Q4^Q!v<4!#5N2!#5Q$kO1S5_O!#5V,`!{47!#5V0]O2S5a!#5V15IO2Q5a!#5V3]!#5VA^!#5V'b!#5V/]O1Q5b!#5VY!#@|%!#59F=!#592c!v_%!z[Mi!z[-S5d!sT'!#5X?i!}C'eO2S5f!#Ca/g!#5X^i!#5Xie!#5X0hO2S5i!#5X1j!}/'!yJ,g!#5X<M!#Dn$5V!#Dn/j=Q5QQ5T!#5Z:eQ!tJ%kO2S5!#v-+5m!#5X25P!#4k%5TO2S5n!v}%oQ!sP85S!sE%pQ5!#v9$;Q5p!#5m+pQ5pO3eQ5og01k_Q5SQ5PO2O6!#6#25QO2Q!t:%Q5=!t$$n!#6#,!uP%3S5qg01mK!u`'!#5~+qQ5p!#5~>!{C8!zC3MfiQ1pO2!#84-!~x7cO4S5r!~{$!yy&!x0@!#69<!#]D-!#6<4!s>-4J!#6&+s!#6=4t!s95u!#6P&u!#6P$vg01no!#6R+!#]&-!sf$!#6R+!sA0s!sA1!#^'&4QO2O3O4S5w!#6j5!v;%!s8&!#@g1!~545!#U80!vm0!#6j2BQ!#6b0x!|>7!#6b0vO2S5y!#6b2`O2Q5y!#6b3v!#6bAw!#6b'z!#6b/vO1Q5z!#E:f!zE$j!zEG!sf&!#7-3>!#T<35{!#7-Pj!#7-/|Q!#RI&!#6K\j!#6Kh!#8J1!s|&S5}!#6b0~!t:0O4S60!}U'!yG,h!#6_<fQ5iO3Q5!#TO0o[Q5lQ1NQ12Q1wO1S6!~8$61!tK'Q3f!s4-!},$6!wN%!$-e421>S63Q2HQ1hQ5}Q5~O2S64!#?=0!s%~!s%N2^!#3d2!s$uS65!{V/S66O2S67!#:D&!$-d%2HQ5kQ3wO2Q!$-l163!$-i/2Q!sb+C!#I;/!w9%5kQ!t>1O2S68O!$//&5lO2S69g021^Q5kO1!#9]'!sk+69!t<18O3eQ4=g023GS6:Q5lg0243!x}$:Q6!xy$;O3S6<g024^Q5lQ!y1$!t#'6<Q68!#I^?!}y=5|!|A964O2S6=!#6[3!{s@!#XCN!sG'!#ph36>!xN5?!#:-%6?!|#%@g026CQ6:!#9k5!sf$2O3Q4SQ62O4S6A!#9[6!v1O67!u~=!#9[2!{\%>O1S6B!u9+2S6C!#3B6!#9c/6@O2S6D!#9c2xO2Q6D!#9c26@!#9c@!uk$O!x3$E!#9c-!s^$6E!#9ckk!#9c^?!#9c2!#9`Pk!#QE/!#9]ck!#9]w!s|&S6F!#9]/6G!#9]1!ye&!y>-i!#9Z86:Q6=Q6;O3Q67f0O5g026oS6H!xe$6Q1IfjO1g027KfjfgO2O!$',%!s@&Q66O3!$>}&Ifk!$>|$!$FN-!xuVl!xu_@!xual!xu/!w_7f0O2S6IO2S6J!}}2!y@Yl!y@o3|!vW01!y-Dj!$Gw-!#:E$g0293fk!#Z?$!$f5'P!xN&O!$t1$!xZ&!$Jb%!$t1'!s=%2!$xa6!sh%l!sh-l!sh9l!sh/!ybcm!yb_A!ybam!ybCQ1Ifm!wk4!ya]m!#3{w!s|'!ymOk!ym/!$hk+!xq$n!xq-n!xq9o!xq0!#e0'!w_+D!$VR$6KO2S6L!#tV0!%;o62h!#>?-M!s,%N!#u#%6N!#>F$OO2S6PO!#GJ'<Q1>O1S6QQ2cQ6Qg02:\S6RQ1Lfof0Q1XO!$#u$>g02;\S6Sfof0g02<`S6TQ1XQ1NQ4Hg02=]S6U!x`,qO1O2S6V!#7r&W!|6$2A!t=&X!$zI,100!t1%Q6Sfog02>ES6YQ1hfEg02?\S6ZQ1XO1S6[!#8W$\g02@<S6]Q6VO1S6^O3S6_O2!#Y['6`!#Y126KQ6!zc$Q6`g02ATS6a!w#$Q2u!$Y\$6bO3!#8D&hfDQ!$Yl%!s`$bO2!#8O+hfE!sC$S6c!#G=%!v['Q!vV%pQ6I!vW-Q6S!s9%!vN-Q!vI/r!vI%d!}p&3O2Q!v>=pQ!v9%FQ!v+%Q6]Q6dO1S6eO3S6fO2S6g!#HZ'3_Q2~Q1=O1S6hQ6^Q6h!u#8!z2+F!uQ$O2S6i!u95if0!tl96gO3i2J1l!tE$J!tE$cQ3NQ2c!t=/f!u>1iQ!u&%j!sy;!#KS%2k!y2'!tv&6cO2S6kQ!xg%l!|e&>Q6_Q6l!wo&>Q6fQ1>!tM&!tE$f0O2!tO,q!vg&G!vg-!wY+!#Y|$1O3O2O3i2K1o!tZ$KQ2k!vU$gO2Q6jf0O!$aa$H!vg&oQ6k!vU$g02B7!|R%E!%%o8!|-$!%%o9!sB&S6m!%%r7!sa+!%%r-S6nQ1XQ6m!s+$kfO!$/'%1SO1!uk$SQ6mO2S6o!vM&!sA%g02CaQ!sb$O2Q6oO3eQ2kg02E?S6p!$Qn$6q!vd$pQ1Xg02E^S6rQ6mO1!sR%Q1;Q6\!#ba'6kQ6\O3eO<O6Q6Wg02G:!}]$O6Q1h!|L%!#5,$s!|f$!vb-!#9O+N!xT$LO2!}k'5=!}x+6g02H^S6t!sJ%!$$w+6OO3S6uO3S6vg02ICS6wQ6LQ3d!sA$!#Ob$6Qg02JiQ1LfnQ6v!vK$!}M:p!}M%x!}M&5S6y!yT,n!yT&D!}=/x!yH%S6z!v9$!z8$6yQ6zQ6Q!#dXbq!#=y[6sO2S6{!#=uYq!#=u=6V!#=iiq!#=iwq!#=iES6|!#=l2o!#TJA3!s24!#h$7!s5-6MO1S6}!#=4-~O1!s$AS70!#Tp%70O2O3S71g02LPS72g02M<!$,x+2QO1S73!#T},~!u_$!#h,6!tS$2O3Q6OO4S74!#U=%!u{&!wV&!#?B,!#T?/75!vB'Q6_!#A1+S76!#TC/7!sR$7!#TC16CO2Q77!#TC271!#TC@!tq$O4O2S78!#TC-!s^$78O3dg02MhS79Q1L!tb'foQ!~}&{Q6uO3!~D$WQ6_Q1>Q4zQ3Tg02ORS7:Q1>O2S7;Q3VQ!s4$g02P;S7<!}YWr!#HT^F!#HT`r!}]?d!}]jr!}]xr!}]F!}Z%!xB%C!ss'WO2S7=O3!zT'O5f0O4O2i2L1xpB012L!#ZG%76O2S7>f0g02PdS7?Q7>O1O;g02RES7@Q2~!#;o$6nO2!s3+!$mp%pO2S7Ag02SbS7B!sD'fFf0Q6Zg02U=S7Cf0!}k%DQ1pO5g02V^Q1LfqfGf1fQ!s8$XBS7E!$Yu+G!#J=%hfGQ6ZQ!%hh9Q1!$'D47FO1S7GO2!$ZX%O1!%5/,!%L1$!s~$HQ!sK-S7HeQ7Hg02Y\S7IQ1Lfs!#:b%I!#:b%S7J!%E1+1Ifu!wS%S7Kflg02[FS7Lg02[bS7M!sf$fIf!|j$!#@L0!s]+NQ6rQ7KO1fS!#?s47N!xS$2kQ6p!sN$N!s]$:O7Q1fQ1LQ6SfsQ7Jg02]IS7O!so$O3O2g02^fS7PQ1LftfJf4!tP5v!tP'Q!uF0!s=+RfT!t_6!%E|$6qQ7LO;!%FF$Q6Sft!vD&J!#>$&7OQ7RO1O3fJg02`JS7S!tS%7RO3O4Q!ye-7Sf5!tm/Q1Ifw!{I&3!z$-7AQ!yp-Lf0Q!y_&Q!w8$aiS7TfMQ1pQ3WO3S7UeQ7Ug02cCS7!%__$EQ1hfN!tq$S7!|#$X!s>/!|:%Y!v\$cnS7!$}d&1@Q10f!$q+$L!s4%Q10g02dSS7[Q1@f1!$u=$i2M1y!sM$M!sS%S7\Q2E!%#,$Q1!%0%%7]Q7WQ7Yg02e1S7^!t4'!s%/h!t@0!s19h!sS&!t%$g02eW!tg+f:Q1h!td&!~J$N1m!s]$Ni2O1n!s1$OS7_fNfN!sf%fNO2S7`Q6[Q3Wg02f^S7aQ6p!tb,6Z!}8$!tZ86p!uW&6Z!~B$2!uu'bQ1XQ3!$9j$0!w#&cO<S7dOBO<g02gCS7e!}N,!tT$f!}Q&N!}Q$S7g!}T$S7!#\t%!sF-1p!}q-ig02gjS7jQ7fQ7h!sN0!u+-pO1S7kO2S7l!sa$g02hSS7m!s\$fQ2kp-0Q7fO2Q2G!s1%Q7fO3eO3Q!y$=7\Q7gQ7lQ!x=_!wV&7`Q7GQ7kQ!wGN7bQ7FQ1pQ7AO<S7nOBQ3wQ3w!w?'!v^$o!#Th%!s@$O3eS7pO<O6f5O4Q7iQ3vQ3xQ3yQ3z!$k=&!%<<$!$v~+1Q10f1O2S7q!$v-B!$nT949!$o;:3O6S7rO7S7s!$tsO!%8}0!yy%tO3S7u!$u%'!$nMED!ui'!zH'0O2!u`%v!#3%+1!t,&!$|W0!$lk$D!$lY%hfR!zU,fRf3O3!$lC,;!$lI$i2P3HB0!s3$PO4Q7XQ3_!#PK$!s+$@!#Ol%P!#4Z%x!|g+!$}|%012OQ!#5+$!sP%O!sP&y!s-&z!xb&{!sI/!u4%|!s-&}!#zS$!{;AzQ7}!{;bQ7yQ7|!|$cO!#T[%0fOO2S7~!#4X$Q7dOB!s1/!{\%7oO<Q7e!x$&7yO!%$j&7|O2S80!ukA!#7X$7]Q7y!vV%!sH-3WO1S81O2!uFg!u<%81!u1$O<f0O4Q80Q!#5g-PO2S8!#@:&P!#5g$8!$t<$S84!#5g$!sF-!#5g-85Q7jQ82Q84!sI/7kO2S86!xk&m!sG$2!#5M%82!#5M'!s=$!#5ME83Q86!v'cPfP!xK&PO2!#5T&!#4s+!#4V%7O4Q85!#4VE!#4L[7r!%ErO1pO2S87O3Q42Q!${K,S88!%FjN7uQ7t!sk3!#4cPf1!xN&0!xq19!~]&7w!#f%$3!#4i=2EfTO2fT!#4a8!#4Z$i2Q4dHa!#4h$QO4Q7{eg02i9S8:Q1=!#aU/{O1O2S8;O1O2g02iYQ!s2$6!ta'yQ6ZQ!s]%7OQ2e!sE%!#LI%!{H&<eQ8<!#:c%7xO2Q7E!#:c%7x!{5%3WO2O3O1!w7$UO1S8=Q1<!s1&>g02k8S8?!#7>$6[O2S8@!tF3!u$+!#Ui$!tR&S8AfRg02l\S8BQ4WQ!#9T&8C!s4&2!w%$DQ2A!xN%!s-'8=O5S8Ef3f2g02n7S8F!u'&8!#8o%!sn%GO3Q1?!sA&1hQ8@Q8AO2S8H!sL%!%FN$S8I!sL$o!s+&2oO2S8JO2S8KO2f1Q8FQ8IQ8Kg02nRS8L!st,!#kd&8G!t@&M!#:>%hQ3W!vX%2S8Ng02o0S8OQ!}p-f!uc%!y}$I!th$Gf1O6Q!#~M$8NQ8MQ6a!uA$Q3WO3O4O6Q8FQ2oQ8JQ7L!s2&2oQ7LQ7LO4S8PO4S8QO4O4g02oMS8RfR!t$$HQ8EO4eO7g030gS8S!v$%fR!s>$!#JI-1^!#Q04PO2!#J6,Q1Q!#J7%PO5!#8Q%!#;E$U!xm&T!xm;p+01B!xp1UO2S8V!#6%$!so-!vv$8U!zd+W!#5yAV!s`+8!{y$X!sJ/8!zh$Y!#9HcQ8TQ8X!#70bUfU!#70%UO2!#:<,Q8UQ8Y!w:&!t|$!{8&UQ8YO3e!#7R/f5O4Q8W!#<p+1hfV!wE&ZO2S8[!s>/!zF'\!#=+I8Z!s^%!#<tfVfV!ue&V!ue0O<!#9d$\!#<{/!|R$]!#6h%W!#<{%^!xs&_!#<{%!sF,!#8m$`!#73'aQ7jQ8]Q8_!sL/!#<~$b!#<~+]Q8]!#<~&]!#<~+]Q8]!#<~F^Q8b!v5cWf!#Nq%fW!#<~=>O4Q8ag032ES8c!|b<E!|b'S8dO2S8eO1!xm&6ZQ8e!#8<$!#=j/!%DN0!s%+!%Cz7YO2S8f!s:&40!s/%g032j!s-%3S!sS$0O2Q3}O3!%E$,!sl/TQ1U!#:M$gQ2z!&Db&!%ED'!%b4&!%Dx>1Q10f5O2f6!%DC+S8hf2Q33O4f1!sT66!sT3if6!sA&4O2S8jO4!%E/E!#?G?A!%^r,!%a}-B!#}f$8!z;$lQ3CO3Q!%ak%!%a`'6O2S8m!%y&$!%EJe!tM$8l!%><&JO2S8n!#A,$!t?&!|V$o!t;J!#Po:!#Pl88O6S8p!tpA8mQ!%H8'1FO2S8q!%D\+!uq`!uU%CO2S8rQ42g034<S8!z?$3>Q48O3S8t!w'g8oQ42Q8r!sr3!%H<8!vK;9!%GsC!ya%AQ87O3S8u!tC$t!%CK1!%CORR4__x4!s4$Ri2S4__x5!s4$Si2T4__x!s\%T!s+$D!s+$E!#33;2!%CG%!#<g$5!%d~$8vQ3RO2O3!#6{%6!zD$f!$9R$f8Q1@f6!xh$O2!s2&Mf3!#mH%!s7$f7O2Q2Vf<!sg+!#82$wQ1Mf5!%HR$8xO!%Co:!%C{BR!s+$S!s+$T!%D55hQ1Q!t3$!%bk$@!#l|&p+01IO2p,1T!s1$p,2lo!&ES&f\Q1Of[frp+01Fp,4HLO2p,3HLOO=!#WA6U4cstr!s4$U!#Il$!#Id$i2V4dHl!#Ir$Vg034_fUQ1p!tc&4S8yeQ8yg0368S8zQ1Lp+01AQ8Z!#8c5C!#8c+{Q3WQ1Qf2Q1PQ7cg037]S8|Q8[!#<h%1hQ8Z!#C<+8{!#JA$S8!#Wh$S8~Q8RfVQ8ZQ8}Q8EO4S90O2S91f3O3Q8|Q8~Q90g0388S92Q8[Q!sA%O3f1f}g038SS93fV!uC+!#FT$f0Q3OO8O>!#i^'!uG%6YQ8ZO1Q8{O3!u/$O4Q8F!#IA-f!#H+$S94Q94O3S95!sD,8`Q8`O3S96Q8JO2S9!yj$oQ8FQ95Q9!%7#$0Q94O2!s:$6Q8J!#BV&`O2Q8PO4O4Q7LO4g03:2S98fWQ1RQ3UQ!%iQ'94Q8`O4Q3XO3Q1Rg03;MS99g03<iQ!#L/'!z{$9:!#L/2!%is$99O1O3S9;O3S9<eQ9<g03>ES9=!t;31hfX!#K2&!&$c&!tI%S9>!x[$!s'$!sD%6[O2S9?Q8dfXQ8EQ9;f5f0fUQ3OO<Q1bQ!sY&!w4&CQ6YQ9?O1Q8dO3O3!#II/Y!st&@!#II>F!#II/9AO2S9B!#II1Y!u5%9A!#II&9C!#BD@9B!s`+81O2S9D!sJ/9AO1S9E!#IId9@Q9D!#CSbYf!#I-%fY!#II09AQ9!#nX&9E!#II'!s=$!#II39O4Q9C!#II/Z!wE&F!#_E'!s;$!#IF%9G!#IFI9F!s^%!#IFfZfZ!ub&Z!#IF2;O4Q9G!#IF/!u4$H!#7r%[!#IF$9I!xp&J!#IF$!sF-!#YP-9KQ7jQ9HQ9J!sI/7kO2S9L!#IC'9HQ9H!#IC%9H!#IC'!s=$!#ICE9IQ9L!v2c[f[!v2&[!#IC=BO4Q9KQ!#I>=I!#7Y'9MO2S9N!#I>-9N!#I>5!u,7RQ2qg03?hS9O!#HR0ZO2S9PQ2zO3!#I\,zQ40!#HV%S9QO!%fy&!sc,t!s+$vQ9PO3!sc58f!sc&!#I=-!#I?98hf2!%ft,!sC'8if3Q!#HZx>Q3CO3S9R!#HJ+8l!#H?p3>Q!#H4&!#DE4!%bdt!$ic'9S!tA$lO!%dXF8l!sS$!#H=i!#I>$!#H,%FQ48!vni8r!s}$m!#H&J!t1V9RQ42!&/W,!t^Au!#uV51!&jq:BQ1}!$/K2O1S9T!${9$!w>'8p!#I5X!s+$R!s+$S!s+$!#Hu&!#HlE!&4+%9U!&'T%5O2!#Hs,1!#Hs$!#oR%!#Fs+f7!#Hc$7!#I$,7Q8x!s0&f8O!%w7&1@Q8v!%em$@Q8wQ1hf5Q!uo$2O2f;!#H{lf0!t@,1Qf`!#?I&f`!$:S%OO2O2g03@TS9VO2p+01M!#H{/Q1Of`p,1Tf_fvp+01J!#I#0<!#I#4!#Hw4!#Ho$!tY-zfY!tY+Y!#C|%W!&i5&9TO2S9!&E4%!u4-!sY&9W!u,&Q9V!#;@$YeQ9Yeg03A1!#D83zQ9XO4!s=4QQ1O!#DA%O3S9Z!tT%3eg03BNQ!s6+S9[eQ9[g03CgS9\Q9Zp,2m0p+01EQ9F!#:25G!#:2+]fZQ8Ef7p+01@g03EIS9^Q9ZfZ!$21$!#IG'7O:Q1b!t''!#E>%EQ6YQ9FO1Q9]O3O3g03FhS9_!#L4%F!s'$!$4S%[!$7q&9`!ta6H!ta,afWO6!&2;$!sf&!t:$FQ9`Q9aO3O3Q!t0%!u\'G!t0&\!t0+bQ9Mp+01A!so+!u'-GQ!sF$!t~&HJS9c!t9&H!&zx&Q1hf]!#C-%d!t|6J!t|,ef]Q8Ef:p+01DO:Q1`!#Lc+H!v=$dO1Q9eO!&{},!sE&I!u-&^!$7e,!t72K!#HU'3Q1>!$Nd^p+01LQ!$D4]_!#qp$9fO2S9g!$D:X!tS$O!$ekD!sN%1O2!$DLh!su+S9h!$DRr!ty/!$O4?9ip,1FQ!$Kp+f0!$O4P!$O=1!$O443Q2:O1S9j!#:H-k!#:]4!s$1S9l!$O4%9lO2O3S9mQ72g03Ij!$Nd%!$O#-!sv$!%nU/9jO1S9n!sI&9n!sD'3dQ2E!$f`%!&<1%9oO4S9p!$O@%!v/&!wk&!#<p,!&{W/9q!$O@+Sf0!|A&_Q6ZQ1[O1S9rO2S9sO1g03JVS9tQ9h!#T1$u!$On,9vQ!$On-9mO2S9w!$On175O2Q9w!$On29m!$On@!uG$O4O2S9x!$On-!s^$9xO3dQ!$Oi00!$JM%9g!$[h+9o!#83$yQ1[Q6TQ1[!$\Y%9!%OX$9u!$P/%!$Ow,Q!$OrWp+01M!~g_`!$Ou_!tM$!~aJM!~aq!su$S9z!~awM!~aF!$P8,75Q!$P,6!#Q8%!$P$$9vO2S9{g03KnQ1Lf0f_fC!y/$!$eI-!#4-+1S9|Q9yQ9hfDQ2!$Jb29!#O4$!$LC$1[O2S9}g03MX!sY$fQ9sQ8LQ1;Q9y!wx,9f!$Gc$9~O2S:0Q9g!sK6!zf&gO!&GQ%2Q:0Q6wQ9gQ3d!{?$Q5=!sq'O6Q!$%i%!vp&O1Q9~!~1%1h!vt$!sj$S:1!$%l%:!sG$6af_!sD&3O4O6O6g03O?!s;%1!#TY%!#:@$:2O4O5O<Q7?Q9{O1O;fG!#Wd+_!#CZ'_!$Q:/:3eQ:3Q!$Q5$1!#3m%`Q9r!vx$:4Q1\Q9zO1S:5fFQ7LQ!$Pw$1f`fD!w[8!y$%1S:6Q6rQ:5O1fE!w]5:6!w]-6rQ:6!s]$!$Pz/1Q:4Q7O!sj$O3O2Q!$Pp$2fafE!tI8N!tI'7!&pe+!ze%!s@+8fF!t[67!#3r$}!$Pv12!v,&a!v,&!t[$8O1O3faQ7S!tT%:8!$Pq5F!tn/!tR&O!|,&!$Pt<c!$Pt/Q7TfdQ1pQ22O3S:9eQ:9Q!$Pj-e!te$S::O2S:;!s>/!x~%<!$BNB!#_;'::Q:<!#\$bef!$n:$0feO2S:=Q9rQ22!$JvQ1[Q22Q:2O<S:>OB!$B7%!{''!t#$!#lT%fe!#_i$:@!#_i$:A!#OZ$!sF-!#_i-:BQ7jQ:?Q:A!sI/7kO2S:C!#_i':!sg$!#_i$:?!#_i'!s=$!#_iE:@Q:C!vgg:=!#_b;5O4Q:B!$@#g!$LkQLO!$>mU!$LA'3S!$L7?!%V6$S:D!wR$fi!$>W>O4Q:;!$L3&[!$L3/g!{{&E!$L3Cf!sP&F!s-&G!y^&H!sI/!|X%I!s-&J!y>&!xq@GQ:J!#l9b:FQ:I!y^cfff!}G&fO2S:K!}G&:>OB!s1/!$L36:!#kl+:IO2S:L!#3PJF!vV%!sH-22O1S:M!#kudfffQ!u<%:M!u1$!$L3%:L!#3'/gO2S:N!yl&g!#3'%O!xK&P!#3'%!sF,!#3'/QQ7jQ:NQ:P!sI/!#3'$R!#3'+NQ:N!#3'&N!#3'+NQ:N!#3'FOQ:R!v'cgfg!xK&gO!$L3@:Q!#32g!$K+P3LQ3K!$K+^!$Jk'3S!}3$!}|&!$Jk;kO2fk!#3:>!#^+$O4Q:He!#nt%9t!#=7/SO1O2S:!s,$g03P_Q!s2$!$Ja&:F!#y//1\!sE%!#Fr%!yv&TeQ:!$i@$0Q:EO!$Ja,:E!yc%!$H6$O1Q8=Q8>Q!$JL$i!#42%U!t13!tn/!%6w$!t@&S:VfiQ8BQ8DQ!#}'4!$J4$:Wf3f2Q!$J/':U!t:%!#4{$X!$J/1:UQ:VO2S:YQ:DO3S:ZQ!$Ij+!s3$Q!$Ie':U!w[%1hQ:X!sv&[!#7l%!#FL$2!|_%\Q!$I`322!$I`':UQ:X!$I`,:\Q:[Q6a!tr$Q22!$I`&QO4O4Q8Rfi!sY$YQ:WO4eO7Q8S!u,%fi!s9$Q8zQ1Lf;Q1hfj!vq&]!vh6W!vh'S:^Q22Q1QfFQ1PQ:2Q8|!#5N&]O2S:_!$,++:]!wc,:^!xd%S:!$BO$S:aQ8RfjQ:]Q:`!tZ$S:bO2S:cf0!$,+$:aQ:bQ92Q:_Q!s<%O3fEfCQ93fj!$+z+!un$fD!$+z2f;Q6YQ:]O1Q:^!$+w$F!$+w4k!$+w$:dQ:dO3S:e!sD2!#<P$fQ:fO3S:g!$,%$:h!$,%':eQ:h!z|'d!$,%$!sM$!s:'f!$,%0Q98fk!#f>2:dQ:f!$+|&9;O3S:ieQ:iQ!$+:7l!$+:'l!$+:/:j!wo$f=!sA%!x:%k!x:6Y!x:,lflQ:WQ9;f2f0fC!$+S'!sr&Q6Sf=!ve$kO1Q:l!#e%$!#g_'f>Q1hfm!t9&m!t96Z!t9,nfmQ!|m$BQ!#g^$m!#Hx$Q22!tG%!#g^3f>!tI$mO1Q:n!#fL,+01Yf?!#K0%n!#N7'o!tN6[!tN,pfB!#gS-YQ6Sf?Q:oQ:p!#gP1f@!t&&o!t&+q!t&6\!t&,r!t&-!u3'@Q:qQ:r!t&%cQ1LfA!#g[-p!vT&s!t$6]!t$,tfpQ:Wf6fB!#gX,fA!v7$sO1Q:t!#gU1fB!u3&q!#NA,!t-2^!#5m'3Q1>!%HC5r!#4O%uO2S:v!%HC/20!#`8&!%1H$:!~&$xO!%xO7fs!#`=0Q!#b%':yO2S:zO2S:{!%F0':|!%F02:uQ:x!#V$$|Q6a!tg$Q20!%E{-rQ!sr%}!sV&!tf%!%E~%:zQ!#ue%;Q6I!tf,t!s[&~O2!%f11:{!$0w%;Q:{Q:{O3eQ!#FY$s!v3%;!$Kt$!%=I<:vO2!u+'5=!u9+!%yL&:v!#`Z+:wO3S;1O3S;2Q5AQ:vQ3d!s<$!%e{';!&pi&:}!w&$!%<1ap+01`!#`bBS;3!#`e;;0O2S;4!#`a\`!#`aI`!ti%!#^V'S;5!#`da!sx3!#`ak!t#'!#`a<S;6!#`d%!#ht+f1!%ivM!#l+0!s>9!%<=,S;7O!#l&/O1S;8!s959!#l?%;9!~'$;:!&4q/!#l=-!sd$!#l=+!sA07!sA&:wO4S;;!&4v;!ym8:!%Bs0!xT'!vO+!'hv%!vO0!%ix1;:O2S;<!#kk19qO2Q;<!#kk2;:!#kk@!u6$O4O2S;=!#kk-!s^$;=!%ixjp+01a!#j{O55!}%[a!}%&S;>!}+Ca!zy4!}%`a!}%{a!}%D!yU52!%|k;;4Q;1O3Q:{f0O5!#HL,!$]i1!$:j&8g!$:j'!$\n9!$:%aF!$:%+!$9s-3AO3O3S;?!$6-3!#PnE!st5!s>%AQ9SO!$_4$3KO3!$;K,F!$4c%:y!$43-!$3|M!vh,!$3X$2Q1hQ!$3N'!{X%!#=a+Q1hQ!';Y&Q!'7c'!|$,!#MV%f3!t_&!$2]:f0ft!y:$p,1TfsO!ts%:!t60!'9Q&Q1h!#;Y%!t95:z!#?-'!s[8!&pz,S;!'m_+!sV$!%iA_p+01b!~z2S;A!~}A6J!~}[b!~}+B!~}Cb!~}qb!~}{b!~}V3!%p-4!x9$!#[>=!}+@!|u$48!$>@+9SO3S;C!|q0!sK+>O3!$A@/!|r@!|`+!x3%Q!$=;$!yA,D!#Vg$!%M+$0!#BO&3!|9%f0!v@&!{}1!so$;@O2Q;>!{^,!t,&!zP&!t0,E!{Nkc!{N4F!{NA!sl3!}M4c!ss/G!}M+!s|%!|0A6J!{c?c!{cqc!{c{c!{c7S;H!{fB4!{fq!$IV$;CQ87!{X/!$jt'!s=$9S!{XUMQ;!'y^$!y[%!%/y&!ud,!{N0c!{N3MQ;E!sX%;A!{N,MQ;G!sn&!{<R!%~Z%!zjY!'DQ,S;I!zjP!t&0!}s%IO!#MlCd!{&qd!{&{d!#7gU5!{#5p+01Yf4Q;H!xF$!$Kf/0O2Q1@f!$sR$O2S;Jg03R>f1p+01eO2g03R^S;K!#@J%!s=&3S;Lg03S>S;MQ;LO1O2Q!sJ+2p+01fO3S;NQ;MQ;NO1Q2`f8Q!'vG%3!'vG'3O1!'t-$Q2df3!x|&g!#?l-S;OQ1If3!'u%&3!'tH2!sf&;OQ1J!sM&cs!sM5O5f!#B]&3!t3$O3S;P!&@'$p+01h!sk$JQ2`f;!tv'!zM$Q!ty&1!ty/1!ty&j!zw/RO2S;SQ1If1!t|'1!t|;SQ1J!sM&cs!sM5O5i2W2Hj!}y$Wi2X1j!x8$X!x'1!u/$!x-$!u9&!#9'$!%vq/!uF,!u#$!wA'!s3%!uI&f0!{~&j!u/&!s2&!u27f0!zZ&!sR%!$/g$!sR4O!$uj$2!#3_$f|!z6$KQ1Lf;f0!%u\7!sm&O!'zy5!tj+O!'z]5!t[+O!'xR6!{e$fJ!#3z-p+01iO2O2f{O6Q2`f:!v>-i!v>/iO1!tJ&!s0$J!s0&O5eQ2d!s3$!xu&i!xu/TO2S;UQ92!#Ss%;UQ3NO3Q2D!tw$Q;R!#t>&!s9&iQ;TO!sT'!t#%!sL%!s^$!sQ%g03SW!sS-!#Bp^>Q3JQ;C!#9gLDf0Q;D!u+$!#9G'j!#9G&O4O!sR%Wf4f0f3O7i2Y1e!s9$Yf0O1!~a$P!zk%df4!'>j$`p+01f!|w'4!~o+4O1Q1Hp!{4%!+&;%4O4!s:,!+&>%4!+&>$3T7S;Vf5!x%&g03TYS;WQ2D!s:+!|'&if5O2Q2d!s>+S;XO3Q2df6!uE%2S;Y!wu$!sd$7p+01k!sd+k!$|A$!u+$k!u+'9O2S;Z!u/&9!|Z+1Q1If9!~`'9!|T:1Q1J!sL&cs!sL5O5!x~%f!u&$:!y~&n!y~/[O2S;\O3i2Z2C!#30$Zf1Q2Df8p+01l!u#-!tt0!tl%!tM&O5Q;Vf:Q!st%]!ut&!s6%Q1@Q;[f:O2Q;\O3S;^Q2df;!tZ&o!#7L0_!vZ,<!sH%2!#HZ/`O2S;a!sy$`f<O2S;b!{X&3Nf1O3!u0%=!sa&!&T8,S;cO2S;d!{V4!$iy%!{['g03U=S;e!{`4g03UaS;f!s?7VES;gO5S;hQ;hO6!{r;!tx+!}H$f!%#B$:i2[2H!$&;$[!{O$1@Q;cf=O2S;i!$b0,!%\M2!s<$!s+62!$lF/!s2-S;j!sA2!sX%!s8&f2Q7qO4S;kO!#Yfa!#Eq$r!#Na%lQ42!'O>+!$hc_44Q3J!%1g6!%1P84O6S;m!$fYO!$fA-@Q;Df1O2Q2Df2f1O2f4!$dX?D!#>Y$!#;z%fO3f?p+023f1f6O!t?%:!xU,n2002122!}d&11000!s'$i2\2b!y2%\!s+$!#_D$Z!s+$H!y8&!}Q$!$ft$!}S6!#3:'!~u+O5Q;]Q;^Q!|p+;aQ!|J+2f!|J&;d!$u'9!z;>!yU,;j!yl$!yWe!'wc&8k!}q%nQ3JQ;lO!$o>k;n!srIg03VeS;o!t6U;nQ3?!zi,O6!t8+!zP%!zRY2Df1Q!#W7$@f1!'u2+f3f2O3Q9V!zY%f5!$lGE!zm,2f!#4?$Ap+025f3f8f=!#w6%!$471!#4R';i!#6GBQ!#6B8WI!vS5!#6:$pQ;p!#6:C2f!|h%0!|]L!|W?!s[<f2!#?~%!s_&!#Bb&XQ2df5Q;T!#{\&2cQ!#>-$2`f<!#=h&7!#?n'7!#GA/f7!}Q'7!#G;=!sL&cs!sL5!#G5&g03WmQ1L!$-N5}!$0Q$;q!s3%1pO2S;r!$-T&;sp+0!+e1$!'x_,6!#<j$t!#Gw7f6!#Gt8!#KH%YQ1If6!uN'6!u$3S;u!#H<6!sc,J!sc&cs!sc7v!#H\4S;wf1f@f>Q7!'mW$!$G9&;t!$Ab$;xQ;qO2S;yQ1@Q;rQ;tO2S;zO2S;{!%[W$;|!s`3!vF%}!s`&~Q!sU$<0!sU$Q7jQ!s`$Q!s7$g03YVQ;yQ;zQ!sP$!$Ad@;xQ;!%m'c;tQ;t!$4s%;t!$Ag$1p!$Ag$;qQ;q!sB'qO2O<Q7[Q;zO1O6Q7[Q2o!s0$!#7~,!tS1!%,8&3~Q!%,I7y!#qW$!sB%!%,'A!#8Z+!%+|%jf4!'lr133!#8lD!#6oV!%,G$!'fL'!#6o,!#s:n4!#Ox%!#?f1!%,095!tGV!tA$;?Q!%jH&!#sD'7t!#`l,!#tPEF!si+!#u8'O7Q!#F?5Q3:O5!'nK%!%%9Q!y]-0Q4;!#9w'!#:4&Q!#t3$!%Jf&!}&-!s%$f2!+0N-3O2O2S<1!#bm&f4!%;d%!sY%f4!s?%<!#]R$2o!%$Y3!%$G7!#Pv$mp+01Af9p,1T!#Nz$@!#;$6O4Q;|e!~{36ZQ7CQ;!+$5$<2O2!|v$Q;z!tU&eg03Z>Q;sQ;tQ<2O3eO:!#[H/6!#8_'6O1Q;uQ;v!#UT$f6Q;R!$4m-!s+$Zi2]3Hn!#R[$]f0O1i2^1sn200112^!#:I$12Y1112O!sX$^Q2`f6Q!#\T/1H!#My%!'3E,S<3!#Rn'1O4Q1HQ<3!#Rl'1O4O5!tD%W!s+$XQ1Gf4p!+wD-Q;GQ!+w0/;GQ!+w0,ef;f5f8f6fEO8Q;F!$7?,;B!s3-:~!s3,OBi2_3sfE!s5$_!s+$1i2`2ST!s2$`i2a2WM!s2$ai2b3WMb!s3$bi2c2M!%+<$ci2d3MU!s?%di2e3dWD!s3$ei2f2FR!s2$fi2g3dSC!s3$gi2h9diet_hull!s9$hi2i3dHd!s3$ii2j3dH!s@%ji2k3dHa!s3$ki2l3zh!tm%li2m4zhS!#>o$mi2n4zhL!'mG$ni2o2C!xD%oi2p2MI!s2$pi2q2HB!s2$qOBi2r2m!sf%!%PY$`!s+$!t;%!uI%ci2s3zh!se%s!s+$!tt%e!s+$fi2t3zh!uh%ti2u3zhS!s3$ui2v4zhL!t,%v!s+$g!s+$!+9_$i!s+$j!s+$k!s+$li2w4zhS!#Aq$wi2x4zhL!s4%x!s+$o!s+$!+<~$qi2y3zh!uB%y!tA'z3zhL!s3$zO!sA%_i2{2_H!yn${i2|3HMC!s3$|!&69$!{D$00001012!#>D%!s_$HQ!'%\'6FQ6GO2!&}Q1!y`/!t9%!s-Ci2}3Hz!+7z$}i2~2!s2&~!tY712L!tY'!+oRaf4!#nN%!'pO2`!s;%!'pI,!$>T$O!+85g`O1O!+859!$;r%O2f_!+Qd9^!#lu-!z&%!|r&!w9%i302EQpB2130i311!s1%1i322RspB0132i332Rm!s2$3!xZ?0!su$42Rc!sR$4!sR+1!y-9i352C!{w$!+@~$3!#GD${i363HCS!sk$6!ysD!+W6lKO!#sx+!xP3K!xP4K!xPnK!xP=K!xP+J!xP:I!xP0i373HT!vh$37i383HT4!s3$8!x%E93HT3!sS$9!x&?!sS%:3HT2!sS$:!sSE;3HT1!sS$;!y+E<1K!sQ$!#Qf$p!s+$!+Vc$!yo$2`!s+$fi3=3FAM!sQ$=i3>4Hi3!t2%>!sG$Ni3?3t5'!s9$?i3@1i!s1$@o").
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
