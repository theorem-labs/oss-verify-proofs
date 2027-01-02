(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg F_syscalls StdioFiles Stdio_kit MonadF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_stdio_write () := KReplay.lz_vm "#$~KI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list00C=9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5AsanW=F_stdio_write7CANSEC1:StdioWrite4Body7data_ok!tx25Logic3and00C9!tsr3Lib3Mem8bytes_atC:!u}}4AImg5asegs!u?t4Spec5!vp$8to_!uE$C56Stdlib6ZArith6BinInt1Z2le!sB<3add!tly6Prelim7zlength!tP=powK!{2?2!sD=8positive!sKI3!sKG1!zO82or!|c4!s@&eq00K!|}A1C45stdpp9bitvector;definitions;bv_unsigned!v%>N02!wquLibA5ExecF3rng!wO@1C!sD+5Lists7ListDef5skipn!xP<6to_nat!~+|>!~+'_bound!tV=of!tV$!wr;6!zh%I!wr@2bv00C!xw76eq_ind!#6x;3nat00C;!#6w~!#6w6?!uM%_!#3-&K!#6o;1!uN88!uN%_rC4!vw&9micromega;ZifyClasses;rew_iff_rev!~L=max!snB5mkrel!tY9!t,%fl!siB6mkapp2K!}f;1!sfB3inj!sI68ZifyInst7Inj_Z_Z!u@Eapp!so?@!zQ%_!|0%_eq!vW34Znat5Nat2Z9is_nonneg!v|<8max_spec!#8Z=t!sB<>pow_po!t4'!#5D74True00!sj<:pow!sf&!#5jA2I!v65:ZM!vf,!t#$!|0$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2K!~1@!sEB1!u2N1!taK4!sO67EnvRing3Pol01!#7p?3!se66VarMap1t!sDB!w~7!sD,!wp75Tauto8GFormula08I!u\C7!sQ'0C!su;5eK!#6k>4uni!t\?4kind!w68!t|36!sJF5!sJF3!sJF4K!v8L1!xp>5PExpr!{pF3Op2!yA/!vc81!smI3!t_E!t8=6option!u%8!sk23!y%<8B!v;&!sH6!}$-CZ!sT$Checker_sou!y^?bool!#Cf>!sF$1!t@A=!t@0!sR6!|N&4find!#@,;3app!#B`:6firstn!t%+!sD%4List<!sA%_skipnI4ELinuxProcessSemantics?!s<2<MemImageType7Segment!#Pd=!x-'!#Nq|<!#Ck'!u}0!tV$3Nat3mi!uu8=!#A4%!v?&!#:V&5Arith8PeanoNa!sh,!#@F<in!#?y77iff_sym!#=O=7inj_iff!sIC!tN?8min_spec!#7B?1!#E4~!#E48>!#E,&_!#I{@3sub!~;E7!sIE4!uZ~!uZ:=!#Qz%!uYB6eq_dec!|326Specif7sum!#3R$!y]83not!#F,8or!#3e,!{?-:!t[$_all2!#C02!{<$2l!#C-5!z1-6inj_le!t\89False_ind!#F`A7!#Ij%!sMB9and_morph!#I/Beq!suGnot!su%!#<BE7!#FF75!uX$!#8#3!w:,2!tRB8or!tQ<!#;d55!#Th~7rng_sub!#6{w4Step8rw_cells!#an~!#anH5frame!#`G~!t@%Files:file!up&!t@~:F_syscalls7got_sspI!x:w5Cells4cell00K!t0~!t0$!#^4A7Z_to_bv!vw~!vw/9ssp_guard!#@2{7mem_inv!t/x5Frame5munch!#F,<prod!#F,>!sF$1!to~5wmono!t/~3stk!yoAD!#d},_in_range!sYA:bv_modulu!#^],!#H11Forall!#eZ~cF6acc_in!t1zStepF=rng_acc_litZ'!udC!#j+,!sG90!tz~F<sf_evtF_step!yj~3mkR!t,t6Common8PropExec7seg_romK!#h-C!#67AD!#67%_obligation_1K!#O@95Riscv5Instr5instr06!sRHmsize04!w<x6MState2MS!tYA7Prelude4tree02!sSO!#VjD1C!#RkI>!t,$!sE+:fetch_word!#UmA2!t0Z8is_ecallI!xCM0C!v;ADecodeC:d!s-$_any!xHx8!}n$ast?sf_install_load!{9A6bv_addC!xOIsext!#7vDextract!#d7=N!xrM6BvBase@le!#RL%to!xp&!xPX>machine_result01!xXA3Sem4core00K!sOJ1!vjI9bvmap_setI!u@Y=!u@'state!#[Gy!yl0load8_direct!#FB~cell02!t0~!t0%5!vP~ast=sf_addr_ztobv!#x/;trans!#;I~pExec9b_add!}u$!ukw4StepD!#D%'!#;m&!$-av!w&06!w&$2!t3~ast7s!#{A%!#BN}Aeff_fp!|q$_intro!#3uD3eff!#Jpu!td-;sf_acc_conv!#ZN7!#z3$1!z}~!z}%5!yb}!zy$F!zy7_rC!wJD5alu64!#C]Galuop!vJ~!vJ'7alu_add!#EnM:!|O~ast8sf_congT!taN7!#CHY<write_to_mem!uMx3Mem2wa!t&|3le8!wV~ast@!#DP,store!#BjQ=!|3$!#Bo&!tz~!tz&!tr$!#?_&!#5F~B!#7+%!t?$!#7,$!#3z|>!#fX&!$;C%!t7w!#@}$:!t5%size!#><}!#_i%!v[&c!y2}!t=$A!v\+!t>%ok!v_~5c!vZ|!t/%7cell_!$BHy!t1%6!wX~!wX$!{6,writ!vL~s8!vL$up!#gvyTacA!yk%lb_of!}U~!t9-u!t9~!t9'5dfact!t,|?!~X&tx!#F@%!t7{4ib!$Fr;7f_equal!$I_;!$+`5!$#-'9add_assoc!wJ}ib!#4Zz3Tac9!wJ+!t1|@!~F+frame_h!t8yMem:!$+'%!#AGz3Tac6wds_okI!x^|wdesc!#xBy!t/-1!v@|>munch!#7{$_w!#@6yFrame;wmono!#95}3Tac;stk!uC&h!#KVM!z@u!#Nv28!#Nv%i!#4M;7add_0_r!#5275proj1!$7l<leb!$5V<leb_l!w:y!#ZJ14!t3~!t3+!#qJN5!sRG;branch_cond02!$Co;4negb!#f}H6bv_eqb!v+~!#T#,1!t5~ast<sf_!v?&pc!z[=2!z[=eqb!$7\'4Bool!s'$>negb_f!$:p$!$Bd4!$=U-b_eq!u[t!#~],4evtF!vdx4Step@!#\e&lit_self!#3t~pExec6v!#3r$!#r'?9bv_!#^V$!#sKEn!sKFnot!#_:D2w!zny!#{B%6ret_pc!t1~e;!t1%_fold!uA~e6w1_lit!#5DM4!#=U~stk_release!}B~F9evtF_done!$r59x!$DL:ex01C<!ths!$A>M@!sE-_post".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

Ltac showregsM :=
  lazymatch goal with
  | |- context [MS ?R _ _ _ _ _ _] =>
      let pr n := (let p := eval vm_compute in (bv_key (Z_to_bv 5 n)) in
                   let v := eval cbv beta iota delta [tget mkR] in (tget p R) in idtac n ":=" v) in
      pr 1%Z; pr 2%Z; pr 8%Z; pr 9%Z; pr 10%Z; pr 11%Z; pr 12%Z; pr 13%Z; pr 14%Z; pr 15%Z; pr 18%Z; pr 19%Z; pr 20%Z; pr 21%Z; pr 22%Z
  end.

Section CANSEC1. Context {rc : runConstT}.
Definition STDIO_WRITE : Z := 0xc1c28.
Definition STDIO_WRITE_DEPTH : Z := 112.   (* [comment removed for export] *)

(* [comment removed for export] *)
Definition iovs_of (buf s : list Z) : list (list Z) :=
  match buf with [] => [s] | _ => [buf; s] end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma zlength_to_bytes : forall l, zlength (to_bytes l) = zlength l.
Proof. intros l. unfold zlength, to_bytes. rewrite length_map. reflexivity. Qed.
Lemma length_to_bytes : forall l, length (to_bytes l) = length l.
Proof. intros l. unfold to_bytes. apply length_map. Qed.
Lemma zlength_skipn : forall {A} n (l : list A), zlength (skipn n l) = zlength l - Z.of_nat (Nat.min n (length l)).
Proof. intros A n l. unfold zlength. rewrite length_skipn. lia. Qed.
Lemma to_bytes_skipn : forall n l, to_bytes (skipn n l) = skipn n (to_bytes l).
Proof. intros n l. unfold to_bytes. rewrite skipn_map. reflexivity. Qed.
Lemma iov_total_1 : forall b, iov_total [b] = zlength b.
Proof. intros b. unfold iov_total, zlength. cbn. rewrite app_nil_r. reflexivity. Qed.
Lemma iov_total_2 : forall a b, iov_total [a; b] = zlength a + zlength b.
Proof. intros a b. unfold iov_total, zlength. cbn. rewrite app_nil_r, length_app. lia. Qed.

Section StdioWrite.
  Context {St : Type}.

  Definition stdio_write_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (Fp : Z) (flags : word) (B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
      (l : Z) (lo : Z) (canary : word) (m : mem) (st : St) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 l) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch [(bv_unsigned sp - STDIO_WRITE_DEPTH, bv_unsigned sp); (Fp + 32, Fp + 64)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ rw_cells asegs m' Fp (file_cells flags (B + bufsize) B B wfn B bufsize fd mode lbf tail)
      /\ ssp_cells m' canary
      /\ st' = st.

  Section Body.
    Variables (RNG : footprint) (ra sp gp tp s0i s1i s2i s3i s4i s5i s6i s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32).
    Variables (m : mem) (st : St) (Fp : Z) (flags : word) (wend B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
              (buf s : list Z) (S lo : Z) (canary : word).
    Local Notation q := (bv_unsigned sp + -112).
    Let POST := stdio_write_post ra sp gp tp s0i s1i s2i s3i s4i s5i s6i s7 s8 s9 s10 s11 F fc Fp flags B bufsize wfn fd mode lbf tail
                                 (zlength s) lo canary m st.
    Hypothesis FD : fd = 1 \/ fd = 2.
    Hypothesis LO : lo <= bv_unsigned sp - STDIO_WRITE_DEPTH.
    Hypothesis GLO : GLOBALS_TOP <= lo.
    Hypothesis Fp0 : 0 <= Fp. Hypothesis FPLO : Fp + 232 <= lo.
    Hypothesis FSEP1 : Fp + 232 <= got_ssp \/ got_ssp + 8 <= Fp.
    Hypothesis FSEP2 : Fp + 232 <= ssp_guard \/ ssp_guard + 8 <= Fp.
    Hypothesis B0 : 0 <= B. Hypothesis BS0 : 0 <= bufsize. Hypothesis BUFLE : zlength buf <= bufsize. Hypothesis BShi : B + bufsize < 2^64.
    Hypothesis S0 : 0 <= S < 2^64. Hypothesis Shi : S + zlength s <= 2^64.
    (* [comment removed for export] *)
    Hypothesis SP47 : bv_unsigned sp < 2^47. Hypothesis B47 : B + bufsize <= 2^47. Hypothesis S47 : S + zlength s <= 2^47.
    Hypothesis SEPS : s = [] \/ ((S + zlength s <= lo \/ bv_unsigned sp <= S) /\ (S + zlength s <= Fp + 32 \/ Fp + 64 <= S)).
    Hypothesis SEPB : buf = [] \/ ((B + zlength buf <= lo \/ bv_unsigned sp <= B) /\ (B + zlength buf <= Fp + 32 \/ Fp + 64 <= B)).
    Hypothesis FC0 : rw_cells asegs m Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail).
    Hypothesis ST0 : stk asegs m lo (bv_unsigned sp).
    Hypothesis SSP0 : ssp_cells m canary.
    Hypothesis MI0 : mem_inv asegs m.
    Hypothesis BUFB : bytes_at asegs m B (to_bytes buf).
    Hypothesis SRC : bytes_at asegs m S (to_bytes s).
    (* [comment removed for export] *)
    Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
    Hypothesis RFP : rng RNG Fp 232.
    Hypothesis RB : rng RNG B (zlength buf).
    Hypothesis RS : rng RNG S (zlength s).
    Hypothesis RIMG : rng_aimg RNG.

    (* [comment removed for export] *)
    Definition frame (j0 : list byte) (w1 w2 w3 w4 : word) : list cell :=
      [CB 8 j0; C8 w1; C8 w2; C8 w3; C8 w4; C8 canary; C8 s6i; C8 s5i; C8 s4i; C8 s3i; C8 s2i; C8 s1i; C8 s0i; C8 ra].

    (* [comment removed for export] *)
    Definition data_ok (p : Z) (l : list Z) : Prop :=
      bytes_at asegs m p (to_bytes l)
      /\ p + zlength l <= 2^47
      /\ (l = [] \/ ((p + zlength l <= lo \/ bv_unsigned sp <= p) /\ (p + zlength l <= Fp + 32 \/ Fp + 64 <= p)))
      /\ rng RNG p (zlength l).

    Lemma data_ok_rng : forall p l, data_ok p l -> rng RNG p (Z.of_nat (length (to_bytes l))).
    Proof. intros p l (_ & _ & _ & R). rewrite length_to_bytes. exact R. Qed.

    Lemma data_ok_task : forall p l, data_ok p l -> p + Z.of_nat (length (to_bytes l)) <= 0x800000000000.
    Proof. intros p l (_ & H & _). rewrite length_to_bytes. unfold zlength in H. exact H. Qed.

    (* [comment removed for export] *)
    Definition iov_rel (iov : list (list Z)) (iovp iovcnt : Z) (w1 w2 w3 w4 : word) : Prop :=
      match iov with
      | [b] => iovp = q + 24 /\ iovcnt = 1 /\ w4 = Z_to_bv 64 (zlength b) /\ data_ok (bv_unsigned w3) b
      | [a; b] => iovp = q + 8 /\ iovcnt = 2 /\ w2 = Z_to_bv 64 (zlength a) /\ w4 = Z_to_bv 64 (zlength b)
               /\ data_ok (bv_unsigned w1) a /\ data_ok (bv_unsigned w3) b
               /\ bv_unsigned w1 + zlength a < 2^64   (* [comment removed for export] *)
      | _ => False
      end.

    Lemma data_ok_now : forall m1 p l,
      data_ok p l -> munch [(bv_unsigned sp - 112, bv_unsigned sp); (Fp + 32, Fp + 64)] m m1 ->
      bytes_at asegs m1 p (to_bytes l).
    Proof.
      intros m1 p l (BA & _ & SEP & _) MU. pose proof (bytes_at_bound _ _ _ _ BA) as BB. rewrite length_to_bytes in BB.
      destruct SEP as [-> | [S1 S2]].
      - apply bytes_at_nil. cbn in BB. lia.
      - apply (bytes_at_transport _ _ _ m1 _ _ BA MU). cbn [disjoint_from]. rewrite length_to_bytes.
        unfold zlength, STDIO_WRITE_DEPTH in *. lia.
    Qed.

    Lemma data_ok_skipn : forall p l k, data_ok p l -> 0 <= k <= zlength l -> data_ok (p + k) (skipn (Z.to_nat k) l).
    Proof.
      ltac2:(KReplay.run1z (kr_t_F_stdio_write ()) [] "#%tWp%1p%2p%3p%4p%5p%6p'2g0000S10g000NS11Q10O1Q!s6%nS12f2f1O2g0038S13g003SS14g0055S15p,1mf3g006\S16f2O1O4Q!sM$8AS17g008]S18!sI$9:S19Q10f2O2S1:O2S1;g00:_S1<g00;<S1=g00;ZS1>g00<?S1?O1O1S1@Q!s@$<dS1AQ!s%,>Q!sG'BO1!s/%CO1S1DO2S1EO2!tW%=IS1Fg00=cS1GQ!uW&f2g00>=S1H!s5$O3Q13Q1FQ17Q1;p,2loO2Q!u6$>]g00?GS1I!t?$!s%2!tN&JO1S1K!s2%LO1S1MO1S1Np,2spO2S1Of3O2O2!t0+Q18p,2FpQ1=Q!sW%PO2S1Q!tC$!sC0!so$RO2S1S!sj%O2!wT$?eS1Tp,3RNGf3Q1:O!t/&3!u+%AES1Uf!s8$7f2Q!w>%3O2S1V!sN%2Q18f5f3!ss$AcS1W!xb%BAS1Xf3O1f4O3O2pB1000f0Q14Q!x\&5Q16f4!xW&!t}%f6!t0&5O2S1YO2S1ZQ!wH&!uj$!w>,5Q!w97Z!w9,Q1Of6!vK/ZQ!v6+S!s@%!sD%!ut'6Q1Y!ut/Q18f7!t^&6O2S1[O2S1\!t^:6!t^8\!t^17!t^/\!t^/7!t^57Q1[O3!t\,Uf6!wM%!vC'!sZ&!wJ&9f7O2Q!wE$Q1Xf7O1f8!w@1!uH$9!sc&8!sa%!uB89!uB88f:!sb&9O2S1]O2S1^!uV1:!uV/^!uV/:!uV5:Q1]!uV+!tN0:!tN:;!tN&!~Q$_O2S1`!tN1;!tN/`!tN/;!tN5;Q1_!t/&!v|$:!v|%!u[';!v|0=f;!v|/;O1f<!v|1!u80<!u8:=!t'&<O2O2S1a!u51=!u5/a!u5/=!u55>!sq&=O2!u</=!u<%!t7'>O!~G'Ba!}/'@Q16f?O1f:O5!s_,@!t;&8f@g00DIS1bg00DiS1cg00EIS1dQ1IQ!#4L&e!sk&O2O1O2Q1<Q1@Q!#3g$f!t@&ElS1gg00FHS1hQ1cQ!s[%@!sW%h!tI,B!tI+BQ1bf0!sG%!sm$i201npB012!w'$cQ10f@O2S1ig00FgS1j!sv$6!ss,A!ss+AQ1bQ1i!st-g00HiS1k!#44+!tC$!sx%lQ16!xP,@O1fAO3S1mO1S1n!#4S,Q1l!v{%Q1mO2S1oO2S1p!|Y$S1q!{44Q1m!x{8p!xj0Q1l!xk/p!xk-!sA&!yH%r!xo+!tU$oO3S1sO2S1t!uT$IDS1u!tH$eO1S1v!uF$e!uF&Q16fA!tT%v!ux1CfAO2S1wf0O4i211l!w8$1g00IbS1x!uD$0!wf'!st&O1S1yO2S1zQ1lO3S1{!sM-g00JMS1|!yo&S1}O2S1~!sP$g00JjS20!sR$0!s[%O1Q10f0i221x!tJ$2!s>-!#9G$KOS21!s<%f1f0O3S22O1i231y!sX$3!s^%S23Q1zQ1~g00KmS24!t5'!s%/8!t<$!t7'!s198!tH+LSS25!s1&mS26!s?+MPS2!z$$1f0O2O4O2i241m!sh$4!zs%S28fBfBQ!sg$!{O%yQ1}g00N4S29!{m$!te+b!s%$!t]9h!si%!|-+!ud':!xK+}Q2!zT%!sy+X!sh0b!s:$!wY$0!sf,;g00NYS2<f@f@!tu&@O2O<S2=O<OB!y}$l!tK'lO2S2>O<g00OFS2?!}H&AO2S2@O1S2A!}<%Q1bQ!s7%BO2S2Cg00OkS2D!}W+F!#B2$PMS2E!s;+G!tp,!sx$FfA!#;G+fAQ1U!sL+2FQ1U!#=D&|!#3K'0g00PiS2GQ1@Q1DO2S2HQ!t0$Q1@O2S2I!tn'DO2!s?'E!#7m&!s+%S2J!sK'!sY$Kg00QQS2Lg00QmS2M!t&%f1O3pB0000i252Ha!vo$5S2NQ2KQ2L!si'!t'/!sF$OQ!tl&RO2S2PQ!ta,R!ta,f!ta3Q!s|&!tL&R!tL,!tF'R!tF1f!tF3Sp-0p-!{l,g00RQS2Tg00S1S2Ug00S]S2Vg00TIS2!#CM%U2S2X!s1&[S2YQ2Yg00V:S2Z!~a$2[O2S2\Q!sV$Q!sQ$Q2YQ!sD$2S2]!s9'ZO2S2^O3S2_O3S2`g00VYS2aO2Q2TQ2UQ2V!sj4[O1S2bO2S2cQ!t^'WES2d!s1&n!s-%XO!#Ge$2S2eQ2\O3Q!t7%fO3Q!t/2f!s7%1HQ2UO1O3O3O3Q11!s4$g00XmS2g!s{%YKS2hQ!#K&%2if1Q!s5%3O2S2jO4g00YiS2kQ10!sa$ZGS2lg00ZkS2m!s;'[VS2ng00\5S2oQ2og00\US2pg00]5S2qQ!sQ&Q2nQ!sG$Q!sB%YS2r!sB:^=S2s!sB7f5O6g00^aS2t!sb:_ES2u!uU%`0S2v!xv$>!v[+wg00`SS2xQ!sA&A!sA+y!ug$a:S2zO7S2{O7Q!tp9Q!tK9Q!tF$Q2yg00aZS2|g00bAS2}!t6$UO2S2~O4Q2zO7!shBwQ2xQ!sS+S30O7O7g00bdS31Q2oO1Q2l!sg9!u#W~Q2|Q2y!t=+2Q!wD:6O6S33O7Q!tT+!s~>g00cFS34!t1$!w2%?O2S35Q2wO3S36Q2xQ!sE%35Q2yO3S37!tR&O8O8g00ci!t,,pO2S38g00dKf0f2Q25g00e=S39g00e]S3:!#65$!s6$f=f!{;$Q3:O3dg00fi!wK%f1O3O4S3;i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!#9U$:i2;4__x!#=1$;i2<4__p!sP%<i2=4__p!sP%=!#4K1!#8o$f3!#>-'2!#8W,2!yI%3<!sD'Q1UO3S3!#Ge%!#D7&3O2f5!#9M+8f2f!sj$8f2f4O2O3!#6`-pB1129!s+$:!s+$;!s+$<!s+$=f0Q17fH!#Gz%IO2S3>!#7S&fHO2fHf5fJf6f:O7i2>7__arith!v?$>i2?7__sat49!s7$?i2@!s7%50!s7$@i2A!s7&1!s7$Ai2B!s7&2!s7$Bi2C3z48!s3$Ci2D3H!s3&Di2E4cstr!s4$EO4Q1{Q1g!uh&C!#C5%AO1!#G+$!#T--0!#DK+B!#DK$CO!xr$i2F1z!w]$FQ1uQ1vQ16!sI%!#De,fDf0O!#@s$1f=g00gHS3?Q1eg00geS3@!t%&A!t%%B!#EN$W!s<6O3S3Ag00hD!sC76!tA-CQ3AO4Q11g00heS3!tb$dQ1NO1g00idQ1eO1!#;x%3C!ud$v!s%$3Q14f4f3f2Q!tr$!#Do$!#IJ%4f5!sB%O4!s3&Q18f3!vY$cQ1ef2!#LR$f1O4!#<C&S3D!s|/f1!sb%4f3!yv$!sb,!#M6%f0O4O2!t:+!tT&2!}&'E!s|%Q3E!s|&6!sN%!s|%6f5Q18f4!s|,3!s|&2!t`,g00jF!t\'f0O5f1n20010!s#$12!s-%0i2G3bs!}'%Gi2H3bs!}F%Hi2I1!#@S$I!s+$4i2J4segs!s4$JQ11Q!w7$!vw/3D!|-$G!s+$H!s+$I!s+$4!s+$Jf0!x%'EQ!y$+C!xM%DO1O3S3F!y',!s?1Gf!#O=&4!sk-F!v1$!#L%,E!v4+Q3F!#QC%3G!w4%!sb/F!tO,D!t6%E!t6%H!sx3F!sx-H!#R=&W!sb6!s_3G!||&E!||'!s['E!s[%F!s[%!#^C/H!te,F!sL%G!t%7I!tb-!sV'G!sV%H!sV$!tu2!sB04!~o$h!sf3H!sJ%I!sf%!sG$!tA/K!#T9,!s}'I!sY%J!vX%I!~^&0f0g00klS3J!s~+!#UC&IO1O2O2S3Kg00lC!tI76!tF1JQ1bQ3K!tG1!sW0!uF1!t^&!u75L!so$!ta$JO!#N`$!sz0J!sz%K!sz%!u@'!#L@%JO2S3LQ1j!t'$6!v95!t$&IO1Q3L!z6'IO4Q!#S5%h!t1&g00leS3M!t@+!t,$KO2S3NO2S3OO3S3P!#Lj/!tJ$Qg00mES3RQ3Q!t=$NO1S3SO2S3TO3Q2!#ON'GQ1hO1!y6$!#S8&hQ1hg00m!s9&Q1bf1!sI$f!#W'%GQ1h!#5Z$g00n?!#Qv%!#==$!#SN%!t~'3Q!#PeC2;Q2<fJfJ!#PM%JO2O<S3UQ3OQ3TQ24!t`%!#RJ/3MQ!#RM%bQ3Rg00nbS3V!tC-3UQ3NQ3S!#Q0%3SO2OBO<Q2?!v%&W!#LX%!v2%XQ!#Pk$KO!#Pk%!#=3%KO!#Pf0!w?$YfK!#?5,K!#?5%Z!sO&3Y!#Pi2LO2S3[!#C?$oES3\f0!}F'0fNO2O1S3]!tG-f0Q!s6%!sv%R!s6&S3^f0!#fP,3]f0!sL,^Q3]!tD&3Rf1!t/,O!t/%_O2Q10Q2HQ2JQ2NQ2OQ2PQ2QQ2RQ!#OC&!#Ay00!#Mq<!s%%bO1S3`O1S3aO1S3bO2S3c!sR03aO2S3dQ2^O3!#Me%S3e!s~4d!s+$eQ3dO3S3f!si1`O2S3g!s:'c!#N\$3h!sw+!st3!sf+3gQ2_!sM3!tL53f!sy$!tk&i!sN'i!#OM0!#OS0Q2g!t\$!#OT%ogS3j!|K$f2!sA/Q2jf4Q!sA&O4!s2/O4f!sl'!sa'4!sa1hQ10f4O2S3k!sk=O4Q!#PS%!#K~;q!#L=N33!#MWF35!#L@'l!#O2Z!#P2'AQ1JO1S3mO1O2S3nQ2|!t/,!t\Hn!#LJ&7!#MW-!v,g!#Nl97O6S3o!tjA35Q!#Ri+>Q!uU'p!tz+!tBR8O6S3q!tBH~!v-O!#QvD!v~+Q!#S%{!v5+!uVBp!t^0!#S5I!v5'w!#Ra,O8O8Q38Q3;!#Q]$!#QQ$!#QH$pB0129!s+$:!s+$;i2K4__x!#={$K!s+$<!s+$=i2L4__p!#;;$L!#6D8!#QB$4Q2!#Pm'f3!#7`+f1f3O3S3r!#l-'3f6Q3r!sR$f7Q!#QM&7Q1Uf5O2S3sQ13Q3sQ17f5!#z#$S3t!ss&4f5O3S3u!#QR1!#Q^BK!#Qd-!s+$L!#Qj$T!#dc$!#;S$T!s0$f7!#9R+U!#9R$vO2Q3vfTf5f7f6f8f9fFO!vx%>!#QY$!#QN$!#QC&M!#QT%3!s7$Mi2N3z!#R<%Ni2O3H!s3&O!#Qg$!#Q`$!#QX'3PQ1uQ1hQ!#AL$K!#AL'L!vH%!#CN1N!#E_5L!#CB$M!#CB/1!st&f0!#C72!#?S$!sC$!sn1!tJ$6fL!#Hh&i2P2B!u]%Pi2Q1H!s1$Q!s7%!s+'0!sC$R2_H!s2$R!#Au$!#N+/!s/&!s^-!sj&Q1wf0O!zm%QQ1ng010EQ!#sv'2O6Q1kQ1qQ1t!vC$0g012FS3w!#Vz%AO2S3xQ1b!v[&@O1Q2@O2S3yO1S3zO2S3{!zs$!#tY$w!zg%E!#l_%FQ1x!#tt+3wQ2BQ!s[%|O2S3}!#~O%!sG2RQ1}Q2BO2S3~O2S40O2S41!sR%!#q~+7!#DE/7!s=&21Q17!#E7%1!#E7-S42Q3}Q41Q!#qZ^28!#n_&>Q3|Q40!st93w!stE!sJ$!u%$5!s+$!#rF%Q27Q3w!#rA+!sT$!#r<&43Q2B!s%$!sZ%BO2S44Q3zQ3~Q!#r=M2:Q3y!sZ$!#GSDQ!#GN$!#rR&=Q2@Q2BQ44OBO<OBOBS45Q1EQ1E!#ql&EO2S46!#Gc$!|x$p,1sO2S47O1S48!#qi+47O1O2S49!sP+f!uH$:O1S4;!sN-:!sN%!sx/3bufO2S4=O1S4>!sR-=!sR%?!#Hp%CO2S4@!#Hs/CO!#Hs0!sI$AfC!#Hs,C!#r[-4A!#Hp'S4B!s[&DO2S4C!vM$!#Hn/FO2O1S4!sE$E!#Hq-4DO!#Hq/!sI%F!#Hq/4D!#Hq,4FQ4D!tE'G!#Ht1G!t5%HO2S4I!xz$!#HwA!#9\30!#G}<cO3S4J!#Fn&d!#Gr,_!#FV%!#Go:`!#H3B!t3,gO3S4K!sy$S4L!s^:!tT/4L!tI,!#H:1!#H66Q3k!#H+2hQ!$7R%4Mf5!#GI,5!#H62jO4S4N!#GQqo!#F`GJO2S4OQ2x!#@s+S4P!#D,<!#CjB!sr%!#mj+4QO7O7S4R!#Fx~!#Fx'9O6!#C%D!#BJ,S4S!#J?ZwQ2|Q!#r6I!tD&!#Fw+S4TO7S4U!v3C32!#FSZ!v>9:O6S4V!uPH!x0,WO7S4X!#Hx_37Q2|g012c!t0$!#uo$@O2Q1IQ1CO1O3S4Y!#I=3!sx@!#sF$6g013F!s{$yQ4OO3O3S4ZQ2|Q!sv+!#Gv&!#GxN!s+$Ki2S4__x5!s4$S!s+$!#G~%!s+$Li2T4__p!#;t$T!#5Q>!#G^$5!#G+%3f4O3S4[!#Gj$6!s<+2O3S4\!#7#$]!sZ&8!sD&5!#s&+!#rx'5!#8v,^!#HQ%4O2S4_Q13f;Q17f4!#4-$`O2S4a!#A0$f4f6O2S4b!#AD/8!#H{$S4cQ3wf7!$A7$S4d!$+n3!#I'QS!#I14!s+$T!$BQ%!#\m$4e!#;r%!s3$f!s@$!#9q&M!#9q$gf7O2S4h!#IY$4gO2S4if7f5Q4gfLfNf6f8f:f>fDO!#IK$!#IQ5!s+$M!s+$N!s+$!#I8/i2U5cstr!#tT$Ui2V!s5$!#Fe$V!s+$EO4!#Dm,{O2S4j!v@$eQ1og013iS4k!x_$!$;i+4l!#Ft%rQ1sg015if@Q3xO2g016IS4m!x<&!s;$3S4ng016iS4oQ4nO1O2Q!sH+A!#GL%BO!y@$pQ4oQ4pO1!$<@2W!tP&BO1fCO3S4q!$BN8Q18fD!#A9$r!$=J%4q!xf%s!$<m04!#Oe+7Q4s!$<m-!sA%O2O2f!$:L%fB!tv&C!tv%!#Ia%!s;&DO2S4!s6%!#zi&0!ss$f!sH'EO2S4v!t?+!uO61O1fFO3S4w!uO=Gf1O2S4x!uO'w!uO%y!uO2x!uO/y!uO0x!uO'i2W2Hk!zu$Wi2X1k!~O$X!u7+Q4u!s\%4u!s1$!xI$7B!u17Q4vO1S4zfEO3S4{!u5=FQ4vO2S4|!u6'{!u6%}!u62|!u6/}!u60!sA$!tZ%\!si$zfEQ1xg018;S4~!|m&EO2S5!#im$bQ50O1S51O1S5!#U+%51!#EW$Q51O2S53!#M&%h!sw$~!}\$7g018UQ50Q51!#Hb%!sS%4Q52Q53!#k$HQ51!s%$4O<!#IA$5!vV$7!tJ'!#H-$!#FU%!#H++!#Ff-!tw%4DO2S55!#FK%!#Fh'!#H0-55!#iz1Q4HO!#hNA!u3&!#FC2\!#E?22]!$6a&56!#E<356!#D~3!#Dz2if1!#DM+S57!#DDp!#>V94O6S58Q!#d][35!#AD0!$4#$!#^=L|!#^=-!#==K<!#<X,FQ13f2!#][-!$69$!#]7+f1f2!$>4/!#:Q-<f0!yf'gO2!#9K$6O4!#9?,?!#9E9!#[E24~Q50Q4zO2eO4!#s{%WfCf0f5O7i2Y1e!s9$Yf0O1Q4oQ4t!#7g2fD!$R}9EQ4uO2S59!$Rv0E!~a-59!$Rv-!s@$O!#6E;DO1fEO3S5:!#46=f!|]$!$VZ%Q5:O2O2S5<!#4505!$VY-5<!#45-5!$VZ'f7!u[/E!tB/u!tk,!s;%!s6,!$#2,16f!{|$!v,&I!#8~%1!tJ%EO!$UU,JQ1:!$UN-I!xq%IQ!$`#&3Q4e!sn&L!#?R+4!#|4&f!sL$4o!#:p%K!$^;$!#<X;LO1f6O3S5=!vh=NfLO2S5!$W?%Q5!zV$S5?!vh2>!vh/?!vh0!$WT%O2i2Z2NE!zw$Zi2[2BB!s2$[!#:A&\2RR!s2$\i2]3T47!s3$]!s+$!#`p$!vw/GQ1!$`,+!v},!$7v%!s@+2S5@!w-4IQ5@!w-/H!w-%HQ5@!w-'!s?%KO2S5!$Lm$!$#H%!w8$!t+,!w>8J!t,$O1g0197!wC;K!yM,O3S5B!wI=M!tU%C!wI'B!wI%D!wI2C!wI/D!wI0C!wI'g019VS5EQ13Q!uN$!uK%!$IP%5F!ur%5AQ3ZO2S5Gg01:=S5HQ5AQ5F!sY,!#;O,UO1S5I!t%$:fS5J!sQ$AQ25p-0Q5!$Oi$!s1%Q5AO3e!$%^%!s%%!#b}242fKfK!$$A%KO2!tk'Q5I!#`HQ2ZQ1U!#_R&UO2O<S5KO<O6f2O4Q5GQ!u{%!xU%NO2S5!$M|$!#iQ$!v0+M!xK$S5N!v8&!sK-U!xh+S5OQ5HQ5LQ5N!sI/5IO2S5P!sL$Q5J!sG$L!v8'L!v8,LQ5L!v8EQ5MQ5P!#eoafNfN!v}&N!v}15KOBQ1fQ1f!vT'fO!#@1'fQ1fO3e!v^,OQ5E!{W,M!vQ+3S5Q!#8p$!s@+UO3O1S5Rg01;LQ5Q!s@+5I!uh0G!|/&!u$-!s9&23fMfM!u,&M!u,4<O!$=~$5R!xC$!wC$P!x3/S!#PB,fP!x$&EO2S5T!w8BS!sX%5IO2!w?cPfP!u8&P!w?7EQ1EQ4!#S\%!s5%!w7$f7O4Q5TQ48Q49Q4>Q4?!#CuB!#C+$!#`|8!$%L%1!s65hQ!#:3%!#`l$!#CS'!#CPAg01<5S5U!#B\T!$Qb+A!$QM'1O1S5VO2S5W!#\j06!#{m|5W!#^LG5W!#D[/!#DV-!#Et83O6!#Z]I!#D@'!|#$0!|A$g01<YS5X!$Ds%!#4Y'!{7$YQ17!$M8$2O2f!$Lb:<f0Q5XfVf8f:!#DC&i2^!$K~%!$K1$^!#DT9!#V7%i2_2T!#VI$_i2`3NE!s3%`i2a3BB!s3%ai2b3Hk!s3%bQ5XeQ5Xe!#qK%Z!s+$[!s+$W!s+$\!s+$]!s+$PfFf0fAf=f8f7f5f2O!#]A$Qf!~i$!#;N&4|!#Dj0F!#;1,4|!#Dj-!s@$!#7R$!#EW'G!#BP%!sB$S5!$yE1G!#;}-!$yE/!s@,!#=U5FO1fGO3S5[!#=O<HfFO2S5\!#=O&[!tO%]!#=O1\!tP/]!#=O/\O!#WL,!uF'!#Dp&HO2O2!uC1I!sq-18fJQ3>O2!uJ/J!#>D%=6!uL8IO1fJO3S5^!uL=KfIO2S5_!uL'^O2S5`O2S5!$uP0Q5_O2S5b!uR,!$uT-!sD&c!u#%!#Mi$!#|>&JO2Q!#|;'!$Bk&S5dO1S5eO2S5f!t}$!te1LfJO2S5gf0O2S5h!tY2g!w&/h!tV0!sA$!#|y+k!s|,5_!tb$bQ3LO1S5iQ!tL%jO2S5k!t/&S5lQ5bO2S5m!t,'k!t,$S5nQ5cO2S5oQ1xQ!sE+!s~+5iQ3R!#u~%!vp$pQ5iO2S5qO2S5rO2S5!#]f&S5t!t3$g01=PS5uQ!tC$Q!s<$!#:`AkQ5s!#}cb5_Q5_!#Xr&_O2Q5jQ5r!#}k_43Q5iQ5i!s|'!uo$vQ5eQ5q!#CpQ5d!sZ$!#}:KIO1Q5p!$G#IIfI!#=L%IO2O<Q3L!u-$v!#}m'5w!wj$!s'$!sP%!wz&O<Q21Q5bO1O6!#=T%3WQ3X!#=Z&D!#g_&5x!y0$3Q4f!#><%3[fL!#|U,L!#[K-3[!#j]+5y!yU&MO2S5z!sE$\f0Q3!|i${!s}&!$F9$_O!$F90!sI$|!$F90_!#|F,5|Q3_!t6'}!#|F1P!#Lg$S5~Q!#\lF!s%5!$FBA!s%$3bO1S60O1S61O1S62O1S63O1O2!s\061O2S64!#{H&cQ3d!#|m,S65!t;&!s/+!#|]+dQ3h!sN+6!#~$;!t6&3O2O3S67!t8,!#~0+]O3S68!#~3;!s[+!sz+64O3S69Q68O3S6:!s^1!tZ+!tc5!sp,!tc%2O2S6;Q6:!#~4;!#~<V8O2f7!#~9,6!$GI74Mf3!#a',6<O!$Fvq4VQ!#}k>!#Cb@y!$@Q04QO7S6=!$Ebs!#E6@g01>8!#a\+Q4SO7Q4TO7S6>!#|4d!#HD:{O6S6?!#GX|!$#o+6@Q4WO7S6A!vu[!#|nC!#JF&BO2S6B!#HyG!#Jx/!#Ju$2S6C!$L2/!$HSa!$rF/>Q1B!#4F$!#~a$=!%CJ,AQ5V!#LG$O1O1S6DO2O3Q2|Q!uB,!tV+!vAV!#~t$!v6J!uy&6!uy+!$#K+!$#OV!s+$Si2c4__x6!s4$ci2d4__x7!s4$di2e4__x!sh%!#gh$<!#8e>1!#~{/3f7!#;L,2f7O2Q4!#GS+!$9_&2O2S6E!sZ&8!$#W58!#pE+4_Q3uQ!#Ml'3t!#GR+5f7O2f9O2Q17f:f5!t6%!sA$<Q6DO2!%>J$!#EH,7f8O2S6FQ3wf9!%@[$!%>O$7f<Q6FO2!$#iE!$#uNc!s+$d!s+$e!#OH'!$Ir0VO2O1S6GO2S6Hf7!%Ia%Op,2lof5Q6GfUfW!$#[%BfGf=p,4FPLOO!#Oc$!$#dS!s+$U!s+$!$#R,xQ5o!#G4&!#|e$S6IQ5cO2Q5uQ5nQ5cQ!s7$!#F;F5wQ1QQ1Q!#],&Q!#B:'c!#B:95xQ5yQ!#AG$5{Q5}Q!#@7U!#>k2g!#v:,!$^w,6J!#=93;!#>`23dQ3gO!$=j<69!sO,!t3,]O3S6K!s[3!t>+!tG6!sm'4JQ6KO3S6L!t?C!#?+%0O2Q6L!t96!#?2e6O2!#>~-!#?23!#>ut3q!#>u$!#>+F!#<uD!#<7D!#;C~!#9^$6B!#9Q&P!#E[$M!#8>G!sc3R!sc%N!#;O;!#9w\!t_I!tI&!#9w6!#9sX!#9k$!#9O?F!$9d05!#9I/5!#9I2!#9?'6!#9?56!#9?,[Q!#`&-4_Q4`!#8m'4bQ18f8!wt%!#9;&8!wF$f4!#W/,4dQ!%T'$!sN/9!%>2$4c!#96G!#9&H<f0Q!#8]'!#8U0BfGf<O<!#8Ll!%&_%!#X:,5fO2S6O!#Z0&!#[X,6O!#Z$$!#[M$eQ5`Q!$9?'!#\y%O6O3i2f2S!#Z?$fi2g2S!$Vr$g!$ZB11!$ZB-!#a{&n201!sD&2!s/$!s'$!sF$Zf0O1i2h1s!si$12h!sK%12Y11120i2i2s!#c\$i!#]9&!$Y}$!%N+'wf0!$%c%Fg01>_!#yV%BQ3x!$;r$f3Q2AQ2C!#9rE!#k}1!$/jE!#5U86@Q58!$-EP!}H,!$-EX3Q5Y!%aF&1Q18!$-3$!$-5?17fF!#`}%GO2O2fFfHf8!$-:/!#hj:E!$^-%3}Q18fB!$Z?$6P!|P%41Q!s1$!#???!$]9$45Q6PQ6!#qM%!s]$O<!#pw&;Q4<!#?5%4@Q4BQ!$W,$4EQ4GQ!$Ucj3fQ2_!#=:34L!$TT8K!#=K&!#W?'cO!$6s%6QO!$UiA3gQ6QO!$U1C!$T>D!$R2D!$OGf!$N8-!#9uD!%A?/!#9Da!$LZ/!s+$!$LR?4]Q4^Q4_Q!$K/&Q18!$KF$Q3wf6!%f\%4b!#7r?!$JgX4eQ4fQ4hQ!$J07O=!|Y-!#IHc7Q4j!||%3xO2O2eO8Q1oQ4lO6!${8$!sQ$[!s+'!#rK+i2j3SE!$15$j!#7W&1!$js5012Q!s+$]!#7}'1!sL>P!sLHX!s+$1i2k1p!s1$ko").
Qed.

    (* [comment removed for export] *)
    Lemma data_ok_skipn_w : forall p l k, data_ok p l -> 0 <= k <= zlength l -> p + k < 2^64 ->
      data_ok (bv_unsigned (Z_to_bv 64 (p + k))) (skipn (Z.to_nat k) l).
    Proof.
      intros p l k D Hk LT. pose proof (bytes_at_bound _ _ _ _ (proj1 D)) as BB.
      rewrite unsigned_lit by lia. apply data_ok_skipn; assumption.
    Qed.

    (* [comment removed for export] *)
    Lemma frame_iov2 : forall m1 j0 w1 w2 w3 w4, rw_cells asegs m1 q (frame j0 w1 w2 w3 w4) ->
      bytes_at asegs m1 (bv_unsigned sp + -104) (iovec_bytes [(w1, w2); (w3, w4)]).
    Proof.
      intros m1 j0 w1 w2 w3 w4 FR.
      change (frame j0 w1 w2 w3 w4) with ([CB 8 j0] ++ [C8 w1; C8 w2; C8 w3; C8 w4] ++ [C8 canary; C8 s6i; C8 s5i; C8 s4i; C8 s3i; C8 s2i; C8 s1i; C8 s0i; C8 ra]) in FR.
      apply rw_cells_app in FR as [_ FR]. apply rw_cells_app in FR as [FR _].
      cbn [cells_size csize Nat.add] in FR. replace (q + Z.of_nat 8) with (bv_unsigned sp + -104) in FR by lia.
      eapply bytes_at_ext; [exact (rw_cells_bytes_at _ _ _ _ FR)|]. cbn [cells_bytes cbytes iovec_bytes flat_map fst snd].
      rewrite !app_nil_r, <- ?app_assoc. reflexivity.
    Qed.
    Lemma frame_iov1 : forall m1 j0 w1 w2 w3 w4, rw_cells asegs m1 q (frame j0 w1 w2 w3 w4) ->
      bytes_at asegs m1 (bv_unsigned sp + -88) (iovec_bytes [(w3, w4)]).
    Proof.
      intros m1 j0 w1 w2 w3 w4 FR.
      change (frame j0 w1 w2 w3 w4) with ([CB 8 j0; C8 w1; C8 w2] ++ [C8 w3; C8 w4] ++ [C8 canary; C8 s6i; C8 s5i; C8 s4i; C8 s3i; C8 s2i; C8 s1i; C8 s0i; C8 ra]) in FR.
      apply rw_cells_app in FR as [_ FR]. apply rw_cells_app in FR as [FR _].
      cbn [cells_size csize Nat.add] in FR. replace (q + Z.of_nat 24) with (bv_unsigned sp + -88) in FR by lia.
      eapply bytes_at_ext; [exact (rw_cells_bytes_at _ _ _ _ FR)|]. cbn [cells_bytes cbytes iovec_bytes flat_map fst snd].
      rewrite !app_nil_r, <- ?app_assoc. reflexivity.
    Qed.

    (* [comment removed for export] *)
    Lemma ok_path : forall (m1 : mem) (j0 : list byte) (w1 w2 w3 w4 : word)
        (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x28 x29 x30 x31 : word),
      rw_cells asegs m1 q (frame j0 w1 w2 w3 w4) ->
      rw_cells asegs m1 Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail) ->
      rw_cells asegs m1 got_ssp [C8 (Z_to_bv 64 ssp_guard)] -> rw_cells asegs m1 ssp_guard [C8 canary] ->
      mem_inv asegs m1 ->
      munch [(bv_unsigned sp - 112, bv_unsigned sp); (Fp + 32, Fp + 64)] m m1 -> wmono asegs m m1 ->
      stk asegs m1 lo q ->
      evtF asegs RNG (POST tt st)
          (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -112)) gp tp x5 x6 x7 (Z_to_bv 64 (zlength s)) (Z_to_bv 64 Fp)
                   x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 ssp_guard) x22 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 0xc1cbc) fc None m1 (seg_rom asegs)).
    Proof.
      ltac2:(KReplay.run1z (kr_t_F_stdio_write ()) [] "#/D<p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g00EIS10g00?GS11g00;ZS12Q!s%1g00<?S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g00idS1;Q10Q11Q15!s\%<O1pB1000S1=g000NS1>Q1<O1S1?Q1:!s%hg01@CS1@g0055S1AfIg008]S1Bg00>]S1CQ19p,2spO2S1Dg00XOS1E!ua3dS1FQ1FQ!ug'GO1S1H!s2%IO1S1JO1S1KO2S1Lg01AffHfGfFfEfDO5O4Q1@Q1AfJp,2Fpg01Cnp,5flagsp,4wendQ1Bp,!tb$9:S1Mg0!v4$Np,3bufO2O2S1Op,1Bp,3wfn!s0%7bufsizep,2fdp,4modep,3lbfp,4tailO;!tH+Kg01E`g00RQS1Pg01GOS1Qg01I1S1Rg01JSS1SQ19g01K9S1TO2S1UO1g00>=S1VQ1QO1O3!sv+LQ1TQ1PQ1QQ1Rp,6canaryO1Q!sQ+S1WO4g01LjS1XQ1AfMO2g01NKS1YQ!tQ$OlS1ZQ1NQ1NO2S1[g01PLS1\!s9%g012FS1]Q!w[$;<S1^Q!w+%_O2Q1DO4!tN$[Q!sW'!va$2FpQ1^Q!z@%`O2S1a!s>0!zS$bO2S1cO4!t{$[!uN$3S1dp,1mfNO3g01PlS1eQ1A!s9$O!s9$RMS1fQ1AfPp,2loQ1L!uU$Sl!yV,g0038S1gg008AS1hg00AES1iQ1D!sC$PMS1j!uF$1T_Q19O1O2!v3$UHS1kQ1Z!zn$0FHS1lO2S1mg01UiS1np,3RNGO1!ub$:Q1lQ!wr$!uP0!zn+!zf%2!zi+oO1S1pO1S1q!s7%rO1S1sO2S1tO2S1ug00U[S1vQ!s%7g00V:S1wO1!sc%x!s/%!s3%yO4S1z!ve$mO1S1{g01WLS1|!u#%!tk9H!sh/}Q1tQ1y!sK$5O1S1~p,3RFPg00LSS20!xF$~O2S21Q20g00e=S22g00e]S23O2S24g00PiS25!t7'!um%26!s6$!v'%p!t=&27O2S28Q1jQ1iQ26O2S29Q1h!s4$7O2!s?%g00:_S2:Q26!s<$S2;O2!#4W$!#4]%2<!s['!si$=g00QQS2>g00QmS2?!s`%f1O3pB0000i202HapB0120S2@Q2=Q2>!si'!t'/!sF$AQ25Q26Q!zf$2BQ!tq+1b!tq'Q!tl%!sH%C!tl3D!t/&!tW%1b!tW,!tQ'E!tQ1C!tQ3F!w>$Vg00S1S2!z8$>Q2G!~n$YKS2HQ1Nf1O2S2Ig00YiS2JQ1N!sE$]YS2Kg00ZkS2L!s;'[VS2Mg00\5S2NQ2Ng00\US2Og00^aS2PQ!sQ&Q2MQ!sG$Q!sB$_ES2Q!~j$0`0S2R!td$!xd$Sg00aZS2Tg00cFS2UQ1NQ!s<$bAS2V!sO$sO2O3S2WO4g00a:S2XO7Q!t:9Q!t5$Q!sm&WQ!sh&!z7$YO3Q2T!sB'S!sB'}O2S2ZO3S2[O4Q2XO7O7g00ci!t-,OO2S2\g00dKf0f2Q!zj$=cS2]Q!{&$f=f0f2O2Q23O3dg00fi!t%$if1O3O4S2^i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!xU$4!sr$gQ1hf0Q1Bf0!v0$S2_O2!xf$BQ2_!uY$!sC&!uG$`O2!xz$124f0!}v$O1i257__arith!t5$5i267__sat48!s7$6i27!s7&9!s7$7i28!s7%50!s7$8i29!s7&1!s7$9O:g01Y6Q1mQ!#56+O2S2aO6g01YWS2b!sC1Q1P!s7$zQ1{O3O3g01Z8S2cQ1A!#3u&4POSTQ2Xp,2stO2S2dg01[aS2efM!#61&LO2S2fp,2gpp,2tpfLfKfJ!sD'MQ1Np,!vG%gO2S2h!s@%!v%%2S2ifI!#=q+fCfBfAf@f?!sf'!#7/4!s%52!s/4!s5+!s8%!#4p%jO1S2k!s2%l!s,%m!#4w&n!#6C+!s$3S2oO2S2pf>p,2s7p,2s8p,2s9p,3s10!s+$1f=f<f;f:OOp,1F!u44!t}5!s>2!u['2kO1S2qO1S2rO1S2s!tP%t!s,%uO1S2vO1S2w!tv42S2xp,2fcg00bdS2yQ1:O1S2zfSg01]@S2{Q1AO1g01^iS2|Q11!#=m$2}!#8$,2!s%4F!s+1!u752Q1!ty$~!vO+30!tl3S31!s952g01_LS33Q2}Q32O2O3S34g01`?S35g01`kS36Q23Q!t|&oO1S37!vu'!s4$8O1S39Q33Q!s?%!t6$!so$:Q2|!s;&1FQ14O1S3;O1S3<!sT-0!sT%!t/&!wC$3=Q1s!sI$=!#5I&3>O5S3?!sq$!sn$@g01aWS3Ag01c6S3BQ1:Q!s+@g01cc!wX%3Cg01dPS3DQ1:f:O2Q3CO4Q!s5%DO2S3E!s8/JO2S3F!sr'C!s<%!zH$!s`&S3G!sS'!}<$O2S3H!tP1!s\&f@!sY+I!s8&HO2S3J!t+43s11!sR+KO4!t\+MO2S3L!u\7!t2'B!s^+M!s8%Q2iO2S3N!u969!sR+O!t0+LO2S3P!t&8Q2p!sW+Q!sU&FO2S3R!tS3<!sN+SO4!u5$2z!wg=!s\'C!s\+T!t?'hO2S3U!u168!sR+V!wD-t!wD$W!t,9?!sY+X!s8&GO2S3Y!sN3=!sN+Z!w@,Q2fO2S3[!u6?A!s_+\!s[&!#6j%1BO2S3]O2S3^!uB43s10!s_+_!wN+KO2S3`!t79>!sV+a!s8&EO2S3b!sN3;!sN+c!wM%O4!#5u7!#3v02wO1S3dO1S3eO1S3fO1S3g!#3@'2S3hp,2fcQ2zfSQ!#5,%O7S3iQ20Q!#Rt$2}O1S3jO1S3kQ3DQ3jQ34O2S3lO2Q2]Q3kg01e2S3mQ1AQ2xO2Q3lO3dQ20Q22g01f4S3nO2S3oQ!#?E%1fTS3pQ34O1Q3n!sR&1;Q1Zg01gTS3q!#N7$3rO1S3s!tD$rQ1\Q!s?$Q3?Q3@O!tR$t!tR&sg01h@S3u!s{&tO3dg01i1S3v!te$!uQ%fSg01j_S3wQ19Q2ig01kDS3xQ3=Q19Q3>O3S3yO3S3zQ1yQ1?g01ko!#Q2$lX!s-%m6f0O1O4i2:2bspB012:S3{Q3]!#4K$n6S3|!uA%o>S3}Q1=O2S3~!u6$}Q1=g01ogS40g020PS41Q37!xY$:f0!|g=!s+%cQ3b!#5$%`Q3GO4S42Q!#4Q+!zj&fIO2S43Q!#3u/NO2S44!su1TQ3NQ!#37$!#47'QQ3YQ!|=%S45O4S46!~PC!#6c$S47Q3UQ!}{%!}n+IQ3JQ3a!su%8Q!}+3MQ3FQ!|9%!#4W'XQ3RQ3SO4S49!{R&5!{R$!w|&x!{[&3@O2S4:O3!{%'O5S4;fTO4O2i2;1x!wb$;Q3|g021@S4<Q3iO2S4=g022GS4>Q1AfS!#Oq%PQ1Qg0245S4?!#XP&!#C`%QQ4!#A|'!sg$@O1S4A!#Vc'Q!s7%B!sS'B!s@,!#@L;!#>A3!#@#$!s$82O1S4C!s{2!#Z<%!sC%D!t@4O!s?%E!tb63]O1S4F!t|;!#Zf$O2!us+!u=6!#@a12Q2v!u-9!t3'F!t34!#[i&O2S4GO1S4H!t_3!s/,?!#Fh'fd!s|/A!sP5!#\[%!x$6^!wD-!s%qG!ur6!s$M2!tz4!#^h$!u_6g025WS4IQ!#X`9!s%~!s%~!s%/y!vOF!s$0S4J!s95K!s95L!s95M!s95N!s95O!s95P!#cK&2!#b2+!s$CS4QO3S4R!s:1S!v$<4P!tF5TQ3]Q3zf8!#;u&QO1Q3D!|o%O2S4UO2S4Vg0279S4WQ3zQ1t!#_p&g00DIS4XQ4TO1S4YO2g028eS4ZQ1:!sQ$!|5%BQ1C!#;c$O2S4[!#I/$2Q1ug029CS4\Q2iQ3=Q3>O3g02:nS4]!#6A%sO2O6S4^g02<]S4_!s='Q4TQ!#^n%sO2O4O5O:g02>BS4`Q4=O1O;g02?hS4a!#S[/9!te$:g02AVS4bQ4;O1i2<1vpB012<g02B>S4c!sW%!sR$uQ1yQ4^f0O6!s_%CfS4d!sU%S4eO6Q1k!#Ti2!#c>;2sO1S4fO2S4gO2S4hQ1yO4S4iQ1{Q!#b#1}Q4gQ1yQ!#a[&Q21Q24Q28Q2<Q2@Q2AQ2BQ2DQ2EQ!#]Y&Q!#]T-Q2IQ!#]@%Q2K!#[O8!#[f?S!#[P54fO2O3S4j!#[M%!#\QF4jQ!#\F'!#\,+Q2\Q2^!#[2$!#Z~$!#Zu$!#Zm9!vT%k!#Zm'4k!#Zm$!#Zc7!#ZX$!#ZM$!#ZB$!#Z7$!#Z+&Q2aO6Q!#Yj9!wT$O3O3Q!#Ye,Q2d!#?3%!#@K-!#?e8^!#?e'!#?T$S4l!#H%%!#GB,T!#Do&Q2|Q!#U<>!s;+!#U<?!yp%m!~8,!#Y&3S4o!s95pQ!#U7$4p!xE%qQ35Q!#U,'!#TO%pO1S4r!#TG+!so$!sU$s!sL&!#Te-!tH$!#Te%3=Q4f!#T]%!yP'tO5S4uQ3@Q3A!#D+5!#ET6Q4GO2S4v!#EU&44Q45!#PE$!vy+!#AM4!#K\/4w!w@5O7S4xQ20Q!#KL'4qO2S4y!#KL&Q!#KG$3hO2Q4yO3dQ!#K7&Q3pQ4q!#K2-!#Jr4!u[$O4O2S4z!#Jr&Q3u!s^%4z!su$!#Jh/T!#Ee&iQ!#J^'4tO3S4{O3S4|Q1yQ3{Q4G!v:$|Q!#Iw,Q40Q!#Im'4s!#ImDSQ3R!#Im%P!#Im%}!w?-!#Gk$!#Ic-OO2S4~!wq17!#Ic'!#I}+Q!#Hl,50!#U2D!#KC$S51!#I`5\Q43Q3X!tT%!|v2T!|v,!#K/'I!#K/+O4S52!#I]13hQ!#IR153fUO4O2!#IM'Q4<Q4xO2S54Q!#IC$T!#75$!#<F>T!|f455Q4GQ4|f9!#<F5HO2O2Q4WQ4|Q4g!#8m'4XQ55O1S56O2Q!#<1$4|!#<1+4[!|P%2Q4hQ!#;y'4tO3Q!#;t&!sF$6S57Q!#;o&4fQ55!#;o%!sD$4O5O:Q4`Q54O1O;Q!#;e34|!tG$bQ53O!#jx$<Q!#;V'4|Q4hQ1yQ57f0O6Q4eO6g00IDS58!#;c$DBQ3]!}e%59Q1:Q2]Q1:f0!#;Q,!#}c-O2O2S5:O3i2=1b!t=$=S5;Q!su$!sZ0!#?%%!t$%<!s^%=Q!sQ+5:Q5;!u_$:Q5:O2Q5=g02Ei!#~v-1BO2O6!#?{23]O2S5>Q!s{'?!vm$1B!s7%6!u7%Q5?Q5:O3e!s5'9!s5%g02GZS5@g02HBS5A!us&3S5Bg02Hn!v''!sn,BQ5:Q1:e!#9T:!|n0!}H1!#5V,~Q!|i'52!#5V%!#57,U!#9QAF!#9B<!#ND1FQ!#|5$!{;%C!{N5D!s95E!#9I%5EO2O3S5Fg02JWQ5A!#8z%!#9@-!sf$!#8z&7Q!#gR-!t<$!sA,!s\+4rO2O3O4S5G!#9:<!#4y1D!y,'S5H!vb?!#QJ5FQ3fO1S5I!uY+2S5J!w15O7!#9?/5FO2S5K!#9?14wO2Q5K!#9?25F!#9?@!u`$O4O2S5L!#9?-!s^$5LO3dg02KCS5M!|D$:!#4v%!v98!s+0ZQ3Y!#8S%L!#8S$5N!vX-!#e>%f0O2S5O!#8]0PO2S5!#g/051!#8]+!#8w'Q!#7i+S5Q!#8]D!#:3$S5R!#8]5!#:3$I!#8]647!#8]'!#:%+\!#:%+O4S5S!xT&!x,-V!x,,O2i2>1tpB012>!}^%f0O5Q4d!#IWDaO2S5T!#IB$5U!#IB71a!#IB~!#IBX1`O2S5VO3S5W!#IEM5WQ2YO3S5X!#IH`!tM%Y!#IH'5Y!#IHz!wZ$!#IH<!{'0!{g1!#36+5PQ!z~'5SO4S5Z!yc<!#IH<!#6f4!#IH<!s>%38O1S5[O1S5\!#6d-]!#6w2!s$3S5^!#7/&^!#7/$_g02LjS5`Q36!#I-5!sy$!#6o51^Q!tI$!#II+1`!#w$&`!t$%aO4S5b!#75%!v7&!#H^4!#6B0c!vV'g02MVS5dfVg02NZS5e!#AI-4J!sU%fO1S5gg02P6S5hQ5:O1S5iO3S5j!#IE,5k!#7+0_O2S5l!#7+15JO2Q5l!#7+3_!#7+Ab!#7+'m!#7+/_O1Q5m!#7+$QSS5n!#IJ-V!#IJ55aO3O3S5oQ1yg02SBS5p!~|$C!sD$:O2O2Q5jQ1=!#I\5!#6;;!s+%aQ3J!#7y$44Q!#yr$H!#5z+!{5,!#7l$QO2!{d1R!#7i'!#8'+Q!#6u+!#7fD!#9F&!#7c3TQ3`Q3\!#7c651!#7c+!#9/'M!#9/+O!#tH&!vi%5JQ4:O3S5q!#I@+f0!#I=35kO2S5rg02T?S5sQ1AfV!#IB'4JQ4DQ5oQ5:f;!#Hr5DO2S5tO2S5u!sD$lQ1yO2S5vQ4WQ5oQ1aQ5f!#Ht%5o!#Ht/!{{$2Q5T!#Ht+5a!#Ht,!sF$6S5w!#Ht'1`Q4J!#]e&`!#Ht%<Q4`Q5r!#]`%UnS5x!#Hy1!u4$Q4bQ40!}''!v1/O1!#I/+5oQ5TQ1yQ5w!#I/$dO7g02W]S5y!v70f;O5!#7L$Q1i!#6y$2S5z!#7H$!}K'g02YFS5{Q4S!~+%Q2C!$Bz$2ZlS5|Q1AfWQ5eQ1aO1S5}Q1R!}g&~f9Q4dg02\[S60!sN$!wY1g02^GS61Q5~O1f<Q5uQ2]!wc'g02_hS62!sT%O2Q5tO3eS63!wi&61Q4DO1O2S64O:O7Q1X!~N$dfWQ5}g02aKS65!t%$S66O3!u$$bmS67Q1AfX!y33~f=Q63Q64Q4dO;!$IA$Q5dfXQ5gQ66O3!sW$g02dVS68!s_&5~O3O4g02f:S69!#>=+`!vV$0DiS6:Q1<Q66O2S6;O1S6<f2Q24O6!$@F&aO2S6=g02geS6>!si/6<f3!sQ,BQ1aQ6<O2S6?!wH$S6@!y\'!sj$Ag02iPS6B!vb$NQ1aQ1aO3S6CO1S6D!{R$!$J0-^!#:H3F!#:<3!#:`1FQ2jO1S6EO1S6FO1O1S6GO1S6HO!#:8<6IQ!$#D82!t'4!$7`=O4O2S6J!y3$[O1S6Kg02joS6L!v6%!wd'lXS6!#Iz$!#A$%6N!s4'!tS'38O1S6OO1S6PO1S6QO2S6RQ2y!#A?%!s--!t8$SO5S6Tf3f2g00HiS6UQ6CQ1g!w-&6?!|;+!sq%VO3S6W!sG$>!s+&2>O2S6XO2S6YO2f1Q6UQ6WQ6YQ4!$OL$!xL$1~O2S6ZQ6Z!#gl+BQ1`!s?$O2S6[g02n8S6!x2+N!#B:%~!#5d%>S6]!xg%f1O6g02nUS6^!tt$[Q6Zg02o1S6!#47+1!z~$O6Q6UQ2>Q6XQ4d!s2&2>Q4dQ4dO4S6`O4S6aO4!{Q$oTS6b!sh&aQ6?Q6TO4eO7S6cg0313S6d!wY-!sD$S6eg032VS6fQ1Af^!sF$6!sF'Q2oQ1Wf0fAQ58!#6{$Q1lg00=IS6g!$Bn&oQ4XQ1yO1S6hO2S6!|I'j!|+,4Xf0!~o%kQ2oO2O2i2?1n!v8$?g00OFS6lQ!}=%m!}6&!|`%n!#HkXg00ZGS6o!$Hq9]5S6p!#I4U[Q2T!#I'%2oO2S6q!#H~M6q!#H~$6r!sl$S!#H~'S6sQ2yQ2NO1Q!teW!sw%!#JZI!#JL$!u/+O7O8!#JND!x[%2`!ul$!xf,!{}%tf0!{k%u!sN&6tQ1Bf1!~D&v!sX+6v!sX&w!xs&!$N},!#K$&p,5FSEP!sv$x!#K3@i2@4cstr!s4$@Q6gQ!z1/!zJ%y!t8&eQ!#8=$5iO2S6zg034@S6{!#;U$6|O6Q!{625{Q1WO1!zs%}!{8$!uQ$?!sw'!#:$-^Q5}Q66O3!|?%O4Q!|]%_!|]26I!$%b+2pO!$\f-6~f1fC!|u/!t`,6I!uD%70!|h%71!tY$kQ6I!vd%012?Q6mQ!|<[Q!|79Q!|2c6IO2S72!|2N72!|2%73!|2374!|2`!sw%!|2P!u/+!|2R6I!{X,I!{X%75!|2&7!z#'75Q!|$'6w!x7+!{u;1O2S77!{uA!{m,!y6&y!s}&eQ6zQ!{J16I!{J&6!$Jn$2S78!{J/!s_&!{J/_!{J+6IQ6~!{J+`!{J21L!$-X&IQ1yf_O2!{Z+f^!$-u'1Rf]!s3/\!s3/[!s3-!$e|/!s:+3s6i!s725!s734!s733!s732!s731!s730!s712ra!}k/!$+7379!s3/:f2fF!~091LQ4X!#o/;!s%;55!#BZ2S7;!#Bm3!x<$<!#30%=!#30%1L!#30Jp-!#F8$!s%%PQ2Gg00S]g00TIS7>!$]n$U2S7?!sG$xO2Q!s<$Q!s7&vQ1wO1O2!s6'wO2O3O3g00VYO2S7@!s{%Q7@!#4?&!vL%A!$`;,XmS7B!sz$!s+$!$`G$3O2f2g00ogS7C!}p$O4f1Q!s2+S7D!#4~w!#`:$!$`T$!$f#%2S7EQ2ZO3S7F!#<</!#=>F7E!#5',G!#5'+o!#5'U!tL$!tj&4O2S7H!t&&S7I!t$`!#bw%!#J<F!#JB&1FQ!$[0&!s$=S7JO2!u|$!tx,K!uzaHQ2Tg013FS7LQ!#e,/_O2S7MO3!t8+N!#99Ag00^=!s?7f5O6S7!y@I!#:f$EQ5VO3Q!$e^:KO2S7PO3S7Q!#9[,!s$%!#9a@i2A4__x!~&%Ai2B4__x!sB%Bi2C4__p!#x~$C!~$0!#4%&f1Q1}O2!#CO'6tf1!#:8$R!sG&2!sG$f3O2S7SQ1hQ7Jf!yr$TQ1hf5Q1]f3!vz$O2S7UQ6gf7!#5+&Bf5Q1`O2!$ew'4!u`&V!#:}/!s+5124!s+$A!s+$B!s+$Cf0!#6++!x:%WQ1aO2p,2lo!#LU%D!#D^&p,4FPLOp,3GLOp,2LOO8!#;vK!#5|$y!#5|%!#;v5!#7V$5{Q7:!#6`$!#;s-!s\&!#;s-`!#;s'1LQ7:O4Q!#W&06<f:!#V?$6=Q!#VZ3;!sA&@Q6AQ6DQ6JQ6KQ6cQ6eQ6U!#Qo%6YO2Q1gQ1g!#RR/1cQ1cO3S7XQ6XO2S7YO2S7ZQ2>O2!#PZ&YQ4dQ6aO4Q6UQ!sB$Q!#S@$7Y!t@$UQ!sd$!#Wj&cO2Q6`!#wS$d!#Py$35d!u&&dQ1Pg037DS7[g038eS7\!#T_7!s--!${K$7[Q7\Q!#U[+bO2S7]!sR7VQ7!${6&7^O3S7_eS7`Q7_g03:FS7aQ!${M%g!#?r17^f1f0fHQ24O<Q1Y!sN&Q5dfg!wh'O3g03;nS7b!$|$&h!sA%fHO6Q!$|>'Q5d!s?'!sZ&=US7cQ1Afi!$|I&!tL1f3fHO:Q1f!y&&i!sd'!$|x+Q5dfj!yA,=!w8$=f0O2S7d!x?$=f0Q5dfk!tH,!#u\C6VO2S7e!#u\$7f!#u\76V!#u\~!#u\X6QO2S7gO3S7h!#JPNh!#JP%i!#u\`!tM%j!#I1'7j!#u\z!wZ$O!#u\G!#lJ8DQ1:fTO!$iI/^O2S7k!s8/dO2!#n71!sh2Z!$an&7l!#nO3gO2S7m!tN?\!sd+n!$[q+!s@$fO2S7o!sV'!$gi&`O2S7p!sl3V!sl+qO!$giL]!s\+r!#oH5!sR1Y!sR+s!s8&aO2S7t!sN3W!sN+u!#p&6!sT2[!sT+v!$:^+!s@$eO2S7w!s\9X!s\+x!s8&_O2S7y!sN3U!sN+z!#q-&S7{!#mp$!#wV'f2!#{-S!$34:!s/'5[O1S7|!#C5-}!s/'~O!#C[<80!#{%%80O2O3S81Q!#z|:!sw$!sJ$2!$335!tJ$!sD$!#{&&6Q!#{&%6Q!s?%4O4S85!#{&%!v3&!$2N5!uL$3eO1S86O1S87!t}+2S88!vb'Q5df2Q!#{01KO1S89O2S8:O1S8;Q5h!$^W$8<O3S8=!#{-,8>!#{-/8!t+$?!#{-2cO2Q8?!#{-281!#{-@!u[$O4O2S8@!#{--!s^$8@O3dQ!#{%02!#{%584O3S8AO3S8BQ1yQ!#{#$5>O2S8CQ8=!#zzV7zQ7y!#3p$7w!#3i17v!#3Q3h!#zz17r!#36'!#3h+QQ7tQ!}0%!~bD!#5='!~X37l!tA&bO2Q7x!}}77n!}e+!#4Q'7sQ7pQ!#4/&!#{%0c!#{%$8D!#{%?8!vn$EQ!#z|$2!#<U%!#XT$!$gX5!$bz4!s/+!$fI&5~Q!$[W18FQ4KQ4EQ8BQ3]fD!#{s5EO2S8GO2S8HQ!#{h$8BQ6VQ8:!#{h%8B!#{h/!|a$2Q7e!#{h+84!#{h,!sF$6S8I!#{h'6QQ4K!#DF%!sD$!#{h'8EO1O;Q!#{c3!t|$!#{c%!}d&!vk/!#{c-8BQ7eQ1yQ8I!#{c'Q!#{^$!vq&8FfD!#{^$!#{Q2Q5{Q8F!~>%!#{L%Q!#{G$3Q5eQ6VO1S8JQ4FfFQ4dQ!#{:$3!s|'!vx&61Q4FO1S8KfEQ8H!#{8,Q62!sM%O2Q8GO3eS8L!#{3,E!#3]$M!#{303Q8JQ65!sz&NO3O2Q!#{%$4!tG2!te$8LQ8M!#{%14Q8;Q8N!#{%%Q68!sZ'FO3!#Js06QQ4X!#i[%8NO2S8OO1S8P!#zr06VO2S8Q!#K9-6QQ8P!#zm06VQ8PO2S8R!#zm$8S!xa'!se$TQ!#zh'6VQ6VO3S8UO1S8V!#Kp&L!si%!u'&MQ6R!za$NQ1^Q2rO1S8WO2!#J<36SO5S8Xf3f2Q6UQ8U!#LD+8R!xZ+8W!#8V$YQ!#wW+!s3$!#wW+6V!#eL$8ZQ8!#wW/6Q!#wW&8[Q!#wR'6]!u>%f1O6Q!#w:$8[Q8ZQ6!{\,!#w5+aO4O4Q!#vf&6VQ8RQ8X!#vf$8\Q6d!ur/8XO4S8]!#dY%:!sA$N!sA'!#v\'!#a[66!ws'^!w[,!#vD'8_!#pO'!#`_$lQ!x]%`!xV&!x,%a!#l|q!#tTf!#IRI!#ID$!#tTR!#t/26QO2S8b!#IJ'8b!y/&c!#t/5Q!#svB!s+$@Q6gQ!w[/6hO2S8d!#sn18<O2S8eQ6{!#>y%f!#VM'6}!xH$Q1hQ8R!#sT6:Q8J!~S$!#sT1;!yU26IQ6~f1!yU870!yU&!s4$8_!#s108`Q!y3s!#qUg!y3P!#qUQ!#q0-!y%'8c!#q05Q!#pwL!v|&d!#pw'8eQ!xX-78!xX/!#pb5;!xX+!#pb0<!xX2!#pb1v!#pb-u!#n`,ft!s3/s!s3/rO1Q!#n]/8h!#n]97<!yQ&i!yQ&!#mR/!yQ@!#bP/!#l@+Q!#k`D!#j#D!#iGD!#goD!#g#CQ!#fbQ7g!#fb,!#fIS!#fA$!#f9$!#f157RQ7SQ7TQ!#e<56Q!#e<&!#e2^7W!xY$!#e#s!yQ&d!#e#'!{~1!#e#-8h!#C;%!|8-!#e#5<!|8+1LQ8h!#A238P!#e#&!#@l6!#e#%8SQ8TQ!#@5'8\Q8]Q7`Q7_Q!#az+C!}22!#az%F!#az5C!tc'O3Q!#au+D!s<%fF!#au2D!sU/cQ1AfE!#ap'!tB0f3fF!#ap-E!s_'!#ap0F!v2,=Q!#af0G!t9-!$zuM1IO1S8jO2S8kO2S8l!#a{$8m!#a{78k!#a{~!#a{X!u3%nO3S8o!#a{M8o!#a{$8p!#a{`!tM%q!#?W+q!#a{z!wZ$!#a{ck!#a{0uO2S8r!s8/{!#a{Bq!#]A&8s!#UP3~O2S8t!tN?s!sd+u!#a{1}O2S8v!sV'!#a{&wO2S8w!sl3m!sl+x!#a{Mt!s\+y!#a{C!%L@'8z!s8&xO2S8{!sN3n!sN+|!#a{Er!sT+}!#a{1|O2S8~!s\9o!s\'90!s8&vO2S91!sN3l!sN+2!#a{'93!#T0$8!#a{`FQ!#aE?94!#aE%94O2O3S95!#aE%82Q!#`g'8j!#`g%8j!sK%6O4S97!#`g%!tw&!$\k4!#`W/9!#`W@MO1S99O2S9:O1S9;Q8<O3S9<!#`O,9=!#`O/95O2S9>!#`O188O2Q9>!#`O295!#`O@!uC$O4O2S9?!#`O-!s^$9?!#`OH96O3S9@O3S9AQ1yQ8CQ9<!#`DV92Q91!~9%8~!~228}!}r3p+01@!#`G18y!}Z+!~4,QQ8{Q!{T%!}-D!#3a'!||38!#ka&yO2Q90!|I78u!|1+!~u+8zQ8wQ!~S'!#`G/88!#`G$9B!#`G?9=O2S9C!#`Gp!s8&FQ4QO!$8-09DQ4MQ4FQ9A!#`R$4V!#`7%9AQ8kQ9!#`7&9A!#`7/!|1$2Q8l!#`7+96!#`7,!sF$6S9E!#`7'8jQ4M!#ZT%!sD$!#`7'9C!#`78!ta$!#`7%!}4&!v[/!#`7-9AQ8lQ1yQ9E!#`799D!#`7>9!$yd$!#`768kO1S9F!#`78!v]+8KfEQ4V!#`/1!sE$O2Q4UO3eS9G!#`/%8KO2S9H!#`&29FQ!#_z6!t2+!tP$9GQ9H!#_z39!#_z1!sZ'!#_z28jQ!#_g28kO2S9I!#Ey-!sL%!#_g/8k!#Z`$9J!#_g$9!#eJ&!se%L!#_g+8kQ8kO3S9MO1S9N!#_g+!si$!tp&!$Y+&8jO2Q!$&A4!#__$9O!#__&9M!#__+9J!$+}$9P!#_U,!s3$!#_U+8!%<p$S9QQ9Q!#_U-8j!#_U&9R!#_U/!u+$!#_U,9RQ9Q!#_U'!s]%!#_U78kQ9JQ9O!#_U$9SQ6d!u`/9OO4S9T!#_U'8k!#G|'9O!#_UB!vz%U!wI,!#_U'9V!#_U0!#Y5u!#_Bg!#FqI!#Fc$!#_Bb8jO2S9W!#Fi'9W!xt&X!#_B`!wH/6hO2S9Y!#_B'!#PU06}!wz$Q1hQ9J!#_/8!~C&!#_/3!y/1!#_/A!y/%Z!t6$V!#_/~!#_/l!xxP!#_/]!xn'9X!#_/`!v|&Y!#_/<!xX-!#_/7!xX'!#_/2!xX1!#_/0p+01N!#_2,p+01M!#^s,p+01L!s62K!s62J!#_>29[!#_><!y`%\!y`&!#_>~!#_>~!#_>~!#_>%8n!#_>~!#_>=8j!#_>i8k!#_>u!yQ&Y!#_>E9[!#BB%!|G-!#_>7!|G'1LQ9[!#@N6!#_>%!#@C6!#_>%9KQ9LQ!#?d'9SQ9T!#_>5!}A1!#_>?!#B{&!#_>0!s<$!#_>6!sU-!#_>1!tB0!#_>4!s_&!#_>2!v2+!#_>4!t9,!#Yn]p+01B!#Yq/!#3q$2S9]!s;2RO2S9^!#Yz?p+01H!#UC'_!#O16UO2S9`!t`BJ!sj+a!#Z'0p+01TO2S9!%y1'Q!s?,NO2S9c!su6D!su+d!#V|&e!#Z7F!#6d$!sb'f!#Z:Bp+01G!sU+g!s;,OO2S9h!sT6E!sT+i!te%j!#ZF@p+01I!sZ+k!#ZI0p+01SO2S9l!sb<F!sb+m!s;,MO2S9n!sT6!&$m'9oO4S9p!#R9,!#X=+f1!%IQD!$=L42!&I@$9!%IA+9r!#Z[4s!#Z[&!&/}$9tg03?:S9u!%I1+!$<a-!si$!%8}+1~!sA'~!%8x-i!%8x&i!s{%vO4S9w!%I//!y4/!wY59k!xw$_O4Q9lQ!v50!%H|786O1S9x!#[s-y!v\5!%H|19tO2S9z!#[E198O2Q9z!#[E3t!#[EAw!#[E'{!#[E/tO1Q9{O3dQ!%HwR9oQ9n!#3#$9l!%Hw$9|!~u,9k!~Z7VO2S9}!sn1f!~?+!~t,QQ9hQ!{y'~O4S:0!}eB!#4[%S:!%ZR59_!tP,PO2S:2Q9m!t&$:3!xJ4aQ5O!xJ&!#3i&9gQ9cQ9dO4S:!#Z}-!x4-2!%I'-pB!%H~$@!zd$h!#_#,vO3S:5O3S:6Q2h!#YW%:!%UV,2g!%|j$:7O2S:8!sK9!%nx%hO2!{&%2Q:8g03?fS:9!t>$=!t8$Q4]!sv'O6!#RR&!%Wh%O1S::Q:7Q2gg03APS:;Q2gO1O6O6!%K#B2p!#qA$:<!#qA-!$e7A9qO1S:=O1S:>!~F4:?!$euS!#3J$2lO1S:@!sw3!s$5S:AQ2o!#s&&4RIMG!#s'%6UQ1hQ:!${R$S:BQ!#Pf&Q:?Q:AO2S:CO2S:Dg03B1S:E!}+%g03BLS:F!s`'Q23O3S:GQ:B!#Bt$Q:BQ:G!s2%g03BiS:H!sS,4Q:GdO4Q!su'Q:FQ6tQ:C!sp+IQ:D!sp'DQ:I!s2'H!sN,4Q:I!#:n$!#qV@!wo$!#>f<!|j/!{w8!#5C'bQ!{f%S:J!{i>Q!%mSU!$Ng-!wv%!%z{4:L!#8\%:LO2O3S:M!%m/2!%J>-!sg$!sM$N!#8]&^!$O{$:O!sL&:OO2O3Q9vO5S:P!%ZX;!#5,1!#3Q$!$wq'2S:Q!#5>&9}Q9~!#hI$!v@+!#mM4!#8X/:R!#3J6S:S!#8[/:MO2S:T!#8[2yO2Q:T!#8[2:M!#8[@!ua$O4O2S:U!#8[-!s^$:U!%lr4!#lz'pQ!#4k$VQ1yQ3{!u{+!vJ$!%lj<:N!%ljC9dQ9c!#9D%b!#9D$:W!w=-a!#9D6WO2S:X!sn0:!%[6+!#9^+QQ!#8@,Y!#m1C!#:u%S:Z!#9A&S:[!#9D,k!tP,QO2S:\Q9gO!#m=5!#D^%_!#:x-9_!#:x,:]O4S:^!%m$19y!%m$2:_f3!#mE3:SO2S:`!%m$%2!#\E$Q1w!w[,:Vf>!$Mp4!%#m/O2O2S:aQ4WQ:V!si$!%:b'!${?$!#9s%V!#9s3p!#9s+!#:[+o!s9'4\Q2p!#9~/!sA&6S:bg03CI!s8$w!#gq%!#Bh$!%lu&:`!%lu8:VQ!%lu$:_!%lu4:V!#:6$Q:b!%lu'!$,EEQ1DQ!&mB-3;O1S:c!#3v$dO1S:eO2S:fO2S:g!#;=%h!$,X1loQ1]Q1D!s1$O2S:iQ:f!#9a+STK!$,fE!#`,4!$~n-2O2!$~]/:j!#YcB!$-,E!$yY$7EQ!$yN-:k!#Y5'!$//b7E!$//%:e!#7/$l!$/+M:l!$yf4!u#+2SO3O3S:m!#acK!#Y}$!w0'hf0Q1]f1!$xI&:n!$/a%1!$y'$!xc%!%=u+:o!$xT'1Q1]f2!$y^%:p!#bF2!#Y|$f0!x}'!#YK$3S:q!#YN@!#=XBh!$00K!#651!#:;+:XQ:YO4S:rQ2zQ:^!#:>%!#9w,3!#=XJ!#=^4!#OS66PO1S:!&\>$:!&\>$:u!#=l4!&AI3S:w!#>#&w!yO%x!&+052kO1S:y!#>/,v!#>/&z!sL&26!sD-u!#P%%84O5S:{!#>+/!v1%!vd0!#8?0:Q!#82,:]!#7d$|!$f-=!$f1$dO1S:}O1S:~O1S;!&];'S;1O2S;2!w@5O7S;3!#>90xO2S;4!#>91:RO2Q;4!#>93x!#>9A{!#>9&;5!#>9/xO1Q;5!#>943!#>9&fQ8AO3S;6!#>9Qz!#>9DiQ9h!#>9%`!#\K19f!{#-!#<d'XO2S;7!wv1Z!#>6'!#>P+QQ!#=2'O4S;8!#>6B!#?g$S;9!#>6';:!xu-aQ9^Q9_!#>%6!#Q+%_!#?]-9k!#?],;;!tT$!#=~-:R!#=~2;<f4!#=~3;3O2S;=!#=~%3!#mM5\!#mM1[!#m,1Z!s62Y!s62X!#mM1Q4K!xM,;6f=Q!#>`$;6Q:f!#fW%89!#>[';!#QP-L!$WN$;>O2S;?Q:g!sK7!#?$$fO2S;@!$f7&;?Q4\Q2f!$f7,!st'!#Qs-::Q;>!#=N&BQ1K!sf&S;A!#}V%;AQ;>Q6_!sH$!sE$3O4O6O6S;Bg03DnS;CQ1DQ:eQ1K!$g$+:eO2O5!#?i&;=!#?i8;6Q!#?i$;<!#?i4;6Q:gQ1yQ;B!#?i+!#7V1!#3;%!~Y7!$:S?!#6^1!s82!#Me-2Q:@O1S;!&%<,S;E!#6b2!s$3S;F!#6r%;FO2O3S;Gg03FSg03G?!#Mt5!sx$!#_P+!#7--;!&%v,11Q6EO1S;H!#Lp/!%_|$!tF%IQ33Q;HQ;I!tF%JO4S;K!#7E%!vM&22Q1:g03H1S;Lg03HOQ19!zb+!#FN+3O1S;M!#N15!vF3FQ2uO1S;N!v$7OO2S;P!sl6!#7g-!{L$Rn010!s#$20000S;S!#7x6!#7u/;GO2S;!#O02;!{i$!#O03;G!#7u@!vF$!#7u$!#O0/!s^$;UO3dg03I<Q1!#`d3!#5c4!#5A1:Q!#5A,!#4l$S;Vp,1Ff0!u[+4!#^4-i2D1y!{z$D!ww%Q;M!#5A%;2Q3xQ;H!s2$JO3O3!s?,4:O3!ve-101Q;Sg03JcQ;MQ;1Q;OQ;QQ3@!y;$!%nQ&;OO2!s1'QO2O9O4Q4dQ6^Q22!tF$ng03LN!vi&!yK$LiS;W!#4'$!#Tl-;XQ;XO2S;Y!w2&S;Z!s]'Y!#Z&$;[!#Ys%;[Q;Z!#Zq'MFQ!s[$!#E'%g!s\'Wf1f0!#Zf%Q2]Q1Nf2f1O3S;\!sn&!s;%1f0!sG%!s[%2f1!s[&!sL%S;]Q;\!sF,3!'#O'!tP,h!t9%f0n20!vb'1!zJ$000i2E1m!wW$E!#}o%!tx%;]pB1!s;$112?f0Q!uy$!$RLZ!#J+@g00`SS;^!%We+!$'[D!v<%0f0!u`$124!tq$!$PrC3i2F1H!s3$FO4Q;Ze!vZ'M!xF$eO4!|h'nQ;MO3g00El!s6&22g03NHS;_!#H,0!#i|CmQ:!#v:%9}!#@K1:1!#@K+S;`!#@N+YO2S;a!}419!#@N'!#@h+Q!#?W+S;b!#W^D!#A|$S;c!#iy5f!~0$k!#@K7Z!#@K'!#Ar'9a!#Ar0dO4S;e!#73+f0Q;PQ!#5W2!~w+5!~w-!#N:$=!#T;M5O1S;fO2S;gO2S;!&VO%;i!#S~4:iQ;g!#Sqd!#SUD!#Ruv;!&PK$;!&VuN;!&Vu+!#R\Z!#RK2!w0%!&W'+;!&W'%!#R;:Q!#R&a;!&W1:!yv&;R!y]5!#gyE!s52!#QG3!%xL+S;l!#>34!%T\3S;n!#AH&n!wn%o!&VF63O1!#A1,m!#Q9%;p!#Q95!tE$!#y~,^Q6GO1S;q!#z-%;q!sb%rO5S;s!#h]5!#3J',2raO2S;tQ!~u';d!#yw>!#Q5$!#T&+2S;v!}b7S;w!#@;0oO2S;x!#@;2RO2Q;x!#@;3o!#@;As!#@;'y!#@;/oO1Q;y!#Q245!#Q2+!#v@';rO3O3S;z!#Q=&2ra!v?$!#Q9<;p!#Q9DgQ:\!#7l$:X!#7l2Z!#7l-{!#7l+ZO2S;|!wg1c!#7l+!#8-'QQ9l!#6x%S;}!#7lC!#9E%S;~!#7l4!#9H$9aO4S<0!#7o4!#Qo%_!#9;-9f!#9;,<1O4S<!&VA2;!#Q?3<3f6!#Q?4wO2S<!&VA&5!#Q?5^!#Q?1]!#Pw1\!s62!#Q_6!#Q?/7;!xO%;zf?!#i@82ra!#i<$Q4WQ;zQ;g!$90+7;!#i9,;!&l$-L!|z$S<5O2S<6Q;h!sK6;@!}G%2Q<6!#QQ+;r!#QQ'!sD$!#QQ0<5!#QQ/!sf%S<7!#QQ%<7Q<5!#QQ+;q!#QQ'<8Q!#QL$;fQ1KQ7;!#FZ&f!#QL-<!&X-9;zQ!#QL$<!&X-5;zQ;hQ1yQ<8!#j7V6O1S<9O2S<:O2S<;!#<z$<<!#<z7<:!#<z~!#<z~<9O2O3S<=!#<zM<=!#<zs!w0%>!#<z'<>!#<z~mQ<<!#g~E;{Q;tQ;}O4S<?Q2zQ<!&VZ&!#9<,6!#gbP!#Wp:!s/$4mO1S<!$'\%S<A!#=13<B!s95C!#=D%<C!x8%D!#=D3!$7t'^Q!sg$!sM$E!#=?5!t@$2O3Q4tO5S<F!#<y/!uy%!#7a4;~!#=3&3s0iO2S<G!#7d'!#7S&<1O!$87:FQ!#=6/<H!vx5O7S<I!#=6/<DO2S<J!#=62vO2Q<J!#=62<D!#=6@!u^$O4O2S<K!#=6-!s^$<K!#=646!#=6+4{O3S<L!#='&3s0iQ!#=+@<E!#=+D_Q9^!#=+$;7!#=+1;9!#=+,<MQ;t!wS4!#<w&!#=9'QQ9b!#<'%N!s^%O!#<zB!#>S$S<P!#<z5ZQ:QQ9fO4S<Q!#<z5c!#<z+!#>I&:1!#>I,<R!#g83;v!#<w3Sf7!#<w3<IO2S<T!#<w%6!#<w5_!#<w1^!#<W1!#=/F!#<w/55!xC&<Lf@!#<x8!%~_$!#<y&<LQ<:!#<Z%!&lk,<L!#<t/4fO2S<UO2S<VQ<;!sK6;@!&m8&<V!#<t+!&m8%!si'!#<t2U!#<t/!sf%S<W!#<t&WQ<U!#<t+4f!#<t+X!#<t%<9Q1K!&m|+<9!#<t/T!#<t8<LQ!#<t%S!#<t4<LQ<;Q1yQ<X!#<tU2qO1S<YO2S<ZO2S<[!#<t%\!#<t8Z!#<t~!#<t~<Y!#7;$]!#<tN]!#<tt!w0$^!#<t+^!#<t~mQ!x6$!#<t<!#4U:<PQ!#9Z-!#43%<RO4S<_!#9]%!#9>,7!#SSS!#=8<!'Y1,<`!#<z4a!s95b!#=5&b!xQ%c!#=52!%dG-!sg$!sM$d!#=56`!#=5%3>O5S<e!#S05!#8`8!#=5&1iO2S<f!#8n'!#8]$Q2zQ!vV+!#}l8FQ:}O1S<gO1S<h!uU+2S<i!w,5O7S<j!#=E0cO2S<k!#=E1<HO2Q<k!#=E3c!#=EAe!#=E'l!#=E/cO1Q<l!#=E47!#SU,yO3S<m!#=E+1!#=ECd!#=EDkQ9l!#=E%a!#=E2c!#=E-n!wc3<P!$ZC4[O2S<!%pH,9`!#<[%pO!%&|D!#>v%S<q!|1/!tZ&9Q:QQ:1!tZ%r!#=O3~!#=O+!#>y&:Z!#>y+s!s^%t!#=R1<H!#=R3uf8!#=R4jO2S<v!#=R%7!#=R5`!#=R1_!#=21!#=bF!#}d0T!xP&<mfA!#=R:1!#=R-mQ<Z!#=8&Y!#=R+m!#=R/1sO2S<wO2S<xQ<[!sK6;@!'@d&<x!#=R+3>!#=R'!'@X$!#=R0w!#=R/!sf%S<y!#=R&yQ<w!#=R+1s!#=R+z!#=R&YQ1K!'AA+<Y!#=R/v!#=R9mQ!#=R%u!#=R5mQ<[Q1yQ<z!#SHV7O1S<{O2S<|O2S<}!#=R%~!#=R8|!#=R~!#=R~<{O2O3S=0!#=RM=0!#=Rt{O2S=1!#=R'=1!#=R~mQ!x6$!#SHB!#5H7!#9w&<oQ!#5&$S=2Q2zQ<t!#=R&!#9K+8!#SdM!#=C-!#=R3!$<6$O1S=3!#=:3=4!s955!#=M%=5!xL%6!#iz5:c!#iz-!sl$!sR$7!#=R5!tE$!#iz/:sO1S=8!#iz%=8!sb%9O5S=:!#=p/!v<%!v]&r!$i]A!&KX$!$nT&!#7v$S=;Q;|Q!#7h$!#T5;!#=n/=<!wI5O7S=!%A`0=6O2S=!%A`2<iO2Q=!%A`3=6!#=n@!ul$O4O2S=!%A`/!s^$=?!#=n48!#jE5=9O3O3S=@!#=y+2!#=yB=7!#=yDaQ9!'dG%;|!$Sl$=A!#=|,~!$<\,!{W3q!{W+!#=y'\O2S=B!sM'QQ9}!#=,&=CO4S=D!#=|B!#?U$S=E!#=|5cQ:QQ:!'e7$=F!yE3!#U$%_!}6%!sY&9!#?K'=G!y:%!#=y0i!#=y2=Hf9!#=y3==O2S=I!#=y%8!#=y5a!#=y1`!#=Y1!#>1F!#=y0P!xP&=@fB!#=y:2!#=y,=@Q<|!#=y&X!'XT$!#=~&=@!#=~/=8O2S=JO2S=KQ<}!sK6;@!}m%2Q=K!#=~+=9!#=~'!sD$!#=~0=J!#=~/!sf%S=L!#=~%=LQ=J!#=~+=8!#=~'=M!#=~&{Q1KQ4P!#=~&{!#=~-=I!#=~8=@Q!#=~$=H!#=~4=@Q<}Q1yQ=M!#=~U6PO1S=NO2S=OO2S=P!#=~$=Q!#=~7=O!#=~~!#=~~=N!#7H$R!#=~NR!#=~s!w0%S!#=~+S!#=~~mQ!x6$!#=~<!#4Z-!#3t-=;Q<oQ!#3U$S=T!#9l%!#9M,9!#TDM!#=p?!s%%:d!#=T-U!#=g4V!s95W!#=z&!&#4$=X!$$v6FQ3;O1!#>#/V!#>#&Y!#>#6U!#>#3dO1S=Z!#>#&Z!sb%[O5S=\!$jZ;!#9U-!#8F'!#=y'3!#=y'!#9n%S=]!#9q$=C!#P2$!w9+!$%N7<gO1S=^!v'+2S=_!w`5O7S=`!#>/0XO2S=a!#>/1=<O2Q=a!#>/3X!#>/A\!#>/'b!#>//XO1Q=b!#>/49!#>/6[!#>/$c!#>/+3!#>/CY!#>/DfQ9`!w$%<o!#>/%d!wX,<P!#>/<=E!#>/4]O2S=e!sM'QQ:X!#=8'f!#U&D!'Xd%=g!#>+&S=h!#>/,~Q:QQ;9O!$:@/=;Q!#?H';c!#?H-iO4S=j!#=y1=<!#=y3kf:!#=y4`O2S=l!#=y%9!#=y5b!#=y1a!#=Y1!#>1F!#=y0O!xB&=cfC!#=y:3!#=y-cQ=O!#=y,O!#=y-c!#=y0ZO2S=mO2S=nQ=P!sK6;@!}g%2Q=n!#=y,[!#=y+Z!#=y4m!#=y0!sf$S=o!#=y&oQ=m!#=y,Z!#=y+p!#=y%=NQ1KQ4O!#=y%=N!#=y/l!#=y9cQ!#=y%k!#=y5cQ=PQ1yQ=p!#kMVrO1S=qO2S=rO2S=s!#=y%t!#=y8r!#=y~!#=y~=!$9?$=u!#=yNu!#=yt!w0$!'%%+=v!#=y~mQ!x6$O!$jCG!#5[$!#9c'fO4S=wQ2zQ=j!#=y&!#9?+:!$%QPF!#=y8!%-u$S=x!#=W4!'}d3S=z!#=j&z!x9%{!#=j56O!#=e/y!#=e&|!#=e6x!#=e0b!#=]%1!#l=$=}O5S=~!#T^0w!#7w2!#7U-!#7}'!#=c'4!#=c&S>0!#7q0=i!#T^=!#=U/>1!w<5O7S>2!#=U0{O2S>3!#=U2_O2Q>3!#=U3{!#=UA~!#=U&>4!#=U/{O1Q>4!#=U4:!#=U6}O3O3S>5!#=U+4!#=UC|!#=UC:1Q9}!#=U$=B!#kY'=]O4S>6!#=G3g!#=G&S>7!#=J+^O2S>8!sP'QQ;7!w`&O4S>9!#=JB!#>{$S>:!#=J'>;!xs,!#>~$;c!#=J4!#>c&;~!#>c,><!#TB3=_!#=G2>=f;!#=G3>2O2S>>!#=G%:!#=G5c!#=G1b!#=#1!#=WF!#=G0N!x4&>5!&Po6!'&6+!#=G&>5Q=r!#=G,N!#=G,>5!#kB0bO2S>?O2S>@Q=s!sK6;@!}Q%2Q>@!#=G,}!#kB+b!#=G3>?!#=G/!sf%S>!$j7&>AQ>?!#kB,b!#=G'>B!#=G&qQ1KQ4N!#=G&q!#=G->>!#=G8>5Q!#=G$>=!#=G4>5Q=sQ1yQ>B!#kBVIO1S>CO2S>DO2S>E!#=G$>F!#=G7>D!#=G~!#=G~>!$:R$>G!#=GM>G!#=Gs!w0%H!#=G'>H!#=G~mQ!x6$!#=G<!#4L4!#4&-!#9[%!#4&'><O4S>I!#9^%!#9?,;!$%nP!#=U9!s/&JO1O1S>!s,&!%?J4>!+;G4>M!#=b%>M!xT%N!#=b2!%?7'1^Q!sg$!sM$O!#=]5>!%?{%Q96O5S>!%?Z6!#8g->7Q!#8I+!#7z&!#=G'5!#=G+!#8e/Q2zQ!vg+!$&#8!s%-!$pR+S>RO1S>S!ur+2S>T!wM5O7S>U!#=f/>NO2S>V!#=f1>1O2Q>V!#=f2>N!#=f@>!%@+'>W!#=f-!s^$>W!#=f4;!#=f+9@O3S>X!#=[+5!#=[B>O!#=[DZQ:X!#=[%e!#=[1Y!#=[2>:!#=[+Z!#=[+_O2S>!#ix'QQ;a!{`&!#S|D!#>~$S>\!#k&4!|Q&~!#=3$]!#=X/!yN+<P!#>q0!%?U2>1!#=X3_f<!#=X4UO2S>!%?U&;!#=X5d!#=X1c!#=81!#=hF!#=X0M!x1&>XfE!#=X:5!#=X-XQ>!#<+$LQ9!%$o+>X!#=S/8jO2S>aO2S>bQ>E!sK6;@!&-d&>b!#=S+!&-d%!si'!#=S2a!#=S/!sf%S>c!#=S&cQ>a!#=S+8j!#=S+d!#=S%>CQ1K!&/P+>C!#=S/!%AJ9>XQ!#=S%!%AJ5>XQ>EQ1yQ>d!#=SV8O1S>eO2S>fO2S>!%A5%>h!#=S8f!#=S~!#=S~>!%@+$>i!#=SNi!#=St!w0$!'':+>j!#=S~mQ>!%?9F!#57->ZQ!#4q'>!#4q/S>kQ2zQ>!%?9&!#9+,<!$%oP!#=S9!$VJ$S>!$lf4>!$lf4>!$lf&>!$lf$>!$lf7q!#T&->!$lf&>!$lf6>!$lf08W!#T&%!&l+%>qO5S>r!#=a/!v/%!s2&!#7?9!#81'!#=g'6!#=g+s!#7[+S>t!s,%u!#T09!#=H0v!wB5O7S>!$m/0>oO2S>!$m/2>TO2Q>!$m/3>!$m/A!ur$!#=H$!$m//!s^$>!$m/5<!#T05>q!#T0$!$m/'3s6!#=SC!$m0D;9Q;7!#=S$>8!#=S/!#=P3\!#jN4`O2S>{!{Z-|!#<\%O4S>|!#=PA!#>s%S>}!#=P:<P!sp%~!y71!s2'<q!|s/!#=M2T!#=M2?0f=!#=M4wO2S?1!#=M%<!#=M5e!#=M1d!#=,1!#=]F!#=M0L!x'&>zfF!#=M:6!#=M-zQ>f!#T#,L!#T#-!$le08WO2S?2O2S?3Q>g!sK6;@!}N%2Q?3!#=R+>q!#=R+W!#=R3?2!#=R0!sf$S?4!#=R%?4Q?2!#=R,W!#=R'?5!#=R&!%?3$L!#=R&!%?3/?1!#=R9!$le&?0!#=R5zQ>gQ1yQ?5!%?3;!~p&!~Q7Q!%w1J!#7,72Q!#M8$O1S?6!#6_3?7!s958!#6r%?!$8N$?9Q!%wJ-!#6L-!sd$!%>x+!sA06!#ck0_!#ck&_!s{%:O4S?;!#6g?!$|M%spO2S?<Q!#69$!#yw<>R!u=-2S?=!#6;6!#68/?9O2S?!$8z2>vO2Q?!$8z3?9!#68@!uC$O4O2S?!$8z/!s^$?!&S\$!%w=9!#4,->~Q5O!#3G5>s!#3G+S?@!v%+!u]-!'7g,O!%tf1!#7C,?:O3O3S?A!vy$!}+&?!&O>'DO2S?B!sB9!|f%iO2S?CO2S?DQ?B!sK37!~4$EQ?D!se6;@!%ZD%Q?EQ:!#9'$=!t`$!#_0&_!~/47W!~/0!%[+%?F!~/'FQ7W!#_0,_!~/'!~t1!%JE$;Q1D!%un$g03OiS?G!yv%1!%v#&!+P5%3QTp,2rag03S<Q!%d%$2S?HO2S?IQ!+PD&g03SdS?JQ19f0g03TIS?KQ19g03TnS?LO2S?MO3g03USS?N!${g&!#Do$=!+PR0^!'_g&?O!t-+Q!t%$Q?IQ!s}$f0!|^$!so9N!%AC&!%,d$?PQ1N!sl0!t6$f0O2!ss%Q?OO2S?Q!sw1i2G1z!s|$G!tm%!%'Z'!sq-f0Q!s^3!uH0!s>+Q!+Se,!sS520!sS0O2!t+%!t@%?Q!vV$W6!sD'!%Q%&?PO2Q!w}$!s='BQ?P!zS$Q:;Q?P!s;$!uo4!sM&?!+X%$!u53e!w64!sG4?Lg03X^O!$pv%!tt%:5O3S?RQ4\!s6%!%jB%!tO2?RQ?MO3S?S!v90!+Sh;!~l2?<Q!~M%S?T!~P<!#8q3!#8t-FQ:=!#844U!#84&U!#77$Vg03Z!#83&!&/~%!$Jq$=!#83/1!%6#21!$Je&9vO3S?W!#7z%!t|'!ui'!#4U6!#740VO2S?X!#741?=O2Q?X!#743V!#74AW!#74'Y!#74/VO1Q?YO!&/KU;cQ;a!#EU%[!#EU@}!#EU4!}L$Z!sG'QQ<o!#Da%!#[|C!#Fr%S?[!#ER;q!sm$?<!s<&=;Q!#Fh+s!#Fh-!#9'$!%O\,>!#9&5!zg/!+Pq%g03ZmQ1Af=!&@P'!#EQ1f!#EQ1e!#E11!#EaF!&Kv/?\f>fG!#Vt~!#V]N7P!%pe'!#UpS!#Um'1K!#UUZ8!&DK$!wE+!#H-&5{Q?!+N5$2O4!%O\xQ;^!u}'Q!%sd-!%ObK!t|$Bf0!uu$!#D-%!ut%f0Q1D!%OrB!sm%Q1DQ7<O3!#;3%7<!s:$!v2$@!v2$f0!%Kc%Gf1Q1D!+{U$!sF$?!vR&DO4g03\T!#6q+4<g03^:S?]Q!~h%!s/~!s/A=!s%$gQ2]Q4<f?Q3AQ2e!}9$p,2sp!,R>,>f=f<p,3s0ip!$gq$2hf;f:f9f8f7f6f5p,3s2!sC$3!s+$4!s+$5!s+$6i!,PT>4f3f2f1!,PT%!#7`40!#W',?^O3Q1g!&M7+f0!s7&!,e@'!s7'XQ1Af0O!'lD$!wY$0!wY,!s;$@!s;'FpQ9!s;'!s>+!&Y2'!s6'!&^t%O2Q2]p,2Stp,2s!s'%O3S?_O2!s$,S?`O2i2H2m'!y5$HO2i2I2t6!s4$IO2i2J2t5!s4$JO2i2K2t!y_%KO2i2L2t!{8%LO2i2M2a7!s4$MO2i2N2a!sl%NO2i2O2a!sl%OO2i2P2a!sl%PO2i2Q2a!sl%QO2i2R2a!#6i$RO2i2S2a!#P?$SO2i2T2t!sB%TO2i2U2t!sB%UO2i2V2t!,a%$VO2i2W3ms!uI%W!#:ZD<PQ<o!#:Z$?Z!#:Z?!#9m+!#;2$S?a!#:k4cO2S?b!#:k+=eQ=E!#:kH|!s|&c!#:k:=g!#:k3!tF+bO2S?!#A^'sQ=B!#;B%!#L}+!zs4@!zs/eg03^TS?fQ!~O~!~OT!x-E!v^+>{!v^&!&P_,jO2S?!%vt%!s;'20O2S?i!xYI!sp+hO2S?j!t0&k!xf422!&|h'>!&Sp,lO2S?!&Pu'CQ?d!sh&m!y%H!sn+iO2S?!&Je%!y3:!t2,!$KG%?o!yD<21O2S?!'k`&>s!t7,kO2S?q!ss-Z!ss&r!ybBO!#F9,?^O3Q?`!#Al%H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&QO!~y+!~s'!~m'!~g'!~a%S?s!}@$Q!{2~!{2A!{%\[!w4&tQ!x\'!w`+oO2S?u!ztRgO2S?v!s{&w!zt+!xi,QQ?qQ!xK'!zL9?k!z1;!{+%!yx0?i!sH'sQ?hQ?g!yMBN!yM-!#=p;!zp$!#=s~!#=sL!{?~!{?=p+01b!{4~!{49!{'\8!z-&xQ!#6/%!zN,nO2S?y!{'RfO2S?z!s{&{!{',i!{'-!z%,!{':w!{'<r!{'5u!{'-nQ?t!{'BM!{'K0!~#$!{-~!{-~!{-^p+01a!z~~!z~0!zu[=e!yx&|Q!#60%!z@,mO2S?}!zuReO2S?~!s{%@0!zu,u!zu-!ys,!zu:{!zu<!#D:4?y!zu-jQ?x!zuBL!zuJ1o!}q$!v#$!zx~!zx~!zxT!&8#+!zt~!zk_B!yn&1Q!#5p%Q?l!z^RdO2S@!$&g%@3!z^,y!z^-!y\,!z^9@0!z^<t!z^5}!z^-vQ?|!z^BK!z^K!zY&+01l!z^2!x6+!ze~!ze~!ze;!z]~!zT_!#SN%S@4Q!#5O%Q?q!zT@?o!z6,}!z6-!y4,!z6:3!z6<x!z65l!z6-zQ@1!z6BJ!z6K!z1&+01k!z6;!z?,!z=~!z=~!z=0p+01]!z1p!z$R?cQ!#4`%Q?h!yoAm!yo,l!yo-!xm,!#<_9o!yo<|!yo5q!yo-~Q@4!yoBI!yoK!yj&+01j!yoDp+01f!yr~!yr~012Pp+01\!yjg!yaSa!#Xw&Q?n!yaAr!ya,q!ya-!x_,!ya:m!ya;!zA%!ya1h!ya,@2Q?c!yaBH!yaK!y\&+01i!yaHep+01d!yd~!ydxp+01[!y\^!ySS[!#`X&Q?j!ySA!$nl'!xQ-Q!xQ/!yS:r!yS<4!yS5n!yS,?bQ?a!ySBG!ySK!yN&+01h!ySHdp+01cp+01b!yV~!yVnp+01Z!yNU!yER>}!#dv&Q?v!yEAt!yE,!xC+Q!xC/!yE:g!#:U;c!yE5j!yE-dQ?[!yEBF!yEK!y@&+01g!yEH!y@%p+01ap+01`!yH~!yHdp+01Y!y@L!y7S\!#n|&Q?z!y7Ax!y7,j!y7-!x5,!y7:t!y7<a!y75v!y7-ZQ>}!y7BE!y7K!y2&+01f!y7H!y2-p+01_p+01^!y:~!y:Zp+01T!y2C!y%S:!#l|&Q?~!y%A|!y%,v!y%-!x#,!y%:x!y%<[!y%5!$;}'sQ>{Q>\!y%BD!y%K!x|&+01e!y%H!x|4+01]!y%\p+01X!y+rp+01S!x|:!xsR=g!#jl&Q@2!xs@@1!xs,!wq+Q!wq/!xs:|!xs;!yS%!xs1~!xs-[Q>:!xsBC!xsK!xn&+01d!xsH!xn4+01\!xs`Wp+01V!xvhp+01R!xn1!xeSE!#h\&Q?b!xeA4!xe,~!xe-!wc,!#Y691!xe<\!xe4@2!xe-8!$,\%!xe>B!xeK!x`&+01c!xeH!x`4+01[!xe`Vp+01Up+01T!xh^p+01Q!x`$!xWR<q!#fH&Q?d!#83@c!xW+!wU,Q!wU/!xW:!$+^;!y7%!~>1!$3~'s!$3~-!xW<A!xWK!#J6,!xWH!xR4+01Z!xW`!xR%p+01Sp+01R!xZTf@Q6U!xF&?e!ueA!#FV-!ueG!u`4+01Y!ue`!u`-p+01Q!ue<!$7i,O3S@!,a7$!$?^'@O3S@6Q!$?a/!s:$7Q!$?d'@O2S@8Q!$?g'@!$?g+S@9Q!$?R'@!$?j+S@:Q!$?m-@!$?m&S@;!s9+!$?p%S@<O2S@=Q?_O2S@>O2S@?O2S@!tF$AO2S@BO2Q20!w_%O2Q@5eQ6UQ@6Q@BfC!s1$7Q@AfB!s1$8Q@@fS!s1$9Q@?f0!s1$:Q@>fR!s1$=Q?_!s/$;Q@<fKfLO4Q20!$AB+O!+;a'!s$G!#>=%?sO2eO5Q!&pF,g03^n!yX8!yI-!xs],1F!xS$!w<$!//j+!-0P-!//I&!//;9Q2g!'<J%!zr+1m!uy$!-s?'RQ?eO4ei2X2STpB212X!s+$Fi2Y2FR!s2$YODi2Z3sfE!s5$ZODODi2[3sfA!s7$[OD!s-YQ!&t34!&|h$!&j9-!&|i-4eQ;Mf0O!$Lx$FOD!t$5i2\4Heqm!s6$\i2]2m!-w>$]!s+$Xi2^2WM!s2$^i2_2MU!s2$_i2`3dW!sm%`i2a3dSC!s3$ai2b9diet_hull!s9$bi2c3dHd!s3$ci2d3dH!s@%di2e3dHa!s3$e!s+$Yi2f3GO!v{%fi2g5GUAR!t7%g!t0%!s{%!st%!sm%!sf%i2h2C!&x7$hi2i2MI!s2$ii2j2HB!s2$j!up'!s+$\i2k2m!$PB$k!s+$!x<%!$Q@$_!s+$`!tBA!s+$Y!s+$!-|y$g!sVF!-{s$i!s+$!t`2!s+$!wB&!s+$!tZ~!tZ=!s-&Z!z@F2efLQ!-{|/KfJfIQ2hQ2i!-{V6f>Q1Uf=!~%>!-yv$f9!#7j%!-x[%Q2zfR!{C0i2l4SPH!xT%lpB0!vR$0!vR$0!vR$0!uP$0!v$$0!ye$m2FC!s2$!'%7$Yi2n3x3!$M/$ni2o3x3!$M-$oi2p3x29!s3$pi2q3x28!s3$qi2r3x2!#;m$ri2s3x2!sZ%si2t3x1!sZ%ti2u3x1!sZ%ui2v3x1!$OW$vi2w3x1!$OV$wi2x3x1!$OU$xi2y3x1!$OT$yi2z3x1!$OS$zi2{3x1!tC%{i2|3x1!u+%|i2}3x1!tP%}i2~2x!t5%~i302x!t4$30i312x!t3$31i322!/+8$32i332w!t>$33i342w!t=$34i352w!t<$35i362w!sV%6i372j!t:$3!t4%ko").
Qed.

    (* [comment removed for export] *)
    Ltac sysret_fast ret :=
      zstep; zstep; zstep; zstep;
      let Hr := fresh "Hr" in (if_cases Hr; zify_cond Hr); [ | exfalso; lia ];
      zstep; replace (ret_pc (Z_to_bv 64 ret)) with (Z_to_bv 64 ret : word) by (symmetry; apply ret_pc_even; [lia| reflexivity]).

    (* [comment removed for export] *)
    Lemma loop_L2 : forall (fuel : nat) (iov : list (list Z)) (c : Z) (m1 : mem) (j0 : list byte) (w1 w2 w3 w4 : word) (iovp iovcnt : Z)
        (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31 : word),
      iov_rel iov iovp iovcnt w1 w2 w3 w4 ->
      rw_cells asegs m1 q (frame j0 w1 w2 w3 w4) ->
      rw_cells asegs m1 Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail) ->
      rw_cells asegs m1 got_ssp [C8 (Z_to_bv 64 ssp_guard)] -> rw_cells asegs m1 ssp_guard [C8 canary] ->
      mem_inv asegs m1 ->
      munch [(bv_unsigned sp - 112, bv_unsigned sp); (Fp + 32, Fp + 64)] m m1 -> wmono asegs m m1 ->
      stk asegs m1 lo q ->
      0 <= c < iov_total iov -> iov_total iov <= 67108864 ->
      implAM RNG (stdio_write_loop fuel fd (iov_advance iov c)) st POST
          (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -112)) gp tp x5 x6 x7 (Z_to_bv 64 (zlength s)) (Z_to_bv 64 Fp)
                   (Z_to_bv 64 c) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 iovcnt) (Z_to_bv 64 iovp) x20 (Z_to_bv 64 ssp_guard)
                   (Z_to_bv 64 (iov_total iov)) s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 0xc1d48) fc None m1 (seg_rom asegs)).
    Proof.
      induction fuel as [|fuel IH]; intros until x31; intros IR FR FC GOT GUARD MI MU WM ST Hc TOT.
      { cbn [stdio_write_loop]. apply implAM_unr. }
      pose proof (bv_unsigned_in_range 64 sp) as SPHI. unfold bv_modulus in SPHI. cbn in SPHI.
      unfold got_ssp, ssp_guard, STDIO_WRITE_DEPTH, GLOBALS_TOP, frame, file_cells in *.
      (* [comment removed for export] *)
      Ltac cont IH total iov' FR FC GOT GUARD MI MU WM ST DATA :=
        let rsp := fresh "rsp" in let ans := fresh "ans" in let Hdec := fresh "Hdec" in let ci := fresh "ci" in
        let Hans := fresh "Hans" in let Hcase := fresh "Hcase" in let Keq := fresh "Keq" in
        intros rsp ans Hdec; apply dec_writev_Some in Hdec as (ci & -> & Hans & Hcase);
        replace (iov_total iov') with total in Hcase by (rewrite ?iov_total_1, ?iov_total_2, ?zlength_skipn; unfold zlength in *; lia);
        apply implAM_from_evt; sys_nret;
        sysret_fast 0xc1d40%Z;
        zstep; zstep; (if_cases Keq; zify_cond Keq);
        [ apply evtF_done; replace (ans =? iov_total iov') with true by (symmetry; apply Z.eqb_eq; rewrite ?iov_total_1, ?iov_total_2, ?zlength_skipn; unfold zlength in *; lia);
          apply implAM_ret;
          eapply ok_path; first [exact FR | exact FC | exact GOT | exact GUARD | exact MI | exact MU | exact WM | exact ST]
        | apply evtF_done; replace (ans =? iov_total iov') with false by (symmetry; apply Z.eqb_neq; rewrite ?iov_total_1, ?iov_total_2, ?zlength_skipn; unfold zlength in *; lia);
          replace (Z_to_bv 64 total : word) with (Z_to_bv 64 (iov_total iov') : word)
            by (f_equal; rewrite ?iov_total_1, ?iov_total_2, ?zlength_skipn; unfold zlength in *; lia);
          lazymatch type of FR with rw_cells _ ?mf _ (CB 8 ?j0 :: C8 ?v1 :: C8 ?v2 :: C8 ?v3 :: C8 ?v4 :: _) =>
            eapply (IH iov' _ mf j0 v1 v2 v3 v4) end;
          first [exact FR | exact FC | exact GOT | exact GUARD | exact MI | exact MU | exact WM | exact ST
                | rewrite ?iov_total_1, ?iov_total_2, ?zlength_skipn; unfold zlength in *; lia
                | cbn [iov_rel]; DATA ] ].
      destruct iov as [|a [|b [|? ?]]]; try contradiction.
      - (* [comment removed for export] *)
        rename a into b. destruct IR as (-> & -> & -> & DB).
        pose proof (bytes_at_bound _ _ _ _ (proj1 DB)) as BB. rewrite length_to_bytes in BB.
        change (Z.of_nat (length b)) with (zlength b) in BB.
        rewrite iov_total_1 in *.
        assert (Zb : 0 <= zlength b) by (unfold zlength; lia).
        cbn [stdio_write_loop]. (apply implAM_sysk; [exact I|]).
        zstep. if_cases Kneg; zify_cond Kneg. { exfalso. lia. }
        zstep. zstep.
        replace (zlength b <? c) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
        change (iov_advance [b] c) with [skipn (Z.to_nat c) b].
        do 5 zstep. rewrite Z.land_0_l. zstep. rewrite Z.sub_0_r. zstep. zstep. zstep.
        if_cases Kd; zify_cond Kd. 2:{ exfalso. lia. }
        zstep. zstep. zstep. do 8 zstep.
        replace (sx32 (Z_to_bv 64 fd)) with (Z_to_bv 64 fd : word) by (symmetry; apply sx32_small; lia).
        step_ecall.
        split.
        { at_nodeA_red; split_spine; try reflexivity; try lia; try solve_rng;
            try (cbn [map concat length]; rewrite ?app_nil_r, ?length_app, ?length_to_bytes, ?length_skipn; unfold zlength in *; lia);
              try (rewrite unsigned_lit by lia; cbn [map length]; lia).
          1:{ rewrite unsigned_lit by lia. cbn [map length]. eapply rng_sub; [exact RSTK| lia| lia]. }
          eexists [(_, _)]. split.
          + rewrite unsigned_lit by lia. eapply frame_iov1. exact FR.
          + constructor; [|constructor]. split; [| split; [| split]].
            * cbn [snd]. rewrite length_to_bytes, length_skipn. f_equal. unfold zlength in *. lia.
            * cbn [fst]. apply (data_ok_task _ _ (data_ok_skipn_w _ _ c DB ltac:(lia) ltac:(lia))).
            * cbn [fst]. apply (data_ok_now _ _ _ (data_ok_skipn_w _ _ c DB ltac:(lia) ltac:(lia)) MU).
            * cbn [fst]. exact (data_ok_rng _ _ (data_ok_skipn_w _ _ c DB ltac:(lia) ltac:(lia))). }
        cont IH (zlength b - c) [skipn (Z.to_nat c) b] FR FC GOT GUARD MI MU WM ST
             ltac:(idtac; split; [lia|]; split; [reflexivity|]; split; [f_equal; rewrite zlength_skipn; unfold zlength in *; lia|];
                   apply (data_ok_skipn_w _ _ c DB ltac:(lia) ltac:(lia))).
      - (* [comment removed for export] *)
        destruct IR as (-> & -> & -> & -> & DA & DB & LTA).
        pose proof (bytes_at_bound _ _ _ _ (proj1 DA)) as BA. pose proof (bytes_at_bound _ _ _ _ (proj1 DB)) as BB.
        rewrite length_to_bytes in BA, BB.
        change (Z.of_nat (length a)) with (zlength a) in BA. change (Z.of_nat (length b)) with (zlength b) in BB.
        rewrite iov_total_2 in *.
        assert (Za : 0 <= zlength a) by (unfold zlength; lia). assert (Zb : 0 <= zlength b) by (unfold zlength; lia).
        cbn [stdio_write_loop]. (apply implAM_sysk; [exact I|]).
        zstep. if_cases Kneg; zify_cond Kneg. { exfalso. lia. }
        zstep. zstep.
        destruct (Z.ltb_spec0 (zlength a) c) as [DROP|NODROP].
        + (* [comment removed for export] *)
          replace (zlength a <? c) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
          replace (iov_advance [a; b] c) with [skipn (Z.to_nat (c - zlength a)) b]
            by (cbn [iov_advance]; destruct (Z.ltb_spec0 (zlength a) c); [reflexivity|lia]).
          do 5 zstep.
          replace (Z.land 18446744073709551615 (zlength a)) with (zlength a)
            by (change 18446744073709551615 with (2^64-1); rewrite zb_land_mask_l by lia; rewrite Z.mod_small by lia; reflexivity).
          zstep. zstep. zstep. zstep. if_cases Kd; zify_cond Kd. { exfalso. lia. }
          zstep. zstep.
          do 8 zstep.
          replace (sx32 (Z_to_bv 64 fd)) with (Z_to_bv 64 fd : word) by (symmetry; apply sx32_small; lia).
          zstep. zstep. step_ecall.
          split.
          { at_nodeA_red; split_spine; try reflexivity; try lia; try solve_rng;
              try (cbn [map concat length]; rewrite ?app_nil_r, ?length_app, ?length_to_bytes, ?length_skipn; unfold zlength in *; lia);
              try (rewrite unsigned_lit by lia; cbn [map length]; lia).
            1:{ rewrite unsigned_lit by lia. cbn [map length]. eapply rng_sub; [exact RSTK| lia| lia]. }
            eexists [(_, _)]. split.
            + rewrite unsigned_lit by lia. eapply frame_iov1. exact FR.
            + constructor; [|constructor]. split; [| split; [| split]].
              * cbn [snd]. rewrite length_to_bytes, length_skipn. f_equal. unfold zlength in *. lia.
              * cbn [fst]. apply (data_ok_task _ _ (data_ok_skipn_w _ _ (c - zlength a) DB ltac:(lia) ltac:(lia))).
              * cbn [fst]. apply (data_ok_now _ _ _ (data_ok_skipn_w _ _ (c - zlength a) DB ltac:(lia) ltac:(lia)) MU).
              * cbn [fst]. exact (data_ok_rng _ _ (data_ok_skipn_w _ _ (c - zlength a) DB ltac:(lia) ltac:(lia))). }
          cont IH (zlength a + zlength b - c) [skipn (Z.to_nat (c - zlength a)) b] FR FC GOT GUARD MI MU WM ST
               ltac:(idtac; split; [lia|]; split; [reflexivity|]; split; [f_equal; rewrite zlength_skipn; unfold zlength in *; lia|];
                     apply (data_ok_skipn_w _ _ (c - zlength a) DB ltac:(lia) ltac:(lia))).
        + (* [comment removed for export] *)
          replace (zlength a <? c) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
          replace (iov_advance [a; b] c) with [skipn (Z.to_nat c) a; b]
            by (cbn [iov_advance]; destruct (Z.ltb_spec0 (zlength a) c); [lia|reflexivity]).
          do 5 zstep. rewrite Z.land_0_l. zstep. rewrite Z.sub_0_r. zstep. zstep. zstep.
          if_cases Kd; zify_cond Kd. 2:{ exfalso. lia. }
          zstep. zstep. zstep. do 8 zstep.
          replace (sx32 (Z_to_bv 64 fd)) with (Z_to_bv 64 fd : word) by (symmetry; apply sx32_small; lia).
          step_ecall.
          split.
          { at_nodeA_red; split_spine; try reflexivity; try lia; try solve_rng;
              try (cbn [map concat length]; rewrite ?app_nil_r, ?length_app, ?length_to_bytes, ?length_skipn; unfold zlength in *; lia);
              try (rewrite unsigned_lit by lia; cbn [map length]; lia).
            1:{ rewrite unsigned_lit by lia. cbn [map length]. eapply rng_sub; [exact RSTK| lia| lia]. }
            eexists [(_, _); (_, _)]. split.
            + rewrite unsigned_lit by lia. eapply frame_iov2. exact FR.
            + constructor; [|constructor; [|constructor]]; (split; [| split; [| split]]).
              * cbn [snd]. rewrite length_to_bytes, length_skipn. f_equal. unfold zlength in *. lia.
              * cbn [fst]. apply (data_ok_task _ _ (data_ok_skipn_w _ _ c DA ltac:(lia) ltac:(lia))).
              * cbn [fst]. apply (data_ok_now _ _ _ (data_ok_skipn_w _ _ c DA ltac:(lia) ltac:(lia)) MU).
              * cbn [fst]. exact (data_ok_rng _ _ (data_ok_skipn_w _ _ c DA ltac:(lia) ltac:(lia))).
              * cbn [snd]. rewrite length_to_bytes. reflexivity.
              * cbn [fst]. apply (data_ok_task _ _ DB).
              * cbn [fst]. apply (data_ok_now _ _ _ DB MU).
              * cbn [fst]. exact (data_ok_rng _ _ DB). }
          cont IH (zlength a + zlength b - c) [skipn (Z.to_nat c) a; b] FR FC GOT GUARD MI MU WM ST
               ltac:(idtac; split; [lia|]; split; [reflexivity|]; split; [f_equal; rewrite zlength_skipn; unfold zlength in *; lia|];
                     split; [reflexivity|]; split; [apply (data_ok_skipn_w _ _ c DA ltac:(lia) ltac:(lia)) | split; [exact DB| rewrite unsigned_lit by lia; rewrite zlength_skipn; unfold zlength in *; lia]]).
    Qed.

    (* [comment removed for export] *)
    Lemma stdio_write_body : forall (x5 x6 x7 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
      implAM RNG (stdio_write (St:=St) fd buf s) st POST
            (MS (mkR ra sp gp tp x5 x6 x7 s0i s1i (Z_to_bv 64 Fp) (Z_to_bv 64 S) (Z_to_bv 64 (zlength s)) x13 x14 x15 x16 x17
                     s2i s3i s4i s5i s6i s7 s8 s9 s10 s11 x28 x29 x30 x31)
                F (Z_to_bv 64 0xc1c28) fc None m (seg_rom asegs)).
    Proof.
      intros.
      pose proof (bv_unsigned_in_range 64 sp) as SPHI. unfold bv_modulus in SPHI. cbn in SPHI.
      pose proof SSP0 as SSP. destruct SSP as [GOT GUARD]. pose proof FC0 as FC. pose proof ST0 as ST. pose proof MI0 as MI.
      unfold got_ssp, ssp_guard, STDIO_WRITE_DEPTH, GLOBALS_TOP, file_cells in *.
      pose proof (bytes_at_bound _ _ _ _ BUFB) as BB. pose proof (bytes_at_bound _ _ _ _ SRC) as BS.
      rewrite length_to_bytes in BB, BS. change (Z.of_nat (length buf)) with (zlength buf) in BB. change (Z.of_nat (length s)) with (zlength s) in BS.
      assert (Zb : 0 <= zlength buf) by (unfold zlength; lia). assert (Zs : 0 <= zlength s) by (unfold zlength; lia).
      assert (DBUF : data_ok B buf) by (split; [exact BUFB | split; [lia | split; [exact SEPB| exact RB]]]).
      assert (DS : data_ok S s) by (split; [exact SRC | split; [lia | split; [exact SEPS| exact RS]]]).
      change (bytes_at asegs m S (to_bytes s)) with (boxed (bytes_at asegs m S (to_bytes s))) in SRC.
      change (bytes_at asegs m B (to_bytes buf)) with (boxed (bytes_at asegs m B (to_bytes buf))) in BUFB.
      pose proof (munch_refl [(bv_unsigned sp - 112, bv_unsigned sp); (Fp + 32, Fp + 64)] m) as MU.
      pose proof (wmono_refl asegs m) as WM.
      unfold stdio_write, WRITE_MAX.
      destruct (Z.ltb_spec0 67108864 (zlength buf + zlength s)) as [BIG|LENS]. { apply implAM_unr. }
      apply Z.nlt_ge in LENS.
      cbn [stdio_write_loop]. (apply implAM_sysk; [exact I|]).
      carve_frame 112%nat ST.
      do 12 zstep. do 13 zstep.
      replace (B + zlength buf - B) with (zlength buf) in * by lia.
      lazymatch type of FR with rw_cells _ _ _ (CB 8 ?j :: _) => set (j0 := j) in FR end.
      (* [comment removed for export] *)
      Ltac cont0 total iov0 iovp iovcnt FR FC GOT GUARD MI MU WM ST DATA :=
        let rsp := fresh "rsp" in let ans := fresh "ans" in let Hdec := fresh "Hdec" in let ci := fresh "ci" in
        let Hans := fresh "Hans" in let Hcase := fresh "Hcase" in let Keq := fresh "Keq" in
        intros rsp ans Hdec; apply dec_writev_Some in Hdec as (ci & -> & Hans & Hcase);
        replace (iov_total iov0) with total in Hcase by (rewrite ?iov_total_1, ?iov_total_2; unfold zlength in *; lia);
        apply implAM_from_evt; sys_nret;
        sysret_fast 0xc1cb8%Z;
        zstep; (if_cases Keq; zify_cond Keq);
        [ apply evtF_done; replace (ans =? iov_total iov0) with false by (symmetry; apply Z.eqb_neq; rewrite ?iov_total_1, ?iov_total_2; unfold zlength in *; lia);
          let L := fresh "L" in
          lazymatch type of FR with rw_cells _ ?mf _ (CB 8 ?j0 :: C8 ?v1 :: C8 ?v2 :: C8 ?v3 :: C8 ?v4 :: _) =>
            pose proof (fun fuel x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31 =>
                          loop_L2 fuel iov0 ans mf j0 v1 v2 v3 v4 iovp iovcnt x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31) as L end;
          cbv beta in L; rewrite ?iov_total_1, ?iov_total_2 in L; unfold ssp_guard in L;
          eapply L; clear L;
          first [exact FR | exact FC | exact GOT | exact GUARD | exact MI | exact MU | exact WM | exact ST
                | unfold zlength in *; lia
                | cbn [iov_rel]; DATA ]
        | apply evtF_done; replace (ans =? iov_total iov0) with true by (symmetry; apply Z.eqb_eq; rewrite ?iov_total_1, ?iov_total_2; unfold zlength in *; lia);
          apply implAM_ret;
          eapply ok_path; first [exact FR | exact FC | exact GOT | exact GUARD | exact MI | exact MU | exact WM | exact ST] ].
      destruct buf as [|b0 buf'] eqn:Ebuf; rewrite <- ?Ebuf in *.
      - (* [comment removed for export] *)
        replace (zlength buf) with 0 in FR |- * by (rewrite Ebuf; reflexivity).
        rewrite !Z.add_0_r, !Z.add_0_l. rewrite Z.lxor_nilpotent. change (Z.b2z (0 <? 0)) with 0.
        zstep. if_cases Kb; zify_cond Kb. 2:{ exfalso. lia. }
        zstep. zstep.
        replace (sx32 (Z_to_bv 64 fd)) with (Z_to_bv 64 fd : word) by (symmetry; apply sx32_small; lia).
        zstep. change (0 + 1) with 1. zstep. zstep. zstep. step_ecall.
        split.
        { at_nodeA_red; split_spine; try reflexivity; try lia; try solve_rng;
            try (cbn [map concat length]; rewrite ?app_nil_r, ?length_app, ?length_to_bytes; unfold zlength in *; lia);
            try (rewrite unsigned_lit by lia; cbn [map length]; lia).
          1:{ rewrite unsigned_lit by lia. cbn [map length]. eapply rng_sub; [exact RSTK| lia| lia]. }
          eexists [(_, _)]. split.
          + rewrite unsigned_lit by lia. eapply frame_iov1. exact FR.
          + constructor; [|constructor]. split; [| split; [| split]].
            * cbn [snd]. rewrite length_to_bytes. reflexivity.
            * cbn [fst]. rewrite unsigned_lit by lia. apply (data_ok_task _ _ DS).
            * cbn [fst]. rewrite unsigned_lit by lia. apply (data_ok_now _ _ _ DS MU).
            * cbn [fst]. rewrite unsigned_lit by lia. exact (data_ok_rng _ _ DS). }
        cont0 (zlength s) [s] (bv_unsigned sp + -88) 1 FR FC GOT GUARD MI MU WM ST
              ltac:(idtac; split; [lia|]; split; [reflexivity|]; split; [reflexivity|]; rewrite unsigned_lit by lia; exact DS).
      - (* [comment removed for export] *)
        assert (NB1 : 1 <= zlength buf) by (rewrite Ebuf; unfold zlength; cbn [length]; lia).
        replace (match buf with [] => [s] | _ :: _ => [buf; s] end) with [buf; s] by (rewrite Ebuf; reflexivity).
        assert (XNZ : Z.lxor (B + zlength buf) B <> 0).
        { intros E. rewrite <- (Z.add_0_r B) in E at 2. apply Z.lxor_eq in E. lia. }
        pose proof (Z_lxor_range (B + zlength buf) B ltac:(lia) ltac:(lia)) as XR.
        replace (0 <? Z.lxor (B + zlength buf) B) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
        zstep. if_cases Kb; zify_cond Kb. 1:{ exfalso. lia. }
        zstep. zstep. zstep.
        replace (sx32 (Z_to_bv 64 fd)) with (Z_to_bv 64 fd : word) by (symmetry; apply sx32_small; lia).
        zstep. change (1 + 1) with 2. zstep. zstep. zstep. step_ecall.
        split.
        { at_nodeA_red; split_spine; try reflexivity; try lia; try solve_rng;
            try (cbn [map concat length]; rewrite ?app_nil_r, ?length_app, ?length_to_bytes; unfold zlength in *; lia);
            try (rewrite unsigned_lit by lia; cbn [map length]; lia).
          1:{ rewrite unsigned_lit by lia. cbn [map length]. eapply rng_sub; [exact RSTK| lia| lia]. }
          eexists [(_, _); (_, _)]. split.
          + rewrite unsigned_lit by lia. eapply frame_iov2. exact FR.
          + constructor; [|constructor; [|constructor]]; (split; [| split; [| split]]).
            * cbn [snd]. rewrite length_to_bytes. reflexivity.
            * cbn [fst]. rewrite unsigned_lit by lia. apply (data_ok_task _ _ DBUF).
            * cbn [fst]. rewrite unsigned_lit by lia. apply (data_ok_now _ _ _ DBUF MU).
            * cbn [fst]. rewrite unsigned_lit by lia. exact (data_ok_rng _ _ DBUF).
            * cbn [snd]. rewrite length_to_bytes. reflexivity.
            * cbn [fst]. rewrite unsigned_lit by lia. apply (data_ok_task _ _ DS).
            * cbn [fst]. rewrite unsigned_lit by lia. apply (data_ok_now _ _ _ DS MU).
            * cbn [fst]. rewrite unsigned_lit by lia. exact (data_ok_rng _ _ DS). }
        cont0 (zlength buf + zlength s) [buf; s] (bv_unsigned sp + -104) 2 FR FC GOT GUARD MI MU WM ST
              ltac:(idtac; split; [lia|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
                    rewrite !unsigned_lit by lia; split; [exact DBUF | split; [exact DS| unfold zlength in *; lia]]).
    Qed.
  End Body.

  (* [comment removed for export] *)
  Lemma stdio_write_spec :
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (Fp : Z) (flags : word) (wend B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
           (buf s : list Z) (S lo : Z) (canary : word),
      rw_cells asegs m Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail) ->
      bytes_at asegs m B (to_bytes buf) ->
      bytes_at asegs m S (to_bytes s) ->
      a0 = Z_to_bv 64 Fp -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 (zlength s) ->
      (fd = 1 \/ fd = 2) ->
      stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - STDIO_WRITE_DEPTH) -> (GLOBALS_TOP <= lo) ->
      ssp_cells m canary -> mem_inv asegs m ->
      (0 <= Fp) -> (Fp + 232 <= lo) ->
      (Fp + 232 <= got_ssp \/ got_ssp + 8 <= Fp) -> (Fp + 232 <= ssp_guard \/ ssp_guard + 8 <= Fp) ->
      (0 <= B) -> (0 <= bufsize) -> (zlength buf <= bufsize) -> (B + bufsize < 2^64) ->
      (0 <= S < 2^64) -> (S + zlength s <= 2^64) ->
      (s = [] \/ ((S + zlength s <= lo \/ bv_unsigned sp <= S) /\ (S + zlength s <= Fp + 32 \/ Fp + 64 <= S))) ->
      (buf = [] \/ ((B + zlength buf <= lo \/ bv_unsigned sp <= B) /\ (B + zlength buf <= Fp + 32 \/ Fp + 64 <= B))) ->
      (* [comment removed for export] *)
      rng RNG lo (bv_unsigned sp - lo) -> rng RNG Fp 232 -> rng RNG B (zlength buf) -> rng RNG S (zlength s) -> rng_aimg RNG ->
      (bv_unsigned sp < 2^47) -> (B + bufsize <= 2^47) -> (S + zlength s <= 2^47) ->     (* [comment removed for export] *)
      implAM RNG (stdio_write (St:=St) fd buf s) st
            (stdio_write_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp flags B bufsize wfn fd mode lbf tail
                              (zlength s) lo canary m st)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 0xc1c28) fc None m (seg_rom asegs)).
  Proof.
    intros until canary. intros FC BUFB SRC -> -> -> FD ST LO GLO SSP MI Fp0 FPLO FSEP1 FSEP2 B0 BS0 BUFLE BShi S0 Shi SEPS SEPB RSTK RFP RB RS RIMG SP47 B47 S47.
    eapply stdio_write_body; eassumption.
  Qed.
End StdioWrite.
End CANSEC1.
