(* reloc-zl14c *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg F_syscalls StdioFiles Stdio_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_stdio_write () := KReplay.lz_vm "#$_vI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00C99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib4Step8rw_cellsC:!t7x4UnpW5Plain4PImg5psegsC56Stdlib6ZArith6BinInt1Z3addC!x-@;bv_unsigned!x5>Z03!whG1C<!um~!um$=F_stdio_write:StdioWrite4Body5frame!wC~!wC&!tF%Files:file!xc&!yty4Spec6Prelim7zlengthI!wr?0!uw~!uw'F_syscalls7got_sspK!}2A2I!}2}5Cells4cell00K!t6~!t6-1!|gA7Z_to_bv!wQ~!wQ59ssp_guard!wSB1!#5_}3Mem7mem_inv!t5~5Frame5munch!#8E<prod!#:?-!sF81!#6?<sub!#5m?2!uX~!uX&wmono!t5~!t5%3stk!{8AD!#8y,_in_range!w@25Logic3and00!vs<2le!vr@!wU=2lt!trA:bv_modulus!vP~8StepFast;sf_evt_ste!#5U=uni!}$~!x0,mkRK!#AXB!zn{6Common8PropExec7seg_romK!#DlC!#6FAD!#6F%_obligation_1K4ELinuxProcessSemantics5Riscv5Instr5instr06!sRHmsize04!x2=bool!x2~ib6MState2MS!u#A7Prelude4tree02!sSO1!y4D!sH3!~,%2eq01I!s@;0C!tQ:?!s<2>!ta$!sE+:fetch_wordI!w=A0!w]B2!tPZ8is_ecallI!yeM!ud<!w7&DecodeC:d!s-$_any!#46~!#46&?sf_install_loa!#IjA6bv_addC!yQIsext!wG<3nat!#N{-!sE71!#7YDextract!#8d=N01!xTK6BvBase@le_bytes_to!y|$K!y<Y>machine_result01!yDA3Sem4core00K!sOJ1!wPI9bvmap_setI!u@Y=!u@'state!#Rk~!zX1load8_direct!#Hk~!#Hk,2!t6~!t6/5!vb~!vb+=sf_addr_ztobv!#AS;6of_natC!#7O68eq_trans!#>=~!#>=,9b_addsext!#Yh~StepD!#Ei'!#>g&add!w\~!w\+6!w\$2!t9~!t9+7sf_refl!xI<ind_r!xI~!xI/5!w$~!w$$!xE$F!xE7_rC!#6QC5alu64!#C{Galuop!#C[{!#G83alu_add!#F:M:!ys~!ys+8sf_congT!tgN7!#BPY<write_to_mem!uS~3Mem2wa!t0~3Mem3le8!wh~!wh+@!#Cd,store!#A@Q=!|Q$!#AE&!u$~!u$0!tx$!#>5&I!#DP?!#k]~4Step>!#k]&_boun!#4k~!#>[$:!t;%size!#\I<pow!#;c~StepD!#_m%!wS%_c!xo$!#OJ74True!#R?~!t_%A!wO+!t`%ok!wR~!wR%5c!wM$!t5~!t5$7cell_at!t7~!t7%6c!}}~!}}$!|A2writ!v^~!v^&8!v^$up!}S~b3TacA!z7%lb_of!~l&!#Xd;!#py$!t_~!t_-u!t_-!t?~Tac5dfact!t3~3Tac?!#3x%tx_introK!t=~Tac4ibnd!#]U93and!#]V9!#5L$0!#G~77f_equa!#HC86eq_sym!#8';9add_assoc!x;~!x;$ib!#6C~!t3%9!x;+!t7~3Tac@!#3{'frame_h!#bT8or00C4!wA&9micromega;ZifyClasses7rew_iff!sMB5mkre!#Mn9if!#N4&!si@6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morph!u1Ceq!vB$!{+24Znat5Nat2Z9is_nonneg!{Q<>pow_po!sND:pow!sJ&I!te5:ZM!tp,!s_$!yt$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'!z17!su%5eKin!#i<=uni!t\?4ki!#4k$!t|D6!sJF4K!uHL!tA77EnvRing5PExpr03!sIE2!sIE1!tbD3Op203!w$<8B!u&&C!yQ@CZ!sT$Checker_s!#=u$!sX?=!sX0C!ye<4fi!#=/~b3Mem:!#?V$_le8K!u'@!|002!vzD5Psatz!yS8!sO82!tLN1!}V@3!sD@!z=F4!{WF3!#:3~Tac6wds_okI!#=_~ac5wdesc!$4+~!t5/1!vR~3Tac>munch!#JY$_w!#Sw~!$%2$;wmono!#Kq~!uQ+;stk!uO&h!#^qM!#[pz!#bE28!#bE%i!#<w;7add_0!#gV{3!#jC44!t9~!t92!$+IN5!sRG;branch_cond02!#P:;4negb!#wnH6bv_eqb!v2~!v2+!#fZ&1!t;~!t;+<sf_!vK&pc!#Gy75proj2!#^P<eqb!#<p'4Bool!s'$>negb_false!#F+6!#uV+eqb_eq!#?QH1!#O=;!#=~~ib4Exec3ev!#un~4Step@!#pF&lit_self!#4-~!#4-,6v!#4+$!$'z?9bv_!#r=$!$-$En!sKFnot!#ryD2w!$7#~!$7#%6ret_pc!t7~!t7&;!t7%_fold!uM~!uM'w1_lit!#6\M4!#>3~!#>3$stk_release!}i~!}i$8evt_don!$F/82ex!$9\3!s@,1C;!tkx!$W|F@!s=-_post".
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

Definition STDIO_WRITE : Z := 0x1b5b8.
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
               F (ret_pc ra) fc None m' (seg_rom psegs)
      /\ munch [(bv_unsigned sp - STDIO_WRITE_DEPTH, bv_unsigned sp); (Fp + 32, Fp + 64)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ rw_cells psegs m' Fp (file_cells flags (B + bufsize) B B wfn B bufsize fd mode lbf tail)
      /\ ssp_cells m' canary
      /\ st' = st.

  Section Body.
    Variables (ra sp gp tp s0i s1i s2i s3i s4i s5i s6i s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32).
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
    Hypothesis FC0 : rw_cells psegs m Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail).
    Hypothesis ST0 : stk psegs m lo (bv_unsigned sp).
    Hypothesis SSP0 : ssp_cells m canary.
    Hypothesis MI0 : mem_inv psegs m.
    Hypothesis BUFB : bytes_at psegs m B (to_bytes buf).
    Hypothesis SRC : bytes_at psegs m S (to_bytes s).

    (* [comment removed for export] *)
    Definition frame (j0 : list byte) (w1 w2 w3 w4 : word) : list cell :=
      [CB 8 j0; C8 w1; C8 w2; C8 w3; C8 w4; C8 canary; C8 s6i; C8 s5i; C8 s4i; C8 s3i; C8 s2i; C8 s1i; C8 s0i; C8 ra].

    (* [comment removed for export] *)
    Definition data_ok (p : Z) (l : list Z) : Prop :=
      bytes_at psegs m p (to_bytes l)
      /\ p + zlength l <= 2^47
      /\ (l = [] \/ ((p + zlength l <= lo \/ bv_unsigned sp <= p) /\ (p + zlength l <= Fp + 32 \/ Fp + 64 <= p))).

    Lemma data_ok_task : forall p l, data_ok p l -> p + Z.of_nat (length (to_bytes l)) <= 0x800000000000.
    Proof. intros p l (_ & H & _). rewrite length_to_bytes. unfold zlength in H. exact H. Qed.

    (* [comment removed for export] *)
    Definition iov_rel (iov : list (list Z)) (iovp iovcnt : Z) (w1 w2 w3 w4 : word) : Prop :=
      match iov with
      | [b] => iovp = q + 24 /\ iovcnt = 1 /\ w4 = Z_to_bv 64 (zlength b) /\ data_ok (bv_unsigned w3) b
      | [a; b] => iovp = q + 8 /\ iovcnt = 2 /\ w2 = Z_to_bv 64 (zlength a) /\ w4 = Z_to_bv 64 (zlength b)
               /\ data_ok (bv_unsigned w1) a /\ data_ok (bv_unsigned w3) b
      | _ => False
      end.

    Lemma data_ok_now : forall m1 p l,
      data_ok p l -> munch [(bv_unsigned sp - 112, bv_unsigned sp); (Fp + 32, Fp + 64)] m m1 ->
      bytes_at psegs m1 p (to_bytes l).
    Proof.
      intros m1 p l (BA & _ & SEP) MU. pose proof (bytes_at_bound _ _ _ _ BA) as BB. rewrite length_to_bytes in BB.
      destruct SEP as [-> | [S1 S2]].
      - apply bytes_at_nil. cbn in BB. lia.
      - apply (bytes_at_transport _ _ _ m1 _ _ BA MU). cbn [disjoint_from]. rewrite length_to_bytes.
        unfold zlength, STDIO_WRITE_DEPTH in *. lia.
    Qed.

    Lemma data_ok_skipn : forall p l k, data_ok p l -> 0 <= k <= zlength l -> data_ok (p + k) (skipn (Z.to_nat k) l).
    Proof.
      intros p l k (BA & T47 & SEP) Hk. pose proof (bytes_at_bound _ _ _ _ BA) as BB. rewrite length_to_bytes in BB.
      split; [|split; [rewrite zlength_skipn; unfold zlength in *; lia|]].
      - rewrite to_bytes_skipn. replace (p + k) with (p + Z.of_nat (Z.to_nat k)) by lia.
        rewrite <- (firstn_skipn (Z.to_nat k) (to_bytes l)) in BA. apply bytes_at_app in BA as [_ BA].
        rewrite length_firstn, length_to_bytes in BA.
        replace (Nat.min (Z.to_nat k) (length l)) with (Z.to_nat k) in BA by (unfold zlength in Hk; lia).
        exact BA.
      - destruct (Z.eq_dec k (zlength l)) as [->|NE].
        + left. apply skipn_all2. unfold zlength. lia.
        + destruct SEP as [-> | [S1 S2]]. { exfalso. unfold zlength in *. cbn in *. lia. }
          right. rewrite zlength_skipn. unfold zlength in *. split; lia.
    Qed.

    (* [comment removed for export] *)
    Lemma data_ok_skipn_w : forall p l k, data_ok p l -> 0 <= k <= zlength l ->
      data_ok (bv_unsigned (Z_to_bv 64 (p + k))) (skipn (Z.to_nat k) l).
    Proof.
      intros p l k D Hk. pose proof (bytes_at_bound _ _ _ _ (proj1 D)) as BB. rewrite length_to_bytes in BB.
      change (Z.of_nat (length l)) with (zlength l) in BB. pose proof (proj1 (proj2 D)) as T47.
      rewrite unsigned_lit by lia. apply data_ok_skipn; assumption.
    Qed.

    (* [comment removed for export] *)
    Lemma frame_iov2 : forall m1 j0 w1 w2 w3 w4, rw_cells psegs m1 q (frame j0 w1 w2 w3 w4) ->
      bytes_at psegs m1 (bv_unsigned sp + -104) (iovec_bytes [(w1, w2); (w3, w4)]).
    Proof.
      intros m1 j0 w1 w2 w3 w4 FR.
      change (frame j0 w1 w2 w3 w4) with ([CB 8 j0] ++ [C8 w1; C8 w2; C8 w3; C8 w4] ++ [C8 canary; C8 s6i; C8 s5i; C8 s4i; C8 s3i; C8 s2i; C8 s1i; C8 s0i; C8 ra]) in FR.
      apply rw_cells_app in FR as [_ FR]. apply rw_cells_app in FR as [FR _].
      cbn [cells_size csize Nat.add] in FR. replace (q + Z.of_nat 8) with (bv_unsigned sp + -104) in FR by lia.
      eapply bytes_at_ext; [exact (rw_cells_bytes_at _ _ _ _ FR)|]. cbn [cells_bytes cbytes iovec_bytes flat_map fst snd].
      rewrite !app_nil_r, <- ?app_assoc. reflexivity.
    Qed.
    Lemma frame_iov1 : forall m1 j0 w1 w2 w3 w4, rw_cells psegs m1 q (frame j0 w1 w2 w3 w4) ->
      bytes_at psegs m1 (bv_unsigned sp + -88) (iovec_bytes [(w3, w4)]).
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
      rw_cells psegs m1 q (frame j0 w1 w2 w3 w4) ->
      rw_cells psegs m1 Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail) ->
      rw_cells psegs m1 got_ssp [C8 (Z_to_bv 64 ssp_guard)] -> rw_cells psegs m1 ssp_guard [C8 canary] ->
      mem_inv psegs m1 ->
      munch [(bv_unsigned sp - 112, bv_unsigned sp); (Fp + 32, Fp + 64)] m m1 -> wmono psegs m m1 ->
      stk psegs m1 lo q ->
      evt psegs (POST tt st)
          (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -112)) gp tp x5 x6 x7 (Z_to_bv 64 (zlength s)) (Z_to_bv 64 Fp)
                   x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 ssp_guard) x22 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 0x1b64c) fc None m1 (seg_rom psegs)).
    Proof.
      ltac2:(KReplay.run1z (kr_t_F_stdio_write ()) [] "#-'2p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q15!s\%<O1pB1!t=$=g002]S1>Q1<O1S1?Q1:!s%hg003=S1@g004fS1AfIg006SS1Bg0070S1CQ19p,2spO2S1Dg007ZS1E!ua288S1FQ1FQ!ug'GO1S1H!s2%IO1S1JO1S1KO2S1Lg008]fHfGfFfEfDO5O4Q1@Q1AfJp,2Fpg00:cp,5flagsp,4wendQ1Bp,!tb$<[S1Mg00>FS1Np,3bufO2O2S1Op,1Bp,3wfn!s0%7bufsizep,2fdp,4modep,3lbfp,4tailO;!tH+Kg00>dg00@YS1Pg00A9S1Qg00BaS1Rg00DIS1SQ19g00DoS1TO2S1UO1g00FfS1VQ1QO1O3!sv+LQ1TQ1PQ1QQ1Rp,6canaryO1Q!sQ+S1WO4g00GFS1XQ1AfMO2g00HmS1YQ!tQ$JTS1ZQ1NQ1NO2S1[g00K4S1\!s9%g00KTS1]Q!w[$L1S1^Q!w+%_O2Q1DO4!tN$[Q!sW'!va$2FpQ1^Q!z@%`O2S1a!s>0!zS$bO2S1cO4!t{$[!uN$3S1dp,1mfNO3g00LOS1eQ1A!s9$O!s9$N6S1fQ1AfPp,2loQ1L!uU$O[!yV,g00PNS1gg00PiS1hg00QES1iQ1D!sC$QcS1j!uF%R?Q19O1O2!s?$RhS1k!t=$4POSTg00TXS1lp,2stO2S1mg00U8S1nfLQ!wl$Q1LO2S1op,2gpp,2tpfKfJfI!sD'MQ1Np,1sO2S1!{?$q!s@%!v#$O2S1r!z^,fCfBfAf@f?f>!sf'^!{f-!{^%2!s81!sA5FQ!~d%sO1S1tO1S1uO1!s$1S1v!s73wO2S1xf=p,2s7p,2s8p,2s9p,3s10!s+$1f<f;f:f9OOp,1F!tp4!tR2!s;2!s//!}q&yO1S1z!tO'{O1S1|O1S1}!s7%~O1S20!tv02S21p,2fcg00V]S22Q1:O1S23fRg00W?S24Q1A!|;$XnS25Q11!z@%26!tw$!v`5!t}/!tw5!uC2!uI2!u=%2!t-$8O1S29!s7%!ta$;!vy+2<!u:0!s9$=!s95>g00YQS2?Q26Q2>O2O3S2@g00ZDS2Ag00[0S2Bg00[\S2CQ!uS%!tK%D!wL&!s4%EO1S2FQ2?Q!s?%!t;$!st$GQ25!s;&!y4$2H!sL-<!sL%!t#&12Q!wf$2IO1S2J!sH$!uN$K!sY$JQ2K!sz%LO5S2M!sy$4O1S2Ng00\<S2Og00]aS2PQ1:Q!s+@g00^N!x7&Qg00_;S2RQ1:f9O2Q2QO4Q!s5%CO2S2S!s8/IO2S2T!sr'Q!s<%!{#$!s`&S2UO4S2V!s@+gpO2S2W!tS1!s_&f?!s\+X!s8&GO2S2Y!t/43s11!sR+ZO4!t_+LO2S2[!u_7!t2'A!s^+\!s8%Q1rO2S2]!u<6!uv'S2^!t0+KO2S2_!t&8Q1x!sW+`!sU&EO2S2a!tS3;!sN+bO4O4S2cO4Q23!wm=!s_'B!s_+d!tB'qO2S2e!u468!sR+f!u4'p,2t!wG$g!t,9>!sY+h!s8&FO2S2i!sN3<!sN+j!wC,Q1oO2S2k!u6?@!s_+l!s['!#73$1BO2S2mO2S2n!uB43s10!s_+o!wQ+JO2S2p!t79=!sV+q!s8&DO2S2r!sN3:!sN+sO4!wR%tO4S2u!#6`7!#4-&20O1S2vO1S2w!#3I'2S2xp,2fcQ23fRQ!#5`%O7S2yg00_]S2zQ!#D#$26O1S2{O1S2|Q2RQ2{Q2@O2S2}O2g00`7S2~Q2|g00`QS30Q1AQ2!{V$}O3dQ2zg00aSS31g00b3S32O2S33Q2~Q!s9%SS34Q2@O1Q32!sW%!tF$Zg00cSS35!#?L$36O1S37Q2RQ36Q1\Q!s?$Q2MQ2NO4O2S3!yW$~Q37g00d?S39!s{&8O3dg00e0S3:!tj$!u`%fRg00fdS3;!vS$rg00gIS3<Q2JQ19Q2LO3S3=O3S3>g00h4S3?Q!s%7g00hSS3@!#7>%3A!#7K,3BQ1?g00i2!#C#$i[!s-%j9f0O1O4i202bspB0120S3CQ2m!#56$k9S3D!uy%lAS3EQ1=O2S3F!un$EQ1=g00ljS3Gg00mSS3HQ2D!y>$Gf0!}L=!s+%sQ2r!#5k%pQ2UO4S3IQ!#59+!{O&fHO2S3JQ!#4]/MO2S3K!su1dQ2]Q!#3w$!#4w'`Q2iQ!|z%S3LO4S3M!#35B!#7N$S3NQ2eQ!~`%!~S+XQ2YQ2q!su%OQ!}i3\Q2TQ!|v%!#5?'hQ2aQ2bO4S3P!|7%O5!|1$!x\%21!|:&2!yq$QO3!{p'O5fSO4O2i211x!w_$1Q3Dg00nCS3RQ2yO2S3Sg00oJS3TQ1AfR!#Ez%PQ1Qg011>S3U!#JB&O1!#H9%3U!}S'iO2S3VO1S3W!#HU'Q!s7%X!sS'X!s@,!#Ak>!s5/{!#>_2!~D'O1S3Y!sv2!#L%%!sC%Z!t;4O!s?%[!t]62mO1S3\!tw;!#LS$O2!un+!u86!#A`4FQ1|!|C/]!u61!t;'\!t;4!#M^&O2S3^O1S3_!tg3!s/,U!#Gn'fd!s|/W!sP5!#NP%!x'6!#DA'!s%tG!x&6!s$M2!tz4!#P]$!u_6g012fS3`Q!#4}9!s%~!s%~!s%/B!vOF!s$0S3a!s95b!s95c!s95d!s95e!s95f!s95g!#U@&2!#T#+!s$CS3hO3S3i!s:1j!v$=g!tF5kQ2mQ3>f7!#<U&QO1Q2R!|o%O2S3lO2S3mg014NS3nQ3>!#T4'2KO2S3o!s6'g016@S3pQ3kO1S3qO2g016`S3rQ1:!s^$!|B%BQ1C!#<P$O2S3s!#J#$2!sD&3o!s]$7>S3tQ1rQ2JQ2LO3g018oS3u!tG,O6g01:dS3v!s:'Q3k!u:$N!sF%4O5O:g01<OS3wQ3SO1O;Q1kQ1AQ1mQ!#AW%!#A$6Q25Q!#OU>!s;+!#OUH2IO1S3xO1S3yO1S3zO1S3!#7D'S3|!wZ5}!s95~Q!#O>$3~O2O3S40Q2AQ2BQ!#O/$!#N@%8O1S41!#NQ+!so$!sU$2!sL&!#No-!tH$!#No%!#N_$!tj$43!#N_%43!sb%4O5S45Q2NQ2O!#=C6V!#>k,!#Lf%Q3^O2S46!#>l'[Q!#JA'tO4!#UT9!#Eb/47!#Eb748Q2zQ!#EM'40O2S49!#Co$2|Q!#EC%xO2Q49O3dQ!#E-&Q34Q40!#E%-!#Di4!u[$O4O2S4:!#Di&Q39!s^%4:!su$!#D_0!#>|%1rQ!#DU'44O3S4;O3S4<Q3BQ3CQ3^!v1$DQ!#C6,Q3GQ!#C+'42!#C+'!#AO-!#@i8n!#@i'!#@X$S4=!#@[2xQ!#@P6!#@K'Q3RQ48O2S4>Q!#@A/!#3A>k!zR44?Q3^Q4<!#3A7_!~2$3nQ4<!#36'43O2S4@!s6+3pQ4?O1S4AO2Q!#3+$4<!#3++3s!zA%!~y'4@O2Q!~t+44O3Q!~o'!sN$6Q!~j'43Q4?!~j&!sA$!~j$Q3wQ4>O1O;g01>;S4BQ1:g01>YQ2m!zp&C!w+$~Q1:f0!tX+!#ez0O2O2S4DO3i221b!vs$2S4EQ!su$!sZ0!#5>%!t$%F!s^%GQ!sQ+4DQ4E!tt$:Q4DO2Q4Gg01@F!#g5-1B!uO$!#6812mO2S4HQ!s{'I!v#$1B!s7%6!u7%Q4IQ4DO3e!s5'C!s5%g01B=S4Jg01BeS4K!us&3S4Lg01CQ!v''!sn,LQ4DQ1:eO3!#6>,!~f4!#JS1!~[,3KQ3L!~[%4=!~[&!~<-S!#6vAF!#6g<!#Dn1FQ!#_#$!z\%M!zo5N!s95O!#6V%4O!#5C$Pg01E@Q4K!#6/%!#6M-!sf$!#6/&DQ!#^a-!t<$!sA,!s\+4!s<$O4S4Q!#6?;!#N+6!y#$S4R!vb:S4S!#U6:FQ2vO1S4T!u\+2S4U!w45O7!#6G0PO2S4V!#6G147O2Q4V!#6G3P!#6GAQ!#6G'W!#6G/PO1Q4WO3dg01ElS4X!|A$!#5r$R!#9U9!s+/bQ2a!#Qa%_!#Qa$4Y!v[-!#^P%f0O2S4Z!#Qa0NO2S4!#_@03N!#Qa'!#Q{+`!#Pj,4\!#]mD!#SA&!#Q[3lQ3JQ2h!tQ%!#7m1d!#7m+!ta+X!#S&+O4S4]!|8'!x&,T!x&,O2i231tpB0123!}X%f0O5!}V,!y7&!xh7!#@n<!|g5!#@n=!s>$2EO1S4^O1S4_!|e/`!|x3!s$3S4a!}0'a!}0%bg01GYS4cQ2B!#@<5!sy$!|p61^Q!tI$!#@W,`!#@O%1`!t$%dO4S4e!}6&!|H:FQ!|@1f!vV'g01HES4gfSg01IIS4h!#:^-3aO1S4iO2S4jO1S4kg01JkS4lQ4DO1S4mO3S4n!#@N-o!},1bO2S4p!},3UO2Q4p!},4b!},Be!},+q!},0bO1Q4q!},%LNS4r!#@S-S!#@S6dO3O3S4sQ3Bg01NCS4tQ3!#9u&4DO2O2Q4nQ1=!#@e5!|65!}[2!#5,+4[Q!|r'!{W+!t\%4U!#@R20!#@R4oO2S4ug01O@S4vQ1AfS!#@W+aQ3ZQ4sQ4Df8!#@/5ZO2S4wO2S4xQ2zg01Q5S4yQ3BO2S4zQ3nQ4sQ1aQ4j!#@%&s!#@%/!ys$!#@%&1a!#@%/d!#@%,!sN$!#@%+1`Q3a!#@%%1`O2S4{O4O5O<Q3wQ4u!#@+%QTS4|!uF0f8O5Q1gQ1hQ1i!#xJ&4}!s6$!zM+g01SCS4~Q3j!{-%g01ToS50!{O'!#sw$51Q1bO2S52!#zS$1ULS53Q1AfTQ4kQ1R!z{%54f6g01WAS55g01W]S56!sK$!w&1g01YOS57Q54O1f9Q4xQ2~!w4'g01[6S58!sT%O2Q4wO3eS59Q2zQ4yQ57Q3Z!}$$5:O:O7Q1X!{g$g!tY$g01\_S5;!t%$S5<O3!t}$^GS5=Q1AfU!x\254f:Q59Q5:Q55O;!$$o$Q4gfUQ4kQ5<!yf$Fpg01`6S5>!s_&54O3O4g01a`S5?!~9,?!s%~!s%~!s%~!s%~!s%M4?!#9B35@!s95A!s93!s$~!s$~!s$MS5BO1S5CQ4i!~i%cQS5DQ1<Q5<O2S5EO1S5Ff2Q2zQ31Q2CO2S5GO6!#3Y$Q4jO2S5Hg01d1S5I!{m%!st%5Ff3Q!sQ+BQ4jQ5FO2S5JQ52O2S5K!#N&&j!}V$ebS5L!~c$NQ4jQ1aO3S5M!#6y%!$1\-^!#?P9!s82FQ16!upA!sr5!sc%!$,{1O4O2S5OQ1;Q1[O1S5Pg01gGS5Q!uJ%!~|'i6S5R!t|$!#7K%5S!s4'!t5'2!vm$TO1S5UO1S5VO2S5WQ22Q1NO1!s-0!t8$XO5S5Yf3f2g01j\S5ZQ5MQ1g!vE&5J!#7m'!sq%[O3S5\Q1gg01k7S5]Q1gQ5]Q5]O2S5^O2S5_O2f1Q5ZQ5\Q5_Q3r!$5P$!w9$^Q15O1S5`O2Q1BQ1aQ5!u>$!$5Y,BQ1`!s<$O2S5bg01kSS5c!wa'NQ1Bf0!sF$!#E;$S5d!x;%f1O6g01l0S5e!u1$bQ5ag01lLS5f!#;''5`O3O4O6!tn$]Q5^Q55!s2']!s2$5O4S5gO4S5hO4O4g01loS5!#:z$!wU$JQ5YO4eO7g01nTS5j!wk-!sA$g020=S5kQ1Af[!sC$<!sC'Q1wQ1Wf0f>Q4BQ4yQ3BQ4yg021mS5l!{-&1wQ3pQ3!|E$mO2S5n!{l&o!{O,3pf0!#:>$pQ1wO2O2i241n!v2$4g022GS5qQ5K!sy'a!|%$!{~&rg022nS5s!vq'hQ1Nf0!#@S%!s4$Q1Ng023SQ1hf1f0O2O1i251y!sJ$5!sP%S5t!y7%!x',!sl-`O1S5uO2S5v!s>/5FO1S5wO2g0241S5x!xH-!xQ,!sp0!s19B!sS&!~A$g024W!u,+5:Q1B!u,&4O2i261m!s]$6!v>%S5y!w]$vQ!tM_5y!uk$!up%!tT$!s1$O2S5zQ4iQ5ug025^S5{Q4y!t+,3pQ3p!s|:4y!#4`%!xM'!w/'|Q3aQ1`Q4{O<OBS5}Q5FQ5w!sT&5w!#G}$1N!s=%O3eOBQ52Q52!sH'2!sH,!xt$3eS5~O<S60f3O4Q5rQ5qQ5H!#6s%1aO2S61Q!y8=5t!sN$i!#Da&iO2S62!vt'}O<S63f5O4Q61Q5qQ1gQ!#DC05CO2S64!zO%65O2S66!sL5!#w32H!#6[,67!{6&O2S68g026CQ4}Q65!sj3!u-,67O1S69O2S6:!sa$g026lQ4}Q4}Q2zp-0Q4}!vG$!s1%Q4}O3eO3!u~A64Q6:!y`m5zQ5CQ69Q!yNN5|Q5BQ6!#cw$NQ67O2O<!xq+5~O<O6S6;f9O4S6<Q!vM$7RS6=Q5EO1S6>!xf&5FO2S6?g0287S6@Q51!#T=+28!w?'AO2S6BQ1j!sY$1O2S6C!sg&6AO2!s?'0Q51!s7$S6DO2!$M]$!$Mc%6E!t?'!sd$FQ5]g028_S6G!s[%f1O3pB0000i272Ha!u^$7S6HQ!sS$!t<'!s~/!sF$IQ!u+&bO2S6JQ!tg+1b!tg,2!t\3K!s|&!tL%1b!tL,!tF'L!tF0!sh0!sF$M!wk$Vg029CS6NO1Q1>Q6NO1g029oS6OQ1Nf!ub$Pg02:MS6QQ1!sE%:kS6Rg02;OS6S!s;'<:S6Tg02<YS6UQ6Ug02=9S6Vg02=YS6WQ!sQ&Q6TQ!sG$Q!sB$>=S6X!sB;aS6Y!#5v$?LS6Z!s1&oS6[!u3$3O2S6\g02@RS6]!y]'S6^O3S6_g02A5S6`Q!sA%1wO2S6aO4Q1lO7Q!tC9Q!t>$Q!t9$Q6a!sa&5`O2S6bO3S6cQ6`Q6\!sl&O7S6dQ22Q6UO1Q!uZ9!t8B!sw%!t>%\!ty'!t>$eO3S6f!t~OfQ!ts%g!sz$!ua'O7O8g02A\!sg,VO2S6hg02B>f0f2Q5G!#Xi$g02C0f0f2O2Q2CO3dg02C!#E:$if1O3O4S6ii284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!zV$;!vm$!#>t%f0!wv&j!wc$!s;%Q1w!w6&kf0!#6$$l!sX&6kQ1Bf1!v=&m!sX+6m!sX&n!#?>%!{O-;f0!#4W%5FSEP!sv$oi2<7__arith!tr$<i2=7__sat48!s7$=i2>!s7&9!s7$>i2?!s7%50!s7$?i2@!s7&1!s7$@i2A4cstr!s4$Ai2B3HB!sR%Bi2C4dHa!s4%Ci2D4dHl!s4%DQ5lQ!#A\-5mO2S6!#AX&eQ!#K>$4!s<$qg02D;S6r!#VT$6sO6Q!#Ba14~Q1WO1O!}o$tQ4j!vD%5J!sw'!#Tz-[!#Tz&!#Cj$O4Q!#D0$\!#D015N!$2=,x!$W6/6uf1f@!#DH-!t`,5N!uD&v!#D;$6w!tY$pQ5N!wl%0124Q!#Cz$5rQ60f4!#=n-61Q63f6!#=#'66Q68Q6;f:O4S6x!s3$>Q6?Q6BQ6EQ6HQ6IQ6JQ6KQ6LQ!#56&Q!#51-Q6PQ!#4u%Q6R!|_9!}{W_Q!#3m'5NO2S6y!}mOy!}m&z!#3b3{!#3b`!sw%!#3II!#3;$y!#3;,Q6hQ6i!~E%!~9%!~0%!~$36j!ul$!xd-!}D$|!}v'}!sN'|Q!}l'6n!xs+!}a;!{$$~!}V%!}K%!}@%!}5%!}&%!|z%!|s%!|k%!|c,!z+%6!z+'eQ6qQ!|@15N!|@&6!$YK$2S70!|@/!s_&!|@/\!|@+5NQ6u!|@+]!#MJ2L!$8%&`Q3Bf\O2!|P+f[!$<p,fZ!s3/Y!s3/X!s3-!$aB/!s:+3s6i!s725!s734!s733!s732!s731!s730!s712ra!~a/!$5`37!s;-S72f2fC!~~91LQ3pQ5A!wA%3!#3'$74!#3'%1L!#3'95!#3'47!#3'4;O4S75!#3'Cp-0Q!#Fz+PQ6Ng02Eeg02FQS76!#?X$G:S77Q1NQ3AO2Q!s<$Q!s7&?Q3@O1O2!s6'@O2O3O3g02GcO2S78!s{%Q78!#4:&!v5%9!#BL,HOS7:!sz$!s+$!#BX$3O2f2g02HmS7;!}k$O4f1Q!s2+S7<!#4yw!#4A$!#B>$!#i]%2S7=Q6^O3S7>!#?@/!#@iF7=!#4~+7?!#4~+R!tjU!tL&!tj%4O2S7@!t&&S7A!t$`!#BU%!#^74!s%>FQ1t!#^R1!s$4S7BO2!u|$!tx,C!uza@Q6`g02IKS7DQ!#Dc/_O2S7E!$me$!t8$F!#94Ag02In!s?7f5O6S7G!y@H!s+$7=Q6eO3Q6bO3!#FN6KO2S7HO3S7I!#9V,!s$%!#9\@i2E4__x!~f%Ei2F4__x3!s4$Fi2G4__p!#E0$G!~$0!#E9'1Q67O2!#E6'6kf1O2O2S7J!sG&2!sG$f3O2S7KQ1hQ7Bf!yr$LQ1hf5Q1]f3!vz$O2S7MQ5lf7!#4m&Bf5Q1`O2Q!#aR%f4!u`&!#:x0!s+512;!s+$E!s+$F!s+$Gf0!#5m+!x:%OQ1aO2p,2lo!#Un%D!#FE&p,4FPLOp,3GLOp,2LOO8!#;q\!#6r$6!#6r&!#;q5!#7Q$4~Q72!#;q$!#E0/L!#;n3]!#E0+LQ72O4Q5Z!#eM&_O2Q1g!#f/+1a!#iN$7P!s:-cQ1cO3S7QQ5^O2S7RO2S7SQ5]O2!#d&&_Q55Q5h!t&%!sB$!s/$PQ7R!#[%&a!sT%!sl$!s:'cO2Q5gO4O4Q55!#d]$2J!$V#&dQ1Pg02L8S7Tg02M_S7U!#hX7!s--!$v2$7TQ7UQ!#iT+bO2S7V!sR7VQ7T!#8U&WO3S7XeS7YQ7Xg02OFS7ZQ!$v4%_!#?;17Wf4f0f@Q5GO<Q1Y!sN&Q4gf_!w6'O3g02Q4S7[!$vg&`!sA%f@O6Q!$v}'Q4g!s?'!sZ&RaS7\Q1Afa!$w0&!tL1f6f@O:Q1f!xP&a!#xV,!$w_%Q4gfb!xg,=!w8$=f0O2S7]!xG$=f0Q4gfc!tH,!$:e>!$2D8_!$2D%RQ1:fUO2S7^!s8/[O2Q2UO4Q!$m0:Q!$e}&7_!$%u,!sB%!z%$`!tG:!sH$S!sd+a!$_C+!s@$]O2S7b!sV'!$k{&WO2S7c!sl,3K!se&d!$3d$!$kqGT!tC+e!$545!sR1P!sR+f!s8&XO2S7!sT+QQ4[!sG&!$5g8!su1R!su+i!$6#+!s@$\O2S7j!s\9O!s\+k!s8&VO2S7l!sN-!tS'm!u~%O4S7n!$5~$!$2N'f1!$5~S!$@,:!s/'4^O1S7o!#=8-p!s/'qO!#=^=r!$5y%7rO2O3S7sQ!$5t:!sw$!sJ$t!$@+5!tJ$!sD$u!$5z%5V!$5z%5V!s?%vO4S7w!$5z%!v3&!$?D5!uO+~O1S7xO1S7yO1S7z!u,+2S7{!vj'Q4gf1Q!$601bO1S7|O2S7}O1S7~Q4l!$a|$80O3S81!$6',82Q!$6'-7sO2S83!$6'2fO2Q83!$6'27s!$6'@!uc$O4O2S84!$6'-!s^$84O3dQ!$5~01!$5~57vO3S85O3S86Q3BQ!$5|$4HO2S87Q81!$5wJ!s+/7mQ7l!#3c$7j!#3\17i!#3D3_O2S88!sh1e!#3+'!#3^+`Q7gQ!}4%!~_D!#53'!~U37_!tD&YO2Q7k!~%77a!}i+!#4G'7fQ7cQ!#4+&!$860f!$86D82O2S89Q!$81$1!#;|%!#RH$!$jx5!$f?4!s/+!$in&54Q!$^t18:Q3bQ3[Q86Q2mf>Q!$9$4[O2S8;O2S8<Q!$8p$86Q5[Q7}!$8p%86!$8p/!|i$!$8p&5[!$8p-7v!$8p,!sN$!$8p+5VQ3b!#t=&VO2S8=!$8p+89O1O;Q!$8k$!v$&8:f>!$8k$!$8^2Q4~Q8:!}M%!#ra%Q!$87$2Q7~Q3\f@Q55Q!$7}$2!st'!v#&57Q3\O1S8>f?Q8<!$7{,Q58!sM%O2Q8;O3eS8?Q!$7v+[!~d$8@!$7v0!t@$5;!sz&AO3O2Q!$7l$3!tG2!te$8?Q8@!$7l13Q7~Q8A!$7l%Q5>!sZ'\O3O4Q!$7b&5CQ7|Q3p!#cL%8AO2S8BO1S8Cf2!$/-+iQ7}O2S8DQ!$/T,7|Q8C!$/T07}Q8CO2S8E!#w'$8F!wc&7}O2Q!$/O'7}Q5[O3S8GO1Q5OQ5PQ5Q!sc%!t+&RQ5W!yb$NQ1^Q3yO1S8HO2!#Ch35XO5S8If3f2Q5ZQ8G!#Ex+8E!xL+8HO2O3S8JQ!$+w+!s3$!$+w+7}!#JC&Q5[!#^^$8K!$+o-5V!$+o&8LQ!$+j'5d!uC%f1O6Q!$+R$8LQ8KQ!$+M&!s]%!$+M%!#=f$!$'~&7}Q8EQ8IO4eO7Q5j!uw/8I!#]P'9!s>$A!s>'!$'t'!#fR65n!wo&M!wW,!$'\'8N!#kD'!#ZQ&8F!sN&5[!x#$!w|&O!#z;@!vx$!#{R65VO1S8PO2S8Q!s>/8CO1S8RO2!#zpa!v$$Q!#{]o7|Q8P!#{]Q3bQ5VQ8=O<OBS8SQ8CQ8!#L@&!u\$!z?&CQ8R!~P$T!#{}/S8Uf3O4Q8O!wI$D!|p&5[O2S8V!$%VF62!v$&8SO<S8Wf5O4Q8VQ6<Q68Q6=Q!}y%X!t$&!}I%Y!#kMq!#vUu!#7i$ZO3S8[!#kfM8[!#kf$8\!#vU3!#j@D!#tk3!tS%]!#jM'8]!~m&^!#tk5Q6o!#U+\!}\/5mO2S8_!#s\180O2S8`Q6r!#C}%a!#UJ'6t!#6S$1h!}F$!#sB49!#8P&!#sB1:!#3V15NQ!#s&;6v!#3V%b!t6$N!#rw38FQ8OQ8Uf4!{7/8VQ8Wf6!zS&xQ68Q8XQ!z@t!#q3f!z#J!yq&!#q3P!#pf-!yg'8^!#pf5Q!#pU^!wb&_!#pU'8`Q!y>-70!y>/!#p@5:!y>+!#p@0;!#9n2!#p@0m!#p@-l!#o~-k!s3/j!s3/iO1Q!#n;/8cf2!z7873!z7&d!z7&!#n'2!z7+5!z757!z7%!#ms$!z7@!#bq/!#la+Q!#l%D!#jHD!#ihD!#h8D!#gHCQ!#g'Q8Z!#g',!#fjS!s+$E!s+$F!s+$!#fR07JQ7KQ7LQ!#e]55V!#e]&!#eS^7OQ5[!#eH~!#eH'!z7&_!#eH'!|d1!#eH-8!%-Y$2!#76/!#eH4;!#76+LQ8cO4Q7YQ7XQ!#b,+=!}$2!#b,==!ss'O3Q!#b$+>!s<%!#b$4>!sU/\Q1Af?!#a{'!tB0!#a{2?!#Je,!#a{,@!uB,=Q!#aq0A!t9-!#aqR7j!#a_-fO2S8e!s8/l!#aqBb!#]m&8f!#US3oO2S8g!tG9!sH%d!sd+h!#aq1nO2S8!%LH'!#aq&hO2S8j!u5-`!se&k!#aqMe!tC+l!#aqCa!sR+m!s8&iO2S8!%Ls,88!sG&o!#aqEc!su+p!#aq1mO2S8q!s\9`!s\+r!s8&gO2S8s!u~-b!sG&t!#aq'8!%2a$!#^,+!#aqXFQ!#a;?8v!#a;%8v!#OW$w!#a;%7tQ!#`]'1^Q1IO1S8x!#`e%8x!sS%yO4S8z!#`e%8!%O;8FQ!#`M/8!#`M@dO1S8|O2S8}O1S8~Q80O3S90!#`E,91!#`E/8wO2S92!#`E17{O2Q92!#`E28w!#`E@!uC$O4O2S93!#`E-!s^$93!#`EH8yO3S94O3S95Q3BQ87Q90!#`:V8tQ8s!~+%8q!}}28p!}e4pO2S96!sh1l!}M+!~#,`Q8nQ!{U%!}$D!#3T'!|v38!#kQ&jO2Q8r!|J78h!|2+!~h+8mQ8jQ!~M'!#`:/7{!#`:D91O2S97!#`:p!s8&\Q3hO!$1m098Q3dQ3\Q95!#`E$3m!#`&%95!#Xy+xO2S99Q8!#`7&95!#`7/!|;$!#`7&99!#`7-8y!#`7,!sN$!#`7+8xQ!%V[%N!t1&:!#`7+97!#`7498!#`7>9!$O^$!#`738!#`79!uq+8>f?Q3m!#`/1!sE$O2Q3lO3eS9;!#`/%8>O2S9<!#`&28!#:~%!#_z1!t2+!tP$9;Q9<!#_z38!#_z1!sZ'!#_z28|Q!#_g28}O2S9=!#_g-8!#_g48!#_g%9>!#Zi$9!%7A&8!#_g/8}Q99O3S9@!#_g-8!#_g/2R!ws'Q!#{m4!#__$9A!#__&9@!#__+9>!#~Y$9B!#_U,!s3$!#_U+8!#_U+99!#Sf$9C!#_U-8x!#_U&9D!#_U/!u1$!#_U,9DQ9C!#_U'!s]%!#_U78}Q9>Q9A!#_U'!ue-9A!#_U,8!#AG+9A!#_UB!w]%E!wE,!#_U'9F!#_U39?!sN&99!#_U,9G!#[:@9>!#_U98xO1S9HO2S9IQ!#_Ef8}Q9I!#_Eo8|Q9H!#_ERdQ8xQ9:O<OBS9J!#_E%!#_'29Kf3O4Q9G!vw$=!|4&99O2S9L!#_'I!uf%9JO<S9Mf5O4Q9L!#_'%!#WVv!#^pu!#6J$NO3S9O!#^pM9O!#^p$9P!#^pf!tS%Q!#^p'9Q!~0&R!#^pr!|w/5mO2S9S!#^p'!#N_06t!#5I$1h!|N$!#^]68!#^]9!~^1!#^]A!~^%T!t6$F!#^]39?Q9GQ9Kf4!zi/9LQ9Mf6!z,&!#^]~!#^]c!ylJ!y^&!#^]\!yT'9R!#^]r!wb&S!#^]<!y>-!#^]78!#^]9!#8v1!#^]0~!#^]-}!#^C-|!s3/{!s3/z!#^]29U!#^]<!z7%V!z7&!#^]2!z7+5!z757!z7%!#^]~!#^]~!#^]~9N!#^]~!#^]=8x!#^]i99!#^]~!#^]'!z7&S!#^]E9U!#Hz%!#76-!#^]6!#76'LQ9U!#^]7!}$1!#^]?8!#^]78!#^]:8!#^];!tB0!#^]48!#^]88!#^]<8!#^][8q!#^K-wO2S9W!s8/!~p$X!%Nj$9Y!#^c;s!#Z_&9Z!#S|2p+01AO2S9!&/=?u!sg+\!#^f0p+01@O2S9!&/G'!#^i&yO2S9^!uA-g!sh&_O4O4S9`O4S9a!#^oGv!tL+b!#Tw&S9c!#^r;r!sU+!&/+%fzO2S9!&/',96!sG&f!tZ%g!#^uAt!sx+h!#^u1~O2S9i!s\9q!s\+j!s8&xO2S9k!v2-i!sG&lO4S9m!#VQ,8!#^uL!#^~4!s+%8O1S9n!#^h'9o!#^{39p!#^{%9pO2O3S9qg02TLS9r!%Z@+!$@w-9!$@w%!sA&5!%Op$D!#Nu$!%P-'i!%P-&i!s{%sO4S9t!%Z>/!xf/!wC59h!xT$oO4Q9iQ9mO4S9uO4S9vO4S9w!%Z9<7yO1S9x!#`<,9y!ve5!%Z919qO2S9z!#_f18{O2Q9z!#_f29q!#_f@!u^$!#_f${!#_f-!s^$9{O3dQ!%Z4R9lQ9k!~R%9i!~H&|!~H,9h!~07BO2S9}!sn1b!}p+!~J,`Q9eQ9!|^$~O4S:0O4S:1!}KB!#41%S:2!}D+:3!}D,9Z!{T&{O2S:4Q9!&,o$:5!xV4\Q4Z!xV&!#3E&9dQ9^Q9_O4S:6!{v-!x7-2!%ZF-pB!%ZA$JQ4KQ1q!#cK+9sO3S:7O3S:8!s?$rQ1:Q:8!%fk,p!%2N$:9O2S::!sK:!%vJ$qO2!{6%2Q::g02U8S:;Q1qQ2J!t8$Q3u!sv'O6!#Wc&!%h}%O1S:<Q:9Q1pg02VhS:=Q1pO1O6O6!%\B-!{@&!zq7!#jO<!#jF,!~^0FQ7!~N2S:>!~_4:?!~_&:?!}b$:@!%uN2!%[O-!sg$!sM$A!sD&1^!$N<$:B!sL&:B!~h$9sO5S:C!%ej;!#:I-!yE'!$ov+2S:D!{8'9[Q9`O4S:EQ23Q!~`$:F!#kn9!~X0:G!~X7S:H!~[0:@O2S:I!~[29yO2Q:I!~[3:@!~[A!ug$!~[$:J!~[/!s^$:J!%u74!#kC'xQ!zh%K!%u%$!v%+Q!%u/@:A!%u/'!}k/!|x8!#6P']Q:6O4S:LO4S:M!%u219y!#i:22!#i:3:HO2S:N!%u2%1!#SS$Q3@!u+,:K!%[Z6!$uI/O2O2S:OQ3nQ:K!si$!%D_'!$q2$!}A&K!}A4x!}A,!sA,w!s9'3tQ1x!}L0!sA&6g02WI!t2$@Q62O3!%tb&:N!&$I0!yu&!yV7!}=C!}C5!#=;65UO1S:P!}7%Q!s,%R!}Q5S!s95T!}d'T!}=%U!&$46IO1S:V!}l-S!}l'W!#=N&!~2/R!#=i%7vO5S:X!}i0!}'%!y_0!#BT,9dQ:DQ!#Ay$Q2kQ9u!#86$Y!$X+=FQ7xO1S:ZO1S:[!uP,\O2S:]!}h9^!}h1UO2S:_!}h2:GO2Q:_!}h4U!}hBX!}h+`!}h0UO1Q:`!}h>oQ85O3S:a!}hRW!&Cw7!#=g1!#5U'S:bQ9}Q!#=,$cQ23Q!}h4:G!}hF^O2S:d!}h,!#W_/p+01F!#Wb,p+01E!$~\-+01D!s62C!s62B!#Wn1Q3b!~m-af6Q!~J&a!}e$DQ!&fw%uO1S:eO1S:fO2S:g!#PU%7|!~`,a!~E-L!$BI$:hO2S:i!s?&:g!sS9!#35$oO2S:j!$V+&:iQ3tQ1o!$U|,!s|'!#=N-:<Q:h!tx'BQ1K!sf&S:k!#nB%:kQ:hQ5f!sH$!sE$3O4O6O6g02Y4S:lQ1DQ:fQ1K!$Vm+:fO2O5!#3~'d!#3~1!|F%!{l7!$%f?!#3i1!s82!#>U-!s;-2I!}2,m!#3i-n!#3z0!s$5S:o!#44&o!#3]$pg02Z_g02[!%}l6!sx$!#JR+!#4H/m!sA,11Q1zO1S:q!#=i/12!s=&r!tN,sQ2?Q:qQ:s!tN%tO4S:u!#4g%!vd&31Q1:g02\=S:vg02\!&gc$!zP&!#9~+3O1S:w!#?2512Q!&FV-S:xO2S:y!sP6!#4u-zO2S:{n010!s#$20000S:|!#KJC:pO2S:}!#5'2]O2Q:}!#5'3p!#5'Au!#5''~!#5'/pO1Q:~!%CH$]HQ!#KI4!#3i$!#4G-!#IN1:DQ9jO4S;0!#8A$:LO4S;1O4S;2p,1Ff0!#Ht=5!w\%Q:w!#4i&]Q3<Q:q!s2$t!#3=$!s?+QO3!vf-101Q:|g02_5Q:wQ:\Q:xQ:zQ2N!xx$t!|p'xO!%V%&:zO2O9O4Q5eQ31!tC$2g02`f!vg&!y,$aAS;3!#30$!#EU-;4Q;4O2S;5!w0&S;6!s]&;5Q2CO3S;7!#`+$Q;7Q;6!s2%g02a^Q!s[$!#a8%g!s\'3!%Ze$!sb$Q2~Q1Nf2f1O3S;8!sn&!s;%1f0O3!s[,2f1!s[&!sL%S;9Q;8!sF,3!%Hd'!tP+b@!t9%f0n20!v_'1!zH$00!#uk$!%\,%!ts&;9pB1!s;$1124f0Q!ut$!#nWZ!#eP?\g02b`S;:!%@`+!#mJD!v7%0f0!u[$12;!tq$O1!#cP@O3i2H1H!s3$HO4Q;6e!xg'w!xA$eO4!|a'2Q:wO3g02cG!s6&31g02ccS;;!#`=&!#TTC_Q9!$lE%9]!#TT$;<!#=k,\!#=k,;=!#TW+CO2S;>!}&12!#TW+!#Tq'`Q!#SP%S;?O4S;@!$4hC!#V3%S;A!$4k4!#?J$9dO4S;B!$4g4!#_M%o!#V%-9Z!#V%';CO4S;DO4S;EO4S;F!#6q+f0Q:yQ!#5Y2!~s+3!~s-!%1g$2!#;G+!#3I$Q:{!#3J4!#R^E!s52F!sA:2Q!#9A$S;!&Tp,S;!%_x,!s9'I!s95J!#;@%;JO!~s$K!#HN513O!#;D,!sl$!sR$L!#HK5!tE$!&IY/;GO1S;M!#_$%;M!sb%NO5S;O!#ST5:b!#SB&2raO2S;P!#DZ$;QQ23Q!#7?$R!#^n<:ZO1S;!#K/+2S;T!#7g6S;U!#:M/;KO2S;!&:+2:{O2Q;!&:+3;K!#:M@!uO$O4O2S;!&:+/!s^$;W!#HR42!#HR+!#[4';NO3O3S;X!#H]&2raQ!#HY@;Lf0Q;F!#Gs0!$<q33!#Gs3;UO2S;Y!#Gs%2!#Gs5G!#Gs1F!#GS1!#H'F!#xc/;ZQ5@!uJ%;X!&IF6!%HQ'!#Rb$nQ;X!#H6,5O1S;[O2S;\!#q]+5!#Sm-;X!#H3/;MO2S;]O2S;^!s?&;\!sS8:j!zc%2Q;^!#H$+;N!#H$'!sD$!#H$0;]!#H$/!sf%S;_!#H$%;_Q;]!#H$+;M!#H$&Q!#G{$;[Q1KQ5@!#=~%;[!#G{-;Y!#G{0!{d&!{=7!#T{H!#G~:!s/$3{O1S;!&<;%S;!&]+4;!&]+4;c!#3K&c!~;%d!#3K2!#ju'1^Q!sg$!sM$e!#3F6!x`%3Q44O5S;f!#3$/!~b%!#8i4:2!#3:&3s0iO2S;g!#fB$;hQ2gQ;0O4S;i!#Cd+jO4S;k!#_Y9!#3C0l!#3C8m!#3C0dO2S;n!#3C1;TO2Q;n!#3C3d!#3CAf!#3C'o!#3C/dO1Q;o!#3C?4;O3S;p!#38&3s0i!#39Be!#Tl1;=Q;PQ;@O4S;qQ23Q;E!#TM1;T!#3XEmO2S;r!#3X-;ZQ4?!tb&;p!~Q;!%T5$!~R+p!~R-6O1S;sO2S;t!~3&!&Tu,;p!~M043O2S;uO2S;v!~M't!sS8:j!&UJ&;v!~M,!&UB%!sq'!~M3u!~M0!sf%S;w!~M'wQ;u!~M,43!~M3s!s=$!$Ek&;s!~M0r!~M2!zf%!zG7!#?%K!~M=!'1j,;x!~75y!s95z!~J'z!}{%{!~J3!%8s-!sg$!sM$|!~J7x!#>j&LO5S;}!#>L8;P!#CO3!~J'1!~J$~Q2^O4S<0Q9[Q9~O4S<1O4S<2!z|$jO4S<3!#`N=!vM/!&d5%S<4O1S<5O1S<!&2f+2S<7!~l8<!&aX0;{O2S<!&aX2;lO2Q<!&aX3;{!~lB}!~l'<!&aX/!s^$<:!#?1@=O3S<;!~l,1!~lD|!~l+!~[%!#6j4;AQ!#6\&<<Q2gQ;BO4S<=Q2kQ;DO4S<>!#362l!#36D<8O2S<?!#3613k!u+&<;!#36<1!#36,<;!#36+3xO1S<@O2S<A!#>b&q!~a+<;!#36/2KO2S<BO2S<C!s?&<A!sS8:j!&mU&<C!#36+2L!#36'!&mA$!#36/<B!#36/!sf%S<D!#36%<DQ<B!#36+2K!#361<@Q1!&n&,<@!#36-<?!#360!{R&!zi7!#>]E!#3#-!#363!#lH$O1S<E!~v4<F!s95G!#31%<G!~b$<H!#Jz6t!#Jz-!sl$!sR$I!#365!tE$!#Jz/:PO1S<!#L2$JQ<!#L2$<KO5S<L!#3T/!~k%!{$&i!$/A@!%gT%2!$^d+oO4S<M!#sn'<NO4S<OO4S<P!#?'9!#3=0Q!#3=8R!#3=/<HO2S<S!#3=1<7O2Q<S!#3=2<H!#3=@!uu$!#3=$T!#3=-!s^$<T!#KHH<KO3O3S<U!#3H+2!#3HB<I!#?67!#7z/2Q!#7Z'VQ9}Q;?O4S<WO4S<XQ23Q!#3H3<7!#3HERO2S<Y!#3H2g!u+&<U!#3H<2!#3H-U!#?X,7O1S<ZO2S<[!#3H&p!&zq$!~x+U!#3M/<JO2S<\O2S<]!#3M&[!sS8:j!zm%2Q<]!#3M+<K!#3M'!sD$!#3M1\!#3M/!sf%S<^!#3M&^Q<\!#3M+<J!#3M2ZQ1KQ3g!#3M&Z!#3M/!#K+1!{@&!zy7!#?]E!#3M?!s%%:!'$3,S<_!#3D4!&`_3S<!&`O&<!&`O$<b!#3W6FQ1sO1!#3\/!&`W%S<c!#3\6_!#3\3eO1S<d!#3\&d!sb%eO5S<f!$+-<|!$?Q:!%t=%!#3V%!#^r%S<gO4S<hQ;PQ!#@=$i!{a$OO4S<j!#X-<!#?{$!&uq+2S<!#Ki8<!#Ki0<bO2S<!#Ki2<QO2Q<!#Ki3<!&a,A<!#Ki'<!#Ki/!s^$<o!#3dIe!#3d$!#Kt,3!#3dCc!#3d'!#31$!s2&=!#7x+<MQ9[Q;CO4S<qO4S<r!#3S2Q!#3SEmO2S<s!#3S2f!ts&<!#L,=3!#3S-!#L,,5UO1S<tO2S<u!#3S,f!#3S-!#L20<dO2S<vO2S<!#r,&<u!sS8:j!zd%2Q<w!#3S,e!#3S+d!#3S4v!#3S0!sf$S<x!#3S&xQ<v!#3S,d!#3S2tQ1KQ3f!#3S&t!#3S/s!#3S1!{7%<l!#WYZF!#3S>9nO1S<!#Kq%S<z!#3>4!'?@3S<|!#3Q&|!~<%}!#3Q55T!#3L/{!#3L&~!#3L6z!#3L0b!#3D%1b!sZ$=0O5S=1!#?z0i!#H02!#WU$!#3J:4!#3J&S=2!#te&O4S=3Q2kQ<NO4S=!s6$5!#?z:!#3<-=6!#3<7=!#wk0<}O2S=8!#3<2lO2Q=8!#3<3}!#3<@!uu$O4O2S=9!#3</}O1Q=9!#3<H=0O3O3S=:!#3<+4!#3<C~!$,x7!#o3$<gO4S=;Q;PQ<WO4S=<Q23Q!#3<4!#L3E=7O2S==!#3<2e!ts&=:!#3<<4!#3<,=:!#3<+3yO1S=>O2S=?!#3<,e!#3<,=:!#3</1bO2S=@O2S=A!s?&=?!sS8:j!z\%2Q=A!#3<+=0!#3<'!sD$!#3<0=@!#3</!sf%S=B!#3<%=BQ=@!#3<+1b!#3<1=>Q1KQ3e!#3<%=>!#3<-==!#3<0!{/&!zh7!#XHH!#3<?1J!~g$=C!s,%D!#3%3=!#LS4=!$O_$6Q=F!~4%G!#3<2!$C|'1^Q=!#Ku%S=H!#375!t@$2O3Q8yO5S=I!#??5!#>\$!s2&0Q!$W52!~y-5!~y,J!#u&&!~{%KQ23Q!~v%L!#XS=FQ<4O1S=MO1S=!'-3+2S=O!#3-8P!#3-/=GO2S=Q!#3-1=6O2Q=Q!#3-2=G!#3-AI!#3-'R!#3--!s^$=R!#3-?94O3S=S!~{,5!~{C=H!~{+!~Y%!wH0<!#77+!#6s%d!vv%TQ2kQ<qO4S=U!#311=6!#31EPO2S=V!#312d!u%&=S!#31<5!#31-S!#31+1IO1S=WO2S=!#p8$LQ8!$9&+=S!#3+/8xO2S=YO2S=Z!#3+&X!sS8:j!%-l&=Z!#3++!%-d%!sq'!#3+2Y!#3+/!sf%S=[!#3+&[Q=Y!#3++8x!#3+2WQ1K!%/P+=W!#3+/V!#3+1!{=%!zf7!#X>H!#3+9!#oj$S=\!~d5]!s95^!~w'^!~P%_!$E]69!#?5-!sl$!sR$`!~|7\!#?5/8!#e&$J!%eZ&=aO5S=b!#3:/!~I%!s2&3!#G70]!#3@;6!#3@+c!$Ve&O4S=!{M&e!#?29!#3&0f!#3&8g!#3&0_O2S=h!#3&2OO2Q=h!#3&3_!#3&Ab!#3&'i!#3&/_O1Q=i!#?2Ia!#?2$j!#35+6!#35C`!#?21!#>y$!w1&V!$-]+=J!$-]&!vh%kQ23Q!#324O!#32EgO2S=l!#322c!t~&=j!#32<6!#32-j!#32,8O1S=mO2S=n!#?=,c!#?=-j!#370HO2S=oO2S=!#K?&=n!sS8:j!zd%2Q=p!#?=,a!#37+H!#374o!#370!sf$S=q!#37&qQ=o!#37,H!#372mQ1KQ3c!#37&m!#37/l!#371!{:%!zs7!#379F!#3702!s%7!s>$!#?3$O1S=r!#3%4s!s95t!#3<&t!~4%uQ!$h5-!~n0s!~n-!sA2r!#K@0_!#K@&_!s{%vO4S=w!#31?!$0>%spO2S=xQ!~[%!#W&<=!'F#-2S=!$bf7!~Z1uO2S=!$gw2=fO2Q=!$gw3=u!~ZB!&%~'=!$gw/!s^$=!$gw?!}<%!s2&TQ4Z!#5z,!#B<&=c!#Ax+S=|!v%+!u]-!$7Z-!$eE1!#3e-v!#3e$}!vy$!|8'}!vr'DO2S=~!sB9!{r%iO2S>0O2S>1Q=~!sK37OO2S>2Q>1!se6:j!&Bk%Q>2Q:;!};'!$OE+!sD$!};17O!#IR0!&CS$>3!};&>3Q7O!#IR,_!};+!sk/>0Q1DQ:=Q1D!$fM$g02eGS>4!yv%1O6O5!'P\$g02g8p,2rag02hfQ!$]7$2S>5O2S>6Q1!'R5%g02iNS>7Q19f0g02j3S>8Q19g02jXS>9O2S>:O3g02k=S>;!$2T&!$<:&!'RC/^!&Nh&><!t-+Q!t%$Q>6Q!s}$f0!|[$!so9N!$G?&!$9R$>=Q!$Bl%!sl'!t6$f0O2!ss%Q><O2S>>!sw1i2I1z!s|$I!tm%!$7B'!sq-f0Q!s^3!uH0!s>+!s^+f0!sS62z!sS0O2!t+%!t@%>>!vV$lf!sD'!&+}&>=O2Q!wz$!s='BQ>=!zP$Q:=Q>=!s;$!uo4!sM&>5!z8%!u52e!w64!sG4>9g02nTO6!#;e$!tt%:7O3S>?Q3t!s6%!$cP%!tO2>?Q>:O3S>@!v90!'UY5!~c2=xQ!~D%S>A!~G<!#8h3!#8k-FQ<!$%_4>!#Op$6Q>BO2O3S>Cg030=!#D=&i!#\%,y!#8&/1!$Ag2!zq%!$mY$3S>D!#7q%!t|&!uc+!#4L6!#7'/>CO2S>E!#7'2yO2Q>E!#7'2>C!#7'@!tU$O4O2S>F!#7'-!s^$>FO!$w|VfQ9!%VY%9[!%X%'<gO4!#sH2;A!#sH&Q!$JG'=J!#:f$f|O2S>G!#Ng%!$J1D!$Kh$S>H!$$e&!#OX3!$q+$=x!s<&<M!#Ck,c!#Ck-!#8w$!$UG,4!#8v5!z^/f0O5g030i!%R_&!%0;$!$Ar1H!$Ar1G!$AR1!$B&F!$Ar/>If4f8!$R,?!$R04!&_[-2O2!&_J-!%AzC!$R`@Q6`Q!&ZC$7=Q!&Z8,!%:4+!sfE!%9r'7H!sf+!%9_H!ue'hf0Q1]f1!#;~&1hf1!&XG$1KO!%B%1!%90$f0Q1D!%8t&LOO3!$T,A8!%5H$!xW+!#HE&4~Q>!$Mp$2O!$VcyQ;:!vA'I!w%0!$ViJ!t|$Bf0!v'$!#E1%!$Vy'1D!$VyB!sm%Q1DQ73O3!#<9%73!s:$!v2$6!v2$f0O4!#;^$f1Q1Df0O6!sF&5!vR&DO4g032VQ1AQ3Rg034?S>JQ!#3n$!s/~!s/A=!s%$!$]p$Rf?Q2OQ1n!~B$p,2sp!+LW,>f=f<p,3s0ip!$6O%q!+J@$f8f7f6f5p,3s2!sC$3!s+$4!s+$5!s+$6i!+K1>4f!$^\$O!#8f9!%jO->KO3Q1g!%>-+f0!s7&!+PH'!s7'XQ1Af0O!&\{$!wS$0!wS,!s;$@!s;'FpQ98!s;&!s>+!%Ih'!s6'!%P8%O2Q2~p,2Stp,2s!s'%O3S>LO2!s$,S>MO2i2J2m'!y/$JO2i2K2t!$`>$KO2i2L2t!'?\$LO2i2M2t!yY%!s^$N2t!#A?$NO2i2O2a7!s4$OO2i2P2a!sl%PO2i2Q2a!sl%QO2i2R2a!sl%RO2i2S2a!sl%SO2i2T2a!#7r$TO2i2U2a!&e/$UO2i2V2t!sB%VO2i2W2t!sB%WO2i2X2t!$bJ$XO2i2Y3ms!uI%Y!#;`EdQ>G!#;`$;>!#;`?!#:v+!#<8$S>N!#;q'2!$_G&EO2S>!#M%'JQ9iQ9!&M}H:4!s|&P!#;t;\!#;t3!tF+DO2S>Q!#<%+9X!#<K%!#Mz'!zs56!zs/!~O$YS>SQ!~O~!~OT!x-E!w\,}!v^&T!v4,LO2S>U!$8{%!s;'RO2S>V!xYI!s[+JO2S>!%9?%>X!xf5TO2!wC'J!s<,NO2S>!+No,>Q!sh&ZO!%|nKp+01KO2S>!&]E$!y3;!t2,O!t2&!yD>SO2S>!#c?&=c!s?,MO2S>!%G+,;>!ss&_!ybBE!#G?,>KO3Q>M!#Bu%J!s-&K!s-&L!s-&!sF'N!s-&O!s-&P!s-&Q!s-&R!s-&SO!~y+!~s'!~m'!~g'!~a%S>`!}@$Q!{2~!{2A!{%\!&bp%>aQ!x\'!w`+QO2S>b!ztRIO2S>c!s{&d!zt+!xi,JQ>^Q!xK'!zL9>X!z1;>!#I44>V!sH'cQ>UQ>T!yMBD!#Mf-!#=p:!zp$!#=s~!#=sL!{?~!{?=p+01D!{4~!{49!{'\]!z-&eQ>W!{'2PO2S>f!{'RHO2S>!%T<%>h!{',V!{'-!z%,!{':d!{'<_!{'5b!{'-[Q>a!{'BC!{'KR!~#$!{-~!{-~!{-^p+01C!z~~!z~0!zu\!%X&%>iQ!#60%!z@,OO2S>j!zuRGO2S>!${[%>l!zu,b!zu-!ys,!zu:h!zu<T!zu5f!zu-WQ>e!zuBB!zuKQ!}q$!v#$!zx~!zx~!zxT!%>K+!zt~!zk_X!yn&mQ!#5p%Q>Y!z^RFO2S>n!sn&o!z^,f!z^-!y\,!z^:l!z^<a!z^5j!z^-cQ>i!z^BA!z^K!zY&+01N!z^2!x6+!ze~!ze~!ze;!z]~!zT_!#SN%S>pQ!#5O%Q>^!zT@>\!z6,j!z6-!y4,!z6:o!z6<e!z65Y!z6-gQ>m!z6B@!z6K!z1&+01M!z6;!z?,!z=~!z=~!z=0f~!z-p!y}R>PQ!#4]%Q>U!ylAZ!yl,Y!yl-!xj,!yl:\!yl<i!yl5^!yl-kQ>p!ylB?!ylK!yg&+01L!ylDp+01H!yo~!yo~012Rf}!ygg!y^SN!#Xq&Q>!#ua@>_!y^,^!y^-!x\,!y^:Z!y^<m!y^5U!y^-nQ>P!y^B>!y^K!yY&+01K!y^HGp+01F!ya~!yaxf|!yY^!yPSH!#`O&Q>W!yPAT!yP,U!yP-!xN,!yP:_!yP<p!yP5!$5l,>OQ>N!yPB=!yPK!yK&+01J!yPHFp+01Ep+01D!yS~!ySnf{!yKU!yBR;A!#dj&Q>c!yBAa!yB,[!yB-!x@,!yB:T!yB<P!yB5W!yB-QQ>H!yBB<!yBK!y=&+01I!yBH!y=%p+01Cp+01B!yE~!yEdfz!y=L!y4R:2!#nm&Q>g!y4Ae!y4,W!y4-!x2,!y4:a!y4<N!y45c!y4,;>Q;A!y4B;!y4K!y/&+01H!y4H!y/-p+01Ap+01@!y7~!y7Zfu!y/C!x~R9b!#lj&Q>k!x~Ai!x~,!w|+J!w|/!x~:e!x~<H!x~5!sH+cQ9}Q:2!x~B:!x~K!xy&+01G!x~H!xy3f~!x{]y!x{rft!xs:!xjS\!#jQ&Q>n!xjAm!xj,!wh+J!wh/!xj:i!xj;!yJ%!xj1k!xj-[Q9b!xjB9!xjK!xe&+01F!xjH!xe0f}!xg]xfw!xghfs!x_1!xVSh!#h2&Q>O!xVAp!xV,k!xV-!wT,!xV:m!xV;!y6%!xV1n!xV-]!$,2%!xV>8!xVK!xQ&+01E!xVH!xQ,f|!xS]wfvfu!xS^fr!xK$!xBSZ!#ea&Q>Q!xBAP!xB,n!xB-!w@,!xB:p!$2+;b!xB5O!xB-!$3?+!xB<7!xBK!#IX,!xBH!x=&f{!x?]vfuftfs!x?Tf6Q5Z!x-&>R!uMA!#Ec-!#`OC!uH&fz!uJ]!uH$fr!uJ<!$6O,O3S>qQ!$>D/6O3S>rQ!$>G/!s:$sQ!$>J'6O2S>tQ!$>M'6!$>M+S>uQ!$>8'6!$>P+S>vQ!$>S-6!$>S&S>w!s9+!$>V%S>xO2S>yQ>LO2S>zO2S>{O2S>|O2S>}O2S>~O!+aJ$RQ>RO2Q>qeQ5ZQ>rQ>~f9!s1$sQ>}f8!s1$tQ>|fD!s1$uQ>{f0!s1$vQ>zfC!s1$yQ>L!s/$wQ>xf<f=O4Q2z!$@$+O!#@%'!s$G!#=>%>`O2eO4Q;;Q1Ag0353!y78!y$-!xa\p,1F!xM$!&s;%!,qR&1!,pu/!,q1$!,p{9Q1p!$L7%!zQ+1m!us$Q!,l8&!w2$3ei2Z2STpB212Z!s+$Hi2[2FR!s2$[OBi2\3sfE!s5$\OB!s$3Q:wf0O6!s`%!s;'i2]4Heqm!s<$]i2^2m!+C<$^!t6%i2_2WM!s2$_i2`2MU!s2$`i2a3dWD!s3$a!tO%i2b3GO!tn%bi2c5GUAR!sH%ci2d3dS!&_e$di2e9diet_hull!s9$ei2f3dHd!s3$fi2g3dH!s@%gi2h3dH!t1%hi2i2C!%|4$ii2j2MI!s2$ji2k2H!&`q$kO!s-%]i2l2m!$M2$!sq%!vR%_!s+$`!s+$!u/&!s+$b!s+$c!s+$!tV%e!s+$!+Iz$g!s+$!+Gq$!$Nr$j!s+$!t<+!s+$!vR&!s+$!t6t!t8&!xG$Q!%~H-!,r<$!,r15qQ!,qe<U!,pIN2!#4q+!,AT,!zP$m4SPH!wL%!+`[$Z!s+$_!s+$`!s+$j!s+$c!s+$bi2n2FC!s2$!+dE$[i2o3x3!$H{$oi2p3x3!$Hz$pi2q3x29!s3$qi2r3x28!s3$ri2s3x2!#8`$si2t3x2!sZ%ti2u3x1!sZ%ui2v3x1!sZ%vi2w3x1!$KK$wi2x3x1!$KJ$xi2y3x1!$KI$yi2z3x1!$KH$zi2{3x1!$KG${i2|3x1!tC%|i2}3x1!u+%}i2~3x1!tP%~i302x!t5$30i312x!t4$31i322x!t3$32i332!+P=$33i342w!t>$34i352w!t=$35i362w!t<$36i372w!sV%7i382j!t:$3!uP%lo").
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
      rw_cells psegs m1 q (frame j0 w1 w2 w3 w4) ->
      rw_cells psegs m1 Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail) ->
      rw_cells psegs m1 got_ssp [C8 (Z_to_bv 64 ssp_guard)] -> rw_cells psegs m1 ssp_guard [C8 canary] ->
      mem_inv psegs m1 ->
      munch [(bv_unsigned sp - 112, bv_unsigned sp); (Fp + 32, Fp + 64)] m m1 -> wmono psegs m m1 ->
      stk psegs m1 lo q ->
      0 <= c < iov_total iov -> iov_total iov <= 67108864 ->
      implM psegs (stdio_write_loop fuel fd (iov_advance iov c)) st POST
          (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -112)) gp tp x5 x6 x7 (Z_to_bv 64 (zlength s)) (Z_to_bv 64 Fp)
                   (Z_to_bv 64 c) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 iovcnt) (Z_to_bv 64 iovp) x20 (Z_to_bv 64 ssp_guard)
                   (Z_to_bv 64 (iov_total iov)) s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 0x1b6d8) fc None m1 (seg_rom psegs)).
    Proof.
      induction fuel as [|fuel IH]; intros until x31; intros IR FR FC GOT GUARD MI MU WM ST Hc TOT.
      { cbn [stdio_write_loop]. apply implM_unr. }
      pose proof (bv_unsigned_in_range 64 sp) as SPHI. unfold bv_modulus in SPHI. cbn in SPHI.
      unfold got_ssp, ssp_guard, STDIO_WRITE_DEPTH, GLOBALS_TOP, frame, file_cells in *.
      (* [comment removed for export] *)
      Ltac cont IH total iov' FR FC GOT GUARD MI MU WM ST DATA :=
        let rsp := fresh "rsp" in let ans := fresh "ans" in let Hdec := fresh "Hdec" in let ci := fresh "ci" in
        let Hans := fresh "Hans" in let Hcase := fresh "Hcase" in let Keq := fresh "Keq" in
        intros rsp ans Hdec; apply dec_writev_Some in Hdec as (ci & -> & Hans & Hcase);
        replace (iov_total iov') with total in Hcase by (rewrite ?iov_total_1, ?iov_total_2, ?zlength_skipn; unfold zlength in *; lia);
        apply implM_from_evt; sys_nret;
        sysret_fast 0x1b6d0%Z;
        zstep; zstep; (if_cases Keq; zify_cond Keq);
        [ apply evt_done; replace (ans =? iov_total iov') with true by (symmetry; apply Z.eqb_eq; rewrite ?iov_total_1, ?iov_total_2, ?zlength_skipn; unfold zlength in *; lia);
          apply implM_ret;
          eapply ok_path; first [exact FR | exact FC | exact GOT | exact GUARD | exact MI | exact MU | exact WM | exact ST]
        | apply evt_done; replace (ans =? iov_total iov') with false by (symmetry; apply Z.eqb_neq; rewrite ?iov_total_1, ?iov_total_2, ?zlength_skipn; unfold zlength in *; lia);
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
        cbn [stdio_write_loop]. apply implM_sysk.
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
        { at_node_red; split_spine; try reflexivity; try lia;
            try (cbn [map concat length]; rewrite ?app_nil_r, ?length_app, ?length_to_bytes, ?length_skipn; unfold zlength in *; lia);
            try (rewrite unsigned_lit by lia; cbn [map length]; lia).
          eexists [(_, _)]. split.
          + rewrite unsigned_lit by lia. eapply frame_iov1. exact FR.
          + constructor; [|constructor]. split; [|split].
            * cbn [snd]. rewrite length_to_bytes, length_skipn. f_equal. unfold zlength in *. lia.
            * cbn [fst]. apply (data_ok_task _ _ (data_ok_skipn_w _ _ c DB ltac:(lia))).
            * cbn [fst]. apply (data_ok_now _ _ _ (data_ok_skipn_w _ _ c DB ltac:(lia)) MU). }
        cont IH (zlength b - c) [skipn (Z.to_nat c) b] FR FC GOT GUARD MI MU WM ST
             ltac:(idtac; split; [lia|]; split; [reflexivity|]; split; [f_equal; rewrite zlength_skipn; unfold zlength in *; lia|];
                   apply (data_ok_skipn_w _ _ c DB ltac:(lia))).
      - (* [comment removed for export] *)
        destruct IR as (-> & -> & -> & -> & DA & DB).
        pose proof (bytes_at_bound _ _ _ _ (proj1 DA)) as BA. pose proof (bytes_at_bound _ _ _ _ (proj1 DB)) as BB.
        rewrite length_to_bytes in BA, BB.
        change (Z.of_nat (length a)) with (zlength a) in BA. change (Z.of_nat (length b)) with (zlength b) in BB.
        rewrite iov_total_2 in *.
        assert (Za : 0 <= zlength a) by (unfold zlength; lia). assert (Zb : 0 <= zlength b) by (unfold zlength; lia).
        cbn [stdio_write_loop]. apply implM_sysk.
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
          { at_node_red; split_spine; try reflexivity; try lia;
              try (cbn [map concat length]; rewrite ?app_nil_r, ?length_app, ?length_to_bytes, ?length_skipn; unfold zlength in *; lia);
              try (rewrite unsigned_lit by lia; cbn [map length]; lia).
            eexists [(_, _)]. split.
            + rewrite unsigned_lit by lia. eapply frame_iov1. exact FR.
            + constructor; [|constructor]. split; [|split].
              * cbn [snd]. rewrite length_to_bytes, length_skipn. f_equal. unfold zlength in *. lia.
              * cbn [fst]. apply (data_ok_task _ _ (data_ok_skipn_w _ _ (c - zlength a) DB ltac:(lia))).
              * cbn [fst]. apply (data_ok_now _ _ _ (data_ok_skipn_w _ _ (c - zlength a) DB ltac:(lia)) MU). }
          cont IH (zlength a + zlength b - c) [skipn (Z.to_nat (c - zlength a)) b] FR FC GOT GUARD MI MU WM ST
               ltac:(idtac; split; [lia|]; split; [reflexivity|]; split; [f_equal; rewrite zlength_skipn; unfold zlength in *; lia|];
                     apply (data_ok_skipn_w _ _ (c - zlength a) DB ltac:(lia))).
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
          { at_node_red; split_spine; try reflexivity; try lia;
              try (cbn [map concat length]; rewrite ?app_nil_r, ?length_app, ?length_to_bytes, ?length_skipn; unfold zlength in *; lia);
              try (rewrite unsigned_lit by lia; cbn [map length]; lia).
            eexists [(_, _); (_, _)]. split.
            + rewrite unsigned_lit by lia. eapply frame_iov2. exact FR.
            + constructor; [|constructor; [|constructor]]; (split; [|split]).
              * cbn [snd]. rewrite length_to_bytes, length_skipn. f_equal. unfold zlength in *. lia.
              * cbn [fst]. apply (data_ok_task _ _ (data_ok_skipn_w _ _ c DA ltac:(lia))).
              * cbn [fst]. apply (data_ok_now _ _ _ (data_ok_skipn_w _ _ c DA ltac:(lia)) MU).
              * cbn [snd]. rewrite length_to_bytes. reflexivity.
              * cbn [fst]. apply (data_ok_task _ _ DB).
              * cbn [fst]. apply (data_ok_now _ _ _ DB MU). }
          cont IH (zlength a + zlength b - c) [skipn (Z.to_nat c) a; b] FR FC GOT GUARD MI MU WM ST
               ltac:(idtac; split; [lia|]; split; [reflexivity|]; split; [f_equal; rewrite zlength_skipn; unfold zlength in *; lia|];
                     split; [reflexivity|]; split; [apply (data_ok_skipn_w _ _ c DA ltac:(lia)) | exact DB]).
    Qed.

    (* [comment removed for export] *)
    Lemma stdio_write_body : forall (x5 x6 x7 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
      implM psegs (stdio_write (St:=St) fd buf s) st POST
            (MS (mkR ra sp gp tp x5 x6 x7 s0i s1i (Z_to_bv 64 Fp) (Z_to_bv 64 S) (Z_to_bv 64 (zlength s)) x13 x14 x15 x16 x17
                     s2i s3i s4i s5i s6i s7 s8 s9 s10 s11 x28 x29 x30 x31)
                F (Z_to_bv 64 0x1b5b8) fc None m (seg_rom psegs)).
    Proof.
      intros.
      pose proof (bv_unsigned_in_range 64 sp) as SPHI. unfold bv_modulus in SPHI. cbn in SPHI.
      pose proof SSP0 as SSP. destruct SSP as [GOT GUARD]. pose proof FC0 as FC. pose proof ST0 as ST. pose proof MI0 as MI.
      unfold got_ssp, ssp_guard, STDIO_WRITE_DEPTH, GLOBALS_TOP, file_cells in *.
      pose proof (bytes_at_bound _ _ _ _ BUFB) as BB. pose proof (bytes_at_bound _ _ _ _ SRC) as BS.
      rewrite length_to_bytes in BB, BS. change (Z.of_nat (length buf)) with (zlength buf) in BB. change (Z.of_nat (length s)) with (zlength s) in BS.
      assert (Zb : 0 <= zlength buf) by (unfold zlength; lia). assert (Zs : 0 <= zlength s) by (unfold zlength; lia).
      assert (DBUF : data_ok B buf) by (split; [exact BUFB | split; [lia | exact SEPB]]).
      assert (DS : data_ok S s) by (split; [exact SRC | split; [lia | exact SEPS]]).
      change (bytes_at psegs m S (to_bytes s)) with (boxed (bytes_at psegs m S (to_bytes s))) in SRC.
      change (bytes_at psegs m B (to_bytes buf)) with (boxed (bytes_at psegs m B (to_bytes buf))) in BUFB.
      pose proof (munch_refl [(bv_unsigned sp - 112, bv_unsigned sp); (Fp + 32, Fp + 64)] m) as MU.
      pose proof (wmono_refl psegs m) as WM.
      unfold stdio_write, WRITE_MAX.
      destruct (Z.ltb_spec0 67108864 (zlength buf + zlength s)) as [BIG|LENS]. { apply implM_unr. }
      apply Z.nlt_ge in LENS.
      cbn [stdio_write_loop]. apply implM_sysk.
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
        apply implM_from_evt; sys_nret;
        sysret_fast 0x1b648%Z;
        zstep; (if_cases Keq; zify_cond Keq);
        [ apply evt_done; replace (ans =? iov_total iov0) with false by (symmetry; apply Z.eqb_neq; rewrite ?iov_total_1, ?iov_total_2; unfold zlength in *; lia);
          let L := fresh "L" in
          lazymatch type of FR with rw_cells _ ?mf _ (CB 8 ?j0 :: C8 ?v1 :: C8 ?v2 :: C8 ?v3 :: C8 ?v4 :: _) =>
            pose proof (fun fuel x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31 =>
                          loop_L2 fuel iov0 ans mf j0 v1 v2 v3 v4 iovp iovcnt x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31) as L end;
          cbv beta in L; rewrite ?iov_total_1, ?iov_total_2 in L; unfold ssp_guard in L;
          eapply L; clear L;
          first [exact FR | exact FC | exact GOT | exact GUARD | exact MI | exact MU | exact WM | exact ST
                | unfold zlength in *; lia
                | cbn [iov_rel]; DATA ]
        | apply evt_done; replace (ans =? iov_total iov0) with true by (symmetry; apply Z.eqb_eq; rewrite ?iov_total_1, ?iov_total_2; unfold zlength in *; lia);
          apply implM_ret;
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
        { at_node_red; split_spine; try reflexivity; try lia;
            try (cbn [map concat length]; rewrite ?app_nil_r, ?length_app, ?length_to_bytes; unfold zlength in *; lia);
            try (rewrite unsigned_lit by lia; cbn [map length]; lia).
          eexists [(_, _)]. split.
          + rewrite unsigned_lit by lia. eapply frame_iov1. exact FR.
          + constructor; [|constructor]. split; [|split].
            * cbn [snd]. rewrite length_to_bytes. reflexivity.
            * cbn [fst]. rewrite unsigned_lit by lia. apply (data_ok_task _ _ DS).
            * cbn [fst]. rewrite unsigned_lit by lia. apply (data_ok_now _ _ _ DS MU). }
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
        { at_node_red; split_spine; try reflexivity; try lia;
            try (cbn [map concat length]; rewrite ?app_nil_r, ?length_app, ?length_to_bytes; unfold zlength in *; lia);
            try (rewrite unsigned_lit by lia; cbn [map length]; lia).
          eexists [(_, _); (_, _)]. split.
          + rewrite unsigned_lit by lia. eapply frame_iov2. exact FR.
          + constructor; [|constructor; [|constructor]]; (split; [|split]).
            * cbn [snd]. rewrite length_to_bytes. reflexivity.
            * cbn [fst]. rewrite unsigned_lit by lia. apply (data_ok_task _ _ DBUF).
            * cbn [fst]. rewrite unsigned_lit by lia. apply (data_ok_now _ _ _ DBUF MU).
            * cbn [snd]. rewrite length_to_bytes. reflexivity.
            * cbn [fst]. rewrite unsigned_lit by lia. apply (data_ok_task _ _ DS).
            * cbn [fst]. rewrite unsigned_lit by lia. apply (data_ok_now _ _ _ DS MU). }
        cont0 (zlength buf + zlength s) [buf; s] (bv_unsigned sp + -104) 2 FR FC GOT GUARD MI MU WM ST
              ltac:(idtac; split; [lia|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
                    rewrite !unsigned_lit by lia; split; [exact DBUF | exact DS]).
    Qed.
  End Body.

  (* [comment removed for export] *)
  Lemma stdio_write_spec :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (Fp : Z) (flags : word) (wend B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
           (buf s : list Z) (S lo : Z) (canary : word),
      rw_cells psegs m Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail) ->
      bytes_at psegs m B (to_bytes buf) ->
      bytes_at psegs m S (to_bytes s) ->
      a0 = Z_to_bv 64 Fp -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 (zlength s) ->
      (fd = 1 \/ fd = 2) ->
      stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - STDIO_WRITE_DEPTH) -> (GLOBALS_TOP <= lo) ->
      ssp_cells m canary -> mem_inv psegs m ->
      (0 <= Fp) -> (Fp + 232 <= lo) ->
      (Fp + 232 <= got_ssp \/ got_ssp + 8 <= Fp) -> (Fp + 232 <= ssp_guard \/ ssp_guard + 8 <= Fp) ->
      (0 <= B) -> (0 <= bufsize) -> (zlength buf <= bufsize) -> (B + bufsize < 2^64) ->
      (0 <= S < 2^64) -> (S + zlength s <= 2^64) ->
      (bv_unsigned sp < 2^47) -> (B + bufsize <= 2^47) -> (S + zlength s <= 2^47) ->     (* [comment removed for export] *)
      (s = [] \/ ((S + zlength s <= lo \/ bv_unsigned sp <= S) /\ (S + zlength s <= Fp + 32 \/ Fp + 64 <= S))) ->
      (buf = [] \/ ((B + zlength buf <= lo \/ bv_unsigned sp <= B) /\ (B + zlength buf <= Fp + 32 \/ Fp + 64 <= B))) ->
      implM psegs (stdio_write (St:=St) fd buf s) st
            (stdio_write_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp flags B bufsize wfn fd mode lbf tail
                              (zlength s) lo canary m st)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 0x1b5b8) fc None m (seg_rom psegs)).
  Proof.
    intros until canary. intros FC BUFB SRC -> -> -> FD ST LO GLO SSP MI Fp0 FPLO FSEP1 FSEP2 B0 BS0 BUFLE BShi S0 Shi SP47 B47 S47 SEPS SEPB.
    eapply stdio_write_body; eassumption.
  Qed.
End StdioWrite.
