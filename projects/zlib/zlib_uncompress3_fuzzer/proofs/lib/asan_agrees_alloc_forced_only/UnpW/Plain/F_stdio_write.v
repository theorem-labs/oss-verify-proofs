(* reloc-zl14c 8aba60da6b47a71b97d419336a512c59 *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg F_syscalls StdioFiles Stdio_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_stdio_write () := KReplay.lz_vm "#$[nI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00C99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC:!t2s4UnpW5Plain4PImg5psegsC56Stdlib6ZArith6BinInt1Z3addC!w|@;bv_unsigned!x'>Z03!w^G1C<!uh~=F_stdio_write:StdioWrite4Body5frame!w9~in!tA%Files:file!xT&!y`t4Spec6Prelim7zlengthI!wc?0!um~in:F_syscalls7got_sspK!|lA2I!|lx5Cells4cell00K!t1~!t1%1!|IA7Z_to_bv!wB~!wB09ssp_guard!wDB1!#52x3Mem7mem_inv!t0y5Frame5munch!#7f<prod!#9`-!sF81!#5j<sub!#5@?2!uS~e5wmono!t0~e3stk!zwAD!#8B,_in_range!w625Logic3and00!vi<2le!vh@!wK=2lt!trA:bv_modulus!vKy8StepFast;sf_evt_ste!#5,=uni!|g|!w~&mkRK!#@eB!zZv6Common8PropExec7seg_romK!#CtC!#5vAD!#5v%_obligation_1K4ELinuxProcessSemantics5Riscv5Instr5instr06!sRHmsize04!x$=bool!x${6MState2MS!tzA7Prelude4tree02!sSO1!y&D!sH3!}q%2eq01I!s@;0C!tQ:?!s<2>!ta$!sE+:fetch_wordI!w8A0!wXB2!tPZ8is_ecallI!y`M!ud<!w7&DecodeC:d!s-$_any!#3z~ast?sf_install_loa!#HrA6bv_addC!yLIsext!wB<3nat!#My-!sE71!#7@Dextract!#8K=N01!xOK6BvBase@le_bytes_to!yw$K!y7Y>machine_result01!y?A3Sem4core00K!sOJ1!wPI9bvmap_setI!u@Y=!u@'state!#Qiz!zS0load8_direct!#H/~!#H/$2!t1~!t1&5!vS~Fast=sf_addr_ztobv!#@~;6of_natC!#7668eq_trans!#=r~!#=r$9b_addsext!#XM}D!#E2'!#>?&add!wM~Fast6!wM$2!t4~Fast7sf_refl!x5<ind_r!x5~!x5&5!vq~!x1$F!x17_rC!#5wC5alu64!#C?Galuop!#Bwv!#FO3alu_add!#EQM:!y_~Fast8sf_congT!tbN7!#AgY<write_to_mem!uNy3Mem2wa!t'}3le8!wY~Fast@!#Bq,store!#@MQ=!|8$!#@R&!t{~!t{'!ts$!#=B&I!#CX?!#ic~>!#ic&_boun!#4Cy!#=h$:!t6%size!#Z|<pow!#:z~!#^>%!wD%_c!x[$!#N>74True!#Q-z!tZ$A!w@+!t[%ok!wC~s5c!w>$!t0~7cell_at!t2~s6c!}U~!{v2writ!vO~ls8!vO$up!}'z3TacA!yq%lb_of!~?&!#W5;!#nf$!tZ~!tZ%u!tZ-!t:|5dfact!t-}?!#3F%tx_introK!t8|4ibnd!#[j93and!#[k9!#4m$0!#Fh77f_equa!#G,86eq_sym!#7G;9add_assoc!x+~ib!#5d{3Tac9!x++!t2}@!#3N'frame_h!#`Z8or00C4!w2&9micromega;ZifyClasses7rew_iff!sMB5mkre!#LI9if!#Lg&!si@6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morph!u1Ceq!vB$!zu24Znat5Nat2Z9is_nonneg!{B<>pow_po!sND:pow!sJ&I!te5:ZM!tp,!s_$!yo$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'!z17!su%5eKin!#gB=uni!t\?4ki!#4\$!t|D6!sJF4K!uHL!tA77EnvRing5PExpr03!sIE2!sIE1!tbD3Op203!w$<8B!u&&C!yQ@CZ!sT$Checker_s!#=R$!sX?=!sX0C!ye<4fi!#<i{Mem:!#?-$_le8K!t~@!|'02!vuD5Psatz!yN8!sO82!tLN1!}Q@3!sD@!z8F4!{RF3!#:%|6wds_okI!#=F|wdesc!$1Iz!t0-1!vC}>munch!#Ik$_w!#RfzFrame;wmono!#J~~3Tac;stk!uE&h!#]=M!#ZFu!#`_28!#`_%i!#<O;7add_0!#eav3!#hD44!t4~!t4,!$%pN5!sRG;branch_cond02!#O=;4negb!#uGH6bv_eqb!v,~!#dj-1!t6~Fast<sf_!vA&pc!#G=75proj2!#\y<eqb!#<4'4Bool!s'$>negb_false!#EH6!#s9+eqb_eq!#>mH1!#NJ;!#=B{4Exec3ev!#sQ~@!#n=&lit_self!#3c~!#3c$6v!#3a$!$%:?9bv_!#p/$!$'@En!sKFnot!#pkD2w!$45~te6ret_pc!t2~te;!t2%_fold!uC~te6w1_lit!#64M4!#=J~;stk_release!}F~8evt_don!$Bm82ex!$6V3!s@,1C;!tfs!$T'F@!s=-_post".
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

Definition STDIO_WRITE : Z := 0x1b63c.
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
              F (Z_to_bv 64 0x1b6d0) fc None m1 (seg_rom psegs)).
    Proof.
      ltac2:(KReplay.run1z (kr_t_F_stdio_write ()) [] "#-&qp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q15!s\%<O1pB1!t=$=g002]S1>Q1<O1S1?Q1:!s%hg003=S1@g004aS1AfIg006IS1Bg006fS1CQ19p,2spO2S1Dg007PS1E!ua27nS1FQ1FQ!ug'GO1S1H!s2%IO1S1JO1S1KO2S1Lg008SfHfGfFfEfDO5O4Q1@Q1AfJp,2Fpg00:Tp,5flagsp,4wendQ1Bp,!tb$<GS1Mg00=mS1Np,3bufO2O2S1Op,1Bp,3wfn!s0%7bufsizep,2fdp,4modep,3lbfp,4tailO;!tH+Kg00>Kg00@;S1Pg00@[S1Qg00B>S1Rg00CaS1SQ19g00DGS1TO2S1UO1g00F9S1VQ1QO1O3!sv+LQ1TQ1PQ1QQ1Rp,6canaryO1Q!sQ+S1WO4g00FYS1XQ1AfMO2g00H;S1YQ!tQ$I]S1ZQ1NQ1NO2S1[g00J=S1\!s9%g00J]S1]Q!w[$K:S1^Q!w+%_O2Q1DO4!tN$[Q!sW'!va$2FpQ1^Q!z@%`O2S1a!s>0!zS$bO2S1cO4!t{$[!uN$3S1dp,1mfNO3g00KXS1eQ1A!s9$O!s9$M:S1fQ1AfPp,2loQ1L!uU$NZ!yV,g00OMS1gg00OhS1hg00PDS1iQ1D!sC$PbS1j!uF%Q>Q19O1O2!s?$QgS1k!t=$4POSTg00SRS1lp,2stO2S1mg00T2S1nfLQ!wl$Q1LO2S1op,2gpp,2tpfKfJfI!sD'MQ1Np,1sO2S1!{?$q!s@%!v#$O2S1r!z^,fCfBfAf@f?f>!sf'^!{f-!{^%!s2+2!s51!s2/!~d$sO1S1tO1S1uO1!s$1S1v!s73wO2S1xf=p,2s7p,2s8p,2s9p,3s10!s+$1f<f;f:f9OOp,1F!tp7!tg/!s/>!}q&yO1S1z!tQ,{O1S1|!s2%}!s,%~O1S20!tv+2S21p,2fcg00URS22Q1:O1S23fRg00V4S24Q1A!|;$W^S25Q11!z@%26!tw$!vE/!u'8!tw22!s/1!w22!u=%2!t-$8O1S29!s7%!ta$;!uN+2<O!w20O1S2=!s95>g00XAS2?Q26Q2>O2O3S2@g00Y4S2Ag00Y`S2Bg00ZLS2CQ!uS%!tK%D!wL&!s4%EO1S2FQ2?Q!s?%!t;$!st$GQ25!s;&!y4$2H!sL-<!sL%!t#&12Q!wf$2IO1S2J!sH$!uN$K!sY$JQ2K!sz%LO5S2M!sy$4O1S2Ng00ZlS2Og00\LS2PQ1:Q!s+@g00]9!x7&Qg00]fS2RQ1:f9O2Q2QO4Q!s5%CO2S2S!s8/IO2S2T!sr'Q!s<%!{#$!s`&S2UO4S2V!s@+gpO2S2W!tS1!s_&f?!s\+X!s8&GO2S2Y!t/43s11!sR+ZO4!t_+LO2S2[!u_7!t2'A!s^+\!s8%Q1rO2S2]!u<6!uv'S2^!t0+KO2S2_!t&8Q1x!sW+`!sU&EO2S2a!tS3;!sN+bO4O4S2cO4Q23!wm=!s_'B!s_+d!tB'qO2S2e!u468!sR+f!u4'p,2t!wG$g!t,9>!sY+h!s8&FO2S2i!sN3<!sN+j!wC,Q1oO2S2k!u6?@!s_+l!s['!#73$1BO2S2mO2S2n!uB43s10!s_+o!wQ+JO2S2p!t79=!sV+q!s8&DO2S2r!sN3:!sN+sO4!wR%tO4S2u!#6`7FQ!#5b0vp,2fcQ23fRQ!#5P%O7S2wg00^HS2xQ!#Co$26O1S2!~+$zQ2RQ2yQ2@O2S2{O2g00^bS2|Q2zg00_<S2}Q1AQ2!{F${O3dQ2xg00`>S2~g00`^S30O2S31Q2|Q!s9$a>S32Q2@O1Q30!sW%!tF$Zg00b>S33!#?<$34O1S35Q2RQ34Q1\Q!s?$Q2MQ2NO4O2S36O2Q2|Q35g00bjS37!s{&6O3dg00c[S38!tj$!u`%fRg00eJS39!vC$rg00eoS3:Q2JQ19Q2LO3S3;O3S3<g00fZS3=Q!s%7g00g9S3>!#7-%3?!#7;,3@Q1?g00gX!#Bo$hA!s-&_f0O1O4i202bspB0120S3AQ2m!#4~$i_S3B!uy%jgS3CQ1=O2S3D!un$CQ1=g00kPS3Eg00l9S3FQ2D!y-$Gf0!}<=!s+%sQ2r!#5[%pQ2UO4S3GQ!#5%+!{?&fHO2S3HQ!#4M/MO2S3I!su1dQ2]Q!#3g$!#4g'`Q2iQ!|j%S3JO4S3K!~}C!#7>$S3LQ2eQ!~P%!~C+XQ2YQ2q!su%MQ!}Y3\Q2TQ!|f%!#5/'hQ2aQ2bO4S3N!|#%O5!{y$!x\%21!|&&2!yq$OO3!{p'O5fSO4O2i211x!w_$1Q3Bg00liS3PQ2wO2S3Qg00n0S3RQ1AfR!#Ej%PQ1Qg00o_S3S!#J2&O1!#H%%3S!}C'iO2S3TO1S3U!#HE'Q!s7%V!sS'V!s@,!#A[>!s%%|!#>I2O1O2O1S3W!sl2!#Kg%!sC%X!t14O!s?%Y!tS62mO1S3Z!tm;!#L9$O2!ud+!u-6!#E71!s%%{O1S3[!|>/\!u9/!t>'Z!t>4!#MG&O2S3]O1S3^!tj3!s/,S!#GW'fd!s|/U!sP5!#N9%!w|6^!u+-!s%qG!x,6!s$M2!tz4!#PF$!u_6g011BS3_Q!#4v9!s%~!s%~!s%/@!vOF!s$0S3`!s95a!s95b!s95c!s95d!s95e!s95!#U%'2!#Sh+!s$CS3gO3S3h!s:1i!v$=f!tF5jQ2mQ3<f7!#<N&QO1Q2R!|o%O2S3kO2S3lg012eS3mQ3<!#Su'2KO2S3n!s6'g014RS3oQ3jO1S3pO2g0152S3qQ1:!s^$!|B%BQ1C!#<I$O2S3r!#Ih$2!sD&3n!s]%PS3sQ1rQ2JQ2LO3g017<S3t!tG,O6g018lS3u!s:'Q3j!u:$N!sF%4O5O:g01:RS3vQ3QO1O;Q1kQ1AQ1mQ!#A@%!#@y6Q25Q!#O>>!s;+!#O>H2IO1S3wO1S3xO1S3yO1S3!#QT+3{!wZ5!#7a3S3}Q!#O#$3}O2O3S3~Q2AQ2BQ!#Np$!#N%%8O1S40!#N:+!so$2O3S4!uK%DQ!#NX-!tH$!#NX%!#NH$!tj$42!#NH%42!sb%3O5S44Q2NQ2O!#=<6V!#>d,!#LO%Q3]O2S45!#>e'[Q!#J&'tO4!#U=:FQ1~O1S46!up+2S47!#Ec748Q2xQ!#EN'3~O2S49!#Cp$2zQ!#ED%vO2Q49O3dQ!#E/&Q32Q3~!#E&-!#Dj4!uc$O4O2S4:!#Dj&Q37!s^%4:!su$!#D`0!#>}%1rQ!#DV'43O3S4;O3S4<Q3@Q3AQ3]!v9$BQ!#C7,Q3EQ!#C,'41!#C,'!#AP-!#@j8n!#@j'!#@Y$S4=!#@\2vQ!#@Q6!#@L'Q3PQ48O2S4>Q!#@B/!#3I>j!zZ44?Q3]Q4!#3I8^!~:$3mQ4!#3>+42O2S4@!s6+3oQ4?O1S4AO2Q!#34$4!#34,3r!zI%!#3%&4@O2Q!~|+43O3Q!~w'!sN$6Q!~r'42Q4?!~r&!sA$!~r$Q3vQ4>O1O;g01<9S4BQ1:g01<WQ2m!zx&C!w+$|Q1:f0!tX+!#ek0O!u<$DO3i221b!vs$2S4EQ!su$!sZ0!#5F%!t$%F!s^%GQ!sQ+4DQ4E!tt$:Q4DO2Q4Gg01>?!#f~-1B!uO$!#6@12mO2S4HQ!s{'I!v#$1B!s7%6!u7%Q4IQ4DO3e!s5'C!s5%g01@1S4Jg01@YS4K!us&3S4Lg01AE!v''!sn,LQ4DQ1:eO3!#6F,!~n4!#JT1!~c,3IQ3J!~c%4=!~c&!~<-S!#6~AF!#6o<2!#6x0FQ!#^p$!z\%M!zo5N!s95O!#6^%4O!#5K$Pg01BoQ4K!#67%!#6U-!sf$!#67&DQ!#^R-!t<$!sA,!s\+40O2O3O4S4Q!#6G;!#N,6!y#$S4R!vb:S4S!#U#9!#6B0T!w+5O7!#6?/4PO2S4U!#6?147O2Q4U!#6?24P!#6?AQ!#6?'V!#6?-!s^$4VO3dg01C[S4W!|9$!#5j$P!#9U9!s+/bQ2a!#QZ%_!#QZ$4X!vS-!#^9%f0O2S4Y!#QZ0NO2S4Z!w71L!#QZ'!#Qt+`!#Pc,4[!#]VD!#S:&!#QT3lQ3HQ2h!tQ%!#7e1d!#7e+!#R{'X!#R{+O4S4\!|0'!x&,T!x&,O2i231tpB0123!}P%f0O5!}N,!y/&!xh7!#@n<!|_5!#@n=!s>$2EO1S4]O1S4^!|]/_!|p3!s$3S4`!}$'`!}$%ag01ECS4bQ2B!#@<5!sy$!|h61^Q!tI$!#@W,!t$%JQ1!t$&cO4S4d!}-&!|@:!ue/}O1S4eO1S4fO1S4g!u++2S4h!vn'g01EoS4ifSg01G3S4j!#:n-3`O1S4kO2S4lO1S4mg01HPS4nQ4DO1S4oO3S4p!#@^-q!}E1aO2S4r!}E3TO2Q4r!}E4a!}EBd!}E+s!}E0aO1Q4s!}E%InS4t!#@c-S!#@c6cO3O3S4uQ3@g01K^S4vQ3@!#:,%4DO2O2Q4pQ1=!#@u5!|N5!}s2!#5=+4ZQ!}2'!{o+!t\%4T!#@b20!#@b4qO2S4wg01L[S4xQ1AfS!#@g+`Q3XQ4uQ4Df8!#@?5XO2S4yO2S4zQ2xg01NKS4{Q3@O2S4|Q3mQ4uQ1aQ4l!#@9&u!#@9/!z3$!#@9&1a!#@9/c!#@9,!sN$!#@9+1`Q3`!#@9%1`O2S4}O4O5O<Q3vQ4w!#@<%NjS4~!uF0f8O5Q1gQ1hQ1i!#xK&50!s6$!zM+g01PTS51Q3i!{-%g01R;S52!{g'!#sx$53Q1bO2S54!#zT$1RXS55Q1AfTQ4mQ1R!z{%56f6g01THS57g01TdS58!sK$!w&1g01VQS59Q56O1f9Q4zQ2|!w4'g01X3S5:!sT%O2Q4yO3eS5;Q2xQ4{Q59Q3X!}$$5<O:O7Q1X!{g$i!tY$g01YWS5=!t%$S5>O3!t}$[:S5?Q1AfU!x\256f:Q5;Q5<Q57O;!$$p$Q4ifUQ4mQ5>!yf$Fpg01\dS5@!s_&56O3O4g01^IS5A!~9,=!s%~!s%~!s%~!s%~!s%M4?!#9Z35B!s95C!s93!s$~!s$~!s$MS5!}k$EQ4k!~i%`5S5FQ1<Q5>O2S5GO1S5Hf2Q2xQ2~Q2CO2S5IO6!#3Y$Q4lO2S5Jg01`US5K!{m%!st%5Hf3Q!sQ+BQ4lQ5HO2S5LQ54O2S5M!#N:&l!}V$bAS5N!~c$NQ4lQ1aO3S5O!#6y%!$1]-^!#?hE!s%%6!upAP!#=x9!$,|1O!t|$QQ1;Q1[O1S5Rg01caS5S!uJ%!~|'eKS5T!t|$!#7K%5U!s4'!t5'2EO1S5VO1S5WO1S5XO2S5YQ22Q1NO1!s-0!t8$ZO5S5[f3f2g01flS5\Q5OQ1g!vE&5L!#7m'!sq%]O3S5^Q1gg01gGS5_Q1gQ5_Q5_O2S5!tb$aO2f1Q5\Q5^Q5aQ3q!$5Q$!w9$^Q15O1S5bO2Q1BQ1aQ5bO2S5c!$5Z+BQ1`!s<$O2S5dg01gcS5e!wa'NQ1Bf0!sF$!#ES$S5f!x;%f1O6g01h@S5g!u1$dQ5cg01h\S5h!#;''5bO3O4O6!tn$_Q5`Q57!s2'_!s2$7O4S5iO4S5jO4O4g01i?S5k!sh%4lQ5LQ5[O4eO7g01j_S5l!wk-!sA$g01lCS5mQ1Af[!sC$>!sC'Q1wQ1Wf0f>Q4BQ4{Q3@Q4{g01mnS5n!{-&1wQ3oQ3@O1S5oO2S5p!{l&q!{O,3of0!#:>$rQ1wO2O2i241n!v2$4g01nHS5sQ5M!sy'a!|%$!{~&tg01noS5u!vq'hQ1Nf0!#@S%!s4$Q1Ng01oTQ1hf1f0O2O1i251y!sJ$5!sP%S5v!y7%!x',!sl-`O1S5wO2S5x!s>/5HO1S5yO2g0202S5z!xH-!xQ,!sp0!s19B!sS&!~A$g020X!u,'21;Q1B!u,&4O2i261m!s]$6!v>%S5{!w]$xQ!tM_5{!uk$!up%!tT$!s1$O2S5|Q4kQ5wg021_S5}Q4{!t+,3oQ3o!s|:4{!#4`%!xM'!w/'~Q3`Q1`Q4}O<OBS60Q5HQ5y!sT&5y!#G}$1N!s=%O3eOBQ54Q54!sH'4!sH,4Q54O3eS61O<S62f3O4Q5tQ5sQ5J!#6s%1aO2S63Q!y8=5v!sN$i!#Da&iO2S64!vt&60O<S65f5O4Q63Q5sQ1gQ!#DC05EO2S66!zO%67O2S68!sL5!#et2H!#6[,69!{6&O2S6:g022DQ50Q67!sj3!u-,69O1S6;O2S6<!sa$g022mQ50Q50Q2xp-0Q50!vG$!s1%Q50O3eO!u~B66Q6<!y`m5|Q5EQ6;Q!yNN5~Q5DQ69!wT&69O2O<!xq+61O<O6S6=f9O4S6>Q!vM$3SS6?Q5GO1S6@!xf&5HO2S6Ag0248S6BQ53!#TU+28!w?'CO2S6DQ1j!sY$3O2S6E!sg&6CO2!s?'2Q53!s7$S6FO2!$M^$!$Md%6G!t?'!sd$HQ5_g024`S6I!s[%f1O3pB0000i272Ha!u^$7S6JQ!sS$!t<'!s~/!sF$KQ!u+&bO2S6LQ!tg+1b!tg,4!t\3M!s|&!tL%1b!tL,!tF'N!tF0!sh0!sF$O!wk$Vg025DS6PO1Q1>Q6PO1g0260S6QQ1Nf1O2S6Rg026NS6SQ1N!sE%lS6Tg027PS6U!s;'8;S6Vg028ZS6WQ6Wg029:S6Xg029ZS6YQ!sQ&Q6VQ!sG$Q!sB$:>S6Z!sB;bS6[!#5v$;MS6\!s1%<0S6]!u3$!wP$^g02<SS6_!y]'S6`O3S6ag02=6S6bQ!sA%1wO2S6cO4Q1lO7Q!tC9Q!t>$Q!t9$Q6c!sa&5!wa$dO3S6eQ6bQ6^!sl&O7S6fQ22Q6WO1Q!uZ9!t8B!sw%!t>%^!ty'`O2S6gO3S6h!t~OhQ!ts%i!sz$!ua'O7O8g02=]!sg,XO2S6jg02>?f0f2Q5I!#Xi$g02?1f0f2O2Q2CO3dg02?!w2%if1O3O4S6ki284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!zV$;!vm$!#>t%f0!wv&l!wc$!s;%Q1w!w6&mf0!#6$$n!sX&6mQ1Bf1!v=&o!sX+6o!sX&p!#?>%!{O-;f0!#4W%5FSEP!sv$qi2<7__arith!tr$<i2=7__sat48!s7$=i2>!s7&9!s7$>i2?!s7%50!s7$?i2@!s7&1!s7$@i2A4cstr!s4$Ai2B3HB!sR%Bi2C4dHa!s4%Ci2D4dHl!s4%DQ5nQ!#A\-5oO2S6!#AX&eQ!#K>$4!s<$sg02@<S6t!#VT$6uO6Q!#Ba151Q1WO1O!}o$vQ4l!vD%5L!sw'!#Tz-[!#Tz&!#Cj$O4Q!#D0$\!#D015P!$2U,x!$W7/6wf1f@!#DH-!t`,5P!uD&x!#D;$6y!tY$rQ5P!wl%0124Q!#Cz$5tQ62f4!#=n-63Q65f6!#=#'68Q6:Q6=f:O4S6z!s3$@Q6AQ6DQ6GQ6JQ6KQ6LQ6MQ6NQ!#56&Q!#51-Q6RQ!#4u%Q6T!|_9!}{WaQ!#3m'5PO2S6{!}mO{!}m&|!#3b3}!#3b`!sw%!#3II!#3;${!#3;,Q6jQ6k!~E%!~9%!~0%!~$36l!ul$!xd-!}D$~!}v&70!sN'~Q!}l'6p!xs+!}a;1O2S7!|j%<!}K%!}@%!}5%!}&%!|z%!|s%!|k%!|c,!z+%6!z+'eQ6sQ!|@15P!|@&6w!|@&72!|@/!s_&!|@/\!|@+5PQ6w!|@+]!#MJ2L!$8A&_Q3@f\O2!|P+f[!$=3,fZ!s3/Y!s3/X!s3-!$aC/!s:+3s6i!s725!s734!s733!s732!s731!s730!s712ra!~a/!$5x37!s304f2fC!~~91L!wF$C!wA%5!#3'$76!#3'%1L!#3'95!#3'47!#3'4;O4S77!#3'Cp-0Q!#Fz+PQ6Pg02Aag02BMS78!#?X$C6S79Q1NQ3?O2Q!s<$Q!s7&=Q3>O1O2!s6'>O2O3O3g02C_O2S7:!s{%Q7:!#4:&!v5%;!#BL,DKS7<!sz$!s+$!#BX$3O2f2g02DiS7=!}k$O4f1Q!s2+S7>!#4yw!#4A$!#>2$!#i]%2S7?Q6`O3S7@!#?@/!#@iF7?!#4~+7A!#4~+T!tjU!tL&!tj%4O2S7B!t&&S7C!t$`!#BU%!#^74!s%>FQ1t!#^R1!s$4S7DO2!u|$!tx,E!uzaBQ6bg02EGS7FQ!#Dc/!z-$G!$mf$!t8$H!#94Ag02Ej!s?7f5O6S7I!y@H!s+$7?Q6gO3Q6dO3!#FN6KO2S7JO3S7K!#9V,!s$%!#9\@i2E4__x!~f%Ei2F4__x3!s4$Fi2G4__p!#E0$G!~$0!#E9'1Q69O2!#E6'6mf1!#:3$L!sG&2!sG$f3O2S7MQ1hQ7Df!yr$NQ1hf5Q1]f3!vz$O2S7OQ5nf7!#4m&Bf5Q1`O2Q!#aR%f4!u`&!#:x0!s+512;!s+$E!s+$F!s+$Gf0!#5m+!x:%QQ1aO2p,2lo!#Un%D!#FE&p,4FPLOp,3GLOp,2LOO8!#;q\!#6r$6!#6r&!#;q5!#7Q%1Q74!#;q$!#E0/L!#;n3]!#E0+LQ74O4Q5\!#eM&aO2Q1g!#f/+1a!#iN$7R!s:-cQ1cO3S7SQ5`O2S7TO2S7UQ5_O2!#d&&aQ57Q5j!t&%!sB$!s/$RQ7T!#[%&a!sT%!sl$!s:'cO2Q5iO!tb$7!#d]$2F!#^F$Q1dQ1Pg02GoS7Vg02IQS7W!#hX7!s--!$v3$7VQ7WQ!#iT+bO2S7X!sR7VQ7V!#8U&YO3S7ZeS7[Q7Zg02K3S7\Q!$v5%_!#?;17Yf4f0f@Q5IO<Q1Y!sN&Q4if_!w6'O3g02L\S7]!$vh&`!sA%f@O6Q!$v~'Q4i!s?'!sZ&NDS7^Q1Afa!$w1&!tL1f6f@O:Q1f!xP&a!#xV,!$w`%Q4ifb!xg,=!w8$=f0O2S7_!xG$=f0Q4ifc!tH,!$:u>!$2\8_!$2\%RQ1:fUO2S7`!s8/[O2Q2UO4Q!$m1:Q!$e~&7a!$%u,!sB%^O2S7b!tG:!sH$S!sd+c!$_T+!s@$]O2S7d!sV'!$k|&WO2S7!$jr,3I!se&f!$3|$!$krGT!tC+g!$5L5!sR1P!sR+!$k?&XO2S7!$k?,4Z!sG&j!$6#7!su1R!su+k!$6?+!s@$\O2S7l!s\9O!s\+m!s8&VO2S7!$kV-[!sG&o!u~%O4S7p!$6>$!$2N'f1!$6>S!$@=:!s/'4]O1S7q!#=8-r!s/'sO!#=^=t!$69%7tO2O3S7uQ!$64:!sw$!sJ$v!$@<5!tJ$!sD$w!$6:%5X!$6:%5X!s?%xO4S7y!$6:%!v3&!$?T5!$5z-7z!vR'Q4if1Q!$5p1aO1S7{O2S7|O1S7}Q4n!$b#$7~O3S80!$5k,81Q!$5k-7uO2S82!$5k2hO2Q82!$5k27u!$5k@!uK$O4O2S83!$5k-!s^$83O3dQ!$5f01!$5f57xO3S84O3S85Q3@Q!$5d$4HO2S86Q80!$5_J!s+/7oQ7n!#3K$7l!#3D17k!#3+3_O2S87!sh1g!~l+!#3F+`Q7iQ!|t%!~GD!#4s'!~=37a!tD&YO2Q7m!}i77c!}Q+!#4/'7hQ7eQ!#3l&!$7v0h!$7vD81O2S88Q!$7q$1!#;d%!#R0$!$jq5!$f?4!s/+!$iq&56Q!$^t189Q3aQ3YQ85Q2mf>Q!$8h4YO2S8:O2S8;Q!$8X$85Q5]Q7|!$8X%85!$8X/!|Q$!$8X&5]!$8X-7x!$8X,!sN$!$8X+5XQ3a!#s}&XO2S8<!$8X+88O1O;Q!$8S$!v$&89f>!$8S$!$8F2Q51Q8!$Ly$!#rI&Q!$7w$2Q7}Q3Zf@Q57Q!$7e$2!st'!v#&59Q3ZO1S8=f?Q8;!$7c,Q5:!sM%O2Q8:O3eS8!vN$!$7^%Y!~d$8?!$7^0!t@$5=!sz&@O3O2Q!$7T$3!tG2!te$8>Q8?!$7T13Q7}Q8@!$7T%Q5@!sZ'ZO3O4Q!$7J&5EQ7{!ut$FQ1<Q8@O2S8AO1S8Bf2!$-n+iQ7|O2S8CQ!$/<,7{Q8B!$/<07|Q8BO2S8D!#vk$8!$TZ$N!se$Q!$/7'7|Q5]O3S8FO1Q5QQ5RQ5S!sc%!t+&TQ5Y!yb$NQ1^Q3xO1S8GO2!#CP35ZO5S8Hf3f2Q5\Q8F!#E`+8D!xL+8GO2O3S8IQ!$+_+!s3$!$+_+7|!#J'&Q5]!#^F$8J!$+W-5X!$+W&8KQ!$+R'5f!uC%f1O6Q!$+:$8KQ8JQ!$+5&!s]%!$+5%!#=N$!$'f&7|Q8DQ8HO4eO7Q5l!uw/8H!#]8'9!s>$@!s>'!$'\'!#f:65p!wo&L!wW,!$'D'8M!#k+'!#Z9&8!#ta$!uj$8B!$':&8N!#y{@!vx$!#{:65XO1S8OO2S8P!s>/8BO1S8QO2!#zXa!v$$P!#{Eo7{Q8O!#{EQ3aQ5XQ8<O<OBS8RQ8BQ8Q!{O&!u\$!z?&BQ8Q!~P$S!#{e/S8Tf3O4Q8N!wI$C!|p&5]O2S8U!$%>F64!v$&8RO<S8Vf5O4Q8UQ6>Q6:Q6?Q!}y%W!t$&!}I%X!#k5q!#v=u!#7i$YO3S8Z!#kNM8Z!#kN$8[!#v=3!#j$D!#tS3!tS%\!#j5'8\!~m&]!#tS5Q6q!#Tl\!}\/5oO2S8^!#sD17~O2S8_Q6t!#C}$8`!#U2'6v!#6S$1h!}F$!#s&49!#8P&!#s&1:!#3V15PQ!#rj;6x!#3V%a!t6$M!#r_38EQ8NQ8Tf4!{7/8UQ8Vf6!zS&zQ6:Q8WQ!z@t!#psf!z#J!yq&!#psP!#pN-!yg'8]!#pN5Q!#p=^!wb&^!#p='8_Q!y>-72!y>/!#p$5:!y>+!#p$0;!#9n2!#p$0m!#p$-l!#of-k!s3/j!s3/iO1Q!#m{/8bf2!z7875!z7&c!z7&!#mk2!z7+5!z757!z7%!#m[$!z7@!#bY/!#lI+Q!#kiD!#j0D!#iPD!#gxD!#g0CQ!#fkQ8Y!#fk,!#fRS!s+$E!s+$F!s+$!#f:07LQ7MQ7NQ!#eE55X!#eE&!#e;^7QQ5]!#e0~!#e0'!z7&^!#e0'!|d1!#e0-8!%-Y$!|v0!#e05;!#76+LQ8bO4Q7[Q7ZQ!#am+=!}$2!#am==!ss'O3Q!#ah+>!s<%!#ah4>!sU/^Q1Af?!#ac'!tB0!#ac2?!#Je,!#ac,@!uB,=Q!#aY0A!t9-!#aYR7l!#aG-fO2S8d!s8/l!#aYBb!#]U&8e!#US3oO2S8f!tG9!sH%d!sd+g!#aY1nO2S8h!sV'!#aY&hO2S8!#`-,7b!se&j!#aYMe!tC+k!#aYCa!sR+!%DP&iO2S8!v~+QQ87!sG&n!#aYEc!su+o!#aY1mO2S8!%M,9`!s\+!%M,&gO2S8!%M,,7!w{%S8s!#aY'8tp,1FQ!#^,+!#aYXFQ!#`{?8u!#`{%8u!#OW$v!#`{%7vQ!#`E'1^Q1IO1S8w!#`M%8w!sS%xO4S8!#`M&!u#&!%0G74fO1S8!%3]'O2S8{!#`U?cO1S8|O2S8}O1S8~Q7~O3S9!#`M-9!#`M08vO2S9!#`M27zO2Q9!#`M38v!#`M@8!#`M'9!#`M/!s^$9!#`MI8xO3S94O3S95Q3@Q86Q9!#`BW8sQ8!$xW%8p!~,28o!}m4pO2S96!sh1k!}U+!~/,`Q8mQ!{]%!}0D!#3\'!|~38e!tD&jO2Q8q!|R78g!|:+!~p+8lQ8iQ!~U'!#`B/7z!#`BD91O2S97!#`Bp!s8&ZQ3g!#`K-O3S98Q3cQ3ZQ9!#`M%3l!#`2%95!#Y%+wO2S99Q8}!#`?%9!#`?0!|C$!#`?&99!#`?-8!#`?-!sN$!#`?+8wQ3c!#S1&!t1$:!#`?+97!#`?498!#`?>9!$ON$!#`?38~!#`?8!uq+8=f?Q3l!#`71!sE$O2Q3kO3eS9!$po&8=O2S9!$pj1!t3$!#`&6!t2+!tP$9;Q9!$pX23!sa'!#W+%@!sZ+!#`&28|Q!#_o28}O2S9=!#_o-!sL%!#_o/8}!#UL$9>!#Zq$9!%7A&8}!#_o-8}Q99O3S9@!#_o-!sc$!t+&!$fA&8wO2Q!#{]4!#_g$9A!#_g&9@!#_g+9>!#~I$9B!#_],!s3$!#_]+8}!#_]'99!#Sn$9C!#_]-8w!#_]&9D!#_]/!u1$!#_],9DQ9C!#_]'!s]%!#_]78}Q9>Q9A!#_]'!ue-9A!#_],8}!#AO'9A!#_]B!w]%E!wE,!#_]'9F!#_]39?!sN&99!#_],9G!#[B@9>!#_]98wO1S9HO2S9IQ!#_Mf8}Q9I!#_Mo8|Q9H!#_MRcQ8wQ9:O<OBS9J!#_M%!#_329Kf3O4Q9G!vw$=!|4&99O2S9L!#_3I!uf%9JO<S9Mf5O4Q9L!#_3%!#W^v!#^xu!#6J$NO3S9O!#^xM9O!#^x$9P!#^xf!tS%Q!#^x'9Q!~0&R!#^xr!|w/5oO2S9S!#^x'!#Ng06v!#5I$1h!|N$!#^e6!#73%!#^e3!~^1!#^eA!~^%T!t6$F!#^e39?Q9GQ9Kf4!zi/9LQ9Mf6!z,&!#^e~!#^ec!ylJ!y^&!#^e\!yT'9R!#^er!wb&S!#^e<!y>-!#^e7!y>'!#^e2!#8v1!#^e0~!#^e-}!#^K-|!s3/{!s3/z!#^e29U!#^e<!z7%V!z7&!#^e2!z7+5!z757!z7%!#^e~!#^e~!#^e~9N!#^e~!#^e=8w!#^ei99!#^e~!#^e'!z7&S!#^eE9U!#Hz%!#76-!#^e6!#76'LQ9U!#^e7!}$1!#^e?!#Hs&!#^e0!s<$!#^e6!sU-!#^e1!tB0!#^e4!#IH+!#^e/!uB+!#^e4!t9,!#^eR8p!#^S-wO2S9W!s8/!~p$X!%Nr$9Y!#^k;s!#Zg&9Z!#S|2p+01AO2S9!&/-?u!sg+\!#^n0p+01@O2S9!&/8'!#^q&yO2S9^!uA-f!sh&_O4O4S9`O4S9a!#^wGv!tL+b!#Tw&S9c!#^z;r!sU+!&-u%fzO2S9!$C$,96!sG&f!tZ%g!#^}At!sx+h!#^}1~O2S9i!s\9q!s\+j!s8&xO2S9k!v2-h!sG&lO4S9m!#VQ,!#\U+!#^}C!#_-4!s+%8O1S9n!#^p'9o!#_'39p!#_'%9pO2O3S9qg02OjS9r!%Z@+!$@g-!si$!%P;+5b!sA&5b!%P6-i!%P6&i!s{%sO4S9t!%Z>/!xf/!wC59h!xT$oO4Q9iQ9mO4S9uO4S9vO4S9w!$Ac9!#`4/9x!v]5!%Z919qO2S9y!#_^18{O2Q9y!#_^29q!#_^@!uV$!#_^$z!#_^-!s^$9zO3dQ!%Z4R9lQ9k!~J%9i!~@&{!~@,9h!~$7BO2S9|!sn1b!}h+!~B,`Q9eQ9!|V$}O4S9~O4S:0!}CB!#4%%S:1!}<+:2!}<,9Z!{L&{O2S:3Q9!&,h$:!#_>39\Q4Y!xN&!#3=&9dQ9^Q9_O4S:5!{n-!x7-2!%ZF-pB!%ZA$JQ4KQ1q!#cC+9sO3S:6O3S:7!s?$qQ1:Q:7!%fc,p!%26$:8O2S:9!sK:!%vJ$qO2!{-%2Q:9g02PVS::Q1qQ2J!t8$Q3t!sv'O6!#W[&!%hu%O1S:;Q:8Q1pg02RAS:<Q1pO1O6O6!%\B-!{8&!zq7!#jO<!#jF,!~V0FQ!$Lh-!~D$:!&ET4:>!~W&:!&EO$:?!%uN2!%[O-:!&E$&:@!sD&1^!$M|$:A!sL&:A!~`$9sO5S:B!%eb;!#:A-!yE'!$o^+2S:C!{8'9[Q9`O4S:DQ23Q!~X$:E!%\Q=FQ4eO1S:FO1S:!&'k+2S:H!~h7S:I!~k0:?O2S:J!~k29xO2Q:J!~k3:?!~kA!uw$!~k$:K!~k/!s^$:K!%u?4!#kK'xQ!zx%L!%u1$!v9+Q!%u7@:@!%u7'!}{/!}08!#6X']Q:5O4S:MO4S:N!%u:19x!#iB22!#iB3:IO2S:O!%u:%1!#S[$Q3>!u+,:L!%[R6!$uA/O2O2S:PQ3mQ:L!si$!%DW'!$q&$!}Q&L!}Q4x!}Q,!sA,w!s9'3sQ1x!}\0!sA&6g02Rb!t2$>Q64O3!%tj&:O!&$Y0!z,&!yV7!}MC!}S5!#=C65WO1S:Q!}G%R!s,%S!}a5T!s95U!}t'U!}M%V!&$D6IO1S:W!}|-T!}|'X!#=V&3!sD-S!#=q%7xO5S:Y!}y0!};%!y_0!#B\,9dQ:CQ!#B%$Q2kQ9u!#8F$Z!#=?9!}U,S:[O2S:\!}X9]!}X1VO2S:^!}X2:HO2Q:^!}X4V!}XBY!}X+_!}X0VO1Q:_!}X>oQ84O3S:`!}XRX!&Cp7!#=g1!#5U'S:aQ9|Q!#=,$bQ23Q!}X4:H!}XF]O2S:c!}X,!#WW/p+01F!#WZ,p+01E!$~D-+01D!s62C!s62B!#Wf1Q3a!~]-`f6Q!~:&`!}U$DQ!&f`%uO1S:dO1S:eO2S:f!#PM%7{!~P,`!~5-L!$BI$:gO2S:h!s?&:f!sS9!~}%oO2S:i!$V+&:h!~p$o!$U|,!s|'!#=N-:;Q:g!tx'BQ1K!sf&S:j!#n:%:jQ:gQ5h!sH$!sE$3O4O6O6g02THS:kQ1DQ:eQ1K!$Vm+:eO2O5!#3n'c!#3n1!|6%!{l7!$%f?!#3Y1!s82F!#3t2!s;%2I!}2,l!#3Y-m!#3j0!s$5S:n!#3|&n!#3M$og02Ung02VZ!#>s6m!#JJ/!#48/l!sA,11Q1zO1S:!%M+-!u,%!s=$!#@['S:rQ2?Q:pQ:r!tN%sO4S:!#Jv&!vd&2~Q1:g02WLS:ug02WjQ19!zP+!#9n+3O1S:v!#?25!&FQ+S:wO2S:x!$+G8!#?O$y!sS,zO2S:{n010!s#$20000S:|!#KMC:!zg$}!#5-2\O2Q:}!#5-3o!#5-A!#KM':~!#5-/oO1Q:~!%C3$XWQ!#KL4!#3l$!#4J-!#IQ1:CQ9jO4S;0!#84$:MO4S;1O4S;2p,1Ff0!#Hw=5!w_%Q:v!#4l&\Q3:Q:p!s2$s!#3@$!s?+OO3!vf-101Q:|g02Z?Q:vQ:[Q:wQ:zQ2N!x{$s!|s'wO2!s1'zO2O9O4Q5gQ2~!tC$0g02[k!vg&!y0$\FS;3!#33$!#EX-;4Q;4O2S;5!w0&S;6!s]&;5Q2CO3S;7!#`#$Q;7Q;6!s2%g02\cQ!s[$!#a3%g!s\'3!%ZP$!sb$Q2|Q1Nf2f1O3S;8!sn&!s;%1f0!sG%!s[%2f1!s[&!sL%S;9Q;8!sF,3!%HO'!tP+]E!t9%f0n20!v_'1!zH$00!#uf$!%[p%!ts&;9pB1!s;$1124f0Q!ut$!#nRZ!#eK?^g02]eS;:!%@K+!#mED!v7%0f0!u[$12;!tq$O!#m1AO3i2H1H!s3$HO4Q;6e!xg'v!xA$eO4!|a'0Q:vO3g02^L!s6&2~g02^hS;;!#`8&!#TWC_Q9^!#TW%]!#TW$;<!#=n,\!#=n,;=!#TZ+CO2S;>!}&11!#TZ+!#Tt'`Q!#SS%S;?O4S;@!$4cC!#V6%S;A!$4f4!#?M$9dO4S;B!$4b4!#_H%o!#V+-9Z!#V+';CO4S;DO4S;EO4S;F!#6t+f0Q:xQ!#5Y2!~s+3!~s-!%1R$2!#;J+!#3I$Q:{!#3J4!#RaE!s52F!sA:2Q!#9D$S;!&Ts,S;!%_c,!s9'I!s95J!#;C%;JO2O3S;K!#HA513O1!#;++!sl$!sR$L!#H>5!tE$!&I\/;GO1S;M!#^{%;M!sb%NO5S;O!#SW5:!$s:%!%BJ$2S;P!#D]$;QQ23Q!#7?$R!#HP:!#:V'O2S;S!#7_6S;T!#:E/;KO2S;!&:#2:{O2Q;!&:#3;K!#:E@!uG$O4O2S;!&:#/!s^$;V!#HM42!#HM+!#[/';NO3O3S;W!#HX&2raQ!#HT@;Lf0Q;F!#Gn0{!#Gn23!#Gn3;TO2S;X!#Gn%2!#Gn5G!#Gn1F!#GN1!#G~F!#xV/;YQ5B!uJ%;W!&I96!%H4'!#RM$mQ;W!#H1,5O1S;ZO2S;[!#qP,B!#SX,;W!#H-/;MO2S;\O2S;]!s?&;[!sS8:i!z[%2Q;]!#G{+;N!#G{'!sD$!#G{0;\!#G{/!sf%S;^!#G{%;^Q;\!#G{+;M!#G{&Q!#Gv$;ZQ1KQ5B!#=v%;Z!#Gv-;X!#Gv0!{\&!{=7!#TfH!#Gy:!s/$3zO1S;!&<6%S;!&]#4;!&]#4;b!#3C&b!~3%c!#3C2!#jh'1^Q!sg$!sM$d!#3>6`!#3>%43O5S;e!~x0!~Z%!#8a4:1!#32&3s0iO2S;f!#f=$;gQ2gQ;0O4S;h!#C\+iO4S;j!#_T=!s%-!&g7&S;kO1S;lO1S;!#Jk+2S;n!#3e8o!#3e0cO2S;p!#3e1;SO2Q;p!#3e3c!#3eAe!#3e'q!#3e/cO1Q;q!#3e?4;O3S;r!#3Z&3s0i!#3[Bd!#U11;=Q;PQ;@O4S;sQ23Q;E!#Tj1;S!#3zEoO2S;t!#3z-;YQ4?!tb&;r!~s;!%T:$!~t+r!~t-6O1S;uO2S;v!~U&!&U2,;r!~o04!}X$wO2S;!#Lq&;v!sS8:i!&U_&;x!~o,!&UW%!sq'!~o3w!~o0!sf%S;y!~o'yQ;w!~o,42!~o3u!s=$!$F$&;u!~o0t!~o2!{0%!zG7!#?CK!~o=!'1p,;z!~Y5!&a}4;|!~l'|!~E%}!~l3!%8x-;!&aD%S;~!~l7z!#?+&LO5S<0!#>f8;P!#Ci3!~l'1iO2S<1Q2^O4S<2Q9[Q9}O4S<3O4S<4!z|$iO4S<5!#?19!~J0<6!~J8<!#RP0;}O2S<8!~J3nO2Q<8!~J4}!~JA!uj$!~J$<9!~J0}O1Q<9!#?1@;O3S<:!~J,1!~JD~!~J+!~9%!#6j4;AQ!#6\&<;Q2gQ;BO4S<<Q2kQ;DO4S<!&aF2;n!~lE<7O2S<>!~l23j!u+&<:!~l=1!~l-<:!~l,3wO1S<?O2S<@!#>b&p!~?+<:!~l02KO2S<AO2S<B!s?&<@!sS8:i!&mP&<B!~l,2L!~l+!&m<$!~l0<A!~l0!sf%S<C!~l&<CQ<A!~l,2K!~l2<?Q1!&m},<?!~l/<>!~l1!{0&!zi7!#>]E!~]/!~l4!#l3$O1S<D!~T4<E!s95!$&8$6Q<F!~@$<G!#Jr6t!#Jr-!sl$!sR$H!~l6!tE$!#Jr/:QO1S<I!#Jr%<I!sb%JO5S<K!#32/<!#Pa,!#>H$!{@5!$-V&!%g7%2!$^W+oO4S<L!#sY'<MO4S<NO4S<!'D%;FQ;lO1S<PO!#3E,Q!#3E8R!#3E/<GO2S<S!#3E1<6O2Q<S!#3E2<G!#3EAK!#3E'T!#3E-!s^$<T!#KPH<JO3O3S<U!#3P+2!#3PB<H!#>t7!#7`/1Q!#7@'VQ9|Q;?O4S<WO4S<XQ23Q!#3P3<6!#3PERO2S<Y!#3P2f!u+&<U!#3P<2!#3P-U!#?>,7O1S<ZO2S<!#K4,3f!#K4,<U!#3U/<IO2S<\O2S<!#K4&<[!sS8:i!zu%2Q<!#K4,<J!#3U'!sD$!#3U1!#K40!sf%S<!#K4&<^Q<!#K4,<I!#3U2ZQ1KQ3f!#3U&!#K4/<Y!#3U1!{H%!zy7!#?CE!#3U?!s%%:!'$6,S<!&`O3S<!#KI4<a!#3_&a!~O%b!#3_6FQ1sO1!#3d/!#Jz%S<c!#3d6_!#3d3dO1S<d!#3d&d!sb%eO5S<f!$+1<{!$?L:!%t$%!#3^%!#^r%S<gO4S<hQ;PQ!#?{$i!{a$NO4S<!#Ki8FQ!#3\0k!#3\8l!#3\0bO2S<m!#3\2QO2Q<m!#3\3b!#3\Af!#3\'n!#3\/bO1Q<n!#3\Ie!#3\$o!#3\+3!#3\Cc!#3\'!#3%$!s2&<!#7x+<LQ9[Q;CO4S<pO4S<q!#3K2Q!#3KElO2S<r!#3K2e!ts&<o!#3K<3!#3K-o!#3K+5WO1S<sO2S<t!#3K,e!#3K-o!#3K0dO2S<uO2S<!#r$&<t!sS8:i!z\%2Q<v!#3K,e!#3K+d!#3K4u!#3K0!sf$S<w!#3K&wQ<u!#3K,d!#3K2sQ1KQ3e!#3K&s!#3K/r!#3K1!{/%!zh7!#WYHF!#3K>9nO1S<x!~{'y!#364!#K~4<{!#3I&{!~4%|!#3I55V!#3D/!#KR%S<}!#3D6y!#3D0!#X?$JQ1!#Xa$<~O5S=!#L-0!~H%!#;j/g!$I&:p!&$U$!$GV%=1!#t]&O4S=2Q2kQ<MO4S=3O4S=4!#X#=FQ;kO1S=5O1S=!&wR-=7!#3L7=!'-n0<|O2S=!'-n2<kO2Q=!'-n3<|!#3L@=!#LI'=!'-n/!s^$=:!#3LI~O3O3S=;!#3L+4!#3LC}!$-'7!#o;$<gO4S=<Q;PQ<WO4S==Q23Q!#3L4k!#3LD=8O2S=!#LC3d!ts&=;!#3L<4!#3L,=;!#3L+3xO1S=?O2S=@!#3L,d!#3L,=;!#3L/1bO2S=AO2S=!#LH&=@!sS8:!&GU$O2Q=!#LH,<~!#3L'!sD$!#3L0=!#LH0!sf%S=!#LH&=CQ=!#LH,1b!#3L1=!#LH$!'S'$NQ=!#LH/=!#LH1!{?&!zh7!#X6H!#3L?1J!~w$=D!s,%!#L=4=F!s95G!#3L%=!%Xd$=H!#3L2!$D/'1^Q!sg$!sM$I!#3G5=!#Li%Q8xO5S=J!#?G5!#>d$!s2&2Q!$W82!#31,5!#31+K!#u2&!#33$LQ23Q!#3-$M!#?D9!~v1N!~v9O!~v0=HO2S=P!~v2=7O2Q=P!~v3=H!~vBJ!~v+Q!~v/!s^$=Q!~v@94O3S=R!~k,5!~kC=I!~k+!~I%!w80;!#77+!#6s%d!vf%SQ2kQ<pO4S=T!~y2=7!~yFOO2S=U!~y3c!u%&=R!~y=5!~y/R!~y,1IO1S=VO2S=!#p8$LQ8|!~G,R!~t08wO2S=XO2S=Y!~t'W!sS8:i!%-_&=Y!~t,8!$8r+!%-U%!~t0X!~t0!sf%S=Z!~t'ZQ=X!~t,8w!~t3V!~t$!%/C&=V!~t0U!~t2!{,%!zf7!#X>H!~t:!#oj$S=[!~T5\!s95]!~g']!~@%^!$EH69!#?5-!sl$!sR$_!~l7[!#?5/8!#3o$J!%eU&=`O5S=a!#3&/!~9%!s2&2!#G70]!#30;6!#30+b!$V`&O4S=c!s,%d!#X-<!#?&$!'Oy+2S=f!#328g!#320^O2S=h!#322NO2Q=h!#323^!#32Aa!#32'i!#32/^O1Q=i!#?&H=`!#?&$j!#3=+6!#3=C_!#?&1!#>q$!w9&V!$-]+=K!$-]&!vp%kQ23Q!#3:4N!#3:EgO2S=l!#3:2b!t~&=j!#3:<6!#3:-j!#3:,8O1S=mO2S=n!#?5,b!#?5-j!#3?0GO2S=oO2S=p!#3?&n!sS8:i!zl%2Q=p!#3?+=`!#3?+G!#3?4o!#3?0!sf$S=q!#3?&qQ=o!#3?,G!#3?2mQ1KQ3b!#3?&m!#3?/l!#3?1!{B%!zs7!#3?9F!#3?02!s%7!s>$!#?'$O1S=r!#314!%HD3S=!&&7&=!&&7$=uQ!$h0-!~v0s!~v-!sA2r!#KH0_!#KH&_!s{%vO4S=w!#39?!$0>%spO2S=xQ!~c%!#>d:!~X0y!~X7!~U1uO2S=z!~U3fO2Q=z!~U4!&%|A!u>$!~U%{!~U0uO1Q={O!$gu=!}7%!s2&SQ4Y!#5},!#B/&=b!#Ak+S=|!u|+!u]-!$7U-!$eC1!#3`-v!#3`$}!vt$!|3'}!vm'DO2S=~!sB9!{m%iO2S>0O2S>1Q=~!sK37QO2S>2Q>1!se6:i!&BQ%Q>2Q::!}6'v!#IE+_!}647Q!#IE0!&C9$>3!}6&>3Q7Q!#IE,_!}6+!sk/>0Q1DQ:<Q1D!$fK$g02`GS>4!yq%1O6O5!'PR$g02b3p,2rag02c\Q!$\}$2S>5O2S>6Q1!'R'%g02dDS>7Q19f0g02diS>8Q19g02eNS>9O2S>:O3g02f3S>;!$2W&!$<5&!'R9/^!&NN&><!t-+Q!t%$Q>6Q!s}$f0!|V$!so9N!$G:&!$9M$>=Q!$Bg%!sl'!t6$f0O2!ss%Q><O2S>>!sw1i2I1z!s|$I!tm%!$7E'!sq-f0Q!s^3!uH0!s>+!s^+f0!sS62x!sS0O2!t+%!t@%>>!vV$gW!sD'!'T\&>=O2Q!wz$!s='BQ>=!zP$Q:<Q>=!s;$!uo4!sM&>5!z8%!u52e!w64!sG4>9g02i@O6!#;`$!tt%:6O3S>?Q3s!s6%!$c>%!tO2>?Q>:O3S>@!v90!'UO5!~c2=xQ!~D%S>A!~G<!#8c3!#8f-FQ!#\o&!#7~,>B!#7~%>BO2O3S>Cg02j!$4d&!$xV%!#\+$x!#7}/1!$Ab2!zq%!$mW$3S>D!#7l%!t|&!uc+!#4L6!#7'/>CO2S>E!#7'2yO2Q>E!#7'2>C!#7'@!tU$O4O2S>F!#7'-!s^$>FO!$wzVfQ9e!$JI%[!%Ww'<gO4!#sC2;A!#sC&Q!$JB'=K!#:a$f|O2S>G!#Nj%!$J+D!$Kc$S>H!$$h&!#O[3!$q&$=x!s<&<L!#Cf,b!#Cf-!#8w$!$UB,4!#8v5!z^/f0O5g02kP!%RU&!%01$!$Au1H!$Au1G!$AU1!$B,F!$Au/>If4f8!$R$?!$R'4!&_A-2O2!&_0-!%ApC!$R[@Q6bQ!&Z%$7?Q!&Yv,!%:&+!sfE!%9h'7J!sf+!%9UH!ue'hf0Q1]f1!#;~&1hf1!&X,$1KO!%Aw1!%8~$f0Q1D!%8j&LOO3!$T$A8!%5>$!xW+!$EP'1Q>!$Mk$2O!$V^yQ;:!vA'K!w%0!$VdJ!t|$Bf0!v'$!#E+%!$Vt'1D!$VtB!sm%Q1DQ75O3!#<9%75!s:$!v2$6!v2$f0O4!#;^$f1Q1Df0O6!sF&5!vR&DO4g02m8Q1AQ3Pg02n\S>JQ!#3n$!s/~!s/A=!s%$gQ2|Q3Pf?Q2OQ1n!~B$p,2sp!+L>,>f=f<p,3s0ip!$6R%q!+J#$f8f7f6f5p,3s2!sC$3!s+$4!s+$5!s+$6i!+Jp>4f!$^W$O!#8f9!%jE->KO3Q1g!%=|+f0!s7&!+P/'!s7'XQ1Af0O!&\a$!wS$0!wS,!s;$@!s;'FpQ98!s;&!s>+!%I^'!s6'!%P-%O2Q2|p,2Stp,2s!s'%O3S>LO2!s$,S>MO2i2J2m'!y/$JO2i2K2t!$`9$KO2i2L2t!'?B$LO2i2M2t!yY%!s^$N2t!#A?$NO2i2O2a7!s4$OO2i2P2a!sl%PO2i2Q2a!sl%QO2i2R2a!sl%RO2i2S2a!sl%SO2i2T2a!#7r$TO2i2U2a!&dm$UO2i2V2t!sB%VO2i2W2t!sB%WO2i2X2t!$bE$XO2i2Y3ms!uI%Y!#;`EdQ>G!#;`$;>!#;`?!#:v+!#<8$S>N!#;q'2!$_B&EO2S>!#M%'KQ9iQ9h!#;tG:3!s|&P!#;t;\!#;t3!tF+DO2S>Q!#<%+9X!#<K%!#Mz'!zs56!zs/Rg02o6S>SQ!~O~!~OT!x-E!w\,|!v^&T!v4,LO2S>U!$8~%!s;'RO2S>V!xYI!s[+JO2S>!%9=%>X!xf5TO2!wC'K!s<,NO2S>!+NV,>Q!sh&ZO!%|lKp+01KO2S>!&]'$!y3;!t2,O!t2&!yD>SO2S>!#cB&=b!s?,MO2S>!%Fz,;>!ss&_!ybBE!#G?,>KO3Q>M!#Bu%J!s-&K!s-&L!s-&!sF'N!s-&O!s-&P!s-&Q!s-&R!s-&SO!~y+!~s'!~m'!~g'!~a%S>`!}@$Q!{2~!{2A!{%\!&bV%>aQ!x\'!w`+QO2S>b!ztRIO2S>c!s{&d!zt+!xi,KQ>^Q!xK'!zL9>X!z1;>!#I44>V!sH'bQ>UQ>T!yMBD!#Mf-!#=p:!zp$!#=s~!#=sL!{?~!{?=p+01D!{4~!{49!{'\]!z-&eQ>W!{'2PO2S>f!{'RHO2S>g!s{&h!{',V!{'-!z%,!{':d!{'<_!{'5b!{'-[Q>a!{'BC!{'KR!~#$!{-~!{-~!{-^p+01C!z~~!z~0!zu\i!yx&iQ!#60%!z@,OO2S>j!zuRGO2S>!${V%>l!zu,b!zu-!ys,!zu:h!zu<T!zu5f!zu-WQ>e!zuBB!zuKQ!}q$!v#$!zx~!zx~!zxT!%>I+!zt~!zk_X!yn&mQ!#5p%Q>Y!z^RFO2S>!&s_$S>o!z^,f!z^-!y\,!z^:l!z^<a!z^5j!z^-cQ>i!z^BA!z^K!zY&+01N!z^2!x6+!ze~!ze~!ze;!z]~!zT_!#SN%S>pQ!#5O%Q>^!zT@>\!z6,j!z6-!y4,!z6:o!z6<e!z65Y!z6-gQ>m!z6B@!z6K!z1&+01M!z6;!z?,!z=~!z=~!z=0f~!z-p!y}R>PQ!#4]%Q>U!ylAZ!yl,Y!yl-!xj,!yl:\!yl<i!yl5^!yl-kQ>p!ylB?!ylK!yg&+01L!ylDp+01H!yo~!yo~012Rf}!ygg!y^SN!#Xq&Q>!#ua@>_!y^,^!y^-!x\,!y^:Z!y^<m!y^5U!y^-nQ>P!y^B>!y^K!yY&+01K!y^HGp+01F!ya~!yaxf|!yY^!yPSH!#`O&Q>W!yPAT!yP,U!yP-!xN,!yP:_!yP<p!yP5!$5l,>OQ>N!yPB=!yPK!yK&+01J!yPHFp+01Ep+01D!yS~!ySnf{!yKU!yBR;A!#dj&Q>c!yBAa!yB,[!yB-!x@,!yB:T!yB<P!yB5W!yB-QQ>H!yBB<!yBK!y=&+01I!yBH!y=%p+01Cp+01B!yE~!yEdfz!y=L!y4R:1!#nm&Q>g!y4Ae!y4,W!y4-!x2,!y4:a!y4<N!y45c!y4,;>Q;A!y4B;!y4K!y/&+01H!y4H!y/-p+01Ap+01@!y7~!y7Zfu!y/C!x~R9b!#lj&Q>k!x~Ai!x~,!w|+K!w|/!x~:e!x~<H!x~5!sH+bQ9|Q:1!x~B:!x~K!xy&+01G!x~H!xy3f~!x{]y!x{rft!xs:!xjS\!#jQ&Q>n!xjAm!xj,!wh+K!wh/!xj:i!xj;!yJ%!xj1k!xj-[Q9b!xjB9!xjK!xe&+01F!xjH!xe0f}!xg]xfw!xghfs!x_1!xVSh!#h2&Q>O!xVAp!xV,k!xV-!wT,!xV:m!xV;!y6%!xV1n!xV-]!$,2%!xV>8!xVK!xQ&+01E!xVH!xQ,f|!xS]wfvfu!xS^fr!xK$!xBSZ!#ea&Q>Q!xBAP!xB,n!xB-!w@,!xB:p!$2+;b!xB5O!xB-!$3?+!xB<7!xBK!#IX,!xBH!x=&f{!x?]vfuftfs!x?Tf6Q5\!x-&>R!uMA!#Ec-!#`OC!uH&fz!uJ]!uH$fr!uJ<!$6O,O3S>qQ!$>D/6O3S>rQ!$>G/!s:$sQ!$>J'6O2S>tQ!$>M'6!$>M+S>uQ!$>8'6!$>P+S>vQ!$>S-6!$>S&S>w!s9+!$>V%S>xO2S>yQ>LO2S>zO2S>{O2S>|O2S>}O2S>~O2Q2x!wD%O2Q>qeQ5\Q>rQ>~f9!s1$sQ>}f8!s1$tQ>|fD!s1$uQ>{f0!s1$vQ>zfC!s1$yQ>L!s/$wQ>xf<f=O4Q2x!$@$+O2!{I'!s$G!#=>%>`O2eO4Q;;Q1Ag02oP!y78!y$-!xa\p,1F!xM$!&s1%!,q9&1!,p\/!,pp$!,pb9Q1p!$L7%!zQ+1m!us$Q!,kw&RQ>RO3ei2Z2STpB212Z!s+$Hi2[2FR!s2$[OBi2\3sfE!s5$\OB!s$3Q:vf0O6!s`%!s;'i2]4Heqm!s<$]i2^2m!+Bz$^!t6%i2_2WM!s2$_i2`2MU!s2$`i2a3dWD!s3$a!tO%i2b3GO!tn%bi2c5GUAR!sH%ci2d3dS!&_[$di2e9diet_hull!s9$ei2f3dHd!s3$fi2g3dH!s@%gi2h3dH!t1%hi2i2C!%|/$ii2j2MI!s2$ji2k2H!&`g$kO!s-%]i2l2m!$M2$!sq%!vR%_!s+$`!s+$!u/&!s+$b!s+$c!s+$!tV%e!s+$!+I`$g!s+$!+GW$i!s+$j!s+$!t<+!s+$!vR&!s+$!t6t!t8&!xG$Q!%~C-!,q{$!,qp5qQ!,qL<U!,p0N2!#4q+!,AJ,!zP$m4SPH!wL%!+`A$Z!s+$_!s+$`!s+$j!s+$c!s+$bi2n2FC!s2$!+d'$[i2o3x3!$H{$oi2p3x3!$Hz$pi2q3x29!s3$qi2r3x28!s3$ri2s3x2!#8`$si2t3x2!sZ%ti2u3x1!sZ%ui2v3x1!sZ%vi2w3x1!$KK$wi2x3x1!$KJ$xi2y3x1!$KI$yi2z3x1!$KH$zi2{3x1!$KG${i2|3x1!tC%|i2}3x1!u+%}i2~3x1!tP%~i302x!t5$30i312x!t4$31i322x!t3$32i332!+O{$33i342w!t>$34i352w!t=$35i362w!t<$36i372w!sV%7i382j!t:$3!uP%lo").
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
              F (Z_to_bv 64 0x1b75c) fc None m1 (seg_rom psegs)).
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
        sysret_fast 0x1b754%Z;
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
                F (Z_to_bv 64 0x1b63c) fc None m (seg_rom psegs)).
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
        sysret_fast 0x1b6cc%Z;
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
                F (Z_to_bv 64 0x1b63c) fc None m (seg_rom psegs)).
  Proof.
    intros until canary. intros FC BUFB SRC -> -> -> FD ST LO GLO SSP MI Fp0 FPLO FSEP1 FSEP2 B0 BS0 BUFLE BShi S0 Shi SP47 B47 S47 SEPS SEPB.
    eapply stdio_write_body; eassumption.
  Qed.
End StdioWrite.
